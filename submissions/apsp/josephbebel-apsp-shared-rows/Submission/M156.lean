module

public import Submission.M127
public import Submission.M128
public import Submission.M131
public import Submission.M132
public import Submission.M133
public import Submission.M138
public import Submission.M141
public import Submission.M142
public import Submission.M143
public import Submission.M144
public import Submission.M145
public import Submission.M146
public import Submission.M147
public import Submission.M154
public import Submission.M155
public import Submission.M24
public meta import Submission.M3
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
# Nested kind RAM, wTups package: front chain A numerics, prefix sums (`ModSr2LayNestedKindRamTuAsF3`)

Prefix `sr2lnkrtTuAsF`. Agent FN. `sr2lnkrtTuAsF_pk`: the `Sr2lnkrtTuChAIG` of a prefix-sum stage (OW / ON / OJ) from `FNum`, the
placement record `Pr` (from `sr2lnkrtTuAsF_pr` with `hl = 3`, `e = XpE`), and the memberships `hmx hmy` in the prefix `pre`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section
variable {W : ℤ} {S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz}
  {Ds : List Sr2lnkrexE}

theorem sr2lnkrtTuAsF_pk (N : Sr2lnkrtTuFNum W S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ} {p A X Y nX nY : ℕ} {xs ys : ℕ → ℕ}
    (hlim : lim.space = S) (hword : lim.word = W) (hE : E = sr2lnkrtTuChAE B0 z) (hd : d + 3 < lim.depth)
    (Pr : ∃ fp q iDiv iPow iLog, Pg[p]? = some (sr2lake3sStBody fp 3) ∧ Pg[fp]? = some (sr2lake3FillBody q) ∧
      Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuXpE) ∧
      Pg[iDiv]? = some srDivNatBody ∧ Pg[iPow]? = some paPow2Body ∧ Pg[iLog]? = some srLog2Body ∧
      3 + sr2lnkrexDep sr2lnkrtTuXpE ≤ D)
    (hAr : B0 ≤ A ∧ A + (z.nT + 1) ≤ E) (hHA : B0 + 2 < A)
    (hXr : X + (z.nT + 1) ≤ E ∧ (X + (z.nT + 1) ≤ A ∨ A + (z.nT + 1) ≤ X))
    (hYr : Y + (z.nT + 1) ≤ E ∧ (Y + (z.nT + 1) ≤ A ∨ A + (z.nT + 1) ≤ Y))
    (hXH : B0 + 3 ≤ X) (hYH : B0 + 3 ≤ Y) (hnX : z.nT ≤ nX) (hnY : z.nT ≤ nY)
    (hxW : ∀ j, (xs j : ℤ) ≤ lim.word) (hyW : ∀ j, (ys j : ℤ) ≤ lim.word)
    (hb : sr2lnkrtTuXpV xs ys (z.nT + 1) ≤ Zb)
    (pre : List Sr2lnkrtTuChATab) (hmx : (X, nX, xs) ∈ pre) (hmy : (Y, nY, ys) ∈ pre) :
    Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      ⟨p, A, z.nT + 1, B0, [A, X, Y], sr2lnkrtTuXpV xs ys, sr2lnkrtTuXfT (z.nT + 1) 500 + 10 * 3 + 20⟩ pre := by
  intro done hm hgood
  obtain ⟨fp, q, iDiv, iPow, iLog, hp, hfp, hq, hdiv, hpow, hlog, hD⟩ := Pr
  have hEPB : E ≤ PB := by rw [hE]; exact N.hEPB
  refine sr2lnkrtTuChAS_pk (z := z) hEPB (by have h1 := (sr2lnkrtTuLay_mono B0 z).1; have h2 := (sr2lnkrtTuAsF_lay_le B0 z).1; simp only [sr2lnkrtTuLayK] at h1; omega) hp hfp hq hdiv hpow hlog hD
    ?_ (N.hsw hlim hword) hd hAr hHA hXr hYr hXH hYH (hm _ hmx) (hm _ hmy) hnX hnY hxW hyW ?_ ?_
  · rw [hlim]; exact N.hPD
  · rw [hword]; exact N.cast (by have := N.one; omega)
  · intro t ht
    exact sr2lnkrtTuChAI_disj hEPB rfl (by simp [sr2lnkrtTuLayK]) (hgood t ht)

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
# Nested kind RAM, wTups package: front chain A numerics, OW / ON / OJ stages (`ModSr2LayNestedKindRamTuAsF4`)

Prefix `sr2lnkrtTuAsF`. Agent FN. `sr2lnkrtTuAsF_ow / _on / _oj`: `Sr2lnkrtTuChAIG` of the prefix-sum stages `OW ON OJ`
(`pre = IPre .. 12 / 13 / 14`), all layout side goals (`hAr hHA hXr hYr hXH hYH`) proved here; the memberships come from `pre`.
Remaining hypotheses: `FNum`, placement record `Pr` (shape `.s3 3 XpE`: `sr2lnkrtTuAsF_pr` with `i = 11, 12, 13`),
column data bounds `hxW hyW`, `hb : XpV .. (nT+1) ≤ Zb` (the total, `= totW / totN / totJ` up to the last entry).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section
variable {W : ℤ} {S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz}
  {Ds : List Sr2lnkrexE}

theorem sr2lnkrtTuAsF_pkLay (B0 : ℕ) (z : Sr2lnkrtTuSz) :
    (B0 ≤ sr2lnkrtTuLayOW B0 ∧ sr2lnkrtTuLayOW B0 + (z.nT + 1) ≤ sr2lnkrtTuChAE B0 z) ∧ B0 + 2 < sr2lnkrtTuLayOW B0 ∧
    (sr2lnkrtTuChACR B0 z + (z.nT + 1) ≤ sr2lnkrtTuChAE B0 z ∧ (sr2lnkrtTuChACR B0 z + (z.nT + 1) ≤ sr2lnkrtTuLayOW B0 ∨
      sr2lnkrtTuLayOW B0 + (z.nT + 1) ≤ sr2lnkrtTuChACR B0 z)) ∧
    (sr2lnkrtTuChAONES B0 z + (z.nT + 1) ≤ sr2lnkrtTuChAE B0 z ∧ (sr2lnkrtTuChAONES B0 z + (z.nT + 1) ≤ sr2lnkrtTuLayOW B0 ∨
      sr2lnkrtTuLayOW B0 + (z.nT + 1) ≤ sr2lnkrtTuChAONES B0 z)) ∧
    B0 + 3 ≤ sr2lnkrtTuChACR B0 z ∧ B0 + 3 ≤ sr2lnkrtTuChAONES B0 z ∧
    -- ON
    (B0 ≤ sr2lnkrtTuLayON B0 z ∧ sr2lnkrtTuLayON B0 z + (z.nT + 1) ≤ sr2lnkrtTuChAE B0 z) ∧ B0 + 2 < sr2lnkrtTuLayON B0 z ∧
    (sr2lnkrtTuChACN B0 z + (z.nT + 1) ≤ sr2lnkrtTuChAE B0 z ∧ (sr2lnkrtTuChACN B0 z + (z.nT + 1) ≤ sr2lnkrtTuLayON B0 z ∨
      sr2lnkrtTuLayON B0 z + (z.nT + 1) ≤ sr2lnkrtTuChACN B0 z)) ∧
    (sr2lnkrtTuChAONES B0 z + (z.nT + 1) ≤ sr2lnkrtTuChAE B0 z ∧ (sr2lnkrtTuChAONES B0 z + (z.nT + 1) ≤ sr2lnkrtTuLayON B0 z ∨
      sr2lnkrtTuLayON B0 z + (z.nT + 1) ≤ sr2lnkrtTuChAONES B0 z)) ∧
    B0 + 3 ≤ sr2lnkrtTuChACN B0 z ∧
    -- OJ
    (B0 ≤ sr2lnkrtTuLayOJ B0 z ∧ sr2lnkrtTuLayOJ B0 z + (z.nT + 1) ≤ sr2lnkrtTuChAE B0 z) ∧ B0 + 2 < sr2lnkrtTuLayOJ B0 z ∧
    (sr2lnkrtTuChACJ B0 z + (z.nT + 1) ≤ sr2lnkrtTuChAE B0 z ∧ (sr2lnkrtTuChACJ B0 z + (z.nT + 1) ≤ sr2lnkrtTuLayOJ B0 z ∨
      sr2lnkrtTuLayOJ B0 z + (z.nT + 1) ≤ sr2lnkrtTuChACJ B0 z)) ∧
    (sr2lnkrtTuChAONES B0 z + (z.nT + 1) ≤ sr2lnkrtTuChAE B0 z ∧ (sr2lnkrtTuChAONES B0 z + (z.nT + 1) ≤ sr2lnkrtTuLayOJ B0 z ∨
      sr2lnkrtTuLayOJ B0 z + (z.nT + 1) ≤ sr2lnkrtTuChAONES B0 z)) ∧
    B0 + 3 ≤ sr2lnkrtTuChACJ B0 z := by
  simp only [sr2lnkrtTuChAE, sr2lnkrtTuChAONES, sr2lnkrtTuChACJ, sr2lnkrtTuChACN, sr2lnkrtTuChACR,
    sr2lnkrtTuChAID, sr2lnkrtTuLayEnd, sr2lnkrtTuLayJOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayVOF,
    sr2lnkrtTuLayRCL, sr2lnkrtTuLayMKX, sr2lnkrtTuLayMKT, sr2lnkrtTuLayNB, sr2lnkrtTuLayWB, sr2lnkrtTuLayDWE,
    sr2lnkrtTuLayCk1, sr2lnkrtTuLayCd, sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk, sr2lnkrtTuLayCx,
    sr2lnkrtTuLayREP, sr2lnkrtTuLayOJ, sr2lnkrtTuLayON, sr2lnkrtTuLayOW, sr2lnkrtTuLayH, sr2lnkrtTuLayK]
  generalize z.nE * z.nW = a
  generalize z.nW * z.totW = b
  generalize z.nW * z.totN = c
  generalize z.nI * z.totW = d
  omega

theorem sr2lnkrtTuAsF_ow (N : Sr2lnkrtTuFNum W S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ} {p : ℕ} {cr : ℕ → ℕ}
    (hlim : lim.space = S) (hword : lim.word = W) (hE : E = sr2lnkrtTuChAE B0 z) (hd : d + 3 < lim.depth)
    (Pr : ∃ fp q iDiv iPow iLog, Pg[p]? = some (sr2lake3sStBody fp 3) ∧ Pg[fp]? = some (sr2lake3FillBody q) ∧
      Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuXpE) ∧
      Pg[iDiv]? = some srDivNatBody ∧ Pg[iPow]? = some paPow2Body ∧ Pg[iLog]? = some srLog2Body ∧
      3 + sr2lnkrexDep sr2lnkrtTuXpE ≤ D)
    (hxW : ∀ j, (cr j : ℤ) ≤ lim.word) (hyW : ∀ j : ℕ, (((fun _ => 1 : ℕ → ℕ) j : ℕ) : ℤ) ≤ lim.word)
    (hb : sr2lnkrtTuXpV cr (fun _ => 1) (z.nT + 1) ≤ Zb)
    (pre : List Sr2lnkrtTuChATab) (hmx : (sr2lnkrtTuChACR B0 z, z.nT, cr) ∈ pre)
    (hmy : (sr2lnkrtTuChAONES B0 z, z.nT + 1, fun _ => 1) ∈ pre) :
    Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      ⟨p, sr2lnkrtTuLayOW B0, z.nT + 1, B0, [sr2lnkrtTuLayOW B0, sr2lnkrtTuChACR B0 z, sr2lnkrtTuChAONES B0 z],
        sr2lnkrtTuXpV cr fun _ => 1, sr2lnkrtTuXfT (z.nT + 1) 500 + 10 * 3 + 20⟩ pre := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := sr2lnkrtTuAsF_pkLay B0 z
  subst hE
  exact sr2lnkrtTuAsF_pk (nX := z.nT) (nY := z.nT + 1) N hlim hword rfl hd Pr a1 a2 a3 a4 a5 a6 le_rfl (Nat.le_succ _) hxW hyW hb pre hmx hmy

theorem sr2lnkrtTuAsF_on (N : Sr2lnkrtTuFNum W S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ} {p : ℕ} {cn : ℕ → ℕ}
    (hlim : lim.space = S) (hword : lim.word = W) (hE : E = sr2lnkrtTuChAE B0 z) (hd : d + 3 < lim.depth)
    (Pr : ∃ fp q iDiv iPow iLog, Pg[p]? = some (sr2lake3sStBody fp 3) ∧ Pg[fp]? = some (sr2lake3FillBody q) ∧
      Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuXpE) ∧
      Pg[iDiv]? = some srDivNatBody ∧ Pg[iPow]? = some paPow2Body ∧ Pg[iLog]? = some srLog2Body ∧
      3 + sr2lnkrexDep sr2lnkrtTuXpE ≤ D)
    (hxW : ∀ j, (cn j : ℤ) ≤ lim.word) (hyW : ∀ j : ℕ, (((fun _ => 1 : ℕ → ℕ) j : ℕ) : ℤ) ≤ lim.word)
    (hb : sr2lnkrtTuXpV cn (fun _ => 1) (z.nT + 1) ≤ Zb)
    (pre : List Sr2lnkrtTuChATab) (hmx : (sr2lnkrtTuChACN B0 z, z.nT, cn) ∈ pre)
    (hmy : (sr2lnkrtTuChAONES B0 z, z.nT + 1, fun _ => 1) ∈ pre) :
    Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      ⟨p, sr2lnkrtTuLayON B0 z, z.nT + 1, B0, [sr2lnkrtTuLayON B0 z, sr2lnkrtTuChACN B0 z, sr2lnkrtTuChAONES B0 z],
        sr2lnkrtTuXpV cn fun _ => 1, sr2lnkrtTuXfT (z.nT + 1) 500 + 10 * 3 + 20⟩ pre := by
  obtain ⟨-, -, -, -, -, a6, a1, a2, a3, a4, a5, -⟩ := sr2lnkrtTuAsF_pkLay B0 z
  subst hE
  exact sr2lnkrtTuAsF_pk (nX := z.nT) (nY := z.nT + 1) N hlim hword rfl hd Pr a1 a2 a3 a4 a5 a6 le_rfl (Nat.le_succ _) hxW hyW hb pre hmx hmy

theorem sr2lnkrtTuAsF_oj (N : Sr2lnkrtTuFNum W S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ} {p : ℕ} {cj : ℕ → ℕ}
    (hlim : lim.space = S) (hword : lim.word = W) (hE : E = sr2lnkrtTuChAE B0 z) (hd : d + 3 < lim.depth)
    (Pr : ∃ fp q iDiv iPow iLog, Pg[p]? = some (sr2lake3sStBody fp 3) ∧ Pg[fp]? = some (sr2lake3FillBody q) ∧
      Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuXpE) ∧
      Pg[iDiv]? = some srDivNatBody ∧ Pg[iPow]? = some paPow2Body ∧ Pg[iLog]? = some srLog2Body ∧
      3 + sr2lnkrexDep sr2lnkrtTuXpE ≤ D)
    (hxW : ∀ j, (cj j : ℤ) ≤ lim.word) (hyW : ∀ j : ℕ, (((fun _ => 1 : ℕ → ℕ) j : ℕ) : ℤ) ≤ lim.word)
    (hb : sr2lnkrtTuXpV cj (fun _ => 1) (z.nT + 1) ≤ Zb)
    (pre : List Sr2lnkrtTuChATab) (hmx : (sr2lnkrtTuChACJ B0 z, z.nT, cj) ∈ pre)
    (hmy : (sr2lnkrtTuChAONES B0 z, z.nT + 1, fun _ => 1) ∈ pre) :
    Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      ⟨p, sr2lnkrtTuLayOJ B0 z, z.nT + 1, B0, [sr2lnkrtTuLayOJ B0 z, sr2lnkrtTuChACJ B0 z, sr2lnkrtTuChAONES B0 z],
        sr2lnkrtTuXpV cj fun _ => 1, sr2lnkrtTuXfT (z.nT + 1) 500 + 10 * 3 + 20⟩ pre := by
  obtain ⟨-, -, -, -, -, a6, -, -, -, -, -, a1, a2, a3, a4, a5⟩ := sr2lnkrtTuAsF_pkLay B0 z
  subst hE
  exact sr2lnkrtTuAsF_pk (nX := z.nT) (nY := z.nT + 1) N hlim hword rfl hd Pr a1 a2 a3 a4 a5 a6 le_rfl (Nat.le_succ _) hxW hyW hb pre hmx hmy

end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: front chain A numerics, the six-column stages CR / CN / CJ (`ModSr2LayNestedKindRamTuAsF5`)

Prefix `sr2lnkrtTuAsF`. Agent FN. `sr2lnkrtTuAsF_six`: `Sr2lnkrtTuChAIG` of a six-column per-tuple stage at table address `A` from `FNum`.
Numeric side goals discharged: `hsp hsw hvW hW hnT1 hMW hM` and the column word bounds (from `∀ τ, col τ ≤ Zb`); layout `hA1 hA2` (`sr2lnkrtTuAsF_sixLay`).
Kept as hypotheses (structural): `C hVv hb` and the placement record `Pr` (shape `.s3 K (SixE body)`, `sr2lnkrtTuAsF_pr` with `i = 8, 9, 10`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section
variable {W : ℤ} {S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz}
  {Ds : List Sr2lnkrexE}

theorem sr2lnkrtTuAsF_sixLay (B0 : ℕ) (z : Sr2lnkrtTuSz) :
    (sr2lnkrtTuChAID B0 z + (z.nT + 1) ≤ sr2lnkrtTuChACR B0 z ∧ sr2lnkrtTuChACR B0 z + z.nT ≤ sr2lnkrtTuChAONES B0 z) ∧
    (sr2lnkrtTuChAID B0 z + (z.nT + 1) ≤ sr2lnkrtTuChACN B0 z ∧ sr2lnkrtTuChACN B0 z + z.nT ≤ sr2lnkrtTuChAONES B0 z) ∧
    (sr2lnkrtTuChAID B0 z + (z.nT + 1) ≤ sr2lnkrtTuChACJ B0 z ∧ sr2lnkrtTuChACJ B0 z + z.nT ≤ sr2lnkrtTuChAONES B0 z) := by
  simp only [sr2lnkrtTuChAONES, sr2lnkrtTuChACJ, sr2lnkrtTuChACN, sr2lnkrtTuChACR]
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
# Nested kind RAM, wTups: a column stage at the layout (`ModSr2LayNestedKindRamTuInC`)

Prefix `sr2lnkrtTuInC`. **`sr2lnkrtTuInCW_meets`**: `sr2lnkrtTuPtMW_meets` instantiated at the common header
(`sr2lnkrtTuHvL h 0 0 0`), for ANY output table `A` (`Cx Ck Cb Cl Ck1`) and ANY column body (`hcol` =
`sr2lnkrtTuPtSW_x / _l / _k / _b / _k1` supplied by the assembly); header slots `sREP sEDGE sPOOL`; the frame from
the context.
-/

namespace APSPResearch.Modular.SharedRows

open Light


set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuInCW_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 μ : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm) (hx : Sr2lnkrtTuExt PB D B0 E μ0 μ)
    {H A : ℕ} (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ A ∧ A + h.nT ≤ E) (hHA : H + sr2lnkrtTuLayK ≤ A ∨ A + h.nT ≤ H)
    {body : Sr2lnkrexE}
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h 0 0 0).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuInCE h body)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (val : ℕ → ℕ) {tq : ℕ}
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuInCE h body) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h 0 0 0 s : ℕ) : ℤ) ≤ lim.word)
    (qf jf af a1f : ℕ → ℕ)
    (hμq : ∀ i < h.nT, μ (h.REP + i) = qf i) (hμj : ∀ i < h.nT, μ (h.EDGE + (qf i * 5 + 2)) = jf i)
    (hμa : ∀ i < h.nT, μ (h.EDGE + (qf i * 5 + 4)) = af i)
    (hμ1 : ∀ i < h.nT, μ (h.POOL + jf i) = a1f i)
    (oq : ∀ i < h.nT, Sr2lnkrtTuPtOk PB H sr2lnkrtTuLayK A h.nT (h.REP + i))
    (oj : ∀ i < h.nT, Sr2lnkrtTuPtOk PB H sr2lnkrtTuLayK A h.nT (h.EDGE + (qf i * 5 + 2)))
    (oa : ∀ i < h.nT, Sr2lnkrtTuPtOk PB H sr2lnkrtTuLayK A h.nT (h.EDGE + (qf i * 5 + 4)))
    (o1 : ∀ i < h.nT, Sr2lnkrtTuPtOk PB H sr2lnkrtTuLayK A h.nT (h.POOL + jf i))
    {M : ℕ} (hMW : (M : ℤ) ≤ lim.word)
    (hM : ∀ i < h.nT, i + qf i + jf i + af i + a1f i + 5 * qf i + 10 ≤ M)
    (hcol : ∀ i < h.nT, ∀ ν : ℕ → ℤ, ∀ {q j a a1 : ℕ},
      Sr2lnkrtTuPtRdW lim.word lim.space PB D ν ([H, PB, i] ++ sr2lnkrtTuHvL h 0 0 0)
        (3 + sr2lnkrtTuSlREP) (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL) h.REP h.EDGE h.POOL
        i q j a a1 M → a = af i → a1 = a1f i →
      Sr2lnkrexrH Λ lim.word lim.space PB D ν ([H, PB, i] ++ sr2lnkrtTuHvL h 0 0 0) h.P h.t h.Kc ks →
      Sr2lnkrexG lim.word lim.space PB D ν
        (sr2lnkrtTuPtE (3 + sr2lnkrtTuSlREP) (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL)
          (3 + (sr2lnkrtTuHvL h 0 0 0).length) body) ([H, PB, i] ++ sr2lnkrtTuHvL h 0 0 0)
        (val i) tq) :
    Meets lim P p d (sr2lake3sStArgs A h.nT H PB (sr2lnkrtTuHvL h 0 0 0)) μ
      (sr2lnkrtTuKT (sr2lnkrtTuHvL h 0 0 0).length h.nT (tq + 80 * (sr2lnkrtTuHvL h 0 0 0).length))
      (sr2lnkrtTuKPost PB D A h.nT H (sr2lnkrtTuHvL h 0 0 0) val μ) := by
  have hg := fun s (hs : s < sr2lnkrtTuLayK) => sr2lnkrtTuHvL_getD h 0 0 0 s hs
  have hlen := sr2lnkrtTuHvL_len h 0 0 0
  have Fm : Sr2lnkrtTuFrame Λ lim.word lim.space PB D A h.nT H (sr2lnkrtTuHvL h 0 0 0).length
      (fun s => (sr2lnkrtTuHvL h 0 0 0).getD s 0) μ h.P h.t h.Kc ks h.FR h.nTg h.nF h.nB Dm dg
      sr2lnkrtTuSlP sr2lnkrtTuSlt sr2lnkrtTuSlK sr2lnkrtTuSlFR sr2lnkrtTuSlnT sr2lnkrtTuSlnF
      sr2lnkrtTuSlnB := by
    rw [hlen, sr2lnkrtTuHvL_fun]; exact C.frame hx hAr hH 0 0 0
  refine sr2lnkrtTuPtMW_meets (sR := sr2lnkrtTuSlREP) (sE := sr2lnkrtTuSlEDGE)
    (sP := sr2lnkrtTuSlPOOL) hp hfp hq hdiv hpow hlog val (Or.inl (by have := C.EPB; omega))
    (by have := C.EPB; omega) hD hsp hsw hd (by rw [hlen]; have := C.BE; have := C.EPB; omega)
    (by rw [hlen]; exact hHA) (fun s hs => by rw [hlen] at hs; rw [hg s hs]; exact hvW s hs)
    (by rw [hlen]; decide) (by rw [hlen]; decide) (by rw [hlen]; decide)
    (by rw [hg _ (by decide)]; rfl) (by rw [hg _ (by decide)]; rfl) (by rw [hg _ (by decide)]; rfl)
    qf jf af a1f hμq hμj hμa hμ1 oq oj oa o1 hMW hM Fm hcol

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
# Nested kind RAM, wTups chain A: a column stage from the REP cells (`ModSr2LayNestedKindRamTuChACol`)

Prefix `sr2lnkrtTuChACol`. **`sr2lnkrtTuChAColW_meets`**: `sr2lnkrtTuInCW_meets` with its eight memory hypotheses discharged by
`sr2lnkrtTuChCol_data` from the start-memory facts `Sr2lnkrtTuColSrc`, `Sr2lnkrtTuExt` and the REP cells `hREP`.
Any column `A ∈ {Cx Ck Cb Cl Ck1}` and any column body `hcol` (`sr2lnkrtTuPtSW_x/_l/_k/_b/_k1`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuChAColW_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 μ : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm) (hx : Sr2lnkrtTuExt PB D B0 E μ0 μ)
    {H A : ℕ} (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ A ∧ A + h.nT ≤ E) (hHA : H + sr2lnkrtTuLayK ≤ A ∨ A + h.nT ≤ H)
    {body : Sr2lnkrexE}
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h 0 0 0).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuInCE h body)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (val : ℕ → ℕ) {tq : ℕ}
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuInCE h body) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h 0 0 0 s : ℕ) : ℤ) ≤ lim.word)
    (qf jf af a1f : ℕ → ℕ) (S : Sr2lnkrtTuColSrc PB B0 E μ0 h qf jf af a1f)
    (hREP : ∀ i < h.nT, μ (h.REP + i) = qf i)
    (hRP : h.REP + h.nT ≤ PB) (hRH : h.REP + h.nT ≤ H ∨ H + sr2lnkrtTuLayK ≤ h.REP)
    (hRA : h.REP + h.nT ≤ A ∨ A + h.nT ≤ h.REP)
    {M : ℕ} (hMW : (M : ℤ) ≤ lim.word)
    (hM : ∀ i < h.nT, i + qf i + jf i + af i + a1f i + 5 * qf i + 10 ≤ M)
    (hcol : ∀ i < h.nT, ∀ ν : ℕ → ℤ, ∀ {q j a a1 : ℕ},
      Sr2lnkrtTuPtRdW lim.word lim.space PB D ν ([H, PB, i] ++ sr2lnkrtTuHvL h 0 0 0)
        (3 + sr2lnkrtTuSlREP) (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL) h.REP h.EDGE h.POOL
        i q j a a1 M → a = af i → a1 = a1f i →
      Sr2lnkrexrH Λ lim.word lim.space PB D ν ([H, PB, i] ++ sr2lnkrtTuHvL h 0 0 0) h.P h.t h.Kc ks →
      Sr2lnkrexG lim.word lim.space PB D ν
        (sr2lnkrtTuPtE (3 + sr2lnkrtTuSlREP) (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL)
          (3 + (sr2lnkrtTuHvL h 0 0 0).length) body) ([H, PB, i] ++ sr2lnkrtTuHvL h 0 0 0)
        (val i) tq) :
    Meets lim P p d (sr2lake3sStArgs A h.nT H PB (sr2lnkrtTuHvL h 0 0 0)) μ
      (sr2lnkrtTuKT (sr2lnkrtTuHvL h 0 0 0).length h.nT (tq + 80 * (sr2lnkrtTuHvL h 0 0 0).length))
      (sr2lnkrtTuKPost PB D A h.nT H (sr2lnkrtTuHvL h 0 0 0) val μ) := by
  obtain ⟨hμq, hμj, hμa, hμ1, oq, oj, oa, o1⟩ :=
    sr2lnkrtTuChCol_data S hx hH hAr hRP hRH hRA hREP
  exact sr2lnkrtTuInCW_meets C hx hH hAr hHA hp hfp hq hdiv hpow hlog val hD hsp hsw hd hvW qf jf af a1f
    hμq hμj hμa hμ1 oq oj oa o1 hMW hM hcol

set_option maxHeartbeats 2000000 in
/-- **The donor-address column `Cd`** (`dw τ = DWE + REP[τ] * nW`) at the layout. -/
theorem sr2lnkrtTuChACdW_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 μ : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm) (hx : Sr2lnkrtTuExt PB D B0 E μ0 μ)
    {H : ℕ} (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ h.Cd ∧ h.Cd + h.nT ≤ E) (hHA : H + sr2lnkrtTuLayK ≤ h.Cd ∨ h.Cd + h.nT ≤ H)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h 0 0 0).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog
      (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL h 0 0 0).length (sr2lnkrtTuPtE (3 + sr2lnkrtTuSlREP)
        (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL) (3 + (sr2lnkrtTuHvL h 0 0 0).length)
        (sr2lnkrtTuPtDE sr2lnkrtTuSlDWE sr2lnkrtTuSlnW (3 + (sr2lnkrtTuHvL h 0 0 0).length))))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL h 0 0 0).length (sr2lnkrtTuPtE (3 + sr2lnkrtTuSlREP)
        (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL) (3 + (sr2lnkrtTuHvL h 0 0 0).length)
        (sr2lnkrtTuPtDE sr2lnkrtTuSlDWE sr2lnkrtTuSlnW (3 + (sr2lnkrtTuHvL h 0 0 0).length)))) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h 0 0 0 s : ℕ) : ℤ) ≤ lim.word)
    (qf jf af a1f : ℕ → ℕ) (S : Sr2lnkrtTuColSrc PB B0 E μ0 h qf jf af a1f)
    (hREP : ∀ i < h.nT, μ (h.REP + i) = qf i)
    (hRP : h.REP + h.nT ≤ PB) (hRH : h.REP + h.nT ≤ H ∨ H + sr2lnkrtTuLayK ≤ h.REP)
    (hRA : h.REP + h.nT ≤ h.Cd ∨ h.Cd + h.nT ≤ h.REP)
    {M : ℕ} (hMW : (M : ℤ) ≤ lim.word)
    (hM : ∀ i < h.nT, i + qf i + jf i + af i + a1f i + 5 * qf i + 10 ≤ M)
    (hMd : ∀ i < h.nT, h.DWE + h.nW + qf i * h.nW + (3 + sr2lnkrtTuLayK) + qf i ≤ M) :
    Meets lim P p d (sr2lake3sStArgs h.Cd h.nT H PB (sr2lnkrtTuHvL h 0 0 0)) μ
      (sr2lnkrtTuKT (sr2lnkrtTuHvL h 0 0 0).length h.nT
        ((20 + 15 + 15 + 20 + 15 + 600) + 80 * (sr2lnkrtTuHvL h 0 0 0).length))
      (sr2lnkrtTuKPost PB D h.Cd h.nT H (sr2lnkrtTuHvL h 0 0 0) (fun i => h.DWE + qf i * h.nW) μ) := by
  have hg := fun s (hs : s < sr2lnkrtTuLayK) => sr2lnkrtTuHvL_getD h 0 0 0 s hs
  have hlen := sr2lnkrtTuHvL_len h 0 0 0
  obtain ⟨hμq, hμj, hμa, hμ1, oq, oj, oa, o1⟩ :=
    sr2lnkrtTuChCol_data S hx hH hAr hRP hRH hRA hREP
  have hPB := C.EPB
  have hBE := C.BE
  refine sr2lnkrtTuPtDW_meets (sR := sr2lnkrtTuSlREP) (sE := sr2lnkrtTuSlEDGE) (sP := sr2lnkrtTuSlPOOL)
    (sD := sr2lnkrtTuSlDWE) (snW := sr2lnkrtTuSlnW) hp hfp hq hdiv hpow hlog _ (Or.inl (by omega))
    (by omega) hD hsp hsw hd (by rw [hlen]; omega) (by rw [hlen]; exact hHA)
    (fun s hs => by rw [hlen] at hs; rw [hg s hs]; exact hvW s hs)
    (by rw [hlen]; decide) (by rw [hlen]; decide) (by rw [hlen]; decide)
    (by rw [hg _ (by decide)]; rfl) (by rw [hg _ (by decide)]; rfl) (by rw [hg _ (by decide)]; rfl)
    qf jf af a1f hμq hμj hμa hμ1 oq oj oa o1 hMW hM (by rw [hlen]; decide) (by rw [hlen]; decide)
    (by rw [hg _ (by decide)]; rfl) (by rw [hg _ (by decide)]; rfl) ?_ (fun i hi => rfl)
  intro i hi
  rw [hlen]; exact hMd i hi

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
# Nested kind RAM, wTups chain A, `W` copies of the column stages (`ModSr2LayNestedKindRamTuAsW12`)

`sr2lnkrtTuChAS_colW`, `sr2lnkrtTuChAS_cdW`: as `_col`, `_cd` with `hM` replaced by the ATOM-only bound
`i + qf i + jf i + af i + a1f i + 5 qf i + 10 ≤ Mw` (and `hcol` over `Sr2lnkrtTuPtRdW`; build it with `sr2lnkrtTuPtSW_*`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 4000000 in
/-- **A column stage** (`Cx Ck Cb Cl Ck1`): any column address `A` in the layout, any column body. -/
theorem sr2lnkrtTuChAS_colW {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ} {z : Sr2lnkrtTuSz}
    {Λ : Sr2lnkrexrL} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm) (hnT : h.nT = z.nT)
    (hREPz : h.REP = sr2lnkrtTuLayREP B0 z)
    {p A : ℕ} {body : Sr2lnkrexE} {val : ℕ → ℕ} {tq M : ℕ} {qf jf af a1f : ℕ → ℕ} {done : List Sr2lnkrtTuChATab}
    (hmem : (sr2lnkrtTuLayREP B0 z, z.nT, qf) ∈ done)
    (hAr : B0 ≤ A ∧ A + h.nT ≤ E) (hAH : sr2lnkrtTuLayCx B0 z ≤ A) (hAP : A + h.nT ≤ PB)
    (hdis : ∀ t ∈ done, Sr2lnkrtTuChACDisj PB D
      ⟨p, A, h.nT, B0, sr2lnkrtTuHvL h 0 0 0, val,
        sr2lnkrtTuKT (sr2lnkrtTuHvL h 0 0 0).length h.nT (tq + 80 * (sr2lnkrtTuHvL h 0 0 0).length)⟩ t)
    (Pr : Sr2lnkrtTuChAPr P D (sr2lnkrtTuHvL h 0 0 0).length p (sr2lnkrtTuPtE (3 + sr2lnkrtTuSlREP)
      (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL) (3 + (sr2lnkrtTuHvL h 0 0 0).length) body))
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h 0 0 0 s : ℕ) : ℤ) ≤ lim.word)
    (S : Sr2lnkrtTuColSrc PB B0 E μ0 h qf jf af a1f)
    (hRP : h.REP + h.nT ≤ PB) {Mw : ℕ} (hMW : (Mw : ℤ) ≤ lim.word)
    (hM : ∀ i < h.nT, i + qf i + jf i + af i + a1f i + 5 * qf i + 10 ≤ Mw)
    (hcol : ∀ i < h.nT, ∀ ν : ℕ → ℤ, ∀ {q j a a1 : ℕ},
      Sr2lnkrtTuPtRdW lim.word lim.space PB D ν ([B0, PB, i] ++ sr2lnkrtTuHvL h 0 0 0)
        (3 + sr2lnkrtTuSlREP) (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL) h.REP h.EDGE h.POOL
        i q j a a1 Mw → a = af i → a1 = a1f i →
      Sr2lnkrexrH Λ lim.word lim.space PB D ν ([B0, PB, i] ++ sr2lnkrtTuHvL h 0 0 0) h.P h.t h.Kc ks →
      Sr2lnkrexG lim.word lim.space PB D ν
        (sr2lnkrtTuPtE (3 + sr2lnkrtTuSlREP) (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL)
          (3 + (sr2lnkrtTuHvL h 0 0 0).length) body) ([B0, PB, i] ++ sr2lnkrtTuHvL h 0 0 0)
        (val i) tq) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, h.nT, B0, sr2lnkrtTuHvL h 0 0 0, val,
        sr2lnkrtTuKT (sr2lnkrtTuHvL h 0 0 0).length h.nT (tq + 80 * (sr2lnkrtTuHvL h 0 0 0).length)⟩ done := by
  have hlen := sr2lnkrtTuHvL_len h 0 0 0
  have hg := fun s (hs : s < sr2lnkrtTuLayK) => sr2lnkrtTuHvL_getD h 0 0 0 s hs
  have hc := sr2lnkrtTuLay_mono B0 z
  have hBE := C.BE
  have hREPr : sr2lnkrtTuLayREP B0 z + z.nT ≤ sr2lnkrtTuLayCx B0 z := hc.2.2.2.2.1
  have hvW' : ∀ s < (sr2lnkrtTuHvL h 0 0 0).length, (((sr2lnkrtTuHvL h 0 0 0).getD s 0 : ℕ) : ℤ) ≤ lim.word :=
    fun s hs => by rw [hlen] at hs; rw [hg s hs]; exact hvW s hs
  dsimp only [Sr2lnkrtTuChAStuff]
  refine ⟨fun μ hx hh => ?_, ?_, hAr, ?_, hdis⟩
  · have hREP : ∀ i < h.nT, μ (h.REP + i) = qf i := fun i hi => by
      rw [hREPz]; exact hh _ hmem i (by show i < z.nT; omega)
    obtain ⟨fp, q, iDiv, iPow, iLog, hp, hfp, hq, hdiv, hpow, hlog, hD⟩ := Pr
    exact sr2lnkrtTuChAColW_meets (lim := lim) (P := P) (p := p) (d := d + 1) (D := D) C hx
      (A := A) (H := B0) ⟨le_rfl, by omega⟩ ⟨hAr.1, by omega⟩ (Or.inl (by omega)) hp hfp hq hdiv hpow hlog val hD hsp hsw
      (by omega) hvW qf jf af a1f S hREP hRP (Or.inr (by omega)) (Or.inl (by omega)) hMW hM hcol
  · exact sr2lnkrtTuChAS_seqOk (M := lim.space) hsw (by omega) (by omega) (by omega) (by omega) hvW'
  · refine ⟨le_rfl, by rw [hlen]; omega⟩

set_option maxHeartbeats 4000000 in
/-- **The `Cd` column stage** (`dw τ = DWE + REP[τ] * nW`). -/
theorem sr2lnkrtTuChAS_cdW {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ} {z : Sr2lnkrtTuSz}
    {Λ : Sr2lnkrexrL} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm) (hnT : h.nT = z.nT) (hE : E = sr2lnkrtTuChAE B0 z)
    (hREPz : h.REP = sr2lnkrtTuLayREP B0 z) (hCdz : h.Cd = sr2lnkrtTuLayCd B0 z)
    {p : ℕ} {qf jf af a1f : ℕ → ℕ} {done : List Sr2lnkrtTuChATab}
    (hmem : (sr2lnkrtTuLayREP B0 z, z.nT, qf) ∈ done)
    (hdis : ∀ t ∈ done, Sr2lnkrtTuChACDisj PB D
      ⟨p, h.Cd, h.nT, B0, sr2lnkrtTuHvL h 0 0 0, fun i => h.DWE + qf i * h.nW,
        sr2lnkrtTuKT (sr2lnkrtTuHvL h 0 0 0).length h.nT
          ((20 + 15 + 15 + 20 + 15 + 600) + 80 * (sr2lnkrtTuHvL h 0 0 0).length)⟩ t)
    (Pr : Sr2lnkrtTuChAPr P D (sr2lnkrtTuHvL h 0 0 0).length p (sr2lnkrtTuPtE (3 + sr2lnkrtTuSlREP)
      (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL) (3 + (sr2lnkrtTuHvL h 0 0 0).length)
      (sr2lnkrtTuPtDE sr2lnkrtTuSlDWE sr2lnkrtTuSlnW (3 + (sr2lnkrtTuHvL h 0 0 0).length))))
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h 0 0 0 s : ℕ) : ℤ) ≤ lim.word)
    (S : Sr2lnkrtTuColSrc PB B0 E μ0 h qf jf af a1f)
    (hRP : h.REP + h.nT ≤ PB) {Mw : ℕ} (hMW : (Mw : ℤ) ≤ lim.word)
    (hM : ∀ i < h.nT, i + qf i + jf i + af i + a1f i + 5 * qf i + 10 ≤ Mw)
    (hMd : ∀ i < h.nT, h.DWE + h.nW + qf i * h.nW + (3 + sr2lnkrtTuLayK) + qf i ≤ Mw) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, h.Cd, h.nT, B0, sr2lnkrtTuHvL h 0 0 0, fun i => h.DWE + qf i * h.nW,
        sr2lnkrtTuKT (sr2lnkrtTuHvL h 0 0 0).length h.nT
          ((20 + 15 + 15 + 20 + 15 + 600) + 80 * (sr2lnkrtTuHvL h 0 0 0).length)⟩ done := by
  have hlen := sr2lnkrtTuHvL_len h 0 0 0
  have hg := fun s (hs : s < sr2lnkrtTuLayK) => sr2lnkrtTuHvL_getD h 0 0 0 s hs
  have hc := sr2lnkrtTuLay_mono B0 z
  have hcc := sr2lnkrtTuChAS_cols B0 z
  have hBE := C.BE
  have hE' := sr2lnkrtTuChAE_eq B0 z
  have hEPB := C.EPB
  have hvW' : ∀ s < (sr2lnkrtTuHvL h 0 0 0).length, (((sr2lnkrtTuHvL h 0 0 0).getD s 0 : ℕ) : ℤ) ≤ lim.word :=
    fun s hs => by rw [hlen] at hs; rw [hg s hs]; exact hvW s hs
  dsimp only [Sr2lnkrtTuChAStuff]
  refine ⟨fun μ hx hh => ?_, ?_, ?_, ?_, hdis⟩
  · have hREP : ∀ i < h.nT, μ (h.REP + i) = qf i := fun i hi => by
      rw [hREPz]; exact hh _ hmem i (by show i < z.nT; omega)
    obtain ⟨fp, q, iDiv, iPow, iLog, hp, hfp, hq, hdiv, hpow, hlog, hD⟩ := Pr
    have hCd : sr2lnkrtTuLayCd B0 z + z.nT ≤ sr2lnkrtTuLayCk1 B0 z := by omega
    exact sr2lnkrtTuChACdW_meets (lim := lim) (P := P) (p := p) (d := d + 1) (D := D) C hx
      (H := B0) ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ (Or.inl (by omega)) hp hfp hq hdiv hpow hlog hD hsp hsw
      (by omega) hvW qf jf af a1f S hREP hRP (Or.inr (by omega)) (Or.inl (by omega)) hMW hM hMd
  · exact sr2lnkrtTuChAS_seqOk (M := lim.space) hsw (by omega) (by omega) (by omega) (by omega) hvW'
  · refine ⟨by omega, by omega⟩
  · refine ⟨le_rfl, by rw [hlen]; omega⟩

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
# Nested kind RAM, wTups package: front chain A numerics, column stages (`ModSr2LayNestedKindRamTuAsF6`)

Prefix `sr2lnkrtTuAsF`. Agent FN. `sr2lnkrtTuAsF_col` (stages Cx Ck Cb Cl Ck1) and `sr2lnkrtTuAsF_cd` (stage Cd): `Sr2lnkrtTuChAIG` from `FNum`
using AW's per-value copies `sr2lnkrtTuChAS_colW / _cdW` (word side goals: `Mw := S + 4000 Zb`, atoms `i qf jf af a1f ≤ Zb`).
Numeric side goals discharged: `hAr hAH hAP hRP hsp hsw hvW hMW hM hMd`, `hdis` (from `Good`). Kept: `C S hcol` (structural), `Pr`, data bounds
`hqf : qf τ < nE`, `jf af a1f ≤ Zb`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section
variable {W : ℤ} {S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz}
  {Ds : List Sr2lnkrexE}

theorem sr2lnkrtTuAsF_colLay (B0 : ℕ) (z : Sr2lnkrtTuSz) {A : ℕ}
    (hA : A = sr2lnkrtTuLayCx B0 z ∨ A = sr2lnkrtTuLayCk B0 z ∨ A = sr2lnkrtTuLayCb B0 z ∨
      A = sr2lnkrtTuLayCl B0 z ∨ A = sr2lnkrtTuLayCk1 B0 z) :
    B0 ≤ A ∧ A + z.nT ≤ sr2lnkrtTuChAE B0 z ∧ sr2lnkrtTuLayCx B0 z ≤ A := by
  have := sr2lnkrtTuLay_mono B0 z
  have h2 := sr2lnkrtTuAsF_lay_le B0 z
  simp only [sr2lnkrtTuChAE, sr2lnkrtTuChAONES, sr2lnkrtTuChACJ, sr2lnkrtTuChACN, sr2lnkrtTuChACR,
    sr2lnkrtTuChAID, sr2lnkrtTuLayEnd, sr2lnkrtTuLayJOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayVOF,
    sr2lnkrtTuLayRCL, sr2lnkrtTuLayMKX, sr2lnkrtTuLayMKT, sr2lnkrtTuLayNB, sr2lnkrtTuLayWB, sr2lnkrtTuLayDWE,
    sr2lnkrtTuLayCk1, sr2lnkrtTuLayCd, sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk, sr2lnkrtTuLayCx,
    sr2lnkrtTuLayREP, sr2lnkrtTuLayOJ, sr2lnkrtTuLayON, sr2lnkrtTuLayOW, sr2lnkrtTuLayH, sr2lnkrtTuLayK] at *
  generalize z.nE * z.nW = a at *
  generalize z.nW * z.totW = b at *
  generalize z.nW * z.totN = c at *
  generalize z.nI * z.totW = d at *
  omega



end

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
# Nested kind RAM, wTups: the DWE stage with LONG division (`ModSr2LayNestedKindRamTuAsQF1`)

Prefix `sr2lnkrtTuAsQF`. Agent QF. Fix of the quotient-linear time of the DWE fill: `i / nW`, `i % nW` now use
`sr2lnkrexmLdiv` / `sr2lnkrexmLmd` (polylog time).

* `sr2lnkrtTuAsQFB`: the new body (same as `sr2lnkrtTuChADwB` with the two divisions replaced).
* `sr2lnkrtTuAsQF_meets`, `sr2lnkrtTuAsQF_dweW`: as `sr2lnkrtTuChADwW_meets`, `sr2lnkrtTuChAS_dweW` with the extra hypothesis
  `hW16 : 16 * (n + nW + 2) ≤ lim.word` (`n = nE * nW`).
* EXACT TIME of the stage: `sr2lnkrtTuKT hv.length n (TQ + 80 * hv.length)` with
  `TQ = sr2lnkrtTuChADwTD .. nB + 2 * sr2lnkrexmLdT n nW + 2000`
  and `sr2lnkrexmLdT x y = 400 + srLog2Steps x + srLog2Steps y + (Nat.log2 x + 2) * (30 * Nat.log2 x + 700)` (polylog in `n`).
  Replaces `2 * (30 * M + 35) + 2000`; `M` remains only in word hypotheses.
-/

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexE

/-- **The body** (long division): `q, r, v', j, a₁` then the donor word at `ℓ = ℓ0 + 5`. -/
def sr2lnkrtTuAsQFB (Tab Meta WF WO HY : List ℕ) (FV FA FT FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (mo ℓ0 lW lE lPl lFR : ℕ) : Sr2lnkrexE :=
  .lett (sr2lnkrexmLdiv ℓ0 (.v 2) (.v lW))
  (.lett (sr2lnkrexmLmd (ℓ0 + 1) (.v 2) (.v lW))
  (.lett (.ld (.add (.v lE) (.add (.mul (.v ℓ0) (.c 5)) (.c 1))))
  (.lett (.ld (.add (.v lE) (.add (.mul (.v ℓ0) (.c 5)) (.c 2))))
  (.lett (.ld (.add (.v lPl) (.v (ℓ0 + 3))))
    (sr2lnkrtTuNxDwE Tab Meta WF WO HY FV FA FT FF (sr2lnkrtTuChADwΛ Λ (ℓ0 + 5)) mo (ℓ0 + 5) Λ.lP lFR
      (ℓ0 + 2) (ℓ0 + 4) (ℓ0 + 1))))))


namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The DWE body.** -/
theorem sr2lnkrtTuAsQF_G {Tab Meta WF WO HY : List ℕ} {FV FA FT FF : Sr2lnkrexrF}
    {Λ : Sr2lnkrexrL} {mo P t Kc FR nT nF nB : ℕ} {ks dg : ℕ → ℕ} {X wm M Dm Wm Rm : ℕ}
    {env : List ℕ} {ℓ0 lW lE lPl lFR nW EDG POOL i vv j a1 : ℕ} (hℓ : env.length = ℓ0)
    (H : Sr2lnkrtTuNxDwH W S PB D ν Tab Meta WF WO HY FV FA FT FF (sr2lnkrtTuChADwΛ Λ (ℓ0 + 5)) mo P t Kc FR
      nT nF nB ks dg X wm M Dm Wm Rm)
    (vP : Sr2lnkrtTuLvl env Λ.lP P) (vFR : Sr2lnkrtTuLvl env lFR FR) (vW : Sr2lnkrtTuLvl env lW nW)
    (vE : Sr2lnkrtTuLvl env lE EDG) (vPl : Sr2lnkrtTuLvl env lPl POOL) (vi : Sr2lnkrtTuLvl env 2 i)
    (hnW : nW = 3 * nB) (hnB0 : 0 < nB)
    (hv : ν (EDG + (i / nW * 5 + 1)) = vv) (hj : ν (EDG + (i / nW * 5 + 2)) = j) (ha1 : ν (POOL + j) = a1)
    (hSv : EDG + (i / nW * 5 + 1) < S) (hSj : EDG + (i / nW * 5 + 2) < S) (hS1 : POOL + j < S)
    (hOv : EDG + (i / nW * 5 + 1) < PB ∨ PB + D ≤ EDG + (i / nW * 5 + 1))
    (hOj : EDG + (i / nW * 5 + 2) < PB ∨ PB + D ≤ EDG + (i / nW * 5 + 2))
    (hO1 : POOL + j < PB ∨ PB + D ≤ POOL + j)
    {NN : ℕ} (hiN : i ≤ NN) (hW16 : ((16 * (NN + nW + 2) : ℕ) : ℤ) ≤ W)
    (hSW : (S : ℤ) ≤ W) (hM : i + nW + i / nW * 5 + vv + j + a1 + ℓ0 + 20 ≤ M)
    (hvX : vv ≤ X) (haX : a1 ≤ X) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuAsQFB Tab Meta WF WO HY FV FA FT FF Λ mo ℓ0 lW lE lPl lFR) env
      (sr2lnkrtTuNxDwV Tab Meta WF WO HY FV FA FT FF (sr2lnkrtTuChADwΛ Λ (ℓ0 + 5)) t Kc ks dg nT nF nB vv a1
        (i % nW))
      (sr2lnkrtTuChADwTD FV FA FT FF (sr2lnkrtTuChADwΛ Λ (ℓ0 + 5)) Tab Meta WF WO HY t Kc ks X wm Dm Rm nB
        + 2 * sr2lnkrexmLdT NN nW + 2000) := by
  subst hℓ
  have hWn : ∀ a : ℕ, (a ≤ M ∨ a < S) → (a : ℤ) ≤ W := fun a ha => by
    rcases ha with ha | ha
    · exact le_trans (by exact_mod_cast ha) H.MW
    · exact le_trans (by exact_mod_cast ha.le) hSW
  have hnW0 : 0 < nW := by omega
  have vat' : ∀ {e : List ℕ} {l y : ℕ}, Sr2lnkrtTuLvl e l y → (y ≤ M ∨ y < S) →
      Sr2lnkrexG W S PB D ν (.v l) e y 15 := fun h hy => vat h.1 h.2 (hWn _ hy)
  -- q
  have hW16' : ((16 * (i + nW + 2) : ℕ) : ℤ) ≤ W := le_trans
    (by exact_mod_cast (show 16 * (i + nW + 2) ≤ 16 * (NN + nW + 2) by omega)) hW16
  have gq := ldiv (ℓ := env.length) rfl (vat' vi (by omega)) (vat' (vW.app [i]) (by omega)) (by omega) hW16'
  have gq' : Sr2lnkrexG W S PB D ν (sr2lnkrexmLdiv env.length (.v 2) (.v lW)) env (i / nW) _ := gq
  -- r
  have gr := lmd (env := env ++ [i / nW]) (ℓ := env.length + 1) (by simp)
    (vat' (vi.app [i / nW]) (by omega)) (vat' ((vW.app [i / nW]).app [i]) (by omega)) (by omega) hW16'
  -- v'
  have e2 : env ++ [i / nW] ++ [i % nW] = env ++ [i / nW, i % nW] := by simp
  have gE1 := vat' (e := env ++ [i / nW, i % nW]) (vE.app _) (by omega)
  have gq1 : Sr2lnkrexG W S PB D ν (.v env.length) (env ++ [i / nW, i % nW]) (i / nW) 15 := by
    refine vat (by simp) ?_ (hWn _ (by omega))
    have := sr2lnkrexm_getD_app env [i / nW, i % nW] 0
    simpa using this
  have g5 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [i / nW, i % nW]) (n := 5)
    (hWn 5 (by omega))
  have g1 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [i / nW, i % nW]) (n := 1)
    (hWn 1 (by omega))
  have g2 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [i / nW, i % nW]) (n := 2)
    (hWn 2 (by omega))
  have gv := ldv (add gE1 (add (mul gq1 g5 (hWn _ (by omega))) g1 (hWn _ (by omega))) (hWn _ (by omega)))
    hSv hOv hv (hWn vv (by omega))
  have gE2 := vat' (e := env ++ [i / nW, i % nW, vv]) (vE.app _) (by omega)
  have gq2 : Sr2lnkrexG W S PB D ν (.v env.length) (env ++ [i / nW, i % nW, vv]) (i / nW) 15 := by
    refine vat (by simp) ?_ (hWn _ (by omega))
    have := sr2lnkrexm_getD_app env [i / nW, i % nW, vv] 0
    simpa using this
  have g5' := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [i / nW, i % nW, vv]) (n := 5)
    (hWn 5 (by omega))
  have g2' := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [i / nW, i % nW, vv]) (n := 2)
    (hWn 2 (by omega))
  have gj := ldv (add gE2 (add (mul gq2 g5' (hWn _ (by omega))) g2' (hWn _ (by omega))) (hWn _ (by omega)))
    hSj hOj hj (hWn j (by omega))
  have gP := vat' (e := env ++ [i / nW, i % nW, vv, j]) (vPl.app _) (by omega)
  have gjj : Sr2lnkrexG W S PB D ν (.v (env.length + 3)) (env ++ [i / nW, i % nW, vv, j]) j 15 := by
    refine vat (by simp) ?_ (hWn _ (by omega))
    have := sr2lnkrexm_getD_app env [i / nW, i % nW, vv, j] 3
    simpa using this
  have ga1 := ldv (add gP gjj (hWn _ (by omega))) hS1 hO1 ha1 (hWn a1 (by omega))
  -- the donor word
  have hl : (env ++ [i / nW, i % nW, vv, j, a1]).length = env.length + 5 := by simp
  have G5 : ∀ k (hk : k < 5) {y : ℕ}, [i / nW, i % nW, vv, j, a1].getD k 0 = y →
      env.length + k < env.length + 5 ∧ (env ++ [i / nW, i % nW, vv, j, a1]).getD (env.length + k) 0 = y :=
    fun k hk y hy => ⟨by omega, by rw [sr2lnkrexm_getD_app]; exact hy⟩
  have B5 : ∀ {k y : ℕ}, Sr2lnkrtTuLvl env k y →
      k < env.length + 5 ∧ (env ++ [i / nW, i % nW, vv, j, a1]).getD k 0 = y := fun h =>
    ⟨by have := h.1; omega, by rw [sr2lnkrexm_getD_left _ h.1]; exact h.2⟩
  have gd := sr2lnkrtTuNx_dw (ℓ := env.length + 5) (lP := Λ.lP) (lFR := lFR) (lv := env.length + 2)
    (la := env.length + 4) (lr := env.length + 1) (vv := vv) (a := a1) (r := i % nW) H hl rfl rfl rfl
    (B5 vP) (B5 vFR) (G5 2 (by omega) rfl) (G5 4 (by omega) rfl) (G5 1 (by omega) rfl)
    (by have := Nat.mod_lt i hnW0; omega) hvX haX
  have all := lett gq' (lett (by simpa using gr) (lett (by simpa using gv) (lett (by simpa using gj)
    (lett (by simpa using ga1) (by simpa using gd)))))
  refine all.mono ?_
  have ds1 := sr2lnkrexm_ldT_mono (x := i) (y := nW) hiN (le_refl nW)
  unfold sr2lnkrtTuChADwTD
  omega

end Sr2lnkrexG


set_option maxHeartbeats 4000000 in
/-- **The DWE fill stage.** `hcells`: the parameter / frame cells are kept by the rounds. -/
theorem sr2lnkrtTuAsQF_meets {lim : Limits} {Pr : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {hv : List ℕ} {sW sE sPl sFR sP : ℕ} {Tab Meta WF WO HY : List ℕ} {FV FA FT FF : Sr2lnkrexrF}
    {Λ : Sr2lnkrexrL} {mo P t Kc FR nT nF nB : ℕ} {ks dg : ℕ → ℕ} {X wm M Dm Wm Rm : ℕ}
    (hp : Pr[p]? = some (sr2lake3sStBody fp hv.length))
    (hfp : Pr[fp]? = some (sr2lake3FillBody q))
    (hq : Pr[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuKPhE 0 hv.length
      (sr2lnkrtTuAsQFB Tab Meta WF WO HY FV FA FT FF Λ mo (3 + hv.length) (3 + sW) (3 + sE) (3 + sPl) (3 + sFR)))))
    (hdiv : Pr[iDiv]? = some srDivNatBody) (hpow : Pr[iPow]? = some paPow2Body)
    (hlog : Pr[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A n H PB : ℕ} (val : ℕ → ℕ)
    (hAO : A + n ≤ PB ∨ PB + D ≤ A) (hAS : A + n ≤ lim.space)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuKPhE 0 hv.length
      (sr2lnkrtTuAsQFB Tab Meta WF WO HY FV FA FT FF Λ mo (3 + hv.length) (3 + sW) (3 + sE) (3 + sPl) (3 + sFR))) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hHP : H + hv.length ≤ PB) (hHA : H + hv.length ≤ A ∨ A + n ≤ H)
    (hvW : ∀ s < hv.length, ((hv.getD s 0 : ℕ) : ℤ) ≤ lim.word)
    (hsW : sW < hv.length) (hsE : sE < hv.length) (hsPl : sPl < hv.length) (hsFR : sFR < hv.length)
    (hsP : sP < hv.length) (hlP : Λ.lP = 3 + sP)
    {nW EDG POOL : ℕ} (hvW' : hv.getD sW 0 = nW) (hvE : hv.getD sE 0 = EDG) (hvPl : hv.getD sPl 0 = POOL)
    (hvFR : hv.getD sFR 0 = FR) (hvP : hv.getD sP 0 = P)
    (hnW : nW = 3 * nB) (hnB0 : 0 < nB)
    (vf jf a1f : ℕ → ℕ)
    (hμv : ∀ i < n, μ (EDG + (i / nW * 5 + 1)) = vf i) (hμj : ∀ i < n, μ (EDG + (i / nW * 5 + 2)) = jf i)
    (hμ1 : ∀ i < n, μ (POOL + jf i) = a1f i)
    (ov : ∀ i < n, Sr2lnkrtTuPtOk PB H hv.length A n (EDG + (i / nW * 5 + 1)))
    (oj : ∀ i < n, Sr2lnkrtTuPtOk PB H hv.length A n (EDG + (i / nW * 5 + 2)))
    (o1 : ∀ i < n, Sr2lnkrtTuPtOk PB H hv.length A n (POOL + jf i))
    (hS : PB ≤ lim.space) (hW16 : ((16 * (n + nW + 2) : ℕ) : ℤ) ≤ lim.word)
    (hM : ∀ i < n, i + nW + i / nW * 5 + vf i + jf i + a1f i + (3 + hv.length) + 20 ≤ M)
    (hX : ∀ i < n, vf i ≤ X ∧ a1f i ≤ X)
    (hcells : ∀ x, Sr2lnkrtTuChADwCells P mo Λ.kOff Λ.G FR (nB * (nT + nF)) x →
      sr2lnkrtTuXzO PB D x ∧ (x < H ∨ H + hv.length ≤ x) ∧ (x < A ∨ A + n ≤ x))
    (H0 : Sr2lnkrtTuNxDwH lim.word lim.space PB D μ Tab Meta WF WO HY FV FA FT FF
      (sr2lnkrtTuChADwΛ Λ (3 + hv.length + 5)) mo P t Kc FR nT nF nB ks dg X wm M Dm Wm Rm)
    (hval : ∀ i < n, val i = sr2lnkrtTuNxDwV Tab Meta WF WO HY FV FA FT FF
      (sr2lnkrtTuChADwΛ Λ (3 + hv.length + 5)) t Kc ks dg nT nF nB (vf i) (a1f i) (i % nW)) :
    Meets lim Pr p d (sr2lake3sStArgs A n H PB hv) μ
      (sr2lnkrtTuKT hv.length n
        ((sr2lnkrtTuChADwTD FV FA FT FF (sr2lnkrtTuChADwΛ Λ (3 + hv.length + 5)) Tab Meta WF WO HY t Kc ks X wm Dm Rm nB
          + 2 * sr2lnkrexmLdT n nW + 2000) + 80 * hv.length))
      (sr2lnkrtTuKPost PB D A n H hv val μ) := by
  refine sr2lnkrtTuKPm_meets (b := sr2lnkrtTuAsQFB Tab Meta WF WO HY FV FA FT FF Λ mo (3 + hv.length)
    (3 + sW) (3 + sE) (3 + sPl) (3 + sFR)) hp hfp hq hdiv hpow hlog val hAO hAS hD hsp hsw hd hHP hHA hvW ?_
  intro i hi ν hν
  have hlen : ([H, PB, i] ++ hv).length = 3 + hv.length := by simp; omega
  have lv : ∀ s, s < hv.length → ∀ y, hv.getD s 0 = y →
      Sr2lnkrtTuLvl ([H, PB, i] ++ hv) (3 + s) y := fun s hs y hy => by
    refine ⟨by simp; omega, ?_⟩
    have := sr2lnkrexm_getD_app [H, PB, i] hv s
    rw [← hy]; simpa using this
  have kv := sr2lnkrtTuPtN_keep hν hi.le (ov i hi)
  have kj := sr2lnkrtTuPtN_keep hν hi.le (oj i hi)
  have k1 := sr2lnkrtTuPtN_keep hν hi.le (o1 i hi)
  have hk : ∀ x, Sr2lnkrtTuChADwCells P mo Λ.kOff Λ.G FR (nB * (nT + nF)) x → ν x = μ x := fun x hx =>
    hν.2.2 x (hcells x hx).1 (hcells x hx).2.1 (by rcases (hcells x hx).2.2 with h | h <;> [left; right] <;> omega)
  have Hν := H0.xfer (ν' := ν) (hk _ (Or.inl rfl)) (hk _ (Or.inr (Or.inl rfl)))
    (hk _ (Or.inr (Or.inr (Or.inl rfl)))) (hk _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    (hk _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    (fun g hg => hk _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, hg, rfl⟩)))))))
    (fun i hi => hk _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩)))))))
  have := Sr2lnkrexG.sr2lnkrtTuAsQF_G (env := [H, PB, i] ++ hv) (ℓ0 := 3 + hv.length) hlen Hν
    (by rw [hlP]; exact lv sP hsP P hvP) (lv sFR hsFR FR hvFR) (lv sW hsW nW hvW') (lv sE hsE EDG hvE)
    (lv sPl hsPl POOL hvPl) ⟨by simp, by simp⟩ hnW hnB0 (by rw [kv, hμv i hi]) (by rw [kj, hμj i hi])
    (by rw [k1, hμ1 i hi]) (by have := (ov i hi).1; omega) (by have := (oj i hi).1; omega)
    (by have := (o1 i hi).1; omega) (Or.inl (ov i hi).1) (Or.inl (oj i hi).1) (Or.inl (o1 i hi).1)
    (NN := n) hi.le hW16 hsw (hM i hi) (hX i hi).1 (hX i hi).2
  rw [hval i hi]
  exact this



set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAsQF_dweW {lim : Limits} {Pr : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {PB B0 E : ℕ} {μ0 : ℕ → ℤ} {z : Sr2lnkrtTuSz} (hE : E = sr2lnkrtTuChAE B0 z) (hEPB : E ≤ PB)
    {hv : List ℕ} {sW sE sPl sFR sP : ℕ} {Tab Meta WF WO HY : List ℕ} {FV FA FT FF : Sr2lnkrexrF}
    {Λ : Sr2lnkrexrL} {mo P t Kc FR nT nF nB : ℕ} {ks dg : ℕ → ℕ} {X wm M Dm Wm Rm : ℕ}
    (hp : Pr[p]? = some (sr2lake3sStBody fp hv.length))
    (hfp : Pr[fp]? = some (sr2lake3FillBody q))
    (hq : Pr[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuKPhE 0 hv.length
      (sr2lnkrtTuAsQFB Tab Meta WF WO HY FV FA FT FF Λ mo (3 + hv.length) (3 + sW) (3 + sE) (3 + sPl) (3 + sFR)))))
    (hdiv : Pr[iDiv]? = some srDivNatBody) (hpow : Pr[iPow]? = some paPow2Body)
    (hlog : Pr[iLog]? = some srLog2Body) {n : ℕ} (hn : n = z.nE * z.nW) (val : ℕ → ℕ)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuKPhE 0 hv.length
      (sr2lnkrtTuAsQFB Tab Meta WF WO HY FV FA FT FF Λ mo (3 + hv.length) (3 + sW) (3 + sE) (3 + sPl) (3 + sFR))) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hhv : hv.length = sr2lnkrtTuLayK)
    (hvW : ∀ s < hv.length, ((hv.getD s 0 : ℕ) : ℤ) ≤ lim.word)
    (hsW : sW < hv.length) (hsE : sE < hv.length) (hsPl : sPl < hv.length) (hsFR : sFR < hv.length)
    (hsP : sP < hv.length) (hlP : Λ.lP = 3 + sP)
    {nW EDG POOL : ℕ} (hvW' : hv.getD sW 0 = nW) (hvE : hv.getD sE 0 = EDG) (hvPl : hv.getD sPl 0 = POOL)
    (hvFR : hv.getD sFR 0 = FR) (hvP : hv.getD sP 0 = P)
    (hnW : nW = 3 * nB) (hnB0 : 0 < nB)
    (vf jf a1f : ℕ → ℕ)
    (ov : ∀ i < n, Sr2lnkrtTuPtOk PB B0 hv.length (sr2lnkrtTuLayDWE B0 z) n (EDG + (i / nW * 5 + 1)))
    (oj : ∀ i < n, Sr2lnkrtTuPtOk PB B0 hv.length (sr2lnkrtTuLayDWE B0 z) n (EDG + (i / nW * 5 + 2)))
    (o1 : ∀ i < n, Sr2lnkrtTuPtOk PB B0 hv.length (sr2lnkrtTuLayDWE B0 z) n (POOL + jf i))
    (hW16 : ((16 * (n + nW + 2) : ℕ) : ℤ) ≤ lim.word)
    (hM : ∀ i < n, i + nW + i / nW * 5 + vf i + jf i + a1f i + (3 + hv.length) + 20 ≤ M)
    (hX : ∀ i < n, vf i ≤ X ∧ a1f i ≤ X)
    (hcells : ∀ x, Sr2lnkrtTuChADwCells P mo Λ.kOff Λ.G FR (nB * (nT + nF)) x →
      sr2lnkrtTuXzO PB D x ∧ (x < B0 ∨ B0 + hv.length ≤ x) ∧
        (x < sr2lnkrtTuLayDWE B0 z ∨ sr2lnkrtTuLayDWE B0 z + n ≤ x))
    (hmem : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ →
      (∀ i < n, μ (EDG + (i / nW * 5 + 1)) = vf i) ∧ (∀ i < n, μ (EDG + (i / nW * 5 + 2)) = jf i) ∧
      (∀ i < n, μ (POOL + jf i) = a1f i) ∧
      Sr2lnkrtTuNxDwH lim.word lim.space PB D μ Tab Meta WF WO HY FV FA FT FF
        (sr2lnkrtTuChADwΛ Λ (3 + hv.length + 5)) mo P t Kc FR nT nF nB ks dg X wm M Dm Wm Rm)
    (hval : ∀ i < n, val i = sr2lnkrtTuNxDwV Tab Meta WF WO HY FV FA FT FF
      (sr2lnkrtTuChADwΛ Λ (3 + hv.length + 5)) t Kc ks dg nT nF nB (vf i) (a1f i) (i % nW))
    {done : List Sr2lnkrtTuChATab}
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧
      (t.1 + t.2.1 ≤ sr2lnkrtTuLayDWE B0 z ∨ sr2lnkrtTuLayDWE B0 z + n ≤ t.1)) :
    Sr2lnkrtTuChAStuff lim Pr d PB D B0 E μ0
      ⟨p, sr2lnkrtTuLayDWE B0 z, n, B0, hv, val,
        sr2lnkrtTuKT hv.length n
          ((sr2lnkrtTuChADwTD FV FA FT FF (sr2lnkrtTuChADwΛ Λ (3 + hv.length + 5)) Tab Meta WF WO HY t Kc ks X wm Dm Rm nB
            + 2 * sr2lnkrexmLdT n nW + 2000) + 80 * hv.length)⟩ done := by
  have hc := sr2lnkrtTuLay_mono B0 z
  have hcc := sr2lnkrtTuChAS_cols B0 z
  have hE' := sr2lnkrtTuChAE_eq B0 z
  have hID : sr2lnkrtTuChAID B0 z = sr2lnkrtTuLayDWE B0 z + z.nE * z.nW := rfl
  have hWBe : sr2lnkrtTuLayWB B0 z = sr2lnkrtTuLayDWE B0 z + z.nE * z.nW + (5 * z.nT + 2) := rfl
  dsimp only [Sr2lnkrtTuChAStuff]
  refine ⟨fun μ hx hh => ?_, ?_, ⟨by omega, by omega⟩, ⟨le_rfl, by omega⟩, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hmem μ hx
    exact sr2lnkrtTuAsQF_meets (lim := lim) (Pr := Pr) (p := p) (d := d + 1) (D := D) hp hfp hq hdiv hpow hlog val
      (Or.inl (by omega)) (by omega) hD hsp hsw (by omega) (by omega) (Or.inl (by omega)) hvW hsW hsE hsPl hsFR hsP hlP
      hvW' hvE hvPl hvFR hvP hnW hnB0 vf jf a1f h1 h2 h3 ov oj o1 (by omega) hW16 hM hX hcells h4 hval
  · exact sr2lnkrtTuChAS_seqOk (M := lim.space) hsw (by omega) (by omega) (by omega) (by omega) hvW
  · intro t ht
    obtain ⟨h1, h2, h3⟩ := hdone t ht
    simp only [Sr2lnkrtTuChACDisj]
    exact ⟨Or.inr (by omega), h3, Or.inl (by omega)⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: front chain A numerics, DWE stage and the second numeric structure (`ModSr2LayNestedKindRamTuAsF7`)

Prefix `sr2lnkrtTuAsF`. Agent FN2.
`Sr2lnkrtTuFNumD W S Zb M nB`: atoms of the DWE stage (`1 ≤ nB`, `11 Zb + 60 ≤ M ≤ S + 4000 Zb`).
`sr2lnkrtTuAsF_dwe`: `Sr2lnkrtTuChAIG` of the DWE stage via `sr2lnkrtTuAsQF_dweW` (slots `nW=12 EDGE=22 POOL=23 FR=6 P=3` fixed);
numeric side goals discharged (`hhv hvW hs* hv* hsp hsw hM`); kept: `hnW : z.nW = 3 * nB`, `hlP`, `Pr` (placement + depth), `ov oj o1`,
data `hX`, `hvf` (`vf jf a1f ≤ Zb`), `hcells hmem hval` (structural).
-/

namespace APSPResearch.Modular.SharedRows

open Light

structure Sr2lnkrtTuFNumD (W : ℤ) (S Zb M nB : ℕ) : Prop where
  hnB1 : 1 ≤ nB
  hMlow : 11 * Zb + 130 ≤ M
  hMS : M ≤ S + 4000 * Zb

section
variable {W : ℤ} {S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz}
  {Ds : List Sr2lnkrexE}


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
# Nested kind RAM, wTups chain A: the WB and NB stages of the list (`ModSr2LayNestedKindRamTuChAS5`)

Prefix `sr2lnkrtTuChAS`. **`sr2lnkrtTuChAS_wb`** / **`sr2lnkrtTuChAS_nb`**: `Sr2lnkrtTuChAStuff` of the WB / NB tables
(`InWb_meets` / `InNb_meets`). The mask rules `hT0 hE0 hP6 (hR0)` are hypotheses quantified over the stage memory
(`fun μ hx _ => N.rule4 (C.frame hx hAr hH off nT nW) ..` with the numeric structures of `ChAMsk`); donor words come from the
`DWE` table (`dw τ = DWE + qf τ * nW`, `wd τ i = dweV (qf τ * nW + i)`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 8000000 in
theorem sr2lnkrtTuChAS_wb {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {z : Sr2lnkrtTuSz} {Λ : Sr2lnkrexrL} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm) (hnT : h.nT = z.nT)
    (hE : E = sr2lnkrtTuChAE B0 z)
    (hcx : h.Cx = sr2lnkrtTuLayCx B0 z) (hck : h.Ck = sr2lnkrtTuLayCk B0 z) (hcb : h.Cb = sr2lnkrtTuLayCb B0 z)
    (hcl : h.Cl = sr2lnkrtTuLayCl B0 z) (hcd : h.Cd = sr2lnkrtTuLayCd B0 z) (hck1 : h.Ck1 = sr2lnkrtTuLayCk1 B0 z)
    (hWBz : h.WB = sr2lnkrtTuLayWB B0 z) (hOz : h.O = sr2lnkrtTuLayOW B0) (hnWz : h.nW = z.nW)
    (hDWEz : h.DWE = sr2lnkrtTuLayDWE B0 z)
    {nb Wn N Cb R M tT tE tP Wm : ℕ} {eT eE eP : ℕ → ℕ → Sr2lnkrexE} {n : ℕ} (hn : n = z.nW * z.totW)
    {off : ℕ → ℕ} (hmono : Monotone off) (h0 : off 0 = 0) (hoff : off z.nT = z.totW)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h h.O h.nT h.nW).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn eT eE eP)))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hnW1z : 1 ≤ z.nW) (hnb : n ≤ nb) (hdvn : h.nW ≤ nb) (hm : z.totW ≤ nb)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn eT eE eP))) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h h.O h.nT h.nW s : ℕ) : ℤ) ≤ lim.word)
    (hW : ((lim.space + 16 * (2 * nb + h.nT + 8) : ℕ) : ℤ) ≤ lim.word)
    {xv κv lv dw k1 : ℕ → ℕ} {bb : ℕ → Bool} {wd : ℕ → ℕ → ℕ} {T E' Pm : ℕ → ℕ → Bool}
    {vT vE vP : ℕ → ℕ → ℕ}
    (hMW : (M : ℤ) ≤ lim.word) (hM' : sr2lnkrtTuChAE B0 z + 2 * z.nT + 2 ≤ M)
    (hxW : ∀ τ, (xv τ : ℤ) ≤ lim.word) (hκW : ∀ τ, (κv τ : ℤ) ≤ lim.word)
    (hbW : ∀ τ, (((if bb τ then 1 else 0 : ℕ)) : ℤ) ≤ lim.word)
    (hlW : ∀ τ, (lv τ : ℤ) ≤ lim.word) (hdW : ∀ τ, (dw τ : ℤ) ≤ lim.word) (h1W : ∀ τ, (k1 τ : ℤ) ≤ lim.word)
    {done : List Sr2lnkrtTuChATab}
    (hmOW : (sr2lnkrtTuLayOW B0, z.nT + 1, off) ∈ done)
    (hmx : (sr2lnkrtTuLayCx B0 z, z.nT, xv) ∈ done) (hmk : (sr2lnkrtTuLayCk B0 z, z.nT, κv) ∈ done)
    (hmb : (sr2lnkrtTuLayCb B0 z, z.nT, fun τ => if bb τ then 1 else 0) ∈ done)
    (hml : (sr2lnkrtTuLayCl B0 z, z.nT, lv) ∈ done)
    (hmd : (sr2lnkrtTuLayCd B0 z, z.nT, dw) ∈ done) (hm1 : (sr2lnkrtTuLayCk1 B0 z, z.nT, k1) ∈ done)
    {dweV : ℕ → ℕ} {qf : ℕ → ℕ}
    (hmDWE : (sr2lnkrtTuLayDWE B0 z, z.nE * z.nW, dweV) ∈ done)
    (hqf : ∀ τ < z.nT, qf τ < z.nE) (hdw : ∀ τ < z.nT, dw τ = sr2lnkrtTuLayDWE B0 z + qf τ * z.nW)
    (hwdv : ∀ τ < z.nT, ∀ i < z.nW, wd τ i = dweV (qf τ * z.nW + i))
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧
      (t.1 + t.2.1 ≤ sr2lnkrtTuLayWB B0 z ∨ sr2lnkrtTuLayWB B0 z + n ≤ t.1))
    (hT0 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D h.WB n B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h h.O h.nT h.nW) μ h.nT h.nW off
        (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
        fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eT env N (vT τ) tT)
    (hE0 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D h.WB n B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h h.O h.nT h.nW) μ h.nT h.nW off
        (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
        fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eE env N (vE τ) tE)
    (hP6 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D h.WB n B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h h.O h.nT h.nW) μ h.nT h.nW off
        (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ, dw τ, k1 τ])
        fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eP env N (vP τ) tP)
    (hTv : ∀ τ < h.nT, ∀ p < N, vT τ p = if T τ p then 1 else 0)
    (hEv : ∀ τ < h.nT, ∀ p < N, vE τ p = if E' τ p then 1 else 0)
    (hPv : ∀ τ < h.nT, ∀ p < N, vP τ p = if Pm τ p then 1 else 0)
    (hW1' : (1 : ℤ) ≤ lim.word) (hN : N ≤ h.nW * Wn)
    (hwm : ∀ τ < h.nT, ∀ i < h.nW, wd τ i ≤ Wm)
    (hMd : ∀ τ < h.nT, 16 * (Wm + 2 ^ Wn + N + 4) + Wn + dw τ + h.nW + 2 ≤ M)
    (hW1 : 1 ≤ Wn) (hdvN : h.nW * Wn ≤ N)
    (hCb : ∀ τ < h.nT, ((Finset.range N).filter fun q =>
      sr2lnkrtTuWbIR (bb τ) (T τ q) (E' τ q) (Pm τ q) = true).card ≤ Cb)
    (hρ : ∀ τ < h.nT, ∀ ρ < off (τ + 1) - off τ, ρ ≤ R)
    (hM : 16 * (R + 2 ^ Cb + 4) + Cb + N + 2 ^ Wn + Wn + 2 ≤ M) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, h.WB, n, B0, sr2lnkrtTuHvL h h.O h.nT h.nW,
        sr2lnkrtTuBqSVal off h.nT h.nW (sr2lnkrtTuWbVf Wn bb T E' Pm wd),
        sr2lnkrtTuKT sr2lnkrtTuLayK n (sr2lnkrtTuBqT sr2lnkrtTuLayK nb h.nT
          (130 + (130 + (130 + (130 + (130 + (130 + sr2lnkrtTuWbTf Wn N Wm Cb R tT tE tP + 15) + 15) + 15)
            + 15) + 15) + 15))⟩ done := by
  have hlen := sr2lnkrtTuHvL_len h h.O h.nT h.nW
  have hc := sr2lnkrtTuLay_mono B0 z
  have hcc := sr2lnkrtTuChAS_cols B0 z
  have hE' := sr2lnkrtTuChAE_eq B0 z
  have hBE := C.BE
  have hEPB := C.EPB
  have hvW' : ∀ s < (sr2lnkrtTuHvL h h.O h.nT h.nW).length,
      (((sr2lnkrtTuHvL h h.O h.nT h.nW).getD s 0 : ℕ) : ℤ) ≤ lim.word :=
    fun s hs => by
      rw [hlen] at hs; rw [sr2lnkrtTuHvL_getD h _ _ _ s hs]; exact hvW s hs
  have hnW1 : 1 ≤ h.nW := by rw [hnWz]; exact hnW1z
  have hn' : n = h.nW * off h.nT := by rw [hn, hnT, hoff, hnWz]
  dsimp only [Sr2lnkrtTuChAStuff]
  refine ⟨fun μ hx hh => ?_, ?_, ⟨by omega, by omega⟩, ⟨le_rfl, by rw [hlen]; omega⟩, ?_⟩
  · have hcol : ∀ {T : ℕ} {y : ℕ → ℕ}, (T, z.nT, y) ∈ done → (∀ τ, (y τ : ℤ) ≤ lim.word) →
        T + z.nT ≤ sr2lnkrtTuLayWB B0 z → B0 + sr2lnkrtTuLayK ≤ T →
        Sr2lnkrtTuInCol lim.word lim.space PB D h.WB n B0 sr2lnkrtTuLayK h.nT μ T y M := by
      intro T y hmem hyW hT1 hT2
      have hd1 := hdone _ hmem
      simp only at hd1
      exact ⟨by omega, ⟨Or.inl (by omega), Or.inr (by omega), Or.inl (by omega)⟩,
        fun τ hτ => hh _ hmem τ (by show τ < z.nT; omega), hyW, by omega⟩
    have c1 := hcol (T := h.Cx) (by rw [hcx]; exact hmx) hxW (by omega) (by omega)
    have c2 := hcol (T := h.Ck) (by rw [hck]; exact hmk) hκW (by omega) (by omega)
    have c3 := hcol (T := h.Cb) (by rw [hcb]; exact hmb) hbW (by omega) (by omega)
    have c4 := hcol (T := h.Cl) (by rw [hcl]; exact hml) hlW (by omega) (by omega)
    have c5 := hcol (T := h.Cd) (by rw [hcd]; exact hmd) hdW (by omega) (by omega)
    have c6 := hcol (T := h.Ck1) (by rw [hck1]; exact hm1) h1W (by omega) (by omega)
    have hOffμ : ∀ c ≤ h.nT, μ (h.O + c) = (off c : ℤ) := fun c hc' => by
      rw [hOz]; exact hh _ hmOW c (by show c < z.nT + 1; omega)
    have hwd : ∀ τ < h.nT, ∀ i < h.nW, μ (dw τ + i) = wd τ i := by
      intro τ hτ i hi
      have hτ' : τ < z.nT := by omega
      have hi' : i < z.nW := by omega
      have hq := hqf τ hτ'
      have hlt : qf τ * z.nW + i < z.nE * z.nW := by
        have := Nat.mul_le_mul_right z.nW (show qf τ + 1 ≤ z.nE from hq)
        rw [Nat.add_mul, one_mul] at this
        omega
      rw [hdw τ hτ', hwdv τ hτ' i hi', show sr2lnkrtTuLayDWE B0 z + qf τ * z.nW + i =
        sr2lnkrtTuLayDWE B0 z + (qf τ * z.nW + i) by ring]
      exact hh _ hmDWE _ hlt
    have hKeep : ∀ τ < h.nT, Sr2lnkrtTuKeep PB D h.WB n B0 sr2lnkrtTuLayK (dw τ) h.nW := by
      intro τ hτ
      have hτ' : τ < z.nT := by omega
      have hq := hqf τ hτ'
      have hlt : qf τ * z.nW + z.nW ≤ z.nE * z.nW := by
        have := Nat.mul_le_mul_right z.nW (show qf τ + 1 ≤ z.nE from hq)
        rwa [Nat.add_mul, one_mul] at this
      have := hdw τ hτ'
      refine ⟨Or.inl (by omega), Or.inr (by omega), Or.inl (by omega)⟩
    have hDS : ∀ τ < h.nT, dw τ + h.nW ≤ lim.space := by
      intro τ hτ
      have hτ' : τ < z.nT := by omega
      have hq := hqf τ hτ'
      have hlt : qf τ * z.nW + z.nW ≤ z.nE * z.nW := by
        have := Nat.mul_le_mul_right z.nW (show qf τ + 1 ≤ z.nE from hq)
        rwa [Nat.add_mul, one_mul] at this
      have := hdw τ hτ'
      omega
    exact sr2lnkrtTuInWb_meets (lim := lim) (P := P) (p := p) (d := d + 1) (D := D) (fp := fp) (q := q) C
      (H := B0) (n := n) (offA := h.O) (nb := nb) (μ := μ) off ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩
      (Or.inl (by omega)) hp hfp hq hdiv hpow hlog hmono h0 hn' hnb hnW1 hdvn (by rw [hnT, hoff]; exact hm) hD hsp hsw
      (by omega) hvW hOffμ ⟨by omega, by omega⟩ (Or.inr (by omega)) (Or.inl (by omega)) hW hMW c1 c2 c3 c4 c5 c6
      (hT0 μ hx hh) (hE0 μ hx hh) (hP6 μ hx hh) hTv hEv hPv hW1' hN hwd hKeep hwm hDS hMd hW1 hdvN hCb hρ hM
  · exact sr2lnkrtTuChAS_seqOk (M := lim.space) hsw (by omega) (by omega) (by omega) (by omega) hvW'
  · intro t ht
    obtain ⟨h1, h2, h3⟩ := hdone t ht
    simp only [Sr2lnkrtTuChACDisj]
    rw [hlen]
    exact ⟨Or.inr (by omega), by rcases h3 with h | h <;> [left; right] <;> omega, Or.inl (by omega)⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: front chain A numerics, WB / NB stages (`ModSr2LayNestedKindRamTuAsF8`)

Prefix `sr2lnkrtTuAsF`. Agent FN2. `Sr2lnkrtTuFNumM W S Zb nW tot nb Wn N Cb R M Wm`: the mask atoms of a WB / NB stage.
`sr2lnkrtTuAsF_wb` / `_nb`: `Sr2lnkrtTuChAIG` of the WB / NB tables via `sr2lnkrtTuChAS_wb / _nb`, for any header `h` with
`hh : h = sr2lnkrtTuLayHv ..`. Numeric side goals discharged: `hnW1z hnb hdvn hm hsp hsw hvW hW hMW hM' hxW hκW hbW hlW hdW h1W hW1' hN hMd hW1 hdvN hM`,
`hD` (from `hbe ∈ Ds`). Kept (structural / data): `C`, program records, `hmem*`, `hqf hdw hwdv`, mask rules `hT0 hE0 hP6 (hR0)` (over all `done`),
`hTv..`, `hwm hCb hρ`, `off` facts.
-/

namespace APSPResearch.Modular.SharedRows

open Light

structure Sr2lnkrtTuFNumM (W : ℤ) (S Zb nW tot nb Wn N Cb R M Wm : ℕ) : Prop where
  one : 1 ≤ nW
  hnb : nW * tot ≤ nb
  hdvn : nW ≤ nb
  hm : tot ≤ nb
  hnbZ : nb ≤ Zb
  hN : N ≤ nW * Wn
  hdvN : nW * Wn ≤ N
  hW1 : 1 ≤ Wn
  hMS : M ≤ S + 4000 * Zb
  hM' : S + 2 * Zb + 2 ≤ M
  hMd0 : 16 * (Wm + 2 ^ Wn + N + 4) + Wn + Zb + nW + 2 ≤ M
  hM : 16 * (R + 2 ^ Cb + 4) + Cb + N + 2 ^ Wn + Wn + 2 ≤ M

section
variable {W : ℤ} {S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz}
  {Ds : List Sr2lnkrexE}




end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: front chain A numerics, MKX / MKT stages (`ModSr2LayNestedKindRamTuAsF9`)

Prefix `sr2lnkrtTuAsF`. Agent FN2. `Sr2lnkrtTuFNumX W S Zb nF nI X xM` (MKX atoms: `1 ≤ nI`, `nF nI ≤ X`, `16 * (X + nI + 2) ≤ S + 4000 Zb`,
`16 xM ≤ S + 4000 Zb` with `xM` the `retxM ..` term) and `Sr2lnkrtTuFNumT W S Zb X tM` (MKT: `X ≤ S + 4000 Zb`, `16 tM ≤ S + 4000 Zb`).
`sr2lnkrtTuAsF_mkx` / `_mkt`: `Sr2lnkrtTuChAIG` via `sr2lnkrtTuChAS_mkx / _mkt` for `h` with `hh : h = sr2lnkrtTuLayHv ..`; discharged
`hsp hsw hvW hI hXn hXW hW`, `hD` (`hbe ∈ Ds`). Kept: `C Y hZ HF hKc`, records, `hnMK`, `hmkX`, `hmX` (as `pre` membership), mask data `hmk hxX`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

structure Sr2lnkrtTuFNumX (W : ℤ) (S Zb nF nI X xM : ℕ) : Prop where
  hI : 1 ≤ nI
  hXn : nF * nI ≤ X
  hXS : 16 * (X + nI + 2) ≤ S + 4000 * Zb
  hxM : 16 * xM ≤ S + 4000 * Zb

structure Sr2lnkrtTuFNumT (W : ℤ) (S Zb X tM : ℕ) : Prop where
  hXS : X ≤ S + 4000 * Zb
  htM : 16 * tM ≤ S + 4000 * Zb

section
variable {W : ℤ} {S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz}
  {Ds : List Sr2lnkrexE}



end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: the back-end block (`ModSr2LayNestedKindRamTuAsP1`)

Prefix `sr2lnkrtTuAsP`. `sr2lnkrtTuAsPBeBlk b` = the 22 procedures of the back end `sr2lnkrtTuBe_meets`, placed at
`b, b+1, …, b+21` in the order `Be Ep Lp Tl Ea Eb Eg Es Em Sort Fill Gp Psd Sc Ga Sc2 La Recs E Tw Tcp Sh`
(`pBe = b`, `iEp = b+1`, …). `sr2lnkrtTuAsPBe_at`: the located block gives all 22 hypotheses of `sr2lnkrtTuBe_meets`
(structure `Sr2lnkrtTuAsPBeAt`, fields named as there).
-/

namespace APSPResearch.Modular.SharedRows

open Light

def sr2lnkrtTuAsPBeBlk (b : ℕ) : List Stmt :=
  [sr2lnkrtTuBeBody (b + 1) (b + 2) (b + 3), sr2lnkrtTuEpBody (b + 4) (b + 5) (b + 6), sr2lnkrtTuLpBody (b + 16) (b + 5),
    sr2lnkrtTuTlBody (b + 19), sr2lnkrtTuEaBody (b + 7) (b + 9), sr2lnkrtTuEbBody (b + 10) (b + 11) (b + 12),
    sr2lnkrtTuEgBody (b + 13) (b + 14) (b + 15), sr2lnkrtTuEsBody (b + 8), sr2lnkrtTuEmBody,
    APSPResearch.Frontier.h2q3sSortBody, sr2lkrtFillBody, sr2lkrtGpBody, sr2lkrtPsdBody, sr2lnkrtTuScBody,
    sr2lkrtGatherBody, sr2lnkrtTuSc2Body, sr2lnkrtTuLaBody (b + 17) (b + 9), sr2lkrtRecsBody (b + 18),
    sr2lkrtEdgeBody, sr2lnkrtTuTwBody (b + 20) (b + 21), sr2lkrtTcpBody (b + 14), sr2lkrtShiftBody]


structure Sr2lnkrtTuAsPBeAt (P : Program) (b : ℕ) : Prop where
  hp : P[b]? = some (sr2lnkrtTuBeBody (b + 1) (b + 2) (b + 3))
  hEp : P[b + 1]? = some (sr2lnkrtTuEpBody (b + 4) (b + 5) (b + 6))
  hLp : P[b + 2]? = some (sr2lnkrtTuLpBody (b + 16) (b + 5))
  hTl : P[b + 3]? = some (sr2lnkrtTuTlBody (b + 19))
  hEa : P[b + 4]? = some (sr2lnkrtTuEaBody (b + 7) (b + 9))
  hEb : P[b + 5]? = some (sr2lnkrtTuEbBody (b + 10) (b + 11) (b + 12))
  hEg : P[b + 6]? = some (sr2lnkrtTuEgBody (b + 13) (b + 14) (b + 15))
  hEs : P[b + 7]? = some (sr2lnkrtTuEsBody (b + 8))
  hEm : P[b + 8]? = some sr2lnkrtTuEmBody
  hsort : P[b + 9]? = some APSPResearch.Frontier.h2q3sSortBody
  hF : P[b + 10]? = some sr2lkrtFillBody
  hGp : P[b + 11]? = some sr2lkrtGpBody
  hPsd : P[b + 12]? = some sr2lkrtPsdBody
  hSc : P[b + 13]? = some sr2lnkrtTuScBody
  hGa : P[b + 14]? = some sr2lkrtGatherBody
  hSc2 : P[b + 15]? = some sr2lnkrtTuSc2Body
  hLa : P[b + 16]? = some (sr2lnkrtTuLaBody (b + 17) (b + 9))
  hRecs : P[b + 17]? = some (sr2lkrtRecsBody (b + 18))
  hE : P[b + 18]? = some sr2lkrtEdgeBody
  hTw : P[b + 19]? = some (sr2lnkrtTuTwBody (b + 20) (b + 21))
  hTcp : P[b + 20]? = some (sr2lkrtTcpBody (b + 14))
  hSh : P[b + 21]? = some sr2lkrtShiftBody

theorem sr2lnkrtTuAsPBe_at {P : Program} {b : ℕ} (h : ∀ k < 22, P[b + k]? = (sr2lnkrtTuAsPBeBlk b)[k]?) :
    Sr2lnkrtTuAsPBeAt P b := by
  have g := fun k (hk : k < 22) => h k hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (g 0 (by omega)).trans rfl
  · exact (g 1 (by omega)).trans rfl
  · exact (g 2 (by omega)).trans rfl
  · exact (g 3 (by omega)).trans rfl
  · exact (g 4 (by omega)).trans rfl
  · exact (g 5 (by omega)).trans rfl
  · exact (g 6 (by omega)).trans rfl
  · exact (g 7 (by omega)).trans rfl
  · exact (g 8 (by omega)).trans rfl
  · exact (g 9 (by omega)).trans rfl
  · exact (g 10 (by omega)).trans rfl
  · exact (g 11 (by omega)).trans rfl
  · exact (g 12 (by omega)).trans rfl
  · exact (g 13 (by omega)).trans rfl
  · exact (g 14 (by omega)).trans rfl
  · exact (g 15 (by omega)).trans rfl
  · exact (g 16 (by omega)).trans rfl
  · exact (g 17 (by omega)).trans rfl
  · exact (g 18 (by omega)).trans rfl
  · exact (g 19 (by omega)).trans rfl
  · exact (g 20 (by omega)).trans rfl
  · exact (g 21 (by omega)).trans rfl

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: the concrete size record (`ModSr2LayNestedKindRamTuAsP3`)

Prefix `sr2lnkrtTuAsP`. **`sr2lnkrtTuAsPSz lab cn nE nB nI nF numJ nPJ nPv`** is the layout size record of the writer for the labelling
`lab` (`nT = lab.nT`, `totW = Σ lab.cR`, `totN = Σ cn`, `totJ = Σ lab.cJ`, `nW = 3 nB`, `nInv = (numJ / nPJ + 1) nPv`, `nMK = nF nI`);
the side conditions `hW hN hJ hnW hMK` of `sr2lnkrtTuChAFront_meets` and `hnInv` of `sr2lnkrtTuChBFront_meets` are `rfl`
(`cr := lab.cR`, `cj := lab.cJ`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

def sr2lnkrtTuAsPSz {numR numJ nPv : ℕ} (lab : Sr2ltmLab numR numJ nPv) (cn : ℕ → ℕ) (nE nB nI nF numJ' nPJ nPv' nTg : ℕ) :
    Sr2lnkrtTuSz where
  nT := lab.nT
  nE := nE
  nW := 3 * nB
  totW := sr2lnkrtTuXpV lab.cR (fun _ => 1) lab.nT
  totN := sr2lnkrtTuXpV cn (fun _ => 1) lab.nT
  totJ := sr2lnkrtTuXpV lab.cJ (fun _ => 1) lab.nT
  nInv := (numJ' / nPJ + 1) * nPv'
  nI := nI
  nMK := nF * nI
  nTg := nTg

section
variable {numR numJ nPv : ℕ} (lab : Sr2ltmLab numR numJ nPv) (cn : ℕ → ℕ) (nE nB nI nF numJ' nPJ nPv' nTg : ℕ)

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
# Nested kind RAM, wTups package: the helper list, generic layout (`ModSr2LayNestedKindRamTuAsH0`)

Prefix `sr2lnkrtTuAsH`. Agent HB, 2026-12-23.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The shape of a block of procedures. -/
inductive Sr2lnkrtTuAsHSh : Type
  | s3 (hl : ℕ) (e : Sr2lnkrexE)
  | f2 (e : Sr2lnkrexE)
  | sv3 (e1 e2 : Sr2lnkrexE)
  | sv4 (e1 e2 : Sr2lnkrexE)
  | sort
  | proc (s : Stmt)
  | be

/-- Number of procedures of a block. -/
def sr2lnkrtTuAsHSz : Sr2lnkrtTuAsHSh → ℕ
  | .s3 _ _ => 3
  | .f2 _ => 2
  | .sv3 _ _ => 3
  | .sv4 _ _ => 4
  | .sort => 1
  | .proc _ => 1
  | .be => 22

/-- The procedures of a block placed at `p` (libraries at `nl, nl+1, nl+2` = Log, Div, Pow). -/
def sr2lnkrtTuAsHBlk (nl : ℕ) : Sr2lnkrtTuAsHSh → ℕ → List Stmt
  | .s3 hl e, p => [sr2lake3sStBody (p + 1) hl, sr2lake3FillBody (p + 2), sr2lnkrexBody 3 1 (nl + 1) (nl + 2) nl e]
  | .f2 e, p => [sr2lake3FillBody (p + 1), sr2lnkrexBody 3 1 (nl + 1) (nl + 2) nl e]
  | .sv3 e1 e2, p => [sr2lnkrtTuSvBody (p + 1) (p + 2), sr2lnkrexBody 3 1 (nl + 1) (nl + 2) nl e1,
      sr2lnkrexBody 3 1 (nl + 1) (nl + 2) nl e2]
  | .sv4 e1 e2, p => [sr2lake3sStBody (p + 1) 1, sr2lnkrtTuSvBody (p + 2) (p + 3),
      sr2lnkrexBody 3 1 (nl + 1) (nl + 2) nl e1, sr2lnkrexBody 3 1 (nl + 1) (nl + 2) nl e2]
  | .sort, _ => [APSPResearch.Frontier.h2q3sSortBody]
  | .proc s, _ => [s]
  | .be, p => sr2lnkrtTuAsPBeBlk p

theorem sr2lnkrtTuAsHBlk_len (nl : ℕ) (sh : Sr2lnkrtTuAsHSh) (p : ℕ) :
    (sr2lnkrtTuAsHBlk nl sh p).length = sr2lnkrtTuAsHSz sh := by
  cases sh <;> rfl

/-- The helper list: the blocks one after the other from `b`. -/
def sr2lnkrtTuAsHLay (nl : ℕ) : ℕ → List Sr2lnkrtTuAsHSh → List Stmt
  | _, [] => []
  | b, s :: l => sr2lnkrtTuAsHBlk nl s b ++ sr2lnkrtTuAsHLay nl (b + sr2lnkrtTuAsHSz s) l

/-- Offset (number of procedures) of block `i`. -/
def sr2lnkrtTuAsHOff (l : List Sr2lnkrtTuAsHSh) (i : ℕ) : ℕ := ((l.take i).map sr2lnkrtTuAsHSz).sum

/-- Total number of procedures. -/
def sr2lnkrtTuAsHTot (l : List Sr2lnkrtTuAsHSh) : ℕ := (l.map sr2lnkrtTuAsHSz).sum

theorem sr2lnkrtTuAsHLay_len (nl : ℕ) : ∀ (l : List Sr2lnkrtTuAsHSh) (b : ℕ),
    (sr2lnkrtTuAsHLay nl b l).length = sr2lnkrtTuAsHTot l
  | [], _ => rfl
  | s :: l, b => by
    simp only [sr2lnkrtTuAsHLay, List.length_append, sr2lnkrtTuAsHBlk_len, sr2lnkrtTuAsHLay_len nl l,
      sr2lnkrtTuAsHTot, List.map_cons, List.sum_cons]

/-- **Block `i` of the located list sits at `b + Off l i`.** -/
theorem sr2lnkrtTuAsHLay_at (nl : ℕ) : ∀ (l : List Sr2lnkrtTuAsHSh) (b i : ℕ) (hi : i < l.length) (k : ℕ)
    (_hk : k < sr2lnkrtTuAsHSz l[i]), (sr2lnkrtTuAsHLay nl b l)[sr2lnkrtTuAsHOff l i + k]? =
      (sr2lnkrtTuAsHBlk nl l[i] (b + sr2lnkrtTuAsHOff l i))[k]?
  | [], b, i, hi, k, hk => absurd hi (by simp)
  | s :: l, b, 0, _, k, hk => by
    simp only [sr2lnkrtTuAsHLay, sr2lnkrtTuAsHOff, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
      Nat.add_zero, List.getElem_cons_zero]
    rw [List.getElem?_append_left (by rw [sr2lnkrtTuAsHBlk_len]; simpa using hk)]
  | s :: l, b, i + 1, hi, k, hk => by
    have ih := sr2lnkrtTuAsHLay_at nl l (b + sr2lnkrtTuAsHSz s) i (by simpa using hi) k (by simpa using hk)
    have hoff : sr2lnkrtTuAsHOff (s :: l) (i + 1) = sr2lnkrtTuAsHSz s + sr2lnkrtTuAsHOff l i := by
      simp [sr2lnkrtTuAsHOff, List.take_succ_cons]
    simp only [sr2lnkrtTuAsHLay]
    rw [hoff, show sr2lnkrtTuAsHSz s + sr2lnkrtTuAsHOff l i + k = sr2lnkrtTuAsHSz s + (sr2lnkrtTuAsHOff l i + k) by omega,
      List.getElem?_append_right (by rw [sr2lnkrtTuAsHBlk_len]; omega), sr2lnkrtTuAsHBlk_len, Nat.add_sub_cancel_left, ih]
    simp only [List.getElem_cons_succ]
    rw [show b + (sr2lnkrtTuAsHSz s + sr2lnkrtTuAsHOff l i) = b + sr2lnkrtTuAsHSz s + sr2lnkrtTuAsHOff l i by omega]

/-- The facts of a located list restricted to block `i`: absolute form. -/
theorem sr2lnkrtTuAsHLay_loc {P : Program} {nl hb : ℕ} {l : List Sr2lnkrtTuAsHSh}
    (hP : ∀ j < (sr2lnkrtTuAsHLay nl hb l).length, P[hb + j]? = (sr2lnkrtTuAsHLay nl hb l)[j]?)
    (i : ℕ) (hi : i < l.length) : ∀ k < sr2lnkrtTuAsHSz l[i],
    P[hb + sr2lnkrtTuAsHOff l i + k]? = (sr2lnkrtTuAsHBlk nl l[i] (hb + sr2lnkrtTuAsHOff l i))[k]? := by
  intro k hk
  have hoff : sr2lnkrtTuAsHOff l i + k < (sr2lnkrtTuAsHLay nl hb l).length := by
    rw [sr2lnkrtTuAsHLay_len]
    have : sr2lnkrtTuAsHOff l i + sr2lnkrtTuAsHSz l[i] ≤ sr2lnkrtTuAsHTot l := by
      clear hP hk
      induction l generalizing i with
      | nil => simp at hi
      | cons s l ih =>
        cases i with
        | zero => simp [sr2lnkrtTuAsHOff, sr2lnkrtTuAsHTot]
        | succ i =>
          have := ih i (by simpa using hi)
          simp only [sr2lnkrtTuAsHOff, sr2lnkrtTuAsHTot, List.take_succ_cons, List.map_cons, List.sum_cons,
            List.getElem_cons_succ] at this ⊢
          omega
    omega
  rw [Nat.add_assoc, hP _ hoff, sr2lnkrtTuAsHLay_at nl l hb i hi k hk]

/-! ### The three libraries -/

/-- The library placements (as in `Sr2lnkraAt`): `Log` at `nl`, `Div` at `nl + 1`, `Pow` at `nl + 2`. -/
def Sr2lnkrtTuAsHLib (P : Program) (nl : ℕ) : Prop :=
  P[nl]? = some srLog2Body ∧ P[nl + 1]? = some srDivNatBody ∧ P[nl + 2]? = some paPow2Body

/-! ### Per-shape extraction -/

theorem sr2lnkrtTuAsH_at_s3 {P : Program} {nl p hl : ℕ} {e : Sr2lnkrexE}
    (h : ∀ k < 3, P[p + k]? = (sr2lnkrtTuAsHBlk nl (.s3 hl e) p)[k]?) :
    P[p]? = some (sr2lake3sStBody (p + 1) hl) ∧ P[p + 1]? = some (sr2lake3FillBody (p + 2)) ∧
      P[p + 2]? = some (sr2lnkrexBody 3 1 (nl + 1) (nl + 2) nl e) :=
  ⟨(h 0 (by omega)).trans rfl, (h 1 (by omega)).trans rfl, (h 2 (by omega)).trans rfl⟩

theorem sr2lnkrtTuAsH_at_f2 {P : Program} {nl p : ℕ} {e : Sr2lnkrexE}
    (h : ∀ k < 2, P[p + k]? = (sr2lnkrtTuAsHBlk nl (.f2 e) p)[k]?) :
    P[p]? = some (sr2lake3FillBody (p + 1)) ∧ P[p + 1]? = some (sr2lnkrexBody 3 1 (nl + 1) (nl + 2) nl e) :=
  ⟨(h 0 (by omega)).trans rfl, (h 1 (by omega)).trans rfl⟩

theorem sr2lnkrtTuAsH_at_sv3 {P : Program} {nl p : ℕ} {e1 e2 : Sr2lnkrexE}
    (h : ∀ k < 3, P[p + k]? = (sr2lnkrtTuAsHBlk nl (.sv3 e1 e2) p)[k]?) :
    P[p]? = some (sr2lnkrtTuSvBody (p + 1) (p + 2)) ∧ P[p + 1]? = some (sr2lnkrexBody 3 1 (nl + 1) (nl + 2) nl e1) ∧
      P[p + 2]? = some (sr2lnkrexBody 3 1 (nl + 1) (nl + 2) nl e2) :=
  ⟨(h 0 (by omega)).trans rfl, (h 1 (by omega)).trans rfl, (h 2 (by omega)).trans rfl⟩

theorem sr2lnkrtTuAsH_at_sv4 {P : Program} {nl p : ℕ} {e1 e2 : Sr2lnkrexE}
    (h : ∀ k < 4, P[p + k]? = (sr2lnkrtTuAsHBlk nl (.sv4 e1 e2) p)[k]?) :
    P[p]? = some (sr2lake3sStBody (p + 1) 1) ∧ P[p + 1]? = some (sr2lnkrtTuSvBody (p + 2) (p + 3)) ∧
      P[p + 2]? = some (sr2lnkrexBody 3 1 (nl + 1) (nl + 2) nl e1) ∧
      P[p + 3]? = some (sr2lnkrexBody 3 1 (nl + 1) (nl + 2) nl e2) :=
  ⟨(h 0 (by omega)).trans rfl, (h 1 (by omega)).trans rfl, (h 2 (by omega)).trans rfl, (h 3 (by omega)).trans rfl⟩

theorem sr2lnkrtTuAsH_at_sort {P : Program} {nl p : ℕ} (h : ∀ k < 1, P[p + k]? = (sr2lnkrtTuAsHBlk nl .sort p)[k]?) :
    P[p]? = some APSPResearch.Frontier.h2q3sSortBody := (h 0 (by omega)).trans rfl



/-- The program record `sr2lnkrtTuAsG2Pr`-shape for an `s3` block (with `fp = p + 1`, `q = p + 2`). -/
theorem sr2lnkrtTuAsH_pr_s3 {P : Program} {nl p hl D : ℕ} {e : Sr2lnkrexE} (hlib : Sr2lnkrtTuAsHLib P nl)
    (h : ∀ k < 3, P[p + k]? = (sr2lnkrtTuAsHBlk nl (.s3 hl e) p)[k]?) (hD : 3 + sr2lnkrexDep e ≤ D) :
    ∃ fp q iDiv iPow iLog, P[p]? = some (sr2lake3sStBody fp hl) ∧ P[fp]? = some (sr2lake3FillBody q) ∧
      P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog e) ∧
      P[iDiv]? = some srDivNatBody ∧ P[iPow]? = some paPow2Body ∧ P[iLog]? = some srLog2Body ∧ 3 + sr2lnkrexDep e ≤ D := by
  obtain ⟨a, b, c⟩ := sr2lnkrtTuAsH_at_s3 h
  exact ⟨p + 1, p + 2, nl + 1, nl + 2, nl, a, b, c, hlib.2.1, hlib.2.2, hlib.1, hD⟩

/-- `Sr2lnkrtTuChAPr` of a `KPm` stage in an `s3 hl (KPhE 0 hl body)` block. -/
theorem sr2lnkrtTuAsH_chAPr {P : Program} {nl p hl D : ℕ} {body : Sr2lnkrexE} (hlib : Sr2lnkrtTuAsHLib P nl)
    (h : ∀ k < 3, P[p + k]? = (sr2lnkrtTuAsHBlk nl (.s3 hl (sr2lnkrtTuKPhE 0 hl body)) p)[k]?)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuKPhE 0 hl body) ≤ D) : Sr2lnkrtTuChAPr P D hl p body :=
  sr2lnkrtTuAsH_pr_s3 hlib h hD

/-! ### The writer's stage triples -/





end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: the concrete helper list and the writer (`ModSr2LayNestedKindRamTuAsH1`)

Prefix `sr2lnkrtTuAsH`. Agent HB. Generic layout machinery is in `ModSr2LayNestedKindRamTuAsH0` (read its docstring first).

## The layout (a `b`-index table, offsets from `hb`)

Block order of `sr2lnkrtTuAsHShapes sp hb` (`sp : Sr2lnkrtTuAsHSpec`):

| blocks | procs | index |
|---|---|---|
| REP `sv4 RpAE (.v 2)` | 4 | `hb .. hb+3` (`pRep = hb`) |
| 19 front stages (`s3`), order `ID ONES Cx Ck Cb Cl Cd Ck1 CR CN CJ OW ON OJ DWE WB NB MKX MKT` | 57 | stage `i` at `hb + 4 + 3 i` |
| `pF` body (`proc`) | 1 | `hb + 61` |
| B chain `RCL VOF INV0 INVs JOF` = `s3, s3, s3, sv3, s3` | 15 | `hb + 62, 65, 68, 71, 74` |
| `pB` body (`proc`) | 1 | `hb + 77` |
| tail stages (`sp.tail`, one block each, sizes `sz`) | `sr2lnkrtTuAsHTailSz` | from `hb + 78` |
| back end `be` (22 procs, `sr2lnkrtTuAsPBeBlk`) | 22 | `pBe = hb + 78 + TailSz` |

`H nl hb = Lay nl hb (shapes ..)`, `H.length = 100 + TailSz` (`sr2lnkrtTuAsH_len`).
The writer stages (`sr2lnkrtTuAsHSt`): `[(pF, [], TF), (pB, [], TB)] ++ tail triples`, then the final `call pBe aBe`:
`sr2lnkrtTuAsHBody sp hb := sr2lnkrtTuAsBody (St sp hb) (call pBe aBe)`; `sr2lnkrtTuAsP_writer` applies.

## Parameters (`Sr2lnkrtTuAsHSpec`)

* `fx : Sr2lnkrtTuAsHFx`: the 14 INNER bodies of the front stages (wrappers `KPhE 0 K`, `PtE ..`, `BqE K (P6E (InRdE ..) body)`, `XpE` are fixed here).
  Intended values (`sr2lnkrtTuAsHFxOf`): `bx = EdStTxE FT FA Λ (3+K+4) (3+K+2)`, `bl = EdStTxE .. (3+K+3)`, `bk = EdStFxE FT FA HY Λ (3+K+4) (3+K+2)`,
  `bb = .eq (EdStFxE .. (+2)) (EdStFxE .. (+3)) (.c 0) (.c 1)`, `bk1 = EdStFxE .. (+3)`, `bd = PtDE SlDWE SlnW (3+K)` (all with `K = LayK`);
  `cr = ChACrB K N (NxAnd (NxQB (9+K) eT eE) eP)`, `cn = ChACnB K N (NxNs eR eP (NxQB (9+K) eT eE))`, `cj = ChACjB ..` (same arg), `wb = Wb6Body K Wn eT eE eP`,
  `nb = Nb6Body K Wn eT eE eP eR`, `dwe = AsQFB (was ChADwB) Tab Meta WF WO HY FV FA FT FF Λ mo (3+K) (3+sW) (3+sE) (3+sPl) (3+sFR)`, `mkx = ChAMkxB FT FF FI Λ K`, `mkt = ChAMktB FT FA Λ K`.
* `bx : Sr2lnkrtTuAsHBx`: the three B-chain inner bodies `rcl = ChBRclE Lam (ChB9Row ..)`, `vof = ChBVofE (ChB9Row ..)`, `jof = ChBJofE (DpIE ..)`.
* `front : List Sr2lnkrtTuAsHFD` (19 records `A n H hv val T`, from the Stuff lemma conclusions of `ChAS1 .. ChAS7`), `aRep` (REP args), `TF TB` (times of the calls of `pF pB`),
  `aB` (the five B-chain argument lists), `tail : List Sr2lnkrtTuAsHTS` (shape, constant arguments, time per tail stage), `aBe` (args of the back end).
  NOTE hl: the stage lemmas state `hp : P[p] = StBody fp (HvL h ..).length`; `sr2lnkrtTuHvL_len` rewrites it to `LayK`.

Theorems: `sr2lnkrtTuAsH_len`, `_front_at`/`_b_at`/`_tail_at`/`_be_at` (located block of each stage in the absolute form of `AsH0`), `_pF`/`_pB` (the two chain bodies), `_front_stmt` (`S0` independent of
the tables), `_pBe`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ### Front-stage inner bodies -/

/-- The inner bodies of the 19 front stages (see the file docstring for their intended values). -/
structure Sr2lnkrtTuAsHFx : Type where
  bx : Sr2lnkrexE
  bl : Sr2lnkrexE
  bk : Sr2lnkrexE
  bb : Sr2lnkrexE
  bk1 : Sr2lnkrexE
  bd : Sr2lnkrexE
  cr : Sr2lnkrexE
  cn : Sr2lnkrexE
  cj : Sr2lnkrexE
  dwe : Sr2lnkrexE
  wb : Sr2lnkrexE
  nb : Sr2lnkrexE
  mkx : Sr2lnkrexE
  mkt : Sr2lnkrexE

/-- The column wrapper `KPhE 0 K (PtE (3+REP) (3+EDGE) (3+POOL) (3+K) body)`. -/
def sr2lnkrtTuAsHColE (body : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lnkrtTuKPhE 0 sr2lnkrtTuLayK (sr2lnkrtTuPtE (3 + sr2lnkrtTuSlREP) (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL)
    (3 + sr2lnkrtTuLayK) body)

/-- The six-column wrapper `BqE K (P6E (InRd Cx) (InRd Ck) (InRd Cb) (InRd Cl) (InRd Cd) (InRd Ck1) body)`. -/
def sr2lnkrtTuAsHSixE (body : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lnkrtTuBqE sr2lnkrtTuLayK
    (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx)
      (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb)
      (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd)
      (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1) body)

/-- The 19 front-stage block shapes, order `ID ONES Cx Ck Cb Cl Cd Ck1 CR CN CJ OW ON OJ DWE WB NB MKX MKT`. -/
def sr2lnkrtTuAsHFrontShs (fx : Sr2lnkrtTuAsHFx) : List Sr2lnkrtTuAsHSh :=
  [.s3 sr2lnkrtTuLayK (sr2lnkrtTuKPhE 0 sr2lnkrtTuLayK (.v 2)),
   .s3 sr2lnkrtTuLayK (sr2lnkrtTuKPhE 0 sr2lnkrtTuLayK (.c 1)),
   .s3 sr2lnkrtTuLayK (sr2lnkrtTuAsHColE fx.bx), .s3 sr2lnkrtTuLayK (sr2lnkrtTuAsHColE fx.bk),
   .s3 sr2lnkrtTuLayK (sr2lnkrtTuAsHColE fx.bb), .s3 sr2lnkrtTuLayK (sr2lnkrtTuAsHColE fx.bl),
   .s3 sr2lnkrtTuLayK (sr2lnkrtTuAsHColE fx.bd), .s3 sr2lnkrtTuLayK (sr2lnkrtTuAsHColE fx.bk1),
   .s3 sr2lnkrtTuLayK (sr2lnkrtTuAsHSixE fx.cr), .s3 sr2lnkrtTuLayK (sr2lnkrtTuAsHSixE fx.cn),
   .s3 sr2lnkrtTuLayK (sr2lnkrtTuAsHSixE fx.cj),
   .s3 3 sr2lnkrtTuXpE, .s3 3 sr2lnkrtTuXpE, .s3 3 sr2lnkrtTuXpE,
   .s3 sr2lnkrtTuLayK (sr2lnkrtTuKPhE 0 sr2lnkrtTuLayK fx.dwe),
   .s3 sr2lnkrtTuLayK (sr2lnkrtTuAsHSixE fx.wb), .s3 sr2lnkrtTuLayK (sr2lnkrtTuAsHSixE fx.nb),
   .s3 sr2lnkrtTuLayK (sr2lnkrtTuKPhE 0 sr2lnkrtTuLayK fx.mkx),
   .s3 sr2lnkrtTuLayK (sr2lnkrtTuKPhE 0 sr2lnkrtTuLayK fx.mkt)]

theorem sr2lnkrtTuAsHFrontShs_len (fx : Sr2lnkrtTuAsHFx) : (sr2lnkrtTuAsHFrontShs fx).length = 19 := rfl

theorem sr2lnkrtTuAsHFrontShs_sz (fx : Sr2lnkrtTuAsHFx) : (sr2lnkrtTuAsHFrontShs fx).map sr2lnkrtTuAsHSz = List.replicate 19 3 := rfl

/-! ### The front-stage records (table `A n H hv val T`, program index from the placement) -/

/-- The table data of a front stage. -/
structure Sr2lnkrtTuAsHFD : Type where
  A : ℕ
  n : ℕ
  H : ℕ
  hv : List ℕ
  val : ℕ → ℕ
  T : ℕ

/-- Stage records with program indices from the block placement (blocks start at `b`). -/
def sr2lnkrtTuAsHPlace : ℕ → List Sr2lnkrtTuAsHSh → List Sr2lnkrtTuAsHFD → List Sr2lnkrtTuChAStg
  | b, s :: ls, d :: ds => ⟨b, d.A, d.n, d.H, d.hv, d.val, d.T⟩ :: sr2lnkrtTuAsHPlace (b + sr2lnkrtTuAsHSz s) ls ds
  | _, _, _ => []



/-! ### The B chain -/

/-- The inner bodies of the RCL, VOF and JOF stages. -/
structure Sr2lnkrtTuAsHBx : Type where
  rcl : Sr2lnkrexE
  vof : Sr2lnkrexE
  jof : Sr2lnkrexE

def sr2lnkrtTuAsHBShs (bx : Sr2lnkrtTuAsHBx) : List Sr2lnkrtTuAsHSh :=
  [.s3 sr2lnkrtTuLayK (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) bx.rcl)),
   .s3 sr2lnkrtTuLayK (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) bx.vof)),
   .s3 4 (.c 0), .sv3 sr2lnkrtTuJiAdE sr2lnkrtTuJiValE,
   .s3 sr2lnkrtTuLayK (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) bx.jof))]

/-- The five B-chain call argument lists. -/
structure Sr2lnkrtTuAsHBa : Type where
  aR : List ℤ
  aV : List ℤ
  aZ : List ℤ
  aJ : List ℤ
  aO : List ℤ

/-- The body of `pF`: the REP call and the 19 stage calls (`set 0 0` last). -/
def sr2lnkrtTuAsHFBody (PB pRep : ℕ) (aRep : List ℤ) (L : List Sr2lnkrtTuChAStg) : Stmt :=
  sr2lnkrtTuChASeqCall pRep aRep ;; sr2lnkrtTuChACStmt PB L

/-- The body of `pB` (as in `sr2lnkrtTuChBFront_meets`). -/
def sr2lnkrtTuAsHBBody (pR pV pZ pJ pO : ℕ) (a : Sr2lnkrtTuAsHBa) : Stmt :=
  sr2lnkrtTuChASeqCall pR a.aR ;; sr2lnkrtTuChASeqCall pV a.aV ;; sr2lnkrtTuChASeqCall pZ a.aZ ;;
    sr2lnkrtTuChASeqCall pJ a.aJ ;; sr2lnkrtTuChASeqCall pO a.aO ;; .set 0 (k 0)

/-! ### The tail -/

/-- A tail stage: block shape, constant call arguments (`sr2lake3sStArgs A n H PB hv`, or `[m, 8, a, ws]` for the sort), time. -/
structure Sr2lnkrtTuAsHTS : Type where
  sh : Sr2lnkrtTuAsHSh
  args : List ℤ
  T : ℕ





def sr2lnkrtTuAsHTailSz (tail : List Sr2lnkrtTuAsHTS) : ℕ := (tail.map fun t => sr2lnkrtTuAsHSz t.sh).sum

/-! ### The specification and the layout -/

structure Sr2lnkrtTuAsHSpec : Type where
  nl : ℕ
  PB : ℕ
  fx : Sr2lnkrtTuAsHFx
  bx : Sr2lnkrtTuAsHBx
  front : List Sr2lnkrtTuAsHFD
  aRep : List ℤ
  aB : Sr2lnkrtTuAsHBa
  TF : ℕ
  TB : ℕ
  tail : List Sr2lnkrtTuAsHTS
  aBe : List ℤ

namespace Sr2lnkrtTuAsHSpec

/-- Index of the REP block (= `hb`), of the first front stage, of `pF`, of the B stages, `pB`, the tail, the back end. -/
def pRep (_sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) : ℕ := hb
def pFront (_sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) : ℕ := hb + 4
def pF (_sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) : ℕ := hb + 61
def pR (_sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) : ℕ := hb + 62
def pV (_sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) : ℕ := hb + 65
def pZ (_sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) : ℕ := hb + 68
def pJ (_sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) : ℕ := hb + 71
def pO (_sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) : ℕ := hb + 74
def pB (_sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) : ℕ := hb + 77
def pTail (_sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) : ℕ := hb + 78
def pBe (sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) : ℕ := hb + 78 + sr2lnkrtTuAsHTailSz sp.tail

/-- The placed front stage records. -/
def frontL (sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) : List Sr2lnkrtTuChAStg :=
  sr2lnkrtTuAsHPlace (sp.pFront hb) (sr2lnkrtTuAsHFrontShs sp.fx) sp.front

/-- The block shapes of the whole helper list. -/
def shapes (sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) : List Sr2lnkrtTuAsHSh :=
  .sv4 sr2lnkrtTuRpAE (.v 2) :: (sr2lnkrtTuAsHFrontShs sp.fx ++
    (.proc (sr2lnkrtTuAsHFBody sp.PB (sp.pRep hb) sp.aRep (sp.frontL hb)) :: (sr2lnkrtTuAsHBShs sp.bx ++
      (.proc (sr2lnkrtTuAsHBBody (sp.pR hb) (sp.pV hb) (sp.pZ hb) (sp.pJ hb) (sp.pO hb) sp.aB) ::
        (sp.tail.map (·.sh) ++ [.be])))))

/-- **The helper list** (`Sr2lnkraPkg.H`, placed at `hb`; the libraries at `nl, nl+1, nl+2` are not in it). -/
def H (sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) : List Stmt := sr2lnkrtTuAsHLay sp.nl hb (sp.shapes hb)

/-- The tail stage triples, placed from `b`. -/
def tailSt (PB : ℕ) : ℕ → List Sr2lnkrtTuAsHTS → List Sr2lnkrtTuAsStg
  | _, [] => []
  | b, t :: l => (b, t.args, t.T) :: tailSt PB (b + sr2lnkrtTuAsHSz t.sh) l

/-- **The writer's stage list `st`**: the front chain, the B chain, then the tail stages. -/
def st (sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) : List Sr2lnkrtTuAsStg :=
  (sp.pF hb, [], sp.TF) :: (sp.pB hb, [], sp.TB) :: tailSt sp.PB (sp.pTail hb) sp.tail

/-- **The writer body.** -/
def body (sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) : Stmt :=
  sr2lnkrtTuAsBody (sp.st hb) (sr2lnkrtTuChASeqCall (sp.pBe hb) sp.aBe)


end Sr2lnkrtTuAsHSpec

/-! ### Lengths -/




end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: where each stage sits in the helper list (`ModSr2LayNestedKindRamTuAsH2`)

Prefix `sr2lnkrtTuAsH`. Agent HB. From the located list `hP : ∀ j < (sp.H hb).length, P[hb + j]? = (sp.H hb)[j]?` (= the helper clause of `Sr2lnkraAt`)
every block is located at its absolute index:
* `sr2lnkrtTuAsH_loc_rep`  : REP block at `hb` (`sv4`, use `sr2lnkrtTuAsH_at_sv4`);
* `sr2lnkrtTuAsH_loc_front i` : front stage `i < 19` at `hb + 4 + 3 i` (shape `(sr2lnkrtTuAsHFrontShs sp.fx)[i]`; combine with `sr2lnkrtTuAsH_pr_s3` / `_chAPr` and `hs : shape = .s3 hl e` by `rfl`);
* `_loc_pF` (`hb + 61`), `_loc_b j` (`hb + 62 + 3 j`, `j < 5`), `_loc_pB` (`hb + 77`),
  `_loc_tail j` (`hb + 78 + sr2lnkrtTuAsHTailOff tail j`), `_loc_be` (`hb + 78 + TailSz`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Offset of tail stage `j` inside the tail region. -/
def sr2lnkrtTuAsHTailOff (tail : List Sr2lnkrtTuAsHTS) (j : ℕ) : ℕ :=
  ((tail.take j).map fun t => sr2lnkrtTuAsHSz t.sh).sum

theorem sr2lnkrtTuAsH_split_loc {P : Program} {nl hb : ℕ} {l A C : List Sr2lnkrtTuAsHSh} {s : Sr2lnkrtTuAsHSh}
    (hl : l = A ++ s :: C)
    (hP : ∀ j < (sr2lnkrtTuAsHLay nl hb l).length, P[hb + j]? = (sr2lnkrtTuAsHLay nl hb l)[j]?) :
    ∀ k < sr2lnkrtTuAsHSz s, P[hb + (A.map sr2lnkrtTuAsHSz).sum + k]? =
      (sr2lnkrtTuAsHBlk nl s (hb + (A.map sr2lnkrtTuAsHSz).sum))[k]? := by
  subst hl
  have hi : A.length < (A ++ s :: C).length := by simp
  have h := sr2lnkrtTuAsHLay_loc hP A.length hi
  have e1 : (A ++ s :: C)[A.length] = s := by simp
  have e2 : sr2lnkrtTuAsHOff (A ++ s :: C) A.length = (A.map sr2lnkrtTuAsHSz).sum := by
    simp [sr2lnkrtTuAsHOff]
  simp only [e1, e2] at h
  exact h

theorem sr2lnkrtTuAsH_append_split {α : Type} (F rest : List α) (i : ℕ) (hi : i < F.length) :
    F ++ rest = F.take i ++ F[i] :: (F.drop (i + 1) ++ rest) := by
  have : F.take i ++ F[i] :: F.drop (i + 1) = F := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  exact (congrArg (· ++ rest) this).symm.trans (by rw [List.append_assoc]; rfl)

section
variable (sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) {P : Program}





theorem sr2lnkrtTuAsHBShs_sz (bx : Sr2lnkrtTuAsHBx) : (sr2lnkrtTuAsHBShs bx).map sr2lnkrtTuAsHSz = List.replicate 5 3 := rfl
theorem sr2lnkrtTuAsHBShs_len (bx : Sr2lnkrtTuAsHBx) : (sr2lnkrtTuAsHBShs bx).length = 5 := rfl









end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: sizes of the labelling (`ModSr2LayNestedKindRamTuAsB4b`)

Prefix `sr2lnkrtTuAsB4`. Agent BN. Generic over the geometry: for `lab = sr2lnktLab Γ t fp Y inst π F pIn pOut nP`:
* `_nT_le`: `lab.nT ≤ numR * numJ * numR * nPv` (at most one tuple per edge);
* `_cR_le _cJ_le _cn_le`: `cR τ ≤ 2^NPos * (numR/PV+1)`, `cJ τ ≤ SL * (AO * 2^NPos)`, `2^|NS| ≤ 2^NPos`, with `NPos = Γ.nktNPos t`;
* `_xp_le`: a prefix sum of `n` terms each `≤ B` is `≤ n * B` (`totW totN totJ`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lnkrtTuAsB4_xp_le (x : ℕ → ℕ) (B n : ℕ) (h : ∀ j, x j ≤ B) :
    sr2lnkrtTuXpV x (fun _ => 1) n ≤ n * B := by
  unfold sr2lnkrtTuXpV
  calc ∑ j ∈ range n, x j * 1 ≤ ∑ _j ∈ range n, B := sum_le_sum fun j _ => by simpa using h j
    _ = n * B := by simp

section Lab

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
  (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv)

theorem sr2lnkrtTuAsB4_edges_le : (sr2lcEdges inst π F).card ≤ numR * numJ * numR * nPv := by
  unfold sr2lcEdges
  refine (card_filter_le _ _).trans ?_
  simp [Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc]

theorem sr2lnkrtTuAsB4_nT_le : (sr2lnktTrips Γ t fp Y inst π F).length ≤ numR * numJ * numR * nPv :=
  (sr2lnkt_trips_len_le Γ t fp Y inst π F).trans (sr2lnkrtTuAsB4_edges_le inst π F)

theorem sr2lnkrtTuAsB4_real_card : (Γ.nktReal t).card ≤ Γ.nktNPos t := by
  unfold Sr2lnklGeo.nktReal
  exact (card_filter_le _ _).trans (by simp)

theorem sr2lnkrtTuAsB4_pow_sub {Q : Finset ℕ} (hQ : Q ⊆ Γ.nktReal t) : 2 ^ Q.card ≤ 2 ^ Γ.nktNPos t :=
  Nat.pow_le_pow_right two_pos ((card_le_card hQ).trans (sr2lnkrtTuAsB4_real_card Γ t))

theorem sr2lnkrtTuAsB4_RS_pow (b : Bool) (l κ : ℕ) :
    2 ^ (sr2lnktRS Γ t fp Y b l κ).card ≤ 2 ^ Γ.nktNPos t :=
  sr2lnkrtTuAsB4_pow_sub Γ t (fun p hp => Γ.nkt_tgt_sub_real fp t l (Finset.mem_inter.1 hp).2)

theorem sr2lnkrtTuAsB4_NS_pow (b : Bool) (l κ : ℕ) :
    2 ^ (sr2lnktNS Γ t fp Y b l κ).card ≤ 2 ^ Γ.nktNPos t :=
  sr2lnkrtTuAsB4_pow_sub Γ t (fun p hp => (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hp).1).1)

end Lab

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
# Nested kind RAM, wTups package: lab columns of the representative edge (`ModSr2LayNestedKindRamTuAsTLB3`)

Prefix `sr2lnkrtTuAsTLB`. Agent TL. Generic over the geometry `Γ`, the split `Z` and `fp` (`Y = sr2lnktYOf Z t fp`).
The edge table is `lst` (`Sr2lcEdgesAt`: words `(v', j, v, a, τ)`; `qf τ` = index of the representative edge of tuple `τ`):
`EA qf τ` = the receiving point `a` (word 3), `EA1 qf τ` = the donor point `π j`.
Columns (functions of `qf`): `xv = tagIx a`, `κv = famIx a`, `lv = tagIx a1`, `k1 = famIx a1`, `bv = [famIx a ≠ famIx a1]`.
**Lab bridges** (`Rep` = `qf τ` is an edge with `etup = τ`): `tr_eq` (`Tr τ = EdgeT x`), `tr_b` (`bv = if (Tr τ).1 then 1 else 0`), `tr_l` (`(Tr τ).2.1 = tag a1`,
so `lv τ = tagIx (Tr τ).2.1`, `k1 τ = famIx (Tr τ).2.1`), `tr_k` (`(Tr τ).2.2.1 = if b then famIx a else tag a`, so `κv τ = famIx (tag a)` ...),
`hxg` (the clamped column equation of `sr2lnkrtTuChBLab_row`, given the label table `mkX κ g = tagIx (mk κ g)`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Lab

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)

/-- The receiving point `a` of the representative edge of tuple `τ`. -/
def sr2lnkrtTuAsTLBA (lst : List (Sr2lcEdge numR numJ nPv)) (qf : ℕ → ℕ) (τ : ℕ) : ℕ :=
  ((lst[qf τ]?).map fun x => x.2.2.2.val).getD 0

/-- The donor point `π j` of the representative edge of tuple `τ`. -/
def sr2lnkrtTuAsTLBA1 (lst : List (Sr2lcEdge numR numJ nPv)) (qf : ℕ → ℕ) (τ : ℕ) : ℕ :=
  ((lst[qf τ]?).map fun x => (π x.2.1).val).getD 0

/-- Column `x`. -/
def sr2lnkrtTuAsTLBXv (lst : List (Sr2lcEdge numR numJ nPv)) (qf : ℕ → ℕ) (τ : ℕ) : ℕ :=
  Z.tagIx t (sr2lnkrtTuAsTLBA lst qf τ)
/-- Column `κ`. -/
def sr2lnkrtTuAsTLBKv (lst : List (Sr2lcEdge numR numJ nPv)) (qf : ℕ → ℕ) (τ : ℕ) : ℕ :=
  Z.famIx t (sr2lnkrtTuAsTLBA lst qf τ)
/-- Column `λ`. -/
def sr2lnkrtTuAsTLBLv (lst : List (Sr2lcEdge numR numJ nPv)) (qf : ℕ → ℕ) (τ : ℕ) : ℕ :=
  Z.tagIx t (sr2lnkrtTuAsTLBA1 π lst qf τ)
/-- Column `k1`. -/
def sr2lnkrtTuAsTLBK1 (lst : List (Sr2lcEdge numR numJ nPv)) (qf : ℕ → ℕ) (τ : ℕ) : ℕ :=
  Z.famIx t (sr2lnkrtTuAsTLBA1 π lst qf τ)
/-- Column `b`. -/
def sr2lnkrtTuAsTLBBv (lst : List (Sr2lcEdge numR numJ nPv)) (qf : ℕ → ℕ) (τ : ℕ) : ℕ :=
  if Z.famIx t (sr2lnkrtTuAsTLBA lst qf τ) = Z.famIx t (sr2lnkrtTuAsTLBA1 π lst qf τ) then 0 else 1

/-- `qf τ` is an edge of the frame whose tuple is `τ`. -/
def sr2lnkrtTuAsTLBRep (lst : List (Sr2lcEdge numR numJ nPv)) (pIn pOut nP : ℕ) (qf : ℕ → ℕ) (τ : ℕ) : Prop :=
  ∃ x, lst[qf τ]? = some x ∧ x ∈ sr2lcEdges inst π F ∧
    (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup x = τ

variable {Z t fp inst π F}

theorem sr2lnkrtTuAsTLB_tr_eq {lst : List (Sr2lcEdge numR numJ nPv)} {pIn pOut nP : ℕ} {qf : ℕ → ℕ} {τ : ℕ}
    (hr : sr2lnkrtTuAsTLBRep Z t fp inst π F lst pIn pOut nP qf τ) :
    ∃ x, lst[qf τ]? = some x ∧
      sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F τ = sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x := by
  obtain ⟨x, hx, hxe, het⟩ := hr
  refine ⟨x, hx, ?_⟩
  have hm : sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x ∈ sr2lnktTrips Γ t fp (sr2lnktYOf Z t fp) inst π F :=
    (sr2lnkt_trips_mem_iff Γ t fp _ inst π F).2 ⟨x, hxe, rfl⟩
  have hi : (sr2lnktTrips Γ t fp (sr2lnktYOf Z t fp) inst π F).idxOf (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x) = τ :=
    het
  have hlt := List.idxOf_lt_length_of_mem hm
  subst hi
  unfold sr2lnktTr
  rw [List.getD_eq_getElem _ _ hlt]
  exact List.getElem_idxOf hlt

theorem sr2lnkrtTuAsTLB_A_eq {lst : List (Sr2lcEdge numR numJ nPv)} {qf : ℕ → ℕ} {τ : ℕ} {x : Sr2lcEdge numR numJ nPv}
    (hx : lst[qf τ]? = some x) : sr2lnkrtTuAsTLBA lst qf τ = x.2.2.2.val := by
  simp [sr2lnkrtTuAsTLBA, hx]

theorem sr2lnkrtTuAsTLB_A1_eq {lst : List (Sr2lcEdge numR numJ nPv)} {qf : ℕ → ℕ} {τ : ℕ} {x : Sr2lcEdge numR numJ nPv}
    (hx : lst[qf τ]? = some x) : sr2lnkrtTuAsTLBA1 π lst qf τ = (π x.2.1).val := by
  simp [sr2lnkrtTuAsTLBA1, hx]

/-- The tuple of the edge: `b = [famIx a ≠ famIx a1]` (as `0/1`, the column `bv`). -/
theorem sr2lnkrtTuAsTLB_b {lst : List (Sr2lcEdge numR numJ nPv)} {qf : ℕ → ℕ} {τ : ℕ} {x : Sr2lcEdge numR numJ nPv}
    (hx : lst[qf τ]? = some x) :
    (if (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).1 then 1 else 0 : ℕ) = sr2lnkrtTuAsTLBBv Z t π lst qf τ := by
  unfold sr2lnkrtTuAsTLBBv
  rw [sr2lnkrtTuAsTLB_A_eq hx, sr2lnkrtTuAsTLB_A1_eq hx]
  unfold sr2lnktEdgeT sr2lnktTupOf sr2lnktB sr2lnktYOf
  simp only [sr2lnkrtEdW5_fx_tag]
  by_cases h : Z.famIx t x.2.2.2.val = Z.famIx t (π x.2.1).val <;> simp [h]

/-- The donor tag of the tuple. -/
theorem sr2lnkrtTuAsTLB_l {lst : List (Sr2lcEdge numR numJ nPv)} {qf : ℕ → ℕ} {τ : ℕ} {x : Sr2lcEdge numR numJ nPv}
    (hx : lst[qf τ]? = some x) :
    (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).2.1 = Γ.tag t (sr2lnkrtTuAsTLBA1 π lst qf τ) := by
  rw [sr2lnkrtTuAsTLB_A1_eq hx]; rfl

/-- `lv = tagIx` of the tuple's donor tag, `k1 = famIx` of it. -/
theorem sr2lnkrtTuAsTLB_lv {lst : List (Sr2lcEdge numR numJ nPv)} {qf : ℕ → ℕ} {τ : ℕ} {x : Sr2lcEdge numR numJ nPv}
    (hx : lst[qf τ]? = some x) :
    sr2lnkrtTuAsTLBLv Z t π lst qf τ = Z.tagIx t (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).2.1 ∧
    sr2lnkrtTuAsTLBK1 Z t π lst qf τ = Z.famIx t (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).2.1 := by
  rw [sr2lnkrtTuAsTLB_l hx, sr2lnkrtEdW5_tx_tag, sr2lnkrtEdW5_fx_tag]; exact ⟨rfl, rfl⟩

/-- The tuple's `κ`: `famIx a` if outside, the tag of `a` if inside. -/
theorem sr2lnkrtTuAsTLB_k {lst : List (Sr2lcEdge numR numJ nPv)} {qf : ℕ → ℕ} {τ : ℕ} {x : Sr2lcEdge numR numJ nPv}
    (hx : lst[qf τ]? = some x) :
    (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).2.2.1 =
      if (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).1 then Z.famIx t (Γ.tag t (sr2lnkrtTuAsTLBA lst qf τ))
      else Γ.tag t (sr2lnkrtTuAsTLBA lst qf τ) := by
  rw [sr2lnkrtTuAsTLB_A_eq hx]
  unfold sr2lnktEdgeT sr2lnktTupOf sr2lnktK sr2lnktYOf
  rfl

/-- **`hxg` of `sr2lnkrtTuChBLab_row`** for the clamped columns: `bv`, `κv`, `xv` of the representative edge and the label table
`mkx i = mkX (i / nI) (i % nI)`, `mkX κ g = tagIx (mk κ g)` (`nI = sr2lnktNI`). -/
theorem sr2lnkrtTuAsTLB_xg {lst : List (Sr2lcEdge numR numJ nPv)} {qf : ℕ → ℕ} {τ : ℕ} {x : Sr2lcEdge numR numJ nPv}
    (hx : lst[qf τ]? = some x) {nI : ℕ} (hnI : nI = sr2lnktNI Z t) (mkX : ℕ → ℕ → ℕ)
    (hmkX : ∀ κ g, mkX κ g = Z.tagIx t (sr2lnktMk Z t κ g)) (f g : ℕ) (hf : f = g)
    (hg : (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).1 = true → g < nI) :
    sr2lnkrtTuAsTLBBv Z t π lst qf τ * (fun i => mkX (i / nI) (i % nI)) (sr2lnkrtTuAsTLBKv Z t lst qf τ * nI + f) +
      (1 - sr2lnkrtTuAsTLBBv Z t π lst qf τ) * sr2lnkrtTuAsTLBXv Z t lst qf τ =
    if (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).1 then
      Z.tagIx t ((sr2lnktYOf Z t fp).mkT (Z.famIx t (Γ.tag t (sr2lnkrtTuAsTLBA lst qf τ))) g)
    else Z.tagIx t (Γ.tag t (sr2lnkrtTuAsTLBA lst qf τ)) := by
  subst hf
  have hb := sr2lnkrtTuAsTLB_b (Γ := Γ) (fp := fp) (Z := Z) (t := t) (π := π) hx
  by_cases hb' : (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).1 = true
  · rw [hb'] at hb ⊢
    simp only [ite_true] at hb ⊢
    rw [← hb]
    have hg' := hg hb'
    have e1 : (sr2lnkrtTuAsTLBKv Z t lst qf τ * nI + f) / nI = sr2lnkrtTuAsTLBKv Z t lst qf τ := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hg']; simp
    have e2 : (sr2lnkrtTuAsTLBKv Z t lst qf τ * nI + f) % nI = f := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg']
    simp only [e1, e2, hmkX, one_mul, Nat.sub_self, zero_mul, add_zero]
    show Z.tagIx t (sr2lnktMk Z t (Z.famIx t _) f) = Z.tagIx t (sr2lnktMk Z t (Z.famIx t (Γ.tag t _)) f)
    rw [sr2lnkrtEdW5_fx_tag]
  · have hb2 : (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).1 = false := by simpa using hb'
    rw [hb2] at hb ⊢
    simp only [Bool.false_eq_true, ite_false] at hb ⊢
    rw [← hb]
    simp only [zero_mul, zero_add, Nat.sub_zero, one_mul]
    unfold sr2lnkrtTuAsTLBXv
    rw [sr2lnkrtEdW5_tx_tag]





end Lab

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
# Nested kind RAM, wTups package: the concrete child-row/name bound (`ModSr2LayNestedKindRamTuAsB4d`)

Prefix `sr2lnkrtTuAsB4`. Agent BN. At the concrete geometry `Γ = sr2lnkreΓ ..`: `Γ.nktNPos t ≤ t * c1` with
`c1 = sr2lnkrtTuAsB4C1 L nc = nb * (nb * B) * 3 * (Wm + 1)`, hence `2 ^ Γ.nktNPos t ≤ N ^ (2 * Kt * c1)`
(`sr2lnkrtTuAsB4_pow_npos`). This bounds `2^|RS|`, `2^|NS|` of every tuple (ModSr2LayNestedKindRamTuAsB4b).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The constant `c1`. -/
noncomputable def sr2lnkrtTuAsB4C1 (L : Sr2LaySpec) (nc : ℕ) : ℕ :=
  L.nb * (L.nb * sr2lnkB L) * 3 * (sr2lnkreWm L nc + 1)

section

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

theorem sr2lnkrtTuAsB4_npos_le (hnc : 0 < nc) (hη : 0 ≤ η) (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N)
    (hdom : S0.dom (es.map (srExchRate N))) :
    (sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es) ≤
      sr2lnksT L nc η N es * sr2lnkrtTuAsB4C1 L nc := by
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  have hdom' : S0.dom (sr2lnksXs N es) := hdom
  have hks := (sr2lnks_group hL hnc hdom' hLr).2.1
  have hKcle : (sr2lnkreΓ hk hL nc om η N es).Kc ≤ L.nb * sr2lnkB L :=
    sr2lnkw_Kc_le L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om hks
  have hW := sr2lnkre_nktW_le hk hL nc om η N es
  have hG : sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) = L.nb := sr2lnks_G ..
  unfold Sr2lnklGeo.nktNPos sr2lnkrtTuAsB4C1
  rw [hG]
  calc sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * 3 *
        (sr2lnkreΓ hk hL nc om η N es).nktW
      ≤ sr2lnksT L nc η N es * L.nb * (L.nb * sr2lnkB L) * 3 * (sr2lnkreWm L nc + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hKcle)) hW
    _ = _ := by ring

theorem sr2lnkrtTuAsB4_pow_npos (hnc : 0 < nc) (hη : 0 ≤ η) (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N)
    (hdom : S0.dom (es.map (srExchRate N))) :
    2 ^ (sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es) ≤
      N ^ (2 * sr2lnkvKt L η * sr2lnkrtTuAsB4C1 L nc) := by
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hN2 : 2 ≤ N := le_trans (by
    have : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos this) hN
  have hdom' : S0.dom (sr2lnksXs N es) := hdom
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  have htl : sr2lnksT L nc η N es ≤ sr2lnkvKt L η * (Nat.log2 N + 1) := by
    have h := sr2lnkv_tlog hk hL nc hnc hη hdom'
    have hM := sr2lnkM_pos L
    nlinarith
  exact (Nat.pow_le_pow_right two_pos (sr2lnkrtTuAsB4_npos_le hk hL nc om hnc hη hN hdom)).trans
    (sr2lnkw_two_pow_le hN2 htl _)

end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: the totals of the labelling (`ModSr2LayNestedKindRamTuAsB4e`)

Prefix `sr2lnkrtTuAsB4`. Agent BN. For `lab = sr2lnktLab Γ t fp Y inst π F pIn pOut nP` with `2 ^ Γ.nktNPos t ≤ R`:
`_lab_cR : cR τ ≤ R * (numR + 1)`, `_lab_cJ : cJ τ ≤ (numJ + 1) * ((nPv + 1) * R)`, `_lab_cn : 2^|NS τ| ≤ R`, and the totals
`_lab_totW _totN _totJ` (prefix sums of `lab.nT` terms) `≤ numR*numJ*numR*nPv * (that)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Lab

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
  (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (pIn pOut nP : ℕ) {R : ℕ}
  (hR : 2 ^ Γ.nktNPos t ≤ R)

include hR

theorem sr2lnkrtTuAsB4_lab_cR (τ : ℕ) :
    (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).cR τ ≤ R * (numR + 1) := by
  show 2 ^ _ * (numR / Γ.PV t + 1) ≤ _
  exact Nat.mul_le_mul ((sr2lnkrtTuAsB4_RS_pow Γ t fp Y _ _ _).trans hR) (by have := Nat.div_le_self numR (Γ.PV t); omega)


theorem sr2lnkrtTuAsB4_lab_cJ (τ : ℕ) :
    (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).cJ τ ≤ (numJ + 1) * ((nPv + 1) * R) := by
  show sr2lvgSL numJ nP * (sr2lnktAO Γ t nPv * 2 ^ _) ≤ _
  refine Nat.mul_le_mul ?_ (Nat.mul_le_mul ?_ ((sr2lnkrtTuAsB4_NS_pow Γ t fp Y _ _ _).trans hR))
  · unfold sr2lvgSL; have := Nat.div_le_self numJ nP; omega
  · unfold sr2lnktAO; have := Nat.div_le_self nPv (Γ.PA t); omega

theorem sr2lnkrtTuAsB4_lab_totW :
    sr2lnkrtTuXpV (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).cR (fun _ => 1)
      (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).nT ≤
      (numR * numJ * numR * nPv) * (R * (numR + 1)) :=
  (sr2lnkrtTuAsB4_xp_le _ _ _ (sr2lnkrtTuAsB4_lab_cR Γ t fp Y inst π F pIn pOut nP hR)).trans
    (Nat.mul_le_mul_right _ (sr2lnkrtTuAsB4_nT_le Γ t fp Y inst π F))


theorem sr2lnkrtTuAsB4_lab_totJ :
    sr2lnkrtTuXpV (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).cJ (fun _ => 1)
      (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).nT ≤
      (numR * numJ * numR * nPv) * ((numJ + 1) * ((nPv + 1) * R)) :=
  (sr2lnkrtTuAsB4_xp_le _ _ _ (sr2lnkrtTuAsB4_lab_cJ Γ t fp Y inst π F pIn pOut nP hR)).trans
    (Nat.mul_le_mul_right _ (sr2lnkrtTuAsB4_nT_le Γ t fp Y inst π F))

end Lab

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
# Nested kind RAM, wTups package: the concrete atoms (`ModSr2LayNestedKindRamTuAsB4f`)

Prefix `sr2lnkrtTuAsB4`. Agent BN. **`sr2lnkrtTuAsB4_at`**: `Sr2lnkrtTuAsB4At (N ^ K) ..` at the concrete family
(`Λ = sr2lnkreΛ L`, `FT FV FA = sr2lnkreFT/FV/FA L nc`, `ks = Γ.ks`, `t = sr2lnksT`, `Kc = Γ.Kc`, `lab = sr2lnkiLab ..`,
`z = sr2lnkrtTuAsPSz lab cn nE nB nI nF numJ nP nPv`), `K = sr2lnkrtTuAsB4K L nc η`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- `E0`: the exponent of every small atom and instance size (`≤ N^E0`). -/
noncomputable def sr2lnkrtTuAsB4E0 (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  8 * sr2lnkrfdPkKa L nc η + 5 * L.nb + 3

/-- **The exponent `K`** of the atom bound `M = N^K`. -/
noncomputable def sr2lnkrtTuAsB4K (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  12 * sr2lnkrtTuAsB4E0 L nc η + 2 * sr2lnkvKt L η * sr2lnkrtTuAsB4C1 L nc + 3


theorem sr2lnkrtTuAsB4_prod_pos {l : List ℕ} (h : ∀ x ∈ l, 0 < x) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem sr2lnkrtTuAsB4_nFam_pos {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent}
    (Z : Sr2lnkdSplit Γ) (t : ℕ) : 1 ≤ Z.nFam t := by
  unfold Sr2lnkdSplit.nFam
  refine sr2lnkrtTuAsB4_prod_pos fun x hx => ?_
  unfold sr2lnklBs at hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact sr2lnklR_pos _ _ _ _ _

section At

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

set_option maxHeartbeats 16000000 in
/-- **The atoms of the B bundle at the concrete family**, `M = N ^ K`. Free parameters: `Dm Wm` (`≤ X = sr2lnkrfdPkX`),
`wm wmV wf` (`≤ sr2lnkrfdWm`), `FTl OTl` (lengths `≤ nb`), `cn` (`cn τ ≤ 2^NPos`, e.g. `2^|NS|`). -/
theorem sr2lnkrtTuAsB4_at {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {lim : Light.Limits} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
    (hnc : 0 < nc) (hη : 0 < η) (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N)
    (hpre : Sr2lcPre S0 η N es inst μ csr lim π POOL SLOTS BASE)
    (φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) →
      Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es))
    {B0 P FR EDGE POOL' nE nB nI nF PV PA SL AO nPv nTg Dm Wm wm wmV wf : ℕ} {cn : ℕ → ℕ} {FTl OTl : List ℕ}
    (hnPv : nPv = max nP ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es)))
    (hnB : nB = (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es))
    (hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es))
    (hnTg : nTg = (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es))
    (hnI : nI = sr2lnktNI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es))
    (hPV : PV = (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es))
    (hPA : PA = (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es))
    (hSL : SL = sr2lvgSL numJ nP)
    (hAO : AO = sr2lnktAO (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) nPv)
    (hcn : ∀ τ, cn τ ≤ 2 ^ (sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es))
    (hWm : Wm ≤ sr2lnkrfdPkX L nc η N) (hDm : Dm ≤ sr2lnkrfdPkX L nc η N)
    (hwm : wm ≤ sr2lnkrfdWm L nc) (hwmV : wmV ≤ sr2lnkrfdWm L nc) (hwf : wf ≤ sr2lnkrfdWm L nc)
    (hFTl : FTl.length ≤ L.nb) (hOTl : OTl.length ≤ L.nb) :
    Sr2lnkrtTuAsB4At (N ^ sr2lnkrtTuAsB4K L nc η) (sr2lnkreΛ L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc)
      (sr2lnkrtTuLayHv B0
        (sr2lnkrtTuAsPSz (sr2lnkiLab hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ) cn nE nB nI nF numJ nP nPv nTg) P
        (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc FR nF nB PV PA SL AO nPv EDGE POOL' numR)
      (sr2lnkreΓ hk hL nc om η N es).ks Dm Wm wm wmV wf FTl OTl
      (sr2lnkrtTuAsPSz (sr2lnkiLab hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ) cn nE nB nI nF numJ nP nPv nTg).totW
      (sr2lnkrtTuAsPSz (sr2lnkiLab hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ) cn nE nB nI nF numJ nP nPv nTg).totN
      (sr2lnkrtTuAsPSz (sr2lnkiLab hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ) cn nE nB nI nF numJ nP nPv nTg).totJ
      numJ nP nPv := by
  subst hnPv
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hN2 : 2 ≤ N := le_trans (by
    have : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos this) hN
  have hN1 : 1 ≤ N := by omega
  have hAt := sr2lnkrfd_pk_at hk hL nc om hnc hη.le hN hpre.dom
  have hSz := sr2lnkrfd_pk_sz hk hL nc om hnc hη.le hN hpre (nPv := max nP ((sr2lnkreΓ hk hL nc om η N es).PA
    (sr2lnksT L nc η N es))) rfl
  have hR := sr2lnkrtTuAsB4_pow_npos hk hL nc om hnc hη.le hN hpre.dom
  set Kp := sr2lnkrfdPkKa L nc η with hKp
  set E0 := sr2lnkrtTuAsB4E0 L nc η with hE0
  set RR := 2 * sr2lnkvKt L η * sr2lnkrtTuAsB4C1 L nc with hRR
  have hE0d : E0 = 8 * Kp + 5 * L.nb + 3 := rfl
  have pw : ∀ {x a K : ℕ}, x ≤ N ^ a → a ≤ K → x ≤ N ^ K := fun hx h => sr2lnkrtTuAsB4_pw hN1 hx h
  have a0 : ∀ {x : ℕ}, x ≤ N ^ Kp → x ≤ N ^ E0 := fun hx => pw hx (by omega)
  have hX : sr2lnkrfdPkX L nc η N ≤ N ^ E0 := by
    unfold sr2lnkrfdPkX; rw [← pow_mul]; exact Nat.pow_le_pow_right hN1 (by omega)
  have x0 : ∀ {y : ℕ}, y ≤ sr2lnkrfdPkX L nc η N → y ≤ N ^ E0 := fun hy => hy.trans hX
  have c0 : ∀ {c : ℕ}, c ≤ 5 * L.nb → c ≤ N ^ E0 := fun {c} hc =>
    (sr2lnkw_const_le hN2 c).trans (pw (le_refl _) (by omega))
  have hsucc : ∀ {y : ℕ}, y ≤ N ^ E0 → y + 1 ≤ N ^ (E0 + 1) := fun hy => sr2lnkrfd_pk_succ hN2 hy
  have eV := sr2lnkrfd_hv_prod_PV hk hL nc om (η := η) (N := N) (es := es)
  have eA := sr2lnkrfd_hv_prod_PA hk hL nc om (η := η) (N := N) (es := es)
  have hFI := sr2lnkrpc_nF_nI_le (sr2lnkreZ hk hL nc om η N es)
    (fun g => sr2lnkt_split_hZ hk hL _ _ _ η N es om g) (sr2lnksT L nc η N es)
  have hF1 := sr2lnkrtTuAsB4_nFam_pos (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es)
  have hnIb : nI ≤ N ^ Kp := by
    rw [hnI]
    exact (le_trans (Nat.le_mul_of_pos_left _ hF1) hFI).trans hAt.hnT
  -- the labelling
  have hQ : numR * numJ * numR * max nP ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es)) ≤
      N ^ (4 * E0) := by
    have h2 := sr2lnkrfd_pk_mul (sr2lnkrfd_pk_mul (sr2lnkrfd_pk_mul (x0 hSz.hR) (x0 hSz.hJ)) (x0 hSz.hR)) (x0 hSz.hPv)
    exact h2.trans (Nat.pow_le_pow_right hN1 (by omega))
  have hnTb : (sr2lnkiLab hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ).nT ≤ N ^ (4 * E0) := by
    have h1 : (sr2lnkiLab hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ).nT ≤
        numR * numJ * numR * max nP ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es)) :=
      sr2lnkrtTuAsB4_nT_le _ _ _ _ _ _ _
    exact h1.trans hQ
  have hnR1 : numR + 1 ≤ N ^ (E0 + 1) := hsucc (x0 hSz.hR)
  have hnJ1 : numJ + 1 ≤ N ^ (E0 + 1) := hsucc (x0 hSz.hJ)
  have hnPv1 : max nP ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es)) + 1 ≤ N ^ (E0 + 1) :=
    hsucc (x0 hSz.hPv)
  have hTW : sr2lnkrtTuXpV (sr2lnkiLab hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ).cR (fun _ => 1)
      (sr2lnkiLab hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ).nT ≤
      numR * numJ * numR * max nP ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es)) *
        (N ^ RR * (numR + 1)) :=
    sr2lnkrtTuAsB4_lab_totW _ _ _ _ _ _ _ _ _ _ hR
  have hTJ : sr2lnkrtTuXpV (sr2lnkiLab hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ).cJ (fun _ => 1)
      (sr2lnkiLab hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ).nT ≤
      numR * numJ * numR * max nP ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es)) *
        ((numJ + 1) * ((max nP ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es)) + 1) * N ^ RR)) :=
    sr2lnkrtTuAsB4_lab_totJ _ _ _ _ _ _ _ _ _ _ hR
  have hTN : sr2lnkrtTuXpV cn (fun _ => 1)
      (sr2lnkiLab hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ).nT ≤
      numR * numJ * numR * max nP ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es)) * N ^ RR :=
    (sr2lnkrtTuAsB4_xp_le cn (N ^ RR) _ (fun τ => (hcn τ).trans hR)).trans
      (Nat.mul_le_mul_right _ (sr2lnkrtTuAsB4_nT_le _ _ _ _ _ _ _))
  have bW : sr2lnkrtTuXpV (sr2lnkiLab hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ).cR (fun _ => 1)
      (sr2lnkiLab hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ).nT ≤ N ^ (6 * E0 + RR + 2) :=
    hTW.trans ((sr2lnkrfd_pk_mul hQ (sr2lnkrfd_pk_mul (le_refl (N ^ RR)) hnR1)).trans
      (Nat.pow_le_pow_right hN1 (by omega)))
  have bJ : sr2lnkrtTuXpV (sr2lnkiLab hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ).cJ (fun _ => 1)
      (sr2lnkiLab hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ).nT ≤ N ^ (6 * E0 + RR + 2) :=
    hTJ.trans ((sr2lnkrfd_pk_mul hQ (sr2lnkrfd_pk_mul hnJ1 (sr2lnkrfd_pk_mul hnPv1 (le_refl (N ^ RR))))).trans
      (Nat.pow_le_pow_right hN1 (by omega)))
  have bN : sr2lnkrtTuXpV cn (fun _ => 1)
      (sr2lnkiLab hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ).nT ≤ N ^ (6 * E0 + RR + 2) :=
    hTN.trans ((sr2lnkrfd_pk_mul hQ (le_refl (N ^ RR))).trans (Nat.pow_le_pow_right hN1 (by omega)))
  have eK : sr2lnkrtTuAsB4K L nc η = E0 + (E0 + 1) + 4 * E0 + (6 * E0 + RR + 2) := by
    unfold sr2lnkrtTuAsB4K; omega
  rw [eK]
  have hFT : (sr2lnkreFT L nc).wl.length = 2 * L.nb := by simp [sr2lnkreFT]
  have hFV : (sr2lnkreFV L nc).wl.length = 2 * L.nb := by simp [sr2lnkreFV]
  have hFA : (sr2lnkreFA L nc).wl.length = 5 * L.nb := by simp [sr2lnkreFA]
  have haPV : PV ≤ N ^ E0 := by rw [hPV, ← eV]; exact a0 hAt.fV
  have haPA : PA ≤ N ^ E0 := by rw [hPA, ← eA]; exact a0 hAt.fA
  have h2w : ∀ {x : ℕ}, x ≤ sr2lnkrfdWm L nc → 2 ^ x ≤ N ^ E0 := fun {x} hx =>
    a0 ((Nat.pow_le_pow_right two_pos hx).trans hAt.hwm)
  refine sr2lnkrtTuAsB4_at_pow (Ka := E0) (Kx := E0 + 1) (KT := 4 * E0) (KJ := 6 * E0 + RR + 2) hN1
    rfl rfl rfl (a0 hAt.ht) (a0 hAt.hKc) ?_ (a0 (hnF ▸ hAt.hnF)) (a0 (hnB ▸ hAt.hnB)) (a0 hnIb)
    haPV haPA ?_ ?_ ?_ (h2w hwm) (h2w hwmV) (h2w hwf)
    (a0 hAt.fT) (a0 (eV ▸ hAt.fV)) (a0 (eA ▸ hAt.fA)) (x0 hWm) (x0 hDm) ?_ ?_
    (pw (x0 hSz.hR) (by omega)) (pw (x0 hSz.hJ) (by omega)) (pw (x0 hSz.hP) (by omega))
    (pw (x0 hSz.hPv) (by omega)) ?_ ?_ hnTb (pw (a0 (by rw [hnTg]; exact hAt.hnT)) (by omega)) bW bN bJ
  · show L.nb ≤ _
    exact (sr2lnkw_const_le hN2 L.nb).trans (pw (le_refl _) (by omega))
  · rw [hFT]; exact c0 (by omega)
  · rw [hFV]; exact c0 (by omega)
  · rw [hFA]; exact c0 (by omega)
  · exact (le_trans hFTl (sr2lnkw_const_le hN2 L.nb)).trans (pw (le_refl _) (by omega))
  · exact (le_trans hOTl (sr2lnkw_const_le hN2 L.nb)).trans (pw (le_refl _) (by omega))
  · show SL ≤ _
    rw [hSL]; unfold sr2lvgSL
    exact (hsucc (x0 (hSz.hJ))).trans' (by have := Nat.div_le_self numJ nP; omega)
  · show AO ≤ _
    rw [hAO]; unfold sr2lnktAO
    exact (hsucc (x0 hSz.hPv)).trans' (by have := Nat.div_le_self (max nP ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es))) ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es)); omega)

end At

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
# Nested kind RAM, wTups package: B-chain structure and package arithmetic, part 1 (`ModSr2LayNestedKindRamTuAsTS1`)

Prefix `sr2lnkrtTuAsTS`. Agent TS.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem Sr2lnkrtTuAsB4At.remW {M M' : ℕ} {Λ : Sr2lnkrexrL} {FV FT FA : Sr2lnkrexrF} {h : Sr2lnkrtTuHv} {ks : ℕ → ℕ}
    {Dm Wm Wm' wm wmV wf : ℕ} {FTl OTl : List ℕ} {totW totN totJ numJ nPJ nPv : ℕ}
    (A : Sr2lnkrtTuAsB4At M Λ FV FT FA h ks Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv)
    (hM : M ≤ M') (hW : Wm' ≤ M') :
    Sr2lnkrtTuAsB4At M' Λ FV FT FA h ks Dm Wm' wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv :=
  ⟨A.one.trans hM, A.nkT, A.nkV, A.nkA, A.zt.trans hM, A.zKc.trans hM, A.zG.trans hM, A.znT.trans hM, A.znTg.trans hM,
    A.znF.trans hM, A.znB.trans hM, A.znI.trans hM, A.znR.trans hM, A.zPV.trans hM, A.zPA.trans hM,
    A.zSL.trans hM, A.zAO.trans hM, A.zlT.trans hM, A.zlV.trans hM, A.zlA.trans hM, A.z2wm.trans hM,
    A.z2wmV.trans hM, A.z2wf.trans hM, A.zpT.trans hM, A.zpV.trans hM, A.zpA.trans hM, hW, A.zDm.trans hM,
    A.zW.trans hM, A.zN.trans hM, A.zJ.trans hM, A.zFTl.trans hM, A.zOTl.trans hM, A.znJ.trans hM,
    A.znPJ.trans hM, A.znPv.trans hM⟩

section Num

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

/-- The concrete `Dm`: the product of the `FT` radices. -/
noncomputable def sr2lnkrtTuAsTSDm : ℕ :=
  ((sr2lnkreFT L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
    (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod

/-- The concrete `Wm := TbW + FV.prod + 2^wm * FA.prod` (as in the frame package). -/
noncomputable def sr2lnkrtTuAsTSWm : ℕ :=
  sr2lnkreTbW L nc om +
    ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod +
    2 ^ sr2lnkrfdWm L nc * ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod

/-- The exponent: `K` of BN plus the constant `TbW`. -/
noncomputable def sr2lnkrtTuAsTSK (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) : ℕ :=
  sr2lnkrtTuAsB4K L nc η + sr2lnkreTbW L nc om + sr2lnkreTbK L nc om 0 + 2

theorem sr2lnkrtTuAsTS_pow_ge {N c : ℕ} (hN : 2 ≤ N) : c ≤ N ^ c :=
  (Nat.lt_two_pow_self (n := c)).le.trans (Nat.pow_le_pow_left hN c)

/-- The concrete `Dm` and `Wm` are `≤ N^(K')`. -/
theorem sr2lnkrtTuAsTS_Wm_le {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {lim : Light.Limits} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
    (hnc : 0 < nc) (hη : 0 < η) (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N)
    (hpre : Sr2lcPre S0 η N es inst μ csr lim π POOL SLOTS BASE) :
    sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es) ≤ N ^ sr2lnkrtTuAsTSK L nc om η ∧
    sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es) ≤ N ^ sr2lnkrtTuAsTSK L nc om η := by
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hN2 : 2 ≤ N := le_trans (by
    have : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos this) hN
  have hN1 : 1 ≤ N := by omega
  have hSz := sr2lnkrfd_pk_sz hk hL nc om hnc hη.le hN hpre (nPv := max nP ((sr2lnkreΓ hk hL nc om η N es).PA
    (sr2lnksT L nc η N es))) rfl
  have hAt := sr2lnkrfd_pk_at hk hL nc om hnc hη.le hN hpre.dom
  have hX : sr2lnkrfdPkX L nc η N ≤ N ^ sr2lnkrtTuAsB4E0 L nc η := by
    unfold sr2lnkrfdPkX sr2lnkrtTuAsB4E0; rw [← pow_mul]; exact Nat.pow_le_pow_right hN1 (by omega)
  have hE : sr2lnkrtTuAsB4E0 L nc η + 2 ≤ sr2lnkrtTuAsTSK L nc om η := by
    unfold sr2lnkrtTuAsTSK sr2lnkrtTuAsB4K; omega
  have h1 : N ^ sr2lnkrtTuAsB4E0 L nc η ≤ N ^ (sr2lnkrtTuAsTSK L nc om η) :=
    Nat.pow_le_pow_right hN1 (by omega)
  have hT := sr2lnkrtTuAsTS_pow_ge (c := sr2lnkreTbW L nc om) hN2
  have hTK : N ^ sr2lnkreTbW L nc om * (4 * N ^ (sr2lnkrtTuAsB4E0 L nc η + 1)) ≤ N ^ (sr2lnkrtTuAsTSK L nc om η) := by
    have h4 : 4 ≤ N ^ 2 := by nlinarith
    calc N ^ sr2lnkreTbW L nc om * (4 * N ^ (sr2lnkrtTuAsB4E0 L nc η + 1))
        ≤ N ^ sr2lnkreTbW L nc om * (N ^ 2 * N ^ (sr2lnkrtTuAsB4E0 L nc η + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4)
      _ = N ^ (sr2lnkreTbW L nc om + 2 + (sr2lnkrtTuAsB4E0 L nc η + 1)) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right hN1 (by unfold sr2lnkrtTuAsTSK sr2lnkrtTuAsB4K; omega)
  have hE1 : 1 ≤ N ^ (sr2lnkrtTuAsB4E0 L nc η + 1) := Nat.one_le_pow _ _ (by omega)
  have hE0 : 2 ≤ N ^ (sr2lnkrtTuAsB4E0 L nc η + 1) := by
    have : 2 ≤ N ^ 1 := by simpa using hN2
    exact this.trans (Nat.pow_le_pow_right hN1 (by omega))
  have hXE : sr2lnkrfdPkX L nc η N ≤ N ^ (sr2lnkrtTuAsB4E0 L nc η + 1) :=
    hX.trans (Nat.pow_le_pow_right hN1 (by omega))
  refine ⟨?_, ?_⟩
  · unfold sr2lnkrtTuAsTSDm
    exact hSz.hXT.trans (hX.trans h1)
  · unfold sr2lnkrtTuAsTSWm
    have a1 := hSz.hXA
    have a2 : ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ sr2lnkrfdPkX L nc η N := by
      have := hAt.fV
      refine this.trans ?_
      unfold sr2lnkrfdPkX
      exact Nat.le_self_pow (by norm_num) _
    -- TbW + a2 + a1 ≤ N^TbW * X * 3 ... use TbW ≤ N^TbW, a ≤ X, with N^TbW * N^(E0+1) ≥ TbW + 2 X
    have hT1 : 1 ≤ N ^ sr2lnkreTbW L nc om := Nat.one_le_pow _ _ (by omega)
    have hP' : sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η N ≤
        N ^ sr2lnkreTbW L nc om * (4 * N ^ (sr2lnkrtTuAsB4E0 L nc η + 1)) := by
      nlinarith
    exact le_trans (by omega) hTK


include hk hL om in
/-- **`z.nE ≤ M`**: `nE` at most the edge bound (`edges card ≤ numR * numJ * numR * nP`, `sr2lnkrtTuAsB4_edges_le`). -/
theorem sr2lnkrtTuAsTS_nE_le {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {lim : Light.Limits} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
    (hnc : 0 < nc) (hη : 0 < η) (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N)
    (hpre : Sr2lcPre S0 η N es inst μ csr lim π POOL SLOTS BASE) {nE nPv : ℕ}
    (hPv : nPv ≤ sr2lnkrfdPkX L nc η N) {F : Sr2lcFrame numR numJ nPv} {π' : Fin numJ → Fin nPv}
    (hnE : nE ≤ (sr2lcEdges inst π' F).card) :
    nE ≤ N ^ sr2lnkrtTuAsB4K L nc η := by
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hN2 : 2 ≤ N := le_trans (by
    have : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos this) hN
  have hN1 : 1 ≤ N := by omega
  have hSz := sr2lnkrfd_pk_sz hk hL nc om hnc hη.le hN hpre (nPv := max nP ((sr2lnkreΓ hk hL nc om η N es).PA
    (sr2lnksT L nc η N es))) rfl
  have hX : sr2lnkrfdPkX L nc η N ≤ N ^ sr2lnkrtTuAsB4E0 L nc η := by
    unfold sr2lnkrfdPkX sr2lnkrtTuAsB4E0; rw [← pow_mul]; exact Nat.pow_le_pow_right hN1 (by omega)
  have h1 := sr2lnkrtTuAsB4_edges_le inst π' F
  have h2 : numR * numJ * numR * nPv ≤ N ^ (4 * sr2lnkrtTuAsB4E0 L nc η) := by
    have := sr2lnkrfd_pk_mul (sr2lnkrfd_pk_mul (sr2lnkrfd_pk_mul (hSz.hR.trans hX) (hSz.hJ.trans hX))
      (hSz.hR.trans hX)) (hPv.trans hX)
    exact this.trans (Nat.pow_le_pow_right hN1 (by omega))
  refine (hnE.trans (h1.trans h2)).trans (Nat.pow_le_pow_right hN1 ?_)
  unfold sr2lnkrtTuAsB4K; omega


set_option maxHeartbeats 16000000 in
include hk hL om in
/-- **The atoms of the B bundle with the concrete `Dm Wm`**, at `M = N ^ K'` (`K' = sr2lnkrtTuAsTSK`). -/
theorem sr2lnkrtTuAsTS_at {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {lim : Light.Limits} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
    (hnc : 0 < nc) (hη : 0 < η) (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N)
    (hpre : Sr2lcPre S0 η N es inst μ csr lim π POOL SLOTS BASE)
    (φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) →
      Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es))
    {B0 P FR EDGE POOL' nE nB nI nF PV PA SL AO nPv nTg wm wmV wf : ℕ} {cn : ℕ → ℕ} {FTl OTl : List ℕ}
    (hnPv : nPv = max nP ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es)))
    (hnB : nB = (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es))
    (hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es))
    (hnTg : nTg = (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es))
    (hnI : nI = sr2lnktNI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es))
    (hPV : PV = (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es))
    (hPA : PA = (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es))
    (hSL : SL = sr2lvgSL numJ nP)
    (hAO : AO = sr2lnktAO (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) nPv)
    (hcn : ∀ τ, cn τ ≤ 2 ^ (sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es))
    (hwm : wm ≤ sr2lnkrfdWm L nc) (hwmV : wmV ≤ sr2lnkrfdWm L nc) (hwf : wf ≤ sr2lnkrfdWm L nc)
    (hFTl : FTl.length ≤ L.nb) (hOTl : OTl.length ≤ L.nb) :
    Sr2lnkrtTuAsB4At (N ^ sr2lnkrtTuAsTSK L nc om η) (sr2lnkreΛ L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc)
      (sr2lnkrtTuLayHv B0
        (sr2lnkrtTuAsPSz (sr2lnkiLab hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ) cn nE nB nI nF numJ nP nPv nTg) P
        (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc FR nF nB PV PA SL AO nPv EDGE POOL' numR)
      (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es))
      (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) wm wmV wf FTl OTl
      (sr2lnkrtTuAsPSz (sr2lnkiLab hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ) cn nE nB nI nF numJ nP nPv nTg).totW
      (sr2lnkrtTuAsPSz (sr2lnkiLab hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ) cn nE nB nI nF numJ nP nPv nTg).totN
      (sr2lnkrtTuAsPSz (sr2lnkiLab hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ) cn nE nB nI nF numJ nP nPv nTg).totJ
      numJ nP nPv := by
  have hSz := sr2lnkrfd_pk_sz hk hL nc om hnc hη.le hN hpre (nPv := max nP ((sr2lnkreΓ hk hL nc om η N es).PA
    (sr2lnksT L nc η N es))) rfl
  have hWD := sr2lnkrtTuAsTS_Wm_le hk hL nc om hnc hη hN hpre
  have hN2 : 2 ≤ N := le_trans (by
    have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
    have : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos this) hN
  have hA := sr2lnkrtTuAsB4_at hk hL nc om hnc hη hN hpre φ hnPv hnB hnF hnTg hnI hPV hPA hSL hAO hcn
    (B0 := B0) (P := P) (FR := FR) (EDGE := EDGE) (POOL' := POOL') (nE := nE) (Wm := 0) (Dm := sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (Nat.zero_le _)
    (by unfold sr2lnkrtTuAsTSDm; exact hSz.hXT) hwm hwmV hwf hFTl hOTl
  refine hA.remW (Nat.pow_le_pow_right (by omega) ?_) hWD.2
  unfold sr2lnkrtTuAsTSK; omega
end Num

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: the B bundles `ChB7I`, `ChB12I` from `BNum` (`ModSr2LayNestedKindRamTuAsTS2`)

Prefix `sr2lnkrtTuAsTS`. Agent TS. `sr2lnkrtTuAsTS_B7I`, `sr2lnkrtTuAsTS_B12I`: the stage-independent bundles of the row rule and the
pool-decode rule at `M := S + 4000 Zb`, from `Sr2lnkrtTuBNum` (supplies `MW SM hFT hFV hWD hWV big hwf`) and the remaining structural hypotheses.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lnkrtTuAsTS_B7I {W : ℤ} {S Zb : ℕ} {Λ : Sr2lnkrexrL} {FV FT FA : Sr2lnkrexrF} {h : Sr2lnkrtTuHv} {ks : ℕ → ℕ}
    {Dm Wm wm wmV wf : ℕ} {FTl OTl : List ℕ} {totW totN totJ numJ nPJ nPv : ℕ}
    (B : Sr2lnkrtTuBNum W S Zb Λ FV FT FA h ks Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv)
    {Tab Meta : List ℕ} {off : ℕ → ℕ} {J Rm : ℕ} {mkx xv κv bv lv : ℕ → ℕ} {wd : ℕ → ℕ → ℕ → ℕ → ℕ} {c2 : ℕ → ℕ}
    (hoff : off h.nT = totW) (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm (S + 4000 * Zb)) (hJ : 6 * Λ.G ≤ J)
    (hnW : h.nW = 3 * h.nB) (hPV1 : 1 ≤ h.PV)
    (hc2 : ∀ τ < h.nT, 1 ≤ c2 τ ∧ off (τ + 1) = off τ + c2 τ * (h.nR / h.PV + 1))
    (hxT : ∀ τ < h.nT, xv τ < h.nTg) (hmkT : ∀ i < h.nF * h.nI, mkx i < h.nTg)
    (hlT : ∀ τ < h.nT, lv τ < h.nTg) (hbb : ∀ τ < h.nT, bv τ ≤ 1) (hκF : ∀ τ < h.nT, κv τ < h.nF)
    (hwl : ∀ y ∈ FT.wl, y ≤ wm) (hwlV : ∀ y ∈ FV.wl, y ≤ wmV)
    (hdD : ∀ x < h.nTg, ∀ j, incSplitDigit (FT.bs Λ h.t h.Kc ks) x j ≤ Dm)
    (wdW : ∀ τ ρ β k, wd τ ρ β k ≤ Wm) :
    Sr2lnkrtTuChB7I W S Λ FV FT Tab Meta h ks off h.nT h.nI J Dm Wm Rm (S + 4000 * Zb) wm wmV mkx xv κv bv lv wd c2 where
  HT := HT
  MW := B.hW
  SM := by omega
  hJ := hJ
  hFT := B.nkT
  hFV := B.nkV
  hnW := hnW
  hPV1 := hPV1
  hc2 := hc2
  hxT := hxT
  hmkT := hmkT
  hlT := hlT
  hbb := hbb
  hκF := hκF
  hdv := le_rfl
  hwl := hwl
  hwlV := hwlV
  hWD := B.wd7
  hdD := hdD
  hWV := B.wv7
  wdW := wdW
  big := B.big7 hoff

theorem sr2lnkrtTuAsTS_B12I {W : ℤ} {S Zb : ℕ} {Λ : Sr2lnkrexrL} {FV FT FA : Sr2lnkrexrF} {h : Sr2lnkrtTuHv} {ks : ℕ → ℕ}
    {Dm Wm wm wmV wf : ℕ} {FTl OTl : List ℕ} {totW totN totJ numJ nPJ nPv : ℕ}
    (B : Sr2lnkrtTuBNum W S Zb Λ FV FT FA h ks Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv)
    {Tab Meta : List ℕ} {noff pj cn cj : ℕ → ℕ} {J Rm : ℕ} {xv κv bv : ℕ → ℕ} {nd : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hn : noff h.nT = totN) (hp : pj h.nT = totJ)
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm (S + 4000 * Zb)) (hJ : 6 * Λ.G ≤ J)
    (hnW : h.nW = 3 * h.nB) (hSL1 : 1 ≤ h.SL) (hAO1 : 1 ≤ h.AO)
    (hcj : ∀ τ < h.nT, cj τ = h.SL * (h.AO * cn τ))
    (hxT : ∀ τ < h.nT, xv τ < h.nTg) (hκF : ∀ τ < h.nT, κv τ < h.nF) (hbb : ∀ τ < h.nT, bv τ ≤ 1)
    (hwl : ∀ y ∈ FT.wl, y ≤ wm) (hwlV : ∀ y ∈ FA.wl, y ≤ wmV)
    (hdD : ∀ x < h.nTg, ∀ j, incSplitDigit (FT.bs Λ h.t h.Kc ks) x j ≤ Dm)
    (hFTl : ∀ y ∈ FTl, y ≤ wf) (hOTl : ∀ y ∈ OTl, y ≤ wf)
    (ndW : ∀ τ ρ β k, nd τ ρ β k ≤ Wm) :
    Sr2lnkrtTuChB12I W S Λ FA FT Tab Meta FTl OTl h ks noff pj cn cj h.nT J Dm Wm Rm (S + 4000 * Zb) wm wmV wf
      xv κv bv nd where
  HT := HT
  MW := B.hW
  SM := by omega
  hJ := hJ
  hFT := B.nkT
  hFA := B.nkA
  hnW := hnW
  hSL1 := hSL1
  hAO1 := hAO1
  hcj := hcj
  hxT := hxT
  hκF := hκF
  hbb := hbb
  hwl := hwl
  hwlV := hwlV
  hWD := B.wd12
  hdD := hdD
  hWV := B.wv12
  hFTl := hFTl
  hOTl := hOTl
  hwf := B.hwf
  ndW := ndW
  big := B.big12 hn hp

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
# Nested kind RAM, wTups package: structural fields of the B bundles (`ModSr2LayNestedKindRamTuAsTS3`)

Prefix `sr2lnkrtTuAsTS`. Agent TS. Generic, small lemmas for the structural hypotheses of `sr2lnkrtTuAsTS_B7I/_B12I`:
`_hc2`, `_hcj` (block widths from the lab `cR cJ`), `_col_lt` (columns are `tagIx/famIx` of words), `_HT` (the table bundle at `M = S + 4000 Zb`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- `hc2`: the prefix-sum step `off (τ+1) = off τ + cr τ`, `cr τ = c2 τ * (nR / PV + 1)`, `1 ≤ c2 τ`. -/
theorem sr2lnkrtTuAsTS_hc2 {nT nR PV : ℕ} {off cr c2 : ℕ → ℕ}
    (hstep : ∀ τ < nT, off (τ + 1) = off τ + cr τ) (hcr : ∀ τ < nT, cr τ = c2 τ * (nR / PV + 1))
    (hc : ∀ τ < nT, 1 ≤ c2 τ) :
    ∀ τ < nT, 1 ≤ c2 τ ∧ off (τ + 1) = off τ + c2 τ * (nR / PV + 1) :=
  fun τ hτ => ⟨hc τ hτ, by rw [hstep τ hτ, hcr τ hτ]⟩


/-- A column of `tagIx` values is `< nTag` (and a column of `famIx` values `< nFam`). -/
theorem sr2lnkrtTuAsTS_tag_lt {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) {t nT : ℕ}
    (hnT : nT = Y.nTag t) {xv : ℕ → ℕ} {a : ℕ → ℕ} (hx : ∀ τ, xv τ = Y.tagIx t (a τ)) :
    ∀ τ, xv τ < nT := fun τ => by rw [hx τ, hnT]; exact sr2lnkec_tagIx_lt Y t _

theorem sr2lnkrtTuAsTS_fam_lt {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) {t nF : ℕ}
    (hnF : nF = Y.nFam t) {kv : ℕ → ℕ} {a : ℕ → ℕ} (hk : ∀ τ, kv τ = Y.famIx t (a τ)) :
    ∀ τ, kv τ < nF := fun τ => by rw [hk τ, hnF]; exact sr2lnkec_famIx_lt Y t _

/-- `hdD`: with `Dm := (FT.bs ..).prod` and `nT ≤ Dm`, every digit of `x < nT` is `≤ Dm`. -/
theorem sr2lnkrtTuAsTS_hdD {bs : List ℕ} {nT Dm : ℕ} (hDm : nT ≤ Dm) :
    ∀ x < nT, ∀ j, incSplitDigit bs x j ≤ Dm := fun x hx j =>
  (sr2lnkre_digit_le_self bs x j).trans (by omega)

/-- `HT` of the table bundle at `M = S + 4000 Zb`, given `Dm, Wm ≤ M0`, `TbK 0 ≤ M0`, `Zb = 4 M0^3`. -/
theorem sr2lnkrtTuAsTS_HT (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) {Dm Wm M0 S : ℕ}
    (hD : Dm ≤ M0) (hW : Wm ≤ M0) (hTb : sr2lnkreTbK L nc om 0 ≤ M0) (hT : sr2lnkreTbW L nc om ≤ Wm) (hM : 1 ≤ M0) :
    Sr2lnkrtEdXTB (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (6 * L.nb) Dm Wm (sr2lnkreTbR L nc)
      (S + 4000 * sr2lnkrtTuAsB4Zb M0) := by
  refine sr2lnkre_XTB' nc om hT ?_
  have h1 : sr2lnkreTbK L nc om Dm ≤ (Dm + 1) * sr2lnkreTbK L nc om 0 := sr2lnkrfdPc_tbK_le L nc om Dm
  have h2 : (Dm + 1) * sr2lnkreTbK L nc om 0 ≤ (M0 + 1) * M0 :=
    Nat.mul_le_mul (by omega) hTb
  have h3 : M0 * M0 ≤ M0 ^ 3 := by
    calc M0 * M0 = M0 * M0 * 1 := by ring
      _ ≤ M0 * M0 * M0 := Nat.mul_le_mul_left _ hM
      _ = M0 ^ 3 := by ring
  have h4 : M0 ≤ M0 ^ 3 := le_trans (Nat.le_mul_of_pos_left _ hM) h3
  have e : (M0 + 1) * M0 = M0 * M0 + M0 := by ring
  unfold sr2lnkrtTuAsB4Zb
  omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: concrete word bounds and structural fields of the B bundles (`ModSr2LayNestedKindRamTuAsTLB4`)

Prefix `sr2lnkrtTuAsTLB`. Agent TL. At the concrete lab (`sr2lnkreΓ` ..): `hwl hwlV` (radix word lengths `≤ wm := sr2lnkreWm`, from `sr2lnkreFT_le ..`),
`hJ` (`6 * Λ.G ≤ 6 * L.nb`), `wdW` / `ndW` (every donor-table value `nktRd f s g c k` is `≤ Wm`, hence also every value of a guarded
decoding `wLab`), `hbb` (`bv ≤ 1`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Num

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}



/-- **Every donor-table value is `≤ 2 ^ fdWm`** (`nktRd < 2 ^ nktWd g k`, `nktWd ≤ fdWm`). -/
theorem sr2lnkrtTuAsTLB_rd_le (f : ℕ → Bool) (s g c k : ℕ) (hg : g < L.nb) (hk3 : k < 3) :
    (sr2lnkreΓ hk hL nc om η N es).nktRd f s g c k ≤ 2 ^ sr2lnkrfdWm L nc := by
  refine ((sr2lnkreΓ hk hL nc om η N es).sr2lnkrtEdNb_rd_lt f s g c k).le.trans ?_
  exact Nat.pow_le_pow_right two_pos (sr2lnkrfd_nktWd_le hk hL nc om g k hg hk3)

/-- `2 ^ fdWm ≤ Wm` for the concrete `Wm := TbW + FV.prod + 2^fdWm * FA.prod` (the radix product of `FA` is positive). -/
theorem sr2lnkrtTuAsTLB_pow_le_Wm :
    2 ^ sr2lnkrfdWm L nc ≤ sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es) := by
  unfold sr2lnkrtTuAsTSWm
  have hp : 0 < ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod :=
    sr2lnkrtTuAsB4_prod_pos (fun x hx => sr2lnkrexe_bs_one _ _ _ x hx)
  calc 2 ^ sr2lnkrfdWm L nc = 2 ^ sr2lnkrfdWm L nc * 1 := by ring
    _ ≤ 2 ^ sr2lnkrfdWm L nc * ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod := Nat.mul_le_mul_left _ hp
    _ ≤ _ := by omega

/-- **`wdW` / `ndW`**: a table value defined as `nktRd f s g c k` for an in-range block (`g < nb`, `k < 3`) is `≤ Wm`. -/
theorem sr2lnkrtTuAsTLB_wdW (f : ℕ → Bool) (s g c k : ℕ) (hg : g < L.nb) (hk3 : k < 3) :
    (sr2lnkreΓ hk hL nc om η N es).nktRd f s g c k ≤ sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es) :=
  (sr2lnkrtTuAsTLB_rd_le hk hL nc om f s g c k hg hk3).trans (sr2lnkrtTuAsTLB_pow_le_Wm hk hL nc om)

end Num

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
# Nested kind RAM, wTups package: the donor-table values `wV`, `nV` at the lab (`ModSr2LayNestedKindRamTuAsTLD2`)

Prefix `sr2lnkrtTuAsTLD`. Agent TL3. The tables `wV`, `nV` of `sr2lnkrtTuAsTLB_inst` (`qf`-INDEPENDENT) are the guarded lab words
`wr tr τ ρ j = if j/3 < nB then nktRd (sr2lnktF .. (tr τ) ρ 0) (j/3/Kc/G) (j/3/Kc%G) (j/3%Kc) (j%3) else 0` (`nr`: bits `sr2lnktF .. 0 ρ`).
* `_wr_blk` / `_nr_blk`: at `j = 3 * bIx s g c + k` (in range) the word is `nktRd (sr2lnktF ..) s g c k`: the `hwd` of `sr2lnkrtTuChBLab_row` (and `hnd` of
  `sr2lnkrtTuChBLab_dp`) with `wd τ ρ β k := wr tr τ ρ (3 * β + k)`.
* `_wr_le`, `_nr_le`: every value is `≤ Wm` given `nktRd ≤ Wm` on in-range blocks.
-/

namespace APSPResearch.Modular.SharedRows

section Wr

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))

/-- The guarded donor table of the WB stage (child row bits `ρ`, tuple bits from `tr τ`). -/
def sr2lnkrtTuAsTLDwr (nB : ℕ) (tr : ℕ → Bool × ℕ × ℕ × ℕ) (τ ρ j : ℕ) : ℕ :=
  if j / 3 < nB then
    Γ.nktRd (sr2lnktF Γ t fp (sr2lnktYOf Z t fp) (tr τ).1 (tr τ).2.1 (tr τ).2.2.1 (tr τ).2.2.2 ρ 0)
      (j / 3 / Γ.Kc / sr2lnklG ent) (j / 3 / Γ.Kc % sr2lnklG ent) (j / 3 % Γ.Kc) (j % 3)
  else 0

/-- The guarded donor table of the NB stage (name bits `ρ`). -/
def sr2lnkrtTuAsTLDnr (nB : ℕ) (tr : ℕ → Bool × ℕ × ℕ × ℕ) (τ ρ j : ℕ) : ℕ :=
  if j / 3 < nB then
    Γ.nktRd (sr2lnktF Γ t fp (sr2lnktYOf Z t fp) (tr τ).1 (tr τ).2.1 (tr τ).2.2.1 (tr τ).2.2.2 0 ρ)
      (j / 3 / Γ.Kc / sr2lnklG ent) (j / 3 / Γ.Kc % sr2lnklG ent) (j / 3 % Γ.Kc) (j % 3)
  else 0

variable {Z t fp}

theorem sr2lnkrtTuAsTLD_blk_idx {s g c k : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.Kc) (hk : k < 3) :
    Z.bIx s g c < Z.nBlk t ∧ (3 * Z.bIx s g c + k) / 3 = Z.bIx s g c ∧ (3 * Z.bIx s g c + k) % 3 = k := by
  have hlt : Z.bIx s g c < Z.nBlk t := by
    unfold Sr2lnkdSplit.bIx Sr2lnkdSplit.nBlk
    exact sr2lnkre_bIx_lt hs hg hc
  exact ⟨hlt, by omega, by omega⟩

/-- **`hwd`**: the WB table at `3 β + k` of block `β = bIx s g c` is the lab word. -/
theorem sr2lnkrtTuAsTLD_wr_blk {tr : ℕ → Bool × ℕ × ℕ × ℕ} {τ ρ s g c k : ℕ} (hs : s < t) (hg : g < sr2lnklG ent)
    (hc : c < Γ.Kc) (hk : k < 3) :
    sr2lnkrtTuAsTLDwr Z t fp (Z.nBlk t) tr τ ρ (3 * Z.bIx s g c + k) =
      Γ.nktRd (sr2lnktF Γ t fp (sr2lnktYOf Z t fp) (tr τ).1 (tr τ).2.1 (tr τ).2.2.1 (tr τ).2.2.2 ρ 0) s g c k := by
  obtain ⟨h1, h2, h3⟩ := sr2lnkrtTuAsTLD_blk_idx (Z := Z) hs hg hc hk
  unfold sr2lnkrtTuAsTLDwr
  rw [if_pos (by rw [h2]; exact h1)]
  rw [h2, h3]
  obtain ⟨d1, d2, d3⟩ := sr2lnkre_bIx_div (s := s) (g := g) (c := c) (G := sr2lnklG ent) (Kc := Γ.Kc) hg hc
  unfold Sr2lnkdSplit.bIx
  rw [d1, d2, d3]

/-- **`hnd`**: the NB table at `3 β + k`. -/
theorem sr2lnkrtTuAsTLD_nr_blk {tr : ℕ → Bool × ℕ × ℕ × ℕ} {τ ρ s g c k : ℕ} (hs : s < t) (hg : g < sr2lnklG ent)
    (hc : c < Γ.Kc) (hk : k < 3) :
    sr2lnkrtTuAsTLDnr Z t fp (Z.nBlk t) tr τ ρ (3 * Z.bIx s g c + k) =
      Γ.nktRd (sr2lnktF Γ t fp (sr2lnktYOf Z t fp) (tr τ).1 (tr τ).2.1 (tr τ).2.2.1 (tr τ).2.2.2 0 ρ) s g c k := by
  obtain ⟨h1, h2, h3⟩ := sr2lnkrtTuAsTLD_blk_idx (Z := Z) hs hg hc hk
  unfold sr2lnkrtTuAsTLDnr
  rw [if_pos (by rw [h2]; exact h1)]
  rw [h2, h3]
  obtain ⟨d1, d2, d3⟩ := sr2lnkre_bIx_div (s := s) (g := g) (c := c) (G := sr2lnklG ent) (Kc := Γ.Kc) hg hc
  unfold Sr2lnkdSplit.bIx
  rw [d1, d2, d3]

/-- Every value of `wr` is `≤ Wm` given the bound on in-range lab words. -/
theorem sr2lnkrtTuAsTLD_wr_le {Wm : ℕ} (hG : 0 < sr2lnklG ent) (hW : ∀ f s g c k, g < sr2lnklG ent → k < 3 → Γ.nktRd f s g c k ≤ Wm)
    (tr : ℕ → Bool × ℕ × ℕ × ℕ) (nB τ ρ j : ℕ) : sr2lnkrtTuAsTLDwr Z t fp nB tr τ ρ j ≤ Wm := by
  unfold sr2lnkrtTuAsTLDwr
  split_ifs
  · refine hW _ _ _ _ _ ?_ (Nat.mod_lt _ (by norm_num))
    exact Nat.mod_lt _ hG
  · exact Nat.zero_le _

theorem sr2lnkrtTuAsTLD_nr_le {Wm : ℕ} (hG : 0 < sr2lnklG ent) (hW : ∀ f s g c k, g < sr2lnklG ent → k < 3 → Γ.nktRd f s g c k ≤ Wm)
    (tr : ℕ → Bool × ℕ × ℕ × ℕ) (nB τ ρ j : ℕ) : sr2lnkrtTuAsTLDnr Z t fp nB tr τ ρ j ≤ Wm := by
  unfold sr2lnkrtTuAsTLDnr
  split_ifs
  · refine hW _ _ _ _ _ ?_ (Nat.mod_lt _ (by norm_num))
    exact Nat.mod_lt _ hG
  · exact Nat.zero_le _

end Wr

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
# Nested kind RAM, wTups package: the WB / NB stage values are the lab words (`ModSr2LayNestedKindRamTuAsTLD3`)

Prefix `sr2lnkrtTuAsTLD`. Agent TL3. Generic over `Γ Z fp`.
* `_hdb`: the donor bits `NxDbV Wn (wd τ)` of staged words `wd τ (3 bIx s g c + k) = nktRd (nktBit fp t v a) s g c k` are `nktBit` on every real/target position.
* `_wbVf`: `sr2lnkrtTuWbVf Wn bb T E Pm wd τ ρ (3 bIx + k) = nktRd (sr2lnktF .. b l κ (pack ZS f) ρ 0) s g c k` (`f = nktBit fp t v a`), given the mask semantics.
* `_nbVf`: the same for `sr2lnkrtTuNbVf` (name bits `nm`).
-/

namespace APSPResearch.Modular.SharedRows

section Br

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))

theorem sr2lnkrtTuAsTLD_hdb {v a : ℕ} {wd : ℕ → ℕ}
    (hwd : ∀ s < t, ∀ g < sr2lnklG ent, ∀ c < Γ.Kc, ∀ k < 3,
      wd (3 * Z.bIx s g c + k) = Γ.nktRd (Γ.nktBit fp t v a) s g c k) {p : ℕ} (hp : p < Γ.nktNPos t) :
    sr2lnkrtTuNxDbV Γ.nktW wd p = if Γ.nktBit fp t v a p then 1 else 0 := by
  have h := sr2lnkre_fb_eq Z t fp (v := v) (a := a) (wd := fun β k => wd (3 * β + k))
    (fun s hs g hg c hc k hk => hwd s hs g hg c hc k hk) hp
  have e : sr2lnkrtEdBdDV Γ.nktW (fun β k => wd (3 * β + k)) p = sr2lnkrtTuNxDbV Γ.nktW wd p := by
    unfold sr2lnkrtEdBdDV
    have : (fun j => wd (3 * (j / 3) + j % 3)) = wd := by
      funext j; rw [Nat.div_add_mod]
    simp only [this]
  rw [e] at h
  have hle := sr2lnkrtEdBd_db_le Γ.nktW wd p
  cases hb : Γ.nktBit fp t v a p
  · rw [hb] at h
    have : ¬ (sr2lnkrtTuNxDbV Γ.nktW wd p = 1) := by simpa using h
    simp only [Bool.false_eq_true, ite_false]; omega
  · rw [hb] at h
    have : sr2lnkrtTuNxDbV Γ.nktW wd p = 1 := by simpa using h
    simp only [ite_true]; omega

variable {Z t fp}

/-- **The WB stage value is the lab word.** -/
theorem sr2lnkrtTuAsTLD_wbVf {v a : ℕ} {bb : ℕ → Bool} {T E Pm : ℕ → ℕ → Bool} {wd : ℕ → ℕ → ℕ}
    {Wn τ ρ s g c k : ℕ} {l κ : ℕ} (hWn : Wn = Γ.nktW)
    (hwd : ∀ s < t, ∀ g < sr2lnklG ent, ∀ c < Γ.Kc, ∀ k < 3,
      wd τ (3 * Z.bIx s g c + k) = Γ.nktRd (Γ.nktBit fp t v a) s g c k)
    (hQ : ∀ p, (if bb τ then E τ p else T τ p) = true ↔ p ∈ sr2lnktQ Γ t fp (sr2lnktYOf Z t fp) (bb τ) κ)
    (hP : ∀ p, Pm τ p = true ↔ p ∈ Γ.nktTgt fp t l)
    (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.Kc) (hk : k < 3) :
    sr2lnkrtTuWbVf Wn bb T E Pm wd τ ρ (3 * Z.bIx s g c + k) =
      Γ.nktRd (sr2lnktF Γ t fp (sr2lnktYOf Z t fp) (bb τ) l κ
        (sr2lvgPack (sr2lnktZS Γ t fp (sr2lnktYOf Z t fp) (bb τ) l κ) (Γ.nktBit fp t v a)) ρ 0) s g c k := by
  unfold sr2lnkrtTuWbVf
  refine sr2lnkrtTuBr_wbV Γ t fp (sr2lnktYOf Z t fp) (T := T τ) (E := E τ) (Pm := Pm τ) (Γ.nktBit fp t v a) hQ hP ?_
    (sr2lnkrtTuAsSZ_Q_real_inst Z t fp _ _) hg hc hk (by unfold Sr2lnkdSplit.bIx; ring) hWn
  intro p hp
  have hpQ := Finset.sdiff_subset hp
  have hlt := Finset.mem_range.1 (sr2lnkrtEdZs_Q_sub Γ t fp Z (bb τ) κ hpQ)
  subst hWn
  exact sr2lnkrtTuAsTLD_hdb Z t fp (wd := wd τ) hwd hlt

/-- **The NB stage value is the lab word.** -/
theorem sr2lnkrtTuAsTLD_nbVf {v a : ℕ} {bb : ℕ → Bool} {T E Pm Rm : ℕ → ℕ → Bool} {wd : ℕ → ℕ → ℕ}
    {Wn τ nm s g c k : ℕ} {l κ : ℕ} (hWn : Wn = Γ.nktW)
    (hwd : ∀ s < t, ∀ g < sr2lnklG ent, ∀ c < Γ.Kc, ∀ k < 3,
      wd τ (3 * Z.bIx s g c + k) = Γ.nktRd (Γ.nktBit fp t v a) s g c k)
    (hQ : ∀ p, (if bb τ then E τ p else T τ p) = true ↔ p ∈ sr2lnktQ Γ t fp (sr2lnktYOf Z t fp) (bb τ) κ)
    (hP : ∀ p, Pm τ p = true ↔ p ∈ Γ.nktTgt fp t l) (hR : ∀ p, Rm τ p = true ↔ p ∈ Γ.nktReal t)
    (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.Kc) (hk : k < 3) :
    sr2lnkrtTuNbVf Wn bb T E Pm Rm wd τ nm (3 * Z.bIx s g c + k) =
      Γ.nktRd (sr2lnktF Γ t fp (sr2lnktYOf Z t fp) (bb τ) l κ
        (sr2lvgPack (sr2lnktZS Γ t fp (sr2lnktYOf Z t fp) (bb τ) l κ) (Γ.nktBit fp t v a)) 0 nm) s g c k := by
  unfold sr2lnkrtTuNbVf
  refine sr2lnkrtTuBr_nbV Γ t fp (sr2lnktYOf Z t fp) (T := T τ) (E := E τ) (Pm := Pm τ) (Rl := Rm τ)
    (Γ.nktBit fp t v a) hQ hP hR ?_ (sr2lnkrtTuAsSZ_Q_real_inst Z t fp _ _) hg hc hk
    (by unfold Sr2lnkdSplit.bIx; ring) hWn
  intro p hp
  have hpQ := Finset.sdiff_subset hp
  have hlt := Finset.mem_range.1 (sr2lnkrtEdZs_Q_sub Γ t fp Z (bb τ) κ hpQ)
  subst hWn
  exact sr2lnkrtTuAsTLD_hdb Z t fp (wd := wd τ) hwd hlt

end Br

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: column bounds at the lab (`ModSr2LayNestedKindRamTuAsTLD4`)

Prefix `sr2lnkrtTuAsTLD`. Agent TL3. Generic over `Γ Z fp`.
-/

namespace APSPResearch.Modular.SharedRows

section Cols

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  {numR numJ nPv : ℕ} (π : Fin numJ → Fin nPv) (lst : List (Sr2lcEdge numR numJ nPv)) (qf : ℕ → ℕ)

theorem sr2lnkrtTuAsTLD_hxT {nTg : ℕ} (hnT : nTg = Z.nTag t) (τ : ℕ) : sr2lnkrtTuAsTLBXv Z t lst qf τ < nTg :=
  sr2lnkrtTuAsTS_tag_lt Z hnT (fun _ => rfl) τ

theorem sr2lnkrtTuAsTLD_hlT {nTg : ℕ} (hnT : nTg = Z.nTag t) (τ : ℕ) : sr2lnkrtTuAsTLBLv Z t π lst qf τ < nTg :=
  sr2lnkrtTuAsTS_tag_lt Z hnT (fun _ => rfl) τ

theorem sr2lnkrtTuAsTLD_hκF {nF : ℕ} (hnF : nF = Z.nFam t) (τ : ℕ) : sr2lnkrtTuAsTLBKv Z t lst qf τ < nF :=
  sr2lnkrtTuAsTS_fam_lt Z hnF (fun _ => rfl) τ

theorem sr2lnkrtTuAsTLD_hk1F {nF : ℕ} (hnF : nF = Z.nFam t) (τ : ℕ) : sr2lnkrtTuAsTLBK1 Z t π lst qf τ < nF :=
  sr2lnkrtTuAsTS_fam_lt Z hnF (fun _ => rfl) τ

theorem sr2lnkrtTuAsTLD_hbb (τ : ℕ) : sr2lnkrtTuAsTLBBv Z t π lst qf τ ≤ 1 := by
  unfold sr2lnkrtTuAsTLBBv; split_ifs <;> omega

theorem sr2lnkrtTuAsTLD_hmkX {nTg nI : ℕ} (hnT : nTg = Z.nTag t) (mkX : ℕ → ℕ → ℕ)
    (hmkX : ∀ κ g, mkX κ g = Z.tagIx t (sr2lnktMk Z t κ g)) (i : ℕ) :
    sr2lnkrtTuChB8Fl nI mkX i < nTg := by
  unfold sr2lnkrtTuChB8Fl
  rw [hmkX, hnT]; exact sr2lnkec_tagIx_lt Z t _

end Cols

/-- **`hc2`** of the bchain for `c2 τ = 2 ^ k τ` and `cr τ = 2 ^ k τ * (nR / PV + 1)` (the lab's `cR`). -/
theorem sr2lnkrtTuAsTLD_hc2 {nT nR PV : ℕ} {off cr : ℕ → ℕ} {k : ℕ → ℕ}
    (hstep : ∀ τ < nT, off (τ + 1) = off τ + cr τ) (hcr : ∀ τ < nT, cr τ = 2 ^ k τ * (nR / PV + 1)) :
    ∀ τ < nT, 1 ≤ 2 ^ k τ ∧ off (τ + 1) = off τ + 2 ^ k τ * (nR / PV + 1) :=
  sr2lnkrtTuAsTS_hc2 (c2 := fun τ => 2 ^ k τ) hstep hcr (fun _ _ => Nat.one_le_two_pow)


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
# Nested kind RAM, wTups package: the totals of the labelling by pairs (`ModSr2LayNestedKindRamTuAsSZ1c`)

Prefix `sr2lnkrtTuAsSZ`. Agent SZ1. Generic over the geometry. For
`lab = sr2lnktLab Γ t fp Y inst π F pIn pOut nP` on the nested frame, if `Q ⊆ Real` and
`2^{|Real|} ≤ PV · PA`:
* `_totW`: `Σ cR ≤ |pairs| · PA · (numR + PV)`;
* `_totN`: `Σ 2^{|NS|} ≤ |pairs| · PV · PA`;
* `_totJ`: `Σ cJ ≤ |pairs| · SL · AO · PV · PA`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Tot

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
  (hQ : ∀ b κ, sr2lnktQ Γ t fp Y b κ ⊆ Γ.nktReal t)
  (hReal : 2 ^ (Γ.nktReal t).card ≤ Γ.PV t * Γ.PA t)
  {numR numI numJ w nP nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (pIn pOut : ℕ)

include hQ hReal

theorem sr2lnkrtTuAsSZ_totW :
    sr2lnkrtTuXpV (sr2lnktLab Γ t fp Y inst π
        (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) pIn pOut nP).cR (fun _ => 1)
      (sr2lnktLab Γ t fp Y inst π
        (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) pIn pOut nP).nT ≤
      (sr2lnktPairs Γ t Y).length * (Γ.PA t * (numR + Γ.PV t)) := by
  unfold sr2lnkrtTuXpV
  have h := sr2lnkrtTuAsSZ_pair_sum Γ t fp Y (nP := nP) inst π
    (fun k => 2 ^ (sr2lnktRS Γ t fp Y k.1 k.2.1 k.2.2).card * (numR / Γ.PV t + 1))
    (Γ.PA t * (numR + Γ.PV t)) (fun k _ => by
      have h1 := sr2lnkrtTuAsSZ_Q_real Γ t fp Y hQ k.1 k.2.1 k.2.2
      have h2 : 2 ^ (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card *
          2 ^ (sr2lnktRS Γ t fp Y k.1 k.2.1 k.2.2).card ≤ Γ.PV t * Γ.PA t := by
        rw [← pow_add]
        exact (Nat.pow_le_pow_right two_pos h1).trans hReal
      have h3 : Γ.PV t * (numR / Γ.PV t) ≤ numR := Nat.mul_div_le _ _
      calc 2 ^ (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card *
            (2 ^ (sr2lnktRS Γ t fp Y k.1 k.2.1 k.2.2).card * (numR / Γ.PV t + 1))
          = (2 ^ (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card *
              2 ^ (sr2lnktRS Γ t fp Y k.1 k.2.1 k.2.2).card) * (numR / Γ.PV t + 1) := by ring
        _ ≤ (Γ.PV t * Γ.PA t) * (numR / Γ.PV t + 1) := Nat.mul_le_mul_right _ h2
        _ = Γ.PA t * (Γ.PV t * (numR / Γ.PV t) + Γ.PV t) := by ring
        _ ≤ Γ.PA t * (numR + Γ.PV t) := Nat.mul_le_mul_left _ (by omega))
  simp only [mul_one]
  exact h

theorem sr2lnkrtTuAsSZ_totN (cn : ℕ → ℕ)
    (hcn : ∀ τ, cn τ = 2 ^ (sr2lnktNS Γ t fp Y
      (sr2lnktTr Γ t fp Y inst π (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) τ).1
      (sr2lnktTr Γ t fp Y inst π (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) τ).2.1
      (sr2lnktTr Γ t fp Y inst π (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) τ).2.2.1).card) :
    sr2lnkrtTuXpV cn (fun _ => 1)
      (sr2lnktLab Γ t fp Y inst π
        (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) pIn pOut nP).nT ≤
      (sr2lnktPairs Γ t Y).length * (Γ.PV t * Γ.PA t) := by
  unfold sr2lnkrtTuXpV
  have h := sr2lnkrtTuAsSZ_pair_sum Γ t fp Y (nP := nP) inst π
    (fun k => 2 ^ (sr2lnktNS Γ t fp Y k.1 k.2.1 k.2.2).card)
    (Γ.PV t * Γ.PA t) (fun k _ => by
      have h1 := sr2lnkrtTuAsSZ_ZS_NS Γ t fp Y hQ k.1 k.2.1 k.2.2
      rw [← pow_add]
      exact (Nat.pow_le_pow_right two_pos h1).trans hReal)
  simp only [mul_one, hcn]
  exact h

theorem sr2lnkrtTuAsSZ_totJ :
    sr2lnkrtTuXpV (sr2lnktLab Γ t fp Y inst π
        (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) pIn pOut nP).cJ (fun _ => 1)
      (sr2lnktLab Γ t fp Y inst π
        (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) pIn pOut nP).nT ≤
      (sr2lnktPairs Γ t Y).length *
        (sr2lvgSL numJ nP * (sr2lnktAO Γ t nPv * (Γ.PV t * Γ.PA t))) := by
  unfold sr2lnkrtTuXpV
  have h := sr2lnkrtTuAsSZ_pair_sum Γ t fp Y (nP := nP) inst π
    (fun k => sr2lvgSL numJ nP * (sr2lnktAO Γ t nPv * 2 ^ (sr2lnktNS Γ t fp Y k.1 k.2.1 k.2.2).card))
    (sr2lvgSL numJ nP * (sr2lnktAO Γ t nPv * (Γ.PV t * Γ.PA t))) (fun k _ => by
      have h1 := sr2lnkrtTuAsSZ_ZS_NS Γ t fp Y hQ k.1 k.2.1 k.2.2
      have h2 : 2 ^ (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card *
          2 ^ (sr2lnktNS Γ t fp Y k.1 k.2.1 k.2.2).card ≤ Γ.PV t * Γ.PA t := by
        rw [← pow_add]
        exact (Nat.pow_le_pow_right two_pos h1).trans hReal
      calc 2 ^ (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card *
            (sr2lvgSL numJ nP * (sr2lnktAO Γ t nPv * 2 ^ (sr2lnktNS Γ t fp Y k.1 k.2.1 k.2.2).card))
          = sr2lvgSL numJ nP * (sr2lnktAO Γ t nPv *
            (2 ^ (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card *
              2 ^ (sr2lnktNS Γ t fp Y k.1 k.2.1 k.2.2).card)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2))
  simp only [mul_one]
  exact h

end Tot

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
# Nested kind RAM, wTups package: the natural-number size bounds at the instance (`ModSr2LayNestedKindRamTuAsSZ1f`)

Prefix `sr2lnkrtTuAsSZ`. Agent SZ1. At the concrete instance (`lab = sr2lnkiLab ..`,
`z = sr2lnkrtTuAsPSz lab cn nE nB nI nF numJ nP nPv`, `nPv = max nP PA`): with `T = nTag`, `PA`, `PV`, `SLOTS`
* `z.totW ≤ 2 T² · PA · 2 PV`, `z.totN ≤ 2 T² · PV · PA`, `z.totJ ≤ 2 T² · 2 SLOTS · 2 (PV · PA)`,
* `nI ≤ T`, `z.nInv ≤ (SLOTS + 1) · PA`, `z.nMK ≤ T`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lnkrtTuAsSZ_prod_pos {l : List ℕ} (h : ∀ x ∈ l, 0 < x) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem sr2lnkrtTuAsSZ_nFam_pos {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent}
    (Z : Sr2lnkdSplit Γ) (t : ℕ) : 1 ≤ Z.nFam t := by
  unfold Sr2lnkdSplit.nFam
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
  {cn : ℕ → ℕ} {nE nB nI nF nPv nTg : ℕ}

include hk hL om hnc hη hN hpre

/-- **The natural-number bounds** of the six counts. -/
theorem sr2lnkrtTuAsSZ_nat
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
    (hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es))
    (hnI : nI = sr2lnktNI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es))
    (hnPv : nPv = max nP ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es))) :
    let z := sr2lnkrtTuAsPSz (sr2lnkiLab hk hL nc om η N es inst π rd φ) cn nE nB nI nF numJ nP nPv nTg
    let T := (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es)
    let PA := (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es)
    let PV := (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es)
    z.totW ≤ (2 * T ^ 2) * (PA * (2 * PV)) ∧ z.totN ≤ (2 * T ^ 2) * (PV * PA) ∧
      z.totJ ≤ (2 * T ^ 2) * ((2 * SLOTS) * (2 * (PV * PA))) ∧ nI ≤ T ∧
      z.nInv ≤ (SLOTS + 1) * PA ∧ z.nMK ≤ T := by
  intro z T PA PV
  have hdom := hpre.dom
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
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
  have hnumR : numR < PV := sr2lnks_numR_lt hk hL hcap hnc hη hdom hLr om hpre.size.1
  have hnP : nP < PA := sr2lnks_nP_lt hk hL hcap hnc hη hdom hLr om hpre.pool.2.2.2.2.2.1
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
  obtain ⟨cn', hcn'⟩ : ∃ cn' : ℕ → ℕ, ∀ τ, cn' τ = 2 ^ (sr2lnktNS Γ t fp Y
      (sr2lnktTr Γ t fp Y inst π' (sr2lnkdFrame L (sr2lnkpN L nc) nc hcap om η N es (numR := numR) π φ) τ).1
      (sr2lnktTr Γ t fp Y inst π' (sr2lnkdFrame L (sr2lnkpN L nc) nc hcap om η N es (numR := numR) π φ) τ).2.1
      (sr2lnktTr Γ t fp Y inst π' (sr2lnkdFrame L (sr2lnkpN L nc) nc hcap om η N es (numR := numR) π φ) τ).2.2.1).card :=
    ⟨_, fun _ => rfl⟩
  have hNn := sr2lnkrtTuAsSZ_totN Γ t fp Y hQ hReal inst π' 0 (L.np - 1) (nP := nP) cn' hcn'
  have hJt := sr2lnkrtTuAsSZ_totJ Γ t fp Y hQ hReal inst π' 0 (L.np - 1) (nP := nP)
  have hFI := sr2lnkrpc_nF_nI_le Z (fun g => sr2lnkt_split_hZ hk hL _ _ hcap η N es om g) t
  have hF1 := sr2lnkrtTuAsSZ_nFam_pos Z t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc z.totW ≤ (sr2lnktPairs Γ t Y).length * (PA * (numR + PV)) := hW
      _ ≤ (2 * T ^ 2) * (PA * (2 * PV)) :=
        Nat.mul_le_mul hpairs (Nat.mul_le_mul_left _ (by omega))
  · have h1 : z.totN ≤ sr2lnkrtTuXpV cn' (fun _ => 1) (sr2lnkiLab hk hL nc om η N es inst π rd φ).nT := by
      show sr2lnkrtTuXpV cn (fun _ => 1) _ ≤ _
      unfold sr2lnkrtTuXpV
      exact Finset.sum_le_sum fun τ _ => Nat.mul_le_mul_right _ ((hcn τ).trans (hcn' τ).ge)
    exact h1.trans (hNn.trans (Nat.mul_le_mul_right _ hpairs))
  · calc z.totJ ≤ (sr2lnktPairs Γ t Y).length *
          (sr2lvgSL numJ nP * (sr2lnktAO Γ t (sr2lnkdNPv L (sr2lnkpN L nc) nc hcap om η N es nP) *
            (PV * PA))) := hJt
      _ ≤ (2 * T ^ 2) * ((2 * SLOTS) * (2 * (PV * PA))) := by
        refine Nat.mul_le_mul hpairs (Nat.mul_le_mul hSL (Nat.mul_le_mul ?_ le_rfl))
        exact hAO
  · -- nI ≤ T
    rw [hnI]
    exact (Nat.le_mul_of_pos_left _ hF1).trans hFI
  · -- nInv
    show (numJ / nP + 1) * nPv ≤ (SLOTS + 1) * PA
    rw [hnPv, hmax]
    refine Nat.mul_le_mul ?_ le_rfl
    have : numJ / nP ≤ SLOTS := Nat.div_le_of_le_mul hJS
    omega
  · show nF * nI ≤ T
    rw [hnF, hnI]
    exact hFI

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
# Nested kind RAM, wTups package: the tight size bounds at the instance (`ModSr2LayNestedKindRamTuAsSZ1h`)

Prefix `sr2lnkrtTuAsSZ`. Agent SZ1. `sr2lnkrtTuAsSZ_tight`: `Sr2lnkrtTuSzTight` for the counts of
`sr2lnkrtTuAsPSz (sr2lnkiLab ..) ..` with `C = 24 M^6`, `M = sr2lnkrtTuAsSZM L nc η` (depends only on `L nc η`).
-/

namespace APSPResearch.Modular.SharedRows

theorem SZB_ofle {N : ℕ} (hN : 1 ≤ N) {x C C' : ℝ} {K : ℕ} {e : ℚ} (h : x ≤ sr2lcPow C K N e)
    (hC : C ≤ C') (hC' : 0 ≤ C') : SZB N x C' K e := by
  refine ⟨hC', h.trans ?_⟩
  unfold sr2lcPow
  have := SZB_log1 hN
  have h0 : 0 ≤ (Real.log N + 1) ^ K * (N : ℝ) ^ ((e : ℚ) : ℝ) := by positivity
  nlinarith

/-- The common constant of the six bounds. -/
noncomputable def sr2lnkrtTuAsSZM (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  ⌈sr2lnkwCk L nc η⌉₊ + ⌈sr2lnkwCg (sr2lnkwPr L) nc η⌉₊ + ⌈sr2lnkwCg (sr2lnkrtTuAsSZRr L) nc η⌉₊ +
    2 * sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L)) + 1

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
  {cn : ℕ → ℕ} {nE nB nI nF nPv nTg : ℕ}

include hk hL hset om hnc hη hηm hN hpre

theorem sr2lnkrtTuAsSZ_tight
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
    let z := sr2lnkrtTuAsPSz (sr2lnkiLab hk hL nc om η N es inst π rd φ) cn nE nB nI nF numJ nP nPv nTg
    Sr2lnkrtTuSzTight N (sr2lnkraE S L η N es) (24 * (sr2lnkrtTuAsSZM L nc η : ℝ) ^ 6)
      z.totW z.totN z.totJ z.nI z.nW z.nInv z.nMK := by
  intro z
  have hdom := hpre.dom
  have hη0 : 0 ≤ η := hη.le
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have hcap := sr2lnkp_caps hk hL nc
  have hLr := sr2lnkq_Lr hk hL nc hη0 hN
  obtain ⟨_parent, tt, htt, hinv⟩ := hset _ hdom
  have hnat := sr2lnkrtTuAsSZ_nat (nE := nE) (nB := nB) (nTg := nTg) hk hL nc om hnc hη0 hN hpre rd φ hcn hnF hnI hnPv
  dsimp only at hnat
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hnat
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
  -- the block count
  have hKc := sr2lnkrpa_Kc hk hL nc om hnc hη0 hN hpre
  have hnBle := sr2lnkre_nBlk_le hk hL nc om η N es hKc
  have htl := sr2lnkrpa_t hk hL nc om hnc hη0 hN hpre
  have hnBr : (nB : ℝ) ≤ (2 * sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L)) : ℕ) *
      (Real.log N + 1) := by
    have h1 : nB ≤ (sr2lnkvKt L η * (Nat.log2 N + 1)) * (L.nb * (L.nb * sr2lnkB L)) := by
      rw [hnB]; exact hnBle.trans (Nat.mul_le_mul_right _ htl)
    have h2 : (nB : ℝ) ≤ ((sr2lnkvKt L η * (Nat.log2 N + 1)) * (L.nb * (L.nb * sr2lnkB L)) : ℕ) := by
      exact_mod_cast h1
    have h3 := sr2lcPh_log2_le hN1
    push_cast at h2 ⊢
    have hX : (0 : ℝ) ≤ (sr2lnkvKt L η : ℝ) * ((L.nb : ℝ) * ((L.nb : ℝ) * (sr2lnkB L : ℝ))) := by positivity
    nlinarith
  have anB : SZB N nB M 1 0 := by
    refine SZB_ofle hN1 (C := ((2 * sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L)) : ℕ) : ℝ)) ?_ ?_ hM0
    · unfold sr2lcPow
      simpa using hnBr
    · exact_mod_cast (by omega : 2 * sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L)) ≤ M)
  have hSLpos : 1 ≤ SLOTS := hS0
  exact sr2lnkrtTuAsSZ_tight_of_atoms hN1 hM aT aPA aPV aSL anB hSLpos n1 n2 n3 n4 n5 n6 f1 f2 f4 f5 f6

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
# Nested kind RAM, wTups package: front/B-chain instances at the lab (`ModSr2LayNestedKindRamTuAsTL5a`)

Prefix `sr2lnkrtTuAsTLF`. Agent TL5.
-/

namespace APSPResearch.Modular.SharedRows

section Wv

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numJ nPv : ℕ} (π : Fin numJ → Fin nPv)

/-- **WB stage value = `wr`**: with the tuple of the representative edge `x` (`Tr τ = EdgeT x`, `bb τ = (EdgeT x).1`) and the donor words
of `x`, the stage value `WbVf` at block word `3 bIx s g c + k` equals the guarded lab table `wr`. -/
theorem sr2lnkrtTuAsTLF_wbVf_wr (x : Sr2lcEdge numR numJ nPv) {tr : ℕ → Bool × ℕ × ℕ × ℕ} {bb : ℕ → Bool}
    {T E Pm : ℕ → ℕ → Bool} {wd : ℕ → ℕ → ℕ} {Wn τ ρ s g c k : ℕ} (hWn : Wn = Γ.nktW)
    (hTr : tr τ = sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x)
    (hb : bb τ = (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).1)
    (hwd : ∀ s < t, ∀ g < sr2lnklG ent, ∀ c < Γ.Kc, ∀ k < 3,
      wd τ (3 * Z.bIx s g c + k) = Γ.nktRd (Γ.nktBit fp t x.1.val (π x.2.1).val) s g c k)
    (hQ : ∀ p, (if bb τ then E τ p else T τ p) = true ↔
      p ∈ sr2lnktQ Γ t fp (sr2lnktYOf Z t fp) (bb τ) (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).2.2.1)
    (hP : ∀ p, Pm τ p = true ↔ p ∈ Γ.nktTgt fp t (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).2.1)
    (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.Kc) (hk : k < 3) :
    sr2lnkrtTuWbVf Wn bb T E Pm wd τ ρ (3 * Z.bIx s g c + k) =
      sr2lnkrtTuAsTLDwr Z t fp (Z.nBlk t) tr τ ρ (3 * Z.bIx s g c + k) := by
  rw [sr2lnkrtTuAsTLD_wr_blk hs hg hc hk, hTr,
    sr2lnkrtTuAsTLD_wbVf (Z := Z) (v := x.1.val) (a := (π x.2.1).val) (bb := bb) (T := T) (E := E) (Pm := Pm) (wd := wd) hWn hwd hQ hP hs hg hc hk]
  rw [hb]
  rfl

/-- **NB stage value = `nr`**. -/
theorem sr2lnkrtTuAsTLF_nbVf_nr (x : Sr2lcEdge numR numJ nPv) {tr : ℕ → Bool × ℕ × ℕ × ℕ} {bb : ℕ → Bool}
    {T E Pm Rm : ℕ → ℕ → Bool} {wd : ℕ → ℕ → ℕ} {Wn τ nm s g c k : ℕ} (hWn : Wn = Γ.nktW)
    (hTr : tr τ = sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x)
    (hb : bb τ = (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).1)
    (hwd : ∀ s < t, ∀ g < sr2lnklG ent, ∀ c < Γ.Kc, ∀ k < 3,
      wd τ (3 * Z.bIx s g c + k) = Γ.nktRd (Γ.nktBit fp t x.1.val (π x.2.1).val) s g c k)
    (hQ : ∀ p, (if bb τ then E τ p else T τ p) = true ↔
      p ∈ sr2lnktQ Γ t fp (sr2lnktYOf Z t fp) (bb τ) (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).2.2.1)
    (hP : ∀ p, Pm τ p = true ↔ p ∈ Γ.nktTgt fp t (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).2.1)
    (hR : ∀ p, Rm τ p = true ↔ p ∈ Γ.nktReal t)
    (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.Kc) (hk : k < 3) :
    sr2lnkrtTuNbVf Wn bb T E Pm Rm wd τ nm (3 * Z.bIx s g c + k) =
      sr2lnkrtTuAsTLDnr Z t fp (Z.nBlk t) tr τ nm (3 * Z.bIx s g c + k) := by
  rw [sr2lnkrtTuAsTLD_nr_blk hs hg hc hk, hTr,
    sr2lnkrtTuAsTLD_nbVf (Z := Z) (v := x.1.val) (a := (π x.2.1).val) (bb := bb) (T := T) (E := E) (Pm := Pm) (Rm := Rm) (wd := wd) hWn hwd hQ hP hR hs hg hc hk]
  rw [hb]
  rfl

/-- Block decoding: every `β < t * G * Kc` is `bIx s g c` form `(s * G + g) * Kc + c`. -/
theorem sr2lnkrtTuAsTLF_blk_dec {t G Kc β : ℕ} (hG : 0 < G) (hK : 0 < Kc) (hβ : β < t * G * Kc) :
    ∃ s < t, ∃ g < G, ∃ c < Kc, β = (s * G + g) * Kc + c := by
  refine ⟨β / Kc / G, ?_, β / Kc % G, Nat.mod_lt _ hG, β % Kc, Nat.mod_lt _ hK, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hG, Nat.div_lt_iff_lt_mul hK]; exact hβ
  · have h1 := Nat.div_add_mod (β / Kc) G
    have h2 := Nat.div_add_mod β Kc
    rw [show β / Kc / G * G + β / Kc % G = β / Kc by rw [Nat.mul_comm]; exact h1, Nat.mul_comm (β / Kc) Kc]
    omega

/-- Cell equality on the staged blocks from equality at `3 * bIx s g c + k`. -/
theorem sr2lnkrtTuAsTLF_cells {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
    (hG : 0 < sr2lnklG ent) (hK : 0 < Γ.Kc) {X Y : ℕ → ℕ}
    (hXY : ∀ s < t, ∀ g < sr2lnklG ent, ∀ c < Γ.Kc, ∀ k < 3, X (3 * Z.bIx s g c + k) = Y (3 * Z.bIx s g c + k))
    {β k : ℕ} (hβ : β < Z.nBlk t) (hk : k < 3) : X (3 * β + k) = Y (3 * β + k) := by
  unfold Sr2lnkdSplit.nBlk at hβ
  obtain ⟨s, hs, g, hg, c, hc, rfl⟩ := sr2lnkrtTuAsTLF_blk_dec hG hK hβ
  exact hXY s hs g hg c hc k hk

/-- **Post congruence in the staged donor tables.** -/
theorem sr2lnkrtTuAsTLF_post_congr {PB D B0 E : ℕ} {μ0 μ : ℕ → ℤ} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz}
    {off noff pj : ℕ → ℕ} {qf xv κv bv lv dw k1 : ℕ → ℕ} {mkT mkX : ℕ → ℕ → ℕ}
    {wd nd wd' nd' : ℕ → ℕ → ℕ → ℕ → ℕ} {cr cn cj : ℕ → ℕ}
    (Po : Sr2lnkrtTuChAPost PB D B0 E μ0 μ h z off noff pj qf xv κv bv lv dw k1 mkT mkX wd nd cr cn cj)
    (hw : ∀ τ < h.nT, ∀ ρ < off (τ + 1) - off τ, ∀ β < h.nB, ∀ k < 3, wd τ ρ β k = wd' τ ρ β k)
    (hn : ∀ τ < h.nT, ∀ ρ < noff (τ + 1) - noff τ, ∀ β < h.nB, ∀ k < 3, nd τ ρ β k = nd' τ ρ β k) :
    Sr2lnkrtTuChAPost PB D B0 E μ0 μ h z off noff pj qf xv κv bv lv dw k1 mkT mkX wd' nd' cr cn cj :=
  { Po with
    hWB := fun τ hτ ρ hρ β hβ k hk => by rw [Po.hWB τ hτ ρ hρ β hβ k hk, hw τ hτ ρ hρ β hβ k hk]
    hNB := fun τ hτ ρ hρ β hβ k hk => by rw [Po.hNB τ hτ ρ hρ β hβ k hk, hn τ hτ ρ hρ β hβ k hk] }

end Wv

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
# Nested kind RAM, wTups package: word bounds of the RCL / row values (`ModSr2LayNestedKindRamTuAsTLD1`)

Prefix `sr2lnkrtTuAsTLD`. Agent TL3.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkrtTuAsTLD_rvC_le {M : ℕ} {Λ : Sr2lnkrexrL} {FV FT FA : Sr2lnkrexrF} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ}
    {Dm Wm wm wmV wf : ℕ} {FTl OTl : List ℕ} {totW totN totJ numJ nPJ nPv : ℕ}
    (A : Sr2lnkrtTuAsB4At M Λ FV FT FA h ks Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv)
    {Tab Meta : List ℕ} {mkx xv κv bv : ℕ → ℕ} {wd : ℕ → ℕ → ℕ → ℕ → ℕ} {c2 off : ℕ → ℕ}
    (hPV1 : 1 ≤ h.PV)
    (hc2 : ∀ τ < h.nT, 1 ≤ c2 τ ∧ off (τ + 1) = off τ + c2 τ * (h.nR / h.PV + 1)) (τ ρ f : ℕ) :
    sr2lnkrtTuChB7RvC Λ FV FT Tab Meta h ks dg mkx xv κv bv wd c2 off h.nT h.nI τ ρ f ≤ 2 * M := by
  unfold sr2lnkrtTuChB7RvC
  split_ifs with hc
  · obtain ⟨hτ, hρ, -⟩ := hc
    obtain ⟨hc1, hoff⟩ := hc2 τ hτ
    unfold sr2lnkrtTuChB7Rv
    have h1 : sr2itEncS (FV.bs Λ h.t h.Kc ks) (fun i => sr2lnkrtEdXRV Tab Meta (FT.bs Λ h.t h.Kc ks) Λ.G h.Kc h.nTg h.nF
        h.nB (bv τ * mkx (κv τ * h.nI + f) + (1 - bv τ) * xv τ) (κv τ) (wd τ ρ) dg i %
          (FV.bs Λ h.t h.Kc ks).getD i 1) < (FV.bs Λ h.t h.Kc ks).prod := by
      refine sr2itEncS_lt _ _ (fun j hj => ?_)
      have hpos : 1 ≤ (FV.bs Λ h.t h.Kc ks).getD j 1 := by
        rw [List.getD_eq_getElem _ _ hj]
        exact sr2lnkrexe_bs_one _ _ _ _ (List.getElem_mem hj)
      exact Nat.mod_lt _ hpos
    have h2 : h.PV * (ρ / c2 τ) ≤ h.nR := by
      have : ρ < c2 τ * (h.nR / h.PV + 1) := by omega
      have h3 : ρ / c2 τ < h.nR / h.PV + 1 := (Nat.div_lt_iff_lt_mul hc1).2 (by rw [Nat.mul_comm]; exact this)
      have h4 : ρ / c2 τ ≤ h.nR / h.PV := by omega
      calc h.PV * (ρ / c2 τ) ≤ h.PV * (h.nR / h.PV) := Nat.mul_le_mul_left _ h4
        _ ≤ h.nR := Nat.mul_div_le _ _
    have := A.zpV; have := A.znR
    omega
  · omega



/-- **`hRv1` of `sr2lnkrtTuAsTLC_bchain`**: `row + 1 ≤ word`. -/
theorem sr2lnkrtTuAsTLD_hRv1 {M S : ℕ} {W : ℤ} {Λ : Sr2lnkrexrL} {FV FT FA : Sr2lnkrexrF} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ}
    {Dm Wm wm wmV wf : ℕ} {FTl OTl : List ℕ} {totW totN totJ numJ nPJ nPv : ℕ}
    (A : Sr2lnkrtTuAsB4At M Λ FV FT FA h ks Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv)
    (hW : ((S + 4000 * (4 * M ^ 3) : ℕ) : ℤ) ≤ W)
    {Tab Meta : List ℕ} {mkx xv κv bv : ℕ → ℕ} {wd : ℕ → ℕ → ℕ → ℕ → ℕ} {c2 off : ℕ → ℕ}
    (hPV1 : 1 ≤ h.PV)
    (hc2 : ∀ τ < h.nT, 1 ≤ c2 τ ∧ off (τ + 1) = off τ + c2 τ * (h.nR / h.PV + 1)) (τ ρ f : ℕ) :
    ((sr2lnkrtTuChB7RvC Λ FV FT Tab Meta h ks dg mkx xv κv bv wd c2 off h.nT h.nI τ ρ f + 1 : ℕ) : ℤ) ≤ W := by
  refine sr2lnkrtTuAsB_cast hW ?_
  have h1 := sr2lnkrtTuAsTLD_rvC_le A (Tab := Tab) (Meta := Meta) (dg := dg) (mkx := mkx) (xv := xv) (κv := κv) (bv := bv)
    (wd := wd) hPV1 hc2 τ ρ f
  have hM := A.one
  have : M ≤ M ^ 3 := by
    calc M = M * 1 * 1 := by ring
      _ ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hM) hM
      _ = M ^ 3 := by ring
  omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: intended inner bodies and tail stage constructors (`ModSr2LayNestedKindRamTuAsH4`)

Prefix `sr2lnkrtTuAsH`. Agent HB. Fills `Sr2lnkrtTuAsHFx`, `Sr2lnkrtTuAsHBx` and the tail-stage list with the expressions that the Stuff lemmas
(`ChAS1..ChAS7`, `ChBFront`, `AsG1..AsG4`) expect, so `hq : P[q] = some (Body 3 1 iDiv iPow iLog e)` is `rfl`-checkable against the layout.

* `sr2lnkrtTuAsHFxOf` / `sr2lnkrtTuAsHBxOf`: the inner bodies, from the stage parameters named as in the Stuff lemmas.
* Tail stage constructors (each gives a `Sr2lnkrtTuAsHTS` with the block shape of the stage; the args are `sr2lake3sStArgs A n H PB hv`):
  `TS.ps` (PS, KPm `i * c`, `hl` = header length), `TS.nl`, `TS.pk` (IB, SB; `s3 3 XpE`), `TS.cp` (EI, ED), `TS.st` (sT, EOX), `TS.cz` (PH', LOFF, LVAL), `TS.sig`, `TS.tt`,
  `TS.itm` (generic `IpE`), `TS.ed` (EGL ERW ENM ECL: `BqE K e`), `TS.hd`, `TS.rz`, `TS.sr`, `TS.et`, `TS.gsSt` (header-less `f2`), `TS.gsSc` (`sv3`), `TS.sort` (AsH1).
* `sr2lnkrtTuAsHTailOrder`: the intended tail order (names), documentation only.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The intended inner bodies of the front stages. -/
def sr2lnkrtTuAsHFxOf (Tab Meta WF WO HY : List ℕ) (FV FA FT FF FI : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (mo sW sE sPl sFR Wn N : ℕ) (eT eE eP eR : ℕ → ℕ → Sr2lnkrexE) (eT' eE' eP' : ℕ → ℕ → Sr2lnkrexE) :
    Sr2lnkrtTuAsHFx where
  bx := sr2lnkrtEdStTxE FT FA Λ (3 + sr2lnkrtTuLayK + 4) (3 + sr2lnkrtTuLayK + 2)
  bl := sr2lnkrtEdStTxE FT FA Λ (3 + sr2lnkrtTuLayK + 4) (3 + sr2lnkrtTuLayK + 3)
  bk := sr2lnkrtEdStFxE FT FA HY Λ (3 + sr2lnkrtTuLayK + 4) (3 + sr2lnkrtTuLayK + 2)
  bb := .eq (sr2lnkrtEdStFxE FT FA HY Λ (3 + sr2lnkrtTuLayK + 4) (3 + sr2lnkrtTuLayK + 2))
    (sr2lnkrtEdStFxE FT FA HY Λ (3 + sr2lnkrtTuLayK + 4) (3 + sr2lnkrtTuLayK + 3)) (.c 0) (.c 1)
  bk1 := sr2lnkrtEdStFxE FT FA HY Λ (3 + sr2lnkrtTuLayK + 4) (3 + sr2lnkrtTuLayK + 3)
  bd := sr2lnkrtTuPtDE sr2lnkrtTuSlDWE sr2lnkrtTuSlnW (3 + sr2lnkrtTuLayK)
  cr := sr2lnkrtTuChACrB sr2lnkrtTuLayK Wn (sr2lnkrtTuNxAnd (sr2lnkrtTuNxQB (9 + sr2lnkrtTuLayK) eT eE) eP)
  cn := sr2lnkrtTuChACnB sr2lnkrtTuLayK Wn (sr2lnkrtTuNxNs eR eP (sr2lnkrtTuNxQB (9 + sr2lnkrtTuLayK) eT eE))
  cj := sr2lnkrtTuChACjB sr2lnkrtTuLayK Wn (sr2lnkrtTuNxNs eR eP (sr2lnkrtTuNxQB (9 + sr2lnkrtTuLayK) eT eE))
  dwe := sr2lnkrtTuAsQFB Tab Meta WF WO HY FV FA FT FF Λ mo (3 + sr2lnkrtTuLayK) (3 + sW) (3 + sE) (3 + sPl) (3 + sFR)
  wb := sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn eT' eE' eP'
  nb := sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn eT' eE' eP' eR
  mkx := sr2lnkrtTuChAMkxB FT FF FI Λ sr2lnkrtTuLayK
  mkt := sr2lnkrtTuChAMktB FT FA Λ sr2lnkrtTuLayK


namespace sr2lnkrtTuAsHTS

/-- `s3 K (BqE K e)`. -/
def bq (e : Sr2lnkrexE) (PB A n H : ℕ) (hv : List ℕ) (T : ℕ) : Sr2lnkrtTuAsHTS :=
  Sr2lnkrtTuAsHTS.mk (.s3 sr2lnkrtTuLayK (sr2lnkrtTuBqE sr2lnkrtTuLayK e)) (sr2lake3sStArgs A n H PB hv) T

/- **Runtime-constants refactor (GA).** Constants of the tail stage bodies are header slots (`sr2lnkrtTuSlEx i = 35 + i`; table `AsTD4`/`AsTD4b`); the arguments below are SLOT
INDICES (header word indices), not values. -/
/-- PS `i * c` with `c` = header word `sc` of the full header copy (`hl = LayK`; `SlEx 25` for `psST`, `SlEx 43..46` for `psEI psPH psLO psLV`). -/
def ps (hl sc : ℕ) (PB A n H : ℕ) (hv : List ℕ) (T : ℕ) : Sr2lnkrtTuAsHTS :=
  Sr2lnkrtTuAsHTS.mk (.s3 hl (sr2lnkrtTuKPhE 0 hl (.mul (.v 2) (.v (3 + sc))))) (sr2lake3sStArgs A n H PB hv) T
def nl (sCb snI : ℕ) := bq (sr2lnkrtTuTlNlE sr2lnkrtTuLayK sCb snI)
def cz (sSrc sNC : ℕ) := bq (sr2lnkrtTuTlCzE sr2lnkrtTuLayK sSrc sNC)
def tt (pIn pOut nG sCb sCr sCj sJB sOj sSG sOw sSb : ℕ) :=
  bq (sr2lnkrtTuTlTTE sr2lnkrtTuLayK pIn pOut nG sCb sCr sCj sJB sOj sSG sOw sSb)
/-- Header store from the memory header: `ws` = header word indices (`AsTD4bHdSrW/EtW/GsW`), `H` = the header base `B0`. -/
def hd (ws : List ℕ) (PB A H T : ℕ) : Sr2lnkrtTuAsHTS :=
  Sr2lnkrtTuAsHTS.mk (.f2 (sr2lnkrtTuAsTD4bHdE 0 ws)) (sr2lake3sStArgs A ws.length H PB []) T

end sr2lnkrtTuAsHTS


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: the literal front stage records (`ModSr2LayNestedKindRamTuAsTF2`)

Prefix `sr2lnkrtTuAsTLF`. Agent TF. The 19 stage records `sId .. sMkt` of the front chain as literal `⟨p, A, n, B0, hv, val, T⟩`
(`sr2lnkrtTuAsTLFs*`), the list `sr2lnkrtTuAsTLFL`, and `hL` (the tables of the list are the tail of `sr2lnkrtTuChAFinTabs`) by `rfl`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Rec

variable (B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv)

def sr2lnkrtTuAsTLFsId (p : ℕ) : Sr2lnkrtTuChAStg :=
  ⟨p, sr2lnkrtTuChAID B0 z, z.nT + 1, B0, sr2lnkrtTuHvL h 0 0 0, fun i => i,
    sr2lnkrtTuKT (sr2lnkrtTuHvL h 0 0 0).length (z.nT + 1) (15 + 80 * (sr2lnkrtTuHvL h 0 0 0).length)⟩

def sr2lnkrtTuAsTLFsOnes (p : ℕ) : Sr2lnkrtTuChAStg :=
  ⟨p, sr2lnkrtTuChAONES B0 z, z.nT + 1, B0, sr2lnkrtTuHvL h 0 0 0, fun _ => 1,
    sr2lnkrtTuKT (sr2lnkrtTuHvL h 0 0 0).length (z.nT + 1) (10 + 80 * (sr2lnkrtTuHvL h 0 0 0).length)⟩

/-- A column stage (`Cx Ck Cb Cl Ck1`). -/
def sr2lnkrtTuAsTLFsCol (p A : ℕ) (val : ℕ → ℕ) (tq : ℕ) : Sr2lnkrtTuChAStg :=
  ⟨p, A, z.nT, B0, sr2lnkrtTuHvL h 0 0 0, val, sr2lnkrtTuKT sr2lnkrtTuLayK z.nT (tq + 80 * sr2lnkrtTuLayK)⟩

def sr2lnkrtTuAsTLFsCd (p : ℕ) (qf : ℕ → ℕ) : Sr2lnkrtTuChAStg :=
  ⟨p, sr2lnkrtTuLayCd B0 z, z.nT, B0, sr2lnkrtTuHvL h 0 0 0, fun i => sr2lnkrtTuLayDWE B0 z + qf i * z.nW,
    sr2lnkrtTuKT sr2lnkrtTuLayK z.nT ((20 + 15 + 15 + 20 + 15 + 600) + 80 * sr2lnkrtTuLayK)⟩

/-- A six-column stage (`CR CN CJ`). -/
def sr2lnkrtTuAsTLFsSix (p A : ℕ) (val : ℕ → ℕ) (tb : ℕ) : Sr2lnkrtTuChAStg :=
  ⟨p, A, z.nT, B0, sr2lnkrtTuHvL h (sr2lnkrtTuChAID B0 z) z.nT 1, val,
    sr2lnkrtTuKT sr2lnkrtTuLayK z.nT (sr2lnkrtTuBqT sr2lnkrtTuLayK z.nT z.nT
      (130 + (130 + (130 + (130 + (130 + (130 + tb + 15) + 15) + 15) + 15) + 15) + 15))⟩

/-- A prefix-sum stage (`OW ON OJ`). -/
def sr2lnkrtTuAsTLFsPk (p A X Y : ℕ) (xs ys : ℕ → ℕ) : Sr2lnkrtTuChAStg :=
  ⟨p, A, z.nT + 1, B0, [A, X, Y], sr2lnkrtTuXpV xs ys, sr2lnkrtTuXfT (z.nT + 1) 500 + 10 * 3 + 20⟩

def sr2lnkrtTuAsTLFsDwe (p : ℕ) (val : ℕ → ℕ) (tDw : ℕ) : Sr2lnkrtTuChAStg :=
  ⟨p, sr2lnkrtTuLayDWE B0 z, z.nE * z.nW, B0, sr2lnkrtTuHvL h 0 0 0, val,
    sr2lnkrtTuKT (sr2lnkrtTuHvL h 0 0 0).length (z.nE * z.nW) (tDw + 80 * (sr2lnkrtTuHvL h 0 0 0).length)⟩

def sr2lnkrtTuAsTLFsWb (p : ℕ) (cr : ℕ → ℕ) (wV : ℕ → ℕ → ℕ → ℕ) (nb tWb : ℕ) : Sr2lnkrtTuChAStg :=
  ⟨p, h.WB, z.nW * z.totW, B0, sr2lnkrtTuHvL h h.O h.nT h.nW,
    sr2lnkrtTuBqSVal (sr2lnkrtTuXpV cr fun _ => 1) h.nT h.nW wV,
    sr2lnkrtTuKT sr2lnkrtTuLayK (z.nW * z.totW) (sr2lnkrtTuBqT sr2lnkrtTuLayK nb h.nT
      (130 + (130 + (130 + (130 + (130 + (130 + tWb + 15) + 15) + 15) + 15) + 15) + 15))⟩

def sr2lnkrtTuAsTLFsNb (p : ℕ) (cn : ℕ → ℕ) (nV : ℕ → ℕ → ℕ → ℕ) (nb tNb : ℕ) : Sr2lnkrtTuChAStg :=
  ⟨p, h.NB, z.nW * z.totN, B0, sr2lnkrtTuHvL h h.NO h.nT h.nW,
    sr2lnkrtTuBqSVal (sr2lnkrtTuXpV cn fun _ => 1) h.nT h.nW nV,
    sr2lnkrtTuKT sr2lnkrtTuLayK (z.nW * z.totN) (sr2lnkrtTuBqT sr2lnkrtTuLayK nb h.nT
      (130 + (130 + (130 + (130 + (130 + (130 + tNb + 15) + 15) + 15) + 15) + 15) + 15))⟩

def sr2lnkrtTuAsTLFsMkx (p : ℕ) (mkX : ℕ → ℕ → ℕ) (tMkx : ℕ) : Sr2lnkrtTuChAStg :=
  ⟨p, sr2lnkrtTuLayMKX B0 z, z.nMK, B0, sr2lnkrtTuHvL h 0 0 0, fun i => mkX (i / h.nI) (i % h.nI),
    sr2lnkrtTuKT (sr2lnkrtTuHvL h 0 0 0).length z.nMK (tMkx + 80 * (sr2lnkrtTuHvL h 0 0 0).length)⟩

def sr2lnkrtTuAsTLFsMkt (p : ℕ) (mkT : ℕ → ℕ → ℕ) (tMkt : ℕ) : Sr2lnkrtTuChAStg :=
  ⟨p, sr2lnkrtTuLayMKT B0 z, z.nMK, B0, sr2lnkrtTuHvL h 0 0 0, fun i => mkT (i / h.nI) (i % h.nI),
    sr2lnkrtTuKT (sr2lnkrtTuHvL h 0 0 0).length z.nMK (tMkt + 80 * (sr2lnkrtTuHvL h 0 0 0).length)⟩

end Rec

/-- Value and time data of the front stages. Everything the record list depends on; values are functions of the
representative-edge choice `qf`, the columns `cr cn cj` and the times are not. -/
structure Sr2lnkrtTuAsTLFDat where
  xv : (ℕ → ℕ) → ℕ → ℕ
  κv : (ℕ → ℕ) → ℕ → ℕ
  bv : (ℕ → ℕ) → ℕ → ℕ
  lv : (ℕ → ℕ) → ℕ → ℕ
  k1 : (ℕ → ℕ) → ℕ → ℕ
  cr : ℕ → ℕ
  cn : ℕ → ℕ
  cj : ℕ → ℕ
  dweV : (ℕ → ℕ) → ℕ → ℕ
  wV : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ
  nV : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ
  mkT : (ℕ → ℕ) → ℕ → ℕ → ℕ
  mkX : (ℕ → ℕ) → ℕ → ℕ → ℕ
  /-- times of the `Cx Ck Cb Cl Ck1` bodies -/
  tX : ℕ
  tK : ℕ
  tB : ℕ
  tL : ℕ
  tK1 : ℕ
  /-- times of the `CR CN CJ` bodies -/
  tR : ℕ
  tN : ℕ
  tJ : ℕ
  tDw : ℕ
  tWb : ℕ
  tNb : ℕ
  tMkx : ℕ
  tMkt : ℕ
  nbW : ℕ
  nbN : ℕ

/-- **The 19 front stage records** at the base program index `hb` (stage `i` at `hb + 4 + 3 i`), as a function of `qf`. -/
def sr2lnkrtTuAsTLFL (B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat)
    (qf : ℕ → ℕ) : List Sr2lnkrtTuChAStg :=
  [sr2lnkrtTuAsTLFsId B0 z h (hb + 4 + 3 * 0), sr2lnkrtTuAsTLFsOnes B0 z h (hb + 4 + 3 * 1),
   sr2lnkrtTuAsTLFsCol B0 z h (hb + 4 + 3 * 2) (sr2lnkrtTuLayCx B0 z) (Q.xv qf) Q.tX,
   sr2lnkrtTuAsTLFsCol B0 z h (hb + 4 + 3 * 3) (sr2lnkrtTuLayCk B0 z) (Q.κv qf) Q.tK,
   sr2lnkrtTuAsTLFsCol B0 z h (hb + 4 + 3 * 4) (sr2lnkrtTuLayCb B0 z) (Q.bv qf) Q.tB,
   sr2lnkrtTuAsTLFsCol B0 z h (hb + 4 + 3 * 5) (sr2lnkrtTuLayCl B0 z) (Q.lv qf) Q.tL,
   sr2lnkrtTuAsTLFsCd B0 z h (hb + 4 + 3 * 6) qf,
   sr2lnkrtTuAsTLFsCol B0 z h (hb + 4 + 3 * 7) (sr2lnkrtTuLayCk1 B0 z) (Q.k1 qf) Q.tK1,
   sr2lnkrtTuAsTLFsSix B0 z h (hb + 4 + 3 * 8) (sr2lnkrtTuChACR B0 z) Q.cr Q.tR,
   sr2lnkrtTuAsTLFsSix B0 z h (hb + 4 + 3 * 9) (sr2lnkrtTuChACN B0 z) Q.cn Q.tN,
   sr2lnkrtTuAsTLFsSix B0 z h (hb + 4 + 3 * 10) (sr2lnkrtTuChACJ B0 z) Q.cj Q.tJ,
   sr2lnkrtTuAsTLFsPk B0 z (hb + 4 + 3 * 11) (sr2lnkrtTuLayOW B0) (sr2lnkrtTuChACR B0 z) (sr2lnkrtTuChAONES B0 z) Q.cr (fun _ => 1),
   sr2lnkrtTuAsTLFsPk B0 z (hb + 4 + 3 * 12) (sr2lnkrtTuLayON B0 z) (sr2lnkrtTuChACN B0 z) (sr2lnkrtTuChAONES B0 z) Q.cn (fun _ => 1),
   sr2lnkrtTuAsTLFsPk B0 z (hb + 4 + 3 * 13) (sr2lnkrtTuLayOJ B0 z) (sr2lnkrtTuChACJ B0 z) (sr2lnkrtTuChAONES B0 z) Q.cj (fun _ => 1),
   sr2lnkrtTuAsTLFsDwe B0 z h (hb + 4 + 3 * 14) (Q.dweV qf) Q.tDw,
   sr2lnkrtTuAsTLFsWb B0 z h (hb + 4 + 3 * 15) Q.cr (Q.wV qf) Q.nbW Q.tWb,
   sr2lnkrtTuAsTLFsNb B0 z h (hb + 4 + 3 * 16) Q.cn (Q.nV qf) Q.nbN Q.tNb,
   sr2lnkrtTuAsTLFsMkx B0 z h (hb + 4 + 3 * 17) (Q.mkX qf) Q.tMkx,
   sr2lnkrtTuAsTLFsMkt B0 z h (hb + 4 + 3 * 18) (Q.mkT qf) Q.tMkt]

section hL

variable {B0 : ℕ} {z : Sr2lnkrtTuSz} {P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ}


end hL



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: front stage lemmas on the literal records, part 1 (`ModSr2LayNestedKindRamTuAsTF3`)

Prefix `sr2lnkrtTuAsTLF`. Agent TF. ID / ONES / columns / CD / six-column / prefix-sum stages, on the records of `AsTF2`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Column data of the representative edge `qf τ`: `jf` (donor index), `af` (receiving point), `a1f` (donor point). -/
structure Sr2lnkrtTuAsTLFColD (PB B0 E : ℕ) (μ0 : ℕ → ℤ) (h : Sr2lnkrtTuHv) (Zb nT nE : ℕ) (qf : ℕ → ℕ) where
  jf : ℕ → ℕ
  af : ℕ → ℕ
  a1f : ℕ → ℕ
  hjf : ∀ i < nT, jf i ≤ Zb
  haf : ∀ i < nT, af i ≤ Zb
  ha1 : ∀ i < nT, a1f i ≤ Zb
  src : Sr2lnkrtTuColSrc PB B0 E μ0 h qf jf af a1f

/-- The `hcol` argument of a column stage (the column body is evaluated on the reads of the representative edge). -/
def Sr2lnkrtTuAsTLFHcol (lim : Limits) (PB D B0 S Zb : ℕ) (h : Sr2lnkrtTuHv) (nT : ℕ) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ)
    (body : Sr2lnkrexE) (val : ℕ → ℕ) (tq : ℕ) (af a1f : ℕ → ℕ) : Prop :=
  ∀ i < nT, ∀ ν : ℕ → ℤ, ∀ {q j a a1 : ℕ},
    Sr2lnkrtTuPtRdW lim.word lim.space PB D ν ([B0, PB, i] ++ sr2lnkrtTuHvL h 0 0 0)
      (3 + sr2lnkrtTuSlREP) (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL) h.REP h.EDGE h.POOL
      i q j a a1 (S + 4000 * Zb) → a = af i → a1 = a1f i →
    Sr2lnkrexrH Λ lim.word lim.space PB D ν ([B0, PB, i] ++ sr2lnkrtTuHvL h 0 0 0) h.P h.t h.Kc ks →
    Sr2lnkrexG lim.word lim.space PB D ν
      (sr2lnkrtTuPtE (3 + sr2lnkrtTuSlREP) (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL)
        (3 + sr2lnkrtTuLayK) body) ([B0, PB, i] ++ sr2lnkrtTuHvL h 0 0 0)
      (val i) tq

section Stage

variable {W : ℤ} {S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz}
  {Ds : List Sr2lnkrexE}






end Stage

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: the front stage hypotheses at one `qf` (`ModSr2LayNestedKindRamTuAsTF8`)

Prefix `sr2lnkrtTuAsTLF`. Agent TF. `sr2lnkrtTuAsTLF_okAt`: `Sr2lnkrtTuChAC_ok` of the record list at a fixed valid clamped `qf` (the `hok` of `sr2lnkrtTuAsTLF_front`),
from the stage wrappers: stages ID ONES Cx Ck Cb Cl Cd Ck1 CR CN CJ OW ON OJ are derived (program records from the helper spec `sp`, layout, memberships);
stages DWE WB NB MKX MKT are taken in the form `h15..h19` (the conclusions of `sr2lnkrtTuAsTLF_dwe/_wbS/_nbS/_mkx/_mkt`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The tables written before the `m`-th stage of the record list. -/
abbrev sr2lnkrtTuAsTLFIPre (B0 : ℕ) (z : Sr2lnkrtTuSz) (Q : Sr2lnkrtTuAsTLFDat) (qf : ℕ → ℕ) (m : ℕ) :
    List Sr2lnkrtTuChATab :=
  sr2lnkrtTuChAIPre B0 z (Q.dweV qf) (Q.wV qf) (Q.nV qf) qf (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf)
    (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (Q.k1 qf) Q.cr Q.cn Q.cj (Q.mkT qf) (Q.mkX qf) m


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
# Nested kind RAM, wTups package: the front glue and the lab B chain (`ModSr2LayNestedKindRamTuAsTF9a`)

Prefix `sr2lnkrtTuAsTFB` (lemmas) / `sr2lnkrtTuAsTLF_bchain'`. Agent TF2.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option linter.unusedVariables false

/-- Validity of a clamped representative choice `qf`. -/
def sr2lnkrtTuAsTFBV (z : Sr2lnkrtTuSz) (tau : ℕ → ℕ) (qf : ℕ → ℕ) : Prop :=
  (∀ τ < z.nT, qf τ < z.nE ∧ tau (qf τ) = τ) ∧ (∀ τ, z.nT ≤ τ → qf τ = 0)


section LabB

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

theorem sr2lnkrtTuAsTFB_hFl {FTl : List ℕ} (hn : FTl.length = L.nb)
    (hg : ∀ g < L.nb, FTl.getD g 0 = (sr2lnkreΓ hk hL nc om η N es).fT g) : ∀ y ∈ FTl, y ≤ sr2lnkreWm L nc := by
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
  have h1 := hg i (hn ▸ hi)
  rw [List.getD_eq_getElem _ _ hi] at h1
  rw [h1]
  exact sr2lnkre_w_le L nc (hn ▸ hi) (Or.inl rfl)

theorem sr2lnkrtTuAsTFB_hOl {OTl : List ℕ} (hn : OTl.length = L.nb)
    (hg : ∀ g < L.nb, OTl.getD g 0 = (sr2lnkreΓ hk hL nc om η N es).oT g) : ∀ y ∈ OTl, y ≤ sr2lnkreWm L nc := by
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
  have h1 := hg i (hn ▸ hi)
  rw [List.getD_eq_getElem _ _ hi] at h1
  rw [h1]
  exact sr2lnkre_w_le L nc (hn ▸ hi) (Or.inr (Or.inr (Or.inl rfl)))

include hL in
theorem sr2lnkrtTuAsTFB_c2Z (hnc : 0 < nc) (hη : 0 ≤ η) (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N)
    (hdom : S0.dom (es.map (srExchRate N))) {Zb : ℕ} (hZb : Zb = 4 * (N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3) {c : ℕ}
    (hc : 2 ^ c ≤ 2 ^ (sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es)) : 2 ^ c ≤ Zb := by
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have h1 := sr2lnkrtTuAsB4_pow_npos hk hL nc om hnc hη hN hdom
  have h2 : N ^ (2 * sr2lnkvKt L η * sr2lnkrtTuAsB4C1 L nc) ≤ N ^ sr2lnkrtTuAsTSK L nc om η :=
    Nat.pow_le_pow_right hN1 (by unfold sr2lnkrtTuAsTSK sr2lnkrtTuAsB4K; omega)
  have hM : 1 ≤ N ^ sr2lnkrtTuAsTSK L nc om η := Nat.one_le_pow _ _ hN1
  generalize N ^ sr2lnkrtTuAsTSK L nc om η = M at *
  have : M ≤ M ^ 3 := Nat.le_self_pow (by norm_num) M
  omega

end LabB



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
# Nested kind RAM, wTups package: the lab `Q` (`ModSr2LayNestedKindRamTuAsTQ1`)

Prefix `sr2lnkrtTuAsTQ`. Agent TQ1 (continues TF3).

`sr2lnkrtTuAsTQQ Q0 ...` is the **lab choice of the staged data** `Sr2lnkrtTuAsTLFDat` (the package's definition choice (ii)): columns = `sr2lnkrtTuAsTLB{Xv,Kv,Bv,Lv,K1}`,
`cr cj` = lab `cR cJ`, `cn τ = 2 ^ |NS|`, `mkX = tagIx ∘ sr2lnktMk`, `mkT = sr2lnktMk`, `wV qf = WbVf` with the lab masks (`T τ p = p ∈ Tgt κ`, `E = Env κ`, `Pm = Tgt l`,
`bb = (Tr τ).1`) and donor words `wd qf τ j` = `nktRd (nktBit fp t x.1 (π x.2.1)) (decode j)` of the representative edge `x = lst[qf τ]`; `nV qf = NbVf` (+ `Rm = Real`).
Times (`tX .. nbN`) are inherited from a template `Q0` (numeric, supplied by the Num instance).

## CLASSIFICATION of the old hypothesis list of `sr2lnkrtTuAsTLF_chains`
(i) derived now: `hQx hQk hQb hQl hQ1 hQmk hcrL hcjL hcnL` (rfl), `hQw hQn` (above), `hFTn hOTn hFTg hOTg`, `hSL1` (from `hSL : SL = numJ/nP+1`),
    `hmkTq` (mk_lt, remaining: `famIx ∘ tag` onto `[0,nF)`, and `h.nI = sr2lnktNI`).
(ii) definition choice (set the variable := the lab value, hypothesis becomes `rfl`): `hz` (z := PSz ..), `hh` (h := LayHv .., ex = 0 pinned; real header `{h with ex := Ex}` via GX),
    `hPV hSL hAO hnF` (:= lab values), `hlim hword` (S := lim.space, W := lim.word), `hzW hzN hzJ` (totW := z.totW ..), `hnbE hnbOE` (nb := nI*totW+nI, nbO := totJ+1),
    `hZb` (Zb := 4 (N^SK)^3), `hMK` (nMK := nF*nI in PSz), `hnInv` (nInv in PSz), `hnB`/`hnT` (nB := nBlk, h.nT = z.nT), `hTau` (tau i := etup lst[i]),
    `Lam` (lamx i := if i < nTg then lamOf i else 0 with lamOf = sr2lnkrtEdEnLamOf Γ t Y; memory placed by GL1 fill stage), programs `hpR hfpR hqR hpV hfpV hqV hpZ hfpZ hqZ hpJ hq1 hq2 hpO hfpO hqO hdiv hpow hlog hbody hbodyC`
    (assembler: code table contents, proved by subst_auto on the final assembly), `hpool0` (initial-memory contract of the instance loader: `μ0 (POOL+j) = JiPv π j`, `POOL+j<PB`, outside `[B0,E)`; NOT lab-derivable),
    `hed` of the front (same nature), `C` (Sr2lnkrtTuCtx: layout/ctx structure supplied with the layout), `Po`.
(iii) numeric/size facts for the Num instance (SZ9: `sr2lnkrtTuAsSZI_all`, `Sr2lnkrtTuSzTightD`): `hsp : PB + D ≤ lim.space`, `hsw : (lim.space:ℤ) ≤ lim.word`, `hd : d + 3 < lim.depth`,
    `hDR hDV hDZ hDJ1 hDJ2 hDO : 3 + sr2lnkrexDep (..) ≤ D`, `hPV1 : 1 ≤ h.PV`, `hAO1 : 1 ≤ h.AO`, `hnI1 : 1 ≤ h.nI`, `hnP : 1 ≤ nP`, `hLamT : ∀ i, lamx i ≤ T1` (lamOf i < PA, or ≤ Zb),
    `hT1Z : T1 ≤ Zb` (T1 := PA), `hLamZ : nTag ≤ Zb`, and the bundles `B : Sr2lnkrtTuBNum`, `A : Sr2lnkrtTuAsB4At`, `N' : Sr2lnkrtTuFNum` (all fields are size bounds `≤ Zb ≤ word`, `Zb = 4 (N^SK)^3`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option linter.unusedVariables false

section Lab

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)

/-- Donor words of edge number `i` of `lst` at word index `j` (block decode as in `sr2lnkrtTuAsTLDwr`). -/
def sr2lnkrtTuAsTQwe (lst : List (Sr2lcEdge numR numJ nPv)) (i j : ℕ) : ℕ :=
  match lst[i]? with
  | some x =>
    if j / 3 < Z.nBlk t then
      Γ.nktRd (Γ.nktBit fp t x.1.val (π x.2.1).val) (j / 3 / Γ.Kc / sr2lnklG ent) (j / 3 / Γ.Kc % sr2lnklG ent)
        (j / 3 % Γ.Kc) (j % 3)
    else 0
  | none => 0

/-- The lab mask tables, as `Bool` functions of `τ p` (from the lab tuple `Tr τ`). -/
def sr2lnkrtTuAsTQbb (τ : ℕ) : Bool :=
  (sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F τ).1

def sr2lnkrtTuAsTQT (τ p : ℕ) : Bool :=
  decide (p ∈ Γ.nktTgt fp t (sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F τ).2.2.1)

def sr2lnkrtTuAsTQE (τ p : ℕ) : Bool :=
  decide (p ∈ (sr2lnktYOf Z t fp).env (sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F τ).2.2.1)

def sr2lnkrtTuAsTQP (τ p : ℕ) : Bool :=
  decide (p ∈ Γ.nktTgt fp t (sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F τ).2.1)



variable {Z t fp inst π F}



/-- Decoding of the donor words at the block address. -/
theorem sr2lnkrtTuAsTQ_we_blk {lst : List (Sr2lcEdge numR numJ nPv)} {i : ℕ} {x : Sr2lcEdge numR numJ nPv}
    (hx : lst[i]? = some x) {s g c k : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.Kc) (hk : k < 3) :
    sr2lnkrtTuAsTQwe Z t fp π lst i (3 * Z.bIx s g c + k) =
      Γ.nktRd (Γ.nktBit fp t x.1.val (π x.2.1).val) s g c k := by
  obtain ⟨h1, h2, h3⟩ := sr2lnkrtTuAsTLD_blk_idx (Z := Z) hs hg hc hk
  unfold sr2lnkrtTuAsTQwe
  rw [hx]
  dsimp only
  rw [if_pos (by rw [h2]; exact h1), h2, h3]
  obtain ⟨d1, d2, d3⟩ := sr2lnkre_bIx_div (s := s) (g := g) (c := c) (G := sr2lnklG ent) (Kc := Γ.Kc) hg hc
  unfold Sr2lnkdSplit.bIx
  rw [d1, d2, d3]



end Lab

section LabAll

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}





end LabAll

section Ties

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Z : Sr2lnkdSplit Γ} {t : ℕ}
  {fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))}
  {numR numI numJ w nPv : ℕ} {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nPv}
  {F : Sr2lcFrame numR numJ nPv}




/-- **`hmkTq` with `T1 := PA`**: a label-table tag word `sr2lnktMk κ g` (`g < nI`, `κ` a realised family) is `< PA`
(soundness `tag_mk` + `tag_lt`). The surjectivity of `famIx ∘ tag` onto `[0, nFam)` is the remaining lab fact for `κ < nF`. -/
theorem sr2lnkrtTuAsTQ_mk_lt (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (hZ : ∀ g, Z.hi g ≤ Γ.tg g ∧ Z.yi g ≤ Γ.ch g) {κ g : ℕ} (hg : g < sr2lnktNI Z t)
    (hκ : ∃ a, Z.famIx t (Γ.tag t a) = κ) : sr2lnktMk Z t κ g < Γ.PA t := by
  obtain ⟨a, rfl⟩ := hκ
  have hOK := sr2lnkt_yOf_ok (Z := Z) (t := t) hZ fp
  have h1 := hOK.tag_mk a g hg
  have h2 : sr2lnktMk Z t (Z.famIx t (Γ.tag t a)) g =
      Γ.tag t ((sr2lnktYOf Z t fp).mkT ((sr2lnktYOf Z t fp).fam (Γ.tag t a)) g) := h1.symm
  rw [h2]
  exact Γ.tag_lt t _

end Ties

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: the SEMANTIC placement at the real lab (`ModSr2LayNestedKindRamTuAsPL1`)

Prefix `sr2lnkrtTuAsPL1`. Agent PL1 (2026-12-24).

## Convention (TD8/main): Lam region `[LamB, LamB + nTg)`, `LamB = ChAE B0 z = End + 5 nT + 2`; tail start `S0 >= LamB + nTg`.
`sr2lnkrtTuAsPL1S0 B0 z done0 := max (ChAE B0 z + nTg) (max over done0 of start + length)`, so `d0d` is proved here and `d0b` needs only the lower bound `hlow`.

## What the base `pl00` must supply (everything NOT overwritten here; consumers' duties / runtime sizes)
Procedure indices `.p` of every stage (`= hb + 78 + TailOff ..`, `srP etP gsP nlP ibP sbP`), sizes `nE nI nLm R0 cZ DUMJ Bd nLm`, `hdSrL`, offset-table multipliers `psX.c` (but `psOX.c = psID.c = 1` is forced here),
stage constants `ei..rz` other than `A` (overwritten by Place), `sig.{p N DD Q tT tE tP eT eE eP vT vE vP}`, `itm.{p nV nR vofv rclv}`, `eg er en ec` bodies/V/tb/te, `nlNb`, `sh`, `tt.{p nb}`,
`ei.y ..` copy-value functions, `ox/st/ph/lo/lv'` `Tt nJ nC Src`. Header slots `h.ex i` (Num `ps0v..lvv sigv ttv`) are set by the prologue/TD8 from the placed addresses.

## What PL1 FIXES in `Sr2lnkrtTuNum` (for `pl := sr2lnkrtTuAsPL1Pl h pl0 S0`, `pl0 := sr2lnkrtTuAsPL1Pl0 ...`)
* `lay`      : `sr2lnkrtTuAsPL1_lay` (needs `B0 + LayK <= S0`, `S0 + Total <= E`).
* `hOX1 hID1`: `_hOX1 _hID1`, `_c1`.
* `mCR mCJ mOJ mOW mID mCx mCk mCb mCl mCd mCk1`: the table triples are fixed to
  `(ChACR B0 z, z.nT, lab.cR)`, `(ChACJ B0 z, z.nT, lab.cJ)`, `(LayOJ B0 z, z.nT+1, pj)`, `(LayOW B0, z.nT+1, off)`, `(ChAID B0 z, nT+1, id)`,
  `(h.Cx, nT, TLBXv ..)` ... `(h.Cd, nT, fun i => LayDWE B0 z + qf i * z.nW)`, `(h.Ck1, nT, TLBK1 ..)` (lemma `_tabs`).
  The remaining job (Num-instance / package Inv): `membership of that triple in done0` from the front/B chain posts (`Sr2lnkrtTuChAPost` hCR.. : cells agree) and `h.Cx = LayCx B0 z` etc.
  `mCb` holds with the Bool `bb := TQbb`, provided `pl.bb τ` corresponds to the Post's `bv` (`bv τ = if bb τ then 1 else 0`: a Q-tie, NOT here).
* `d0d`      : `_d0d` (every done0 table ends `<= S0 <= slot start`).  `d0b` : `_d0b` (given `hlow : lower bound B0 + LayK <= t.1`).
* `tt` ties  : `pl.tt.pIn = pIn`, `pOut`, `JB = LayJOF B0 z`, `SG = sig.A` (rfl lemmas `_tt_*`); `ttv` pieces `h.ex 6 = CRa ..` are prologue duties.
* `sig`      : `pl.sig.nG = sr2lnklG ent`, `T/E'/Pm = TQT/TQE/TQP` (rfl), `xv κv lv k1 dw bb cr cj oj ow` of `pl` as above.
* `itm`      : `itm.hv` has length 8 (`<= LayK`), `hv0..hv7` = `[ibA, nT, sbA, nlA, nI, VOF, RCL, PH]` (`_itm_hvs`, `_itm_hvl`, `_itm_hK`), `VOF = LayVOF B0 z`, `RCL = LayRCL B0 z`, `PH` given.
  Not fixed: `hvW` (word bound on the 8 values; each `<= S + Zb` from E <= space), `h.ex 47..53` (TD8: set after ib stage).

## Consumers' duties (from TQ2/main, Lam table at `ex 37`, not proved here)
`hexS`, `hLB0`, `hLS`, `hLK`, `hLmu0` (`μ0 (ex 37 + i) = lamx i`), `hLout : XzO ∧ (ex 37 + i < B0 ∨ E <= ex 37 + i)`, `hLamT`, `hT1Z`. With `ex 37 = LamB = ChAE B0 z`: `_lam_le_S0 : ChAE + nTg <= S0` and the Lam region lies
below every tail slot (`_slots_ge`); per-value word bound `ChAE B0 z <= S' + C Zb` must come from the size bundle (value, never a sum of distinct bases).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)

/-- **The semantic placement at the real lab** (address fields are still those of `pl00`; `TP2Place` overwrites them). -/
def sr2lnkrtTuAsPL1Pl0 (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (B0 : ℕ) (pIn pOut nP : ℕ)
    (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
    (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
    (pl00 : Sr2lnkrtTuTLPl numR numJ nPv) : Sr2lnkrtTuTLPl numR numJ nPv :=
  { pl00 with
    lab := sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP
    π := π
    F := F
    ER := ER
    xq := xq
    a1q := a1q
    nP := nP
    ID := sr2lnkrtTuChAID B0 z
    CRa := sr2lnkrtTuChACR B0 z
    CJa := sr2lnkrtTuChACJ B0 z
    nCR := z.nT
    nCJ := z.nT
    OJa := sr2lnkrtTuLayOJ B0 z
    OWa := sr2lnkrtTuLayOW B0
    nOJ := z.nT + 1
    nOW := z.nT + 1
    cr := (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).cR
    cj := (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).cJ
    oj := pj
    ow := off
    xv := sr2lnkrtTuAsTLBXv Z t lst qf
    κv := sr2lnkrtTuAsTLBKv Z t lst qf
    lv := sr2lnkrtTuAsTLBLv Z t π lst qf
    dw := fun i => sr2lnkrtTuLayDWE B0 z + qf i * z.nW
    k1 := sr2lnkrtTuAsTLBK1 Z t π lst qf
    bb := sr2lnkrtTuAsTQbb Z t fp inst π F
    psOX := { pl00.psOX with c := 1 }
    psID := { pl00.psID with c := 1 }
    sig := { pl00.sig with
      nG := sr2lnklG ent
      T := sr2lnkrtTuAsTQT Z t fp inst π F
      E' := sr2lnkrtTuAsTQE Z t fp inst π F
      Pm := sr2lnkrtTuAsTQP Z t fp inst π F }
    tt := { pl00.tt with pIn := pIn, pOut := pOut, JB := sr2lnkrtTuLayJOF B0 z }
    itm := { pl00.itm with VOF := sr2lnkrtTuLayVOF B0 z, RCL := sr2lnkrtTuLayRCL B0 z, PH := PHa } }

end

section

variable {numR numJ nPv : ℕ}

/-- **The final placement**: the bump addresses of `TP2Place`, then the two address-dependent fields. -/
def sr2lnkrtTuAsPL1Pl (h : Sr2lnkrtTuHv) (pl0 : Sr2lnkrtTuTLPl numR numJ nPv) (S0 : ℕ) : Sr2lnkrtTuTLPl numR numJ nPv :=
  let q := sr2lnkrtTuAsTP2Place h pl0 S0
  { q with
    tt := { q.tt with SG := q.sig.A }
    itm := { q.itm with hv := [q.ibA, h.nT, q.sbA, q.nlA, q.nI, q.itm.VOF, q.itm.RCL, q.itm.PH] } }

/-- `S0`: after the Lam table and after every `done0` table. -/
def sr2lnkrtTuAsPL1S0 (B0 : ℕ) (z : Sr2lnkrtTuSz) (done0 : List Sr2lnkrtTuChATab) : ℕ :=
  max (sr2lnkrtTuChAE B0 z + z.nTg) (done0.foldr (fun t m => max (t.1 + t.2.1) m) 0)





theorem sr2lnkrtTuAsPL1_S0_done (B0 : ℕ) (z : Sr2lnkrtTuSz) (done0 : List Sr2lnkrtTuChATab) :
    ∀ t ∈ done0, t.1 + t.2.1 ≤ sr2lnkrtTuAsPL1S0 B0 z done0 := by
  intro t ht
  unfold sr2lnkrtTuAsPL1S0
  refine le_trans ?_ (le_max_right _ _)
  clear * - ht
  induction done0 with
  | nil => simp at ht
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 ht with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)











end

section Ties

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Z : Sr2lnkdSplit Γ} {t : ℕ}
  {fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))}
  {numR numI numJ w nPv : ℕ} {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nPv}
  {F : Sr2lcFrame numR numJ nPv}



end Ties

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
# Nested kind RAM, wTups package: header facts from the prologue posts (`ModSr2LayNestedKindRamTuAsTD9a`)

Prefix `sr2lnkrtTuAsTD9`. Agent TD9, 2026-12-24.
`sr2lnkrtTuAsTD9_hdr`: `Sr2lnkrtTuAsTD8Hdr c jFR jPOOL loc (LayHv ..)` (with `ex := Ex`) from the per-local facts that the posts of
`_pro` (stage A `c+i`, `i<19`; layout `c+25+i`, `i<30`), `_p2`, `_tail`, `_second` (slots `c+55+i`, `i<64`) give.
Extra hypotheses `hz7 : z.nTg = nTg` (the `_pro` post list lacks it), `SL = numJ/nP+1`, `AO = 2`, `nPv = PA`, `EDGE = EDG`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAsTD9_hdr (c jFR jPOOL : ℕ) (loc : ℕ → ℤ) (B0 : ℕ) (z : Sr2lnkrtTuSz)
    (P numJ nP Scr t Kc nTg nF nB PA PV FR POOL numR EDG : ℕ) (Ex : ℕ → ℕ)
    (hz3 : z.nW = 3 * nB) (hz8 : z.nI = nTg / nF) (hzg : z.nTg = nTg)
    (hA : ∀ i < 19, loc (c + i) = (sr2lnkrtTuAsTDPA19 P numJ nP Scr t Kc nTg nF nB PA PV).getD i 0)
    (hL : ∀ i < 30, loc (c + 25 + i) = (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0)
    (hS : ∀ i < 64, loc (c + 55 + i) = (Ex i : ℤ))
    (hFR : loc jFR = FR) (hPO : loc jPOOL = POOL) (hR : loc (c + 125) = numR) (hED : loc (c + 19) = EDG) :
    Sr2lnkrtTuAsTD8Hdr c jFR jPOOL loc
      { sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL numR with ex := Ex } := by
  have a0 := hA 0 (by norm_num)
  simp only [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] at a0
  norm_num at a0
  have a1 := hA 1 (by norm_num)
  simp only [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] at a1
  norm_num at a1
  have a2 := hA 2 (by norm_num)
  simp only [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] at a2
  norm_num at a2
  have a3 := hA 3 (by norm_num)
  simp only [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] at a3
  norm_num at a3
  have a4 := hA 4 (by norm_num)
  simp only [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] at a4
  norm_num at a4
  have a5 := hA 5 (by norm_num)
  simp only [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] at a5
  norm_num at a5
  have a6 := hA 6 (by norm_num)
  simp only [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] at a6
  norm_num at a6
  have a7 := hA 7 (by norm_num)
  simp only [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] at a7
  norm_num at a7
  have a8 := hA 8 (by norm_num)
  simp only [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] at a8
  norm_num at a8
  have a9 := hA 9 (by norm_num)
  simp only [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] at a9
  norm_num at a9
  have a10 := hA 10 (by norm_num)
  simp only [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] at a10
  norm_num at a10
  have a11 := hA 11 (by norm_num)
  simp only [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] at a11
  norm_num at a11
  have a12 := hA 12 (by norm_num)
  simp only [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] at a12
  norm_num at a12
  have a13 := hA 13 (by norm_num)
  simp only [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] at a13
  norm_num at a13
  have a14 := hA 14 (by norm_num)
  simp only [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] at a14
  norm_num at a14
  have a15 := hA 15 (by norm_num)
  simp only [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] at a15
  norm_num at a15
  have a16 := hA 16 (by norm_num)
  simp only [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] at a16
  norm_num at a16
  have a17 := hA 17 (by norm_num)
  simp only [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] at a17
  norm_num at a17
  have a18 := hA 18 (by norm_num)
  simp only [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] at a18
  norm_num at a18
  have l0 := hL 0 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l0
  norm_num at l0
  have l1 := hL 1 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l1
  norm_num at l1
  have l2 := hL 2 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l2
  norm_num at l2
  have l3 := hL 3 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l3
  norm_num at l3
  have l4 := hL 4 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l4
  norm_num at l4
  have l5 := hL 5 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l5
  norm_num at l5
  have l6 := hL 6 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l6
  norm_num at l6
  have l7 := hL 7 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l7
  norm_num at l7
  have l8 := hL 8 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l8
  norm_num at l8
  have l9 := hL 9 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l9
  norm_num at l9
  have l10 := hL 10 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l10
  norm_num at l10
  have l11 := hL 11 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l11
  norm_num at l11
  have l12 := hL 12 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l12
  norm_num at l12
  have l13 := hL 13 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l13
  norm_num at l13
  have l14 := hL 14 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l14
  norm_num at l14
  have l15 := hL 15 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l15
  norm_num at l15
  have l16 := hL 16 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l16
  norm_num at l16
  have l17 := hL 17 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l17
  norm_num at l17
  have l18 := hL 18 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l18
  norm_num at l18
  have l19 := hL 19 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l19
  norm_num at l19
  have l20 := hL 20 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l20
  norm_num at l20
  have l21 := hL 21 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l21
  norm_num at l21
  have l22 := hL 22 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l22
  norm_num at l22
  have l23 := hL 23 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l23
  norm_num at l23
  have l24 := hL 24 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l24
  norm_num at l24
  have l25 := hL 25 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l25
  norm_num at l25
  have l26 := hL 26 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l26
  norm_num at l26
  have l27 := hL 27 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l27
  norm_num at l27
  have l28 := hL 28 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l28
  norm_num at l28
  have l29 := hL 29 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals] at l29
  norm_num at l29
  clear hA hL
  intro s h3 hs
  by_cases h35 : 35 ≤ s
  · obtain ⟨r, rfl⟩ : ∃ r, s = r + 35 := ⟨s - 35, by omega⟩
    have hr : r < 64 := by unfold sr2lnkrtTuLayK at hs; omega
    simp (disch := (set_option lincert false in omega)) [sr2lnkrtTuAsTD8HW, sr2lnkrtTuHvf, show r < 64 from hr, hS r hr, sr2lnkrtTuLayHv]
  · interval_cases s <;>
      simp [sr2lnkrtTuAsTD8HW, sr2lnkrtTuHvf, sr2lnkrtTuLayHv, hFR, hPO, hR, hz3, hz8, hzg, hED, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29]


/-- **Open issue (a), resolved.** Every stage table of a `ChAC_ok` chain ends `<= E`. -/
theorem sr2lnkrtTuAsTD9_tabs_le {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ} :
    ∀ (L : List Sr2lnkrtTuChAStg) (done : List Sr2lnkrtTuChATab),
      Sr2lnkrtTuChAC_ok lim P d PB D B0 E μ0 L done → ∀ t ∈ L.map sr2lnkrtTuChACTab, t.1 + t.2.1 ≤ E
  | [], _, _ => by simp
  | s :: L, done, ⟨_, _, h3, _, _, h6⟩ => by
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h3.2
    · exact sr2lnkrtTuAsTD9_tabs_le L _ h6 t ht

/-- `PL1S0 = ChAE + nTg` as soon as all `done0` tables end `<= ChAE` (then TD6a's `E0 = lamB + nTg = ChAE + nTg` equals `S0`). -/
theorem sr2lnkrtTuAsTD9_S0_eq (B0 : ℕ) (z : Sr2lnkrtTuSz) (done0 : List Sr2lnkrtTuChATab)
    (hd : ∀ t ∈ done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE B0 z) :
    sr2lnkrtTuAsPL1S0 B0 z done0 = sr2lnkrtTuChAE B0 z + z.nTg := by
  unfold sr2lnkrtTuAsPL1S0
  have : done0.foldr (fun t m => max (t.1 + t.2.1) m) 0 ≤ sr2lnkrtTuChAE B0 z := by
    induction done0 with
    | nil => simp
    | cons t l ih =>
      simp only [List.foldr_cons]
      exact max_le (hd t (by simp)) (ih fun t' ht' => hd t' (by simp [ht']))
  exact max_eq_left (by omega)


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
# Nested kind RAM, wTups package: prologue, per-stage constant locals (`ModSr2LayNestedKindRamTuAsTD11a`)

Prefix `sr2lnkrtTuAsTD11`. Agent TD11, 2026-12-24.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-- Stage kinds (shape of `s.hv`). -/
inductive Sr2lnkrtTuAsTD11Kd where
  | hv (off m dv : ℕ)
  | nil
  | pk (X Y : ℕ)
  | raw (w : List ℕ)

/-- Local of stage `i`, field `f` (`f < 16`). -/
def sr2lnkrtTuAsTD11L (K i f : ℕ) : ℕ := K + 16 * i + f

/-- Index list of the call of stage `i` of kind `k`. -/
def sr2lnkrtTuAsTD11Jk (c jFR jPOOL jPB K i : ℕ) : Sr2lnkrtTuAsTD11Kd → List ℕ
  | .hv _ _ _ => sr2lnkrtTuAsTD8Js c jFR jPOOL (sr2lnkrtTuAsTD11L K i 0) (sr2lnkrtTuAsTD11L K i 1) (sr2lnkrtTuAsTD11L K i 7) jPB
      (sr2lnkrtTuAsTD11L K i 2) (sr2lnkrtTuAsTD11L K i 3) (sr2lnkrtTuAsTD11L K i 4)
  | .nil => [sr2lnkrtTuAsTD11L K i 0, sr2lnkrtTuAsTD11L K i 1, sr2lnkrtTuAsTD11L K i 7, jPB]
  | .pk _ _ => [sr2lnkrtTuAsTD11L K i 0, sr2lnkrtTuAsTD11L K i 1, sr2lnkrtTuAsTD11L K i 7, jPB, sr2lnkrtTuAsTD11L K i 0,
      sr2lnkrtTuAsTD11L K i 5, sr2lnkrtTuAsTD11L K i 6]
  | .raw w => [sr2lnkrtTuAsTD11L K i 0, sr2lnkrtTuAsTD11L K i 1, sr2lnkrtTuAsTD11L K i 7, jPB] ++
      (List.range w.length).map fun j => sr2lnkrtTuAsTD11L K i (8 + j)

/-- Index lists of a stage list (stage `i0, i0+1, ..`). -/
def sr2lnkrtTuAsTD11J (c jFR jPOOL jPB K : ℕ) : List Sr2lnkrtTuAsTD11Kd → ℕ → List (List ℕ)
  | [], _ => []
  | k :: ks, i => sr2lnkrtTuAsTD11Jk c jFR jPOOL jPB K i k :: sr2lnkrtTuAsTD11J c jFR jPOOL jPB K ks (i + 1)

/-- The shape of `s.hv`. -/
def sr2lnkrtTuAsTD11HvOk (h : Sr2lnkrtTuHv) (s : Sr2lnkrtTuChAStg) : Sr2lnkrtTuAsTD11Kd → Prop
  | .hv off m dv => s.hv = sr2lnkrtTuHvL h off m dv
  | .nil => s.hv = []
  | .pk X Y => s.hv = [s.A, X, Y]
  | .raw w => s.hv = w

/-- The constant locals of stage `i` hold the stage's arguments. -/
def sr2lnkrtTuAsTD11Facts (jPB K PB : ℕ) (loc : ℕ → ℤ) (s : Sr2lnkrtTuChAStg) (i : ℕ) : Sr2lnkrtTuAsTD11Kd → Prop
  | .hv off m dv => loc (sr2lnkrtTuAsTD11L K i 0) = s.A ∧ loc (sr2lnkrtTuAsTD11L K i 1) = s.n ∧
      loc (sr2lnkrtTuAsTD11L K i 7) = s.H ∧ loc jPB = PB ∧ loc (sr2lnkrtTuAsTD11L K i 2) = off ∧
      loc (sr2lnkrtTuAsTD11L K i 3) = m ∧ loc (sr2lnkrtTuAsTD11L K i 4) = dv
  | .nil => loc (sr2lnkrtTuAsTD11L K i 0) = s.A ∧ loc (sr2lnkrtTuAsTD11L K i 1) = s.n ∧
      loc (sr2lnkrtTuAsTD11L K i 7) = s.H ∧ loc jPB = PB
  | .pk X Y => loc (sr2lnkrtTuAsTD11L K i 0) = s.A ∧ loc (sr2lnkrtTuAsTD11L K i 1) = s.n ∧
      loc (sr2lnkrtTuAsTD11L K i 7) = s.H ∧ loc jPB = PB ∧ loc (sr2lnkrtTuAsTD11L K i 5) = X ∧
      loc (sr2lnkrtTuAsTD11L K i 6) = Y
  | .raw w => loc (sr2lnkrtTuAsTD11L K i 0) = s.A ∧ loc (sr2lnkrtTuAsTD11L K i 1) = s.n ∧
      loc (sr2lnkrtTuAsTD11L K i 7) = s.H ∧ loc jPB = PB ∧
      ∀ j < w.length, loc (sr2lnkrtTuAsTD11L K i (8 + j)) = (w.getD j 0 : ℕ)

def sr2lnkrtTuAsTD11One (jPB K PB : ℕ) (loc : ℕ → ℤ) (h : Sr2lnkrtTuHv) (s : Sr2lnkrtTuChAStg) (i : ℕ)
    (k : Sr2lnkrtTuAsTD11Kd) : Prop :=
  sr2lnkrtTuAsTD11HvOk h s k ∧ sr2lnkrtTuAsTD11Facts jPB K PB loc s i k

def sr2lnkrtTuAsTD11Ok (jPB K PB : ℕ) (loc : ℕ → ℤ) (h : Sr2lnkrtTuHv) :
    List Sr2lnkrtTuChAStg → List Sr2lnkrtTuAsTD11Kd → ℕ → Prop
  | [], [], _ => True
  | s :: L, k :: ks, i => sr2lnkrtTuAsTD11One jPB K PB loc h s i k ∧ sr2lnkrtTuAsTD11Ok jPB K PB loc h L ks (i + 1)
  | _, _, _ => False

theorem sr2lnkrtTuAsTD8HW_ne {c jFR jPOOL : ℕ} (hc : c ≠ 0) (h1 : jFR ≠ 0) (h2 : jPOOL ≠ 0) (s : ℕ) :
    sr2lnkrtTuAsTD8HW c jFR jPOOL s ≠ 0 := by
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

theorem sr2lnkrtTuAsTD11Jk_ne {c jFR jPOOL jPB K : ℕ} (hc : c ≠ 0) (h1 : jFR ≠ 0) (h2 : jPOOL ≠ 0)
    (hP : jPB ≠ 0) (hK : K ≠ 0) (i : ℕ) (k : Sr2lnkrtTuAsTD11Kd) :
    0 ∉ sr2lnkrtTuAsTD11Jk c jFR jPOOL jPB K i k := by
  cases k with
  | hv off m dv =>
    simp only [sr2lnkrtTuAsTD11Jk, sr2lnkrtTuAsTD8Js, sr2lnkrtTuAsTD11L, List.mem_append, List.mem_cons,
      List.mem_map, List.mem_range, List.not_mem_nil, or_false, not_or]
    refine ⟨⟨by omega, by omega, by omega, Ne.symm hP⟩, ?_⟩
    rintro ⟨s, -, hs⟩
    have := sr2lnkrtTuAsTD8HW_ne hc h1 h2 s
    split_ifs at hs <;> omega
  | nil => simp only [sr2lnkrtTuAsTD11Jk, sr2lnkrtTuAsTD11L, List.mem_cons, List.not_mem_nil, or_false, not_or]; omega
  | pk X Y => simp only [sr2lnkrtTuAsTD11Jk, sr2lnkrtTuAsTD11L, List.mem_cons, List.not_mem_nil, or_false, not_or]; omega
  | raw w =>
    simp only [sr2lnkrtTuAsTD11Jk, sr2lnkrtTuAsTD11L, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false, not_or]
    refine ⟨⟨by omega, by omega, by omega, Ne.symm hP⟩, ?_⟩
    rintro ⟨j, -, hj⟩; omega

theorem sr2lnkrtTuAsTD11_gy {c jFR jPOOL jPB K PB : ℕ} {loc : ℕ → ℤ} {h : Sr2lnkrtTuHv}
    (hc : c ≠ 0) (h1 : jFR ≠ 0) (h2 : jPOOL ≠ 0) (hP : jPB ≠ 0) (hK : K ≠ 0)
    (hh : Sr2lnkrtTuAsTD8Hdr c jFR jPOOL loc h) :
    ∀ (L : List Sr2lnkrtTuChAStg) (ks : List Sr2lnkrtTuAsTD11Kd) (i : ℕ),
      sr2lnkrtTuAsTD11Ok jPB K PB loc h L ks i →
      Sr2lnkrtTuAsGYLocs PB loc L (sr2lnkrtTuAsTD11J c jFR jPOOL jPB K ks i)
  | [], [], _, _ => trivial
  | [], _ :: _, _, hk => hk.elim
  | _ :: _, [], _, hk => hk.elim
  | s :: L, k :: ks, i, ⟨hs, hr⟩ => by
    refine ⟨?_, sr2lnkrtTuAsTD11Jk_ne hc h1 h2 hP hK i k, sr2lnkrtTuAsTD11_gy hc h1 h2 hP hK hh L ks (i + 1) hr⟩
    cases k with
    | hv off m dv =>
      obtain ⟨hv, hA, hn, hHs, hPs, ho, hm, hd⟩ := hs
      replace hv : s.hv = _ := hv
      have := sr2lnkrtTuAsTD8_locs (jA := sr2lnkrtTuAsTD11L K i 0) (jn := sr2lnkrtTuAsTD11L K i 1) (jH := sr2lnkrtTuAsTD11L K i 7)
        (jPB := jPB) (jo := sr2lnkrtTuAsTD11L K i 2) (jm := sr2lnkrtTuAsTD11L K i 3) (jd := sr2lnkrtTuAsTD11L K i 4)
        (A := s.A) (n := s.n) (H := s.H) (PB := PB) (off := off) (m := m) (dv := dv) hh hA hn hHs hPs ho hm hd
      rw [hv]; simpa [sr2lnkrtTuAsTD11Jk] using this
    | nil =>
      obtain ⟨hv, hA, hn, hHs, hPs⟩ := hs
      replace hv : s.hv = _ := hv
      simp [Sr2lnkrtTuAsTDLocs, sr2lnkrtTuAsTD11Jk, sr2lake3sStArgs, hv, hA, hn, hHs, hPs]
    | pk X Y =>
      obtain ⟨hv, hA, hn, hHs, hPs, hX, hY⟩ := hs
      replace hv : s.hv = _ := hv
      simp [Sr2lnkrtTuAsTDLocs, sr2lnkrtTuAsTD11Jk, sr2lake3sStArgs, hv, hA, hn, hHs, hPs, hX, hY]
    | raw w =>
      obtain ⟨hv, hA, hn, hHs, hPs, hw⟩ := hs
      replace hv : s.hv = _ := hv
      unfold Sr2lnkrtTuAsTDLocs sr2lnkrtTuAsTD11Jk sr2lake3sStArgs
      rw [hv]
      simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, hA, hn, hHs, hPs]
      refine congrArg _ ?_
      refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
      simp only [List.getElem_map, List.getElem_range, Function.comp]
      have := hw j (by simpa using hj1)
      rw [this, List.getD_eq_getElem _ _ (by simpa using hj1)]

/-- Ok from the hv shapes and the local facts (stagewise). -/
theorem sr2lnkrtTuAsTD11_ok_of {jPB K PB : ℕ} {loc : ℕ → ℤ} {h : Sr2lnkrtTuHv} :
    ∀ (L : List Sr2lnkrtTuChAStg) (ks : List Sr2lnkrtTuAsTD11Kd) (i : ℕ), (hl : L.length = ks.length) →
      (∀ j (hj : j < L.length), sr2lnkrtTuAsTD11HvOk h L[j] (ks[j]'(hl ▸ hj))) →
      (∀ j (hj : j < L.length), sr2lnkrtTuAsTD11Facts jPB K PB loc L[j] (i + j) (ks[j]'(hl ▸ hj))) →
      sr2lnkrtTuAsTD11Ok jPB K PB loc h L ks i
  | [], [], _, _, _, _ => trivial
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl
  | s :: L, k :: ks, i, hl, hH, hF => by
    refine ⟨⟨hH 0 (by simp), hF 0 (by simp)⟩, sr2lnkrtTuAsTD11_ok_of L ks (i + 1) (by simpa using hl)
      (fun j hj => hH (j + 1) (by simpa using hj))
      (fun j hj => by
        have := hF (j + 1) (by simpa using hj)
        rwa [show i + (j + 1) = i + 1 + j by omega] at this)⟩

section kinds
variable {numR numJ nPv : ℕ}

/-- The kinds of the 26 stages of `sr2lnkrtTuTLL1` (same order). -/
def sr2lnkrtTuAsTD11KdL1 (h : Sr2lnkrtTuHv) (pl : Sr2lnkrtTuTLPl numR numJ nPv) : List Sr2lnkrtTuAsTD11Kd :=
  [.hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0,
    .hv pl.ID h.nT 1, .pk pl.CRa pl.nlA, .pk pl.CRa pl.CJa,
    .hv pl.psEI.A 1 1, .hv pl.psEI.A 1 1, .hv pl.psOX.A 1 (pl.ox.nJ + 1), .hv pl.psST.A 1 (pl.st.nJ + 1),
    .hv pl.psPH.A 1 1, .hv pl.psLO.A 1 1, .hv pl.psLV.A 1 1,
    .hv pl.ID h.nT pl.sig.nG, .hv pl.ID h.nT 8, .raw pl.itm.hv,
    .hv pl.psID.A pl.nE 1, .hv pl.psID.A pl.nE 1, .hv pl.psID.A pl.nE 1, .hv pl.psID.A pl.nE 1,
    .nil, .nil]

/-- The kinds of `sr2lnkrtTuTLL2`. -/
def sr2lnkrtTuAsTD11KdL2 : List Sr2lnkrtTuAsTD11Kd := [.nil, .nil, .nil, .nil, .nil]

theorem sr2lnkrtTuAsTD11_L1_len (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) :
    (sr2lnkrtTuTLL1 h z B0 pl).length = (sr2lnkrtTuAsTD11KdL1 h pl).length := rfl

theorem sr2lnkrtTuAsTD11_L1_hv (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) :
    ∀ j (hj : j < (sr2lnkrtTuTLL1 h z B0 pl).length),
      sr2lnkrtTuAsTD11HvOk h (sr2lnkrtTuTLL1 h z B0 pl)[j] ((sr2lnkrtTuAsTD11KdL1 h pl)[j]'(by
        simpa [sr2lnkrtTuAsTD11_L1_len] using hj)) := by
  intro j hj
  have : j < 26 := hj
  interval_cases j <;> rfl

theorem sr2lnkrtTuAsTD11_L2_len (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) :
    (sr2lnkrtTuTLL2 B0 pl).length = sr2lnkrtTuAsTD11KdL2.length := rfl

theorem sr2lnkrtTuAsTD11_L2_hv (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) :
    ∀ j (hj : j < (sr2lnkrtTuTLL2 B0 pl).length),
      sr2lnkrtTuAsTD11HvOk h (sr2lnkrtTuTLL2 B0 pl)[j] (sr2lnkrtTuAsTD11KdL2[j]'(by
        simpa [sr2lnkrtTuAsTD11_L2_len] using hj)) := by
  intro j hj
  have : j < 5 := hj
  interval_cases j <;> rfl

end kinds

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
# Nested kind RAM, wTups package: prologue, the constants SET BLOCK (`ModSr2LayNestedKindRamTuAsTD12a`)

Prefix `sr2lnkrtTuAsTD12`. Agent TD12, 2026-12-24.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

/-- The assignments of stage `i` (field `f` -> local `K + 16 i + f`). -/
def sr2lnkrtTuAsTD12Stg (K i : ℕ) (fs : List (ℕ × Expr)) : List (ℕ × Expr) :=
  fs.map fun p => (K + 16 * i + p.1, p.2)

/-- All stages, numbered from `i`. -/
def sr2lnkrtTuAsTD12Flat (K : ℕ) : ℕ → List (List (ℕ × Expr)) → List (ℕ × Expr)
  | _, [] => []
  | i, fs :: l => sr2lnkrtTuAsTD12Stg K i fs ++ sr2lnkrtTuAsTD12Flat K (i + 1) l

/-- A generic block of independent assignments: the destinations are pairwise distinct and never read. -/
theorem sr2lnkrtTuAsTD12_sets {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} :
    ∀ (l : List (ℕ × Expr)) (loc : ℕ → ℤ) (Q : State → Prop),
      (l.map Prod.fst).Nodup →
      (∀ p ∈ l, ∀ x ∈ sr2lnkrtTuAsTDPVars p.2, x ∉ l.map Prod.fst) →
      (∀ p ∈ l, p.2.Safe lim ⟨loc, μ⟩) →
      (∀ loc' : ℕ → ℤ, (∀ p ∈ l, loc' p.1 = p.2.val ⟨loc, μ⟩) → (∀ x, x ∉ l.map Prod.fst → loc' x = loc x) →
        Q ⟨loc', μ⟩) →
      Ends lim P d (sr2lnkrtTuAsTDPSets l) ⟨loc, μ⟩ (sr2lnkrtTuAsTDPCost l) Q
  | [], loc, Q, _, _, _, hQ => by
    exact Ends.skip (hQ loc (by simp) (fun _ _ => rfl))
  | (j, e) :: l, loc, Q, hnd, hdis, hS, hQ => by
    have hjl : j ∉ l.map Prod.fst := (List.nodup_cons.1 (by simpa using hnd)).1
    have hnd' : (l.map Prod.fst).Nodup := (List.nodup_cons.1 (by simpa using hnd)).2
    have hs : e.Safe lim ⟨loc, μ⟩ := hS (j, e) (by simp)
    simp only [sr2lnkrtTuAsTDPSets, sr2lnkrtTuAsTDPCost]
    refine Ends.next (e.cost + 1) (Ends.set hs le_rfl ?_) (by omega)
    have hT : e.cost + 1 + sr2lnkrtTuAsTDPCost l - (e.cost + 1) = sr2lnkrtTuAsTDPCost l := by omega
    rw [hT]
    have hcg : ∀ p ∈ l, ∀ x ∈ sr2lnkrtTuAsTDPVars p.2, loc x = Function.update loc j (e.val ⟨loc, μ⟩) x := by
      intro p hp x hx
      have hxj : x ≠ j := fun hxj =>
        hdis p (List.mem_cons_of_mem _ hp) x hx (by simp [hxj])
      rw [Function.update_of_ne hxj]
    refine sr2lnkrtTuAsTD12_sets l _ Q hnd' (fun p hp x hx => ?_) (fun p hp => ?_) (fun loc' h1 h2 => ?_)
    · exact fun hm => hdis p (List.mem_cons_of_mem _ hp) x hx (by simp [hm])
    · exact sr2lnkrtTuAsTDP_safe_congr (fun x hx => (hcg p hp x hx).symm) (hS p (List.mem_cons_of_mem _ hp))
    · refine hQ loc' (fun p hp => ?_) (fun x hx => ?_)
      · rcases List.mem_cons.1 hp with rfl | hp
        · simp only
          rw [h2 j hjl]; simp
        · rw [h1 p hp]
          exact sr2lnkrtTuAsTDP_val_congr (fun x hx => (hcg p hp x hx).symm)
      · simp only [List.map_cons, List.mem_cons, not_or] at hx
        rw [h2 x hx.2, Function.update_of_ne hx.1]


/-- Fields of a `hv`-kind stage: `A n H off m dv`. -/
def sr2lnkrtTuAsTD12Hv (A n H off m dv : Expr) : List (ℕ × Expr) :=
  [(0, A), (1, n), (7, H), (2, off), (3, m), (4, dv)]

/-- Fields of a `nil`-kind stage. -/
def sr2lnkrtTuAsTD12Nil (A n H : Expr) : List (ℕ × Expr) := [(0, A), (1, n), (7, H)]

/-- Fields of a `pk`-kind stage. -/
def sr2lnkrtTuAsTD12Pk (A n H X Y : Expr) : List (ℕ × Expr) := [(0, A), (1, n), (7, H), (5, X), (6, Y)]

/-- Fields of an 8-word `raw`-kind stage (words at fields `8..15`). -/
def sr2lnkrtTuAsTD12Raw (A n H : Expr) (w0 w1 w2 w3 w4 w5 w6 w7 : Expr) : List (ℕ × Expr) :=
  [(0, A), (1, n), (7, H), (8, w0), (9, w1), (10, w2), (11, w3), (12, w4), (13, w5), (14, w6), (15, w7)]

/-- Source locals (base `c`): `c+25 B0`, `c+54 End = pl.ID`, `c+26 nT`, `c+27 nE`, `c+12 nI`, `c+35 OW`, `c+137 E0`, `c+138 idA`, `c+139 nlA`, `c+140 ibA`, `c+141 sbA`,
`c+142 eiA`, `c+143 edA`, `c+144 oxA`, `c+145 stA`, `c+146 stLen`, `c+147 phA`, `c+148 loA`, `c+149 lvA`, `c+150 sigA`, `c+151 FiIB`, `c+152 ttA`, `c+153 itmA`,
`c+102..105 eg er en ec`, `c+155 hdSrA`, `c+106 srA`, `c+157 wsA`, `c+158 hdEtA`, `c+159 etA`, `c+160 hdGsA`, `c+108 gsA`, `c+107 rzA`, `c+61 Cr`, `c+62 Cj`, `c+60 nGc`,
`c+133 psEIc`, `c+99 cZ+1`, `c+100 numRJ+3`, `c+101 lvN`, `c+125 numR`, `c+1 numJ`, `c+50 RCL`, `c+51 VOF`. -/
def sr2lnkrtTuAsTD12F (c : ℕ) : List (List (ℕ × Expr)) :=
  [sr2lnkrtTuAsTD12Hv (v (c + 137)) (k 2) (v (c + 25)) (k 0) (k 0) (k 0),
   sr2lnkrtTuAsTD12Hv (v (c + 137) +' k 2) (k 2) (v (c + 25)) (k 0) (k 0) (k 0),
   sr2lnkrtTuAsTD12Hv (v (c + 137) +' k 4) (k 2) (v (c + 25)) (k 0) (k 0) (k 0),
   sr2lnkrtTuAsTD12Hv (v (c + 137) +' k 6) (k 2) (v (c + 25)) (k 0) (k 0) (k 0),
   sr2lnkrtTuAsTD12Hv (v (c + 137) +' k 8) (k 2) (v (c + 25)) (k 0) (k 0) (k 0),
   sr2lnkrtTuAsTD12Hv (v (c + 137) +' k 10) (k 2) (v (c + 25)) (k 0) (k 0) (k 0),
   sr2lnkrtTuAsTD12Hv (v (c + 138)) (v (c + 27) +' k 1) (v (c + 25)) (k 0) (k 0) (k 0),
   sr2lnkrtTuAsTD12Hv (v (c + 139)) (v (c + 26)) (v (c + 25)) (v (c + 54)) (v (c + 26)) (k 1),
   sr2lnkrtTuAsTD12Pk (v (c + 140)) (v (c + 26) +' k 1) (v (c + 25)) (v (c + 61)) (v (c + 139)),
   sr2lnkrtTuAsTD12Pk (v (c + 141)) (v (c + 26) +' k 1) (v (c + 25)) (v (c + 61)) (v (c + 62)),
   sr2lnkrtTuAsTD12Hv (v (c + 142)) (v (c + 133)) (v (c + 25)) (v (c + 137)) (k 1) (k 1),
   sr2lnkrtTuAsTD12Hv (v (c + 143)) (v (c + 133)) (v (c + 25)) (v (c + 137)) (k 1) (k 1),
   sr2lnkrtTuAsTD12Hv (v (c + 144)) (v (c + 125) +' k 2) (v (c + 25)) (v (c + 137) +' k 10) (k 1) (v (c + 125) +' k 2),
   sr2lnkrtTuAsTD12Hv (v (c + 145)) (v (c + 146)) (v (c + 25)) (v (c + 137) +' k 8) (k 1) (v (c + 1) +' k 1),
   sr2lnkrtTuAsTD12Hv (v (c + 147)) (v (c + 99)) (v (c + 25)) (v (c + 137) +' k 2) (k 1) (k 1),
   sr2lnkrtTuAsTD12Hv (v (c + 148)) (v (c + 100)) (v (c + 25)) (v (c + 137) +' k 4) (k 1) (k 1),
   sr2lnkrtTuAsTD12Hv (v (c + 149)) (v (c + 101)) (v (c + 25)) (v (c + 137) +' k 6) (k 1) (k 1),
   sr2lnkrtTuAsTD12Hv (v (c + 150)) (v (c + 60) *' v (c + 26)) (v (c + 25)) (v (c + 54)) (v (c + 26)) (v (c + 60)),
   sr2lnkrtTuAsTD12Hv (v (c + 152)) (k 8 *' v (c + 26)) (v (c + 25)) (v (c + 54)) (v (c + 26)) (k 8),
   sr2lnkrtTuAsTD12Raw (v (c + 153)) (k 4 *' v (c + 151)) (v (c + 25))
     (v (c + 140)) (v (c + 26)) (v (c + 35)) (v (c + 139)) (v (c + 12)) (v (c + 51)) (v (c + 50)) (v (c + 147)),
   sr2lnkrtTuAsTD12Hv (v (c + 102)) (v (c + 27)) (v (c + 25)) (v (c + 138)) (v (c + 27)) (k 1),
   sr2lnkrtTuAsTD12Hv (v (c + 103)) (v (c + 27)) (v (c + 25)) (v (c + 138)) (v (c + 27)) (k 1),
   sr2lnkrtTuAsTD12Hv (v (c + 104)) (v (c + 27)) (v (c + 25)) (v (c + 138)) (v (c + 27)) (k 1),
   sr2lnkrtTuAsTD12Hv (v (c + 105)) (v (c + 27)) (v (c + 25)) (v (c + 138)) (v (c + 27)) (k 1),
   sr2lnkrtTuAsTD12Nil (v (c + 155)) (k 14) (v (c + 25)),
   sr2lnkrtTuAsTD12Nil (v (c + 106)) (k 8 *' v (c + 27)) (v (c + 155)),
   -- L2 (26..30)
   sr2lnkrtTuAsTD12Nil (v (c + 158)) (k 5) (v (c + 25)),
   sr2lnkrtTuAsTD12Nil (v (c + 159)) (k 9 *' v (c + 27)) (v (c + 158)),
   sr2lnkrtTuAsTD12Nil (v (c + 160)) (k 4) (v (c + 25)),
   sr2lnkrtTuAsTD12Nil (v (c + 108)) (v (c + 27)) (v (c + 160)),
   sr2lnkrtTuAsTD12Nil (v (c + 107)) (v (c + 12) *' v (c + 27) +' k 1) (v (c + 25)),
   -- 31: sort `[nE, 8, srA, ws]` (fields 0..3); 32: scatter `[rz.A, nE, hdGs.A, PB]`
   [(0, v (c + 27)), (1, k 8), (2, v (c + 106)), (3, v (c + 157))],
   sr2lnkrtTuAsTD12Nil (v (c + 107)) (v (c + 27)) (v (c + 160))]

/-- **The set block** (stages `0..32`, constants at `K + 16 i + f`). -/
def sr2lnkrtTuAsTD12Sets (c K : ℕ) : List (ℕ × Expr) := sr2lnkrtTuAsTD12Flat K 0 (sr2lnkrtTuAsTD12F c)

theorem sr2lnkrtTuAsTD12_F_len (c : ℕ) : (sr2lnkrtTuAsTD12F c).length = 33 := rfl

set_option maxRecDepth 100000 in
theorem sr2lnkrtTuAsTD12_cost (c K : ℕ) : sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTD12Sets c K) ≤ 1500 := by
  simp [sr2lnkrtTuAsTD12Sets, sr2lnkrtTuAsTD12Flat, sr2lnkrtTuAsTD12Stg, sr2lnkrtTuAsTD12F, sr2lnkrtTuAsTD12Hv,
    sr2lnkrtTuAsTD12Nil, sr2lnkrtTuAsTD12Pk, sr2lnkrtTuAsTD12Raw, sr2lnkrtTuAsTDPCost, Expr.cost]


set_option maxRecDepth 100000 in
theorem sr2lnkrtTuAsTD12_vars_lt (c : ℕ) : ∀ fs ∈ sr2lnkrtTuAsTD12F c, ∀ p ∈ fs, ∀ x ∈ sr2lnkrtTuAsTDPVars p.2,
    x < c + 170 := by
  simp only [sr2lnkrtTuAsTD12F, sr2lnkrtTuAsTD12Hv, sr2lnkrtTuAsTD12Nil, sr2lnkrtTuAsTD12Pk, sr2lnkrtTuAsTD12Raw,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, sr2lnkrtTuAsTDPVars, List.mem_append,
    List.mem_singleton, List.append_nil, forall_const]
  simp only [false_implies, implies_true, and_true, true_and, false_or, forall_eq, Nat.add_lt_add_iff_left, Nat.reduceLT]

set_option maxRecDepth 100000 in
theorem sr2lnkrtTuAsTD12_fnd (c : ℕ) : ∀ fs ∈ sr2lnkrtTuAsTD12F c, (fs.map Prod.fst).Nodup ∧ ∀ f ∈ fs.map Prod.fst, f < 16 := by
  intro fs hfs
  simp only [sr2lnkrtTuAsTD12F, List.mem_cons, List.not_mem_nil, or_false] at hfs
  rcases hfs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (try simp only [sr2lnkrtTuAsTD12Hv, sr2lnkrtTuAsTD12Nil, sr2lnkrtTuAsTD12Pk, sr2lnkrtTuAsTD12Raw, List.map_cons, List.map_nil]) <;> decide


theorem sr2lnkrtTuAsTD12_Flat_bounds (K : ℕ) :
    ∀ (L : List (List (ℕ × Expr))) (i : ℕ), (∀ fs ∈ L, ∀ p ∈ fs, p.1 < 16) →
      ∀ p ∈ sr2lnkrtTuAsTD12Flat K i L, K + 16 * i ≤ p.1 ∧ p.1 < K + 16 * (i + L.length)
  | [], i, _, p, hp => by simp [sr2lnkrtTuAsTD12Flat] at hp
  | fs :: l, i, hf, p, hp => by
    simp only [sr2lnkrtTuAsTD12Flat, List.mem_append, sr2lnkrtTuAsTD12Stg, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | hp
    · have := hf fs (by simp) q hq
      simp only [List.length_cons]
      constructor <;> omega
    · have := sr2lnkrtTuAsTD12_Flat_bounds K l (i + 1) (fun fs' h => hf fs' (by simp [h])) p hp
      simp only [List.length_cons]
      constructor <;> omega

theorem sr2lnkrtTuAsTD12_Flat_nodup (K : ℕ) :
    ∀ (L : List (List (ℕ × Expr))) (i : ℕ), (∀ fs ∈ L, (fs.map Prod.fst).Nodup ∧ ∀ f ∈ fs.map Prod.fst, f < 16) →
      ((sr2lnkrtTuAsTD12Flat K i L).map Prod.fst).Nodup
  | [], i, _ => by simp [sr2lnkrtTuAsTD12Flat]
  | fs :: l, i, hf => by
    have hl := sr2lnkrtTuAsTD12_Flat_nodup K l (i + 1) (fun fs' h => hf fs' (by simp [h]))
    have hb := sr2lnkrtTuAsTD12_Flat_bounds K l (i + 1) (fun fs' h p hp => (hf fs' (by simp [h])).2 p.1 (List.mem_map_of_mem hp))
    obtain ⟨hn, hlt⟩ := hf fs (by simp)
    simp only [sr2lnkrtTuAsTD12Flat, List.map_append, sr2lnkrtTuAsTD12Stg, List.map_map]
    rw [List.nodup_append]
    refine ⟨?_, hl, ?_⟩
    · have : (Function.comp (fun p : ℕ × Expr => p.1) (fun p : ℕ × Expr => (K + 16 * i + p.1, p.2))) =
          (fun a => K + 16 * i + a) ∘ Prod.fst := rfl
      rw [this, ← List.map_map]
      exact hn.map (fun a b h => by omega)
    · intro a ha b hb' hab
      simp only [List.mem_map, Function.comp] at ha
      obtain ⟨q, hq, rfl⟩ := ha
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb'
      have h1 := hlt q.1 (List.mem_map_of_mem hq)
      have h2 := (hb r hr).1
      omega

theorem sr2lnkrtTuAsTD12_Flat_mem (K : ℕ) :
    ∀ (L : List (List (ℕ × Expr))) (i j : ℕ) (hj : j < L.length), ∀ p ∈ L[j],
      (K + 16 * (i + j) + p.1, p.2) ∈ sr2lnkrtTuAsTD12Flat K i L
  | [], i, j, hj, p, hp => by simp at hj
  | fs :: l, i, 0, hj, p, hp => by
    simp only [sr2lnkrtTuAsTD12Flat, List.mem_append, sr2lnkrtTuAsTD12Stg, List.mem_map]
    exact Or.inl ⟨p, by simpa using hp, by simp⟩
  | fs :: l, i, j + 1, hj, p, hp => by
    simp only [sr2lnkrtTuAsTD12Flat, List.mem_append]
    refine Or.inr ?_
    have := sr2lnkrtTuAsTD12_Flat_mem K l (i + 1) j (by simpa using hj) p (by simpa using hp)
    rwa [show i + 1 + j = i + (j + 1) by omega] at this

theorem sr2lnkrtTuAsTD12_Flat_expr (K : ℕ) :
    ∀ (L : List (List (ℕ × Expr))) (i : ℕ), ∀ p ∈ sr2lnkrtTuAsTD12Flat K i L, ∃ fs ∈ L, ∃ q ∈ fs, q.2 = p.2
  | [], i, p, hp => by simp [sr2lnkrtTuAsTD12Flat] at hp
  | fs :: l, i, p, hp => by
    simp only [sr2lnkrtTuAsTD12Flat, List.mem_append, sr2lnkrtTuAsTD12Stg, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | hp
    · exact ⟨fs, by simp, q, hq, rfl⟩
    · obtain ⟨fs', h1, q, hq, h2⟩ := sr2lnkrtTuAsTD12_Flat_expr K l (i + 1) p hp
      exact ⟨fs', by simp [h1], q, hq, h2⟩

/-- **The set block, run.** Post: every field local of every stage holds the value of its right-hand side in the INITIAL state; locals outside
`[K, K + 16*33)` unchanged. -/
theorem sr2lnkrtTuAsTD12_block {lim : Limits} {P : Program} {d : ℕ} {μ loc : ℕ → ℤ} (c K : ℕ) (hK : c + 170 ≤ K)
    (hS : ∀ fs ∈ sr2lnkrtTuAsTD12F c, ∀ p ∈ fs, p.2.Safe lim ⟨loc, μ⟩) (Q : State → Prop)
    (hQ : ∀ loc' : ℕ → ℤ,
      (∀ j (hj : j < 33), ∀ p ∈ (sr2lnkrtTuAsTD12F c)[j]'(by simpa [sr2lnkrtTuAsTD12_F_len] using hj),
        loc' (K + 16 * j + p.1) = p.2.val ⟨loc, μ⟩) →
      (∀ x, (x < K ∨ K + 16 * 33 ≤ x) → loc' x = loc x) → Q ⟨loc', μ⟩) :
    Ends lim P d (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTD12Sets c K)) ⟨loc, μ⟩
      (sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTD12Sets c K)) Q := by
  have hb := sr2lnkrtTuAsTD12_Flat_bounds K (sr2lnkrtTuAsTD12F c) 0
    (fun fs h p hp => (sr2lnkrtTuAsTD12_fnd c fs h).2 p.1 (List.mem_map_of_mem hp))
  refine sr2lnkrtTuAsTD12_sets _ loc Q (sr2lnkrtTuAsTD12_Flat_nodup K _ 0 (sr2lnkrtTuAsTD12_fnd c)) ?_ ?_ ?_
  · intro p hp x hx hxm
    obtain ⟨q, hq, hqx⟩ := List.mem_map.1 hxm
    have h1 := (hb q hq).1
    obtain ⟨fs, hfs, r, hr, he⟩ := sr2lnkrtTuAsTD12_Flat_expr K _ 0 p hp
    have h2 := sr2lnkrtTuAsTD12_vars_lt c fs hfs r hr x (by rw [he]; exact hx)
    omega
  · intro p hp
    obtain ⟨fs, hfs, r, hr, he⟩ := sr2lnkrtTuAsTD12_Flat_expr K _ 0 p hp
    rw [← he]; exact hS fs hfs r hr
  · intro loc' h1 h2
    refine hQ loc' (fun j hj p hp => ?_) (fun x hx => h2 x (fun hm => ?_))
    · have := sr2lnkrtTuAsTD12_Flat_mem K (sr2lnkrtTuAsTD12F c) 0 j (by simpa [sr2lnkrtTuAsTD12_F_len] using hj) p hp
      have h := h1 _ this
      simpa [Nat.zero_add] using h
    · obtain ⟨q, hq, hqx⟩ := List.mem_map.1 hm
      have := hb q hq
      simp only [sr2lnkrtTuAsTD12_F_len] at this
      omega




theorem sr2lnkrtTuAsTD12_HW_lt {c jFR jPOOL K : ℕ} (hc : c + 125 < K) (h1 : jFR < K) (h2 : jPOOL < K) (s : ℕ)
    (hs : s < 99) : sr2lnkrtTuAsTD8HW c jFR jPOOL s < K := by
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

/-- The header facts survive the set block (every header local is below `K`). -/
theorem sr2lnkrtTuAsTD12_hdr_frame {c jFR jPOOL K : ℕ} {loc loc' : ℕ → ℤ} {h : Sr2lnkrtTuHv} (hc : c + 125 < K)
    (h1 : jFR < K) (h2 : jPOOL < K) (hh : Sr2lnkrtTuAsTD8Hdr c jFR jPOOL loc h)
    (hf : ∀ x, x < K → loc' x = loc x) : Sr2lnkrtTuAsTD8Hdr c jFR jPOOL loc' h := by
  intro s h3 hs
  rw [hf _ (sr2lnkrtTuAsTD12_HW_lt hc h1 h2 s (by simpa [sr2lnkrtTuLayK] using hs))]
  exact hh s h3 hs

section pre
variable {numR numJ nPv : ℕ}

/-- **Pre-state facts** (source locals of the set block = placement `pl` fields; the consumer gets them from the TD6a/TD7a posts + NU5 ties). -/
structure Sr2lnkrtTuAsTD12Pre (c : ℕ) (loc : ℕ → ℤ) (h : Sr2lnkrtTuHv) (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) : Prop where
  b0 : loc (c + 25) = B0
  nT : loc (c + 26) = h.nT
  nE : loc (c + 27) = pl.nE
  nI : loc (c + 12) = pl.nI
  nLm : pl.nLm = pl.nI
  ow : loc (c + 35) = pl.OWa
  idl : loc (c + 54) = pl.ID
  e0 : loc (c + 137) = pl.psEI.A
  aPH : pl.psPH.A = pl.psEI.A + 2
  aLO : pl.psLO.A = pl.psEI.A + 4
  aLV : pl.psLV.A = pl.psEI.A + 6
  aST : pl.psST.A = pl.psEI.A + 8
  aOX : pl.psOX.A = pl.psEI.A + 10
  idA : loc (c + 138) = pl.psID.A
  nlA : loc (c + 139) = pl.nlA
  ibA : loc (c + 140) = pl.ibA
  sbA : loc (c + 141) = pl.sbA
  eiA : loc (c + 142) = pl.ei.A
  edA : loc (c + 143) = pl.ed.A
  oxA : loc (c + 144) = pl.ox.A
  stA : loc (c + 145) = pl.st.A
  stLen : loc (c + 146) = (pl.st.nJ + 1) * pl.psST.c
  phA : loc (c + 147) = pl.ph.A
  loA : loc (c + 148) = pl.lo.A
  lvA : loc (c + 149) = pl.lv'.A
  sigA : loc (c + 150) = pl.sig.A
  fiib : loc (c + 151) = sr2lnkrtTuFiIB pl.lab h.nT
  ttA : loc (c + 152) = pl.tt.A
  itmA : loc (c + 153) = pl.itm.A
  egA : loc (c + 102) = pl.eg.A
  erA : loc (c + 103) = pl.er.A
  enA : loc (c + 104) = pl.en.A
  ecA : loc (c + 105) = pl.ec.A
  hdSrA : loc (c + 155) = pl.hdSr.A
  srA : loc (c + 106) = pl.srA
  ws : loc (c + 157) = pl.ws
  hdEtA : loc (c + 158) = pl.hdEt.A
  etA : loc (c + 159) = pl.etA
  hdGsA : loc (c + 160) = pl.hdGs.A
  gsA : loc (c + 108) = pl.gsA
  rzA : loc (c + 107) = pl.rz.A
  cr : loc (c + 61) = pl.CRa
  cj : loc (c + 62) = pl.CJa
  nGc : loc (c + 60) = pl.sig.nG
  psEIc : loc (c + 133) = pl.psEI.c
  cZ1 : loc (c + 99) = pl.psPH.c
  lo3 : loc (c + 100) = pl.psLO.c
  lvN : loc (c + 101) = pl.psLV.c
  numR : loc (c + 125) + 1 = pl.ox.nJ
  numJ : loc (c + 1) = pl.st.nJ
  vof : loc (c + 51) = pl.itm.VOF
  rcl : loc (c + 50) = pl.itm.RCL
  itmPH : pl.itm.PH = pl.ph.A
  itmHv : pl.itm.hv = [pl.ibA, h.nT, pl.OWa, pl.nlA, pl.nI, pl.itm.VOF, pl.itm.RCL, pl.itm.PH]
  hdSrLen : pl.hdSrL.length = 14



set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem sr2lnkrtTuAsTD12_ok_L1 {c K jPB PB : ℕ} {loc loc' μ : ℕ → ℤ} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {B0 : ℕ}
    {pl : Sr2lnkrtTuTLPl numR numJ nPv}
    (hpost : ∀ j (hj : j < 33), ∀ p ∈ (sr2lnkrtTuAsTD12F c)[j]'(by simpa [sr2lnkrtTuAsTD12_F_len] using hj),
        loc' (K + 16 * j + p.1) = p.2.val ⟨loc, μ⟩)
    (hz : h.nT = z.nT) (hPB : loc' jPB = PB) (hpre : Sr2lnkrtTuAsTD12Pre c loc h B0 pl) :
    sr2lnkrtTuAsTD11Ok jPB K PB loc' h (sr2lnkrtTuTLL1 h z B0 pl) (sr2lnkrtTuAsTD11KdL1 h pl) 0 := by
  refine sr2lnkrtTuAsTD11_ok_of _ _ 0 rfl (sr2lnkrtTuAsTD11_L1_hv h z B0 pl) ?_
  intro j hj
  have hj' : j < 26 := hj
  have hp := hpost j (by omega)
  obtain ⟨b0, nT, nE, nI, nLm, ow, idl, e0, aPH, aLO, aLV, aST, aOX, idA, nlA, ibA, sbA, eiA, edA, oxA, stA, stLen, phA, loA,
    lvA, sigA, fiib, ttA, itmA, egA, erA, enA, ecA, hdSrA, srA, ws, hdEtA, etA, hdGsA, gsA, rzA, cr, cj, nGc, psEIc, cZ1, lo3,
    lvN, numR', numJ', vof, rcl, itmPH, itmHv, hdSrLen⟩ := hpre
  interval_cases j
  all_goals
    simp only [sr2lnkrtTuAsTD12F, List.getElem_cons_succ, List.getElem_cons_zero, sr2lnkrtTuAsTD12Hv, sr2lnkrtTuAsTD12Nil,
      sr2lnkrtTuAsTD12Pk, sr2lnkrtTuAsTD12Raw, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Expr.val, Op.eval, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.zero_add, Nat.mul_zero,
      Nat.add_zero, Nat.reduceMul, Nat.reduceAdd] at hp
    simp only [sr2lnkrtTuTLL1, sr2lnkrtTuAsTD11KdL1, List.getElem_cons_succ, List.getElem_cons_zero, sr2lnkrtTuAsTD11Facts,
      sr2lnkrtTuAsTLRps, sr2lnkrtTuAsTLRnl, sr2lnkrtTuAsTLRpk, sr2lnkrtTuAsTLRcp, sr2lnkrtTuAsTLRcz, sr2lnkrtTuAsTLRst,
      sr2lnkrtTuAsTLRsig, sr2lnkrtTuAsTLRtt, sr2lnkrtTuAsTLRitm, sr2lnkrtTuAsTLRed, sr2lnkrtTuAsTLRhd, sr2lnkrtTuAsTLRsr,
      sr2lnkrtTuAsTD11L, aPH, aLO, aLV, aST, aOX, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd]
    (try constructorm* _ ∧ _) <;> first | omega | skip
  all_goals
    first
    | (simp only [nGc, nT] at hp; omega)
    | (rw [itmHv]; intro j hj; simp only [List.length_cons, List.length_nil] at hj
       interval_cases j <;> simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd, Nat.cast_add] <;> omega)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem sr2lnkrtTuAsTD12_ok_L2 {c K jPB PB : ℕ} {loc loc' μ : ℕ → ℤ} {h : Sr2lnkrtTuHv} {B0 : ℕ}
    {pl : Sr2lnkrtTuTLPl numR numJ nPv}
    (hpost : ∀ j (hj : j < 33), ∀ p ∈ (sr2lnkrtTuAsTD12F c)[j]'(by simpa [sr2lnkrtTuAsTD12_F_len] using hj),
        loc' (K + 16 * j + p.1) = p.2.val ⟨loc, μ⟩)
    (hPB : loc' jPB = PB) (hpre : Sr2lnkrtTuAsTD12Pre c loc h B0 pl) :
    sr2lnkrtTuAsTD11Ok jPB K PB loc' h (sr2lnkrtTuTLL2 B0 pl) sr2lnkrtTuAsTD11KdL2 26 := by
  refine sr2lnkrtTuAsTD11_ok_of _ _ 26 rfl (sr2lnkrtTuAsTD11_L2_hv B0 pl) ?_
  intro j hj
  have hj' : j < 5 := hj
  have hp := hpost (26 + j) (by omega)
  obtain ⟨b0, nT, nE, nI, nLm, ow, idl, e0, aPH, aLO, aLV, aST, aOX, idA, nlA, ibA, sbA, eiA, edA, oxA, stA, stLen, phA, loA,
    lvA, sigA, fiib, ttA, itmA, egA, erA, enA, ecA, hdSrA, srA, ws, hdEtA, etA, hdGsA, gsA, rzA, cr, cj, nGc, psEIc, cZ1, lo3,
    lvN, numR', numJ', vof, rcl, itmPH, itmHv, hdSrLen⟩ := hpre
  interval_cases j
  all_goals
    simp only [sr2lnkrtTuAsTD12F, List.getElem_cons_succ, List.getElem_cons_zero, sr2lnkrtTuAsTD12Hv, sr2lnkrtTuAsTD12Nil,
      sr2lnkrtTuAsTD12Pk, sr2lnkrtTuAsTD12Raw, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Expr.val, Op.eval, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.zero_add, Nat.mul_zero,
      Nat.add_zero, Nat.reduceMul, Nat.reduceAdd] at hp
    simp only [sr2lnkrtTuTLL2, sr2lnkrtTuAsTD11KdL2, List.getElem_cons_succ, List.getElem_cons_zero, sr2lnkrtTuAsTD11Facts,
      sr2lnkrtTuAsTLRhd, sr2lnkrtTuAsTLRet, sr2lnkrtTuAsTLRgs, sr2lnkrtTuAsTLRrz, sr2lnkrtTuAsTLHdEt, sr2lnkrtTuAsTLHdGs,
      sr2lnkrtTuAsTD11L, nLm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, List.length_cons,
      List.length_nil, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd]
    (try simp only [nI, nE] at hp)
    (try constructorm* _ ∧ _) <;> omega

/-- Index list of the sort call. -/
def sr2lnkrtTuAsTD12JS (K : ℕ) : List ℕ :=
  [sr2lnkrtTuAsTD11L K 31 0, sr2lnkrtTuAsTD11L K 31 1, sr2lnkrtTuAsTD11L K 31 2, sr2lnkrtTuAsTD11L K 31 3]

/-- Index list of the scatter call (stage 32, kind `nil`). -/
def sr2lnkrtTuAsTD12JG (c jFR jPOOL jPB K : ℕ) : List ℕ := sr2lnkrtTuAsTD11Jk c jFR jPOOL jPB K 32 .nil

set_option maxRecDepth 100000 in
theorem sr2lnkrtTuAsTD12_sortG {c K jPB PB : ℕ} {loc loc' μ : ℕ → ℤ} {h : Sr2lnkrtTuHv} {B0 : ℕ}
    {pl : Sr2lnkrtTuTLPl numR numJ nPv}
    (hpost : ∀ j (hj : j < 33), ∀ p ∈ (sr2lnkrtTuAsTD12F c)[j]'(by simpa [sr2lnkrtTuAsTD12_F_len] using hj),
        loc' (K + 16 * j + p.1) = p.2.val ⟨loc, μ⟩)
    (hPB : loc' jPB = PB) (hpre : Sr2lnkrtTuAsTD12Pre c loc h B0 pl) (jFR jPOOL : ℕ) :
    Sr2lnkrtTuAsTDLocs loc' (sr2lnkrtTuAsTD12JS K) [(pl.nE : ℤ), (8 : ℤ), (pl.srA : ℤ), (pl.ws : ℤ)] ∧
    Sr2lnkrtTuAsTDLocs loc' (sr2lnkrtTuAsTD12JG c jFR jPOOL jPB K) (sr2lake3sStArgs pl.rz.A pl.nE pl.hdGs.A PB []) := by
  have h31 := hpost 31 (by norm_num)
  have h32 := hpost 32 (by norm_num)
  obtain ⟨b0, nT, nE, nI, nLm, ow, idl, e0, aPH, aLO, aLV, aST, aOX, idA, nlA, ibA, sbA, eiA, edA, oxA, stA, stLen, phA, loA,
    lvA, sigA, fiib, ttA, itmA, egA, erA, enA, ecA, hdSrA, srA, ws, hdEtA, etA, hdGsA, gsA, rzA, cr, cj, nGc, psEIc, cZ1, lo3,
    lvN, numR', numJ', vof, rcl, itmPH, itmHv, hdSrLen⟩ := hpre
  simp only [sr2lnkrtTuAsTD12F, List.getElem_cons_succ, List.getElem_cons_zero, sr2lnkrtTuAsTD12Hv, sr2lnkrtTuAsTD12Nil,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Expr.val, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd] at h31 h32
  constructor
  · simp only [Sr2lnkrtTuAsTDLocs, sr2lnkrtTuAsTD12JS, sr2lnkrtTuAsTD11L, List.map_cons, List.map_nil]
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.add_zero] at *
    refine congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl))) <;> omega
  · simp only [Sr2lnkrtTuAsTDLocs, sr2lnkrtTuAsTD12JG, sr2lnkrtTuAsTD11Jk, sr2lnkrtTuAsTD11L, sr2lake3sStArgs, List.map_cons,
      List.map_nil, List.append_nil]
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.add_zero] at *
    refine congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl))) <;> omega


/-- The conclusions of the set block: exactly the `hl1 hS hS0 hl2 hG hG0` hypotheses of `sr2lnkrtTuAsGYTail_ok`. -/
def Sr2lnkrtTuAsTD12Out (c jFR jPOOL jPB K PB : ℕ) (loc' : ℕ → ℤ) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (B0 : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) : Prop :=
  Sr2lnkrtTuAsGYLocs PB loc' (sr2lnkrtTuTLL1 h z B0 pl)
      (sr2lnkrtTuAsTD11J c jFR jPOOL jPB K (sr2lnkrtTuAsTD11KdL1 h pl) 0) ∧
    Sr2lnkrtTuAsTDLocs loc' (sr2lnkrtTuAsTD12JS K) [(pl.nE : ℤ), (8 : ℤ), (pl.srA : ℤ), (pl.ws : ℤ)] ∧ 0 ∉ sr2lnkrtTuAsTD12JS K ∧
    Sr2lnkrtTuAsGYLocs PB loc' (sr2lnkrtTuTLL2 B0 pl) (sr2lnkrtTuAsTD11J c jFR jPOOL jPB K sr2lnkrtTuAsTD11KdL2 26) ∧
    Sr2lnkrtTuAsTDLocs loc' (sr2lnkrtTuAsTD12JG c jFR jPOOL jPB K) (sr2lake3sStArgs pl.rz.A pl.nE pl.hdGs.A PB []) ∧
    0 ∉ sr2lnkrtTuAsTD12JG c jFR jPOOL jPB K

theorem sr2lnkrtTuAsTD12_out {c K jFR jPOOL jPB PB : ℕ} {loc loc' μ : ℕ → ℤ} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {B0 : ℕ}
    {pl : Sr2lnkrtTuTLPl numR numJ nPv}
    (hc : c ≠ 0) (h1 : jFR ≠ 0) (h2 : jPOOL ≠ 0) (hP : jPB ≠ 0) (hK : K ≠ 0)
    (hh : Sr2lnkrtTuAsTD8Hdr c jFR jPOOL loc' h)
    (hpost : ∀ j (hj : j < 33), ∀ p ∈ (sr2lnkrtTuAsTD12F c)[j]'(by simpa [sr2lnkrtTuAsTD12_F_len] using hj),
        loc' (K + 16 * j + p.1) = p.2.val ⟨loc, μ⟩)
    (hz : h.nT = z.nT) (hPB : loc' jPB = PB) (hpre : Sr2lnkrtTuAsTD12Pre c loc h B0 pl) :
    Sr2lnkrtTuAsTD12Out c jFR jPOOL jPB K PB loc' h z B0 pl := by
  have o1 := sr2lnkrtTuAsTD12_ok_L1 (z := z) hpost hz hPB hpre
  have o2 := sr2lnkrtTuAsTD12_ok_L2 hpost hPB hpre
  have sg := sr2lnkrtTuAsTD12_sortG hpost hPB hpre jFR jPOOL
  refine ⟨sr2lnkrtTuAsTD11_gy hc h1 h2 hP hK hh _ _ 0 o1, sg.1, ?_, sr2lnkrtTuAsTD11_gy hc h1 h2 hP hK hh _ _ 26 o2, sg.2,
    sr2lnkrtTuAsTD11Jk_ne hc h1 h2 hP hK 32 .nil⟩
  simp only [sr2lnkrtTuAsTD12JS, sr2lnkrtTuAsTD11L, List.mem_cons, List.not_mem_nil, or_false, not_or]
  omega



end pre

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
# Nested kind RAM, wTups package: prologue, `Pre` from the TD6a/TD7a posts (`ModSr2LayNestedKindRamTuAsTD13a`)

Prefix `sr2lnkrtTuAsTD13`. Agent TD13, 2026-12-24.

## Content
* `Sr2lnkrtTuAsTD13Ideal c q u B0 OW` : the ideal valuation (c+25 = B0, c+35 = OW, own locals of TD7a = `TDQUTgt`, rest `TDQTTgt`).
  The TIE hypothesis for main is `Sr2lnkrtTuAsTD12Pre c (Ideal ..) h B0 pl` (all `q`/`u` fields = `pl` fields; discharged by `simp [Ideal, Pre]`-unfolding).
* `sr2lnkrtTuAsTD13_pre`: `hT` (c+k = TDQTVals k for k in the tail block dests/inputs), `hU` (TDQU dests), `loc (c+25) = B0`, `loc (c+35) = OW`, Tie => `Pre c loc h B0 pl`.
* `sr2lnkrtTuAsTD13_tail` : TD6a's tail block with the FULL post (`∀ x ∈ dests ++ known, loc' x = TDQTTgt c q x`) (TD6a's own post omits the temps).
* `sr2lnkrtTuAsTD13_second` : same for TD7a.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

/-- Offsets of the locals the set block reads (`Pre`). -/
def sr2lnkrtTuAsTD13PreKeys : List ℕ :=
  [25, 26, 27, 12, 35, 54, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 102, 103, 104, 105,
   155, 106, 157, 158, 159, 160, 108, 107, 61, 62, 60, 133, 99, 100, 101, 125, 1, 51, 50]

/-- Offsets of the locals owned by the TD7a block. -/
def sr2lnkrtTuAsTD13UOwn : List ℕ := [102, 103, 104, 105, 106, 107, 108, 151, 152, 153, 155, 157, 158, 159, 160]

/-- Offsets of the tail-block dests and inputs. -/
def sr2lnkrtTuAsTD13TKeys : List ℕ :=
  [1, 5, 6, 9, 12, 26, 27, 37, 50, 51, 53, 54, 162, 125, 126, 127, 128, 129, 130, 131, 132,
   133, 134, 135, 136, 92, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150,
   60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 96, 97, 98, 99, 100, 101]

def sr2lnkrtTuAsTD13Ideal (c : ℕ) (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) (B0 OW : ℕ) : ℕ → ℤ := fun x =>
  if x = c + 25 then (B0 : ℤ) else if x = c + 35 then (OW : ℤ)
  else if ∃ k ∈ sr2lnkrtTuAsTD13UOwn, x = c + k then sr2lnkrtTuAsTDQUTgt c u x
  else sr2lnkrtTuAsTDQTTgt c q x

section
variable {numR numJ nPv : ℕ}

theorem sr2lnkrtTuAsTD13_preCongr {c : ℕ} {loc loc' : ℕ → ℤ} {h : Sr2lnkrtTuHv} {B0 : ℕ} {pl : Sr2lnkrtTuTLPl numR numJ nPv}
    (hloc : ∀ k ∈ sr2lnkrtTuAsTD13PreKeys, loc (c + k) = loc' (c + k)) (hp : Sr2lnkrtTuAsTD12Pre c loc' h B0 pl) :
    Sr2lnkrtTuAsTD12Pre c loc h B0 pl := by
  have e : ∀ k, k ∈ sr2lnkrtTuAsTD13PreKeys → loc (c + k) = loc' (c + k) := hloc
  obtain ⟨b0, nT, nE, nI, nLm, ow, idl, e0, aPH, aLO, aLV, aST, aOX, idA, nlA, ibA, sbA, eiA, edA, oxA, stA, stLen, phA, loA, lvA,
    sigA, fiib, ttA, itmA, egA, erA, enA, ecA, hdSrA, srA, ws, hdEtA, etA, hdGsA, gsA, rzA, cr, cj, nGc, psEIc, cZ1, lo3, lvN,
    numR', numJ', vof, rcl, itmPH, itmHv, hdSrLen⟩ := hp
  refine ⟨?_, ?_, ?_, ?_, nLm, ?_, ?_, ?_, aPH, aLO, aLV, aST, aOX, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, itmPH, itmHv, hdSrLen⟩ <;>
  first
  | (rw [e _ (by simp [sr2lnkrtTuAsTD13PreKeys])]; assumption)
  | (rw [e _ (by simp [sr2lnkrtTuAsTD13PreKeys])]; omega)
end


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- TD6a's tail block with the full post: every dest/input local equals `TDQTTgt`; others outside `c+60..c+150` unchanged. -/
theorem sr2lnkrtTuAsTD13_tail {lim : Limits} {P : Program} {d : ℕ} {μ loc : ℕ → ℤ} (c : ℕ)
    (q : Sr2lnkrtTuAsTDQTIn)
    (hw : (q.sigA : ℤ) ≤ lim.word) (hw1 : ((q.EO + q.numR : ℕ) : ℤ) ≤ lim.word)
    (hw2 : ((q.LO + q.numRJ : ℕ) : ℤ) ≤ lim.word) (hwD : (q.DD : ℤ) ≤ lim.word)
    (hnG : (q.nGc : ℤ) ≤ lim.word) (hW3 : ((3 * q.Wc : ℕ) : ℤ) ≤ lim.word)
    (hnI : (q.numJ : ℤ) + 1 ≤ lim.word) (hs1 : q.EO + q.numR < lim.space) (hs2 : q.LO + q.numRJ < lim.space)
    (hm1 : μ (q.EO + q.numR) = q.psEIc) (hm2 : μ (q.LO + q.numRJ) = q.lvN)
    (hin : ∀ k ∈ [1, 5, 6, 9, 12, 26, 27, 37, 50, 51, 53, 54, 162, 125, 126, 127, 128, 129, 130, 131, 132],
      loc (c + k) = sr2lnkrtTuAsTDQTVals q k)
    {Q : State → Prop}
    (hQ : ∀ loc' : ℕ → ℤ,
      (∀ x ∈ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c, loc' x = sr2lnkrtTuAsTDQTTgt c q x) →
      (∀ i, i ∉ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst → loc' i = loc i) → Q ⟨loc', μ⟩) :
    Ends lim P d (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc)) ⟨loc, μ⟩ 500 Q := by
  refine Ends.mono (sr2lnkrtTuAsTD_sets (tgt := sr2lnkrtTuAsTDQTTgt c q) (μ := μ)
    (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc) (sr2lnkrtTuAsTDQTKnown c) loc Q ?_
    (sr2lnkrtTuAsTDQT_ok lim c q μ hw hw1 hw2 hwD hnG hW3 hnI hs1 hs2 hm1 hm2) ?_)
    (sr2lnkrtTuAsTDQT_cost c q.nGc q.Wc) fun _ h => h
  · intro x hx
    simp only [sr2lnkrtTuAsTDQTKnown, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨k, hk, rfl⟩ : ∃ k, k ∈ [1, 5, 6, 9, 12, 26, 27, 37, 50, 51, 53, 54, 162, 125, 126, 127, 128, 129, 130, 131, 132] ∧ x = c + k := by
      rcases hx with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        exact ⟨x - c, by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by omega⟩
    rw [hin k hk, sr2lnkrtTuAsTDQT_key]
  · intro loc' h1 h2
    exact hQ loc' h1 h2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- TD7a's second block with the full post. -/
theorem sr2lnkrtTuAsTD13_second {lim : Limits} {P : Program} {d : ℕ} {μ loc : ℕ → ℤ} (c : ℕ)
    (q : Sr2lnkrtTuAsTDQUIn)
    (hw : ((q.rzA + (q.nI * q.nE + 1) : ℕ) : ℤ) ≤ lim.word) (hnG : (q.nGc : ℤ) ≤ lim.word) (hs : q.ibA + q.nT < lim.space)
    (hwa : ((q.ibA + q.nT : ℕ) : ℤ) ≤ lim.word) (hm : μ (q.ibA + q.nT) = q.FiIB) (hib : q.ibA + q.nT ≤ q.sigA)
    (hin : ∀ k ∈ [6, 12, 26, 27, 66, 92, 140], loc (c + k) = sr2lnkrtTuAsTDQUVals q k)
    {Q : State → Prop}
    (hQ : ∀ loc' : ℕ → ℤ,
      (∀ x ∈ (sr2lnkrtTuAsTDQUSets c q.nGc).map Prod.fst ++ sr2lnkrtTuAsTDQUKnown c, loc' x = sr2lnkrtTuAsTDQUTgt c q x) →
      (∀ x, x ∉ (sr2lnkrtTuAsTDQUSets c q.nGc).map Prod.fst → loc' x = loc x) →
      Q ⟨loc', μ⟩) :
    Ends lim P d (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDQUSets c q.nGc)) ⟨loc, μ⟩ 300 Q := by
  refine Ends.mono (sr2lnkrtTuAsTD_sets (tgt := sr2lnkrtTuAsTDQUTgt c q) (μ := μ)
    (sr2lnkrtTuAsTDQUSets c q.nGc) (sr2lnkrtTuAsTDQUKnown c) loc Q ?_
    (sr2lnkrtTuAsTDQU_ok lim c q μ hw hnG hs hwa hm hib) ?_)
    (sr2lnkrtTuAsTDQU_cost c q.nGc) fun _ h => h
  · intro x hx
    simp only [sr2lnkrtTuAsTDQUKnown, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨k, hk, rfl⟩ : ∃ k, k ∈ [6, 12, 26, 27, 66, 92, 140] ∧ x = c + k := by
      rcases hx with h | h | h | h | h | h | h <;>
        exact ⟨x - c, by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by omega⟩
    rw [hin k hk, sr2lnkrtTuAsTDQU_key]
  · intro loc' h1 h2
    exact hQ loc' h1 h2

section
variable {numR numJ nPv : ℕ}

theorem sr2lnkrtTuAsTD13_mem_T (c k : ℕ) (hk : k ∈ sr2lnkrtTuAsTD13TKeys) (q : Sr2lnkrtTuAsTDQTIn) (nG W : ℕ) :
    c + k ∈ (sr2lnkrtTuAsTDQTSets c nG W).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c :=
  RamLib.relList_mem_of_keys (L := fun c => (sr2lnkrtTuAsTDQTSets c nG W).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c) (L0 := (sr2lnkrtTuAsTDQTSets 0 0 0).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown 0)
    (fun _ => by simp only [sr2lnkrtTuAsTDQTSets, sr2lnkrtTuAsTDQTKnown, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, Nat.zero_add]) (by decide +kernel) hk

theorem sr2lnkrtTuAsTD13_mem_U (c k : ℕ) (hk : k ∈ sr2lnkrtTuAsTD13UOwn) (nG : ℕ) :
    c + k ∈ (sr2lnkrtTuAsTDQUSets c nG).map Prod.fst ++ sr2lnkrtTuAsTDQUKnown c :=
  RamLib.relList_mem_of_keys (L := fun c => (sr2lnkrtTuAsTDQUSets c nG).map Prod.fst ++ sr2lnkrtTuAsTDQUKnown c) (L0 := (sr2lnkrtTuAsTDQUSets 0 0).map Prod.fst ++ sr2lnkrtTuAsTDQUKnown 0)
    (fun _ => by simp only [sr2lnkrtTuAsTDQUSets, sr2lnkrtTuAsTDQUKnown, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, Nat.zero_add]) (by decide +kernel) hk

theorem sr2lnkrtTuAsTD13_keys : ∀ k ∈ sr2lnkrtTuAsTD13PreKeys,
    k = 25 ∨ k = 35 ∨ k ∈ sr2lnkrtTuAsTD13UOwn ∨ k ∈ sr2lnkrtTuAsTD13TKeys := by decide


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
# Nested kind RAM, wTups package: RCL stage with the runtime `Lam` table (`ModSr2LayNestedKindRamTuAsGL2`)

Prefix `sr2lnkrtTuAsGL`. Agent GL. Analogue of `sr2lnkrtTuChB_rtP` / `sr2lnkrtTuChBRclE` / `sr2lnkrtTuChBRcl_meets` (ChB1) with the constant list `Lam`
replaced by the cell function `lamx` and the memory table at header slot `h.ex 37` (rule `sr2lnkrtTuAsTD4b_rt`, constant time 400):
hypotheses `hLS : LB + nTg ≤ space`, `hLK : Keep .. LB nTg` (disjoint from the written region/header), `hLμ : ∀ i < nTg, μ (LB + i) = lamx i`, `hxT : xv τ < nTg`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

/-- **The rt rule** as a `PfQ` rule at the prefix `[x, κ, b, λ]`. -/
theorem sr2lnkrtTuAsGL_rtP {W : ℤ} {S PB D A n H K : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ}
    {mb dv M : ℕ} (hMW : (M : ℤ) ≤ W) {nF : ℕ} (lamx : ℕ → ℕ) {LB nTg : ℕ}
    (hsLB : sr2lnkrtTuSlEx 37 < K) (hvLB : hvf (sr2lnkrtTuSlEx 37) = LB)
    (hLS : LB + nTg ≤ S) (hLK : Sr2lnkrtTuKeep PB D A n H K LB nTg)
    (hLμ : ∀ i < nTg, μ (LB + i) = (lamx i : ℤ))
    {sMX snI MX nI : ℕ} (hsMX : sMX < K) (hsnI : snI < K) (hvMX : hvf sMX = MX) (hvnI : hvf snI = nI)
    (mkx : ℕ → ℕ) (hMXS : MX + nF * nI ≤ S) (hMXK : Sr2lnkrtTuKeep PB D A n H K MX (nF * nI))
    (hMXμ : ∀ i < nF * nI, μ (MX + i) = (mkx i : ℤ)) (hdv : dv ≤ nI)
    (xv κv bv lv : ℕ → ℕ) (hxT : ∀ τ < mb, xv τ < nTg)
    (hbb : ∀ τ < mb, bv τ ≤ 1) (hκF : ∀ τ < mb, κv τ < nF)
    (hxgM : ∀ τ < mb, ∀ f < dv, max LB MX + (κv τ * nI + f) + mkx (κv τ * nI + f) + lamx (xv τ) + xv τ +
      κv τ + f + nI + bv τ + 5 ≤ M) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off (fun τ => [xv τ, κv τ, bv τ, lv τ])
      fun ν τ ρ f env =>
        Sr2lnkrexG W S PB D ν
          (sr2lnkrtTuAsTD4bRtE (3 + sMX) (3 + snI) (8 + K) (4 + K) (9 + K) (7 + K)) env
          (bv τ * mkx (κv τ * nI + f) + (1 - bv τ) * lamx (xv τ)) 400 := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  have hlen : (xs ++ [xv τ, κv τ, bv τ, lv τ]).length = 11 + K := by simp [hxs.1]; omega
  set env : List ℕ := xs ++ [xv τ, κv τ, bv τ, lv τ] with henv
  have hfn : f < nI := lt_of_lt_of_le hf hdv
  have hκn : κv τ * nI + f < nF * nI := by
    have h1 : κv τ + 1 ≤ nF := hκF τ hτ
    have h2 : (κv τ + 1) * nI ≤ nF * nI := Nat.mul_le_mul_right _ h1
    nlinarith
  have hMXk := hMXK.sub (a' := MX + (κv τ * nI + f)) (len' := 1) (by omega) (by omega)
  have hyμ : ν (MX + (κv τ * nI + f)) = (mkx (κv τ * nI + f) : ℤ) := by
    rw [hMXk.eq hk (by omega) (by omega), hMXμ _ hκn]
  have hh1 := fun s (hs : s < K) => (sr2lnkrtTuLvl_hdr hxs hs).app [xv τ, κv τ, bv τ, lv τ]
  have g7 : ∀ k : ℕ, k < 4 → (xs ++ [xv τ, κv τ, bv τ, lv τ]).getD (7 + K + k) 0 =
      [xv τ, κv τ, bv τ, lv τ].getD k 0 := by
    intro k _
    have := sr2lnkrexm_getD_app xs [xv τ, κv τ, bv τ, lv τ] k
    rw [hxs.1] at this; simpa [show 7 + K + k = K + 7 + k by omega] using this
  have vxx : (7 + K) < env.length ∧ env.getD (7 + K) 0 = xv τ := ⟨by omega, by simpa using g7 0 (by omega)⟩
  have vκκ : (8 + K) < env.length ∧ env.getD (8 + K) 0 = κv τ := ⟨by omega, by have := g7 1 (by omega); rw [show 7 + K + 1 = 8 + K by omega] at this; simpa using this⟩
  have vbb : (9 + K) < env.length ∧ env.getD (9 + K) 0 = bv τ := ⟨by omega, by have := g7 2 (by omega); rw [show 7 + K + 2 = 9 + K by omega] at this; simpa using this⟩
  have vff : (4 + K) < env.length ∧ env.getD (4 + K) 0 = f := by
    refine ⟨by omega, ?_⟩
    rw [henv, sr2lnkrexm_getD_left _ (by rw [hxs.1]; omega)]; exact hxs.2.2.2.2.1
  have v1 := hh1 sMX hsMX; have v2 := hh1 snI hsnI
  have vL := hh1 _ hsLB
  rw [hvLB] at vL
  have hLk := hLK.sub (a' := LB + xv τ) (len' := 1) (by have := hxT τ hτ; omega) (by have := hxT τ hτ; omega)
  have hyL : ν (LB + xv τ) = (lamx (xv τ) : ℤ) := by
    rw [hLk.eq hk (by omega) (by omega), hLμ _ (hxT τ hτ)]
  have hSL : LB + xv τ < S := by have := hxT τ hτ; omega
  have houtL : LB + xv τ < PB ∨ PB + D ≤ LB + xv τ := by
    obtain ⟨h3 | h3, h4, h5⟩ := hLk <;> [left; right] <;> omega
  rw [hvMX] at v1; rw [hvnI] at v2
  have hSS : MX + (κv τ * nI + f) < S := by omega
  have hout : MX + (κv τ * nI + f) < PB ∨ PB + D ≤ MX + (κv τ * nI + f) := by
    obtain ⟨h3 | h3, h4, h5⟩ := hMXk <;> [left; right] <;> omega
  exact sr2lnkrtTuAsTD4b_rt (M := M) v1 v2 vκκ vff vbb vxx vL hSS hout hyμ hSL houtL hyL (hbb τ hτ) hMW (hxgM τ hτ f hf)


/-- The RCL body: `rt + PA * row`. -/
def sr2lnkrtTuAsGLRclE (row : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lnkrtTuRcRclE (sr2lnkrtTuAsTD4bRtE (3 + sr2lnkrtTuSlMKT) (3 + sr2lnkrtTuSlnI) (8 + sr2lnkrtTuLayK)
    (4 + sr2lnkrtTuLayK) (9 + sr2lnkrtTuLayK) (7 + sr2lnkrtTuLayK)) (.v (3 + sr2lnkrtTuSlPA)) row

set_option maxHeartbeats 4000000 in
/-- **The RCL stage at the layout.** `hw` is the row rule (`sr2lnkrtTuRwG_rule`, value `rv`). -/
theorem sr2lnkrtTuAsGLRcl_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {H A n offA m dv nb M : ℕ} {μ : ℕ → ℤ} (lamx : ℕ → ℕ) {row : Sr2lnkrexE} {tw : ℕ}
    (rv : ℕ → ℕ → ℕ → ℕ) (off : ℕ → ℕ)
    (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ A ∧ A + n ≤ E) (hHA : H + sr2lnkrtTuLayK ≤ A ∨ A + n ≤ H)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h offA m dv).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsGLRclE row)))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hmono : Monotone off) (h0 : off 0 = 0)
    (hn : n = dv * off m) (hnb : n ≤ nb)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsGLRclE row))) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h offA m dv s : ℕ) : ℤ) ≤ lim.word)
    (hOffμ : ∀ c ≤ m, μ (offA + c) = (off c : ℤ))
    (hOffr : B0 ≤ offA ∧ offA + m < E)
    (hOffH : offA + m < H ∨ H + sr2lnkrtTuLayK ≤ offA) (hOffA : offA + m < A ∨ A + n ≤ offA)
    (hW : ((lim.space + 16 * (2 * nb + m + 8) : ℕ) : ℤ) ≤ lim.word)
    {xv κv bv lv : ℕ → ℕ} (hMW : (M : ℤ) ≤ lim.word)
    (c1 : Sr2lnkrtTuInCol lim.word lim.space PB D A n H sr2lnkrtTuLayK m μ h.Cx xv M)
    (c2 : Sr2lnkrtTuInCol lim.word lim.space PB D A n H sr2lnkrtTuLayK m μ h.Ck κv M)
    (c3 : Sr2lnkrtTuInCol lim.word lim.space PB D A n H sr2lnkrtTuLayK m μ h.Cb bv M)
    (c4 : Sr2lnkrtTuInCol lim.word lim.space PB D A n H sr2lnkrtTuLayK m μ h.Cl lv M)
    {nF : ℕ} (mkt : ℕ → ℕ) (hMTS : h.MKT + nF * h.nI ≤ lim.space)
    (hMTK : Sr2lnkrtTuKeep PB D A n H sr2lnkrtTuLayK h.MKT (nF * h.nI))
    (hMTμ : ∀ i < nF * h.nI, μ (h.MKT + i) = (mkt i : ℤ)) (hdvI : dv ≤ h.nI)
    (hbb : ∀ τ < m, bv τ ≤ 1) (hκF : ∀ τ < m, κv τ < nF)
    (hLS : h.ex 37 + h.nTg ≤ lim.space)
    (hLK : Sr2lnkrtTuKeep PB D A n H sr2lnkrtTuLayK (h.ex 37) h.nTg)
    (hLμ : ∀ i < h.nTg, μ (h.ex 37 + i) = (lamx i : ℤ)) (hxT : ∀ τ < m, xv τ < h.nTg)
    (hxgM : ∀ τ < m, ∀ f < dv, max (h.ex 37) h.MKT + (κv τ * h.nI + f) + mkt (κv τ * h.nI + f) + lamx (xv τ) + xv τ +
      κv τ + f + h.nI + bv τ + 5 ≤ M)
    (hw : Sr2lnkrtTuPfQ PB D A n H sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA m dv) μ m dv off
      (fun τ => [xv τ, κv τ, bv τ, lv τ])
      fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν row env (rv τ ρ f) tw)
    (hmu : ∀ τ ρ f, ((h.PA * rv τ ρ f : ℕ) : ℤ) ≤ lim.word)
    (hsu : ∀ τ ρ f, ((bv τ * mkt (κv τ * h.nI + f) + (1 - bv τ) * lamx (xv τ) + h.PA * rv τ ρ f : ℕ) : ℤ)
      ≤ lim.word) :
    Meets lim P p d (sr2lake3sStArgs A n H PB (sr2lnkrtTuHvL h offA m dv)) μ
      (sr2lnkrtTuKT sr2lnkrtTuLayK n (sr2lnkrtTuBqT sr2lnkrtTuLayK nb m
        (130 + (130 + (130 + (130 + (400 + (15 + tw + 20) + 20) + 15) + 15) + 15) + 15)))
      (sr2lnkrtTuKPost PB D A n H (sr2lnkrtTuHvL h offA m dv) (sr2lnkrtTuBqSVal off m dv
        fun τ ρ f => bv τ * mkt (κv τ * h.nI + f) + (1 - bv τ) * lamx (xv τ) + h.PA * rv τ ρ f) μ) := by
  have hrt := sr2lnkrtTuAsGL_rtP (S := lim.space) (A := A) (n := n) (H := H) (K := sr2lnkrtTuLayK)
    (hvf := sr2lnkrtTuHvf h offA m dv) (μ := μ) (off := off) (mb := m) (dv := dv) hMW lamx
    (hsLB := by decide) (hvLB := sr2lnkrtTuHvf_ex h offA m dv 37 (by decide)) (hLS := hLS) (hLK := hLK) (hLμ := hLμ)
    (sMX := sr2lnkrtTuSlMKT) (snI := sr2lnkrtTuSlnI) (by decide) (by decide) rfl rfl mkt hMTS hMTK hMTμ hdvI
    xv κv bv lv hxT hbb hκF hxgM
  have hpa := sr2lnkrtTuRwG_hdrP (W := lim.word) (S := lim.space) (PB := PB) (D := D) (A := A) (n := n) (H := H)
    (K := sr2lnkrtTuLayK) (hvf := sr2lnkrtTuHvf h offA m dv) (μ := μ) (off := off) (mb := m) (dv := dv)
    (pf := fun τ => [xv τ, κv τ, bv τ, lv τ]) (s := sr2lnkrtTuSlPA) (by decide) (hvW _ (by decide))
  have hb := sr2lnkrtTuRcG_rcl (av := fun τ ρ f => bv τ * mkt (κv τ * h.nI + f) + (1 - bv τ) * lamx (xv τ))
    (bv := fun _ _ _ => h.PA) (rv := rv) hrt hpa hw (fun τ ρ f => hmu τ ρ f) hsu
  exact sr2lnkrtTuAsWP5hInPf_meets C off hH hAr hHA (s1 := sr2lnkrtTuSlCx) (s2 := sr2lnkrtTuSlCk)
    (s3 := sr2lnkrtTuSlCb) (s4 := sr2lnkrtTuSlCl) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl hp hfp hq hdiv hpow hlog hmono h0 hn hnb hD hsp hsw hd hvW hOffμ hOffr hOffH hOffA hW
    hMW c1 c2 c3 c4 hb

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: RCL stage at the instance, runtime `Lam` (`ModSr2LayNestedKindRamTuAsGL3`)

Prefix `sr2lnkrtTuAsGL3`. Agent GL. Analogue of `sr2lnkrtTuChB9Rcl_meets` with the list `Lam` replaced by `lamx : ℕ → ℕ`
and the table cells at `ex 37` (header slot 37; `h = {LayHv .. with ex := ex}`): extra hypotheses `hLBM : ex 37 ≤ M`, `hLS`, `hLK` (Keep w.r.t. the RCL region and `B0` header),
`hLμ : ∀ i < nTg, μ (ex 37 + i) = lamx i`, `hLamT : ∀ i, lamx i ≤ T1` (use `lamx i := if i < nTg then lamOf i else 0`). Time uses `400` for the old `ChBrtT Lam`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

/-- The rcl value bounds, for the clamped functions. -/
theorem sr2lnkrtTuAsGL3_rclW {W : ℤ} {T1 PA nI : ℕ} (b x κ : ℕ → ℕ) (hb : ∀ τ, b τ ≤ 1) (mkt : ℕ → ℕ)
    (lamx : ℕ → ℕ) (hmk : ∀ i, mkt i ≤ T1) (hLam : ∀ i, lamx i ≤ T1) (hT : (T1 : ℤ) ≤ W)
    (rv : ℕ → ℕ → ℕ → ℕ) (Vd : ℕ → ℕ → ℕ → Prop) (hrv0 : ∀ τ ρ f, ¬ Vd τ ρ f → rv τ ρ f = 0)
    (hval : ∀ τ ρ f, Vd τ ρ f →
      ((b τ * mkt (κ τ * nI + f) + (1 - b τ) * lamx (x τ) + PA * rv τ ρ f : ℕ) : ℤ) ≤ W) :
    (∀ τ ρ f, ((PA * rv τ ρ f : ℕ) : ℤ) ≤ W) ∧
    ∀ τ ρ f, ((b τ * mkt (κ τ * nI + f) + (1 - b τ) * lamx (x τ) + PA * rv τ ρ f : ℕ) : ℤ) ≤ W := by
  have key : ∀ τ ρ f, ((b τ * mkt (κ τ * nI + f) + (1 - b τ) * lamx (x τ) + PA * rv τ ρ f : ℕ) : ℤ) ≤ W := by
    intro τ ρ f
    by_cases hv : Vd τ ρ f
    · exact hval τ ρ f hv
    · rw [hrv0 τ ρ f hv]
      have h1 := hmk (κ τ * nI + f)
      have h2 := hLam (x τ)
      have hbτ := hb τ
      have : b τ * mkt (κ τ * nI + f) + (1 - b τ) * lamx (x τ) + PA * 0 ≤ T1 := by
        interval_cases hbb : b τ <;> simp <;> omega
      exact le_trans (by exact_mod_cast this) hT
  refine ⟨fun τ ρ f => le_trans (by exact_mod_cast Nat.le_add_left _ _) (key τ ρ f), key⟩






end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: chain B with the runtime `Lam` table (`ModSr2LayNestedKindRamTuAsGL4`)

Prefix `sr2lnkrtTuAsGL4`. Agent GL. Analogue of `sr2lnkrtTuChBFront_meets`: only stage 1 (RCL) reads `Lam`; it is called with the header list of
`sr2lnkrtTuAsGL3Hx h ex` (extra slots `ex`, slot 37 = `LamB`); stages 2..5 are unchanged (header list of `h`, `ex = 0`: they never read extra slots).
`Lam : List ℕ` is replaced by `lamx` + the cell hypotheses of `sr2lnkrtTuAsGL3Rcl_meets`; `sr2lnkrtTuChBFrTR Lam` by `sr2lnkrtTuAsGL4TR` (400 for the rt time).
-/

namespace APSPResearch.Modular.SharedRows

open Light


/-- The RCL values `rcl τ ρ f` (clamped columns). -/
def sr2lnkrtTuAsGL4RclV (Λ : Sr2lnkrexrL) (FV FT : Sr2lnkrexrF) (Tab Meta : List ℕ) (h : Sr2lnkrtTuHv)
    (ks dg : ℕ → ℕ) (mkT mkX : ℕ → ℕ → ℕ) (xv κv bv : ℕ → ℕ) (wd : ℕ → ℕ → ℕ → ℕ → ℕ) (c2 off : ℕ → ℕ)
    (lamx : ℕ → ℕ) (τ ρ f : ℕ) : ℕ :=
  sr2lnkrtTuChB8Cl h.nT bv τ * sr2lnkrtTuChB8ClN (h.nF * h.nI) (sr2lnkrtTuChB8Fl h.nI mkT)
      (sr2lnkrtTuChB8Cl h.nT κv τ * h.nI + f) +
    (1 - sr2lnkrtTuChB8Cl h.nT bv τ) * lamx (sr2lnkrtTuChB8Cl h.nT xv τ) +
    h.PA * sr2lnkrtTuChB7RvC Λ FV FT Tab Meta h ks dg (sr2lnkrtTuChB8Fl h.nI mkX)
      (sr2lnkrtTuChB8Cl h.nT xv) (sr2lnkrtTuChB8Cl h.nT κv) (sr2lnkrtTuChB8Cl h.nT bv) wd c2 off h.nT h.nI τ ρ f



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# GX1b: `FNum.hvW` for the `ex`-header (`ModSr2LayNestedKindRamTuAsGX1b`)
-/

namespace APSPResearch.Modular.SharedRows

open Light

section
variable {W : ℤ} {S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz} {Ds : List Sr2lnkrexE}

/-- The header words of `{LayHv with ex}` are `≤ W` (the `FNum.hvW` for the `ex`-header). -/
theorem sr2lnkrtTuAsGX_Nhv (N : Sr2lnkrtTuFNum W S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    {ex : ℕ → ℕ} (hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W) {off m dv : ℕ} (ho : off ≤ S) (hm : m ≤ Zb) (hdv : dv ≤ Zb) :
    ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx
      (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) off m dv s : ℕ) : ℤ) ≤ W :=
  sr2lnkrtTuAsGX_hvW (fun s hs => N.hvW ho hm hdv s (by simp only [sr2lnkrtTuLayK]; omega)) hex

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
# GX2: front chain A stages id ones six col cd dwe at the ex-header (`sr2lnkrtTuAsGXF_*`)
-/

namespace APSPResearch.Modular.SharedRows

open Light

section
variable {W : ℤ} {S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz}
  {Ds : List Sr2lnkrexE}
variable (ex : ℕ → ℕ) (hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W)
include hex

variable (N : Sr2lnkrtTuFNum W S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
include N

/-- **ID stage**, numerics from `FNum`. -/
theorem sr2lnkrtTuAsGXF_id {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ} {p : ℕ}
    (hlim : lim.space = S) (hword : lim.word = W) (hE : E = sr2lnkrtTuChAE B0 z) (hd : d + 3 < lim.depth)
    (Pr : Sr2lnkrtTuChAPr Pg D sr2lnkrtTuLayK p (.v 2)) {qf : ℕ → ℕ} :
    Sr2lnkrtTuChAStuff lim Pg d PB D B0 E μ0
      ⟨p, sr2lnkrtTuChAID B0 z, z.nT + 1, B0,
        sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0, fun i => i,
        sr2lnkrtTuKT (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length
          (z.nT + 1) (15 + 80 * (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length)⟩
      [(sr2lnkrtTuLayREP B0 z, z.nT, qf)] := by
  refine sr2lnkrtTuChAS_id (h := sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hE
    (by rw [hE]; exact N.hEPB) rfl (sr2lnkrtTuAsF_prK (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0 Pr) ?_ (N.hsw hlim hword) hd ?_ (sr2lnkrtTuLay_mono B0 z).2.2.2.2.1
  · rw [hlim]; exact N.hPD
  · rw [hword]; exact sr2lnkrtTuAsGX_Nhv N hex (by omega) (by omega) (by omega)

/-- **ONES stage**, numerics from `FNum`. -/
theorem sr2lnkrtTuAsGXF_ones {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ} {p : ℕ}
    (hlim : lim.space = S) (hword : lim.word = W) (hE : E = sr2lnkrtTuChAE B0 z) (hd : d + 3 < lim.depth)
    (Pr : Sr2lnkrtTuChAPr Pg D sr2lnkrtTuLayK p (.c 1)) {qf : ℕ → ℕ} :
    Sr2lnkrtTuChAStuff lim Pg d PB D B0 E μ0
      ⟨p, sr2lnkrtTuChAONES B0 z, z.nT + 1, B0,
        sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0, fun _ => 1,
        sr2lnkrtTuKT (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length
          (z.nT + 1) (10 + 80 * (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length)⟩
      [(sr2lnkrtTuChAID B0 z, z.nT + 1, fun i => i), (sr2lnkrtTuLayREP B0 z, z.nT, qf)] := by
  refine sr2lnkrtTuChAS_ones (h := sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hE
    (by rw [hE]; exact N.hEPB) rfl (sr2lnkrtTuAsF_prK (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0 Pr) ?_ (N.hsw hlim hword) hd ?_
    (sr2lnkrtTuLay_mono B0 z).2.2.2.2.1 ?_
  · rw [hlim]; exact N.hPD
  · rw [hword]; exact sr2lnkrtTuAsGX_Nhv N hex (by omega) (by omega) (by omega)
  · rw [hword]; have := N.one; exact_mod_cast N.cast (x := 1) (by omega)

end

section
variable {W : ℤ} {S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz}
  {Ds : List Sr2lnkrexE}
variable (ex : ℕ → ℕ) (hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W)
include hex


end

section
variable {W : ℤ} {S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz}
  {Ds : List Sr2lnkrexE}
variable (ex : ℕ → ℕ) (hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W)
include hex

theorem sr2lnkrtTuAsGXF_col (N : Sr2lnkrtTuFNum W S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0
      (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ks dg Dm)
    (hlim : lim.space = S) (hword : lim.word = W) (hE : E = sr2lnkrtTuChAE B0 z) (hd : d + 3 < lim.depth)
    {p A : ℕ} {body : Sr2lnkrexE} {val : ℕ → ℕ} {tq : ℕ} {qf jf af a1f : ℕ → ℕ}
    (hA : A = sr2lnkrtTuLayCx B0 z ∨ A = sr2lnkrtTuLayCk B0 z ∨ A = sr2lnkrtTuLayCb B0 z ∨
      A = sr2lnkrtTuLayCl B0 z ∨ A = sr2lnkrtTuLayCk1 B0 z)
    (hqf : ∀ τ < z.nT, qf τ < z.nE) (hjf : ∀ i < z.nT, jf i ≤ Zb) (haf : ∀ i < z.nT, af i ≤ Zb)
    (ha1 : ∀ i < z.nT, a1f i ≤ Zb)
    (pre : List Sr2lnkrtTuChATab) (hmem : (sr2lnkrtTuLayREP B0 z, z.nT, qf) ∈ pre)
    (Pr : Sr2lnkrtTuChAPr Pg D sr2lnkrtTuLayK p (sr2lnkrtTuPtE (3 + sr2lnkrtTuSlREP)
      (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL) (3 + sr2lnkrtTuLayK) body))
    (S' : Sr2lnkrtTuColSrc PB B0 E μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) qf jf af a1f)
    (hcol : ∀ i < z.nT, ∀ ν : ℕ → ℤ, ∀ {q j a a1 : ℕ},
      Sr2lnkrtTuPtRdW lim.word lim.space PB D ν ([B0, PB, i] ++ sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0)
        (3 + sr2lnkrtTuSlREP) (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL) (sr2lnkrtTuLayREP B0 z) EDGE POOL
        i q j a a1 (S + 4000 * Zb) → a = af i → a1 = a1f i →
      Sr2lnkrexrH Λ lim.word lim.space PB D ν ([B0, PB, i] ++ sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0) P t Kc ks →
      Sr2lnkrexG lim.word lim.space PB D ν
        (sr2lnkrtTuPtE (3 + sr2lnkrtTuSlREP) (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL)
          (3 + sr2lnkrtTuLayK) body) ([B0, PB, i] ++ sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0)
        (val i) tq) :
    Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      ⟨p, A, z.nT, B0, sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0, val,
        sr2lnkrtTuKT sr2lnkrtTuLayK z.nT (tq + 80 * sr2lnkrtTuLayK)⟩ pre := by
  intro done hm hgood
  have hlen := sr2lnkrtTuHvL_len (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17⟩ := sr2lnkrtTuAsF_lay_le B0 z
  obtain ⟨c1, c2, c3⟩ := sr2lnkrtTuAsF_colLay B0 z hA
  have hEPB : E ≤ PB := by rw [hE]; exact N.hEPB
  have hREP := (sr2lnkrtTuLay_mono B0 z).2.2.2.2.1
  have hlay : sr2lnkrtTuLayREP B0 z + z.nT ≤ PB := by omega
  have hOk := N.one
  have hMW : ((S + 4000 * Zb : ℕ) : ℤ) ≤ lim.word := by rw [hword]; exact N.hW
  have key := sr2lnkrtTuChAS_colW (lim := lim) (P := Pg) (d := d) (PB := PB) (D := D) (B0 := B0) (E := E) (μ0 := μ0) (z := z)
    (h := sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGX_ctx_ex C ex) rfl rfl (p := p) (A := A) (body := body)
    (val := val) (tq := tq) (M := 0) (qf := qf) (jf := jf) (af := af) (a1f := a1f) (done := done) (hm _ hmem)
    ⟨c1, by rw [hE]; exact c2⟩ c3 (show A + z.nT ≤ PB by omega)
    (fun t0 ht => by
      have := sr2lnkrtTuChAI_disj (D := D) (t := t0) (s := (⟨p, A, z.nT, B0, sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0, val,
        sr2lnkrtTuKT sr2lnkrtTuLayK z.nT (tq + 80 * sr2lnkrtTuLayK)⟩ : Sr2lnkrtTuChAStg)) hEPB rfl (by simp [sr2lnkrtTuHvL, sr2lnkrtTuLayK]) (hgood t0 ht)
      rw [hlen]; exact this)
    (by rw [hlen]; exact Pr) (by rw [hlim]; exact N.hPD) (N.hsw hlim hword) hd
    (by rw [hword]; exact sr2lnkrtTuAsGX_Nhv N hex (by omega) (by omega) (by omega)) S' hlay (Mw := S + 4000 * Zb) hMW
    (fun i hi => by
      have hi' : i < z.nT := hi
      have := hqf i hi'; have := hjf i hi'; have := haf i hi'; have := ha1 i hi'; have := N.znT; have := N.znE
      show _ ≤ S + 4000 * Zb
      omega) (by rw [hlen]; exact hcol)
  rw [hlen] at key
  exact key

theorem sr2lnkrtTuAsGXF_cd (N : Sr2lnkrtTuFNum W S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0
      (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ks dg Dm)
    (hlim : lim.space = S) (hword : lim.word = W) (hE : E = sr2lnkrtTuChAE B0 z) (hd : d + 3 < lim.depth)
    {p : ℕ} {qf jf af a1f : ℕ → ℕ}
    (hqf : ∀ τ < z.nT, qf τ < z.nE) (hjf : ∀ i < z.nT, jf i ≤ Zb) (haf : ∀ i < z.nT, af i ≤ Zb)
    (ha1 : ∀ i < z.nT, a1f i ≤ Zb)
    (pre : List Sr2lnkrtTuChATab) (hmem : (sr2lnkrtTuLayREP B0 z, z.nT, qf) ∈ pre)
    (Pr : Sr2lnkrtTuChAPr Pg D sr2lnkrtTuLayK p (sr2lnkrtTuPtE (3 + sr2lnkrtTuSlREP)
      (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL) (3 + sr2lnkrtTuLayK)
      (sr2lnkrtTuPtDE sr2lnkrtTuSlDWE sr2lnkrtTuSlnW (3 + sr2lnkrtTuLayK))))
    (S' : Sr2lnkrtTuColSrc PB B0 E μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) qf jf af a1f) :
    Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      ⟨p, sr2lnkrtTuLayCd B0 z, z.nT, B0, sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0,
        fun i => sr2lnkrtTuLayDWE B0 z + qf i * z.nW,
        sr2lnkrtTuKT sr2lnkrtTuLayK z.nT ((20 + 15 + 15 + 20 + 15 + 600) + 80 * sr2lnkrtTuLayK)⟩ pre := by
  intro done hm hgood
  have hlen := sr2lnkrtTuHvL_len (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17⟩ := sr2lnkrtTuAsF_lay_le B0 z
  have hEPB : E ≤ PB := by rw [hE]; exact N.hEPB
  have hlay : sr2lnkrtTuLayREP B0 z + z.nT ≤ PB := by
    have := (sr2lnkrtTuLay_mono B0 z).2.2.2.2.1
    have := (sr2lnkrtTuAsF_colLay B0 z (A := sr2lnkrtTuLayCk1 B0 z) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).2.1
    omega
  have hOk := N.one
  have hMW : ((S + 4000 * Zb : ℕ) : ℤ) ≤ lim.word := by rw [hword]; exact N.hW
  have key := sr2lnkrtTuChAS_cdW (lim := lim) (P := Pg) (d := d) (PB := PB) (D := D) (B0 := B0) (E := E) (μ0 := μ0) (z := z)
    (h := sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGX_ctx_ex C ex) rfl hE rfl rfl (p := p)
    (qf := qf) (jf := jf) (af := af) (a1f := a1f) (done := done) (hm _ hmem)
    (fun t0 ht => by
      have := sr2lnkrtTuChAI_disj (D := D) (t := t0) (s := (⟨p, sr2lnkrtTuLayCd B0 z, z.nT, B0, sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0,
        fun i => sr2lnkrtTuLayDWE B0 z + qf i * z.nW,
        sr2lnkrtTuKT sr2lnkrtTuLayK z.nT ((20 + 15 + 15 + 20 + 15 + 600) + 80 * sr2lnkrtTuLayK)⟩ : Sr2lnkrtTuChAStg)) hEPB rfl (by simp [sr2lnkrtTuHvL, sr2lnkrtTuLayK]) (hgood t0 ht)
      rw [hlen]; exact this)
    (by rw [hlen]; exact Pr) (by rw [hlim]; exact N.hPD) (N.hsw hlim hword) hd
    (by rw [hword]; exact sr2lnkrtTuAsGX_Nhv N hex (by omega) (by omega) (by omega)) S' hlay (Mw := S + 4000 * Zb) hMW
    (fun i hi => by
      have hi' : i < z.nT := hi
      have := hqf i hi'; have := hjf i hi'; have := haf i hi'; have := ha1 i hi'; have := N.znT; have := N.znE
      show _ ≤ S + 4000 * Zb
      omega)
    (fun i hi => by
      have hi' : i < z.nT := hi
      have h1 := hqf i hi'; have := N.aE; have := N.znT; have := N.znE; have := N.zEW; have := N.znW
      have h2 : qf i * z.nW ≤ z.nE * z.nW := Nat.mul_le_mul (by omega) le_rfl
      show sr2lnkrtTuLayDWE B0 z + z.nW + qf i * z.nW + (3 + sr2lnkrtTuLayK) + qf i ≤ S + 4000 * Zb
      simp only [sr2lnkrtTuLayK] at *
      omega)
  rw [hlen] at key
  exact key

end

section
variable {W : ℤ} {S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz}
  {Ds : List Sr2lnkrexE}
variable (ex : ℕ → ℕ) (hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W)
include hex

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAsGXF_dwe (N : Sr2lnkrtTuFNum W S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    {M : ℕ} (N2 : Sr2lnkrtTuFNumD W S Zb M nB)
    {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ}
    (hlim : lim.space = S) (hword : lim.word = W) (hE : E = sr2lnkrtTuChAE B0 z) (hd : d + 3 < lim.depth)
    {p : ℕ}
    {Tab Meta WF WO HY : List ℕ} {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {mo nT' : ℕ} {ks dg : ℕ → ℕ}
    {X wm Dm Wm Rm : ℕ}
    (Pr : ∃ fp q iDiv iPow iLog, Pg[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL
        (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length) ∧
      Pg[fp]? = some (sr2lake3FillBody q) ∧
      Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuKPhE 0
        (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length
        (sr2lnkrtTuAsQFB Tab Meta WF WO HY FV FA FT FF Λ mo
          (3 + (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length)
          (3 + sr2lnkrtTuSlnW) (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL) (3 + sr2lnkrtTuSlFR)))) ∧
      Pg[iDiv]? = some srDivNatBody ∧ Pg[iPow]? = some paPow2Body ∧ Pg[iLog]? = some srLog2Body ∧
      3 + sr2lnkrexDep (sr2lnkrtTuKPhE 0
        (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length
        (sr2lnkrtTuAsQFB Tab Meta WF WO HY FV FA FT FF Λ mo
          (3 + (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length)
          (3 + sr2lnkrtTuSlnW) (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL) (3 + sr2lnkrtTuSlFR))) ≤ D)
    (hlP : Λ.lP = 3 + sr2lnkrtTuSlP) (hnW : z.nW = 3 * nB)
    (vf jf a1f : ℕ → ℕ)
    (ov : ∀ i < z.nE * z.nW, Sr2lnkrtTuPtOk PB B0 sr2lnkrtTuLayK (sr2lnkrtTuLayDWE B0 z) (z.nE * z.nW)
      (EDGE + (i / z.nW * 5 + 1)))
    (oj : ∀ i < z.nE * z.nW, Sr2lnkrtTuPtOk PB B0 sr2lnkrtTuLayK (sr2lnkrtTuLayDWE B0 z) (z.nE * z.nW)
      (EDGE + (i / z.nW * 5 + 2)))
    (o1 : ∀ i < z.nE * z.nW, Sr2lnkrtTuPtOk PB B0 sr2lnkrtTuLayK (sr2lnkrtTuLayDWE B0 z) (z.nE * z.nW)
      (POOL + jf i))
    (hvfZ : ∀ i < z.nE * z.nW, vf i ≤ Zb) (hjfZ : ∀ i < z.nE * z.nW, jf i ≤ Zb)
    (ha1Z : ∀ i < z.nE * z.nW, a1f i ≤ Zb)
    (hX : ∀ i < z.nE * z.nW, vf i ≤ X ∧ a1f i ≤ X)
    (hcells : ∀ x, Sr2lnkrtTuChADwCells P mo Λ.kOff Λ.G FR (nB * (nT' + nF)) x →
      sr2lnkrtTuXzO PB D x ∧ (x < B0 ∨ B0 + sr2lnkrtTuLayK ≤ x) ∧
        (x < sr2lnkrtTuLayDWE B0 z ∨ sr2lnkrtTuLayDWE B0 z + z.nE * z.nW ≤ x))
    (hmem : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ →
      (∀ i < z.nE * z.nW, μ (EDGE + (i / z.nW * 5 + 1)) = vf i) ∧
      (∀ i < z.nE * z.nW, μ (EDGE + (i / z.nW * 5 + 2)) = jf i) ∧
      (∀ i < z.nE * z.nW, μ (POOL + jf i) = a1f i) ∧
      Sr2lnkrtTuNxDwH lim.word lim.space PB D μ Tab Meta WF WO HY FV FA FT FF
        (sr2lnkrtTuChADwΛ Λ (3 + (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length + 5))
        mo P t Kc FR nT' nF nB ks dg X wm M Dm Wm Rm)
    (val : ℕ → ℕ)
    (hval : ∀ i < z.nE * z.nW, val i = sr2lnkrtTuNxDwV Tab Meta WF WO HY FV FA FT FF
      (sr2lnkrtTuChADwΛ Λ (3 + (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length + 5))
      t Kc ks dg nT' nF nB (vf i) (a1f i) (i % z.nW))
    (pre : List Sr2lnkrtTuChATab) :
    Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      ⟨p, sr2lnkrtTuLayDWE B0 z, z.nE * z.nW, B0,
        sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0, val,
        sr2lnkrtTuKT (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length
          (z.nE * z.nW)
          ((sr2lnkrtTuChADwTD FV FA FT FF
            (sr2lnkrtTuChADwΛ Λ (3 + (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length + 5))
            Tab Meta WF WO HY t Kc ks X wm Dm Rm nB + 2 * sr2lnkrexmLdT (z.nE * z.nW) z.nW + 2000) +
            80 * (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length)⟩ pre := by
  intro done hm hgood
  have hlen := sr2lnkrtTuHvL_len (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0
  have hK : sr2lnkrtTuLayK = 99 := by decide
  have hg := fun s (hs : s < sr2lnkrtTuLayK) =>
    sr2lnkrtTuHvL_getD (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0 s hs
  obtain ⟨fp, q, iDiv, iPow, iLog, hp, hfp, hq, hdiv, hpow, hlog, hD⟩ := Pr
  have hOk := N.one
  have hnE := N.znE; have hnWz := N.znW; have hEW := N.zEW
  have := N2.hnB1; have := N2.hMlow; have := N2.hMS
  refine sr2lnkrtTuAsQF_dweW (lim := lim) (Pr := Pg) (p := p) (d := d) (fp := fp) (q := q) (iDiv := iDiv) (iPow := iPow)
    (iLog := iLog) (D := D) (PB := PB) (B0 := B0) (E := E) (μ0 := μ0) (z := z) hE (by rw [hE]; exact N.hEPB)
    (hv := sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0)
    (sW := sr2lnkrtTuSlnW) (sE := sr2lnkrtTuSlEDGE) (sPl := sr2lnkrtTuSlPOOL) (sFR := sr2lnkrtTuSlFR)
    (sP := sr2lnkrtTuSlP) hp hfp hq hdiv hpow hlog rfl val hD
    (by rw [hlim]; exact N.hPD) (N.hsw hlim hword) hd hlen ?_ (by rw [hlen, hK]; decide)
    (by rw [hlen, hK]; decide) (by rw [hlen, hK]; decide) (by rw [hlen, hK]; decide) (by rw [hlen, hK]; decide) hlP
    (by rw [hg _ (by rw [hK]; decide)]; rfl) (by rw [hg _ (by rw [hK]; decide)]; rfl)
    (by rw [hg _ (by rw [hK]; decide)]; rfl) (by rw [hg _ (by rw [hK]; decide)]; rfl)
    (by rw [hg _ (by rw [hK]; decide)]; rfl) hnW N2.hnB1 vf jf a1f ov oj o1 ?_ ?_ hX hcells hmem hval ?_
  · intro s hs
    rw [hlen] at hs
    rw [hg s hs, hword]
    exact sr2lnkrtTuAsGX_Nhv N hex (by omega) (by omega) (by omega) s hs
  · rw [hword]
    exact N.cast (by have := N.znW; nlinarith [N.one])
  · intro i hi
    have hi' : i < z.nE * z.nW := hi
    have h1 := hvfZ i hi'; have h2 := hjfZ i hi'; have h3 := ha1Z i hi'
    have h4 : i / z.nW * 5 ≤ 5 * i := by
      have := Nat.div_le_self i z.nW; omega
    show i + z.nW + i / z.nW * 5 + vf i + jf i + a1f i + (3 + (sr2lnkrtTuHvL _ 0 0 0).length) + 20 ≤ M
    rw [hlen, hK]
    omega
  · intro t' ht
    obtain ⟨h1, h2, h3⟩ := hgood t' ht
    exact ⟨h1, h2, h3⟩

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
# GX4: front chain A stages at the ex-header
-/

namespace APSPResearch.Modular.SharedRows

open Light

section
variable {W : ℤ} {S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz}
  {Ds : List Sr2lnkrexE}
variable (ex : ℕ → ℕ) (hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W)
include hex

theorem sr2lnkrtTuAsGXF_mkx (N : Sr2lnkrtTuFNum W S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    {lim : Limits} {Pg : Program} {p d fp q iDiv iPow iLog E : ℕ} {μ0 : ℕ → ℤ}
    {Λ : Sr2lnkrexrL} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (hh : h = sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex)
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    (hlim : lim.space = S) (hword : lim.word = W) (hE : E = sr2lnkrtTuChAE B0 z) (hd : d + 3 < lim.depth)
    (hnMK : z.nMK = nF * z.nI)
    {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) {FT FF FI : Sr2lnkrexrF} {wm X : ℕ}
    (HF : Sr2lnkretxH Y FT FF FI Λ ks wm) (hKc : h.Kc = Γ.Kc)
    (hp : Pg[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h 0 0 0).length))
    (hfp : Pg[fp]? = some (sr2lake3FillBody q))
    (hq : Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog
      (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL h 0 0 0).length
        (sr2lnkrtTuChAMkxB FT FF FI Λ (sr2lnkrtTuHvL h 0 0 0).length))))
    (hdiv : Pg[iDiv]? = some srDivNatBody) (hpow : Pg[iPow]? = some paPow2Body)
    (hlog : Pg[iLog]? = some srLog2Body)
    (hbe : sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL h 0 0 0).length
        (sr2lnkrtTuChAMkxB FT FF FI Λ (sr2lnkrtTuHvL h 0 0 0).length) ∈ Ds)
    (N2 : Sr2lnkrtTuFNumX W S Zb nF z.nI X
      (sr2lnkretxM (h.t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G h.t FT.wl.length FF.wl.length
        FI.wl.length wm (sr2lnkretxBT Y h.t).prod (sr2lnkretxBF Y h.t).prod (sr2lnkretxBI Y h.t).prod X))
    {mkX : ℕ → ℕ → ℕ} (hmkX : ∀ κ g, mkX κ g = Y.tagIx h.t (sr2lnktMk Y h.t κ g))
    (pre : List Sr2lnkrtTuChATab) :
    Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      ⟨p, sr2lnkrtTuLayMKX B0 z, z.nMK, B0, sr2lnkrtTuHvL h 0 0 0, fun i => mkX (i / h.nI) (i % h.nI),
        sr2lnkrtTuKT (sr2lnkrtTuHvL h 0 0 0).length z.nMK
          (sr2lnkrtTuChAMkxT X (sr2lnkretxT (h.t * Λ.G * Γ.Kc * 2) FT.wl.length FF.wl.length
            FI.wl.length wm (sr2lnkretxBF Y h.t).prod (sr2lnkretxBI Y h.t).prod X) +
            80 * (sr2lnkrtTuHvL h 0 0 0).length)⟩ pre := by
  subst hh
  intro done hm hgood
  have hOk := N.one
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17⟩ := sr2lnkrtTuAsF_lay_le B0 z
  have hEE : sr2lnkrtTuChAE B0 z ≤ S := N.aE
  have h1 := N2.hI; have h2 := N2.hXn; have h3 := N2.hXS; have h4 := N2.hxM
  refine sr2lnkrtTuChAS_mkx (lim := lim) (P := Pg) (d := d) (PB := PB) (D := D) (B0 := B0) (E := E) (μ0 := μ0) (z := z)
    C hE rfl hnMK Y hZ HF hKc hp hfp hq hdiv hpow hlog (N.hD _ hbe) (by rw [hlim]; exact N.hPD) (N.hsw hlim hword) hd
    (by rw [hword]; exact sr2lnkrtTuAsGX_Nhv N hex (off := 0) (m := 0) (dv := 0) (by omega) (by omega) (by omega)) h1 h2
    (by rw [hword]; exact N.cast (x := 16 * (X + z.nI + 2)) h3) (by rw [hword]; exact N.cast h4) hmkX
    (done := done) (fun t' ht => hgood t' ht)

theorem sr2lnkrtTuAsGXF_mkt (N : Sr2lnkrtTuFNum W S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    {lim : Limits} {Pg : Program} {p d fp q iDiv iPow iLog E : ℕ} {μ0 : ℕ → ℤ}
    {Λ : Sr2lnkrexrL} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (hh : h = sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex)
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    (hlim : lim.space = S) (hword : lim.word = W) (hE : E = sr2lnkrtTuChAE B0 z) (hd : d + 3 < lim.depth)
    (hnMK : z.nMK = nF * z.nI)
    {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    {FT FA : Sr2lnkrexrF} {wm X : ℕ}
    (hbA : FA.bs Λ h.t h.Kc ks = sr2lnkrtEdStBA (Γ := Γ) h.t)
    (hbT : FT.bs Λ h.t h.Kc ks = sr2lnklBs h.t (sr2lnklG ent) Γ.Kc 2 Y.rT)
    (hT : FT.nk = 2) (hA : FA.nk = 5) (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm)
    (hmk : ∀ i < h.nF * h.nI, Γ.tag h.t (sr2lnktMk Y h.t (i / h.nI) (i % h.nI)) =
      sr2lnktMk Y h.t (i / h.nI) (i % h.nI))
    (hxX : ∀ i < h.nF * h.nI, Y.tagIx h.t (sr2lnktMk Y h.t (i / h.nI) (i % h.nI)) ≤ X)
    (hp : Pg[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h 0 0 0).length))
    (hfp : Pg[fp]? = some (sr2lake3FillBody q))
    (hq : Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog
      (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL h 0 0 0).length
        (sr2lnkrtTuChAMktB FT FA Λ (sr2lnkrtTuHvL h 0 0 0).length))))
    (hdiv : Pg[iDiv]? = some srDivNatBody) (hpow : Pg[iPow]? = some paPow2Body)
    (hlog : Pg[iLog]? = some srLog2Body)
    (hbe : sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL h 0 0 0).length
        (sr2lnkrtTuChAMktB FT FA Λ (sr2lnkrtTuHvL h 0 0 0).length) ∈ Ds)
    (N2 : Sr2lnkrtTuFNumT W S Zb X
      (sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t FA.wl.length
        FT.wl.length wm (FA.bs Λ h.t h.Kc ks).prod (FT.bs Λ h.t h.Kc ks).prod X))
    {mkT mkX : ℕ → ℕ → ℕ} (hmkT : ∀ κ g, mkT κ g = sr2lnktMk Y h.t κ g)
    (hmkX : ∀ κ g, mkX κ g = Y.tagIx h.t (sr2lnktMk Y h.t κ g))
    (pre : List Sr2lnkrtTuChATab)
    (hmX : (sr2lnkrtTuLayMKX B0 z, z.nMK, fun i => mkX (i / h.nI) (i % h.nI)) ∈ pre) :
    Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      ⟨p, sr2lnkrtTuLayMKT B0 z, z.nMK, B0, sr2lnkrtTuHvL h 0 0 0, fun i => mkT (i / h.nI) (i % h.nI),
        sr2lnkrtTuKT (sr2lnkrtTuHvL h 0 0 0).length z.nMK
          (200 + sr2lnkrtEdTtLT (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) FA.wl.length
            FT.wl.length wm X (FA.bs Λ h.t h.Kc ks).prod (FT.bs Λ h.t h.Kc ks).prod +
            80 * (sr2lnkrtTuHvL h 0 0 0).length)⟩ pre := by
  subst hh
  intro done hm hgood
  have hOk := N.one
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17⟩ := sr2lnkrtTuAsF_lay_le B0 z
  have hEE : sr2lnkrtTuChAE B0 z ≤ S := N.aE
  have h3 := N2.hXS; have h4 := N2.htM
  exact sr2lnkrtTuChAS_mkt (lim := lim) (P := Pg) (d := d) (PB := PB) (D := D) (B0 := B0) (E := E) (μ0 := μ0) (z := z)
    C hE rfl rfl hnMK Y hbA hbT hT hA hwA hwT hmk hxX hp hfp hq hdiv hpow hlog (N.hD _ hbe) (by rw [hlim]; exact N.hPD)
    (N.hsw hlim hword) hd
    (by rw [hword]; exact sr2lnkrtTuAsGX_Nhv N hex (off := 0) (m := 0) (dv := 0) (by omega) (by omega) (by omega))
    (by rw [hword]; exact N.cast h3) (by rw [hword]; exact N.cast h4) hmkT hmkX (done := done) (hm _ hmX)
    (fun t' ht => hgood t' ht)

end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# GX6: TLF col cd six at the ex-header
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Stage

variable {W : ℤ} {S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz}
  {Ds : List Sr2lnkrexE}
variable (ex : ℕ → ℕ) (hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W)
include hex

/-- **A column stage** (`Cx Ck Cb Cl Ck1`) on the literal record. -/
theorem sr2lnkrtTuAsGXTLF_col (N : Sr2lnkrtTuFNum W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0
      (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ks dg Dm)
    (hlim : lim.space = S) (hword : lim.word = W) (hE : E = sr2lnkrtTuChAE B0 z) (hd : d + 3 < lim.depth)
    {p A : ℕ} {body : Sr2lnkrexE} {val : ℕ → ℕ} {tq : ℕ} {qf : ℕ → ℕ}
    (hA : A = sr2lnkrtTuLayCx B0 z ∨ A = sr2lnkrtTuLayCk B0 z ∨ A = sr2lnkrtTuLayCb B0 z ∨
      A = sr2lnkrtTuLayCl B0 z ∨ A = sr2lnkrtTuLayCk1 B0 z)
    (hqf : ∀ τ < z.nT, qf τ < z.nE)
    (CD : Sr2lnkrtTuAsTLFColD PB B0 E μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) Zb z.nT z.nE qf)
    (pre : List Sr2lnkrtTuChATab) (hmem : (sr2lnkrtTuLayREP B0 z, z.nT, qf) ∈ pre)
    (Pr : Sr2lnkrtTuChAPr Pg D sr2lnkrtTuLayK p (sr2lnkrtTuPtE (3 + sr2lnkrtTuSlREP)
      (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL) (3 + sr2lnkrtTuLayK) body))
    (hcol : Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) z.nT Λ ks
      body val tq CD.af CD.a1f) :
    Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0 (sr2lnkrtTuAsTLFsCol B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) p A val tq) pre :=
  sr2lnkrtTuAsGXF_col ex hex N C hlim hword hE hd hA hqf CD.hjf CD.haf CD.ha1 pre hmem Pr CD.src hcol

/-- **The CD stage** on the literal record. -/
theorem sr2lnkrtTuAsGXTLF_cd (N : Sr2lnkrtTuFNum W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0
      (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ks dg Dm)
    (hlim : lim.space = S) (hword : lim.word = W) (hE : E = sr2lnkrtTuChAE B0 z) (hd : d + 3 < lim.depth)
    {p : ℕ} {qf : ℕ → ℕ}
    (hqf : ∀ τ < z.nT, qf τ < z.nE)
    (CD : Sr2lnkrtTuAsTLFColD PB B0 E μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) Zb z.nT z.nE qf)
    (pre : List Sr2lnkrtTuChATab) (hmem : (sr2lnkrtTuLayREP B0 z, z.nT, qf) ∈ pre)
    (Pr : Sr2lnkrtTuChAPr Pg D sr2lnkrtTuLayK p (sr2lnkrtTuPtE (3 + sr2lnkrtTuSlREP)
      (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL) (3 + sr2lnkrtTuLayK)
      (sr2lnkrtTuPtDE sr2lnkrtTuSlDWE sr2lnkrtTuSlnW (3 + sr2lnkrtTuLayK)))) :
    Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0 (sr2lnkrtTuAsTLFsCd B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) p qf) pre :=
  sr2lnkrtTuAsGXF_cd ex hex N C hlim hword hE hd hqf CD.hjf CD.haf CD.ha1 pre hmem Pr CD.src


end Stage

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# GX7: TLF dwe wb nb mkx mkt at the ex-header
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Stage

variable {W : ℤ} {S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz}
  {Ds : List Sr2lnkrexE}
variable (ex : ℕ → ℕ) (hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W)
include hex

/-- **The DWE stage** on the literal record. -/
theorem sr2lnkrtTuAsGXTLF_dwe (N : Sr2lnkrtTuFNum W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    {M : ℕ} (N2 : Sr2lnkrtTuFNumD W S Zb M nB)
    {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ}
    (hlim : lim.space = S) (hword : lim.word = W) (hE : E = sr2lnkrtTuChAE B0 z) (hd : d + 3 < lim.depth)
    {p : ℕ}
    {Tab Meta WF WO HY : List ℕ} {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {mo nT' : ℕ} {ks dg : ℕ → ℕ}
    {X wm Dm Wm Rm : ℕ}
    (Pr : ∃ fp q iDiv iPow iLog, Pg[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL
        (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length) ∧
      Pg[fp]? = some (sr2lake3FillBody q) ∧
      Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuKPhE 0
        (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length
        (sr2lnkrtTuAsQFB Tab Meta WF WO HY FV FA FT FF Λ mo
          (3 + (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length)
          (3 + sr2lnkrtTuSlnW) (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL) (3 + sr2lnkrtTuSlFR)))) ∧
      Pg[iDiv]? = some srDivNatBody ∧ Pg[iPow]? = some paPow2Body ∧ Pg[iLog]? = some srLog2Body ∧
      3 + sr2lnkrexDep (sr2lnkrtTuKPhE 0
        (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length
        (sr2lnkrtTuAsQFB Tab Meta WF WO HY FV FA FT FF Λ mo
          (3 + (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length)
          (3 + sr2lnkrtTuSlnW) (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL) (3 + sr2lnkrtTuSlFR))) ≤ D)
    (hlP : Λ.lP = 3 + sr2lnkrtTuSlP) (hnW : z.nW = 3 * nB)
    (vf jf a1f : ℕ → ℕ)
    (ov : ∀ i < z.nE * z.nW, Sr2lnkrtTuPtOk PB B0 sr2lnkrtTuLayK (sr2lnkrtTuLayDWE B0 z) (z.nE * z.nW)
      (EDGE + (i / z.nW * 5 + 1)))
    (oj : ∀ i < z.nE * z.nW, Sr2lnkrtTuPtOk PB B0 sr2lnkrtTuLayK (sr2lnkrtTuLayDWE B0 z) (z.nE * z.nW)
      (EDGE + (i / z.nW * 5 + 2)))
    (o1 : ∀ i < z.nE * z.nW, Sr2lnkrtTuPtOk PB B0 sr2lnkrtTuLayK (sr2lnkrtTuLayDWE B0 z) (z.nE * z.nW)
      (POOL + jf i))
    (hvfZ : ∀ i < z.nE * z.nW, vf i ≤ Zb) (hjfZ : ∀ i < z.nE * z.nW, jf i ≤ Zb)
    (ha1Z : ∀ i < z.nE * z.nW, a1f i ≤ Zb)
    (hX : ∀ i < z.nE * z.nW, vf i ≤ X ∧ a1f i ≤ X)
    (hcells : ∀ x, Sr2lnkrtTuChADwCells P0 mo Λ.kOff Λ.G FR (nB * (nT' + nF)) x →
      sr2lnkrtTuXzO PB D x ∧ (x < B0 ∨ B0 + sr2lnkrtTuLayK ≤ x) ∧
        (x < sr2lnkrtTuLayDWE B0 z ∨ sr2lnkrtTuLayDWE B0 z + z.nE * z.nW ≤ x))
    (hmem : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ →
      (∀ i < z.nE * z.nW, μ (EDGE + (i / z.nW * 5 + 1)) = vf i) ∧
      (∀ i < z.nE * z.nW, μ (EDGE + (i / z.nW * 5 + 2)) = jf i) ∧
      (∀ i < z.nE * z.nW, μ (POOL + jf i) = a1f i) ∧
      Sr2lnkrtTuNxDwH lim.word lim.space PB D μ Tab Meta WF WO HY FV FA FT FF
        (sr2lnkrtTuChADwΛ Λ (3 + (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length + 5))
        mo P0 t Kc FR nT' nF nB ks dg X wm M Dm Wm Rm)
    (val : ℕ → ℕ)
    (hval : ∀ i < z.nE * z.nW, val i = sr2lnkrtTuNxDwV Tab Meta WF WO HY FV FA FT FF
      (sr2lnkrtTuChADwΛ Λ (3 + (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length + 5))
      t Kc ks dg nT' nF nB (vf i) (a1f i) (i % z.nW))
    (pre : List Sr2lnkrtTuChATab) :
    Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      (sr2lnkrtTuAsTLFsDwe B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) p val
        ((sr2lnkrtTuChADwTD FV FA FT FF
            (sr2lnkrtTuChADwΛ Λ (3 + (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) 0 0 0).length + 5))
            Tab Meta WF WO HY t Kc ks X wm Dm Rm nB + 2 * sr2lnkrexmLdT (z.nE * z.nW) z.nW + 2000))) pre :=
  sr2lnkrtTuAsGXF_dwe ex hex N N2 hlim hword hE hd Pr hlP hnW vf jf a1f ov oj o1 hvfZ hjfZ ha1Z hX hcells hmem val hval pre



/-- **The MKX stage** on the literal record. -/
theorem sr2lnkrtTuAsGXTLF_mkx
    (N : Sr2lnkrtTuFNum W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    {lim : Limits}
    {Pg : Program}
    {p d fp q iDiv iPow iLog E : ℕ}
    {μ0 : ℕ → ℤ}
    {Λ : Sr2lnkrexrL}
    {h : Sr2lnkrtTuHv}
    {ks dg : ℕ → ℕ}
    {Dm : ℕ}
    (hh : h = sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex)
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    (hlim : lim.space = S)
    (hword : lim.word = W)
    (hE : E = sr2lnkrtTuChAE B0 z)
    (hd : d + 3 < lim.depth)
    (hnMK : z.nMK = nF * z.nI)
    {ent : List IncFactor × ℕ}
    {Γ : Sr2lnklGeo ent}
    (Y : Sr2lnkdSplit Γ)
    (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g)
    {FT FF FI : Sr2lnkrexrF}
    {wm X : ℕ}
    (HF : Sr2lnkretxH Y FT FF FI Λ ks wm)
    (hKc : h.Kc = Γ.Kc)
    (hp : Pg[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h 0 0 0).length))
    (hfp : Pg[fp]? = some (sr2lake3FillBody q))
    (hq : Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog
      (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL h 0 0 0).length
        (sr2lnkrtTuChAMkxB FT FF FI Λ (sr2lnkrtTuHvL h 0 0 0).length))))
    (hdiv : Pg[iDiv]? = some srDivNatBody)
    (hpow : Pg[iPow]? = some paPow2Body)
    (hlog : Pg[iLog]? = some srLog2Body)
    (hbe : sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL h 0 0 0).length
        (sr2lnkrtTuChAMkxB FT FF FI Λ (sr2lnkrtTuHvL h 0 0 0).length) ∈ Ds)
    (N2 : Sr2lnkrtTuFNumX W S Zb nF z.nI X
      (sr2lnkretxM (h.t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G h.t FT.wl.length FF.wl.length
        FI.wl.length wm (sr2lnkretxBT Y h.t).prod (sr2lnkretxBF Y h.t).prod (sr2lnkretxBI Y h.t).prod X))
    {mkX : ℕ → ℕ → ℕ}
    (hmkX : ∀ κ g, mkX κ g = Y.tagIx h.t (sr2lnktMk Y h.t κ g))
    (pre : List Sr2lnkrtTuChATab) :
    Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      (sr2lnkrtTuAsTLFsMkx B0 z h p mkX
        (sr2lnkrtTuChAMkxT X (sr2lnkretxT (h.t * Λ.G * Γ.Kc * 2) FT.wl.length FF.wl.length
            FI.wl.length wm (sr2lnkretxBF Y h.t).prod (sr2lnkretxBI Y h.t).prod X))) pre :=
  sr2lnkrtTuAsGXF_mkx ex hex N hh C hlim hword hE hd hnMK Y hZ HF hKc hp hfp hq hdiv hpow hlog hbe N2 hmkX pre

/-- **The MKT stage** on the literal record. -/
theorem sr2lnkrtTuAsGXTLF_mkt
    (N : Sr2lnkrtTuFNum W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    {lim : Limits}
    {Pg : Program}
    {p d fp q iDiv iPow iLog E : ℕ}
    {μ0 : ℕ → ℤ}
    {Λ : Sr2lnkrexrL}
    {h : Sr2lnkrtTuHv}
    {ks dg : ℕ → ℕ}
    {Dm : ℕ}
    (hh : h = sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex)
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    (hlim : lim.space = S)
    (hword : lim.word = W)
    (hE : E = sr2lnkrtTuChAE B0 z)
    (hd : d + 3 < lim.depth)
    (hnMK : z.nMK = nF * z.nI)
    {ent : List IncFactor × ℕ}
    {Γ : Sr2lnklGeo ent}
    (Y : Sr2lnkdSplit Γ)
    {FT FA : Sr2lnkrexrF}
    {wm X : ℕ}
    (hbA : FA.bs Λ h.t h.Kc ks = sr2lnkrtEdStBA (Γ := Γ) h.t)
    (hbT : FT.bs Λ h.t h.Kc ks = sr2lnklBs h.t (sr2lnklG ent) Γ.Kc 2 Y.rT)
    (hT : FT.nk = 2)
    (hA : FA.nk = 5)
    (hwA : ∀ y ∈ FA.wl, y ≤ wm)
    (hwT : ∀ y ∈ FT.wl, y ≤ wm)
    (hmk : ∀ i < h.nF * h.nI, Γ.tag h.t (sr2lnktMk Y h.t (i / h.nI) (i % h.nI)) =
      sr2lnktMk Y h.t (i / h.nI) (i % h.nI))
    (hxX : ∀ i < h.nF * h.nI, Y.tagIx h.t (sr2lnktMk Y h.t (i / h.nI) (i % h.nI)) ≤ X)
    (hp : Pg[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h 0 0 0).length))
    (hfp : Pg[fp]? = some (sr2lake3FillBody q))
    (hq : Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog
      (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL h 0 0 0).length
        (sr2lnkrtTuChAMktB FT FA Λ (sr2lnkrtTuHvL h 0 0 0).length))))
    (hdiv : Pg[iDiv]? = some srDivNatBody)
    (hpow : Pg[iPow]? = some paPow2Body)
    (hlog : Pg[iLog]? = some srLog2Body)
    (hbe : sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL h 0 0 0).length
        (sr2lnkrtTuChAMktB FT FA Λ (sr2lnkrtTuHvL h 0 0 0).length) ∈ Ds)
    (N2 : Sr2lnkrtTuFNumT W S Zb X
      (sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t FA.wl.length
        FT.wl.length wm (FA.bs Λ h.t h.Kc ks).prod (FT.bs Λ h.t h.Kc ks).prod X))
    {mkT mkX : ℕ → ℕ → ℕ}
    (hmkT : ∀ κ g, mkT κ g = sr2lnktMk Y h.t κ g)
    (hmkX : ∀ κ g, mkX κ g = Y.tagIx h.t (sr2lnktMk Y h.t κ g))
    (pre : List Sr2lnkrtTuChATab)
    (hmX : (sr2lnkrtTuLayMKX B0 z, z.nMK, fun i => mkX (i / h.nI) (i % h.nI)) ∈ pre) :
    Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      (sr2lnkrtTuAsTLFsMkt B0 z h p mkT
        (200 + sr2lnkrtEdTtLT (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) FA.wl.length
            FT.wl.length wm X (FA.bs Λ h.t h.Kc ks).prod (FT.bs Λ h.t h.Kc ks).prod)) pre :=
  sr2lnkrtTuAsGXF_mkt ex hex N hh C hlim hword hE hd hnMK Y hbA hbT hT hA hwA hwT hmk hxX hp hfp hq hdiv hpow hlog hbe N2 hmkT hmkX pre hmX

end Stage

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
# GX8: TLF wbS nbS sixS at the ex-header
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Stage

variable {W : ℤ} {S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz}
  {Ds : List Sr2lnkrexE}
variable (ex : ℕ → ℕ) (hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W)
include hex

/-- **A six-column stage** with `dw τ ≤ S`. -/
theorem sr2lnkrtTuAsGXTLF_sixS (N : Sr2lnkrtTuFNum W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    {lim : Limits} {Pg : Program} {d E : ℕ} {μ0 : ℕ → ℤ} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0
      (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ks dg Dm)
    (hlim : lim.space = S) (hword : lim.word = W) (hE : E = sr2lnkrtTuChAE B0 z) (hd : d + 3 < lim.depth)
    {p fp q iDiv iPow iLog A : ℕ} {body : Sr2lnkrexE} {V : ℕ → ℕ → ℕ → ℕ} {val : ℕ → ℕ} {tb : ℕ}
    (hVv : ∀ i < z.nT, V i 0 0 = val i)
    (hA1 : sr2lnkrtTuChAID B0 z + (z.nT + 1) ≤ A) (hA2 : A + z.nT ≤ sr2lnkrtTuChAONES B0 z)
    {xv κv bv lv dw k1 : ℕ → ℕ}
    (hxZ : ∀ τ, xv τ ≤ Zb) (hκZ : ∀ τ, κv τ ≤ Zb) (hbZ : ∀ τ, bv τ ≤ Zb) (hlZ : ∀ τ, lv τ ≤ Zb)
    (hdZ : ∀ τ, dw τ ≤ S) (h1Z : ∀ τ, k1 τ ≤ Zb)
    (pre : List Sr2lnkrtTuChATab)
    (hmID : (sr2lnkrtTuChAID B0 z, z.nT + 1, fun i => i) ∈ pre)
    (hmx : (sr2lnkrtTuLayCx B0 z, z.nT, xv) ∈ pre) (hmk : (sr2lnkrtTuLayCk B0 z, z.nT, κv) ∈ pre)
    (hmb : (sr2lnkrtTuLayCb B0 z, z.nT, bv) ∈ pre) (hml : (sr2lnkrtTuLayCl B0 z, z.nT, lv) ∈ pre)
    (hmd : (sr2lnkrtTuLayCd B0 z, z.nT, dw) ∈ pre) (hm1 : (sr2lnkrtTuLayCk1 B0 z, z.nT, k1) ∈ pre)
    (hp : Pg[p]? = some (sr2lake3sStBody fp sr2lnkrtTuLayK))
    (hfp : Pg[fp]? = some (sr2lake3FillBody q))
    (hq : Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuAsHSixE body)))
    (hdiv : Pg[iDiv]? = some srDivNatBody) (hpow : Pg[iPow]? = some paPow2Body)
    (hlog : Pg[iLog]? = some srLog2Body)
    (hbe : sr2lnkrtTuAsHSixE body ∈ Ds)
    (hb : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ pre, t ∈ done) →
      Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D A z.nT B0 sr2lnkrtTuLayK
        (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex)
          (sr2lnkrtTuChAID B0 z) z.nT 1) μ z.nT 1
        (fun c => c) (fun τ => [xv τ, κv τ, bv τ, lv τ, dw τ, k1 τ])
        fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν body env (V τ ρ f) tb) :
    Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      (sr2lnkrtTuAsTLFsSix B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) p A val tb) pre := by
  intro done hm hgood
  have hZ := N.one
  have hc' : ∀ x, x ≤ S → (x : ℤ) ≤ lim.word := fun x hx => by rw [hword]; exact N.cast (by omega)
  have hDe := N.hD _ hbe
  have hc : ∀ x, x ≤ Zb → (x : ℤ) ≤ lim.word := fun x hx => by rw [hword]; exact N.cast (by omega)
  have hE' : E = sr2lnkrtTuChAE B0 z := hE
  have hEZ : sr2lnkrtTuChAE B0 z + 2 * z.nT + 2 ≤ S + 4000 * Zb := by
    have := N.aE; have := N.znT; omega
  have hW6 : ((lim.space + 16 * (2 * z.nT + z.nT + 8) : ℕ) : ℤ) ≤ lim.word := by
    rw [hlim, hword]; exact N.cast (by have := N.znT; omega)
  have hIDS : sr2lnkrtTuChAID B0 z ≤ S := by
    have := N.aE
    have hWB : sr2lnkrtTuLayWB B0 z = sr2lnkrtTuLayDWE B0 z + z.nE * z.nW + (5 * z.nT + 2) := rfl
    have hID : sr2lnkrtTuChAID B0 z = sr2lnkrtTuLayDWE B0 z + z.nE * z.nW := rfl
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := sr2lnkrtTuLay_mono B0 z
    simp only [sr2lnkrtTuChAE] at this
    omega
  have := sr2lnkrtTuChAS_six (lim := lim) (P := Pg) (d := d) (PB := PB) (D := D) (B0 := B0) (E := E) (μ0 := μ0) (z := z)
    (h := sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGX_ctx_ex C ex) rfl hE rfl rfl rfl rfl rfl rfl
    hVv hA1 hA2 (done := done) (hm _ hmID) (hm _ hmx) (hm _ hmk) (hm _ hmb) (hm _ hml) (hm _ hmd) (hm _ hm1)
    (fun t ht => hgood t ht) (by rw [sr2lnkrtTuHvL_len]; exact hp) hfp hq hdiv hpow hlog hDe
    (by rw [hlim]; exact N.hPD) (N.hsw hlim hword) hd
    (by rw [hword]; exact sr2lnkrtTuAsGX_Nhv N hex hIDS N.znT N.one)
    hW6 N.hnT1 (M := S + 4000 * Zb) (by rw [hword]; exact N.cast le_rfl) (by omega)
    (fun τ => hc _ (hxZ τ)) (fun τ => hc _ (hκZ τ)) (fun τ => hc _ (hbZ τ)) (fun τ => hc _ (hlZ τ))
    (fun τ => hc' _ (hdZ τ)) (fun τ => hc _ (h1Z τ)) (fun μ hx hh => hb μ hx done hm hh)
  exact this

/-- **The WB stage** with `dw τ ≤ S`. -/
theorem sr2lnkrtTuAsGXTLF_wbS
    (N : Sr2lnkrtTuFNum W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    {lim : Limits}
    {Pg : Program}
    {p d fp q iDiv iPow iLog E : ℕ}
    {μ0 : ℕ → ℤ}
    {Λ : Sr2lnkrexrL}
    {h : Sr2lnkrtTuHv}
    {ks dg : ℕ → ℕ}
    {Dm : ℕ}
    (hh : h = sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex)
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    (hlim : lim.space = S)
    (hword : lim.word = W)
    (hE : E = sr2lnkrtTuChAE B0 z)
    (hd : d + 3 < lim.depth)
    {nb Wn Nn Cb R M tT tE tP Wm : ℕ}
    (N2 : Sr2lnkrtTuFNumM W S Zb z.nW z.totW nb Wn Nn Cb R M Wm)
    (hMd1 : 16 * (Wm + 2 ^ Wn + Nn + 4) + Wn + S + z.nW + 2 ≤ M)
    {eT eE eP : ℕ → ℕ → Sr2lnkrexE}
    {cr : ℕ → ℕ}
    (hoff : sr2lnkrtTuXpV cr (fun _ => 1) z.nT = z.totW)
    (hp : Pg[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h h.O h.nT h.nW).length))
    (hfp : Pg[fp]? = some (sr2lake3FillBody q))
    (hq : Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn eT eE eP)))))
    (hdiv : Pg[iDiv]? = some srDivNatBody)
    (hpow : Pg[iPow]? = some paPow2Body)
    (hlog : Pg[iLog]? = some srLog2Body)
    (hbe : (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn eT eE eP))) ∈ Ds)
    {xv κv lv dw k1 : ℕ → ℕ}
    {bb : ℕ → Bool}
    {wd : ℕ → ℕ → ℕ}
    {T E' Pm : ℕ → ℕ → Bool}
    {vT vE vP : ℕ → ℕ → ℕ}
    (hxZ : ∀ τ, xv τ ≤ Zb)
    (hκZ : ∀ τ, κv τ ≤ Zb)
    (hlZ : ∀ τ, lv τ ≤ Zb)
    (hdZ : ∀ τ, dw τ ≤ S)
    (h1Z : ∀ τ, k1 τ ≤ Zb)
    (pre : List Sr2lnkrtTuChATab)
    (hmOW : (sr2lnkrtTuLayOW B0, z.nT + 1, (sr2lnkrtTuXpV cr fun _ => 1)) ∈ pre)
    (hmx : (sr2lnkrtTuLayCx B0 z, z.nT, xv) ∈ pre)
    (hmk : (sr2lnkrtTuLayCk B0 z, z.nT, κv) ∈ pre)
    (hmb : (sr2lnkrtTuLayCb B0 z, z.nT, fun τ => if bb τ then 1 else 0) ∈ pre)
    (hml : (sr2lnkrtTuLayCl B0 z, z.nT, lv) ∈ pre)
    (hmd : (sr2lnkrtTuLayCd B0 z, z.nT, dw) ∈ pre)
    (hm1 : (sr2lnkrtTuLayCk1 B0 z, z.nT, k1) ∈ pre)
    {dweV : ℕ → ℕ}
    {qf : ℕ → ℕ}
    (hmDWE : (sr2lnkrtTuLayDWE B0 z, z.nE * z.nW, dweV) ∈ pre)
    (hqf : ∀ τ < z.nT, qf τ < z.nE)
    (hdw : ∀ τ < z.nT, dw τ = sr2lnkrtTuLayDWE B0 z + qf τ * z.nW)
    (hwdv : ∀ τ < z.nT, ∀ i < z.nW, wd τ i = dweV (qf τ * z.nW + i))
    (hT0 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ pre, t ∈ done) → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D h.WB (z.nW * z.totW) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h h.O h.nT h.nW) μ h.nT h.nW (sr2lnkrtTuXpV cr fun _ => 1)
        (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
        fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eT env Nn (vT τ) tT)
    (hE0 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ pre, t ∈ done) → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D h.WB (z.nW * z.totW) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h h.O h.nT h.nW) μ h.nT h.nW (sr2lnkrtTuXpV cr fun _ => 1)
        (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
        fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eE env Nn (vE τ) tE)
    (hP6 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ pre, t ∈ done) → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D h.WB (z.nW * z.totW) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h h.O h.nT h.nW) μ h.nT h.nW (sr2lnkrtTuXpV cr fun _ => 1)
        (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ, dw τ, k1 τ])
        fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eP env Nn (vP τ) tP)
    (hTv : ∀ τ < z.nT, ∀ p < Nn, vT τ p = if T τ p then 1 else 0)
    (hEv : ∀ τ < z.nT, ∀ p < Nn, vE τ p = if E' τ p then 1 else 0)
    (hPv : ∀ τ < z.nT, ∀ p < Nn, vP τ p = if Pm τ p then 1 else 0)
    (hwm : ∀ τ < z.nT, ∀ i < z.nW, wd τ i ≤ Wm)
    (hCb : ∀ τ < z.nT, ((Finset.range Nn).filter fun q =>
      sr2lnkrtTuWbIR (bb τ) (T τ q) (E' τ q) (Pm τ q) = true).card ≤ Cb)
    (hρ : ∀ τ < z.nT, ∀ ρ < (sr2lnkrtTuXpV cr fun _ => 1) (τ + 1) - (sr2lnkrtTuXpV cr fun _ => 1) τ, ρ ≤ R) :
    Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      (sr2lnkrtTuAsTLFsWb B0 z h p cr (sr2lnkrtTuWbVf Wn bb T E' Pm wd) nb (sr2lnkrtTuWbTf Wn Nn Wm Cb R tT tE tP)) pre := by
  subst hh
  intro done hm hgood
  have hOk := N.one
  have hc' : ∀ x, x ≤ S → (x : ℤ) ≤ lim.word := fun x hx => by rw [hword]; exact N.cast (by omega)
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17⟩ := sr2lnkrtTuAsF_lay_le B0 z
  have hc : ∀ x, x ≤ Zb → (x : ℤ) ≤ lim.word := fun x hx => by rw [hword]; exact N.cast (by omega)
  have hEE : sr2lnkrtTuChAE B0 z ≤ S := N.aE
  have := N.znT; have := N.znW; have := N2.hnbZ; have := N2.hMS; have := N2.hM'
  have hMc : (M : ℤ) ≤ lim.word := by rw [hword]; exact N.cast (by omega)
  refine sr2lnkrtTuChAS_wb (lim := lim) (P := Pg) (d := d) (PB := PB) (D := D) (B0 := B0) (E := E) (μ0 := μ0) (z := z)
    C rfl hE rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (n := z.nW * z.totW) rfl (fun a b hab => sr2lnkrtTuXp_mono cr (fun _ => 1) hab) (by simp [sr2lnkrtTuXpV]) hoff hp hfp hq hdiv hpow hlog
    N2.one N2.hnb N2.hdvn N2.hm (N.hD _ hbe) (by rw [hlim]; exact N.hPD) (N.hsw hlim hword) hd
    (by rw [hword]; exact sr2lnkrtTuAsGX_Nhv N hex (off := sr2lnkrtTuLayOW B0) (m := z.nT) (dv := z.nW) (by omega) N.znT N.znW) ?_ hMc (by clear * - hEE N2 N; have := N.znT; have := N2.hM'; omega)
    (fun τ => hc _ (hxZ τ)) (fun τ => hc _ (hκZ τ)) (fun τ => ?_) (fun τ => hc _ (hlZ τ)) (fun τ => hc' _ (hdZ τ))
    (fun τ => hc _ (h1Z τ)) (done := done) (hm _ hmOW) (hm _ hmx) (hm _ hmk) (hm _ hmb) (hm _ hml) (hm _ hmd) (hm _ hm1)
    (hm _ hmDWE) hqf hdw hwdv (fun t' ht => hgood t' ht) (fun μ hx hhd => hT0 μ hx done hm hhd)
    (fun μ hx hhd => hE0 μ hx done hm hhd) (fun μ hx hhd => hP6 μ hx done hm hhd) hTv hEv hPv ?_ N2.hN hwm
    (fun τ hτ => ?_) N2.hW1 N2.hdvN hCb hρ N2.hM
  · rw [hlim, hword]; exact N.cast (x := S + 16 * (2 * nb + z.nT + 8)) (by have := N2.hnbZ; have := N.znT; omega)
  · apply hc; split <;> omega
  · rw [hword]; have := N.cast (x := 1) (by omega); exact_mod_cast this
  · have := hdZ τ; have := hMd1
    show 16 * (Wm + 2 ^ Wn + Nn + 4) + Wn + dw τ + z.nW + 2 ≤ M
    omega

/-- **The NB stage** with `dw τ ≤ S`. -/
theorem sr2lnkrtTuAsGXTLF_nbS
    (N : Sr2lnkrtTuFNum W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    {lim : Limits}
    {Pg : Program}
    {p d fp q iDiv iPow iLog E : ℕ}
    {μ0 : ℕ → ℤ}
    {Λ : Sr2lnkrexrL}
    {h : Sr2lnkrtTuHv}
    {ks dg : ℕ → ℕ}
    {Dm : ℕ}
    (hh : h = sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex)
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    (hlim : lim.space = S)
    (hword : lim.word = W)
    (hE : E = sr2lnkrtTuChAE B0 z)
    (hd : d + 3 < lim.depth)
    {nb Wn Nn Cb R M tT tE tP tR Wm : ℕ}
    (N2 : Sr2lnkrtTuFNumM W S Zb z.nW z.totN nb Wn Nn Cb R M Wm)
    (hMd1 : 16 * (Wm + 2 ^ Wn + Nn + 4) + Wn + S + z.nW + 2 ≤ M)
    {eT eE eP eR : ℕ → ℕ → Sr2lnkrexE}
    {cn : ℕ → ℕ}
    (hoff : sr2lnkrtTuXpV cn (fun _ => 1) z.nT = z.totN)
    (hp : Pg[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h h.NO h.nT h.nW).length))
    (hfp : Pg[fp]? = some (sr2lake3FillBody q))
    (hq : Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn eT eE eP eR)))))
    (hdiv : Pg[iDiv]? = some srDivNatBody)
    (hpow : Pg[iPow]? = some paPow2Body)
    (hlog : Pg[iLog]? = some srLog2Body)
    (hbe : (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn eT eE eP eR))) ∈ Ds)
    {xv κv lv dw k1 : ℕ → ℕ}
    {bb : ℕ → Bool}
    {wd : ℕ → ℕ → ℕ}
    {T E' Pm Rm : ℕ → ℕ → Bool}
    {vT vE vP vR : ℕ → ℕ → ℕ}
    (hxZ : ∀ τ, xv τ ≤ Zb)
    (hκZ : ∀ τ, κv τ ≤ Zb)
    (hlZ : ∀ τ, lv τ ≤ Zb)
    (hdZ : ∀ τ, dw τ ≤ S)
    (h1Z : ∀ τ, k1 τ ≤ Zb)
    (pre : List Sr2lnkrtTuChATab)
    (hmOW : (sr2lnkrtTuLayON B0 z, z.nT + 1, (sr2lnkrtTuXpV cn fun _ => 1)) ∈ pre)
    (hmx : (sr2lnkrtTuLayCx B0 z, z.nT, xv) ∈ pre)
    (hmk : (sr2lnkrtTuLayCk B0 z, z.nT, κv) ∈ pre)
    (hmb : (sr2lnkrtTuLayCb B0 z, z.nT, fun τ => if bb τ then 1 else 0) ∈ pre)
    (hml : (sr2lnkrtTuLayCl B0 z, z.nT, lv) ∈ pre)
    (hmd : (sr2lnkrtTuLayCd B0 z, z.nT, dw) ∈ pre)
    (hm1 : (sr2lnkrtTuLayCk1 B0 z, z.nT, k1) ∈ pre)
    {dweV : ℕ → ℕ}
    {qf : ℕ → ℕ}
    (hmDWE : (sr2lnkrtTuLayDWE B0 z, z.nE * z.nW, dweV) ∈ pre)
    (hqf : ∀ τ < z.nT, qf τ < z.nE)
    (hdw : ∀ τ < z.nT, dw τ = sr2lnkrtTuLayDWE B0 z + qf τ * z.nW)
    (hwdv : ∀ τ < z.nT, ∀ i < z.nW, wd τ i = dweV (qf τ * z.nW + i))
    (hT0 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ pre, t ∈ done) → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D h.NB (z.nW * z.totN) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h h.NO h.nT h.nW) μ h.nT h.nW (sr2lnkrtTuXpV cn fun _ => 1)
        (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
        fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eT env Nn (vT τ) tT)
    (hE0 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ pre, t ∈ done) → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D h.NB (z.nW * z.totN) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h h.NO h.nT h.nW) μ h.nT h.nW (sr2lnkrtTuXpV cn fun _ => 1)
        (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
        fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eE env Nn (vE τ) tE)
    (hP6 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ pre, t ∈ done) → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D h.NB (z.nW * z.totN) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h h.NO h.nT h.nW) μ h.nT h.nW (sr2lnkrtTuXpV cn fun _ => 1)
        (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ, dw τ, k1 τ])
        fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eP env Nn (vP τ) tP)
    (hR0 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ pre, t ∈ done) → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D h.NB (z.nW * z.totN) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h h.NO h.nT h.nW) μ h.nT h.nW (sr2lnkrtTuXpV cn fun _ => 1)
        (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
        fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eR env Nn (vR τ) tR)
    (hTv : ∀ τ < z.nT, ∀ p < Nn, vT τ p = if T τ p then 1 else 0)
    (hEv : ∀ τ < z.nT, ∀ p < Nn, vE τ p = if E' τ p then 1 else 0)
    (hPv : ∀ τ < z.nT, ∀ p < Nn, vP τ p = if Pm τ p then 1 else 0)
    (hRv : ∀ τ < z.nT, ∀ p < Nn, vR τ p = if Rm τ p then 1 else 0)
    (hwm : ∀ τ < z.nT, ∀ i < z.nW, wd τ i ≤ Wm)
    (hCb : ∀ τ < z.nT, ((Finset.range Nn).filter fun q =>
      sr2lnkrtTuNbIR (bb τ) (T τ q) (E' τ q) (Pm τ q) (Rm τ q) = true).card ≤ Cb)
    (hρ : ∀ τ < z.nT, ∀ ρ < (sr2lnkrtTuXpV cn fun _ => 1) (τ + 1) - (sr2lnkrtTuXpV cn fun _ => 1) τ, ρ ≤ R) :
    Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      (sr2lnkrtTuAsTLFsNb B0 z h p cn (sr2lnkrtTuNbVf Wn bb T E' Pm Rm wd) nb (sr2lnkrtTuNbTf Wn Nn Wm Cb R tT tE tP tR)) pre := by
  subst hh
  intro done hm hgood
  have hOk := N.one
  have hc' : ∀ x, x ≤ S → (x : ℤ) ≤ lim.word := fun x hx => by rw [hword]; exact N.cast (by omega)
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17⟩ := sr2lnkrtTuAsF_lay_le B0 z
  have hc : ∀ x, x ≤ Zb → (x : ℤ) ≤ lim.word := fun x hx => by rw [hword]; exact N.cast (by omega)
  have hEE : sr2lnkrtTuChAE B0 z ≤ S := N.aE
  have := N.znT; have := N.znW; have := N2.hnbZ; have := N2.hMS; have := N2.hM'
  have hMc : (M : ℤ) ≤ lim.word := by rw [hword]; exact N.cast (by omega)
  refine sr2lnkrtTuChAS_nb (lim := lim) (P := Pg) (d := d) (PB := PB) (D := D) (B0 := B0) (E := E) (μ0 := μ0) (z := z)
    C rfl hE rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (n := z.nW * z.totN) rfl (fun a b hab => sr2lnkrtTuXp_mono cn (fun _ => 1) hab) (by simp [sr2lnkrtTuXpV]) hoff hp hfp hq hdiv hpow hlog
    N2.one N2.hnb N2.hdvn N2.hm (N.hD _ hbe) (by rw [hlim]; exact N.hPD) (N.hsw hlim hword) hd
    (by rw [hword]; exact sr2lnkrtTuAsGX_Nhv N hex (off := sr2lnkrtTuLayON B0 z) (m := z.nT) (dv := z.nW) (by omega) N.znT N.znW) ?_ hMc (by clear * - hEE N2 N; have := N.znT; have := N2.hM'; omega)
    (fun τ => hc _ (hxZ τ)) (fun τ => hc _ (hκZ τ)) (fun τ => ?_) (fun τ => hc _ (hlZ τ)) (fun τ => hc' _ (hdZ τ))
    (fun τ => hc _ (h1Z τ)) (done := done) (hm _ hmOW) (hm _ hmx) (hm _ hmk) (hm _ hmb) (hm _ hml) (hm _ hmd) (hm _ hm1)
    (hm _ hmDWE) hqf hdw hwdv (fun t' ht => hgood t' ht) (fun μ hx hhd => hT0 μ hx done hm hhd)
    (fun μ hx hhd => hE0 μ hx done hm hhd) (fun μ hx hhd => hP6 μ hx done hm hhd) (fun μ hx hhd => hR0 μ hx done hm hhd) hTv hEv hPv hRv ?_ N2.hN hwm
    (fun τ hτ => ?_) N2.hW1 N2.hdvN hCb hρ N2.hM
  · rw [hlim, hword]; exact N.cast (x := S + 16 * (2 * nb + z.nT + 8)) (by have := N2.hnbZ; have := N.znT; omega)
  · apply hc; split <;> omega
  · rw [hword]; have := N.cast (x := 1) (by omega); exact_mod_cast this
  · have := hdZ τ; have := hMd1
    show 16 * (Wm + 2 ^ Wn + Nn + 4) + Wn + dw τ + z.nW + 2 ≤ M
    omega

end Stage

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
# Nested kind RAM, wTups package: prologue composition (`ModSr2LayNestedKindRamTuAsTD15a`)

Prefix `sr2lnkrtTuAsTD15`. Agent TD15, 2026-12-24.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light



theorem sr2lnkrtTuAsTD15_seq {lim : Limits} {P : Program} {d : ℕ} {s1 s2 : Stmt} {σ : State} {T1 T2 : ℕ} {Q : State → Prop}
    (h : Ends lim P d s1 σ T1 (fun σ' => Ends lim P d s2 σ' T2 Q)) : Ends lim P d (s1 ;; s2) σ (T1 + T2) Q := by
  refine Ends.next T1 ?_ (by omega)
  have e : T1 + T2 - T1 = T2 := by omega
  rw [e]; exact h


    




theorem sr2lnkrtTuAsTD15_TVals_slot (q : Sr2lnkrtTuAsTDQTIn) (i : ℕ) (hi : i ∈ sr2lnkrtTuAsTDQTSlots) :
    sr2lnkrtTuAsTDQTVals q (55 + i) = sr2lnkrtTuAsTDQTVal q i := by
  simp only [sr2lnkrtTuAsTDQTSlots, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

theorem sr2lnkrtTuAsTD15_UVals_slot (q : Sr2lnkrtTuAsTDQUIn) (i : ℕ) (hi : i ∈ sr2lnkrtTuAsTDQUSlots) :
    sr2lnkrtTuAsTDQUVals q (55 + i) = sr2lnkrtTuAsTDQUVal q i := by
  simp only [sr2lnkrtTuAsTDQUSlots, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

theorem sr2lnkrtTuAsTD15_Tdest (c nGc Wc x : ℕ) (hx : x ∈ (sr2lnkrtTuAsTDQTSets c nGc Wc).map Prod.fst) :
    c + 60 ≤ x ∧ x ≤ c + 150 := by
  simp only [sr2lnkrtTuAsTDQTSets, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
  omega

theorem sr2lnkrtTuAsTD15_Udest (c nGc x : ℕ) (hx : x ∈ (sr2lnkrtTuAsTDQUSets c nGc).map Prod.fst) :
    (c + 102 ≤ x ∧ x ≤ c + 108) ∨ (c + 151 ≤ x ∧ x ≤ c + 160) := by
  simp only [sr2lnkrtTuAsTDQUSets, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
  omega


theorem sr2lnkrtTuAsTD15_slotT_mem (c nGc Wc i : ℕ) (hi : i ∈ sr2lnkrtTuAsTDQTSlots) :
    c + (55 + i) ∈ (sr2lnkrtTuAsTDQTSets c nGc Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c :=
  RamLib.relList_mem_of_keys (L := fun c => (sr2lnkrtTuAsTDQTSets c nGc Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c)
    (L0 := (sr2lnkrtTuAsTDQTSets 0 0 0).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown 0)
    (K := sr2lnkrtTuAsTDQTSlots.map (55 + ·))
    (fun _ => by simp only [sr2lnkrtTuAsTDQTSets, sr2lnkrtTuAsTDQTKnown, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, Nat.zero_add]) (by decide +kernel) (List.mem_map_of_mem hi)

theorem sr2lnkrtTuAsTD15_slotU_mem (c nGc i : ℕ) (hi : i ∈ sr2lnkrtTuAsTDQUSlots) :
    c + (55 + i) ∈ (sr2lnkrtTuAsTDQUSets c nGc).map Prod.fst ++ sr2lnkrtTuAsTDQUKnown c := by
  simp only [sr2lnkrtTuAsTDQUSlots, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [sr2lnkrtTuAsTDQUSets, sr2lnkrtTuAsTDQUKnown]





theorem sr2lnkrtTuAsTD15_TU_disj (c : ℕ) (q : Sr2lnkrtTuAsTDQTIn) (nGc : ℕ) (x : ℕ)
    (hx : x ∈ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c) :
    x ∉ (sr2lnkrtTuAsTDQUSets c nGc).map Prod.fst := by
  intro hU
  have := sr2lnkrtTuAsTD15_Udest c nGc x hU
  simp only [List.mem_append, sr2lnkrtTuAsTDQTSets, sr2lnkrtTuAsTDQTKnown, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hx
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
# TP9a: the split local-argument front `pF` = Rep ;; stages 0..13 ;; fixups ;; stages 14..18 (`ModSr2LayNestedKindRamTuAsTP9a`)

Prefix `sr2lnkrtTuAsTP9`. Agent TP9, 2026-12-24.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsTP9_ext_mono {PB D B0 E E1 : ℕ} {μ0 μ : ℕ → ℤ} (h : E1 ≤ E)
    (hx : Sr2lnkrtTuExt PB D B0 E1 μ0 μ) : Sr2lnkrtTuExt PB D B0 E μ0 μ :=
  fun x hx1 hx2 => hx x hx1 (by rcases hx2 with h2 | h2 <;> [left; right] <;> omega)

theorem sr2lnkrtTuAsTP9_GYStmt_congr (fin : Stmt) :
    ∀ (L L' : List Sr2lnkrtTuChAStg) (J : List (List ℕ)), L.map Sr2lnkrtTuChAStg.p = L'.map Sr2lnkrtTuChAStg.p →
      sr2lnkrtTuAsGYStmt fin L J = sr2lnkrtTuAsGYStmt fin L' J
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | s :: L, s' :: L', J, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    cases J with
    | nil => rfl
    | cons j J =>
      simp only [sr2lnkrtTuAsGYStmt, h.1]
      rw [sr2lnkrtTuAsTP9_GYStmt_congr fin L L' J h.2]


theorem sr2lnkrtTuAsTP9_seq {lim : Limits} {P : Program} {d : ℕ} {s1 s2 : Stmt} {σ : State} {T1 T2 : ℕ} {Q : State → Prop}
    (h : Ends lim P d s1 σ T1 (fun σ' => Ends lim P d s2 σ' T2 Q)) : Ends lim P d (s1 ;; s2) σ (T1 + T2) Q := by
  refine Ends.next T1 ?_ (by omega)
  have e : T1 + T2 - T1 = T2 := by omega
  rw [e]; exact h

/-- **The split front, abstract.** `Rep` call, stages `L1` (provisional records, layout end `E1`), the fixup sets `fl`, stages `L2` (real records, layout end `E`). -/
theorem sr2lnkrtTuAsTP9_ends {lim : Limits} {P : Program} {d PB D B0 E E1 : ℕ} {μ0 : ℕ → ℤ}
    (hd : d < lim.depth) (hW0 : (0 : ℤ) ≤ lim.word) (hEE : E1 ≤ E)
    (L1 L2 : (ℕ → ℕ) → List Sr2lnkrtTuChAStg) (Lp1 Lp2 : List Sr2lnkrtTuChAStg)
    (J1 J2 : List (List ℕ)) (pRep : ℕ) (jsRep : List ℕ) (aRep : List ℤ) (Trep : ℕ)
    (Rrep : ℤ → (ℕ → ℤ) → Prop) (tab0 : (ℕ → ℕ) → Sr2lnkrtTuChATab) (QOK : (ℕ → ℕ) → Prop)
    (fl : List (ℕ × Expr)) (Rf : (ℕ → ℕ) → (ℕ → ℤ) → Prop)
    (hRep : Meets lim P pRep (d + 1) aRep μ0 Trep Rrep)
    (hrep : ∀ r μ', Rrep r μ' → ∃ qf, QOK qf ∧ Sr2lnkrtTuExt PB D B0 E1 μ0 μ' ∧ Sr2lnkrtTuChACHolds μ' [tab0 qf])
    (hp1 : ∀ qf, QOK qf → (L1 qf).map Sr2lnkrtTuChAStg.p = Lp1.map Sr2lnkrtTuChAStg.p ∧
      ∀ x, sr2lnkrtTuAsTLT PB x (L1 qf) = sr2lnkrtTuAsTLT PB x Lp1)
    (hp2 : ∀ qf, QOK qf → (L2 qf).map Sr2lnkrtTuChAStg.p = Lp2.map Sr2lnkrtTuChAStg.p ∧
      ∀ x, sr2lnkrtTuAsTLT PB x (L2 qf) = sr2lnkrtTuAsTLT PB x Lp2)
    (loc : ℕ → ℤ) (hlrep : Sr2lnkrtTuAsTDLocs loc jsRep aRep)
    (hloc1 : ∀ qf, QOK qf → Sr2lnkrtTuAsGYLocs PB loc (L1 qf) J1)
    (hok1 : ∀ qf, QOK qf → Sr2lnkrtTuChAC_ok lim P d PB D B0 E1 μ0 (L1 qf) [tab0 qf])
    (hfix : ∀ qf, QOK qf → ∀ (loc' μ' : ℕ → ℤ), (∀ x, x ≠ 0 → loc' x = loc x) → Sr2lnkrtTuExt PB D B0 E1 μ0 μ' →
      Sr2lnkrtTuChACHolds μ' ((L1 qf).reverse.map sr2lnkrtTuChACTab ++ [tab0 qf]) →
      ∃ (tgt : ℕ → ℤ) (known : List ℕ), (∀ x ∈ known, loc' x = tgt x) ∧ sr2lnkrtTuAsTDPOk lim tgt μ' fl known ∧
        ∀ loc'' : ℕ → ℤ, (∀ x ∈ fl.map Prod.fst ++ known, loc'' x = tgt x) → (∀ i, i ∉ fl.map Prod.fst → loc'' i = loc' i) →
          Sr2lnkrtTuAsGYLocs PB loc'' (L2 qf) J2)
    (hok2 : ∀ qf, QOK qf → Sr2lnkrtTuChAC_ok lim P d PB D B0 E μ0 (L2 qf) ((L1 qf).reverse.map sr2lnkrtTuChACTab ++ [tab0 qf]))
    (hpost : ∀ qf, QOK qf → ∀ μ', Sr2lnkrtTuExt PB D B0 E μ0 μ' →
      Sr2lnkrtTuChACHolds μ' ((L2 qf).reverse.map sr2lnkrtTuChACTab ++ ((L1 qf).reverse.map sr2lnkrtTuChACTab ++ [tab0 qf])) →
      Rf qf μ') :
    Ends lim P d (sr2lnkrtTuAsTDCall pRep jsRep ;;
      sr2lnkrtTuAsGYStmt (sr2lnkrtTuAsTDPSets fl ;; sr2lnkrtTuAsGYStmt (.set 0 (k 0)) Lp2 J2) Lp1 J1) ⟨loc, μ0⟩
      (aRep.length + 2 + Trep + sr2lnkrtTuAsTLT PB (sr2lnkrtTuAsTDPCost fl + sr2lnkrtTuAsTLT PB 2 Lp2) Lp1)
      (fun σ => σ.loc 0 = 0 ∧ ∃ qf, QOK qf ∧ Rf qf σ.mem) := by
  refine sr2lnkrtTuAsGY_cons (T2 := sr2lnkrtTuAsTLT PB (sr2lnkrtTuAsTDPCost fl + sr2lnkrtTuAsTLT PB 2 Lp2) Lp1)
    hlrep hRep hd (fun r μ' hR => ?_)
  obtain ⟨qf, hq, hx, hh⟩ := hrep r μ' hR
  obtain ⟨hpa, hpt⟩ := hp1 qf hq
  rw [sr2lnkrtTuAsTP9_GYStmt_congr _ Lp1 (L1 qf) J1 hpa.symm, ← hpt]
  have hlr : ∀ x, x ≠ 0 → Function.update loc 0 r x = loc x := fun x hx0 => Function.update_of_ne hx0 _ _
  refine sr2lnkrtTuAsGY_tail hd (L1 qf) [tab0 qf] J1 (Function.update loc 0 r)
    (sr2lnkrtTuAsGYLocs_update r (hloc1 qf hq)) (hok1 qf hq) ?_ μ' hx hh
  intro loc' hc μ'' hx'' hh''
  obtain ⟨tgt, known, hk, hOk, hL2⟩ := hfix qf hq loc' μ'' (fun x hx0 => by rw [hc x hx0, hlr x hx0]) hx'' hh''
  obtain ⟨hpa2, hpt2⟩ := hp2 qf hq
  refine sr2lnkrtTuAsTP9_seq ?_
  refine sr2lnkrtTuAsTD_sets (tgt := tgt) fl known loc' _ hk hOk ?_
  intro loc'' h1 h2
  rw [sr2lnkrtTuAsTP9_GYStmt_congr _ Lp2 (L2 qf) J2 hpa2.symm, ← hpt2]
  have hxE := sr2lnkrtTuAsTP9_ext_mono hEE hx''
  refine sr2lnkrtTuAsGY_tail hd (L2 qf) _ J2 loc'' (hL2 loc'' h1 h2) (hok2 qf hq) ?_ μ'' hxE hh''
  intro loc3 _ μ3 hx3 hh3
  refine Ends.setLast ?_ (by simp [Expr.Safe]; omega) (by simp [Expr.cost])
  exact ⟨by simp [Expr.val], qf, hq, hpost qf hq μ3 hx3 hh3⟩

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
# TP12a: the front set block (stage constants of the 19 pF stages) (`ModSr2LayNestedKindRamTuAsTP12a`)

Prefix `sr2lnkrtTuAsTP12`. Agent TP12, 2026-12-24.

## INTENDED STATEMENTS (written first; see also the message to main)
Design: the writer (caller) frame calls `pF` with `jsFr = x0idx :: jsRep ++ (TD11J c jFR jPOOL jPB K2 KdF 0).flatten`,
`jsRep = [c+38, c+27, c+25, jPB, c+19]` (= `aRep` = `StArgs REP nE B0 PB [EDGE]` of existing header locals),
`K2` = a free constant region `[K2, K2 + 16*19)` (suggested `K2 = K + 528`, `K` = TD12's region).
The sets `TP12Sets c K2` (19 stages, TD11 field layout: 0 A, 1 n, 2 off, 3 m, 4 dv, 5 X, 6 Y, 7 H) are N-uniform Exprs over the header locals `c+25..c+49` (layout block, z0 values, set by QPro)
and run AFTER QPro, BEFORE `call pFr`.  `z0` = totals-0 provisional size record; `h0` any header with `h0.nT=z0.nT, h0.nW=z0.nW, h0.O=LayOW, h0.NO=LayON, h0.WB=LayWB, h0.NB=LayNB`.
```
TP12F c : List (List (ℕ × Expr))                         -- 19 stages, TLFL order
TP12Kd B0 z h : List TD11Kd                              -- 19 kinds
TP12_ok  : hpost (values of the sets) → TP12Pre → TD11Ok jPB K2 PB loc' h (TLFL B0 z h hb Q qf) (TP12Kd B0 z h) 0
TP12_gy  : Hdr c jFR jPOOL loc' h → .. → GYLocs PB loc' (TLFL ..) (TD11J c jFR jPOOL jPB K2 (TP12Kd ..) 0)
TP12_meets : Ends (PSets (TP12Sets c K2)) ⟨loc, μ⟩ 1500 (Q)    -- post: GYLocs, Hdr, frame (x<K2 ∨ K2+16*19 ≤ x → unchanged)
```
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

def sr2lnkrtTuAsTP12ID (c : ℕ) : Expr := v (c + 45) +' (v (c + 27) *' v (c + 28))
def sr2lnkrtTuAsTP12CR (c : ℕ) : Expr := sr2lnkrtTuAsTP12ID c +' (v (c + 26) +' k 1)
def sr2lnkrtTuAsTP12CN (c : ℕ) : Expr := sr2lnkrtTuAsTP12CR c +' v (c + 26)
def sr2lnkrtTuAsTP12CJ (c : ℕ) : Expr := sr2lnkrtTuAsTP12CN c +' v (c + 26)
def sr2lnkrtTuAsTP12ON (c : ℕ) : Expr := sr2lnkrtTuAsTP12CJ c +' v (c + 26)

/-- The 19 stages of `sr2lnkrtTuAsTLFL`, provisional (totals 0). -/
def sr2lnkrtTuAsTP12F (c : ℕ) : List (List (ℕ × Expr)) :=
  [sr2lnkrtTuAsTD12Hv (sr2lnkrtTuAsTP12ID c) (v (c + 26) +' k 1) (v (c + 25)) (k 0) (k 0) (k 0),
   sr2lnkrtTuAsTD12Hv (sr2lnkrtTuAsTP12ON c) (v (c + 26) +' k 1) (v (c + 25)) (k 0) (k 0) (k 0),
   sr2lnkrtTuAsTD12Hv (v (c + 39)) (v (c + 26)) (v (c + 25)) (k 0) (k 0) (k 0),
   sr2lnkrtTuAsTD12Hv (v (c + 40)) (v (c + 26)) (v (c + 25)) (k 0) (k 0) (k 0),
   sr2lnkrtTuAsTD12Hv (v (c + 41)) (v (c + 26)) (v (c + 25)) (k 0) (k 0) (k 0),
   sr2lnkrtTuAsTD12Hv (v (c + 42)) (v (c + 26)) (v (c + 25)) (k 0) (k 0) (k 0),
   sr2lnkrtTuAsTD12Hv (v (c + 43)) (v (c + 26)) (v (c + 25)) (k 0) (k 0) (k 0),
   sr2lnkrtTuAsTD12Hv (v (c + 44)) (v (c + 26)) (v (c + 25)) (k 0) (k 0) (k 0),
   sr2lnkrtTuAsTD12Hv (sr2lnkrtTuAsTP12CR c) (v (c + 26)) (v (c + 25)) (sr2lnkrtTuAsTP12ID c) (v (c + 26)) (k 1),
   sr2lnkrtTuAsTD12Hv (sr2lnkrtTuAsTP12CN c) (v (c + 26)) (v (c + 25)) (sr2lnkrtTuAsTP12ID c) (v (c + 26)) (k 1),
   sr2lnkrtTuAsTD12Hv (sr2lnkrtTuAsTP12CJ c) (v (c + 26)) (v (c + 25)) (sr2lnkrtTuAsTP12ID c) (v (c + 26)) (k 1),
   sr2lnkrtTuAsTD12Pk (v (c + 35)) (v (c + 26) +' k 1) (v (c + 25)) (sr2lnkrtTuAsTP12CR c) (sr2lnkrtTuAsTP12ON c),
   sr2lnkrtTuAsTD12Pk (v (c + 36)) (v (c + 26) +' k 1) (v (c + 25)) (sr2lnkrtTuAsTP12CN c) (sr2lnkrtTuAsTP12ON c),
   sr2lnkrtTuAsTD12Pk (v (c + 37)) (v (c + 26) +' k 1) (v (c + 25)) (sr2lnkrtTuAsTP12CJ c) (sr2lnkrtTuAsTP12ON c),
   sr2lnkrtTuAsTD12Hv (v (c + 45)) (v (c + 27) *' v (c + 28)) (v (c + 25)) (k 0) (k 0) (k 0),
   sr2lnkrtTuAsTD12Hv (v (c + 46)) (k 0) (v (c + 25)) (v (c + 35)) (v (c + 26)) (v (c + 28)),
   sr2lnkrtTuAsTD12Hv (v (c + 47)) (k 0) (v (c + 25)) (v (c + 36)) (v (c + 26)) (v (c + 28)),
   sr2lnkrtTuAsTD12Hv (v (c + 49)) (v (c + 34)) (v (c + 25)) (k 0) (k 0) (k 0),
   sr2lnkrtTuAsTD12Hv (v (c + 48)) (v (c + 34)) (v (c + 25)) (k 0) (k 0) (k 0)]

def sr2lnkrtTuAsTP12Sets (c K : ℕ) : List (ℕ × Expr) := sr2lnkrtTuAsTD12Flat K 0 (sr2lnkrtTuAsTP12F c)

theorem sr2lnkrtTuAsTP12_F_len (c : ℕ) : (sr2lnkrtTuAsTP12F c).length = 19 := rfl

def sr2lnkrtTuAsTP12Kd (B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) : List Sr2lnkrtTuAsTD11Kd :=
  [.hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0,
   .hv (sr2lnkrtTuChAID B0 z) z.nT 1, .hv (sr2lnkrtTuChAID B0 z) z.nT 1, .hv (sr2lnkrtTuChAID B0 z) z.nT 1,
   .pk (sr2lnkrtTuChACR B0 z) (sr2lnkrtTuChAONES B0 z), .pk (sr2lnkrtTuChACN B0 z) (sr2lnkrtTuChAONES B0 z),
   .pk (sr2lnkrtTuChACJ B0 z) (sr2lnkrtTuChAONES B0 z),
   .hv 0 0 0, .hv h.O h.nT h.nW, .hv h.NO h.nT h.nW, .hv 0 0 0, .hv 0 0 0]

set_option maxRecDepth 100000 in
theorem sr2lnkrtTuAsTP12_cost (c K : ℕ) : sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP12Sets c K) ≤ 1500 := by
  simp [sr2lnkrtTuAsTP12Sets, sr2lnkrtTuAsTD12Flat, sr2lnkrtTuAsTD12Stg, sr2lnkrtTuAsTP12F, sr2lnkrtTuAsTD12Hv,
    sr2lnkrtTuAsTD12Pk, sr2lnkrtTuAsTDPCost, Expr.cost, sr2lnkrtTuAsTP12ID, sr2lnkrtTuAsTP12CR, sr2lnkrtTuAsTP12CN,
    sr2lnkrtTuAsTP12CJ, sr2lnkrtTuAsTP12ON]

set_option maxRecDepth 100000 in
theorem sr2lnkrtTuAsTP12_vars_lt (c : ℕ) : ∀ fs ∈ sr2lnkrtTuAsTP12F c, ∀ p ∈ fs, ∀ x ∈ sr2lnkrtTuAsTDPVars p.2,
    x < c + 170 := by
  simp only [sr2lnkrtTuAsTP12F, sr2lnkrtTuAsTD12Hv, sr2lnkrtTuAsTD12Pk, sr2lnkrtTuAsTP12ID, sr2lnkrtTuAsTP12CR,
    sr2lnkrtTuAsTP12CN, sr2lnkrtTuAsTP12CJ, sr2lnkrtTuAsTP12ON,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, sr2lnkrtTuAsTDPVars, List.mem_append,
    List.mem_singleton, List.append_nil, forall_const]
  simp only [or_imp, forall_and, forall_eq, false_implies, implies_true, and_true, true_and, false_or, and_self, Nat.add_lt_add_iff_left, Nat.reduceLT]

set_option maxRecDepth 100000 in
theorem sr2lnkrtTuAsTP12_fnd (c : ℕ) : ∀ fs ∈ sr2lnkrtTuAsTP12F c, (fs.map Prod.fst).Nodup ∧ ∀ f ∈ fs.map Prod.fst, f < 16 := by
  intro fs hfs
  simp only [sr2lnkrtTuAsTP12F, List.mem_cons, List.not_mem_nil, or_false] at hfs
  rcases hfs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (try simp only [sr2lnkrtTuAsTD12Hv, sr2lnkrtTuAsTD12Pk, List.map_cons, List.map_nil]) <;> decide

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
# TP11a: the fixup set block `fl` of the split front, its cost, the time identity, `Locs` from flat agreement (`ModSr2LayNestedKindRamTuAsTP11a`)

Prefix `sr2lnkrtTuAsTP11`. Agent TP11, 2026-12-24.

## EXACT STATEMENTS (written first)
Frame of `pF` (local-argument): stage `14+k` (k < 5: Dwe, Wb, Nb, Mkx, Mkt) has its argument list `sr2lake3sStArgs A n H PB hv` (length 103 = 4 + LayK) in the locals `b2 + 103*k + i`
(`b2 = 1 + nRep + Σ lens1`; `J2 = sr2lnkrtTuAsTP11Rg b2 (lens of L2)`, identical to TP8's `Rg`).
`sr2lnkrtTuAsTP11fl b2 : List (ℕ × Expr)` = the 25 sets (all expressions read ONLY the 7 stage-15 header cells `b2+108 (nT) +115 (nF) +117 (WB) +118 (O) +119 (nW) +122 (NO) +140 (nI)`
and the memory cells `M (O+nT)` (= totW), `M (NO+nT)` (= totN)):
 hv slots 14 (NB), 19 (INV), 31 (MKT), 32 (MKX) of the five stages (cells `b2+103k+18/+23/+35/+36`), and `n` of Wb/Nb (`b2+104`, `b2+207`), `A` of Nb/Mkx/Mkt (`b2+206`, `b2+309`, `b2+412`):
 NB = WB + nW*totW, MKT = NB + nW*totN, MKX = MKT + nF*nI, INV = MKX + nF*nI + nI*totW + nI*totW (no constants in the code).
* `sr2lnkrtTuAsTP11_cost : TDPCost (fl b2) ≤ 500`.
* `sr2lnkrtTuAsTP11_time`: `TLT PB (PCost fl + TLT PB 2 Lp2) Lp1 = TLT PB 2 (Lp1 ++ Lp2) + PCost fl` (so the whole front time = GX11 time + PCost fl ≤ + 500).
* `sr2lnkrtTuAsTP11_locs_of_flat`: `GYLocs PB loc L (Rg b lens)` from `1 ≤ b` and agreement of `loc (b+i)` with the flat argument list.
* TP11b/c: the `hfix` theorem in TP9b's hypothesis shape (see TP11c docstring).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Consecutive local-index ranges (same recursion as TP8's `Rg`). -/
def sr2lnkrtTuAsTP11Rg : ℕ → List ℕ → List (List ℕ)
  | _, [] => []
  | b, n :: ns => List.range' b n :: sr2lnkrtTuAsTP11Rg (b + n) ns

/-- `M (O+nT)` = totW, read from the stage-15 header cells. -/
def sr2lnkrtTuAsTP11eW (b : ℕ) : Expr := Expr.load (v (b + 118) +' v (b + 108))
def sr2lnkrtTuAsTP11eN (b : ℕ) : Expr := Expr.load (v (b + 122) +' v (b + 108))
def sr2lnkrtTuAsTP11eNB (b : ℕ) : Expr := v (b + 117) +' (v (b + 119) *' sr2lnkrtTuAsTP11eW b)
def sr2lnkrtTuAsTP11eMKT (b : ℕ) : Expr := sr2lnkrtTuAsTP11eNB b +' (v (b + 119) *' sr2lnkrtTuAsTP11eN b)
def sr2lnkrtTuAsTP11eMKX (b : ℕ) : Expr := sr2lnkrtTuAsTP11eMKT b +' (v (b + 115) *' v (b + 140))
def sr2lnkrtTuAsTP11eINV (b : ℕ) : Expr :=
  ((sr2lnkrtTuAsTP11eMKX b +' (v (b + 115) *' v (b + 140))) +' (v (b + 140) *' sr2lnkrtTuAsTP11eW b)) +'
    (v (b + 140) *' sr2lnkrtTuAsTP11eW b)

/-- The four hv-slot sets of the stage at frame base `b + 103 k`. -/
def sr2lnkrtTuAsTP11Four (b k : ℕ) : List (ℕ × Expr) :=
  [(b + 103 * k + 18, sr2lnkrtTuAsTP11eNB b), (b + 103 * k + 23, sr2lnkrtTuAsTP11eINV b),
   (b + 103 * k + 35, sr2lnkrtTuAsTP11eMKT b), (b + 103 * k + 36, sr2lnkrtTuAsTP11eMKX b)]

/-- **The 25 fixup sets.** -/
def sr2lnkrtTuAsTP11fl (b : ℕ) : List (ℕ × Expr) :=
  sr2lnkrtTuAsTP11Four b 0 ++ sr2lnkrtTuAsTP11Four b 1 ++ sr2lnkrtTuAsTP11Four b 2 ++
  sr2lnkrtTuAsTP11Four b 3 ++ sr2lnkrtTuAsTP11Four b 4 ++
  [(b + 104, v (b + 119) *' sr2lnkrtTuAsTP11eW b), (b + 207, v (b + 119) *' sr2lnkrtTuAsTP11eN b),
   (b + 206, sr2lnkrtTuAsTP11eNB b), (b + 309, sr2lnkrtTuAsTP11eMKX b), (b + 412, sr2lnkrtTuAsTP11eMKT b)]

theorem sr2lnkrtTuAsTP11_cost (b : ℕ) : sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP11fl b) ≤ 500 := by
  simp [sr2lnkrtTuAsTP11fl, sr2lnkrtTuAsTP11Four, sr2lnkrtTuAsTP11eNB, sr2lnkrtTuAsTP11eMKT, sr2lnkrtTuAsTP11eMKX,
    sr2lnkrtTuAsTP11eINV, sr2lnkrtTuAsTP11eW, sr2lnkrtTuAsTP11eN, sr2lnkrtTuAsTDPCost, Expr.cost]

theorem sr2lnkrtTuAsTP11_TLT_add (PB c t : ℕ) :
    ∀ L : List Sr2lnkrtTuChAStg, sr2lnkrtTuAsTLT PB (c + t) L = sr2lnkrtTuAsTLT PB t L + c
  | [] => by simp [sr2lnkrtTuAsTLT]; omega
  | s :: L => by
    simp only [sr2lnkrtTuAsTLT]
    rw [sr2lnkrtTuAsTP11_TLT_add PB c t L]; omega

theorem sr2lnkrtTuAsTP11_TLT_append (PB x : ℕ) :
    ∀ L1 L2 : List Sr2lnkrtTuChAStg, sr2lnkrtTuAsTLT PB x (L1 ++ L2) = sr2lnkrtTuAsTLT PB (sr2lnkrtTuAsTLT PB x L2) L1
  | [], L2 => by simp [sr2lnkrtTuAsTLT]
  | s :: L1, L2 => by
    simp only [List.cons_append, sr2lnkrtTuAsTLT]
    rw [sr2lnkrtTuAsTP11_TLT_append PB x L1 L2]

/-- The time of the split front: GX11's chain time plus the constant fixup cost. -/
theorem sr2lnkrtTuAsTP11_time (PB : ℕ) (fl : List (ℕ × Expr)) (Lp1 Lp2 : List Sr2lnkrtTuChAStg) :
    sr2lnkrtTuAsTLT PB (sr2lnkrtTuAsTDPCost fl + sr2lnkrtTuAsTLT PB 2 Lp2) Lp1 =
      sr2lnkrtTuAsTLT PB 2 (Lp1 ++ Lp2) + sr2lnkrtTuAsTDPCost fl := by
  rw [sr2lnkrtTuAsTP11_TLT_append, sr2lnkrtTuAsTP11_TLT_add]

/-- The flat argument list of a stage list. -/
def sr2lnkrtTuAsTP11Flat (PB : ℕ) (L : List Sr2lnkrtTuChAStg) : List ℤ :=
  (L.map fun s => sr2lake3sStArgs s.A s.n s.H PB s.hv).flatten

theorem sr2lnkrtTuAsTP11_getD_append_left (a f : List ℤ) {i : ℕ} (hi : i < a.length) :
    (a ++ f).getD i 0 = a.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem sr2lnkrtTuAsTP11_getD_append_right (a f : List ℤ) (i : ℕ) :
    (a ++ f).getD (a.length + i) 0 = f.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]

/-- `Locs` from agreement of the locals with the flat list. -/
theorem sr2lnkrtTuAsTP11_locs_of_flat (PB : ℕ) (loc : ℕ → ℤ) :
    ∀ (L : List Sr2lnkrtTuChAStg) (b : ℕ), 1 ≤ b →
      (∀ i < (sr2lnkrtTuAsTP11Flat PB L).length, loc (b + i) = (sr2lnkrtTuAsTP11Flat PB L).getD i 0) →
      Sr2lnkrtTuAsGYLocs PB loc L
        (sr2lnkrtTuAsTP11Rg b (L.map fun s => (sr2lake3sStArgs s.A s.n s.H PB s.hv).length))
  | [], _, _, _ => trivial
  | s :: L, b, hb, h => by
    simp only [List.map_cons, sr2lnkrtTuAsTP11Rg]
    set a := sr2lake3sStArgs s.A s.n s.H PB s.hv with ha
    have hF : sr2lnkrtTuAsTP11Flat PB (s :: L) = a ++ sr2lnkrtTuAsTP11Flat PB L := by
      simp [sr2lnkrtTuAsTP11Flat, ha]
    rw [hF] at h
    refine ⟨?_, ?_, ?_⟩
    · unfold Sr2lnkrtTuAsTDLocs
      apply List.ext_getElem (by simp only [List.length_map, List.length_range']; rfl)
      intro i h1 h2
      simp only [List.length_map, List.length_range'] at h1
      simp only [List.getElem_map, List.getElem_range']
      have := h i (by simp; omega)
      rw [sr2lnkrtTuAsTP11_getD_append_left _ _ h2] at this
      rw [show b + 1 * i = b + i by omega, this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
      rfl
    · intro h0
      have := List.mem_range'.1 h0
      omega
    · refine sr2lnkrtTuAsTP11_locs_of_flat PB loc L (b + a.length) (by omega) fun i hi => ?_
      have := h (a.length + i) (by simp; simpa [sr2lnkrtTuAsTP11Flat] using hi)
      rw [sr2lnkrtTuAsTP11_getD_append_right] at this
      rw [Nat.add_assoc]; exact this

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
# Nested kind RAM, wTups package: the local-argument tail chain with the header invariant (`ModSr2LayNestedKindRamTuAsNU4j`)

Prefix `sr2lnkrtTuAsNU4`. Agent NU4. `sr2lnkrtTuAsNU4GY_tail` / `_tail0`: `sr2lnkrtTuAsGY_tail` for `Sr2lnkrtTuNU4C_ok I` (`_tail0`: the first stage, an old `Stuff`, establishes `I`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsNU4GY_tail {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ} {I : (ℕ → ℤ) → Prop}
    {fin : Stmt} {Tfin : ℕ} {Q : State → Prop} (hd : d < lim.depth) :
    ∀ (L : List Sr2lnkrtTuChAStg) (done : List Sr2lnkrtTuChATab) (J : List (List ℕ)) (loc : ℕ → ℤ),
      Sr2lnkrtTuAsGYLocs PB loc L J →
      Sr2lnkrtTuNU4C_ok I lim P d PB D B0 E μ0 L done →
      (∀ loc', (∀ x, x ≠ 0 → loc' x = loc x) → ∀ μ', Sr2lnkrtTuExt PB D B0 E μ0 μ' →
        Sr2lnkrtTuChACHolds μ' (L.reverse.map sr2lnkrtTuChACTab ++ done) → I μ' →
        Ends lim P d fin ⟨loc', μ'⟩ Tfin Q) →
      ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done → I μ →
      Ends lim P d (sr2lnkrtTuAsGYStmt fin L J) ⟨loc, μ⟩ (sr2lnkrtTuAsTLT PB Tfin L) Q := by
  intro L
  induction L with
  | nil =>
    intro done J loc hl _ hF μ hx hh hI
    cases J with
    | cons _ _ => exact hl.elim
    | nil =>
      simpa [sr2lnkrtTuAsGYStmt, sr2lnkrtTuAsTLT] using hF loc (fun _ _ => rfl) μ hx (by simpa using hh) hI
  | cons s L ih =>
    intro done J loc hl hok hF μ hx hh hI
    cases J with
    | nil => exact hl.elim
    | cons j J =>
      obtain ⟨hl1, hl0, hl2⟩ := hl
      obtain ⟨hS, hpres, hargs, hA, hH, hdis, hrest⟩ := hok
      have hm := hS μ hx hh hI
      simp only [sr2lnkrtTuAsGYStmt, sr2lnkrtTuAsTLT]
      refine sr2lnkrtTuAsGY_cons (T2 := sr2lnkrtTuAsTLT PB Tfin L) hl1 hm hd (fun r μ' hR => ?_)
      have hx' : Sr2lnkrtTuExt PB D B0 E μ0 μ' := sr2lnkrtTuInCh_ext hx hA hH hR
      have hh' := sr2lnkrtTuChAC_holds_step hdis hh hR
      refine ih _ J (Function.update loc 0 r) (sr2lnkrtTuAsGYLocs_update r hl2) hrest ?_ μ' hx' hh' (hpres μ μ' r hx hI hR)
      intro loc'' hc μ'' hx'' hh'' hI''
      refine hF loc'' (fun x hx0 => by rw [hc x hx0, Function.update_of_ne hx0]) μ'' hx'' (fun t ht i hi => hh'' t ?_ i hi) hI''
      simpa [List.reverse_cons, List.map_append, List.append_assoc] using ht

theorem sr2lnkrtTuAsNU4GY_tail0 {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ} {I : (ℕ → ℤ) → Prop}
    {fin : Stmt} {Tfin : ℕ} {Q : State → Prop} (hd : d < lim.depth)
    (s : Sr2lnkrtTuChAStg) (L : List Sr2lnkrtTuChAStg) (done : List Sr2lnkrtTuChATab) (J : List (List ℕ)) (loc : ℕ → ℤ)
    (hl : Sr2lnkrtTuAsGYLocs PB loc (s :: L) J)
    (hs : Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 s done)
    (hrest : Sr2lnkrtTuNU4C_ok I lim P d PB D B0 E μ0 L (sr2lnkrtTuChACTab s :: done))
    (hhead : ∀ μ μ' r, sr2lnkrtTuKPost PB D s.A s.n s.H s.hv s.val μ r μ' → I μ')
    (hF : ∀ loc', (∀ x, x ≠ 0 → loc' x = loc x) → ∀ μ', Sr2lnkrtTuExt PB D B0 E μ0 μ' →
        Sr2lnkrtTuChACHolds μ' ((s :: L).reverse.map sr2lnkrtTuChACTab ++ done) → I μ' →
        Ends lim P d fin ⟨loc', μ'⟩ Tfin Q) :
    ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Ends lim P d (sr2lnkrtTuAsGYStmt fin (s :: L) J) ⟨loc, μ⟩ (sr2lnkrtTuAsTLT PB Tfin (s :: L)) Q := by
  intro μ hx hh
  cases J with
  | nil => exact hl.elim
  | cons j J =>
    obtain ⟨hl1, hl0, hl2⟩ := hl
    obtain ⟨hS, hargs, hA, hH, hdis⟩ := hs
    have hm := hS μ hx hh
    simp only [sr2lnkrtTuAsGYStmt, sr2lnkrtTuAsTLT]
    refine sr2lnkrtTuAsGY_cons (T2 := sr2lnkrtTuAsTLT PB Tfin L) hl1 hm hd (fun r μ' hR => ?_)
    have hx' : Sr2lnkrtTuExt PB D B0 E μ0 μ' := sr2lnkrtTuInCh_ext hx hA hH hR
    have hh' := sr2lnkrtTuChAC_holds_step hdis hh hR
    refine sr2lnkrtTuAsNU4GY_tail hd L (sr2lnkrtTuChACTab s :: done) J (Function.update loc 0 r)
      (sr2lnkrtTuAsGYLocs_update r hl2) hrest ?_ μ' hx' hh' (hhead μ μ' r hR)
    intro loc'' hc μ'' hx'' hh'' hI''
    refine hF loc'' (fun x hx0 => by rw [hc x hx0, Function.update_of_ne hx0]) μ'' hx'' (fun t ht i hi => hh'' t ?_ i hi) hI''
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using ht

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
# Nested kind RAM, wTups package: the whole tail with local arguments (`ModSr2LayNestedKindRamTuAsGY3`)

Prefix `sr2lnkrtTuAsGY`. Agent GY1, 2026-12-24. Local-arg analogue of TM5 `sr2lnkrtTuTail_ok`.

**`sr2lnkrtTuAsGYTail_ok`**: from `Sr2lnkrtTuNum` (unchanged) and the locals facts
`hl1 : Sr2lnkrtTuAsGYLocs PB loc (sr2lnkrtTuTLL1 h z B0 pl) J1`, `hS : Sr2lnkrtTuAsTDLocs loc jS [nE, 8, srA, ws]`, `hl2 : .. (sr2lnkrtTuTLL2 B0 pl) J2`,
`hG : Sr2lnkrtTuAsTDLocs loc jG (sr2lake3sStArgs rz.A nE hdGs.A PB [])` (all index lists without `0`) the statement `sr2lnkrtTuAsGYTMStmt` ends in time
`sr2lnkrtTuAsTMT PB h z B0 pl Tfin` (UNCHANGED) from every memory with `Ext`, `Holds done0`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {numR numJ nPv : ℕ}

def sr2lnkrtTuAsGYTMStmt (pS pG : ℕ) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (B0 : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (J1 : List (List ℕ)) (jS : List ℕ) (J2 : List (List ℕ)) (jG : List ℕ)
    (fin : Stmt) : Stmt :=
  sr2lnkrtTuAsGYStmt
    (sr2lnkrtTuAsTDCall pS jS ;; sr2lnkrtTuAsGYStmt (sr2lnkrtTuAsTDCall pG jG ;; fin) (sr2lnkrtTuTLL2 B0 pl) J2)
    (sr2lnkrtTuTLL1 h z B0 pl) J1

variable {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz}
  {d PB D B0 E Zb : ℕ} {μ0 : ℕ → ℤ} {done0 : List Sr2lnkrtTuChATab} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}
  {pl : Sr2lnkrtTuTLPl numR numJ nPv} {pS pG : ℕ}

theorem sr2lnkrtTuAsGYTail_ok (N : Sr2lnkrtTuNum lim P h z d PB D B0 E Zb μ0 done0 Λ ks dg Dm pl pS pG)
    {fin : Stmt} {Tfin : ℕ} {Q : State → Prop} (loc : ℕ → ℤ)
    (J1 J2 : List (List ℕ)) (jS jG : List ℕ)
    (hl1 : Sr2lnkrtTuAsGYLocs PB loc (sr2lnkrtTuTLL1 h z B0 pl) J1)
    (hS : Sr2lnkrtTuAsTDLocs loc jS [(pl.nE : ℤ), (8 : ℤ), (pl.srA : ℤ), (pl.ws : ℤ)]) (hS0 : 0 ∉ jS)
    (hl2 : Sr2lnkrtTuAsGYLocs PB loc (sr2lnkrtTuTLL2 B0 pl) J2)
    (hG : Sr2lnkrtTuAsTDLocs loc jG (sr2lake3sStArgs pl.rz.A pl.nE pl.hdGs.A PB [])) (hG0 : 0 ∉ jG)
    (hfin : ∀ loc', (∀ x, x ≠ 0 → loc' x = loc x) → ∀ μ', Sr2lnkrtTuExt PB D B0 E μ0 μ' →
      Sr2lnkrtTuChACHolds μ' (sr2lnkrtTuAsTMDone h z B0 pl done0) →
      (∀ x < pl.nLm * pl.nE + 1, μ' (pl.rz.A + x) =
        sr2lnkrtTuSvC (sr2lnkrtTuGsAd (sr2lnkrtTuAsTLRowOf pl) pl.nLm pl.nE)
          (fun i => ((sr2lnkrtTuAsTLRowOf pl i 2 : ℕ) : ℤ)) (fun _ => 0) pl.nE x) →
      Ends lim P d fin ⟨loc', μ'⟩ Tfin Q) :
    ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done0 →
      Ends lim P d (sr2lnkrtTuAsGYTMStmt pS pG h z B0 pl J1 jS J2 jG fin) ⟨loc, μ⟩
        (sr2lnkrtTuAsTMT PB h z B0 pl Tfin) Q := by
  have hd : d < lim.depth := by have := N.G.hd; omega
  have ok1 := sr2lnkrtTuAsTM_ok1 N
  have hst0 := sr2lnkrtTuAsTM_ok1_head N
  obtain ⟨L', hL⟩ : ∃ L', sr2lnkrtTuTLL1 h z B0 pl = sr2lnkrtTuAsTLRps h B0 pl.psEI 2 :: L' := ⟨_, rfl⟩
  have ok1' := ok1
  rw [hL] at ok1'
  obtain ⟨_, _, _, _, _, _, hrest⟩ := ok1'
  rw [hL] at hl1
  unfold sr2lnkrtTuAsGYTMStmt sr2lnkrtTuAsTMT
  rw [hL]
  refine sr2lnkrtTuAsNU4GY_tail0 hd _ L' done0 J1 loc hl1 hst0 hrest
    (fun μ μ' r hP => sr2lnkrtTuAsNU4_pres_head (h := h) (off := 0) (m := 0) (dv := 0) rfl rfl hP) ?_
  intro loc1 hc1 μ' hx hh hI
  have hh' : Sr2lnkrtTuChACHolds μ' ((sr2lnkrtTuTLL1 h z B0 pl).reverse.map sr2lnkrtTuChACTab ++ done0) := by
    rw [hL]; exact hh
  obtain ⟨hok, hm⟩ := sr2lnkrtTuAsTM_sort N
  have hS1 : Sr2lnkrtTuAsTDLocs loc1 jS [(pl.nE : ℤ), (8 : ℤ), (pl.srA : ℤ), (pl.ws : ℤ)] := by
    unfold Sr2lnkrtTuAsTDLocs at hS ⊢
    rw [← hS]
    exact List.map_congr_left fun x hx => hc1 x (fun e => hS0 (e ▸ hx))
  refine sr2lnkrtTuAsGY_cons hS1 (hm μ' hx hh' hI) hd (fun r μ'' hR => ?_)
  obtain ⟨hx2, hh2, hI2⟩ := hR
  have hl2' : Sr2lnkrtTuAsGYLocs PB (Function.update loc1 0 r) (sr2lnkrtTuTLL2 B0 pl) J2 :=
    sr2lnkrtTuAsGYLocs_update r (sr2lnkrtTuAsGYLocs_congr hc1 hl2)
  refine sr2lnkrtTuAsNU4GY_tail hd (sr2lnkrtTuTLL2 B0 pl) _ J2 _ hl2' (sr2lnkrtTuAsTM_ok2 N) ?_ μ'' hx2 hh2 hI2
  intro loc2 hc2 μ3 hx3 hh3 _
  obtain ⟨hok3, hm3⟩ := sr2lnkrtTuAsTM_gsSc N
  have hG1 : Sr2lnkrtTuAsTDLocs loc2 jG (sr2lake3sStArgs pl.rz.A pl.nE pl.hdGs.A PB []) := by
    unfold Sr2lnkrtTuAsTDLocs at hG ⊢
    rw [← hG]
    refine List.map_congr_left fun x hx => ?_
    have hx0 : x ≠ 0 := fun e => hG0 (e ▸ hx)
    rw [hc2 x hx0, Function.update_of_ne hx0, hc1 x hx0]
  refine sr2lnkrtTuAsGY_cons hG1 (hm3 μ3 hx3 hh3) hd (fun r μ4 hR4 => ?_)
  obtain ⟨_, hx4, hh4, hfact⟩ := hR4
  refine hfin _ (fun x hx0 => ?_) μ4 hx4 hh4 hfact
  rw [Function.update_of_ne hx0, hc2 x hx0, Function.update_of_ne hx0, hc1 x hx0]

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
# Nested kind RAM, wTups package: the back-end time in closed form (`ModSr2LayNestedKindRamTuAsTP1b`)

Prefix `sr2lnkrtTuAsTP`. Agent TP1.

**`sr2lnkrtTuAsTP_beT_le`**: `sr2lnkrtTuBeT nU mE nSE nE mL nSL nI cR cJ nT ≤ 100000 * ((Z + 1) * Q)` when
`Nat.log 2 Z + 1 ≤ Q` and every count is `≤ Z`: `nU mE nSE nE mL nSL nT ≤ Z`, `nI * Σ_{τ<nT} cJ τ ≤ Z`, `nI * nT ≤ Z`,
`Σ cR ≤ Z`, `Σ cR*cJ ≤ Z`. (Counts of SZ9: `D.numIJ D.numInT Tight.totW TightB.nSL D.nT D.nE ...`.)
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkrtTuAsTP_tlT_le (nI : ℕ) (cR cJ : ℕ → ℕ) (nT : ℕ) :
    sr2lnkrtTuTlT nI cR cJ nT ≤
      30 * (nI * ∑ τ ∈ Finset.range nT, cJ τ) + 32 * (nI * nT) + 30 * ∑ τ ∈ Finset.range nT, cR τ +
        30 * ∑ τ ∈ Finset.range nT, cR τ * cJ τ + 700 * nT + 30 := by
  unfold sr2lnkrtTuTlT
  have h : ∀ τ ∈ Finset.range nT, sr2lnkrtTuTwT nI (cR τ) (cJ τ) + 120 ≤
      30 * (nI * cJ τ) + 32 * nI + 30 * cR τ + 30 * (cR τ * cJ τ) + 700 := by
    intro τ _
    unfold sr2lnkrtTuTwT sr2lkrtTcpT sr2lkrtLoopT
    have : nI * (30 * cJ τ + 32) = 30 * (nI * cJ τ) + 32 * nI := by ring
    nlinarith
  calc _ ≤ ∑ τ ∈ Finset.range nT, (30 * (nI * cJ τ) + 32 * nI + 30 * cR τ + 30 * (cR τ * cJ τ) + 700) + 30 :=
        Nat.add_le_add_right (Finset.sum_le_sum h) 30
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          smul_eq_mul]
        ring

theorem sr2lnkrtTuAsTP_beT_le {nU mE nSE nE mL nSL nI nT Z Q : ℕ} {cR cJ : ℕ → ℕ}
    (hQ : Nat.log 2 Z + 1 ≤ Q)
    (h1 : nU ≤ Z) (h2 : mE ≤ Z) (h3 : nSE ≤ Z) (h4 : nE ≤ Z) (h5 : mL ≤ Z) (h6 : nSL ≤ Z)
    (h7 : nT ≤ Z) (h8 : nI * ∑ τ ∈ Finset.range nT, cJ τ ≤ Z) (h9 : nI * nT ≤ Z)
    (h10 : ∑ τ ∈ Finset.range nT, cR τ ≤ Z) (h11 : ∑ τ ∈ Finset.range nT, cR τ * cJ τ ≤ Z) :
    sr2lnkrtTuBeT nU mE nSE nE mL nSL nI cR cJ nT ≤ 100000 * ((Z + 1) * Q) := by
  have hl2 : Nat.log 2 mE ≤ Nat.log 2 Z := Nat.log_mono_right h2
  have hl5 : Nat.log 2 mL ≤ Nat.log 2 Z := Nat.log_mono_right h5
  have hT := sr2lnkrtTuAsTP_tlT_le nI cR cJ nT
  unfold sr2lnkrtTuBeT sr2lnkrtTuEpT sr2lnkrtTuEaT sr2lnkrtTuEbT sr2lnkrtTuEgT sr2lnkrtTuEsT
    sr2lnkrtTuLpT sr2lnkrtTuLaT sr2lkrtRecsT sr2lkrtLoopT sr2lkrtGpT sr2lkrtPsdT
  unfold sr2lnkrtTuEbT sr2lkrtLoopT sr2lkrtGpT sr2lkrtPsdT
  set S := ∑ τ ∈ Finset.range nT, cJ τ
  set S1 := ∑ τ ∈ Finset.range nT, cR τ
  set S2 := ∑ τ ∈ Finset.range nT, cR τ * cJ τ
  have hA : (mE + 1) * (Nat.log 2 mE + 1) ≤ (Z + 1) * Q :=
    Nat.mul_le_mul (by omega) (by omega)
  have hB : (mL + 1) * (Nat.log 2 mL + 1) ≤ (Z + 1) * Q :=
    Nat.mul_le_mul (by omega) (by omega)
  have hC : Z + 1 ≤ (Z + 1) * Q := by
    have : 1 ≤ Q := by omega
    nlinarith
  have e1 : 500 * ((mE + 1) * (Nat.log 2 mE + 1) * (8 + 1)) = 4500 * ((mE + 1) * (Nat.log 2 mE + 1)) := by ring
  have e2 : 500 * ((mL + 1) * (Nat.log 2 mL + 1) * (8 + 1)) = 4500 * ((mL + 1) * (Nat.log 2 mL + 1)) := by ring
  rw [e1, e2]
  generalize (mE + 1) * (Nat.log 2 mE + 1) = a at hA ⊢
  generalize (mL + 1) * (Nat.log 2 mL + 1) = b at hB ⊢
  generalize (Z + 1) * Q = r at hA hB hC ⊢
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
# Nested kind RAM, wTups package: exponent arithmetic of the refined counts (`ModSr2LayNestedKindRamTuAsSZ8a`)

Prefix `sr2lnkrtTuAsSZH`. Agent SZ8.

Atom exponents (`x_.. = K_.. * eta`): `nTag: k + s/4 + xk`, `nInd: hm + s/4 + xI` (`hm <= k`), `EV: S + s/4 + xE` (`S <= B - w - k - s`,
`xE <= xp`), `OM: B - w - k + s/4 + xO` (`xO <= xp`), `PV: R + s/4 + xv` (`xv <= xr - 2 eta + s/32`), slots `w - G + eta`, `numR: R + eta`,
`capB: B + eta`, `E = R + A + B - d + (xq + xk + xp + 9 eta + xr)`.
-/

namespace APSPResearch.Modular.SharedRows

/-- **The three refined counts, Form A**: `nI * totJ`, `nE * nLm` (for `nE <= |edges|`, `nLm <= z.nI`), and the
E-record sum `eRec` (at exponent `Ee = E - A - eta`). -/
structure Sr2lnkrtTuSzTightC (N : ℕ) (E Ee : ℚ) (C : ℝ) (z : Sr2lnkrtTuSz) (nEd eRec : ℕ) : Prop where
  nI_totJ : ((z.nI * z.totJ : ℕ) : ℝ) ≤ sr2lcPow C 0 N E
  nE_nLm : ∀ nE nLm : ℕ, nE ≤ nEd → nLm ≤ z.nI → ((nE * nLm : ℕ) : ℝ) ≤ sr2lcPow C 0 N E
  eRec : (eRec : ℝ) ≤ sr2lcPow C 0 N Ee

section Arith

/-- **The exponent margins of the refined counts** (pure rational arithmetic). -/
theorem sr2lnkrtTuAsSZH_arith (A B R G d w k hm S t η σ xq xk xp xr xI xE xO xv : ℚ)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 100)
    (hdk : σ ≤ w - d - k) (hk : σ ≤ k) (hd : σ ≤ d) (hw : σ ≤ 1 / 3 - w) (hA : σ ≤ A - 3 / 4)
    (hB : σ ≤ B - 3 / 4) (hRG : σ ≤ R + G - t - 2 / 3) (ht : 0 ≤ t) (hG0 : 0 ≤ G) (hGw : G < w)
    (hη : 0 < η) (hxq : 0 ≤ xq) (hxk0 : 0 ≤ xk) (hxp0 : 0 ≤ xp) (hxr0 : 0 ≤ xr)
    (hxI0 : 0 ≤ xI) (hxE0 : 0 ≤ xE) (hxO0 : 0 ≤ xO) (hxv0 : 0 ≤ xv)
    (hxk : xk ≤ σ / 8) (hxI : xI ≤ σ / 8) (hxE : xE ≤ xp) (hxO : xO ≤ xp)
    (hxv : xv ≤ xr - 2 * η + σ / 32)
    (hm0 : 0 ≤ hm) (hmk : hm ≤ k) (hS0 : 0 ≤ S) (hS : S ≤ B - w - k - σ) :
    let E := R + A + B - d + (xq + xk + xp + 9 * η + xr)
    -- E records inside / outside
    ((k + σ / 4 + xk) + (hm + σ / 4 + xI) + (R + σ / 4 + xv) ≤ E - A - η) ∧
    (2 * (k + σ / 4 + xk) + (S + σ / 4 + xE) + (R + σ / 4 + xv) ≤ E - A - η) ∧
    -- nI * totJ
    ((w - G + η) + 2 * (hm + σ / 4 + xI) + (k + σ / 4 + xk) + (B - w - k + σ / 4 + xO) ≤ E) ∧
    ((w - G + η) + 2 * (k + σ / 4 + xk) + (B - w - k + σ / 4 + xO) ≤ E) ∧
    -- nE * nLm
    ((k + σ / 4 + xk) + (R + η) + (B + η) + (hm + σ / 4 + xI) ≤ E) := by
  intro E
  have e1 : E = R + A + B - d + (xq + xk + xp + 9 * η + xr) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [e1] <;> nlinarith

end Arith

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: refined cardinality lemmas, part a (`ModSr2LayNestedKindRamTuAsSZ5a`)

Prefix `sr2lnkrtTuAsSZE`. Agent SZ5.

## The refined geometry (derived from the definitions)
Per block `j` (rates times `b'`; `ks_j` copies, `t` powers): `|P| = |Tgt| = sum (fT+oT) = log PV` (`sr2lnkbr_tgt_card`),
`|env| = sum (fT+bW+oT+oi) = |P| + sum (bW+oi)` with `bW+oi = b' S_j` (`sr2lnkte_envF_card`, `_env_eq`),
`|ZS|+|NS| = |Real|-|P| <= omega := sum (fS+oS+us) = log PA - log nTag` (rate `B-w-k`, `sr2lnktj_c false`).
So with `PV = 2^|P|`, `EV = 2^{sum(bW+oi)} ~ N^S`, `OM = 2^omega ~ N^{B-w-k}`, per PAIR `(b,l,kappa)`:
* inside: `2^|ZS| 2^|RS| = 2^|Q| = PV`, `nLab = 1`;  outside: `2^|ZS| 2^|RS| = PV*EV`, `nLab = nInd`;
* `2^|ZS| 2^|NS| <= OM` (both cases);  #inside pairs `<= nTag nInd`, #outside pairs `<= nTag nFam`, `nFam nInd <= nTag`;
* `numR < PV` so `cR = 2^|RS|`.
Consequences (exponents, abstract invariants `dk: w-d-k>=sigma`, `rates_ok: S <= B-w-k-sigma`, `A,B>=3/4+sigma`,
`k<1/3`, `h<=k`):
* `sum cR nLab <= nTag nInd PV + nTag^2 EV PV`: exponents `k+h+R` and `2k+S+R`;
  `E - (A+eta) - (these)` >= `B-d-k-h >= 1/12+sigma` (inside) resp. `B-d-2k-S >= 2 sigma` (outside; only `2 sigma`
  from the abstract invariants: tight, see below).
* `nI * totJ <= 2 SL (nInd^2 nTag + nTag^2) OM * 2`: exponents `2h+B-G` resp. `k+B-G`, margin `>= 1/12+sigma`.
* `nE * nLm <= nTag numR capB * nInd`: exponent `k+h+R+B`, margin `A-d-k-h >= 1/12+sigma`.
Slack bookkeeping (eta multipliers): every atom is an own grouped capacity (`sr2lnkw_group_pow`) with
`sigma/4 + Kg eta`; `Kg(h), Kg(k) <= Kk`, `Kg(S), Kg(B-w-k) <= Kp`, `Kv eta <= (Kr-2) eta + sigma/32`, `Kk eta <= sigma/8`.
**Outside E-records are the tight one**: `E - A - eta - (2k+S+R) >= 2 sigma` from the invariants alone, and the atoms
cost `4*sigma/4 + 2Kk eta + sigma/32 + ... < 1.2 sigma`. It fits (0.8 sigma spare) but only with ONE sigma/4 per atom
(four atoms: nTag, nTag, EV, PV) and the capR bound `capR <= N^{A+eta}` WITHOUT the `Keta eta` of `sr2lnkts_capA_core`
(use `csr.row_eLen_le` as SZ4 said). TuChk's 0.5 margin is data of the certificate, not available from fields.

## Interface agreed with SZ4 (a248d7f3904a12475)
`Sr2lnkrtTuSzTightC N E C` (Form A): `nI_totJ`, `nE_nLm` (for `nE <= |edges|`, `nLm <= z.nI`), `eRec`:
`sum cR nLab <= sr2lcPow C 0 N (E - A - eta)` (E-record list length `<= nU * capA_rd`, `capA_rd <= N^{A+eta}`).

## Remaining (in order)
1. pair splitting (`pair_sum` with a Bool-dependent bound), in/out pair-length bounds (`ind` injective, `fam < nFam`).
2. instance atoms: `nFam`, `EV` (rate `S_j`, `b+oi = b' S_j`), `OM` (rate `B-w-k`) as `SZB` bounds via `sr2lnkw_group_pow`.
3. `_nat` bounds at the instance, then SZB arithmetic (`SZ1e` calculus) and the exponent facts (`SZ1g` style, `rates_ok`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Gen

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
  (hQ : ∀ b κ, sr2lnktQ Γ t fp Y b κ ⊆ Γ.nktReal t)

include hQ in
/-- **`ZS` and `NS` are the real positions outside `P`**: `|ZS| + |NS| + |P| <= |Real|`. -/
theorem sr2lnkrtTuAsSZE_ZN_P (b : Bool) (l κ : ℕ) :
    (sr2lnktZS Γ t fp Y b l κ).card + (sr2lnktNS Γ t fp Y b l κ).card + (Γ.nktTgt fp t l).card ≤
      (Γ.nktReal t).card := by
  have hP := Γ.nkt_tgt_sub_real fp t l
  have d1 : Disjoint (sr2lnktZS Γ t fp Y b l κ) (sr2lnktNS Γ t fp Y b l κ) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    unfold sr2lnktZS at h1
    unfold sr2lnktNS at h2
    exact (Finset.mem_sdiff.1 h2).2 (Finset.mem_sdiff.1 h1).1
  have d2 : Disjoint (sr2lnktZS Γ t fp Y b l κ ∪ sr2lnktNS Γ t fp Y b l κ) (Γ.nktTgt fp t l) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rcases Finset.mem_union.1 h1 with h | h
    · unfold sr2lnktZS at h
      exact (Finset.mem_sdiff.1 h).2 h2
    · unfold sr2lnktNS at h
      exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 h).1).2 h2
  rw [← Finset.card_union_of_disjoint d1, ← Finset.card_union_of_disjoint d2]
  refine Finset.card_le_card fun p hp => ?_
  rcases Finset.mem_union.1 hp with h | h
  · rcases Finset.mem_union.1 h with h | h
    · unfold sr2lnktZS at h
      exact hQ b κ (Finset.mem_sdiff.1 h).1
    · unfold sr2lnktNS at h
      exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 h).1).1
  · exact hP h

include hQ in
/-- **`2^{|ZS|+|NS|} PV <= 2^{|Real|}`**-form: with `|P| = pP` and `|Real| <= pP + om`,
`|ZS| + |NS| <= om`. -/
theorem sr2lnkrtTuAsSZE_ZN_le {pP om : ℕ} (hP : (Γ.nktTgt fp t l).card = pP)
    (hR : (Γ.nktReal t).card ≤ pP + om) (b : Bool) (κ : ℕ) :
    (sr2lnktZS Γ t fp Y b l κ).card + (sr2lnktNS Γ t fp Y b l κ).card ≤ om := by
  have := sr2lnkrtTuAsSZE_ZN_P Γ t fp Y hQ b l κ
  omega

end Gen

end APSPResearch.Modular.SharedRows

end
end

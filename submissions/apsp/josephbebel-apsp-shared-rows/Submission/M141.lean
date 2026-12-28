module

public meta import Lean
public import Submission.M119
public import Submission.M127
public import Submission.M131
public import Submission.M134
public import Submission.M135
public import Submission.M138
public import Submission.M139
public import Submission.M140
public import Submission.M142
public import Submission.M143
public meta import Submission.M3
public import Submission.M67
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
# Nested kind RAM, wEdges package: the receiver flag (`ModSr2LayNestedKindRamEdDn3`)

Prefix `sr2lnkre`/`sr2lnkrtEdFl`. Part Dn3. Generic (no instance): the flag expression
`sr2lnkrtEdFlE` = prelude `sr2lnkrtEdRv2Pre mo` + row `R` (level 25) + pool `A` (level 26) +
`numR` (27) + `nPv` (28) + `sr2lnkrtEdXFl 16 18 25 27 26 28`. The numeric facts of the row and pool
expressions are bundled in `Sr2lnkrtEdRdH` (discharged once by the need).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- **The receiver flag body** (prelude environment of length `25`). -/
def sr2lnkrtEdFlB (Tab Meta : List ℕ) (FV FA FT : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (FTl OTl : List ℕ) : Sr2lnkrexE :=
  lett (sr2lnkreDn19XR Tab Meta FV FT Λ 25 10 14 11 12 13 1 17 21 22)
  (lett (sr2lnkreDn19XA Tab Meta FA FT Λ FTl OTl 26 10 14 11 12 13 1 17 23 24)
  (lett (sr2lnkrtEdSgRd 5 11) (lett (sr2lnkrtEdSgRd 5 12) (sr2lnkrtEdXFl 16 18 25 27 26 28))))

/-- **The receiver flag expression.** -/
def sr2lnkrtEdFlE (mo : ℕ) (Tab Meta : List ℕ) (FV FA FT : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (FTl OTl : List ℕ) : Sr2lnkrexE :=
  sr2lnkrtEdRv2Pre mo (sr2lnkrtEdFlB Tab Meta FV FA FT Λ FTl OTl)

/-- The row value. -/
def sr2lnkrtEdFlR (Tab Meta : List ℕ) (FV FT : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (t Kc : ℕ)
    (ks : ℕ → ℕ) (nT nF nB x κ : ℕ) (wd : ℕ → ℕ → ℕ) (dg : ℕ → ℕ) (PV vo : ℕ) : ℕ :=
  sr2itEncS (FV.bs Λ t Kc ks) (fun i => sr2lnkrtEdXRV Tab Meta (FT.bs Λ t Kc ks) Λ.G Kc nT nF nB
    x κ wd dg i % (FV.bs Λ t Kc ks).getD i 1) + PV * vo

/-- The pool value. -/
def sr2lnkrtEdFlA (Tab Meta : List ℕ) (FA FT : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (FTl OTl : List ℕ)
    (t Kc : ℕ) (ks : ℕ → ℕ) (nT nF nB x κ : ℕ) (wd : ℕ → ℕ → ℕ) (dg : ℕ → ℕ) (PA ao : ℕ) : ℕ :=
  sr2itEncS (FA.bs Λ t Kc ks) (fun i => sr2lnkrtEdXAV Tab Meta (FT.bs Λ t Kc ks) FTl OTl Λ.G Kc nT
    nF nB x κ wd dg i % (FA.bs Λ t Kc ks).getD i 1) + PA * ao

/-- The row time. -/
def sr2lnkrtEdFlTR (Tab Meta : List ℕ) (FV FT : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (t Kc : ℕ)
    (ks : ℕ → ℕ) (nB X wm wmV Wm Dm Rm : ℕ) : ℕ :=
  sr2lnkreDn19XRT (t * Λ.G * Kc * FV.nk) FV.wl.length wmV Wm
    (sr2lnkrtEdXRFT (nB * 2) (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
      (sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk) FT.wl.length wm))

/-- The pool time. -/
def sr2lnkrtEdFlTA (Tab Meta : List ℕ) (FA FT : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (FTl OTl : List ℕ)
    (t Kc : ℕ) (ks : ℕ → ℕ) (nB X wm wmV wf Wm Dm Rm : ℕ) : ℕ :=
  sr2lnkreDn19XAT (t * Λ.G * Kc * FA.nk) FA.wl.length wmV (Wm + Dm)
    (sr2lnkrtEdXAFT (nB * 5) (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
      (sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk) FT.wl.length wm)
      (FTl.length + OTl.length) wf Wm)

/-- The flag time. -/
def sr2lnkrtEdFlT (TR TA : ℕ) : ℕ := TR + TA + 3000

/-- **The numeric facts of the receiver row and pool** at a receiver call (tag index `x`,
class `κ`, row/pool overflow `PV vo`, `PA ao`). -/
structure Sr2lnkrtEdRdH (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ) (Tab Meta : List ℕ)
    (FV FA FT : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (FTl OTl : List ℕ) (t Kc : ℕ) (ks : ℕ → ℕ)
    (FR DW nT nF nB : ℕ) (wd : ℕ → ℕ → ℕ) (dg : ℕ → ℕ) (J Dm Wm Rm M X wm wmV wf x κ PV vo PA ao : ℕ) :
    Prop where
  HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M
  MW : (M : ℤ) ≤ W
  SM : S ≤ M
  B : Sr2lnkrtEdXBk S PB D ν FR DW nT nF nB wd dg Wm Dm
  hnB : nB = t * Λ.G * Kc
  hJ : 6 * Λ.G ≤ J
  hx : x < nT
  hκ : κ < nF
  hFT : FT.nk = 2
  hFV : FV.nk = 2
  hFA : FA.nk = 5
  hxX : x ≤ X
  hwl : ∀ y ∈ FT.wl, y ≤ wm
  hWD : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * FT.nk) Kc Λ.G FT.nk FT.wl.length wm +
      t * Λ.G * Kc * FT.nk + t * Λ.G * Kc + t * Λ.G + t + (FT.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ)
        ≤ W
  hdD : ∀ j, incSplitDigit (FT.bs Λ t Kc ks) x j ≤ Dm
  hwlV : ∀ y ∈ FV.wl, y ≤ wmV
  hWV : ((sr2lnkrexrB (t * Λ.G * Kc * FV.nk) Kc Λ.G FV.nk FV.wl.length wmV +
      t * Λ.G * Kc * FV.nk + t * Λ.G * Kc + t * Λ.G + t + (FV.bs Λ t Kc ks).prod + Wm : ℕ) : ℤ) ≤ W
  hW16V : ((16 * (Wm + 2 ^ wmV + 2) : ℕ) : ℤ) ≤ W
  hPMR : (FV.bs Λ t Kc ks).prod + PV * vo + PV + vo ≤ M
  hVR : max FR DW + nT + nF + nB + x + κ + 2 * nB + Kc + Λ.G ≤ M
  hFTl : ∀ y ∈ FTl, y ≤ wf
  hOTl : ∀ y ∈ OTl, y ≤ wf
  hwf : 16 * (Wm + 2 ^ wf + 2) + 2 ^ wf + wf + 1 + FTl.length + OTl.length ≤ M
  hwlA : ∀ y ∈ FA.wl, y ≤ wmV
  hWA : ((sr2lnkrexrB (t * Λ.G * Kc * FA.nk) Kc Λ.G FA.nk FA.wl.length wmV +
      t * Λ.G * Kc * FA.nk + t * Λ.G * Kc + t * Λ.G + t + (FA.bs Λ t Kc ks).prod + (Wm + Dm) : ℕ) : ℤ) ≤ W
  hW16A : ((16 * ((Wm + Dm) + 2 ^ wmV + 2) : ℕ) : ℤ) ≤ W
  hPMA : (FA.bs Λ t Kc ks).prod + PA * ao + PA + ao ≤ M
  hVA : max FR DW + nT + nF + nB + x + κ + 5 * nB + Kc + Λ.G ≤ M


namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 8000000 in
/-- **The receiver flag.** -/
theorem sr2lnkrtEdFl_ok {Tab Meta : List ℕ} {FV FA FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL}
    {FTl OTl : List ℕ} {ks : ℕ → ℕ} {mo C P t Kc FR nT nF nB M x DW DL TT l' k' numR nPv : ℕ}
    {dl : ℕ → ℕ} {J Dm Wm Rm X wm wmV wf : ℕ} {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ}
    (H0 : Sr2lnkrtEdSgPH W S PB D ν mo C P t Kc FR nT nF nB M)
    (H : Sr2lnkrtEdRv2PH W S PB D ν C x DW DL TT l' k' dl M)
    (Hr : Sr2lnkrtEdRdH W S PB D ν Tab Meta FV FA FT Λ FTl OTl t Kc ks FR DW nT nF nB wd dg J Dm
      Wm Rm M X wm wmV wf x k' (dl 6) (dl 4) (dl 7) (dl 5))
    (hlP : Λ.lP = 7) (hlt : Λ.lt = 8) (hlK : Λ.lK = 9)
    (hks : ∀ g < Λ.G, ν (P + (Λ.kOff + g)) = ks g) (kS : P + Λ.kOff + Λ.G ≤ S)
    (Kc0 : 0 < Kc) (ksle : ∀ g < Λ.G, ks g ≤ Kc)
    (hnR : ν (C + 11) = numR) (hnP : ν (C + 12) = nPv) (hnRM : numR ≤ M) (hnPM : nPv ≤ M)
    {env : List ℕ} (hl : env.length = 7) (h1 : env.getD 1 0 = x) (h5 : env.getD 5 0 = C)
    (hM : l' + dl 1 + sr2lnkrtEdFlR Tab Meta FV FT Λ t Kc ks nT nF nB x k' wd dg (dl 6) (dl 4) + numR +
      sr2lnkrtEdFlA Tab Meta FA FT Λ FTl OTl t Kc ks nT nF nB x k' wd dg (dl 7) (dl 5) + nPv + 1 ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdFlE mo Tab Meta FV FA FT Λ FTl OTl) env
      (sr2lnkrtEdXFlv l' (dl 1) (sr2lnkrtEdFlR Tab Meta FV FT Λ t Kc ks nT nF nB x k' wd dg (dl 6) (dl 4))
        numR (sr2lnkrtEdFlA Tab Meta FA FT Λ FTl OTl t Kc ks nT nF nB x k' wd dg (dl 7) (dl 5)) nPv)
      (sr2lnkrtEdFlT (sr2lnkrtEdFlTR Tab Meta FV FT Λ t Kc ks nB X wm wmV Wm Dm Rm)
        (sr2lnkrtEdFlTA Tab Meta FA FT Λ FTl OTl t Kc ks nB X wm wmV wf Wm Dm Rm)) := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) Hr.MW
  suffices hb : Sr2lnkrexG W S PB D ν (sr2lnkrtEdFlB Tab Meta FV FA FT Λ FTl OTl)
      (env ++ ([P, t, Kc, FR, nT, nF, nB] ++ sr2lnkrtEdRv2PL DW DL l' k' dl))
      (sr2lnkrtEdXFlv l' (dl 1) (sr2lnkrtEdFlR Tab Meta FV FT Λ t Kc ks nT nF nB x k' wd dg (dl 6) (dl 4))
        numR (sr2lnkrtEdFlA Tab Meta FA FT Λ FTl OTl t Kc ks nT nF nB x k' wd dg (dl 7) (dl 5)) nPv)
      (sr2lnkrtEdFlTR Tab Meta FV FT Λ t Kc ks nB X wm wmV Wm Dm Rm +
        sr2lnkrtEdFlTA Tab Meta FA FT Λ FTl OTl t Kc ks nB X wm wmV wf Wm Dm Rm + 600) by
    exact (sr2lnkrtEdRv2_pre H0 H hl h1 h5 hb).mono (by unfold sr2lnkrtEdFlT; omega)
  set E : List ℕ := env ++ ([P, t, Kc, FR, nT, nF, nB] ++ sr2lnkrtEdRv2PL DW DL l' k' dl) with hE
  have hEl : E.length = 25 := by simp [hE, hl, sr2lnkrtEdRv2PL]
  have gd : ∀ k, E.getD (7 + k) 0 =
      ([P, t, Kc, FR, nT, nF, nB] ++ sr2lnkrtEdRv2PL DW DL l' k' dl).getD k 0 := fun k => by
    rw [hE, ← hl]; exact sr2lnkrexm_getD_app _ _ _
  have gx : ∀ xs k, (E ++ xs).getD (25 + k) 0 = xs.getD k 0 := fun xs k => by
    rw [← hEl]; exact sr2lnkrexm_getD_app _ _ _
  have e10 : E.getD 10 0 = FR := by simpa [sr2lnkrtEdRv2PL] using gd 3
  have e11 : E.getD 11 0 = nT := by simpa [sr2lnkrtEdRv2PL] using gd 4
  have e12 : E.getD 12 0 = nF := by simpa [sr2lnkrtEdRv2PL] using gd 5
  have e13 : E.getD 13 0 = nB := by simpa [sr2lnkrtEdRv2PL] using gd 6
  have e14 : E.getD 14 0 = DW := by simpa [sr2lnkrtEdRv2PL] using gd 7
  have e16 : E.getD 16 0 = l' := by simpa [sr2lnkrtEdRv2PL] using gd 9
  have e17 : E.getD 17 0 = k' := by simpa [sr2lnkrtEdRv2PL] using gd 10
  have e18 : E.getD 18 0 = dl 1 := by simpa [sr2lnkrtEdRv2PL] using gd 11
  have e21 : E.getD 21 0 = dl 6 := by simpa [sr2lnkrtEdRv2PL] using gd 14
  have e22 : E.getD 22 0 = dl 4 := by simpa [sr2lnkrtEdRv2PL] using gd 15
  have e23 : E.getD 23 0 = dl 7 := by simpa [sr2lnkrtEdRv2PL] using gd 16
  have e24 : E.getD 24 0 = dl 5 := by simpa [sr2lnkrtEdRv2PL] using gd 17
  have e1 : E.getD 1 0 = x := by rw [hE, sr2lnkrexm_getD_left _ (by omega), h1]
  have e5 : E.getD 5 0 = C := by rw [hE, sr2lnkrexm_getD_left _ (by omega), h5]
  have e7 : E.getD 7 0 = P := by simpa [sr2lnkrtEdRv2PL] using gd 0
  have e8 : E.getD 8 0 = t := by simpa [sr2lnkrtEdRv2PL] using gd 1
  have e9 : E.getD 9 0 = Kc := by simpa [sr2lnkrtEdRv2PL] using gd 2
  have Hrex : Sr2lnkrexrH Λ W S PB D ν E P t Kc ks :=
    ⟨by omega, by omega, by omega, by rw [hlP]; exact e7, by rw [hlt]; exact e8,
      by rw [hlK]; exact e9, hks, kS, H0.Pout, Kc0, ksle, H.SW⟩
  have gR := sr2lnkreDn19_RL Hr.HT Hr.MW Hr.SM Hrex Hr.B Hr.hnB Hr.hJ (ℓ := 25) (lFR := 10) (lDW := 14)
    (lnT := 11) (lnF := 12) (lnB := 13) (lx := 1) (lκ := 17) (lPV := 21) (lvo := 22) hEl
    ⟨by omega, e10⟩ ⟨by omega, e14⟩ ⟨by omega, e11⟩ ⟨by omega, e12⟩ ⟨by omega, e13⟩
    ⟨by omega, e1⟩ ⟨by omega, e17⟩ ⟨by omega, e21⟩ ⟨by omega, e22⟩ Hr.hx Hr.hκ Hr.hFT Hr.hFV Hr.hxX
    Hr.hwl Hr.hWD Hr.hdD Hr.hwlV Hr.hWV Hr.hW16V Hr.hPMR Hr.hVR
  set R := sr2lnkrtEdFlR Tab Meta FV FT Λ t Kc ks nT nF nB x k' wd dg (dl 6) (dl 4) with hR
  set A := sr2lnkrtEdFlA Tab Meta FA FT Λ FTl OTl t Kc ks nT nF nB x k' wd dg (dl 7) (dl 5) with hA
  have hgl : ∀ (xs : List ℕ) (n : ℕ), (E ++ xs).length = n → ∀ {k y : ℕ}, E.getD k 0 = y → k < 25 →
      k < n ∧ (E ++ xs).getD k 0 = y := fun xs n hn k y hy hk => by
    have := sr2lnkrtEdX_gl xs (by omega) hy
    rw [hn] at this; exact this
  have gA := sr2lnkreDn19_AL Hr.HT Hr.MW Hr.SM (Hrex.app [R]) Hr.hFTl Hr.hOTl Hr.hwf Hr.B Hr.hnB Hr.hJ
    (ℓ := 26) (lFR := 10) (lDW := 14) (lnT := 11) (lnF := 12) (lnB := 13) (lx := 1) (lκ := 17)
    (lPA := 23) (lao := 24) (by simp [hEl])
    (hgl [R] 26 (by simp [hEl]) e10 (by omega)) (hgl [R] 26 (by simp [hEl]) e14 (by omega)) (hgl [R] 26 (by simp [hEl]) e11 (by omega)) (hgl [R] 26 (by simp [hEl]) e12 (by omega))
    (hgl [R] 26 (by simp [hEl]) e13 (by omega)) (hgl [R] 26 (by simp [hEl]) e1 (by omega)) (hgl [R] 26 (by simp [hEl]) e17 (by omega)) (hgl [R] 26 (by simp [hEl]) e23 (by omega))
    (hgl [R] 26 (by simp [hEl]) e24 (by omega)) Hr.hx Hr.hκ Hr.hFT Hr.hFA Hr.hxX Hr.hwl Hr.hWD Hr.hdD Hr.hwlA Hr.hWA Hr.hW16A Hr.hPMA Hr.hVA
  have rC : ∀ (xs : List ℕ) (k y : ℕ), k < 19 → ν (C + k) = y → y ≤ M →
      Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgRd 5 k) (E ++ xs) y 60 := fun xs k y hk hy hyM =>
    sr2lnkrtEdRx_cx (by rw [List.length_append, hEl]; omega) (by rw [sr2lnkrexm_getD_left _ (by omega), e5]) (by have := H.CS; omega)
      (H.Cout k hk) hy (hWn y hyM) H.SW
  have gnR := rC [R, A] 11 numR (by omega) hnR hnRM
  have gnP := rC [R, A, numR] 12 nPv (by omega) hnP hnPM
  have gfl := sr2lnkrtEdX_fl (S := S) (PB := PB) (D := D) (ν := ν) (env := E ++ [R, A, numR, nPv]) Hr.MW
    (ll' := 16) (ll := 18) (lR := 25) (lnR := 27) (lA := 26) (lnP := 28)
    (hgl [R, A, numR, nPv] _ rfl e16 (by omega)) (hgl [R, A, numR, nPv] _ rfl e18 (by omega))
    ⟨by simp [hEl], by have := gx [R, A, numR, nPv] 0; simpa using this⟩
    ⟨by simp [hEl], by have := gx [R, A, numR, nPv] 2; simpa using this⟩
    ⟨by simp [hEl], by have := gx [R, A, numR, nPv] 1; simpa using this⟩
    ⟨by simp [hEl], by have := gx [R, A, numR, nPv] 3; simpa using this⟩ hM
  have gnR' : Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgRd 5 11) (E ++ [R] ++ [A]) numR 60 := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using gnR
  have gnP' : Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgRd 5 12) (E ++ [R] ++ [A] ++ [numR]) nPv 60 := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using gnP
  have gfl' : Sr2lnkrexG W S PB D ν (sr2lnkrtEdXFl 16 18 25 27 26 28)
      (E ++ [R] ++ [A] ++ [numR] ++ [nPv]) (sr2lnkrtEdXFlv l' (dl 1) R numR A nPv) 200 := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using gfl
  have := lett gR (lett gA (lett gnR' (lett gnP' gfl')))
  exact this.mono (by unfold sr2lnkrtEdFlTR sr2lnkrtEdFlTA; omega)

end Sr2lnkrexG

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
# Nested kind RAM, wEdges package: the receiver record words (`ModSr2LayNestedKindRamEdDn3b`)

Prefix `sr2lnkrtEdV`. Part Dn3. Generic: `sr2lnkrtEdVE` = prelude + word dispatch
(`sr2lnkrtEdRv2Bd G eK eR eA eS (c 0)`) with the key `eK = sr2lnkrtEdRv2KyE Wn eZ eF`, row `eR`,
pool `eA` (at the prelude environment, level `25`), sig word `sr2lnkrtEdRv2SgE Wn G eP eQ`. The
position builders `eZ eF eP eQ` (`Sr2lnkrtTuNxB`) are hypotheses (they are built from the frame by
the TuNx machinery).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE Finset

/-- **The receiver record word expression.** -/
def sr2lnkrtEdVE (mo Wn G : ℕ) (Tab Meta : List ℕ) (FV FA FT : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (FTl OTl : List ℕ) (eZ eF eP eQ : ℕ → ℕ → Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lnkrtEdRv2Pre mo
    (sr2lnkrtEdRv2Bd G (sr2lnkrtEdRv2KyE Wn eZ eF)
      (sr2lnkreDn19XR Tab Meta FV FT Λ 25 10 14 11 12 13 1 17 21 22)
      (sr2lnkreDn19XA Tab Meta FA FT Λ FTl OTl 25 10 14 11 12 13 1 17 23 24)
      (sr2lnkrtEdRv2SgE Wn G eP eQ) (c 0))

/-- The time of a record word. -/
def sr2lnkrtEdVT (TR TA TKy TSg : ℕ) : ℕ := TR + TA + TKy + TSg + 4000

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 16000000 in
/-- **The receiver record word** `r` (`r < 9 + G`, plus the zero extra words). -/
theorem sr2lnkrtEdV_ok {Tab Meta : List ℕ} {FV FA FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL}
    {FTl OTl : List ℕ} {ks : ℕ → ℕ} {mo C P t Kc FR nT nF nB M x DW DL TT l' k' pO B Wn : ℕ}
    {dl : ℕ → ℕ} {J Dm Wm Rm X wm wmV wf : ℕ} {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ}
    (H0 : Sr2lnkrtEdSgPH W S PB D ν mo C P t Kc FR nT nF nB M)
    (H : Sr2lnkrtEdRv2PH W S PB D ν C x DW DL TT l' k' dl M)
    (Hr : Sr2lnkrtEdRdH W S PB D ν Tab Meta FV FA FT Λ FTl OTl t Kc ks FR DW nT nF nB wd dg J Dm
      Wm Rm M X wm wmV wf x k' (dl 6) (dl 4) (dl 7) (dl 5))
    (hlP : Λ.lP = 7) (hlt : Λ.lt = 8) (hlK : Λ.lK = 9)
    (hks : ∀ g < Λ.G, ν (P + (Λ.kOff + g)) = ks g) (kS : P + Λ.kOff + Λ.G ≤ S)
    (Kc0 : 0 < Kc) (ksle : ∀ g < Λ.G, ks g ≤ Kc)
    {eZ eF eP eQ : ℕ → ℕ → Sr2lnkrexE} {Zs f Pm Qm : ℕ → Bool} {tZ tF tP tQ : ℕ}
    {env : List ℕ} (hl : env.length = 7) (h1 : env.getD 1 0 = x) (h5 : env.getD 5 0 = C)
    {r cc vv j : ℕ} (h0 : env.getD 0 0 = r) (h2 : env.getD 2 0 = cc) (h3 : env.getD 3 0 = vv)
    (h4 : env.getD 4 0 = j)
    (hBv : ν (C + 13) = B) (hCS13 : C + 13 < S) (hCo13 : C + 13 < PB ∨ PB + D ≤ C + 13)
    (hpO : ν (C + 18) = pO)
    (hZ : Sr2lnkrtTuNxB W S PB D ν eZ (env ++ ([P, t, Kc, FR, nT, nF, nB] ++
      sr2lnkrtEdRv2PL DW DL l' k' dl)) (3 * nB * Wn) (fun p => if Zs p then 1 else 0) tZ)
    (hF : Sr2lnkrtTuNxB W S PB D ν eF (env ++ ([P, t, Kc, FR, nT, nF, nB] ++
      sr2lnkrtEdRv2PL DW DL l' k' dl)) (3 * nB * Wn) (fun p => if f p then 1 else 0) tF)
    (hP : Sr2lnkrtTuNxB W S PB D ν eP (env ++ ([P, t, Kc, FR, nT, nF, nB] ++
      sr2lnkrtEdRv2PL DW DL l' k' dl)) (3 * nB * Wn) (fun p => if Pm p then 1 else 0) tP)
    (hQ : Sr2lnkrtTuNxB W S PB D ν eQ (env ++ ([P, t, Kc, FR, nT, nF, nB] ++
      sr2lnkrtEdRv2PL DW DL l' k' dl)) (3 * nB * Wn) (fun p => if Qm p then 1 else 0) tQ)
    (hB1 : 1 ≤ B) (hWn : 1 ≤ Wn) (hG : 1 ≤ Λ.G) (hW1 : (1 : ℤ) ≤ W) (hpOM : pO + 1 ≤ M)
    (hMk : sr2lnkrtEdRv2KyV (if k' = dl 3 then 0 else 1) B (dl 1) l' k' (dl 3)
        (sr2lvgPack ((range (3 * nB * Wn)).filter fun p => Zs p) f) + B + l' + k' + dl 3 +
      3 * nB + Wn + 3 * nB * Wn +
      2 * sr2lvgPack ((range (3 * nB * Wn)).filter fun p => Zs p) f + 4 ≤ M)
    (hMs : r + 3 * nB + Wn + 3 * nB * Wn + Kc + Λ.G + 12 ≤ M)
    (hMd : r + cc + vv + j + Λ.G + 10 ≤ M) (hMc : 3 + 3 * nB + Wn + 3 * nB * Wn ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdVE mo Wn Λ.G Tab Meta FV FA FT Λ FTl OTl eZ eF eP eQ) env
      (sr2lnkrtEdRv2V Λ.G r cc vv j
        (sr2lnkrtEdRv2KyV (if k' = dl 3 then 0 else 1) B (dl 1) l' k' (dl 3)
          (sr2lvgPack ((range (3 * nB * Wn)).filter fun p => Zs p) f))
        (sr2lnkrtEdFlR Tab Meta FV FT Λ t Kc ks nT nF nB x k' wd dg (dl 6) (dl 4))
        (sr2lnkrtEdFlA Tab Meta FA FT Λ FTl OTl t Kc ks nT nF nB x k' wd dg (dl 7) (dl 5))
        (if (if k' = dl 3 then 0 else 1) = 0 then 0 else pO)
        (fun g => ((range (3 * nB * Wn)).filter fun p =>
          (Pm p && !Qm p && decide (p / Wn / 3 / Kc % Λ.G = g))).card) (fun _ => 0))
      (sr2lnkrtEdVT (sr2lnkrtEdFlTR Tab Meta FV FT Λ t Kc ks nB X wm wmV Wm Dm Rm)
        (sr2lnkrtEdFlTA Tab Meta FA FT Λ FTl OTl t Kc ks nB X wm wmV wf Wm Dm Rm)
        (sr2lnkrtEdRv2KyT (3 * nB * Wn) tZ tF) (sr2lnkrtEdRv2SgT (3 * nB * Wn) tP tQ)) := by
  have hWn' : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) Hr.MW
  suffices hb : Sr2lnkrexG W S PB D ν
      (sr2lnkrtEdRv2Bd Λ.G (sr2lnkrtEdRv2KyE Wn eZ eF)
        (sr2lnkreDn19XR Tab Meta FV FT Λ 25 10 14 11 12 13 1 17 21 22)
        (sr2lnkreDn19XA Tab Meta FA FT Λ FTl OTl 25 10 14 11 12 13 1 17 23 24)
        (sr2lnkrtEdRv2SgE Wn Λ.G eP eQ) (Sr2lnkrexE.c 0))
      (env ++ ([P, t, Kc, FR, nT, nF, nB] ++ sr2lnkrtEdRv2PL DW DL l' k' dl))
      (sr2lnkrtEdRv2V Λ.G r cc vv j
        (sr2lnkrtEdRv2KyV (if k' = dl 3 then 0 else 1) B (dl 1) l' k' (dl 3)
          (sr2lvgPack ((range (3 * nB * Wn)).filter fun p => Zs p) f))
        (sr2lnkrtEdFlR Tab Meta FV FT Λ t Kc ks nT nF nB x k' wd dg (dl 6) (dl 4))
        (sr2lnkrtEdFlA Tab Meta FA FT Λ FTl OTl t Kc ks nT nF nB x k' wd dg (dl 7) (dl 5))
        (if (if k' = dl 3 then 0 else 1) = 0 then 0 else pO)
        (fun g => ((range (3 * nB * Wn)).filter fun p =>
          (Pm p && !Qm p && decide (p / Wn / 3 / Kc % Λ.G = g))).card) (fun _ => 0))
      (sr2lnkrtEdFlTR Tab Meta FV FT Λ t Kc ks nB X wm wmV Wm Dm Rm +
        sr2lnkrtEdFlTA Tab Meta FA FT Λ FTl OTl t Kc ks nB X wm wmV wf Wm Dm Rm +
        sr2lnkrtEdRv2KyT (3 * nB * Wn) tZ tF + sr2lnkrtEdRv2SgT (3 * nB * Wn) tP tQ + 500 + 300) by
    unfold sr2lnkrtEdVE
    refine (sr2lnkrtEdRv2_pre H0 H hl h1 h5 hb).mono ?_
    unfold sr2lnkrtEdVT; omega
  set E : List ℕ := env ++ ([P, t, Kc, FR, nT, nF, nB] ++ sr2lnkrtEdRv2PL DW DL l' k' dl) with hE
  have hEl : E.length = 25 := by simp [hE, hl, sr2lnkrtEdRv2PL]
  have gd : ∀ k, E.getD (7 + k) 0 =
      ([P, t, Kc, FR, nT, nF, nB] ++ sr2lnkrtEdRv2PL DW DL l' k' dl).getD k 0 := fun k => by
    rw [hE, ← hl]; exact sr2lnkrexm_getD_app _ _ _
  have e10 : E.getD 10 0 = FR := by simpa [sr2lnkrtEdRv2PL] using gd 3
  have e11 : E.getD 11 0 = nT := by simpa [sr2lnkrtEdRv2PL] using gd 4
  have e12 : E.getD 12 0 = nF := by simpa [sr2lnkrtEdRv2PL] using gd 5
  have e13 : E.getD 13 0 = nB := by simpa [sr2lnkrtEdRv2PL] using gd 6
  have e14 : E.getD 14 0 = DW := by simpa [sr2lnkrtEdRv2PL] using gd 7
  have e16 : E.getD 16 0 = l' := by simpa [sr2lnkrtEdRv2PL] using gd 9
  have e17 : E.getD 17 0 = k' := by simpa [sr2lnkrtEdRv2PL] using gd 10
  have e18 : E.getD 18 0 = dl 1 := by simpa [sr2lnkrtEdRv2PL] using gd 11
  have e19 : E.getD 19 0 = dl 3 := by simpa [sr2lnkrtEdRv2PL] using gd 12
  have e20 : E.getD 20 0 = (if k' = dl 3 then 0 else 1) := by simpa [sr2lnkrtEdRv2PL] using gd 13
  have e21 : E.getD 21 0 = dl 6 := by simpa [sr2lnkrtEdRv2PL] using gd 14
  have e22 : E.getD 22 0 = dl 4 := by simpa [sr2lnkrtEdRv2PL] using gd 15
  have e23 : E.getD 23 0 = dl 7 := by simpa [sr2lnkrtEdRv2PL] using gd 16
  have e24 : E.getD 24 0 = dl 5 := by simpa [sr2lnkrtEdRv2PL] using gd 17
  have e0 : E.getD 0 0 = r := by rw [hE, sr2lnkrexm_getD_left _ (by omega), h0]
  have e1 : E.getD 1 0 = x := by rw [hE, sr2lnkrexm_getD_left _ (by omega), h1]
  have e2 : E.getD 2 0 = cc := by rw [hE, sr2lnkrexm_getD_left _ (by omega), h2]
  have e3 : E.getD 3 0 = vv := by rw [hE, sr2lnkrexm_getD_left _ (by omega), h3]
  have e4 : E.getD 4 0 = j := by rw [hE, sr2lnkrexm_getD_left _ (by omega), h4]
  have e5 : E.getD 5 0 = C := by rw [hE, sr2lnkrexm_getD_left _ (by omega), h5]
  have e7 : E.getD 7 0 = P := by simpa [sr2lnkrtEdRv2PL] using gd 0
  have e8 : E.getD 8 0 = t := by simpa [sr2lnkrtEdRv2PL] using gd 1
  have e9 : E.getD 9 0 = Kc := by simpa [sr2lnkrtEdRv2PL] using gd 2
  have Hrex : Sr2lnkrexrH Λ W S PB D ν E P t Kc ks :=
    ⟨by omega, by omega, by omega, by rw [hlP]; exact e7, by rw [hlt]; exact e8,
      by rw [hlK]; exact e9, hks, kS, H0.Pout, Kc0, ksle, H.SW⟩
  have gR := sr2lnkreDn19_RL Hr.HT Hr.MW Hr.SM Hrex Hr.B Hr.hnB Hr.hJ (ℓ := 25) (lFR := 10) (lDW := 14)
    (lnT := 11) (lnF := 12) (lnB := 13) (lx := 1) (lκ := 17) (lPV := 21) (lvo := 22) hEl
    ⟨by omega, e10⟩ ⟨by omega, e14⟩ ⟨by omega, e11⟩ ⟨by omega, e12⟩ ⟨by omega, e13⟩
    ⟨by omega, e1⟩ ⟨by omega, e17⟩ ⟨by omega, e21⟩ ⟨by omega, e22⟩ Hr.hx Hr.hκ Hr.hFT Hr.hFV Hr.hxX
    Hr.hwl Hr.hWD Hr.hdD Hr.hwlV Hr.hWV Hr.hW16V Hr.hPMR Hr.hVR
  have gA := sr2lnkreDn19_AL Hr.HT Hr.MW Hr.SM Hrex Hr.hFTl Hr.hOTl Hr.hwf Hr.B Hr.hnB Hr.hJ
    (ℓ := 25) (lFR := 10) (lDW := 14) (lnT := 11) (lnF := 12) (lnB := 13) (lx := 1) (lκ := 17)
    (lPA := 23) (lao := 24) hEl
    ⟨by omega, e10⟩ ⟨by omega, e14⟩ ⟨by omega, e11⟩ ⟨by omega, e12⟩ ⟨by omega, e13⟩
    ⟨by omega, e1⟩ ⟨by omega, e17⟩ ⟨by omega, e23⟩ ⟨by omega, e24⟩ Hr.hx Hr.hκ Hr.hFT Hr.hFA Hr.hxX
    Hr.hwl Hr.hWD Hr.hdD Hr.hwlA Hr.hWA Hr.hW16A Hr.hPMA Hr.hVA
  have gK := sr2lnkrtEdRv2_ky (e := E) Hr.MW H.SW hEl e5 e13 e16 e17 e18 e19 e20 hBv hCS13 hCo13 hZ hF
    hB1 hMk
  have gP := sr2lnkrtEdRv2_pp (e := E) Hr.MW H.SW (by omega) e5 e20
    (by split_ifs <;> omega) hpO (by have := H.CS; omega) (H.Cout 18 (by omega)) hpOM
  have gS : 9 ≤ r → Sr2lnkrexG W S PB D ν (sr2lnkrtEdRv2SgE Wn Λ.G eP eQ) E _ _ := fun hr =>
    sr2lnkrtEdRv2_sgw (e := E) Hr.MW hW1 hEl e0 e9 e13 hP hQ hr hWn Kc0 hG hMs
  have g0 := sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (n := 0) Hr.MW (by omega)
  exact sr2lnkrtEdRv2_bd (T := sr2lnkrtEdFlTR Tab Meta FV FT Λ t Kc ks nB X wm wmV Wm Dm Rm +
        sr2lnkrtEdFlTA Tab Meta FA FT Λ FTl OTl t Kc ks nB X wm wmV wf Wm Dm Rm +
        sr2lnkrtEdRv2KyT (3 * nB * Wn) tZ tF + sr2lnkrtEdRv2SgT (3 * nB * Wn) tP tQ + 500) Hr.MW
    (by omega) e0 e2 e3 e4 hMd (fun _ => gK.mono (by omega)) (fun _ => gR.mono (by unfold sr2lnkrtEdFlTR; omega))
    (fun _ => gA.mono (by unfold sr2lnkrtEdFlTA; omega)) (fun _ => gP.mono (by omega))
    (fun h _ => (gS h).mono (by omega)) (fun _ => g0.mono (by omega))

end Sr2lnkrexG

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
# Nested kind RAM, wEdges package: the receiver position builders (`ModSr2LayNestedKindRamEdDn3c`)

Prefix `sr2lnkrtEdBd`. Part Dn3. The builders `eZ eF eP eQ` of `sr2lnkrtEdVE` as `Sr2lnkrtTuNxB`
judgements at the Ed prelude environment (levels `x 1, FR 10, nT 11, nF 12, nB 13, DW 14, tx 15, l' 16,
k' 17, κ 19, b 20`): `P = Tgt λ` (target mask of the donor: tag index `tx = dl 2` at level 15, family `κ = dl 3`), `Q = b ? Env κ' : Tgt λ'` (receiver: tag index `x`, family `κ'`),
`Z = Q ∖ P`, `f` = donor bit of the staged words at `DW`. Values are the 0/1 mask values,
converted to booleans by `decide (· = 1)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

theorem sr2lnkrtEdBd_mkV_le (ks : ℕ → ℕ) (Wn G Kc p w0 w1 : ℕ) :
    sr2lnkrtTuNxMkV ks Wn G Kc p w0 w1 ≤ 1 := by
  unfold sr2lnkrtTuNxMkV
  split_ifs <;> omega

theorem sr2lnkrtEdBd_db_le (Wn : ℕ) (wd : ℕ → ℕ) (p : ℕ) : sr2lnkrtTuNxDbV Wn wd p ≤ 1 := by
  unfold sr2lnkrtTuNxDbV
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))

theorem sr2lnkrtEdBd_dec01 (n : ℕ) (h : n ≤ 1) : (if decide (n = 1) then 1 else 0 : ℕ) = n := by
  by_cases h1 : n = 1
  · simp [h1]
  · have : n = 0 := by omega
    simp [this]

/-- A 0/1 builder in boolean form. -/
theorem Sr2lnkrtTuNxB.sr2lnkrtEdBd_bool {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {eS : ℕ → ℕ → Sr2lnkrexE}
    {env : List ℕ} {m : ℕ} {val : ℕ → ℕ} {t : ℕ}
    (h : Sr2lnkrtTuNxB W S PB D ν eS env m val t) (h1 : ∀ p < m, val p ≤ 1) :
    Sr2lnkrtTuNxB W S PB D ν eS env m (fun p => if decide (val p = 1) then 1 else 0) t := by
  intro xs p hp
  have := h xs p hp
  beta_reduce
  rw [sr2lnkrtEdBd_dec01 _ (h1 p hp)]
  exact this

/-- The target mask value. -/
def sr2lnkrtEdBdTV (Tab Meta WM0 WM1 : List ℕ) (FT : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (t Kc : ℕ)
    (ks : ℕ → ℕ) (Wn nT nF nB x κ : ℕ) (dg : ℕ → ℕ) (p : ℕ) : ℕ :=
  sr2lnkrtTuNxMkV ks Wn Λ.G Kc p (sr2lnkrtTuNxTW0 Tab Meta WM0 Wn Λ.G Kc nT nF nB x κ dg p)
    (sr2lnkrtTuNxTW1 Tab Meta WM1 FT Λ t Kc ks Wn x p)

/-- The envelope mask value. -/
def sr2lnkrtEdBdEV (Tab Meta WE0 WE1 HY : List ℕ) (FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (t Kc : ℕ)
    (ks : ℕ → ℕ) (Wn nT nF nB κ : ℕ) (dg : ℕ → ℕ) (p : ℕ) : ℕ :=
  sr2lnkrtTuNxMkV ks Wn Λ.G Kc p (sr2lnkrtTuNxEW0 Tab Meta WE0 Wn Λ.G Kc nT nF nB κ dg p)
    (sr2lnkrtTuNxEW1 Tab Meta WE1 HY FF Λ t Kc ks Wn κ p)

/-- The donor-bit values. -/
def sr2lnkrtEdBdDV (Wn : ℕ) (wd : ℕ → ℕ → ℕ) (p : ℕ) : ℕ :=
  sr2lnkrtTuNxDbV Wn (fun j => wd (j / 3) (j % 3)) p

/-- The target mask time. -/
def sr2lnkrtEdBdTT (Tab Meta WM0 WM1 : List ℕ) (FT : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (t Kc : ℕ) (ks : ℕ → ℕ) (Wn mk X wm wm0 Dm Rm Wm wm1 : ℕ) : ℕ :=
  sr2lnkrtTuNxMkT (Sr2lnkrexG.sr2lnkrtTuNxT0T WM0.length wm0
      (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm))
    (Sr2lnkrexG.sr2lnkrtTuNxT1T WM1.length wm1 (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
      (15 + 80 + sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk)
        FT.wl.length wm)) Wm Wn mk

/-- The envelope mask time. -/
def sr2lnkrtEdBdET (Tab Meta WE0 WE1 HY : List ℕ) (FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (t Kc : ℕ) (ks : ℕ → ℕ) (Wn mk X wm we0 Dm Rm Wm we1 wy : ℕ) : ℕ :=
  sr2lnkrtTuNxMkT (Sr2lnkrexG.sr2lnkrtTuNxE0T WE0.length we0
      (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm))
    (Sr2lnkrexG.sr2lnkrtTuNxT1T WE1.length we1 (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
      (15 + 80 + sr2lnkrexeTDL X (FF.bs Λ t Kc ks).prod (t * Λ.G * Kc * FF.nk)
        FF.wl.length wm + 15 * HY.length + 30 * wy + 600)) Wm Wn mk

/-- The builder expressions. -/
def sr2lnkrtEdBdEP (Tab Meta WM0 WM1 : List ℕ) (FT : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (Wn : ℕ) :
    ℕ → ℕ → Sr2lnkrexE :=
  sr2lnkrtTuNxTB Tab Meta WM0 WM1 FT Λ Wn 10 11 12 13 15 19

def sr2lnkrtEdBdET' (Tab Meta WM0 WM1 WE0 WE1 HY : List ℕ) (FT FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (Wn : ℕ) : ℕ → ℕ → Sr2lnkrexE :=
  sr2lnkrtTuNxQB 20 (sr2lnkrtTuNxTB Tab Meta WM0 WM1 FT Λ Wn 10 11 12 13 1 17)
    (sr2lnkrtTuNxEB Tab Meta WE0 WE1 HY FF Λ Wn 10 11 12 13 17)

/-- The numeric facts of the builders (beyond `Sr2lnkrtEdRdH`). -/
structure Sr2lnkrtEdBdH (W : ℤ) (Tab Meta WM0 WM1 WE0 WE1 HY : List ℕ) (FT FF : Sr2lnkrexrF)
    (Λ : Sr2lnkrexrL) (t Kc : ℕ) (ks : ℕ → ℕ) (FR nT nF nB DW Dm Wm J M X wm wm0 wm1 we0 we1 wy Wn x tx k' κ0 : ℕ)
    (wd : ℕ → ℕ → ℕ) : Prop where
  hG : 1 ≤ Λ.G
  hWn : 1 ≤ Wn
  hnkE : FF.nk = 2
  hκ0 : κ0 < nF
  htxT : tx < nT
  htxX : tx ≤ X
  htxM : tx ≤ M
  hxM : x ≤ M
  hkX : k' ≤ X
  hkM : k' ≤ M
  hJ4 : 6 * Λ.G ≤ J
  hwlE : ∀ y ∈ FF.wl, y ≤ wm
  hWDE : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * FF.nk) Kc Λ.G FF.nk FF.wl.length wm +
      t * Λ.G * Kc * FF.nk + t * Λ.G * Kc + t * Λ.G + t + (FF.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ)
        ≤ W
  hdDl : ∀ j, incSplitDigit (FT.bs Λ t Kc ks) tx j ≤ Dm
  hdDe : ∀ j g, incSplitDigit (FF.bs Λ t Kc ks) k' j * 2 ^ HY.getD (g * 2 + 1) 0 ≤ Dm
  hwm0 : ∀ y ∈ WM0, y ≤ wm0
  hwm1 : ∀ y ∈ WM1, y ≤ wm1
  hWm0 : 2 ^ wm0 ≤ Wm
  hWm1 : 2 ^ wm1 ≤ Wm
  hwe0 : ∀ y ∈ WE0, y ≤ we0
  hwe1 : ∀ y ∈ WE1, y ≤ we1
  hWe0 : 2 ^ we0 ≤ Wm
  hWe1 : 2 ^ we1 ≤ Wm
  hwY : ∀ y ∈ HY, y ≤ wy
  hY2 : 2 ^ wy + wy + 1 ≤ M
  hYl : HY.length ≤ M
  hgM : 2 * Λ.G + 2 ≤ M
  hDm : Dm ≤ M
  hM0 : 2 ^ wm0 + wm0 + WM0.length + 6 * Λ.G + 12 + FR + nB * (nT + nF) + Dm + nT + nF + nB ≤ M
  hM1 : 2 ^ wm1 + wm1 + WM1.length + 6 * Λ.G + 12 + 2 * nB + 1 ≤ M
  hE0 : 2 ^ we0 + we0 + WE0.length + 6 * Λ.G + 12 + FR + nB * (nT + nF) + Dm + nT + nF + nB ≤ M
  hE1 : 2 ^ we1 + we1 + WE1.length + 6 * Λ.G + 12 + 2 * nB + 1 ≤ M
  hV : 3 * nB * Wn + Wn + Kc + 3 * Λ.G + 16 * (Wm + 2 ^ Wn + 4) + Wn + 8 ≤ M
  hmM : 3 * nB * Wn ≤ M
  hMd : 16 * (Wm + 2 ^ Wn + 4) + Wn + 3 * nB * Wn + DW + 3 * nB + 2 ≤ M

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 16000000 in
/-- **The receiver position builders.** -/
theorem sr2lnkrtEdBld {Tab Meta WM0 WM1 WE0 WE1 HY : List ℕ} {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL}
    {FTl OTl : List ℕ} {ks : ℕ → ℕ} {mo C P t Kc FR nT nF nB M x DW DL TT l' k' : ℕ}
    {dl : ℕ → ℕ} {J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy Wn : ℕ} {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ}
    (H0 : Sr2lnkrtEdSgPH W S PB D ν mo C P t Kc FR nT nF nB M)
    (H : Sr2lnkrtEdRv2PH W S PB D ν C x DW DL TT l' k' dl M)
    (Hr : Sr2lnkrtEdRdH W S PB D ν Tab Meta FV FA FT Λ FTl OTl t Kc ks FR DW nT nF nB wd dg J Dm
      Wm Rm M X wm wmV wf x k' (dl 6) (dl 4) (dl 7) (dl 5))
    (Bd : Sr2lnkrtEdBdH W Tab Meta WM0 WM1 WE0 WE1 HY FT FF Λ t Kc ks FR nT nF nB DW Dm Wm J M X wm wm0 wm1
      we0 we1 wy Wn x (dl 2) k' (dl 3) wd)
    (hlP : Λ.lP = 7) (hlt : Λ.lt = 8) (hlK : Λ.lK = 9)
    (hks : ∀ g < Λ.G, ν (P + (Λ.kOff + g)) = ks g) (kS : P + Λ.kOff + Λ.G ≤ S)
    (Kc0 : 0 < Kc) (ksle : ∀ g < Λ.G, ks g ≤ Kc)
    {env : List ℕ} (hl : env.length = 7) (h1 : env.getD 1 0 = x) (hW1 : (1 : ℤ) ≤ W) :
    let E := env ++ ([P, t, Kc, FR, nT, nF, nB] ++ sr2lnkrtEdRv2PL DW DL l' k' dl)
    let Pm : ℕ → Bool := fun p => decide (sr2lnkrtEdBdTV Tab Meta WM0 WM1 FT Λ t Kc ks Wn nT nF nB (dl 2)
      (dl 3) dg p = 1)
    let Tm : ℕ → Bool := fun p => decide (sr2lnkrtEdBdTV Tab Meta WM0 WM1 FT Λ t Kc ks Wn nT nF nB x
      k' dg p = 1)
    let Em : ℕ → Bool := fun p => decide (sr2lnkrtEdBdEV Tab Meta WE0 WE1 HY FF Λ t Kc ks Wn nT nF nB
      k' dg p = 1)
    let Qm : ℕ → Bool := fun p => if decide (k' ≠ dl 3) then Em p else Tm p
    let tP := sr2lnkrtEdBdTT Tab Meta WM0 WM1 FT Λ t Kc ks Wn (3 * nB * Wn) X wm wm0 Dm Rm Wm wm1
    let tT := sr2lnkrtEdBdTT Tab Meta WM0 WM1 FT Λ t Kc ks Wn (3 * nB * Wn) X wm wm0 Dm Rm Wm wm1
    let tE := sr2lnkrtEdBdET Tab Meta WE0 WE1 HY FF Λ t Kc ks Wn (3 * nB * Wn) X wm we0 Dm Rm Wm we1 wy
    Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtEdBdEP Tab Meta WM0 WM1 FT Λ Wn) E (3 * nB * Wn)
        (fun p => if Pm p then 1 else 0) tP ∧
    Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtEdBdET' Tab Meta WM0 WM1 WE0 WE1 HY FT FF Λ Wn) E (3 * nB * Wn)
        (fun p => if Qm p then 1 else 0) (40 + tT + tE) ∧
    Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtEdRv2Df (sr2lnkrtEdBdET' Tab Meta WM0 WM1 WE0 WE1 HY FT FF Λ Wn)
        (sr2lnkrtEdBdEP Tab Meta WM0 WM1 FT Λ Wn)) E (3 * nB * Wn)
        (fun p => if (Qm p && !Pm p) then 1 else 0) ((40 + tT + tE) + tP + 60) ∧
    Sr2lnkrtTuNxB W S PB D ν (fun ℓ lp => sr2lnkrtTuNxDbE 14 Wn ℓ lp) E (3 * nB * Wn)
        (fun p => if decide (sr2lnkrtEdBdDV Wn wd p = 1) then 1 else 0)
        (sr2lnkrtTuNxDbT Wn (3 * nB * Wn) Wm) := by
  intro E Pm Tm Em Qm tP tT tE
  have hEl : E.length = 25 := by simp [E, hl, sr2lnkrtEdRv2PL]
  have gd : ∀ k, E.getD (7 + k) 0 =
      ([P, t, Kc, FR, nT, nF, nB] ++ sr2lnkrtEdRv2PL DW DL l' k' dl).getD k 0 := fun k => by
    rw [show E = env ++ ([P, t, Kc, FR, nT, nF, nB] ++ sr2lnkrtEdRv2PL DW DL l' k' dl) from rfl, ← hl]
    exact sr2lnkrexm_getD_app _ _ _
  have e10 : E.getD 10 0 = FR := by simpa [sr2lnkrtEdRv2PL] using gd 3
  have e11 : E.getD 11 0 = nT := by simpa [sr2lnkrtEdRv2PL] using gd 4
  have e12 : E.getD 12 0 = nF := by simpa [sr2lnkrtEdRv2PL] using gd 5
  have e13 : E.getD 13 0 = nB := by simpa [sr2lnkrtEdRv2PL] using gd 6
  have e14 : E.getD 14 0 = DW := by simpa [sr2lnkrtEdRv2PL] using gd 7
  have e15 : E.getD 15 0 = dl 2 := by simpa [sr2lnkrtEdRv2PL] using gd 8
  have e17 : E.getD 17 0 = k' := by simpa [sr2lnkrtEdRv2PL] using gd 10
  have e19 : E.getD 19 0 = dl 3 := by simpa [sr2lnkrtEdRv2PL] using gd 12
  have e20 : E.getD 20 0 = (if k' = dl 3 then 0 else 1) := by simpa [sr2lnkrtEdRv2PL] using gd 13
  have e1 : E.getD 1 0 = x := by
    rw [show E = env ++ ([P, t, Kc, FR, nT, nF, nB] ++ sr2lnkrtEdRv2PL DW DL l' k' dl) from rfl,
      sr2lnkrexm_getD_left _ (by omega), h1]
  have e7 : E.getD 7 0 = P := by simpa [sr2lnkrtEdRv2PL] using gd 0
  have e8 : E.getD 8 0 = t := by simpa [sr2lnkrtEdRv2PL] using gd 1
  have e9 : E.getD 9 0 = Kc := by simpa [sr2lnkrtEdRv2PL] using gd 2
  have Hrex : Sr2lnkrexrH Λ W S PB D ν E P t Kc ks :=
    ⟨by omega, by omega, by omega, by rw [hlP]; exact e7, by rw [hlt]; exact e8,
      by rw [hlK]; exact e9, hks, kS, H0.Pout, Kc0, ksle, H.SW⟩
  have hMW := Hr.MW
  have hmle : 3 * nB * Wn ≤ nB * (3 * Wn) := le_of_eq (by ring)
  have Fr : Sr2lnkrtTuNxFr S PB D ν FR nT nF nB dg Dm :=
    ⟨Hr.B.hFR, Hr.B.FRS, Hr.B.hdg, Hr.B.dgD⟩
  -- P = Tgt λ
  have gP0 := sr2lnkrtTuNx_tBw (W := W) (S := S) (PB := PB) (D := D) (ν := ν) Hr.HT hMW Hrex Fr
    (Wn := Wn) (m := 3 * nB * Wn) (lFR := 10) (lnT := 11) (lnF := 12) (lnB := 13) (lx := 15) (lκ := 19)
    (x := dl 2) (κ := dl 3) (X := X) (wm := wm) (wm0 := wm0) (wm1 := wm1) (FT := FT) (WM0 := WM0)
    (WM1 := WM1) Bd.hG Bd.hWn Hr.hFT Hr.hnB hmle (by omega) ⟨by omega, e10⟩ ⟨by omega, e11⟩
    ⟨by omega, e12⟩ ⟨by omega, e13⟩ ⟨by omega, e15⟩ ⟨by omega, e19⟩ Bd.htxT Bd.hκ0 Bd.htxX Bd.htxM
    Bd.hJ4 Hr.hwl Hr.hWD Bd.hwm0 Bd.hwm1 Bd.hWm0 Bd.hWm1 Bd.hdDl Bd.hM0 Bd.hM1 Bd.hV Bd.hmM
  have gT0 := sr2lnkrtTuNx_tBw (W := W) (S := S) (PB := PB) (D := D) (ν := ν) Hr.HT hMW Hrex Fr
    (Wn := Wn) (m := 3 * nB * Wn) (lFR := 10) (lnT := 11) (lnF := 12) (lnB := 13) (lx := 1) (lκ := 17)
    (x := x) (κ := k') (X := X) (wm := wm) (wm0 := wm0) (wm1 := wm1) (FT := FT) (WM0 := WM0)
    (WM1 := WM1) Bd.hG Bd.hWn Hr.hFT Hr.hnB hmle (by omega) ⟨by omega, e10⟩ ⟨by omega, e11⟩
    ⟨by omega, e12⟩ ⟨by omega, e13⟩ ⟨by omega, e1⟩ ⟨by omega, e17⟩ Hr.hx Hr.hκ Hr.hxX Bd.hxM
    Bd.hJ4 Hr.hwl Hr.hWD Bd.hwm0 Bd.hwm1 Bd.hWm0 Bd.hWm1 Hr.hdD Bd.hM0 Bd.hM1 Bd.hV Bd.hmM
  have gE0 := sr2lnkrtTuNx_eBw (W := W) (S := S) (PB := PB) (D := D) (ν := ν) Hr.HT hMW (FF := FF)
    Hrex Fr (Wn := Wn) (m := 3 * nB * Wn) (lFR := 10) (lnT := 11) (lnF := 12) (lnB := 13) (lκ := 17)
    (κ := k') (X := X) (wm := wm) (wm0 := we0) (wm1 := we1) (wy := wy) (WM0 := WE0) (WM1 := WE1)
    (HY := HY) Bd.hG Bd.hWn Bd.hnkE Hr.hnB hmle (by omega) ⟨by omega, e10⟩ ⟨by omega, e11⟩
    ⟨by omega, e12⟩ ⟨by omega, e13⟩ ⟨by omega, e17⟩ Hr.hκ Bd.hkX Bd.hkM Bd.hJ4 Bd.hwlE Bd.hWDE
    Bd.hwe0 Bd.hwe1 Bd.hWe0 Bd.hWe1 Bd.hwY Bd.hY2 Bd.hYl Bd.hgM Bd.hdDe Bd.hDm Bd.hE0 Bd.hE1 Bd.hV
    Bd.hmM
  have hP : Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtEdBdEP Tab Meta WM0 WM1 FT Λ Wn) E (3 * nB * Wn)
      (fun p => if Pm p then 1 else 0) tP :=
    gP0.sr2lnkrtEdBd_bool (fun p _ => sr2lnkrtEdBd_mkV_le _ _ _ _ _ _ _)
  have hT : Sr2lnkrtTuNxB W S PB D ν
      (sr2lnkrtTuNxTB Tab Meta WM0 WM1 FT Λ Wn 10 11 12 13 1 17) E (3 * nB * Wn)
      (fun p => if Tm p then 1 else 0) tT :=
    gT0.sr2lnkrtEdBd_bool (fun p _ => sr2lnkrtEdBd_mkV_le _ _ _ _ _ _ _)
  have hE : Sr2lnkrtTuNxB W S PB D ν
      (sr2lnkrtTuNxEB Tab Meta WE0 WE1 HY FF Λ Wn 10 11 12 13 17) E (3 * nB * Wn)
      (fun p => if Em p then 1 else 0) tE :=
    gE0.sr2lnkrtEdBd_bool (fun p _ => sr2lnkrtEdBd_mkV_le _ _ _ _ _ _ _)
  have hQ : Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtEdBdET' Tab Meta WM0 WM1 WE0 WE1 HY FT FF Λ Wn) E (3 * nB * Wn)
      (fun p => if Qm p then 1 else 0) (40 + tT + tE) := by
    have := Sr2lnkrtTuNxB.sr2lnkrtTuNx_q (lb := 20) (b := decide (k' ≠ dl 3)) (hlb := by omega)
      (vb := by rw [e20]; by_cases hk : k' = dl 3 <;> simp [hk]) hW1 hT hE
    exact this
  refine ⟨hP, hQ, Sr2lnkrtTuNxB.sr2lnkrtEdRv2_df hW1 hQ hP, ?_⟩
  have gdb := sr2lnkrtTuNx_db (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E)
    (lDW := 14) (DW := DW) (Wn := Wn) (N := 3 * nB * Wn) (nW := 3 * nB) (Wm := Wm) (M := M)
    (wd := fun j => wd (j / 3) (j % 3)) (by omega) e14 Bd.hWn (le_of_eq (by ring))
    (fun j hj => by
      have := Hr.B.hwd (j / 3) (by omega) (j % 3) (by omega)
      rwa [show DW + 3 * (j / 3) + j % 3 = DW + j by omega] at this)
    (fun j hj => Hr.B.wdW (j / 3) (by omega) (j % 3) (by omega))
    (by have := Hr.B.hDW; omega) Hr.B.DWS H.SW hMW Bd.hMd
  exact gdb.sr2lnkrtEdBd_bool (fun p _ => sr2lnkrtEdBd_db_le _ _ _)

end Sr2lnkrexG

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
# Nested kind RAM, wEdges package: the donor bit bridge (`ModSr2LayNestedKindRamEdDn5h`)

Prefix `sr2lnkre`. **`sr2lnkre_fb_eq`**: the donor-bit builder value `sr2lnkrtEdBdDV` (Dn3c), on
staged words `wd (bIx s g c) k = nktRd (nktBit fp t v a) s g c k`, is the bit `nktBit fp t v a p`
(for positions `p < nktNPos t`).
-/

namespace APSPResearch.Modular.SharedRows

section FB

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))

theorem sr2lnkre_fb_eq {v a : ℕ} {wd : ℕ → ℕ → ℕ}
    (hwd : ∀ s < t, ∀ g < sr2lnklG ent, ∀ c < Γ.Kc, ∀ k < 3,
      wd (Z.bIx s g c) k = Γ.nktRd (Γ.nktBit fp t v a) s g c k) {p : ℕ}
    (hp : p < Γ.nktNPos t) :
    decide (sr2lnkrtEdBdDV Γ.nktW wd p = 1) = Γ.nktBit fp t v a p := by
  have hK : 0 < Γ.Kc := by
    unfold Sr2lnklGeo.nktNPos at hp
    exact Nat.pos_of_ne_zero fun h => by simp [h] at hp
  have hG : 0 < sr2lnklG ent := by
    unfold Sr2lnklGeo.nktNPos at hp
    exact Nat.pos_of_ne_zero fun h => by simp [h] at hp
  have h := sr2lnkrtTuNx_db_eq Γ fp (t := t) (v := v) (a := a) (wd := fun j => wd (j / 3) (j % 3))
    (fun β hβ k hk => by
      show wd ((3 * β + k) / 3) ((3 * β + k) % 3) = _
      rw [show (3 * β + k) / 3 = β by omega, show (3 * β + k) % 3 = k by omega]
      have hs : β / Γ.Kc / sr2lnklG ent < t := by
        rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
        calc β < t * sr2lnklG ent * Γ.Kc := hβ
          _ = t * (Γ.Kc * sr2lnklG ent) := by ring
      have := hwd _ hs (β / Γ.Kc % sr2lnklG ent) (Nat.mod_lt _ hG) (β % Γ.Kc) (Nat.mod_lt _ hK) k hk
      have e : Z.bIx (β / Γ.Kc / sr2lnklG ent) (β / Γ.Kc % sr2lnklG ent) (β % Γ.Kc) = β := by
        unfold Sr2lnkdSplit.bIx
        have e1 : (β / Γ.Kc / sr2lnklG ent * sr2lnklG ent + β / Γ.Kc % sr2lnklG ent) = β / Γ.Kc :=
          Nat.div_add_mod' _ _
        rw [e1]; exact Nat.div_add_mod' _ _
      rw [e] at this; exact this) hp
  unfold sr2lnkrtEdBdDV
  rw [h]
  cases Γ.nktBit fp t v a p <;> simp

end FB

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
# Nested kind RAM, edge writer: phase A then the tail (`ModSr2LayNestedKindRamEdTopP`)

Prefix `sr2lnkrtEdTopP`. The procedure `sr2lnkrtEdTopPBody iR iTl w` (args
`[C, REC, SIDE, EDG, OUTC, PBt, GS, WS, numR, numJ, nT]`, local `11 = m`) runs phase A
(`sr2lnkrtEdPlRBody`, `cnt = 0`) and then the tail (`sr2lnkrtEdTlBody`) on the `m` records.
**`sr2lnkrtEdTopP_meets`**: under the phase A bundle `Sr2lnkrtEdPlH` (records
`Sr2lnkrtEdRwRec`, zones `sr2lnkrtEdRwZ`) and the enumeration facts (nodup, toFinset = edges)
it returns `END` with `Sr2lcEdgesLoc μ' EDG CLS nb END …`, `CLS = EDG + 1 + 5m`, `m ≤ cap`.
Memory below `EDG`, except `OUTC`, is unchanged.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **Phase A, then the tail.** Args `[C, REC, SIDE, EDG, OUTC, PBt, GS, WS, numR, numJ, nT]`. -/
def sr2lnkrtEdTopPBody (iR iTl w : ℕ) : Stmt :=
  .call iR [v 8, k 0, v 9, v 0, v 10] 11 ;;
  .call iTl [v 11, v 1, v 2, v 3, v 4, k w, v 5, v 6, v 7] 0

/-- Its time. -/
def sr2lnkrtEdTopPT (numR numJ nT Tp Tr cap nb : ℕ) : ℕ :=
  sr2lnkrtEdPlRT numR numJ nT Tp Tr + sr2lnkrtEdTlT cap nb + 40

theorem sr2lnkrtEdTopP_tlT_mono {m cap : ℕ} (nb : ℕ) (h : m ≤ cap) :
    sr2lnkrtEdTlT m nb ≤ sr2lnkrtEdTlT cap nb := by
  unfold sr2lnkrtEdTlT sr2lnkrtEdTlS
  have h1 : Nat.log 2 m ≤ Nat.log 2 cap := Nat.log_mono_right h
  have h2 : (m + 1) * (Nat.log 2 m + 1) ≤ (cap + 1) * (Nat.log 2 cap + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : (365 + 100 * nb) * m ≤ (365 + 100 * nb) * cap := Nat.mul_le_mul_left _ h
  nlinarith

theorem sr2lnkrtEdTopP_len {E : Type} (en : ℕ → ℕ → Bool) (rf : ℕ → ℕ → ℕ → Option E)
    (nX numJ : ℕ) : ∀ numR, (sr2lnkrtEdPlR en rf nX numJ numR).length ≤ numR * numJ * nX := by
  have hX : ∀ v j n, (sr2lnkrtEdPlX rf v j n).length ≤ n := by
    intro v j n
    induction n with
    | zero => simp [sr2lnkrtEdPlX]
    | succ n ih =>
      rw [sr2lnkrtEdPlX_succ, List.length_append]
      have : (rf v j n).toList.length ≤ 1 := by cases rf v j n <;> simp
      omega
  have hD : ∀ v j, (sr2lnkrtEdPlD en rf nX v j).length ≤ nX := by
    intro v j; unfold sr2lnkrtEdPlD; split_ifs
    · exact hX v j nX
    · simp
  have hJ : ∀ v n, (sr2lnkrtEdPlJ en rf nX v n).length ≤ n * nX := by
    intro v n
    induction n with
    | zero => simp [sr2lnkrtEdPlJ]
    | succ n ih =>
      rw [sr2lnkrtEdPlJ_succ, List.length_append]
      have := hD v n
      rw [Nat.succ_mul]; omega
  intro numR
  induction numR with
  | zero => simp [sr2lnkrtEdPlR]
  | succ n ih =>
    rw [sr2lnkrtEdPlR_succ, List.length_append]
    have := hJ n numJ
    rw [Nat.succ_mul, Nat.add_mul]; omega

section TopP

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {t : ℕ}
  {fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))} {Y : Sr2lnktFS Γ}
  {numR numI numJ w nPv : ℕ} {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nPv}
  {F : Sr2lcFrame numR numJ nPv} {B : ℕ}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- **Phase A, then the tail, meets its specification.** -/
theorem sr2lnkrtEdTopP_meets {lim : Limits} {P : Program}
    {p d iR iJ iD iPrep iX iRecv iTl iSort iScan iCls z iDiv iPow iLog : ℕ} {nb : ℕ}
    (hp : P[p]? = some (sr2lnkrtEdTopPBody iR iTl (1 + nb)))
    (hR : P[iR]? = some (sr2lnkrtEdPlRBody iJ)) (hJ : P[iJ]? = some (sr2lnkrtEdPlJBody iD))
    (hdn : P[iD]? = some (sr2lnkrtEdPlDBody iPrep iX))
    (hx : P[iX]? = some (sr2lnkrtEdPlXBody iRecv))
    (hTl : P[iTl]? = some (sr2lnkrtEdTlBody iSort iScan iCls))
    (hsort : P[iSort]? = some APSPResearch.Frontier.h2q3sSortBody)
    (hscan : P[iScan]? = some (sr2lnkrtEdScProc z iDiv iPow iLog))
    (hcls : P[iCls]? = some (sr2lnkrtEdClProc z iDiv iPow iLog))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (hz : 7 ≤ z)
    (lw kw : Sr2lcEdge numR numJ nPv → ℤ) (popF : Bool × ℕ × ℕ × ℕ → ℕ)
    (sigF : Bool × ℕ × ℕ × ℕ → List ℕ) (rowX : Sr2lcEdge numR numJ nPv → List ℤ)
    {en : ℕ → ℕ → Bool} {rf : ℕ → ℕ → ℕ → Option (Sr2lcEdge numR numJ nPv)}
    {Wr Wd : ℕ → Prop} {RdG : (ℕ → ℤ) → Prop} {RdD : ℕ → ℕ → (ℕ → ℤ) → Prop}
    {C REC SIDE EX EDG OUTC PBt GS WS nT cap Tp Tr : ℕ} {μ : ℕ → ℤ}
    (H : Sr2lnkrtEdPlH lim P iPrep iRecv (d + 1 + 3) (d + 1 + 4)
      (Sr2lnkrtEdRwRec REC SIDE EX (1 + nb) cap
        (sr2lnkrtEdSrRow (fun x => sr2lnkrtEdKey B (sr2lnktEdgeT Γ t fp Y π x)) lw kw)
        (sr2lnkrtEdRtSide Γ t fp Y π popF sigF) rowX)
      (sr2lnkrtEdRwZ REC SIDE EX (1 + nb) cap) Wr Wd en rf numR numJ nT C cap Tp Tr RdG RdD)
    (hWd : ∀ a, Wd a → ¬ sr2lnkrtEdRwT REC SIDE EX (1 + nb) cap a) (hWr : ∀ a, Wr a → Wd a)
    (hWdE : ∀ a, Wd a → EDG ≤ a) (h0 : RdG μ)
    (hcap : (sr2lnkrtEdPlR en rf nT numJ numR).length ≤ cap)
    (hnd : (sr2lnkrtEdPlR en rf nT numJ numR).Nodup)
    (hset : (sr2lnkrtEdPlR en rf nT numJ numR).toFinset = sr2lcEdges inst π F)
    (hB : ∀ y ∈ sr2lcEdges inst π F, Sr2lnkrtEdBd B (sr2lnktEdgeT Γ t fp Y π y))
    (hsig : ∀ e ∈ sr2lnktTrips Γ t fp Y inst π F, (sigF e).length = nb)
    (hwd : ∀ x ∈ sr2lnkrtEdPlR en rf nT numJ numR, ∀ i < cap, ∀ f < 8,
      |(sr2lnkrtEdSrRow (fun x => sr2lnkrtEdKey B (sr2lnktEdgeT Γ t fp Y π x)) lw kw
        (x, i)).getD f 0| ≤ lim.word)
    (hstd : Std lim)
    (o0 : OUTC < EDG) (o1 : EDG + 2 + (6 + nb) * cap ≤ PBt) (o2 : PBt + 16 ≤ REC)
    (o3 : REC + 8 * cap ≤ GS) (o4 : GS + cap ≤ WS) (o5 : WS + 8 * cap ≤ SIDE)
    (o6 : SIDE + cap * (1 + nb) ≤ EX) (o7 : EX ≤ lim.space)
    (hnbw : ((1 + nb : ℕ) : ℤ) ≤ lim.word) (hnw : (nT : ℤ) ≤ lim.word) (hjw : (numJ : ℤ) ≤ lim.word) (hrw : (numR : ℤ) ≤ lim.word)
    (hd : d + 1 + 4 < lim.depth) :
    Meets lim P p d [(C : ℤ), (REC : ℤ), (SIDE : ℤ), (EDG : ℤ), (OUTC : ℤ), (PBt : ℤ), (GS : ℤ),
        (WS : ℤ), (numR : ℤ), (numJ : ℤ), (nT : ℤ)] μ
      (sr2lnkrtEdTopPT numR numJ nT Tp Tr cap nb)
      fun res μ' => ∃ CLS END m : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧ m ≤ cap ∧
        CLS = EDG + 1 + 5 * m ∧
        END = CLS + 1 + (sr2lnktTrips Γ t fp Y inst π F).length * (1 + nb) ∧
        m = (sr2lnkrtEdPlR en rf nT numJ numR).length ∧
        Sr2lcEdgesLoc μ' EDG CLS nb END inst π F
          (fun x => (sr2lnktTrips Γ t fp Y inst π F).idxOf (sr2lnktEdgeT Γ t fp Y π x))
          ((sr2lnktTrips Γ t fp Y inst π F).map fun e => (popF e, sigF e)) ∧
        ∀ a, a < EDG → a ≠ OUTC → μ' a = μ a := by
  have HZ := sr2lnkrtEdRw_Z (sr2lnkrtEdSrRow (fun x => sr2lnkrtEdKey B
      (sr2lnktEdgeT Γ t fp Y π x)) lw kw) (sr2lnkrtEdRtSide Γ t fp Y π popF sigF) rowX
    (REC := REC) (SIDE := SIDE) (EX := EX) (w := 1 + nb) (cap := cap)
    (by omega) (by omega) hWd hWr
  have hcw : (cap : ℤ) ≤ lim.word := by
    have := hstd.space_le
    exact le_trans (by exact_mod_cast (show cap ≤ lim.space by nlinarith)) this
  have hw0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hnw
  have hPl := sr2lnkrtEdPlR_meets (d := d + 1) hR hJ hdn hx HZ H 0 h0 (by omega) hnw hjw hrw hd
  refine Meets.of_body hp ?_
  unfold sr2lnkrtEdTopPBody sr2lnkrtEdTopPT
  refine Ends.callToThen hPl (fun r1 μ1 ⟨e1, hrec, hfr⟩ => ?_) (by
      refine ⟨?_, ?_⟩
      · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [Expr.Safe, hw0]
      · simp [frame]) (by omega) (by light_time)
  simp only [Nat.zero_add] at e1 hrec
  subst e1
  generalize hL : sr2lnkrtEdPlR en rf nT numJ numR = L at *
  have hrec' : sr2lnkrtEdPlRecs (Sr2lnkrtEdRwRec REC SIDE EX (1 + nb) cap
      (sr2lnkrtEdSrRow (fun x => sr2lnkrtEdKey B (sr2lnktEdgeT Γ t fp Y π x)) lw kw)
      (sr2lnkrtEdRtSide Γ t fp Y π popF sigF) rowX) μ1 0 L := hrec
  have hm8 : 8 * L.length ≤ 8 * cap := Nat.mul_le_mul_left _ hcap
  have hm6 : (6 + nb) * L.length ≤ (6 + nb) * cap := Nat.mul_le_mul_left _ hcap
  have hTL := sr2lnkrtEdRt_tlL lw kw popF sigF rowX (OUTC := OUTC) (EDG := EDG) (PB := PBt)
    (GS := GS) (WS := WS) hrec' hstd hwd o0 (by omega) o2 (by omega) (by omega) (by omega)
    (by omega)
  have hside := sr2lnkrtEdRt_side lw kw popF sigF rowX hrec'
  have hnd' : (L.zipIdx.map Prod.fst).Nodup := by rw [sr2lnkrtEdRw_fst]; exact hnd
  have hset' : (L.zipIdx.map Prod.fst).toFinset = sr2lcEdges inst π F := by
    rw [sr2lnkrtEdRw_fst]; exact hset
  have hT := sr2lnkrtEdTl_meets (dp := d + 1) hTl hsort hscan hcls hdiv hpow hlog hz lw kw
    hnd' hset' hB popF sigF hsig hTL hside (by omega)
  have hTm := sr2lnkrtEdTopP_tlT_mono nb hcap
  refine Ends.callTo hT (fun r2 μ2 ⟨CLS, END, e2, hO, hCLS, hEND, hloc, hfr2⟩ => ?_) (by
      refine ⟨?_, ?_⟩
      · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Expr.Safe, hw0] <;> push_cast at hnbw <;> exact hnbw
      · simp [frame, setLocal]) (by omega) (by light_time)
  refine ⟨CLS, END, L.length, by simpa [frame, setLocal] using e2, hO, hcap, hCLS, hEND, rfl,
    hloc, fun a ha hne => ?_⟩
  dsimp only
  rw [hfr2 a ha hne]
  refine hfr a (fun hw => by have := hWdE a hw; omega) fun c' hz' => ?_
  exfalso
  obtain ⟨-, h | h | h⟩ := hz'
  · omega
  · have : SIDE ≤ a := le_trans (Nat.le_add_right _ _) h.1
    omega
  · have : EX ≤ a := le_trans (Nat.le_add_right _ _) h.1
    omega

end TopP

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wEdges package: the key bound (`ModSr2LayNestedKindRamEdDn5b`)

Prefix `sr2lnkre`. Part Dn5 (key bound `hB` of `sr2lnkrtEdTopP_meets`): every edge tuple has
`λ < PA`, `κ < max PA nF`, `z < 2^{nktNPos}`, so all components are below `B = PA · nF · 2^{W3}` as soon
as `nktNPos ≤ W3`, `1 ≤ PA`, `1 ≤ nF`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Key

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))

theorem sr2lnkre_tupOf_bd {l l' : ℕ} (f : ℕ → Bool) {W3 B : ℕ}
    (hl : l < Γ.PA t) (hl' : l' < Γ.PA t) (hN : Γ.nktNPos t ≤ W3) (hPA : 1 ≤ Γ.PA t) (hF : 1 ≤ Z.nFam t)
    (hB : B = Γ.PA t * Z.nFam t * 2 ^ W3) :
    Sr2lnkrtEdBd B (sr2lnktTupOf Γ t fp (sr2lnktYOf Z t fp) l l' f) := by
  have hP : Γ.PA t ≤ B := by
    rw [hB]
    calc Γ.PA t = Γ.PA t * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hF) (Nat.one_le_two_pow)
  have hFB : Z.nFam t ≤ B := by
    rw [hB]
    calc Z.nFam t = 1 * Z.nFam t * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hPA le_rfl) (Nat.one_le_two_pow)
  have hZB : 2 ^ W3 ≤ B := by
    rw [hB]
    calc 2 ^ W3 = 1 * 1 * 2 ^ W3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hPA hF)
  refine ⟨hl.trans_le hP, ?_, ?_⟩
  · show sr2lnktK Γ (sr2lnktYOf Z t fp) l l' < B
    unfold sr2lnktK
    split_ifs
    · exact (sr2lnkec_famIx_lt Z t l').trans_le hFB
    · exact hl'.trans_le hP
  · unfold sr2lnktTupOf
    refine lt_of_lt_of_le (sr2lvg_pack_lt _ _) ?_
    refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) hZB
    refine le_trans (Finset.card_le_card ((sdiff_subset).trans (sr2lnkrtEdZs_Q_sub Γ t fp Z _ _))) ?_
    rw [Finset.card_range]; exact hN

/-- **The key bound** for every edge. -/
theorem sr2lnkre_edge_bd {numR numJ nPv : ℕ} (π : Fin numJ → Fin nPv) (x : Sr2lcEdge numR numJ nPv)
    {W3 B : ℕ} (hN : Γ.nktNPos t ≤ W3) (hPA : 1 ≤ Γ.PA t) (hF : 1 ≤ Z.nFam t)
    (hB : B = Γ.PA t * Z.nFam t * 2 ^ W3) :
    Sr2lnkrtEdBd B (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x) :=
  sr2lnkre_tupOf_bd Z t fp _ (Γ.tag_lt t _) (Γ.tag_lt t _) hN hPA hF hB

theorem sr2lnkre_step_lt {u m B k : ℕ} (hu : u < m) (hk : k < B) : u * B + k < m * B := by
  have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hu)
  rw [Nat.succ_mul] at this
  omega

/-- The key of a bounded tuple is below `2 B^3`. -/
theorem sr2lnkre_key_lt {B : ℕ} {e : Bool × ℕ × ℕ × ℕ} (h : Sr2lnkrtEdBd B e) :
    sr2lnkrtEdKey B e < 2 * B ^ 3 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hb : (if e.1 then 1 else 0) < 2 := by split_ifs <;> omega
  unfold sr2lnkrtEdKey
  have a1 := sr2lnkre_step_lt hb h1
  have a2 := sr2lnkre_step_lt a1 h2
  have a3 := sr2lnkre_step_lt a2 h3
  calc _ < 2 * B * B * B := a3
    _ = 2 * B ^ 3 := by ring

end Key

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
# Nested kind RAM, wEdges package: the key / sig bridges (`ModSr2LayNestedKindRamEdDn5d`)

Prefix `sr2lnkre`. Pure bridges from the receiver word expressions (Dn3b `sr2lnkrtEdRv2V`) to the
tuple of an edge: with the boolean masks `Pm, Tm, Em` of the builders (`Dn3c`) and
`Qm p = if k' ≠ κ then Em p else Tm p`, the key value is `sr2lnkrtEdKey B (sr2lnktTupOf Γ t fp Y l l' f)`
(**`sr2lnkre_key_eq`**) and the sig counts are `sr2lnktSig` (**`sr2lnkre_sig_eq`**).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section KeyBr

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))

/-- The envelope-or-target mask of the receiver decides `Q`. -/
theorem sr2lnkre_Qm {l l' : ℕ} {Pm Tm Em : ℕ → Bool} {m : ℕ} (hm : m = Γ.nktNPos t) {p : ℕ}
    (hp : p < m)
    (hT : Tm p = true ↔ p ∈ Γ.nktTgt fp t l')
    (hE : Em p = true ↔ p ∈ (sr2lnktYOf Z t fp).env (Z.famIx t l')) :
    (if decide (Z.famIx t l' ≠ Z.famIx t l) = true then Em p else Tm p) = true ↔
      p ∈ sr2lnktQ Γ t fp (sr2lnktYOf Z t fp) (sr2lnktB Γ (sr2lnktYOf Z t fp) l l')
        (sr2lnktK Γ (sr2lnktYOf Z t fp) l l') := by
  have hf : (sr2lnktYOf Z t fp).fam = Z.famIx t := rfl
  unfold sr2lnktQ sr2lnktK sr2lnktB
  simp only [hf]
  by_cases h : Z.famIx t l' = Z.famIx t l
  · simp [h, hT]
  · simp [h, hE]

/-- **The set of the tuple bits** is the filter of the builder masks. -/
theorem sr2lnkre_zs_eq {l l' : ℕ} {Pm Qm : ℕ → Bool} {m : ℕ} (hm : m = Γ.nktNPos t)
    (hP : ∀ p < m, Pm p = true ↔ p ∈ Γ.nktTgt fp t l)
    (hQ : ∀ p < m, Qm p = true ↔ p ∈ sr2lnktQ Γ t fp (sr2lnktYOf Z t fp)
      (sr2lnktB Γ (sr2lnktYOf Z t fp) l l') (sr2lnktK Γ (sr2lnktYOf Z t fp) l l'))
    (hQr : sr2lnktQ Γ t fp (sr2lnktYOf Z t fp)
      (sr2lnktB Γ (sr2lnktYOf Z t fp) l l') (sr2lnktK Γ (sr2lnktYOf Z t fp) l l') ⊆ range m) :
    (range m).filter (fun p => Qm p && !Pm p) =
      sr2lnktZS Γ t fp (sr2lnktYOf Z t fp) (sr2lnktB Γ (sr2lnktYOf Z t fp) l l') l
        (sr2lnktK Γ (sr2lnktYOf Z t fp) l l') := by
  have hsub : ∀ p ∈ sr2lnktQ Γ t fp (sr2lnktYOf Z t fp)
      (sr2lnktB Γ (sr2lnktYOf Z t fp) l l') (sr2lnktK Γ (sr2lnktYOf Z t fp) l l'), p < m := by
    intro p hp
    exact Finset.mem_range.1 (hQr hp)
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, sr2lnktZS, Finset.mem_sdiff,
    Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨hpm, hq, hpn⟩
    refine ⟨(hQ p hpm).1 hq, fun h => ?_⟩
    have := (hP p hpm).2 h
    rw [hpn] at this; exact absurd this (by simp)
  · rintro ⟨hq, hpn⟩
    have hpm := hsub p hq
    refine ⟨hpm, (hQ p hpm).2 hq, ?_⟩
    cases h : Pm p
    · rfl
    · exact absurd ((hP p hpm).1 h) hpn

/-- **The key word is the key of the edge tuple.** -/
theorem sr2lnkre_key_eq {l l' : ℕ} {Pm Qm : ℕ → Bool} {m : ℕ} (hm : m = Γ.nktNPos t)
    (hP : ∀ p < m, Pm p = true ↔ p ∈ Γ.nktTgt fp t l)
    (hQ : ∀ p < m, Qm p = true ↔ p ∈ sr2lnktQ Γ t fp (sr2lnktYOf Z t fp)
      (sr2lnktB Γ (sr2lnktYOf Z t fp) l l') (sr2lnktK Γ (sr2lnktYOf Z t fp) l l'))
    (hQr : sr2lnktQ Γ t fp (sr2lnktYOf Z t fp)
      (sr2lnktB Γ (sr2lnktYOf Z t fp) l l') (sr2lnktK Γ (sr2lnktYOf Z t fp) l l') ⊆ range m)
    (f : ℕ → Bool) (fb : ℕ → Bool)
    (hf : ∀ p ∈ sr2lnktZS Γ t fp (sr2lnktYOf Z t fp) (sr2lnktB Γ (sr2lnktYOf Z t fp) l l') l
      (sr2lnktK Γ (sr2lnktYOf Z t fp) l l'), fb p = f p) (B : ℕ) :
    sr2lnkrtEdRv2KyV (if Z.famIx t l' = Z.famIx t l then 0 else 1) B l l' (Z.famIx t l')
        (Z.famIx t l) (sr2lvgPack ((range m).filter fun p => Qm p && !Pm p) fb) =
      sr2lnkrtEdKey B (sr2lnktTupOf Γ t fp (sr2lnktYOf Z t fp) l l' f) := by
  rw [sr2lnkre_zs_eq Z t fp hm hP hQ hQr, sr2lnkrtEdX_ky_eq]
  unfold sr2lnkrtEdRv2KyV sr2lnktTupOf
  rw [sr2lvg_pack_ext hf]
  simp only
  rw [← sr2lnkrtEdX_ks_eq Z t fp, ← sr2lnkrtEdX_bb_eq Z t fp l l']

/-- **The sig counts.** -/
theorem sr2lnkre_sig_eq {l l' : ℕ} {Pm Qm : ℕ → Bool} {m : ℕ} (hm : m = Γ.nktNPos t)
    (hP : ∀ p < m, Pm p = true ↔ p ∈ Γ.nktTgt fp t l)
    (hQ : ∀ p < m, Qm p = true ↔ p ∈ sr2lnktQ Γ t fp (sr2lnktYOf Z t fp)
      (sr2lnktB Γ (sr2lnktYOf Z t fp) l l') (sr2lnktK Γ (sr2lnktYOf Z t fp) l l')) (g : ℕ) :
    ((range m).filter fun p => (Pm p && !Qm p && decide (Γ.nktG p = g))).card =
      (sr2lnktSig Γ t fp (sr2lnktYOf Z t fp) (sr2lnktB Γ (sr2lnktYOf Z t fp) l l') l
        (sr2lnktK Γ (sr2lnktYOf Z t fp) l l')).getD g 0 ∨ sr2lnklG ent ≤ g := by
  by_cases hg : g < sr2lnklG ent
  · left
    unfold sr2lnktSig
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hg]
    simp only [Option.map_some, Option.getD_some]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq]
    constructor
    · rintro ⟨hpm, ⟨hp1, hq⟩, hpg⟩
      refine ⟨⟨(hP p hpm).1 hp1, fun h => ?_⟩, hpg⟩
      have := (hQ p hpm).2 h; rw [hq] at this; exact absurd this (by simp)
    · rintro ⟨⟨hp1, hq⟩, hpg⟩
      have hpm : p < m := by
        have := hp1; unfold Sr2lnklGeo.nktTgt at this
        rw [hm]; exact Finset.mem_range.1 (Finset.mem_filter.1 this).1
      refine ⟨hpm, ⟨(hP p hpm).2 hp1, ?_⟩, hpg⟩
      cases h : Qm p
      · rfl
      · exact absurd ((hQ p hpm).1 h) hq
  · right; omega

end KeyBr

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
# Nested kind RAM, wEdges package: the record word bridge (`ModSr2LayNestedKindRamEdDn5g`)

Prefix `sr2lnkre`. **`sr2lnkre_V_bridge`**: the receiver word value `sr2lnkrtEdRv2V` (Dn3b) at the
facts of an edge `y` (donor row `v`, name `j`, row `R`, pool `A`, key, pop, sig) is the record word
`sr2lnkrtEdRvV` of the phase A record (`sr2lnkrtEdSrRow` with `lw = kw = 0`, `sr2lnkrtEdRtSide`,
`rowX = []`).
-/

namespace APSPResearch.Modular.SharedRows

section VBr

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
  {numR numJ nPv : ℕ} (π : Fin numJ → Fin nPv)

/-- **The record word bridge.** -/
theorem sr2lnkre_V_bridge (B : ℕ) (popF : Bool × ℕ × ℕ × ℕ → ℕ)
    (sigF : Bool × ℕ × ℕ × ℕ → List ℕ) (y : Sr2lcEdge numR numJ nPv) {c vv j R A key pop : ℕ}
    {sig : ℕ → ℕ} (hv : y.1.val = vv) (hj : y.2.1.val = j) (hR : y.2.2.1.val = R)
    (hA : y.2.2.2.val = A)
    (hkey : key = sr2lnkrtEdKey B (sr2lnktEdgeT Γ t fp Y π y))
    (hpop : pop = popF (sr2lnktEdgeT Γ t fp Y π y))
    (hsig : ∀ g < sr2lnklG ent, sig g = (sigF (sr2lnktEdgeT Γ t fp Y π y)).getD g 0)
    (hlen : (sigF (sr2lnktEdgeT Γ t fp Y π y)).length = sr2lnklG ent) :
    ∀ r < 12 + (1 + sr2lnklG ent),
      ((sr2lnkrtEdRv2V (sr2lnklG ent) r c vv j key R A pop sig (fun _ => 0) : ℕ) : ℤ) =
        sr2lnkrtEdRvV (sr2lnkrtEdSrRow (fun x => sr2lnkrtEdKey B (sr2lnktEdgeT Γ t fp Y π x))
            (fun _ => 0) (fun _ => 0))
          (sr2lnkrtEdRtSide Γ t fp Y π popF sigF) (fun _ => []) (1 + sr2lnklG ent) c y r := by
  intro r hr
  unfold sr2lnkrtEdRv2V sr2lnkrtEdRvV sr2lnkrtEdSrRow sr2lnkrtEdRtSide
  by_cases h8 : r < 8
  · rw [if_pos h8, if_pos h8]
    interval_cases r <;> simp [hkey, hv, hj, hR, hA]
  · rw [if_neg h8, if_neg h8]
    by_cases hr8 : r = 8
    · subst hr8
      simp [hpop]
    · rw [if_neg hr8]
      by_cases hg : r < 9 + sr2lnklG ent
      · rw [if_pos hg, if_pos (by omega)]
        have : r - 8 = (r - 9) + 1 := by omega
        rw [this, List.getD_cons_succ, hsig _ (by omega)]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (sigF (sr2lnktEdgeT Γ t fp Y π y))[r - 9]? <;> simp
      · rw [if_neg hg, if_neg (by omega)]
        simp

end VBr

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
# Nested kind RAM, wEdges package: the word bound of the sort rows (`ModSr2LayNestedKindRamEdDn5c`)

Prefix `sr2lnkre`. Part Dn5 (`hwd` of `sr2lnkrtEdTopP_meets`): every word of every sort row is at
most `lim.word` as soon as the key (`< 2 B^3`), the tag words (`< B`), the slot and the edge
coordinates are.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkre_row_bd {numR numJ nP : ℕ} (kf : Sr2lcEdge numR numJ nP → ℕ)
    (lw kw : Sr2lcEdge numR numJ nP → ℤ) {W : ℤ} {cap : ℕ}
    (hk : ∀ x, (kf x : ℤ) ≤ W) (hl : ∀ x, |lw x| ≤ W) (hkw : ∀ x, |kw x| ≤ W)
    (hcap : (cap : ℤ) ≤ W) (hR : (numR : ℤ) ≤ W) (hJ : (numJ : ℤ) ≤ W) (hP : (nP : ℤ) ≤ W)
    (x : Sr2lcEdge numR numJ nP) (i : ℕ) (hi : i < cap) (f : ℕ) (hf : f < 8) :
    |(sr2lnkrtEdSrRow kf lw kw (x, i)).getD f 0| ≤ W := by
  have hW0 : (0 : ℤ) ≤ W := le_trans (Int.natCast_nonneg _) hR
  have a1 := x.1.isLt
  have a2 := x.2.1.isLt
  have a3 := x.2.2.1.isLt
  have a4 := x.2.2.2.isLt
  have hi' : (i : ℤ) ≤ W := le_trans (by exact_mod_cast hi.le) hcap
  have b1 : ((x.1.val : ℕ) : ℤ) ≤ W := le_trans (by exact_mod_cast a1.le) hR
  have b2 : ((x.2.1.val : ℕ) : ℤ) ≤ W := le_trans (by exact_mod_cast a2.le) hJ
  have b3 : ((x.2.2.1.val : ℕ) : ℤ) ≤ W := le_trans (by exact_mod_cast a3.le) hR
  have b4 : ((x.2.2.2.val : ℕ) : ℤ) ≤ W := le_trans (by exact_mod_cast a4.le) hP
  interval_cases f <;> simp [sr2lnkrtEdSrRow] <;> first
    | exact hk x | exact hi' | exact hl x | exact hkw x | exact b1 | exact b2 | exact b3 | exact b4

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
# Nested kind RAM, wEdges package: congruence of the receiver facts (`ModSr2LayNestedKindRamEdDn4a`)

Prefix `sr2lnkre`. Part Dn4. The receiver facts survive the passage from the memory `μ` to the
expression memory `sr2lnkrtEdIn PB args μ` (they only read cells outside the block `[PB, PB + D)`).
-/

namespace APSPResearch.Modular.SharedRows

theorem Sr2lnkrtEdXBk.congr {S PB D : ℕ} {ν ν' : ℕ → ℤ} {FR DW nT nF nB : ℕ} {wd : ℕ → ℕ → ℕ}
    {dg : ℕ → ℕ} {Wm Dm : ℕ} (B : Sr2lnkrtEdXBk S PB D ν FR DW nT nF nB wd dg Wm Dm)
    (hν : ∀ a, (a < PB ∨ PB + D ≤ a) → ν' a = ν a) :
    Sr2lnkrtEdXBk S PB D ν' FR DW nT nF nB wd dg Wm Dm where
  hFR := B.hFR
  hDW := B.hDW
  FRS := B.FRS
  DWS := B.DWS
  hwd := fun β hβ k hk => by
    rw [hν _ (by have := B.hDW; omega), B.hwd β hβ k hk]
  hdg := fun i hi => by
    rw [hν _ (by have := B.hFR; omega), B.hdg i hi]
  wdW := B.wdW
  dgD := B.dgD

theorem Sr2lnkrtEdRdH.congr {W : ℤ} {S PB D : ℕ} {ν ν' : ℕ → ℤ} {Tab Meta : List ℕ}
    {FV FA FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {FTl OTl : List ℕ} {t Kc : ℕ} {ks : ℕ → ℕ}
    {FR DW nT nF nB : ℕ} {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ}
    {J Dm Wm Rm M X wm wmV wf x κ PV vo PA ao : ℕ}
    (Hr : Sr2lnkrtEdRdH W S PB D ν Tab Meta FV FA FT Λ FTl OTl t Kc ks FR DW nT nF nB wd dg J Dm
      Wm Rm M X wm wmV wf x κ PV vo PA ao)
    (hν : ∀ a, (a < PB ∨ PB + D ≤ a) → ν' a = ν a) :
    Sr2lnkrtEdRdH W S PB D ν' Tab Meta FV FA FT Λ FTl OTl t Kc ks FR DW nT nF nB wd dg J Dm
      Wm Rm M X wm wmV wf x κ PV vo PA ao :=
  { Hr with B := Hr.B.congr hν }

theorem Sr2lnkrtEdRv2PH.congr {W : ℤ} {S PB D : ℕ} {ν ν' : ℕ → ℤ} {C x DW DL TT l' k' : ℕ}
    {dl : ℕ → ℕ} {M : ℕ} (H : Sr2lnkrtEdRv2PH W S PB D ν C x DW DL TT l' k' dl M)
    (hν : ∀ a, (a < PB ∨ PB + D ≤ a) → ν' a = ν a) :
    Sr2lnkrtEdRv2PH W S PB D ν' C x DW DL TT l' k' dl M where
  SW := H.SW
  MW := H.MW
  SM := H.SM
  C14 := by rw [hν _ (H.Cout 14 (by omega)), H.C14]
  C15 := by rw [hν _ (H.Cout 15 (by omega)), H.C15]
  C16 := by rw [hν _ (H.Cout 16 (by omega)), H.C16]
  CS := H.CS
  Cout := H.Cout
  T0 := by rw [hν _ (by simpa using H.Tout 0 (by omega)), H.T0]
  T1 := by rw [hν _ (by simpa using H.Tout 1 (by omega)), H.T1]
  TS := H.TS
  Tout := H.Tout
  hdl := fun i hi => by rw [hν _ (H.DLout i hi), H.hdl i hi]
  DLS := H.DLS
  DLout := H.DLout
  lM := H.lM
  kM := H.kM
  dlM := H.dlM
  DWM := H.DWM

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
# Nested kind RAM, wEdges package: the receiver flag procedure (`ModSr2LayNestedKindRamEdDn4b`)

Prefix `sr2lnkre`. Part Dn4. `sr2lnkreFl_meets`: the expression procedure of `sr2lnkrtEdFlE`
(args `[0, x, cnt, v, j, C, PB]`) returns the flag value and keeps every cell outside the block.
Generic: facts at the call memory `μ`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem Sr2lnkrtEdSgPH.congr {W : ℤ} {S PB D : ℕ} {ν ν' : ℕ → ℤ} {mo C P t Kc FR nT nF nB M : ℕ}
    (H : Sr2lnkrtEdSgPH W S PB D ν mo C P t Kc FR nT nF nB M)
    (hν : ∀ a, (a < PB ∨ PB + D ≤ a) → ν' a = ν a) :
    Sr2lnkrtEdSgPH W S PB D ν' mo C P t Kc FR nT nF nB M :=
  H.congrZ (fun _ => False) (fun a ha _ => hν a ha) (fun _ _ h => h) (fun _ _ h => h)

set_option maxHeartbeats 8000000 in
/-- **The flag procedure.** -/
theorem sr2lnkreFl_meets {lim : Limits} {Pg : Program} {dp p iDiv iPow iLog PB D : ℕ}
    {Tab Meta : List ℕ} {FV FA FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {FTl OTl : List ℕ}
    {ks : ℕ → ℕ} {mo C P t Kc FR nT nF nB M x cnt vv j DW DL TT l' k' numR nPv : ℕ}
    {dl : ℕ → ℕ} {J Dm Wm Rm X wm wmV wf : ℕ} {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ} {μ : ℕ → ℤ}
    (hp : Pg[p]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog (sr2lnkrtEdFlE mo Tab Meta FV FA FT Λ FTl OTl)))
    (hdiv : Pg[iDiv]? = some srDivNatBody) (hpow : Pg[iPow]? = some paPow2Body)
    (hlog : Pg[iLog]? = some srLog2Body)
    (H0 : Sr2lnkrtEdSgPH lim.word lim.space PB D μ mo C P t Kc FR nT nF nB M)
    (H : Sr2lnkrtEdRv2PH lim.word lim.space PB D μ C x DW DL TT l' k' dl M)
    (Hr : Sr2lnkrtEdRdH lim.word lim.space PB D μ Tab Meta FV FA FT Λ FTl OTl t Kc ks FR DW nT nF nB
      wd dg J Dm Wm Rm M X wm wmV wf x k' (dl 6) (dl 4) (dl 7) (dl 5))
    (hlP : Λ.lP = 7) (hlt : Λ.lt = 8) (hlK : Λ.lK = 9)
    (hks : ∀ g < Λ.G, μ (P + (Λ.kOff + g)) = ks g) (kS : P + Λ.kOff + Λ.G ≤ lim.space)
    (Kc0 : 0 < Kc) (ksle : ∀ g < Λ.G, ks g ≤ Kc)
    (hnR : μ (C + 11) = numR) (hnP : μ (C + 12) = nPv) (hnRM : numR ≤ M) (hnPM : nPv ≤ M)
    (hM : l' + dl 1 + sr2lnkrtEdFlR Tab Meta FV FT Λ t Kc ks nT nF nB x k' wd dg (dl 6) (dl 4) + numR +
      sr2lnkrtEdFlA Tab Meta FA FT Λ FTl OTl t Kc ks nT nF nB x k' wd dg (dl 7) (dl 5) + nPv + 1 ≤ M)
    (hD : 7 + sr2lnkrexDep (sr2lnkrtEdFlE mo Tab Meta FV FA FT Λ FTl OTl) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : dp < lim.depth) :
    Meets lim Pg p dp [((0 : ℕ) : ℤ), (x : ℤ), (cnt : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ), (PB : ℤ)] μ
      (10 * 7 + sr2lnkrtEdFlT (sr2lnkrtEdFlTR Tab Meta FV FT Λ t Kc ks nB X wm wmV Wm Dm Rm)
        (sr2lnkrtEdFlTA Tab Meta FA FT Λ FTl OTl t Kc ks nB X wm wmV wf Wm Dm Rm) + 10)
      fun res μ' => res = (sr2lnkrtEdXFlv l' (dl 1)
          (sr2lnkrtEdFlR Tab Meta FV FT Λ t Kc ks nT nF nB x k' wd dg (dl 6) (dl 4)) numR
          (sr2lnkrtEdFlA Tab Meta FA FT Λ FTl OTl t Kc ks nT nF nB x k' wd dg (dl 7) (dl 5)) nPv : ℤ) ∧
        ∀ a, ¬ (PB ≤ a ∧ a < PB + D) → μ' a = μ a := by
  have hi := sr2lnkrtEdSw_in (PB := PB) (D := D) (args := [0, x, cnt, vv, j, C, PB]) (μ := μ)
    (by have := sr2lnkrex_dep_pos (sr2lnkrtEdFlE mo Tab Meta FV FA FT Λ FTl OTl); simp; omega)
  have hPo : ∀ k, P + k < PB ∨ PB + D ≤ P + k := fun k => Or.inr (by have := H0.Pout; omega)
  have hG := Sr2lnkrexG.sr2lnkrtEdFl_ok (W := lim.word) (S := lim.space) (PB := PB) (D := D)
    (ν := sr2lnkrtEdIn PB ([0, x, cnt, vv, j, C, PB].map fun a : ℕ => (a : ℤ)) μ)
    (H0.congr hi) (H.congr hi) (Hr.congr hi) hlP hlt hlK
    (fun g hg => by rw [hi _ (hPo _), hks g hg]) kS Kc0 ksle
    (by rw [hi _ (H.Cout 11 (by omega)), hnR]) (by rw [hi _ (H.Cout 12 (by omega)), hnP]) hnRM hnPM
    (env := [0, x, cnt, vv, j, C, PB]) rfl rfl rfl hM
  have hm := sr2lnkrtEdRx_meets hp hdiv hpow hlog (args := [0, x, cnt, vv, j, C, PB]) (μ := μ) rfl
    (by norm_num) rfl hD hsp hsw hd hG
  simp only [List.map_cons, List.map_nil] at hm
  exact hm.mono (by omega) fun res μ' ⟨h1, h2⟩ =>
    ⟨h1, fun a ha => h2 a (by show a < PB ∨ PB + D ≤ a; omega)⟩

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
# Nested kind RAM, wEdges package: the receiver word procedure (`ModSr2LayNestedKindRamEdDn4c`)

Prefix `sr2lnkre`. Part Dn4. `sr2lnkreV_meets`: the expression procedure of `sr2lnkrtEdVE`
(args `[r, x, cnt, v, j, C, PB]`) returns the record word and keeps every cell outside the block.
The position builders are hypotheses, robust under changes of the block.
-/

namespace APSPResearch.Modular.SharedRows

open Light

open Finset

set_option maxHeartbeats 16000000 in
/-- **The record word procedure.** -/
theorem sr2lnkreV_meets {lim : Limits} {Pg : Program} {dp p iDiv iPow iLog PB D : ℕ}
    {Tab Meta : List ℕ} {FV FA FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {FTl OTl : List ℕ}
    {ks : ℕ → ℕ} {mo C P t Kc FR nT nF nB M x cnt vv j r DW DL TT l' k' pO B Wn : ℕ}
    {dl : ℕ → ℕ} {J Dm Wm Rm X wm wmV wf : ℕ} {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ} {μ : ℕ → ℤ}
    {eZ eF eP eQ : ℕ → ℕ → Sr2lnkrexE} {Zs f Pm Qm : ℕ → Bool} {tZ tF tP tQ : ℕ}
    (hp : Pg[p]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog
      (sr2lnkrtEdVE mo Wn Λ.G Tab Meta FV FA FT Λ FTl OTl eZ eF eP eQ)))
    (hdiv : Pg[iDiv]? = some srDivNatBody) (hpow : Pg[iPow]? = some paPow2Body)
    (hlog : Pg[iLog]? = some srLog2Body)
    (H0 : Sr2lnkrtEdSgPH lim.word lim.space PB D μ mo C P t Kc FR nT nF nB M)
    (H : Sr2lnkrtEdRv2PH lim.word lim.space PB D μ C x DW DL TT l' k' dl M)
    (Hr : Sr2lnkrtEdRdH lim.word lim.space PB D μ Tab Meta FV FA FT Λ FTl OTl t Kc ks FR DW nT nF nB
      wd dg J Dm Wm Rm M X wm wmV wf x k' (dl 6) (dl 4) (dl 7) (dl 5))
    (hlP : Λ.lP = 7) (hlt : Λ.lt = 8) (hlK : Λ.lK = 9)
    (hks : ∀ g < Λ.G, μ (P + (Λ.kOff + g)) = ks g) (kS : P + Λ.kOff + Λ.G ≤ lim.space)
    (Kc0 : 0 < Kc) (ksle : ∀ g < Λ.G, ks g ≤ Kc)
    (hBv : μ (C + 13) = B) (hpO : μ (C + 18) = pO)
    (hZ : ∀ ν : ℕ → ℤ, (∀ a, (a < PB ∨ PB + D ≤ a) → ν a = μ a) →
      Sr2lnkrtTuNxB lim.word lim.space PB D ν eZ ([r, x, cnt, vv, j, C, PB] ++ ([P, t, Kc, FR, nT, nF, nB] ++
        sr2lnkrtEdRv2PL DW DL l' k' dl)) (3 * nB * Wn) (fun p => if Zs p then 1 else 0) tZ)
    (hF : ∀ ν : ℕ → ℤ, (∀ a, (a < PB ∨ PB + D ≤ a) → ν a = μ a) →
      Sr2lnkrtTuNxB lim.word lim.space PB D ν eF ([r, x, cnt, vv, j, C, PB] ++ ([P, t, Kc, FR, nT, nF, nB] ++
        sr2lnkrtEdRv2PL DW DL l' k' dl)) (3 * nB * Wn) (fun p => if f p then 1 else 0) tF)
    (hP : ∀ ν : ℕ → ℤ, (∀ a, (a < PB ∨ PB + D ≤ a) → ν a = μ a) →
      Sr2lnkrtTuNxB lim.word lim.space PB D ν eP ([r, x, cnt, vv, j, C, PB] ++ ([P, t, Kc, FR, nT, nF, nB] ++
        sr2lnkrtEdRv2PL DW DL l' k' dl)) (3 * nB * Wn) (fun p => if Pm p then 1 else 0) tP)
    (hQ : ∀ ν : ℕ → ℤ, (∀ a, (a < PB ∨ PB + D ≤ a) → ν a = μ a) →
      Sr2lnkrtTuNxB lim.word lim.space PB D ν eQ ([r, x, cnt, vv, j, C, PB] ++ ([P, t, Kc, FR, nT, nF, nB] ++
        sr2lnkrtEdRv2PL DW DL l' k' dl)) (3 * nB * Wn) (fun p => if Qm p then 1 else 0) tQ)
    (hB1 : 1 ≤ B) (hWn : 1 ≤ Wn) (hG : 1 ≤ Λ.G) (hW1 : (1 : ℤ) ≤ lim.word) (hpOM : pO + 1 ≤ M)
    (hMk : sr2lnkrtEdRv2KyV (if k' = dl 3 then 0 else 1) B (dl 1) l' k' (dl 3)
        (sr2lvgPack ((range (3 * nB * Wn)).filter fun p => Zs p) f) + B + l' + k' + dl 3 +
      3 * nB + Wn + 3 * nB * Wn +
      2 * sr2lvgPack ((range (3 * nB * Wn)).filter fun p => Zs p) f + 4 ≤ M)
    (hMs : r + 3 * nB + Wn + 3 * nB * Wn + Kc + Λ.G + 12 ≤ M)
    (hMd : r + cnt + vv + j + Λ.G + 10 ≤ M) (hMc : 3 + 3 * nB + Wn + 3 * nB * Wn ≤ M)
    (hD : 7 + sr2lnkrexDep (sr2lnkrtEdVE mo Wn Λ.G Tab Meta FV FA FT Λ FTl OTl eZ eF eP eQ) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : dp < lim.depth) :
    Meets lim Pg p dp [(r : ℤ), (x : ℤ), (cnt : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ), (PB : ℤ)] μ
      (10 * 7 + sr2lnkrtEdVT (sr2lnkrtEdFlTR Tab Meta FV FT Λ t Kc ks nB X wm wmV Wm Dm Rm)
        (sr2lnkrtEdFlTA Tab Meta FA FT Λ FTl OTl t Kc ks nB X wm wmV wf Wm Dm Rm)
        (sr2lnkrtEdRv2KyT (3 * nB * Wn) tZ tF) (sr2lnkrtEdRv2SgT (3 * nB * Wn) tP tQ) + 10)
      fun res μ' => res = (sr2lnkrtEdRv2V Λ.G r cnt vv j
        (sr2lnkrtEdRv2KyV (if k' = dl 3 then 0 else 1) B (dl 1) l' k' (dl 3)
          (sr2lvgPack ((range (3 * nB * Wn)).filter fun p => Zs p) f))
        (sr2lnkrtEdFlR Tab Meta FV FT Λ t Kc ks nT nF nB x k' wd dg (dl 6) (dl 4))
        (sr2lnkrtEdFlA Tab Meta FA FT Λ FTl OTl t Kc ks nT nF nB x k' wd dg (dl 7) (dl 5))
        (if (if k' = dl 3 then 0 else 1) = 0 then 0 else pO)
        (fun g => ((range (3 * nB * Wn)).filter fun p =>
          (Pm p && !Qm p && decide (p / Wn / 3 / Kc % Λ.G = g))).card) (fun _ => 0) : ℕ) ∧
        ∀ a, ¬ (PB ≤ a ∧ a < PB + D) → μ' a = μ a := by
  have hi := sr2lnkrtEdSw_in (PB := PB) (D := D) (args := [r, x, cnt, vv, j, C, PB]) (μ := μ)
    (by have := sr2lnkrex_dep_pos (sr2lnkrtEdVE mo Wn Λ.G Tab Meta FV FA FT Λ FTl OTl eZ eF eP eQ);
        simp; omega)
  have hPo : ∀ k, P + k < PB ∨ PB + D ≤ P + k := fun k => Or.inr (by have := H0.Pout; omega)
  have hG := Sr2lnkrexG.sr2lnkrtEdV_ok (W := lim.word) (S := lim.space) (PB := PB) (D := D)
    (ν := sr2lnkrtEdIn PB ([r, x, cnt, vv, j, C, PB].map fun a : ℕ => (a : ℤ)) μ)
    (H0.congr hi) (H.congr hi) (Hr.congr hi) hlP hlt hlK
    (fun g hg => by rw [hi _ (hPo _), hks g hg]) kS Kc0 ksle
    (env := [r, x, cnt, vv, j, C, PB]) rfl rfl rfl rfl rfl rfl rfl
    (by rw [hi _ (H.Cout 13 (by omega)), hBv]) (by have := H.CS; omega) (H.Cout 13 (by omega))
    (by rw [hi _ (H.Cout 18 (by omega)), hpO])
    (hZ _ hi) (hF _ hi) (hP _ hi) (hQ _ hi) hB1 hWn hG hW1 hpOM hMk hMs hMd hMc
  have hm := sr2lnkrtEdRx_meets hp hdiv hpow hlog (args := [r, x, cnt, vv, j, C, PB]) (μ := μ) rfl
    (by norm_num) rfl hD hsp hsw hd hG
  simp only [List.map_cons, List.map_nil] at hm
  exact hm.mono (by omega) fun res μ' ⟨h1, h2⟩ =>
    ⟨h1, fun a ha => h2 a (by show a < PB ∨ PB + D ≤ a; omega)⟩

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
# Nested kind RAM, wEdges package: the receiver (`ModSr2LayNestedKindRamEdDn4d`)

Prefix `sr2lnkre`. Part Dn4d (generic part). `sr2lnkreRx_meets`: the `recv` field of `Sr2lnkrtEdPlH`
for ONE receiver call, generic in the read invariant `RdD`, from
* `Sr2lnkreRxMem`: the memory facts at every memory satisfying `RdD` (bundle of the prelude, row, pool,
  builder and context facts), and
* the value equalities (flag, record words).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- **The memory facts of one receiver call**, at a memory `ν`. -/
structure Sr2lnkreRxMem (lim : Limits) (PB D : ℕ) (ν : ℕ → ℤ) (Tab Meta : List ℕ)
    (FV FA FT : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (FTl OTl : List ℕ) (ks : ℕ → ℕ)
    (mo C P t Kc FR nT nF nB M x DW DL TT l' k' pO B : ℕ) (dl : ℕ → ℕ)
    (J Dm Wm Rm X wm wmV wf numR nPv REC SIDE EX w : ℕ) (wd : ℕ → ℕ → ℕ) (dg : ℕ → ℕ) : Prop where
  H0 : Sr2lnkrtEdSgPH lim.word lim.space PB D ν mo C P t Kc FR nT nF nB M
  H : Sr2lnkrtEdRv2PH lim.word lim.space PB D ν C x DW DL TT l' k' dl M
  Hr : Sr2lnkrtEdRdH lim.word lim.space PB D ν Tab Meta FV FA FT Λ FTl OTl t Kc ks FR DW nT nF nB
    wd dg J Dm Wm Rm M X wm wmV wf x k' (dl 6) (dl 4) (dl 7) (dl 5)
  hks : ∀ g < Λ.G, ν (P + (Λ.kOff + g)) = ks g
  hnR : ν (C + 11) = numR
  hnP : ν (C + 12) = nPv
  hBv : ν (C + 13) = B
  hpO : ν (C + 18) = pO
  c0 : ν C = PB
  c1 : ν (C + 1) = ((12 + w : ℕ) : ℤ)
  c2 : ν (C + 2) = REC
  c3 : ν (C + 3) = SIDE
  c4 : ν (C + 4) = EX
  c5 : ν (C + 5) = w

/-- The facts survive writes outside the block. -/
theorem Sr2lnkreRxMem.congr {lim : Limits} {PB D : ℕ} {ν ν' : ℕ → ℤ} {Tab Meta : List ℕ}
    {FV FA FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {FTl OTl : List ℕ} {ks : ℕ → ℕ}
    {mo C P t Kc FR nT nF nB M x DW DL TT l' k' pO B : ℕ} {dl : ℕ → ℕ}
    {J Dm Wm Rm X wm wmV wf numR nPv REC SIDE EX w : ℕ} {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ}
    (h : Sr2lnkreRxMem lim PB D ν Tab Meta FV FA FT Λ FTl OTl ks mo C P t Kc FR nT nF nB M x DW DL TT
      l' k' pO B dl J Dm Wm Rm X wm wmV wf numR nPv REC SIDE EX w wd dg)
    (hν : ∀ a, (a < PB ∨ PB + D ≤ a) → ν' a = ν a) :
    Sr2lnkreRxMem lim PB D ν' Tab Meta FV FA FT Λ FTl OTl ks mo C P t Kc FR nT nF nB M x DW DL TT
      l' k' pO B dl J Dm Wm Rm X wm wmV wf numR nPv REC SIDE EX w wd dg where
  H0 := h.H0.congrZ (fun _ => False) (fun a ha _ => hν a ha) (fun _ _ h => h) (fun _ _ h => h)
  H := h.H.congr hν
  Hr := h.Hr.congr hν
  hks := fun g hg => by rw [hν _ (Or.inr (by have := h.H0.Pout; omega)), h.hks g hg]
  hnR := by rw [hν _ (h.H.Cout 11 (by omega)), h.hnR]
  hnP := by rw [hν _ (h.H.Cout 12 (by omega)), h.hnP]
  hBv := by rw [hν _ (h.H.Cout 13 (by omega)), h.hBv]
  hpO := by rw [hν _ (h.H.Cout 18 (by omega)), h.hpO]
  c0 := by rw [hν C (by simpa using h.H.Cout 0 (by omega)), h.c0]
  c1 := by rw [hν _ (h.H.Cout 1 (by omega)), h.c1]
  c2 := by rw [hν _ (h.H.Cout 2 (by omega)), h.c2]
  c3 := by rw [hν _ (h.H.Cout 3 (by omega)), h.c3]
  c4 := by rw [hν _ (h.H.Cout 4 (by omega)), h.c4]
  c5 := by rw [hν _ (h.H.Cout 5 (by omega)), h.c5]


/-- The donor target mask (`P = Tgt λ`). -/
def sr2lnkreBPm (Tab Meta WM0 WM1 : List ℕ) (FT : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (t Kc : ℕ)
    (ks : ℕ → ℕ) (Wn nT nF nB tx fx : ℕ) (dg : ℕ → ℕ) : ℕ → Bool :=
  fun p => decide (sr2lnkrtEdBdTV Tab Meta WM0 WM1 FT Λ t Kc ks Wn nT nF nB tx fx dg p = 1)

/-- The envelope mask. -/
def sr2lnkreBEm (Tab Meta WE0 WE1 HY : List ℕ) (FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (t Kc : ℕ)
    (ks : ℕ → ℕ) (Wn nT nF nB k' : ℕ) (dg : ℕ → ℕ) : ℕ → Bool :=
  fun p => decide (sr2lnkrtEdBdEV Tab Meta WE0 WE1 HY FF Λ t Kc ks Wn nT nF nB k' dg p = 1)

/-- The `Q` mask. -/
def sr2lnkreBQm (k' fx : ℕ) (Em Tm : ℕ → Bool) : ℕ → Bool :=
  fun p => if decide (k' ≠ fx) then Em p else Tm p

/-- The donor bit mask. -/
def sr2lnkreBFm (Wn : ℕ) (wd : ℕ → ℕ → ℕ) : ℕ → Bool :=
  fun p => decide (sr2lnkrtEdBdDV Wn wd p = 1)


/-- The time of the flag procedure. -/
def sr2lnkreRxTF (Tab Meta : List ℕ) (FV FA FT : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (FTl OTl : List ℕ)
    (t Kc : ℕ) (ks : ℕ → ℕ) (nB X wm wmV wf Wm Dm Rm : ℕ) : ℕ :=
  10 * 7 + sr2lnkrtEdFlT (sr2lnkrtEdFlTR Tab Meta FV FT Λ t Kc ks nB X wm wmV Wm Dm Rm)
    (sr2lnkrtEdFlTA Tab Meta FA FT Λ FTl OTl t Kc ks nB X wm wmV wf Wm Dm Rm) + 10

/-- The time of the record word procedure. -/
def sr2lnkreRxTV (Tab Meta WM0 WM1 WE0 WE1 HY : List ℕ) (FV FA FT FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (FTl OTl : List ℕ) (t Kc : ℕ) (ks : ℕ → ℕ) (nB X wm wmV wf wm0 wm1 we0 we1 wy Wm Dm Rm Wn : ℕ) : ℕ :=
  10 * 7 + sr2lnkrtEdVT (sr2lnkrtEdFlTR Tab Meta FV FT Λ t Kc ks nB X wm wmV Wm Dm Rm)
    (sr2lnkrtEdFlTA Tab Meta FA FT Λ FTl OTl t Kc ks nB X wm wmV wf Wm Dm Rm)
    (sr2lnkrtEdRv2KyT (3 * nB * Wn)
      ((40 + sr2lnkrtEdBdTT Tab Meta WM0 WM1 FT Λ t Kc ks Wn (3 * nB * Wn) X wm wm0 Dm Rm Wm wm1 +
        sr2lnkrtEdBdET Tab Meta WE0 WE1 HY FF Λ t Kc ks Wn (3 * nB * Wn) X wm we0 Dm Rm Wm we1 wy) +
        sr2lnkrtEdBdTT Tab Meta WM0 WM1 FT Λ t Kc ks Wn (3 * nB * Wn) X wm wm0 Dm Rm Wm wm1 + 60)
      (sr2lnkrtTuNxDbT Wn (3 * nB * Wn) Wm))
    (sr2lnkrtEdRv2SgT (3 * nB * Wn)
      (sr2lnkrtEdBdTT Tab Meta WM0 WM1 FT Λ t Kc ks Wn (3 * nB * Wn) X wm wm0 Dm Rm Wm wm1)
      (40 + sr2lnkrtEdBdTT Tab Meta WM0 WM1 FT Λ t Kc ks Wn (3 * nB * Wn) X wm wm0 Dm Rm Wm wm1 +
        sr2lnkrtEdBdET Tab Meta WE0 WE1 HY FF Λ t Kc ks Wn (3 * nB * Wn) X wm we0 Dm Rm Wm we1 wy))
    + 10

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
# Nested kind RAM, wEdges package: the receiver call (`ModSr2LayNestedKindRamEdDn4dR`)

Prefix `sr2lnkre`. **`sr2lnkreRx_meets`**: the `recv` field of `Sr2lnkrtEdPlH` for one call
`(x, c, v, j, C)`, generic in the read invariant `RdD` (hypothesis `hmem`: the memory facts at every
memory satisfying `RdD`) and in the value equalities `hflag`, `hword`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- **The call-specific hypotheses of one receiver call** (numerics, layout, value equalities). -/
structure Sr2lnkreRxN {E : Type} (lim : Limits) (Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl : List ℕ)
    (FV FA FT FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ)
    (mo C P t Kc FR nT nF nB M x DW DL TT l' k' pO B Wn vv j c : ℕ) (dl : ℕ → ℕ)
    (J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR nPv REC SIDE EX w cap PB D : ℕ)
    (wd : ℕ → ℕ → ℕ) (dg : ℕ → ℕ) (rowR : E × ℕ → List ℤ) (rowS rowX : E → List ℤ)
    (o : Option E) (TF TA TV : ℕ) : Prop where
  Bd : Sr2lnkrtEdBdH lim.word Tab Meta WM0 WM1 WE0 WE1 HY FT FF Λ t Kc ks FR nT nF nB DW Dm Wm J M X wm
        wm0 wm1 we0 we1 wy Wn x (dl 2) k' (dl 3) wd
  hlP : Λ.lP = 7
  hlt : Λ.lt = 8
  hlK : Λ.lK = 9
  kS : P + Λ.kOff + Λ.G ≤ lim.space
  Kc0 : 0 < Kc
  ksle : ∀ g < Λ.G, ks g ≤ Kc
  hnRM : numR ≤ M
  hnPM : nPv ≤ M
  hM : l' + dl 1 + sr2lnkrtEdFlR Tab Meta FV FT Λ t Kc ks nT nF nB x k' wd dg (dl 6) (dl 4) + numR +
        sr2lnkrtEdFlA Tab Meta FA FT Λ FTl OTl t Kc ks nT nF nB x k' wd dg (dl 7) (dl 5) + nPv + 1 ≤ M
  hDF : 7 + sr2lnkrexDep (sr2lnkrtEdFlE mo Tab Meta FV FA FT Λ FTl OTl) ≤ D
  hflag : (sr2lnkrtEdXFlv l' (dl 1)
        (sr2lnkrtEdFlR Tab Meta FV FT Λ t Kc ks nT nF nB x k' wd dg (dl 6) (dl 4)) numR
        (sr2lnkrtEdFlA Tab Meta FA FT Λ FTl OTl t Kc ks nT nF nB x k' wd dg (dl 7) (dl 5)) nPv : ℤ) =
        if o.isSome then 1 else 0
  hDA : 7 + sr2lnkrexDep sr2lnkrtEdRxAE ≤ D
  hRS : REC + 8 * (cap + 1) ≤ SIDE
  hSX : SIDE + (cap + 1) * w ≤ EX
  hXs : EX + 4 * (cap + 1) ≤ lim.space
  hB1 : 1 ≤ B
  hWn : 1 ≤ Wn
  hG : 1 ≤ Λ.G
  hW1 : (1 : ℤ) ≤ lim.word
  hpOM : pO + 1 ≤ M
  hMk : sr2lnkrtEdRv2KyV (if k' = dl 3 then 0 else 1) B (dl 1) l' k' (dl 3)
          (sr2lvgPack ((range (3 * nB * Wn)).filter fun p =>
            sr2lnkreBQm k' (dl 3) (sr2lnkreBEm Tab Meta WE0 WE1 HY FF Λ t Kc ks Wn nT nF nB k' dg)
              (sr2lnkreBPm Tab Meta WM0 WM1 FT Λ t Kc ks Wn nT nF nB x k' dg) p &&
            !sr2lnkreBPm Tab Meta WM0 WM1 FT Λ t Kc ks Wn nT nF nB (dl 2) (dl 3) dg p)
            (sr2lnkreBFm Wn wd)) + B + l' + k' + dl 3 + 3 * nB + Wn + 3 * nB * Wn +
        2 * sr2lvgPack ((range (3 * nB * Wn)).filter fun p =>
            sr2lnkreBQm k' (dl 3) (sr2lnkreBEm Tab Meta WE0 WE1 HY FF Λ t Kc ks Wn nT nF nB k' dg)
              (sr2lnkreBPm Tab Meta WM0 WM1 FT Λ t Kc ks Wn nT nF nB x k' dg) p &&
            !sr2lnkreBPm Tab Meta WM0 WM1 FT Λ t Kc ks Wn nT nF nB (dl 2) (dl 3) dg p)
            (sr2lnkreBFm Wn wd) + 4 ≤ M
  hMs : ∀ r < 12 + w, r + 3 * nB + Wn + 3 * nB * Wn + Kc + Λ.G + 12 ≤ M
  hMd : ∀ r < 12 + w, r + c + vv + j + Λ.G + 10 ≤ M
  hMc : 3 + 3 * nB + Wn + 3 * nB * Wn ≤ M
  hDV : 7 + sr2lnkrexDep (sr2lnkrtEdVE mo Wn Λ.G Tab Meta FV FA FT Λ FTl OTl
          (sr2lnkrtEdRv2Df (sr2lnkrtEdBdET' Tab Meta WM0 WM1 WE0 WE1 HY FT FF Λ Wn)
            (sr2lnkrtEdBdEP Tab Meta WM0 WM1 FT Λ Wn))
          (fun l lp => sr2lnkrtTuNxDbE 14 Wn l lp) (sr2lnkrtEdBdEP Tab Meta WM0 WM1 FT Λ Wn)
          (sr2lnkrtEdBdET' Tab Meta WM0 WM1 WE0 WE1 HY FT FF Λ Wn)) ≤ D
  hword : ∀ y, o = some y → ∀ r < 12 + w,
        ((sr2lnkrtEdRv2V Λ.G r c vv j
          (sr2lnkrtEdRv2KyV (if k' = dl 3 then 0 else 1) B (dl 1) l' k' (dl 3)
            (sr2lvgPack ((range (3 * nB * Wn)).filter fun p =>
              sr2lnkreBQm k' (dl 3) (sr2lnkreBEm Tab Meta WE0 WE1 HY FF Λ t Kc ks Wn nT nF nB k' dg)
                (sr2lnkreBPm Tab Meta WM0 WM1 FT Λ t Kc ks Wn nT nF nB x k' dg) p &&
              !sr2lnkreBPm Tab Meta WM0 WM1 FT Λ t Kc ks Wn nT nF nB (dl 2) (dl 3) dg p)
              (sr2lnkreBFm Wn wd)))
          (sr2lnkrtEdFlR Tab Meta FV FT Λ t Kc ks nT nF nB x k' wd dg (dl 6) (dl 4))
          (sr2lnkrtEdFlA Tab Meta FA FT Λ FTl OTl t Kc ks nT nF nB x k' wd dg (dl 7) (dl 5))
          (if (if k' = dl 3 then 0 else 1) = 0 then 0 else pO)
          (fun g => ((range (3 * nB * Wn)).filter fun p =>
            (sr2lnkreBPm Tab Meta WM0 WM1 FT Λ t Kc ks Wn nT nF nB (dl 2) (dl 3) dg p &&
              !sr2lnkreBQm k' (dl 3) (sr2lnkreBEm Tab Meta WE0 WE1 HY FF Λ t Kc ks Wn nT nF nB k' dg)
                (sr2lnkreBPm Tab Meta WM0 WM1 FT Λ t Kc ks Wn nT nF nB x k' dg) p &&
              decide (p / Wn / 3 / Kc % Λ.G = g))).card) (fun _ => 0) : ℕ) : ℤ) =
          sr2lnkrtEdRvV rowR rowS rowX w c y r
  hcap : c + o.toList.length ≤ cap
  hCo : ∀ k < 19, C + k < PB ∨ PB + D ≤ C + k
  hD7 : 7 ≤ D
  hsp : PB + D ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hcw : (cap : ℤ) ≤ lim.word
  hnw : ((12 + w : ℕ) : ℤ) ≤ lim.word
  hCR : C + 2 ≤ REC
  hCS : C + 6 ≤ lim.space
  hBZ : ∀ a, (PB ≤ a ∧ a < PB + D) → ¬ sr2lnkrtEdRwZ REC SIDE EX w cap c a
  hTF : sr2lnkreRxTF Tab Meta FV FA FT Λ FTl OTl t Kc ks nB X wm wmV wf Wm Dm Rm ≤ TF
  hTA : 10 * 7 + 1000 + 10 ≤ TA
  hTV : sr2lnkreRxTV Tab Meta WM0 WM1 WE0 WE1 HY FV FA FT FF Λ FTl OTl t Kc ks nB X wm wmV wf wm0 wm1 we0 we1 wy
        Wm Dm Rm Wn ≤ TV

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **One receiver call.** -/
theorem sr2lnkreRx_meets {E : Type} {lim : Limits} {Pg : Program}
    {p d iFlag iF iS iA iV iDiv iPow iLog : ℕ}
    (hp : Pg[p]? = some (sr2lnkrtEdRvBody iFlag iF)) (hf : Pg[iF]? = some (sr2lnkrtEdRvFBody iS))
    (hs : Pg[iS]? = some (sr2lnkrtEdRvSBody iA iV))
    {Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl : List ℕ} {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL}
    {ks : ℕ → ℕ} {mo C P t Kc FR nT nF nB M x DW DL TT l' k' pO B Wn vv j c : ℕ} {dl : ℕ → ℕ}
    {J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR nPv REC SIDE EX w cap PB D : ℕ}
    {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ} {μ : ℕ → ℤ} {RdD : (ℕ → ℤ) → Prop} {TF TA TV : ℕ}
    (hFlp : Pg[iFlag]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog
      (sr2lnkrtEdFlE mo Tab Meta FV FA FT Λ FTl OTl)))
    (hAp : Pg[iA]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog sr2lnkrtEdRxAE))
    (hVp : Pg[iV]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog
      (sr2lnkrtEdVE mo Wn Λ.G Tab Meta FV FA FT Λ FTl OTl
        (sr2lnkrtEdRv2Df (sr2lnkrtEdBdET' Tab Meta WM0 WM1 WE0 WE1 HY FT FF Λ Wn)
          (sr2lnkrtEdBdEP Tab Meta WM0 WM1 FT Λ Wn))
        (fun l lp => sr2lnkrtTuNxDbE 14 Wn l lp) (sr2lnkrtEdBdEP Tab Meta WM0 WM1 FT Λ Wn)
        (sr2lnkrtEdBdET' Tab Meta WM0 WM1 WE0 WE1 HY FT FF Λ Wn))))
    (hdiv : Pg[iDiv]? = some srDivNatBody) (hpow : Pg[iPow]? = some paPow2Body)
    (hlog : Pg[iLog]? = some srLog2Body)
    {rowR : E × ℕ → List ℤ} {rowS rowX : E → List ℤ} {o : Option E}
    (h0 : RdD μ)
    (hRdD : ∀ μ' μ'' : ℕ → ℤ, RdD μ' →
      (∀ a, ¬ (PB ≤ a ∧ a < PB + D) → (∀ c, ¬ sr2lnkrtEdRwZ REC SIDE EX w cap c a) →
        μ'' a = μ' a) → RdD μ'')
    (hmem : ∀ μ', RdD μ' → Sr2lnkreRxMem lim PB D μ' Tab Meta FV FA FT Λ FTl OTl ks mo C P t Kc FR nT
      nF nB M x DW DL TT l' k' pO B dl J Dm Wm Rm X wm wmV wf numR nPv REC SIDE EX w wd dg)
    (N : Sr2lnkreRxN (E := E) lim Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks mo C P t Kc FR nT nF nB M
      x DW DL TT l' k' pO B Wn vv j c dl J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR nPv REC SIDE EX w cap
      PB D wd dg rowR rowS rowX o TF TA TV)
    (hd : d + 3 < lim.depth) :
    Meets lim Pg p d [(x : ℤ), (c : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ)] μ (sr2lnkrtEdRvT (12 + w) TF TA TV)
      fun r μ'' => r = ((c + o.toList.length : ℕ) : ℤ) ∧
        (∀ y, o = some y → Sr2lnkrtEdRwRec REC SIDE EX w cap rowR rowS rowX μ'' c y) ∧
        ∀ a, ¬ (PB ≤ a ∧ a < PB + D) → ¬ sr2lnkrtEdRwZ REC SIDE EX w cap c a → μ'' a = μ a := by
  obtain ⟨Bd, hlP, hlt, hlK, kS, Kc0, ksle, hnRM, hnPM, hM, hDF, hflag, hDA, hRS, hSX, hXs, hB1, hWn, hG, hW1, hpOM, hMk, hMs, hMd, hMc, hDV, hword, hcap, hCo, hD7, hsp, hsw, hcw, hnw, hCR, hCS, hBZ, hTF, hTA, hTV⟩ := N
  have hRS' : REC + 8 * cap ≤ SIDE := by omega
  have hSX' : SIDE + cap * w ≤ EX := by nlinarith
  have hXs' : EX + 4 * cap ≤ lim.space := by omega
  have hCo' := hCo
  have hBC : ¬ (PB ≤ C ∧ C < PB + D) ∧ ¬ (PB ≤ C + 1 ∧ C + 1 < PB + D) := by
    have a0 := hCo 0 (by omega); have a1 := hCo 1 (by omega)
    simp only [Nat.add_zero] at a0
    omega
  have hw0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hcw
  -- the flag
  have hFl : ∀ μ', RdD μ' → Meets lim Pg iFlag (d + 1)
      [((0 : ℕ) : ℤ), (x : ℤ), (c : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ), (PB : ℤ)] μ' TF
      fun res μ'' => res = (if o.isSome then 1 else 0) ∧ ∀ a, ¬ (PB ≤ a ∧ a < PB + D) → μ'' a = μ' a := by
    intro μ' h
    have m := hmem μ' h
    have hm := sr2lnkreFl_meets (dp := d + 1) (cnt := c) (vv := vv) (j := j) hFlp hdiv hpow hlog m.H0 m.H m.Hr hlP hlt hlK m.hks kS
      Kc0 ksle m.hnR m.hnP hnRM hnPM hM hDF hsp hsw (by omega)
    refine hm.mono (by unfold sr2lnkreRxTF at hTF; omega) fun res μ'' ⟨h1, h2⟩ => ⟨?_, h2⟩
    rw [h1, hflag]
  -- the address
  have hA : ∀ r < 12 + w, ∀ μ', RdD μ' → Meets lim Pg iA (d + 3)
      [(r : ℤ), (x : ℤ), (c : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ), (PB : ℤ)] μ' TA
      fun res μ'' => res = (sr2lnkrtEdRvA REC SIDE EX w c r : ℤ) ∧
        ∀ a, ¬ (PB ≤ a ∧ a < PB + D) → μ'' a = μ' a := by
    intro r hr μ' h
    have m := hmem μ' h
    have hi := sr2lnkrtEdSw_in (PB := PB) (D := D) (args := [r, x, c, vv, j, C, PB]) (μ := μ')
      (by simp; omega)
    have hG := sr2lnkrtEdRx_A (W := lim.word) (S := lim.space) (PB := PB) (D := D)
      (ν := sr2lnkrtEdIn PB ([r, x, c, vv, j, C, PB].map fun a : ℕ => (a : ℤ)) μ')
      (r := r) (x := x) (c := c) (vv := vv) (j := j) (C := C) (REC := REC) (SIDE := SIDE) (EX := EX)
      (w := w) (cap := cap + 1) (by omega) hr hRS hSX hXs hCS hsw (fun k hk => hCo k (by omega))
      (by rw [hi _ (hCo 2 (by omega)), m.c2]) (by rw [hi _ (hCo 3 (by omega)), m.c3])
      (by rw [hi _ (hCo 4 (by omega)), m.c4]) (by rw [hi _ (hCo 5 (by omega)), m.c5])
    have hm := sr2lnkrtEdRx_meets hAp hdiv hpow hlog (args := [r, x, c, vv, j, C, PB]) (μ := μ') rfl
      (by norm_num) rfl hDA hsp hsw hd hG
    simp only [List.map_cons, List.map_nil] at hm
    exact hm.mono (by omega) fun res μ'' ⟨h1, h2⟩ =>
      ⟨h1, fun a ha => h2 a (by show a < PB ∨ PB + D ≤ a; omega)⟩
  -- the words
  have hV : ∀ y, o = some y → ∀ r < 12 + w, ∀ μ', RdD μ' → Meets lim Pg iV (d + 3)
      [(r : ℤ), (x : ℤ), (c : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ), (PB : ℤ)] μ' TV
      fun res μ'' => res = sr2lnkrtEdRvV rowR rowS rowX w c y r ∧
        ∀ a, ¬ (PB ≤ a ∧ a < PB + D) → μ'' a = μ' a := by
    intro y hy r hr μ' h
    have m := hmem μ' h
    have bld : ∀ ν : ℕ → ℤ, (∀ a, (a < PB ∨ PB + D ≤ a) → ν a = μ' a) → _ :=
      fun ν hν => Sr2lnkrexG.sr2lnkrtEdBld (S := lim.space) (W := lim.word) (PB := PB) (D := D)
        (m.congr hν).H0 (m.congr hν).H (m.congr hν).Hr Bd hlP hlt hlK (m.congr hν).hks kS Kc0 ksle
        (env := [r, x, c, vv, j, C, PB]) rfl rfl hW1
    have hm := sr2lnkreV_meets (dp := d + 3) (r := r) (cnt := c) (vv := vv) (j := j) hVp hdiv hpow hlog m.H0 m.H m.Hr hlP hlt hlK m.hks kS Kc0
      ksle m.hBv m.hpO (fun ν hν => (bld ν hν).2.2.1) (fun ν hν => (bld ν hν).2.2.2)
      (fun ν hν => (bld ν hν).1) (fun ν hν => (bld ν hν).2.1) hB1 hWn hG hW1 hpOM hMk (hMs r hr)
      (hMd r hr) hMc hDV hsp hsw hd
    refine hm.mono (le_trans (le_of_eq (by simp only [sr2lnkreRxTV])) hTV) fun res μ'' ⟨h1, h2⟩ => ⟨?_, h2⟩
    rw [h1]; exact hword y hy r hr
  have hRC : ∀ μ', RdD μ' → μ' C = PB ∧ μ' (C + 1) = ((12 + w : ℕ) : ℤ) :=
    fun μ' h => ⟨(hmem μ' h).c0, (hmem μ' h).c1⟩
  have hR := sr2lnkrtEdRv_meets (Bk := fun a => PB ≤ a ∧ a < PB + D)
    (Z := sr2lnkrtEdRwZ REC SIDE EX w cap) (d := d) hp hf hs RdD rowR rowS rowX o (REC := REC)
    (SIDE := SIDE) (EX := EX) (w := w) (cap := cap) (x := x) (c := c) (vv := vv) (j := j) (C := C)
    (PB := PB) (TF := TF) (TA := TA) (TV := TV) h0 hRdD (fun _ h => h) hRC hFl hA hV hcap hRS' hSX'
    hXs' hBZ hBC hCR hsw hcw hnw hd
  exact hR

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
# Nested kind RAM, wEdges package: the receiver memory facts (`ModSr2LayNestedKindRamEdDn4dM`)

Prefix `sr2lnkre`. **`sr2lnkre_mem`**: at every memory `μ'` satisfying the donor invariant
`sr2lnkrtEdPqD` the facts `Sr2lnkreRxMem` of a receiver call hold, with the donor scalars
`dl i = sr2lnkrtEdSvS a tg tx fx v PV PA i` and the staged words `wd = sr2lnkrtEdW5V ..`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The donor scalars of the donor `(v, a)`. -/
def sr2lnkreDl (FV FA FT FF : Sr2lnkrexrF) (HY : List ℕ) (Λ : Sr2lnkrexrL) (t Kc : ℕ) (ks : ℕ → ℕ)
    (v a PA : ℕ) : ℕ → ℕ :=
  fun i => sr2lnkrtEdSvS a (sr2lnkrtEdSvTg FA Λ t Kc ks a) (sr2lnkrtEdSvTx FT FA Λ t Kc ks a)
    (sr2lnkrtEdSvFx FF FA HY Λ t Kc ks a) v (FV.bs Λ t Kc ks).prod PA i

/-- The staged words of the donor `(v, a)`. -/
def sr2lnkreWd (Tab Meta WF WO HY : List ℕ) (FV FA FT FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (t Kc : ℕ) (ks dg : ℕ → ℕ) (nT nF nB v a : ℕ) : ℕ → ℕ → ℕ :=
  fun β k => sr2lnkrtEdW5V Tab Meta WF WO (FV.bs Λ t Kc ks) (FA.bs Λ t Kc ks) Λ.G Kc FV.nk FA.nk ks dg
    nT nF nB v a (sr2lnkrtEdSvTx FT FA Λ t Kc ks a) (sr2lnkrtEdSvFx FF FA HY Λ t Kc ks a) β k


set_option maxHeartbeats 8000000 in
/-- **The receiver memory facts from the donor invariant.** -/
theorem sr2lnkre_mem {lim : Limits} {Tab Meta WF WO HY FTl OTl : List ℕ}
    {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ}
    {mo C P t Kc FR nT nF nB M X wm Dm Wm Rm PA POOL PB D DW DL TT x l' k' pO B vv a : ℕ}
    {J wmV wf numR nPv REC SIDE EX w : ℕ} {μ0 μ' : ℕ → ℤ} {Rs : ℕ → Prop}
    (HSv : Sr2lnkrtEdSvH lim.word lim.space PB D μ0 Tab Meta WF WO HY FV FA FT FF Λ mo C P t Kc FR
      nT nF nB POOL ks dg X wm M Dm Wm Rm PA)
    (hG : ∀ a, Rs a → μ' a = μ0 a)
    (hS : ∀ r < 3 * nB + 8, μ' (sr2lnkrtEdSgA DW DL (3 * nB + 8) r) =
      (sr2lnkrtEdSvV Tab Meta WF WO HY FV FA FT FF Λ t Kc ks dg nT nF nB vv a PA r : ℤ))
    (hRsC : ∀ k < 19, Rs (C + k)) (hRsP : ∀ i < Λ.kOff + Λ.G + mo + 15, Rs (P + i))
    (hRsF : ∀ i < nB * (nT + nF), Rs (FR + i)) (hRsT0 : Rs (TT + 2 * x)) (hRsT1 : Rs (TT + 2 * x + 1))
    -- context values
    (hC14 : μ0 (C + 14) = DW) (hC15 : μ0 (C + 15) = DL) (hC16 : μ0 (C + 16) = TT)
    (hC11 : μ0 (C + 11) = numR) (hC12 : μ0 (C + 12) = nPv) (hC13 : μ0 (C + 13) = B)
    (hC18 : μ0 (C + 18) = pO) (hC0 : μ0 C = PB) (hC1 : μ0 (C + 1) = ((12 + w : ℕ) : ℤ))
    (hC2 : μ0 (C + 2) = REC) (hC3 : μ0 (C + 3) = SIDE) (hC4 : μ0 (C + 4) = EX)
    (hC5 : μ0 (C + 5) = w)
    (hCo : ∀ k < 19, C + k < PB ∨ PB + D ≤ C + k) (hCS : C + 18 < lim.space)
    -- the tag table
    (hT0 : μ0 (TT + 2 * x + 0) = l') (hT1 : μ0 (TT + 2 * x + 1) = k')
    (hTS : TT + 2 * x + 1 < lim.space) (hTo : ∀ k < 2, TT + 2 * x + k < PB ∨ PB + D ≤ TT + 2 * x + k)
    -- the staging zone
    (hDLS : DL + 8 ≤ lim.space) (hDLo : ∀ i < 8, DL + i < PB ∨ PB + D ≤ DL + i)
    (hDWo : DW + 3 * nB ≤ PB ∨ PB + D ≤ DW) (hDWS : DW + 3 * nB ≤ lim.space)
    -- numerics
    (hlM : l' ≤ M)
    (hkM : k' + sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 3 + 1 ≤ M)
    (hdlM : ∀ i < 8, sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA i ≤ M) (hDWM : DW ≤ M)
    (hRdN : ∀ ν : ℕ → ℤ,
      Sr2lnkrtEdXBk lim.space PB D ν FR DW nT nF nB
        (sr2lnkreWd Tab Meta WF WO HY FV FA FT FF Λ t Kc ks dg nT nF nB vv a) dg Wm Dm →
      Sr2lnkrtEdRdH lim.word lim.space PB D ν Tab Meta FV FA FT Λ FTl OTl t Kc ks FR DW nT nF nB
        (sr2lnkreWd Tab Meta WF WO HY FV FA FT FF Λ t Kc ks dg nT nF nB vv a) dg J Dm Wm Rm M X wm
        wmV wf x k' (sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 6)
        (sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 4) (sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 7)
        (sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 5)) :
    Sr2lnkreRxMem lim PB D μ' Tab Meta FV FA FT Λ FTl OTl ks mo C P t Kc FR nT nF nB M x DW DL TT l' k'
      pO B (sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA) J Dm Wm Rm X wm wmV wf numR nPv REC SIDE EX w
      (sr2lnkreWd Tab Meta WF WO HY FV FA FT FF Λ t Kc ks dg nT nF nB vv a) dg := by
  have HSv' := HSv.congrZ (fun a => ¬ Rs a) (fun a _ hz => hG a (not_not.1 hz))
    (fun k hk hz => hz (hRsC k (by omega))) (fun i hi hz => hz (hRsP i hi))
    (fun i hi hz => hz (hRsF i hi))
  have hdl := sr2lnkrtEdSb_dl hS
  have hwd := sr2lnkrtEdSb_wd hS
  have rd : ∀ k < 19, ∀ y : ℤ, μ0 (C + k) = y → μ' (C + k) = y :=
    fun k hk y h => by rw [hG _ (hRsC k hk), h]
  have hXB : Sr2lnkrtEdXBk lim.space PB D μ' FR DW nT nF nB
      (sr2lnkreWd Tab Meta WF WO HY FV FA FT FF Λ t Kc ks dg nT nF nB vv a) dg Wm Dm :=
    sr2lnkre_XBk HSv.B HSv.hFR hDWo HSv.hFS hDWS hwd
      (fun i hi => by rw [hG _ (hRsF i hi), HSv.hdg i hi]) HSv.hdD
  refine ⟨HSv'.pre, ?_, hRdN μ' hXB, HSv'.hks, rd 11 (by omega) _ hC11, rd 12 (by omega) _ hC12,
    rd 13 (by omega) _ hC13, rd 18 (by omega) _ hC18, by simpa using rd 0 (by omega) _ hC0,
    rd 1 (by omega) _ hC1, rd 2 (by omega) _ hC2, rd 3 (by omega) _ hC3, rd 4 (by omega) _ hC4,
    rd 5 (by omega) _ hC5⟩
  exact
    { SW := HSv.pre.SW
      MW := HSv.pre.MW
      SM := HSv.SM
      C14 := rd 14 (by omega) _ hC14
      C15 := rd 15 (by omega) _ hC15
      C16 := rd 16 (by omega) _ hC16
      CS := hCS
      Cout := hCo
      T0 := by rw [show TT + 2 * x + 0 = TT + 2 * x from rfl, hG _ hRsT0]; exact hT0
      T1 := by rw [hG _ hRsT1, hT1]
      TS := hTS
      Tout := hTo
      hdl := fun i hi => hdl i hi
      DLS := hDLS
      DLout := hDLo
      lM := hlM
      kM := hkM
      dlM := hdlM
      DWM := hDWM }

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wEdges package: the phase A bundle (`ModSr2LayNestedKindRamEdDn4dP`)

Prefix `sr2lnkre`. **`sr2lnkrePlH`**: `Sr2lnkrtEdPlH` for the instance: `prep` is `sr2lnkrtEdPq_prep`
(read set `Rs`), `recv` is `sr2lnkreRx_meets` (per call: `Sr2lnkreRxN` and `Sr2lnkreMemN`), the
two read invariants are `sr2lnkrtEdPg_rdG` / `_rdD`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The time of the phase A prep. -/
def sr2lnkrePqT (Tab Meta WF WO HY : List ℕ) (FV FA FT FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (t Kc : ℕ) (ks : ℕ → ℕ) (nB X wm Dm Rm PA : ℕ) : ℕ :=
  sr2lnkrtEdRvQT (3 * nB + 8) 550 580
    (sr2lnkrtEdSvT
      (sr2lnkrtEdW5T (sr2lnkrtEdW5TF FV Λ t Kc ks X wm) (sr2lnkrtEdW5TF FA Λ t Kc ks X wm)
        WF.length WO.length wm (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) nB)
      (sr2lnkrtEdStTxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FT.wl.length wm X
        (FA.bs Λ t Kc ks).prod)
      (sr2lnkrtEdStFxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FF.wl.length wm X
        (FA.bs Λ t Kc ks).prod HY.length)
      (sr2lnkrtEdStTgT (t * Λ.G * Kc * 5) FA.wl.length wm X (FA.bs Λ t Kc ks).prod)
      (sr2lnkrtEdSgPVT (t * Λ.G * Kc * FV.nk) FV.wl.length wm)
      (sr2lnkrexmLdT X (FV.bs Λ t Kc ks).prod) (sr2lnkrexmLdT X PA) (3 * nB + 8) + 80)

/-- **The per-call memory hypotheses** (tag table cells of `x`, bounds, the numeric row/pool facts). -/
structure Sr2lnkreMemN (lim : Limits) (PB D : ℕ) (μ0 : ℕ → ℤ) (Rs : ℕ → Prop)
    (Tab Meta WF WO HY FTl OTl : List ℕ) (FV FA FT FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (ks dg : ℕ → ℕ) (t Kc FR DW nT nF nB M X wm Dm Wm Rm PA TT x l' k' vv a J wmV wf : ℕ) : Prop where
  hRsT0 : Rs (TT + 2 * x)
  hRsT1 : Rs (TT + 2 * x + 1)
  hT0 : μ0 (TT + 2 * x + 0) = l'
  hT1 : μ0 (TT + 2 * x + 1) = k'
  hTS : TT + 2 * x + 1 < lim.space
  hTo : ∀ k < 2, TT + 2 * x + k < PB ∨ PB + D ≤ TT + 2 * x + k
  hlM : l' ≤ M
  hkM : k' + sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 3 + 1 ≤ M
  hdlM : ∀ i < 8, sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA i ≤ M
  hRdN : ∀ ν : ℕ → ℤ,
    Sr2lnkrtEdXBk lim.space PB D ν FR DW nT nF nB
      (sr2lnkreWd Tab Meta WF WO HY FV FA FT FF Λ t Kc ks dg nT nF nB vv a) dg Wm Dm →
    Sr2lnkrtEdRdH lim.word lim.space PB D ν Tab Meta FV FA FT Λ FTl OTl t Kc ks FR DW nT nF nB
      (sr2lnkreWd Tab Meta WF WO HY FV FA FT FF Λ t Kc ks dg nT nF nB vv a) dg J Dm Wm Rm M X wm
      wmV wf x k' (sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 6)
      (sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 4) (sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 7)
      (sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 5)


set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **The phase A bundle** at `(d + 3, d + 4)`. -/
theorem sr2lnkrePlH {E : Type} {lim : Limits} {Pg : Program} {d iPrep iE iF iS iA iV iDiv iPow iLog : ℕ}
    {iRecv iFr iSr iAr iVr iFlag : ℕ}
    (hp : Pg[iPrep]? = some (sr2lnkrtEdRvQBody iE iF))
    (hf : Pg[iF]? = some (sr2lnkrtEdRvFBody iS)) (hs : Pg[iS]? = some (sr2lnkrtEdRvSBody iA iV))
    {Tab Meta WF WO HY WM0 WM1 WE0 WE1 FTl OTl : List ℕ} {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL}
    {mo C Pp t Kc FR nT nF nB POOL : ℕ} {ks dg : ℕ → ℕ} {X wm M Dm Wm Rm PA : ℕ}
    (hE : Pg[iE]? = some (sr2lnkrexBody 4 3 iDiv iPow iLog sr2lnkrtEdEfE))
    (hA : Pg[iA]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog sr2lnkrtEdSgAE))
    (hV : Pg[iV]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog
      (sr2lnkrtEdSvE Tab Meta WF WO HY FV FA FT FF Λ mo)))
    (hdiv : Pg[iDiv]? = some srDivNatBody) (hpow : Pg[iPow]? = some paPow2Body)
    (hlog : Pg[iLog]? = some srLog2Body)
    -- the receiver procedures
    (hpR : Pg[iRecv]? = some (sr2lnkrtEdRvBody iFlag iFr))
    (hfR : Pg[iFr]? = some (sr2lnkrtEdRvFBody iSr))
    (hsR : Pg[iSr]? = some (sr2lnkrtEdRvSBody iAr iVr))
    {Wn : ℕ}
    (hFlp : Pg[iFlag]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog
      (sr2lnkrtEdFlE mo Tab Meta FV FA FT Λ FTl OTl)))
    (hAp : Pg[iAr]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog sr2lnkrtEdRxAE))
    (hVp : Pg[iVr]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog
      (sr2lnkrtEdVE mo Wn Λ.G Tab Meta FV FA FT Λ FTl OTl
        (sr2lnkrtEdRv2Df (sr2lnkrtEdBdET' Tab Meta WM0 WM1 WE0 WE1 HY FT FF Λ Wn)
          (sr2lnkrtEdBdEP Tab Meta WM0 WM1 FT Λ Wn))
        (fun l lp => sr2lnkrtTuNxDbE 14 Wn l lp) (sr2lnkrtEdBdEP Tab Meta WM0 WM1 FT Λ Wn)
        (sr2lnkrtEdBdET' Tab Meta WM0 WM1 WE0 WE1 HY FT FF Λ Wn))))
    {numR numI numJ wi w : ℕ} {inst : SrListInst numR numI numJ wi}
    {PB D DW DL LO TT B pO J wmV wf wm0 wm1 we0 we1 wy : ℕ} {μ0 : ℕ → ℤ} {Rs : ℕ → Prop} {pool lo : ℕ → ℕ}
    {nPv REC SIDE EX cap : ℕ}
    (H : Sr2lnkrtEdSvH lim.word lim.space PB D μ0 Tab Meta WF WO HY FV FA FT FF Λ mo C Pp t Kc FR
      nT nF nB POOL ks dg X wm M Dm Wm Rm PA)
    (hDE : 4 + sr2lnkrexDep sr2lnkrtEdEfE ≤ D) (hDA : 7 + sr2lnkrexDep sr2lnkrtEdSgAE ≤ D)
    (hDV : 7 + sr2lnkrexDep (sr2lnkrtEdSvE Tab Meta WF WO HY FV FA FT FF Λ mo) ≤ D)
    (hsp : PB + D ≤ lim.space) (hd : d + 7 < lim.depth)
    -- the context record
    (hC0 : μ0 C = PB) (hC1 : μ0 (C + 1) = ((12 + w : ℕ) : ℤ)) (hC2 : μ0 (C + 2) = REC)
    (hC3 : μ0 (C + 3) = SIDE) (hC4 : μ0 (C + 4) = EX) (hC5 : μ0 (C + 5) = w)
    (h9 : μ0 (C + 9) = LO) (h10 : μ0 (C + 10) = numJ) (hC11 : μ0 (C + 11) = numR)
    (hC12 : μ0 (C + 12) = nPv) (hC13 : μ0 (C + 13) = B)
    (h14 : μ0 (C + 14) = DW) (h15 : μ0 (C + 15) = DL) (hC16 : μ0 (C + 16) = TT)
    (h17 : μ0 (C + 17) = 3 * nB + 8) (hC18 : μ0 (C + 18) = pO)
    (hCo : ∀ k < 19, C + k < PB ∨ PB + D ≤ C + k) (hCS : C + 18 < lim.space)
    -- the staging zone
    (hDW : DW + (3 * nB + 8) ≤ lim.space) (hDL : DL + 8 ≤ lim.space)
    (hDd : DW + 3 * nB ≤ DL ∨ DL + 8 ≤ DW)
    (hZB : ∀ a, sr2lnkrtEdPqZd DW DL nB a → ¬ (PB ≤ a ∧ a < PB + D))
    (hZR : ∀ a, sr2lnkrtEdPqZd DW DL nB a → ∀ c, ¬ sr2lnkrtEdRwZ REC SIDE EX w cap c a)
    (hDLo : ∀ i < 8, DL + i < PB ∨ PB + D ≤ DL + i)
    (hDWo : DW + 3 * nB ≤ PB ∨ PB + D ≤ DW) (hDWM : DW ≤ M)
    -- the CSR offsets and the pool
    (hlo : ∀ idx ≤ numR * numJ, μ0 (LO + idx) = lo idx) (hloS : ∀ idx ≤ numR * numJ, lo idx ≤ lim.space)
    (hLOB : LO + numR * numJ < PB)
    (hne : ∀ v (hv : v < numR) j (hj : j < numJ),
      (inst.L ⟨v, hv⟩ ⟨j, hj⟩).Nonempty ↔ lo (v * numJ + j) < lo (v * numJ + j + 1))
    (hpool : ∀ j < numJ, μ0 (POOL + j) = pool j) (hpX : ∀ j < numJ, pool j ≤ X)
    (hPj : POOL + numJ ≤ lim.space) (hPo : ∀ j < numJ, POOL + j < PB ∨ PB + D ≤ POOL + j)
    (hRX : numR ≤ X + 1) (hRS : numR + numJ + numJ ≤ lim.space)
    -- the read set
    (hRsC : ∀ k < 19, Rs (C + k)) (hRsP : ∀ i < Λ.kOff + Λ.G + mo + 15, Rs (Pp + i))
    (hRsF : ∀ i < nB * (nT + nF), Rs (FR + i)) (hRsL : ∀ idx ≤ numR * numJ, Rs (LO + idx))
    (hRsO : ∀ j < numJ, Rs (POOL + j))
    (hRsB : ∀ a, Rs a → ¬ (PB ≤ a ∧ a < PB + D))
    (hRsZ : ∀ a, Rs a → ¬ sr2lnkrtEdPqZd DW DL nB a)
    (hRsR : ∀ a, Rs a → ∀ c, ¬ sr2lnkrtEdRwZ REC SIDE EX w cap c a)
    -- the receivers
    (rowR : E × ℕ → List ℤ) (rowS rowX : E → List ℤ) (rf : ℕ → ℕ → ℕ → Option E)
    {TF TA TV Tp : ℕ}
    (hcall : ∀ v < numR, ∀ j < numJ, sr2lnkrtEdEnEn inst v j = true → ∀ x < nT,
      ∀ c, c + (rf v j x).toList.length ≤ cap → ∃ l' k',
      Sr2lnkreRxN (E := E) lim Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks mo C Pp t Kc FR nT nF nB M
        x DW DL TT l' k' pO B Wn v j c (sr2lnkreDl FV FA FT FF HY Λ t Kc ks v (pool j) PA) J Dm Wm Rm
        X wm wmV wf wm0 wm1 we0 we1 wy numR nPv REC SIDE EX w cap PB D
        (sr2lnkreWd Tab Meta WF WO HY FV FA FT FF Λ t Kc ks dg nT nF nB v (pool j)) dg rowR rowS
        rowX (rf v j x) TF TA TV ∧
      Sr2lnkreMemN lim PB D μ0 Rs Tab Meta WF WO HY FTl OTl FV FA FT FF Λ ks dg t Kc FR DW nT nF nB M
        X wm Dm Wm Rm PA TT x l' k' v (pool j) J wmV wf)
    (hTp : sr2lnkrePqT Tab Meta WF WO HY FV FA FT FF Λ t Kc ks nB X wm Dm Rm PA ≤ Tp) :
    Sr2lnkrtEdPlH lim Pg iPrep iRecv (d + 3) (d + 4)
      (Sr2lnkrtEdRwRec REC SIDE EX w cap rowR rowS rowX) (sr2lnkrtEdRwZ REC SIDE EX w cap)
      (fun a => PB ≤ a ∧ a < PB + D) (fun a => (PB ≤ a ∧ a < PB + D) ∨ sr2lnkrtEdPqZd DW DL nB a)
      (sr2lnkrtEdEnEn inst) rf numR numJ nT C cap Tp (sr2lnkrtEdRvT (12 + w) TF TA TV)
      (sr2lnkrtEdPqG Rs μ0)
      (fun v j => sr2lnkrtEdPqD Rs μ0 DW DL nB
        (fun v j r => sr2lnkrtEdSvV Tab Meta WF WO HY FV FA FT FF Λ t Kc ks dg nT nF nB v (pool j) PA r)
        v j) := by
  have hPq := sr2lnkrtEdPq_prep (d := d) hp hf hs hE hA hV hdiv hpow hlog H hDE hDA hDV hsp hd hC0 h9
    h10 h14 h15 h17 hDW hDL hDd hZB hlo hloS hLOB hne hpool hpX hPj hPo hRX hRS
    (fun k hk => hRsC k (by omega)) hRsP hRsF hRsL hRsO hRsB hRsZ
  have hRdD' : ∀ v j (μ' μ'' : ℕ → ℤ), sr2lnkrtEdPqD Rs μ0 DW DL nB
      (fun v j r => sr2lnkrtEdSvV Tab Meta WF WO HY FV FA FT FF Λ t Kc ks dg nT nF nB v (pool j) PA r)
      v j μ' →
      (∀ a, ¬ (PB ≤ a ∧ a < PB + D) → (∀ c, ¬ sr2lnkrtEdRwZ REC SIDE EX w cap c a) →
        μ'' a = μ' a) →
      sr2lnkrtEdPqD Rs μ0 DW DL nB
      (fun v j r => sr2lnkrtEdSvV Tab Meta WF WO HY FV FA FT FF Λ t Kc ks dg nT nF nB v (pool j) PA r)
      v j μ'' :=
    sr2lnkrtEdPg_rdD hRsB hRsR hZB hZR
  refine ⟨fun v hv j hj μ hG => ?_, fun v hv j hj hen x hx c μ' hRd hcap => ?_,
    hRdD', sr2lnkrtEdPg_rdG hRsB hRsZ hRsR⟩
  · exact (hPq v hv j hj μ hG).mono hTp fun r μ' h => h
  · obtain ⟨l', k', N, MN⟩ := hcall v hv j hj hen x hx c hcap
    have hmem : ∀ μ'' : ℕ → ℤ, sr2lnkrtEdPqD Rs μ0 DW DL nB
        (fun v j r => sr2lnkrtEdSvV Tab Meta WF WO HY FV FA FT FF Λ t Kc ks dg nT nF nB v (pool j) PA r)
        v j μ'' → Sr2lnkreRxMem lim PB D μ'' Tab Meta FV FA FT Λ FTl OTl ks mo C Pp t Kc FR nT nF nB M
          x DW DL TT l' k' pO B (sr2lnkreDl FV FA FT FF HY Λ t Kc ks v (pool j) PA) J Dm Wm Rm X wm wmV
          wf numR nPv REC SIDE EX w
          (sr2lnkreWd Tab Meta WF WO HY FV FA FT FF Λ t Kc ks dg nT nF nB v (pool j)) dg :=
      fun μ'' h => sr2lnkre_mem (lim := lim) (HSv := H) h.1 h.2 hRsC hRsP hRsF MN.hRsT0 MN.hRsT1 h14 h15
        hC16 hC11 hC12 hC13 hC18 hC0 hC1 hC2 hC3 hC4 hC5 hCo hCS MN.hT0 MN.hT1 MN.hTS MN.hTo hDL
        hDLo hDWo (by omega) MN.hlM MN.hkM MN.hdlM hDWM MN.hRdN
    exact sr2lnkreRx_meets (d := d + 4) hpR hfR hsR hFlp hAp hVp hdiv hpow hlog hRd (hRdD' v j) hmem N
      (by omega)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wEdges package: envelope width tables and the per-call bundle (`ModSr2LayNestedKindRamEdDn12a`)

Prefix `sr2lnkre`. Agent E4.

## The change (NEW SIGNATURES)
Reason: the target mask builders `TB` need the width tables `WM0 g = fT g`, `WM1 g = oT g`
(`sr2lnkre_TV_eq`), the envelope builders `EB` need `WE0 g = fT g + bW g`, `WE1 g = oT g + oi g`
(`sr2lnkre_EV_eq`). They read different columns of the same table, so the receiver now carries both pairs.
* `Sr2lnkrtEdBdH (W) (Tab Meta WM0 WM1 WE0 WE1 HY : List ℕ) (FT FF) (Λ) (t Kc) (ks) (FR nT nF nB DW Dm Wm J M X wm
  wm0 wm1 we0 we1 wy Wn x tx k' κ0 : ℕ) (wd)`; new fields `hwe0 : ∀ y ∈ WE0, y ≤ we0`, `hwe1`, `hWe0 : 2 ^ we0 ≤ Wm`,
  `hWe1`, `hE0 : 2 ^ we0 + we0 + WE0.length + 6 * Λ.G + 12 + FR + nB * (nT + nF) + Dm + nT + nF + nB ≤ M`,
  `hE1 : 2 ^ we1 + we1 + WE1.length + 6 * Λ.G + 12 + 2 * nB + 1 ≤ M` (the old `hwm0 hwm1 hWm0 hWm1 hM0 hM1`
  now only concern the target builders `TB`).
* `sr2lnkrtEdBdEV (Tab Meta WE0 WE1 HY) ..`, `sr2lnkrtEdBdET (Tab Meta WE0 WE1 HY) .. (Wn mk X wm we0 Dm Rm Wm we1 wy)`,
  `sr2lnkrtEdBdET' (Tab Meta WM0 WM1 WE0 WE1 HY) (FT FF) ..`; `sr2lnkrtEdBld` carries `{WE0 WE1} {we0 we1}`.
* `sr2lnkreBEm (Tab Meta WE0 WE1 HY : List ℕ) (FF) (Λ) (t Kc) (ks) (Wn nT nF nB k') (dg) : ℕ → Bool`.
* `sr2lnkreRxTV (Tab Meta WM0 WM1 WE0 WE1 HY) (FV FA FT FF) (Λ) (FTl OTl) (t Kc) (ks) (nB X wm wmV wf wm0 wm1 we0 we1 wy
  Wm Dm Rm Wn : ℕ)`.
* `Sr2lnkreRxN (E) lim (Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl) (FV FA FT FF) (Λ) (ks) (mo C P t Kc FR nT nF nB M x DW DL TT
  l' k' pO B Wn vv j c) (dl) (J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR nPv REC SIDE EX w cap PB D) (wd dg) (rowR rowS
  rowX) (o) (TF TA TV)`; `sr2lnkreRx_meets` likewise (implicit `{WE0 WE1} {we0 we1}`).
* `sr2lnkrePlH`: implicit `{WE0 WE1 : List ℕ}` after `WM1`, `{we0 we1}` after `wm1`; the `hVp` program uses
  `sr2lnkrtEdBdET' Tab Meta WM0 WM1 WE0 WE1 HY FT FF Λ Wn`; `hcall` quantifies `Sr2lnkreRxN` with the new arguments.
The instance tables: `WM0 = sr2lnkreWF`, `WM1 = sr2lnkreWO`, `WE0 = sr2lnkreWE0`, `WE1 = sr2lnkreWE1` (below).
-/

namespace APSPResearch.Modular.SharedRows

section Consts

variable (L : Sr2LaySpec) (nc : ℕ)

/-- The envelope fixed widths `fT g + bW g`. -/
def sr2lnkreWE0 : List ℕ := (List.range L.nb).map fun g => sr2lnksFT L nc g + (sr2lnksPos L nc g).b
/-- The envelope omitted widths `oT g + oi g`. -/
def sr2lnkreWE1 : List ℕ := (List.range L.nb).map fun g => sr2lnksOT L nc g + (sr2lnksPos L nc g).oi

theorem sr2lnkreWE0_get {g : ℕ} (hg : g < L.nb) :
    (sr2lnkreWE0 L nc).getD g 0 = sr2lnksFT L nc g + (sr2lnksPos L nc g).b := by
  unfold sr2lnkreWE0; exact sr2lnkre_getD_map hg _

theorem sr2lnkreWE1_get {g : ℕ} (hg : g < L.nb) :
    (sr2lnkreWE1 L nc).getD g 0 = sr2lnksOT L nc g + (sr2lnksPos L nc g).oi := by
  unfold sr2lnkreWE1; exact sr2lnkre_getD_map hg _

theorem sr2lnkreWE0_length : (sr2lnkreWE0 L nc).length = L.nb := by
  unfold sr2lnkreWE0; simp

theorem sr2lnkreWE1_length : (sr2lnkreWE1 L nc).length = L.nb := by
  unfold sr2lnkreWE1; simp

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
# Shared-rows 2.8532298: S1b-2 round from its parts (`ModSr2BandRound2Glue`)

`sr2bd2_round_of_parts`: the phase part (S1b-2a), the group CSR part (S1b-2b), the de-merge part
(S1b-2c) and the capped solver give `Sr2bdRoundRate S`.

The round body (args `sr2bdArgs ++ [FLAG, OUT, SCRATCH] ++ es`, `es` at `21 ..`, locals from
`c = 21 + m`): if `nB = 0` return `0`; else `nRd := E_OFF[numR]`, `LM := L_OFF[numR·numJ]`, the
layout `XI = SCRATCH`, `REG = XI + nB`, `G0 = REG + nRd`, the group CSR arrays from `G0`
(`sr2bd2G*`), `SOLS = G0 + sr2bd2GSize`, `CAPS = SOLS + 5·nRd·numJ`; then
`X := phase(…)`, `gcsr(…)`, `nS := cap(N, nG, …, eb, Kd + X, SOLS, CAPS, es)`,
`return demerge(…, SOLS, nS, FLAG, OUT, CAPS)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The program -/

/-- The round body. -/
def sr2bd2Body (m ia ib ic id : ℕ) : Stmt :=
  .ite (v 14 <' k 1) (.set 0 (k 0))
    (.set (21 + m) (M (v 6 +' v 1)) ;;
     .set (22 + m) (M (v 9 +' v 1 *' v 3)) ;;
     .set (23 + m) (v 20 +' v 14) ;;
     .set (24 + m) (v (23 + m) +' v (21 + m)) ;;
     .set (25 + m) (v (24 + m) +' v 15 +' k 1) ;;
     .set (26 + m) (v (25 + m) +' v (21 + m)) ;;
     .set (27 + m) (v (26 + m) +' v (21 + m)) ;;
     .set (28 + m) (v (27 + m) +' v 15 *' v 3 +' k 1) ;;
     .set (29 + m) (v (28 + m) +' v (22 + m) +' k 2 *' v 4) ;;
     .set (30 + m) (v (29 + m) +' v (21 + m) *' v 3 *' k 5) ;;
     .call ia [v 1, v 2, v 4, v 6, v 7, v 8, v 11, v 14, v 15, v 16, v 17, v 18, v 20, v (23 + m),
       v (24 + m)] (31 + m) ;;
     .call ib [v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 14, v 15, v 16, v 17, v 20,
       v (23 + m), v (24 + m), v (29 + m)] (32 + m) ;;
     .call ic ([v 0, v 15, v 2, v 3, v 4, v 5, v (24 + m), v (25 + m), v (26 + m), v (27 + m),
       v (28 + m), v 13, v 12 +' v (31 + m), v (29 + m), v (30 + m)] ++
       (List.range m).map fun t => v (21 + t)) (33 + m) ;;
     .call id [v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 14, v 15, v 16, v 17, v 20,
       v (23 + m), v (29 + m), v (33 + m), v 18, v 19, v (30 + m)] 0)

/-- The round program: the body, then the phase, group CSR, capped and de-merge programs. -/
def sr2bd2Prog (m : ℕ) (Pa : Program) (ia : ℕ) (Pb : Program) (ib : ℕ) (Pc : Program) (ic : ℕ)
    (Pd : Program) (id : ℕ) : Program :=
  Program.behind (Program.behind (Program.behind (Program.behind
    [sr2bd2Body m (ia + 1) (ib + (1 + Pa.length)) (ic + (1 + Pa.length + Pb.length))
      (id + (1 + Pa.length + Pb.length + Pc.length))] Pa) Pb) Pc) Pd

/-! ## 2. Frames -/




/-! ## 3. The need -/

/-- The need of the round. -/
def sr2bd2Need (s k : ℕ) (ps : List ℕ) : Need := ⟨polyBound s k ps, polyBound s k ps, polyBound s k ps⟩

theorem sr2bd2_need_poly (s k : ℕ) : PolyNeedN (sr2bd2Need s k) :=
  ⟨s, k, fun _ => ⟨le_rfl, le_rfl, le_rfl⟩⟩

/-- The constant of the need. -/
def sr2bd2C1 (cSa cSb cSd cWa cWb cWd cD : ℕ) : ℕ :=
  40 + 4 * cSa + 3 * cSb + 6 * cSd + 8 * cWa + 4 * cWb + 4 * cWd + cD

set_option maxHeartbeats 2000000 in
/-- **The need bound.** Everything the round needs beyond `SCRATCH` (its arrays, the scratch of the
parts, the capped call's need) is at most `polyBound s0 k0 [N, numR, numI, numJ, Q]`. -/
theorem sr2bd2_need_le {N nR nI nJ Q nB nG nRd LM nS capB KX : ℕ}
    {cSa cSb cSd cWa cWb cWd cD sc kc capW capC capD : ℕ}
    (hnB : nB ≤ nR) (hnRd : nRd ≤ nR * nI * Q) (hLM : LM ≤ nR * nJ * Q) (hnG : nG ≤ N ^ 2)
    (hnS : nS ≤ nRd * nJ) (hcapB : capB ≤ N ^ 3) (hKX : KX ≤ 5 * N ^ 3)
    (hcW : capW ≤ polyBound sc kc [N, nG, nI, nJ, Q])
    (hcC : capC ≤ polyBound sc kc [N, nG, nI, nJ, Q])
    (hcD : capD ≤ polyBound sc kc [N, nG, nI, nJ, Q]) :
    nB + nRd + (nG + 1 + 2 * nRd + (nG * nJ + 1) + LM + 2 * Q) + 5 * (nRd * nJ) +
      cSa * (1 + nB + Q + nRd * nB * Q) + cSb * (1 + nI * Q + Q) + capC +
      cSd * (1 + nG + nS + nI * Q + nRd) + cWa * ((1 + nRd) * (1 + nB) * Q * (1 + capB)) +
      cWb * ((1 + nI) * (1 + nJ) * Q) + cWd * ((1 + nI) * (1 + nJ) * Q) + capW + capD + cD +
      KX + 1 ≤
    polyBound (sr2bd2C1 cSa cSb cSd cWa cWb cWd cD + sc + kc + 2) (3 * kc + 6) [N, nR, nI, nJ, Q] := by
  set U := (N + 1) * ((nR + 1) * ((nI + 1) * ((nJ + 1) * (Q + 1)))) with hU
  have hPB : ∀ s k, polyBound s k [N, nR, nI, nJ, Q] = 2 ^ s * U ^ k := by
    intro s k; simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, hU]
  clear_value U
  have hU1 : 1 ≤ U := by rw [hU]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hNU : N + 1 ≤ U := by
    rw [hU]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hRU : nR * nI * Q ≤ U := by
    rw [hU]
    calc nR * nI * Q ≤ (nR + 1) * ((nI + 1) * (Q + 1)) := by
          rw [← mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ ≤ (nR + 1) * ((nI + 1) * ((nJ + 1) * (Q + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have hJU : nR * nJ * Q ≤ U := by
    rw [hU]
    calc nR * nJ * Q ≤ (nR + 1) * ((nJ + 1) * (Q + 1)) := by
          rw [← mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ ≤ (nR + 1) * ((nI + 1) * ((nJ + 1) * (Q + 1))) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have hIU : (nI + 1) * ((nJ + 1) * (Q + 1)) ≤ U := by
    rw [hU]
    calc (nI + 1) * ((nJ + 1) * (Q + 1)) ≤ (nR + 1) * ((nI + 1) * ((nJ + 1) * (Q + 1))) :=
          Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have hBU : nB + 1 ≤ U := by
    have : nR + 1 ≤ U := by
      rw [hU]
      calc nR + 1 ≤ (nR + 1) * ((nI + 1) * ((nJ + 1) * (Q + 1))) :=
            Nat.le_mul_of_pos_right _ (by positivity)
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hQU : Q + 1 ≤ U := by
    have : Q + 1 ≤ (nI + 1) * ((nJ + 1) * (Q + 1)) := by
      calc Q + 1 ≤ (nJ + 1) * (Q + 1) := Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hJ1 : nJ + 1 ≤ U := by
    have : nJ + 1 ≤ (nI + 1) * ((nJ + 1) * (Q + 1)) :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    omega
  have hIJ : (1 + nI) * (1 + nJ) * Q ≤ U := by
    calc (1 + nI) * (1 + nJ) * Q ≤ (nI + 1) * ((nJ + 1) * (Q + 1)) := by
          rw [← mul_assoc]; exact Nat.mul_le_mul (by rw [add_comm 1 nI, add_comm 1 nJ]) (by omega)
      _ ≤ U := hIU
  have hIQ : nI * Q ≤ U := by
    calc nI * Q ≤ (nI + 1) * ((nJ + 1) * (Q + 1)) :=
          Nat.mul_le_mul (by omega) (by nlinarith)
      _ ≤ U := hIU
  have hU2 : U ≤ U ^ 2 := Nat.le_self_pow (by norm_num) U
  have hU3 : U ^ 2 ≤ U ^ 3 := Nat.pow_le_pow_right hU1 (by omega)
  have hU6 : U ^ 3 ≤ U ^ 6 := Nat.pow_le_pow_right hU1 (by omega)
  have hN2 : N ^ 2 ≤ U ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hN3 : N ^ 3 ≤ U ^ 3 := Nat.pow_le_pow_left (by omega) 3
  -- the capped call
  have hcap : polyBound sc kc [N, nG, nI, nJ, Q] ≤ 2 ^ (sc + kc) * U ^ (3 * kc) := by
    have h1 : (N + 1) * ((nG + 1) * ((nI + 1) * ((nJ + 1) * (Q + 1)))) ≤ 2 * U ^ 3 := by
      calc (N + 1) * ((nG + 1) * ((nI + 1) * ((nJ + 1) * (Q + 1))))
          = (nG + 1) * ((N + 1) * ((nI + 1) * ((nJ + 1) * (Q + 1)))) := by ring
        _ ≤ (2 * U ^ 2) * U := by
            refine Nat.mul_le_mul (by nlinarith) ?_
            rw [hU]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
        _ = 2 * U ^ 3 := by ring
    simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have h := two_pow_mul_pow_le (s := sc) (k := kc) (a := 1) (b := 3) (h1.trans_eq (by rw [pow_one]))
    rwa [Nat.one_mul] at h
  -- the products
  have p1 : nRd * nB * Q ≤ U ^ 3 := by
    calc nRd * nB * Q ≤ U * U * U :=
          Nat.mul_le_mul (Nat.mul_le_mul (hnRd.trans hRU) (by omega)) (by omega)
      _ = U ^ 3 := by ring
  have p2 : nG * nJ ≤ U ^ 3 := by
    calc nG * nJ ≤ U ^ 2 * U := Nat.mul_le_mul (hnG.trans hN2) (by omega)
      _ = U ^ 3 := by ring
  have p3 : nRd * nJ ≤ U ^ 2 := by
    calc nRd * nJ ≤ U * U := Nat.mul_le_mul (hnRd.trans hRU) (by omega)
      _ = U ^ 2 := by ring
  have p4 : (1 + nRd) * (1 + nB) * Q * (1 + capB) ≤ 8 * U ^ 6 := by
    calc (1 + nRd) * (1 + nB) * Q * (1 + capB) ≤ (2 * U) * (2 * U) * U * (2 * U ^ 3) := by
          refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) (by omega)) ?_
          · have := hnRd.trans hRU; omega
          · omega
          · have := hcapB.trans hN3; nlinarith
      _ = 8 * U ^ 6 := by ring
  have hnS' : nS ≤ U ^ 2 := hnS.trans p3
  have hnG' : nG ≤ U ^ 3 := (hnG.trans hN2).trans hU3
  have hRd' : nRd ≤ U := hnRd.trans hRU
  have hLM' : LM ≤ U := hLM.trans hJU
  have hKX' : KX ≤ 5 * U ^ 3 := hKX.trans (by omega)
  set V := U ^ 6 with hV
  clear_value V
  have e1 : U ≤ V := hV ▸ Nat.le_self_pow (by norm_num) U
  have e2 : U ^ 2 ≤ V := hU3.trans hU6
  have e3 : U ^ 3 ≤ V := hU6
  set W := 2 ^ (sc + kc) * U ^ (3 * kc) with hW
  clear_value W
  have hsum : nB + nRd + (nG + 1 + 2 * nRd + (nG * nJ + 1) + LM + 2 * Q) + 5 * (nRd * nJ) +
      cSa * (1 + nB + Q + nRd * nB * Q) + cSb * (1 + nI * Q + Q) + capC +
      cSd * (1 + nG + nS + nI * Q + nRd) + cWa * ((1 + nRd) * (1 + nB) * Q * (1 + capB)) +
      cWb * ((1 + nI) * (1 + nJ) * Q) + cWd * ((1 + nI) * (1 + nJ) * Q) + capW + capD + cD +
      KX + 1 ≤ sr2bd2C1 cSa cSb cSd cWa cWb cWd cD * V + 3 * W := by
    have hc1 : cSa * (1 + nB + Q + nRd * nB * Q) ≤ cSa * (4 * V) :=
      Nat.mul_le_mul_left _ (by omega)
    have hc2 : cSb * (1 + nI * Q + Q) ≤ cSb * (3 * V) := Nat.mul_le_mul_left _ (by omega)
    have hc3 : cSd * (1 + nG + nS + nI * Q + nRd) ≤ cSd * (6 * V) :=
      Nat.mul_le_mul_left _ (by omega)
    have hc4 : cWa * ((1 + nRd) * (1 + nB) * Q * (1 + capB)) ≤ cWa * (8 * V) :=
      Nat.mul_le_mul_left _ p4
    have hc5 : cWb * ((1 + nI) * (1 + nJ) * Q) ≤ cWb * (4 * V) := Nat.mul_le_mul_left _ (by omega)
    have hc6 : cWd * ((1 + nI) * (1 + nJ) * Q) ≤ cWd * (4 * V) := Nat.mul_le_mul_left _ (by omega)
    have hcd : cD ≤ cD * V := Nat.le_mul_of_pos_right _ (by omega)
    unfold sr2bd2C1
    have : (40 + 4 * cSa + 3 * cSb + 6 * cSd + 8 * cWa + 4 * cWb + 4 * cWd + cD) * V =
        40 * V + cSa * (4 * V) + cSb * (3 * V) + cSd * (6 * V) + cWa * (8 * V) + cWb * (4 * V) +
          cWd * (4 * V) + cD * V := by ring
    rw [this]
    have := hcap
    omega
  rw [hPB]
  refine hsum.trans ?_
  generalize sr2bd2C1 cSa cSb cSd cWa cWb cWd cD = C1
  have hk1 : V ≤ U ^ (3 * kc + 6) := by rw [hV]; exact Nat.pow_le_pow_right hU1 (by omega)
  have hk2 : U ^ (3 * kc) ≤ U ^ (3 * kc + 6) := Nat.pow_le_pow_right hU1 (by omega)
  have hC1 : C1 < 2 ^ C1 := Nat.lt_two_pow_self
  have h2 : 2 ^ (C1 + sc + kc + 2) = 4 * (2 ^ C1 * 2 ^ (sc + kc)) := by
    rw [show C1 + sc + kc + 2 = 2 + (C1 + (sc + kc)) by omega, pow_add, pow_add]; rfl
  rw [h2, hW]
  have hP : 1 ≤ 2 ^ (sc + kc) := Nat.one_le_two_pow
  have hP' : 1 ≤ 2 ^ C1 := Nat.one_le_two_pow
  generalize 2 ^ C1 = A at *
  generalize 2 ^ (sc + kc) = Bp at *
  generalize U ^ (3 * kc + 6) = P at *
  generalize U ^ (3 * kc) = Pk at *
  have e1 : C1 * V ≤ A * Bp * P :=
    (Nat.mul_le_mul hC1.le hk1).trans (Nat.mul_le_mul_right P (Nat.le_mul_of_pos_right A hP))
  have e2 : Bp * Pk ≤ A * Bp * P := Nat.mul_le_mul (Nat.le_mul_of_pos_left Bp hP') hk2
  rw [show 4 * (A * Bp) * P = 4 * (A * Bp * P) by ring]
  omega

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
# Nested kind RAM, wEdges package: the per-call numerics (`ModSr2LayNestedKindRamEdDn14a`)

Prefix `sr2lnkre`. Agent E5b.

## PUBLISHED STATEMENTS
* `sr2lnkreZs … : ℕ` = sum of the atoms (the quantities themselves, see def); `sr2lnkreZb … = 128 * sr2lnkreZs …`.
* `Sr2lnkreCallNum lim Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks mo C P t Kc FR nT nF nB M DW TT pO B Wn
  J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv REC SIDE EX w cap PB D PA TF TA TV : Prop`.
  Fields: pass-through `hDF hDA hDV hD7 hsp hsw hcw hnw hCo hCR hCS hRS hSX hXs hTF hTA hTV` (hTF/hTV are
  the `sr2lnkreRxTF/TV … ≤ TF/TV`); layout `hTT : TT + 2 nT ≤ lim.space`, `hTTo`; structural
  `hlP hlt hlK Kc0 ksle hG hWn hB1 hnB hkS hJ4 hnkT hnkV hnkA hnkF hwlT hwlF hwlV hwlA hFTl hOTl hwm0 hwm1 hwe0 hwe1
  hWm0 hWm1 hWe0 hWe1 hwY HT hnTX hnFX hDmT (prod FT.bs ≤ Dm) hDmF (nF * 2^wy ≤ Dm) hPAB (prod FA.bs ≤ B)
  hnFB (nF ≤ B)`; and `hSM : lim.space ≤ M`, `hMW : (M:ℤ) ≤ lim.word`, `hZM : sr2lnkreZb … ≤ M`.
  (Depth `d + 7 < lim.depth` is the hypothesis `hd` of `sr2lnkrePlH`, not needed here.)
* `sr2lnkre_hcall_num (H : Sr2lnkreCallNum …) (hvv : vv < numR) (hj : j < numJ) (hx : x < nT) (hc : c ≤ cap)
  (ha : a ≤ X) (hl' : l' < (FA.bs Λ t Kc ks).prod) (hk' : k' < nF)
  (htx : sr2lnkreDl … vv a PA 2 < nT) (hfx : sr2lnkreDl … vv a PA 3 < nF) :
  Sr2lnkreRxNum … (dl := sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA) … ∧ Sr2lnkreMemNum …`
  (`a = pool j`, `wd dg` arbitrary). Then `Sr2lnkreRxNum.toN (hflag hword hcap hBZ)` : `Sr2lnkreRxN` and
  `Sr2lnkreMemNum.toN hRsT0 hRsT1 hT0 hT1 : Sr2lnkreMemN`. Semantic facts E5a must supply: `l' < prod FA.bs`
  (tag word), `k' < nF`, `dl 2 < nT`, `dl 3 < nF`, `a ≤ X`, `hBZ`, `hcap`, `hflag`, `hword`, the `Rs`/`hT0/hT1` cells.
* `sr2lnkreWE0_le : y ∈ sr2lnkreWE0 L nc → y ≤ sr2lnkreWm L nc` (and `WE1`): use `we0 = we1 = sr2lnkreWm L nc`.
* `sr2lnkreCallNum_of_need (hs : 7 ≤ s) (hk : K0 ≤ k) (hS : sr2lnkreZs … ≤ N ^ K0)
  (hOk : (sr2bd2Need s k [N, numR, numI, numJ, 2 ^ w]).Ok lim fr dp) : sr2lnkreZb … ≤ lim.space ∧ (lim.space:ℤ) ≤ lim.word`
  (take `M := lim.space`; `hSM` trivial, `hMW` from the second conjunct).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The sum of all the atoms (the quantities themselves). -/
def sr2lnkreZs (WM0 WM1 WE0 WE1 HY FTl OTl : List ℕ) (FV FA FT FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (ks : ℕ → ℕ) (t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv w cap PA : ℕ) :
    ℕ :=
  nT + nF + nB + Kc + Λ.G + X + numR + numJ + nPv + cap + w + B + pO + Wn + Dm + Wm + J + PA +
    t + t * Λ.G + wm + 2 ^ wm + wmV + 2 ^ wmV + wf + 2 ^ wf + wm0 + 2 ^ wm0 + wm1 + 2 ^ wm1 + we0 + 2 ^ we0 +
    we1 + 2 ^ we1 + wy + 2 ^ wy + 2 ^ Wn + 3 * nB * Wn + 2 ^ (3 * nB * Wn) + nB * (nT + nF) + B * B * B +
    WM0.length + WM1.length + WE0.length + WE1.length + HY.length + FTl.length + OTl.length +
    FV.wl.length + FA.wl.length + FT.wl.length + FF.wl.length +
    (FV.bs Λ t Kc ks).prod + (FA.bs Λ t Kc ks).prod + (FT.bs Λ t Kc ks).prod + (FF.bs Λ t Kc ks).prod

/-- **The sum bound**: `128 ·` the sum of all the atoms. -/
def sr2lnkreZb (WM0 WM1 WE0 WE1 HY FTl OTl : List ℕ) (FV FA FT FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (ks : ℕ → ℕ) (t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv w cap PA : ℕ) :
    ℕ :=
  128 * sr2lnkreZs WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv w cap PA

/-- **The per-call numeric bundle** (uniform in the call `(v, j, x, c)`). -/
structure Sr2lnkreCallNum (lim : Limits) (Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl : List ℕ)
    (FV FA FT FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ)
    (mo C P t Kc FR nT nF nB M DW TT pO B Wn : ℕ)
    (J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv REC SIDE EX w cap PB D PA : ℕ)
    (TF TA TV : ℕ) : Prop where
  -- pass-through
  hDF : 7 + sr2lnkrexDep (sr2lnkrtEdFlE mo Tab Meta FV FA FT Λ FTl OTl) ≤ D
  hDA : 7 + sr2lnkrexDep sr2lnkrtEdRxAE ≤ D
  hDV : 7 + sr2lnkrexDep (sr2lnkrtEdVE mo Wn Λ.G Tab Meta FV FA FT Λ FTl OTl
          (sr2lnkrtEdRv2Df (sr2lnkrtEdBdET' Tab Meta WM0 WM1 WE0 WE1 HY FT FF Λ Wn)
            (sr2lnkrtEdBdEP Tab Meta WM0 WM1 FT Λ Wn))
          (fun l lp => sr2lnkrtTuNxDbE 14 Wn l lp) (sr2lnkrtEdBdEP Tab Meta WM0 WM1 FT Λ Wn)
          (sr2lnkrtEdBdET' Tab Meta WM0 WM1 WE0 WE1 HY FT FF Λ Wn)) ≤ D
  hD7 : 7 ≤ D
  hsp : PB + D ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hcw : (cap : ℤ) ≤ lim.word
  hnw : ((12 + w : ℕ) : ℤ) ≤ lim.word
  hCo : ∀ k < 19, C + k < PB ∨ PB + D ≤ C + k
  hCR : C + 2 ≤ REC
  hCS : C + 6 ≤ lim.space
  hRS : REC + 8 * (cap + 1) ≤ SIDE
  hSX : SIDE + (cap + 1) * w ≤ EX
  hXs : EX + 4 * (cap + 1) ≤ lim.space
  hTF : sr2lnkreRxTF Tab Meta FV FA FT Λ FTl OTl t Kc ks nB X wm wmV wf Wm Dm Rm ≤ TF
  hTA : 10 * 7 + 1000 + 10 ≤ TA
  hTV : sr2lnkreRxTV Tab Meta WM0 WM1 WE0 WE1 HY FV FA FT FF Λ FTl OTl t Kc ks nB X wm wmV wf wm0 wm1 we0 we1 wy
        Wm Dm Rm Wn ≤ TV
  hTT : TT + 2 * nT ≤ lim.space
  hTTo : ∀ i < 2 * nT, TT + i < PB ∨ PB + D ≤ TT + i
  -- structural
  hlP : Λ.lP = 7
  hlt : Λ.lt = 8
  hlK : Λ.lK = 9
  Kc0 : 0 < Kc
  ksle : ∀ g < Λ.G, ks g ≤ Kc
  hG : 1 ≤ Λ.G
  hWn : 1 ≤ Wn
  hB1 : 1 ≤ B
  hnB : nB = t * Λ.G * Kc
  hkS : P + Λ.kOff + Λ.G ≤ lim.space
  hJ4 : 6 * Λ.G ≤ J
  hnkT : FT.nk = 2
  hnkV : FV.nk = 2
  hnkA : FA.nk = 5
  hnkF : FF.nk = 2
  hwlT : ∀ y ∈ FT.wl, y ≤ wm
  hwlF : ∀ y ∈ FF.wl, y ≤ wm
  hwlV : ∀ y ∈ FV.wl, y ≤ wmV
  hwlA : ∀ y ∈ FA.wl, y ≤ wmV
  hFTl : ∀ y ∈ FTl, y ≤ wf
  hOTl : ∀ y ∈ OTl, y ≤ wf
  hwm0 : ∀ y ∈ WM0, y ≤ wm0
  hwm1 : ∀ y ∈ WM1, y ≤ wm1
  hwe0 : ∀ y ∈ WE0, y ≤ we0
  hwe1 : ∀ y ∈ WE1, y ≤ we1
  hWm0 : 2 ^ wm0 ≤ Wm
  hWm1 : 2 ^ wm1 ≤ Wm
  hWe0 : 2 ^ we0 ≤ Wm
  hWe1 : 2 ^ we1 ≤ Wm
  hwY : ∀ y ∈ HY, y ≤ wy
  HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M
  hnTX : nT ≤ X + 1
  hnFX : nF ≤ X + 1
  hDmT : (FT.bs Λ t Kc ks).prod ≤ Dm
  hDmF : nF * 2 ^ wy ≤ Dm
  hPAB : (FA.bs Λ t Kc ks).prod ≤ B
  hnFB : nF ≤ B
  -- the single sum bound
  hSM : lim.space ≤ M
  hMW : (M : ℤ) ≤ lim.word
  hZM : sr2lnkreZb WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV wf wm0
    wm1 we0 we1 wy numR numJ nPv w cap PA + FR ≤ M
  hZD : sr2lnkreZb WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV wf wm0
    wm1 we0 we1 wy numR numJ nPv w cap PA + DW ≤ M

/-- **The numeric part of `Sr2lnkreRxN`** (all fields except the semantic `hflag hword hcap hBZ`). -/
structure Sr2lnkreRxNum (lim : Limits) (Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl : List ℕ)
    (FV FA FT FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ)
    (mo C P t Kc FR nT nF nB M x DW l' k' pO B Wn vv j c : ℕ) (dl : ℕ → ℕ)
    (J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR nPv REC SIDE EX w cap PB D : ℕ)
    (wd : ℕ → ℕ → ℕ) (dg : ℕ → ℕ) (TF TA TV : ℕ) : Prop where
  Bd : Sr2lnkrtEdBdH lim.word Tab Meta WM0 WM1 WE0 WE1 HY FT FF Λ t Kc ks FR nT nF nB DW Dm Wm J M X wm
        wm0 wm1 we0 we1 wy Wn x (dl 2) k' (dl 3) wd
  hlP : Λ.lP = 7
  hlt : Λ.lt = 8
  hlK : Λ.lK = 9
  kS : P + Λ.kOff + Λ.G ≤ lim.space
  Kc0 : 0 < Kc
  ksle : ∀ g < Λ.G, ks g ≤ Kc
  hnRM : numR ≤ M
  hnPM : nPv ≤ M
  hM : l' + dl 1 + sr2lnkrtEdFlR Tab Meta FV FT Λ t Kc ks nT nF nB x k' wd dg (dl 6) (dl 4) + numR +
        sr2lnkrtEdFlA Tab Meta FA FT Λ FTl OTl t Kc ks nT nF nB x k' wd dg (dl 7) (dl 5) + nPv + 1 ≤ M
  hDF : 7 + sr2lnkrexDep (sr2lnkrtEdFlE mo Tab Meta FV FA FT Λ FTl OTl) ≤ D
  hDA : 7 + sr2lnkrexDep sr2lnkrtEdRxAE ≤ D
  hRS : REC + 8 * (cap + 1) ≤ SIDE
  hSX : SIDE + (cap + 1) * w ≤ EX
  hXs : EX + 4 * (cap + 1) ≤ lim.space
  hB1 : 1 ≤ B
  hWn : 1 ≤ Wn
  hG : 1 ≤ Λ.G
  hW1 : (1 : ℤ) ≤ lim.word
  hpOM : pO + 1 ≤ M
  hMk : sr2lnkrtEdRv2KyV (if k' = dl 3 then 0 else 1) B (dl 1) l' k' (dl 3)
          (sr2lvgPack ((range (3 * nB * Wn)).filter fun p =>
            sr2lnkreBQm k' (dl 3) (sr2lnkreBEm Tab Meta WE0 WE1 HY FF Λ t Kc ks Wn nT nF nB k' dg)
              (sr2lnkreBPm Tab Meta WM0 WM1 FT Λ t Kc ks Wn nT nF nB x k' dg) p &&
            !sr2lnkreBPm Tab Meta WM0 WM1 FT Λ t Kc ks Wn nT nF nB (dl 2) (dl 3) dg p)
            (sr2lnkreBFm Wn wd)) + B + l' + k' + dl 3 + 3 * nB + Wn + 3 * nB * Wn +
        2 * sr2lvgPack ((range (3 * nB * Wn)).filter fun p =>
            sr2lnkreBQm k' (dl 3) (sr2lnkreBEm Tab Meta WE0 WE1 HY FF Λ t Kc ks Wn nT nF nB k' dg)
              (sr2lnkreBPm Tab Meta WM0 WM1 FT Λ t Kc ks Wn nT nF nB x k' dg) p &&
            !sr2lnkreBPm Tab Meta WM0 WM1 FT Λ t Kc ks Wn nT nF nB (dl 2) (dl 3) dg p)
            (sr2lnkreBFm Wn wd) + 4 ≤ M
  hMs : ∀ r < 12 + w, r + 3 * nB + Wn + 3 * nB * Wn + Kc + Λ.G + 12 ≤ M
  hMd : ∀ r < 12 + w, r + c + vv + j + Λ.G + 10 ≤ M
  hMc : 3 + 3 * nB + Wn + 3 * nB * Wn ≤ M
  hDV : 7 + sr2lnkrexDep (sr2lnkrtEdVE mo Wn Λ.G Tab Meta FV FA FT Λ FTl OTl
          (sr2lnkrtEdRv2Df (sr2lnkrtEdBdET' Tab Meta WM0 WM1 WE0 WE1 HY FT FF Λ Wn)
            (sr2lnkrtEdBdEP Tab Meta WM0 WM1 FT Λ Wn))
          (fun l lp => sr2lnkrtTuNxDbE 14 Wn l lp) (sr2lnkrtEdBdEP Tab Meta WM0 WM1 FT Λ Wn)
          (sr2lnkrtEdBdET' Tab Meta WM0 WM1 WE0 WE1 HY FT FF Λ Wn)) ≤ D
  hCo : ∀ k < 19, C + k < PB ∨ PB + D ≤ C + k
  hD7 : 7 ≤ D
  hsp : PB + D ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hcw : (cap : ℤ) ≤ lim.word
  hnw : ((12 + w : ℕ) : ℤ) ≤ lim.word
  hCR : C + 2 ≤ REC
  hCS : C + 6 ≤ lim.space
  hTF : sr2lnkreRxTF Tab Meta FV FA FT Λ FTl OTl t Kc ks nB X wm wmV wf Wm Dm Rm ≤ TF
  hTA : 10 * 7 + 1000 + 10 ≤ TA
  hTV : sr2lnkreRxTV Tab Meta WM0 WM1 WE0 WE1 HY FV FA FT FF Λ FTl OTl t Kc ks nB X wm wmV wf wm0 wm1 we0 we1 wy
        Wm Dm Rm Wn ≤ TV

/-- The numeric part plus the semantic fields is `Sr2lnkreRxN`. -/
theorem Sr2lnkreRxNum.toN {E : Type} {lim : Limits} {Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl : List ℕ}
    {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ}
    {mo C P t Kc FR nT nF nB M x DW DL TT l' k' pO B Wn vv j c : ℕ} {dl : ℕ → ℕ}
    {J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR nPv REC SIDE EX w cap PB D : ℕ}
    {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ} {rowR : E × ℕ → List ℤ} {rowS rowX : E → List ℤ} {o : Option E}
    {TF TA TV : ℕ}
    (h : Sr2lnkreRxNum lim Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks mo C P t Kc FR nT nF nB M x DW
      l' k' pO B Wn vv j c dl J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR nPv REC SIDE EX w cap PB D wd dg TF TA TV)
    (hflag : (sr2lnkrtEdXFlv l' (dl 1)
        (sr2lnkrtEdFlR Tab Meta FV FT Λ t Kc ks nT nF nB x k' wd dg (dl 6) (dl 4)) numR
        (sr2lnkrtEdFlA Tab Meta FA FT Λ FTl OTl t Kc ks nT nF nB x k' wd dg (dl 7) (dl 5)) nPv : ℤ) =
        if o.isSome then 1 else 0)
    (hword : ∀ y, o = some y → ∀ r < 12 + w,
        ((sr2lnkrtEdRv2V Λ.G r c vv j
          (sr2lnkrtEdRv2KyV (if k' = dl 3 then 0 else 1) B (dl 1) l' k' (dl 3)
            (sr2lvgPack ((range (3 * nB * Wn)).filter fun p =>
              sr2lnkreBQm k' (dl 3) (sr2lnkreBEm Tab Meta WE0 WE1 HY FF Λ t Kc ks Wn nT nF nB k' dg)
                (sr2lnkreBPm Tab Meta WM0 WM1 FT Λ t Kc ks Wn nT nF nB x k' dg) p &&
              !sr2lnkreBPm Tab Meta WM0 WM1 FT Λ t Kc ks Wn nT nF nB (dl 2) (dl 3) dg p)
              (sr2lnkreBFm Wn wd)))
          (sr2lnkrtEdFlR Tab Meta FV FT Λ t Kc ks nT nF nB x k' wd dg (dl 6) (dl 4))
          (sr2lnkrtEdFlA Tab Meta FA FT Λ FTl OTl t Kc ks nT nF nB x k' wd dg (dl 7) (dl 5))
          (if (if k' = dl 3 then 0 else 1) = 0 then 0 else pO)
          (fun g => ((range (3 * nB * Wn)).filter fun p =>
            (sr2lnkreBPm Tab Meta WM0 WM1 FT Λ t Kc ks Wn nT nF nB (dl 2) (dl 3) dg p &&
              !sr2lnkreBQm k' (dl 3) (sr2lnkreBEm Tab Meta WE0 WE1 HY FF Λ t Kc ks Wn nT nF nB k' dg)
                (sr2lnkreBPm Tab Meta WM0 WM1 FT Λ t Kc ks Wn nT nF nB x k' dg) p &&
              decide (p / Wn / 3 / Kc % Λ.G = g))).card) (fun _ => 0) : ℕ) : ℤ) =
          sr2lnkrtEdRvV rowR rowS rowX w c y r)
    (hcap : c + o.toList.length ≤ cap)
    (hBZ : ∀ a, (PB ≤ a ∧ a < PB + D) → ¬ sr2lnkrtEdRwZ REC SIDE EX w cap c a)  :
    Sr2lnkreRxN (E := E) lim Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks mo C P t Kc FR nT nF nB M
      x DW DL TT l' k' pO B Wn vv j c dl J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR nPv REC SIDE EX w cap
      PB D wd dg rowR rowS rowX o TF TA TV :=
  { Bd := h.Bd, hlP := h.hlP, hlt := h.hlt, hlK := h.hlK, kS := h.kS, Kc0 := h.Kc0, ksle := h.ksle,
    hnRM := h.hnRM, hnPM := h.hnPM, hM := h.hM, hDF := h.hDF, hflag := hflag, hDA := h.hDA, hRS := h.hRS,
    hSX := h.hSX, hXs := h.hXs, hB1 := h.hB1, hWn := h.hWn, hG := h.hG, hW1 := h.hW1, hpOM := h.hpOM,
    hMk := h.hMk, hMs := h.hMs, hMd := h.hMd, hMc := h.hMc, hDV := h.hDV, hword := hword, hcap := hcap,
    hCo := h.hCo, hD7 := h.hD7, hsp := h.hsp, hsw := h.hsw, hcw := h.hcw, hnw := h.hnw, hCR := h.hCR,
    hCS := h.hCS, hBZ := hBZ, hTF := h.hTF, hTA := h.hTA, hTV := h.hTV }

/-- **The numeric part of `Sr2lnkreMemN`** (all but the semantic `hRsT0 hRsT1 hT0 hT1`). -/
structure Sr2lnkreMemNum (lim : Limits) (PB D : ℕ) (Tab Meta WF WO HY FTl OTl : List ℕ)
    (FV FA FT FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ)
    (t Kc FR DW nT nF nB M X wm Dm Wm Rm PA TT x l' k' vv a J wmV wf : ℕ) : Prop where
  hTS : TT + 2 * x + 1 < lim.space
  hTo : ∀ k < 2, TT + 2 * x + k < PB ∨ PB + D ≤ TT + 2 * x + k
  hlM : l' ≤ M
  hkM : k' + sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 3 + 1 ≤ M
  hdlM : ∀ i < 8, sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA i ≤ M
  hRdN : ∀ ν : ℕ → ℤ,
    Sr2lnkrtEdXBk lim.space PB D ν FR DW nT nF nB
      (sr2lnkreWd Tab Meta WF WO HY FV FA FT FF Λ t Kc ks dg nT nF nB vv a) dg Wm Dm →
    Sr2lnkrtEdRdH lim.word lim.space PB D ν Tab Meta FV FA FT Λ FTl OTl t Kc ks FR DW nT nF nB
      (sr2lnkreWd Tab Meta WF WO HY FV FA FT FF Λ t Kc ks dg nT nF nB vv a) dg J Dm Wm Rm M X wm
      wmV wf x k' (sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 6)
      (sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 4) (sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 7)
      (sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 5)

/-- The numeric part plus the semantic fields is `Sr2lnkreMemN`. -/
theorem Sr2lnkreMemNum.toN {lim : Limits} {PB D : ℕ} {μ0 : ℕ → ℤ} {Rs : ℕ → Prop}
    {Tab Meta WF WO HY FTl OTl : List ℕ} {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ}
    {t Kc FR DW nT nF nB M X wm Dm Wm Rm PA TT x l' k' vv a J wmV wf : ℕ}
    (h : Sr2lnkreMemNum lim PB D Tab Meta WF WO HY FTl OTl FV FA FT FF Λ ks dg t Kc FR DW nT nF nB M X wm Dm Wm
      Rm PA TT x l' k' vv a J wmV wf)
    (hRsT0 : Rs (TT + 2 * x)) (hRsT1 : Rs (TT + 2 * x + 1)) (hT0 : μ0 (TT + 2 * x + 0) = l')
    (hT1 : μ0 (TT + 2 * x + 1) = k') :
    Sr2lnkreMemN lim PB D μ0 Rs Tab Meta WF WO HY FTl OTl FV FA FT FF Λ ks dg t Kc FR DW nT nF nB M X wm Dm Wm
      Rm PA TT x l' k' vv a J wmV wf :=
  ⟨hRsT0, hRsT1, hT0, hT1, h.hTS, h.hTo, h.hlM, h.hkM, h.hdlM, h.hRdN⟩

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
# `sr2lnkra_ed_done`: the tag fill atoms are part of the call sum (`ModSr2LayNestedKindRamEdDn15d`)

Prefix `sr2lnkre`. Agent G1. `sr2lnkreTvZ_le_Zs`: `sr2lnkreTvZ ≤ sr2lnkreZs` (with `6 G + 4 ≤ J`, `1 ≤ Wn`), so
`hZ` of `sr2lnkre_hTT` follows from `hZM : sr2lnkreZb … ≤ M` of `Sr2lnkreCallNum` (`128 * TvZ ≤ 128 * Zs`).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkreTvZ_le_Zs {WM0 WM1 WE0 WE1 HY FTl OTl : List ℕ} {FV FA FT FF : Sr2lnkrexrF}
    {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ}
    {t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv w cap PA : ℕ}
    (hJ4 : 6 * Λ.G ≤ J) (hG : 1 ≤ Λ.G) (hWn : 1 ≤ Wn) :
    sr2lnkreTvZ nT nF nB Kc Λ.G t X wm Wn FA.wl.length FT.wl.length FF.wl.length HY.length
      (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod (FF.bs Λ t Kc ks).prod ≤
    sr2lnkreZs WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV wf
      wm0 wm1 we0 we1 wy numR numJ nPv w cap PA := by
  have q1 := Nat.two_pow_pos wm
  have q2 := Nat.two_pow_pos wmV
  have q3 := Nat.two_pow_pos wf
  have q4 := Nat.two_pow_pos wm0
  have q5 := Nat.two_pow_pos wm1
  have q6 := Nat.two_pow_pos we0
  have q7 := Nat.two_pow_pos we1
  have q8 := Nat.two_pow_pos wy
  have q9 := Nat.two_pow_pos Wn
  unfold sr2lnkreTvZ sr2lnkreZs
  generalize 3 * nB * Wn = c1 at *
  generalize t * Λ.G = c2 at *
  generalize nB * (nT + nF) = c3 at *
  generalize B * B * B = c4 at *
  generalize 2 ^ c1 = c5 at *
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
# `sr2lnkra_ed_done`: the word bounds of the staging bundle from one atom sum (`ModSr2LayNestedKindRamEdDn18k`)

Prefix `sr2lnkreDn18`. Agent EB2. `sr2lnkreDn18_svarith`: pure arithmetic. From `128 * Z' <= M` (`Z'` = the tag fill atoms `sr2lnkreTvZ` plus
`lV pV PA Wm lWF lWO`, all atoms of `sr2lnkreZs`) and `cwW : pV + 2^wm * pA <= Wm` it gives every word bound that `sr2lnkrfd_SvH'` and
`sr2lnkrfd_W5B'` (FrDoneN2e) ask for (`WTx WTg WPV WLd WFx BV BA BcF BcO GM bd hb hb3 PAM XM`), with `nk = 2 / 5` substituted.
`sr2lnkreDn18_Z'_le_Zs`: `Z' <= sr2lnkreZs`.
-/

namespace APSPResearch.Modular.SharedRows

def sr2lnkreDn18Zp (nT nF nB Kc G t X wm Wn lA lT lF lH pA pT pF lV pV PA Wm lWF lWO : ℕ) : ℕ :=
  sr2lnkreTvZ nT nF nB Kc G t X wm Wn lA lT lF lH pA pT pF + lV + pV + PA + Wm + lWF + lWO

set_option maxHeartbeats 4000000 in
theorem sr2lnkreDn18_Zp_le_Zs {WM0 WM1 WE0 WE1 HY FTl OTl : List ℕ} {FV FA FT FF : Sr2lnkrexrF}
    {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ}
    {t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv w cap PA : ℕ}
    (hJ4 : 6 * Λ.G ≤ J) (hG : 1 ≤ Λ.G) (hWn : 1 ≤ Wn) :
    sr2lnkreDn18Zp nT nF nB Kc Λ.G t X wm Wn FA.wl.length FT.wl.length FF.wl.length HY.length
      (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod (FF.bs Λ t Kc ks).prod FV.wl.length
      (FV.bs Λ t Kc ks).prod PA Wm WM0.length WM1.length ≤
    sr2lnkreZs WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV wf
      wm0 wm1 we0 we1 wy numR numJ nPv w cap PA := by
  have q1 := Nat.two_pow_pos wm
  have q2 := Nat.two_pow_pos wmV
  have q3 := Nat.two_pow_pos wf
  have q4 := Nat.two_pow_pos wm0
  have q5 := Nat.two_pow_pos wm1
  have q6 := Nat.two_pow_pos we0
  have q7 := Nat.two_pow_pos we1
  have q8 := Nat.two_pow_pos wy
  have q9 := Nat.two_pow_pos Wn
  unfold sr2lnkreDn18Zp sr2lnkreTvZ sr2lnkreZs
  generalize 3 * nB * Wn = c1 at *
  generalize t * Λ.G = c2 at *
  generalize nB * (nT + nF) = c3 at *
  generalize B * B * B = c4 at *
  generalize 2 ^ c1 = c5 at *
  omega

set_option maxHeartbeats 4000000 in
theorem sr2lnkreDn18_svarith {t Kc G nB nT nF X wm Wn lA lT lF lH lV pA pT pF pV PA Wm lWF lWO M : ℕ}
    (hnB : t * G * Kc = nB) (hWn : 1 ≤ Wn) (hG : 1 ≤ G) (cwW : pV + 2 ^ wm * pA ≤ Wm)
    (hZ : 128 * sr2lnkreDn18Zp nT nF nB Kc G t X wm Wn lA lT lF lH pA pT pF lV pV PA Wm lWF lWO ≤ M) :
    16 * (sr2lnkrtEdStM (t * G * Kc * 5) (t * G * Kc * 2) Kc G t lA lT wm pA pT X + lH) ≤ M ∧
    16 * sr2lnkrtEdStM (t * G * Kc * 5) 0 Kc G t lA 0 wm pA 0 X ≤ M ∧
    sr2lnkrexrB (t * G * Kc * 2) Kc G 2 lV wm + t * G * Kc * 2 + t * G * Kc + t * G + t + pV ≤ M ∧
    16 * (X + pV + PA + 2) ≤ M ∧
    16 * (sr2lnkrtEdStM (t * G * Kc * 5) (t * G * Kc * 2) Kc G t lA lF wm pA pF X + lH) ≤ M ∧
    sr2lnkrtEdDwB (t * G * Kc * 2) Kc G 2 lV wm t pV X ≤ M ∧
    sr2lnkrtEdDwB (t * G * Kc * 5) Kc G 5 lA wm t pA X ≤ M ∧
    pV + 2 ^ wm * pA + 2 ^ wm + wm + lWF + G + 2 ≤ M ∧
    pV + 2 ^ wm * pA + 2 ^ wm + wm + lWO + G + 2 ≤ M ∧
    t + Kc + nT + nF + nB ≤ M ∧ nT + nF + 2 * nB ≤ M ∧ 3 * nB + 8 ≤ M ∧ PA ≤ M ∧ X ≤ M ∧
    6 * G + 6 + (39 + G) ≤ M := by
  have q1 := Nat.two_pow_pos wm
  have q2 := Nat.two_pow_pos (3 * nB * Wn)
  have q3 : 3 * nB ≤ 3 * nB * Wn := by nlinarith
  have q4 : 3 * nB * Wn < 2 ^ (3 * nB * Wn) := Nat.lt_two_pow_self
  unfold sr2lnkreDn18Zp sr2lnkreTvZ at hZ
  unfold sr2lnkrtEdStM sr2lnkrtEdDwB sr2lnkrexrB
  rw [hnB]
  have e1 : 2 ^ wm * pA ≤ Wm := le_trans (Nat.le_add_left _ _) cwW
  generalize 2 ^ wm * pA = u at *
  generalize 2 ^ wm = a at *
  generalize 2 ^ (3 * nB * Wn) = b at *
  generalize 3 * nB * Wn = c at *
  generalize t * G = d at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wEdges package: helper facts of the per-call numerics (`ModSr2LayNestedKindRamEdDn14b`)

Prefix `sr2lnkre`. Digit / encoding bounds and the donor scalars `dl i` (`sr2lnkreDl`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lnkre_digit_le_self (bs : List ℕ) (v j : ℕ) : incSplitDigit bs v j ≤ v := by
  unfold incSplitDigit
  exact le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)

theorem sr2lnkre_encS_mod_lt (bs : List ℕ) (hp : ∀ i, 1 ≤ bs.getD i 1) (h : ℕ → ℕ) :
    sr2itEncS bs (fun i => h i % bs.getD i 1) < bs.prod :=
  sr2itEncS_lt bs _ fun j _ => Nat.mod_lt _ (hp j)

theorem sr2lnkre_getD_le {l : List ℕ} {y : ℕ} (h : ∀ z ∈ l, z ≤ y) (i : ℕ) : l.getD i 0 ≤ y := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => simp
  | some z => simpa using h z (List.mem_of_getElem? hi)

theorem sr2lnkre_int_le {M : ℕ} {W : ℤ} (hM : (M : ℤ) ≤ W) {n : ℕ} (h : n ≤ M) : (n : ℤ) ≤ W :=
  le_trans (by exact_mod_cast h) hM

section Dl

variable (FV FA FT FF : Sr2lnkrexrF) (HY : List ℕ) (Λ : Sr2lnkrexrL) (t Kc : ℕ) (ks : ℕ → ℕ)
  (vv a PA : ℕ)

theorem sr2lnkreDl_0 : sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 0 = a := by
  simp [sr2lnkreDl, sr2lnkrtEdSvS]

theorem sr2lnkreDl_1 : sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 1 < (FA.bs Λ t Kc ks).prod := by
  have : sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 1 = sr2lnkrtEdSvTg FA Λ t Kc ks a := by
    simp [sr2lnkreDl, sr2lnkrtEdSvS]
  rw [this]
  exact sr2lnkre_encS_mod_lt (FA.bs Λ t Kc ks)
    (fun i => Sr2lnkrexG.sr2lnkrexr_bs_pos (F := FA) (Λ := Λ) t Kc ks i)
    (fun i => if i % 5 < 2 then incSplitDigit (FA.bs Λ t Kc ks) a i else 0)

theorem sr2lnkreDl_4 : sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 4 = vv / (FV.bs Λ t Kc ks).prod := by
  simp [sr2lnkreDl, sr2lnkrtEdSvS]

theorem sr2lnkreDl_5 : sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 5 = a / PA := by
  simp [sr2lnkreDl, sr2lnkrtEdSvS]

theorem sr2lnkreDl_6 : sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 6 = (FV.bs Λ t Kc ks).prod := by
  simp [sr2lnkreDl, sr2lnkrtEdSvS]

theorem sr2lnkreDl_7 : sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 7 = PA := by
  simp [sr2lnkreDl, sr2lnkrtEdSvS]

end Dl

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
# Nested kind RAM, wEdges package: the builder / read numerics from the sum bound (`ModSr2LayNestedKindRamEdDn14c`)

Prefix `sr2lnkre`. `sr2lnkre_BdH_num`: `Sr2lnkrtEdBdH` from `Sr2lnkreCallNum`; `sr2lnkre_RdH_num`: `Sr2lnkrtEdRdH`.
Every inequality is `omega` from the single unfolded bound `128 * (atoms) ≤ M` (`clear * -` pattern).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Num

variable {lim : Limits} {Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl : List ℕ}
    {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ}
    {mo C P t Kc FR nT nF nB M DW TT pO B Wn : ℕ}
    {J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv REC SIDE EX w cap PB D PA : ℕ}
    {TF TA TV : ℕ}
    (H : Sr2lnkreCallNum lim Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks mo C P t Kc FR nT nF nB M DW TT
      pO B Wn J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv REC SIDE EX w cap PB D PA TF TA TV)

include H in
theorem sr2lnkre_Zb_unfold :
    128 * (nT + nF + nB + Kc + Λ.G + X + numR + numJ + nPv + cap + w + B + pO + Wn + Dm + Wm + J + PA +
    t + t * Λ.G + wm + 2 ^ wm + wmV + 2 ^ wmV + wf + 2 ^ wf + wm0 + 2 ^ wm0 + wm1 + 2 ^ wm1 + we0 + 2 ^ we0 +
    we1 + 2 ^ we1 + wy + 2 ^ wy + 2 ^ Wn + 3 * nB * Wn + 2 ^ (3 * nB * Wn) + nB * (nT + nF) + B * B * B +
    WM0.length + WM1.length + WE0.length + WE1.length + HY.length + FTl.length + OTl.length +
    FV.wl.length + FA.wl.length + FT.wl.length + FF.wl.length +
    (FV.bs Λ t Kc ks).prod + (FA.bs Λ t Kc ks).prod + (FT.bs Λ t Kc ks).prod + (FF.bs Λ t Kc ks).prod) + FR ≤ M :=
  H.hZM

include H in
theorem sr2lnkre_ZbD_unfold :
    128 * (nT + nF + nB + Kc + Λ.G + X + numR + numJ + nPv + cap + w + B + pO + Wn + Dm + Wm + J + PA +
    t + t * Λ.G + wm + 2 ^ wm + wmV + 2 ^ wmV + wf + 2 ^ wf + wm0 + 2 ^ wm0 + wm1 + 2 ^ wm1 + we0 + 2 ^ we0 +
    we1 + 2 ^ we1 + wy + 2 ^ wy + 2 ^ Wn + 3 * nB * Wn + 2 ^ (3 * nB * Wn) + nB * (nT + nF) + B * B * B +
    WM0.length + WM1.length + WE0.length + WE1.length + HY.length + FTl.length + OTl.length +
    FV.wl.length + FA.wl.length + FT.wl.length + FF.wl.length +
    (FV.bs Λ t Kc ks).prod + (FA.bs Λ t Kc ks).prod + (FT.bs Λ t Kc ks).prod + (FF.bs Λ t Kc ks).prod) + DW ≤ M :=
  H.hZD

include H in
set_option maxHeartbeats 8000000 in
/-- **The builder numerics.** -/
theorem sr2lnkre_BdH_num {x k' tx κ0 : ℕ} {wd : ℕ → ℕ → ℕ}
    (hx : x < nT) (hk' : k' < nF) (htx : tx < nT) (hκ : κ0 < nF) :
    Sr2lnkrtEdBdH lim.word Tab Meta WM0 WM1 WE0 WE1 HY FT FF Λ t Kc ks FR nT nF nB DW Dm Wm J M X wm wm0 wm1 we0
      we1 wy Wn x tx k' κ0 wd := by
  have hZ := sr2lnkre_Zb_unfold H
  have hZD := sr2lnkre_ZbD_unfold H
  have q1 := Nat.two_pow_pos wm
  have q2 := Nat.two_pow_pos wmV
  have q3 := Nat.two_pow_pos wf
  have q4 := Nat.two_pow_pos wm0
  have q5 := Nat.two_pow_pos wm1
  have q6 := Nat.two_pow_pos we0
  have q7 := Nat.two_pow_pos we1
  have q8 := Nat.two_pow_pos wy
  have q9 := Nat.two_pow_pos Wn
  have q10 := Nat.two_pow_pos (3 * nB * Wn)
  have hW : ∀ n : ℕ, n ≤ M → (n : ℤ) ≤ lim.word := fun n h => sr2lnkre_int_le H.hMW h
  have e0 : t * Λ.G * Kc = nB := H.hnB.symm
  have hnX := H.hnTX
  have hfX := H.hnFX
  have hDm := H.hDmF
  have hpos : ∀ F : Sr2lnkrexrF, ∀ i, 1 ≤ (F.bs Λ t Kc ks).getD i 1 := fun F i =>
    Sr2lnkrexG.sr2lnkrexr_bs_pos (F := F) (Λ := Λ) t Kc ks i
  refine
    { hG := H.hG, hWn := H.hWn, hnkE := H.hnkF, hκ0 := hκ, htxT := htx, htxX := by omega, htxM := by omega,
      hxM := by omega, hkX := by omega, hkM := by omega, hJ4 := H.hJ4, hwlE := H.hwlF, hWDE := ?_,
      hdDl := fun j => (sr2lnkre_digit_le_prod (hpos FT) tx j).trans H.hDmT, hdDe := ?_,
      hwm0 := H.hwm0, hwm1 := H.hwm1, hWm0 := H.hWm0, hWm1 := H.hWm1, hwe0 := H.hwe0, hwe1 := H.hwe1,
      hWe0 := H.hWe0, hWe1 := H.hWe1, hwY := H.hwY, hY2 := by omega, hYl := by omega, hgM := by omega,
      hDm := by omega, hM0 := by omega, hM1 := by omega, hE0 := by omega, hE1 := by omega, hV := by omega,
      hmM := by omega, hMd := by omega }
  · apply hW
    simp only [sr2lnkrexrB, H.hnkF, e0]
    omega
  · intro j g
    have h1 : incSplitDigit (FF.bs Λ t Kc ks) k' j ≤ nF := (sr2lnkre_digit_le_self _ _ _).trans hk'.le
    have h2 : 2 ^ HY.getD (g * 2 + 1) 0 ≤ 2 ^ wy :=
      Nat.pow_le_pow_right (by norm_num) (sr2lnkre_getD_le H.hwY _)
    exact (Nat.mul_le_mul h1 h2).trans hDm

include H in
set_option maxHeartbeats 8000000 in
/-- **The read numerics** (`Sr2lnkrtEdRdH`) at the call `(vv, a, x, κ)`. -/
theorem sr2lnkre_RdH_num {S PB' D' : ℕ} {ν : ℕ → ℤ} {x κ vv a : ℕ} {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ}
    (hB : Sr2lnkrtEdXBk S PB' D' ν FR DW nT nF nB wd dg Wm Dm) (hS : S ≤ M)
    (hx : x < nT) (hκ : κ < nF) (hvv : vv < numR) (ha : a ≤ X) :
    Sr2lnkrtEdRdH lim.word S PB' D' ν Tab Meta FV FA FT Λ FTl OTl t Kc ks FR DW nT nF nB wd dg J Dm Wm Rm M X wm
      wmV wf x κ (FV.bs Λ t Kc ks).prod (vv / (FV.bs Λ t Kc ks).prod) PA (a / PA) := by
  have hZ := sr2lnkre_Zb_unfold H
  have hZD := sr2lnkre_ZbD_unfold H
  have q1 := Nat.two_pow_pos wm
  have q2 := Nat.two_pow_pos wmV
  have q3 := Nat.two_pow_pos wf
  have q4 := Nat.two_pow_pos wm0
  have q5 := Nat.two_pow_pos wm1
  have q6 := Nat.two_pow_pos we0
  have q7 := Nat.two_pow_pos we1
  have q8 := Nat.two_pow_pos wy
  have q9 := Nat.two_pow_pos Wn
  have q10 := Nat.two_pow_pos (3 * nB * Wn)
  have hW : ∀ n : ℕ, n ≤ M → (n : ℤ) ≤ lim.word := fun n h => sr2lnkre_int_le H.hMW h
  have e0 : t * Λ.G * Kc = nB := H.hnB.symm
  have hnX := H.hnTX
  have hq3 : 3 * nB ≤ 3 * nB * Wn := Nat.le_mul_of_pos_right _ H.hWn
  have hJ4 := H.hJ4
  have hpos : ∀ F : Sr2lnkrexrF, ∀ i, 1 ≤ (F.bs Λ t Kc ks).getD i 1 := fun F i =>
    Sr2lnkrexG.sr2lnkrexr_bs_pos (F := F) (Λ := Λ) t Kc ks i
  have h1 : (FV.bs Λ t Kc ks).prod * (vv / (FV.bs Λ t Kc ks).prod) ≤ vv := Nat.mul_div_le _ _
  have h2 : vv / (FV.bs Λ t Kc ks).prod ≤ vv := Nat.div_le_self _ _
  have h3 : PA * (a / PA) ≤ a := Nat.mul_div_le _ _
  have h4 : a / PA ≤ a := Nat.div_le_self _ _
  refine
    { HT := H.HT, MW := H.hMW, SM := hS.trans le_rfl, B := hB, hnB := H.hnB, hJ := by omega, hx := hx, hκ := hκ,
      hFT := H.hnkT, hFV := H.hnkV, hFA := H.hnkA, hxX := by omega, hwl := H.hwlT, hWD := ?_,
      hdD := fun j => (sr2lnkre_digit_le_prod (hpos FT) x j).trans H.hDmT, hwlV := H.hwlV, hWV := ?_, hW16V := ?_,
      hPMR := by omega, hVR := by omega, hFTl := H.hFTl, hOTl := H.hOTl, hwf := by omega, hwlA := H.hwlA,
      hWA := ?_, hW16A := ?_, hPMA := by omega, hVA := by omega }
  · apply hW
    simp only [sr2lnkrexrB, H.hnkT, e0]
    omega
  · apply hW
    simp only [sr2lnkrexrB, H.hnkV, e0]
    omega
  · apply hW
    omega
  · apply hW
    simp only [sr2lnkrexrB, H.hnkA, e0]
    omega
  · apply hW
    omega

end Num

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
# Nested kind RAM, wEdges package: the per-call numerics (`ModSr2LayNestedKindRamEdDn14d`)

Prefix `sr2lnkre`. **`sr2lnkre_hcall_num`**: `Sr2lnkreCallNum` gives the numeric part of `Sr2lnkreRxN` and of
`Sr2lnkreMemN` at every call.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lnkre_pack_le (S : Finset ℕ) (f : ℕ → Bool) {m : ℕ} (hS : S.card ≤ m) :
    sr2lvgPack S f ≤ 2 ^ m :=
  ((sr2lvg_pack_lt S f).trans_le (Nat.pow_le_pow_right (by norm_num) hS)).le

theorem sr2lnkre_kyv_le {bb B l l' k' k z P : ℕ} (hB : 1 ≤ B) (hbb : bb ≤ 1) (hl : l ≤ B) (hl' : l' ≤ B)
    (hk' : k' ≤ B) (hz : z ≤ P) :
    sr2lnkrtEdRv2KyV bb B l l' k' k z ≤ 3 * (B * B * B) + P := by
  unfold sr2lnkrtEdRv2KyV
  have hm : (if k' = k then l' else k') ≤ B := by split_ifs <;> assumption
  have h1 : bb * B + l ≤ 2 * B := by nlinarith
  have h2 : (bb * B + l) * B + (if k' = k then l' else k') ≤ 2 * (B * B) + B := by
    nlinarith [Nat.mul_le_mul_right B h1]
  have h3 := Nat.mul_le_mul_right B h2
  have h4 : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ hB
  nlinarith

section Num

variable {lim : Limits} {Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl : List ℕ}
    {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ}
    {mo C P t Kc FR nT nF nB M DW TT pO B Wn : ℕ}
    {J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv REC SIDE EX w cap PB D PA : ℕ}
    {TF TA TV : ℕ}
    (H : Sr2lnkreCallNum lim Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks mo C P t Kc FR nT nF nB M DW TT
      pO B Wn J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv REC SIDE EX w cap PB D PA TF TA TV)

include H in
set_option maxHeartbeats 16000000 in
/-- **The numeric part of one receiver call** (`Sr2lnkreRxN` without `hflag hword hcap hBZ`). -/
theorem sr2lnkre_rx_num {x l' k' vv j c a : ℕ} {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ}
    (hvv : vv < numR) (hj : j < numJ) (hx : x < nT) (hc : c ≤ cap) (ha : a ≤ X)
    (hl' : l' < (FA.bs Λ t Kc ks).prod) (hk' : k' < nF)
    (htx : sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 2 < nT)
    (hfx : sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 3 < nF) :
    Sr2lnkreRxNum lim Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks mo C P t Kc FR nT nF nB M x DW l' k' pO B
      Wn vv j c (sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA) J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR nPv
      REC SIDE EX w cap PB D wd dg TF TA TV := by
  have hZ := sr2lnkre_Zb_unfold H
  have hZD := sr2lnkre_ZbD_unfold H
  have q1 := Nat.two_pow_pos wm
  have q2 := Nat.two_pow_pos wmV
  have q3 := Nat.two_pow_pos wf
  have q4 := Nat.two_pow_pos wm0
  have q5 := Nat.two_pow_pos wm1
  have q6 := Nat.two_pow_pos we0
  have q7 := Nat.two_pow_pos we1
  have q8 := Nat.two_pow_pos wy
  have q9 := Nat.two_pow_pos Wn
  have q10 := Nat.two_pow_pos (3 * nB * Wn)
  have hBd := sr2lnkre_BdH_num H (wd := wd) hx hk' htx hfx
  have d1 := sr2lnkreDl_1 FV FA FT FF HY Λ t Kc ks vv a PA
  have d4 := sr2lnkreDl_4 FV FA FT FF HY Λ t Kc ks vv a PA
  have d6 := sr2lnkreDl_6 FV FA FT FF HY Λ t Kc ks vv a PA
  have h1 : (FV.bs Λ t Kc ks).prod * (vv / (FV.bs Λ t Kc ks).prod) ≤ vv := Nat.mul_div_le _ _
  have h3 : PA * (a / PA) ≤ a := Nat.mul_div_le _ _
  have hpos : ∀ F : Sr2lnkrexrF, ∀ i, 1 ≤ (F.bs Λ t Kc ks).getD i 1 := fun F i =>
    Sr2lnkrexG.sr2lnkrexr_bs_pos (F := F) (Λ := Λ) t Kc ks i
  have hFlR : sr2lnkrtEdFlR Tab Meta FV FT Λ t Kc ks nT nF nB x k' wd dg
      (sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 6) (sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 4) ≤
      (FV.bs Λ t Kc ks).prod + vv := by
    unfold sr2lnkrtEdFlR
    have := sr2lnkre_encS_mod_lt (FV.bs Λ t Kc ks) (hpos FV) (fun i =>
      sr2lnkrtEdXRV Tab Meta (FT.bs Λ t Kc ks) Λ.G Kc nT nF nB x k' wd dg i)
    rw [sr2lnkreDl_6, sr2lnkreDl_4]
    omega
  have hFlA : sr2lnkrtEdFlA Tab Meta FA FT Λ FTl OTl t Kc ks nT nF nB x k' wd dg
      (sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 7) (sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 5) ≤
      (FA.bs Λ t Kc ks).prod + a := by
    unfold sr2lnkrtEdFlA
    have := sr2lnkre_encS_mod_lt (FA.bs Λ t Kc ks) (hpos FA) (fun i =>
      sr2lnkrtEdXAV Tab Meta (FT.bs Λ t Kc ks) FTl OTl Λ.G Kc nT nF nB x k' wd dg i)
    rw [sr2lnkreDl_7, sr2lnkreDl_5]
    omega
  -- the key word
  have hPAB := H.hPAB
  have hnFB := H.hnFB
  have hB1 := H.hB1
  have hcard : ((range (3 * nB * Wn)).filter fun p =>
      sr2lnkreBQm k' (sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 3)
        (sr2lnkreBEm Tab Meta WE0 WE1 HY FF Λ t Kc ks Wn nT nF nB k' dg)
        (sr2lnkreBPm Tab Meta WM0 WM1 FT Λ t Kc ks Wn nT nF nB x k' dg) p &&
      !sr2lnkreBPm Tab Meta WM0 WM1 FT Λ t Kc ks Wn nT nF nB (sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 2)
        (sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 3) dg p).card ≤ 3 * nB * Wn :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hpk := sr2lnkre_pack_le _ (sr2lnkreBFm Wn wd) hcard
  have hky := sr2lnkre_kyv_le (bb := if k' = sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 3 then 0 else 1)
    (B := B) (l := sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 1) (l' := l') (k' := k')
    (k := sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 3) hB1 (by split_ifs <;> omega) (by omega) (by omega)
    (by omega) hpk
  refine
    { Bd := hBd, hlP := H.hlP, hlt := H.hlt, hlK := H.hlK, kS := H.hkS, Kc0 := H.Kc0, ksle := H.ksle,
      hnRM := by omega, hnPM := by omega, hM := by omega, hDF := H.hDF, hDA := H.hDA, hRS := H.hRS,
      hSX := H.hSX, hXs := H.hXs, hB1 := H.hB1, hWn := H.hWn, hG := H.hG, hW1 := ?_, hpOM := by omega,
      hMk := by omega, hMs := fun r hr => by omega, hMd := fun r hr => by omega, hMc := by omega,
      hDV := H.hDV, hCo := H.hCo, hD7 := H.hD7, hsp := H.hsp, hsw := H.hsw, hcw := H.hcw, hnw := H.hnw,
      hCR := H.hCR, hCS := H.hCS, hTF := H.hTF, hTA := H.hTA, hTV := H.hTV }
  have := H.hsp; have := H.hsw; have := H.hD7
  omega

include H in
set_option maxHeartbeats 16000000 in
/-- **The numeric part of the per-call memory facts** (`Sr2lnkreMemN` without `hRsT0 hRsT1 hT0 hT1`). -/
theorem sr2lnkre_mem_num {WF WO : List ℕ} {dg : ℕ → ℕ} {x l' k' vv j a : ℕ}
    (hvv : vv < numR) (hj : j < numJ) (hx : x < nT) (ha : a ≤ X)
    (hl' : l' < (FA.bs Λ t Kc ks).prod) (hk' : k' < nF)
    (htx : sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 2 < nT)
    (hfx : sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 3 < nF) :
    Sr2lnkreMemNum lim PB D Tab Meta WF WO HY FTl OTl FV FA FT FF Λ ks dg t Kc FR DW nT nF nB M X wm Dm Wm Rm PA TT
      x l' k' vv a J wmV wf := by
  have hZ := sr2lnkre_Zb_unfold H
  have hZD := sr2lnkre_ZbD_unfold H
  have q1 := Nat.two_pow_pos wm
  have q2 := Nat.two_pow_pos wmV
  have q3 := Nat.two_pow_pos wf
  have q4 := Nat.two_pow_pos wm0
  have q5 := Nat.two_pow_pos wm1
  have q6 := Nat.two_pow_pos we0
  have q7 := Nat.two_pow_pos we1
  have q8 := Nat.two_pow_pos wy
  have q9 := Nat.two_pow_pos Wn
  have q10 := Nat.two_pow_pos (3 * nB * Wn)
  have d0 := sr2lnkreDl_0 FV FA FT FF HY Λ t Kc ks vv a PA
  have d1 := sr2lnkreDl_1 FV FA FT FF HY Λ t Kc ks vv a PA
  have d4 := sr2lnkreDl_4 FV FA FT FF HY Λ t Kc ks vv a PA
  have d5 := sr2lnkreDl_5 FV FA FT FF HY Λ t Kc ks vv a PA
  have d6 := sr2lnkreDl_6 FV FA FT FF HY Λ t Kc ks vv a PA
  have d7 := sr2lnkreDl_7 FV FA FT FF HY Λ t Kc ks vv a PA
  have h1 : vv / (FV.bs Λ t Kc ks).prod ≤ vv := Nat.div_le_self _ _
  have h2 : a / PA ≤ a := Nat.div_le_self _ _
  have hTT := H.hTT
  refine
    { hTS := by omega
      hTo := fun k hk => H.hTTo (2 * x + k) (by omega) |>.imp (fun h => by omega) (fun h => by omega)
      hlM := by omega, hkM := by omega
      hdlM := fun i hi => ?_
      hRdN := fun ν hB => ?_ }
  · interval_cases i <;> omega
  · have := sr2lnkre_RdH_num H hB H.hSM hx hk' hvv ha
    rw [sr2lnkreDl_6, sr2lnkreDl_4, sr2lnkreDl_7, sr2lnkreDl_5]
    exact this

include H in
/-- **`hcall` numerics**: the numeric parts of `Sr2lnkreRxN` and `Sr2lnkreMemN` at every call. -/
theorem sr2lnkre_hcall_num {WF WO : List ℕ} {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ} {x l' k' vv j c a : ℕ}
    (hvv : vv < numR) (hj : j < numJ) (hx : x < nT) (hc : c ≤ cap) (ha : a ≤ X)
    (hl' : l' < (FA.bs Λ t Kc ks).prod) (hk' : k' < nF)
    (htx : sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 2 < nT)
    (hfx : sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA 3 < nF) :
    Sr2lnkreRxNum lim Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks mo C P t Kc FR nT nF nB M x DW l' k' pO B
      Wn vv j c (sr2lnkreDl FV FA FT FF HY Λ t Kc ks vv a PA) J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR nPv
      REC SIDE EX w cap PB D wd dg TF TA TV ∧
    Sr2lnkreMemNum lim PB D Tab Meta WF WO HY FTl OTl FV FA FT FF Λ ks dg t Kc FR DW nT nF nB M X wm Dm Wm Rm PA TT
      x l' k' vv a J wmV wf :=
  ⟨sr2lnkre_rx_num H hvv hj hx hc ha hl' hk' htx hfx, sr2lnkre_mem_num H hvv hj hx ha hl' hk' htx hfx⟩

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
# Nested kind RAM, wEdges package: the envelope width bounds (`ModSr2LayNestedKindRamEdDn14e`)

Prefix `sr2lnkre`. `sr2lnkreWE0_le` / `sr2lnkreWE1_le`: every entry of `sr2lnkreWE0` / `sr2lnkreWE1` is
`≤ sr2lnkreWm` (`fS = b + f ≥ b`, `oS = oi + of ≥ oi`), so `we0 = we1 = sr2lnkreWm` works.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable (L : Sr2LaySpec) (nc : ℕ)

private theorem sr2lnkre_Wm_ge {g : ℕ} (hg : g < L.nb) :
    sr2lnksFT L nc g + sr2lnksFS L nc g + sr2lnksOT L nc g + sr2lnksOS L nc g + sr2lnksTG L nc g +
      sr2lnksCH L nc g + sr2lnksUS L nc g + sr2lnkreHi L nc g + sr2lnkreYi L nc g ≤ sr2lnkreWm L nc := by
  have h := Finset.single_le_sum (f := fun g => sr2lnksFT L nc g + sr2lnksFS L nc g +
    sr2lnksOT L nc g + sr2lnksOS L nc g + sr2lnksTG L nc g + sr2lnksCH L nc g + sr2lnksUS L nc g +
    sr2lnkreHi L nc g + sr2lnkreYi L nc g)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hg)
  unfold sr2lnkreWm
  exact h

theorem sr2lnkreWE0_le {y : ℕ} (h : y ∈ sr2lnkreWE0 L nc) : y ≤ sr2lnkreWm L nc := by
  obtain ⟨i, hi, rfl⟩ := sr2lnkre_mem_map h
  have := sr2lnkre_Wm_ge L nc hi
  unfold sr2lnksFS at this
  omega

theorem sr2lnkreWE1_le {y : ℕ} (h : y ∈ sr2lnkreWE1 L nc) : y ≤ sr2lnkreWm L nc := by
  obtain ⟨i, hi, rfl⟩ := sr2lnkre_mem_map h
  have := sr2lnkre_Wm_ge L nc hi
  unfold sr2lnksOS at this
  omega

section Need


end Need

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wEdges package: the pure bridges (`ModSr2LayNestedKindRamEdDn5`)

Prefix `sr2lnkre`. Part Dn5(c): the enumeration facts for `sr2lnkrtEdTopP_meets` at the family
`sr2lnkraFam`: nodup, set = edges of `fam.frame φ`, capacity `numR numJ nTag`.
-/

namespace APSPResearch.Modular.SharedRows

section Enum

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The tag count of the instance (`nT` of the receiver loop). -/
noncomputable abbrev sr2lnkreNT : ℕ :=
  (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es)

/-- **The enumeration facts**: the phase A list is nodup, has the edge set of the frame, and
at most `numR numJ nT` entries. -/
theorem sr2lnkre_enum {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    (φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).rad) :
    (sr2lnkrtEdPlR (sr2lnkrtEdEnEn inst)
      (sr2lnkrtEdEnRf (numR := numR) (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
        ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
        (sr2lnkrtEdEnLamOf (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
          (sr2lnkreZ hk hL nc om η N es))
        ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π))
      (sr2lnkreNT hk hL nc om η N es) numJ numR).Nodup ∧
    (sr2lnkrtEdPlR (sr2lnkrtEdEnEn inst)
      (sr2lnkrtEdEnRf (numR := numR) (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
        ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
        (sr2lnkrtEdEnLamOf (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
          (sr2lnkreZ hk hL nc om η N es))
        ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π))
      (sr2lnkreNT hk hL nc om η N es) numJ numR).toFinset =
      sr2lcEdges inst ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π)
        ((sr2lnkraFam S L hk hL nc om η N es inst π rd).frame φ) ∧
    (sr2lnkrtEdPlR (sr2lnkrtEdEnEn inst)
      (sr2lnkrtEdEnRf (numR := numR) (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
        ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
        (sr2lnkrtEdEnLamOf (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
          (sr2lnkreZ hk hL nc om η N es))
        ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π))
      (sr2lnkreNT hk hL nc om η N es) numJ numR).length ≤
      numR * numJ * sr2lnkreNT hk hL nc om η N es := by
  have hlam := sr2lnkrtEdEn_lamOf_perm (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
    (sr2lnkreZ hk hL nc om η N es)
  refine ⟨sr2lnkrtEdEn_nodup (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
      ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) inst
      ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π) hlam,
    sr2lnkrtEdEn_toFinset (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
      ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) inst
      ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π) nP hlam, ?_⟩
  have := sr2lnkrtEdTopP_len (sr2lnkrtEdEnEn inst)
    (sr2lnkrtEdEnRf (numR := numR) (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
      ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
      (sr2lnkrtEdEnLamOf (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
        (sr2lnkreZ hk hL nc om η N es))
      ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π))
    (sr2lnkreNT hk hL nc om η N es) numJ numR
  linarith [this]

/-- **The sig lengths** (`hsig` of `sr2lnkrtEdTopP_meets`, with `nb = L.nb`). -/
theorem sr2lnkre_sig_len {rad : ℕ}
    (φ : Fin ((sr2lnkreZ hk hL nc om η N es).nd (sr2lnksT L nc η N es)) → Fin rad)
    (e : Bool × ℕ × ℕ × ℕ) :
    (sr2lnkrtEdBrSig (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
      ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
      (sr2lnkreY hk hL nc om η N es φ) e).length = L.nb := by
  rw [sr2lnkrtEdBr_sig_len]
  exact sr2lnks_G L (sr2lnkpN L nc) nc η N es

end Enum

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
# Nested kind RAM, wEdges package: the edge run at the instance (`ModSr2LayNestedKindRamEdDn6a`)

Prefix `sr2lnkre`.

1. `sr2lnkrePlH` (Dn4dP): `Sr2lnkrtEdPlH lim Pg iPrep iRecv (d + 3) (d + 4) Rec Z Wr Wd en rf numR numJ nT C cap Tp Tr RdG RdD`
   for `Rec = Sr2lnkrtEdRwRec REC SIDE EX w cap rowR rowS rowX`, `Z = sr2lnkrtEdRwZ REC SIDE EX w cap`,
   `Wr = Bk` (`PB ≤ a < PB + D`), `Wd = Bk ∪ sr2lnkrtEdPqZd DW DL nB`, `en = sr2lnkrtEdEnEn inst`,
   `Tr = sr2lnkrtEdRvT (12 + w) TF TA TV`, `RdG = sr2lnkrtEdPqG Rs μ0`, `RdD v j = sr2lnkrtEdPqD Rs μ0 DW DL nB (SvV ..) v j`.
   Hypotheses: the staging bundle `Sr2lnkrtEdSvH` at `μ0`, the program indices (prep `RvQBody`, receiver `RvBody iFlag iFr`
   with flag / address / word expression procedures `sr2lnkrtEdFlE`, `sr2lnkrtEdRxAE`, `sr2lnkrtEdVE ..`), context cells
   `C .. C + 18` (`C + 1 = 12 + w`, `C+2..C+5 = REC SIDE EX w`, `C+11 = numR`, `C+12 = nPv`, `C+13 = B`, `C+16 = TT`,
   `C+17 = 3 nB + 8`, `C+18 = pO`), the read set `Rs` (cells `C .. C+18`, params, FR digits, LO, POOL), disjointness,
   layout slack `REC + 8 (cap+1) ≤ SIDE`, `SIDE + (cap+1) w ≤ EX`, `EX + 4 (cap+1) ≤ space`, depth `d + 7 < lim.depth`,
   and the per-call bundle `hcall` (`Sr2lnkreRxN` numerics/values, `Sr2lnkreMemN` tag-table cells and numeric row facts,
   for every enabled `(v, j)`, tag `x < nT`, slot `c`: `∃ l' k'`).
2. `sr2lnkre_run_meets` (below): `sr2lnkrtEdTopP_meets` at the concrete family, discharging `hcap hnd hset hB hsig hwd`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Run

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The key base of the instance: `PA * nFam * 2 ^ W3`. -/
noncomputable def sr2lnkreKB (W3 : ℕ) : ℕ :=
  (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) *
    (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es) * 2 ^ W3


/-- The receiver step of the instance (tag index `x`). -/
noncomputable abbrev sr2lnkreRf {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    (φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).rad) :
    ℕ → ℕ → ℕ → Option (Sr2lcEdge numR numJ (sr2lnkraFam S L hk hL nc om η N es inst π rd).nPv) :=
  sr2lnkrtEdEnRf (numR := numR) (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
    ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
    (sr2lnkrtEdEnLamOf (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
      (sr2lnkreZ hk hL nc om η N es))
    ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π)

/-- The sort row of the instance (`lw = kw = 0`). -/
noncomputable abbrev sr2lnkreRowR {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    (φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).rad) (B : ℕ) :
    Sr2lcEdge numR numJ (sr2lnkraFam S L hk hL nc om η N es inst π rd).nPv × ℕ → List ℤ :=
  sr2lnkrtEdSrRow (fun x => sr2lnkrtEdKey B (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η N es)
    (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
    (sr2lnkreY hk hL nc om η N es φ) ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π) x))
    (fun _ => 0) (fun _ => 0)

/-- The side row of the instance. -/
noncomputable abbrev sr2lnkreRowS {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    (φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).rad) :
    Sr2lcEdge numR numJ (sr2lnkraFam S L hk hL nc om η N es inst π rd).nPv → List ℤ :=
  sr2lnkrtEdRtSide (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
    ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
    (sr2lnkreY hk hL nc om η N es φ) ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π)
    (sr2lnkrtEdBrPop 0 (L.np - 1))
    (sr2lnkrtEdBrSig (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
      ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
      (sr2lnkreY hk hL nc om η N es φ))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **The edge run at the instance.** -/
theorem sr2lnkre_run_meets {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    (φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).rad)
    {lim : Limits} {Pg : Program}
    {p d iR iJ iD iPrep iX iRecv iTl iSort iScan iCls z iDiv iPow iLog : ℕ}
    (hp : Pg[p]? = some (sr2lnkrtEdTopPBody iR iTl (1 + L.nb)))
    (hR : Pg[iR]? = some (sr2lnkrtEdPlRBody iJ)) (hJ : Pg[iJ]? = some (sr2lnkrtEdPlJBody iD))
    (hdn : Pg[iD]? = some (sr2lnkrtEdPlDBody iPrep iX))
    (hx : Pg[iX]? = some (sr2lnkrtEdPlXBody iRecv))
    (hTl : Pg[iTl]? = some (sr2lnkrtEdTlBody iSort iScan iCls))
    (hsort : Pg[iSort]? = some APSPResearch.Frontier.h2q3sSortBody)
    (hscan : Pg[iScan]? = some (sr2lnkrtEdScProc z iDiv iPow iLog))
    (hcls : Pg[iCls]? = some (sr2lnkrtEdClProc z iDiv iPow iLog))
    (hdiv : Pg[iDiv]? = some srDivNatBody) (hpow : Pg[iPow]? = some paPow2Body)
    (hlog : Pg[iLog]? = some srLog2Body) (hz : 7 ≤ z)
    {Wr Wd : ℕ → Prop} {RdG : (ℕ → ℤ) → Prop} {RdD : ℕ → ℕ → (ℕ → ℤ) → Prop}
    {C REC SIDE EX EDG OUTC PBt GS WS Tp Tr W3 : ℕ} {μ : ℕ → ℤ}
    (H : Sr2lnkrtEdPlH lim Pg iPrep iRecv (d + 1 + 3) (d + 1 + 4)
      (Sr2lnkrtEdRwRec REC SIDE EX (1 + L.nb) (numR * numJ * sr2lnkreNT hk hL nc om η N es)
        (sr2lnkreRowR hk hL nc om η N es inst π rd φ (sr2lnkreKB hk hL nc om η N es W3))
        (sr2lnkreRowS hk hL nc om η N es inst π rd φ) (fun _ => []))
      (sr2lnkrtEdRwZ REC SIDE EX (1 + L.nb) (numR * numJ * sr2lnkreNT hk hL nc om η N es)) Wr Wd
      (sr2lnkrtEdEnEn inst) (sr2lnkreRf hk hL nc om η N es inst π rd φ) numR numJ
      (sr2lnkreNT hk hL nc om η N es) C (numR * numJ * sr2lnkreNT hk hL nc om η N es) Tp Tr RdG RdD)
    (hWd : ∀ a, Wd a → ¬ sr2lnkrtEdRwT REC SIDE EX (1 + L.nb)
      (numR * numJ * sr2lnkreNT hk hL nc om η N es) a)
    (hWr : ∀ a, Wr a → Wd a) (hWdE : ∀ a, Wd a → EDG ≤ a) (h0 : RdG μ)
    -- the key base
    (hN : (sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es) ≤ W3)
    (hstd : Std lim)
    (hBW : ((2 * (sr2lnkreKB hk hL nc om η N es W3) ^ 3 : ℕ) : ℤ) ≤ lim.word)
    (hrw : (numR : ℤ) ≤ lim.word) (hjw : (numJ : ℤ) ≤ lim.word) (hpw : ((sr2lnkraFam S L hk hL nc om η N es inst π rd).nPv : ℤ) ≤ lim.word)
    (hcw : ((numR * numJ * sr2lnkreNT hk hL nc om η N es : ℕ) : ℤ) ≤ lim.word)
    (hnw : (sr2lnkreNT hk hL nc om η N es : ℤ) ≤ lim.word)
    (hnbw : ((1 + L.nb : ℕ) : ℤ) ≤ lim.word)
    (o0 : OUTC < EDG)
    (o1 : EDG + 2 + (6 + L.nb) * (numR * numJ * sr2lnkreNT hk hL nc om η N es) ≤ PBt)
    (o2 : PBt + 16 ≤ REC)
    (o3 : REC + 8 * (numR * numJ * sr2lnkreNT hk hL nc om η N es) ≤ GS)
    (o4 : GS + (numR * numJ * sr2lnkreNT hk hL nc om η N es) ≤ WS)
    (o5 : WS + 8 * (numR * numJ * sr2lnkreNT hk hL nc om η N es) ≤ SIDE)
    (o6 : SIDE + (numR * numJ * sr2lnkreNT hk hL nc om η N es) * (1 + L.nb) ≤ EX)
    (o7 : EX ≤ lim.space)
    (hd : d + 1 + 4 < lim.depth) :
    Meets lim Pg p d [(C : ℤ), (REC : ℤ), (SIDE : ℤ), (EDG : ℤ), (OUTC : ℤ), (PBt : ℤ), (GS : ℤ),
        (WS : ℤ), (numR : ℤ), (numJ : ℤ), (sr2lnkreNT hk hL nc om η N es : ℤ)] μ
      (sr2lnkrtEdTopPT numR numJ (sr2lnkreNT hk hL nc om η N es) Tp Tr
        (numR * numJ * sr2lnkreNT hk hL nc om η N es) L.nb)
      fun res μ' => ∃ CLS END m : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧
        m ≤ numR * numJ * sr2lnkreNT hk hL nc om η N es ∧ CLS = EDG + 1 + 5 * m ∧
        END = CLS + 1 + (sr2lnktTrips (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
          ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
          (sr2lnkreY hk hL nc om η N es φ) inst
          ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π)
          ((sr2lnkraFam S L hk hL nc om η N es inst π rd).frame φ)).length * (1 + L.nb) ∧
        Sr2lcEdgesLoc μ' EDG CLS L.nb END inst ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π)
          ((sr2lnkraFam S L hk hL nc om η N es inst π rd).frame φ)
          ((sr2lnkraFam S L hk hL nc om η N es inst π rd).etup φ)
          (((sr2lnkraFam S L hk hL nc om η N es inst π rd).tups φ sr2lcξ0).map
            fun c => (c.pop, c.sig)) ∧
        ∀ a, a < EDG → a ≠ OUTC → μ' a = μ a := by
  obtain ⟨hnd, hset, hlen⟩ := sr2lnkre_enum hk hL nc om η N es inst π rd φ
  have hB : ∀ y ∈ sr2lcEdges inst ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π)
      ((sr2lnkraFam S L hk hL nc om η N es inst π rd).frame φ),
      Sr2lnkrtEdBd (sr2lnkreKB hk hL nc om η N es W3)
        (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
          ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
          (sr2lnkreY hk hL nc om η N es φ) ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π) y) :=
    fun y _ => sr2lnkre_edge_bd (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es)
      ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) _ y hN
      (sr2lnkre_PA_pos hk hL nc om η N es _) (sr2lnkre_nF_pos hk hL nc om η N es _) rfl
  have hm := sr2lnkrtEdTopP_meets (d := d) hp hR hJ hdn hx hTl hsort hscan hcls hdiv hpow hlog hz
    (fun _ => 0) (fun _ => 0) (sr2lnkrtEdBrPop 0 (L.np - 1))
    (sr2lnkrtEdBrSig (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
      ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
      (sr2lnkreY hk hL nc om η N es φ)) (fun _ => []) H hWd hWr hWdE h0 hlen hnd hset hB
    (fun e _ => sr2lnkre_sig_len hk hL nc om η N es φ e)
    (fun x _ i hi f hf => by
      refine sr2lnkre_row_bd _ (fun _ => 0) (fun _ => 0) (W := lim.word) (cap := numR * numJ * sr2lnkreNT hk hL nc om η N es)
        (fun y => ?_) (fun _ => by simpa using le_trans (Int.natCast_nonneg _) hrw)
        (fun _ => by simpa using le_trans (Int.natCast_nonneg _) hrw) ?_ hrw hjw hpw x i hi f hf
      · have := sr2lnkre_key_lt (sr2lnkre_edge_bd (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es)
          ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
          ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π) y hN
          (sr2lnkre_PA_pos hk hL nc om η N es _) (sr2lnkre_nF_pos hk hL nc om η N es _)
          (B := sr2lnkreKB hk hL nc om η N es W3) rfl)
        exact le_trans (by exact_mod_cast this.le) hBW
      · exact hcw)
    hstd o0 o1 o2 o3 o4 o5 o6 o7 hnbw hnw hjw hrw hd
  refine hm.mono le_rfl ?_
  rintro res μ' ⟨CLS, END, m, h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨CLS, END, m, h1, h2, h3, h4, h5,
    sr2lnkre_edges_bridge hk hL nc om η N es inst π rd φ h7, h8⟩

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
# Nested kind RAM, wTups: the pool bridge (`ModSr2LayNestedKindRamTuDp`)

Prefix `sr2lnkrtTuDp`. **`sr2lnkrtTuDp_A_eq`**: on staged data `wd (bIx s g c) k = nktRd f s g c k`,
`dg = dig φ`, the value of `sr2lnkrtEdX_A` is `nktPool (Z.fp t φ) t lam f ao` (mirror of
`sr2lnkrtEdX_R_eq`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Ix

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ)

theorem sr2lnkrtTuDp_digQ (t s g c x q : ℕ) :
    incSplitDigit (sr2lnkretxBT Z t) x (2 * Z.bIx s g c + q) =
      sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 Z.rT x s g c q := by
  unfold sr2lnklFld sr2lnklIx Sr2lnkdSplit.bIx
  congr 1; ring

end Ix

section Geo

variable {L : Sr2LaySpec} {nc : ℕ} {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc} {om : Sr2lnkxOm L nc}
  {η : ℚ} {N : ℕ} {es : List ℕ}

local notation "Γ" => sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om
local notation "Z" => sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om

/-- **The receiver pool.** -/
theorem sr2lnkrtTuDp_A_eq (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad)
    {FA FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} (hΛ : Λ.G = L.nb)
    (hks : ∀ g < Λ.G, ks g = (Γ).ks g) (hFA : FA.nk = 5)
    (hwA : ∀ g < Λ.G, ∀ q < 5, FA.w g q = (Γ).wA g q)
    (hbsT : FT.bs Λ t (Γ).Kc ks = sr2lnkretxBT (Z) t) {FTl OTl : List ℕ}
    (hFTl : ∀ g < L.nb, FTl.getD g 0 = (Γ).fT g) (hOTl : ∀ g < L.nb, OTl.getD g 0 = (Γ).oT g)
    (lam : ℕ) (f : ℕ → Bool) {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ}
    (hwd : ∀ s < t, ∀ g < L.nb, ∀ c < (Γ).Kc, ∀ k < 3, wd ((Z).bIx s g c) k = (Γ).nktRd f s g c k)
    (hdg : ∀ i, dg i = Sr2lnkdSplit.dig φ i) (ao : ℕ) :
    sr2itEncS (FA.bs Λ t (Γ).Kc ks) (fun i => sr2lnkrtEdXAV (sr2lnkrfTab L nc om)
        (sr2lnkrfMeta L nc) (FT.bs Λ t (Γ).Kc ks) FTl OTl Λ.G (Γ).Kc ((Z).nTag t) ((Z).nFam t)
        ((Z).nBlk t) ((Z).tagIx t lam) ((Z).famIx t lam) wd dg i %
          (FA.bs Λ t (Γ).Kc ks).getD i 1) + (Γ).PA t * ao =
      (Γ).nktPool ((Z).fp t φ) t lam f ao := by
  have hG := sr2lnks_G (L := L) (n := sr2lnkpN L nc) (nc := nc) (η := η) (N := N) (es := es)
  have ebs : FA.bs Λ t (Γ).Kc ks = sr2lnklBs t (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
      (Γ).Kc 5 (Γ).rA := by
    rw [sr2lnkretx_fam_bs hks (fun g hg q hq => hwA g hg q (hFA ▸ hq)), hFA, hΛ, ← hG]; rfl
  rw [hbsT, hΛ]
  unfold Sr2lnklGeo.nktPool
  congr 1
  rw [ebs]
  unfold sr2lnklEnc
  refine sr2itEncS_congr _ fun j hj => ?_
  rw [sr2lnkl_bs_len] at hj
  obtain ⟨hs, hg, hc, hq, he⟩ := sr2lnkl_ix_surj hj
  rw [sr2lnkl_bs_getD_pos _ hj]
  generalize hS : j / 5 / (Γ).Kc / sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) = s at hs he ⊢
  generalize hgg : j / 5 / (Γ).Kc % sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) = g at hg he ⊢
  generalize hC : j / 5 % (Γ).Kc = c at hc he ⊢
  generalize hQ : j % 5 = q at hq he ⊢
  have hβ : j / 5 = (Z).bIx s g c := by
    unfold sr2lnklIx at he; unfold Sr2lnkdSplit.bIx; omega
  have hg' : g < L.nb := hG ▸ hg
  unfold sr2lnkrtEdXAV
  rw [hβ, hQ]
  by_cases hck : c < (Γ).ks g
  · have er : (Γ).rA g c q = 2 ^ (Γ).wA g q := by
      unfold Sr2lnklGeo.rA; rw [sr2lnklR_of_lt _ _ hck]
    have hgb : (Z).bIx s g c / (Γ).Kc % L.nb = g := by
      have e1 := sr2lnkrtEdX_bIx_g (Z) (s := s) hg hc
      rw [hG] at e1; exact e1
    have hcK := lt_of_lt_of_le hck ((Γ).ks_le g)
    rw [er, hgb]
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4) with rfl | rfl | rfl | rfl | rfl
    · have h0 := sr2lnkrtTuDp_digQ (Z) t s g c ((Z).tagIx t lam) 0
      rw [if_pos (by norm_num), h0, sr2lnkrtEdX_tagfld (Z) hs hg hck (by norm_num)]
      simp [Sr2lnklGeo.nktPoolV]
    · rw [if_pos (by norm_num), sr2lnkrtTuDp_digQ, sr2lnkrtEdX_tagfld (Z) hs hg hck (by norm_num)]
      simp [Sr2lnklGeo.nktPoolV]
    · rw [if_neg (by norm_num), if_pos rfl, sr2lnkrtEdX_dF_eq t φ lam f hwd hdg hs hg' hc,
        hFTl g hg']
      simp [Sr2lnklGeo.nktPoolV]
    · rw [if_neg (by norm_num), if_neg (by norm_num), if_pos rfl,
        sr2lnkrtEdX_dO_eq t lam f hwd hs hg' hck, hOTl g hg']
      simp [Sr2lnklGeo.nktPoolV]
    · rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num),
        hwd s hs g hg' c hc 2 (by norm_num)]
      simp [Sr2lnklGeo.nktPoolV]
  · have er : (Γ).rA g c q = 1 := by
      unfold Sr2lnklGeo.rA sr2lnklR; rw [if_neg hck]
    rw [er, Nat.mod_one, Nat.mod_one]

end Geo

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wEdges package: the row / pool / flag bridges (`ModSr2LayNestedKindRamEdDn5e`)

Prefix `sr2lnkre`. At the instance (`sr2lnksGeo`, `sr2lnkdSplitOf`): the receiver row and pool values
`sr2lnkrtEdFlR` / `sr2lnkrtEdFlA` (Dn3) are `nktRow` / `nktPool` at the tag word `lam`
(**`sr2lnkre_FlR_eq`**, **`sr2lnkre_FlA_eq`**), and the flag value is the enabled test of the
receiver step `sr2lnkrtEdEnRf` (**`sr2lnkre_flag_eq`**).
-/

namespace APSPResearch.Modular.SharedRows

section Geo

variable {L : Sr2LaySpec} {nc : ℕ} {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc} {om : Sr2lnkxOm L nc}
  {η : ℚ} {N : ℕ} {es : List ℕ}

local notation "Γ" => sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om
local notation "Z" => sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om

/-- **The row value is `nktRow`.** -/
theorem sr2lnkre_FlR_eq (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad)
    {FV FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} (hΛ : Λ.G = L.nb)
    (hks : ∀ g < Λ.G, ks g = (Γ).ks g) (hFV : FV.nk = 2)
    (hwV : ∀ g < Λ.G, ∀ q < 2, FV.w g q = (Γ).wV g q)
    (hbsT : FT.bs Λ t (Γ).Kc ks = sr2lnkretxBT (Z) t) (lam : ℕ) (f : ℕ → Bool)
    {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ}
    (hwd : ∀ s < t, ∀ g < L.nb, ∀ c < (Γ).Kc, ∀ k < 3, wd ((Z).bIx s g c) k = (Γ).nktRd f s g c k)
    (hdg : ∀ i, dg i = Sr2lnkdSplit.dig φ i) (vo : ℕ) :
    sr2lnkrtEdFlR (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) FV FT Λ t (Γ).Kc ks ((Z).nTag t)
      ((Z).nFam t) ((Z).nBlk t) ((Z).tagIx t lam) ((Z).famIx t lam) wd dg ((Γ).PV t) vo =
      (Γ).nktRow ((Z).fp t φ) t lam f vo := by
  unfold sr2lnkrtEdFlR
  exact sr2lnkrtEdX_R_eq t φ hΛ hks hFV hwV hbsT lam f hwd hdg vo

/-- **The pool value is `nktPool`.** -/
theorem sr2lnkre_FlA_eq (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad)
    {FA FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} (hΛ : Λ.G = L.nb)
    (hks : ∀ g < Λ.G, ks g = (Γ).ks g) (hFA : FA.nk = 5)
    (hwA : ∀ g < Λ.G, ∀ q < 5, FA.w g q = (Γ).wA g q)
    (hbsT : FT.bs Λ t (Γ).Kc ks = sr2lnkretxBT (Z) t) {FTl OTl : List ℕ}
    (hFTl : ∀ g < L.nb, FTl.getD g 0 = (Γ).fT g) (hOTl : ∀ g < L.nb, OTl.getD g 0 = (Γ).oT g)
    (lam : ℕ) (f : ℕ → Bool) {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ}
    (hwd : ∀ s < t, ∀ g < L.nb, ∀ c < (Γ).Kc, ∀ k < 3, wd ((Z).bIx s g c) k = (Γ).nktRd f s g c k)
    (hdg : ∀ i, dg i = Sr2lnkdSplit.dig φ i) (ao : ℕ) :
    sr2lnkrtEdFlA (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) FA FT Λ FTl OTl t (Γ).Kc ks
      ((Z).nTag t) ((Z).nFam t) ((Z).nBlk t) ((Z).tagIx t lam) ((Z).famIx t lam) wd dg
      ((Γ).PA t) ao = (Γ).nktPool ((Z).fp t φ) t lam f ao := by
  unfold sr2lnkrtEdFlA
  exact sr2lnkrtTuDp_A_eq t φ hΛ hks hFA hwA hbsT hFTl hOTl lam f hwd hdg ao

/-- **The flag value is the enabled test of the receiver step.** `f = nktBit` of the donor,
`vo = v / PV`, `ao = a / PA`. -/
theorem sr2lnkre_flag_eq (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad)
    {FV FA FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} (hΛ : Λ.G = L.nb)
    (hks : ∀ g < Λ.G, ks g = (Γ).ks g) (hFV : FV.nk = 2) (hFA : FA.nk = 5)
    (hwV : ∀ g < Λ.G, ∀ q < 2, FV.w g q = (Γ).wV g q)
    (hwA : ∀ g < Λ.G, ∀ q < 5, FA.w g q = (Γ).wA g q)
    (hbsT : FT.bs Λ t (Γ).Kc ks = sr2lnkretxBT (Z) t) {FTl OTl : List ℕ}
    (hFTl : ∀ g < L.nb, FTl.getD g 0 = (Γ).fT g) (hOTl : ∀ g < L.nb, OTl.getD g 0 = (Γ).oT g)
    {numR numJ nPv : ℕ} (lam : ℕ → ℕ) (π : Fin numJ → Fin nPv) {v j x : ℕ} (hv : v < numR)
    (hj : j < numJ) (htag : (Γ).tag t (lam x) = lam x)
    {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ}
    (hwd : ∀ s < t, ∀ g < L.nb, ∀ c < (Γ).Kc, ∀ k < 3, wd ((Z).bIx s g c) k =
      (Γ).nktRd ((Γ).nktBit ((Z).fp t φ) t v (π ⟨j, hj⟩).val) s g c k)
    (hdg : ∀ i, dg i = Sr2lnkdSplit.dig φ i) :
    sr2lnkrtEdXFlv (lam x) ((Γ).tag t (π ⟨j, hj⟩).val)
      (sr2lnkrtEdFlR (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) FV FT Λ t (Γ).Kc ks ((Z).nTag t)
        ((Z).nFam t) ((Z).nBlk t) ((Z).tagIx t (lam x)) ((Z).famIx t (lam x)) wd dg ((Γ).PV t)
        (v / (Γ).PV t)) numR
      (sr2lnkrtEdFlA (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) FA FT Λ FTl OTl t (Γ).Kc ks
        ((Z).nTag t) ((Z).nFam t) ((Z).nBlk t) ((Z).tagIx t (lam x)) ((Z).famIx t (lam x)) wd dg
        ((Γ).PA t) ((π ⟨j, hj⟩).val / (Γ).PA t)) nPv =
      if (sr2lnkrtEdEnRf (Γ) t ((Z).fp t φ) (numR := numR) lam π v j x).isSome then 1 else 0 := by
  rw [sr2lnkre_FlR_eq t φ hΛ hks hFV hwV hbsT (lam x) _ hwd hdg,
    sr2lnkre_FlA_eq t φ hΛ hks hFA hwA hbsT hFTl hOTl (lam x) _ hwd hdg]
  exact sr2lnkrtEdX_fl_eq t ((Z).fp t φ) lam π hv hj htag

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
# Nested kind RAM, wTups: the target-mask bridge at the instance (`ModSr2LayNestedKindRamTuBrT`)

Prefix `sr2lnkrtTuBr`. **`sr2lnkrtTuBr_tval`**: the builder value `MkV (TW0) (TW1)` of
`sr2lnkrtTuFq_tB` is `[nktIsT λ p]` for any word `λ` with `tagIx λ = x`, `famIx λ = κ`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Ix

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ)

/-- The tag field of a word is the field of its tag index. -/
theorem sr2lnkrtTuBr_af_tag (t : ℕ) {lam s g c q : ℕ} (hs : s < t) (hg : g < sr2lnklG ent)
    (hc : c < Γ.Kc) (hq : q < 2) :
    Γ.af t lam s g c q = sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 Z.rT (Z.tagIx t lam) s g c q := by
  have hrA : ∀ g c q, 0 < Γ.rA g c q := sr2lnklR_pos _ _
  have hrT : ∀ g c q, 0 < Z.rT g c q := sr2lnklR_pos _ _
  unfold Sr2lnkdSplit.tagIx
  rw [sr2lnkl_enc_fld hrT _ hs hg hc hq, sr2lnkzt_rT_eq Z hq]
  exact (Nat.mod_eq_of_lt (sr2lnkl_fld_lt hrA hs hg hc (by omega) lam)).symm

end Ix

section GeoBr

variable {L : Sr2LaySpec} {nc : ℕ} {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc} {om : Sr2lnkxOm L nc}
  {η : ℚ} {N : ℕ} {es : List ℕ}

local notation "Γ" => sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om
local notation "Z" => sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om

/-- The block index of a position. -/
theorem sr2lnkrtTuBr_bIx (p : ℕ) :
    p / (Γ).nktW / 3 = (Z).bIx ((Γ).nktS p) ((Γ).nktG p) ((Γ).nktC p) := by
  unfold Sr2lnkdSplit.bIx Sr2lnklGeo.nktS Sr2lnklGeo.nktG Sr2lnklGeo.nktC
  generalize p / (Γ).nktW / 3 = q
  have h1 := Nat.div_add_mod q (Γ).Kc
  have h2 := Nat.div_add_mod (q / (Γ).Kc) (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
  nlinarith

theorem sr2lnkrtTuBr_blk_lt {t p : ℕ} (hp : p < (Γ).nktNPos t) :
    p / (Γ).nktW / 3 < (Z).nBlk t := by
  have hW := (sr2lnkrtTuNxMb_pos (Γ) hp).1
  unfold Sr2lnklGeo.nktNPos at hp
  unfold Sr2lnkdSplit.nBlk
  rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by omega)]
  calc p < _ := hp
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
/-- **The target-mask value is the target indicator.** -/
theorem sr2lnkrtTuBr_tval (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad) {lam : ℕ}
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {wm : ℕ}
    (HH : Sr2lnkretxH (Z) FT FF FI Λ (Γ).ks wm) {WM0 WM1 : List ℕ}
    (hW0 : ∀ g < L.nb, WM0.getD g 0 = (Γ).fT g) (hW1 : ∀ g < L.nb, WM1.getD g 0 = (Γ).oT g)
    {dg : ℕ → ℕ} (hdg : ∀ i < (Z).nd t, dg i = Sr2lnkdSplit.dig φ i) {p : ℕ}
    (hp : p < (Γ).nktNPos t) :
    sr2lnkrtTuNxMkV (Γ).ks (Γ).nktW Λ.G (Γ).Kc p
      (sr2lnkrtTuNxTW0 (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM0 (Γ).nktW Λ.G (Γ).Kc
        ((Z).nTag t) ((Z).nFam t) ((Z).nBlk t) ((Z).tagIx t lam) ((Z).famIx t lam) dg p)
      (sr2lnkrtTuNxTW1 (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM1 FT Λ t (Γ).Kc (Γ).ks
        (Γ).nktW ((Z).tagIx t lam) p) =
      if (Γ).nktIsT ((Z).fp t φ) t lam p then 1 else 0 := by
  have hgG := sr2lnkrtTuNxMb_G (Γ) hp
  have hgL : (Γ).nktG p < L.nb := by rwa [sr2lnks_G] at hgG
  have hS := sr2lnkrtTuNxMb_S (Γ) hp
  have hKc := (sr2lnkrtTuNxMb_pos (Γ) hp).2.1
  have hc : (Γ).nktC p < (Γ).Kc := Nat.mod_lt _ hKc
  have hbl := sr2lnkrtTuBr_blk_lt (L := L) (hcap := hcap) (om := om) (η := η) (N := N) (es := es) hp
  have hbI := sr2lnkrtTuBr_bIx (L := L) (hcap := hcap) (om := om) (η := η) (N := N) (es := es) p
  have hx := sr2lnkec_tagIx_lt (Z) t lam
  have hκ := sr2lnkec_famIx_lt (Z) t lam
  have hG := HH.G
  have hbT := HH.bsT t
  have hnd : (Z).nd t = (Z).nBlk t * ((Z).nTag t + (Z).nFam t) := rfl
  have d1 := sr2lnkrtTuNx_di_lt (nF := (Z).nFam t) hx hbl
  have d2 := sr2lnkrtTuNx_dp_lt (nT := (Z).nTag t) hκ hbl
  unfold sr2lnkrtTuNxTW1
  rw [hbT]
  rw [hG]
  refine sr2lnkrtTuNxMb_isT t φ lam p _ _ hp (fun _ => ?_) (fun _ => ?_)
  · unfold sr2lnkrtTuNxTW0
    rw [show p / (Γ).nktW / 3 / (Γ).Kc % sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) =
      (Γ).nktG p from rfl]
    rw [hdg _ (by rw [hnd]; exact d2), hdg _ (by rw [hnd]; exact d1), hbI, hW0 _ hgL,
      sr2lnkrtEdX_φIx, sr2lnkrtEdX_ιIx]
  · rw [show p / (Γ).nktW / 3 / (Γ).Kc % sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) =
      (Γ).nktG p from rfl, hbI, sr2lnkrtEdX_digT, hW1 _ hgL,
      sr2lnkrtTuBr_af_tag (Z) t hS hgG hc (q := 1) (by norm_num)]

set_option maxHeartbeats 1000000 in
/-- The envelope mask value with the real-block hypothesis in the word facts. -/
theorem sr2lnkrtTuBr_isE (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad) (κ p w0 w1 : ℕ)
    (hb : ∀ g, (Z).bW g ≤ (Γ).fS g) (ho : ∀ g, (Z).oi g ≤ (Γ).oS g)
    (hp : p < (Γ).nktNPos t)
    (h0 : (Γ).nktK p = 0 → (Γ).nktC p < (Γ).ks ((Γ).nktG p) → w0 =
      sr2lnkrtEdXTEv (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (6 * (Γ).nktG p + 1)
        (Sr2lnkdSplit.dig φ ((Z).φIx t ((Γ).nktS p) ((Γ).nktG p) ((Γ).nktC p)
          (sr2lnktMk (Z) t κ 0)))
        (2 ^ ((Γ).fT ((Γ).nktG p) + (Z).bW ((Γ).nktG p)) - 1))
    (h1 : (Γ).nktK p = 1 → (Γ).nktC p < (Γ).ks ((Γ).nktG p) → w1 =
      sr2lnkrtEdXTEv (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (6 * (Γ).nktG p + 4)
        ((Γ).af t (sr2lnktMk (Z) t κ 0) ((Γ).nktS p) ((Γ).nktG p) ((Γ).nktC p) 1)
        (2 ^ ((Γ).oT ((Γ).nktG p) + (Z).oi ((Γ).nktG p)) - 1)) :
    sr2lnkrtTuNxMkV (Γ).ks (Γ).nktW (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
      (Γ).Kc p w0 w1 = if sr2lnktIsE (Z) t ((Z).fp t φ) κ p then 1 else 0 := by
  have hgG := sr2lnkrtTuNxMb_G (Γ) hp
  have hgL : (Γ).nktG p < L.nb := by rwa [sr2lnks_G] at hgG
  have hS := sr2lnkrtTuNxMb_S (Γ) hp
  have hrb := sr2lnkrtTuNxMb_rb (Γ) hp
  have hK : (Γ).nktK p = p / (Γ).nktW % 3 := rfl
  have hC : (Γ).nktC p = p / (Γ).nktW / 3 % (Γ).Kc := rfl
  have hG : (Γ).nktG p = p / (Γ).nktW / 3 / (Γ).Kc % sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) := rfl
  have hI : (Γ).nktI p = p % (Γ).nktW := rfl
  unfold sr2lnkrtTuNxMkV
  rw [← hK, ← hC, ← hG, ← hI]
  by_cases hc : (Γ).nktC p < (Γ).ks ((Γ).nktG p)
  · rw [if_pos hc]
    have hrb' : (Γ).nktRB t p = true := by rw [hrb]; simpa using hc
    rcases Nat.lt_or_ge ((Γ).nktK p) 2 with hk | hk
    · rcases Nat.lt_or_ge ((Γ).nktK p) 1 with hk0 | hk1
      · have hk0' : (Γ).nktK p = 0 := by omega
        rw [if_pos hk0', h0 hk0' hc, sr2lnkrtTuNxMb_e0 hgL (hb _), sr2lnkrtEdX_bt_eq,
          sr2lnkrtEdX_isE_k0 t φ κ p hk0', hrb']
        simp
      · have hk1' : (Γ).nktK p = 1 := by omega
        rw [if_neg (by omega), if_pos hk1', h1 hk1' hc, sr2lnkrtTuNxMb_e1 hS hgL hc (ho _),
          sr2lnkrtEdX_bt_eq, sr2lnkrtEdX_isE_k1 t _ κ p hk1', hrb']
        simp
    · rw [if_neg (by omega), if_neg (by omega), sr2lnkrtEdX_isE_k2 t _ κ p hk]
      simp
  · rw [if_neg hc]
    have : (Γ).nktRB t p = false := by rw [hrb]; simpa using hc
    unfold sr2lnktIsE
    rw [this]; simp

theorem sr2lnkrtTuBr_ix1 {s g c : ℕ} :
    sr2lnklIx (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)) (Γ).Kc 2 s g c 1 =
      2 * (Z).bIx s g c + 1 := by
  unfold sr2lnklIx Sr2lnkdSplit.bIx; ring

set_option maxHeartbeats 4000000 in
/-- **The envelope-mask value is the envelope indicator.** -/
theorem sr2lnkrtTuBr_eval (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad) {κ : ℕ}
    (hZ : ∀ g, (Z).hi g ≤ (Γ).tg g ∧ (Z).yi g ≤ (Γ).ch g)
    (hb : ∀ g, (Z).bW g ≤ (Γ).fS g) (ho : ∀ g, (Z).oi g ≤ (Γ).oS g)
    (hκf : (Z).famIx t (sr2lnktMk (Z) t κ 0) = κ) (hκ : κ < (Z).nFam t)
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {wm : ℕ}
    (HH : Sr2lnkretxH (Z) FT FF FI Λ (Γ).ks wm) {WM0 WM1 HY : List ℕ}
    (hW0 : ∀ g < L.nb, WM0.getD g 0 = (Γ).fT g + (Z).bW g)
    (hW1 : ∀ g < L.nb, WM1.getD g 0 = (Γ).oT g + (Z).oi g)
    (hHY : ∀ g < L.nb, HY.getD (g * 2 + 1) 0 = (Z).yi g)
    {dg : ℕ → ℕ} (hdg : ∀ i < (Z).nd t, dg i = Sr2lnkdSplit.dig φ i) {p : ℕ}
    (hp : p < (Γ).nktNPos t) :
    sr2lnkrtTuNxMkV (Γ).ks (Γ).nktW Λ.G (Γ).Kc p
      (sr2lnkrtTuNxEW0 (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM0 (Γ).nktW Λ.G (Γ).Kc
        ((Z).nTag t) ((Z).nFam t) ((Z).nBlk t) κ dg p)
      (sr2lnkrtTuNxEW1 (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM1 HY FF Λ t (Γ).Kc (Γ).ks
        (Γ).nktW κ p) =
      if sr2lnktIsE (Z) t ((Z).fp t φ) κ p then 1 else 0 := by
  have hgG := sr2lnkrtTuNxMb_G (Γ) hp
  have hgL : (Γ).nktG p < L.nb := by rwa [sr2lnks_G] at hgG
  have hS := sr2lnkrtTuNxMb_S (Γ) hp
  have hbl := sr2lnkrtTuBr_blk_lt (L := L) (hcap := hcap) (om := om) (η := η) (N := N) (es := es) hp
  have hbI := sr2lnkrtTuBr_bIx (L := L) (hcap := hcap) (om := om) (η := η) (N := N) (es := es) p
  have hG := HH.G
  have hbF := HH.bsF t
  have hnd : (Z).nd t = (Z).nBlk t * ((Z).nTag t + (Z).nFam t) := rfl
  have hx : 0 < (Z).nTag t := by
    have := sr2lnkec_tagIx_lt (Z) t 0; omega
  have d2 := sr2lnkrtTuNx_dp_lt (nT := (Z).nTag t) hκ hbl
  unfold sr2lnkrtTuNxEW1
  rw [hbF]
  rw [hG]
  refine sr2lnkrtTuBr_isE t φ κ p _ _ (hb) ho hp (fun _ _ => ?_) (fun _ hc => ?_)
  · unfold sr2lnkrtTuNxEW0
    rw [show p / (Γ).nktW / 3 / (Γ).Kc % sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) =
      (Γ).nktG p from rfl]
    rw [hdg _ (by rw [hnd]; exact d2), hbI, hW0 _ hgL, sr2lnkrtEdX_φIx, hκf]
  · rw [show p / (Γ).nktW / 3 / (Γ).Kc % sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) =
      (Γ).nktG p from rfl, hbI, hW1 _ hgL, hHY _ hgL]
    rw [sr2lnkretx_af (Z) t hZ hS hgG hc (by norm_num) κ 0]
    have hcK := lt_of_lt_of_le hc ((Γ).ks_le ((Γ).nktG p))
    rw [sr2lnkl_bs_getD (sr2lnktRI (Z)) hS hgG hcK (by norm_num)]
    have hRI : sr2lnktRI (Z) ((Γ).nktG p) ((Γ).nktC p) 1 = 2 ^ sr2lnktWI (Z) ((Γ).nktG p) 1 := by
      unfold sr2lnktRI sr2lnklR; simp [hc]
    rw [hRI, sr2lnkrtTuBr_ix1]
    have hz : incSplitDigit (sr2lnkretxBI (Z) t) 0 (2 * (Z).bIx ((Γ).nktS p) ((Γ).nktG p) ((Γ).nktC p) + 1) = 0 := by
      unfold incSplitDigit; simp
    rw [hz]; rfl

end GeoBr

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wEdges package: the mask bridges (`ModSr2LayNestedKindRamEdDn5f`)

Prefix `sr2lnkre`. At the instance: the builder values `sr2lnkrtEdBdTV` / `sr2lnkrtEdBdEV` (Dn3c) are
the target / envelope indicators (`TuBrT`), at tag index `tagIx lam`, family `famIx lam`.
-/

namespace APSPResearch.Modular.SharedRows

section Geo

variable {L : Sr2LaySpec} {nc : ℕ} {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc} {om : Sr2lnkxOm L nc}
  {η : ℚ} {N : ℕ} {es : List ℕ}

local notation "Γ" => sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om
local notation "Z" => sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om

/-- **The target mask value** at the tag word `lam`. -/
theorem sr2lnkre_TV_eq (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad) {lam : ℕ}
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {wm : ℕ}
    (HH : Sr2lnkretxH (Z) FT FF FI Λ (Γ).ks wm) {WM0 WM1 : List ℕ}
    (hW0 : ∀ g < L.nb, WM0.getD g 0 = (Γ).fT g) (hW1 : ∀ g < L.nb, WM1.getD g 0 = (Γ).oT g)
    {dg : ℕ → ℕ} (hdg : ∀ i < (Z).nd t, dg i = Sr2lnkdSplit.dig φ i) {p : ℕ}
    (hp : p < (Γ).nktNPos t) :
    sr2lnkrtEdBdTV (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM0 WM1 FT Λ t (Γ).Kc (Γ).ks
      (Γ).nktW ((Z).nTag t) ((Z).nFam t) ((Z).nBlk t) ((Z).tagIx t lam) ((Z).famIx t lam) dg p =
      if (Γ).nktIsT ((Z).fp t φ) t lam p then 1 else 0 := by
  unfold sr2lnkrtEdBdTV
  exact sr2lnkrtTuBr_tval t φ HH hW0 hW1 hdg hp

/-- **The envelope mask value** of family `κ`. -/
theorem sr2lnkre_EV_eq (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad) {κ : ℕ}
    (hZ : ∀ g, (Z).hi g ≤ (Γ).tg g ∧ (Z).yi g ≤ (Γ).ch g)
    (hb : ∀ g, (Z).bW g ≤ (Γ).fS g) (ho : ∀ g, (Z).oi g ≤ (Γ).oS g)
    (hκf : (Z).famIx t (sr2lnktMk (Z) t κ 0) = κ) (hκ : κ < (Z).nFam t)
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {wm : ℕ}
    (HH : Sr2lnkretxH (Z) FT FF FI Λ (Γ).ks wm) {WM0 WM1 HY : List ℕ}
    (hW0 : ∀ g < L.nb, WM0.getD g 0 = (Γ).fT g + (Z).bW g)
    (hW1 : ∀ g < L.nb, WM1.getD g 0 = (Γ).oT g + (Z).oi g)
    (hHY : ∀ g < L.nb, HY.getD (g * 2 + 1) 0 = (Z).yi g)
    {dg : ℕ → ℕ} (hdg : ∀ i < (Z).nd t, dg i = Sr2lnkdSplit.dig φ i) {p : ℕ}
    (hp : p < (Γ).nktNPos t) :
    sr2lnkrtEdBdEV (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WM0 WM1 HY FF Λ t (Γ).Kc (Γ).ks
      (Γ).nktW ((Z).nTag t) ((Z).nFam t) ((Z).nBlk t) κ dg p =
      if sr2lnktIsE (Z) t ((Z).fp t φ) κ p then 1 else 0 := by
  unfold sr2lnkrtEdBdEV
  exact sr2lnkrtTuBr_eval t φ hZ hb ho hκf hκ HH hW0 hW1 hHY hdg hp

end Geo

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
# Nested kind RAM, wEdges package: the semantic identifications of a call (`ModSr2LayNestedKindRamEdDn13a`)

Prefix `sr2lnkre`. Agent E5a. The SEMANTIC part of the per-call bundle `hcall` of `sr2lnkrePlH`.

## FIXED STATEMENTS
`Sr2lnkreCallSem hk hL nc om η N es inst π rd φ FI t Kc ks nT nF nB Wn wm PA nPv dg pool FTl OTl PB D REC SIDE EX cap`
(call-independent Prop structure; `φ : Fin fam.nd → Fin fam.rad`, `fam = sr2lnkraFam ..`).

`sr2lnkre_hcall_sem (SM : Sr2lnkreCallSem ..) (hv : v < numR) (hj : j < numJ) (hx : x < nT)
  (hl' : l' = sr2lnkrtEdEnLamOf Γ t Z x) (hk' : k' = Z.famIx t l') (hdl : dl = sr2lnkreDl FV FA FT FF HY Λ t Kc ks v (pool j) PA)
  (hwd : wd = sr2lnkreWd Tab Meta WF WO HY FV FA FT FF Λ t Kc ks dg nT nF nB v (pool j))
  (ho : o = sr2lnkreRf hk hL nc om η N es inst π rd φ v j x) (hpO : pO = L.np - 1)` (the constants are the instance
`sr2lnkre*` defs at `(L, nc, om)`, `WM0 = sr2lnkreWF`, `WM1 = sr2lnkreWO`, `WE0/WE1 = sr2lnkreWE0/WE1`; `B` and `c` free) concludes
`dl 1 = Γ.tag t (pool j) ∧ dl 2 = Z.tagIx t (Γ.tag t (pool j)) ∧ dl 3 = Z.famIx t (Γ.tag t (pool j)) ∧ hflag ∧ hword`, where
`hflag` / `hword` are the fields `hflag` / `hword` of `Sr2lnkreRxN` verbatim with `w := 1 + L.nb`, `numR`, `rowR := sr2lnkreRowR .. φ B`,
`rowS := sr2lnkreRowS .. φ`, `rowX := fun _ => []`, `Λ := sr2lnkreΛ L`. No `hen`, no `c < cap` needed.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Sem

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

local notation "Γ" => sr2lnkreΓ hk hL nc om η N es
local notation "Z" => sr2lnkreZ hk hL nc om η N es

theorem sr2lnkre_FV_bs (t : ℕ) :
    (sr2lnkreFV L nc).bs (sr2lnkreΛ L) t (Γ).Kc (Γ).ks =
      sr2lnklBs t (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)) (Γ).Kc 2 (Γ).rV := by
  rw [sr2lnkretx_fam_bs (w := (Γ).wV) (fun _ _ => rfl)
    (fun g hg q hq => sr2lnkre_FV_w hk hL nc om η N es g hg q hq)]
  rw [sr2lnkre_G nc η N es]
  rfl

theorem sr2lnkre_FA_bs (t : ℕ) :
    (sr2lnkreFA L nc).bs (sr2lnkreΛ L) t (Γ).Kc (Γ).ks =
      sr2lnklBs t (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)) (Γ).Kc 5 (Γ).rA :=
  (sr2lnkre_FA_H hk hL nc om η N es).bsA t

/-- **The donor scalars.** -/
theorem sr2lnkre_dl_eq (t v a PA : ℕ) (hPA : PA = (Γ).PA t) :
    sr2lnkreDl (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
      (sr2lnkreHY L nc) (sr2lnkreΛ L) t (Γ).Kc (Γ).ks v a PA 1 = (Γ).tag t a ∧
    sr2lnkreDl (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
      (sr2lnkreHY L nc) (sr2lnkreΛ L) t (Γ).Kc (Γ).ks v a PA 2 = (Z).tagIx t ((Γ).tag t a) ∧
    sr2lnkreDl (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
      (sr2lnkreHY L nc) (sr2lnkreΛ L) t (Γ).Kc (Γ).ks v a PA 3 = (Z).famIx t ((Γ).tag t a) ∧
    sr2lnkreDl (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
      (sr2lnkreHY L nc) (sr2lnkreΛ L) t (Γ).Kc (Γ).ks v a PA 4 = v / (Γ).PV t ∧
    sr2lnkreDl (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
      (sr2lnkreHY L nc) (sr2lnkreΛ L) t (Γ).Kc (Γ).ks v a PA 5 = a / (Γ).PA t ∧
    sr2lnkreDl (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
      (sr2lnkreHY L nc) (sr2lnkreΛ L) t (Γ).Kc (Γ).ks v a PA 6 = (Γ).PV t ∧
    sr2lnkreDl (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
      (sr2lnkreHY L nc) (sr2lnkreΛ L) t (Γ).Kc (Γ).ks v a PA 7 = (Γ).PA t := by
  have hbT := sr2lnkre_FT_bs hk hL nc om η N es t
  have hbF := sr2lnkre_FF_bs hk hL nc om η N es t
  have hbA := sr2lnkre_FA_bs hk hL nc om η N es t
  have hbV := sr2lnkre_FV_bs hk hL nc om η N es t
  have hG := sr2lnkre_G (L := L) nc η N es
  have htx : sr2lnkrtEdSvTx (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkreΛ L) t (Γ).Kc (Γ).ks a =
      (Z).tagIx t a := sr2lnkrtTuNx_tx_eq (Z) t hbT hbA a
  have hfx : sr2lnkrtEdSvFx (sr2lnkreFF L nc) (sr2lnkreFA L nc) (sr2lnkreHY L nc) (sr2lnkreΛ L) t
      (Γ).Kc (Γ).ks a = (Z).famIx t a :=
    sr2lnkrtTuNx_fx_eq (Z) t rfl hG hbF hbA (fun g hg => by
      have hg' : g < (sr2lnkreΛ L).G := by rw [hG]; exact hg
      have h0 := sr2lnkreHY_get L nc (g := g) (q := 0) hg' (by norm_num)
      have h1 := sr2lnkreHY_get L nc (g := g) (q := 1) hg' (by norm_num)
      rw [if_pos rfl] at h0
      rw [if_neg (by norm_num)] at h1
      exact ⟨h0, h1⟩) a
  have htg : sr2lnkrtEdSvTg (sr2lnkreFA L nc) (sr2lnkreΛ L) t (Γ).Kc (Γ).ks a = (Γ).tag t a := by
    rw [sr2lnkrtEdSt_tg_eq]
    unfold sr2lnkrtEdSvTg
    rw [hbA]
  have hPV : ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t (Γ).Kc (Γ).ks).prod = (Γ).PV t := by
    rw [hbV]; rfl
  unfold sr2lnkreDl sr2lnkrtEdSvS
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [htg]
  · simp [htx, sr2lnkrtEdW5_tx_tag]
  · simp [hfx, sr2lnkrtEdW5_fx_tag]
  · simp [hPV]
  · simp [hPA]
  · simp [hPV]
  · simp [hPA]

theorem sr2lnkre_bIx_div {s g c G Kc : ℕ} (hg : g < G) (hc : c < Kc) :
    ((s * G + g) * Kc + c) / Kc / G = s ∧ ((s * G + g) * Kc + c) / Kc % G = g ∧
      ((s * G + g) * Kc + c) % Kc = c := by
  have hK : 0 < Kc := by omega
  have hG : 0 < G := by omega
  have h1 : ((s * G + g) * Kc + c) / Kc = s * G + g := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hc, Nat.zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ hG, Nat.div_eq_of_lt hg, Nat.zero_add]
  · rw [h1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

theorem sr2lnkre_bIx_lt {s g c t G Kc : ℕ} (hs : s < t) (hg : g < G) (hc : c < Kc) :
    (s * G + g) * Kc + c < t * G * Kc := by
  have h1 : s * G + g < t * G := by nlinarith
  nlinarith

/-- **The staged donor words** are the donor table entries. -/
theorem sr2lnkre_wd_eq (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad) {dg : ℕ → ℕ}
    (hdg : ∀ i, dg i = Sr2lnkdSplit.dig φ i) (v a : ℕ) :
    ∀ s < t, ∀ g < L.nb, ∀ c < (Γ).Kc, ∀ k < 3,
      sr2lnkreWd (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
        (sr2lnkreHY L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
        (sr2lnkreΛ L) t (Γ).Kc (Γ).ks dg ((Z).nTag t) ((Z).nFam t) ((Z).nBlk t) v a ((Z).bIx s g c) k =
        (Γ).nktRd ((Γ).nktBit ((Z).fp t φ) t v a) s g c k := by
  intro s hs g hg c hc k hk3
  have hGe : sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) = L.nb := sr2lnks_G _ _ _ _ _ _
  have hbV := sr2lnkre_FV_bs hk hL nc om η N es t
  have hbA := sr2lnkre_FA_bs hk hL nc om η N es t
  have hbl : (Z).bIx s g c < (Z).nBlk t := by
    unfold Sr2lnkdSplit.bIx Sr2lnkdSplit.nBlk
    rw [hGe]
    exact sr2lnkre_bIx_lt hs hg hc
  have hdiv := sr2lnkre_bIx_div (s := s) (g := g) (c := c) (G := (sr2lnkreΛ L).G) (Kc := (Γ).Kc) hg hc
  have h := sr2lnkrtEdW5_eq (L := L) (nc := nc) (hcap := sr2lnkp_caps hk hL nc) (om := om) (η := η)
    (N := N) (es := es) t φ (G := (sr2lnkreΛ L).G) (Kc := (Γ).Kc) (bsV := (sr2lnkreFV L nc).bs (sr2lnkreΛ L) t (Γ).Kc (Γ).ks)
    (bsA := (sr2lnkreFA L nc).bs (sr2lnkreΛ L) t (Γ).Kc (Γ).ks) (WF := sr2lnkreWF L nc) (WO := sr2lnkreWO L nc)
    (ks := (Γ).ks) (dg := dg) (nT := (Z).nTag t) (nF := (Z).nFam t) (nB := (Z).nBlk t) (vv := v) (a := a)
    (tx := sr2lnkrtEdSvTx (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkreΛ L) t (Γ).Kc (Γ).ks a)
    (fx := sr2lnkrtEdSvFx (sr2lnkreFF L nc) (sr2lnkreFA L nc) (sr2lnkreHY L nc) (sr2lnkreΛ L) t (Γ).Kc (Γ).ks a)
    (β := (Z).bIx s g c) (k := k) rfl rfl (by rw [hbV, hGe]) (by rw [hbA, hGe])
    (fun g hg => sr2lnkreWF_get L nc hg) (fun g hg => sr2lnkreWO_get L nc hg) (fun _ _ => rfl) hdg rfl rfl rfl
    (sr2lnkrtTuNx_tx_eq (Z) t (sr2lnkre_FT_bs hk hL nc om η N es t) hbA a)
    (by
      refine sr2lnkrtTuNx_fx_eq (Z) t rfl (sr2lnkre_G nc η N es) (sr2lnkre_FF_bs hk hL nc om η N es t) hbA ?_ a
      intro g hg
      have hg' : g < (sr2lnkreΛ L).G := by rw [sr2lnkre_G nc η N es]; exact hg
      have h0 := sr2lnkreHY_get L nc (g := g) (q := 0) hg' (by norm_num)
      have h1 := sr2lnkreHY_get L nc (g := g) (q := 1) hg' (by norm_num)
      rw [if_pos rfl] at h0
      rw [if_neg (by norm_num)] at h1
      exact ⟨h0, h1⟩) hbl hk3
  unfold sr2lnkreWd
  refine h.trans ?_
  have e : (Z).bIx s g c = (s * (sr2lnkreΛ L).G + g) * (Γ).Kc + c := by
    unfold Sr2lnkdSplit.bIx; rw [hGe]; rfl
  rw [e, hdiv.1, hdiv.2.1, hdiv.2.2]

/-- **The target mask is the target set.** -/
theorem sr2lnkre_Pm_iff (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad) {FI : Sr2lnkrexrF} {wm : ℕ}
    (HH : Sr2lnkretxH (Z) (sr2lnkreFT L nc) (sr2lnkreFF L nc) FI (sr2lnkreΛ L) (Γ).ks wm)
    {dg : ℕ → ℕ} (hdg : ∀ i, dg i = Sr2lnkdSplit.dig φ i) (lam : ℕ) {p : ℕ}
    (hp : p < (Γ).nktNPos t) :
    sr2lnkreBPm (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
      (sr2lnkreFT L nc) (sr2lnkreΛ L) t (Γ).Kc (Γ).ks (Γ).nktW ((Z).nTag t) ((Z).nFam t) ((Z).nBlk t)
      ((Z).tagIx t lam) ((Z).famIx t lam) dg p = true ↔ p ∈ (Γ).nktTgt ((Z).fp t φ) t lam := by
  have h := sr2lnkre_TV_eq (L := L) (nc := nc) (hcap := sr2lnkp_caps hk hL nc) (om := om) (η := η)
    (N := N) (es := es) t φ (lam := lam) HH (WM0 := sr2lnkreWF L nc) (WM1 := sr2lnkreWO L nc)
    (fun g hg => sr2lnkreWF_get L nc hg) (fun g hg => sr2lnkreWO_get L nc hg)
    (dg := dg) (fun i _ => hdg i) hp
  unfold sr2lnkreBPm
  rw [h, sr2lnkrtTuNxSl_tgt_mem t ((Z).fp t φ)]
  by_cases hT : (Γ).nktIsT ((Z).fp t φ) t lam p = true
  · simp [hT, hp]
  · simp [hT]

/-- **The envelope mask is the envelope.** -/
theorem sr2lnkre_Em_iff (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad) {FI : Sr2lnkrexrF} {wm : ℕ}
    (HH : Sr2lnkretxH (Z) (sr2lnkreFT L nc) (sr2lnkreFF L nc) FI (sr2lnkreΛ L) (Γ).ks wm)
    (hZ : ∀ g, (Z).hi g ≤ (Γ).tg g ∧ (Z).yi g ≤ (Γ).ch g)
    (hb : ∀ g, (Z).bW g ≤ (Γ).fS g) (ho : ∀ g, (Z).oi g ≤ (Γ).oS g)
    (hE2 : Sr2lnkteTwo (Z) t ((Z).fp t φ))
    {dg : ℕ → ℕ} (hdg : ∀ i, dg i = Sr2lnkdSplit.dig φ i) (lam : ℕ) {p : ℕ}
    (hp : p < (Γ).nktNPos t) :
    sr2lnkreBEm (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWE0 L nc) (sr2lnkreWE1 L nc)
      (sr2lnkreHY L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L) t (Γ).Kc (Γ).ks (Γ).nktW ((Z).nTag t)
      ((Z).nFam t) ((Z).nBlk t) ((Z).famIx t ((Γ).tag t lam)) dg p = true ↔
      p ∈ (sr2lnktYOf (Z) t ((Z).fp t φ)).env ((Z).famIx t ((Γ).tag t lam)) := by
  have hok := sr2lnkt_yOf_ok (t := t) hZ ((Z).fp t φ)
  have hpos : 0 < sr2lnktNI (Z) t := lt_of_le_of_lt (Nat.zero_le _) (hok.ind_lt lam)
  have hκf : (Z).famIx t (sr2lnktMk (Z) t ((Z).famIx t ((Γ).tag t lam)) 0) =
      (Z).famIx t ((Γ).tag t lam) := hok.fam_mk lam 0 hpos
  have hEE := sr2lnkte_env_eq (Z) t ((Z).fp t φ) hZ hE2 lam
  have h := sr2lnkre_EV_eq (L := L) (nc := nc) (hcap := sr2lnkp_caps hk hL nc) (om := om) (η := η)
    (N := N) (es := es) t φ (κ := (Z).famIx t ((Γ).tag t lam)) hZ hb ho hκf
    (sr2lnkec_famIx_lt (Z) t _) HH (WM0 := sr2lnkreWE0 L nc) (WM1 := sr2lnkreWE1 L nc)
    (HY := sr2lnkreHY L nc)
    (fun g hg => sr2lnkreWE0_get L nc hg) (fun g hg => sr2lnkreWE1_get L nc hg)
    (fun g hg => by
      have := sr2lnkreHY_get L nc (g := g) (q := 1) hg (by norm_num)
      rw [if_neg (by norm_num)] at this
      exact this)
    (dg := dg) (fun i _ => hdg i) hp
  unfold sr2lnkreBEm
  rw [h, hEE, sr2lnkrtTuNxSl_envF_mem (Z) t ((Z).fp t φ)]
  by_cases hT : sr2lnktIsE (Z) t ((Z).fp t φ) ((Z).famIx t ((Γ).tag t lam)) p = true
  · simp [hT, hp]
  · simp [hT]

theorem sr2lnkre_Rv2V_congr {G G' r cc vv j key key' R R' A A' pop pop' : ℕ} {sig sig' X : ℕ → ℕ}
    (hG : G = G') (hkey : key = key') (hR : R = R') (hA : A = A') (hpop : pop = pop')
    (hsig : ∀ g < G, sig g = sig' g) :
    sr2lnkrtEdRv2V G r cc vv j key R A pop sig X = sr2lnkrtEdRv2V G' r cc vv j key' R' A' pop' sig' X := by
  subst hG hkey hR hA hpop
  unfold sr2lnkrtEdRv2V
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · exact hsig _ (by omega)
  · rfl

/-- **The call-independent identifications** of the receiver calls (the semantic part of `hcall`):
the generic names of the instance values with their equations (`t`, `Kc`, `ks`, `nT nF nB`, `Wn`,
`PA`, `nPv`), the digit vector `dg`, the pool `pool j = π j`, the radix families bundle `HH`, the
geometry facts for the envelope masks, and the block / record-zone disjointness `hBZ`. -/
structure Sr2lnkreCallSem {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    (φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).rad)
    (FI : Sr2lnkrexrF) (t Kc : ℕ) (ks : ℕ → ℕ) (nT nF nB Wn wm PA nPv : ℕ) (dg pool : ℕ → ℕ)
    (FTl OTl : List ℕ) (PB D REC SIDE EX cap : ℕ) : Prop where
  ht : t = sr2lnksT L nc η N es
  hKc : Kc = (Γ).Kc
  hks : ks = (Γ).ks
  hnT : nT = (Z).nTag t
  hnF : nF = (Z).nFam t
  hnB : nB = (Z).nBlk t
  hWn : Wn = (Γ).nktW
  hPA : PA = (Γ).PA t
  hnPv : nPv = (sr2lnkraFam S L hk hL nc om η N es inst π rd).nPv
  hdg : ∀ i, dg i = Sr2lnkdSplit.dig φ i
  hpool : ∀ j (hj : j < numJ), pool j = (π ⟨j, hj⟩).val
  hFTl : ∀ g < L.nb, FTl.getD g 0 = (Γ).fT g
  hOTl : ∀ g < L.nb, OTl.getD g 0 = (Γ).oT g
  HH : Sr2lnkretxH (Z) (sr2lnkreFT L nc) (sr2lnkreFF L nc) FI (sr2lnkreΛ L) (Γ).ks wm
  hZ : ∀ g, (Z).hi g ≤ (Γ).tg g ∧ (Z).yi g ≤ (Γ).ch g
  hb : ∀ g, (Z).bW g ≤ (Γ).fS g
  ho : ∀ g, (Z).oi g ≤ (Γ).oS g
  hE2 : Sr2lnkteTwo (Z) (sr2lnksT L nc η N es) ((Z).fp (sr2lnksT L nc η N es) φ)
  hBZ : ∀ c a, (PB ≤ a ∧ a < PB + D) → ¬ sr2lnkrtEdRwZ REC SIDE EX (1 + L.nb) cap c a

/-- The receiver step is `some y`: the components of `y`. -/
theorem sr2lnkre_Rf_some {numR numJ nPv : ℕ} (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin ((Γ).fT g + (Γ).fS g)))
    (lam : ℕ → ℕ) (π' : Fin numJ → Fin nPv) {v j x : ℕ} (hv : v < numR) (hj : j < numJ)
    {y : Sr2lcEdge numR numJ nPv}
    (h : sr2lnkrtEdEnRf (Γ) t fp (numR := numR) lam π' v j x = some y) :
    (Γ).tag t (lam x) = lam x ∧ y.1.val = v ∧ y.2.1.val = j ∧
      y.2.2.1.val = (sr2lnkrtEdRv (Γ) t fp v (π' ⟨j, hj⟩).val (lam x)).1 ∧
      y.2.2.2.val = (sr2lnkrtEdRv (Γ) t fp v (π' ⟨j, hj⟩).val (lam x)).2 := by
  unfold sr2lnkrtEdEnRf sr2lnkrtEdAt at h
  rw [dif_pos ⟨hv, hj⟩] at h
  split_ifs at h with hc
  · cases h
    exact ⟨hc.1, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 8000000 in
/-- **The semantic part of `hcall`.** -/
theorem sr2lnkre_hcall_sem {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    (φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).rad)
    {FI : Sr2lnkrexrF} {t Kc nT nF nB Wn wm PA nPv : ℕ} {ks dg pool : ℕ → ℕ} {FTl OTl : List ℕ}
    {PB D REC SIDE EX cap : ℕ}
    (SM : Sr2lnkreCallSem hk hL nc om η N es inst π rd φ FI t Kc ks nT nF nB Wn wm PA nPv dg pool
      FTl OTl PB D REC SIDE EX cap)
    {v j x c : ℕ} (hv : v < numR) (hj : j < numJ) (hx : x < nT)
    {l' k' : ℕ} (hl' : l' = sr2lnkrtEdEnLamOf (Γ) t (Z) x) (hk' : k' = (Z).famIx t l')
    {dl : ℕ → ℕ} (hdl : dl = sr2lnkreDl (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc)
      (sr2lnkreFF L nc) (sr2lnkreHY L nc) (sr2lnkreΛ L) t Kc ks v (pool j) PA)
    {wd : ℕ → ℕ → ℕ} (hwd : wd = sr2lnkreWd (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc)
      (sr2lnkreWO L nc) (sr2lnkreHY L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc)
      (sr2lnkreFF L nc) (sr2lnkreΛ L) t Kc ks dg nT nF nB v (pool j))
    {o : Option (Sr2lcEdge numR numJ (sr2lnkraFam S L hk hL nc om η N es inst π rd).nPv)}
    (ho : o = sr2lnkreRf hk hL nc om η N es inst π rd φ v j x)
    {B pO : ℕ} (hpO : pO = L.np - 1) :
    dl 1 = (Γ).tag t (pool j) ∧ dl 2 = (Z).tagIx t ((Γ).tag t (pool j)) ∧
    dl 3 = (Z).famIx t ((Γ).tag t (pool j)) ∧
    ((sr2lnkrtEdXFlv l' (dl 1)
        (sr2lnkrtEdFlR (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreFV L nc) (sr2lnkreFT L nc)
          (sr2lnkreΛ L) t Kc ks nT nF nB x k' wd dg (dl 6) (dl 4)) numR
        (sr2lnkrtEdFlA (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc)
          (sr2lnkreΛ L) FTl OTl t Kc ks nT nF nB x k' wd dg (dl 7) (dl 5)) nPv : ℤ) =
        if o.isSome then 1 else 0) ∧
    (∀ y, o = some y → ∀ r < 12 + (1 + L.nb),
      ((sr2lnkrtEdRv2V (sr2lnkreΛ L).G r c v j
        (sr2lnkrtEdRv2KyV (if k' = dl 3 then 0 else 1) B (dl 1) l' k' (dl 3)
          (sr2lvgPack ((range (3 * nB * Wn)).filter fun p =>
            sr2lnkreBQm k' (dl 3) (sr2lnkreBEm (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc)
                (sr2lnkreWE0 L nc) (sr2lnkreWE1 L nc) (sr2lnkreHY L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L)
                t Kc ks Wn nT nF nB k' dg)
              (sr2lnkreBPm (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
                (sr2lnkreFT L nc) (sr2lnkreΛ L) t Kc ks Wn nT nF nB x k' dg) p &&
            !sr2lnkreBPm (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
              (sr2lnkreFT L nc) (sr2lnkreΛ L) t Kc ks Wn nT nF nB (dl 2) (dl 3) dg p)
            (sr2lnkreBFm Wn wd)))
        (sr2lnkrtEdFlR (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreFV L nc) (sr2lnkreFT L nc)
          (sr2lnkreΛ L) t Kc ks nT nF nB x k' wd dg (dl 6) (dl 4))
        (sr2lnkrtEdFlA (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc)
          (sr2lnkreΛ L) FTl OTl t Kc ks nT nF nB x k' wd dg (dl 7) (dl 5))
        (if (if k' = dl 3 then 0 else 1) = 0 then 0 else pO)
        (fun g => ((range (3 * nB * Wn)).filter fun p =>
          (sr2lnkreBPm (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
              (sr2lnkreFT L nc) (sr2lnkreΛ L) t Kc ks Wn nT nF nB (dl 2) (dl 3) dg p &&
            !sr2lnkreBQm k' (dl 3) (sr2lnkreBEm (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc)
                (sr2lnkreWE0 L nc) (sr2lnkreWE1 L nc) (sr2lnkreHY L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L)
                t Kc ks Wn nT nF nB k' dg)
              (sr2lnkreBPm (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
                (sr2lnkreFT L nc) (sr2lnkreΛ L) t Kc ks Wn nT nF nB x k' dg) p &&
            decide (p / Wn / 3 / Kc % (sr2lnkreΛ L).G = g))).card) (fun _ => 0) : ℕ) : ℤ) =
        sr2lnkrtEdRvV (sr2lnkreRowR hk hL nc om η N es inst π rd φ B)
          (sr2lnkreRowS hk hL nc om η N es inst π rd φ) (fun _ => []) (1 + L.nb) c y r) := by
  obtain ⟨ht, hKc, hks, hnT, hnF, hnB, hWn, hPA, hnPv, hdg, hpool, hFTl, hOTl, HH, hZ, hb, hoo, hE2, -⟩ := SM
  subst ht hKc hks hnT hnF hnB hWn hPA hnPv hdl hwd hk' hpO
  have ha := hpool j hj
  have hx' : x < (Z).nTag (sr2lnksT L nc η N es) := hx
  have hlam := sr2lnkrtEdEn_lamOf_ok (Γ) (sr2lnksT L nc η N es) (Z) x hx'
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := sr2lnkre_dl_eq hk hL nc om η N es (sr2lnksT L nc η N es) v
    (pool j) ((Γ).PA (sr2lnksT L nc η N es)) rfl
  have hwd' := sr2lnkre_wd_eq hk hL nc om η N es (sr2lnksT L nc η N es) φ hdg v (pool j)
  generalize pool j = a at *
  subst ha
  have hflag := sr2lnkre_flag_eq (L := L) (nc := nc) (hcap := sr2lnkp_caps hk hL nc) (om := om)
    (η := η) (N := N) (es := es) (sr2lnksT L nc η N es) φ (FV := sr2lnkreFV L nc)
    (FA := sr2lnkreFA L nc) (FT := sr2lnkreFT L nc) (Λ := sr2lnkreΛ L) (ks := (Γ).ks)
    rfl (fun _ _ => rfl) rfl rfl (sr2lnkre_FV_w hk hL nc om η N es)
    (sr2lnkre_FA_H hk hL nc om η N es).wA (HH.bsT _) hFTl hOTl
    (sr2lnkrtEdEnLamOf (Γ) (sr2lnksT L nc η N es) (Z))
    ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π) hv hj hlam.2.1 hwd' hdg
  refine ⟨d1, d2, d3, ?_, ?_⟩
  · rw [hl', d1, d4, d5, d6, d7, ho]
    rw [hlam.2.2] at hflag
    exact_mod_cast hflag
  · intro y hy r hr
    subst ho
    have hGe : sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) = L.nb := sr2lnks_G _ _ _ _ _ _
    obtain ⟨htg, hy1, hy2, hy3, hy4⟩ := sr2lnkre_Rf_some hk hL nc om η N es (sr2lnksT L nc η N es)
      ((Z).fp (sr2lnksT L nc η N es) φ) (sr2lnkrtEdEnLamOf (Γ) (sr2lnksT L nc η N es) (Z))
      ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π) hv hj hy
    rw [← hl'] at htg hy3 hy4
    have hl2 : (Z).tagIx (sr2lnksT L nc η N es) l' = x := by rw [hl']; exact hlam.2.2
    subst hl2
    have hl1 : (Γ).tag (sr2lnksT L nc η N es) l' = l' := htg
    have hfp := (Z).fp (sr2lnksT L nc η N es) φ
    -- row and pool
    have hRv := sr2lnkre_FlR_eq (L := L) (nc := nc) (hcap := sr2lnkp_caps hk hL nc) (om := om)
      (η := η) (N := N) (es := es) (sr2lnksT L nc η N es) φ (FV := sr2lnkreFV L nc)
      (FT := sr2lnkreFT L nc) (Λ := sr2lnkreΛ L) (ks := (Γ).ks) rfl (fun _ _ => rfl) rfl
      (sr2lnkre_FV_w hk hL nc om η N es) (HH.bsT _) l'
      ((Γ).nktBit ((Z).fp (sr2lnksT L nc η N es) φ) (sr2lnksT L nc η N es) v (π ⟨j, hj⟩).val)
      hwd' hdg (v / (Γ).PV (sr2lnksT L nc η N es))
    have hAv := sr2lnkre_FlA_eq (L := L) (nc := nc) (hcap := sr2lnkp_caps hk hL nc) (om := om)
      (η := η) (N := N) (es := es) (sr2lnksT L nc η N es) φ (FA := sr2lnkreFA L nc)
      (FT := sr2lnkreFT L nc) (Λ := sr2lnkreΛ L) (ks := (Γ).ks) rfl (fun _ _ => rfl) rfl
      (sr2lnkre_FA_H hk hL nc om η N es).wA (HH.bsT _) hFTl hOTl l'
      ((Γ).nktBit ((Z).fp (sr2lnksT L nc η N es) φ) (sr2lnksT L nc η N es) v (π ⟨j, hj⟩).val)
      hwd' hdg ((π ⟨j, hj⟩).val / (Γ).PA (sr2lnksT L nc η N es))
    have hy2' : y.2.1 = ⟨j, hj⟩ := Fin.ext hy2
    have hpt : (Γ).tag (sr2lnksT L nc η N es) y.2.2.2.val = l' := by
      rw [hy4]
      unfold sr2lnkrtEdRv
      simp only
      rw [Sr2lnklGeo.nkt_pool_tag, hl1]
    have hE : sr2lnktEdgeT (Γ) (sr2lnksT L nc η N es) ((Z).fp (sr2lnksT L nc η N es) φ)
        (sr2lnkreY hk hL nc om η N es φ) ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π) y =
        sr2lnktTupOf (Γ) (sr2lnksT L nc η N es) ((Z).fp (sr2lnksT L nc η N es) φ)
          (sr2lnkreY hk hL nc om η N es φ) ((Γ).tag (sr2lnksT L nc η N es) (π ⟨j, hj⟩).val) l'
          ((Γ).nktBit ((Z).fp (sr2lnksT L nc η N es) φ) (sr2lnksT L nc η N es) v (π ⟨j, hj⟩).val) := by
      unfold sr2lnktEdgeT
      rw [hpt, hy1, hy2']
      rfl
    have hbr := sr2lnkre_V_bridge (sr2lnksT L nc η N es) ((Z).fp (sr2lnksT L nc η N es) φ)
      (sr2lnkreY hk hL nc om η N es φ) ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π) B
      (sr2lnkrtEdBrPop 0 (L.np - 1))
      (sr2lnkrtEdBrSig (Γ) (sr2lnksT L nc η N es) ((Z).fp (sr2lnksT L nc η N es) φ)
        (sr2lnkreY hk hL nc om η N es φ)) y (c := c) (vv := v) (j := j)
      (R := (sr2lnkrtEdRv (Γ) (sr2lnksT L nc η N es) ((Z).fp (sr2lnksT L nc η N es) φ) v
        (π ⟨j, hj⟩).val l').1)
      (A := (sr2lnkrtEdRv (Γ) (sr2lnksT L nc η N es) ((Z).fp (sr2lnksT L nc η N es) φ) v
        (π ⟨j, hj⟩).val l').2)
      (key := sr2lnkrtEdKey B (sr2lnktEdgeT (Γ) (sr2lnksT L nc η N es) ((Z).fp (sr2lnksT L nc η N es) φ)
        (sr2lnkreY hk hL nc om η N es φ) ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π) y))
      (pop := sr2lnkrtEdBrPop 0 (L.np - 1) (sr2lnktEdgeT (Γ) (sr2lnksT L nc η N es)
        ((Z).fp (sr2lnksT L nc η N es) φ) (sr2lnkreY hk hL nc om η N es φ)
        ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π) y))
      (sig := fun g => (sr2lnkrtEdBrSig (Γ) (sr2lnksT L nc η N es) ((Z).fp (sr2lnksT L nc η N es) φ)
        (sr2lnkreY hk hL nc om η N es φ) (sr2lnktEdgeT (Γ) (sr2lnksT L nc η N es)
        ((Z).fp (sr2lnksT L nc η N es) φ) (sr2lnkreY hk hL nc om η N es φ)
        ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π) y)).getD g 0)
      hy1 hy2 hy3 hy4 rfl rfl (fun g _ => rfl) (sr2lnkrtEdBr_sig_len _ _ _ _ _) r
      (by rw [hGe]; exact hr)
    rw [hGe] at hbr
    refine Eq.trans ?_ hbr
    have hm3 : 3 * (Z).nBlk (sr2lnksT L nc η N es) * (Γ).nktW = (Γ).nktNPos (sr2lnksT L nc η N es) := by
      unfold Sr2lnkdSplit.nBlk Sr2lnklGeo.nktNPos; ring
    have hP : ∀ p < (Γ).nktNPos (sr2lnksT L nc η N es),
        sr2lnkreBPm (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
          (sr2lnkreFT L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es) (Γ).Kc (Γ).ks (Γ).nktW
          ((Z).nTag (sr2lnksT L nc η N es)) ((Z).nFam (sr2lnksT L nc η N es))
          ((Z).nBlk (sr2lnksT L nc η N es)) ((Z).tagIx (sr2lnksT L nc η N es) ((Γ).tag (sr2lnksT L nc η N es) (π ⟨j, hj⟩).val))
          ((Z).famIx (sr2lnksT L nc η N es) ((Γ).tag (sr2lnksT L nc η N es) (π ⟨j, hj⟩).val)) dg p = true ↔
        p ∈ (Γ).nktTgt ((Z).fp (sr2lnksT L nc η N es) φ) (sr2lnksT L nc η N es)
          ((Γ).tag (sr2lnksT L nc η N es) (π ⟨j, hj⟩).val) :=
      fun p hp => sr2lnkre_Pm_iff hk hL nc om η N es _ φ HH hdg _ hp
    have hTm : ∀ p < (Γ).nktNPos (sr2lnksT L nc η N es),
        sr2lnkreBPm (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
          (sr2lnkreFT L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es) (Γ).Kc (Γ).ks (Γ).nktW
          ((Z).nTag (sr2lnksT L nc η N es)) ((Z).nFam (sr2lnksT L nc η N es))
          ((Z).nBlk (sr2lnksT L nc η N es)) ((Z).tagIx (sr2lnksT L nc η N es) l')
          ((Z).famIx (sr2lnksT L nc η N es) l') dg p = true ↔
        p ∈ (Γ).nktTgt ((Z).fp (sr2lnksT L nc η N es) φ) (sr2lnksT L nc η N es) l' :=
      fun p hp => sr2lnkre_Pm_iff hk hL nc om η N es _ φ HH hdg l' hp
    have hEm : ∀ p < (Γ).nktNPos (sr2lnksT L nc η N es),
        sr2lnkreBEm (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWE0 L nc) (sr2lnkreWE1 L nc)
          (sr2lnkreHY L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es) (Γ).Kc (Γ).ks
          (Γ).nktW ((Z).nTag (sr2lnksT L nc η N es)) ((Z).nFam (sr2lnksT L nc η N es))
          ((Z).nBlk (sr2lnksT L nc η N es)) ((Z).famIx (sr2lnksT L nc η N es) l') dg p = true ↔
        p ∈ (sr2lnkreY hk hL nc om η N es φ).env ((Z).famIx (sr2lnksT L nc η N es) l') := by
      intro p hp
      have := sr2lnkre_Em_iff hk hL nc om η N es _ φ HH hZ hb hoo hE2 hdg l' hp
      rwa [hl1] at this
    have hQ := fun p (hp : p < (Γ).nktNPos (sr2lnksT L nc η N es)) =>
      sr2lnkre_Qm (Z) (sr2lnksT L nc η N es) ((Z).fp (sr2lnksT L nc η N es) φ) (l := (Γ).tag (sr2lnksT L nc η N es) (π ⟨j, hj⟩).val) (l' := l') (Pm := fun _ => false) rfl hp (hTm p hp) (hEm p hp)
    have hQr := sr2lnkrtEdZs_Q_sub (Γ) (sr2lnksT L nc η N es) ((Z).fp (sr2lnksT L nc η N es) φ) (Z)
      (sr2lnktB (Γ) (sr2lnkreY hk hL nc om η N es φ) ((Γ).tag (sr2lnksT L nc η N es) (π ⟨j, hj⟩).val) l')
      (sr2lnktK (Γ) (sr2lnkreY hk hL nc om η N es φ) ((Γ).tag (sr2lnksT L nc η N es) (π ⟨j, hj⟩).val) l')
    have hwdG : ∀ s' < sr2lnksT L nc η N es, ∀ g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es),
        ∀ c' < (Γ).Kc, ∀ k < 3,
        sr2lnkreWd (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
          (sr2lnkreHY L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
          (sr2lnkreΛ L) (sr2lnksT L nc η N es) (Γ).Kc (Γ).ks dg ((Z).nTag (sr2lnksT L nc η N es))
          ((Z).nFam (sr2lnksT L nc η N es)) ((Z).nBlk (sr2lnksT L nc η N es)) v (π ⟨j, hj⟩).val
          ((Z).bIx s' g c') k =
        (Γ).nktRd ((Γ).nktBit ((Z).fp (sr2lnksT L nc η N es) φ) (sr2lnksT L nc η N es) v (π ⟨j, hj⟩).val)
          s' g c' k := fun s' hs g hg c' hc k hk3 => hwd' s' hs g (by rw [← hGe]; exact hg) c' hc k hk3
    congr 1
    refine sr2lnkre_Rv2V_congr ?_ ?_ ?_ ?_ ?_ ?_
    · rfl
    · have hf : ∀ p ∈ sr2lnktZS (Γ) (sr2lnksT L nc η N es) ((Z).fp (sr2lnksT L nc η N es) φ)
          (sr2lnkreY hk hL nc om η N es φ)
          (sr2lnktB (Γ) (sr2lnkreY hk hL nc om η N es φ) ((Γ).tag (sr2lnksT L nc η N es) (π ⟨j, hj⟩).val) l')
          ((Γ).tag (sr2lnksT L nc η N es) (π ⟨j, hj⟩).val)
          (sr2lnktK (Γ) (sr2lnkreY hk hL nc om η N es φ) ((Γ).tag (sr2lnksT L nc η N es) (π ⟨j, hj⟩).val) l'),
          sr2lnkreBFm (Γ).nktW
            (sr2lnkreWd (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
              (sr2lnkreHY L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
              (sr2lnkreΛ L) (sr2lnksT L nc η N es) (Γ).Kc (Γ).ks dg ((Z).nTag (sr2lnksT L nc η N es))
              ((Z).nFam (sr2lnksT L nc η N es)) ((Z).nBlk (sr2lnksT L nc η N es)) v (π ⟨j, hj⟩).val) p =
          (Γ).nktBit ((Z).fp (sr2lnksT L nc η N es) φ) (sr2lnksT L nc η N es) v (π ⟨j, hj⟩).val p := by
        intro p hp
        have hp' : p < (Γ).nktNPos (sr2lnksT L nc η N es) :=
          Finset.mem_range.1 (hQr (Finset.mem_sdiff.1 hp).1)
        exact sr2lnkre_fb_eq (Z) (sr2lnksT L nc η N es) ((Z).fp (sr2lnksT L nc η N es) φ) hwdG hp'
      rw [d1, d3, d2, hm3, hE]
      exact sr2lnkre_key_eq (Z) (sr2lnksT L nc η N es) ((Z).fp (sr2lnksT L nc η N es) φ) rfl hP hQ hQr _ _ hf B
    · rw [d6, d4]; exact hRv
    · exact hAv
    · rw [d3, hE]
      have hB : sr2lnktB (Γ) (sr2lnkreY hk hL nc om η N es φ)
          ((Γ).tag (sr2lnksT L nc η N es) (π ⟨j, hj⟩).val) l' =
          decide ((Z).famIx (sr2lnksT L nc η N es) l' ≠
            (Z).famIx (sr2lnksT L nc η N es) ((Γ).tag (sr2lnksT L nc η N es) (π ⟨j, hj⟩).val)) := rfl
      by_cases h : (Z).famIx (sr2lnksT L nc η N es) l' =
          (Z).famIx (sr2lnksT L nc η N es) ((Γ).tag (sr2lnksT L nc η N es) (π ⟨j, hj⟩).val)
      · simp [sr2lnktTupOf, sr2lnkrtEdBrPop, hB, h]
      · simp [sr2lnktTupOf, sr2lnkrtEdBrPop, hB, h]
    · intro g hg
      have hGL := sr2lnkre_G (L := L) nc η N es
      have hsg := sr2lnkre_sig_eq (Z) (sr2lnksT L nc η N es) ((Z).fp (sr2lnksT L nc η N es) φ)
        (l := (Γ).tag (sr2lnksT L nc η N es) (π ⟨j, hj⟩).val) (l' := l') rfl hP hQ g
      rcases hsg with h | h
      · rw [d3, d2, hm3, hE, hGL]
        exact h
      · omega

end Sem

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
# Nested kind RAM, wEdges package: the per-call hypothesis `hcall` of `sr2lnkrePlH` (`ModSr2LayNestedKindRamEdDn16a`)

Prefix `sr2lnkre`. Agent E6.

## PUBLISHED STATEMENTS
* `sr2lnkre_hBZ_layout (h1 : PB + D ≤ REC) (hRS : REC + 8 * (cap + 1) ≤ SIDE) (hSX : SIDE + (cap + 1) * w ≤ EX) :
  ∀ c a, (PB ≤ a ∧ a < PB + D) → ¬ sr2lnkrtEdRwZ REC SIDE EX w cap c a` (use it to fill the field `hBZ` of `Sr2lnkreCallSem`,
  at `w = 1 + L.nb`).
* `sr2lnkre_hcall hk hL nc om η N es inst π rd φ (SM : Sr2lnkreCallSem ..) (hw : w = 1 + L.nb) (hpO : pO = L.np - 1)
  (H : Sr2lnkreCallNum lim (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc) (sr2lnkreWE0 L nc)
  (sr2lnkreWE1 L nc) (sr2lnkreHY L nc) FTl OTl (sr2lnkreFV L nc) .. ks mo C Pp t Kc FR nT nF nB M DW TT pO B Wn J Dm Wm Rm X wm
  wmV wf wm0 wm1 we0 we1 wy numR numJ fam.nPv REC SIDE EX w cap PB D PA TF TA TV) (hpX : ∀ j < numJ, pool j ≤ X)
  (hcells : ∀ x < nT, Rs (TT + 2x) ∧ Rs (TT + 2x + 1) ∧ μ0 (TT + 2x + 0) = lamOf x ∧ μ0 (TT + 2x + 1) = Z.famIx t (lamOf x))`
  : exactly the `hcall` of `sr2lnkrePlH` at `rf := sr2lnkreRf ..`, `rowR := sr2lnkreRowR .. φ B`, `rowS := sr2lnkreRowS .. φ`,
  `rowX := fun _ => []`, `nPv := fam.nPv`, `WM0 = WF = sr2lnkreWF`, `WM1 = WO = sr2lnkreWO`.
* `sr2lnkrePlH_inst`: `sr2lnkrePlH` with the hypothesis `hcall` replaced by `SM HN hcells` and the identification equations
  `hnPv hTab hMeta hWF hWO hHY hWM0 hWM1 hWE0 hWE1 hFV hFA hFT hFF hΛ hLw hpO hrf (HEq) hrowR (HEq) hrowS (HEq) hrowX`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The expression block is below the record zones (the layout slack): `hBZ` of `Sr2lnkreRxN`. -/
theorem sr2lnkre_hBZ_layout {PB D REC SIDE EX w cap : ℕ} (h1 : PB + D ≤ REC)
    (hRS : REC + 8 * (cap + 1) ≤ SIDE) (hSX : SIDE + (cap + 1) * w ≤ EX) :
    ∀ c a, (PB ≤ a ∧ a < PB + D) → ¬ sr2lnkrtEdRwZ REC SIDE EX w cap c a := by
  have h3 : SIDE ≤ EX := le_trans (Nat.le_add_right _ _) hSX
  intro c a ha hz
  obtain ⟨hc, h | h | h⟩ := hz <;> omega

section Hcall

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

local notation "Γ" => sr2lnkreΓ hk hL nc om η N es
local notation "Z" => sr2lnkreZ hk hL nc om η N es

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- **`hcall` of `sr2lnkrePlH` at the instance.** -/
theorem sr2lnkre_hcall {numR numI numJ wi w nP : ℕ} (inst : SrListInst numR numI numJ wi)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI wi)
    (φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).rad)
    {lim : Limits} {mo C Pp t Kc FR nT nF nB pO B Wn : ℕ} {ks dg : ℕ → ℕ} {FTl OTl : List ℕ}
    {X wm M Dm Wm Rm PA DW DL TT J wmV wf wm0 wm1 we0 we1 wy REC SIDE EX cap PB D : ℕ}
    {μ0 : ℕ → ℤ} {Rs : ℕ → Prop} {pool : ℕ → ℕ} {TF TA TV : ℕ} {FI : Sr2lnkrexrF} {wmS : ℕ}
    (SM : Sr2lnkreCallSem hk hL nc om η N es inst π rd φ FI t Kc ks nT nF nB Wn wmS PA
      (sr2lnkraFam S L hk hL nc om η N es inst π rd).nPv dg pool FTl OTl PB D REC SIDE EX cap)
    (hw : w = 1 + L.nb) (hpO : pO = L.np - 1)
    (H : Sr2lnkreCallNum lim (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
      (sr2lnkreWE0 L nc) (sr2lnkreWE1 L nc) (sr2lnkreHY L nc) FTl OTl (sr2lnkreFV L nc) (sr2lnkreFA L nc)
      (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L) ks mo C Pp t Kc FR nT nF nB M DW TT
      pO B Wn J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ
      (sr2lnkraFam S L hk hL nc om η N es inst π rd).nPv REC SIDE EX w cap PB D PA TF TA TV)
    (hpX : ∀ j < numJ, pool j ≤ X)
    (hcells : ∀ x < nT, Rs (TT + 2 * x) ∧ Rs (TT + 2 * x + 1) ∧
      μ0 (TT + 2 * x + 0) = ((sr2lnkrtEdEnLamOf (Γ) t (Z) x : ℕ) : ℤ) ∧
      μ0 (TT + 2 * x + 1) = (((Z).famIx t (sr2lnkrtEdEnLamOf (Γ) t (Z) x) : ℕ) : ℤ)) :
    ∀ v < numR, ∀ j < numJ, sr2lnkrtEdEnEn inst v j = true → ∀ x < nT,
      ∀ c, c + (sr2lnkreRf hk hL nc om η N es inst π rd φ v j x).toList.length ≤ cap → ∃ l' k',
      Sr2lnkreRxN (E := Sr2lcEdge numR numJ (sr2lnkraFam S L hk hL nc om η N es inst π rd).nPv) lim
        (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
        (sr2lnkreWE0 L nc) (sr2lnkreWE1 L nc) (sr2lnkreHY L nc) FTl OTl (sr2lnkreFV L nc)
        (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L) ks mo C Pp t Kc FR nT nF nB M
        x DW DL TT l' k' pO B Wn v j c
        (sr2lnkreDl (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
          (sr2lnkreHY L nc) (sr2lnkreΛ L) t Kc ks v (pool j) PA) J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy
        numR (sr2lnkraFam S L hk hL nc om η N es inst π rd).nPv REC SIDE EX w cap PB D
        (sr2lnkreWd (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
          (sr2lnkreHY L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
          (sr2lnkreΛ L) t Kc ks dg nT nF nB v (pool j)) dg
        (sr2lnkreRowR hk hL nc om η N es inst π rd φ B) (sr2lnkreRowS hk hL nc om η N es inst π rd φ)
        (fun _ => []) (sr2lnkreRf hk hL nc om η N es inst π rd φ v j x) TF TA TV ∧
      Sr2lnkreMemN lim PB D μ0 Rs (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc)
        (sr2lnkreWO L nc) (sr2lnkreHY L nc) FTl OTl (sr2lnkreFV L nc) (sr2lnkreFA L nc)
        (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L) ks dg t Kc FR DW nT nF nB M
        X wm Dm Wm Rm PA TT x l' k' v (pool j) J wmV wf := by
  subst hw
  intro v hv j hj _ x hx c hcap
  have hnT := SM.hnT
  have hnF := SM.hnF
  have hxZ : x < (Z).nTag t := hnT ▸ hx
  have hlam := sr2lnkrtEdEn_lamOf_ok (Γ) t (Z) x hxZ
  have hsem := sr2lnkre_hcall_sem hk hL nc om η N es inst π rd φ SM hv hj hx (c := c) rfl rfl rfl rfl rfl hpO
    (B := B)
  obtain ⟨d1, d2, d3, hflag, hword⟩ := hsem
  have hl' : sr2lnkrtEdEnLamOf (Γ) t (Z) x < ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod := by
    rw [SM.hKc, SM.hks, sr2lnkre_FA_bs]
    exact hlam.1
  have hk' : (Z).famIx t (sr2lnkrtEdEnLamOf (Γ) t (Z) x) < nF := hnF ▸ sr2lnkec_famIx_lt (Z) t _
  have htx : sr2lnkreDl (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
      (sr2lnkreHY L nc) (sr2lnkreΛ L) t Kc ks v (pool j) PA 2 < nT := by
    rw [d2, hnT]; exact sr2lnkec_tagIx_lt (Z) t _
  have hfx : sr2lnkreDl (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
      (sr2lnkreHY L nc) (sr2lnkreΛ L) t Kc ks v (pool j) PA 3 < nF := by
    rw [d3, hnF]; exact sr2lnkec_famIx_lt (Z) t _
  have hc' : c ≤ cap := by omega
  obtain ⟨Rn, Mn⟩ := sr2lnkre_hcall_num H (WF := sr2lnkreWF L nc) (WO := sr2lnkreWO L nc)
    (wd := sr2lnkreWd (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
          (sr2lnkreHY L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
          (sr2lnkreΛ L) t Kc ks dg nT nF nB v (pool j)) (dg := dg) hv hj hx hc' (hpX j hj) hl' hk' htx hfx
  obtain ⟨hr0, hr1, ht0, ht1⟩ := hcells x hx
  exact ⟨_, _, Rn.toN hflag hword hcap (SM.hBZ c), Mn.toN hr0 hr1 ht0 ht1⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **`sr2lnkrePlH` at the instance**: the `hcall` hypothesis is replaced by the call semantic bundle `SM`, the
numeric bundle `HN`, the tag cells `hcells`, and the equations identifying the generic names. -/
theorem sr2lnkrePlH_inst {lim : Limits} {Pg : Program} {d iPrep iE iF iS iA iV iDiv iPow iLog : ℕ}
    {iRecv iFr iSr iAr iVr iFlag : ℕ}
    (hp : Pg[iPrep]? = some (sr2lnkrtEdRvQBody iE iF))
    (hf : Pg[iF]? = some (sr2lnkrtEdRvFBody iS)) (hs : Pg[iS]? = some (sr2lnkrtEdRvSBody iA iV))
    {Tab Meta WF WO HY WM0 WM1 WE0 WE1 FTl OTl : List ℕ} {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL}
    {mo C Pp t Kc FR nT nF nB POOL : ℕ} {ks dg : ℕ → ℕ} {X wm M Dm Wm Rm PA : ℕ}
    (hE : Pg[iE]? = some (sr2lnkrexBody 4 3 iDiv iPow iLog sr2lnkrtEdEfE))
    (hA : Pg[iA]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog sr2lnkrtEdSgAE))
    (hV : Pg[iV]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog
      (sr2lnkrtEdSvE Tab Meta WF WO HY FV FA FT FF Λ mo)))
    (hdiv : Pg[iDiv]? = some srDivNatBody) (hpow : Pg[iPow]? = some paPow2Body)
    (hlog : Pg[iLog]? = some srLog2Body)
    -- the receiver procedures
    (hpR : Pg[iRecv]? = some (sr2lnkrtEdRvBody iFlag iFr))
    (hfR : Pg[iFr]? = some (sr2lnkrtEdRvFBody iSr))
    (hsR : Pg[iSr]? = some (sr2lnkrtEdRvSBody iAr iVr))
    {Wn : ℕ}
    (hFlp : Pg[iFlag]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog
      (sr2lnkrtEdFlE mo Tab Meta FV FA FT Λ FTl OTl)))
    (hAp : Pg[iAr]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog sr2lnkrtEdRxAE))
    (hVp : Pg[iVr]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog
      (sr2lnkrtEdVE mo Wn Λ.G Tab Meta FV FA FT Λ FTl OTl
        (sr2lnkrtEdRv2Df (sr2lnkrtEdBdET' Tab Meta WM0 WM1 WE0 WE1 HY FT FF Λ Wn)
          (sr2lnkrtEdBdEP Tab Meta WM0 WM1 FT Λ Wn))
        (fun l lp => sr2lnkrtTuNxDbE 14 Wn l lp) (sr2lnkrtEdBdEP Tab Meta WM0 WM1 FT Λ Wn)
        (sr2lnkrtEdBdET' Tab Meta WM0 WM1 WE0 WE1 HY FT FF Λ Wn))))
    {numR numI numJ wi w : ℕ} {inst : SrListInst numR numI numJ wi}
    {PB D DW DL LO TT B pO J wmV wf wm0 wm1 we0 we1 wy : ℕ} {μ0 : ℕ → ℤ} {Rs : ℕ → Prop} {pool lo : ℕ → ℕ}
    {nPv REC SIDE EX cap : ℕ}
    (H : Sr2lnkrtEdSvH lim.word lim.space PB D μ0 Tab Meta WF WO HY FV FA FT FF Λ mo C Pp t Kc FR
      nT nF nB POOL ks dg X wm M Dm Wm Rm PA)
    (hDE : 4 + sr2lnkrexDep sr2lnkrtEdEfE ≤ D) (hDA : 7 + sr2lnkrexDep sr2lnkrtEdSgAE ≤ D)
    (hDV : 7 + sr2lnkrexDep (sr2lnkrtEdSvE Tab Meta WF WO HY FV FA FT FF Λ mo) ≤ D)
    (hsp : PB + D ≤ lim.space) (hd : d + 7 < lim.depth)
    -- the context record
    (hC0 : μ0 C = PB) (hC1 : μ0 (C + 1) = ((12 + w : ℕ) : ℤ)) (hC2 : μ0 (C + 2) = REC)
    (hC3 : μ0 (C + 3) = SIDE) (hC4 : μ0 (C + 4) = EX) (hC5 : μ0 (C + 5) = w)
    (h9 : μ0 (C + 9) = LO) (h10 : μ0 (C + 10) = numJ) (hC11 : μ0 (C + 11) = numR)
    (hC12 : μ0 (C + 12) = nPv) (hC13 : μ0 (C + 13) = B)
    (h14 : μ0 (C + 14) = DW) (h15 : μ0 (C + 15) = DL) (hC16 : μ0 (C + 16) = TT)
    (h17 : μ0 (C + 17) = 3 * nB + 8) (hC18 : μ0 (C + 18) = pO)
    (hCo : ∀ k < 19, C + k < PB ∨ PB + D ≤ C + k) (hCS : C + 18 < lim.space)
    -- the staging zone
    (hDW : DW + (3 * nB + 8) ≤ lim.space) (hDL : DL + 8 ≤ lim.space)
    (hDd : DW + 3 * nB ≤ DL ∨ DL + 8 ≤ DW)
    (hZB : ∀ a, sr2lnkrtEdPqZd DW DL nB a → ¬ (PB ≤ a ∧ a < PB + D))
    (hZR : ∀ a, sr2lnkrtEdPqZd DW DL nB a → ∀ c, ¬ sr2lnkrtEdRwZ REC SIDE EX w cap c a)
    (hDLo : ∀ i < 8, DL + i < PB ∨ PB + D ≤ DL + i)
    (hDWo : DW + 3 * nB ≤ PB ∨ PB + D ≤ DW) (hDWM : DW ≤ M)
    -- the CSR offsets and the pool
    (hlo : ∀ idx ≤ numR * numJ, μ0 (LO + idx) = lo idx) (hloS : ∀ idx ≤ numR * numJ, lo idx ≤ lim.space)
    (hLOB : LO + numR * numJ < PB)
    (hne : ∀ v (hv : v < numR) j (hj : j < numJ),
      (inst.L ⟨v, hv⟩ ⟨j, hj⟩).Nonempty ↔ lo (v * numJ + j) < lo (v * numJ + j + 1))
    (hpool : ∀ j < numJ, μ0 (POOL + j) = pool j) (hpX : ∀ j < numJ, pool j ≤ X)
    (hPj : POOL + numJ ≤ lim.space) (hPo : ∀ j < numJ, POOL + j < PB ∨ PB + D ≤ POOL + j)
    (hRX : numR ≤ X + 1) (hRS : numR + numJ + numJ ≤ lim.space)
    -- the read set
    (hRsC : ∀ k < 19, Rs (C + k)) (hRsP : ∀ i < Λ.kOff + Λ.G + mo + 15, Rs (Pp + i))
    (hRsF : ∀ i < nB * (nT + nF), Rs (FR + i)) (hRsL : ∀ idx ≤ numR * numJ, Rs (LO + idx))
    (hRsO : ∀ j < numJ, Rs (POOL + j))
    (hRsB : ∀ a, Rs a → ¬ (PB ≤ a ∧ a < PB + D))
    (hRsZ : ∀ a, Rs a → ¬ sr2lnkrtEdPqZd DW DL nB a)
    (hRsR : ∀ a, Rs a → ∀ c, ¬ sr2lnkrtEdRwZ REC SIDE EX w cap c a)
    -- the receivers
    {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ) {nP : ℕ}
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI wi)
    (φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).rad)
    {FI : Sr2lnkrexrF} {wmS : ℕ}
    (rowR : Sr2lcEdge numR numJ nPv × ℕ → List ℤ) (rowS rowX : Sr2lcEdge numR numJ nPv → List ℤ)
    (rf : ℕ → ℕ → ℕ → Option (Sr2lcEdge numR numJ nPv))
    {TF TA TV Tp : ℕ}
    (hnPv : nPv = (sr2lnkraFam S L hk hL nc om η N es inst π rd).nPv)
    (hTab : Tab = sr2lnkrfTab L nc om) (hMeta : Meta = sr2lnkrfMeta L nc)
    (hWF : WF = sr2lnkreWF L nc) (hWO : WO = sr2lnkreWO L nc) (hHY : HY = sr2lnkreHY L nc)
    (hWM0 : WM0 = sr2lnkreWF L nc) (hWM1 : WM1 = sr2lnkreWO L nc)
    (hWE0 : WE0 = sr2lnkreWE0 L nc) (hWE1 : WE1 = sr2lnkreWE1 L nc)
    (hFV : FV = sr2lnkreFV L nc) (hFA : FA = sr2lnkreFA L nc) (hFT : FT = sr2lnkreFT L nc)
    (hFF : FF = sr2lnkreFF L nc) (hΛ : Λ = sr2lnkreΛ L)
    (hLw : w = 1 + L.nb) (hpO : pO = L.np - 1)
    (SM : Sr2lnkreCallSem hk hL nc om η N es inst π rd φ FI t Kc ks nT nF nB Wn wmS PA nPv dg pool
      FTl OTl PB D REC SIDE EX cap)
    (HN : Sr2lnkreCallNum lim Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks mo C Pp t Kc FR nT nF nB M DW TT
      pO B Wn J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv REC SIDE EX w cap PB D PA TF TA TV)
    (hcells : ∀ x < nT, Rs (TT + 2 * x) ∧ Rs (TT + 2 * x + 1) ∧
      μ0 (TT + 2 * x + 0) = ((sr2lnkrtEdEnLamOf (sr2lnkreΓ hk hL nc om η N es) t (sr2lnkreZ hk hL nc om η N es) x : ℕ) : ℤ) ∧
      μ0 (TT + 2 * x + 1) = (((sr2lnkreZ hk hL nc om η N es).famIx t (sr2lnkrtEdEnLamOf (sr2lnkreΓ hk hL nc om η N es) t (sr2lnkreZ hk hL nc om η N es) x) : ℕ) : ℤ))
    (hrf : HEq rf (sr2lnkreRf hk hL nc om η N es inst π rd φ))
    (hrowR : HEq rowR (sr2lnkreRowR hk hL nc om η N es inst π rd φ B))
    (hrowS : HEq rowS (sr2lnkreRowS hk hL nc om η N es inst π rd φ)) (hrowX : rowX = fun _ => [])
    (hTp : sr2lnkrePqT Tab Meta WF WO HY FV FA FT FF Λ t Kc ks nB X wm Dm Rm PA ≤ Tp) :
    Sr2lnkrtEdPlH lim Pg iPrep iRecv (d + 3) (d + 4)
      (Sr2lnkrtEdRwRec REC SIDE EX w cap rowR rowS rowX) (sr2lnkrtEdRwZ REC SIDE EX w cap)
      (fun a => PB ≤ a ∧ a < PB + D) (fun a => (PB ≤ a ∧ a < PB + D) ∨ sr2lnkrtEdPqZd DW DL nB a)
      (sr2lnkrtEdEnEn inst) rf numR numJ nT C cap Tp (sr2lnkrtEdRvT (12 + w) TF TA TV)
      (sr2lnkrtEdPqG Rs μ0)
      (fun v j => sr2lnkrtEdPqD Rs μ0 DW DL nB
        (fun v j r => sr2lnkrtEdSvV Tab Meta WF WO HY FV FA FT FF Λ t Kc ks dg nT nF nB v (pool j) PA r)
        v j) := by
  subst hnPv hTab hMeta hWF hWO hHY hWM0 hWM1 hWE0 hWE1 hFV hFA hFT hFF hΛ hrowX
  obtain rfl := eq_of_heq hrf
  obtain rfl := eq_of_heq hrowR
  obtain rfl := eq_of_heq hrowS
  subst hLw hpO
  exact sr2lnkrePlH hp hf hs hE hA hV hdiv hpow hlog hpR hfR hsR hFlp hAp hVp H hDE hDA hDV hsp hd hC0 hC1
    hC2 hC3 hC4 hC5 h9 h10 hC11 hC12 hC13 h14 h15 hC16 h17 hC18 hCo hCS hDW hDL hDd hZB hZR hDLo hDWo hDWM
    hlo hloS hLOB hne hpool hpX hPj hPo hRX hRS hRsC hRsP hRsF hRsL hRsO hRsB hRsZ hRsR _ _ _ _
    (sr2lnkre_hcall hk hL nc om η N es inst π rd φ SM rfl rfl HN hpX hcells) hTp

end Hcall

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
# Nested kind RAM, wEdges package: `Sr2lnkreCallNum` at the instance (`ModSr2LayNestedKindRamEdDn16b`)

Prefix `sr2lnkre`. Agent E6.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

structure Sr2lnkreCallLay (lim : Limits) (Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl : List ℕ)
    (FV FA FT FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ)
    (mo C P t Kc FR nT nF nB M DW TT pO B Wn : ℕ)
    (J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv REC SIDE EX w cap PB D PA : ℕ)
    (TF TA TV : ℕ) : Prop where
  hDF : 7 + sr2lnkrexDep (sr2lnkrtEdFlE mo Tab Meta FV FA FT Λ FTl OTl) ≤ D
  hDA : 7 + sr2lnkrexDep sr2lnkrtEdRxAE ≤ D
  hDV : 7 + sr2lnkrexDep (sr2lnkrtEdVE mo Wn Λ.G Tab Meta FV FA FT Λ FTl OTl
          (sr2lnkrtEdRv2Df (sr2lnkrtEdBdET' Tab Meta WM0 WM1 WE0 WE1 HY FT FF Λ Wn)
            (sr2lnkrtEdBdEP Tab Meta WM0 WM1 FT Λ Wn))
          (fun l lp => sr2lnkrtTuNxDbE 14 Wn l lp) (sr2lnkrtEdBdEP Tab Meta WM0 WM1 FT Λ Wn)
          (sr2lnkrtEdBdET' Tab Meta WM0 WM1 WE0 WE1 HY FT FF Λ Wn)) ≤ D
  hD7 : 7 ≤ D
  hsp : PB + D ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hcw : (cap : ℤ) ≤ lim.word
  hnw : ((12 + w : ℕ) : ℤ) ≤ lim.word
  hCo : ∀ k < 19, C + k < PB ∨ PB + D ≤ C + k
  hCR : C + 2 ≤ REC
  hCS : C + 6 ≤ lim.space
  hRS : REC + 8 * (cap + 1) ≤ SIDE
  hSX : SIDE + (cap + 1) * w ≤ EX
  hXs : EX + 4 * (cap + 1) ≤ lim.space
  hTF : sr2lnkreRxTF Tab Meta FV FA FT Λ FTl OTl t Kc ks nB X wm wmV wf Wm Dm Rm ≤ TF
  hTA : 10 * 7 + 1000 + 10 ≤ TA
  hTV : sr2lnkreRxTV Tab Meta WM0 WM1 WE0 WE1 HY FV FA FT FF Λ FTl OTl t Kc ks nB X wm wmV wf wm0 wm1 we0 we1 wy
        Wm Dm Rm Wn ≤ TV
  hTT : TT + 2 * nT ≤ lim.space
  hTTo : ∀ i < 2 * nT, TT + i < PB ∨ PB + D ≤ TT + i
  hkS : P + Λ.kOff + Λ.G ≤ lim.space
  hJ4 : 6 * Λ.G ≤ J
  hWm0 : 2 ^ wm0 ≤ Wm
  hWm1 : 2 ^ wm1 ≤ Wm
  hWe0 : 2 ^ we0 ≤ Wm
  hWe1 : 2 ^ we1 ≤ Wm
  HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M
  hnTX : nT ≤ X + 1
  hnFX : nF ≤ X + 1
  hDmT : (FT.bs Λ t Kc ks).prod ≤ Dm
  hDmF : nF * 2 ^ wy ≤ Dm
  hPAB : (FA.bs Λ t Kc ks).prod ≤ B
  hnFB : nF ≤ B
  hB1 : 1 ≤ B
  hSM : lim.space ≤ M
  hMW : (M : ℤ) ≤ lim.word
  hZM : sr2lnkreZb WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV wf wm0
    wm1 we0 we1 wy numR numJ nPv w cap PA + FR ≤ M
  hZD : sr2lnkreZb WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks t Kc FR nT nF nB DW pO B Wn J Dm Wm X wm wmV wf wm0
    wm1 we0 we1 wy numR numJ nPv w cap PA + DW ≤ M

section Inst

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

set_option maxHeartbeats 4000000 in
/-- **`Sr2lnkreCallNum` at the instance.** -/
theorem sr2lnkreCallNum_inst (hnc : 0 < nc) (hη : 0 ≤ η) (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N)
    (hdom : S.dom (es.map (srExchRate N)))
    {lim : Limits} {Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl : List ℕ} {FV FA FT FF : Sr2lnkrexrF}
    {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {mo C P t Kc FR nT nF nB M DW TT pO B Wn : ℕ}
    {J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv REC SIDE EX w cap PB D PA : ℕ} {TF TA TV : ℕ}
    (hWM0 : WM0 = sr2lnkreWF L nc) (hWM1 : WM1 = sr2lnkreWO L nc)
    (hWE0 : WE0 = sr2lnkreWE0 L nc) (hWE1 : WE1 = sr2lnkreWE1 L nc) (hHY : HY = sr2lnkreHY L nc)
    (hFV : FV = sr2lnkreFV L nc) (hFA : FA = sr2lnkreFA L nc) (hFT : FT = sr2lnkreFT L nc)
    (hFF : FF = sr2lnkreFF L nc) (hΛ : Λ = sr2lnkreΛ L)
    (hKc : Kc = (sr2lnkreΓ hk hL nc om η N es).Kc) (hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks)
    (hWn : 1 ≤ Wn)
    (hnB : nB = (sr2lnkreZ hk hL nc om η N es).nBlk t)
    (hFTl : ∀ g < L.nb, FTl.getD g 0 = (sr2lnkreΓ hk hL nc om η N es).fT g) (hFTn : FTl.length = L.nb)
    (hOTl : ∀ g < L.nb, OTl.getD g 0 = (sr2lnkreΓ hk hL nc om η N es).oT g) (hOTn : OTl.length = L.nb)
    (hm : wm = sr2lnkreWm L nc) (hmV : wmV = sr2lnkreWm L nc) (hf : wf = sr2lnkreWm L nc)
    (hm0 : wm0 = sr2lnkreWm L nc) (hm1 : wm1 = sr2lnkreWm L nc) (he0 : we0 = sr2lnkreWm L nc)
    (he1 : we1 = sr2lnkreWm L nc) (hy : wy = sr2lnkreWm L nc)
    (Lay : Sr2lnkreCallLay lim Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks mo C P t Kc FR nT nF nB M DW
      TT pO B Wn J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv REC SIDE EX w cap PB D PA TF TA TV) :
    Sr2lnkreCallNum lim Tab Meta WM0 WM1 WE0 WE1 HY FTl OTl FV FA FT FF Λ ks mo C P t Kc FR nT nF nB M DW TT pO B
      Wn J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv REC SIDE EX w cap PB D PA TF TA TV := by
  subst hWM0 hWM1 hWE0 hWE1 hHY hFV hFA hFT hFF hΛ hm hmV hf hm0 hm1 he0 he1 hy
  have hG1 : 1 ≤ L.nb := hL.nb_pos
  have hWw : ∀ g, g < L.nb → sr2lnksFT L nc g ≤ sr2lnkreWm L nc ∧ sr2lnksOT L nc g ≤ sr2lnkreWm L nc :=
    fun g hg => ⟨sr2lnkre_w_le L nc hg (Or.inl rfl), sr2lnkre_w_le L nc hg (Or.inr (Or.inr (Or.inl rfl)))⟩
  refine
    { hDF := Lay.hDF, hDA := Lay.hDA, hDV := Lay.hDV, hD7 := Lay.hD7, hsp := Lay.hsp, hsw := Lay.hsw,
      hcw := Lay.hcw, hnw := Lay.hnw, hCo := Lay.hCo, hCR := Lay.hCR, hCS := Lay.hCS, hRS := Lay.hRS,
      hSX := Lay.hSX, hXs := Lay.hXs, hTF := Lay.hTF, hTA := Lay.hTA, hTV := Lay.hTV, hTT := Lay.hTT,
      hTTo := Lay.hTTo, hlP := rfl, hlt := rfl, hlK := rfl, Kc0 := ?_, ksle := ?_, hG := hG1, hWn := ?_,
      hB1 := Lay.hB1, hnB := ?_, hkS := Lay.hkS, hJ4 := Lay.hJ4, hnkT := rfl, hnkV := rfl, hnkA := rfl,
      hnkF := rfl, hwlT := fun y hy => sr2lnkreFT_le nc hy, hwlF := fun y hy => sr2lnkreFF_le nc hy,
      hwlV := fun y hy => sr2lnkreFV_le nc hy, hwlA := fun y hy => sr2lnkreFA_le nc hy,
      hFTl := ?_, hOTl := ?_, hwm0 := fun y hy => sr2lnkreWF_le nc hy,
      hwm1 := fun y hy => sr2lnkreWO_le nc hy, hwe0 := fun y hy => sr2lnkreWE0_le L nc hy,
      hwe1 := fun y hy => sr2lnkreWE1_le L nc hy, hWm0 := Lay.hWm0, hWm1 := Lay.hWm1, hWe0 := Lay.hWe0,
      hWe1 := Lay.hWe1, hwY := fun y hy => sr2lnkreHY_le nc hy, HT := Lay.HT, hnTX := Lay.hnTX,
      hnFX := Lay.hnFX, hDmT := Lay.hDmT, hDmF := Lay.hDmF, hPAB := Lay.hPAB, hnFB := Lay.hnFB,
      hSM := Lay.hSM, hMW := Lay.hMW, hZM := Lay.hZM, hZD := Lay.hZD }
  · rw [hKc]; exact sr2lnkre_Kc_pos hk hL nc hnc om hη hN hdom
  · intro g _
    rw [hKc, hks]
    exact sr2lnks_kc_le L nc η N es g
  · exact hWn
  · rw [hnB, hKc]
    unfold Sr2lnkdSplit.nBlk
    rw [sr2lnkre_G nc η N es]
  · intro y hy
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hy
    have hi' : i < L.nb := hFTn ▸ hi
    have h1 := hFTl i hi'
    rw [List.getD_eq_getElem _ _ hi, e] at h1
    rw [h1]; exact (hWw i hi').1
  · intro y hy
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hy
    have hi' : i < L.nb := hOTn ▸ hi
    have h1 := hOTl i hi'
    rw [List.getD_eq_getElem _ _ hi, e] at h1
    rw [h1]; exact (hWw i hi').2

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
# `sr2lnkra_ed_done`: the staging bundle `Sr2lnkrtEdSvH` at the instance (`ModSr2LayNestedKindRamEdDn18l`)

Prefix `sr2lnkreDn18`. Agent EB2. `sr2lnkreDn18_SvH_inst`: `Sr2lnkrtEdSvH` from the numeric bundle `HN : Sr2lnkreCallNum` (all the word
bounds come from `HN.hZM`, `HN.hMW` through `sr2lnkreDn18_svarith`), the memory facts at the filled memory `ν` (`C+6 = P`, `C+7 = FR`,
`C+8 = POOL`, digits at `FR`) and the layout facts. Uses `sr2lnkrfd_SvH'` (variable `Wm`, `cwW : prod FV + 2^wm * prod FA <= Wm`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section SvHI

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
  (hX : Sr2lnkrbXOk L.nb nX ssX) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))

include hη hX hdom

set_option maxHeartbeats 8000000 in
theorem sr2lnkreDn18_SvH_inst {lim : Limits} {FTl OTl : List ℕ}
    {mo C P t Kc FR nT nF nB M DW TT pO B Wn : ℕ} {ks dg : ℕ → ℕ} {POOL : ℕ} {ν : ℕ → ℤ}
    {J Dm Wm Rm X wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv REC SIDE EX w cap PB D PA : ℕ} {TF TA TV : ℕ}
    (HN : Sr2lnkreCallNum lim (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
      (sr2lnkreWE0 L nc) (sr2lnkreWE1 L nc) (sr2lnkreHY L nc) FTl OTl (sr2lnkreFV L nc) (sr2lnkreFA L nc)
      (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L) ks mo C P t Kc FR nT nF nB M DW TT pO B Wn J Dm Wm Rm X
      wm wmV wf wm0 wm1 we0 we1 wy numR numJ nPv REC SIDE EX w cap PB D PA TF TA TV)
    (hmo : mo = sr2lnkrmM L.nb) (hm : wm = sr2lnkreWm L nc)
    (ht : t = sr2lnksT L nc η N es) (hKc : Kc = (sr2lnkreΓ hk hL nc om η N es).Kc)
    (hnT : nT = (sr2lnkreZ hk hL nc om η N es).nTag t) (hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam t)
    (hnB : nB = (sr2lnkreZ hk hL nc om η N es).nBlk t) (hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks)
    (hPA : PA = (sr2lnkreΓ hk hL nc om η N es).PA t)
    (hcwW : ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod +
      2 ^ wm * ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod ≤ Wm)
    (hWm0 : sr2lnkreTbW L nc om ≤ Wm)
    (hseg : Seg ν P (sr2lnkrfPar L nc η nX ssX N es))
    (hTTe : TT = C + 19) (hnT1 : 1 ≤ nT) (hnB1 : 1 ≤ PA)
    (C6 : ν (C + 6) = P) (C7 : ν (C + 7) = FR) (C8 : ν (C + 8) = POOL)
    (Pout : PB + D ≤ P) (FRS : FR + nB * (nT + nF) ≤ lim.space) (POOLS : POOL + 1 ≤ lim.space)
    (hFR : FR + nB * (nT + nF) ≤ PB ∨ PB + D ≤ FR)
    (hdg : ∀ i < nB * (nT + nF), ν (FR + i) = (dg i : ℤ)) (hdD : ∀ i < nB * (nT + nF), dg i ≤ Dm)
    (hTbM : sr2lnkreTbK L nc om Dm + Wm ≤ M)
    (hfdD : ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod ≤ Dm) :
    Sr2lnkrtEdSvH lim.word lim.space PB D ν (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc)
      (sr2lnkreWO L nc) (sr2lnkreHY L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc)
      (sr2lnkreFF L nc) (sr2lnkreΛ L) (sr2lnkrmM L.nb) C P t Kc FR nT nF nB POOL ks dg X wm M Dm Wm
      (sr2lnkreTbR L nc) PA := by
  have hZb := HN.hZM
  have hZp := sr2lnkreDn18_Zp_le_Zs (WM0 := sr2lnkreWF L nc) (WM1 := sr2lnkreWO L nc) (WE0 := sr2lnkreWE0 L nc)
    (WE1 := sr2lnkreWE1 L nc) (HY := sr2lnkreHY L nc) (FTl := FTl) (OTl := OTl) (FV := sr2lnkreFV L nc)
    (FA := sr2lnkreFA L nc) (FT := sr2lnkreFT L nc) (FF := sr2lnkreFF L nc) (Λ := sr2lnkreΛ L) (ks := ks)
    (t := t) (Kc := Kc) (FR := FR) (nT := nT) (nF := nF) (nB := nB) (DW := DW) (pO := pO) (B := B) (Wn := Wn)
    (J := J) (Dm := Dm) (Wm := Wm) (X := X) (wm := wm) (wmV := wmV) (wf := wf) (wm0 := wm0) (wm1 := wm1)
    (we0 := we0) (we1 := we1) (wy := wy) (numR := numR) (numJ := numJ) (nPv := nPv) (w := w) (cap := cap)
    (PA := PA) HN.hJ4 HN.hG HN.hWn
  unfold sr2lnkreZb at hZb
  have hZ' : 128 * sr2lnkreDn18Zp nT nF nB Kc (sr2lnkreΛ L).G t X wm Wn (sr2lnkreFA L nc).wl.length
      (sr2lnkreFT L nc).wl.length (sr2lnkreFF L nc).wl.length (sr2lnkreHY L nc).length
      ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod ((sr2lnkreFT L nc).bs (sr2lnkreΛ L) t Kc ks).prod
      ((sr2lnkreFF L nc).bs (sr2lnkreΛ L) t Kc ks).prod (sr2lnkreFV L nc).wl.length
      ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod PA Wm (sr2lnkreWF L nc).length
      (sr2lnkreWO L nc).length ≤ M := by omega
  have hnBe : t * (sr2lnkreΛ L).G * Kc = nB := HN.hnB.symm
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ :=
    sr2lnkreDn18_svarith hnBe HN.hWn HN.hG hcwW hZ'
  have hMW := HN.hMW
  have hcast : ∀ n : ℕ, n ≤ M → (n : ℤ) ≤ lim.word := fun n hn => le_trans (by exact_mod_cast hn) hMW
  have hGn : (sr2lnkreΛ L).G = L.nb := rfl
  have hnkV := HN.hnkV
  have hnkA := HN.hnkA
  have hkOff : (sr2lnkreΛ L).kOff = 39 + (sr2lnkreΛ L).G := by
    show sr2lnkrmM L.nb + 32 = 39 + L.nb
    simp [sr2lnkrmM]; omega
  have hB : Sr2lnkrtEdW5B lim.word (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
      (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreΛ L) t Kc ks X wm M Dm Wm (sr2lnkreTbR L nc) :=
    { TB := sr2lnkre_XTB' nc om hWm0 hTbM
      MW := hMW
      nkV := hnkV
      nkA := hnkA
      wV := fun y hy => le_trans (sr2lnkreFV_le nc hy) (le_of_eq hm.symm)
      wA := fun y hy => le_trans (sr2lnkreFA_le nc hy) (le_of_eq hm.symm)
      wF := fun y hy => le_trans (sr2lnkreWF_le nc hy) (le_of_eq hm.symm)
      wO := fun y hy => le_trans (sr2lnkreWO_le nc hy) (le_of_eq hm.symm)
      BV := hcast _ (by rw [hnkV]; exact a6)
      BA := hcast _ (by rw [hnkA]; exact a7)
      BcF := hcast _ a8
      BcO := hcast _ a9
      cwW := hcwW
      fdD := hfdD
      G1 := hL.nb_pos
      GM := by rw [hkOff]; exact a15 }
  exact sr2lnkrfd_SvH' hk hL nc om hη hX hdom (le_of_eq hm.symm) ht hKc hnT hnF hnB hks hPA hseg HN.hsw hMW C6 C7
    (by have := HN.hTT; clear * - this hTTe hnT1; omega) (by have := HN.hkS; rw [hkOff] at this; show P + (sr2lnkrmM L.nb + 14) < lim.space; simp [sr2lnkrmM] at this ⊢; omega)
    (fun k hk' => HN.hCo k (by omega)) Pout FRS (by omega) hB
    (by have := HN.hkS; show P + (sr2lnkrmM L.nb + 32) + L.nb ≤ lim.space; simp [sr2lnkrmM] at this ⊢; omega)
    HN.Kc0 HN.hSM C8 POOLS hnB1 hFR hdg hdD (by omega) (by omega)
    (hcast _ a1) (hcast _ a2) (by rw [hnkV]; exact hcast _ a3) (hcast _ a4) a13 a14 (hcast _ a5)


end SvHI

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
# Nested kind RAM, edge writer: the context record, the tag table, the phases (`ModSr2LayNestedKindRamEdTopB`)

Prefix `sr2lnkrtEdTopB`.
It
* stores `vals` at `C, C + 1, …, C + 18` (`sr2lnkrtEdCs_ends`);
* calls the tag table fill `iTT [2nT, 0, 0, 0, 0, 0, C]` (`sr2lnkrtEdTv_fill`);
* calls the phases `iPh [C, REC, SIDE, EDG, OUTC, PBt, GS, WS, numR, numJ, nT]`
  (`sr2lnkrtEdTopP_meets`) and returns their result.
**`sr2lnkrtEdTopB_meets`** composes the two call specifications, given at the stored memory
`sr2lnkrtEdCsM C 0 vals μ` (**`sr2lnkrtEdTopB_rd`** reads it back).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The record expressions `v 0, …, v 18`. -/
def sr2lnkrtEdTopBEs : List Expr := (List.range 19).map v

/-- **The record, the tag table, the phases.** -/
def sr2lnkrtEdTopBBody (iTT iPh : ℕ) : Stmt :=
  sr2lnkrtEdCsS 19 0 sr2lnkrtEdTopBEs
    (.call iTT [k 2 *' v 24, k 0, k 0, k 0, k 0, k 0, v 19] 25 ;;
      .call iPh [v 19, v 2, v 3, v 0, v 23, v 20, v 21, v 22, v 11, v 10, v 24] 0)

/-- The context record values. -/
def sr2lnkrtEdTopBVals (PB nW REC SIDE EX w P FR POOL LO numJ numR nPv B DW DL TT nWD np1 : ℕ) :
    List ℤ :=
  [(PB : ℤ), (nW : ℤ), (REC : ℤ), (SIDE : ℤ), (EX : ℤ), (w : ℤ), (P : ℤ), (FR : ℤ), (POOL : ℤ),
    (LO : ℤ), (numJ : ℤ), (numR : ℤ), (nPv : ℤ), (B : ℤ), (DW : ℤ), (DL : ℤ), (TT : ℤ), (nWD : ℤ),
    (np1 : ℤ)]

theorem sr2lnkrtEdTopB_cost : sr2lnkrtEdCsT 19 0 sr2lnkrtEdTopBEs = 19 * 5 := by
  simp [sr2lnkrtEdTopBEs, sr2lnkrtEdCsT, List.range_succ, Expr.cost]

/-- Time of the procedure. -/
def sr2lnkrtEdTopBT (TT1 TP : ℕ) : ℕ := 19 * 5 + TT1 + TP + 40

/-- **Reading the stored record.** -/
theorem sr2lnkrtEdTopB_rd {C : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} (a : ℕ) :
    sr2lnkrtEdCsM C 0 vals μ a =
      if C ≤ a ∧ a < C + vals.length then vals.getD (a - C) 0 else μ a := by
  simp [sr2lnkrtEdCsM]

theorem sr2lnkrtEdTopB_gA (PB nW REC SIDE EX w PP FR POOL LO numJ numR nPv B DW DL TT nWD np1 : ℕ)
    (a b c d e f : ℤ) :
    (sr2lnkrtEdTopBVals PB nW REC SIDE EX w PP FR POOL LO numJ numR nPv B DW DL TT nWD np1 ++
      [a, b, c, d, e, f])[19]?.getD 0 = a ∧
    (sr2lnkrtEdTopBVals PB nW REC SIDE EX w PP FR POOL LO numJ numR nPv B DW DL TT nWD np1 ++
      [a, b, c, d, e, f])[24]?.getD 0 = f := by
  refine ⟨?_, ?_⟩ <;> rw [List.getElem?_append_right (by simp [sr2lnkrtEdTopBVals])] <;>
    simp [sr2lnkrtEdTopBVals]

theorem sr2lnkrtEdTopB_sl (l : List ℤ) (a b : ℤ) :
    (setLocal (setLocal l 25 a) 0 b)[0]?.getD 0 = b := by
  have e := frame_setLocal (setLocal l 25 a) 0 b 0
  simpa [frame] using e

set_option maxHeartbeats 4000000 in
/-- **The record, the tag table and the phases meet** the specification of the phases. -/
theorem sr2lnkrtEdTopB_meets {lim : Limits} {P : Program} {p d iTT iPh : ℕ}
    (hp : P[p]? = some (sr2lnkrtEdTopBBody iTT iPh))
    {PB nW REC SIDE EX w PP FR POOL LO numJ numR nPv B DW DL TT nWD np1 C PBt GS WS OUTC nT : ℕ}
    {μ : ℕ → ℤ} {TT1 TP : ℕ} {RT : ℤ → (ℕ → ℤ) → Prop} {R : ℤ → (ℕ → ℤ) → Prop}
    (hCs : C + 19 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hnT : ((2 * nT : ℕ) : ℤ) ≤ lim.word)
    (hTT : Meets lim P iTT (d + 1) [((2 * nT : ℕ) : ℤ), (0 : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ),
        ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ), (C : ℤ)]
      (sr2lnkrtEdCsM C 0 (sr2lnkrtEdTopBVals PB nW REC SIDE EX w PP FR POOL LO numJ numR nPv B
        DW DL TT nWD np1) μ) TT1 RT)
    (hPh : ∀ r μ2, RT r μ2 → Meets lim P iPh (d + 1) [(C : ℤ), (REC : ℤ), (SIDE : ℤ), (PB : ℤ),
        (OUTC : ℤ), (PBt : ℤ), (GS : ℤ), (WS : ℤ), (numR : ℤ), (numJ : ℤ), (nT : ℤ)] μ2 TP R)
    (hd : d + 1 < lim.depth) :
    Meets lim P p d (sr2lnkrtEdTopBVals PB nW REC SIDE EX w PP FR POOL LO numJ numR nPv B DW DL TT
        nWD np1 ++ [(C : ℤ), (PBt : ℤ), (GS : ℤ), (WS : ℤ), (OUTC : ℤ), (nT : ℤ)]) μ
      (sr2lnkrtEdTopBT TT1 TP) R := by
  have hw0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hsw
  refine Meets.of_body hp ?_
  unfold sr2lnkrtEdTopBBody sr2lnkrtEdTopBT
  refine sr2lnkrtEdCs_ends (C := C) sr2lnkrtEdTopBEs
    (sr2lnkrtEdTopBVals PB nW REC SIDE EX w PP FR POOL LO numJ numR nPv B DW DL TT nWD np1) 0 μ _
    (by simp [sr2lnkrtEdTopBEs, sr2lnkrtEdTopBVals]) ?_ ?_ ?_ (by rw [sr2lnkrtEdTopB_cost]; omega)
    ?_
  · intro i hi μ'
    simp only [sr2lnkrtEdTopBEs, List.length_map, List.length_range] at hi
    refine ⟨⟨trivial, by simp [Expr.Safe, Expr.val, frame, sr2lnkrtEdTopBVals, Op.eval, abs_le]; omega, ?_⟩, ?_⟩
    · simp [Expr.val, frame, sr2lnkrtEdTopBVals, Op.eval]
      rw [abs_le]; constructor <;> omega
    · simp [Expr.val, frame, sr2lnkrtEdTopBVals, Op.eval]
  · simp [sr2lnkrtEdTopBEs]; omega
  · intro q hq μ'
    simp only [sr2lnkrtEdTopBEs, sr2lnkrtEdTopBVals, List.range_succ, List.range_zero,
      List.map_append, List.map_cons, List.map_nil, List.nil_append, List.cons_append,
      List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨trivial, rfl⟩
  · rw [sr2lnkrtEdTopB_cost]
    refine Ends.callToThen hTT (fun r1 μ1 h1 => ?_) (by
        refine ⟨?_, ?_⟩
        · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Expr.Safe, Expr.val, frame, Op.eval, hw0, sr2lnkrtEdTopBVals, List.getElem?_append_right] <;> push_cast at hnT ⊢ <;>
            first | omega | (constructor <;> (rw [List.getElem?_append_right (by simp [sr2lnkrtEdTopBVals])]; simp [sr2lnkrtEdTopBVals]))
        · have := sr2lnkrtEdTopB_gA PB nW REC SIDE EX w PP FR POOL LO numJ numR nPv B DW DL TT nWD np1
            (C : ℤ) PBt GS WS OUTC nT
          simp [frame, Expr.val, Op.eval, this]) (by omega) (by light_time)
    refine Ends.callTo (hPh r1 μ1 h1) (fun r2 μ2 h2 => by simpa [sr2lnkrtEdTopB_sl, frame] using h2) (by
        refine ⟨?_, ?_⟩
        · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Expr.Safe]
        · simp [frame, setLocal, sr2lnkrtEdTopBVals]) (by omega) (by light_time)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, edge writer: the layout of the edge writer (`ModSr2LayNestedKindRamEdTopA`)

Prefix `sr2lnkrtEdTopA`. The procedure `sr2lnkrtEdTopABody …` has 13 args
`[P, FR, OUTC, EDG, POOL, LO, numR, numJ, nP, nT, nB, PA, nF]`. It computes `nPv = max nP PA`
(local 13), `2^(Wn3·nB)` (local 14, `paPow2Body`), the key base `B = PA · nF · 2^(Wn3·nB)`, and
calls `sr2lnkrtEdTopBBody` with the context
record and the layout
* `C = EDG + D`, `TT = C + 19`, `DW = TT + 2nT`, `DL = DW + 3nB` (all below `P` when the output
  bound is large);
* `PBt = P + np`, `REC = PBt + 16`, `GS = REC + 8cap`, `WS = GS + cap`, `SIDE = WS + 8cap`,
  `EX = SIDE + cap·w` with `cap = numR·numJ·nT`, `w = 1 + nb`.
**`sr2lnkrtEdTopA_meets`**: the result of the call of `sr2lnkrtEdTopBBody`.
-/

namespace APSPResearch.Modular.SharedRows

open Light


/-- `cap = numR · numJ · nT`. -/
abbrev sr2lnkrtEdTopACap : Expr := v 6 *' v 7 *' v 9

/-- The address expressions. -/
abbrev sr2lnkrtEdTopARec (np : ℕ) : Expr := v 0 +' k (np + 16)
abbrev sr2lnkrtEdTopAGs (np : ℕ) : Expr := sr2lnkrtEdTopARec np +' k 8 *' sr2lnkrtEdTopACap
abbrev sr2lnkrtEdTopAWs (np : ℕ) : Expr := sr2lnkrtEdTopAGs np +' sr2lnkrtEdTopACap
abbrev sr2lnkrtEdTopASide (np : ℕ) : Expr := sr2lnkrtEdTopAWs np +' k 8 *' sr2lnkrtEdTopACap
abbrev sr2lnkrtEdTopAEx (np w : ℕ) : Expr := sr2lnkrtEdTopASide np +' sr2lnkrtEdTopACap *' k w
abbrev sr2lnkrtEdTopATt (D : ℕ) : Expr := v 3 +' k (D + 19)
abbrev sr2lnkrtEdTopADw (D : ℕ) : Expr := sr2lnkrtEdTopATt D +' k 2 *' v 9
abbrev sr2lnkrtEdTopADl (D : ℕ) : Expr := sr2lnkrtEdTopADw D +' k 3 *' v 10




/-- The time. -/
def sr2lnkrtEdTopAT (Wn3 nB TB : ℕ) : ℕ := 30 * (Wn3 * nB) + TB + 300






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
# `sr2lnkra_ed_done`: the layout procedure with one spare record slot and a separate pop constant (`ModSr2LayNestedKindRamEdDn18g`)

Reason: `hpO : pO = L.np - 1` of the call semantics.

Prefix `sr2lnkre`. `sr2lnkreDn18TA3Body` is `sr2lnkrtEdTopABody` with the record regions sized for `cap + 1`
slots (`REC + 8 (cap+1) <= SIDE`, `SIDE + (cap+1) w <= EX`), as the receiver calls `Sr2lnkreRxN` need.
`sr2lnkreDn18TA3_meets` is `sr2lnkrtEdTopA_meets` for that layout; `hhi` is
`P + (np+16) + (cap+1)(22+w) <= space` (so `EX + 4 (cap+1) <= space`).
-/

namespace APSPResearch.Modular.SharedRows

open Light


/-- The key-base exponent expression. -/
def sr2lnkreDn18TA3EB (Wn3 : ℕ) : Expr := k Wn3 *' v 10

/-- `cap + 1 = numR · numJ · nT + 1` (one spare slot). -/
abbrev sr2lnkreDn18TA3Cap : Expr := v 6 *' v 7 *' v 9 +' k 1

/-- The address expressions. -/
abbrev sr2lnkreDn18TA3Rec (np : ℕ) : Expr := v 0 +' k (np + 16)
abbrev sr2lnkreDn18TA3Gs (np : ℕ) : Expr := sr2lnkreDn18TA3Rec np +' k 8 *' sr2lnkreDn18TA3Cap
abbrev sr2lnkreDn18TA3Ws (np : ℕ) : Expr := sr2lnkreDn18TA3Gs np +' sr2lnkreDn18TA3Cap
abbrev sr2lnkreDn18TA3Side (np : ℕ) : Expr := sr2lnkreDn18TA3Ws np +' k 8 *' sr2lnkreDn18TA3Cap
abbrev sr2lnkreDn18TA3Ex (np w : ℕ) : Expr := sr2lnkreDn18TA3Side np +' sr2lnkreDn18TA3Cap *' k w
abbrev sr2lnkreDn18TA3Tt (D : ℕ) : Expr := v 3 +' k (D + 19)
abbrev sr2lnkreDn18TA3Dw (D : ℕ) : Expr := sr2lnkreDn18TA3Tt D +' k 2 *' v 9
abbrev sr2lnkreDn18TA3Dl (D : ℕ) : Expr := sr2lnkreDn18TA3Dw D +' k 3 *' v 10

/-- The 25 args of `sr2lnkrtEdTopBBody`. -/
def sr2lnkreDn18TA3Args (D np pO w : ℕ) : List Expr :=
  [v 3, k (12 + w), sr2lnkreDn18TA3Rec np, sr2lnkreDn18TA3Side np, sr2lnkreDn18TA3Ex np w, k w,
    v 0, v 1, v 4, v 5, v 7, v 6, v 13, v 11 *' v 12 *' v 14, sr2lnkreDn18TA3Dw D, sr2lnkreDn18TA3Dl D,
    sr2lnkreDn18TA3Tt D, k 3 *' v 10 +' k 8, k pO,
    v 3 +' k D, v 0 +' k np, sr2lnkreDn18TA3Gs np, sr2lnkreDn18TA3Ws np, v 2, v 9]

/-- **The layout procedure.** -/
def sr2lnkreDn18TA3Body (iPow iB D np pO w Wn3 : ℕ) : Stmt :=
  .ite (v 8 <' v 11) (.set 13 (v 11)) (.set 13 (v 8)) ;;
  .call iPow [sr2lnkreDn18TA3EB Wn3] 14 ;;
  .call iB (sr2lnkreDn18TA3Args D np pO w) 0

/-- The end of the layout above the param block. -/
def sr2lnkreDn18TA3End (P np numR numJ nT w : ℕ) : ℕ :=
  P + (np + 16) + (numR * numJ * nT + 1) * (22 + w)

/-- The time. -/
def sr2lnkreDn18TA3T (Wn3 nB TB : ℕ) : ℕ := 30 * (Wn3 * nB) + TB + 300

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem sr2lnkreDn18TA3_safe {lim : Limits} {D np pO w Wn3 : ℕ}
    {P FR OUTC EDG POOL LO numR numJ nP nT nB PA nF : ℕ} {μ1 : ℕ → ℤ} {r1 : ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hnT : 1 ≤ nT) (hnp : 1 ≤ np)
    (hlo : EDG + (D + 19) + 2 * nT + 3 * nB + 8 ≤ lim.space)
    (hhi : P + (np + 16) + (numR * numJ * nT + 1) * (22 + w) ≤ lim.space)
    (hPA : PA ≤ lim.space) (hnP : nP ≤ lim.space) (hw : 12 + w ≤ lim.space)
    (hBB : ((PA * nF * 2 ^ (Wn3 * nB) : ℕ) : ℤ) ≤ lim.word)
    (e1 : r1 = ((2 ^ (Wn3 * nB) : ℕ) : ℤ)) (hpOs : pO ≤ lim.space) :
    ∀ e ∈ sr2lnkreDn18TA3Args D np pO w,
      Expr.Safe lim ⟨frame (setLocal (setLocal [(P : ℤ), (FR : ℤ), (OUTC : ℤ), (EDG : ℤ), (POOL : ℤ),
        (LO : ℤ), (numR : ℤ), (numJ : ℤ), (nP : ℤ), (nT : ℤ), (nB : ℤ), (PA : ℤ), (nF : ℤ)] 13
        ((max nP PA : ℕ) : ℤ)) 14 r1), μ1⟩ e := by
  have hw0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hsw
  subst e1
  have h18 : P + (np + 16) + 18 * (numR * numJ * nT) + numR * numJ * nT * w + 18 + w ≤ lim.space := by
    have : (numR * numJ * nT + 1) * (22 + w) = 22 * (numR * numJ * nT) + numR * numJ * nT * w + 22 + w := by ring
    omega
  have hz : ∀ a : ℕ, a ≤ lim.space → (a : ℤ) ≤ lim.word := fun a ha =>
    le_trans (by exact_mod_cast ha) hsw
  have g18 : (P : ℤ) + (np + 16) + 18 * (numR * numJ * nT) + numR * numJ * nT * w + 18 + w ≤ lim.word := by
    have := hz _ h18; push_cast at this; exact this
  have gc : (numR : ℤ) * numJ * nT ≤ lim.word := by
    have := hz (numR * numJ * nT) (by nlinarith [Nat.zero_le (numR * numJ * nT * w)]); push_cast at this; exact this
  have gcw : (numR : ℤ) * numJ * nT * w ≤ lim.word := by
    have := hz (numR * numJ * nT * w) (by omega); push_cast at this; exact this
  have gRJ : (numR : ℤ) * numJ ≤ lim.word := by
    have := hz (numR * numJ) (by
      have : numR * numJ ≤ numR * numJ * nT := Nat.le_mul_of_pos_right _ hnT
      nlinarith [Nat.zero_le (numR * numJ * nT * w)]); push_cast at this; exact this
  have g5 : (max nP PA : ℤ) ≤ lim.word := by
    have := hz (max nP PA) (by omega); push_cast at this; exact this
  have g7 : (EDG : ℤ) + (D + 19) + 2 * nT + 3 * nB + 8 ≤ lim.word := by
    have := hz _ hlo; push_cast at this; exact this
  have g8 : (12 : ℤ) + w ≤ lim.word := by
    have := hz _ hw; push_cast at this; exact this
  have gPF : ((PA * nF : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_right _ (by positivity)) hBB
  push_cast at hBB gPF
  have X0 : (0 : ℤ) ≤ numR * numJ * nT := by positivity
  have Y0 : (0 : ℤ) ≤ numR * numJ * nT * w := by positivity
  have RJ0 : (0 : ℤ) ≤ numR * numJ := by positivity
  have W0 : (0 : ℤ) ≤ w := by positivity
  have PN0 : (0 : ℤ) ≤ (PA : ℤ) * nF := by positivity
  have gP : (P : ℤ) + np + 16 ≤ lim.word := by linarith
  have gp := hz (np) (by omega)
  have gp1 := hz pO hpOs
  have ab : |(numR : ℤ) * numJ * nT + 1| = numR * numJ * nT + 1 := abs_of_nonneg (by positivity)
  intro e he
  simp only [sr2lnkreDn18TA3Args, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Expr.Safe, Expr.val, frame, setLocal, Op.eval, abs_le, ab] <;>
    (try and_intros) <;> first | linarith | skip



theorem sr2lnkreDn18TA3_EB {lim : Limits} {Wn3 nB : ℕ}
    {P FR OUTC EDG POOL LO numR numJ nP nT PA nF : ℕ} {μ : ℕ → ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hWn3 : Wn3 ≤ lim.space)
    (hBw : ((2 ^ (Wn3 * nB) + (Wn3 * nB) + 1 : ℕ) : ℤ) ≤ lim.word) :
    Expr.Safe lim ⟨frame (setLocal [(P : ℤ), (FR : ℤ), (OUTC : ℤ), (EDG : ℤ), (POOL : ℤ),
        (LO : ℤ), (numR : ℤ), (numJ : ℤ), (nP : ℤ), (nT : ℤ), (nB : ℤ), (PA : ℤ), (nF : ℤ)] 13
        ((max nP PA : ℕ) : ℤ)), μ⟩ (sr2lnkreDn18TA3EB Wn3) := by
  have hz : ∀ a : ℕ, a ≤ lim.space → (a : ℤ) ≤ lim.word := fun a ha =>
    le_trans (by exact_mod_cast ha) hsw
  have g3 := hz Wn3 hWn3
  push_cast at hBw
  have : (0 : ℤ) ≤ 2 ^ (Wn3 * nB) := by positivity
  simp [sr2lnkreDn18TA3EB, Expr.Safe, Expr.val, frame, setLocal, Op.eval]
  exact ⟨g3, by linarith⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- **The layout procedure meets** the specification of `sr2lnkrtEdTopBBody` at the computed
values. -/
theorem sr2lnkreDn18TA3_meets {lim : Limits} {Pg : Program} {p d iPow iB D np pO w Wn3 : ℕ}
    (hp : Pg[p]? = some (sr2lnkreDn18TA3Body iPow iB D np pO w Wn3))
    (hpow : Pg[iPow]? = some paPow2Body)
    {P FR OUTC EDG POOL LO numR numJ nP nT nB PA nF : ℕ} {μ : ℕ → ℤ} {TB : ℕ}
    {R : ℤ → (ℕ → ℤ) → Prop}
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hnT : 1 ≤ nT) (hnp : 1 ≤ np)
    (hlo : EDG + (D + 19) + 2 * nT + 3 * nB + 8 ≤ lim.space)
    (hhi : sr2lnkreDn18TA3End P np numR numJ nT w ≤ lim.space)
    (hPA : PA ≤ lim.space) (hnP : nP ≤ lim.space) (hw : 12 + w ≤ lim.space)
    (hWn3 : Wn3 ≤ lim.space) (hpOs : pO ≤ lim.space) (hBB : ((PA * nF * 2 ^ (Wn3 * nB) : ℕ) : ℤ) ≤ lim.word)
    (hBw : ((2 ^ (Wn3 * nB) + (Wn3 * nB) + 1 : ℕ) : ℤ) ≤ lim.word)
    (hB : Meets lim Pg iB (d + 1)
      (sr2lnkrtEdTopBVals EDG (12 + w) (P + (np + 16)) (P + (np + 16) + 8 * (numR * numJ * nT + 1) +
          (numR * numJ * nT + 1) + 8 * (numR * numJ * nT + 1))
        (P + (np + 16) + 8 * (numR * numJ * nT + 1) + (numR * numJ * nT + 1) + 8 * (numR * numJ * nT + 1) +
          (numR * numJ * nT + 1) * w) w P FR POOL LO numJ numR (max nP PA) (PA * nF * 2 ^ (Wn3 * nB))
        (EDG + (D + 19) + 2 * nT) (EDG + (D + 19) + 2 * nT + 3 * nB) (EDG + (D + 19))
        (3 * nB + 8) pO ++
        [((EDG + D : ℕ) : ℤ), ((P + np : ℕ) : ℤ), ((P + (np + 16) + 8 * (numR * numJ * nT + 1) : ℕ) : ℤ),
          ((P + (np + 16) + 8 * (numR * numJ * nT + 1) + (numR * numJ * nT + 1) : ℕ) : ℤ), (OUTC : ℤ),
          (nT : ℤ)]) μ TB R)
    (hd : d + 1 < lim.depth) :
    Meets lim Pg p d [(P : ℤ), (FR : ℤ), (OUTC : ℤ), (EDG : ℤ), (POOL : ℤ), (LO : ℤ), (numR : ℤ),
        (numJ : ℤ), (nP : ℤ), (nT : ℤ), (nB : ℤ), (PA : ℤ), (nF : ℤ)] μ
      (sr2lnkreDn18TA3T Wn3 nB TB) R := by
  have hw0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hsw
  have hWs : ∀ a : ℕ, a ≤ lim.space → (a : ℤ) ≤ lim.word := fun a ha =>
    le_trans (by exact_mod_cast ha) hsw
  unfold sr2lnkreDn18TA3End at hhi
  set cap := numR * numJ * nT with hcap
  have hRJ : numR * numJ ≤ cap := Nat.le_mul_of_pos_right _ hnT
  have hc18 : (cap + 1) * (22 + w) = 22 * cap + cap * w + 22 + w := by ring
  set L0 : List ℤ := [(P : ℤ), (FR : ℤ), (OUTC : ℤ), (EDG : ℤ), (POOL : ℤ), (LO : ℤ),
    (numR : ℤ), (numJ : ℤ), (nP : ℤ), (nT : ℤ), (nB : ℤ), (PA : ℤ), (nF : ℤ)] with hL0
  have hpw := paPow2_meets (P := Pg) (d := d + 1) hpow μ hBw
  have cont : ∀ T' : ℕ, 30 * (Wn3 * nB) + TB + 200 ≤ T' →
      Ends lim Pg d (.call iPow [sr2lnkreDn18TA3EB Wn3] 14 ;; .call iB (sr2lnkreDn18TA3Args D np pO w) 0)
        ⟨frame (setLocal L0 13 ((max nP PA : ℕ) : ℤ)), μ⟩ T' fun σ' => R (σ'.loc 0) σ'.mem := by
    intro T' hT'
    refine Ends.callToThen hpw (fun r1 μ1 ⟨e1, e2⟩ => ?_) (by
        refine ⟨?_, ?_⟩
        · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          subst he
          exact sr2lnkreDn18TA3_EB hsw hWn3 hBw
        · simp [sr2lnkreDn18TA3EB, Expr.val, frame, hL0, setLocal, Op.eval]) (by omega)
      (by simp [sr2lnkreDn18TA3EB, Expr.cost]; omega)
    subst e2
    refine Ends.callTo hB (fun r2 μ2 h2 => by simpa [frame, setLocal, hL0] using h2) ?_ (by omega)
      (by simp [sr2lnkreDn18TA3Args, sr2lnkreDn18TA3EB, Expr.cost]; omega)
    have hsZ : ∀ a : ℕ, a ≤ lim.space → (a : ℤ) ≤ lim.word := hWs
    have z1 := hsZ (numR * numJ) (by omega)
    have z2 := hsZ cap (by omega)
    have z3 := hsZ (cap * w) (by omega)
    have z5 := hsZ (max nP PA) (by omega)
    have z6 := hsZ (P + (np + 16) + (cap + 1) * (22 + w)) (by omega)
    have z7 := hsZ (EDG + (D + 19) + 2 * nT + 3 * nB + 8) (by omega)
    have z8 := hsZ (12 + w) (by omega)
    have hPF : PA * nF ≤ PA * nF * 2 ^ (Wn3 * nB) := Nat.le_mul_of_pos_right _ (by positivity)
    have z9 : ((PA * nF : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hPF) hBB
    push_cast at hBB z9
    push_cast [hcap] at z1 z2 z3 z5 z6 z7 z8 hc18
    refine ⟨fun e he => ?_, ?_⟩
    · exact sr2lnkreDn18TA3_safe hsw hnT hnp hlo hhi hPA hnP hw hBB e1 hpOs e he
    · simp [sr2lnkreDn18TA3Args, Expr.val, frame, hL0, setLocal, Op.eval, sr2lnkrtEdTopBVals, hcap]
      push_cast
      ring_nf
      left
      rw [e1]
      push_cast
      rfl
  refine Meets.of_body hp ?_
  unfold sr2lnkreDn18TA3Body sr2lnkreDn18TA3T
  -- `nPv = max nP PA`
  refine Ends.iteThen (fun hc => ?_) (fun hc => ?_)
    (by simp [Cond.Safe, Expr.Safe]) (by simp [Cond.cost, Expr.cost])
  · refine Ends.setToThen ((max nP PA : ℕ) : ℤ) (cont _ (by simp [Cond.cost, Expr.cost] <;> omega))
      ⟨trivial, ?_⟩ (by simp [Expr.cost] <;> omega)
    simp only [Cond.Holds, Expr.val, frame, hL0] at hc
    simp only [Expr.val, frame, hL0]
    simp at hc ⊢
    omega
  · refine Ends.setToThen ((max nP PA : ℕ) : ℤ) (cont _ (by simp [Cond.cost, Expr.cost] <;> omega))
      ⟨trivial, ?_⟩ (by simp [Expr.cost] <;> omega)
    simp only [Cond.Holds, Expr.val, frame, hL0] at hc
    simp only [Expr.val, frame, hL0]
    simp at hc ⊢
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
# `sr2lnkra_ed_done`: all numeric side conditions from the need (`ModSr2LayNestedKindRamEdDn11d`)

Prefix `sr2lnkre`. The need of the package is `sr2lnkreNeed nb K0 Kw = sr2bd2Need (60 + 2 nb) (6 K0 + 3 Kw + 2)`.
**`sr2lnkre_nums`**: from `Need.Ok lim fr dp` and nat bounds `nT, PA, nF <= N^K0`, `2^(Wn3 nB) <= N^Kw`,
`Wn3 <= N^Kw`, `nP <= PA`, (`nB` the block count, `nb = L.nb`), every numeric hypothesis of the layout / key base / words
(`Sr2lnkreNums`). Word needs are additive: everything is `<= polyBound`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The need of the edge package. -/
def sr2lnkreNeed (nb K0 Kw : ℕ) (ps : List ℕ) : Need :=
  sr2bd2Need (60 + 2 * nb) (6 * K0 + 3 * Kw + 2) ps

theorem sr2lnkreNeed_poly (nb K0 Kw : ℕ) : PolyNeedN (sr2lnkreNeed nb K0 Kw) :=
  sr2bd2_need_poly _ _

/-- The size facts of one instance, all bounded by the polynomial need. -/
structure Sr2lnkreNums (lim : Limits) (fr dp N numR numJ nT PA nF nP nb nB Wn3 : ℕ) : Prop where
  cells : fr + ((39 + nb) + (39 + nb) * (numR * numJ * nT)) ≤ lim.space
  sw : (lim.space : ℤ) ≤ lim.word
  nT_s : nT ≤ lim.space
  PA_s : PA ≤ lim.space
  nF_s : nF ≤ lim.space
  nP_s : nP ≤ lim.space
  Wn_s : Wn3 ≤ lim.space
  w12 : 13 + nb ≤ lim.space
  keyB : ((PA * nF * 2 ^ (Wn3 * nB) : ℕ) : ℤ) ≤ lim.word
  expB : ((2 ^ (Wn3 * nB) + Wn3 * nB + 1 : ℕ) : ℤ) ≤ lim.word
  key3 : ((2 * (PA * nF * 2 ^ (Wn3 * nB)) ^ 3 : ℕ) : ℤ) ≤ lim.word
  nbw : ((1 + nb : ℕ) : ℤ) ≤ lim.word
  hundred : (100 : ℤ) ≤ lim.word
  depth : dp + 20 < lim.depth



theorem sr2lnkre_nums {lim : Limits} {fr dp N numR numI numJ w nT PA nF nP nb nB Wn3 K0 Kw : ℕ}
    (hN : 2 ≤ N) (hnT : nT ≤ N ^ K0) (hPA : PA ≤ N ^ K0) (hnF : nF ≤ N ^ K0) (hnP : nP ≤ PA)
    (hW : 2 ^ (Wn3 * nB) ≤ N ^ Kw) (hWn : Wn3 ≤ N ^ Kw)
    (hOk : (sr2lnkreNeed nb K0 Kw [N, numR, numI, numJ, 2 ^ w]).Ok lim fr dp) :
    Sr2lnkreNums lim fr dp N numR numJ nT PA nF nP nb nB Wn3 := by
  have hc := hOk.cells
  have hw := hOk.word
  have hdp := hOk.depth
  unfold sr2lnkreNeed sr2bd2Need at hc hw hdp
  simp only at hc hw hdp
  set PBv := polyBound (60 + 2 * nb) (6 * K0 + 3 * Kw + 2) [N, numR, numI, numJ, 2 ^ w] with hPB
  have hsp : ∀ x, x ≤ PBv → x ≤ lim.space := fun x hx => by omega
  have hwd : ∀ x, x ≤ PBv → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hw
  have hpow : ∀ x K, x ≤ N ^ K → K ≤ 6 * K0 + 3 * Kw + 2 → x ≤ PBv := fun x K hx hK =>
    sr2lnkre_pb_ge_pow hx hK
  have hmul : ∀ c x K, x ≤ N ^ K → c ≤ 2 ^ (60 + 2 * nb) → K ≤ 6 * K0 + 3 * Kw + 2 → c * x ≤ PBv :=
    fun c x K hx hc hK => sr2lnkre_pb_ge_mul hx hc hK
  have h2s : ∀ c, c ≤ 60 + 2 * nb → c ≤ 2 ^ (60 + 2 * nb) := fun c hc =>
    hc.trans (Nat.lt_two_pow_self).le
  have hN1 : 1 ≤ N ^ Kw := Nat.one_le_pow _ _ (by omega)
  have hcap : (39 + nb) + (39 + nb) * (numR * numJ * nT) ≤ PBv := by
    have := sr2lnkre_poly_ge (39 + nb) K0 N numR numI numJ w nT hnT
    exact this.trans (sr2lnkre_pb_mono (by omega) (by omega))
  have hkey : PA * nF * 2 ^ (Wn3 * nB) ≤ N ^ (2 * K0 + Kw) := by
    calc PA * nF * 2 ^ (Wn3 * nB) ≤ (N ^ K0 * N ^ K0) * N ^ Kw :=
          Nat.mul_le_mul (Nat.mul_le_mul hPA hnF) hW
      _ = N ^ (2 * K0 + Kw) := by ring
  have hWl : Wn3 * nB < 2 ^ (Wn3 * nB) := Nat.lt_two_pow_self
  have h100 : 100 ≤ PBv := by
    have := hmul 100 1 0 (by simp) (by
      calc 100 ≤ 2 ^ 7 := by norm_num
        _ ≤ 2 ^ (60 + 2 * nb) := Nat.pow_le_pow_right two_pos (by omega)) (by omega)
    omega
  refine ⟨by omega, hOk.space, hsp _ (hpow _ _ hnT (by omega)), hsp _ (hpow _ _ hPA (by omega)),
    hsp _ (hpow _ _ hnF (by omega)), hsp _ (hpow _ _ (hnP.trans hPA) (by omega)),
    hsp _ (hpow _ _ hWn (by omega)),
    hsp _ (by
      have := hmul (13 + nb) 1 0 (by simp) (h2s _ (by omega)) (by omega)
      omega),
    hwd _ (hpow _ _ hkey (by omega)),
    hwd _ (by
      have h3 : 2 ^ (Wn3 * nB) + Wn3 * nB + 1 ≤ 3 * N ^ Kw := by omega
      exact h3.trans (hmul 3 _ Kw le_rfl (h2s _ (by omega)) (by omega))),
    hwd _ (by
      have h3 : (PA * nF * 2 ^ (Wn3 * nB)) ^ 3 ≤ N ^ ((2 * K0 + Kw) * 3) := by
        exact (Nat.pow_le_pow_left hkey 3).trans (pow_mul N (2 * K0 + Kw) 3).symm.le
      exact (Nat.mul_le_mul_left 2 h3).trans (hmul 2 _ _ le_rfl (h2s _ (by omega)) (by omega))),
    hwd _ (by
      have := hmul (1 + nb) 1 0 (by simp) (h2s _ (by omega)) (by omega)
      omega),
    ?_, by omega⟩
  exact le_trans (by exact_mod_cast h100) hw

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
# `sr2lnkra_ed_done`: the entry body (`ModSr2LayNestedKindRamEdDn6b`)

Prefix `sr2lnkre`. `sr2lnkreEnt m iA M`: the entry of the wEdges package. Locals (args at `0 … 17 + m`):
`0 N, 1 numR, 3 numJ, 9 LO (= csr.L_OFF), 11 nP, 12 POOL, 14 FR, 15 OUTC, 16 EDG`, `17 + m = P`.
It calls the layout procedure `iA` (`sr2lnkrtEdTopABody`, 13 args
`[P, FR, OUTC, EDG, POOL, LO, numR, numJ, nP, nT, nB, PA, nF]`) with `nT = mem[P + M + 9]`,
`nB = mem[P + M + 14]`, `PA = mem[P + 3]`, `nF = mem[P + M + 11]` (`M = sr2lnkrmM nb`) and returns its result.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The entry body. -/
def sr2lnkreEnt (m iA M : ℕ) : Stmt :=
  .call iA [v (17 + m), v 14, v 15, v 16, v 12, v 9, v 1, v 3, v 11,
    (v (17 + m) +' k (M + 9)).load, (v (17 + m) +' k (M + 14)).load, (v (17 + m) +' k 3).load,
    (v (17 + m) +' k (M + 11)).load] 0

/-- The arguments of the entry. -/
theorem sr2lnkreEnt_args {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (N POOL SLOTS FR OUTC EDG P : ℕ) (es : List ℕ) {m : ℕ}
    (hm : es.length = m) :
    let a := sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [(P : ℤ)]
    frame a 1 = (numR : ℤ) ∧ frame a 3 = (numJ : ℤ) ∧ frame a 9 = (csr.L_OFF : ℤ) ∧
    frame a 11 = (nP : ℤ) ∧ frame a 12 = (POOL : ℤ) ∧ frame a 14 = (FR : ℤ) ∧
    frame a 15 = (OUTC : ℤ) ∧ frame a 16 = (EDG : ℤ) ∧ frame a (17 + m) = (P : ℤ) := by
  have h14 := sr2lkrw_args_len csr N nP POOL SLOTS
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [frame, List.getD_eq_getElem?_getD, sr2lcArgs, sr2stCsrArgs]
  · simp [frame, List.getD_eq_getElem?_getD, sr2lcArgs, sr2stCsrArgs]
  · simp [frame, List.getD_eq_getElem?_getD, sr2lcArgs, sr2stCsrArgs]
  · simp [frame, List.getD_eq_getElem?_getD, sr2lcArgs, sr2stCsrArgs]
  · simp [frame, List.getD_eq_getElem?_getD, sr2lcArgs, sr2stCsrArgs]
  · simp [frame, List.getD_eq_getElem?_getD, sr2lcArgs, sr2stCsrArgs]
  · simp [frame, List.getD_eq_getElem?_getD, sr2lcArgs, sr2stCsrArgs]
  · simp [frame, List.getD_eq_getElem?_getD, sr2lcArgs, sr2stCsrArgs]
  · simp only [frame, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp [h14, hm]; omega)]
    simp [h14, hm, show 17 + m - (14 + (m + 3)) = 0 by omega]

/-- **The entry meets**, from the layout procedure's specification at the loaded values. -/
theorem sr2lnkreEnt_meets {lim : Limits} {Q : Program} {i iA dp m M : ℕ}
    (hp : Q[i]? = some (sr2lnkreEnt m iA M))
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {N POOL SLOTS FR OUTC EDG P nT nB PA nF : ℕ}
    (es : List ℕ) (hm : es.length = m)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hPs : P + (M + 14) < lim.space)
    (hnT : μ (P + (M + 9)) = nT) (hnB : μ (P + (M + 14)) = nB) (hPA : μ (P + 3) = PA)
    (hnF : μ (P + (M + 11)) = nF) {TA : ℕ} {R : ℤ → (ℕ → ℤ) → Prop}
    (hd : dp < lim.depth)
    (hA : Meets lim Q iA (dp + 1) [(P : ℤ), (FR : ℤ), (OUTC : ℤ), (EDG : ℤ), (POOL : ℤ),
      (csr.L_OFF : ℤ), (numR : ℤ), (numJ : ℤ), (nP : ℤ), (nT : ℤ), (nB : ℤ), (PA : ℤ), (nF : ℤ)] μ TA R) :
    Meets lim Q i dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [(P : ℤ)]) μ (TA + 100) R := by
  refine Meets.of_body hp ?_
  obtain ⟨h1, h3, h9, h11, h12, h14, h15, h16, hP⟩ := sr2lnkreEnt_args csr N POOL SLOTS FR OUTC EDG P es hm
  unfold sr2lnkreEnt
  generalize frame (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [(P : ℤ)]) = loc at h1 h3 h9 h11 h12 h14 h15 h16 hP ⊢
  have e1 := hsw
  have hPw : (P : ℤ) + (M + 14) < lim.word := by
    have : ((P + (M + 14) : ℕ) : ℤ) < lim.space := by exact_mod_cast hPs
    push_cast at this; omega
  have hz : ∀ a : ℕ, a ≤ lim.space → (a : ℤ) ≤ lim.word := fun a ha =>
    le_trans (by exact_mod_cast ha) hsw
  have a9 : ((P + (M + 9) : ℕ) : ℤ) = P + (M + 9) := by push_cast; ring
  refine Ends.callLast hA (fun r μ' h => h) ?_ (by omega) (by simp [Expr.cost]; omega)
  have hPz : (P : ℤ) + (M + 14) < lim.space := by exact_mod_cast hPs
  have g9 : ((P + (M + 9) : ℕ) : ℤ) = P + (M + 9) := by push_cast; ring
  have g14 : ((P + (M + 14) : ℕ) : ℤ) = P + (M + 14) := by push_cast; ring
  have g11 : ((P + (M + 11) : ℕ) : ℤ) = P + (M + 11) := by push_cast; ring
  have g3 : ((P + 3 : ℕ) : ℤ) = P + 3 := by push_cast; ring
  have t9 : ((P : ℤ) + (M + 9)).toNat = P + (M + 9) := by omega
  have t14 : ((P : ℤ) + (M + 14)).toNat = P + (M + 14) := by omega
  have t11 : ((P : ℤ) + (M + 11)).toNat = P + (M + 11) := by omega
  have t3 : ((P : ℤ) + 3).toNat = P + 3 := by omega
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Expr.Safe, Expr.val, Op.eval, h1, h3, h9, h11, h12, h14, h15, h16, hP, abs_le] <;>
      (try and_intros) <;> (try unfold Limits.Addr) <;> (try and_intros) <;> omega
  · simp [Expr.val, Op.eval, h1, h3, h9, h11, h12, h14, h15, h16, hP, t9, t14, t11, t3, hnT, hnB, hPA, hnF]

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
# `sr2lnkra_ed_done`: the entry + layout composition (`ModSr2LayNestedKindRamEdDn11f`)

Prefix `sr2lnkre`. **`sr2lnkreDn18_entry_meets`**: `sr2lnkreEnt_meets` composed with `sr2lnkreDn18TA3_meets`
(layout with one spare record slot); the numeric hypotheses are `Sr2lnkreNums` (Dn11d) and the output
bound facts (Dn11e). The inner call `hB` is the call of the context / tag fill / phases procedure at the layout
values (`sr2lnkrtEdTopBVals` at `(cap + 1)`-sized regions), at depth `dp + 2`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The layout values passed to the phases procedure (`TA2` layout), as a function. -/
def sr2lnkreDn18LayArgs (EDG D w P FR POOL LO numR numJ nP PA nF nT nB Wn3 np pO OUTC : ℕ) : List ℤ :=
  sr2lnkrtEdTopBVals EDG (12 + w) (P + (np + 16)) (P + (np + 16) + 8 * (numR * numJ * nT + 1) +
      (numR * numJ * nT + 1) + 8 * (numR * numJ * nT + 1))
    (P + (np + 16) + 8 * (numR * numJ * nT + 1) + (numR * numJ * nT + 1) + 8 * (numR * numJ * nT + 1) +
      (numR * numJ * nT + 1) * w) w P FR POOL LO numJ numR (max nP PA) (PA * nF * 2 ^ (Wn3 * nB))
    (EDG + (D + 19) + 2 * nT) (EDG + (D + 19) + 2 * nT + 3 * nB) (EDG + (D + 19))
    (3 * nB + 8) pO ++
    [((EDG + D : ℕ) : ℤ), ((P + np : ℕ) : ℤ), ((P + (np + 16) + 8 * (numR * numJ * nT + 1) : ℕ) : ℤ),
      ((P + (np + 16) + 8 * (numR * numJ * nT + 1) + (numR * numJ * nT + 1) : ℕ) : ℤ), (OUTC : ℤ),
      (nT : ℤ)]

set_option maxHeartbeats 8000000 in
/-- **Entry and layout.** `P = EDG + bnd`, `nB = nb`, `w = 1 + nb`. -/
theorem sr2lnkreDn18_entry_meets {lim : Limits} {Q : Program}
    {i iA iPow iB dp m M D np pO Wn3 nb : ℕ}
    (hbody : Q[i]? = some (sr2lnkreEnt m iA M))
    (hA : Q[iA]? = some (sr2lnkreDn18TA3Body iPow iB D np pO (1 + nb) Wn3))
    (hpow : Q[iPow]? = some paPow2Body)
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {N POOL SLOTS FR OUTC EDG nT nB PA nF c d K0 Kw : ℕ}
    (es : List ℕ) (hm : es.length = m) {TB : ℕ} {R : ℤ → (ℕ → ℤ) → Prop}
    (hN : 2 ≤ N) (hnT : nT ≤ N ^ K0) (hPA : PA ≤ N ^ K0) (hnF : nF ≤ N ^ K0) (hnP : nP ≤ PA) (hnB : nB ≤ N ^ K0)
    (hW : 2 ^ (Wn3 * nB) ≤ N ^ Kw) (hWn : Wn3 ≤ N ^ Kw)
    (hnT1 : 1 ≤ nT) (hnp : M + 15 ≤ np) (hpO : pO ≤ lim.space)
    (hc : D + 40 + 9 * nb ≤ c) (hd3 : K0 + 4 ≤ d)
    (hOk : (sr2lnkreNeed nb K0 Kw [N, numR, numI, numJ, 2 ^ w]).Ok lim
      (EDG + sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] + np) dp)
    (hcT : μ (EDG + sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] + (M + 9)) = nT)
    (hcB : μ (EDG + sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] + (M + 14)) = nB)
    (hcA : μ (EDG + sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] + 3) = PA)
    (hcF : μ (EDG + sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] + (M + 11)) = nF)
    (hB : Meets lim Q iB (dp + 2)
      (sr2lnkreDn18LayArgs EDG D (1 + nb) (EDG + sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w]) FR POOL
        csr.L_OFF numR numJ nP PA nF nT nB Wn3 np pO OUTC) μ TB R) :
    Meets lim Q i dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++
          [((EDG + sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] : ℕ) : ℤ)]) μ
      (sr2lnkreDn18TA3T Wn3 nB TB + 100) R := by
  set bnd := sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] with hbnd
  have hnums := sr2lnkre_nums (lim := lim) (fr := EDG + bnd + np) (dp := dp) (nb := nb) (nB := nB) hN hnT hPA hnF
    hnP hW hWn hOk
  obtain ⟨hlo, -⟩ := sr2lnkre_out_bnd (D := D) (nb := nb) (nB := nB) (K0 := K0) (c := c) (d := d)
    (numR := numR) (numI := numI) (numJ := numJ) (w := w) hN hnT hnB hc hd3
  have hcells := hnums.cells
  have hd0 := hnums.depth
  refine sr2lnkreEnt_meets hbody (numR := numR) (numI := numI) (numJ := numJ) (w := w) csr es hm
    hnums.sw (by omega) hcT hcB hcA hcF (by omega) ?_
  have hTA := sr2lnkreDn18TA3_meets (d := dp + 1) (lim := lim) (Pg := Q) (p := iA) (iPow := iPow) (iB := iB)
    (D := D) (np := np) (pO := pO) (w := 1 + nb) (Wn3 := Wn3) hA hpow (P := EDG + bnd) (FR := FR) (OUTC := OUTC)
    (EDG := EDG) (POOL := POOL) (LO := csr.L_OFF) (numR := numR) (numJ := numJ) (nP := nP) (nT := nT)
    (nB := nB) (PA := PA) (nF := nF) (μ := μ) (TB := TB) (R := R) hnums.sw hnT1 (by omega)
    (by omega) (by
      unfold sr2lnkreDn18TA3End
      have : (numR * numJ * nT + 1) * (22 + (1 + nb)) + 16 ≤ (39 + nb) + (39 + nb) * (numR * numJ * nT) := by
        generalize numR * numJ * nT = x
        nlinarith [Nat.zero_le x]
      omega)
    hnums.PA_s hnums.nP_s (by have := hnums.w12; omega) hnums.Wn_s hpO hnums.keyB hnums.expB hB (by omega)
  exact hTA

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
# `sr2lnkra_ed_done`: the assembly Entry / layout / record + tag fill / phases (`ModSr2LayNestedKindRamEdDn11g`)

Prefix `sr2lnkre`. `Sr2lnkrePost` is the postcondition of the phases (`sr2lnkre_run_meets`), generic in the
`Sr2lcEdgesLoc` predicate `Loc`; `sr2lnkrePost_contract` turns it into the contract postcondition.
**`sr2lnkreDn18_assemble`**: from the tag table fill `hTT` (at the memory `sr2lnkrtEdCsM C 0 vals μ`) and the phases
`hPh` (at the filled memory), the contract `Meets` of the entry at time
`TA2T Wn3 nB (TopBT TT1 TP) + 100`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The postcondition of the phases. -/
def Sr2lnkrePost (cap nb EDG OUTC len : ℕ) (Loc : (ℕ → ℤ) → ℕ → ℕ → Prop) (μ : ℕ → ℤ) :
    ℤ → (ℕ → ℤ) → Prop := fun res μ' =>
  ∃ CLS END m : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧ m ≤ cap ∧ CLS = EDG + 1 + 5 * m ∧
    END = CLS + 1 + len * (1 + nb) ∧ Loc μ' CLS END ∧ ∀ a, a < EDG → a ≠ OUTC → μ' a = μ a

/-- The contract postcondition. -/
def Sr2lnkreContractPost (bnd EDG OUTC : ℕ) (Loc : (ℕ → ℤ) → ℕ → ℕ → Prop) (μ : ℕ → ℤ) :
    ℤ → (ℕ → ℤ) → Prop := fun res μ' =>
  ∃ CLS END : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧ EDG ≤ CLS ∧ CLS ≤ END ∧
    END ≤ EDG + bnd ∧ Loc μ' CLS END ∧ ∀ a, a < EDG → a ≠ OUTC → μ' a = μ a

theorem sr2lnkrePost_contract {cap nb EDG OUTC len bnd : ℕ} {Loc : (ℕ → ℤ) → ℕ → ℕ → Prop}
    {μ : ℕ → ℤ} (hlen : len ≤ cap) (hbnd : 2 + (6 + nb) * cap ≤ bnd) (res : ℤ) (μ' : ℕ → ℤ)
    (h : Sr2lnkrePost cap nb EDG OUTC len Loc μ res μ') :
    Sr2lnkreContractPost bnd EDG OUTC Loc μ res μ' := by
  obtain ⟨CLS, END, m, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨CLS, END, h1, h2, by omega, by omega, ?_, h6, h7⟩
  have : len * (1 + nb) ≤ cap * (1 + nb) := Nat.mul_le_mul_right _ hlen
  have e : (6 + nb) * cap = 5 * cap + cap * (1 + nb) := by ring
  have : 5 * m ≤ 5 * cap := by omega
  omega

set_option maxHeartbeats 8000000 in
/-- **The assembly.** -/
theorem sr2lnkreDn18_assemble {lim : Limits} {Q : Program}
    {i iA iPow iB iTT iPh dp m M D np pO Wn3 nb : ℕ}
    (hbody : Q[i]? = some (sr2lnkreEnt m iA M))
    (hA : Q[iA]? = some (sr2lnkreDn18TA3Body iPow iB D np pO (1 + nb) Wn3))
    (hpow : Q[iPow]? = some paPow2Body)
    (hBp : Q[iB]? = some (sr2lnkrtEdTopBBody iTT iPh))
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {N POOL SLOTS FR OUTC EDG nT nB PA nF c d K0 Kw : ℕ}
    (es : List ℕ) (hm : es.length = m)
    (hN : 2 ≤ N) (hnT : nT ≤ N ^ K0) (hPA : PA ≤ N ^ K0) (hnF : nF ≤ N ^ K0) (hnP : nP ≤ PA)
    (hnB : nB ≤ N ^ K0)
    (hW : 2 ^ (Wn3 * nB) ≤ N ^ Kw) (hWn : Wn3 ≤ N ^ Kw)
    (hnT1 : 1 ≤ nT) (hnp : M + 15 ≤ np) (hpO : pO ≤ lim.space)
    (hc : D + 40 + 9 * nb ≤ c) (hd3 : K0 + 4 ≤ d)
    (hOk : (sr2lnkreNeed nb K0 Kw [N, numR, numI, numJ, 2 ^ w]).Ok lim
      (EDG + sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] + np) dp)
    (hcT : μ (EDG + sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] + (M + 9)) = nT)
    (hcB : μ (EDG + sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] + (M + 14)) = nB)
    (hcA : μ (EDG + sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] + 3) = PA)
    (hcF : μ (EDG + sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] + (M + 11)) = nF)
    {TT1 TP : ℕ} {RT : ℤ → (ℕ → ℤ) → Prop} {R : ℤ → (ℕ → ℤ) → Prop}
    (hTT : Meets lim Q iTT (dp + 3) [((2 * nT : ℕ) : ℤ), (0 : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ),
        ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((EDG + D : ℕ) : ℤ)]
      (sr2lnkrtEdCsM (EDG + D) 0 (sr2lnkrtEdTopBVals EDG (12 + (1 + nb))
        (EDG + sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] + (np + 16))
        (EDG + sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] + (np + 16) +
          8 * (numR * numJ * nT + 1) + (numR * numJ * nT + 1) + 8 * (numR * numJ * nT + 1))
        (EDG + sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] + (np + 16) +
          8 * (numR * numJ * nT + 1) + (numR * numJ * nT + 1) + 8 * (numR * numJ * nT + 1) +
          (numR * numJ * nT + 1) * (1 + nb)) (1 + nb)
        (EDG + sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w]) FR POOL csr.L_OFF numJ numR (max nP PA)
        (PA * nF * 2 ^ (Wn3 * nB)) (EDG + (D + 19) + 2 * nT) (EDG + (D + 19) + 2 * nT + 3 * nB)
        (EDG + (D + 19)) (3 * nB + 8) pO) μ) TT1 RT)
    (hPh : ∀ r μ2, RT r μ2 → Meets lim Q iPh (dp + 3)
      [((EDG + D : ℕ) : ℤ),
        ((EDG + sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] + (np + 16) : ℕ) : ℤ),
        ((EDG + sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] + (np + 16) +
          8 * (numR * numJ * nT + 1) + (numR * numJ * nT + 1) + 8 * (numR * numJ * nT + 1) : ℕ) : ℤ),
        (EDG : ℤ), (OUTC : ℤ),
        ((EDG + sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] + np : ℕ) : ℤ),
        ((EDG + sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] + (np + 16) +
          8 * (numR * numJ * nT + 1) : ℕ) : ℤ),
        ((EDG + sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] + (np + 16) +
          8 * (numR * numJ * nT + 1) + (numR * numJ * nT + 1) : ℕ) : ℤ),
        (numR : ℤ), (numJ : ℤ), (nT : ℤ)] μ2 TP R) :
    Meets lim Q i dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++
          [((EDG + sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] : ℕ) : ℤ)]) μ
      (sr2lnkreDn18TA3T Wn3 nB (sr2lnkrtEdTopBT TT1 TP) + 100) R := by
  set bnd := sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] with hbnd
  have hnums := sr2lnkre_nums (lim := lim) (fr := EDG + bnd + np) (dp := dp) (nb := nb) (nB := nB)
    hN hnT hPA hnF hnP hW hWn hOk
  obtain ⟨hlo, -⟩ := sr2lnkre_out_bnd (D := D) (nb := nb) (nB := nB) (K0 := K0) (c := c) (d := d)
    (numR := numR) (numI := numI) (numJ := numJ) (w := w) hN hnT hnB hc hd3
  have hcells := hnums.cells
  have hd0 := hnums.depth
  refine sr2lnkreDn18_entry_meets hbody hA hpow csr es hm hN hnT hPA hnF hnP hnB hW hWn hnT1 hnp hpO hc hd3
    hOk hcT hcB hcA hcF ?_
  unfold sr2lnkreDn18LayArgs
  exact sr2lnkrtEdTopB_meets (p := iB) (d := dp + 2) hBp (C := EDG + D)
    (PBt := EDG + bnd + np) (GS := EDG + bnd + (np + 16) + 8 * (numR * numJ * nT + 1))
    (WS := EDG + bnd + (np + 16) + 8 * (numR * numJ * nT + 1) + (numR * numJ * nT + 1))
    (OUTC := OUTC) (nT := nT) (by omega) hnums.sw
    (by
      have h : 2 * nT ≤ lim.space := by omega
      exact le_trans (by exact_mod_cast h) hnums.sw) hTT
    (fun r μ2 h => by
      have := hPh r μ2 h
      exact this) (by omega)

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
# `sr2lnkra_ed_done`: the key-base exponent `Wn3` (`ModSr2LayNestedKindRamEdDn11c`)

Prefix `sr2lnkre`. NOTE `nB = Z.nBlk t = t · G · Kc` (NOT `L.nb`): it is polylog in `N`.
`sr2lnkreWn3 L nc = 3 (Wm + 1)` is a constant with `nktNPos t ≤ Wn3 · nBlk t` (`sr2lnkre_npos_le`);
`Wn3 · nBlk ≤ t · Cw` (`Cw = 3 (Wm+1) nb nb B`, given `Kc ≤ nb B`), hence `2^(Wn3 nB) ≤ N^(2 Kt Cw)`,
`nBlk ≤ N^(2 Kt (nb nb B))` and `Wn3 · nB ≤ a (log2 N + 1)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The key-base exponent unit `Wn3` (a constant). -/
def sr2lnkreWn3 (L : Sr2LaySpec) (nc : ℕ) : ℕ := 3 * (sr2lnkreWm L nc + 1)

/-- The constant of `Wn3 · nBlk ≤ t · Cw`. -/
noncomputable def sr2lnkreCw (L : Sr2LaySpec) (nc : ℕ) : ℕ :=
  sr2lnkreWn3 L nc * (L.nb * (L.nb * sr2lnkB L))

section Wn3

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lnkre_nktW_le : (sr2lnkreΓ hk hL nc om η N es).nktW ≤ sr2lnkreWm L nc + 1 := by
  unfold Sr2lnklGeo.nktW sr2lnkreWm
  rw [← sr2lnkre_G nc η N es]
  refine Nat.add_le_add_right (Finset.sum_le_sum fun g hg => ?_) 1
  have h1 : (sr2lnkreΓ hk hL nc om η N es).fT g = sr2lnksFT L nc g := rfl
  have h2 : (sr2lnkreΓ hk hL nc om η N es).fS g = sr2lnksFS L nc g := rfl
  have h3 : (sr2lnkreΓ hk hL nc om η N es).oT g = sr2lnksOT L nc g := rfl
  have h4 : (sr2lnkreΓ hk hL nc om η N es).oS g = sr2lnksOS L nc g := rfl
  have h5 : (sr2lnkreΓ hk hL nc om η N es).us g = sr2lnksUS L nc g := rfl
  rw [h1, h2, h3, h4, h5]; omega

/-- **`nktNPos t ≤ Wn3 · nBlk t`.** -/
theorem sr2lnkre_npos_le :
    (sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es) ≤
      sr2lnkreWn3 L nc * (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) := by
  unfold Sr2lnklGeo.nktNPos sr2lnkreWn3 Sr2lnkdSplit.nBlk
  have hW := sr2lnkre_nktW_le hk hL nc om η N es
  calc _ = (sr2lnksT L nc η N es * sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) *
        (sr2lnkreΓ hk hL nc om η N es).Kc) * 3 * (sr2lnkreΓ hk hL nc om η N es).nktW := rfl
    _ ≤ (sr2lnksT L nc η N es * sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) *
        (sr2lnkreΓ hk hL nc om η N es).Kc) * 3 * (sr2lnkreWm L nc + 1) := Nat.mul_le_mul_left _ hW
    _ = _ := by ring

end Wn3

/-- `nBlk t ≤ t · (nb · (nb B))` from `Kc ≤ nb B`. -/
theorem sr2lnkre_nBlk_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)
    (hKc : (sr2lnkreΓ hk hL nc om η N es).Kc ≤ L.nb * sr2lnkB L) :
    (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) ≤
      sr2lnksT L nc η N es * (L.nb * (L.nb * sr2lnkB L)) := by
  unfold Sr2lnkdSplit.nBlk
  have hG : sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) = L.nb :=
    (sr2lnkre_G (L := L) nc η N es).symm
  rw [hG]
  calc sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc
      ≤ sr2lnksT L nc η N es * L.nb * (L.nb * sr2lnkB L) := Nat.mul_le_mul_left _ hKc
    _ = _ := by ring

theorem sr2lnkre_Wn3nB_le {t nBl : ℕ} {L : Sr2LaySpec} {nc : ℕ} {t' : ℕ}
    (hnB : nBl ≤ t * (L.nb * (L.nb * sr2lnkB L))) (ht : t = t') :
    sr2lnkreWn3 L nc * nBl ≤ t' * sr2lnkreCw L nc := by
  subst ht
  unfold sr2lnkreCw
  calc sr2lnkreWn3 L nc * nBl ≤ sr2lnkreWn3 L nc * (t * (L.nb * (L.nb * sr2lnkB L))) :=
        Nat.mul_le_mul_left _ hnB
    _ = _ := by ring

theorem sr2lnkre_pow_Wn3 {L : Sr2LaySpec} {nc : ℕ} {N t nBl Kt : ℕ}
    (hN : 2 ≤ N) (ht : t ≤ Kt * (Nat.log2 N + 1))
    (hnB : nBl ≤ t * (L.nb * (L.nb * sr2lnkB L))) :
    2 ^ (sr2lnkreWn3 L nc * nBl) ≤ N ^ (2 * Kt * sr2lnkreCw L nc) :=
  (Nat.pow_le_pow_right two_pos (sr2lnkre_Wn3nB_le hnB rfl)).trans (sr2lnkw_two_pow_le hN ht _)

theorem sr2lnkre_nBlk_pow {L : Sr2LaySpec} {N t nBl Kt : ℕ}
    (hN : 2 ≤ N) (ht : t ≤ Kt * (Nat.log2 N + 1))
    (hnB : nBl ≤ t * (L.nb * (L.nb * sr2lnkB L))) :
    nBl ≤ N ^ (2 * Kt * (L.nb * (L.nb * sr2lnkB L))) :=
  (hnB.trans Nat.lt_two_pow_self.le).trans (sr2lnkw_two_pow_le hN ht _)


/-- `Wn3 · nB ≤ a (log2 N + 1)`. -/
theorem sr2lnkre_Wn3_log {L : Sr2LaySpec} {nc nBl t N Kt : ℕ}
    (ht : t ≤ Kt * (Nat.log2 N + 1)) (hnB : nBl ≤ t * (L.nb * (L.nb * sr2lnkB L))) :
    sr2lnkreWn3 L nc * nBl ≤ (Kt * sr2lnkreCw L nc) * (Nat.log2 N + 1) := by
  refine (sr2lnkre_Wn3nB_le hnB rfl).trans ?_
  calc t * sr2lnkreCw L nc ≤ (Kt * (Nat.log2 N + 1)) * sr2lnkreCw L nc := Nat.mul_le_mul_right _ ht
    _ = _ := by ring

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lnkra_ed_done`: the position stride `nktW` is an instance-free constant (`ModSr2LayNestedKindRamEdDn18d`)

Prefix `sr2lnkreDn18`. Agent EB. `Γ.nktW = sr2lnkreDn18WnC L nc` for every `(η, N, es)`: the group widths are the
constants `sr2lnksFT/FS/OT/OS/US L nc g` (`rfl`). So the program constant `Wn` of the receivers can be `sr2lnkreDn18WnC`
and then `Sr2lnkreCallSem.hWn : Wn = Γ.nktW` holds (no need for the larger `sr2lnkreWn3`). `1 ≤ WnC ≤ Wm + 1`.
-/

namespace APSPResearch.Modular.SharedRows

/-- The position stride constant. -/
def sr2lnkreDn18WnC (L : Sr2LaySpec) (nc : ℕ) : ℕ :=
  ∑ g ∈ Finset.range L.nb, (sr2lnksFT L nc g + sr2lnksFS L nc g + (sr2lnksOT L nc g + sr2lnksOS L nc g) +
    sr2lnksUS L nc g) + 1

section WnC

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lnkreDn18_nktW_eq : (sr2lnkreΓ hk hL nc om η N es).nktW = sr2lnkreDn18WnC L nc := by
  unfold Sr2lnklGeo.nktW sr2lnkreDn18WnC
  rw [← sr2lnkre_G nc η N es]
  refine congrArg (· + 1) (Finset.sum_congr rfl fun g hg => ?_)
  have h1 : (sr2lnkreΓ hk hL nc om η N es).fT g = sr2lnksFT L nc g := rfl
  have h2 : (sr2lnkreΓ hk hL nc om η N es).fS g = sr2lnksFS L nc g := rfl
  have h3 : (sr2lnkreΓ hk hL nc om η N es).oT g = sr2lnksOT L nc g := rfl
  have h4 : (sr2lnkreΓ hk hL nc om η N es).oS g = sr2lnksOS L nc g := rfl
  have h5 : (sr2lnkreΓ hk hL nc om η N es).us g = sr2lnksUS L nc g := rfl
  rw [h1, h2, h3, h4, h5]

end WnC

theorem sr2lnkreDn18WnC_pos (L : Sr2LaySpec) (nc : ℕ) : 1 ≤ sr2lnkreDn18WnC L nc := by
  unfold sr2lnkreDn18WnC; omega

theorem sr2lnkreDn18WnC_le (L : Sr2LaySpec) (nc : ℕ) : sr2lnkreDn18WnC L nc ≤ sr2lnkreWm L nc + 1 := by
  unfold sr2lnkreDn18WnC sr2lnkreWm
  refine Nat.add_le_add_right (Finset.sum_le_sum fun g hg => ?_) 1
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
# `sr2lnkra_ed_done`: the read set `Rs` and its disjointness (`ModSr2LayNestedKindRamEdDn18f`)

Prefix `sr2lnkreDn18`. Agent EB2.
-/

namespace APSPResearch.Modular.SharedRows

/-- The read set. -/
def sr2lnkreDn18Rs (C Pp PL FR nBd LO nRJ POOL numJ TT nT2 : ℕ) (a : ℕ) : Prop :=
  (C ≤ a ∧ a < C + 19) ∨ (Pp ≤ a ∧ a < Pp + PL) ∨ (FR ≤ a ∧ a < FR + nBd) ∨ (LO ≤ a ∧ a ≤ LO + nRJ) ∨
    (POOL ≤ a ∧ a < POOL + numJ) ∨ (TT ≤ a ∧ a < TT + nT2)

section Rs

variable {C Pp PL FR nBd LO nRJ POOL numJ TT nT2 : ℕ}

theorem sr2lnkreDn18Rs_C (k : ℕ) (hk : k < 19) :
    sr2lnkreDn18Rs C Pp PL FR nBd LO nRJ POOL numJ TT nT2 (C + k) := Or.inl ⟨by omega, by omega⟩

theorem sr2lnkreDn18Rs_P (i : ℕ) (hi : i < PL) :
    sr2lnkreDn18Rs C Pp PL FR nBd LO nRJ POOL numJ TT nT2 (Pp + i) := Or.inr (Or.inl ⟨by omega, by omega⟩)

theorem sr2lnkreDn18Rs_F (i : ℕ) (hi : i < nBd) :
    sr2lnkreDn18Rs C Pp PL FR nBd LO nRJ POOL numJ TT nT2 (FR + i) :=
  Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))

theorem sr2lnkreDn18Rs_L (i : ℕ) (hi : i ≤ nRJ) :
    sr2lnkreDn18Rs C Pp PL FR nBd LO nRJ POOL numJ TT nT2 (LO + i) :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))

theorem sr2lnkreDn18Rs_O (i : ℕ) (hi : i < numJ) :
    sr2lnkreDn18Rs C Pp PL FR nBd LO nRJ POOL numJ TT nT2 (POOL + i) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))

theorem sr2lnkreDn18Rs_T (i : ℕ) (hi : i < nT2) :
    sr2lnkreDn18Rs C Pp PL FR nBd LO nRJ POOL numJ TT nT2 (TT + i) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))

/-- `Rs` avoids the expression block. -/
theorem sr2lnkreDn18Rs_B {PB D : ℕ} (h1 : FR + nBd ≤ PB) (h2 : LO + nRJ < PB) (h3 : POOL + numJ ≤ PB)
    (h4 : PB + D ≤ C) (h5 : C + 19 ≤ TT) (h6 : PB + D ≤ Pp) (h7 : PB + D ≤ TT) :
    ∀ a, sr2lnkreDn18Rs C Pp PL FR nBd LO nRJ POOL numJ TT nT2 a → ¬ (PB ≤ a ∧ a < PB + D) := by
  intro a ha hh
  rcases ha with h | h | h | h | h | h <;> omega

/-- `Rs` avoids the staging zone `Zd`. -/
theorem sr2lnkreDn18Rs_Z {DW DL nB EDG : ℕ} (h1 : FR + nBd ≤ EDG) (h2 : LO + nRJ < EDG) (h3 : POOL + numJ ≤ EDG)
    (h4 : EDG ≤ C) (h5 : C + 19 ≤ TT) (h6 : TT + nT2 ≤ DW) (h7 : DW + 3 * nB = DL) (h8 : DL + 8 ≤ Pp)
    (h9 : EDG ≤ DW) :
    ∀ a, sr2lnkreDn18Rs C Pp PL FR nBd LO nRJ POOL numJ TT nT2 a → ¬ sr2lnkrtEdPqZd DW DL nB a := by
  intro a ha hz
  unfold sr2lnkrtEdPqZd at hz
  rcases ha with h | h | h | h | h | h <;> omega

/-- `Rs` avoids the record zones. -/
theorem sr2lnkreDn18Rs_R {REC SIDE EX w cap : ℕ} (h1 : FR + nBd ≤ Pp) (h2 : LO + nRJ < Pp) (h3 : POOL + numJ ≤ Pp)
    (h4 : C + 19 ≤ Pp) (h5 : TT + nT2 ≤ Pp) (h6 : Pp + PL ≤ REC) (h7 : REC ≤ SIDE) (h8 : SIDE ≤ EX) :
    ∀ a, sr2lnkreDn18Rs C Pp PL FR nBd LO nRJ POOL numJ TT nT2 a →
      ∀ c, ¬ sr2lnkrtEdRwZ REC SIDE EX w cap c a := by
  intro a ha c hz
  obtain ⟨-, h | h | h⟩ := hz
  · rcases ha with h' | h' | h' | h' | h' | h' <;> omega
  · have : SIDE ≤ SIDE + c * w := Nat.le_add_right _ _
    rcases ha with h' | h' | h' | h' | h' | h' <;> omega
  · rcases ha with h' | h' | h' | h' | h' | h' <;> omega

end Rs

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
# `sr2lnkra_ed_done`: the instance size bounds (`ModSr2LayNestedKindRamEdDn11h`)

Prefix `sr2lnkre`. `sr2lnkreK0 L nc η = 2 Kt C + 2 Kt (nb nb B)` and `sr2lnkreKw L nc η = 2 Kt Cw + 1` are the
exponents of the package (`Sr2lnkreNums`, Dn11d): for `N ≥ 2^(K Bp)`, `N ≥ Wn3` and the domain, `nTag, PA, nFam, nBlk ≤ N^K0`,
`2^(Wn3 nBlk) ≤ N^Kw`, `Wn3 ≤ N^Kw`.
-/

namespace APSPResearch.Modular.SharedRows

noncomputable def sr2lnkreK0 (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  2 * sr2lnkvKt L η * sr2lnkwC L nc + 2 * sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L))

noncomputable def sr2lnkreKw (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  2 * sr2lnkvKt L η * sr2lnkreCw L nc + 1

section Inst

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)

theorem sr2lnkre_inst_bounds {nc : ℕ} (hnc : 0 < nc) (om : Sr2lnkxOm L nc)
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) (hWN : sr2lnkreWn3 L nc ≤ N) :
    (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).nTag
        (sr2lnksT L nc η N es) ≤ N ^ sr2lnkreK0 L nc η ∧
    (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).nFam
        (sr2lnksT L nc η N es) ≤ N ^ sr2lnkreK0 L nc η ∧
    (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).PA
        (sr2lnksT L nc η N es) ≤ N ^ sr2lnkreK0 L nc η ∧
    (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).nBlk
        (sr2lnksT L nc η N es) ≤ N ^ sr2lnkreK0 L nc η ∧
    2 ^ (sr2lnkreWn3 L nc * (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).nBlk
        (sr2lnksT L nc η N es)) ≤ N ^ sr2lnkreKw L nc η ∧
    sr2lnkreWn3 L nc ≤ N ^ sr2lnkreKw L nc η := by
  obtain ⟨h1, h2, h3⟩ := sr2lnkre_dims_nat hk hL hnc om hη hN hdom
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hN2 : 2 ≤ N := le_trans (by
    have : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos this) hN
  have hks := (sr2lnks_group hL hnc hdom hLr).2.1
  have htl : sr2lnksT L nc η N es ≤ sr2lnkvKt L η * (Nat.log2 N + 1) := by
    have h := sr2lnkv_tlog hk hL nc hnc hη hdom
    have hM := sr2lnkM_pos L
    nlinarith
  have hKc := sr2lnkw_Kc_le L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om hks
  have hnB := sr2lnkre_nBlk_le hk hL nc om η N es hKc
  have hN1 : 1 ≤ N := by omega
  have hmono : ∀ a, a ≤ sr2lnkreK0 L nc η → ∀ x, x ≤ N ^ a → x ≤ N ^ sr2lnkreK0 L nc η :=
    fun a ha x hx => hx.trans (Nat.pow_le_pow_right hN1 ha)
  have hK1 : 2 * sr2lnkvKt L η * sr2lnkwC L nc ≤ sr2lnkreK0 L nc η := by
    unfold sr2lnkreK0; omega
  have hK2 : 2 * sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L)) ≤ sr2lnkreK0 L nc η := by
    unfold sr2lnkreK0; omega
  have hKw : 2 * sr2lnkvKt L η * sr2lnkreCw L nc ≤ sr2lnkreKw L nc η := by
    unfold sr2lnkreKw; omega
  refine ⟨hmono _ hK1 _ h1, hmono _ hK1 _ h2, hmono _ hK1 _ h3,
    hmono _ hK2 _ (sr2lnkre_nBlk_pow hN2 htl hnB), ?_, ?_⟩
  · exact (sr2lnkre_pow_Wn3 hN2 htl hnB).trans (Nat.pow_le_pow_right hN1 (by unfold sr2lnkreKw; omega))
  · calc sr2lnkreWn3 L nc ≤ N := hWN
      _ = N ^ 1 := (pow_one _).symm
      _ ≤ N ^ sr2lnkreKw L nc η := Nat.pow_le_pow_right hN1 (by unfold sr2lnkreKw; omega)

end Inst

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lnkra_ed_done`: the layout procedure with one spare record slot (`ModSr2LayNestedKindRamEdDn11b`)

Prefix `sr2lnkre`. `sr2lnkreTA2Body` is `sr2lnkrtEdTopABody` with the record regions sized for `cap + 1`
slots (`REC + 8 (cap+1) <= SIDE`, `SIDE + (cap+1) w <= EX`), as the receiver calls `Sr2lnkreRxN` need.
`sr2lnkreTA2_meets` is `sr2lnkrtEdTopA_meets` for that layout; `hhi` is
`P + (np+16) + (cap+1)(22+w) <= space` (so `EX + 4 (cap+1) <= space`).
-/

namespace APSPResearch.Modular.SharedRows

open Light


/-- The key-base exponent expression. -/
def sr2lnkreTA2EB (Wn3 : ℕ) : Expr := k Wn3 *' v 10

/-- `cap + 1 = numR · numJ · nT + 1` (one spare slot). -/
abbrev sr2lnkreTA2Cap : Expr := v 6 *' v 7 *' v 9 +' k 1

/-- The address expressions. -/
abbrev sr2lnkreTA2Rec (np : ℕ) : Expr := v 0 +' k (np + 16)
abbrev sr2lnkreTA2Gs (np : ℕ) : Expr := sr2lnkreTA2Rec np +' k 8 *' sr2lnkreTA2Cap
abbrev sr2lnkreTA2Ws (np : ℕ) : Expr := sr2lnkreTA2Gs np +' sr2lnkreTA2Cap
abbrev sr2lnkreTA2Side (np : ℕ) : Expr := sr2lnkreTA2Ws np +' k 8 *' sr2lnkreTA2Cap
abbrev sr2lnkreTA2Ex (np w : ℕ) : Expr := sr2lnkreTA2Side np +' sr2lnkreTA2Cap *' k w
abbrev sr2lnkreTA2Tt (D : ℕ) : Expr := v 3 +' k (D + 19)
abbrev sr2lnkreTA2Dw (D : ℕ) : Expr := sr2lnkreTA2Tt D +' k 2 *' v 9
abbrev sr2lnkreTA2Dl (D : ℕ) : Expr := sr2lnkreTA2Dw D +' k 3 *' v 10

/-- The 25 args of `sr2lnkrtEdTopBBody`. -/
def sr2lnkreTA2Args (D np w : ℕ) : List Expr :=
  [v 3, k (12 + w), sr2lnkreTA2Rec np, sr2lnkreTA2Side np, sr2lnkreTA2Ex np w, k w,
    v 0, v 1, v 4, v 5, v 7, v 6, v 13, v 11 *' v 12 *' v 14, sr2lnkreTA2Dw D, sr2lnkreTA2Dl D,
    sr2lnkreTA2Tt D, k 3 *' v 10 +' k 8, k (np - 1),
    v 3 +' k D, v 0 +' k np, sr2lnkreTA2Gs np, sr2lnkreTA2Ws np, v 2, v 9]

/-- **The layout procedure.** -/
def sr2lnkreTA2Body (iPow iB D np w Wn3 : ℕ) : Stmt :=
  .ite (v 8 <' v 11) (.set 13 (v 11)) (.set 13 (v 8)) ;;
  .call iPow [sr2lnkreTA2EB Wn3] 14 ;;
  .call iB (sr2lnkreTA2Args D np w) 0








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
# `sr2lnkra_ed_done`: the helper list of the wEdges package (`ModSr2LayNestedKindRamEdDn10c`)

Prefix `sr2lnkre`. Agent E3a.

## PUBLISHED STATEMENTS
`sr2lnkreH L nc om η nl hb np : List Stmt` (length `sr2lnkreHn = 26`, independent of `η`), placed at `hb + k`:
`0` TA2 (`sr2lnkreTA2Body (nl+2) (hb+1) D np (1+nb) Wn3`), `1` TopB (`sr2lnkrtEdTopBBody (hb+2) (hb+6)`),
`2` tag fill `sr2lnkrtEdRvFBody (hb+3)`, `3` `sr2lnkrtEdRvSBody (hb+4) (hb+5)`, `4` `TvAE`, `5` `TvE`,
`6` TopP (`sr2lnkrtEdTopPBody (hb+7) (hb+11) (1+nb)`), `7` PlR (`hb+8`), `8` PlJ (`hb+9`), `9` PlD (`hb+15`, `hb+10`),
`10` PlX (`hb+21`), `11` Tl (`hb+12 hb+13 hb+14`), `12` sort, `13` scan (`z = 7`), `14` cls,
`15` prep `RvQBody (hb+16) (hb+17)`, `16` `SgE` ... see `sr2lnkreHAt` (the fields give the exact statements).
`sr2lnkreH_at : Sr2lnkraAt Q nl i hb body (sr2lnkreH ..) → Sr2lnkreHAt L nc om Q nl hb np` (also the three
library procedures at `nl, nl+1, nl+2`).
`sr2lnkreD L nc om`: the expression depth `D` (`7 ≤ D`, and `sr2lnkreD_ge_*` for each expression).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section H

variable (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc)

/-- The flag expression of the receiver. -/
def sr2lnkreEFl : Sr2lnkrexE :=
  sr2lnkrtEdFlE (sr2lnkrmM L.nb) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc)
    (sr2lnkreFT L nc) (sr2lnkreΛ L) (sr2lnkreWF L nc) (sr2lnkreWO L nc)

/-- The record word expression of the receiver. -/
def sr2lnkreEV : Sr2lnkrexE :=
  sr2lnkrtEdVE (sr2lnkrmM L.nb) (sr2lnkreDn18WnC L nc) (sr2lnkreΛ L).G (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc)
    (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreΛ L) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
    (sr2lnkrtEdRv2Df (sr2lnkrtEdBdET' (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
        (sr2lnkreWE0 L nc) (sr2lnkreWE1 L nc) (sr2lnkreHY L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
        (sr2lnkreΛ L) (sr2lnkreDn18WnC L nc))
      (sr2lnkrtEdBdEP (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
        (sr2lnkreFT L nc) (sr2lnkreΛ L) (sr2lnkreDn18WnC L nc)))
    (fun l lp => sr2lnkrtTuNxDbE 14 (sr2lnkreDn18WnC L nc) l lp)
    (sr2lnkrtEdBdEP (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
      (sr2lnkreFT L nc) (sr2lnkreΛ L) (sr2lnkreDn18WnC L nc))
    (sr2lnkrtEdBdET' (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
      (sr2lnkreWE0 L nc) (sr2lnkreWE1 L nc) (sr2lnkreHY L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
      (sr2lnkreΛ L) (sr2lnkreDn18WnC L nc))

/-- The prep value expression `Sv`. -/
def sr2lnkreESv : Sr2lnkrexE :=
  sr2lnkrtEdSvE (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc) (sr2lnkreHY L nc)
    (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L) (sr2lnkrmM L.nb)

/-- The tag table value expression. -/
def sr2lnkreETv : Sr2lnkrexE :=
  sr2lnkrtEdTvE (sr2lnkreHY L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L)
    (sr2lnkrmM L.nb)

/-- **The expression depth** `D`: dominates `7 +` the depth of every expression of the program. -/
def sr2lnkreD : ℕ :=
  20 + sr2lnkrexDep sr2lnkrtEdEfE + sr2lnkrexDep sr2lnkrtEdSgAE + sr2lnkrexDep (sr2lnkreESv L nc om) +
    sr2lnkrexDep (sr2lnkreEFl L nc om) + sr2lnkrexDep sr2lnkrtEdRxAE + sr2lnkrexDep (sr2lnkreEV L nc om) +
    sr2lnkrexDep sr2lnkrtEdTvAE + sr2lnkrexDep (sr2lnkreETv L nc)

theorem sr2lnkreD_ge7 : 7 ≤ sr2lnkreD L nc om := by unfold sr2lnkreD; omega
theorem sr2lnkreD_geEf : 4 + sr2lnkrexDep sr2lnkrtEdEfE ≤ sr2lnkreD L nc om := by unfold sr2lnkreD; omega
theorem sr2lnkreD_geSgA : 7 + sr2lnkrexDep sr2lnkrtEdSgAE ≤ sr2lnkreD L nc om := by unfold sr2lnkreD; omega
theorem sr2lnkreD_geSv : 7 + sr2lnkrexDep (sr2lnkreESv L nc om) ≤ sr2lnkreD L nc om := by unfold sr2lnkreD; omega
theorem sr2lnkreD_geFl : 7 + sr2lnkrexDep (sr2lnkreEFl L nc om) ≤ sr2lnkreD L nc om := by unfold sr2lnkreD; omega
theorem sr2lnkreD_geRxA : 7 + sr2lnkrexDep sr2lnkrtEdRxAE ≤ sr2lnkreD L nc om := by unfold sr2lnkreD; omega
theorem sr2lnkreD_geV : 7 + sr2lnkrexDep (sr2lnkreEV L nc om) ≤ sr2lnkreD L nc om := by unfold sr2lnkreD; omega
theorem sr2lnkreD_geTvA : 7 + sr2lnkrexDep sr2lnkrtEdTvAE ≤ sr2lnkreD L nc om := by unfold sr2lnkreD; omega
theorem sr2lnkreD_geTv : 7 + sr2lnkrexDep (sr2lnkreETv L nc) ≤ sr2lnkreD L nc om := by unfold sr2lnkreD; omega

/-- **The helpers of the wEdges package** at `hb + k`. -/
def sr2lnkreH (_η : ℚ) (nl hb np : ℕ) : List Stmt :=
  [ sr2lnkreTA2Body (nl + 2) (hb + 1) (sr2lnkreD L nc om) np (1 + L.nb) (sr2lnkreWn3 L nc),
    sr2lnkrtEdTopBBody (hb + 2) (hb + 6),
    sr2lnkrtEdRvFBody (hb + 3),
    sr2lnkrtEdRvSBody (hb + 4) (hb + 5),
    sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl sr2lnkrtEdTvAE,
    sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl (sr2lnkreETv L nc),
    sr2lnkrtEdTopPBody (hb + 7) (hb + 11) (1 + L.nb),
    sr2lnkrtEdPlRBody (hb + 8),
    sr2lnkrtEdPlJBody (hb + 9),
    sr2lnkrtEdPlDBody (hb + 15) (hb + 10),
    sr2lnkrtEdPlXBody (hb + 21),
    sr2lnkrtEdTlBody (hb + 12) (hb + 13) (hb + 14),
    APSPResearch.Frontier.h2q3sSortBody,
    sr2lnkrtEdScProc 7 (nl + 1) (nl + 2) nl,
    sr2lnkrtEdClProc 7 (nl + 1) (nl + 2) nl,
    sr2lnkrtEdRvQBody (hb + 16) (hb + 17),
    sr2lnkrexBody 4 3 (nl + 1) (nl + 2) nl sr2lnkrtEdEfE,
    sr2lnkrtEdRvFBody (hb + 18),
    sr2lnkrtEdRvSBody (hb + 19) (hb + 20),
    sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl sr2lnkrtEdSgAE,
    sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl (sr2lnkreESv L nc om),
    sr2lnkrtEdRvBody (hb + 24) (hb + 22),
    sr2lnkrtEdRvFBody (hb + 23),
    sr2lnkrtEdRvSBody (hb + 25) (hb + 26),
    sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl (sr2lnkreEFl L nc om),
    sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl sr2lnkrtEdRxAE,
    sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl (sr2lnkreEV L nc om) ]


/-- **Locations** of the helpers (from `Sr2lnkraAt`). -/
structure Sr2lnkreHAt (Q : Program) (nl hb np : ℕ) : Prop where
  hlog : Q[nl]? = some srLog2Body
  hdiv : Q[nl + 1]? = some srDivNatBody
  hpow : Q[nl + 2]? = some paPow2Body
  hTA : Q[hb]? = some (sr2lnkreTA2Body (nl + 2) (hb + 1) (sr2lnkreD L nc om) np (1 + L.nb) (sr2lnkreWn3 L nc))
  hB : Q[hb + 1]? = some (sr2lnkrtEdTopBBody (hb + 2) (hb + 6))
  hTT : Q[hb + 2]? = some (sr2lnkrtEdRvFBody (hb + 3))
  hTS : Q[hb + 3]? = some (sr2lnkrtEdRvSBody (hb + 4) (hb + 5))
  hTvA : Q[hb + 4]? = some (sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl sr2lnkrtEdTvAE)
  hTv : Q[hb + 5]? = some (sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl (sr2lnkreETv L nc))
  hP : Q[hb + 6]? = some (sr2lnkrtEdTopPBody (hb + 7) (hb + 11) (1 + L.nb))
  hR : Q[hb + 7]? = some (sr2lnkrtEdPlRBody (hb + 8))
  hJ : Q[hb + 8]? = some (sr2lnkrtEdPlJBody (hb + 9))
  hD : Q[hb + 9]? = some (sr2lnkrtEdPlDBody (hb + 15) (hb + 10))
  hX : Q[hb + 10]? = some (sr2lnkrtEdPlXBody (hb + 21))
  hTl : Q[hb + 11]? = some (sr2lnkrtEdTlBody (hb + 12) (hb + 13) (hb + 14))
  hsort : Q[hb + 12]? = some APSPResearch.Frontier.h2q3sSortBody
  hscan : Q[hb + 13]? = some (sr2lnkrtEdScProc 7 (nl + 1) (nl + 2) nl)
  hcls : Q[hb + 14]? = some (sr2lnkrtEdClProc 7 (nl + 1) (nl + 2) nl)
  hPrep : Q[hb + 15]? = some (sr2lnkrtEdRvQBody (hb + 16) (hb + 17))
  hE : Q[hb + 16]? = some (sr2lnkrexBody 4 3 (nl + 1) (nl + 2) nl sr2lnkrtEdEfE)
  hF : Q[hb + 17]? = some (sr2lnkrtEdRvFBody (hb + 18))
  hS : Q[hb + 18]? = some (sr2lnkrtEdRvSBody (hb + 19) (hb + 20))
  hA : Q[hb + 19]? = some (sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl sr2lnkrtEdSgAE)
  hV : Q[hb + 20]? = some (sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl (sr2lnkreESv L nc om))
  hRecv : Q[hb + 21]? = some (sr2lnkrtEdRvBody (hb + 24) (hb + 22))
  hFr : Q[hb + 22]? = some (sr2lnkrtEdRvFBody (hb + 23))
  hSr : Q[hb + 23]? = some (sr2lnkrtEdRvSBody (hb + 25) (hb + 26))
  hFlag : Q[hb + 24]? = some (sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl (sr2lnkreEFl L nc om))
  hAr : Q[hb + 25]? = some (sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl sr2lnkrtEdRxAE)
  hVr : Q[hb + 26]? = some (sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl (sr2lnkreEV L nc om))


end H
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
# `sr2lnkra_ed_done`: instance-free polylog bounds on the helper times (`ModSr2LayNestedKindRamEdDn10a`)

Prefix `sr2lnkre`. **Generic `L0` form** (all scalars `≤ L0`, `log₂` of big values `≤ L0`; profile
`Sr2lnkreSc L0 Tab Meta WF WO HY WM0 WM1 WE0 WE1 FTl OTl FV FA FT FF Λ t Kc ks nB X wm wmV wf wm0 wm1 we0 we1 wy Wm Dm Rm Wn`; matches E4's envelope widths `WE0 WE1 we0 we1`). **PUBLISHED STATEMENTS** (all proved, no instance):
* `sr2lnkre_Tp_le S hPA : sr2lnkrePqT Tab Meta WF WO HY FV FA FT FF Λ t Kc ks nB X wm Dm Rm PA ≤ 10^12 * L0^13`
  (needs `Nat.log2 PA ≤ L0`). NOTE: `sr2lnkrtEdStTxT/StFxT/StTgT/TtLT` now charge `exeTE` with `V = 2^wm`
  (digits `< radix ≤ 2^wm`), not the radix product, otherwise `Tp` has a `30·prod(FA.bs)` term (power of `N`).
* `sr2lnkre_TrX_le S : sr2lnkreRxTV .. Wn + sr2lnkreRxTF .. ≤ 10^12 * L0^13`
  (`TF`, `TV` of `sr2lnkreRx_meets`; `TA = 1080`), then
  `sr2lnkre_Tr_le hL (hn : 12 + w ≤ L0) (h : TF + TV ≤ 10^12 L0^13) : sr2lnkrtEdRvT (12+w) TF 1080 TV ≤ 10^13 * L0^14`.
* `sr2lnkre_TvX_le S hnT : TvT (TtLT ..) (StFxT ..) nT + 80 ≤ 10^12 * L0^13` (`hnT : log₂ (2 nT) ≤ L0`), then
  `sr2lnkre_TT1_le hL hI : sr2lnkrtEdRvFT (2 nT) 180 (I + 80) ≤ (nT + 1) * (10^13 * L0^13)`; the factor `nT + 1` is
  absorbed in `N^E` by the caller (`nT ≤ Ck N^E`).
The instance profile (`L0 = K (log₂ N + 1)`) is in `ModSr2LayNestedKindRamEdDn10b`.
-/

open Lean Elab Tactic Meta in
meta partial def sr2lnkreUniE (L0 : Expr) (e : Expr) : MetaM Expr := do
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return mkNatAdd (← sr2lnkreUniE L0 a) (← sr2lnkreUniE L0 b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return mkNatMul (← sr2lnkreUniE L0 a) (← sr2lnkreUniE L0 b)
  | (``OfNat.ofNat, _) => return e
  | (``HPow.hPow, #[_, _, _, _, a, n]) =>
      if n.isRawNatLit || n.isAppOfArity ``OfNat.ofNat 3 then
        mkAppM ``HPow.hPow #[← sr2lnkreUniE L0 a, n]
      else return L0
  | _ => return L0
open Lean Elab Tactic Meta in
elab "sr2lnkre_uni " l:term : tactic => do
  let g ← getMainGoal
  g.withContext do
    let L0 ← elabTerm l (some (mkConst ``Nat))
    let t ← whnfR (← g.getType)
    match t.getAppFnArgs with
    | (``LE.le, #[_, _, a, _]) =>
      let a' ← sr2lnkreUniE L0 a
      let ng ← mkFreshExprMVar (← mkAppM ``LE.le #[a, a'])
      let t2 ← mkAppM ``LE.le #[a', t.appArg!]
      let ng2 ← mkFreshExprMVar t2
      g.assign (← mkAppM ``le_trans #[ng, ng2])
      replaceMainGoal [ng.mvarId!, ng2.mvarId!]
    | _ => throwError "not ≤"

namespace APSPResearch.Modular.SharedRows

/-- **The scalar profile of an instance** (every scalar `≤ L0`, every big value has `log₂ ≤ L0`). -/
structure Sr2lnkreSc (L0 : ℕ) (Tab Meta WF WO HY WM0 WM1 WE0 WE1 FTl OTl : List ℕ)
    (FV FA FT FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (t Kc : ℕ) (ks : ℕ → ℕ)
    (nB X wm wmV wf wm0 wm1 we0 we1 wy Wm Dm Rm Wn : ℕ) : Prop where
  hL : 1 ≤ L0
  tab : Tab.length ≤ L0
  mta : Meta.length ≤ L0
  wf' : WF.length ≤ L0
  wo : WO.length ≤ L0
  hy : HY.length ≤ L0
  w0 : WM0.length ≤ L0
  w1 : WM1.length ≤ L0
  e0 : WE0.length ≤ L0
  e1 : WE1.length ≤ L0
  ftl : FTl.length ≤ L0
  otl : OTl.length ≤ L0
  nkV : FV.nk ≤ L0
  nkA : FA.nk ≤ L0
  nkT : FT.nk ≤ L0
  nkF : FF.nk ≤ L0
  lV : FV.wl.length ≤ L0
  lA : FA.wl.length ≤ L0
  lT : FT.wl.length ≤ L0
  lF : FF.wl.length ≤ L0
  G : Λ.G ≤ L0
  t' : t ≤ L0
  Kc' : Kc ≤ L0
  nB' : nB ≤ L0
  X' : Nat.log2 X ≤ L0
  wm' : wm ≤ L0
  p2wm : 2 ^ wm ≤ L0
  wmV' : wmV ≤ L0
  wf'' : wf ≤ L0
  wm0' : wm0 ≤ L0
  wm1' : wm1 ≤ L0
  we0' : we0 ≤ L0
  we1' : we1 ≤ L0
  wy' : wy ≤ L0
  Wm' : Nat.log2 (Wm + Dm) ≤ L0
  Dm' : Nat.log2 Dm ≤ L0
  Rm' : Rm ≤ L0
  Wn' : Wn ≤ L0
  pV : Nat.log2 (FV.bs Λ t Kc ks).prod ≤ L0
  pA : Nat.log2 (FA.bs Λ t Kc ks).prod ≤ L0
  pT : Nat.log2 (FT.bs Λ t Kc ks).prod ≤ L0
  pF : Nat.log2 (FF.bs Λ t Kc ks).prod ≤ L0

theorem sr2lnkreSc_log {L0 x : ℕ} (hL : 1 ≤ L0) (hx : x ≤ L0) : Nat.log2 x ≤ L0 := by
  have : Nat.log2 x ≤ x := Nat.log2_le_self x
  omega

set_option maxHeartbeats 8000000 in
theorem sr2lnkre_TrX_le {L0 : ℕ} {Tab Meta WF WO HY WM0 WM1 WE0 WE1 FTl OTl : List ℕ}
    {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {t Kc : ℕ} {ks : ℕ → ℕ}
    {nB X wm wmV wf wm0 wm1 we0 we1 wy Wm Dm Rm Wn : ℕ}
    (S : Sr2lnkreSc L0 Tab Meta WF WO HY WM0 WM1 WE0 WE1 FTl OTl FV FA FT FF Λ t Kc ks nB X wm wmV wf wm0 wm1 we0 we1 wy Wm Dm Rm Wn) :
    sr2lnkreRxTV Tab Meta WM0 WM1 WE0 WE1 HY FV FA FT FF Λ FTl OTl t Kc ks nB X wm wmV wf wm0 wm1 we0 we1 wy Wm Dm Rm Wn +
      sr2lnkreRxTF Tab Meta FV FA FT Λ FTl OTl t Kc ks nB X wm wmV wf Wm Dm Rm ≤ 10 ^ 12 * L0 ^ 13 := by
  rcases S with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42⟩
  have hl2 : Nat.log2 2 ≤ L0 := by
    have : Nat.log2 2 = 1 := by decide
    omega
  have hDm : Nat.log2 Dm ≤ L0 := h36
  have hRm : Nat.log2 Rm ≤ L0 := sr2lnkreSc_log h1 h37
  have hWD : Nat.log2 (Wm + Dm) ≤ L0 := h35
  have hWm : Nat.log2 Wm ≤ L0 := (sr2lnkrexm_log2_mono (Nat.le_add_right Wm Dm)).trans h35
  simp only [sr2lnkreRxTV, sr2lnkreRxTF, sr2lnkrtEdFlT, sr2lnkrtEdFlTR, sr2lnkrtEdFlTA, sr2lnkrtEdVT, sr2lnkrtEdRv2KyT, sr2lnkrtEdRv2SgT, sr2lnkrtEdBdTT, sr2lnkrtEdBdET, sr2lnkrtTuNxMkT, sr2lnkrtTuNxPkT, sr2lnkrtTuNxCtT, sr2lnkrtEdRv2GeT, Sr2lnkrexG.sr2lnkrtTuNxT0T, Sr2lnkrexG.sr2lnkrtTuNxT1T, Sr2lnkrexG.sr2lnkrtTuNxE0T, sr2lnkrtTuNxDbT, sr2lnkrtEdXRT, sr2lnkreDn19XRT, sr2lnkreDn19XAT, sr2lnkrexeTEL, sr2lnkrtEdXRFT, sr2lnkrtEdXAT, sr2lnkrtEdXAFT, sr2lnkrtEdXTET, sr2lnkrexeTE, sr2lnkrexeTDL, sr2lnkrexrTR, Sr2lnkrexG.sr2lnkrexrTS, sr2lnkrexmLdT, srLog2Steps, Nat.log2_two_pow, sr2lnkrtEdXPDT, sr2lnkrtEdXDFT, sr2lnkrtEdXDOT]
  sr2lnkre_uni L0
  · gcongr
  · ring_nf
    have hp : ∀ k, k ≤ 13 → L0 ^ k ≤ L0 ^ 13 := fun k hk => Nat.pow_le_pow_right h1 hk
    have := hp 1 (by norm_num); have := hp 2 (by norm_num); have := hp 3 (by norm_num)
    have := hp 4 (by norm_num); have := hp 5 (by norm_num); have := hp 6 (by norm_num)
    have := hp 7 (by norm_num); have := hp 8 (by norm_num); have := hp 9 (by norm_num)
    have := hp 10 (by norm_num); have := hp 11 (by norm_num); have := hp 12 (by norm_num)
    have h0 : 1 ≤ L0 ^ 13 := Nat.one_le_pow _ _ h1
    simp only [pow_one] at *
    linarith

set_option maxHeartbeats 8000000 in
theorem sr2lnkre_Tp_le {L0 : ℕ} {Tab Meta WF WO HY WM0 WM1 WE0 WE1 FTl OTl : List ℕ}
    {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {t Kc : ℕ} {ks : ℕ → ℕ}
    {nB X wm wmV wf wm0 wm1 we0 we1 wy Wm Dm Rm Wn PA : ℕ}
    (S : Sr2lnkreSc L0 Tab Meta WF WO HY WM0 WM1 WE0 WE1 FTl OTl FV FA FT FF Λ t Kc ks nB X wm wmV wf wm0 wm1 we0 we1 wy Wm Dm Rm Wn)
    (hPA : Nat.log2 PA ≤ L0) :
    sr2lnkrePqT Tab Meta WF WO HY FV FA FT FF Λ t Kc ks nB X wm Dm Rm PA ≤ 10 ^ 12 * L0 ^ 13 := by
  rcases S with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42⟩
  have hDm : Nat.log2 Dm ≤ L0 := h36
  have hRm : Nat.log2 Rm ≤ L0 := sr2lnkreSc_log h1 h37
  simp only [sr2lnkrePqT, sr2lnkrtEdRvQT, sr2lnkrtEdRvFT, sr2lnkrtEdSvT, sr2lnkrtEdSvTI, sr2lnkrtEdW5T, sr2lnkrtEdW5TF, sr2lnkrtEdDwFdT, sr2lnkrtEdXTET, sr2lnkrtEdStTxT, sr2lnkrtEdStFxT, sr2lnkrtEdStFvT, sr2lnkrtEdStTgT, sr2lnkrtEdSgPVT, sr2lnkrexeTE, sr2lnkrexeTDL, sr2lnkrexrTR, Sr2lnkrexG.sr2lnkrexrTS, sr2lnkrexmLdT, srLog2Steps, Nat.log2_two_pow]
  sr2lnkre_uni L0
  · gcongr
  · ring_nf
    have hp : ∀ k, k ≤ 13 → L0 ^ k ≤ L0 ^ 13 := fun k hk => Nat.pow_le_pow_right h1 hk
    have := hp 1 (by norm_num); have := hp 2 (by norm_num); have := hp 3 (by norm_num)
    have := hp 4 (by norm_num); have := hp 5 (by norm_num); have := hp 6 (by norm_num)
    have := hp 7 (by norm_num); have := hp 8 (by norm_num); have := hp 9 (by norm_num)
    have := hp 10 (by norm_num); have := hp 11 (by norm_num); have := hp 12 (by norm_num)
    have h0 : 1 ≤ L0 ^ 13 := Nat.one_le_pow _ _ h1
    simp only [pow_one] at *
    linarith

set_option maxHeartbeats 8000000 in
theorem sr2lnkre_TvX_le {L0 : ℕ} {Tab Meta WF WO HY WM0 WM1 WE0 WE1 FTl OTl : List ℕ}
    {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {t Kc : ℕ} {ks : ℕ → ℕ}
    {nB X wm wmV wf wm0 wm1 we0 we1 wy Wm Dm Rm Wn nT : ℕ}
    (S : Sr2lnkreSc L0 Tab Meta WF WO HY WM0 WM1 WE0 WE1 FTl OTl FV FA FT FF Λ t Kc ks nB X wm wmV wf wm0 wm1 we0 we1 wy Wm Dm Rm Wn)
    (hnT : Nat.log2 (2 * nT) ≤ L0) :
    sr2lnkrtEdTvT
        (sr2lnkrtEdTtLT (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) FA.wl.length FT.wl.length wm X
          (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod)
        (sr2lnkrtEdStFxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FF.wl.length wm X
          (FA.bs Λ t Kc ks).prod HY.length) nT + 80 ≤ 10 ^ 12 * L0 ^ 13 := by
  rcases S with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42⟩
  simp only [sr2lnkrtEdTvT, sr2lnkrtEdTtLT, sr2lnkrtEdStFxT, sr2lnkrtEdStFvT, sr2lnkrexeTE, sr2lnkrexeTDL, sr2lnkrexrTR, Sr2lnkrexG.sr2lnkrexrTS, sr2lnkrexmLdT, srLog2Steps, Nat.log2_two_pow]
  have hl2 : Nat.log2 2 ≤ L0 := by
    have : Nat.log2 2 = 1 := by decide
    omega
  sr2lnkre_uni L0
  · gcongr
  · ring_nf
    have hp : ∀ k, k ≤ 13 → L0 ^ k ≤ L0 ^ 13 := fun k hk => Nat.pow_le_pow_right h1 hk
    have := hp 1 (by norm_num); have := hp 2 (by norm_num); have := hp 3 (by norm_num)
    have := hp 4 (by norm_num); have := hp 5 (by norm_num); have := hp 6 (by norm_num)
    have := hp 7 (by norm_num); have := hp 8 (by norm_num); have := hp 9 (by norm_num)
    have := hp 10 (by norm_num); have := hp 11 (by norm_num); have := hp 12 (by norm_num)
    have h0 : 1 ≤ L0 ^ 13 := Nat.one_le_pow _ _ h1
    simp only [pow_one] at *
    linarith

/-- **`TT1` from the per-row time** `I = TvT .. ≤ c L0^13`: `RvFT (2 nT) 180 (I + 80)
≤ (nT + 1) c L0^13`. -/
theorem sr2lnkre_TT1_le {L0 nT I : ℕ} (hL : 1 ≤ L0) (hI : I ≤ 10 ^ 12 * L0 ^ 13) :
    sr2lnkrtEdRvFT (2 * nT) 180 (I + 80) ≤ (nT + 1) * (10 ^ 13 * L0 ^ 13) := by
  have h0 : 1 ≤ L0 ^ 13 := Nat.one_le_pow _ _ hL
  unfold sr2lnkrtEdRvFT
  nlinarith [Nat.zero_le nT, Nat.zero_le (nT * L0 ^ 13)]

/-- **`Tr` from the expression times**: `RvT nW TF 1080 TV`. -/
theorem sr2lnkre_Tr_le {L0 nW TF TV : ℕ} (hL : 1 ≤ L0) (hn : nW ≤ L0)
    (h : TF + TV ≤ 10 ^ 12 * L0 ^ 13) :
    sr2lnkrtEdRvT nW TF 1080 TV ≤ 10 ^ 13 * L0 ^ 14 := by
  have h0 : 1 ≤ L0 ^ 13 := Nat.one_le_pow _ _ hL
  have h1 : L0 ^ 13 ≤ L0 ^ 14 := Nat.pow_le_pow_right hL (by norm_num)
  have h2 : nW * TV ≤ L0 * (10 ^ 12 * L0 ^ 13) := Nat.mul_le_mul hn (by omega)
  unfold sr2lnkrtEdRvT sr2lnkrtEdRvFT
  have h3 : L0 * (10 ^ 12 * L0 ^ 13) = 10 ^ 12 * L0 ^ 14 := by ring
  nlinarith [Nat.mul_le_mul hn (le_refl 1140)]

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
# `sr2lnkra_ed_done`: the tag fill bundle at the stored record memory (`ModSr2LayNestedKindRamEdDn15b`)

Prefix `sr2lnkre`. Agent G1. `sr2lnkre_TvH_cs`: `sr2lnkre_TvH` at the memory
`sr2lnkrtEdCsM C 0 (sr2lnkrtEdTopBVals PB nW REC SIDE EX w P FR POOL LO numJ numR nPv B DW DL TT nWD np1) μ`
(the record occupies `[C, C + 19)`, disjoint from the param block at `P`: `C + 19 ≤ P`; the record sits
above the expression block: `PB + D ≤ C`), from the param block `Seg μ P par` of the original memory.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section TvHCs

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
  (hX : Sr2lnkrbXOk L.nb nX ssX) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))

include hη hX hdom

/-- **The tag fill bundle at the record memory.** -/
theorem sr2lnkre_TvH_cs {W : ℤ} {Sp PB D C P FR M X Wn t Kc nT nF nB : ℕ} {μ : ℕ → ℤ} {ks : ℕ → ℕ}
    {nW REC SIDE EX w POOL LO numJ numR nPv B DW DL TT nWD np1 : ℕ}
    (ht : t = sr2lnksT L nc η N es) (hKc : Kc = (sr2lnkreΓ hk hL nc om η N es).Kc)
    (hnT : nT = (sr2lnkreZ hk hL nc om η N es).nTag t)
    (hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam t)
    (hnB : nB = (sr2lnkreZ hk hL nc om η N es).nBlk t)
    (hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks)
    (hseg : Seg μ P (sr2lnkrfPar L nc η nX ssX N es))
    (SW : (Sp : ℤ) ≤ W) (MW : (M : ℤ) ≤ W)
    (hC : PB + D ≤ C) (hCP : C + 19 ≤ P)
    (CS : C + 7 < Sp) (PS : P + (sr2lnkrmM L.nb + 14) < Sp) (FRS : FR ≤ Sp)
    (kS : P + (sr2lnkrmM L.nb + 32) + L.nb ≤ Sp) (Kc0 : 0 < Kc) (hWn : 1 ≤ Wn)
    (nX' : nT ≤ X) (hXA : ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod ≤ X + 1)
    (hZ : 128 * sr2lnkreTvZ nT nF nB Kc (sr2lnkreΛ L).G t X (sr2lnkreWm L nc) Wn
      (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (sr2lnkreFF L nc).wl.length
      (sr2lnkreHY L nc).length ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod
      ((sr2lnkreFT L nc).bs (sr2lnkreΛ L) t Kc ks).prod
      ((sr2lnkreFF L nc).bs (sr2lnkreΛ L) t Kc ks).prod ≤ M) :
    Sr2lnkrtEdTvH W Sp PB D
      (sr2lnkrtEdCsM C 0 (sr2lnkrtEdTopBVals PB nW REC SIDE EX w P FR POOL LO numJ numR nPv B DW DL TT
        nWD np1) μ)
      (sr2lnkreHY L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkreFF L nc)
      (sr2lnkreΛ L) (sr2lnkrmM L.nb) C P t Kc FR nT nF nB ks X (sr2lnkreWm L nc) M := by
  have hl : (sr2lnkrtEdTopBVals PB nW REC SIDE EX w P FR POOL LO numJ numR nPv B DW DL TT nWD np1).length
      = 19 := by simp [sr2lnkrtEdTopBVals]
  refine sr2lnkre_TvH hk hL nc om hη hX hdom (PB := PB) (D := D) (C := C) (P := P) (FR := FR) (M := M)
    (X := X) (Wn := Wn) ht hKc hnT hnF hnB hks ?_ SW MW ?_ ?_ CS PS ?_ (by omega) FRS kS Kc0 hWn nX' hXA hZ
  · intro i hi
    have e := hseg i hi
    rw [sr2lnkrtEdTopB_rd, hl, if_neg (by omega)]
    exact e
  · simp [sr2lnkrtEdTopB_rd, hl, sr2lnkrtEdTopBVals]
  · simp [sr2lnkrtEdTopB_rd, hl, sr2lnkrtEdTopBVals]
  · intro k hk; right; omega

end TvHCs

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
# `sr2lnkra_ed_done`: the tag fill call, ready for `sr2lnkre_assemble` (`ModSr2LayNestedKindRamEdDn15c`)

Prefix `sr2lnkre`. Agent G1. `sr2lnkre_hTT`: the `Meets` of the tag table fill procedure `iTT`
(`sr2lnkrtEdRvFBody iS`, args `[2 nT, 0, 0, 0, 0, 0, C]`) at the record memory, post `sr2lnkreTvPost`
(which is the hypothesis of `sr2lnkre_fill_rd`, Dn11k), time `sr2lnkreTvTT1`.
See the docstring of Dn15a for the published statements.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The postcondition of the tag fill: the table cells hold `tv`, other cells outside the expression block and
the table are unchanged from `M1`. -/
def sr2lnkreTvPost (PB D TT n : ℕ) (tv : ℕ → ℤ) (M1 : ℕ → ℤ) : ℤ → (ℕ → ℤ) → Prop :=
  fun _ μ' => (∀ r < n, μ' (TT + r) = tv r) ∧
    ∀ a, ¬ (PB ≤ a ∧ a < PB + D) → ¬ (TT ≤ a ∧ a < TT + n) → μ' a = M1 a

/-- The time of the tag fill. -/
def sr2lnkreTvTT1 (HY : List ℕ) (FT FA FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (t Kc nT X wm : ℕ)
    (ks : ℕ → ℕ) : ℕ :=
  sr2lnkrtEdRvFT (2 * nT) 180 (sr2lnkrtEdTvT
    (sr2lnkrtEdTtLT (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) FA.wl.length FT.wl.length wm X
      (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod)
    (sr2lnkrtEdStFxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FF.wl.length wm X
      (FA.bs Λ t Kc ks).prod HY.length) nT + 80)

section HTT

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
  (hX : Sr2lnkrbXOk L.nb nX ssX) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))

include hη hX hdom

set_option maxHeartbeats 4000000 in
/-- **The tag fill call** (the hypothesis `hTT` of `sr2lnkre_assemble`, with `RT := sr2lnkreTvPost ..`). -/
theorem sr2lnkre_hTT {lim : Limits} {Q : Program} {dpt iTT iS iA iV iDiv iPow iLog PB D C P FR M X Wn
    t Kc nT nF nB : ℕ} {μ : ℕ → ℤ} {ks : ℕ → ℕ}
    {nW REC SIDE EX w POOL LO numJ numR nPv B DW DL TT nWD np1 : ℕ}
    (hp : Q[iTT]? = some (sr2lnkrtEdRvFBody iS)) (hs : Q[iS]? = some (sr2lnkrtEdRvSBody iA iV))
    (hA : Q[iA]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog sr2lnkrtEdTvAE))
    (hV : Q[iV]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog (sr2lnkrtEdTvE (sr2lnkreHY L nc)
      (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L) (sr2lnkrmM L.nb))))
    (hdiv : Q[iDiv]? = some srDivNatBody) (hpow : Q[iPow]? = some paPow2Body)
    (hlog : Q[iLog]? = some srLog2Body)
    (ht : t = sr2lnksT L nc η N es) (hKc : Kc = (sr2lnkreΓ hk hL nc om η N es).Kc)
    (hnT : nT = (sr2lnkreZ hk hL nc om η N es).nTag t)
    (hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam t)
    (hnB : nB = (sr2lnkreZ hk hL nc om η N es).nBlk t)
    (hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks)
    (hseg : Seg μ P (sr2lnkrfPar L nc η nX ssX N es))
    (hsw : (lim.space : ℤ) ≤ lim.word) (MW : (M : ℤ) ≤ lim.word)
    (hC : PB + D ≤ C) (hTTe : TT = C + 19) (hTP : TT + 2 * nT ≤ P)
    (hTs : TT + 2 * nT ≤ lim.space) (PS : P + (sr2lnkrmM L.nb + 14) < lim.space) (FRS : FR ≤ lim.space)
    (kS : P + (sr2lnkrmM L.nb + 32) + L.nb ≤ lim.space) (Kc0 : 0 < Kc) (hWn : 1 ≤ Wn)
    (nX' : nT ≤ X) (hXA : ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod ≤ X + 1)
    (hZ : 128 * sr2lnkreTvZ nT nF nB Kc (sr2lnkreΛ L).G t X (sr2lnkreWm L nc) Wn
      (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (sr2lnkreFF L nc).wl.length
      (sr2lnkreHY L nc).length ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod
      ((sr2lnkreFT L nc).bs (sr2lnkreΛ L) t Kc ks).prod
      ((sr2lnkreFF L nc).bs (sr2lnkreΛ L) t Kc ks).prod ≤ M)
    (hDA : 7 + sr2lnkrexDep sr2lnkrtEdTvAE ≤ D)
    (hDV : 7 + sr2lnkrexDep (sr2lnkrtEdTvE (sr2lnkreHY L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc)
      (sr2lnkreFF L nc) (sr2lnkreΛ L) (sr2lnkrmM L.nb)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hd : dpt + 3 < lim.depth) :
    Meets lim Q iTT dpt [((2 * nT : ℕ) : ℤ), (0 : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ),
        ((0 : ℕ) : ℤ), (C : ℤ)]
      (sr2lnkrtEdCsM C 0 (sr2lnkrtEdTopBVals PB nW REC SIDE EX w P FR POOL LO numJ numR nPv B DW DL TT
        nWD np1) μ)
      (sr2lnkreTvTT1 (sr2lnkreHY L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkreFF L nc)
        (sr2lnkreΛ L) t Kc nT X (sr2lnkreWm L nc) ks)
      (sr2lnkreTvPost PB D TT (2 * nT)
        (fun r => (sr2lnkrtEdTvV (sr2lnkreHY L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkreFF L nc)
          (sr2lnkreΛ L) t Kc ks r : ℤ))
        (sr2lnkrtEdCsM C 0 (sr2lnkrtEdTopBVals PB nW REC SIDE EX w P FR POOL LO numJ numR nPv B DW DL TT
          nWD np1) μ)) := by
  have hH := sr2lnkre_TvH_cs hk hL nc om hη hX hdom (W := lim.word) (Sp := lim.space) (PB := PB) (D := D)
    (C := C) (P := P) (FR := FR) (M := M) (X := X) (Wn := Wn) (μ := μ) (nW := nW) (REC := REC)
    (SIDE := SIDE) (EX := EX) (w := w) (POOL := POOL) (LO := LO) (numJ := numJ) (numR := numR)
    (nPv := nPv) (B := B) (DW := DW) (DL := DL) (TT := TT) (nWD := nWD) (np1 := np1)
    ht hKc hnT hnF hnB hks hseg hsw MW hC (by omega) (by omega) PS FRS kS Kc0 hWn nX' hXA hZ
  have hl : (sr2lnkrtEdTopBVals PB nW REC SIDE EX w P FR POOL LO numJ numR nPv B DW DL TT nWD np1).length
      = 19 := by simp [sr2lnkrtEdTopBVals]
  have hout : ∀ a, (a < C ∨ C + 19 ≤ a) →
      sr2lnkrtEdCsM C 0 (sr2lnkrtEdTopBVals PB nW REC SIDE EX w P FR POOL LO numJ numR nPv B DW DL TT
        nWD np1) μ a = μ a := by
    intro a ha
    rw [sr2lnkrtEdTopB_rd, hl, if_neg (by omega)]
  have h := sr2lnkrtEdTv_fill (lim := lim) (P := Q) (dp := dpt) (p := iTT) (iS := iS) (iA := iA) (iV := iV)
    (iDiv := iDiv) (iPow := iPow) (iLog := iLog) (PB := PB) (D := D)
    (HY := sr2lnkreHY L nc) (FT := sr2lnkreFT L nc) (FA := sr2lnkreFA L nc) (FF := sr2lnkreFF L nc)
    (Λ := sr2lnkreΛ L) (mo := sr2lnkrmM L.nb) (C := C) (Pp := P) (t := t) (Kc := Kc) (FR := FR) (nT := nT)
    (nF := nF) (nB := nB) (ks := ks) (X := X) (wm := sr2lnkreWm L nc) (M := M) (TT := TT)
    hp hs hA hV hdiv hpow hlog (μ := sr2lnkrtEdCsM C 0 (sr2lnkrtEdTopBVals PB nW REC SIDE EX w P FR POOL LO
      numJ numR nPv B DW DL TT nWD np1) μ) hH hDA hDV hsp hd
    (by simp [sr2lnkrtEdTopB_rd, hl, sr2lnkrtEdTopBVals])
    (by simp [sr2lnkrtEdTopB_rd, hl, sr2lnkrtEdTopBVals]) (by omega) hTs (by omega)
    (fun k hk' => Or.inr (by omega)) (fun k hk' => by omega)
    (fun i hi => by have := hH.kS; omega)
  exact h
end HTT

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lnkra_ed_done`: the phases step of the assembly (`ModSr2LayNestedKindRamEdDn18c`)

Prefix `sr2lnkreDn18`. Agent EB.

* `sr2lnkreDn18_lo`: after the tag fill (`sr2lnkreTvPost`), the memory `μ2` agrees with the original `μ` below `EDG = PB`
  (`PB = EDG`, `C = EDG + D`, `C + 19 = TT`).
* `sr2lnkreDn18_phase`: from the run postcondition of `sr2lnkre_run_meets` (with `μ' a = μ2 a` below `EDG`) the
  `Sr2lnkrePost` of `sr2lnkre_assemble` (`hPh`), for `μ2` with `RT r μ2`.
* `sr2lnkreDn18_hPh`: packaging: `hPh` of `sr2lnkre_assemble` from a run `Meets` for every `μ2` satisfying the fill post.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkreDn18_lo {EDG D TT nT : ℕ} {tv : ℕ → ℤ} {nW REC SIDE EX w P FR POOL LO numJ numR nPv B DW DL nWD np1 : ℕ}
    {μ μ2 : ℕ → ℤ} {r : ℤ} (hTT : TT = EDG + D + 19)
    (h : sr2lnkreTvPost EDG D TT (2 * nT) tv
      (sr2lnkrtEdCsM (EDG + D) 0 (sr2lnkrtEdTopBVals EDG nW REC SIDE EX w P FR POOL LO numJ numR nPv B DW DL TT
        nWD np1) μ) r μ2) :
    ∀ a < EDG, μ2 a = μ a := by
  intro a ha
  obtain ⟨-, h2⟩ := h
  rw [h2 a (by omega) (by omega), sr2lnkrtEdTopB_rd, if_neg (by omega)]

/-- The phases postcondition from the run postcondition. -/
theorem sr2lnkreDn18_phase {cap nb EDG OUTC len : ℕ} {Loc : (ℕ → ℤ) → ℕ → ℕ → Prop} {μ μ2 : ℕ → ℤ}
    (hlo : ∀ a < EDG, μ2 a = μ a) {res : ℤ} {μ' : ℕ → ℤ}
    (h : ∃ CLS END m : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧ m ≤ cap ∧ CLS = EDG + 1 + 5 * m ∧
      END = CLS + 1 + len * (1 + nb) ∧ Loc μ' CLS END ∧ ∀ a, a < EDG → a ≠ OUTC → μ' a = μ2 a) :
    Sr2lnkrePost cap nb EDG OUTC len Loc μ res μ' := by
  obtain ⟨CLS, END, m, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨CLS, END, m, h1, h2, h3, h4, h5, h6, fun a ha hne => (h7 a ha hne).trans (hlo a ha)⟩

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
# `sr2lnkra_ed_done`: the shape of the total time (`ModSr2LayNestedKindRamEdDn8b`)

Prefix `sr2lnkre`. `sr2lnkreTot`: entry (+100) + layout (`sr2lnkrtEdTopAT`) + record/tag fill/phases
(`sr2lnkrtEdTopBT`) + phase A and tail (`sr2lnkrtEdTopPT`) at `cap = R·J·nT`. **`sr2lnkreTot_le`**:
`Tot ≤ 20000 (cap + 1)(log₂ cap + 1)(Tp + Tr + nb + 1) + TT1 + 30 Wn3 nB + 1000`.
**`sr2lnkreTot_mono`**: monotone in `R J nT`.
-/

namespace APSPResearch.Modular.SharedRows

/-- The total time of the entry. -/
def sr2lnkreTot (Wn3 nB TT1 Tp Tr nb R J nT : ℕ) : ℕ :=
  sr2lnkrtEdTopAT Wn3 nB (sr2lnkrtEdTopBT TT1 (sr2lnkrtEdTopPT R J nT Tp Tr (R * J * nT) nb)) + 100

theorem sr2lnkreTot_le (Wn3 nB TT1 Tp Tr nb R J nT : ℕ) (hnT : 1 ≤ nT) :
    sr2lnkreTot Wn3 nB TT1 Tp Tr nb R J nT ≤
      20000 * (R * J * nT + R + 1) * (Nat.log 2 (R * J * nT) + 1) * (Tp + Tr + nb + 1) + TT1 +
        30 * (Wn3 * nB) + 1000 := by
  unfold sr2lnkreTot sr2lnkrtEdTopAT sr2lnkrtEdTopBT sr2lnkrtEdTopPT sr2lnkrtEdPlRT
    sr2lnkrtEdPlJT sr2lnkrtEdPlDT sr2lnkrtEdPlXT sr2lnkrtEdTlT sr2lnkrtEdTlS
  have hRJ : R * J ≤ R * J * nT := Nat.le_mul_of_pos_right _ hnT
  have hLg : 1 ≤ Nat.log 2 (R * J * nT) + 1 := by omega
  generalize Nat.log 2 (R * J * nT) + 1 = Lg at hLg ⊢
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Tp + Tr + nb + 1 := ⟨_, rfl⟩
  rw [← hQ]
  have hQ1 : 1 ≤ Q := by omega
  have hLQ : 1 ≤ Lg * Q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hLQ' : Lg ≤ Lg * Q := Nat.le_mul_of_pos_right _ hQ1
  have hTpQ : Tp ≤ Q := by omega
  have hTrQ : Tr ≤ Q := by omega
  have hnbQ : nb ≤ Q := by omega
  have f1 : R * J * Tp ≤ (R * J * nT) * (Lg * Q) := by
    calc R * J * Tp ≤ (R * J * nT) * Q := Nat.mul_le_mul hRJ hTpQ
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left Q hLg)
  have f2 : R * J * nT * Tr ≤ (R * J * nT) * (Lg * Q) := by
    calc R * J * nT * Tr ≤ (R * J * nT) * Q := Nat.mul_le_mul_left _ hTrQ
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left Q hLg)
  have f3 : R * J * nT ≤ (R * J * nT) * (Lg * Q) := Nat.le_mul_of_pos_right _ hLQ
  have f4 : R * J ≤ (R * J * nT) * (Lg * Q) := hRJ.trans f3
  have f5 : R ≤ R * (Lg * Q) := Nat.le_mul_of_pos_right _ hLQ
  have f6 : (R * J * nT) * nb ≤ (R * J * nT) * (Lg * Q) :=
    Nat.mul_le_mul_left _ (hnbQ.trans (Nat.le_mul_of_pos_left Q hLg))
  have f7 : Lg ≤ Lg * Q := hLQ'
  have f8 : (R * J * nT) * Lg ≤ (R * J * nT) * (Lg * Q) := Nat.mul_le_mul_left _ hLQ'
  nlinarith [f1, f2, f3, f4, f5, f6, f7, f8, hLQ, Nat.zero_le (R * J * nT), Nat.zero_le (R * J * nT * Lg), Nat.zero_le R]

/-- The bound of `sr2lnkreTot_le`, as a function. -/
def sr2lnkreTB (Wn3 nB TT1 Tp Tr nb R J nT : ℕ) : ℕ :=
  20000 * (R * J * nT + R + 1) * (Nat.log 2 (R * J * nT) + 1) * (Tp + Tr + nb + 1) + TT1 +
    30 * (Wn3 * nB) + 1000

theorem sr2lnkreTB_mono {Wn3 nB TT1 TT1' Tp Tr nb R R' J J' nT nT' : ℕ} (hR : R ≤ R') (hJ : J ≤ J')
    (hT : nT ≤ nT') (hTT : TT1 ≤ TT1') :
    sr2lnkreTB Wn3 nB TT1 Tp Tr nb R J nT ≤ sr2lnkreTB Wn3 nB TT1' Tp Tr nb R' J' nT' := by
  unfold sr2lnkreTB
  have h1 : R * J * nT ≤ R' * J' * nT' := Nat.mul_le_mul (Nat.mul_le_mul hR hJ) hT
  have h2 : Nat.log 2 (R * J * nT) ≤ Nat.log 2 (R' * J' * nT') := Nat.log_mono_right h1
  have h3 : (R * J * nT + R + 1) * (Nat.log 2 (R * J * nT) + 1) ≤
      (R' * J' * nT' + R' + 1) * (Nat.log 2 (R' * J' * nT') + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h4 := Nat.mul_le_mul_right (Tp + Tr + nb + 1) (Nat.mul_le_mul_left 20000 h3)
  simp only [← mul_assoc] at h4
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h4 hTT) le_rfl) le_rfl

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
# `sr2lnkra_ed_done`: logarithms of the enumeration size (`ModSr2LayNestedKindRamEdDn8c`)

Prefix `sr2lnkre`. `sr2lnkre_log_cap`: `cap ≤ N^K` gives `log₂ cap ≤ 2 K log N`, hence
`log₂ cap + 1 ≤ (2K + 1) (log N + 1)`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkre_log_cap {cap N K : ℕ} (hN : 1 ≤ N) (hcap : cap ≤ N ^ K) :
    ((Nat.log 2 cap : ℕ) : ℝ) + 1 ≤ (2 * K + 1) * (Real.log (N : ℝ) + 1) := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNR
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  rcases Nat.eq_zero_or_pos cap with h0 | hpos
  · subst h0; simp
    have : (0 : ℝ) ≤ 2 * K * (Real.log N + 1) + Real.log N + 1 := by positivity
    nlinarith
  · have h1 : 2 ^ Nat.log 2 cap ≤ cap := Nat.pow_log_le_self 2 (by omega)
    have h2 : (2 : ℕ) ^ Nat.log 2 cap ≤ N ^ K := h1.trans hcap
    have h3 : (2 : ℝ) ^ Nat.log 2 cap ≤ (N : ℝ) ^ K := by exact_mod_cast h2
    have h4 : (Nat.log 2 cap : ℝ) * Real.log 2 ≤ K * Real.log N := by
      have := Real.log_le_log (by positivity) h3
      rwa [Real.log_pow, Real.log_pow] at this
    have h5 : ((Nat.log 2 cap : ℕ) : ℝ) ≤ 2 * K * Real.log N := by
      have hk0 : (0 : ℝ) ≤ (Nat.log 2 cap : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg hk0 (sub_nonneg.mpr hl2)]
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    nlinarith [mul_nonneg hK0 hlN]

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
# `sr2lnkra_ed_done`: the cost bound from the size bounds (`ModSr2LayNestedKindRamEdDn8d`)

Prefix `sr2lnkre`. **`sr2lnkreTB_pow`**: `sr2lnkreTB … ≤ sr2lcPow C (m + 1) N E` for
`C = 20000 (Ck + CR + 1) cq (2K + 1) + cc`, from
* `R J nT` bound: `R J nT ≤ Ck N^E`, `R ≤ CR N^E` (`E ≥ 0`), `R J nT ≤ N^K` (for the logarithm),
* the polylog time constants: `Tp + Tr + nb + 1 ≤ cq (log N + 1)^m`,
  `TT1 + 30 (Wn3 nB) + 1000 ≤ cc (log N + 1)^m N^E`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkreTB_pow {Wn3 nB TT1 Tp Tr nb R J nT K m : ℕ} {N : ℕ} (hN : 1 ≤ N) {E : ℚ} (hE : 0 ≤ E)
    {Ck CR cq cc : ℝ} (hCk : 0 ≤ Ck) (hCR : 0 ≤ CR) (hcq : 0 ≤ cq) (hcc : 0 ≤ cc)
    (hcap : ((R * J * nT : ℕ) : ℝ) ≤ Ck * (N : ℝ) ^ (E : ℝ))
    (hR : (R : ℝ) ≤ CR * (N : ℝ) ^ (E : ℝ)) (hK : R * J * nT ≤ N ^ K)
    (hQ : ((Tp + Tr + nb + 1 : ℕ) : ℝ) ≤ cq * (Real.log N + 1) ^ m)
    (hT : ((TT1 + 30 * (Wn3 * nB) + 1000 : ℕ) : ℝ) ≤ cc * (Real.log N + 1) ^ m * (N : ℝ) ^ (E : ℝ)) :
    (sr2lnkreTB Wn3 nB TT1 Tp Tr nb R J nT : ℝ) ≤
      sr2lcPow (20000 * (Ck + CR + 1) * cq * (2 * K + 1) + cc) (m + 1) N E := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNR
  set Lg := Real.log (N : ℝ) + 1 with hLg
  have hL1 : 1 ≤ Lg := by linarith
  set P := (N : ℝ) ^ (E : ℝ) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hNR (by exact_mod_cast hE)
  have hlog := sr2lnkre_log_cap hN hK
  have hLm : 1 ≤ Lg ^ m := one_le_pow₀ hL1
  have hLm1 : Lg ^ m ≤ Lg ^ (m + 1) := pow_le_pow_right₀ hL1 (Nat.le_succ _)
  have hA : ((R * J * nT + R + 1 : ℕ) : ℝ) ≤ (Ck + CR + 1) * P := by
    push_cast at hcap ⊢; nlinarith
  have hA0 : (0 : ℝ) ≤ ((R * J * nT + R + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ ((Tp + Tr + nb + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlog0 : (0 : ℝ) ≤ ((Nat.log 2 (R * J * nT) : ℕ) : ℝ) + 1 := by positivity
  unfold sr2lnkreTB sr2lcPow
  have hmain : (20000 : ℝ) * ((R * J * nT + R + 1 : ℕ) : ℝ) * (((Nat.log 2 (R * J * nT) : ℕ) : ℝ) + 1) *
      ((Tp + Tr + nb + 1 : ℕ) : ℝ) ≤
      20000 * (Ck + CR + 1) * cq * (2 * K + 1) * Lg ^ (m + 1) * P := by
    have h1 : ((R * J * nT + R + 1 : ℕ) : ℝ) * (((Nat.log 2 (R * J * nT) : ℕ) : ℝ) + 1) ≤
        ((Ck + CR + 1) * P) * ((2 * K + 1) * Lg) := mul_le_mul hA hlog hlog0 (by positivity)
    have h2 := mul_le_mul h1 hQ (by positivity) (by positivity)
    have hLm' : Lg ^ (m + 1) = Lg * Lg ^ m := by ring
    rw [hLm']
    nlinarith [h2]
  push_cast at hmain hT ⊢
  have hcc' : cc * Lg ^ m * P ≤ cc * Lg ^ (m + 1) * P :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLm1 hcc) (by linarith)
  nlinarith [hmain, hT, hcc']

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
# `sr2lnkra_ed_done`: the cost of the package (`ModSr2LayNestedKindRamEdDn11a`)

Prefix `sr2lnkre`. Exponent facts (`sr2lnkre_exps`), natural-number size bounds of `srExpSizeExact`,
the time function `sr2lnkreEdT` (Rb Jb nTb as upper bounds of the instance `numR numJ nT`) and
`sr2lnkre_cost_gen`: the `cost` field from polylog bounds on the helper times `Tp Tr TT1 Wn3`.
-/


namespace APSPResearch.Modular.SharedRows

open Finset

section Cost

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  {nc : ℕ}

theorem sr2lnkre_exps (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    {η : ℚ} (hη : 0 < η) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) :
    0 ≤ (S.st (es.map (srExchRate N))).R + η ∧
    0 ≤ (S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η ∧
    (S.st (es.map (srExchRate N))).R + η ≤ sr2lnkraE S L η N es ∧
    (S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η ≤ sr2lnkraE S L η N es ∧
    sr2lnkraE S L η N es ≤ 3 + sr2lnkwKeta L * η := by
  have hη0 : 0 ≤ η := hη.le
  obtain ⟨parent, tt, htt, hinv⟩ := hset _ hdom
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hKk0 : (0 : ℚ) ≤ sr2lnkwKk L := Nat.cast_nonneg _
  have hKq0 : (0 : ℚ) ≤ sr2lnkzKq L := Nat.cast_nonneg _
  have hKp0 : (0 : ℚ) ≤ sr2lnkwKg (sr2lnkwPr L) := Nat.cast_nonneg _
  have hKr0 : (0 : ℚ) ≤ sr2lnkwKr L := Nat.cast_nonneg _
  have hkη : (sr2lnkwKeta L : ℚ) = sr2lnkzKq L + sr2lnkwKk L + sr2lnkwKg (sr2lnkwPr L) + 9 +
      sr2lnkwKr L := by
    unfold sr2lnkwKeta; push_cast; ring
  have hkη' : (sr2lnkwKeta L : ℚ) * η = sr2lnkzKq L * η + sr2lnkwKk L * η +
      sr2lnkwKg (sr2lnkwPr L) * η + 9 * η + sr2lnkwKr L * η := by rw [hkη]; ring
  have hq1 : (0 : ℚ) ≤ sr2lnkzKq L * η := mul_nonneg hKq0 hη0
  have hq2 : (0 : ℚ) ≤ sr2lnkwKk L * η := mul_nonneg hKk0 hη0
  have hq3 : (0 : ℚ) ≤ sr2lnkwKg (sr2lnkwPr L) * η := mul_nonneg hKp0 hη0
  have hq4 : (0 : ℚ) ≤ sr2lnkwKr L * η := mul_nonneg hKr0 hη0
  have hFd : sr2fsF (S.st (es.map (srExchRate N))) = (S.st (es.map (srExchRate N))).R +
      (S.st (es.map (srExchRate N))).A + (S.st (es.map (srExchRate N))).B := rfl
  have hF3 := hF _ hdom
  have i1 := hinv.G_nonneg
  have i2 := hinv.G_lt
  have i3 := hinv.dk
  have i4 := hinv.k_pos
  have i5 := hinv.d_pos
  have i6 := hinv.w_lt
  have i7 := hinv.A_gt
  have i8 := hinv.B_gt
  have i9 := hinv.RG
  have i10 := hinv.X_nonneg
  unfold sr2lnkraE
  rw [hFd] at hF3 ⊢
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem sr2lnkre_size_nat {N : ℕ} (hN : 1 ≤ N) {r : ℚ} (hr : 0 ≤ r) :
    srExpSizeExact N r ≤ N ^ ⌈r⌉₊ := by
  have h := (sr2lnkw_size hN hr).2
  have h2 := sr2lnkre_rpow_le_nat hN hr
  exact_mod_cast h.trans h2

theorem sr2lnkre_size_nat_le {N : ℕ} (hN : 1 ≤ N) {r : ℚ} (hr : 0 ≤ r) {a : ℕ} (ha : ⌈r⌉₊ ≤ a) :
    srExpSizeExact N r ≤ N ^ a :=
  (sr2lnkre_size_nat hN hr).trans (Nat.pow_le_pow_right hN ha)

theorem sr2lnkre_nTag_pos (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ) (t : ℕ) :
    1 ≤ (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).nTag t := by
  rw [sr2lnkw_nTag_eq]; exact Nat.one_le_two_pow

end Cost

/-- **The time function** of the package: `sr2lnkreTB` at the upper bounds `Rb Jb nTb` of
`numR numJ nT`. -/
noncomputable def sr2lnkreEdT (S : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)
    (Wn3 nB TT1 Tp Tr nb : ℕ) : ℕ :=
  sr2lnkreTB Wn3 nB TT1 Tp Tr nb
    (srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η))
    (srExpSizeExact N ((S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η))
    ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).nTag
      (sr2lnksT L nc η N es))

section Cost2

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  {nc : ℕ}

/-- **The `cost` field from polylog bounds on the helper times.** `hQ`: `Tp + Tr + nb + 1` is polylog;
`hT`: `TT1 + 30 Wn3 nB + 1000 ≤ cc (log N + 1)^m N^E`. -/
theorem sr2lnkre_cost_gen (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc)
    (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η)
    (Wn3 nB TT1 Tp Tr : ℕ → List ℕ → ℕ) (nb : ℕ) (N1' m : ℕ) (cq cc : ℝ) (hcq : 0 ≤ cq)
    (hcc : 0 ≤ cc)
    (hQ : ∀ (N : ℕ) (es : List ℕ), N1' ≤ N → S.dom (es.map (srExchRate N)) →
      ((Tp N es + Tr N es + nb + 1 : ℕ) : ℝ) ≤ cq * (Real.log N + 1) ^ m)
    (hT : ∀ (N : ℕ) (es : List ℕ), N1' ≤ N → S.dom (es.map (srExchRate N)) →
      ((TT1 N es + 30 * (Wn3 N es * nB N es) + 1000 : ℕ) : ℝ) ≤
        cc * (Real.log N + 1) ^ m * (N : ℝ) ^ ((sr2lnkraE S L η N es : ℚ) : ℝ)) :
    ∃ (N1 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧
      ∀ (N : ℕ) (es : List ℕ), N1 ≤ N → S.dom (es.map (srExchRate N)) →
        ((sr2lnkreEdT S L hk hL nc om η N es (Wn3 N es) (nB N es) (TT1 N es) (Tp N es) (Tr N es) nb : ℕ) : ℝ) ≤
          sr2lcPow C K N (sr2lnkraE S L η N es) := by
  have hCk := sr2lnkwCk_nonneg L nc η
  set a1 : ℕ := ⌈(3 + sr2lnkwKeta L * η : ℚ)⌉₊ with ha1
  set Kn : ℕ := a1 + a1 + 2 * sr2lnkvKt L η * sr2lnkwC L nc with hKn
  refine ⟨max N1' (2 ^ (sr2lnkK L * sr2lnkBp L nc)), 20000 * (sr2lnkwCk L nc η + sr2lnkwCk L nc η + 1) * cq *
    (2 * (Kn : ℝ) + 1) + cc, m + 1, by positivity, ?_⟩
  intro N es hN hdom
  have hN1' : N1' ≤ N := le_trans (le_max_left _ _) hN
  have hNB : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hNB
  obtain ⟨e1, e2, e3, e4, e5⟩ := sr2lnkre_exps hset hF hη hdom
  have hcap := sr2lnkre_cap_pow hk hL hset hnc om hη hNB hdom
  have hnT1 := sr2lnkre_nTag_pos hk hL nc om η N es (sr2lnksT L nc η N es)
  have hJ1 := srExpSizeExact_pos N ((S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η)
  have hR1 := srExpSizeExact_pos N ((S.st (es.map (srExchRate N))).R + η)
  have hdims := (sr2lnkre_dims_nat hk hL hnc om hη.le hNB hdom).1
  have hRa : srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η) ≤ N ^ a1 :=
    sr2lnkre_size_nat_le hN1 e1 (Nat.ceil_mono (e3.trans e5))
  have hJa : srExpSizeExact N ((S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η) ≤ N ^ a1 :=
    sr2lnkre_size_nat_le hN1 e2 (Nat.ceil_mono (e4.trans e5))
  have hK : srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η) *
      srExpSizeExact N ((S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η) *
      (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).nTag
        (sr2lnksT L nc η N es) ≤ N ^ Kn := by
    rw [hKn, pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul hRa hJa) (by simpa [mul_assoc] using hdims)
  have hcap' : (((srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η)) *
        (srExpSizeExact N ((S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η)) *
        (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).nTag
          (sr2lnksT L nc η N es) : ℕ) : ℝ) ≤
      sr2lnkwCk L nc η * (N : ℝ) ^ ((sr2lnkraE S L η N es : ℚ) : ℝ) := by
    have := hcap
    unfold sr2lcPow at this
    rw [pow_zero, mul_one] at this
    exact this
  have hRle : srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η) ≤
      srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η) *
      srExpSizeExact N ((S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η) *
      (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).nTag
        (sr2lnksT L nc η N es) :=
    calc _ = _ * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hJ1) hnT1
  have hR' : ((srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η) : ℕ) : ℝ) ≤
      sr2lnkwCk L nc η * (N : ℝ) ^ ((sr2lnkraE S L η N es : ℚ) : ℝ) :=
    le_trans (by exact_mod_cast hRle) hcap'
  have hE0 : (0 : ℚ) ≤ sr2lnkraE S L η N es := le_trans e1 e3
  have := sr2lnkreTB_pow (Wn3 := Wn3 N es) (nB := nB N es) (TT1 := TT1 N es) (Tp := Tp N es)
    (Tr := Tr N es) (nb := nb) hN1 hE0 hCk hCk hcq hcc hcap' hR' hK (hQ N es hN1' hdom) (hT N es hN1' hdom)
  exact this

end Cost2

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
# `sr2lnkra_ed_done`: `nTag + 1 ≤ (Ck + 1) N^E` (`ModSr2LayNestedKindRamEdDn11l`)

Prefix `sr2lnkre`. Absorbs the factor `nT + 1` of the tag-fill time bound (Dn10a `sr2lnkre_TT1_le`) into `N^E`.
-/

namespace APSPResearch.Modular.SharedRows

section NT

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  {nc : ℕ}

theorem sr2lnkre_nTag_pow (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc)
    (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η) {N : ℕ}
    (hNB : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    ((((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).nTag
        (sr2lnksT L nc η N es) + 1 : ℕ) : ℝ)) ≤
      (sr2lnkwCk L nc η + 1) * (N : ℝ) ^ ((sr2lnkraE S L η N es : ℚ) : ℝ) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := sr2lnkre_exps hset hF hη hdom
  have hcap := sr2lnkre_cap_pow hk hL hset hnc om hη hNB hdom
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hNB
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hE0 : (0 : ℚ) ≤ sr2lnkraE S L η N es := le_trans e1 e3
  have hP1 : (1 : ℝ) ≤ (N : ℝ) ^ ((sr2lnkraE S L η N es : ℚ) : ℝ) :=
    Real.one_le_rpow hNR (by exact_mod_cast hE0)
  have hJ1 := srExpSizeExact_pos N ((S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η)
  have hR1 := srExpSizeExact_pos N ((S.st (es.map (srExchRate N))).R + η)
  have hle : (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).nTag
        (sr2lnksT L nc η N es) ≤
      srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η) *
        srExpSizeExact N ((S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η) *
        (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).nTag
          (sr2lnksT L nc η N es) :=
    calc _ = 1 * 1 * _ := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hR1 hJ1) le_rfl
  have h2 : (((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).nTag
        (sr2lnksT L nc η N es) : ℕ) : ℝ) ≤
      sr2lnkwCk L nc η * (N : ℝ) ^ ((sr2lnkraE S L η N es : ℚ) : ℝ) := by
    have := hcap
    unfold sr2lcPow at this
    rw [pow_zero, mul_one] at this
    exact le_trans (by exact_mod_cast hle) this
  push_cast
  nlinarith

end NT

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lnkra_ed_done`: the param cells read by the entry (`ModSr2LayNestedKindRamEdDn11i`)

Prefix `sr2lnkre`. From `Seg μ P (sr2lnkraPar L nc η nX ssX N es)`: `μ (P + 3) = PA`,
`μ (P + (M + 9)) = nTag`, `μ (P + (M + 11)) = nFam`, `μ (P + (M + 14)) = nBlk`, `M = sr2lnkrmM L.nb`;
and `M + 15 ≤ np`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Cells

variable {Sp : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK Sp L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
  (hX : Sr2lnkrbXOk L.nb nX ssX) {N : ℕ} {es : List ℕ} (hdom : Sp.dom (es.map (srExchRate N)))

include hη hX hdom

theorem sr2lnkre_cells {P : ℕ} {ν : ℕ → ℤ}
    (hseg : Seg ν P (sr2lnkraPar L nc η nX ssX N es)) :
    ν (P + 3) = (((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) : ℕ) : ℤ) ∧
    ν (P + (sr2lnkrmM L.nb + 9)) =
      (((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) : ℕ) : ℤ) ∧
    ν (P + (sr2lnkrmM L.nb + 11)) =
      (((sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es) : ℕ) : ℤ) ∧
    ν (P + (sr2lnkrmM L.nb + 14)) =
      (((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) : ℕ) : ℤ) := by
  have V := sr2lnkrfPB_vals hk hL nc om hη hX hdom
  have hl : ∀ i, i < sr2lnkrmNp L.nb nX → i < (sr2lnkrfPar L nc η nX ssX N es).length := fun i hi => by
    rw [sr2lnkrfPar_length]; exact hi
  have hp : ∀ i, i ≤ sr2lnkrmM L.nb + 14 → i < sr2lnkrmNp L.nb nX := fun i hi => by
    unfold sr2lnkrmNp sr2lnkrmX sr2lnkrmM at *; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sr2lnkrf_seg_get hseg (hl 3 (hp 3 (by omega)))]; exact V.pa
  · rw [sr2lnkrf_seg_get hseg (hl (sr2lnkrmM L.nb + 9) (hp _ (by omega)))]; exact V.ntag
  · rw [sr2lnkrf_seg_get hseg (hl (sr2lnkrmM L.nb + 11) (hp _ (by omega)))]; exact V.nfam
  · rw [sr2lnkrf_seg_get hseg (hl (sr2lnkrmM L.nb + 14) (hp _ (by omega)))]; exact V.nblk

end Cells

theorem sr2lnkre_np_ge (nb nX : ℕ) : sr2lnkrmM nb + 15 ≤ sr2lnkrmNp nb nX := by
  unfold sr2lnkrmNp sr2lnkrmX sr2lnkrmM; omega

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
# `sr2lnkra_ed_done`: small facts for `hPh` (`ModSr2LayNestedKindRamEdDn18p`)

Prefix `sr2lnkreDn18`. Agent EB4. The filled memory `sr2lnkreDn18Mu0` (record cells, below-record cells) and the CSR facts
(`lOff` bounded by the space, `L_OFF` block below `OUTC`, `Nonempty` iff offsets differ).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The memory after the context record and the tag table are stored. -/
def sr2lnkreDn18Mu0 (C TT n : ℕ) (vals : List ℤ) (tv : ℕ → ℤ) (μ : ℕ → ℤ) : ℕ → ℤ :=
  sr2lnkreFillMem TT n tv (sr2lnkrtEdCsM C 0 vals μ)

theorem sr2lnkreDn18Mu0_rec {C TT n : ℕ} {vals : List ℤ} {tv : ℕ → ℤ} {μ : ℕ → ℤ}
    (hl : vals.length = 19) (hCT : C + 19 ≤ TT) {k : ℕ} (hk : k < 19) :
    sr2lnkreDn18Mu0 C TT n vals tv μ (C + k) = vals.getD k 0 := by
  unfold sr2lnkreDn18Mu0
  rw [sr2lnkreFillMem_out (by omega), sr2lnkrtEdTopB_rd, hl, if_pos (by omega)]
  simp

theorem sr2lnkreDn18Mu0_below {C TT n : ℕ} {vals : List ℤ} {tv : ℕ → ℤ} {μ : ℕ → ℤ}
    (hCT : C ≤ TT) {a : ℕ} (ha : a < C) :
    sr2lnkreDn18Mu0 C TT n vals tv μ a = μ a := by
  unfold sr2lnkreDn18Mu0
  rw [sr2lnkreFillMem_out (by omega), sr2lnkrtEdTopB_rd, if_neg (by omega)]

theorem sr2lnkreDn18Mu0_above {C TT n : ℕ} {vals : List ℤ} {tv : ℕ → ℤ} {μ : ℕ → ℤ}
    (hl : vals.length = 19) (hCT : C + 19 ≤ TT) {a : ℕ} (ha : TT + n ≤ a) :
    sr2lnkreDn18Mu0 C TT n vals tv μ a = μ a := by
  unfold sr2lnkreDn18Mu0
  rw [sr2lnkreFillMem_out (by omega), sr2lnkrtEdTopB_rd, hl, if_neg (by omega)]

/-- The CSR offsets are monotone up to `numR * numJ`. -/
theorem sr2lnkreDn18_lOff_mono {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) : ∀ idx ≤ numR * numJ, csr.lOff idx ≤ csr.lOff (numR * numJ) := by
  have hmono' : ∀ d idx, idx + d ≤ numR * numJ → csr.lOff idx ≤ csr.lOff (idx + d) := by
    intro d
    induction d with
    | zero => intro idx _; simp
    | succ d ih =>
      intro idx h
      exact (ih idx (by omega)).trans (csr.hlOff_mono (idx + d) (by omega))
  intro idx hidx
  have := hmono' (numR * numJ - idx) idx (by omega)
  rwa [show idx + (numR * numJ - idx) = numR * numJ by omega] at this

/-- The CSR offsets are bounded by the space (the sentinel). -/
theorem sr2lnkreDn18_lOff_le {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {lim : Limits} {SC : ℕ} (hroom : Sr2Room csr lim SC) :
    ∀ idx ≤ numR * numJ, csr.lOff idx ≤ lim.space := by
  intro idx hidx
  have := hroom.sentinel
  have h2 := sr2lnkreDn18_lOff_mono csr idx hidx
  have : 0 < 2 ^ (w + 1) := Nat.two_pow_pos _
  omega

/-- `L v j` is nonempty iff the offsets differ. -/
theorem sr2lnkreDn18_hne {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {lim : Limits} {SC : ℕ} (hroom : Sr2Room csr lim SC) :
    ∀ v (hv : v < numR) j (hj : j < numJ),
      (inst.L ⟨v, hv⟩ ⟨j, hj⟩).Nonempty ↔ csr.lOff (v * numJ + j) < csr.lOff (v * numJ + j + 1) := by
  intro v hv j hj
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨p, h1, h2, -⟩ := (csr.hl_mem_iff ⟨v, hv⟩ ⟨j, hj⟩ l).1 hl
    simp only at h1 h2
    omega
  · intro hlt
    have hidx : v * numJ + j + 1 ≤ numR * numJ := by
      have : v * numJ + j < numR * numJ := by
        calc v * numJ + j < v * numJ + numJ := by omega
          _ = (v + 1) * numJ := by ring
          _ ≤ numR * numJ := Nat.mul_le_mul_right _ hv
      omega
    have hp : csr.lOff (v * numJ + j) < csr.lOff (numR * numJ) :=
      lt_of_lt_of_le hlt (sr2lnkreDn18_lOff_mono csr _ hidx)
    obtain ⟨h0, h1⟩ := hroom.lrange _ hp
    refine ⟨((μ (csr.L_VAL + csr.lOff (v * numJ + j))).toNat : ZMod (2 ^ w)), ?_⟩
    refine (csr.hl_mem_iff ⟨v, hv⟩ ⟨j, hj⟩ _).2 ⟨csr.lOff (v * numJ + j), le_rfl, hlt, ?_⟩
    have hlt2 : (μ (csr.L_VAL + csr.lOff (v * numJ + j))).toNat < 2 ^ w := by
      have : ((μ (csr.L_VAL + csr.lOff (v * numJ + j))).toNat : ℤ) < 2 ^ w := by
        rw [Int.toNat_of_nonneg h0]; exact h1
      exact_mod_cast this
    rw [ZMod.val_natCast_of_lt hlt2]
    exact (Int.toNat_of_nonneg h0).symm

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: a column stage at the layout (`ModSr2LayNestedKindRamTuInC`)

Prefix `sr2lnkrtTuInC`. **`sr2lnkrtTuInC_meets`**: `sr2lnkrtTuPtM_meets` instantiated at the common header
(`sr2lnkrtTuHvL h 0 0 0`), for ANY output table `A` (`Cx Ck Cb Cl Ck1`) and ANY column body (`hcol` =
`sr2lnkrtTuPtS_x / _l / _k / _b / _k1` supplied by the assembly); header slots `sREP sEDGE sPOOL`; the frame from
the context.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The stage expression of a column stage. -/
def sr2lnkrtTuInCE (h : Sr2lnkrtTuHv) (body : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL h 0 0 0).length (sr2lnkrtTuPtE (3 + sr2lnkrtTuSlREP)
    (3 + sr2lnkrtTuSlEDGE) (3 + sr2lnkrtTuSlPOOL) (3 + (sr2lnkrtTuHvL h 0 0 0).length) body)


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
# Nested kind RAM, wTups chain A: the `MKX` fill stage (`ModSr2LayNestedKindRamTuChAMk`)

Prefix `sr2lnkrtTuChAMk`. `MKX[κ * nI + g] = tagIx (mkT κ g)`: a header-reading stage (`sr2lnkrtTuKPm_meets`)
whose body, at the environment `[H, PB, i] ++ hv`, is `lett (i / nI) (lett (i - nI * κ) tix)` using one long division (levels `38 = κ`, `39 = j`).
**`sr2lnkrtTuChAMkx_meets`**: table `A = h.MKX`, `n = nMK`, value `tagIx t (mk κ j)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexE

/-- The body of the `MKX` stage at the environment `[H, PB, i] ++ hv`, `hv.length = L`. -/
def sr2lnkrtTuChAMkxB (FT FF FI : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (L : ℕ) : Sr2lnkrexE :=
  .lett (sr2lnkrexmLdiv (3 + L) (.v 2) (.v (3 + sr2lnkrtTuSlnI)))
    (.lett (.sub (.v 2) (.mul (.v (3 + sr2lnkrtTuSlnI)) (.v (3 + L))))
      (sr2lnkretxE FT FF FI Λ (3 + L + 2) (3 + L) (3 + L + 1)))

/-- Time per cell. Both division inputs are at most `X` whenever a cell is visited. -/
def sr2lnkrtTuChAMkxT (X Ttix : ℕ) : ℕ := sr2lnkrexmLdT X X + 500 + Ttix


/-- A header slot at the header-prefixed environment. -/
theorem sr2lnkrtTuChAMk_lv {K H PB i : ℕ} {hv : List ℕ} (hlen : hv.length = K) (xs : List ℕ)
    {s : ℕ} (hs : s < K) :
    3 + s < ([H, PB, i] ++ hv ++ xs).length ∧ ([H, PB, i] ++ hv ++ xs).getD (3 + s) 0 = hv.getD s 0 := by
  refine ⟨by simp [hlen]; omega, ?_⟩
  rw [sr2lnkrexm_getD_left xs (by simp [hlen]; omega)]
  have := sr2lnkrexm_getD_app [H, PB, i] hv s
  simpa using this

/-- **The radix data at a header-prefixed environment** `[H, PB, i] ++ hv ++ xs`. -/
theorem sr2lnkrtTuChAMk_rexrH {Λ : Sr2lnkrexrL} {W : ℤ} {S PB D A n H K : ℕ} {hvf : ℕ → ℕ}
    {μ ν : ℕ → ℤ} {P t Kc : ℕ} {ks : ℕ → ℕ} {FR nT nF nB Dm : ℕ} {dg : ℕ → ℕ}
    {sP st sK sFR snT snF snB : ℕ}
    (Fm : Sr2lnkrtTuFrame Λ W S PB D A n H K hvf μ P t Kc ks FR nT nF nB Dm dg
      sP st sK sFR snT snF snB)
    (hk : ∀ x, sr2lnkrtTuXzO PB D x → (x < H ∨ H + K ≤ x) → (x < A ∨ A + n ≤ x) → ν x = μ x)
    {hv : List ℕ} (hhv : ∀ s < K, hv.getD s 0 = hvf s) (hlen : hv.length = K) (i : ℕ) (xs : List ℕ) :
    Sr2lnkrexrH Λ W S PB D ν ([H, PB, i] ++ hv ++ xs) P t Kc ks := by
  have R' := Fm.R.xfer hk Fm.keepR
  have lv : ∀ s < K, Sr2lnkrtTuLvl ([H, PB, i] ++ hv ++ xs) (3 + s) (hvf s) := by
    intro s hs
    obtain ⟨h1, h2⟩ := sr2lnkrtTuChAMk_lv (H := H) (PB := PB) (i := i) hlen xs hs
    exact ⟨h1, by rw [h2, hhv s hs]⟩
  have hP := lv sP Fm.sPK; have ht := lv st Fm.stK; have hK := lv sK Fm.sKK
  rw [Fm.hP] at hP; rw [Fm.ht] at ht; rw [Fm.hK] at hK
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, R'.hks, R'.kS, R'.kB, R'.Kc0, R'.ksle, R'.SW⟩
  · rw [Fm.lP]; exact hP.1
  · rw [Fm.lt]; exact ht.1
  · rw [Fm.lK]; exact hK.1
  · rw [Fm.lP]; exact hP.2
  · rw [Fm.lt]; exact ht.2
  · rw [Fm.lK]; exact hK.2


set_option maxHeartbeats 4000000 in
/-- **The `MKX` stage.** -/
theorem sr2lnkrtTuChAMkx_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 μ : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    (hx : Sr2lnkrtTuExt PB D B0 E μ0 μ)
    {H : ℕ} (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ h.MKX ∧ h.MKX + h.nF * h.nI ≤ E)
    (hHA : H + sr2lnkrtTuLayK ≤ h.MKX ∨ h.MKX + h.nF * h.nI ≤ H)
    {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) {FT FF FI : Sr2lnkrexrF} {wm X : ℕ}
    (HF : Sr2lnkretxH Y FT FF FI Λ ks wm) (hKc : h.Kc = Γ.Kc)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h 0 0 0).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog
      (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL h 0 0 0).length
        (sr2lnkrtTuChAMkxB FT FF FI Λ (sr2lnkrtTuHvL h 0 0 0).length))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL h 0 0 0).length
        (sr2lnkrtTuChAMkxB FT FF FI Λ (sr2lnkrtTuHvL h 0 0 0).length)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h 0 0 0 s : ℕ) : ℤ) ≤ lim.word)
    (hI : 1 ≤ h.nI) (hXn : h.nF * h.nI ≤ X) (hXW : ((16 * (X + h.nI + 2) : ℕ) : ℤ) ≤ lim.word)
    (hW : ((16 * sr2lnkretxM (h.t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G h.t FT.wl.length FF.wl.length
      FI.wl.length wm (sr2lnkretxBT Y h.t).prod (sr2lnkretxBF Y h.t).prod (sr2lnkretxBI Y h.t).prod X :
        ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d (sr2lake3sStArgs h.MKX (h.nF * h.nI) H PB (sr2lnkrtTuHvL h 0 0 0)) μ
      (sr2lnkrtTuKT (sr2lnkrtTuHvL h 0 0 0).length (h.nF * h.nI)
        (sr2lnkrtTuChAMkxT X (sr2lnkretxT (h.t * Λ.G * Γ.Kc * 2) FT.wl.length FF.wl.length
          FI.wl.length wm (sr2lnkretxBF Y h.t).prod (sr2lnkretxBI Y h.t).prod X) +
          80 * (sr2lnkrtTuHvL h 0 0 0).length))
      (sr2lnkrtTuKPost PB D h.MKX (h.nF * h.nI) H (sr2lnkrtTuHvL h 0 0 0)
        (fun i => Y.tagIx h.t (sr2lnktMk Y h.t (i / h.nI) (i % h.nI))) μ) := by
  have hg := fun s (hs : s < sr2lnkrtTuLayK) => sr2lnkrtTuHvL_getD h 0 0 0 s hs
  have hlen := sr2lnkrtTuHvL_len h 0 0 0
  have Fm : Sr2lnkrtTuFrame Λ lim.word lim.space PB D h.MKX (h.nF * h.nI) H
      (sr2lnkrtTuHvL h 0 0 0).length (fun s => (sr2lnkrtTuHvL h 0 0 0).getD s 0) μ h.P h.t h.Kc ks
      h.FR h.nTg h.nF h.nB Dm dg sr2lnkrtTuSlP sr2lnkrtTuSlt sr2lnkrtTuSlK sr2lnkrtTuSlFR
      sr2lnkrtTuSlnT sr2lnkrtTuSlnF sr2lnkrtTuSlnB := by
    rw [hlen, sr2lnkrtTuHvL_fun]; exact C.frame hx hAr hH 0 0 0
  refine sr2lnkrtTuKPm_meets hp hfp hq hdiv hpow hlog _ (Or.inl (by have := C.EPB; omega))
    (by have := C.EPB; omega) hD hsp hsw hd (by rw [hlen]; have := C.BE; have := C.EPB; omega)
    (by rw [hlen]; exact hHA) (fun s hs => by rw [hlen] at hs; rw [hg s hs]; exact hvW s hs) ?_
  intro i hi ν hν
  have hPW : ∀ y ≤ lim.space, (y : ℤ) ≤ lim.word := fun y hy => le_trans (by exact_mod_cast hy) hsw
  have hkν : ∀ x, sr2lnkrtTuXzO PB D x → (x < H ∨ H + (sr2lnkrtTuHvL h 0 0 0).length ≤ x) →
      (x < h.MKX ∨ h.MKX + h.nF * h.nI ≤ x) → ν x = μ x := fun x h1 h2 h3 =>
    hν.2.2 x h1 h2 (by omega)
  have Hr := fun xs => sr2lnkrtTuChAMk_rexrH Fm hkν (hv := sr2lnkrtTuHvL h 0 0 0)
    (fun s hs => rfl) hlen i xs
  have hiX : i ≤ X := by
    have : i < h.nF * h.nI := hi
    omega
  have hiW : (i : ℤ) ≤ lim.word := by
    have := hXW; push_cast at this ⊢; omega
  have hnIW : (h.nI : ℤ) ≤ lim.word := by
    have := hXW; push_cast at this ⊢; omega
  have lI : ∀ xs : List ℕ, ([H, PB, i] ++ sr2lnkrtTuHvL h 0 0 0 ++ xs).getD (3 + sr2lnkrtTuSlnI) 0 = h.nI ∧
      3 + sr2lnkrtTuSlnI < ([H, PB, i] ++ sr2lnkrtTuHvL h 0 0 0 ++ xs).length := by
    intro xs
    obtain ⟨h1, h2⟩ := sr2lnkrtTuChAMk_lv (H := H) (PB := PB) (i := i) hlen xs
      (s := sr2lnkrtTuSlnI) (by decide)
    refine ⟨by rw [h2, hg _ (by decide)]; rfl, h1⟩
  have vI : ∀ xs : List ℕ, Sr2lnkrexG lim.word lim.space PB D ν (.v (3 + sr2lnkrtTuSlnI))
      ([H, PB, i] ++ sr2lnkrtTuHvL h 0 0 0 ++ xs) h.nI 15 := fun xs =>
    Sr2lnkrexG.vat (lI xs).2 (lI xs).1 hnIW
  have vi : ∀ xs : List ℕ, Sr2lnkrexG lim.word lim.space PB D ν (.v 2)
      ([H, PB, i] ++ sr2lnkrtTuHvL h 0 0 0 ++ xs) i 15 := fun xs =>
    Sr2lnkrexG.vat (by simp) (by simp) hiW
  set hv := sr2lnkrtTuHvL h 0 0 0 with hhv
  have el : ([H, PB, i] ++ hv).length = 3 + hv.length := by simp; omega
  have hnIX : h.nI ≤ X := by
    have hp : 0 < h.nF * h.nI := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
    exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right hp)).trans hXn
  have gdiv : Sr2lnkrexG lim.word lim.space PB D ν
      (sr2lnkrexmLdiv (3 + hv.length) (.v 2) (.v (3 + sr2lnkrtTuSlnI)))
      ([H, PB, i] ++ hv) (i / h.nI) (15 + 15 + sr2lnkrexmLdT i h.nI) := by
    refine Sr2lnkrexG.ldiv el ?_ (vI [i]) hI ?_
    · simpa using vi []
    · have hw := hXW; push_cast at hw ⊢; omega
  have gq : Sr2lnkrexG lim.word lim.space PB D ν (.v (3 + hv.length))
      ([H, PB, i] ++ hv ++ [i / h.nI]) (i / h.nI) 15 := by
    refine Sr2lnkrexG.vat (by simp; omega) ?_ ?_
    · rw [← el]
      simp
    · exact le_trans (by exact_mod_cast Nat.div_le_self i h.nI) hiW
  have gm := Sr2lnkrexG.mul (vI [i / h.nI]) gq
    (le_trans (by exact_mod_cast Nat.mul_div_le i h.nI) hiW)
  have gmd := Sr2lnkrexG.sub (vi [i / h.nI]) gm
  rw [← Nat.mod_eq_sub_mul_div] at gmd
  have Ht := Hr [i / h.nI, i % h.nI]
  have Ht' : Sr2lnkrexrH Λ lim.word lim.space PB D ν ([H, PB, i] ++ hv ++ [i / h.nI, i % h.nI])
      h.P h.t Γ.Kc ks := by rw [← hKc]; exact Ht
  have e1 : ([H, PB, i] ++ hv ++ [i / h.nI, i % h.nI]).getD (3 + hv.length) 0 = i / h.nI := by
    have := sr2lnkrexm_getD_app ([H, PB, i] ++ hv) [i / h.nI, i % h.nI] 0
    rw [el] at this; simpa using this
  have e2 : ([H, PB, i] ++ hv ++ [i / h.nI, i % h.nI]).getD (3 + hv.length + 1) 0 = i % h.nI := by
    have := sr2lnkrexm_getD_app ([H, PB, i] ++ hv) [i / h.nI, i % h.nI] 1
    rw [el] at this; simpa using this
  have gt := Sr2lnkrexG.tix (Y := Y) hZ HF Ht' (env := [H, PB, i] ++ hv ++ [i / h.nI, i % h.nI])
    (ℓ := 3 + hv.length + 2) (lκ := 3 + hv.length) (lj := 3 + hv.length + 1)
    (by simp [hlen]; omega) (by simp [hlen]) (by simp [hlen]) e1 e2
    (κ := i / h.nI) (j := i % h.nI) (X := X)
    (by have := Nat.div_le_self i h.nI; omega) (by have := Nat.mod_le i h.nI; omega) hW
  have gin := Sr2lnkrexG.lett gmd gt
  have gall := Sr2lnkrexG.lett gdiv (by simpa [List.append_assoc] using gin)
  have htDiv := sr2lnkrexm_ldT_mono hiX hnIX
  refine (show Sr2lnkrexG lim.word lim.space PB D ν (sr2lnkrtTuChAMkxB FT FF FI Λ hv.length)
    ([H, PB, i] ++ hv) _ _ from gall).mono ?_
  unfold sr2lnkrtTuChAMkxT
  omega


/-! ## The `MKT` stage: `MKT[i] = lamOf (MKX[i])` -/

/-- The body of the `MKT` stage: `lamOf (MKX[i])` (the tag word of the tag index). -/
def sr2lnkrtTuChAMktB (FT FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (L : ℕ) : Sr2lnkrexE :=
  .lett (.ld (.add (.v (3 + sr2lnkrtTuSlMKX)) (.v 2))) (sr2lnkrtEdTtLE FT FA Λ (3 + L + 1) (3 + L))

section Mkt

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) (t : ℕ)

/-- The tag table value is `lamOf`. -/
theorem sr2lnkrtTuChAMk_lamEq {FT FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {Kc : ℕ} {ks : ℕ → ℕ}
    (hbA : FA.bs Λ t Kc ks = sr2lnkrtEdStBA (Γ := Γ) t)
    (hbT : FT.bs Λ t Kc ks = sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Y.rT) (x : ℕ) :
    sr2lnkrtEdTtL FT FA Λ t Kc ks x = sr2lnkrtEdEnLamOf Γ t Y x := by
  rw [sr2lnkrtEdTt_lam_eq]
  unfold sr2lnkrtEdTtL
  rw [hbA, hbT]

/-- `lamOf` inverts `tagIx` on tag words. -/
theorem sr2lnkrtTuChAMk_lam_tagIx {w : ℕ} (hw : Γ.tag t w = w) :
    sr2lnkrtEdEnLamOf Γ t Y (Y.tagIx t w) = w := by
  have hx := sr2lnkec_tagIx_lt Y t w
  have ok := sr2lnkrtEdEn_lamOf_ok Γ t Y (Y.tagIx t w) hx
  exact sr2lnkzt_tagIx_inj Y t ok.2.1 hw ok.2.2

end Mkt


set_option maxHeartbeats 4000000 in
/-- **The `MKT` stage**: `MKT[i] = mk (i / nI) (i % nI)` from the `MKX` cells (`tag (mk) = mk`). -/
theorem sr2lnkrtTuChAMkt_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 μ : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    (hx : Sr2lnkrtTuExt PB D B0 E μ0 μ)
    {H : ℕ} (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ h.MKT ∧ h.MKT + h.nF * h.nI ≤ E)
    (hXr : B0 ≤ h.MKX ∧ h.MKX + h.nF * h.nI ≤ E)
    (hHA : H + sr2lnkrtTuLayK ≤ h.MKT ∨ h.MKT + h.nF * h.nI ≤ H)
    (hHX : H + sr2lnkrtTuLayK ≤ h.MKX ∨ h.MKX + h.nF * h.nI ≤ H)
    (hXA : h.MKX + h.nF * h.nI ≤ h.MKT ∨ h.MKT + h.nF * h.nI ≤ h.MKX)
    {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    {FT FA : Sr2lnkrexrF} {wm X : ℕ}
    (hbA : FA.bs Λ h.t h.Kc ks = sr2lnkrtEdStBA (Γ := Γ) h.t)
    (hbT : FT.bs Λ h.t h.Kc ks = sr2lnklBs h.t (sr2lnklG ent) Γ.Kc 2 Y.rT)
    (hT : FT.nk = 2) (hA : FA.nk = 5) (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm)
    (hmk : ∀ i < h.nF * h.nI, Γ.tag h.t (sr2lnktMk Y h.t (i / h.nI) (i % h.nI)) =
      sr2lnktMk Y h.t (i / h.nI) (i % h.nI))
    (hμX : ∀ i < h.nF * h.nI, μ (h.MKX + i) =
      ((Y.tagIx h.t (sr2lnktMk Y h.t (i / h.nI) (i % h.nI)) : ℕ) : ℤ))
    (hxX : ∀ i < h.nF * h.nI, Y.tagIx h.t (sr2lnktMk Y h.t (i / h.nI) (i % h.nI)) ≤ X)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h 0 0 0).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog
      (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL h 0 0 0).length
        (sr2lnkrtTuChAMktB FT FA Λ (sr2lnkrtTuHvL h 0 0 0).length))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL h 0 0 0).length
        (sr2lnkrtTuChAMktB FT FA Λ (sr2lnkrtTuHvL h 0 0 0).length)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h 0 0 0 s : ℕ) : ℤ) ≤ lim.word)
    (hXW : (X : ℤ) ≤ lim.word)
    (hW : ((16 * sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t FA.wl.length
      FT.wl.length wm (FA.bs Λ h.t h.Kc ks).prod (FT.bs Λ h.t h.Kc ks).prod X : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d (sr2lake3sStArgs h.MKT (h.nF * h.nI) H PB (sr2lnkrtTuHvL h 0 0 0)) μ
      (sr2lnkrtTuKT (sr2lnkrtTuHvL h 0 0 0).length (h.nF * h.nI)
        (200 + sr2lnkrtEdTtLT (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) FA.wl.length
          FT.wl.length wm X (FA.bs Λ h.t h.Kc ks).prod (FT.bs Λ h.t h.Kc ks).prod +
          80 * (sr2lnkrtTuHvL h 0 0 0).length))
      (sr2lnkrtTuKPost PB D h.MKT (h.nF * h.nI) H (sr2lnkrtTuHvL h 0 0 0)
        (fun i => sr2lnktMk Y h.t (i / h.nI) (i % h.nI)) μ) := by
  have hg := fun s (hs : s < sr2lnkrtTuLayK) => sr2lnkrtTuHvL_getD h 0 0 0 s hs
  have hlen := sr2lnkrtTuHvL_len h 0 0 0
  have Fm : Sr2lnkrtTuFrame Λ lim.word lim.space PB D h.MKT (h.nF * h.nI) H
      (sr2lnkrtTuHvL h 0 0 0).length (fun s => (sr2lnkrtTuHvL h 0 0 0).getD s 0) μ h.P h.t h.Kc ks
      h.FR h.nTg h.nF h.nB Dm dg sr2lnkrtTuSlP sr2lnkrtTuSlt sr2lnkrtTuSlK sr2lnkrtTuSlFR
      sr2lnkrtTuSlnT sr2lnkrtTuSlnF sr2lnkrtTuSlnB := by
    rw [hlen, sr2lnkrtTuHvL_fun]; exact C.frame hx hAr hH 0 0 0
  refine sr2lnkrtTuKPm_meets hp hfp hq hdiv hpow hlog _ (Or.inl (by have := C.EPB; omega))
    (by have := C.EPB; omega) hD hsp hsw hd (by rw [hlen]; have := C.BE; have := C.EPB; omega)
    (by rw [hlen]; exact hHA) (fun s hs => by rw [hlen] at hs; rw [hg s hs]; exact hvW s hs) ?_
  intro i hi ν hν
  have hPW : ∀ y ≤ lim.space, (y : ℤ) ≤ lim.word := fun y hy => le_trans (by exact_mod_cast hy) hsw
  have hkν : ∀ x, sr2lnkrtTuXzO PB D x → (x < H ∨ H + (sr2lnkrtTuHvL h 0 0 0).length ≤ x) →
      (x < h.MKT ∨ h.MKT + h.nF * h.nI ≤ x) → ν x = μ x := fun x h1 h2 h3 =>
    hν.2.2 x h1 h2 (by omega)
  have Hr := fun xs => sr2lnkrtTuChAMk_rexrH Fm hkν (hv := sr2lnkrtTuHvL h 0 0 0)
    (fun s hs => rfl) hlen i xs
  have hEPB := C.EPB
  have hMX : h.MKX + i < PB := by omega
  have hμν : ν (h.MKX + i) = μ (h.MKX + i) := by
    refine hν.2.2 _ (Or.inl hMX) (by rw [hlen]; omega) (by omega)
  have hiW : (i : ℤ) ≤ lim.word := hPW i (by omega)
  have hMXW : ((h.MKX + i : ℕ) : ℤ) ≤ lim.word := hPW _ (by omega)
  have lI : ∀ xs : List ℕ, ([H, PB, i] ++ sr2lnkrtTuHvL h 0 0 0 ++ xs).getD
      (3 + sr2lnkrtTuSlMKX) 0 = h.MKX ∧
      3 + sr2lnkrtTuSlMKX < ([H, PB, i] ++ sr2lnkrtTuHvL h 0 0 0 ++ xs).length := by
    intro xs
    obtain ⟨h1, h2⟩ := sr2lnkrtTuChAMk_lv (H := H) (PB := PB) (i := i) hlen xs
      (s := sr2lnkrtTuSlMKX) (by decide)
    refine ⟨by rw [h2, hg _ (by decide)]; rfl, h1⟩
  have vM := Sr2lnkrexG.vat (W := lim.word) (S := lim.space) (PB := PB) (D := D) (ν := ν)
    (lI []).2 (lI []).1 (hPW h.MKX (by omega))
  have vi : Sr2lnkrexG lim.word lim.space PB D ν (.v 2)
      ([H, PB, i] ++ sr2lnkrtTuHvL h 0 0 0 ++ []) i 15 :=
    Sr2lnkrexG.vat (by simp) (by simp) hiW
  have gld := Sr2lnkrexG.ldv (Sr2lnkrexG.add vM vi hMXW) (by omega)
    (Or.inl hMX) (by rw [hμν]; exact hμX i hi)
    (le_trans (by exact_mod_cast hxX i hi) hXW)
  simp only [List.append_nil] at gld
  set hv := sr2lnkrtTuHvL h 0 0 0 with hhv
  set xw := Y.tagIx h.t (sr2lnktMk Y h.t (i / h.nI) (i % h.nI)) with hxw
  have Hx := Hr [xw]
  have el : ([H, PB, i] ++ hv).length = 3 + hv.length := by simp; omega
  have e1 : ([H, PB, i] ++ hv ++ [xw]).getD (3 + hv.length) 0 = xw := by
    have := sr2lnkrexm_getD_app ([H, PB, i] ++ hv) [xw] 0
    rw [el] at this; simpa using this
  have gl := Sr2lnkrexG.sr2lnkrtEdTt_lam hT hA Hx (ℓ := 3 + hv.length + 1) (lx := 3 + hv.length)
    (x := xw) (X := X) (wm := wm) (by simp [hlen]; omega) (by omega) e1 (hxX i hi) hwA hwT hW
  rw [sr2lnkrtTuChAMk_lamEq Y h.t hbA hbT, hxw,
    sr2lnkrtTuChAMk_lam_tagIx Y h.t (hmk i hi)] at gl
  have gall := Sr2lnkrexG.lett gld (by simpa using gl)
  refine (show Sr2lnkrexG lim.word lim.space PB D ν (sr2lnkrtTuChAMktB FT FA Λ hv.length)
    ([H, PB, i] ++ hv) _ _ from gall).mono ?_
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
# `sr2lnkra_ed_done`: the tag table cells (`hcells`) and `hTTo` (`ModSr2LayNestedKindRamEdDn18a`)

Prefix `sr2lnkreDn18`. Agent EB.

  NEXT STEPS (in order): (1) `sr2lnkreDn18_SvH_inst`: `sr2lnkrfd_SvH'` (FrDoneN2e; Wm variable) with `B := sr2lnkrfd_W5B'`, word facts from `sr2lnkreDn18_svarith` applied to
  `128*Zp <= 128*Zs <= Zb <= M <= word` (Zb from `Sr2lnkreCallNum.hZM`, EA2's `sr2lnkreDn20_callNum` with the N-dependent Wm); memory cells C+6 C+7 C+8 from the fill memory
  (`sr2lnkre_fill_rd`/`sr2lnkrtEdTopB_rd`). (2) helper list H3 (Dn10c `sr2lnkreH` with `sr2lnkreDn18TA3Body .. np' pO ..`, `np' = np + 22 + nb`, `pO = L.np - 1`) + Hat. (3) hcells via Dn18_hcells
  with Rs = `sr2lnkreDn18Rs C Pp (61+3nb) FR nd LO (numR*numJ) POOL numJ TT (2 nT)` (Dn18f lemmas; address order from Dn17a zones + Pout). (4) `sr2lnkrePlH_inst` -> `sr2lnkre_run_meets` (h0 from `sr2lnkre_fill_rd`)
  -> `sr2lnkreDn18_phase` -> `sr2lnkreDn18_assemble` (Dn18i, args pO, np') -> `sr2lnkrePost_contract`; time `<= sr2lnkreDn18T` via `sr2lnkreTot_le`/`sr2lnkreTB_mono` (R J nT bounds from `Sr2lcPre.size`).
  (5) package: need := `sr2lnkreNeed (L.nb + 11) K0 Kw` (Ok at np' via `Need.Ok.mono`).
* (EB2, previous) NEW FILES: Dn18f (read set `sr2lnkreDn18Rs`, membership + disjointness lemmas), Dn18g/h/i (copies of Dn11b/f/g with a free context
  constant `pO` instead of `np - 1`: `sr2lnkreDn18TA3Body`, `sr2lnkreDn18_entry_meets`, `sr2lnkreDn18_assemble` take `pO` and `hpO : pO <= lim.space`; use
  these, NOT `sr2lnkre_assemble`). Dn18b: `Wm` is now a function `ℕ → ℕ` (N-dependent).
  DESIGN FIXES TO APPLY IN THE PACKAGE (found by EB2):
  (a) `pO`: the program must put `L.np - 1` in cell C+18 (hpO of the call semantics), so the helper list must use `sr2lnkreDn18TA3Body .. np pO ..` with `pO = L.np - 1`
      (`sr2lnkreH` in Dn10c still uses `sr2lnkreTA2Body`: make a new helper list `H3` = same with index 0 replaced, plus its `Hat`).
  (b) read set range `Pp .. Pp + (kOff+G+mo+15)` = `61 + 3 nb` may exceed `np = 39 + 2nb + nX`: use `np' = np + 22 + nb` as the layout np (TA3 `np` arg, `hnp`),
      and obtain `Ok lim (EDG+bnd+np') dp` from `Need.Ok.mono` with the package need `sr2lnkreNeed (L.nb + 11) K0 Kw` (cells `2^(60+2(nb+11)) M^k` leave slack).
  (c) `W5B.cwW` is false with constant Wm: use `Wm N := TbW + FV.prod + 2^wm * FA.prod` and the primed theorems `sr2lnkrfd_SvH'/W5B'/sr2lnkre_XTB'` (FrDoneN2e).
     EA2's `sr2lnkreDn20_callNum` must take that Wm (told EA2).
  REMAINING: SvH instance, `Sr2lnkreCallSem` instance (HH uses FI := sr2lnkrpdFI L nc, see PeBd `HF`), wiring hTT/run_meets/PlH_inst/assemble, package.
* (EB, earlier) Done and green: Dn18a hcells/hTTo, Dn18b time+cost, Dn18c post agreement, Dn18d WnC, Dn18e K0 + Sr2lnkreCs. Not done: Rs/SvH/SM instances, hTT+run_meets+assemble wiring, package (Dn18f).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Cells

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

local notation "Γ" => sr2lnkreΓ hk hL nc om η N es
local notation "Z" => sr2lnkreZ hk hL nc om η N es

theorem sr2lnkreDn18_tv_lam (t x : ℕ) :
    sr2lnkrtEdTvV (sr2lnkreHY L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L) t
      (Γ).Kc (Γ).ks (2 * x) = sr2lnkrtEdEnLamOf (Γ) t (Z) x := by
  unfold sr2lnkrtEdTvV
  rw [if_pos (by omega), show 2 * x / 2 = x by omega]
  exact sr2lnkrtTuChAMk_lamEq (Z) t (sr2lnkre_FA_bs hk hL nc om η N es t)
    (sr2lnkre_FT_bs hk hL nc om η N es t) x

theorem sr2lnkreDn18_tv_fam (t x : ℕ) :
    sr2lnkrtEdTvV (sr2lnkreHY L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L) t
      (Γ).Kc (Γ).ks (2 * x + 1) = (Z).famIx t (sr2lnkrtEdEnLamOf (Γ) t (Z) x) := by
  unfold sr2lnkrtEdTvV
  rw [if_neg (by omega), show (2 * x + 1) / 2 = x by omega,
    sr2lnkrtTuChAMk_lamEq (Z) t (sr2lnkre_FA_bs hk hL nc om η N es t)
      (sr2lnkre_FT_bs hk hL nc om η N es t) x]
  have hG := sr2lnkre_G (L := L) nc η N es
  exact sr2lnkrtTuNx_fx_eq (Z) t rfl hG (sr2lnkre_FF_bs hk hL nc om η N es t)
    (sr2lnkre_FA_bs hk hL nc om η N es t) (fun g hg => by
      have hg' : g < (sr2lnkreΛ L).G := by rw [hG]; exact hg
      have h0 := sr2lnkreHY_get L nc (g := g) (q := 0) hg' (by norm_num)
      have h1 := sr2lnkreHY_get L nc (g := g) (q := 1) hg' (by norm_num)
      rw [if_pos rfl] at h0
      rw [if_neg (by norm_num)] at h1
      exact ⟨h0, h1⟩) _

/-- **`hcells`** at the filled memory. -/
theorem sr2lnkreDn18_hcells {Rs : ℕ → Prop} {TT nT t : ℕ} {M1 : ℕ → ℤ}
    (hnT : nT = (Z).nTag t) (hRsT : ∀ i < 2 * nT, Rs (TT + i)) :
    ∀ x < nT, Rs (TT + 2 * x) ∧ Rs (TT + 2 * x + 1) ∧
      sr2lnkreFillMem TT (2 * nT) (fun r => (sr2lnkrtEdTvV (sr2lnkreHY L nc) (sr2lnkreFT L nc)
        (sr2lnkreFA L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L) t (Γ).Kc (Γ).ks r : ℤ)) M1 (TT + 2 * x + 0) =
        ((sr2lnkrtEdEnLamOf (Γ) t (Z) x : ℕ) : ℤ) ∧
      sr2lnkreFillMem TT (2 * nT) (fun r => (sr2lnkrtEdTvV (sr2lnkreHY L nc) (sr2lnkreFT L nc)
        (sr2lnkreFA L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L) t (Γ).Kc (Γ).ks r : ℤ)) M1 (TT + 2 * x + 1) =
        (((Z).famIx t (sr2lnkrtEdEnLamOf (Γ) t (Z) x) : ℕ) : ℤ) := by
  intro x hx
  refine ⟨hRsT (2 * x) (by omega), by rw [Nat.add_assoc]; exact hRsT (2 * x + 1) (by omega), ?_, ?_⟩
  · rw [show TT + 2 * x + 0 = TT + (2 * x) by omega, sr2lnkreFillMem_in (n := 2 * nT) (by omega)]
    exact congrArg _ (sr2lnkreDn18_tv_lam hk hL nc om η N es t x)
  · rw [show TT + 2 * x + 1 = TT + (2 * x + 1) by omega, sr2lnkreFillMem_in (n := 2 * nT) (by omega)]
    exact congrArg _ (sr2lnkreDn18_tv_fam hk hL nc om η N es t x)

end Cells


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lnkra_ed_done`: the edge run with a variable tag count (`ModSr2LayNestedKindRamEdDn18rA`)

Prefix `sr2lnkreDn18`. Agent EB5. `sr2lnkreDn18_run_nT`: `sr2lnkre_run_meets` (Dn6a) with `sr2lnkreNT` replaced by a variable `nT`
and an equation `hNT`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Run

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem sr2lnkreDn18_run_nT {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    (φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).rad)
    {lim : Limits} {Pg : Program}
    {p d iR iJ iD iPrep iX iRecv iTl iSort iScan iCls z iDiv iPow iLog : ℕ}
    (hp : Pg[p]? = some (sr2lnkrtEdTopPBody iR iTl (1 + L.nb)))
    (hR : Pg[iR]? = some (sr2lnkrtEdPlRBody iJ)) (hJ : Pg[iJ]? = some (sr2lnkrtEdPlJBody iD))
    (hdn : Pg[iD]? = some (sr2lnkrtEdPlDBody iPrep iX))
    (hx : Pg[iX]? = some (sr2lnkrtEdPlXBody iRecv))
    (hTl : Pg[iTl]? = some (sr2lnkrtEdTlBody iSort iScan iCls))
    (hsort : Pg[iSort]? = some APSPResearch.Frontier.h2q3sSortBody)
    (hscan : Pg[iScan]? = some (sr2lnkrtEdScProc z iDiv iPow iLog))
    (hcls : Pg[iCls]? = some (sr2lnkrtEdClProc z iDiv iPow iLog))
    (hdiv : Pg[iDiv]? = some srDivNatBody) (hpow : Pg[iPow]? = some paPow2Body)
    (hlog : Pg[iLog]? = some srLog2Body) (hz : 7 ≤ z)
    {Wr Wd : ℕ → Prop} {RdG : (ℕ → ℤ) → Prop} {RdD : ℕ → ℕ → (ℕ → ℤ) → Prop}
    {C REC SIDE EX EDG OUTC PBt GS WS Tp Tr W3 nT : ℕ} {μ : ℕ → ℤ}
    (hNT : nT = sr2lnkreNT hk hL nc om η N es)
    (H : Sr2lnkrtEdPlH lim Pg iPrep iRecv (d + 1 + 3) (d + 1 + 4)
      (Sr2lnkrtEdRwRec REC SIDE EX (1 + L.nb) (numR * numJ * nT)
        (sr2lnkreRowR hk hL nc om η N es inst π rd φ (sr2lnkreKB hk hL nc om η N es W3))
        (sr2lnkreRowS hk hL nc om η N es inst π rd φ) (fun _ => []))
      (sr2lnkrtEdRwZ REC SIDE EX (1 + L.nb) (numR * numJ * nT)) Wr Wd
      (sr2lnkrtEdEnEn inst) (sr2lnkreRf hk hL nc om η N es inst π rd φ) numR numJ
      (nT) C (numR * numJ * nT) Tp Tr RdG RdD)
    (hWd : ∀ a, Wd a → ¬ sr2lnkrtEdRwT REC SIDE EX (1 + L.nb)
      (numR * numJ * nT) a)
    (hWr : ∀ a, Wr a → Wd a) (hWdE : ∀ a, Wd a → EDG ≤ a) (h0 : RdG μ)
    -- the key base
    (hN : (sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es) ≤ W3)
    (hstd : Std lim)
    (hBW : ((2 * (sr2lnkreKB hk hL nc om η N es W3) ^ 3 : ℕ) : ℤ) ≤ lim.word)
    (hrw : (numR : ℤ) ≤ lim.word) (hjw : (numJ : ℤ) ≤ lim.word) (hpw : ((sr2lnkraFam S L hk hL nc om η N es inst π rd).nPv : ℤ) ≤ lim.word)
    (hcw : ((numR * numJ * nT : ℕ) : ℤ) ≤ lim.word)
    (hnw : (nT : ℤ) ≤ lim.word)
    (hnbw : ((1 + L.nb : ℕ) : ℤ) ≤ lim.word)
    (o0 : OUTC < EDG)
    (o1 : EDG + 2 + (6 + L.nb) * (numR * numJ * nT) ≤ PBt)
    (o2 : PBt + 16 ≤ REC)
    (o3 : REC + 8 * (numR * numJ * nT) ≤ GS)
    (o4 : GS + (numR * numJ * nT) ≤ WS)
    (o5 : WS + 8 * (numR * numJ * nT) ≤ SIDE)
    (o6 : SIDE + (numR * numJ * nT) * (1 + L.nb) ≤ EX)
    (o7 : EX ≤ lim.space)
    (hd : d + 1 + 4 < lim.depth) :
    Meets lim Pg p d [(C : ℤ), (REC : ℤ), (SIDE : ℤ), (EDG : ℤ), (OUTC : ℤ), (PBt : ℤ), (GS : ℤ),
        (WS : ℤ), (numR : ℤ), (numJ : ℤ), (nT : ℤ)] μ
      (sr2lnkrtEdTopPT numR numJ (nT) Tp Tr
        (numR * numJ * nT) L.nb)
      fun res μ' => ∃ CLS END m : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧
        m ≤ numR * numJ * nT ∧ CLS = EDG + 1 + 5 * m ∧
        END = CLS + 1 + (sr2lnktTrips (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
          ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
          (sr2lnkreY hk hL nc om η N es φ) inst
          ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π)
          ((sr2lnkraFam S L hk hL nc om η N es inst π rd).frame φ)).length * (1 + L.nb) ∧
        Sr2lcEdgesLoc μ' EDG CLS L.nb END inst ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π)
          ((sr2lnkraFam S L hk hL nc om η N es inst π rd).frame φ)
          ((sr2lnkraFam S L hk hL nc om η N es inst π rd).etup φ)
          (((sr2lnkraFam S L hk hL nc om η N es inst π rd).tups φ sr2lcξ0).map
            fun c => (c.pop, c.sig)) ∧
        ∀ a, a < EDG → a ≠ OUTC → μ' a = μ a := by
  subst hNT
  exact sr2lnkre_run_meets hk hL nc om η N es inst π rd φ hp hR hJ hdn hx hTl hsort hscan hcls hdiv hpow hlog hz H hWd hWr hWdE h0 hN hstd hBW hrw hjw hpw hcw hnw hnbw o0 o1 o2 o3 o4 o5 o6 o7 hd

end Run

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the JOF value bridge (`ModSr2LayNestedKindRamTuChB6`)

Prefix `sr2lnkrtTuChB`. Generic. **`sr2lnkrtTuChBJofSV_eq`**: the JOF value `sr2lnkrtTuJofSV inv0 nPv sl dpv τ ρ f`
(with the INV table `inv0` of `sr2lnkrtTuJi_meets`) is the lab's `jOf` search result
`((List.finRange numJ).find? fun j => decide ((π j).val = d ∧ j.val / nP = s)).elim 0 (j + 1)` at `d = dpv τ ρ`,
`s = sl τ ρ`. The lab's `jOf τ j'` is this search with `d = sr2lnktDP …` and `s = j' % SL`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkrtTuChBJofSV_eq {numJ nPv : ℕ} (π : Fin numJ → Fin nPv) (nP : ℕ) (inv0 : ℕ → ℕ)
    (hinv : ∀ s a, a < nPv → inv0 (s * nPv + a) =
      ((List.finRange numJ).find? fun j => decide ((π j).val = a ∧ j.val / nP = s)).elim 0 fun j => j.val + 1)
    (sl dpv : ℕ → ℕ → ℕ) (τ ρ f : ℕ) :
    sr2lnkrtTuJofSV inv0 nPv sl dpv τ ρ f =
      ((List.finRange numJ).find? fun j => decide ((π j).val = dpv τ ρ ∧ j.val / nP = sl τ ρ)).elim 0
        fun j => j.val + 1 := by
  unfold sr2lnkrtTuJofSV
  by_cases h : dpv τ ρ < nPv
  · simp only [h, ite_true]; exact hinv _ _ h
  · simp only [h, ite_false]
    have : (List.finRange numJ).find? (fun j => decide ((π j).val = dpv τ ρ ∧ j.val / nP = sl τ ρ)) = none := by
      rw [List.find?_eq_none]
      intro j _ hj
      simp only [decide_eq_true_eq] at hj
      exact h (hj.1 ▸ (π j).isLt)
    rw [this]; rfl

end APSPResearch.Modular.SharedRows

end
end

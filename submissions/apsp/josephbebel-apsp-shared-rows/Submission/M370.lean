module

public import Submission.M165
public import Submission.M193
public import Submission.M199
public meta import Submission.M3
public import Submission.M369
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
# Affine wTups prep, group 1 -> group 2a transfer (`ModSr2LayAffineKindRamTuAT3c`)

Prefix `sr2lakat3`. Agent AT3b.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lakat3_tab_div {μ : ℕ → ℤ} {T n W : ℕ} {g : ℕ → ℕ → ℕ}
    (h : Sr2lakat1Tab μ T (n * W) (fun i => (g (i / W) (i % W) : ℤ))) :
    ∀ c < n, ∀ r < W, μ (T + c * W + r) = (g c r : ℤ) := by
  intro c hc r hr
  have hW : 0 < W := by omega
  have h1 : (c + 1) * W ≤ n * W := Nat.mul_le_mul_right W hc
  rw [Nat.succ_mul] at h1
  have hlt : c * W + r < n * W := by omega
  have := h _ hlt
  have e1 : (c * W + r) / W = c := by
    rw [Nat.mul_comm, Nat.mul_add_div hW, Nat.div_eq_of_lt hr]; simp
  have e2 : (c * W + r) % W = r := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  rw [show T + c * W + r = T + (c * W + r) by ring, this]
  simp only [e1, e2]

/-- The post of group 2a (as in `sr2lakat2_ga_meets`). -/
def sr2lakat3RaPost (H PB RC RI PC PI PV PJ SB nC WR WS OT FT OS FS nT : ℕ)
    (gRel gTR gSD gSN : ℕ → ℕ → ℕ) (cR cJ : ℕ → ℕ) (μ0 : ℕ → ℤ) : ℤ → (ℕ → ℤ) → Prop :=
  fun r μ' => r = 0 ∧
        (∀ i < nC * WR, μ' (RC + i) = sr2lakat2TabDs 0 WR OT FT gRel gRel i) ∧
        (∀ i < nC * WR, μ' (RI + i) = sr2lakat2TabDs 1 WR OT FT gTR gTR i) ∧
        (∀ i < nC * WS, μ' (PC + i) = sr2lakat2TabDs 2 WS OS FS gSD gSD i) ∧
        (∀ i < nC * WS, μ' (PI + i) = sr2lakat2TabDs 3 WS OS FS gSD gSN i) ∧
        (∀ i < nT + 1, μ' (PV + i) = (sr2lake3tPsV cR cR 0 i : ℤ)) ∧
        (∀ i < nT + 1, μ' (PJ + i) = (sr2lake3tPsV cJ cJ 0 i : ℤ)) ∧
        (∀ i < nT + 1, μ' (SB + i) = (sr2lake3tPsV cR cJ 1 i : ℤ)) ∧
        ∀ x < PB, (x < H ∨ H + 41 ≤ x) → (x < RC ∨ SB + (nT + 1) ≤ x) → μ' x = μ0 x

set_option maxHeartbeats 16000000 in
/-- **Group 1 -> group 2a**: from the post of group 1 (and the REL table at the initial memory) we get
the group-2a `Meets` with the concrete data (`sr2lake4Rel`, `sr2lake3TRv`, `sr2lake3DSt`,
`sr2lake3SNv`, `lab.cR`, `lab.cJ`). Arithmetic hypotheses as in `sr2lakat2_ga_meets`. -/
theorem sr2lakat3_ga_of_g1 {lim : Limits} {P : Program}
    {pg d ixDs ixPs pDs qDs pPs qPs iDiv iPow iLog : ℕ}
    (hpg : P[pg]? = some (sr2lakat2GaBody ixDs ixPs))
    (hxD : P[ixDs]? = some (sr2lake3sStBody pDs 6)) (hpD : P[pDs]? = some (sr2lake3FillBody qDs))
    (hqD : P[qDs]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3DsE))
    (hxP : P[ixPs]? = some (sr2lake3sStBody pPs 4)) (hpP : P[pPs]? = some (sr2lake3FillBody qPs))
    (hqP : P[qPs]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3PsE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (v₀ : Fin numR) (j₀ : Fin numJ) {μ0 μ1 : ℕ → ℤ} {r1 : ℤ}
    {H PB A0 REL RC RI PC PI PV PJ SB BD BV BJ BS : ℕ}
    (hR1 : sr2lakat1GrpR φ (sr2lakat1GP φ H PB A0 REL numR numJ nP) numR numJ nP μ0 r1 μ1)
    (hrel : Sr2lake4RelAt μ0 REL φ) (hRelH : sr2lake4RelEnd lay REL ≤ H)
    (hHA : H + 41 ≤ A0) (hAP : (sr2lakat1GP φ H PB A0 REL numR numJ nP).End ≤ PB)
    (hRC : RC = (sr2lakat1GP φ H PB A0 REL numR numJ nP).End)
    (hRI : RI = RC + sr2lagNTb lay * (lay.FT + lay.OT))
    (hPC : PC = RI + sr2lagNTb lay * (lay.FT + lay.OT))
    (hPI : PI = PC + sr2lagNTb lay * (lay.FS + lay.OS))
    (hPV : PV = PI + sr2lagNTb lay * (lay.FS + lay.OS))
    (hPJ : PJ = PV + (sr2lakat1NT φ + 1)) (hSB : SB = PJ + (sr2lakat1NT φ + 1))
    (hEnd : SB + (sr2lakat1NT φ + 1) ≤ PB)
    (hBDr : ∀ c < sr2lagNTb lay, ∀ r < lay.FT + lay.OT, sr2lake4Rel φ c r ≤ BD)
    (hBDt : ∀ c < sr2lagNTb lay, ∀ r < lay.FT + lay.OT, sr2lake3TRv φ c r ≤ BD)
    (hBDs : ∀ c < sr2lagNTb lay, ∀ r < lay.FS + lay.OS,
      sr2lake3DSt φ c r (lay.FT + lay.OT) ≤ BD)
    (hBDn : ∀ c < sr2lagNTb lay, ∀ r < lay.FS + lay.OS, sr2lake3SNv φ c r ≤ BD)
    (hBV : sr2lake3tPsV (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cR 0 (sr2lakat1NT φ) ≤ BV ∧
      ∀ j < sr2lakat1NT φ, (sr2lagLab φ π v₀ j₀).cR j ≤ BV)
    (hBJ : sr2lake3tPsV (sr2lagLab φ π v₀ j₀).cJ (sr2lagLab φ π v₀ j₀).cJ 0 (sr2lakat1NT φ) ≤ BJ ∧
      ∀ j < sr2lakat1NT φ, (sr2lagLab φ π v₀ j₀).cJ j ≤ BJ)
    (hBS : sr2lake3tPsV (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ 1 (sr2lakat1NT φ) ≤ BS ∧
      ∀ j < sr2lakat1NT φ, (sr2lagLab φ π v₀ j₀).cR j ≤ BS ∧ (sr2lagLab φ π v₀ j₀).cJ j ≤ BS)
    (hsp1 : PB + sr2lakat2DsD ≤ lim.space) (hsp2 : PB + sr2lake3tPsD ≤ lim.space)
    (hWD : ((lim.space + 16 * (BD + (sr2lagNTb lay * (lay.FT + lay.OT) +
      sr2lagNTb lay * (lay.FS + lay.OS)) + ((lay.FT + lay.OT) + (lay.FS + lay.OS)) + 8) : ℕ) : ℤ) ≤ lim.word)
    (hWV : ((lim.space + BV + 0 + sr2lakat1NT φ + 1 : ℕ) : ℤ) ≤ lim.word)
    (hWJ : ((lim.space + BJ + 0 + sr2lakat1NT φ + 1 : ℕ) : ℤ) ≤ lim.word)
    (hWS : ((lim.space + BS + 1 + sr2lakat1NT φ + 1 : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth) :
    Meets lim P pg d (sr2lakat2GaArgs H PB REL (sr2lakat1GP φ H PB A0 REL numR numJ nP).A1
      (sr2lakat1GP φ H PB A0 REL numR numJ nP).A2 (sr2lakat1GP φ H PB A0 REL numR numJ nP).A3
      (sr2lakat1GP φ H PB A0 REL numR numJ nP).A6 (sr2lakat1GP φ H PB A0 REL numR numJ nP).A7
      RC RI PC PI PV PJ SB (sr2lagNTb lay) (lay.FT + lay.OT) (lay.FS + lay.OS) lay.OT lay.FT
      lay.OS lay.FS (sr2lakat1NT φ)) μ1
      (sr2lakat2Tot (sr2lakat2GaSt ixDs ixPs) (sr2lakat2GaTs (sr2lagNTb lay) (lay.FT + lay.OT)
        (lay.FS + lay.OS) (sr2lakat1NT φ) BD) 0 7)
      (sr2lakat3RaPost H PB RC RI PC PI PV PJ SB (sr2lagNTb lay) (lay.FT + lay.OT)
        (lay.FS + lay.OS) lay.OT lay.FT lay.OS lay.FS (sr2lakat1NT φ) (sr2lake4Rel φ)
        (sr2lake3TRv φ) (fun c s => sr2lake3DSt φ c s (lay.FT + lay.OT)) (sr2lake3SNv φ)
        (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ μ1) := by
  obtain ⟨-, t0, tTR, tSD, tSN, tTC, tTZ, tCR, tCJ, hf⟩ := hR1
  have hA0e : A0 ≤ (sr2lakat1GP φ H PB A0 REL numR numJ nP).End := by
    show A0 ≤ A0 + (sr2lagNTb lay + 1) + sr2lagNTb lay * (lay.FT + lay.OT) +
      sr2lagNTb lay * (lay.FS + lay.OS) + sr2lagNTb lay * (lay.FS + lay.OS) + sr2lakat1NT φ +
      sr2lakat1NT φ + sr2lakat1NT φ + sr2lakat1NT φ
    omega
  have hf' : ∀ x < PB, (x < H ∨ H + 7 ≤ x) →
      (x < A0 ∨ A0 + ((sr2lakat1GP φ H PB A0 REL numR numJ nP).End - A0) ≤ x) → μ1 x = μ0 x :=
    fun x hx h1 h2 => hf x hx h1 (by
      rcases h2 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega))
  have hrel1 : Sr2lake4RelAt μ1 REL φ :=
    sr2lakat1_rel_pres (K := 7) (A := A0) hrel hf' (Or.inr hRelH) (by omega) (by omega)
  have hTR := sr2lakat3_tab_div (g := sr2lake3TRv φ) tTR
  have hSD := sr2lakat3_tab_div (g := fun c s => sr2lake3DSt φ c s (lay.FT + lay.OT)) tSD
  have hSN := sr2lakat3_tab_div (g := sr2lake3SNv φ) tSN
  have hRELr : REL + sr2lagNTb lay * (lay.FT + lay.OT) ≤ H := by
    have : sr2lake4RelEnd lay REL ≤ H := hRelH
    simp only [sr2lake4RelEnd, sr2lake4WT] at this
    omega
  have hEnd1 : (sr2lakat1GP φ H PB A0 REL numR numJ nP).End =
      (sr2lakat1GP φ H PB A0 REL numR numJ nP).A7 + sr2lakat1NT φ := rfl
  have hA1 : (sr2lakat1GP φ H PB A0 REL numR numJ nP).A1 = A0 + (sr2lagNTb lay + 1) := rfl
  have hA2 : (sr2lakat1GP φ H PB A0 REL numR numJ nP).A2 =
    (sr2lakat1GP φ H PB A0 REL numR numJ nP).A1 + sr2lagNTb lay * (lay.FT + lay.OT) := rfl
  have hA3 : (sr2lakat1GP φ H PB A0 REL numR numJ nP).A3 =
    (sr2lakat1GP φ H PB A0 REL numR numJ nP).A2 + sr2lagNTb lay * (lay.FS + lay.OS) := rfl
  have hA4 : (sr2lakat1GP φ H PB A0 REL numR numJ nP).A4 =
    (sr2lakat1GP φ H PB A0 REL numR numJ nP).A3 + sr2lagNTb lay * (lay.FS + lay.OS) := rfl
  have hA5 : (sr2lakat1GP φ H PB A0 REL numR numJ nP).A5 =
    (sr2lakat1GP φ H PB A0 REL numR numJ nP).A4 + sr2lakat1NT φ := rfl
  have hA6 : (sr2lakat1GP φ H PB A0 REL numR numJ nP).A6 =
    (sr2lakat1GP φ H PB A0 REL numR numJ nP).A5 + sr2lakat1NT φ := rfl
  have hA7 : (sr2lakat1GP φ H PB A0 REL numR numJ nP).A7 =
    (sr2lakat1GP φ H PB A0 REL numR numJ nP).A6 + sr2lakat1NT φ := rfl
  have hcr : ∀ j < sr2lakat1NT φ, μ1 ((sr2lakat1GP φ H PB A0 REL numR numJ nP).A6 + j) =
      ((sr2lagLab φ π v₀ j₀).cR j : ℤ) := by
    intro j hj
    rw [tCR j hj, sr2lake3_labCR φ π v₀ j₀ hj]; rfl
  have hcj : ∀ j < sr2lakat1NT φ, μ1 ((sr2lakat1GP φ H PB A0 REL numR numJ nP).A7 + j) =
      ((sr2lagLab φ π v₀ j₀).cJ j : ℤ) := by
    intro j hj
    rw [tCJ j hj, sr2lake3_labCJ φ π v₀ j₀ hj]; rfl
  exact sr2lakat2_ga_meets hpg hxD hpD hqD hxP hpP hqP hdiv hpow hlog
    (sr2lake4Rel φ) (sr2lake3TRv φ) (fun c s => sr2lake3DSt φ c s (lay.FT + lay.OT))
    (sr2lake3SNv φ) (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ hRI hPC hPI hPV hPJ hSB hEnd
    (by omega) (by omega) (by omega)
    (fun c hc r hr => ⟨hrel1.1 c hc r hr, hBDr c hc r hr⟩) hRELr
    (fun c hc r hr => ⟨hTR c hc r hr, hBDt c hc r hr⟩) ⟨by omega, by omega⟩
    (fun c hc r hr => ⟨hSD c hc r hr, hBDs c hc r hr⟩) ⟨by omega, by omega⟩
    (fun c hc r hr => ⟨hSN c hc r hr, hBDn c hc r hr⟩) ⟨by omega, by omega⟩
    hcr ⟨by omega, by omega⟩ hcj ⟨by omega, by omega⟩ hBV hBJ hBS hsp1 hsp2 hWD hWV hWJ hWS hsw hd

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Affine wTups prep, group 1 + 2a -> group 2b transfer (`ModSr2LayAffineKindRamTuAT3d`)

Prefix `sr2lakat3`. Agent AT3b.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-- The semantic data of group 2b at the concrete layout data. -/
noncomputable def sr2lakat3D {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP : ℕ}
    (π : Fin numJ → Fin nP) (v₀ : Fin numR) (j₀ : Fin numJ) (ed : ℕ → ℕ → ℕ) : Sr2lakat2GbD where
  numJ := numJ
  nP := nP
  π := π
  ed := ed
  cc := sr2lake3CodeOf φ
  gRel := sr2lake4Rel φ
  gTR := sr2lake3TRv φ
  gSD := fun c s => sr2lake3DSt φ c s (lay.FT + lay.OT)
  gSN := sr2lake3SNv φ
  sb := fun t => sr2lake3tPsV (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ 1 t
  cj := (sr2lagLab φ π v₀ j₀).cJ
  WR := lay.FT + lay.OT
  OT := lay.OT
  FT := lay.FT
  UT := lay.UT
  tgtW := lay.tgtW
  numR := numR
  WS := lay.FS + lay.OS
  OS := lay.OS
  FS := lay.FS
  US := lay.US
  srcW := lay.srcW


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Affine wTups prep, groups 1 + 2a + 2b -> group 2c transfer (`ModSr2LayAffineKindRamTuAT3e`)

Prefix `sr2lakat3`. Agent AT3b.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light


theorem sr2lakat3_ps00 (f : ℕ → ℕ) (t : ℕ) : sr2lake3tPsV f f 0 t = sr2lake3vPS f t := by
  simp [sr2lake3tPsV, sr2lake3vPS]



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Affine wTups prep, the concrete composition (`ModSr2LayAffineKindRamTuAT3f`)

Prefix `sr2lakat3`. Agent AT3b.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lakat3_meets_idxA {lim : Limits} {P : Program} {p d : ℕ} {μ : ℕ → ℤ} {T : ℕ}
    {R : ℤ → (ℕ → ℤ) → Prop} (q : Sr2lakat3P)
    (h : Meets lim P p d (sr2lakat2GaArgs q.g.H q.g.PB q.g.REL q.g.A1 q.g.A2 q.g.A3 q.g.A6 q.g.A7
      q.RC q.RI q.PC q.PI q.PV q.PJ q.SB q.g.NTb q.g.WT q.g.WS q.OT q.FT q.OS q.FS q.g.nT) μ T R) :
    Meets lim P p d (sr2lakat3IdxA.map q.G) μ T R := by
  rw [Sr2lakat3P.idxA]; exact h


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
# Corrected groups 1+2a+2b -> 2c transfer (`ModSr2LayAffineKindRamTuAT8c`)

Prefix `sr2lakat8`. Agent AT8. `sr2lakat8RbPost` (corrected post of group 2b) and
`sr2lakat8_gc_of_g1ab` = `sr2lakat3_gc_of_g1ab` with it.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-- The post of group 2b (as in `sr2lakat2_gb_meets`). -/
def sr2lakat8RbPost (D : Sr2lakat2GbD) (H PB INV KI ER EN E9 nE : ℕ) (μ0 : ℕ → ℤ) :
    ℤ → (ℕ → ℤ) → Prop := fun r μ' => r = 0 ∧
        (∀ i < KI, μ' (INV + i) = (sr2lake3InvM D.π D.numJ (i / D.nP) (i % D.nP) : ℤ)) ∧
        (∀ i < nE, μ' (ER + i) = (D.er i : ℤ)) ∧ (∀ i < nE, μ' (EN + i) = (sr2lakat8En D i : ℤ)) ∧
        (∀ i < nE * 9, μ' (E9 + i) = sr2lakat8E9 D i) ∧
        ∀ x < PB, (x < H ∨ H + 41 ≤ x) → (x < INV ∨ E9 + nE * 9 ≤ x) → μ' x = μ0 x

theorem sr2lakat8_ps00 (f : ℕ → ℕ) (t : ℕ) : sr2lake3tPsV f f 0 t = sr2lake3vPS f t := by
  simp [sr2lake3tPsV, sr2lake3vPS]

theorem sr2lakat8_idx_lt {c k n W : ℕ} (hc : c < n) (hk : k < W) : c * W + k < n * W := by
  have h1 : (c + 1) * W ≤ n * W := Nat.mul_le_mul_right W hc
  rw [Nat.succ_mul] at h1
  omega

set_option maxHeartbeats 16000000 in
theorem sr2lakat8_gc_of_g1ab {lim : Limits} {P : Program}
    {pg d ixS pS qS ixT pT qT ixV pV qV ixJ pJ qJ iDiv iPow iLog : ℕ}
    {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v₀ : Fin numR) (j₀ : Fin numJ)
    (hj₀ : j₀.val = 0) (hv₀ : v₀.val = 0) (ed : ℕ → ℕ → ℕ) (D : Sr2lakat2GbD)
    (hD : D = sr2lakat3D φ π v₀ j₀ ed) {μ0 μ1 μ2 μ3 : ℕ → ℤ} {r1 r2 r3 : ℤ}
    {H PB A0 REL SIGA TTA VOFA JOFA CLS PV PJ SB RC RI PC PI INV KI ER EN E9 nE nb BT Bsg : ℕ}
    (pop : ℕ → ℕ) (sg : ℕ → ℕ → ℕ)
    (hR1 : sr2lakat1GrpR φ (sr2lakat1GP φ H PB A0 REL numR numJ nP) numR numJ nP μ0 r1 μ1)
    (hRa : sr2lakat3RaPost H PB RC RI PC PI PV PJ SB (sr2lagNTb lay) (lay.FT + lay.OT)
      (lay.FS + lay.OS) lay.OT lay.FT lay.OS lay.FS (sr2lakat1NT φ) (sr2lake4Rel φ)
      (sr2lake3TRv φ) (fun c s => sr2lake3DSt φ c s (lay.FT + lay.OT)) (sr2lake3SNv φ)
      (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ μ1 r2 μ2)
    (hRb : sr2lakat8RbPost D H PB INV KI ER EN E9 nE μ2 r3 μ3)
    (hRCe : RC = (sr2lakat1GP φ H PB A0 REL numR numJ nP).End)
    (hRIe : RI = RC + sr2lagNTb lay * (lay.FT + lay.OT))
    (hPCe : PC = RI + sr2lagNTb lay * (lay.FT + lay.OT))
    (hPIe : PI = PC + sr2lagNTb lay * (lay.FS + lay.OS))
    (hPVe : PV = PI + sr2lagNTb lay * (lay.FS + lay.OS))
    (hPJe : PJ = PV + (sr2lakat1NT φ + 1)) (hSBe : SB = PJ + (sr2lakat1NT φ + 1))
    (hINVe : INV = SB + (sr2lakat1NT φ + 1))
    (hKIe : KI = (numJ / nP + 1) * nP) (hERe : ER = INV + KI) (hENe : EN = ER + nE)
    (hE9e : E9 = EN + nE) (hSIGAe : SIGA = E9 + nE * 9)
    (hHA : H + 41 ≤ A0) (hAP : (sr2lakat1GP φ H PB A0 REL numR numJ nP).End ≤ PB)
    (hCLSA : CLS + 1 + (1 + nb) * (sr2lake4Toff φ (sr2lagNTb lay)) ≤ A0)
    (hpop0 : ∀ τ < (sr2lake4Toff φ (sr2lagNTb lay)), μ0 (CLS + 1 + (1 + nb) * τ) = (pop τ : ℤ))
    (hsg0 : ∀ τ < (sr2lake4Toff φ (sr2lagNTb lay)), ∀ r < nb,
      μ0 (CLS + 1 + (1 + nb) * τ + 1 + r) = (sg τ r : ℤ))
    (hpg : P[pg]? = some (sr2lakat2GcBody ixS ixT ixV ixJ))
    (hxS : P[ixS]? = some (sr2lake3sStBody pS 3)) (hpS : P[pS]? = some (sr2lake3FillBody qS))
    (hqS : P[qS]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3CpE))
    (hxT : P[ixT]? = some (sr2lake3sStBody pT 41)) (hpT : P[pT]? = some (sr2lake3FillBody qT))
    (hqT : P[qT]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3IlE))
    (hxV : P[ixV]? = some (sr2lake3sStBody pV 14)) (hpV : P[pV]? = some (sr2lake3FillBody qV))
    (hqV : P[qV]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3vVoE))
    (hxJ : P[ixJ]? = some (sr2lake3sStBody pJ 14)) (hpJ : P[pJ]? = some (sr2lake3FillBody qJ))
    (hqJ : P[qJ]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3vJoE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)     (hTTa : TTA = SIGA + (sr2lake4Toff φ (sr2lagNTb lay)) * nb) (hVOa : VOFA = TTA + 8 * (sr2lake4Toff φ (sr2lagNTb lay))) (hJOa : JOFA = VOFA + (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lake4Toff φ (sr2lagNTb lay))))
    (hEnd : JOFA + (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay))) ≤ PB) (hHS : H + 41 ≤ SIGA)
    (hBsg : ∀ τ < (sr2lake4Toff φ (sr2lagNTb lay)), ∀ r < nb, sg τ r ≤ Bsg)
    (hCLSr : CLS + 1 + (1 + nb) * (sr2lake4Toff φ (sr2lagNTb lay)) ≤ SIGA ∧ (CLS + 1 + (1 + nb) * (sr2lake4Toff φ (sr2lagNTb lay)) ≤ H ∨ H + 41 ≤ CLS))
    (hBT : ∀ τ < (sr2lake4Toff φ (sr2lagNTb lay)), pop τ + ((sr2lagLab φ π v₀ j₀).cR) τ + ((sr2lagLab φ π v₀ j₀).cJ) τ + sr2lake3tPsV (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ 1 τ + sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cR) τ + sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cJ) τ +
      nb * τ + nb + 8 ≤ BT)
    (hspS : PB + sr2lake3tCpD ≤ lim.space) (hspT : PB + sr2lake3tIlD ≤ lim.space)
    (hspV : PB + sr2lake3vVoD ≤ lim.space) (hspJ : PB + sr2lake3vJoD ≤ lim.space)
    (hWS : ((lim.space + 16 * (Bsg + (sr2lake4Toff φ (sr2lagNTb lay)) * nb + nb + 2) : ℕ) : ℤ) ≤ lim.word)
    (hWT : ((lim.space + 16 * (BT + 8 * (sr2lake4Toff φ (sr2lagNTb lay)) + 10) : ℕ) : ℤ) ≤ lim.word)
    (hWV : ((sr2lake3vVoB lay numR (sr2lake4Toff φ (sr2lagNTb lay)) (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lake4Toff φ (sr2lagNTb lay))) lim.space : ℕ) : ℤ) ≤ lim.word)
    (hWJ : ((sr2lake3vJoB lay nP numJ (sr2lake4Toff φ (sr2lagNTb lay)) (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay))) lim.space : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    :
    Meets lim P pg d (sr2lakat2GcArgs H PB SIGA ((sr2lake4Toff φ (sr2lagNTb lay)) * nb) TTA (8 * (sr2lake4Toff φ (sr2lagNTb lay))) VOFA (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lake4Toff φ (sr2lagNTb lay))) JOFA (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay)))
      (sr2lake3tSgH CLS nb) (sr2lake3tTtH CLS nb (sr2lakat1GP φ H PB A0 REL numR numJ nP).A6 (sr2lakat1GP φ H PB A0 REL numR numJ nP).A7 VOFA PV JOFA PJ SIGA SB H)
      (sr2lake3vVoH lay numR PV (sr2lake4Toff φ (sr2lagNTb lay)) (sr2lakat1GP φ H PB A0 REL numR numJ nP).A4 (sr2lakat1GP φ H PB A0 REL numR numJ nP).A5 RC RI) (sr2lake3vJoH lay nP PJ (sr2lake4Toff φ (sr2lagNTb lay)) (sr2lakat1GP φ H PB A0 REL numR numJ nP).A4 (sr2lakat1GP φ H PB A0 REL numR numJ nP).A5 PC PI INV)) μ3
      (sr2lakat2Tot (sr2lakat2GcSt ixS ixT ixV ixJ)
        (sr2lakat2GcTs (sr2lake4Toff φ (sr2lagNTb lay)) nb (sr2lake3vVoRT lay numR (sr2lake4Toff φ (sr2lagNTb lay)) (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lake4Toff φ (sr2lagNTb lay)))) (sr2lake3vJoRT lay nP (sr2lake4Toff φ (sr2lagNTb lay)) (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay))))) 0 4)
      (fun r μ' => r = 0 ∧
        (∀ i < (sr2lake4Toff φ (sr2lagNTb lay)) * nb, μ' (SIGA + i) = (sg (i / nb) (i % nb) : ℤ)) ∧
        (∀ i < 8 * (sr2lake4Toff φ (sr2lagNTb lay)), μ' (TTA + i) = (sr2lake3tTtV nb VOFA JOFA SIGA pop ((sr2lagLab φ π v₀ j₀).cR) ((sr2lagLab φ π v₀ j₀).cJ)
          (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cR)) (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cJ)) (fun t => sr2lake3tPsV (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ 1 t) (i % 8) (i / 8) : ℤ)) ∧
        (∀ τ < (sr2lake4Toff φ (sr2lagNTb lay)), ∀ ρ < ((sr2lagLab φ π v₀ j₀).cR) τ, μ' (VOFA + (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cR) τ + ρ)) = ((fun τ ρ => (((sr2lagLab φ π v₀ j₀).vOf τ ρ).val)) τ ρ : ℤ)) ∧
        (∀ τ < (sr2lake4Toff φ (sr2lagNTb lay)), ∀ ρ < ((sr2lagLab φ π v₀ j₀).cJ) τ, μ' (JOFA + (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cJ) τ + ρ)) = ((fun τ ρ => (((sr2lagLab φ π v₀ j₀).jOf τ ρ).val)) τ ρ : ℤ)) ∧
        ∀ x < PB, (x < H ∨ H + 41 ≤ x) → (x < SIGA ∨ JOFA + (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay))) ≤ x) → μ' x = μ3 x) := by
  subst hD
  obtain ⟨-, t0, tTR, tSD, tSN, tTC, tTZ, tCR, tCJ, hf1⟩ := hR1
  obtain ⟨-, hRCt, hRIt, hPCt, hPIt, hPVt, hPJt, hSBt, hf2⟩ := hRa
  obtain ⟨-, hINVt, hERt, hENt, hE9t, hf3⟩ := hRb
  have hA1 : (sr2lakat1GP φ H PB A0 REL numR numJ nP).A1 = A0 + (sr2lagNTb lay + 1) := rfl
  have hA2 : (sr2lakat1GP φ H PB A0 REL numR numJ nP).A2 = (sr2lakat1GP φ H PB A0 REL numR numJ nP).A1 + sr2lagNTb lay * (lay.FT + lay.OT) := rfl
  have hA3 : (sr2lakat1GP φ H PB A0 REL numR numJ nP).A3 = (sr2lakat1GP φ H PB A0 REL numR numJ nP).A2 + sr2lagNTb lay * (lay.FS + lay.OS) := rfl
  have hA4 : (sr2lakat1GP φ H PB A0 REL numR numJ nP).A4 = (sr2lakat1GP φ H PB A0 REL numR numJ nP).A3 + sr2lagNTb lay * (lay.FS + lay.OS) := rfl
  have hA5 : (sr2lakat1GP φ H PB A0 REL numR numJ nP).A5 = (sr2lakat1GP φ H PB A0 REL numR numJ nP).A4 + sr2lakat1NT φ := rfl
  have hA6 : (sr2lakat1GP φ H PB A0 REL numR numJ nP).A6 = (sr2lakat1GP φ H PB A0 REL numR numJ nP).A5 + sr2lakat1NT φ := rfl
  have hA7 : (sr2lakat1GP φ H PB A0 REL numR numJ nP).A7 = (sr2lakat1GP φ H PB A0 REL numR numJ nP).A6 + sr2lakat1NT φ := rfl
  have hEnd1 : (sr2lakat1GP φ H PB A0 REL numR numJ nP).End = (sr2lakat1GP φ H PB A0 REL numR numJ nP).A7 + sr2lakat1NT φ := rfl
  have hNT : sr2lakat1NT φ = sr2lake4Toff φ (sr2lagNTb lay) := rfl
  have hKI' : KI = (numJ / nP + 1) * nP := hKIe
  -- frames down to μ1 (x below RC) and to μ0 (x below A0)
  have fr32 : ∀ x, x < PB → (x < H ∨ H + 41 ≤ x) → x < INV → μ3 x = μ2 x :=
    fun x hx h1 h2 => hf3 x hx h1 (Or.inl h2)
  have fr21 : ∀ x, x < PB → (x < H ∨ H + 41 ≤ x) → x < RC → μ2 x = μ1 x :=
    fun x hx h1 h2 => hf2 x hx h1 (Or.inl h2)
  have fr10 : ∀ x, x < PB → (x < H ∨ H + 41 ≤ x) → x < A0 → μ1 x = μ0 x := fun x hx h1 h2 =>
    hf1 x hx (by
      rcases h1 with h | h
      · exact Or.inl h
      · exact Or.inr (le_trans (Nat.add_le_add_left (by norm_num) H) h)) (Or.inl h2)
  have fr30 : ∀ x, x < PB → (x < H ∨ H + 41 ≤ x) → x < A0 → μ3 x = μ0 x := fun x hx h1 h2 => by
    rw [fr32 x hx h1 (by omega), fr21 x hx h1 (by omega), fr10 x hx h1 h2]
  have fr31 : ∀ x, x < PB → (x < H ∨ H + 41 ≤ x) → x < RC → μ3 x = μ1 x := fun x hx h1 h2 => by
    rw [fr32 x hx h1 (by omega), fr21 x hx h1 h2]
  have fr3a : ∀ x, x < PB → (x < H ∨ H + 41 ≤ x) → x < INV → μ3 x = μ2 x := fr32
  apply sr2lakat2_gc_meets (μ0 := μ3) (sb := fun t => sr2lake3tPsV (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ 1 t)
    (TC := (sr2lakat1GP φ H PB A0 REL numR numJ nP).A4) (TZ := (sr2lakat1GP φ H PB A0 REL numR numJ nP).A5) (CR := (sr2lakat1GP φ H PB A0 REL numR numJ nP).A6) (CJ := (sr2lakat1GP φ H PB A0 REL numR numJ nP).A7) (pop := pop) (sg := sg)

  case hj₀ => exact hj₀
  case hv₀ => exact hv₀
  case hpg => exact hpg
  case hxS => exact hxS
  case hpS => exact hpS
  case hqS => exact hqS
  case hxT => exact hxT
  case hpT => exact hpT
  case hqT => exact hqT
  case hxV => exact hxV
  case hpV => exact hpV
  case hqV => exact hqV
  case hxJ => exact hxJ
  case hpJ => exact hpJ
  case hqJ => exact hqJ
  case hdiv => exact hdiv
  case hpow => exact hpow
  case hlog => exact hlog
  case hTTa => exact hTTa
  case hVOa => exact hVOa
  case hJOa => exact hJOa
  case hEnd => exact hEnd
  case hHS => exact hHS
  case hBsg => exact hBsg
  case hCLSr => exact hCLSr
  case hBT => exact hBT
  case hspS => exact hspS
  case hspT => exact hspT
  case hspV => exact hspV
  case hspJ => exact hspJ
  case hWS => exact hWS
  case hWT => exact hWT
  case hWV => exact hWV
  case hWJ => exact hWJ
  case hsw => exact hsw
  case hd => exact hd
  case hpop =>
    intro τ hτ
    have hm := Nat.mul_le_mul_left (1 + nb) (show τ + 1 ≤ sr2lake4Toff φ (sr2lagNTb lay) from hτ)
    rw [Nat.mul_add, Nat.mul_one] at hm
    have h2 : CLS + 1 + (1 + nb) * τ < H ∨ H + 41 ≤ CLS + 1 + (1 + nb) * τ := by
      rcases hCLSr.2 with h | h
      · left; omega
      · right; omega
    rw [fr30 _ (by omega) h2 (by omega)]
    exact hpop0 τ hτ
  case hsg =>
    intro τ hτ r hr
    have hm := Nat.mul_le_mul_left (1 + nb) (show τ + 1 ≤ sr2lake4Toff φ (sr2lagNTb lay) from hτ)
    rw [Nat.mul_add, Nat.mul_one] at hm
    have h2 : CLS + 1 + (1 + nb) * τ + 1 + r < H ∨ H + 41 ≤ CLS + 1 + (1 + nb) * τ + 1 + r := by
      rcases hCLSr.2 with h | h
      · left; omega
      · right; omega
    rw [fr30 _ (by omega) h2 (by omega)]
    exact hsg0 τ hτ r hr
  case hCR =>
    intro τ hτ
    rw [fr31 ((sr2lakat1GP φ H PB A0 REL numR numJ nP).A6 + τ) (by omega) (Or.inr (by omega)) (by omega)]
    rw [tCR τ hτ, sr2lake3_labCR φ π v₀ j₀ hτ]; rfl
  case hCJ =>
    intro τ hτ
    rw [fr31 ((sr2lakat1GP φ H PB A0 REL numR numJ nP).A7 + τ) (by omega) (Or.inr (by omega)) (by omega)]
    rw [tCJ τ hτ, sr2lake3_labCJ φ π v₀ j₀ hτ]; rfl
  case hSB =>
    intro τ hτ
    rw [fr32 (SB + τ) (by omega) (Or.inr (by omega)) (by omega)]
    exact hSBt τ (by omega)
  case hPV =>
    intro t ht
    rw [fr32 (PV + t) (by omega) (Or.inr (by omega)) (by omega), hPVt t (by omega), sr2lakat8_ps00]
  case hPJ =>
    intro t ht
    rw [fr32 (PJ + t) (by omega) (Or.inr (by omega)) (by omega), hPJt t (by omega), sr2lakat8_ps00]
  case hTC =>
    intro t ht
    rw [fr31 ((sr2lakat1GP φ H PB A0 REL numR numJ nP).A4 + t) (by omega) (Or.inr (by omega)) (by omega)]
    exact tTC t ht
  case hTZ =>
    intro t ht
    rw [fr31 ((sr2lakat1GP φ H PB A0 REL numR numJ nP).A5 + t) (by omega) (Or.inr (by omega)) (by omega)]
    exact tTZ t ht
  case hRC =>
    intro c hc k hk
    have hlt : c * (lay.FT + lay.OT) + k < sr2lagNTb lay * (lay.FT + lay.OT) := sr2lakat8_idx_lt hc hk
    rw [fr32 (RC + (c * (lay.FT + lay.OT) + k)) (by omega) (Or.inr (by omega)) (by omega), hRCt _ hlt,
      sr2lakat2_tabDs_idx _ _ _ _ _ _ hk]
    exact congrArg (Nat.cast : ℕ → ℤ) (sr2lake3_ds_RC φ c k _ (by omega))
  case hRI =>
    intro c hc k hk
    have hlt : c * (lay.FT + lay.OT) + k < sr2lagNTb lay * (lay.FT + lay.OT) := sr2lakat8_idx_lt hc hk
    rw [fr32 (RI + (c * (lay.FT + lay.OT) + k)) (by omega) (Or.inr (by omega)) (by omega), hRIt _ hlt,
      sr2lakat2_tabDs_idx _ _ _ _ _ _ hk]
    exact congrArg (Nat.cast : ℕ → ℤ) (sr2lake3_ds_RI φ _ c k _ (by omega))
  case hPC =>
    intro c hc k hk
    have hlt : c * (lay.FS + lay.OS) + k < sr2lagNTb lay * (lay.FS + lay.OS) := sr2lakat8_idx_lt hc hk
    rw [fr32 (PC + (c * (lay.FS + lay.OS) + k)) (by omega) (Or.inr (by omega)) (by omega), hPCt _ hlt,
      sr2lakat2_tabDs_idx _ _ _ _ _ _ hk]
    exact congrArg (Nat.cast : ℕ → ℤ) (sr2lake3_ds_PC φ _ c k _ (by omega))
  case hPI =>
    intro c hc k hk
    have hlt : c * (lay.FS + lay.OS) + k < sr2lagNTb lay * (lay.FS + lay.OS) := sr2lakat8_idx_lt hc hk
    rw [fr32 (PI + (c * (lay.FS + lay.OS) + k)) (by omega) (Or.inr (by omega)) (by omega), hPIt _ hlt,
      sr2lakat2_tabDs_idx _ _ _ _ _ _ hk]
    exact congrArg (Nat.cast : ℕ → ℤ) (sr2lake3_ds_PI φ _ c k (by omega))
  case hINV =>
    exact sr2lakat2_inv_sa (fun i hi => hINVt i (by omega))
  case hCRr =>
    exact ⟨by omega, Or.inr (by omega)⟩
  case hCJr =>
    exact ⟨by omega, Or.inr (by omega)⟩
  case hSBr =>
    exact ⟨by omega, Or.inr (by omega)⟩
  case hPVr =>
    exact ⟨by omega, by omega⟩
  case hPJr =>
    exact ⟨by omega, by omega⟩
  case hTCr =>
    exact ⟨by omega, by omega⟩
  case hTZr =>
    exact ⟨by omega, by omega⟩
  case hRCr =>
    exact ⟨by omega, by omega⟩
  case hRIr =>
    exact ⟨by omega, by omega⟩
  case hPCr =>
    exact ⟨by omega, by omega⟩
  case hPIr =>
    exact ⟨by omega, by omega⟩
  case hINVr =>
    exact ⟨by omega, by omega⟩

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
# Corrected concrete composition (`ModSr2LayAffineKindRamTuAT8d`)

Prefix `sr2lakat8`. Agent AT8. `sr2lakat8_meets` = `sr2lakat3_meets` with `sr2lakat8RbPost` in `hGb`, `hGc`, post.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 16000000 in
/-- **The concrete composition** of groups 1, 2a, 2b, 2c at `p := sr2lakat3PP ..`.  The group
hypotheses `hGa hGb hGc` are the outputs of `sr2lakat3_ga_of_g1`, `sr2lakat3_gb_of_g1a`,
`sr2lakat3_gc_of_g1ab` (with their arithmetic hypotheses) at the posts of the earlier groups;
`Rc` is the post of group 2c. -/
theorem sr2lakat8_meets {lim : Limits} {P : Program} {pg d x1 pa pb pc : ℕ}
    (hpg : P[pg]? = some (sr2lakat3Body x1 pa pb pc))
    {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (v₀ : Fin numR) (j₀ : Fin numJ) (ed : ℕ → ℕ → ℕ) {μ0 : ℕ → ℤ}
    {H PB A0 REL EDG CLS POOL nb nE nV nJ : ℕ} {T1 Ta Tb Tc : ℕ}
    {Rc : (ℕ → ℤ) → ℤ → (ℕ → ℤ) → Prop}
    (hd : d < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word) (h9 : 9 ≤ lim.space)
    (hfin : (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).fin ≤ PB)
    (hPB : PB ≤ lim.space) (hEDGs : EDG < lim.space)
    (hC2 : ((CLS + 2 : ℕ) : ℤ) ≤ lim.word) (hnb : ((1 + nb : ℕ) : ℤ) ≤ lim.word)
    (hU : ((2 ^ lay.UT * (numR / lay.tgtW + 1) : ℕ) : ℤ) ≤ lim.word)
    (hZX : ((17 ^ lay.dZ * 17 ^ lay.dX : ℕ) : ℤ) ≤ lim.word)
    (hS : ((2 ^ lay.US * (nP / lay.srcW + 1) : ℕ) : ℤ) ≤ lim.word)
    (hZ1 : ((17 ^ lay.dZ * 17 ^ lay.dX * lay.labT : ℕ) : ℤ) ≤ lim.word)
    (hZ2 : ((17 ^ lay.dZ * 17 ^ lay.dX * lay.labT * lay.labS : ℕ) : ℤ) ≤ lim.word)
    (hZ3 : ((17 ^ lay.dZ * 17 ^ lay.dX * lay.labT * lay.labS * lay.labT : ℕ) : ℤ) ≤ lim.word)
    (hHA : H + 41 ≤ A0) (hEDGh : EDG < H ∨ H + 41 ≤ EDG) (hEDGA : EDG < A0)
    (hEDG0 : μ0 EDG = (nE : ℤ))
    (hnVe : nV = sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ))
    (hnJe : nJ = sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ))
    (hAP : (sr2lakat1GP φ H PB A0 REL numR numJ nP).End ≤ PB)
    (D : Sr2lakat2GbD) (hD : D = sr2lakat3D φ π v₀ j₀ ed)
    (hG1 : Meets lim P x1 (d + 1) (sr2lakat1GP φ H PB A0 REL numR numJ nP).args μ0 T1
      (sr2lakat1GrpR φ (sr2lakat1GP φ H PB A0 REL numR numJ nP) numR numJ nP μ0))
    (hGa : ∀ μ1 r1,
      sr2lakat1GrpR φ (sr2lakat1GP φ H PB A0 REL numR numJ nP) numR numJ nP μ0 r1 μ1 →
      Meets lim P pa (d + 1) (sr2lakat2GaArgs H PB REL
        (sr2lakat1GP φ H PB A0 REL numR numJ nP).A1 (sr2lakat1GP φ H PB A0 REL numR numJ nP).A2
        (sr2lakat1GP φ H PB A0 REL numR numJ nP).A3 (sr2lakat1GP φ H PB A0 REL numR numJ nP).A6
        (sr2lakat1GP φ H PB A0 REL numR numJ nP).A7
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).RC
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).RI
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PC
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PI
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PV
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PJ
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).SB (sr2lagNTb lay)
        (lay.FT + lay.OT) (lay.FS + lay.OS) lay.OT lay.FT lay.OS lay.FS (sr2lakat1NT φ)) μ1 Ta
      (sr2lakat3RaPost H PB
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).RC
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).RI
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PC
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PI
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PV
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PJ
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).SB (sr2lagNTb lay)
        (lay.FT + lay.OT) (lay.FS + lay.OS) lay.OT lay.FT lay.OS lay.FS (sr2lakat1NT φ)
        (sr2lake4Rel φ) (sr2lake3TRv φ) (fun c s => sr2lake3DSt φ c s (lay.FT + lay.OT))
        (sr2lake3SNv φ) (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ μ1))
    (hGb : ∀ μ1 r1 μ2 r2,
      sr2lakat1GrpR φ (sr2lakat1GP φ H PB A0 REL numR numJ nP) numR numJ nP μ0 r1 μ1 →
      sr2lakat3RaPost H PB
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).RC
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).RI
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PC
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PI
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PV
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PJ
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).SB (sr2lagNTb lay)
        (lay.FT + lay.OT) (lay.FS + lay.OS) lay.OT lay.FT lay.OS lay.FS (sr2lakat1NT φ)
        (sr2lake4Rel φ) (sr2lake3TRv φ) (fun c s => sr2lake3DSt φ c s (lay.FT + lay.OT))
        (sr2lake3SNv φ) (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ μ1 r2 μ2 →
      Meets lim P pb (d + 1)
        (sr2lakat3IdxB.map (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).G) μ2 Tb
        (sr2lakat8RbPost D H PB
          (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).INV
          (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).KI
          (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).ER
          (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).EN
          (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).E9 nE μ2))
    (hGc : ∀ μ1 r1 μ2 r2 μ3 r3,
      sr2lakat1GrpR φ (sr2lakat1GP φ H PB A0 REL numR numJ nP) numR numJ nP μ0 r1 μ1 →
      sr2lakat3RaPost H PB
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).RC
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).RI
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PC
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PI
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PV
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PJ
        (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).SB (sr2lagNTb lay)
        (lay.FT + lay.OT) (lay.FS + lay.OS) lay.OT lay.FT lay.OS lay.FS (sr2lakat1NT φ)
        (sr2lake4Rel φ) (sr2lake3TRv φ) (fun c s => sr2lake3DSt φ c s (lay.FT + lay.OT))
        (sr2lake3SNv φ) (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ μ1 r2 μ2 →
      sr2lakat8RbPost D H PB
          (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).INV
          (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).KI
          (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).ER
          (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).EN
          (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).E9 nE μ2 r3 μ3 →
      Meets lim P pc (d + 1)
        (sr2lakat3IdxC.map (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).G)
        μ3 Tc (Rc μ3)) :
    Meets lim P pg d (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).args μ0
      (T1 + Ta + Tb + Tc + 1000)
      (sr2lakat3Post (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ)
        (sr2lakat1GrpR φ (sr2lakat1GP φ H PB A0 REL numR numJ nP) numR numJ nP μ0)
        (sr2lakat3RaPost H PB
          (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).RC
          (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).RI
          (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PC
          (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PI
          (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PV
          (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PJ
          (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).SB (sr2lagNTb lay)
          (lay.FT + lay.OT) (lay.FS + lay.OS) lay.OT lay.FT lay.OS lay.FS (sr2lakat1NT φ)
          (sr2lake4Rel φ) (sr2lake3TRv φ) (fun c s => sr2lake3DSt φ c s (lay.FT + lay.OT))
          (sr2lake3SNv φ) (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ)
        (fun μ2 => sr2lakat8RbPost D H PB
          (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).INV
          (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).KI
          (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).ER
          (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).EN
          (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).E9 nE μ2) Rc) := by

  have hA0e : A0 ≤ (sr2lakat1GP φ H PB A0 REL numR numJ nP).End := by
    show A0 ≤ A0 + (sr2lagNTb lay + 1) + sr2lagNTb lay * (lay.FT + lay.OT) +
      sr2lagNTb lay * (lay.FS + lay.OS) + sr2lagNTb lay * (lay.FS + lay.OS) + sr2lakat1NT φ +
      sr2lakat1NT φ + sr2lakat1NT φ + sr2lakat1NT φ
    omega
  have hEDGPB : EDG < PB := by omega
  refine sr2lakat3_chain hpg (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ) hd hsw h9 hfin hPB hEDGs hC2 hnb hU hZX hS hZ1 hZ2 hZ3 ?_ ?_ ?_
    (fun μ1 r1 hr => sr2lakat3_meets_idxA (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ) (hGa μ1 r1 hr))
    (fun μ1 r1 μ2 r2 h1 h2 => hGb μ1 r1 μ2 r2 h1 h2)
    (fun μ1 r1 μ2 r2 μ3 r3 h1 h2 h3 => hGc μ1 r1 μ2 r2 μ3 r3 h1 h2 h3)
  · -- hR1
    intro r μ1 hr
    obtain ⟨-, t0, -, -, -, -, -, -, -, hf⟩ := hr
    refine ⟨?_, ?_⟩
    · have := t0 (sr2lagNTb lay) (by omega)
      exact this
    · show μ1 EDG = (nE : ℤ)
      rw [hf EDG hEDGPB (by
        rcases hEDGh with h | h
        · exact Or.inl h
        · exact Or.inr (le_trans (Nat.add_le_add_left (by norm_num) H) h)) (Or.inl hEDGA)]
      exact hEDG0
  · -- hRa
    intro μ1 r μ2 hE hr
    obtain ⟨-, -, -, -, -, hPVt, hPJt, -, hf⟩ := hr
    refine ⟨?_, ?_, ?_⟩
    · show μ2 EDG = (nE : ℤ)
      rw [hf EDG hEDGPB hEDGh (Or.inl (by
        show EDG < (sr2lakat1GP φ H PB A0 REL numR numJ nP).End
        omega))]
      exact hE
    · show μ2 ((sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PV + sr2lakat1NT φ) = (nV : ℤ)
      have := hPVt (sr2lakat1NT φ) (by omega)
      rw [this, sr2lakat3_ps00, hnVe]
    · show μ2 ((sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PJ + sr2lakat1NT φ) = (nJ : ℤ)
      have := hPJt (sr2lakat1NT φ) (by omega)
      rw [this, sr2lakat3_ps00, hnJe]
  · -- hG1
    show Meets lim P x1 (d + 1) ((List.range 18).map (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).G) μ0 T1 _
    rw [Sr2lakat3P.idx1]; exact hG1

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
# Affine wTups prep: the ER/EN/E9 bridges (`ModSr2LayAffineKindRamTuAT7a`)

Prefix `sr2lakat7`. Agent AT7. Links the group-2b table values (`sr2lakat2ErV`, EN, `sr2lake3E9V`)
to the labelled edge table `sr2lkrtEd` of `lab = sr2lagLab φ π v₀ j₀`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lakat7_rwV_congr {gC gC' gI gI' : ℕ → ℕ} {WR U w num u pre : ℕ}
    (h : ∀ k < WR, gC k = gC' k ∧ gI k = gI' k) :
    sr2lake3RwV gC gI WR U w num u pre = sr2lake3RwV gC' gI' WR U w num u pre := by
  unfold sr2lake3RwV
  have e1 : ∑ k ∈ range WR, (1 - gC k) = ∑ k ∈ range WR, (1 - gC' k) :=
    sum_congr rfl fun k hk => by rw [(h k (mem_range.1 hk)).1]
  have e2 : ∑ k ∈ range WR, (1 - gC k) * (u.testBit (U + k)).toNat * 2 ^ gI k =
      ∑ k ∈ range WR, (1 - gC' k) * (u.testBit (U + k)).toNat * 2 ^ gI' k :=
    sum_congr rfl fun k hk => by rw [(h k (mem_range.1 hk)).1, (h k (mem_range.1 hk)).2]
  rw [e1, e2]

/-- The corrected EN value (`num = nP`). -/
def sr2lakat7EnV {numJ nP : ℕ} (π : Fin numJ → Fin nP) (ed : ℕ → ℕ → ℕ) (cc : ℕ → ℕ)
    (gSD gSN : ℕ → ℕ → ℕ) (WS OS FS US srcW i : ℕ) : ℕ :=
  sr2lake3RwV (sr2lakat2Dg 2 WS OS FS gSD gSD (cc (ed i 4)))
    (sr2lakat2Dg 3 WS OS FS gSD gSN (cc (ed i 4))) WS US srcW nP (sr2lakat2Pool π (ed i 1))
    (ed i 1 / nP * (2 ^ US * (nP / srcW + 1)))

section Br

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
  (v₀ : Fin numR) (j₀ : Fin numJ)

/-- Edge hypothesis: the tuple of the edge is listed, with the edge's base tuple. -/
def Sr2lakat7Eb (x : Sr2lcEdge numR numJ nP) : Prop :=
  (sr2lagLab φ π v₀ j₀).etup x < sr2lake4Toff φ (sr2lagNTb lay) ∧
    sr2lagTbAt φ ((sr2lagLab φ π v₀ j₀).etup x) =
      sr2lagTbOfPair φ x.1.val (π x.2.1).val x.2.2.1.val x.2.2.2.val

theorem sr2lakat7_tb {x : Sr2lcEdge numR numJ nP} (h : Sr2lakat7Eb φ π v₀ j₀ x) :
    sr2lagTbOf lay (sr2lake3CodeOf φ ((sr2lagLab φ π v₀ j₀).etup x)) =
      sr2lagTbOfPair φ x.1.val (π x.2.1).val x.2.2.1.val x.2.2.2.val := by
  rw [← h.2, sr2lake3_tbAt φ h.1]

/-- **ER is `erow`.** -/
theorem sr2lakat7_er_eq (ed : ℕ → ℕ → ℕ) {x : Sr2lcEdge numR numJ nP} {q : ℕ}
    (h : Sr2lakat7Eb φ π v₀ j₀ x) (h4 : ed q 4 = (sr2lagLab φ π v₀ j₀).etup x)
    (h2 : ed q 2 = x.2.2.1.val) :
    sr2lakat2ErV ed (sr2lake3CodeOf φ) (sr2lake4Rel φ) (sr2lake3TRv φ) (lay.FT + lay.OT)
      lay.OT lay.FT lay.UT lay.tgtW numR q = (sr2lagLab φ π v₀ j₀).erow x := by
  unfold sr2lakat2ErV
  rw [h4, h2]
  have hT := sr2lakat7_tb φ π v₀ j₀ h
  set c := sr2lake3CodeOf φ ((sr2lagLab φ π v₀ j₀).etup x) with hc
  have key := sr2lake3_rwV_row φ (sr2lagTbOf lay c) numR x.2.2.1.val
  rw [hT] at key
  have hC : ∀ k < lay.FT + lay.OT, sr2lakat2Dg 0 (lay.FT + lay.OT) lay.OT lay.FT (sr2lake4Rel φ)
      (sr2lake4Rel φ) c k = (sr2lake3TC φ (sr2lagTbOf lay c) k).toNat := fun k hk => by
    unfold sr2lakat2Dg
    exact sr2lake3_ds_RC φ c k _ (by omega)
  have hI : ∀ k < lay.FT + lay.OT, sr2lakat2Dg 1 (lay.FT + lay.OT) lay.OT lay.FT (sr2lake3TRv φ)
      (sr2lake3TRv φ) c k = sr2lake3TI φ (sr2lagTbOf lay c) k := fun k hk => by
    unfold sr2lakat2Dg
    exact sr2lake3_ds_RI φ _ c k _ (by omega)
  rw [sr2lakat7_rwV_congr (gC' := fun k => (sr2lake3TC φ (sr2lagTbOf lay c) k).toNat)
    (gI' := sr2lake3TI φ (sr2lagTbOf lay c)) (fun k hk => ⟨hC k hk, hI k hk⟩), hT]
  rw [Nat.add_comm lay.FT lay.OT]
  exact key

/-- **EN is `ename`** (for the corrected EN value with `num = nP`). -/
theorem sr2lakat7_en_eq (ed : ℕ → ℕ → ℕ) {x : Sr2lcEdge numR numJ nP} {q : ℕ}
    (h : Sr2lakat7Eb φ π v₀ j₀ x) (h4 : ed q 4 = (sr2lagLab φ π v₀ j₀).etup x)
    (h1 : ed q 1 = x.2.1.val) :
    sr2lakat7EnV π ed (sr2lake3CodeOf φ) (fun c s => sr2lake3DSt φ c s (lay.FT + lay.OT))
      (sr2lake3SNv φ) (lay.FS + lay.OS) lay.OS lay.FS lay.US lay.srcW q =
      (sr2lagLab φ π v₀ j₀).ename x := by
  unfold sr2lakat7EnV
  rw [h4, h1]
  have hT := sr2lakat7_tb φ π v₀ j₀ h
  set c := sr2lake3CodeOf φ ((sr2lagLab φ π v₀ j₀).etup x) with hc
  have hp : sr2lakat2Pool π x.2.1.val = (π x.2.1).val := by
    simp [sr2lakat2Pool, x.2.1.isLt]
  have key := sr2lake3_rwV_name φ (sr2lagTbOf lay c) nP x.2.1.val (π x.2.1).val
  rw [hT] at key
  have hC : ∀ k < lay.FS + lay.OS, sr2lakat2Dg 2 (lay.FS + lay.OS) lay.OS lay.FS
      (fun c s => sr2lake3DSt φ c s (lay.FT + lay.OT)) (fun c s => sr2lake3DSt φ c s (lay.FT + lay.OT))
      c k = (sr2lake3SC φ (sr2lagTbOf lay c) k).toNat := fun k hk => by
    unfold sr2lakat2Dg
    exact sr2lake3_ds_PC φ (lay := lay) _ c k _ (by omega)
  have hI : ∀ k < lay.FS + lay.OS, sr2lakat2Dg 3 (lay.FS + lay.OS) lay.OS lay.FS
      (fun c s => sr2lake3DSt φ c s (lay.FT + lay.OT)) (sr2lake3SNv φ)
      c k = sr2lake3SI φ (sr2lagTbOf lay c) k := fun k hk => by
    unfold sr2lakat2Dg
    exact sr2lake3_ds_PI φ _ c k (by omega)
  rw [sr2lakat7_rwV_congr (gC' := fun k => (sr2lake3SC φ (sr2lagTbOf lay c) k).toNat)
    (gI' := sr2lake3SI φ (sr2lagTbOf lay c)) (fun k hk => ⟨hC k hk, hI k hk⟩), hT, hp]
  rw [Nat.add_comm lay.FS lay.OS]
  exact key

end Br

/-- **E9 is the core's edge word.** `er`, `en`, `sb`, `cj`, `pool` are the group-2b / prefix tables,
read through their bridges. -/
theorem sr2lakat7_e9_eq {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP)
    (lab : Sr2lvtLab numR numJ nP) (lst : List (Sr2lcEdge numR numJ nP)) (ed : ℕ → ℕ → ℕ)
    (er en sb cj pool : ℕ → ℕ)
    (hcls : ∀ (x : Fin numR) (a : Fin nP), (F.cls (x, a)).val = x.val * nP + a.val)
    {q f : ℕ} (hq : q < lst.length) (hf : f < 9)
    (h0 : ed q 0 = lst[q].1.val) (h1 : ed q 1 = lst[q].2.1.val) (h2 : ed q 2 = lst[q].2.2.1.val)
    (h3 : ed q 3 = lst[q].2.2.2.val) (h4 : ed q 4 = lab.etup lst[q])
    (hsb : sb (lab.etup lst[q]) = sr2lkrtSB lab (lab.etup lst[q]))
    (hcj : cj (lab.etup lst[q]) = lab.cJ (lab.etup lst[q]))
    (her : er q = lab.erow lst[q]) (hen : en q = lab.ename lst[q])
    (hpool : pool (ed q 1) = (π lst[q].2.1).val) :
    sr2lake3E9V ed sb cj er en pool nP q f = sr2lkrtEd π F lab lst q f := by
  unfold sr2lake3E9V sr2lkrtEd
  rw [dif_pos hq]
  generalize lst[q] = x at *
  obtain ⟨v', j, v, a⟩ := x
  simp only [sr2lkrtEw, sr2lkrtSlot, sr2lkrtSl] at *
  rw [h1] at hpool
  interval_cases f <;> simp [h0, h1, h2, h3, h4, hsb, hcj, her, hen, hpool, hcls]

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
# Affine wTups prep: the prep post from the table facts (`ModSr2LayAffineKindRamTuAT7b`)

Prefix `sr2lakat7`. Agent AT7.

* `ModSr2LayAffineKindRamTuAT7a`: `Sr2lakat7Eb φ π v₀ j₀ x` (edge `x` has `etup x < Toff` and
  `TbAt (etup x) = TbOfPair ..`; from `sr2latl_edge_tb` for `x ∈ sr2lcEdges`), `sr2lakat7_er_eq`
  (`sr2lakat2ErV ed (CodeOf φ) (Rel φ) (TRv φ) (FT+OT) OT FT UT tgtW numR q = lab.erow x` given
  `ed q 4 = etup x`, `ed q 2 = x.2.2.1`), `sr2lakat7EnV` (= `sr2lakat2EnV` with `num := nP`; AT8's
  `sr2lakat8EnV` should be the same term) and `sr2lakat7_en_eq` (= `lab.ename x`, given `ed q 4 = etup x`,
  `ed q 1 = x.2.1`; `gSD = fun c s => DSt φ c s (FT+OT)`, `gSN = SNv φ`, `WS = FS+OS`),
  `sr2lakat7_e9_eq` (generic: `sr2lake3E9V ed sb cj er en pool nP q f = sr2lkrtEd π F lab lst q f`).
  (The existing `sr2lakat2EnV` uses `numJ` for `num`: WRONG, see AT8.)
* THIS FILE: `sr2lakat7_post`, the affine analogue of `sr2lkrtaT_post`: table facts (abstract
  functions `ed er en sb cj pool pop sg` with bridge hypotheses) => `Sr2lake3sPost lim csr π F lab μ TUP RB BND TC`
  for `lab = sr2lagLab φ π v₀ j₀`, with `REC = JOFA + vPS lab.cJ nT`, EDG := E9. VOF/JOF need NO bridge
  (the AT3 group-2c post already states them as `(lab.vOf τ ρ).val`, `(lab.jOf τ ρ).val`).

Hypotheses (layout): `TUP + 1 + 16 nT <= E9`, `SIGA = E9 + 9 |lst|`, `TTA = SIGA + nT nb`,
`VOFA = TTA + 8 nT`, `JOFA = VOFA + vPS cR nT`, `lab.nT = nT`; `hTE : TEnd csr lab lst REC <= BND` with
`REC = JOFA + vPS cJ nT` (so with `BND = PARB` all tables lie below `PARB`), `hTEs` (`<= lim.space`), `hTC`,
`hfr : ∀ a < TUP, μ a = μ0 a`. No other layout assumption (no `PB`, `A0`, `EDG`/`CLS` locations).

To instantiate from the AT3 chain post (`sr2lakat3Post .. Rb Rc`): `hE9` from `RbPost` (`D.e9 i`,
`D = sr2lakat3D ..`; after AT8's fix `ed er en` := `D.ed D.er (sr2lakat8En D)`; `sb := fun t => tPsV cR cJ 1 t`,
`cj := lab.cJ`, `pool := sr2lakat2Pool π`); `her`/`hen` by `sr2lakat7_er_eq`/`_en_eq` from
`hed' : ed q 0..4 = lst[q] fields, lab.etup lst[q]` (the wEdges table words); `hsb` by `sr2lakat7_sb_eq`;
`hpool` by `simp [sr2lakat2Pool]`; `hsg htt hvf hjf` are literally the 2c post (with `pop`, `sg` the CLS
table, `hpop`, `hsgv` its identification: `pop τ = lab.pop τ`, `sg τ r = (lab.sig τ).getD r 0`);
`hsl : (lab.sig τ).length = nb` (`nb = lay.nTy`, `simp [sr2lagLab]`); `hRB` the result block.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light Finset

variable {numR numI numJ w nP : ℕ}

theorem sr2lakat7_ps_succ_le (f : ℕ → ℕ) {τ n : ℕ} (h : τ < n) :
    sr2lake3vPS f τ + f τ ≤ sr2lake3vPS f n := by
  unfold sr2lake3vPS
  rw [← Finset.sum_range_succ]
  exact Finset.sum_le_sum_of_subset (by intro x hx; simp at hx ⊢; omega)


theorem sr2lakat7_sb_eq (lab : Sr2lvtLab numR numJ nP) (τ : ℕ) :
    sr2lake3tPsV lab.cR lab.cJ 1 τ = sr2lkrtSB lab τ := by
  simp [sr2lake3tPsV, sr2lkrtSB]

set_option maxHeartbeats 8000000 in
/-- **The prep post** from the table facts (affine analogue of `sr2lkrtaT_post`). -/
theorem sr2lakat7_post {lim : Limits} {inst : SrListInst numR numI numJ w} {μ0 μ : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP)
    {lay : Sr2lakLay} (φ : Sr2lakDig lay) (v₀ : Fin numR) (j₀ : Fin numJ)
    (lst : List (Sr2lcEdge numR numJ nP)) (hnd : lst.Nodup)
    (hset : lst.toFinset = sr2lcEdges inst π F)
    (hlab : Sr2lvtLabOK inst π F (sr2lagLab φ π v₀ j₀))
    (hcls : ∀ (x : Fin numR) (a : Fin nP), (F.cls (x, a)).val = x.val * nP + a.val)
    {nT nb : ℕ} (hnT : (sr2lagLab φ π v₀ j₀).nT = nT)
    (hsl : ∀ τ < nT, ((sr2lagLab φ π v₀ j₀).sig τ).length = nb)
    (hEb : ∀ x ∈ lst, Sr2lakat7Eb φ π v₀ j₀ x)
    {TUP RB BND TC E9 SIGA TTA VOFA JOFA : ℕ}
    (hE9lo : TUP + 1 + 16 * nT ≤ E9) (hSIGA : SIGA = E9 + 9 * lst.length)
    (hTTA : TTA = SIGA + nT * nb) (hVOFA : VOFA = TTA + 8 * nT)
    (hJOFA : JOFA = VOFA + sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR nT)
    -- the edge table, ER, EN, SB, CJ, POOL as functions
    (ed : ℕ → ℕ → ℕ) (er en sb cj pool : ℕ → ℕ)
    (hE9 : ∀ i < lst.length * 9, μ (E9 + i) =
      (sr2lake3E9V ed sb cj er en pool nP (i / 9) (i % 9) : ℕ))
    (hed' : ∀ q (hq : q < lst.length), ed q 0 = lst[q].1.val ∧ ed q 1 = lst[q].2.1.val ∧
      ed q 2 = lst[q].2.2.1.val ∧ ed q 3 = lst[q].2.2.2.val ∧
      ed q 4 = (sr2lagLab φ π v₀ j₀).etup lst[q])
    (her : ∀ q (hq : q < lst.length), er q = (sr2lagLab φ π v₀ j₀).erow lst[q])
    (hen : ∀ q (hq : q < lst.length), en q = (sr2lagLab φ π v₀ j₀).ename lst[q])
    (hsb : ∀ τ < nT, sb τ = sr2lkrtSB (sr2lagLab φ π v₀ j₀) τ)
    (hcj : ∀ τ < nT, cj τ = (sr2lagLab φ π v₀ j₀).cJ τ)
    (hpool : ∀ q (hq : q < lst.length), pool (ed q 1) = (π lst[q].2.1).val)
    -- SIG, TT, VOF, JOF
    {pop : ℕ → ℕ} {sg : ℕ → ℕ → ℕ}
    (hpop : ∀ τ < nT, pop τ = (sr2lagLab φ π v₀ j₀).pop τ)
    (hsgv : ∀ τ < nT, ∀ r < nb, sg τ r = ((sr2lagLab φ π v₀ j₀).sig τ).getD r 0)
    (hsg : ∀ i < nT * nb, μ (SIGA + i) = (sg (i / nb) (i % nb) : ℤ))
    (htt : ∀ i < 8 * nT, μ (TTA + i) = (sr2lake3tTtV nb VOFA JOFA SIGA pop
      (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR) (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ)
      (fun t => sr2lake3tPsV (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ 1 t)
      (i % 8) (i / 8) : ℤ))
    (hvf : ∀ τ < nT, ∀ ρ < (sr2lagLab φ π v₀ j₀).cR τ,
      μ (VOFA + (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR τ + ρ)) =
        (((sr2lagLab φ π v₀ j₀).vOf τ ρ).val : ℤ))
    (hjf : ∀ τ < nT, ∀ ρ < (sr2lagLab φ π v₀ j₀).cJ τ,
      μ (JOFA + (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ τ + ρ)) =
        (((sr2lagLab φ π v₀ j₀).jOf τ ρ).val : ℤ))
    (hRB : μ RB = (lst.length : ℤ) ∧ μ (RB + 1) = (E9 : ℤ) ∧
      μ (RB + 2) = ((JOFA + sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ nT : ℕ) : ℤ) ∧
      μ (RB + 3) = (sr2lkrtSB (sr2lagLab φ π v₀ j₀) nT : ℤ) ∧ μ (RB + 4) = (nT : ℤ) ∧
      μ (RB + 5) = (TTA : ℤ))
    (hEw : ∀ q < lst.length, ∀ f < 9,
      (sr2lkrtEd π F (sr2lagLab φ π v₀ j₀) lst q f : ℤ) ≤ lim.word)
    (hTE : sr2lkrtTEnd csr (sr2lagLab φ π v₀ j₀) lst
      (JOFA + sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ nT) ≤ BND)
    (hTEs : sr2lkrtTEnd csr (sr2lagLab φ π v₀ j₀) lst
      (JOFA + sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ nT) ≤ lim.space)
    (hTC : sr2lkrtCoreT csr (sr2lagLab φ π v₀ j₀) lst ≤ TC)
    (hfr : ∀ a < TUP, μ a = μ0 a) :
    Sr2lake3sPost lim csr π F (sr2lagLab φ π v₀ j₀) μ TUP RB BND TC := by
  have hn := hnT
  have hlt : ∀ x ∈ lst, (sr2lagLab φ π v₀ j₀).etup x < nT := fun x hx =>
    hn ▸ (hlab x (by rw [← hset]; simpa using hx)).1
  have hE9' : ∀ q < lst.length, ∀ f < 9, μ (E9 + 9 * q + f) =
      (sr2lkrtEd π F (sr2lagLab φ π v₀ j₀) lst q f : ℤ) := by
    intro q hq f hf
    have hi : 9 * q + f < lst.length * 9 := by omega
    have h1 := hE9 (9 * q + f) hi
    have e1 : (9 * q + f) / 9 = q := by omega
    have e2 : (9 * q + f) % 9 = f := by omega
    rw [e1, e2] at h1
    obtain ⟨a0, a1, a2, a3, a4⟩ := hed' q hq
    have h2 := sr2lakat7_e9_eq π F (sr2lagLab φ π v₀ j₀) lst ed er en sb cj pool hcls hq hf a0 a1 a2
      a3 a4 (hsb _ (hlt _ (List.getElem_mem hq))) (hcj _ (hlt _ (List.getElem_mem hq)))
      (her q hq) (hen q hq) (hpool q hq)
    rw [show E9 + 9 * q + f = E9 + (9 * q + f) by ring, h1, h2]
  have hT : ∀ τ < nT, ∀ w < 8, μ (TTA + 8 * τ + w) = (sr2lake3tTtV nb VOFA JOFA SIGA pop
      (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR) (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ)
      (fun t => sr2lake3tPsV (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ 1 t) w τ : ℤ) := by
    intro τ hτ w hw
    have h := htt (8 * τ + w) (by omega)
    have e1 : (8 * τ + w) % 8 = w := by omega
    have e2 : (8 * τ + w) / 8 = τ := by omega
    rw [e1, e2] at h
    rw [show TTA + 8 * τ + w = TTA + (8 * τ + w) by ring]; exact h
  have hvle : ∀ τ < nT, sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR τ + (sr2lagLab φ π v₀ j₀).cR τ ≤
      sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR nT := fun τ h => sr2lakat7_ps_succ_le _ h
  have hjle : ∀ τ < nT, sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ τ + (sr2lagLab φ π v₀ j₀).cJ τ ≤
      sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ nT := fun τ h => sr2lakat7_ps_succ_le _ h
  have hnbn : ∀ τ < nT, nb * τ + nb ≤ nT * nb := fun τ h => by
    rw [Nat.mul_comm nb τ]; nlinarith
  have hE9le : E9 ≤ E9 + 9 * lst.length := by omega
  have hz1 : 0 ≤ sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR nT := Nat.zero_le _
  have hz2 : 0 ≤ sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ nT := Nat.zero_le _
  refine ⟨lst, E9, JOFA + sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ nT, TTA,
    fun τ => VOFA + sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR τ,
    fun τ => JOFA + sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ τ, fun τ => SIGA + nb * τ,
    ⟨hnd, hset, ⟨?_, by omega⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, hTE, hTEs, hTC, hfr⟩
  · rw [hn]; exact hE9lo
  · intro q hq f hf
    exact ⟨hE9' q hq f hf, hEw q hq f hf⟩
  · rw [hn]; have := Nat.zero_le (nT * nb); omega
  · rw [hn]; omega
  · intro τ hτ
    rw [hn] at hτ
    have c0 := hT τ hτ 0 (by norm_num)
    have c1 := hT τ hτ 1 (by norm_num)
    have c2 := hT τ hτ 2 (by norm_num)
    have c3 := hT τ hτ 3 (by norm_num)
    have c4 := hT τ hτ 4 (by norm_num)
    have c5 := hT τ hτ 5 (by norm_num)
    have c6 := hT τ hτ 6 (by norm_num)
    have c7 := hT τ hτ 7 (by norm_num)
    simp only [sr2lake3tTtV] at c0 c1 c2 c3 c4 c5 c6 c7
    norm_num at c0 c1 c2 c3 c4 c5 c6 c7
    refine ⟨?_, c1, c2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [c0, hpop τ hτ]
    · rw [c3]; push_cast; ring
    · rw [c4]; push_cast; ring
    · rw [c5]; push_cast; ring
    · rw [c6, hsl τ hτ]
    · rw [c7, sr2lakat7_sb_eq]
  · intro τ hτ
    rw [hn] at hτ
    refine ⟨by omega, ?_, fun ρ hρ => ?_⟩
    · have := hvle τ hτ; omega
    · have := hvf τ hτ ρ hρ
      rw [← add_assoc] at this; exact this
  · intro τ hτ
    rw [hn] at hτ
    refine ⟨by omega, ?_, fun ρ hρ => ?_⟩
    · have := hjle τ hτ; omega
    · have := hjf τ hτ ρ hρ
      rw [← add_assoc] at this; exact this
  · intro τ hτ
    rw [hn] at hτ
    have hl := hsl τ hτ
    refine ⟨by omega, ?_, fun q hq => ?_⟩
    · rw [hl]; have := hnbn τ hτ; omega
    · have hq' : q < nb := by rw [← hl]; exact hq
      have h1 := hsg (nb * τ + q) (by have := hnbn τ hτ; omega)
      have e1 : (nb * τ + q) / nb = τ := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hq']; simp
      have e2 : (nb * τ + q) % nb = q := by
        rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hq'
      rw [e1, e2, hsgv τ hτ q hq'] at h1
      rw [show SIGA + nb * τ + q = SIGA + (nb * τ + q) by ring, h1]
      simp [List.getElem?_eq_getElem hq]
  · refine fun s hs => ?_
    interval_cases s
    · simpa using hRB.1
    · simpa using hRB.2.1
    · simpa using hRB.2.2.1
    · simpa [hn] using hRB.2.2.2.1
    · simpa [hn] using hRB.2.2.2.2.1
    · simpa using hRB.2.2.2.2.2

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
# Corrected group 1+2a -> 2b transfer (`ModSr2LayAffineKindRamTuAT8b`)

Prefix `sr2lakat8`. Agent AT8. `sr2lakat8_gb_of_g1a` = `sr2lakat3_gb_of_g1a` with the corrected EN stage
(`sr2lakat8_gb_meets`): hKn `nP/srcW`, hWN `D.nP`, post uses `sr2lakat8En`/`sr2lakat8E9`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 16000000 in
theorem sr2lakat8_gb_of_g1a {lim : Limits} {P : Program}
    {pg d ixF ixI ixR ixN ix9 pI qI pR qR pN qN p9 q9 iDiv iPow iLog : ℕ}
    {H PB INV KI ER EN E9 nE POOL EDG RC RI PC PI SB Bu Bi K B Bu' Bi' K' B' B9 A0 REL PV PJ nC nT : ℕ}
    {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (v₀ : Fin numR) (j₀ : Fin numJ) (ed : ℕ → ℕ → ℕ) (D : Sr2lakat2GbD)
    (hD : D = sr2lakat3D φ π v₀ j₀ ed) (hnC : nC = sr2lagNTb lay) (hnT : nT = sr2lakat1NT φ) {μ0 μ1 μ2 : ℕ → ℤ} {r1 r2 : ℤ}
    (hR1 : sr2lakat1GrpR φ (sr2lakat1GP φ H PB A0 REL numR numJ nP) numR numJ nP μ0 r1 μ1)
    (hRa : sr2lakat3RaPost H PB RC RI PC PI PV PJ SB (sr2lagNTb lay) (lay.FT + lay.OT)
      (lay.FS + lay.OS) lay.OT lay.FT lay.OS lay.FS (sr2lakat1NT φ) (sr2lake4Rel φ)
      (sr2lake3TRv φ) (fun c s => sr2lake3DSt φ c s (lay.FT + lay.OT)) (sr2lake3SNv φ)
      (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ μ1 r2 μ2)
    (hRCe : RC = (sr2lakat1GP φ H PB A0 REL numR numJ nP).End)
    (hRIe : RI = RC + sr2lagNTb lay * (lay.FT + lay.OT))
    (hPCe : PC = RI + sr2lagNTb lay * (lay.FT + lay.OT))
    (hPIe : PI = PC + sr2lagNTb lay * (lay.FS + lay.OS))
    (hPVe : PV = PI + sr2lagNTb lay * (lay.FS + lay.OS))
    (hPJe : PJ = PV + (sr2lakat1NT φ + 1)) (hSBe : SB = PJ + (sr2lakat1NT φ + 1))
    (hINVe : INV = SB + (sr2lakat1NT φ + 1))
    (hHA : H + 41 ≤ A0) (hAP : (sr2lakat1GP φ H PB A0 REL numR numJ nP).End ≤ PB)
    (hEDA : EDG + 1 + 5 * nE ≤ A0) (hPOA : POOL + D.numJ ≤ A0)
    (hpool0 : ∀ j (hj : j < D.numJ), μ0 (POOL + j) = ((D.π ⟨j, hj⟩).val : ℤ))
    (hed0 : ∀ q < nE, ∀ t < 5, μ0 (EDG + 1 + 5 * q + t) = (D.ed q t : ℤ) ∧ D.ed q t ≤ B9)
    (hpg : P[pg]? = some (sr2lakat8GbBody ixF ixI ixR ixN ix9))
    (hxF : P[ixF]? = some sr2lkrtFillBody)
    (hxI : P[ixI]? = some (sr2lake3sStBody pI 3)) (hpI : P[pI]? = some (sr2lake3ScatBody qI))
    (hqI : P[qI]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3vIvE))
    (hxR : P[ixR]? = some (sr2lake3sStBody pR 11)) (hpR : P[pR]? = some (sr2lake3FillBody qR))
    (hqR : P[qR]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3ErE))
    (hxN : P[ixN]? = some (sr2lake3sStBody pN 11)) (hpN : P[pN]? = some (sr2lake3FillBody qN))
    (hqN : P[qN]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3EnE))
    (hx9 : P[ix9]? = some (sr2lake3sStBody p9 7)) (hp9 : P[p9]? = some (sr2lake3FillBody q9))
    (hq9 : P[q9]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3E9E))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) 
    
    (hKI : KI = (D.numJ / D.nP + 1) * D.nP) (hER : ER = INV + KI) (hEN : EN = ER + nE)
    (hE9 : E9 = EN + nE) (hEnd : E9 + nE * 9 ≤ PB) (hHI : H + 41 ≤ INV) (hnP : 1 ≤ D.nP)
    
    (hPOr : POOL + D.numJ ≤ INV ∧ (POOL + D.numJ ≤ H ∨ H + 41 ≤ POOL))
    
    (hEDr : EDG + 1 + 5 * nE ≤ INV ∧ (EDG + 1 + 5 * nE ≤ H ∨ H + 41 ≤ EDG))
     
     
     
    
    
    
    
    
    
    
    
    (hedT : ∀ q < nE, D.ed q 4 < nT) (hccC : ∀ t < nT, D.cc t < nC)
    (hed1 : ∀ q < nE, D.ed q 1 < D.numJ)
    (hBIe : ∀ c < nC, ∀ k < D.WR, sr2lakat2Dg 1 D.WR D.OT D.FT D.gTR D.gTR c k ≤ Bi)
    (hxBe : ∀ i < nE, D.ed i 2 < 2 ^ Bu ∧ D.ed i 2 ≤ B ∧ D.ed i 4 ≤ B ∧ D.cc (D.ed i 4) ≤ B ∧
      D.cc (D.ed i 4) * D.WR ≤ B)
    (hUBe : D.UT + D.WR + 1 ≤ Bu)
    (hKe : (2 ^ D.UT * (D.numR / D.tgtW + 1) + B) * 2 ^ D.WR + D.WR * 2 ^ Bi ≤ K)
    (hwe : 1 ≤ D.tgtW)
    (hBIn : ∀ c < nC, ∀ k < D.WS, sr2lakat2Dg 3 D.WS D.OS D.FS D.gSD D.gSN c k ≤ Bi')
    (hxBn : ∀ i < nE, sr2lakat2Pool D.π (D.ed i 1) < 2 ^ Bu' ∧ sr2lakat2Pool D.π (D.ed i 1) ≤ B' ∧
      D.ed i 1 ≤ B' ∧ D.ed i 4 ≤ B' ∧ D.cc (D.ed i 4) ≤ B' ∧ D.cc (D.ed i 4) * D.WS ≤ B')
    (hUBn : D.US + D.WS + 1 ≤ Bu')
    (hKn : (B' * (2 ^ D.US * (D.nP / D.srcW + 1)) + (2 ^ D.US * (D.nP / D.srcW + 1) + B')) *
      2 ^ D.WS + D.WS * 2 ^ Bi' ≤ K')
    (hwn : 1 ≤ D.srcW)
    (hB9 : ∀ q < nE, D.sb (D.ed q 4) + D.er q * D.cj (D.ed q 4) + sr2lakat8En D q ≤ B9 ∧ D.er q ≤ B9 ∧
      D.cj (D.ed q 4) ≤ B9 ∧ D.ed q 0 * D.nP + sr2lakat2Pool D.π (D.ed q 1) ≤ B9 ∧
      D.ed q 2 * D.nP + D.ed q 3 ≤ B9)
    (hnP9 : D.nP ≤ B9)
    (hsp1 : PB + sr2lake3vIvD ≤ lim.space) (hspE : PB + sr2lakat2ErD ≤ lim.space)
    (hspN : PB + sr2lakat2EnD ≤ lim.space) (hsp9 : PB + sr2lakat2E9D ≤ lim.space)
    (hWI : ((lim.space + 16 * (D.numJ + D.nP + 8) : ℕ) : ℤ) ≤ lim.word)
    (hWE : ((lim.space + 32 * (K + 2 * 2 ^ Bu + 2 ^ Bi + Bi + D.numR + D.tgtW + nE + 4 * B + B +
      D.WR + D.UT + Bu + D.nP + 8) : ℕ) : ℤ) ≤ lim.word)
    (hWN : ((lim.space + 32 * (K' + 2 * 2 ^ Bu' + 2 ^ Bi' + Bi' + D.nP + D.srcW + nE + 4 * B' + B' +
      D.WS + D.US + Bu' + D.nP + 8) : ℕ) : ℤ) ≤ lim.word)
    (hW9 : ((lim.space + 16 * (B9 + nE * 9 + 20) : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    :
    Meets lim P pg d (sr2lakat2GbArgs H PB INV KI ER EN E9 nE POOL D.numJ D.nP EDG (sr2lakat1GP φ H PB A0 REL numR numJ nP).A4 RC RI PC PI
      D.WR D.UT D.tgtW D.numR D.WS D.US D.srcW SB (sr2lakat1GP φ H PB A0 REL numR numJ nP).A7) μ2
      (sr2lakat2Tot (sr2lakat8GbSt ixF ixI ixR ixN ix9)
        (sr2lakat8GbTs KI nE D.numJ D.nP D.WR D.UT D.tgtW D.numR D.WS D.US D.srcW Bu Bi Bu' Bi' B')
        0 5)
      (fun r μ' => r = 0 ∧
        (∀ i < KI, μ' (INV + i) = (sr2lake3InvM D.π D.numJ (i / D.nP) (i % D.nP) : ℤ)) ∧
        (∀ i < nE, μ' (ER + i) = (D.er i : ℤ)) ∧ (∀ i < nE, μ' (EN + i) = (sr2lakat8En D i : ℤ)) ∧
        (∀ i < nE * 9, μ' (E9 + i) = sr2lakat8E9 D i) ∧
        ∀ x < PB, (x < H ∨ H + 41 ≤ x) → (x < INV ∨ E9 + nE * 9 ≤ x) → μ' x = μ2 x) := by
  subst hD hnC hnT
  obtain ⟨-, t0, tTR, tSD, tSN, tTC, tTZ, tCR, tCJ, hf1⟩ := hR1
  obtain ⟨-, hRCt, hRIt, hPCt, hPIt, hPVt, hPJt, hSBt, hf2⟩ := hRa
  have hA1 : (sr2lakat1GP φ H PB A0 REL numR numJ nP).A1 = A0 + (sr2lagNTb lay + 1) := rfl
  have hA2 : (sr2lakat1GP φ H PB A0 REL numR numJ nP).A2 = (sr2lakat1GP φ H PB A0 REL numR numJ nP).A1 + sr2lagNTb lay * (lay.FT + lay.OT) := rfl
  have hA3 : (sr2lakat1GP φ H PB A0 REL numR numJ nP).A3 = (sr2lakat1GP φ H PB A0 REL numR numJ nP).A2 + sr2lagNTb lay * (lay.FS + lay.OS) := rfl
  have hA4 : (sr2lakat1GP φ H PB A0 REL numR numJ nP).A4 = (sr2lakat1GP φ H PB A0 REL numR numJ nP).A3 + sr2lagNTb lay * (lay.FS + lay.OS) := rfl
  have hA5 : (sr2lakat1GP φ H PB A0 REL numR numJ nP).A5 = (sr2lakat1GP φ H PB A0 REL numR numJ nP).A4 + sr2lakat1NT φ := rfl
  have hA6 : (sr2lakat1GP φ H PB A0 REL numR numJ nP).A6 = (sr2lakat1GP φ H PB A0 REL numR numJ nP).A5 + sr2lakat1NT φ := rfl
  have hA7 : (sr2lakat1GP φ H PB A0 REL numR numJ nP).A7 = (sr2lakat1GP φ H PB A0 REL numR numJ nP).A6 + sr2lakat1NT φ := rfl
  have hEnd1 : (sr2lakat1GP φ H PB A0 REL numR numJ nP).End = (sr2lakat1GP φ H PB A0 REL numR numJ nP).A7 + sr2lakat1NT φ := rfl
  have fr0 : ∀ x, x < PB → (x < H ∨ H + 41 ≤ x) → x < A0 → μ2 x = μ0 x := fun x hx h1 h2 => by
    rw [hf2 x hx h1 (Or.inl (by omega)), hf1 x hx (by
      rcases h1 with h | h
      · exact Or.inl h
      · exact Or.inr (le_trans (Nat.add_le_add_left (by norm_num) H) h)) (Or.inl h2)]
  have fr1 : ∀ x, x < PB → (x < H ∨ H + 41 ≤ x) → x < RC → μ2 x = μ1 x := fun x hx h1 h2 =>
    hf2 x hx h1 (Or.inl h2)
  apply sr2lakat8_gb_meets (nC := sr2lagNTb lay) (nT := sr2lakat1NT φ)
    (TC := (sr2lakat1GP φ H PB A0 REL numR numJ nP).A4)
    (CJ := (sr2lakat1GP φ H PB A0 REL numR numJ nP).A7) (D := sr2lakat3D φ π v₀ j₀ ed) (μ0 := μ2)
  case hpg => exact hpg
  case hxF => exact hxF
  case hxI => exact hxI
  case hpI => exact hpI
  case hqI => exact hqI
  case hxR => exact hxR
  case hpR => exact hpR
  case hqR => exact hqR
  case hxN => exact hxN
  case hpN => exact hpN
  case hqN => exact hqN
  case hx9 => exact hx9
  case hp9 => exact hp9
  case hq9 => exact hq9
  case hdiv => exact hdiv
  case hpow => exact hpow
  case hlog => exact hlog
  case hpool =>
    intro j hj
    have h1 : POOL + j < A0 := by omega
    have h2 : POOL + j < H ∨ H + 41 ≤ POOL + j := by
      rcases hPOr.2 with h | h
      · left; omega
      · right; omega
    rw [fr0 (POOL + j) (by omega) h2 h1]
    exact hpool0 j hj
  case hed =>
    intro q hq t ht
    have h1 : EDG + 1 + 5 * q + t < A0 := by omega
    have h2 : EDG + 1 + 5 * q + t < H ∨ H + 41 ≤ EDG + 1 + 5 * q + t := by
      rcases hEDr.2 with h | h
      · left; omega
      · right; omega
    rw [fr0 (EDG + 1 + 5 * q + t) (by omega) h2 h1]
    exact hed0 q hq t ht
  case hTC =>
    intro t ht
    rw [fr1 ((sr2lakat1GP φ H PB A0 REL numR numJ nP).A4 + t) (by omega) (Or.inr (by omega)) (by omega)]
    exact tTC t ht
  case hSB =>
    intro t ht
    exact hSBt t (by omega)
  case hCJ =>
    intro t ht
    rw [fr1 ((sr2lakat1GP φ H PB A0 REL numR numJ nP).A7 + t) (by omega) (Or.inr (by omega)) (by omega)]
    show _ = (((sr2lagLab φ π v₀ j₀).cJ t : ℕ) : ℤ)
    rw [tCJ t ht, sr2lake3_labCJ φ π v₀ j₀ ht]; rfl
  case hRC =>
    exact hRCt
  case hRI =>
    exact hRIt
  case hPC =>
    exact hPCt
  case hPI =>
    exact hPIt
  case hTCr =>
    exact ⟨by omega, Or.inr (by omega)⟩
  case hSBr =>
    exact ⟨by omega, Or.inr (by omega)⟩
  case hCJr =>
    exact ⟨by omega, Or.inr (by omega)⟩
  case hRCr =>
    show H + 41 ≤ RC ∧ RC + sr2lagNTb lay * (lay.FT + lay.OT) ≤ INV
    exact ⟨by omega, by omega⟩
  case hRIr =>
    show H + 41 ≤ RI ∧ RI + sr2lagNTb lay * (lay.FT + lay.OT) ≤ INV
    exact ⟨by omega, by omega⟩
  case hPCr =>
    show H + 41 ≤ PC ∧ PC + sr2lagNTb lay * (lay.FS + lay.OS) ≤ INV
    exact ⟨by omega, by omega⟩
  case hPIr =>
    show H + 41 ≤ PI ∧ PI + sr2lagNTb lay * (lay.FS + lay.OS) ≤ INV
    exact ⟨by omega, by omega⟩
  case hKI => exact hKI
  case hER => exact hER
  case hEN => exact hEN
  case hE9 => exact hE9
  case hEnd => exact hEnd
  case hHI => exact hHI
  case hnP => exact hnP
  case hPOr => exact hPOr
  case hEDr => exact hEDr
  case hedT => exact hedT
  case hccC => exact hccC
  case hed1 => exact hed1
  case hBIe => exact hBIe
  case hxBe => exact hxBe
  case hUBe => exact hUBe
  case hKe => exact hKe
  case hwe => exact hwe
  case hBIn => exact hBIn
  case hxBn => exact hxBn
  case hUBn => exact hUBn
  case hKn => exact hKn
  case hwn => exact hwn
  case hB9 => exact hB9
  case hnP9 => exact hnP9
  case hsp1 => exact hsp1
  case hspE => exact hspE
  case hspN => exact hspN
  case hsp9 => exact hsp9
  case hWI => exact hWI
  case hWE => exact hWE
  case hWN => exact hWN
  case hW9 => exact hW9
  case hsw => exact hsw
  case hd => exact hd

end APSPResearch.Modular.SharedRows

end
end

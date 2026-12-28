module

public import Submission.M147
public import Submission.M195
public meta import Submission.M3
public import Submission.M349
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
# Dense visible kind RAM: the wTups adapter hypothesis from the spec (`ModSr2LayVisKindDenseRamTuS`)

Prefix `sr2lvkdtu`. **`sr2lvkdtu_ad`**: the adapter hypothesis `Sr2lvkdtuAd` of the dense core
(ModSr2LayVisKindDenseRamTuC) from the provisional adapter statement `Sr2lvkptuSpec`
(ModSr2LayVisKindProjRamTuS), via the shared glue `sr2lvkptu_glue`, at the dense geometry
`G.par X` (`G = sr2lvkdGeoOf L W N es`, `X = sr2lveWordN φ`) with `Wb = sr2lvkdwfWb G numR numJ
nP`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The dense family's tuple system in the adapter's form. -/
theorem sr2lvkdtu_tups (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    (φ : Fin ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt) → Fin 2)
    (ξ : ℕ → ZMod (2 ^ w)) :
    (sr2lvkdFam S L W η N es inst π rd).tups φ ξ =
      if h : 0 < numR ∧ 0 < numJ then
        sr2lvtTups inst π (sr2lvgFrame ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ))
          (sr2lvkdEnt L W η N es) (sr2lvkdT L W η N es) (numR := numR) π) rd ξ
          (sr2lvlLab ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ))
            (fun l₁ l₂ => (sr2lvkdGeoOf L W N es).sig (sr2lveWordN φ l₁) (sr2lveWordN φ l₂))
            π ⟨0, h.1⟩ ⟨0, h.2⟩)
      else [] := rfl

/-- The dense family's frame. -/
theorem sr2lvkdtu_frame (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    (φ : Fin ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt) → Fin 2) :
    (sr2lvkdFam S L W η N es inst π rd).frame φ =
      sr2lvgFrame ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) (sr2lvkdEnt L W η N es)
        (sr2lvkdT L W η N es) (numR := numR) π := rfl

/-- **The dense stored crossing counts are words.** -/
theorem sr2lvkdtu_sigw (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (N : ℕ) (es : List ℕ)
    (word : ℕ → ℕ) {Wb : ℕ} {B : ℤ}
    (hwb : ((sr2lvkdGeoOf L W N es).par word).nK + ((sr2lvkdGeoOf L W N es).par word).NF +
      ((sr2lvkdGeoOf L W N es).par word).NO ≤ Wb)
    (hB : ((2 ^ (8 * Wb + 2 * L.nb + 32) : ℕ) : ℤ) ≤ B) :
    ∀ l₁ < 2 ^ ((sr2lvkdGeoOf L W N es).par word).nK,
      ∀ l₂ < 2 ^ ((sr2lvkdGeoOf L W N es).par word).nK, ∀ r < L.nb,
      ((((fun l₁ l₂ => (sr2lvkdGeoOf L W N es).sig (word l₁) (word l₂)) : ℕ → ℕ → List ℕ) l₁ l₂).getD r 0 : ℤ) ≤ B := by
  intro l₁ _ l₂ _ r hr
  have hsum := (sr2lvkdGeoOf L W N es).sigma_eq word l₁ l₂
  have hle := sr2lvkptsw_sigma_le ((sr2lvkdGeoOf L W N es).par word)
    ((sr2lvkdGeoOf L W N es).par_ok word) l₁ l₂
  have h1 : ((sr2lvkdGeoOf L W N es).sig (word l₁) (word l₂)).getD r 0 ≤
      ((sr2lvkdGeoOf L W N es).sig (word l₁) (word l₂)).sum := by
    unfold Sr2lvkdGeo.sig
    rw [List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_ofFn, List.sum_ofFn]
    exact Finset.single_le_sum (f := fun j => (sr2lvkdGeoOf L W N es).sigJ (word l₁) (word l₂) j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨r, hr⟩ : Fin L.nb))
  have h3 : Wb < 2 ^ Wb := Nat.lt_two_pow_self
  have h4 : 2 ^ Wb ≤ 2 ^ (8 * Wb + 2 * L.nb + 32) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : ((((sr2lvkdGeoOf L W N es).sig (word l₁) (word l₂)).getD r 0 : ℕ) : ℤ) ≤
      ((2 ^ (8 * Wb + 2 * L.nb + 32) : ℕ) : ℤ) := by
    exact_mod_cast h1.trans (by omega : _ ≤ 2 ^ (8 * Wb + 2 * L.nb + 32))
  exact h5.trans hB

set_option maxHeartbeats 4000000 in
/-- **The dense adapter hypothesis from the spec.** -/
theorem sr2lvkdtu_ad {S : Sr2NodeSpec} {L : Sr2LaySpec} (W : Fin L.nb → Sr2VisWord) {η : ℚ}
    {N : ℕ} {es : List ℕ} {lim lim' : Limits} {Q : Program} {iA d : ℕ}
    {TA EB Scr : Sr2lvgPar → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hS : Sr2lvkptuSpec lim' Q iA d TA EB Scr)
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {π : Fin numJ → Fin nP} {POOL SLOTS PH TUP PB : ℕ}
    (φ : Fin ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt) → Fin 2)
    (ξ : ℕ → ZMod (2 ^ w))
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS TUP)
    (hph : Sr2lcPhasesAt μ PH
      ((sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).frame φ).nCls ξ)
    (hPH : PH + ((sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).frame φ).nCls ≤ TUP)
    (hEB : TUP + EB ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) L.nb
      (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) numR numI numJ nP w inst.capA inst.capB ≤ PB)
    (hsp : PB + sr2lvkdtLen L.nb + sr2lvkdgpLen (sr2lvkdGeoOf L W N es) +
      Scr ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) L.nb
        (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) numR numI numJ nP w inst.capA inst.capB ≤
        lim'.space)
    (hsent : TUP + 2 ^ (w + 1) ≤ lim'.space)
    (hw1 : ((2 ^ (8 * sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP + 2 * L.nb + 32) : ℕ) : ℤ) +
      lim'.space ≤ lim'.word)
    (hw2 : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim'.word)
    (hw3 : ((numR + numJ + numI + 2 ^ w : ℕ) : ℤ) ≤ lim'.word) (hd : d + 12 < lim'.depth) :
    Sr2lvkdtuAd L W N es lim' Q iA d csr POOL SLOTS PH TUP PB φ
      ((sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).tups φ ξ)
      (TA ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) L.nb
        (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) numR numI numJ nP w inst.capA inst.capB) := by
  intro μ' hag hPL hTabs
  obtain ⟨t5, t6, t7, t8, t9⟩ := hTabs
  have hdec := hpre.pool.2.1
  rw [sr2lvkdtu_frame S L W η N es inst π] at hph hPH
  rw [sr2lvkdtu_tups S L W η N es inst π]
  have hLen : sr2lvkdgpLen (sr2lvkdGeoOf L W N es) = 11 + sr2lvkdtlTT (sr2lvkdGeoOf L W N es).nT
      (sr2lvkdGeoOf L W N es).NF (sr2lvkdGeoOf L W N es).NO +
      (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).nT * L.nb +
      ((sr2lvkdGeoOf L W N es).Bt + 1) * ((sr2lvkdGeoOf L W N es).Bt + 1) := rfl
  have hTT : sr2lvkdtlTT (sr2lvkdGeoOf L W N es).nT (sr2lvkdGeoOf L W N es).NF
      (sr2lvkdGeoOf L W N es).NO = 2 * ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NF) +
        2 * ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NO) := rfl
  have hgK : 2 ^ ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)).nK =
    (sr2lvkdGeoOf L W N es).nT := rfl
  have hgF : ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)).NF =
    (sr2lvkdGeoOf L W N es).NF := rfl
  have hgO : ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)).NO =
    (sr2lvkdGeoOf L W N es).NO := rfl
  have hgk : ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)).nK =
    (sr2lvkdGeoOf L W N es).nK := rfl
  have hBt : (sr2lvkdGeoOf L W N es).Bt =
    (sr2lvkdGeoOf L W N es).NF + (sr2lvkdGeoOf L W N es).NO := rfl
  have eWb : sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP = (sr2lvkdGeoOf L W N es).nK +
      (sr2lvkdGeoOf L W N es).Bt + Nat.log2 (numR + numJ + nP) + 1 := rfl
  have hn1 : numR + numJ + nP < 2 ^ (Nat.log2 (numR + numJ + nP) + 1) := Nat.lt_log2_self
  have hn2 : 2 ^ (Nat.log2 (numR + numJ + nP) + 1) ≤
      2 ^ sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP :=
    Nat.pow_le_pow_right (by norm_num) (by rw [eWb]; omega)
  have hF : 0 < numR ∧ 0 < numJ →
      (sr2lkrlEdgeList inst π ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ))).toFinset =
      sr2lcEdges inst π (sr2lvgFrame ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ))
        (sr2lvkdEnt L W η N es) (sr2lvkdT L W η N es) (numR := numR) π) :=
    fun _ => (sr2lkrl_edgeList_ok inst π _ ((sr2lvkdGeoOf L W N es).par_ok _) _ _).2
  refine (sr2lvkptu_glue (N := N) (SLOTS := SLOTS) (ξ := ξ) hS csr hpre.room hpre.pool.1
    hpre.pool_below hph hPH (fun a ha => hag a (Or.inl ha)) (fun x a => rfl) hF
    (fun h => sr2lvl_lab_ok inst π _ ((sr2lvkdGeoOf L W N es).par_ok _) (sr2lvkdEnt L W η N es)
      (sr2lvkdT L W η N es) _ ⟨0, h.1⟩ ⟨0, h.2⟩ hdec)
    hPL t5 t6 t7 t8 t9 (by rw [hLen]; omega) (by rw [hgK, hgF, hgO, hLen, hTT]; omega)
    ⟨by omega, by omega, by omega⟩
    ((sr2lvkdGeoOf L W N es).par_ok _) (by rw [hgk, hgF, hgO, eWb, hBt]; omega) (by omega)
    (by omega) (by omega) (hEB.trans (Nat.le_add_right _ _)) le_rfl hsp hsent hw1
    (sr2lvkdtu_sigw L W N es (sr2lveWordN φ) (Wb := sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) (B := lim'.word) (by rw [hgk, hgF, hgO, eWb, hBt]; omega)
      (by have := hw1; have h0 : (0 : ℤ) ≤ lim'.space := Nat.cast_nonneg _; linarith))
    hw2 hw3 hd).mono le_rfl ?_
  rintro r μ'' ⟨TEND, h1, h2, h3, h4, h5⟩
  exact ⟨TEND, h1, h2, h3.trans hEB, h4, h5⟩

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
# Dense wTups: the run bundle from the adapter statement (`ModSr2LayVisKindDenseRamTuD1`)

Prefix `sr2lvkdtuD`. Dense twin of ProjRamTuJ/TuI. **`sr2lvkdtuD_run`**: `Sr2lvkdtuRun` from the adapter
statement `hS` (at `base + 13`), the polynomial bound `hP` of `EB + Scr`, and an instance-free time bound
`TAu` of the adapter time at the contract's instances.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The degree constant of the dense adapter size `M`. -/
noncomputable def sr2lvkdtuDa (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ :=
  sr2lvkdszK L + sr2lvkdszB L W + 1

set_option maxHeartbeats 4000000 in
/-- **The size of the dense adapter call**: `M ≤ 4(nb+1) T^{6a+3}`. -/
theorem sr2lvkdtuD_M {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
    {numR numI numJ w nP : ℕ} (hP1 : nP ≤ numJ + 1) :
    2 ^ sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP * (L.nb + 1) * (numI + 1) * 2 ^ w ≤
      4 * (L.nb + 1) * (N + numR + numI + numJ + 2 ^ w + 1) ^ (6 * sr2lvkdtuDa L W + 3) := by
  set G := sr2lvkdGeoOf L W N es with hG
  obtain ⟨T, hT⟩ : ∃ T, T = N + numR + numI + numJ + 2 ^ w + 1 := ⟨_, rfl⟩
  rw [← hT]
  have h2w : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hT2 : 2 ≤ T := by omega
  have hNT : N + 1 ≤ T := by omega
  have hK := sr2lvkdsz_nK hL W hdom
  have hB := sr2lvkdsz_Bt hL W hdom
  have h1 : 2 ^ G.nK ≤ T ^ sr2lvkdszK L :=
    (Nat.pow_le_pow_right (by norm_num) hK).trans
      ((sr2lvkdwb_pow_log N _).trans (Nat.pow_le_pow_left hNT _))
  have h2 : 2 ^ G.Bt ≤ T ^ sr2lvkdszB L W :=
    (Nat.pow_le_pow_right (by norm_num) hB).trans
      ((sr2lvkdwb_pow_log N _).trans (Nat.pow_le_pow_left hNT _))
  have h3 : 2 ^ (Nat.log2 (numR + numJ + nP) + 1) ≤ 6 * T := by
    rw [pow_succ]
    rcases Nat.eq_zero_or_pos (numR + numJ + nP) with h | h
    · rw [h]; simp; omega
    · have := Nat.log2_self_le (show numR + numJ + nP ≠ 0 by omega)
      omega
  have eWb : 2 ^ sr2lvkdwfWb G numR numJ nP =
      2 ^ G.nK * 2 ^ G.Bt * 2 ^ (Nat.log2 (numR + numJ + nP) + 1) := by
    unfold sr2lvkdwfWb; rw [show G.nK + G.Bt + Nat.log2 (numR + numJ + nP) + 1 = G.nK + G.Bt + (Nat.log2 (numR + numJ + nP) + 1) by ring, pow_add, pow_add]
  have hW : 2 ^ sr2lvkdwfWb G numR numJ nP ≤ T ^ sr2lvkdszK L * T ^ sr2lvkdszB L W * (6 * T) := by
    rw [eWb]; exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hI : numI + 1 ≤ T := by omega
  have hw : 2 ^ w ≤ T := by omega
  have step : 2 ^ sr2lvkdwfWb G numR numJ nP * (L.nb + 1) * (numI + 1) * 2 ^ w ≤
      T ^ sr2lvkdszK L * T ^ sr2lvkdszB L W * (6 * T) * (L.nb + 1) * T * T :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ hW) hI) hw
  have e1 : T ^ sr2lvkdszK L * T ^ sr2lvkdszB L W * (6 * T) * (L.nb + 1) * T * T =
      6 * (L.nb + 1) * T ^ (sr2lvkdszK L + sr2lvkdszB L W + 3) := by
    rw [pow_add, pow_add]; ring
  have hc : sr2lvkdszK L + sr2lvkdszB L W + 4 ≤ 6 * sr2lvkdtuDa L W + 3 := by
    unfold sr2lvkdtuDa; omega
  have hp : T ^ (sr2lvkdszK L + sr2lvkdszB L W + 4) ≤ T ^ (6 * sr2lvkdtuDa L W + 3) :=
    Nat.pow_le_pow_right (by omega) hc
  have e2 : T ^ (sr2lvkdszK L + sr2lvkdszB L W + 4) =
      T * T ^ (sr2lvkdszK L + sr2lvkdszB L W + 3) := by rw [pow_succ]; ring
  have q0 : 1 ≤ T ^ (sr2lvkdszK L + sr2lvkdszB L W + 3) := Nat.one_le_pow _ _ (by omega)
  have q1 : 2 * T ^ (sr2lvkdszK L + sr2lvkdszB L W + 3) ≤ T ^ (sr2lvkdszK L + sr2lvkdszB L W + 4) := by
    rw [e2]; exact Nat.mul_le_mul_right _ hT2
  refine step.trans ?_
  rw [e1]
  have : 2 * T ^ (sr2lvkdszK L + sr2lvkdszB L W + 3) ≤ T ^ (6 * sr2lvkdtuDa L W + 3) := q1.trans hp
  generalize T ^ (sr2lvkdszK L + sr2lvkdszB L W + 3) = u at this
  generalize T ^ (6 * sr2lvkdtuDa L W + 3) = v at this
  have h5 : 3 * u ≤ 2 * v := by omega
  nlinarith [Nat.zero_le L.nb]

section Defs
variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (cE kE : ℕ)

/-- The output-bound degree. -/
noncomputable def sr2lvkdtuDD0 : ℕ := (6 * sr2lvkdtuDa L W + 3) * kE

/-- The excess-bound constants. -/
def sr2lvkdtuDS2 : ℕ := sr2lvkptfCx cE L.nb * (4 * (L.nb + 1)) ^ (kE + 8)
noncomputable def sr2lvkdtuDK2 : ℕ := (6 * sr2lvkdtuDa L W + 3) * (kE + 8)

/-- **The need** of the dense wTups package. -/
noncomputable def sr2lvkdtuDNeed (ps : List ℕ) : Need :=
  ⟨0, polyBound (sr2lvkdwbS L W η) (sr2lvkdwbK L W) ps +
    polyBound (sr2lvkdtuDS2 L cE kE) (sr2lvkdtuDK2 L W kE) ps, 15⟩

end Defs

theorem sr2lvkdtuD_need_poly (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (cE kE : ℕ) :
    PolyNeedN (sr2lvkdtuDNeed L W η cE kE) := by
  refine ⟨sr2lvkdwbS L W η + sr2lvkdtuDS2 L cE kE + 4,
    sr2lvkdwbK L W + sr2lvkdtuDK2 L W kE, fun ps => ⟨Nat.zero_le _, ?_, ?_⟩⟩
  · show polyBound _ _ ps + polyBound _ _ ps ≤ polyBound _ _ ps
    have h1 := polyBound_mono (s := sr2lvkdwbS L W η) (k := sr2lvkdwbK L W)
      (s' := sr2lvkdwbS L W η + sr2lvkdtuDS2 L cE kE + 3)
      (k' := sr2lvkdwbK L W + sr2lvkdtuDK2 L W kE) (by omega) (by omega) ps
    have h2 := polyBound_mono (s := sr2lvkdtuDS2 L cE kE) (k := sr2lvkdtuDK2 L W kE)
      (s' := sr2lvkdwbS L W η + sr2lvkdtuDS2 L cE kE + 3)
      (k' := sr2lvkdwbK L W + sr2lvkdtuDK2 L W kE) (by omega) (by omega) ps
    have e := polyBound_mul (sr2lvkdwbS L W η + sr2lvkdtuDS2 L cE kE + 3) 1
      (sr2lvkdwbK L W + sr2lvkdtuDK2 L W kE) ps
    rw [show 1 + (sr2lvkdwbS L W η + sr2lvkdtuDS2 L cE kE + 3) =
      sr2lvkdwbS L W η + sr2lvkdtuDS2 L cE kE + 4 by ring] at e
    rw [← e]; simp only [pow_one]; omega
  · show 15 ≤ polyBound _ _ ps
    have := Light.one_le_polyBound 0 (sr2lvkdwbK L W + sr2lvkdtuDK2 L W kE) ps
    unfold polyBound at this ⊢
    simp only [pow_zero, one_mul] at this
    have h4 : 16 ≤ 2 ^ (sr2lvkdwbS L W η + sr2lvkdtuDS2 L cE kE + 4) := by
      have : 21000 ≤ sr2lvkdwbS L W η := by unfold sr2lvkdwbS; omega
      exact le_trans (by norm_num) (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 4 ≤ _ by omega))
    exact (by omega : 15 ≤ 2 ^ (sr2lvkdwbS L W η + sr2lvkdtuDS2 L cE kE + 4)).trans
      (Nat.le_mul_of_pos_right _ (by omega))

/-- The space bookkeeping, abstractly. -/
theorem sr2lvkdtuD_space_parts {PB Np tg XG XF Y P8 q nR nJ nI sp p1 p2 : ℕ}
    (hc1 : PB + Np + (p1 + p2) ≤ sp) (hcl : tg + XG + XF ≤ p1)
    (hX : Y + P8 + XF + 2 * q + (nR + nJ + nI + q) ≤ p2) :
    PB + tg + Y ≤ sp ∧ XG + (PB + tg + Y) ≤ sp ∧ XF + (PB + tg + Y) ≤ sp ∧
      P8 + (PB + tg + Y) ≤ sp ∧ 2 * q + (PB + tg + Y) ≤ sp ∧
      (nR + nJ + nI + q) + (PB + tg + Y) ≤ sp := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The size of the sources. -/
noncomputable def sr2lvkdtuDSA (S : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  srExpSizeExact N ((S.st (sr2lvkdXs N es)).R + η)

/-- The size of the targets. -/
noncomputable def sr2lvkdtuDSB (S : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η)

/-- The total time. -/
noncomputable def sr2lvkdtuDT (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (η : ℚ) (TAu : ℕ → List ℕ → ℕ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lvkdgpT (sr2lvkdGeoOf L W N es) + srLog2Steps (sr2lvkdtuDSA S η N es +
    sr2lvkdtuDSB S η N es + (sr2lvkdtuDSB S η N es + 1)) + TAu N es + 150

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
/-- **The run bundle** of the dense wTups package. -/
theorem sr2lvkdtuD_run {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord} {η : ℚ} (hη : 0 < η)
    {adc : ℕ → ℕ → List Stmt} {TA EB Scr : Sr2lvgPar → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    {cE kE : ℕ}
    (hS : ∀ (Q : Program) (nl base : ℕ), Sr2lvkdamAt Q nl (base + 13) (adc nl base) →
      ∀ (lim : Limits) (d : ℕ), Sr2lvkptuSpec lim Q (base + 13) d TA EB Scr)
    (hP : Sr2lvkptfPoly EB Scr cE kE) (TAu : ℕ → List ℕ → ℕ)
    (hTA : ∀ (N : ℕ) (es : List ℕ)
      (φ : Fin ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt) → Fin 2)
      (numR numI numJ w nP capA capB : ℕ), S.dom (es.map (srExchRate N)) →
        numR ≤ sr2lvkdtuDSA S η N es →
      numI ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A - (S.st (es.map (srExchRate N))).X + η) →
      numJ ≤ sr2lvkdtuDSB S η N es → nP ≤ numJ + 1 →
      capA ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A + η) →
      capB ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B + η) →
      2 ^ w ≤ 32 * srExpSizeExact N (S.w (es.map (srExchRate N))) →
      numJ ≤ nP * srExpSizeExact N ((S.w (es.map (srExchRate N))) -
        (S.st (es.map (srExchRate N))).G + η) →
      TA ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) L.nb
        (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) numR numI numJ nP w capA capB ≤ TAu N es) :
    Sr2lvkdtuRun S L W η adc (sr2lvkdtuDNeed L W η cE kE) (sr2lvkdtuDT S L W η TAu)
      (sr2lvkptfC0 L cE kE) (sr2lvkdtuDD0 L W kE) := by
  intro Q nl base hQ lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR PH TUP c d φ ξ hc hd
    hpre hpe hdig hFR hph hPH hseg hneed
  have hdom : S.dom (sr2lvkdXs N es) := hpre.dom
  obtain ⟨hR, hI, hJ, hCA, hCB⟩ := hpre.size
  have hord := hpre.ord.2
  obtain ⟨-, -, hJs, hP0, hP1, -, -, hSl⟩ := hpre.pool
  have hOK : (((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ))).OK := (sr2lvkdGeoOf L W N es).par_ok _
  have hwb : ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)).nK + ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)).NF +
      ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)).NO ≤ (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) := by
    show (sr2lvkdGeoOf L W N es).nK + (sr2lvkdGeoOf L W N es).NF + (sr2lvkdGeoOf L W N es).NO ≤ (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP)
    unfold sr2lvkdwfWb; show _ ≤ (sr2lvkdGeoOf L W N es).nK + ((sr2lvkdGeoOf L W N es).NF + (sr2lvkdGeoOf L W N es).NO) + _ + 1
    omega
  have hn1 : numR + numJ + nP < 2 ^ (Nat.log2 (numR + numJ + nP) + 1) := Nat.lt_log2_self
  have hn2 : 2 ^ (Nat.log2 (numR + numJ + nP) + 1) ≤ 2 ^ (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) :=
    Nat.pow_le_pow_right (by norm_num) (by unfold sr2lvkdwfWb; omega)
  have hPo := hP ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) L.nb (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) numR numI numJ nP w inst.capA inst.capB hOK hwb
    (by omega) (by omega) (by omega)
  have h2w : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hT1 : 1 ≤ N + numR + numI + numJ + 2 ^ w + 1 := Nat.le_add_left _ _
  have hM := sr2lvkdtuD_M hL W hdom (numR := numR) (numI := numI) (w := w) hP1
  have hEBc := sr2lvkptf_EB_le hPo hM hT1 hc hd
  have hsum : sr2lkrwSum (sr2lkrwPs N numR numI numJ w) = N + numR + numI + numJ + 2 ^ w + 1 := by
    simp [sr2lkrwSum]
  have hbnd : sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) =
      c * (N + numR + numI + numJ + 2 ^ w + 1) ^ d := by
    unfold sr2lkrwBnd; rw [hsum]
  obtain ⟨PB, hPB⟩ : ∃ x, x = TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) := ⟨_, rfl⟩
  have hEBb : EB ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) L.nb (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) numR numI numJ nP w inst.capA inst.capB +
      Scr ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) L.nb (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) numR numI numJ nP w inst.capA inst.capB ≤
      sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) := by
    rw [hbnd]; exact hEBc
  have hX2 := sr2lvkptf_X2_le cE kE (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) L.nb numR numI numJ w (by omega) (by omega)
  have hX2p := sr2lvkptf_X2_poly hX2 hM (sr2lvkptf_T_le_U N numR numI numJ w)
  have hX2e : sr2lvkptfX2 cE kE (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) L.nb numR numI numJ w =
      (cE * (2 ^ (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) * (L.nb + 1) * (numI + 1) * 2 ^ w) ^ kE + 2 ^ (w + 1)) +
      2 ^ (8 * (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) + 2 * L.nb + 32) + (2 * (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) + 3) * 2 ^ (2 * (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) + 2) + 2 * 2 ^ w +
      (numR + numJ + numI + 2 ^ w) := by
    unfold sr2lvkptfX2; ring
  obtain ⟨Y, hY⟩ : ∃ Y, Y = cE * (2 ^ (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) * (L.nb + 1) * (numI + 1) * 2 ^ w) ^ kE +
      2 ^ (w + 1) := ⟨_, rfl⟩
  rw [← hY] at hX2e
  have hScr : Scr ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) L.nb (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) numR numI numJ nP w inst.capA inst.capB ≤ Y := by
    have := hPo; rw [hY]; omega
  have hcl := sr2lvkdwb_cells hL W hη.le hdom (numR := numR) (numI := numI) (numJ := numJ)
    (w := w) (nP := nP) hP0 hP1
  unfold sr2lvkdwbX sr2lvkdwfLen at hcl
  have hc1 : TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lvkdqNp L.nb +
      (polyBound (sr2lvkdwbS L W η) (sr2lvkdwbK L W) [N, numR, numI, numJ, 2 ^ w] +
        polyBound (sr2lvkdtuDS2 L cE kE) (sr2lvkdtuDK2 L W kE) [N, numR, numI, numJ, 2 ^ w]) ≤
      lim.space := hneed.cells
  have hsw : (lim.space : ℤ) ≤ lim.word := hneed.space
  have hdp : dp + 15 ≤ lim.depth := hneed.depth
  rw [hX2e] at hX2p
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := sr2lvkdtuD_space_parts (PB := TUP + sr2lkrwBnd c d
    (sr2lkrwPs N numR numI numJ w)) (Np := sr2lvkdqNp L.nb) (tg := sr2lvkdtLen L.nb +
      sr2lvkdgpLen (sr2lvkdGeoOf L W N es)) (XG := sr2lvkdwbXG (sr2lvkdGeoOf L W N es)) (XF := sr2lvkdwbXF (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP)) (Y := Y)
    (P8 := 2 ^ (8 * (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) + 2 * L.nb + 32)) (q := 2 ^ w) hc1 (by omega)
    (by unfold sr2lvkdwbXF; exact hX2p)
  obtain ⟨Sp, hSp⟩ : ∃ x, x = TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) +
      (sr2lvkdtLen L.nb + sr2lvkdgpLen (sr2lvkdGeoOf L W N es)) + Y := ⟨_, rfl⟩
  rw [← hSp] at r1 r2 r3 r4 r5 r6
  have h0 : (0 : ℤ) ≤ (Sp : ℤ) := Nat.cast_nonneg _
  have hnW : ∀ x : ℕ, x + Sp ≤ lim.space → (x : ℤ) + (Sp : ℤ) ≤ lim.word := fun x hx => by
    have := (Nat.cast_le (α := ℤ)).2 hx
    push_cast at this
    linarith
  refine ⟨Sp, TA ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) L.nb (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) numR numI numJ nP w inst.capA inst.capB, r1,
    by omega, by omega, ?_, ?_, ?_, ?_⟩
  · have := hnW _ r2
    unfold sr2lvkdwbXG at this
    push_cast at this ⊢
    linarith
  · exact hnW _ r3
  · have hSp' := hS Q nl base hQ { lim with space := Sp } (dp + 2)
    refine sr2lvkdtu_ad W hSp' csr φ ξ hpre hph hPH ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only
      have := hnW _ r4
      push_cast at this ⊢; linarith
    · dsimp only
      have := hnW _ r5
      push_cast at this ⊢; linarith
    · dsimp only
      have := hnW _ r6
      push_cast at this ⊢; linarith
    · dsimp only; omega
  · have hR' : numR ≤ sr2lvkdtuDSA S η N es := hR
    have hJ' : numJ ≤ sr2lvkdtuDSB S η N es := hJ
    have hl : srLog2Steps (numR + numJ + nP) ≤ srLog2Steps (sr2lvkdtuDSA S η N es +
        sr2lvkdtuDSB S η N es + (sr2lvkdtuDSB S η N es + 1)) := by
      have := sr2lvkdwb_log2_mono (show numR + numJ + nP ≤ sr2lvkdtuDSA S η N es +
        sr2lvkdtuDSB S η N es + (sr2lvkdtuDSB S η N es + 1) by omega)
      unfold srLog2Steps; omega
    have hta := hTA N es φ numR numI numJ w nP inst.capA inst.capB hdom hR' hI hJ' hP1 hCA hCB
      hord (hJs.trans (Nat.mul_le_mul_left _ hSl))
    unfold sr2lvkdtuT sr2lvkdtuDT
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
# Corrected group 2b (`ModSr2LayAffineKindRamTuAT8a`)

Prefix `sr2lakat8`. Agent AT8.  Backups in /tmp/at8bak.
Fix of AT2e: the EN stage must use `num = nP` (as `sr2lagLab.ename`, `sr2lake3_rwV_name`), not `numJ`.
New: `sr2lakat8EnV`, `sr2lakat8En`, `sr2lakat8E9`, `sr2lakat8GbSt` (step 3 header word `num` = local 11),
`sr2lakat8GbBody`, `sr2lakat8GbTs`, `sr2lakat8GbInv`, `sr2lakat8_gb_meets` (same shape as `sr2lakat2_gb_meets`;
hKn uses `nP / srcW`, hWN uses `D.nP`). GbArgs = `sr2lakat2GbArgs` unchanged.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE Light

/-- The EN table value of edge `i` (corrected: `num = nP`). -/
def sr2lakat8EnV {numJ nP : ℕ} (π : Fin numJ → Fin nP) (ed : ℕ → ℕ → ℕ) (cc : ℕ → ℕ)
    (gSD gSN : ℕ → ℕ → ℕ) (WS OS FS US srcW i : ℕ) : ℕ :=
  sr2lake3RwV (sr2lakat2Dg 2 WS OS FS gSD gSD (cc (ed i 4)))
    (sr2lakat2Dg 3 WS OS FS gSD gSN (cc (ed i 4))) WS US srcW nP (sr2lakat2Pool π (ed i 1))
    (ed i 1 / nP * (2 ^ US * (nP / srcW + 1)))

/-- EN values. -/
def sr2lakat8En (D : Sr2lakat2GbD) (i : ℕ) : ℕ :=
  sr2lakat8EnV D.π D.ed D.cc D.gSD D.gSN D.WS D.OS D.FS D.US D.srcW i

/-- E9 table. -/
def sr2lakat8E9 (D : Sr2lakat2GbD) (i : ℕ) : ℤ :=
  (sr2lake3E9V D.ed (fun t => D.sb t) D.cj D.er (sr2lakat8En D) (sr2lakat2Pool D.π) D.nP (i / 9) (i % 9) : ℕ)

/-- The steps of group 2b: locals `0 H, 1 PB, 2 INV, 3 KI, 4 ER, 5 EN, 6 E9, 7 nE, 8 9nE, 9 POOL,
10 numJ, 11 nP, 12 EDG, 13 = 2, 14 = 1, 15 TC, 16 RC, 17 RI, 18 PC, 19 PI, 20 WR, 21 UT, 22 tgtW,
23 numR, 24 WS, 25 US, 26 srcW, 27 SB, 28 CJ, 29 = 0`; results in `30 + j`. -/
def sr2lakat8GbSt (ixF ixI ixR ixN ix9 : ℕ) : ℕ → ℕ × List ℕ × ℕ
  | 0 => (ixF, [2, 3, 29, 29], 30)
  | 1 => (ixI, [2, 10, 0, 1, 9, 10, 11], 31)
  | 2 => (ixR, [4, 7, 0, 1, 12, 13, 15, 16, 17, 20, 21, 22, 23, 9, 11], 32)
  | 3 => (ixN, [5, 7, 0, 1, 12, 14, 15, 18, 19, 24, 25, 26, 11, 9, 11], 33)
  | _ => (ix9, [6, 8, 0, 1, 12, 27, 4, 28, 5, 9, 11], 34)

/-- The body of group 2b. -/
def sr2lakat8GbBody (ixF ixI ixR ixN ix9 : ℕ) : Stmt := sr2lakat2Seq (sr2lakat8GbSt ixF ixI ixR ixN ix9) 0 5

/-- The step times. -/
def sr2lakat8GbTs (KI nE numJ nP WR UT tgtW numR WS US srcW Bu Bi Bu' Bi' B' : ℕ) : ℕ → ℕ
  | 0 => sr2lkrtLoopT KI
  | 1 => sr2lake3vIvRT numJ nP + 10 * 3 + 20
  | 2 => sr2lakat2ErT nE WR UT tgtW numR Bu Bi + 10 * 11 + 20
  | 3 => sr2lakat2EnT nE WS US srcW nP Bu' Bi' nP B' + 10 * 11 + 20
  | _ => sr2lakat2E9T nE + 10 * 7 + 20

/-- The invariant of group 2b after `j` steps. -/
def sr2lakat8GbInv (D : Sr2lakat2GbD) (μ0 : ℕ → ℤ) (H PB INV KI ER EN E9 nE : ℕ) (j : ℕ)
    (μ : ℕ → ℤ) : Prop :=
  (∀ x < PB, (x < H ∨ H + 41 ≤ x) →
    (x < INV ∨ sr2lakat2GbA INV KI EN E9 (E9 + nE * 9) j ≤ x) → μ x = μ0 x) ∧
  (j = 1 → ∀ x < KI, μ (INV + x) = 0) ∧
  (2 ≤ j → ∀ i < KI, μ (INV + i) = (sr2lake3InvM D.π D.numJ (i / D.nP) (i % D.nP) : ℤ)) ∧
  (3 ≤ j → ∀ i < nE, μ (ER + i) = (D.er i : ℤ)) ∧
  (4 ≤ j → ∀ i < nE, μ (EN + i) = (sr2lakat8En D i : ℤ)) ∧
  (5 ≤ j → ∀ i < nE * 9, μ (E9 + i) = sr2lakat8E9 D i)

theorem sr2lakat8_gb_init (D : Sr2lakat2GbD) (μ0 : ℕ → ℤ) (H PB INV KI ER EN E9 nE : ℕ) :
    sr2lakat8GbInv D μ0 H PB INV KI ER EN E9 nE 0 μ0 :=
  ⟨fun _ _ _ _ => rfl, fun h => absurd h (by omega), fun h => absurd h (by omega),
    fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩

set_option maxHeartbeats 16000000 in
/-- **Group 2b**: zero fill + INV scatter, ER, EN, E9 as a chain of 5 calls. -/
theorem sr2lakat8_gb_meets {lim : Limits} {P : Program}
    {pg d ixF ixI ixR ixN ix9 pI qI pR qR pN qN p9 q9 iDiv iPow iLog : ℕ}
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
    (hlog : P[iLog]? = some srLog2Body) (D : Sr2lakat2GbD) {μ0 : ℕ → ℤ}
    {H PB INV KI ER EN E9 nE POOL EDG TC RC RI PC PI SB CJ nC nT Bu Bi K B Bu' Bi' K' B' B9 : ℕ}
    (hKI : KI = (D.numJ / D.nP + 1) * D.nP) (hER : ER = INV + KI) (hEN : EN = ER + nE)
    (hE9 : E9 = EN + nE) (hEnd : E9 + nE * 9 ≤ PB) (hHI : H + 41 ≤ INV) (hnP : 1 ≤ D.nP)
    (hpool : ∀ j (hj : j < D.numJ), μ0 (POOL + j) = ((D.π ⟨j, hj⟩).val : ℤ))
    (hPOr : POOL + D.numJ ≤ INV ∧ (POOL + D.numJ ≤ H ∨ H + 41 ≤ POOL))
    (hed : ∀ q < nE, ∀ t < 5, μ0 (EDG + 1 + 5 * q + t) = (D.ed q t : ℤ) ∧ D.ed q t ≤ B9)
    (hEDr : EDG + 1 + 5 * nE ≤ INV ∧ (EDG + 1 + 5 * nE ≤ H ∨ H + 41 ≤ EDG))
    (hTC : ∀ t < nT, μ0 (TC + t) = (D.cc t : ℤ)) (hTCr : TC + nT ≤ INV ∧ (TC + nT ≤ H ∨ H + 41 ≤ TC))
    (hSB : ∀ t < nT, μ0 (SB + t) = (D.sb t : ℤ)) (hSBr : SB + nT ≤ INV ∧ (SB + nT ≤ H ∨ H + 41 ≤ SB))
    (hCJ : ∀ t < nT, μ0 (CJ + t) = (D.cj t : ℤ)) (hCJr : CJ + nT ≤ INV ∧ (CJ + nT ≤ H ∨ H + 41 ≤ CJ))
    (hRC : ∀ i < nC * D.WR, μ0 (RC + i) = sr2lakat2TabDs 0 D.WR D.OT D.FT D.gRel D.gRel i)
    (hRCr : H + 41 ≤ RC ∧ RC + nC * D.WR ≤ INV)
    (hRI : ∀ i < nC * D.WR, μ0 (RI + i) = sr2lakat2TabDs 1 D.WR D.OT D.FT D.gTR D.gTR i)
    (hRIr : H + 41 ≤ RI ∧ RI + nC * D.WR ≤ INV)
    (hPC : ∀ i < nC * D.WS, μ0 (PC + i) = sr2lakat2TabDs 2 D.WS D.OS D.FS D.gSD D.gSD i)
    (hPCr : H + 41 ≤ PC ∧ PC + nC * D.WS ≤ INV)
    (hPI : ∀ i < nC * D.WS, μ0 (PI + i) = sr2lakat2TabDs 3 D.WS D.OS D.FS D.gSD D.gSN i)
    (hPIr : H + 41 ≤ PI ∧ PI + nC * D.WS ≤ INV)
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
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth) :
    Meets lim P pg d (sr2lakat2GbArgs H PB INV KI ER EN E9 nE POOL D.numJ D.nP EDG TC RC RI PC PI
      D.WR D.UT D.tgtW D.numR D.WS D.US D.srcW SB CJ) μ0
      (sr2lakat2Tot (sr2lakat8GbSt ixF ixI ixR ixN ix9)
        (sr2lakat8GbTs KI nE D.numJ D.nP D.WR D.UT D.tgtW D.numR D.WS D.US D.srcW Bu Bi Bu' Bi' B')
        0 5)
      (fun r μ' => r = 0 ∧
        (∀ i < KI, μ' (INV + i) = (sr2lake3InvM D.π D.numJ (i / D.nP) (i % D.nP) : ℤ)) ∧
        (∀ i < nE, μ' (ER + i) = (D.er i : ℤ)) ∧ (∀ i < nE, μ' (EN + i) = (sr2lakat8En D i : ℤ)) ∧
        (∀ i < nE * 9, μ' (E9 + i) = sr2lakat8E9 D i) ∧
        ∀ x < PB, (x < H ∨ H + 41 ≤ x) → (x < INV ∨ E9 + nE * 9 ≤ x) → μ' x = μ0 x) := by
  have hsw0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hsw
  obtain ⟨hPO1, hPO2⟩ := hPOr
  obtain ⟨hED1, hED2⟩ := hEDr
  obtain ⟨hTC1, hTC2⟩ := hTCr
  obtain ⟨hSB1, hSB2⟩ := hSBr
  obtain ⟨hCJ1, hCJ2⟩ := hCJr
  obtain ⟨hRC1, hRC2⟩ := hRCr
  obtain ⟨hRI1, hRI2⟩ := hRIr
  obtain ⟨hPC1, hPC2⟩ := hPCr
  obtain ⟨hPI1, hPI2⟩ := hPIr
  have hPBs : PB ≤ lim.space := by unfold sr2lake3vIvD at hsp1; omega
  refine Meets.of_body hpg ?_
  unfold sr2lakat8GbBody
  have key := sr2lakat2_chain (lim := lim) (P := P) (d := d) (by omega) hsw0
    (sr2lakat8GbSt ixF ixI ixR ixN ix9)
    (sr2lakat8GbTs KI nE D.numJ D.nP D.WR D.UT D.tgtW D.numR D.WS D.US D.srcW Bu Bi Bu' Bi' B')
    (frame (sr2lakat2GbArgs H PB INV KI ER EN E9 nE POOL D.numJ D.nP EDG TC RC RI PC PI
      D.WR D.UT D.tgtW D.numR D.WS D.US D.srcW SB CJ)) 30 5
    (sr2lakat8GbInv D μ0 H PB INV KI ER EN E9 nE)
    (fun j hj => by interval_cases j <;> simp [sr2lakat8GbSt])
    (fun j hj μ hI => ?_) 5 0 _ μ0 rfl (fun i hi => rfl)
    (fun j hj i hi => by interval_cases j <;> simp [sr2lakat8GbSt] at hi <;> omega)
    (sr2lakat8_gb_init D μ0 H PB INV KI ER EN E9 nE)
  · refine key.mono le_rfl fun σ ⟨h0, hI⟩ => ?_
    obtain ⟨hF, -, t1, t2, t3, t4⟩ := hI
    exact ⟨h0, t1 (by omega), t2 (by omega), t3 (by omega), t4 (by omega),
      by simpa [sr2lakat2GbA] using hF⟩
  interval_cases j
  · -- zero fill
    obtain ⟨hF, -, -, -, -, -⟩ := hI
    have hst := sr2lkrtFill_meets (lim := lim) (P := P) (p := ixF) (d := d + 1) hxF (μ := μ)
      (A := INV) (n := KI) (c := 0) (e := 0) (by omega) hsw (by simpa using hsw0)
    refine hst.mono le_rfl fun r μ' ⟨h0, htab, hf⟩ => ⟨h0, ?_, fun h => ?_, fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · intro x hx h1 h2
      simp only [sr2lakat2GbA] at h2 hF
      rw [hf x (by omega), hF x hx h1 (by omega)]
    · intro x hx; simpa using htab x hx
  · -- INV scatter
    obtain ⟨hF, hZ, -, -, -, -⟩ := hI
    simp only [sr2lakat2GbA] at hF
    have hst := sr2lakat2_inv_stage (lim := lim) (P := P) (ps := ixI) (p := pI) (d := d + 1)
      (q := qI) (iDiv := iDiv) (iPow := iPow) (iLog := iLog) hxI hpI hqI hdiv hpow hlog D.π
      (μ := μ) (H := H) (POOL := POOL) (INV := INV) (PB := PB)
      (fun j hj => by
        rw [hF (POOL + j) (by omega) (by omega) (Or.inl (by omega)), hpool j hj])
      (by omega) (by omega) (by omega) (fun x hx => hZ rfl x (by omega)) (by omega) hsp1
      hWI hsw (by omega)
    refine hst.mono le_rfl fun r μ' ⟨h0, htab, hh, hf⟩ => ⟨h0, ?_, fun h => absurd h (by omega),
      fun h => ?_, fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩
    · intro x hx h1 h2
      simp only [sr2lakat2GbA] at h2
      rw [hf x hx (by simp only [List.length_cons, List.length_nil]; omega) (by omega),
        hF x hx h1 (by omega)]
    · have := sr2lakat2_sa_flat (f := fun x => μ' x) (g := fun s a =>
        (sr2lake3InvM D.π D.numJ s a : ℤ)) (INV := INV) htab
      rw [← hKI] at this
      exact this
  · -- ER
    obtain ⟨hF, -, t1, -, -, -⟩ := hI
    simp only [sr2lakat2GbA] at hF
    have C : ∀ {c K n : ℕ} {v : ℤ}, μ0 c = v → c < INV → (c < H ∨ H + 41 ≤ c) → K ≤ 41 →
        μ c = v ∧ c < PB ∧ (c < ER ∨ ER + n ≤ c) ∧ (c < H ∨ H + K ≤ c) :=
      fun h0 hc hH hK => sr2lakat2_gb_cell hF h0 hc (by omega) (by omega) hH hK
    have hst := sr2lakat2_er_stage (lim := lim) (P := P) (ps := ixR) (p := pR) (d := d + 1)
      (q := qR) (iDiv := iDiv) (iPow := iPow) (iLog := iLog) hxR hpR hqR hdiv hpow hlog
      (μ := μ) (A := ER) (nE := nE) (H := H) (PB := PB) (EDG := EDG) (OFF := 2) (TC := TC)
      (CT := RC) (IT := RI) (WR := D.WR) (U := D.UT) (w := D.tgtW) (num := D.numR) (POOL := POOL)
      (nP := D.nP) (Bu := Bu) (Bi := Bi) (K := K) (B := B) (fun i => D.ed i 2) (fun i => D.ed i 4)
      (fun i => D.cc (D.ed i 4)) (sr2lakat2Dg 0 D.WR D.OT D.FT D.gRel D.gRel)
      (sr2lakat2Dg 1 D.WR D.OT D.FT D.gTR D.gTR) (by omega)
      (fun i hi => C (by
        have := (hed i hi 2 (by norm_num)).1
        rwa [show EDG + 1 + 5 * i + 2 = EDG + (1 + 5 * i + 2) by omega] at this)
        (by omega) (by omega) (by norm_num))
      (fun i hi => C (by
        have := (hed i hi 4 (by norm_num)).1
        rwa [show EDG + 1 + 5 * i + 4 = EDG + (1 + 5 * i + 4) by omega] at this)
        (by omega) (by omega) (by norm_num))
      (fun i hi => C (hTC _ (hedT i hi)) (by have := hedT i hi; omega)
        (by have := hedT i hi; omega) (by norm_num))
      (fun i hi k hk => ?_) (fun i hi k hk => ?_) (by omega) (by omega) (by omega) hwe hxBe hUBe
      hKe (by omega) hspE hWE hsw (by omega)
    · refine hst.mono le_rfl fun r μ' ⟨h0, htab, hh, hf⟩ => ⟨h0, ?_, fun h => absurd h (by omega),
        fun h => ?_, fun h => htab, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      · intro x hx h1 h2
        simp only [sr2lakat2GbA] at h2
        exact sr2lakat2_inv_step (K := 11) (Aj := ER) (Aj1 := EN) (RC := INV) (by omega) hHI
          (by omega) (by omega) (fun x hx h1 h2 => hF x hx h1 (by omega))
          (fun x hx h1 h2 => hf x hx h1 (by omega)) x hx h1 (by omega)
      · exact sr2lakat2_xf (K := 11) hf (t1 (by omega)) (by omega) (by omega) (by omega)
    · have hc := hccC _ (hedT i hi)
      have hidx := sr2lakat2_idx hc hk
      obtain ⟨a1, a2, a3, a4⟩ := C (n := nE) (K := 11) (by
        rw [hRC _ hidx, sr2lakat2_tabDs_idx _ _ _ _ _ _ hk]) (by omega) (by omega) (by norm_num)
      exact ⟨a1, a2, a3, a4, sr2lakat2_dg0_le _ _ _ _ _ _ _⟩
    · have hc := hccC _ (hedT i hi)
      have hidx := sr2lakat2_idx hc hk
      obtain ⟨a1, a2, a3, a4⟩ := C (n := nE) (K := 11) (by
        rw [hRI _ hidx, sr2lakat2_tabDs_idx _ _ _ _ _ _ hk]) (by omega) (by omega) (by norm_num)
      exact ⟨a1, a2, a3, a4, hBIe _ hc k hk⟩
  · -- EN
    obtain ⟨hF, -, t1, t2, -, -⟩ := hI
    simp only [sr2lakat2GbA] at hF
    have C : ∀ {c K n : ℕ} {v : ℤ}, μ0 c = v → c < INV → (c < H ∨ H + 41 ≤ c) → K ≤ 41 →
        μ c = v ∧ c < PB ∧ (c < EN ∨ EN + n ≤ c) ∧ (c < H ∨ H + K ≤ c) :=
      fun h0 hc hH hK => sr2lakat2_gb_cell hF h0 hc (by omega) (by omega) hH hK
    have hst := sr2lakat2_en_stage (lim := lim) (P := P) (ps := ixN) (p := pN) (d := d + 1)
      (q := qN) (iDiv := iDiv) (iPow := iPow) (iLog := iLog) hxN hpN hqN hdiv hpow hlog
      (μ := μ) (A := EN) (nE := nE) (H := H) (PB := PB) (EDG := EDG) (OFF := 1) (TC := TC)
      (CT := PC) (IT := PI) (WR := D.WS) (U := D.US) (w := D.srcW) (num := D.nP) (POOL := POOL)
      (nP := D.nP) (Bu := Bu') (Bi := Bi') (K := K') (B := B') (fun i => D.ed i 1)
      (fun i => D.ed i 4) (fun i => D.cc (D.ed i 4)) (fun i => sr2lakat2Pool D.π (D.ed i 1))
      (sr2lakat2Dg 2 D.WS D.OS D.FS D.gSD D.gSD) (sr2lakat2Dg 3 D.WS D.OS D.FS D.gSD D.gSN)
      (by omega)
      (fun i hi => C (by
        have := (hed i hi 1 (by norm_num)).1
        rwa [show EDG + 1 + 5 * i + 1 = EDG + (1 + 5 * i + 1) by omega] at this)
        (by omega) (by omega) (by norm_num))
      (fun i hi => C (by
        have := (hed i hi 4 (by norm_num)).1
        rwa [show EDG + 1 + 5 * i + 4 = EDG + (1 + 5 * i + 4) by omega] at this)
        (by omega) (by omega) (by norm_num))
      (fun i hi => C (hTC _ (hedT i hi)) (by have := hedT i hi; omega)
        (by have := hedT i hi; omega) (by norm_num))
      (fun i hi k hk => ?_) (fun i hi k hk => ?_)
      (fun i hi => C (by
        have hj := hed1 i hi
        rw [hpool _ hj]; simp [sr2lakat2Pool, hj]) (by have := hed1 i hi; omega)
        (by have := hed1 i hi; omega) (by norm_num))
      (by omega) (by omega) (by omega) hwn hnP hxBn hUBn hKn (by omega) hspN hWN hsw (by omega)
    · refine hst.mono le_rfl fun r μ' ⟨h0, htab, hh, hf⟩ => ⟨h0, ?_, fun h => absurd h (by omega),
        fun h => ?_, fun h => ?_, fun h => htab, fun h => absurd h (by omega)⟩
      · intro x hx h1 h2
        simp only [sr2lakat2GbA] at h2
        exact sr2lakat2_inv_step (K := 11) (Aj := EN) (Aj1 := E9) (RC := INV) (by omega) hHI
          (by omega) (by omega) (fun x hx h1 h2 => hF x hx h1 h2)
          (fun x hx h1 h2 => hf x hx h1 (by omega)) x hx h1 (by omega)
      · exact sr2lakat2_xf (K := 11) hf (t1 (by omega)) (by omega) (by omega) (by omega)
      · exact sr2lakat2_xf (K := 11) hf (t2 (by omega)) (by omega) (by omega) (by omega)
    · have hc := hccC _ (hedT i hi)
      have hidx := sr2lakat2_idx hc hk
      obtain ⟨a1, a2, a3, a4⟩ := C (n := nE) (K := 11) (by
        rw [hPC _ hidx, sr2lakat2_tabDs_idx _ _ _ _ _ _ hk]) (by omega) (by omega) (by norm_num)
      exact ⟨a1, a2, a3, a4, sr2lakat2_dg2_le _ _ _ _ _ _ _⟩
    · have hc := hccC _ (hedT i hi)
      have hidx := sr2lakat2_idx hc hk
      obtain ⟨a1, a2, a3, a4⟩ := C (n := nE) (K := 11) (by
        rw [hPI _ hidx, sr2lakat2_tabDs_idx _ _ _ _ _ _ hk]) (by omega) (by omega) (by norm_num)
      exact ⟨a1, a2, a3, a4, hBIn _ hc k hk⟩
  · -- E9
    obtain ⟨hF, -, t1, t2, t3, -⟩ := hI
    simp only [sr2lakat2GbA] at hF
    have C : ∀ {c K n : ℕ} {v : ℤ}, μ0 c = v → c < INV → (c < H ∨ H + 41 ≤ c) → K ≤ 41 →
        μ c = v ∧ c < PB ∧ (c < E9 ∨ E9 + n ≤ c) ∧ (c < H ∨ H + K ≤ c) :=
      fun h0 hc hH hK => sr2lakat2_gb_cell hF h0 hc (by omega) (by omega) hH hK
    have hst := sr2lakat2_e9_stage (lim := lim) (P := P) (ps := ix9) (p := p9) (d := d + 1)
      (q := q9) (iDiv := iDiv) (iPow := iPow) (iLog := iLog) hx9 hp9 hq9 hdiv hpow hlog
      (μ := μ) (A := E9) (nE := nE) (H := H) (PB := PB) (EDG := EDG) (SB := SB) (ER := ER)
      (CJ := CJ) (EN := EN) (POOL := POOL) (nP := D.nP) (B := B9) D.ed D.sb D.cj D.er (sr2lakat8En D)
      (sr2lakat2Pool D.π) (by omega)
      (fun q hq t ht => by
        obtain ⟨a1, a2, a3, a4⟩ := C (n := nE * 9) (K := 7) (hed q hq t ht).1 (by omega)
          (by omega) (by norm_num)
        exact ⟨a1, a2, a3, a4, (hed q hq t ht).2⟩)
      (fun q hq => C (hSB _ (hedT q hq)) (by have := hedT q hq; omega)
        (by have := hedT q hq; omega) (by norm_num))
      (fun q hq => C (hCJ _ (hedT q hq)) (by have := hedT q hq; omega)
        (by have := hedT q hq; omega) (by norm_num))
      (fun q hq => ⟨t2 (by omega) q hq, by omega, Or.inl (by omega), Or.inr (by omega)⟩)
      (fun q hq => ⟨t3 (by omega) q hq, by omega, Or.inl (by omega), Or.inr (by omega)⟩)
      (fun q hq => C (by
        have hj := hed1 q hq
        rw [hpool _ hj]; simp [sr2lakat2Pool, hj]) (by have := hed1 q hq; omega)
        (by have := hed1 q hq; omega) (by norm_num))
      hB9 hnP9 (by omega) hsp9 hW9 hsw (by omega)
    refine hst.mono le_rfl fun r μ' ⟨h0, htab, hh, hf⟩ => ⟨h0, ?_, fun h => absurd h (by omega),
      fun h => ?_, fun h => ?_, fun h => ?_, fun h => htab⟩
    · intro x hx h1 h2
      simp only [sr2lakat2GbA] at h2
      exact sr2lakat2_inv_step (K := 7) (Aj := E9) (Aj1 := E9 + nE * 9) (RC := INV) (by omega) hHI
        (by omega) (by omega) (fun x hx h1 h2 => hF x hx h1 h2)
        (fun x hx h1 h2 => hf x hx h1 h2) x hx h1 (by omega)
    · exact sr2lakat2_xf (K := 7) hf (t1 (by omega)) (by omega) (by omega) (by omega)
    · exact sr2lakat2_xf (K := 7) hf (t2 (by omega)) (by omega) (by omega) (by omega)
    · exact sr2lakat2_xf (K := 7) hf (t3 (by omega)) (by omega) (by omega) (by omega)

end APSPResearch.Modular.SharedRows

end
end

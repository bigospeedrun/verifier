module

public import Submission.M129
public import Submission.M13
public import Submission.M131
public import Submission.M141
public import Submission.M188
public import Submission.M195
public meta import Submission.M3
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
# Nested kind RAM, wTups package: the `Lam` table fill stage (`ModSr2LayNestedKindRamTuAsGL1`)

Prefix `sr2lnkrtTuAsGL`. Agent GL, 2026-12-23.
-/

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexE

/-- The body of the `Lam` stage at `[H, PB, i] ++ hv`, `hv.length = L`. -/
def sr2lnkrtTuAsGLlamB (FT FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (L : ℕ) : Sr2lnkrexE :=
  sr2lnkrtEdTtLE FT FA Λ (3 + L) 2

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAsGL_lam_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 μ : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    (hx : Sr2lnkrtTuExt PB D B0 E μ0 μ)
    {H A : ℕ} (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ A ∧ A + h.nTg ≤ E)
    (hHA : H + sr2lnkrtTuLayK ≤ A ∨ A + h.nTg ≤ H)
    {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    {FT FA : Sr2lnkrexrF} {wm X : ℕ}
    (hbA : FA.bs Λ h.t h.Kc ks = sr2lnkrtEdStBA (Γ := Γ) h.t)
    (hbT : FT.bs Λ h.t h.Kc ks = sr2lnklBs h.t (sr2lnklG ent) Γ.Kc 2 Y.rT)
    (hT : FT.nk = 2) (hA : FA.nk = 5) (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm)
    (hxX : h.nTg ≤ X)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h 0 0 0).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog
      (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL h 0 0 0).length
        (sr2lnkrtTuAsGLlamB FT FA Λ (sr2lnkrtTuHvL h 0 0 0).length))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL h 0 0 0).length
        (sr2lnkrtTuAsGLlamB FT FA Λ (sr2lnkrtTuHvL h 0 0 0).length)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h 0 0 0 s : ℕ) : ℤ) ≤ lim.word)
    (hXW : (X : ℤ) ≤ lim.word)
    (hW : ((16 * sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t FA.wl.length
      FT.wl.length wm (FA.bs Λ h.t h.Kc ks).prod (FT.bs Λ h.t h.Kc ks).prod X : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d (sr2lake3sStArgs A h.nTg H PB (sr2lnkrtTuHvL h 0 0 0)) μ
      (sr2lnkrtTuKT (sr2lnkrtTuHvL h 0 0 0).length h.nTg
        (200 + sr2lnkrtEdTtLT (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) FA.wl.length
          FT.wl.length wm X (FA.bs Λ h.t h.Kc ks).prod (FT.bs Λ h.t h.Kc ks).prod +
          80 * (sr2lnkrtTuHvL h 0 0 0).length))
      (sr2lnkrtTuKPost PB D A h.nTg H (sr2lnkrtTuHvL h 0 0 0)
        (fun i => sr2lnkrtEdEnLamOf Γ h.t Y i) μ) := by
  have hg := fun s (hs : s < sr2lnkrtTuLayK) => sr2lnkrtTuHvL_getD h 0 0 0 s hs
  have hlen := sr2lnkrtTuHvL_len h 0 0 0
  have Fm : Sr2lnkrtTuFrame Λ lim.word lim.space PB D A h.nTg H
      (sr2lnkrtTuHvL h 0 0 0).length (fun s => (sr2lnkrtTuHvL h 0 0 0).getD s 0) μ h.P h.t h.Kc ks
      h.FR h.nTg h.nF h.nB Dm dg sr2lnkrtTuSlP sr2lnkrtTuSlt sr2lnkrtTuSlK sr2lnkrtTuSlFR
      sr2lnkrtTuSlnT sr2lnkrtTuSlnF sr2lnkrtTuSlnB := by
    rw [hlen, sr2lnkrtTuHvL_fun]; exact C.frame hx hAr hH 0 0 0
  refine sr2lnkrtTuKPm_meets hp hfp hq hdiv hpow hlog _ (Or.inl (by have := C.EPB; omega))
    (by have := C.EPB; omega) hD hsp hsw hd (by rw [hlen]; have := C.BE; have := C.EPB; omega)
    (by rw [hlen]; exact hHA) (fun s hs => by rw [hlen] at hs; rw [hg s hs]; exact hvW s hs) ?_
  intro i hi ν hν
  have hkν : ∀ x, sr2lnkrtTuXzO PB D x → (x < H ∨ H + (sr2lnkrtTuHvL h 0 0 0).length ≤ x) →
      (x < A ∨ A + h.nTg ≤ x) → ν x = μ x := fun x h1 h2 h3 =>
    hν.2.2 x h1 h2 (by omega)
  have Hr := fun xs => sr2lnkrtTuChAMk_rexrH Fm hkν (hv := sr2lnkrtTuHvL h 0 0 0)
    (fun s hs => rfl) hlen i xs
  set hv := sr2lnkrtTuHvL h 0 0 0 with hhv
  have Hx := Hr []
  simp only [List.append_nil] at Hx
  have el : ([H, PB, i] ++ hv).length = 3 + hv.length := by simp; omega
  have e1 : ([H, PB, i] ++ hv).getD 2 0 = i := by
    simp
  have gl := Sr2lnkrexG.sr2lnkrtEdTt_lam hT hA Hx (ℓ := 3 + hv.length) (lx := 2)
    (x := i) (X := X) (wm := wm) el (by omega) e1 (by omega) hwA hwT hW
  rw [sr2lnkrtTuChAMk_lamEq Y h.t hbA hbT] at gl
  exact (show Sr2lnkrexG lim.word lim.space PB D ν (sr2lnkrtTuAsGLlamB FT FA Λ hv.length)
    ([H, PB, i] ++ hv) _ _ from gl).mono (by omega)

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

/-! ## 1. Size bounds against `Z = N^{F − d + 8η}` -/

theorem sr2bd2_zb {N : ℕ} {R A B X G wo ζ η Fd : ℚ}
    (n1 : 0 ≤ R - ζ + η) (n2 : 0 ≤ A + η) (n3 : 0 ≤ ζ) (n4 : 0 ≤ wo) (n5 : 0 ≤ A - X + η)
    (n6 : 0 ≤ R + η) (n7 : 0 ≤ B - G + η) (n8 : 0 ≤ B - wo + ζ + η) (n9 : 0 ≤ Fd)
    (i1 : R + η ≤ Fd) (i2 : R + η + (A + η) ≤ Fd) (i3 : wo ≤ Fd)
    (i4 : R - ζ + η + (A + η) + ζ + wo ≤ Fd) (i5 : A - X + η + wo ≤ Fd)
    (i6 : R + η + (B - G + η) + wo ≤ Fd) (i7 : R - ζ + η + (A + η) + (B - wo + ζ + η) ≤ Fd)
    (i8 : R - ζ + η ≤ R + η)
    {numR numI numJ capA Q nB nG nRd bR Pe KX regc nS : ℕ}
    (hR : numR ≤ srExpSizeExact N (R + η)) (hI : numI ≤ srExpSizeExact N (A - X + η))
    (hJ : numJ ≤ srExpSizeExact N (B - G + η)) (hA : capA ≤ srExpSizeExact N (A + η))
    (hG : nG ≤ srExpSizeExact N (R - ζ + η)) (hB : nB ≤ numR) (hRd : nRd ≤ numR * capA)
    (hQ : Q ≤ 32 * srExpSizeExact N wo) (hbR : bR ≤ nG * srExpSizeExact N (A + η))
    (hPe : Pe = srExpSizeExact N ζ) (hKX : KX ≤ 5 * srExpSizeExact N (B - wo + ζ + η))
    (hreg : regc ≤ bR) (hnS : nS ≤ regc * KX) :
    1 ≤ srExpSizeExact N Fd ∧ nB ≤ srExpSizeExact N Fd ∧ nG ≤ srExpSizeExact N Fd ∧
      nRd ≤ srExpSizeExact N Fd ∧ Q ≤ 32 * srExpSizeExact N Fd ∧
      bR * Pe * Q ≤ 32 * srExpSizeExact N Fd ∧ numI * Q ≤ 32 * srExpSizeExact N Fd ∧
      (nB + nG) * numJ * Q ≤ 64 * srExpSizeExact N Fd ∧ regc * KX ≤ 5 * srExpSizeExact N Fd ∧
      nS ≤ 5 * srExpSizeExact N Fd := by
  set S := srExpSizeExact N
  have hmono : ∀ {a b : ℚ}, 0 ≤ a → a ≤ b → S a ≤ S b := fun ha hab => srExpSizeExact_mono N ha hab
  have hmul : ∀ {a b : ℚ}, 0 ≤ a → 0 ≤ b → S a * S b ≤ S (a + b) :=
    fun ha hb => srExpSizeExact_mul_le N ha hb
  have hZ1 : 1 ≤ S Fd := srExpSizeExact_pos N Fd
  have hnB : nB ≤ S Fd := hB.trans (hR.trans (hmono n6 i1))
  have hnG : nG ≤ S Fd := hG.trans (hmono n1 (by linarith))
  have hnG' : nG ≤ S (R + η) := hG.trans (hmono n1 i8)
  have hnRd : nRd ≤ S Fd :=
    hRd.trans ((Nat.mul_le_mul hR hA).trans ((hmul n6 n2).trans (hmono (by linarith) i2)))
  have hQ' : Q ≤ 32 * S Fd := hQ.trans (Nat.mul_le_mul_left _ (hmono n4 i3))
  have hbRQ : bR * Pe * Q ≤ 32 * S Fd := by
    calc bR * Pe * Q ≤ (S (R - ζ + η) * S (A + η)) * S ζ * (32 * S wo) := by
          rw [hPe]
          exact Nat.mul_le_mul (Nat.mul_le_mul (hbR.trans (Nat.mul_le_mul_right _ hG)) le_rfl) hQ
      _ = 32 * (((S (R - ζ + η) * S (A + η)) * S ζ) * S wo) := by ring
      _ ≤ 32 * S Fd := by
          refine Nat.mul_le_mul_left _ ?_
          refine (Nat.mul_le_mul (Nat.mul_le_mul (hmul n1 n2) le_rfl) le_rfl).trans ?_
          refine (Nat.mul_le_mul (hmul (by linarith) n3) le_rfl).trans ?_
          refine (hmul (by linarith) n4).trans (hmono (by linarith) i4)
  have hIQ : numI * Q ≤ 32 * S Fd := by
    calc numI * Q ≤ S (A - X + η) * (32 * S wo) := Nat.mul_le_mul hI hQ
      _ = 32 * (S (A - X + η) * S wo) := by ring
      _ ≤ 32 * S Fd := Nat.mul_le_mul_left _ ((hmul n5 n4).trans (hmono (by linarith) i5))
  have hJQ : (nB + nG) * numJ * Q ≤ 64 * S Fd := by
    calc (nB + nG) * numJ * Q ≤ (2 * S (R + η)) * S (B - G + η) * (32 * S wo) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by have := hB.trans hR; omega) hJ) hQ
      _ = 64 * ((S (R + η) * S (B - G + η)) * S wo) := by ring
      _ ≤ 64 * S Fd := by
          refine Nat.mul_le_mul_left _ ?_
          refine (Nat.mul_le_mul (hmul n6 n7) le_rfl).trans ?_
          exact (hmul (by linarith) n4).trans (hmono (by linarith) i6)
  have hRK : regc * KX ≤ 5 * S Fd := by
    calc regc * KX ≤ (S (R - ζ + η) * S (A + η)) * (5 * S (B - wo + ζ + η)) :=
          Nat.mul_le_mul ((hreg.trans hbR).trans (Nat.mul_le_mul_right _ hG)) hKX
      _ = 5 * ((S (R - ζ + η) * S (A + η)) * S (B - wo + ζ + η)) := by ring
      _ ≤ 5 * S Fd := by
          refine Nat.mul_le_mul_left _ ?_
          refine (Nat.mul_le_mul (hmul n1 n2) le_rfl).trans ?_
          exact (hmul (by linarith) n8).trans (hmono (by linarith) i7)
  exact ⟨hZ1, hnB, hnG, hnRd, hQ', hbRQ, hIQ, hJQ, hRK, hnS.trans hRK⟩

/-! ## 2. Small helpers -/

theorem sr2bd2_lit_ne {t n m : ℕ} (h : t < n) : (t = n + m) = False := by
  apply propext; constructor <;> intro h' <;> [omega; exact h'.elim]

-- stock omega keeps this lemma's axioms at [propext, Quot.sound]
set_option lincert false in
set_option omega.gen false in
set_option omegadecide false in
theorem sr2bd2_toNat1 (a b : ℕ) : ((a : ℤ) + (b : ℤ)).toNat = a + b := by omega

theorem sr2bd2_toNat2 (a b c : ℕ) : ((a : ℤ) + (b : ℤ) * (c : ℤ)).toNat = a + b * c := by
  rw [← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast]

theorem sr2bd2_es_val {m : ℕ} (loc : ℕ → ℤ) (es : List ℕ) (hm : es.length = m)
    (h : ∀ t (ht : t < es.length), loc (21 + t) = (es[t] : ℤ)) :
    (List.range m).map (fun t => loc (21 + t)) = es.map (fun e : ℕ => (e : ℤ)) := by
  subst hm
  apply List.ext_getElem (by simp)
  intro t h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact h t (by simpa using h1)

theorem sr2bd2_es_val' {m : ℕ} (s : State) (es : List ℕ) (hm : es.length = m)
    (h : ∀ t (ht : t < es.length), s.loc (21 + t) = (es[t] : ℤ)) :
    List.map ((fun x => Expr.val s x) ∘ fun t => v (21 + t)) (List.range m) =
      es.map (fun e : ℕ => (e : ℤ)) :=
  sr2bd2_es_val s.loc es hm h

theorem sr2bd2_vcost (m : ℕ) :
    (((List.range m).map (fun t => v (21 + t))).map Expr.cost).sum = m :=
  sr2stT_vars_cost (fun t => 21 + t) m

theorem sr2bd2_masked_all {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w) :
    srListSolsMasked inst sr2stAll = srListSols inst := by
  unfold srListSolsMasked sr2stAll; simp

theorem sr2bd2_frame_es (pre : List ℤ) (hpre : pre.length = 21) (es : List ℕ) (t : ℕ)
    (ht : t < es.length) :
    frame (pre ++ es.map (fun e : ℕ => (e : ℤ))) (21 + t) = (es[t] : ℤ) := by
  simp [frame, List.getD_eq_getElem?_getD, List.getElem?_append_right, hpre, ht]

/-- The pending set after clearing the registered flags. -/
theorem sr2bd2_pend_after {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ₀ μ μ' : ℕ → ℤ} (csr : SrListCsr inst μ₀) {FLAG : ℕ} {reg : Finset ℕ}
    (hreg : reg ⊆ sr2bdPend csr μ FLAG)
    (h : ∀ p < csr.eOff numR, μ' (FLAG + p) = if p ∈ reg then 0 else μ (FLAG + p)) :
    sr2bdPend csr μ' FLAG = sr2bdPend csr μ FLAG \ reg := by
  ext p
  simp only [sr2bdPend, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp, h1⟩
    rw [h p hp] at h1
    split_ifs at h1 with hr
    · exact absurd h1 (by norm_num)
    · exact ⟨⟨hp, h1⟩, hr⟩
  · rintro ⟨⟨hp, h1⟩, hr⟩
    refine ⟨hp, ?_⟩
    rw [h p hp, if_neg hr]; exact h1

/-- Gives of a glue expression: unfold, look up the locals, close the arithmetic. -/
macro "r2g" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval,
  Limits.Addr, frame, sr2bdArgs, sr2stCsrArgs, Function.update_apply, sr2bd2_lit_ne, sr2bd2_toNat1,
  sr2bd2_toNat2, abs_le, $hs,*] <;> omega))

/-! ## 3. The round -/

set_option maxHeartbeats 8000000 in
/-- **S1b-2 from its parts.** -/
theorem sr2bd2_round_of_parts {S : Sr2NodeSpec} {L : Sr2LaySpec} {m : ℕ} (har : Sr2Arity S m)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hPa : Sr2bd2PhaseSpec)
    (hPb : Sr2bd2GcsrSpec) (hPd : Sr2bd2DemSpec) (h : Sr2CapRate S) : Sr2bdRoundRate S := by
  intro ε hε
  obtain ⟨ηc, N0c, Pc, ic, Tc, needC, Cc, Kcc, hηc, hN0c, hCc, hpolyC, hSolC, hRateC⟩ :=
    h (ε / 2) (by positivity)
  obtain ⟨Pa, ia, cTa, cSa, cWa, cDa, hA⟩ := hPa
  obtain ⟨Pb, ib, cTb, cSb, cWb, cDb, hB⟩ := hPb
  obtain ⟨Pd, id, cTd, cSd, cWd, cDd, hD⟩ := hPd
  obtain ⟨sc, kc, hbC⟩ := hpolyC
  obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 16 by positivity)
  set η : ℚ := min q (min (ηc / 2) (1 / 4)) with hηdef
  have hη0 : 0 < η := lt_min (by exact_mod_cast hq0) (lt_min (by linarith) (by norm_num))
  have hηc2 : η ≤ ηc / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη4 : η ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hηε : 8 * (η : ℝ) ≤ ε / 2 := by
    have : (η : ℝ) ≤ q := by exact_mod_cast min_le_left _ _
    linarith
  set Kq : ℕ := ⌈(6 : ℚ) / ηc⌉₊ with hKq
  set N0 := max (max N0c 2) (2 ^ Kq) with hN0
  set c0 := 100 * (cTa + cTb + cTd) + 2 * m + 400 with hc0
  set s0 := sr2bd2C1 cSa cSb cSd cWa cWb cWd (cDa + cDb + cDd) + sc + kc + 2 with hs0
  set k0 := 3 * kc + 6 with hk0
  have hN02 : 2 ≤ N0 := (le_max_right N0c 2).trans (le_max_left _ _)
  refine ⟨η, N0, sr2bd2Prog m Pa ia Pb ib Pc ic Pd id, 0,
    fun N es => Tc N es + c0 * (Nat.log2 N + 6) *
      srExpSizeExact N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
        8 * η),
    sr2bd2Need s0 k0, Cc + 12 * c0, Kcc + 1, hη0, by omega, by positivity,
    sr2bd2_need_poly _ _, ?_, ?_⟩
  swap
  · intro N es hN hdom
    exact sr2bd2_cost hset hdom (hN02.trans hN) hε hη0.le hηε hCc
      (hRateC N es ((le_max_left _ _ |>.trans (le_max_left _ _)).trans hN) hdom)
  intro R lim dp N es numR numI numJ w inst μ csr HIST Kd eb nB nG ROWS GOFF FLAG OUT SCRATCH B
    hN hpre hRS hGS hFS hfl hpB hneed hOUT hdisj
  have hdom := hpre.dom
  have hlen : es.length = m := by simpa using har _ hdom
  have hN2 : 2 ≤ N := hN02.trans hN
  have hNc : N0c ≤ N := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hN
  set PB := polyBound s0 k0 [N, numR, numI, numJ, 2 ^ w] with hPB
  have hPB1 : 1 ≤ PB := by
    rw [hPB]; simp only [polyBound]
    exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (List.prod_pos (by simp)))
  have hNw : (PB : ℤ) ≤ lim.word := hneed.word
  have hNc' : SCRATCH + PB ≤ lim.space := hneed.cells
  have hNs : (lim.space : ℤ) ≤ lim.word := hneed.space
  have hNd : dp + PB ≤ lim.depth := hneed.depth
  have hw1 : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hPB1) hNw
  set Z0 := srExpSizeExact N
      (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + 8 * η) with hZ0
  have hZ01 : 1 ≤ Z0 := srExpSizeExact_pos N _
  have hTTs : c0 * (Nat.log2 N + 6) * Z0 = 100 * (cTa * ((Nat.log2 N + 6) * Z0)) +
      100 * (cTb * ((Nat.log2 N + 6) * Z0)) + 100 * (cTd * ((Nat.log2 N + 6) * Z0)) +
      (2 * m + 400) * ((Nat.log2 N + 6) * Z0) := by rw [hc0]; ring
  have hLZ1 : 1 ≤ (Nat.log2 N + 6) * Z0 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hLZ2 : Z0 ≤ (Nat.log2 N + 6) * Z0 := Nat.le_mul_of_pos_left _ (by omega)
  refine Meets.of_body (body := sr2bd2Body m (ia + 1) (ib + (1 + Pa.length))
    (ic + (1 + Pa.length + Pb.length)) (id + (1 + Pa.length + Pb.length + Pc.length)))
    (by simp [sr2bd2Prog, Program.behind]) ?_
  beta_reduce
  rw [hTTs]
  generalize hLZ : (Nat.log2 N + 6) * Z0 = LZ at hLZ1 hLZ2 ⊢
  generalize hTa : cTa * LZ = Ta
  generalize hTb : cTb * LZ = Tb
  generalize hTd : cTd * LZ = Td
  have hLZm : 2 * m + 400 ≤ (2 * m + 400) * LZ := Nat.le_mul_of_pos_right _ hLZ1
  generalize (2 * m + 400) * LZ = TO at hLZm ⊢
  unfold sr2bd2Body
  refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) ?_ ?_
  rotate_left 2
  · simp [Cond.Safe, Expr.Safe]; exact hw1
  · simp [Cond.cost, Expr.cost]; omega
  · -- empty batch
    have hnB : nB = 0 := by
      simp [Cond.Holds, Expr.val, frame, sr2bdArgs, sr2stCsrArgs] at hc; omega
    subst hnB
    have hpend0 : sr2bdPend csr μ FLAG = ∅ := by
      ext p
      simp only [Finset.notMem_empty, iff_false]
      intro hp
      obtain ⟨k, _⟩ := hpB hp
      exact k.elim0
    refine Ends.setVal 0 ?_ (by simp [Expr.Safe]; omega) (by simp [Expr.cost]; omega)
    refine ⟨∅, Finset.empty_subset _, by simp, hfl, by simp [hpend0], [], by simp, ?_, by simp,
      by simp [Seg], fun _ _ _ _ => rfl⟩
    ext s; simp [sr2bd_mem_solsAt]
  · -- the main branch
    have hnB : 1 ≤ nB := by
      simp [Cond.Holds, Expr.val, frame, sr2bdArgs, sr2stCsrArgs] at hc; omega
    clear hc
    have hG : 0 < nG := Sr2bd2Grp.nG_pos B.grp hnB
    have hpB' : ↑(sr2bdPend csr μ FLAG) ⊆ B.grp.pos csr := fun p hp => hpB hp
    have hGm : B.grp.Mem μ ROWS GOFF := ⟨B.rows_mem, B.goff_mem⟩
    have hnBR : nB ≤ numR := by simpa using Fintype.card_le_of_injective B.rows B.rows_inj
    have hbRb : B.grp.bReads csr ≤ nG * srExpSizeExact N ((S.st (es.map (srExchRate N))).A + η) := by
      rw [sr2bd2_bReads_eq]
      refine le_trans (Finset.sum_le_sum fun g hg => B.grp_reads g (Finset.mem_range.1 hg)) ?_
      simp
    have hngr := B.ngroups
    have hgr : ∀ g < nG, ∑ k ∈ Finset.Ico (B.grp.goff g) (B.grp.goff (g + 1)),
        (if h : k < nB then csr.eOff ((B.grp.rows ⟨k, h⟩).val + 1) - csr.eOff (B.grp.rows ⟨k, h⟩).val
          else 0) ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A + η) := B.grp_reads
    generalize B.grp = G at hpB' hGm hbRb hgr
    clear hpB B
    obtain ⟨parent, tt, htt, inv⟩ := hset _ hdom
    have hFb := hF _ hdom
    have hσ : (0 : ℚ) < sr2LSlack := by sr2_slack
    have hζ0 : 0 ≤ srExchRate N eb := by unfold srExchRate; positivity
    have hshift := hpre.shift
    have hsR := hpre.size.1
    have hsI := hpre.size.2.1
    have hsJ := hpre.size.2.2.1
    have hsA := hpre.size.2.2.2.1
    have hsB := hpre.size.2.2.2.2
    have hord := hpre.ord
    have hkd := hpre.kd
    unfold sr2fsF at hFb
    have i1 := inv.X_nonneg; have i2 := inv.X_le; have i3 := inv.G_nonneg; have i4 := inv.G_lt
    have i5 := inv.dk; have i6 := inv.k_pos; have i7 := inv.d_pos; have i8 := inv.w_lt
    have i9 := inv.A_gt; have i10 := inv.B_gt; have i11 := inv.RG; have i12 := inv.RXG
    have i13 := inv.AG
    clear inv
    set xs := es.map (srExchRate N) with hxs
    set st := S.st xs with hst
    set wo := S.w xs with hwo
    set ζ := srExchRate N eb with hζ
    set dd := S.d xs with hdd
    set Fd := st.R + st.A + st.B - dd + 8 * η with hFd
    have hFd' : sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + 8 * η = Fd := by
      rw [hFd]; rfl
    -- sizes
    set nRd := csr.eOff numR with hnRd
    set LM := csr.lOff (numR * numJ) with hLM
    set bR := G.bReads csr with hbR
    have hRdA : nRd ≤ numR * inst.capA := sr2bd2_eOff_le_capA csr
    have hQ32 : 2 ^ w ≤ 32 * srExpSizeExact N wo := hord.2
    have zbF := @sr2bd2_zb N st.R st.A st.B st.X st.G wo ζ η Fd
      (by linarith) (by linarith) hζ0 (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have zb0 := zbF hsR hsI hsJ hsA hngr hnBR hRdA hQ32 hbRb (sr2bd_size_exch hN2 eb).symm
      (KX := 0) (by omega) (regc := 0) (Nat.zero_le _) (nS := 0) (by omega)
    have z1 := zb0.1
    have z2 := zb0.2.1
    have z3 := zb0.2.2.1
    have z4 := zb0.2.2.2.1
    have z5 := zb0.2.2.2.2.1
    have z6 := zb0.2.2.2.2.2.1
    have z7 := zb0.2.2.2.2.2.2.1
    have z8 := zb0.2.2.2.2.2.2.2.1
    clear zb0
    -- the need
    have hnRdQ : nRd ≤ numR * numI * 2 ^ w := by
      have := sr2stT_eOff_le csr numR le_rfl; rw [mul_assoc]; exact this
    have hLMQ : LM ≤ numR * numJ * 2 ^ w := sr2bd2_lOff_le csr
    have hnGN : nG ≤ N ^ 2 :=
      hngr.trans (sr2bd2_size_le_pow (by omega) (by push_cast; linarith))
    have hcapB3 : inst.capB ≤ N ^ 3 :=
      hsB.trans (sr2bd2_size_le_pow (by omega) (by push_cast; linarith))
    have hbC5 := hbC [N, nG, numI, numJ, 2 ^ w]
    have hT : _ ≤ PB := sr2bd2_need_le (N := N) (nR := numR) (nI := numI) (nJ := numJ)
      (Q := 2 ^ w) (nB := nB) (nG := nG) (nRd := nRd) (LM := LM) (nS := nRd * numJ)
      (capB := inst.capB) (KX := 5 * N ^ 3) (cSa := cSa) (cSb := cSb) (cSd := cSd) (cWa := cWa)
      (cWb := cWb) (cWd := cWd) (cD := cDa + cDb + cDd) hnBR hnRdQ hLMQ hnGN le_rfl hcapB3 le_rfl
      hbC5.1 hbC5.2.1 hbC5.2.2
    set REG := SCRATCH + nB with hREG
    set G0 := REG + nRd with hG0
    set SOLS := G0 + sr2bd2GSize nG nRd numJ LM w with hSOLS
    set CAPS := SOLS + 5 * (nRd * numJ) with hCAPS
    have hgs : sr2bd2GSize nG nRd numJ LM w =
        nG + 1 + 2 * nRd + (nG * numJ + 1) + LM + 2 * 2 ^ w := rfl
    have hspA : G0 + cSa * (1 + nB + 2 ^ w + nRd * nB * 2 ^ w) ≤ lim.space := by omega
    have hspB : SOLS + cSb * (1 + numI * 2 ^ w + 2 ^ w) ≤ lim.space := by omega
    have hspC : CAPS + (needC [N, nG, numI, numJ, 2 ^ w]).cells ≤ lim.space := by omega
    have hspD : CAPS + cSd * (1 + nG + nRd * numJ + numI * 2 ^ w + nRd) ≤ lim.space := by omega
    have hwA : ((cWa * ((1 + nRd) * (1 + nB) * 2 ^ w * (1 + inst.capB)) : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast (by omega : cWa * ((1 + nRd) * (1 + nB) * 2 ^ w * (1 + inst.capB)) ≤ PB)) hNw
    have hwB : ((cWb * ((1 + numI) * (1 + numJ) * 2 ^ w) : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast (by omega : cWb * ((1 + numI) * (1 + numJ) * 2 ^ w) ≤ PB)) hNw
    have hwD : ((cWd * ((1 + numI) * (1 + numJ) * 2 ^ w) : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast (by omega : cWd * ((1 + numI) * (1 + numJ) * 2 ^ w) ≤ PB)) hNw
    have hwC : (((needC [N, nG, numI, numJ, 2 ^ w]).word : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast (by omega : (needC [N, nG, numI, numJ, 2 ^ w]).word ≤ PB)) hNw
    have hwK : ((5 * N ^ 3 : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast (by omega : 5 * N ^ 3 ≤ PB)) hNw
    have hdA : dp + 1 + cDa ≤ lim.depth := by omega
    have hdB : dp + 1 + cDb ≤ lim.depth := by omega
    have hdD : dp + 1 + cDd ≤ lim.depth := by omega
    have hdC : dp + 1 + (needC [N, nG, numI, numJ, 2 ^ w]).depth ≤ lim.depth := by omega
    clear hT
    have hEO : csr.E_OFF + numR < SCRATCH := hpre.room.below _ (Or.inr (Or.inl ⟨by omega, by omega⟩))
    have hLO : csr.L_OFF + numR * numJ < SCRATCH :=
      hpre.room.below _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
    have hEv : μ (csr.E_OFF + numR) = nRd := csr.heOff_mem numR le_rfl
    have hLv : μ (csr.L_OFF + numR * numJ) = LM := csr.hlOff_mem _ le_rfl
    have hCS : CAPS ≤ lim.space := by omega
    have hQz : (2 : ℤ) ^ w = ((2 ^ w : ℕ) : ℤ) := by push_cast; rfl
    have h5z : (nRd : ℤ) * numJ * 5 = ((5 * (nRd * numJ) : ℕ) : ℤ) := by push_cast; ring
    refine Ends.setValThen (nRd : ℤ) ?_ (by r2g [hEv]) (by simp [Expr.cost]; omega)
    refine Ends.setValThen (LM : ℤ) ?_ (by r2g [hLv]) (by simp [Expr.cost]; omega)
    refine Ends.setValThen (REG : ℤ) ?_ (by r2g [hREG]) (by simp [Expr.cost]; omega)
    refine Ends.setValThen (G0 : ℤ) ?_ (by r2g [hG0]) (by simp [Expr.cost]; omega)
    refine Ends.setValThen ((sr2bd2GEI G0 nG : ℕ) : ℤ) ?_ (by r2g [sr2bd2GEI]) (by simp [Expr.cost]; omega)
    refine Ends.setValThen ((sr2bd2GED G0 nG nRd : ℕ) : ℤ) ?_ (by r2g [sr2bd2GEI, sr2bd2GED])
      (by simp [Expr.cost]; omega)
    refine Ends.setValThen ((sr2bd2GLO G0 nG nRd : ℕ) : ℤ) ?_ (by r2g [sr2bd2GED, sr2bd2GLO])
      (by simp [Expr.cost]; omega)
    refine Ends.setValThen ((sr2bd2GLV G0 nG nRd numJ : ℕ) : ℤ) ?_ (by r2g [sr2bd2GLO, sr2bd2GLV])
      (by simp [Expr.cost]; omega)
    refine Ends.setValThen (SOLS : ℤ) ?_ (by r2g [sr2bd2GLV, hSOLS, hgs]) (by simp [Expr.cost]; omega)
    refine Ends.setValThen (CAPS : ℤ) ?_ (by r2g [hCAPS]) (by simp [Expr.cost]; omega)
    -- the phase call
    have hZ0F : Z0 = srExpSizeExact N Fd := by rw [hZ0]; rfl
    have hca : cTa * (1 + nB + nG + nRd + 2 ^ w + bR * 2 ^ eb * 2 ^ w) ≤ 100 * Ta := by
      rw [← hTa]
      have : 1 + nB + nG + nRd + 2 ^ w + bR * 2 ^ eb * 2 ^ w ≤ 100 * LZ := by omega
      calc cTa * _ ≤ cTa * (100 * LZ) := Nat.mul_le_mul_left _ this
        _ = 100 * (cTa * LZ) := by ring
    have hMA := hA [] lim (dp + 1) numR numI numJ w inst μ csr HIST eb nB nG ROWS GOFF FLAG
      SCRATCH REG G0 G hnB hGm hpre.hist hfl hpB'
      (by
        intro a ha
        rcases ha with h | h | h | h | h | h | h
        · exact hpre.room.below a (Or.inr (Or.inl h))
        · exact hpre.room.below a (Or.inr (Or.inr (Or.inl h)))
        · exact hpre.room.below a (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · have := hpre.hist_below; omega
        · omega
        · omega
        · omega)
      (by omega) (by omega) hspA hNs hwA (by omega)
    have hMA' := sr2cd_meets_prefix
      (B := sr2bd2Prog m Pa ia Pb ib Pc ic Pd id)
      (by unfold sr2bd2Prog Program.behind
          exact (List.prefix_append _ _).trans ((List.prefix_append _ _).trans (List.prefix_append _ _)))
      (sr2cd_meets_behind (Q := [sr2bd2Body m (ia + 1) (ib + (1 + Pa.length))
        (ic + (1 + Pa.length + Pb.length)) (id + (1 + Pa.length + Pb.length + Pc.length))]) hMA) R
    refine Ends.callThen hMA' ?_ ⟨by simp [Expr.Safe], by r2g []⟩ (by omega)
      (by simp only [List.map, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil, ← hnRd, ← hbR]; omega)
    intro r μ1 hr
    obtain ⟨ξ, reg, X, hr⟩ := hr
    have hres := hr.1
    have hregP := hr.2.1
    have hhalf := hr.2.2.1
    have hXI := hr.2.2.2.1
    have hREGm := hr.2.2.2.2.1
    have hXb := hr.2.2.2.2.2.1
    have hint := hr.2.2.2.2.2.2.1
    have hfr1 := hr.2.2.2.2.2.2.2
    clear hr
    subst hres
    -- the group CSR call
    have hfr1' : ∀ a < SCRATCH, μ1 a = μ a := hfr1
    clear hfr1
    have hin1 : ∀ a, sr2stIn csr a → μ1 a = μ a := fun a ha => hfr1' a (hpre.room.below a ha)
    set csr1 := sr2nlCsrMove csr hin1 with hcsr1
    have hc1e : csr1.eOff numR = nRd := rfl
    have hc1T : csr1.T_TAB = csr.T_TAB := rfl
    have hc1l : csr1.lOff (numR * numJ) = LM := rfl
    have hGm1 : G.Mem μ1 ROWS GOFF :=
      ⟨fun k => by rw [hfr1' _ (by omega)]; exact hGm.1 k,
        fun g hg => by rw [hfr1' _ (by omega)]; exact hGm.2 g hg⟩
    have hlr1 : ∀ p < csr.lOff (numR * numJ), 0 ≤ μ1 (csr.L_VAL + p) ∧ μ1 (csr.L_VAL + p) < 2 ^ w :=
      fun p hp => by
        rw [hfr1' _ (hpre.room.below _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))))]
        exact hpre.room.lrange p hp
    have hregpos : ↑reg ⊆ G.pos csr := fun p hp => hpB' (hregP hp)
    have hcb : cTb * (1 + nB + nG + nRd + numI * 2 ^ w + (nB + nG) * numJ * 2 ^ w) ≤ 100 * Tb := by
      rw [← hTb]
      have : 1 + nB + nG + nRd + numI * 2 ^ w + (nB + nG) * numJ * 2 ^ w ≤ 100 * LZ := by omega
      calc cTb * _ ≤ cTb * (100 * LZ) := Nat.mul_le_mul_left _ this
        _ = 100 * (cTb * LZ) := by ring
    have hMB := hB [] lim (dp + 1) numR numI numJ w inst μ1 csr1 eb nB nG ROWS GOFF SCRATCH REG G0
      SOLS G hG ξ reg hGm1 hXI hREGm hregpos hlr1
      (by
        intro a ha
        rcases ha with h | h | h | h | h
        · have := hpre.room.below a h; omega
        · omega
        · omega
        · omega
        · rw [hc1e] at h; omega)
      (by rw [hc1e, hc1l]) hspB hNs (by exact_mod_cast hwB) (by omega)
    have hlenA : (Program.behind [sr2bd2Body m (ia + 1) (ib + (1 + Pa.length))
        (ic + (1 + Pa.length + Pb.length)) (id + (1 + Pa.length + Pb.length + Pc.length))] Pa).length =
        1 + Pa.length := by
      simp only [Program.behind, List.length_append, List.length_map, List.length_singleton]
    have hMB0 := sr2cd_meets_behind (Q := Program.behind [sr2bd2Body m (ia + 1) (ib + (1 + Pa.length))
        (ic + (1 + Pa.length + Pb.length)) (id + (1 + Pa.length + Pb.length + Pc.length))] Pa) hMB
    rw [hlenA] at hMB0
    have hMB' := sr2cd_meets_prefix (B := sr2bd2Prog m Pa ia Pb ib Pc ic Pd id)
      (by unfold sr2bd2Prog Program.behind
          exact (List.prefix_append _ _).trans (List.prefix_append _ _)) hMB0 R
    refine Ends.callThen hMB' ?_ ⟨by simp [Expr.Safe], by r2g [hcsr1, sr2nlCsrMove]⟩ (by omega)
      (by simp only [List.map, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil, hc1e, ← hnRd, ← hbR]; omega)
    intro r2 μ2 hr2
    obtain ⟨gcsr, hr2⟩ := hr2
    have hgT := hr2.1
    have hgE := hr2.2.1
    have hgEI := hr2.2.2.1
    have hgED := hr2.2.2.2.1
    have hgLO := hr2.2.2.2.2.1
    have hgLV := hr2.2.2.2.2.2.1
    have hgeO := hr2.2.2.2.2.2.2.1
    have hglO := hr2.2.2.2.2.2.2.2.1
    have hglr := hr2.2.2.2.2.2.2.2.2.1
    have hfr2 := hr2.2.2.2.2.2.2.2.2.2
    clear hr2
    -- the cap call
    have hfr2' : ∀ a < G0, μ2 a = μ1 a := hfr2
    clear hfr2
    have hsz : Sr2SizeEta N (sr2stShift st ζ) ηc (sr2bd2GInst inst csr1 G hG ξ reg) :=
      sr2bd2_sizeEta_mono (sr2bdGroupInst_sizeEta hN2 inst G.inB (G.gof hG) (G.xi ξ)
        (sr2bd2RegF csr1 reg) hpre.size (by linarith) hngr (fun g => G.rowsOf_card hG g)
        (fun g => (sr2bd2_grp_reg_le csr G hG reg g).trans (hgr g g.2))) (by linarith)
    have hdegG : ∀ v i e, e ∈ (sr2bd2GInst inst csr1 G hG ξ reg).E v i →
        sr2stDeg (sr2bd2GInst inst csr1 G hG ξ reg) v i e ≤ Kd + X :=
      fun g i d hd => sr2bd2_gdeg_le csr G hG ξ reg hpre.hist hpre.deg hint g i d hd
    have hKX : Kd + X ≤ 5 * srExpSizeExact N (st.B - wo + ζ + η) :=
      sr2bd2_kc_le hN2 (by linarith) (by linarith) (by linarith) hkd hXb hsB hord.1
    have hlog : Kq ≤ Nat.log2 N := (Nat.le_log2 (by omega)).2 ((le_max_right _ _).trans hN)
    have hKq6 : (6 : ℚ) / ηc ≤ Kq := Nat.le_ceil _
    have h3 : (3 : ℚ) ≤ Nat.log2 N * (ηc - η) := by
      have e3 : (6 : ℚ) / ηc * (ηc / 2) = 3 := by field_simp; ring
      calc (3 : ℚ) = 6 / ηc * (ηc / 2) := e3.symm
        _ ≤ (Nat.log2 N : ℚ) * (ηc - η) :=
          mul_le_mul (hKq6.trans (by exact_mod_cast hlog)) (by linarith) (by positivity)
            (by positivity)
    have h8 : 8 ≤ srExpSizeExact N (ηc - η) :=
      sr2bd2_eight_le (by linarith) (by exact_mod_cast h3)
    have hKc : Kd + X ≤ srExpSizeExact N (st.B + ζ - wo + ηc) := by
      have := sr2bd2_kc_le' (by linarith) (by linarith) hKX h8
      rwa [show st.B - wo + ζ + η + (ηc - η) = st.B + ζ - wo + ηc by ring] at this
    have hKN : Kd + X ≤ 5 * N ^ 3 :=
      hKX.trans (Nat.mul_le_mul_left _ (sr2bd2_size_le_pow (by omega) (by push_cast; linarith)))
    have hKw : (Kd : ℤ) + (X : ℤ) ≤ lim.word := by
      have : ((Kd + X : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hKN) hwK
      push_cast at this; exact this
    have hgeO : gcsr.eOff nG ≤ nRd := hgeO
    have hglO : gcsr.lOff (nG * numJ) ≤ LM := hglO
    have hgin : ∀ a, sr2stIn gcsr a → a < SOLS := by
      intro a ha
      unfold sr2stIn at ha
      rw [hgT, hgE, hgEI, hgED, hgLO, hgLV] at ha
      simp only [sr2bd2GEI, sr2bd2GED, sr2bd2GLO, sr2bd2GLV] at ha
      rcases ha with h | h | h | h | h | h
      · have := hpre.room.below a (Or.inl h); omega
      all_goals omega
    have hnSc : (srListSols (sr2bd2GInst inst csr1 G hG ξ reg)).card ≤ nRd * numJ :=
      (sr2bd2_sols_card_le gcsr (K := numJ) (fun v i e _ => by
        unfold sr2stDeg
        exact (Finset.card_filter_le _ _).trans (by simp))).trans (Nat.mul_le_mul_right _ hgeO)
    have hroom : Sr2Room gcsr lim CAPS :=
      ⟨fun a ha => (hgin a ha).trans_le (by omega),
        by rw [hgLV, pow_succ]; simp only [sr2bd2GLV]; omega, hglr⟩
    have hneedC' : (needC [N, nG, numI, numJ, 2 ^ w]).Ok lim CAPS (dp + 1) :=
      ⟨hwC, hspC, hNs, by omega⟩
    have hMC := hSolC [] lim (dp + 1) N es nG numI numJ w (sr2bd2GInst inst csr1 G hG ξ reg) μ2
      gcsr eb (Kd + X) SOLS CAPS hNc hdom hshift hsz hord hdegG hKc hneedC' hroom
      (by rw [sr2bd2_masked_all]; omega)
      (fun a ha => Or.inl (hgin a ha))
    have hlenB : (Program.behind (Program.behind [sr2bd2Body m (ia + 1) (ib + (1 + Pa.length))
        (ic + (1 + Pa.length + Pb.length)) (id + (1 + Pa.length + Pb.length + Pc.length))] Pa)
        Pb).length = 1 + Pa.length + Pb.length := by
      simp only [Program.behind, List.length_append, List.length_map, List.length_singleton]
    have hMC0 := sr2cd_meets_behind (Q := Program.behind (Program.behind
      [sr2bd2Body m (ia + 1) (ib + (1 + Pa.length))
        (ic + (1 + Pa.length + Pb.length)) (id + (1 + Pa.length + Pb.length + Pc.length))] Pa) Pb)
      hMC
    rw [hlenB] at hMC0
    have hMC' := sr2cd_meets_prefix (B := sr2bd2Prog m Pa ia Pb ib Pc ic Pd id)
      (by unfold sr2bd2Prog Program.behind; exact List.prefix_append _ _) hMC0 R
    refine Ends.callThen hMC' ?_ ⟨?_, ?_⟩ (by omega)
      (by simp only [List.map, List.map_append, Expr.cost, Cond.cost, List.sum_cons, List.sum_nil,
            List.sum_append, ← hnRd, ← hbR, hc1e, sr2stT_vars_cost]; omega)
    rotate_left
    · r2g [hKw]
    · simp only [sr2stCsrArgs, List.map_cons, List.map_nil, List.map_map,
        List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq]
      refine ⟨by r2g [], by r2g [], by r2g [], by r2g [], by r2g [], by r2g [hgT, hc1T], by r2g [hgE],
        by r2g [hgEI], by r2g [hgED, hc1e], by r2g [hgLO, hc1e], by r2g [hgLV, hc1e], by r2g [], by r2g [],
        by r2g [], by r2g [], ?_⟩
      refine sr2bd2_es_val' _ es hlen (fun t ht => ?_)
      dsimp only
      simp (disch := omega) only [Function.update_of_ne]
      have := sr2bd2_frame_es (sr2bdArgs N csr HIST Kd eb nB nG ROWS GOFF ++
        [(FLAG : ℤ), (OUT : ℤ), (SCRATCH : ℤ)]) (by simp [sr2bdArgs, sr2stCsrArgs]) es t ht
      simpa using this
    intro r3 μ3 hr3
    obtain ⟨gl, hr3⟩ := hr3
    have hglnd := hr3.1
    have hglset := hr3.2.1
    have hres3 := hr3.2.2.1
    have hseg := hr3.2.2.2.1
    have hfr3 := hr3.2.2.2.2
    clear hr3
    subst hres3
    -- the de-merge call
    have hfr3' : ∀ a < CAPS, (a < SOLS ∨ SOLS + 5 * gl.length ≤ a) → μ3 a = μ2 a := hfr3
    clear hfr3
    rw [sr2bd2_masked_all] at hglset
    have hlenS0 : gl.length = (srListSols (sr2bd2GInst inst csr1 G hG ξ reg)).card := by
      rw [← List.toFinset_card_of_nodup hglnd, hglset]
    have hlenS : gl.length ≤ nRd * numJ := hlenS0 ▸ hnSc
    have hlow : ∀ a < G0, μ3 a = μ1 a := fun a ha => by
      rw [hfr3' a (by omega) (Or.inl (by omega)), hfr2' a ha]
    have hlow0 : ∀ a < SCRATCH, μ3 a = μ a := fun a ha => by rw [hlow a (by omega), hfr1' a ha]
    have hin3 : ∀ a, sr2stIn csr a → μ3 a = μ a := fun a ha => hlow0 a (hpre.room.below a ha)
    set csr3 := sr2nlCsrMove csr hin3 with hcsr3
    have hc3e : csr3.eOff numR = nRd := rfl
    have hc3l : csr3.lOff (numR * numJ) = LM := rfl
    have hc3T : csr3.T_TAB = csr.T_TAB := rfl
    have hGm3 : G.Mem μ3 ROWS GOFF :=
      ⟨fun k => by rw [hlow0 _ (by omega)]; exact hGm.1 k,
        fun g hg => by rw [hlow0 _ (by omega)]; exact hGm.2 g hg⟩
    have hXI3 : ∀ k : Fin nB, μ3 (SCRATCH + k.val) = ((ξ k).val : ℤ) := fun k => by
      rw [hlow _ (by omega)]; exact hXI k
    have hREG3 : ∀ p < csr3.eOff numR, μ3 (REG + p) = if p ∈ reg then 1 else 0 := fun p hp => by
      rw [hlow _ (by rw [hc3e] at hp; omega)]; exact hREGm p hp
    have hlr3 : ∀ p < csr.lOff (numR * numJ), 0 ≤ μ3 (csr.L_VAL + p) ∧ μ3 (csr.L_VAL + p) < 2 ^ w :=
      fun p hp => by
        rw [hin3 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))]
        exact hpre.room.lrange p hp
    have hsolsub : (sr2bdSolsAt csr3 ↑reg).card ≤ (sr2bdSolsAt csr ↑(sr2bdPend csr μ FLAG)).card :=
      Finset.card_le_card (sr2bdSolsAt_mono csr (Finset.coe_subset.2 hregP))
    -- the de-merge cost
    have hregc : reg.card ≤ bR := sr2bd2_reg_card_le csr G hregpos
    have hgeR : gcsr.eOff nG ≤ reg.card := by
      rw [sr2bd2_eOff_eq gcsr]; exact sr2bd2_greads_le csr1 G hG ξ reg
    have hnS : gl.length ≤ reg.card * (Kd + X) := by
      rw [hlenS0]
      exact (sr2bd2_sols_card_le gcsr hdegG).trans (Nat.mul_le_mul_right _ hgeR)
    have zb1 := zbF hsR hsI hsJ hsA hngr hnBR hRdA hQ32 hbRb (sr2bd_size_exch hN2 eb).symm hKX hregc hnS
    have z9 := zb1.2.2.2.2.2.2.2.2.1
    have z10 := zb1.2.2.2.2.2.2.2.2.2
    clear zb1
    have hwL : w + 1 ≤ Nat.log2 N + 6 := by
      have := sr2bd2_w_le (wo := wo) (by linarith) hord; omega
    have hwr : (w + 1) * reg.card * (Kd + X) ≤ 5 * LZ := by
      rw [← hLZ, mul_assoc]
      calc (w + 1) * (reg.card * (Kd + X)) ≤ (Nat.log2 N + 6) * (5 * Z0) :=
            Nat.mul_le_mul hwL (by rw [hZ0F]; exact z9)
        _ = 5 * ((Nat.log2 N + 6) * Z0) := by ring
    have hcd : cTd * (1 + nB + nG + nRd + numI * 2 ^ w + gl.length + (w + 1) * reg.card * (Kd + X))
        ≤ 100 * Td := by
      rw [← hTd]
      have : 1 + nB + nG + nRd + numI * 2 ^ w + gl.length + (w + 1) * reg.card * (Kd + X) ≤
          100 * LZ := by omega
      calc cTd * _ ≤ cTd * (100 * LZ) := Nat.mul_le_mul_left _ this
        _ = 100 * (cTd * LZ) := by ring
    have hspD' : CAPS + cSd * (1 + nG + gl.length + numI * 2 ^ w + nRd) ≤ lim.space := by
      have : cSd * (1 + nG + gl.length + numI * 2 ^ w + nRd) ≤
          cSd * (1 + nG + nRd * numJ + numI * 2 ^ w + nRd) :=
        Nat.mul_le_mul_left cSd (by omega)
      omega
    have hMD := hD [] lim (dp + 1) numR numI numJ w inst μ3 csr3 eb nB nG ROWS GOFF SCRATCH REG
      SOLS gl.length FLAG OUT CAPS (Kd + X) G hG ξ reg gl hGm3 hXI3 hREG3 hregpos hglnd hglset rfl
      hseg hdegG hlr3
      (by
        intro a ha
        rcases ha with ((h | h | h | h | h) | h) | h
        · have := hpre.room.below a h; omega
        all_goals omega)
      (by omega)
      (by
        intro a ha
        rcases ha with ((h | h | h | h | h) | h) | h
        · rcases hdisj a (Or.inl (Or.inl h)) with h' | h'
          · exact Or.inl h'
          · exact Or.inr (by omega)
        · rcases hdisj a (Or.inl (Or.inr (Or.inr (Or.inl h)))) with h' | h'
          · exact Or.inl h'
          · exact Or.inr (by omega)
        · rcases hdisj a (Or.inl (Or.inr (Or.inr (Or.inr h)))) with h' | h'
          · exact Or.inl h'
          · exact Or.inr (by omega)
        · exact Or.inr (by omega)
        · exact Or.inr (by rw [hc3e] at h; omega)
        · exact Or.inr (by omega)
        · rcases hdisj a (Or.inr h) with h' | h'
          · exact Or.inl h'
          · exact Or.inr (by omega))
      hspD' hNs (by exact_mod_cast hwD) (by omega)
    have hlenC : (Program.behind (Program.behind (Program.behind
        [sr2bd2Body m (ia + 1) (ib + (1 + Pa.length))
        (ic + (1 + Pa.length + Pb.length)) (id + (1 + Pa.length + Pb.length + Pc.length))] Pa)
        Pb) Pc).length = 1 + Pa.length + Pb.length + Pc.length := by
      simp only [Program.behind, List.length_append, List.length_map, List.length_singleton]
    have hMD0 := sr2cd_meets_behind (Q := Program.behind (Program.behind (Program.behind
      [sr2bd2Body m (ia + 1) (ib + (1 + Pa.length))
        (ic + (1 + Pa.length + Pb.length)) (id + (1 + Pa.length + Pb.length + Pc.length))] Pa) Pb)
        Pc) hMD
    rw [hlenC] at hMD0
    have hMD' := sr2cd_meets_prefix (B := sr2bd2Prog m Pa ia Pb ib Pc ic Pd id)
      (by unfold sr2bd2Prog; exact List.prefix_rfl) hMD0 R
    refine Ends.callLast hMD' (fun r4 μ4 h4 => ?_)
      ⟨by simp [Expr.Safe], by r2g [hcsr3, sr2nlCsrMove]⟩ (by omega)
      (by simp only [List.map_append, List.sum_append, sr2bd2_vcost, List.map, Expr.cost, Cond.cost,
            List.sum_cons, List.sum_nil, hc1e, hc3e, ← hnRd, ← hbR]; omega)
    obtain ⟨outL, h4⟩ := h4
    have hond := h4.1
    have hoset := h4.2.1
    have hres4 := h4.2.2.1
    have hoseg := h4.2.2.2.1
    have hfl4 := h4.2.2.2.2.1
    have hfr4 := h4.2.2.2.2.2
    clear h4
    have hfl4' : ∀ p < csr.eOff numR, μ4 (FLAG + p) = if p ∈ reg then 0 else μ (FLAG + p) :=
      fun p hp => by rw [hfl4 p hp, hlow0 _ (by omega)]
    have hpend4 := sr2bd2_pend_after csr hregP hfl4'
    dsimp only
    refine ⟨reg, hregP, hpend4, fun p hp => ?_, by rw [hpend4]; exact hhalf, outL, hond, hoset,
      by simp [hres4], hoseg, fun a ha hk hout => ?_⟩
    · rw [hfl4' p hp]
      split_ifs
      · exact Or.inl rfl
      · exact hfl p hp
    · rw [hfr4 a (by omega) hk hout, hlow0 a ha]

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
# Shared-rows 2.8532298: size fields of the projected family (`ModSr2LayVisKindProjRestCostSize`)

Prefix `sr2lvkprz`. The fields `tlog`, `tsz`, `isize`, `sz` of `Sr2lvkprCost`:
* `sr2lvkprz_Mt_le`: `M t ≤ 3 Lr + M nb` (`Σ lam ≤ 3`);
* `sr2lvkprz_Lr_le`: `σ Lr ≤ nb B M t` (`Σ lam ≥ σ`, coverage);
* `sr2lvkprz_isize`: `incSize ≤ 9 · 2^{M t price} 2^w` (every leg exponent is at most the price
  bits, `sr2lvkprk_legs`), then the price field;
* `sr2lvkprz_sz`: digits `nK + Bt ≤ n (Cw + 4)`, outer bins from `sr2lvkprp_nOut`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Size

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
  (hF : Sr2StepFBound S)
  {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
  {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))

include hL hset hF hW hη hdom in
/-- `M t ≤ 3 Lr + M nb`. -/
theorem sr2lvkprz_Mt_le :
    ((sr2lvkpMB L W * sr2lvkpT L W η N es : ℕ) : ℝ) ≤
      3 * sr2lvkdLr L η N + sr2lvkpMB L W * L.nb := by
  have hM : (0 : ℝ) < sr2lvkpMB L W := by exact_mod_cast sr2lvkprx_MB_pos L W
  have hLr0 : 0 ≤ sr2lvkdLr L η N := sr2lvkprx_Lr_nonneg L hη N
  have ht : sr2lvkpT L W η N es ≤ ∑ j, sr2lvkpNs L W η N es j := Nat.div_le_self _ _
  have hlam : ∀ j, (0 : ℝ) ≤ ((sr2lvkpLam L W N es j : ℚ) : ℝ) := fun j => by
    exact_mod_cast sr2lvkprf_lam_nonneg hL hW hdom j
  have hns : ∀ j, (sr2lvkpNs L W η N es j : ℝ) ≤
      ((sr2lvkpLam L W N es j : ℚ) : ℝ) * sr2lvkdLr L η N / sr2lvkpMB L W + 1 := fun j => by
    unfold sr2lvkpNs sr2lnkNs
    exact (Nat.ceil_lt_add_one (by have := hlam j; positivity)).le
  have hΛ : ∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ) ≤ 3 := by
    have := sr2lvkprg_lam_le hL hset hF hW hdom
    have h' : ((∑ j, sr2lvkpLam L W N es j : ℚ) : ℝ) ≤ 3 := by exact_mod_cast this
    push_cast at h'; exact h'
  have hsum : ∑ j, (((sr2lvkpLam L W N es j : ℚ) : ℝ) * sr2lvkdLr L η N / sr2lvkpMB L W + 1) ≤
      3 * sr2lvkdLr L η N / sr2lvkpMB L W + L.nb := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have : (∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ)) * sr2lvkdLr L η N ≤ 3 * sr2lvkdLr L η N :=
      mul_le_mul_of_nonneg_right hΛ hLr0
    have := div_le_div_of_nonneg_right this hM.le
    linarith
  have h1 : (sr2lvkpT L W η N es : ℝ) ≤ 3 * sr2lvkdLr L η N / sr2lvkpMB L W + L.nb := by
    calc (sr2lvkpT L W η N es : ℝ) ≤ ((∑ j, sr2lvkpNs L W η N es j : ℕ) : ℝ) := by
          exact_mod_cast ht
      _ = ∑ j, (sr2lvkpNs L W η N es j : ℝ) := by push_cast; rfl
      _ ≤ _ := (Finset.sum_le_sum fun j _ => hns j).trans hsum
  push_cast
  calc (sr2lvkpMB L W : ℝ) * sr2lvkpT L W η N es
      ≤ (sr2lvkpMB L W : ℝ) * (3 * sr2lvkdLr L η N / sr2lvkpMB L W + L.nb) :=
        mul_le_mul_of_nonneg_left h1 hM.le
    _ = _ := by field_simp

include hL hset hF hW hη hdom in
/-- **The `tlog` field.** -/
theorem sr2lvkprz_tlog {K0 : ℕ}
    (hK : 3 * (1 + (η : ℝ) / sr2LSlack) + 3 * ((2 * L.nb + 4) / sr2LSlack) +
      sr2lvkpMB L W * L.nb ≤ K0) :
    sr2lvkpMB L W * sr2lvkpT L W η N es ≤ K0 * (Nat.log2 N + 1) := by
  have h := sr2lvkprz_Mt_le hL hset hF hW hη hdom
  have hσ : (0 : ℝ) < sr2LSlack := by exact_mod_cast sr2LSlack_pos
  have hηR : (0 : ℝ) ≤ η := by exact_mod_cast hη
  have hLrE : sr2lvkdLr L η N = (Nat.log2 N : ℝ) * (1 + (η : ℝ) / sr2LSlack) +
      (2 * L.nb + 4) / sr2LSlack := by
    unfold sr2lvkdLr; push_cast; ring
  rw [hLrE] at h
  have ha : 0 ≤ (η : ℝ) / sr2LSlack := div_nonneg hηR hσ.le
  have hb : 0 ≤ (2 * (L.nb : ℝ) + 4) / sr2LSlack := div_nonneg (by positivity) hσ.le
  have hc : 0 ≤ (sr2lvkpMB L W : ℝ) * L.nb := by positivity
  have h1 : 3 * (1 + (η : ℝ) / sr2LSlack) ≤ K0 := by linarith
  have hn : (0 : ℝ) ≤ Nat.log2 N := Nat.cast_nonneg _
  have h3 : (Nat.log2 N : ℝ) * (3 * (1 + (η : ℝ) / sr2LSlack)) ≤ (Nat.log2 N : ℝ) * K0 :=
    mul_le_mul_of_nonneg_left h1 hn
  have : ((sr2lvkpMB L W * sr2lvkpT L W η N es : ℕ) : ℝ) ≤
      ((K0 * (Nat.log2 N + 1) : ℕ) : ℝ) := by
    push_cast at h ⊢; nlinarith
  exact_mod_cast this

include hL hW hη hdom in
/-- `σ Lr ≤ nb B M t`. -/
theorem sr2lvkprz_Lr_le
    (hN : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℝ) ≤ (sr2LSlack : ℝ) * (Nat.log2 N : ℕ)) :
    (sr2LSlack : ℝ) * sr2lvkdLr L η N ≤ (L.nb * sr2lvkdB L W : ℝ) *
      ((sr2lvkpMB L W * sr2lvkpT L W η N es : ℕ) : ℝ) := by
  obtain ⟨-, hks, hcov, -⟩ := sr2lvkprf_group hL hW hη hdom hN (fun _ => 0) (fun _ => le_rfl)
  have hs := sr2lvkprf_sum_ge hL hW hdom
  have hsR : (sr2LSlack : ℝ) ≤ ∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ) := by
    have : ((sr2LSlack : ℚ) : ℝ) ≤ ((∑ j, sr2lvkpLam L W N es j : ℚ) : ℝ) := by exact_mod_cast hs
    push_cast at this; exact this
  have hLr0 : 0 ≤ sr2lvkdLr L η N := sr2lvkprx_Lr_nonneg L hη N
  calc (sr2LSlack : ℝ) * sr2lvkdLr L η N
      ≤ (∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ)) * sr2lvkdLr L η N :=
        mul_le_mul_of_nonneg_right hsR hLr0
    _ = ∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ) * sr2lvkdLr L η N := by rw [Finset.sum_mul]
    _ ≤ ∑ _j : Fin L.nb, (sr2lvkdB L W : ℝ) *
          ((sr2lvkpMB L W * sr2lvkpT L W η N es : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun j _ => (hcov j).trans ?_
        have : sr2lvkpT L W η N es * sr2lvkpKs L W η N es j * sr2lvkpMB L W ≤
            sr2lvkdB L W * (sr2lvkpMB L W * sr2lvkpT L W η N es) := by
          calc _ = sr2lvkpKs L W η N es j * (sr2lvkpMB L W * sr2lvkpT L W η N es) := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ (hks j)
        exact_mod_cast this
    _ = _ := by simp; ring

include hL hset hF hW hη hdom in
/-- **The `tsz` field.** -/
theorem sr2lvkprz_tsz
    (hN : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℝ) ≤ (sr2LSlack : ℝ) * (Nat.log2 N : ℕ))
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    (hsz : Sr2SizeEta N (S.st (sr2lvkdXs N es)) η inst) {K0 : ℕ}
    (hK : 3 * (1 + (η : ℝ) / sr2LSlack) + 3 * ((2 * L.nb + 4) / sr2LSlack) +
      sr2lvkpMB L W * L.nb ≤ K0)
    (hK2 : (L.nb * sr2lvkdB L W : ℝ) / sr2LSlack * (3 + 2 * η) ≤ K0) :
    sr2lvkpT L W η N es ≤ K0 * (Nat.log2 N + 1) ∧
      numR * numJ ≤ 2 ^ (sr2lvkpMB L W * sr2lvkpT L W η N es * K0) := by
  have htl := sr2lvkprz_tlog hL hset hF hW hη hdom hK
  have hM1 : 1 ≤ sr2lvkpMB L W := sr2lvkprx_MB_pos L W
  refine ⟨(Nat.le_mul_of_pos_left _ hM1).trans htl, ?_⟩
  set xs := sr2lvkdXs N es
  set n := Nat.log2 N
  obtain ⟨_, _, _, hinv⟩ := hset xs hdom
  have hFle := hF xs hdom
  simp only [sr2fsF] at hFle
  have := hinv.X_nonneg; have := hinv.G_nonneg; have := hinv.G_lt; have := hinv.w_lt
  have := hinv.A_gt; have := hinv.B_gt; have := hinv.RG; have := hinv.X_le
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hσR : (0 : ℝ) < sr2LSlack := by exact_mod_cast hσ
  have hR0 : (0 : ℚ) ≤ (S.st xs).R + η := by linarith
  have hB0 : (0 : ℚ) ≤ (S.st xs).B - (S.st xs).G + η := by linarith
  have hd1 := srDyadicExpExact_le_mul n hR0
  have hd2 := srDyadicExpExact_le_mul n hB0
  have hcovS := sr2lvkprz_Lr_le hL hW hη hdom hN
  have hn := sr2lvkprf_Lr_ge L hη N
  set Mt : ℝ := ((sr2lvkpMB L W * sr2lvkpT L W η N es : ℕ) : ℝ)
  have hMt : 0 ≤ Mt := Nat.cast_nonneg _
  have hηR : (0 : ℝ) ≤ η := by exact_mod_cast hη
  have hnMt : (n : ℝ) ≤ (L.nb * sr2lvkdB L W : ℝ) / sr2LSlack * Mt := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hσR]; nlinarith
  have hrate : ((S.st xs).R : ℝ) + η + (((S.st xs).B : ℝ) - (S.st xs).G + η) ≤ 3 + 2 * η := by
    have : (S.st xs).R + η + ((S.st xs).B - (S.st xs).G + η) ≤ 3 + 2 * η := by linarith
    exact_mod_cast this
  have hexp : ((srDyadicExpExact n ((S.st xs).R + η) + srDyadicExpExact n ((S.st xs).B -
      (S.st xs).G + η) : ℕ) : ℝ) ≤ ((sr2lvkpMB L W * sr2lvkpT L W η N es * K0 : ℕ) : ℝ) := by
    push_cast at hd1 hd2 hrate ⊢
    have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have h1 : (n : ℝ) * ((S.st xs).R + η) + n * ((S.st xs).B - (S.st xs).G + η) ≤
        n * (3 + 2 * η) := by nlinarith
    have h0 : (0 : ℝ) ≤ 3 + 2 * η := by linarith
    have h2 : (n : ℝ) * (3 + 2 * η) ≤ (L.nb * sr2lvkdB L W : ℝ) / sr2LSlack * Mt * (3 + 2 * η) :=
      mul_le_mul_of_nonneg_right hnMt h0
    have h3 : (L.nb * sr2lvkdB L W : ℝ) / sr2LSlack * Mt * (3 + 2 * η) ≤ Mt * K0 := by
      have := mul_le_mul_of_nonneg_left hK2 hMt; nlinarith
    simp only [Mt] at h2 h3; push_cast at h2 h3
    nlinarith
  have hexpN : srDyadicExpExact n ((S.st xs).R + η) + srDyadicExpExact n ((S.st xs).B -
      (S.st xs).G + η) ≤ sr2lvkpMB L W * sr2lvkpT L W η N es * K0 := by exact_mod_cast hexp
  calc numR * numJ ≤ srExpSizeExact N ((S.st xs).R + η) *
        srExpSizeExact N ((S.st xs).B - (S.st xs).G + η) := Nat.mul_le_mul hsz.1 hsz.2.2.1
    _ = 2 ^ (srDyadicExpExact n ((S.st xs).R + η) + srDyadicExpExact n ((S.st xs).B -
        (S.st xs).G + η)) := by unfold srExpSizeExact; rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hexpN

end Size

/-! ## `isize` -/

/-- **`incSize ≤ 9 · 2^{M t price} · 2^w`** for the projected entry. -/
theorem sr2lvkprz_incSize {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) (η : ℚ) (N : ℕ)
    (es : List ℕ) (ht : 1 ≤ sr2lvkpT L W η N es) (w : ℕ) :
    (incSize (incMixDims (sr2lvkpEnt L W η N es).1 (sr2lvkpEnt L W η N es).2)
        (sr2lvkpT L W η N es) (2 * 2 ^ w) : ℝ) ≤
      9 * (2 : ℝ) ^ ((((sr2lvkpEnt L W η N es).2 * sr2lvkpT L W η N es : ℕ) : ℝ) *
        incMixPrice (sr2lvkpEnt L W η N es).1) * (2 : ℝ) ^ w := by
  set t := sr2lvkpT L W η N es
  set ks := sr2lvkpKs L W η N es
  have hlegs := fun j => sr2lvkprk_legs hW (sr2lvkpMB L W) j
  choose bc ab ac acu abu cu hdj h1 h2 h3 h4 using hlegs
  have hd : incMixDims (sr2lvkpEnt L W η N es).1 (sr2lvkpEnt L W η N es).2 =
      ⟨∏ j, (2 ^ bc j) ^ ks j, ∏ j, (2 ^ ab j) ^ ks j, ∏ j, (2 ^ ac j) ^ ks j,
        ∏ j, (2 ^ acu j) ^ ks j, ∏ j, (2 ^ abu j) ^ ks j, ∏ j, (2 ^ cu j) ^ ks j⟩ := by
    rw [sr2lvkprd_ent]; simp only [hdj]; rfl
  have key1 : ∀ e : Fin L.nb → ℕ, ∏ j, (2 ^ e j) ^ ks j = 2 ^ ∑ j, ks j * e j := fun e => by
    simpa using sr2lvkprd_pow e ks 1
  set A : (Fin L.nb → ℕ) → ℕ := fun e => ∑ j, ks j * e j
  have hn : incSize (incMixDims (sr2lvkpEnt L W η N es).1 (sr2lvkpEnt L W η N es).2) t
      (2 * 2 ^ w) ≤ 2 ^ (A acu + A abu + A cu) +
        2 ^ (t * (A ab + A ac + A acu + A abu)) * (2 * 2 ^ w) +
        2 ^ (t * (A bc + A ab + A abu)) * (2 * 2 ^ w) +
        2 ^ (t * (A bc + A ac + A acu + A cu)) * (2 * (2 * 2 ^ w)) := by
    rw [hd]; unfold incSize; simp only [key1]
    have e1 : 2 ^ A acu * 2 ^ A abu * 2 ^ A cu = 2 ^ (A acu + A abu + A cu) := by
      rw [← pow_add, ← pow_add]
    have e2 : (2 ^ A ab) ^ t * (2 ^ A ac) ^ t * (2 ^ A acu) ^ t * (2 ^ A abu) ^ t =
        2 ^ (t * (A ab + A ac + A acu + A abu)) := by
      rw [← mul_pow, ← mul_pow, ← mul_pow, ← pow_add, ← pow_add, ← pow_add, ← pow_mul,
        mul_comm]
    have e3 : (2 ^ A bc) ^ t * (2 ^ A ab) ^ t * (2 ^ A abu) ^ t =
        2 ^ (t * (A bc + A ab + A abu)) := by
      rw [← mul_pow, ← mul_pow, ← pow_add, ← pow_add, ← pow_mul, mul_comm]
    have e4 : (2 ^ A bc) ^ t * (2 ^ A ac) ^ t * (2 ^ A acu) ^ t * (2 ^ A cu) ^ t =
        2 ^ (t * (A bc + A ac + A acu + A cu)) := by
      rw [← mul_pow, ← mul_pow, ← mul_pow, ← pow_add, ← pow_add, ← pow_add, ← pow_mul,
        mul_comm]
    simp only [A] at e1 e2 e3 e4 ⊢
    rw [e1, e2, e3, e4]
    gcongr
    exact Nat.sub_le _ _
  set P : ℝ := (((sr2lvkpEnt L W η N es).2 * t : ℕ) : ℝ) * incMixPrice (sr2lvkpEnt L W η N es).1
  have hP : P = (t : ℝ) * ∑ j, (ks j : ℝ) * (((sr2lvkpMB L W) : ℝ) * (sr2lvkdTy L W j).price) := by
    simp only [P, sr2lvkpEnt, sr2itFactors_price]; push_cast
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hc : ∀ j, 0 ≤ (sr2lvkdTy L W j).price := sr2lvkprx_price_nonneg hW
  have hks : ∀ j, (0 : ℝ) ≤ (ks j : ℝ) := fun j => Nat.cast_nonneg _
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hsum : ∀ e : Fin L.nb → ℕ, (∀ j, (e j : ℝ) ≤ ((sr2lvkpMB L W) : ℝ) * (sr2lvkdTy L W j).price) →
      ((t * A e : ℕ) : ℝ) ≤ P := fun e he => by
    rw [hP]; push_cast
    simp only [A]; push_cast
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by linarith)
    exact mul_le_mul_of_nonneg_left (he j) (hks j)
  have hP0 : 0 ≤ P := by
    rw [hP]; exact mul_nonneg (by linarith) (sum_nonneg fun j _ => mul_nonneg (hks j)
      (mul_nonneg (Nat.cast_nonneg _) (hc j)))
  have hpow : ∀ e : ℕ, (e : ℝ) ≤ P → (2 : ℝ) ^ e ≤ (2 : ℝ) ^ P := fun e he => by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he
  have hA : ∀ (e1 e2 e3 e4 : Fin L.nb → ℕ), (∀ j, ((e1 j + e2 j + e3 j + e4 j : ℕ) : ℝ) ≤
      ((sr2lvkpMB L W) : ℝ) * (sr2lvkdTy L W j).price) → ((t * (A e1 + A e2 + A e3 + A e4) : ℕ) : ℝ) ≤ P :=
    fun e1 e2 e3 e4 he => by
      have := hsum (fun j => e1 j + e2 j + e3 j + e4 j) he
      simp only [A, mul_add, ← sum_add_distrib] at this ⊢
      convert this using 3
  have hX2 := hpow _ (hA ab ac acu abu (fun j => h1 j))
  have hX3 := hpow _ (hA bc ab abu (fun _ => 0) (fun j => by simpa using h2 j))
  have hX4 := hpow _ (hA bc ac acu cu (fun j => h3 j))
  have hX1 : (2 : ℝ) ^ (A acu + A abu + A cu) ≤ (2 : ℝ) ^ P := by
    refine hpow _ ?_
    have := hA acu abu cu (fun _ => 0) (fun j => by simpa using h4 j)
    have hz : A (fun _ => 0) = 0 := by simp [A]
    have h'n : A acu + A abu + A cu ≤ t * (A acu + A abu + A cu + A fun _ => 0) := by
      rw [hz, add_zero]; exact Nat.le_mul_of_pos_left _ ht
    have h' : ((A acu + A abu + A cu : ℕ) : ℝ) ≤ ((t * (A acu + A abu + A cu + A fun _ => 0) : ℕ) :
        ℝ) := by exact_mod_cast h'n
    linarith
  have hnR : (incSize (incMixDims (sr2lvkpEnt L W η N es).1 (sr2lvkpEnt L W η N es).2) t
      (2 * 2 ^ w) : ℝ) ≤ (2 : ℝ) ^ (A acu + A abu + A cu) +
        (2 : ℝ) ^ (t * (A ab + A ac + A acu + A abu)) * (2 * 2 ^ w) +
        (2 : ℝ) ^ (t * (A bc + A ab + A abu)) * (2 * 2 ^ w) +
        (2 : ℝ) ^ (t * (A bc + A ac + A acu + A cu)) * (2 * (2 * 2 ^ w)) := by
    exact_mod_cast hn
  have hX3' : (2 : ℝ) ^ (t * (A bc + A ab + A abu)) ≤ (2 : ℝ) ^ P := by
    simpa [A] using hX3
  have hw1 : (1 : ℝ) ≤ (2 : ℝ) ^ w := one_le_pow₀ (by norm_num)
  have hw0 : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ w := by positivity
  have m1 := mul_le_mul_of_nonneg_right hX2 hw0
  have m2 := mul_le_mul_of_nonneg_right hX3' hw0
  have m3 := mul_le_mul_of_nonneg_right hX4 (by positivity : (0 : ℝ) ≤ 2 * (2 * (2 : ℝ) ^ w))
  have hP1 : (1 : ℝ) ≤ (2 : ℝ) ^ P := Real.one_le_rpow (by norm_num) hP0
  have m4 : (2 : ℝ) ^ P ≤ (2 : ℝ) ^ P * (2 : ℝ) ^ w := le_mul_of_one_le_right (by linarith) hw1
  nlinarith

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
# Shared-rows 2.8532298: the cost fields of the projected family (`ModSr2LayVisKindProjRestCostDone`)

Prefix `sr2lvkpry`. `sr2lvkpr_cost_done : type_of% @sr2lvkpr_cost`:
* `price` (`sr2lvkprp_price`), `tlog`, `tsz`, `isize` (`ModSr2LayVisKindProjRestCostSize`);
* `sr2lvkpry_sz`: digits, radix, classes, outer bins, pools;
* `sr2lvkpry_nT`: `#tuples ≤ N^{B − w + k}` (`FF + FO ≤ n (B − w − k)`, `sr2lvkprc_FFO`), then the
  generic work bound `sr2lvkdw_work` with outer bins from the price field;
* `sr2lvkpry_cand`: `capA · lMass ≤ N^{η'} Ω` (`sr2lvkdt_omega`, child `A = st.A`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Fields

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
  (hF : Sr2StepFBound S)
  {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
  {η : ℚ} (hη : 0 ≤ η) (hηm : η ≤ sr2LSlack ^ 2 / 16) {N : ℕ} {es : List ℕ}
  (hdom : S.dom (sr2lvkdXs N es))
  (hN : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℝ) ≤ (sr2LSlack : ℝ) * (Nat.log2 N : ℕ))
  (hBig : sr2lvkpBig L W (sr2lvkpMB L W))
  (hn : 16 * (3 * (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) +
      (L.nb * sr2lvkpMB L W : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 8) ≤
        3 * ((sr2LSlack : ℚ) : ℝ) * (Nat.log2 N : ℝ))
include hL hset hF hW hη hηm hdom hN hBig hn

/-- **The tuples**: `#tups ≤ N^{B − w + k}`. -/
theorem sr2lvkpry_nT (hN1 : 1 ≤ N) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) (φ)
    (ξ : ℕ → ZMod (2 ^ w)) :
    (((sr2lvkpFamAt S L W η N es inst π rd).tups φ ξ).length : ℝ) ≤
      (N : ℝ) ^ ((((S.st (sr2lvkdXs N es)).B - S.w (sr2lvkdXs N es) +
        L.k (sr2lvkdXs N es) : ℚ)) : ℝ) := by
  set xs := sr2lvkdXs N es
  set n := Nat.log2 N
  set g := sr2lvkpPar L W η N es (sr2lvkpWord L W η N es φ)
  obtain ⟨_, _, _, hinv⟩ := hset xs hdom
  have := hinv.k_pos; have := sr2LSlack_pos; have := hinv.w_lt; have := hinv.B_gt
  have hk0 : (0 : ℚ) ≤ L.k xs := by linarith
  have hr0 : (0 : ℚ) ≤ (S.st xs).B - S.w xs + L.k xs := by linarith
  have hN0 : (0 : ℝ) ≤ (N : ℝ) ^ ((((S.st xs).B - S.w xs + L.k xs : ℚ)) : ℝ) :=
    Real.rpow_nonneg (by positivity) _
  by_cases h : 0 < numR ∧ 0 < numJ
  swap
  · have ht : (sr2lvkpFamAt S L W η N es inst π rd).tups φ ξ = [] := dif_neg h
    rw [ht]; simpa using hN0
  have ht : (sr2lvkpFamAt S L W η N es inst π rd).tups φ ξ = sr2lvtTups inst π
      (sr2lvkpFrameOf L W η N es π φ) rd ξ
      (sr2lvkpLabOf L W η N es π ⟨0, h.1⟩ ⟨0, h.2⟩ φ) := dif_pos h
  rw [ht, sr2lvt_len]
  have h1 := sr2lvkdw_trips_le g (sr2lvkpi_par_ok L W η N es _)
  have h1' : (g.trips.length : ℝ) ≤ (2 : ℝ) ^ ((2 * g.nK + (g.FF + g.FO) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    have : (2 : ℕ) ^ g.nK * (2 ^ g.nK * 2 ^ (g.FF + g.FO)) = 2 ^ (2 * g.nK + (g.FF + g.FO)) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    rw [this] at h1
    exact_mod_cast h1
  refine h1'.trans ?_
  have hFFO : ((g.FF + g.FO : ℕ) : ℝ) ≤ (n : ℝ) * (((S.st xs).B - S.w xs - L.k xs : ℚ) : ℝ) :=
    sr2lvkprc_FFO hL hset hW hdom hF hη hBig hηm hn _
  have hnK : (g.nK : ℝ) ≤ (n : ℝ) * ((L.k xs : ℚ) : ℝ) := by
    have h := Nat.floor_le (mul_nonneg hk0 (Nat.cast_nonneg n : (0 : ℚ) ≤ n))
    have h' : ((⌊L.k xs * (n : ℚ)⌋₊ : ℕ) : ℝ) ≤ ((L.k xs * (n : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    change ((⌊L.k xs * (n : ℚ)⌋₊ : ℕ) : ℝ) ≤ _
    linarith
  have hexp : ((2 * g.nK + (g.FF + g.FO) : ℕ) : ℝ) ≤
      (n : ℝ) * ((((S.st xs).B - S.w xs + L.k xs : ℚ)) : ℝ) := by
    have e : ((2 * g.nK + (g.FF + g.FO) : ℕ) : ℝ) = 2 * (g.nK : ℝ) + ((g.FF + g.FO : ℕ) : ℝ) := by
      push_cast; ring
    rw [e]
    push_cast at hFFO hnK ⊢
    nlinarith
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans
    (sr2lvkdp_two_rpow_le hN1 (by exact_mod_cast hr0))

/-- `RepW` is monotone in the widths. -/
theorem sr2lvkpry_repW_mono {x y : ℕ → ℕ} (hxy : ∀ g, x g ≤ y g) :
    sr2lvkpRepW L W η N es x ≤ sr2lvkpRepW L W η N es y := by
  unfold sr2lvkpRepW
  refine sum_le_sum fun g _ => ?_
  split
  · exact Nat.mul_le_mul_left _ (hxy g)
  · exact le_rfl

set_option maxHeartbeats 1000000 in
/-- **The `sz` field.** -/
theorem sr2lvkpry_sz (hN2 : 2 ≤ N) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    (hsz : Sr2SizeEta N (S.st (sr2lvkdXs N es)) η inst)
    (hP : nP ≤ srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - S.w (sr2lvkdXs N es) + η))
    {K0 : ℕ} (hK : sr2lvkdsCw L W + 2 * L.nb + 6 + 2 * (η : ℝ) ≤ K0) :
    (sr2lvkpFamAt S L W η N es inst π rd).nd ≤ N ^ K0 ∧
      (sr2lvkpFamAt S L W η N es inst π rd).rad ≤ N ^ K0 ∧
      (∀ φ, (((sr2lvkpFamAt S L W η N es inst π rd).frame φ).nCls ≤ N ^ K0 ∧
        ((sr2lvkpFamAt S L W η N es inst π rd).frame φ).nOut ≤ N ^ K0 ∧
        ((sr2lvkpFamAt S L W η N es inst π rd).frame φ).nCls ≤
          numR * (sr2lvkpFamAt S L W η N es inst π rd).nPv)) ∧
      (sr2lvkpFamAt S L W η N es inst π rd).nPv ≤ N ^ K0 := by
  set xs := sr2lvkdXs N es
  set n := Nat.log2 N
  set Gd := sr2lvkpGd L W N es
  have hN1 : 1 ≤ N := by omega
  have hn1 : 1 ≤ n := (Nat.le_log2 (by omega)).2 (by simpa using hN2)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨_, _, _, hinv⟩ := hset xs hdom
  have hFle := hF xs hdom
  simp only [sr2fsF] at hFle
  have := hinv.X_nonneg; have := hinv.G_nonneg; have := hinv.G_lt; have := hinv.w_lt
  have := hinv.A_gt; have := hinv.B_gt; have := hinv.RG; have := hinv.X_le; have := hinv.dk
  have := hinv.k_pos; have := hinv.d_pos; have := hinv.RXG
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hηR : (0 : ℝ) ≤ η := by exact_mod_cast hη
  have hab : ∀ j, (0 : ℚ) ≤ |(W j).m| + |(W j).f| + |(L.blk j).s.R - (W j).m| + |(W j).o| +
      |(sr2lvkdProd L W j).b| := fun j => by positivity
  have hCw : 0 ≤ sr2lvkdsCw L W := by
    unfold sr2lvkdsCw; exact_mod_cast Finset.sum_nonneg fun j _ => hab j
  have hnb : (0 : ℝ) ≤ L.nb := Nat.cast_nonneg _
  have hle : ∀ x : ℝ, x ≤ K0 → (n : ℝ) * x ≤ n * K0 := fun x hx =>
    mul_le_mul_of_nonneg_left hx (by positivity)
  -- pools and rows
  have hR0 : (0 : ℚ) ≤ (S.st xs).R + η := by linarith
  have hP0 : (0 : ℚ) ≤ (S.st xs).B - S.w xs + η := by linarith
  have hd1 := srDyadicExpExact_le_mul n hR0
  have hdP := srDyadicExpExact_le_mul n hP0
  have hRB : (((S.st xs).R + η : ℚ) : ℝ) + (((S.st xs).B - S.w xs + η : ℚ) : ℝ) ≤ 3 + 2 * η := by
    have : (S.st xs).R + η + ((S.st xs).B - S.w xs + η) ≤ 3 + 2 * η := by linarith
    exact_mod_cast this
  have hPB : (((S.st xs).B - S.w xs + η : ℚ) : ℝ) ≤ 3 + 2 * η := by
    have : (S.st xs).B - S.w xs + η ≤ 3 + 2 * η := by linarith
    exact_mod_cast this
  have hnP : nP ≤ N ^ K0 :=
    hP.trans (sr2lvkds_two_pow_le' hN1 (hdP.trans (hle _ (by linarith))))
  have hCls : numR * nP ≤ N ^ K0 := by
    refine (Nat.mul_le_mul hsz.1 hP).trans ?_
    unfold srExpSizeExact; rw [← pow_add]
    apply sr2lvkds_two_pow_le' hN1
    have h1 := mul_le_mul_of_nonneg_left hRB (by positivity : (0 : ℝ) ≤ n)
    have h2 := hle (3 + 2 * η) (by linarith)
    push_cast
    linarith
  -- outer bins
  have hR : numR ≤ srExpSizeExact N ((S.st xs).R + η) := hsz.1
  have hbmix : ((L.mix xs (fun j => (sr2lvkdProd L W j).b) : ℚ) : ℝ) ≤ sr2lvkdsCw L W := by
    have h1 := sr2lvkds_mix_le hL hdom (fun j => (sr2lvkdProd L W j).b)
    have h2 : ∑ j, |(sr2lvkdProd L W j).b| ≤ ∑ j, (|(W j).m| + |(W j).f| +
        |(L.blk j).s.R - (W j).m| + |(W j).o| + |(sr2lvkdProd L W j).b|) :=
      Finset.sum_le_sum fun j _ => by
        have := abs_nonneg (W j).m; have := abs_nonneg (W j).f; have := abs_nonneg (W j).o
        have := abs_nonneg ((L.blk j).s.R - (W j).m); linarith
    unfold sr2lvkdsCw; exact_mod_cast h1.trans h2
  have hσv : ((sr2LSlack : ℚ) : ℝ) = 1 / 10 ^ 9 := by rw [sr2LSlack_eq]; norm_num
  have hOut : ∀ word, 2 ^ (sr2lvkpPar L W η N es word).NF *
      ((sr2lvkpPar L W η N es word).unS nP + 1) * ((sr2lvkpPar L W η N es word).unT numR + 1) ≤
        N ^ K0 := fun word => by
    obtain ⟨X, hX, hXb⟩ := sr2lvkprp_nOut hL hset hF hW hη hηm hdom hN hBig hn hP hR word
    refine hX.trans (sr2lvkds_two_pow_le' hN1 ?_)
    rw [hσv] at hXb
    have h1 := hle (sr2lvkdsCw L W + 2 * η + 1 + (2 * L.nb + 3)) (by linarith)
    have h2 : (n : ℝ) * ((L.mix xs fun j => (sr2lvkdProd L W j).b : ℚ) : ℝ) ≤
        n * sr2lvkdsCw L W := mul_le_mul_of_nonneg_left hbmix (by positivity)
    have h3 : (2 * (L.nb : ℝ) + 3) ≤ n * (2 * L.nb + 3) := by nlinarith
    have h4 : (n : ℝ) * (1 / 10 ^ 9) / 4 ≤ n := by nlinarith
    nlinarith
  -- digits
  have hk0 : (0 : ℚ) ≤ L.k xs := by linarith
  have hk1 : L.k xs ≤ 1 := by linarith
  have hnK : (Gd.nK : ℝ) ≤ n := by
    have h := Nat.floor_le (mul_nonneg hk0 (Nat.cast_nonneg n : (0 : ℚ) ≤ n))
    have h' : ((⌊L.k xs * (n : ℚ)⌋₊ : ℕ) : ℚ) ≤ n := h.trans (by nlinarith)
    change ((⌊L.k xs * (n : ℚ)⌋₊ : ℕ) : ℝ) ≤ n
    exact_mod_cast h'
  have hm : ∀ j, 0 ≤ (W j).m := fun j => by linarith [(hW j).m_pos]
  have hf : ∀ j, 0 ≤ (W j).f := fun j => by linarith [(hW j).f_pos]
  have hr : ∀ j, 0 ≤ (L.blk j).s.R - (W j).m := fun j => by linarith [(hW j).n_pos]
  have ho : ∀ j, 0 ≤ (W j).o := fun j => by
    rcases (hW j).o_pos with h | h
    · rw [h]
    · linarith
  have hNFO : Gd.NF + Gd.NO ≤ ∑ j, ⌊L.lam xs j * (W j).m * (n : ℚ)⌋₊ +
      ∑ j, ⌊L.lam xs j * (W j).f * (n : ℚ)⌋₊ +
      (∑ j, ⌊L.lam xs j * ((L.blk j).s.R - (W j).m) * (n : ℚ)⌋₊ +
        ∑ j, ⌊L.lam xs j * (W j).o * (n : ℚ)⌋₊) := by
    have e1 : Gd.NF = ∑ j, ⌊L.lam xs j * (W j).m * (n : ℚ)⌋₊ +
        ∑ j, ⌊L.lam xs j * (W j).f * (n : ℚ)⌋₊ := by
      change ∑ j, (⌊L.lam xs j * (W j).m * (n : ℚ)⌋₊ + ⌊L.lam xs j * (W j).f * (n : ℚ)⌋₊) = _
      rw [sum_add_distrib]
    have e2 : Gd.NO ≤ ∑ j, ⌊L.lam xs j * ((L.blk j).s.R - (W j).m) * (n : ℚ)⌋₊ +
        ∑ j, ⌊L.lam xs j * (W j).o * (n : ℚ)⌋₊ := by
      change ∑ j, ((if sr2lvkpIsP L W j.val then 0 else
        ⌊L.lam xs j * ((L.blk j).s.R - (W j).m) * (n : ℚ)⌋₊) +
        (if sr2lvkpIsP L W j.val then 0 else ⌊L.lam xs j * (W j).o * (n : ℚ)⌋₊)) ≤ _
      rw [← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      split <;> omega
    omega
  have e1 := sr2lvkds_floor_le_abs hL hdom n _ hm
  have e2 := sr2lvkds_floor_le_abs hL hdom n _ hf
  have e3 := sr2lvkds_floor_le_abs hL hdom n _ hr
  have e4 := sr2lvkds_floor_le_abs hL hdom n _ ho
  have hsum4 : ((∑ j, |(W j).m| : ℚ) : ℝ) + ((∑ j, |(W j).f| : ℚ) : ℝ) +
      ((∑ j, |(L.blk j).s.R - (W j).m| : ℚ) : ℝ) + ((∑ j, |(W j).o| : ℚ) : ℝ) ≤
      sr2lvkdsCw L W := by
    have h : (∑ j, |(W j).m| : ℚ) + (∑ j, |(W j).f|) + (∑ j, |(L.blk j).s.R - (W j).m|) +
        (∑ j, |(W j).o|) ≤ ∑ j, (|(W j).m| + |(W j).f| + |(L.blk j).s.R - (W j).m| + |(W j).o| +
          |(sr2lvkdProd L W j).b|) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => by have := abs_nonneg (sr2lvkdProd L W j).b; linarith
    unfold sr2lvkdsCw; exact_mod_cast h
  -- the projected strings sit inside the omitted sources
  have hFFO : (((sr2lvkpPar L W η N es (fun _ => 0)).FF +
      (sr2lvkpPar L W η N es (fun _ => 0)).FO : ℕ) : ℝ) ≤
      (n : ℝ) * (((S.st xs).B - S.w xs - L.k xs : ℚ) : ℝ) :=
    sr2lvkprc_FFO hL hset hW hdom hF hη hBig hηm hn _
  have hAc : sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpAc L W) ≤
      (sr2lvkpPar L W η N es (fun _ => 0)).FF + (sr2lvkpPar L W η N es (fun _ => 0)).FO := by
    have h1 : sr2lvkpRepW L W η N es (sr2lvkpAc L W) ≤ sr2lvkpRepW L W η N es (sr2lvkpFc L W) :=
      sr2lvkpry_repW_mono hL hset hF hW hη hηm hdom hN hBig hn fun g => by
        unfold sr2lvkpFc; omega
    have h2 : (sr2lvkpPar L W η N es (fun _ => 0)).FO =
        Gd.FO + sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpFc L W) := rfl
    have := Nat.mul_le_mul_left (sr2lvkpT L W η N es) h1
    omega
  have hBk : ((S.st xs).B - S.w xs - L.k xs : ℚ) ≤ 3 := by linarith
  have hBkR : (((S.st xs).B - S.w xs - L.k xs : ℚ) : ℝ) ≤ 3 := by exact_mod_cast hBk
  have hdig : ((Gd.nK + sr2lvkpBt L W η N es : ℕ) : ℝ) ≤ (n : ℝ) * K0 := by
    have hBt : sr2lvkpBt L W η N es = Gd.NF + Gd.NO +
        sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpAc L W) := rfl
    have hNFOR : ((Gd.NF + Gd.NO : ℕ) : ℝ) ≤ (n : ℝ) * sr2lvkdsCw L W := by
      have := (Nat.cast_le (α := ℝ)).mpr hNFO
      simp only [Nat.cast_add] at this
      have h5 := mul_le_mul_of_nonneg_left hsum4 (by positivity : (0 : ℝ) ≤ n)
      simp only [mul_add] at h5
      rw [Nat.cast_add]
      linarith
    have hAcR : ((sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpAc L W) : ℕ) : ℝ) ≤
        3 * n := by
      have : ((sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpAc L W) : ℕ) : ℝ) ≤
          (((sr2lvkpPar L W η N es (fun _ => 0)).FF +
            (sr2lvkpPar L W η N es (fun _ => 0)).FO : ℕ) : ℝ) := by exact_mod_cast hAc
      have h3 := mul_le_mul_of_nonneg_left hBkR (by positivity : (0 : ℝ) ≤ n)
      linarith
    have h1 := hle (sr2lvkdsCw L W + 4) (by linarith)
    have hE : ((Gd.nK + sr2lvkpBt L W η N es : ℕ) : ℝ) = (Gd.nK : ℝ) + ((Gd.NF + Gd.NO : ℕ) : ℝ) +
        ((sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpAc L W) : ℕ) : ℝ) := by
      rw [hBt]; push_cast; ring
    rw [hE]
    linarith
  refine ⟨?_, ?_, fun φ => ⟨hCls, hOut _, le_rfl⟩, hnP⟩
  · change 2 ^ Gd.nK * sr2lvkpBt L W η N es ≤ N ^ K0
    calc 2 ^ Gd.nK * sr2lvkpBt L W η N es ≤ 2 ^ Gd.nK * 2 ^ sr2lvkpBt L W η N es :=
          Nat.mul_le_mul_left _ (Nat.lt_two_pow_self).le
      _ = 2 ^ (Gd.nK + sr2lvkpBt L W η N es) := by rw [pow_add]
      _ ≤ N ^ K0 := sr2lvkds_two_pow_le' hN1 hdig
  · change 2 ≤ N ^ K0
    have hK1 : 1 ≤ K0 := by
      have : (1 : ℝ) ≤ K0 := by linarith
      exact_mod_cast this
    calc 2 ≤ N := hN2
      _ = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ K0 := Nat.pow_le_pow_right (by omega) hK1

/-- **The `cand` field.** -/
theorem sr2lvkpry_cand (hN1 : 1 ≤ N) {numR numI numJ w nP : ℕ}
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (hsz : Sr2SizeEta N (S.st (sr2lvkdXs N es)) η inst)
    {C0 : ℝ} (hC : 1 ≤ C0) (K0 : ℕ) (φ) (τ : ℕ)
    (hτ : τ < ((sr2lvkpFamAt S L W η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0).length) :
    ((((sr2lvkpFamAt S L W η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0)[τ].ti.capA *
        ((sr2lvkpFamAt S L W η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0)[τ].lMass : ℕ) : ℝ) ≤
      sr2lcPow C0 K0 N ((sr2lvkpKη L W : ℚ) * η) *
        sr2stOmega N (sr2stChild S L N es
          (((sr2lvkpFamAt S L W η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0)[τ]).sig
          (((sr2lvkpFamAt S L W η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0)[τ]).pop false)
          (((sr2lvkpFamAt S L W η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0)[τ]) := by
  set xs := sr2lvkdXs N es
  set c := ((sr2lvkpFamAt S L W η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0)[τ]
  have hc : c ∈ (sr2lvkpFamAt S L W η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0 :=
    List.getElem_mem hτ
  obtain ⟨hpop, -, hcap, -⟩ := sr2lvkprc_mem S L W η N es inst π _ φ sr2lcξ0 hc
  obtain ⟨_, _, _, hinv⟩ := hset xs hdom
  have hk16 : (16 : ℚ) ≤ (sr2lvkpKη L W : ℚ) := by
    have : 16 ≤ sr2lvkpKη L W := by unfold sr2lvkpKη; omega
    exact_mod_cast this
  have hη' : η ≤ (sr2lvkpKη L W : ℚ) * η := by nlinarith
  have hch := sr2lvkdc_child (S := S) hW N es c.sig
  have hA : (sr2stChild S L N es c.sig c.pop false).A = (S.st xs).A := by
    rw [hpop]; exact hch.2.1
  have hA0 : (0 : ℚ) ≤ (S.st xs).A := by have := hinv.A_gt; have := sr2LSlack_pos; linarith
  refine sr2lvkdt_omega hN1 _ c (by positivity) (by rw [hA]; exact hA0) ?_ hC K0
  rw [hcap, hA]
  refine (sr2lvkdc_capA csr).trans (hsz.2.2.2.1.trans ?_)
  exact srExpSizeExact_mono N (by linarith) (by linarith)

end Fields

/-! ## Assembly -/

/-- The `K0` of the cost fields. -/
noncomputable def sr2lvkpryK0 (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) : ℕ :=
  ⌈3 * (1 + (η : ℝ) / sr2LSlack) + 3 * ((2 * L.nb + 4) / sr2LSlack) +
    sr2lvkpMB L W * L.nb⌉₊ +
  ⌈(L.nb * sr2lvkdB L W : ℝ) / sr2LSlack * (3 + 2 * η)⌉₊ +
  ⌈sr2lvkdsCw L W + 2 * L.nb + 6 + 2 * (η : ℝ)⌉₊ + 1

/-- **The cost fields of the projected family.** -/
theorem sr2lvkpr_cost_done : stub_pi% @sr2lvkpr_cost.stmt := by
  intro S L hL hset m har hF W hW hcap hproj η hη hηmax
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  set T1 : ℚ := (sr2lvkdK L W * sr2lvkpMB L W : ℕ) / sr2LSlack
  set T2 : ℚ := 16 * (3 * ((2 * L.nb + 4) / sr2LSlack) +
    (L.nb * sr2lvkpMB L W : ℚ) * sr2LSlack / 8) / (3 * sr2LSlack)
  set m0 := ⌈T1⌉₊ + ⌈T2⌉₊ + 1
  set K0 := sr2lvkpryK0 L W η
  have hpC : 0 ≤ sr2lvkprpC L W := by unfold sr2lvkprpC; positivity
  set C0 : ℝ := 9 * sr2lvkprpC L W + 391 + 1
  refine ⟨2 ^ m0, C0, K0, Nat.one_le_two_pow, by positivity, ?_⟩
  intro lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre
  have hN0 : N ≠ 0 := by have := Nat.one_le_two_pow (n := m0); omega
  have hlog : m0 ≤ Nat.log2 N := (Nat.le_log2 hN0).2 hN
  set n := Nat.log2 N
  have hn1 : T1 ≤ (n : ℚ) :=
    (Nat.le_ceil T1).trans (by exact_mod_cast (by omega : ⌈T1⌉₊ ≤ n))
  have hn2 : T2 ≤ (n : ℚ) :=
    (Nat.le_ceil T2).trans (by exact_mod_cast (by omega : ⌈T2⌉₊ ≤ n))
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by
    have : 2 ^ 1 ≤ 2 ^ m0 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hdom : S.dom (sr2lvkdXs N es) := hpre.dom
  have hNK : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℝ) ≤ (sr2LSlack : ℝ) * (n : ℕ) := by
    have : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℚ) ≤ sr2LSlack * n := by
      have := (div_le_iff₀ hσ).1 hn1
      linarith
    exact_mod_cast this
  have hn : 16 * (3 * (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) +
      (L.nb * sr2lvkpMB L W : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 8) ≤
        3 * ((sr2LSlack : ℚ) : ℝ) * (n : ℝ) := by
    have h3 : (0 : ℚ) < 3 * sr2LSlack := by positivity
    have := (div_le_iff₀ h3).1 hn2
    have h' : 16 * (3 * ((2 * L.nb + 4) / sr2LSlack) +
        (L.nb * sr2lvkpMB L W : ℚ) * sr2LSlack / 8) ≤ 3 * sr2LSlack * (n : ℚ) := by linarith
    exact_mod_cast h'
  have hBig := sr2lvkpb_big L W hW
  have hηm : η ≤ sr2LSlack ^ 2 / 16 := hηmax
  have hsz : Sr2SizeEta N (S.st (sr2lvkdXs N es)) η inst := hpre.size
  have hord : Sr2TightOrd N (S.w (sr2lvkdXs N es)) w := hpre.ord
  obtain ⟨-, -, -, -, -, hP, -, -⟩ := hpre.pool
  -- the constants
  have hKt : 3 * (1 + (η : ℝ) / sr2LSlack) + 3 * ((2 * L.nb + 4) / sr2LSlack) +
      sr2lvkpMB L W * L.nb ≤ K0 := by
    refine (Nat.le_ceil _).trans ?_
    have : ⌈3 * (1 + (η : ℝ) / sr2LSlack) + 3 * ((2 * L.nb + 4) / sr2LSlack) +
        sr2lvkpMB L W * L.nb⌉₊ ≤ K0 := by unfold K0 sr2lvkpryK0; omega
    exact_mod_cast this
  have hKt2 : (L.nb * sr2lvkdB L W : ℝ) / sr2LSlack * (3 + 2 * η) ≤ K0 := by
    refine (Nat.le_ceil _).trans ?_
    have : ⌈(L.nb * sr2lvkdB L W : ℝ) / sr2LSlack * (3 + 2 * η)⌉₊ ≤ K0 := by
      unfold K0 sr2lvkpryK0; omega
    exact_mod_cast this
  have hKs : sr2lvkdsCw L W + 2 * L.nb + 6 + 2 * (η : ℝ) ≤ K0 := by
    refine (Nat.le_ceil _).trans ?_
    have : ⌈sr2lvkdsCw L W + 2 * L.nb + 6 + 2 * (η : ℝ)⌉₊ ≤ K0 := by
      unfold K0 sr2lvkpryK0; omega
    exact_mod_cast this
  have hK1 : 1 ≤ K0 := by unfold K0 sr2lvkpryK0; omega
  have hpowC : ∀ {C : ℝ} {K : ℕ} (r : ℚ), 0 ≤ C → C ≤ C0 → K ≤ K0 →
      sr2lcPow C K N r ≤ sr2lcPow C0 K0 N r := fun r h0 hC hK =>
    sr2lvkph_pow_mono hN1 hC h0 hK r
  set rd := Sr2lcRd.ofCsr csr
  have hR : numR ≤ srExpSizeExact N ((S.st (sr2lvkdXs N es)).R + η) := hsz.1
  have hprice := fun φ => sr2lvkprp_price hL hset hF hW hη.le hηm hdom hNK hBig hn hN1 inst π rd
    hP hR hord K0 φ
  obtain ⟨ht0, -, -, -⟩ := sr2lvkprf_group hL hW hη.le hdom hNK (fun _ => 0) (fun _ => le_rfl)
  have hP0 : ∀ φ, (0 : ℝ) ≤ ((((sr2lvkpFamAt S L W η N es inst π rd).frame φ).ent.2 *
      ((sr2lvkpFamAt S L W η N es inst π rd).frame φ).t : ℕ) : ℝ) *
        incMixPrice ((sr2lvkpFamAt S L W η N es inst π rd).frame φ).ent.1 := fun φ => by
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    change 0 ≤ incMixPrice (sr2lvkpEnt L W η N es).1
    simp only [sr2lvkpEnt, sr2itFactors_price]
    exact sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (sr2lvkprx_price_nonneg hW j)
  have hszs := sr2lvkpry_sz hL hset hF hW hη.le hηm hdom hNK hBig hn hN2 inst π rd hsz hP hKs
  set xs := sr2lvkdXs N es
  obtain ⟨_, _, ht0', hinv⟩ := hset xs hdom
  have := hinv.k_pos; have := hinv.w_lt; have := hinv.B_gt; have := hinv.A_gt
  have := hinv.G_nonneg; have := hinv.G_lt; have := hinv.dk; have := hinv.d_pos; have := hinv.RG
  have := hinv.RXG; have := hinv.X_le; have := hinv.X_nonneg
  have hcost := (hinv.setup_costs hσ ht0').2.1
  have hk16 : (16 : ℚ) ≤ (sr2lvkpKη L W : ℚ) := by
    have : 16 ≤ sr2lvkpKη L W := by unfold sr2lvkpKη; omega
    exact_mod_cast this
  have hηη : 3 * η ≤ (sr2lvkpKη L W : ℚ) * η := by nlinarith
  exact {
    price := fun φ _ => (hprice φ).trans (hpowC _ hpC (by linarith) le_rfl)
    tlog := fun φ _ => sr2lvkprz_tlog hL hset hF hW hη.le hdom hKt
    tsz := fun φ _ => sr2lvkprz_tsz hL hset hF hW hη.le hdom hNK hsz hKt hKt2
    isize := fun φ _ => by
      set F := (sr2lvkpFamAt S L W η N es inst π rd).frame φ
      have hinc := sr2lvkprz_incSize hW η N es ht0 w
      change (F.nOut : ℝ) * (incSize (incMixDims (sr2lvkpEnt L W η N es).1
        (sr2lvkpEnt L W η N es).2) (sr2lvkpT L W η N es) (2 * 2 ^ w) : ℝ) ≤ _
      have hO : (0 : ℝ) ≤ (F.nOut : ℝ) := Nat.cast_nonneg _
      calc (F.nOut : ℝ) * (incSize (incMixDims (sr2lvkpEnt L W η N es).1
            (sr2lvkpEnt L W η N es).2) (sr2lvkpT L W η N es) (2 * 2 ^ w) : ℝ)
          ≤ (F.nOut : ℝ) * (9 * (2 : ℝ) ^ ((((sr2lvkpEnt L W η N es).2 *
              sr2lvkpT L W η N es : ℕ) : ℝ) * incMixPrice (sr2lvkpEnt L W η N es).1) *
              (2 : ℝ) ^ w) := mul_le_mul_of_nonneg_left hinc hO
        _ = 9 * ((F.nOut : ℝ) * (2 : ℝ) ^ ((((sr2lvkpEnt L W η N es).2 *
              sr2lvkpT L W η N es : ℕ) : ℝ) * incMixPrice (sr2lvkpEnt L W η N es).1) *
              (2 : ℝ) ^ w) := by ring
        _ ≤ 9 * sr2lcPow (sr2lvkprpC L W) K0 N (sr2fsF (S.st xs) - S.d xs +
              (sr2lvkpKη L W : ℚ) * η) := by
            gcongr; exact hprice φ
        _ = sr2lcPow (9 * sr2lvkprpC L W) K0 N (sr2fsF (S.st xs) - S.d xs +
              (sr2lvkpKη L W : ℚ) * η) := by unfold sr2lcPow; ring
        _ ≤ _ := hpowC _ (by positivity) (by linarith) le_rfl
    work := fun φ _ => by
      set F := (sr2lvkpFamAt S L W η N es inst π rd).frame φ
      have hOut : (F.nOut : ℝ) ≤ sr2lcPow (sr2lvkprpC L W) K0 N
          (sr2fsF (S.st xs) - S.d xs + (sr2lvkpKη L W : ℚ) * η) := by
        refine le_trans ?_ (hprice φ)
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (((F.ent.2 * F.t : ℕ) : ℝ) * incMixPrice F.ent.1) :=
          Real.one_le_rpow (by norm_num) (hP0 φ)
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ w := one_le_pow₀ (by norm_num)
        have h0 : (0 : ℝ) ≤ F.nOut := Nat.cast_nonneg _
        have := mul_le_mul h1 h2 zero_le_one (by linarith)
        nlinarith
      have hkey : ∀ D, (univ.filter fun P => F.bin P = F.bin D ∧ F.row P = F.row D).card ≤
          2 ^ (sr2lvkpGd L W N es).nK := fun D =>
        sr2lvkpo_keycls S L W η N es inst π rd hW φ D
      have hw := sr2lvkdw_work inst csr π F _ hN1 hsz.1 hsz.2.2.1 hsz.2.2.2.1 hsz.2.2.2.2 hP
        hord.2 hkey (sr2lvkdw_two_nK (W := W) hset hN1 hdom)
        (sr2lvkpry_nT hL hset hF hW hη.le hηm hdom hNK hBig hn hN1 inst π rd φ sr2lcξ0)
        hOut hpC hη.le
        (show (0 : ℚ) ≤ (S.st xs).G by linarith) (show (S.st xs).G ≤ (S.st xs).B by linarith)
        (show (0 : ℚ) ≤ L.k xs by linarith) (show (0 : ℚ) ≤ S.w xs by linarith)
        (show S.w xs ≤ 1 / 2 by linarith) (show S.w xs ≤ (S.st xs).B by linarith)
        (show (0 : ℚ) ≤ (S.st xs).R by linarith) (show (0 : ℚ) ≤ (S.st xs).A by linarith)
        (show S.d xs ≤ S.w xs by linarith)
        (show (S.st xs).R + (S.st xs).B + L.k xs + S.w xs ≤
          (S.st xs).R + (S.st xs).A + (S.st xs).B - S.d xs by linarith)
        (r := sr2fsF (S.st xs) - S.d xs + (sr2lvkpKη L W : ℚ) * η)
        (show (S.st xs).R + (S.st xs).A + (S.st xs).B - S.d xs + 3 * η ≤
          sr2fsF (S.st xs) - S.d xs + (sr2lvkpKη L W : ℚ) * η by unfold sr2fsF; linarith)
      refine hw.trans (hpowC _ (by positivity) (by linarith) (by omega))
    sz := ⟨hszs.1, hszs.2.1, fun φ _ => hszs.2.2.1 φ, hszs.2.2.2⟩
    cand := fun φ _ τ hτ => sr2lvkpry_cand hL hset hF hW hη.le hηm hdom hNK hBig hn hN1 csr π
      hsz (by linarith) K0 φ τ hτ }

end APSPResearch.Modular.SharedRows

end
end

module

public import Submission.M119
public import Submission.M13
public import Submission.M138
import all Submission.M138
public import Submission.M193
import all Submission.M193
public import Submission.M198
import all Submission.M198
public meta import Submission.M3
public import Submission.M368
public import Submission.M72
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light
section Link
variable {n : ℕ} {m ir : ℕ} {Pr : Program} {Pp : Fin n → Program} {ip : Fin n → ℕ}
end Link
set_option maxHeartbeats 1600000 in
theorem sr2sc_sols_rate_done : stub_pi% @sr2sc_sols_rate.stmt := by
  intro S L b n kids route hL hset hret hroute himpl m har kar hkar hkspec hk hbd hkbd ε hε η hη
  have hpipe := fun i => sr2so_pipe_rate_done (hk i) (hkspec i) (hkar i) (hkbd i) ε hε
  choose N0p Pp ip needp Cp Kpp hN0p hCp hneedp hpm using hpipe
  obtain ⟨Pr, ir, Cr, Kr, needR, ⟨sR, kR, hRb⟩, hRm⟩ := himpl
  obtain ⟨Cm, Kc, hCm, hcost⟩ := sr2so_cost_le_done hL hset hret hroute hη
  obtain ⟨B1, hB1⟩ := sr2so_es_le hbd
  obtain ⟨B2, hB2⟩ := sr2so_sig_le hL
  set c0 := m + L.nb + 2 + (∑ i, kar i) + n with hc0
  set Bs := m * B1 + B2 with hBs
  set A : ℕ := m * B1 + B2 + m + L.nb + L.np + 3 with hA
  set Cs : ℝ := ∑ i, Cp i with hCs
  set Ks : ℕ := ∑ i, Kpp i with hKs
  set c1 : ℕ := 5 * m + 20 * L.nb + 4 * n + 300 with hc1
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun i _ => hCp i
  refine ⟨2 + ∑ i, N0p i, sr2soProg m ir Pr Pp ip, 0, sr2soNeed needp sR kR Bs c0,
    ((c1 : ℝ) + 40 + Cr * ((2 * A : ℕ) : ℝ) ^ Kr + 1 + Cs * Cm), Kr + Ks + Kc + 1,
    by omega, by positivity, sr2soNeed_poly hneedp sR kR Bs c0, ?_⟩
  intro R lim dp N es numR numJ w nP c μ H TUP TEND OUT hN0 hdom hord hpre hat hH hH' hTO hneed
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hes : es.length = m := by simpa using har _ hdom
  obtain ⟨SIG, hpop, h14, h15, hsig⟩ := sr2so_tup_facts hat hH hH'
  obtain ⟨hsp, hsw, h64, hNw, hc0w, hdp, hneP, hneR⟩ := sr2so_need_ok hneed
  have hro := hroute N es c.sig c.pop hdom hpre.pop_lt hpre.sig_len hpre.child_R hpre.child_G
  obtain ⟨hKdom, hKR, -, hKroom, -⟩ := hro
  have hcst := hcost N es c hN2 hdom hord hpre
  set Lg := max 1 (Nat.log2 N) with hLg
  set rt := route Lg c.pop es c.sig with hrt
  set κ : Fin n := rt.1 with hκ
  set es' := rt.2.1 with hes'
  have hes'len : es'.length = kar κ := by simpa using hkar κ _ hKdom
  have hkarle : kar κ ≤ ∑ i, kar i :=
    Finset.single_le_sum (f := kar) (fun _ _ => Nat.zero_le _) (Finset.mem_univ κ)
  have hN0κ : N0p κ ≤ N := by
    have := Finset.single_le_sum (f := N0p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ κ)
    omega
  have hLg1 : 1 ≤ Lg := le_max_left _ _
  have hLgN : Lg ≤ N := sr2so_lg_le_self hN1
  -- the route's parameters
  have hsumes : es.sum ≤ m * (B1 * Lg) := by
    have := sr2so_sum_le (l := es) (c := B1 * Lg) (hB1 N es hdom)
    rwa [hes] at this
  have hsumσ : c.sig.sum ≤ B2 * Lg := hB2 N es c.sig c.pop hdom hpre.pop_lt hpre.child_R
  have hBsL : Bs * Lg = m * (B1 * Lg) + B2 * Lg := by rw [hBs]; ring
  have hsum : (es ++ c.sig).sum ≤ Bs * Lg := by rw [List.sum_append]; omega
  have hsumN : (es ++ c.sig).sum ≤ Bs * (N + 1) :=
    hsum.trans (Nat.mul_le_mul_left _ (by omega))
  have hlen : (es ++ c.sig).length = m + L.nb := by
    rw [List.length_append, hes, hpre.sig_len]
  have hAL : A * Lg = Bs * Lg + (m + L.nb + L.np + 3) * Lg := by rw [hA, hBs]; ring
  have hAL2 : m + L.nb + L.np + 2 ≤ (m + L.nb + L.np + 2) * Lg := Nat.le_mul_of_pos_right _ hLg1
  have hAL3 : (m + L.nb + L.np + 3) * Lg = (m + L.nb + L.np + 2) * Lg + Lg := by ring
  have hpopnp := hpre.pop_lt
  have hbase : (es ++ c.sig).sum + (es ++ c.sig).length + c.pop + Lg + 2 ≤ A * Lg := by
    rw [hlen]; omega
  -- reals
  set Lr : ℝ := Real.log (N : ℝ) + 1 with hLr
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hLr1 : 1 ≤ Lr := by have := Real.log_nonneg hN1r; linarith
  have hLgr : ((Lg : ℕ) : ℝ) ≤ 2 * Lr := sr2so_log2_le hN1
  have hbaser : (((es ++ c.sig).sum + (es ++ c.sig).length + c.pop + Lg + 2 : ℕ) : ℝ) ≤
      ((2 * A : ℕ) : ℝ) * Lr := by
    have h1 : (((es ++ c.sig).sum + (es ++ c.sig).length + c.pop + Lg + 2 : ℕ) : ℝ) ≤
        (A : ℝ) * (Lg : ℝ) := by exact_mod_cast hbase
    have h2 : (A : ℝ) * (Lg : ℝ) ≤ (A : ℝ) * (2 * Lr) :=
      mul_le_mul_of_nonneg_left hLgr (Nat.cast_nonneg _)
    refine (h1.trans h2).trans (le_of_eq ?_)
    push_cast; ring
  have hNε : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow hN1r hε.le
  have hN2η : (1 : ℝ) ≤ (N : ℝ) ^ (2 * (η : ℝ)) :=
    Real.one_le_rpow hN1r (by positivity)
  have hch : 1 ≤ sr2scCharge S L b (sr2stWc kids route) N es c := by
    have h1 := sr2sc_charge_ge_one hroute hN1 hdom c hpre.pop_lt hpre.sig_len hpre.child_R
      hpre.child_G
    have h2 := sr2scPh_nonneg L b (sr2stWc kids route) N es c
    have h1' := sr2sc_le_slack_mul hN1 (zero_le_one.trans h1)
    unfold sr2scCharge; linarith
  have hCκ : Cp κ ≤ Cs :=
    Finset.single_le_sum (f := Cp) (fun i _ => hCp i) (Finset.mem_univ κ)
  have hKκ : Kpp κ ≤ Ks :=
    Finset.single_le_sum (f := Kpp) (fun _ _ => Nat.zero_le _) (Finset.mem_univ κ)
  have hrpow : (N : ℝ) ^ ε * (N : ℝ) ^ (2 * (η : ℝ)) = (N : ℝ) ^ (ε + 2 * (η : ℝ)) :=
    (Real.rpow_add (by linarith) _ _).symm
  -- the memory layout
  set X := TEND - TUP with hX
  set W0 := OUT + 4 * X ^ 3 with hW0
  set ROUT := W0 + m + c.sig.length with hROUT
  have hsig_len := hpre.sig_len
  -- the program
  refine ⟨_, sr2so_prog_get0 R, ?_⟩
  have hvals : ([(N : ℤ), ((2 ^ w : ℕ) : ℤ), (H : ℤ), (TUP : ℤ), (TEND : ℤ), (OUT : ℤ)] ++
      es.map (fun e : ℕ => (e : ℤ))) = sr2soVals N w H TUP TEND OUT es := rfl
  rw [hvals]
  have htop := sr2so_top_ends (lim := lim) (Prog := sr2soProg m ir Pr Pp ip ++ R) (dp := dp)
    (m := m) (iLog := 1) (iRoute := ir + 2) (ents := sr2soEnts Pr Pp ip) (μ := μ) (N := N) (w := w)
    (H := H) (TUP := TUP) (TEND := TEND) (OUT := OUT) (SIG := SIG) (p := c.pop) (κ := κ.val)
    (es := es) (σs := c.sig) (es' := es') (swb := if rt.2.2 then 1 else 0)
    (Tr := Cr * ((es ++ c.sig).sum + (es ++ c.sig).length + c.pop + Lg + 2) ^ Kr)
    (Tp := ⌈Cp κ * Lr ^ Kpp κ * (N : ℝ) ^ ε * sr2soPipeCost (kids κ) N es' c rt.2.2⌉₊)
    (post := fun res μ' => ∃ (w' : ℕ) (hw : w' ≤ w) (recs : List (ℕ × ℕ × ℕ × ℕ)),
      (c.redI w' hw : ℝ) ≤ 4 * sr2scPh L b (sr2stWc kids route) N es c ∧
      recs.Nodup ∧ (∀ r, r ∈ recs ↔ sr2scRecOK μ H c.cR c.cJ w' r) ∧
      res = (recs.length : ℤ) ∧ Seg μ' OUT (sr2scRecWords recs) ∧ ∀ a < OUT, μ' a = μ a)
    (sr2so_prog_get1 R) hes (by omega) (by omega) hTO h14 (by rw [h15]) hpop hsig hN1
    (by rw [hes'len]; rw [hW0, hX] at hsp; omega) hsw h64 hNw
    (by omega)
    (by simp only [sr2soEnts, List.length_map, List.length_range]; omega)
    (by simp only [sr2soEnts, List.length_map, List.length_range]; exact κ.isLt)
    ?_ ?_
  · refine htop.mono ?_ (fun _ h => h)
    have := sr2so_time_le (c1 := c1) (lg := Nat.log2 N) (Lg := Lg)
      (Tp := ⌈Cp κ * Lr ^ Kpp κ * (N : ℝ) ^ ε * sr2soPipeCost (kids κ) N es' c rt.2.2⌉₊)
      (base := (es ++ c.sig).sum + (es ++ c.sig).length + c.pop + Lg + 2) (Cr := Cr) (Kr := Kr)
      (Kκ := Kpp κ) (Ks := Ks) (Kc := Kc) (Lr := Lr) (Nε := (N : ℝ) ^ ε)
      (N2 := (N : ℝ) ^ (2 * (η : ℝ))) (ch := sr2scCharge S L b (sr2stWc kids route) N es c)
      (Cκ := Cp κ) (Cs := Cs) (Cm := Cm)
      (pc := sr2soPipeCost (kids κ) N es' c rt.2.2) (A := ((2 * A : ℕ) : ℝ))
      hLr1 hNε hN2η hch (hCp κ) hCκ hCm (Nat.cast_nonneg _) hKκ (le_max_right _ _) hLgr hbaser
      le_rfl hcst
    rw [hrpow] at this
    have hc1e : 5 * m + 20 * c.sig.length + 4 * (sr2soEnts Pr Pp ip).length = c1 - 300 := by
      simp only [sr2soEnts, List.length_map, List.length_range, hsig_len, hc1]; omega
    calc 5 * m + 20 * c.sig.length + Cr * ((es ++ c.sig).sum + (es ++ c.sig).length + c.pop +
            Lg + 2) ^ Kr + _ + 4 * (sr2soEnts Pr Pp ip).length + 20 * Nat.log2 N + 300
        ≤ c1 + 20 * Nat.log2 N + Cr * ((es ++ c.sig).sum + (es ++ c.sig).length + c.pop +
            Lg + 2) ^ Kr + ⌈Cp κ * Lr ^ Kpp κ * (N : ℝ) ^ ε *
              sr2soPipeCost (kids κ) N es' c rt.2.2⌉₊ := by omega
      _ ≤ _ := this
  · -- the route
    intro μ1 hin hagr
    have hRo := hRm [] lim (dp + 1) Lg c.pop es c.sig W0 ROUT μ1 hin (by rw [hlen, hROUT]; omega)
      (hneR needR hRb Lg _ _ ROUT hLgN hsumN (by rw [hlen]; omega)
        (by rw [hROUT, hsig_len]; omega))
    have := sr2so_route_meets (m := m) (Pp := Pp) (ip := ip) hRo R
    rw [hes] at this
    exact this.mono le_rfl (fun _ _ h => h)
  · -- the pipeline of kid κ
    intro μ2 hag2 hseg
    have hat2 : ∀ μ'' : ℕ → ℤ, (∀ a, TUP ≤ a → a < TEND → μ'' a = μ2 a) → Sr2TupAt μ'' H c :=
      fun μ'' h => hat μ'' fun a h1 h2 => by rw [h a h1 h2, hag2 a (by omega)]
    have hesat : ∀ q (hq : q < es'.length), μ2 (ROUT + 2 + q) = (es'[q] : ℤ) := by
      intro q hq
      have := hseg (q + 2) (by simp; omega)
      rw [show ROUT + (q + 2) = ROUT + 2 + q by omega] at this
      rw [this]; simp
    have hPm := hpm κ [] lim (dp + 1) N es' numR numJ w nP c rt.2.2 μ2 H TUP TEND OUT (ROUT + 2)
      (ROUT + 2 + es'.length) hN0κ hKdom hKR hKroom hat2 hH hH' hTO (show OUT + 4 * X ^ 3 ≤ ROUT + 2 by omega) hesat le_rfl
      (hneP κ _ (by rw [hes'len, hROUT, hsig_len]; omega))
    have := sr2so_pipe_meets (m := m) (ir := ir) (Pr := Pr) κ hPm R
    refine this.mono (le_refl _) ?_
    rintro res μ' ⟨recs, hnd, hrec, hres, hseg', hkeep⟩
    refine ⟨sr2soOrd (kids κ) N es' w, sr2soOrd_le _ _ _ _, recs,
      sr2sc_redI_order_le_done hset hroute hN2 hdom hord c hpre, hnd, fun r => ?_, hres, hseg',
      fun a ha => by rw [hkeep a ha, hag2 a (by omega)]⟩
    rw [hrec r]
    exact sr2sc_recOK_congr_done c μ μ2 H TUP TEND hat hH hH' (fun a h1 h2 => hag2 a (by omega)) _ r
end APSPResearch.Modular.SharedRows

end
end

section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light
theorem sr2sc_tup_rate_done : stub_pi% @sr2sc_tup_rate.stmt := by
  intro S L b n kids route hL hset hret hroute himpl m har kar hkar hkspec hk hbd hkbd
  intro ε hε η hη
  obtain ⟨N0, P2, i2, need2, C2, K2, hN0, hC2, hpoly2, h2⟩ :=
    sr2sc_sols_rate_done hL hset hret hroute himpl har hkar hkspec hk hbd hkbd ε hε η hη
  obtain ⟨P3, i3, need3, C3, hpoly3, h3⟩ := sr2sc_expand_rate_done
  obtain ⟨s2, k2, hb2⟩ := hpoly2
  obtain ⟨s3, k3, hb3⟩ := hpoly3
  refine ⟨N0, sr2sctProg m i2 i3 P2 P3, 0, sr2sctNeed s2 k2 s3 k3,
    C2 + 6 * C3 + m + 40, K2, hN0, by positivity, sr2sctNeed_poly s2 k2 s3 k3, ?_⟩
  intro R lim dp N es numR numJ w nP c μ nReads BUCKETS H TUP TEND hN hdom hord hpre hat hH hH'
    hepre hbk hwd hneed
  set X := TEND - TUP with hX
  have hlen : es.length = m := by have := har _ hdom; simpa using this
  have hw := hneed.word; have hc := hneed.cells; have hs := hneed.space; have hdp := hneed.depth
  simp only [sr2sctNeed, List.getD_cons_succ, List.getD_cons_zero] at hw hc hdp
  set B2 := polyBound s2 k2 [N, 2 ^ w, X]
  set B3 := polyBound s3 k3 [2 ^ w, nP, nReads, X ^ 3]
  have hd : dp < lim.depth := by omega
  -- the child-solutions call
  have hneed2 : (need2 [N, 2 ^ w, X]).Ok lim TEND (dp + 1) := by
    obtain ⟨b1, b2, b3⟩ := hb2 [N, 2 ^ w, X]
    exact hneed.mono (by simp only [sr2sctNeed, List.getD_cons_succ, List.getD_cons_zero]; omega)
      (by simp only [sr2sctNeed, List.getD_cons_succ, List.getD_cons_zero]; omega)
      (by simp only [sr2sctNeed, List.getD_cons_succ, List.getD_cons_zero]; omega)
  have hM2 := h2 (P3.map (Stmt.shift P2.length)) lim (dp + 1) N es numR numJ w nP c μ H TUP TEND
    TEND hN hdom hord hpre hat hH hH' le_rfl hneed2
  have hM2' := hM2
  rw [show P2 ++ P3.map (Stmt.shift P2.length) = Program.behind P2 P3 ++ [] by
    simp [Program.behind]] at hM2'
  have hM2'' := (sr2cd_meets_behind (Q := [sr2sctBody m (i2 + 1) (i3 + P2.length + 1)]) hM2').append R
  -- the time
  have hN1 : 1 ≤ N := le_trans hN0 hN
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set ph := sr2scPh L b (sr2stWc kids route) N es c with hph
  set ch := sr2scCharge S L b (sr2stWc kids route) N es c with hch
  have hph0 : 0 ≤ ph := sr2scPh_nonneg _ _ _ _ _ _
  have hcheq : ch = (N : ℝ) ^ ((sr2LSlack / 2 : ℚ) : ℝ) *
      ((List.range (L.na c.pop)).map (sr2scOmB S L b N es c)).sum + ph := rfl
  have hone := (sr2sc_charge_ge_one hroute hN1 hdom c hpre.pop_lt hpre.sig_len hpre.child_R
    hpre.child_G).trans (sr2sc_le_slack_mul hN1 (zero_le_one.trans (sr2sc_charge_ge_one hroute hN1
      hdom c hpre.pop_lt hpre.sig_len hpre.child_R hpre.child_G)))
  have hch1 : 1 ≤ ch := by rw [hcheq]; exact le_add_of_le_of_nonneg hone hph0
  have hphch : ph ≤ ch := by rw [hcheq]; exact le_add_of_nonneg_left (zero_le_one.trans hone)
  have hredw : (c.redI w le_rfl : ℝ) ≤ ph := by
    have h1 : c.redI w le_rfl ≤ c.redI (w - 1) (Nat.sub_le _ _) :=
      sr2sc_redI_anti c (Nat.sub_le w 1) le_rfl
    have h2 : (c.redI (w - 1) (Nat.sub_le _ _) : ℝ) ≤ ph := by
      simp only [hph, sr2scPh]
      refine le_add_of_nonneg_right (List.sum_nonneg ?_)
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨α, -, rfl⟩ := hx
      positivity
    exact le_trans (by exact_mod_cast h1) h2
  set Y := (Real.log (N : ℝ) + 1) ^ K2 * (N : ℝ) ^ (ε + 2 * (η : ℝ)) * ch with hYdef
  have hY : ch ≤ Y := by
    have hΛ : 1 ≤ (Real.log (N : ℝ) + 1) ^ K2 := one_le_pow₀ (by linarith [Real.log_nonneg hN1'])
    have hE : 1 ≤ (N : ℝ) ^ (ε + 2 * (η : ℝ)) :=
      Real.one_le_rpow hN1' (by have : (0 : ℝ) < η := (by exact_mod_cast hη); linarith)
    have := mul_le_mul (mul_le_mul hΛ hE zero_le_one (by positivity)) (le_refl ch)
      (by linarith) (by positivity)
    simp only [hYdef]; linarith
  have htime : ∀ x : ℕ, (x : ℝ) ≤ 4 * ph →
      30 + m + ⌈C2 * (Real.log (N : ℝ) + 1) ^ K2 * (N : ℝ) ^ (ε + 2 * (η : ℝ)) * ch⌉₊ +
        C3 * (x + c.redI w le_rfl + 1) ≤
      ⌈(C2 + 6 * C3 + m + 40) * (Real.log (N : ℝ) + 1) ^ K2 * (N : ℝ) ^ (ε + 2 * (η : ℝ)) *
        ch⌉₊ := by
    intro x hx
    have e1 : C2 * (Real.log (N : ℝ) + 1) ^ K2 * (N : ℝ) ^ (ε + 2 * (η : ℝ)) * ch = C2 * Y := by
      simp only [hYdef]; ring
    have e2 : (C2 + 6 * C3 + m + 40) * (Real.log (N : ℝ) + 1) ^ K2 *
        (N : ℝ) ^ (ε + 2 * (η : ℝ)) * ch = (C2 + 6 * C3 + m + 40) * Y := by
      simp only [hYdef]; ring
    rw [e1, e2]
    have hc2 := Nat.ceil_lt_add_one (show 0 ≤ C2 * Y by nlinarith)
    have hC3 : (0 : ℝ) ≤ C3 := Nat.cast_nonneg _
    have hsum : ((30 + m + ⌈C2 * Y⌉₊ + C3 * (x + c.redI w le_rfl + 1) : ℕ) : ℝ) ≤
        (C2 + 6 * C3 + m + 40) * Y := by
      push_cast
      have : (C3 : ℝ) * ((x : ℝ) + (c.redI w le_rfl : ℝ) + 1) ≤ 6 * C3 * Y := by
        have : (x : ℝ) + (c.redI w le_rfl : ℝ) + 1 ≤ 6 * Y := by linarith
        nlinarith
      have hm : (30 + (m : ℝ)) ≤ (30 + m) * Y := by
        have : (0 : ℝ) ≤ 30 + m := by positivity
        nlinarith
      nlinarith
    exact_mod_cast hsum.trans (Nat.le_ceil _)
  have hA2 := sr2sctArgs2_cost m
  have hA3 := sr2sctArgs3_cost m
  refine Meets.of_body (body := sr2sctBody m (i2 + 1) (i3 + P2.length + 1))
    (by simp [sr2sctProg, Program.behind]) ?_
  unfold sr2sctBody
  refine Ends.callThen hM2'' (fun r μ1 hpost2 => ?_) ⟨?_, ?_⟩ hd
    (by have := htime 0 (by simp; linarith); rw [hA2]; omega)
  rotate_left
  · intro e he
    simp only [sr2sctArgs2, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at he
    rcases he with he | ⟨j, -, rfl⟩
    · rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Expr.Safe]
    · simp [Expr.Safe]
  · simp only [sr2sctArgs2, List.map_append, List.map_cons, List.map_nil, List.map_map]
    congr 1
    all_goals try (simp [Expr.val, frame]; done)
    all_goals
      refine List.ext_getElem (by simp [hlen]) (fun j h1 h2 => ?_)
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply, Expr.val]
      rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
        List.cons_append, List.cons_append, List.cons_append, List.nil_append, sr2sct_frame8,
        List.getD_eq_getElem _ _ (by simpa using h2)]
      simp
  -- after the child-solutions call
  obtain ⟨w', hw', recs, hred, hnd, hrec, hres, hseg, hkeep⟩ := hpost2
  set nrec := recs.length with hnrec
  have hag1 : ∀ a, TUP ≤ a → a < TEND → μ1 a = μ a := fun a _ h => hkeep a h
  have hat1 : ∀ μ'' : ℕ → ℤ, (∀ a, TUP ≤ a → a < TEND → μ'' a = μ1 a) → Sr2TupAt μ'' H c :=
    fun μ'' h'' => hat μ'' fun a h1 h2 => (h'' a h1 h2).trans (hag1 a h1 h2)
  have hrec1 : ∀ r, r ∈ recs ↔ sr2scRecOK μ1 H c.cR c.cJ w' r := fun r =>
    (hrec r).trans (sr2sc_recOK_congr_done c μ μ1 H TUP TEND hat hH hH' hag1 w' r).symm
  have hreg : nrec ≤ X ^ 3 := sr2sc_recs_le_region_done c μ H TUP TEND hat hH hH' recs hnd (fun r hr => (hrec r).1 hr)
  have hneed3 : (need3 [2 ^ w, nP, nReads, nrec]).Ok lim (TEND + 4 * nrec) (dp + 1) := by
    obtain ⟨b1, b2, b3⟩ := hb3 [2 ^ w, nP, nReads, nrec]
    have hmono : polyBound s3 k3 [2 ^ w, nP, nReads, nrec] ≤ B3 := sr2sct_poly_last hreg
    exact hneed.mono (by simp only [sr2sctNeed, List.getD_cons_succ, List.getD_cons_zero]; omega)
      (by simp only [sr2sctNeed, List.getD_cons_succ, List.getD_cons_zero]; omega)
      (by simp only [sr2sctNeed, List.getD_cons_succ, List.getD_cons_zero]; omega)
  have hwd1 : ∀ p < nReads, ∀ a : Fin nP,
      (c.fCnt p a : ℤ) ≤ μ1 (BUCKETS + 3 * (p * nP + a.val) + 1) ∧
        μ1 (BUCKETS + 3 * (p * nP + a.val) + 1) ≤ lim.word ∧
        (c.fSum p a : ℤ) ≤ μ1 (BUCKETS + 3 * (p * nP + a.val) + 2) ∧
        μ1 (BUCKETS + 3 * (p * nP + a.val) + 2) ≤ lim.word := by
    intro p hp a
    have hlt : BUCKETS + 3 * (p * nP + a.val) + 2 < TEND := by
      have : p * nP + a.val < nReads * nP := by
        have := a.isLt
        calc p * nP + a.val < p * nP + nP := by omega
          _ = (p + 1) * nP := by ring
          _ ≤ nReads * nP := Nat.mul_le_mul_right _ hp
      omega
    rw [hkeep _ (by omega), hkeep _ (by omega)]
    exact hwd p hp a
  have hM3 := h3 [] lim (dp + 1) numR numJ w nP c μ1 nReads BUCKETS H TUP TEND TEND
    (TEND + 4 * nrec) w' hw' recs hat1 hH hH' hepre hbk le_rfl hnd hrec1 hseg hwd1 le_rfl hneed3
  have hM3' := sr2cd_meets_behind (Q := P2) hM3
  rw [← List.append_nil (Program.behind P2 P3)] at hM3'
  have hM3'' := (sr2cd_meets_behind (Q := [sr2sctBody m (i2 + 1) (i3 + P2.length + 1)]) hM3').append R
  have hword : ((TEND + 4 * nrec : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : TEND + 4 * nrec ≤ lim.space)) hs
  have hw64 : (64 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 64 ≤ 64 + (B2 + B3 +
    4 * X ^ 3))) hw
  refine Ends.callLast hM3'' (fun r2 μ2 hpost3 => ?_) ⟨?_, ?_⟩ hd ?_
  · -- postcondition
    obtain ⟨hb, hk2⟩ := hpost3
    dsimp only
    refine ⟨fun p hp a => ?_, fun a ha hout => ?_⟩
    · obtain ⟨e0, e1, e2⟩ := hb p hp a
      have hlt : BUCKETS + 3 * (p * nP + a.val) + 2 < TEND := by
        have : p * nP + a.val < nReads * nP := by
          have := a.isLt
          calc p * nP + a.val < p * nP + nP := by omega
            _ = (p + 1) * nP := by ring
            _ ≤ nReads * nP := Nat.mul_le_mul_right _ hp
        omega
      refine ⟨e0.trans (hkeep _ (by omega)), ?_, ?_⟩
      · rw [e1, hkeep _ (by omega)]
      · rw [e2, hkeep _ (by omega)]
    · rw [hk2 a (by omega) hout, hkeep a ha]
  · intro e he
    simp only [sr2sctArgs3, List.mem_cons, List.not_mem_nil, or_false] at he
    have h4 : (4 : ℤ) * nrec ≤ lim.word := by push_cast at hword; omega
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, abs_le, frame,
        show (7 : ℕ) ≠ 8 + m by omega, hres] <;> push_cast at hword <;> omega
  · simp [sr2sctArgs3, Expr.val, Op.eval, Function.update_apply, frame,
      show (1 : ℕ) ≠ 8 + m by omega, show (2 : ℕ) ≠ 8 + m by omega, show (3 : ℕ) ≠ 8 + m by omega,
      show (4 : ℕ) ≠ 8 + m by omega, show (5 : ℕ) ≠ 8 + m by omega,
      show (7 : ℕ) ≠ 8 + m by omega, hres, hnrec]
  · -- time
    have hnr : nrec ≤ c.redI w' hw' :=
      sr2sc_recs_le_redI_done c μ H TUP TEND hat hpre.pre_ne hw' recs hnd hrec
    have := htime nrec (le_trans (by exact_mod_cast hnr) hred)
    rw [hnrec] at this
    rw [hA2]; omega
end APSPResearch.Modular.SharedRows

end
end

section

set_option cse true
set_option cse.minSize 8
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light
section Region
variable {numR numJ w nP : ℕ}
end Region
section Loop
variable {numR numJ w nP : ℕ}
end Loop
/-- **S2a: corrections through the kids.** -/
theorem sr2st_corr_of_kids_done : stub_pi% @sr2st_corr_of_kids.stmt := by
  intro S L b n kids route hL hset hret hroute himpl m har kar hkar hkspec hk hbd hkbd
  have hTup := sr2sc_tup_rate_done hL hset hret hroute himpl har hkar hkspec hk hbd hkbd
  intro ε hε η C0 K0 hη
  obtain ⟨N0T, PT, iT, needT, CT, KT, hN0T, hCT, hpolyT, hT⟩ := hTup ε hε η hη
  set Cst : ℝ := 10 + (25 + (m : ℝ) + CT) * sr2scKc L C0 with hCst
  have hCst1 : 1 ≤ Cst := by
    have := sr2scKc_nonneg L C0
    have : (0 : ℝ) ≤ (25 + (m : ℝ) + CT) * sr2scKc L C0 := by positivity
    linarith
  refine ⟨max N0T 1, sr2scProg m iT PT, 0,
    fun N es => ⌈sr2stBudget S Cst (KT + 2 * K0) (ε + 4 * (η : ℝ)) N (es.map (srExchRate N))⌉₊,
    sr2scNeed needT, 2 * Cst, KT + 2 * K0, le_max_right _ _, by linarith,
    sr2scNeed_poly hpolyT, ?_, ?_⟩
  · intro R lim dp N es numR numJ w nP sys μ nReads BUCKETS TUP TEND hN hdom hord hloc hTok hepre
      hbk htag hwd hTT hneed
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNT : N0T ≤ N := le_trans (le_max_left _ _) hN
    have hη0 : (0 : ℚ) ≤ η := hη.le
    obtain ⟨hTUPlt, hcnt, hhdr⟩ := sr2sc_region hloc
    have hlen : es.length = m := by
      have := har _ hdom; simpa using this
    set vals : List ℤ := [(N : ℤ), ((2 ^ w : ℕ) : ℤ), (nP : ℤ), (nReads : ℤ), (BUCKETS : ℤ),
      (TUP : ℤ), (TEND : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) with hvals
    have hvlen : vals.length = 7 + m := by simp [hvals, hlen]; omega
    have hw := hneed.word; have hc := hneed.cells; have hs := hneed.space; have hdp := hneed.depth
    simp only [sr2scNeed] at hw hc hdp
    have hTUPs : TUP < lim.space := by omega
    have hword : (TEND : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : TEND ≤ lim.space)) hs
    have h16 : (16 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 16 ≤ max 32 (needT
      [N, nReads, nP, 2 ^ w, TEND - TUP]).word)) hw
    have hd : dp < lim.depth := by omega
    -- the per-tuple calls
    have hcall : ∀ t (ht : t < sys.length) (μt : ℕ → ℤ),
        sr2scMemInv μ μt sys t nReads BUCKETS TEND →
        Meets lim (sr2scProg m iT PT ++ R) (iT + 1) (dp + 1)
          ([vals.getD 0 0, vals.getD 1 0, vals.getD 2 0, vals.getD 3 0, vals.getD 4 0,
            vals.getD 5 0 + 1 + 16 * t, vals.getD 5 0, vals.getD 6 0] ++ vals.drop 7) μt
          (sr2scTt S L b (sr2stWc kids route) N es ε η CT KT sys t)
          (sr2scStepPost (sys[t]'ht) nReads BUCKETS TEND μt) := by
      intro t ht μt hinv
      have hmem := List.getElem_mem ht
      obtain ⟨hH, hat⟩ := hhdr t ht
      have hpre : Sr2CorrTupPre S L N es η (sys[t]'ht) :=
        ⟨hTok.pop_lt _ hmem, hTok.sig_len _ hmem, hTok.child_R _ hmem, hTok.child_G _ hmem,
          hTok.pre_ne _ hmem, hTok.sizes _ hmem⟩
      have hat' : ∀ μ'' : ℕ → ℤ, (∀ a, TUP ≤ a → a < TEND → μ'' a = μt a) →
          Sr2TupAt μ'' (TUP + 1 + 16 * t) (sys[t]'ht) := fun μ'' h'' =>
        hat μ'' fun a h1 h2 => (h'' a h1 h2).trans (hinv.2 a h2 (Or.inr (by omega)))
      have hneedT : (needT [N, nReads, nP, 2 ^ w, TEND - TUP]).Ok lim TEND (dp + 1) :=
        hneed.mono (le_max_right _ _) le_rfl (by simp only [sr2scNeed]; omega)
      have hwdt : ∀ p < nReads, ∀ a : Fin nP,
          ((sys[t]'ht).fCnt p a : ℤ) ≤ μt (BUCKETS + 3 * (p * nP + a.val) + 1) ∧
            μt (BUCKETS + 3 * (p * nP + a.val) + 1) ≤ lim.word ∧
            ((sys[t]'ht).fSum p a : ℤ) ≤ μt (BUCKETS + 3 * (p * nP + a.val) + 2) ∧
            μt (BUCKETS + 3 * (p * nP + a.val) + 2) ≤ lim.word := by
        intro p hp a
        obtain ⟨-, i1, i2⟩ := hinv.1 p hp a
        obtain ⟨w1, w2, w3, w4⟩ := hwd p hp a
        have k1 := sr2sc_take_add_le sys (fun c => c.fCnt p a) t ht
        have k2 := sr2sc_take_add_le sys (fun c => c.fSum p a) t ht
        have n1 := sr2sc_take_nonneg sys (fun c => c.fCnt p a) t
        have n2 := sr2sc_take_nonneg sys (fun c => c.fSum p a) t
        unfold sr2stFCnt at w1; unfold sr2stFSum at w3
        rw [i1, i2]
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hM := hT [] lim (dp + 1) N es numR numJ w nP (sys[t]'ht) μt nReads BUCKETS
        (TUP + 1 + 16 * t) TUP TEND hNT hdom hord hpre hat' (by omega) hH (hepre _ hmem) hbk hwdt
        hneedT
      have hM2 := (sr2cd_meets_behind (Q := [sr2scBody m (iT + 1)]) hM).append R
      have hargs : ([vals.getD 0 0, vals.getD 1 0, vals.getD 2 0, vals.getD 3 0, vals.getD 4 0,
            vals.getD 5 0 + 1 + 16 * t, vals.getD 5 0, vals.getD 6 0] ++ vals.drop 7) =
          [(N : ℤ), ((2 ^ w : ℕ) : ℤ), (nP : ℤ), (nReads : ℤ), (BUCKETS : ℤ),
            ((TUP + 1 + 16 * t : ℕ) : ℤ), (TUP : ℤ), (TEND : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) := by
        simp [hvals]
      rw [hargs]
      have htime : sr2scTt S L b (sr2stWc kids route) N es ε η CT KT sys t =
          ⌈CT * (Real.log (N : ℝ) + 1) ^ KT * (N : ℝ) ^ (ε + 2 * (η : ℝ)) *
            sr2scCharge S L b (sr2stWc kids route) N es (sys[t]'ht)⌉₊ := by
        unfold sr2scTt; rw [dif_pos ht]
      rw [htime]
      exact hM2
    have hbody := sr2sc_body_ends (lim := lim) (Prog := sr2scProg m iT PT ++ R) (d := dp) m (iT + 1)
      hvlen (by simp [hvals]) hcnt (fun t ht => (hhdr t ht).1) hTUPs hword h16 hd
      (sr2scTt S L b (sr2stWc kids route) N es ε η CT KT sys) hcall
    refine Meets.of_body (body := sr2scBody m (iT + 1)) (by simp [sr2scProg, Program.behind]) ?_
    refine hbody.mono ?_ ?_
    · -- time
      have hreal := sr2sc_time_le hroute hset hret hTok hN1 hη0 hdom hε.le hCT KT m
      rw [← hCst] at hreal
      have h2 := hreal.trans (Nat.le_ceil _)
      beta_reduce
      exact_mod_cast h2
    · intro σ' hinv
      refine ⟨fun p hp a => ?_, hinv.2⟩
      obtain ⟨h0, h1, h2⟩ := hinv.1 p hp a
      rw [List.take_length] at h1 h2
      refine ⟨h0.trans (htag p hp a), ?_, ?_⟩
      · rw [h1]; unfold sr2stFCnt; push_cast [List.map_map]; rfl
      · rw [h2]; unfold sr2stFSum; push_cast [List.map_map]; rfl
  · intro N es hN hdom
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    set B := sr2stBudget S Cst (KT + 2 * K0) (ε + 4 * (η : ℝ)) N (es.map (srExchRate N))
    have hB1 : 1 ≤ B := by
      have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      have hFd := sr2sc_Fd_nonneg hset hdom
      have hΛ : 1 ≤ (Real.log (N : ℝ) + 1) ^ (KT + 2 * K0) :=
        one_le_pow₀ (by linarith [Real.log_nonneg hN1'])
      have hE : 1 ≤ (N : ℝ) ^ ((((sr2fsF (S.st (es.map (srExchRate N))) -
          S.d (es.map (srExchRate N)) : ℚ)) : ℝ) + (ε + 4 * (η : ℝ))) :=
        Real.one_le_rpow hN1' (by
          have : (0 : ℝ) ≤ ((sr2fsF (S.st (es.map (srExchRate N))) -
            S.d (es.map (srExchRate N)) : ℚ) : ℝ) := by exact_mod_cast hFd
          have : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη
          linarith)
      simp only [B, sr2stBudget]
      have := mul_le_mul (mul_le_mul hCst1 hΛ zero_le_one (by linarith)) hE zero_le_one
        (by positivity)
      linarith
    have h2 : sr2stBudget S (2 * Cst) (KT + 2 * K0) (ε + 4 * (η : ℝ)) N (es.map (srExchRate N)) =
        2 * B := by simp only [B, sr2stBudget]; ring
    rw [h2]
    have := Nat.ceil_lt_add_one (show 0 ≤ B by linarith)
    linarith
end APSPResearch.Modular.SharedRows

end
end

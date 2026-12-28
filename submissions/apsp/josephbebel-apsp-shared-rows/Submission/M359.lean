module

public import Submission.M10
public import Submission.M13
public import Submission.M152
public import Submission.M193
public import Submission.M198
import all Submission.M198
public meta import Submission.M3
public import Submission.M358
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
# Shared-rows 2.8532298: kind RAM library, stage C bookkeeping (`ModSr2LayKindRamLibTupsAdSc`)

Prefix `sr2lkrtaS`. Simp lemmas for `sr2lkrtaSetW`, `Sr2lkrtaBase` after the header stores of PC,
`Sr2lkrtaTabsB` under a frame, and the disjointness facts of the PC targets.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section SetW
variable (g : Sr2lvgPar) (W : Sr2lkrtaW) (TT : ℕ)

@[simp] theorem sr2lkrtaS_setW_sft : (sr2lkrtaSetW g W TT).sft = W.sft := rfl
@[simp] theorem sr2lkrtaS_setW_sot : (sr2lkrtaSetW g W TT).sot = W.sot := rfl
@[simp] theorem sr2lkrtaS_setW_nt : (sr2lkrtaSetW g W TT).nt = W.nt := rfl
@[simp] theorem sr2lkrtaS_setW_nb : (sr2lkrtaSetW g W TT).nb = W.nb := rfl
@[simp] theorem sr2lkrtaS_setW_nj : (sr2lkrtaSetW g W TT).nj = W.nj := rfl
@[simp] theorem sr2lkrtaS_setW_nr : (sr2lkrtaSetW g W TT).nr = W.nr := rfl
@[simp] theorem sr2lkrtaS_setW_np : (sr2lkrtaSetW g W TT).np = W.np := rfl
@[simp] theorem sr2lkrtaS_setW_sl : (sr2lkrtaSetW g W TT).sl = W.sl := rfl
@[simp] theorem sr2lkrtaS_setW_inv : (sr2lkrtaSetW g W TT).inv = W.inv := rfl
@[simp] theorem sr2lkrtaS_setW_pa : (sr2lkrtaSetW g W TT).pa = W.pa := rfl
@[simp] theorem sr2lkrtaS_setW_sigt : (sr2lkrtaSetW g W TT).sigt = W.sigt := rfl
@[simp] theorem sr2lkrtaS_setW_ps : (sr2lkrtaSetW g W TT).ps = W.ps := rfl
@[simp] theorem sr2lkrtaS_setW_lt : (sr2lkrtaSetW g W TT).lt = W.lt := rfl
@[simp] theorem sr2lkrtaS_setW_vofa : (sr2lkrtaSetW g W TT).vofa = TT + 8 * W.nt := rfl
@[simp] theorem sr2lkrtaS_setW_jofa : (sr2lkrtaSetW g W TT).jofa =
    TT + 8 * W.nt + sr2lake3Off (sr2lkrtaCR g W) W.nt := rfl
@[simp] theorem sr2lkrtaS_setW_siga : (sr2lkrtaSetW g W TT).siga =
    TT + 8 * W.nt + sr2lake3Off (sr2lkrtaCR g W) W.nt + sr2lake3Off (sr2lkrtaCJ g W) W.nt := rfl
@[simp] theorem sr2lkrtaS_setW_CR : sr2lkrtaCR g (sr2lkrtaSetW g W TT) = sr2lkrtaCR g W := rfl
@[simp] theorem sr2lkrtaS_setW_CJ : sr2lkrtaCJ g (sr2lkrtaSetW g W TT) = sr2lkrtaCJ g W := rfl
@[simp] theorem sr2lkrtaS_setW_CRJ : sr2lkrtaCRJ g (sr2lkrtaSetW g W TT) = sr2lkrtaCRJ g W := rfl

theorem sr2lkrtaS_setW_hv {s : ℕ} (h : s < 24 ∨ 26 < s) :
    (sr2lkrtaSetW g W TT).hv s = W.hv s := by
  by_cases hs : s < 28
  · rcases h with h | h <;> interval_cases s <;> first | rfl | omega
  · simp only [Sr2lkrtaW.hv, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

end SetW

/-- The base facts of the header after PC's three header stores. -/
theorem sr2lkrtaS_base_set {lim : Limits} {μ μ' : ℕ → ℤ} {g : Sr2lvgPar} {W : Sr2lkrtaW}
    {H PG PB TT : ℕ} (hI : Sr2lkrtaBase lim μ g W H PG PB)
    (hμ : ∀ s < 28, μ' (H + s) = (sr2lkrtaSetW g W TT).hv s)
    (hrows : ∀ z, PG ≤ z → z < H → μ' z = μ z)
    (hw : ∀ s < 28, ((sr2lkrtaSetW g W TT).hv s : ℤ) ≤ lim.word) :
    Sr2lkrtaBase lim μ' g (sr2lkrtaSetW g W TT) H PG PB := by
  obtain ⟨h1, h2, h3⟩ := hI.pg
  refine ⟨hμ, hw, hI.pg, hI.gv, hI.npr, hI.nt, hI.ad, fun l hl s hs => ?_, fun l hl s hs => ?_, hI.ok⟩
  · obtain ⟨a, b, c⟩ := hI.sf l hl s hs; exact ⟨by show μ' (W.sft + l * g.NF + s) = _; rw [hrows _ b c]; exact a, b, c⟩
  · obtain ⟨a, b, c⟩ := hI.so l hl s hs; exact ⟨by show μ' (W.sot + l * g.NO + s) = _; rw [hrows _ b c]; exact a, b, c⟩

/-- The label tables survive writes outside `[W.lt, W.ps + nT + 1)`. -/
theorem sr2lkrtaS_tabs_agree {μ μ' : ℕ → ℤ} {g : Sr2lvgPar} {W : Sr2lkrtaW}
    (hT : Sr2lkrtaTabsB μ g W)
    (hag : ∀ z, W.lt ≤ z → z < W.ps + W.nt + 1 → μ' z = μ z)
    (had : W.lt = W.toff + W.npr + 1 ∧ W.crt = W.lt + 3 * W.nt ∧ W.cjt = W.crt + W.nt ∧
      W.pv = W.cjt + W.nt ∧ W.pj = W.pv + W.nt + 1 ∧ W.ps = W.pj + W.nt + 1) :
    Sr2lkrtaTabsB μ' g W := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := had
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hT
  refine ⟨fun τ hτ f hf => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_⟩
  · rw [hag _ (by omega) (by omega)]; exact t1 τ hτ f hf
  · rw [hag _ (by omega) (by omega)]; exact t2 τ hτ
  · rw [hag _ (by omega) (by omega)]; exact t3 τ hτ
  · rw [hag _ (by omega) (by omega)]; exact t4 i hi
  · rw [hag _ (by omega) (by omega)]; exact t5 i hi
  · rw [hag _ (by omega) (by omega)]; exact t6 i hi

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
# Shared-rows 2.8532298: kind RAM library, prep stage C (`ModSr2LayKindRamLibTupsAdSd`)

Prefix `sr2lkrtaS`. **`sr2lkrtaS_pc_done`**: proof of `sr2lkrtaS_pc_meets`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The base facts and label tables survive a fill whose target misses `[PG, H + 28)` and the
label tables. -/
theorem sr2lkrtaS_pres {lim : Limits} {μa μb : ℕ → ℤ} {g : Sr2lvgPar} {V : Sr2lkrtaW}
    {H PG PB A n : ℕ} (hI : Sr2lkrtaBase lim μa g V H PG PB) (hT : Sr2lkrtaTabsB μa g V)
    (hk : ∀ z < PB, (z < A ∨ A + n ≤ z) → μb z = μa z)
    (hlow : ∀ z, PG ≤ z → z < H + 28 → (z < A ∨ A + n ≤ z))
    (hlab : ∀ z, V.lt ≤ z → z < V.ps + V.nt + 1 → (z < A ∨ A + n ≤ z)) :
    Sr2lkrtaBase lim μb g V H PG PB ∧ Sr2lkrtaTabsB μb g V := by
  obtain ⟨hp1, hp2, hp3⟩ := hI.pg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hI.ad
  exact ⟨hI.agree2 fun z hz1 hz2 => hk z (by omega) (hlow z hz1 hz2),
    sr2lkrtaS_tabs_agree hT (fun z hz1 hz2 => hk z (by omega) (hlab z hz1 hz2))
      ⟨a1, a2, a3, a4, a5, a6⟩⟩

/-- `Off f τ + f τ ≤ Off f n` for `τ < n`. -/
theorem sr2lkrtaS_off_lt (f : ℕ → ℕ) {τ n : ℕ} (h : τ < n) :
    sr2lake3Off f τ + f τ ≤ sr2lake3Off f n := by
  unfold sr2lake3Off
  rw [← sum_range_succ]
  exact sum_le_sum_of_subset (range_subset_range.2 h)

macro "sw_omega" : tactic => `(tactic| (try simp only [sr2lkrtaS_setW_siga, sr2lkrtaS_setW_jofa,
  sr2lkrtaS_setW_vofa, sr2lkrtaS_setW_nt, sr2lkrtaS_setW_nb, sr2lkrtaS_setW_ps, sr2lkrtaS_setW_lt,
  sr2lkrtaS_setW_inv, sr2lkrtaS_setW_sl, sr2lkrtaS_setW_np, sr2lkrtaS_setW_pa, sr2lkrtaS_setW_nj,
  sr2lkrtaS_setW_sigt, sr2lkrtaS_setW_CR, sr2lkrtaS_setW_CJ, sr2lkrtaS_setW_CRJ] at *) <;> omega)

set_option maxHeartbeats 16000000 in
theorem sr2lkrtaS_pc_done : stub_pi% @sr2lkrtaS_pc_meets.stmt := by
  intro lim P x d hx μ g W W' H PG PB D B TT numJ nP π sigOf hd hI hz hW' hT hNB hnj hnp hsl hnP1 hA hAP hsg hpool hD hsp
  subst hW' hnj hnp
  refine Meets.of_body hx.pc ?_
  unfold sr2lkrtaPCBody sr2lkrtaPCT
  have hH := hI.hd
  have hwd := hI.hw
  obtain ⟨hp1, hp2, hp3⟩ := hI.pg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hI.ad
  simp only [sr2lkrtaS_setW_siga, sr2lkrtaS_setW_nt, sr2lkrtaS_setW_nb, sr2lkrtaS_setW_vofa,
    sr2lkrtaS_setW_jofa] at hA hAP
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hNB.w
  have hrd : ∀ s < 28, μ (((H : ℤ) + ((s : ℕ) : ℤ)).toNat) = (W.hv s : ℤ) := fun s hs => by
    rw [show ((H : ℤ) + ((s : ℕ) : ℤ)).toNat = H + s by omega]; exact hH s hs
  have h14 : μ (((H : ℤ) + 14).toNat) = (W.nt : ℤ) := hrd 14 (by norm_num)
  have h17 : μ (((H : ℤ) + 17).toNat) = (W.pv : ℤ) := hrd 17 (by norm_num)
  have h18 : μ (((H : ℤ) + 18).toNat) = (W.pj : ℤ) := hrd 18 (by norm_num)
  have h22 : μ (((H : ℤ) + 22).toNat) = (W.nb : ℤ) := hrd 22 (by norm_num)
  have h10 : μ (((H : ℤ) + 10).toNat) = (W.inv : ℤ) := hrd 10 (by norm_num)
  have h9 : μ (((H : ℤ) + 9).toNat) = (W.sl : ℤ) := hrd 9 (by norm_num)
  have h8 : μ (((H : ℤ) + 8).toNat) = (W.np : ℤ) := hrd 8 (by norm_num)
  have h27 : μ (((H : ℤ) + 27).toNat) = (W.nj : ℤ) := hrd 27 (by norm_num)
  have pvnt : μ (((W.pv : ℤ) + (W.nt : ℤ)).toNat) = (sr2lake3Off (sr2lkrtaCR g W) W.nt : ℤ) := by
    rw [show ((W.pv : ℤ) + (W.nt : ℤ)).toNat = W.pv + W.nt by omega]; exact hT.2.2.2.1 W.nt le_rfl
  have pjnt : μ (((W.pj : ℤ) + (W.nt : ℤ)).toNat) = (sr2lake3Off (sr2lkrtaCJ g W) W.nt : ℤ) := by
    rw [show ((W.pj : ℤ) + (W.nt : ℤ)).toNat = W.pj + W.nt by omega]; exact hT.2.2.2.2.1 W.nt le_rfl
  have w14 : (W.nt : ℤ) ≤ lim.word := hwd 14 (by norm_num)
  have w22 : (W.nb : ℤ) ≤ lim.word := hwd 22 (by norm_num)
  have w10 : (W.inv : ℤ) ≤ lim.word := hwd 10 (by norm_num)
  have w9 : (W.sl : ℤ) ≤ lim.word := hwd 9 (by norm_num)
  have w8 : (W.np : ℤ) ≤ lim.word := hwd 8 (by norm_num)
  have w27 : (W.nj : ℤ) ≤ lim.word := hwd 27 (by norm_num)
  have hsp1 : ∀ m : ℕ, m ≤ PB → (m : ℤ) ≤ lim.word := fun m hm =>
    le_trans (by exact_mod_cast (show m ≤ lim.space by omega)) hsw
  have hvo1 := hNB.vo.1
  have hvo2 := hNB.vo.2
  have hpow8 : 2 ^ B ≤ 2 ^ (2 * B + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have wR : ((sr2lake3Off (sr2lkrtaCR g W) W.nt : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show _ ≤ 2 ^ (2 * B + 8) + lim.space by omega)) hNB.w
  have wJ : ((sr2lake3Off (sr2lkrtaCJ g W) W.nt : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show _ ≤ 2 ^ (2 * B + 8) + lim.space by omega)) hNB.w
  light_set (W.nt : ℤ) using h14
  light_set ((sr2lake3Off (sr2lkrtaCR g W) W.nt : ℕ) : ℤ) using h17, pvnt, hT.2.2.2.1 W.nt le_rfl
  light_set ((sr2lake3Off (sr2lkrtaCJ g W) W.nt : ℕ) : ℤ) using h18, pjnt, hT.2.2.2.2.1 W.nt le_rfl
  light_set ((TT + 8 * W.nt : ℕ) : ℤ)
  light_set ((TT + 8 * W.nt + sr2lake3Off (sr2lkrtaCR g W) W.nt : ℕ) : ℤ)
  light_set ((TT + 8 * W.nt + sr2lake3Off (sr2lkrtaCR g W) W.nt + sr2lake3Off (sr2lkrtaCJ g W) W.nt : ℕ) : ℤ)
  light_set (W.nb : ℤ) using h22
  light_set (W.inv : ℤ) using h10
  light_set (W.sl : ℤ) using h9
  light_set (W.np : ℤ) using h8
  light_set (W.nj : ℤ) using h27
  light_store (H + 24) ((TT + 8 * W.nt : ℕ) : ℤ)
  light_store (H + 25) ((TT + 8 * W.nt + sr2lake3Off (sr2lkrtaCR g W) W.nt : ℕ) : ℤ)
  light_store (H + 26) ((TT + 8 * W.nt + sr2lake3Off (sr2lkrtaCR g W) W.nt + sr2lake3Off (sr2lkrtaCJ g W) W.nt : ℕ) : ℤ)
  set μs : ℕ → ℤ := Function.update (Function.update (Function.update μ (H + 24)
    ((TT + 8 * W.nt : ℕ) : ℤ)) (H + 25)
    ((TT + 8 * W.nt + sr2lake3Off (sr2lkrtaCR g W) W.nt : ℕ) : ℤ)) (H + 26)
    ((TT + 8 * W.nt + sr2lake3Off (sr2lkrtaCR g W) W.nt + sr2lake3Off (sr2lkrtaCJ g W) W.nt : ℕ) : ℤ)
    with hμs
  have hμs_ne : ∀ z, (z < H + 24 ∨ H + 27 ≤ z) → μs z = μ z := fun z hz => by
    simp only [hμs, Function.update_apply]
    repeat rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))]
  have hμs24 : μs (H + 24) = ((TT + 8 * W.nt : ℕ) : ℤ) := by simp [hμs]
  have hμs25 : μs (H + 25) = ((TT + 8 * W.nt + sr2lake3Off (sr2lkrtaCR g W) W.nt : ℕ) : ℤ) := by
    simp [hμs]
  have hμs26 : μs (H + 26) = ((TT + 8 * W.nt + sr2lake3Off (sr2lkrtaCR g W) W.nt +
      sr2lake3Off (sr2lkrtaCJ g W) W.nt : ℕ) : ℤ) := by simp [hμs]
  have hVhv : ∀ s, (s < 24 ∨ 26 < s) → (sr2lkrtaSetW g W TT).hv s = W.hv s := fun s hs =>
    sr2lkrtaS_setW_hv g W TT hs
  have hIs : Sr2lkrtaBase lim μs g (sr2lkrtaSetW g W TT) H PG PB :=
    sr2lkrtaS_base_set hI (fun s hs => by
        by_cases h24 : s = 24
        · subst h24; exact hμs24
        by_cases h25 : s = 25
        · subst h25; exact hμs25
        by_cases h26 : s = 26
        · subst h26; exact hμs26
        rw [hμs_ne _ (by omega), hVhv s (by omega)]; exact hH s hs)
      (fun z h1 h2 => hμs_ne z (by omega))
      (fun s hs => by
        by_cases h : s < 24 ∨ 26 < s
        · rw [hVhv s h]; exact hwd s hs
        · have : s = 24 ∨ s = 25 ∨ s = 26 := by omega
          rcases this with rfl | rfl | rfl
          · exact hsp1 (TT + 8 * W.nt) (by omega)
          · exact hsp1 (TT + 8 * W.nt + sr2lake3Off (sr2lkrtaCR g W) W.nt) (by omega)
          · exact hsp1 (TT + 8 * W.nt + sr2lake3Off (sr2lkrtaCR g W) W.nt + sr2lake3Off (sr2lkrtaCJ g W) W.nt) (by omega))
  have hTs : Sr2lkrtaTabsB μs g W :=
    sr2lkrtaS_tabs_agree hT (fun z h1 h2 => hμs_ne z (by omega)) ⟨a1, a2, a3, a4, a5, a6⟩
  have hNBV : Sr2lkrtaNB lim g (sr2lkrtaSetW g W TT) B :=
    ⟨hNB.b, hNB.sm, hNB.nt, hNB.sl, hNB.w, hNB.big, hNB.nj, hNB.sg, hNB.vo, hNB.crj⟩
  simp only [sr2lkrtaS_setW_siga, sr2lkrtaS_setW_nt, sr2lkrtaS_setW_nb, sr2lkrtaS_setW_sigt,
    sr2lkrtaS_setW_pa, sr2lkrtaS_setW_inv, sr2lkrtaS_setW_sl, sr2lkrtaS_setW_np] at hsg hpool hsl
  have hsgs : ∀ l₁ < 2 ^ g.nK, ∀ l₂ < 2 ^ g.nK, ∀ r < W.nb,
      μs (W.sigt + (l₁ * 2 ^ g.nK + l₂) * W.nb + r) = ((sigOf l₁ l₂).getD r 0 : ℤ) ∧
      W.sigt + (l₁ * 2 ^ g.nK + l₂) * W.nb + r < PB ∧
      (W.sigt + (l₁ * 2 ^ g.nK + l₂) * W.nb + r < TT + 8 * W.nt + sr2lake3Off (sr2lkrtaCR g W) W.nt +
          sr2lake3Off (sr2lkrtaCJ g W) W.nt ∨
        TT + 8 * W.nt + sr2lake3Off (sr2lkrtaCR g W) W.nt + sr2lake3Off (sr2lkrtaCJ g W) W.nt +
          W.nt * W.nb ≤ W.sigt + (l₁ * 2 ^ g.nK + l₂) * W.nb + r) ∧
      ((sigOf l₁ l₂).getD r 0 : ℤ) ≤ lim.word := by
    intro l₁ h1 l₂ h2 r hr
    obtain ⟨a, b, c, d', e'⟩ := hsg l₁ h1 l₂ h2 r hr
    exact ⟨by rw [hμs_ne _ (by omega)]; exact a, b, d', e'⟩
  have M1 := sr2lkrtaS_siga_w (V := sr2lkrtaSetW g W TT) hx sigOf hd hIs hTs hNBV (by sw_omega) (by sw_omega) hsgs hD hsp
  simp only [sr2lkrtaS_setW_siga, sr2lkrtaS_setW_nt, sr2lkrtaS_setW_nb] at M1
  light_call M1 with r1 μ1 ⟨hr1, hsig1, hk1⟩
  obtain ⟨hI1, hT1⟩ := sr2lkrtaS_pres hIs hTs hk1 (fun z h1 h2 => by sw_omega) (fun z h1 h2 => by sw_omega)
  have M2 := sr2lkrtaS_vofa_w (V := sr2lkrtaSetW g W TT) hx hd hI1 hT1 hNBV (by sw_omega)
    (by show TT + 8 * W.nt + sr2lake3Off (sr2lkrtaCR g W) W.nt ≤ PB; omega) hD hsp
  simp only [sr2lkrtaS_setW_siga, sr2lkrtaS_setW_jofa, sr2lkrtaS_setW_vofa, sr2lkrtaS_setW_nt, sr2lkrtaS_setW_CR,
    sr2lkrtaS_setW_nr] at M2
  light_call M2 with r2 μ2 ⟨hr2, hvof2, hk2⟩
  obtain ⟨hI2, hT2⟩ := sr2lkrtaS_pres hI1 hT1 hk2 (fun z h1 h2 => by sw_omega) (fun z h1 h2 => by sw_omega)
  have M3 := sr2lkrtaS_inv0_w (V := sr2lkrtaSetW g W TT) hx hd hI2 hNBV hD hsp
  simp only [sr2lkrtaS_setW_inv, sr2lkrtaS_setW_sl, sr2lkrtaS_setW_np] at M3
  light_call M3 with r3 μ3 ⟨hr3, hz3, hk3⟩
  obtain ⟨hI3, hT3⟩ := sr2lkrtaS_pres hI2 hT2 hk3 (fun z h1 h2 => by sw_omega) (fun z h1 h2 => by sw_omega)
  have hpool3 : ∀ j (hj : j < W.nj), μ3 (W.pa + j) = ((π ⟨j, hj⟩).val : ℤ) ∧ W.pa + j < PB ∧
      (W.pa + j < W.inv ∨ W.inv + W.sl * W.np ≤ W.pa + j) := by
    intro j hj
    obtain ⟨a, b, c, d', e'⟩ := hpool j hj
    refine ⟨?_, b, e'⟩
    rw [hk3 _ b e', hk2 _ b (by sw_omega), hk1 _ b (by sw_omega), hμs_ne _ (by omega)]
    exact a
  have M4 := sr2lkrtaS_inv_w (V := sr2lkrtaSetW g W TT) hx π hd hI3 hNBV rfl rfl hsl hpool3 hz3 hD hsp
  simp only [sr2lkrtaS_setW_inv, sr2lkrtaS_setW_sl, sr2lkrtaS_setW_np, sr2lkrtaS_setW_nj] at M4
  light_call M4 with r4 μ4 ⟨hr4, hinv4, hk4⟩
  obtain ⟨hI4, hT4⟩ := sr2lkrtaS_pres hI3 hT3 hk4 (fun z h1 h2 => by sw_omega) (fun z h1 h2 => by sw_omega)
  have M5 := sr2lkrtaS_jofa_w (V := sr2lkrtaSetW g W TT) hx π hd hI4 hT4 hNBV rfl rfl hsl
    (by sw_omega) (by sw_omega) hinv4 hD hsp
  simp only [sr2lkrtaS_setW_jofa, sr2lkrtaS_setW_nt, sr2lkrtaS_setW_CJ, sr2lkrtaS_setW_sl] at M5
  light_call M5 with r5 μ5 ⟨hr5, hjof5, hk5⟩
  obtain ⟨hI5, hT5⟩ := sr2lkrtaS_pres hI4 hT4 hk5 (fun z h1 h2 => by sw_omega) (fun z h1 h2 => by sw_omega)
  have M6 := sr2lkrtaS_tt_w (V := sr2lkrtaSetW g W TT) (TT := TT) hx hd hI5 hT5 hNBV (by sw_omega) (by sw_omega)
    (by sw_omega) (by sw_omega) (by sw_omega) hD hsp
  simp only [sr2lkrtaS_setW_vofa, sr2lkrtaS_setW_jofa, sr2lkrtaS_setW_siga, sr2lkrtaS_setW_nt,
    sr2lkrtaS_setW_nb, sr2lkrtaS_setW_CR, sr2lkrtaS_setW_CJ, sr2lkrtaS_setW_CRJ] at M6
  light_call M6 with r6 μ6 ⟨hr6, htt6, hk6⟩
  obtain ⟨hI6, hT6⟩ := sr2lkrtaS_pres hI5 hT5 hk6 (fun z h1 h2 => by sw_omega) (fun z h1 h2 => by sw_omega)
  have hia : ∀ s a, s < W.sl → a < W.np → s * W.np + a < W.sl * W.np := fun s a hs ha => by
    calc s * W.np + a < (s + 1) * W.np := by nlinarith
      _ ≤ W.sl * W.np := Nat.mul_le_mul_right _ hs
  have hsa : ∀ τ r, τ < W.nt → r < W.nb → W.nb * τ + r < W.nt * W.nb := fun τ r hτ hr => by
    calc W.nb * τ + r < W.nb * (τ + 1) := by nlinarith
      _ ≤ W.nb * W.nt := Nat.mul_le_mul_left _ hτ
      _ = W.nt * W.nb := Nat.mul_comm _ _
  refine ⟨hr6, hI6, hT6, htt6, ?_, ?_, ?_, ?_, ?_⟩ <;> try dsimp only
  · intro τ hτ ρ hρ
    have := sr2lkrtaS_off_lt (sr2lkrtaCR g W) hτ
    rw [hk6 _ (by sw_omega) (by sw_omega), hk5 _ (by sw_omega) (by sw_omega), hk4 _ (by sw_omega) (by sw_omega),
      hk3 _ (by sw_omega) (by sw_omega)]
    exact hvof2 τ hτ ρ hρ
  · intro s hs a ha
    have := hia s a hs ha
    rw [hk6 _ (by sw_omega) (by sw_omega), hk5 _ (by sw_omega) (by sw_omega)]
    exact hinv4 s hs a ha
  · intro τ hτ j hj
    have := sr2lkrtaS_off_lt (sr2lkrtaCJ g W) hτ
    rw [hk6 _ (by sw_omega) (by sw_omega)]
    exact hjof5 τ hτ j hj
  · intro τ hτ r hr
    have := hsa τ r hτ hr
    rw [hk6 _ (by sw_omega) (by sw_omega), hk5 _ (by sw_omega) (by sw_omega), hk4 _ (by sw_omega) (by sw_omega),
      hk3 _ (by sw_omega) (by sw_omega), hk2 _ (by sw_omega) (by sw_omega)]
    exact hsig1 τ hτ r hr
  · intro z hz h1 h2 h3
    rw [hk6 z hz (by sw_omega), hk5 z hz (by sw_omega), hk4 z hz (by sw_omega), hk3 z hz (by sw_omega),
      hk2 z hz (by sw_omega), hk1 z hz (by sw_omega), hμs_ne z h3]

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
# Shared-rows 2.8532298: kind RAM library, prep stage D (`ModSr2LayKindRamLibTupsAdSe`)

Prefix `sr2lkrtaS`. **`sr2lkrtaS_pd_done`**: proof of `sr2lkrtaS_pd_meets`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option maxHeartbeats 16000000 in
theorem sr2lkrtaS_pd_done : stub_pi% @sr2lkrtaS_pd_meets.stmt := by
  intro lim P x d hx μ g W H PG PB D B B9 RB nE ed pool hd hT hNB hnE hedg hH hI hRB hRBd
  refine Meets.of_body hx.pd ?_
  unfold sr2lkrtaPDBody sr2lkrtaPDT
  have hwd := hI.hw
  have hhd := fun s hs => (hI.lay.hd s hs).1
  have hpb := hI.pb
  have he9 := hI.e9
  have hsp := hI.sp
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hI.w
  have hrd : ∀ s < 28, μ (((H : ℤ) + ((s : ℕ) : ℤ)).toNat) = (W.hv s : ℤ) := fun s hs => by
    rw [show ((H : ℤ) + ((s : ℕ) : ℤ)).toNat = H + s by omega]; exact hhd s hs
  have h14 : μ (((H : ℤ) + 14).toNat) = (W.nt : ℤ) := hrd 14 (by norm_num)
  have h20 : μ (((H : ℤ) + 20).toNat) = (W.edg : ℤ) := hrd 20 (by norm_num)
  have h19 : μ (((H : ℤ) + 19).toNat) = (W.ps : ℤ) := hrd 19 (by norm_num)
  have h26 : μ (((H : ℤ) + 26).toNat) = (W.siga : ℤ) := hrd 26 (by norm_num)
  have h22 : μ (((H : ℤ) + 22).toNat) = (W.nb : ℤ) := hrd 22 (by norm_num)
  have h16 : μ (((H : ℤ) + 16).toNat) = (W.cjt : ℤ) := hrd 16 (by norm_num)
  have h21 : μ (((H : ℤ) + 21).toNat) = (W.pa : ℤ) := hrd 21 (by norm_num)
  have h8 : μ (((H : ℤ) + 8).toNat) = (W.np : ℤ) := hrd 8 (by norm_num)
  have hnE' : μ ((W.edg : ℤ).toNat) = (nE : ℤ) := by
    rw [Int.toNat_natCast]; exact hnE
  have hsb : μ (((W.ps : ℤ) + (W.nt : ℤ)).toNat) = (sr2lake3Off (sr2lkrtaCRJ g W) W.nt : ℤ) := by
    rw [show ((W.ps : ℤ) + (W.nt : ℤ)).toNat = W.ps + W.nt by omega]
    exact hT.2.2.2.2.2 W.nt le_rfl
  have hw1 : ∀ m : ℕ, m ≤ lim.space → (m : ℤ) ≤ lim.word := fun m hm =>
    le_trans (by exact_mod_cast hm) hsw
  have hwnt : (W.nt : ℤ) ≤ lim.word := hwd 14 (by norm_num)
  have hwe : (W.edg : ℤ) ≤ lim.word := hwd 20 (by norm_num)
  have hwps : (W.ps : ℤ) ≤ lim.word := hwd 19 (by norm_num)
  have hwsi : (W.siga : ℤ) ≤ lim.word := hwd 26 (by norm_num)
  have hwnb : (W.nb : ℤ) ≤ lim.word := hwd 22 (by norm_num)
  have hwcj : (W.cjt : ℤ) ≤ lim.word := hwd 16 (by norm_num)
  have hwpa : (W.pa : ℤ) ≤ lim.word := hwd 21 (by norm_num)
  have hwnp : (W.np : ℤ) ≤ lim.word := hwd 8 (by norm_num)
  have hcrj := hNB.crj
  have hpow8 : 2 ^ B * 2 ^ B ≤ 2 ^ (2 * B + 8) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hwcrj : ((sr2lake3Off (sr2lkrtaCRJ g W) W.nt : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show _ ≤ 2 ^ (2 * B + 8) + lim.space by omega)) hI.w
  light_set (W.nt : ℤ) using h14
  light_set (W.edg : ℤ) using h20
  light_set (nE : ℤ) using hnE'
  light_set (W.ps : ℤ) using h19
  light_set ((W.ps + W.nt + 1 : ℕ) : ℤ)
  light_set ((W.siga + W.nt * W.nb : ℕ) : ℤ) using h26, h22
  light_set (W.cjt : ℤ) using h16
  light_set (W.pa : ℤ) using h21
  light_set (W.np : ℤ) using h8
  light_set ((sr2lake3Off (sr2lkrtaCRJ g W) W.nt : ℕ) : ℤ) using hsb, hT.2.2.2.2.2 W.nt le_rfl
  have hE9 : W.siga + W.nt * W.nb + nE * 9 ≤ W.ps + W.nt + 1 := he9
  have hpar := hI.edb
  have hepat := hx.epat
  have EP := sr2lkrta_ep_meets (d := d + 1) hx.ep hx.epat hI (by omega)
  light_call EP with r1 μ1 ⟨hE1, hk1⟩
  have hwE9 : ((W.siga + W.nt * W.nb : ℕ) : ℤ) ≤ lim.word := hw1 _ (by omega)
  have hwE9' : ((W.siga + W.nt * W.nb + 9 * nE : ℕ) : ℤ) ≤ lim.word := hw1 _ (by omega)
  have hwnE : (nE : ℤ) ≤ lim.word := hw1 _ (by omega)
  light_store RB (nE : ℤ)
  light_store (RB + 1) ((W.siga + W.nt * W.nb : ℕ) : ℤ)
  light_store (RB + 2) ((W.siga + W.nt * W.nb + 9 * nE : ℕ) : ℤ)
  light_store (RB + 3) ((sr2lake3Off (sr2lkrtaCRJ g W) W.nt : ℕ) : ℤ)
  light_store (RB + 4) (W.nt : ℤ)
  light_set 0
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try dsimp only
  · intro i hi
    simp only [Function.update_apply]
    repeat rw [if_neg (by omega)]
    exact hE1 i hi
  · simp
  · simp
  · simp
  · simp
  · simp
  · intro z hz1 hz2 hz3
    simp only [Function.update_apply]
    repeat rw [if_neg (by omega)]
    exact hk1 z (by omega) hz1 hz2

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
# Shared-rows 2.8532298: kind RAM library, prep stage A: the TOFF fill (`ModSr2LayKindRamLibTupsAdSf`)

Prefix `sr2lkrtaS`. `sr2lkrtaSHv0` is the header after the phase-1 stores of `PA`;
`sr2lkrtaS_toff_w` is the TOFF fill run with `PB := LT` on that header.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The header after the phase-1 stores of stage A (words 14..20 and 24..26 are 0). -/
def sr2lkrtaSHv0 (g : Sr2lvgPar) (SFT SOT numR nP SL INV LT TOFF pool nb SIGT numJ : ℕ) : ℕ → ℕ :=
  fun s => [SFT, SOT, g.NF, g.NO, g.nK, g.FF, g.FO, numR, nP, SL, INV, LT, TOFF,
    2 ^ g.nK * 2 ^ g.nK, 0, 0, 0, 0, 0, 0, 0, pool, nb, SIGT, 0, 0, 0, numJ].getD s 0

set_option maxHeartbeats 4000000 in
/-- The TOFF fill on the phase-1 header. -/
theorem sr2lkrtaS_toff_w {lim : Limits} {P : Program} {x : Sr2lkrtaIx} {d : ℕ}
    (hx : Sr2lkrtaIxAt P x) {μ : ℕ → ℤ} {g : Sr2lvgPar}
    {H D B SFT SOT numR nP SL INV LT TOFF pool nb SIGT numJ : ℕ} (hOK : g.OK)
    (hd : d + 3 < lim.depth)
    (hH : ∀ s < 28, μ (H + s) = (sr2lkrtaSHv0 g SFT SOT numR nP SL INV LT TOFF pool nb SIGT numJ s : ℤ))
    (hw : ∀ s < 28, (sr2lkrtaSHv0 g SFT SOT numR nP SL INV LT TOFF pool nb SIGT numJ s : ℤ) ≤ lim.word)
    (hINV : H + 28 ≤ INV) (hTO : INV + SL * nP = TOFF) (hLT : LT = TOFF + (2 ^ g.nK * 2 ^ g.nK + 1))
    (hsf : ∀ l < 2 ^ g.nK, ∀ s < g.NF, μ (SFT + l * g.NF + s) = sr2lkrlMem (g.SF l) s ∧
      SFT + l * g.NF + s < H)
    (hso : ∀ l < 2 ^ g.nK, ∀ s < g.NO, μ (SOT + l * g.NO + s) = sr2lkrlMem (g.SO l) s ∧
      SOT + l * g.NO + s < H)
    (hD : sr2lkrtaDDA ≤ D) (hsp : LT + D ≤ lim.space)
    (hB : 2 * g.nK + g.NF + g.NO + 3 < B) (hsm : numR < 2 ^ B ∧ nP < 2 ^ B ∧ SL < 2 ^ B)
    (hbig : SFT ≤ lim.space ∧ SOT ≤ lim.space ∧ INV ≤ lim.space)
    (hW : ((2 ^ (2 * B + 8) + lim.space : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P x.toff.p (d + 1) [(TOFF : ℤ), ((2 ^ g.nK * 2 ^ g.nK + 1 : ℕ) : ℤ), (H : ℤ), (LT : ℤ)] μ
      (sr2lake3FillT (2 ^ g.nK * 2 ^ g.nK + 1) (sr2lkrtaToffT B + 80 * 28 + 40)) fun r μ' =>
      r = 0 ∧ (∀ i < 2 ^ g.nK * 2 ^ g.nK + 1, μ' (TOFF + i) = (sr2lake3Off (sr2lkrtaBf g) i : ℤ)) ∧
        ∀ z < LT, (z < TOFF ∨ TOFF + (2 ^ g.nK * 2 ^ g.nK + 1) ≤ z) → μ' z = μ z := by
  have e12 : sr2lkrtaSHv0 g SFT SOT numR nP SL INV LT TOFF pool nb SIGT numJ 12 = TOFF := rfl
  have e0 : sr2lkrtaSHv0 g SFT SOT numR nP SL INV LT TOFF pool nb SIGT numJ 0 = SFT := rfl
  have e1 : sr2lkrtaSHv0 g SFT SOT numR nP SL INV LT TOFF pool nb SIGT numJ 1 = SOT := rfl
  have e7 : sr2lkrtaSHv0 g SFT SOT numR nP SL INV LT TOFF pool nb SIGT numJ 7 = numR := rfl
  have e8 : sr2lkrtaSHv0 g SFT SOT numR nP SL INV LT TOFF pool nb SIGT numJ 8 = nP := rfl
  have e9 : sr2lkrtaSHv0 g SFT SOT numR nP SL INV LT TOFF pool nb SIGT numJ 9 = SL := rfl
  have e10 : sr2lkrtaSHv0 g SFT SOT numR nP SL INV LT TOFF pool nb SIGT numJ 10 = INV := rfl
  have hpos : 0 < 2 ^ g.nK * 2 ^ g.nK := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have M := sr2lkrta_toff_meets (d := d + 1) (hv := sr2lkrtaSHv0 g SFT SOT numR nP SL INV LT TOFF pool nb SIGT numJ)
    (H := H) (PB := LT) (D := D) (B := B) hx.toffp hx.toffq hx.div hx.pow hx.log hOK
    (fun s hs => ⟨hH s hs, by omega, Or.inl (by rw [e12]; omega), hw s hs⟩)
    ⟨rfl, rfl, rfl, rfl, rfl⟩
    (fun l hl s hs => by
      obtain ⟨a, b⟩ := hsf l hl s hs
      exact ⟨by rw [e0]; exact a, by rw [e0]; omega, Or.inl (by rw [e0, e12]; omega)⟩)
    (fun l hl s hs => by
      obtain ⟨a, b⟩ := hso l hl s hs
      exact ⟨by rw [e1]; exact a, by rw [e1]; omega, Or.inl (by rw [e1, e12]; omega)⟩)
    (by rw [e12]; omega) (by unfold sr2lkrtaDDA at hD; omega) hsp (by omega)
    ⟨by rw [e7]; exact hsm.1, by rw [e8]; exact hsm.2.1, by rw [e9]; exact hsm.2.2⟩
    ⟨by rw [e0]; exact hbig.1, by rw [e1]; exact hbig.2.1, by rw [e10]; exact hbig.2.2, by
      have := hsm.2.1; omega⟩
    (by omega) hW
  rw [e12] at M
  exact M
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
# Shared-rows 2.8532298: kind RAM library, prep stage A (`ModSr2LayKindRamLibTupsAdSg`)

Prefix `sr2lkrtaS`. **`sr2lkrtaS_pa_done`**: proof of `sr2lkrtaS_pa_meets`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option maxHeartbeats 32000000 in
theorem sr2lkrtaS_pa_done : stub_pi% @sr2lkrtaS_pa_meets.stmt := by
  intro lim P x d hx μ g D B N numR numI numJ tw ttab eoff ei ed loff lval nP pool slots fr ph TUP PG Wb SCR SFT SOT SIGT nb hd hOK hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg9 hg10 hgb hsf hso hPG hnP1 hB hm hw hD hsp hTUP hnt
  refine Meets.of_body hx.pa ?_
  unfold sr2lkrtaPABody sr2lkrtaPAT sr2lkrtaH1S
  obtain ⟨SL, hSL⟩ : ∃ SL, SL = numJ / nP + 1 := ⟨_, rfl⟩
  have hSLdef : SL = sr2lvgSL numJ nP := hSL
  have hJ : numJ < SL * nP := by
    rw [hSL, Nat.mul_comm]; exact Nat.lt_mul_div_succ numJ hnP1
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hw
  have hb := hB
  have hpow8 : 2 ^ B * 2 ^ B ≤ 2 ^ (2 * B + 8) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hwd : ∀ m : ℕ, m ≤ 2 ^ B * 2 ^ B → (m : ℤ) ≤ lim.word := fun m hm =>
    le_trans (by exact_mod_cast (show m ≤ 2 ^ (2 * B + 8) + lim.space by omega)) hw
  have hws : ∀ m : ℕ, m ≤ lim.space → (m : ℤ) ≤ lim.word := fun m hm =>
    le_trans (by exact_mod_cast hm) hsw
  have hBB : B < 2 ^ B := Nat.lt_two_pow_self
  have hB1 : 2 ^ B ≤ 2 ^ B * 2 ^ B := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos B)
  have hpos : 0 < 2 ^ g.nK * 2 ^ g.nK := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hnK2 : 2 ^ g.nK * 2 ^ g.nK ≤ 2 ^ B := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmSL : SL < 2 ^ B := by rw [hSLdef]; exact hm.2.2
  have hSLn : SL * nP ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul hmSL.le hm.2.1.le
  have hnK : g.nK < 2 ^ B := by omega
  have hFF : g.FF ≤ g.NF := by
    have := card_le_card (hOK 0).1; rw [(hOK 0).2.1, card_range] at this; exact this
  have hFO : g.FO ≤ g.NO := by
    have := card_le_card (hOK 0).2.2.1; rw [(hOK 0).2.2.2, card_range] at this; exact this
  have gk0 : μ (((PG : ℤ)).toNat) = (g.nK : ℤ) := by rw [Int.toNat_natCast]; exact hg0
  have gk : ∀ k : ℕ, ∀ v : ℤ, μ (PG + k) = v → μ (((PG : ℤ) + (k : ℤ)).toNat) = v := fun k v h => by
    rw [show ((PG : ℤ) + (k : ℤ)).toNat = PG + k by omega]; exact h
  have gk1 := gk 1 _ hg1
  have gk2 := gk 2 _ hg2
  have gk3 := gk 3 _ hg3
  have gk4 := gk 4 _ hg4
  have gk5 := gk 5 _ hg5
  have gk6 := gk 6 _ hg6
  have gk9 := gk 9 _ hg9
  have gk10 := gk 10 _ hg10
  simp only [Nat.cast_ofNat, Nat.cast_one] at gk1 gk2 gk3 gk4 gk5 gk6 gk9 gk10
  ram_light_begin
  ram_light_set (g.nK : ℤ) using gk0
  ram_light_set (g.NF : ℤ) using gk1
  ram_light_set (g.FF : ℤ) using gk2
  ram_light_set (g.NO : ℤ) using gk3
  ram_light_set (g.FO : ℤ) using gk4
  ram_light_set (SFT : ℤ) using gk5
  ram_light_set (SOT : ℤ) using gk6
  ram_light_set (SIGT : ℤ) using gk9
  ram_light_set (nb : ℤ) using gk10
  have hp256 : 2 ^ (2 * B + 8) = 256 * (2 ^ B * 2 ^ B) := by
    rw [show 2 * B + 8 = B + B + 8 by ring, pow_add, pow_add]; ring
  have hwd' : ∀ m : ℕ, m ≤ 256 * (2 ^ B * 2 ^ B) → (m : ℤ) ≤ lim.word := fun m hm =>
    le_trans (by exact_mod_cast (show m ≤ 2 ^ (2 * B + 8) + lim.space by omega)) hw
  have h16 : 16 ≤ 2 ^ B := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2B2 : 2 * 2 ^ B + 2 ≤ 2 ^ B * 2 ^ B := by nlinarith
  have hdiv := srDivNat_meets (d := d + 1) (p := x.div) (μ := μ) (a := numJ) (b := nP) hx.div hnP1
    (hwd' _ (by have := hm.2.1; have := hJ; have := hSLn; have := h2B2; omega))
  ram_light_call hdiv with r1 μ1 ⟨hμ1, hr1⟩
  rw [hμ1]
  subst hr1
  have hwSL : (SL : ℤ) ≤ lim.word := hwd _ (by omega)
  ram_light_set (SL : ℤ) using hSL
  have hpw := paPow2_meets (d := d + 1) (p := x.pow) hx.pow μ (e := g.nK)
    (hwd _ (by have : 2 ^ g.nK ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega); omega))
  ram_light_call hpw with r2 μ2 ⟨hr2, hμ2⟩
  rw [hμ2]
  subst hr2
  have hwnpr : ((2 ^ g.nK * 2 ^ g.nK : ℕ) : ℤ) ≤ lim.word := hwd _ (by omega)
  have hwnpr2 : ((2 ^ g.nK : ℕ) : ℤ) * ((2 ^ g.nK : ℕ) : ℤ) ≤ lim.word := by
    rw [← Nat.cast_mul]; exact hwnpr
  have hwnpr3 : (2 : ℤ) ^ g.nK * (2 : ℤ) ^ g.nK ≤ lim.word := by
    have := hwnpr2; push_cast at this; exact this
  have habs : |((2 ^ g.nK : ℕ) : ℤ) * ((2 ^ g.nK : ℕ) : ℤ)| ≤ lim.word := by
    rw [abs_of_nonneg (by positivity)]; exact hwnpr2
  have habs3 : |(2 : ℤ) ^ g.nK * (2 : ℤ) ^ g.nK| ≤ lim.word := by
    rw [abs_of_nonneg (by positivity)]; exact hwnpr3
  have hsp' : SCR + 42 + SL * nP + 2 ^ g.nK * 2 ^ g.nK + D ≤ lim.space := by rw [hSLdef]; exact hsp
  have hab : ∀ z : ℤ, 0 ≤ z → z ≤ lim.word → |z| ≤ lim.word := fun z h1 h2 => by
    rw [abs_of_nonneg h1]; exact h2
  have hLT1 := hws (SCR + 41 + SL * nP + 2 ^ g.nK * 2 ^ g.nK) (by omega)
  have hLT2 := hws (SCR + 41 + SL * nP + 2 ^ g.nK * 2 ^ g.nK + 1) (by omega)
  have hLT3 := hws (SCR + 41 + SL * nP) (by omega)
  have habA2 := hab _ (by positivity) hLT1
  have habA3 := hab _ (by positivity) hLT2
  have habA1 := hab _ (by positivity) hLT3
  push_cast at hLT1 hLT2 hLT3 habA1 habA2 habA3
  have hspw : ∀ m : ℕ, m ≤ SCR + 42 + SL * nP + 2 ^ g.nK * 2 ^ g.nK → (m : ℤ) ≤ lim.word :=
    fun m hm => hws m (by omega)
  ram_light_set ((2 ^ g.nK * 2 ^ g.nK : ℕ) : ℤ) using hwnpr2, hwnpr3, habs, habs3
  ram_light_set ((SCR + 6 : ℕ) : ℤ)
  ram_light_set ((SCR + 41 : ℕ) : ℤ)
  ram_light_set ((SCR + 41 + SL * nP : ℕ) : ℤ)
  ram_light_set ((SCR + 41 + SL * nP + 2 ^ g.nK * 2 ^ g.nK + 1 : ℕ) : ℤ) using hLT1, hLT2, hLT3, habA1, habA2, habA3
  ram_light_store (SCR + 6 + 0) (SFT : ℤ)
  ram_light_store (SCR + 6 + 1) (SOT : ℤ)
  ram_light_store (SCR + 6 + 2) (g.NF : ℤ)
  ram_light_store (SCR + 6 + 3) (g.NO : ℤ)
  ram_light_store (SCR + 6 + 4) (g.nK : ℤ)
  ram_light_store (SCR + 6 + 5) (g.FF : ℤ)
  ram_light_store (SCR + 6 + 6) (g.FO : ℤ)
  ram_light_store (SCR + 6 + 7) (numR : ℤ)
  ram_light_store (SCR + 6 + 8) (nP : ℤ)
  ram_light_store (SCR + 6 + 9) (SL : ℤ)
  ram_light_store (SCR + 6 + 10) ((SCR + 41 : ℕ) : ℤ)
  ram_light_store (SCR + 6 + 11) ((SCR + 41 + SL * nP + 2 ^ g.nK * 2 ^ g.nK + 1 : ℕ) : ℤ)
  ram_light_store (SCR + 6 + 12) ((SCR + 41 + SL * nP : ℕ) : ℤ)
  ram_light_store (SCR + 6 + 13) ((2 ^ g.nK * 2 ^ g.nK : ℕ) : ℤ)
  ram_light_store (SCR + 6 + 14) (0 : ℤ)
  ram_light_store (SCR + 6 + 15) (0 : ℤ)
  ram_light_store (SCR + 6 + 16) (0 : ℤ)
  ram_light_store (SCR + 6 + 17) (0 : ℤ)
  ram_light_store (SCR + 6 + 18) (0 : ℤ)
  ram_light_store (SCR + 6 + 19) (0 : ℤ)
  ram_light_store (SCR + 6 + 20) (0 : ℤ)
  ram_light_store (SCR + 6 + 21) (pool : ℤ)
  ram_light_store (SCR + 6 + 22) (nb : ℤ)
  ram_light_store (SCR + 6 + 23) (SIGT : ℤ)
  ram_light_store (SCR + 6 + 24) (0 : ℤ)
  ram_light_store (SCR + 6 + 25) (0 : ℤ)
  ram_light_store (SCR + 6 + 26) (0 : ℤ)
  ram_light_store (SCR + 6 + 27) (numJ : ℤ)
  set μh : ℕ → ℤ := (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update μ (SCR + 6 + 0) (SFT : ℤ)) (SCR + 6 + 1) (SOT : ℤ)) (SCR + 6 + 2) (g.NF : ℤ)) (SCR + 6 + 3) (g.NO : ℤ)) (SCR + 6 + 4) (g.nK : ℤ)) (SCR + 6 + 5) (g.FF : ℤ)) (SCR + 6 + 6) (g.FO : ℤ)) (SCR + 6 + 7) (numR : ℤ)) (SCR + 6 + 8) (nP : ℤ)) (SCR + 6 + 9) (SL : ℤ)) (SCR + 6 + 10) ((SCR + 41 : ℕ) : ℤ)) (SCR + 6 + 11) ((SCR + 41 + SL * nP + 2 ^ g.nK * 2 ^ g.nK + 1 : ℕ) : ℤ)) (SCR + 6 + 12) ((SCR + 41 + SL * nP : ℕ) : ℤ)) (SCR + 6 + 13) ((2 ^ g.nK * 2 ^ g.nK : ℕ) : ℤ)) (SCR + 6 + 14) (0 : ℤ)) (SCR + 6 + 15) (0 : ℤ)) (SCR + 6 + 16) (0 : ℤ)) (SCR + 6 + 17) (0 : ℤ)) (SCR + 6 + 18) (0 : ℤ)) (SCR + 6 + 19) (0 : ℤ)) (SCR + 6 + 20) (0 : ℤ)) (SCR + 6 + 21) (pool : ℤ)) (SCR + 6 + 22) (nb : ℤ)) (SCR + 6 + 23) (SIGT : ℤ)) (SCR + 6 + 24) (0 : ℤ)) (SCR + 6 + 25) (0 : ℤ)) (SCR + 6 + 26) (0 : ℤ)) (SCR + 6 + 27) (numJ : ℤ)) with hμh
  have hμlo : ∀ a, a < SCR + 6 → μh a = μ a := by
    intro a ha
    simp only [hμh, Function.update_apply]
    repeat rw [if_neg (by omega)]
  have hμhd : ∀ s < 28, μh (SCR + 6 + s) = (sr2lkrtaSHv0 g SFT SOT numR nP SL (SCR + 41)
      (SCR + 41 + SL * nP + 2 ^ g.nK * 2 ^ g.nK + 1) (SCR + 41 + SL * nP) pool nb SIGT numJ s : ℤ) := by
    intro s hs
    interval_cases s <;> simp [hμh, Function.update_apply, sr2lkrtaSHv0]
  have hwh : ∀ s < 28, (sr2lkrtaSHv0 g SFT SOT numR nP SL (SCR + 41)
      (SCR + 41 + SL * nP + 2 ^ g.nK * 2 ^ g.nK + 1) (SCR + 41 + SL * nP) pool nb SIGT numJ s : ℤ)
        ≤ lim.word := by
    intro s hs
    have h1 : sr2lkrtaSHv0 g SFT SOT numR nP SL (SCR + 41)
      (SCR + 41 + SL * nP + 2 ^ g.nK * 2 ^ g.nK + 1) (SCR + 41 + SL * nP) pool nb SIGT numJ s
        ≤ 2 ^ (2 * B + 8) + lim.space := by
      have hmn := hm.1
      have hJ' : numJ ≤ 2 ^ B * 2 ^ B := by nlinarith
      rw [hp256] at *
      interval_cases s <;> simp [sr2lkrtaSHv0] <;> omega
    exact le_trans (by exact_mod_cast h1) hw
  have hsfh : ∀ l < 2 ^ g.nK, ∀ s < g.NF, μh (SFT + l * g.NF + s) = sr2lkrlMem (g.SF l) s ∧
      SFT + l * g.NF + s < SCR + 6 := fun l hl s hs => by
    obtain ⟨a, _, c⟩ := hsf l hl s hs
    exact ⟨by rw [hμlo _ (by omega)]; exact a, by omega⟩
  have hsoh : ∀ l < 2 ^ g.nK, ∀ s < g.NO, μh (SOT + l * g.NO + s) = sr2lkrlMem (g.SO l) s ∧
      SOT + l * g.NO + s < SCR + 6 := fun l hl s hs => by
    obtain ⟨a, _, c⟩ := hso l hl s hs
    exact ⟨by rw [hμlo _ (by omega)]; exact a, by omega⟩
  have hTW := sr2lkrtaS_toff_w (x := x) (d := d) hx (μ := μh) (g := g) (H := SCR + 6) (D := D)
    (B := B) (SFT := SFT) (SOT := SOT) (numR := numR) (nP := nP) (SL := SL) (INV := SCR + 41)
    (LT := SCR + 41 + SL * nP + 2 ^ g.nK * 2 ^ g.nK + 1) (TOFF := SCR + 41 + SL * nP)
    (pool := pool) (nb := nb) (SIGT := SIGT) (numJ := numJ) hOK hd hμhd hwh (by omega) rfl rfl
    hsfh hsoh hD (by omega) hB ⟨hm.1, hm.2.1, hmSL⟩ ⟨hgb.1, hgb.2.1, by omega⟩ hw
  have hwn1 : ((2 ^ g.nK * 2 ^ g.nK : ℕ) : ℤ) + 1 ≤ lim.word := by
    have := hwd' (2 ^ g.nK * 2 ^ g.nK + 1) (by omega)
    push_cast at this ⊢; exact this
  have hwn2 : ((2 ^ g.nK * 2 ^ g.nK + 1 : ℕ) : ℤ) ≤ lim.word := hwd' _ (by omega)
  have hwn3 : (2 ^ g.nK * 2 ^ g.nK : ℤ) + 1 ≤ lim.word := by
    have := hwn1; push_cast at this; exact this
  have hz1 : (0 : ℤ) ≤ 2 ^ g.nK * 2 ^ g.nK := by positivity
  have hz2 : (0 : ℤ) ≤ ((2 ^ g.nK : ℕ) : ℤ) * ((2 ^ g.nK : ℕ) : ℤ) := by positivity
  have hz3 : (2 : ℤ) * ((2 ^ B : ℕ) : ℤ) + 2 ≤ ((2 ^ B : ℕ) : ℤ) * ((2 ^ B : ℕ) : ℤ) := by
    exact_mod_cast h2B2
  have hz4 : (0 : ℤ) ≤ ((2 ^ B : ℕ) : ℤ) * ((2 ^ B : ℕ) : ℤ) := by positivity
  ram_light_call hTW with r3 μ3 ⟨hr3, htab3, hfr3⟩
  obtain ⟨nT, hnT⟩ : ∃ nT, nT = g.trips.length := ⟨_, rfl⟩
  have hnt3 : μ3 (((SCR : ℤ) + 41 + (SL : ℤ) * (nP : ℤ) + (2 : ℤ) ^ g.nK * (2 : ℤ) ^ g.nK).toNat) = (nT : ℤ) := by
    have e1 : (((SCR : ℤ) + 41 + (SL : ℤ) * (nP : ℤ) + (2 : ℤ) ^ g.nK * (2 : ℤ) ^ g.nK).toNat)
        = (SCR + 41 + SL * nP) + 2 ^ g.nK * 2 ^ g.nK := by
      have : ((SCR + 41 + SL * nP + 2 ^ g.nK * 2 ^ g.nK : ℕ) : ℤ)
          = (SCR : ℤ) + 41 + (SL : ℤ) * (nP : ℤ) + (2 : ℤ) ^ g.nK * (2 : ℤ) ^ g.nK := by push_cast; ring
      rw [← this, Int.toNat_natCast]
    rw [e1]
    have := htab3 (2 ^ g.nK * 2 ^ g.nK) (by omega)
    rw [this, hnT, sr2lkrta_trips_len]
  have hnT8 : 8 * nT < 2 ^ B := by rw [hnT]; exact hnt
  have hbnd : ∀ m : ℕ, m ≤ lim.space + 2 ^ B * 2 ^ B → (m : ℤ) ≤ lim.word ∧ |(m : ℤ)| ≤ lim.word := by
    intro m hm'
    have h1 : (m : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast (show m ≤ 2 ^ (2 * B + 8) + lim.space by rw [hp256]; omega)) hw
    exact ⟨h1, by rw [abs_of_nonneg (by positivity)]; exact h1⟩
  have hTUPn : TUP + 1 + 16 * nT + 1 ≤ lim.word := by rw [hnT]; exact hTUP
  have hbT : ((TUP + 1 + 16 * nT : ℕ) : ℤ) ≤ lim.word ∧ |((TUP + 1 + 16 * nT : ℕ) : ℤ)| ≤ lim.word := by
    have h1 : ((TUP + 1 + 16 * nT : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
    exact ⟨h1, by rw [abs_of_nonneg (by positivity)]; exact h1⟩
  have hbT1 : ((TUP + 1 + 16 * nT + 1 : ℕ) : ℤ) ≤ lim.word ∧ |((TUP + 1 + 16 * nT + 1 : ℕ) : ℤ)| ≤ lim.word := by
    have h1 : ((TUP + 1 + 16 * nT + 1 : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
    exact ⟨h1, by rw [abs_of_nonneg (by positivity)]; exact h1⟩
  have hnpe : ((2 ^ g.nK : ℕ) : ℤ) * ((2 ^ g.nK : ℕ) : ℤ) = (2 : ℤ) ^ g.nK * (2 : ℤ) ^ g.nK := by
    push_cast; ring
  obtain ⟨bn1, bn2⟩ := hbnd nT (by omega)
  push_cast at bn1 bn2
  ram_light_set (nT : ℤ) using hnt3, bn1, bn2
  obtain ⟨bA38, bB38⟩ := hbnd (((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) (by omega)
  push_cast at bA38 bB38
  ram_light_set (((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) : ℕ) : ℤ) using bA38, bB38
  obtain ⟨bA39, bB39⟩ := hbnd ((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) + nT) (by omega)
  push_cast at bA39 bB39
  ram_light_set ((((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) + nT) : ℕ) : ℤ) using bA39, bB39
  obtain ⟨bA40, bB40⟩ := hbnd (((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) + nT) + nT) (by omega)
  push_cast at bA40 bB40
  ram_light_set (((((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) + nT) + nT) : ℕ) : ℤ) using bA40, bB40
  obtain ⟨bA41, bB41⟩ := hbnd ((((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) + nT) + nT) + nT + 1) (by omega)
  push_cast at bA41 bB41
  ram_light_set ((((((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) + nT) + nT) + nT + 1) : ℕ) : ℤ) using bA41, bB41
  obtain ⟨bA42, bB42⟩ := hbnd (((((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) + nT) + nT) + nT + 1) + nT + 1) (by omega)
  push_cast at bA42 bB42
  ram_light_set (((((((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) + nT) + nT) + nT + 1) + nT + 1) : ℕ) : ℤ) using bA42, bB42
  obtain ⟨bA43, bB43⟩ := hbnd ((((((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) + nT) + nT) + nT + 1) + nT + 1) + nT + 1) (by omega)
  push_cast at bA43 bB43
  ram_light_set ((((((((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) + nT) + nT) + nT + 1) + nT + 1) + nT + 1) : ℕ) : ℤ) using bA43, bB43
  have bTU := hbT
  push_cast at bTU
  ram_light_set (((TUP + 1 + 16 * nT) : ℕ) : ℤ) using bTU.1, bTU.2
  push_cast at hbT hbT1
  ram_light_store (SCR + 6 + 14) ((nT : ℕ) : ℤ)
  ram_light_store (SCR + 6 + 15) (((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) : ℕ) : ℤ)
  ram_light_store (SCR + 6 + 16) ((((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) + nT) : ℕ) : ℤ)
  ram_light_store (SCR + 6 + 17) (((((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) + nT) + nT) : ℕ) : ℤ)
  ram_light_store (SCR + 6 + 18) ((((((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) + nT) + nT) + nT + 1) : ℕ) : ℤ)
  ram_light_store (SCR + 6 + 19) (((((((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) + nT) + nT) + nT + 1) + nT + 1) : ℕ) : ℤ)
  ram_light_store (SCR + 6 + 20) (((TUP + 1 + 16 * nT) + 1 : ℕ) : ℤ)
  ram_light_store (SCR + 1) (((TUP + 1 + 16 * nT) : ℕ) : ℤ)
  ram_light_store (SCR + 2) ((((((((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) + nT) + nT) + nT + 1) + nT + 1) + nT + 1) : ℕ) : ℤ)
  ram_light_set 0
  set μF : ℕ → ℤ := (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update μ3 (SCR + 6 + 14) (nT : ℤ)) (SCR + 6 + 15) (((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) : ℕ) : ℤ)) (SCR + 6 + 16) ((((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) + nT) : ℕ) : ℤ)) (SCR + 6 + 17) (((((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) + nT) + nT) : ℕ) : ℤ)) (SCR + 6 + 18) ((((((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) + nT) + nT) + nT + 1) : ℕ) : ℤ)) (SCR + 6 + 19) (((((((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) + nT) + nT) + nT + 1) + nT + 1) : ℕ) : ℤ)) (SCR + 6 + 20) (((TUP + 1 + 16 * nT) + 1 : ℕ) : ℤ)) (SCR + 1) (((TUP + 1 + 16 * nT) : ℕ) : ℤ)) (SCR + 2) ((((((((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) + nT) + nT) + nT + 1) + nT + 1) + nT + 1) : ℕ) : ℤ)) with hμF
  obtain ⟨W, hW⟩ : ∃ W : Sr2lkrtaW, W = ⟨SFT, SOT, g.NF, g.NO, g.nK, g.FF, g.FO, numR, nP, SL, SCR + 41, ((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1), (SCR + 41 + SL * nP), (2 ^ g.nK * 2 ^ g.nK), nT, (((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT), ((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) + nT), (((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) + nT) + nT), ((((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) + nT) + nT) + nT + 1), (((((((SCR + 41 + SL * nP) + (2 ^ g.nK * 2 ^ g.nK) + 1) + 3 * nT) + nT) + nT) + nT + 1) + nT + 1), (TUP + 1 + 16 * nT) + 1, pool, nb, SIGT, 0, 0, 0, numJ⟩ := ⟨_, rfl⟩
  have hμh_o : ∀ a, (a < SCR + 6 ∨ SCR + 34 ≤ a) → μh a = μ a := by
    intro a ha
    simp only [hμh, Function.update_apply]
    repeat rw [if_neg (by omega)]
  have hFo : ∀ a, a ≠ SCR + 1 → a ≠ SCR + 2 → (a < SCR + 6 + 14 ∨ SCR + 6 + 21 ≤ a) → μF a = μ3 a := by
    intro a h1 h2 h3
    simp only [hμF, Function.update_apply]
    repeat rw [if_neg (by omega)]
  have hμ3h : ∀ a, a < SCR + 41 + SL * nP → μ3 a = μh a := fun a ha => hfr3 a (by omega) (Or.inl ha)
  have hHW : ∀ s < 28, (W.hv s : ℤ) = (sr2lkrtaSHv0 g SFT SOT numR nP SL (SCR + 41)
      (SCR + 41 + SL * nP + 2 ^ g.nK * 2 ^ g.nK + 1) (SCR + 41 + SL * nP) pool nb SIGT numJ s : ℤ) ∨ 
      (14 ≤ s ∧ s ≤ 20) := by
    intro s hs
    by_cases h : 14 ≤ s ∧ s ≤ 20
    · exact Or.inr h
    · left
      subst hW
      interval_cases s <;> first | rfl | (exfalso; omega)
  have hFh : ∀ s < 28, μF (SCR + 6 + s) = (W.hv s : ℤ) := by
    intro s hs
    by_cases h : 14 ≤ s ∧ s ≤ 20
    · subst hW
      obtain ⟨h1, h2⟩ := h
      interval_cases s <;> simp [hμF, Function.update_apply, Sr2lkrtaW.hv]
    · rw [hFo _ (by omega) (by omega) (by omega), hμ3h _ (by omega), hμhd s hs]
      rcases hHW s hs with h' | h'
      · exact h'.symm
      · exact absurd h' h
  have hWw : ∀ s < 28, (W.hv s : ℤ) ≤ lim.word := by
    intro s hs
    rcases hHW s hs with h' | h'
    · rw [h']; exact hwh s hs
    · subst hW
      obtain ⟨h1, h2⟩ := h'
      interval_cases s <;> first
        | exact (hbnd _ (by simp [Sr2lkrtaW.hv]; omega)).1
        | (simp [Sr2lkrtaW.hv]; omega)
  have hWt : W.toff = SCR + 41 + SL * nP := by rw [hW]
  have hWl : W.lt = SCR + 41 + SL * nP + 2 ^ g.nK * 2 ^ g.nK + 1 := by rw [hW]
  have hBase : Sr2lkrtaBase lim μF g W (SCR + 6) PG (W.ps + W.nt + 1) := by
    refine ⟨hFh, hWw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hOK⟩
    · subst hW
      show PG ≤ SCR + 6 ∧ SCR + 6 + 28 ≤ SCR + 41 ∧ SCR + 41 + SL * nP ≤ SCR + 41 + SL * nP
      exact ⟨by omega, by omega, le_refl _⟩
    · subst hW; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · subst hW; rfl
    · subst hW; exact hnT
    · subst hW; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, le_refl _⟩
    · intro l hl s hs
      obtain ⟨a, b, c⟩ := hsf l hl s hs
      refine ⟨?_, by rw [hW]; exact b, by rw [hW]; show SFT + l * g.NF + s < SCR + 6; omega⟩
      rw [hW]
      show μF (SFT + l * g.NF + s) = _
      rw [hFo _ (by omega) (by omega) (by omega), hμ3h _ (by omega), hμh_o _ (Or.inl (by omega))]
      exact a
    · intro l hl s hs
      obtain ⟨a, b, c⟩ := hso l hl s hs
      refine ⟨?_, by rw [hW]; exact b, by rw [hW]; show SOT + l * g.NO + s < SCR + 6; omega⟩
      rw [hW]
      show μF (SOT + l * g.NO + s) = _
      rw [hFo _ (by omega) (by omega) (by omega), hμ3h _ (by omega), hμh_o _ (Or.inl (by omega))]
      exact a
  refine ⟨rfl, W, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hBase, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (subst hW; first | rfl | exact hSLdef)
    | skip
  · intro c hc
    show μF (W.toff + c) = _
    rw [hWt, hFo _ (by omega) (by omega) (by omega)]
    exact htab3 c (by omega)
  · show μF (SCR + 1) = _
    have hWn : W.nt = nT := by rw [hW]
    rw [hWn]
    simp [hμF, Function.update_apply]
  · show μF (SCR + 2) = _
    have hWn : W.nt = nT := by rw [hW]
    have hWps : W.ps = SCR + 41 + SL * nP + 2 ^ g.nK * 2 ^ g.nK + 1 + 3 * nT + nT + nT + (nT + 1) + (nT + 1) := by
      rw [hW]; dsimp only; omega
    rw [hWn, hWps]
    simp [hμF, Function.update_apply]
    omega
  · intro z hz h1 h2 h3 h4
    show μF z = μ z
    rw [hWl] at hz
    rw [hWt, hWl] at h4
    rw [hFo z h1 h2 (by omega), hfr3 z (by omega) (by omega), hμh_o z h3]
  ram_time? []

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: kind RAM library, stage Meets aliases (`ModSr2LayKindRamLibTupsAdSAlias`)

`subst_auto` finds the proof of a placeholder `X` only as `X_done`: alias the four prep-stage proofs.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lkrtaS_pa_meets_done : stub_pi% @sr2lkrtaS_pa_meets.stmt := sr2lkrtaS_pa_done
theorem sr2lkrtaS_pb_meets_done : stub_pi% @sr2lkrtaS_pb_meets.stmt := sr2lkrtaS_pb_done
theorem sr2lkrtaS_pc_meets_done : stub_pi% @sr2lkrtaS_pc_meets.stmt := sr2lkrtaS_pc_done
theorem sr2lkrtaS_pd_meets_done : stub_pi% @sr2lkrtaS_pd_meets.stmt := sr2lkrtaS_pd_done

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
open Light Finset
variable {numR numI numJ w nP : ℕ}
section
variable {lim : Limits} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
  {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ}
  {nb Wb POOL TUP PG PGE SCR SFT SOT RFT ROT SIGT B B9 D nEm BND : ℕ}
end
section
variable {lim : Limits} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
  {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ}
  {nb Wb POOL TUP PG PGE SCR SFT SOT RFT ROT SIGT B B9 D nEm BND : ℕ}
/-- **PA** from the contract. -/
theorem sr2lkrtaTc_pa (C : Sr2lkrtaTcC lim csr π F g sigOf nb Wb POOL TUP PG PGE SCR SFT SOT RFT ROT
    SIGT B B9 D nEm BND) {P : Program} {x : Sr2lkrtaIx} {d : ℕ} (hx : Sr2lkrtaIxAt P x)
    (hd : d + 3 < lim.depth) {N SLOTS PH : ℕ} :
    Meets lim P x.pa d [(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ),
      ((2 ^ w : ℕ) : ℤ), (csr.T_TAB : ℤ), (csr.E_OFF : ℤ), (csr.E_I : ℤ), (csr.E_D : ℤ),
      (csr.L_OFF : ℤ), (csr.L_VAL : ℤ), (nP : ℤ), (POOL : ℤ), (SLOTS : ℤ), ((0 : ℕ) : ℤ), (PH : ℤ),
      (TUP : ℤ), (PG : ℤ), (Wb : ℤ), (SCR : ℤ)] μ (sr2lkrtaPAT B g.nK numJ nP)
      (fun r μ' => r = 0 ∧ ∃ W, Sr2lkrtaTcPA lim μ μ' g numR nP numJ POOL nb SFT SOT SIGT TUP PG SCR W) := by
  obtain ⟨SFT', SOT', RFT', ROT', SIGT', g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, hsf, hso, hsg⟩ :=
    C.hPL.at
  have e5 : SFT = SFT' := by have := C.h5; rw [g5] at this; exact_mod_cast this.symm
  have e6 : SOT = SOT' := by have := C.h6; rw [g6] at this; exact_mod_cast this.symm
  have e9 : SIGT = SIGT' := by have := C.h9; rw [g9] at this; exact_mod_cast this.symm
  subst e5 e6 e9
  obtain ⟨hT1, hT2, -, -, hT5⟩ := C.hTB
  obtain ⟨hP1, hP2, hP3⟩ := C.hPGS
  have hNB := C.nb0
  have hSpace := C.hsp
  have hEB := C.hEB
  have hEBge : TUP + 1 + 16 * g.trips.length + 1 + 2 ≤ sr2lkreEB inst π g nb
      (TUP + 1 + 16 * g.trips.length + 1) := by unfold sr2lkreEB; omega
  have hnb : 1 ≤ 2 ^ g.nK * 2 ^ g.nK := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hnb1 : nb ≤ 2 ^ g.nK * 2 ^ g.nK * nb := Nat.le_mul_of_pos_left _ hnb
  have hspw := C.hsw
  have hPGE := C.hPGE
  have h11 := C.h11
  have hTUPs := C.hTUPs
  have hSs : SCR ≤ lim.space := by omega
  have hP1' : SFT ≤ lim.space := by omega
  have hP2' : SOT ≤ lim.space := by omega
  have hP3' : SIGT ≤ lim.space := by omega
  have hP4' : nb ≤ lim.space := by omega
  have hP5' : POOL ≤ lim.space := by
    have := C.hPT; have := C.hTUPs; omega
  refine (sr2lkrtaS_pa_meets_done (lim := lim) (d := d) hx (μ := μ) (g := g) (D := D) (B := B)
    (N := N) (numR := numR) (numI := numI) (numJ := numJ) (tw := 2 ^ w) (ttab := csr.T_TAB)
    (eoff := csr.E_OFF) (ei := csr.E_I) (ed := csr.E_D) (loff := csr.L_OFF) (lval := csr.L_VAL)
    (nP := nP) (pool := POOL) (slots := SLOTS) (fr := 0) (ph := PH) (TUP := TUP) (PG := PG) (Wb := Wb)
    (SCR := SCR) (SFT := SFT) (SOT := SOT) (SIGT := SIGT) (nb := nb) hd C.hok g0 g1 g2 g3 g4 g5 g6 g9 g10
    ⟨hP1', hP2', hP3', hP4', hP5'⟩ ?_ ?_ (by omega) C.nP1 ?_ ?_ ?_ C.hD.1 (by omega)
    (by have : ((TUP + 1 + 16 * g.trips.length + 1 : ℕ) : ℤ) ≤ lim.space := by omega
        push_cast at this ⊢; omega) hNB.nt).mono le_rfl fun r μ' h => by obtain ⟨h0, W, hW⟩ := h; exact ⟨h0, W, hW⟩
  · intro l hl s hs
    obtain ⟨a, -⟩ := hsf l hl s hs
    have : l * g.NF + s < 2 ^ g.nK * g.NF := by
      have := Nat.mul_le_mul_right g.NF (show l + 1 ≤ 2 ^ g.nK from hl)
      rw [Nat.add_mul] at this; omega
    exact ⟨a, by omega, by omega⟩
  · intro l hl s hs
    obtain ⟨a, -⟩ := hso l hl s hs
    have : l * g.NO + s < 2 ^ g.nK * g.NO := by
      have := Nat.mul_le_mul_right g.NO (show l + 1 ≤ 2 ^ g.nK from hl)
      rw [Nat.add_mul] at this; omega
    exact ⟨a, by omega, by omega⟩
  · exact hNB.b
  · exact ⟨hNB.sm.1, hNB.sm.2.1, hNB.sm.2.2⟩
  · exact hNB.w
end
end APSPResearch.Modular.SharedRows

end
end

section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light Finset
variable {numR numI numJ w nP : ℕ}
section
variable {lim : Limits} {inst : SrListInst numR numI numJ w} {μ μ1 μ2 : ℕ → ℤ}
  {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
  {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ} {W : Sr2lkrtaW}
  {nb Wb POOL TUP PG PGE SCR SFT SOT RFT ROT SIGT B B9 D nEm BND : ℕ}
/-- **PB** from the contract, PA and the writer frame. -/
theorem sr2lkrtaTf_pb (C : Sr2lkrtaTcC lim csr π F g sigOf nb Wb POOL TUP PG PGE SCR SFT SOT RFT ROT
    SIGT B B9 D nEm BND) {P : Program} {x : Sr2lkrtaIx} {d : ℕ} (hx : Sr2lkrtaIxAt P x)
    (hd : d + 3 < lim.depth)
    (hpa : Sr2lkrtaTcPA lim μ μ1 g numR nP numJ POOL nb SFT SOT SIGT TUP PG SCR W)
    {μ2 : ℕ → ℤ} {nE : ℕ} (hnE : nE ≤ nEm)
    (hag : ∀ z, sr2lkreEB inst π g nb W.edg ≤ z → z < W.ps + W.nt + 1 → z ≠ SCR + 5 → μ2 z = μ1 z) :
    Meets lim P x.pb d [((SCR + 6 : ℕ) : ℤ), ((W.ps + W.nt + 1 + nE + nE + 7 : ℕ) : ℤ)] μ2
      (sr2lkrtaPBT B W.nt) fun r μ' =>
      r = 0 ∧ Sr2lkrtaBase lim μ' g W (SCR + 6) PG (W.ps + W.nt + 1 + nE + nE + 7) ∧
        Sr2lkrtaTabsB μ' g W ∧
        ∀ z < W.ps + W.nt + 1 + nE + nE + 7, (z < W.lt ∨ W.ps + W.nt + 1 ≤ z) → μ' z = μ2 z := by
  have hER := sr2lkrtaTd_er hpa
  obtain ⟨h1, h2, h3, h4⟩ := sr2lkrtaTd_lt hpa
  obtain ⟨hsft, hsot, hnr, hnp, hnj, hpaW, hnbW, hsigt, hsl, hinv, hv0, hj0, hs0, hedg, htoff, hB, hT,
    -, -, -⟩ := hpa
  have hnt : W.nt = g.trips.length := hB.nt
  have hEB := C.hEB
  have hPGE := C.hPGE
  have h11 := C.h11
  have hsp := C.hsp
  have hTB := C.hTB
  have hEBge : TUP + 1 + 16 * g.trips.length + 1 + 2 ≤ sr2lkreEB inst π g nb
      (TUP + 1 + 16 * g.trips.length + 1) := by unfold sr2lkreEB; omega
  have hedg' : W.edg = TUP + 1 + 16 * g.trips.length + 1 := by rw [hedg, hnt]
  rw [hedg'] at hag
  have hNB : Sr2lkrtaNB lim g W B := C.hNBf W hnr hnp hsl hnbW hnt hsft hsot hnj
  have hEL : nE ≤ nEm := hnE
  have hnpr := hB.npr
  obtain ⟨ad1, ad2, ad3, ad4, ad5, ad6, ad7⟩ := hB.ad
  have hI2 : Sr2lkrtaBase lim μ2 g W (SCR + 6) PG (W.ps + W.nt + 1) := by
    refine sr2lkrtaTf_base (μ := μ1) hB (fun z hz1 hz2 hz3 => ?_) (a := SCR + 5) (by omega) ?_ ?_
    · exact hag z (by omega) (by obtain ⟨-, x, -⟩ := hB.pg; omega) hz3
    · rw [hsft]; omega
    · rw [hsot]; omega
  have hz : ∀ c ≤ 2 ^ g.nK * 2 ^ g.nK, μ2 (W.toff + c) = (sr2lake3Off (sr2lkrtaBf g) c : ℤ) := by
    intro c hc
    rw [hag _ (by omega) (by omega) (by omega)]
    exact hT c hc
  exact sr2lkrtaS_pb_meets_done hx hd (hI2.mono_pb (by omega)) ⟨hv0, hj0, hs0⟩ hz hNB C.hD.2.1 (by omega)
end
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
open Light Finset
variable {numR numI numJ w nP : ℕ}
section
variable {lim : Limits} {inst : SrListInst numR numI numJ w} {μ μ1 : ℕ → ℤ}
  {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
  {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ} {W : Sr2lkrtaW}
  {nb Wb POOL TUP PG PGE SCR SFT SOT RFT ROT SIGT B B9 D nEm BND : ℕ}
/-- **PC** from the contract, PA, and the memory after PB. -/
theorem sr2lkrtaTg_pc (C : Sr2lkrtaTcC lim csr π F g sigOf nb Wb POOL TUP PG PGE SCR SFT SOT RFT ROT
    SIGT B B9 D nEm BND) {P : Program} {x : Sr2lkrtaIx} {d : ℕ} (hx : Sr2lkrtaIxAt P x)
    (hd : d + 3 < lim.depth)
    (hpa : Sr2lkrtaTcPA lim μ μ1 g numR nP numJ POOL nb SFT SOT SIGT TUP PG SCR W)
    {μ3 : ℕ → ℤ} {nE TT : ℕ} (hnE : nE ≤ nEm) (hTT : TUP + 1 + 16 * W.nt ≤ TT)
    (hbn : TT + 8 * W.nt + sr2lake3Off (sr2lkrtaCR g W) W.nt + sr2lake3Off (sr2lkrtaCJ g W) W.nt +
      W.nt * W.nb + 9 * nE ≤ PG)
    (hI : Sr2lkrtaBase lim μ3 g W (SCR + 6) PG (W.ps + W.nt + 1 + nE + nE + 7))
    (hT : Sr2lkrtaTabsB μ3 g W)
    (hlow3 : ∀ z, (z < TUP ∨ PG ≤ z) → z < SCR → μ3 z = μ z) :
    Meets lim P x.pc d [((SCR + 6 : ℕ) : ℤ), ((W.ps + W.nt + 1 + nE + nE + 7 : ℕ) : ℤ), (TT : ℤ)] μ3
      (sr2lkrtaPCT B W.nt (sr2lake3Off (sr2lkrtaCR g W) W.nt) (sr2lake3Off (sr2lkrtaCJ g W) W.nt)
        W.nb (W.sl * W.np) W.nj) fun r μ' =>
      r = 0 ∧ Sr2lkrtaBase lim μ' g (sr2lkrtaSetW g W TT) (SCR + 6) PG
        (W.ps + W.nt + 1 + nE + nE + 7) ∧ Sr2lkrtaTabsB μ' g W ∧
      (∀ τ < W.nt, μ' (TT + 8 * τ) = 0 ∧ μ' (TT + 8 * τ + 1) = (sr2lkrtaCR g W τ : ℤ) ∧
        μ' (TT + 8 * τ + 2) = (sr2lkrtaCJ g W τ : ℤ) ∧
        μ' (TT + 8 * τ + 3) = (((sr2lkrtaSetW g W TT).vofa + sr2lake3Off (sr2lkrtaCR g W) τ : ℕ) : ℤ) ∧
        μ' (TT + 8 * τ + 4) = (((sr2lkrtaSetW g W TT).jofa + sr2lake3Off (sr2lkrtaCJ g W) τ : ℕ) : ℤ) ∧
        μ' (TT + 8 * τ + 5) = (((sr2lkrtaSetW g W TT).siga + W.nb * τ : ℕ) : ℤ) ∧
        μ' (TT + 8 * τ + 6) = (W.nb : ℤ) ∧
        μ' (TT + 8 * τ + 7) = (sr2lake3Off (sr2lkrtaCRJ g W) τ : ℤ)) ∧
      (∀ τ < W.nt, ∀ ρ < sr2lkrtaCR g W τ,
        μ' ((sr2lkrtaSetW g W TT).vofa + sr2lake3Off (sr2lkrtaCR g W) τ + ρ) =
        (sr2lkrtaVofV g W.nr (sr2lvlTrip g) τ ρ : ℤ)) ∧
      (∀ s < W.sl, ∀ a < W.np, μ' (W.inv + (s * W.np + a)) = (sr2lake3InvM π numJ s a : ℤ)) ∧
      (∀ τ < W.nt, ∀ j < sr2lkrtaCJ g W τ,
        μ' ((sr2lkrtaSetW g W TT).jofa + sr2lake3Off (sr2lkrtaCJ g W) τ + j) =
        (sr2lkrtaJofV g π W.sl (sr2lvlTrip g) τ j : ℤ)) ∧
      (∀ τ < W.nt, ∀ r < W.nb, μ' ((sr2lkrtaSetW g W TT).siga + W.nb * τ + r) =
        ((sigOf (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1).getD r 0 : ℤ)) ∧
      ∀ z < W.ps + W.nt + 1 + nE + nE + 7, (z < W.inv ∨ W.inv + W.sl * W.np ≤ z) →
        (z < TT ∨ (sr2lkrtaSetW g W TT).siga + W.nt * W.nb ≤ z) →
        (z < SCR + 6 + 24 ∨ SCR + 6 + 27 ≤ z) → μ' z = μ3 z := by
  have hER := sr2lkrtaTd_er hpa
  obtain ⟨h1, h2, h3, h4⟩ := sr2lkrtaTd_lt hpa
  obtain ⟨hsft, hsot, hnr, hnp, hnj, hpaW, hnbW, hsigt, hsl, hinv, hv0, hj0, hs0, hedg, htoff, hB, hT',
    -, -, -⟩ := hpa
  have hnt : W.nt = g.trips.length := hB.nt
  have hNB : Sr2lkrtaNB lim g W B := C.hNBf W hnr hnp hsl hnbW hnt hsft hsot hnj
  have hEB := C.hEB
  have hPGE := C.hPGE
  have h11 := C.h11
  have hsp := C.hsp
  have hPT := C.hPT
  have hEBge : TUP + 1 + 16 * g.trips.length + 1 + 2 ≤ sr2lkreEB inst π g nb
      (TUP + 1 + 16 * g.trips.length + 1) := by unfold sr2lkreEB; omega
  have hsg := sr2lkrtaTg_sig C
  have hsigw := C.hsigw
  have hbn' := hbn
  rw [hnbW] at hbn'
  have hsite : (sr2lkrtaSetW g W TT).siga = TT + 8 * W.nt + sr2lake3Off (sr2lkrtaCR g W) W.nt +
      sr2lake3Off (sr2lkrtaCJ g W) W.nt := rfl
  refine sr2lkrtaS_pc_meets_done (hx := hx) (W' := sr2lkrtaSetW g W TT) (D := D) (B := B) (TT := TT) π sigOf hd hI
    ⟨hv0, hj0, hs0⟩ rfl hT hNB hnj hnp hsl C.nP1 (Or.inr (by rw [hsite]; omega))
    (by rw [hsite]; omega) ?_ ?_ C.hD.2.2.1 (by omega)
  · intro l₁ hl₁ l₂ hl₂ r hr
    rw [hnbW] at hr
    rw [hsigt, hnbW]
    obtain ⟨hv, hPl, hlt⟩ := hsg l₁ hl₁ l₂ hl₂ r hr
    refine ⟨by rw [hlow3 _ (Or.inr hPl) hlt]; exact hv, by omega, Or.inl (by omega),
      Or.inr (by rw [hsite]; omega), hsigw l₁ hl₁ l₂ hl₂ r hr⟩
  · intro j hj
    have hj' := C.hpool ⟨j, hj⟩
    rw [hpaW]
    refine ⟨?_, by omega, Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
    rw [hlow3 _ (Or.inl (by omega)) (by omega)]
    exact hj'
end
end APSPResearch.Modular.SharedRows

end
end

section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light Finset
variable {numR numI numJ w nP : ℕ}
set_option maxHeartbeats 16000000 in
/-- **The prep meets** (`Sr2lake3sPost`). `lab = sr2lvlLab g sigOf π ⟨0,_⟩ ⟨0,_⟩`. -/
theorem sr2lkrta_prep_meets {lim : Limits} {P : Program} {d ip : ℕ} (x : Sr2lkrtaIx)
    (hx : Sr2lkrtaIxAt P x) (hea : Sr2lkrtaEaAt P x.ea)
    (hprep : P[ip]? = some (sr2lkrtaPrepBody x))
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP} {g : Sr2lvgPar}
    {sigOf : ℕ → ℕ → List ℕ} (hR : 0 < numR) (hJ : 0 < numJ)
    {nb Wb N POOL SLOTS PH TUP PG PGE SCR SFT SOT RFT ROT SIGT : ℕ}
    (hd : d + 10 < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hb : ∀ a, sr2stIn csr a → a < TUP) (hlr : Sr2lkrtLR csr)
    (hTUPs : TUP + 2 ^ (w + 1) ≤ lim.space)
    (hpool : ∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ)) (hPT : POOL + numJ ≤ TUP)
    (hcls : ∀ (x : Fin numR) (a : Fin nP), (F.cls (x, a)).val = x.val * nP + a.val)
    (hF : (sr2lkrlEdgeList inst π g).toFinset = sr2lcEdges inst π F)
    (hlab : Sr2lvtLabOK inst π F (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩))
    (hPL : Sr2lkrlParLoc μ PG PGE g sigOf nb)
    (h5 : μ (PG + 5) = SFT) (h6 : μ (PG + 6) = SOT) (h7 : μ (PG + 7) = RFT)
    (h8 : μ (PG + 8) = ROT) (h9 : μ (PG + 9) = SIGT) (h11 : PG + 11 ≤ PGE)
    (hTB : SFT + 2 ^ g.nK * g.NF ≤ PGE ∧ SOT + 2 ^ g.nK * g.NO ≤ PGE ∧
      RFT + 2 ^ g.nK * g.NF ≤ PGE ∧ ROT + 2 ^ g.nK * g.NO ≤ PGE ∧
      SIGT + 2 ^ g.nK * 2 ^ g.nK * nb ≤ PGE)
    (hPGS : PG ≤ SFT ∧ PG ≤ SOT ∧ PG ≤ SIGT) (hPGE : PGE ≤ SCR)
    (hok : g.OK) (hwb : g.nK + g.NF + g.NO ≤ Wb) (hnR : numR ≤ 2 ^ Wb) (hnP : nP ≤ 2 ^ Wb)
    (hword : (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) + (lim.space : ℤ) ≤ lim.word)
    (hEB : sr2lkreEB inst π g nb (TUP + 1 + 16 * g.trips.length + 1) ≤ PG)
    {B B9 D nEm mM BND TC Tp : ℕ}
    (hEL : (sr2lkrlEdgeList inst π g).length ≤ nEm)
    (hQm : ∀ lst : List (Sr2lcEdge numR numJ nP), lst.length ≤ nEm → (sr2lkrtQ csr lst).length ≤ mM)
    (hNBf : ∀ W : Sr2lkrtaW, W.nr = numR → W.np = nP → W.sl = sr2lvgSL numJ nP → W.nb = nb →
      W.nt = g.trips.length → W.sft = SFT → W.sot = SOT → W.nj = numJ → Sr2lkrtaNB lim g W B)
    (hB9 : numR ≤ B9 ∧ numJ ≤ B9 ∧ nP ≤ B9 ∧ g.trips.length ≤ B9 ∧ numR * nP ≤ B9)
    (hw9 : ((lim.space + 16 * (B9 + nEm * 9 + 20) : ℕ) : ℤ) ≤ lim.word)
    (hSBs : sr2lake3Off (fun τ => g.nRowP numR (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1 *
      (sr2lvgSL numJ nP * g.nNmP nP (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1)) g.trips.length ≤
        lim.space)
    (hD : sr2lkrtaDDA ≤ D ∧ sr2lkrtaDDB ≤ D ∧ sr2lkrtaDDC ≤ D ∧
      3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaErB) ≤ D ∧
      3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaEnB) ≤ D ∧
      3 + sr2lnkrexDep sr2lake3E9E ≤ D)
    (hsp : SCR + 64 + sr2lvgSL numJ nP * nP + 2 ^ g.nK * 2 ^ g.nK + 8 * g.trips.length +
      2 * nEm + sr2lkreCellsW g nb Wb + D ≤ lim.space)
    (hTp : ∀ nE ≤ nEm, sr2lkrtaPAT B g.nK numJ nP + sr2lkreaT g nb Wb numR numJ +
      sr2lkrtaPBT B g.trips.length +
      sr2lkrtaPCT B g.trips.length (sr2lake3Off (fun τ => g.nRowP numR (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1) g.trips.length)
        (sr2lake3Off (fun τ => sr2lvgSL numJ nP * g.nNmP nP (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1) g.trips.length)
        nb (sr2lvgSL numJ nP * nP) numJ + sr2lkrtaPDT B nE + 1000 ≤ Tp)
    (hBND : ∀ nE ≤ nEm, ∀ m ≤ mM, ∀ END ≤ sr2lkreEB inst π g nb (TUP + 1 + 16 * g.trips.length + 1),
      END + 8 * g.trips.length +
        sr2lake3Off (fun τ => g.nRowP numR (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1) g.trips.length +
        sr2lake3Off (fun τ => sr2lvgSL numJ nP * g.nNmP nP (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1) g.trips.length +
        g.trips.length * nb + 9 * nE +
        sr2lkrtaCE m nP numI (sr2lvtCapA (Sr2lcRd.ofCsr csr) numR) g.trips.length
          (fun τ => g.nRowP numR (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1)
          (fun τ => sr2lvgSL numJ nP * g.nNmP nP (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1) ≤ BND)
    (hBNDs : BND ≤ lim.space) (hBNDPG : BND ≤ PG)
    (hsigw : ∀ l₁ < 2 ^ g.nK, ∀ l₂ < 2 ^ g.nK, ∀ r < nb, ((sigOf l₁ l₂).getD r 0 : ℤ) ≤ lim.word)
    (hTC : ∀ nE ≤ nEm, ∀ m ≤ mM,
      sr2lkrtaCT nE m nP numI (sr2lvtCapA (Sr2lcRd.ofCsr csr) numR) g.trips.length
          (fun τ => g.nRowP numR (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1)
          (fun τ => sr2lvgSL numJ nP * g.nNmP nP (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1) ≤ TC) :
    Meets lim P ip d (sr2lake3sArgs csr N nP POOL SLOTS 0 PH TUP [PG, Wb] SCR) μ Tp
      (fun _ μ' => Sr2lake3sPost lim csr π F (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) μ' TUP (SCR + 0)
        BND TC) := by
  have C : Sr2lkrtaTcC lim csr π F g sigOf nb Wb POOL TUP PG PGE SCR SFT SOT RFT ROT SIGT B B9 D nEm BND :=
    ⟨hR, hJ, hsw, hb, hlr, hTUPs, hpool, hPT, hcls, hF, hlab, hPL, h5, h6, h7, h8, h9, h11, hTB, hPGS,
      hPGE, hok, hwb, hEB, hEL, hNBf, hB9, hw9, hSBs, hD, hsp, hBNDPG, hsigw, hnR, hnP, hword⟩
  have hT0 := hTp 0 (Nat.zero_le _)
  have hAeq : sr2lake3sArgs csr N nP POOL SLOTS 0 PH TUP [PG, Wb] SCR = [(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ),
      ((2 ^ w : ℕ) : ℤ), (csr.T_TAB : ℤ), (csr.E_OFF : ℤ), (csr.E_I : ℤ), (csr.E_D : ℤ), (csr.L_OFF : ℤ),
      (csr.L_VAL : ℤ), (nP : ℤ), (POOL : ℤ), (SLOTS : ℤ), ((0 : ℕ) : ℤ), (PH : ℤ), (TUP : ℤ), (PG : ℤ), (Wb : ℤ), (SCR : ℤ)] := by
    simp [sr2lake3sArgs, sr2lcArgs, sr2stCsrArgs]
  refine Meets.of_body hprep ?_
  unfold sr2lkrtaPrepBody
  rw [hAeq]
  light_head
  refine Ends.callToThen (sr2lkrtaTc_pa C hx (d := d + 1) (N := N) (SLOTS := SLOTS) (PH := PH) (by omega)) ?_ ?_ ?_ ?_
  rotate_left
  · constructor
    · intro e he
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 he; trivial
    · rfl
  · omega
  · rw [sr2lake3s_cost_range]; omega
  rintro r μ1 ⟨hr0, W, hpa⟩
  subst hr0
  have hlowA : ∀ a, a < SCR → μ1 a = μ a := fun a ha => sr2lkrtaTd_low hpa ha
  have hER := sr2lkrtaTd_er hpa
  obtain ⟨hl1, hl2, hl3, hl4⟩ := sr2lkrtaTd_lt hpa
  have hpa' := hpa
  obtain ⟨hsft, hsot, hnr, hnp, hnj, hpaW, hnbW, hsigt, hsl, hinv, hv0, hj0, hs0, hedg, htoff, hBase,
    htab, hS1, hS2, hfr⟩ := hpa'
  have hnt : W.nt = g.trips.length := hBase.nt
  have hm : ∀ s < 28, μ1 (SCR + 6 + s) = (W.hv s : ℤ) := hBase.hd
  have hm20 : μ1 ((SCR : ℤ) + 26).toNat = (W.edg : ℤ) := by
    have := hm 20 (by norm_num)
    rw [show ((SCR : ℤ) + 26).toNat = SCR + 6 + 20 by omega]; exact this
  have hm1 : μ1 ((SCR : ℤ) + 1).toNat = ((TUP + 1 + 16 * W.nt : ℕ) : ℤ) := by
    rw [show ((SCR : ℤ) + 1).toNat = SCR + 1 by omega]; exact hS1
  have hm2 : μ1 ((SCR : ℤ) + 2).toNat = ((W.ps + W.nt + 1 : ℕ) : ℤ) := by
    rw [show ((SCR : ℤ) + 2).toNat = SCR + 2 by omega]; exact hS2
  have hSs : SCR + 64 < lim.space := by omega
  light_set (W.edg : ℤ) using hm20, sr2lake3s_cost_range
  light_set ((TUP + 1 + 16 * W.nt : ℕ) : ℤ) using hm1, sr2lake3s_cost_range
  light_set ((W.ps + W.nt + 1 : ℕ) : ℤ) using hm2, sr2lake3s_cost_range
  light_call (sr2lkrtaTd_ea C hea (d := d + 1) (by omega) hpa) using sr2lake3s_cost_range with r μ2 hpost
  obtain ⟨CLS, END, hres, hO, hc1, hc2, hc3, hloc, hfr2⟩ := hpost
  subst hres
  obtain ⟨lst, hnd, hset, hEnd, hcnt, hcell⟩ := sr2lkrtaTe_edges hloc
  have hnEm : lst.length ≤ nEm := by
    have h1 : lst.toFinset.card ≤ (sr2lkrlEdgeList inst π g).toFinset.card := by
      rw [hset, ← hF]
    have h2 : lst.length = lst.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    have h3 := List.toFinset_card_le (sr2lkrlEdgeList inst π g)
    omega
  have hEDGv : μ2 W.edg = (lst.length : ℤ) := hcnt
  have hEDGv' : μ2 (W.edg : ℤ).toNat = (lst.length : ℤ) := by simpa using hcnt
  have hTW : sr2lkrtaPAT B g.nK numJ nP + sr2lkreaT g nb Wb numR numJ + sr2lkrtaPBT B W.nt +
      sr2lkrtaPCT B W.nt (sr2lake3Off (sr2lkrtaCR g W) W.nt) (sr2lake3Off (sr2lkrtaCJ g W) W.nt)
        W.nb (W.sl * W.np) W.nj + sr2lkrtaPDT B lst.length + 1000 ≤ Tp := by
    have e := hTp lst.length hnEm
    rw [hnt, sr2lkrtaTg_offcr hnr, sr2lkrtaTg_offcj hnp hsl, hsl, hnp, hnbW, hnj]
    exact e
  have hEBge : TUP + 1 + 16 * g.trips.length + 1 + 2 ≤ sr2lkreEB inst π g nb
      (TUP + 1 + 16 * g.trips.length + 1) := by unfold sr2lkreEB; omega
  have hedg' : W.edg = TUP + 1 + 16 * g.trips.length + 1 := by rw [hedg, hnt]
  have hPBsp : W.ps + W.nt + 1 + lst.length + lst.length + 7 ≤ lim.space := by omega
  have hEDGsp : W.edg < lim.space := by omega
  have h7w : (7 : ℤ) ≤ lim.word := by
    have : (7 : ℤ) ≤ lim.space := by exact_mod_cast (show 7 ≤ lim.space by omega)
    omega
  have hPBw : ((W.ps + W.nt + 1 + lst.length + lst.length + 7 : ℕ) : ℤ) ≤ lim.word := by
    have : ((W.ps + W.nt + 1 + lst.length + lst.length + 7 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hPBsp
    omega
  light_set ((W.ps + W.nt + 1 + lst.length + lst.length + 7 : ℕ) : ℤ) using hEDGv, hEDGv', sr2lake3s_cost_range
  light_set ((SCR + 6 : ℕ) : ℤ) using sr2lake3s_cost_range
  light_store (SCR + 5) (END : ℤ) using sr2lake3s_cost_range
  have hagPB : ∀ z, sr2lkreEB inst π g nb W.edg ≤ z → z < W.ps + W.nt + 1 → z ≠ SCR + 5 →
      (Function.update μ2 (SCR + 5) (END : ℤ)) z = μ1 z := fun z h1 h2 h3 => by
    rw [Function.update_of_ne h3]
    exact hfr2 z (Or.inr (Or.inl ⟨h1, h2⟩)) (by omega)
  light_call (sr2lkrtaTf_pb C hx (d := d + 1) (by omega) hpa hnEm hagPB) using sr2lake3s_cost_range
    with r3 μ3 hpb
  obtain ⟨hr3, hBase3, hTab3, hfr3⟩ := hpb
  subst hr3
  have hTTle : TUP + 1 + 16 * W.nt ≤ END := by omega
  have hbn : END + 8 * W.nt + sr2lake3Off (sr2lkrtaCR g W) W.nt + sr2lake3Off (sr2lkrtaCJ g W) W.nt +
      W.nt * W.nb + 9 * lst.length ≤ PG := by
    have := hBND lst.length hnEm 0 (Nat.zero_le _) END (by rw [← hedg']; exact hc3)
    rw [hnt, hnbW, sr2lkrtaTg_offcr hnr, sr2lkrtaTg_offcj hnp hsl]
    omega
  have hEBW : sr2lkreEB inst π g nb W.edg ≤ PG := by rw [hedg']; exact hEB
  have hEBgeW : W.edg + 2 ≤ sr2lkreEB inst π g nb W.edg := by unfold sr2lkreEB; omega
  have hOUTC : TUP + 1 + 16 * W.nt < PG := by omega
  have hlow3 : ∀ z, (z < TUP ∨ PG ≤ z) → z < SCR → μ3 z = μ z := fun z hz hzS => by
    have hzl : z < W.lt := by omega
    have hzP : z < W.ps + W.nt + 1 + lst.length + lst.length + 7 := by omega
    rw [hfr3 z hzP (Or.inl hzl), Function.update_of_ne (by omega)]
    rw [hfr2 z (by rcases hz with hz | hz
                   · exact Or.inl (by omega)
                   · exact Or.inr (Or.inl ⟨by omega, by omega⟩)) (by omega), hlowA z hzS]
  light_call (sr2lkrtaTg_pc C hx (d := d + 1) (by omega) hpa hnEm hTTle hbn hBase3 hTab3 hlow3)
    using sr2lake3s_cost_range with r4 μ4 hpc
  obtain ⟨hr4, hBase4, hTab4, htt, hvf, hinvt, hjf, hsg, hfr4⟩ := hpc
  subst hr4
  have hetup : sr2lkreaEt g sigOf π = (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩).etup := by
    funext x; simp only [sr2lkreaEt, dif_pos (And.intro hR hJ)]
  rw [hetup] at hcell
  have hed5 := sr2lkrtaTe_ed5 hcell
  -- memory below the label tables is untouched by PB, PC
  have hlow4 : ∀ z, z < END → (z < TUP ∨ PG ≤ z ∨ (W.edg ≤ z)) → z < SCR → μ4 z = μ2 z := fun z hz hz2 hzS => by
    have hzP : z < W.ps + W.nt + 1 + lst.length + lst.length + 7 := by omega
    rw [hfr4 z hzP (Or.inl (by omega)) (Or.inl hz) (Or.inl (by omega)), hfr3 z hzP (Or.inl (by omega)),
      Function.update_of_ne (by omega)]
  have hlowT : ∀ z, z < TUP → μ4 z = μ z := fun z hz => by
    rw [hlow4 z (by omega) (Or.inl hz) (by omega), hfr2 z (Or.inl (by omega)) (by omega),
      hlowA z (by omega)]
  have hcnt4 : μ4 W.edg = (lst.length : ℤ) := by
    rw [hlow4 W.edg (by omega) (Or.inr (Or.inr le_rfl)) (by omega), hcnt]
  have hedg4 : ∀ q < lst.length, ∀ t < 5, μ4 (W.edg + 1 + 5 * q + t) =
      (sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q t : ℤ) := fun q hq t ht => by
    rw [hlow4 _ (by omega) (Or.inr (Or.inr (by omega))) (by omega)]; exact hed5 q hq t ht
  have hpool4 : ∀ j (hj : j < numJ), μ4 (W.pa + j) = ((π ⟨j, hj⟩).val : ℤ) := fun j hj => by
    rw [hpaW, hlowT _ (by omega)]; exact hpool ⟨j, hj⟩
  have hsig' : (sr2lkrtaSetW g W END).siga = END + 8 * W.nt + sr2lake3Off (sr2lkrtaCR g W) W.nt +
      sr2lake3Off (sr2lkrtaCJ g W) W.nt := rfl
  have hEp := sr2lkrtaTi_epin C (W := sr2lkrtaSetW g W END) (μ4 := μ4) (lst := lst)
    (nE := lst.length) rfl hnEm hnr hnp hsl hnbW hsft hsot hnj hpaW hinv htoff hset hBase4 hTab4
    hedg4 hpool4 (by rw [hsig']; show END + 8 * W.nt + _ + _ + W.nt * W.nb + 9 * lst.length ≤ PG; omega)
    (by rw [hsig']; show W.edg + 1 + 5 * lst.length ≤ _; omega) (by rw [hsig']; show W.pa + numJ ≤ _; omega)
  have hNB' : Sr2lkrtaNB lim g (sr2lkrtaSetW g W END) B := C.hNBf _ hnr hnp hsl hnbW hnt hsft hsot hnj
  have hH : SCR + 6 + 28 ≤ (sr2lkrtaSetW g W END).ps + (sr2lkrtaSetW g W END).nt + 1 := by
    show SCR + 6 + 28 ≤ W.ps + W.nt + 1; omega
  light_call (sr2lkrtaS_pd_meets_done hx (d := d + 1) (PG := PG) (by omega) (show Sr2lkrtaTabsB μ4 g (sr2lkrtaSetW g W END) from hTab4)
    hNB' (show μ4 (sr2lkrtaSetW g W END).edg = ((lst.length : ℕ) : ℤ) from hcnt4)
    (by rw [hsig']; show W.edg < END + 8 * W.nt + _ + _ + W.nt * W.nb; omega) hH hEp (RB := SCR) (by omega)
    (Or.inr (by rw [hsig']; show END + 8 * W.nt + _ + _ + W.nt * W.nb + lst.length * 9 ≤ SCR; omega)))
    using sr2lake3s_cost_range, sr2lkrtaSetW with r5 μ5 hpd
  obtain ⟨hr5, hE9, hR0, hR1, hR2, hR3, hR4, hfr5⟩ := hpd
  subst hr5
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsl2⟩ := hPL.at
  have hsl2' : ∀ l₁ < 2 ^ g.nK, ∀ l₂ < 2 ^ g.nK, (sigOf l₁ l₂).length = nb :=
    fun l₁ h₁ l₂ h₂ => (hsl2 l₁ h₁ l₂ h₂).1
  have hQ : (sr2lkrtQ csr lst).length ≤ mM := hQm lst hnEm
  have hlabn : (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩).nT = W.nt := by rw [hnt]; rfl
  have hREC : (sr2lkrtaSetW g W END).siga + (sr2lkrtaSetW g W END).nt * (sr2lkrtaSetW g W END).nb +
      9 * lst.length = END + 8 * W.nt + sr2lake3Off (sr2lkrtaCR g W) W.nt +
        sr2lake3Off (sr2lkrtaCJ g W) W.nt + W.nt * W.nb + 9 * lst.length := rfl
  have hnEq : (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩).cR = fun τ => g.nRowP numR (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1 := rfl
  have hnEq2 : (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩).cJ = fun τ => sr2lvgSL numJ nP * g.nNmP nP (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1 := rfl
  have hTE : sr2lkrtTEnd csr (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst
      ((sr2lkrtaSetW g W END).siga + W.nt * W.nb + 9 * lst.length) ≤ BND := by
    have h1 := sr2lkrta_tEnd_le csr (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst
      ((sr2lkrtaSetW g W END).siga + W.nt * W.nb + 9 * lst.length)
    have h2 := hBND lst.length hnEm _ hQ END (by rw [← hedg']; exact hc3)
    rw [hlabn, hnEq, hnEq2] at h1
    rw [hnt] at h1
    have : (sr2lkrtaSetW g W END).siga = END + 8 * W.nt + sr2lake3Off (sr2lkrtaCR g W) W.nt +
      sr2lake3Off (sr2lkrtaCJ g W) W.nt := rfl
    rw [this, sr2lkrtaTg_offcr hnr, sr2lkrtaTg_offcj hnp hsl, hnt, hnbW] at h1 ⊢
    omega
  have hTC' : sr2lkrtCoreT csr (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst ≤ TC := by
    have h1 := sr2lkrta_coreT_le csr (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst
    have h2 := hTC lst.length hnEm _ hQ
    rw [hlabn, hnEq, hnEq2, hnt] at h1
    exact h1.trans h2
  have hlt : ∀ x ∈ lst, (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩).etup x <
      (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩).nT :=
    fun x hx => (hlab x (by rw [← hset]; simpa using hx)).1
  have hSBe : sr2lake3Off (sr2lkrtaCRJ g (sr2lkrtaSetW g W END)) =
      sr2lkrtSB (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) := funext fun τ =>
    sr2lkrtaT_sb g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩ (sr2lkrtaSetW g W END) hnr hnp hsl τ
  have hCJe : sr2lkrtaCJ g (sr2lkrtaSetW g W END) = (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩).cJ :=
    funext fun τ => sr2lkrtaT_cJ g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩ (sr2lkrtaSetW g W END) hnp hsl τ
  have hEw : ∀ q < lst.length, ∀ f < 9,
      (sr2lkrtEd π F (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q f : ℤ) ≤ lim.word := by
    intro q hq f hf
    rw [← sr2lkrta_e9V_eq g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩ F hcls lst hlt hq hf]
    have hv := hEp.vb q hq
    have hb := sr2lkrtaTi_edb hR hJ hlab hset hq
    have hw := C.hw9
    have hws : ((lim.space + B9 : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast (show lim.space + B9 ≤ lim.space + 16 * (B9 + nEm * 9 + 20) by omega)) hw
    simp only [Sr2lkrtaW.hv_8, Sr2lkrtaW.hv_9] at hv
    rw [hSBe, hCJe] at hv
    have hnp' : (sr2lkrtaSetW g W END).np = nP := hnp
    have hsl' : (sr2lkrtaSetW g W END).sl = sr2lvgSL numJ nP := hsl
    rw [hnp', hsl'] at hv
    obtain ⟨v1, v2, v3, v4, v5⟩ := hv
    have hB := hB9
    exact (sr2lkrtaTj_e9le (sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst)
      (sr2lkrtSB (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩)) (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩).cJ
      (sr2lkrtaErV g (sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst))
      (sr2lkrtaEnV g nP (sr2lvgSL numJ nP) (sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst) (sr2lkrtaPool π))
      (sr2lkrtaPool π) nP q f B9 lim.space lim.word hf (by omega) (by omega)
      (by omega) (by omega) v1 v4 v5 hws)
  have hvo' : (sr2lkrtaSetW g W END).vofa = END + 8 * W.nt := rfl
  have hjo' : (sr2lkrtaSetW g W END).jofa = (sr2lkrtaSetW g W END).vofa + sr2lake3Off (sr2lkrtaCR g W) W.nt := rfl
  have hsi' : (sr2lkrtaSetW g W END).siga = (sr2lkrtaSetW g W END).jofa + sr2lake3Off (sr2lkrtaCJ g W) W.nt := rfl
  have hlowS : ∀ z, z < (sr2lkrtaSetW g W END).siga + W.nt * W.nb → μ5 z = μ4 z := fun z hz => by
    have hsg' : (sr2lkrtaSetW g W END).siga + W.nt * W.nb ≤ PG := by
      rw [hsig']; show END + 8 * W.nt + _ + _ + W.nt * W.nb ≤ PG; omega
    exact hfr5 z (by show z < W.ps + W.nt + 1; omega) (Or.inl hz) (Or.inl (by omega))
  refine sr2lkrtaT_post (μ := μ5) csr π F g sigOf ⟨0, hR⟩ ⟨0, hJ⟩ rfl rfl hok hsl2' (sr2lkrtaSetW g W END)
    hnr hnp hsl hnbW hnt lst hnd hset hlab hcls hTTle rfl rfl rfl ?_ ?_ ?_ ?_ hE9 ?_ hEw hTE ?_ hTC' ?_
  · intro τ hτ
    replace hτ : τ < W.nt := hτ
    have hge : END + 8 * W.nt ≤ (sr2lkrtaSetW g W END).siga := by rw [hsig']; omega
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := htt τ hτ
    have hz : END + 8 * τ + 7 < (sr2lkrtaSetW g W END).siga + W.nt * W.nb := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hlowS _ (by omega)).trans a1
    · exact (hlowS _ (by omega)).trans a2
    · exact (hlowS _ (by omega)).trans a3
    · exact (hlowS _ (by omega)).trans a4
    · exact (hlowS _ (by omega)).trans a5
    · exact (hlowS _ (by omega)).trans a6
    · exact (hlowS _ (by omega)).trans a7
    · exact (hlowS _ (by omega)).trans a8
  · intro τ hτ ρ hρ
    replace hτ : τ < W.nt := hτ
    replace hρ : ρ < sr2lkrtaCR g W τ := hρ
    have h1 := sr2lkrtaT_off_succ_le (sr2lkrtaCR g W) hτ
    have hz : (sr2lkrtaSetW g W END).vofa + sr2lake3Off (sr2lkrtaCR g W) τ + ρ <
        (sr2lkrtaSetW g W END).siga + W.nt * W.nb := by omega
    exact (hlowS _ hz).trans (hvf τ hτ ρ hρ)
  · intro τ hτ j hj
    replace hτ : τ < W.nt := hτ
    replace hj : j < sr2lkrtaCJ g W τ := hj
    have h1 := sr2lkrtaT_off_succ_le (sr2lkrtaCJ g W) hτ
    have hz : (sr2lkrtaSetW g W END).jofa + sr2lake3Off (sr2lkrtaCJ g W) τ + j <
        (sr2lkrtaSetW g W END).siga + W.nt * W.nb := by omega
    exact (hlowS _ hz).trans (hjf τ hτ j hj)
  · intro τ hτ r hr
    replace hτ : τ < W.nt := hτ
    replace hr : r < W.nb := hr
    have : W.nb * (τ + 1) ≤ W.nb * W.nt := Nat.mul_le_mul_left _ hτ
    rw [Nat.mul_succ] at this
    exact (hlowS _ (by show (sr2lkrtaSetW g W END).siga + W.nb * τ + r < _ + W.nt * W.nb; rw [Nat.mul_comm W.nt]; omega)).trans (hsg τ hτ r hr)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hR0
    · exact hR1
    · exact hR2
    · exact hR3
    · exact hR4
    · have hsg2 : (sr2lkrtaSetW g W END).siga + W.nt * W.nb + lst.length * 9 ≤ PG := by
        rw [hsig']; show END + 8 * W.nt + _ + _ + W.nt * W.nb + lst.length * 9 ≤ PG; omega
      have hzP : SCR + 5 < W.ps + W.nt + 1 + lst.length + lst.length + 7 := by omega
      have e5 : μ5 (SCR + 5) = μ4 (SCR + 5) :=
        hfr5 (SCR + 5) (by show SCR + 5 < W.ps + W.nt + 1; omega) (Or.inr (by omega)) (Or.inr (by omega))
      have e4 : μ4 (SCR + 5) = μ3 (SCR + 5) :=
        hfr4 (SCR + 5) hzP (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
      have e3 : μ3 (SCR + 5) = (Function.update μ2 (SCR + 5) (END : ℤ)) (SCR + 5) :=
        hfr3 (SCR + 5) hzP (Or.inl (by omega))
      rw [e5, e4, e3, Function.update_self]
  · exact hTE.trans hBNDs
  · intro a ha
    rw [hlowS a (by rw [hsig']; show _ < END + 8 * W.nt + _ + _ + W.nt * W.nb; omega), hlowT a ha]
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
open Light Finset
variable {numR numI numJ w nP : ℕ}
set_option maxHeartbeats 16000000 in
/-- **The prep meets in closed form.** -/
theorem sr2lkrtaM_prep {lim : Limits} {P : Program} {d ip : ℕ} (x : Sr2lkrtaIx)
    (hx : Sr2lkrtaIxAt P x) (hea : Sr2lkrtaEaAt P x.ea)
    (hprep : P[ip]? = some (sr2lkrtaPrepBody x))
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP} {g : Sr2lvgPar}
    {sigOf : ℕ → ℕ → List ℕ} (hR : 0 < numR) (hJ : 0 < numJ)
    {nb Wb N POOL SLOTS PH TUP PG PGE SCR SFT SOT RFT ROT SIGT : ℕ}
    (hd : d + 10 < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hb : ∀ a, sr2stIn csr a → a < TUP) (hlr : Sr2lkrtLR csr)
    (hTUPs : TUP + 2 ^ (w + 1) ≤ lim.space)
    (hpool : ∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ)) (hPT : POOL + numJ ≤ TUP)
    (hcls : ∀ (x : Fin numR) (a : Fin nP), (F.cls (x, a)).val = x.val * nP + a.val)
    (hF : (sr2lkrlEdgeList inst π g).toFinset = sr2lcEdges inst π F)
    (hlab : Sr2lvtLabOK inst π F (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩))
    (hPL : Sr2lkrlParLoc μ PG PGE g sigOf nb)
    (h5 : μ (PG + 5) = SFT) (h6 : μ (PG + 6) = SOT) (h7 : μ (PG + 7) = RFT)
    (h8 : μ (PG + 8) = ROT) (h9 : μ (PG + 9) = SIGT) (h11 : PG + 11 ≤ PGE)
    (hTB : SFT + 2 ^ g.nK * g.NF ≤ PGE ∧ SOT + 2 ^ g.nK * g.NO ≤ PGE ∧
      RFT + 2 ^ g.nK * g.NF ≤ PGE ∧ ROT + 2 ^ g.nK * g.NO ≤ PGE ∧
      SIGT + 2 ^ g.nK * 2 ^ g.nK * nb ≤ PGE)
    (hPGS : PG ≤ SFT ∧ PG ≤ SOT ∧ PG ≤ SIGT) (hPGE : PGE ≤ SCR)
    (hok : g.OK) (hwb : g.nK + g.NF + g.NO ≤ Wb) (hnR : numR ≤ 2 ^ Wb) (hnJ : numJ ≤ 2 ^ Wb)
    (hnP : nP ≤ 2 ^ Wb)
    (hEB : TUP + sr2lkrtaMEB g nb numR numI numJ nP w inst.capA inst.capB ≤ PG)
    (hsp : SCR + sr2lkrtaMScr g nb Wb numR numJ nP ≤ lim.space)
    (hw1 : ((2 ^ (8 * Wb + 2 * nb + 32) : ℕ) : ℤ) + lim.space ≤ lim.word)
    (hsigw : ∀ l₁ < 2 ^ g.nK, ∀ l₂ < 2 ^ g.nK, ∀ r < nb, ((sigOf l₁ l₂).getD r 0 : ℤ) ≤ lim.word) :
    Meets lim P ip d (sr2lake3sArgs csr N nP POOL SLOTS 0 PH TUP [PG, Wb] SCR) μ
      (sr2lkrtaMTp g nb Wb numR numJ nP)
      (fun _ μ' => Sr2lake3sPost lim csr π F (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) μ' TUP (SCR + 0)
        (TUP + sr2lkrtaMEB g nb numR numI numJ nP w inst.capA inst.capB)
        (sr2lkrtaMTC g numR numI numJ nP w inst.capA inst.capB)) := by
  have hnEl := sr2lkrtaM_el_le inst π g
  have hcap := sr2lkrtaM_cap_le csr
  have hSc : 64 ≤ sr2lkrtaMScr g nb Wb numR numJ nP := by unfold sr2lkrtaMScr; omega
  have hsp' : SCR + 64 + sr2lvgSL numJ nP * nP + 2 ^ g.nK * 2 ^ g.nK + 8 * g.trips.length +
      2 * sr2lkrtaMNE g numR numJ + sr2lkreCellsW g nb Wb + sr2lkrtaMD ≤ lim.space := by
    unfold sr2lkrtaMScr at hsp; omega
  have hSCRs : SCR ≤ lim.space := by omega
  have hBNDPG : TUP + sr2lkrtaMEB g nb numR numI numJ nP w inst.capA inst.capB ≤ PG := hEB
  refine sr2lkrta_prep_meets (B := 4 * Wb + nb + 12) (B9 := 2 ^ (2 * Wb)) (D := sr2lkrtaMD)
    (nEm := sr2lkrtaMNE g numR numJ) (mM := sr2lkrtaMNE g numR numJ * sr2lkrtaMQ w inst.capB) (BND := TUP + sr2lkrtaMEB g nb numR numI numJ nP w inst.capA inst.capB)
    (Tp := sr2lkrtaMTp g nb Wb numR numJ nP) x hx hea hprep csr hR hJ hd hsw hb hlr hTUPs hpool hPT
    hcls hF hlab hPL h5 h6 h7 h8 h9 h11 hTB hPGS hPGE hok hwb hnR hnP
    (sr2lkrtaM_word hw1) ?_ hnEl (fun lst hl => (sr2lkrtaM_m_le csr hlr lst).trans (Nat.mul_le_mul_right _ hl)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hBNDPG hsigw ?_
  · -- hEB
    have h := hEB
    unfold sr2lkreEB
    unfold sr2lkrtaMEB at h
    omega
  · -- hNBf
    intro W hnr hnp hsl hnbW hnt hsft hsot hnj
    refine sr2lkrtaM_NB hok W hwb hnR hnJ hnP hnr hnp hsl hnbW hnt hnj ?_ ?_ ?_ hw1
    · rw [hsft]; omega
    · rw [hsot]; omega
    · omega
  · -- hB9
    have h2 : 2 ^ Wb ≤ 2 ^ (2 * Wb) := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨by omega, by omega, by omega, sr2lkrtaM_nt_le g hok hwb, ?_⟩
    calc numR * nP ≤ 2 ^ Wb * 2 ^ Wb := Nat.mul_le_mul hnR hnP
      _ = 2 ^ (2 * Wb) := by rw [← pow_add]; congr 1; omega
  · -- hw9
    exact sr2lkrtaM_w9 hnR hnJ (by omega) hw1
  · -- hSBs
    have := sr2lkrtaM_CE_ge (sr2lkrtaMNE g numR numJ * sr2lkrtaMQ w inst.capB) nP numI (sr2lkrtaMA numI w inst.capA)
      g.trips.length (sr2lkrtaMcR g numR) (sr2lkrtaMcJ g numJ nP)
    have h2 : sr2lkrtaMCE g numR numI numJ nP w inst.capA inst.capB ≤ sr2lkrtaMEB g nb numR numI numJ nP w inst.capA inst.capB := by
      unfold sr2lkrtaMEB; omega
    exact le_trans this (le_trans h2 (by omega))
  · -- hD
    unfold sr2lkrtaMD; omega
  · -- hsp
    exact hsp'
  · -- hTp
    intro nE hnE
    have := sr2lkrtaM_PDT_mono (B := 4 * Wb + nb + 12) hnE
    have hO1 : sr2lake3Off (fun τ => g.nRowP numR (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1) g.trips.length =
      sr2lake3Off (sr2lkrtaMcR g numR) g.trips.length := rfl
    have hO2 : sr2lake3Off (fun τ => sr2lvgSL numJ nP * g.nNmP nP (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1)
      g.trips.length = sr2lake3Off (sr2lkrtaMcJ g numJ nP) g.trips.length := rfl
    rw [hO1, hO2]
    unfold sr2lkrtaMTp
    omega
  · -- hBND
    intro nE hnE m hm END hEND
    have h1 : sr2lkrtaCE m nP numI (sr2lvtCapA (Sr2lcRd.ofCsr csr) numR) g.trips.length
        (fun τ => g.nRowP numR (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1)
        (fun τ => sr2lvgSL numJ nP * g.nNmP nP (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1) ≤
        sr2lkrtaMCE g numR numI numJ nP w inst.capA inst.capB :=
      sr2lkrtaM_CE_mono (nP := nP) (nI := numI) (nT := g.trips.length)
        (cR := sr2lkrtaMcR g numR) (cJ := sr2lkrtaMcJ g numJ nP) hm hcap
    have hE : sr2lkreEB inst π g nb (TUP + 1 + 16 * g.trips.length + 1) ≤
        TUP + 1 + 16 * g.trips.length + 1 + 2 + 5 * sr2lkrtaMNE g numR numJ + (1 + nb) * g.trips.length := by
      unfold sr2lkreEB; omega
    have hO1 : sr2lake3Off (fun τ => g.nRowP numR (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1) g.trips.length =
      sr2lake3Off (sr2lkrtaMcR g numR) g.trips.length := rfl
    have hO2 : sr2lake3Off (fun τ => sr2lvgSL numJ nP * g.nNmP nP (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1)
      g.trips.length = sr2lake3Off (sr2lkrtaMcJ g numJ nP) g.trips.length := rfl
    rw [hO1, hO2]
    unfold sr2lkrtaMEB
    omega
  · exact (by omega : TUP + sr2lkrtaMEB g nb numR numI numJ nP w inst.capA inst.capB ≤ lim.space)
  · -- hTC
    intro nE hnE m hm
    exact (sr2lkrtaM_CT_mono (nP := nP) (nI := numI) (nT := g.trips.length)
      (cR := sr2lkrtaMcR g numR) (cJ := sr2lkrtaMcJ g numJ nP) hnE hm
      (hcap : sr2lvtCapA (Sr2lcRd.ofCsr csr) numR ≤ sr2lkrtaMA numI w inst.capA))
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
open Light Finset
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
/-- **The tuple adapter.** -/
theorem sr2lkrta_meets {lim : Limits} {P : Program} {iA d iTop : ℕ} (x : Sr2lkrtaIx)
    (xt : Sr2lake3sTopIx) (hA : P[iA]? = some (sr2lkrtaBody iTop))
    (hT : P[iTop]? = some (sr2lake3sTopBody xt 2 0)) (hsel : P[xt.sel]? = some sr2lkrcSelBody)
    (hpc : P[xt.pcore]? = some (sr2lkrtCoreBody xt.core)) (hcore : Sr2lkrtCoreAt P xt.core)
    (hprep : P[xt.prep]? = some (sr2lkrtaPrepBody x)) (hx : Sr2lkrtaIxAt P x)
    (hea : Sr2lkrtaEaAt P x.ea) :
    Sr2lkrtaMSpec lim P iA d
      (fun g nb Wb numR numI numJ nP w capA capB => sr2lkrtaMTA g nb Wb numR numI numJ nP w capA capB)
      (fun g nb _Wb numR numI numJ nP w capA capB => sr2lkrtaMEB g nb numR numI numJ nP w capA capB)
      (fun g nb Wb numR _numI numJ nP _w _capA _capB => sr2lkrtaMScr g nb Wb numR numJ nP) := by
  intro g sigOf nb Wb numR numI numJ w nP inst μ csr π F ξ N POOL SLOTS PH TUP PG PGE SCR SFT SOT RFT ROT
    SIGT hb hLR hsent hpool hPT hph hPH hcls hF hlab hPL h5 h6 h7 h8 h9 h11 hTB hPGS hok hwb hnR hnJ hnP
    hEB hPGE hsp hw1 hsigw hw2 hw3 hd
  beta_reduce at hEB hsp ⊢
  have hSc : 64 ≤ sr2lkrtaMScr g nb Wb numR numJ nP := by unfold sr2lkrtaMScr; omega
  have hEB4 : 4 ≤ sr2lkrtaMEB g nb numR numI numJ nP w inst.capA inst.capB := by unfold sr2lkrtaMEB; omega
  have hp0 : (0 : ℤ) ≤ ((2 ^ (8 * Wb + 2 * nb + 32) : ℕ) : ℤ) := by positivity
  have hsw : (lim.space : ℤ) ≤ lim.word := by linarith
  have h32 : 2 ^ 32 ≤ 2 ^ (8 * Wb + 2 * nb + 32) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h100 : (100 : ℤ) ≤ lim.word := by
    have : ((2 ^ 32 : ℕ) : ℤ) ≤ ((2 ^ (8 * Wb + 2 * nb + 32) : ℕ) : ℤ) := by exact_mod_cast h32
    have h0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
    have h3 : ((2 ^ 32 : ℕ) : ℤ) = 4294967296 := by norm_num
    linarith
  have hstd : Std lim := ⟨hsw, h100⟩
  have hTP : TUP ≤ SCR := by omega
  have hRBs : SCR + 0 + 6 ≤ lim.space := by omega
  have hspw : (lim.space : ℤ) ≤ lim.word := hsw
  have hnum : ((numI * numJ : ℕ) : ℤ) ≤ lim.word := by
    rcases Nat.eq_zero_or_pos (numI * numJ) with h | h
    · rw [h]; push_cast; linarith
    · have := hb (csr.T_TAB + numI * numJ - 1) (Or.inl ⟨by omega, by omega⟩)
      have : ((numI * numJ : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show numI * numJ ≤ lim.space by omega)
      linarith
  have hRJ : ((numR * numJ : ℕ) : ℤ) ≤ lim.word := by
    have h1 : numR * numJ ≤ 2 ^ Wb * 2 ^ Wb := Nat.mul_le_mul hnR hnJ
    have h2 : 2 ^ Wb * 2 ^ Wb ≤ 2 ^ (8 * Wb + 2 * nb + 32) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have : ((numR * numJ : ℕ) : ℤ) ≤ ((2 ^ (8 * Wb + 2 * nb + 32) : ℕ) : ℤ) := by exact_mod_cast h1.trans h2
    have h0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
    linarith
  have hRBw : ((SCR + 0 + 6 : ℕ) : ℤ) ≤ lim.word := by
    have : ((SCR + 0 + 6 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hRBs
    linarith
  have htop : Meets lim P iTop (d + 1) (sr2lake3sArgs csr N nP POOL SLOTS 0 PH TUP [PG, Wb] SCR) μ
      (sr2lake3sTopT 2 (sr2lkrtaMTp g nb Wb numR numJ nP) (sr2lkrtaMTC g numR numI numJ nP w inst.capA inst.capB))
      (fun res μ' => ∃ TEND : ℕ, res = (TEND : ℤ) ∧ TUP ≤ TEND ∧
        TEND ≤ TUP + sr2lkrtaMEB g nb numR numI numJ nP w inst.capA inst.capB ∧
        Sr2TupMemLoc μ' TUP TEND
          (if h : 0 < numR ∧ 0 < numJ then
            sr2lvtTups inst π F (Sr2lcRd.ofCsr csr) ξ (sr2lvlLab g sigOf π ⟨0, h.1⟩ ⟨0, h.2⟩)
          else []) ∧
        ∀ a < TUP, μ' a = μ a) := by
    refine sr2lake3s_top_meets xt hT hsel hpc hcore (by omega) hstd csr (es := [PG, Wb]) (π := π) (ξ := ξ) (hm := rfl) hb hLR
      (by omega) hTP ⟨?_, ?_, hRJ, hnum, hRBw⟩ ?_ ?_
    · have : ((numR + numJ + numI + 2 ^ w : ℕ) : ℤ) ≤ lim.word := hw3
      exact hw3
    · exact hw2
    · intro hn
      refine ⟨dif_neg hn, by omega, by omega⟩
    · intro hR hJ
      refine ⟨F, sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩, ?_, (hlab ⟨hR, hJ⟩).1, (hlab ⟨hR, hJ⟩).2, hph, hPH, ?_⟩
      · exact dif_pos ⟨hR, hJ⟩
      · exact sr2lkrtaM_prep (d := d + 2) x hx hea hprep csr hR hJ (by omega) hsw hb hLR hsent hpool hPT hcls
          (hF ⟨hR, hJ⟩) (hlab ⟨hR, hJ⟩).1 hPL h5 h6 h7 h8 h9 h11 hTB hPGS hPGE hok hwb hnR hnJ hnP hEB hsp
          hw1 hsigw
  refine Meets.of_body hA ?_
  unfold sr2lkrtaBody
  refine Ends.callTo (l := sr2lcArgs csr N nP POOL SLOTS ++
    [(PH : ℤ), (TUP : ℤ), (PG : ℤ), (Wb : ℤ), (SCR : ℤ)]) htop ?_ ?_ (by omega) ?_
  · intro r μ' hR
    obtain ⟨TEND, hr, h1, h2, h3, h4⟩ := hR
    subst hr
    exact ⟨TEND, rfl, h1, h2, h3, h4⟩
  · have hl14 : (sr2lcArgs csr N nP POOL SLOTS).length = 14 := by simp [sr2lcArgs, sr2stCsrArgs]
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨i, _, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [Expr.Safe, Expr.val]
      all_goals try omega
    · rw [List.map_append]
      have h1 := sr2lake3s_range_vals (sr2lcArgs csr N nP POOL SLOTS)
        ⟨frame (sr2lcArgs csr N nP POOL SLOTS ++ [(PH : ℤ), (TUP : ℤ), (PG : ℤ), (Wb : ℤ), (SCR : ℤ)]), μ⟩
        (fun i hi => by
          simp only [frame]
          rw [List.getD_append _ _ _ _ hi])
      rw [hl14] at h1
      rw [h1]
      simp [sr2lake3sArgs, sr2lcArgs, sr2stCsrArgs, Expr.val, frame]
  · unfold sr2lkrtaMTA
    rw [List.map_append, List.sum_append, sr2lake3s_cost_range]
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Expr.cost, sr2lake3sTopT]
    omega
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
/-- **The adapter from its code.** -/
theorem sr2lkrta_reloc {lim : Limits} {Q : Program} {b d : ℕ}
    (h : ∀ j < (sr2lkrtaMCode b).length, Q[b + j]? = (sr2lkrtaMCode b)[j]?) :
    Sr2lkrtaMSpec lim Q b d
      (fun g nb Wb numR numI numJ nP w capA capB => sr2lkrtaMTA g nb Wb numR numI numJ nP w capA capB)
      (fun g nb _Wb numR numI numJ nP w capA capB => sr2lkrtaMEB g nb numR numI numJ nP w capA capB)
      (fun g nb Wb numR _numI numJ nP _w _capA _capB => sr2lkrtaMScr g nb Wb numR numJ nP) := by
  have hg : ∀ j (hj : j < 77), Q[b + j]? = some ((sr2lkrtaMCode b)[j]'(by rw [sr2lkrtaMCode_len]; exact hj)) :=
    fun j hj => by
      rw [h j (by rw [sr2lkrtaMCode_len]; exact hj)]
      exact List.getElem?_eq_getElem _
  have hx : Sr2lkrtaIxAt Q (sr2lkrtaMIx b) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    all_goals exact hg _ (by norm_num)
  have hea : Sr2lkrtaEaAt Q (sr2lkrtaMIx b).ea :=
    ⟨b + 59, b + 60, b + 61, b + 62, b + 63, b + 64, b + 65, b + 66, b + 67, b + 68, b + 69, b + 70,
      b + 71, b + 72, b + 73, b + 74, b + 75, b + 76, hg 26 (by norm_num), hg 59 (by norm_num),
      hg 60 (by norm_num), hg 61 (by norm_num), hg 62 (by norm_num), hg 63 (by norm_num),
      hg 64 (by norm_num), hg 65 (by norm_num), hg 66 (by norm_num), hg 67 (by norm_num),
      hg 68 (by norm_num), hg 69 (by norm_num), hg 70 (by norm_num), hg 71 (by norm_num),
      hg 72 (by norm_num), hg 73 (by norm_num), hg 74 (by norm_num), hg 75 (by norm_num),
      hg 76 (by norm_num)⟩
  exact sr2lkrta_meets (iA := b) (iTop := b + 1) (sr2lkrtaMIx b) (sr2lkrtaMXt b) (hg 0 (by norm_num))
    (hg 1 (by norm_num)) (hg 2 (by norm_num)) (hg 3 (by norm_num))
    { recs := hg 4 (by norm_num), edge := hg 5 (by norm_num), sort := hg 6 (by norm_num),
      gp := hg 7 (by norm_num), tl := hg 8 (by norm_num), tp := hg 9 (by norm_num),
      tcp := hg 12 (by norm_num), gat := hg 13 (by norm_num), psd := hg 11 (by norm_num),
      op := hg 14 (by norm_num), sp := hg 15 (by norm_num), fill := hg 10 (by norm_num),
      sh := hg 16 (by norm_num) }
    (hg 17 (by norm_num)) hx hea
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light
theorem sr2lkrta_adapter_data :
    ∃ (adc : ℕ → List Stmt) (cE kE : ℕ),
      (∀ (Q : Program) (base : ℕ),
        (∀ j < (adc base).length, Q[base + 28 + j]? = (adc base)[j]?) →
        ∀ (lim : Limits) (d : ℕ), Sr2lkrtaMSpec lim Q (base + 28) d
          (fun g nb Wb numR numI numJ nP w capA capB => sr2lkrtaMTA g nb Wb numR numI numJ nP w capA capB)
          (fun g nb _Wb numR numI numJ nP w capA capB => sr2lkrtaMEB g nb numR numI numJ nP w capA capB)
          (fun g nb Wb numR _numI numJ nP _w _capA _capB => sr2lkrtaMScr g nb Wb numR numJ nP)) ∧
      Sr2lkrtaMPoly
        (fun g nb _Wb numR numI numJ nP w capA capB => sr2lkrtaMEB g nb numR numI numJ nP w capA capB)
        (fun g nb Wb numR _numI numJ nP _w _capA _capB => sr2lkrtaMScr g nb Wb numR numJ nP) cE kE :=
  ⟨fun base => sr2lkrtaMCode (base + 28), sr2lkrtaMD + 4000, 7,
    fun Q base h lim d => sr2lkrta_reloc (lim := lim) (Q := Q) (b := base + 28) (d := d) h,
    fun g nb Wb numR numI numJ nP w capA capB hok hwb hR hJ hP =>
      sr2lkrtaM_poly g hok hwb hR hJ hP⟩
end APSPResearch.Modular.SharedRows

end
end

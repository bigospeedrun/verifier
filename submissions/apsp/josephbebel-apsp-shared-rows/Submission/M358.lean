module

public import Submission.M13
public import Submission.M198
public meta import Submission.M3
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
# Shared-rows 2.8532298: kind RAM library, prep stage B (`ModSr2LayKindRamLibTupsAdSa`)

Prefix `sr2lkrtaS`. **`sr2lkrtaS_pb_done`**: proof of `sr2lkrtaS_pb_meets` (ModSr2LayKindRamLibTupsAdSStmt).
Helper: `sr2lkrtaS_lay_lab` (the fill memory for a target above `CRT`'s start).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- **The fill memory** for a label fill whose target starts at or after `W.crt` (so the `LT` table
is read-only). -/
theorem sr2lkrtaS_lay_lab {lim : Limits} {μ : ℕ → ℤ} {g : Sr2lvgPar} {W : Sr2lkrtaW}
    {H PG PB A1 A2 : ℕ} (hI : Sr2lkrtaBase lim μ g W H PG PB)
    (hlt : ∀ τ < W.nt, ∀ f < 3, μ (W.lt + 3 * τ + f) = ((sr2lkrtaTw (sr2lvlTrip g τ)).getD f 0 : ℤ))
    (hA : W.crt ≤ A1) :
    Sr2lkrtaLay μ g H PB A1 A2 W.hv W.nt (sr2lvlTrip g) := by
  obtain ⟨h1, h2, h3⟩ := hI.pg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hI.ad
  obtain ⟨g1, g2, g3, g4, g5⟩ := hI.gv
  have hn : W.npr = 2 ^ g.nK * 2 ^ g.nK := hI.npr
  refine ⟨fun s hs => ⟨hI.hd s hs, by omega, by omega⟩, fun l hl s hs => ?_, fun l hl s hs => ?_,
    fun τ hτ f hf => ⟨hlt τ hτ f hf, by simp only [Sr2lkrtaW.hv_11]; omega,
      by simp only [Sr2lkrtaW.hv_11]; omega⟩, ⟨g1, g2, g3, g4, g5⟩, fun τ hτ => ?_⟩
  · obtain ⟨a, b, c⟩ := hI.sf l hl s hs
    exact ⟨a, by simp only [Sr2lkrtaW.hv_0]; omega, by simp only [Sr2lkrtaW.hv_0]; omega⟩
  · obtain ⟨a, b, c⟩ := hI.so l hl s hs
    exact ⟨a, by simp only [Sr2lkrtaW.hv_1]; omega, by simp only [Sr2lkrtaW.hv_1]; omega⟩
  · have := sr2lkrta_trip_bd g hI.ok (τ := τ) (by rw [← hI.nt]; exact hτ)
    exact ⟨this.1, this.2.1⟩

/-- The label-fill hypotheses of a fill at `A ≥ W.crt`. -/
theorem sr2lkrtaS_lf {lim : Limits} {μ : ℕ → ℤ} {g : Sr2lvgPar} {W : Sr2lkrtaW}
    {H PG PB A D B : ℕ} (hI : Sr2lkrtaBase lim μ g W H PG PB)
    (hlt : ∀ τ < W.nt, ∀ f < 3, μ (W.lt + 3 * τ + f) = ((sr2lkrtaTw (sr2lvlTrip g τ)).getD f 0 : ℤ))
    (hA : W.crt ≤ A) (hap : A + W.nt ≤ PB) (hNB : Sr2lkrtaNB lim g W B) (hsp : PB + D ≤ lim.space) :
    Sr2lkrtaLF lim μ g H PB A W.hv W.nt (sr2lvlTrip g) B := by
  obtain ⟨h1, h2, h3⟩ := hI.pg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hI.ad
  have hb := hNB.b
  have hp : (2 : ℕ) ^ (g.NF + g.NO) ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨hI.ok, sr2lkrtaS_lay_lab hI hlt hA, fun τ hτ => ?_, hap, hI.hw, hNB.sm,
    ⟨hNB.big.1, hNB.big.2.1, by simp only [Sr2lkrtaW.hv_10]; omega, hNB.big.2.2⟩, by omega, hNB.w⟩
  have := sr2lkrta_trip_bd g hI.ok (τ := τ) (by rw [← hI.nt]; exact hτ)
  exact lt_of_lt_of_le this.2.2 hp

/-- Common arithmetic of the addresses. -/
theorem sr2lkrtaS_hd_lt {lim : Limits} {μ : ℕ → ℤ} {g : Sr2lvgPar} {W : Sr2lkrtaW}
    {H PG PB : ℕ} (hI : Sr2lkrtaBase lim μ g W H PG PB) :
    ∀ s < 28, H + s < W.lt := by
  obtain ⟨h1, h2, h3⟩ := hI.pg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hI.ad
  intro s hs; omega

set_option maxHeartbeats 4000000 in
/-- The LT fill, in terms of the base facts. -/
theorem sr2lkrtaS_lt_w {lim : Limits} {P : Program} {x : Sr2lkrtaIx} {d : ℕ}
    (hx : Sr2lkrtaIxAt P x) {μ : ℕ → ℤ} {g : Sr2lvgPar} {W : Sr2lkrtaW} {H PG PB D B : ℕ}
    (hd : d + 3 < lim.depth) (hI : Sr2lkrtaBase lim μ g W H PG PB)
    (htoff : ∀ c ≤ 2 ^ g.nK * 2 ^ g.nK, μ (W.toff + c) = (sr2lake3Off (sr2lkrtaBf g) c : ℤ))
    (hNB : Sr2lkrtaNB lim g W B) (hD : sr2lkrtaDDB ≤ D) (hsp : PB + D ≤ lim.space) :
    Meets lim P x.lt.p (d + 1) [(W.lt : ℤ), ((3 * W.nt : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lkrtaFT B (3 * W.nt)) fun r μ' => r = 0 ∧
        (∀ τ < W.nt, ∀ f < 3, μ' (W.lt + 3 * τ + f) = ((sr2lkrtaTw (sr2lvlTrip g τ)).getD f 0 : ℤ)) ∧
        ∀ z < PB, (z < W.lt ∨ W.crt ≤ z) → μ' z = μ z := by
  have hnt := hI.ntO
  have hpg := hI.pg
  have had := hI.ad
  have hnpr := hI.npr
  have hlt := sr2lkrtaS_hd_lt hI
  have e12 : W.hv 12 = W.toff := rfl
  have e11 : W.hv 11 = W.lt := rfl
  have M := sr2lkrta_lt_meets (d := d + 1) (hv := W.hv) (H := H) (PB := PB) (D := D) (B := B)
    hx.ltp hx.ltq hx.div hx.pow hx.log hI.ok
    (fun s hs => ⟨hI.hd s hs, by have := hlt s hs; omega, Or.inl (by simp only [Sr2lkrtaW.hv_11]; exact hlt s hs),
      hI.hw s hs⟩)
    hI.gv.2.2.1 hI.npr
    (fun c hc => ⟨by simpa using htoff c hc, by omega, Or.inl (by omega)⟩)
    (by rw [hnt]; simp only [Sr2lkrtaW.hv_11]; omega)
    (by unfold sr2lkrtaDDB at hD; omega) hsp (by omega) hNB.b hNB.w
  rw [hnt] at M
  exact M.mono le_rfl fun r μ' ⟨h1, h2, h3⟩ => ⟨h1, h2, fun z hz hz' => h3 z hz (by omega)⟩

set_option maxHeartbeats 4000000 in
/-- The CRT fill. -/
theorem sr2lkrtaS_crt_w {lim : Limits} {P : Program} {x : Sr2lkrtaIx} {d : ℕ}
    (hx : Sr2lkrtaIxAt P x) {μ : ℕ → ℤ} {g : Sr2lvgPar} {W : Sr2lkrtaW} {H PG PB D B : ℕ}
    (hd : d + 3 < lim.depth) (hI : Sr2lkrtaBase lim μ g W H PG PB)
    (hlt : ∀ τ < W.nt, ∀ f < 3, μ (W.lt + 3 * τ + f) = ((sr2lkrtaTw (sr2lvlTrip g τ)).getD f 0 : ℤ))
    (hNB : Sr2lkrtaNB lim g W B) (hD : sr2lkrtaDDB ≤ D) (hsp : PB + D ≤ lim.space) :
    Meets lim P x.crt.p (d + 1) [(W.crt : ℤ), (W.nt : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lkrtaFT B W.nt) fun r μ' => r = 0 ∧
        (∀ τ < W.nt, μ' (W.crt + τ) = (sr2lkrtaCR g W τ : ℤ)) ∧
        ∀ z < PB, (z < W.crt ∨ W.crt + W.nt ≤ z) → μ' z = μ z := by
  have had := hI.ad
  have hn := hNB.nt
  have hF := sr2lkrtaS_lf (A := W.crt) (D := D) hI hlt le_rfl (by omega) hNB hsp
  have M := sr2lkrta_crt_meets (d := d + 1) hx.crtp hx.crtq hx.div hx.pow hx.log hF
    (by unfold sr2lkrtaDDB at hD; omega) hsp (by omega) (by omega)
  exact M.mono (sr2lkrta_fillT_mono _ (by have := sr2lkrta_LT_le B; omega))
    fun r μ' h => h

set_option maxHeartbeats 4000000 in
/-- The CJT fill. -/
theorem sr2lkrtaS_cjt_w {lim : Limits} {P : Program} {x : Sr2lkrtaIx} {d : ℕ}
    (hx : Sr2lkrtaIxAt P x) {μ : ℕ → ℤ} {g : Sr2lvgPar} {W : Sr2lkrtaW} {H PG PB D B : ℕ}
    (hd : d + 3 < lim.depth) (hI : Sr2lkrtaBase lim μ g W H PG PB)
    (hlt : ∀ τ < W.nt, ∀ f < 3, μ (W.lt + 3 * τ + f) = ((sr2lkrtaTw (sr2lvlTrip g τ)).getD f 0 : ℤ))
    (hNB : Sr2lkrtaNB lim g W B) (hD : sr2lkrtaDDB ≤ D) (hsp : PB + D ≤ lim.space) :
    Meets lim P x.cjt.p (d + 1) [(W.cjt : ℤ), (W.nt : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lkrtaFT B W.nt) fun r μ' => r = 0 ∧
        (∀ τ < W.nt, μ' (W.cjt + τ) = (sr2lkrtaCJ g W τ : ℤ)) ∧
        ∀ z < PB, (z < W.cjt ∨ W.cjt + W.nt ≤ z) → μ' z = μ z := by
  have had := hI.ad
  have hn := hNB.nt
  have hF := sr2lkrtaS_lf (A := W.cjt) (D := D) hI hlt (by omega) (by omega) hNB hsp
  have hSL := hNB.sl
  have M := sr2lkrta_cjt_meets (d := d + 1) hx.cjtp hx.cjtq hx.div hx.pow hx.log hF
    (by unfold sr2lkrtaDDB at hD; omega) hsp (by omega) (by omega) hSL
  have e9 : W.hv 9 = W.sl := rfl
  have e8 : W.hv 8 = W.np := rfl
  exact M.mono (sr2lkrta_fillT_mono _ (by have := sr2lkrta_LT_le B; omega))
    fun r μ' h => h

set_option maxHeartbeats 4000000 in
/-- A one-array prefix fill, in terms of the base facts. -/
theorem sr2lkrtaS_pfx1_w {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ} {sA sX : ℕ}
    (hs : sA < 28) (hsX : sX < 28)
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog
      (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaPfxE sA (sr2lkrtaInc1E sX)))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {g : Sr2lvgPar} {W : Sr2lkrtaW}
    {H PG PB D B : ℕ} {x : ℕ → ℕ} (hd : d + 1 < lim.depth)
    (hI : Sr2lkrtaBase lim μ g W H PG PB) (hNB : Sr2lkrtaNB lim g W B)
    (hxm : ∀ j < W.nt, μ (W.hv sX + j) = (x j : ℤ)) (hlow : W.hv sX + W.nt ≤ W.hv sA)
    (hhd : H + 28 ≤ W.hv sA) (hAP : W.hv sA + (W.nt + 1) ≤ PB)
    (hD : 3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaPfxE sA (sr2lkrtaInc1E sX))) ≤ D)
    (hsp : PB + D ≤ lim.space) (hbW : ∑ j ∈ range W.nt, x j ≤ 2 ^ B) :
    Meets lim P p d [(W.hv sA : ℤ), ((W.nt + 1 : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lkrtaFT B (W.nt + 1)) fun r μ' => r = 0 ∧
        (∀ i ≤ W.nt, μ' (W.hv sA + i) = ((∑ j ∈ range i, x j : ℕ) : ℤ)) ∧
        ∀ z < PB, (z < W.hv sA ∨ W.hv sA + (W.nt + 1) ≤ z) → μ' z = μ z := by
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hNB.w
  have h2B : ((2 ^ B : ℕ) : ℤ) ≤ lim.word := by
    have h1 : 2 ^ B ≤ 2 ^ (2 * B + 8) + lim.space :=
      Nat.le_add_right_of_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact le_trans (by exact_mod_cast h1) hNB.w
  have hpg := hI.pg
  have hH := hI.hd
  exact sr2lkrta_pfx1_meets (B := B) hp hq hdiv hpow hlog hs hsX
    (fun t ht => ⟨hH t ht, by omega, Or.inl (by omega), hI.hw t ht⟩)
    (fun j hj => ⟨hxm j hj, by omega, Or.inl (by omega)⟩) hAP hD hsp hsw hd
    (le_trans (by exact_mod_cast hbW) h2B)

set_option maxHeartbeats 4000000 in
/-- A two-array prefix fill, in terms of the base facts. -/
theorem sr2lkrtaS_pfx2_w {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ} {sA sX sY : ℕ}
    (hs : sA < 28) (hsX : sX < 28) (hsY : sY < 28)
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog
      (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaPfxE sA (sr2lkrtaInc2E sX sY)))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {g : Sr2lvgPar} {W : Sr2lkrtaW}
    {H PG PB D B : ℕ} {x y : ℕ → ℕ} (hd : d + 1 < lim.depth)
    (hI : Sr2lkrtaBase lim μ g W H PG PB) (hNB : Sr2lkrtaNB lim g W B)
    (hxm : ∀ j < W.nt, μ (W.hv sX + j) = (x j : ℤ)) (hym : ∀ j < W.nt, μ (W.hv sY + j) = (y j : ℤ))
    (hxb : ∀ j < W.nt, x j ≤ 2 ^ B ∧ y j ≤ 2 ^ B)
    (hlow : W.hv sX + W.nt ≤ W.hv sA) (hlowY : W.hv sY + W.nt ≤ W.hv sA)
    (hhd : H + 28 ≤ W.hv sA) (hAP : W.hv sA + (W.nt + 1) ≤ PB)
    (hD : 3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaPfxE sA (sr2lkrtaInc2E sX sY))) ≤ D)
    (hsp : PB + D ≤ lim.space) (hbW : ∑ j ∈ range W.nt, x j * y j ≤ 2 ^ B * 2 ^ B) :
    Meets lim P p d [(W.hv sA : ℤ), ((W.nt + 1 : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lkrtaFT B (W.nt + 1)) fun r μ' => r = 0 ∧
        (∀ i ≤ W.nt, μ' (W.hv sA + i) = ((∑ j ∈ range i, x j * y j : ℕ) : ℤ)) ∧
        ∀ z < PB, (z < W.hv sA ∨ W.hv sA + (W.nt + 1) ≤ z) → μ' z = μ z := by
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hNB.w
  have hpow8 : 2 ^ B * 2 ^ B ≤ 2 ^ (2 * B + 8) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2B : ∀ m : ℕ, m ≤ 2 ^ B * 2 ^ B → (m : ℤ) ≤ lim.word := fun m hm =>
    le_trans (by exact_mod_cast (show m ≤ 2 ^ (2 * B + 8) + lim.space by omega)) hNB.w
  have hB1 : 2 ^ B ≤ 2 ^ B * 2 ^ B := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos B)
  have hpg := hI.pg
  have hH := hI.hd
  exact sr2lkrta_pfx2_meets (B := B) hp hq hdiv hpow hlog hs hsX hsY
    (fun t ht => ⟨hH t ht, by omega, Or.inl (by omega), hI.hw t ht⟩)
    (fun j hj => ⟨hxm j hj, by omega, Or.inl (by omega), h2B _ (by have := (hxb j hj).1; omega)⟩)
    (fun j hj => ⟨hym j hj, by omega, Or.inl (by omega), h2B _ (by have := (hxb j hj).2; omega)⟩)
    hAP hD hsp hsw hd (h2B _ hbW)

set_option maxHeartbeats 8000000 in
theorem sr2lkrtaS_pb_done : stub_pi% @sr2lkrtaS_pb_meets.stmt := by
  intro lim P x d hx μ g W H PG PB D B hd hI hz htoff hNB hD hsp
  refine Meets.of_body hx.pb ?_
  unfold sr2lkrtaPBBody sr2lkrtaPBT
  have hH := hI.hd
  have hwd := hI.hw
  obtain ⟨hp1, hp2, hp3⟩ := hI.pg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hI.ad
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hNB.w
  have hrd : ∀ s < 28, μ (((H : ℤ) + ((s : ℕ) : ℤ)).toNat) = (W.hv s : ℤ) := fun s hs => by
    rw [show ((H : ℤ) + ((s : ℕ) : ℤ)).toNat = H + s by omega]; exact hH s hs
  have h14 : μ (((H : ℤ) + 14).toNat) = (W.nt : ℤ) := hrd 14 (by norm_num)
  have h11 : μ (((H : ℤ) + 11).toNat) = (W.lt : ℤ) := hrd 11 (by norm_num)
  have h15 : μ (((H : ℤ) + 15).toNat) = (W.crt : ℤ) := hrd 15 (by norm_num)
  have h16 : μ (((H : ℤ) + 16).toNat) = (W.cjt : ℤ) := hrd 16 (by norm_num)
  have h17 : μ (((H : ℤ) + 17).toNat) = (W.pv : ℤ) := hrd 17 (by norm_num)
  have h18 : μ (((H : ℤ) + 18).toNat) = (W.pj : ℤ) := hrd 18 (by norm_num)
  have h19 : μ (((H : ℤ) + 19).toNat) = (W.ps : ℤ) := hrd 19 (by norm_num)
  have w14 : (W.nt : ℤ) ≤ lim.word := hwd 14 (by norm_num)
  have w11 : (W.lt : ℤ) ≤ lim.word := hwd 11 (by norm_num)
  have w15 : (W.crt : ℤ) ≤ lim.word := hwd 15 (by norm_num)
  have w16 : (W.cjt : ℤ) ≤ lim.word := hwd 16 (by norm_num)
  have w17 : (W.pv : ℤ) ≤ lim.word := hwd 17 (by norm_num)
  have w18 : (W.pj : ℤ) ≤ lim.word := hwd 18 (by norm_num)
  have w19 : (W.ps : ℤ) ≤ lim.word := hwd 19 (by norm_num)
  light_set (W.nt : ℤ) using h14
  light_set (W.lt : ℤ) using h11
  light_set (W.crt : ℤ) using h15
  light_set (W.cjt : ℤ) using h16
  light_set (W.pv : ℤ) using h17
  light_set (W.pj : ℤ) using h18
  light_set (W.ps : ℤ) using h19
  have hnt := hNB.nt
  have hCRs : sr2lake3Off (sr2lkrtaCR g W) W.nt < 2 ^ B := hNB.vo.1
  have hCJs : sr2lake3Off (sr2lkrtaCJ g W) W.nt < 2 ^ B := hNB.vo.2
  have hCRb : ∀ j < W.nt, sr2lkrtaCR g W j ≤ 2 ^ B := fun j hj => by
    have := single_le_sum (f := sr2lkrtaCR g W) (fun _ _ => Nat.zero_le _) (mem_range.2 hj)
    unfold sr2lake3Off at hCRs; omega
  have hCJb : ∀ j < W.nt, sr2lkrtaCJ g W j ≤ 2 ^ B := fun j hj => by
    have := single_le_sum (f := sr2lkrtaCJ g W) (fun _ _ => Nat.zero_le _) (mem_range.2 hj)
    unfold sr2lake3Off at hCJs; omega
  have hD' := hD
  light_call (sr2lkrtaS_lt_w hx hd hI htoff hNB hD hsp) with r1 μ1 ⟨hr1, hlt1, hk1⟩
  have hI1 : Sr2lkrtaBase lim μ1 g W H PG PB := hI.agree fun z hz1 hz2 => hk1 z (by omega) (Or.inl hz2)
  light_call (sr2lkrtaS_crt_w hx hd hI1 hlt1 hNB hD hsp) with r2 μ2 ⟨hr2, hcr2, hk2⟩
  have hI2 : Sr2lkrtaBase lim μ2 g W H PG PB := hI1.agree fun z hz1 hz2 => hk2 z (by omega) (Or.inl (by omega))
  have hlt2 : ∀ τ < W.nt, ∀ f < 3, μ2 (W.lt + 3 * τ + f) = ((sr2lkrtaTw (sr2lvlTrip g τ)).getD f 0 : ℤ) :=
    fun τ hτ f hf => by rw [hk2 _ (by omega) (Or.inl (by omega))]; exact hlt1 τ hτ f hf
  light_call (sr2lkrtaS_cjt_w hx hd hI2 hlt2 hNB hD hsp) with r3 μ3 ⟨hr3, hcj3, hk3⟩
  have hI3 : Sr2lkrtaBase lim μ3 g W H PG PB := hI2.agree fun z hz1 hz2 => hk3 z (by omega) (Or.inl (by omega))
  have hcr3 : ∀ j < W.nt, μ3 (W.hv 15 + j) = (sr2lkrtaCR g W j : ℤ) := fun j hj => by
    simp only [Sr2lkrtaW.hv_15]; rw [hk3 _ (by omega) (Or.inl (by omega))]; exact hcr2 j hj
  light_call (sr2lkrtaS_pfx1_w (sA := 17) (sX := 15) (x := sr2lkrtaCR g W) (by norm_num) (by norm_num)
    hx.pvp hx.pvq hx.div hx.pow hx.log (by omega) hI3 hNB hcr3
    (by simp only [Sr2lkrtaW.hv_15, Sr2lkrtaW.hv_17]; omega) (by simp only [Sr2lkrtaW.hv_17]; omega)
    (by simp only [Sr2lkrtaW.hv_17]; omega) (by unfold sr2lkrtaDDB at hD; omega) hsp
    (by unfold sr2lake3Off at hCRs; omega)) with r4 μ4 ⟨hr4, hpv4, hk4⟩
  have hI4 : Sr2lkrtaBase lim μ4 g W H PG PB := hI3.agree fun z hz1 hz2 => hk4 z (by omega) (Or.inl (by simp only [Sr2lkrtaW.hv_17]; omega))
  have hcj4 : ∀ j < W.nt, μ4 (W.hv 16 + j) = (sr2lkrtaCJ g W j : ℤ) := fun j hj => by
    simp only [Sr2lkrtaW.hv_16]; rw [hk4 _ (by omega) (Or.inl (by simp only [Sr2lkrtaW.hv_17]; omega))]; exact hcj3 j hj
  light_call (sr2lkrtaS_pfx1_w (sA := 18) (sX := 16) (x := sr2lkrtaCJ g W) (by norm_num) (by norm_num)
    hx.pjp hx.pjq hx.div hx.pow hx.log (by omega) hI4 hNB hcj4
    (by simp only [Sr2lkrtaW.hv_16, Sr2lkrtaW.hv_18]; omega) (by simp only [Sr2lkrtaW.hv_18]; omega)
    (by simp only [Sr2lkrtaW.hv_18]; omega) (by unfold sr2lkrtaDDB at hD; omega) hsp
    (by unfold sr2lake3Off at hCJs; omega)) with r5 μ5 ⟨hr5, hpj5, hk5⟩
  have hI5 : Sr2lkrtaBase lim μ5 g W H PG PB := hI4.agree fun z hz1 hz2 => hk5 z (by omega) (Or.inl (by simp only [Sr2lkrtaW.hv_18]; omega))
  have hcr5 : ∀ j < W.nt, μ5 (W.hv 15 + j) = (sr2lkrtaCR g W j : ℤ) := fun j hj => by
    simp only [Sr2lkrtaW.hv_15]; rw [hk5 _ (by omega) (Or.inl (by simp only [Sr2lkrtaW.hv_18]; omega)),
      hk4 _ (by omega) (Or.inl (by simp only [Sr2lkrtaW.hv_17]; omega))]; exact hcr3 j hj
  have hcj5 : ∀ j < W.nt, μ5 (W.hv 16 + j) = (sr2lkrtaCJ g W j : ℤ) := fun j hj => by
    simp only [Sr2lkrtaW.hv_16]; rw [hk5 _ (by omega) (Or.inl (by simp only [Sr2lkrtaW.hv_18]; omega))]
    exact hcj4 j hj
  have hcrj : ∑ j ∈ range W.nt, sr2lkrtaCR g W j * sr2lkrtaCJ g W j ≤ 2 ^ B * 2 ^ B := by
    have := hNB.crj; unfold sr2lake3Off sr2lkrtaCRJ at this; exact this
  light_call (sr2lkrtaS_pfx2_w (sA := 19) (sX := 15) (sY := 16) (x := sr2lkrtaCR g W) (y := sr2lkrtaCJ g W)
    (by norm_num) (by norm_num) (by norm_num) hx.psp hx.psq hx.div hx.pow hx.log (by omega) hI5 hNB hcr5 hcj5
    (fun j hj => ⟨hCRb j hj, hCJb j hj⟩)
    (by simp only [Sr2lkrtaW.hv_15, Sr2lkrtaW.hv_19]; omega) (by simp only [Sr2lkrtaW.hv_16, Sr2lkrtaW.hv_19]; omega)
    (by simp only [Sr2lkrtaW.hv_19]; omega) (by simp only [Sr2lkrtaW.hv_19]; omega)
    (by unfold sr2lkrtaDDB at hD; omega) hsp hcrj) with r6 μ6 ⟨hr6, hps6, hk6⟩
  simp only [Sr2lkrtaW.hv_17, Sr2lkrtaW.hv_18, Sr2lkrtaW.hv_19] at hpv4 hk4 hpj5 hk5 hps6 hk6
  have hI6 : Sr2lkrtaBase lim μ6 g W H PG PB := hI5.agree fun z hz1 hz2 => hk6 z (by omega) (Or.inl (by omega))
  refine ⟨hr6, hI6, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> try dsimp only
  · intro τ hτ f hf
    rw [hk6 _ (by omega) (Or.inl (by omega)), hk5 _ (by omega) (Or.inl (by omega)),
      hk4 _ (by omega) (Or.inl (by omega)), hk3 _ (by omega) (Or.inl (by omega)),
      hk2 _ (by omega) (Or.inl (by omega))]
    exact hlt1 τ hτ f hf
  · intro τ hτ
    have := hcr5 τ hτ; simp only [Sr2lkrtaW.hv_15] at this
    rw [hk6 _ (by omega) (Or.inl (by omega))]; exact this
  · intro τ hτ
    have := hcj5 τ hτ; simp only [Sr2lkrtaW.hv_16] at this
    rw [hk6 _ (by omega) (Or.inl (by omega))]; exact this
  · intro i hi
    rw [hk6 _ (by omega) (Or.inl (by omega)), hk5 _ (by omega) (Or.inl (by omega))]
    exact hpv4 i hi
  · intro i hi
    rw [hk6 _ (by omega) (Or.inl (by omega))]; exact hpj5 i hi
  · intro i hi; exact hps6 i hi
  · intro z hz hz'
    rcases hz' with h | h
    · rw [hk6 z hz (Or.inl (by omega)), hk5 z hz (Or.inl (by omega)), hk4 z hz (Or.inl (by omega)),
        hk3 z hz (Or.inl (by omega)), hk2 z hz (Or.inl (by omega)), hk1 z hz (by omega)]
    · rw [hk6 z hz (Or.inr (by omega)), hk5 z hz (Or.inr (by omega)), hk4 z hz (Or.inr (by omega)),
        hk3 z hz (Or.inr (by omega)), hk2 z hz (Or.inr (by omega)), hk1 z hz (by omega)]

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
# Shared-rows 2.8532298: kind RAM library, prep stage C wrappers (`ModSr2LayKindRamLibTupsAdSb`)

Prefix `sr2lkrtaS`. The SIGA, VOFA, INV0, INV, JOFA and TT fills in terms of `Sr2lkrtaBase`,
`Sr2lkrtaTabsB` (header `V` with words 24..26 set) for the proof of `sr2lkrtaS_pc_meets`.
Layout hypothesis of a target `[A, A + n)`: `hA : V.ps + V.nt + 1 ≤ A ∨ A + n ≤ PG`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lkrtaS_hdr_dis {lim : Limits} {μ : ℕ → ℤ} {g : Sr2lvgPar} {V : Sr2lkrtaW}
    {H PG PB A n : ℕ} (hI : Sr2lkrtaBase lim μ g V H PG PB)
    (hA : V.ps + V.nt + 1 ≤ A ∨ A + n ≤ PG) : ∀ s < 28, H + s < A ∨ A + n ≤ H + s := by
  obtain ⟨hp1, hp2, hp3⟩ := hI.pg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hI.ad
  intro s hs; omega

theorem sr2lkrtaS_hdr_lay {lim : Limits} {μ : ℕ → ℤ} {g : Sr2lvgPar} {V : Sr2lkrtaW}
    {H PG PB A n : ℕ} (hI : Sr2lkrtaBase lim μ g V H PG PB)
    (hT : Sr2lkrtaTabsB μ g V) (hA : V.ps + V.nt + 1 ≤ A ∨ A + n ≤ PG) :
    Sr2lkrtaLay μ g H PB A (A + n) V.hv V.nt (sr2lvlTrip g) :=
  hI.lay hT.1 hA

set_option maxHeartbeats 4000000 in
/-- The SIGA fill. -/
theorem sr2lkrtaS_siga_w {lim : Limits} {P : Program} {x : Sr2lkrtaIx} {d : ℕ}
    (hx : Sr2lkrtaIxAt P x) {μ : ℕ → ℤ} {g : Sr2lvgPar} {V : Sr2lkrtaW} {H PG PB D B : ℕ}
    (sigOf : ℕ → ℕ → List ℕ)
    (hd : d + 3 < lim.depth) (hI : Sr2lkrtaBase lim μ g V H PG PB) (hT : Sr2lkrtaTabsB μ g V)
    (hNB : Sr2lkrtaNB lim g V B)
    (hA : V.ps + V.nt + 1 ≤ V.siga ∨ V.siga + V.nt * V.nb ≤ PG) (hAP : V.siga + V.nt * V.nb ≤ PB)
    (hsg : ∀ l₁ < 2 ^ g.nK, ∀ l₂ < 2 ^ g.nK, ∀ r < V.nb,
      μ (V.sigt + (l₁ * 2 ^ g.nK + l₂) * V.nb + r) = ((sigOf l₁ l₂).getD r 0 : ℤ) ∧
      V.sigt + (l₁ * 2 ^ g.nK + l₂) * V.nb + r < PB ∧
      (V.sigt + (l₁ * 2 ^ g.nK + l₂) * V.nb + r < V.siga ∨
        V.siga + V.nt * V.nb ≤ V.sigt + (l₁ * 2 ^ g.nK + l₂) * V.nb + r) ∧
      ((sigOf l₁ l₂).getD r 0 : ℤ) ≤ lim.word)
    (hD : sr2lkrtaDDC ≤ D) (hsp : PB + D ≤ lim.space) :
    Meets lim P x.siga.p (d + 1) [(V.siga : ℤ), ((V.nt * V.nb : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lkrtaFT B (V.nt * V.nb)) fun r μ' => r = 0 ∧
        (∀ τ < V.nt, ∀ r < V.nb, μ' (V.siga + V.nb * τ + r) =
          ((sigOf (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1).getD r 0 : ℤ)) ∧
        ∀ z < PB, (z < V.siga ∨ V.siga + V.nt * V.nb ≤ z) → μ' z = μ z := by
  have hdis := sr2lkrtaS_hdr_dis hI hA
  have hpg := hI.pg
  have had := hI.ad
  have hlay := sr2lkrtaS_hdr_lay hI hT hA
  have hb := hNB.b
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hNB.w
  have e26 : V.hv 26 = V.siga := rfl
  have e22 : V.hv 22 = V.nb := rfl
  have e23 : V.hv 23 = V.sigt := rfl
  have e11 : V.hv 11 = V.lt := rfl
  have M := sr2lkrta_siga_meets (d := d + 1) (hv := V.hv) (tr := sr2lvlTrip g) (sigOf := sigOf)
    (H := H) (PB := PB) (D := D) (B := B) hx.sigap hx.sigaq hx.div hx.pow hx.log
    (fun s hs => ⟨hI.hd s hs, by omega, by have := hdis s hs; rw [e26, e22]; exact this, hI.hw s hs⟩)
    hI.gv.2.2.1
    (fun τ hτ f hf => by
      obtain ⟨a, b, c⟩ := hlay.lt τ hτ f hf; exact ⟨a, b, c⟩)
    (fun τ hτ => hlay.trb τ hτ)
    hsg (by rw [e26, e22]; exact hAP)
    (by unfold sr2lkrtaDDC at hD; omega) hsp (by omega) (by rw [e22]; exact hNB.sg)
    (by omega) hNB.w
  exact M.mono (sr2lkrta_fillT_mono _ (le_refl _)) fun r μ' h => h

set_option maxHeartbeats 4000000 in
/-- The VOFA fill. -/
theorem sr2lkrtaS_vofa_w {lim : Limits} {P : Program} {x : Sr2lkrtaIx} {d : ℕ}
    (hx : Sr2lkrtaIxAt P x) {μ : ℕ → ℤ} {g : Sr2lvgPar} {V : Sr2lkrtaW} {H PG PB D B : ℕ}
    (hd : d + 3 < lim.depth) (hI : Sr2lkrtaBase lim μ g V H PG PB) (hT : Sr2lkrtaTabsB μ g V)
    (hNB : Sr2lkrtaNB lim g V B)
    (hA : V.ps + V.nt + 1 ≤ V.vofa ∨ V.vofa + sr2lake3Off (sr2lkrtaCR g V) V.nt ≤ PG)
    (hAP : V.vofa + sr2lake3Off (sr2lkrtaCR g V) V.nt ≤ PB)
    (hD : sr2lkrtaDDC ≤ D) (hsp : PB + D ≤ lim.space) :
    Meets lim P x.vofa.p (d + 1) [(V.vofa : ℤ), ((sr2lake3Off (sr2lkrtaCR g V) V.nt : ℕ) : ℤ),
        (H : ℤ), (PB : ℤ)] μ (sr2lkrtaFT B (sr2lake3Off (sr2lkrtaCR g V) V.nt)) fun r μ' => r = 0 ∧
        (∀ τ < V.nt, ∀ ρ < sr2lkrtaCR g V τ, μ' (V.vofa + sr2lake3Off (sr2lkrtaCR g V) τ + ρ) =
          (sr2lkrtaVofV g V.nr (sr2lvlTrip g) τ ρ : ℤ)) ∧
        ∀ z < PB, (z < V.vofa ∨ V.vofa + sr2lake3Off (sr2lkrtaCR g V) V.nt ≤ z) → μ' z = μ z := by
  have hpg := hI.pg
  have had := hI.ad
  have hlay := sr2lkrtaS_hdr_lay hI hT hA
  have hb := hNB.b
  have hn := hNB.nt
  have e24 : V.hv 24 = V.vofa := rfl
  have e17 : V.hv 17 = V.pv := rfl
  have e14 : V.hv 14 = V.nt := rfl
  have e7 : V.hv 7 = V.nr := rfl
  have hpv : ∀ c ≤ V.nt, μ (V.hv 17 + c) = (sr2lake3Off (sr2lkrtaCR g V) c : ℤ) ∧ V.hv 17 + c < PB ∧
      (V.hv 17 + c < V.hv 24 ∨ V.hv 24 + sr2lake3Off (sr2lkrtaCR g V) V.nt ≤ V.hv 17 + c) :=
    fun c hc => ⟨by rw [e17]; exact hT.2.2.2.1 c hc, by omega, by omega⟩
  have M := sr2lkrta_vofa_meets (d := d + 1) (hv := V.hv) (tr := sr2lvlTrip g) (x := sr2lkrtaCR g V)
    (H := H) (PB := PB) (D := D) (B := B) hx.vofap hx.vofaq hx.div hx.pow hx.log hI.ok
    (by rw [e24]; exact hlay) hI.hw (fun τ hτ => by
      have := sr2lkrta_trip_bd g hI.ok (τ := τ) (by rw [← hI.nt]; exact hτ)
      exact lt_of_lt_of_le this.2.2 (Nat.pow_le_pow_right (by norm_num) (by omega)))
    hpv e14 (by rw [e24]; exact hAP) (by unfold sr2lkrtaDDC at hD; omega) hsp (by omega) hNB.sm
    ⟨hNB.big.1, hNB.big.2.1, by simp only [Sr2lkrtaW.hv_10]; omega, hNB.big.2.2⟩
    hNB.vo.1 (by omega) (by omega) hNB.w
  exact M.mono (sr2lkrta_fillT_mono _ (le_refl _)) fun r μ' h => h

set_option maxHeartbeats 4000000 in
/-- The JOFA fill. -/
theorem sr2lkrtaS_jofa_w {lim : Limits} {P : Program} {x : Sr2lkrtaIx} {d : ℕ}
    (hx : Sr2lkrtaIxAt P x) {μ : ℕ → ℤ} {g : Sr2lvgPar} {V : Sr2lkrtaW} {H PG PB D B : ℕ}
    {numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (hd : d + 3 < lim.depth) (hI : Sr2lkrtaBase lim μ g V H PG PB) (hT : Sr2lkrtaTabsB μ g V)
    (hNB : Sr2lkrtaNB lim g V B) (hnj : V.nj = numJ) (hnp : V.np = nP) (hsl : V.sl = sr2lvgSL numJ nP)
    (hA : V.ps + V.nt + 1 ≤ V.jofa ∨ V.jofa + sr2lake3Off (sr2lkrtaCJ g V) V.nt ≤ PG)
    (hAP : V.jofa + sr2lake3Off (sr2lkrtaCJ g V) V.nt ≤ PB)
    (hinv : ∀ s < V.sl, ∀ a < V.np, μ (V.inv + (s * V.np + a)) = (sr2lake3InvM π numJ s a : ℤ))
    (hD : sr2lkrtaDDC ≤ D) (hsp : PB + D ≤ lim.space) :
    Meets lim P x.jofa.p (d + 1) [(V.jofa : ℤ), ((sr2lake3Off (sr2lkrtaCJ g V) V.nt : ℕ) : ℤ),
        (H : ℤ), (PB : ℤ)] μ (sr2lkrtaFT B (sr2lake3Off (sr2lkrtaCJ g V) V.nt)) fun r μ' => r = 0 ∧
        (∀ τ < V.nt, ∀ j < sr2lkrtaCJ g V τ, μ' (V.jofa + sr2lake3Off (sr2lkrtaCJ g V) τ + j) =
          (sr2lkrtaJofV g π V.sl (sr2lvlTrip g) τ j : ℤ)) ∧
        ∀ z < PB, (z < V.jofa ∨ V.jofa + sr2lake3Off (sr2lkrtaCJ g V) V.nt ≤ z) → μ' z = μ z := by
  have hpg := hI.pg
  have had := hI.ad
  have hlay := sr2lkrtaS_hdr_lay hI hT hA
  have hb := hNB.b
  have hn := hNB.nt
  have e25 : V.hv 25 = V.jofa := rfl
  have e18 : V.hv 18 = V.pj := rfl
  have e14 : V.hv 14 = V.nt := rfl
  have e10 : V.hv 10 = V.inv := rfl
  have e7 : V.hv 7 = V.nr := rfl
  have e9 : V.hv 9 = V.sl := rfl
  have e8 : V.hv 8 = V.np := rfl
  have hpj : ∀ c ≤ V.nt, μ (V.hv 18 + c) = (sr2lake3Off (sr2lkrtaCJ g V) c : ℤ) ∧ V.hv 18 + c < PB ∧
      (V.hv 18 + c < V.hv 25 ∨ V.hv 25 + sr2lake3Off (sr2lkrtaCJ g V) V.nt ≤ V.hv 18 + c) :=
    fun c hc => ⟨by rw [e18]; exact hT.2.2.2.2.1 c hc, by omega, by omega⟩
  have hslpos : 0 < V.sl := by rw [hsl]; exact Nat.succ_pos _
  have hSLl := hNB.sm.2.2
  have hinv' : ∀ s < V.hv 9, ∀ a < nP, μ (V.hv 10 + (s * nP + a)) = (sr2lake3InvM π numJ s a : ℤ) ∧
      V.hv 10 + (s * nP + a) < PB ∧ (V.hv 10 + (s * nP + a) < V.hv 25 ∨
        V.hv 25 + sr2lake3Off (sr2lkrtaCJ g V) V.nt ≤ V.hv 10 + (s * nP + a)) := by
    intro s hs a ha
    rw [e9] at hs
    refine ⟨by rw [e10]; have := hinv s hs a (by omega); rwa [hnp] at this, ?_, ?_⟩
    · have : s * nP + a < V.sl * V.np := by
        rw [hnp]; calc s * nP + a < (s + 1) * nP := by nlinarith
          _ ≤ V.sl * nP := Nat.mul_le_mul_right _ hs
      rw [e10]; omega
    · have : s * nP + a < V.sl * V.np := by
        rw [hnp]; calc s * nP + a < (s + 1) * nP := by nlinarith
          _ ≤ V.sl * nP := Nat.mul_le_mul_right _ hs
      rw [e10, e25]; omega
  have M := sr2lkrta_jofa_meets (d := d + 1) (hv := V.hv) (tr := sr2lvlTrip g) (y := sr2lkrtaCJ g V)
    (H := H) (PB := PB) (D := D) (B := B) hx.jofap hx.jofaq hx.div hx.pow hx.log π hI.ok
    (by rw [e25]; exact hlay) hI.hw (fun τ hτ => by
      have := sr2lkrta_trip_bd g hI.ok (τ := τ) (by rw [← hI.nt]; exact hτ)
      exact lt_of_lt_of_le this.2.2 (Nat.pow_le_pow_right (by norm_num) (by omega)))
    hpj hinv' (by rw [e8]; exact hnp) e14 (by rw [e9]; exact hslpos) (by rw [e25]; exact hAP)
    (by unfold sr2lkrtaDDC at hD; omega) hsp (by omega)
    ⟨by rw [e7]; exact hNB.sm.1, hnp ▸ hNB.sm.2.1, by rw [e9]; exact hNB.sm.2.2⟩
    ⟨hNB.big.1, hNB.big.2.1, by simp only [Sr2lkrtaW.hv_10]; omega, hNB.big.2.2⟩
    hNB.vo.2 (by omega) (by rw [← hnj]; exact hNB.nj) (by omega) hNB.w
  exact M.mono (sr2lkrta_fillT_mono _ (le_refl _)) fun r μ' h => h

set_option maxHeartbeats 4000000 in
/-- The INV zero fill. -/
theorem sr2lkrtaS_inv0_w {lim : Limits} {P : Program} {x : Sr2lkrtaIx} {d : ℕ}
    (hx : Sr2lkrtaIxAt P x) {μ : ℕ → ℤ} {g : Sr2lvgPar} {V : Sr2lkrtaW} {H PG PB D B : ℕ}
    (hd : d + 3 < lim.depth) (hI : Sr2lkrtaBase lim μ g V H PG PB) (hNB : Sr2lkrtaNB lim g V B)
    (hD : sr2lkrtaDDC ≤ D) (hsp : PB + D ≤ lim.space) :
    Meets lim P x.inv0.p (d + 1) [(V.inv : ℤ), ((V.sl * V.np : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lkrtaFT B (V.sl * V.np)) fun r μ' => r = 0 ∧ (∀ i < V.sl * V.np, μ' (V.inv + i) = 0) ∧
        ∀ z < PB, (z < V.inv ∨ V.inv + V.sl * V.np ≤ z) → μ' z = μ z := by
  have hpg := hI.pg
  have had := hI.ad
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hNB.w
  exact sr2lkrta_inv0_meets (d := d + 1) (B := B) hx.inv0p hx.inv0q hx.div hx.pow hx.log
    (by omega) (by unfold sr2lkrtaDDC at hD; omega) hsp hsw (by omega)

set_option maxHeartbeats 4000000 in
/-- The INV scatter. -/
theorem sr2lkrtaS_inv_w {lim : Limits} {P : Program} {x : Sr2lkrtaIx} {d : ℕ}
    (hx : Sr2lkrtaIxAt P x) {μ : ℕ → ℤ} {g : Sr2lvgPar} {V : Sr2lkrtaW} {H PG PB D B : ℕ}
    {numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (hd : d + 3 < lim.depth) (hI : Sr2lkrtaBase lim μ g V H PG PB) (hNB : Sr2lkrtaNB lim g V B)
    (hnj : V.nj = numJ) (hnp : V.np = nP) (hsl : V.sl = sr2lvgSL numJ nP)
    (hpool : ∀ j (hj : j < numJ), μ (V.pa + j) = ((π ⟨j, hj⟩).val : ℤ) ∧ V.pa + j < PB ∧
      (V.pa + j < V.inv ∨ V.inv + V.sl * V.np ≤ V.pa + j))
    (hz : ∀ i < V.sl * V.np, μ (V.inv + i) = 0)
    (hD : sr2lkrtaDDC ≤ D) (hsp : PB + D ≤ lim.space) :
    Meets lim P x.inv.p (d + 1) [(V.inv : ℤ), (numJ : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lkrtaFT B numJ) fun r μ' => r = 0 ∧
        (∀ s < V.sl, ∀ a < V.np, μ' (V.inv + (s * V.np + a)) = (sr2lake3InvM π numJ s a : ℤ)) ∧
        ∀ z < PB, (z < V.inv ∨ V.inv + V.sl * V.np ≤ z) → μ' z = μ z := by
  have hpg := hI.pg
  have had := hI.ad
  have e10 : V.hv 10 = V.inv := rfl
  have e9 : V.hv 9 = V.sl := rfl
  have e8 : V.hv 8 = V.np := rfl
  have e27 : V.hv 27 = V.nj := rfl
  have e21 : V.hv 21 = V.pa := rfl
  have M := sr2lkrta_inv_meets (d := d + 1) (hv := V.hv) (H := H) (PB := PB) (D := D) (B := B)
    hx.invp hx.invq hx.div hx.pow hx.log π
    (fun s hs => ⟨hI.hd s hs, by omega, Or.inl (by rw [e10]; omega), hI.hw s hs⟩)
    (by rw [e8]; exact hnp) (by rw [e9]; exact hsl) (by rw [e27]; exact hnj)
    (fun j hj => by
      obtain ⟨a, b, c⟩ := hpool j hj
      refine ⟨by rw [e21]; exact a, by rw [e21]; exact b, by rw [e21, e10, e9, e8]; exact c⟩)
    (fun i hi => by rw [e10]; rw [e9, e8] at hi; exact hz i hi)
    (by rw [e10, e9, e8]; omega) (by unfold sr2lkrtaDDC at hD; omega) hsp (by omega)
    (by rw [← hnj]; exact hNB.nj) (by rw [← hnp]; exact hNB.sm.2.1) hNB.w
  rw [e10, e9, e8] at M
  exact M.mono le_rfl fun r μ' h => h

set_option maxHeartbeats 4000000 in
/-- The TT fill. -/
theorem sr2lkrtaS_tt_w {lim : Limits} {P : Program} {x : Sr2lkrtaIx} {d : ℕ}
    (hx : Sr2lkrtaIxAt P x) {μ : ℕ → ℤ} {g : Sr2lvgPar} {V : Sr2lkrtaW} {H PG PB D B TT : ℕ}
    (hd : d + 3 < lim.depth) (hI : Sr2lkrtaBase lim μ g V H PG PB) (hT : Sr2lkrtaTabsB μ g V)
    (hNB : Sr2lkrtaNB lim g V B)
    (hA : V.ps + V.nt + 1 ≤ TT ∨ TT + 8 * V.nt ≤ PG) (hAP : TT + 8 * V.nt ≤ PB)
    (hv24 : V.vofa + sr2lake3Off (sr2lkrtaCR g V) V.nt ≤ PB)
    (hv25 : V.jofa + sr2lake3Off (sr2lkrtaCJ g V) V.nt ≤ PB)
    (hv26 : V.siga + V.nt * V.nb ≤ PB)
    (hD : sr2lkrtaDDC ≤ D) (hsp : PB + D ≤ lim.space) :
    Meets lim P x.tt.p (d + 1) [(TT : ℤ), ((8 * V.nt : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lkrtaFT B (8 * V.nt)) fun r μ' => r = 0 ∧
        (∀ τ < V.nt, μ' (TT + 8 * τ) = 0 ∧ μ' (TT + 8 * τ + 1) = (sr2lkrtaCR g V τ : ℤ) ∧
          μ' (TT + 8 * τ + 2) = (sr2lkrtaCJ g V τ : ℤ) ∧
          μ' (TT + 8 * τ + 3) = ((V.vofa + sr2lake3Off (sr2lkrtaCR g V) τ : ℕ) : ℤ) ∧
          μ' (TT + 8 * τ + 4) = ((V.jofa + sr2lake3Off (sr2lkrtaCJ g V) τ : ℕ) : ℤ) ∧
          μ' (TT + 8 * τ + 5) = ((V.siga + V.nb * τ : ℕ) : ℤ) ∧ μ' (TT + 8 * τ + 6) = (V.nb : ℤ) ∧
          μ' (TT + 8 * τ + 7) = (sr2lake3Off (sr2lkrtaCRJ g V) τ : ℤ)) ∧
        ∀ z < PB, (z < TT ∨ TT + 8 * V.nt ≤ z) → μ' z = μ z := by
  have hdis := sr2lkrtaS_hdr_dis hI hA
  have hpg := hI.pg
  have had := hI.ad
  have hn := hNB.nt
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hNB.w
  have hpow8 : 2 ^ B * 2 ^ B ≤ 2 ^ (2 * B + 8) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hwd : ∀ m : ℕ, m ≤ 2 ^ B * 2 ^ B → (m : ℤ) ≤ lim.word := fun m hm =>
    le_trans (by exact_mod_cast (show m ≤ 2 ^ (2 * B + 8) + lim.space by omega)) hNB.w
  have hB1 : 2 ^ B ≤ 2 ^ B * 2 ^ B := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos B)
  have hsp1 : ∀ m : ℕ, m ≤ PB → (m : ℤ) ≤ lim.word := fun m hm =>
    le_trans (by exact_mod_cast (show m ≤ lim.space by omega)) hsw
  have hCR : ∀ τ ≤ V.nt, sr2lake3Off (sr2lkrtaCR g V) τ ≤ sr2lake3Off (sr2lkrtaCR g V) V.nt :=
    fun τ hτ => sum_le_sum_of_subset (range_subset_range.2 hτ)
  have hCJ : ∀ τ ≤ V.nt, sr2lake3Off (sr2lkrtaCJ g V) τ ≤ sr2lake3Off (sr2lkrtaCJ g V) V.nt :=
    fun τ hτ => sum_le_sum_of_subset (range_subset_range.2 hτ)
  have hCRJ : ∀ τ ≤ V.nt, sr2lake3Off (sr2lkrtaCRJ g V) τ ≤ sr2lake3Off (sr2lkrtaCRJ g V) V.nt :=
    fun τ hτ => sum_le_sum_of_subset (range_subset_range.2 hτ)
  have hCRb : ∀ j < V.nt, sr2lkrtaCR g V j ≤ sr2lake3Off (sr2lkrtaCR g V) V.nt := fun j hj =>
    single_le_sum (f := sr2lkrtaCR g V) (fun _ _ => Nat.zero_le _) (mem_range.2 hj)
  have hCJb : ∀ j < V.nt, sr2lkrtaCJ g V j ≤ sr2lake3Off (sr2lkrtaCJ g V) V.nt := fun j hj =>
    single_le_sum (f := sr2lkrtaCJ g V) (fun _ _ => Nat.zero_le _) (mem_range.2 hj)
  have hvo1 := hNB.vo.1
  have hvo2 := hNB.vo.2
  have hcrj := hNB.crj
  have e15 : V.hv 15 = V.crt := rfl
  have e16 : V.hv 16 = V.cjt := rfl
  have e17 : V.hv 17 = V.pv := rfl
  have e18 : V.hv 18 = V.pj := rfl
  have e19 : V.hv 19 = V.ps := rfl
  have e22 : V.hv 22 = V.nb := rfl
  have e24 : V.hv 24 = V.vofa := rfl
  have e25 : V.hv 25 = V.jofa := rfl
  have e26 : V.hv 26 = V.siga := rfl
  have M := sr2lkrta_tt_meets (d := d + 1) (hv := V.hv) (x := sr2lkrtaCR g V) (y := sr2lkrtaCJ g V)
    (pv := sr2lake3Off (sr2lkrtaCR g V)) (pj := sr2lake3Off (sr2lkrtaCJ g V))
    (ps := sr2lake3Off (sr2lkrtaCRJ g V)) (H := H) (PB := PB) (D := D) (B := B) (nT := V.nt)
    hx.ttp hx.ttq hx.div hx.pow hx.log
    (fun s hs => ⟨hI.hd s hs, by omega, by have := hdis s hs; rw [mul_comm] at this ⊢ <;> omega, hI.hw s hs⟩)
    (fun s hs τ hτ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> refine ⟨by omega, by omega⟩)
    (fun τ hτ => ⟨by rw [e15]; exact hT.2.1 τ hτ, by rw [e16]; exact hT.2.2.1 τ hτ,
      by rw [e17]; exact hT.2.2.2.1 τ hτ.le, by rw [e18]; exact hT.2.2.2.2.1 τ hτ.le,
      by rw [e19]; exact hT.2.2.2.2.2 τ hτ.le⟩)
    (fun τ hτ => ⟨hsp1 _ (by rw [e24]; have := hCR τ hτ.le; omega),
      hsp1 _ (by rw [e25]; have := hCJ τ hτ.le; omega),
      hsp1 _ (by rw [e26, e22]; have := Nat.mul_le_mul_left V.nb hτ.le; rw [mul_comm V.nb V.nt] at this; omega),
      hwd _ (by have := hCRb τ hτ; omega), hwd _ (by have := hCJb τ hτ; omega),
      hwd _ (by have := hCRJ τ hτ.le; omega)⟩)
    hAP (by unfold sr2lkrtaDDC at hD; omega) hsp (by omega) (by omega) hNB.w
  exact M.mono (sr2lkrta_fillT_mono _ (le_refl _)) fun r μ' ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩

end APSPResearch.Modular.SharedRows

end
end

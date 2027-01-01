module

public import Submission.M10
public import Submission.M109
public import Submission.M111
public import Submission.M119
public import Submission.M129
public import Submission.M13
public import Submission.M134
public import Submission.M136
public import Submission.M137
public import Submission.M139
public import Submission.M140
public import Submission.M167
public import Submission.M171
public import Submission.M172
public import Submission.M197
public meta import Submission.M3
public import Submission.M34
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
# Shared-rows 2.8532298: kind RAM library, the core's 9-word edge table (`ModSr2LayKindRamLibTupsAdV`)

Prefix `sr2lkrta`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 16000000 in
/-- **The E9 rule**, with the slot words bounded by `S` (not by `B`). -/
theorem sr2lkrta_e9E {H EDG SB ER CJ EN POOL nP nE i B : ℕ} (ed : ℕ → ℕ → ℕ)
    (sb cj er en pool : ℕ → ℕ)
    (hH : ∀ s < 7, ν (H + s) = (([EDG, SB, ER, CJ, EN, POOL, nP] : List ℕ).getD s 0 : ℤ) ∧
      H + s < PB)
    (hPS : PB ≤ S) (hi : i < nE * 9)
    (hed : ∀ q < nE, ∀ t < 5, ν (EDG + 1 + 5 * q + t) = (ed q t : ℤ) ∧
      EDG + 1 + 5 * q + t < PB ∧ ed q t ≤ B)
    (hsb : ∀ q < nE, ν (SB + ed q 4) = (sb (ed q 4) : ℤ) ∧ SB + ed q 4 < PB)
    (hcj : ∀ q < nE, ν (CJ + ed q 4) = (cj (ed q 4) : ℤ) ∧ CJ + ed q 4 < PB)
    (her : ∀ q < nE, ν (ER + q) = (er q : ℤ) ∧ ER + q < PB)
    (hen : ∀ q < nE, ν (EN + q) = (en q : ℤ) ∧ EN + q < PB)
    (hpl : ∀ q < nE, ν (POOL + ed q 1) = (pool (ed q 1) : ℤ) ∧ POOL + ed q 1 < PB)
    (hB : ∀ q < nE, sb (ed q 4) + er q * cj (ed q 4) + en q ≤ S ∧ er q ≤ S ∧ cj (ed q 4) ≤ S ∧
      ed q 0 * nP + pool (ed q 1) ≤ B ∧ ed q 2 * nP + ed q 3 ≤ B)
    (hnP : nP ≤ B) (hW : ((S + 16 * (B + i + 20) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lake3E9E [H, PB, i]
      (sr2lake3E9V ed sb cj er en pool nP (i / 9) (i % 9)) (sr2lake3E9T i + 80 * 7) := by
  have hWn : ∀ x : ℕ, x ≤ S + 16 * (B + i + 20) → (x : ℤ) ≤ W := fun x hx =>
    le_trans (Int.ofNat_le.mpr hx) hW
  have hSW : (S : ℤ) ≤ W := hWn S (by omega)
  obtain ⟨hq, hf, -⟩ := sr2lake3g_divmod (n := nE) (m := 9) hi
  have hqi : i / 9 ≤ i := Nat.div_le_self _ _
  generalize hqd : i / 9 = q at hq hqi
  generalize hfd : i % 9 = f at hf
  obtain ⟨b1, b1r, b1c, b2, b3⟩ := hB q hq
  have he0 := hed q hq 0 (by norm_num)
  have he1 := hed q hq 1 (by norm_num)
  have he2 := hed q hq 2 (by norm_num)
  have he3 := hed q hq 3 (by norm_num)
  have he4 := hed q hq 4 (by norm_num)
  have hs := hsb q hq; have hc := hcj q hq; have hr := her q hq; have hn := hen q hq
  have hp := hpl q hq
  have hHS : H + 7 ≤ S := by have := (hH 6 (by norm_num)).2; omega
  refine pre (kH := 0) (H := H) (fun s => ([EDG, SB, ER, CJ, EN, POOL, nP] : List ℕ).getD s 0)
    hSW 7 0 [H, PB, i] (by simp) rfl (by simpa using hHS) (fun s hs' => ?_) ?_
  · obtain ⟨h1, h2⟩ := hH s hs'
    refine ⟨by simpa using h1, Or.inl (by simpa using h2), hWn _ ?_⟩
    simp only [Nat.zero_add]
    have := hs.2; have := hc.2; have := hr.2; have := hn.2; have := hp.2; have := he0.2.1
    interval_cases s <;> simp <;> omega
  have he : [H, PB, i] ++ (List.range 7).map
      (fun s => ([EDG, SB, ER, CJ, EN, POOL, nP] : List ℕ).getD (0 + s) 0) =
      [H, PB, i, EDG, SB, ER, CJ, EN, POOL, nP] := by simp [List.range_succ]
  rw [he]
  have V : ∀ (e : List ℕ) (k y : ℕ), k < e.length → e.getD k 0 = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (.v k) e y 15 := fun e k y h1 h2 h3 => vat h1 h2 h3
  have C : ∀ (e : List ℕ) (m : ℕ), m ≤ 9 → Sr2lnkrexG W S PB D ν (.c m) e m 10 := fun e m hm =>
    c (hWn m (by omega))
  set E10 := [H, PB, i, EDG, SB, ER, CJ, EN, POOL, nP] with hE10
  have dq := ldiv (ℓ := 10) (by rw [hE10]; rfl) (V E10 2 i (by rw [hE10]; simp) (by rw [hE10]; rfl)
    (hWn i (by omega))) (C (E10 ++ [i]) 9 le_rfl) (by norm_num) (hWn _ (by omega))
  rw [hqd] at dq
  have df := lmd (ℓ := 11) (by rw [hE10]; rfl)
    (V (E10 ++ [q]) 2 i (by rw [hE10]; simp) (by rw [hE10]; rfl) (hWn i (by omega)))
    (C (E10 ++ [q] ++ [i]) 9 le_rfl) (by norm_num) (hWn _ (by omega))
  rw [hfd] at df
  set E12 := E10 ++ [q] ++ [f] with hE12
  have hb := add (V E12 3 EDG (by rw [hE12, hE10]; simp) (by rw [hE12, hE10]; rfl)
      (hWn EDG (by omega)))
    (add (C E12 1 (by norm_num)) (mul (C E12 5 (by norm_num))
      (V E12 10 q (by rw [hE12, hE10]; simp) (by rw [hE12, hE10]; rfl) (hWn q (by omega)))
      (hWn (5 * q) (by omega))) (hWn (1 + 5 * q) (by omega))) (hWn _ (by omega))
  rw [← Nat.add_assoc] at hb
  set E13 := E12 ++ [EDG + 1 + 5 * q] with hE13
  have hl13 : E13.length = 13 := by rw [hE13, hE12, hE10]; rfl
  have g11 : E13.getD 11 0 = f := by rw [hE13, hE12, hE10]; rfl
  have g12 : E13.getD 12 0 = EDG + 1 + 5 * q := by rw [hE13, hE12, hE10]; rfl
  have vf := V E13 11 f (by omega) g11 (hWn f (by omega))
  have vb := V E13 12 _ (by omega) g12 (hWn _ (by omega))
  -- word t of the edge
  have LD : ∀ t < 5, ∀ (o : Sr2lnkrexE), Sr2lnkrexG W S PB D ν o E13 t 15 →
      Sr2lnkrexG W S PB D ν (.ld (.add (.v 12) o)) E13 (ed q t) 65 := by
    intro t ht o ho
    obtain ⟨a1, a2, a3⟩ := hed q hq t ht
    exact ldv (add vb ho (hWn _ (by omega))) (by omega) (Or.inl a2) a1 (hWn _ (by omega))
  have Ct : ∀ t ≤ 9, Sr2lnkrexG W S PB D ν (.c t) E13 t 15 := fun t ht =>
    (C E13 t ht).mono (by omega)
  -- f < 4
  have w03 : f < 4 → Sr2lnkrexG W S PB D ν (.ld (.add (.v 12) (.v 11))) E13 (ed q f) 65 :=
    fun h => LD f (by omega) _ vf
  -- f = 4: the slot
  have l4 := LD 4 (by norm_num) _ (Ct 4 (by norm_num))
  set E14 := E13 ++ [ed q 4] with hE14
  have G14 : ∀ k < 13, E14.getD k 0 = E13.getD k 0 := fun k hk =>
    sr2lnkrexm_getD_left _ (by omega)
  have g13 : E14.getD 13 0 = ed q 4 := by rw [hE14]; simp [hl13]
  have hl14 : E14.length = 14 := by rw [hE14]; simp [hl13]
  have v13 := V E14 13 (ed q 4) (by omega) g13 (hWn _ (by omega))
  have vk : ∀ k y, k < 13 → E13.getD k 0 = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (.v k) E14 y 15 := fun k y hk e hy =>
    V E14 k y (by omega) (by rw [G14 k hk]; exact e) hy
  have g4 : E13.getD 4 0 = SB := by rw [hE13, hE12, hE10]; rfl
  have g5 : E13.getD 5 0 = ER := by rw [hE13, hE12, hE10]; rfl
  have g6 : E13.getD 6 0 = CJ := by rw [hE13, hE12, hE10]; rfl
  have g7 : E13.getD 7 0 = EN := by rw [hE13, hE12, hE10]; rfl
  have g8 : E13.getD 8 0 = POOL := by rw [hE13, hE12, hE10]; rfl
  have g9 : E13.getD 9 0 = nP := by rw [hE13, hE12, hE10]; rfl
  have g10 : E13.getD 10 0 = q := by rw [hE13, hE12, hE10]; rfl
  have hsbB : sb (ed q 4) ≤ S := by omega
  have henB : en q ≤ S := by omega
  have hrcB : er q * cj (ed q 4) ≤ S := by omega
  have ls := ldv (add (vk 4 SB (by norm_num) g4 (hWn SB (by omega))) v13 (hWn _ (by omega)))
    (by omega) (Or.inl hs.2) hs.1 (hWn _ (by omega))
  have lr := ldv (add (vk 5 ER (by norm_num) g5 (hWn ER (by omega)))
    (vk 10 q (by norm_num) g10 (hWn q (by omega))) (hWn _ (by omega)))
    (by omega) (Or.inl hr.2) hr.1 (hWn (er q) (by omega))
  have lc := ldv (add (vk 6 CJ (by norm_num) g6 (hWn CJ (by omega))) v13 (hWn _ (by omega)))
    (by omega) (Or.inl hc.2) hc.1 (hWn _ (by omega))
  have ln := ldv (add (vk 7 EN (by norm_num) g7 (hWn EN (by omega)))
    (vk 10 q (by norm_num) g10 (hWn q (by omega))) (hWn _ (by omega)))
    (by omega) (Or.inl hn.2) hn.1 (hWn (en q) (by omega))
  have sl := add (add ls (mul lr lc (hWn _ (by omega))) (hWn _ (by omega))) ln (hWn _ (by omega))
  rw [hE14] at sl
  have w4 := lett l4 sl
  -- f = 7, 8
  have hb0 := hed q hq 0 (by norm_num)
  have ld0 := ldv vb (by omega) (Or.inl (by simpa using hb0.2.1)) (by simpa using hb0.1)
    (hWn _ (by omega))
  have v9 := V E13 9 nP (by omega) g9 (hWn nP (by omega))
  have v8 := V E13 8 POOL (by omega) g8 (hWn POOL (by omega))
  have l1 := LD 1 (by norm_num) _ (Ct 1 (by norm_num))
  have lp := ldv (add v8 l1 (hWn _ (by omega))) (by omega) (Or.inl hp.2) hp.1 (hWn _ (by omega))
  have w7 := add (mul ld0 v9 (hWn _ (by omega))) lp (hWn _ (by omega))
  have w8 := add (mul (LD 2 (by norm_num) _ (Ct 2 (by norm_num))) v9 (hWn _ (by omega)))
    (LD 3 (by norm_num) _ (Ct 3 (by norm_num))) (hWn _ (by omega))
  have w78 := (eq vf (Ct 7 (by norm_num)) (fun _ => w7) (fun _ => w8)).mono (t' := 300)
    (by rw [max_def]; split_ifs <;> omega)
  have w5 := (lt vf (Ct 7 (by norm_num)) (fun _ => Ct 0 (by norm_num)) (fun _ => w78)).mono
    (t' := 350) (by rw [max_def]; split_ifs <;> omega)
  have w45 := (eq vf (Ct 4 (by norm_num)) (fun _ => w4) (fun _ => w5)).mono (t' := 500)
    (by rw [max_def]; split_ifs <;> omega)
  have w := (lt vf (Ct 4 (by norm_num)) w03 (fun _ => w45)).mono (t' := 560)
    (by rw [max_def]; split_ifs <;> omega)
  have hv : sr2lake3E9V ed sb cj er en pool nP q f = (if f < 4 then ed q f else
      if f = 4 then sb (ed q 4) + er q * cj (ed q 4) + en q else if f < 7 then 0 else
      if f = 7 then ed q 0 * nP + pool (ed q 1) else ed q 2 * nP + ed q 3) := rfl
  rw [hv]
  refine (lett dq (lett df (lett hb w))).mono ?_
  unfold sr2lake3E9T
  have : sr2lnkrexmLdT q 9 ≤ sr2lnkrexmLdT i 9 := sr2lnkrexm_ldT_mono' hqi
  omega

end Sr2lnkrexG

/-- `x` is a read of a fill writing `[A, A + n)` below `PB`. -/
def Sr2lkrtaRd (PB A n x : ℕ) : Prop := x < PB ∧ (x < A ∨ A + n ≤ x)

set_option maxHeartbeats 4000000 in
/-- **The E9 fill**: `A[i] = sr2lake3E9V … (i / 9) (i % 9)` for `i < 9 nE`. -/
theorem sr2lkrta_e9_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3E9E))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ}
    {A H PB D nE B EDG SB ER CJ EN POOL nP : ℕ} (ed : ℕ → ℕ → ℕ) (sb cj er en pool : ℕ → ℕ)
    (hH : ∀ s < 7, μ (H + s) = (([EDG, SB, ER, CJ, EN, POOL, nP] : List ℕ).getD s 0 : ℤ) ∧
      Sr2lkrtaRd PB A (nE * 9) (H + s))
    (hAP : A + nE * 9 ≤ PB) (hD : 3 + sr2lnkrexDep sr2lake3E9E ≤ D)
    (hsp : PB + D ≤ lim.space) (hd : d + 1 < lim.depth)
    (hed : ∀ q < nE, ∀ t < 5, μ (EDG + 1 + 5 * q + t) = (ed q t : ℤ) ∧
      Sr2lkrtaRd PB A (nE * 9) (EDG + 1 + 5 * q + t) ∧ ed q t ≤ B)
    (hsb : ∀ q < nE, μ (SB + ed q 4) = (sb (ed q 4) : ℤ) ∧ Sr2lkrtaRd PB A (nE * 9) (SB + ed q 4))
    (hcj : ∀ q < nE, μ (CJ + ed q 4) = (cj (ed q 4) : ℤ) ∧ Sr2lkrtaRd PB A (nE * 9) (CJ + ed q 4))
    (her : ∀ q < nE, μ (ER + q) = (er q : ℤ) ∧ Sr2lkrtaRd PB A (nE * 9) (ER + q))
    (hen : ∀ q < nE, μ (EN + q) = (en q : ℤ) ∧ Sr2lkrtaRd PB A (nE * 9) (EN + q))
    (hpl : ∀ q < nE, μ (POOL + ed q 1) = (pool (ed q 1) : ℤ) ∧
      Sr2lkrtaRd PB A (nE * 9) (POOL + ed q 1))
    (hB : ∀ q < nE, sb (ed q 4) + er q * cj (ed q 4) + en q ≤ lim.space ∧ er q ≤ lim.space ∧
      cj (ed q 4) ≤ lim.space ∧ ed q 0 * nP + pool (ed q 1) ≤ B ∧ ed q 2 * nP + ed q 3 ≤ B)
    (hnP : nP ≤ B) (hW : ((lim.space + 16 * (B + nE * 9 + 20) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(A : ℤ), ((nE * 9 : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lake3FillT (nE * 9) (sr2lake3E9T (nE * 9) + 80 * 7 + 40)) fun r μ' => r = 0 ∧
        (∀ i < nE * 9, μ' (A + i) = (sr2lake3E9V ed sb cj er en pool nP (i / 9) (i % 9) : ℤ)) ∧
        ∀ x < PB, (x < A ∨ A + nE * 9 ≤ x) → μ' x = μ x := by
  have hsw : (lim.space : ℤ) ≤ lim.word := le_trans (by push_cast; omega) hW
  refine sr2lake3FillX_meets hp hq hdiv hpow hlog
    (fun i => sr2lake3E9V ed sb cj er en pool nP (i / 9) (i % 9)) hAP hD hsp hsw hd
    fun i hi μc h1 h2 => ?_
  have rd : ∀ x (y : ℤ), μ x = y → Sr2lkrtaRd PB A (nE * 9) x →
      sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc x = y ∧ x < PB := fun x y e ⟨h3, h4⟩ =>
    ⟨by rw [sr2lake3_edIn_lt h3, h2 x h3 (by omega), e], h3⟩
  have R := Sr2lnkrexG.sr2lkrta_e9E (D := D) (S := lim.space) (W := lim.word) (H := H) (EDG := EDG)
    (SB := SB) (ER := ER) (CJ := CJ) (EN := EN) (POOL := POOL) (nP := nP) (nE := nE) (i := i)
    (B := B) ed sb cj er en pool
    (fun s hs => rd _ _ (hH s hs).1 (hH s hs).2) (by omega) hi
    (fun q hq t ht => ⟨(rd _ _ (hed q hq t ht).1 (hed q hq t ht).2.1).1,
      (rd _ _ (hed q hq t ht).1 (hed q hq t ht).2.1).2, (hed q hq t ht).2.2⟩)
    (fun q hq => rd _ _ (hsb q hq).1 (hsb q hq).2) (fun q hq => rd _ _ (hcj q hq).1 (hcj q hq).2)
    (fun q hq => rd _ _ (her q hq).1 (her q hq).2) (fun q hq => rd _ _ (hen q hq).1 (hen q hq).2)
    (fun q hq => rd _ _ (hpl q hq).1 (hpl q hq).2) hB hnP
    (le_trans (by exact_mod_cast (show lim.space + 16 * (B + i + 20) ≤
      lim.space + 16 * (B + nE * 9 + 20) by omega)) hW)
  refine R.mono ?_
  unfold sr2lake3E9T
  have : sr2lnkrexmLdT i 9 ≤ sr2lnkrexmLdT (nE * 9) 9 := sr2lnkrexm_ldT_mono' hi.le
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
# Shared-rows 2.8532298: kind RAM library, glue for the adapter fills (`ModSr2LayKindRamLibTupsAdG`)

Prefix `sr2lkrta`. Every fill of the adapter evaluates `sr2lake3Pre 0 0 sr2lkrtaK b` at
`[H, PB, i]`: the body `b` runs at `sr2lkrtaE0 H PB i hv ++ temps`, where header word `s` is
`hv s` at level `3 + s` (`sr2lkrta_e0_getD`). The header layout (`sr2lkrtaK = 28` words):

`0 SFT, 1 SOT, 2 NF, 3 NO, 4 nK, 5 FF, 6 FO, 7 numR, 8 nP, 9 SL, 10 INV, 11 LT, 12 TOFF,
13 NPR (= 2^nK·2^nK), 14 nT, 15 CRT, 16 CJT, 17 PV, 18 PJ, 19 PS, 20 EDG, 21 PA, 22 nb,
23 SIGT, 24 VOFA, 25 JOFA, 26 SIGA, 27 numJ`.

* `sr2lkrta_hdr`: the common header facts `Sr2lnkrexG.Sr2lkrtaHdr` at `sr2lkrtaE0 … ++ xs`.
* **`sr2lkrta_H_of`**: the label hypotheses `Sr2lkrtaH` for the rows `SFT + λᵢ·NF`,
  `SOT + λᵢ·NO` from the membership tables of `Sr2lkrlParAt` (as seen by the expression).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The number of header words. -/
def sr2lkrtaK : ℕ := 28

/-- The environment of a fill body. -/
def sr2lkrtaE0 (H PB i : ℕ) (hv : ℕ → ℕ) : List ℕ :=
  [H, PB, i] ++ (List.range sr2lkrtaK).map fun s => hv (0 + s)

theorem sr2lkrta_e0_len (H PB i : ℕ) (hv : ℕ → ℕ) : (sr2lkrtaE0 H PB i hv).length = 31 := by
  simp [sr2lkrtaE0, sr2lkrtaK]

theorem sr2lkrta_e0_getD (H PB i : ℕ) (hv : ℕ → ℕ) (xs : List ℕ) {s : ℕ} (hs : s < 28) :
    (sr2lkrtaE0 H PB i hv ++ xs).getD (3 + s) 0 = hv s := by
  rw [sr2lnkrexm_getD_left _ (by rw [sr2lkrta_e0_len]; omega)]
  unfold sr2lkrtaE0
  rw [show 3 + s = [H, PB, i].length + s by simp, sr2lnkrexm_getD_app]
  rw [List.getD_eq_getElem _ _ (by simp [sr2lkrtaK]; omega)]
  simp

theorem sr2lkrta_e0_getD01 (H PB i : ℕ) (hv : ℕ → ℕ) (xs : List ℕ) :
    (sr2lkrtaE0 H PB i hv ++ xs).getD 0 0 = H ∧ (sr2lkrtaE0 H PB i hv ++ xs).getD 1 0 = PB ∧
      (sr2lkrtaE0 H PB i hv ++ xs).getD 2 0 = i := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [sr2lnkrexm_getD_left _ (by rw [sr2lkrta_e0_len]; omega)]; rfl)

theorem sr2lkrta_hdr {H PB i : ℕ} {hv : ℕ → ℕ} (xs : List ℕ) {g : Sr2lvgPar}
    (h0 : hv 2 = g.NF ∧ hv 3 = g.NO ∧ hv 4 = g.nK ∧ hv 5 = g.FF ∧ hv 6 = g.FO) :
    Sr2lnkrexG.Sr2lkrtaHdr (sr2lkrtaE0 H PB i hv ++ xs) g (hv 0) (hv 1) (hv 7) (hv 8) (hv 9)
      (hv 10) (hv 11) := by
  obtain ⟨a, b, c, d, e⟩ := h0
  have G := fun s (hs : s < 28) => sr2lkrta_e0_getD H PB i hv xs hs
  exact ⟨by simp [sr2lkrta_e0_len]; omega, G 0 (by omega), G 1 (by omega), by rw [G 2 (by omega), a],
    by rw [G 3 (by omega), b], by rw [G 4 (by omega), c], by rw [G 5 (by omega), d],
    by rw [G 6 (by omega), e], G 7 (by omega), G 8 (by omega), G 9 (by omega),
    G 10 (by omega), G 11 (by omega)⟩

theorem sr2lkrta_mem_toNat (T : Finset ℕ) (s : ℕ) :
    (((sr2lkreM T s).toNat : ℕ) : ℤ) = sr2lkrlMem T s := by
  unfold sr2lkreM sr2lkrlMem
  by_cases h : s ∈ T <;> simp [h]

/-- The membership tables as an expression sees them. -/
def Sr2lkrtaTabs (S PB D : ℕ) (ν : ℕ → ℤ) (g : Sr2lvgPar) (SFT SOT : ℕ) : Prop :=
  (∀ l < 2 ^ g.nK, ∀ s < g.NF, ν (SFT + l * g.NF + s) = sr2lkrlMem (g.SF l) s ∧
    SFT + l * g.NF + s < S ∧ (SFT + l * g.NF + s < PB ∨ PB + D ≤ SFT + l * g.NF + s)) ∧
  (∀ l < 2 ^ g.nK, ∀ s < g.NO, ν (SOT + l * g.NO + s) = sr2lkrlMem (g.SO l) s ∧
    SOT + l * g.NO + s < S ∧ (SOT + l * g.NO + s < PB ∨ PB + D ≤ SOT + l * g.NO + s))

/-- **The label hypotheses from the tables.** -/
theorem sr2lkrta_H_of {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {g : Sr2lvgPar} {SFT SOT l₁ l₂ B : ℕ}
    (hOK : g.OK) (hT : Sr2lkrtaTabs S PB D ν g SFT SOT) (h1 : l₁ < 2 ^ g.nK)
    (h2 : l₂ < 2 ^ g.nK) (hSW : (S : ℤ) ≤ W) (hB : g.nK + g.NF + g.NO < B)
    (hW : ((2 ^ (2 * B + 8) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG.Sr2lkrtaH W S PB D ν g l₁ l₂ (SFT + l₁ * g.NF) (SFT + l₂ * g.NF)
      (SOT + l₁ * g.NO) (SOT + l₂ * g.NO) B := by
  obtain ⟨hF, hO⟩ := hT
  refine ⟨hOK, ⟨?_, ?_, ?_, ?_⟩, hSW, hB, hW⟩ <;> intro s hs
  · obtain ⟨a, b, c⟩ := hF l₁ h1 s hs; exact ⟨by rw [a, sr2lkrta_mem_toNat], b, c⟩
  · obtain ⟨a, b, c⟩ := hF l₂ h2 s hs; exact ⟨by rw [a, sr2lkrta_mem_toNat], b, c⟩
  · obtain ⟨a, b, c⟩ := hO l₁ h1 s hs; exact ⟨by rw [a, sr2lkrta_mem_toNat], b, c⟩
  · obtain ⟨a, b, c⟩ := hO l₂ h2 s hs; exact ⟨by rw [a, sr2lkrta_mem_toNat], b, c⟩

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
# Shared-rows 2.8532298: kind RAM library, the tuple loads of a fill (`ModSr2LayKindRamLibTupsAdF`)

Prefix `sr2lkrta`. `sr2lkrtaTupE ℓ kτ kx ky e` loads `(λ₁, λ₂, z)` of tuple `τ` (level `kτ`)
from the tuple table `LT` (header level 14), then runs the tuple context `sr2lkrtaCtxE` and
`e` (**`Sr2lnkrexG.sr2lkrta_tup`**).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- Load word `f` of tuple `τ` (level `kτ`) from `LT` (level 14). -/
def sr2lkrtaLdT (kτ f : ℕ) : Sr2lnkrexE := ld (add (add (v 14) (mul (c 3) (v kτ))) (c f))

/-- **The tuple loads**, the context and `e`. -/
def sr2lkrtaTupE (ℓ kτ kx ky : ℕ) (e : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lkrtaLets [sr2lkrtaLdT kτ 0, sr2lkrtaLdT kτ 1, sr2lkrtaLdT kτ 2]
    (sr2lkrtaCtxE (ℓ + 3) ℓ (ℓ + 1) (ℓ + 2) kx ky e)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem Sr2lkrtaHdr.app {env : List ℕ} {g : Sr2lvgPar} {SFT SOT numR nP SL INV LT : ℕ}
    (h : Sr2lkrtaHdr env g SFT SOT numR nP SL INV LT) (xs : List ℕ) :
    Sr2lkrtaHdr (env ++ xs) g SFT SOT numR nP SL INV LT := by
  obtain ⟨hl, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  have G : ∀ k, k ≤ 14 → (env ++ xs).getD k 0 = env.getD k 0 := fun k hk =>
    sr2lnkrexm_getD_left _ (by omega)
  exact ⟨by simp; omega, by rw [G 3 (by omega), h3], by rw [G 4 (by omega), h4],
    by rw [G 5 (by omega), h5], by rw [G 6 (by omega), h6], by rw [G 7 (by omega), h7],
    by rw [G 8 (by omega), h8], by rw [G 9 (by omega), h9], by rw [G 10 (by omega), h10],
    by rw [G 11 (by omega), h11], by rw [G 12 (by omega), h12], by rw [G 13 (by omega), h13],
    by rw [G 14 (by omega), h14]⟩

set_option maxHeartbeats 4000000 in
/-- **The tuple load rule.** -/
theorem sr2lkrta_tup {env : List ℕ} {g : Sr2lvgPar} {SFT SOT numR nP SL INV LT ℓ kτ kx ky τ x y PB'
      l₁ l₂ z M val tb : ℕ} {e : Sr2lnkrexE}
    (hH : Sr2lkrtaHdr env g SFT SOT numR nP SL INV LT) (hℓ : env.length = ℓ)
    (hk : kτ < ℓ ∧ kx < ℓ ∧ ky < ℓ) (eτ : env.getD kτ 0 = τ) (ex : env.getD kx 0 = x)
    (ey : env.getD ky 0 = y) (e1 : env.getD 1 0 = PB')
    (hT : ∀ f < 3, ν (LT + 3 * τ + f) = (([l₁, l₂, z] : List ℕ).getD f 0 : ℤ) ∧
      LT + 3 * τ + f < S ∧ (LT + 3 * τ + f < PB ∨ PB + D ≤ LT + 3 * τ + f))
    (hM : SFT ≤ S ∧ SOT ≤ S ∧ g.NF ≤ M ∧ g.NO ≤ M ∧ g.nK ≤ M ∧ g.FF ≤ M ∧ g.FO ≤ M ∧
      numR ≤ M ∧ nP ≤ M ∧ SL ≤ M ∧ INV ≤ S ∧ x ≤ M ∧ y ≤ M ∧ PB' ≤ S ∧ l₁ ≤ M ∧ l₂ ≤ M ∧
      z ≤ M ∧ 3 ≤ S)
    (hW : ((S + M * M : ℕ) : ℤ) ≤ W)
    (hb : Sr2lnkrexG W S PB D ν e
      (sr2lkrtaEnv g l₁ (SFT + l₁ * g.NF) (SFT + l₂ * g.NF) (SOT + l₁ * g.NO) (SOT + l₂ * g.NO)
        numR nP SL INV z x y PB') val tb) :
    Sr2lnkrexG W S PB D ν (sr2lkrtaTupE ℓ kτ kx ky e) env val (tb + 18 * 100 + 3 * 165) := by
  have hH' := hH
  obtain ⟨hl, -, -, -, -, -, -, -, -, -, -, -, h14⟩ := hH'
  obtain ⟨hk1, hk2, hk3⟩ := hk
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17,
    m19⟩ := hM
  have hMM : M ≤ M * M := Nat.le_mul_self M
  have hWn : ∀ a : ℕ, a ≤ S + M * M → (a : ℤ) ≤ W := fun a ha =>
    le_trans (by exact_mod_cast ha) hW
  have va : ∀ (xs : List ℕ) (k u : ℕ), k < ℓ → env.getD k 0 = u → u ≤ S + M * M →
      Sr2lnkrexG W S PB D ν (Sr2lnkrexE.v k) (env ++ xs) u 15 := fun xs k u hk h hu =>
    vat (by simp; omega) (by rw [sr2lnkrexm_getD_left _ (by omega), h]) (hWn _ hu)
  have hLT : ∀ (xs : List ℕ) (f u : ℕ), f < 3 → ([l₁, l₂, z] : List ℕ).getD f 0 = u →
      Sr2lnkrexG W S PB D ν (sr2lkrtaLdT kτ f) (env ++ xs) u 150 := by
    intro xs f u hf hu
    obtain ⟨t1, t2, t3⟩ := hT f hf
    have hS1 : LT + 3 * τ + f ≤ S + M * M := by omega
    have a1 := add (add (va xs 14 LT (by omega) h14 (by omega))
      (mul (c (n := 3) (hWn 3 (by omega))) (va xs kτ τ hk1 eτ (by omega)) (hWn _ (by omega)))
      (hWn _ (by omega))) (c (n := f) (hWn f (by omega))) (hWn _ hS1)
    have hu' : (u : ℤ) ≤ W := by
      subst hu; interval_cases f <;> simp <;> exact hWn _ (by omega)
    exact (ldv a1 t2 t3 (by rw [t1, hu]) hu').mono (by omega)
  have hc := sr2lkrta_ctx (hH.app [l₁, l₂, z]) (ℓ := ℓ + 3) (k1 := ℓ) (k2 := ℓ + 1) (kz := ℓ + 2)
    (kx := kx) (ky := ky) (by simp [hℓ]) ⟨by omega, by omega, by omega, by omega, by omega⟩
    (by rw [← hℓ, show env.length = env.length + 0 by rfl, sr2lnkrexm_getD_app]; rfl)
    (by rw [← hℓ, sr2lnkrexm_getD_app]; rfl) (by rw [← hℓ, sr2lnkrexm_getD_app]; rfl)
    (by rw [sr2lnkrexm_getD_left _ (by omega), ex])
    (by rw [sr2lnkrexm_getD_left _ (by omega), ey])
    (by rw [sr2lnkrexm_getD_left _ (by omega), e1])
    ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17⟩ hW hb
  refine lets (tA := 150) [sr2lkrtaLdT kτ 0, sr2lkrtaLdT kτ 1, sr2lkrtaLdT kτ 2] [l₁, l₂, z] env
    rfl ?_ hc
  intro i hi xs
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact hLT xs 0 l₁ (by omega) rfl
  · exact hLT xs 1 l₂ (by omega) rfl
  · exact hLT xs 2 z (by omega) rfl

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
# Shared-rows 2.8532298: kind RAM library, header fills and the cR / cJ tables (`ModSr2LayKindRamLibTupsAdH`)

Prefix `sr2lkrta`.
* **`sr2lkrtaFillH_meets`**: a call-fill of `sr2lake3Pre 0 0 sr2lkrtaK b` (the 28 header words
  at `H`, then `b` at `sr2lkrtaE0 H PB i hv`).
* `Sr2lkrtaLay`: the adapter memory a fill reads (header, membership rows, tuple table `LT`),
  all below `PB` and outside the fill's target `[A1, A2)`; `Sr2lkrtaLay.view` turns it into the
  facts that an expression sees.
* **`sr2lkrta_tupR`**: a label rule of tuple `τ` inside a fill body.
* The tables `CRT[τ] = g.nRowP numR λ₁ λ₂` and `CJT[τ] = SL · g.nNmP nP λ₁ λ₂`:
  `sr2lkrtaCRB`/`sr2lkrtaCJB`, **`sr2lkrta_crt_meets`**, **`sr2lkrta_cjt_meets`**.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The words of a tuple. -/
def sr2lkrtaTw (tr : ℕ × ℕ × ℕ) : List ℕ := [tr.1, tr.2.1, tr.2.2]

/-- **The adapter memory** read by the label fills. -/
structure Sr2lkrtaLay (μ : ℕ → ℤ) (g : Sr2lvgPar) (H PB A1 A2 : ℕ) (hv : ℕ → ℕ) (nT : ℕ)
    (tr : ℕ → ℕ × ℕ × ℕ) : Prop where
  hd : ∀ s < 28, μ (H + s) = hv s ∧ H + s < PB ∧ (H + s < A1 ∨ A2 ≤ H + s)
  sf : ∀ l < 2 ^ g.nK, ∀ s < g.NF, μ (hv 0 + l * g.NF + s) = sr2lkrlMem (g.SF l) s ∧
    hv 0 + l * g.NF + s < PB ∧ (hv 0 + l * g.NF + s < A1 ∨ A2 ≤ hv 0 + l * g.NF + s)
  so : ∀ l < 2 ^ g.nK, ∀ s < g.NO, μ (hv 1 + l * g.NO + s) = sr2lkrlMem (g.SO l) s ∧
    hv 1 + l * g.NO + s < PB ∧ (hv 1 + l * g.NO + s < A1 ∨ A2 ≤ hv 1 + l * g.NO + s)
  lt : ∀ τ < nT, ∀ f < 3, μ (hv 11 + 3 * τ + f) = ((sr2lkrtaTw (tr τ)).getD f 0 : ℤ) ∧
    hv 11 + 3 * τ + f < PB ∧ (hv 11 + 3 * τ + f < A1 ∨ A2 ≤ hv 11 + 3 * τ + f)
  gv : hv 2 = g.NF ∧ hv 3 = g.NO ∧ hv 4 = g.nK ∧ hv 5 = g.FF ∧ hv 6 = g.FO
  trb : ∀ τ < nT, (tr τ).1 < 2 ^ g.nK ∧ (tr τ).2.1 < 2 ^ g.nK

/-- What an expression sees of the adapter memory. -/
theorem Sr2lkrtaLay.view {μ μc : ℕ → ℤ} {g : Sr2lvgPar} {H PB A1 A2 : ℕ} {hv : ℕ → ℕ} {nT : ℕ}
    {tr : ℕ → ℕ × ℕ × ℕ} (hL : Sr2lkrtaLay μ g H PB A1 A2 hv nT tr) {S D : ℕ} (hS : PB ≤ S)
    (hag : ∀ x < PB, (x < A1 ∨ A2 ≤ x) → μc x = μ x) (args : List ℤ) :
    Sr2lkrtaTabs S PB D (sr2lnkrtEdIn PB args μc) g (hv 0) (hv 1) ∧
    ∀ τ < nT, ∀ f < 3, sr2lnkrtEdIn PB args μc (hv 11 + 3 * τ + f) =
      ((sr2lkrtaTw (tr τ)).getD f 0 : ℤ) ∧ hv 11 + 3 * τ + f < S ∧
      (hv 11 + 3 * τ + f < PB ∨ PB + D ≤ hv 11 + 3 * τ + f) := by
  have e : ∀ x, x < PB → (x < A1 ∨ A2 ≤ x) → sr2lnkrtEdIn PB args μc x = μ x := fun x h1 h2 => by
    rw [sr2lake3_edIn_lt h1, hag x h1 h2]
  refine ⟨⟨fun l hl s hs => ?_, fun l hl s hs => ?_⟩, fun τ hτ f hf => ?_⟩
  · obtain ⟨a, b, c⟩ := hL.sf l hl s hs; exact ⟨by rw [e _ b c, a], by omega, Or.inl b⟩
  · obtain ⟨a, b, c⟩ := hL.so l hl s hs; exact ⟨by rw [e _ b c, a], by omega, Or.inl b⟩
  · obtain ⟨a, b, c⟩ := hL.lt τ hτ f hf; exact ⟨by rw [e _ b c, a], by omega, Or.inl b⟩

set_option maxHeartbeats 1000000 in
/-- **A call-fill with the header prefix.** -/
theorem sr2lkrtaFillH_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    {b : Sr2lnkrexE} (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog (sr2lake3Pre 0 0 sr2lkrtaK b)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A n H PB D t : ℕ} (hv : ℕ → ℕ)
    (val : ℕ → ℕ) (hAP : A + n ≤ PB)
    (hD : 3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK b) ≤ D) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hH : ∀ s < 28, μ (H + s) = hv s ∧ H + s < PB ∧ (H + s < A ∨ A + n ≤ H + s) ∧
      (hv s : ℤ) ≤ lim.word)
    (hb : ∀ i < n, ∀ μc : ℕ → ℤ, (∀ i' < i, μc (A + i') = (val i' : ℤ)) →
      (∀ x < PB, (x < A ∨ A + i ≤ x) → μc x = μ x) →
      Sr2lnkrexG lim.word lim.space PB D (sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc) b
        (sr2lkrtaE0 H PB i hv) (val i) t) :
    Meets lim P p d [(A : ℤ), (n : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lake3FillT n (t + 80 * 28 + 40)) fun r μ' => r = 0 ∧
        (∀ i < n, μ' (A + i) = (val i : ℤ)) ∧ ∀ x < PB, (x < A ∨ A + n ≤ x) → μ' x = μ x := by
  refine sr2lake3FillX_meets hp hq hdiv hpow hlog val hAP hD hsp hsw hd
    fun i hi μc h1 h2 => ?_
  have hb' := hb i hi μc h1 h2
  have H28 : H + 28 ≤ PB := by have := (hH 27 (by omega)).2.1; omega
  refine Sr2lnkrexG.pre (kH := 0) (H := H) hv hsw 28 0 [H, PB, i] (by simp) rfl
    (by omega) (fun s hs => ?_) hb'
  obtain ⟨a, b, c, w⟩ := hH s hs
  rw [Nat.zero_add] at *
  refine ⟨?_, Or.inl b, w⟩
  rw [sr2lake3_edIn_lt b, h2 _ b (by rcases c with c | c <;> [left; right] <;> omega), a]

namespace Sr2lnkrexG

set_option maxHeartbeats 4000000 in
/-- **A label rule of tuple `τ` inside a fill body.** `B` is the bit width of the label
expressions; every small value is `< 2^B`. -/
theorem sr2lkrta_tupR {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {g : Sr2lvgPar} {H i : ℕ}
    {hv : ℕ → ℕ} {xs : List ℕ} {tr : ℕ → ℕ × ℕ × ℕ} {nT τ kτ kx ky x y B val tb : ℕ}
    {e : Sr2lnkrexE} (hOK : g.OK) (hgv : hv 2 = g.NF ∧ hv 3 = g.NO ∧ hv 4 = g.nK ∧
      hv 5 = g.FF ∧ hv 6 = g.FO)
    (hT : Sr2lkrtaTabs S PB D ν g (hv 0) (hv 1))
    (hLT : ∀ τ < nT, ∀ f < 3, ν (hv 11 + 3 * τ + f) = ((sr2lkrtaTw (tr τ)).getD f 0 : ℤ) ∧
      hv 11 + 3 * τ + f < S ∧ (hv 11 + 3 * τ + f < PB ∨ PB + D ≤ hv 11 + 3 * τ + f))
    (htr : (tr τ).1 < 2 ^ g.nK ∧ (tr τ).2.1 < 2 ^ g.nK ∧ (tr τ).2.2 < 2 ^ B) (hτ : τ < nT)
    (hk : kτ < 31 + xs.length ∧ kx < 31 + xs.length ∧ ky < 31 + xs.length)
    (eτ : (sr2lkrtaE0 H PB i hv ++ xs).getD kτ 0 = τ)
    (ex : (sr2lkrtaE0 H PB i hv ++ xs).getD kx 0 = x)
    (ey : (sr2lkrtaE0 H PB i hv ++ xs).getD ky 0 = y)
    (hsm : hv 7 < 2 ^ B ∧ hv 8 < 2 ^ B ∧ hv 9 < 2 ^ B ∧ x < 2 ^ B ∧ y < 2 ^ B)
    (hbig : hv 0 ≤ S ∧ hv 1 ≤ S ∧ hv 10 ≤ S ∧ PB ≤ S ∧ 3 ≤ S)
    (hB : g.nK + g.NF + g.NO < B) (hW : ((2 ^ (2 * B + 8) + S : ℕ) : ℤ) ≤ W)
    (he : Sr2lkrtaH W S PB D ν g (tr τ).1 (tr τ).2.1 (hv 0 + (tr τ).1 * g.NF)
      (hv 0 + (tr τ).2.1 * g.NF) (hv 1 + (tr τ).1 * g.NO) (hv 1 + (tr τ).2.1 * g.NO) B →
      Sr2lnkrexG W S PB D ν e
        (sr2lkrtaEnv g (tr τ).1 (hv 0 + (tr τ).1 * g.NF) (hv 0 + (tr τ).2.1 * g.NF)
          (hv 1 + (tr τ).1 * g.NO) (hv 1 + (tr τ).2.1 * g.NO) (hv 7) (hv 8) (hv 9) (hv 10)
          (tr τ).2.2 x y PB) val tb) :
    Sr2lnkrexG W S PB D ν (sr2lkrtaTupE (31 + xs.length) kτ kx ky e) (sr2lkrtaE0 H PB i hv ++ xs)
      val (tb + 18 * 100 + 3 * 165) := by
  obtain ⟨h1, h2, h3⟩ := htr
  obtain ⟨s7, s8, s9, sx, sy⟩ := hsm
  obtain ⟨b0, b1, b10, bP, b3⟩ := hbig
  have hp8 : 2 ^ (2 * B + 8) = 2 ^ B * 2 ^ B * 256 := sr2lkrta_pow8 B
  have hBB : B < 2 ^ B := Nat.lt_two_pow_self
  have hkp : 2 ^ g.nK ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hW0 : ((2 ^ (2 * B + 8) : ℕ) : ℤ) ≤ W := le_trans (by push_cast; linarith) hW
  have hSW : (S : ℤ) ≤ W := le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hW
  have H' := sr2lkrta_H_of hOK hT h1 h2 hSW hB hW0
  have hFF : g.FF ≤ g.NF := by
    have := card_le_card (hOK 0).1; rw [(hOK 0).2.1, card_range] at this; exact this
  have hFO : g.FO ≤ g.NO := by
    have := card_le_card (hOK 0).2.2.1; rw [(hOK 0).2.2.2, card_range] at this; exact this
  have hHd := sr2lkrta_hdr (H := H) (PB := PB) (i := i) xs hgv
  obtain ⟨t0, t1, t2⟩ := sr2lkrta_e0_getD01 H PB i hv xs
  refine sr2lkrta_tup (M := 2 ^ B) hHd (by simp [sr2lkrta_e0_len] <;> omega) hk eτ ex ey t1
    (fun f hf => hLT τ hτ f hf) ⟨b0, b1, by omega, by omega, by omega, by omega,
      by omega, s7.le, s8.le, s9.le, b10, sx.le, sy.le, bP, by omega, by omega, h3.le, b3⟩
    (le_trans (by push_cast; nlinarith) hW) (he H')

end Sr2lnkrexG



/-- The time of a label fill round. -/
def sr2lkrtaLT (B : ℕ) : ℕ := sr2lkrtaET B + 18 * 100 + 3 * 165

/-- The common hypotheses of a label fill over `τ < nT` writing `[A, A + nT)`. -/
structure Sr2lkrtaLF (lim : Limits) (μ : ℕ → ℤ) (g : Sr2lvgPar) (H PB A : ℕ) (hv : ℕ → ℕ)
    (nT : ℕ) (tr : ℕ → ℕ × ℕ × ℕ) (B : ℕ) : Prop where
  ok : g.OK
  lay : Sr2lkrtaLay μ g H PB A (A + nT) hv nT tr
  trz : ∀ τ < nT, (tr τ).2.2 < 2 ^ B
  ap : A + nT ≤ PB
  hw : ∀ s < 28, (hv s : ℤ) ≤ lim.word
  sm : hv 7 < 2 ^ B ∧ hv 8 < 2 ^ B ∧ hv 9 < 2 ^ B
  big : hv 0 ≤ lim.space ∧ hv 1 ≤ lim.space ∧ hv 10 ≤ lim.space ∧ 3 ≤ lim.space
  b : g.nK + g.NF + g.NO < B
  w : ((2 ^ (2 * B + 8) + lim.space : ℕ) : ℤ) ≤ lim.word

set_option maxHeartbeats 2000000 in
/-- **A label fill** over the tuples: `A[τ] = val τ` when the label rule of tuple `τ` gives
`val τ` (at `x = y = τ`). -/
theorem sr2lkrta_lfill_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    {e : Sr2lnkrexE} (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog
      (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaTupE 31 2 2 2 e))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {g : Sr2lvgPar} {A H PB D nT B : ℕ}
    {hv : ℕ → ℕ} {tr : ℕ → ℕ × ℕ × ℕ} (val : ℕ → ℕ)
    (hF : Sr2lkrtaLF lim μ g H PB A hv nT tr B)
    (hD : 3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaTupE 31 2 2 2 e)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hd : d + 1 < lim.depth) (hnB : nT < 2 ^ B)
    (he : ∀ τ < nT, ∀ ν : ℕ → ℤ, Sr2lnkrexG.Sr2lkrtaH lim.word lim.space PB D ν g (tr τ).1
      (tr τ).2.1 (hv 0 + (tr τ).1 * g.NF) (hv 0 + (tr τ).2.1 * g.NF) (hv 1 + (tr τ).1 * g.NO)
      (hv 1 + (tr τ).2.1 * g.NO) B →
      Sr2lnkrexG lim.word lim.space PB D ν e
        (sr2lkrtaEnv g (tr τ).1 (hv 0 + (tr τ).1 * g.NF) (hv 0 + (tr τ).2.1 * g.NF)
          (hv 1 + (tr τ).1 * g.NO) (hv 1 + (tr τ).2.1 * g.NO) (hv 7) (hv 8) (hv 9) (hv 10)
          (tr τ).2.2 τ τ PB) (val τ) (sr2lkrtaET B)) :
    Meets lim P p d [(A : ℤ), (nT : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lake3FillT nT (sr2lkrtaLT B + 80 * 28 + 40)) fun r μ' => r = 0 ∧
        (∀ τ < nT, μ' (A + τ) = (val τ : ℤ)) ∧
        ∀ x < PB, (x < A ∨ A + nT ≤ x) → μ' x = μ x := by
  have hsw : (lim.space : ℤ) ≤ lim.word := le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hF.w
  refine sr2lkrtaFillH_meets hp hq hdiv hpow hlog hv val hF.ap hD hsp hsw hd
    (fun s hs => by
      obtain ⟨a, b, c⟩ := hF.lay.hd s hs
      exact ⟨a, b, c, hF.hw s hs⟩) fun i hi μc h1 h2 => ?_
  have hag : ∀ x < PB, (x < A ∨ A + nT ≤ x) → μc x = μ x := fun x hx hx' =>
    h2 x hx (by omega)
  obtain ⟨V1, V2⟩ := hF.lay.view (S := lim.space) (D := D) (by omega) hag
    [(H : ℤ), (PB : ℤ), (i : ℤ)]
  obtain ⟨s7, s8, s9⟩ := hF.sm
  obtain ⟨b0, b1, b10, b3⟩ := hF.big
  obtain ⟨t0, t1, t2⟩ := sr2lkrta_e0_getD01 H PB i hv []
  have R := Sr2lnkrexG.sr2lkrta_tupR (xs := []) (kτ := 2) (kx := 2) (ky := 2) (B := B)
    hF.ok hF.lay.gv V1 V2 ⟨(hF.lay.trb i hi).1, (hF.lay.trb i hi).2, hF.trz i hi⟩ hi
    (by simp) t2 t2 t2 ⟨s7, s8, s9, by omega, by omega⟩ ⟨b0, b1, b10, by omega, b3⟩ hF.b hF.w
    (he i hi _)
  simpa [sr2lkrtaLT] using R

/-- **The `cR` table** `CRT[τ] = g.nRowP numR λ₁ λ₂`. -/
theorem sr2lkrta_crt_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaTupE 31 2 2 2 sr2lkrtaCRE))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {g : Sr2lvgPar} {A H PB D nT B : ℕ}
    {hv : ℕ → ℕ} {tr : ℕ → ℕ × ℕ × ℕ} (hF : Sr2lkrtaLF lim μ g H PB A hv nT tr B)
    (hD : 3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaTupE 31 2 2 2 sr2lkrtaCRE)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hd : d + 1 < lim.depth) (hnB : nT < 2 ^ B) :
    Meets lim P p d [(A : ℤ), (nT : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lake3FillT nT (sr2lkrtaLT B + 80 * 28 + 40)) fun r μ' => r = 0 ∧
        (∀ τ < nT, μ' (A + τ) = (g.nRowP (hv 7) (tr τ).1 (tr τ).2.1 : ℤ)) ∧
        ∀ x < PB, (x < A ∨ A + nT ≤ x) → μ' x = μ x :=
  sr2lkrta_lfill_meets (e := sr2lkrtaCRE) hp hq hdiv hpow hlog (fun τ => g.nRowP (hv 7) (tr τ).1 (tr τ).2.1) hF hD
    hsp hd hnB fun τ _ ν H' => Sr2lnkrexG.sr2lkrta_cRE H' hF.sm.1

/-- **The `cJ` table** `CJT[τ] = SL · g.nNmP nP λ₁ λ₂`. -/
theorem sr2lkrta_cjt_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaTupE 31 2 2 2 sr2lkrtaCJE))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {g : Sr2lvgPar} {A H PB D nT B : ℕ}
    {hv : ℕ → ℕ} {tr : ℕ → ℕ × ℕ × ℕ} (hF : Sr2lkrtaLF lim μ g H PB A hv nT tr B)
    (hD : 3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaTupE 31 2 2 2 sr2lkrtaCJE)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hd : d + 1 < lim.depth) (hnB : nT < 2 ^ B)
    (hSL : hv 9 * (2 ^ (g.NF + g.NO) * (hv 8 + 1)) ≤ 2 ^ B * 2 ^ B) :
    Meets lim P p d [(A : ℤ), (nT : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lake3FillT nT (sr2lkrtaLT B + 80 * 28 + 40)) fun r μ' => r = 0 ∧
        (∀ τ < nT, μ' (A + τ) = (hv 9 * g.nNmP (hv 8) (tr τ).1 (tr τ).2.1 : ℤ)) ∧
        ∀ x < PB, (x < A ∨ A + nT ≤ x) → μ' x = μ x :=
  sr2lkrta_lfill_meets (e := sr2lkrtaCJE) hp hq hdiv hpow hlog
    (fun τ => hv 9 * g.nNmP (hv 8) (tr τ).1 (tr τ).2.1) hF hD hsp hd hnB
    fun τ _ ν H' => Sr2lnkrexG.sr2lkrta_cJE H' hF.sm.2.1 hSL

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
# Shared-rows 2.8532298: kind RAM library, the per-edge row and name tables (`ModSr2LayKindRamLibTupsAdU`)

Prefix `sr2lkrta`. Two call-fills over the edges `q < nE` of the wEdges table at `EDG = hv 20`
(5 words `(v', j, v, a, τ)` at `EDG + 1 + 5q`), with the 28-word header of AdG:
* **ER** (`sr2lkrtaErB`): `ER[q] = g.rowOf λ₁ λ₂ v a`, where `(λ₁, λ₂)` is the pair of tuple `τ`;
  rule `sr2lkrta_erR`, fill **`sr2lkrta_er_meets`**;
* **EN** (`sr2lkrtaEnB`): `EN[q] = j / nP + SL · g.nmOf λ₁ λ₂ v' (π j)` (with `π j = PA[j]`,
  `PA = hv 21`); rule `sr2lkrta_enR`, fill **`sr2lkrta_en_meets`**.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-- Load word `t` of edge `i` (level 2) of the wEdges table (`EDG` at level 23). -/
def sr2lkrtaEdLdE (t : ℕ) : Sr2lnkrexE :=
  ld (add (add (v 23) (add (c 1) (mul (c 5) (v 2)))) (c t))

/-- The ER fill body: `τ` (31), `v` (32), then the row label. -/
def sr2lkrtaErB : Sr2lnkrexE :=
  lett (sr2lkrtaEdLdE 4) (lett (sr2lkrtaEdLdE 2) (sr2lkrtaTupE 33 31 32 32 sr2lkrtaRowE))

/-- The name label `y / nP + SL · nmOf` (`x = π j`, `y = j`). -/
def sr2lkrtaEnE : Sr2lnkrexE :=
  add (sr2lnkrexmLdiv 18 (v 16) (v 11)) (mul (v 12) sr2lkrtaNmE)

/-- The EN fill body: `τ` (31), `j` (32), `π j` (33), then the name label. -/
def sr2lkrtaEnB : Sr2lnkrexE :=
  lett (sr2lkrtaEdLdE 4) (lett (sr2lkrtaEdLdE 1) (lett (ld (add (v 24) (v 32)))
    (sr2lkrtaTupE 34 31 33 32 sr2lkrtaEnE)))

/-- The time of an edge fill round. -/
def sr2lkrtaEPT (B : ℕ) : ℕ := sr2lkrtaLT B + 1000 * (B + 2) ^ 2 + 1000

theorem sr2lkrta_e0_len' (H PB i : ℕ) (hv : ℕ → ℕ) (xs : List ℕ) :
    (sr2lkrtaE0 H PB i hv ++ xs).length = 31 + xs.length := by
  rw [List.length_append, sr2lkrta_e0_len]

theorem sr2lkrta_e0_xs (H PB i : ℕ) (hv : ℕ → ℕ) (xs : List ℕ) {k : ℕ} (_hk : k < xs.length) :
    (sr2lkrtaE0 H PB i hv ++ xs).getD (31 + k) 0 = xs.getD k 0 := by
  have := sr2lnkrexm_getD_app (sr2lkrtaE0 H PB i hv) xs k
  rwa [sr2lkrta_e0_len] at this

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 1000000 in
/-- **A load of the wEdges table.** -/
theorem sr2lkrta_edLd {H i : ℕ} {hv : ℕ → ℕ} (xs : List ℕ) (t : ℕ) {y : ℕ}
    (hval : ν (hv 20 + 1 + 5 * i + t) = y) (hA : hv 20 + 1 + 5 * i + t < PB) (hPS : PB ≤ S)
    (hWn : ∀ n : ℕ, n ≤ S + 8 → (n : ℤ) ≤ W) (hy : (y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lkrtaEdLdE t) (sr2lkrtaE0 H PB i hv ++ xs) y 155 := by
  have hl := sr2lkrta_e0_len' H PB i hv xs
  have g23 : (sr2lkrtaE0 H PB i hv ++ xs).getD 23 0 = hv 20 :=
    sr2lkrta_e0_getD H PB i hv xs (s := 20) (by norm_num)
  have g2 := (sr2lkrta_e0_getD01 H PB i hv xs).2.2
  have t5 : t ≤ S + 8 := by omega
  have a1 : Sr2lnkrexG W S PB D ν _ _ _ _ := add (vat (by omega) g23 (hWn _ (by omega)))
    (add (c (hWn 1 (by omega))) (mul (c (hWn 5 (by omega))) (vat (by omega) g2 (hWn i (by omega)))
      (hWn (5 * i) (by omega))) (hWn (1 + 5 * i) (by omega))) (hWn (hv 20 + (1 + 5 * i)) (by omega))
  have a2 := add a1 (c (hWn t t5)) (hWn (hv 20 + (1 + 5 * i) + t) (by omega))
  have e : hv 20 + (1 + 5 * i) + t = hv 20 + 1 + 5 * i + t := by ring
  rw [e] at a2
  exact (ldv a2 (by omega) (Or.inl hA) hval hy).mono (by omega)

set_option maxHeartbeats 4000000 in
/-- **The ER round.** -/
theorem sr2lkrta_erR {g : Sr2lvgPar} {H i : ℕ} {hv : ℕ → ℕ} {tr : ℕ → ℕ × ℕ × ℕ}
    {nT τ v' B : ℕ} (a : ℕ) (hOK : g.OK)
    (hgv : hv 2 = g.NF ∧ hv 3 = g.NO ∧ hv 4 = g.nK ∧ hv 5 = g.FF ∧ hv 6 = g.FO)
    (hT : Sr2lkrtaTabs S PB D ν g (hv 0) (hv 1))
    (hLT : ∀ τ < nT, ∀ f < 3, ν (hv 11 + 3 * τ + f) = ((sr2lkrtaTw (tr τ)).getD f 0 : ℤ) ∧
      hv 11 + 3 * τ + f < S ∧ (hv 11 + 3 * τ + f < PB ∨ PB + D ≤ hv 11 + 3 * τ + f))
    (htr : (tr τ).1 < 2 ^ g.nK ∧ (tr τ).2.1 < 2 ^ g.nK ∧ (tr τ).2.2 < 2 ^ B) (hτ : τ < nT)
    (h4 : ν (hv 20 + 1 + 5 * i + 4) = τ) (h2 : ν (hv 20 + 1 + 5 * i + 2) = v')
    (hA : hv 20 + 1 + 5 * i + 4 < PB) (hv'B : v' < 2 ^ B) (hτB : τ < 2 ^ B)
    (hsm : hv 7 < 2 ^ B ∧ hv 8 < 2 ^ B ∧ hv 9 < 2 ^ B)
    (hbig : hv 0 ≤ S ∧ hv 1 ≤ S ∧ hv 10 ≤ S ∧ PB ≤ S ∧ 3 ≤ S)
    (hB : g.nK + g.NF + g.NO < B) (hW : ((2 ^ (2 * B + 8) + S : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lkrtaErB (sr2lkrtaE0 H PB i hv)
      (g.rowOf (tr τ).1 (tr τ).2.1 v' a) (sr2lkrtaEPT B) := by
  have hp8 : 2 ^ (2 * B + 8) = 2 ^ B * 2 ^ B * 256 := sr2lkrta_pow8 B
  have hB1 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have hWB : ∀ n : ℕ, n ≤ S + 2 ^ B → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast (show n ≤ 2 ^ (2 * B + 8) + S by nlinarith)) hW
  have hWn : ∀ n : ℕ, n ≤ S + 8 → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast (show n ≤ 2 ^ (2 * B + 8) + S by nlinarith)) hW
  have L4 := sr2lkrta_edLd (D := D) (H := H) [] 4 h4 hA hbig.2.2.2.1 hWn (hWB τ (by omega))
  rw [List.append_nil] at L4
  have L2 := sr2lkrta_edLd (D := D) (H := H) [τ] 2 h2 (by omega) hbig.2.2.2.1 hWn
    (hWB v' (by omega))
  have R := sr2lkrta_tupR (xs := [τ, v']) (kτ := 31) (kx := 32) (ky := 32) (B := B)
    (x := v') (y := v') hOK hgv hT hLT htr hτ (by norm_num) (sr2lkrta_e0_xs H PB i hv [τ, v'] (k := 0) (by simp))
    (sr2lkrta_e0_xs H PB i hv [τ, v'] (k := 1) (by simp))
    (sr2lkrta_e0_xs H PB i hv [τ, v'] (k := 1) (by simp))
    ⟨hsm.1, hsm.2.1, hsm.2.2, hv'B, hv'B⟩ hbig hB hW (fun H' => sr2lkrta_rowE H' hv'B a)
  have e : sr2lkrtaE0 H PB i hv ++ [τ] ++ [v'] = sr2lkrtaE0 H PB i hv ++ [τ, v'] := by simp
  rw [← e] at R
  refine (lett L4 (lett L2 R)).mono ?_
  unfold sr2lkrtaEPT sr2lkrtaLT
  have : 0 ≤ 1000 * (B + 2) ^ 2 := Nat.zero_le _
  omega

set_option maxHeartbeats 4000000 in
/-- The name label at the tuple environment. -/
theorem sr2lkrta_enE {g : Sr2lvgPar} {l₁ l₂ A1F A2F A1O A2O numR nP SL INV z X j PB' B : ℕ}
    (H : Sr2lkrtaH W S PB D ν g l₁ l₂ A1F A2F A1O A2O B) (hX : X < 2 ^ B) (v' : ℕ)
    (hnP : 1 ≤ nP) (hjB : j < 2 ^ B) (hPB : nP < 2 ^ B) (hSLB : SL < 2 ^ B)
    (hval : j / nP + SL * g.nmOf l₁ l₂ v' X ≤ S) :
    Sr2lnkrexG W S PB D ν sr2lkrtaEnE
      (sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z X j PB')
      (j / nP + SL * g.nmOf l₁ l₂ v' X) (sr2lkrtaET B + 1000 * (B + 2) ^ 2 + 200) := by
  have hW := H.w
  have hSW := H.sw
  have hp8 : 2 ^ (2 * B + 8) = 2 ^ B * 2 ^ B * 256 := sr2lkrta_pow8 B
  have hB1 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have hWB : ∀ n : ℕ, n ≤ 2 ^ B * 2 ^ B * 256 → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast (show n ≤ 2 ^ (2 * B + 8) by omega)) hW
  have hWS : ∀ n : ℕ, n ≤ S → (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hSW
  set env := sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z X j PB' with henv
  have hl : env.length = 18 := rfl
  have vj : Sr2lnkrexG W S PB D ν (.v 16) env j 15 := vat (by omega) rfl (hWB j (by nlinarith))
  have vn : Sr2lnkrexG W S PB D ν (.v 11) (env ++ [j]) nP 15 :=
    vat (by simp [hl]) (by rw [sr2lnkrexm_getD_left _ (by omega)]; rfl) (hWB nP (by nlinarith))
  have dv := ldiv (ℓ := 18) hl vj vn hnP (hWB _ (by nlinarith))
  have hm := sr2lkrta_nmE (numR := numR) (nP := nP) (SL := SL) (INV := INV) (z := z) (y := j)
    (PB' := PB') H hX v'
  have hle : SL * g.nmOf l₁ l₂ v' X ≤ S := le_trans (Nat.le_add_left _ _) hval
  have ml := mul (vat (env := env) (k := 12) (y := SL) (by omega) rfl (hWB SL (by nlinarith)))
    hm (hWS _ hle)
  have hT := sr2lkrta_ldT_le hjB hPB
  exact (add dv ml (hWS _ hval)).mono (by omega)

set_option maxHeartbeats 4000000 in
/-- **The EN round.** -/
theorem sr2lkrta_enR {g : Sr2lvgPar} {H i : ℕ} {hv : ℕ → ℕ} {tr : ℕ → ℕ × ℕ × ℕ}
    {nT τ j x B : ℕ} (v' : ℕ) (hOK : g.OK)
    (hgv : hv 2 = g.NF ∧ hv 3 = g.NO ∧ hv 4 = g.nK ∧ hv 5 = g.FF ∧ hv 6 = g.FO)
    (hT : Sr2lkrtaTabs S PB D ν g (hv 0) (hv 1))
    (hLT : ∀ τ < nT, ∀ f < 3, ν (hv 11 + 3 * τ + f) = ((sr2lkrtaTw (tr τ)).getD f 0 : ℤ) ∧
      hv 11 + 3 * τ + f < S ∧ (hv 11 + 3 * τ + f < PB ∨ PB + D ≤ hv 11 + 3 * τ + f))
    (htr : (tr τ).1 < 2 ^ g.nK ∧ (tr τ).2.1 < 2 ^ g.nK ∧ (tr τ).2.2 < 2 ^ B) (hτ : τ < nT)
    (h4 : ν (hv 20 + 1 + 5 * i + 4) = τ) (h1 : ν (hv 20 + 1 + 5 * i + 1) = j)
    (hP : ν (hv 21 + j) = x) (hPa : hv 21 + j < PB)
    (hA : hv 20 + 1 + 5 * i + 4 < PB) (hxB : x < 2 ^ B) (hjB : j < 2 ^ B) (hτB : τ < 2 ^ B)
    (hsm : hv 7 < 2 ^ B ∧ hv 8 < 2 ^ B ∧ hv 9 < 2 ^ B)
    (hbig : hv 0 ≤ S ∧ hv 1 ≤ S ∧ hv 10 ≤ S ∧ PB ≤ S ∧ 3 ≤ S)
    (hB : g.nK + g.NF + g.NO < B) (hW : ((2 ^ (2 * B + 8) + S : ℕ) : ℤ) ≤ W)
    (hnP : 1 ≤ hv 8) (hval : j / hv 8 + hv 9 * g.nmOf (tr τ).1 (tr τ).2.1 v' x ≤ S) :
    Sr2lnkrexG W S PB D ν sr2lkrtaEnB (sr2lkrtaE0 H PB i hv)
      (j / hv 8 + hv 9 * g.nmOf (tr τ).1 (tr τ).2.1 v' x) (sr2lkrtaEPT B) := by
  have hp8 : 2 ^ (2 * B + 8) = 2 ^ B * 2 ^ B * 256 := sr2lkrta_pow8 B
  have hB1 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have hWB : ∀ n : ℕ, n ≤ S + 2 ^ B → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast (show n ≤ 2 ^ (2 * B + 8) + S by nlinarith)) hW
  have hWn : ∀ n : ℕ, n ≤ S + 8 → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast (show n ≤ 2 ^ (2 * B + 8) + S by nlinarith)) hW
  have hPS := hbig.2.2.2.1
  have L4 := sr2lkrta_edLd (D := D) (H := H) [] 4 h4 hA hPS hWn (hWB τ (by omega))
  rw [List.append_nil] at L4
  have L1 := sr2lkrta_edLd (D := D) (H := H) [τ] 1 h1 (by omega) hPS hWn (hWB j (by omega))
  have g24 : (sr2lkrtaE0 H PB i hv ++ [τ, j]).getD 24 0 = hv 21 :=
    sr2lkrta_e0_getD H PB i hv _ (s := 21) (by norm_num)
  have g32 : (sr2lkrtaE0 H PB i hv ++ [τ, j]).getD (31 + 1) 0 = j :=
    sr2lkrta_e0_xs H PB i hv [τ, j] (k := 1) (by simp)
  have hl2 := sr2lkrta_e0_len' H PB i hv [τ, j]
  have LP : Sr2lnkrexG W S PB D ν (.ld (.add (.v 24) (.v 32))) (sr2lkrtaE0 H PB i hv ++ [τ, j]) x 65 :=
    ldv (add (vat (by simp [hl2]) g24 (hWn _ (by omega))) (vat (by simp [hl2]) g32
      (hWn _ (by omega))) (hWn _ (by omega))) (by omega) (Or.inl hPa) hP (hWB x (by omega))
  have R := sr2lkrta_tupR (xs := [τ, j, x]) (kτ := 31) (kx := 33) (ky := 32) (B := B)
    (x := x) (y := j) hOK hgv hT hLT htr hτ (by norm_num)
    (sr2lkrta_e0_xs H PB i hv [τ, j, x] (k := 0) (by simp))
    (sr2lkrta_e0_xs H PB i hv [τ, j, x] (k := 2) (by simp))
    (sr2lkrta_e0_xs H PB i hv [τ, j, x] (k := 1) (by simp))
    ⟨hsm.1, hsm.2.1, hsm.2.2, hxB, hjB⟩ hbig hB hW
    (fun H' => sr2lkrta_enE H' hxB v' hnP hjB hsm.2.1 hsm.2.2 hval)
  have e : sr2lkrtaE0 H PB i hv ++ [τ] ++ [j] ++ [x] = sr2lkrtaE0 H PB i hv ++ [τ, j, x] := by simp
  have e2 : sr2lkrtaE0 H PB i hv ++ [τ] ++ [j] = sr2lkrtaE0 H PB i hv ++ [τ, j] := by simp
  rw [← e] at R
  rw [← e2] at LP
  refine (lett L4 (lett L1 (lett LP R))).mono ?_
  unfold sr2lkrtaEPT sr2lkrtaLT
  omega

end Sr2lnkrexG

/-- The hypotheses of an edge fill over `q < nE` writing `[A, A + nE)`: the label-fill
hypotheses, the wEdges table `ed` at `hv 20` and the pool map at `hv 21`, all below `A`. -/
structure Sr2lkrtaEF (lim : Limits) (μ : ℕ → ℤ) (g : Sr2lvgPar) (H PB A : ℕ) (hv : ℕ → ℕ)
    (nT nE : ℕ) (tr : ℕ → ℕ × ℕ × ℕ) (B : ℕ) (ed : ℕ → ℕ → ℕ) (pool : ℕ → ℕ) : Prop where
  ok : g.OK
  lay : Sr2lkrtaLay μ g H PB A (A + nE) hv nT tr
  trz : ∀ τ < nT, (tr τ).2.2 < 2 ^ B
  ap : A + nE ≤ PB
  hw : ∀ s < 28, (hv s : ℤ) ≤ lim.word
  sm : hv 7 < 2 ^ B ∧ hv 8 < 2 ^ B ∧ hv 9 < 2 ^ B
  big : hv 0 ≤ lim.space ∧ hv 1 ≤ lim.space ∧ hv 10 ≤ lim.space ∧ 3 ≤ lim.space
  b : g.nK + g.NF + g.NO < B
  w : ((2 ^ (2 * B + 8) + lim.space : ℕ) : ℤ) ≤ lim.word
  edt : ∀ q < nE, ∀ t < 5, μ (hv 20 + 1 + 5 * q + t) = (ed q t : ℤ) ∧ hv 20 + 1 + 5 * q + t < A
  edb : ∀ q < nE, ed q 4 < nT ∧ ed q 1 < 2 ^ B ∧ ed q 2 < 2 ^ B ∧ ed q 4 < 2 ^ B
  plt : ∀ q < nE, μ (hv 21 + ed q 1) = (pool (ed q 1) : ℤ) ∧ hv 21 + ed q 1 < A ∧
    pool (ed q 1) < 2 ^ B

theorem Sr2lkrtaEF.sw {lim : Limits} {μ : ℕ → ℤ} {g : Sr2lvgPar} {H PB A : ℕ} {hv : ℕ → ℕ}
    {nT nE : ℕ} {tr : ℕ → ℕ × ℕ × ℕ} {B : ℕ} {ed : ℕ → ℕ → ℕ} {pool : ℕ → ℕ}
    (hF : Sr2lkrtaEF lim μ g H PB A hv nT nE tr B ed pool) : (lim.space : ℤ) ≤ lim.word :=
  le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hF.w

set_option maxHeartbeats 4000000 in
/-- **The ER table** `ER[q] = g.rowOf λ₁ λ₂ v a` (pair of tuple `ed q 4`, `v = ed q 2`,
`a = ed q 3`). -/
theorem sr2lkrta_er_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaErB)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {g : Sr2lvgPar} {A H PB D nT nE B : ℕ}
    {hv : ℕ → ℕ} {tr : ℕ → ℕ × ℕ × ℕ} {ed : ℕ → ℕ → ℕ} {pool : ℕ → ℕ}
    (hF : Sr2lkrtaEF lim μ g H PB A hv nT nE tr B ed pool)
    (hD : 3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaErB) ≤ D)
    (hsp : PB + D ≤ lim.space) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(A : ℤ), (nE : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lake3FillT nE (sr2lkrtaEPT B + 80 * 28 + 40)) fun r μ' => r = 0 ∧
        (∀ q < nE, μ' (A + q) = (g.rowOf (tr (ed q 4)).1 (tr (ed q 4)).2.1 (ed q 2) (ed q 3) : ℤ)) ∧
        ∀ x < PB, (x < A ∨ A + nE ≤ x) → μ' x = μ x := by
  refine sr2lkrtaFillH_meets hp hq hdiv hpow hlog hv
    (fun q => g.rowOf (tr (ed q 4)).1 (tr (ed q 4)).2.1 (ed q 2) (ed q 3)) hF.ap hD hsp hF.sw hd
    (fun s hs => by
      obtain ⟨a, b, c⟩ := hF.lay.hd s hs
      exact ⟨a, b, c, hF.hw s hs⟩) fun i hi μc h1 h2 => ?_
  have hag : ∀ x < PB, (x < A ∨ A + nE ≤ x) → μc x = μ x := fun x hx hx' =>
    h2 x hx (by omega)
  obtain ⟨V1, V2⟩ := hF.lay.view (S := lim.space) (D := D) (by omega) hag
    [(H : ℤ), (PB : ℤ), (i : ℤ)]
  obtain ⟨e1, e2, e3, e4⟩ := hF.edb i hi
  have hap := hF.ap
  have rd : ∀ t < 5, sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc (hv 20 + 1 + 5 * i + t) =
      (ed i t : ℤ) ∧ hv 20 + 1 + 5 * i + t < A := fun t ht => by
    obtain ⟨a, b⟩ := hF.edt i hi t ht
    exact ⟨by rw [sr2lake3_edIn_lt (by omega), hag _ (by omega) (Or.inl b), a], b⟩
  exact Sr2lnkrexG.sr2lkrta_erR (ed i 3) hF.ok hF.lay.gv V1 V2
    ⟨(hF.lay.trb _ e1).1, (hF.lay.trb _ e1).2, hF.trz _ e1⟩ e1 (rd 4 (by norm_num)).1
    (rd 2 (by norm_num)).1 (by have := (rd 4 (by norm_num)).2; omega) e3 e4 hF.sm
    ⟨hF.big.1, hF.big.2.1, hF.big.2.2.1, by omega, hF.big.2.2.2⟩ hF.b hF.w

set_option maxHeartbeats 4000000 in
/-- **The EN table** `EN[q] = j / nP + SL · g.nmOf λ₁ λ₂ v' (π j)` (`v' = ed q 0`,
`j = ed q 1`, `π j = pool j`). -/
theorem sr2lkrta_en_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaEnB)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {g : Sr2lvgPar} {A H PB D nT nE B : ℕ}
    {hv : ℕ → ℕ} {tr : ℕ → ℕ × ℕ × ℕ} {ed : ℕ → ℕ → ℕ} {pool : ℕ → ℕ}
    (hF : Sr2lkrtaEF lim μ g H PB A hv nT nE tr B ed pool)
    (hD : 3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaEnB) ≤ D)
    (hsp : PB + D ≤ lim.space) (hd : d + 1 < lim.depth) (hnP : 1 ≤ hv 8)
    (hval : ∀ q < nE, ed q 1 / hv 8 +
      hv 9 * g.nmOf (tr (ed q 4)).1 (tr (ed q 4)).2.1 (ed q 0) (pool (ed q 1)) ≤ lim.space) :
    Meets lim P p d [(A : ℤ), (nE : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lake3FillT nE (sr2lkrtaEPT B + 80 * 28 + 40)) fun r μ' => r = 0 ∧
        (∀ q < nE, μ' (A + q) = (ed q 1 / hv 8 +
          hv 9 * g.nmOf (tr (ed q 4)).1 (tr (ed q 4)).2.1 (ed q 0) (pool (ed q 1)) : ℤ)) ∧
        ∀ x < PB, (x < A ∨ A + nE ≤ x) → μ' x = μ x := by
  refine sr2lkrtaFillH_meets hp hq hdiv hpow hlog hv
    (fun q => ed q 1 / hv 8 +
      hv 9 * g.nmOf (tr (ed q 4)).1 (tr (ed q 4)).2.1 (ed q 0) (pool (ed q 1))) hF.ap hD hsp
    hF.sw hd (fun s hs => by
      obtain ⟨a, b, c⟩ := hF.lay.hd s hs
      exact ⟨a, b, c, hF.hw s hs⟩) fun i hi μc h1 h2 => ?_
  have hag : ∀ x < PB, (x < A ∨ A + nE ≤ x) → μc x = μ x := fun x hx hx' =>
    h2 x hx (by omega)
  obtain ⟨V1, V2⟩ := hF.lay.view (S := lim.space) (D := D) (by omega) hag
    [(H : ℤ), (PB : ℤ), (i : ℤ)]
  obtain ⟨e1, e2, e3, e4⟩ := hF.edb i hi
  have hap := hF.ap
  have rd : ∀ t < 5, sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc (hv 20 + 1 + 5 * i + t) =
      (ed i t : ℤ) ∧ hv 20 + 1 + 5 * i + t < A := fun t ht => by
    obtain ⟨a, b⟩ := hF.edt i hi t ht
    exact ⟨by rw [sr2lake3_edIn_lt (by omega), hag _ (by omega) (Or.inl b), a], b⟩
  obtain ⟨p1, p2, p3⟩ := hF.plt i hi
  have rp : sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc (hv 21 + ed i 1) =
      (pool (ed i 1) : ℤ) := by
    rw [sr2lake3_edIn_lt (by omega), hag _ (by omega) (Or.inl p2), p1]
  exact Sr2lnkrexG.sr2lkrta_enR (ed i 0) hF.ok hF.lay.gv V1 V2
    ⟨(hF.lay.trb _ e1).1, (hF.lay.trb _ e1).2, hF.trz _ e1⟩ e1 (rd 4 (by norm_num)).1
    (rd 1 (by norm_num)).1 rp (by omega) (by have := (rd 4 (by norm_num)).2; omega) p3 e2 e4
    hF.sm ⟨hF.big.1, hF.big.2.1, hF.big.2.2.1, by omega, hF.big.2.2.2⟩ hF.b hF.w hnP
    (hval i hi)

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
# Shared-rows 2.8532298: kind RAM library, pair decoding (`ModSr2LayKindRamLibTupsAdI`)

Prefix `sr2lkrta`. `sr2lkrtaPairE ℓ kp b` binds `2^nK`, `λ₁ = p / 2^nK`, `λ₂ = p % 2^nK` of the
pair `p` (level `kp`) at levels `ℓ, ℓ+1, ℓ+2` (**`Sr2lnkrexG.sr2lkrta_pair`**). It is used by the
TOFF fill (pairs `p < 2^nK·2^nK`) and the LT fill (the pair of a tuple from the binary search).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- Decode the pair at level `kp`. -/
def sr2lkrtaPairE (ℓ kp : ℕ) (b : Sr2lnkrexE) : Sr2lnkrexE :=
  lett (pow2 (v 7)) (lett (sr2lnkrexmLdiv (ℓ + 1) (v kp) (v ℓ))
    (lett (sub (v kp) (mul (v (ℓ + 1)) (v ℓ))) b))

theorem sr2lkrta_off_succ (f : ℕ → ℕ) (i : ℕ) :
    sr2lake3Off f (i + 1) = sr2lake3Off f i + f i := sum_range_succ _ _

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 2000000 in
/-- **Pair decoding.** -/
theorem sr2lkrta_pair {env : List ℕ} {ℓ kp p nK B y tb : ℕ} {b : Sr2lnkrexE}
    (hℓ : env.length = ℓ) (hkp : kp < ℓ) (h7 : 7 < ℓ) (ep : env.getD kp 0 = p)
    (e7 : env.getD 7 0 = nK) (hp : p < 2 ^ B) (hK : nK < B)
    (hW : ((2 ^ (2 * B + 8) : ℕ) : ℤ) ≤ W)
    (hb : Sr2lnkrexG W S PB D ν b (env ++ [2 ^ nK, p / 2 ^ nK, p % 2 ^ nK]) y tb) :
    Sr2lnkrexG W S PB D ν (sr2lkrtaPairE ℓ kp b) env y (tb + 2000 * (B + 2) ^ 2) := by
  have hp8 := sr2lkrta_pow8 B
  have hBB : B < 2 ^ B := Nat.lt_two_pow_self
  have hWn : ∀ m : ℕ, m ≤ 2 ^ (2 * B + 8) → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW
  have hKB : 2 ^ nK < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) hK
  have hpos : 1 ≤ 2 ^ nK := Nat.one_le_two_pow
  have hB1 : 2 ^ B ≤ 2 ^ (2 * B + 8) := by rw [hp8]; nlinarith
  have hB2 : 2 * 2 ^ B ≤ 2 ^ (2 * B + 8) := by rw [hp8]; nlinarith
  have v7 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 7) (by omega) e7
    (hWn _ (by omega))
  have P2 := pow2 v7 (hWn _ (by omega))
  have e1 : (env ++ [2 ^ nK]).getD kp 0 = p := by rw [sr2lnkrexm_getD_left _ (by omega), ep]
  have vp := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [2 ^ nK])
    (k := kp) (by simp; omega) e1 (hWn _ (by omega))
  have vℓ := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ [2 ^ nK] ++ [p]) (k := ℓ) (y := 2 ^ nK) (by simp; omega)
    (by rw [List.append_assoc, ← hℓ, show env.length = env.length + 0 by rfl,
      sr2lnkrexm_getD_app]; rfl) (hWn _ (by omega))
  have LD := ldiv (ℓ := ℓ + 1) (by simp [hℓ]) vp vℓ hpos (hWn _ (by rw [hp8]; nlinarith))
  have E2 : env ++ [2 ^ nK] ++ [p / 2 ^ nK] = env ++ [2 ^ nK, p / 2 ^ nK] := by simp
  have g1 : (env ++ [2 ^ nK, p / 2 ^ nK]).getD kp 0 = p := by
    rw [sr2lnkrexm_getD_left _ (by omega), ep]
  have g2 : (env ++ [2 ^ nK, p / 2 ^ nK]).getD (ℓ + 1) 0 = p / 2 ^ nK := by
    rw [← hℓ, sr2lnkrexm_getD_app]; rfl
  have g3 : (env ++ [2 ^ nK, p / 2 ^ nK]).getD ℓ 0 = 2 ^ nK := by
    rw [← hℓ, show env.length = env.length + 0 by rfl, sr2lnkrexm_getD_app]; rfl
  have hq : p / 2 ^ nK ≤ p := Nat.div_le_self _ _
  have hm : p / 2 ^ nK * 2 ^ nK ≤ p := Nat.div_mul_le_self _ _
  have mv := mul (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := ℓ + 1)
      (by simp; omega) g2 (hWn _ (by omega)))
    (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := ℓ) (by simp; omega) g3
      (hWn _ (by omega))) (hWn _ (by omega))
  have sb := sub (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := kp) (by simp; omega)
    g1 (hWn _ (by omega))) mv
  have hmod : p - p / 2 ^ nK * 2 ^ nK = p % 2 ^ nK := by
    rw [Nat.mod_eq_sub_mul_div, Nat.mul_comm]
  rw [hmod] at sb
  have hb' : Sr2lnkrexG W S PB D ν b (env ++ [2 ^ nK, p / 2 ^ nK] ++ [p % 2 ^ nK]) y tb := by
    simpa using hb
  have L := lett P2 (lett LD (by rw [E2]; exact lett sb hb'))
  refine L.mono ?_
  have t1 := sr2lkrta_ldT_le (x := p) (y := 2 ^ nK) hp hKB
  have : 30 * nK ≤ 30 * (B + 2) ^ 2 := by nlinarith
  nlinarith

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
# Shared-rows 2.8532298: kind RAM library, the TOFF fill (`ModSr2LayKindRamLibTupsAdJ`)

Prefix `sr2lkrta`. Round `i ≤ 2^nK·2^nK` of the TOFF fill (`sr2lkrtaToffE`, header word 12 =
`TOFF` = the fill target): `i = 0 ? 0 : TOFF[i−1] + (λ₁ = λ₂ ? 0 : 2^σ)` with `p = i − 1`,
`λ₁ = p / 2^nK`, `λ₂ = p % 2^nK`. Its value is `sr2lake3Off (sr2lkrtaBf g) i`
(**`Sr2lnkrexG.sr2lkrta_toff`**), so `TOFF[2^nK·2^nK] = nT` (`sr2lkrta_trips_len`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The TOFF fill body. -/
def sr2lkrtaToffE : Sr2lnkrexE :=
  lett (sub (v 2) (c 1)) (sr2lkrtaPairE 32 31
    (Sr2lnkrexE.eq (v 2) (c 0) (c 0) (add (ld (add (v 15) (v 31)))
      (Sr2lnkrexE.eq (v 33) (v 34) (c 0) (pow2 (sr2lkrtaCtxE 35 33 34 33 33 33 sr2lkrtaSigE))))))

/-- The time of a TOFF round. -/
def sr2lkrtaToffT (B : ℕ) : ℕ := sr2lkrtaET B + 2000 * (B + 2) ^ 2 + 4000 + 30 * B

theorem sr2lkrta_sigma_le (g : Sr2lvgPar) (hOK : g.OK) (l₁ l₂ : ℕ) :
    g.sigma l₁ l₂ ≤ g.NF + g.NO := by
  obtain ⟨hSF, -, hSO, -⟩ := hOK l₁
  have h1 : (g.xF l₁ l₂).card ≤ g.NF :=
    (Finset.card_le_card (Finset.sdiff_subset.trans hSF)).trans (by simp)
  have h2 : (g.xO l₁ l₂).card ≤ g.NO :=
    (Finset.card_le_card (Finset.sdiff_subset.trans hSO)).trans (by simp)
  unfold Sr2lvgPar.sigma; omega

theorem sr2lkrta_bf_le (g : Sr2lvgPar) (hOK : g.OK) (p : ℕ) :
    sr2lkrtaBf g p ≤ 2 ^ (g.NF + g.NO) := by
  unfold sr2lkrtaBf
  split_ifs
  · positivity
  · exact Nat.pow_le_pow_right (by norm_num) (sr2lkrta_sigma_le g hOK _ _)

theorem sr2lkrta_off_le (g : Sr2lvgPar) (hOK : g.OK) (i : ℕ) :
    sr2lake3Off (sr2lkrtaBf g) i ≤ i * 2 ^ (g.NF + g.NO) := by
  induction i with
  | zero => simp [sr2lake3Off]
  | succ i ih =>
    rw [sr2lkrta_off_succ, Nat.succ_mul]
    have := sr2lkrta_bf_le g hOK i
    omega

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 8000000 in
/-- **The TOFF round.** -/
theorem sr2lkrta_toff {g : Sr2lvgPar} {H i : ℕ} {hv : ℕ → ℕ} {B : ℕ} (hOK : g.OK)
    (hgv : hv 2 = g.NF ∧ hv 3 = g.NO ∧ hv 4 = g.nK ∧ hv 5 = g.FF ∧ hv 6 = g.FO)
    (hT : Sr2lkrtaTabs S PB D ν g (hv 0) (hv 1)) (hi : i ≤ 2 ^ g.nK * 2 ^ g.nK)
    (hprev : ∀ i' < i, ν (hv 12 + i') = (sr2lake3Off (sr2lkrtaBf g) i' : ℤ) ∧
      hv 12 + i' < S ∧ (hv 12 + i' < PB ∨ PB + D ≤ hv 12 + i'))
    (hsm : hv 7 < 2 ^ B ∧ hv 8 < 2 ^ B ∧ hv 9 < 2 ^ B)
    (hbig : hv 0 ≤ S ∧ hv 1 ≤ S ∧ hv 10 ≤ S ∧ PB ≤ S ∧ 3 ≤ S ∧ hv 12 ≤ S)
    (hB : 2 * g.nK + g.NF + g.NO < B) (hW : ((2 ^ (2 * B + 8) + S : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lkrtaToffE (sr2lkrtaE0 H PB i hv)
      (sr2lake3Off (sr2lkrtaBf g) i) (sr2lkrtaToffT B) := by
  obtain ⟨s7, s8, s9⟩ := hsm
  obtain ⟨b0, b1, b10, bP, b3, b12⟩ := hbig
  have hp8 : 2 ^ (2 * B + 8) = 2 ^ B * 2 ^ B * 256 := sr2lkrta_pow8 B
  have hBB : B < 2 ^ B := Nat.lt_two_pow_self
  have hB1 : 2 ^ B ≤ 2 ^ (2 * B + 8) := by rw [hp8]; nlinarith
  have hW0 : ((2 ^ (2 * B + 8) : ℕ) : ℤ) ≤ W := le_trans (by push_cast; linarith) hW
  have hSW : (S : ℤ) ≤ W := le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hW
  have hWn : ∀ m : ℕ, m ≤ 2 ^ (2 * B + 8) → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW0
  have hFF : g.FF ≤ g.NF := by
    have := card_le_card (hOK 0).1; rw [(hOK 0).2.1, card_range] at this; exact this
  have hFO : g.FO ≤ g.NO := by
    have := card_le_card (hOK 0).2.2.1; rw [(hOK 0).2.2.2, card_range] at this; exact this
  have hKK : 2 ^ g.nK * 2 ^ g.nK = 2 ^ (2 * g.nK) := by rw [← pow_add]; ring_nf
  have hNPR : 2 ^ g.nK * 2 ^ g.nK * 2 ^ (g.NF + g.NO) < 2 ^ B := by
    rw [hKK, ← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hNPR' : 2 ^ g.nK * 2 ^ g.nK < 2 ^ B := lt_of_le_of_lt
    (Nat.le_mul_of_pos_right _ (by positivity)) hNPR
  have hKB : 2 ^ g.nK < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpos : 1 ≤ 2 ^ g.nK := Nat.one_le_two_pow
  set E0 := sr2lkrtaE0 H PB i hv with hE0
  have hl0 : E0.length = 31 := sr2lkrta_e0_len H PB i hv
  obtain ⟨t0, t1, t2⟩ := sr2lkrta_e0_getD01 H PB i hv []
  rw [List.append_nil] at t0 t1 t2
  have g7 : E0.getD 7 0 = g.nK := by
    have := sr2lkrta_e0_getD H PB i hv [] (s := 4) (by omega)
    rw [List.append_nil] at this; rw [this, hgv.2.2.1]
  -- p = i − 1
  have sp := sub (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E0) (k := 2)
    (by omega) t2 (hWn _ (by omega))) (c (env := E0) (n := 1) (hWn _ (by omega)))
  set p := i - 1 with hp
  have hpB : p < 2 ^ B := by omega
  set E1 := E0 ++ [p] with hE1
  have hl1 : E1.length = 32 := by simp [hE1, hl0]
  set E2 := E1 ++ [2 ^ g.nK, p / 2 ^ g.nK, p % 2 ^ g.nK] with hE2
  have hl2 : E2.length = 35 := by simp [hE2, hl1]
  have G2 : ∀ k, k < 31 → E2.getD k 0 = E0.getD k 0 := fun k hk => by
    rw [hE2, hE1, List.append_assoc, sr2lnkrexm_getD_left _ (by omega)]
  have g31 : E2.getD 31 0 = p := by
    rw [hE2, hE1, List.append_assoc, show 31 = E0.length + 0 by omega, sr2lnkrexm_getD_app]; rfl
  have g33 : E2.getD 33 0 = p / 2 ^ g.nK := by
    rw [hE2, show 33 = E1.length + 1 by omega, sr2lnkrexm_getD_app]; rfl
  have g34 : E2.getD 34 0 = p % 2 ^ g.nK := by
    rw [hE2, show 34 = E1.length + 2 by omega, sr2lnkrexm_getD_app]; rfl
  have g15 : E2.getD 15 0 = hv 12 := by
    rw [G2 15 (by omega)]
    have := sr2lkrta_e0_getD H PB i hv [] (s := 12) (by omega)
    rw [List.append_nil] at this; exact this
  have hl1' : p / 2 ^ g.nK < 2 ^ g.nK := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; simp [hp]
    · exact Nat.div_lt_of_lt_mul (by omega)
  have hl2' : p % 2 ^ g.nK < 2 ^ g.nK := Nat.mod_lt _ (by positivity)
  -- the crossing count
  have hHd : Sr2lkrtaHdr E2 g (hv 0) (hv 1) (hv 7) (hv 8) (hv 9) (hv 10) (hv 11) := by
    have := sr2lkrta_hdr (H := H) (PB := PB) (i := i) (hv := hv)
      ([p] ++ [2 ^ g.nK, p / 2 ^ g.nK, p % 2 ^ g.nK]) hgv
    rwa [← List.append_assoc] at this
  have H' := sr2lkrta_H_of (W := W) (B := B) hOK hT hl1' hl2' hSW (by omega) hW0
  have sg := sr2lkrta_sigE (y := p / 2 ^ g.nK) (numR := hv 7) (nP := hv 8) (SL := hv 9)
    (INV := hv 10) (z := p / 2 ^ g.nK) (X := p / 2 ^ g.nK) (PB' := PB) H'
  have cx := sr2lkrta_ctx (M := 2 ^ B) (ℓ := 35) (k1 := 33) (k2 := 34) (kz := 33) (kx := 33) (ky := 33)
    hHd hl2 ⟨by omega, by omega, by omega, by omega, by omega⟩ g33 g34 g33 g33 g33
    (by rw [G2 1 (by omega), t1])
    ⟨b0, b1, by omega, by omega, by omega, by omega, by omega, s7.le, s8.le, s9.le, b10,
      by omega, by omega, bP, by omega, by omega, by omega⟩
    (le_trans (by push_cast; nlinarith) hW) sg
  have hσ := sr2lkrta_sigma_le g hOK (p / 2 ^ g.nK) (p % 2 ^ g.nK)
  have hσB : 2 ^ g.sigma (p / 2 ^ g.nK) (p % 2 ^ g.nK) ≤ 2 ^ (g.NF + g.NO) :=
    Nat.pow_le_pow_right (by norm_num) hσ
  have hNB : 2 ^ (g.NF + g.NO) < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have pw := pow2 cx (hWn _ (by rw [hp8]; nlinarith))
  have hbf : (if p / 2 ^ g.nK = p % 2 ^ g.nK then 0
      else 2 ^ g.sigma (p / 2 ^ g.nK) (p % 2 ^ g.nK)) = sr2lkrtaBf g p := rfl
  have eqI := Sr2lnkrexG.eq
    (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 33) (by omega) g33
      (hWn _ (by omega)))
    (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 34) (by omega) g34
      (hWn _ (by omega)))
    (fun _ => c (env := E2) (n := 0) (hWn _ (by omega))) (fun _ => pw)
  rw [hbf] at eqI
  have hoff := sr2lkrta_off_le g hOK i
  -- the main branch
  have main : i ≠ 0 → Sr2lnkrexG W S PB D ν (Sr2lnkrexE.add (Sr2lnkrexE.ld
      (Sr2lnkrexE.add (Sr2lnkrexE.v 15) (Sr2lnkrexE.v 31)))
      (Sr2lnkrexE.eq (Sr2lnkrexE.v 33) (Sr2lnkrexE.v 34) (Sr2lnkrexE.c 0)
        (Sr2lnkrexE.pow2 (sr2lkrtaCtxE 35 33 34 33 33 33 sr2lkrtaSigE)))) E2
      (sr2lake3Off (sr2lkrtaBf g) i)
      (15 + 15 + 20 + 15 + (15 + 15 + 12 + max 10
        (sr2lkrtaET B + 18 * 100 + 50 + 30 * g.sigma (p / 2 ^ g.nK) (p % 2 ^ g.nK))) + 20) := by
    intro hi0
    obtain ⟨q1, q2, q3⟩ := hprev p (by omega)
    have ad := add (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 15) (by omega) g15
      (le_trans (by exact_mod_cast b12) hSW)) (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 31)
      (by omega) g31 (hWn _ (by omega))) (le_trans (by exact_mod_cast (show hv 12 + p ≤ S by omega)) hSW)
    have hoffp := sr2lkrta_off_le g hOK p
    have ldd := ldv ad q2 q3 q1 (hWn _ (by
      have : p * 2 ^ (g.NF + g.NO) ≤ 2 ^ B := by
        calc p * 2 ^ (g.NF + g.NO) ≤ 2 ^ g.nK * 2 ^ g.nK * 2 ^ (g.NF + g.NO) :=
              Nat.mul_le_mul_right _ (by omega)
          _ ≤ 2 ^ B := hNPR.le
      rw [hp8]; nlinarith))
    have hi1 : i = p + 1 := by omega
    have e : sr2lake3Off (sr2lkrtaBf g) i = sr2lake3Off (sr2lkrtaBf g) p + sr2lkrtaBf g p := by
      rw [hi1, sr2lkrta_off_succ]
    rw [e]
    exact add ldd eqI (hWn _ (by
      rw [← e]
      have : i * 2 ^ (g.NF + g.NO) ≤ 2 ^ B := by
        calc i * 2 ^ (g.NF + g.NO) ≤ 2 ^ g.nK * 2 ^ g.nK * 2 ^ (g.NF + g.NO) :=
              Nat.mul_le_mul_right _ hi
          _ ≤ 2 ^ B := hNPR.le
      rw [hp8]; nlinarith))
  have zero : i = 0 → Sr2lnkrexG W S PB D ν (Sr2lnkrexE.c 0) E2 (sr2lake3Off (sr2lkrtaBf g) i) 10 := by
    intro h0; subst h0
    exact c (n := 0) (hWn _ (by omega))
  have top := Sr2lnkrexG.eq (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 2)
      (by omega) (by rw [G2 2 (by omega), t2]) (hWn _ (by omega)))
    (c (env := E2) (n := 0) (hWn _ (by omega))) zero main
  have hval : (if i = 0 then sr2lake3Off (sr2lkrtaBf g) i else sr2lake3Off (sr2lkrtaBf g) i) =
      sr2lake3Off (sr2lkrtaBf g) i := by split_ifs <;> rfl
  rw [hval] at top
  have pr := sr2lkrta_pair (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E1)
    (ℓ := 32) (kp := 31) (B := B) hl1 (by omega) (by omega)
    (by rw [hE1, show 31 = E0.length + 0 by omega, sr2lnkrexm_getD_app]; rfl)
    (by rw [hE1, sr2lnkrexm_getD_left _ (by omega), g7]) hpB (by omega) hW0 top
  refine (lett sp pr).mono ?_
  unfold sr2lkrtaToffT
  have : 30 * g.sigma (p / 2 ^ g.nK) (p % 2 ^ g.nK) ≤ 30 * B := by omega
  omega

end Sr2lnkrexG

open Light

set_option maxHeartbeats 2000000 in
/-- **The TOFF fill**: `TOFF[i] = sr2lake3Off (sr2lkrtaBf g) i` for `i ≤ 2^nK·2^nK`
(`TOFF = hv 12`). -/
theorem sr2lkrta_toff_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaToffE)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {g : Sr2lvgPar} {H PB D B : ℕ}
    {hv : ℕ → ℕ} (hOK : g.OK)
    (hH : ∀ s < 28, μ (H + s) = hv s ∧ H + s < PB ∧
      (H + s < hv 12 ∨ hv 12 + (2 ^ g.nK * 2 ^ g.nK + 1) ≤ H + s) ∧ (hv s : ℤ) ≤ lim.word)
    (hgv : hv 2 = g.NF ∧ hv 3 = g.NO ∧ hv 4 = g.nK ∧ hv 5 = g.FF ∧ hv 6 = g.FO)
    (hsf : ∀ l < 2 ^ g.nK, ∀ s < g.NF, μ (hv 0 + l * g.NF + s) = sr2lkrlMem (g.SF l) s ∧
      hv 0 + l * g.NF + s < PB ∧ (hv 0 + l * g.NF + s < hv 12 ∨
        hv 12 + (2 ^ g.nK * 2 ^ g.nK + 1) ≤ hv 0 + l * g.NF + s))
    (hso : ∀ l < 2 ^ g.nK, ∀ s < g.NO, μ (hv 1 + l * g.NO + s) = sr2lkrlMem (g.SO l) s ∧
      hv 1 + l * g.NO + s < PB ∧ (hv 1 + l * g.NO + s < hv 12 ∨
        hv 12 + (2 ^ g.nK * 2 ^ g.nK + 1) ≤ hv 1 + l * g.NO + s))
    (hAP : hv 12 + (2 ^ g.nK * 2 ^ g.nK + 1) ≤ PB)
    (hD : 3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaToffE) ≤ D)
    (hsp : PB + D ≤ lim.space) (hd : d + 1 < lim.depth)
    (hsm : hv 7 < 2 ^ B ∧ hv 8 < 2 ^ B ∧ hv 9 < 2 ^ B)
    (hbig : hv 0 ≤ lim.space ∧ hv 1 ≤ lim.space ∧ hv 10 ≤ lim.space ∧ 3 ≤ lim.space)
    (hB : 2 * g.nK + g.NF + g.NO < B) (hW : ((2 ^ (2 * B + 8) + lim.space : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(hv 12 : ℤ), ((2 ^ g.nK * 2 ^ g.nK + 1 : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lake3FillT (2 ^ g.nK * 2 ^ g.nK + 1) (sr2lkrtaToffT B + 80 * 28 + 40))
      fun r μ' => r = 0 ∧
        (∀ i < 2 ^ g.nK * 2 ^ g.nK + 1, μ' (hv 12 + i) = (sr2lake3Off (sr2lkrtaBf g) i : ℤ)) ∧
        ∀ x < PB, (x < hv 12 ∨ hv 12 + (2 ^ g.nK * 2 ^ g.nK + 1) ≤ x) → μ' x = μ x := by
  have hsw : (lim.space : ℤ) ≤ lim.word := le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hW
  refine sr2lkrtaFillH_meets hp hq hdiv hpow hlog hv _ hAP hD hsp hsw hd hH
    fun i hi μc h1 h2 => ?_
  have hag : ∀ x < PB, (x < hv 12 ∨ hv 12 + (2 ^ g.nK * 2 ^ g.nK + 1) ≤ x) → μc x = μ x :=
    fun x hx hx' => h2 x hx (by omega)
  have e : ∀ x, x < PB → (x < hv 12 ∨ hv 12 + (2 ^ g.nK * 2 ^ g.nK + 1) ≤ x) →
      sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc x = μ x := fun x h1 h2 => by
    rw [sr2lake3_edIn_lt h1, hag x h1 h2]
  have hT : Sr2lkrtaTabs lim.space PB D (sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc) g
      (hv 0) (hv 1) := by
    refine ⟨fun l hl s hs => ?_, fun l hl s hs => ?_⟩
    · obtain ⟨a, b, c⟩ := hsf l hl s hs; exact ⟨by rw [e _ b c, a], by omega, Or.inl b⟩
    · obtain ⟨a, b, c⟩ := hso l hl s hs; exact ⟨by rw [e _ b c, a], by omega, Or.inl b⟩
  obtain ⟨b0, b1, b10, b3⟩ := hbig
  exact Sr2lnkrexG.sr2lkrta_toff hOK hgv hT (by omega)
    (fun i' hi' => ⟨by rw [sr2lake3_edIn_lt (by omega), h1 i' hi'], by omega,
      Or.inl (by omega)⟩) hsm ⟨b0, b1, b10, by omega, b3, by omega⟩ hB hW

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
# Shared-rows 2.8532298: kind RAM library, the tuple table LT (`ModSr2LayKindRamLibTupsAdK`)

Prefix `sr2lkrta`. Round `i < 3 nT` of the LT fill (`sr2lkrtaLtE`, `nT = TOFF[NPR]`):
`τ = i / 3`, `f = i − 3τ`, `p` = binary search of `τ` in TOFF (`sr2lake3BsE`), `λ₁ = p / 2^nK`,
`λ₂ = p % 2^nK`, `z = τ − TOFF[p]`; the value is word `f` of `sr2lvlTrip g τ`
(**`Sr2lnkrexG.sr2lkrta_lt`**, via `sr2lake3_bs_eq` and `sr2lkrta_trips_getD`), and
**`sr2lkrta_lt_meets`**.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The LT fill body. -/
def sr2lkrtaLtE : Sr2lnkrexE :=
  lett (sr2lnkrexmLdiv 31 (v 2) (c 3)) (lett (sub (v 2) (mul (v 31) (c 3)))
    (lett (sr2lake3BsE 33 15 16 31) (sr2lkrtaPairE 34 33
      (lett (sub (v 31) (ld (add (v 15) (v 33))))
        (Sr2lnkrexE.eq (v 32) (c 0) (v 35) (Sr2lnkrexE.eq (v 32) (c 1) (v 36) (v 37)))))))

/-- The time of an LT round (`m` the last TOFF index). -/
def sr2lkrtaLtT (B m : ℕ) : ℕ := 4000 * (B + 2) ^ 2 + sr2lake3BsT m + 1000

theorem sr2lkrta_e0_app (H PB i : ℕ) (hv : ℕ → ℕ) (xs : List ℕ) (k : ℕ) :
    (sr2lkrtaE0 H PB i hv ++ xs).getD (31 + k) 0 = xs.getD k 0 := by
  rw [← sr2lkrta_e0_len H PB i hv]; exact sr2lnkrexm_getD_app _ _ _



namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 8000000 in
/-- **The LT round.** -/
theorem sr2lkrta_lt {g : Sr2lvgPar} {H i : ℕ} {hv : ℕ → ℕ} {B : ℕ} (hOK : g.OK)
    (h4 : hv 4 = g.nK) (h13 : hv 13 = 2 ^ g.nK * 2 ^ g.nK)
    (hi : i < 3 * sr2lake3Off (sr2lkrtaBf g) (2 ^ g.nK * 2 ^ g.nK))
    (htab : ∀ c ≤ 2 ^ g.nK * 2 ^ g.nK, ν (hv 12 + c) = (sr2lake3Off (sr2lkrtaBf g) c : ℤ) ∧
      hv 12 + c < S ∧ (hv 12 + c < PB ∨ PB + D ≤ hv 12 + c))
    (hb12 : hv 12 ≤ S) (hB : 2 * g.nK + g.NF + g.NO + 3 < B)
    (hW : ((2 ^ (2 * B + 8) + S : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lkrtaLtE (sr2lkrtaE0 H PB i hv)
      ((sr2lkrtaTw (sr2lvlTrip g (i / 3))).getD (i % 3) 0)
      (sr2lkrtaLtT B (2 ^ g.nK * 2 ^ g.nK)) := by
  have hp8 : 2 ^ (2 * B + 8) = 2 ^ B * 2 ^ B * 256 := sr2lkrta_pow8 B
  have hBB : B < 2 ^ B := Nat.lt_two_pow_self
  have hB1 : 2 ^ B ≤ 2 ^ (2 * B + 8) := by rw [hp8]; nlinarith
  have hW0 : ((2 ^ (2 * B + 8) : ℕ) : ℤ) ≤ W := le_trans (by push_cast; linarith) hW
  have hSW : (S : ℤ) ≤ W := le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hW
  have hWn : ∀ m : ℕ, m ≤ 2 ^ (2 * B + 8) → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW0
  have hWB : ∀ m : ℕ, m ≤ 2 ^ B → (m : ℤ) ≤ W := fun m hm => hWn m (le_trans hm hB1)
  set NPR := 2 ^ g.nK * 2 ^ g.nK with hNPR
  set nT := sr2lake3Off (sr2lkrtaBf g) NPR with hnT
  have hKK : NPR = 2 ^ (2 * g.nK) := by rw [hNPR, ← pow_add]; ring_nf
  have hoff := sr2lkrta_off_le g hOK NPR
  have hNB : NPR * 2 ^ (g.NF + g.NO) * 8 < 2 ^ B := by
    rw [hKK, ← pow_add, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpos : 1 ≤ 2 ^ (g.NF + g.NO) := Nat.one_le_two_pow
  have hX : 1 ≤ NPR * 2 ^ (g.NF + g.NO) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hnTB : 3 * nT + 3 < 2 ^ B := by omega
  have hNPB : NPR < 2 ^ B := by
    have : NPR ≤ NPR * 2 ^ (g.NF + g.NO) := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  set E0 := sr2lkrtaE0 H PB i hv with hE0
  have hl0 : E0.length = 31 := sr2lkrta_e0_len H PB i hv
  have g2 : E0.getD 2 0 = i := by
    have := (sr2lkrta_e0_getD01 H PB i hv []).2.2; rwa [List.append_nil] at this
  have G : ∀ (xs : List ℕ) (s : ℕ), s < 28 → (E0 ++ xs).getD (3 + s) 0 = hv s := fun xs s hs =>
    sr2lkrta_e0_getD H PB i hv xs hs
  have A : ∀ (xs : List ℕ) (k : ℕ), (E0 ++ xs).getD (31 + k) 0 = xs.getD k 0 :=
    sr2lkrta_e0_app H PB i hv
  set τ := i / 3 with hτ
  set f := i % 3 with hf
  have hτT : τ < nT := by omega
  -- τ = i / 3
  have D3 := ldiv (ℓ := 31) hl0 (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 2)
    (by omega) g2 (hWn _ (by omega))) (c (env := E0 ++ [i]) (n := 3) (hWn _ (by omega)))
    (by norm_num) (hWn _ (by rw [hp8]; nlinarith))
  -- f = i − 3τ
  have mv := mul (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E0 ++ [τ]) (k := 31)
    (y := τ) (by simp [hl0]) (by rw [show 31 = 31 + 0 by rfl, A] <;> rfl) (hWB _ (by omega)))
    (c (env := E0 ++ [τ]) (n := 3) (hWB _ (by omega))) (hWB _ (by omega))
  have sf := sub (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E0 ++ [τ]) (k := 2)
    (by simp [hl0]) (by rw [sr2lnkrexm_getD_left _ (by omega), g2]) (hWn _ (by omega))) mv
  have hfe : i - τ * 3 = f := by omega
  rw [hfe] at sf
  -- p = binary search
  have hmono := sr2lake3_off_mono (sr2lkrtaBf g)
  have BS := bs (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E0 ++ [τ, f])
    (ℓ := 33) (kA := 15) (km := 16) (kg := 31) (A := hv 12) (m := NPR) (g := τ)
    (sr2lake3Off (sr2lkrtaBf g)) (by simp [hl0]) (by omega) (by omega) (by omega)
    (G _ 12 (by omega)) (by rw [G _ 13 (by omega), h13]) (by rw [show 31 = 31 + 0 by rfl, A] <;> rfl)
    (fun c hc => by
      obtain ⟨a, b, d⟩ := htab c hc
      have : sr2lake3Off (sr2lkrtaBf g) c ≤ nT := hmono hc
      exact ⟨a, b, d, hWn _ (by omega)⟩) hSW (hWn _ (by rw [hp8]; nlinarith))
  rw [sr2lake3_bs_eq _ hmono (by simp [sr2lake3Off]) Nat.lt_log2_self] at BS
  set p := sr2lkrtaPOf g τ with hpdef
  have hpN : p < NPR := sr2lkrta_pOf_lt g hτT
  have hpe : Nat.findGreatest (fun c => sr2lake3Off (sr2lkrtaBf g) c ≤ τ) NPR = p := rfl
  rw [hpe] at BS
  -- z = τ − TOFF[p]
  set E3 := E0 ++ [τ, f, p] with hE3
  set E4 := E3 ++ [2 ^ g.nK, p / 2 ^ g.nK, p % 2 ^ g.nK] with hE4
  have hl4 : E4.length = 37 := by simp [hE4, hE3, hl0]
  have hE4' : E4 = E0 ++ [τ, f, p, 2 ^ g.nK, p / 2 ^ g.nK, p % 2 ^ g.nK] := by simp [hE4, hE3]
  obtain ⟨q1, q2, q3⟩ := htab p hpN.le
  have ad := add (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E4) (k := 15)
      (by omega) (by rw [hE4', G _ 12 (by omega)]) (le_trans (by exact_mod_cast hb12) hSW))
    (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E4) (k := 33) (y := p) (by omega)
      (by rw [hE4', show 33 = 31 + 2 by rfl, A] <;> rfl) (hWB _ (by omega)))
    (le_trans (by exact_mod_cast (show hv 12 + p ≤ S by omega)) hSW)
  have hpo : sr2lake3Off (sr2lkrtaBf g) p ≤ nT := hmono hpN.le
  have ldz := ldv ad q2 q3 q1 (hWB _ (by omega))
  have sz := sub (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E4) (k := 31)
    (y := τ) (by omega) (by rw [hE4', show 31 = 31 + 0 by rfl, A] <;> rfl) (hWB _ (by omega))) ldz
  set z := τ - sr2lake3Off (sr2lkrtaBf g) p with hz
  -- the selection
  set E5 := E4 ++ [z] with hE5
  have hE5' : E5 = E0 ++ [τ, f, p, 2 ^ g.nK, p / 2 ^ g.nK, p % 2 ^ g.nK, z] := by
    simp [hE5, hE4']
  have w5 : ∀ k u, k < 7 → [τ, f, p, 2 ^ g.nK, p / 2 ^ g.nK, p % 2 ^ g.nK, z].getD k 0 = u →
      u ≤ 2 ^ B → Sr2lnkrexG W S PB D ν (Sr2lnkrexE.v (31 + k)) E5 u 15 := fun k u hk h hu =>
    vat (by rw [hE5']; simp [hl0]; omega) (by rw [hE5', A, h]) (hWB _ hu)
  have hl₁ : p / 2 ^ g.nK ≤ p := Nat.div_le_self _ _
  have hl₂ : p % 2 ^ g.nK ≤ p := Nat.mod_le _ _
  have sel := Sr2lnkrexG.eq (w5 1 f (by omega) rfl (by omega))
    (c (env := E5) (n := 0) (hWB _ (by omega)))
    (fun _ => w5 4 (p / 2 ^ g.nK) (by omega) rfl (by omega))
    (fun _ => Sr2lnkrexG.eq (w5 1 f (by omega) rfl (by omega))
      (c (env := E5) (n := 1) (hWB _ (by omega)))
      (fun _ => w5 5 (p % 2 ^ g.nK) (by omega) rfl (by omega))
      (fun _ => w5 6 z (by omega) rfl (by omega)))
  have hval : (if f = 0 then p / 2 ^ g.nK else if f = 1 then p % 2 ^ g.nK else z) =
      (sr2lkrtaTw (sr2lvlTrip g τ)).getD f 0 := by
    rw [sr2lkrta_trips_getD g hτT]
    have : f < 3 := Nat.mod_lt _ (by norm_num)
    unfold sr2lkrtaTw
    interval_cases f <;> rfl
  rw [hval] at sel
  have L5 := lett sz sel
  have PR := sr2lkrta_pair (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E3) (ℓ := 34)
    (kp := 33) (p := p) (nK := g.nK) (B := B) (by simp [hE3, hl0]) (by omega) (by omega)
    (by rw [hE3, show 33 = 31 + 2 by rfl, A] <;> rfl) (by rw [hE3, G _ 4 (by omega), h4])
    (by omega) (by omega) hW0 L5
  have e3 : E0 ++ [τ, f] ++ [p] = E3 := by simp [hE3]
  have e2 : E0 ++ [τ] ++ [f] = E0 ++ [τ, f] := by simp
  have L := lett D3 (lett sf (by rw [e2]; exact lett BS (by rw [e3]; exact PR)))
  refine L.mono ?_
  unfold sr2lkrtaLtT
  have t1 := sr2lkrta_ldT_le (x := i) (y := 3) (B := B) (by omega) (by omega)
  have : (B + 2) ^ 2 ≥ 1 := Nat.one_le_pow _ _ (by omega)
  omega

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
# Shared-rows 2.8532298: kind RAM library, the LT fill wrapper (`ModSr2LayKindRamLibTupsAdL`)

Prefix `sr2lkrta`.
* `sr2lkrtaUT B = 100000 · (B+2)^3`: the **uniform round time** of the adapter fills (every fill
  of AdL…AdR runs `sr2lake3FillT n (sr2lkrtaUT B + 80 * 28 + 40)`); `sr2lkrta_fillT_mono`,
  `sr2lkrta_bsT_le`.
* **`sr2lkrta_lt_meets`**: the call-fill of the tuple table `LT = hv 11` over `i < 3 nT`
  (`nT = TOFF[NPR] = sr2lake3Off (sr2lkrtaBf g) (2^nK·2^nK)`), with body `sr2lkrtaLtE` (rule
  `Sr2lnkrexG.sr2lkrta_lt`). TOFF at `hv 12` is read only. Post in the form of
  `Sr2lkrtaLay.lt`: `LT[3τ + f] = (sr2lkrtaTw (sr2lvlTrip g τ)).getD f 0`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The uniform round time of the adapter fills. -/
def sr2lkrtaUT (B : ℕ) : ℕ := 100000 * (B + 2) ^ 3

theorem sr2lkrta_fillT_mono (n : ℕ) {t t' : ℕ} (h : t ≤ t') :
    sr2lake3FillT n t ≤ sr2lake3FillT n t' := by
  unfold sr2lake3FillT; have := Nat.mul_le_mul_left n (Nat.add_le_add_right h 30); omega

theorem sr2lkrta_log2_le {m B : ℕ} (hm : m < 2 ^ B) : Nat.log2 m ≤ B := by
  by_cases h : m = 0
  · subst h; simp [Nat.log2_zero]
  · exact ((Nat.log2_lt h).2 hm).le

theorem sr2lkrta_bsT_le {m B : ℕ} (hm : m < 2 ^ B) : sr2lake3BsT m ≤ 1000 * (B + 2) ^ 2 := by
  have hl := sr2lkrta_log2_le hm
  unfold sr2lake3BsT srLog2Steps
  have : (Nat.log2 m + 1) * (600 + 30 * Nat.log2 m) ≤ (B + 1) * (600 + 30 * B) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

theorem sr2lkrta_ltT_le {m B : ℕ} (hm : m < 2 ^ B) : sr2lkrtaLtT B m ≤ sr2lkrtaUT B := by
  have := sr2lkrta_bsT_le hm
  unfold sr2lkrtaLtT sr2lkrtaUT
  have h1 : (B + 2) ^ 2 ≤ (B + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 1 ≤ (B + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

theorem sr2lkrta_et_le (B : ℕ) : sr2lkrtaET B + 3000 * (B + 2) ^ 2 + 30000 ≤
    sr2lkrtaUT B - 70000 * (B + 2) ^ 3 := by
  unfold sr2lkrtaET sr2lkrtaUT
  have h1 : (B + 2) ^ 2 ≤ (B + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 8 ≤ (B + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (B + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  omega

/-- The label fills (`CRT`, `CJT`) fit the uniform round time. -/
theorem sr2lkrta_LT_le (B : ℕ) : sr2lkrtaLT B ≤ sr2lkrtaUT B := by
  have := sr2lkrta_et_le B; unfold sr2lkrtaLT; omega


set_option maxHeartbeats 2000000 in
/-- **The LT fill**: `LT[3τ + f] = word f of sr2lvlTrip g τ` for `τ < nT` (`LT = hv 11`). -/
theorem sr2lkrta_lt_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaLtE)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {g : Sr2lvgPar} {H PB D B : ℕ}
    {hv : ℕ → ℕ} (hOK : g.OK)
    (hH : ∀ s < 28, μ (H + s) = hv s ∧ H + s < PB ∧
      (H + s < hv 11 ∨ hv 11 + 3 * sr2lake3Off (sr2lkrtaBf g) (2 ^ g.nK * 2 ^ g.nK) ≤ H + s) ∧
      (hv s : ℤ) ≤ lim.word)
    (h4 : hv 4 = g.nK) (h13 : hv 13 = 2 ^ g.nK * 2 ^ g.nK)
    (htof : ∀ c ≤ 2 ^ g.nK * 2 ^ g.nK, μ (hv 12 + c) = (sr2lake3Off (sr2lkrtaBf g) c : ℤ) ∧
      hv 12 + c < PB ∧ (hv 12 + c < hv 11 ∨
        hv 11 + 3 * sr2lake3Off (sr2lkrtaBf g) (2 ^ g.nK * 2 ^ g.nK) ≤ hv 12 + c))
    (hAP : hv 11 + 3 * sr2lake3Off (sr2lkrtaBf g) (2 ^ g.nK * 2 ^ g.nK) ≤ PB)
    (hD : 3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaLtE) ≤ D)
    (hsp : PB + D ≤ lim.space) (hd : d + 1 < lim.depth)
    (hB : 2 * g.nK + g.NF + g.NO + 3 < B) (hW : ((2 ^ (2 * B + 8) + lim.space : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(hv 11 : ℤ), ((3 * sr2lake3Off (sr2lkrtaBf g) (2 ^ g.nK * 2 ^ g.nK) : ℕ) : ℤ),
        (H : ℤ), (PB : ℤ)] μ
      (sr2lake3FillT (3 * sr2lake3Off (sr2lkrtaBf g) (2 ^ g.nK * 2 ^ g.nK))
        (sr2lkrtaUT B + 80 * 28 + 40))
      fun r μ' => r = 0 ∧
        (∀ τ < sr2lake3Off (sr2lkrtaBf g) (2 ^ g.nK * 2 ^ g.nK), ∀ f < 3,
          μ' (hv 11 + 3 * τ + f) = ((sr2lkrtaTw (sr2lvlTrip g τ)).getD f 0 : ℤ)) ∧
        ∀ x < PB, (x < hv 11 ∨ hv 11 + 3 * sr2lake3Off (sr2lkrtaBf g) (2 ^ g.nK * 2 ^ g.nK) ≤ x) →
          μ' x = μ x := by
  have hsw : (lim.space : ℤ) ≤ lim.word := le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hW
  have hb12 : hv 12 ≤ lim.space := by have := (htof 0 (Nat.zero_le _)).2.1; omega
  have hKB : 2 ^ g.nK * 2 ^ g.nK < 2 ^ B := by
    rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have M := sr2lkrtaFillH_meets hp hq hdiv hpow hlog hv
    (fun i => (sr2lkrtaTw (sr2lvlTrip g (i / 3))).getD (i % 3) 0) hAP hD hsp hsw hd hH
    (t := sr2lkrtaLtT B (2 ^ g.nK * 2 ^ g.nK)) fun i hi μc h1 h2 => by
      refine Sr2lnkrexG.sr2lkrta_lt hOK h4 h13 hi (fun c hc => ?_) (by omega) hB hW
      obtain ⟨a, b, e⟩ := htof c hc
      refine ⟨?_, by omega, Or.inl b⟩
      rw [sr2lake3_edIn_lt b, h2 _ b (by omega), a]
  refine M.mono (sr2lkrta_fillT_mono _ (by have := sr2lkrta_ltT_le (B := B) hKB; omega))
    fun r μ' ⟨h1, h2, h3⟩ => ⟨h1, fun τ hτ f hf => ?_, h3⟩
  have e := h2 (3 * τ + f) (by omega)
  rw [show (3 * τ + f) / 3 = τ by omega, show (3 * τ + f) % 3 = f by omega,
    ← Nat.add_assoc] at e
  exact e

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
# Shared-rows 2.8532298: kind RAM library, the prefix-sum fills PV / PJ / PS (`ModSr2LayKindRamLibTupsAdN`)

Prefix `sr2lkrta`. Round `i ≤ nT` of a prefix fill at header word `sA` (body
`sr2lkrtaPfxE sA inc`): `i = 0 ? 0 : A[i−1] + inc`, where `inc` (at level 31 = `i − 1`) reads
the increment `w (i−1)`. So `A[i] = Σ_{j<i} w j` (**`sr2lkrta_pfx_meets`**).
* `sr2lkrtaInc1E sX`: `X[i−1]` — **`sr2lkrta_pfx1_meets`** (PV: `sA = 17, sX = 15`;
  PJ: `sA = 18, sX = 16`);
* `sr2lkrtaInc2E sX sY`: `X[i−1]·Y[i−1]` — **`sr2lkrta_pfx2_meets`** (PS: `sA = 19, sX = 15,
  sY = 16`; with `x = lab.cR`, `y = lab.cJ` the value is `sr2lkrtSB lab i`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The prefix-sum body (target at header word `sA`). -/
def sr2lkrtaPfxE (sA : ℕ) (inc : Sr2lnkrexE) : Sr2lnkrexE :=
  Sr2lnkrexE.eq (v 2) (c 0) (c 0)
    (lett (sub (v 2) (c 1)) (add (ld (add (v (3 + sA)) (v 31))) inc))

/-- The increment `X[i−1]` (array at header word `sX`). -/
def sr2lkrtaInc1E (sX : ℕ) : Sr2lnkrexE := ld (add (v (3 + sX)) (v 31))

/-- The increment `X[i−1]·Y[i−1]`. -/
def sr2lkrtaInc2E (sX sY : ℕ) : Sr2lnkrexE := mul (sr2lkrtaInc1E sX) (sr2lkrtaInc1E sY)


namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lkrta_inc1 {sX H PB' i p y : ℕ} {hv : ℕ → ℕ} (hs : sX < 28) (hSW : (S : ℤ) ≤ W)
    (h : ν (hv sX + p) = y ∧ hv sX + p < S ∧ (hv sX + p < PB ∨ PB + D ≤ hv sX + p))
    (hy : (y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lkrtaInc1E sX) (sr2lkrtaE0 H PB' i hv ++ [p]) y 65 := by
  have hl : (sr2lkrtaE0 H PB' i hv ++ [p]).length = 32 := by simp [sr2lkrta_e0_len]
  have hle : ∀ m : ℕ, m ≤ S → (m : ℤ) ≤ W := fun m hm => le_trans (by exact_mod_cast hm) hSW
  have a := add (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 3 + sX) (y := hv sX)
      (by omega) (sr2lkrta_e0_getD H PB' i hv [p] hs) (hle _ (by omega)))
    (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 31) (y := p) (by omega)
      (by have := sr2lkrta_e0_app H PB' i hv [p] 0; simpa using this) (hle _ (by omega)))
    (hle _ h.2.1.le)
  exact ldv a h.2.1 h.2.2 h.1 hy

theorem sr2lkrta_inc2 {sX sY H PB' i p x y : ℕ} {hv : ℕ → ℕ} (hs : sX < 28) (hs' : sY < 28)
    (hSW : (S : ℤ) ≤ W)
    (h : ν (hv sX + p) = x ∧ hv sX + p < S ∧ (hv sX + p < PB ∨ PB + D ≤ hv sX + p))
    (h' : ν (hv sY + p) = y ∧ hv sY + p < S ∧ (hv sY + p < PB ∨ PB + D ≤ hv sY + p))
    (hx : (x : ℤ) ≤ W) (hy : (y : ℤ) ≤ W) (hxy : ((x * y : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lkrtaInc2E sX sY) (sr2lkrtaE0 H PB' i hv ++ [p]) (x * y) 150 :=
  mul (sr2lkrta_inc1 hs hSW h hx) (sr2lkrta_inc1 hs' hSW h' hy) hxy

set_option maxHeartbeats 2000000 in
/-- **A prefix-sum round.** -/
theorem sr2lkrta_pfx {sA H i : ℕ} {inc : Sr2lnkrexE} {w : ℕ → ℕ} {hv : ℕ → ℕ} {tI : ℕ}
    (hs : sA < 28) (hSW : (S : ℤ) ≤ W) (hiS : i ≤ S) (hAS : hv sA ≤ S)
    (hprev : 0 < i → ν (hv sA + (i - 1)) = ((∑ j ∈ range (i - 1), w j : ℕ) : ℤ) ∧
      hv sA + (i - 1) < S ∧ (hv sA + (i - 1) < PB ∨ PB + D ≤ hv sA + (i - 1)))
    (hinc : 0 < i → Sr2lnkrexG W S PB D ν inc (sr2lkrtaE0 H PB i hv ++ [i - 1]) (w (i - 1)) tI)
    (hbW : ((∑ j ∈ range i, w j : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lkrtaPfxE sA inc) (sr2lkrtaE0 H PB i hv)
      (∑ j ∈ range i, w j) (tI + 200) := by
  have hle : ∀ m : ℕ, m ≤ S → (m : ℤ) ≤ W := fun m hm => le_trans (by exact_mod_cast hm) hSW
  have hl0 : (sr2lkrtaE0 H PB i hv).length = 31 := sr2lkrta_e0_len H PB i hv
  have g2 : (sr2lkrtaE0 H PB i hv).getD 2 0 = i := by
    have := (sr2lkrta_e0_getD01 H PB i hv []).2.2; rwa [List.append_nil] at this
  have top := Sr2lnkrexG.eq (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 2) (y := i)
      (by omega) g2 (hle _ hiS)) (c (env := sr2lkrtaE0 H PB i hv) (n := 0) (hle 0 (Nat.zero_le _)))
    (vp := ∑ j ∈ range i, w j) (vq := ∑ j ∈ range i, w j) (tp := 10) (tq := tI + 152)
    (fun h => by rw [h, range_zero, sum_empty]; exact c (hle 0 (Nat.zero_le _)))
    (fun h => by
      have hi0 : 0 < i := Nat.pos_of_ne_zero h
      obtain ⟨q1, q2, q3⟩ := hprev hi0
      have sp := sub (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 2) (y := i)
        (by omega) g2 (hle _ hiS)) (c (env := sr2lkrtaE0 H PB i hv) (n := 1) (hle 1 (by omega)))
      have ad := add (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
          (env := sr2lkrtaE0 H PB i hv ++ [i - 1]) (k := 3 + sA) (y := hv sA)
          (by simp [hl0]; omega) (sr2lkrta_e0_getD H PB i hv [i - 1] hs) (hle _ hAS))
        (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
          (env := sr2lkrtaE0 H PB i hv ++ [i - 1]) (k := 31) (y := i - 1) (by simp [hl0])
          (by have := sr2lkrta_e0_app H PB i hv [i - 1] 0; simpa using this) (hle _ (by omega)))
        (hle _ q2.le)
      have hsum : ∑ j ∈ range i, w j = ∑ j ∈ range (i - 1), w j + w (i - 1) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega]
        rw [sum_range_succ]
      have ld1 := ldv ad q2 q3 q1 (le_trans (by rw [hsum]; push_cast; linarith) hbW)
      have bd := add ld1 (hinc hi0) (by rw [← hsum]; exact hbW)
      rw [← hsum] at bd
      exact (lett sp bd).mono (by omega))
  rw [ite_self] at top
  exact top.mono (by have := le_max_right 10 (tI + 152); omega)

end Sr2lnkrexG

open Light

set_option maxHeartbeats 2000000 in
/-- **A prefix-sum fill**: `A[i] = Σ_{j<i} w j` for `i ≤ nT` (`A = hv sA`). -/
theorem sr2lkrta_pfx_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    {sA : ℕ} {inc : Sr2lnkrexE} (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog
      (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaPfxE sA inc))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {H PB D nT tI : ℕ} {hv : ℕ → ℕ}
    {w : ℕ → ℕ} (hs : sA < 28)
    (hH : ∀ s < 28, μ (H + s) = hv s ∧ H + s < PB ∧
      (H + s < hv sA ∨ hv sA + (nT + 1) ≤ H + s) ∧ (hv s : ℤ) ≤ lim.word)
    (hAP : hv sA + (nT + 1) ≤ PB)
    (hD : 3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaPfxE sA inc)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hinc : ∀ i ≤ nT, 0 < i → ∀ μc : ℕ → ℤ,
      (∀ x < PB, (x < hv sA ∨ hv sA + (nT + 1) ≤ x) → μc x = μ x) →
      Sr2lnkrexG lim.word lim.space PB D (sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc) inc
        (sr2lkrtaE0 H PB i hv ++ [i - 1]) (w (i - 1)) tI)
    (hbW : ((∑ j ∈ range nT, w j : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(hv sA : ℤ), ((nT + 1 : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lake3FillT (nT + 1) (tI + 200 + 80 * 28 + 40)) fun r μ' => r = 0 ∧
        (∀ i ≤ nT, μ' (hv sA + i) = ((∑ j ∈ range i, w j : ℕ) : ℤ)) ∧
        ∀ x < PB, (x < hv sA ∨ hv sA + (nT + 1) ≤ x) → μ' x = μ x := by
  have M := sr2lkrtaFillH_meets hp hq hdiv hpow hlog hv (fun i => ∑ j ∈ range i, w j) hAP hD
    hsp hsw hd hH (t := tI + 200) fun i hi μc h1 h2 => by
      have hb : ((∑ j ∈ range i, w j : ℕ) : ℤ) ≤ lim.word :=
        le_trans (by exact_mod_cast sum_le_sum_of_subset (range_subset_range.2 (by omega))) hbW
      refine Sr2lnkrexG.sr2lkrta_pfx hs hsw (by omega) (by omega) (fun hi0 => ?_)
        (fun hi0 => hinc i (by omega) hi0 μc (fun x hx hx' => h2 x hx (by omega))) hb
      refine ⟨?_, by omega, Or.inl (by omega)⟩
      rw [sr2lake3_edIn_lt (by omega), h1 (i - 1) (by omega)]
  exact M.mono le_rfl fun r μ' ⟨a, b, c3⟩ => ⟨a, fun i hi => b i (by omega), c3⟩

set_option maxHeartbeats 2000000 in
/-- **A one-array prefix fill** (PV: `sA = 17`, `sX = 15`; PJ: `sA = 18`, `sX = 16`):
`A[i] = Σ_{j<i} X[j]` for `i ≤ nT`. -/
theorem sr2lkrta_pfx1_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    {sA sX : ℕ} (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog
      (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaPfxE sA (sr2lkrtaInc1E sX)))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {H PB D nT B : ℕ} {hv : ℕ → ℕ}
    {x : ℕ → ℕ} (hs : sA < 28) (hsX : sX < 28)
    (hH : ∀ s < 28, μ (H + s) = hv s ∧ H + s < PB ∧
      (H + s < hv sA ∨ hv sA + (nT + 1) ≤ H + s) ∧ (hv s : ℤ) ≤ lim.word)
    (hx : ∀ j < nT, μ (hv sX + j) = (x j : ℤ) ∧ hv sX + j < PB ∧
      (hv sX + j < hv sA ∨ hv sA + (nT + 1) ≤ hv sX + j))
    (hAP : hv sA + (nT + 1) ≤ PB)
    (hD : 3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaPfxE sA (sr2lkrtaInc1E sX))) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hbW : ((∑ j ∈ range nT, x j : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(hv sA : ℤ), ((nT + 1 : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lake3FillT (nT + 1) (sr2lkrtaUT B + 80 * 28 + 40)) fun r μ' => r = 0 ∧
        (∀ i ≤ nT, μ' (hv sA + i) = ((∑ j ∈ range i, x j : ℕ) : ℤ)) ∧
        ∀ y < PB, (y < hv sA ∨ hv sA + (nT + 1) ≤ y) → μ' y = μ y := by
  have M := sr2lkrta_pfx_meets hp hq hdiv hpow hlog (w := x) (tI := 65) hs hH hAP hD hsp hsw hd
    (fun i hi hi0 μc hfr => by
      obtain ⟨a, b, c'⟩ := hx (i - 1) (by omega)
      have hs1 : x (i - 1) ≤ ∑ j ∈ range nT, x j :=
        single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (show i - 1 < nT by omega))
      refine Sr2lnkrexG.sr2lkrta_inc1 hsX hsw ⟨?_, by omega, Or.inl b⟩
        (le_trans (by exact_mod_cast hs1) hbW)
      rw [sr2lake3_edIn_lt b, hfr _ b c', a]) hbW
  refine M.mono (sr2lkrta_fillT_mono _ ?_) fun r μ' h => h
  have := sr2lkrta_et_le B; omega

set_option maxHeartbeats 2000000 in
/-- **A two-array prefix fill** (PS: `sA = 19`, `sX = 15`, `sY = 16`):
`A[i] = Σ_{j<i} X[j]·Y[j]` for `i ≤ nT`. -/
theorem sr2lkrta_pfx2_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    {sA sX sY : ℕ} (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog
      (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaPfxE sA (sr2lkrtaInc2E sX sY)))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {H PB D nT B : ℕ} {hv : ℕ → ℕ}
    {x y : ℕ → ℕ} (hs : sA < 28) (hsX : sX < 28) (hsY : sY < 28)
    (hH : ∀ s < 28, μ (H + s) = hv s ∧ H + s < PB ∧
      (H + s < hv sA ∨ hv sA + (nT + 1) ≤ H + s) ∧ (hv s : ℤ) ≤ lim.word)
    (hx : ∀ j < nT, μ (hv sX + j) = (x j : ℤ) ∧ hv sX + j < PB ∧
      (hv sX + j < hv sA ∨ hv sA + (nT + 1) ≤ hv sX + j) ∧ (x j : ℤ) ≤ lim.word)
    (hy : ∀ j < nT, μ (hv sY + j) = (y j : ℤ) ∧ hv sY + j < PB ∧
      (hv sY + j < hv sA ∨ hv sA + (nT + 1) ≤ hv sY + j) ∧ (y j : ℤ) ≤ lim.word)
    (hAP : hv sA + (nT + 1) ≤ PB)
    (hD : 3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaPfxE sA (sr2lkrtaInc2E sX sY))) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hbW : ((∑ j ∈ range nT, x j * y j : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(hv sA : ℤ), ((nT + 1 : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lake3FillT (nT + 1) (sr2lkrtaUT B + 80 * 28 + 40)) fun r μ' => r = 0 ∧
        (∀ i ≤ nT, μ' (hv sA + i) = ((∑ j ∈ range i, x j * y j : ℕ) : ℤ)) ∧
        ∀ z < PB, (z < hv sA ∨ hv sA + (nT + 1) ≤ z) → μ' z = μ z := by
  have M := sr2lkrta_pfx_meets hp hq hdiv hpow hlog (w := fun j => x j * y j) (tI := 150) hs hH
    hAP hD hsp hsw hd
    (fun i hi hi0 μc hfr => by
      obtain ⟨a, b, c1, e⟩ := hx (i - 1) (by omega)
      obtain ⟨a', b', c2, e'⟩ := hy (i - 1) (by omega)
      have hs1 : x (i - 1) * y (i - 1) ≤ ∑ j ∈ range nT, x j * y j :=
        single_le_sum (f := fun j => x j * y j) (fun _ _ => Nat.zero_le _)
          (mem_range.2 (show i - 1 < nT by omega))
      refine Sr2lnkrexG.sr2lkrta_inc2 hsX hsY hsw ⟨?_, by omega, Or.inl b⟩
        ⟨?_, by omega, Or.inl b'⟩ e e' (le_trans (by exact_mod_cast hs1) hbW)
      · rw [sr2lake3_edIn_lt b, hfr _ b c1, a]
      · rw [sr2lake3_edIn_lt b', hfr _ b' c2, a']) hbW
  refine M.mono (sr2lkrta_fillT_mono _ ?_) fun r μ' h => h
  have := sr2lkrta_et_le B; omega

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
# Shared-rows 2.8532298: kind RAM library, the edge pass procedure (`ModSr2LayKindRamLibTupsAdY`)

Prefix `sr2lkrta`. `sr2lkrtaEpBody pER pEN pE9`, args `[H, PB, ER, EN, E9, H9, nE, EDG, PS, CJT, PA, nP]`:

    ER fill (q < nE) ; EN fill (q < nE) ;
    H9[0..6] := [EDG, PS, ER, CJT, EN, PA, nP]  (= header words 20, 19, ·, 16, ·, 21, 8 of H) ;
    E9 fill (i < 9 nE) at E9

**`sr2lkrta_ep_meets`**: the core's 9-word edge table `E9[i] = sr2lake3E9V … (i / 9) (i % 9)`
(see `sr2lkrta_e9V_eq` for the labelling), writing only `[E9, E9 + 9 nE)` and `[ER, PB + D)`.
Layout: every read of the fills (header `H`, membership rows, `LT`, `PS`, `CJT`) is below `ER`
(`Sr2lkrtaLay μ g H PB ER PB …`); the wEdges table and the pool are below `E9`; `PS`, `CJT` are
above `E9 + 9 nE`; `EN = ER + nE`, `H9 = EN + nE`, `H9 + 7 ≤ PB`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The edge pass, args `[H, PB, ER, EN, E9, H9, nE, EDG, PS, CJT, PA, nP]`. -/
def sr2lkrtaEpBody (pER pEN pE9 : ℕ) : Stmt :=
  .call pER [v 2, v 6, v 0, v 1] 12 ;;
  .call pEN [v 3, v 6, v 0, v 1] 12 ;;
  .store (v 5) (v 7) ;;
  .store (v 5 +' k 1) (v 8) ;;
  .store (v 5 +' k 2) (v 2) ;;
  .store (v 5 +' k 3) (v 9) ;;
  .store (v 5 +' k 4) (v 3) ;;
  .store (v 5 +' k 5) (v 10) ;;
  .store (v 5 +' k 6) (v 11) ;;
  .call pE9 [v 4, v 6 *' k 9, v 5, v 1] 0

/-- The time of the edge pass. -/
def sr2lkrtaEpT (nE B : ℕ) : ℕ :=
  2 * sr2lake3FillT nE (sr2lkrtaEPT B + 80 * 28 + 40) +
    sr2lake3FillT (nE * 9) (sr2lake3E9T (nE * 9) + 80 * 7 + 40) + 100

/-- The adapter memory with a looser excluded interval. -/
theorem Sr2lkrtaLay.mono_iv {μ : ℕ → ℤ} {g : Sr2lvgPar} {H PB A1 A2 A1' A2' : ℕ} {hv : ℕ → ℕ}
    {nT : ℕ} {tr : ℕ → ℕ × ℕ × ℕ} (hL : Sr2lkrtaLay μ g H PB A1 A2 hv nT tr) (h1 : A1 ≤ A1')
    (h2 : A2' ≤ A2) : Sr2lkrtaLay μ g H PB A1' A2' hv nT tr := by
  refine ⟨fun s hs => ?_, fun l hl s hs => ?_, fun l hl s hs => ?_, fun τ hτ f hf => ?_,
    hL.gv, hL.trb⟩
  · obtain ⟨a, b, c⟩ := hL.hd s hs; exact ⟨a, b, by omega⟩
  · obtain ⟨a, b, c⟩ := hL.sf l hl s hs; exact ⟨a, b, by omega⟩
  · obtain ⟨a, b, c⟩ := hL.so l hl s hs; exact ⟨a, b, by omega⟩
  · obtain ⟨a, b, c⟩ := hL.lt τ hτ f hf; exact ⟨a, b, by omega⟩

/-- The adapter memory survives writes outside its reads. -/
theorem Sr2lkrtaLay.agree {μ μ' : ℕ → ℤ} {g : Sr2lvgPar} {H PB A1 A2 : ℕ} {hv : ℕ → ℕ}
    {nT : ℕ} {tr : ℕ → ℕ × ℕ × ℕ} (hL : Sr2lkrtaLay μ g H PB A1 A2 hv nT tr)
    (hag : ∀ x < PB, (x < A1 ∨ A2 ≤ x) → μ' x = μ x) : Sr2lkrtaLay μ' g H PB A1 A2 hv nT tr := by
  refine ⟨fun s hs => ?_, fun l hl s hs => ?_, fun l hl s hs => ?_, fun τ hτ f hf => ?_,
    hL.gv, hL.trb⟩
  · obtain ⟨a, b, c⟩ := hL.hd s hs; exact ⟨by rw [hag _ b c, a], b, c⟩
  · obtain ⟨a, b, c⟩ := hL.sf l hl s hs; exact ⟨by rw [hag _ b c, a], b, c⟩
  · obtain ⟨a, b, c⟩ := hL.so l hl s hs; exact ⟨by rw [hag _ b c, a], b, c⟩
  · obtain ⟨a, b, c⟩ := hL.lt τ hτ f hf; exact ⟨by rw [hag _ b c, a], b, c⟩

/-- The procedures of the edge pass. -/
structure Sr2lkrtaEpAt (P : Program) (pER qER pEN qEN pE9 q9 iDiv iPow iLog : ℕ) : Prop where
  er : P[pER]? = some (sr2lake3FillBody qER)
  qer : P[qER]? = some (sr2lake3XBody iDiv iPow iLog (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaErB))
  en : P[pEN]? = some (sr2lake3FillBody qEN)
  qen : P[qEN]? = some (sr2lake3XBody iDiv iPow iLog (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaEnB))
  e9 : P[pE9]? = some (sr2lake3FillBody q9)
  q9 : P[q9]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3E9E)
  div : P[iDiv]? = some srDivNatBody
  pow : P[iPow]? = some paPow2Body
  log : P[iLog]? = some srLog2Body

/-- The memory read by the edge pass. -/
structure Sr2lkrtaEpIn (lim : Limits) (μ : ℕ → ℤ) (g : Sr2lvgPar) (H PB ER E9 nE D : ℕ)
    (hv : ℕ → ℕ) (nT : ℕ) (tr : ℕ → ℕ × ℕ × ℕ) (B B9 : ℕ) (ed : ℕ → ℕ → ℕ)
    (pool sb cj : ℕ → ℕ) : Prop where
  ok : g.OK
  lay : Sr2lkrtaLay μ g H PB ER PB hv nT tr
  trz : ∀ τ < nT, (tr τ).2.2 < 2 ^ B
  hw : ∀ s < 28, (hv s : ℤ) ≤ lim.word
  sm : hv 7 < 2 ^ B ∧ hv 8 < 2 ^ B ∧ hv 9 < 2 ^ B
  big : hv 0 ≤ lim.space ∧ hv 1 ≤ lim.space ∧ hv 10 ≤ lim.space ∧ 3 ≤ lim.space
  b : g.nK + g.NF + g.NO < B
  w : ((2 ^ (2 * B + 8) + lim.space : ℕ) : ℤ) ≤ lim.word
  edt : ∀ q < nE, ∀ t < 5, μ (hv 20 + 1 + 5 * q + t) = (ed q t : ℤ) ∧
    hv 20 + 1 + 5 * q + t < E9 ∧ ed q t ≤ B9
  edb : ∀ q < nE, ed q 4 < nT ∧ ed q 1 < 2 ^ B ∧ ed q 2 < 2 ^ B ∧ ed q 4 < 2 ^ B
  plt : ∀ q < nE, μ (hv 21 + ed q 1) = (pool (ed q 1) : ℤ) ∧ hv 21 + ed q 1 < E9 ∧
    pool (ed q 1) < 2 ^ B
  sbt : ∀ τ < nT, μ (hv 19 + τ) = (sb τ : ℤ) ∧ E9 + nE * 9 ≤ hv 19 + τ ∧ hv 19 + τ < ER
  cjt : ∀ τ < nT, μ (hv 16 + τ) = (cj τ : ℤ) ∧ E9 + nE * 9 ≤ hv 16 + τ ∧ hv 16 + τ < ER
  np : 1 ≤ hv 8
  np9 : hv 8 ≤ B9
  e9 : E9 + nE * 9 ≤ ER
  pb : ER + nE + nE + 7 ≤ PB
  dd : 3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaErB) ≤ D ∧
    3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaEnB) ≤ D ∧
    3 + sr2lnkrexDep sr2lake3E9E ≤ D
  sp : PB + D ≤ lim.space
  w9 : ((lim.space + 16 * (B9 + nE * 9 + 20) : ℕ) : ℤ) ≤ lim.word
  vb : ∀ q < nE, sb (ed q 4) +
      g.rowOf (tr (ed q 4)).1 (tr (ed q 4)).2.1 (ed q 2) (ed q 3) * cj (ed q 4) +
      (ed q 1 / hv 8 + hv 9 * g.nmOf (tr (ed q 4)).1 (tr (ed q 4)).2.1 (ed q 0) (pool (ed q 1)))
        ≤ lim.space ∧
    g.rowOf (tr (ed q 4)).1 (tr (ed q 4)).2.1 (ed q 2) (ed q 3) ≤ lim.space ∧
    cj (ed q 4) ≤ lim.space ∧ ed q 0 * hv 8 + pool (ed q 1) ≤ B9 ∧
    ed q 2 * hv 8 + ed q 3 ≤ B9

set_option maxHeartbeats 16000000 in
/-- **The edge pass.** -/
theorem sr2lkrta_ep_meets {lim : Limits} {P : Program}
    {p d pER qER pEN qEN pE9 q9 iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lkrtaEpBody pER pEN pE9))
    (hx : Sr2lkrtaEpAt P pER qER pEN qEN pE9 q9 iDiv iPow iLog) {μ : ℕ → ℤ} {g : Sr2lvgPar}
    {H PB ER E9 nE D : ℕ} {hv : ℕ → ℕ} {nT : ℕ} {tr : ℕ → ℕ × ℕ × ℕ} {B B9 : ℕ}
    {ed : ℕ → ℕ → ℕ} {pool sb cj : ℕ → ℕ}
    (hI : Sr2lkrtaEpIn lim μ g H PB ER E9 nE D hv nT tr B B9 ed pool sb cj)
    (hd : d + 2 < lim.depth) :
    Meets lim P p d [(H : ℤ), (PB : ℤ), (ER : ℤ), ((ER + nE : ℕ) : ℤ), (E9 : ℤ),
        ((ER + nE + nE : ℕ) : ℤ), (nE : ℤ), (hv 20 : ℤ), (hv 19 : ℤ), (hv 16 : ℤ), (hv 21 : ℤ),
        (hv 8 : ℤ)] μ (sr2lkrtaEpT nE B) fun _ μ' =>
      (∀ i < nE * 9, μ' (E9 + i) = (sr2lake3E9V ed sb cj
        (fun q => g.rowOf (tr (ed q 4)).1 (tr (ed q 4)).2.1 (ed q 2) (ed q 3))
        (fun q => ed q 1 / hv 8 + hv 9 * g.nmOf (tr (ed q 4)).1 (tr (ed q 4)).2.1 (ed q 0)
          (pool (ed q 1))) pool (hv 8) (i / 9) (i % 9) : ℤ)) ∧
      ∀ x < PB, x < ER → (x < E9 ∨ E9 + nE * 9 ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2lkrtaEpBody sr2lkrtaEpT
  generalize hTE : sr2lake3FillT nE (sr2lkrtaEPT B + 80 * 28 + 40) = tE
  generalize hT9 : sr2lake3FillT (nE * 9) (sr2lake3E9T (nE * 9) + 80 * 7 + 40) = t9
  have hsp := hI.sp
  have hpb := hI.pb
  have he9 := hI.e9
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hI.w
  have hPBw : ((PB + D : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hsp) hsw
  push_cast at hPBw
  have hD0 : (0 : ℤ) ≤ D := Nat.cast_nonneg _
  have hW256 : (256 : ℤ) ≤ lim.word := by
    have h1 := hI.w
    have h2 : 256 ≤ 2 ^ (2 * B + 8) := by
      calc 256 = 2 ^ 8 := by norm_num
        _ ≤ 2 ^ (2 * B + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
    push_cast at h1
    have h3 : ((256 : ℕ) : ℤ) ≤ ((2 ^ (2 * B + 8) : ℕ) : ℤ) := by exact_mod_cast h2
    push_cast at h3
    linarith [(Nat.cast_nonneg lim.space : (0 : ℤ) ≤ lim.space)]
  -- ER
  have hEF1 : Sr2lkrtaEF lim μ g H PB ER hv nT nE tr B ed pool :=
    ⟨hI.ok, hI.lay.mono_iv le_rfl (by omega), hI.trz, by omega, hI.hw, hI.sm, hI.big, hI.b, hI.w,
      fun q hq t ht => ⟨(hI.edt q hq t ht).1, by have := (hI.edt q hq t ht).2.1; omega⟩,
      hI.edb, fun q hq => ⟨(hI.plt q hq).1, by have := (hI.plt q hq).2.1; omega,
        (hI.plt q hq).2.2⟩⟩
  have C1 := sr2lkrta_er_meets (d := d + 1) hx.er hx.qer hx.div hx.pow hx.log hEF1 hI.dd.1
    (by omega) (by omega)
  rw [hTE] at C1
  refine Ends.callToThen C1 (fun r1 μ1 ⟨_, hR1, hk1⟩ => ?_)
    (by simp [frame]) (by omega) (by simp; omega)
  -- EN
  have ag1 : ∀ x < ER, μ1 x = μ x := fun x hx => hk1 x (by omega) (Or.inl hx)
  have edt2 : ∀ q < nE, ∀ t < 5, μ1 (hv 20 + 1 + 5 * q + t) = (ed q t : ℤ) ∧
      hv 20 + 1 + 5 * q + t < ER + nE := fun q hq t ht => by
    obtain ⟨a, b, -⟩ := hI.edt q hq t ht
    exact ⟨by rw [ag1 _ (by omega)]; exact a, by omega⟩
  have plt2 : ∀ q < nE, μ1 (hv 21 + ed q 1) = (pool (ed q 1) : ℤ) ∧ hv 21 + ed q 1 < ER + nE ∧
      pool (ed q 1) < 2 ^ B := fun q hq => by
    obtain ⟨a, b, c⟩ := hI.plt q hq
    exact ⟨by rw [ag1 _ (by omega)]; exact a, by omega, c⟩
  have hEF2 : Sr2lkrtaEF lim μ1 g H PB (ER + nE) hv nT nE tr B ed pool :=
    ⟨hI.ok, (hI.lay.agree fun x hx1 hx2 => ag1 x (by omega)).mono_iv (by omega) (by omega),
      hI.trz, by omega, hI.hw, hI.sm, hI.big, hI.b, hI.w, edt2, hI.edb, plt2⟩
  have C2 := sr2lkrta_en_meets (d := d + 1) hx.en hx.qen hx.div hx.pow hx.log hEF2 hI.dd.2.1
    (by omega) (by omega) hI.np (fun q hq => by have := (hI.vb q hq).1; omega)
  rw [hTE] at C2
  refine Ends.callToThen C2 (fun r2 μ2 ⟨_, hR2, hk2⟩ => ?_)
    (by simp [frame]) (by omega) (by simp; omega)
  have ag2 : ∀ x < ER, μ2 x = μ x := fun x hx => by
    rw [hk2 x (by omega) (Or.inl (by omega)), ag1 x hx]
  have hR1' : ∀ q < nE, μ2 (ER + q) =
      (g.rowOf (tr (ed q 4)).1 (tr (ed q 4)).2.1 (ed q 2) (ed q 3) : ℤ) := fun q hq => by
    rw [hk2 _ (by omega) (Or.inl (by omega))]; exact hR1 q hq
  have hR2' : ∀ q < nE, μ2 (ER + nE + q) = (ed q 1 / hv 8 +
      hv 9 * g.nmOf (tr (ed q 4)).1 (tr (ed q 4)).2.1 (ed q 0) (pool (ed q 1)) : ℤ) := hR2
  -- the E9 header
  light_store (ER + nE + nE) (hv 20 : ℤ)
  light_store (ER + nE + nE + 1) (hv 19 : ℤ)
  light_store (ER + nE + nE + 2) (ER : ℤ)
  light_store (ER + nE + nE + 3) (hv 16 : ℤ)
  light_store (ER + nE + nE + 4) ((ER + nE : ℕ) : ℤ)
  light_store (ER + nE + nE + 5) (hv 21 : ℤ)
  light_store (ER + nE + nE + 6) (hv 8 : ℤ)
  set μ3 : ℕ → ℤ := Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update μ2 (ER + nE + nE) (hv 20 : ℤ))
    (ER + nE + nE + 1) (hv 19 : ℤ)) (ER + nE + nE + 2) (ER : ℤ)) (ER + nE + nE + 3) (hv 16 : ℤ))
    (ER + nE + nE + 4) ((ER + nE : ℕ) : ℤ)) (ER + nE + nE + 5) (hv 21 : ℤ))
    (ER + nE + nE + 6) (hv 8 : ℤ) with hμ3
  have hk3 : ∀ x < ER + nE + nE, μ3 x = μ2 x := fun x hx => by
    simp only [hμ3, Function.update_apply]
    repeat rw [if_neg (by omega)]
  have ag3 : ∀ x < ER, μ3 x = μ x := fun x hx => by rw [hk3 x (by omega), ag2 x hx]
  have hh3 : ∀ s < 7, μ3 (ER + nE + nE + s) =
      (([hv 20, hv 19, ER, hv 16, ER + nE, hv 21, hv 8] : List ℕ).getD s 0 : ℤ) := by
    intro s hs
    interval_cases s <;> simp [hμ3]
  have C9 := sr2lkrta_e9_meets (d := d + 1) (μ := μ3) (A := E9) (H := ER + nE + nE) (PB := PB)
    (D := D) (nE := nE) (B := B9) (EDG := hv 20) (SB := hv 19) (ER := ER) (CJ := hv 16)
    (EN := ER + nE) (POOL := hv 21) (nP := hv 8) hx.e9 hx.q9 hx.div hx.pow hx.log ed sb cj
    (fun q => g.rowOf (tr (ed q 4)).1 (tr (ed q 4)).2.1 (ed q 2) (ed q 3))
    (fun q => ed q 1 / hv 8 + hv 9 * g.nmOf (tr (ed q 4)).1 (tr (ed q 4)).2.1 (ed q 0)
      (pool (ed q 1))) pool
    (fun s hs => ⟨hh3 s hs, by omega, Or.inr (by omega)⟩) (by omega) hI.dd.2.2 hsp (by omega)
    (fun q hq t ht => by
      obtain ⟨a, b, c⟩ := hI.edt q hq t ht
      exact ⟨by rw [ag3 _ (by omega)]; exact a, ⟨by omega, Or.inl b⟩, c⟩)
    (fun q hq => by
      obtain ⟨a, b, c⟩ := hI.sbt _ (hI.edb q hq).1
      exact ⟨by rw [ag3 _ c]; exact a, ⟨by omega, Or.inr b⟩⟩)
    (fun q hq => by
      obtain ⟨a, b, c⟩ := hI.cjt _ (hI.edb q hq).1
      exact ⟨by rw [ag3 _ c]; exact a, ⟨by omega, Or.inr b⟩⟩)
    (fun q hq => ⟨by rw [hk3 _ (by omega)]; exact hR1' q hq, ⟨by omega, Or.inr (by omega)⟩⟩)
    (fun q hq => ⟨by rw [hk3 _ (by omega)]; exact hR2' q hq, ⟨by omega, Or.inr (by omega)⟩⟩)
    (fun q hq => by
      obtain ⟨a, b, c⟩ := hI.plt q hq
      exact ⟨by rw [ag3 _ (by omega)]; exact a, ⟨by omega, Or.inl b⟩⟩)
    hI.vb hI.np9 hI.w9
  rw [hT9] at C9
  refine Ends.callTo C9 (fun r μ' ⟨_, hE, hk⟩ => ⟨hE, fun x hx1 hx2 hx3 => ?_⟩)
    (by simp [frame]; constructor <;> omega) (by omega) (by simp; omega)
  show μ' x = μ x
  rw [hk x hx1 hx3, ag3 x hx2]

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
# Shared-rows 2.8532298: kind RAM library, the tuple table TT (`ModSr2LayKindRamLibTupsAdO`)

Prefix `sr2lkrta`. Round `i < 8 nT` of the TT fill (`sr2lkrtaTtE`, target `A` any address):
`τ = i / 8`, `f = i − 8τ`, word `f` of the core's tuple record
`(0, CRT[τ], CJT[τ], VOFA + PV[τ], JOFA + PJ[τ], SIGA + nb·τ, nb, PS[τ])`
(`sr2lkrtaTTv`). **`sr2lkrta_tt_meets`**.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The TT fill body. -/
def sr2lkrtaTtE : Sr2lnkrexE :=
  lett (sr2lnkrexmLdiv 31 (v 2) (c 8)) (lett (sub (v 2) (mul (v 31) (c 8)))
    (Sr2lnkrexE.eq (v 32) (c 0) (c 0) (Sr2lnkrexE.eq (v 32) (c 1) (sr2lkrtaInc1E 15)
    (Sr2lnkrexE.eq (v 32) (c 2) (sr2lkrtaInc1E 16)
    (Sr2lnkrexE.eq (v 32) (c 3) (add (v 27) (sr2lkrtaInc1E 17))
    (Sr2lnkrexE.eq (v 32) (c 4) (add (v 28) (sr2lkrtaInc1E 18))
    (Sr2lnkrexE.eq (v 32) (c 5) (add (v 29) (mul (v 25) (v 31)))
    (Sr2lnkrexE.eq (v 32) (c 6) (v 25) (sr2lkrtaInc1E 19)))))))))

/-- The words of the tuple record `τ`. -/
def sr2lkrtaTTv (hv : ℕ → ℕ) (x y pv pj ps : ℕ → ℕ) (τ f : ℕ) : ℕ :=
  [0, x τ, y τ, hv 24 + pv τ, hv 25 + pj τ, hv 26 + hv 22 * τ, hv 22, ps τ].getD f 0

theorem sr2lkrta_sel8 {f : ℕ} (hf : f < 8) (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) :
    (if f = 0 then a0 else if f = 1 then a1 else if f = 2 then a2 else if f = 3 then a3 else
      if f = 4 then a4 else if f = 5 then a5 else if f = 6 then a6 else a7) =
      [a0, a1, a2, a3, a4, a5, a6, a7].getD f 0 := by
  interval_cases f <;> rfl

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- An `eq` with branches of the same time. -/
theorem sr2lkrta_eqU {env : List ℕ} {a b p q : Sr2lnkrexE} {x y vp vq T : ℕ}
    (ha : Sr2lnkrexG W S PB D ν a env x 15) (hb : Sr2lnkrexG W S PB D ν b env y 10)
    (hp : Sr2lnkrexG W S PB D ν p env vp T) (hq : Sr2lnkrexG W S PB D ν q env vq T) :
    Sr2lnkrexG W S PB D ν (.eq a b p q) env (if x = y then vp else vq) (T + 37) :=
  (Sr2lnkrexG.eq ha hb (fun _ => hp) (fun _ => hq)).mono (by rw [max_self]; omega)

/-- A load `X[p]` with `p` at level 31. -/
theorem sr2lkrta_ld31 {sX H PB' i p y : ℕ} {hv : ℕ → ℕ} {xs : List ℕ} (hxs : xs.getD 0 0 = p)
    (hxl : 0 < xs.length) (hs : sX < 28) (hSW : (S : ℤ) ≤ W)
    (h : ν (hv sX + p) = y ∧ hv sX + p < S ∧ (hv sX + p < PB ∨ PB + D ≤ hv sX + p))
    (hy : (y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lkrtaInc1E sX) (sr2lkrtaE0 H PB' i hv ++ xs) y 65 := by
  have hl : (sr2lkrtaE0 H PB' i hv ++ xs).length = 31 + xs.length := by
    simp [sr2lkrta_e0_len]
  have hle : ∀ m : ℕ, m ≤ S → (m : ℤ) ≤ W := fun m hm => le_trans (by exact_mod_cast hm) hSW
  have a := add (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 3 + sX) (y := hv sX)
      (by omega) (sr2lkrta_e0_getD H PB' i hv xs hs) (hle _ (by omega)))
    (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 31) (y := p) (by omega)
      (by rw [show 31 = 31 + 0 by rfl, sr2lkrta_e0_app, hxs]) (hle _ (by omega)))
    (hle _ h.2.1.le)
  exact ldv a h.2.1 h.2.2 h.1 hy

set_option maxHeartbeats 8000000 in
/-- **The TT round.** -/
theorem sr2lkrta_tt {H i B : ℕ} {hv : ℕ → ℕ} {x y pv pj ps : ℕ → ℕ} {nT : ℕ}
    (hi : i < 8 * nT) (hnB : 8 * nT < 2 ^ B) (hhv : ∀ s < 28, (hv s : ℤ) ≤ W)
    (hrd : ∀ s ∈ [15, 16, 17, 18, 19], ∀ τ < nT, hv s + τ < S ∧
      (hv s + τ < PB ∨ PB + D ≤ hv s + τ))
    (hx : ∀ τ < nT, ν (hv 15 + τ) = x τ ∧ ν (hv 16 + τ) = y τ ∧ ν (hv 17 + τ) = pv τ ∧
      ν (hv 18 + τ) = pj τ ∧ ν (hv 19 + τ) = ps τ)
    (hb : ∀ τ < nT, ((hv 24 + pv τ : ℕ) : ℤ) ≤ W ∧ ((hv 25 + pj τ : ℕ) : ℤ) ≤ W ∧
      ((hv 26 + hv 22 * τ : ℕ) : ℤ) ≤ W ∧ (x τ : ℤ) ≤ W ∧ (y τ : ℤ) ≤ W ∧ (ps τ : ℤ) ≤ W)
    (hW : ((2 ^ (2 * B + 8) + S : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lkrtaTtE (sr2lkrtaE0 H PB i hv)
      (sr2lkrtaTTv hv x y pv pj ps (i / 8) (i % 8)) (sr2lkrtaUT B) := by
  have hp8 : 2 ^ (2 * B + 8) = 2 ^ B * 2 ^ B * 256 := sr2lkrta_pow8 B
  have hW0 : ((2 ^ (2 * B + 8) : ℕ) : ℤ) ≤ W := le_trans (by push_cast; linarith) hW
  have hSW : (S : ℤ) ≤ W := le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hW
  have hWn : ∀ m : ℕ, m ≤ 2 ^ (2 * B + 8) → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW0
  have hB1 : 2 ^ B ≤ 2 ^ (2 * B + 8) := by rw [hp8]; nlinarith [Nat.one_le_two_pow (n := B)]
  have hWB : ∀ m : ℕ, m ≤ 2 ^ B → (m : ℤ) ≤ W := fun m hm => hWn m (le_trans hm hB1)
  set E0 := sr2lkrtaE0 H PB i hv with hE0
  have hl0 : E0.length = 31 := sr2lkrta_e0_len H PB i hv
  have g2 : E0.getD 2 0 = i := by
    have := (sr2lkrta_e0_getD01 H PB i hv []).2.2; rwa [List.append_nil] at this
  have A : ∀ (xs : List ℕ) (k : ℕ), (E0 ++ xs).getD (31 + k) 0 = xs.getD k 0 :=
    sr2lkrta_e0_app H PB i hv
  set τ := i / 8 with hτ
  set f := i % 8 with hf
  have hτT : τ < nT := by omega
  have hf8 : f < 8 := Nat.mod_lt _ (by norm_num)
  -- τ = i / 8
  have D8 := ldiv (ℓ := 31) hl0 (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 2)
    (by omega) g2 (hWB _ (by omega))) (c (env := E0 ++ [i]) (n := 8) (hWB _ (by omega)))
    (by norm_num) (hWn _ (by rw [hp8]; nlinarith [Nat.one_le_two_pow (n := B)]))
  -- f = i − 8τ
  have mv := mul (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E0 ++ [τ]) (k := 31)
    (y := τ) (by simp [hl0]) (by rw [show 31 = 31 + 0 by rfl, A] <;> rfl) (hWB _ (by omega)))
    (c (env := E0 ++ [τ]) (n := 8) (hWB _ (by omega))) (hWB _ (by omega))
  have sf := sub (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E0 ++ [τ]) (k := 2)
    (by simp [hl0]) (by rw [sr2lnkrexm_getD_left _ (by omega), g2]) (hWB _ (by omega))) mv
  have hfe : i - τ * 8 = f := by omega
  rw [hfe] at sf
  -- the branches, at `E0 ++ [τ, f]`
  set E := E0 ++ [τ, f] with hE
  have hl : E.length = 33 := by simp [hE, hl0]
  have G : ∀ s, s < 28 → E.getD (3 + s) 0 = hv s := fun s hs => sr2lkrta_e0_getD H PB i hv _ hs
  have g31 : E.getD 31 0 = τ := by rw [hE, show 31 = 31 + 0 by rfl, A]; rfl
  have g32 : E.getD 32 0 = f := by rw [hE, show 32 = 31 + 1 by rfl, A]; rfl
  obtain ⟨x1, x2, x3, x4, x5⟩ := hx τ hτT
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb τ hτT
  have L : ∀ s ∈ [15, 16, 17, 18, 19], ∀ u : ℕ, ν (hv s + τ) = (u : ℤ) → (u : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (sr2lkrtaInc1E s) E u 65 := fun s hs u hu hus => by
    have hs28 : s < 28 := by simp at hs; omega
    obtain ⟨r1, r2⟩ := hrd s hs τ hτT
    exact sr2lkrta_ld31 (xs := [τ, f]) rfl (by simp) hs28 hSW ⟨hu, r1, r2⟩ hus
  have vh : ∀ s, s < 28 → Sr2lnkrexG W S PB D ν (Sr2lnkrexE.v (3 + s)) E (hv s) 15 :=
    fun s hs => vat (by omega) (G s hs) (hhv s hs)
  have h3 : ((pv τ : ℕ) : ℤ) ≤ W := le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) ≤ hv 24)]) b1
  have h4 : ((pj τ : ℕ) : ℤ) ≤ W := le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) ≤ hv 25)]) b2
  have h5 : ((hv 22 * τ : ℕ) : ℤ) ≤ W := le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) ≤ hv 26)]) b3
  have r0 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (n := 0) (hWB 0 (by omega))
  have r1 := L 15 (by simp) (x τ) x1 b4
  have r2 := L 16 (by simp) (y τ) x2 b5
  have r3 := add (vh 24 (by omega)) (L 17 (by simp) (pv τ) x3 h3) b1
  have r4 := add (vh 25 (by omega)) (L 18 (by simp) (pj τ) x4 h4) b2
  have r5 := add (vh 26 (by omega)) (mul (vh 22 (by omega))
    (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 31) (by omega) g31 (hWB _ (by omega)))
    h5) b3
  have r6 := vh 22 (by omega)
  have r7 := L 19 (by simp) (ps τ) x5 b6
  have vf : Sr2lnkrexG W S PB D ν (Sr2lnkrexE.v 32) E f 15 :=
    vat (by omega) g32 (hWB _ (by omega))
  have ck : ∀ k : ℕ, k < 8 → Sr2lnkrexG W S PB D ν (Sr2lnkrexE.c k) E k 10 := fun k hk =>
    c (hWB _ (by omega))
  have c6 := sr2lkrta_eqU vf (ck 6 (by omega)) (r6.mono (show 15 ≤ 100 by omega))
    (r7.mono (show 65 ≤ 100 by omega))
  have c5 := sr2lkrta_eqU vf (ck 5 (by omega)) (r5.mono (by omega)) c6
  have c4 := sr2lkrta_eqU vf (ck 4 (by omega)) (r4.mono (by omega)) c5
  have c3 := sr2lkrta_eqU vf (ck 3 (by omega)) (r3.mono (by omega)) c4
  have c2 := sr2lkrta_eqU vf (ck 2 (by omega)) (r2.mono (by omega)) c3
  have c1 := sr2lkrta_eqU vf (ck 1 (by omega)) (r1.mono (by omega)) c2
  have c0 := sr2lkrta_eqU vf (ck 0 (by omega)) (r0.mono (by omega)) c1
  rw [sr2lkrta_sel8 hf8] at c0
  have e2 : E0 ++ [τ] ++ [f] = E := by simp [hE]
  have L2 := lett D8 (lett sf (by rw [e2]; exact c0))
  refine L2.mono ?_
  have t1 := sr2lkrta_ldT_le (x := i) (y := 8) (B := B) (by omega) (by omega)
  have := sr2lkrta_et_le B
  omega

end Sr2lnkrexG

open Light

set_option maxHeartbeats 2000000 in
/-- **The TT fill** (target `A`, `8 nT` words): record `τ` is `(0, x τ, y τ, VOFA + pv τ,
JOFA + pj τ, SIGA + nb·τ, nb, ps τ)` with `x, y, pv, pj, ps` the contents of CRT, CJT, PV, PJ,
PS (header words 15–19), `VOFA, JOFA, SIGA, nb` header words 24, 25, 26, 22. -/
theorem sr2lkrta_tt_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaTtE)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A H PB D B nT : ℕ} {hv : ℕ → ℕ}
    {x y pv pj ps : ℕ → ℕ}
    (hH : ∀ s < 28, μ (H + s) = hv s ∧ H + s < PB ∧ (H + s < A ∨ A + 8 * nT ≤ H + s) ∧
      (hv s : ℤ) ≤ lim.word)
    (hrd : ∀ s ∈ [15, 16, 17, 18, 19], ∀ τ < nT, hv s + τ < PB ∧
      (hv s + τ < A ∨ A + 8 * nT ≤ hv s + τ))
    (hx : ∀ τ < nT, μ (hv 15 + τ) = x τ ∧ μ (hv 16 + τ) = y τ ∧ μ (hv 17 + τ) = pv τ ∧
      μ (hv 18 + τ) = pj τ ∧ μ (hv 19 + τ) = ps τ)
    (hb : ∀ τ < nT, ((hv 24 + pv τ : ℕ) : ℤ) ≤ lim.word ∧ ((hv 25 + pj τ : ℕ) : ℤ) ≤ lim.word ∧
      ((hv 26 + hv 22 * τ : ℕ) : ℤ) ≤ lim.word ∧ (x τ : ℤ) ≤ lim.word ∧ (y τ : ℤ) ≤ lim.word ∧
      (ps τ : ℤ) ≤ lim.word)
    (hAP : A + 8 * nT ≤ PB)
    (hD : 3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaTtE) ≤ D)
    (hsp : PB + D ≤ lim.space) (hd : d + 1 < lim.depth) (hnB : 8 * nT < 2 ^ B)
    (hW : ((2 ^ (2 * B + 8) + lim.space : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(A : ℤ), ((8 * nT : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lake3FillT (8 * nT) (sr2lkrtaUT B + 80 * 28 + 40)) fun r μ' => r = 0 ∧
        (∀ τ < nT, μ' (A + 8 * τ) = 0 ∧ μ' (A + 8 * τ + 1) = x τ ∧ μ' (A + 8 * τ + 2) = y τ ∧
          μ' (A + 8 * τ + 3) = ((hv 24 + pv τ : ℕ) : ℤ) ∧
          μ' (A + 8 * τ + 4) = ((hv 25 + pj τ : ℕ) : ℤ) ∧
          μ' (A + 8 * τ + 5) = ((hv 26 + hv 22 * τ : ℕ) : ℤ) ∧ μ' (A + 8 * τ + 6) = hv 22 ∧
          μ' (A + 8 * τ + 7) = ps τ) ∧
        ∀ z < PB, (z < A ∨ A + 8 * nT ≤ z) → μ' z = μ z := by
  have hsw : (lim.space : ℤ) ≤ lim.word := le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hW
  have M := sr2lkrtaFillH_meets hp hq hdiv hpow hlog hv
    (fun i => sr2lkrtaTTv hv x y pv pj ps (i / 8) (i % 8)) hAP hD hsp hsw hd hH
    (t := sr2lkrtaUT B) fun i hi μc h1 h2 => by
      have e : ∀ z, z < PB → (z < A ∨ A + 8 * nT ≤ z) →
          sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc z = μ z := fun z hz hz' => by
        rw [sr2lake3_edIn_lt hz, h2 z hz (by omega)]
      refine Sr2lnkrexG.sr2lkrta_tt hi hnB (fun s hs => (hH s hs).2.2.2)
        (fun s hs τ hτ => ⟨by have := (hrd s hs τ hτ).1; omega, Or.inl (hrd s hs τ hτ).1⟩)
        (fun τ hτ => ?_) hb hW
      obtain ⟨a1, a2, a3, a4, a5⟩ := hx τ hτ
      have r := fun s (hs : s ∈ [15, 16, 17, 18, 19]) => e _ (hrd s hs τ hτ).1 (hrd s hs τ hτ).2
      exact ⟨by rw [r 15 (by simp), a1], by rw [r 16 (by simp), a2], by rw [r 17 (by simp), a3],
        by rw [r 18 (by simp), a4], by rw [r 19 (by simp), a5]⟩
  refine M.mono le_rfl fun r μ' ⟨h1, h2, h3⟩ => ⟨h1, fun τ hτ => ?_, h3⟩
  have w : ∀ f < 8, μ' (A + 8 * τ + f) = (sr2lkrtaTTv hv x y pv pj ps τ f : ℤ) := fun f hf => by
    have := h2 (8 * τ + f) (by omega)
    rwa [show (8 * τ + f) / 8 = τ by omega, show (8 * τ + f) % 8 = f by omega,
      ← Nat.add_assoc] at this
  have w0 := w 0 (by omega)
  rw [Nat.add_zero] at w0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w0]; rfl
  · rw [w 1 (by omega)]; rfl
  · rw [w 2 (by omega)]; rfl
  · rw [w 3 (by omega)]; rfl
  · rw [w 4 (by omega)]; rfl
  · rw [w 5 (by omega)]; rfl
  · rw [w 6 (by omega)]; rfl
  · rw [w 7 (by omega)]; rfl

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
# Shared-rows 2.8532298: kind RAM library, the crossing-count copy SIGA (`ModSr2LayKindRamLibTupsAdP`)

Prefix `sr2lkrta`. Round `i < nT·nb` of the SIGA fill (`sr2lkrtaSigaE`, target `SIGA = hv 26`):
`τ = i / nb`, `r = i − nb·τ`, `λ₁ = LT[3τ]`, `λ₂ = LT[3τ+1]`, value
`SIGT[(λ₁·2^nK + λ₂)·nb + r]` (`SIGT = hv 23`, `nb = hv 22`, the layout of `Sr2lkrlParAt`).
**`sr2lkrta_siga_meets`**: `SIGA[nb·τ + r] = (sigOf λ₁ λ₂).getD r 0`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The SIGA fill body. -/
def sr2lkrtaSigaE : Sr2lnkrexE :=
  lett (sr2lnkrexmLdiv 31 (v 2) (v 25)) (lett (sub (v 2) (mul (v 31) (v 25)))
    (lett (ld (add (v 14) (mul (c 3) (v 31))))
    (lett (ld (add (v 14) (add (mul (c 3) (v 31)) (c 1))))
    (ld (add (add (v 26) (mul (add (mul (v 33) (pow2 (v 7))) (v 34)) (v 25))) (v 32))))))

theorem sr2lkrta_divmod {nb τ r : ℕ} (hr : r < nb) :
    (nb * τ + r) / nb = τ ∧ (nb * τ + r) % nb = r := by
  have h0 : 0 < nb := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ h0, Nat.div_eq_of_lt hr,
      Nat.zero_add]
  · rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 8000000 in
/-- **The SIGA round.** -/
theorem sr2lkrta_siga {g : Sr2lvgPar} {H i B nT : ℕ} {hv : ℕ → ℕ} {tr : ℕ → ℕ × ℕ × ℕ}
    {sigOf : ℕ → ℕ → List ℕ} (h4 : hv 4 = g.nK)
    (hi : i < nT * hv 22) (hnB : nT * hv 22 < 2 ^ B) (hKB : 2 * g.nK < B)
    (hhv : hv 11 ≤ S ∧ hv 23 ≤ S)
    (hlt : ∀ τ < nT, ∀ f < 3, ν (hv 11 + 3 * τ + f) = ((sr2lkrtaTw (tr τ)).getD f 0 : ℤ) ∧
      hv 11 + 3 * τ + f < S ∧ (hv 11 + 3 * τ + f < PB ∨ PB + D ≤ hv 11 + 3 * τ + f))
    (htrb : ∀ τ < nT, (tr τ).1 < 2 ^ g.nK ∧ (tr τ).2.1 < 2 ^ g.nK)
    (hsg : ∀ l₁ < 2 ^ g.nK, ∀ l₂ < 2 ^ g.nK, ∀ r < hv 22,
      ν (hv 23 + (l₁ * 2 ^ g.nK + l₂) * hv 22 + r) = ((sigOf l₁ l₂).getD r 0 : ℤ) ∧
      hv 23 + (l₁ * 2 ^ g.nK + l₂) * hv 22 + r < S ∧
      (hv 23 + (l₁ * 2 ^ g.nK + l₂) * hv 22 + r < PB ∨
        PB + D ≤ hv 23 + (l₁ * 2 ^ g.nK + l₂) * hv 22 + r) ∧
      ((sigOf l₁ l₂).getD r 0 : ℤ) ≤ W)
    (hW : ((2 ^ (2 * B + 8) + S : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lkrtaSigaE (sr2lkrtaE0 H PB i hv)
      ((sigOf (tr (i / hv 22)).1 (tr (i / hv 22)).2.1).getD (i % hv 22) 0) (sr2lkrtaUT B) := by
  have hp8 : 2 ^ (2 * B + 8) = 2 ^ B * 2 ^ B * 256 := sr2lkrta_pow8 B
  have hW0 : ((2 ^ (2 * B + 8) : ℕ) : ℤ) ≤ W := le_trans (by push_cast; linarith) hW
  have hSW : (S : ℤ) ≤ W := le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hW
  have hWn : ∀ m : ℕ, m ≤ 2 ^ (2 * B + 8) → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW0
  have hB0 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have hB1 : 2 ^ B ≤ 2 ^ (2 * B + 8) := by rw [hp8]; nlinarith
  have hWB : ∀ m : ℕ, m ≤ 2 ^ B → (m : ℤ) ≤ W := fun m hm => hWn m (le_trans hm hB1)
  have hle : ∀ m : ℕ, m ≤ S → (m : ℤ) ≤ W := fun m hm => le_trans (by exact_mod_cast hm) hSW
  have hWS : ∀ m : ℕ, m ≤ S + 2 ^ B * 2 ^ B → (m : ℤ) ≤ W := fun m hm => by
    have : m ≤ 2 ^ (2 * B + 8) + S := by rw [hp8]; nlinarith
    exact le_trans (by exact_mod_cast this) hW
  set nb := hv 22 with hnb
  have hnb0 : 0 < nb := by
    rcases Nat.eq_zero_or_pos nb with h | h
    · rw [h, Nat.mul_zero] at hi; omega
    · exact h
  have hnT0 : 0 < nT := by
    rcases Nat.eq_zero_or_pos nT with h | h
    · rw [h, Nat.zero_mul] at hi; omega
    · exact h
  have hnbB : nb < 2 ^ B := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hnT0) hnB
  have hKB' : 2 ^ g.nK * 2 ^ g.nK < 2 ^ B := by
    rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hK1 : 2 ^ g.nK < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hnKB : g.nK < 2 ^ B := lt_of_lt_of_le Nat.lt_two_pow_self hK1.le
  set E0 := sr2lkrtaE0 H PB i hv with hE0
  have hl0 : E0.length = 31 := sr2lkrta_e0_len H PB i hv
  have g2 : E0.getD 2 0 = i := by
    have := (sr2lkrta_e0_getD01 H PB i hv []).2.2; rwa [List.append_nil] at this
  have A : ∀ (xs : List ℕ) (k : ℕ), (E0 ++ xs).getD (31 + k) 0 = xs.getD k 0 :=
    sr2lkrta_e0_app H PB i hv
  have G : ∀ (xs : List ℕ) (s : ℕ), s < 28 → (E0 ++ xs).getD (3 + s) 0 = hv s := fun xs s hs =>
    sr2lkrta_e0_getD H PB i hv xs hs
  set τ := i / nb with hτ
  set r := i % nb with hr
  have hτT : τ < nT := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  have hrnb : r < nb := Nat.mod_lt _ hnb0
  have hτi : τ ≤ i := Nat.div_le_self _ _
  -- τ = i / nb
  have Dv := ldiv (ℓ := 31) hl0 (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 2)
    (by omega) g2 (hWB _ (by omega)))
    (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E0 ++ [i]) (k := 25) (y := nb)
      (by simp [hl0]) (G [i] 22 (by omega)) (hWB _ (by omega)))
    hnb0 (hWn _ (by rw [hp8]; nlinarith))
  -- r = i − τ·nb
  have mv := mul (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E0 ++ [τ]) (k := 31)
    (y := τ) (by simp [hl0]) (by rw [show 31 = 31 + 0 by rfl, A] <;> rfl) (hWB _ (by omega)))
    (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E0 ++ [τ]) (k := 25) (y := nb)
      (by simp [hl0]) (G [τ] 22 (by omega)) (hWB _ (by omega)))
    (hWB _ (by have : τ * nb ≤ i := Nat.div_mul_le_self i nb; omega))
  have sf := sub (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E0 ++ [τ]) (k := 2)
    (by simp [hl0]) (by rw [sr2lnkrexm_getD_left _ (by omega), g2]) (hWB _ (by omega))) mv
  have hre : i - τ * nb = r := by rw [hr, Nat.mod_eq_sub_mul_div, Nat.mul_comm]
  rw [hre] at sf
  -- λ₁, λ₂
  obtain ⟨t1, t2⟩ := htrb τ hτT
  set l₁ := (tr τ).1 with hl₁
  set l₂ := (tr τ).2.1 with hl₂
  obtain ⟨q1, q2, q3⟩ := hlt τ hτT 0 (by omega)
  obtain ⟨q1', q2', q3'⟩ := hlt τ hτT 1 (by omega)
  rw [Nat.add_zero] at q1 q2 q3
  rw [Nat.add_assoc] at q1' q2' q3'
  set E2 := E0 ++ [τ, r] with hE2
  have hl2 : E2.length = 33 := by simp [hE2, hl0]
  have v14 : ∀ xs : List ℕ, Sr2lnkrexG W S PB D ν (Sr2lnkrexE.v 14) (E0 ++ xs) (hv 11) 15 :=
    fun xs => vat (by rw [List.length_append, hl0]; omega) (G xs 11 (by omega)) (hle _ hhv.1)
  have v31 : ∀ xs : List ℕ, xs.getD 0 0 = τ → 0 < xs.length →
      Sr2lnkrexG W S PB D ν (Sr2lnkrexE.v 31) (E0 ++ xs) τ 15 := fun xs h h' =>
    vat (by rw [List.length_append, hl0]; omega) (by rw [show 31 = 31 + 0 by rfl, A, h]) (hWB _ (by omega))
  have c3 : ∀ xs : List ℕ, Sr2lnkrexG W S PB D ν (Sr2lnkrexE.c 3) (E0 ++ xs) 3 10 :=
    fun _ => c (hWn _ (by rw [hp8]; nlinarith))
  have m3 := fun xs h h' => mul (c3 xs) (v31 xs h h') (hWn (3 * τ) (by rw [hp8]; nlinarith))
  have ld1 := ldv (add (v14 [τ, r]) (m3 [τ, r] rfl (by simp)) (hle _ q2.le)) q2 q3 q1
    (hWB _ (by unfold sr2lkrtaTw; simp only [List.getD_cons_zero]; omega))
  have hld1 : (sr2lkrtaTw (tr τ)).getD 0 0 = l₁ := rfl
  rw [hld1] at ld1
  set E3 := E2 ++ [l₁] with hE3
  have hE3' : E3 = E0 ++ [τ, r, l₁] := by simp [hE3, hE2]
  have ld2 := ldv (add (v14 [τ, r, l₁]) (add (m3 [τ, r, l₁] rfl (by simp))
      (c (env := E0 ++ [τ, r, l₁]) (n := 1) (hWB _ (by omega))) (hWn _ (by rw [hp8]; nlinarith)))
      (hle _ q2'.le)) q2' q3' q1'
    (hWB _ (by unfold sr2lkrtaTw; simp only [List.getD_cons_succ, List.getD_cons_zero]; omega))
  have hld2 : (sr2lkrtaTw (tr τ)).getD 1 0 = l₂ := rfl
  rw [hld2] at ld2
  -- the address
  set E4 := E0 ++ [τ, r, l₁, l₂] with hE4
  have hl4 : E4.length = 35 := by simp [hE4, hl0]
  have w : ∀ k u, k < 4 → [τ, r, l₁, l₂].getD k 0 = u → u ≤ 2 ^ B →
      Sr2lnkrexG W S PB D ν (Sr2lnkrexE.v (31 + k)) E4 u 15 := fun k u hk h hu =>
    vat (by omega) (by rw [hE4, A, h]) (hWB _ hu)
  have p2 := pow2 (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E4) (k := 7)
    (y := g.nK) (by omega) (by rw [hE4, G _ 4 (by omega), h4]) (hWB _ hnKB.le))
    (hWn _ (by
      have : g.nK + 1 ≤ 2 ^ g.nK := Nat.lt_two_pow_self
      rw [hp8]; nlinarith))
  have hpair : l₁ * 2 ^ g.nK + l₂ < 2 ^ g.nK * 2 ^ g.nK := by
    have : l₁ * 2 ^ g.nK + 2 ^ g.nK ≤ 2 ^ g.nK * 2 ^ g.nK := by nlinarith
    omega
  have mu1 := mul (w 2 l₁ (by omega) rfl (by omega)) p2 (hWB _ (by nlinarith))
  have ad1 := add mu1 (w 3 l₂ (by omega) rfl (by omega)) (hWB _ (by omega))
  have hpn : (l₁ * 2 ^ g.nK + l₂) * nb ≤ 2 ^ B * 2 ^ B :=
    Nat.mul_le_mul (by omega) hnbB.le
  have mu2 := mul ad1 (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E4) (k := 25)
    (y := nb) (by omega) (G _ 22 (by omega)) (hWB _ (by omega))) (hWS _ (by omega))
  have ad2 := add (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E4) (k := 26)
    (y := hv 23) (by omega) (G _ 23 (by omega)) (hle _ hhv.2)) mu2 (hWS _ (by omega))
  obtain ⟨s1, s2, s3, s4⟩ := hsg l₁ t1 l₂ t2 r hrnb
  have ad3 := add ad2 (w 1 r (by omega) rfl (by omega)) (hle _ s2.le)
  have ld3 := ldv ad3 s2 s3 s1 s4
  have e3 : E0 ++ [τ, r] ++ [l₁] = E0 ++ [τ, r, l₁] := by simp
  have e4 : E0 ++ [τ, r, l₁] ++ [l₂] = E4 := by simp [hE4]
  have e1 : E0 ++ [τ] ++ [r] = E0 ++ [τ, r] := by simp
  rw [← e4] at ld3
  have L2 := lett ld2 ld3
  rw [← e3] at L2
  have L1 := lett ld1 L2
  rw [← e1] at L1
  have L := lett Dv (lett sf L1)
  refine L.mono ?_
  have t1 := sr2lkrta_ldT_le (x := i) (y := nb) (B := B) (by omega) hnbB
  have := sr2lkrta_et_le B
  have : 30 * g.nK ≤ 30 * B := by omega
  have : B ≤ (B + 2) ^ 2 := by nlinarith
  omega

end Sr2lnkrexG

open Light

set_option maxHeartbeats 2000000 in
/-- **The SIGA fill** (`SIGA = hv 26`, `nT·nb` words, `nb = hv 22`): for `τ < nT`, `r < nb`,
`SIGA[nb·τ + r] = (sigOf λ₁ λ₂).getD r 0` with `(λ₁, λ₂, _) = tr τ` read from LT. -/
theorem sr2lkrta_siga_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaSigaE)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {g : Sr2lvgPar} {H PB D B nT : ℕ}
    {hv : ℕ → ℕ} {tr : ℕ → ℕ × ℕ × ℕ} {sigOf : ℕ → ℕ → List ℕ}
    (hH : ∀ s < 28, μ (H + s) = hv s ∧ H + s < PB ∧
      (H + s < hv 26 ∨ hv 26 + nT * hv 22 ≤ H + s) ∧ (hv s : ℤ) ≤ lim.word)
    (h4 : hv 4 = g.nK)
    (hlt : ∀ τ < nT, ∀ f < 3, μ (hv 11 + 3 * τ + f) = ((sr2lkrtaTw (tr τ)).getD f 0 : ℤ) ∧
      hv 11 + 3 * τ + f < PB ∧ (hv 11 + 3 * τ + f < hv 26 ∨ hv 26 + nT * hv 22 ≤ hv 11 + 3 * τ + f))
    (htrb : ∀ τ < nT, (tr τ).1 < 2 ^ g.nK ∧ (tr τ).2.1 < 2 ^ g.nK)
    (hsg : ∀ l₁ < 2 ^ g.nK, ∀ l₂ < 2 ^ g.nK, ∀ r < hv 22,
      μ (hv 23 + (l₁ * 2 ^ g.nK + l₂) * hv 22 + r) = ((sigOf l₁ l₂).getD r 0 : ℤ) ∧
      hv 23 + (l₁ * 2 ^ g.nK + l₂) * hv 22 + r < PB ∧
      (hv 23 + (l₁ * 2 ^ g.nK + l₂) * hv 22 + r < hv 26 ∨
        hv 26 + nT * hv 22 ≤ hv 23 + (l₁ * 2 ^ g.nK + l₂) * hv 22 + r) ∧
      ((sigOf l₁ l₂).getD r 0 : ℤ) ≤ lim.word)
    (hAP : hv 26 + nT * hv 22 ≤ PB)
    (hD : 3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaSigaE) ≤ D)
    (hsp : PB + D ≤ lim.space) (hd : d + 1 < lim.depth) (hnB : nT * hv 22 < 2 ^ B)
    (hKB : 2 * g.nK < B) (hW : ((2 ^ (2 * B + 8) + lim.space : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(hv 26 : ℤ), ((nT * hv 22 : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lake3FillT (nT * hv 22) (sr2lkrtaUT B + 80 * 28 + 40)) fun r μ' => r = 0 ∧
        (∀ τ < nT, ∀ r < hv 22, μ' (hv 26 + hv 22 * τ + r) =
          ((sigOf (tr τ).1 (tr τ).2.1).getD r 0 : ℤ)) ∧
        ∀ z < PB, (z < hv 26 ∨ hv 26 + nT * hv 22 ≤ z) → μ' z = μ z := by
  have hsw : (lim.space : ℤ) ≤ lim.word := le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hW
  have M := sr2lkrtaFillH_meets hp hq hdiv hpow hlog hv
    (fun i => (sigOf (tr (i / hv 22)).1 (tr (i / hv 22)).2.1).getD (i % hv 22) 0) hAP hD hsp
    hsw hd hH (t := sr2lkrtaUT B) fun i hi μc h1 h2 => by
      have e : ∀ z, z < PB → (z < hv 26 ∨ hv 26 + nT * hv 22 ≤ z) →
          sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc z = μ z := fun z hz hz' => by
        rw [sr2lake3_edIn_lt hz, h2 z hz (by omega)]
      refine Sr2lnkrexG.sr2lkrta_siga h4 hi hnB hKB
        ⟨by
            have h0 : 0 < nT := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
            have := (hlt 0 h0 0 (by omega)).2.1; omega,
          by
            have h0 : 0 < hv 22 := Nat.pos_of_ne_zero (by intro h; rw [h] at hi; simp at hi)
            have := (hsg 0 Nat.one_le_two_pow 0 Nat.one_le_two_pow 0 h0).2.1; omega⟩
        (fun τ hτ f hf => ?_) htrb
        (fun l₁ h₁ l₂ h₂ r hr => ?_) hW
      · obtain ⟨a, b, c'⟩ := hlt τ hτ f hf
        exact ⟨by rw [e _ b c', a], by omega, Or.inl b⟩
      · obtain ⟨a, b, c', w⟩ := hsg l₁ h₁ l₂ h₂ r hr
        exact ⟨by rw [e _ b c', a], by omega, Or.inl b, w⟩
  refine M.mono le_rfl fun r μ' ⟨h1, h2, h3⟩ => ⟨h1, fun τ hτ r hr => ?_, h3⟩
  have := h2 (hv 22 * τ + r) (by nlinarith)
  obtain ⟨d1, d2⟩ := sr2lkrta_divmod (τ := τ) hr
  rwa [d1, d2, ← Nat.add_assoc] at this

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
# Shared-rows 2.8532298: kind RAM library, the row decoder table VOFA (`ModSr2LayKindRamLibTupsAdQ`)

Prefix `sr2lkrta`. Round `i < PV[nT]` of the VOFA fill (`sr2lkrtaVofaE`, target `VOFA = hv 24`):
`τ` = binary search of `i` in PV (`hv 17`, `nT + 1` entries, `nT = hv 14`), `ρ = i − PV[τ]`,
then the label rule of tuple `τ` (`sr2lkrtaTupE`) with `x = y = ρ` on
`sr2lkrtaVofE = (vNum < numR ? vNum : 0)` (`sr2lkrtaVofV`, which is `(lab.vOf τ ρ).val` of
`sr2lvlLab` with `v₀ = 0`, `sr2lkrta_vOf_eq`). **`sr2lkrta_vofa_meets`**:
`VOFA[PV[τ] + ρ] = sr2lkrtaVofV g numR tr τ ρ` for `τ < nT`, `ρ < x τ`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The label body of the row decoder (tuple env, `x = ρ`). -/
def sr2lkrtaVofE : Sr2lnkrexE := lett sr2lkrtaVNumE (lt (v 18) (v 10) (v 18) (c 0))

/-- The VOFA fill body. -/
def sr2lkrtaVofaE : Sr2lnkrexE :=
  lett (sr2lake3BsE 31 20 17 2) (lett (sub (v 2) (ld (add (v 20) (v 31))))
    (sr2lkrtaTupE 33 31 32 32 sr2lkrtaVofE))

/-- The row decoder value. -/
def sr2lkrtaVofV (g : Sr2lvgPar) (numR : ℕ) (tr : ℕ → ℕ × ℕ × ℕ) (τ ρ : ℕ) : ℕ :=
  if g.vNum (tr τ).1 (tr τ).2.1 (tr τ).2.2 ρ < numR then g.vNum (tr τ).1 (tr τ).2.1 (tr τ).2.2 ρ
  else 0

/-- The block of `i` in the prefix sums of `f`. -/
def sr2lkrtaFg (f : ℕ → ℕ) (n i : ℕ) : ℕ := Nat.findGreatest (fun c => sr2lake3Off f c ≤ i) n

theorem sr2lkrta_fg_spec (f : ℕ → ℕ) {n i : ℕ} (hi : i < sr2lake3Off f n) :
    sr2lkrtaFg f n i < n ∧ sr2lake3Off f (sr2lkrtaFg f n i) ≤ i ∧
      i < sr2lake3Off f (sr2lkrtaFg f n i + 1) := by
  have h0 : sr2lake3Off f 0 ≤ i := by simp [sr2lake3Off]
  have hs : sr2lake3Off f (sr2lkrtaFg f n i) ≤ i :=
    Nat.findGreatest_spec (P := fun c => sr2lake3Off f c ≤ i) (Nat.zero_le n) h0
  have hle : sr2lkrtaFg f n i ≤ n := Nat.findGreatest_le _
  have hlt : sr2lkrtaFg f n i < n := lt_of_le_of_ne hle fun h => by rw [h] at hs; omega
  refine ⟨hlt, hs, ?_⟩
  by_contra hc
  exact Nat.findGreatest_is_greatest (P := fun c => sr2lake3Off f c ≤ i) (n := n)
    (k := sr2lkrtaFg f n i + 1) (Nat.lt_succ_self _) (by omega) (by omega)

theorem sr2lkrta_fg_at (f : ℕ → ℕ) {n τ ρ : ℕ} (hτ : τ < n) (hρ : ρ < f τ) :
    sr2lkrtaFg f n (sr2lake3Off f τ + ρ) = τ :=
  sr2lkrta_fg_off f hτ (by omega) (by unfold sr2lake3Off; rw [sum_range_succ]; omega)

/-- The row decoder of `sr2lvlLab`. -/
theorem sr2lkrta_vOf_eq (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ) {numR numJ nP : ℕ}
    (π : Fin numJ → Fin nP) (v₀ : Fin numR) (j₀ : Fin numJ) (hv₀ : v₀.val = 0) (τ ρ : ℕ) :
    ((sr2lvlLab g sigOf π v₀ j₀).vOf τ ρ).val = sr2lkrtaVofV g numR (sr2lvlTrip g) τ ρ := by
  unfold sr2lvlLab sr2lkrtaVofV
  simp only
  split_ifs <;> simp [hv₀]

theorem sr2lkrta_vofaT_le {nT B : ℕ} (h : nT < 2 ^ B) :
    sr2lake3BsT nT + (15 + (15 + 15 + 20 + 15) + 27 +
      (sr2lkrtaET B + 72 + 18 * 100 + 3 * 165) + 15) + 15 ≤ sr2lkrtaUT B := by
  have h1 := sr2lkrta_bsT_le h; have h2 := le_trans (sr2lkrta_et_le B) (Nat.sub_le _ _)
  linarith

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 8000000 in
/-- **The VOFA round.** -/
theorem sr2lkrta_vofa {g : Sr2lvgPar} {H i B nT : ℕ} {hv : ℕ → ℕ} {tr : ℕ → ℕ × ℕ × ℕ}
    {x : ℕ → ℕ} (hOK : g.OK)
    (hgv : hv 2 = g.NF ∧ hv 3 = g.NO ∧ hv 4 = g.nK ∧ hv 5 = g.FF ∧ hv 6 = g.FO)
    (hT : Sr2lkrtaTabs S PB D ν g (hv 0) (hv 1))
    (hLT : ∀ τ < nT, ∀ f < 3, ν (hv 11 + 3 * τ + f) = ((sr2lkrtaTw (tr τ)).getD f 0 : ℤ) ∧
      hv 11 + 3 * τ + f < S ∧ (hv 11 + 3 * τ + f < PB ∨ PB + D ≤ hv 11 + 3 * τ + f))
    (htr : ∀ τ < nT, (tr τ).1 < 2 ^ g.nK ∧ (tr τ).2.1 < 2 ^ g.nK ∧ (tr τ).2.2 < 2 ^ B)
    (hpv : ∀ c ≤ nT, ν (hv 17 + c) = (sr2lake3Off x c : ℤ) ∧ hv 17 + c < S ∧
      (hv 17 + c < PB ∨ PB + D ≤ hv 17 + c))
    (h14 : hv 14 = nT) (hi : i < sr2lake3Off x nT) (hnB : sr2lake3Off x nT < 2 ^ B)
    (hTB : nT < 2 ^ B)
    (hsm : hv 7 < 2 ^ B ∧ hv 8 < 2 ^ B ∧ hv 9 < 2 ^ B)
    (hbig : hv 0 ≤ S ∧ hv 1 ≤ S ∧ hv 10 ≤ S ∧ PB ≤ S ∧ 3 ≤ S ∧ hv 17 ≤ S)
    (hB : g.nK + g.NF + g.NO < B) (hW : ((2 ^ (2 * B + 8) + S : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lkrtaVofaE (sr2lkrtaE0 H PB i hv)
      (sr2lkrtaVofV g (hv 7) tr (sr2lkrtaFg x nT i) (i - sr2lake3Off x (sr2lkrtaFg x nT i)))
      (sr2lkrtaUT B) := by
  have hp8 : 2 ^ (2 * B + 8) = 2 ^ B * 2 ^ B * 256 := sr2lkrta_pow8 B
  have hW0 : ((2 ^ (2 * B + 8) : ℕ) : ℤ) ≤ W := le_trans (by push_cast; linarith) hW
  have hSW : (S : ℤ) ≤ W := le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hW
  have hWn : ∀ m : ℕ, m ≤ 2 ^ (2 * B + 8) → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW0
  have hB0 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have hB1 : 2 ^ B ≤ 2 ^ (2 * B + 8) := by rw [hp8]; nlinarith
  have hWB : ∀ m : ℕ, m ≤ 2 ^ B → (m : ℤ) ≤ W := fun m hm => hWn m (le_trans hm hB1)
  have hle : ∀ m : ℕ, m ≤ S → (m : ℤ) ≤ W := fun m hm => le_trans (by exact_mod_cast hm) hSW
  obtain ⟨s7, s8, s9⟩ := hsm
  obtain ⟨b0, b1, b10, bP, b3, b17⟩ := hbig
  set E0 := sr2lkrtaE0 H PB i hv with hE0
  have hl0 : E0.length = 31 := sr2lkrta_e0_len H PB i hv
  have g2 : E0.getD 2 0 = i := by
    have := (sr2lkrta_e0_getD01 H PB i hv []).2.2; rwa [List.append_nil] at this
  have A : ∀ (xs : List ℕ) (k : ℕ), (E0 ++ xs).getD (31 + k) 0 = xs.getD k 0 :=
    sr2lkrta_e0_app H PB i hv
  have G : ∀ (xs : List ℕ) (s : ℕ), s < 28 → (E0 ++ xs).getD (3 + s) 0 = hv s := fun xs s hs =>
    sr2lkrta_e0_getD H PB i hv xs hs
  have G0 : ∀ s, s < 28 → E0.getD (3 + s) 0 = hv s := fun s hs => by
    have := G [] s hs; rwa [List.append_nil] at this
  -- τ = binary search
  have hmono := sr2lake3_off_mono x
  have hoffle : ∀ c ≤ nT, sr2lake3Off x c ≤ sr2lake3Off x nT := fun c hc => hmono hc
  have BS := bs (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E0)
    (ℓ := 31) (kA := 20) (km := 17) (kg := 2) (A := hv 17) (m := nT) (g := i)
    (sr2lake3Off x) hl0 (by omega) (by omega) (by omega)
    (G0 17 (by omega)) (by rw [G0 14 (by omega), h14]) g2
    (fun c hc => by
      obtain ⟨a, b, d⟩ := hpv c hc
      exact ⟨a, b, d, hWB _ (by have := hoffle c hc; omega)⟩) hSW
    (hWn _ (by rw [hp8]; nlinarith))
  rw [sr2lake3_bs_eq _ hmono (by simp [sr2lake3Off]) Nat.lt_log2_self] at BS
  obtain ⟨hτT, hτ1, hτ2⟩ := sr2lkrta_fg_spec x hi
  set τ := sr2lkrtaFg x nT i with hτdef
  have hpe : Nat.findGreatest (fun c => sr2lake3Off x c ≤ i) nT = τ := rfl
  rw [hpe] at BS
  -- ρ = i − PV[τ]
  obtain ⟨q1, q2, q3⟩ := hpv τ hτT.le
  have ad := add (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E0 ++ [τ]) (k := 20)
      (y := hv 17) (by simp [hl0]) (G _ 17 (by omega)) (hle _ b17))
    (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E0 ++ [τ]) (k := 31) (y := τ)
      (by simp [hl0]) (by rw [show 31 = 31 + 0 by rfl, A]; rfl) (hWB _ (by omega)))
    (hle _ q2.le)
  have ldp := ldv ad q2 q3 q1 (hWB _ (by omega))
  have sρ := sub (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E0 ++ [τ]) (k := 2)
    (by simp [hl0]) (by rw [sr2lnkrexm_getD_left _ (by omega), g2]) (hWB _ (by omega))) ldp
  set ρ := i - sr2lake3Off x τ with hρ
  have hρB : ρ < 2 ^ B := by omega
  -- the tuple rule
  obtain ⟨t1, t2, t3⟩ := htr τ hτT
  have e2 : E0 ++ [τ] ++ [ρ] = E0 ++ [τ, ρ] := by simp
  have eτ : (E0 ++ [τ, ρ]).getD 31 0 = τ := by rw [show 31 = 31 + 0 by rfl, A]; rfl
  have eρ : (E0 ++ [τ, ρ]).getD 32 0 = ρ := by rw [show 32 = 31 + 1 by rfl, A]; rfl
  have TU := sr2lkrta_tupR (xs := [τ, ρ]) (kτ := 31) (kx := 32) (ky := 32) (B := B)
    (e := sr2lkrtaVofE) (val := sr2lkrtaVofV g (hv 7) tr τ ρ) (tb := sr2lkrtaET B + 72)
    hOK hgv hT hLT ⟨t1, t2, t3⟩ hτT (by simp) eτ eρ eρ ⟨s7, s8, s9, hρB, hρB⟩
    ⟨b0, b1, b10, bP, b3⟩ hB hW (fun H' => by
      have vn := sr2lkrta_vNumE (z := (tr τ).2.2) (ρ := ρ) (y := ρ) (numR := hv 7) (nP := hv 8)
        (SL := hv 9) (INV := hv 10) (PB' := PB) H' t3 hρB
      set u := g.vNum (tr τ).1 (tr τ).2.1 (tr τ).2.2 ρ with hu
      have hu0 : (u : ℤ) ≤ W := vn.le
      refine (lett vn (Sr2lnkrexG.lt
        (vat (k := 18) (y := u) (by simp [sr2lkrtaEnv]) rfl hu0)
        (vat (k := 10) (y := hv 7) (by simp [sr2lkrtaEnv]) rfl (hWB _ s7.le))
        (fun _ => vat (k := 18) (y := u) (by simp [sr2lkrtaEnv]) rfl hu0)
        (fun _ => c (hWB 0 (by omega))))).mono ?_
      have : max 15 10 = 15 := rfl
      omega)
  have L := lett BS (lett sρ (by rw [e2]; exact TU))
  refine L.mono ?_
  exact sr2lkrta_vofaT_le hTB

end Sr2lnkrexG

open Light

set_option maxHeartbeats 2000000 in
/-- **The VOFA fill** (`VOFA = hv 24`, `PV[nT]` words): `VOFA[PV[τ] + ρ] = sr2lkrtaVofV g numR tr
τ ρ` for `τ < nT`, `ρ < x τ`, where PV (`hv 17`) holds `sr2lake3Off x c = Σ_{j<c} x j`. -/
theorem sr2lkrta_vofa_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaVofaE)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {g : Sr2lvgPar} {H PB D B nT : ℕ}
    {hv : ℕ → ℕ} {tr : ℕ → ℕ × ℕ × ℕ} {x : ℕ → ℕ} (hOK : g.OK)
    (hL : Sr2lkrtaLay μ g H PB (hv 24) (hv 24 + sr2lake3Off x nT) hv nT tr)
    (hw : ∀ s < 28, (hv s : ℤ) ≤ lim.word) (htrz : ∀ τ < nT, (tr τ).2.2 < 2 ^ B)
    (hpv : ∀ c ≤ nT, μ (hv 17 + c) = (sr2lake3Off x c : ℤ) ∧ hv 17 + c < PB ∧
      (hv 17 + c < hv 24 ∨ hv 24 + sr2lake3Off x nT ≤ hv 17 + c))
    (h14 : hv 14 = nT) (hAP : hv 24 + sr2lake3Off x nT ≤ PB)
    (hD : 3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaVofaE) ≤ D)
    (hsp : PB + D ≤ lim.space) (hd : d + 1 < lim.depth)
    (hsm : hv 7 < 2 ^ B ∧ hv 8 < 2 ^ B ∧ hv 9 < 2 ^ B)
    (hbig : hv 0 ≤ lim.space ∧ hv 1 ≤ lim.space ∧ hv 10 ≤ lim.space ∧ 3 ≤ lim.space)
    (hnB : sr2lake3Off x nT < 2 ^ B) (hTB : nT < 2 ^ B) (hB : g.nK + g.NF + g.NO < B)
    (hW : ((2 ^ (2 * B + 8) + lim.space : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(hv 24 : ℤ), ((sr2lake3Off x nT : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lake3FillT (sr2lake3Off x nT) (sr2lkrtaUT B + 80 * 28 + 40)) fun r μ' => r = 0 ∧
        (∀ τ < nT, ∀ ρ < x τ, μ' (hv 24 + sr2lake3Off x τ + ρ) =
          (sr2lkrtaVofV g (hv 7) tr τ ρ : ℤ)) ∧
        ∀ z < PB, (z < hv 24 ∨ hv 24 + sr2lake3Off x nT ≤ z) → μ' z = μ z := by
  have hsw : (lim.space : ℤ) ≤ lim.word := le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hW
  have M := sr2lkrtaFillH_meets hp hq hdiv hpow hlog hv
    (fun i => sr2lkrtaVofV g (hv 7) tr (sr2lkrtaFg x nT i) (i - sr2lake3Off x (sr2lkrtaFg x nT i)))
    hAP hD hsp hsw hd (fun s hs => by
      obtain ⟨a, b, c'⟩ := hL.hd s hs; exact ⟨a, b, c', hw s hs⟩)
    (t := sr2lkrtaUT B) fun i hi μc h1 h2 => by
      have hag : ∀ z < PB, (z < hv 24 ∨ hv 24 + sr2lake3Off x nT ≤ z) → μc z = μ z :=
        fun z hz hz' => h2 z hz (by omega)
      obtain ⟨V1, V2⟩ := hL.view (S := lim.space) (D := D) (by omega) hag
        [(H : ℤ), (PB : ℤ), (i : ℤ)]
      obtain ⟨b0, b1, b10, b3⟩ := hbig
      refine Sr2lnkrexG.sr2lkrta_vofa hOK hL.gv V1 V2
        (fun τ hτ => ⟨(hL.trb τ hτ).1, (hL.trb τ hτ).2, htrz τ hτ⟩) (fun c hc => ?_) h14 hi hnB
        hTB hsm ⟨b0, b1, b10, by omega, b3, by have := (hpv 0 (Nat.zero_le _)).2.1; omega⟩ hB hW
      obtain ⟨a, b, c'⟩ := hpv c hc
      exact ⟨by rw [sr2lake3_edIn_lt b, hag _ b c', a], by omega, Or.inl b⟩
  refine M.mono le_rfl fun r μ' ⟨h1, h2, h3⟩ => ⟨h1, fun τ hτ ρ hρ => ?_, h3⟩
  have hlt : sr2lake3Off x τ + ρ < sr2lake3Off x nT := by
    have : sr2lake3Off x (τ + 1) = sr2lake3Off x τ + x τ := by
      unfold sr2lake3Off; rw [sum_range_succ]
    have := sr2lake3_off_mono x (show τ + 1 ≤ nT by omega)
    omega
  have := h2 (sr2lake3Off x τ + ρ) hlt
  rw [sr2lkrta_fg_at x hτ hρ, Nat.add_sub_cancel_left, ← Nat.add_assoc] at this
  exact this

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
# Shared-rows 2.8532298: kind RAM library, the name decoder table INV (`ModSr2LayKindRamLibTupsAdR`)

Prefix `sr2lkrta`. `INV = hv 10`, `SL·nP` cells (`SL = hv 9 = numJ / nP + 1`, `nP = hv 8`).
* **`sr2lkrta_inv0_meets`**: the zero fill (plain expression `c 0`, no header).
* `sr2lkrtaScatH_meets`: a call-scatter with the 28-word header prefix.
* **`sr2lkrta_inv_meets`**: the descending scatter (`sr2lkrtaInvE`) over `i < numJ`
  (`numJ = hv 27`) writing `numJ − i` at `sr2lkrtaAdr π i = (j/nP)·nP + PA[j]`,
  `j = numJ − 1 − i` (`PA = hv 21`, `PA[j] = π j`). On the zero-filled table it leaves
  `INV[s·nP + a] = sr2lake3InvM π numJ s a` (`sr2lkrta_sc_inv`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE Light

set_option maxHeartbeats 1000000 in
/-- **The INV zero fill.** -/
theorem sr2lkrta_inv0_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog (Sr2lnkrexE.c 0)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A n H PB D B : ℕ}
    (hAP : A + n ≤ PB) (hD : 3 + sr2lnkrexDep (Sr2lnkrexE.c 0) ≤ D) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(A : ℤ), (n : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lake3FillT n (sr2lkrtaUT B + 80 * 28 + 40)) fun r μ' => r = 0 ∧
        (∀ i < n, μ' (A + i) = 0) ∧ ∀ z < PB, (z < A ∨ A + n ≤ z) → μ' z = μ z := by
  have M := sr2lake3FillX_meets (μ := μ) (H := H) hp hq hdiv hpow hlog (fun _ => 0) hAP hD hsp hsw hd
    (t := 10) fun i _ μc _ _ => Sr2lnkrexG.c (le_trans (by positivity) hsw)
  refine M.mono (sr2lkrta_fillT_mono _ (by unfold sr2lkrtaUT; omega)) fun r μ' ⟨h1, h2, h3⟩ =>
    ⟨h1, fun i hi => by simpa using h2 i hi, h3⟩

set_option maxHeartbeats 1000000 in
/-- **A call-scatter with the header prefix.** -/
theorem sr2lkrtaScatH_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    {b : Sr2lnkrexE} (hp : P[p]? = some (sr2lake3ScatBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog (sr2lake3Pre 0 0 sr2lkrtaK b)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A n K H PB D t : ℕ} (hv : ℕ → ℕ)
    (adr : ℕ → ℕ) (hAP : A + K ≤ PB)
    (hD : 3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK b) ≤ D) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hnw : (n : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hadr : ∀ i < n, adr i < K)
    (hH : ∀ s < 28, μ (H + s) = hv s ∧ H + s < PB ∧ (H + s < A ∨ A + K ≤ H + s) ∧
      (hv s : ℤ) ≤ lim.word)
    (hb : ∀ i < n, ∀ μc : ℕ → ℤ, (∀ x < PB, (x < A ∨ A + K ≤ x) → μc x = μ x) →
      Sr2lnkrexG lim.word lim.space PB D (sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc) b
        (sr2lkrtaE0 H PB i hv) (adr i) t) :
    Meets lim P p d [(A : ℤ), (n : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lake3FillT n (t + 80 * 28 + 40)) fun r μ' => r = 0 ∧
        (∀ x < K, μ' (A + x) = sr2lake3Sc n adr (fun x => μ (A + x)) n x) ∧
        ∀ x < PB, (x < A ∨ A + K ≤ x) → μ' x = μ x := by
  refine sr2lake3ScatX_meets hp hq hdiv hpow hlog adr hAP hD hsp hsw hnw hd hadr
    fun i hi μc h2 => ?_
  have hb' := hb i hi μc h2
  have H28 : H + 28 ≤ PB := by have := (hH 27 (by omega)).2.1; omega
  refine Sr2lnkrexG.pre (kH := 0) (H := H) hv hsw 28 0 [H, PB, i] (by simp) rfl
    (by omega) (fun s hs => ?_) hb'
  obtain ⟨a, b, c, w⟩ := hH s hs
  rw [Nat.zero_add] at *
  refine ⟨?_, Or.inl b, w⟩
  rw [sr2lake3_edIn_lt b, h2 _ b c, a]

/-- The scatter only reads the start table at its own cell. -/
theorem sr2lkrta_sc_c0 {n : ℕ} {adr : ℕ → ℕ} {c0 : ℕ → ℤ} {x : ℕ} (h0 : c0 x = 0) :
    ∀ m, sr2lake3Sc n adr c0 m x = sr2lake3Sc n adr (fun _ => 0) m x
  | 0 => by simpa [sr2lake3Sc] using h0
  | m + 1 => by simp only [sr2lake3Sc]; rw [sr2lkrta_sc_c0 h0 m]

/-- The INV scatter body (address of round `i`). -/
def sr2lkrtaInvE : Sr2lnkrexE :=
  lett (sub (sub (v 30) (c 1)) (v 2))
    (add (mul (sr2lnkrexmLdiv 32 (v 31) (v 11)) (v 11)) (ld (add (v 24) (v 31))))

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The INV scatter round.** -/
theorem sr2lkrta_invR {numJ nP : ℕ} (π : Fin numJ → Fin nP) {H i B : ℕ} {hv : ℕ → ℕ}
    (h8 : hv 8 = nP) (h27 : hv 27 = numJ) (hi : i < numJ) (hJB : numJ < 2 ^ B)
    (hPB : nP < 2 ^ B) (h21 : hv 21 ≤ S)
    (hpa : ∀ j (hj : j < numJ), ν (hv 21 + j) = ((π ⟨j, hj⟩).val : ℤ) ∧ hv 21 + j < S ∧
      (hv 21 + j < PB ∨ PB + D ≤ hv 21 + j))
    (hW : ((2 ^ (2 * B + 8) + S : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lkrtaInvE (sr2lkrtaE0 H PB i hv) (sr2lkrtaAdr π i)
      (sr2lkrtaUT B) := by
  have hp8 : 2 ^ (2 * B + 8) = 2 ^ B * 2 ^ B * 256 := sr2lkrta_pow8 B
  have hW0 : ((2 ^ (2 * B + 8) : ℕ) : ℤ) ≤ W := le_trans (by push_cast; linarith) hW
  have hSW : (S : ℤ) ≤ W := le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hW
  have hWn : ∀ m : ℕ, m ≤ 2 ^ (2 * B + 8) → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW0
  have hB0 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have hB1 : 2 ^ B ≤ 2 ^ (2 * B + 8) := by rw [hp8]; nlinarith
  have hWB : ∀ m : ℕ, m ≤ 2 ^ B → (m : ℤ) ≤ W := fun m hm => hWn m (le_trans hm hB1)
  have hle : ∀ m : ℕ, m ≤ S → (m : ℤ) ≤ W := fun m hm => le_trans (by exact_mod_cast hm) hSW
  set E0 := sr2lkrtaE0 H PB i hv with hE0
  have hl0 : E0.length = 31 := sr2lkrta_e0_len H PB i hv
  have g2 : E0.getD 2 0 = i := by
    have := (sr2lkrta_e0_getD01 H PB i hv []).2.2; rwa [List.append_nil] at this
  have A : ∀ (xs : List ℕ) (k : ℕ), (E0 ++ xs).getD (31 + k) 0 = xs.getD k 0 :=
    sr2lkrta_e0_app H PB i hv
  have G : ∀ (xs : List ℕ) (s : ℕ), s < 28 → (E0 ++ xs).getD (3 + s) 0 = hv s := fun xs s hs =>
    sr2lkrta_e0_getD H PB i hv xs hs
  have G0 : ∀ s, s < 28 → E0.getD (3 + s) 0 = hv s := fun s hs => by
    have := G [] s hs; rwa [List.append_nil] at this
  set j := numJ - 1 - i with hj
  have hjJ : j < numJ := by omega
  set a := (π ⟨j, hjJ⟩).val with ha
  have haP : a < nP := (π ⟨j, hjJ⟩).isLt
  have hP0 : 0 < nP := by omega
  -- j
  have sj := sub (sub (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E0) (k := 30)
      (y := numJ) (by omega) (by rw [G0 27 (by omega), h27]) (hWB _ (by omega)))
      (c (env := E0) (n := 1) (hWB _ (by omega))))
    (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E0) (k := 2) (y := i) (by omega)
      g2 (hWB _ (by omega)))
  rw [show numJ - 1 - i = j from rfl] at sj
  set E1 := E0 ++ [j] with hE1
  have hl1 : E1.length = 32 := by simp [hE1, hl0]
  have v11 : ∀ xs : List ℕ, Sr2lnkrexG W S PB D ν (Sr2lnkrexE.v 11) (E0 ++ xs) nP 15 := fun xs =>
    vat (by rw [List.length_append, hl0]; omega) (by rw [G xs 8 (by omega), h8]) (hWB _ hPB.le)
  have vj : Sr2lnkrexG W S PB D ν (Sr2lnkrexE.v 31) E1 j 15 :=
    vat (by omega) (by rw [hE1, show 31 = 31 + 0 by rfl, A]; rfl) (hWB _ (by omega))
  have Dv := ldiv (ℓ := 32) hl1 vj (by rw [hE1, List.append_assoc]; exact v11 _) hP0
    (hWn _ (by rw [hp8]; nlinarith))
  have hjd : j / nP * nP ≤ j := Nat.div_mul_le_self j nP
  have mu := mul Dv (v11 [j]) (hWB _ (by omega))
  obtain ⟨p1, p2, p3⟩ := hpa j hjJ
  have ad := add (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E1) (k := 24)
      (y := hv 21) (by omega) (by rw [hE1, G _ 21 (by omega)]) (hle _ h21)) vj (hle _ p2.le)
  have ld1 := ldv ad p2 p3 p1 (hWB _ (by omega))
  have top := add mu ld1 (hWn _ (by rw [hp8]; nlinarith))
  have hval : j / nP * nP + a = sr2lkrtaAdr π i := by
    unfold sr2lkrtaAdr sr2lkrtaKey; rw [dite_cond_eq_true (eq_true hjJ)]
  rw [hval] at top
  have L := lett sj top
  refine L.mono ?_
  have t1 := sr2lkrta_ldT_le (x := j) (y := nP) (B := B) (by omega) hPB
  have t2 := le_trans (sr2lkrta_et_le B) (Nat.sub_le _ _)
  have t3 : sr2lkrtaET B = 20000 * (B + 2) ^ 3 := rfl
  have t4 : (B + 2) ^ 2 ≤ (B + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  linarith

end Sr2lnkrexG

set_option maxHeartbeats 2000000 in
/-- **The INV scatter** (`INV = hv 10`, `numJ = hv 27` rounds, `SL·nP` cells): on the zero-filled
table it leaves `INV[s·nP + a] = sr2lake3InvM π numJ s a` for `s < SL`, `a < nP`. -/
theorem sr2lkrta_inv_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3ScatBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaInvE)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {H PB D B numJ nP : ℕ} {hv : ℕ → ℕ}
    (π : Fin numJ → Fin nP)
    (hH : ∀ s < 28, μ (H + s) = hv s ∧ H + s < PB ∧
      (H + s < hv 10 ∨ hv 10 + hv 9 * hv 8 ≤ H + s) ∧ (hv s : ℤ) ≤ lim.word)
    (h8 : hv 8 = nP) (h9 : hv 9 = sr2lvgSL numJ nP) (h27 : hv 27 = numJ)
    (hpa : ∀ j (hj : j < numJ), μ (hv 21 + j) = ((π ⟨j, hj⟩).val : ℤ) ∧ hv 21 + j < PB ∧
      (hv 21 + j < hv 10 ∨ hv 10 + hv 9 * hv 8 ≤ hv 21 + j))
    (hz : ∀ x < hv 9 * hv 8, μ (hv 10 + x) = 0)
    (hAP : hv 10 + hv 9 * hv 8 ≤ PB)
    (hD : 3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaInvE) ≤ D)
    (hsp : PB + D ≤ lim.space) (hd : d + 1 < lim.depth) (hJB : numJ < 2 ^ B) (hPB : nP < 2 ^ B)
    (hW : ((2 ^ (2 * B + 8) + lim.space : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(hv 10 : ℤ), (numJ : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lake3FillT numJ (sr2lkrtaUT B + 80 * 28 + 40)) fun r μ' => r = 0 ∧
        (∀ s < hv 9, ∀ a < hv 8, μ' (hv 10 + (s * hv 8 + a)) = (sr2lake3InvM π numJ s a : ℤ)) ∧
        ∀ z < PB, (z < hv 10 ∨ hv 10 + hv 9 * hv 8 ≤ z) → μ' z = μ z := by
  have hsw : (lim.space : ℤ) ≤ lim.word := le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hW
  have hnw : (numJ : ℤ) ≤ lim.word := by
    have hp8 : 2 ^ (2 * B + 8) = 2 ^ B * 2 ^ B * 256 := Sr2lnkrexG.sr2lkrta_pow8 B
    have : numJ ≤ 2 ^ (2 * B + 8) + lim.space := by rw [hp8]; nlinarith
    exact le_trans (by exact_mod_cast this) hW
  have M := sr2lkrtaScatH_meets (K := hv 9 * hv 8) hp hq hdiv hpow hlog hv (sr2lkrtaAdr π) hAP
    hD hsp hsw hnw hd (fun i hi => by
      have hP0 : 0 < nP := lt_of_le_of_lt (Nat.zero_le _) (π ⟨0, by omega⟩).isLt
      have := sr2lkrta_key_lt π hP0 (numJ - 1 - i)
      unfold sr2lkrtaAdr; rw [h9, h8]; exact this) hH
    (t := sr2lkrtaUT B) fun i hi μc h2 => by
      have e : ∀ z, z < PB → (z < hv 10 ∨ hv 10 + hv 9 * hv 8 ≤ z) →
          sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc z = μ z := fun z hz hz' => by
        rw [sr2lake3_edIn_lt hz, h2 z hz hz']
      refine Sr2lnkrexG.sr2lkrta_invR π h8 h27 hi hJB hPB
        (by have := (hpa 0 (by omega)).2.1; omega) (fun j hj => ?_) hW
      obtain ⟨a, b, c'⟩ := hpa j hj
      exact ⟨by rw [e _ b c', a], by omega, Or.inl b⟩
  refine M.mono le_rfl fun r μ' ⟨h1, h2', h3⟩ => ⟨h1, fun s hs a ha => ?_, h3⟩
  have hx : s * hv 8 + a < hv 9 * hv 8 := by
    have : s * hv 8 + hv 8 ≤ hv 9 * hv 8 := by nlinarith
    omega
  rw [h2' _ hx, sr2lkrta_sc_c0 (c0 := fun x => μ (hv 10 + x)) (x := s * hv 8 + a) (hz _ hx)]
  have ha' : a < nP := h8 ▸ ha
  have := sr2lkrta_sc_inv π (s := s) ha'
  rw [h8]; exact this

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
# Shared-rows 2.8532298: kind RAM library, the name decoder table JOFA (`ModSr2LayKindRamLibTupsAdRj`)

Prefix `sr2lkrta`. Round `i < PJ[nT]` of the JOFA fill (`sr2lkrtaJofaE`, target `JOFA = hv 25`):
`τ` = binary search of `i` in PJ (`hv 18`), `j = i − PJ[τ]`, `nm = j / SL`, `s = j % SL`
(`SL = hv 9`), then the label rule of tuple `τ` with `x = nm`, `y = s` on
`sr2lkrtaJofE = (a < nP ? INV[s·nP + a] − 1 : 0)`, `a = g.aNum λ₁ λ₂ z nm`. The value
`sr2lkrtaJofV = InvM π numJ s a − 1` is `(lab.jOf τ j).val` of `sr2lvlLab` (`sr2lkrta_jOf_eq`).
**`sr2lkrta_jofa_meets`**: `JOFA[PJ[τ] + j] = sr2lkrtaJofV g π numJ SL tr τ j`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The label body of the name decoder (tuple env, `x = nm`, `y = s`). -/
def sr2lkrtaJofE : Sr2lnkrexE :=
  lett sr2lkrtaANumE (lt (v 18) (v 11)
    (sub (ld (add (v 13) (add (mul (v 16) (v 11)) (v 18)))) (c 1)) (c 0))

/-- The JOFA fill body. -/
def sr2lkrtaJofaE : Sr2lnkrexE :=
  lett (sr2lake3BsE 31 21 17 2) (lett (sub (v 2) (ld (add (v 21) (v 31))))
    (lett (sr2lnkrexmLdiv 33 (v 32) (v 12)) (lett (sub (v 32) (mul (v 33) (v 12)))
      (sr2lkrtaTupE 35 31 33 34 sr2lkrtaJofE))))

/-- The name decoder value. -/
def sr2lkrtaJofV (g : Sr2lvgPar) {numJ nP : ℕ} (π : Fin numJ → Fin nP) (SL : ℕ)
    (tr : ℕ → ℕ × ℕ × ℕ) (τ j : ℕ) : ℕ :=
  sr2lake3InvM π numJ (j % SL) (g.aNum (tr τ).1 (tr τ).2.1 (tr τ).2.2 (j / SL)) - 1

theorem sr2lkrta_invM_big {numJ nP : ℕ} (π : Fin numJ → Fin nP) {m s a : ℕ} (ha : nP ≤ a) :
    sr2lake3InvM π m s a = 0 := by
  unfold sr2lake3InvM
  rw [List.find?_eq_none.2 fun j _ => ?_]
  · rfl
  unfold sr2lake3Q
  split_ifs with h
  · have := (π ⟨j, h⟩).isLt
    simp only [decide_eq_true_eq, not_and]
    intro h'; omega
  · simp

/-- The name decoder of `sr2lvlLab`. -/
theorem sr2lkrta_jOf_eq (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ) {numR numJ nP : ℕ}
    (π : Fin numJ → Fin nP) (v₀ : Fin numR) (j₀ : Fin numJ) (hj₀ : j₀.val = 0) (τ j : ℕ) :
    ((sr2lvlLab g sigOf π v₀ j₀).jOf τ j).val =
      sr2lkrtaJofV g π (sr2lvgSL numJ nP) (sr2lvlTrip g) τ j := by
  have h0 : 0 < numJ := lt_of_le_of_lt (Nat.zero_le _) (hj₀ ▸ j₀.isLt)
  have e : j₀ = ⟨0, h0⟩ := Fin.ext hj₀
  subst e
  unfold sr2lvlLab sr2lkrtaJofV
  exact sr2lake3_jOf_inv π _ _ h0

theorem sr2lkrta_jofaT_le {nT B : ℕ} (h : nT < 2 ^ B) {x y : ℕ} (hx : x < 2 ^ B)
    (hy : y < 2 ^ B) :
    sr2lake3BsT nT + (15 + (15 + 15 + 20 + 15) + 27 + (15 + 15 + sr2lnkrexmLdT x y +
      (15 + (15 + 15 + 20) + 27 + (sr2lkrtaET B + 400 + 18 * 100 + 3 * 165) + 15) + 15) + 15) +
      15 ≤ sr2lkrtaUT B := by
  have h1 := sr2lkrta_bsT_le h
  have h2 := le_trans (sr2lkrta_et_le B) (Nat.sub_le _ _)
  have h3 := sr2lkrta_ldT_le hx hy
  linarith

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- The label body of the name decoder. -/
theorem sr2lkrta_jofE {g : Sr2lvgPar} {numJ nP : ℕ} (π : Fin numJ → Fin nP)
    {l₁ l₂ A1F A2F A1O A2O numR SL INV z nm s PB' B : ℕ}
    (H : Sr2lkrtaH W S PB D ν g l₁ l₂ A1F A2F A1O A2O B) (hz : z < 2 ^ B) (hX : nm < 2 ^ B)
    (hl₁ : l₁ < 2 ^ g.nK) (hs : s < SL) (hSL : SL < 2 ^ B) (hPB : nP < 2 ^ B)
    (hJB : numJ < 2 ^ B)
    (hinv : ∀ s < SL, ∀ a < nP, ν (INV + (s * nP + a)) = (sr2lake3InvM π numJ s a : ℤ) ∧
      INV + (s * nP + a) < S ∧ (INV + (s * nP + a) < PB ∨ PB + D ≤ INV + (s * nP + a)))
    (hIS : INV ≤ S) :
    Sr2lnkrexG W S PB D ν sr2lkrtaJofE
      (sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z nm s PB')
      (sr2lake3InvM π numJ s (g.aNum l₁ l₂ z nm) - 1) (sr2lkrtaET B + 400) := by
  have aN := sr2lkrta_aNumE (numR := numR) (nP := nP) (SL := SL) (INV := INV) (y := s)
    (PB' := PB') H hz hX hl₁
  set a := g.aNum l₁ l₂ z nm with ha
  have hSW := H.sw
  have hW0 := H.w
  have hp8 : 2 ^ (2 * B + 8) = 2 ^ B * 2 ^ B * 256 := sr2lkrta_pow8 B
  have hWn : ∀ m : ℕ, m ≤ 2 ^ (2 * B + 8) → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW0
  have hB0 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have hle : ∀ m : ℕ, m ≤ S → (m : ℤ) ≤ W := fun m hm => le_trans (by exact_mod_cast hm) hSW
  have ha0 : (a : ℤ) ≤ W := aN.le
  set Ev := sr2lkrtaEnv g l₁ A1F A2F A1O A2O numR nP SL INV z nm s PB' ++ [a] with hEv
  have hl : Ev.length = 19 := by simp [hEv, sr2lkrtaEnv]
  have v18 : Sr2lnkrexG W S PB D ν (Sr2lnkrexE.v 18) Ev a 15 := vat (by omega) rfl ha0
  have v11 : Sr2lnkrexG W S PB D ν (Sr2lnkrexE.v 11) Ev nP 15 :=
    vat (by omega) rfl (hWn _ (by rw [hp8]; nlinarith))
  have br : a < nP → Sr2lnkrexG W S PB D ν
      (Sr2lnkrexE.sub (Sr2lnkrexE.ld (Sr2lnkrexE.add (Sr2lnkrexE.v 13) (Sr2lnkrexE.add
        (Sr2lnkrexE.mul (Sr2lnkrexE.v 16) (Sr2lnkrexE.v 11)) (Sr2lnkrexE.v 18))))
        (Sr2lnkrexE.c 1)) Ev
      (sr2lake3InvM π numJ s a - 1) 200 := by
    intro haP
    obtain ⟨q1, q2, q3⟩ := hinv s hs a haP
    have hsn : s * nP + a ≤ 2 ^ (2 * B + 8) := by rw [hp8]; nlinarith
    have mu := mul (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := Ev) (k := 16)
      (y := s) (by omega) rfl (hWn _ (by rw [hp8]; nlinarith))) v11 (hWn _ (by rw [hp8]; nlinarith))
    have ad := add (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := Ev) (k := 13)
      (y := INV) (by omega) rfl (hle _ hIS)) (add mu v18 (hWn _ hsn)) (hle _ q2.le)
    have hIv : sr2lake3InvM π numJ s a ≤ numJ := by
      unfold sr2lake3InvM
      cases h : (List.range numJ).find? (sr2lake3Q π s a) with
      | none => simp
      | some j =>
        have := List.mem_of_find?_eq_some h
        simp only [List.mem_range] at this
        simp; omega
    exact (sub (ldv ad q2 q3 q1 (hWn _ (by rw [hp8]; nlinarith)))
      (c (hWn 1 (by rw [hp8]; nlinarith)))).mono (by norm_num)
  have top := Sr2lnkrexG.lt v18 v11 br (fun _ => c (n := 0) (hWn 0 (by omega)))
  have hval : (if a < nP then sr2lake3InvM π numJ s a - 1 else 0) =
      sr2lake3InvM π numJ s a - 1 := by
    split_ifs with h
    · rfl
    · rw [sr2lkrta_invM_big π (by omega)]
  rw [hval] at top
  exact (lett aN top).mono (by norm_num)

set_option maxHeartbeats 8000000 in
/-- **The JOFA round.** -/
theorem sr2lkrta_jofa {g : Sr2lvgPar} {numJ nP : ℕ} (π : Fin numJ → Fin nP) {H i B nT : ℕ}
    {hv : ℕ → ℕ} {tr : ℕ → ℕ × ℕ × ℕ} {y : ℕ → ℕ} (hOK : g.OK)
    (hgv : hv 2 = g.NF ∧ hv 3 = g.NO ∧ hv 4 = g.nK ∧ hv 5 = g.FF ∧ hv 6 = g.FO)
    (hT : Sr2lkrtaTabs S PB D ν g (hv 0) (hv 1))
    (hLT : ∀ τ < nT, ∀ f < 3, ν (hv 11 + 3 * τ + f) = ((sr2lkrtaTw (tr τ)).getD f 0 : ℤ) ∧
      hv 11 + 3 * τ + f < S ∧ (hv 11 + 3 * τ + f < PB ∨ PB + D ≤ hv 11 + 3 * τ + f))
    (htr : ∀ τ < nT, (tr τ).1 < 2 ^ g.nK ∧ (tr τ).2.1 < 2 ^ g.nK ∧ (tr τ).2.2 < 2 ^ B)
    (hpj : ∀ c ≤ nT, ν (hv 18 + c) = (sr2lake3Off y c : ℤ) ∧ hv 18 + c < S ∧
      (hv 18 + c < PB ∨ PB + D ≤ hv 18 + c))
    (hinv : ∀ s < hv 9, ∀ a < nP, ν (hv 10 + (s * nP + a)) = (sr2lake3InvM π numJ s a : ℤ) ∧
      hv 10 + (s * nP + a) < S ∧ (hv 10 + (s * nP + a) < PB ∨ PB + D ≤ hv 10 + (s * nP + a)))
    (h8 : hv 8 = nP) (h14 : hv 14 = nT) (h9 : 0 < hv 9) (hi : i < sr2lake3Off y nT)
    (hnB : sr2lake3Off y nT < 2 ^ B) (hTB : nT < 2 ^ B) (hJB : numJ < 2 ^ B)
    (hsm : hv 7 < 2 ^ B ∧ nP < 2 ^ B ∧ hv 9 < 2 ^ B)
    (hbig : hv 0 ≤ S ∧ hv 1 ≤ S ∧ hv 10 ≤ S ∧ PB ≤ S ∧ 3 ≤ S ∧ hv 18 ≤ S)
    (hB : g.nK + g.NF + g.NO < B) (hW : ((2 ^ (2 * B + 8) + S : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lkrtaJofaE (sr2lkrtaE0 H PB i hv)
      (sr2lkrtaJofV g π (hv 9) tr (sr2lkrtaFg y nT i) (i - sr2lake3Off y (sr2lkrtaFg y nT i)))
      (sr2lkrtaUT B) := by
  have hp8 : 2 ^ (2 * B + 8) = 2 ^ B * 2 ^ B * 256 := sr2lkrta_pow8 B
  have hW0 : ((2 ^ (2 * B + 8) : ℕ) : ℤ) ≤ W := le_trans (by push_cast; linarith) hW
  have hSW : (S : ℤ) ≤ W := le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hW
  have hWn : ∀ m : ℕ, m ≤ 2 ^ (2 * B + 8) → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW0
  have hB0 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have hB1 : 2 ^ B ≤ 2 ^ (2 * B + 8) := by rw [hp8]; nlinarith
  have hWB : ∀ m : ℕ, m ≤ 2 ^ B → (m : ℤ) ≤ W := fun m hm => hWn m (le_trans hm hB1)
  have hle : ∀ m : ℕ, m ≤ S → (m : ℤ) ≤ W := fun m hm => le_trans (by exact_mod_cast hm) hSW
  obtain ⟨s7, s8, s9⟩ := hsm
  obtain ⟨b0, b1, b10, bP, b3, b18⟩ := hbig
  set E0 := sr2lkrtaE0 H PB i hv with hE0
  have hl0 : E0.length = 31 := sr2lkrta_e0_len H PB i hv
  have g2 : E0.getD 2 0 = i := by
    have := (sr2lkrta_e0_getD01 H PB i hv []).2.2; rwa [List.append_nil] at this
  have A : ∀ (xs : List ℕ) (k : ℕ), (E0 ++ xs).getD (31 + k) 0 = xs.getD k 0 :=
    sr2lkrta_e0_app H PB i hv
  have G : ∀ (xs : List ℕ) (s : ℕ), s < 28 → (E0 ++ xs).getD (3 + s) 0 = hv s := fun xs s hs =>
    sr2lkrta_e0_getD H PB i hv xs hs
  have G0 : ∀ s, s < 28 → E0.getD (3 + s) 0 = hv s := fun s hs => by
    have := G [] s hs; rwa [List.append_nil] at this
  -- τ = binary search
  have hmono := sr2lake3_off_mono y
  have hoffle : ∀ c ≤ nT, sr2lake3Off y c ≤ sr2lake3Off y nT := fun c hc => hmono hc
  have BS := bs (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E0)
    (ℓ := 31) (kA := 21) (km := 17) (kg := 2) (A := hv 18) (m := nT) (g := i)
    (sr2lake3Off y) hl0 (by omega) (by omega) (by omega)
    (G0 18 (by omega)) (by rw [G0 14 (by omega), h14]) g2
    (fun c hc => by
      obtain ⟨a, b, d⟩ := hpj c hc
      exact ⟨a, b, d, hWB _ (by have := hoffle c hc; omega)⟩) hSW
    (hWn _ (by rw [hp8]; nlinarith))
  rw [sr2lake3_bs_eq _ hmono (by simp [sr2lake3Off]) Nat.lt_log2_self] at BS
  obtain ⟨hτT, hτ1, hτ2⟩ := sr2lkrta_fg_spec y hi
  set τ := sr2lkrtaFg y nT i with hτdef
  have hpe : Nat.findGreatest (fun c => sr2lake3Off y c ≤ i) nT = τ := rfl
  rw [hpe] at BS
  -- j = i − PJ[τ]
  obtain ⟨q1, q2, q3⟩ := hpj τ hτT.le
  have ad := add (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E0 ++ [τ]) (k := 21)
      (y := hv 18) (by simp [hl0]) (G _ 18 (by omega)) (hle _ b18))
    (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E0 ++ [τ]) (k := 31) (y := τ)
      (by simp [hl0]) (by rw [show 31 = 31 + 0 by rfl, A]; rfl) (hWB _ (by omega)))
    (hle _ q2.le)
  have ldp := ldv ad q2 q3 q1 (hWB _ (by omega))
  have sj := sub (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E0 ++ [τ]) (k := 2)
    (by simp [hl0]) (by rw [sr2lnkrexm_getD_left _ (by omega), g2]) (hWB _ (by omega))) ldp
  set j := i - sr2lake3Off y τ with hj
  have hjB : j < 2 ^ B := by omega
  -- nm = j / SL, s = j % SL
  set E2 := E0 ++ [τ, j] with hE2
  have hl2 : E2.length = 33 := by simp [hE2, hl0]
  have vj : ∀ xs : List ℕ, Sr2lnkrexG W S PB D ν (Sr2lnkrexE.v 32) (E2 ++ xs) j 15 := fun xs =>
    vat (by rw [List.length_append, hl2]; omega)
      (by rw [hE2, List.append_assoc, show 32 = 31 + 1 by rfl, A]; rfl) (hWB _ hjB.le)
  have v12 : ∀ xs : List ℕ, Sr2lnkrexG W S PB D ν (Sr2lnkrexE.v 12) (E2 ++ xs) (hv 9) 15 :=
    fun xs => vat (by rw [List.length_append, hl2]; omega)
      (by rw [hE2, List.append_assoc, G _ 9 (by omega)]) (hWB _ s9.le)
  have vj0 : Sr2lnkrexG W S PB D ν (Sr2lnkrexE.v 32) E2 j 15 := by
    have := vj []; rwa [List.append_nil] at this
  have ND := ldiv (ℓ := 33) hl2 vj0 (v12 [j]) h9 (hWn _ (by rw [hp8]; nlinarith))
  set nm := j / hv 9 with hnm
  have hnmj : nm ≤ j := Nat.div_le_self _ _
  have hmd : nm * hv 9 ≤ j := Nat.div_mul_le_self j (hv 9)
  have vn : Sr2lnkrexG W S PB D ν (Sr2lnkrexE.v 33) (E2 ++ [nm]) nm 15 :=
    vat (by simp [hl2]) (by rw [show 33 = E2.length + 0 by omega, sr2lnkrexm_getD_app]; rfl)
      (hWB _ (by omega))
  have ss := sub (vj [nm]) (mul vn (v12 [nm]) (hWB _ (by omega)))
  have hse : j - nm * hv 9 = j % hv 9 := by rw [Nat.mod_eq_sub_mul_div, Nat.mul_comm]
  rw [hse] at ss
  set s := j % hv 9 with hs
  have hs9 : s < hv 9 := Nat.mod_lt _ h9
  -- the tuple rule
  obtain ⟨t1, t2, t3⟩ := htr τ hτT
  have e4 : E2 ++ [nm] ++ [s] = E0 ++ [τ, j, nm, s] := by simp [hE2]
  have eτ : (E0 ++ [τ, j, nm, s]).getD 31 0 = τ := by rw [show 31 = 31 + 0 by rfl, A]; rfl
  have enm : (E0 ++ [τ, j, nm, s]).getD 33 0 = nm := by rw [show 33 = 31 + 2 by rfl, A]; rfl
  have es : (E0 ++ [τ, j, nm, s]).getD 34 0 = s := by rw [show 34 = 31 + 3 by rfl, A]; rfl
  have TU := sr2lkrta_tupR (xs := [τ, j, nm, s]) (kτ := 31) (kx := 33) (ky := 34) (B := B)
    (e := sr2lkrtaJofE) (val := sr2lkrtaJofV g π (hv 9) tr τ j) (tb := sr2lkrtaET B + 400)
    hOK hgv hT hLT ⟨t1, t2, t3⟩ hτT (by simp) eτ enm es ⟨s7, by omega, s9, by omega, by omega⟩
    ⟨b0, b1, b10, bP, b3⟩ hB hW (fun H' => by
      rw [h8]
      have := sr2lkrta_jofE π (numR := hv 7) (SL := hv 9) (INV := hv 10) (z := (tr τ).2.2)
        (nm := nm) (s := s) (PB' := PB) H' t3 (by omega) t1 hs9 s9 s8 hJB hinv b10
      unfold sr2lkrtaJofV; exact this)
  rw [← e4] at TU
  have L := lett BS (lett sj (lett ND (lett ss TU)))
  refine L.mono ?_
  exact sr2lkrta_jofaT_le hTB hjB s9

end Sr2lnkrexG

open Light

set_option maxHeartbeats 2000000 in
/-- **The JOFA fill** (`JOFA = hv 25`, `PJ[nT]` words): `JOFA[PJ[τ] + j] = sr2lkrtaJofV g π SL tr
τ j` for `τ < nT`, `j < y τ`, where PJ (`hv 18`) holds `sr2lake3Off y c` and INV (`hv 10`) the
table of `sr2lkrta_inv_meets`. -/
theorem sr2lkrta_jofa_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaJofaE)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {g : Sr2lvgPar} {H PB D B nT numJ nP : ℕ}
    (π : Fin numJ → Fin nP) {hv : ℕ → ℕ} {tr : ℕ → ℕ × ℕ × ℕ} {y : ℕ → ℕ} (hOK : g.OK)
    (hL : Sr2lkrtaLay μ g H PB (hv 25) (hv 25 + sr2lake3Off y nT) hv nT tr)
    (hw : ∀ s < 28, (hv s : ℤ) ≤ lim.word) (htrz : ∀ τ < nT, (tr τ).2.2 < 2 ^ B)
    (hpj : ∀ c ≤ nT, μ (hv 18 + c) = (sr2lake3Off y c : ℤ) ∧ hv 18 + c < PB ∧
      (hv 18 + c < hv 25 ∨ hv 25 + sr2lake3Off y nT ≤ hv 18 + c))
    (hinv : ∀ s < hv 9, ∀ a < nP, μ (hv 10 + (s * nP + a)) = (sr2lake3InvM π numJ s a : ℤ) ∧
      hv 10 + (s * nP + a) < PB ∧
      (hv 10 + (s * nP + a) < hv 25 ∨ hv 25 + sr2lake3Off y nT ≤ hv 10 + (s * nP + a)))
    (h8 : hv 8 = nP) (h14 : hv 14 = nT) (h9 : 0 < hv 9)
    (hAP : hv 25 + sr2lake3Off y nT ≤ PB)
    (hD : 3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaJofaE) ≤ D)
    (hsp : PB + D ≤ lim.space) (hd : d + 1 < lim.depth)
    (hsm : hv 7 < 2 ^ B ∧ nP < 2 ^ B ∧ hv 9 < 2 ^ B)
    (hbig : hv 0 ≤ lim.space ∧ hv 1 ≤ lim.space ∧ hv 10 ≤ lim.space ∧ 3 ≤ lim.space)
    (hnB : sr2lake3Off y nT < 2 ^ B) (hTB : nT < 2 ^ B) (hJB : numJ < 2 ^ B)
    (hB : g.nK + g.NF + g.NO < B)
    (hW : ((2 ^ (2 * B + 8) + lim.space : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(hv 25 : ℤ), ((sr2lake3Off y nT : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lake3FillT (sr2lake3Off y nT) (sr2lkrtaUT B + 80 * 28 + 40)) fun r μ' => r = 0 ∧
        (∀ τ < nT, ∀ j < y τ, μ' (hv 25 + sr2lake3Off y τ + j) =
          (sr2lkrtaJofV g π (hv 9) tr τ j : ℤ)) ∧
        ∀ z < PB, (z < hv 25 ∨ hv 25 + sr2lake3Off y nT ≤ z) → μ' z = μ z := by
  have hsw : (lim.space : ℤ) ≤ lim.word := le_trans (by push_cast; linarith [(by positivity : (0 : ℤ) < 2 ^ (2 * B + 8))]) hW
  have M := sr2lkrtaFillH_meets hp hq hdiv hpow hlog hv
    (fun i => sr2lkrtaJofV g π (hv 9) tr (sr2lkrtaFg y nT i) (i - sr2lake3Off y (sr2lkrtaFg y nT i)))
    hAP hD hsp hsw hd (fun s hs => by
      obtain ⟨a, b, c'⟩ := hL.hd s hs; exact ⟨a, b, c', hw s hs⟩)
    (t := sr2lkrtaUT B) fun i hi μc h1 h2 => by
      have hag : ∀ z < PB, (z < hv 25 ∨ hv 25 + sr2lake3Off y nT ≤ z) → μc z = μ z :=
        fun z hz hz' => h2 z hz (by omega)
      obtain ⟨V1, V2⟩ := hL.view (S := lim.space) (D := D) (by omega) hag
        [(H : ℤ), (PB : ℤ), (i : ℤ)]
      obtain ⟨b0, b1, b10, b3⟩ := hbig
      refine Sr2lnkrexG.sr2lkrta_jofa π hOK hL.gv V1 V2
        (fun τ hτ => ⟨(hL.trb τ hτ).1, (hL.trb τ hτ).2, htrz τ hτ⟩) (fun c hc => ?_)
        (fun s hs a ha => ?_) h8 h14 h9 hi hnB hTB hJB hsm
        ⟨b0, b1, b10, by omega, b3, by have := (hpj 0 (Nat.zero_le _)).2.1; omega⟩ hB hW
      · obtain ⟨a, b, c'⟩ := hpj c hc
        exact ⟨by rw [sr2lake3_edIn_lt b, hag _ b c', a], by omega, Or.inl b⟩
      · obtain ⟨a', b, c'⟩ := hinv s hs a ha
        exact ⟨by rw [sr2lake3_edIn_lt b, hag _ b c', a'], by omega, Or.inl b⟩
  refine M.mono le_rfl fun r μ' ⟨h1, h2, h3⟩ => ⟨h1, fun τ hτ j hj => ?_, h3⟩
  have hlt : sr2lake3Off y τ + j < sr2lake3Off y nT := by
    have : sr2lake3Off y (τ + 1) = sr2lake3Off y τ + y τ := by
      unfold sr2lake3Off; rw [sum_range_succ]
    have := sr2lake3_off_mono y (show τ + 1 ≤ nT by omega)
    omega
  have := h2 (sr2lake3Off y τ + j) hlt
  rw [sr2lkrta_fg_at y hτ hj, Nat.add_sub_cancel_left, ← Nat.add_assoc] at this
  exact this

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
# S1a-H: generic grid procedures for the tiled histogram (`ModSr2StepNodeHistGrid`)

Two generic procedures on arrays of `Q`-word cells:
* `sr2nhgCopyBody`: grid copy `dst[(a·n2 + b)·Q + e] := src[(a·SA + b)·Q + e]` for `a < n1`,
  `b < n2`, `e < Q` (row `a` is `n2·Q` contiguous words on both sides);
* `sr2nhgFoldBody`: fold-accumulate of a linear product `Z` (cells of `2Q − 1` words, cell
  `(b·nAC + a)`) into `dst[(a·SD + b)·Q + δ] += Z[δ] + Z[δ + Q]`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Grid copy -/

/-- Grid copy. Args `[src, SA, dst, n1, n2, Q]`. -/
def sr2nhgCopyBody : Stmt :=
  Stmt.for 6 (v 3)
    (Stmt.for 7 (v 4 *' v 5)
      (.store (v 2 +' v 6 *' v 4 *' v 5 +' v 7) (M (v 0 +' v 6 *' v 1 *' v 5 +' v 7)))) ;;
  .set 0 (k 0)

def sr2nhgCopySteps (n1 n2 Q : ℕ) : ℕ := 30 * (n1 * (n2 * Q)) + 20 * n1 + 10

/-- The value written at offset `o` of the destination. -/
def sr2nhgCopyF (μ : ℕ → ℤ) (src SA n2 Q : ℕ) (o : ℕ) : ℤ :=
  μ (src + o / (n2 * Q) * SA * Q + o % (n2 * Q))

theorem sr2nhgCopyF_eq (μ : ℕ → ℤ) {src SA n2 Q a t : ℕ} (ht : t < n2 * Q) :
    sr2nhgCopyF μ src SA n2 Q (a * (n2 * Q) + t) = μ (src + a * SA * Q + t) := by
  unfold sr2nhgCopyF
  have h1 : (a * (n2 * Q) + t) / (n2 * Q) = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht, zero_add]
  have h2 : (a * (n2 * Q) + t) % (n2 * Q) = t := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  rw [h1, h2]

/-- Reading the copy at grid coordinates. -/
theorem sr2nhgCopy_at (μ : ℕ → ℤ) {src SA dst n1 n2 Q a b e : ℕ} (ha : a < n1) (hb : b < n2)
    (he : e < Q) :
    wrote μ dst (sr2nhgCopyF μ src SA n2 Q) (n1 * (n2 * Q)) (dst + ((a * n2 + b) * Q + e)) =
      μ (src + ((a * SA + b) * Q + e)) := by
  have hbe : b * Q + e < n2 * Q := by nlinarith
  have hlt : (a * n2 + b) * Q + e < n1 * (n2 * Q) := by
    have h1 : (a + 1) * (n2 * Q) ≤ n1 * (n2 * Q) := Nat.mul_le_mul_right _ ha
    have h2 : (a * n2 + b) * Q + e = a * (n2 * Q) + (b * Q + e) := by ring
    rw [Nat.add_mul, one_mul] at h1; rw [h2]; omega
  rw [wrote_done hlt]
  have : (a * n2 + b) * Q + e = a * (n2 * Q) + (b * Q + e) := by ring
  rw [this, sr2nhgCopyF_eq μ hbe]
  congr 1; ring

theorem sr2nhgCopy_meets {lim : Limits} {P : Program} {p d : ℕ} {src SA dst n1 n2 Q : ℕ}
    {μ : ℕ → ℤ} (hp : P[p]? = some sr2nhgCopyBody) (hn2 : n2 ≤ SA)
    (hsS : src + ((n1 - 1) * SA + n2) * Q ≤ lim.space) (hsD : dst + n1 * (n2 * Q) ≤ lim.space)
    (hap : src + ((n1 - 1) * SA + n2) * Q ≤ dst ∨ dst + n1 * (n2 * Q) ≤ src)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hn1w : (n1 : ℤ) ≤ lim.word) :
    Meets lim P p d [(src : ℤ), (SA : ℤ), (dst : ℤ), (n1 : ℤ), (n2 : ℤ), (Q : ℤ)] μ
      (sr2nhgCopySteps n1 n2 Q)
      (fun r μ' => r = 0 ∧ μ' = wrote μ dst (sr2nhgCopyF μ src SA n2 Q) (n1 * (n2 * Q))) := by
  refine Meets.of_body hp ?_
  unfold sr2nhgCopyBody sr2nhgCopySteps
  set f := sr2nhgCopyF μ src SA n2 Q with hf
  refine sr_next (n1 * (3 + (30 * (n2 * Q) + 8) + 7) + 3 + 5)
    (Q1 := fun σ => σ.mem = wrote μ dst f (n1 * (n2 * Q))) ?_ (by ring_nf; omega) ?_
  · refine Ends.forScratch [7] (fun a μ' => a ≤ n1 ∧ μ' = wrote μ dst f (a * (n2 * Q)))
      n1 (30 * (n2 * Q) + 8) ⟨Nat.zero_le _, by simp [wrote_zero]⟩ ?_ ?_ ?_ (by simp)
      (by simp) hn1w (by light_time)
    · intro a loc' μ' ha ⟨_, hμ⟩
      subst hμ
      have hrow : a * (n2 * Q) + n2 * Q ≤ n1 * (n2 * Q) := by
        have h1 : (a + 1) * (n2 * Q) ≤ n1 * (n2 * Q) := Nat.mul_le_mul_right _ ha
        rw [Nat.add_mul, one_mul] at h1; omega
      have hnQw : ((n2 * Q : ℕ) : ℤ) ≤ lim.word := by
        have : (((n2 * Q : ℕ)) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : n2 * Q ≤ lim.space)
        omega
      refine Ends.forFrame (fun t μ'' => t ≤ n2 * Q ∧ μ'' = wrote μ dst f (a * (n2 * Q) + t))
        (n2 * Q) ⟨Nat.zero_le _, by simp⟩ ?_ ?_ ?_ (by exact_mod_cast hnQw) (by light_time)
      · intro t μ'' ht ⟨_, hμ''⟩
        subst hμ''
        have hQ : 1 ≤ Q := by
          rcases Nat.eq_zero_or_pos Q with h | h
          · subst h; simp at ht
          · exact h
        have hSAQ : a * SA * Q + t < ((n1 - 1) * SA + n2) * Q := by
          have h1 : a * SA ≤ (n1 - 1) * SA := Nat.mul_le_mul_right _ (by omega)
          have h1' : a * SA * Q ≤ (n1 - 1) * SA * Q := Nat.mul_le_mul_right _ h1
          have h2 : ((n1 - 1) * SA + n2) * Q = (n1 - 1) * SA * Q + n2 * Q := by ring
          rw [h2]; omega
        have hm1 : a * n2 ≤ a * n2 * Q := Nat.le_mul_of_pos_right _ hQ
        have hm2 : a * SA ≤ a * SA * Q := Nat.le_mul_of_pos_right _ hQ
        have hm3 : a * n2 * Q = a * (n2 * Q) := by ring
        have hsrc : wrote μ dst f (a * (n2 * Q) + t) (src + a * SA * Q + t) =
            μ (src + a * SA * Q + t) := wrote_rest (by unfold Outside; omega)
        have hfv : f (a * (n2 * Q) + t) = μ (src + a * SA * Q + t) := sr2nhgCopyF_eq μ ht
        have k1 : dst + a * n2 * Q + t < lim.space := by omega
        have k2 : src + a * SA * Q + t < lim.space := by omega
        have g1 : (dst : ℤ) + (a : ℤ) * n2 * Q + t < lim.space := by exact_mod_cast k1
        have g2 : (src : ℤ) + (a : ℤ) * SA * Q + t < lim.space := by exact_mod_cast k2
        have g3 : (a : ℤ) * n2 ≤ (a : ℤ) * n2 * Q := by exact_mod_cast hm1
        have g4 : (a : ℤ) * SA ≤ (a : ℤ) * SA * Q := by exact_mod_cast hm2
        have g5 : (0 : ℤ) ≤ (a : ℤ) * n2 := by positivity
        have g6 : (0 : ℤ) ≤ (a : ℤ) * SA := by positivity
        have hadr : dst + a * n2 * Q + t = dst + (a * (n2 * Q) + t) := by ring
        have e1 : ((src : ℤ) + (a : ℤ) * SA * Q + t).toNat = src + a * SA * Q + t := by
          rw [show ((src : ℤ) + (a : ℤ) * SA * Q + t) = ((src + a * SA * Q + t : ℕ) : ℤ) by
            push_cast; ring]
          exact Int.toNat_natCast _
        refine Ends.storeTo (dst + a * n2 * Q + t) (μ (src + a * SA * Q + t)) ⟨rfl, ?_⟩
          (by light_side [e1, hsrc, hfv]) (by light_time)
        rw [← hfv, hadr]; exact ⟨by omega, wrote_succ⟩
      · intro μ'' ⟨_, hμ''⟩
        refine ⟨by omega, ?_⟩
        rw [hμ'', Nat.add_mul, one_mul]
      · intro t μ'' _ _
        have g7 : (n2 : ℤ) * Q ≤ lim.word := by exact_mod_cast hnQw
        light_side
    · intro loc' μ' ⟨_, hμ⟩
      exact hμ
    · intro a loc' μ' _ _; light_side
  · rintro ⟨loc', μ'⟩ hμ
    exact Ends.setLast ⟨rfl, hμ⟩ (by light_side) (by light_time)

/-! ## 2. Fold-accumulate: memory description -/

/-- The folded value of the linear product cell `(b·nAC + a)` at residue `δ` (memory `μ`). -/
def sr2nhgFoldV (μ : ℕ → ℤ) (Z nAC Q a b δ : ℕ) : ℤ :=
  μ (Z + (b * nAC + a) * (2 * Q - 1) + δ) +
    if δ + Q < 2 * Q - 1 then μ (Z + (b * nAC + a) * (2 * Q - 1) + δ + Q) else 0

/-- The memory after the first `k` fold-accumulations (in the order `(a·n2 + b)·Q + δ`), decoded
from the address: `x = dst + (a·SD + b)·Q + δ`. -/
def sr2nhgAcc (μ : ℕ → ℤ) (Z nAC dst SD n2 Q k : ℕ) : ℕ → ℤ := fun x =>
  if dst ≤ x ∧ (x - dst) / Q % SD < n2 ∧
      ((x - dst) / Q / SD * n2 + (x - dst) / Q % SD) * Q + (x - dst) % Q < k then
    μ x + sr2nhgFoldV μ Z nAC Q ((x - dst) / Q / SD) ((x - dst) / Q % SD) ((x - dst) % Q)
  else μ x

theorem sr2nhg_decode {SD Q a b δ : ℕ} (hb : b < SD) (hδ : δ < Q) :
    ((a * SD + b) * Q + δ) / Q / SD = a ∧ ((a * SD + b) * Q + δ) / Q % SD = b ∧
      ((a * SD + b) * Q + δ) % Q = δ := by
  have h1 : ((a * SD + b) * Q + δ) / Q = a * SD + b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hδ, zero_add]
  have h2 : ((a * SD + b) * Q + δ) % Q = δ := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hδ]
  refine ⟨?_, ?_, h2⟩ <;> rw [h1]
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-- Every address `x ≥ dst` is a grid address (`Q, SD ≥ 1`). -/
theorem sr2nhg_encode {dst SD Q x : ℕ} (hSD : 0 < SD) (hQ : 0 < Q) (hx : dst ≤ x) :
    x = dst + ((x - dst) / Q / SD * SD + (x - dst) / Q % SD) * Q + (x - dst) % Q ∧
      (x - dst) / Q % SD < SD ∧ (x - dst) % Q < Q := by
  refine ⟨?_, Nat.mod_lt _ hSD, Nat.mod_lt _ hQ⟩
  have h1 := Nat.div_add_mod ((x - dst) / Q) SD
  have h2 := Nat.div_add_mod (x - dst) Q
  have h3 : (x - dst) / Q / SD * SD + (x - dst) / Q % SD = (x - dst) / Q := by
    rw [Nat.mul_comm] at h1; omega
  rw [h3]
  have : (x - dst) / Q * Q + (x - dst) % Q = x - dst := by rw [Nat.mul_comm] at h2; omega
  omega

theorem sr2nhgAcc_at (μ : ℕ → ℤ) {Z nAC dst SD n2 Q k a b δ : ℕ} (hb : b < SD) (hδ : δ < Q) :
    sr2nhgAcc μ Z nAC dst SD n2 Q k (dst + ((a * SD + b) * Q + δ)) =
      μ (dst + ((a * SD + b) * Q + δ)) +
        if b < n2 ∧ (a * n2 + b) * Q + δ < k then sr2nhgFoldV μ Z nAC Q a b δ else 0 := by
  obtain ⟨d1, d2, d3⟩ := sr2nhg_decode (a := a) hb hδ
  unfold sr2nhgAcc
  simp only [Nat.add_sub_cancel_left, d1, d2, d3]
  by_cases h : b < n2 ∧ (a * n2 + b) * Q + δ < k
  · rw [if_pos ⟨by omega, h⟩, if_pos h]
  · rw [if_neg (fun h' => h h'.2), if_neg h, add_zero]

theorem sr2nhgAcc_out (μ : ℕ → ℤ) {Z nAC dst SD n1 n2 Q k x : ℕ} (hSD : 0 < SD)
    (hk : k ≤ n1 * n2 * Q)
    (hx : x < dst ∨ dst + ((n1 - 1) * SD + n2) * Q ≤ x) :
    sr2nhgAcc μ Z nAC dst SD n2 Q k x = μ x := by
  unfold sr2nhgAcc
  rw [if_neg]
  rintro ⟨h1, h2, h3⟩
  rcases hx with hx | hx
  · omega
  · have hQ : 0 < Q := by
      rcases Nat.eq_zero_or_pos Q with h | h
      · subst h; simp at hk; omega
      · exact h
    rcases Nat.eq_zero_or_pos n1 with hn | hn
    · subst hn; simp at hk; omega
    obtain ⟨r, hr⟩ : ∃ r, r = (x - dst) / Q := ⟨_, rfl⟩
    rw [← hr] at h2 h3
    have e1 : (n1 - 1) * SD + n2 ≤ r := by
      rw [hr, Nat.le_div_iff_mul_le hQ]; omega
    have hrd := Nat.div_add_mod' r SD
    have hm := Nat.mod_lt r hSD
    by_cases hq : n1 ≤ r / SD
    · have e3 : n1 * n2 ≤ r / SD * n2 := Nat.mul_le_mul_right _ hq
      have e4 : n1 * n2 * Q ≤ (r / SD * n2 + r % SD) * Q := Nat.mul_le_mul_right _ (by omega)
      omega
    · by_cases hq2 : r / SD + 1 ≤ n1 - 1
      · have := Nat.mul_le_mul_right SD hq2
        rw [Nat.add_mul, one_mul] at this
        omega
      · have hq3 : r / SD = n1 - 1 := by omega
        rw [hq3] at hrd
        omega

theorem sr2nhgAcc_zero (μ : ℕ → ℤ) {Z nAC dst SD n2 Q : ℕ} :
    sr2nhgAcc μ Z nAC dst SD n2 Q 0 = μ := by
  funext x; unfold sr2nhgAcc; rw [if_neg (by omega)]

theorem sr2nhgAcc_succ (μ : ℕ → ℤ) {Z nAC dst SD n2 Q a b δ : ℕ} (hb : b < n2) (hSD : n2 ≤ SD)
    (hδ : δ < Q) :
    Function.update (sr2nhgAcc μ Z nAC dst SD n2 Q ((a * n2 + b) * Q + δ))
        (dst + ((a * SD + b) * Q + δ))
        (μ (dst + ((a * SD + b) * Q + δ)) + sr2nhgFoldV μ Z nAC Q a b δ) =
      sr2nhgAcc μ Z nAC dst SD n2 Q ((a * n2 + b) * Q + δ + 1) := by
  funext x
  by_cases hx : x = dst + ((a * SD + b) * Q + δ)
  · subst hx
    rw [Function.update_self, sr2nhgAcc_at μ (by omega) hδ, if_pos ⟨hb, by omega⟩]
  · rw [Function.update_of_ne hx]
    by_cases hd : dst ≤ x
    · obtain ⟨he, hb', hδ'⟩ := sr2nhg_encode (by omega : 0 < SD) (by omega : 0 < Q) hd
      set a' := (x - dst) / Q / SD
      set b' := (x - dst) / Q % SD
      set δ' := (x - dst) % Q
      rw [he, Nat.add_assoc, sr2nhgAcc_at μ hb' hδ',
        sr2nhgAcc_at μ hb' hδ']
      congr 1
      by_cases hc : b' < n2 ∧ (a' * n2 + b') * Q + δ' < (a * n2 + b) * Q + δ
      · rw [if_pos hc, if_pos ⟨hc.1, by omega⟩]
      · rw [if_neg hc, if_neg]
        rintro ⟨h1, h2⟩
        have heq : (a' * n2 + b') * Q + δ' = (a * n2 + b) * Q + δ := by
          by_contra hne; exact hc ⟨h1, by omega⟩
        have := sr2nhg_decode (SD := n2) (a := a') h1 hδ'
        have := sr2nhg_decode (SD := n2) (a := a) hb hδ
        have ha : a' = a := by
          have := (sr2nhg_decode (SD := n2) (a := a') h1 hδ').1
          rw [heq, (sr2nhg_decode (SD := n2) (a := a) hb hδ).1] at this; exact this.symm
        have hbb : b' = b := by
          have := (sr2nhg_decode (SD := n2) (a := a') h1 hδ').2.1
          rw [heq, (sr2nhg_decode (SD := n2) (a := a) hb hδ).2.1] at this; exact this.symm
        have hdd : δ' = δ := by
          have := (sr2nhg_decode (SD := n2) (a := a') h1 hδ').2.2
          rw [heq, (sr2nhg_decode (SD := n2) (a := a) hb hδ).2.2] at this; exact this.symm
        apply hx; rw [he, ha, hbb, hdd]; ring
    · unfold sr2nhgAcc; rw [if_neg (fun h => hd h.1), if_neg (fun h => hd h.1)]


/-! ## 3. Fold-accumulate: the procedure -/

/-- Fold-accumulate. Args `[Z, nAC, dst, SD, n1, n2, Q]`; local `7 = 2Q − 1`, counters `8, 9, 10`
(`a, b, δ`), scratch `11`. -/
def sr2nhgFoldBody : Stmt :=
  .set 7 (k 2 *' v 6 -' k 1) ;;
  Stmt.for 8 (v 4)
    (Stmt.for 9 (v 5)
      (Stmt.for 10 (v 6)
        (.set 11 (M (v 0 +' (v 9 *' v 1 +' v 8) *' v 7 +' v 10)) ;;
         .ite (v 10 +' v 6 <' v 7)
           (.set 11 (v 11 +' M (v 0 +' (v 9 *' v 1 +' v 8) *' v 7 +' v 10 +' v 6))) .skip ;;
         .store (v 2 +' (v 8 *' v 3 +' v 9) *' v 6 +' v 10)
           (M (v 2 +' (v 8 *' v 3 +' v 9) *' v 6 +' v 10) +' v 11)))) ;;
  .set 0 (k 0)

def sr2nhgFoldSteps (n1 n2 Q : ℕ) : ℕ := 78 * (n1 * (n2 * Q)) + 14 * (n1 * n2) + 20 * n1 + 20

set_option maxHeartbeats 2000000 in
theorem sr2nhgFold_meets {lim : Limits} {P : Program} {p d : ℕ} {Z nAC dst SD n1 n2 Q : ℕ}
    {μ : ℕ → ℤ} (hp : P[p]? = some sr2nhgFoldBody) (hQ : 1 ≤ Q) (hSD : n2 ≤ SD) (hSD1 : 1 ≤ SD)
    (hn1 : n1 ≤ nAC)
    (hspZ : Z + n2 * nAC * (2 * Q - 1) ≤ lim.space)
    (hspD : dst + ((n1 - 1) * SD + n2) * Q ≤ lim.space)
    (hap : Z + n2 * nAC * (2 * Q - 1) ≤ dst ∨ dst + ((n1 - 1) * SD + n2) * Q ≤ Z)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hn1w : (n1 : ℤ) ≤ lim.word) (hn2w : (n2 : ℤ) ≤ lim.word)
    (hQw : ((2 * Q : ℕ) : ℤ) ≤ lim.word)
    (hwv : ∀ a < n1, ∀ b < n2, ∀ δ < Q,
      |μ (Z + (b * nAC + a) * (2 * Q - 1) + δ)| ≤ lim.word ∧
      |sr2nhgFoldV μ Z nAC Q a b δ| ≤ lim.word ∧
      |μ (dst + ((a * SD + b) * Q + δ)) + sr2nhgFoldV μ Z nAC Q a b δ| ≤ lim.word) :
    Meets lim P p d [(Z : ℤ), (nAC : ℤ), (dst : ℤ), (SD : ℤ), (n1 : ℤ), (n2 : ℤ), (Q : ℤ)] μ
      (sr2nhgFoldSteps n1 n2 Q)
      (fun r μ' => r = 0 ∧ μ' = sr2nhgAcc μ Z nAC dst SD n2 Q (n1 * n2 * Q)) := by
  refine Meets.of_body hp ?_
  unfold sr2nhgFoldBody sr2nhgFoldSteps
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * Q - 1 := ⟨_, rfl⟩
  rw [← hW] at hspZ hap hwv
  have hW1 : Q + 1 ≤ W + 1 := by omega
  set A := sr2nhgAcc μ Z nAC dst SD n2 Q with hA
  have hQw' : (Q : ℤ) ≤ lim.word := by push_cast at hQw; omega
  refine Ends.setToThen (W : ℤ) ?_ (by light_side) (by light_time)
  refine sr_next (n1 * (1 + (n2 * (1 + (Q * (1 + 70 + 7) + 6) + 7) + 6) + 7) + 6)
    (Q1 := fun σ => σ.mem = A (n1 * n2 * Q)) ?_ (by light_time) ?_
  · refine Ends.forScratch [9, 10, 11] (fun a μ' => a ≤ n1 ∧ μ' = A (a * n2 * Q)) n1
      (n2 * (1 + (Q * (1 + 70 + 7) + 6) + 7) + 6) ⟨Nat.zero_le _, by simp [hA, sr2nhgAcc_zero]⟩
      ?_ ?_ ?_ (by simp) (by simp) hn1w (by light_time)
    · intro a loc1 μ1 ha ⟨_, hμ1⟩
      subst hμ1
      refine Ends.forScratch [10, 11] (fun b μ' => b ≤ n2 ∧ μ' = A ((a * n2 + b) * Q)) n2
        (Q * (1 + 70 + 7) + 6) ⟨Nat.zero_le _, by rw [Nat.add_zero, Nat.mul_assoc]⟩
        ?_ ?_ ?_ (by simp) (by simp) hn2w (by light_time)
      · intro b loc2 μ2 hb ⟨_, hμ2⟩
        subst hμ2
        refine Ends.forScratch [11] (fun δ μ' => δ ≤ Q ∧ μ' = A ((a * n2 + b) * Q + δ)) Q 70
          ⟨Nat.zero_le _, by rw [Nat.add_zero]⟩ ?_ ?_ ?_ (by simp) (by simp) hQw' (by light_time)
        · intro δ loc3 μ3 hδ ⟨_, hμ3⟩
          subst hμ3
          obtain ⟨w1, w2, w3⟩ := hwv a ha b hb δ hδ
          -- index facts
          have hZc : (b * nAC + a) * W + W ≤ n2 * nAC * W := by
            have : (b * nAC + a + 1) * W ≤ n2 * nAC * W := Nat.mul_le_mul_right _ (by nlinarith)
            nlinarith
          have hDc : (a * SD + b) * Q + Q ≤ ((n1 - 1) * SD + n2) * Q := by
            have h1 : a * SD ≤ (n1 - 1) * SD := Nat.mul_le_mul_right _ (by omega)
            have : (a * SD + b + 1) * Q ≤ ((n1 - 1) * SD + n2) * Q :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; exact this
          have hm1 : b * nAC + a ≤ (b * nAC + a) * W := Nat.le_mul_of_pos_right _ (by omega)
          have hm2 : a * SD + b ≤ (a * SD + b) * Q := Nat.le_mul_of_pos_right _ (by omega)
          have hkk : (a * n2 + b) * Q + δ ≤ n1 * n2 * Q := by
            have : (a * n2 + b + 1) * Q ≤ n1 * n2 * Q := Nat.mul_le_mul_right _ (by nlinarith)
            nlinarith
          have hZr : ∀ y, y < W → A ((a * n2 + b) * Q + δ) (Z + (b * nAC + a) * W + y) =
              μ (Z + (b * nAC + a) * W + y) := fun y hy =>
            sr2nhgAcc_out μ (n1 := n1) (by omega) hkk (by omega)
          have hDr : A ((a * n2 + b) * Q + δ) (dst + ((a * SD + b) * Q + δ)) =
              μ (dst + ((a * SD + b) * Q + δ)) := by
            rw [hA, sr2nhgAcc_at μ (by omega) hδ, if_neg (by omega), add_zero]
          have k1 : (Z : ℤ) + ((b : ℤ) * nAC + a) * W + δ < lim.space := by
            have : Z + (b * nAC + a) * W + δ < lim.space := by omega
            exact_mod_cast this
          have k2 : (dst : ℤ) + ((a : ℤ) * SD + b) * Q + δ < lim.space := by
            have : dst + (a * SD + b) * Q + δ < lim.space := by omega
            exact_mod_cast this
          have k3 : (0 : ℤ) ≤ (b : ℤ) * nAC := by positivity
          have k4 : (0 : ℤ) ≤ (a : ℤ) * SD := by positivity
          have k5 : (b : ℤ) * nAC + a ≤ ((b : ℤ) * nAC + a) * W := by exact_mod_cast hm1
          have k6 : (a : ℤ) * SD + b ≤ ((a : ℤ) * SD + b) * Q := by exact_mod_cast hm2
          have e1 : ((Z : ℤ) + ((b : ℤ) * nAC + a) * W + δ).toNat = Z + (b * nAC + a) * W + δ := by
            rw [show ((Z : ℤ) + ((b : ℤ) * nAC + a) * W + δ) =
              ((Z + (b * nAC + a) * W + δ : ℕ) : ℤ) by push_cast; ring]
            exact Int.toNat_natCast _
          have e2 : ((dst : ℤ) + ((a : ℤ) * SD + b) * Q + δ).toNat =
              dst + ((a * SD + b) * Q + δ) := by
            rw [show ((dst : ℤ) + ((a : ℤ) * SD + b) * Q + δ) =
              ((dst + ((a * SD + b) * Q + δ) : ℕ) : ℤ) by push_cast; ring]
            exact Int.toNat_natCast _
          have r0 := hZr δ (by omega)
          refine Ends.setToThen (μ (Z + (b * nAC + a) * W + δ)) ?_ (by light_side [e1, r0])
            (by light_time)
          refine Ends.iteIffThen (δ + Q < W) (fun hc => ?_) (fun hc => ?_) (by light_side)
            (by light_time)
          · have r1 := hZr (δ + Q) hc
            rw [← Nat.add_assoc] at r1
            have k7 : (Z : ℤ) + ((b : ℤ) * nAC + a) * W + δ + Q < lim.space := by
              have : Z + (b * nAC + a) * W + δ + Q < lim.space := by omega
              exact_mod_cast this
            have e3 : ((Z : ℤ) + ((b : ℤ) * nAC + a) * W + δ + Q).toNat =
                Z + (b * nAC + a) * W + δ + Q := by
              rw [show ((Z : ℤ) + ((b : ℤ) * nAC + a) * W + δ + Q) =
                ((Z + (b * nAC + a) * W + δ + Q : ℕ) : ℤ) by push_cast; ring]
              exact Int.toNat_natCast _
            have hF : sr2nhgFoldV μ Z nAC Q a b δ =
                μ (Z + (b * nAC + a) * W + δ) + μ (Z + (b * nAC + a) * W + δ + Q) := by
              simp only [sr2nhgFoldV, ← hW, if_pos hc]
            rw [hF] at w2 w3
            obtain ⟨w2a, w2b⟩ := abs_le.mp w2
            obtain ⟨w3a, w3b⟩ := abs_le.mp w3
            refine Ends.setToThen (μ (Z + (b * nAC + a) * W + δ) + μ (Z + (b * nAC + a) * W + δ + Q))
              ?_ (by light_side [e3, r1]) (by light_time)
            refine Ends.storeTo (dst + ((a * SD + b) * Q + δ))
              (μ (dst + ((a * SD + b) * Q + δ)) + sr2nhgFoldV μ Z nAC Q a b δ) ⟨by omega, ?_⟩
              (by light_side [e2, hDr, hF]) (by light_time)
            exact sr2nhgAcc_succ μ hb hSD hδ
          · refine Ends.skipThen ?_
            have hF : sr2nhgFoldV μ Z nAC Q a b δ = μ (Z + (b * nAC + a) * W + δ) := by
              simp only [sr2nhgFoldV, ← hW, if_neg hc, add_zero]
            rw [hF] at w3
            obtain ⟨w3a, w3b⟩ := abs_le.mp w3
            refine Ends.storeTo (dst + ((a * SD + b) * Q + δ))
              (μ (dst + ((a * SD + b) * Q + δ)) + sr2nhgFoldV μ Z nAC Q a b δ) ⟨by omega, ?_⟩
              (by light_side [e2, hDr, hF]) (by light_time)
            exact sr2nhgAcc_succ μ hb hSD hδ
        · intro loc3 μ3 ⟨_, hμ3⟩
          refine ⟨by omega, ?_⟩
          show μ3 = _
          rw [hμ3]; congr 1; ring
        · intro δ loc3 μ3 _ _; light_side
      · intro loc2 μ2 ⟨_, hμ2⟩
        refine ⟨by omega, ?_⟩
        show μ2 = _
        rw [hμ2]; congr 1; ring
      · intro b loc2 μ2 _ _; light_side
    · intro loc1 μ1 ⟨_, hμ1⟩
      exact hμ1
    · intro a loc1 μ1 _ _; light_side
  · rintro ⟨loc', μ'⟩ hμ
    exact Ends.setLast ⟨rfl, hμ⟩ (by light_side) (by light_time)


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
# S1a-H: tile instances and the histogram as a sum over tiles (`ModSr2StepNodeHistMath`)

* `sr2nhDims`: the per-block dimensions of a dense factor with natural exponents at `M = 1`.
* `sr2nhTile`: the sub-instance of tile `(v0, i0, j0)` of side `s` (out-of-range rows/names are
  empty / masked out); `sr2nhTileMask`.
* `sr2nhPart`: the request degree restricted to names `j` with `j / s = jb`;
  `sr2nh_tile_hist` (tile histogram = part) and `sr2nh_part_sum` (sum over `jb` = histogram).
* `sr2nh_seg_grid`: a `Seg` from grid values.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

theorem sr2nhDims (ra rb rc : ℕ) :
    incMixDims [IncFactor.dense (ra : ℚ) (rb : ℚ) (rc : ℚ) 1] 1 = ⟨2 ^ rc, 2 ^ rb, 2 ^ ra, 1, 1, 1⟩ := by
  simp [incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow]

theorem sr2nhDims1 :
    incMixDims [IncFactor.dense (1 : ℚ) 1 1 1] 1 = ⟨2, 2, 2, 1, 1, 1⟩ := by
  simpa using sr2nhDims 1 1 1

/-! ## Tiles -/

section Tile
variable {numR numI numJ w : ℕ}

/-- Tile sub-instance at row `v0`, column `i0`, name `j0`, side `s`. -/
def sr2nhTile (inst : SrListInst numR numI numJ w) (s v0 i0 j0 : ℕ) : SrListInst s s s w where
  T := fun i' j' => if h : i0 + i'.val < numI ∧ j0 + j'.val < numJ then
    inst.T ⟨_, h.1⟩ ⟨_, h.2⟩ else 0
  E := fun _ _ => ∅
  L := fun v' j' => if h : v0 + v'.val < numR ∧ j0 + j'.val < numJ then
    inst.L ⟨_, h.1⟩ ⟨_, h.2⟩ else ∅
  capA := 0
  capB := s * 2 ^ w
  hcapA := fun _ => by simp
  hcapB := fun v' => by
    calc ∑ j' : Fin s, (if h : v0 + v'.val < numR ∧ j0 + j'.val < numJ then
          inst.L ⟨_, h.1⟩ ⟨_, h.2⟩ else ∅).card ≤ ∑ _j' : Fin s, 2 ^ w :=
          Finset.sum_le_sum fun j' _ => by
            have := Finset.card_le_univ (if h : v0 + v'.val < numR ∧ j0 + j'.val < numJ then
              inst.L ⟨_, h.1⟩ ⟨_, h.2⟩ else ∅)
            simpa [ZMod.card] using this
      _ = s * 2 ^ w := by simp

def sr2nhTileMask (eyMask : Fin numI → Fin numJ → Bool) (s i0 j0 : ℕ) : Fin s → Fin s → Bool :=
  fun i' j' => if h : i0 + i'.val < numI ∧ j0 + j'.val < numJ then eyMask ⟨_, h.1⟩ ⟨_, h.2⟩
    else false

/-- The request degree of `(v, i, d)` restricted to names in block `jb` (`j / s = jb`); `0` out of
range. -/
def sr2nhPart (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool)
    (s v i jb : ℕ) (d : ZMod (2 ^ w)) : ℕ :=
  ((Finset.univ : Finset (Fin numJ)).filter fun j => j.val / s = jb ∧
    ∃ (hv : v < numR) (hi : i < numI), eyMask ⟨i, hi⟩ j = true ∧
      inst.T ⟨i, hi⟩ j - d ∈ inst.L ⟨v, hv⟩ j).card

theorem sr2nh_tile_hist (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool)
    {s vb ib jb : ℕ} (hs : 0 < s) (v' i' : Fin s) (d : ZMod (2 ^ w)) :
    srReqDegHist (sr2nhTile inst s (vb * s) (ib * s) (jb * s)) (sr2nhTileMask eyMask s (ib * s) (jb * s))
        v' i' d = sr2nhPart inst eyMask s (vb * s + v'.val) (ib * s + i'.val) jb d := by
  unfold srReqDegHist sr2nhPart
  refine Finset.card_bij (fun j' _ => (⟨jb * s + j'.val, ?_⟩ : Fin numJ)) ?_ ?_ ?_
  · have := (Finset.mem_filter.mp ‹_›).2
    simp only [sr2nhTileMask] at this
    split_ifs at this with h
    · exact h.2
    · simp at this
  · intro j' hj'
    have h := (Finset.mem_filter.mp hj').2
    simp only [sr2nhTileMask, sr2nhTile] at h
    split_ifs at h with h1 h2
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, h2.1, h1.1, h.1, h.2⟩
      simp only
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt j'.isLt, zero_add]
    · simp at h
    · simp at h
    · simp at h
  · intro a _ b _ hab
    simp only [Fin.mk.injEq] at hab
    exact Fin.ext (by omega)
  · intro j hj
    obtain ⟨hjb, hv, hi, hm, hl⟩ := (Finset.mem_filter.mp hj).2
    have h1 : jb * s + j.val % s = j.val := by
      rw [← hjb, Nat.mul_comm]; exact Nat.div_add_mod j.val s
    have h2 := Nat.mod_lt j.val hs
    have hlt : j.val - jb * s < s := by omega
    have hge : jb * s ≤ j.val := by omega
    refine ⟨⟨j.val - jb * s, hlt⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have e : jb * s + (j.val - jb * s) = j.val := by omega
      have h1 : ib * s + i'.val < numI ∧ jb * s + (j.val - jb * s) < numJ := ⟨hi, by omega⟩
      have h2 : vb * s + v'.val < numR ∧ jb * s + (j.val - jb * s) < numJ := ⟨hv, by omega⟩
      simp only [sr2nhTileMask, sr2nhTile, dif_pos h1, dif_pos h2]
      have hj : (⟨jb * s + (j.val - jb * s), h1.2⟩ : Fin numJ) = j := Fin.ext e
      rw [hj]
      exact ⟨hm, hl⟩
    · exact Fin.ext (by simp only; omega)

theorem sr2nh_part_sum (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool)
    {s nJb : ℕ} (hs : 0 < s) (hJ : numJ ≤ nJb * s) (v : Fin numR) (i : Fin numI)
    (d : ZMod (2 ^ w)) :
    ∑ jb ∈ Finset.range nJb, sr2nhPart inst eyMask s v.val i.val jb d =
      srReqDegHist inst eyMask v i d := by
  unfold srReqDegHist
  rw [Finset.card_eq_sum_card_fiberwise (f := fun j : Fin numJ => j.val / s)
    (t := Finset.range nJb)]
  · refine Finset.sum_congr rfl fun jb _ => ?_
    unfold sr2nhPart
    rw [Finset.filter_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hjb, _, _, hm, hl⟩
      exact ⟨⟨hm, hl⟩, hjb⟩
    · rintro ⟨⟨hm, hl⟩, hjb⟩
      exact ⟨hjb, v.isLt, i.isLt, hm, hl⟩
  · intro j _
    refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
    rw [Nat.div_lt_iff_lt_mul hs]; omega



/-- Partial sums over blocks are at most `numJ`. -/
theorem sr2nh_part_psum_le (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool) {s : ℕ} (hs : 0 < s) (v i k : ℕ) (d : ZMod (2 ^ w)) :
    ∑ jb ∈ Finset.range k, sr2nhPart inst eyMask s v i jb d ≤ numJ := by
  unfold sr2nhPart
  rw [← Finset.card_biUnion]
  · exact le_trans (Finset.card_le_univ _) (by simp)
  · intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_filter]
    rintro j _ ⟨h1, _⟩ ⟨h2, _⟩
    exact hab (h1.symm.trans h2)

end Tile

/-! ## Seg from grid values -/

theorem sr2nh_seg_grid {μ : ℕ → ℤ} {base n1 n2 Q : ℕ} {l : List ℤ} (hn2 : 0 < n2) (hQ : 0 < Q)
    (hlen : l.length = n1 * (n2 * Q))
    (h : ∀ a < n1, ∀ b < n2, ∀ e < Q,
      μ (base + ((a * n2 + b) * Q + e)) = l.getD ((a * n2 + b) * Q + e) 0) :
    Seg μ base l := by
  intro idx hidx
  obtain ⟨he, hb, he'⟩ := sr2nhg_encode (dst := 0) (x := idx) hn2 hQ (Nat.zero_le _)
  simp only [Nat.sub_zero, Nat.zero_add] at he hb he'
  have ha : idx / Q / n2 < n1 := by
    rw [Nat.div_lt_iff_lt_mul hn2, Nat.div_lt_iff_lt_mul hQ]
    rw [hlen] at hidx; rw [Nat.mul_assoc]; exact hidx
  have := h _ ha _ hb _ he'
  rw [← he] at this
  rw [this, List.getD_eq_getElem _ _ hidx]

/-! ## Packed lists at grid coordinates -/

section Pack
variable {numR numI numJ w : ℕ}

theorem sr2nh_packX_getD (rExp iExp jExp : ℚ) (M t : ℕ) (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool) (Bd PHI XO YO ZO : ℕ) {v j e : ℕ}
    (hv : v < (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AC ^ t)
    (hj : j < (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t) (he : e < 2 ^ w) :
    (srRectReqDegInst rExp iExp jExp M t inst eyMask Bd PHI XO YO ZO).X.getD
        ((j * (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AC ^ t + v) * 2 ^ w + e) 0 =
      if h : v < numR ∧ j < numJ then
        (if (-(e : ZMod (2 ^ w))) ∈ inst.L ⟨v, h.1⟩ ⟨j, h.2⟩ then 1 else 0) else 0 := by
  generalize hnAC : (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AC ^ t = nAC at *
  generalize hnAB : (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t = nAB at *
  obtain ⟨d1, d2, d3⟩ := sr2nhg_decode (SD := nAC) (Q := 2 ^ w) (a := j) hv he
  have hlt : (j * nAC + v) * 2 ^ w + e < nAB * nAC * 2 ^ w := by
    have h1 : (j + 1) * nAC ≤ nAB * nAC := Nat.mul_le_mul_right _ hj
    have h2 : (j * nAC + v + 1) * 2 ^ w ≤ nAB * nAC * 2 ^ w :=
      Nat.mul_le_mul_right _ (by rw [Nat.add_mul, one_mul] at h1; omega)
    rw [Nat.add_mul, one_mul] at h2; omega
  simp only [srRectReqDegInst, hnAC, hnAB]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
  simp only [Option.map_some, Option.getD_some, d1, d2, d3]

theorem sr2nh_packY_getD (rExp iExp jExp : ℚ) (M t : ℕ) (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool) (Bd PHI XO YO ZO : ℕ) {i j e : ℕ}
    (hj : j < (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t)
    (hi : i < (incMixDims [IncFactor.dense rExp jExp iExp 1] M).BC ^ t) (he : e < 2 ^ w) :
    (srRectReqDegInst rExp iExp jExp M t inst eyMask Bd PHI XO YO ZO).Y.getD
        ((i * (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t + j) * 2 ^ w + e) 0 =
      if h : i < numI ∧ j < numJ then
        (if eyMask ⟨i, h.1⟩ ⟨j, h.2⟩ = true ∧ (inst.T ⟨i, h.1⟩ ⟨j, h.2⟩).val = e then 1 else 0)
      else 0 := by
  generalize hnAB : (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t = nAB at *
  generalize hnBC : (incMixDims [IncFactor.dense rExp jExp iExp 1] M).BC ^ t = nBC at *
  obtain ⟨d1, d2, d3⟩ := sr2nhg_decode (SD := nAB) (Q := 2 ^ w) (a := i) hj he
  have hlt : (i * nAB + j) * 2 ^ w + e < nBC * nAB * 2 ^ w := by
    have h1 : (i + 1) * nAB ≤ nBC * nAB := Nat.mul_le_mul_right _ hi
    have h2 : (i * nAB + j + 1) * 2 ^ w ≤ nBC * nAB * 2 ^ w :=
      Nat.mul_le_mul_right _ (by rw [Nat.add_mul, one_mul] at h1; omega)
    rw [Nat.add_mul, one_mul] at h2; omega
  simp only [srRectReqDegInst, hnAB, hnBC]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
  simp only [Option.map_some, Option.getD_some, d1, d2, d3]

/-- The tile's `X` at `(j', v', e)` is the full `X` at `(j0 + j', v0 + v', e)`. -/
theorem sr2nh_tileX (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool)
    {τ v0 i0 j0 v' j' e : ℕ} (Bd PHI XO YO ZO : ℕ) (hv : v' < 2 ^ τ) (hj : j' < 2 ^ τ)
    (he : e < 2 ^ w) :
    (srRectReqDegInst 1 1 1 1 τ (sr2nhTile inst (2 ^ τ) v0 i0 j0)
        (sr2nhTileMask eyMask (2 ^ τ) i0 j0) Bd PHI XO YO ZO).X.getD
        ((j' * 2 ^ τ + v') * 2 ^ w + e) 0 =
      if h : v0 + v' < numR ∧ j0 + j' < numJ then
        (if (-(e : ZMod (2 ^ w))) ∈ inst.L ⟨_, h.1⟩ ⟨_, h.2⟩ then 1 else 0) else 0 := by
  have hd := sr2nhDims1
  have := sr2nh_packX_getD (1 : ℚ) 1 1 1 τ (sr2nhTile inst (2 ^ τ) v0 i0 j0)
    (sr2nhTileMask eyMask (2 ^ τ) i0 j0) Bd PHI XO YO ZO (v := v') (j := j') (e := e)
    (by rw [hd]; exact hv) (by rw [hd]; exact hj) he
  rw [hd] at this
  simp only at this
  rw [this, dif_pos ⟨hv, hj⟩]
  simp only [sr2nhTile]
  split_ifs <;> simp_all

theorem sr2nh_tileY (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool)
    {τ v0 i0 j0 i' j' e : ℕ} (Bd PHI XO YO ZO : ℕ) (hi : i' < 2 ^ τ) (hj : j' < 2 ^ τ)
    (he : e < 2 ^ w) :
    (srRectReqDegInst 1 1 1 1 τ (sr2nhTile inst (2 ^ τ) v0 i0 j0)
        (sr2nhTileMask eyMask (2 ^ τ) i0 j0) Bd PHI XO YO ZO).Y.getD
        ((i' * 2 ^ τ + j') * 2 ^ w + e) 0 =
      if h : i0 + i' < numI ∧ j0 + j' < numJ then
        (if eyMask ⟨_, h.1⟩ ⟨_, h.2⟩ = true ∧ (inst.T ⟨_, h.1⟩ ⟨_, h.2⟩).val = e then 1 else 0)
      else 0 := by
  have hd := sr2nhDims1
  have := sr2nh_packY_getD (1 : ℚ) 1 1 1 τ (sr2nhTile inst (2 ^ τ) v0 i0 j0)
    (sr2nhTileMask eyMask (2 ^ τ) i0 j0) Bd PHI XO YO ZO (i := i') (j := j') (e := e)
    (by rw [hd]; exact hj) (by rw [hd]; exact hi) he
  rw [hd] at this
  simp only at this
  rw [this, dif_pos ⟨hi, hj⟩]
  simp only [sr2nhTile, sr2nhTileMask]
  split_ifs <;> simp_all

end Pack

/-! ## Nonnegative products -/

theorem sr2nh_incProd_nonneg (x : IncProdInst) (hΦ : ∀ q ∈ x.Φ, 0 ≤ q) (hX : ∀ q ∈ x.X, 0 ≤ q)
    (hY : ∀ q ∈ x.Y, 0 ≤ q) (idx : ℕ) : 0 ≤ (incProdList x).getD idx 0 := by
  have gD : ∀ (l : List ℤ), (∀ q ∈ l, 0 ≤ q) → ∀ n, 0 ≤ l.getD n 0 := by
    intro l hl n
    rw [List.getD_eq_getElem?_getD]
    cases h : l[n]? with
    | none => simp
    | some q => simpa using hl q (List.mem_of_getElem? h)
  apply gD
  intro q hq
  simp only [incProdList, List.mem_map, List.mem_range] at hq
  obtain ⟨k, _, rfl⟩ := hq
  unfold incProdCoeff
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg ?_ ?_
  · unfold incPhi; exact Finset.prod_nonneg fun _ _ => gD _ hΦ _
  · refine Finset.sum_nonneg fun _ _ => ?_
    split_ifs
    · exact mul_nonneg (gD _ hX _) (gD _ hY _)
    · exact le_rfl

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
# S1a-H: the tile loops (`ModSr2StepNodeHistLoop`)

Procedure `sr2nhlBody`: for every tile `(vb, ib, jb)` of side `s = 2^τ`, copy the `X` tile
(from the packed `DX`, rows `R`, names `J`) and the `Y` tile (from `DY`) to `XT`, `YT`, run the
incidence product (`[dense 1 1 1 1]`, `M = 1`, `t = τ`) into `ZT`, and fold-accumulate `ZT`
into the padded histogram `HP` (`nRp × nIp` cells of `Q` words). Afterwards
`HP[(v·nIp + i)·Q + d] = srReqDegHist inst eyMask v i d`.

Args (`0..16`): `DX, DY, HP, PHI, XT, YT, ZT, FR2, s, τ, Q, nRp, nIp, nJp, nRb, nIb, nJb`;
counters `17, 18, 19` (`vb, ib, jb`), scratch `20`.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-- One tile. -/
def sr2nhlTile (iC iF iIP : ℕ) : Stmt :=
  .call iC [v 0 +' (v 19 *' v 8 *' v 11 +' v 17 *' v 8) *' v 10, v 11, v 4, v 8, v 8, v 10] 20 ;;
  .call iC [v 1 +' (v 18 *' v 8 *' v 13 +' v 19 *' v 8) *' v 10, v 13, v 5, v 8, v 8, v 10] 20 ;;
  .call iIP [k 2, k 2, k 2, k 1, k 1, k 1, v 9, v 10, k 1, v 3, v 4, v 5, v 6, v 7] 20 ;;
  .call iF [v 6, v 8, v 2 +' (v 17 *' v 8 *' v 12 +' v 18 *' v 8) *' v 10, v 12, v 8, v 8, v 10] 20

def sr2nhlBody (iC iF iIP : ℕ) : Stmt :=
  Stmt.for 17 (v 14) (Stmt.for 18 (v 15) (Stmt.for 19 (v 16) (sr2nhlTile iC iF iIP))) ;;
  .set 0 (k 0)

/-- Parameters of every tile product. -/
def sr2nhlPars (τ Q : ℕ) : List ℕ :=
  [2, 2, 2, 1, 1, 1, τ, Q, 1, incSize ⟨2, 2, 2, 1, 1, 1⟩ τ Q] ++ incUsPars [(1, 1, 1)]

/-- Steps of one tile. -/
def sr2nhlTT (T_IP : List ℕ → ℕ) (s τ Q : ℕ) : ℕ :=
  2 * sr2nhgCopySteps s s Q + sr2nhgFoldSteps s s Q + T_IP (sr2nhlPars τ Q) + 100

def sr2nhlSteps (T_IP : List ℕ → ℕ) (s τ Q nRb nIb nJb : ℕ) : ℕ :=
  nRb * nIb * nJb * (sr2nhlTT T_IP s τ Q + 8) + 14 * (nRb * nIb) + 14 * nRb + 8

/-- The tile product instance. -/
def sr2nhlX {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool) (τ vb ib jb PHI XT YT ZT : ℕ) : IncProdInst :=
  srRectReqDegInst 1 1 1 1 τ (sr2nhTile inst (2 ^ τ) (vb * 2 ^ τ) (ib * 2 ^ τ) (jb * 2 ^ τ))
    (sr2nhTileMask eyMask (2 ^ τ) (ib * 2 ^ τ) (jb * 2 ^ τ)) 1 PHI XT YT ZT

theorem sr2nhlX_pars {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool) (τ vb ib jb PHI XT YT ZT : ℕ) :
    incProdTask.pars (sr2nhlX inst eyMask τ vb ib jb PHI XT YT ZT) = sr2nhlPars τ (2 ^ w) := by
  simp [incProdTask, sr2nhlX, srRectReqDegInst, sr2nhlPars, incMixUs, IncFactor.dims1,
    IncFactor.mult, incDimsPow, incMixDims, incDimsMul]

theorem sr2nhlX_args {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool) (τ vb ib jb PHI XT YT ZT : ℕ) :
    incProdTask.args (sr2nhlX inst eyMask τ vb ib jb PHI XT YT ZT) =
      [2, 2, 2, 1, 1, 1, (τ : ℤ), ((2 ^ w : ℕ) : ℤ), 1, (PHI : ℤ), (XT : ℤ), (YT : ℤ),
        (ZT : ℤ)] := by
  simp [incProdTask, sr2nhlX, srRectReqDegInst, IncFactor.dims1, IncFactor.mult, incDimsPow,
    incMixDims, incDimsMul]

/-- Blocks of names done for the padded cell `(v, i)` at loop position `(vb, ib, jb)`. -/
def sr2nhlCnt (s nJb vb ib jb v i : ℕ) : ℕ :=
  if v / s < vb ∨ (v / s = vb ∧ i / s < ib) then nJb
  else if v / s = vb ∧ i / s = ib then jb else 0

/-- Hypotheses of the tile loops. -/
structure Sr2nhlHyp (lim : Limits) (Prog : Program) (dp iC iF iIP : ℕ) (T_IP : List ℕ → ℕ)
    (need_IP : List ℕ → Need) {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool) (μ : ℕ → ℤ)
    (DX DY HP PHI XT YT ZT FR2 s τ Q nRp nIp nJp nRb nIb nJb : ℕ) : Prop where
  hC : Prog[iC]? = some sr2nhgCopyBody
  hF : Prog[iF]? = some sr2nhgFoldBody
  hIP : SolvesN incProdTask Prog iIP T_IP need_IP
  hs : s = 2 ^ τ
  hQ : Q = 2 ^ w
  hRp : nRp = nRb * s
  hIp : nIp = nIb * s
  hJp : nJp = nJb * s
  hR : numR ≤ nRp
  hI : numI ≤ nIp
  hJ : numJ ≤ nJp
  hDX : ∀ v < nRp, ∀ j < nJp, ∀ e < Q, μ (DX + ((j * nRp + v) * Q + e)) =
    if h : v < numR ∧ j < numJ then
      (if (-(e : ZMod (2 ^ w))) ∈ inst.L ⟨v, h.1⟩ ⟨j, h.2⟩ then 1 else 0) else 0
  hDY : ∀ i < nIp, ∀ j < nJp, ∀ e < Q, μ (DY + ((i * nJp + j) * Q + e)) =
    if h : i < numI ∧ j < numJ then
      (if eyMask ⟨i, h.1⟩ ⟨j, h.2⟩ = true ∧ (inst.T ⟨i, h.1⟩ ⟨j, h.2⟩).val = e then 1 else 0)
    else 0
  hHP : ∀ v < nRp, ∀ i < nIp, ∀ d < Q, μ (HP + ((v * nIp + i) * Q + d)) = 0
  hPHI : μ PHI = 1
  l1 : DX + nJp * (nRp * Q) ≤ DY
  l2 : DY + nIp * (nJp * Q) ≤ HP
  l3 : HP + nRp * nIp * Q ≤ PHI
  l4 : PHI + 1 ≤ XT
  l5 : XT + s * (s * Q) ≤ YT
  l6 : YT + s * (s * Q) ≤ ZT
  l7 : ZT + s * s * (2 * Q - 1) ≤ FR2
  need : (need_IP (sr2nhlPars τ Q)).Ok lim FR2 (dp + 1)
  hJw : (numJ : ℤ) ≤ lim.word
  hQw : ((2 * Q : ℕ) : ℤ) ≤ lim.word
  hbw : (nRb : ℤ) ≤ lim.word ∧ (nIb : ℤ) ≤ lim.word ∧ (nJb : ℤ) ≤ lim.word ∧ (s : ℤ) ≤ lim.word ∧
    (τ : ℤ) ≤ lim.word

/-- The loop invariant at `(vb, ib, jb)`. -/
def Sr2nhlInv {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool) (μ μ' : ℕ → ℤ) (HP XT s Q nRp nIp nJb vb ib jb : ℕ) :
    Prop :=
  (∀ x < XT, (x < HP ∨ HP + nRp * nIp * Q ≤ x) → μ' x = μ x) ∧
  ∀ v < nRp, ∀ i < nIp, ∀ d < Q, μ' (HP + ((v * nIp + i) * Q + d)) =
    ((∑ jb' ∈ Finset.range (sr2nhlCnt s nJb vb ib jb v i),
      sr2nhPart inst eyMask s v i jb' (d : ZMod (2 ^ w)) : ℕ) : ℤ)

/-! ## A padded cell under the fold of tile `(vb, ib)` -/

theorem sr2nhl_cell (μ : ℕ → ℤ) {Z HP s nIb Q vb ib v i d : ℕ} (hs : 0 < s) (hQ : 0 < Q)
    (hi : i < nIb * s) (hib : ib < nIb) (hd : d < Q) :
    sr2nhgAcc μ Z s (HP + (vb * s * (nIb * s) + ib * s) * Q) (nIb * s) s Q (s * s * Q)
        (HP + ((v * (nIb * s) + i) * Q + d)) =
      μ (HP + ((v * (nIb * s) + i) * Q + d)) +
        if v / s = vb ∧ i / s = ib then sr2nhgFoldV μ Z s Q (v - vb * s) (i - ib * s) d
        else 0 := by
  have hib' : ib * s + s ≤ nIb * s := by
    have := Nat.mul_le_mul_right s (show ib + 1 ≤ nIb by omega); rw [Nat.add_mul, one_mul] at this
    exact this
  have hdv : ∀ a b : ℕ, a / s = b ↔ b * s ≤ a ∧ a < b * s + s := by
    intro a b
    constructor
    · rintro rfl
      refine ⟨Nat.div_mul_le_self a s, ?_⟩
      have := Nat.lt_div_mul_add (a := a) hs; linarith
    · rintro ⟨h1, h2⟩
      apply le_antisymm
      · have : a / s < b + 1 := by
          rw [Nat.div_lt_iff_lt_mul hs]; rw [Nat.add_mul, one_mul]; exact h2
        omega
      · exact (Nat.le_div_iff_mul_le hs).mpr h1
  set NI := nIb * s
  set dst := HP + (vb * s * NI + ib * s) * Q
  by_cases hvb : vb * s ≤ v
  · by_cases hii : ib * s ≤ i
    · -- `x = dst + ((v - vb s)·NI + (i - ib s))·Q + d`
      have hx : HP + ((v * NI + i) * Q + d) = dst + (((v - vb * s) * NI + (i - ib * s)) * Q + d) := by
        have e1 : v * NI = (v - vb * s) * NI + vb * s * NI := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hvb]
        have e2 : i = (i - ib * s) + ib * s := (Nat.sub_add_cancel hii).symm
        simp only [dst]
        rw [e1]; conv_lhs => rw [e2]
        ring
      rw [hx, sr2nhgAcc_at μ (by omega) hd]
      congr 1
      by_cases hc : v / s = vb ∧ i / s = ib
      · have h1 := (hdv v vb).mp hc.1
        have h2 := (hdv i ib).mp hc.2
        have : (v - vb * s) * s + (i - ib * s) + 1 ≤ s * s := by
          have hx1 : (v - vb * s) + 1 ≤ s := by omega
          have := Nat.mul_le_mul_right s hx1
          rw [Nat.add_mul, one_mul] at this; omega
        have h3 : ((v - vb * s) * s + (i - ib * s)) * Q + d < ((v - vb * s) * s + (i - ib * s) + 1) * Q := by
          have e : ((v - vb * s) * s + (i - ib * s) + 1) * Q =
              ((v - vb * s) * s + (i - ib * s)) * Q + Q := by ring
          rw [e]; omega
        have hk := lt_of_lt_of_le h3 (Nat.mul_le_mul_right Q this)
        rw [if_pos hc, if_pos ⟨by omega, hk⟩]
      · rw [if_neg hc, if_neg]
        rintro ⟨hb, hk⟩
        apply hc
        refine ⟨(hdv v vb).mpr ⟨hvb, ?_⟩, (hdv i ib).mpr ⟨hii, by omega⟩⟩
        by_contra hge
        have : s * s * Q ≤ ((v - vb * s) * s + (i - ib * s)) * Q + d := by
          have : s * s ≤ (v - vb * s) * s := Nat.mul_le_mul_right _ (by omega)
          have := Nat.mul_le_mul_right Q this
          nlinarith
        omega
    · -- `i < ib s`
      by_cases hv0 : vb * s = v
      · have hx : HP + ((v * NI + i) * Q + d) < dst := by
          simp only [dst]; rw [← hv0]
          have : (vb * s * NI + i) * Q + d < (vb * s * NI + ib * s) * Q := by
            have : (vb * s * NI + i + 1) * Q ≤ (vb * s * NI + ib * s) * Q :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega
          omega
        rw [sr2nhgAcc_out μ (n1 := s) (by omega) le_rfl (Or.inl hx), if_neg, add_zero]
        rintro ⟨_, h2⟩; have := ((hdv i ib).mp h2).1; omega
      · have hx : HP + ((v * NI + i) * Q + d) =
            dst + (((v - vb * s - 1) * NI + (NI - ib * s + i)) * Q + d) := by
          simp only [dst]
          have a1 : vb * s ≤ v := hvb
          have a2 : 1 ≤ v - vb * s := by omega
          have a3 : ib * s ≤ NI := by omega
          zify [a1, a2, a3]
          ring
        rw [hx, sr2nhgAcc_at μ (by omega) hd, if_neg, if_neg, add_zero]
        · rintro ⟨_, h2⟩; have := ((hdv i ib).mp h2).1; omega
        · rintro ⟨h1, _⟩; omega
  · have hx : HP + ((v * NI + i) * Q + d) < dst := by
      simp only [dst]
      have : v * NI + i + 1 ≤ vb * s * NI + ib * s := by
        have : (v + 1) * NI ≤ vb * s * NI := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at this; omega
      have : (v * NI + i + 1) * Q ≤ (vb * s * NI + ib * s) * Q := Nat.mul_le_mul_right _ this
      rw [Nat.add_mul, one_mul] at this; omega
    rw [sr2nhgAcc_out μ (n1 := s) (by omega) le_rfl (Or.inl hx), if_neg, add_zero]
    rintro ⟨h1, _⟩; have := ((hdv v vb).mp h1).1; omega

/-! ## The product of one tile -/

section TileMath
variable {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
  (eyMask : Fin numI → Fin numJ → Bool)

theorem sr2nhlX_nAC (τ vb ib jb PHI XT YT ZT : ℕ) :
    (sr2nhlX inst eyMask τ vb ib jb PHI XT YT ZT).nAC = 2 ^ τ ∧
    (sr2nhlX inst eyMask τ vb ib jb PHI XT YT ZT).lenZ = 2 ^ τ * 2 ^ τ * (2 * 2 ^ w - 1) ∧
    (sr2nhlX inst eyMask τ vb ib jb PHI XT YT ZT).lenX = 2 ^ τ * 2 ^ τ * 2 ^ w ∧
    (sr2nhlX inst eyMask τ vb ib jb PHI XT YT ZT).lenY = 2 ^ τ * 2 ^ τ * 2 ^ w ∧
    (sr2nhlX inst eyMask τ vb ib jb PHI XT YT ZT).lenΦ = 1 := by
  simp [sr2nhlX, srRectReqDegInst, IncProdInst.nAC, IncProdInst.lenZ, IncProdInst.lenX,
    IncProdInst.lenY, IncProdInst.lenΦ, IncProdInst.nBC, IncProdInst.nAB, IncProdInst.nACU,
    IncProdInst.nABU, IncProdInst.nCU, incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul,
    incDimsPow]

/-- The folded tile product is the block part of the request degree. -/
theorem sr2nhl_foldV {μ3 : ℕ → ℤ} {τ vb ib jb PHI XT YT ZT a b δ : ℕ}
    (hZ : Seg μ3 ZT (incProdList (sr2nhlX inst eyMask τ vb ib jb PHI XT YT ZT)))
    (ha : a < 2 ^ τ) (hb : b < 2 ^ τ) (hδ : δ < 2 ^ w) :
    sr2nhgFoldV μ3 ZT (2 ^ τ) (2 ^ w) a b δ =
      (sr2nhPart inst eyMask (2 ^ τ) (vb * 2 ^ τ + a) (ib * 2 ^ τ + b) jb (δ : ZMod (2 ^ w)) : ℤ) ∧
    0 ≤ μ3 (ZT + (b * 2 ^ τ + a) * (2 * 2 ^ w - 1) + δ) ∧
    μ3 (ZT + (b * 2 ^ τ + a) * (2 * 2 ^ w - 1) + δ) ≤ sr2nhgFoldV μ3 ZT (2 ^ τ) (2 ^ w) a b δ := by
  have hd := sr2nhDims1
  obtain ⟨hnAC, hlenZ, -, -, -⟩ := sr2nhlX_nAC inst eyMask τ vb ib jb PHI XT YT ZT
  have H := srRectReqDegInst_eq_reqDeg 1 1 1 1 τ (sr2nhTile inst (2 ^ τ) (vb * 2 ^ τ) (ib * 2 ^ τ) (jb * 2 ^ τ))
    (sr2nhTileMask eyMask (2 ^ τ) (ib * 2 ^ τ) (jb * 2 ^ τ)) 1 PHI XT YT ZT
    (by rw [hd]) (by rw [hd]) (by rw [hd]) ⟨a, ha⟩ ⟨b, hb⟩ (δ : ZMod (2 ^ w))
  have hval : (δ : ZMod (2 ^ w)).val = δ := ZMod.val_natCast_of_lt hδ
  dsimp only at H
  have hnAC' : (srRectReqDegInst (1 : ℚ) 1 1 1 τ
      (sr2nhTile inst (2 ^ τ) (vb * 2 ^ τ) (ib * 2 ^ τ) (jb * 2 ^ τ))
      (sr2nhTileMask eyMask (2 ^ τ) (ib * 2 ^ τ) (jb * 2 ^ τ)) 1 PHI XT YT ZT).nAC = 2 ^ τ := hnAC
  rw [hnAC', hval] at H
  obtain ⟨hlt, heq⟩ := H
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hlt2 : (b * 2 ^ τ + a) * (2 * 2 ^ w - 1) + (2 * 2 ^ w - 1) ≤
      2 ^ τ * 2 ^ τ * (2 * 2 ^ w - 1) := by
    have : b * 2 ^ τ + a + 1 ≤ 2 ^ τ * 2 ^ τ := by
      have := Nat.mul_le_mul_right (2 ^ τ) (show b + 1 ≤ 2 ^ τ by omega)
      rw [Nat.add_mul, one_mul] at this; omega
    have := Nat.mul_le_mul_right (2 * 2 ^ w - 1) this
    rw [Nat.add_mul, one_mul] at this; exact this
  have hlen : (incProdList (sr2nhlX inst eyMask τ vb ib jb PHI XT YT ZT)).length =
      2 ^ τ * 2 ^ τ * (2 * 2 ^ w - 1) := by
    rw [← hlenZ]; simp [incProdList]
  have hnn := sr2nh_incProd_nonneg (sr2nhlX inst eyMask τ vb ib jb PHI XT YT ZT)
    (by simp [sr2nhlX, srRectReqDegInst]) (by
      simp only [sr2nhlX, srRectReqDegInst, List.mem_map, List.mem_range]
      rintro q ⟨_, _, rfl⟩; split_ifs <;> norm_num) (by
      simp only [sr2nhlX, srRectReqDegInst, List.mem_map, List.mem_range]
      rintro q ⟨_, _, rfl⟩; split_ifs <;> norm_num)
  have hth := sr2nh_tile_hist inst eyMask (s := 2 ^ τ) (vb := vb) (ib := ib) (jb := jb)
    (Nat.two_pow_pos τ) ⟨a, ha⟩ ⟨b, hb⟩ (δ : ZMod (2 ^ w))
  simp only at hth
  have e1 : μ3 (ZT + (b * 2 ^ τ + a) * (2 * 2 ^ w - 1) + δ) =
      (incProdList (sr2nhlX inst eyMask τ vb ib jb PHI XT YT ZT)).getD
        ((b * 2 ^ τ + a) * (2 * 2 ^ w - 1) + δ) 0 := by
    rw [Nat.add_assoc]; exact hZ.getD (by omega) 0
  have e2 : δ + 2 ^ w < 2 * 2 ^ w - 1 →
      μ3 (ZT + (b * 2 ^ τ + a) * (2 * 2 ^ w - 1) + δ + 2 ^ w) =
      (incProdList (sr2nhlX inst eyMask τ vb ib jb PHI XT YT ZT)).getD
        ((b * 2 ^ τ + a) * (2 * 2 ^ w - 1) + δ + 2 ^ w) 0 := fun h => by
    rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc _ δ]; exact hZ.getD (by omega) 0
  have hF : sr2nhgFoldV μ3 ZT (2 ^ τ) (2 ^ w) a b δ =
      (sr2nhPart inst eyMask (2 ^ τ) (vb * 2 ^ τ + a) (ib * 2 ^ τ + b) jb (δ : ZMod (2 ^ w)) : ℤ) := by
    rw [← hth, ← heq]
    unfold sr2nhgFoldV
    rw [e1]
    split_ifs with h
    · rw [e2 h]; rfl
    · rfl
  refine ⟨hF, by rw [e1]; exact hnn _, ?_⟩
  unfold sr2nhgFoldV
  split_ifs with h
  · have := hnn ((b * 2 ^ τ + a) * (2 * 2 ^ w - 1) + δ + 2 ^ w)
    rw [← e2 h] at this; linarith
  · simp

end TileMath

theorem sr2nhlCnt_succ {s nJb vb ib jb v i : ℕ} :
    sr2nhlCnt s nJb vb ib (jb + 1) v i =
      sr2nhlCnt s nJb vb ib jb v i + if v / s = vb ∧ i / s = ib then 1 else 0 := by
  unfold sr2nhlCnt
  split_ifs <;> omega


theorem sr2nhl_lt {s Q a b e : ℕ} (ha : a < s) (hb : b < s) (he : e < Q) :
    (a * s + b) * Q + e < s * (s * Q) := by
  have h1 : a * s + b + 1 ≤ s * s := by
    have := Nat.mul_le_mul_right s (show a + 1 ≤ s by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have := Nat.mul_le_mul_right Q h1
  rw [Nat.add_mul, one_mul, Nat.mul_assoc] at this; omega

/-! ## One tile -/

set_option maxHeartbeats 4000000 in
theorem sr2nhl_tile_ends {lim : Limits} {Prog : Program} {dp iC iF iIP : ℕ} {T_IP : List ℕ → ℕ}
    {need_IP : List ℕ → Need} {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {eyMask : Fin numI → Fin numJ → Bool} {μ : ℕ → ℤ}
    {DX DY HP PHI XT YT ZT FR2 s τ Q nRp nIp nJp nRb nIb nJb : ℕ}
    (Hy : Sr2nhlHyp lim Prog dp iC iF iIP T_IP need_IP inst eyMask μ DX DY HP PHI XT YT ZT FR2 s τ Q
      nRp nIp nJp nRb nIb nJb)
    {vb ib jb : ℕ} (hvb : vb < nRb) (hib : ib < nIb) (hjb : jb < nJb) {μ' : ℕ → ℤ} (z : ℤ)
    (hI : Sr2nhlInv inst eyMask μ μ' HP XT s Q nRp nIp nJb vb ib jb) :
    Ends lim Prog dp (sr2nhlTile iC iF iIP)
      ⟨frame [(DX : ℤ), (DY : ℤ), (HP : ℤ), (PHI : ℤ), (XT : ℤ), (YT : ℤ), (ZT : ℤ), (FR2 : ℤ),
        (s : ℤ), (τ : ℤ), (Q : ℤ), (nRp : ℤ), (nIp : ℤ), (nJp : ℤ), (nRb : ℤ), (nIb : ℤ),
        (nJb : ℤ), (vb : ℤ), (ib : ℤ), (jb : ℤ), z], μ'⟩
      (sr2nhlTT T_IP s τ Q)
      (fun σ => Sr2nhlInv inst eyMask μ σ.mem HP XT s Q nRp nIp nJb vb ib (jb + 1)) := by
  obtain ⟨hC, hF, hIP, hs, hQ, hRp, hIp, hJp, hR, hI', hJ, hDX, hDY, hHP, hPHI, l1, l2, l3, l4, l5,
    l6, l7, hneed, hJw, hQw, hnRbw, hnIbw, hnJbw, hsw', hτw⟩ := Hy
  have hsw := hneed.space
  have hdp : dp < lim.depth := by have := hneed.depth; omega
  have hs1 : 1 ≤ s := by rw [hs]; exact Nat.one_le_two_pow
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact Nat.one_le_two_pow
  -- block bounds
  have bR : vb * s + s ≤ nRp := by
    have := Nat.mul_le_mul_right s (show vb + 1 ≤ nRb by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have bI : ib * s + s ≤ nIp := by
    have := Nat.mul_le_mul_right s (show ib + 1 ≤ nIb by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have bJ : jb * s + s ≤ nJp := by
    have := Nat.mul_le_mul_right s (show jb + 1 ≤ nJb by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hsp : FR2 ≤ lim.space := by have := hneed.cells; omega
  have hspw : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ lim.space := by exact_mod_cast hx
    omega
  have hsQ : s * s * Q ≤ s * (s * Q) := by rw [Nat.mul_assoc]
  have hW1 : s * (s * Q) ≤ s * s * (2 * Q - 1) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨hinv1, hinv2⟩ := hI
  set X := sr2nhlX inst eyMask τ vb ib jb PHI XT YT ZT with hXdef
  -- the X source
  set srcX := DX + (jb * s * nRp + vb * s) * Q with hsrcX
  have hXr : srcX + ((s - 1) * nRp + s) * Q ≤ DX + nJp * (nRp * Q) := by
    have k1 : (jb * s + s) * nRp ≤ nJp * nRp := Nat.mul_le_mul_right _ bJ
    have e : (s - 1) * nRp + nRp = s * nRp := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hs1]
    have k2 : jb * s * nRp + vb * s + ((s - 1) * nRp + s) ≤ nJp * nRp := by
      have : (jb * s + s) * nRp = jb * s * nRp + s * nRp := by ring
      omega
    have := Nat.mul_le_mul_right Q k2
    have e2 : (jb * s * nRp + vb * s) * Q + ((s - 1) * nRp + s) * Q =
        (jb * s * nRp + vb * s + ((s - 1) * nRp + s)) * Q := by ring
    have e3 : nJp * (nRp * Q) = nJp * nRp * Q := by ring
    omega
  have zX1 : (0 : ℤ) ≤ (jb : ℤ) * s := by positivity
  have zX2 : (jb : ℤ) * s ≤ (jb : ℤ) * s * nRp := by
    have : jb * s ≤ jb * s * nRp := Nat.le_mul_of_pos_right _ (by omega)
    exact_mod_cast this
  have zX3 : (0 : ℤ) ≤ (vb : ℤ) * s := by positivity
  have zX4 : (jb : ℤ) * s * nRp + vb * s ≤ ((jb : ℤ) * s * nRp + vb * s) * Q := by
    have : jb * s * nRp + vb * s ≤ (jb * s * nRp + vb * s) * Q := Nat.le_mul_of_pos_right _ hQ1
    exact_mod_cast this
  have zX5 : (DX : ℤ) + ((jb : ℤ) * s * nRp + vb * s) * Q ≤ lim.space := by
    have : srcX ≤ lim.space := by omega
    exact_mod_cast this
  refine Ends.callToThen (sr2nhgCopy_meets (d := dp + 1) (src := srcX) (SA := nRp) (dst := XT)
      (n1 := s) (n2 := s) (Q := Q) (μ := μ') hC (by omega) (by omega) (by omega) (Or.inl (by omega))
      hsw hsw') ?_ (by light_side [hsrcX]) hdp (by light_time [sr2nhlTT])
  rintro r1 μ1 ⟨-, hμ1⟩
  -- the Y source
  set srcY := DY + (ib * s * nJp + jb * s) * Q with hsrcY
  have hYr : srcY + ((s - 1) * nJp + s) * Q ≤ DY + nIp * (nJp * Q) := by
    have k1 : (ib * s + s) * nJp ≤ nIp * nJp := Nat.mul_le_mul_right _ bI
    have e : (s - 1) * nJp + nJp = s * nJp := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hs1]
    have k2 : ib * s * nJp + jb * s + ((s - 1) * nJp + s) ≤ nIp * nJp := by
      have : (ib * s + s) * nJp = ib * s * nJp + s * nJp := by ring
      omega
    have := Nat.mul_le_mul_right Q k2
    have e2 : (ib * s * nJp + jb * s) * Q + ((s - 1) * nJp + s) * Q =
        (ib * s * nJp + jb * s + ((s - 1) * nJp + s)) * Q := by ring
    have e3 : nIp * (nJp * Q) = nIp * nJp * Q := by ring
    omega
  have zY1 : (0 : ℤ) ≤ (ib : ℤ) * s := by positivity
  have zY2 : (ib : ℤ) * s ≤ (ib : ℤ) * s * nJp := by
    have : ib * s ≤ ib * s * nJp := Nat.le_mul_of_pos_right _ (by omega)
    exact_mod_cast this
  have zY3 : (0 : ℤ) ≤ (jb : ℤ) * s := by positivity
  have zY4 : (ib : ℤ) * s * nJp + jb * s ≤ ((ib : ℤ) * s * nJp + jb * s) * Q := by
    have : ib * s * nJp + jb * s ≤ (ib * s * nJp + jb * s) * Q := Nat.le_mul_of_pos_right _ hQ1
    exact_mod_cast this
  have zY5 : (DY : ℤ) + ((ib : ℤ) * s * nJp + jb * s) * Q ≤ lim.space := by
    have : srcY ≤ lim.space := by omega
    exact_mod_cast this
  refine Ends.callToThen (sr2nhgCopy_meets (d := dp + 1) (src := srcY) (SA := nJp) (dst := YT)
      (n1 := s) (n2 := s) (Q := Q) (μ := μ1) hC (by omega) (by omega) (by omega) (Or.inl (by omega))
      hsw hsw') ?_ (by light_side [hsrcY]) hdp (by light_time [sr2nhlTT])
  rintro r2 μ2 ⟨-, hμ2⟩
  -- the tile product
  obtain ⟨hnAC, hlenZ, hlenX, hlenY, hlenΦ⟩ := sr2nhlX_nAC inst eyMask τ vb ib jb PHI XT YT ZT
  rw [← hs] at hnAC
  rw [← hs, ← hQ] at hlenX hlenY hlenZ
  have tX : ∀ a < s, ∀ b < s, ∀ e < Q, X.X.getD ((a * s + b) * Q + e) 0 =
      if h : vb * s + b < numR ∧ jb * s + a < numJ then
        (if (-(e : ZMod (2 ^ w))) ∈ inst.L ⟨_, h.1⟩ ⟨_, h.2⟩ then 1 else 0) else 0 := by
    intro a ha b hb e he
    subst hs hQ
    exact sr2nh_tileX inst eyMask 1 PHI XT YT ZT hb ha he
  have tY : ∀ a < s, ∀ b < s, ∀ e < Q, X.Y.getD ((a * s + b) * Q + e) 0 =
      if h : ib * s + a < numI ∧ jb * s + b < numJ then
        (if eyMask ⟨_, h.1⟩ ⟨_, h.2⟩ = true ∧ (inst.T ⟨_, h.1⟩ ⟨_, h.2⟩).val = e then 1 else 0)
      else 0 := by
    intro a ha b hb e he
    subst hs hQ
    exact sr2nh_tileY inst eyMask 1 PHI XT YT ZT ha hb he
  have hXlen : X.X.length = s * (s * Q) := by
    rw [hs, hQ]; simp [hXdef, sr2nhlX, srRectReqDegInst, incMixDims, IncFactor.dims1,
      IncFactor.mult, incDimsMul, incDimsPow]; ring
  have hYlen : X.Y.length = s * (s * Q) := by
    rw [hs, hQ]; simp [hXdef, sr2nhlX, srRectReqDegInst, incMixDims, IncFactor.dims1,
      IncFactor.mult, incDimsMul, incDimsPow]; ring
  have segX : Seg μ2 XT X.X := by
    refine sr2nh_seg_grid (n1 := s) (n2 := s) (Q := Q) hs1 hQ1 hXlen fun a ha b hb e he => ?_
    have hl := sr2nhl_lt ha hb he
    rw [hμ2, wrote_rest (by unfold Outside; left; omega), hμ1, sr2nhgCopy_at μ' ha hb he, tX a ha b hb e he]
    have e1 : srcX + ((a * nRp + b) * Q + e) = DX + (((jb * s + a) * nRp + (vb * s + b)) * Q + e) := by
      rw [hsrcX]; ring
    have hlt : (jb * s + a) * nRp + (vb * s + b) < nJp * nRp := by
      have := Nat.mul_le_mul_right nRp (show jb * s + a + 1 ≤ nJp by omega)
      rw [Nat.add_mul, one_mul] at this; omega
    have hlt2 : ((jb * s + a) * nRp + (vb * s + b)) * Q + e < nJp * (nRp * Q) := by
      have := Nat.mul_le_mul_right Q (show (jb * s + a) * nRp + (vb * s + b) + 1 ≤ nJp * nRp by omega)
      rw [Nat.add_mul, one_mul] at this; rw [← Nat.mul_assoc]; omega
    rw [e1, hinv1 _ (by omega) (Or.inl (by omega)), hDX _ (by omega) _ (by omega) e he]
  have segY : Seg μ2 YT X.Y := by
    refine sr2nh_seg_grid (n1 := s) (n2 := s) (Q := Q) hs1 hQ1 hYlen fun a ha b hb e he => ?_
    have hl := sr2nhl_lt ha hb he
    rw [hμ2, sr2nhgCopy_at μ1 ha hb he, tY a ha b hb e he]
    have e1 : srcY + ((a * nJp + b) * Q + e) = DY + (((ib * s + a) * nJp + (jb * s + b)) * Q + e) := by
      rw [hsrcY]; ring
    have hlt : (ib * s + a) * nJp + (jb * s + b) < nIp * nJp := by
      have := Nat.mul_le_mul_right nJp (show ib * s + a + 1 ≤ nIp by omega)
      rw [Nat.add_mul, one_mul] at this; omega
    have hlt2 : ((ib * s + a) * nJp + (jb * s + b)) * Q + e < nIp * (nJp * Q) := by
      have := Nat.mul_le_mul_right Q (show (ib * s + a) * nJp + (jb * s + b) + 1 ≤ nIp * nJp by omega)
      rw [Nat.add_mul, one_mul] at this; rw [← Nat.mul_assoc]; omega
    rw [e1, hμ1, wrote_rest (by unfold Outside; left; omega), hinv1 _ (by omega) (Or.inl (by omega)),
      hDY _ (by omega) _ (by omega) e he]
  have hPHI2 : μ2 PHI = 1 := by
    rw [hμ2, wrote_rest (by unfold Outside; left; omega), hμ1,
      wrote_rest (by unfold Outside; left; omega), hinv1 _ (by omega) (Or.inr (by omega)), hPHI]
  have hX01 : ∀ q ∈ X.X, q = 0 ∨ q = 1 := by
    simp only [hXdef, sr2nhlX, srRectReqDegInst, List.mem_map, List.mem_range]
    rintro q ⟨_, _, rfl⟩; split_ifs <;> simp
  have hY01 : ∀ q ∈ X.Y, q = 0 ∨ q = 1 := by
    simp only [hXdef, sr2nhlX, srRectReqDegInst, List.mem_map, List.mem_range]
    rintro q ⟨_, _, rfl⟩; split_ifs <;> simp
  have hpre : incProdTask.Pre X μ2 FR2 := by
    have hc : X.c = ZT := rfl
    have hf : X.f = PHI := rfl
    have ha : X.a = XT := rfl
    have hb : X.b = YT := rfl
    have hBd : X.Bd = 1 := rfl
    have hΦ : X.Φ = [1] := rfl
    refine ⟨?_, srRectReqDegInst_split 1 1 1 1 τ _ _ 1 PHI XT YT ZT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · show 1 ≤ 2 ^ w; exact Nat.one_le_two_pow
    · rw [hlenΦ, hΦ]; rfl
    · rw [hlenX, hXlen]; ring
    · rw [hlenY, hYlen]; ring
    · rw [hΦ]; simp
    · rw [hf, hΦ]; intro q hq; simp at hq; subst hq; simpa using hPHI2
    · rw [ha]; exact segX
    · rw [hb]; exact segY
    · intro q hq; rw [hBd]; rcases hX01 q hq with h | h <;> simp [h]
    · intro q hq; rw [hBd]; rcases hY01 q hq with h | h <;> simp [h]
    · rw [hf, hlenΦ, hc]; omega
    · rw [ha, hlenX, hc]; omega
    · rw [hb, hlenY, hc]; omega
    · rw [hc, hlenZ]; omega
  have hp3 := hIP.meets [] X hpre (by
    show (need_IP (incProdTask.pars X)).Ok lim FR2 (dp + 1)
    rw [hXdef, sr2nhlX_pars, ← hQ]; exact hneed)
  rw [List.append_nil, hXdef, sr2nhlX_args, sr2nhlX_pars, ← hQ, ← hXdef] at hp3
  have hQz : (2 : ℤ) ^ w = Q := by rw [hQ]; push_cast; rfl
  refine Ends.callToThen hp3 ?_ (by light_side [hQz]) hdp (by light_time [sr2nhlTT])
  rintro r3 μ3 ⟨hsegZ, hkeep3⟩
  change Seg μ3 ZT (incProdList X) at hsegZ
  change KeptBut μ2 μ3 FR2 ZT X.lenZ at hkeep3
  rw [hlenZ] at hkeep3
  -- the fold
  set dstH := HP + (vb * s * nIp + ib * s) * Q with hdstH
  have hfr : dstH + ((s - 1) * nIp + s) * Q ≤ HP + nRp * nIp * Q := by
    have k1 : (vb * s + s) * nIp ≤ nRp * nIp := Nat.mul_le_mul_right _ bR
    have e : (s - 1) * nIp + nIp = s * nIp := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hs1]
    have k2 : vb * s * nIp + ib * s + ((s - 1) * nIp + s) ≤ nRp * nIp := by
      have : (vb * s + s) * nIp = vb * s * nIp + s * nIp := by ring
      omega
    have := Nat.mul_le_mul_right Q k2
    have e2 : (vb * s * nIp + ib * s) * Q + ((s - 1) * nIp + s) * Q =
        (vb * s * nIp + ib * s + ((s - 1) * nIp + s)) * Q := by ring
    omega
  have hFV : ∀ a < s, ∀ b < s, ∀ δ < Q,
      sr2nhgFoldV μ3 ZT s Q a b δ =
        (sr2nhPart inst eyMask s (vb * s + a) (ib * s + b) jb (δ : ZMod (2 ^ w)) : ℤ) ∧
      0 ≤ μ3 (ZT + (b * s + a) * (2 * Q - 1) + δ) ∧
      μ3 (ZT + (b * s + a) * (2 * Q - 1) + δ) ≤ sr2nhgFoldV μ3 ZT s Q a b δ := by
    intro a ha b hb δ hδ
    subst hs hQ
    exact sr2nhl_foldV inst eyMask hsegZ ha hb hδ
  have hcellμ3 : ∀ v < nRp, ∀ i < nIp, ∀ d < Q, μ3 (HP + ((v * nIp + i) * Q + d)) =
      μ' (HP + ((v * nIp + i) * Q + d)) := by
    intro v hv i hi d hd
    have : (v * nIp + i) * Q + d < nRp * nIp * Q := by
      have := Nat.mul_le_mul_right nIp (show v + 1 ≤ nRp by omega)
      have := Nat.mul_le_mul_right Q (show v * nIp + i + 1 ≤ nRp * nIp by
        rw [Nat.add_mul, one_mul] at this; omega)
      rw [Nat.add_mul, one_mul] at this; omega
    rw [hkeep3 _ ⟨by omega, Or.inl (by omega)⟩, hμ2, wrote_rest (by unfold Outside; left; omega),
      hμ1, wrote_rest (by unfold Outside; left; omega)]
  have hwv : ∀ a < s, ∀ b < s, ∀ δ < Q,
      |μ3 (ZT + (b * s + a) * (2 * Q - 1) + δ)| ≤ lim.word ∧
      |sr2nhgFoldV μ3 ZT s Q a b δ| ≤ lim.word ∧
      |μ3 (dstH + ((a * nIp + b) * Q + δ)) + sr2nhgFoldV μ3 ZT s Q a b δ| ≤ lim.word := by
    intro a ha b hb δ hδ
    obtain ⟨f1, f2, f3⟩ := hFV a ha b hb δ hδ
    have hpart : sr2nhPart inst eyMask s (vb * s + a) (ib * s + b) jb (δ : ZMod (2 ^ w)) ≤ numJ := by
      have := sr2nh_part_psum_le inst eyMask (by omega : 0 < s) (vb * s + a) (ib * s + b) (jb + 1)
        (δ : ZMod (2 ^ w))
      rw [Finset.sum_range_succ] at this; omega
    have hcnt : sr2nhlCnt s nJb vb ib jb (vb * s + a) (ib * s + b) = jb := by
      have h1 : (vb * s + a) / s = vb := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
      have h2 : (ib * s + b) / s = ib := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, zero_add]
      unfold sr2nhlCnt; rw [h1, h2]; simp
    have ecell : dstH + ((a * nIp + b) * Q + δ) = HP + (((vb * s + a) * nIp + (ib * s + b)) * Q + δ) := by
      rw [hdstH]; ring
    have hsum := sr2nh_part_psum_le inst eyMask (by omega : 0 < s) (vb * s + a) (ib * s + b) (jb + 1)
      (δ : ZMod (2 ^ w))
    rw [Finset.sum_range_succ] at hsum
    rw [ecell, hcellμ3 _ (by omega) _ (by omega) _ hδ, hinv2 _ (by omega) _ (by omega) _ hδ, hcnt, f1]
    have hJw' := hJw
    refine ⟨abs_le.mpr ⟨by omega, ?_⟩, abs_le.mpr ⟨by omega, by push_cast; omega⟩,
      abs_le.mpr ⟨le_trans (neg_nonpos.mpr (le_trans (Nat.cast_nonneg _) hJw)) (by positivity), ?_⟩⟩
    · have : μ3 (ZT + (b * s + a) * (2 * Q - 1) + δ) ≤ (numJ : ℤ) := by
        rw [f1] at f3; exact le_trans f3 (by exact_mod_cast hpart)
      omega
    · have : ((∑ jb' ∈ Finset.range jb, sr2nhPart inst eyMask s (vb * s + a) (ib * s + b) jb'
          (δ : ZMod (2 ^ w)) : ℕ) : ℤ) + (sr2nhPart inst eyMask s (vb * s + a) (ib * s + b) jb
          (δ : ZMod (2 ^ w)) : ℤ) ≤ numJ := by exact_mod_cast hsum
      omega
  have zH1 : (0 : ℤ) ≤ (vb : ℤ) * s := by positivity
  have zH2 : (vb : ℤ) * s ≤ (vb : ℤ) * s * nIp := by
    have : vb * s ≤ vb * s * nIp := Nat.le_mul_of_pos_right _ (by omega)
    exact_mod_cast this
  have zH3 : (0 : ℤ) ≤ (ib : ℤ) * s := by positivity
  have zH4 : (vb : ℤ) * s * nIp + ib * s ≤ ((vb : ℤ) * s * nIp + ib * s) * Q := by
    have : vb * s * nIp + ib * s ≤ (vb * s * nIp + ib * s) * Q := Nat.le_mul_of_pos_right _ hQ1
    exact_mod_cast this
  have zH5 : (HP : ℤ) + ((vb : ℤ) * s * nIp + ib * s) * Q ≤ lim.space := by
    have : dstH ≤ lim.space := by omega
    exact_mod_cast this
  refine Ends.callTo (sr2nhgFold_meets (d := dp + 1) (Z := ZT) (nAC := s) (dst := dstH) (SD := nIp)
      (n1 := s) (n2 := s) (Q := Q) (μ := μ3) hF hQ1 (by omega) (by omega) le_rfl (by omega)
      (by omega) (Or.inr (by omega)) hsw hsw' hsw' hQw hwv) ?_ (by light_side [hdstH]) hdp
      (by light_time [sr2nhlTT])
  rintro r4 μ4 ⟨-, hμ4⟩
  have hk3 : ∀ x < XT, μ3 x = μ' x := by
    intro x hx
    rw [hkeep3 _ ⟨by omega, Or.inl (by omega)⟩, hμ2, wrote_rest (by unfold Outside; left; omega),
      hμ1, wrote_rest (by unfold Outside; left; omega)]
  have hHP0 : nRp * nIp * Q ≤ nRp * nIp * Q := le_rfl
  refine ⟨fun x hx hxo => ?_, fun v hv i hi d hd => ?_⟩
  · show μ4 x = μ x
    have hout : x < dstH ∨ dstH + ((s - 1) * nIp + s) * Q ≤ x := by
      rcases hxo with h | h
      · left; omega
      · right; omega
    rw [hμ4, sr2nhgAcc_out μ3 (n1 := s) (by omega) le_rfl hout, hk3 x hx, hinv1 x hx hxo]
  · show μ4 _ = _
    have hc := sr2nhl_cell μ3 (Z := ZT) (HP := HP) (vb := vb) (v := v) (by omega : 0 < s)
      (by omega : 0 < Q) (show i < nIb * s by omega) hib hd
    rw [← hIp, ← hdstH] at hc
    have hcell : (v * nIp + i) * Q + d < nRp * nIp * Q := by
      have := Nat.mul_le_mul_right nIp (show v + 1 ≤ nRp by omega)
      have := Nat.mul_le_mul_right Q (show v * nIp + i + 1 ≤ nRp * nIp by
        rw [Nat.add_mul, one_mul] at this; omega)
      rw [Nat.add_mul, one_mul] at this; omega
    rw [hμ4, hc, hk3 _ (by omega), hinv2 v hv i hi d hd, sr2nhlCnt_succ]
    split_ifs with h
    · have hdv : ∀ a b : ℕ, a / s = b → b * s ≤ a ∧ a < b * s + s := by
        rintro a b rfl
        refine ⟨Nat.div_mul_le_self a s, ?_⟩
        have := Nat.lt_div_mul_add (a := a) (show 0 < s by omega); linarith
      have h1 := hdv v vb h.1
      have h2 := hdv i ib h.2
      have hcnt : sr2nhlCnt s nJb vb ib jb v i = jb := by
        unfold sr2nhlCnt; rw [h.1, h.2]; simp
      obtain ⟨f1, -, -⟩ := hFV (v - vb * s) (by omega) (i - ib * s) (by omega) d hd
      rw [f1, hcnt, Finset.sum_range_succ, Nat.add_sub_cancel' h1.1, Nat.add_sub_cancel' h2.1]
      push_cast; ring
    · simp

/-! ## The tile loops -/

theorem sr2nhlCnt_ib {s nJb vb ib v i : ℕ} :
    sr2nhlCnt s nJb vb ib nJb v i = sr2nhlCnt s nJb vb (ib + 1) 0 v i := by
  unfold sr2nhlCnt; split_ifs <;> omega

theorem sr2nhlCnt_vb {s nJb nIb vb v i : ℕ} (hs : 0 < s) (hi : i < nIb * s) :
    sr2nhlCnt s nJb vb nIb 0 v i = sr2nhlCnt s nJb (vb + 1) 0 0 v i := by
  have : i / s < nIb := (Nat.div_lt_iff_lt_mul hs).mpr hi
  unfold sr2nhlCnt
  generalize v / s = a at *; generalize i / s = b at *
  split_ifs <;> omega

theorem sr2nhlCnt_start {s nJb v i : ℕ} : sr2nhlCnt s nJb 0 0 0 v i = 0 := by
  unfold sr2nhlCnt
  generalize v / s = a at *; generalize i / s = b at *
  split_ifs <;> omega

theorem sr2nhlCnt_end {s nJb nRb v i : ℕ} (hs : 0 < s) (hv : v < nRb * s) :
    sr2nhlCnt s nJb nRb 0 0 v i = nJb := by
  have : v / s < nRb := (Nat.div_lt_iff_lt_mul hs).mpr hv
  unfold sr2nhlCnt
  generalize v / s = a at *; generalize i / s = b at *
  split_ifs <;> omega

set_option maxHeartbeats 1000000 in
theorem sr2nhl_meets {lim : Limits} {Prog : Program} {dp iC iF iIP pL : ℕ} {T_IP : List ℕ → ℕ}
    {need_IP : List ℕ → Need} {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {eyMask : Fin numI → Fin numJ → Bool} {μ : ℕ → ℤ}
    {DX DY HP PHI XT YT ZT FR2 s τ Q nRp nIp nJp nRb nIb nJb : ℕ}
    (Hy : Sr2nhlHyp lim Prog dp iC iF iIP T_IP need_IP inst eyMask μ DX DY HP PHI XT YT ZT FR2 s τ Q
      nRp nIp nJp nRb nIb nJb)
    (hp : Prog[pL]? = some (sr2nhlBody iC iF iIP)) :
    Meets lim Prog pL dp
      [(DX : ℤ), (DY : ℤ), (HP : ℤ), (PHI : ℤ), (XT : ℤ), (YT : ℤ), (ZT : ℤ), (FR2 : ℤ),
        (s : ℤ), (τ : ℤ), (Q : ℤ), (nRp : ℤ), (nIp : ℤ), (nJp : ℤ), (nRb : ℤ), (nIb : ℤ),
        (nJb : ℤ)] μ
      (sr2nhlSteps T_IP s τ Q nRb nIb nJb)
      (fun r μ' => r = 0 ∧ Sr2nhlInv inst eyMask μ μ' HP XT s Q nRp nIp nJb nRb 0 0) := by
  have hs0 : 0 < s := by rw [Hy.hs]; exact Nat.two_pow_pos _
  obtain ⟨hw1, hw2, hw3, -, -⟩ := Hy.hbw
  refine Meets.of_body hp ?_
  unfold sr2nhlBody sr2nhlSteps
  refine sr_next (nRb * (nIb * (nJb * (sr2nhlTT T_IP s τ Q + 8) + 14) + 14) + 6)
    (Q1 := fun σ => Sr2nhlInv inst eyMask μ σ.mem HP XT s Q nRp nIp nJb nRb 0 0) ?_ (by light_time) ?_
  · refine Ends.forScratch [18, 19, 20]
      (fun vb μ' => Sr2nhlInv inst eyMask μ μ' HP XT s Q nRp nIp nJb vb 0 0) nRb
      (nIb * (nJb * (sr2nhlTT T_IP s τ Q + 8) + 14) + 6) ?_ ?_ ?_ ?_ (by simp [sr2nhlTile]) (by simp)
      (by omega) (by light_time)
    · refine ⟨fun x _ _ => rfl, fun v _ i _ d _ => ?_⟩
      rw [sr2nhlCnt_start, Finset.sum_range_zero, Nat.cast_zero]
      exact Hy.hHP _ ‹_› _ ‹_› _ ‹_›
    · intro vb loc1 μ1 hvb hI1
      refine Ends.forScratch [19, 20]
        (fun ib μ' => Sr2nhlInv inst eyMask μ μ' HP XT s Q nRp nIp nJb vb ib 0) nIb
        (nJb * (sr2nhlTT T_IP s τ Q + 8) + 6) hI1 ?_ ?_ ?_ (by simp [sr2nhlTile]) (by simp) (by omega)
        (by light_time)
      · intro ib loc2 μ2 hib hI2
        refine Ends.forScratch [20]
          (fun jb μ' => Sr2nhlInv inst eyMask μ μ' HP XT s Q nRp nIp nJb vb ib jb) nJb
          (sr2nhlTT T_IP s τ Q) hI2 ?_ ?_ ?_ (by simp [sr2nhlTile]) (by simp) (by omega) (by light_time)
        · intro jb loc3 μ3 hjb hI3
          simp only [refreshLocals, setLocal]
          exact sr2nhl_tile_ends Hy hvb hib hjb (loc3 20) hI3
        · intro loc3 μ3 ⟨h1, h2⟩
          refine ⟨h1, fun v hv i hi d hd => ?_⟩
          exact (h2 v hv i hi d hd).trans (by rw [sr2nhlCnt_ib])
        · intro jb loc3 μ3 _ _; light_side
      · intro loc2 μ2 ⟨h1, h2⟩
        refine ⟨h1, fun v hv i hi d hd => ?_⟩
        exact (h2 v hv i hi d hd).trans (by rw [sr2nhlCnt_vb hs0 (by rw [← Hy.hIp]; exact hi)])
      · intro ib loc2 μ2 _ _; light_side
    · intro loc1 μ1 hI; exact hI
    · intro vb loc1 μ1 _ _; light_side
  · rintro ⟨loc', μ'⟩ hμ
    exact Ends.setLast ⟨rfl, hμ⟩ (by light_side) (by light_time)

/-- What the tile loops leave in the output grid. -/
theorem sr2nhl_hist {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {eyMask : Fin numI → Fin numJ → Bool} {μ μ' : ℕ → ℤ} {HP XT s Q nRp nIp nJb nRb : ℕ}
    (hs : 0 < s) (hQ : Q = 2 ^ w) (hRp : nRp = nRb * s) (hJ : numJ ≤ nJb * s)
    (hR : numR ≤ nRp) (hI : numI ≤ nIp)
    (hInv : Sr2nhlInv inst eyMask μ μ' HP XT s Q nRp nIp nJb nRb 0 0)
    (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)) :
    μ' (HP + (((v : ℕ) * nIp + i) * Q + d.val)) = srReqDegHist inst eyMask v i d := by
  have hd : d.val < Q := by rw [hQ]; exact ZMod.val_lt d
  rw [hInv.2 v (by omega) i (by omega) d.val hd, sr2nhlCnt_end hs (by rw [← hRp]; omega),
    ZMod.natCast_zmod_val, sr2nh_part_sum inst eyMask hs hJ]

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
# S1a-H: the core procedure of the tiled histogram (`ModSr2StepNodeHistCore`)

Generic pieces (min, doubling loops, zeroing, clamped CSR), then the core procedure
`sr2nhcBody`: tile side `s = 2^τ` (the largest power of two `≤ max(min(numR,numI,numJ), 1)`),
padded sizes `nRp = nRb·s` etc. (doubling `nRb` from `1` until `nRb·s ≥ numR`), packing
(`srPackRectReqDegBody`), zeroing of `HP`, the tile loops (`sr2nhlBody`), and the final copy
`HP → H`.

Core args (`0..8`): `numR, numI, numJ, Q, T_TAB, L_OFF, L_VAL, EY, H`.
Locals: `9 m, 10 s, 11 τ, 12 ctr, 13 nRb, 14 nIb, 15 nJb, 16 nRp, 17 nIp, 18 nJp,
19 DX, 20 DY, 21 HP, 22 PHI, 23 XT, 24 YT, 25 ZT, 26 FR2, 27 scratch, 28 two, 29 m+1,
30 T_TAB', 31 L_VAL', 32 EY'`.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-! ## Frames -/

theorem sr2nhc_frame_ss (L : List ℤ) (a : ℕ) (u u' : ℤ) :
    frame (setLocal (setLocal L a u) a u') = frame (setLocal L a u') := by
  funext y; simp only [frame_setLocal]; split_ifs <;> rfl

theorem sr2nhc_fr (L : List ℤ) (i : ℕ) : frame L i = L[i]?.getD 0 := by
  simp [frame]

/-! ## Min -/

theorem sr2nhc_min_ends {lim : Limits} {P : Program} {d : ℕ} {l : List ℤ} {μ : ℕ → ℤ}
    {x b : ℕ} {A B : ℤ} (hb : frame l b = B) (hxb : b ≠ x) {T : ℕ} (hT : 6 ≤ T) :
    Ends lim P d (.ite (v b <' v x) (.set x (v b)) .skip) ⟨frame (setLocal l x A), μ⟩ T
      (fun σ => σ = ⟨frame (setLocal l x (min A B)), μ⟩) := by
  have hb' : frame (setLocal l x A) b = B := by rw [frame_setLocal, if_neg hxb, hb]
  have hx' : frame (setLocal l x A) x = A := by rw [frame_setLocal, if_pos rfl]
  rw [sr2nhc_fr] at hb' hx'
  refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by light_side [hb', hx']) (by light_time)
  · have hc' : B < A := by simpa [Cond.Holds, hb', hx'] using hc
    refine Ends.setTo B ?_ (by light_side [hb']) (by light_time)
    rw [sr2nhc_frame_ss, min_eq_right hc'.le]
  · have hc' : A ≤ B := by simpa [Cond.Holds, hb', hx'] using hc
    refine Ends.skip ?_
    rw [min_eq_left hc']

/-! ## Doubling loops -/

/-- Locals during a doubling loop. -/
def sr2nhcLoc (l : List ℤ) (x z c : ℕ) (xv zv cv : ℤ) : ℕ → ℤ :=
  frame (setLocal (setLocal (setLocal l x xv) z zv) c cv)

/-- The doubling loop: `n` rounds of `if x·e < f then (x := 2x; z := z + 1)`. -/
def sr2nhcDbl (c nI x z eI fI : ℕ) : Stmt :=
  Stmt.for c (v nI) (.ite (v x *' v eI <' v fI) (.set x (v x *' k 2) ;; .set z (v z +' k 1)) .skip)

set_option maxHeartbeats 1000000 in
theorem sr2nhc_dbl_ends {lim : Limits} {P : Program} {d : ℕ} {l : List ℤ} {μ : ℕ → ℤ}
    {c nI x z eI fI : ℕ} {n e f x0 z0 : ℕ}
    (hdist : c ≠ x ∧ c ≠ z ∧ x ≠ z ∧ nI ≠ c ∧ nI ≠ x ∧ nI ≠ z ∧ eI ≠ c ∧ eI ≠ x ∧ eI ≠ z ∧
      fI ≠ c ∧ fI ≠ x ∧ fI ≠ z)
    (hn : frame l nI = n) (he : frame l eI = e) (hf : frame l fI = f)
    (hx : frame l x = x0) (hz : frame l z = z0) (hx0 : 1 ≤ x0) (he0 : 0 < e)
    (hw : ((4 * (f + 1) * (e + 1) + 2 * x0 * e + z0 + n + 2 : ℕ) : ℤ) ≤ lim.word) {T : ℕ}
    (hT : n * 40 + 10 ≤ T) :
    Ends lim P d (sr2nhcDbl c nI x z eI fI) ⟨frame l, μ⟩ T
      (fun σ => ∃ kk, σ = ⟨sr2nhcLoc l x z c (x0 * 2 ^ kk : ℕ) (z0 + kk : ℕ) n, μ⟩ ∧ kk ≤ n ∧
        (kk = 0 ∨ x0 * 2 ^ (kk - 1) * e < f) ∧ (kk = n ∨ f ≤ x0 * 2 ^ kk * e)) := by
  obtain ⟨hc2, hc3, hx1, hn1, hn2, hn3, he1, he2, he3, hf1, hf2, hf3⟩ := hdist
  have hc4 : c ≠ eI := Ne.symm he1
  have hx2 : x ≠ eI := Ne.symm he2
  have hz1 : z ≠ eI := Ne.symm he3
  -- reading the locals
  have rd : ∀ (xv zv cv : ℤ) (y : ℕ), y ≠ x → y ≠ z → y ≠ c →
      sr2nhcLoc l x z c xv zv cv y = frame l y := by
    intro xv zv cv y h1 h2 h3
    simp only [sr2nhcLoc, frame_setLocal, if_neg h1, if_neg h2, if_neg h3]
  have rx : ∀ (xv zv cv : ℤ), sr2nhcLoc l x z c xv zv cv x = xv := by
    intro xv zv cv; simp only [sr2nhcLoc, frame_setLocal, if_neg hx1, if_neg (Ne.symm hc2), if_pos]
  have rz : ∀ (xv zv cv : ℤ), sr2nhcLoc l x z c xv zv cv z = zv := by
    intro xv zv cv; simp only [sr2nhcLoc, frame_setLocal, if_neg (Ne.symm hc3), if_pos]
  have rc : ∀ (xv zv cv : ℤ), sr2nhcLoc l x z c xv zv cv c = cv := by
    intro xv zv cv; simp only [sr2nhcLoc, frame_setLocal, if_pos]
  have hpow : ∀ kk, (kk = 0 ∨ x0 * 2 ^ (kk - 1) * e < f) →
      x0 * 2 ^ kk * e ≤ 2 * f + x0 * e := by
    intro kk h2
    rcases Nat.eq_zero_or_pos kk with h0 | h0
    · subst h0; simp
    · rcases h2 with h2 | h2
      · omega
      obtain ⟨k', rfl⟩ : ∃ k', kk = k' + 1 := ⟨kk - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at h2
      have : x0 * 2 ^ (k' + 1) * e = 2 * (x0 * 2 ^ k' * e) := by ring
      omega
  have hle : n ≤ 4 * (f + 1) * (e + 1) + 2 * x0 * e + z0 + n + 2 := by omega
  have hnw : (n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hle) hw
  refine Ends.for (fun j σ => ∃ kk, σ = ⟨sr2nhcLoc l x z c (x0 * 2 ^ kk : ℕ) (z0 + kk : ℕ) j, μ⟩ ∧
      kk ≤ j ∧ (kk = 0 ∨ x0 * 2 ^ (kk - 1) * e < f) ∧ (kk = j ∨ f ≤ x0 * 2 ^ kk * e)) n 23
    ⟨0, ?_, le_rfl, Or.inl rfl, Or.inl rfl⟩ ?_ ?_ ?_ hnw (by light_time)
  · simp only [pow_zero, mul_one, add_zero, ← hx, ← hz]
    congr 1
    rw [update_frame_setLocal]
    funext y
    simp only [sr2nhcLoc, frame_setLocal]
    split_ifs <;> simp_all
  · rintro j σ hj - ⟨kk, rfl, hk, h1, h2⟩
    have hb := hpow kk h1
    have rE := rd (x0 * 2 ^ kk : ℕ) (z0 + kk : ℕ) j eI (Ne.symm hx2) (Ne.symm hz1) (Ne.symm hc4)
    have rF := rd (x0 * 2 ^ kk : ℕ) (z0 + kk : ℕ) j fI (by omega) (by omega) (by omega)
    rw [he] at rE; rw [hf] at rF
    have rX := rx (x0 * 2 ^ kk : ℕ) (z0 + kk : ℕ) j
    have rZ := rz (x0 * 2 ^ kk : ℕ) (z0 + kk : ℕ) j
    have hxe : x0 * 2 ^ kk ≤ x0 * 2 ^ kk * e := Nat.le_mul_of_pos_right _ he0
    have b1 : x0 * 2 ^ kk * e ≤ 4 * (f + 1) * (e + 1) + 2 * x0 * e + z0 + n + 2 := by nlinarith
    have b2 : x0 * 2 ^ kk * 2 ≤ 4 * (f + 1) * (e + 1) + 2 * x0 * e + z0 + n + 2 := by nlinarith
    have b3 : z0 + kk + 1 ≤ 4 * (f + 1) * (e + 1) + 2 * x0 * e + z0 + n + 2 := by omega
    have hw' : ((x0 * 2 ^ kk : ℕ) : ℤ) * e ≤ lim.word := le_trans (by exact_mod_cast b1) hw
    have hx2w : ((x0 * 2 ^ kk : ℕ) : ℤ) * 2 ≤ lim.word := le_trans (by exact_mod_cast b2) hw
    have hzw : ((z0 + kk : ℕ) : ℤ) + 1 ≤ lim.word := le_trans (by exact_mod_cast b3) hw
    have hxn : (0 : ℤ) ≤ ((x0 * 2 ^ kk : ℕ) : ℤ) * e := by positivity
    have hxn2 : (0 : ℤ) ≤ ((x0 * 2 ^ kk : ℕ) : ℤ) := by positivity
    have hzn : (0 : ℤ) ≤ ((z0 + kk : ℕ) : ℤ) := by positivity
    have hcond : ((x0 * 2 ^ kk : ℕ) : ℤ) * e < f ↔ x0 * 2 ^ kk * e < f := by
      constructor
      · intro h; exact_mod_cast h
      · intro h; exact_mod_cast h
    have hx2 : ((x0 * 2 ^ kk : ℕ) : ℤ) * 2 = ((x0 * 2 ^ (kk + 1) : ℕ) : ℤ) := by push_cast; ring
    have hz1' : ((z0 + kk : ℕ) : ℤ) + 1 = ((z0 + (kk + 1) : ℕ) : ℤ) := by push_cast; ring
    unfold sr2nhcLoc at rE rF rX rZ ⊢
    generalize hXg : ((x0 * 2 ^ kk : ℕ) : ℤ) = X at *
    generalize hZg : ((z0 + kk : ℕ) : ℤ) = Z at *
    have rE' := rE; have rF' := rF; have rX' := rX
    rw [sr2nhc_fr] at rE' rF' rX'
    refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by light_side [rE', rF', rX']) (by light_time)
    · have hlt : x0 * 2 ^ kk * e < f := by
        have : X * e < f := by simpa [Cond.Holds, rE', rF', rX'] using hc
        exact hcond.mp this
      refine Ends.setToThen (X * 2) ?_ (by light_side [rX']) (by light_time)
      have rZ' : frame (setLocal (setLocal (setLocal (setLocal l x X) z Z) c (j : ℤ)) x (X * 2)) z
          = Z := by
        rw [frame_setLocal, if_neg (Ne.symm hx1), rZ]
      rw [sr2nhc_fr] at rZ'
      refine Ends.setTo (Z + 1) ?_ (by light_side [rZ']) (by light_time)
      refine ⟨by simp only [frame_setLocal, if_neg hc2, if_neg hc3, if_pos], kk + 1, ?_, by omega,
        Or.inr (by simpa using hlt), by rcases h2 with h | h <;> [left; (exfalso)] <;> omega⟩
      rw [← hx2, ← hz1']
      congr 1
      funext y
      simp only [sr2nhcLoc, frame_setLocal, Function.update_apply]
      split_ifs <;> first | rfl | omega | simp_all
    · have hge : f ≤ x0 * 2 ^ kk * e := by
        have : ¬ X * e < f := by simpa [Cond.Holds, rE', rF', rX'] using hc
        rw [hcond] at this; omega
      refine Ends.skip ⟨by simp only [frame_setLocal, if_pos], kk, ?_, by omega, h1, Or.inr hge⟩
      subst hXg hZg
      congr 1
      funext y
      simp only [sr2nhcLoc, frame_setLocal, Function.update_apply]
      split_ifs <;> first | rfl | omega | simp_all
  · rintro σ - ⟨kk, rfl, hk, h1, h2⟩
    exact ⟨kk, rfl, hk, h1, h2⟩
  · rintro j σ hj - ⟨kk, rfl, -, -, -⟩
    refine ⟨by light_side, ?_⟩
    show sr2nhcLoc l x z c _ _ _ nI = n
    rw [rd _ _ _ nI (by omega) (by omega) (by omega), hn]

/-! ## Zeroing -/

theorem sr2nhc_zero_ends {lim : Limits} {P : Program} {d : ℕ} {l : List ℤ} {μ : ℕ → ℤ}
    {c nI bI : ℕ} {n B : ℕ} (hn : frame l nI = n) (hb : frame l bI = B) (hcn : c ≠ nI)
    (hcb : c ≠ bI) (hsp : B + n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) {T : ℕ}
    (hT : n * 20 + 10 ≤ T) :
    Ends lim P d (Stmt.for c (v nI) (.store (v bI +' v c) (k 0))) ⟨frame l, μ⟩ T
      (fun σ => σ = ⟨frame (setLocal l c n), wrote μ B (fun _ => 0) n⟩) := by
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  refine Ends.forScratch [] (fun j μ' => μ' = wrote μ B (fun _ => 0) j) n 6 wrote_zero.symm
    ?_ ?_ ?_ (by simp) (by simp) hnw (by light_time)
  · intro j loc' μ' hj hμ
    subst hμ
    simp only [refreshLocals]
    have r1 : frame (setLocal l c j) bI = B := by
      simp only [frame_setLocal, if_neg (Ne.symm hcb), hb]
    have r2 : frame (setLocal l c j) c = j := by
      simp only [frame_setLocal, if_pos]
    rw [sr2nhc_fr] at r1 r2
    have k1 : (B : ℤ) + j < lim.space := by exact_mod_cast (show B + j < lim.space by omega)
    refine Ends.storeTo (B + j) 0 ?_ (by light_side [r1, r2]) (by light_time)
    exact wrote_succ
  · intro loc' μ' h; rw [h]; rfl
  · intro j loc' μ' hj _
    simp only [refreshLocals]
    have r3 : frame (setLocal l c j) nI = n := by
      simp only [frame_setLocal, if_neg (Ne.symm hcn), hn]
    rw [sr2nhc_fr] at r3
    light_side [r3]

/-! ## The packer as a procedure -/

theorem sr2nhc_pack_meets {lim : Limits} {Prog : Program} {p dp numR numI numJ w pR pI pJ : ℕ}
    {inst : SrListInst numR numI numJ w} {eyMask : Fin numI → Fin numJ → Bool} {μ : ℕ → ℤ}
    (hp : Prog[p]? = some srPackRectReqDegBody)
    (csr : SrListCsr inst μ) {EY XO YO : ℕ}
    (hEY : ∀ (i : Fin numI) (j : Fin numJ), μ (EY + i.val * numJ + j.val) = if eyMask i j then 1 else 0)
    {nAC nAB nBC Q : ℕ} (hAC : nAC = 2 ^ pR) (hAB : nAB = 2 ^ pJ) (hBC : nBC = 2 ^ pI)
    (hQ : Q = 2 ^ w)
    (hR : numR ≤ nAC) (hJ : numJ ≤ nAB) (hI : numI ≤ nBC)
    (hsp_in : csr.T_TAB + numI * numJ ≤ lim.space ∧ csr.L_OFF + numR * numJ + 1 ≤ lim.space ∧
              csr.L_VAL + csr.lOff (numR * numJ) ≤ lim.space ∧ EY + numI * numJ ≤ lim.space)
    (hsp_X : XO + nAB * nAC * Q ≤ YO) (hsp_Y : YO + nBC * nAB * Q ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    (hbelow : csr.T_TAB + numI * numJ ≤ XO ∧ csr.L_OFF + numR * numJ + 1 ≤ XO ∧
      csr.L_VAL + csr.lOff (numR * numJ) ≤ XO ∧ EY + numI * numJ ≤ XO) :
    Meets lim Prog p dp
      [(numR : ℤ), numI, numJ, (nAC : ℤ), (nAB : ℤ), (nBC : ℤ),
        (Q : ℤ), csr.T_TAB, csr.L_OFF, csr.L_VAL, EY, XO, YO] μ
      (srPackRectReqDegSteps numR numI numJ nAC nAB nBC Q (csr.lOff (numR * numJ)))
      (fun _ μ' =>
        Seg μ' XO (srRectReqDegInst (pR : ℚ) (pI : ℚ) (pJ : ℚ) 1 1 inst eyMask 1 0 XO YO 0).X ∧
        Seg μ' YO (srRectReqDegInst (pR : ℚ) (pI : ℚ) (pJ : ℚ) 1 1 inst eyMask 1 0 XO YO 0).Y ∧
        ∀ a, a < XO → μ' a = μ a) := by
  have hd := sr2nhDims pR pJ pI
  subst hAC hAB hBC hQ
  refine Meets.of_body hp ?_
  have H := srPackRectReqDeg_ends (lim := lim) (Prog := Prog) (dp := dp) (M := 1) (t := 1) (Bd := 1)
    (PHI := 0) (X_OUT := XO) (Y_OUT := YO) (Z_OUT := 0) (EY_MASK := EY) (rExp := (pR : ℚ))
    (iExp := (pI : ℚ)) (jExp := (pJ : ℚ)) (eyMask := eyMask) csr hEY
    (by rw [hd]; simpa using hR) (by rw [hd]; simpa using hJ) (by rw [hd]; simpa using hI) hsp_in
    (by rw [hd]; simp only [pow_one]; omega) (by rw [hd]; simp only [pow_one]; omega) hsw hw1
    (by rw [hd]; simp only [pow_one]; intro a ha _; omega)
    (by rw [hd]; simp only [pow_one]; intro a ha _; omega)
  simp only [hd, pow_one] at H
  refine H.mono le_rfl ?_
  rintro σ ⟨-, hX, hY, hk⟩
  exact ⟨hX, hY, fun a ha => hk a (Or.inl ha) (Or.inl (by omega))⟩

/-! ## Clamped CSR addresses -/

theorem sr2nhc_lOff_le {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ numR * numJ) :
    csr.lOff a ≤ csr.lOff b := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    exact (ih (by omega) (by omega)).trans (csr.hlOff_mono _ (by omega))

/-- The CSR with `T_TAB`, `L_VAL` clamped to `≤ H` (they move only when their regions are
empty). -/
def sr2nhcCsr {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (H : ℕ) (hT : numI * numJ = 0 ∨ csr.T_TAB ≤ H)
    (hL : csr.lOff (numR * numJ) = 0 ∨ csr.L_VAL ≤ H) : SrListCsr inst μ :=
  { csr with
    T_TAB := min csr.T_TAB H
    L_VAL := min csr.L_VAL H
    hT := fun i j => by
      rcases hT with h | h
      · exfalso
        have : 0 < numI * numJ := Nat.mul_pos (by have := i.isLt; omega) (by have := j.isLt; omega)
        omega
      · rw [min_eq_left h]; exact csr.hT i j
    hl_sorted := fun v j p₁ p₂ h1 h2 h3 => by
      rcases hL with h | h
      · exfalso
        have hvj : v.val * numJ + j.val + 1 ≤ numR * numJ := by
          have := Nat.mul_le_mul_right numJ (show v.val + 1 ≤ numR from v.isLt)
          rw [Nat.add_mul, one_mul] at this; have := j.isLt; omega
        have := sr2nhc_lOff_le csr hvj le_rfl
        omega
      · rw [min_eq_left h]; exact csr.hl_sorted v j p₁ p₂ h1 h2 h3
    hl_mem_iff := fun v j l => by
      rcases hL with h | h
      · have hvj : v.val * numJ + j.val + 1 ≤ numR * numJ := by
          have := Nat.mul_le_mul_right numJ (show v.val + 1 ≤ numR from v.isLt)
          rw [Nat.add_mul, one_mul] at this; have := j.isLt; omega
        have h0 := sr2nhc_lOff_le csr hvj le_rfl
        rw [csr.hl_mem_iff v j l]
        constructor
        · rintro ⟨p, _, hp, _⟩; omega
        · rintro ⟨p, _, hp, _⟩; omega
      · rw [min_eq_left h]; exact csr.hl_mem_iff v j l }

/-! ## The core procedure -/

def sr2nhcBody (iPk iL iC : ℕ) : Stmt :=
  .set 9 (v 0) ;;
  .ite (v 1 <' v 9) (.set 9 (v 1)) .skip ;;
  .ite (v 2 <' v 9) (.set 9 (v 2)) .skip ;;
  .set 10 (k 1) ;; .set 11 (k 0) ;; .set 28 (k 2) ;; .set 29 (v 9 +' k 1) ;;
  sr2nhcDbl 12 9 10 11 28 29 ;;
  .set 13 (k 1) ;; sr2nhcDbl 12 0 13 27 10 0 ;;
  .set 14 (k 1) ;; sr2nhcDbl 12 1 14 27 10 1 ;;
  .set 15 (k 1) ;; sr2nhcDbl 12 2 15 27 10 2 ;;
  .set 16 (v 13 *' v 10) ;; .set 17 (v 14 *' v 10) ;; .set 18 (v 15 *' v 10) ;;
  .set 30 (v 4) ;; .ite (v 8 <' v 30) (.set 30 (v 8)) .skip ;;
  .set 31 (v 6) ;; .ite (v 8 <' v 31) (.set 31 (v 8)) .skip ;;
  .set 32 (v 7) ;; .ite (v 8 <' v 32) (.set 32 (v 8)) .skip ;;
  .set 19 (v 8 +' v 0 *' v 1 *' v 3) ;;
  .set 20 (v 19 +' v 18 *' v 16 *' v 3) ;;
  .set 21 (v 20 +' v 17 *' v 18 *' v 3) ;;
  .set 22 (v 21 +' v 16 *' v 17 *' v 3) ;;
  .set 23 (v 22 +' k 1) ;;
  .set 24 (v 23 +' v 10 *' v 10 *' v 3) ;;
  .set 25 (v 24 +' v 10 *' v 10 *' v 3) ;;
  .set 26 (v 25 +' v 10 *' v 10 *' (k 2 *' v 3 -' k 1)) ;;
  .call iPk [v 0, v 1, v 2, v 16, v 18, v 17, v 3, v 30, v 5, v 31, v 32, v 19, v 20] 27 ;;
  .set 33 (v 16 *' v 17 *' v 3) ;;
  Stmt.for 12 (v 33) (.store (v 21 +' v 12) (k 0)) ;;
  .store (v 22) (k 1) ;;
  .call iL [v 19, v 20, v 21, v 22, v 23, v 24, v 25, v 26, v 10, v 11, v 3, v 16, v 17, v 18,
    v 13, v 14, v 15] 27 ;;
  .call iC [v 21, v 17, v 8, v 0, v 1, v 3] 27 ;;
  .set 0 (k 0)

/-- The tile exponent: `2^τ ≤ max(min(numR, numI, numJ), 1) < 2^{τ+1}`. -/
def sr2nhTau (R I J : ℕ) : ℕ := Nat.log 2 (max (min (min R I) J) 1)

/-- Bound on the number of blocks along a side of size `n`. -/
def sr2nhcNb (n s : ℕ) : ℕ := 2 * n / s + 1

/-- Layout size above the output. -/
def sr2nhcLay (R I J Q : ℕ) : ℕ := 16 * ((R + 1) * (I + 1) * (J + 1)) * Q + 1

/-- Word bound of the core. -/
def sr2nhcW (R I J Q : ℕ) : ℕ := 64 * (R + I + J + 4) ^ 2 + 4 * Q

/-- Steps of the core. -/
def sr2nhcSteps (T_IP : List ℕ → ℕ) (R I J Q : ℕ) : ℕ :=
  let τ := sr2nhTau R I J
  let s := 2 ^ τ
  let bR := sr2nhcNb R s
  let bI := sr2nhcNb I s
  let bJ := sr2nhcNb J s
  80 * (R + I + J + 4) + 400 +
    srPackRectReqDegSteps R I J (bR * s) (bJ * s) (bI * s) Q (R * J * Q) +
    20 * (bR * s * (bI * s) * Q) + sr2nhlSteps T_IP s τ Q bR bI bJ + sr2nhgCopySteps R I Q

theorem sr2nhc_dbl_post {n e f kk : ℕ} (h1 : kk = 0 ∨ 1 * 2 ^ (kk - 1) * e < f)
    (h2 : kk = n ∨ f ≤ 1 * 2 ^ kk * e) (hn : f ≤ n + 1) (he : 1 ≤ e) :
    f ≤ 2 ^ kk * e ∧ (kk = 0 ∨ 2 ^ kk * e < 2 * f) := by
  refine ⟨?_, ?_⟩
  · rcases h2 with h2 | h2
    · rw [h2]
      have : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
      have : 2 ^ n ≤ 2 ^ n * e := Nat.le_mul_of_pos_right _ he
      omega
    · simpa using h2
  · rcases h1 with h1 | h1
    · left; exact h1
    · right
      rcases Nat.eq_zero_or_pos kk with h0 | h0
      · subst h0; simp at h1 ⊢; omega
      · obtain ⟨k', rfl⟩ : ∃ k', kk = k' + 1 := ⟨kk - 1, by omega⟩
        simp only [Nat.add_sub_cancel, one_mul] at h1
        rw [pow_succ]; nlinarith

theorem sr2nhc_lay_le {R I J Q s a b c : ℕ} (ha : a ≤ 2 * (R + 1)) (hb : b ≤ 2 * (I + 1))
    (hc : c ≤ 2 * (J + 1)) (hs : s ≤ R + 1) (hs' : s ≤ I + 1) :
    c * a * Q + b * c * Q + a * b * Q + 1 + s * s * Q + s * s * Q + s * s * (2 * Q - 1) ≤
      sr2nhcLay R I J Q := by
  unfold sr2nhcLay
  set P := (R + 1) * (I + 1) * (J + 1) with hP
  have h1 : c * a ≤ 4 * P := by
    have : c * a ≤ (2 * (J + 1)) * (2 * (R + 1)) := Nat.mul_le_mul hc ha
    have : (J + 1) * (R + 1) ≤ P := by
      rw [hP]; nlinarith
    nlinarith
  have h2 : b * c ≤ 4 * P := by
    have : b * c ≤ (2 * (I + 1)) * (2 * (J + 1)) := Nat.mul_le_mul hb hc
    have : (I + 1) * (J + 1) ≤ P := by rw [hP]; nlinarith
    nlinarith
  have h3 : a * b ≤ 4 * P := by
    have : a * b ≤ (2 * (R + 1)) * (2 * (I + 1)) := Nat.mul_le_mul ha hb
    have : (R + 1) * (I + 1) ≤ P := by rw [hP]; nlinarith
    nlinarith
  have h4 : s * s ≤ P := by
    have : s * s ≤ (R + 1) * (I + 1) := Nat.mul_le_mul hs hs'
    have : (R + 1) * (I + 1) ≤ P := by rw [hP]; nlinarith
    omega
  have e1 := Nat.mul_le_mul_right Q h1
  have e2 := Nat.mul_le_mul_right Q h2
  have e3 := Nat.mul_le_mul_right Q h3
  have e4 := Nat.mul_le_mul_right Q h4
  have e5 : s * s * (2 * Q - 1) ≤ 2 * (P * Q) := by
    have := Nat.mul_le_mul h4 (show 2 * Q - 1 ≤ 2 * Q by omega)
    nlinarith
  have : 16 * P * Q = 4 * P * Q + 4 * P * Q + 4 * P * Q + P * Q + P * Q + 2 * (P * Q) := by ring
  omega

theorem sr2nhc_lOff_tot {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) : csr.lOff (numR * numJ) ≤ numR * numJ * 2 ^ w := by
  have key : ∀ idx ≤ numR * numJ, csr.lOff idx ≤ idx * 2 ^ w := by
    intro idx
    induction idx with
    | zero => intro _; rw [csr.hlOff_zero]; simp
    | succ n ih =>
      intro hn
      have hJ : 0 < numJ := by
        rcases Nat.eq_zero_or_pos numJ with h | h
        · subst h; simp at hn
        · exact h
      have hv : n / numJ < numR := by
        rw [Nat.div_lt_iff_lt_mul hJ]; omega
      have hl := csr.hl_len ⟨n / numJ, hv⟩ ⟨n % numJ, Nat.mod_lt _ hJ⟩
      simp only at hl
      rw [Nat.div_add_mod' n numJ] at hl
      have := ih (by omega)
      have hm := csr.hlOff_mono n (by omega)
      rw [Nat.add_mul, one_mul]; omega
  exact key _ le_rfl

theorem sr2nhc_loop_mono {T_IP : List ℕ → ℕ} {s τ Q a a' b b' c c' : ℕ} (ha : a ≤ a') (hb : b ≤ b')
    (hc : c ≤ c') : sr2nhlSteps T_IP s τ Q a b c ≤ sr2nhlSteps T_IP s τ Q a' b' c' := by
  unfold sr2nhlSteps
  have h1 : a * b ≤ a' * b' := Nat.mul_le_mul ha hb
  have h2 : a * b * c ≤ a' * b' * c' := Nat.mul_le_mul h1 hc
  have h3 := Nat.mul_le_mul_right (sr2nhlTT T_IP s τ Q + 8) h2
  omega

theorem sr2nhc_pack_mono {R I J a a' b b' c c' Q t t' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c')
    (ht : t ≤ t') :
    srPackRectReqDegSteps R I J a b c Q t ≤ srPackRectReqDegSteps R I J a' b' c' Q t' := by
  unfold srPackRectReqDegSteps srPackRectReqDegXSteps srPackRectReqDegYSteps
  have h1 : b * a * Q ≤ b' * a' * Q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hb ha)
  have h2 : c * b * Q ≤ c' * b' * Q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hb)
  omega

set_option maxHeartbeats 40000000 in
theorem sr2nhc_meets {lim : Limits} {Prog : Program} {dp iC iF iIP iPk iL iCore : ℕ}
    {T_IP : List ℕ → ℕ} {need_IP : List ℕ → Need} {numR numI numJ w : ℕ}
    {inst : SrListInst numR numI numJ w} {eyMask : Fin numI → Fin numJ → Bool} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {EY H Q : ℕ} (hQ : Q = 2 ^ w)
    (hC : Prog[iC]? = some sr2nhgCopyBody) (hF : Prog[iF]? = some sr2nhgFoldBody)
    (hIP : SolvesN incProdTask Prog iIP T_IP need_IP)
    (hPk : Prog[iPk]? = some srPackRectReqDegBody) (hL : Prog[iL]? = some (sr2nhlBody iC iF iIP))
    (hCore : Prog[iCore]? = some (sr2nhcBody iPk iL iC))
    (hEY : ∀ (i : Fin numI) (j : Fin numJ),
      μ (EY + i.val * numJ + j.val) = if eyMask i j then 1 else 0)
    (hbelow : ∀ a, (sr2stIn csr a ∨ (EY ≤ a ∧ a < EY + numI * numJ)) → a < H)
    (hsp : H + numR * numI * Q + sr2nhcLay numR numI numJ Q +
      (need_IP (sr2nhlPars (sr2nhTau numR numI numJ) Q)).cells ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hW : (sr2nhcW numR numI numJ Q : ℤ) ≤ lim.word)
    (hNw : ((need_IP (sr2nhlPars (sr2nhTau numR numI numJ) Q)).word : ℤ) ≤ lim.word)
    (hdep : dp + 2 + (need_IP (sr2nhlPars (sr2nhTau numR numI numJ) Q)).depth ≤
      lim.depth) :
    Meets lim Prog iCore dp
      [(numR : ℤ), (numI : ℤ), (numJ : ℤ), (Q : ℤ), (csr.T_TAB : ℤ), (csr.L_OFF : ℤ),
        (csr.L_VAL : ℤ), (EY : ℤ), (H : ℤ)] μ
      (sr2nhcSteps T_IP numR numI numJ Q)
      (fun _ μ' =>
        (∀ (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)),
          μ' (H + (v.val * numI + i.val) * Q + d.val) = (srReqDegHist inst eyMask v i d : ℤ)) ∧
        ∀ a < H, μ' a = μ a) := by
  refine Meets.of_body hCore ?_
  unfold sr2nhcBody sr2nhcSteps
  dsimp only
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact Nat.one_le_two_pow
  generalize hτd : sr2nhTau numR numI numJ = τ at *
  have hWv := hW
  unfold sr2nhcW at hWv
  have wR : (numR : ℤ) + numI + numJ + 4 ≤ lim.word := by
    have : numR + numI + numJ + 4 ≤ 64 * (numR + numI + numJ + 4) ^ 2 + 4 * Q := by nlinarith
    have : ((numR + numI + numJ + 4 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast this) hWv
    push_cast at this; exact this
  have wR2 : 2 * ((numR : ℤ) + numI + numJ + 4) ≤ lim.word := by
    have : 2 * (numR + numI + numJ + 4) ≤ 64 * (numR + numI + numJ + 4) ^ 2 + 4 * Q := by nlinarith
    have : ((2 * (numR + numI + numJ + 4) : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast this) hWv
    push_cast at this; exact this
  refine Ends.setToThen (numR : ℤ) ?_ (by light_side) (by light_time)
  refine sr_next 6 (sr2nhc_min_ends (b := 1) (B := (numI : ℤ)) (by simp [frame]) (by omega) le_rfl)
    (by light_time) ?_
  rintro σ rfl
  refine sr_next 6 (sr2nhc_min_ends (b := 2) (B := (numJ : ℤ)) (by simp [frame]) (by omega) le_rfl)
    (by light_time) ?_
  rintro σ rfl
  rw [← Nat.cast_min, ← Nat.cast_min]
  generalize hm : min (min numR numI) numJ = m
  have hmR : m ≤ numR := by omega
  have hmI : m ≤ numI := by omega
  have hmJ : m ≤ numJ := by omega
  refine Ends.setToThen 1 ?_ (by light_side) (by light_time)
  refine Ends.setToThen 0 ?_ (by light_side) (by light_time)
  refine Ends.setToThen 2 ?_ (by light_side) (by light_time)
  refine Ends.setToThen ((m + 1 : ℕ) : ℤ) ?_ (by light_side) (by light_time)
  -- the tile side
  have wm : (((4 * (m + 1 + 1) * (2 + 1) + 2 * 1 * 2 + 0 + m + 2 : ℕ)) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hWv
    have : 4 * (m + 1 + 1) * (2 + 1) + 2 * 1 * 2 + 0 + m + 2 ≤
        64 * (numR + numI + numJ + 4) ^ 2 + 4 * Q := by nlinarith
    exact_mod_cast this
  refine sr_next (m * 40 + 10) (sr2nhc_dbl_ends (c := 12) (nI := 9) (x := 10) (z := 11) (eI := 28)
    (fI := 29) (n := m) (e := 2) (f := m + 1) (x0 := 1) (z0 := 0) (by omega) (by simp [frame])
    (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame]) le_rfl (by norm_num) wm
    le_rfl) (by light_time) ?_
  rintro σ ⟨τ', rfl, -, h1, h2⟩
  obtain ⟨p1, p2⟩ := sr2nhc_dbl_post h1 h2 (by omega) (by norm_num)
  have hτ' : τ' = τ := by
    rw [← hτd]; unfold sr2nhTau; rw [hm]; symm
    rcases p2 with p2 | p2
    · subst p2; apply Nat.log_eq_of_pow_le_of_lt_pow <;> simp <;> omega
    · apply Nat.log_eq_of_pow_le_of_lt_pow
      · exact le_max_of_le_left (by omega)
      · rw [pow_succ]; omega
  subst hτ'
  obtain ⟨s, hs⟩ : ∃ s, s = 2 ^ τ' := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by rw [hs]; exact Nat.one_le_two_pow
  have hsm : s ≤ max m 1 := by
    rcases p2 with p2 | p2
    · rw [hs, p2]; simp
    · rw [hs]; omega
  have hsm2 : m < 2 * s := by rw [hs]; omega
  unfold sr2nhcLoc
  simp only [one_mul, zero_add, ← hs]
  refine Ends.setToThen 1 ?_ (by light_side) (by light_time)
  have wkR : (((4 * (numR + 1) * (s + 1) + 2 * 1 * s + 0 + numR + 2 : ℕ)) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hWv
    have : s ≤ numR + 1 := by omega
    have : 4 * (numR + 1) * (s + 1) + 2 * 1 * s + 0 + numR + 2 ≤
        64 * (numR + numI + numJ + 4) ^ 2 + 4 * Q := by nlinarith
    exact_mod_cast this
  refine sr_next (numR * 40 + 10) (sr2nhc_dbl_ends (c := 12) (nI := 0) (x := 13) (z := 27) (eI := 10)
    (fI := 0) (n := numR) (e := s) (f := numR) (x0 := 1) (z0 := 0) (by omega) (by simp [frame])
    (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame]) le_rfl hs1 wkR
    le_rfl) (by light_time) ?_
  rintro σ ⟨kR, rfl, hkRle, h1, h2⟩
  obtain ⟨q1, q2⟩ := sr2nhc_dbl_post h1 h2 (Nat.le_succ _) hs1
  obtain ⟨nRb, hnRb⟩ : ∃ nRb, nRb = 2 ^ kR := ⟨_, rfl⟩
  have hnRb1 : numR ≤ nRb * s := by rw [hnRb]; exact q1
  have hnRb2 : nRb ≤ sr2nhcNb numR s := by
    unfold sr2nhcNb
    rcases q2 with q2 | q2
    · rw [hnRb, q2]; simp
    · have : nRb ≤ 2 * numR / s := by
        rw [Nat.le_div_iff_mul_le (by omega)]; rw [hnRb]; omega
      omega
  have hnRb3 : nRb * s ≤ 2 * (numR + 1) := by
    rcases q2 with q2 | q2
    · rw [hnRb, q2]; simp; omega
    · rw [hnRb]; omega
  have hnRb0 : 1 ≤ nRb := by rw [hnRb]; exact Nat.one_le_two_pow
  unfold sr2nhcLoc
  simp only [one_mul, ← hnRb]
  refine Ends.setToThen 1 ?_ (by light_side) (by light_time)
  have wkI : (((4 * (numI + 1) * (s + 1) + 2 * 1 * s + kR + numI + 2 : ℕ)) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hWv
    have : s ≤ numI + 1 := by omega
    have : 4 * (numI + 1) * (s + 1) + 2 * 1 * s + kR + numI + 2 ≤
        64 * (numR + numI + numJ + 4) ^ 2 + 4 * Q := by nlinarith
    exact_mod_cast this
  refine sr_next (numI * 40 + 10) (sr2nhc_dbl_ends (c := 12) (nI := 1) (x := 14) (z := 27) (eI := 10)
    (fI := 1) (n := numI) (e := s) (f := numI) (x0 := 1) (z0 := kR) (by omega) (by simp [frame])
    (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame]) le_rfl hs1 wkI
    le_rfl) (by light_time) ?_
  rintro σ ⟨kI, rfl, hkIle, h1, h2⟩
  obtain ⟨q1, q2⟩ := sr2nhc_dbl_post h1 h2 (Nat.le_succ _) hs1
  obtain ⟨nIb, hnIb⟩ : ∃ nIb, nIb = 2 ^ kI := ⟨_, rfl⟩
  have hnIb1 : numI ≤ nIb * s := by rw [hnIb]; exact q1
  have hnIb2 : nIb ≤ sr2nhcNb numI s := by
    unfold sr2nhcNb
    rcases q2 with q2 | q2
    · rw [hnIb, q2]; simp
    · have : nIb ≤ 2 * numI / s := by
        rw [Nat.le_div_iff_mul_le (by omega)]; rw [hnIb]; omega
      omega
  have hnIb3 : nIb * s ≤ 2 * (numI + 1) := by
    rcases q2 with q2 | q2
    · rw [hnIb, q2]; simp; omega
    · rw [hnIb]; omega
  have hnIb0 : 1 ≤ nIb := by rw [hnIb]; exact Nat.one_le_two_pow
  unfold sr2nhcLoc
  simp only [one_mul, ← hnIb]
  refine Ends.setToThen 1 ?_ (by light_side) (by light_time)
  have wkJ : (((4 * (numJ + 1) * (s + 1) + 2 * 1 * s + (kR + kI) + numJ + 2 : ℕ)) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hWv
    have : s ≤ numJ + 1 := by omega
    have : 4 * (numJ + 1) * (s + 1) + 2 * 1 * s + (kR + kI) + numJ + 2 ≤
        64 * (numR + numI + numJ + 4) ^ 2 + 4 * Q := by nlinarith
    exact_mod_cast this
  refine sr_next (numJ * 40 + 10) (sr2nhc_dbl_ends (c := 12) (nI := 2) (x := 15) (z := 27) (eI := 10)
    (fI := 2) (n := numJ) (e := s) (f := numJ) (x0 := 1) (z0 := kR + kI) (by omega) (by simp [frame])
    (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame]) le_rfl hs1 wkJ
    le_rfl) (by light_time) ?_
  rintro σ ⟨kJ, rfl, hkJle, h1, h2⟩
  obtain ⟨q1, q2⟩ := sr2nhc_dbl_post h1 h2 (Nat.le_succ _) hs1
  obtain ⟨nJb, hnJb⟩ : ∃ nJb, nJb = 2 ^ kJ := ⟨_, rfl⟩
  have hnJb1 : numJ ≤ nJb * s := by rw [hnJb]; exact q1
  have hnJb2 : nJb ≤ sr2nhcNb numJ s := by
    unfold sr2nhcNb
    rcases q2 with q2 | q2
    · rw [hnJb, q2]; simp
    · have : nJb ≤ 2 * numJ / s := by
        rw [Nat.le_div_iff_mul_le (by omega)]; rw [hnJb]; omega
      omega
  have hnJb3 : nJb * s ≤ 2 * (numJ + 1) := by
    rcases q2 with q2 | q2
    · rw [hnJb, q2]; simp; omega
    · rw [hnJb]; omega
  have hnJb0 : 1 ≤ nJb := by rw [hnJb]; exact Nat.one_le_two_pow
  unfold sr2nhcLoc
  simp only [one_mul, ← hnJb]
  -- padded sizes
  obtain ⟨nRp, hnRp⟩ : ∃ x, x = nRb * s := ⟨_, rfl⟩
  obtain ⟨nIp, hnIp⟩ : ∃ x, x = nIb * s := ⟨_, rfl⟩
  obtain ⟨nJp, hnJp⟩ : ∃ x, x = nJb * s := ⟨_, rfl⟩
  have hsR : s ≤ numR + 1 := by omega
  have hsI : s ≤ numI + 1 := by omega
  have hsJ : s ≤ numJ + 1 := by omega
  have hRp2 : nRp ≤ 2 * (numR + 1) := by omega
  have hIp2 : nIp ≤ 2 * (numI + 1) := by omega
  have hJp2 : nJp ≤ 2 * (numJ + 1) := by omega
  have zRp : (nRb : ℤ) * s ≤ lim.word := by
    have h := hnRp ▸ hRp2
    have : ((nRb * s : ℕ) : ℤ) ≤ 2 * (numR + 1) := by exact_mod_cast h
    push_cast at this; omega
  have zIp : (nIb : ℤ) * s ≤ lim.word := by
    have h := hnIp ▸ hIp2
    have : ((nIb * s : ℕ) : ℤ) ≤ 2 * (numI + 1) := by exact_mod_cast h
    push_cast at this; omega
  have zJp : (nJb : ℤ) * s ≤ lim.word := by
    have h := hnJp ▸ hJp2
    have : ((nJb * s : ℕ) : ℤ) ≤ 2 * (numJ + 1) := by exact_mod_cast h
    push_cast at this; omega
  have z0Rp : (0 : ℤ) ≤ (nRb : ℤ) * s := by positivity
  have z0Ip : (0 : ℤ) ≤ (nIb : ℤ) * s := by positivity
  have z0Jp : (0 : ℤ) ≤ (nJb : ℤ) * s := by positivity
  refine Ends.setToThen (nRp : ℤ) ?_ (by light_side [hnRp]) (by light_time)
  refine Ends.setToThen (nIp : ℤ) ?_ (by light_side [hnIp]) (by light_time)
  refine Ends.setToThen (nJp : ℤ) ?_ (by light_side [hnJp]) (by light_time)
  -- clamped addresses
  have bT : min csr.T_TAB H + numI * numJ ≤ H := by
    rcases Nat.eq_zero_or_pos (numI * numJ) with h | h
    · rw [h]; omega
    · have := hbelow (csr.T_TAB + numI * numJ - 1) (Or.inl (Or.inl ⟨by omega, by omega⟩))
      omega
  have bLO : csr.L_OFF + numR * numJ + 1 ≤ H := by
    have := hbelow (csr.L_OFF + numR * numJ)
      (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
    omega
  have bLV : min csr.L_VAL H + csr.lOff (numR * numJ) ≤ H := by
    rcases Nat.eq_zero_or_pos (csr.lOff (numR * numJ)) with h | h
    · rw [h]; omega
    · have := hbelow (csr.L_VAL + csr.lOff (numR * numJ) - 1)
        (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))))
      omega
  have bEY : min EY H + numI * numJ ≤ H := by
    rcases Nat.eq_zero_or_pos (numI * numJ) with h | h
    · rw [h]; omega
    · have := hbelow (EY + numI * numJ - 1) (Or.inr ⟨by omega, by omega⟩)
      omega
  have cT : numI * numJ = 0 ∨ csr.T_TAB ≤ H := by
    rcases Nat.eq_zero_or_pos (numI * numJ) with h | h
    · left; exact h
    · right; have := bT; rw [min_def] at this; split_ifs at this <;> omega
  have cL : csr.lOff (numR * numJ) = 0 ∨ csr.L_VAL ≤ H := by
    rcases Nat.eq_zero_or_pos (csr.lOff (numR * numJ)) with h | h
    · left; exact h
    · right; have := bLV; rw [min_def] at this; split_ifs at this <;> omega
  have hEY' : ∀ (i : Fin numI) (j : Fin numJ),
      μ (min EY H + i.val * numJ + j.val) = if eyMask i j then 1 else 0 := by
    intro i j
    have : 0 < numI * numJ := Nat.mul_pos (by have := i.isLt; omega) (by have := j.isLt; omega)
    rw [min_eq_left (by omega)]; exact hEY i j
  set csr' := sr2nhcCsr csr H cT cL with hcsr'
  refine Ends.setToThen (csr.T_TAB : ℤ) ?_ (by light_side) (by light_time)
  refine sr_next 6 (sr2nhc_min_ends (b := 8) (B := (H : ℤ)) (by simp [frame]) (by omega) le_rfl)
    (by light_time) ?_
  rintro σ rfl
  refine Ends.setToThen (csr.L_VAL : ℤ) ?_ (by light_side) (by light_time)
  refine sr_next 6 (sr2nhc_min_ends (b := 8) (B := (H : ℤ)) (by simp [frame]) (by omega) le_rfl)
    (by light_time) ?_
  rintro σ rfl
  refine Ends.setToThen (EY : ℤ) ?_ (by light_side) (by light_time)
  refine sr_next 6 (sr2nhc_min_ends (b := 8) (B := (H : ℤ)) (by simp [frame]) (by omega) le_rfl)
    (by light_time) ?_
  rintro σ rfl
  rw [← Nat.cast_min, ← Nat.cast_min, ← Nat.cast_min]
  -- the layout
  obtain ⟨DX, hDX⟩ : ∃ x, x = H + numR * numI * Q := ⟨_, rfl⟩
  obtain ⟨DY, hDY⟩ : ∃ x, x = DX + nJp * nRp * Q := ⟨_, rfl⟩
  obtain ⟨HP, hHP⟩ : ∃ x, x = DY + nIp * nJp * Q := ⟨_, rfl⟩
  obtain ⟨PHI, hPHI⟩ : ∃ x, x = HP + nRp * nIp * Q := ⟨_, rfl⟩
  obtain ⟨XT, hXT⟩ : ∃ x, x = PHI + 1 := ⟨_, rfl⟩
  obtain ⟨YT, hYT⟩ : ∃ x, x = XT + s * s * Q := ⟨_, rfl⟩
  obtain ⟨ZT, hZT⟩ : ∃ x, x = YT + s * s * Q := ⟨_, rfl⟩
  obtain ⟨FR2, hFR2⟩ : ∃ x, x = ZT + s * s * (2 * Q - 1) := ⟨_, rfl⟩
  have hlay := sr2nhc_lay_le (Q := Q) hRp2 hIp2 hJp2 hsR hsI
  have hFR : FR2 + (need_IP (sr2nhlPars τ' Q)).cells ≤ lim.space := by omega
  have zw : ∀ x : ℕ, x ≤ FR2 → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast (show x ≤ lim.space by omega)) hsw
  have a1 : numR * numI ≤ numR * numI * Q := Nat.le_mul_of_pos_right _ hQ1
  have a2 : nJp * nRp ≤ nJp * nRp * Q := Nat.le_mul_of_pos_right _ hQ1
  have a3 : nIp * nJp ≤ nIp * nJp * Q := Nat.le_mul_of_pos_right _ hQ1
  have a4 : nRp * nIp ≤ nRp * nIp * Q := Nat.le_mul_of_pos_right _ hQ1
  have a5 : s * s ≤ s * s * Q := Nat.le_mul_of_pos_right _ hQ1
  have a6 : 2 * Q - 1 ≤ s * s * (2 * Q - 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos hs1 hs1)
  have a7 : s ≤ s * s := Nat.le_mul_of_pos_left _ hs1
  have f1 := zw (numR * numI) (by omega)
  have f2 := zw (numR * numI * Q) (by omega)
  have f3 := zw DX (by omega)
  have f4 := zw (nJp * nRp) (by omega)
  have f5 := zw (nJp * nRp * Q) (by omega)
  have f6 := zw DY (by omega)
  have f7 := zw (nIp * nJp) (by omega)
  have f8 := zw (nIp * nJp * Q) (by omega)
  have f9 := zw HP (by omega)
  have f10 := zw (nRp * nIp) (by omega)
  have f11 := zw (nRp * nIp * Q) (by omega)
  have f12 := zw PHI (by omega)
  have f13 := zw XT (by omega)
  have f14 := zw (s * s) (by omega)
  have f15 := zw (s * s * Q) (by omega)
  have f16 := zw YT (by omega)
  have f17 := zw ZT (by omega)
  have f18 := zw (s * s * (2 * Q - 1)) (by omega)
  have f19 := zw FR2 le_rfl
  have f20 := zw (2 * Q - 1) (by omega)
  have hQw : ((2 * Q : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show 2 * Q ≤
    64 * (numR + numI + numJ + 4) ^ 2 + 4 * Q by omega)) hWv
  have c2Q : ((2 * Q - 1 : ℕ) : ℤ) = 2 * (Q : ℤ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * Q)]; ring
  push_cast at f1 f2 f4 f5 f7 f8 f10 f11 f14 f15 hQw
  push_cast at f18
  rw [c2Q] at f18 f20
  have hDXz : (DX : ℤ) = H + numR * numI * Q := by rw [hDX]; push_cast; ring
  have hDYz : (DY : ℤ) = DX + nJp * nRp * Q := by rw [hDY]; push_cast; ring
  have hHPz : (HP : ℤ) = DY + nIp * nJp * Q := by rw [hHP]; push_cast; ring
  have hPHIz : (PHI : ℤ) = HP + nRp * nIp * Q := by rw [hPHI]; push_cast; ring
  have hXTz : (XT : ℤ) = PHI + 1 := by rw [hXT]; push_cast; ring
  have hYTz : (YT : ℤ) = XT + s * s * Q := by rw [hYT]; push_cast; ring
  have hZTz : (ZT : ℤ) = YT + s * s * Q := by rw [hZT]; push_cast; ring
  have hFR2z : (FR2 : ℤ) = ZT + s * s * (2 * Q - 1) := by rw [hFR2]; push_cast; rw [c2Q]
  have p1 : (0 : ℤ) ≤ (numR : ℤ) * numI := by positivity
  have p2 : (0 : ℤ) ≤ (numR : ℤ) * numI * Q := by positivity
  have p3 : (0 : ℤ) ≤ (nJp : ℤ) * nRp := by positivity
  have p4 : (0 : ℤ) ≤ (nJp : ℤ) * nRp * Q := by positivity
  have p5 : (0 : ℤ) ≤ (nIp : ℤ) * nJp := by positivity
  have p6 : (0 : ℤ) ≤ (nIp : ℤ) * nJp * Q := by positivity
  have p7 : (0 : ℤ) ≤ (nRp : ℤ) * nIp := by positivity
  have p8 : (0 : ℤ) ≤ (nRp : ℤ) * nIp * Q := by positivity
  have p9 : (0 : ℤ) ≤ (s : ℤ) * s := by positivity
  have p10 : (0 : ℤ) ≤ (s : ℤ) * s * Q := by positivity
  have p11 : (0 : ℤ) ≤ (s : ℤ) * s * (2 * Q - 1) := by
    have : (0 : ℤ) ≤ 2 * (Q : ℤ) - 1 := by omega
    positivity
  refine Ends.setToThen (DX : ℤ) ?_ (by light_side [hDXz]) (by light_time)
  refine Ends.setToThen (DY : ℤ) ?_ (by light_side [hDYz]) (by light_time)
  refine Ends.setToThen (HP : ℤ) ?_ (by light_side [hHPz]) (by light_time)
  refine Ends.setToThen (PHI : ℤ) ?_ (by light_side [hPHIz]) (by light_time)
  refine Ends.setToThen (XT : ℤ) ?_ (by light_side [hXTz]) (by light_time)
  refine Ends.setToThen (YT : ℤ) ?_ (by light_side [hYTz]) (by light_time)
  refine Ends.setToThen (ZT : ℤ) ?_ (by light_side [hZTz]) (by light_time)
  refine Ends.setToThen (FR2 : ℤ) ?_ (by light_side [hFR2z]) (by light_time)
  -- packing
  have hT' : csr'.T_TAB = min csr.T_TAB H := rfl
  have hLV' : csr'.L_VAL = min csr.L_VAL H := rfl
  have hLO' : csr'.L_OFF = csr.L_OFF := rfl
  have hlOff' : csr'.lOff = csr.lOff := rfl
  have hHDX : H ≤ DX := by omega
  have hpk := sr2nhc_pack_meets (dp := dp + 1) (pR := kR + τ') (pJ := kJ + τ') (pI := kI + τ')
    (eyMask := eyMask) hPk csr' (EY := min EY H) (XO := DX) (YO := DY) hEY' (nAC := nRp)
    (nAB := nJp) (nBC := nIp) (Q := Q) (by rw [hnRp, hnRb, hs, pow_add])
    (by rw [hnJp, hnJb, hs, pow_add]) (by rw [hnIp, hnIb, hs, pow_add]) hQ (by omega) (by omega)
    (by omega) ⟨by rw [hT']; omega, by rw [hLO']; omega, by rw [hLV', hlOff']; omega, by omega⟩
    (by omega) (by omega) hsw (by omega)
    ⟨by rw [hT']; omega, by rw [hLO']; omega, by rw [hLV', hlOff']; omega, by omega⟩
  have hpk2 := Meets.mono hpk (T' := srPackRectReqDegSteps numR numI numJ (sr2nhcNb numR s * s)
      (sr2nhcNb numJ s * s) (sr2nhcNb numI s * s) Q (numR * numJ * Q))
    (sr2nhc_pack_mono (hnRp ▸ Nat.mul_le_mul_right _ hnRb2) (hnJp ▸ Nat.mul_le_mul_right _ hnJb2)
      (hnIp ▸ Nat.mul_le_mul_right _ hnIb2) (by rw [hlOff', hQ]; exact sr2nhc_lOff_tot csr))
    (fun _ _ h => h)
  refine Ends.callToThen hpk2 ?_ (by light_side [hT', hLV', hLO']) (by omega) (by light_time)
  rintro r1 μ1 ⟨hsegX, hsegY, hk1⟩
  -- zero the padded histogram
  have hzb : nRp * nIp * Q ≤ sr2nhcNb numR s * s * (sr2nhcNb numI s * s) * Q := by
    apply Nat.mul_le_mul_right
    exact Nat.mul_le_mul (hnRp ▸ Nat.mul_le_mul_right _ hnRb2) (hnIp ▸ Nat.mul_le_mul_right _ hnIb2)
  refine Ends.setToThen ((nRp * nIp * Q : ℕ) : ℤ) ?_ (by light_side) (by light_time)
  refine sr_next (nRp * nIp * Q * 20 + 10) (sr2nhc_zero_ends (c := 12) (nI := 33) (bI := 21)
    (n := nRp * nIp * Q) (B := HP) (μ := μ1) (by simp [frame]) (by simp [frame]) (by omega) (by omega)
    (by omega) hsw le_rfl) (by light_time) ?_
  rintro σ rfl
  -- PHI := 1
  have kPHI : (PHI : ℤ) < lim.space := by exact_mod_cast (show PHI < lim.space by omega)
  refine Ends.storeToThen PHI 1 ?_ (by light_side) (by light_time)
  set μL := Function.update (wrote μ1 HP (fun _ => 0) (nRp * nIp * Q)) PHI 1 with hμLd
  -- the tile loops
  have hdims := sr2nhDims (kR + τ') (kJ + τ') (kI + τ')
  have hAC1 : (incMixDims [IncFactor.dense ((kR + τ' : ℕ) : ℚ) ((kJ + τ' : ℕ) : ℚ)
      ((kI + τ' : ℕ) : ℚ) 1] 1).AC ^ 1 = nRp := by
    rw [hdims, pow_one, hnRp, hnRb, hs, ← pow_add]
  have hAB1 : (incMixDims [IncFactor.dense ((kR + τ' : ℕ) : ℚ) ((kJ + τ' : ℕ) : ℚ)
      ((kI + τ' : ℕ) : ℚ) 1] 1).AB ^ 1 = nJp := by
    rw [hdims, pow_one, hnJp, hnJb, hs, ← pow_add]
  have hBC1 : (incMixDims [IncFactor.dense ((kR + τ' : ℕ) : ℚ) ((kJ + τ' : ℕ) : ℚ)
      ((kI + τ' : ℕ) : ℚ) 1] 1).BC ^ 1 = nIp := by
    rw [hdims, pow_one, hnIp, hnIb, hs, ← pow_add]
  have hμL : ∀ a, a < HP → μL a = μ1 a := by
    intro a ha
    rw [hμLd, Function.update_of_ne (by omega), wrote_rest (by unfold Outside; left; omega)]
  have hXlen : (srRectReqDegInst ((kR + τ' : ℕ) : ℚ) ((kI + τ' : ℕ) : ℚ) ((kJ + τ' : ℕ) : ℚ) 1 1 inst
      eyMask 1 0 DX DY 0).X.length = nJp * nRp * Q := by
    simp only [srRectReqDegInst, List.length_map, List.length_range]
    rw [hAB1, hAC1, hQ]
  have hYlen : (srRectReqDegInst ((kR + τ' : ℕ) : ℚ) ((kI + τ' : ℕ) : ℚ) ((kJ + τ' : ℕ) : ℚ) 1 1 inst
      eyMask 1 0 DX DY 0).Y.length = nIp * nJp * Q := by
    simp only [srRectReqDegInst, List.length_map, List.length_range]
    rw [hBC1, hAB1, hQ]
  have hDXv : ∀ v < nRp, ∀ j < nJp, ∀ e < Q, μL (DX + ((j * nRp + v) * Q + e)) =
      if h : v < numR ∧ j < numJ then
        (if (-(e : ZMod (2 ^ w))) ∈ inst.L ⟨v, h.1⟩ ⟨j, h.2⟩ then 1 else 0) else 0 := by
    intro v hv j hj e he
    have hlt : (j * nRp + v) * Q + e < nJp * nRp * Q := by
      have := Nat.mul_le_mul_right nRp (show j + 1 ≤ nJp by omega)
      have := Nat.mul_le_mul_right Q (show j * nRp + v + 1 ≤ nJp * nRp by
        rw [Nat.add_mul, one_mul] at this; omega)
      rw [Nat.add_mul, one_mul] at this; omega
    have g := sr2nh_packX_getD ((kR + τ' : ℕ) : ℚ) ((kI + τ' : ℕ) : ℚ) ((kJ + τ' : ℕ) : ℚ) 1 1 inst
      eyMask 1 0 DX DY 0 (v := v) (j := j) (e := e) (by rw [hAC1]; exact hv) (by rw [hAB1]; exact hj)
      (by rw [← hQ]; exact he)
    rw [hAC1] at g
    rw [hμL _ (by omega), hsegX.getD (by rw [hXlen]; exact hlt) 0, hQ]
    exact g
  have hDYv : ∀ i < nIp, ∀ j < nJp, ∀ e < Q, μL (DY + ((i * nJp + j) * Q + e)) =
      if h : i < numI ∧ j < numJ then
        (if eyMask ⟨i, h.1⟩ ⟨j, h.2⟩ = true ∧ (inst.T ⟨i, h.1⟩ ⟨j, h.2⟩).val = e then 1 else 0)
      else 0 := by
    intro i hi j hj e he
    have hlt : (i * nJp + j) * Q + e < nIp * nJp * Q := by
      have := Nat.mul_le_mul_right nJp (show i + 1 ≤ nIp by omega)
      have := Nat.mul_le_mul_right Q (show i * nJp + j + 1 ≤ nIp * nJp by
        rw [Nat.add_mul, one_mul] at this; omega)
      rw [Nat.add_mul, one_mul] at this; omega
    have g := sr2nh_packY_getD ((kR + τ' : ℕ) : ℚ) ((kI + τ' : ℕ) : ℚ) ((kJ + τ' : ℕ) : ℚ) 1 1 inst
      eyMask 1 0 DX DY 0 (i := i) (j := j) (e := e) (by rw [hAB1]; exact hj) (by rw [hBC1]; exact hi)
      (by rw [← hQ]; exact he)
    rw [hAB1] at g
    rw [hμL _ (by omega), hsegY.getD (by rw [hYlen]; exact hlt) 0, hQ]
    exact g
  have hHP0 : ∀ v < nRp, ∀ i < nIp, ∀ d < Q, μL (HP + ((v * nIp + i) * Q + d)) = 0 := by
    intro v hv i hi d hd
    have hlt : (v * nIp + i) * Q + d < nRp * nIp * Q := by
      have := Nat.mul_le_mul_right nIp (show v + 1 ≤ nRp by omega)
      have := Nat.mul_le_mul_right Q (show v * nIp + i + 1 ≤ nRp * nIp by
        rw [Nat.add_mul, one_mul] at this; omega)
      rw [Nat.add_mul, one_mul] at this; omega
    rw [hμLd, Function.update_of_ne (by omega), wrote_done hlt]
  have hPHI1 : μL PHI = 1 := by rw [hμLd, Function.update_self]
  have hτs : τ' < s := by rw [hs]; exact Nat.lt_two_pow_self
  have bRb : nRb ≤ nRp := hnRp ▸ Nat.le_mul_of_pos_right _ hs1
  have bIb : nIb ≤ nIp := hnIp ▸ Nat.le_mul_of_pos_right _ hs1
  have bJb : nJb ≤ nJp := hnJp ▸ Nat.le_mul_of_pos_right _ hs1
  have bRp1 : 1 ≤ nRp := hnRp ▸ Nat.mul_pos hnRb0 hs1
  have Hy : Sr2nhlHyp lim Prog (dp + 1) iC iF iIP T_IP need_IP inst eyMask μL DX DY HP PHI XT YT ZT
      FR2 s τ' Q nRp nIp nJp nRb nIb nJb :=
    { hC := hC, hF := hF, hIP := hIP, hs := hs, hQ := hQ, hRp := hnRp, hIp := hnIp, hJp := hnJp,
      hR := by omega, hI := by omega, hJ := by omega, hDX := hDXv, hDY := hDYv, hHP := hHP0,
      hPHI := hPHI1,
      l1 := le_of_eq (by rw [hDY]; ring), l2 := le_of_eq (by rw [hHP]; ring),
      l3 := by omega, l4 := by omega, l5 := le_of_eq (by rw [hYT]; ring),
      l6 := le_of_eq (by rw [hZT]; ring), l7 := by omega,
      need := ⟨hNw, hFR, hsw, by omega⟩, hJw := by omega, hQw := by push_cast; exact hQw,
      hbw := ⟨by omega, by omega, by omega, by omega, by omega⟩ }
  have hlp := Meets.mono (sr2nhl_meets Hy hL)
    (T' := sr2nhlSteps T_IP s τ' Q (sr2nhcNb numR s) (sr2nhcNb numI s) (sr2nhcNb numJ s))
    (sr2nhc_loop_mono hnRb2 hnIb2 hnJb2) (fun _ _ h => h)
  refine Ends.callToThen hlp ?_ (by light_side) (by omega) (by light_time)
  rintro r2 μ2 ⟨-, hInv⟩
  -- the final copy
  have hsS : HP + ((numR - 1) * nIp + numI) * Q ≤ lim.space := by
    have : (numR - 1) * nIp + numI ≤ nRp * nIp := by
      rcases Nat.eq_zero_or_pos numR with h0 | h0
      · rw [h0]; simp only [Nat.zero_sub, zero_mul, zero_add]
        exact le_trans (by omega) (Nat.le_mul_of_pos_left nIp bRp1)
      · have e : (numR - 1) * nIp + nIp = numR * nIp := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h0]
        have : numR * nIp ≤ nRp * nIp := Nat.mul_le_mul_right _ (by omega)
        omega
    have := Nat.mul_le_mul_right Q this
    omega
  have hcp := sr2nhgCopy_meets (d := dp + 1) (src := HP) (SA := nIp) (dst := H) (n1 := numR)
    (n2 := numI) (Q := Q) (μ := μ2) hC (by omega) hsS
    (by rw [← Nat.mul_assoc]; omega) (Or.inr (by rw [← Nat.mul_assoc]; omega)) hsw (by omega)
  refine Ends.callToThen hcp ?_ (by light_side) (by omega) (by light_time)
  rintro r3 μ3 ⟨-, hμ3⟩
  refine Ends.setLast ⟨fun v i d => ?_, fun a ha => ?_⟩ (by light_side) (by light_time)
  · show μ3 _ = _
    have hd : d.val < Q := by rw [hQ]; exact ZMod.val_lt d
    rw [hμ3, Nat.add_assoc, sr2nhgCopy_at μ2 v.isLt i.isLt hd]
    exact sr2nhl_hist (by omega) hQ hnRp (by omega) (by omega) (by omega) hInv v i d
  · show μ3 a = μ a
    rw [hμ3, wrote_rest (by unfold Outside; left; omega), hInv.1 a (by omega) (Or.inl (by omega)),
      hμL a (by omega), hk1 a (by omega)]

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
# S1a-H: cost of the tiled histogram (`ModSr2StepNodeHistCost`)

The incidence-product time in reals at the tile parameters, and the combinatorial bound of
`sr2nhcSteps`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The incidence-product rate at the tile parameters `sr2nhlPars τ Q`. -/
theorem sr2nhk_ip {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Program) (entry : ℕ) (T : List ℕ → ℕ) (need : List ℕ → Need),
      SolvesN incProdTask P entry T need ∧ PolyNeedN need ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ τ Q : ℕ, (T (sr2nhlPars τ Q) : ℝ) ≤
        C * (2 : ℝ) ^ ((τ : ℝ) * (9 / 4 + ε)) * ((Q : ℝ) + 1) ^ (1 + ε) := by
  obtain ⟨P, entry, T, need, hS, hN, hT⟩ := srRectHistIncRate_done 1 1 1 1 one_pos one_pos one_pos ε hε
  obtain ⟨C, hC⟩ := hT ([IncFactor.dense 1 1 1 1], 1) (by simp) 0
  refine ⟨P, entry, T, need, hS, hN, max C 0, le_max_right _ _, fun τ Q => ?_⟩
  have h := hC τ Q 1 (by simp)
  have hpars : [(incMixDims [IncFactor.dense 1 1 1 1] 1).BC, (incMixDims [IncFactor.dense 1 1 1 1] 1).AB,
      (incMixDims [IncFactor.dense 1 1 1 1] 1).AC, (incMixDims [IncFactor.dense 1 1 1 1] 1).ACU,
      (incMixDims [IncFactor.dense 1 1 1 1] 1).ABU, (incMixDims [IncFactor.dense 1 1 1 1] 1).CU, τ, Q,
      1, incSize (incMixDims [IncFactor.dense 1 1 1 1] 1) τ Q] ++
      incUsPars (incMixUs [IncFactor.dense 1 1 1 1] 1) = sr2nhlPars τ Q := by
    rw [sr2nhDims1]
    simp [sr2nhlPars, incMixUs, IncFactor.dims1, IncFactor.mult, incDimsPow, incMixDims, incDimsMul]
  have hprice : incMixPrice [IncFactor.dense 1 1 1 1] = 9 / 4 := by
    simp [incMixPrice, IncFactor.price, matrixCurve_one]
  rw [hpars, hprice] at h
  simp only [one_mul, Nat.cast_id] at h
  refine h.trans ?_
  gcongr
  exact le_max_left _ _

/-- Size facts of the tile side. -/
theorem sr2nhk_side (R I J : ℕ) :
    1 ≤ 2 ^ sr2nhTau R I J ∧ 2 ^ sr2nhTau R I J ≤ min (min R I) J + 1 ∧
      min (min R I) J + 1 ≤ 2 * 2 ^ sr2nhTau R I J := by
  unfold sr2nhTau
  have h1 := Nat.pow_log_le_self 2 (show max (min (min R I) J) 1 ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) (max (min (min R I) J) 1)
  rw [pow_succ] at h2
  refine ⟨Nat.one_le_two_pow, by omega, by omega⟩

theorem sr2nhk_nb {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n + 1) : sr2nhcNb n s * s ≤ 3 * (n + 1) := by
  unfold sr2nhcNb
  have := Nat.div_mul_le_self (2 * n) s
  rw [Nat.add_mul, one_mul]; omega

/-- The natural-number part of the cost: all but the products, the loop work, the products. -/
theorem sr2nhk_nat (T_IP : List ℕ → ℕ) (R I J Q : ℕ) :
    let τ := sr2nhTau R I J
    let s := 2 ^ τ
    let bR := sr2nhcNb R s
    let bI := sr2nhcNb I s
    let bJ := sr2nhcNb J s
    ∃ A L : ℕ, sr2nhcSteps T_IP R I J Q = A + L + bR * bI * bJ * T_IP (sr2nhlPars τ Q) ∧
      A ≤ 3000 * (((R + 1) * (I + 1) + (I + 1) * (J + 1) + (J + 1) * (R + 1)) * (Q + 1)) ∧
      s * L ≤ 9720 * ((R + 1) * (I + 1) * (J + 1) * (Q + 1)) ∧
      bR * bI * bJ * (s * s * s) ≤ 27 * ((R + 1) * (I + 1) * (J + 1)) := by
  intro τ s bR bI bJ
  obtain ⟨hs1, hsm, -⟩ := sr2nhk_side R I J
  have hRb := sr2nhk_nb (n := R) hs1 (by omega)
  have hIb := sr2nhk_nb (n := I) hs1 (by omega)
  have hJb := sr2nhk_nb (n := J) hs1 (by omega)
  refine ⟨80 * (R + I + J + 4) + 400 +
      srPackRectReqDegSteps R I J (bR * s) (bJ * s) (bI * s) Q (R * J * Q) +
      20 * (bR * s * (bI * s) * Q) + (14 * (bR * bI) + 14 * bR + 8) + sr2nhgCopySteps R I Q,
    bR * bI * bJ * (2 * sr2nhgCopySteps s s Q + sr2nhgFoldSteps s s Q + 108), ?_, ?_, ?_, ?_⟩
  · simp only [sr2nhcSteps, sr2nhlSteps, sr2nhlTT]; ring
  · have h1 : bJ * s * (bR * s) * Q ≤ 9 * ((J + 1) * (R + 1) * Q) := by
      exact le_of_le_of_eq (Nat.mul_le_mul_right Q (Nat.mul_le_mul hJb hRb)) (by ring)
    have h2 : bI * s * (bJ * s) * Q ≤ 9 * ((I + 1) * (J + 1) * Q) := by
      exact le_of_le_of_eq (Nat.mul_le_mul_right Q (Nat.mul_le_mul hIb hJb)) (by ring)
    have h3 : bR * s * (bI * s) * Q ≤ 9 * ((R + 1) * (I + 1) * Q) := by
      exact le_of_le_of_eq (Nat.mul_le_mul_right Q (Nat.mul_le_mul hRb hIb)) (by ring)
    have h4 : bR * bI ≤ 9 * ((R + 1) * (I + 1)) := by
      have a1 : bR ≤ bR * s := Nat.le_mul_of_pos_right _ hs1
      have a2 : bI ≤ bI * s := Nat.le_mul_of_pos_right _ hs1
      exact le_of_le_of_eq (Nat.mul_le_mul (a1.trans hRb) (a2.trans hIb)) (by ring)
    have h5 : bR ≤ 3 * (R + 1) := (Nat.le_mul_of_pos_right _ hs1).trans hRb
    have h6 : R * J * Q ≤ (J + 1) * (R + 1) * Q := Nat.mul_le_mul_right _ (by nlinarith)
    have h7 : R * J ≤ (J + 1) * (R + 1) := by nlinarith
    have h8 : I * J ≤ (I + 1) * (J + 1) := by nlinarith
    have h9 : R * (I * Q) ≤ (R + 1) * (I + 1) * Q := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by nlinarith)
    have h10 : R + 1 ≤ (R + 1) * (I + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h11 : I + 1 ≤ (I + 1) * (J + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h12 : J + 1 ≤ (J + 1) * (R + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have e : 3000 * (((R + 1) * (I + 1) + (I + 1) * (J + 1) + (J + 1) * (R + 1)) * (Q + 1)) =
        3000 * ((R + 1) * (I + 1) * Q) + 3000 * ((I + 1) * (J + 1) * Q) +
        3000 * ((J + 1) * (R + 1) * Q) + 3000 * ((R + 1) * (I + 1)) + 3000 * ((I + 1) * (J + 1)) +
        3000 * ((J + 1) * (R + 1)) := by ring
    rw [e]
    simp only [srPackRectReqDegSteps, srPackRectReqDegXSteps, srPackRectReqDegYSteps,
      sr2nhgCopySteps]
    omega
  · have hss : 1 ≤ s * s := Nat.mul_pos hs1 hs1
    have hs2 : s ≤ s * s := Nat.le_mul_of_pos_left _ hs1
    have hin : 2 * sr2nhgCopySteps s s Q + sr2nhgFoldSteps s s Q + 108 ≤ 360 * (s * s * (Q + 1)) := by
      simp only [sr2nhgCopySteps, sr2nhgFoldSteps]
      have : s * (s * Q) = s * s * Q := by ring
      have e2 : 360 * (s * s * (Q + 1)) = 360 * (s * s * Q) + 360 * (s * s) := by ring
      omega
    have F3 : bR * bI * bJ * (s * s * s) ≤ 27 * ((R + 1) * (I + 1) * (J + 1)) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul hRb hIb) hJb
      calc bR * bI * bJ * (s * s * s) = bR * s * (bI * s) * (bJ * s) := by ring
        _ ≤ 3 * (R + 1) * (3 * (I + 1)) * (3 * (J + 1)) := this
        _ = 27 * ((R + 1) * (I + 1) * (J + 1)) := by ring
    calc s * (bR * bI * bJ * (2 * sr2nhgCopySteps s s Q + sr2nhgFoldSteps s s Q + 108))
        ≤ s * (bR * bI * bJ * (360 * (s * s * (Q + 1)))) := by gcongr
      _ = 360 * (bR * bI * bJ * (s * s * s)) * (Q + 1) := by ring
      _ ≤ 360 * (27 * ((R + 1) * (I + 1) * (J + 1))) * (Q + 1) := by gcongr
      _ = 9720 * ((R + 1) * (I + 1) * (J + 1) * (Q + 1)) := by ring
  · have := Nat.mul_le_mul (Nat.mul_le_mul hRb hIb) hJb
    calc bR * bI * bJ * (s * s * s) = bR * s * (bI * s) * (bJ * s) := by ring
      _ ≤ 3 * (R + 1) * (3 * (I + 1)) * (3 * (J + 1)) := this
      _ = 27 * ((R + 1) * (I + 1) * (J + 1)) := by ring

set_option maxHeartbeats 2000000 in
/-- **The cost in reals**: `sr2nhcSteps ≤ (40000 + 60 C)·abc·m^{-(3/4-ε)}·(Q+1)^{1+ε}` with
`a = R+1, b = I+1, c = J+1, m = min(R,I,J)+1`. -/
theorem sr2nhk_real {T_IP : List ℕ → ℕ} {C ε : ℝ} (hC : 0 ≤ C) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (hT : ∀ τ Q : ℕ, (T_IP (sr2nhlPars τ Q) : ℝ) ≤
      C * (2 : ℝ) ^ ((τ : ℝ) * (9 / 4 + ε)) * ((Q : ℝ) + 1) ^ (1 + ε)) (R I J Q : ℕ) :
    (sr2nhcSteps T_IP R I J Q : ℝ) ≤ (40000 + 60 * C) * (((R : ℝ) + 1) * ((I : ℝ) + 1) * ((J : ℝ) + 1)) *
      (((min (min R I) J : ℕ) : ℝ) + 1) ^ (-(3 / 4 - ε)) * ((Q : ℝ) + 1) ^ (1 + ε) := by
  obtain ⟨A, L, hsum, hA, hL, hB⟩ := sr2nhk_nat T_IP R I J Q
  obtain ⟨hs1, hsm, hms⟩ := sr2nhk_side R I J
  set τ := sr2nhTau R I J
  set s := 2 ^ τ
  set bR := sr2nhcNb R s
  set bI := sr2nhcNb I s
  set bJ := sr2nhcNb J s
  set a : ℝ := (R : ℝ) + 1
  set b : ℝ := (I : ℝ) + 1
  set c : ℝ := (J : ℝ) + 1
  set m : ℝ := ((min (min R I) J : ℕ) : ℝ) + 1
  set q : ℝ := (Q : ℝ) + 1
  set p : ℝ := 3 / 4 - ε
  have ha : 1 ≤ a := by simp [a]
  have hb : 1 ≤ b := by simp [b]
  have hc : 1 ≤ c := by simp [c]
  have hq : 1 ≤ q := by simp [q]
  have hm1 : 1 ≤ m := by simp [m]
  have hma : m ≤ a := by simp only [m, a]; exact_mod_cast (show min (min R I) J + 1 ≤ R + 1 by omega)
  have hmb : m ≤ b := by simp only [m, b]; exact_mod_cast (show min (min R I) J + 1 ≤ I + 1 by omega)
  have hmc : m ≤ c := by simp only [m, c]; exact_mod_cast (show min (min R I) J + 1 ≤ J + 1 by omega)
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hsm' : (s : ℝ) ≤ m := by simp only [m]; exact_mod_cast hsm
  have hms' : m ≤ 2 * (s : ℝ) := by simp only [m]; exact_mod_cast hms
  set M : ℝ := m ^ (-p)
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  have hMm : 1 / m ≤ M := by
    have := Real.rpow_le_rpow_of_exponent_le hm1 (show (-1 : ℝ) ≤ -p by simp only [p]; linarith)
    rwa [Real.rpow_neg_one, ← one_div] at this
  have hqq : q ≤ q ^ (1 + ε) := by
    have := Real.rpow_le_rpow_of_exponent_le hq (show (1 : ℝ) ≤ 1 + ε by linarith)
    rwa [Real.rpow_one] at this
  set X : ℝ := a * b * c * M * q ^ (1 + ε)
  have hX0 : 0 ≤ X := by positivity
  -- pairs
  have hpair : ∀ x y z : ℝ, 1 ≤ x → 1 ≤ y → m ≤ z → x * y * q ≤ x * y * z * M * q ^ (1 + ε) := by
    intro x y z hx hy hz
    have hzM : 1 ≤ z * M := by
      have : z * (1 / m) ≤ z * M := mul_le_mul_of_nonneg_left hMm (by linarith)
      have : 1 ≤ z * (1 / m) := by rw [mul_one_div, le_div_iff₀ (by linarith)]; linarith
      linarith
    calc x * y * q = x * y * 1 * q := by ring
      _ ≤ x * y * (z * M) * q ^ (1 + ε) := by gcongr
      _ = x * y * z * M * q ^ (1 + ε) := by ring
  have hAr : (A : ℝ) ≤ 9000 * X := by
    have h := hA
    have : (A : ℝ) ≤ 3000 * ((a * b + b * c + c * a) * q) := by
      have := (Nat.cast_le (α := ℝ)).mpr h; push_cast at this
      simpa [a, b, c, q] using this
    have p1 := hpair a b c ha hb hmc
    have p2 := hpair b c a hb hc hma
    have p3 := hpair c a b hc ha hmb
    have : (a * b + b * c + c * a) * q ≤ 3 * X := by
      simp only [X]; nlinarith
    linarith
  have hLr : (L : ℝ) ≤ 19440 * X := by
    have h : (s : ℝ) * L ≤ 9720 * (a * b * c * q) := by
      have := (Nat.cast_le (α := ℝ)).mpr hL; push_cast at this
      simpa [a, b, c, q] using this
    have h2 : (L : ℝ) ≤ 9720 * (a * b * c * q) / s := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have h3 : 9720 * (a * b * c * q) / s ≤ 19440 * (a * b * c * q) * (1 / m) := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ a * b * c * q := by positivity
      have : (1 / m) * s ≥ 1 / 2 := by
        rw [ge_iff_le, one_div_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
      nlinarith
    have h4 : 19440 * (a * b * c * q) * (1 / m) ≤ 19440 * X := by
      simp only [X]
      have : 0 ≤ a * b * c := by positivity
      have := mul_le_mul hMm hqq (by linarith) hM0.le
      nlinarith
    linarith
  have hBr : ((bR * bI * bJ * T_IP (sr2nhlPars τ Q) : ℕ) : ℝ) ≤ 54 * C * X := by
    have hTt := hT τ Q
    have hs2 : (2 : ℝ) ^ ((τ : ℝ) * (9 / 4 + ε)) = (s : ℝ) ^ (9 / 4 + ε) := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]; simp [s]
    rw [hs2] at hTt
    have hBB : (bR : ℝ) * bI * bJ * ((s : ℝ) * s * s) ≤ 27 * (a * b * c) := by
      have := (Nat.cast_le (α := ℝ)).mpr hB; push_cast at this
      simpa [a, b, c] using this
    have hsp : (s : ℝ) ^ (9 / 4 + ε) = (s : ℝ) * s * s * s ^ (-p) := by
      rw [show (9 / 4 + ε : ℝ) = 3 + -p by simp only [p]; ring, Real.rpow_add (by linarith)]
      norm_num [pow_succ]
    have hspM : (s : ℝ) ^ (-p) ≤ 2 * M := by
      have h1 : (s : ℝ) ^ (-p) ≤ (m / 2) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by simp only [p]; linarith)
      have h2 : (m / 2) ^ (-p) = M * 2 ^ p := by
        rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
        simp only [M]; field_simp
      have h3 : (2 : ℝ) ^ p ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
          (show p ≤ 1 by simp only [p]; linarith)
        rwa [Real.rpow_one] at this
      rw [h2] at h1; nlinarith
    push_cast
    have hb0 : (0 : ℝ) ≤ (bR : ℝ) * bI * bJ := by positivity
    calc (bR : ℝ) * bI * bJ * (T_IP (sr2nhlPars τ Q) : ℝ)
        ≤ (bR : ℝ) * bI * bJ * (C * ((s : ℝ) * s * s * s ^ (-p)) * q ^ (1 + ε)) := by
          rw [← hsp]; exact mul_le_mul_of_nonneg_left hTt hb0
      _ = C * ((bR : ℝ) * bI * bJ * ((s : ℝ) * s * s)) * s ^ (-p) * q ^ (1 + ε) := by ring
      _ ≤ C * (27 * (a * b * c)) * (2 * M) * q ^ (1 + ε) := by
          gcongr
      _ = 54 * C * X := by simp only [X]; ring
  rw [hsum]; push_cast
  have : (A : ℝ) + L + ((bR * bI * bJ * T_IP (sr2nhlPars τ Q) : ℕ) : ℝ) ≤ (40000 + 60 * C) * X := by
    have : 0 ≤ C * X := by positivity
    linarith
  simp only [X] at this
  push_cast at this
  linarith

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
# S1a-H: the tiled masked degree histogram (`ModSr2StepNodeHistMain`)

Program `sr2nhmProg P_IP` = the incidence-product program `P_IP` (from
`srRectHistIncRate_done 1 1 1 1` at `ε' = min(1/4, ε/3)`) followed by copy, fold, packer, tile
loops, core, main. Main forwards `[numR, numI, numJ, Q, T_TAB, L_OFF, L_VAL, EY, H]` to the core
(`sr2nhc_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-- Main: forward to the core (fixed frame, independent of `es`). -/
def sr2nhmBody (iCore : ℕ) : Stmt :=
  .call iCore [v 1, v 2, v 3, v 4, v 5, v 9, v 10, v 11, v 12] 0

/-- The program after the incidence-product program `P_IP` (length `n`, entry `iIP`). -/
def sr2nhmTail (n iIP : ℕ) : Program :=
  [sr2nhgCopyBody, sr2nhgFoldBody, srPackRectReqDegBody, sr2nhlBody n (n + 1) iIP,
    sr2nhcBody (n + 2) (n + 3) n, sr2nhmBody (n + 4)]

/-- The need at `[N, numR, numI, numJ, Q]`. -/
def sr2nhmNeed (need_IP : List ℕ → Need) (ps : List ℕ) : Need :=
  let R := ps.getD 1 0
  let I := ps.getD 2 0
  let J := ps.getD 3 0
  let Q := ps.getD 4 0
  let n := need_IP (sr2nhlPars (sr2nhTau R I J) Q)
  { word := sr2nhcW R I J Q + n.word, cells := sr2nhcLay R I J Q + n.cells, depth := n.depth + 3 }

set_option maxHeartbeats 4000000 in
theorem sr2nhm_meets {P_IP : Program} {iIP : ℕ} {T_IP : List ℕ → ℕ} {need_IP : List ℕ → Need}
    (hIP : SolvesN incProdTask P_IP iIP T_IP need_IP) (R : Program) (lim : Limits) (dp N : ℕ)
    (es : List ℕ) {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool) (μ : ℕ → ℤ) (csr : SrListCsr inst μ) (EY H : ℕ)
    (hEY : ∀ (i : Fin numI) (j : Fin numJ),
      μ (EY + i.val * numJ + j.val) = if eyMask i j then 1 else 0)
    (hbelow : ∀ a, (sr2stIn csr a ∨ (EY ≤ a ∧ a < EY + numI * numJ)) → a < H)
    (hok : (sr2nhmNeed need_IP [N, numR, numI, numJ, 2 ^ w]).Ok lim (H + numR * numI * 2 ^ w) dp) :
    Meets lim ((P_IP ++ sr2nhmTail P_IP.length iIP) ++ R) (P_IP.length + 5) dp
      ([(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++ sr2stCsrArgs csr ++
        [(EY : ℤ), (H : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (sr2nhcSteps T_IP numR numI numJ (2 ^ w) + 20)
      (fun _ μ' =>
        (∀ (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)),
          μ' (H + (v.val * numI + i.val) * 2 ^ w + d.val) = (srReqDegHist inst eyMask v i d : ℤ)) ∧
        ∀ a < H, μ' a = μ a) := by
  set n := P_IP.length with hn
  have hget : ∀ k (h : k < 6), ((P_IP ++ sr2nhmTail n iIP) ++ R)[n + k]? =
      (sr2nhmTail n iIP)[k]? := by
    intro k hk
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp [sr2nhmTail]; omega)]
  have hIP' : SolvesN incProdTask ((P_IP ++ sr2nhmTail n iIP) ++ R) iIP T_IP need_IP := by
    rw [List.append_assoc]; exact hIP.append _
  obtain ⟨ow, oc, os, od⟩ := hok
  simp only [sr2nhmNeed, List.getD_cons_succ, List.getD_cons_zero] at ow oc od
  have hcore := sr2nhc_meets (dp := dp + 1) (iC := n) (iF := n + 1) (iIP := iIP) (iPk := n + 2)
    (iL := n + 3) (iCore := n + 4) (need_IP := need_IP) (eyMask := eyMask) csr (EY := EY) (H := H)
    (Q := 2 ^ w) rfl (hget 0 (by omega)) (hget 1 (by omega)) hIP' (hget 2 (by omega))
    (hget 3 (by omega)) (hget 4 (by omega)) hEY hbelow (by omega) os
    (le_trans (by push_cast; omega) ow) (le_trans (by push_cast; omega) ow) (by omega)
  refine Meets.of_body (hget 5 (by omega)) ?_
  refine Ends.callTo hcore (fun r μ' h => h) (by simp [sr2stCsrArgs]) (by omega)
    (by simp [sr2nhmBody]; omega)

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
# Shared-rows 2.8532298: phase greedy, fill and residue tables (`ModSr2LayCoreRamPhaseFill`)

* `sr2lcpFillBody`: args `[A, n, c]`, writes `c` into `[A, A + n)`.
* `sr2lcpRedBody iDM`: args `[RED, Q, w, QUOT]`, writes `RED[3 j Q + n] = n % 2^j` for `j ≤ w`,
  `n < 3Q`, through `srDivModTabBody` at `iDM` (scratch `QUOT`, `3Q` words).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- `for i < n: A[i] := c`. -/
def sr2lcpFillBody : Stmt :=
  Stmt.for 3 (v 1) (.store (v 0 +' v 3) (v 2))

theorem sr2lcpFill_meets {lim : Limits} {P : Program} {d iF : ℕ} {μ : ℕ → ℤ} {A n : ℕ} {c : ℤ}
    (hP : P[iF]? = some sr2lcpFillBody)
    (hsp : A + n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hc : |c| ≤ lim.word) :
    Meets lim P iF d [(A : ℤ), (n : ℤ), c] μ (20 * n + 10) fun _ μ' =>
      (∀ i < n, μ' (A + i) = c) ∧ ∀ a, (a < A ∨ A + n ≤ a) → μ' a = μ a := by
  refine Meets.of_body hP ?_
  unfold sr2lcpFillBody
  have hle : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hsw
  let I (j : ℕ) (μ' : ℕ → ℤ) : Prop :=
    (∀ i < j, μ' (A + i) = c) ∧ ∀ a, (a < A ∨ A + j ≤ a) → μ' a = μ a
  refine Ends.forMem I n 9 ⟨fun i hi => by omega, fun _ _ => rfl⟩ ?_ ?_ ?_ (hle n (by omega))
    (by simp only [Expr.cost]; omega)
  · intro j μ' hj ⟨hdone, hout⟩
    set lj := Function.update (frame [(A : ℤ), (n : ℤ), c]) 3 (j : ℤ) with hlj
    have gA : SrGives lim ⟨lj, μ'⟩ (v 0 +' v 3) ((A + j : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var (by simp [hlj])) (sr_gv_var (by simp [hlj])) (hle _ (by omega))
    refine sr_store (A + j) c ?_ ⟨gA, ⟨by simp [Expr.Safe], by simp [hlj, Expr.val]⟩, by omega⟩
      (by simp only [Expr.cost]; omega)
    refine ⟨rfl, fun i hi => ?_, fun a ha => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact hdone i hi
      · simp
    · dsimp only; rw [Function.update_of_ne (by omega)]; exact hout a (by omega)
  · intro μ' hI; exact hI
  · intro j μ' _ _
    exact ⟨trivial, by simp⟩

/-- `pw := 1; for j < w + 1: _ := iDM(3Q, pw, QUOT, RED + 3 j Q); pw := 2 pw`.
Registers: `0 RED, 1 Q, 2 w, 3 QUOT, 4 j, 5 pw, 6 junk`. -/
def sr2lcpRedBody (iDM : ℕ) : Stmt :=
  .set 5 (k 1) ;;
  Stmt.for 4 (v 2 +' k 1)
    (.call iDM [k 3 *' v 1, v 5, v 3, v 0 +' k 3 *' v 4 *' v 1] 6 ;; .set 5 (v 5 *' k 2))

/-- Time of the residue tables. -/
def sr2lcpRedTime (w Q : ℕ) : ℕ := (w + 1) * (150 * Q + 100) + 20

set_option maxHeartbeats 1000000 in
theorem sr2lcpRed_meets {lim : Limits} {P : Program} {d iR iDM : ℕ} {μ : ℕ → ℤ} {RED w QUOT : ℕ}
    (hP : P[iR]? = some (sr2lcpRedBody iDM)) (hDM : P[iDM]? = some srDivModTabBody)
    (hdisj : QUOT + 3 * 2 ^ w ≤ RED ∨ RED + 3 * (w + 1) * 2 ^ w ≤ QUOT)
    (hspQ : QUOT + 3 * 2 ^ w ≤ lim.space) (hspR : RED + 3 * (w + 1) * 2 ^ w ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hQw : ((3 * (w + 1) * 2 ^ (w + 1) : ℕ) : ℤ) ≤ lim.word)
    (hd : d + 1 < lim.depth) :
    Meets lim P iR d [(RED : ℤ), ((2 ^ w : ℕ) : ℤ), (w : ℤ), (QUOT : ℤ)] μ
      (sr2lcpRedTime w (2 ^ w)) fun _ μ' =>
      (∀ j ≤ w, ∀ n < 3 * 2 ^ w, μ' (RED + 3 * j * 2 ^ w + n) = ((n % 2 ^ j : ℕ) : ℤ)) ∧
      ∀ a, (a < QUOT ∨ QUOT + 3 * 2 ^ w ≤ a) → (a < RED ∨ RED + 3 * (w + 1) * 2 ^ w ≤ a) →
        μ' a = μ a := by
  refine Meets.of_body hP ?_
  unfold sr2lcpRedBody sr2lcpRedTime
  set Q := 2 ^ w with hQ
  have hQ1 : 1 ≤ Q := Nat.one_le_two_pow
  have hQ2 : 2 ^ (w + 1) = 2 * Q := by rw [pow_succ, hQ]; ring
  have hle : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hsw
  have hQw' : ∀ a : ℕ, a ≤ 3 * (w + 1) * 2 ^ (w + 1) → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hQw
  have hjQ : ∀ j ≤ w, 2 ^ j ≤ Q := fun j hj => Nat.pow_le_pow_right (by norm_num) hj
  refine sr_setThen ((1 : ℕ) : ℤ) ?_ (sr_gv_const (by omega)) (by light_time)
  set l0 := Function.update (frame [(RED : ℤ), (Q : ℤ), (w : ℤ), (QUOT : ℤ)]) 5 ((1 : ℕ) : ℤ)
    with hl0
  let I (j : ℕ) (σ : State) : Prop :=
    (∀ r < 4, σ.loc r = l0 r) ∧ σ.loc 5 = ((2 ^ j : ℕ) : ℤ) ∧
    (∀ j' < j, ∀ n < 3 * Q, σ.mem (RED + 3 * j' * Q + n) = ((n % 2 ^ j' : ℕ) : ℤ)) ∧
    ∀ a, (a < QUOT ∨ QUOT + 3 * Q ≤ a) → (a < RED ∨ RED + 3 * j * Q ≤ a) → σ.mem a = μ a
  have hw1 : w + 1 ≤ 3 * (w + 1) * Q := by nlinarith
  have hw1w : ((w + 1 : ℕ) : ℤ) ≤ lim.word := hle _ (by omega)
  refine Ends.for I (w + 1) (150 * Q + 80) ⟨fun r hr => ?_, by simp [hl0], fun j' hj' => by omega,
      fun a _ _ => rfl⟩ ?_ ?_ ?_ hw1w (by simp only [Expr.cost]; ring_nf; omega)
  · dsimp only; rw [Function.update_of_ne (by omega)]
  · rintro j ⟨lj, μj⟩ hj h4 ⟨hl, h5, hdone, hout⟩
    dsimp only at hl h5 hdone hout h4
    have hjw : j ≤ w := by omega
    have hpj := hjQ j hjw
    have e0 : lj 0 = RED := by rw [hl 0 (by omega)]; simp [hl0]
    have e1 : lj 1 = Q := by rw [hl 1 (by omega)]; simp [hl0]
    have e3 : lj 3 = QUOT := by rw [hl 3 (by omega)]; simp [hl0]
    have hjb : 3 * j * Q + 3 * Q ≤ 3 * (w + 1) * Q := by nlinarith
    have gQ3 : SrGives lim ⟨lj, μj⟩ (k 3 *' v 1) ((3 * Q : ℕ) : ℤ) :=
      sr_gv_mulN (a := 3) (b := Q) (sr_gv_const (by omega)) (sr_gv_var e1) (hle _ (by omega))
    have g3j : SrGives lim ⟨lj, μj⟩ (k 3 *' v 4) ((3 * j : ℕ) : ℤ) :=
      sr_gv_mulN (a := 3) (b := j) (sr_gv_const (by omega)) (sr_gv_var h4) (hle _ (by nlinarith))
    have g3jQ : SrGives lim ⟨lj, μj⟩ (k 3 *' v 4 *' v 1) ((3 * j * Q : ℕ) : ℤ) :=
      sr_gv_mulN g3j (sr_gv_var e1) (hle _ (by nlinarith))
    have gR : SrGives lim ⟨lj, μj⟩ (v 0 +' k 3 *' v 4 *' v 1) ((RED + 3 * j * Q : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var e0) g3jQ (hle _ (by nlinarith))
    have hM := srDivModTab_ends (lim := lim) (Prog := P) (dp := d + 1) (n := 3 * Q) (d := 2 ^ j)
      (QUOT := QUOT) (REM := RED + 3 * j * Q) (μ := μj) (by positivity) hsw
      (hQw' _ (by nlinarith)) hspQ (by nlinarith) (by omega)
    have hMt : Meets lim P iDM (d + 1) [((3 * Q : ℕ) : ℤ), ((2 ^ j : ℕ) : ℤ), (QUOT : ℤ),
        ((RED + 3 * j * Q : ℕ) : ℤ)] μj (150 * Q + 40) (fun _ μ' =>
          (∀ i < 3 * Q, μ' (QUOT + i) = ((i / 2 ^ j : ℕ) : ℤ) ∧
            μ' (RED + 3 * j * Q + i) = ((i % 2 ^ j : ℕ) : ℤ)) ∧
          ∀ a, (a < QUOT ∨ QUOT + 3 * Q ≤ a) → (a < RED + 3 * j * Q ∨ RED + 3 * j * Q + 3 * Q ≤ a) →
            μ' a = μj a) :=
      Meets.of_body hDM (hM.mono (by simp only [srDivModTabSteps]; omega) (fun _ h => h.2))
    refine Ends.callThen hMt (fun r μ' hR => ?_)
      ⟨by simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨gQ3.1, (sr_gv_var h5).1, (sr_gv_var e3).1, gR.1⟩,
       by simp only [List.map_cons, List.map_nil, gQ3.2, gR.2]
          simp [Expr.val, h5, e3]⟩ (by omega)
      (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega)
    obtain ⟨htab, hout'⟩ := hR
    refine sr_set ((2 ^ (j + 1) : ℕ) : ℤ) ?_ (sr_gv_mulN (a := 2 ^ j) (b := 2)
      (sr_gv_var (by simp [Function.update_of_ne (show (5 : ℕ) ≠ 6 by omega), h5]))
      (sr_gv_const (by omega)) (hQw' _ (by rw [hQ2]; nlinarith))) (by light_time)
    refine ⟨by simp [h4], fun r hr => ?_, by simp [pow_succ], fun j' hj' n hn => ?_,
      fun a ha hb => ?_⟩
    · simp [Function.update_of_ne (show r ≠ 5 by omega), Function.update_of_ne (show r ≠ 4 by omega),
        Function.update_of_ne (show r ≠ 6 by omega), hl r hr]
    · dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj' | rfl
      · have : 3 * j' * Q + 3 * Q ≤ 3 * j * Q := by nlinarith
        rw [hout' _ (by omega) (Or.inl (by omega))]; exact hdone j' hj' n hn
      · exact (htab n hn).2
    · dsimp only
      have e : 3 * (j + 1) * Q = 3 * j * Q + 3 * Q := by ring
      rw [hout' a ha (by omega)]
      exact hout a ha (by omega)
  · rintro ⟨lf, μf⟩ _ ⟨_, _, hdone, hout⟩
    exact ⟨fun j hj n hn => hdone j (by omega) n hn, fun a ha hb => hout a ha hb⟩
  · rintro j ⟨lj, μj⟩ _ _ ⟨hl, _⟩
    dsimp only at hl
    have e2 : lj 2 = w := by rw [hl 2 (by omega)]; simp [hl0]
    refine ⟨?_, by simp [Expr.val, Op.eval, e2]⟩
    simp [Expr.Safe, Expr.val, Op.eval, e2, abs_le]; push_cast at hw1w; omega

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
# Shared-rows 2.8532298: phase greedy, the driver prefix (`ModSr2LayCoreRamPhaseDrv`)

The driver `sr2lcpDrvBody` of `sr2lcmC_phase`. Args `sr2lcArgs ++ [OUT, EDG, CLS, HB, BASE, np,
Smax]` (`0 N, 1 numR, 2 numI, 3 numJ, 4 Q, 5–10 CSR, 11 nP, 12 POOL, 13 SLOTS, 14 OUT, 15 EDG,
16 CLS, 17 HB, 18 BASE, 19 np, 20 Smax`). Registers: `21 B = Smax + 2, 22 NK = np·B^nb,
23 counter, 24 nCls, 25 PCL, 26 E, 28 BUF, 29 RED, 30 w, 31 (w+1)Q, 32 EA, 33 HEAD, 34 NXT, 35 KT,
36 W, 37 QUOT, 38/39 results, 40 doubling`.
Layout: `PH = BASE, BUF = PH + nCls, EA = BUF + Q, HEAD = EA + 6E, NXT = HEAD + nCls,
KT = NXT + E, W = KT + NK, QUOT = W + NK, RED = QUOT + 3Q` (`3(w+1)Q` words).
`w` and the residue tables are computed only when `E > 0` (their cost is paid by the work term).
This file proves the prefix up to the residue tables (`sr2lcpDrvPre_ends`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- `NK := np; for c < nb: NK := NK · B`. -/
def sr2lcpNKStmt (nb : ℕ) : Stmt :=
  .set 22 (v 19) ;; Stmt.for 23 (k nb) (.set 22 (v 22 *' v 21))

/-- `pw := 1; while pw < Q: pw := 2 pw; w := w + 1`. -/
def sr2lcpWStmt : Stmt :=
  .set 40 (k 1) ;; .while (v 40 <' v 4) (.set 40 (v 40 *' k 2) ;; .set 30 (v 30 +' k 1))

def sr2lcpDrvPre (nb iRed : ℕ) : Stmt :=
  .set 21 (v 20 +' k 2) ;;
  sr2lcpNKStmt nb ;;
  .set 24 (M (v 14 +' k 9)) ;;
  .set 25 (M (v 14 +' k 10)) ;;
  .set 26 (M (v 15)) ;;
  .set 28 (v 18 +' v 24) ;;
  .set 32 (v 28 +' v 4) ;;
  .set 33 (v 32 +' k 6 *' v 26) ;;
  .set 34 (v 33 +' v 24) ;;
  .set 35 (v 34 +' v 26) ;;
  .set 36 (v 35 +' v 22) ;;
  .set 37 (v 36 +' v 22) ;;
  .set 29 (v 37 +' k 3 *' v 4) ;;
  .set 30 (k 0) ;; .set 31 (k 0) ;;
  .ite (k 0 <' v 26)
    (sr2lcpWStmt ;; .set 31 ((v 30 +' k 1) *' v 4) ;; .call iRed [v 29, v 4, v 30, v 37] 38)
    .skip

/-- The table passes after the prefix. -/
def sr2lcpDrvMid (nb iF iA iW iR : ℕ) : Stmt :=
  .call iF [v 35, v 22, k 0] 38 ;;
  .call iA [v 15, v 16, k nb, v 19, v 21, v 35, v 6, v 9, v 3] 38 ;;
  .call iW [v 35, v 36, v 22] 39 ;;
  .call iF [v 33, v 24, k 0 -' k 1] 38 ;;
  .call iR [v 15, v 16, k nb, v 19, v 21, v 25, v 11, v 12, v 9, v 3, v 17, v 31, v 36, v 32, v 33,
    v 34] 38

/-- The class loop and the return. -/
def sr2lcpDrvEnd (iG : ℕ) : Stmt :=
  .call iG [v 24, v 4, v 30, v 18, v 33, v 34, v 28, v 32, v 10, v 29] 38 ;;
  .set 0 (k 0)

def sr2lcpDrvBody (nb iG iF iRed iA iW iR : ℕ) : Stmt :=
  sr2lcpDrvPre nb iRed ;; sr2lcpDrvMid nb iF iA iW iR ;; sr2lcpDrvEnd iG

/-! ## The two loops -/

theorem sr2lcpNK_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} {np B : ℕ} (nb : ℕ)
    (h19 : loc 19 = np) (h21 : loc 21 = B) (hB : 1 ≤ B)
    (hw : ((np * B ^ (nb + 1) : ℕ) : ℤ) ≤ lim.word) (hnb : (nb : ℤ) ≤ lim.word) :
    Ends lim P d (sr2lcpNKStmt nb) ⟨loc, μ⟩ (20 * nb + 20) fun σ =>
      σ.loc = Function.update (Function.update loc 22 ((np * B ^ nb : ℕ) : ℤ)) 23 (nb : ℤ) ∧
      σ.mem = μ := by
  unfold sr2lcpNKStmt
  have hpw : ∀ j ≤ nb + 1, np * B ^ j ≤ np * B ^ (nb + 1) := fun j hj =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB hj)
  have hwj : ∀ j ≤ nb + 1, ((np * B ^ j : ℕ) : ℤ) ≤ lim.word := fun j hj =>
    le_trans (by exact_mod_cast hpw j hj) hw
  refine sr_setThen (np : ℤ) ?_ (sr_gv_var h19) (by light_time)
  refine Ends.for (fun j σ => σ.loc = Function.update (Function.update loc 22
      ((np * B ^ j : ℕ) : ℤ)) 23 (j : ℤ) ∧ σ.mem = μ) nb 8 ⟨by simp, rfl⟩ ?_ ?_ ?_ hnb
    (by light_time)
  · rintro j ⟨lj, μj⟩ hj _ ⟨hl, hm⟩
    dsimp only at hl hm
    subst lj μj
    refine sr_set ((np * B ^ (j + 1) : ℕ) : ℤ) ⟨by simp, ?_, rfl⟩
      (by rw [pow_succ, ← Nat.mul_assoc]
          exact sr_gv_mulN (sr_gv_var (by simp)) (sr_gv_var (by simp [h21]))
            (by rw [Nat.mul_assoc, ← pow_succ]; exact hwj _ (by omega)))
      (by light_time)
    funext r
    simp only [Function.update_apply]
    split_ifs <;> omega
  · rintro ⟨l, m⟩ h ⟨hl, hm⟩
    exact ⟨hl, hm⟩
  · intro j σ _ _ _
    exact ⟨by simpa [Expr.Safe] using hnb, by simp [Expr.val]⟩

theorem sr2lcpW_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} (w : ℕ)
    (h4 : loc 4 = ((2 ^ w : ℕ) : ℤ)) (h30 : loc 30 = 0)
    (hw : ((2 ^ w : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d sr2lcpWStmt ⟨loc, μ⟩ (20 * w + 20) fun σ =>
      σ.loc = Function.update (Function.update loc 40 ((2 ^ w : ℕ) : ℤ)) 30 (w : ℤ) ∧
      σ.mem = μ := by
  unfold sr2lcpWStmt
  have hwi : ∀ i ≤ w, ((2 ^ i : ℕ) : ℤ) ≤ lim.word := fun i hi =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hi) hw
  have hlt : ∀ i, i ≤ w → ((i : ℕ) : ℤ) ≤ lim.word := fun i hi =>
    le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := i)).le) (hwi i hi)
  refine sr_setThen ((1 : ℕ) : ℤ) ?_ (sr_gv_const (by have := hwi 0 (by omega); simpa using this))
    (by light_time)
  refine Ends.whileConst (fun i σ => σ.loc = Function.update (Function.update loc 40
      ((2 ^ i : ℕ) : ℤ)) 30 (i : ℤ) ∧ σ.mem = μ) w 12 ⟨?_, rfl⟩ ?_ ?_ (by light_time)
  · funext r; simp only [Function.update_apply]; split_ifs <;> simp_all
  · rintro i ⟨li, μi⟩ hi ⟨hl, hm⟩
    dsimp only at hl hm
    subst li μi
    refine ⟨⟨trivial, trivial⟩, ?_, ?_⟩
    · show (Function.update (Function.update loc 40 ((2 ^ i : ℕ) : ℤ)) 30 (i : ℤ)) 40 <
        (Function.update (Function.update loc 40 ((2 ^ i : ℕ) : ℤ)) 30 (i : ℤ)) 4
      simp [h4]
      exact_mod_cast Nat.pow_lt_pow_right (by norm_num) hi
    refine sr_setThen ((2 ^ (i + 1) : ℕ) : ℤ) ?_ (by
        rw [pow_succ]
        exact sr_gv_mulN (sr_gv_var (by simp)) (sr_gv_const (c := 2) (by
          have := hwi 1 (by omega); simpa using this)) (by rw [← pow_succ]; exact hwi _ (by omega)))
      (by light_time)
    refine sr_set ((i + 1 : ℕ) : ℤ) ⟨?_, rfl⟩ (sr_gv_addN (sr_gv_var (by simp))
      (sr_gv_const (c := 1) (by have := hwi 0 (by omega); simpa using this)) (hlt _ (by omega)))
      (by light_time)
    funext r; simp only [Function.update_apply]; split_ifs <;> omega
  · rintro ⟨li, μi⟩ ⟨hl, hm⟩
    dsimp only at hl hm
    subst li μi
    refine ⟨⟨trivial, trivial⟩, ?_, ⟨rfl, rfl⟩⟩
    show ¬ (Function.update (Function.update loc 40 ((2 ^ w : ℕ) : ℤ)) 30 (w : ℤ)) 40 <
        (Function.update (Function.update loc 40 ((2 ^ w : ℕ) : ℤ)) 30 (w : ℤ)) 4
    simp [h4]

/-! ## The registers after the prefix -/

/-- The register file after the prefix. -/
structure Sr2lcpRegs (l : ℕ → ℤ) (args : List ℤ)
    (B NK nCls PCL E BUF RED wr WQ EA HEAD NXT KT W QUOT : ℕ) : Prop where
  arg : ∀ r < 21, l r = frame args r
  r21 : l 21 = B
  r22 : l 22 = NK
  r24 : l 24 = nCls
  r25 : l 25 = PCL
  r26 : l 26 = E
  r28 : l 28 = BUF
  r29 : l 29 = RED
  r30 : l 30 = wr
  r31 : l 31 = WQ
  r32 : l 32 = EA
  r33 : l 33 = HEAD
  r34 : l 34 = NXT
  r35 : l 35 = KT
  r36 : l 36 = W
  r37 : l 37 = QUOT

theorem Sr2lcpRegs.upd {l : ℕ → ℤ} {args : List ℤ}
    {B NK nCls PCL E BUF RED wr WQ EA HEAD NXT KT W QUOT : ℕ}
    (h : Sr2lcpRegs l args B NK nCls PCL E BUF RED wr WQ EA HEAD NXT KT W QUOT) {x : ℕ}
    (hx : 38 ≤ x) (z : ℤ) :
    Sr2lcpRegs (Function.update l x z) args B NK nCls PCL E BUF RED wr WQ EA HEAD NXT KT W QUOT where
  arg r hr := by rw [Function.update_of_ne (by omega)]; exact h.arg r hr
  r21 := by rw [Function.update_of_ne (by omega)]; exact h.r21
  r22 := by rw [Function.update_of_ne (by omega)]; exact h.r22
  r24 := by rw [Function.update_of_ne (by omega)]; exact h.r24
  r25 := by rw [Function.update_of_ne (by omega)]; exact h.r25
  r26 := by rw [Function.update_of_ne (by omega)]; exact h.r26
  r28 := by rw [Function.update_of_ne (by omega)]; exact h.r28
  r29 := by rw [Function.update_of_ne (by omega)]; exact h.r29
  r30 := by rw [Function.update_of_ne (by omega)]; exact h.r30
  r31 := by rw [Function.update_of_ne (by omega)]; exact h.r31
  r32 := by rw [Function.update_of_ne (by omega)]; exact h.r32
  r33 := by rw [Function.update_of_ne (by omega)]; exact h.r33
  r34 := by rw [Function.update_of_ne (by omega)]; exact h.r34
  r35 := by rw [Function.update_of_ne (by omega)]; exact h.r35
  r36 := by rw [Function.update_of_ne (by omega)]; exact h.r36
  r37 := by rw [Function.update_of_ne (by omega)]; exact h.r37

/-- `w` as the driver holds it (computed only when there are edges). -/
def sr2lcpWr (w E : ℕ) : ℕ := if 0 < E then w else 0

/-- `(w + 1) Q` as the driver holds it. -/
def sr2lcpWQr (w E : ℕ) : ℕ := if 0 < E then (w + 1) * 2 ^ w else 0

/-- Time of the prefix. -/
def sr2lcpPreTime (nb w E : ℕ) : ℕ :=
  20 * nb + 300 + (if 0 < E then 20 * w + sr2lcpRedTime w (2 ^ w) + 100 else 0)

set_option maxHeartbeats 4000000 in
theorem sr2lcpDrvPre_ends {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) {lim : Limits} {P : Program} {dp iRed iDM : ℕ}
    {N nP POOL SLOTS OUT EDG CLS HB BASE np Smax nCls PCL E : ℕ} (nb : ℕ)
    (hRed : P[iRed]? = some (sr2lcpRedBody iDM)) (hDM : P[iDM]? = some srDivModTabBody)
    (hO9 : μ (OUT + 9) = (nCls : ℤ)) (hO10 : μ (OUT + 10) = (PCL : ℤ)) (hE : μ EDG = (E : ℤ))
    (hOs : OUT + 10 < lim.space) (hEs : EDG < lim.space)
    (hsp : BASE + nCls + 2 ^ w + 6 * E + nCls + E + np * (Smax + 2) ^ nb + np * (Smax + 2) ^ nb +
      3 * 2 ^ w + 3 * (w + 1) * 2 ^ w ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h6w : (6 : ℤ) ≤ lim.word)
    (hBw : ((Smax + 2 : ℕ) : ℤ) ≤ lim.word) (hnb : (nb : ℤ) ≤ lim.word)
    (hwk : ((np * (Smax + 2) ^ (nb + 1) : ℕ) : ℤ) ≤ lim.word)
    (hQw : ((3 * (w + 1) * 2 ^ (w + 1) : ℕ) : ℤ) ≤ lim.word)
    (hd : dp + 2 < lim.depth) :
    Ends lim P dp (sr2lcpDrvPre nb iRed)
      ⟨frame (sr2lcArgs csr N nP POOL SLOTS ++ [(OUT : ℤ), (EDG : ℤ), (CLS : ℤ), (HB : ℤ),
        (BASE : ℤ), (np : ℤ), (Smax : ℤ)]), μ⟩
      (sr2lcpPreTime nb w E) fun σ =>
      Sr2lcpRegs σ.loc (sr2lcArgs csr N nP POOL SLOTS ++ [(OUT : ℤ), (EDG : ℤ), (CLS : ℤ),
          (HB : ℤ), (BASE : ℤ), (np : ℤ), (Smax : ℤ)])
        (Smax + 2) (np * (Smax + 2) ^ nb) nCls PCL E (BASE + nCls)
        (BASE + nCls + 2 ^ w + 6 * E + nCls + E + np * (Smax + 2) ^ nb + np * (Smax + 2) ^ nb +
          3 * 2 ^ w)
        (sr2lcpWr w E) (sr2lcpWQr w E) (BASE + nCls + 2 ^ w) (BASE + nCls + 2 ^ w + 6 * E)
        (BASE + nCls + 2 ^ w + 6 * E + nCls) (BASE + nCls + 2 ^ w + 6 * E + nCls + E)
        (BASE + nCls + 2 ^ w + 6 * E + nCls + E + np * (Smax + 2) ^ nb)
        (BASE + nCls + 2 ^ w + 6 * E + nCls + E + np * (Smax + 2) ^ nb + np * (Smax + 2) ^ nb) ∧
      (0 < E → ∀ j ≤ w, ∀ n < 3 * 2 ^ w,
        σ.mem (BASE + nCls + 2 ^ w + 6 * E + nCls + E + np * (Smax + 2) ^ nb +
          np * (Smax + 2) ^ nb + 3 * 2 ^ w + 3 * j * 2 ^ w + n) = ((n % 2 ^ j : ℕ) : ℤ)) ∧
      ∀ a, (a < BASE + nCls + 2 ^ w + 6 * E + nCls + E + np * (Smax + 2) ^ nb +
          np * (Smax + 2) ^ nb ∨ BASE + nCls + 2 ^ w + 6 * E + nCls + E + np * (Smax + 2) ^ nb +
          np * (Smax + 2) ^ nb + 3 * 2 ^ w + 3 * (w + 1) * 2 ^ w ≤ a) → σ.mem a = μ a := by
  unfold sr2lcpDrvPre sr2lcpPreTime
  set args := sr2lcArgs csr N nP POOL SLOTS ++ [(OUT : ℤ), (EDG : ℤ), (CLS : ℤ), (HB : ℤ),
    (BASE : ℤ), (np : ℤ), (Smax : ℤ)] with hargs
  set Q := 2 ^ w with hQ
  set B := Smax + 2 with hBdef
  set NK := np * B ^ nb with hNK
  set BUF := BASE + nCls with hBUF
  set EA := BUF + Q with hEA
  set HEAD := EA + 6 * E with hHEAD
  set NXT := HEAD + nCls with hNXT
  set KT := NXT + E with hKT
  set W := KT + NK with hW
  set QUOT := W + NK with hQUOT
  set RED := QUOT + 3 * Q with hRED
  have hle : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hsw
  have hc : ∀ c : ℕ, c ≤ 6 → ((c : ℕ) : ℤ) ≤ lim.word := fun c hc => by
    have : ((c : ℕ) : ℤ) ≤ 6 := by exact_mod_cast hc
    omega
  have r : ∀ i, frame args i = ([(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ),
      (csr.T_TAB : ℤ), (csr.E_OFF : ℤ), (csr.E_I : ℤ), (csr.E_D : ℤ), (csr.L_OFF : ℤ),
      (csr.L_VAL : ℤ), (nP : ℤ), (POOL : ℤ), (SLOTS : ℤ), (OUT : ℤ), (EDG : ℤ), (CLS : ℤ),
      (HB : ℤ), (BASE : ℤ), (np : ℤ), (Smax : ℤ)].getD i 0) := fun i => by
    simp [hargs, sr2lcArgs, sr2stCsrArgs, frame]
  set l0 := frame args with hl0
  have r4 : l0 4 = ((Q : ℕ) : ℤ) := by rw [r]; simp [hQ]
  have r14 : l0 14 = OUT := by rw [r]; simp
  have r15 : l0 15 = EDG := by rw [r]; simp
  have r18 : l0 18 = BASE := by rw [r]; simp
  have r19 : l0 19 = np := by rw [r]; simp
  have r20 : l0 20 = Smax := by rw [r]; simp
  have hQ1 : 1 ≤ Q := Nat.one_le_two_pow
  have hNKs : NK ≤ np * B ^ (nb + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  -- B
  refine sr_setThen ((B : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var r20)
    (sr_gv_const (c := 2) (hc 2 (by omega))) hBw) (by simp only [Expr.cost]; omega)
  set l1 := Function.update l0 21 ((B : ℕ) : ℤ) with hl1
  refine sr_next (20 * nb + 20) (sr2lcpNK_ends (loc := l1) (np := np) (B := B) nb
    (by simp [hl1, r19]) (by simp [hl1]) (by omega) hwk hnb) (by simp only [Expr.cost]; omega) ?_
  rintro ⟨l2, μ2⟩ ⟨hl2, hm2⟩
  dsimp only at hl2 hm2
  subst l2 μ2
  set l2 := Function.update (Function.update l1 22 ((NK : ℕ) : ℤ)) 23 (nb : ℤ) with hl2
  have q14 : l2 14 = OUT := by simp [hl2, hl1, r14]
  refine sr_setThen (nCls : ℤ) ?_ (sr_gv_load (sr_gv_addN (sr_gv_var q14)
    (sr_gv_const (c := 9) (hle 9 (by omega))) (hle _ (by omega))) (by omega) hO9) (by light_time)
  refine sr_setThen (PCL : ℤ) ?_ (sr_gv_load (sr_gv_addN (sr_gv_var (by simp [q14]))
    (sr_gv_const (c := 10) (hle 10 (by omega))) (hle _ (by omega))) (by omega) hO10)
    (by light_time)
  refine sr_setThen (E : ℤ) ?_ (sr_gv_load (sr_gv_var (w := (EDG : ℤ)) (by simp [hl2, hl1, r15]))
    hEs hE) (by light_time)
  set l3 := Function.update (Function.update (Function.update l2 24 (nCls : ℤ)) 25 (PCL : ℤ)) 26
    (E : ℤ) with hl3
  have s4 : l3 4 = ((Q : ℕ) : ℤ) := by simp [hl3, hl2, hl1, r4]
  have s18 : l3 18 = BASE := by simp [hl3, hl2, hl1, r18]
  have s22 : l3 22 = NK := by simp [hl3, hl2]
  have s24 : l3 24 = nCls := by simp [hl3]
  have s26 : l3 26 = E := by simp [hl3]
  refine sr_setThen ((BUF : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var s18) (sr_gv_var s24)
    (hle _ (by omega))) (by light_time)
  refine sr_setThen ((EA : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp [s4]))
    (hle _ (by omega))) (by light_time)
  refine sr_setThen ((HEAD : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp))
    (sr_gv_mulN (sr_gv_const (c := 6) (hc 6 (by omega))) (sr_gv_var (by simp [s26]))
      (hle _ (by omega))) (hle _ (by omega))) (by light_time)
  refine sr_setThen ((NXT : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp))
    (sr_gv_var (by simp [s24])) (hle _ (by omega))) (by light_time)
  refine sr_setThen ((KT : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp))
    (sr_gv_var (by simp [s26])) (hle _ (by omega))) (by light_time)
  refine sr_setThen ((W : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp))
    (sr_gv_var (by simp [s22])) (hle _ (by omega))) (by light_time)
  refine sr_setThen ((QUOT : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp))
    (sr_gv_var (by simp [s22])) (hle _ (by omega))) (by light_time)
  refine sr_setThen ((RED : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp))
    (sr_gv_mulN (sr_gv_const (c := 3) (hc 3 (by omega))) (sr_gv_var (by simp [s4]))
      (hle _ (by omega))) (hle _ (by omega))) (by light_time)
  refine sr_setThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (hc 0 (by omega))) (by light_time)
  refine sr_setThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (hc 0 (by omega))) (by light_time)
  set l4 := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update
    (Function.update l3 28 ((BUF : ℕ) : ℤ)) 32 ((EA : ℕ) : ℤ)) 33 ((HEAD : ℕ) : ℤ))
    34 ((NXT : ℕ) : ℤ)) 35 ((KT : ℕ) : ℤ)) 36 ((W : ℕ) : ℤ)) 37 ((QUOT : ℕ) : ℤ))
    29 ((RED : ℕ) : ℤ)) 30 ((0 : ℕ) : ℤ)) 31 ((0 : ℕ) : ℤ) with hl4
  have hreg : ∀ wr WQ : ℕ, ∀ l : ℕ → ℤ, (∀ r, r ≠ 30 → r ≠ 31 → r < 38 → l r = l4 r) →
      l 30 = wr → l 31 = WQ →
      Sr2lcpRegs l args B NK nCls PCL E BUF RED wr WQ EA HEAD NXT KT W QUOT := by
    intro wr WQ l hl h30 h31
    have t : ∀ r, r ≠ 30 → r ≠ 31 → r < 38 → l r = l4 r := hl
    refine ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h30, h31, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [t r (by omega) (by omega) (by omega)]
      simp (disch := (set_option lincert false in omega)) only [hl4, hl3, hl2, hl1, Function.update_of_ne] <;> rfl
    all_goals (rw [t _ (by omega) (by omega) (by omega)]
               simp (disch := (set_option lincert false in omega)) only [hl4, hl3, hl2, hl1, Function.update_of_ne,
                 Function.update_self])
  by_cases hE0 : 0 < E
  · rw [if_pos hE0]
    refine Ends.ite (20 * w + sr2lcpRedTime w Q + 100) ⟨by simpa [Expr.Safe] using hc 0 (by omega),
        trivial⟩ (fun _ => ?_) (fun hcnd => absurd ?_ hcnd)
      (by simp only [Expr.cost, Cond.cost]; omega)
    · refine sr_next (20 * w + 20) (sr2lcpW_ends (loc := l4) (μ := μ) w
        (by simp (disch := (set_option lincert false in omega)) only [hl4, Function.update_of_ne]; exact s4) (by simp [hl4]) (hle _ (by omega))) (by omega) ?_
      rintro ⟨l5, μ5⟩ ⟨hl5, hm5⟩
      dsimp only at hl5 hm5
      subst l5 μ5
      have hwQ : (w + 1) * Q ≤ 3 * (w + 1) * 2 ^ (w + 1) := by
        rw [pow_succ]; nlinarith
      refine sr_setThen (((w + 1) * Q : ℕ) : ℤ) ?_ (sr_gv_mulN (sr_gv_addN (sr_gv_var (by simp))
        (sr_gv_const (c := 1) (hc 1 (by omega))) (hle _ (by
          have := Nat.lt_two_pow_self (n := w); omega)))
        (sr_gv_var (by simp [hl4, s4])) (le_trans (by exact_mod_cast hwQ) hQw)) (by light_time)
      have hRM := sr2lcpRed_meets (lim := lim) (P := P) (d := dp + 1) (iR := iRed) (iDM := iDM)
        (μ := μ) (RED := RED) (w := w) (QUOT := QUOT) hRed hDM (Or.inl (by omega)) (by omega)
        (by omega) hsw hQw (by omega)
      refine Ends.callLast hRM (fun r μ' hR => by
          obtain ⟨hred, hfr⟩ := hR
          rw [← hQ] at hred hfr
          exact ⟨hreg (sr2lcpWr w E) (sr2lcpWQr w E) _
            (fun r h30 h31 h38 => by
              simp (disch := (set_option lincert false in omega)) only [Function.update_of_ne])
            (by simp [sr2lcpWr, hE0]) (by simp [sr2lcpWQr, hE0, hQ]),
            fun _ j hj n hn => hred j hj n hn, fun a ha => hfr a (by omega) (by omega)⟩)
        ⟨?_, ?_⟩ (by omega) (by rw [← hQ]; light_time)
      · intro e he
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> exact trivial
      · simp (disch := (set_option lincert false in omega)) only [List.map_cons, List.map_nil, Expr.val, Function.update_of_ne,
          Function.update_self, hl4, s4]
        rfl
    · simp [Cond.Holds, Expr.val, hl4, hl3]; exact_mod_cast hE0
  · rw [if_neg hE0]
    refine Ends.ite 0 ⟨by simpa [Expr.Safe] using hc 0 (by omega), trivial⟩
      (fun hcnd => absurd ?_ hE0) (fun _ => ?_) (by simp only [Expr.cost, Cond.cost]; omega)
    · have : (0 : ℤ) < E := by simpa [Cond.Holds, Expr.val, hl4, hl3] using hcnd
      exact_mod_cast this
    · refine Ends.skip ⟨hreg (sr2lcpWr w E) (sr2lcpWQr w E) l4 (fun _ _ _ _ => rfl)
        (by simp [sr2lcpWr, hE0, hl4]) (by simp [sr2lcpWQr, hE0, hl4]), fun h => absurd h hE0,
        fun _ _ => rfl⟩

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
# W16(a) affine kind: the math half of `sr2lakas_TR` (`ModSr2LayAffineKindRecipeTRMath`)

Prefix `sr2laktrm`. `sr2laktr_math_done : type_of% @sr2laktr_math`: for `n` with `8 ≤ bw σ` and
`c(bw) ≤ σ/4`, the concrete estimator `(sr2laktrDn, sr2laktrT L n)` meets `Sr2lakaTObl`, via
`sr2laka_posT_of_tests` / `sr2laka_degT_of_tests` with
* `mb = sr2latbMb lay Bq₀ Bq₁ cs` (`cs = sr2laktrCs`), `hmean = sr2latb_hmean` (sections from
  `sr2lsok_main_OK`/`pure_OK` at the class bounds, selection from `sr2laktrc_ok`);
* `Mu ≤ 3/4` (`sr2latb_Mu_le`, R4 threshold means, `Dn = 8`);
* `hpot` from `sr2laktrp_pot` (`8 Pot ≤ 25 KEY² N^{XX} ≤ N^{Kp}` for `N ≥ 25 Ck²`);
* `hbud = sr2laktru_bud`; `hX = sr2laktrp_hX`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Const

variable (L : Sr2LaySpec) (n : ℕ) (η : ℚ)

/-- Key constant `Ck` (of `sr2lakrk_key`). -/
noncomputable def sr2laktrmCk : ℝ :=
  4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ))

/-- Key exponent bound `Rk ≥ k + σ/4 + kη η`. -/
noncomputable def sr2laktrmRk : ℚ := ∑ j, |sr2stBlockK (L.blk j)| + 1 + sr2lakKη L n * η

/-- Inverse class-bound exponent `XX ≥ |x_0|, |x_1|`. -/
noncomputable def sr2laktrmXX : ℚ := sr2laktruXp L n η 0 + sr2laktruXp L n η 1

/-- The word exponent. -/
noncomputable def sr2laktrmKp : ℕ := 1 + ⌈2 * sr2laktrmRk L n η + sr2laktrmXX L n η⌉₊

/-- The threshold on `N`. -/
noncomputable def sr2laktrmN0 : ℕ := max 2 ⌈25 * sr2laktrmCk L n ^ 2⌉₊

/-- The budget constant. -/
noncomputable def sr2laktrmC0 : ℝ := 1 + sr2laktruCb L n η 0 + sr2laktruCb L n η 1

end Const

/-! ## Small facts -/

theorem sr2laktrm_cs_nonneg (L : Sr2LaySpec) (lay : Sr2lakLay) (β : ℕ) : 0 ≤ sr2laktrCs L lay β := by
  unfold sr2laktrCs sr2lakrlC
  have h17 : (1 : ℚ) ≤ 17 ^ (lay.ty β).rho := one_le_pow₀ (by norm_num)
  have hφ : (0 : ℚ) ≤ sr2lakrlPhi := by unfold sr2lakrlPhi; norm_num
  have : (0 : ℚ) ≤ (17 : ℚ) ^ (lay.ty β).rho - 1 := by linarith
  positivity

theorem sr2laktrm_U_nonneg {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (p k : ℕ) : 0 ≤ sr2laktrU L p k := by
  unfold sr2laktrU
  rcases hA : sr2lbqAff L k with _ | ⟨a, pw⟩
  · exact le_rfl
  · obtain ⟨j, -, hr⟩ := sr2lbqAff_inv hA
    have hAo := sr2la_affOK_of_blockOK (hL.blk j) hr
    dsimp only
    split_ifs
    · exact hAo.u_pos.le
    · exact hAo.v_pos.le

theorem sr2laktrm_hu {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) : ∀ p < L.np, ∀ α < L.na p, ∀ j : Fin L.nb,
      (L.alt j p α).u = (if p = 0 then sr2laktrU L 0 else sr2laktrU L 1) j.val := by
  intro p hp α hα j
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hs := sr2la_sel hk hL j hp hα
  rw [sr2la_np hk hL] at hp
  interval_cases p
  · rw [sr2la_alt0 hr hs]; simp only [↓reduceIte]; rw [sr2laktrb_U_of 0 (sr2lbqAff_eq j hr)]; simp
  · rw [sr2la_alt1 hr hs]; simp only [one_ne_zero, ↓reduceIte]
    rw [sr2laktrb_U_of 1 (sr2lbqAff_eq j hr)]; simp


/-! ## The pointwise word bound -/

/-- Generic form: `8 Pot ≤ 25 KEY² M` once `1/Bq_p ≤ M`. -/
theorem sr2laktrm_potA (lay : Sr2lakLay) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (u₀ u₁ : ℕ → ℚ)
    (hu₀ : ∀ g, 0 ≤ u₀ g) (hu₁ : ∀ g, 0 ≤ u₁ g) {Bq₀ Bq₁ : ℚ} (h₀ : 0 < Bq₀) (h₁ : 0 < Bq₁)
    (φ : Sr2lakDig lay) {Kr M : ℝ}
    (hKr : (((lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ : ℕ)) : ℝ) ≤ Kr) (hM1 : 1 ≤ M)
    (i0 : 1 / (Bq₀ : ℝ) ≤ M) (i1 : 1 / (Bq₁ : ℝ) ≤ M) :
    0 ≤ sr2lagPot (sr2lateTests lay inst π u₀ u₁ (sr2latbTh lay 8 Bq₀) (sr2latbTh lay 8 Bq₁)) φ ∧
    (((8 : ℚ) * sr2lagPot (sr2lateTests lay inst π u₀ u₁ (sr2latbTh lay 8 Bq₀)
      (sr2latbTh lay 8 Bq₁)) φ : ℚ) : ℝ) ≤ 25 * Kr ^ 2 * M := by
  obtain ⟨hP0, hP1⟩ := sr2laktrp_pot inst π u₀ u₁ hu₀ hu₁ h₀ h₁ φ
  refine ⟨hP0, ?_⟩
  set KEY : ℕ := lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ with hKEY
  have hS1 : 1 ≤ lay.labS * lay.labT := Nat.one_le_iff_ne_zero.2
    (by have := sr2lalb_labS_pos lay; have := sr2lalb_labT_pos lay; positivity)
  have h17 : 1 ≤ 17 ^ lay.dX * 17 ^ lay.dZ := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hKX : 17 ^ lay.dX ≤ KEY := by
    rw [hKEY]
    calc 17 ^ lay.dX ≤ (lay.labS * lay.labT) * (17 ^ lay.dX * 17 ^ lay.dZ) :=
          le_mul_of_one_le_of_le hS1 (Nat.le_mul_of_pos_right _ (by positivity))
      _ = _ := by ring
  have hKZ : 17 ^ lay.dZ ≤ KEY := by
    rw [hKEY]
    calc 17 ^ lay.dZ ≤ (lay.labS * lay.labT) * (17 ^ lay.dX * 17 ^ lay.dZ) :=
          le_mul_of_one_le_of_le hS1 (Nat.le_mul_of_pos_left _ (by positivity))
      _ = _ := by ring
  have hK1 : 1 ≤ KEY := le_trans (Nat.one_le_pow _ _ (by norm_num)) hKX
  have hNTb : sr2lagNTb lay ≤ KEY * KEY := by
    unfold sr2lagNTb; rw [hKEY]
    calc _ = lay.labS * lay.labT * lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ * 1 := by ring
      _ ≤ lay.labS * lay.labT * lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ *
          (17 ^ lay.dX * 17 ^ lay.dZ) := Nat.mul_le_mul_left _ h17
      _ = _ := by ring
  have hKr1 : (1 : ℝ) ≤ Kr := le_trans (by exact_mod_cast hK1) hKr
  have hc := (Rat.cast_le (K := ℝ)).2 hP1
  push_cast at hc
  push_cast
  have hT : ((sr2lagNTb lay : ℕ) : ℝ) ≤ Kr ^ 2 := by
    have : ((sr2lagNTb lay : ℕ) : ℝ) ≤ (KEY : ℝ) * KEY := by exact_mod_cast hNTb
    rw [sq]; exact this.trans (mul_le_mul hKr hKr (by positivity) (by linarith))
  have hX' : ((17 : ℝ) ^ lay.dX) ≤ Kr := le_trans (by exact_mod_cast hKX) hKr
  have hZ' : ((17 : ℝ) ^ lay.dZ) ≤ Kr := le_trans (by exact_mod_cast hKZ) hKr
  have hb0 : (0 : ℝ) < (Bq₀ : ℝ) := by exact_mod_cast h₀
  have hb1 : (0 : ℝ) < (Bq₁ : ℝ) := by exact_mod_cast h₁
  have hT0 : (0 : ℝ) ≤ ((sr2lagNTb lay : ℕ) : ℝ) := Nat.cast_nonneg _
  have e0 : ((sr2lagNTb lay : ℕ) : ℝ) / (16 * (Bq₀ : ℝ)) =
      ((sr2lagNTb lay : ℕ) : ℝ) / 16 * (1 / (Bq₀ : ℝ)) := by field_simp
  have e1 : ((sr2lagNTb lay : ℕ) : ℝ) / (16 * (Bq₁ : ℝ)) =
      ((sr2lagNTb lay : ℕ) : ℝ) / 16 * (1 / (Bq₁ : ℝ)) := by field_simp
  have f0 : ((sr2lagNTb lay : ℕ) : ℝ) / 16 * (1 / (Bq₀ : ℝ)) ≤ Kr ^ 2 / 16 * M :=
    mul_le_mul (by linarith) i0 (by positivity) (by positivity)
  have f1 : ((sr2lagNTb lay : ℕ) : ℝ) / 16 * (1 / (Bq₁ : ℝ)) ≤ Kr ^ 2 / 16 * M :=
    mul_le_mul (by linarith) i1 (by positivity) (by positivity)
  rw [e0, e1] at hc
  have hKK : Kr ≤ Kr ^ 2 * M := by nlinarith
  nlinarith

section Pot

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)

include hk hL in
/-- `1/Bq_p ≤ N^{XX}`. -/
theorem sr2laktrm_inv {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N)
    {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) (h5 : (5 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    (p : ℕ) (hp : p < 2) :
    (1 : ℝ) / (sr2laktrBq L n η N es p : ℝ) ≤ (N : ℝ) ^ ((sr2laktrmXX L n η : ℚ) : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  have hXX0 : 0 ≤ sr2laktruXp L n η 0 := sr2laktru_Xp_nonneg hk hL n hη.le 0
  have hXX1 : 0 ≤ sr2laktruXp L n η 1 := sr2laktru_Xp_nonneg hk hL n hη.le 1
  set XX := sr2laktrmXX L n η with hXXd
  obtain ⟨-, -, hUb, -⟩ := sr2laktrb_spec hk hL n h5 hη.le hηm hN hdom hp
  have hX := sr2laktru_absX hk hL n hη.le hdom p
  have hXp : sr2laktruXp L n η p ≤ XX := by
    rw [hXXd]; unfold sr2laktrmXX
    interval_cases p <;> linarith
  have hx : -XX ≤ sr2laktrX L n η N es p := by
    have := neg_abs_le (sr2laktrX L n η N es p); linarith
  have hUb' : (N : ℝ) ^ ((-XX : ℚ) : ℝ) ≤ sr2laktrUb L n η N es p := by
    have hD : (1 : ℝ) ≤ (2 : ℝ) ^ ((sr2lbqDc (sr2lbqK L n sr2laktrCm) (sr2laktrG L p)
        (sr2lakBw L n) : ℚ) : ℝ) :=
      Real.one_le_rpow (by norm_num) (by exact_mod_cast sr2laktrb_Dc_nonneg L n p)
    have hNx : (N : ℝ) ^ ((-XX : ℚ) : ℝ) ≤ (N : ℝ) ^ ((sr2laktrX L n η N es p : ℚ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by exact_mod_cast hx)
    have hx0 : (0 : ℝ) ≤ (N : ℝ) ^ ((sr2laktrX L n η N es p : ℚ) : ℝ) := by positivity
    have e : sr2laktrUb L n η N es p = (if p = 0 then (4 : ℝ) else 2) * (2 : ℝ) ^
        ((sr2lbqDc (sr2lbqK L n sr2laktrCm) (sr2laktrG L p) (sr2lakBw L n) : ℚ) : ℝ) *
        (N : ℝ) ^ ((sr2laktrX L n η N es p : ℚ) : ℝ) := by
      unfold sr2laktrUb sr2lcPow; rw [pow_zero, mul_one]; rfl
    rw [e]
    have hc : (1 : ℝ) ≤ (if p = 0 then (4 : ℝ) else 2) := by split_ifs <;> norm_num
    have h1 : (1 : ℝ) ≤ (if p = 0 then (4 : ℝ) else 2) * (2 : ℝ) ^ ((sr2lbqDc (sr2lbqK L n
        sr2laktrCm) (sr2laktrG L p) (sr2lakBw L n) : ℚ) : ℝ) := by nlinarith
    nlinarith
  have hpos : (0 : ℝ) < (N : ℝ) ^ ((-XX : ℚ) : ℝ) := by positivity
  calc (1 : ℝ) / (sr2laktrBq L n η N es p : ℝ) ≤ 1 / (N : ℝ) ^ ((-XX : ℚ) : ℝ) :=
        one_div_le_one_div_of_le hpos (hUb'.trans hUb)
    _ = _ := by rw [one_div, ← Real.rpow_neg hNp.le]; push_cast; ring_nf

include hk hL hbig in
/-- **`hpot`** at the concrete estimator. -/
theorem sr2laktrm_pot {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) {N : ℕ}
    (hN0 : sr2laktrmN0 L n ≤ N) {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (φ : Sr2lakDig (sr2lakLay L n η N es)) :
    0 ≤ sr2lagPot (sr2lateTests (sr2lakLay L n η N es) inst π (sr2laktrU L 0) (sr2laktrU L 1)
      (sr2latbTh (sr2lakLay L n η N es) 8 (sr2laktrBq L n η N es 0))
      (sr2latbTh (sr2lakLay L n η N es) 8 (sr2laktrBq L n η N es 1))) φ ∧
    (8 : ℚ) * sr2lagPot (sr2lateTests (sr2lakLay L n η N es) inst π (sr2laktrU L 0)
      (sr2laktrU L 1) (sr2latbTh (sr2lakLay L n η N es) 8 (sr2laktrBq L n η N es 0))
      (sr2latbTh (sr2lakLay L n η N es) 8 (sr2laktrBq L n η N es 1))) φ ≤
        ((N ^ sr2laktrmKp L n η : ℕ) : ℚ) := by
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN0
  have hN : 1 ≤ N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  have hXX : 0 ≤ sr2laktrmXX L n η := by
    unfold sr2laktrmXX
    have := sr2laktru_Xp_nonneg hk hL n hη.le 0
    have := sr2laktru_Xp_nonneg hk hL n hη.le 1
    linarith
  have hM1 : (1 : ℝ) ≤ (N : ℝ) ^ ((sr2laktrmXX L n η : ℚ) : ℝ) :=
    Real.one_le_rpow hN1 (by exact_mod_cast hXX)
  -- KEY ≤ Ck N^{Rk}
  have hKey := sr2lakrk_key hk hL n hbig hη hηm hN hdom 0
  have hRk : L.k (es.map (srExchRate N)) + sr2LSlack / 4 + sr2lakKη L n * η ≤ sr2laktrmRk L n η := by
    unfold sr2laktrmRk
    have h1 := (le_abs_self _).trans (sr2laktru_mix_abs hL hdom (fun j => sr2stBlockK (L.blk j)))
    have hσ : sr2LSlack ≤ 1 := by sr2_slack
    have : L.k (es.map (srExchRate N)) ≤ ∑ j, |sr2stBlockK (L.blk j)| := h1
    linarith
  have hKr : (((sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT *
      17 ^ (sr2lakLay L n η N es).dX * 17 ^ (sr2lakLay L n η N es).dZ : ℕ) : ℝ) ≤
      sr2laktrmCk L n * (N : ℝ) ^ ((sr2laktrmRk L n η : ℚ) : ℝ) := by
    refine hKey.trans ?_
    unfold sr2lcPow sr2laktrmCk
    rw [pow_zero, mul_one]
    gcongr
  have h5 : (5 : ℚ) ≤ sr2lakBw L n * sr2LSlack := by linarith
  obtain ⟨hP0, hP1⟩ := sr2laktrm_potA (sr2lakLay L n η N es) inst π (sr2laktrU L 0)
    (sr2laktrU L 1) (sr2laktrm_U_nonneg hk hL 0) (sr2laktrm_U_nonneg hk hL 1)
    (sr2laktrb_Bq_pos L n η N es 0) (sr2laktrb_Bq_pos L n η N es 1) φ hKr hM1
    (sr2laktrm_inv hk hL n hη hηm hN hdom h5 0 (by norm_num))
    (sr2laktrm_inv hk hL n hη hηm hN hdom h5 1 (by norm_num))
  refine ⟨hP0, ?_⟩
  have hCk0 : 0 ≤ sr2laktrmCk L n := by unfold sr2laktrmCk; positivity
  have hCN : 25 * sr2laktrmCk L n ^ 2 ≤ (N : ℝ) := by
    have h := Nat.le_ceil (25 * sr2laktrmCk L n ^ 2)
    have h2 : ((⌈25 * sr2laktrmCk L n ^ 2⌉₊ : ℕ) : ℝ) ≤ N := by
      exact_mod_cast le_trans (le_max_right _ _) hN0
    linarith
  set E : ℚ := 2 * sr2laktrmRk L n η + sr2laktrmXX L n η with hE
  have hNE : ((N : ℝ) ^ ((sr2laktrmRk L n η : ℚ) : ℝ)) ^ 2 *
      (N : ℝ) ^ ((sr2laktrmXX L n η : ℚ) : ℝ) = (N : ℝ) ^ ((E : ℚ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNp.le, ← Real.rpow_add hNp, hE]
    congr 1; push_cast; ring
  have hEc : (N : ℝ) ^ ((E : ℚ) : ℝ) ≤ (N : ℝ) ^ (⌈E⌉₊ : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by exact_mod_cast Nat.le_ceil E)
  have hfinal : 25 * (sr2laktrmCk L n * (N : ℝ) ^ ((sr2laktrmRk L n η : ℚ) : ℝ)) ^ 2 *
      (N : ℝ) ^ ((sr2laktrmXX L n η : ℚ) : ℝ) ≤ ((N ^ sr2laktrmKp L n η : ℕ) : ℝ) := by
    have h0 : (0 : ℝ) ≤ (N : ℝ) ^ ((E : ℚ) : ℝ) := by positivity
    calc 25 * (sr2laktrmCk L n * (N : ℝ) ^ ((sr2laktrmRk L n η : ℚ) : ℝ)) ^ 2 *
          (N : ℝ) ^ ((sr2laktrmXX L n η : ℚ) : ℝ)
        = 25 * sr2laktrmCk L n ^ 2 * (N : ℝ) ^ ((E : ℚ) : ℝ) := by rw [← hNE]; ring
      _ ≤ (N : ℝ) * (N : ℝ) ^ (⌈E⌉₊ : ℕ) := by gcongr
      _ = _ := by
          unfold sr2laktrmKp
          rw [← hE]; push_cast; ring
  have h := hP1.trans hfinal
  exact_mod_cast h

end Pot

/-! ## The obligation -/

section Obl

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (hset : Sr2StepSetup S L) (n : ℕ) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
  (hcb : 2 * (∑ j, (sr2lbqK L n sr2laktrCm j : ℚ)) / sr2lakBw L n ≤ sr2LSlack / 4)

include hk hL hset hbig hcb in
/-- **The math half** at a fixed good `n`. -/
theorem sr2laktrm_obl : Sr2lakaTObl S L n sr2laktrDn (sr2laktrT L n) := by
  intro η hη hηm
  have hCb0 := sr2laktruCb_nonneg L n η 0
  have hCb1 := sr2laktruCb_nonneg L n η 1
  refine ⟨sr2laktrmN0 L n, sr2laktrmC0 L n η, sr2laktrmKp L n η,
    le_trans (by norm_num) (le_max_left _ _), by unfold sr2laktrmC0; linarith, ?_⟩
  intro lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN0 pre hok hnTy
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN0
  have hN : 1 ≤ N := by omega
  have hdom := pre.dom
  have hsz := pre.size
  have hdec := pre.pool.2.1
  have h5 : (5 : ℚ) ≤ sr2lakBw L n * sr2LSlack := by linarith
  -- names
  set lay := sr2lakLay L n η N es with hlay
  set Bq₀ := sr2laktrBq L n η N es 0 with hBq₀
  set Bq₁ := sr2laktrBq L n η N es 1 with hBq₁
  set cs : ℕ → ℚ := sr2laktrCs L lay with hcsd
  have h₀ : 0 < Bq₀ := sr2laktrb_Bq_pos L n η N es 0
  have h₁ : 0 < Bq₁ := sr2laktrb_Bq_pos L n η N es 1
  have hθ₀ : 0 < sr2latbTh lay 8 Bq₀ := sr2latbTh_pos lay (by norm_num) h₀
  have hθ₁ : 0 < sr2latbTh lay 8 Bq₁ := sr2latbTh_pos lay (by norm_num) h₁
  have hu₀ := sr2laktrm_U_nonneg hk hL 0
  have hu₁ := sr2laktrm_U_nonneg hk hL 1
  -- sections
  have hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy := hok.blkTy_lt
  have hmskF : ∀ β < lay.nB, ∀ m ∈ (lay.ty β).fM, m < 2 ^ 17 := fun β hβ m hm =>
    hok.mask_lt _ (hty β hβ) m (List.mem_append_left _ hm)
  have hmskO : ∀ β < lay.nB, ∀ m ∈ (lay.ty β).oM, m < 2 ^ 17 := fun β hβ m hm =>
    hok.mask_lt _ (hty β hβ) m (List.mem_append_right _ hm)
  have hJ : lay.JT ≤ lay.dX + lay.SP := sr2lakrj_JT_le L n η N es
  have hNI : ∀ a b : ℚ, ((sr2lakrlNI [a, b] : ℕ) : ℚ) = ((sr2laktrCm : ℕ) : ℚ) := fun _ _ => rfl
  have spec0 := sr2laktrb_spec hk hL n h5 hη.le hηm hN hdom (p := 0) (by norm_num)
  have spec1 := sr2laktrb_spec hk hL n h5 hη.le hηm hN hdom (p := 1) (by norm_num)
  have hB₀ : Sr2lateSecOK lay (sr2laktrU L 0) 0 Bq₀ := by
    refine sr2lsok_main_OK (sr2laktrU L 0) hu₀ hty
      (fun β => sr2lbqYty L 0 (lay.blkTy β)) (fun β j => sr2lbq_Ypos hk hL 0 _ j) hmskF hmskO hJ
      (fun _ => (sr2laktrCm : ℚ)) (fun β hβ => ?_) Bq₀ (fun ls _ lt _ => ?_)
    · have h := ((sr2laktrc_ok hk hL n η N es β hβ).1 (sr2laktrU L 0 (lay.blkTy β)) (by simp [hlay])).2
      rw [hNI] at h; exact h
    · have h := spec0.2.1 ls lt
      unfold sr2laktrSec at h; simp only [↓reduceIte] at h; exact h
  have hB₁ : Sr2lateSecOK lay (sr2laktrU L 1) 1 Bq₁ := by
    refine sr2lsok_pure_OK (sr2laktrU L 1) hu₁ hty
      (fun β => sr2lbqYty L 1 (lay.blkTy β)) (fun β j => sr2lbq_Ypos hk hL 1 _ j) hmskO hJ
      (fun _ => (sr2laktrCm : ℚ)) (fun β hβ => ?_) Bq₁ (fun ls _ lt _ => ?_)
    · have h := ((sr2laktrc_ok hk hL n η N es β hβ).1 (sr2laktrU L 1 (lay.blkTy β)) (by simp [hlay])).1
      rw [hNI] at h; exact h
    · have h := spec1.2.1 ls lt
      unfold sr2laktrSec at h; simp only [one_ne_zero, ↓reduceIte] at h; exact h
  have hcs : ∀ β < lay.nB, sr2lktSelOrb (cs β) (sr2ltkTab lay β) := fun β hβ =>
    (sr2laktrc_ok hk hL n η N es β hβ).2
  -- means
  set mb := sr2latbMb lay Bq₀ Bq₁ cs with hmbd
  have hmb : ∀ i, 0 ≤ mb i :=
    sr2latb_mb_nonneg lay cs h₀.le h₁.le (fun β => sr2laktrm_cs_nonneg L lay β)
  have hmean := sr2latb_hmean lay inst π (sr2laktrU L 0) (sr2laktrU L 1)
    (sr2latbTh lay 8 Bq₀) (sr2latbTh lay 8 Bq₁) hB₀ hB₁ cs hcs
  have hX8 : mb 2 ≤ 1 / 8 := sr2lakr4_X hk hL n η N es hbig
  have hK8 : mb 3 ≤ 1 / 8 := sr2lakr4_K hk hL n η N es hbig cs fun β hβ => by
    have h := sr2laktrc_cs hk hL n η N es hbig β hβ
    refine ⟨h.1, ?_⟩
    have := h.2
    show 8 * (1 + sr2laktrCs L lay β) ≤ 2 ^ 8
    linarith
  have hP8 : mb 4 ≤ 1 / 8 := sr2lakr4_PI hk hL n η N es hbig
  have hMu34 : sr2lakaMu lay inst π (sr2laktrU L 0) (sr2laktrU L 1) (sr2latbTh lay 8 Bq₀)
      (sr2latbTh lay 8 Bq₁) mb (sr2laktrDn η N es) ≤ 3 / 4 :=
    sr2latb_Mu_le lay inst π (sr2laktrU L 0) (sr2laktrU L 1) h₀ h₁ cs hX8 hK8 hP8 (Dn := 8) le_rfl
  have hMu : sr2lakaMu lay inst π (sr2laktrU L 0) (sr2laktrU L 1) (sr2latbTh lay 8 Bq₀)
      (sr2latbTh lay 8 Bq₁) mb (sr2laktrDn η N es) < 1 := by linarith
  -- word
  have hD8 : ((sr2laktrDn η N es : ℕ) : ℚ) = 8 := by unfold sr2laktrDn; norm_num
  have hpot : ∀ φ : Sr2lakDig lay,
      0 ≤ sr2lagPot (sr2lateTests lay inst π (sr2laktrU L 0) (sr2laktrU L 1)
        (sr2latbTh lay 8 Bq₀) (sr2latbTh lay 8 Bq₁)) φ ∧
      ((sr2laktrDn η N es : ℕ) : ℚ) * sr2lagPot (sr2lateTests lay inst π (sr2laktrU L 0)
        (sr2laktrU L 1) (sr2latbTh lay 8 Bq₀) (sr2latbTh lay 8 Bq₁)) φ ≤
        ((N ^ sr2laktrmKp L n η : ℕ) : ℚ) := fun φ => by
    rw [hD8]; exact sr2laktrm_pot hk hL n hbig hη hηm hN0 hdom inst π φ
  have hX : ∀ φ : Sr2lakDig lay,
      sr2lagPe (sr2laktrDn η N es) (sr2lateTests lay inst π (sr2laktrU L 0) (sr2laktrU L 1)
        (sr2latbTh lay 8 Bq₀) (sr2latbTh lay 8 Bq₁)) (sr2lcDigits φ) ≤
        sr2lagPe (sr2laktrDn η N es) (sr2lateTests lay inst π (sr2laktrU L 0) (sr2laktrU L 1)
          (sr2latbTh lay 8 Bq₀) (sr2latbTh lay 8 Bq₁)) [] →
      (∀ i : Fin (sr2lateTests lay inst π (sr2laktrU L 0) (sr2laktrU L 1)
          (sr2latbTh lay 8 Bq₀) (sr2latbTh lay 8 Bq₁)).length,
        ((((sr2lateTests lay inst π (sr2laktrU L 0) (sr2laktrU L 1)
          (sr2latbTh lay 8 Bq₀) (sr2latbTh lay 8 Bq₁)).get i).1 φ : ℚ) : ℝ) ≤
          (((sr2lateTests lay inst π (sr2laktrU L 0) (sr2laktrU L 1)
            (sr2latbTh lay 8 Bq₀) (sr2latbTh lay 8 Bq₁)).get i).2 : ℝ) *
            sr2lakaMu lay inst π (sr2laktrU L 0) (sr2laktrU L 1) (sr2latbTh lay 8 Bq₀)
              (sr2latbTh lay 8 Bq₁) mb (sr2laktrDn η N es)) →
      ((sr2lagRepsX φ).card : ℝ) * 17 ^ lay.dX ≤ 2 * 2 ^ (17 * lay.mF) := fun φ _ hfin =>
    sr2laktrp_hX inst π (sr2laktrU L 0) (sr2laktrU L 1) _ _ hMu φ hfin
  have hD : 0 < sr2laktrDn η N es := by unfold sr2laktrDn; norm_num
  refine ⟨fun hR hJ' => ?_, fun _ => ?_⟩
  · have hnp : L.np ≤ 2 := (sr2la_np hk hL).le
    have hMu1 : sr2lakaMu lay inst π (sr2laktrU L 0) (sr2laktrU L 1) (sr2latbTh lay 8 Bq₀)
        (sr2latbTh lay 8 Bq₁) mb (sr2laktrDn η N es) ≤ 1 := by linarith
    have hCC0 : sr2laktruCb L n η 0 ≤ sr2laktrmC0 L n η := by unfold sr2laktrmC0; linarith
    have hCC1 : sr2laktruCb L n η 1 ≤ sr2laktrmC0 L n η := by unfold sr2laktrmC0; linarith
    refine sr2laka_posT_of_tests (rc := sr2lakRecipeOf S L n sr2laktrDn (sr2laktrT L n))
      hR hJ' hok hnTy.symm hdec hN2 hnp (sr2laktrU L 0) (sr2laktrU L 1) hu₀ hu₁
      (sr2laktrm_hu hk hL) hθ₀ hθ₁ rfl hD mb hmb hmean hMu hpot ?_ hX
    intro p hp α hα
    rw [sr2la_np hk hL] at hp
    interval_cases p
    · simp only [↓reduceIte]
      exact (sr2laktru_bud hk hL hset n hbig hcb hη hηm hN hdom hsz (p := 0) (by norm_num) hα
        hMu1).trans (sr2latb_pow_mono hN hCb0 hCC0 (Nat.zero_le _) le_rfl)
    · simp only [one_ne_zero, ↓reduceIte]
      exact (sr2laktru_bud hk hL hset n hbig hcb hη hηm hN hdom hsz (p := 1) (by norm_num) hα
        hMu1).trans (sr2latb_pow_mono hN hCb1 hCC1 (Nat.zero_le _) le_rfl)
  · exact sr2laka_degT_of_tests (rc := sr2lakRecipeOf S L n sr2laktrDn (sr2laktrT L n))
      (sr2laktrU L 0) (sr2laktrU L 1) hθ₀ hθ₁ rfl hD mb hmb hmean hMu hpot hX

end Obl

/-- **`sr2laktr_math`**: take `n` with `8 ≤ bw σ` and `c(bw) ≤ σ/4`. -/
theorem sr2laktr_math_done : stub_pi% @sr2laktr_math.stmt := by
  intro S L hk hL hset m har hlam hbd
  obtain ⟨n1, h1⟩ := sr2lakrk_bw_big hk hL
  obtain ⟨B0, -, hcbw⟩ := sr2lbq_cbw L sr2laktrCm
  obtain ⟨n2, h2⟩ := sr2lakrk_bw_ge hk hL B0
  refine ⟨max n1 n2, fun n hn _ => ?_⟩
  exact sr2laktrm_obl hk hL hset n (h1 n (le_of_max_le_left hn))
    (hcbw n (h2 n (le_of_max_le_right hn)))

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Root Primary Top-Level Driver Helpers & Stage 3–4 (`ModSrRootPrimaryPlanTopStage`)

Provides:
1. `srSolvesN_behind_sol`, `srRoot_B_le_L`, `sr_eyMask_mem_eq`, `sr_store_ctx_step`.
2. `srRootHist_incProd_rate_anyQ`: unconditional `T_hist xPars ≤ C * n ^ srCeilExp` for ALL
   `q : ℕ` with `q ≤ 4 * n ^ srContactCert.p` via `srRootHistIncRate_done 1`.
3. `srRootPrimarySolve_stage34_ends`: exact Light-RAM `Ends` proof for Stage 3 (26-word
   `TALLY_CTX` stores) and Stage 4 (`nRounds` load → `sr2crRecoveryLoop_ends` with
   `srRootPrimaryTally_spec` → `srKnownToSubSols_ends_masked`).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light Filter

/-! ## 1. Small Helpers -/

lemma srTs_q1 (t : ℕ) : t + 2 ≤ 4 * (t + 1) * (t + 1) := by nlinarith
lemma srTs_q2 (t : ℕ) : t ≤ 4 * (t + 1) * (t + 1) := by nlinarith
lemma srTs_q3 (t : ℕ) : t * t ≤ 4 * (t + 1) * (t + 1) := by nlinarith
lemma srTs_idx_lt {i j n : ℕ} (hi : i < n) (hj : j < n) : i * n + j < n * n := by nlinarith

lemma srTs_castFin_inj {a b : ℕ} (h : a = b) {c1 c2 : Fin a}
    (e : (h ▸ c1 : Fin b) = h ▸ c2) : c1 = c2 := by
  subst h; exact e

lemma srTs_castFin_cancel {a b : ℕ} (h : a = b) (c : Fin b) :
    (h ▸ (h.symm ▸ c : Fin a) : Fin b) = c := by
  subst h; rfl

lemma srSolvesN_behind_sol {task : TaskN} {P_pre P_a : Program} {i_a : ℕ}
    {T_a : List ℕ → ℕ} {need_a : List ℕ → Need}
    (hSol : SolvesN task P_a i_a T_a need_a) :
    SolvesN task (Program.behind P_pre P_a) (i_a + P_pre.length) T_a need_a := by
  have ⟨body, hget, _⟩ := hSol
  refine ⟨body.shift P_pre.length, Program.getElem?_behind_right P_pre hget, ?_⟩
  intro R lim dp x μ fr hpre hneed
  have hm := srSolvesN_behind (P_pre := P_pre) (R := R) hSol hpre hneed
  rcases hm with ⟨b', hb', hend⟩
  have hgetR : (Program.behind P_pre P_a ++ R)[i_a + P_pre.length]? =
      some (body.shift P_pre.length) := by
    rw [List.getElem?_append_left
      (List.getElem?_eq_some_iff.mp (Program.getElem?_behind_right P_pre hget)).1]
    exact Program.getElem?_behind_right P_pre hget
  rw [hgetR] at hb'
  cases hb'
  exact hend

lemma srRoot_B_le_L {n K kThreshNum : ℕ}
    (hn40 : 2 ^ 40 ≤ n) (hk_hi : kThreshNum < 90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (hK_le : K ≤ srRootKThresh kThreshNum n) :
    Nat.log2 (8 * K) + 1 ≤ Nat.log2 n + 1 := by
  have hlog_mono : ∀ a b : ℕ, a ≤ b → Nat.log2 a ≤ Nat.log2 b := by
    intro a b hab
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right hab
  have hlog40 : 40 ≤ Nat.log2 n := by
    have h1 := hlog_mono (2 ^ 40) n hn40
    rwa [sr_log2_two_pow] at h1
  have he_le : (Nat.log2 n * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ≤ Nat.log2 n - 4 := by
    apply Nat.div_le_of_le_mul
    have h1 : Nat.log2 n * kThreshNum ≤ Nat.log2 n * 90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
      Nat.mul_le_mul_left _ hk_hi.le
    omega
  have h8K_le : 8 * K ≤ 2 ^ (Nat.log2 n - 1) := by
    have h1 : 8 * K ≤ 8 * 2 ^ ((Nat.log2 n * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) :=
      Nat.mul_le_mul_left 8 hK_le
    have h2 : 8 * 2 ^ ((Nat.log2 n * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) =
        2 ^ (3 + (Nat.log2 n * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
      rw [pow_add]; norm_num
    rw [h2] at h1
    exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlog8K : Nat.log2 (8 * K) ≤ Nat.log2 n - 1 := by
    have h1 := hlog_mono _ _ h8K_le
    rwa [sr_log2_two_pow] at h1
  omega

lemma sr_eyMask_mem_eq {x : ListInst} {μ μ1 : ℕ → ℤ} {fr : ℕ}
    (hpre : x.Pre μ fr) (hpres1 : ∀ a < fr, μ1 a = μ a) (i j : Fin x.n) :
    μ1 (x.ey + j.val * x.n + i.val) = if srRootEyMask x i j = true then 1 else 0 := by
  have hidx_lt : j.val * x.n + i.val < x.n * x.n := by nlinarith [j.isLt, i.isLt]
  have hlt : x.ey + j.val * x.n + i.val < fr := by
    have h1 := hpre.belowEY; have h2 := hpre.belowOut; omega
  rw [hpres1 _ hlt]
  have hm := hpre.segEY (j.val * x.n + i.val) (by rw [hpre.lenEY]; exact hidx_lt)
  have hadd : x.ey + (j.val * x.n + i.val) = x.ey + j.val * x.n + i.val := by omega
  rw [← hadd, hm]
  unfold srRootEyMask mget
  have hget : x.EY.getD (j.val * x.n + i.val) 0 =
      x.EY[j.val * x.n + i.val]'(by rw [hpre.lenEY]; exact hidx_lt) :=
    List.getD_eq_getElem _ _ (by rw [hpre.lenEY]; exact hidx_lt)
  have hbin := hpre.bitEY _ (List.getElem_mem (by rw [hpre.lenEY]; exact hidx_lt))
  rw [hget]
  rcases hbin with h0 | h1
  · simp [h0]
  · simp [h1]

lemma sr_store_ctx_step {lim : Limits} {P : Program} {dp : ℕ}
    {loc : ℕ → ℤ} {μ : ℕ → ℤ} {TALLY_CTX idx reg T : ℕ} {val : ℤ}
    {rest : Stmt} {Q : State → Prop}
    (h39 : loc 39 = (TALLY_CTX : ℤ)) (hreg : loc reg = val)
    (hsp : TALLY_CTX + idx < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hidxw : (idx : ℤ) ≤ lim.word) (hT : 10 ≤ T)
    (hrest : Ends lim P dp rest ⟨loc, Function.update μ (TALLY_CTX + idx) val⟩ (T - 10) Q) :
    Ends lim P dp (.store (v 39 +' k idx) (v reg) ;; rest) ⟨loc, μ⟩ T Q := by
  have ha : SrGives lim ⟨loc, μ⟩ (v 39 +' k idx) ((TALLY_CTX + idx : ℕ) : ℤ) :=
    sr_gv_addN (sr_gv_var h39) (sr_gv_const (c := idx) hidxw) (by omega)
  refine sr_storeThen (TALLY_CTX + idx) val ?_ ⟨ha, sr_gv_var hreg, hsp⟩
    (by simp only [Expr.cost]; omega)
  exact hrest.mono (by simp only [Expr.cost]; omega) (fun _ h => h)

/-! ## 2. Unconditional Demand-Histogram Rate for Arbitrary `q ≤ 4 * n^srP` -/


/-! ## 3. Stage 3–4 Verification (`srRootPrimarySolve_stage34_ends`) -/

/-- Exact statement of Stage 3 (26-word `TALLY_CTX` writes) + Stage 4 (`nRounds` load →
`srOracleFreeRecoveryLoopBody` → `srKnownToSubSolsBody`) in `srRootPrimarySolveBody`. -/
def srRootPrimaryStage34Stmt (iRecov iKnownToSols : ℕ) : Stmt :=
  .store (v 39 +' k 0) (v 54) ;;  .store (v 39 +' k 1) (v 51) ;;
  .store (v 39 +' k 2) (v 52) ;;  .store (v 39 +' k 3) (v 47) ;;
  .store (v 39 +' k 4) (v 48) ;;  .store (v 39 +' k 5) (v 49) ;;
  .store (v 39 +' k 6) (v 50) ;;  .store (v 39 +' k 7) (v 0) ;;
  .store (v 39 +' k 8) (v 1) ;;   .store (v 39 +' k 9) (v 3) ;;
  .store (v 39 +' k 10) (v 2) ;;  .store (v 39 +' k 11) (v 19) ;;
  .store (v 39 +' k 12) (v 5) ;;  .store (v 39 +' k 13) (v 6) ;;
  .store (v 39 +' k 14) (v 7) ;;  .store (v 39 +' k 15) (v 8) ;;
  .store (v 39 +' k 16) (v 9) ;;  .store (v 39 +' k 17) (v 10) ;;
  .store (v 39 +' k 18) (v 14) ;; .store (v 39 +' k 19) (v 27) ;;
  .store (v 39 +' k 20) (v 28) ;; .store (v 39 +' k 21) (v 29) ;;
  .store (v 39 +' k 22) (v 30) ;; .store (v 39 +' k 23) (v 31) ;;
  .store (v 39 +' k 24) (v 38) ;; .store (v 39 +' k 25) (v 53) ;;
  .set 56 (M (v 4 +' k 3)) ;;
  .call iRecov [v 56, v 0, v 18, v 19, v 54, v 55, v 22, v 40, v 32,
                v 41, v 42, v 43, v 46, v 39, v 44, v 45] 57 ;;
  .call iKnownToSols [v 57, v 0, v 1, v 40, v 28, v 29, v 30, v 5, v 12] 0

set_option maxHeartbeats 1600000 in
theorem srRootPrimarySolve_stage34_ends {lim : Limits} {P : Program} {dp : ℕ}
    {iPlan iBins iDebits iSubAcc iAdapt iTally iHash iBitSuf iTryPool iSubKnown iColl iSelect
      iBitSelect iPeel iRecov iKnownToSols : ℕ}
    {x : ListInst} {w fr R B L M_p C tPlan tBins tDebits : ℕ}
    {PARAM_OUT T_TAB E_OFF E_I E_D L_OFF L_VAL SOLS_OUT T_MASKED READ_BLK READ_I READ_D READ_IDX
      CANDS H_FULL TALLY_CTX KNOWN POOL_OUT CHOSEN COLL_ARR AUX COLL_OUT BUCKETS RAW_OUT
      ACC_CNT ACC_SUM NPIECES_CELL BDESC_BASE RDESC_BASE PLAN_SCR : ℕ}
    {loc μ1 μ6 : ℕ → ℤ}
    {readBlk readI : Fin R → Fin x.n} {readD : Fin R → ZMod (2 ^ w)}
    (hpSubAcc : P[iSubAcc]? = some srSubAccFromRawBody)
    (hpAdapt : P[iAdapt]? = some srAdaptBucketsBody)
    (hpTally : P[iTally]? = some (srRootPrimaryTallyBody iPlan iBins iDebits iSubAcc iAdapt))
    (hpHash : P[iHash]? = some srPrimeParityHashBody)
    (hpBitSuf : P[iBitSuf]? = some srBitSufArrBody)
    (hpTryPool : P[iTryPool]? = some (srBuildTryPoolBody iHash))
    (hpSubKnown : P[iSubKnown]? = some srSubtractKnownBody)
    (hpColl : P[iColl]? = some srOracleFreeCollBody)
    (hpSelect : P[iSelect]? = some srGreedyBitSelectBody)
    (hpBitSelect : P[iBitSelect]? = some (srOracleFreeBitSelectBody iBitSuf iTryPool iTally iSubKnown iColl iSelect))
    (hpPeel : P[iPeel]? = some srTwoMarkPeelBody)
    (hpRecov : P[iRecov]? = some (srOracleFreeRecoveryLoopBody iBitSelect iTally iSubKnown iPeel))
    (hpKnownToSols : P[iKnownToSols]? = some srKnownToSubSolsBody)
    (hq : x.q = 2 ^ w) (hn1 : 1 ≤ x.n) (hL2 : 2 ≤ L) (hBL : B ≤ L) (hnL : x.n ≤ 2 ^ L)
    (h8K : 8 * x.K ≤ 2 ^ B) (hR_le : R ≤ x.n * x.n)
    (hPcard : L ^ 3 ≤ (Nat.primesLE (2 ^ M_p - 1)).card)
    (hC_eq : C = (Nat.primesLE (2 ^ M_p - 1)).card * 2 ^ M_p)
    (hC_le : C ≤ 2 ^ M_p * 2 ^ M_p)
    (hdp : dp + 8 < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word) (hw1024 : (1024 : ℤ) ≤ lim.word)
    (hw2Q : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hw_L : ((2 * 2 ^ L + 1 : ℕ) : ℤ) ≤ lim.word)
    (hw_M : ((2 ^ M_p : ℕ) : ℤ) ≤ lim.word)
    (hw_coll : ((4 * (x.n * x.n * x.K + 1) * (x.n * x.n * x.K + 1) : ℕ) : ℤ) ≤ lim.word)
    -- Arena layout inequalities
    (hfr_P : fr ≤ PARAM_OUT) (hP_T : PARAM_OUT + 64 ≤ T_TAB)
    (hT_S : T_TAB + x.n * x.n ≤ SOLS_OUT)
    (hS_TM : SOLS_OUT + 5 * (x.n * x.n) * x.K + 1 ≤ T_MASKED)
    (hTM_RB : T_MASKED + x.n * x.n ≤ READ_BLK)
    (hRB_RI : READ_BLK + x.n * x.n ≤ READ_I)
    (hRI_RD : READ_I + x.n * x.n ≤ READ_D)
    (hRD_Ca : READ_D + x.n * x.n ≤ CANDS)
    (hCa_TC : CANDS + 2 * (2 ^ M_p * 2 ^ M_p) ≤ TALLY_CTX)
    (hTC_K : TALLY_CTX + 32 = KNOWN)
    (hK_P : KNOWN + 2 * (x.n * x.n * x.K + x.n * x.n * 2 ^ B) = POOL_OUT)
    (hP_Ch : POOL_OUT + x.n = CHOSEN)
    (hCh_Co : CHOSEN + 2 * B = COLL_ARR)
    (hCo_A : COLL_ARR + 2 ^ M_p * 2 ^ M_p = AUX)
    (hA_CO : AUX + (2 * L + M_p + 3 * x.n) = COLL_OUT)
    (hCO_B : COLL_OUT + 1 = BUCKETS)
    (hB_R : BUCKETS + 3 * (x.n * x.n) * 2 ^ B = RAW_OUT)
    (hR_AC : RAW_OUT + 2 * (x.n * x.n) * 2 ^ B = ACC_CNT)
    (hAC_AS : ACC_CNT + (x.n * x.n) * 2 ^ B = ACC_SUM)
    (hAS_NP : ACC_SUM + (x.n * x.n) * 2 ^ B = NPIECES_CELL)
    (hNP_BD : NPIECES_CELL + 1 = BDESC_BASE)
    (hBD_RD : BDESC_BASE + 56 * (x.n * x.n) = RDESC_BASE)
    (hRD_PS : RDESC_BASE + 96 * (x.n * x.n) = PLAN_SCR)
    (hPS_sp : PLAN_SCR ≤ lim.space)
    -- Register values in `loc`
    (hl0 : loc 0 = (x.n : ℤ)) (hl1 : loc 1 = (x.q : ℤ)) (hl2 : loc 2 = (x.K : ℤ))
    (hl3 : loc 3 = ((w + 1 : ℕ) : ℤ)) (hl4 : loc 4 = (PARAM_OUT : ℤ)) (hl5 : loc 5 = (T_TAB : ℤ))
    (hl6 : loc 6 = (E_OFF : ℤ)) (hl7 : loc 7 = (E_I : ℤ)) (hl8 : loc 8 = (E_D : ℤ))
    (hl9 : loc 9 = (L_OFF : ℤ)) (hl10 : loc 10 = (L_VAL : ℤ)) (hl12 : loc 12 = (SOLS_OUT : ℤ))
    (hl14 : loc 14 = (x.ey : ℤ)) (hl18 : loc 18 = (L : ℤ)) (hl19 : loc 19 = (B : ℤ))
    (hl22 : loc 22 = (M_p : ℤ)) (hl27 : loc 27 = (T_MASKED : ℤ)) (hl28 : loc 28 = (READ_BLK : ℤ))
    (hl29 : loc 29 = (READ_I : ℤ)) (hl30 : loc 30 = (READ_D : ℤ)) (hl31 : loc 31 = (READ_IDX : ℤ))
    (hl32 : loc 32 = (CANDS : ℤ)) (hl38 : loc 38 = (H_FULL : ℤ)) (hl39 : loc 39 = (TALLY_CTX : ℤ))
    (hl40 : loc 40 = (KNOWN : ℤ)) (hl41 : loc 41 = (POOL_OUT : ℤ)) (hl42 : loc 42 = (CHOSEN : ℤ))
    (hl43 : loc 43 = (COLL_ARR : ℤ)) (hl44 : loc 44 = (AUX : ℤ)) (hl45 : loc 45 = (COLL_OUT : ℤ))
    (hl46 : loc 46 = (BUCKETS : ℤ)) (hl47 : loc 47 = (RAW_OUT : ℤ)) (hl48 : loc 48 = (ACC_CNT : ℤ))
    (hl49 : loc 49 = (ACC_SUM : ℤ)) (hl50 : loc 50 = (NPIECES_CELL : ℤ))
    (hl51 : loc 51 = (BDESC_BASE : ℤ)) (hl52 : loc 52 = (RDESC_BASE : ℤ))
    (hl53 : loc 53 = (PLAN_SCR : ℤ)) (hl54 : loc 54 = (R : ℤ)) (hl55 : loc 55 = (C : ℤ))
    -- Memory contents in `μ6`
    (hpres6_fr : ∀ a < fr, μ6 a = μ1 a)
    (hnRounds_m : μ6 (PARAM_OUT + 3) = ((Nat.log 4 (x.n * x.n * x.K + 1) + 1 : ℕ) : ℤ))
    (hT6 : ∀ i j : Fin x.n, μ6 (T_TAB + i.val * x.n + j.val) = (((rootInstOfListInst x w).T i j).val : ℤ))
    (hRmem6 : ∀ r : Fin R, μ6 (READ_BLK + r.val) = ((readBlk r).val : ℤ) ∧
      μ6 (READ_I + r.val) = ((readI r).val : ℤ) ∧
      μ6 (READ_D + r.val) = ((readD r).val : ℤ))
    (hCands6 : ∀ c : Fin C,
      μ6 (CANDS + 2 * c.val) = ((srPrimeCandAt M_p (hC_eq ▸ c)).1 : ℤ) ∧
      μ6 (CANDS + 2 * c.val + 1) = ((srPrimeCandAt M_p (hC_eq ▸ c)).2 : ℤ))
    -- Root read properties
    (hread_inj : Function.Injective fun r : Fin R => (readBlk r, readI r, readD r))
    (hread_mem : ∀ r : Fin R, readD r ∈ (rootInstOfListInst x w).E (readBlk r) (readI r))
    (hread_surj : ∀ (v i : Fin x.n) (d : ZMod (2 ^ w)), d ∈ (rootInstOfListInst x w).E v i →
      ∃ r : Fin R, readBlk r = v ∧ readI r = i ∧ readD r = d)
    (hcap : ∀ r : Fin R, (srInstSolSetMasked (rootInstOfListInst x w) (srRootEyMask x) readBlk readI readD r).card ≤ x.K)
    (hsols_lt : ∀ (r : Fin R) (u : ℕ), u ∈ srInstSolSetMasked (rootInstOfListInst x w) (srRootEyMask x) readBlk readI readD r → u < x.n)
    -- PlanSpec on the post-store memory `μ7`
    (hPlan :
      let ctx : SrRootPrimaryTallyCtx R B :=
        { TALLY_CTX := TALLY_CTX, BDESC_BASE := BDESC_BASE, RDESC_BASE := RDESC_BASE,
          RAW_OUT := RAW_OUT, ACC_CNT := ACC_CNT, ACC_SUM := ACC_SUM, NPIECES_CELL := NPIECES_CELL }
      let μ7 := Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update μ6 (TALLY_CTX + 0) (R : ℤ)) (TALLY_CTX + 1) (BDESC_BASE : ℤ))
        (TALLY_CTX + 2) (RDESC_BASE : ℤ)) (TALLY_CTX + 3) (RAW_OUT : ℤ))
        (TALLY_CTX + 4) (ACC_CNT : ℤ)) (TALLY_CTX + 5) (ACC_SUM : ℤ))
        (TALLY_CTX + 6) (NPIECES_CELL : ℤ)) (TALLY_CTX + 7) (x.n : ℤ))
        (TALLY_CTX + 8) (x.q : ℤ)) (TALLY_CTX + 9) ((w + 1 : ℕ) : ℤ))
        (TALLY_CTX + 10) (x.K : ℤ)) (TALLY_CTX + 11) (B : ℤ))
        (TALLY_CTX + 12) (T_TAB : ℤ)) (TALLY_CTX + 13) (E_OFF : ℤ))
        (TALLY_CTX + 14) (E_I : ℤ)) (TALLY_CTX + 15) (E_D : ℤ))
        (TALLY_CTX + 16) (L_OFF : ℤ)) (TALLY_CTX + 17) (L_VAL : ℤ))
        (TALLY_CTX + 18) (x.ey : ℤ)) (TALLY_CTX + 19) (T_MASKED : ℤ))
        (TALLY_CTX + 20) (READ_BLK : ℤ)) (TALLY_CTX + 21) (READ_I : ℤ))
        (TALLY_CTX + 22) (READ_D : ℤ)) (TALLY_CTX + 23) (READ_IDX : ℤ))
        (TALLY_CTX + 24) (H_FULL : ℤ)) (TALLY_CTX + 25) (PLAN_SCR : ℤ)
      SrRootPrimaryPlanSpec lim P iPlan iBins iDebits (n := x.n) ctx
        (srInstSolSetMasked (rootInstOfListInst x w) (srRootEyMask x) readBlk readI readD)
        tPlan tBins tDebits (fun a => a < TALLY_CTX + 32) (fun a => BUCKETS ≤ a) μ7 (dp + 7)) :
    let nn := x.n * x.n
    let twoB := 2 ^ B
    let nRounds := Nat.log 4 (nn * x.K + 1) + 1
    let T_tally := srRootPrimaryTallySteps nn twoB tPlan tBins tDebits
    Ends lim P dp (srRootPrimaryStage34Stmt iRecov iKnownToSols) ⟨loc, μ6⟩
      (srOracleFreeRecoverySteps nRounds T_tally x.n L B (2 ^ M_p * 2 ^ M_p) M_p x.K nn +
       srKnownToSubSolsSteps (nn * x.K) + 400)
      fun σ =>
        ∃ outList : List (SrSol x.n x.n x.n w),
          outList.Nodup ∧
          (∀ s, s ∈ outList ↔ s ∈ srFilteredRootSols x w) ∧
          σ.loc 0 = (outList.length : ℤ) ∧
          Seg σ.mem SOLS_OUT (outList.flatMap srSolWords) ∧
          (∀ a < fr, σ.mem a = μ1 a) := by
  dsimp only
  set nn := x.n * x.n
  set twoB := 2 ^ B
  set nRounds := Nat.log 4 (nn * x.K + 1) + 1
  set powMp := 2 ^ M_p
  set pow2Mp := powMp * powMp
  set allSols := srInstSolSetMasked (rootInstOfListInst x w) (srRootEyMask x) readBlk readI readD
  unfold srRootPrimaryStage34Stmt
  have hslotSpace (i : ℕ) (hi : i < 26) : TALLY_CTX + i < lim.space := by
    clear * - hi hTC_K hK_P hP_Ch hCh_Co hCo_A hA_CO hCO_B hB_R hR_AC hAC_AS hAS_NP hNP_BD hBD_RD hRD_PS hPS_sp
    omega
  have hslotWord (i : ℕ) (hi : i < 26) : (i : ℤ) ≤ lim.word := by
    clear * - hi hw1024
    omega
  refine sr_store_ctx_step hl39 hl54 (hslotSpace 0 (by decide)) hsw
    (hslotWord 0 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl51 (hslotSpace 1 (by decide)) hsw
    (hslotWord 1 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl52 (hslotSpace 2 (by decide)) hsw
    (hslotWord 2 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl47 (hslotSpace 3 (by decide)) hsw
    (hslotWord 3 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl48 (hslotSpace 4 (by decide)) hsw
    (hslotWord 4 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl49 (hslotSpace 5 (by decide)) hsw
    (hslotWord 5 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl50 (hslotSpace 6 (by decide)) hsw
    (hslotWord 6 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl0 (hslotSpace 7 (by decide)) hsw
    (hslotWord 7 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl1 (hslotSpace 8 (by decide)) hsw
    (hslotWord 8 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl3 (hslotSpace 9 (by decide)) hsw
    (hslotWord 9 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl2 (hslotSpace 10 (by decide)) hsw
    (hslotWord 10 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl19 (hslotSpace 11 (by decide)) hsw
    (hslotWord 11 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl5 (hslotSpace 12 (by decide)) hsw
    (hslotWord 12 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl6 (hslotSpace 13 (by decide)) hsw
    (hslotWord 13 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl7 (hslotSpace 14 (by decide)) hsw
    (hslotWord 14 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl8 (hslotSpace 15 (by decide)) hsw
    (hslotWord 15 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl9 (hslotSpace 16 (by decide)) hsw
    (hslotWord 16 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl10 (hslotSpace 17 (by decide)) hsw
    (hslotWord 17 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl14 (hslotSpace 18 (by decide)) hsw
    (hslotWord 18 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl27 (hslotSpace 19 (by decide)) hsw
    (hslotWord 19 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl28 (hslotSpace 20 (by decide)) hsw
    (hslotWord 20 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl29 (hslotSpace 21 (by decide)) hsw
    (hslotWord 21 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl30 (hslotSpace 22 (by decide)) hsw
    (hslotWord 22 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl31 (hslotSpace 23 (by decide)) hsw
    (hslotWord 23 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl38 (hslotSpace 24 (by decide)) hsw
    (hslotWord 24 (by decide)) (by clear * -; omega) ?_
  refine sr_store_ctx_step hl39 hl53 (hslotSpace 25 (by decide)) hsw
    (hslotWord 25 (by decide)) (by clear * -; omega) ?_
  set μ7 := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update μ6 (TALLY_CTX + 0) (R : ℤ)) (TALLY_CTX + 1) (BDESC_BASE : ℤ))
    (TALLY_CTX + 2) (RDESC_BASE : ℤ)) (TALLY_CTX + 3) (RAW_OUT : ℤ))
    (TALLY_CTX + 4) (ACC_CNT : ℤ)) (TALLY_CTX + 5) (ACC_SUM : ℤ))
    (TALLY_CTX + 6) (NPIECES_CELL : ℤ)) (TALLY_CTX + 7) (x.n : ℤ))
    (TALLY_CTX + 8) (x.q : ℤ)) (TALLY_CTX + 9) ((w + 1 : ℕ) : ℤ))
    (TALLY_CTX + 10) (x.K : ℤ)) (TALLY_CTX + 11) (B : ℤ))
    (TALLY_CTX + 12) (T_TAB : ℤ)) (TALLY_CTX + 13) (E_OFF : ℤ))
    (TALLY_CTX + 14) (E_I : ℤ)) (TALLY_CTX + 15) (E_D : ℤ))
    (TALLY_CTX + 16) (L_OFF : ℤ)) (TALLY_CTX + 17) (L_VAL : ℤ))
    (TALLY_CTX + 18) (x.ey : ℤ)) (TALLY_CTX + 19) (T_MASKED : ℤ))
    (TALLY_CTX + 20) (READ_BLK : ℤ)) (TALLY_CTX + 21) (READ_I : ℤ))
    (TALLY_CTX + 22) (READ_D : ℤ)) (TALLY_CTX + 23) (READ_IDX : ℤ))
    (TALLY_CTX + 24) (H_FULL : ℤ)) (TALLY_CTX + 25) (PLAN_SCR : ℤ)
  have hpres7 : ∀ a, a < TALLY_CTX ∨ TALLY_CTX + 26 ≤ a → μ7 a = μ6 a := by
    intro a ha
    have hout (i : ℕ) (hi : i < 26) : a ≠ TALLY_CTX + i := by
      clear * - ha hi
      omega
    simp (disch := exact hout _ (by decide)) only [μ7, Function.update_of_ne]
  -- Load nRounds = M[PARAM_OUT + 3]
  have hnRounds7 : μ7 (PARAM_OUT + 3) = (nRounds : ℤ) := by
    rw [hpres7 _ (Or.inl (by omega))]; exact hnRounds_m
  refine sr_setThen (nRounds : ℤ) ?_
    (sr_gv_load (sr_gv_addN (sr_gv_var hl4) (sr_gv_const (c := 3) (by omega)) (by omega))
      (by omega) hnRounds7) (by simp only [Expr.cost]; omega)
  set loc1 := Function.update loc 56 (nRounds : ℤ)
  -- Build `SrTallySpec` from `hPlan`
  let ctx : SrRootPrimaryTallyCtx R B :=
    { TALLY_CTX := TALLY_CTX, BDESC_BASE := BDESC_BASE, RDESC_BASE := RDESC_BASE,
      RAW_OUT := RAW_OUT, ACC_CNT := ACC_CNT, ACC_SUM := ACC_SUM, NPIECES_CELL := NPIECES_CELL }
  have hR2B_le : R * twoB ≤ nn * twoB := Nat.mul_le_mul_right _ hR_le
  have hRK_le : R * x.K ≤ nn * x.K := Nat.mul_le_mul_right _ hR_le
  have hctx7 : μ7 (ctx.TALLY_CTX + 0) = (R : ℤ) ∧
      μ7 (ctx.TALLY_CTX + 1) = (ctx.BDESC_BASE : ℤ) ∧
      μ7 (ctx.TALLY_CTX + 2) = (ctx.RDESC_BASE : ℤ) ∧
      μ7 (ctx.TALLY_CTX + 3) = (ctx.RAW_OUT : ℤ) ∧
      μ7 (ctx.TALLY_CTX + 4) = (ctx.ACC_CNT : ℤ) ∧
      μ7 (ctx.TALLY_CTX + 5) = (ctx.ACC_SUM : ℤ) ∧
      μ7 (ctx.TALLY_CTX + 6) = (ctx.NPIECES_CELL : ℤ) := by
    dsimp only [ctx]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp (config := {decide := true}) only [μ7, Function.update_apply,
        Nat.add_left_cancel_iff, ite_true, ite_false]
  have hRB2 : R * 2 ^ B ≤ nn * twoB := hR2B_le
  have hB2nn : 2 * nn * twoB = 2 * (nn * twoB) := by ring
  have hB3nn : 3 * nn * twoB = 3 * (nn * twoB) := by ring
  have hTallySpec := srRootPrimaryTally_spec ctx allSols BUCKETS
    (fun a => a < TALLY_CTX + 32) (fun a => BUCKETS ≤ a) μ7 hpSubAcc hpAdapt hPlan (by omega)
    (fun j hj => by dsimp only [ctx]; omega) hctx7
    (by dsimp only [ctx]; omega) (by dsimp only [ctx]; omega)
    (by dsimp only [ctx]; omega) (by dsimp only [ctx]; omega)
    (by dsimp only [ctx]; omega) (by omega)
    (fun a ha1 _ => by dsimp only [ctx] at ha1 ⊢; omega)
    (fun a ha1 _ => ha1)
    (fun a ha1 ha2 => by dsimp only [ctx] at ha1 ha2 ⊢; exact ⟨Or.inl (by omega), Or.inl (by omega)⟩)
    (Or.inr (by dsimp only [ctx]; omega))
    hsw (by omega) (by omega)
  -- Call `iRecov` (`sr2crRecoveryLoop_ends`)
  set Pset := Nat.primesLE (2 ^ M_p - 1)
  have hPprops := srPrimeCandAt_props M_p
  let cands : Fin C → ℕ × ℕ := fun c => srPrimeCandAt M_p (hC_eq ▸ c)
  let layB : SrOracleFreeBitLayout lim x.n L B R C M_p (R * x.K + R * twoB)
      KNOWN CANDS POOL_OUT CHOSEN COLL_ARR BUCKETS TALLY_CTX AUX
      (fun a => a < TALLY_CTX + 32) (fun a => BUCKETS ≤ a) :=
    { hsp_k := by omega, hsp_cands := by omega, hsp_pool := by omega,
      hsp_ch := by omega, hsp_coll := by omega, hsp_b := by omega,
      hsp_aux := by have : max L M_p ≤ L + M_p := (by omega); omega,
      hspw := hsw, hw_L := hw_L, hw_M := hw_M,
      hbuck_in_out := fun a ha => ha.1,
      hdisj_kb := Or.inl (by omega),
      hdisj_ab := Or.inl (by have : max L M_p ≤ L + M_p := (by omega); omega),
      hdisj_pa := Or.inl (by omega),
      hdisj := fun a => by
        have : max L M_p ≤ L + M_p := by omega
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ }
  have htot_le_nnK : totalMissing allSols ≤ nn * x.K := by
    unfold totalMissing
    calc ∑ r : Fin R, (allSols r).card ≤ ∑ _r : Fin R, x.K := Finset.sum_le_sum fun r _ => hcap r
      _ = R * x.K := by simp
      _ ≤ nn * x.K := hRK_le
  have hRecov_m : Meets lim P iRecov (dp + 1)
      [(nRounds : ℤ), (x.n : ℤ), (L : ℤ), (B : ℤ), (R : ℤ), (C : ℤ), (M_p : ℤ),
       (KNOWN : ℤ), (CANDS : ℤ), (POOL_OUT : ℤ), (CHOSEN : ℤ), (COLL_ARR : ℤ),
       (BUCKETS : ℤ), (TALLY_CTX : ℤ), (AUX : ℤ), (COLL_OUT : ℤ)] μ7
      (srOracleFreeRecoverySteps nRounds (srRootPrimaryTallySteps nn twoB tPlan tBins tDebits)
        x.n L B pow2Mp M_p x.K nn)
      fun res μ8 =>
        ∃ known : List (Fin R × ℕ),
          known.Nodup ∧
          (∀ (r : Fin R) (u : ℕ), (r, u) ∈ known ↔ u ∈ allSols r) ∧
          known.length = totalMissing allSols ∧
          res = (known.length : ℤ) ∧
          (∀ j (hj : j < known.length),
            μ8 (KNOWN + 2 * j) = ((known[j]'hj).1.val : ℤ) ∧
            μ8 (KNOWN + 2 * j + 1) = ((known[j]'hj).2 : ℤ)) ∧
          (∀ a, a < KNOWN → μ8 a = μ7 a) := by
    refine Meets.of_body hpRecov ?_
    have h1 := sr2crRecoveryLoop_ends (d := dp + 1) (nRounds := nRounds) (COLL_OUT := COLL_OUT) (K := x.K)
      hpHash hpBitSuf hpTryPool hpTally hpSubKnown hpColl hpSelect hpBitSelect hpPeel
      (by omega) hL2 hBL hnL h8K Pset
      (fun p hp => (Nat.mem_primesLE.mp hp).2)
      (fun p hp => by have := (Nat.mem_primesLE.mp hp).1; have := Nat.two_pow_pos M_p; omega)
      hPcard cands
      (fun c => hPprops.2.2.1 (hC_eq ▸ c))
      (fun c1 c2 heq => srTs_castFin_inj hC_eq (hPprops.2.2.2.1 heq))
      (fun p hp aM haM => by
        obtain ⟨c, hc⟩ := hPprops.2.2.2.2 p hp aM haM
        exact ⟨hC_eq.symm ▸ c, by
          show srPrimeCandAt M_p (hC_eq ▸ (hC_eq.symm ▸ c)) = (p, aM)
          rw [srTs_castFin_cancel hC_eq c]; exact hc⟩)
      layB (by omega) (by omega) (fun a ha => by omega)
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
      allSols hcap hsols_lt
      (by dsimp only [nRounds]; exact Nat.succ_le_succ (Nat.log_mono_right (by omega)))
      (by have : nRounds ≤ nn * x.K + 2 := by
            dsimp only [nRounds]; have := Nat.log_le_self 4 (nn * x.K + 1); omega
          have : nn * x.K + 2 ≤ 4 * (nn * x.K + 1) * (nn * x.K + 1) := srTs_q1 _
          omega)
      (sr2cr_tallySpec_of_old hTallySpec)
      (fun r => by
        have hcard := hcap r
        have : x.K ≤ nn * x.K := Nat.le_mul_of_pos_left _ (Nat.mul_pos hn1 hn1)
        have : nn * x.K ≤ 4 * (nn * x.K + 1) * (nn * x.K + 1) := srTs_q2 _
        omega)
      (fun r => by
        have hsum : ∑ u ∈ allSols r, u ≤ (allSols r).card * x.n := by
          calc ∑ u ∈ allSols r, u ≤ ∑ _u ∈ allSols r, x.n :=
                Finset.sum_le_sum fun u hu => le_of_lt (hsols_lt r u hu)
            _ = (allSols r).card * x.n := by simp
        have hle : (allSols r).card * x.n ≤ nn * x.K := by
          calc (allSols r).card * x.n ≤ x.K * x.n := Nat.mul_le_mul_right _ (hcap r)
            _ ≤ x.K * nn := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left x.n hn1)
            _ = nn * x.K := by ring
        have : nn * x.K ≤ 4 * (nn * x.K + 1) * (nn * x.K + 1) := srTs_q2 _
        omega)
      (by have hsq : totalMissing allSols * totalMissing allSols ≤ (nn * x.K) * (nn * x.K) :=
            Nat.mul_le_mul htot_le_nnK htot_le_nnK
          have : (nn * x.K) * (nn * x.K) ≤ 4 * (nn * x.K + 1) * (nn * x.K + 1) := srTs_q3 _
          omega)
      (fun c => by
        have hc := c.isLt
        exact ⟨by rw [hpres7 _ (Or.inl (by omega))]; exact (hCands6 c).1,
               by rw [hpres7 _ (Or.inl (by omega))]; exact (hCands6 c).2⟩)
    have hT_le : srOracleFreeRecoverySteps nRounds (srRootPrimaryTallySteps R twoB tPlan tBins tDebits)
        x.n L B C M_p x.K R ≤
        srOracleFreeRecoverySteps nRounds (srRootPrimaryTallySteps nn twoB tPlan tBins tDebits)
        x.n L B pow2Mp M_p x.K nn := by
      have hTtal_le : srRootPrimaryTallySteps R twoB tPlan tBins tDebits ≤
          srRootPrimaryTallySteps nn twoB tPlan tBins tDebits := by
        unfold srRootPrimaryTallySteps srSubAccFromRawSteps srAdaptBucketsSteps; omega
      unfold srOracleFreeRecoverySteps srOracleFreeBitSelectSteps srOracleFreeCandStep
      gcongr
    exact h1.mono hT_le fun σ ⟨known, hnd, hiff, hlen, h0, hkm, hpres8⟩ =>
      ⟨known, hnd, hiff, hlen, h0, hkm, fun a ha =>
        hpres8 a (Or.inl ha) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by have : max L M_p ≤ L + M_p := (by omega); omega)) (by omega) (by omega)⟩
  refine Ends.callThen hRecov_m ?_
    ⟨fun e he => by simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact trivial,
     by simp [Expr.val, loc1, hl0, hl18, hl19, hl54, hl55, hl22, hl40, hl32, hl41, hl42, hl43, hl46, hl39, hl44, hl45]⟩
    (by omega) (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  rintro r57 μ8 ⟨known, hndK, hiffK, hlenK, hr57, hkm8, hpres8⟩
  set loc2 := Function.update loc1 57 r57
  -- Call `iKnownToSols` (`srKnownToSubSols_ends_masked`)
  have hklen_le : known.length ≤ nn * x.K := by rw [hlenK]; exact htot_le_nnK
  have h5nnK : 5 * nn * x.K = 5 * (nn * x.K) := by ring
  have hKTS_m : Meets lim P iKnownToSols (dp + 1)
      [(known.length : ℤ), (x.n : ℤ), (x.q : ℤ), KNOWN, READ_BLK, READ_I, READ_D, T_TAB, SOLS_OUT]
      μ8 (srKnownToSubSolsSteps (nn * x.K))
      fun res μ9 =>
        ∃ outList : List (SrSol x.n x.n x.n w),
          outList.Nodup ∧
          (∀ s, s ∈ outList ↔ s ∈ srFilteredRootSols x w) ∧
          res = (outList.length : ℤ) ∧
          Seg μ9 SOLS_OUT (outList.flatMap srSolWords) ∧
          (∀ a < fr, μ9 a = μ1 a) := by
    refine Meets.of_body hpKnownToSols ?_
    have h1 := srKnownToSubSols_ends_masked (dp := dp + 1) (inst := rootInstOfListInst x w)
      (KNOWN := KNOWN) (READ_BLK := READ_BLK) (READ_I := READ_I) (READ_D := READ_D) (T_TAB := T_TAB)
      (SUB_SOLS := SOLS_OUT) (μ := μ8) (Prog := P) (lim := lim)
      (srRootEyMask x) readBlk readI readD hread_inj (fun r _ => hread_mem r) hread_surj
      known hndK hiffK hkm8
      (fun r => by have hr := r.isLt; rw [hpres8 _ (by omega), hpres7 _ (Or.inl (by omega))]; exact (hRmem6 r).1)
      (fun r => by have hr := r.isLt; rw [hpres8 _ (by omega), hpres7 _ (Or.inl (by omega))]; exact (hRmem6 r).2.1)
      (fun r => by have hr := r.isLt; rw [hpres8 _ (by omega), hpres7 _ (Or.inl (by omega))]; exact (hRmem6 r).2.2)
      (fun i j => by
        have hij : i.val * x.n + j.val < nn := srTs_idx_lt i.isLt j.isLt
        have hlt : T_TAB + i.val * x.n + j.val < T_MASKED := by omega
        rw [hpres8 _ (by omega), hpres7 _ (Or.inl (by omega))]; exact hT6 i j)
      hsw (by omega) hw2Q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun a ha1 ha2 => ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
        Or.inl (by omega), Or.inr (by omega)⟩)
    have hstep_le : srKnownToSubSolsSteps known.length ≤ srKnownToSubSolsSteps (nn * x.K) := by
      unfold srKnownToSubSolsSteps; omega
    rw [← hq] at h1
    refine h1.mono hstep_le fun σ ⟨subList, hndS, hiffS, _, h0S, hsegS, hpres9⟩ =>
      ⟨subList, hndS, fun s => ?_, h0S, hsegS, fun a ha => ?_⟩
    · rw [hiffS s, ← srRootEyMask_sols_eq]; rfl
    · rw [hpres9 a (Or.inl (by omega)), hpres8 a (by omega), hpres7 a (Or.inl (by omega)), hpres6_fr a ha]
  refine Ends.callLast hKTS_m (fun _ _ h => h)
    ⟨fun e he => by simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact trivial,
     by simp [Expr.val, loc2, hr57, loc1, hl0, hl1, hl40, hl28, hl29, hl30, hl5, hl12]⟩
    (by omega) (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)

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
# Shared-rows 2.8532298, S1b-2c de-merge: power table and one probe (`ModSr2BandRound2DemTry`)

* `sr2dmPowBody`: `POW[b] := 2^b` for `b < w`, from `Q = 2^w`; returns `w`.
* `sr2dmTryBody`: one group solution `t` at a registered read `(r, i, e)`: read `j` of the
  solution, `l = T(i, j) − e (mod 2^w)`, search `l` in the sorted cell `L(r, j)`, and on success
  write the true solution `(r, i, e, j, l)` at `OUT + 5c`. Returns the new count.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The emission of one probe: the true solution `(r, i, e, j, T i j − e)` if it is one. -/
noncomputable def sr2dmEm {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (rv : Fin numR) (iv : Fin numI) (ev : ZMod (2 ^ w)) (jv : Fin numJ) :
    List (SrSol numR numI numJ w) := by
  classical
  exact if inst.T iv jv - ev ∈ inst.L rv jv then [⟨rv, iv, ev, jv, inst.T iv jv - ev⟩] else []

theorem sr2dmEm_length_le {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (rv : Fin numR) (iv : Fin numI) (ev : ZMod (2 ^ w)) (jv : Fin numJ) :
    (sr2dmEm inst rv iv ev jv).length ≤ 1 := by
  unfold sr2dmEm; split_ifs <;> simp

theorem sr2dm_lt_mul {a R j J : ℕ} (ha : a < R) (hj : j < J) : a * J + j < R * J := by
  have : (a + 1) * J ≤ R * J := Nat.mul_le_mul_right _ ha
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

section
variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## 1. Power table -/

/-- Args `[POW, Q]`; `b` in `2`, `c` in `3`. -/
def sr2dmPowBody : Stmt :=
  .set 2 (k 0) ;;
  .set 3 (k 1) ;;
  .while (v 3 <' v 1)
    (.store (v 0 +' v 2) (v 3) ;;
     .set 3 (v 3 +' v 3) ;;
     .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 2)

theorem sr2dmPow_meets {p : ℕ} (hp : P[p]? = some sr2dmPowBody) {μ : ℕ → ℤ} {POW w : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : POW + w ≤ lim.space)
    (hpow : ((2 ^ w : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(POW : ℤ), ((2 ^ w : ℕ) : ℤ)] μ (30 * w + 30) fun r μ' =>
      r = (w : ℤ) ∧ (∀ b < w, μ' (POW + b) = ((2 ^ b : ℕ) : ℤ)) ∧
      (∀ a, a < POW ∨ POW + w ≤ a → μ' a = μ a) := by
  apply Meets.of_body hp
  unfold sr2dmPowBody
  have hw1 : (1 : ℤ) ≤ lim.word := by
    have : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by norm_num); omega
  light_set (0 : ℤ)
  light_set (1 : ℤ)
  let I (b : ℕ) (σ : State) : Prop :=
    σ.loc 0 = (POW : ℤ) ∧ σ.loc 1 = ((2 ^ w : ℕ) : ℤ) ∧
    σ.loc 2 = (b : ℤ) ∧ σ.loc 3 = ((2 ^ b : ℕ) : ℤ) ∧
    (∀ j < b, σ.mem (POW + j) = ((2 ^ j : ℕ) : ℤ)) ∧
    (∀ a, a < POW ∨ POW + b ≤ a → σ.mem a = μ a)
  refine Ends.next (w * (3 + 1 + 20) + (3 + 1))
    (Ends.whileConst I w 20 ?start ?round ?done (by simp [Cond.cost, Expr.cost]))
    (by simp only [Expr.cost]; omega)
  case start =>
    refine ⟨by simp [frame, setLocal], by simp [frame, setLocal],
      by simp [frame, setLocal], by simp [frame, setLocal],
      fun j hj => by omega, fun _ _ => rfl⟩
  case round =>
    intro b ⟨locb, μb⟩ hb ⟨h0, h1, h2, h3, hdone, hpres⟩
    dsimp only at h0 h1 h2 h3 hdone hpres
    have hpow_b1 : 2 ^ (b + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hb
    have hpb : 2 ^ b < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) hb
    have h2b_le : (2 : ℤ) ^ b + (2 : ℤ) ^ b ≤ lim.word := by
      have h1' : ((2 ^ (b + 1) : ℕ) : ℤ) ≤ lim.word := by omega
      have h2' : (2 : ℤ) ^ b + (2 : ℤ) ^ b = ((2 ^ (b + 1) : ℕ) : ℤ) := by
        rw [pow_succ]; push_cast; ring
      omega
    have h2b_nn : (0 : ℤ) ≤ (2 : ℤ) ^ b := by positivity
    refine ⟨by simp [Cond.Safe, Expr.Safe], ?_, ?_⟩
    · simp only [Cond.Holds, Expr.val, h3, h1]; exact_mod_cast hpb
    refine Ends.storeThen ?_
      (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h0, h2, abs_le]; omega)
      (by simp only [Expr.cost]; omega)
    refine Ends.setThen ?_
      (by simp [Expr.Safe, Expr.val, Op.eval, h3, abs_le]; omega)
      (by simp only [Expr.cost]; omega)
    refine Ends.setLast ?_
      (by simp [Expr.Safe, Expr.val, Op.eval, h2, abs_le]; omega)
      (by simp only [Expr.cost]; omega)
    refine ⟨by simp [h0], by simp [h1], by simp [Expr.val, Op.eval, h2], ?_, ?_, ?_⟩
    · simp only [Function.update_of_ne (by decide : (3 : ℕ) ≠ 2), Function.update_self,
        Expr.val, Op.eval, h3, pow_succ, Nat.cast_mul, Nat.cast_ofNat]; ring
    · intro j hj
      dsimp only
      by_cases hjb : j = b
      · subst hjb; simp [Expr.val, Op.eval, h0, h2, h3]
      · rw [Function.update_of_ne (by simp [Expr.val, Op.eval, h0, h2]; omega)]
        exact hdone j (by omega)
    · intro a ha
      dsimp only
      rw [Function.update_of_ne (by simp [Expr.val, Op.eval, h0, h2]; omega)]
      exact hpres a (by omega)
  case done =>
    intro ⟨locf, μf⟩ ⟨h0, h1, h2, h3, hdone, hpres⟩
    dsimp only at h0 h1 h2 h3 hdone hpres
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h3, h1], ?_⟩
    refine Ends.setLast ?_ (by simp [Expr.Safe]) (by simp only [Expr.cost]; omega)
    exact ⟨by simp [Expr.val, h2], hdone, hpres⟩

/-! ## 2. One probe -/

/-- Args `[t, SOLS, TT, numJ, LOFF, LVAL, r, i, e, POW, K, Q, OUT, c]`; `j` in `14`, `l` in `15`,
`lo, hi` in `16, 17`, the search result in `18`. -/
def sr2dmTryBody (pBS : ℕ) : Stmt :=
  .set 14 (M (v 1 +' k 5 *' v 0 +' k 3)) ;;
  .set 15 (M (v 2 +' v 7 *' v 3 +' v 14)) ;;
  .ite (v 15 <' v 8) (.set 15 (v 15 -' v 8 +' v 11)) (.set 15 (v 15 -' v 8)) ;;
  .set 16 (M (v 4 +' v 6 *' v 3 +' v 14)) ;;
  .set 17 (M (v 4 +' v 6 *' v 3 +' v 14 +' k 1)) ;;
  .call pBS [v 5, v 16, v 17, v 15, v 9, v 10] 18 ;;
  .ite (v 18 =' k 1)
    (.store (v 12 +' k 5 *' v 13) (v 6) ;;
     .store (v 12 +' k 5 *' v 13 +' k 1) (v 7) ;;
     .store (v 12 +' k 5 *' v 13 +' k 2) (v 8) ;;
     .store (v 12 +' k 5 *' v 13 +' k 3) (v 14) ;;
     .store (v 12 +' k 5 *' v 13 +' k 4) (v 15) ;;
     .set 0 (v 13 +' k 1))
    (.set 0 (v 13))

/-- Time of one probe. -/
def sr2dmTryT (w : ℕ) : ℕ := 50 * w + 300

/-- The CSR facts a probe reads, in a memory `μ` that agrees with `μ0` on the CSR. -/
structure Sr2dmCsrOk {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (lim : Limits) (μ : ℕ → ℤ) : Prop where
  keep : ∀ a, sr2stIn csr a → μ a = μ0 a
  tt : 0 < numJ → csr.T_TAB + numI * numJ ≤ lim.space
  lo : csr.L_OFF + numR * numJ + 1 ≤ lim.space
  lv : 0 < csr.lOff (numR * numJ) → csr.L_VAL + csr.lOff (numR * numJ) + 2 ^ w ≤ lim.space
  sw : (lim.space : ℤ) ≤ lim.word
  qw : ((2 ^ w : ℕ) : ℤ) ≤ lim.word

theorem Sr2dmCsrOk.mono {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    {csr : SrListCsr inst μ0} {lim : Limits} {μ μ' : ℕ → ℤ} (h : Sr2dmCsrOk csr lim μ)
    (h' : ∀ a, sr2stIn csr a → μ' a = μ a) : Sr2dmCsrOk csr lim μ' :=
  ⟨fun a ha => (h' a ha).trans (h.keep a ha), h.tt, h.lo, h.lv, h.sw, h.qw⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem sr2dmTry_meets {p pBS : ℕ} (hp : P[p]? = some (sr2dmTryBody pBS))
    (hBS : P[pBS]? = some srBinSearchBody) {numR numI numJ w : ℕ}
    {inst : SrListInst numR numI numJ w} {μ0 μ : ℕ → ℤ} (csr : SrListCsr inst μ0)
    (hC : Sr2dmCsrOk csr lim μ) {t SOLS POW OUT c : ℕ} (rv : Fin numR) (iv : Fin numI)
    (ev : ZMod (2 ^ w)) (jv : Fin numJ)
    (hj : μ (SOLS + 5 * t + 3) = (jv.val : ℤ)) (hjs : SOLS + 5 * t + 3 < lim.space)
    (hpow : ∀ b < w, μ (POW + b) = ((2 ^ b : ℕ) : ℤ)) (hPS : POW + w ≤ lim.space)
    (hOS : OUT + 5 * c + 5 ≤ lim.space) (hL0 : 0 < csr.lOff (numR * numJ))
    (hd : d + 1 < lim.depth) :
    Meets lim P p d [(t : ℤ), (SOLS : ℤ), (csr.T_TAB : ℤ), (numJ : ℤ), (csr.L_OFF : ℤ),
        (csr.L_VAL : ℤ), (rv.val : ℤ), (iv.val : ℤ), (ev.val : ℤ), (POW : ℤ), (w : ℤ),
        ((2 ^ w : ℕ) : ℤ), (OUT : ℤ), (c : ℤ)] μ (sr2dmTryT w)
      (fun r μ' => r = ((c + (sr2dmEm inst rv iv ev jv).length : ℕ) : ℤ) ∧
        Seg μ' (OUT + 5 * c) ((sr2dmEm inst rv iv ev jv).flatMap srSolWords) ∧
        ∀ a, (a < OUT + 5 * c ∨ OUT + 5 * c + 5 * (sr2dmEm inst rv iv ev jv).length ≤ a) →
          μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2dmTryBody sr2dmTryT
  obtain ⟨hkeep, hTT0, hLO, hLV0, hsw, hqw⟩ := hC
  have hLV := hLV0 hL0
  have hTT := hTT0 (by have := jv.2; omega)
  have hJ : 0 < numJ := Nat.lt_of_le_of_lt (Nat.zero_le _) jv.2
  have hIJ : iv.val * numJ + jv.val < numI * numJ := sr2dm_lt_mul iv.2 jv.2
  have hRJ : rv.val * numJ + jv.val < numR * numJ := sr2dm_lt_mul rv.2 jv.2
  have hQ : 0 < 2 ^ w := Nat.two_pow_pos w
  set x := (inst.T iv jv).val with hx
  have hxQ : x < 2 ^ w := ZMod.val_lt _
  have heQ : ev.val < 2 ^ w := ZMod.val_lt _
  set ee := ev.val with hee
  have hQz : ((2 ^ w : ℕ) : ℤ) = (2 : ℤ) ^ w := by push_cast; rfl
  set l := (inst.T iv jv - ev).val with hl
  have hlv : (l : ℤ) = if x < ee then (x : ℤ) - ee + ((2 ^ w : ℕ) : ℤ)
      else (x : ℤ) - ee := by
    rw [hl, srZModSubVal]; split_ifs with h
    · rw [Nat.cast_sub (by omega)]; push_cast; ring
    · rw [Nat.cast_sub (by omega)]
  have hlQ : l < 2 ^ w := ZMod.val_lt _
  set lo := csr.lOff (rv.val * numJ + jv.val) with hlo
  set hi := csr.lOff (rv.val * numJ + jv.val + 1) with hhi
  have hlohi : lo ≤ hi := csr.hlOff_mono _ hRJ
  have hhiT : hi ≤ csr.lOff (numR * numJ) := csr.lOff_mono_le (by omega) le_rfl
  have hlen : hi - lo ≤ 2 ^ w := csr.hl_len rv jv
  -- the cells
  have m1 : μ ((SOLS : ℤ) + 5 * (t : ℤ) + 3).toNat = (jv.val : ℤ) := by
    rw [show ((SOLS : ℤ) + 5 * (t : ℤ) + 3).toNat = SOLS + 5 * t + 3 by omega]; exact hj
  have hTc : μ (csr.T_TAB + iv.val * numJ + jv.val) = (x : ℤ) := by
    rw [hkeep _ (Or.inl ⟨by omega, by omega⟩)]; exact csr.hT iv jv
  have m2 : μ ((csr.T_TAB : ℤ) + (iv.val : ℤ) * (numJ : ℤ) + (jv.val : ℤ)).toNat = (x : ℤ) := by
    rw [show ((csr.T_TAB : ℤ) + (iv.val : ℤ) * (numJ : ℤ) + (jv.val : ℤ)) =
      ((csr.T_TAB + iv.val * numJ + jv.val : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    exact hTc
  have hLc : μ (csr.L_OFF + (rv.val * numJ + jv.val)) = (lo : ℤ) := by
    rw [hkeep _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))]
    exact csr.hlOff_mem _ (by omega)
  have hHc : μ (csr.L_OFF + (rv.val * numJ + jv.val + 1)) = (hi : ℤ) := by
    rw [hkeep _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))]
    exact csr.hlOff_mem _ (by omega)
  have m3 : μ ((csr.L_OFF : ℤ) + (rv.val : ℤ) * (numJ : ℤ) + (jv.val : ℤ)).toNat = (lo : ℤ) := by
    rw [show ((csr.L_OFF : ℤ) + (rv.val : ℤ) * (numJ : ℤ) + (jv.val : ℤ)) =
      ((csr.L_OFF + (rv.val * numJ + jv.val) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    exact hLc
  have m4 : μ ((csr.L_OFF : ℤ) + (rv.val : ℤ) * (numJ : ℤ) + (jv.val : ℤ) + 1).toNat =
      (hi : ℤ) := by
    rw [show ((csr.L_OFF : ℤ) + (rv.val : ℤ) * (numJ : ℤ) + (jv.val : ℤ) + 1) =
      ((csr.L_OFF + (rv.val * numJ + jv.val + 1) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    exact hHc
  have hz1 : ((iv.val : ℤ) * (numJ : ℤ)) = ((iv.val * numJ : ℕ) : ℤ) := by push_cast; ring
  have hz2 : ((rv.val : ℤ) * (numJ : ℤ)) = ((rv.val * numJ : ℕ) : ℤ) := by push_cast; ring
  have hp1 : 0 ≤ (iv.val : ℤ) * (numJ : ℤ) ∧
      (iv.val : ℤ) * (numJ : ℤ) + (jv.val : ℤ) < (numI : ℤ) * (numJ : ℤ) := by
    refine ⟨by positivity, ?_⟩; exact_mod_cast hIJ
  have hp2 : 0 ≤ (rv.val : ℤ) * (numJ : ℤ) ∧
      (rv.val : ℤ) * (numJ : ℤ) + (jv.val : ℤ) < (numR : ℤ) * (numJ : ℤ) := by
    refine ⟨by positivity, ?_⟩; exact_mod_cast hRJ
  have hTTz : (csr.T_TAB : ℤ) + (numI : ℤ) * (numJ : ℤ) ≤ lim.space := by exact_mod_cast hTT
  have hLOz : (csr.L_OFF : ℤ) + (numR : ℤ) * (numJ : ℤ) + 1 ≤ lim.space := by exact_mod_cast hLO
  obtain ⟨hp1a, hp1b⟩ := hp1
  obtain ⟨hp2a, hp2b⟩ := hp2
  -- the search
  have hsort : ∀ p₁ p₂, lo ≤ p₁ → p₁ < p₂ → p₂ < hi → μ (csr.L_VAL + p₁) < μ (csr.L_VAL + p₂) := by
    intro p₁ p₂ h1 h2 h3
    rw [hkeep _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))),
      hkeep _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))]
    exact csr.hl_sorted rv jv p₁ p₂ h1 h2 h3
  have hmem : (inst.T iv jv - ev ∈ inst.L rv jv) ↔
      ∃ idx, lo ≤ idx ∧ idx < hi ∧ μ (csr.L_VAL + idx) = ((l : ℕ) : ℤ) := by
    rw [csr.hl_mem_iff]
    constructor
    · rintro ⟨q, h1, h2, h3⟩
      refine ⟨q, h1, h2, ?_⟩
      rw [hkeep _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))]
      exact h3
    · rintro ⟨q, h1, h2, h3⟩
      refine ⟨q, h1, h2, ?_⟩
      rw [← hkeep _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))]
      exact h3
  have hBSm := srBinSearch_meets (lim := lim) (d := d + 1) (μ := μ) (ARR := csr.L_VAL)
    (lo := lo) (hi := hi) (POW2 := POW) (K := w) (tgt := ((l : ℕ) : ℤ)) hBS hsw (by omega) hlohi
    (by omega) hPS hqw (by omega) hlen hpow hsort
  rw [srBinSearchSteps] at hBSm
  set L0 : List ℤ := [(t : ℤ), (SOLS : ℤ), (csr.T_TAB : ℤ), (numJ : ℤ), (csr.L_OFF : ℤ),
    (csr.L_VAL : ℤ), (rv.val : ℤ), (iv.val : ℤ), (ee : ℤ), (POW : ℤ), (w : ℤ),
    ((2 ^ w : ℕ) : ℤ), (OUT : ℤ), (c : ℤ)] with hL0
  light_set (jv.val : ℤ) using m1, hL0
  light_set (x : ℤ) using m2, hL0
  refine Ends.pieceThen (T₁ := 14) (R := fun σ => σ =
    ⟨frame (setLocal (setLocal (setLocal L0 14 (jv.val : ℤ)) 15 (x : ℤ)) 15 (l : ℤ)), μ⟩)
    ?_ ?_ (by light_time)
  · refine Ends.iteLast (fun c1 => ?_) (fun c2 => ?_) (by light_side [hL0]) (by light_time)
    · refine Ends.setTo (l : ℤ) rfl ?_ (by light_time)
      have c1' : x < ee := by simpa [Cond.Holds, frame, L0, ] using c1
      rw [hlv, if_pos c1']
      light_side [hL0]
    · refine Ends.setTo (l : ℤ) rfl ?_ (by light_time)
      have c2' : ¬ x < ee := by simpa [Cond.Holds, frame, L0, ] using c2
      rw [hlv, if_neg c2']
      light_side [hL0]
  rintro σ rfl
  light_set (lo : ℤ) using m3, hL0
  light_set (hi : ℤ) using m4, hL0
  light_call hBSm using hL0 with r μ2 ⟨rfl, hr1, hr01⟩
  have hEm : sr2dmEm inst rv iv ev jv =
      if r = 1 then [⟨rv, iv, ev, jv, inst.T iv jv - ev⟩] else [] := by
    unfold sr2dmEm
    by_cases hm : inst.T iv jv - ev ∈ inst.L rv jv
    · rw [if_pos hm, if_pos (hr1.2 (hmem.1 hm))]
    · rw [if_neg hm, if_neg (fun h => hm (hmem.2 (hr1.1 h)))]
  rw [hEm]
  light_if f1 f2 : (r = 1) using hL0
  · simp only [if_pos f1, List.length_singleton]
    light_store (OUT + 5 * c) (rv.val : ℤ) using hL0
    light_store (OUT + 5 * c + 1) (iv.val : ℤ) using hL0
    light_store (OUT + 5 * c + 2) (ee : ℤ) using hL0
    light_store (OUT + 5 * c + 3) (jv.val : ℤ) using hL0
    light_store (OUT + 5 * c + 4) (l : ℤ) using hL0
    light_set ((c + 1 : ℕ) : ℤ) using hL0
    refine ⟨by simp [frame, hL0], ?_, ?_⟩
    · intro idx hidx
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, srSolWords,
        List.length_cons, List.length_nil] at hidx ⊢
      interval_cases idx <;> simp [hee, hl]
    · intro a ha
      simp only [Function.update_apply]
      split_ifs <;> first | rfl | omega
  · simp only [if_neg f2, List.length_nil]
    light_set (c : ℤ) using hL0
    refine ⟨by simp [frame, hL0], by simp [Seg], fun a _ => rfl⟩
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
# Dense visible kind RAM, pe: the unit term (`ModSr2LayVisKindDenseRamPeTm`)

Prefix `sr2lvkdpe`.

* `sr2lvkdpeCmBody iDiv iCell`, args `[w, k, C, a, PT, ST, OUT]` (`C = C(w, k)`): writes the
  indicator of `sr2lvkdUnrank w k a` to `OUT[0, w)` (**`sr2lvkdpe_cm_meets`**).
* `sr2lvkdpeTmBody iDiv iCell iCnt iCm`, args
  `[cwF, kF, CF, cwO, kO, CO, PT, ST, O1, O2, O3, O4, FB, S1, a₁, a₂, b₁, b₂]`: returns
  `FAC[FB + σF·S1 + σO]` with `σF = |U(cwF,kF,a₁) \ U(cwF,kF,a₂)|`,
  `σO = |U(cwO,kO,b₁) \ U(cwO,kO,b₂)|` (**`sr2lvkdpe_tm_meets`**). The factor table `FAC` is
  the caller's: the dense pe fills it with `2^{K − ⌊u (σF+σO)⌋}`, the projected one with its own
  rule.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Count of a difference -/


theorem sr2lvkdpe_unrank_sub {w k : ℕ} (hk : k ≤ w) (a : ℕ) : sr2lvkdUnrank w k a ⊆ range w :=
  (sr2lvkd_unrank_mem hk a).1

theorem sr2lvkdpe_sdiff_le {w k : ℕ} (hk : k ≤ w) (a b : ℕ) :
    (sr2lvkdUnrank w k a \ sr2lvkdUnrank w k b).card ≤ w :=
  (card_le_card (sdiff_subset.trans (sr2lvkdpe_unrank_sub hk a))).trans (card_range w).le

/-! ## 2. The cell of a value -/




/-! ## 3. The unit term -/



/-- The crossing count of two values. -/
def sr2lvkdpeSg (w k a b : ℕ) : ℕ := (sr2lvkdUnrank w k a \ sr2lvkdUnrank w k b).card


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2lake4`.
  Prove it as `sr2lake4_rel_done`.
-/

namespace APSPResearch.Modular.SharedRows

set_option linter.unusedVariables false in
def sr2lake4_rel.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m)
    (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (_ :
    ∃ n0, ∀ n ≥ n0, Sr2lakBig L n → Sr2lake4RelGoal S L n) :
    Prop := True

end APSPResearch.Modular.SharedRows

end
end

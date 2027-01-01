module

public import Submission.M110
public import Submission.M119
public import Submission.M127
public import Submission.M128
public import Submission.M130
public import Submission.M132
public import Submission.M134
public import Submission.M137
public import Submission.M139
public import Submission.M165
public meta import Submission.M3
public import Submission.M50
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
# W16(a) affine kind RAM, wTups: the INV scatter (`ModSr2LayAffineKindRamTuIv`)

Prefix `sr2lake3v`. The name decoder table `INV[s·nP + a] = sr2lake3InvM π numJ s a`
(ModSr2LayAffineKindRamTuInv), built by ONE descending call-scatter (`sr2lake3ScatX_meets`) over
zeroed cells: round `i` handles the name `j = numJ − 1 − i`, address `(j / nP)·nP + POOL[j]`
(long division), value `numJ − i = j + 1`. The last write to a cell is by the least name.

* expression `sr2lake3vIvE` (header `[POOL, numJ, nP]`), rule **`sr2lake3v_ivE`**;
* math **`sr2lake3v_sc_inv`**: the scatter cells are `sr2lake3InvM`;
* **`sr2lake3v_inv_meets`**: the scatter procedure, cells zero before (use `sr2lkrtFill_meets`
  with `c = e = 0` first). Post: `∀ s ≤ numJ / nP, ∀ a < nP, μ' (INV + (s·nP + a)) = InvM`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE Light

/-- The INV address expression: header `[POOL, n, nP]` at levels `3, 4, 5`; `j = n − 1 − i` at 6. -/
def sr2lake3vIvE : Sr2lnkrexE :=
  sr2lake3Pre 0 0 3
    (lett (sub (sub (v 4) (c 1)) (v 2))
      (add (mul (sr2lnkrexmLdiv 7 (v 6) (v 5)) (v 5)) (ld (add (v 3) (v 6)))))

/-- Its time bound. -/
def sr2lake3vIvT (n nP : ℕ) : ℕ := sr2lnkrexmLdT n nP + 600

/-- The address of round `i`. -/
def sr2lake3vIvA (pv : ℕ → ℕ) (n nP i : ℕ) : ℕ := (n - 1 - i) / nP * nP + pv (n - 1 - i)

/-- The scratch depth of the INV expression procedure. -/
def sr2lake3vIvD : ℕ := 3 + sr2lnkrexDep sr2lake3vIvE

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The INV address rule.** -/
theorem sr2lake3v_ivE {H POOL n nP i : ℕ} (pv : ℕ → ℕ)
    (hH : ∀ s < 3, ν (H + s) = (([POOL, n, nP] : List ℕ).getD s 0 : ℤ) ∧ H + s < PB)
    (hPS : PB ≤ S) (hi : i < n) (hnP : 1 ≤ nP)
    (hpool : ∀ j < n, ν (POOL + j) = (pv j : ℤ) ∧ POOL + j < PB ∧ pv j < nP)
    (hW : ((S + 16 * (n + nP + 8) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lake3vIvE [H, PB, i] (sr2lake3vIvA pv n nP i)
      (sr2lake3vIvT n nP) := by
  have hWn : ∀ y : ℕ, y ≤ S + 16 * (n + nP + 8) → (y : ℤ) ≤ W := fun y hy =>
    le_trans (Int.ofNat_le.mpr hy) hW
  have hSW : (S : ℤ) ≤ W := hWn S (by omega)
  have hHS : H + 3 ≤ S := by have := (hH 2 (by norm_num)).2; omega
  generalize hj : n - 1 - i = j
  have hjn : j < n := by omega
  obtain ⟨p1, p2, p3⟩ := hpool j hjn
  have hjd : j / nP * nP ≤ j := Nat.div_mul_le_self j nP
  refine Sr2lnkrexG.mono (t := sr2lnkrexmLdT n nP + 300 + 80 * 3) ?_
    (by unfold sr2lake3vIvT; omega)
  refine Sr2lnkrexG.pre (kH := 0) (H := H) (fun s => ([POOL, n, nP] : List ℕ).getD s 0) hSW 3 0
    [H, PB, i] (by simp) rfl (by simpa using hHS) (fun s hs => ?_) ?_
  · obtain ⟨h1, h2⟩ := hH s hs
    refine ⟨by simpa using h1, Or.inl (by simpa using h2), hWn _ ?_⟩
    simp only [Nat.zero_add]
    interval_cases s <;> simp <;> omega
  have he : [H, PB, i] ++ (List.range 3).map (fun s => ([POOL, n, nP] : List ℕ).getD (0 + s) 0) =
      [H, PB, i, POOL, n, nP] := by simp [List.range_succ]
  rw [he]
  have V : ∀ (e : List ℕ) (k y : ℕ), k < e.length → e.getD k 0 = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (.v k) e y 15 := fun e k y h1 h2 h3 => vat h1 h2 h3
  have sj := sub (sub (V [H, PB, i, POOL, n, nP] 4 n (by simp) rfl (hWn n (by omega)))
    (c (hWn 1 (by omega)))) (V [H, PB, i, POOL, n, nP] 2 i (by simp) rfl (hWn i (by omega)))
  rw [hj] at sj
  have ld1 := ldiv (ℓ := 7) (env := [H, PB, i, POOL, n, nP, j]) (by simp)
    (V _ 6 j (by simp) rfl (hWn j (by omega)))
    (V ([H, PB, i, POOL, n, nP, j] ++ [j]) 5 nP (by simp) rfl (hWn nP (by omega))) hnP
    (hWn _ (by omega))
  have m1 := mul ld1 (V [H, PB, i, POOL, n, nP, j] 5 nP (by simp) rfl (hWn nP (by omega)))
    (hWn _ (by omega))
  have a1 := add (V [H, PB, i, POOL, n, nP, j] 3 POOL (by simp) rfl (hWn POOL (by omega)))
    (V [H, PB, i, POOL, n, nP, j] 6 j (by simp) rfl (hWn j (by omega))) (hWn _ (by omega))
  have l1 := ldv a1 (by omega) (Or.inl p2) p1 (hWn _ (by omega))
  have fin := add m1 l1 (hWn _ (by omega))
  have hv : sr2lake3vIvA pv n nP i = j / nP * nP + pv j := by unfold sr2lake3vIvA; rw [hj]
  rw [hv]
  refine (lett sj fin).mono ?_
  have := sr2lnkrexm_ldT_mono (x := j) (X := n) (y := nP) (Y := nP) (by omega) le_rfl
  omega

end Sr2lnkrexG

/-! ## The scatter cells are the decoder table -/

section Math

variable {numJ nP : ℕ} (π : Fin numJ → Fin nP)

/-- The pool of name `j` as a number (`0` beyond `numJ`). -/
def sr2lake3vPv (j : ℕ) : ℕ := if h : j < numJ then (π ⟨j, h⟩).val else 0

/-- The cell after the names `j ≥ n − m` (descending pass). -/
def sr2lake3vDn (m s a : ℕ) : ℕ :=
  ((List.range' (numJ - m) m).find? (sr2lake3Q π s a)).elim 0 (· + 1)

theorem sr2lake3v_key {s a j : ℕ} (hj : j < numJ) (ha : a < nP) :
    sr2lake3vIvA (sr2lake3vPv π) numJ nP (numJ - 1 - j) = s * nP + a ↔
      sr2lake3Q π s a j = true := by
  have hjj : numJ - 1 - (numJ - 1 - j) = j := by omega
  unfold sr2lake3vIvA sr2lake3Q sr2lake3vPv
  rw [hjj]
  simp only [hj, dif_pos, decide_eq_true_eq]
  have hp := (π ⟨j, hj⟩).isLt
  have hnP : 0 < nP := by omega
  constructor
  · intro h
    have h1 : (j / nP * nP + (π ⟨j, hj⟩).val) / nP = (s * nP + a) / nP := by rw [h]
    have h2 : (j / nP * nP + (π ⟨j, hj⟩).val) % nP = (s * nP + a) % nP := by rw [h]
    rw [Nat.add_comm (j / nP * nP), Nat.add_mul_div_right _ _ hnP, Nat.div_eq_of_lt hp,
      Nat.add_comm (s * nP), Nat.add_mul_div_right _ _ hnP, Nat.div_eq_of_lt ha] at h1
    rw [Nat.add_comm (j / nP * nP), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp,
      Nat.add_comm (s * nP), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha] at h2
    exact ⟨h2, by omega⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

theorem sr2lake3v_dn_succ {m s a : ℕ} (hm : m < numJ) :
    sr2lake3vDn π (m + 1) s a =
      if sr2lake3Q π s a (numJ - 1 - m) = true then numJ - m else sr2lake3vDn π m s a := by
  unfold sr2lake3vDn
  have e : numJ - (m + 1) + 1 = numJ - m := by omega
  rw [List.range'_succ, e, List.find?_cons]
  have e2 : numJ - (m + 1) = numJ - 1 - m := by omega
  rw [e2]
  split_ifs with h <;> simp [h]
  omega

/-- **The scatter cells are the decoder table.** -/
theorem sr2lake3v_sc_inv {s a : ℕ} (ha : a < nP) :
    ∀ m ≤ numJ, sr2lake3Sc numJ (sr2lake3vIvA (sr2lake3vPv π) numJ nP) (fun _ => 0) m
      (s * nP + a) = (sr2lake3vDn π m s a : ℤ) := by
  intro m
  induction m with
  | zero => intro _; simp [sr2lake3Sc, sr2lake3vDn]
  | succ m ih =>
    intro hm
    rw [sr2lake3v_dn_succ π (by omega)]
    simp only [sr2lake3Sc]
    have hk := sr2lake3v_key π (s := s) (a := a) (j := numJ - 1 - m) (by omega) ha
    rw [show numJ - 1 - (numJ - 1 - m) = m by omega] at hk
    by_cases h : sr2lake3vIvA (sr2lake3vPv π) numJ nP m = s * nP + a
    · rw [if_pos h, if_pos (hk.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hk.mpr h')), ih (by omega)]

theorem sr2lake3v_dn_full (s a : ℕ) : sr2lake3vDn π numJ s a = sr2lake3InvM π numJ s a := by
  unfold sr2lake3vDn sr2lake3InvM
  rw [Nat.sub_self, List.range_eq_range']

end Math

/-! ## The scatter procedure -/

/-- The time of the INV scatter. -/
def sr2lake3vIvRT (numJ nP : ℕ) : ℕ := sr2lake3FillT numJ (sr2lake3vIvT numJ nP + 40)

/-- **The INV scatter.** Called with args `[INV, numJ, H, PB]`, header `[POOL, numJ, nP]` at `H`,
`POOL[j] = π j`, the cells `[INV, INV + (numJ/nP + 1)·nP)` zero. -/
theorem sr2lake3v_inv_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3ScatBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3vIvE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {numJ nP : ℕ} (π : Fin numJ → Fin nP)
    {μ : ℕ → ℤ} {H POOL INV PB : ℕ}
    (hH : ∀ s < 3, μ (H + s) = (([POOL, numJ, nP] : List ℕ).getD s 0 : ℤ))
    (hpool : ∀ j (hj : j < numJ), μ (POOL + j) = ((π ⟨j, hj⟩).val : ℤ))
    (hHP : H + 3 ≤ INV) (hPP : POOL + numJ ≤ INV)
    (hzero : ∀ x < (numJ / nP + 1) * nP, μ (INV + x) = 0)
    (hAP : INV + (numJ / nP + 1) * nP ≤ PB) (hsp : PB + sr2lake3vIvD ≤ lim.space)
    (hW : ((lim.space + 16 * (numJ + nP + 8) : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(INV : ℤ), (numJ : ℤ), (H : ℤ), (PB : ℤ)] μ (sr2lake3vIvRT numJ nP)
      fun r μ' => r = 0 ∧
        (∀ s ≤ numJ / nP, ∀ a < nP, μ' (INV + (s * nP + a)) = (sr2lake3InvM π numJ s a : ℤ)) ∧
        ∀ x < PB, (x < INV ∨ INV + (numJ / nP + 1) * nP ≤ x) → μ' x = μ x := by
  rcases Nat.eq_zero_or_pos nP with h0 | hnP
  · subst h0
    have hJ : numJ = 0 := by
      rcases Nat.eq_zero_or_pos numJ with h | h
      · exact h
      · exact absurd (π ⟨0, h⟩).isLt (by omega)
    subst hJ
    exact (sr2lake3ScatX_meets (D := sr2lake3vIvD) (t := sr2lake3vIvT 0 0)
      (K := 0) hp hq hdiv hpow hlog (μ := μ) (A := INV) (n := 0) (H := H) (PB := PB)
      (fun _ => 0) (by omega) le_rfl hsp hsw (by have := hW; push_cast at this ⊢; omega) hd
      (fun i hi => absurd hi (by omega)) (fun i hi => absurd hi (by omega))).mono le_rfl
      fun r μ' ⟨h1, _, h3⟩ => ⟨h1, fun s _ a ha => absurd ha (by omega),
        fun x hx hx' => h3 x hx (by simpa using hx')⟩
  have hsW : (lim.space : ℤ) + 16 * (numJ + nP + 8) ≤ lim.word := by exact_mod_cast hW
  have hm := sr2lake3ScatX_meets (D := sr2lake3vIvD) (t := sr2lake3vIvT numJ nP)
    (K := (numJ / nP + 1) * nP) hp hq hdiv hpow hlog (μ := μ) (A := INV) (n := numJ) (H := H)
    (PB := PB) (sr2lake3vIvA (sr2lake3vPv π) numJ nP) hAP le_rfl hsp hsw (by omega) hd
    (fun i hi => ?_) (fun i hi μc h1 => ?_)
  · refine hm.mono le_rfl fun r μ' ⟨r0, h2, h3⟩ => ⟨r0, fun s hs a ha => ?_, h3⟩
    have hx : s * nP + a < (numJ / nP + 1) * nP := by
      have : s * nP ≤ numJ / nP * nP := Nat.mul_le_mul_right _ hs
      rw [Nat.add_mul]; omega
    rw [h2 _ hx]
    have hc : (fun x => μ (INV + x)) = fun x => if x < (numJ / nP + 1) * nP then 0 else μ (INV + x) := by
      funext x; split_ifs with h
      · exact hzero x h
      · rfl
    have e := sr2lake3v_sc_inv π (s := s) ha numJ le_rfl
    rw [← sr2lake3v_dn_full]
    rw [← e]
    -- the start cells only matter on `[0, K)` where they are zero
    have key : ∀ m ≤ numJ, ∀ y < (numJ / nP + 1) * nP,
        sr2lake3Sc numJ (sr2lake3vIvA (sr2lake3vPv π) numJ nP) (fun x => μ (INV + x)) m y =
        sr2lake3Sc numJ (sr2lake3vIvA (sr2lake3vPv π) numJ nP) (fun _ => 0) m y := by
      intro m
      induction m with
      | zero => intro _ y hy; simp [sr2lake3Sc, hzero y hy]
      | succ m ih =>
        intro hm y hy
        simp only [sr2lake3Sc]
        rw [ih (by omega) y hy]
    exact key numJ le_rfl _ hx
  · have hj : numJ - 1 - i < numJ := by omega
    unfold sr2lake3vIvA sr2lake3vPv
    simp only [hj, dif_pos]
    have hp' := (π ⟨numJ - 1 - i, hj⟩).isLt
    have : (numJ - 1 - i) / nP ≤ numJ / nP := Nat.div_le_div_right (by omega)
    have : (numJ - 1 - i) / nP * nP ≤ numJ / nP * nP := Nat.mul_le_mul_right _ this
    rw [Nat.add_mul]; omega
  · have hin : ∀ x < PB, sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc x = μc x :=
      fun x hx => sr2lake3_edIn_lt hx
    refine Sr2lnkrexG.sr2lake3v_ivE (H := H) (POOL := POOL) (n := numJ) (nP := nP) (i := i) (PB := PB)
      (sr2lake3vPv π) (fun s hs => ?_) (by omega) hi hnP (fun j hj => ?_) (by omega)
    · rw [hin _ (by omega), h1 _ (by omega) (Or.inl (by omega))]
      exact ⟨hH s hs, by omega⟩
    · rw [hin _ (by omega), h1 _ (by omega) (Or.inl (by omega)), hpool j hj]
      refine ⟨by simp [sr2lake3vPv, hj], by omega, ?_⟩
      simp only [sr2lake3vPv, hj, dif_pos]; exact (π _).isLt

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
# Nested kind RAM, wTups: the name decoder `jOf` as a table (`ModSr2LayNestedKindRamTuJi`)

Prefix `sr2lnkrtTuJi`. Pure. The nested `jOf τ j'` is `find? (π j = d ∧ j / nP = s)` over
`finRange numJ` with `π : Fin numJ → Fin nPv` and a slot size `nP` unrelated to `nPv`.
A table `INV[s * nPv + a]` is built by a scatter over `i < numJ` in DESCENDING name order
`j = numJ - 1 - i` (last write wins, so the least name stays): address
`sr2lnkrtTuJiAd`, value `j + 1`.

* `sr2lnkrtTuJi_inv`: cell `(s, a)` of the scatter (start value `0`) is
  `(find? ...).elim 0 (j + 1)`, the value that `Sr2lnkrtTuBeIn.cols` asks for.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {numJ nPv : ℕ} (π : Fin numJ → Fin nPv) (nP : ℕ)

/-- The decoder predicate on numbers. -/
def sr2lnkrtTuJiQ (s a j : ℕ) : Bool :=
  if h : j < numJ then decide ((π ⟨j, h⟩).val = a ∧ j / nP = s) else false

/-- The scatter address of round `i`. -/
def sr2lnkrtTuJiAd (i : ℕ) : ℕ :=
  if h : numJ - 1 - i < numJ then (numJ - 1 - i) / nP * nPv + (π ⟨numJ - 1 - i, h⟩).val else 0

/-- The scatter value of round `i`. -/
def sr2lnkrtTuJiVal (i : ℕ) : ℕ := numJ - 1 - i + 1

theorem sr2lnkrtTuJi_key {N x1 y1 x2 y2 : ℕ} (h1 : y1 < N) (h2 : y2 < N)
    (h : x1 * N + y1 = x2 * N + y2) : x1 = x2 ∧ y1 = y2 := by
  have hN : 0 < N := by omega
  have a1 : (y1 + x1 * N) / N = x1 := by
    rw [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt h1]; simp
  have a2 : (y2 + x2 * N) / N = x2 := by
    rw [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt h2]; simp
  have b1 : (y1 + x1 * N) % N = y1 := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
  have b2 : (y2 + x2 * N) % N = y2 := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
  have e : y1 + x1 * N = y2 + x2 * N := by rw [Nat.add_comm y1, Nat.add_comm y2]; exact h
  refine ⟨?_, ?_⟩
  · rw [← a1, ← a2, e]
  · rw [← b1, ← b2, e]

/-- The cell after `m` rounds, as a search over the last `m` names. -/
def sr2lnkrtTuJiD (s a m : ℕ) : ℕ :=
  ((List.range' (numJ - m) m).find? (sr2lnkrtTuJiQ π nP s a)).elim 0 (· + 1)

theorem sr2lnkrtTuJi_sv (s a : ℕ) (ha : a < nPv) (c0 : ℕ → ℤ) (h0 : c0 (s * nPv + a) = 0) :
    ∀ m ≤ numJ, sr2lnkrtTuSvC (sr2lnkrtTuJiAd π nP) (fun i => (sr2lnkrtTuJiVal (numJ := numJ) i : ℤ))
      c0 m (s * nPv + a) = (sr2lnkrtTuJiD π nP s a m : ℤ)
  | 0, _ => by simp [sr2lnkrtTuSvC, h0, sr2lnkrtTuJiD]
  | m + 1, hm => by
    have ih := sr2lnkrtTuJi_sv s a ha c0 h0 m (by omega)
    have hj : numJ - 1 - m < numJ := by omega
    have hD : sr2lnkrtTuJiD π nP s a (m + 1) =
        if sr2lnkrtTuJiQ π nP s a (numJ - 1 - m) = true then numJ - 1 - m + 1
        else sr2lnkrtTuJiD π nP s a m := by
      unfold sr2lnkrtTuJiD
      have e : numJ - (m + 1) = numJ - 1 - m := by omega
      have e2 : numJ - 1 - m + 1 = numJ - m := by omega
      rw [e, List.range'_succ, e2]
      by_cases hq : sr2lnkrtTuJiQ π nP s a (numJ - 1 - m) = true
      · simp [hq]; omega
      · simp [hq]
    simp only [sr2lnkrtTuSvC]
    rw [ih, hD]
    have hq : (sr2lnkrtTuJiAd π nP m = s * nPv + a) ↔
        sr2lnkrtTuJiQ π nP s a (numJ - 1 - m) = true := by
      simp only [sr2lnkrtTuJiAd, hj, ↓reduceDIte, sr2lnkrtTuJiQ, decide_eq_true_eq]
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := sr2lnkrtTuJi_key (π ⟨_, hj⟩).isLt ha h
        exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩
        rw [h1, h2]
    by_cases hQ : sr2lnkrtTuJiQ π nP s a (numJ - 1 - m) = true
    · rw [if_pos (hq.2 hQ), if_pos hQ]; simp [sr2lnkrtTuJiVal]
    · rw [if_neg (fun h => hQ (hq.1 h)), if_neg hQ]

/-- The predicate on `Fin numJ` agrees with the one on numbers. -/
theorem sr2lnkrtTuJi_find_map (s a : ℕ) :
    ((List.finRange numJ).find? fun j => decide ((π j).val = a ∧ j.val / nP = s)).map
        (fun j => j.val) = (List.range numJ).find? (sr2lnkrtTuJiQ π nP s a) := by
  rw [← List.map_coe_finRange_eq_range, List.find?_map]
  congr 2
  funext j
  simp [sr2lnkrtTuJiQ, j.isLt]

/-- **The scatter computes the decoder.** -/
theorem sr2lnkrtTuJi_inv (s a : ℕ) (ha : a < nPv) (c0 : ℕ → ℤ) (h0 : c0 (s * nPv + a) = 0) :
    sr2lnkrtTuSvC (sr2lnkrtTuJiAd π nP) (fun i => (sr2lnkrtTuJiVal (numJ := numJ) i : ℤ))
      c0 numJ (s * nPv + a) =
      (((List.finRange numJ).find? fun j => decide ((π j).val = a ∧ j.val / nP = s)).elim 0
        fun j => j.val + 1 : ℕ) := by
  rw [sr2lnkrtTuJi_sv π nP s a ha c0 h0 numJ le_rfl]
  have e := sr2lnkrtTuJi_find_map π nP s a
  unfold sr2lnkrtTuJiD
  rw [Nat.sub_self, ← List.range_eq_range', ← e]
  cases (List.finRange numJ).find? fun j => decide ((π j).val = a ∧ j.val / nP = s) <;> simp

/-- The scatter addresses stay in the table `[0, (numJ / nP + 1) * nPv)`. -/
theorem sr2lnkrtTuJi_ad_lt (i : ℕ) (hi : i < numJ) :
    sr2lnkrtTuJiAd π nP i < (numJ / nP + 1) * nPv := by
  have h : numJ - 1 - i < numJ := by omega
  unfold sr2lnkrtTuJiAd
  rw [dif_pos h]
  have h1 : (numJ - 1 - i) / nP ≤ numJ / nP := Nat.div_le_div_right (by omega)
  have h2 := (π ⟨_, h⟩).isLt
  calc _ < ((numJ - 1 - i) / nP + 1) * nPv := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-! ## Expressions -/

section exprs

open Sr2lnkrexE

/-- The INV address expression: header `[POOL, n, nP, nPv]` at levels `3..6`;
`j = n - 1 - i` at level `7`. Value `sr2lnkrtTuJiAd`. -/
def sr2lnkrtTuJiAdE : Sr2lnkrexE :=
  sr2lake3Pre 0 0 4
    (lett (sub (sub (v 4) (c 1)) (v 2))
      (add (mul (sr2lnkrexmLdiv 8 (v 7) (v 5)) (v 6)) (ld (add (v 3) (v 7)))))

/-- The INV value expression `n - i` (header at `H`). -/
def sr2lnkrtTuJiValE : Sr2lnkrexE := sub (ld (add (v 0) (c 1))) (v 2)

/-- Time bound of the address expression. -/
def sr2lnkrtTuJiAdT (n nP : ℕ) : ℕ := sr2lnkrexmLdT n nP + 700

end exprs

/-- The pool of name `j` as a number (`0` beyond `numJ`). -/
def sr2lnkrtTuJiPv (j : ℕ) : ℕ := if h : j < numJ then (π ⟨j, h⟩).val else 0

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The INV address rule.** -/
theorem sr2lnkrtTuJi_adE {H POOL nP' i : ℕ} (hnJ : ∀ s < 4, ν (H + s) =
      (([POOL, numJ, nP', nPv] : List ℕ).getD s 0 : ℤ) ∧ H + s < PB)
    (hPS : PB ≤ S) (hi : i < numJ) (hnP : 1 ≤ nP')
    (hpool : ∀ j < numJ, ν (POOL + j) = (sr2lnkrtTuJiPv π j : ℤ) ∧ POOL + j < PB)
    (hW : (((numJ / nP' + 1) * nPv + S + 16 * (numJ + nP' + nPv + 8) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lnkrtTuJiAdE [H, PB, i] (sr2lnkrtTuJiAd π nP' i)
      (sr2lnkrtTuJiAdT numJ nP') := by
  have hWn : ∀ y : ℕ, y ≤ (numJ / nP' + 1) * nPv + S + 16 * (numJ + nP' + nPv + 8) → (y : ℤ) ≤ W :=
    fun y hy => le_trans (Int.ofNat_le.mpr hy) hW
  have hSW : (S : ℤ) ≤ W := hWn S (by omega)
  have hHS : H + 4 ≤ S := by have := (hnJ 3 (by norm_num)).2; omega
  have hj0 : numJ - 1 - i < numJ := by omega
  have hAd := sr2lnkrtTuJi_ad_lt π nP' i hi
  have hAdE : sr2lnkrtTuJiAd π nP' i = (numJ - 1 - i) / nP' * nPv + sr2lnkrtTuJiPv π (numJ - 1 - i) := by
    unfold sr2lnkrtTuJiAd sr2lnkrtTuJiPv; simp only [hj0, dite_true]
  rw [hAdE]
  generalize hj : numJ - 1 - i = j at hAdE
  have hjn : j < numJ := by omega
  obtain ⟨p1, p2⟩ := hpool j hjn
  have hjd : j / nP' * nPv ≤ (numJ / nP' + 1) * nPv := by
    apply Nat.mul_le_mul_right; have := Nat.div_le_div_right (c := nP') (show j ≤ numJ by omega); omega
  have hpl : sr2lnkrtTuJiPv π j < nPv := by
    unfold sr2lnkrtTuJiPv; simp only [hjn, dite_true]; exact (π ⟨j, hjn⟩).isLt
  refine Sr2lnkrexG.mono (t := sr2lnkrexmLdT numJ nP' + 300 + 80 * 4) ?_
    (by unfold sr2lnkrtTuJiAdT; omega)
  refine Sr2lnkrexG.pre (kH := 0) (H := H) (fun s => ([POOL, numJ, nP', nPv] : List ℕ).getD s 0)
    hSW 4 0 [H, PB, i] (by simp) rfl (by simpa using hHS) (fun s hs => ?_) ?_
  · obtain ⟨h1, h2⟩ := hnJ s hs
    refine ⟨by simpa using h1, Or.inl (by simpa using h2), hWn _ ?_⟩
    simp only [Nat.zero_add]
    interval_cases s <;> simp <;> omega
  have he : [H, PB, i] ++ (List.range 4).map (fun s => ([POOL, numJ, nP', nPv] : List ℕ).getD (0 + s) 0) =
      [H, PB, i, POOL, numJ, nP', nPv] := by simp [List.range_succ]
  rw [he]
  have V : ∀ (e : List ℕ) (k y : ℕ), k < e.length → e.getD k 0 = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (.v k) e y 15 := fun e k y h1 h2 h3 => vat h1 h2 h3
  have sj := sub (sub (V [H, PB, i, POOL, numJ, nP', nPv] 4 numJ (by simp) rfl (hWn numJ (by omega)))
    (c (hWn 1 (by omega)))) (V [H, PB, i, POOL, numJ, nP', nPv] 2 i (by simp) rfl
      (hWn i (by omega)))
  rw [hj] at sj
  have ld1 := ldiv (ℓ := 8) (env := [H, PB, i, POOL, numJ, nP', nPv, j]) (by simp)
    (V _ 7 j (by simp) rfl (hWn j (by omega)))
    (V ([H, PB, i, POOL, numJ, nP', nPv, j] ++ [j]) 5 nP' (by simp) rfl (hWn nP' (by omega))) hnP
    (hWn _ (by omega))
  have m1 := mul ld1 (V [H, PB, i, POOL, numJ, nP', nPv, j] 6 nPv (by simp) rfl (hWn nPv (by omega)))
    (hWn _ (by omega))
  have a1 := add (V [H, PB, i, POOL, numJ, nP', nPv, j] 3 POOL (by simp) rfl (hWn POOL (by omega)))
    (V [H, PB, i, POOL, numJ, nP', nPv, j] 7 j (by simp) rfl (hWn j (by omega))) (hWn _ (by omega))
  have l1 := ldv a1 (by omega) (Or.inl p2) p1 (hWn _ (by omega))
  have fin := add m1 l1 (hWn _ (by omega))
  refine (lett sj fin).mono ?_
  have := sr2lnkrexm_ldT_mono (x := j) (X := numJ) (y := nP') (Y := nP') (by omega) le_rfl
  omega

/-- **The INV value rule** (`numJ - i`). -/
theorem sr2lnkrtTuJi_valE {H n i y : ℕ} (hH : ν (H + 1) = n) (hPS : PB ≤ S) (hHP : H + 1 < PB)
    (hHW : ((H + 1 : ℕ) : ℤ) ≤ W) (hH0 : (H : ℤ) ≤ W) (h1W : ((1 : ℕ) : ℤ) ≤ W)
    (hnW : (n : ℤ) ≤ W) (hiW : (i : ℤ) ≤ W) (hy : y = n - i) :
    Sr2lnkrexG W S PB D ν sr2lnkrtTuJiValE [H, PB, i] y 150 := by
  subst hy
  have a := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := [H, PB, i]) (k := 0) (y := H) (by simp) rfl hH0)
    (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := [H, PB, i]) h1W) hHW)
    (by omega) (Or.inl hHP) hH hnW
  exact (Sr2lnkrexG.sub a (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [H, PB, i]) (k := 2) (y := i) (by simp) rfl hiW)).mono (by omega)

end Sr2lnkrexG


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
# Shared-rows 2.8532298: kind RAM library, the offset and class tables (`ModSr2LayKindRamLibEdgesPairs`)

Prefix `sr2lkre`. One sweep over the tag pairs `(λ₁, λ₂)` in `trips` order, with a counter
`c = sr2lkrlTripOff λ₁ λ₂`:
* `OFF[λ₁·nT + λ₂] := c` (the offset table, read by the receiver kernel);
* for `λ₁ ≠ λ₂`: `σ = |SF λ₁ \ SF λ₂| + |SO λ₁ \ SO λ₂|` by two crossing counts, and the class
  entries `CT[(1+nb)(c+z)] = 0`, `CT[(1+nb)(c+z) + 1 + r] = SIGT[(λ₁·nT + λ₂)·nb + r]` for
  `z < 2^σ` (into scratch; copied behind the edge table at the end);
* `c += 2^σ`.

Procedures: `sr2lkreEntBody` (one class entry), `sr2lkrePairBody` (the entries of one pair),
`sr2lkreStepBody` (one pair), `sr2lkreRowBody` (`λ₂` loop), `sr2lkrePairsBody` (`λ₁` loop,
returns `#trips`). Main result `sr2lkrePairs_meets`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Trips math -/

namespace Sr2lvgPar

variable (g : Sr2lvgPar)

theorem sr2lkre_off_succ (l₁ l₂ : ℕ) :
    g.sr2lkrlTripOff l₁ (l₂ + 1) = g.sr2lkrlTripOff l₁ l₂ + g.sr2lkrlTripLen l₁ l₂ := by
  unfold sr2lkrlTripOff
  rw [List.range_succ, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

theorem sr2lkre_off_row (l₁ : ℕ) :
    g.sr2lkrlTripOff l₁ (2 ^ g.nK) = g.sr2lkrlTripOff (l₁ + 1) 0 := by
  unfold sr2lkrlTripOff
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem sr2lkre_off_len : g.sr2lkrlTripOff (2 ^ g.nK) 0 = g.trips.length := by
  unfold sr2lkrlTripOff trips
  simp only [List.range_zero, List.map_nil, List.sum_nil, add_zero, List.length_flatMap]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  congr 1
  refine List.map_congr_left fun b _ => ?_
  unfold sr2lkrlTripLen
  split_ifs <;> simp

theorem sr2lkre_off_mono2 (l₁ : ℕ) {l₂ l₂' : ℕ} (h : l₂ ≤ l₂') :
    g.sr2lkrlTripOff l₁ l₂ ≤ g.sr2lkrlTripOff l₁ l₂' := by
  induction l₂', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [g.sr2lkre_off_succ]; omega

theorem sr2lkre_off_mono1 {l₁ l₁' : ℕ} (h : l₁ ≤ l₁') :
    g.sr2lkrlTripOff l₁ 0 ≤ g.sr2lkrlTripOff l₁' 0 := by
  induction l₁', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [← g.sr2lkre_off_row]
    exact ih.trans (g.sr2lkre_off_mono2 n (Nat.zero_le _))

/-- The offsets lie inside `trips`. -/
theorem sr2lkre_off_le {l₁ l₂ : ℕ} (h₁ : l₁ < 2 ^ g.nK) (h₂ : l₂ ≤ 2 ^ g.nK) :
    g.sr2lkrlTripOff l₁ l₂ ≤ g.trips.length := by
  rw [← g.sr2lkre_off_len]
  calc g.sr2lkrlTripOff l₁ l₂ ≤ g.sr2lkrlTripOff l₁ (2 ^ g.nK) := g.sr2lkre_off_mono2 l₁ h₂
    _ = g.sr2lkrlTripOff (l₁ + 1) 0 := g.sr2lkre_off_row l₁
    _ ≤ _ := g.sr2lkre_off_mono1 h₁

/-- The crossing count is at most the forbidden sizes. -/
theorem sr2lkre_sigma_le (hOK : g.OK) (l₁ l₂ : ℕ) : g.sigma l₁ l₂ ≤ g.NF + g.NO := by
  obtain ⟨hSF, hcF, hSO, hcO⟩ := hOK l₁
  have h1 : (g.xF l₁ l₂).card ≤ g.NF :=
    (Finset.card_le_card (Finset.sdiff_subset.trans hSF)).trans (by simp)
  have h2 : (g.xO l₁ l₂).card ≤ g.NO :=
    (Finset.card_le_card (Finset.sdiff_subset.trans hSO)).trans (by simp)
  unfold sigma; omega

/-- **The tuple at an index of a block.** -/
theorem sr2lkre_trip_at {l₁ l₂ τ : ℕ} (h₁ : l₁ < 2 ^ g.nK) (h₂ : l₂ < 2 ^ g.nK)
    (hlo : g.sr2lkrlTripOff l₁ l₂ ≤ τ)
    (hhi : τ < g.sr2lkrlTripOff l₁ l₂ + g.sr2lkrlTripLen l₁ l₂) :
    sr2lvlTrip g τ = (l₁, l₂, τ - g.sr2lkrlTripOff l₁ l₂) := by
  have hne : l₁ ≠ l₂ := by
    intro h; subst h; simp [sr2lkrlTripLen] at hhi; omega
  have hz : τ - g.sr2lkrlTripOff l₁ l₂ < 2 ^ g.sigma l₁ l₂ := by
    simp [sr2lkrlTripLen, hne] at hhi; omega
  have hx : (l₁, l₂, τ - g.sr2lkrlTripOff l₁ l₂) ∈ g.trips := g.mem_trips.2 ⟨h₁, h₂, hne, hz⟩
  have hi := g.sr2lkrl_trips_idxOf h₁ h₂ hne hz
  rw [show g.sr2lkrlTripOff l₁ l₂ + (τ - g.sr2lkrlTripOff l₁ l₂) = τ by omega] at hi
  have hlt : g.trips.idxOf (l₁, l₂, τ - g.sr2lkrlTripOff l₁ l₂) < g.trips.length :=
    List.idxOf_lt_length_of_mem hx
  unfold sr2lvlTrip
  rw [hi] at hlt
  rw [List.getD_eq_getElem _ _ hlt]
  have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
  simp only [hi] at this
  exact this

end Sr2lvgPar

/-! ## 2. Layout facts -/

/-- 0/1 membership word as a `Bool` word. -/
theorem sr2lkre_mem_B (S : Finset ℕ) (s : ℕ) : sr2lkrlMem S s = sr2lkreB (sr2lkreM S s) := by
  by_cases h : s ∈ S <;> simp [sr2lkrlMem, sr2lkreB, sr2lkreM, h]

/-- **Addresses and limits** of the geometry tables. -/
structure Sr2lkreGeo (lim : Limits) (g : Sr2lvgPar) (nb Wb SFT SOT RFT ROT SIGT POW : ℕ) :
    Prop where
  ok : g.OK
  wb : g.nK + g.NF + g.NO ≤ Wb
  sF : SFT + 2 ^ g.nK * g.NF ≤ lim.space
  sO : SOT + 2 ^ g.nK * g.NO ≤ lim.space
  rF : RFT + 2 ^ g.nK * g.NF ≤ lim.space
  rO : ROT + 2 ^ g.nK * g.NO ≤ lim.space
  sg : SIGT + 2 ^ g.nK * 2 ^ g.nK * nb ≤ lim.space
  pw : POW + (2 * Wb + 3) ≤ lim.space
  word : (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) + (lim.space : ℤ) ≤ lim.word

/-- **The geometry tables in memory** (read-only for the edge writer). -/
def Sr2lkreRd (μ : ℕ → ℤ) (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ)
    (nb Wb SFT SOT RFT ROT SIGT POW : ℕ) : Prop :=
  (∀ l < 2 ^ g.nK, ∀ s < g.NF, μ (SFT + l * g.NF + s) = sr2lkrlMem (g.SF l) s ∧
    μ (RFT + l * g.NF + s) = sr2lkrlRk (g.SF l) g.NF s) ∧
  (∀ l < 2 ^ g.nK, ∀ s < g.NO, μ (SOT + l * g.NO + s) = sr2lkrlMem (g.SO l) s ∧
    μ (ROT + l * g.NO + s) = sr2lkrlRk (g.SO l) g.NO s) ∧
  (∀ b < 2 * Wb + 3, μ (POW + b) = ((2 ^ b : ℕ) : ℤ)) ∧
  (∀ l₁ < 2 ^ g.nK, ∀ l₂ < 2 ^ g.nK, (sigOf l₁ l₂).length = nb ∧
    ∀ r < nb, μ (SIGT + (l₁ * 2 ^ g.nK + l₂) * nb + r) = ((sigOf l₁ l₂).getD r 0 : ℤ))

/-- A class entry in scratch: `0`, then the crossing counts of the tuple's tag pair. -/
def sr2lkreClsOk (μ : ℕ → ℤ) (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ) (CT nb τ : ℕ) : Prop :=
  μ (CT + (1 + nb) * τ) = 0 ∧ ∀ r < nb,
    μ (CT + (1 + nb) * τ + 1 + r) = ((sigOf (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1).getD r 0 : ℤ)

/-- The scratch region of the sweep: the offset table and the class entries. -/
def sr2lkreWP (OFF nT CT nb nTr a : ℕ) : Prop :=
  (OFF ≤ a ∧ a < OFF + nT * nT) ∨ (CT ≤ a ∧ a < CT + (1 + nb) * nTr)

/-! ## 3. One class entry -/

/-- Args `[DST, SRC, nb]`: `DST[0] := 0`, `DST[1 + r] := SRC[r]`. -/
def sr2lkreEntBody (iCopy : ℕ) : Stmt :=
  .store (v 0) (k 0) ;; .call iCopy [v 2, v 1, v 0 +' k 1] 3 ;; .set 0 (k 0)

/-- Time of `sr2lkreEntBody`. -/
def sr2lkreEntT (nb : ℕ) : ℕ := sr2lkreCopyT nb + 20

set_option maxHeartbeats 2000000 in
theorem sr2lkreEnt_meets {lim : Limits} {P : Program} {p d iCopy : ℕ}
    (hp : P[p]? = some (sr2lkreEntBody iCopy)) (hc : P[iCopy]? = some sr2lkreCopyBody)
    {μ : ℕ → ℤ} {DST SRC nb : ℕ} (hdis : SRC + nb ≤ DST ∨ DST + 1 + nb ≤ SRC)
    (hs1 : DST + 1 + nb ≤ lim.space) (hs2 : SRC + nb ≤ lim.space)
    (hw : (lim.space : ℤ) + 1 ≤ lim.word) (hd : d < lim.depth) :
    Meets lim P p d [(DST : ℤ), (SRC : ℤ), (nb : ℤ)] μ (sr2lkreEntT nb) fun r μ' =>
      r = 0 ∧ μ' DST = 0 ∧ (∀ r < nb, μ' (DST + 1 + r) = μ (SRC + r)) ∧
        (∀ a, a < DST ∨ DST + 1 + nb ≤ a → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lkreEntBody sr2lkreEntT
  have hsw0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  refine Ends.storeToThen DST 0 ?_ (by simp [frame]; omega) (by light_time)
  have hcp := sr2lkreCopy_meets (lim := lim) (d := d + 1) (μ := Function.update μ DST 0)
    (n := nb) (SRC := SRC) (DST := DST + 1) hc (by omega) hs2 (by omega) hw
  refine Ends.callToThen hcp (fun r μ' ⟨_, hcp1, hcp2⟩ => ?_) ?_ hd (by light_time)
  · refine Ends.setTo 0 ⟨by simp [frame], ?_, ?_, ?_⟩ (by simp; omega) (by light_time)
    · show μ' DST = 0
      rw [hcp2 _ (by omega)]; simp
    · intro r hr
      show μ' (DST + 1 + r) = μ (SRC + r)
      rw [hcp1 r hr, Function.update_of_ne (by omega)]
    · intro a ha
      show μ' a = μ a
      rw [hcp2 a (by omega), Function.update_of_ne (by omega)]
  · refine ⟨by simp [frame, abs_le]; omega, ?_⟩
    simp [frame]

/-! ## 4. The entries of one pair -/

/-- Args `[m, CT, c, nb, SRC]`; counter `5`, accumulator `6`. For `z < m`: the entry
`(c + z)` from the row `SRC`. -/
def sr2lkrePairBody (iEnt : ℕ) : Stmt :=
  sr2lkreLoop 5 0 6 iEnt [v 1 +' (k 1 +' v 3) *' (v 2 +' v 5), v 4, v 3]

/-- Time of `sr2lkrePairBody`. -/
def sr2lkrePairT (m nb : ℕ) : ℕ := m * (sr2lkreEntT nb + 30) + 8

set_option maxHeartbeats 4000000 in
theorem sr2lkrePair_meets {lim : Limits} {P : Program} {p d iEnt iCopy : ℕ}
    (hp : P[p]? = some (sr2lkrePairBody iEnt)) (he : P[iEnt]? = some (sr2lkreEntBody iCopy))
    (hc : P[iCopy]? = some sr2lkreCopyBody)
    {μ : ℕ → ℤ} {m CT c nb SRC : ℕ}
    (hdis : SRC + nb ≤ CT + (1 + nb) * c ∨ CT + (1 + nb) * (c + m) ≤ SRC)
    (hs1 : CT + (1 + nb) * (c + m) ≤ lim.space) (hs2 : SRC + nb ≤ lim.space)
    (hw : (lim.space : ℤ) + 1 ≤ lim.word) (hmw : (m : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(m : ℤ), (CT : ℤ), (c : ℤ), (nb : ℤ), (SRC : ℤ)] μ (sr2lkrePairT m nb)
      fun _ μ' => (∀ z < m, μ' (CT + (1 + nb) * (c + z)) = 0 ∧
          ∀ r < nb, μ' (CT + (1 + nb) * (c + z) + 1 + r) = μ (SRC + r)) ∧
        (∀ a, a < CT + (1 + nb) * c ∨ CT + (1 + nb) * (c + m) ≤ a → μ' a = μ a) := by
  have hsw0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  refine sr2lkreLoop_meets hp (by omega) (by omega) (by omega) (n := m) (by simp [frame])
    (fun z _ μ' => (∀ z' < z, μ' (CT + (1 + nb) * (c + z')) = 0 ∧
          ∀ r < nb, μ' (CT + (1 + nb) * (c + z') + 1 + r) = μ (SRC + r)) ∧
        (∀ a, a < CT + (1 + nb) * c ∨ CT + (1 + nb) * (c + z) ≤ a → μ' a = μ a))
    (fun z _ => [((CT + (1 + nb) * (c + z) : ℕ) : ℤ), (SRC : ℤ), (nb : ℤ)])
    (fun _ => sr2lkreEntT nb) ?_ ⟨fun z hz => absurd hz (by omega), fun a _ => rfl⟩ ?_
    (by omega) hmw ?_
  · intro z acc μ' hz _
    have hle : CT + (1 + nb) * (c + z) + 1 + nb ≤ CT + (1 + nb) * (c + m) := by
      have : (1 + nb) * (c + z) + (1 + nb) ≤ (1 + nb) * (c + m) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hle' : (1 + nb) * (c + z) ≤ lim.space := by omega
    have hle'' : (c + z) ≤ (1 + nb) * (c + z) := Nat.le_mul_of_pos_left _ (by omega)
    have hq : (1 + (nb : ℤ)) * ((c : ℤ) + (z : ℤ)) ≤ lim.space := by exact_mod_cast hle'
    have hq0 : 0 ≤ (1 + (nb : ℤ)) * ((c : ℤ) + (z : ℤ)) := by positivity
    have hCT : (CT : ℤ) + (1 + (nb : ℤ)) * ((c : ℤ) + (z : ℤ)) ≤ lim.space := by
      have : CT + (1 + nb) * (c + z) ≤ lim.space := by omega
      exact_mod_cast this
    have hcz : (c : ℤ) + z ≤ lim.space := by
      have : c + z ≤ lim.space := by omega
      exact_mod_cast this
    refine ⟨fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;>
        simp [sr2lkreLoopL, frame, abs_le, -abs_mul] <;> omega
    · simp [sr2lkreLoopL, Function.update_apply, frame]
  · intro z hz acc μ' ⟨hI1, hI2⟩
    have hle : CT + (1 + nb) * (c + z) + 1 + nb ≤ CT + (1 + nb) * (c + m) := by
      have : (1 + nb) * (c + z) + (1 + nb) ≤ (1 + nb) * (c + m) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hlo : CT + (1 + nb) * c ≤ CT + (1 + nb) * (c + z) := by
      have := Nat.mul_le_mul_left (1 + nb) (show c ≤ c + z by omega); omega
    have hz1 : CT + (1 + nb) * (c + (z + 1)) = CT + (1 + nb) * (c + z) + 1 + nb := by ring
    refine (sr2lkreEnt_meets he hc (μ := μ') (DST := CT + (1 + nb) * (c + z)) (SRC := SRC)
      (nb := nb) (by omega) (by omega) hs2 hw (by omega)).mono le_rfl ?_
    rintro r μ'' ⟨-, h0, hcp, hk⟩
    have hsrc : ∀ r < nb, μ' (SRC + r) = μ (SRC + r) := fun r hr => hI2 _ (by omega)
    refine ⟨fun z' hz' => ?_, fun a ha => ?_⟩
    · by_cases hzz : z' = z
      · subst hzz
        exact ⟨h0, fun r hr => by rw [hcp r hr, hsrc r hr]⟩
      · have hz'' : z' < z := by omega
        have hle2 : CT + (1 + nb) * (c + z') + 1 + nb ≤ CT + (1 + nb) * (c + z) := by
          have : (1 + nb) * (c + z') + (1 + nb) ≤ (1 + nb) * (c + z) := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
          omega
        obtain ⟨a0, a1⟩ := hI1 z' hz''
        refine ⟨by rw [hk _ (by omega), a0], fun r hr => by rw [hk _ (by omega), a1 r hr]⟩
    · rw [hk a (by omega), hI2 a (by omega)]
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, sr2lkrePairT]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    have h : ∀ x y : ℕ, x ≤ y → m * x + 8 ≤ m * y + 8 := fun x y h => by
      have := Nat.mul_le_mul_left m h; omega
    exact h _ _ (by omega)


/-! ## 5. One tag pair -/

theorem Sr2lkreGeo.w2 {lim : Limits} {g : Sr2lvgPar} {nb Wb SFT SOT RFT ROT SIGT POW : ℕ}
    (G : Sr2lkreGeo lim g nb Wb SFT SOT RFT ROT SIGT POW) :
    ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) + (lim.space : ℤ) ≤ lim.word := by
  have h := G.word
  have : 2 ^ (2 * Wb + 2) ≤ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) := Nat.le_mul_of_pos_left _ (by omega)
  have : ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
    exact_mod_cast this
  linarith

theorem sr2lkre_pow_le {x y : ℕ} (h : x ≤ y) : ((2 ^ x : ℕ) : ℤ) ≤ ((2 ^ y : ℕ) : ℤ) := by
  exact_mod_cast Nat.pow_le_pow_right (by norm_num) h

theorem sr2lkreClsOk_congr {μ μ' : ℕ → ℤ} {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ} {CT nb τ : ℕ}
    (h : sr2lkreClsOk μ g sigOf CT nb τ)
    (hk : ∀ a, CT + (1 + nb) * τ ≤ a → a ≤ CT + (1 + nb) * τ + nb → μ' a = μ a) :
    sr2lkreClsOk μ' g sigOf CT nb τ :=
  ⟨by rw [hk _ le_rfl (by omega), h.1], fun r hr => by rw [hk _ (by omega) (by omega), h.2 r hr]⟩

theorem sr2lkre_mul_lt {a b n : ℕ} (ha : a < n) (hb : b < n) : a * n + b < n * n := by
  have : (a + 1) * n ≤ n * n := Nat.mul_le_mul_right _ ha
  rw [Nat.add_mul, one_mul] at this; omega

/-- Args `[λ₁, λ₂, c, nT, NF, NO, SFT, SOT, OFF, POW, CT, nb, SIGT]`; locals `13, 14`. -/
def sr2lkreStepBody (iCnt iPair : ℕ) : Stmt :=
  .store (v 8 +' v 0 *' v 3 +' v 1) (v 2) ;;
  .ite (v 0 =' v 1) (.set 0 (v 2))
    (.call iCnt [v 4, v 6 +' v 0 *' v 4, v 6 +' v 1 *' v 4] 13 ;;
     .call iCnt [v 5, v 7 +' v 0 *' v 5, v 7 +' v 1 *' v 5] 14 ;;
     .set 13 (v 13 +' v 14) ;;
     .call iPair [M (v 9 +' v 13), v 10, v 2, v 11, v 12 +' (v 0 *' v 3 +' v 1) *' v 11] 14 ;;
     .set 0 (v 2 +' M (v 9 +' v 13)))

/-- Time of `sr2lkreStepBody` at a tag pair. -/
def sr2lkreStepT (g : Sr2lvgPar) (nb l₁ l₂ : ℕ) : ℕ :=
  sr2lkreCntT g.NF + sr2lkreCntT g.NO + sr2lkrePairT (g.sr2lkrlTripLen l₁ l₂) nb + 80

set_option maxHeartbeats 8000000 in
/-- **One tag pair** of the sweep. -/
theorem sr2lkreStep_meets {lim : Limits} {P : Program} {p d iCnt iPair iEnt iCopy : ℕ}
    (hp : P[p]? = some (sr2lkreStepBody iCnt iPair)) (hcnt : P[iCnt]? = some sr2lkreCntBody)
    (hpair : P[iPair]? = some (sr2lkrePairBody iEnt))
    (he : P[iEnt]? = some (sr2lkreEntBody iCopy)) (hc : P[iCopy]? = some sr2lkreCopyBody)
    {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ} {nb Wb SFT SOT RFT ROT SIGT POW OFF CT : ℕ}
    (G : Sr2lkreGeo lim g nb Wb SFT SOT RFT ROT SIGT POW) {μ : ℕ → ℤ} {l₁ l₂ : ℕ}
    (h₁ : l₁ < 2 ^ g.nK) (h₂ : l₂ < 2 ^ g.nK)
    (hR : ∀ μ'' : ℕ → ℤ, (∀ a, ¬ sr2lkreWP OFF (2 ^ g.nK) CT nb g.trips.length a → μ'' a = μ a) →
      Sr2lkreRd μ'' g sigOf nb Wb SFT SOT RFT ROT SIGT POW)
    (hsO : OFF + 2 ^ g.nK * 2 ^ g.nK ≤ lim.space)
    (hsC : CT + (1 + nb) * g.trips.length ≤ lim.space)
    (hOC : OFF + 2 ^ g.nK * 2 ^ g.nK ≤ CT ∨ CT + (1 + nb) * g.trips.length ≤ OFF)
    (hSC : SIGT + 2 ^ g.nK * 2 ^ g.nK * nb ≤ CT ∨ CT + (1 + nb) * g.trips.length ≤ SIGT)
    (hd : d + 2 < lim.depth) :
    Meets lim P p d [(l₁ : ℤ), (l₂ : ℤ), (g.sr2lkrlTripOff l₁ l₂ : ℤ), ((2 ^ g.nK : ℕ) : ℤ),
        (g.NF : ℤ), (g.NO : ℤ), (SFT : ℤ), (SOT : ℤ), (OFF : ℤ), (POW : ℤ), (CT : ℤ), (nb : ℤ),
        (SIGT : ℤ)] μ (sr2lkreStepT g nb l₁ l₂) fun r μ' =>
      r = (g.sr2lkrlTripOff l₁ (l₂ + 1) : ℤ) ∧
      μ' (OFF + l₁ * 2 ^ g.nK + l₂) = (g.sr2lkrlTripOff l₁ l₂ : ℤ) ∧
      (∀ τ, g.sr2lkrlTripOff l₁ l₂ ≤ τ → τ < g.sr2lkrlTripOff l₁ (l₂ + 1) →
        sr2lkreClsOk μ' g sigOf CT nb τ) ∧
      (∀ a, a ≠ OFF + l₁ * 2 ^ g.nK + l₂ → (a < CT + (1 + nb) * g.sr2lkrlTripOff l₁ l₂ ∨
        CT + (1 + nb) * g.sr2lkrlTripOff l₁ (l₂ + 1) ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lkreStepBody sr2lkreStepT
  -- math facts
  have hok := G.ok
  obtain ⟨hSF, -, hSO, -⟩ := hok l₁
  have hsig := g.sr2lkre_sigma_le hok l₁ l₂
  have hwb := G.wb
  have hsucc := g.sr2lkre_off_succ l₁ l₂
  have hle1 := g.sr2lkre_off_le h₁ (show l₂ + 1 ≤ 2 ^ g.nK by omega)
  have htrip : ∀ τ, g.sr2lkrlTripOff l₁ l₂ ≤ τ → τ < g.sr2lkrlTripOff l₁ (l₂ + 1) →
      sr2lvlTrip g τ = (l₁, l₂, τ - g.sr2lkrlTripOff l₁ l₂) := fun τ ha hb =>
    g.sr2lkre_trip_at h₁ h₂ ha (by omega)
  have hw2 := G.w2
  have hpw := G.pw
  have hsF := G.sF
  have hsO' := G.sO
  have hsg := G.sg
  have hcF := sr2lkreCnt_full (B := g.SF l₂) hSF
  have hcO := sr2lkreCnt_full (B := g.SO l₂) hSO
  have hlenE : g.sr2lkrlTripLen l₁ l₂ = if l₁ = l₂ then 0 else 2 ^ g.sigma l₁ l₂ := rfl
  have hoffc := sr2lkre_mul_lt h₁ h₂
  have hsp0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hsw : (lim.space : ℤ) + 1 ≤ lim.word := by
    have : (1 : ℤ) ≤ ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    linarith
  simp only [Sr2lkreRd] at hR
  generalize g.sr2lkrlTripOff l₁ l₂ = c at *
  generalize g.sr2lkrlTripOff l₁ (l₂ + 1) = c' at *
  generalize g.trips.length = nTr at *
  have hcle : c + g.sr2lkrlTripLen l₁ l₂ ≤ nTr := by omega
  have hnTr : nTr ≤ (1 + nb) * nTr := Nat.le_mul_of_pos_left _ (by omega)
  generalize 2 ^ g.nK = nT at *
  -- the OFF store
  have hWoff : sr2lkreWP OFF nT CT nb nTr (OFF + l₁ * nT + l₂) := Or.inl ⟨by omega, by omega⟩
  have hR1 := hR (Function.update μ (OFF + l₁ * nT + l₂) (c : ℤ)) fun a ha =>
    Function.update_of_ne (fun h => ha (by rw [h]; exact hWoff)) _ _
  have hl1 : (l₁ : ℤ) * (nT : ℤ) ≤ lim.space := by
    have : l₁ * nT ≤ lim.space := by omega
    exact_mod_cast this
  have hl1' : (0 : ℤ) ≤ (l₁ : ℤ) * (nT : ℤ) := by positivity
  have hoffZ : (OFF : ℤ) + l₁ * nT + l₂ < lim.space := by
    have : OFF + l₁ * nT + l₂ < lim.space := by omega
    exact_mod_cast this
  have hcZ : (c : ℤ) ≤ lim.space := by
    have : c ≤ lim.space := by omega
    exact_mod_cast this
  refine Ends.storeToThen (OFF + l₁ * nT + l₂) (c : ℤ) ?_
    (by simp [frame, abs_le, -abs_mul]; omega) (by light_time)
  refine Ends.iteLast (fun hq => ?_) (fun hq => ?_) (by simp) (by light_time)
  · -- equal tags
    have he : l₁ = l₂ := by simpa [frame] using hq
    subst he
    have hlen0 : g.sr2lkrlTripLen l₁ l₁ = 0 := by simp [hlenE]
    refine Ends.setTo (c : ℤ) ⟨by simp [frame]; omega, by simp, fun τ h1 h2 => by omega,
      fun a ha _ => by simp [Function.update_of_ne ha]⟩ (by simp [frame] <;> omega) (by light_time)
  -- distinct tags
  have hne : l₁ ≠ l₂ := fun h => hq (by simp [frame, h])
  have hlen : g.sr2lkrlTripLen l₁ l₂ = 2 ^ g.sigma l₁ l₂ := by simp [hlenE, hne]
  rw [hlen]
  obtain ⟨hRF, hRO, hRP, hRS⟩ := hR1
  have hF1 : l₁ * g.NF + g.NF ≤ nT * g.NF := by
    have := Nat.mul_le_mul_right g.NF (show l₁ + 1 ≤ nT by omega); rw [Nat.add_mul] at this; omega
  have hF2 : l₂ * g.NF + g.NF ≤ nT * g.NF := by
    have := Nat.mul_le_mul_right g.NF (show l₂ + 1 ≤ nT by omega); rw [Nat.add_mul] at this; omega
  have hO1 : l₁ * g.NO + g.NO ≤ nT * g.NO := by
    have := Nat.mul_le_mul_right g.NO (show l₁ + 1 ≤ nT by omega); rw [Nat.add_mul] at this; omega
  have hO2 : l₂ * g.NO + g.NO ≤ nT * g.NO := by
    have := Nat.mul_le_mul_right g.NO (show l₂ + 1 ≤ nT by omega); rw [Nat.add_mul] at this; omega
  have hcntF := sr2lkreCnt_meets hcnt (lim := lim) (d := d + 1)
    (μ := Function.update μ (OFF + l₁ * nT + l₂) (c : ℤ)) (n := g.NF) (S1 := SFT + l₁ * g.NF)
    (S2 := SFT + l₂ * g.NF) (m1 := sr2lkreM (g.SF l₁)) (m2 := sr2lkreM (g.SF l₂))
    (fun s hs => by rw [← sr2lkre_mem_B]; exact (hRF l₁ h₁ s hs).1)
    (fun s hs => by rw [← sr2lkre_mem_B]; exact (hRF l₂ h₂ s hs).1) (by omega) (by omega)
    (by have := sr2lkre_pow_le (show g.NF ≤ 2 * Wb + 2 by omega)
        have : ((g.NF : ℕ) : ℤ) < ((2 ^ g.NF : ℕ) : ℤ) := by exact_mod_cast Nat.lt_two_pow_self
        omega)
  have hlF1 : (l₁ : ℤ) * (g.NF : ℤ) ≤ lim.space := by
    have : l₁ * g.NF ≤ lim.space := by omega
    exact_mod_cast this
  have hlF2 : (l₂ : ℤ) * (g.NF : ℤ) ≤ lim.space := by
    have : l₂ * g.NF ≤ lim.space := by omega
    exact_mod_cast this
  have hlF1' : (0 : ℤ) ≤ (l₁ : ℤ) * (g.NF : ℤ) := by positivity
  have hlF2' : (0 : ℤ) ≤ (l₂ : ℤ) * (g.NF : ℤ) := by positivity
  refine Ends.callToThen hcntF (fun r1 μ1 ⟨hr1, hμ1⟩ => ?_)
    (by simp [frame, abs_le, -abs_mul]; omega) (by omega) (by light_time)
  subst hμ1 hr1
  rw [hcF] at *
  have hcntO := sr2lkreCnt_meets hcnt (lim := lim) (d := d + 1)
    (μ := Function.update μ (OFF + l₁ * nT + l₂) (c : ℤ)) (n := g.NO) (S1 := SOT + l₁ * g.NO)
    (S2 := SOT + l₂ * g.NO) (m1 := sr2lkreM (g.SO l₁)) (m2 := sr2lkreM (g.SO l₂))
    (fun s hs => by rw [← sr2lkre_mem_B]; exact (hRO l₁ h₁ s hs).1)
    (fun s hs => by rw [← sr2lkre_mem_B]; exact (hRO l₂ h₂ s hs).1) (by omega) (by omega)
    (by have := sr2lkre_pow_le (show g.NO ≤ 2 * Wb + 2 by omega)
        have : ((g.NO : ℕ) : ℤ) < ((2 ^ g.NO : ℕ) : ℤ) := by exact_mod_cast Nat.lt_two_pow_self
        omega)
  have hlO1 : (l₁ : ℤ) * (g.NO : ℤ) ≤ lim.space := by
    have : l₁ * g.NO ≤ lim.space := by omega
    exact_mod_cast this
  have hlO2 : (l₂ : ℤ) * (g.NO : ℤ) ≤ lim.space := by
    have : l₂ * g.NO ≤ lim.space := by omega
    exact_mod_cast this
  have hlO1' : (0 : ℤ) ≤ (l₁ : ℤ) * (g.NO : ℤ) := by positivity
  have hlO2' : (0 : ℤ) ≤ (l₂ : ℤ) * (g.NO : ℤ) := by positivity
  refine Ends.callToThen hcntO (fun r2 μ2 ⟨hr2, hμ2⟩ => ?_)
    (by simp [frame, abs_le, -abs_mul]; omega) (by omega) (by light_time)
  subst hμ2 hr2
  rw [hcO] at *
  have hsigE : (g.SF l₁ \ g.SF l₂).card + (g.SO l₁ \ g.SO l₂).card = g.sigma l₁ l₂ := rfl
  have hPs := hRP (g.sigma l₁ l₂) (by omega)
  have hσw := sr2lkre_pow_le (show g.sigma l₁ l₂ ≤ 2 * Wb + 2 by omega)
  have hσw' : ((g.sigma l₁ l₂ : ℕ) : ℤ) ≤ ((2 ^ g.sigma l₁ l₂ : ℕ) : ℤ) := by
    exact_mod_cast (Nat.lt_two_pow_self).le
  have hσZ : (2 : ℤ) ^ g.sigma l₁ l₂ + lim.space ≤ lim.word := by
    have := hσw; push_cast at this hw2; linarith
  have hσ0 : (0 : ℤ) ≤ (2 : ℤ) ^ g.sigma l₁ l₂ := by positivity
  have hcc : ((c' : ℕ) : ℤ) = c + (2 : ℤ) ^ g.sigma l₁ l₂ := by
    rw [hsucc, hlen]; push_cast; ring
  refine Ends.setToThen ((g.sigma l₁ l₂ : ℕ) : ℤ) ?_ (by simp [frame, abs_le]; omega)
    (by light_time)
  -- the class entries
  have hSIG := hRS l₁ h₁ l₂ h₂
  have hsr : (l₁ * nT + l₂) * nb + nb ≤ nT * nT * nb := by
    have := Nat.mul_le_mul_right nb (show l₁ * nT + l₂ + 1 ≤ nT * nT by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hcm : CT + (1 + nb) * (c + 2 ^ g.sigma l₁ l₂) ≤ CT + (1 + nb) * nTr :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  have hc0 : CT + (1 + nb) * c ≤ CT + (1 + nb) * (c + 2 ^ g.sigma l₁ l₂) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  have hpairM := sr2lkrePair_meets hpair he hc (lim := lim) (d := d + 1)
    (μ := Function.update μ (OFF + l₁ * nT + l₂) (c : ℤ)) (m := 2 ^ g.sigma l₁ l₂) (CT := CT)
    (c := c) (nb := nb) (SRC := SIGT + (l₁ * nT + l₂) * nb) (by omega) (by omega) (by omega)
    (by omega) (by push_cast at hσw hw2 ⊢; omega) (by omega)
  have hsr' : ((l₁ : ℤ) * nT + l₂) * nb ≤ lim.space := by
    have : (l₁ * nT + l₂) * nb ≤ lim.space := by omega
    exact_mod_cast this
  have hsr0 : (0 : ℤ) ≤ ((l₁ : ℤ) * nT + l₂) * nb := by positivity
  have hsrS : (SIGT : ℤ) + ((l₁ : ℤ) * nT + l₂) * nb ≤ lim.space := by
    have : SIGT + (l₁ * nT + l₂) * nb ≤ lim.space := by omega
    exact_mod_cast this
  have hPs' : Function.update μ (OFF + l₁ * nT + l₂) (c : ℤ) (POW + g.sigma l₁ l₂) =
      ((2 ^ g.sigma l₁ l₂ : ℕ) : ℤ) := hPs
  refine Ends.callToThen hpairM (fun r3 μ3 ⟨hP1, hP2⟩ => ?_)
    (by simp [frame, abs_le, -abs_mul, hPs', Limits.Addr]; omega) (by omega)
    (by light_time)
  -- reading the power again
  have hR3 := hR μ3 fun a ha => by
    rw [hP2 a ?_, Function.update_of_ne (fun h => ha (by rw [h]; exact hWoff))]
    by_contra hh
    exact ha (Or.inr ⟨by omega, by omega⟩)
  have hPs3 : μ3 (POW + g.sigma l₁ l₂) = ((2 ^ g.sigma l₁ l₂ : ℕ) : ℤ) := hR3.2.2.1 _ (by omega)
  refine Ends.setTo ((c' : ℕ) : ℤ) ⟨by simp [frame], ?_, ?_, ?_⟩
    (by simp [frame, abs_le, hPs3, Limits.Addr]; omega) (by light_time)
  · show μ3 (OFF + l₁ * nT + l₂) = c
    rw [hP2 _ (by omega)]; simp
  · intro τ hτ1 hτ2
    show sr2lkreClsOk μ3 g sigOf CT nb τ
    obtain ⟨z, rfl⟩ : ∃ z, τ = c + z := ⟨τ - c, by omega⟩
    have hz : z < 2 ^ g.sigma l₁ l₂ := by omega
    obtain ⟨e0, e1⟩ := hP1 z hz
    have ht := htrip (c + z) (by omega) (by omega)
    refine ⟨e0, fun r hr => ?_⟩
    rw [e1 r hr, ht]
    exact hSIG.2 r hr
  · intro a ha1 ha2
    show μ3 a = μ a
    have hc' : c' = c + 2 ^ g.sigma l₁ l₂ := by rw [hsucc, hlen]
    rw [hP2 a (by rw [← hc']; exact ha2), Function.update_of_ne ha1]


/-! ## 6. A row of tag pairs, and all pairs -/

theorem sr2lkre_blk {nb τ c : ℕ} (h : τ < c) : (1 + nb) * τ + nb < (1 + nb) * c := by
  have := Nat.mul_le_mul_left (1 + nb) (show τ + 1 ≤ c by omega)
  rw [Nat.mul_add, mul_one] at this; omega

theorem sr2lkre_blk_le {nb x y : ℕ} (h : x ≤ y) : (1 + nb) * x ≤ (1 + nb) * y :=
  Nat.mul_le_mul_left _ h

/-- Args `[λ₁, nT, NF, NO, SFT, SOT, OFF, POW, CT, nb, SIGT, c]`; counter `12`, accumulator `11`. -/
def sr2lkreRowBody (iStep : ℕ) : Stmt :=
  sr2lkreLoop 12 1 11 iStep [v 0, v 12, v 11, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10]

/-- Time of `sr2lkreRowBody`. -/
def sr2lkreRowT (g : Sr2lvgPar) (nb l₁ : ℕ) : ℕ :=
  ∑ l₂ ∈ Finset.range (2 ^ g.nK), (sr2lkreStepT g nb l₁ l₂ + 30) + 8

/-- The common hypotheses of the sweep. -/
structure Sr2lkreSweep (lim : Limits) (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ)
    (nb Wb SFT SOT RFT ROT SIGT POW OFF CT : ℕ) (μ : ℕ → ℤ) : Prop where
  G : Sr2lkreGeo lim g nb Wb SFT SOT RFT ROT SIGT POW
  R : ∀ μ'' : ℕ → ℤ, (∀ a, ¬ sr2lkreWP OFF (2 ^ g.nK) CT nb g.trips.length a → μ'' a = μ a) →
    Sr2lkreRd μ'' g sigOf nb Wb SFT SOT RFT ROT SIGT POW
  sO : OFF + 2 ^ g.nK * 2 ^ g.nK ≤ lim.space
  sC : CT + (1 + nb) * g.trips.length ≤ lim.space
  OC : OFF + 2 ^ g.nK * 2 ^ g.nK ≤ CT ∨ CT + (1 + nb) * g.trips.length ≤ OFF
  SC : SIGT + 2 ^ g.nK * 2 ^ g.nK * nb ≤ CT ∨ CT + (1 + nb) * g.trips.length ≤ SIGT

set_option maxHeartbeats 8000000 in
theorem sr2lkreRow_meets {lim : Limits} {P : Program} {p d iStep iCnt iPair iEnt iCopy : ℕ}
    (hp : P[p]? = some (sr2lkreRowBody iStep)) (hs : P[iStep]? = some (sr2lkreStepBody iCnt iPair))
    (hcnt : P[iCnt]? = some sr2lkreCntBody) (hpair : P[iPair]? = some (sr2lkrePairBody iEnt))
    (he : P[iEnt]? = some (sr2lkreEntBody iCopy)) (hc : P[iCopy]? = some sr2lkreCopyBody)
    {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ} {nb Wb SFT SOT RFT ROT SIGT POW OFF CT : ℕ}
    {μ : ℕ → ℤ} (H : Sr2lkreSweep lim g sigOf nb Wb SFT SOT RFT ROT SIGT POW OFF CT μ) {l₁ : ℕ}
    (h₁ : l₁ < 2 ^ g.nK) (hd : d + 3 < lim.depth) :
    Meets lim P p d [(l₁ : ℤ), ((2 ^ g.nK : ℕ) : ℤ), (g.NF : ℤ), (g.NO : ℤ), (SFT : ℤ),
        (SOT : ℤ), (OFF : ℤ), (POW : ℤ), (CT : ℤ), (nb : ℤ), (SIGT : ℤ),
        (g.sr2lkrlTripOff l₁ 0 : ℤ)] μ (sr2lkreRowT g nb l₁) fun r μ' =>
      r = (g.sr2lkrlTripOff (l₁ + 1) 0 : ℤ) ∧
      (∀ l₂ < 2 ^ g.nK, μ' (OFF + l₁ * 2 ^ g.nK + l₂) = (g.sr2lkrlTripOff l₁ l₂ : ℤ)) ∧
      (∀ τ, g.sr2lkrlTripOff l₁ 0 ≤ τ → τ < g.sr2lkrlTripOff (l₁ + 1) 0 →
        sr2lkreClsOk μ' g sigOf CT nb τ) ∧
      (∀ a, (a < OFF + l₁ * 2 ^ g.nK ∨ OFF + l₁ * 2 ^ g.nK + 2 ^ g.nK ≤ a) →
        (a < CT + (1 + nb) * g.sr2lkrlTripOff l₁ 0 ∨
          CT + (1 + nb) * g.sr2lkrlTripOff (l₁ + 1) 0 ≤ a) → μ' a = μ a) := by
  obtain ⟨G, hR, hsO, hsC, hOC, hSC⟩ := H
  have hw2 := G.w2
  have hsw : (lim.space : ℤ) + 1 ≤ lim.word := by
    have : (1 : ℤ) ≤ ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    linarith
  have hoffle : ∀ l₂ ≤ 2 ^ g.nK, g.sr2lkrlTripOff l₁ l₂ ≤ g.trips.length :=
    fun l₂ h => g.sr2lkre_off_le h₁ h
  have hmono : ∀ l₂, g.sr2lkrlTripOff l₁ 0 ≤ g.sr2lkrlTripOff l₁ l₂ :=
    fun l₂ => g.sr2lkre_off_mono2 l₁ (Nat.zero_le _)
  have hrow : l₁ * 2 ^ g.nK + 2 ^ g.nK ≤ 2 ^ g.nK * 2 ^ g.nK := by
    have := Nat.mul_le_mul_right (2 ^ g.nK) (show l₁ + 1 ≤ 2 ^ g.nK by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hnTw : ((2 ^ g.nK : ℕ) : ℤ) ≤ lim.word := by
    have : 2 ^ g.nK ≤ 2 ^ g.nK * 2 ^ g.nK := Nat.le_mul_of_pos_left _ (by positivity)
    have : ((2 ^ g.nK : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show 2 ^ g.nK ≤ lim.space by omega)
    linarith
  rw [← g.sr2lkre_off_row l₁]
  refine sr2lkreLoop_meets hp (by omega) (by omega) (by omega) (n := 2 ^ g.nK) (by simp [frame])
    (fun l₂ acc μ' => acc = (g.sr2lkrlTripOff l₁ l₂ : ℤ) ∧
      (∀ l₂' < l₂, μ' (OFF + l₁ * 2 ^ g.nK + l₂') = (g.sr2lkrlTripOff l₁ l₂' : ℤ)) ∧
      (∀ τ, g.sr2lkrlTripOff l₁ 0 ≤ τ → τ < g.sr2lkrlTripOff l₁ l₂ →
        sr2lkreClsOk μ' g sigOf CT nb τ) ∧
      (∀ a, (a < OFF + l₁ * 2 ^ g.nK ∨ OFF + l₁ * 2 ^ g.nK + l₂ ≤ a) →
        (a < CT + (1 + nb) * g.sr2lkrlTripOff l₁ 0 ∨
          CT + (1 + nb) * g.sr2lkrlTripOff l₁ l₂ ≤ a) → μ' a = μ a))
    (fun l₂ acc => [(l₁ : ℤ), (l₂ : ℤ), acc, ((2 ^ g.nK : ℕ) : ℤ), (g.NF : ℤ), (g.NO : ℤ),
      (SFT : ℤ), (SOT : ℤ), (OFF : ℤ), (POW : ℤ), (CT : ℤ), (nb : ℤ), (SIGT : ℤ)])
    (fun l₂ => sr2lkreStepT g nb l₁ l₂) ?_ ⟨by simp [frame], fun _ h => absurd h (by omega),
      fun τ h1 h2 => absurd h2 (by omega), fun _ _ _ => rfl⟩ ?_ (by omega) hnTw ?_
  · intro l₂ acc μ' _ _
    refine ⟨fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        trivial
    · simp [sr2lkreLoopL, frame]
  · rintro l₂ hl₂ acc μ' ⟨rfl, hI2, hI3, hI4⟩
    have hk : ∀ μ'' : ℕ → ℤ, (∀ a, ¬ sr2lkreWP OFF (2 ^ g.nK) CT nb g.trips.length a →
        μ'' a = μ' a) → Sr2lkreRd μ'' g sigOf nb Wb SFT SOT RFT ROT SIGT POW := by
      intro μ'' h''
      refine hR μ'' fun a ha => ?_
      rw [h'' a ha]
      refine hI4 a ?_ ?_
      · by_contra hh
        exact ha (Or.inl ⟨by omega, by omega⟩)
      · by_contra hh
        have := hoffle l₂ (by omega)
        have := sr2lkre_blk_le (nb := nb) this
        exact ha (Or.inr ⟨by omega, by omega⟩)
    refine (sr2lkreStep_meets hs hcnt hpair he hc G h₁ hl₂ hk hsO hsC hOC hSC (by omega)).mono
      le_rfl ?_
    rintro r μ'' ⟨hr, hoff, hcls, hkeep⟩
    have hle := hoffle (l₂ + 1) (by omega)
    have hsucc := g.sr2lkre_off_succ l₁ l₂
    have hm := hmono l₂
    refine ⟨hr, fun l₂' hl₂' => ?_, fun τ h1 h2 => ?_, fun a ha1 ha2 => ?_⟩
    · by_cases he : l₂' = l₂
      · subst he; exact hoff
      · rw [hkeep _ (by omega) ?_, hI2 l₂' (by omega)]
        have := sr2lkre_blk_le (nb := nb) hle
        omega
    · by_cases hτ : τ < g.sr2lkrlTripOff l₁ l₂
      · have hT1 := sr2lkre_blk (nb := nb) hτ
        have hT2 := sr2lkre_blk_le (nb := nb) (hoffle l₂ (by omega))
        refine sr2lkreClsOk_congr (hI3 τ h1 hτ) fun a ha1 ha2 => hkeep a ?_ ?_
        · omega
        · omega
      · exact hcls τ (by omega) h2
    · have h3 := sr2lkre_blk_le (nb := nb) (show g.sr2lkrlTripOff l₁ l₂ ≤
        g.sr2lkrlTripOff l₁ (l₂ + 1) by omega)
      have h4 := sr2lkre_blk_le (nb := nb) hm
      rw [hkeep a (by omega) (by omega), hI4 a (by omega) (by omega)]
  · unfold sr2lkreRowT
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    exact Nat.add_le_add_right (Finset.sum_le_sum fun i _ => by omega) _

/-- Args `[nT, NF, NO, SFT, SOT, OFF, POW, CT, nb, SIGT]`; accumulator `10`, counter `11`.
Returns `#trips`. -/
def sr2lkrePairsBody (iRow : ℕ) : Stmt :=
  sr2lkreLoop 11 0 10 iRow [v 11, v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10]

/-- Time of `sr2lkrePairsBody`. -/
def sr2lkrePairsT (g : Sr2lvgPar) (nb : ℕ) : ℕ :=
  ∑ l₁ ∈ Finset.range (2 ^ g.nK), (sr2lkreRowT g nb l₁ + 30) + 8

set_option maxHeartbeats 8000000 in
/-- **The offset table and the class entries.** -/
theorem sr2lkrePairs_meets {lim : Limits} {P : Program} {p d iRow iStep iCnt iPair iEnt iCopy : ℕ}
    (hp : P[p]? = some (sr2lkrePairsBody iRow)) (hr : P[iRow]? = some (sr2lkreRowBody iStep))
    (hs : P[iStep]? = some (sr2lkreStepBody iCnt iPair))
    (hcnt : P[iCnt]? = some sr2lkreCntBody) (hpair : P[iPair]? = some (sr2lkrePairBody iEnt))
    (he : P[iEnt]? = some (sr2lkreEntBody iCopy)) (hc : P[iCopy]? = some sr2lkreCopyBody)
    {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ} {nb Wb SFT SOT RFT ROT SIGT POW OFF CT : ℕ}
    {μ : ℕ → ℤ} (H : Sr2lkreSweep lim g sigOf nb Wb SFT SOT RFT ROT SIGT POW OFF CT μ)
    (hd : d + 4 < lim.depth) :
    Meets lim P p d [((2 ^ g.nK : ℕ) : ℤ), (g.NF : ℤ), (g.NO : ℤ), (SFT : ℤ), (SOT : ℤ),
        (OFF : ℤ), (POW : ℤ), (CT : ℤ), (nb : ℤ), (SIGT : ℤ)] μ (sr2lkrePairsT g nb)
      fun r μ' => r = (g.trips.length : ℤ) ∧
      (∀ l₁ < 2 ^ g.nK, ∀ l₂ < 2 ^ g.nK,
        μ' (OFF + l₁ * 2 ^ g.nK + l₂) = (g.sr2lkrlTripOff l₁ l₂ : ℤ)) ∧
      (∀ τ < g.trips.length, sr2lkreClsOk μ' g sigOf CT nb τ) ∧
      (∀ a, (a < OFF ∨ OFF + 2 ^ g.nK * 2 ^ g.nK ≤ a) →
        (a < CT ∨ CT + (1 + nb) * g.trips.length ≤ a) → μ' a = μ a) := by
  have G := H.G
  have hsO := H.sO
  have hsC := H.sC
  have hOC := H.OC
  have hw2 := G.w2
  have hsw : (lim.space : ℤ) + 1 ≤ lim.word := by
    have : (1 : ℤ) ≤ ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    linarith
  have hnTw : ((2 ^ g.nK : ℕ) : ℤ) ≤ lim.word := by
    have : 2 ^ g.nK ≤ 2 ^ g.nK * 2 ^ g.nK := Nat.le_mul_of_pos_left _ (by positivity)
    have : ((2 ^ g.nK : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show 2 ^ g.nK ≤ lim.space by omega)
    linarith
  have hoff0 : ∀ l₁, l₁ ≤ 2 ^ g.nK → g.sr2lkrlTripOff l₁ 0 ≤ g.trips.length := fun l₁ h => by
    rw [← g.sr2lkre_off_len]; exact g.sr2lkre_off_mono1 h
  have hz : g.sr2lkrlTripOff 0 0 = 0 := by simp [Sr2lvgPar.sr2lkrlTripOff]
  rw [← g.sr2lkre_off_len]
  refine sr2lkreLoop_meets hp (by omega) (by omega) (by omega) (n := 2 ^ g.nK) (by simp [frame])
    (fun l₁ acc μ' => acc = (g.sr2lkrlTripOff l₁ 0 : ℤ) ∧
      (∀ l₁' < l₁, ∀ l₂ < 2 ^ g.nK,
        μ' (OFF + l₁' * 2 ^ g.nK + l₂) = (g.sr2lkrlTripOff l₁' l₂ : ℤ)) ∧
      (∀ τ < g.sr2lkrlTripOff l₁ 0, sr2lkreClsOk μ' g sigOf CT nb τ) ∧
      (∀ a, (a < OFF ∨ OFF + l₁ * 2 ^ g.nK ≤ a) →
        (a < CT ∨ CT + (1 + nb) * g.sr2lkrlTripOff l₁ 0 ≤ a) → μ' a = μ a))
    (fun l₁ acc => [(l₁ : ℤ), ((2 ^ g.nK : ℕ) : ℤ), (g.NF : ℤ), (g.NO : ℤ), (SFT : ℤ),
      (SOT : ℤ), (OFF : ℤ), (POW : ℤ), (CT : ℤ), (nb : ℤ), (SIGT : ℤ), acc])
    (fun l₁ => sr2lkreRowT g nb l₁) ?_ ⟨by simp [frame, hz], fun _ h => absurd h (by omega),
      fun τ h => absurd h (by omega), fun _ _ _ => rfl⟩ ?_ (by omega) hnTw ?_
  · intro l₁ acc μ' _ _
    refine ⟨fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        trivial
    · simp [sr2lkreLoopL, frame]
  · rintro l₁ hl₁ acc μ' ⟨rfl, hI2, hI3, hI4⟩
    have hrow : l₁ * 2 ^ g.nK + 2 ^ g.nK ≤ 2 ^ g.nK * 2 ^ g.nK := by
      have := Nat.mul_le_mul_right (2 ^ g.nK) (show l₁ + 1 ≤ 2 ^ g.nK by omega)
      rw [Nat.add_mul, one_mul] at this; omega
    have hH : Sr2lkreSweep lim g sigOf nb Wb SFT SOT RFT ROT SIGT POW OFF CT μ' := by
      refine ⟨G, fun μ'' h'' => H.R μ'' fun a ha => ?_, hsO, hsC, hOC, H.SC⟩
      rw [h'' a ha]
      refine hI4 a ?_ ?_
      · by_contra hh
        exact ha (Or.inl ⟨by omega, by omega⟩)
      · by_contra hh
        have := sr2lkre_blk_le (nb := nb) (hoff0 l₁ hl₁.le)
        exact ha (Or.inr ⟨by omega, by omega⟩)
    refine (sr2lkreRow_meets hr hs hcnt hpair he hc hH hl₁ (by omega)).mono le_rfl ?_
    rintro r μ'' ⟨hr', hoff, hcls, hkeep⟩
    have hle := hoff0 (l₁ + 1) (by omega)
    have hm : g.sr2lkrlTripOff l₁ 0 ≤ g.sr2lkrlTripOff (l₁ + 1) 0 := g.sr2lkre_off_mono1 (by omega)
    have h3 := sr2lkre_blk_le (nb := nb) hm
    have h4 := sr2lkre_blk_le (nb := nb) hle
    refine ⟨hr', fun l₁' hl₁' l₂ hl₂ => ?_, fun τ hτ => ?_, fun a ha1 ha2 => ?_⟩
    · by_cases he : l₁' = l₁
      · subst he; exact hoff l₂ hl₂
      · have hlt : l₁' * 2 ^ g.nK + l₂ < l₁ * 2 ^ g.nK := by
          have := Nat.mul_le_mul_right (2 ^ g.nK) (show l₁' + 1 ≤ l₁ by omega)
          rw [Nat.add_mul, one_mul] at this; omega
        rw [hkeep _ (by omega) (by omega), hI2 l₁' (by omega) l₂ hl₂]
    · by_cases hτ' : τ < g.sr2lkrlTripOff l₁ 0
      · have hT1 := sr2lkre_blk (nb := nb) hτ'
        have hT2 := sr2lkre_blk_le (nb := nb) (hoff0 l₁ hl₁.le)
        refine sr2lkreClsOk_congr (hI3 τ hτ') fun a ha1 ha2 => hkeep a ?_ ?_
        · omega
        · omega
      · exact hcls τ (by omega) hτ
    · have h5 : OFF + l₁ * 2 ^ g.nK ≤ OFF + (l₁ + 1) * 2 ^ g.nK := by
        rw [Nat.add_mul, one_mul]; omega
      have h6 : (l₁ + 1) * 2 ^ g.nK = l₁ * 2 ^ g.nK + 2 ^ g.nK := by rw [Nat.add_mul, one_mul]
      rw [hkeep a (by omega) (by omega), hI4 a (by omega) (by omega)]
  · unfold sr2lkrePairsT
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    exact Nat.add_le_add_right (Finset.sum_le_sum fun i _ => by omega) _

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
# Dense visible kind RAM: the frame tables at one point (`ModSr2LayVisKindDenseRamFp`)

Prefix `sr2lvkdfp`. For a point `(v, a)` of the dense frame `sr2lvgFrame g ent t π`,
`sr2lvkdfpBody` computes `binN v a`, `rowN v a` and the class `v·nP + a` and stores them at
`BINT/ROWT/PCLT + v·nP + a` (`sr2lvkdfp_meets`). It reads the geometry tables in the layout of the
edge writer (`Sr2lkreGeo`, `Sr2lkreRd`), plus an identity table `ID[s] = s`. The bits of `a` and
`v` go to scratch (`AB`, `AB + Wb`), the slot passes (`sr2lkrePassBody` with `R2 = ID`) to
`AB + 2Wb`:
`binN v a = enc_NF (fw (tag a) v a) + 2^NF·(a / 2^{nK+FF+FO})` and
`rowN v a = enc_NO (ow (tag a) v a) + 2^NO·(v / 2^{MF+MO})`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Math -/

/-- A positional pass: with `S1 = S2` and `R2 = id`, the two sums add up to the encoding. -/
theorem sr2lvkdfp_enc (m f : ℕ → Bool) (n : ℕ) :
    sr2lkreSIn m f id n + sr2lkreSOut m f id n = sr2lvgEnc n f := by
  unfold sr2lkreSIn sr2lkreSOut
  rw [← sum_add_distrib, sr2lkrl_enc_sum]
  refine sum_congr rfl fun s _ => ?_
  cases m s <;> cases f s <;> simp

theorem sr2lvkdfp_div_mod {x K W : ℕ} (hx : x < 2 ^ W) : x / 2 ^ K % 2 ^ (W - K) = x / 2 ^ K := by
  refine Nat.mod_eq_of_lt ?_
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  calc x < 2 ^ W := hx
    _ ≤ 2 ^ (W - K + K) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem sr2lvkdfp_bin (g : Sr2lvgPar) (v a : ℕ) :
    g.binN v a = (sr2lkreSIn (sr2lkreM (g.SF (g.tag a))) (g.sr2lkreFF (g.tag a) v a) id g.NF +
      sr2lkreSOut (sr2lkreM (g.SF (g.tag a))) (g.sr2lkreFF (g.tag a) v a) id g.NF) +
      2 ^ g.NF * (a / 2 ^ (g.nK + g.FF + g.FO)) := by
  rw [sr2lvkdfp_enc, g.sr2lkre_FF_eq]; rfl

theorem sr2lvkdfp_row (g : Sr2lvgPar) (v a : ℕ) :
    g.rowN v a = (sr2lkreSIn (sr2lkreM (g.SO (g.tag a))) (g.sr2lkreFO (g.tag a) v a) id g.NO +
      sr2lkreSOut (sr2lkreM (g.SO (g.tag a))) (g.sr2lkreFO (g.tag a) v a) id g.NO) +
      2 ^ g.NO * (v / 2 ^ (g.MF + g.MO)) := by
  rw [sr2lvkdfp_enc, g.sr2lkre_FO_eq]; rfl

theorem sr2lvkdfp_R_cast (S : Finset ℕ) (n s : ℕ) :
    ((sr2lkreR S n s : ℕ) : ℤ) = sr2lkrlRk S n s := by
  unfold sr2lkreR sr2lkrlRk; split_ifs <;> simp

theorem sr2lvkdfp_R_lt {S : Finset ℕ} {n s : ℕ} (hS : S ⊆ Finset.range n) (hs : s < n) :
    sr2lkreR S n s < n := by
  by_cases h : s ∈ S
  · rw [sr2lkreR_of_mem h]
    exact (sr2lvg_rank_lt h).trans_le ((Finset.card_le_card hS).trans (by simp))
  · rw [sr2lkreR_of_not h]
    have hm : s ∈ Finset.range n \ S := Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hs, h⟩
    exact (sr2lvg_rank_lt hm).trans_le ((Finset.card_le_card Finset.sdiff_subset).trans (by simp))

/-! ## 2. The pass inputs -/

/-- What the point procedure reads (besides its own scratch): the geometry tables and `ID`. -/
def Sr2lvkdfpRd (μ : ℕ → ℤ) (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ)
    (nb Wb SFT SOT RFT ROT SIGT POW ID : ℕ) : Prop :=
  Sr2lkreRd μ g sigOf nb Wb SFT SOT RFT ROT SIGT POW ∧ ∀ s < Wb, μ (ID + s) = (s : ℤ)

theorem sr2lvkdfp_passF {lim : Limits} {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ}
    {nb Wb SFT SOT RFT ROT SIGT POW ID AB l v a : ℕ} {μ : ℕ → ℤ}
    (G : Sr2lkreGeo lim g nb Wb SFT SOT RFT ROT SIGT POW)
    (H : Sr2lvkdfpRd μ g sigOf nb Wb SFT SOT RFT ROT SIGT POW ID)
    (hA : ∀ b < Wb, μ (AB + b) = sr2lkreB (a.testBit b))
    (hV : ∀ b < Wb, μ (AB + Wb + b) = sr2lkreB (v.testBit b))
    (hl : l < 2 ^ g.nK) (hsp : AB + 2 * Wb + 4 ≤ lim.space) (hID : ID + Wb ≤ lim.space) :
    Sr2lkrePassIn lim μ g.NF (SFT + l * g.NF) (SFT + l * g.NF) (RFT + l * g.NF) ID AB (AB + Wb)
      g.nK 0 POW (AB + 2 * Wb) Wb (sr2lkreM (g.SF l)) (sr2lkreM (g.SF l))
      (g.sr2lkreFaF l a) (g.sr2lkreFvF l v) (sr2lkreR (g.SF l) g.NF) id := by
  obtain ⟨⟨hRF, -, hRP, -⟩, hI⟩ := H
  have hok := G.ok
  have hwb := G.wb
  have hsF := G.sF
  have hrF := G.rF
  have hpw := G.pw
  have hS1 := (hok l).1
  have hF1 : l * g.NF + g.NF ≤ 2 ^ g.nK * g.NF := by
    have := Nat.mul_le_mul_right g.NF (show l + 1 ≤ 2 ^ g.nK by omega)
    rw [Nat.add_mul] at this; omega
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_,
    fun s hs => ?_, fun b hb => hRP b (by omega), fun s hs => ?_, by omega, by omega, by omega,
    by omega, by omega, fun s hs => ?_, fun s hs => ?_, by omega, by omega, ?_⟩
  · rw [← sr2lkre_mem_B]; exact (hRF l hl s hs).1
  · rw [← sr2lkre_mem_B]; exact (hRF l hl s hs).1
  · rw [sr2lvkdfp_R_cast]; exact (hRF l hl s hs).2
  · exact hI s (by omega)
  · have := sr2lvkdfp_R_lt hS1 hs
    rw [Nat.add_assoc]; exact hA (g.nK + sr2lkreR (g.SF l) g.NF s) (by omega)
  · have := sr2lvkdfp_R_lt hS1 hs
    rw [Nat.add_zero, Sr2lvgPar.sr2lkreFvF, Nat.zero_add]
    exact hV (sr2lkreR (g.SF l) g.NF s) (by omega)
  · simp only [id]; omega
  · have := sr2lvkdfp_R_lt hS1 hs; omega
  · have := sr2lvkdfp_R_lt hS1 hs; omega
  · have h1 : (g.NF + 1) * 2 ^ Wb ≤ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : (((g.NF + 1) * 2 ^ Wb : ℕ) : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
      exact_mod_cast h1
    have := G.word
    linarith

theorem sr2lvkdfp_passO {lim : Limits} {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ}
    {nb Wb SFT SOT RFT ROT SIGT POW ID AB l v a : ℕ} {μ : ℕ → ℤ}
    (G : Sr2lkreGeo lim g nb Wb SFT SOT RFT ROT SIGT POW)
    (H : Sr2lvkdfpRd μ g sigOf nb Wb SFT SOT RFT ROT SIGT POW ID)
    (hA : ∀ b < Wb, μ (AB + b) = sr2lkreB (a.testBit b))
    (hV : ∀ b < Wb, μ (AB + Wb + b) = sr2lkreB (v.testBit b))
    (hl : l < 2 ^ g.nK) (hsp : AB + 2 * Wb + 4 ≤ lim.space) (hID : ID + Wb ≤ lim.space) :
    Sr2lkrePassIn lim μ g.NO (SOT + l * g.NO) (SOT + l * g.NO) (ROT + l * g.NO) ID AB (AB + Wb)
      (g.nK + g.FF) g.MF POW (AB + 2 * Wb) Wb (sr2lkreM (g.SO l)) (sr2lkreM (g.SO l))
      (g.sr2lkreFaO l a) (g.sr2lkreFvO l v) (sr2lkreR (g.SO l) g.NO) id := by
  obtain ⟨⟨-, hRO, hRP, -⟩, hI⟩ := H
  have hok := G.ok
  have hwb := G.wb
  have hsO := G.sO
  have hrO := G.rO
  have hpw := G.pw
  obtain ⟨hSF1, hcF1, hS1, -⟩ := hok l
  have hFF : g.FF ≤ g.NF := by
    rw [← hcF1]; exact (Finset.card_le_card hSF1).trans (by simp)
  have hMF : g.MF ≤ g.NF := Nat.sub_le _ _
  have hF1 : l * g.NO + g.NO ≤ 2 ^ g.nK * g.NO := by
    have := Nat.mul_le_mul_right g.NO (show l + 1 ≤ 2 ^ g.nK by omega)
    rw [Nat.add_mul] at this; omega
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_,
    fun s hs => ?_, fun b hb => hRP b (by omega), fun s hs => ?_, by omega, by omega, by omega,
    by omega, by omega, fun s hs => ?_, fun s hs => ?_, by omega, by omega, ?_⟩
  · rw [← sr2lkre_mem_B]; exact (hRO l hl s hs).1
  · rw [← sr2lkre_mem_B]; exact (hRO l hl s hs).1
  · rw [sr2lvkdfp_R_cast]; exact (hRO l hl s hs).2
  · exact hI s (by omega)
  · have := sr2lvkdfp_R_lt hS1 hs
    rw [Nat.add_assoc]; exact hA (g.nK + g.FF + sr2lkreR (g.SO l) g.NO s) (by omega)
  · have := sr2lvkdfp_R_lt hS1 hs
    rw [Nat.add_assoc]; exact hV (g.MF + sr2lkreR (g.SO l) g.NO s) (by omega)
  · simp only [id]; omega
  · have := sr2lvkdfp_R_lt hS1 hs; omega
  · have := sr2lvkdfp_R_lt hS1 hs; omega
  · have h1 : (g.NO + 1) * 2 ^ Wb ≤ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : (((g.NO + 1) * 2 ^ Wb : ℕ) : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
      exact_mod_cast h1
    have := G.word
    linarith

/-! ## 3. The point procedure -/

/-- Args `[v, a, nP, nK, NF, FF, NO, FO, MF, MO, SFT, SOT, RFT, ROT, POW, ID, Wb, AB, BINT, ROWT,
PCLT]`; locals `21 tag, 22 junk, 23 unS, 24 unT, 25 v·nP + a`. Scratch `[AB, AB + 2Wb + 4)`. -/
def sr2lvkdfpBody (iBits iLow iPass : ℕ) : Stmt :=
  .call iBits [v 1, v 16, v 14, v 17] 22 ;;
  .call iBits [v 0, v 16, v 14, v 17 +' v 16] 22 ;;
  .call iLow [v 17, v 3, v 14] 21 ;;
  .call iLow [v 17 +' v 3 +' v 5 +' v 7, v 16 -' (v 3 +' v 5 +' v 7), v 14] 23 ;;
  .call iLow [v 17 +' v 16 +' v 8 +' v 9, v 16 -' (v 8 +' v 9), v 14] 24 ;;
  .call iPass [v 4, v 10 +' v 21 *' v 4, v 10 +' v 21 *' v 4, v 12 +' v 21 *' v 4, v 15, v 17,
    v 17 +' v 16, v 3, k 0, v 14, v 17 +' k 2 *' v 16] 22 ;;
  .set 25 (v 0 *' v 2 +' v 1) ;;
  .store (v 18 +' v 25) (M (v 17 +' k 2 *' v 16) +' M (v 17 +' k 2 *' v 16 +' k 1) +'
    M (v 14 +' v 4) *' v 23) ;;
  .call iPass [v 6, v 11 +' v 21 *' v 6, v 11 +' v 21 *' v 6, v 13 +' v 21 *' v 6, v 15, v 17,
    v 17 +' v 16, v 3 +' v 5, v 8, v 14, v 17 +' k 2 *' v 16] 22 ;;
  .store (v 19 +' v 25) (M (v 17 +' k 2 *' v 16) +' M (v 17 +' k 2 *' v 16 +' k 1) +'
    M (v 14 +' v 6) *' v 24) ;;
  .store (v 20 +' v 25) (v 25) ;;
  .set 0 (k 0)

/-- Time of the point procedure. -/
def sr2lvkdfpT (Wb : ℕ) : ℕ := 450 * Wb + 1000

/-- The cells the point procedure keeps. -/
def Sr2lvkdfpOut (AB Wb BI RI PI x : ℕ) : Prop :=
  (x < AB ∨ AB + 2 * Wb + 4 ≤ x) ∧ x ≠ BI ∧ x ≠ RI ∧ x ≠ PI

theorem sr2lvkdfp_FF_le {g : Sr2lvgPar} (hok : g.OK) : g.FF ≤ g.NF ∧ g.FO ≤ g.NO := by
  obtain ⟨hS, hc, hS', hc'⟩ := hok 0
  exact ⟨by rw [← hc]; exact (Finset.card_le_card hS).trans (by simp),
    by rw [← hc']; exact (Finset.card_le_card hS').trans (by simp)⟩

theorem sr2lvkdfp_ld {μ : ℕ → ℤ} {a : ℤ} {b : ℕ} (h : a = (b : ℤ)) {z : ℤ} (hz : μ b = z) :
    μ a.toNat = z := by
  subst h; simpa using hz

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **The frame tables at one point.** -/
theorem sr2lvkdfp_meets {lim : Limits} {P : Program} {p d iBits iLow iPass : ℕ}
    (hp : P[p]? = some (sr2lvkdfpBody iBits iLow iPass))
    (hb : P[iBits]? = some sr2lkreBitsBody) (hl : P[iLow]? = some sr2lkreLowBody)
    (hps : P[iPass]? = some sr2lkrePassBody) (hd : d + 1 < lim.depth)
    {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ} {nb Wb SFT SOT RFT ROT SIGT POW ID : ℕ}
    (G : Sr2lkreGeo lim g nb Wb SFT SOT RFT ROT SIGT POW)
    {v a nP AB BINT ROWT PCLT : ℕ} {μ : ℕ → ℤ}
    (hR : ∀ μ'' : ℕ → ℤ, (∀ x, Sr2lvkdfpOut AB Wb (BINT + (v * nP + a)) (ROWT + (v * nP + a))
        (PCLT + (v * nP + a)) x → μ'' x = μ x) →
      Sr2lvkdfpRd μ'' g sigOf nb Wb SFT SOT RFT ROT SIGT POW ID)
    (hv : v < 2 ^ Wb) (ha : a < 2 ^ Wb)
    (hPW : POW + (2 * Wb + 3) ≤ AB ∨ AB + 2 * Wb + 4 ≤ POW)
    (hsp : AB + 2 * Wb + 4 ≤ lim.space) (hID : ID + Wb ≤ lim.space)
    (hBo : BINT + (v * nP + a) < AB ∨ AB + 2 * Wb + 4 ≤ BINT + (v * nP + a))
    (hRo : ROWT + (v * nP + a) < AB ∨ AB + 2 * Wb + 4 ≤ ROWT + (v * nP + a))
    (hPo : PCLT + (v * nP + a) < AB ∨ AB + 2 * Wb + 4 ≤ PCLT + (v * nP + a))
    (hBR : BINT + (v * nP + a) ≠ ROWT + (v * nP + a))
    (hBP : BINT + (v * nP + a) ≠ PCLT + (v * nP + a))
    (hRP : ROWT + (v * nP + a) ≠ PCLT + (v * nP + a))
    (hBs : BINT + (v * nP + a) < lim.space) (hRs : ROWT + (v * nP + a) < lim.space)
    (hPs : PCLT + (v * nP + a) < lim.space) :
    Meets lim P p d [(v : ℤ), (a : ℤ), (nP : ℤ), (g.nK : ℤ), (g.NF : ℤ), (g.FF : ℤ), (g.NO : ℤ),
        (g.FO : ℤ), (g.MF : ℤ), (g.MO : ℤ), (SFT : ℤ), (SOT : ℤ), (RFT : ℤ), (ROT : ℤ),
        (POW : ℤ), (ID : ℤ), (Wb : ℤ), (AB : ℤ), (BINT : ℤ), (ROWT : ℤ), (PCLT : ℤ)] μ
      (sr2lvkdfpT Wb) fun res μ' =>
      res = 0 ∧ μ' (BINT + (v * nP + a)) = (g.binN v a : ℤ) ∧
        μ' (ROWT + (v * nP + a)) = (g.rowN v a : ℤ) ∧
        μ' (PCLT + (v * nP + a)) = ((v * nP + a : ℕ) : ℤ) ∧
        ∀ x, Sr2lvkdfpOut AB Wb (BINT + (v * nP + a)) (ROWT + (v * nP + a))
          (PCLT + (v * nP + a)) x → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2lvkdfpBody sr2lvkdfpT
  have hsp0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hw2 := G.w2
  have hok := G.ok
  have hwb := G.wb
  have hpw := G.pw
  have hsw : (lim.space : ℤ) + 1 ≤ lim.word := by
    have : (1 : ℤ) ≤ ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    linarith
  obtain ⟨hFF, hFO⟩ := sr2lvkdfp_FF_le hok
  have hMF : g.MF ≤ g.NF := Nat.sub_le _ _
  have hMO : g.MO ≤ g.NO := Nat.sub_le _ _
  have hWw : ∀ K ≤ Wb, ((2 ^ K : ℕ) : ℤ) + lim.space ≤ lim.word := fun K hK => by
    have : ((2 ^ K : ℕ) : ℤ) ≤ ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) := sr2lkre_pow_le (by omega)
    linarith
  set I := v * nP + a with hI
  have hOutS : ∀ x, (x < AB ∨ AB + 2 * Wb + 4 ≤ x) → x ≠ BINT + I → x ≠ ROWT + I →
      x ≠ PCLT + I → Sr2lvkdfpOut AB Wb (BINT + I) (ROWT + I) (PCLT + I) x :=
    fun x h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩
  have H0 := hR μ fun _ _ => rfl
  have hpowW : ∀ b < Wb, μ (POW + b) = ((2 ^ b : ℕ) : ℤ) := fun b hb => H0.1.2.2.1 b (by omega)
  -- bits of a, v
  refine Ends.callToThen (sr2lkreBits_meets (x := a) (OUT := AB) hb ha hpowW
    (by omega) (by omega) (by omega) (hWw Wb le_rfl)) (fun r1 μ1 ⟨_, a1, k1⟩ => ?_)
    (by simp [frame, abs_le] <;> omega) (by omega) (by light_time [sr2lkreBitsT, sr2lkreLowT, sr2lkrePassT])
  have H1 := hR μ1 fun x hx => k1 x (by rcases hx with ⟨h | h, -⟩ <;> omega)
  have hpow1 : ∀ b < Wb, μ1 (POW + b) = ((2 ^ b : ℕ) : ℤ) := fun b hb => H1.1.2.2.1 b (by omega)
  refine Ends.callToThen (sr2lkreBits_meets (x := v) (OUT := AB + Wb) hb hv hpow1
    (by omega) (by omega) (by omega) (hWw Wb le_rfl)) (fun r2 μ2 ⟨_, a2, k2⟩ => ?_)
    (by simp [frame, abs_le] <;> omega) (by omega) (by light_time [sr2lkreBitsT, sr2lkreLowT, sr2lkrePassT])
  have hk2 : ∀ x, (x < AB ∨ AB + 2 * Wb ≤ x) → μ2 x = μ x := fun x hx => by
    rw [k2 x (by omega), k1 x (by omega)]
  have a1' : ∀ b < Wb, μ2 (AB + b) = sr2lkreB (a.testBit b) := fun b hb => by
    rw [k2 _ (by omega)]; exact a1 b hb
  have H2 := hR μ2 fun x hx => hk2 x (by rcases hx with ⟨h | h, -⟩ <;> omega)
  have hpow2 : ∀ b < Wb, μ2 (POW + b) = ((2 ^ b : ℕ) : ℤ) := fun b hb => H2.1.2.2.1 b (by omega)
  -- tag, unS, unT
  refine Ends.callToThen (sr2lkreLow_meets (x := a) (K := g.nK) hl
    (fun b hb => a1' b (by omega)) (fun b hb => hpow2 b (by omega)) (by omega) (by omega)
    (hWw _ (by omega))) (fun r3 μ3 ⟨hr3, e3⟩ => ?_) (by simp [frame, abs_le] <;> omega) (by omega) (by light_time [sr2lkreBitsT, sr2lkreLowT, sr2lkrePassT])
  subst μ3
  have hL4 := sr2lkreLow_meets (d := d + 1) (x := a / 2 ^ (g.nK + g.FF + g.FO))
    (B := AB + (g.nK + g.FF + g.FO)) (K := Wb - (g.nK + g.FF + g.FO)) (POW := POW) (μ := μ2) hl
    (fun b hb => by
      rw [Nat.testBit_div_two_pow, Nat.add_assoc, Nat.add_comm b]
      exact a1' _ (by omega)) (fun b hb => hpow2 b (by omega)) (by omega) (by omega)
    (hWw _ (by omega))
  rw [sr2lvkdfp_div_mod ha] at hL4
  refine Ends.callToThen hL4 (fun r4 μ4 ⟨hr4, e4⟩ => ?_)
    (by simp [frame, abs_le] <;> omega) (by omega) (by light_time [sr2lkreBitsT, sr2lkreLowT, sr2lkrePassT])
  subst μ4
  have hL5 := sr2lkreLow_meets (d := d + 1) (x := v / 2 ^ (g.MF + g.MO))
    (B := AB + Wb + (g.MF + g.MO)) (K := Wb - (g.MF + g.MO)) (POW := POW) (μ := μ2) hl
    (fun b hb => by
      rw [Nat.testBit_div_two_pow, Nat.add_assoc, Nat.add_comm b]
      exact a2 _ (by omega)) (fun b hb => hpow2 b (by omega)) (by omega) (by omega)
    (hWw _ (by omega))
  rw [sr2lvkdfp_div_mod hv] at hL5
  refine Ends.callToThen hL5 (fun r5 μ5 ⟨hr5, e5⟩ => ?_)
    (by simp [frame, abs_le] <;> omega) (by omega) (by light_time [sr2lkreBitsT, sr2lkreLowT, sr2lkrePassT])
  subst μ5
  have hr3' : r3 = ((g.tag a : ℕ) : ℤ) := hr3
  subst hr3' hr4 hr5
  have hlt : g.tag a < 2 ^ g.nK := g.tag_lt a
  have hrowF : g.tag a * g.NF + g.NF ≤ 2 ^ g.nK * g.NF := by
    have := Nat.mul_le_mul_right g.NF (show g.tag a + 1 ≤ 2 ^ g.nK by omega)
    rw [Nat.add_mul] at this; omega
  have hrowO : g.tag a * g.NO + g.NO ≤ 2 ^ g.nK * g.NO := by
    have := Nat.mul_le_mul_right g.NO (show g.tag a + 1 ≤ 2 ^ g.nK by omega)
    rw [Nat.add_mul] at this; omega
  have hsF := G.sF
  have hrF := G.rF
  have hsO := G.sO
  have hrO := G.rO
  have hTF0 : (0 : ℤ) ≤ (g.tag a : ℤ) * g.NF := by positivity
  have hTO0 : (0 : ℤ) ≤ (g.tag a : ℤ) * g.NO := by positivity
  have hTFs : (SFT : ℤ) + (g.tag a : ℤ) * g.NF + g.NF ≤ lim.space := by
    have : SFT + g.tag a * g.NF + g.NF ≤ lim.space := by omega
    exact_mod_cast this
  have hTFr : (RFT : ℤ) + (g.tag a : ℤ) * g.NF + g.NF ≤ lim.space := by
    have : RFT + g.tag a * g.NF + g.NF ≤ lim.space := by omega
    exact_mod_cast this
  have hTOs : (SOT : ℤ) + (g.tag a : ℤ) * g.NO + g.NO ≤ lim.space := by
    have : SOT + g.tag a * g.NO + g.NO ≤ lim.space := by omega
    exact_mod_cast this
  have hTOr : (ROT : ℤ) + (g.tag a : ℤ) * g.NO + g.NO ≤ lim.space := by
    have : ROT + g.tag a * g.NO + g.NO ≤ lim.space := by omega
    exact_mod_cast this
  -- the fixed pass
  refine Ends.callToThen (sr2lkrePass_meets (d := d + 1) hps
    (sr2lvkdfp_passF (l := g.tag a) G H2 a1' a2 hlt hsp hID))
    (fun r6 μ6 ⟨_, f0, f1, _, _, k6⟩ => ?_)
    (by simp [frame, abs_le] <;> omega) (by omega) (by light_time [sr2lkreBitsT, sr2lkreLowT, sr2lkrePassT])
  -- values
  have hbinE := sr2lvkdfp_bin g v a
  have hrowE := sr2lvkdfp_row g v a
  have hencF : sr2lkreSIn (sr2lkreM (g.SF (g.tag a))) (g.sr2lkreFF (g.tag a) v a) id g.NF +
      sr2lkreSOut (sr2lkreM (g.SF (g.tag a))) (g.sr2lkreFF (g.tag a) v a) id g.NF < 2 ^ g.NF := by
    rw [sr2lvkdfp_enc]; exact sr2lvg_enc_lt _ _
  have hencO : sr2lkreSIn (sr2lkreM (g.SO (g.tag a))) (g.sr2lkreFO (g.tag a) v a) id g.NO +
      sr2lkreSOut (sr2lkreM (g.SO (g.tag a))) (g.sr2lkreFO (g.tag a) v a) id g.NO < 2 ^ g.NO := by
    rw [sr2lvkdfp_enc]; exact sr2lvg_enc_lt _ _
  have huS : a / 2 ^ (g.nK + g.FF + g.FO) ≤ a := Nat.div_le_self _ _
  have huT : v / 2 ^ (g.MF + g.MO) ≤ v := Nat.div_le_self _ _
  have hpNF : 2 ^ g.NF ≤ 2 ^ Wb := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpNO : 2 ^ g.NO ≤ 2 ^ Wb := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbinB : g.binN v a < 2 ^ (2 * Wb + 2) := by
    have h1 : g.binN v a < 2 ^ g.NF * (a / 2 ^ (g.nK + g.FF + g.FO) + 1) := by
      rw [hbinE, Nat.mul_add, Nat.mul_one]
      generalize 2 ^ g.NF * (a / 2 ^ (g.nK + g.FF + g.FO)) = Q at *; omega
    have h2 : 2 ^ g.NF * (a / 2 ^ (g.nK + g.FF + g.FO) + 1) ≤ 2 ^ Wb * 2 ^ Wb :=
      Nat.mul_le_mul hpNF (by omega)
    have h3 : 2 ^ Wb * 2 ^ Wb ≤ 2 ^ (2 * Wb + 2) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hrowB : g.rowN v a < 2 ^ (2 * Wb + 2) := by
    have h1 : g.rowN v a < 2 ^ g.NO * (v / 2 ^ (g.MF + g.MO) + 1) := by
      rw [hrowE, Nat.mul_add, Nat.mul_one]
      generalize 2 ^ g.NO * (v / 2 ^ (g.MF + g.MO)) = Q at *; omega
    have h2 : 2 ^ g.NO * (v / 2 ^ (g.MF + g.MO) + 1) ≤ 2 ^ Wb * 2 ^ Wb :=
      Nat.mul_le_mul hpNO (by omega)
    have h3 : 2 ^ Wb * 2 ^ Wb ≤ 2 ^ (2 * Wb + 2) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hbinZ : ((g.binN v a : ℕ) : ℤ) = ((sr2lkreSIn (sr2lkreM (g.SF (g.tag a)))
      (g.sr2lkreFF (g.tag a) v a) id g.NF : ℕ) : ℤ) + ((sr2lkreSOut (sr2lkreM (g.SF (g.tag a)))
      (g.sr2lkreFF (g.tag a) v a) id g.NF : ℕ) : ℤ) +
      ((2 ^ g.NF : ℕ) : ℤ) * ((a / 2 ^ (g.nK + g.FF + g.FO) : ℕ) : ℤ) := by
    rw [hbinE]; push_cast; ring
  have hrowZ : ((g.rowN v a : ℕ) : ℤ) = ((sr2lkreSIn (sr2lkreM (g.SO (g.tag a)))
      (g.sr2lkreFO (g.tag a) v a) id g.NO : ℕ) : ℤ) + ((sr2lkreSOut (sr2lkreM (g.SO (g.tag a)))
      (g.sr2lkreFO (g.tag a) v a) id g.NO : ℕ) : ℤ) +
      ((2 ^ g.NO : ℕ) : ℤ) * ((v / 2 ^ (g.MF + g.MO) : ℕ) : ℤ) := by
    rw [hrowE]; push_cast; ring
  have hbinBZ : ((g.binN v a : ℕ) : ℤ) + 1 ≤ lim.word := by
    have : ((g.binN v a : ℕ) : ℤ) + 1 ≤ ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by exact_mod_cast hbinB
    linarith
  have hrowBZ : ((g.rowN v a : ℕ) : ℤ) + 1 ≤ lim.word := by
    have : ((g.rowN v a : ℕ) : ℤ) + 1 ≤ ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by exact_mod_cast hrowB
    linarith
  have hk6 : ∀ x, (x < AB ∨ AB + 2 * Wb + 4 ≤ x) → μ6 x = μ x := fun x hx => by
    rw [k6 x (by omega), hk2 x (by omega)]
  have H6 := hR μ6 fun x hx => hk6 x hx.1
  have p6F : μ6 (POW + g.NF) = ((2 ^ g.NF : ℕ) : ℤ) := H6.1.2.2.1 _ (by omega)
  have p6O : μ6 (POW + g.NO) = ((2 ^ g.NO : ℕ) : ℤ) := H6.1.2.2.1 _ (by omega)
  have hprodF : ((2 ^ g.NF : ℕ) : ℤ) * ((a / 2 ^ (g.nK + g.FF + g.FO) : ℕ) : ℤ) ≤
      ((g.binN v a : ℕ) : ℤ) := by
    rw [hbinZ]; simp only [Nat.cast_nonneg, le_add_iff_nonneg_left]; positivity
  have hprodO : ((2 ^ g.NO : ℕ) : ℤ) * ((v / 2 ^ (g.MF + g.MO) : ℕ) : ℤ) ≤
      ((g.rowN v a : ℕ) : ℤ) := by
    rw [hrowZ]; simp only [Nat.cast_nonneg, le_add_iff_nonneg_left]; positivity
  generalize a / 2 ^ (g.nK + g.FF + g.FO) = uS at *
  generalize v / 2 ^ (g.MF + g.MO) = uT at *
  generalize sr2lkreSIn (sr2lkreM (g.SF (g.tag a))) (g.sr2lkreFF (g.tag a) v a) id g.NF = s0 at *
  generalize sr2lkreSOut (sr2lkreM (g.SF (g.tag a))) (g.sr2lkreFF (g.tag a) v a) id g.NF = s1 at *
  push_cast at hprodF hprodO hbinZ hrowZ
  have l0 := sr2lvkdfp_ld (a := (AB : ℤ) + 2 * (Wb : ℤ)) (by push_cast; ring) f0
  have l1 := sr2lvkdfp_ld (a := (AB : ℤ) + 2 * (Wb : ℤ) + 1) (by push_cast; ring) f1
  have l2 := sr2lvkdfp_ld (a := (POW : ℤ) + (g.NF : ℤ)) (by push_cast; ring) p6F
  have hIz : (0 : ℤ) ≤ (v : ℤ) * nP := by positivity
  have hBz : ((BINT + I : ℕ) : ℤ) < lim.space := by exact_mod_cast hBs
  have hRz : ((ROWT + I : ℕ) : ℤ) < lim.space := by exact_mod_cast hRs
  have hPz : ((PCLT + I : ℕ) : ℤ) < lim.space := by exact_mod_cast hPs
  rw [hI] at hBz hRz hPz
  push_cast at hBz hRz hPz
  refine Ends.setToThen ((I : ℕ) : ℤ) ?_ (by simp [frame, abs_le, hI] <;> omega)
    (by light_time [sr2lkreBitsT, sr2lkreLowT, sr2lkrePassT])
  refine Ends.storeToThen (BINT + I) ((g.binN v a : ℕ) : ℤ) ?_
    (by simp [frame, abs_le, Limits.Addr, hI, l0, l1, l2, f0, f1, p6F, hbinZ] <;> omega)
    (by light_time [sr2lkreBitsT, sr2lkreLowT, sr2lkrePassT])
  -- the omitted pass
  set μ7 := Function.update μ6 (BINT + I) ((g.binN v a : ℕ) : ℤ) with hμ7
  have hk7 : ∀ x, x ≠ BINT + I → μ7 x = μ6 x := fun x hx => by
    rw [hμ7, Function.update_of_ne hx]
  have H7 := hR μ7 fun x hx => by rw [hk7 x hx.2.1]; exact hk6 x hx.1
  have a7 : ∀ b < Wb, μ7 (AB + b) = sr2lkreB (a.testBit b) := fun b hb => by
    rw [hk7 _ (by omega), k6 _ (by omega)]; exact a1' b hb
  have v7 : ∀ b < Wb, μ7 (AB + Wb + b) = sr2lkreB (v.testBit b) := fun b hb => by
    rw [hk7 _ (by omega), k6 _ (by omega)]; exact a2 b hb
  refine Ends.callToThen (sr2lkrePass_meets (d := d + 1) hps
    (sr2lvkdfp_passO (l := g.tag a) G H7 a7 v7 hlt hsp hID))
    (fun r8 μ8 ⟨_, g0, g1, _, _, k8⟩ => ?_)
    (by simp [frame, abs_le] <;> omega) (by omega)
    (by light_time [sr2lkreBitsT, sr2lkreLowT, sr2lkrePassT])
  have hk8 : ∀ x, (x < AB ∨ AB + 2 * Wb + 4 ≤ x) → x ≠ BINT + I → μ8 x = μ x := fun x hx hb => by
    rw [k8 x (by omega), hk7 x hb]; exact hk6 x hx
  have H8 := hR μ8 fun x hx => hk8 x hx.1 hx.2.1
  have p8O : μ8 (POW + g.NO) = ((2 ^ g.NO : ℕ) : ℤ) := H8.1.2.2.1 _ (by omega)
  have g0' : μ8 (AB + 2 * Wb) = ((sr2lkreSIn (sr2lkreM (g.SO (g.tag a)))
      (g.sr2lkreFO (g.tag a) v a) id g.NO : ℕ) : ℤ) := g0
  have g1' : μ8 (AB + 2 * Wb + 1) = ((sr2lkreSOut (sr2lkreM (g.SO (g.tag a)))
      (g.sr2lkreFO (g.tag a) v a) id g.NO : ℕ) : ℤ) := g1
  clear g0 g1
  generalize sr2lkreSIn (sr2lkreM (g.SO (g.tag a))) (g.sr2lkreFO (g.tag a) v a) id g.NO = s2 at *
  generalize sr2lkreSOut (sr2lkreM (g.SO (g.tag a))) (g.sr2lkreFO (g.tag a) v a) id g.NO = s3 at *
  have m0 := sr2lvkdfp_ld (a := (AB : ℤ) + 2 * (Wb : ℤ)) (by push_cast; ring) g0'
  have m1 := sr2lvkdfp_ld (a := (AB : ℤ) + 2 * (Wb : ℤ) + 1) (by push_cast; ring) g1'
  refine Ends.storeToThen (ROWT + I) ((g.rowN v a : ℕ) : ℤ) ?_
    (by simp [frame, abs_le, Limits.Addr, hI, m0, m1, p8O, hrowZ] <;> omega)
    (by light_time [sr2lkreBitsT, sr2lkreLowT, sr2lkrePassT])
  refine Ends.storeToThen (PCLT + I) ((I : ℕ) : ℤ) ?_
    (by simp [frame, abs_le, Limits.Addr, hI] <;> omega)
    (by light_time [sr2lkreBitsT, sr2lkreLowT, sr2lkrePassT])
  refine Ends.setTo (0 : ℤ) ?_ (by simp [frame] <;> omega) (by light_time [sr2lkreBitsT, sr2lkreLowT, sr2lkrePassT])
  have hBk8 : μ8 (BINT + I) = ((g.binN v a : ℕ) : ℤ) := by
    rw [k8 _ (by omega), hμ7, Function.update_self]
  refine ⟨by simp [frame], ?_, ?_, ?_, fun x hx => ?_⟩
  · show Function.update (Function.update μ8 (ROWT + I) _) (PCLT + I) _ (BINT + I) = _
    rw [Function.update_of_ne hBP, Function.update_of_ne hBR, hBk8]
  · show Function.update (Function.update μ8 (ROWT + I) _) (PCLT + I) _ (ROWT + I) = _
    rw [Function.update_of_ne hRP, Function.update_self]
  · show Function.update (Function.update μ8 (ROWT + I) _) (PCLT + I) _ (PCLT + I) = _
    rw [Function.update_self]
  · show Function.update (Function.update μ8 (ROWT + I) _) (PCLT + I) _ x = _
    obtain ⟨h1, h2, h3, h4⟩ := hx
    rw [Function.update_of_ne h4, Function.update_of_ne h3]
    exact hk8 x h1 h2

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
# Dense visible kind RAM: the point adapter of the frame tables (`ModSr2LayVisKindDenseRamFq`)

Prefix `sr2lvkdfq`. The generic point loop `sr2lnkrfAllBody` (ModSr2LayNestedKindRamFrHd) calls
`q` with `[v, a, x₀ … x₅]`. `sr2lvkdfqBody iPt` takes `x₀ = D`, a descriptor of 19 words
(`sr2lvkdfqDesc`) and calls the point procedure `sr2lvkdfpBody` with them.
`sr2lvkdfq_hq` is the `hq` hypothesis of `sr2lnkrfAll_meets` for the three tables
`BIN, ROW, PCL` (`m = 3`, `nA = nP`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Args `[v, a, D, x₁ … x₅]`. -/
def sr2lvkdfqBody (iPt : ℕ) : Stmt :=
  .call iPt [v 0, v 1, M (v 2), M (v 2 +' k 1), M (v 2 +' k 2), M (v 2 +' k 3), M (v 2 +' k 4), M (v 2 +' k 5), M (v 2 +' k 6), M (v 2 +' k 7), M (v 2 +' k 8), M (v 2 +' k 9), M (v 2 +' k 10), M (v 2 +' k 11), M (v 2 +' k 12), M (v 2 +' k 13), M (v 2 +' k 14), M (v 2 +' k 15), M (v 2 +' k 16), M (v 2 +' k 17), M (v 2 +' k 18)] 8 ;;
  .set 0 (k 0)

/-- The descriptor. -/
def sr2lvkdfqDesc (g : Sr2lvgPar) (nP SFT SOT RFT ROT POW ID Wb AB BINT ROWT PCLT : ℕ) : List ℤ :=
  [(nP : ℤ), (g.nK : ℤ), (g.NF : ℤ), (g.FF : ℤ), (g.NO : ℤ), (g.FO : ℤ), (g.MF : ℤ), (g.MO : ℤ), (SFT : ℤ), (SOT : ℤ), (RFT : ℤ), (ROT : ℤ), (POW : ℤ), (ID : ℤ), (Wb : ℤ), (AB : ℤ), (BINT : ℤ), (ROWT : ℤ), (PCLT : ℤ)]

/-- The three tables. -/
def sr2lvkdfqT (BINT ROWT PCLT : ℕ) (k : ℕ) : ℕ := if k = 0 then BINT else if k = 1 then ROWT else PCLT

/-- Their values. -/
def sr2lvkdfqF (g : Sr2lvgPar) (nP : ℕ) (k v a : ℕ) : ℤ :=
  if k = 0 then (g.binN v a : ℤ) else if k = 1 then (g.rowN v a : ℤ) else ((v * nP + a : ℕ) : ℤ)

/-- Time of the adapter. -/
def sr2lvkdfqT' (Wb : ℕ) : ℕ := sr2lvkdfpT Wb + 200

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **The point hypothesis of the frame-table loop.** -/
theorem sr2lvkdfq_hq {lim : Limits} {P : Program} {q dp iPt iBits iLow iPass : ℕ}
    (hq : P[q]? = some (sr2lvkdfqBody iPt))
    (hpt : P[iPt]? = some (sr2lvkdfpBody iBits iLow iPass))
    (hb : P[iBits]? = some sr2lkreBitsBody) (hl : P[iLow]? = some sr2lkreLowBody)
    (hps : P[iPass]? = some sr2lkrePassBody) (hd : dp + 4 < lim.depth)
    {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ} {nb Wb SFT SOT RFT ROT SIGT POW ID : ℕ}
    (G : Sr2lkreGeo lim g nb Wb SFT SOT RFT ROT SIGT POW)
    {numR nP AB BINT ROWT PCLT D SCR : ℕ} {μ0 : ℕ → ℤ} {x1 x2 x3 x4 x5 : ℤ}
    (hR0 : ∀ μ'' : ℕ → ℤ, (∀ x < SCR, (∀ k < 3, x < sr2lvkdfqT BINT ROWT PCLT k ∨
        sr2lvkdfqT BINT ROWT PCLT k + numR * nP ≤ x) → μ'' x = μ0 x) →
      Sr2lvkdfpRd μ'' g sigOf nb Wb SFT SOT RFT ROT SIGT POW ID)
    (hS : Seg μ0 D (sr2lvkdfqDesc g nP SFT SOT RFT ROT POW ID Wb AB BINT ROWT PCLT))
    (hDS : D + 19 ≤ SCR)
    (hDo : ∀ k < 3, ∀ i < 19, D + i < sr2lvkdfqT BINT ROWT PCLT k ∨
      sr2lvkdfqT BINT ROWT PCLT k + numR * nP ≤ D + i)
    (hnR : numR ≤ 2 ^ Wb) (hnP : nP ≤ 2 ^ Wb)
    (hPW : POW + (2 * Wb + 3) ≤ SCR) (hSA : SCR ≤ AB)
    (hsp : AB + 2 * Wb + 4 ≤ lim.space) (hID : ID + Wb ≤ lim.space)
    (hTB : BINT + numR * nP ≤ SCR) (hTR : ROWT + numR * nP ≤ SCR) (hTP : PCLT + numR * nP ≤ SCR)
    (hBR : BINT + numR * nP ≤ ROWT ∨ ROWT + numR * nP ≤ BINT)
    (hBP : BINT + numR * nP ≤ PCLT ∨ PCLT + numR * nP ≤ BINT)
    (hRP : ROWT + numR * nP ≤ PCLT ∨ PCLT + numR * nP ≤ ROWT) :
    ∀ v < numR, ∀ a < nP, ∀ μ, Sr2lnkrfOut 3 (sr2lvkdfqT BINT ROWT PCLT) numR nP SCR μ0 μ →
      Meets lim P q (dp + 2) [(v : ℤ), (a : ℤ), (D : ℤ), x1, x2, x3, x4, x5] μ (sr2lvkdfqT' Wb)
        fun _ μ'' => Sr2lnkrfPt 3 (sr2lvkdfqT BINT ROWT PCLT) nP SCR (sr2lvkdfqF g nP) v a μ μ'' := by
  intro v hv a ha μ hO
  refine Meets.of_body hq ?_
  unfold sr2lvkdfqBody sr2lvkdfqT'
  have hI : v * nP + a < numR * nP := by nlinarith
  have hT0 : sr2lvkdfqT BINT ROWT PCLT 0 = BINT := rfl
  have hT1 : sr2lvkdfqT BINT ROWT PCLT 1 = ROWT := rfl
  have hT2 : sr2lvkdfqT BINT ROWT PCLT 2 = PCLT := rfl
  have hw2 := G.w2
  have hsw : (lim.space : ℤ) + 1 ≤ lim.word := by
    have : (1 : ℤ) ≤ ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    linarith
  have d0 : μ D = ((nP : ℕ) : ℤ) := by
    have := hS 0 (by simp [sr2lvkdfqDesc])
    rw [hO _ (by omega) (fun k hk => by simpa using hDo k hk 0 (by omega))]
    simpa [sr2lvkdfqDesc] using this
  have d1 : μ ((D : ℤ) + 1).toNat = ((g.nK : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 1) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 1 (by omega))]; exact hS 1 (by simp [sr2lvkdfqDesc]))
  have e1 : μ (D + 1) = ((g.nK : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 1 (by omega))]; exact hS 1 (by simp [sr2lvkdfqDesc])
  have d2 : μ ((D : ℤ) + 2).toNat = ((g.NF : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 2) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 2 (by omega))]; exact hS 2 (by simp [sr2lvkdfqDesc]))
  have e2 : μ (D + 2) = ((g.NF : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 2 (by omega))]; exact hS 2 (by simp [sr2lvkdfqDesc])
  have d3 : μ ((D : ℤ) + 3).toNat = ((g.FF : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 3) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 3 (by omega))]; exact hS 3 (by simp [sr2lvkdfqDesc]))
  have e3 : μ (D + 3) = ((g.FF : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 3 (by omega))]; exact hS 3 (by simp [sr2lvkdfqDesc])
  have d4 : μ ((D : ℤ) + 4).toNat = ((g.NO : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 4) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 4 (by omega))]; exact hS 4 (by simp [sr2lvkdfqDesc]))
  have e4 : μ (D + 4) = ((g.NO : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 4 (by omega))]; exact hS 4 (by simp [sr2lvkdfqDesc])
  have d5 : μ ((D : ℤ) + 5).toNat = ((g.FO : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 5) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 5 (by omega))]; exact hS 5 (by simp [sr2lvkdfqDesc]))
  have e5 : μ (D + 5) = ((g.FO : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 5 (by omega))]; exact hS 5 (by simp [sr2lvkdfqDesc])
  have d6 : μ ((D : ℤ) + 6).toNat = ((g.MF : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 6) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 6 (by omega))]; exact hS 6 (by simp [sr2lvkdfqDesc]))
  have e6 : μ (D + 6) = ((g.MF : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 6 (by omega))]; exact hS 6 (by simp [sr2lvkdfqDesc])
  have d7 : μ ((D : ℤ) + 7).toNat = ((g.MO : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 7) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 7 (by omega))]; exact hS 7 (by simp [sr2lvkdfqDesc]))
  have e7 : μ (D + 7) = ((g.MO : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 7 (by omega))]; exact hS 7 (by simp [sr2lvkdfqDesc])
  have d8 : μ ((D : ℤ) + 8).toNat = ((SFT : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 8) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 8 (by omega))]; exact hS 8 (by simp [sr2lvkdfqDesc]))
  have e8 : μ (D + 8) = ((SFT : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 8 (by omega))]; exact hS 8 (by simp [sr2lvkdfqDesc])
  have d9 : μ ((D : ℤ) + 9).toNat = ((SOT : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 9) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 9 (by omega))]; exact hS 9 (by simp [sr2lvkdfqDesc]))
  have e9 : μ (D + 9) = ((SOT : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 9 (by omega))]; exact hS 9 (by simp [sr2lvkdfqDesc])
  have d10 : μ ((D : ℤ) + 10).toNat = ((RFT : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 10) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 10 (by omega))]; exact hS 10 (by simp [sr2lvkdfqDesc]))
  have e10 : μ (D + 10) = ((RFT : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 10 (by omega))]; exact hS 10 (by simp [sr2lvkdfqDesc])
  have d11 : μ ((D : ℤ) + 11).toNat = ((ROT : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 11) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 11 (by omega))]; exact hS 11 (by simp [sr2lvkdfqDesc]))
  have e11 : μ (D + 11) = ((ROT : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 11 (by omega))]; exact hS 11 (by simp [sr2lvkdfqDesc])
  have d12 : μ ((D : ℤ) + 12).toNat = ((POW : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 12) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 12 (by omega))]; exact hS 12 (by simp [sr2lvkdfqDesc]))
  have e12 : μ (D + 12) = ((POW : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 12 (by omega))]; exact hS 12 (by simp [sr2lvkdfqDesc])
  have d13 : μ ((D : ℤ) + 13).toNat = ((ID : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 13) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 13 (by omega))]; exact hS 13 (by simp [sr2lvkdfqDesc]))
  have e13 : μ (D + 13) = ((ID : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 13 (by omega))]; exact hS 13 (by simp [sr2lvkdfqDesc])
  have d14 : μ ((D : ℤ) + 14).toNat = ((Wb : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 14) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 14 (by omega))]; exact hS 14 (by simp [sr2lvkdfqDesc]))
  have e14 : μ (D + 14) = ((Wb : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 14 (by omega))]; exact hS 14 (by simp [sr2lvkdfqDesc])
  have d15 : μ ((D : ℤ) + 15).toNat = ((AB : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 15) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 15 (by omega))]; exact hS 15 (by simp [sr2lvkdfqDesc]))
  have e15 : μ (D + 15) = ((AB : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 15 (by omega))]; exact hS 15 (by simp [sr2lvkdfqDesc])
  have d16 : μ ((D : ℤ) + 16).toNat = ((BINT : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 16) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 16 (by omega))]; exact hS 16 (by simp [sr2lvkdfqDesc]))
  have e16 : μ (D + 16) = ((BINT : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 16 (by omega))]; exact hS 16 (by simp [sr2lvkdfqDesc])
  have d17 : μ ((D : ℤ) + 17).toNat = ((ROWT : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 17) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 17 (by omega))]; exact hS 17 (by simp [sr2lvkdfqDesc]))
  have e17 : μ (D + 17) = ((ROWT : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 17 (by omega))]; exact hS 17 (by simp [sr2lvkdfqDesc])
  have d18 : μ ((D : ℤ) + 18).toNat = ((PCLT : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 18) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 18 (by omega))]; exact hS 18 (by simp [sr2lvkdfqDesc]))
  have e18 : μ (D + 18) = ((PCLT : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 18 (by omega))]; exact hS 18 (by simp [sr2lvkdfqDesc])
  have hPt := sr2lvkdfp_meets (d := dp + 3) (v := v) (a := a) (nP := nP) (AB := AB) (BINT := BINT)
    (ROWT := ROWT) (PCLT := PCLT) (μ := μ) hpt hb hl hps (by omega) G
    (fun μ'' h'' => hR0 μ'' fun x hx hxo => by
      have := hxo 0 (by norm_num); have := hxo 1 (by norm_num); have := hxo 2 (by norm_num)
      simp only [hT0, hT1, hT2] at *
      rw [h'' x ⟨Or.inl (by omega), by omega, by omega, by omega⟩]
      exact hO x hx hxo)
    (by omega) (by omega) (Or.inl (by omega)) hsp hID (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hsF := G.sF
  have hsO := G.sO
  have hrF := G.rF
  have hrO := G.rO
  have hpw := G.pw
  have hwb := G.wb
  obtain ⟨hFF, hFO⟩ := sr2lvkdfp_FF_le G.ok
  have hMF : g.MF ≤ g.NF := Nat.sub_le _ _
  have hMO : g.MO ≤ g.NO := Nat.sub_le _ _
  have hWsp : Wb ≤ lim.space := by omega
  have hnPw : ((nP : ℕ) : ℤ) ≤ ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
    exact_mod_cast hnP.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have e2n : 2 ^ g.nK ≥ 1 := Nat.one_le_two_pow
  have hsF' : SFT ≤ lim.space := by nlinarith
  have hsO' : SOT ≤ lim.space := by nlinarith
  have hrF' : RFT ≤ lim.space := by nlinarith
  have hrO' : ROT ≤ lim.space := by nlinarith
  refine Ends.callToThen hPt (fun r μ'' ⟨_, e0, e1, e2, e3⟩ => ?_)
    (by simp [frame, abs_le, Limits.Addr, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14,
      d15, d16, d17, d18, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18] <;> omega) (by omega) (by light_time [sr2lvkdfpT])
  refine Ends.setTo (0 : ℤ) ?_ (by simp [frame] <;> omega) (by light_time [sr2lvkdfpT])
  refine ⟨fun k hk => ?_, fun x hx hxo => ?_⟩
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · simp only [hT0, sr2lvkdfqF, if_pos]; rw [add_assoc]; exact e0
    · simp only [hT1, sr2lvkdfqF]; rw [add_assoc]; exact e1
    · simp only [hT2, sr2lvkdfqF]; rw [add_assoc]; exact e2
  · have h0 := hxo 0 (by norm_num); have h1 := hxo 1 (by norm_num); have h2 := hxo 2 (by norm_num)
    simp only [hT0, hT1, hT2] at h0 h1 h2
    exact e3 x ⟨Or.inl (by omega), by omega, by omega, by omega⟩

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
# Dense visible kind RAM: the middle numbers (`ModSr2LayVisKindDenseRamFm`)

Prefix `sr2lvkdfm`. The frame's `mid v j = midN SL (j / nP) (π j)` does not depend on `v`. A first
point loop over `(s, r) ∈ [0, SL) × [0, nP)` writes `MT[s·nP + r] = midN SL s (π j)` for
`j = s·nP + r < numJ` (else `0`), without a division (`sr2lvkdfm_hq`); a second copies
`MID[v·numJ + j] = MT[j]` (`sr2lvkdfc_hq`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Args `[s, r, D, x₁ … x₅]`; the descriptor `D` (`sr2lvkdfmDesc`) is loaded into locals
`8 nP, 9 numJ, 10 SL, 11 nK, 12 FF, 13 FO, 14 POOL, 15 POW, 16 Wb, 17 AB, 18 MT`; then
`19 j, 20 a, 21 junk, 22 tag, 23 omS`. Scratch `[AB, AB + Wb)`. -/
def sr2lvkdfmBody (iBits iLow : ℕ) : Stmt :=
  .set 8 (M (v 2)) ;;
  .set 9 (M (v 2 +' k 1)) ;;
  .set 10 (M (v 2 +' k 2)) ;;
  .set 11 (M (v 2 +' k 3)) ;;
  .set 12 (M (v 2 +' k 4)) ;;
  .set 13 (M (v 2 +' k 5)) ;;
  .set 14 (M (v 2 +' k 6)) ;;
  .set 15 (M (v 2 +' k 7)) ;;
  .set 16 (M (v 2 +' k 8)) ;;
  .set 17 (M (v 2 +' k 9)) ;;
  .set 18 (M (v 2 +' k 10)) ;;
  .set 19 (v 0 *' v 8 +' v 1) ;;
  .ite (v 19 <' v 9)
    (.set 20 (M (v 14 +' v 19)) ;;
     .call iBits [v 20, v 16, v 15, v 17] 21 ;;
     .call iLow [v 17, v 11, v 15] 22 ;;
     .call iLow [v 17 +' v 11 +' v 12, v 13, v 15] 23 ;;
     .store (v 18 +' v 19) (v 0 +' v 10 *' (v 23 +' M (v 15 +' v 13) *' v 22)))
    (.store (v 18 +' v 19) (k 0)) ;;
  .set 0 (k 0)

/-- The descriptor. -/
def sr2lvkdfmDesc (g : Sr2lvgPar) (nP numJ SL POOL POW Wb AB MT : ℕ) : List ℤ :=
  [(nP : ℤ), (numJ : ℤ), (SL : ℤ), (g.nK : ℤ), (g.FF : ℤ), (g.FO : ℤ), (POOL : ℤ), (POW : ℤ), (Wb : ℤ), (AB : ℤ), (MT : ℤ)]

/-- The value at `(s, r)`. -/
def sr2lvkdfmF (g : Sr2lvgPar) (nP numJ SL : ℕ) (pa : ℕ → ℕ) (_k s r : ℕ) : ℤ :=
  if s * nP + r < numJ then (g.midN SL s (pa (s * nP + r)) : ℤ) else 0

/-- Time of the point. -/
def sr2lvkdfmT (Wb : ℕ) : ℕ := 120 * Wb + 400

theorem sr2lvkdfm_ld {μ : ℕ → ℤ} {a : ℤ} {b : ℕ} (h : a = (b : ℤ)) {z : ℤ} (hz : μ b = z) :
    μ a.toNat = z := by
  subst h; simpa using hz

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **The point hypothesis of the `MT` loop.** -/
theorem sr2lvkdfm_hq {lim : Limits} {P : Program} {q dp iBits iLow : ℕ}
    (hq : P[q]? = some (sr2lvkdfmBody iBits iLow))
    (hb : P[iBits]? = some sr2lkreBitsBody) (hl : P[iLow]? = some sr2lkreLowBody)
    (hd : dp + 3 < lim.depth)
    {g : Sr2lvgPar} {nP numJ SL POOL POW Wb AB MT D SCR : ℕ} {pa : ℕ → ℕ} {μ0 : ℕ → ℤ}
    {x1 x2 x3 x4 x5 : ℤ}
    (hpow : ∀ b < 2 * Wb + 3, μ0 (POW + b) = ((2 ^ b : ℕ) : ℤ))
    (hpa : ∀ j < numJ, μ0 (POOL + j) = (pa j : ℤ)) (hpaW : ∀ j < numJ, pa j < 2 ^ Wb)
    (hwb : g.nK + g.FF + g.FO ≤ Wb)
    (hS : Seg μ0 D (sr2lvkdfmDesc g nP numJ SL POOL POW Wb AB MT))
    (hDS : D + 11 ≤ SCR)
    (hDo : ∀ k < 1, ∀ i < 11, D + i < MT ∨ MT + SL * nP ≤ D + i)
    (hPWs : POW + (2 * Wb + 3) ≤ SCR) (hPWo : POW + (2 * Wb + 3) ≤ MT ∨ MT + SL * nP ≤ POW)
    (hPOs : POOL + numJ ≤ SCR) (hPOo : POOL + numJ ≤ MT ∨ MT + SL * nP ≤ POOL)
    (hSA : SCR ≤ AB) (hsp : AB + Wb ≤ lim.space) (hMTs : MT + SL * nP ≤ SCR)
    (hw : ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) + (lim.space : ℤ) ≤ lim.word)
    (hMw : ((SL * 2 ^ (g.FO + g.nK) : ℕ) : ℤ) + (lim.space : ℤ) ≤ lim.word) :
    ∀ s < SL, ∀ r < nP, ∀ μ, Sr2lnkrfOut 1 (fun _ => MT) SL nP SCR μ0 μ →
      Meets lim P q (dp + 2) [(s : ℤ), (r : ℤ), (D : ℤ), x1, x2, x3, x4, x5] μ (sr2lvkdfmT Wb)
        fun _ μ'' => Sr2lnkrfPt 1 (fun _ => MT) nP SCR (sr2lvkdfmF g nP numJ SL pa) s r μ μ'' := by
  intro s hs r hr μ hO
  refine Meets.of_body hq ?_
  unfold sr2lvkdfmBody sr2lvkdfmT
  have hI : s * nP + r < SL * nP := by nlinarith
  have hsw : (lim.space : ℤ) + 1 ≤ lim.word := by
    have : (1 : ℤ) ≤ ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    linarith
  have hsp0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hWw : ∀ K ≤ 2 * Wb + 2, ((2 ^ K : ℕ) : ℤ) + lim.space ≤ lim.word := fun K hK => by
    have : ((2 ^ K : ℕ) : ℤ) ≤ ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hK
    linarith
  have d0 : μ D = ((nP : ℕ) : ℤ) := by
    have := hS 0 (by simp [sr2lvkdfmDesc])
    rw [hO _ (by omega) (fun k hk => by simpa using hDo k hk 0 (by omega))]
    simpa [sr2lvkdfmDesc] using this
  have d1 : μ ((D : ℤ) + 1).toNat = ((numJ : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 1) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 1 (by omega))]; exact hS 1 (by simp [sr2lvkdfmDesc]))
  have e1 : μ (D + 1) = ((numJ : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 1 (by omega))]; exact hS 1 (by simp [sr2lvkdfmDesc])
  have d2 : μ ((D : ℤ) + 2).toNat = ((SL : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 2) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 2 (by omega))]; exact hS 2 (by simp [sr2lvkdfmDesc]))
  have e2 : μ (D + 2) = ((SL : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 2 (by omega))]; exact hS 2 (by simp [sr2lvkdfmDesc])
  have d3 : μ ((D : ℤ) + 3).toNat = ((g.nK : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 3) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 3 (by omega))]; exact hS 3 (by simp [sr2lvkdfmDesc]))
  have e3 : μ (D + 3) = ((g.nK : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 3 (by omega))]; exact hS 3 (by simp [sr2lvkdfmDesc])
  have d4 : μ ((D : ℤ) + 4).toNat = ((g.FF : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 4) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 4 (by omega))]; exact hS 4 (by simp [sr2lvkdfmDesc]))
  have e4 : μ (D + 4) = ((g.FF : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 4 (by omega))]; exact hS 4 (by simp [sr2lvkdfmDesc])
  have d5 : μ ((D : ℤ) + 5).toNat = ((g.FO : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 5) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 5 (by omega))]; exact hS 5 (by simp [sr2lvkdfmDesc]))
  have e5 : μ (D + 5) = ((g.FO : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 5 (by omega))]; exact hS 5 (by simp [sr2lvkdfmDesc])
  have d6 : μ ((D : ℤ) + 6).toNat = ((POOL : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 6) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 6 (by omega))]; exact hS 6 (by simp [sr2lvkdfmDesc]))
  have e6 : μ (D + 6) = ((POOL : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 6 (by omega))]; exact hS 6 (by simp [sr2lvkdfmDesc])
  have d7 : μ ((D : ℤ) + 7).toNat = ((POW : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 7) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 7 (by omega))]; exact hS 7 (by simp [sr2lvkdfmDesc]))
  have e7 : μ (D + 7) = ((POW : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 7 (by omega))]; exact hS 7 (by simp [sr2lvkdfmDesc])
  have d8 : μ ((D : ℤ) + 8).toNat = ((Wb : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 8) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 8 (by omega))]; exact hS 8 (by simp [sr2lvkdfmDesc]))
  have e8 : μ (D + 8) = ((Wb : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 8 (by omega))]; exact hS 8 (by simp [sr2lvkdfmDesc])
  have d9 : μ ((D : ℤ) + 9).toNat = ((AB : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 9) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 9 (by omega))]; exact hS 9 (by simp [sr2lvkdfmDesc]))
  have e9 : μ (D + 9) = ((AB : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 9 (by omega))]; exact hS 9 (by simp [sr2lvkdfmDesc])
  have d10 : μ ((D : ℤ) + 10).toNat = ((MT : ℕ) : ℤ) :=
    sr2lvkdfp_ld (b := D + 10) (by push_cast; ring) (by rw [hO _ (by omega) (fun k hk => hDo k hk 10 (by omega))]; exact hS 10 (by simp [sr2lvkdfmDesc]))
  have e10 : μ (D + 10) = ((MT : ℕ) : ℤ) := by rw [hO _ (by omega) (fun k hk => hDo k hk 10 (by omega))]; exact hS 10 (by simp [sr2lvkdfmDesc])
  have hpowμ : ∀ b < 2 * Wb + 3, μ (POW + b) = ((2 ^ b : ℕ) : ℤ) := fun b hb => by
    rw [hO _ (by omega) (fun k hk => by beta_reduce; rcases hPWo with h | h <;> omega)]; exact hpow b hb
  refine Ends.setToThen ((nP : ℕ) : ℤ) ?_ (by simp [frame, abs_le, Limits.Addr, d0] <;> omega) (by light_time)
  refine Ends.setToThen ((numJ : ℕ) : ℤ) ?_ (by simp [frame, abs_le, Limits.Addr, d1, e1] <;> omega) (by light_time)
  refine Ends.setToThen ((SL : ℕ) : ℤ) ?_ (by simp [frame, abs_le, Limits.Addr, d2, e2] <;> omega) (by light_time)
  refine Ends.setToThen ((g.nK : ℕ) : ℤ) ?_ (by simp [frame, abs_le, Limits.Addr, d3, e3] <;> omega) (by light_time)
  refine Ends.setToThen ((g.FF : ℕ) : ℤ) ?_ (by simp [frame, abs_le, Limits.Addr, d4, e4] <;> omega) (by light_time)
  refine Ends.setToThen ((g.FO : ℕ) : ℤ) ?_ (by simp [frame, abs_le, Limits.Addr, d5, e5] <;> omega) (by light_time)
  refine Ends.setToThen ((POOL : ℕ) : ℤ) ?_ (by simp [frame, abs_le, Limits.Addr, d6, e6] <;> omega) (by light_time)
  refine Ends.setToThen ((POW : ℕ) : ℤ) ?_ (by simp [frame, abs_le, Limits.Addr, d7, e7] <;> omega) (by light_time)
  refine Ends.setToThen ((Wb : ℕ) : ℤ) ?_ (by simp [frame, abs_le, Limits.Addr, d8, e8] <;> omega) (by light_time)
  refine Ends.setToThen ((AB : ℕ) : ℤ) ?_ (by simp [frame, abs_le, Limits.Addr, d9, e9] <;> omega) (by light_time)
  refine Ends.setToThen ((MT : ℕ) : ℤ) ?_ (by simp [frame, abs_le, Limits.Addr, d10, e10] <;> omega) (by light_time)
  have hIz : (0 : ℤ) ≤ (s : ℤ) * nP := by positivity
  have hMTz : (MT : ℤ) + SL * nP ≤ lim.space := by
    have : MT + SL * nP ≤ lim.space := by omega
    exact_mod_cast this
  have hIz' : (s : ℤ) * nP + r < SL * nP := by exact_mod_cast hI
  refine Ends.setToThen (((s * nP + r : ℕ)) : ℤ) ?_ (by simp [frame, abs_le] <;> omega) (by light_time)
  refine Ends.iteIffThen (s * nP + r < numJ) (fun hj => ?_) (fun hj => ?_)
    (by simp [frame] <;> omega) (by light_time)
  · light_assoc
    have hJ : POOL + (s * nP + r) < SCR := by omega
    have hpj : μ (POOL + (s * nP + r)) = (pa (s * nP + r) : ℤ) := by
      rw [hO _ hJ (fun k hk => by beta_reduce; rcases hPOo with h | h <;> omega)]; exact hpa _ hj
    have hpj' := sr2lvkdfm_ld (a := (POOL : ℤ) + ((s : ℤ) * nP + r)) (b := POOL + (s * nP + r))
      (by push_cast; ring) hpj
    have hpaw := hpaW _ hj
    have hpaz : ((pa (s * nP + r) : ℕ) : ℤ) < ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
      exact_mod_cast hpaw.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    refine Ends.setToThen ((pa (s * nP + r) : ℕ) : ℤ) ?_
      (by simp [frame, abs_le, Limits.Addr, hpj', hpj] <;> omega) (by light_time)
    have hpowW : ∀ b < Wb, μ (POW + b) = ((2 ^ b : ℕ) : ℤ) := fun b hb => hpowμ b (by omega)
    light_assoc
    refine Ends.callToThen (sr2lkreBits_meets (x := pa (s * nP + r)) (OUT := AB) hb hpaw hpowW
      (Or.inl (by omega)) (by omega) (by omega) (hWw Wb (by omega)))
      (fun r1 μ1 ⟨_, a1, k1⟩ => ?_) (by simp [frame, abs_le] <;> omega) (by omega)
      (by light_time [sr2lkreBitsT, sr2lkreLowT])
    have hpow1 : ∀ b < 2 * Wb + 3, μ1 (POW + b) = ((2 ^ b : ℕ) : ℤ) := fun b hb => by
      rw [k1 _ (by omega)]; exact hpowμ b hb
    light_assoc
    refine Ends.callToThen (sr2lkreLow_meets (x := pa (s * nP + r)) (K := g.nK) hl
      (fun b hb => a1 b (by omega)) (fun b hb => hpow1 b (by omega)) (by omega) (by omega)
      (hWw _ (by omega))) (fun r3 μ3 ⟨hr3, e3'⟩ => ?_) (by simp [frame, abs_le] <;> omega)
      (by omega) (by light_time [sr2lkreBitsT, sr2lkreLowT])
    subst μ3
    have hL4 := sr2lkreLow_meets (d := dp + 3) (x := pa (s * nP + r) / 2 ^ (g.nK + g.FF))
      (B := AB + (g.nK + g.FF)) (K := g.FO) (POW := POW) (μ := μ1) hl
      (fun b hb => by
        rw [Nat.testBit_div_two_pow, Nat.add_assoc, Nat.add_comm b]
        exact a1 _ (by omega)) (fun b hb => hpow1 b (by omega)) (by omega) (by omega)
      (hWw _ (by omega))
    light_assoc
    refine Ends.callToThen hL4 (fun r4 μ4 ⟨hr4, e4'⟩ => ?_)
      (by simp [frame, abs_le] <;> omega) (by omega) (by light_time [sr2lkreBitsT, sr2lkreLowT])
    subst μ4
    have hr3' : r3 = ((g.tag (pa (s * nP + r)) : ℕ) : ℤ) := hr3
    have hr4' : r4 = ((g.omS (pa (s * nP + r)) : ℕ) : ℤ) := hr4
    subst hr3' hr4'
    have hmid := g.midN_lt (pa (s * nP + r)) hs (SL := SL)
    have hmidZ : ((g.midN SL s (pa (s * nP + r)) : ℕ) : ℤ) + lim.space ≤ lim.word := by
      have : ((g.midN SL s (pa (s * nP + r)) : ℕ) : ℤ) ≤ ((SL * 2 ^ (g.FO + g.nK) : ℕ) : ℤ) := by
        exact_mod_cast hmid.le
      linarith
    have hmidE : ((g.midN SL s (pa (s * nP + r)) : ℕ) : ℤ) = (s : ℤ) + (SL : ℤ) *
        (((g.omS (pa (s * nP + r)) : ℕ) : ℤ) + ((2 ^ g.FO : ℕ) : ℤ) *
          ((g.tag (pa (s * nP + r)) : ℕ) : ℤ)) := by
      unfold Sr2lvgPar.midN; push_cast; ring
    have hpF : μ1 (POW + g.FO) = ((2 ^ g.FO : ℕ) : ℤ) := hpow1 _ (by omega)
    have hpF' := sr2lvkdfm_ld (a := (POW : ℤ) + (g.FO : ℤ)) (by push_cast; ring) hpF
    have hoS := g.omS_lt (pa (s * nP + r))
    have htg := g.tag_lt (pa (s * nP + r))
    have hY : g.omS (pa (s * nP + r)) + 2 ^ g.FO * g.tag (pa (s * nP + r)) < 2 ^ (g.FO + g.nK) := by
      have h1 : 2 ^ g.FO * g.tag (pa (s * nP + r)) + 2 ^ g.FO ≤ 2 ^ g.FO * 2 ^ g.nK := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ htg
      rw [pow_add]; omega
    have hSY : SL * (g.omS (pa (s * nP + r)) + 2 ^ g.FO * g.tag (pa (s * nP + r))) + s <
        SL * 2 ^ (g.FO + g.nK) := by
      have := Nat.mul_le_mul_left SL (show g.omS (pa (s * nP + r)) +
        2 ^ g.FO * g.tag (pa (s * nP + r)) + 1 ≤ 2 ^ (g.FO + g.nK) by omega)
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    have hYp : 2 ^ (g.FO + g.nK) ≤ SL * 2 ^ (g.FO + g.nK) := Nat.le_mul_of_pos_left _ (by omega)
    have hSYz : (SL : ℤ) * (((g.omS (pa (s * nP + r)) : ℕ) : ℤ) + (2 : ℤ) ^ g.FO *
        ((g.tag (pa (s * nP + r)) : ℕ) : ℤ)) + s + lim.space ≤ lim.word := by
      have : ((SL * (g.omS (pa (s * nP + r)) + 2 ^ g.FO * g.tag (pa (s * nP + r))) + s : ℕ) : ℤ) ≤
          ((SL * 2 ^ (g.FO + g.nK) : ℕ) : ℤ) := by exact_mod_cast hSY.le
      have hMw' := hMw; push_cast at this hMw'; linarith
    have hYz : ((g.omS (pa (s * nP + r)) : ℕ) : ℤ) + (2 : ℤ) ^ g.FO *
        ((g.tag (pa (s * nP + r)) : ℕ) : ℤ) + lim.space ≤ lim.word := by
      have : ((g.omS (pa (s * nP + r)) + 2 ^ g.FO * g.tag (pa (s * nP + r)) : ℕ) : ℤ) ≤
          ((SL * 2 ^ (g.FO + g.nK) : ℕ) : ℤ) := by exact_mod_cast (hY.trans_le hYp).le
      have hMw' := hMw; push_cast at this hMw'; linarith
    have hY0 : (0 : ℤ) ≤ ((g.omS (pa (s * nP + r)) : ℕ) : ℤ) + (2 : ℤ) ^ g.FO *
        ((g.tag (pa (s * nP + r)) : ℕ) : ℤ) := by positivity
    have hYabs := abs_of_nonneg hY0
    have hT0 : (0 : ℤ) ≤ (2 : ℤ) ^ g.FO * ((g.tag (pa (s * nP + r)) : ℕ) : ℤ) := by positivity
    have hSY0 : (0 : ℤ) ≤ (SL : ℤ) * (((g.omS (pa (s * nP + r)) : ℕ) : ℤ) + (2 : ℤ) ^ g.FO *
        ((g.tag (pa (s * nP + r)) : ℕ) : ℤ)) := by positivity
    push_cast at hmidE
    light_assoc
    refine Ends.storeToThen (MT + (s * nP + r)) ((g.midN SL s (pa (s * nP + r)) : ℕ) : ℤ) ?_
      (by simp [frame, abs_le, Limits.Addr, hpF', hpF, hmidE, hYabs] <;> omega)
      (by light_time [sr2lkreBitsT, sr2lkreLowT])
    refine Ends.setTo (0 : ℤ) ?_ (by simp [frame] <;> omega) (by light_time [sr2lkreBitsT, sr2lkreLowT])
    refine ⟨fun k hk => ?_, fun x hx hxo => ?_⟩
    · show Function.update μ1 (MT + (s * nP + r)) _ (MT + s * nP + r) = _
      rw [← Nat.add_assoc, Function.update_self]
      simp [sr2lvkdfmF, hj]
    · show Function.update μ1 (MT + (s * nP + r)) _ x = _
      have := hxo 0 (by norm_num)
      beta_reduce at this
      rw [Function.update_of_ne (by omega), k1 x (by omega)]
  · light_assoc
    light_assoc
    refine Ends.storeToThen (MT + (s * nP + r)) 0 ?_
      (by simp [frame, abs_le, Limits.Addr] <;> omega) (by light_time)
    refine Ends.setTo (0 : ℤ) ?_ (by simp [frame] <;> omega) (by light_time)
    refine ⟨fun k hk => ?_, fun x hx hxo => ?_⟩
    · show Function.update μ (MT + (s * nP + r)) _ (MT + s * nP + r) = _
      rw [← Nat.add_assoc, Function.update_self]
      simp [sr2lvkdfmF, hj]
    · show Function.update μ (MT + (s * nP + r)) _ x = _
      have := hxo 0 (by norm_num)
      beta_reduce at this
      rw [Function.update_of_ne (by omega)]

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
# Shared-rows 2.8532298: kind RAM library, one receiver of a donor (`ModSr2LayKindRamLibEdgesRecvK`)

Prefix `sr2lkre`. `sr2lkreRecvBody`: for a donor `(v', j)` with pool `a₁ = π j` of tag `λ₁`, and
a tag `λ₂`, the two slot passes (ModSr2LayKindRamLibEdgesPass) give the receiver's pool, row and
crossing word (ModSr2LayKindRamLibEdgesMath); if the row and the pool are in range, the edge
`(v', j, row, pool, OFF[λ₁][λ₂] + z)` is appended to the edge table. `sr2lkreRecv_meets` states
this with `sr2lkreRf` (the step of `sr2lkrlRecvs`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Math -/

/-- The receiver step of `sr2lkrlRecvs` (same function). -/
def sr2lkreRf {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (g : Sr2lvgPar) (v' : Fin numR)
    (j : Fin numJ) (l₂ : ℕ) : Option (Sr2lcEdge numR numJ nP) :=
  if l₂ = g.tag (π j).val ∨ 2 ^ g.nK ≤ l₂ then none else
    if h : g.sr2lkrlRecvRow (g.tag (π j).val) l₂ v'.val (π j).val < numR ∧
        g.recvPool (g.tag (π j).val) l₂ v'.val (π j).val < nP then
      some (v', j, ⟨_, h.1⟩, ⟨_, h.2⟩)
    else none


/-- The tuple index of an edge as the RAM writes it. -/
def sr2lkreEt (g : Sr2lvgPar) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (x : Sr2lcEdge numR numJ nP) : ℕ :=
  g.sr2lkrlTripOff (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) +
    g.zOf (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) x.2.2.1.val x.2.2.2.val

/-- An edge record at slot `q` of the edge table. -/
def sr2lkreEdgeAt (g : Sr2lvgPar) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (μ : ℕ → ℤ)
    (EDG q : ℕ) (x : Sr2lcEdge numR numJ nP) : Prop :=
  μ (EDG + 1 + 5 * q) = (x.1.val : ℤ) ∧ μ (EDG + 1 + 5 * q + 1) = (x.2.1.val : ℤ) ∧
    μ (EDG + 1 + 5 * q + 2) = (x.2.2.1.val : ℤ) ∧ μ (EDG + 1 + 5 * q + 3) = (x.2.2.2.val : ℤ) ∧
    μ (EDG + 1 + 5 * q + 4) = (sr2lkreEt g π x : ℤ)

theorem sr2lkreEdgeAt_congr {g : Sr2lvgPar} {numR numJ nP : ℕ} {π : Fin numJ → Fin nP}
    {μ μ' : ℕ → ℤ} {EDG q : ℕ} {x : Sr2lcEdge numR numJ nP} (h : sr2lkreEdgeAt g π μ EDG q x)
    (hk : ∀ a, EDG + 1 + 5 * q ≤ a → a < EDG + 1 + 5 * q + 5 → μ' a = μ a) :
    sr2lkreEdgeAt g π μ' EDG q x := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hk _ (by omega) (by omega)] <;> assumption

theorem sr2lkreR_cast (S : Finset ℕ) (n s : ℕ) : ((sr2lkreR S n s : ℕ) : ℤ) = sr2lkrlRk S n s := by
  unfold sr2lkreR sr2lkrlRk; split_ifs <;> simp

theorem sr2lkreR_lt {S : Finset ℕ} {n s : ℕ} (hS : S ⊆ Finset.range n) (hs : s < n) :
    sr2lkreR S n s < n := by
  by_cases h : s ∈ S
  · rw [sr2lkreR_of_mem h]
    exact (sr2lvg_rank_lt h).trans_le ((Finset.card_le_card hS).trans (by simp))
  · rw [sr2lkreR_of_not h]
    have hm : s ∈ Finset.range n \ S := Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hs, h⟩
    exact (sr2lvg_rank_lt hm).trans_le ((Finset.card_le_card Finset.sdiff_subset).trans (by simp))

theorem sr2lkreSIn_lt {B : Finset ℕ} {n : ℕ} (hB : B ⊆ Finset.range n) (f : ℕ → Bool) :
    sr2lkreSIn (sr2lkreM B) f (sr2lkreR B n) n < 2 ^ B.card := by
  rw [sr2lkreSIn_eq, ← sr2lkrl_pack_range hB]; exact sr2lvg_pack_lt _ _

theorem sr2lkreSOut_lt (B : Finset ℕ) (n : ℕ) (f : ℕ → Bool) :
    sr2lkreSOut (sr2lkreM B) f (sr2lkreR B n) n < 2 ^ (Finset.range n \ B).card := by
  rw [sr2lkreSOut_eq, ← sr2lkrl_pack_range Finset.sdiff_subset]; exact sr2lvg_pack_lt _ _

theorem sr2lkre_low3 {x y z a b : ℕ} (hx : x < 2 ^ a) (hy : y < 2 ^ b) :
    x + 2 ^ a * y < 2 ^ (a + b) := by
  have := sr2lvl_split_lt (Y := 2 ^ b - 1) hx (show y ≤ 2 ^ b - 1 by omega)
  rw [Nat.sub_add_cancel Nat.one_le_two_pow, ← pow_add] at this; exact this

/-! ## 2. The pass inputs -/

/-- What the receiver step reads. -/
def Sr2lkreRecvRd (μ : ℕ → ℤ) (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ)
    (nb Wb SFT SOT RFT ROT SIGT POW AB VB OFFv l₁ l₂ v' a₁ : ℕ) : Prop :=
  Sr2lkreRd μ g sigOf nb Wb SFT SOT RFT ROT SIGT POW ∧
  (∀ b < Wb, μ (AB + b) = sr2lkreB (a₁.testBit b)) ∧
  (∀ b < Wb, μ (VB + b) = sr2lkreB (v'.testBit b)) ∧
  μ (OFFv + l₂) = (g.sr2lkrlTripOff l₁ l₂ : ℤ)

theorem sr2lkre_passF {lim : Limits} {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ}
    {nb Wb SFT SOT RFT ROT SIGT POW AB VB OFFv l₁ l₂ v' a₁ TMP : ℕ} {μ : ℕ → ℤ}
    (G : Sr2lkreGeo lim g nb Wb SFT SOT RFT ROT SIGT POW)
    (H : Sr2lkreRecvRd μ g sigOf nb Wb SFT SOT RFT ROT SIGT POW AB VB OFFv l₁ l₂ v' a₁)
    (h₁ : l₁ < 2 ^ g.nK) (h₂ : l₂ < 2 ^ g.nK) (hAB : AB + Wb ≤ lim.space)
    (hVB : VB + Wb ≤ lim.space) (hT : TMP + 8 ≤ lim.space) :
    Sr2lkrePassIn lim μ g.NF (SFT + l₁ * g.NF) (SFT + l₂ * g.NF) (RFT + l₁ * g.NF)
      (RFT + l₂ * g.NF) AB VB g.nK 0 POW TMP Wb (sr2lkreM (g.SF l₁)) (sr2lkreM (g.SF l₂))
      (g.sr2lkreFaF l₁ a₁) (g.sr2lkreFvF l₁ v') (sr2lkreR (g.SF l₁) g.NF)
      (sr2lkreR (g.SF l₂) g.NF) := by
  obtain ⟨⟨hRF, -, hRP, -⟩, hA, hV, -⟩ := H
  have hok := G.ok
  have hwb := G.wb
  have hsF := G.sF
  have hrF := G.rF
  have hpw := G.pw
  have hS1 := (hok l₁).1
  have hS2 := (hok l₂).1
  have hF1 : l₁ * g.NF + g.NF ≤ 2 ^ g.nK * g.NF := by
    have := Nat.mul_le_mul_right g.NF (show l₁ + 1 ≤ 2 ^ g.nK by omega)
    rw [Nat.add_mul] at this; omega
  have hF2 : l₂ * g.NF + g.NF ≤ 2 ^ g.nK * g.NF := by
    have := Nat.mul_le_mul_right g.NF (show l₂ + 1 ≤ 2 ^ g.nK by omega)
    rw [Nat.add_mul] at this; omega
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_,
    fun s hs => ?_, fun b hb => hRP b (by omega), fun s hs => ?_, by omega, by omega, by omega,
    by omega, by omega, fun s hs => ?_, fun s hs => ?_, by omega, by omega, ?_⟩
  · rw [← sr2lkre_mem_B]; exact (hRF l₁ h₁ s hs).1
  · rw [← sr2lkre_mem_B]; exact (hRF l₂ h₂ s hs).1
  · rw [sr2lkreR_cast]; exact (hRF l₁ h₁ s hs).2
  · rw [sr2lkreR_cast]; exact (hRF l₂ h₂ s hs).2
  · have := sr2lkreR_lt hS1 hs
    rw [Nat.add_assoc]; exact hA (g.nK + sr2lkreR (g.SF l₁) g.NF s) (by omega)
  · have := sr2lkreR_lt hS1 hs
    rw [Nat.add_zero, Sr2lvgPar.sr2lkreFvF, Nat.zero_add]
    exact hV (sr2lkreR (g.SF l₁) g.NF s) (by omega)
  · have := sr2lkreR_lt hS2 hs; omega
  · have := sr2lkreR_lt hS1 hs; omega
  · have := sr2lkreR_lt hS1 hs; omega
  · have h1 : (g.NF + 1) * 2 ^ Wb ≤ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : (((g.NF + 1) * 2 ^ Wb : ℕ) : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
      exact_mod_cast h1
    have := G.word
    linarith

theorem sr2lkre_passO {lim : Limits} {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ}
    {nb Wb SFT SOT RFT ROT SIGT POW AB VB OFFv l₁ l₂ v' a₁ TMP : ℕ} {μ : ℕ → ℤ}
    (G : Sr2lkreGeo lim g nb Wb SFT SOT RFT ROT SIGT POW)
    (H : Sr2lkreRecvRd μ g sigOf nb Wb SFT SOT RFT ROT SIGT POW AB VB OFFv l₁ l₂ v' a₁)
    (h₁ : l₁ < 2 ^ g.nK) (h₂ : l₂ < 2 ^ g.nK) (hAB : AB + Wb ≤ lim.space)
    (hVB : VB + Wb ≤ lim.space) (hT : TMP + 8 ≤ lim.space) :
    Sr2lkrePassIn lim μ g.NO (SOT + l₁ * g.NO) (SOT + l₂ * g.NO) (ROT + l₁ * g.NO)
      (ROT + l₂ * g.NO) AB VB (g.nK + g.FF) g.MF POW (TMP + 4) Wb (sr2lkreM (g.SO l₁))
      (sr2lkreM (g.SO l₂)) (g.sr2lkreFaO l₁ a₁) (g.sr2lkreFvO l₁ v') (sr2lkreR (g.SO l₁) g.NO)
      (sr2lkreR (g.SO l₂) g.NO) := by
  obtain ⟨⟨-, hRO, hRP, -⟩, hA, hV, -⟩ := H
  have hok := G.ok
  have hwb := G.wb
  have hsO := G.sO
  have hrO := G.rO
  have hpw := G.pw
  obtain ⟨hSF1, hcF1, hS1, -⟩ := hok l₁
  have hS2 := (hok l₂).2.2.1
  have hFF : g.FF ≤ g.NF := by
    rw [← hcF1]; exact (Finset.card_le_card hSF1).trans (by simp)
  have hMF : g.MF ≤ g.NF := Nat.sub_le _ _
  have hF1 : l₁ * g.NO + g.NO ≤ 2 ^ g.nK * g.NO := by
    have := Nat.mul_le_mul_right g.NO (show l₁ + 1 ≤ 2 ^ g.nK by omega)
    rw [Nat.add_mul] at this; omega
  have hF2 : l₂ * g.NO + g.NO ≤ 2 ^ g.nK * g.NO := by
    have := Nat.mul_le_mul_right g.NO (show l₂ + 1 ≤ 2 ^ g.nK by omega)
    rw [Nat.add_mul] at this; omega
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_,
    fun s hs => ?_, fun b hb => hRP b (by omega), fun s hs => ?_, by omega, by omega, by omega,
    by omega, by omega, fun s hs => ?_, fun s hs => ?_, by omega, by omega, ?_⟩
  · rw [← sr2lkre_mem_B]; exact (hRO l₁ h₁ s hs).1
  · rw [← sr2lkre_mem_B]; exact (hRO l₂ h₂ s hs).1
  · rw [sr2lkreR_cast]; exact (hRO l₁ h₁ s hs).2
  · rw [sr2lkreR_cast]; exact (hRO l₂ h₂ s hs).2
  · have := sr2lkreR_lt hS1 hs
    rw [Nat.add_assoc]; exact hA (g.nK + g.FF + sr2lkreR (g.SO l₁) g.NO s) (by omega)
  · have := sr2lkreR_lt hS1 hs
    rw [Nat.add_assoc]; exact hV (g.MF + sr2lkreR (g.SO l₁) g.NO s) (by omega)
  · have := sr2lkreR_lt hS2 hs; omega
  · have := sr2lkreR_lt hS1 hs; omega
  · have := sr2lkreR_lt hS1 hs; omega
  · have h1 : (g.NO + 1) * 2 ^ Wb ≤ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : (((g.NO + 1) * 2 ^ Wb : ℕ) : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
      exact_mod_cast h1
    have := G.word
    linarith


/-! ## 3. The receiver step -/

/-- Args `[λ₂, λ₁, NF, FF, NO, SFT, SOT, RFT, ROT, nK, MF, HA, HV, AB, VB, POW, TMP, numR, nP,
EDG, cnt, v', j, OFFv]`; locals `24 pool, 25 row, 26 τ, 27` (ignored). Returns the new count. -/
def sr2lkreRecvBody (iPass : ℕ) : Stmt :=
  .ite (v 0 =' v 1) (.set 0 (v 20))
    (.call iPass [v 2, v 5 +' v 1 *' v 2, v 5 +' v 0 *' v 2, v 7 +' v 1 *' v 2,
        v 7 +' v 0 *' v 2, v 13, v 14, v 9, k 0, v 15, v 16] 27 ;;
     .call iPass [v 4, v 6 +' v 1 *' v 4, v 6 +' v 0 *' v 4, v 8 +' v 1 *' v 4,
        v 8 +' v 0 *' v 4, v 13, v 14, v 9 +' v 3, v 10, v 15, v 16 +' k 4] 27 ;;
     .set 24 (v 0 +' M (v 15 +' v 9) *' M (v 16) +' M (v 15 +' v 9 +' v 3) *' M (v 16 +' k 4) +'
        v 11) ;;
     .set 25 (M (v 16 +' k 1) +' M (v 15 +' v 10) *' M (v 16 +' k 5) +' v 12) ;;
     .set 26 (M (v 23 +' v 0) +' M (v 16 +' k 2) +' M (v 15 +' M (v 16 +' k 3)) *' M (v 16 +' k 6)) ;;
     .ite (v 25 <' v 17)
       (.ite (v 24 <' v 18)
         (.store (v 19 +' k 1 +' k 5 *' v 20) (v 21) ;;
          .store (v 19 +' k 1 +' k 5 *' v 20 +' k 1) (v 22) ;;
          .store (v 19 +' k 1 +' k 5 *' v 20 +' k 2) (v 25) ;;
          .store (v 19 +' k 1 +' k 5 *' v 20 +' k 3) (v 24) ;;
          .store (v 19 +' k 1 +' k 5 *' v 20 +' k 4) (v 26) ;;
          .set 0 (v 20 +' k 1))
         (.set 0 (v 20)))
       (.set 0 (v 20)))

/-- Time of `sr2lkreRecvBody`. -/
def sr2lkreRecvT (g : Sr2lvgPar) : ℕ := sr2lkrePassT g.NF + sr2lkrePassT g.NO + 300


set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **One receiver of a donor.** -/
theorem sr2lkreRecv_meets {lim : Limits} {P : Program} {p d iPass : ℕ}
    (hp : P[p]? = some (sr2lkreRecvBody iPass)) (hps : P[iPass]? = some sr2lkrePassBody)
    {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ} {nb Wb SFT SOT RFT ROT SIGT POW : ℕ}
    (G : Sr2lkreGeo lim g nb Wb SFT SOT RFT ROT SIGT POW)
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v' : Fin numR) (j : Fin numJ)
    {AB VB TMP OFFv EDG cnt l₂ : ℕ} {μ : ℕ → ℤ} (h₂ : l₂ < 2 ^ g.nK)
    (hR : ∀ μ'' : ℕ → ℤ, (∀ a, (a < TMP ∨ TMP + 8 ≤ a) → μ'' a = μ a) →
      Sr2lkreRecvRd μ'' g sigOf nb Wb SFT SOT RFT ROT SIGT POW AB VB OFFv
        (g.tag (π j).val) l₂ v'.val (π j).val)
    (hnR : numR ≤ 2 ^ Wb) (hnP : nP ≤ 2 ^ Wb) (hAB : AB + Wb ≤ lim.space)
    (hVB : VB + Wb ≤ lim.space) (hT : TMP + 8 ≤ lim.space)
    (hE : ∀ x, sr2lkreRf π g v' j l₂ = some x → EDG + 5 * cnt + 6 ≤ lim.space)
    (htr : g.trips.length ≤ lim.space) (hcw : cnt ≤ lim.space)
    (hOv : OFFv + 2 ^ g.nK ≤ lim.space) (hd : d < lim.depth) :
    Meets lim P p d [(l₂ : ℤ), (g.tag (π j).val : ℤ), (g.NF : ℤ), (g.FF : ℤ), (g.NO : ℤ),
        (SFT : ℤ), (SOT : ℤ), (RFT : ℤ), (ROT : ℤ), (g.nK : ℤ), (g.MF : ℤ),
        (((π j).val - (π j).val % 2 ^ (g.nK + g.FF + g.FO) : ℕ) : ℤ),
        ((v'.val - v'.val % 2 ^ (g.MF + g.MO) : ℕ) : ℤ), (AB : ℤ), (VB : ℤ), (POW : ℤ),
        (TMP : ℤ), (numR : ℤ), (nP : ℤ), (EDG : ℤ), (cnt : ℤ), (v'.val : ℤ), (j.val : ℤ),
        (OFFv : ℤ)] μ (sr2lkreRecvT g) fun r μ' =>
      r = ((cnt + (sr2lkreRf π g v' j l₂).toList.length : ℕ) : ℤ) ∧
      (∀ x, sr2lkreRf π g v' j l₂ = some x → sr2lkreEdgeAt g π μ' EDG cnt x) ∧
      (∀ a, (a < TMP ∨ TMP + 8 ≤ a) → (a < EDG + 1 + 5 * cnt ∨
        EDG + 1 + 5 * (cnt + (sr2lkreRf π g v' j l₂).toList.length) ≤ a) →
        μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lkreRecvBody sr2lkreRecvT
  have hsp0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hw2 := G.w2
  have hok := G.ok
  have hwb := G.wb
  have hpw := G.pw
  have hsF := G.sF
  have hsO := G.sO
  have hrF := G.rF
  have hrO := G.rO
  have h₁ : g.tag (π j).val < 2 ^ g.nK := g.tag_lt _
  have hspW : ((2 ^ Wb : ℕ) : ℤ) ≤ ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) := sr2lkre_pow_le (by omega)
  refine Ends.iteLast (fun hq => ?_) (fun hq => ?_) (by simp) (by light_time)
  · -- λ₂ = λ₁: no receiver
    have he : l₂ = g.tag (π j).val := by simpa [frame] using hq
    have hn : sr2lkreRf π g v' j l₂ = none := by simp [sr2lkreRf, he]
    refine Ends.setTo (cnt : ℤ) ⟨by simp [frame, hn], fun x hx => by simp [hn] at hx,
      fun a _ _ => rfl⟩ (by simp [frame] <;> omega) (by light_time)
  have hne : l₂ ≠ g.tag (π j).val := fun h => hq (by simp [frame, h])
  -- the two passes
  have H0 := hR μ fun _ _ => rfl
  have hPF := sr2lkrePass_meets (d := d + 1) hps (sr2lkre_passF (TMP := TMP) G H0 h₁ h₂ hAB hVB hT)
  have hl1F : (0 : ℤ) ≤ (g.tag (π j).val : ℤ) * g.NF := by positivity
  have hl2F : (0 : ℤ) ≤ (l₂ : ℤ) * g.NF := by positivity
  have hl1O : (0 : ℤ) ≤ (g.tag (π j).val : ℤ) * g.NO := by positivity
  have hl2O : (0 : ℤ) ≤ (l₂ : ℤ) * g.NO := by positivity
  have hF1 : g.tag (π j).val * g.NF + g.NF ≤ 2 ^ g.nK * g.NF := by
    have := Nat.mul_le_mul_right g.NF (show g.tag (π j).val + 1 ≤ 2 ^ g.nK by omega)
    rw [Nat.add_mul] at this; omega
  have hF2 : l₂ * g.NF + g.NF ≤ 2 ^ g.nK * g.NF := by
    have := Nat.mul_le_mul_right g.NF (show l₂ + 1 ≤ 2 ^ g.nK by omega)
    rw [Nat.add_mul] at this; omega
  have hO1 : g.tag (π j).val * g.NO + g.NO ≤ 2 ^ g.nK * g.NO := by
    have := Nat.mul_le_mul_right g.NO (show g.tag (π j).val + 1 ≤ 2 ^ g.nK by omega)
    rw [Nat.add_mul] at this; omega
  have hO2 : l₂ * g.NO + g.NO ≤ 2 ^ g.nK * g.NO := by
    have := Nat.mul_le_mul_right g.NO (show l₂ + 1 ≤ 2 ^ g.nK by omega)
    rw [Nat.add_mul] at this; omega
  have hz1F : ((g.tag (π j).val : ℤ) * g.NF) ≤ lim.space := by
    have : g.tag (π j).val * g.NF ≤ lim.space := by omega
    exact_mod_cast this
  have hz2F : ((l₂ : ℤ) * g.NF) ≤ lim.space := by
    have : l₂ * g.NF ≤ lim.space := by omega
    exact_mod_cast this
  have hz1O : ((g.tag (π j).val : ℤ) * g.NO) ≤ lim.space := by
    have : g.tag (π j).val * g.NO ≤ lim.space := by omega
    exact_mod_cast this
  have hz2O : ((l₂ : ℤ) * g.NO) ≤ lim.space := by
    have : l₂ * g.NO ≤ lim.space := by omega
    exact_mod_cast this
  refine Ends.callToThen hPF (fun r1 μ1 ⟨_, o1, o2, o3, o4, k1⟩ => ?_)
    (by simp [frame, abs_le, -abs_mul]; omega) hd (by light_time)
  have H1 := hR μ1 fun a ha => k1 a (by omega)
  have hPO := sr2lkrePass_meets (d := d + 1) hps (sr2lkre_passO (TMP := TMP) G H1 h₁ h₂ hAB hVB hT)
  have hFFw : g.nK + g.FF ≤ Wb := by
    obtain ⟨hS, hc, -, -⟩ := hok 0
    have : g.FF ≤ g.NF := by rw [← hc]; exact (Finset.card_le_card hS).trans (by simp)
    omega
  refine Ends.callToThen hPO (fun r2 μ2 ⟨_, o5, o6, o7, o8, k2⟩ => ?_)
    (by simp [frame, abs_le, -abs_mul]; omega) hd (by light_time)
  have H2 := hR μ2 fun a ha => by rw [k2 a (by omega), k1 a (by omega)]
  obtain ⟨⟨-, -, hRP, -⟩, -, -, hOFF⟩ := H2
  -- the pass words in memory
  have e1 : μ2 TMP = _ := (k2 TMP (by omega)).trans o1
  have e2 : μ2 (TMP + 1) = _ := (k2 (TMP + 1) (by omega)).trans o2
  have e3 : μ2 (TMP + 2) = _ := (k2 (TMP + 2) (by omega)).trans o3
  have e4 : μ2 (TMP + 3) = _ := (k2 (TMP + 3) (by omega)).trans o4
  -- the math
  have hpool := g.sr2lkre_recvPool_pass hok (g.tag (π j).val) l₂ v'.val (π j).val
  have hrow := g.sr2lkre_recvRow_pass hok (g.tag (π j).val) l₂ v'.val (π j).val
  have hz := g.sr2lkre_zOf_pass hok (v' := v'.val) (a₁ := (π j).val) h₂
  simp only [Sr2lvgPar.sr2lkreFF, Sr2lvgPar.sr2lkreFO] at hpool hrow hz
  obtain ⟨hSF2, hcF2, hSO2, hcO2⟩ := hok l₂
  have e5 : μ2 (TMP + 4) = _ := o5
  have e6 : μ2 (TMP + 4 + 1) = _ := o6
  have e7 : μ2 (TMP + 4 + 2) = _ := o7
  have e8 : μ2 (TMP + 4 + 3) = _ := o8
  set fF := sr2lkreF (sr2lkreM (g.SF (g.tag (π j).val))) (g.sr2lkreFaF (g.tag (π j).val) (π j).val)
    (g.sr2lkreFvF (g.tag (π j).val) v'.val) with hfF
  set fO := sr2lkreF (sr2lkreM (g.SO (g.tag (π j).val))) (g.sr2lkreFaO (g.tag (π j).val) (π j).val)
    (g.sr2lkreFvO (g.tag (π j).val) v'.val) with hfO
  have bIF : sr2lkreSIn (sr2lkreM (g.SF l₂)) fF (sr2lkreR (g.SF l₂) g.NF) g.NF < 2 ^ g.FF := by
    rw [← hcF2]; exact sr2lkreSIn_lt hSF2 fF
  have bIO : sr2lkreSIn (sr2lkreM (g.SO l₂)) fO (sr2lkreR (g.SO l₂) g.NO) g.NO < 2 ^ g.FO := by
    rw [← hcO2]; exact sr2lkreSIn_lt hSO2 fO
  have bOF : sr2lkreSOut (sr2lkreM (g.SF l₂)) fF (sr2lkreR (g.SF l₂) g.NF) g.NF < 2 ^ g.MF := by
    rw [← g.sr2lkrl_card_cF hok l₂]; exact sr2lkreSOut_lt _ _ fF
  have bOO : sr2lkreSOut (sr2lkreM (g.SO l₂)) fO (sr2lkreR (g.SO l₂) g.NO) g.NO < 2 ^ g.MO := by
    rw [← g.sr2lkrl_card_cO hok l₂]; exact sr2lkreSOut_lt _ _ fO
  have bcF := sr2lkreCnt_le (sr2lkreM (g.SF (g.tag (π j).val))) (sr2lkreM (g.SF l₂)) g.NF
  have bz := g.zOf_lt (g.tag (π j).val) l₂ (g.sr2lkrlRecvRow (g.tag (π j).val) l₂ v'.val (π j).val)
    (g.recvPool (g.tag (π j).val) l₂ v'.val (π j).val)
  have bσ := g.sr2lkre_sigma_le hok (g.tag (π j).val) l₂
  have hlen : g.sr2lkrlTripLen (g.tag (π j).val) l₂ = 2 ^ g.sigma (g.tag (π j).val) l₂ := by
    simp [Sr2lvgPar.sr2lkrlTripLen, Ne.symm hne]
  have hoffle := g.sr2lkre_off_le h₁ (show l₂ + 1 ≤ 2 ^ g.nK by omega)
  rw [g.sr2lkre_off_succ, hlen] at hoffle
  -- powers read from the table
  have ePK := hRP g.nK (by omega)
  have ePK2 := hRP (g.nK + g.FF) (by omega)
  have ePM := hRP g.MF (by have : g.MF ≤ g.NF := Nat.sub_le _ _; omega)
  have ePC := hRP (sr2lkreCnt (sr2lkreM (g.SF (g.tag (π j).val))) (sr2lkreM (g.SF l₂)) g.NF)
    (by omega)
  -- name everything
  have hA1 : (π j).val < 2 ^ Wb := (π j).isLt.trans_le hnP
  have hV1 : v'.val < 2 ^ Wb := v'.isLt.trans_le hnR
  have hHA := Nat.sub_le (π j).val ((π j).val % 2 ^ (g.nK + g.FF + g.FO))
  have hHV := Nat.sub_le v'.val (v'.val % 2 ^ (g.MF + g.MO))
  have hpowle : 2 ^ Wb + 2 ^ Wb ≤ 2 ^ (2 * Wb + 2) := by
    rw [← two_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hK1 : 2 ^ (g.nK + g.FF + g.FO) ≤ 2 ^ Wb := by
    obtain ⟨hS0, hc0, hS0', hc0'⟩ := hok 0
    have : g.FF ≤ g.NF := by rw [← hc0]; exact (Finset.card_le_card hS0).trans (by simp)
    have : g.FO ≤ g.NO := by rw [← hc0']; exact (Finset.card_le_card hS0').trans (by simp)
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hK2 : 2 ^ (g.MF + g.MO) ≤ 2 ^ Wb := by
    have : g.MF ≤ g.NF := Nat.sub_le _ _
    have : g.MO ≤ g.NO := Nat.sub_le _ _
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlow1 := sr2lkre_low3 (z := 0) bIF bIO
  have hlow2 := sr2lkre_low3 (z := 0) h₂ hlow1
  have hlow3 := sr2lkre_low3 (z := 0) bOF bOO
  rw [show g.nK + (g.FF + g.FO) = g.nK + g.FF + g.FO by ring] at hlow2
  have hp2 : 2 ^ (g.nK + g.FF) = 2 ^ g.nK * 2 ^ g.FF := pow_add _ _ _
  generalize (π j).val - (π j).val % 2 ^ (g.nK + g.FF + g.FO) = HA at *
  generalize v'.val - v'.val % 2 ^ (g.MF + g.MO) = HV at *
  generalize sr2lkreSIn (sr2lkreM (g.SF l₂)) fF (sr2lkreR (g.SF l₂) g.NF) g.NF = INF at *
  generalize sr2lkreSIn (sr2lkreM (g.SO l₂)) fO (sr2lkreR (g.SO l₂) g.NO) g.NO = INO at *
  generalize sr2lkreSOut (sr2lkreM (g.SF l₂)) fF (sr2lkreR (g.SF l₂) g.NF) g.NF = OUF at *
  generalize sr2lkreSOut (sr2lkreM (g.SO l₂)) fO (sr2lkreR (g.SO l₂) g.NO) g.NO = OUO at *
  generalize sr2lkreSZ (sr2lkreM (g.SF (g.tag (π j).val))) (sr2lkreM (g.SF l₂)) fF g.NF = ZF at *
  generalize sr2lkreSZ (sr2lkreM (g.SO (g.tag (π j).val))) (sr2lkreM (g.SO l₂)) fO g.NO = ZO at *
  generalize sr2lkreCnt (sr2lkreM (g.SF (g.tag (π j).val))) (sr2lkreM (g.SF l₂)) g.NF = CF at *
  generalize hPOOL : g.recvPool (g.tag (π j).val) l₂ v'.val (π j).val = POOL at hpool hz bz
  generalize hROW : g.sr2lkrlRecvRow (g.tag (π j).val) l₂ v'.val (π j).val = ROW at hrow hz bz
  generalize hZZ : g.zOf (g.tag (π j).val) l₂ ROW POOL = ZZ at hz bz
  generalize hOF : g.sr2lkrlTripOff (g.tag (π j).val) l₂ = OF at hOFF hoffle
  obtain ⟨BW, hBW⟩ : ∃ BW, BW = 2 ^ Wb + 2 ^ Wb := ⟨_, rfl⟩
  have hWZ : (BW : ℤ) + lim.space ≤ lim.word := by
    have : ((BW : ℕ) : ℤ) ≤ ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by exact_mod_cast (hBW ▸ hpowle)
    linarith
  have hsw : (lim.space : ℤ) + 1 ≤ lim.word := by
    have : (1 : ℤ) ≤ ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    linarith
  have hPb : POOL < BW := by
    have m1 := mul_add (2 ^ g.nK) INF (2 ^ g.FF * INO)
    have m2 : 2 ^ (g.nK + g.FF) * INO = 2 ^ g.nK * (2 ^ g.FF * INO) := by rw [pow_add]; ring
    omega
  have hRb : ROW < BW := by omega
  have hσW : 2 ^ g.sigma (g.tag (π j).val) l₂ ≤ lim.space := by omega
  generalize 2 ^ g.nK = PK at ePK hpool hp2
  generalize 2 ^ (g.nK + g.FF) = PK2 at ePK2 hpool hp2
  generalize 2 ^ g.MF = PM at ePM hrow
  generalize 2 ^ CF = PC at ePC hz
  have ePK2' : μ2 (POW + g.nK + g.FF) = ((PK2 : ℕ) : ℤ) := by rw [Nat.add_assoc]; exact ePK2
  have e6' : μ2 (TMP + 5) = ((OUO : ℕ) : ℤ) := e6
  have e7' : μ2 (TMP + 6) = ((ZO : ℕ) : ℤ) := e7
  have hpoolZ : (POOL : ℤ) = l₂ + (PK : ℤ) * INF + (PK2 : ℤ) * INO + HA := by
    rw [hpool]; push_cast; ring
  have hrowZ : (ROW : ℤ) = (OUF : ℤ) + (PM : ℤ) * OUO + HV := by rw [hrow]; push_cast; ring
  have hzZ : (ZZ : ℤ) = (ZF : ℤ) + (PC : ℤ) * ZO := by rw [hz]; push_cast; ring
  have n1 : (0 : ℤ) ≤ (PK : ℤ) * INF := by positivity
  have n2 : (0 : ℤ) ≤ (PK2 : ℤ) * INO := by positivity
  have n3 : (0 : ℤ) ≤ (PM : ℤ) * OUO := by positivity
  have n4 : (0 : ℤ) ≤ (PC : ℤ) * ZO := by positivity
  have hPbZ : (POOL : ℤ) < BW := by exact_mod_cast hPb
  have hRbZ : (ROW : ℤ) < BW := by exact_mod_cast hRb
  have hOZ : (OF : ℤ) + ZZ < lim.space := by
    have : OF + ZZ < lim.space := by omega
    exact_mod_cast this
  have hNF : g.nK + g.FF < 2 * Wb + 3 := by omega
  have hMFle : g.MF ≤ g.NF := Nat.sub_le _ _
  have hOvZ : (OFFv : ℤ) + l₂ < lim.space := by
    have : OFFv + l₂ < lim.space := by omega
    exact_mod_cast this
  have t1 : ((TMP : ℤ) + 1).toNat = TMP + 1 := by omega
  have t2 : ((TMP : ℤ) + 2).toNat = TMP + 2 := by omega
  have t3 : ((TMP : ℤ) + 3).toNat = TMP + 3 := by omega
  have t4 : ((TMP : ℤ) + 4).toNat = TMP + 4 := by omega
  have t5 : ((TMP : ℤ) + 5).toNat = TMP + 5 := by omega
  have t6 : ((TMP : ℤ) + 6).toNat = TMP + 6 := by omega
  refine Ends.setToThen (POOL : ℤ) ?_ (by
      simp [frame, abs_le, -abs_mul, Limits.Addr, sr2lkre_toNat3, sr2lkreLow_toNat, t4, e1, e5,
        ePK, ePK2']; omega)
    (by light_time)
  refine Ends.setToThen (ROW : ℤ) ?_ (by
      simp [frame, abs_le, -abs_mul, Limits.Addr, sr2lkreLow_toNat, t1, t5, e2, e6', ePM]; omega) (by light_time)
  refine Ends.setToThen ((OF + ZZ : ℕ) : ℤ) ?_ (by
      simp [frame, abs_le, -abs_mul, Limits.Addr, sr2lkreLow_toNat, t2, t3, t6, e3, e4, e7',
        ePC, hOFF]; omega) (by light_time)
  -- the range checks
  have hkeep : ∀ a, (a < TMP ∨ TMP + 8 ≤ a) → μ2 a = μ a := fun a ha => by
    rw [k2 a (by omega), k1 a (by omega)]
  have hRf : sr2lkreRf π g v' j l₂ =
      if h : ROW < numR ∧ POOL < nP then some (v', j, ⟨ROW, h.1⟩, ⟨POOL, h.2⟩) else none := by
    subst hROW hPOOL
    simp only [sr2lkreRf]
    rw [if_neg (by rintro (h | h) <;> omega)]
  have hcZ : (cnt : ℤ) ≤ lim.space := by exact_mod_cast hcw
  refine Ends.iteLast (fun hc1 => ?_) (fun hc1 => ?_) (by simp) (by light_time)
  · have hr1 : ROW < numR := by simpa [frame] using hc1
    refine Ends.iteLast (fun hc2 => ?_) (fun hc2 => ?_) (by simp) (by light_time)
    · have hp1 : POOL < nP := by simpa [frame] using hc2
      rw [dif_pos ⟨hr1, hp1⟩] at hRf
      have hEb := hE _ hRf
      refine Ends.storeToThen (EDG + 1 + 5 * cnt) (v'.val : ℤ) ?_
        (by simp [frame, abs_le, Limits.Addr]; omega) (by light_time)
      refine Ends.storeToThen (EDG + 1 + 5 * cnt + 1) (j.val : ℤ) ?_
        (by simp [frame, abs_le, Limits.Addr]; omega) (by light_time)
      refine Ends.storeToThen (EDG + 1 + 5 * cnt + 2) (ROW : ℤ) ?_
        (by simp [frame, abs_le, Limits.Addr]; omega) (by light_time)
      refine Ends.storeToThen (EDG + 1 + 5 * cnt + 3) (POOL : ℤ) ?_
        (by simp [frame, abs_le, Limits.Addr]; omega) (by light_time)
      refine Ends.storeToThen (EDG + 1 + 5 * cnt + 4) ((OF + ZZ : ℕ) : ℤ) ?_
        (by simp [frame, abs_le, Limits.Addr]; omega) (by light_time)
      have hEt : sr2lkreEt g π ((v', j, ⟨ROW, hr1⟩, ⟨POOL, hp1⟩) : Sr2lcEdge numR numJ nP) =
          OF + ZZ := by
        have ht : g.tag POOL = l₂ := by rw [← hPOOL]; exact g.sr2lkrl_tag_recvPool h₂
        simp only [sr2lkreEt, ht, hOF]
        rw [← hZZ]
      refine Ends.setTo ((cnt + 1 : ℕ) : ℤ) ⟨by simp [frame, hRf], fun x hx => ?_,
        fun a ha1 ha2 => ?_⟩ (by simp [frame, abs_le]; omega) (by light_time)
      · rw [hRf] at hx
        cases hx
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Function.update_apply, hEt]
      · rw [hRf] at ha2
        simp only [Option.toList_some, List.length_singleton] at ha2
        show Function.update (Function.update (Function.update (Function.update
          (Function.update μ2 _ _) _ _) _ _) _ _) _ _ a = μ a
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), hkeep a ha1]
    · have hp1 : ¬ POOL < nP := by simpa [frame] using hc2
      rw [dif_neg (by tauto)] at hRf
      refine Ends.setTo (cnt : ℤ) ⟨by simp [frame, hRf], fun x hx => by simp [hRf] at hx,
        fun a ha1 _ => hkeep a ha1⟩ (by simp [frame] <;> omega) (by light_time)
  · have hr1 : ¬ ROW < numR := by simpa [frame] using hc1
    rw [dif_neg (by tauto)] at hRf
    refine Ends.setTo (cnt : ℤ) ⟨by simp [frame, hRf], fun x hx => by simp [hRf] at hx,
      fun a ha1 _ => hkeep a ha1⟩ (by simp [frame] <;> omega) (by light_time)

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
# Shared-rows 2.8532298: kind RAM library, the receivers of one donor (`ModSr2LayKindRamLibEdgesDon`)

Prefix `sr2lkre`. `sr2lkreDLoopBody`: the loop `λ₂ < 2^nK` over the receiver step
(ModSr2LayKindRamLibEdgesRecvK); it appends `sr2lkrlRecvs π g v' j` to the edge table
(`sr2lkreDLoop_meets`). `sr2lkreDonBody`: the enabled test, the bit arrays of `a₁` and `v'`, the
tag and the high parts, then the loop (`sr2lkreDon_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Prefixes of the receiver list -/

/-- The receivers with tag below `m`. -/
def sr2lkrePre {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (g : Sr2lvgPar) (v' : Fin numR)
    (j : Fin numJ) (m : ℕ) : List (Sr2lcEdge numR numJ nP) :=
  (List.range m).filterMap (sr2lkreRf π g v' j)

theorem sr2lkrePre_succ {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (g : Sr2lvgPar)
    (v' : Fin numR) (j : Fin numJ) (m : ℕ) :
    sr2lkrePre π g v' j (m + 1) = sr2lkrePre π g v' j m ++ (sr2lkreRf π g v' j m).toList := by
  unfold sr2lkrePre
  rw [List.range_succ, List.filterMap_append]
  cases h : sr2lkreRf π g v' j m <;> simp [h]

theorem sr2lkrePre_len_mono {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (g : Sr2lvgPar)
    (v' : Fin numR) (j : Fin numJ) {m n : ℕ} (h : m ≤ n) :
    (sr2lkrePre π g v' j m).length ≤ (sr2lkrePre π g v' j n).length := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [sr2lkrePre_succ, List.length_append]; omega

theorem sr2lkrePre_full {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (g : Sr2lvgPar)
    (v' : Fin numR) (j : Fin numJ) : sr2lkrePre π g v' j (2 ^ g.nK) = sr2lkrlRecvs π g v' j :=
  rfl

/-- Records `q < |l|` of a list at slots `c + q`. -/
def sr2lkreRecs (g : Sr2lvgPar) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (μ : ℕ → ℤ)
    (EDG c : ℕ) (l : List (Sr2lcEdge numR numJ nP)) : Prop :=
  ∀ q (hq : q < l.length), sr2lkreEdgeAt g π μ EDG (c + q) l[q]

theorem sr2lkreRecs_append {g : Sr2lvgPar} {numR numJ nP : ℕ} {π : Fin numJ → Fin nP}
    {μ : ℕ → ℤ} {EDG c : ℕ} {l l' : List (Sr2lcEdge numR numJ nP)}
    (h1 : sr2lkreRecs g π μ EDG c l) (h2 : sr2lkreRecs g π μ EDG (c + l.length) l') :
    sr2lkreRecs g π μ EDG c (l ++ l') := by
  intro q hq
  rw [List.length_append] at hq
  by_cases hq' : q < l.length
  · rw [List.getElem_append_left hq']; exact h1 q hq'
  · rw [List.getElem_append_right (by omega)]
    have := h2 (q - l.length) (by omega)
    rwa [show c + l.length + (q - l.length) = c + q by omega] at this

theorem sr2lkreRecs_congr {g : Sr2lvgPar} {numR numJ nP : ℕ} {π : Fin numJ → Fin nP}
    {μ μ' : ℕ → ℤ} {EDG c : ℕ} {l : List (Sr2lcEdge numR numJ nP)}
    (h : sr2lkreRecs g π μ EDG c l)
    (hk : ∀ a, EDG + 1 + 5 * c ≤ a → a < EDG + 1 + 5 * (c + l.length) → μ' a = μ a) :
    sr2lkreRecs g π μ' EDG c l := fun q hq =>
  sr2lkreEdgeAt_congr (h q hq) fun a h1 h2 => hk a (by omega) (by omega)

theorem sr2lkreRecs_opt {g : Sr2lvgPar} {numR numJ nP : ℕ} {π : Fin numJ → Fin nP}
    {μ : ℕ → ℤ} {EDG c : ℕ} {o : Option (Sr2lcEdge numR numJ nP)}
    (h : ∀ x, o = some x → sr2lkreEdgeAt g π μ EDG c x) : sr2lkreRecs g π μ EDG c o.toList := by
  intro q hq
  cases o with
  | none => simp at hq
  | some x =>
    simp only [Option.toList_some, List.length_singleton] at hq
    obtain rfl : q = 0 := by omega
    simpa using h x rfl


/-! ## 2. The loop over receiver tags -/

/-- Args `[λ₁, NF, FF, NO, SFT, SOT, RFT, ROT, nK, MF, HA, HV, AB, VB, POW, TMP, numR, nP, EDG,
cnt, v', j, OFFv, nT]`; counter `24`, accumulator `19` (the count). -/
def sr2lkreDLoopBody (iRecv : ℕ) : Stmt :=
  sr2lkreLoop 24 23 19 iRecv [v 24, v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11,
    v 12, v 13, v 14, v 15, v 16, v 17, v 18, v 19, v 20, v 21, v 22]

/-- Time of `sr2lkreDLoopBody`. -/
def sr2lkreDLoopT (g : Sr2lvgPar) : ℕ := ∑ _l₂ ∈ Finset.range (2 ^ g.nK), (sr2lkreRecvT g + 40) + 8

set_option maxHeartbeats 8000000 in
theorem sr2lkreDLoop_meets {lim : Limits} {P : Program} {p d iRecv iPass : ℕ}
    (hp : P[p]? = some (sr2lkreDLoopBody iRecv)) (hr : P[iRecv]? = some (sr2lkreRecvBody iPass))
    (hps : P[iPass]? = some sr2lkrePassBody)
    {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ} {nb Wb SFT SOT RFT ROT SIGT POW : ℕ}
    (G : Sr2lkreGeo lim g nb Wb SFT SOT RFT ROT SIGT POW)
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v' : Fin numR) (j : Fin numJ)
    {AB VB TMP OFFv EDG cnt : ℕ} {μ : ℕ → ℤ}
    (hR : ∀ μ'' : ℕ → ℤ, (∀ a, (a < TMP ∨ TMP + 8 ≤ a) → (a < EDG + 1 + 5 * cnt ∨
        EDG + 1 + 5 * (cnt + (sr2lkrlRecvs π g v' j).length) ≤ a) → μ'' a = μ a) →
      ∀ l₂ < 2 ^ g.nK, Sr2lkreRecvRd μ'' g sigOf nb Wb SFT SOT RFT ROT SIGT POW AB VB OFFv
        (g.tag (π j).val) l₂ v'.val (π j).val)
    (hnR : numR ≤ 2 ^ Wb) (hnP : nP ≤ 2 ^ Wb) (hAB : AB + Wb ≤ lim.space)
    (hVB : VB + Wb ≤ lim.space) (hT : TMP + 8 ≤ lim.space)
    (hTE : TMP + 8 ≤ EDG + 1 + 5 * cnt ∨ EDG + 1 + 5 * (cnt + (sr2lkrlRecvs π g v' j).length) ≤ TMP)
    (hE : EDG + 5 * (cnt + (sr2lkrlRecvs π g v' j).length) + 1 ≤ lim.space)
    (htr : g.trips.length ≤ lim.space) (hnTs : 2 ^ g.nK ≤ lim.space)
    (hOv : OFFv + 2 ^ g.nK ≤ lim.space) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(g.tag (π j).val : ℤ), (g.NF : ℤ), (g.FF : ℤ), (g.NO : ℤ),
        (SFT : ℤ), (SOT : ℤ), (RFT : ℤ), (ROT : ℤ), (g.nK : ℤ), (g.MF : ℤ),
        (((π j).val - (π j).val % 2 ^ (g.nK + g.FF + g.FO) : ℕ) : ℤ),
        ((v'.val - v'.val % 2 ^ (g.MF + g.MO) : ℕ) : ℤ), (AB : ℤ), (VB : ℤ), (POW : ℤ),
        (TMP : ℤ), (numR : ℤ), (nP : ℤ), (EDG : ℤ), (cnt : ℤ), (v'.val : ℤ), (j.val : ℤ),
        (OFFv : ℤ), ((2 ^ g.nK : ℕ) : ℤ)] μ (sr2lkreDLoopT g) fun r μ' =>
      r = ((cnt + (sr2lkrlRecvs π g v' j).length : ℕ) : ℤ) ∧
      sr2lkreRecs g π μ' EDG cnt (sr2lkrlRecvs π g v' j) ∧
      (∀ a, (a < TMP ∨ TMP + 8 ≤ a) → (a < EDG + 1 + 5 * cnt ∨
        EDG + 1 + 5 * (cnt + (sr2lkrlRecvs π g v' j).length) ≤ a) → μ' a = μ a) := by
  have hw2 := G.w2
  have hsw : (lim.space : ℤ) + 1 ≤ lim.word := by
    have : (1 : ℤ) ≤ ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    linarith
  have hpw := G.pw
  have hwb := G.wb
  have hnTw : ((2 ^ g.nK : ℕ) : ℤ) ≤ lim.word := by
    have : ((2 ^ g.nK : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hnTs
    linarith
  set L := sr2lkrlRecvs π g v' j with hL
  have hfull : sr2lkrePre π g v' j (2 ^ g.nK) = L := sr2lkrePre_full π g v' j
  have hlenle : ∀ m ≤ 2 ^ g.nK, (sr2lkrePre π g v' j m).length ≤ L.length := fun m h => by
    rw [← hfull]; exact sr2lkrePre_len_mono π g v' j h
  rw [← hfull]
  refine sr2lkreLoop_meets hp (by omega) (by omega) (by omega) (n := 2 ^ g.nK) (by simp [frame])
    (fun l₂ acc μ' => acc = ((cnt + (sr2lkrePre π g v' j l₂).length : ℕ) : ℤ) ∧
      sr2lkreRecs g π μ' EDG cnt (sr2lkrePre π g v' j l₂) ∧
      (∀ a, (a < TMP ∨ TMP + 8 ≤ a) → (a < EDG + 1 + 5 * cnt ∨
        EDG + 1 + 5 * (cnt + (sr2lkrePre π g v' j l₂).length) ≤ a) → μ' a = μ a))
    (fun l₂ acc => [(l₂ : ℤ), (g.tag (π j).val : ℤ), (g.NF : ℤ), (g.FF : ℤ), (g.NO : ℤ),
        (SFT : ℤ), (SOT : ℤ), (RFT : ℤ), (ROT : ℤ), (g.nK : ℤ), (g.MF : ℤ),
        (((π j).val - (π j).val % 2 ^ (g.nK + g.FF + g.FO) : ℕ) : ℤ),
        ((v'.val - v'.val % 2 ^ (g.MF + g.MO) : ℕ) : ℤ), (AB : ℤ), (VB : ℤ), (POW : ℤ),
        (TMP : ℤ), (numR : ℤ), (nP : ℤ), (EDG : ℤ), acc, (v'.val : ℤ), (j.val : ℤ),
        (OFFv : ℤ)])
    (fun _ => sr2lkreRecvT g) ?_ ⟨by simp [frame, sr2lkrePre], fun q hq => by
      simp [sr2lkrePre] at hq, fun _ _ _ => rfl⟩ ?_ (by omega) hnTw ?_
  · intro l₂ acc μ' _ _
    refine ⟨fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
    · simp [sr2lkreLoopL, frame]
  · rintro l₂ hl₂ acc μ' ⟨rfl, hI2, hI3⟩
    have hsucc := sr2lkrePre_succ π g v' j l₂
    have hle1 := hlenle (l₂ + 1) (by omega)
    rw [hsucc, List.length_append] at hle1
    have hk : ∀ μ'' : ℕ → ℤ, (∀ a, (a < TMP ∨ TMP + 8 ≤ a) → μ'' a = μ' a) →
        Sr2lkreRecvRd μ'' g sigOf nb Wb SFT SOT RFT ROT SIGT POW AB VB OFFv
          (g.tag (π j).val) l₂ v'.val (π j).val := by
      intro μ'' h''
      refine hR μ'' (fun a ha1 ha2 => ?_) l₂ hl₂
      rw [h'' a ha1, hI3 a ha1 ?_]
      have := hlenle l₂ (by omega)
      omega
    have hE' : ∀ x, sr2lkreRf π g v' j l₂ = some x →
        EDG + 5 * (cnt + (sr2lkrePre π g v' j l₂).length) + 6 ≤ lim.space := by
      intro x hx
      rw [hx] at hle1
      simp only [Option.toList_some, List.length_singleton] at hle1
      omega
    refine (sr2lkreRecv_meets hr hps G π v' j hl₂ hk hnR hnP hAB hVB hT hE'
      htr (by have := hlenle l₂ (by omega); omega)
      hOv (by omega)).mono le_rfl ?_
    rintro r μ'' ⟨hr', hx, hkeep⟩
    refine ⟨?_, ?_, fun a ha1 ha2 => ?_⟩
    · rw [hr', hsucc, List.length_append, Nat.add_assoc]
    · rw [hsucc]
      refine sr2lkreRecs_append (sr2lkreRecs_congr hI2 fun a h1 h2 => ?_) (sr2lkreRecs_opt hx)
      · have := hlenle l₂ (by omega)
        rw [hkeep a (by omega) (by omega)]
    · rw [hsucc, List.length_append] at ha2
      rw [hkeep a ha1 (by omega), hI3 a ha1 (by omega)]
  · unfold sr2lkreDLoopT
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    exact Nat.add_le_add_right (Finset.sum_le_sum fun i _ => by omega) _


/-! ## 3. One donor -/

/-- The tables the receiver steps read: the geometry block and the offset table. -/
def Sr2lkreTabRd (μ : ℕ → ℤ) (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ)
    (nb Wb SFT SOT RFT ROT SIGT POW OFF : ℕ) : Prop :=
  Sr2lkreRd μ g sigOf nb Wb SFT SOT RFT ROT SIGT POW ∧
  ∀ l₁ < 2 ^ g.nK, ∀ l₂ < 2 ^ g.nK, μ (OFF + l₁ * 2 ^ g.nK + l₂) = (g.sr2lkrlTripOff l₁ l₂ : ℤ)

/-- Args `[v', j, cnt, numJ, LOFF, PA, numR, nP, nK, NF, FF, NO, FO, SFT, SOT, RFT, ROT, OFF,
POW, Wb, AB, VB, TMP, EDG, MF, MO, nT]`; locals `27 a₁, 28 λ₁, 29, 30` (low parts), `31`
(ignored). The donor `(v', j)` is enabled iff `LOFF[v'·numJ + j] < LOFF[v'·numJ + j + 1]`;
`a₁ = PA[j]`. Returns the new count. -/
def sr2lkreDonBody (iBits iLow iDL : ℕ) : Stmt :=
  .ite (M (v 4 +' v 0 *' v 3 +' v 1) <' M (v 4 +' v 0 *' v 3 +' v 1 +' k 1))
    (.set 27 (M (v 5 +' v 1)) ;;
     .call iBits [v 27, v 19, v 18, v 20] 31 ;;
     .call iBits [v 0, v 19, v 18, v 21] 31 ;;
     .call iLow [v 20, v 8, v 18] 28 ;;
     .call iLow [v 20, v 8 +' v 10 +' v 12, v 18] 29 ;;
     .call iLow [v 21, v 24 +' v 25, v 18] 30 ;;
     .call iDL [v 28, v 9, v 10, v 11, v 13, v 14, v 15, v 16, v 8, v 24, v 27 -' v 29,
       v 0 -' v 30, v 20, v 21, v 18, v 22, v 6, v 7, v 23, v 2, v 0, v 1, v 17 +' v 28 *' v 26,
       v 26] 0)
    (.set 0 (v 2))

/-- Time of `sr2lkreDonBody`. -/
def sr2lkreDonT (g : Sr2lvgPar) (Wb : ℕ) : ℕ :=
  2 * sr2lkreBitsT Wb + sr2lkreLowT g.nK + sr2lkreLowT (g.nK + g.FF + g.FO) +
    sr2lkreLowT (g.MF + g.MO) + sr2lkreDLoopT g + 200

/-- The donor's receivers, if it is enabled. -/
def sr2lkreDL {numR numJ nP : ℕ} (en : Prop) [Decidable en] (π : Fin numJ → Fin nP)
    (g : Sr2lvgPar) (v' : Fin numR) (j : Fin numJ) : List (Sr2lcEdge numR numJ nP) :=
  if en then sr2lkrlRecvs π g v' j else []

theorem sr2lkre_FF_le {g : Sr2lvgPar} (hok : g.OK) : g.FF ≤ g.NF ∧ g.FO ≤ g.NO := by
  obtain ⟨hS, hc, hS', hc'⟩ := hok 0
  exact ⟨by rw [← hc]; exact (Finset.card_le_card hS).trans (by simp),
    by rw [← hc']; exact (Finset.card_le_card hS').trans (by simp)⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **One donor.** -/
theorem sr2lkreDon_meets {lim : Limits} {P : Program} {p d iBits iLow iDL iRecv iPass : ℕ}
    (hp : P[p]? = some (sr2lkreDonBody iBits iLow iDL)) (hb : P[iBits]? = some sr2lkreBitsBody)
    (hl : P[iLow]? = some sr2lkreLowBody) (hdl : P[iDL]? = some (sr2lkreDLoopBody iRecv))
    (hr : P[iRecv]? = some (sr2lkreRecvBody iPass)) (hps : P[iPass]? = some sr2lkrePassBody)
    {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ} {nb Wb SFT SOT RFT ROT SIGT POW OFF : ℕ}
    (G : Sr2lkreGeo lim g nb Wb SFT SOT RFT ROT SIGT POW)
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v' : Fin numR) (j : Fin numJ)
    (en : Prop) [Decidable en] {LOFF PA AB EDG cnt : ℕ} {μ : ℕ → ℤ}
    (hen : en ↔ μ (LOFF + v'.val * numJ + j.val) < μ (LOFF + v'.val * numJ + j.val + 1))
    (hLs : LOFF + v'.val * numJ + j.val + 1 < lim.space)
    (hPA : μ (PA + j.val) = ((π j).val : ℤ)) (hPs : PA + j.val < lim.space)
    (hR : ∀ μ'' : ℕ → ℤ, (∀ a, (a < AB ∨ AB + 2 * Wb + 8 ≤ a) → (a < EDG + 1 + 5 * cnt ∨
        EDG + 1 + 5 * (cnt + (sr2lkreDL en π g v' j).length) ≤ a) → μ'' a = μ a) →
      Sr2lkreTabRd μ'' g sigOf nb Wb SFT SOT RFT ROT SIGT POW OFF)
    (hPS : POW + (2 * Wb + 3) ≤ AB ∨ AB + 2 * Wb + 8 ≤ POW)
    (hSE : AB + 2 * Wb + 8 ≤ EDG + 1 + 5 * cnt ∨
      EDG + 1 + 5 * (cnt + (sr2lkreDL en π g v' j).length) ≤ AB)
    (hnR : numR ≤ 2 ^ Wb) (hnP : nP ≤ 2 ^ Wb) (hAB : AB + 2 * Wb + 8 ≤ lim.space)
    (hE : EDG + 5 * (cnt + (sr2lkreDL en π g v' j).length) + 1 ≤ lim.space)
    (htr : g.trips.length ≤ lim.space) (hOs : OFF + 2 ^ g.nK * 2 ^ g.nK ≤ lim.space)
    (hd : d + 3 < lim.depth) :
    Meets lim P p d [(v'.val : ℤ), (j.val : ℤ), (cnt : ℤ), (numJ : ℤ), (LOFF : ℤ), (PA : ℤ),
        (numR : ℤ), (nP : ℤ), (g.nK : ℤ), (g.NF : ℤ), (g.FF : ℤ), (g.NO : ℤ), (g.FO : ℤ),
        (SFT : ℤ), (SOT : ℤ), (RFT : ℤ), (ROT : ℤ), (OFF : ℤ), (POW : ℤ), (Wb : ℤ), (AB : ℤ),
        ((AB + Wb : ℕ) : ℤ), ((AB + 2 * Wb : ℕ) : ℤ), (EDG : ℤ), (g.MF : ℤ), (g.MO : ℤ),
        ((2 ^ g.nK : ℕ) : ℤ)] μ (sr2lkreDonT g Wb) fun r μ' =>
      r = ((cnt + (sr2lkreDL en π g v' j).length : ℕ) : ℤ) ∧
      sr2lkreRecs g π μ' EDG cnt (sr2lkreDL en π g v' j) ∧
      (∀ a, (a < AB ∨ AB + 2 * Wb + 8 ≤ a) → (a < EDG + 1 + 5 * cnt ∨
        EDG + 1 + 5 * (cnt + (sr2lkreDL en π g v' j).length) ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lkreDonBody sr2lkreDonT
  have hsp0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hw2 := G.w2
  have hok := G.ok
  have hwb := G.wb
  have hpw := G.pw
  have hsw : (lim.space : ℤ) + 1 ≤ lim.word := by
    have : (1 : ℤ) ≤ ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    linarith
  obtain ⟨hFF, hFO⟩ := sr2lkre_FF_le hok
  have hMF : g.MF ≤ g.NF := Nat.sub_le _ _
  have hMO : g.MO ≤ g.NO := Nat.sub_le _ _
  have hWw : ∀ K ≤ Wb, ((2 ^ K : ℕ) : ℤ) + lim.space ≤ lim.word := fun K hK => by
    have : ((2 ^ K : ℕ) : ℤ) ≤ ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) := sr2lkre_pow_le (by omega)
    linarith
  have hnT1 : 2 ^ g.nK ≤ 2 ^ g.nK * 2 ^ g.nK := Nat.le_mul_of_pos_left _ (by positivity)
  have H0 := hR μ fun _ _ _ => rfl
  have hLw : (LOFF : ℤ) + (v'.val : ℤ) * (numJ : ℤ) + (j.val : ℤ) + 1 < lim.space := by
    exact_mod_cast hLs
  have ht1 : ((LOFF : ℤ) + (v'.val : ℤ) * (numJ : ℤ) + (j.val : ℤ)).toNat =
      LOFF + v'.val * numJ + j.val := by
    rw [show (LOFF : ℤ) + (v'.val : ℤ) * (numJ : ℤ) + (j.val : ℤ) =
      ((LOFF + v'.val * numJ + j.val : ℕ) : ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  have ht2 : ((LOFF : ℤ) + (v'.val : ℤ) * (numJ : ℤ) + (j.val : ℤ) + 1).toNat =
      LOFF + v'.val * numJ + j.val + 1 := by
    rw [show (LOFF : ℤ) + (v'.val : ℤ) * (numJ : ℤ) + (j.val : ℤ) + 1 =
      ((LOFF + v'.val * numJ + j.val + 1 : ℕ) : ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  have hvj : (0 : ℤ) ≤ (v'.val : ℤ) * numJ := by positivity
  refine Ends.iteLast (fun hc => ?_) (fun hc => ?_)
    (by simp [frame, abs_le, -abs_mul, Limits.Addr]; omega) (by light_time)
  swap
  · have hn : ¬ en := by
      rw [hen]; simpa [frame, ht1, ht2] using hc
    have hDL : sr2lkreDL en π g v' j = [] := by simp [sr2lkreDL, hn]
    refine Ends.setTo (cnt : ℤ) ⟨by simp [frame, hDL], by simp [hDL, sr2lkreRecs],
      fun a _ _ => rfl⟩ (by simp [frame] <;> omega) (by light_time)
  have hy : en := by
    rw [hen]; simpa [frame, ht1, ht2] using hc
  have hDL : sr2lkreDL en π g v' j = sr2lkrlRecvs π g v' j := by simp [sr2lkreDL, hy]
  rw [hDL] at hR hSE hE ⊢
  have hPw : ((PA + j.val : ℕ) : ℤ) < lim.space := by exact_mod_cast hPs
  refine Ends.setToThen (((π j).val : ℕ) : ℤ) ?_
    (by simp [frame, abs_le, Limits.Addr, sr2lkreLow_toNat, hPA]; push_cast at hPw; omega)
    (by light_time)
  have ha₁ : (π j).val < 2 ^ Wb := by have := (π j).2; omega
  have hv' : v'.val < 2 ^ Wb := by have := v'.2; omega
  have hpowW : ∀ b < Wb, μ (POW + b) = ((2 ^ b : ℕ) : ℤ) := fun b hb => H0.1.2.2.1 b (by omega)
  refine Ends.callToThen (sr2lkreBits_meets (x := (π j).val) (OUT := AB) hb ha₁ hpowW
    (by omega) (by omega) (by omega) (hWw Wb le_rfl)) (fun r1 μ1 ⟨_, a1, k1⟩ => ?_)
    (by simp [frame]) (by omega) (by light_time)
  have H1 := hR μ1 fun a h1 _ => k1 a (by omega)
  have hpow1 : ∀ b < Wb, μ1 (POW + b) = ((2 ^ b : ℕ) : ℤ) := fun b hb => H1.1.2.2.1 b (by omega)
  refine Ends.callToThen (sr2lkreBits_meets (x := v'.val) (OUT := AB + Wb) hb hv' hpow1
    (by omega) (by omega) (by omega) (hWw Wb le_rfl)) (fun r2 μ2 ⟨_, a2, k2⟩ => ?_)
    (by simp [frame]) (by omega) (by light_time)
  have hk2 : ∀ a, (a < AB ∨ AB + 2 * Wb ≤ a) → μ2 a = μ a := fun a ha => by
    rw [k2 a (by omega), k1 a (by omega)]
  have a1' : ∀ b < Wb, μ2 (AB + b) = sr2lkreB ((π j).val.testBit b) := fun b hb => by
    rw [k2 _ (by omega)]; exact a1 b hb
  have H2 := hR μ2 fun a h1 _ => hk2 a (by omega)
  have hpow2 : ∀ b < Wb, μ2 (POW + b) = ((2 ^ b : ℕ) : ℤ) := fun b hb => H2.1.2.2.1 b (by omega)
  refine Ends.callToThen (sr2lkreLow_meets (x := (π j).val) (K := g.nK) hl
    (fun b hb => a1' b (by omega)) (fun b hb => hpow2 b (by omega)) (by omega) (by omega)
    (hWw _ (by omega))) (fun r3 μ3 ⟨hr3, e3⟩ => ?_) (by simp [frame]) (by omega) (by light_time)
  subst μ3
  refine Ends.callToThen (sr2lkreLow_meets (x := (π j).val) (K := g.nK + g.FF + g.FO) hl
    (fun b hb => a1' b (by omega)) (fun b hb => hpow2 b (by omega)) (by omega) (by omega)
    (hWw _ (by omega))) (fun r4 μ4 ⟨hr4, e4⟩ => ?_)
    (by simp [frame, abs_le]; omega) (by omega) (by light_time)
  subst μ4
  refine Ends.callToThen (sr2lkreLow_meets (x := v'.val) (K := g.MF + g.MO) hl
    (fun b hb => a2 b (by omega)) (fun b hb => hpow2 b (by omega)) (by omega) (by omega)
    (hWw _ (by omega))) (fun r5 μ5 ⟨hr5, e5⟩ => ?_)
    (by simp [frame, abs_le]; omega) (by omega) (by light_time)
  have hr3' : r3 = ((g.tag (π j).val : ℕ) : ℤ) := hr3
  subst μ5 hr3' hr4 hr5
  -- the receiver loop
  have hlam : (π j).val % 2 ^ g.nK = g.tag (π j).val := rfl
  have hlamlt : g.tag (π j).val < 2 ^ g.nK := Nat.mod_lt _ (by positivity)
  have hrowle : g.tag (π j).val * 2 ^ g.nK + 2 ^ g.nK ≤ 2 ^ g.nK * 2 ^ g.nK := by
    have := Nat.mul_le_mul_right (2 ^ g.nK) (show g.tag (π j).val + 1 ≤ 2 ^ g.nK by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hDLm := sr2lkreDLoop_meets (d := d + 1) (cnt := cnt) (OFFv := OFF + g.tag (π j).val * 2 ^ g.nK)
    (AB := AB) (VB := AB + Wb) (TMP := AB + 2 * Wb) (sigOf := sigOf) (μ := μ2) hdl hr hps G π v' j
    (fun μ'' h'' l₂ hl₂ => by
      have HT := hR μ'' fun a h1 h2 => by
        rw [h'' a (by omega) h2, hk2 a (by omega)]
      refine ⟨HT.1, fun b hb => ?_, fun b hb => ?_, ?_⟩
      · rw [h'' _ (by omega) (by omega)]; exact a1' b hb
      · rw [h'' _ (by omega) (by omega)]; exact a2 b hb
      · exact HT.2 _ hlamlt l₂ hl₂)
    hnR hnP (by omega) (by omega) (by omega) (by rcases hSE with h | h <;> omega) hE htr (by omega) (by omega) (by omega)
  have hsub1 : ((((π j).val - (π j).val % 2 ^ (g.nK + g.FF + g.FO) : ℕ)) : ℤ) =
      ((π j).val : ℤ) - (((π j).val % 2 ^ (g.nK + g.FF + g.FO) : ℕ) : ℤ) := by
    rw [Nat.cast_sub (Nat.mod_le _ _)]
  have hsub2 : (((v'.val - v'.val % 2 ^ (g.MF + g.MO) : ℕ)) : ℤ) =
      (v'.val : ℤ) - ((v'.val % 2 ^ (g.MF + g.MO) : ℕ) : ℤ) := by
    rw [Nat.cast_sub (Nat.mod_le _ _)]
  have hm1 := Nat.mod_le (π j).val (2 ^ (g.nK + g.FF + g.FO))
  have hm2 := Nat.mod_le v'.val (2 ^ (g.MF + g.MO))
  have hOFw : (OFF : ℤ) + (g.tag (π j).val : ℤ) * ((2 ^ g.nK : ℕ) : ℤ) +
      ((2 ^ g.nK : ℕ) : ℤ) ≤ lim.space := by
    have : OFF + g.tag (π j).val * 2 ^ g.nK + 2 ^ g.nK ≤ lim.space := by omega
    exact_mod_cast this
  have hlam0 : (0 : ℤ) ≤ (g.tag (π j).val : ℤ) * ((2 ^ g.nK : ℕ) : ℤ) := by positivity
  have ha1Z : (((π j).val : ℕ) : ℤ) < ((2 ^ Wb : ℕ) : ℤ) := by exact_mod_cast ha₁
  have hv1Z : ((v'.val : ℕ) : ℤ) < ((2 ^ Wb : ℕ) : ℤ) := by exact_mod_cast hv'
  have hWZ := hWw Wb le_rfl
  have hm1Z : ((((π j).val % 2 ^ (g.nK + g.FF + g.FO) : ℕ)) : ℤ) ≤ (π j).val := by
    exact_mod_cast hm1
  have hm2Z : (((v'.val % 2 ^ (g.MF + g.MO) : ℕ)) : ℤ) ≤ v'.val := by exact_mod_cast hm2
  have hm1N : (0 : ℤ) ≤ ((((π j).val % 2 ^ (g.nK + g.FF + g.FO) : ℕ)) : ℤ) := Nat.cast_nonneg _
  have hm2N : (0 : ℤ) ≤ (((v'.val % 2 ^ (g.MF + g.MO) : ℕ)) : ℤ) := Nat.cast_nonneg _
  push_cast at hOFw hlam0 ha1Z hv1Z hWZ hm1Z hm2Z hm1N hm2N
  refine Ends.callTo hDLm ?_ ⟨by
      simp [frame, abs_le, -abs_mul]
      have e1 : (0 : ℤ) ≤ ((π j).val : ℤ) % 2 ^ (g.nK + g.FF + g.FO) :=
        Int.emod_nonneg _ (by positivity)
      have e2 : ((π j).val : ℤ) % 2 ^ (g.nK + g.FF + g.FO) ≤ (π j).val := by exact_mod_cast hm1
      have e3 : (0 : ℤ) ≤ (v'.val : ℤ) % 2 ^ (g.MF + g.MO) := Int.emod_nonneg _ (by positivity)
      have e4 : (v'.val : ℤ) % 2 ^ (g.MF + g.MO) ≤ v'.val := by exact_mod_cast hm2
      have e5 : (0 : ℤ) ≤ (2 : ℤ) ^ g.nK := by positivity
      generalize ((π j).val : ℤ) % 2 ^ (g.nK + g.FF + g.FO) = M1 at *
      generalize (v'.val : ℤ) % 2 ^ (g.MF + g.MO) = M2 at *
      generalize (2 : ℤ) ^ g.nK = Q at *
      omega,
    by simp [frame, hsub1, hsub2]⟩ (by omega) (by light_time)
  rintro r μ' ⟨h1, h2, h3⟩
  refine ⟨by simp [frame, h1], h2, fun a ha1 ha2 => ?_⟩
  show μ' a = μ a
  rw [h3 a (by omega) ha2, hk2 a (by omega)]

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
# Shared-rows 2.8532298: kind RAM library, the donor loops (`ModSr2LayKindRamLibEdgesRows`)

Prefix `sr2lkre`. `sr2lkreDRowBody`: the loop `j < numJ` over the donor step (ModSr2LayKindRamLibEdgesDon)
for one row `v'` (`sr2lkreDRow_meets`); `sr2lkreDAllBody`: the loop `v' < numR` over the rows
(`sr2lkreDAll_meets`). The edges come out in the order of `sr2lkrlEdgeList` when the enabled
predicate is `(inst.L v' j).Nonempty`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Prefixes -/

theorem sr2lkre_take_fin {n m : ℕ} (h : m < n) :
    (List.finRange n).take (m + 1) = (List.finRange n).take m ++ [⟨m, h⟩] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using h)]
  simp

theorem sr2lkre_take_split {α : Type*} (l : List α) {m n : ℕ} (h : m ≤ n) :
    l.take n = l.take m ++ (l.take n).drop m := by
  conv_lhs => rw [← List.take_append_drop m (l.take n)]
  rw [List.take_take, Nat.min_eq_left h]

/-- The edges of the first `m` donors of row `v'`. -/
def sr2lkreRowL {numR numJ nP : ℕ} (en : Fin numR → Fin numJ → Prop)
    [∀ v j, Decidable (en v j)] (π : Fin numJ → Fin nP) (g : Sr2lvgPar) (v' : Fin numR)
    (m : ℕ) : List (Sr2lcEdge numR numJ nP) :=
  ((List.finRange numJ).take m).flatMap fun j => sr2lkreDL (en v' j) π g v' j

/-- The edges of the first `m` rows. -/
def sr2lkreAllL {numR numJ nP : ℕ} (en : Fin numR → Fin numJ → Prop)
    [∀ v j, Decidable (en v j)] (π : Fin numJ → Fin nP) (g : Sr2lvgPar) (m : ℕ) :
    List (Sr2lcEdge numR numJ nP) :=
  ((List.finRange numR).take m).flatMap fun v' => sr2lkreRowL en π g v' numJ

section
variable {numR numJ nP : ℕ} (en : Fin numR → Fin numJ → Prop) [∀ v j, Decidable (en v j)]
  (π : Fin numJ → Fin nP) (g : Sr2lvgPar)

theorem sr2lkreRowL_succ (v' : Fin numR) {m : ℕ} (h : m < numJ) :
    sr2lkreRowL en π g v' (m + 1) =
      sr2lkreRowL en π g v' m ++ sr2lkreDL (en v' ⟨m, h⟩) π g v' ⟨m, h⟩ := by
  unfold sr2lkreRowL; rw [sr2lkre_take_fin h, List.flatMap_append]; simp

theorem sr2lkreRowL_le (v' : Fin numR) {m n : ℕ} (h : m ≤ n) :
    (sr2lkreRowL en π g v' m).length ≤ (sr2lkreRowL en π g v' n).length := by
  unfold sr2lkreRowL
  rw [sr2lkre_take_split (List.finRange numJ) h, List.flatMap_append, List.length_append]
  omega

theorem sr2lkreAllL_succ {m : ℕ} (h : m < numR) :
    sr2lkreAllL en π g (m + 1) = sr2lkreAllL en π g m ++ sr2lkreRowL en π g ⟨m, h⟩ numJ := by
  unfold sr2lkreAllL; rw [sr2lkre_take_fin h, List.flatMap_append]; simp

theorem sr2lkreAllL_le {m n : ℕ} (h : m ≤ n) :
    (sr2lkreAllL en π g m).length ≤ (sr2lkreAllL en π g n).length := by
  unfold sr2lkreAllL
  rw [sr2lkre_take_split (List.finRange numR) h, List.flatMap_append, List.length_append]
  omega

theorem sr2lkreAllL_edges {numI w : ℕ} (inst : SrListInst numR numI numJ w) :
    sr2lkreAllL (fun v' j => (inst.L v' j).Nonempty) π g numR = sr2lkrlEdgeList inst π g := by
  unfold sr2lkreAllL sr2lkreRowL sr2lkrlEdgeList sr2lkreDL
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)]

end

/-- What the donor loops read: the tables, the enabled test and the pool words. -/
def Sr2lkreInRd {numR numJ nP : ℕ} (μ : ℕ → ℤ) (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ)
    (nb Wb SFT SOT RFT ROT SIGT POW OFF : ℕ) (en : Fin numR → Fin numJ → Prop)
    (π : Fin numJ → Fin nP) (LOFF PA : ℕ) : Prop :=
  Sr2lkreTabRd μ g sigOf nb Wb SFT SOT RFT ROT SIGT POW OFF ∧
  (∀ v' : Fin numR, ∀ j : Fin numJ,
    en v' j ↔ μ (LOFF + v'.val * numJ + j.val) < μ (LOFF + v'.val * numJ + j.val + 1)) ∧
  ∀ j : Fin numJ, μ (PA + j.val) = ((π j).val : ℤ)

theorem sr2lkre_rowcol {numR numJ v j : ℕ} (hv : v < numR) (hj : j < numJ) :
    v * numJ + j + 1 ≤ numR * numJ := by
  have := Nat.mul_le_mul_right numJ (show v + 1 ≤ numR by omega)
  rw [Nat.add_mul, one_mul] at this; omega

/-! ## 2. One row -/

/-- Args `[v', cnt, numJ, LOFF, PA, numR, nP, nK, NF, FF, NO, FO, SFT, SOT, RFT, ROT, OFF, POW,
Wb, AB, VB, TMP, EDG, MF, MO, nT]`; counter `26`, accumulator `1`. -/
def sr2lkreDRowBody (iDon : ℕ) : Stmt :=
  sr2lkreLoop 26 2 1 iDon [v 0, v 26, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11,
    v 12, v 13, v 14, v 15, v 16, v 17, v 18, v 19, v 20, v 21, v 22, v 23, v 24, v 25]

/-- Time of `sr2lkreDRowBody`. -/
def sr2lkreDRowT (g : Sr2lvgPar) (Wb numJ : ℕ) : ℕ :=
  ∑ _j ∈ Finset.range numJ, (sr2lkreDonT g Wb + 50) + 8

set_option maxHeartbeats 16000000 in
theorem sr2lkreDRow_meets {lim : Limits} {P : Program}
    {p d iDon iBits iLow iDL iRecv iPass : ℕ}
    (hp : P[p]? = some (sr2lkreDRowBody iDon))
    (hdon : P[iDon]? = some (sr2lkreDonBody iBits iLow iDL))
    (hb : P[iBits]? = some sr2lkreBitsBody)
    (hl : P[iLow]? = some sr2lkreLowBody) (hdl : P[iDL]? = some (sr2lkreDLoopBody iRecv))
    (hr : P[iRecv]? = some (sr2lkreRecvBody iPass)) (hps : P[iPass]? = some sr2lkrePassBody)
    {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ} {nb Wb SFT SOT RFT ROT SIGT POW OFF : ℕ}
    (G : Sr2lkreGeo lim g nb Wb SFT SOT RFT ROT SIGT POW)
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v' : Fin numR)
    (en : Fin numR → Fin numJ → Prop) [∀ v j, Decidable (en v j)]
    {LOFF PA AB EDG cnt : ℕ} {μ : ℕ → ℤ}
    (hR : ∀ μ'' : ℕ → ℤ, (∀ a, (a < AB ∨ AB + 2 * Wb + 8 ≤ a) → (a < EDG + 1 + 5 * cnt ∨
        EDG + 1 + 5 * (cnt + (sr2lkreRowL en π g v' numJ).length) ≤ a) → μ'' a = μ a) →
      Sr2lkreInRd μ'' g sigOf nb Wb SFT SOT RFT ROT SIGT POW OFF en π LOFF PA)
    (hLs : LOFF + numR * numJ < lim.space) (hPs : PA + numJ ≤ lim.space)
    (hPS : POW + (2 * Wb + 3) ≤ AB ∨ AB + 2 * Wb + 8 ≤ POW)
    (hSE : EDG + 1 + 5 * (cnt + (sr2lkreRowL en π g v' numJ).length) ≤ AB)
    (hnR : numR ≤ 2 ^ Wb) (hnP : nP ≤ 2 ^ Wb) (hAB : AB + 2 * Wb + 8 ≤ lim.space)
    (htr : g.trips.length ≤ lim.space) (hOs : OFF + 2 ^ g.nK * 2 ^ g.nK ≤ lim.space)
    (hd : d + 4 < lim.depth) :
    Meets lim P p d [(v'.val : ℤ), (cnt : ℤ), (numJ : ℤ), (LOFF : ℤ), (PA : ℤ),
        (numR : ℤ), (nP : ℤ), (g.nK : ℤ), (g.NF : ℤ), (g.FF : ℤ), (g.NO : ℤ), (g.FO : ℤ),
        (SFT : ℤ), (SOT : ℤ), (RFT : ℤ), (ROT : ℤ), (OFF : ℤ), (POW : ℤ), (Wb : ℤ), (AB : ℤ),
        ((AB + Wb : ℕ) : ℤ), ((AB + 2 * Wb : ℕ) : ℤ), (EDG : ℤ), (g.MF : ℤ), (g.MO : ℤ),
        ((2 ^ g.nK : ℕ) : ℤ)] μ (sr2lkreDRowT g Wb numJ) fun r μ' =>
      r = ((cnt + (sr2lkreRowL en π g v' numJ).length : ℕ) : ℤ) ∧
      sr2lkreRecs g π μ' EDG cnt (sr2lkreRowL en π g v' numJ) ∧
      (∀ a, (a < AB ∨ AB + 2 * Wb + 8 ≤ a) → (a < EDG + 1 + 5 * cnt ∨
        EDG + 1 + 5 * (cnt + (sr2lkreRowL en π g v' numJ).length) ≤ a) → μ' a = μ a) := by
  have hw2 := G.w2
  have hsw : (lim.space : ℤ) + 1 ≤ lim.word := by
    have : (1 : ℤ) ≤ ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    linarith
  have hnJw : (numJ : ℤ) ≤ lim.word := by
    have : (numJ : ℤ) ≤ lim.space := by exact_mod_cast (show numJ ≤ lim.space by omega)
    linarith
  have hlenle : ∀ m ≤ numJ, (sr2lkreRowL en π g v' m).length ≤
      (sr2lkreRowL en π g v' numJ).length := fun m h => sr2lkreRowL_le en π g v' h
  have h0 : sr2lkreRowL en π g v' 0 = [] := by simp [sr2lkreRowL]
  refine sr2lkreLoop_meets hp (by omega) (by omega) (by omega) (n := numJ) (by simp [frame])
    (fun m acc μ' => acc = ((cnt + (sr2lkreRowL en π g v' m).length : ℕ) : ℤ) ∧
      sr2lkreRecs g π μ' EDG cnt (sr2lkreRowL en π g v' m) ∧
      (∀ a, (a < AB ∨ AB + 2 * Wb + 8 ≤ a) → (a < EDG + 1 + 5 * cnt ∨
        EDG + 1 + 5 * (cnt + (sr2lkreRowL en π g v' m).length) ≤ a) → μ' a = μ a))
    (fun m acc => [(v'.val : ℤ), (m : ℤ), acc, (numJ : ℤ), (LOFF : ℤ), (PA : ℤ),
        (numR : ℤ), (nP : ℤ), (g.nK : ℤ), (g.NF : ℤ), (g.FF : ℤ), (g.NO : ℤ), (g.FO : ℤ),
        (SFT : ℤ), (SOT : ℤ), (RFT : ℤ), (ROT : ℤ), (OFF : ℤ), (POW : ℤ), (Wb : ℤ), (AB : ℤ),
        ((AB + Wb : ℕ) : ℤ), ((AB + 2 * Wb : ℕ) : ℤ), (EDG : ℤ), (g.MF : ℤ), (g.MO : ℤ),
        ((2 ^ g.nK : ℕ) : ℤ)])
    (fun _ => sr2lkreDonT g Wb) ?_ ⟨by simp [frame, h0], by simp [h0, sr2lkreRecs],
      fun _ _ _ => rfl⟩ ?_ (by omega) hnJw ?_
  · intro m acc μ' _ _
    refine ⟨fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
    · simp [sr2lkreLoopL, frame]
  · rintro m hm acc μ' ⟨rfl, hI2, hI3⟩
    have hsucc := sr2lkreRowL_succ en π g v' hm
    have hle1 := hlenle (m + 1) (by omega)
    rw [hsucc, List.length_append] at hle1
    have HI := hR μ' fun a h1 h2 => hI3 a h1 (by have := hlenle m hm.le; omega)
    obtain ⟨-, hen, hPA⟩ := HI
    have hrc := sr2lkre_rowcol v'.2 hm
    refine (sr2lkreDon_meets (cnt := cnt + (sr2lkreRowL en π g v' m).length) (OFF := OFF)
      hdon hb hl hdl hr hps G π v' ⟨m, hm⟩ (en v' ⟨m, hm⟩) (hen v' ⟨m, hm⟩) (by simp; omega)
      (hPA ⟨m, hm⟩) (by simp; omega) (fun μ'' h'' => (hR μ'' fun a h1 h2 => by
        rw [h'' a h1 (by omega), hI3 a h1 (by have := hlenle m hm.le; omega)]).1)
      hPS (Or.inr (by omega)) hnR hnP hAB (by have := G.pw; omega) htr hOs
      (by omega)).mono le_rfl ?_
    rintro r μ'' ⟨hr', hx, hkeep⟩
    refine ⟨?_, ?_, fun a ha1 ha2 => ?_⟩
    · rw [hr', hsucc, List.length_append, Nat.add_assoc]
    · rw [hsucc]
      exact sr2lkreRecs_append (sr2lkreRecs_congr hI2 fun a h1 h2 => hkeep a (by omega) (by omega))
        hx
    · rw [hsucc, List.length_append] at ha2
      rw [hkeep a ha1 (by omega), hI3 a ha1 (by omega)]
  · unfold sr2lkreDRowT
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    exact Nat.add_le_add_right (Finset.sum_le_sum fun i _ => by omega) _


/-! ## 3. All rows -/

/-- Args `[cnt, numJ, LOFF, PA, numR, nP, nK, NF, FF, NO, FO, SFT, SOT, RFT, ROT, OFF, POW, Wb,
AB, VB, TMP, EDG, MF, MO, nT]`; counter `25`, accumulator `0`. -/
def sr2lkreDAllBody (iRow : ℕ) : Stmt :=
  sr2lkreLoop 25 4 0 iRow [v 25, v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11,
    v 12, v 13, v 14, v 15, v 16, v 17, v 18, v 19, v 20, v 21, v 22, v 23, v 24]

/-- Time of `sr2lkreDAllBody`. -/
def sr2lkreDAllT (g : Sr2lvgPar) (Wb numR numJ : ℕ) : ℕ :=
  ∑ _v ∈ Finset.range numR, (sr2lkreDRowT g Wb numJ + 50) + 8

set_option maxHeartbeats 16000000 in
theorem sr2lkreDAll_meets {lim : Limits} {P : Program}
    {p d iRow iDon iBits iLow iDL iRecv iPass : ℕ}
    (hp : P[p]? = some (sr2lkreDAllBody iRow)) (hrow : P[iRow]? = some (sr2lkreDRowBody iDon))
    (hdon : P[iDon]? = some (sr2lkreDonBody iBits iLow iDL))
    (hb : P[iBits]? = some sr2lkreBitsBody)
    (hl : P[iLow]? = some sr2lkreLowBody) (hdl : P[iDL]? = some (sr2lkreDLoopBody iRecv))
    (hr : P[iRecv]? = some (sr2lkreRecvBody iPass)) (hps : P[iPass]? = some sr2lkrePassBody)
    {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ} {nb Wb SFT SOT RFT ROT SIGT POW OFF : ℕ}
    (G : Sr2lkreGeo lim g nb Wb SFT SOT RFT ROT SIGT POW)
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (en : Fin numR → Fin numJ → Prop) [∀ v j, Decidable (en v j)]
    {LOFF PA AB EDG : ℕ} {μ : ℕ → ℤ}
    (hR : ∀ μ'' : ℕ → ℤ, (∀ a, (a < AB ∨ AB + 2 * Wb + 8 ≤ a) → (a < EDG + 1 ∨
        EDG + 1 + 5 * (sr2lkreAllL en π g numR).length ≤ a) → μ'' a = μ a) →
      Sr2lkreInRd μ'' g sigOf nb Wb SFT SOT RFT ROT SIGT POW OFF en π LOFF PA)
    (hLs : LOFF + numR * numJ < lim.space) (hPs : PA + numJ ≤ lim.space)
    (hPS : POW + (2 * Wb + 3) ≤ AB ∨ AB + 2 * Wb + 8 ≤ POW)
    (hSE : EDG + 1 + 5 * (sr2lkreAllL en π g numR).length ≤ AB)
    (hnR : numR ≤ 2 ^ Wb) (hnP : nP ≤ 2 ^ Wb) (hAB : AB + 2 * Wb + 8 ≤ lim.space)
    (htr : g.trips.length ≤ lim.space) (hOs : OFF + 2 ^ g.nK * 2 ^ g.nK ≤ lim.space)
    (hd : d + 5 < lim.depth) :
    Meets lim P p d [(0 : ℤ), (numJ : ℤ), (LOFF : ℤ), (PA : ℤ),
        (numR : ℤ), (nP : ℤ), (g.nK : ℤ), (g.NF : ℤ), (g.FF : ℤ), (g.NO : ℤ), (g.FO : ℤ),
        (SFT : ℤ), (SOT : ℤ), (RFT : ℤ), (ROT : ℤ), (OFF : ℤ), (POW : ℤ), (Wb : ℤ), (AB : ℤ),
        ((AB + Wb : ℕ) : ℤ), ((AB + 2 * Wb : ℕ) : ℤ), (EDG : ℤ), (g.MF : ℤ), (g.MO : ℤ),
        ((2 ^ g.nK : ℕ) : ℤ)] μ (sr2lkreDAllT g Wb numR numJ) fun r μ' =>
      r = ((sr2lkreAllL en π g numR).length : ℤ) ∧
      sr2lkreRecs g π μ' EDG 0 (sr2lkreAllL en π g numR) ∧
      (∀ a, (a < AB ∨ AB + 2 * Wb + 8 ≤ a) → (a < EDG + 1 ∨
        EDG + 1 + 5 * (sr2lkreAllL en π g numR).length ≤ a) → μ' a = μ a) := by
  have hw2 := G.w2
  have hsw : (lim.space : ℤ) + 1 ≤ lim.word := by
    have : (1 : ℤ) ≤ ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    linarith
  have hnRw : (numR : ℤ) ≤ lim.word := by
    have : ((numR : ℕ) : ℤ) ≤ ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) :=
      Nat.cast_le.2 (hnR.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have := Nat.cast_nonneg (α := ℤ) lim.space
    linarith
  have hlenle : ∀ m ≤ numR, (sr2lkreAllL en π g m).length ≤
      (sr2lkreAllL en π g numR).length := fun m h => sr2lkreAllL_le en π g h
  have h0 : sr2lkreAllL en π g 0 = [] := by simp [sr2lkreAllL]
  refine sr2lkreLoop_meets hp (by omega) (by omega) (by omega) (n := numR) (by simp [frame])
    (fun m acc μ' => acc = (((sr2lkreAllL en π g m).length : ℕ) : ℤ) ∧
      sr2lkreRecs g π μ' EDG 0 (sr2lkreAllL en π g m) ∧
      (∀ a, (a < AB ∨ AB + 2 * Wb + 8 ≤ a) → (a < EDG + 1 ∨
        EDG + 1 + 5 * (sr2lkreAllL en π g m).length ≤ a) → μ' a = μ a))
    (fun m acc => [(m : ℤ), acc, (numJ : ℤ), (LOFF : ℤ), (PA : ℤ),
        (numR : ℤ), (nP : ℤ), (g.nK : ℤ), (g.NF : ℤ), (g.FF : ℤ), (g.NO : ℤ), (g.FO : ℤ),
        (SFT : ℤ), (SOT : ℤ), (RFT : ℤ), (ROT : ℤ), (OFF : ℤ), (POW : ℤ), (Wb : ℤ), (AB : ℤ),
        ((AB + Wb : ℕ) : ℤ), ((AB + 2 * Wb : ℕ) : ℤ), (EDG : ℤ), (g.MF : ℤ), (g.MO : ℤ),
        ((2 ^ g.nK : ℕ) : ℤ)])
    (fun _ => sr2lkreDRowT g Wb numJ) ?_ ⟨by simp [frame, h0], by simp [h0, sr2lkreRecs],
      fun _ _ _ => rfl⟩ ?_ (by omega) hnRw ?_
  · intro m acc μ' _ _
    refine ⟨fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
    · simp [sr2lkreLoopL, frame]
  · rintro m hm acc μ' ⟨rfl, hI2, hI3⟩
    have hsucc := sr2lkreAllL_succ en π g hm
    have hle1 := hlenle (m + 1) (by omega)
    rw [hsucc, List.length_append] at hle1
    refine (sr2lkreDRow_meets (cnt := (sr2lkreAllL en π g m).length) (OFF := OFF) (v' := ⟨m, hm⟩)
      hrow hdon hb hl hdl hr hps G π en (fun μ'' h'' => hR μ'' fun a h1 h2 => by
        rw [h'' a h1 (by omega), hI3 a h1 (by have := hlenle m hm.le; omega)])
      hLs hPs hPS (by omega) hnR hnP hAB htr hOs (by omega)).mono le_rfl ?_
    rintro r μ'' ⟨hr', hx, hkeep⟩
    refine ⟨?_, ?_, fun a ha1 ha2 => ?_⟩
    · rw [hr', hsucc, List.length_append]
    · rw [hsucc]
      exact sr2lkreRecs_append (sr2lkreRecs_congr hI2 fun a h1 h2 => hkeep a (by omega) (by omega))
        (by simpa using hx)
    · rw [hsucc, List.length_append] at ha2
      rw [hkeep a ha1 (by omega), hI3 a ha1 (by omega)]
  · unfold sr2lkreDAllT
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    exact Nat.add_le_add_right (Finset.sum_le_sum fun i _ => by omega) _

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
# Shared-rows 2.8532298: kind RAM library, the edge writer (`ModSr2LayKindRamLibEdgesTop`)

Prefix `sr2lkre`. `sr2lkreTopBody`: the offset and class tables (ModSr2LayKindRamLibEdgesPairs) in
scratch, all donors (ModSr2LayKindRamLibEdgesRows), the edge count at `EDG`, `CLS` at `OUTC`, the
class table copied to `CLS`; returns `END`. `sr2lkreTop_meets`: `Sr2lcEdgesLoc` for the edge list
`sr2lkrlEdgeList inst π g`, the tuple index `(sr2lvlLab g sigOf π v₀ j₀).etup` and the class list
`sr2lkreCls g sigOf` (`= (range #trips).map (0, sig)`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The class list of `sr2lvlLab g sigOf π v₀ j₀` in tuple order: `(pop, sig) = (0, sig τ)`. -/
def sr2lkreCls (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ) : List (ℕ × List ℕ) :=
  (List.range g.trips.length).map fun τ => (0, sigOf (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1)

theorem sr2lkre_trip_lt (g : Sr2lvgPar) {τ : ℕ} (h : τ < g.trips.length) :
    (sr2lvlTrip g τ).1 < 2 ^ g.nK ∧ (sr2lvlTrip g τ).2.1 < 2 ^ g.nK := by
  have hm : ((sr2lvlTrip g τ).1, (sr2lvlTrip g τ).2.1, (sr2lvlTrip g τ).2.2) ∈ g.trips := by
    unfold sr2lvlTrip; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
  obtain ⟨h1, h2, -⟩ := g.mem_trips.1 hm
  exact ⟨h1, h2⟩

theorem sr2lkre_edge_ne {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w}
    {π : Fin numJ → Fin nP} {g : Sr2lvgPar} {x : Sr2lcEdge numR numJ nP}
    (hx : x ∈ sr2lkrlEdgeList inst π g) : g.tag (π x.2.1).val ≠ g.tag x.2.2.2.val := by
  unfold sr2lkrlEdgeList at hx
  simp only [List.mem_flatMap, List.mem_finRange, true_and] at hx
  obtain ⟨v', j, hx⟩ := hx
  split_ifs at hx
  · obtain ⟨-, hj, l₂, hl, hne, -, hp⟩ := sr2lkrl_mem_recvs.1 hx
    rw [hp, g.sr2lkrl_tag_recvPool hl, hj]; exact fun h => hne h.symm
  · simp at hx

/-- The scratch words of `sr2lkreTopBody` above `SCR`: bit arrays and receiver words, the offset
table, the class entries. -/
def sr2lkreCells (g : Sr2lvgPar) (nb Wb : ℕ) : ℕ :=
  2 * Wb + 8 + 2 ^ g.nK * 2 ^ g.nK + (1 + nb) * g.trips.length

/-- The end of the edge and class tables: `EDG + 2 + 5·|edges| + (1 + nb)·#trips`. -/
def sr2lkreEB {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (g : Sr2lvgPar) (nb EDG : ℕ) : ℕ :=
  EDG + 2 + 5 * (sr2lkrlEdgeList inst π g).length + (1 + nb) * g.trips.length

/-- Args `[numR, numJ, LOFF, PA, nP, nK, NF, FF, NO, FO, SFT, SOT, RFT, ROT, SIGT, nb, POW, Wb,
MF, MO, nT, EDG, OUTC, SCR]`; locals `24 #trips, 25 count, 26 CLS, 27` (ignored). Scratch:
`AB = SCR`, `VB = SCR + Wb`, `TMP = SCR + 2Wb`, `OFF = SCR + 2Wb + 8`, `CT = OFF + nT²`. -/
def sr2lkreTopBody (iPairs iAll iCopy : ℕ) : Stmt :=
  .call iPairs [v 20, v 6, v 8, v 10, v 11, v 23 +' k 2 *' v 17 +' k 8, v 16,
    v 23 +' k 2 *' v 17 +' k 8 +' v 20 *' v 20, v 15, v 14] 24 ;;
  .call iAll [k 0, v 1, v 2, v 3, v 0, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13,
    v 23 +' k 2 *' v 17 +' k 8, v 16, v 17, v 23, v 23 +' v 17, v 23 +' k 2 *' v 17, v 21, v 18,
    v 19, v 20] 25 ;;
  .store (v 21) (v 25) ;;
  .set 26 (v 21 +' k 1 +' k 5 *' v 25) ;;
  .store (v 22) (v 26) ;;
  .store (v 26) (v 24) ;;
  .call iCopy [(k 1 +' v 15) *' v 24, v 23 +' k 2 *' v 17 +' k 8 +' v 20 *' v 20, v 26 +' k 1] 27 ;;
  .set 0 (v 26 +' k 1 +' (k 1 +' v 15) *' v 24)

/-- Time of `sr2lkreTopBody`. -/
def sr2lkreTopT (g : Sr2lvgPar) (nb Wb numR numJ : ℕ) : ℕ :=
  sr2lkrePairsT g nb + sr2lkreDAllT g Wb numR numJ +
    sr2lkreCopyT ((1 + nb) * g.trips.length) + 300

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **The edge writer.** -/
theorem sr2lkreTop_meets {lim : Limits} {P : Program}
    {p d iPairs iRow iStep iCnt iPair iEnt iCopy iAll iDRow iDon iBits iLow iDL iRecv iPass : ℕ}
    (hp : P[p]? = some (sr2lkreTopBody iPairs iAll iCopy))
    (hpairs : P[iPairs]? = some (sr2lkrePairsBody iRow))
    (hrow : P[iRow]? = some (sr2lkreRowBody iStep))
    (hs : P[iStep]? = some (sr2lkreStepBody iCnt iPair))
    (hcnt : P[iCnt]? = some sr2lkreCntBody) (hpair : P[iPair]? = some (sr2lkrePairBody iEnt))
    (he : P[iEnt]? = some (sr2lkreEntBody iCopy)) (hc : P[iCopy]? = some sr2lkreCopyBody)
    (hall : P[iAll]? = some (sr2lkreDAllBody iDRow))
    (hdrow : P[iDRow]? = some (sr2lkreDRowBody iDon))
    (hdon : P[iDon]? = some (sr2lkreDonBody iBits iLow iDL))
    (hb : P[iBits]? = some sr2lkreBitsBody)
    (hl : P[iLow]? = some sr2lkreLowBody) (hdl : P[iDL]? = some (sr2lkreDLoopBody iRecv))
    (hr : P[iRecv]? = some (sr2lkreRecvBody iPass)) (hps : P[iPass]? = some sr2lkrePassBody)
    {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ} {nb Wb SFT SOT RFT ROT SIGT POW : ℕ}
    (G : Sr2lkreGeo lim g nb Wb SFT SOT RFT ROT SIGT POW)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (v₀ : Fin numR) (j₀ : Fin numJ)
    (hF : (sr2lkrlEdgeList inst π g).toFinset = sr2lcEdges inst π F)
    {LOFF PA EDG OUTC SCR : ℕ} {μ : ℕ → ℤ}
    (hR : ∀ μ'' : ℕ → ℤ, (∀ a, (a < EDG ∨ (sr2lkreEB inst π g nb EDG ≤ a ∧ a < SCR) ∨
        SCR + sr2lkreCells g nb Wb ≤ a) → μ'' a = μ a) →
      Sr2lkreRd μ'' g sigOf nb Wb SFT SOT RFT ROT SIGT POW ∧
      (∀ v' : Fin numR, ∀ j : Fin numJ, (inst.L v' j).Nonempty ↔
        μ'' (LOFF + v'.val * numJ + j.val) < μ'' (LOFF + v'.val * numJ + j.val + 1)) ∧
      ∀ j : Fin numJ, μ'' (PA + j.val) = ((π j).val : ℤ))
    (hOUT : OUTC < EDG)
    (hES : sr2lkreEB inst π g nb EDG ≤ SCR)
    (hsp : SCR + sr2lkreCells g nb Wb ≤ lim.space)
    (hLs : LOFF + numR * numJ < lim.space) (hPs : PA + numJ ≤ lim.space)
    (hPW : POW + (2 * Wb + 3) ≤ SCR ∨ SCR + sr2lkreCells g nb Wb ≤ POW)
    (hSG : SIGT + 2 ^ g.nK * 2 ^ g.nK * nb ≤ SCR ∨ SCR + sr2lkreCells g nb Wb ≤ SIGT)
    (hnR : numR ≤ 2 ^ Wb) (hnP : nP ≤ 2 ^ Wb) (hd : d + 7 < lim.depth) :
    Meets lim P p d [(numR : ℤ), (numJ : ℤ), (LOFF : ℤ), (PA : ℤ), (nP : ℤ), (g.nK : ℤ),
        (g.NF : ℤ), (g.FF : ℤ), (g.NO : ℤ), (g.FO : ℤ), (SFT : ℤ), (SOT : ℤ), (RFT : ℤ),
        (ROT : ℤ), (SIGT : ℤ), (nb : ℤ), (POW : ℤ), (Wb : ℤ), (g.MF : ℤ), (g.MO : ℤ),
        ((2 ^ g.nK : ℕ) : ℤ), (EDG : ℤ), (OUTC : ℤ), (SCR : ℤ)] μ
      (sr2lkreTopT g nb Wb numR numJ) fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧
        μ' OUTC = (CLS : ℤ) ∧ EDG ≤ CLS ∧ CLS ≤ END ∧ END = sr2lkreEB inst π g nb EDG ∧
        Sr2lcEdgesLoc μ' EDG CLS nb END inst π F (sr2lvlLab g sigOf π v₀ j₀).etup
          (sr2lkreCls g sigOf) ∧
        (∀ a, (a < EDG ∨ (sr2lkreEB inst π g nb EDG ≤ a ∧ a < SCR) ∨
          SCR + sr2lkreCells g nb Wb ≤ a) → a ≠ OUTC → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lkreTopBody sr2lkreTopT
  unfold sr2lkreCells at hR hsp hPW hSG
  unfold sr2lkreEB at hR hES ⊢
  have hsp0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hw2 := G.w2
  have hsw : (lim.space : ℤ) + 1 ≤ lim.word := by
    have : (1 : ℤ) ≤ ((2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    linarith
  set L := sr2lkrlEdgeList inst π g with hL
  set OFF := SCR + 2 * Wb + 8 with hOFF
  set CT := OFF + (2 ^ g.nK) * (2 ^ g.nK) with hCT
  have hsZ : ((SCR + 2 * Wb + 8 + 2 ^ g.nK * 2 ^ g.nK + (1 + nb) * g.trips.length : ℕ) : ℤ) ≤
      lim.space := by
    have : SCR + 2 * Wb + 8 + 2 ^ g.nK * 2 ^ g.nK + (1 + nb) * g.trips.length ≤ lim.space := by
      omega
    exact_mod_cast this
  have hnT0 : (0 : ℤ) ≤ (((2 ^ g.nK) : ℕ) : ℤ) * (((2 ^ g.nK) : ℕ) : ℤ) := by positivity
  have hcl0 : (0 : ℤ) ≤ (1 + (nb : ℤ)) * ((g.trips.length : ℕ) : ℤ) := by positivity
  push_cast at hsZ hnT0
  have hlenle : g.trips.length ≤ (1 + nb) * g.trips.length := Nat.le_mul_of_pos_left _ (by omega)
  have hnbS : (nb : ℤ) ≤ lim.space := by
    have h1 : 1 ≤ 2 ^ g.nK * 2 ^ g.nK := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h2 := Nat.mul_le_mul_right nb h1
    have := G.sg
    have : nb ≤ lim.space := by rw [one_mul] at h2; omega
    exact_mod_cast this
  have hESZ : (EDG : ℤ) + 2 + 5 * (L.length : ℤ) + (1 + (nb : ℤ)) * (g.trips.length : ℤ) ≤ SCR := by
    exact_mod_cast hES
  -- the sweep
  have H : Sr2lkreSweep lim g sigOf nb Wb SFT SOT RFT ROT SIGT POW OFF CT μ := by
    refine ⟨G, fun μ'' h'' => (hR μ'' fun a ha => h'' a fun hw => ?_).1, by omega, by omega,
      Or.inl (by omega), ?_⟩
    · unfold sr2lkreWP at hw; omega
    · rcases hSG with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  refine Ends.callToThen (sr2lkrePairs_meets hpairs hrow hs hcnt hpair he hc H (by omega))
    (fun r1 μ1 ⟨hr1, hoff, hcls, hk1⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [frame, abs_le, -abs_mul, hOFF, hCT] <;> omega,
      by simp [frame, hOFF, hCT]⟩ (by omega) (by light_time)
  subst hr1
  -- all donors
  have hAL : sr2lkreAllL (fun v' j => (inst.L v' j).Nonempty) π g numR = L :=
    sr2lkreAllL_edges π g inst
  have hDA := sr2lkreDAll_meets (d := d + 1) (OFF := OFF) (AB := SCR) (EDG := EDG) (μ := μ1)
    (sigOf := sigOf) hall hdrow hdon hb hl hdl hr hps G π (fun v' j => (inst.L v' j).Nonempty)
    (fun μ'' h'' => by
      rw [hAL] at h''
      have HR := hR μ'' fun a ha => by
        rw [h'' a (by omega) (by omega), hk1 a (by omega) (by omega)]
      refine ⟨⟨HR.1, fun l₁ hl₁ l₂ hl₂ => ?_⟩, HR.2.1, HR.2.2⟩
      have : l₁ * (2 ^ g.nK) + l₂ < (2 ^ g.nK) * (2 ^ g.nK) := sr2lkre_mul_lt hl₁ hl₂
      rw [h'' _ (by omega) (by omega)]; exact hoff l₁ hl₁ l₂ hl₂)
    hLs hPs (by rcases hPW with h | h <;> omega) (by rw [hAL]; omega) hnR hnP (by omega)
    (by omega) (by omega) (by omega)
  rw [hAL] at hDA
  refine Ends.callToThen hDA (fun r2 μ2 ⟨hr2, hrec, hk2⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [frame, abs_le, -abs_mul, hOFF] <;> omega,
      by simp [frame, hOFF]⟩ (by omega) (by light_time)
  subst hr2
  -- the count, CLS, the class table
  have hEw : ((EDG + 1 + 5 * L.length : ℕ) : ℤ) < lim.space := by
    have : EDG + 1 + 5 * L.length < lim.space := by omega
    exact_mod_cast this
  push_cast at hEw
  refine Ends.storeToThen EDG ((L.length : ℕ) : ℤ) ?_
    (by simp [frame, Limits.Addr, abs_le]; omega) (by light_time)
  refine Ends.setToThen (((EDG + 1 + 5 * L.length : ℕ)) : ℤ) ?_
    (by simp [frame, abs_le]; omega) (by light_time)
  refine Ends.storeToThen OUTC (((EDG + 1 + 5 * L.length : ℕ)) : ℤ) ?_
    (by simp [frame, Limits.Addr, abs_le]; omega) (by light_time)
  refine Ends.storeToThen (EDG + 1 + 5 * L.length) ((g.trips.length : ℕ) : ℤ) ?_
    (by simp [frame, Limits.Addr, abs_le]; omega) (by light_time)
  set CLS := EDG + 1 + 5 * L.length with hCLS
  set μ3 := Function.update (Function.update (Function.update μ2 EDG (L.length : ℤ)) OUTC
    (CLS : ℤ)) CLS (g.trips.length : ℤ) with hμ3
  have hcp := sr2lkreCopy_meets (d := d + 1) (μ := μ3) (n := (1 + nb) * g.trips.length) (SRC := CT)
    (DST := CLS + 1) hc (Or.inr (by omega)) (by omega) (by omega) hsw
  refine Ends.callToThen hcp (fun r4 μ4 ⟨_, hcp1, hcp2⟩ => ?_)
    (by simp [frame, abs_le, -abs_mul, hCT, hOFF]; omega) (by omega) (by light_time)
  refine Ends.setTo (((CLS + 1 + (1 + nb) * g.trips.length : ℕ)) : ℤ) ?_
    (by simp [frame, abs_le, -abs_mul]; omega) (by light_time)
  dsimp only
  have hbl := sr2lkre_blk_le (nb := nb) (le_refl g.trips.length)
  have hRd := (hR μ fun _ _ => rfl).1
  have hm2 : ∀ a, EDG + 1 ≤ a → a < CLS → μ3 a = μ2 a := fun a h1 h2 => by
    rw [hμ3, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have hm1 : ∀ a, CT ≤ a → a < CT + (1 + nb) * g.trips.length → μ3 a = μ1 a := fun a h1 h2 => by
    rw [hμ3, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), hk2 a (by omega) (by omega)]
  refine ⟨CLS, CLS + 1 + (1 + nb) * g.trips.length, by simp [frame], ?_, by omega, by omega, by omega, ?_, ?_⟩
  · rw [hcp2 OUTC (Or.inl (by omega)), hμ3, Function.update_of_ne (by omega),
      Function.update_self]
  · intro μ'' h''
    have hm4 : ∀ a, EDG ≤ a → a < CLS + 1 → μ'' a = μ3 a := fun a h1 h2 => by
      rw [h'' a h1 (by omega), hcp2 a (Or.inl h2)]
    have hcl : ∀ r < (1 + nb) * g.trips.length, μ'' (CLS + 1 + r) = μ1 (CT + r) := fun r hr => by
      rw [h'' _ (by omega) (by omega), hcp1 r hr, hm1 _ (by omega) (by omega)]
    have hlen : (sr2lkreCls g sigOf).length = g.trips.length := by simp [sr2lkreCls]
    refine ⟨L, (sr2lkrl_edgeList_ok inst π g G.ok ([], 0) 0).1, hF, ?_, fun q hq => ?_, ?_,
      fun τ hτ => ?_⟩
    · rw [hm4 EDG le_rfl (by omega), hμ3, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
    · have e := hrec q hq
      rw [Nat.zero_add] at e
      obtain ⟨e0, e1, e2, e3, e4⟩ := sr2lkreEdgeAt_congr (μ' := μ'') e fun a h1 h2 => by
        rw [hm4 a (by omega) (by omega), hm2 a (by omega) (by omega)]
      have ht := sr2lkre_etup g sigOf π v₀ j₀ L[q] (sr2lkre_edge_ne (List.getElem_mem hq))
      refine ⟨e0, e1, e2, e3, ?_⟩
      rw [e4, ht] <;> rfl
    · rw [hm4 CLS (by omega) (by omega), hμ3, Function.update_self, hlen]
    · rw [hlen] at hτ
      have hb1 := sr2lkre_blk (nb := nb) hτ
      obtain ⟨c0, c1⟩ := hcls τ hτ
      obtain ⟨hl1, hl2⟩ := sr2lkre_trip_lt g hτ
      have hsl := (hRd.2.2.2 _ hl1 _ hl2).1
      have hel : (sr2lkreCls g sigOf)[τ] =
          (0, sigOf (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1) := by simp [sr2lkreCls]
      rw [hel]
      refine ⟨?_, hsl, fun r hr => ?_⟩
      · rw [hcl _ (by omega), c0]; simp
      · rw [hsl] at hr
        rw [show CLS + 1 + (1 + nb) * τ + 1 + r = CLS + 1 + ((1 + nb) * τ + 1 + r) by ring,
          hcl _ (by omega), show CT + ((1 + nb) * τ + 1 + r) = CT + (1 + nb) * τ + 1 + r by ring,
          c1 r hr, List.getD_eq_getElem]
  · intro a ha1 ha2
    unfold sr2lkreCells at ha1
    rw [hcp2 a (by omega), hμ3, Function.update_of_ne (by omega), Function.update_of_ne ha2,
      Function.update_of_ne (by omega), hk2 a (by omega) (by omega), hk1 a (by omega) (by omega)]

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
# Shared-rows 2.8532298: kind RAM library, a power table (`ModSr2LayKindRamLibEdgesPow`)

Prefix `sr2lkre`. `sr2lkrePowBody`, args `[POW, n]`: writes `POW[b] = 2^b` for `b < n` and
nothing else (`sr2lkrePow_meets`, time `sr2lkrePowT n = 20n + 12`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Args `[POW, n]`; locals `2` (the power), `3` (counter). Returns 0. -/
def sr2lkrePowBody : Stmt :=
  .set 2 (k 1) ;;
  Stmt.for 3 (v 1) (.store (v 0 +' v 3) (v 2) ;; .set 2 (v 2 +' v 2)) ;;
  .set 0 (k 0)

/-- Time of `sr2lkrePowBody`. -/
def sr2lkrePowT (n : ℕ) : ℕ := 20 * n + 12

set_option maxHeartbeats 4000000 in
/-- **A power table** `POW[b] = 2^b`, `b < n`. -/
theorem sr2lkrePow_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lkrePowBody) {μ : ℕ → ℤ} {POW n : ℕ}
    (hs : POW + n ≤ lim.space) (hw : ((2 ^ n : ℕ) : ℤ) + (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(POW : ℤ), (n : ℤ)] μ (sr2lkrePowT n) fun r μ' =>
      r = 0 ∧ (∀ b < n, μ' (POW + b) = ((2 ^ b : ℕ) : ℤ)) ∧
        (∀ a, a < POW ∨ POW + n ≤ a → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lkrePowBody sr2lkrePowT
  have hsw0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have h2n : (1 : ℤ) ≤ ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have hpw : ∀ b ≤ n, ((2 ^ b : ℕ) : ℤ) ≤ ((2 ^ n : ℕ) : ℤ) := fun b hb => by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hb
  set L0 : List ℤ := [(POW : ℤ), (n : ℤ)] with hL0
  let I : ℕ → State → Prop := fun c σ => ∃ μ' : ℕ → ℤ,
    σ = ⟨frame (L0 ++ [((2 ^ c : ℕ) : ℤ), (c : ℤ)]), μ'⟩ ∧
      (∀ b < c, μ' (POW + b) = ((2 ^ b : ℕ) : ℤ)) ∧
      (∀ a, a < POW ∨ POW + c ≤ a → μ' a = μ a)
  refine Ends.setToThen 1 ?_ (by simp; omega) (by light_time)
  refine Ends.next (n * 18 + 6)
    (Ends.forVar I n (fun _ => 10) ?start ?round ?done ?bound (by omega)
      (by simp [Expr.cost] <;> omega)) (by simp only [Expr.cost]; omega)
  case start =>
    refine ⟨μ, ?_, fun b hb => by omega, fun _ _ => rfl⟩
    simp only [State.mk.injEq, and_true]
    funext i
    simp only [hL0, frame, setLocal]
    rcases i with _ | _ | _ | _ | i <;> simp
  case bound =>
    rintro c σ hc - ⟨μ', rfl, -⟩
    simp [hL0, frame]
  case done =>
    rintro σ - ⟨μ', rfl, hc, hk⟩
    exact Ends.setLast ⟨rfl, hc, hk⟩ (by simp; omega) (by simp only [Expr.cost]; omega)
  case round =>
    rintro c σ hc - ⟨μ', rfl, hcp, hk⟩
    have hcz := hpw c hc.le
    have hc1 := hpw (c + 1) hc
    have ha1 : ((POW : ℤ) + (c : ℤ)).toNat = POW + c := by omega
    have hcc : (2 : ℤ) ^ c + 2 ^ c + lim.space ≤ lim.word := by
      have e : ((2 ^ (c + 1) : ℕ) : ℤ) = (2 : ℤ) ^ c + 2 ^ c := by push_cast; ring
      linarith
    have hc0 : (0 : ℤ) ≤ (2 : ℤ) ^ c := by positivity
    refine Ends.storeToThen (POW + c) ((2 ^ c : ℕ) : ℤ) ?_
      (by simp [frame, hL0, Limits.Addr, abs_le]; omega) (by simp only [Expr.cost]; omega)
    refine Ends.setLast ?_ (by simp [frame, hL0, abs_le]; omega) (by simp only [Expr.cost]; omega)
    refine ⟨by simp [frame, hL0], Function.update μ' (POW + c) ((2 ^ c : ℕ) : ℤ), ?_, ?_, ?_⟩
    · simp only [State.mk.injEq, and_true]
      funext i
      simp only [hL0, frame]
      rcases i with _ | _ | _ | _ | i <;> simp [pow_succ] <;> ring
    · intro b hb
      by_cases he : b = c
      · subst he; simp
      · rw [Function.update_of_ne (by omega)]; exact hcp b (by omega)
    · intro a ha
      rw [Function.update_of_ne (by omega)]; exact hk a (by omega)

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
# Shared-rows 2.8532298: kind RAM library, the edge writer on a stored geometry (`ModSr2LayKindRamLibEdgesPG`)

Prefix `sr2lkre`. `sr2lkrePGBody`, args `[PG, LOFF, PA, numR, numJ, nP, Wb, EDG, OUTC, SCR]`:
reads the geometry block `Sr2lkrlParAt` at `PG`, writes the power table `POW[b] = 2^b`
(`b < 2Wb + 3`) at `SCR`, and runs the edge writer `sr2lkreTopBody` with scratch
`SCR + 2Wb + 3` (`sr2lkrePG_meets`). Written: `[EDG, EB) ∪ [SCR, SCR + sr2lkreCellsW g nb Wb)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- All scratch words of `sr2lkrePGBody` above `SCR`. -/
def sr2lkreCellsW (g : Sr2lvgPar) (nb Wb : ℕ) : ℕ := 2 * Wb + 3 + sr2lkreCells g nb Wb

/-- The geometry tables at fixed addresses, for any memory agreeing on `[PG, PGE)`. -/
theorem sr2lkre_parAt_fix {μ : ℕ → ℤ} {PG PGE : ℕ} {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ}
    {nb SFT SOT RFT ROT SIGT : ℕ} (hPL : Sr2lkrlParLoc μ PG PGE g sigOf nb)
    (h5 : μ (PG + 5) = SFT) (h6 : μ (PG + 6) = SOT) (h7 : μ (PG + 7) = RFT)
    (h8 : μ (PG + 8) = ROT) (h9 : μ (PG + 9) = SIGT) (h11 : PG + 11 ≤ PGE)
    {μ'' : ℕ → ℤ} (h'' : ∀ a, PG ≤ a → a < PGE → μ'' a = μ a) :
    (∀ l < 2 ^ g.nK, ∀ s < g.NF, μ'' (SFT + l * g.NF + s) = sr2lkrlMem (g.SF l) s ∧
      μ'' (RFT + l * g.NF + s) = sr2lkrlRk (g.SF l) g.NF s) ∧
    (∀ l < 2 ^ g.nK, ∀ s < g.NO, μ'' (SOT + l * g.NO + s) = sr2lkrlMem (g.SO l) s ∧
      μ'' (ROT + l * g.NO + s) = sr2lkrlRk (g.SO l) g.NO s) ∧
    (∀ l₁ < 2 ^ g.nK, ∀ l₂ < 2 ^ g.nK, (sigOf l₁ l₂).length = nb ∧
      ∀ r (hr : r < (sigOf l₁ l₂).length),
        μ'' (SIGT + (l₁ * 2 ^ g.nK + l₂) * nb + r) = ((sigOf l₁ l₂)[r] : ℤ)) := by
  obtain ⟨SFT', SOT', RFT', ROT', SIGT', -, -, -, -, -, e5, e6, e7, e8, e9, -, tF, tO, tS⟩ :=
    hPL μ'' h''
  rw [h'' _ (by omega) (by omega), h5, Nat.cast_inj] at e5
  rw [h'' _ (by omega) (by omega), h6, Nat.cast_inj] at e6
  rw [h'' _ (by omega) (by omega), h7, Nat.cast_inj] at e7
  rw [h'' _ (by omega) (by omega), h8, Nat.cast_inj] at e8
  rw [h'' _ (by omega) (by omega), h9, Nat.cast_inj] at e9
  subst e5 e6 e7 e8 e9
  exact ⟨tF, tO, tS⟩

/-- Args `[PG, LOFF, PA, numR, numJ, nP, Wb, EDG, OUTC, SCR]`; locals `10 … 20` the geometry
words, `21` (ignored), `22` `2^nK`. Returns `END`. -/
def sr2lkrePGBody (iPow iTop : ℕ) : Stmt :=
  .set 10 (M (v 0)) ;; .set 11 (M (v 0 +' k 1)) ;; .set 12 (M (v 0 +' k 2)) ;;
  .set 13 (M (v 0 +' k 3)) ;; .set 14 (M (v 0 +' k 4)) ;; .set 15 (M (v 0 +' k 5)) ;;
  .set 16 (M (v 0 +' k 6)) ;; .set 17 (M (v 0 +' k 7)) ;; .set 18 (M (v 0 +' k 8)) ;;
  .set 19 (M (v 0 +' k 9)) ;; .set 20 (M (v 0 +' k 10)) ;;
  .call iPow [v 9, k 2 *' v 6 +' k 3] 21 ;;
  .set 22 (M (v 9 +' v 10)) ;;
  .call iTop [v 3, v 4, v 1, v 2, v 5, v 10, v 11, v 12, v 13, v 14, v 15, v 16, v 17, v 18,
    v 19, v 20, v 9, v 6, v 11 -' v 12, v 13 -' v 14, v 22, v 7, v 8, v 9 +' k 2 *' v 6 +' k 3] 0

/-- Time of `sr2lkrePGBody`. -/
def sr2lkrePGT (g : Sr2lvgPar) (nb Wb numR numJ : ℕ) : ℕ :=
  sr2lkrePowT (2 * Wb + 3) + sr2lkreTopT g nb Wb numR numJ + 200

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **The edge writer on a stored geometry.** -/
theorem sr2lkrePG_meets {lim : Limits} {P : Program}
    {p d iPow iTop iPairs iRow iStep iCnt iPair iEnt iCopy iAll iDRow iDon iBits iLow iDL iRecv
      iPass : ℕ}
    (hp : P[p]? = some (sr2lkrePGBody iPow iTop)) (hpow : P[iPow]? = some sr2lkrePowBody)
    (htop : P[iTop]? = some (sr2lkreTopBody iPairs iAll iCopy))
    (hpairs : P[iPairs]? = some (sr2lkrePairsBody iRow))
    (hrow : P[iRow]? = some (sr2lkreRowBody iStep))
    (hs : P[iStep]? = some (sr2lkreStepBody iCnt iPair))
    (hcnt : P[iCnt]? = some sr2lkreCntBody) (hpair : P[iPair]? = some (sr2lkrePairBody iEnt))
    (he : P[iEnt]? = some (sr2lkreEntBody iCopy)) (hc : P[iCopy]? = some sr2lkreCopyBody)
    (hall : P[iAll]? = some (sr2lkreDAllBody iDRow))
    (hdrow : P[iDRow]? = some (sr2lkreDRowBody iDon))
    (hdon : P[iDon]? = some (sr2lkreDonBody iBits iLow iDL))
    (hb : P[iBits]? = some sr2lkreBitsBody)
    (hl : P[iLow]? = some sr2lkreLowBody) (hdl : P[iDL]? = some (sr2lkreDLoopBody iRecv))
    (hr : P[iRecv]? = some (sr2lkreRecvBody iPass)) (hps : P[iPass]? = some sr2lkrePassBody)
    {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ} {nb Wb : ℕ}
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (v₀ : Fin numR) (j₀ : Fin numJ)
    (hF : (sr2lkrlEdgeList inst π g).toFinset = sr2lcEdges inst π F)
    {PG PGE SFT SOT RFT ROT SIGT LOFF PA EDG OUTC SCR : ℕ} {μ : ℕ → ℤ}
    (hPL : Sr2lkrlParLoc μ PG PGE g sigOf nb)
    (h5 : μ (PG + 5) = SFT) (h6 : μ (PG + 6) = SOT) (h7 : μ (PG + 7) = RFT)
    (h8 : μ (PG + 8) = ROT) (h9 : μ (PG + 9) = SIGT) (h11 : PG + 11 ≤ PGE)
    (hTB : SFT + 2 ^ g.nK * g.NF ≤ PGE ∧ SOT + 2 ^ g.nK * g.NO ≤ PGE ∧
      RFT + 2 ^ g.nK * g.NF ≤ PGE ∧ ROT + 2 ^ g.nK * g.NO ≤ PGE ∧
      SIGT + 2 ^ g.nK * 2 ^ g.nK * nb ≤ PGE)
    (hok : g.OK) (hwb : g.nK + g.NF + g.NO ≤ Wb)
    (hword : (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) + (lim.space : ℤ) ≤ lim.word)
    (hIn : ∀ μ'' : ℕ → ℤ, (∀ a, (a < EDG ∨ (sr2lkreEB inst π g nb EDG ≤ a ∧ a < SCR) ∨
        SCR + sr2lkreCellsW g nb Wb ≤ a) → μ'' a = μ a) →
      (∀ v' : Fin numR, ∀ j : Fin numJ, (inst.L v' j).Nonempty ↔
        μ'' (LOFF + v'.val * numJ + j.val) < μ'' (LOFF + v'.val * numJ + j.val + 1)) ∧
      ∀ j : Fin numJ, μ'' (PA + j.val) = ((π j).val : ℤ))
    (hOUT : OUTC < EDG) (hEP : sr2lkreEB inst π g nb EDG ≤ PG) (hPS : PGE ≤ SCR)
    (hsp : SCR + sr2lkreCellsW g nb Wb ≤ lim.space)
    (hLs : LOFF + numR * numJ < lim.space) (hPs : PA + numJ ≤ lim.space)
    (hnR : numR ≤ 2 ^ Wb) (hnP : nP ≤ 2 ^ Wb) (hd : d + 8 < lim.depth) :
    Meets lim P p d [(PG : ℤ), (LOFF : ℤ), (PA : ℤ), (numR : ℤ), (numJ : ℤ), (nP : ℤ), (Wb : ℤ),
        (EDG : ℤ), (OUTC : ℤ), (SCR : ℤ)] μ
      (sr2lkrePGT g nb Wb numR numJ) fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧
        μ' OUTC = (CLS : ℤ) ∧ EDG ≤ CLS ∧ CLS ≤ END ∧ END = sr2lkreEB inst π g nb EDG ∧
        Sr2lcEdgesLoc μ' EDG CLS nb END inst π F (sr2lvlLab g sigOf π v₀ j₀).etup
          (sr2lkreCls g sigOf) ∧
        (∀ a, (a < EDG ∨ (sr2lkreEB inst π g nb EDG ≤ a ∧ a < SCR) ∨
          SCR + sr2lkreCellsW g nb Wb ≤ a) → a ≠ OUTC → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lkrePGBody sr2lkrePGT
  have hsp0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  obtain ⟨hTF, hTO, hRF, hRO, hTS⟩ := hTB
  have hEB := hEP
  unfold sr2lkreEB at hEB
  unfold sr2lkreCellsW sr2lkreCells at hsp
  obtain ⟨SFT', SOT', RFT', ROT', SIGT', w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, -⟩ :=
    hPL.at
  rw [h5, Nat.cast_inj] at w5
  rw [h6, Nat.cast_inj] at w6
  rw [h7, Nat.cast_inj] at w7
  rw [h8, Nat.cast_inj] at w8
  rw [h9, Nat.cast_inj] at w9
  subst w5 w6 w7 w8 w9
  obtain ⟨hFF, hFO⟩ := sr2lkre_FF_le hok
  have hp2 : 2 ^ (2 * Wb + 3) ≤ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  have hw2 : ((2 ^ (2 * Wb + 3) : ℕ) : ℤ) + lim.space ≤ lim.word := by
    have : ((2 ^ (2 * Wb + 3) : ℕ) : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
      exact_mod_cast hp2
    linarith
  have hsw : (lim.space : ℤ) + 1 ≤ lim.word := by
    have : (1 : ℤ) ≤ ((2 ^ (2 * Wb + 3) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    linarith
  have hnbS : nb ≤ lim.space := by
    have h1 : 1 ≤ 2 ^ g.nK * 2 ^ g.nK := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h2 := Nat.mul_le_mul_right nb h1
    rw [one_mul] at h2; omega
  have hPGs : PG + 11 ≤ lim.space := by omega
  have hPGZ : (PG : ℤ) + 11 ≤ lim.space := by exact_mod_cast hPGs
  have hvals : (g.nK : ℤ) ≤ lim.space ∧ (g.NF : ℤ) ≤ lim.space ∧ (g.FF : ℤ) ≤ lim.space ∧
      (g.NO : ℤ) ≤ lim.space ∧ (g.FO : ℤ) ≤ lim.space ∧ (SFT : ℤ) ≤ lim.space ∧
      (SOT : ℤ) ≤ lim.space ∧ (RFT : ℤ) ≤ lim.space ∧ (ROT : ℤ) ≤ lim.space ∧
      (SIGT : ℤ) ≤ lim.space ∧ (nb : ℤ) ≤ lim.space := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_cast <;> omega
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := hvals
  have t1 : ((PG : ℤ) + 1).toNat = PG + 1 := by omega
  have t2 : ((PG : ℤ) + 2).toNat = PG + 2 := by omega
  have t3 : ((PG : ℤ) + 3).toNat = PG + 3 := by omega
  have t4 : ((PG : ℤ) + 4).toNat = PG + 4 := by omega
  have t5 : ((PG : ℤ) + 5).toNat = PG + 5 := by omega
  have t6 : ((PG : ℤ) + 6).toNat = PG + 6 := by omega
  have t7 : ((PG : ℤ) + 7).toNat = PG + 7 := by omega
  have t8 : ((PG : ℤ) + 8).toNat = PG + 8 := by omega
  have t9 : ((PG : ℤ) + 9).toNat = PG + 9 := by omega
  have t10 : ((PG : ℤ) + 10).toNat = PG + 10 := by omega
  refine Ends.setToThen (g.nK : ℤ) ?_
    (by simp [frame, Limits.Addr, abs_le, w0]; omega) (by light_time)
  refine Ends.setToThen (g.NF : ℤ) ?_
    (by simp [frame, Limits.Addr, abs_le, t1, w1]; omega) (by light_time)
  refine Ends.setToThen (g.FF : ℤ) ?_
    (by simp [frame, Limits.Addr, abs_le, t2, w2]; omega) (by light_time)
  refine Ends.setToThen (g.NO : ℤ) ?_
    (by simp [frame, Limits.Addr, abs_le, t3, w3]; omega) (by light_time)
  refine Ends.setToThen (g.FO : ℤ) ?_
    (by simp [frame, Limits.Addr, abs_le, t4, w4]; omega) (by light_time)
  refine Ends.setToThen (SFT : ℤ) ?_
    (by simp [frame, Limits.Addr, abs_le, t5, h5]; omega) (by light_time)
  refine Ends.setToThen (SOT : ℤ) ?_
    (by simp [frame, Limits.Addr, abs_le, t6, h6]; omega) (by light_time)
  refine Ends.setToThen (RFT : ℤ) ?_
    (by simp [frame, Limits.Addr, abs_le, t7, h7]; omega) (by light_time)
  refine Ends.setToThen (ROT : ℤ) ?_
    (by simp [frame, Limits.Addr, abs_le, t8, h8]; omega) (by light_time)
  refine Ends.setToThen (SIGT : ℤ) ?_
    (by simp [frame, Limits.Addr, abs_le, t9, h9]; omega) (by light_time)
  refine Ends.setToThen (nb : ℤ) ?_
    (by simp [frame, Limits.Addr, abs_le, t10, w10]; omega) (by light_time)
  -- the power table
  refine Ends.callToThen (sr2lkrePow_meets (d := d + 1) (POW := SCR) (n := 2 * Wb + 3) (μ := μ)
    hpow (by omega) hw2) (fun r1 μ1 ⟨_, hP1, hk1⟩ => ?_)
    (by simp [frame, abs_le]; omega) (by omega) (by light_time)
  have hnK : g.nK < 2 * Wb + 3 := by omega
  have e2 : ((2 ^ g.nK : ℕ) : ℤ) ≤ ((2 ^ (2 * Wb + 3) : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hnK.le
  refine Ends.setToThen ((2 ^ g.nK : ℕ) : ℤ) ?_
    (by simp [frame, Limits.Addr, abs_le, sr2lkreLow_toNat, hP1 _ hnK]; push_cast at e2 hw2 ⊢
        omega) (by light_time)
  -- the edge writer
  have G : Sr2lkreGeo lim g nb Wb SFT SOT RFT ROT SIGT SCR :=
    ⟨hok, hwb, by omega, by omega, by omega, by omega, by omega, by omega, hword⟩
  have hTop := sr2lkreTop_meets (d := d + 1) (sigOf := sigOf) (μ := μ1) (EDG := EDG) (OUTC := OUTC)
    (SCR := SCR + 2 * Wb + 3) (LOFF := LOFF) (PA := PA)
    htop hpairs hrow hs hcnt hpair he hc hall hdrow hdon hb hl hdl hr hps G inst π F v₀ j₀ hF
    (fun μ'' h'' => by
      have hag : ∀ a, (a < EDG ∨ (sr2lkreEB inst π g nb EDG ≤ a ∧ a < SCR) ∨
          SCR + sr2lkreCellsW g nb Wb ≤ a) → μ'' a = μ a := fun a ha => by
        unfold sr2lkreCellsW at ha
        rw [h'' a (by omega), hk1 a (by omega)]
      obtain ⟨tF, tO, tS⟩ := sr2lkre_parAt_fix hPL h5 h6 h7 h8 h9 h11 (μ'' := μ'')
        fun a h1 h2 => hag a (by omega)
      refine ⟨⟨tF, tO, fun b hb => ?_, fun l₁ hl₁ l₂ hl₂ => ⟨(tS l₁ hl₁ l₂ hl₂).1,
        fun r hr => ?_⟩⟩, hIn μ'' hag⟩
      · rw [h'' _ (by unfold sr2lkreCells; omega)]; exact hP1 b hb
      · have := (tS l₁ hl₁ l₂ hl₂).1
        rw [(tS l₁ hl₁ l₂ hl₂).2 r (by omega), List.getD_eq_getElem])
    hOUT (hEP.trans (by omega)) (by unfold sr2lkreCells; omega) hLs hPs
    (Or.inl (by omega)) (Or.inl (by omega)) hnR hnP (by omega)
  refine Ends.callTo hTop ?_ ⟨by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [frame, abs_le] <;> omega,
    by simp [frame, Sr2lvgPar.MF, Sr2lvgPar.MO, Nat.cast_sub hFF, Nat.cast_sub hFO]⟩
    (by omega) (by light_time)
  rintro res μ' ⟨CLS, END, r1, r2, r3, r4, r5, r6, r7⟩
  refine ⟨CLS, END, by simp [frame, r1], r2, r3, r4, r5, r6, fun a ha1 ha2 => ?_⟩
  show μ' a = μ a
  unfold sr2lkreCellsW at ha1
  rw [r7 a (by unfold sr2lkreCells at ha1 ⊢; omega) ha2, hk1 a (by omega)]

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
# Dense visible kind RAM: the rank row of a tag (`ModSr2LayVisKindDenseRamRank`)

Prefix `sr2lvkdrk`. Generic (any family). Args `[SFT, RFT, n]` with a 0/1 row
`SFT[s] = sr2lkrlMem S s` (`s < n`): writes `RFT[s] = sr2lkrlRk S n s` (the rank of `s` in `S`
if `s ∈ S`, else in `range n \ S`) by one pass with two counters (`sr2lvkdrk_meets`, time
`24n + 12`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lvkdrk_filter_succ (S : Finset ℕ) (j : ℕ) :
    (S.filter (· < j + 1)).card = (S.filter (· < j)).card + if j ∈ S then 1 else 0 := by
  split_ifs with h
  · have e : S.filter (· < j + 1) = insert j (S.filter (· < j)) := by
      ext x; simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hx, hlt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h' | rfl
        · exact Or.inr ⟨hx, h'⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hx, hlt⟩)
        · exact ⟨h, by omega⟩
        · exact ⟨hx, by omega⟩
    rw [e, card_insert_of_notMem (by simp)]
  · have e : S.filter (· < j + 1) = S.filter (· < j) := by
      ext x; simp only [mem_filter]
      constructor
      · rintro ⟨hx, hlt⟩
        refine ⟨hx, ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h' | rfl
        · exact h'
        · exact absurd hx h
      · rintro ⟨hx, hlt⟩; exact ⟨hx, by omega⟩
    rw [e, Nat.add_zero]

theorem sr2lvkdrk_compl (S : Finset ℕ) {n s : ℕ} (hs : s ≤ n) :
    ((range n \ S).filter (· < s)).card + (S.filter (· < s)).card = s := by
  have e1 : (range n \ S).filter (· < s) = range s \ S := by
    ext x; simp only [mem_filter, mem_sdiff, mem_range]
    constructor
    · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, h1⟩
  have e2 : S.filter (· < s) = range s ∩ S := by
    ext x; simp only [mem_filter, mem_inter, mem_range]; tauto
  rw [e1, e2, card_sdiff_add_card_inter, card_range]

theorem sr2lvkdrk_card_le (S : Finset ℕ) (j : ℕ) : (S.filter (· < j)).card ≤ j := by
  calc (S.filter (· < j)).card ≤ (range j).card :=
        card_le_card fun x hx => by simp only [mem_filter] at hx; exact mem_range.2 hx.2
    _ = j := card_range j

/-- The loop body. Locals: `0 SFT, 1 RFT, 2 n, 3 s, 4 c1, 5 c0`. -/
def sr2lvkdrkRound : Stmt :=
  .ite (.eq (.load (v 0 +' v 3)) (k 1))
    (.store (v 1 +' v 3) (v 4) ;; .set 4 (v 4 +' k 1))
    (.store (v 1 +' v 3) (v 5) ;; .set 5 (v 5 +' k 1))

/-- The rank procedure. -/
def sr2lvkdrkBody : Stmt :=
  .set 4 (k 0) ;; (.set 5 (k 0) ;; (Stmt.for 3 (v 2) sr2lvkdrkRound ;; .set 0 (k 0)))

/-- Time of the rank procedure. -/
def sr2lvkdrkT (n : ℕ) : ℕ := n * 24 + 12

/-- The memory after `j` slots. -/
def sr2lvkdrkM (μ : ℕ → ℤ) (S : Finset ℕ) (n RFT j : ℕ) (a : ℕ) : ℤ :=
  if RFT ≤ a ∧ a < RFT + j then sr2lkrlRk S n (a - RFT) else μ a

set_option maxHeartbeats 4000000 in
/-- **The rank procedure meets** its contract. -/
theorem sr2lvkdrk_meets {lim : Limits} {P : Program} {p d : ℕ} (hp : P[p]? = some sr2lvkdrkBody)
    {μ : ℕ → ℤ} {SFT RFT n : ℕ} {S : Finset ℕ}
    (hrow : ∀ s < n, μ (SFT + s) = sr2lkrlMem S s)
    (hdisj : SFT + n ≤ RFT ∨ RFT + n ≤ SFT)
    (hsp1 : SFT + n ≤ lim.space) (hsp2 : RFT + n ≤ lim.space)
    (hword : (lim.space : ℤ) + 1 ≤ lim.word) :
    Meets lim P p d [(SFT : ℤ), (RFT : ℤ), (n : ℤ)] μ (sr2lvkdrkT n)
      fun res μ' => res = 0 ∧ (∀ s < n, μ' (RFT + s) = sr2lkrlRk S n s) ∧
        ∀ a, a < RFT ∨ RFT + n ≤ a → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lvkdrkBody sr2lvkdrkT
  have hS0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  let I : ℕ → State → Prop := fun j σ =>
    σ = ⟨frame [(SFT : ℤ), (RFT : ℤ), (n : ℤ), (j : ℤ), ((S.filter (· < j)).card : ℤ),
      ((((range n \ S).filter (· < j)).card : ℕ) : ℤ)], sr2lvkdrkM μ S n RFT j⟩
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  refine Ends.next (n * 24 + 6) (Ends.for I n 16 ?start ?round ?done ?bound
    (by omega) (by simp only [Expr.cost]; omega)) (by simp only [Expr.cost]; omega)
  case start =>
    simp only [I, State.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [update_frame_setLocal]; simp
    · funext a; simp only [sr2lvkdrkM]; rw [if_neg (by omega)]
  case bound =>
    rintro j σ hj - rfl
    simp [frame]
  case done =>
    rintro σ - rfl
    refine Ends.setLast ?_ (by simp; omega) (by simp [Expr.cost])
    refine ⟨by simp, fun s hs => ?_, fun a ha => ?_⟩
    · simp only [sr2lvkdrkM]; rw [if_pos (by omega), show RFT + s - RFT = s by omega]
    · simp only [sr2lvkdrkM]; rw [if_neg (by omega)]
  case round =>
    rintro j σ hj - rfl
    have hc1 := sr2lvkdrk_card_le S j
    have hcc := sr2lvkdrk_compl S hj.le
    have hc1' := sr2lvkdrk_filter_succ S j
    have hc0' := sr2lvkdrk_filter_succ (range n \ S) j
    have hMj : sr2lvkdrkM μ S n RFT j (SFT + j) = sr2lkrlMem S j := by
      simp only [sr2lvkdrkM]; rw [if_neg (by omega), hrow j hj]
    have hld : sr2lvkdrkM μ S n RFT j ((SFT : ℤ) + j).toNat = sr2lkrlMem S j := by
      rw [show ((SFT : ℤ) + j).toNat = SFT + j by omega, hMj]
    have hupd : ∀ z : ℤ, z = sr2lkrlRk S n j →
        Function.update (sr2lvkdrkM μ S n RFT j) (RFT + j) z = sr2lvkdrkM μ S n RFT (j + 1) := by
      rintro z rfl
      funext a
      simp only [Function.update_apply, sr2lvkdrkM]
      by_cases ha : a = RFT + j
      · subst ha; rw [if_pos rfl, if_pos (by omega), show RFT + j - RFT = j by omega]
      · rw [if_neg ha]
        by_cases h1 : RFT ≤ a ∧ a < RFT + j
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
    by_cases hjS : j ∈ S
    · have hm : sr2lkrlMem S j = 1 := by simp [sr2lkrlMem, hjS]
      rw [hm] at hld
      have hnot : j ∉ range n \ S := by simp [hjS]
      rw [if_pos hjS] at hc1'
      rw [if_neg hnot] at hc0'
      light_if f1 f2 : True using hld
      swap
      · exact absurd trivial f2
      light_store (RFT + j) (((S.filter (· < j)).card : ℕ) : ℤ)
      light_set ((((S.filter (· < j)).card + 1 : ℕ) : ℤ))
      refine ⟨by simp, ?_⟩
      simp only [I, State.mk.injEq]
      refine ⟨?_, ?_⟩
      · rw [update_frame_setLocal]; simp only [hc1', hc0']; push_cast; simp
      · exact hupd _ (by simp [sr2lkrlRk, sr2lvgRank, hjS])
    · have hm : sr2lkrlMem S j = 0 := by simp [sr2lkrlMem, hjS]
      rw [hm] at hld
      have hin : j ∈ range n \ S := by simp [hjS, hj]
      rw [if_neg hjS] at hc1'
      rw [if_pos hin] at hc0'
      light_if f1 f2 : False using hld
      · exact absurd f1 id
      light_store (RFT + j) (((((range n \ S).filter (· < j)).card : ℕ) : ℤ))
      light_set (((((range n \ S).filter (· < j)).card + 1 : ℕ) : ℤ))
      refine ⟨by simp, ?_⟩
      simp only [I, State.mk.injEq]
      refine ⟨?_, ?_⟩
      · rw [update_frame_setLocal]; simp only [hc1', hc0']; push_cast; simp
      · exact hupd _ (by simp [sr2lkrlRk, sr2lvgRank, hjS])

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
# Dense visible kind RAM: the forbidden sets and ranks of all tags (`ModSr2LayVisKindDenseRamTags`)

Prefix `sr2lvkdtl`. Args `[PB, FR, T0, PT, ST, nT]`. The four tables are laid out from `T0`:
`SFT = T0`, `SOT = SFT + nT·NF`, `RFT = SOT + nT·NO`, `ROT = RFT + nT·NF` (total
`sr2lvkdtlTT = 2·nT·NF + 2·nT·NO`). For every tag `l < nT` (word `X l`, digits at `FR + l·Bt`):
the tag procedure, then the two rank rows (`sr2lvkdtl_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lvkdtl_mul {a b : ℕ} (n : ℕ) (h : a < b) : a * n + n ≤ b * n := by
  have := Nat.mul_le_mul_right n (show a + 1 ≤ b by omega); rw [Nat.add_mul] at this; omega

/-- The extent of the four tables. -/
def sr2lvkdtlTT (nT NF NO : ℕ) : ℕ := 2 * (nT * NF) + 2 * (nT * NO)

/-- The loop body. Locals: `0 PB, 1 FR, 2 T0, 3 PT, 4 ST, 5 nT, 6 l, 7 NF, 8 NO, 9 SOT, 10 RFT,
11 ROT, 12 junk`. -/
def sr2lvkdtlRound (iTag iRank : ℕ) : Stmt :=
  .call iTag [v 0, v 1, v 6, v 2, v 9, v 3, v 4] 12 ;;
  (.call iRank [v 2 +' v 6 *' v 7, v 10 +' v 6 *' v 7, v 7] 12 ;;
   .call iRank [v 9 +' v 6 *' v 8, v 11 +' v 6 *' v 8, v 8] 12)

/-- The all-tags procedure. -/
def sr2lvkdtlBody (nb iTag iRank : ℕ) : Stmt :=
  .set 7 (.load (v 0 +' k (sr2lvkdtE nb + 1))) ;;
  (.set 8 (.load (v 0 +' k (sr2lvkdtE nb + 3))) ;;
  (.set 9 (v 2 +' v 5 *' v 7) ;;
  (.set 10 (v 9 +' v 5 *' v 8) ;;
  (.set 11 (v 10 +' v 5 *' v 7) ;;
  (Stmt.for 6 (v 5) (sr2lvkdtlRound iTag iRank) ;; .set 0 (k 0))))))

/-- Time of the all-tags procedure. -/
def sr2lvkdtlT (nb Bt c nT : ℕ) : ℕ := nT * (sr2lvkdtT nb Bt c + 24 * Bt + 78) + 40

/-- What holds after `l` tags. -/
def Sr2lvkdtlGood {nb : ℕ} (μ μ' : ℕ → ℤ) (G : Sr2lvkdGeo nb) (X : ℕ → ℕ) (T0 nT l : ℕ) : Prop :=
  (∀ l' < l, ∀ s < G.NF, μ' (T0 + l' * G.NF + s) = sr2lkrlMem (G.SF (X l')) s ∧
    μ' (T0 + nT * G.NF + nT * G.NO + l' * G.NF + s) = sr2lkrlRk (G.SF (X l')) G.NF s) ∧
  (∀ l' < l, ∀ s < G.NO, μ' (T0 + nT * G.NF + l' * G.NO + s) = sr2lkrlMem (G.SO (X l')) s ∧
    μ' (T0 + nT * G.NF + nT * G.NO + nT * G.NF + l' * G.NO + s) =
      sr2lkrlRk (G.SO (X l')) G.NO s) ∧
  ∀ a, a < T0 ∨ T0 + sr2lvkdtlTT nT G.NF G.NO ≤ a → μ' a = μ a

set_option maxHeartbeats 16000000 in
/-- **The all-tags procedure meets** its contract. -/
theorem sr2lvkdtl_meets {lim : Limits} {P : Program}
    {p d nb iTag iRank iSec iDiv iHor iCell : ℕ}
    (hp : P[p]? = some (sr2lvkdtlBody nb iTag iRank))
    (hpT : P[iTag]? = some (sr2lvkdtBody nb iSec)) (hpR : P[iRank]? = some sr2lvkdrkBody)
    (hpS : P[iSec]? = some (sr2lvkdhsBody iDiv iHor iCell))
    (hpD : P[iDiv]? = some srDivNatBody) (hpH : P[iHor]? = some sr2lvkdhrBody)
    (hpC : P[iCell]? = some sr2lvkdeBody) (hd : d + 2 < lim.depth)
    {μ : ℕ → ℤ} {G : Sr2lvkdGeo nb} {X : ℕ → ℕ} {PB FR T0 PT ST Wt nT : ℕ}
    (hgeo : Sr2lvkdtAt μ PB G)
    (hbits : ∀ l < nT, ∀ q < G.Bt, μ (FR + l * G.Bt + q) = ((X l / 2 ^ q % 2 : ℕ) : ℤ))
    (htab : ∀ s < Wt, ∀ κ < ST, μ (PT + s * ST + κ) = (s.choose κ : ℤ))
    (hWt : G.Bt < Wt) (hST : G.Bt < ST)
    (hTP : Sr2lvkdtDisj T0 (sr2lvkdtlTT nT G.NF G.NO) PB (sr2lvkdtLen nb))
    (hTD : Sr2lvkdtDisj T0 (sr2lvkdtlTT nT G.NF G.NO) FR (nT * G.Bt))
    (hTT : Sr2lvkdtDisj T0 (sr2lvkdtlTT nT G.NF G.NO) PT (Wt * ST))
    (hspT0 : T0 + sr2lvkdtlTT nT G.NF G.NO ≤ lim.space)
    (hspD : FR + nT * G.Bt ≤ lim.space) (hspT : PT + Wt * ST ≤ lim.space)
    (hspP : PB + sr2lvkdtLen nb ≤ lim.space) (hnT : nT ≤ lim.space)
    (hword : (lim.space : ℤ) + 2 * 2 ^ Wt + (G.nc + 1) * G.Bt + (G.nc + 1) + 1 ≤ lim.word) :
    Meets lim P p d [(PB : ℤ), (FR : ℤ), (T0 : ℤ), (PT : ℤ), (ST : ℤ), (nT : ℤ)] μ
      (sr2lvkdtlT nb G.Bt (G.nc + 1) nT)
      fun res μ' => res = 0 ∧ Sr2lvkdtlGood μ μ' G X T0 nT nT := by
  refine Meets.of_body hp ?_
  unfold sr2lvkdtlBody sr2lvkdtlT
  unfold Sr2lvkdtDisj at hTP hTD hTT
  have hTTd : sr2lvkdtlTT nT G.NF G.NO = 2 * (nT * G.NF) + 2 * (nT * G.NO) := rfl
  have hBt : G.Bt = G.NF + G.NO := rfl
  have hnTB : nT * G.Bt = nT * G.NF + nT * G.NO := by rw [hBt, Nat.mul_add]
  have hLen : sr2lvkdtLen nb = sr2lvkdtE nb + 18 + nb * 3 := rfl
  have hE : sr2lvkdtE nb = 10 + 5 * nb := rfl
  have hspz : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have h2W : (1 : ℤ) ≤ 2 ^ Wt := one_le_pow₀ (by norm_num)
  have hcB0 : (0 : ℤ) ≤ ((G.nc : ℤ) + 1) * G.Bt := by positivity
  push_cast at hword
  obtain ⟨SOT, hSOT⟩ : ∃ x, x = T0 + nT * G.NF := ⟨_, rfl⟩
  obtain ⟨RFT, hRFT⟩ : ∃ x, x = T0 + nT * G.NF + nT * G.NO := ⟨_, rfl⟩
  obtain ⟨ROT, hROT⟩ : ∃ x, x = T0 + nT * G.NF + nT * G.NO + nT * G.NF := ⟨_, rfl⟩
  have hSOTz : (SOT : ℤ) = T0 + (nT : ℤ) * G.NF := by rw [hSOT]; push_cast; ring
  have hRFTz : (RFT : ℤ) = SOT + (nT : ℤ) * G.NO := by rw [hRFT, hSOT]; push_cast; ring
  have hROTz : (ROT : ℤ) = RFT + (nT : ℤ) * G.NF := by rw [hROT, hRFT]; push_cast; ring
  have hTz : ((T0 + sr2lvkdtlTT nT G.NF G.NO : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hspT0
  rw [hTTd] at hTz
  push_cast at hTz
  have hNF0 : (0 : ℤ) ≤ (nT : ℤ) * G.NF := by positivity
  have hNO0 : (0 : ℤ) ≤ (nT : ℤ) * G.NO := by positivity
  have l2 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + (((sr2lvkdtE nb : ℕ) : ℤ) + 1))
    (by push_cast; ring) hgeo.nf
  have l3 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + (((sr2lvkdtE nb : ℕ) : ℤ) + 3))
    (by push_cast; ring) hgeo.no
  have hEz : ((sr2lvkdtE nb : ℕ) : ℤ) = 10 + 5 * nb := by rw [hE]; push_cast; ring
  have hPBz : ((PB + sr2lvkdtLen nb : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hspP
  rw [hLen, hE] at hPBz
  push_cast at hPBz
  light_set (G.NF : ℤ) using l2
  light_set (G.NO : ℤ) using l3
  light_set (SOT : ℤ) using hSOTz
  light_set (RFT : ℤ) using hRFTz
  light_set (ROT : ℤ) using hROTz
  let I : ℕ → State → Prop := fun l σ => ∃ μ' : ℕ → ℤ, ∃ z12 : ℤ,
    σ = ⟨frame [(PB : ℤ), (FR : ℤ), (T0 : ℤ), (PT : ℤ), (ST : ℤ), (nT : ℤ), (l : ℤ), (G.NF : ℤ),
      (G.NO : ℤ), (SOT : ℤ), (RFT : ℤ), (ROT : ℤ), z12], μ'⟩ ∧ Sr2lvkdtlGood μ μ' G X T0 nT l
  refine Ends.next (nT * (sr2lvkdtT nb G.Bt (G.nc + 1) + 24 * G.Bt + 78) + 6)
    (Ends.for I nT (sr2lvkdtT nb G.Bt (G.nc + 1) + 24 * G.Bt + 70) ?start ?round ?done ?bound
    (by push_cast; omega) (by simp only [Expr.cost]; ring_nf; omega))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  case start =>
    refine ⟨μ, 0, ?_, fun l' hl' => absurd hl' (Nat.not_lt_zero _),
      fun l' hl' => absurd hl' (Nat.not_lt_zero _), fun a _ => rfl⟩
    simp only [State.mk.injEq, and_true]
    rw [update_frame_setLocal]
    funext i
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [frame]
  case bound =>
    rintro l σ hl - ⟨μ', z12, rfl, -⟩
    simp [frame]
  case done =>
    rintro σ - ⟨μ', z12, rfl, hG⟩
    refine Ends.setLast ?_ (by simp; linarith) (by simp [Expr.cost])
    exact ⟨by simp, hG⟩
  case round =>
    rintro l σ hl - ⟨μ', z12, rfl, hG1, hG2, hG3⟩
    have hlF := sr2lvkdtl_mul G.NF hl
    have hlO := sr2lvkdtl_mul G.NO hl
    have hlB := sr2lvkdtl_mul G.Bt hl
    have hgeo' : Sr2lvkdtAt μ' PB G := hgeo.congr fun a h1 h2 => hG3 a (by omega)
    have hT := sr2lvkdt_meets (lim := lim) (d := d + 1) (μ := μ') hpT hpS hpD hpH hpC (by omega)
      (G := G) (PB := PB) (FR := FR) (l := l) (SFT := T0) (SOT := SOT) (PT := PT) (ST := ST)
      (Wt := Wt) (X := X l) hgeo'
      (fun q hq => by rw [hG3 _ (by omega)]; exact hbits l hl q hq)
      (fun s hs κ hκ => by
        have := sr2lvkdhs_tab_lt hs hκ; rw [hG3 _ (by omega)]; exact htab s hs κ hκ)
      hWt hST (by unfold Sr2lvkdtDisj; omega) (by unfold Sr2lvkdtDisj; omega)
      (by unfold Sr2lvkdtDisj; omega) (by unfold Sr2lvkdtDisj; omega)
      (by unfold Sr2lvkdtDisj; omega) (by unfold Sr2lvkdtDisj; omega)
      (by unfold Sr2lvkdtDisj; omega) (by omega) (by omega) (by omega) hspT hspP (by linarith)
    light_call hT using hBt with r1 μ1 ⟨-, hT1, hT2, hT3⟩
    have hR1 := sr2lvkdrk_meets (lim := lim) (d := d + 1) (μ := μ1) hpR (SFT := T0 + l * G.NF)
      (RFT := RFT + l * G.NF) (n := G.NF) (S := G.SF (X l)) (fun s hs => hT1 s hs)
      (by omega) (by omega) (by omega) (by linarith)
    light_call hR1 using sr2lvkdrkT, hBt with r2 μ2 ⟨-, hR1a, hR1b⟩
    have hR2 := sr2lvkdrk_meets (lim := lim) (d := d + 1) (μ := μ2) hpR (SFT := SOT + l * G.NO)
      (RFT := ROT + l * G.NO) (n := G.NO) (S := G.SO (X l))
      (fun s hs => by rw [hR1b _ (by omega)]; exact hT2 s hs)
      (by omega) (by omega) (by omega) (by linarith)
    light_call hR2 using sr2lvkdrkT, hBt with r3 μ3 ⟨-, hR2a, hR2b⟩
    have back : ∀ a, (a < T0 + l * G.NF ∨ T0 + l * G.NF + G.NF ≤ a) →
        (a < SOT + l * G.NO ∨ SOT + l * G.NO + G.NO ≤ a) →
        (a < RFT + l * G.NF ∨ RFT + l * G.NF + G.NF ≤ a) →
        (a < ROT + l * G.NO ∨ ROT + l * G.NO + G.NO ≤ a) → μ3 a = μ' a :=
      fun a h1 h2 h3 h4 => by rw [hR2b a h4, hR1b a h3, hT3 a h1 h2]
    refine ⟨by simp, μ3, r3, ?_, ?_, ?_, ?_⟩
    · simp only [State.mk.injEq, and_true]
      rw [update_frame_setLocal]
      simp only [setLocal]
      push_cast
      rfl
    · intro l' hl' s hs
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl' with h | rfl
      · have h' := sr2lvkdtl_mul G.NF h
        obtain ⟨e1, e2⟩ := hG1 l' h s hs
        refine ⟨?_, ?_⟩
        · rw [back _ (by omega) (by omega) (by omega) (by omega), e1]
        · rw [back _ (by omega) (by omega) (by omega) (by omega), e2]
      · refine ⟨?_, ?_⟩
        · rw [hR2b _ (by omega), hR1b _ (by omega)]; exact hT1 s hs
        · rw [hR2b _ (by omega), show T0 + nT * G.NF + nT * G.NO + l' * G.NF + s =
            RFT + l' * G.NF + s by omega]; exact hR1a s hs
    · intro l' hl' s hs
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl' with h | rfl
      · have h' := sr2lvkdtl_mul G.NO h
        obtain ⟨e1, e2⟩ := hG2 l' h s hs
        refine ⟨?_, ?_⟩
        · rw [back _ (by omega) (by omega) (by omega) (by omega), e1]
        · rw [back _ (by omega) (by omega) (by omega) (by omega), e2]
      · refine ⟨?_, ?_⟩
        · rw [hR2b _ (by omega), hR1b _ (by omega), show T0 + nT * G.NF + l' * G.NO + s =
            SOT + l' * G.NO + s by omega]; exact hT2 s hs
        · rw [show T0 + nT * G.NF + nT * G.NO + nT * G.NF + l' * G.NO + s =
            ROT + l' * G.NO + s by omega]; exact hR2a s hs
    · intro a ha
      rw [back a (by omega) (by omega) (by omega) (by omega), hG3 a ha]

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
# Dense visible kind RAM: the G procedure (`ModSr2LayVisKindDenseRamGp`)

Prefix `sr2lvkdgp`. Args `[PB, FR, PG]`. Reads the geometry of the param block at `PB`
(`Sr2lvkdgpAt`), the tag digits at `FR` (`FR + l·Bt + q` = bit `q` of tag `l`), and writes the bit
geometry `Sr2lkrlParAt` at `PG` (header `PG+0..10`, then `SFT, SOT, RFT, ROT, SIGT`, then the
Pascal table `PT`, `Wt = ST = Bt + 1`). Returns `END = PG + sr2lvkdgpLen G`
(`sr2lvkdgp_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The param-block facts the G procedure reads. -/
structure Sr2lvkdgpAt {nb : ℕ} (μ : ℕ → ℤ) (PB : ℕ) (G : Sr2lvkdGeo nb) : Prop where
  tag : Sr2lvkdtAt μ PB G
  nK : μ (PB + 4) = (G.nK : ℤ)
  ff : μ (PB + (sr2lvkdtE nb + 2)) = (G.FF : ℤ)
  fo : μ (PB + (sr2lvkdtE nb + 4)) = (G.FO : ℤ)
  nT : μ (PB + (sr2lvkdtE nb + 11)) = (G.nT : ℤ)


/-- The extent of the geometry block. -/
def sr2lvkdgpLen {nb : ℕ} (G : Sr2lvkdGeo nb) : ℕ :=
  11 + sr2lvkdtlTT G.nT G.NF G.NO + G.nT * G.nT * nb + (G.Bt + 1) * (G.Bt + 1)

/-- **The stored geometry.** -/
theorem sr2lvkdgp_par {nb : ℕ} {μ : ℕ → ℤ} {G : Sr2lvkdGeo nb} {X : ℕ → ℕ}
    {PG SFT SOT RFT ROT SIGT : ℕ}
    (h0 : μ PG = (G.nK : ℤ)) (h1 : μ (PG + 1) = (G.NF : ℤ)) (h2 : μ (PG + 2) = (G.FF : ℤ))
    (h3 : μ (PG + 3) = (G.NO : ℤ)) (h4 : μ (PG + 4) = (G.FO : ℤ))
    (h5 : μ (PG + 5) = (SFT : ℤ)) (h6 : μ (PG + 6) = (SOT : ℤ)) (h7 : μ (PG + 7) = (RFT : ℤ))
    (h8 : μ (PG + 8) = (ROT : ℤ)) (h9 : μ (PG + 9) = (SIGT : ℤ)) (h10 : μ (PG + 10) = (nb : ℤ))
    (hF : ∀ l < G.nT, ∀ s < G.NF, μ (SFT + l * G.NF + s) = sr2lkrlMem (G.SF (X l)) s ∧
      μ (RFT + l * G.NF + s) = sr2lkrlRk (G.SF (X l)) G.NF s)
    (hO : ∀ l < G.nT, ∀ s < G.NO, μ (SOT + l * G.NO + s) = sr2lkrlMem (G.SO (X l)) s ∧
      μ (ROT + l * G.NO + s) = sr2lkrlRk (G.SO (X l)) G.NO s)
    (hS : ∀ l₁ < G.nT, ∀ l₂ < G.nT, ∀ j : Fin nb,
      μ (SIGT + (l₁ * G.nT + l₂) * nb + j) = (G.sigJ (X l₁) (X l₂) j : ℤ)) :
    Sr2lkrlParAt μ PG (G.par X) (fun l₁ l₂ => G.sig (X l₁) (X l₂)) nb := by
  refine ⟨SFT, SOT, RFT, ROT, SIGT, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hF, hO, ?_⟩
  intro l₁ hl₁ l₂ hl₂
  have hlen : (G.sig (X l₁) (X l₂)).length = nb := by simp [Sr2lvkdGeo.sig]
  refine ⟨hlen, fun r hr => ?_⟩
  have e := hS l₁ hl₁ l₂ hl₂ ⟨r, by rw [hlen] at hr; exact hr⟩
  simp only [Sr2lvkdGeo.sig, List.getElem_ofFn]
  exact e

theorem sr2lvkdgp_FF {nb : ℕ} (G : Sr2lvkdGeo nb) : G.FF ≤ G.NF :=
  Finset.sum_le_sum fun j _ => Nat.le_add_left _ _

theorem sr2lvkdgp_FO {nb : ℕ} (G : Sr2lvkdGeo nb) : G.FO ≤ G.NO :=
  Finset.sum_le_sum fun j _ => Nat.le_add_left _ _

theorem sr2lvkdgp_nT {nb : ℕ} (G : Sr2lvkdGeo nb) : G.nK < G.nT ∧ 1 ≤ G.nT :=
  ⟨Nat.lt_two_pow_self, Nat.one_le_two_pow⟩

/-- The postcondition of the G procedure, from the table facts and the header. -/
theorem sr2lvkdgp_post {nb : ℕ} {μ μ3 μ' : ℕ → ℤ} {G : Sr2lvkdGeo nb} {X : ℕ → ℕ}
    {PG SFT SIGT : ℕ} (hSFT : SFT = PG + 11)
    (hSIGT : SIGT = SFT + G.nT * G.NF + G.nT * G.NO + G.nT * G.NF + G.nT * G.NO)
    (hF : ∀ l < G.nT, ∀ s < G.NF, μ3 (SFT + l * G.NF + s) = sr2lkrlMem (G.SF (X l)) s ∧
      μ3 (SFT + G.nT * G.NF + G.nT * G.NO + l * G.NF + s) = sr2lkrlRk (G.SF (X l)) G.NF s)
    (hO : ∀ l < G.nT, ∀ s < G.NO, μ3 (SFT + G.nT * G.NF + l * G.NO + s) =
        sr2lkrlMem (G.SO (X l)) s ∧
      μ3 (SFT + G.nT * G.NF + G.nT * G.NO + G.nT * G.NF + l * G.NO + s) =
        sr2lkrlRk (G.SO (X l)) G.NO s)
    (hS : ∀ l₁ < G.nT, ∀ l₂ < G.nT, ∀ j : Fin nb,
      μ3 (SIGT + (l₁ * G.nT + l₂) * nb + j) = (G.sigJ (X l₁) (X l₂) j : ℤ))
    (hfr : ∀ a, a < PG ∨ PG + sr2lvkdgpLen G ≤ a → μ3 a = μ a)
    (hU : ∀ a, a < PG ∨ PG + 11 ≤ a → μ' a = μ3 a)
    (h0 : μ' PG = (G.nK : ℤ)) (h1 : μ' (PG + 1) = (G.NF : ℤ)) (h2 : μ' (PG + 2) = (G.FF : ℤ))
    (h3 : μ' (PG + 3) = (G.NO : ℤ)) (h4 : μ' (PG + 4) = (G.FO : ℤ))
    (h5 : μ' (PG + 5) = (SFT : ℤ)) (h6 : μ' (PG + 6) = ((SFT + G.nT * G.NF : ℕ) : ℤ))
    (h7 : μ' (PG + 7) = ((SFT + G.nT * G.NF + G.nT * G.NO : ℕ) : ℤ))
    (h8 : μ' (PG + 8) = ((SFT + G.nT * G.NF + G.nT * G.NO + G.nT * G.NF : ℕ) : ℤ))
    (h9 : μ' (PG + 9) = (SIGT : ℤ)) (h10 : μ' (PG + 10) = (nb : ℤ)) :
    Sr2lkrlParLoc μ' PG (PG + sr2lvkdgpLen G) (G.par X) (fun l₁ l₂ => G.sig (X l₁) (X l₂)) nb ∧
      ∀ a, a < PG ∨ PG + sr2lvkdgpLen G ≤ a → μ' a = μ a := by
  have hLd : sr2lvkdgpLen G =
      11 + (2 * (G.nT * G.NF) + 2 * (G.nT * G.NO)) + G.nT * G.nT * nb + (G.Bt + 1) * (G.Bt + 1) :=
    rfl
  rw [hLd] at hfr ⊢
  refine ⟨fun μ'' hk => ?_, fun a ha => by rw [hU a (by omega), hfr a ha]⟩
  have hk' : ∀ a, PG + 11 ≤ a → a < SIGT + G.nT * G.nT * nb → μ'' a = μ3 a := fun a h1 h2 => by
    rw [hk a (by omega) (by omega), hU a (by omega)]
  have hh : ∀ i, i < 11 → μ'' (PG + i) = μ' (PG + i) := fun i hi => hk _ (by omega) (by omega)
  refine sr2lvkdgp_par (SFT := SFT) (SOT := SFT + G.nT * G.NF)
    (RFT := SFT + G.nT * G.NF + G.nT * G.NO)
    (ROT := SFT + G.nT * G.NF + G.nT * G.NO + G.nT * G.NF) (SIGT := SIGT)
    ((hk _ le_rfl (by omega)).trans h0) ((hh 1 (by omega)).trans h1)
    ((hh 2 (by omega)).trans h2) ((hh 3 (by omega)).trans h3) ((hh 4 (by omega)).trans h4)
    ((hh 5 (by omega)).trans h5) ((hh 6 (by omega)).trans h6) ((hh 7 (by omega)).trans h7)
    ((hh 8 (by omega)).trans h8) ((hh 9 (by omega)).trans h9) ((hh 10 (by omega)).trans h10)
    (fun l hl s hs => ?_) (fun l hl s hs => ?_) (fun l₁ hl₁ l₂ hl₂ j => ?_)
  · have := sr2lvkdtl_mul G.NF hl
    exact ⟨(hk' _ (by omega) (by omega)).trans (hF l hl s hs).1,
      (hk' _ (by omega) (by omega)).trans (hF l hl s hs).2⟩
  · have := sr2lvkdtl_mul G.NO hl
    exact ⟨(hk' _ (by omega) (by omega)).trans (hO l hl s hs).1,
      (hk' _ (by omega) (by omega)).trans (hO l hl s hs).2⟩
  · have h1 := sr2lvkdtl_mul G.nT hl₁
    have h2 : l₁ * G.nT + l₂ < G.nT * G.nT := by omega
    have h3 := sr2lvkdtl_mul nb h2
    have := j.isLt
    exact (hk' _ (by omega) (by omega)).trans (hS l₁ hl₁ l₂ hl₂ j)

/-- The G procedure. Locals: `0 PB, 1 FR, 2 PG, 3 nK, 4 NF, 5 FF, 6 NO, 7 FO, 8 nT, 9 Wt, 10 SOT,
11 RFT, 12 ROT, 13 SIGT, 14 PT, 15 junk, 16 SFT`. -/
def sr2lvkdgpBody (nb iPas iTags iSigs : ℕ) : Stmt :=
  .set 3 (.load (v 0 +' k 4)) ;;
  (.set 4 (.load (v 0 +' k (sr2lvkdtE nb + 1))) ;;
  (.set 5 (.load (v 0 +' k (sr2lvkdtE nb + 2))) ;;
  (.set 6 (.load (v 0 +' k (sr2lvkdtE nb + 3))) ;;
  (.set 7 (.load (v 0 +' k (sr2lvkdtE nb + 4))) ;;
  (.set 8 (.load (v 0 +' k (sr2lvkdtE nb + 11))) ;;
  (.set 9 (.load (v 0 +' k (sr2lvkdtE nb)) +' k 1) ;;
  (.set 16 (v 2 +' k 11) ;;
  (.set 10 (v 16 +' v 8 *' v 4) ;;
  (.set 11 (v 10 +' v 8 *' v 6) ;;
  (.set 12 (v 11 +' v 8 *' v 4) ;;
  (.set 13 (v 12 +' v 8 *' v 6) ;;
  (.set 14 (v 13 +' v 8 *' v 8 *' k nb) ;;
  (.call iPas [v 9, v 9, v 14] 15 ;;
  (.call iTags [v 0, v 1, v 16, v 14, v 9, v 8] 15 ;;
  (.call iSigs [v 0, v 16, v 10, v 13, v 8] 15 ;;
  (.store (v 2) (v 3) ;;
  (.store (v 2 +' k 1) (v 4) ;;
  (.store (v 2 +' k 2) (v 5) ;;
  (.store (v 2 +' k 3) (v 6) ;;
  (.store (v 2 +' k 4) (v 7) ;;
  (.store (v 2 +' k 5) (v 16) ;;
  (.store (v 2 +' k 6) (v 10) ;;
  (.store (v 2 +' k 7) (v 11) ;;
  (.store (v 2 +' k 8) (v 12) ;;
  (.store (v 2 +' k 9) (v 13) ;;
  (.store (v 2 +' k 10) (k nb) ;;
  .set 0 (v 14 +' v 9 *' v 9)))))))))))))))))))))))))))

/-- Time of the G procedure. -/
def sr2lvkdgpT {nb : ℕ} (G : Sr2lvkdGeo nb) : ℕ :=
  sr2lvkdptT (G.Bt + 1) (G.Bt + 1) + sr2lvkdtlT nb G.Bt (G.nc + 1) G.nT +
    sr2lvkdslT nb G.Bt G.nT + 300

/-- The table addresses written by the G procedure (`SFT = PG + 11`, then `SOT, RFT, ROT, SIGT`
back to back). -/
def Sr2lvkdgpTabs {nb : ℕ} (μ : ℕ → ℤ) (PG : ℕ) (G : Sr2lvkdGeo nb) : Prop :=
  μ (PG + 5) = ((PG + 11 : ℕ) : ℤ) ∧ μ (PG + 6) = ((PG + 11 + G.nT * G.NF : ℕ) : ℤ) ∧
    μ (PG + 7) = ((PG + 11 + G.nT * G.NF + G.nT * G.NO : ℕ) : ℤ) ∧
    μ (PG + 8) = ((PG + 11 + G.nT * G.NF + G.nT * G.NO + G.nT * G.NF : ℕ) : ℤ) ∧
    μ (PG + 9) = ((PG + 11 + G.nT * G.NF + G.nT * G.NO + G.nT * G.NF + G.nT * G.NO : ℕ) : ℤ)

set_option maxHeartbeats 16000000 in
/-- **The G procedure meets** its contract: it stores the bit geometry of the tag words `X` at
`PG` and returns its end. -/
theorem sr2lvkdgp_meets {lim : Limits} {P : Program}
    {p d nb iPas iTags iSigs iTag iRank iSec iDiv iHor iCell iPair iCnt : ℕ}
    (hp : P[p]? = some (sr2lvkdgpBody nb iPas iTags iSigs))
    (hpPas : P[iPas]? = some sr2lvkdptBody)
    (hpTags : P[iTags]? = some (sr2lvkdtlBody nb iTag iRank))
    (hpSigs : P[iSigs]? = some (sr2lvkdslBody iPair))
    (hpT : P[iTag]? = some (sr2lvkdtBody nb iSec)) (hpR : P[iRank]? = some sr2lvkdrkBody)
    (hpS : P[iSec]? = some (sr2lvkdhsBody iDiv iHor iCell))
    (hpD : P[iDiv]? = some srDivNatBody) (hpH : P[iHor]? = some sr2lvkdhrBody)
    (hpC : P[iCell]? = some sr2lvkdeBody)
    (hpP : P[iPair]? = some (sr2lvkdsgBody nb iCnt)) (hpN : P[iCnt]? = some sr2lvkdctBody)
    (hd : d + 3 < lim.depth)
    {μ : ℕ → ℤ} {G : Sr2lvkdGeo nb} {X : ℕ → ℕ} {PB FR PG : ℕ}
    (hgeo : Sr2lvkdgpAt μ PB G)
    (hbits : ∀ l < G.nT, ∀ q < G.Bt, μ (FR + l * G.Bt + q) = ((X l / 2 ^ q % 2 : ℕ) : ℤ))
    (hGP : Sr2lvkdtDisj PG (sr2lvkdgpLen G) PB (sr2lvkdtLen nb))
    (hGD : Sr2lvkdtDisj PG (sr2lvkdgpLen G) FR (G.nT * G.Bt))
    (hspG : PG + sr2lvkdgpLen G ≤ lim.space) (hspD : FR + G.nT * G.Bt ≤ lim.space)
    (hspP : PB + sr2lvkdtLen nb ≤ lim.space) (hnn : G.nT * G.nT ≤ lim.space)
    (hword : (lim.space : ℤ) + 2 * 2 ^ (G.Bt + 1) + (G.nc + 1) * G.Bt + (G.nc + 1) + 1 ≤
      lim.word) :
    Meets lim P p d [(PB : ℤ), (FR : ℤ), (PG : ℤ)] μ (sr2lvkdgpT G)
      fun res μ' => res = ((PG + sr2lvkdgpLen G : ℕ) : ℤ) ∧
        Sr2lkrlParLoc μ' PG (PG + sr2lvkdgpLen G) (G.par X)
          (fun l₁ l₂ => G.sig (X l₁) (X l₂)) nb ∧
        (∀ a, a < PG ∨ PG + sr2lvkdgpLen G ≤ a → μ' a = μ a) ∧ Sr2lvkdgpTabs μ' PG G := by
  refine Meets.of_body hp ?_
  unfold sr2lvkdgpBody sr2lvkdgpT
  unfold Sr2lvkdtDisj at hGP hGD
  have hLd : sr2lvkdgpLen G =
      11 + (2 * (G.nT * G.NF) + 2 * (G.nT * G.NO)) + G.nT * G.nT * nb + (G.Bt + 1) * (G.Bt + 1) :=
    rfl
  rw [hLd] at hGP hGD hspG ⊢
  have hTTd : sr2lvkdtlTT G.nT G.NF G.NO = 2 * (G.nT * G.NF) + 2 * (G.nT * G.NO) := rfl
  have hBt : G.Bt = G.NF + G.NO := rfl
  have hnTB : G.nT * G.Bt = G.nT * G.NF + G.nT * G.NO := by rw [hBt, Nat.mul_add]
  have hLen : sr2lvkdtLen nb = sr2lvkdtE nb + 18 + nb * 3 := rfl
  have hE : sr2lvkdtE nb = 10 + 5 * nb := rfl
  have hEz : ((sr2lvkdtE nb : ℕ) : ℤ) = 10 + 5 * nb := by rw [hE]; push_cast; ring
  have hspz : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have h2W : (1 : ℤ) ≤ 2 ^ (G.Bt + 1) := one_le_pow₀ (by norm_num)
  have hcB0 : (0 : ℤ) ≤ ((G.nc : ℤ) + 1) * G.Bt := by positivity
  have hBB : G.Bt ≤ (G.Bt + 1) * (G.Bt + 1) := by nlinarith
  have hPBz : ((PB + sr2lvkdtLen nb : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hspP
  rw [hLen, hE] at hPBz
  push_cast at hPBz hword
  have hGz : ((PG + (11 + (2 * (G.nT * G.NF) + 2 * (G.nT * G.NO)) + G.nT * G.nT * nb +
      (G.Bt + 1) * (G.Bt + 1)) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hspG
  push_cast at hGz
  have hnnz : ((G.nT : ℤ) * G.nT) ≤ lim.space := by exact_mod_cast hnn
  have hNF0 : (0 : ℤ) ≤ (G.nT : ℤ) * G.NF := by positivity
  have hNO0 : (0 : ℤ) ≤ (G.nT : ℤ) * G.NO := by positivity
  have hnn0 : (0 : ℤ) ≤ (G.nT : ℤ) * G.nT * nb := by positivity
  have hWW0 : (0 : ℤ) ≤ ((G.Bt : ℤ) + 1) * (G.Bt + 1) := by positivity
  have hnT1 : G.nT ≤ G.nT * G.nT := by
    rcases Nat.eq_zero_or_pos G.nT with h | h
    · rw [h]
    · exact Nat.le_mul_of_pos_left _ h
  obtain ⟨SFT, hSFT⟩ : ∃ x, x = PG + 11 := ⟨_, rfl⟩
  obtain ⟨SOT, hSOT⟩ : ∃ x, x = SFT + G.nT * G.NF := ⟨_, rfl⟩
  obtain ⟨RFT, hRFT⟩ : ∃ x, x = SFT + G.nT * G.NF + G.nT * G.NO := ⟨_, rfl⟩
  obtain ⟨ROT, hROT⟩ : ∃ x, x = SFT + G.nT * G.NF + G.nT * G.NO + G.nT * G.NF := ⟨_, rfl⟩
  obtain ⟨SIGT, hSIGT⟩ : ∃ x, x = ROT + G.nT * G.NO := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ x, x = SIGT + G.nT * G.nT * nb := ⟨_, rfl⟩
  have hSFTz : (SFT : ℤ) = PG + 11 := by rw [hSFT]; push_cast; ring
  have hSOTz : (SOT : ℤ) = SFT + (G.nT : ℤ) * G.NF := by rw [hSOT]; push_cast; ring
  have hRFTz : (RFT : ℤ) = SOT + (G.nT : ℤ) * G.NO := by rw [hRFT, hSOT]; push_cast; ring
  have hROTz : (ROT : ℤ) = RFT + (G.nT : ℤ) * G.NF := by rw [hROT, hRFT]; push_cast; ring
  have hSIGTz : (SIGT : ℤ) = ROT + (G.nT : ℤ) * G.NO := by rw [hSIGT]; push_cast; ring
  have hPTz : (PT : ℤ) = SIGT + (G.nT : ℤ) * G.nT * nb := by rw [hPT]; push_cast; ring
  have hbd : SFT ≤ lim.space ∧ SOT ≤ lim.space ∧ RFT ≤ lim.space ∧ ROT ≤ lim.space ∧
      SIGT ≤ lim.space ∧ PT ≤ lim.space ∧ PT + (G.Bt + 1) * (G.Bt + 1) ≤ lim.space := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hbd
  have z1 : (SFT : ℤ) ≤ lim.space := by exact_mod_cast b1
  have z2 : (SOT : ℤ) ≤ lim.space := by exact_mod_cast b2
  have z3 : (RFT : ℤ) ≤ lim.space := by exact_mod_cast b3
  have z4 : (ROT : ℤ) ≤ lim.space := by exact_mod_cast b4
  have z5 : (SIGT : ℤ) ≤ lim.space := by exact_mod_cast b5
  have z6 : (PT : ℤ) ≤ lim.space := by exact_mod_cast b6
  have z7 : ((PT + (G.Bt + 1) * (G.Bt + 1) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast b7
  push_cast at z7
  have hBt1 : G.Bt + 1 ≤ (G.Bt + 1) * (G.Bt + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have z8 : (G.Bt : ℤ) + 1 ≤ lim.space := by
    exact_mod_cast (show G.Bt + 1 ≤ lim.space by omega)
  have l0 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + 4) (by push_cast; ring) hgeo.nK
  have l1 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + (((sr2lvkdtE nb : ℕ) : ℤ) + 1))
    (by push_cast; ring) hgeo.tag.nf
  have l2 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + (((sr2lvkdtE nb : ℕ) : ℤ) + 2))
    (by push_cast; ring) hgeo.ff
  have l3 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + (((sr2lvkdtE nb : ℕ) : ℤ) + 3))
    (by push_cast; ring) hgeo.tag.no
  have l4 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + (((sr2lvkdtE nb : ℕ) : ℤ) + 4))
    (by push_cast; ring) hgeo.fo
  have l5 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + (((sr2lvkdtE nb : ℕ) : ℤ) + 11))
    (by push_cast; ring) hgeo.nT
  have l6 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + ((sr2lvkdtE nb : ℕ) : ℤ))
    (by push_cast; ring) hgeo.tag.bt
  light_set (G.nK : ℤ) using l0
  light_set (G.NF : ℤ) using l1
  light_set (G.FF : ℤ) using l2
  light_set (G.NO : ℤ) using l3
  light_set (G.FO : ℤ) using l4
  light_set (G.nT : ℤ) using l5
  light_set ((G.Bt : ℤ) + 1) using l6, hgeo.tag.bt
  light_set (SFT : ℤ) using hSFTz
  light_set (SOT : ℤ) using hSOTz
  light_set (RFT : ℤ) using hRFTz
  light_set (ROT : ℤ) using hROTz
  light_set (SIGT : ℤ) using hSIGTz
  light_set (PT : ℤ) using hPTz
  have hFF := sr2lvkdgp_FF G
  have hFO := sr2lvkdgp_FO G
  obtain ⟨hnK, hnT1'⟩ := sr2lvkdgp_nT G
  have hNFs : G.NF ≤ G.nT * G.NF := Nat.le_mul_of_pos_left _ hnT1'
  have hNOs : G.NO ≤ G.nT * G.NO := Nat.le_mul_of_pos_left _ hnT1'
  -- Pascal
  have hPas := sr2lvkdpt_meets (lim := lim) (d := d + 1) (μ := μ) hpPas (W := G.Bt + 1)
    (ST := G.Bt + 1) (PT := PT) (by omega) (by push_cast; linarith)
  light_call hPas using hBt with r1 μ1 ⟨-, hA1, hA2⟩
  -- the tags
  have hTg := sr2lvkdtl_meets (lim := lim) (d := d + 1) (μ := μ1) hpTags hpT hpR hpS hpD hpH hpC
    (by omega) (G := G) (X := X) (PB := PB) (FR := FR) (T0 := SFT) (PT := PT) (ST := G.Bt + 1)
    (Wt := G.Bt + 1) (nT := G.nT)
    (hgeo.tag.congr fun a h1 h2 => hA2 a (by unfold sr2lvkdtLen sr2lvkdtE at h2; omega))
    (fun l hl q hq => by
      have := sr2lvkdtl_mul G.Bt hl; rw [hA2 _ (by omega)]; exact hbits l hl q hq)
    hA1 (by omega) (by omega)
    (by unfold Sr2lvkdtDisj; rw [hTTd]; unfold sr2lvkdtLen sr2lvkdtE at *; omega)
    (by unfold Sr2lvkdtDisj; rw [hTTd]; omega) (by unfold Sr2lvkdtDisj; rw [hTTd]; omega)
    (by rw [hTTd]; omega) hspD (by omega) hspP (by omega) (by push_cast; linarith)
  light_call hTg using hBt with r2 μ2 ⟨-, hT1, hT2, hT3⟩
  rw [hTTd] at hT3
  -- the signatures
  have hSg := sr2lvkdsl_meets (lim := lim) (d := d + 1) (μ := μ2) hpSigs hpP hpN (by omega)
    (G := G) (X := X) (PB := PB) (SFT := SFT) (SOT := SOT) (SIGT := SIGT) (nT := G.nT)
    (hgeo.tag.congr fun a h1 h2 => by
      unfold sr2lvkdtLen sr2lvkdtE at h2
      rw [hT3 a (by omega), hA2 a (by omega)])
    (fun l hl s hs => (hT1 l hl s hs).1)
    (fun l hl s hs => by rw [hSOT]; exact (hT2 l hl s hs).1)
    (by unfold Sr2lvkdtDisj; unfold sr2lvkdtLen sr2lvkdtE at *; omega)
    (by unfold Sr2lvkdtDisj; omega) (by unfold Sr2lvkdtDisj; omega)
    (by omega) (by omega) (by omega) hspP hnn (by omega) (by linarith)
  light_call hSg using hBt with r3 μ3 ⟨-, hS1, hS2⟩
  -- the header
  have hPGz : (PG : ℤ) + 11 ≤ lim.space := by linarith
  have hnKz : (G.nK : ℤ) ≤ lim.space := by exact_mod_cast (show G.nK ≤ lim.space by omega)
  have hFFz : (G.FF : ℤ) ≤ lim.space := by exact_mod_cast (show G.FF ≤ lim.space by omega)
  have hFOz : (G.FO : ℤ) ≤ lim.space := by exact_mod_cast (show G.FO ≤ lim.space by omega)
  have hNFz : (G.NF : ℤ) ≤ lim.space := by exact_mod_cast (show G.NF ≤ lim.space by omega)
  have hNOz : (G.NO : ℤ) ≤ lim.space := by exact_mod_cast (show G.NO ≤ lim.space by omega)
  have hnbz : (nb : ℤ) ≤ lim.space := by linarith
  have hTabz : (SIGT : ℤ) ≤ lim.space := by
    exact_mod_cast (show SIGT ≤ lim.space by omega)
  light_store PG (G.nK : ℤ)
  light_store (PG + 1) (G.NF : ℤ)
  light_store (PG + 2) (G.FF : ℤ)
  light_store (PG + 3) (G.NO : ℤ)
  light_store (PG + 4) (G.FO : ℤ)
  light_store (PG + 5) (SFT : ℤ)
  light_store (PG + 6) (SOT : ℤ)
  light_store (PG + 7) (RFT : ℤ)
  light_store (PG + 8) (ROT : ℤ)
  light_store (PG + 9) (SIGT : ℤ)
  light_store (PG + 10) (nb : ℤ)
  light_set ((PT : ℤ) + ((G.Bt : ℤ) + 1) * ((G.Bt : ℤ) + 1))
  refine ⟨?_, (sr2lvkdgp_post (μ := μ) (μ3 := μ3) hSFT (by omega)
    (fun l hl s hs => by
      have := sr2lvkdtl_mul G.NF hl
      exact ⟨(hS2 _ (by omega)).trans (hT1 l hl s hs).1,
        (hS2 _ (by omega)).trans (hT1 l hl s hs).2⟩)
    (fun l hl s hs => by
      have := sr2lvkdtl_mul G.NO hl
      exact ⟨(hS2 _ (by omega)).trans (hT2 l hl s hs).1,
        (hS2 _ (by omega)).trans (hT2 l hl s hs).2⟩)
    hS1
    (fun a ha => by
      rw [sr2lvkdgpLen] at ha
      rw [hS2 a (by omega), hT3 a (by omega), hA2 a (by omega)])
    (fun a ha => by simp only [Function.update_apply]; split_ifs <;> first | omega | rfl)
    (by simp [Function.update_apply]) (by simp [Function.update_apply])
    (by simp [Function.update_apply]) (by simp [Function.update_apply])
    (by simp [Function.update_apply]) (by simp [Function.update_apply])
    (by simp [Function.update_apply, hSOT]) (by simp [Function.update_apply, hRFT])
    (by simp [Function.update_apply, hROT]) (by simp [Function.update_apply])
    (by simp [Function.update_apply])).1, (sr2lvkdgp_post (μ := μ) (μ3 := μ3) hSFT (by omega)
    (fun l hl s hs => by
      have := sr2lvkdtl_mul G.NF hl
      exact ⟨(hS2 _ (by omega)).trans (hT1 l hl s hs).1,
        (hS2 _ (by omega)).trans (hT1 l hl s hs).2⟩)
    (fun l hl s hs => by
      have := sr2lvkdtl_mul G.NO hl
      exact ⟨(hS2 _ (by omega)).trans (hT2 l hl s hs).1,
        (hS2 _ (by omega)).trans (hT2 l hl s hs).2⟩)
    hS1
    (fun a ha => by
      rw [sr2lvkdgpLen] at ha
      rw [hS2 a (by omega), hT3 a (by omega), hA2 a (by omega)])
    (fun a ha => by simp only [Function.update_apply]; split_ifs <;> first | omega | rfl)
    (by simp [Function.update_apply]) (by simp [Function.update_apply])
    (by simp [Function.update_apply]) (by simp [Function.update_apply])
    (by simp [Function.update_apply]) (by simp [Function.update_apply])
    (by simp [Function.update_apply, hSOT]) (by simp [Function.update_apply, hRFT])
    (by simp [Function.update_apply, hROT]) (by simp [Function.update_apply])
    (by simp [Function.update_apply])).2,
    by simp [Function.update_apply, hSFT],
    by simp [Function.update_apply, hSOT, hSFT],
    by simp [Function.update_apply, hRFT, hSFT],
    by simp [Function.update_apply, hROT, hSFT],
    by simp [Function.update_apply, hSIGT, hROT, hSFT]⟩
  rw [hPT, hSIGT, hROT, hSFT]
  simp [frame, setLocal]
  ring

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
# Dense visible kind RAM: size bounds of the geometry (`ModSr2LayVisKindDenseRamSz`)

Prefix `sr2lvkdsz`. Uniform (in the instance) bounds on the dense section geometry
`G = sr2lvkdGeoOf L W N es` in terms of `n = log₂ N`: `G.nK ≤ cK·n`, `G.Bt ≤ cB·n`, so
`G.nT ≤ N^cK` and `2^G.Bt ≤ N^cB` (`N ≥ 1`). Used for the `Need` of the consumers.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- `⌊λ c n⌋₊ ≤ ⌈|c|⌉₊ n` for `λ ∈ [0, 1]`. -/
theorem sr2lvkdsz_floor {lam c : ℚ} (n : ℕ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ⌊lam * c * (n : ℚ)⌋₊ ≤ ⌈|c|⌉₊ * n := by
  have hc : c ≤ (⌈|c|⌉₊ : ℚ) := (le_abs_self c).trans (Nat.le_ceil _)
  have hc0 : (0 : ℚ) ≤ ⌈|c|⌉₊ := Nat.cast_nonneg _
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  have : lam * c * n ≤ ((⌈|c|⌉₊ * n : ℕ) : ℚ) := by
    push_cast
    rcases le_or_gt c 0 with h | h
    · have : lam * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 h
      nlinarith
    · have : lam * c ≤ ⌈|c|⌉₊ := by nlinarith
      nlinarith
  exact (Nat.floor_le_floor this).trans (by rw [Nat.floor_natCast])

/-- The bit-width constant `cB`. -/
noncomputable def sr2lvkdszB (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ :=
  ∑ j, (⌈|(W j).m|⌉₊ + ⌈|(W j).f|⌉₊ + ⌈|(L.blk j).s.R - (W j).m|⌉₊ + ⌈|(W j).o|⌉₊)

/-- The tag-width constant `cK`. -/
noncomputable def sr2lvkdszK (L : Sr2LaySpec) : ℕ := ∑ j, ⌈|sr2stBlockK (L.blk j)|⌉₊

theorem sr2lvkdsz_Bt {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es)) :
    (sr2lvkdGeoOf L W N es).Bt ≤ sr2lvkdszB L W * Nat.log2 N := by
  have hl0 := hL.lam_nonneg _ hdom
  have hl1 : ∀ j, L.lam (sr2lvkdXs N es) j ≤ 1 := fun j => by
    have hs := hL.lam_sum _ hdom
    have := Finset.single_le_sum (f := fun j => L.lam (sr2lvkdXs N es) j)
      (fun i _ => hl0 i) (Finset.mem_univ j)
    linarith
  unfold Sr2lvkdGeo.Bt Sr2lvkdGeo.NF Sr2lvkdGeo.NO Sr2lvkdGeo.wF Sr2lvkdGeo.wO sr2lvkdszB
  rw [← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [sr2lvkdGeoOf]
  have a1 := sr2lvkdsz_floor (c := (W j).m) (Nat.log2 N) (hl0 j) (hl1 j)
  have a2 := sr2lvkdsz_floor (c := (W j).f) (Nat.log2 N) (hl0 j) (hl1 j)
  have a3 := sr2lvkdsz_floor (c := (L.blk j).s.R - (W j).m) (Nat.log2 N) (hl0 j) (hl1 j)
  have a4 := sr2lvkdsz_floor (c := (W j).o) (Nat.log2 N) (hl0 j) (hl1 j)
  nlinarith

theorem sr2lvkdsz_nK {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es)) :
    (sr2lvkdGeoOf L W N es).nK ≤ sr2lvkdszK L * Nat.log2 N := by
  have hl0 := hL.lam_nonneg _ hdom
  have hl1 : ∀ j, L.lam (sr2lvkdXs N es) j ≤ 1 := fun j => by
    have hs := hL.lam_sum _ hdom
    have := Finset.single_le_sum (f := fun j => L.lam (sr2lvkdXs N es) j)
      (fun i _ => hl0 i) (Finset.mem_univ j)
    linarith
  simp only [sr2lvkdGeoOf]
  have hk : L.k (sr2lvkdXs N es) ≤ (sr2lvkdszK L : ℚ) := by
    unfold Sr2LaySpec.k Sr2LaySpec.mix sr2lvkdszK
    push_cast
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := (le_abs_self (sr2stBlockK (L.blk j))).trans (Nat.le_ceil _)
    have h2 : (0 : ℚ) ≤ ⌈|sr2stBlockK (L.blk j)|⌉₊ := Nat.cast_nonneg _
    rcases le_or_gt (sr2stBlockK (L.blk j)) 0 with h | h
    · nlinarith [hl0 j]
    · nlinarith [hl0 j, hl1 j]
  have hn : (0 : ℚ) ≤ Nat.log2 N := Nat.cast_nonneg _
  have : L.k (sr2lvkdXs N es) * (Nat.log2 N : ℚ) ≤ ((sr2lvkdszK L * Nat.log2 N : ℕ) : ℚ) := by
    push_cast; nlinarith
  exact (Nat.floor_le_floor this).trans (by rw [Nat.floor_natCast])


theorem sr2lvkdsz_nc (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (N : ℕ) (es : List ℕ) :
    (sr2lvkdGeoOf L W N es).nc ≤ Nat.log2 N := Nat.div_le_self _ _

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
# Projected visible kind RAM: the dense-layout descriptor (`ModSr2LayVisKindProjRamDd`)

Prefix `sr2lvkpra`. Args `[PB, CD, DD]`. From the projected param block at `PB` (group `g` at
`PB + 32 + 16 g + (0 … 5)` = `mF, fF, mO, fO, offF, offO` of the dense part `Gd`, header
`PB + (5, 7, 12, 15, 18)` = `NFd, NOd, t, nc, RW0`) and the cell descriptor at `CD`
(`Sr2lvkprbAt`), it writes at `DD` the dense param layout `Sr2lvkdtAt DD Gd` (read by the dense
tag procedure `sr2lvkdt_meets`), and the extension `Sr2lvkpraExt` at
`DD + sr2lvkdtLen nb + …`: `t, RW0`, then per group `p0 g` and the cell slot width
`ncl g · Lc g` (`sr2lvkpra_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The extent of the descriptor. -/
def sr2lvkpraLen (nb : ℕ) : ℕ := sr2lvkdtLen nb + 2 + 2 * nb

/-- What the descriptor writer reads from the projected param block. -/
structure Sr2lvkpraIn {nb : ℕ} (μ : ℕ → ℤ) (PB CD : ℕ) (G : Sr2lvkdGeo nb) (D : Sr2lvkprbD)
    (t : ℕ) : Prop where
  mF : ∀ j : Fin nb, μ (PB + (32 + j.val * 16)) = (G.mF j : ℤ)
  fF : ∀ j : Fin nb, μ (PB + (33 + j.val * 16)) = (G.fF j : ℤ)
  mO : ∀ j : Fin nb, μ (PB + (34 + j.val * 16)) = (G.mO j : ℤ)
  fO : ∀ j : Fin nb, μ (PB + (35 + j.val * 16)) = (G.fO j : ℤ)
  offF : ∀ j : Fin nb, μ (PB + (36 + j.val * 16)) = (G.offF j : ℤ)
  offO : ∀ j : Fin nb, μ (PB + (37 + j.val * 16)) = (G.offO j : ℤ)
  nf : μ (PB + 5) = (G.NF : ℤ)
  no : μ (PB + 7) = (G.NO : ℤ)
  t : μ (PB + 12) = (t : ℤ)
  nc : μ (PB + 15) = (G.nc : ℤ)
  rw0 : μ (PB + 18) = (D.p0 nb : ℤ)
  cat : Sr2lvkprbAt μ PB CD nb D

/-- The extension cells. -/
structure Sr2lvkpraExt (μ : ℕ → ℤ) (DD nb : ℕ) (D : Sr2lvkprbD) (t : ℕ) : Prop where
  t : μ (DD + sr2lvkdtLen nb) = (t : ℤ)
  rw0 : μ (DD + (sr2lvkdtLen nb + 1)) = (D.p0 nb : ℤ)
  p0 : ∀ g < nb, μ (DD + (sr2lvkdtLen nb + 2 + g * 2)) = (D.p0 g : ℤ)
  w : ∀ g < nb, μ (DD + (sr2lvkdtLen nb + 3 + g * 2)) = ((D.ncl g * D.Lc g : ℕ) : ℤ)

theorem Sr2lvkpraExt.congr {μ μ' : ℕ → ℤ} {DD nb : ℕ} {D : Sr2lvkprbD} {t : ℕ}
    (h : Sr2lvkpraExt μ DD nb D t)
    (hk : ∀ a, DD + sr2lvkdtLen nb ≤ a → a < DD + sr2lvkpraLen nb → μ' a = μ a) :
    Sr2lvkpraExt μ' DD nb D t := by
  unfold sr2lvkpraLen at hk
  refine ⟨?_, ?_, fun g hg => ?_, fun g hg => ?_⟩
  · rw [hk _ (by omega) (by omega)]; exact h.t
  · rw [hk _ (by omega) (by omega)]; exact h.rw0
  · rw [hk _ (by omega) (by omega)]; exact h.p0 g hg
  · rw [hk _ (by omega) (by omega)]; exact h.w g hg

/-- The address of value `r < 8` of group `j`. -/
def sr2lvkpraA (nb DD j : ℕ) : ℕ → ℕ
  | 0 => DD + (10 + j * 5)
  | 1 => DD + (11 + j * 5)
  | 2 => DD + (12 + j * 5)
  | 3 => DD + (13 + j * 5)
  | 4 => DD + (sr2lvkdtE nb + 16 + j * 3)
  | 5 => DD + (sr2lvkdtE nb + 17 + j * 3)
  | 6 => DD + (sr2lvkdtLen nb + 2 + j * 2)
  | _ => DD + (sr2lvkdtLen nb + 3 + j * 2)

/-- The value `r < 8` of group `j`. -/
def sr2lvkpraV {nb : ℕ} (G : Sr2lvkdGeo nb) (D : Sr2lvkprbD) (j : ℕ) : ℕ → ℤ
  | 0 => (sr2lvkdtN G.mF j : ℤ)
  | 1 => (sr2lvkdtN G.fF j : ℤ)
  | 2 => (sr2lvkdtN G.mO j : ℤ)
  | 3 => (sr2lvkdtN G.fO j : ℤ)
  | 4 => (sr2lvkdtN G.offF j : ℤ)
  | 5 => (sr2lvkdtN G.offO j : ℤ)
  | 6 => (D.p0 j : ℤ)
  | _ => ((D.ncl j * D.Lc j : ℕ) : ℤ)

theorem sr2lvkpra_A_inj {nb DD j j' r r' : ℕ} (hj : j < nb) (hj' : j' < nb) (hr : r < 8)
    (hr' : r' < 8) (h : sr2lvkpraA nb DD j' r = sr2lvkpraA nb DD j r') : j' = j ∧ r = r' := by
  have hE : sr2lvkdtE nb = 10 + 5 * nb := rfl
  have hL : sr2lvkdtLen nb = 10 + 5 * nb + 18 + nb * 3 := rfl
  interval_cases r <;> interval_cases r' <;> simp only [sr2lvkpraA, hE, hL] at h <;> omega

theorem sr2lvkpra_A_lt {nb DD j r : ℕ} (hj : j < nb) (hr : r < 8) :
    DD + 10 ≤ sr2lvkpraA nb DD j r ∧ sr2lvkpraA nb DD j r < DD + sr2lvkpraLen nb ∧
      (sr2lvkpraA nb DD j r < DD + sr2lvkdtE nb ∨
        (DD + sr2lvkdtE nb + 16 ≤ sr2lvkpraA nb DD j r ∧
          sr2lvkpraA nb DD j r < DD + sr2lvkdtLen nb) ∨
      DD + sr2lvkdtLen nb + 2 ≤ sr2lvkpraA nb DD j r) := by
  have hE : sr2lvkdtE nb = 10 + 5 * nb := rfl
  have hL : sr2lvkdtLen nb = 10 + 5 * nb + 18 + nb * 3 := rfl
  unfold sr2lvkpraLen
  interval_cases r <;> simp only [sr2lvkpraA, hE, hL] <;> omega

/-- The eight stores of round `j`. -/
def sr2lvkpraU (μ : ℕ → ℤ) (A : ℕ → ℕ) (V : ℕ → ℤ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update μ
    (A 0) (V 0)) (A 1) (V 1)) (A 2) (V 2)) (A 3) (V 3)) (A 4) (V 4)) (A 5) (V 5)) (A 6) (V 6))
    (A 7) (V 7)

theorem sr2lvkpra_U_out (μ : ℕ → ℤ) (A : ℕ → ℕ) (V : ℕ → ℤ) (a : ℕ)
    (ha : ∀ r < 8, a ≠ A r) : sr2lvkpraU μ A V a = μ a := by
  have := ha 0 (by norm_num); have := ha 1 (by norm_num); have := ha 2 (by norm_num)
  have := ha 3 (by norm_num); have := ha 4 (by norm_num); have := ha 5 (by norm_num)
  have := ha 6 (by norm_num); have := ha 7 (by norm_num)
  unfold sr2lvkpraU
  simp only [Function.update_apply]
  split_ifs <;> first | (exfalso; contradiction) | rfl

theorem sr2lvkpra_U_step {μ : ℕ → ℤ} (A : ℕ → ℕ → ℕ) (V : ℕ → ℕ → ℤ) (j : ℕ)
    (hinj : ∀ j' r r', j' ≤ j → r < 8 → r' < 8 → A j' r = A j r' → j' = j ∧ r = r')
    (hQ : ∀ j' < j, ∀ r < 8, μ (A j' r) = V j' r) :
    ∀ j' < j + 1, ∀ r < 8, sr2lvkpraU μ (A j) (V j) (A j' r) = V j' r := by
  intro j' hj' r hr
  have key : ∀ r', r' < 8 → A j' r = A j r' → V j r' = V j' r := by
    intro r' hr' h
    obtain ⟨rfl, rfl⟩ := hinj j' r r' (by omega) hr hr' h
    rfl
  unfold sr2lvkpraU
  simp only [Function.update_apply]
  split_ifs with h7 h6 h5 h4 h3 h2 h1 h0
  · exact key 7 (by norm_num) h7
  · exact key 6 (by norm_num) h6
  · exact key 5 (by norm_num) h5
  · exact key 4 (by norm_num) h4
  · exact key 3 (by norm_num) h3
  · exact key 2 (by norm_num) h2
  · exact key 1 (by norm_num) h1
  · exact key 0 (by norm_num) h0
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hlt | rfl
    · exact hQ j' hlt r hr
    · exfalso
      interval_cases r
      exacts [h0 rfl, h1 rfl, h2 rfl, h3 rfl, h4 rfl, h5 rfl, h6 rfl, h7 rfl]

/-- The round. Locals: `0 PB, 1 CD, 2 DD, 3 j, 4 … 11` the eight values. -/
def sr2lvkpraRound (nb : ℕ) : Stmt :=
  .set 4 (.load (v 0 +' k 32 +' v 3 *' k 16)) ;;
  (.set 5 (.load (v 0 +' k 33 +' v 3 *' k 16)) ;;
  (.set 6 (.load (v 0 +' k 34 +' v 3 *' k 16)) ;;
  (.set 7 (.load (v 0 +' k 35 +' v 3 *' k 16)) ;;
  (.set 8 (.load (v 0 +' k 36 +' v 3 *' k 16)) ;;
  (.set 9 (.load (v 0 +' k 37 +' v 3 *' k 16)) ;;
  (.set 10 (.load (v 0 +' k 40 +' v 3 *' k 16)) ;;
  (.set 11 (.load (v 1 +' v 3 *' k 8) *' .load (v 0 +' k 39 +' v 3 *' k 16) *'
    .load (v 1 +' k 3 +' v 3 *' k 8)) ;;
  (.store (v 2 +' k 10 +' v 3 *' k 5) (v 4) ;;
  (.store (v 2 +' k 11 +' v 3 *' k 5) (v 5) ;;
  (.store (v 2 +' k 12 +' v 3 *' k 5) (v 6) ;;
  (.store (v 2 +' k 13 +' v 3 *' k 5) (v 7) ;;
  (.store (v 2 +' k (sr2lvkdtE nb + 16) +' v 3 *' k 3) (v 8) ;;
  (.store (v 2 +' k (sr2lvkdtE nb + 17) +' v 3 *' k 3) (v 9) ;;
  (.store (v 2 +' k (sr2lvkdtLen nb + 2) +' v 3 *' k 2) (v 10) ;;
  .store (v 2 +' k (sr2lvkdtLen nb + 3) +' v 3 *' k 2) (v 11)))))))))))))))

/-- The header stores (before the loop). -/
def sr2lvkpraH (μ : ℕ → ℤ) (DD nb : ℕ) (v0 v1 v3 v7 w0 w1 : ℤ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update μ (DD + sr2lvkdtE nb) v0) (DD + (sr2lvkdtE nb + 1)) v1)
    (DD + (sr2lvkdtE nb + 3)) v3) (DD + (sr2lvkdtE nb + 7)) v7) (DD + sr2lvkdtLen nb) w0)
    (DD + (sr2lvkdtLen nb + 1)) w1

theorem sr2lvkpra_H_out (μ : ℕ → ℤ) (DD nb : ℕ) (v0 v1 v3 v7 w0 w1 : ℤ) (a : ℕ)
    (h0 : a ≠ DD + sr2lvkdtE nb) (h1 : a ≠ DD + (sr2lvkdtE nb + 1))
    (h3 : a ≠ DD + (sr2lvkdtE nb + 3)) (h7 : a ≠ DD + (sr2lvkdtE nb + 7))
    (h8 : a ≠ DD + sr2lvkdtLen nb) (h9 : a ≠ DD + (sr2lvkdtLen nb + 1)) :
    sr2lvkpraH μ DD nb v0 v1 v3 v7 w0 w1 a = μ a := by
  unfold sr2lvkpraH
  rw [Function.update_of_ne h9, Function.update_of_ne h8, Function.update_of_ne h7,
    Function.update_of_ne h3, Function.update_of_ne h1, Function.update_of_ne h0]

theorem sr2lvkpra_H_vals (μ : ℕ → ℤ) (DD nb : ℕ) (v0 v1 v3 v7 w0 w1 : ℤ) :
    sr2lvkpraH μ DD nb v0 v1 v3 v7 w0 w1 (DD + sr2lvkdtE nb) = v0 ∧
    sr2lvkpraH μ DD nb v0 v1 v3 v7 w0 w1 (DD + (sr2lvkdtE nb + 1)) = v1 ∧
    sr2lvkpraH μ DD nb v0 v1 v3 v7 w0 w1 (DD + (sr2lvkdtE nb + 3)) = v3 ∧
    sr2lvkpraH μ DD nb v0 v1 v3 v7 w0 w1 (DD + (sr2lvkdtE nb + 7)) = v7 ∧
    sr2lvkpraH μ DD nb v0 v1 v3 v7 w0 w1 (DD + sr2lvkdtLen nb) = w0 ∧
    sr2lvkpraH μ DD nb v0 v1 v3 v7 w0 w1 (DD + (sr2lvkdtLen nb + 1)) = w1 := by
  have hL : sr2lvkdtLen nb = sr2lvkdtE nb + 18 + nb * 3 := rfl
  unfold sr2lvkpraH
  generalize sr2lvkdtLen nb = Ln at hL ⊢
  generalize sr2lvkdtE nb = E at hL ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_self]

/-- Group cells avoid the header cells and lie in the descriptor. -/
theorem sr2lvkpra_A_hdr {nb DD j r : ℕ} (hj : j < nb) (hr : r < 8) :
    sr2lvkpraA nb DD j r ≠ DD + sr2lvkdtE nb ∧ sr2lvkpraA nb DD j r ≠ DD + (sr2lvkdtE nb + 1) ∧
    sr2lvkpraA nb DD j r ≠ DD + (sr2lvkdtE nb + 3) ∧
    sr2lvkpraA nb DD j r ≠ DD + (sr2lvkdtE nb + 7) ∧
    sr2lvkpraA nb DD j r ≠ DD + sr2lvkdtLen nb ∧
    sr2lvkpraA nb DD j r ≠ DD + (sr2lvkdtLen nb + 1) := by
  have := sr2lvkpra_A_lt (DD := DD) hj hr
  have hL : sr2lvkdtLen nb = sr2lvkdtE nb + 18 + nb * 3 := rfl
  omega

/-- The descriptor writer. -/
def sr2lvkpraBody (nb : ℕ) : Stmt :=
  .set 4 (.load (v 0 +' k 5)) ;;
  (.set 5 (.load (v 0 +' k 7)) ;;
  (.set 6 (.load (v 0 +' k 15)) ;;
  (.set 7 (.load (v 0 +' k 12)) ;;
  (.set 8 (.load (v 0 +' k 18)) ;;
  (.store (v 2 +' k (sr2lvkdtE nb)) (v 4 +' v 5) ;;
  (.store (v 2 +' k (sr2lvkdtE nb + 1)) (v 4) ;;
  (.store (v 2 +' k (sr2lvkdtE nb + 3)) (v 5) ;;
  (.store (v 2 +' k (sr2lvkdtE nb + 7)) (v 6) ;;
  (.store (v 2 +' k (sr2lvkdtLen nb)) (v 7) ;;
  (.store (v 2 +' k (sr2lvkdtLen nb + 1)) (v 8) ;;
  (Stmt.for 3 (k nb) (sr2lvkpraRound nb) ;; .set 0 (k 0))))))))))))

/-- Time of the descriptor writer. -/
def sr2lvkpraT (nb : ℕ) : ℕ := nb * 320 + 400

set_option maxHeartbeats 16000000 in
/-- **The descriptor writer meets** its contract. -/
theorem sr2lvkpra_meets {lim : Limits} {P : Program} {p d nb : ℕ}
    (hp : P[p]? = some (sr2lvkpraBody nb))
    {μ : ℕ → ℤ} {G : Sr2lvkdGeo nb} {D : Sr2lvkprbD} {t PB CD DD : ℕ}
    (hin : Sr2lvkpraIn μ PB CD G D t)
    (hdP : DD + sr2lvkpraLen nb ≤ PB ∨ PB + (32 + 16 * nb) ≤ DD)
    (hdC : DD + sr2lvkpraLen nb ≤ CD ∨ CD + 8 * nb ≤ DD)
    (hspD : DD + sr2lvkpraLen nb ≤ lim.space) (hspP : PB + (32 + 16 * nb) ≤ lim.space)
    (hspC : CD + 8 * nb ≤ lim.space)
    (hB : G.Bt ≤ lim.space) (hnc : G.nc ≤ lim.space) (ht : t ≤ lim.space)
    (hR : D.p0 nb ≤ lim.space) (hncl : ∀ g < nb, D.ncl g ≤ lim.space)
    (hword : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(PB : ℤ), (CD : ℤ), (DD : ℤ)] μ (sr2lvkpraT nb)
      fun res μ' => res = 0 ∧ Sr2lvkdtAt μ' DD G ∧ Sr2lvkpraExt μ' DD nb D t ∧
        ∀ a, a < DD ∨ DD + sr2lvkpraLen nb ≤ a → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lvkpraBody sr2lvkpraT
  have hE : sr2lvkdtE nb = 10 + 5 * nb := rfl
  have hL : sr2lvkdtLen nb = sr2lvkdtE nb + 18 + nb * 3 := rfl
  have hLn : sr2lvkpraLen nb = sr2lvkdtLen nb + 2 + 2 * nb := rfl
  have hspz : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hBt : G.Bt = G.NF + G.NO := rfl
  have hNFz : (G.NF : ℤ) ≤ lim.space := by exact_mod_cast (show G.NF ≤ lim.space by omega)
  have hNOz : (G.NO : ℤ) ≤ lim.space := by exact_mod_cast (show G.NO ≤ lim.space by omega)
  have hBz : (G.NF : ℤ) + G.NO ≤ lim.space := by
    exact_mod_cast (show G.NF + G.NO ≤ lim.space by omega)
  have hncz : (G.nc : ℤ) ≤ lim.space := by exact_mod_cast hnc
  have htz : (t : ℤ) ≤ lim.space := by exact_mod_cast ht
  have hRz : (D.p0 nb : ℤ) ≤ lim.space := by exact_mod_cast hR
  have hnbS : nb ≤ lim.space := by omega
  have hnbz : (nb : ℤ) ≤ lim.space := by exact_mod_cast hnbS
  have l1 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + 5) (b := PB + 5) (by push_cast; ring) hin.nf
  have l2 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + 7) (b := PB + 7) (by push_cast; ring) hin.no
  have l3 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + 15) (b := PB + 15) (by push_cast; ring) hin.nc
  have l4 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + 12) (b := PB + 12) (by push_cast; ring) hin.t
  have l5 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + 18) (b := PB + 18) (by push_cast; ring)
    hin.rw0
  have hPBz : ((PB + (32 + 16 * nb) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hspP
  push_cast at hPBz
  light_set (G.NF : ℤ) using l1
  light_set (G.NO : ℤ) using l2
  light_set (G.nc : ℤ) using l3
  light_set (t : ℤ) using l4
  light_set (D.p0 nb : ℤ) using l5
  have hEz : ((sr2lvkdtE nb : ℕ) : ℤ) = 10 + 5 * nb := by rw [hE]; push_cast; ring
  have hLz : ((sr2lvkdtLen nb : ℕ) : ℤ) = 10 + 5 * nb + 18 + nb * 3 := by
    rw [hL, hE]; push_cast; ring
  have hDz : ((DD + sr2lvkpraLen nb : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hspD
  rw [hLn, hL, hE] at hDz
  push_cast at hDz
  have a0 : DD + sr2lvkdtE nb < lim.space := by omega
  have a1 : DD + (sr2lvkdtE nb + 1) < lim.space := by omega
  have a3 : DD + (sr2lvkdtE nb + 3) < lim.space := by omega
  have a7 : DD + (sr2lvkdtE nb + 7) < lim.space := by omega
  have a8 : DD + sr2lvkdtLen nb < lim.space := by omega
  have a9 : DD + (sr2lvkdtLen nb + 1) < lim.space := by omega
  light_store (DD + sr2lvkdtE nb) ((G.NF : ℤ) + G.NO)
  light_store (DD + (sr2lvkdtE nb + 1)) (G.NF : ℤ)
  light_store (DD + (sr2lvkdtE nb + 3)) (G.NO : ℤ)
  light_store (DD + (sr2lvkdtE nb + 7)) (G.nc : ℤ)
  light_store (DD + sr2lvkdtLen nb) (t : ℤ)
  light_store (DD + (sr2lvkdtLen nb + 1)) (D.p0 nb : ℤ)
  let I : ℕ → State → Prop := fun j σ => ∃ (μ' : ℕ → ℤ) (z4 z5 z6 z7 z8 z9 z10 z11 : ℤ),
    σ = ⟨frame [(PB : ℤ), (CD : ℤ), (DD : ℤ), (j : ℤ), z4, z5, z6, z7, z8, z9, z10, z11], μ'⟩ ∧
      (∀ j' < j, ∀ r < 8, μ' (sr2lvkpraA nb DD j' r) = sr2lvkpraV G D j' r) ∧
      ∀ a, (∀ j' < j, ∀ r < 8, a ≠ sr2lvkpraA nb DD j' r) →
        μ' a = sr2lvkpraH μ DD nb ((G.NF : ℤ) + G.NO) G.NF G.NO G.nc t (D.p0 nb) a
  refine Ends.next (nb * 320 + 6) (Ends.for I nb 310 ?start ?round ?done ?bound
    (by push_cast; linarith) (by simp only [Expr.cost]; ring_nf; omega))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  case start =>
    refine ⟨_, (G.NF : ℤ), (G.NO : ℤ), (G.nc : ℤ), (t : ℤ), (D.p0 nb : ℤ), 0, 0, 0, ?_,
      fun j' hj' => absurd hj' (Nat.not_lt_zero _), fun a _ => rfl⟩
    simp only [State.mk.injEq]
    refine ⟨?_, rfl⟩
    rw [update_frame_setLocal]
    funext i
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [frame]
  case bound =>
    rintro j σ hj - ⟨μ', z4, z5, z6, z7, z8, z9, z10, z11, rfl, -⟩
    simp; linarith
  case done =>
    rintro σ - ⟨μ', z4, z5, z6, z7, z8, z9, z10, z11, rfl, hG1, hG2⟩
    refine Ends.setLast ?_ (by simp; linarith) (by simp [Expr.cost])
    dsimp only
    have hH := sr2lvkpra_H_vals μ DD nb ((G.NF : ℤ) + G.NO) G.NF G.NO G.nc t (D.p0 nb)
    have hhd : ∀ x, (∀ j' < nb, ∀ r < 8, x ≠ sr2lvkpraA nb DD j' r) →
        μ' x = sr2lvkpraH μ DD nb ((G.NF : ℤ) + G.NO) G.NF G.NO G.nc t (D.p0 nb) x := hG2
    have hnot : ∀ x, (x = DD + sr2lvkdtE nb ∨ x = DD + (sr2lvkdtE nb + 1) ∨
        x = DD + (sr2lvkdtE nb + 3) ∨ x = DD + (sr2lvkdtE nb + 7) ∨ x = DD + sr2lvkdtLen nb ∨
        x = DD + (sr2lvkdtLen nb + 1)) → ∀ j' < nb, ∀ r < 8, x ≠ sr2lvkpraA nb DD j' r := by
      intro x hx j' hj' r hr
      have := sr2lvkpra_A_hdr (DD := DD) hj' hr
      omega
    have eN : ∀ (w : Fin nb → ℕ) (j : Fin nb), (sr2lvkdtN w j.val : ℤ) = (w j : ℤ) := fun w j => by
      simp [sr2lvkdtN, j.isLt]
    refine ⟨by simp, ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, ?_, ?_, ?_, ?_,
      fun j => ?_, fun j => ?_⟩, ⟨?_, ?_, fun g hg => ?_, fun g hg => ?_⟩, fun a ha => ?_⟩
    · rw [← eN]; exact hG1 j j.isLt 0 (by norm_num)
    · rw [← eN]; exact hG1 j j.isLt 1 (by norm_num)
    · rw [← eN]; exact hG1 j j.isLt 2 (by norm_num)
    · rw [← eN]; exact hG1 j j.isLt 3 (by norm_num)
    · rw [hhd _ (hnot _ (Or.inl rfl)), hH.1]; simp [Sr2lvkdGeo.Bt]
    · rw [hhd _ (hnot _ (Or.inr (Or.inl rfl))), hH.2.1]
    · rw [hhd _ (hnot _ (Or.inr (Or.inr (Or.inl rfl)))), hH.2.2.1]
    · rw [hhd _ (hnot _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hH.2.2.2.1]
    · rw [← eN]; exact hG1 j j.isLt 4 (by norm_num)
    · rw [← eN]; exact hG1 j j.isLt 5 (by norm_num)
    · rw [hhd _ (hnot _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), hH.2.2.2.2.1]
    · rw [hhd _ (hnot _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), hH.2.2.2.2.2]
    · exact hG1 g hg 6 (by norm_num)
    · exact hG1 g hg 7 (by norm_num)
    · rw [hhd a (fun j' hj' r hr => by
        have := sr2lvkpra_A_lt (DD := DD) hj' hr; omega)]
      apply sr2lvkpra_H_out <;> omega
  case round =>
    rintro j σ hj - ⟨μ', z4, z5, z6, z7, z8, z9, z10, z11, rfl, hG1, hG2⟩
    have hrd : ∀ x, (x < DD ∨ DD + sr2lvkpraLen nb ≤ x) → μ' x = μ x := by
      intro x hx
      rw [hG2 x (fun j' hj' r hr => by
        have := sr2lvkpra_A_lt (DD := DD) (show j' < nb by omega) hr; omega)]
      apply sr2lvkpra_H_out <;> omega
    have h16 : j * 16 + 16 ≤ 16 * nb := by have := sr2lvkprb_mul_le (w := 16) hj; omega
    have h8 : j * 8 + 8 ≤ 8 * nb := by have := sr2lvkprb_mul_le (w := 8) hj; omega
    have eN : ∀ w : Fin nb → ℕ, ((sr2lvkdtN w j : ℕ) : ℤ) = (w ⟨j, hj⟩ : ℤ) := fun w => by
      simp [sr2lvkdtN, hj]
    have w1 := sr2lvkdt_wF_le G ⟨j, hj⟩
    have w2 := sr2lvkdt_wO_le G ⟨j, hj⟩
    unfold Sr2lvkdGeo.wF at w1
    unfold Sr2lvkdGeo.wO at w2
    have m0 := sr2lvkprb_ld (μ := μ') (a := (PB : ℤ) + 32 + (j : ℤ) * 16) (b := PB + (32 + j * 16))
      (by push_cast; ring) ((hrd _ (by omega)).trans ((hin.mF ⟨j, hj⟩).trans (eN G.mF).symm))
    have m1 := sr2lvkprb_ld (μ := μ') (a := (PB : ℤ) + 33 + (j : ℤ) * 16) (b := PB + (33 + j * 16))
      (by push_cast; ring) ((hrd _ (by omega)).trans ((hin.fF ⟨j, hj⟩).trans (eN G.fF).symm))
    have m2 := sr2lvkprb_ld (μ := μ') (a := (PB : ℤ) + 34 + (j : ℤ) * 16) (b := PB + (34 + j * 16))
      (by push_cast; ring) ((hrd _ (by omega)).trans ((hin.mO ⟨j, hj⟩).trans (eN G.mO).symm))
    have m3 := sr2lvkprb_ld (μ := μ') (a := (PB : ℤ) + 35 + (j : ℤ) * 16) (b := PB + (35 + j * 16))
      (by push_cast; ring) ((hrd _ (by omega)).trans ((hin.fO ⟨j, hj⟩).trans (eN G.fO).symm))
    have m4 := sr2lvkprb_ld (μ := μ') (a := (PB : ℤ) + 36 + (j : ℤ) * 16) (b := PB + (36 + j * 16))
      (by push_cast; ring) ((hrd _ (by omega)).trans ((hin.offF ⟨j, hj⟩).trans (eN G.offF).symm))
    have m5 := sr2lvkprb_ld (μ := μ') (a := (PB : ℤ) + 37 + (j : ℤ) * 16) (b := PB + (37 + j * 16))
      (by push_cast; ring) ((hrd _ (by omega)).trans ((hin.offO ⟨j, hj⟩).trans (eN G.offO).symm))
    have m6 := sr2lvkprb_ld (μ := μ') (a := (PB : ℤ) + 40 + (j : ℤ) * 16) (b := PB + (40 + j * 16))
      (by push_cast; ring) ((hrd _ (by omega)).trans (hin.cat.p0 j hj))
    have lP := sr2lvkprb_ld (μ := μ') (a := (CD : ℤ) + (j : ℤ) * 8) (b := CD + (0 + j * 8))
      (by push_cast; ring) ((hrd _ (by omega)).trans (hin.cat.P j hj))
    have lK := sr2lvkprb_ld (μ := μ') (a := (PB : ℤ) + 39 + (j : ℤ) * 16) (b := PB + (39 + j * 16))
      (by push_cast; ring) ((hrd _ (by omega)).trans (hin.cat.kk j hj))
    have lL := sr2lvkprb_ld (μ := μ') (a := (CD : ℤ) + 3 + (j : ℤ) * 8) (b := CD + (3 + j * 8))
      (by push_cast; ring) ((hrd _ (by omega)).trans (hin.cat.Lc j hj))
    have hjz : (j : ℤ) < nb := by exact_mod_cast hj
    have e0 := sr2lvkprb_pre_succ (fun g => D.ncl g * D.Lc g) j
    have q0 := sr2lvkprb_pre_mono (fun g => D.ncl g * D.Lc g) (show j + 1 ≤ nb by omega)
    change D.p0 (j + 1) = D.p0 j + D.ncl j * D.Lc j at e0
    change D.p0 (j + 1) ≤ D.p0 nb at q0
    have b0 : ((sr2lvkdtN G.mF j : ℕ) : ℤ) ≤ lim.space := by rw [eN]; exact_mod_cast (show G.mF ⟨j, hj⟩ ≤ lim.space by omega)
    have b1 : ((sr2lvkdtN G.fF j : ℕ) : ℤ) ≤ lim.space := by rw [eN]; exact_mod_cast (show G.fF ⟨j, hj⟩ ≤ lim.space by omega)
    have b2 : ((sr2lvkdtN G.mO j : ℕ) : ℤ) ≤ lim.space := by rw [eN]; exact_mod_cast (show G.mO ⟨j, hj⟩ ≤ lim.space by omega)
    have b3 : ((sr2lvkdtN G.fO j : ℕ) : ℤ) ≤ lim.space := by rw [eN]; exact_mod_cast (show G.fO ⟨j, hj⟩ ≤ lim.space by omega)
    have b4 : ((sr2lvkdtN G.offF j : ℕ) : ℤ) ≤ lim.space := by rw [eN]; exact_mod_cast (show G.offF ⟨j, hj⟩ ≤ lim.space by omega)
    have b5 : ((sr2lvkdtN G.offO j : ℕ) : ℤ) ≤ lim.space := by rw [eN]; exact_mod_cast (show G.offO ⟨j, hj⟩ ≤ lim.space by omega)
    have b6 : (D.p0 j : ℤ) ≤ lim.space := by exact_mod_cast (show D.p0 j ≤ lim.space by omega)
    have hnz : ((D.ncl j * D.Lc j : ℕ) : ℤ) = (D.P j : ℤ) * (D.kk j : ℤ) * (D.Lc j : ℤ) := by
      simp only [Sr2lvkprbD.ncl]; push_cast; ring
    have hnz1 : ((D.ncl j : ℕ) : ℤ) = (D.P j : ℤ) * (D.kk j : ℤ) := by
      simp only [Sr2lvkprbD.ncl]; push_cast; ring
    have b7 : (D.P j : ℤ) * (D.kk j : ℤ) ≤ lim.space := by
      rw [← hnz1]; exact_mod_cast hncl j hj
    have b8 : (0 : ℤ) ≤ (D.P j : ℤ) * (D.kk j : ℤ) := by positivity
    have b9 : (D.P j : ℤ) * (D.kk j : ℤ) * (D.Lc j : ℤ) ≤ lim.space := by
      rw [← hnz]; exact_mod_cast (show D.ncl j * D.Lc j ≤ lim.space by omega)
    have b10 : (0 : ℤ) ≤ (D.P j : ℤ) * (D.kk j : ℤ) * (D.Lc j : ℤ) := by positivity
    light_set ((sr2lvkdtN G.mF j : ℕ) : ℤ) using m0
    light_set ((sr2lvkdtN G.fF j : ℕ) : ℤ) using m1
    light_set ((sr2lvkdtN G.mO j : ℕ) : ℤ) using m2
    light_set ((sr2lvkdtN G.fO j : ℕ) : ℤ) using m3
    light_set ((sr2lvkdtN G.offF j : ℕ) : ℤ) using m4
    light_set ((sr2lvkdtN G.offO j : ℕ) : ℤ) using m5
    light_set (D.p0 j : ℤ) using m6
    light_set ((D.ncl j * D.Lc j : ℕ) : ℤ) using lP, lK, lL, hnz, b7, b8, b9, b10
    have c0 : DD + (10 + j * 5) < lim.space := by omega
    have c1 : DD + (11 + j * 5) < lim.space := by omega
    have c2 : DD + (12 + j * 5) < lim.space := by omega
    have c3 : DD + (13 + j * 5) < lim.space := by omega
    have c4 : DD + (sr2lvkdtE nb + 16 + j * 3) < lim.space := by omega
    have c5 : DD + (sr2lvkdtE nb + 17 + j * 3) < lim.space := by omega
    have c6 : DD + (sr2lvkdtLen nb + 2 + j * 2) < lim.space := by omega
    have c7 : DD + (sr2lvkdtLen nb + 3 + j * 2) < lim.space := by omega
    light_store (DD + (10 + j * 5)) ((sr2lvkdtN G.mF j : ℕ) : ℤ)
    light_store (DD + (11 + j * 5)) ((sr2lvkdtN G.fF j : ℕ) : ℤ)
    light_store (DD + (12 + j * 5)) ((sr2lvkdtN G.mO j : ℕ) : ℤ)
    light_store (DD + (13 + j * 5)) ((sr2lvkdtN G.fO j : ℕ) : ℤ)
    light_store (DD + (sr2lvkdtE nb + 16 + j * 3)) ((sr2lvkdtN G.offF j : ℕ) : ℤ)
    light_store (DD + (sr2lvkdtE nb + 17 + j * 3)) ((sr2lvkdtN G.offO j : ℕ) : ℤ)
    light_store (DD + (sr2lvkdtLen nb + 2 + j * 2)) (D.p0 j : ℤ)
    light_store (DD + (sr2lvkdtLen nb + 3 + j * 2)) ((D.ncl j * D.Lc j : ℕ) : ℤ)
    refine ⟨by simp, sr2lvkpraU μ' (sr2lvkpraA nb DD j) (sr2lvkpraV G D j),
      ((sr2lvkdtN G.mF j : ℕ) : ℤ), ((sr2lvkdtN G.fF j : ℕ) : ℤ), ((sr2lvkdtN G.mO j : ℕ) : ℤ),
      ((sr2lvkdtN G.fO j : ℕ) : ℤ), ((sr2lvkdtN G.offF j : ℕ) : ℤ),
      ((sr2lvkdtN G.offO j : ℕ) : ℤ), (D.p0 j : ℤ), ((D.ncl j * D.Lc j : ℕ) : ℤ), ?_,
      sr2lvkpra_U_step (sr2lvkpraA nb DD) (sr2lvkpraV G D) j
        (fun j' r r' hj' hr hr' h => sr2lvkpra_A_inj hj (by omega) hr hr' h) hG1,
      fun a ha => ?_⟩
    · simp only [State.mk.injEq]
      refine ⟨?_, rfl⟩
      rw [update_frame_setLocal]
      simp only [setLocal]
      push_cast
      rfl
    · rw [sr2lvkpra_U_out _ _ _ a (fun r hr => ha j (by omega) r hr)]
      exact hG2 a (fun j' hj' r hr => ha j' (by omega) r hr)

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
# Projected visible kind RAM: the rows of all tags (`ModSr2LayVisKindProjRamTags`)

Prefix `sr2lvkpre`. Args `[PB, DD, CD, FR, PT, ST, POW, LB, T0, nT]`. For every tag `l < nT`
(word `X l`, bits at `FR + l·Bt`), five calls:
1. the dense tag procedure `sr2lvkdt_meets` with `l := 0` on the dense descriptor `DD`
   (`Sr2lvkdtAt DD G`), at the pre-offset pointers `FR + l·Bt`, `SFT + l·NF`, `SOT + l·NO`:
   the SF row and the dense part `[0, NOd)` of the SO row;
2. the bits of `l` (`sr2lkreBits_meets`, `W = nKr + t·RW2` bits, into the scratch `LB`);
3. the projected tag procedure `sr2lvkprb_tag_meets` into `SOT + l·NO + NOd`;
4. and 5. the rank rows (`sr2lvkdrk_meets`).
The tables are laid out from `T0` as in the dense `sr2lvkdtl`: `SFT = T0`, `SOT = SFT + nT·NF`,
`RFT = SOT + nT·NO`, `ROT = RFT + nT·NF`, with the full `NO = NOd + t·RW0`.
The full omitted set `SO l` is abstract: its dense part agrees with `G.SO (X l)` (`hdense`) and
its projected part is what the projected tag writes (`hrow`, e.g. `sr2lvkprj_row`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lvkpre_bit (x q : ℕ) : sr2lkreB (x.testBit q) = ((x / 2 ^ q % 2 : ℕ) : ℤ) := by
  have e : x.testBit q = decide (x / 2 ^ q % 2 = 1) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; simp [Nat.one_and_eq_mod_two]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ q) with h | h <;> simp [h]
  simp only [sr2lkreB, e]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ q) with h | h <;> simp [h]

/-- The rows after `l` tags. -/
def Sr2lvkpreGood {nb : ℕ} (μ μ' : ℕ → ℤ) (G : Sr2lvkdGeo nb) (X : ℕ → ℕ)
    (SO : ℕ → Finset ℕ) (T0 nT NO LB W l : ℕ) : Prop :=
  (∀ l' < l, ∀ s < G.NF, μ' (T0 + l' * G.NF + s) = sr2lkrlMem (G.SF (X l')) s ∧
    μ' (T0 + nT * G.NF + nT * NO + l' * G.NF + s) = sr2lkrlRk (G.SF (X l')) G.NF s) ∧
  (∀ l' < l, ∀ s < NO, μ' (T0 + nT * G.NF + l' * NO + s) = sr2lkrlMem (SO l') s ∧
    μ' (T0 + nT * G.NF + nT * NO + nT * G.NF + l' * NO + s) = sr2lkrlRk (SO l') NO s) ∧
  ∀ a, (a < T0 ∨ T0 + sr2lvkdtlTT nT G.NF NO ≤ a) → (a < LB ∨ LB + W ≤ a) → μ' a = μ a

/-- One tag. Args `[PB, DD, CD, DB, PT, ST, POW, LB, SFr, SOr, RFr, ROr, l]` (pre-offset row
pointers). Locals: `13 NF, 14 NO, 15 NOd, 16 W, 17 junk`. -/
def sr2lvkpreOneBody (iTag iBits iPtag iRank : ℕ) : Stmt :=
  .set 13 (.load (v 0 +' k 5)) ;;
  (.set 14 (.load (v 0 +' k 9)) ;;
  (.set 15 (.load (v 0 +' k 7)) ;;
  (.set 16 (.load (v 0 +' k 11) +' .load (v 0 +' k 12) *' .load (v 0 +' k 20)) ;;
  (.call iTag [v 1, v 3, k 0, v 8, v 9, v 4, v 5] 17 ;;
  (.call iBits [v 12, v 16, v 6, v 7] 17 ;;
  (.call iPtag [v 0, v 2, v 7, v 3, v 9 +' v 15] 17 ;;
  (.call iRank [v 8, v 10, v 13] 17 ;;
  (.call iRank [v 9, v 11, v 14] 17 ;;
  .set 0 (k 0)))))))))

/-- The loop body. Locals: `0 PB, 1 DD, 2 CD, 3 FR, 4 PT, 5 ST, 6 POW, 7 LB, 8 T0, 9 nT, 10 l,
11 NF, 12 NO, 13 Bt, 14 SOT, 15 RFT, 16 ROT, 17 junk`. -/
def sr2lvkpreRound (iOne : ℕ) : Stmt :=
  .call iOne [v 0, v 1, v 2, v 3 +' v 10 *' v 13, v 4, v 5, v 6, v 7, v 8 +' v 10 *' v 11,
    v 14 +' v 10 *' v 12, v 15 +' v 10 *' v 11, v 16 +' v 10 *' v 12, v 10] 17

/-- The all-tags procedure. -/
def sr2lvkpreBody (iOne : ℕ) : Stmt :=
  .set 11 (.load (v 0 +' k 5)) ;;
  (.set 12 (.load (v 0 +' k 9)) ;;
  (.set 13 (.load (v 0 +' k 4)) ;;
  (.set 14 (v 8 +' v 9 *' v 11) ;;
  (.set 15 (v 14 +' v 9 *' v 12) ;;
  (.set 16 (v 15 +' v 9 *' v 11) ;;
  (Stmt.for 10 (v 9) (sr2lvkpreRound iOne) ;; .set 0 (k 0)))))))

/-- Time of one round. -/
def sr2lvkpreR (nb Gbt c t Ym Am Lm Km W NF NO : ℕ) : ℕ :=
  sr2lvkdtT nb Gbt c + sr2lkreBitsT W + sr2lvkprbTagT t nb Ym Am Lm Km + sr2lvkdrkT NF +
    sr2lvkdrkT NO

/-- Time of the all-tags procedure. -/
def sr2lvkpreT (nb Gbt c t Ym Am Lm Km W NF NO nT : ℕ) : ℕ :=
  nT * (sr2lvkpreR nb Gbt c t Ym Am Lm Km W NF NO + 300) + 100

set_option maxHeartbeats 16000000 in
/-- **One tag meets** its contract: the SF/SO rows (full `NO = NOd + t·RW0`) and their ranks. -/
theorem sr2lvkpre_one_meets {lim : Limits} {P : Program}
    {p d nb iTag iBits iPtag iRank iSec iDiv iHor iCell iRep iGrp iCpy : ℕ}
    (hp : P[p]? = some (sr2lvkpreOneBody iTag iBits iPtag iRank))
    (hpT : P[iTag]? = some (sr2lvkdtBody nb iSec)) (hpB : P[iBits]? = some sr2lkreBitsBody)
    (hpP : P[iPtag]? = some (sr2lvkprbTagBody iRep)) (hpR : P[iRank]? = some sr2lvkdrkBody)
    (hpS : P[iSec]? = some (sr2lvkdhsBody iDiv iHor iCell))
    (hpD : P[iDiv]? = some srDivNatBody) (hpH : P[iHor]? = some sr2lvkdhrBody)
    (hpC : P[iCell]? = some sr2lvkdeBody)
    (hpRe : P[iRep]? = some (sr2lvkprbRepBody nb iGrp))
    (hpG : P[iGrp]? = some (sr2lvkprbGrpBody iHor iCpy))
    (hpCp : P[iCpy]? = some sr2lvkprbCpyBody) (hd : d + 3 < lim.depth)
    {μ : ℕ → ℤ} {G : Sr2lvkdGeo nb} {D : Sr2lvkprbD} {X l : ℕ} {S : Finset ℕ}
    {t nKr Ym Am Lm Km CDL Wt PB DD CD DB PT ST POW LB SFr SOr RFr ROr WS WE : ℕ}
    (hdd : Sr2lvkdtAt μ DD G) (hat : Sr2lvkprbAt μ PB CD nb D)
    (h5 : μ (PB + 5) = (G.NF : ℤ))
    (h7 : μ (PB + 7) = (G.NO : ℤ)) (h9 : μ (PB + 9) = ((G.NO + t * D.p0 nb : ℕ) : ℤ))
    (h11 : μ (PB + 11) = (nKr : ℤ)) (h12 : μ (PB + 12) = (t : ℤ))
    (h18 : μ (PB + 18) = (D.p0 nb : ℤ)) (h20 : μ (PB + 20) = (D.p2 nb : ℤ))
    (h21 : μ (PB + 21) = (D.p3 nb : ℤ))
    (hbits : ∀ q < G.Bt + t * D.p3 nb, μ (DB + q) = ((X / 2 ^ q % 2 : ℕ) : ℤ))
    (htab : ∀ s < Wt, ∀ κ < ST, μ (PT + s * ST + κ) = (s.choose κ : ℤ))
    (hWt : G.Bt < Wt) (hST : G.Bt < ST)
    (hpow : ∀ b < nKr + t * D.p2 nb, μ (POW + b) = ((2 ^ b : ℕ) : ℤ))
    (hlW : l < 2 ^ (nKr + t * D.p2 nb))
    (hT : ∀ g ch st i, 0 ≤ D.T g ch st i ∧ D.T g ch st i ≤ 1)
    (hbd : ∀ g < nb, D.yc g ≤ Ym ∧ D.ac g ≤ Am ∧ D.Lc g ≤ Lm ∧ D.ncl g ≤ Km)
    (htsz : ∀ g < nb, D.toff g + 2 ^ D.yc g * 2 ^ D.ac g * D.Lc g ≤ CDL) (hCD8 : 8 * nb ≤ CDL)
    (hdense : ∀ s < G.NO, (s ∈ S ↔ s ∈ G.SO X))
    (hrow : ∀ (μ' : ℕ → ℤ) (OUT : ℕ),
      (∀ s < t, ∀ g < nb, ∀ c < D.ncl g, ∀ i < D.Lc g,
        μ' (OUT + s * D.p0 nb + D.p0 g + c * D.Lc g + i) =
          sr2lvkprbV (D.T g) (l / 2 ^ (nKr + s * D.p2 nb) / 2 ^ D.p2 g)
            (X / 2 ^ (G.NF + G.NO + s * D.p3 nb) / 2 ^ D.p3 g) (D.yc g) (D.ac g) c i) →
      ∀ x < t * D.p0 nb, μ' (OUT + x) = sr2lkrlMem S (G.NO + x))
    (hWS : WS ≤ SFr) (hFO : SFr + G.NF ≤ SOr) (hOR : SOr + (G.NO + t * D.p0 nb) ≤ RFr)
    (hRR : RFr + G.NF ≤ ROr) (hRL : ROr + (G.NO + t * D.p0 nb) ≤ LB)
    (hWE : LB + (nKr + t * D.p2 nb) ≤ WE) (hspE : WE ≤ lim.space)
    (hrD : DD + sr2lvkdtLen nb ≤ WS ∨ WE ≤ DD) (hrP : PB + (32 + 16 * nb) ≤ WS ∨ WE ≤ PB)
    (hrC : CD + CDL ≤ WS ∨ WE ≤ CD) (hrB : DB + (G.Bt + t * D.p3 nb) ≤ WS ∨ WE ≤ DB)
    (hrT : PT + Wt * ST ≤ WS ∨ WE ≤ PT) (hrW : POW + (nKr + t * D.p2 nb) ≤ WS ∨ WE ≤ POW)
    (hspDD : DD + sr2lvkdtLen nb ≤ lim.space) (hspP : PB + (32 + 16 * nb) ≤ lim.space)
    (hspC : CD + CDL ≤ lim.space) (hspB : DB + (G.Bt + t * D.p3 nb) ≤ lim.space)
    (hspT : PT + Wt * ST ≤ lim.space) (hspW : POW + (nKr + t * D.p2 nb) ≤ lim.space)
    (hKm : Km ≤ lim.space) (ht : t ≤ lim.space)
    (hR0 : D.p0 nb ≤ lim.space) (hR2 : D.p2 nb ≤ lim.space) (hR3 : D.p3 nb ≤ lim.space)
    (hPP : 2 ^ Ym * 2 ^ Am ≤ lim.space)
    (hword : (lim.space : ℤ) + 2 * 2 ^ Wt + (G.nc + 1) * G.Bt + (G.nc + 1) + 1 ≤ lim.word)
    (hwY : (lim.space : ℤ) + 2 * 2 ^ Ym ≤ lim.word)
    (hwA : (lim.space : ℤ) + 2 * 2 ^ Am ≤ lim.word)
    (hwB : ((2 ^ (nKr + t * D.p2 nb) : ℕ) : ℤ) + (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(PB : ℤ), (DD : ℤ), (CD : ℤ), (DB : ℤ), (PT : ℤ), (ST : ℤ), (POW : ℤ),
      (LB : ℤ), (SFr : ℤ), (SOr : ℤ), (RFr : ℤ), (ROr : ℤ), (l : ℤ)] μ
      (sr2lvkpreR nb G.Bt (G.nc + 1) t Ym Am Lm Km (nKr + t * D.p2 nb) G.NF
        (G.NO + t * D.p0 nb) + 200)
      fun res μ' => res = 0 ∧
        (∀ s < G.NF, μ' (SFr + s) = sr2lkrlMem (G.SF X) s ∧
          μ' (RFr + s) = sr2lkrlRk (G.SF X) G.NF s) ∧
        (∀ s < G.NO + t * D.p0 nb, μ' (SOr + s) = sr2lkrlMem S s ∧
          μ' (ROr + s) = sr2lkrlRk S (G.NO + t * D.p0 nb) s) ∧
        ∀ a, (a < SFr ∨ SFr + G.NF ≤ a) → (a < SOr ∨ SOr + (G.NO + t * D.p0 nb) ≤ a) →
          (a < RFr ∨ RFr + G.NF ≤ a) → (a < ROr ∨ ROr + (G.NO + t * D.p0 nb) ≤ a) →
          (a < LB ∨ LB + (nKr + t * D.p2 nb) ≤ a) → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lvkpreOneBody
  obtain ⟨NO, hNO⟩ : ∃ x, x = G.NO + t * D.p0 nb := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ x, x = nKr + t * D.p2 nb := ⟨_, rfl⟩
  simp only [← hNO] at h9 hOR hRL ⊢
  simp only [← hW] at hpow hlW hWE hrW hspW hwB ⊢
  have hGB : G.Bt = G.NF + G.NO := rfl
  have hspz : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have h2W : (1 : ℤ) ≤ 2 ^ Wt := one_le_pow₀ (by norm_num)
  have hcB0 : (0 : ℤ) ≤ ((G.nc : ℤ) + 1) * G.Bt := by positivity
  have h2Y : (1 : ℤ) ≤ 2 ^ Ym := one_le_pow₀ (by norm_num)
  have hsw : (lim.space : ℤ) ≤ lim.word := by linarith
  push_cast at hword
  have hPBz : ((PB + (32 + 16 * nb) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hspP
  push_cast at hPBz
  have l5 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + 5) (b := PB + 5) (by push_cast; ring) h5
  have l9 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + 9) (b := PB + 9) (by push_cast; ring) h9
  have l7 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + 7) (b := PB + 7) (by push_cast; ring) h7
  have l11 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + 11) (b := PB + 11) (by push_cast; ring) h11
  have l12 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + 12) (b := PB + 12) (by push_cast; ring) h12
  have l20 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + 20) (b := PB + 20) (by push_cast; ring) h20
  have hWz : ((W : ℕ) : ℤ) = (nKr : ℤ) + (t : ℤ) * (D.p2 nb : ℤ) := by rw [hW]; push_cast; ring
  have htp0 : (0 : ℤ) ≤ (t : ℤ) * (D.p2 nb : ℤ) := by positivity
  have htp1 : (t : ℤ) * (D.p2 nb : ℤ) ≤ lim.space := by
    have : (nKr : ℤ) ≥ 0 := by positivity
    have : (W : ℤ) ≤ lim.space := by exact_mod_cast (show W ≤ lim.space by omega)
    linarith
  have hNOs : (NO : ℤ) ≤ lim.space := by exact_mod_cast (show NO ≤ lim.space by omega)
  have hNFs : (G.NF : ℤ) ≤ lim.space := by exact_mod_cast (show G.NF ≤ lim.space by omega)
  light_set (G.NF : ℤ) using l5
  light_set (NO : ℤ) using l9
  light_set (G.NO : ℤ) using l7
  light_set (W : ℤ) using l11, l12, l20, hWz, htp0, htp1
  -- reads are below `WS` or above `WE`
  have hrd : ∀ (ν : ℕ → ℤ), (∀ a, a < WS ∨ WE ≤ a → ν a = μ a) →
      ((∀ a, DD ≤ a → a < DD + sr2lvkdtLen nb → ν a = μ a) ∧
       (∀ a, PB ≤ a → a < PB + (32 + 16 * nb) → ν a = μ a) ∧
       (∀ a, CD ≤ a → a < CD + CDL → ν a = μ a) ∧
       (∀ q < G.Bt + t * D.p3 nb, ν (DB + q) = μ (DB + q)) ∧
       (∀ a, PT ≤ a → a < PT + Wt * ST → ν a = μ a) ∧
       (∀ b < W, ν (POW + b) = μ (POW + b))) := by
    intro ν h
    refine ⟨fun a h1 h2 => h a (by omega), fun a h1 h2 => h a (by omega),
      fun a h1 h2 => h a (by omega), fun q hq => h _ (by omega), fun a h1 h2 => h a (by omega),
      fun b hb => h _ (by omega)⟩
  -- 1. the dense tag (`l := 0`)
  have hTg := sr2lvkdt_meets (lim := lim) (d := d + 1) (μ := μ) hpT hpS hpD hpH hpC (by omega)
    (G := G) (PB := DD) (FR := DB) (l := 0) (SFT := SFr) (SOT := SOr) (PT := PT) (ST := ST)
    (Wt := Wt) (X := X) hdd
    (fun q hq => by rw [zero_mul, add_zero]; exact hbits q (by omega)) htab
    hWt hST (by unfold Sr2lvkdtDisj; omega) (by unfold Sr2lvkdtDisj; omega)
    (by unfold Sr2lvkdtDisj; omega) (by unfold Sr2lvkdtDisj; omega)
    (by unfold Sr2lvkdtDisj; omega) (by unfold Sr2lvkdtDisj; omega)
    (by unfold Sr2lvkdtDisj; omega) (by omega) (by omega) (by omega) hspT hspDD (by linarith)
  light_call hTg using sr2lvkpreR with r1 μ1 ⟨-, hT1, hT2, hT3⟩
  simp only [zero_mul, add_zero] at hT1 hT2 hT3
  have e1 : ∀ a, a < WS ∨ WE ≤ a → μ1 a = μ a := fun a ha => hT3 a (by omega) (by omega)
  obtain ⟨-, -, -, -, -, q1⟩ := hrd μ1 e1
  -- 2. the bits of `l`
  have hBi := sr2lkreBits_meets (lim := lim) (d := d + 1) (μ := μ1) hpB (x := l) (W := W)
    (POW := POW) (OUT := LB) hlW (fun b hb => by rw [q1 b hb]; exact hpow b hb)
    (by omega) (by omega) hspW hwB
  light_call hBi using sr2lvkpreR with r2 μ2 ⟨-, hB1, hB2⟩
  have e2 : ∀ a, a < WS ∨ WE ≤ a → μ2 a = μ a := fun a ha => by
    rw [hB2 a (by omega), e1 a ha]
  obtain ⟨-, q2P, q2C, q2B, -, -⟩ := hrd μ2 e2
  -- 3. the projected tag
  have hat2 : Sr2lvkprbAt μ2 PB CD nb D := hat.congr htsz hCD8 fun a ha => by
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact q2P a h1 h2
    · exact q2C a h1 h2
  have hPt := sr2lvkprb_tag_meets (lim := lim) (d := d + 1) (μ := μ2) hpP hpRe hpG hpH hpCp
    (by omega) (PB := PB) (CD := CD) (CDL := CDL) (LB := LB) (DB := DB)
    (OUT := SOr + G.NO) (l := l) (X := X) (t := t) (nKr := nKr) (NFd := G.NF)
    (NOd := G.NO) (Ym := Ym) (Am := Am) (Lm := Lm) (Km := Km) (D := D) hat2
    (by rw [q2P _ (by omega) (by omega)]; exact h5)
    (by rw [q2P _ (by omega) (by omega)]; exact h7)
    (by rw [q2P _ (by omega) (by omega)]; exact h11)
    (by rw [q2P _ (by omega) (by omega)]; exact h12)
    (by rw [q2P _ (by omega) (by omega)]; exact h18)
    (by rw [q2P _ (by omega) (by omega)]; exact h20)
    (by rw [q2P _ (by omega) (by omega)]; exact h21)
    (fun q hq => by rw [hB1 q (by omega), sr2lvkpre_bit])
    (fun q hq => by rw [q2B q (by omega)]; exact hbits q (by omega))
    hT hbd htsz hCD8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hspC hspP (by omega) hKm ht hR0 hR2 hR3 hPP hwY hwA
  light_call hPt using sr2lvkpreR with r3 μ3 ⟨-, hP1, hP2⟩
  have hP1' := hrow μ3 (SOr + G.NO) hP1
  -- 4. and 5. the ranks
  have hR1 := sr2lvkdrk_meets (lim := lim) (d := d + 1) (μ := μ3) hpR (SFT := SFr)
    (RFT := RFr) (n := G.NF) (S := G.SF X)
    (fun s hs => by rw [hP2 _ (by omega), hB2 _ (by omega)]; exact hT1 s hs)
    (by omega) (by omega) (by omega) (by linarith)
  light_call hR1 using sr2lvkpreR with r4 μ4 ⟨-, hR1a, hR1b⟩
  have hSOrow : ∀ s < NO, μ4 (SOr + s) = sr2lkrlMem S s := by
    intro s hs
    rw [hR1b _ (by omega)]
    by_cases hsd : s < G.NO
    · rw [hP2 _ (by omega), hB2 _ (by omega), hT2 s hsd]
      simp only [sr2lvkdeB, sr2lkrlMem, hdense s hsd]
    · have := hP1' (s - G.NO) (by omega)
      rw [show SOr + G.NO + (s - G.NO) = SOr + s by omega,
        show G.NO + (s - G.NO) = s by omega] at this
      exact this
  have hR2 := sr2lvkdrk_meets (lim := lim) (d := d + 1) (μ := μ4) hpR (SFT := SOr)
    (RFT := ROr) (n := NO) (S := S) hSOrow (by omega) (by omega) (by omega) (by linarith)
  light_call hR2 using sr2lvkpreR with r5 μ5 ⟨-, hR2a, hR2b⟩
  refine Ends.setLast ?_ (by simp; linarith) (by simp [Expr.cost]; unfold sr2lvkpreR; omega)
  dsimp only
  refine ⟨by simp, fun s hs => ⟨?_, ?_⟩, fun s hs => ⟨?_, ?_⟩, fun a h1 h2 h3 h4 h5 => ?_⟩
  · rw [hR2b _ (by omega), hR1b _ (by omega), hP2 _ (by omega), hB2 _ (by omega)]
    exact hT1 s hs
  · rw [hR2b _ (by omega)]; exact hR1a s hs
  · rw [hR2b _ (by omega)]; exact hSOrow s hs
  · exact hR2a s hs
  · rw [hR2b a h4, hR1b a h3, hP2 a (by omega), hB2 a h5, hT3 a h1 (by omega)]

set_option maxHeartbeats 16000000 in
/-- **The all-tags procedure meets** its contract (scratch bits `LB = T0 + TT` right after the
tables). -/
theorem sr2lvkpre_meets {lim : Limits} {P : Program}
    {p d nb iOne iTag iBits iPtag iRank iSec iDiv iHor iCell iRep iGrp iCpy : ℕ}
    (hp : P[p]? = some (sr2lvkpreBody iOne))
    (hpO : P[iOne]? = some (sr2lvkpreOneBody iTag iBits iPtag iRank))
    (hpT : P[iTag]? = some (sr2lvkdtBody nb iSec)) (hpB : P[iBits]? = some sr2lkreBitsBody)
    (hpP : P[iPtag]? = some (sr2lvkprbTagBody iRep)) (hpR : P[iRank]? = some sr2lvkdrkBody)
    (hpS : P[iSec]? = some (sr2lvkdhsBody iDiv iHor iCell))
    (hpD : P[iDiv]? = some srDivNatBody) (hpH : P[iHor]? = some sr2lvkdhrBody)
    (hpC : P[iCell]? = some sr2lvkdeBody)
    (hpRe : P[iRep]? = some (sr2lvkprbRepBody nb iGrp))
    (hpG : P[iGrp]? = some (sr2lvkprbGrpBody iHor iCpy))
    (hpCp : P[iCpy]? = some sr2lvkprbCpyBody) (hd : d + 4 < lim.depth)
    {μ : ℕ → ℤ} {G : Sr2lvkdGeo nb} {D : Sr2lvkprbD} {X : ℕ → ℕ} {SO : ℕ → Finset ℕ}
    {t nKr nT Ym Am Lm Km CDL Wt PB DD CD FR PT ST POW T0 : ℕ}
    (hdd : Sr2lvkdtAt μ DD G) (hat : Sr2lvkprbAt μ PB CD nb D)
    (h4 : μ (PB + 4) = ((G.Bt + t * D.p3 nb : ℕ) : ℤ)) (h5 : μ (PB + 5) = (G.NF : ℤ))
    (h7 : μ (PB + 7) = (G.NO : ℤ)) (h9 : μ (PB + 9) = ((G.NO + t * D.p0 nb : ℕ) : ℤ))
    (h11 : μ (PB + 11) = (nKr : ℤ)) (h12 : μ (PB + 12) = (t : ℤ))
    (h18 : μ (PB + 18) = (D.p0 nb : ℤ)) (h20 : μ (PB + 20) = (D.p2 nb : ℤ))
    (h21 : μ (PB + 21) = (D.p3 nb : ℤ))
    (hbits : ∀ l < nT, ∀ q < G.Bt + t * D.p3 nb,
      μ (FR + l * (G.Bt + t * D.p3 nb) + q) = ((X l / 2 ^ q % 2 : ℕ) : ℤ))
    (htab : ∀ s < Wt, ∀ κ < ST, μ (PT + s * ST + κ) = (s.choose κ : ℤ))
    (hWt : G.Bt < Wt) (hST : G.Bt < ST)
    (hpow : ∀ b < nKr + t * D.p2 nb, μ (POW + b) = ((2 ^ b : ℕ) : ℤ))
    (hnTW : nT ≤ 2 ^ (nKr + t * D.p2 nb))
    (hT : ∀ g ch st i, 0 ≤ D.T g ch st i ∧ D.T g ch st i ≤ 1)
    (hbd : ∀ g < nb, D.yc g ≤ Ym ∧ D.ac g ≤ Am ∧ D.Lc g ≤ Lm ∧ D.ncl g ≤ Km)
    (htsz : ∀ g < nb, D.toff g + 2 ^ D.yc g * 2 ^ D.ac g * D.Lc g ≤ CDL) (hCD8 : 8 * nb ≤ CDL)
    (hdense : ∀ l < nT, ∀ s < G.NO, (s ∈ SO l ↔ s ∈ G.SO (X l)))
    (hrow : ∀ l < nT, ∀ (μ' : ℕ → ℤ) (OUT : ℕ),
      (∀ s < t, ∀ g < nb, ∀ c < D.ncl g, ∀ i < D.Lc g,
        μ' (OUT + s * D.p0 nb + D.p0 g + c * D.Lc g + i) =
          sr2lvkprbV (D.T g) (l / 2 ^ (nKr + s * D.p2 nb) / 2 ^ D.p2 g)
            (X l / 2 ^ (G.NF + G.NO + s * D.p3 nb) / 2 ^ D.p3 g) (D.yc g) (D.ac g) c i) →
      ∀ x < t * D.p0 nb, μ' (OUT + x) = sr2lkrlMem (SO l) (G.NO + x))
    (hrD : DD + sr2lvkdtLen nb ≤ T0 ∨
      T0 + sr2lvkdtlTT nT G.NF (G.NO + t * D.p0 nb) + (nKr + t * D.p2 nb) ≤ DD)
    (hrP : PB + (32 + 16 * nb) ≤ T0 ∨
      T0 + sr2lvkdtlTT nT G.NF (G.NO + t * D.p0 nb) + (nKr + t * D.p2 nb) ≤ PB)
    (hrC : CD + CDL ≤ T0 ∨
      T0 + sr2lvkdtlTT nT G.NF (G.NO + t * D.p0 nb) + (nKr + t * D.p2 nb) ≤ CD)
    (hrF : FR + nT * (G.Bt + t * D.p3 nb) ≤ T0 ∨
      T0 + sr2lvkdtlTT nT G.NF (G.NO + t * D.p0 nb) + (nKr + t * D.p2 nb) ≤ FR)
    (hrT : PT + Wt * ST ≤ T0 ∨
      T0 + sr2lvkdtlTT nT G.NF (G.NO + t * D.p0 nb) + (nKr + t * D.p2 nb) ≤ PT)
    (hrW : POW + (nKr + t * D.p2 nb) ≤ T0 ∨
      T0 + sr2lvkdtlTT nT G.NF (G.NO + t * D.p0 nb) + (nKr + t * D.p2 nb) ≤ POW)
    (hspE : T0 + sr2lvkdtlTT nT G.NF (G.NO + t * D.p0 nb) + (nKr + t * D.p2 nb) ≤ lim.space)
    (hspDD : DD + sr2lvkdtLen nb ≤ lim.space) (hspP : PB + (32 + 16 * nb) ≤ lim.space)
    (hspC : CD + CDL ≤ lim.space) (hspF : FR + nT * (G.Bt + t * D.p3 nb) ≤ lim.space)
    (hspT : PT + Wt * ST ≤ lim.space) (hspW : POW + (nKr + t * D.p2 nb) ≤ lim.space)
    (hnT : nT ≤ lim.space) (hKm : Km ≤ lim.space) (ht : t ≤ lim.space)
    (hR0 : D.p0 nb ≤ lim.space) (hR2 : D.p2 nb ≤ lim.space) (hR3 : D.p3 nb ≤ lim.space)
    (hPP : 2 ^ Ym * 2 ^ Am ≤ lim.space)
    (hword : (lim.space : ℤ) + 2 * 2 ^ Wt + (G.nc + 1) * G.Bt + (G.nc + 1) + 1 ≤ lim.word)
    (hwY : (lim.space : ℤ) + 2 * 2 ^ Ym ≤ lim.word)
    (hwA : (lim.space : ℤ) + 2 * 2 ^ Am ≤ lim.word)
    (hwB : ((2 ^ (nKr + t * D.p2 nb) : ℕ) : ℤ) + (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(PB : ℤ), (DD : ℤ), (CD : ℤ), (FR : ℤ), (PT : ℤ), (ST : ℤ), (POW : ℤ),
      ((T0 + sr2lvkdtlTT nT G.NF (G.NO + t * D.p0 nb) : ℕ) : ℤ), (T0 : ℤ), (nT : ℤ)] μ
      (sr2lvkpreT nb G.Bt (G.nc + 1) t Ym Am Lm Km (nKr + t * D.p2 nb) G.NF
        (G.NO + t * D.p0 nb) nT)
      fun res μ' => res = 0 ∧
        Sr2lvkpreGood μ μ' G X SO T0 nT (G.NO + t * D.p0 nb)
          (T0 + sr2lvkdtlTT nT G.NF (G.NO + t * D.p0 nb)) (nKr + t * D.p2 nb) nT := by
  refine Meets.of_body hp ?_
  unfold sr2lvkpreBody sr2lvkpreT
  obtain ⟨NO, hNO⟩ : ∃ x, x = G.NO + t * D.p0 nb := ⟨_, rfl⟩
  obtain ⟨Bt, hBtd⟩ : ∃ x, x = G.Bt + t * D.p3 nb := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ x, x = nKr + t * D.p2 nb := ⟨_, rfl⟩
  obtain ⟨LB, hLB⟩ : ∃ x, x = T0 + sr2lvkdtlTT nT G.NF NO := ⟨_, rfl⟩
  simp only [← hNO] at h9 hrD hrP hrC hrF hrT hrW hspE hLB ⊢
  simp only [← hBtd] at h4 hbits hrF hspF
  simp only [← hW] at hpow hnTW hrD hrP hrC hrF hrT hrW hspE hspW hwB ⊢
  simp only [← hLB] at hrD hrP hrC hrF hrT hrW hspE ⊢
  have hTTd : sr2lvkdtlTT nT G.NF NO = 2 * (nT * G.NF) + 2 * (nT * NO) := rfl
  rw [hTTd] at hLB
  have hspz : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have h2W : (1 : ℤ) ≤ 2 ^ Wt := one_le_pow₀ (by norm_num)
  have hcB0 : (0 : ℤ) ≤ ((G.nc : ℤ) + 1) * G.Bt := by positivity
  have hsw : (lim.space : ℤ) ≤ lim.word := by linarith
  obtain ⟨SOT, hSOT⟩ : ∃ x, x = T0 + nT * G.NF := ⟨_, rfl⟩
  obtain ⟨RFT, hRFT⟩ : ∃ x, x = T0 + nT * G.NF + nT * NO := ⟨_, rfl⟩
  obtain ⟨ROT, hROT⟩ : ∃ x, x = T0 + nT * G.NF + nT * NO + nT * G.NF := ⟨_, rfl⟩
  have hSOTz : (SOT : ℤ) = T0 + (nT : ℤ) * G.NF := by rw [hSOT]; push_cast; ring
  have hRFTz : (RFT : ℤ) = SOT + (nT : ℤ) * NO := by rw [hRFT, hSOT]; push_cast; ring
  have hROTz : (ROT : ℤ) = RFT + (nT : ℤ) * G.NF := by rw [hROT, hRFT]; push_cast; ring
  have hEz : ((LB + W : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hspE
  have hLBz : (LB : ℤ) = T0 + 2 * ((nT : ℤ) * G.NF) + 2 * ((nT : ℤ) * NO) := by
    rw [hLB]; push_cast; ring
  push_cast at hEz
  have hNF0 : (0 : ℤ) ≤ (nT : ℤ) * G.NF := by positivity
  have hNO0 : (0 : ℤ) ≤ (nT : ℤ) * NO := by positivity
  have hPBz : ((PB + (32 + 16 * nb) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hspP
  push_cast at hPBz
  have l5 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + 5) (b := PB + 5) (by push_cast; ring) h5
  have l9 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + 9) (b := PB + 9) (by push_cast; ring) h9
  have l4 := sr2lvkdt_ld (μ := μ) (a := (PB : ℤ) + 4) (b := PB + 4) (by push_cast; ring) h4
  light_set (G.NF : ℤ) using l5
  light_set (NO : ℤ) using l9
  light_set (Bt : ℤ) using l4
  light_set (SOT : ℤ) using hSOTz
  light_set (RFT : ℤ) using hRFTz
  light_set (ROT : ℤ) using hROTz
  let I : ℕ → State → Prop := fun l σ => ∃ μ' : ℕ → ℤ, ∃ z17 : ℤ,
    σ = ⟨frame [(PB : ℤ), (DD : ℤ), (CD : ℤ), (FR : ℤ), (PT : ℤ), (ST : ℤ), (POW : ℤ),
      (LB : ℤ), (T0 : ℤ), (nT : ℤ), (l : ℤ), (G.NF : ℤ), (NO : ℤ), (Bt : ℤ), (SOT : ℤ),
      (RFT : ℤ), (ROT : ℤ), z17], μ'⟩ ∧
      Sr2lvkpreGood μ μ' G X SO T0 nT NO LB W l
  refine Ends.next (nT * (sr2lvkpreR nb G.Bt (G.nc + 1) t Ym Am Lm Km W G.NF NO + 300) + 6)
    (Ends.for I nT (sr2lvkpreR nb G.Bt (G.nc + 1) t Ym Am Lm Km W G.NF NO + 290) ?start ?round
    ?done ?bound (by push_cast; omega) (by simp only [Expr.cost]; ring_nf; omega))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  case start =>
    refine ⟨μ, 0, ?_, fun l' hl' => absurd hl' (Nat.not_lt_zero _),
      fun l' hl' => absurd hl' (Nat.not_lt_zero _), fun a _ _ => rfl⟩
    simp only [State.mk.injEq, and_true]
    rw [update_frame_setLocal]
    funext i
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      simp [frame]
  case bound =>
    rintro l σ hl - ⟨μ', z17, rfl, -⟩
    simp [frame]
  case done =>
    rintro σ - ⟨μ', z17, rfl, hG⟩
    refine Ends.setLast ?_ (by simp; linarith) (by simp [Expr.cost])
    exact ⟨by simp, hG⟩
  case round =>
    rintro l σ hl - ⟨μ', z17, rfl, hG1, hG2, hG3⟩
    have hlF := sr2lvkdtl_mul G.NF hl
    have hlO := sr2lvkdtl_mul NO hl
    have hlB := sr2lvkdtl_mul Bt hl
    have hrd : ∀ a, (a < T0 ∨ LB + W ≤ a) → μ' a = μ a := fun a ha =>
      hG3 a (by rw [hTTd]; omega) (by omega)
    have hOne := sr2lvkpre_one_meets (lim := lim) (d := d + 1) (μ := μ') hpO hpT hpB hpP hpR hpS
      hpD hpH hpC hpRe hpG hpCp (by omega) (G := G) (D := D) (X := X l) (l := l) (S := SO l)
      (t := t) (nKr := nKr) (Ym := Ym) (Am := Am) (Lm := Lm) (Km := Km) (CDL := CDL) (Wt := Wt)
      (PB := PB) (DD := DD) (CD := CD) (DB := FR + l * Bt) (PT := PT) (ST := ST) (POW := POW)
      (LB := LB) (SFr := T0 + l * G.NF) (SOr := SOT + l * NO) (RFr := RFT + l * G.NF)
      (ROr := ROT + l * NO) (WS := T0) (WE := LB + W)
      (hdd.congr fun a h1 h2 => hrd a (by omega))
      (hat.congr htsz hCD8 fun a ha => hrd a (by omega))
      (by rw [hrd _ (by omega)]; exact h5) (by rw [hrd _ (by omega)]; exact h7)
      (by rw [hrd _ (by omega), ← hNO]; exact h9) (by rw [hrd _ (by omega)]; exact h11)
      (by rw [hrd _ (by omega)]; exact h12) (by rw [hrd _ (by omega)]; exact h18)
      (by rw [hrd _ (by omega)]; exact h20) (by rw [hrd _ (by omega)]; exact h21)
      (fun q hq => by rw [hrd _ (by omega)]; rw [← hBtd] at hq; exact hbits l hl q hq)
      (fun s hs κ hκ => by
        have := sr2lvkdhs_tab_lt hs hκ; rw [hrd _ (by omega)]; exact htab s hs κ hκ)
      hWt hST (fun b hb => by rw [hrd _ (by omega)]; rw [← hW] at hb; exact hpow b hb)
      (by rw [← hW]; omega) hT hbd htsz hCD8 (hdense l hl) (hrow l hl)
      (by omega) (by omega) (by rw [← hNO]; omega) (by omega) (by rw [← hNO]; omega)
      (by rw [← hW]) (by omega) (by omega) (by omega) (by omega)
      (by rw [← hBtd]; omega) (by omega) (by rw [← hW]; omega) hspDD hspP hspC
      (by rw [← hBtd]; omega) hspT (by rw [← hW]; omega) hKm ht hR0 hR2 hR3 hPP hword hwY hwA
      (by rw [← hW]; exact hwB)
    rw [← hNO, ← hW] at hOne
    light_call hOne using sr2lvkpreR with r1 μ1 ⟨-, hO1, hO2, hO3⟩
    refine ⟨by simp, μ1, r1, ?_, ?_, ?_, ?_⟩
    · simp only [State.mk.injEq, and_true]
      rw [update_frame_setLocal]
      simp only [setLocal]
      push_cast
      rfl
    · intro l' hl' s hs
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl' with h | rfl
      · have h' := sr2lvkdtl_mul G.NF h
        obtain ⟨e1, e2⟩ := hG1 l' h s hs
        refine ⟨?_, ?_⟩
        · rw [hO3 _ (by omega) (by omega) (by omega) (by omega) (by omega), e1]
        · rw [hO3 _ (by omega) (by omega) (by omega) (by omega) (by omega), e2]
      · refine ⟨?_, ?_⟩
        · exact (hO1 s hs).1
        · rw [show T0 + nT * G.NF + nT * NO + l' * G.NF + s = RFT + l' * G.NF + s by omega]
          exact (hO1 s hs).2
    · intro l' hl' s hs
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl' with h | rfl
      · have h' := sr2lvkdtl_mul NO h
        obtain ⟨e1, e2⟩ := hG2 l' h s hs
        refine ⟨?_, ?_⟩
        · rw [hO3 _ (by omega) (by omega) (by omega) (by omega) (by omega), e1]
        · rw [hO3 _ (by omega) (by omega) (by omega) (by omega) (by omega), e2]
      · refine ⟨?_, ?_⟩
        · rw [show T0 + nT * G.NF + l' * NO + s = SOT + l' * NO + s by omega]
          exact (hO2 s hs).1
        · rw [show T0 + nT * G.NF + nT * NO + nT * G.NF + l' * NO + s =
            ROT + l' * NO + s by omega]; exact (hO2 s hs).2
    · intro a ha hb
      rw [hTTd] at ha
      rw [hO3 a (by omega) (by omega) (by omega) (by omega) hb,
        hG3 a (by rw [hTTd]; exact ha) hb]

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
# Shared-rows 2.8532298: the sparse frame of a projected visible family (`ModSr2LayVisKindProjFrame`)

**Omitted slots.** The full bit geometry `par : Sr2lvgPar` (ModSr2LayVisKindGeo) has `NO` omitted
slots. The first `NOd` are the omitted sections of the unprojected (dense) blocks; the rest are
tiled by the **cells** of the projected groups: cell `(s, g, c)` (repetition `s < t`, group `g`,
copy `c < kk g`) occupies the omitted slots `[NOd + oc s g c, NOd + oc s g c + LA g + LB g)`.
In a cell, tag `l` with word `X` has the forbidden set `tab g (chunk) (string)` (local slots),
where
* `chunk = l / 2^{ko s g c} % 2^{yc g}` (`yc g` tag bits, disjoint across cells, all at or above
  bit `nKr` of the tag),
* `string = X / 2^{so s g c} % 2^{ac g}` (`ac g` word bits: the per-(tag, cell) digits),

and `tab g` is one constant table per group (ModSr2LayVisKindProjTable). The cell's `fc g`
forbidden slots are the omitted-source ranks `[ro s g c, ro s g c + fc g)` of `SO l`.

**The sparse frame** is an affine frame (`sr2lakfFrame`, ModSr2LayAffineKindFamFrame) with
* outer bin `= (F.bin, unused targets)`, `F = sr2lvgFrame par …` the dense frame;
* row prefix `= the dense-block omitted word` (`NOd` bits);
* local name of a point at a projected cell `= its omitted word on the cell` (`LA + LB` bits);
* middle prefix `= (slot, dense-block omitted sources, low tag bits < nKr)`;
* local key of a donor at a projected cell `= (chunk, the cell's omitted sources)`;
Records and tables are constants of the block type (program constants for the RAM).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Cell layout -/

/-- **Cell layout** of the projected omitted sections (per group `g`, per cell `(s, g, c)`). -/
structure Sr2lvkpfCells where
  /-- Group `g` is projected. -/
  isP : ℕ → Bool
  /-- Prefix and suffix bits of a cell (`A = 2^LA`, `B = 2^LB`). -/
  LA : ℕ → ℕ
  LB : ℕ → ℕ
  /-- Forbidden (omitted source) slots per cell. -/
  fc : ℕ → ℕ
  /-- Chunk bits per cell. -/
  yc : ℕ → ℕ
  /-- String bits per cell. -/
  ac : ℕ → ℕ
  /-- Balancing parameter (`E = 2 kE`). -/
  kE : ℕ → ℕ
  /-- Omitted slot offset of a cell (after the `NOd` dense slots). -/
  oc : ℕ → ℕ → ℕ → ℕ
  /-- Omitted source rank offset of a cell. -/
  ro : ℕ → ℕ → ℕ → ℕ
  /-- Chunk bit offset of a cell in the tag. -/
  ko : ℕ → ℕ → ℕ → ℕ
  /-- String bit offset of a cell in the tag word. -/
  so : ℕ → ℕ → ℕ → ℕ
  /-- The constant tables: group, chunk, string ↦ local forbidden set. -/
  tab : ℕ → ℕ → ℕ → Finset ℕ

namespace Sr2lvkpfCells

variable (C : Sr2lvkpfCells)

/-- Bits of a cell. -/
def Lc (g : ℕ) : ℕ := C.LA g + C.LB g

/-- The chunk of tag `l` at a cell. -/
def chunk (l s g c : ℕ) : ℕ := l / 2 ^ C.ko s g c % 2 ^ C.yc g

/-- The string of word `X` at a cell. -/
def str (X s g c : ℕ) : ℕ := X / 2 ^ C.so s g c % 2 ^ C.ac g

/-- The local forbidden set of tag `l` with word `X` at a cell. -/
def cellSet (l X s g c : ℕ) : Finset ℕ := C.tab g (C.chunk l s g c) (C.str X s g c)

/-- The projected cells `(s, g, c)` with `s < t`, `g < H`, `c < kk g`. -/
def cells (t H : ℕ) (kk : ℕ → ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range t ×ˢ range H).filter fun p => C.isP p.2 = true).biUnion fun p =>
    (range (kk p.2)).image fun c => (p.1, p.2, c)

/-- The projected part of the omitted forbidden set (global slots). -/
def projSO (t H : ℕ) (kk : ℕ → ℕ) (NOd l X : ℕ) : Finset ℕ :=
  (C.cells t H kk).biUnion fun q => (C.cellSet l X q.1 q.2.1 q.2.2).image (· + (NOd + C.oc q.1 q.2.1 q.2.2))

end Sr2lvkpfCells

/-! ## 2. The W12 records -/

/-- The key's sources are the bits of `y` at the local set `T` (in rank order). -/
def sr2lvkpfSrcOf (T : Finset ℕ) (y : ℕ) : ℕ := sr2lvgPack T fun i => y.testBit i

/-- `y` is a name of `key` in group `g` (some string's table entry carries the key's sources). -/
def sr2lvkpfIsName (C : Sr2lvkpfCells) (g key y : ℕ) : Bool :=
  (List.range (2 ^ C.ac g)).any fun s =>
    sr2lvkpfSrcOf (C.tab g (key / 2 ^ C.fc g) s) y == key % 2 ^ C.fc g

/-- The names of a key `= chunk · 2^fc + sources` of projected group `g`: all `y < 2^{LA+LB}`
whose bits at some string's table entry are the sources. -/
def sr2lvkpfNames (C : Sr2lvkpfCells) (g : ℕ) (key : ℕ) :
    Finset (Fin (2 ^ C.LA g * 2 ^ C.LB g)) :=
  univ.filter fun y => sr2lvkpfIsName C g key y.val = true

/-- Number of keys of projected group `g`. -/
def sr2lvkpfNKey (C : Sr2lvkpfCells) (g : ℕ) : ℕ := 2 ^ (C.yc g + C.fc g)

/-- The incidence lists of the keys. -/
def sr2lvkpfAdj (C : Sr2lvkpfCells) (g : ℕ) : List (List ℕ) :=
  (List.range (sr2lvkpfNKey C g)).map fun key =>
    (List.range (2 ^ C.LA g * 2 ^ C.LB g)).filter fun y => sr2lvkpfIsName C g key y

/-- The balancing hypotheses of `sr2if_balanced_exists` for group `g`. -/
def Sr2lvkpfBalHyp (C : Sr2lvkpfCells) (g : ℕ) : Prop :=
  16 ≤ C.kE g ∧
    (∀ key : Fin (sr2lvkpfNKey C g), (sr2lvkpfNames C g key.val).card ≤ 2 ^ C.LA g) ∧
    sr2lvkpfNKey C g * 2 ^ C.LA g ≤ 2 ^ (2 * (2 * C.kE g))

/-- The balanced prefix permutation of group `g` (identity if the hypotheses fail). -/
noncomputable def sr2lvkpfSigma (C : Sr2lvkpfCells) (g : ℕ) :
    Equiv.Perm (Fin (2 ^ C.LA g * 2 ^ C.LB g)) := by
  classical
  exact if h : Sr2lvkpfBalHyp C g then
    Classical.choose (sr2if_balanced_exists (fun key : Fin (sr2lvkpfNKey C g) =>
      sr2lvkpfNames C g key.val) (by positivity) h.1 h.2.1 h.2.2)
  else Equiv.refl _

/-- The trivial record (dense groups): one prefix, one suffix, one key, one name. -/
def sr2lvkpfTriv : Sr2IncRec := ⟨1, 1, 1, 1, [], [0], [0], [[0]]⟩

/-- **The W12 record of group `g`.** -/
noncomputable def sr2lvkpfRec (C : Sr2lvkpfCells) (g : ℕ) : Sr2IncRec :=
  if C.isP g then
    sr2ifOfPerm (2 ^ C.LA g) (2 ^ C.LB g) (2 * C.kE g) (sr2lvkpfNKey C g) [] (sr2lvkpfSigma C g)
      (sr2lvkpfAdj C g)
  else sr2lvkpfTriv

/-- The constant local tables of the entry: `kk g` copies per group, middle radix
`2^{yc + fc} · 2 kE` (projected) or `1` (dense). -/
noncomputable def sr2lvkpfLoc (C : Sr2lvkpfCells) (kk abu : ℕ → ℕ) : Sr2lakLoc where
  R := sr2lvkpfRec C
  kk := kk
  abu := abu

/-! ## 3. Points and donors -/

/-- **Data of the sparse frame**: full geometry, dense omitted width `NOd`, dense omitted sources
`FOd`, low tag bits `nKr` (the rest are chunk bits), cells, repetitions `t`, groups `H` and their
copies `kk`. -/
structure Sr2lvkpfDat where
  par : Sr2lvgPar
  NOd : ℕ
  FOd : ℕ
  nKr : ℕ
  C : Sr2lvkpfCells
  t : ℕ
  H : ℕ
  kk : ℕ → ℕ

namespace Sr2lvkpfDat

variable (d : Sr2lvkpfDat)

/-- Dense outer-bin count `2^NF (unS nP + 1)`. -/
def nBinF (nP : ℕ) : ℕ := 2 ^ d.par.NF * (d.par.unS nP + 1)

/-- Outer bin: the dense bin and the unused targets. -/
def outerN (nP v a : ℕ) : ℕ := d.par.binN v a + d.nBinF nP * d.par.unT v

/-- Row prefix: the dense-block omitted word. -/
def rpreN (v a : ℕ) : ℕ := sr2lvgEnc d.NOd fun i => d.par.ow (d.par.tag a) v a i

/-- Dense-block omitted sources of a pool. -/
def dS (a : ℕ) : ℕ := a / 2 ^ (d.par.nK + d.par.FF) % 2 ^ d.FOd

/-- Middle prefix: slot, dense-block omitted sources, low tag bits. -/
def mpreN (SL slot a : ℕ) : ℕ := slot + SL * (d.dS a + 2 ^ d.FOd * (d.par.tag a % 2 ^ d.nKr))

/-- Local name of a point at a cell (its omitted word on the cell). -/
def yN (v a s g c : ℕ) : ℕ :=
  if d.C.isP g then
    sr2lvgEnc (d.C.Lc g) fun i => d.par.ow (d.par.tag a) v a (d.NOd + d.C.oc s g c + i)
  else 0

/-- Local key of a donor of pool `a` at a cell: (chunk, the cell's omitted sources). -/
def keyN (a s g c : ℕ) : ℕ :=
  if d.C.isP g then
    d.C.chunk (d.par.tag a) s g c * 2 ^ d.C.fc g +
      a / 2 ^ (d.par.nK + d.par.FF + d.C.ro s g c) % 2 ^ d.C.fc g
  else 0

theorem mpreN_lt {SL slot : ℕ} (hs : slot < SL) (a : ℕ) :
    d.mpreN SL slot a < SL * (2 ^ d.FOd * 2 ^ d.nKr) := by
  have h1 : d.dS a < 2 ^ d.FOd := Nat.mod_lt _ (by positivity)
  have h2 : d.par.tag a % 2 ^ d.nKr < 2 ^ d.nKr := Nat.mod_lt _ (by positivity)
  have hX : d.dS a + 2 ^ d.FOd * (d.par.tag a % 2 ^ d.nKr) + 1 ≤ 2 ^ d.FOd * 2 ^ d.nKr := by
    calc _ ≤ 2 ^ d.FOd + 2 ^ d.FOd * (d.par.tag a % 2 ^ d.nKr) := by omega
      _ = 2 ^ d.FOd * (d.par.tag a % 2 ^ d.nKr + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  unfold mpreN
  calc _ < SL + SL * (d.dS a + 2 ^ d.FOd * (d.par.tag a % 2 ^ d.nKr)) := by omega
    _ = SL * (d.dS a + 2 ^ d.FOd * (d.par.tag a % 2 ^ d.nKr) + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hX

theorem outerN_lt {nP numR v a : ℕ} (hv : v < numR) (ha : a < nP) :
    d.outerN nP v a < d.nBinF nP * (d.par.unT numR + 1) := by
  have h1 := d.par.binN_lt v ha
  have h2 : d.par.unT v ≤ d.par.unT numR := Nat.div_le_div_right hv.le
  unfold outerN
  calc _ < d.nBinF nP + d.nBinF nP * d.par.unT v := by unfold nBinF; omega
    _ = d.nBinF nP * (d.par.unT v + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- **The point data** of the sparse frame. -/
def pts (numR numJ nP : ℕ) (π : Fin numJ → Fin nP) : Sr2lakPts numR numJ nP where
  nOut := d.nBinF nP * (d.par.unT numR + 1)
  nRP := 2 ^ d.NOd
  nMP := sr2lvgSL numJ nP * (2 ^ d.FOd * 2 ^ d.nKr)
  outer P := d.outerN nP P.1.val P.2.val
  rpre P := d.rpreN P.1.val P.2.val
  mpre _ j := d.mpreN (sr2lvgSL numJ nP) (j.val / nP) (π j).val
  y P s g c := d.yN P.1.val P.2.val s g c
  key _ j s g c := d.keyN (π j).val s g c
  outer_lt P := d.outerN_lt P.1.2 P.2.2
  rpre_lt _ := sr2lvg_enc_lt _ _
  mpre_lt _ j := d.mpreN_lt (sr2lvg_slot_lt j) _

end Sr2lvkpfDat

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
# Shared-rows 2.8532298: the tag-pair estimator with tag-dependent local factors
(`ModSr2LayVisKindProjEst`)

Generalizes `ModSr2LayVisKindEst` (dense visible): the per-pair local factor may depend on the
two **tags** as well as on their words, `T α l₁ l₂ X₁ X₂ ≥ 0`. The projected visible kind needs
this, because the omitted forbidden set of a projected cell is a table entry at the tag's
**chunk** (a function of the tag itself), with a **string** read from the tag's word.

With binary digits and tag words `X_l = sr2lveWordN φ l` (ModSr2LayVisKindEst):
* the test is `test_α(φ) = Σ_{l₁ ≠ l₂ < nT} wt l₁ l₂ · T α l₁ l₂ X_{l₁} X_{l₂}`;
* the pair mean is `pm α l₁ l₂ = 4^{−Bt} Σ_{x, y < 2^Bt} T α l₁ l₂ x y`;
* the normalizer is the exact mean `Z_α = Σ_{l₁ ≠ l₂} wt l₁ l₂ · pm α l₁ l₂`;
* the potential is `Σ_{α ∈ A} test_α / Z_α`, and `pe = sr2lceInt D pot`, capped (`sr2lvkpePeC`).

Results (same as the dense file): `sr2lvkpe_mean` (mean of the potential `≤ |A|`),
`sr2lvkpe_peC_step` (`pe_step`), `sr2lvkpe_peC_init`/`sr2lvkpe_peC_le` (`pe_init`, `pe_word`),
and `sr2lvkpe_final` (`pe_final`: at a good frame, `test_α ≤ (|A| + 1/D) Z_α`).

The core RAM computes `pe` exactly, so a
kind instantiates `T` and `wt` with casts of rationals; `sr2lvkpeUp e = 2^{−⌊e⌋}` is an upper
bound of `2^{−e}` within a factor `2` (`sr2lvkpe_up_bounds`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {ι : Type*}

/-- The test of alternative `α` at digits `φ`. -/
noncomputable def sr2lvkpeTest {nT Bt : ℕ} (wt : ℕ → ℕ → ℝ) (T : ι → ℕ → ℕ → ℕ → ℕ → ℝ)
    (α : ι) (φ : Fin (nT * Bt) → Fin 2) : ℝ :=
  ∑ l₁ ∈ range nT, ∑ l₂ ∈ range nT,
    if l₁ = l₂ then 0 else wt l₁ l₂ * T α l₁ l₂ (sr2lveWordN φ l₁) (sr2lveWordN φ l₂)

/-- The pair mean of the local factor over two uniform words. -/
noncomputable def sr2lvkpePm (Bt : ℕ) (T : ι → ℕ → ℕ → ℕ → ℕ → ℝ) (α : ι) (l₁ l₂ : ℕ) : ℝ :=
  (∑ x ∈ range (2 ^ Bt), ∑ y ∈ range (2 ^ Bt), T α l₁ l₂ x y) / ((2 ^ Bt : ℕ) : ℝ) ^ 2

/-- The normalizer: the exact mean of the test. -/
noncomputable def sr2lvkpeZ (nT Bt : ℕ) (wt : ℕ → ℕ → ℝ) (T : ι → ℕ → ℕ → ℕ → ℕ → ℝ)
    (α : ι) : ℝ :=
  ∑ l₁ ∈ range nT, ∑ l₂ ∈ range nT,
    if l₁ = l₂ then 0 else wt l₁ l₂ * sr2lvkpePm Bt T α l₁ l₂

/-- **The potential.** -/
noncomputable def sr2lvkpePot {nT Bt : ℕ} (A : Finset ι) (wt : ℕ → ℕ → ℝ)
    (T : ι → ℕ → ℕ → ℕ → ℕ → ℝ) (φ : Fin (nT * Bt) → Fin 2) : ℝ :=
  ∑ α ∈ A, sr2lvkpeTest wt T α φ / sr2lvkpeZ nT Bt wt T α

/-- **The estimator** `⌊D · conditional mean of the potential⌋`. -/
noncomputable def sr2lvkpePe (nT Bt D : ℕ) (A : Finset ι) (wt : ℕ → ℕ → ℝ)
    (T : ι → ℕ → ℕ → ℕ → ℕ → ℝ) : List ℕ → ℕ :=
  sr2lceInt (nd := nT * Bt) (rad := 2) D (sr2lvkpePot A wt T)

/-- The sum of a test over all digits is `2^{nT Bt}` times its normalizer. -/
theorem sr2lvkpe_test_sum {nT Bt : ℕ} (wt : ℕ → ℕ → ℝ) (T : ι → ℕ → ℕ → ℕ → ℕ → ℝ) (α : ι) :
    ∑ φ : Fin (nT * Bt) → Fin 2, sr2lvkpeTest wt T α φ =
      ((2 : ℝ) ^ (nT * Bt)) * sr2lvkpeZ nT Bt wt T α := by
  unfold sr2lvkpeTest sr2lvkpeZ
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun l₁ hl₁ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun l₂ hl₂ => ?_
  by_cases h : l₁ = l₂
  · simp [h]
  · simp only [h, ite_false]
    rw [← mul_sum]
    have := sr2lve_pair_sum (nT := nT) (Bt := Bt) (fun x y => T α l₁ l₂ x y)
      (mem_range.1 hl₁) (mem_range.1 hl₂) h
    rw [this]
    have hn : 2 ≤ nT := by
      have := mem_range.1 hl₁; have := mem_range.1 hl₂; omega
    unfold sr2lvkpePm
    have hpos : (0 : ℝ) < ((2 ^ Bt : ℕ) : ℝ) := by positivity
    have hpow : ((2 ^ Bt : ℕ) : ℝ) ^ (nT - 2) * ((2 ^ Bt : ℕ) : ℝ) ^ 2 = (2 : ℝ) ^ (nT * Bt) := by
      rw [← pow_add, Nat.sub_add_cancel hn]
      push_cast
      rw [← pow_mul, mul_comm]
    field_simp
    rw [← hpow]
    ring

theorem sr2lvkpe_test_nonneg {nT Bt : ℕ} {wt : ℕ → ℕ → ℝ} {T : ι → ℕ → ℕ → ℕ → ℕ → ℝ}
    (hwt : ∀ l₁ l₂, 0 ≤ wt l₁ l₂) (hT : ∀ α l₁ l₂ x y, 0 ≤ T α l₁ l₂ x y) (α : ι)
    (φ : Fin (nT * Bt) → Fin 2) : 0 ≤ sr2lvkpeTest wt T α φ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split
    · exact le_rfl
    · exact mul_nonneg (hwt _ _) (hT _ _ _ _ _)

theorem sr2lvkpe_Z_nonneg (nT Bt : ℕ) {wt : ℕ → ℕ → ℝ} {T : ι → ℕ → ℕ → ℕ → ℕ → ℝ}
    (hwt : ∀ l₁ l₂, 0 ≤ wt l₁ l₂) (hT : ∀ α l₁ l₂ x y, 0 ≤ T α l₁ l₂ x y) (α : ι) :
    0 ≤ sr2lvkpeZ nT Bt wt T α := by
  unfold sr2lvkpeZ sr2lvkpePm
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  split
  · exact le_rfl
  · exact mul_nonneg (hwt _ _)
      (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hT _ _ _ _ _) (by positivity))

/-- **The mean of the potential** is at most the number of alternatives. -/
theorem sr2lvkpe_mean {nT Bt : ℕ} (A : Finset ι) (wt : ℕ → ℕ → ℝ)
    (T : ι → ℕ → ℕ → ℕ → ℕ → ℝ) :
    sr2lceMean (sr2lvkpePot (nT := nT) (Bt := Bt) A wt T) [] ≤ A.card := by
  rw [sr2lce_init]
  have hcard : (Fintype.card (Fin (nT * Bt) → Fin 2) : ℝ) = (2 : ℝ) ^ (nT * Bt) := by
    simp
  rw [hcard]
  unfold sr2lvkpePot
  rw [sum_comm]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (nT * Bt) := by positivity
  rw [div_le_iff₀ hpos]
  calc ∑ α ∈ A, ∑ φ : Fin (nT * Bt) → Fin 2,
        sr2lvkpeTest wt T α φ / sr2lvkpeZ nT Bt wt T α
      = ∑ α ∈ A, (2 : ℝ) ^ (nT * Bt) *
          (sr2lvkpeZ nT Bt wt T α / sr2lvkpeZ nT Bt wt T α) := by
        refine sum_congr rfl fun α _ => ?_
        rw [← sum_div, sr2lvkpe_test_sum]
        ring
    _ ≤ ∑ _α ∈ A, (2 : ℝ) ^ (nT * Bt) * 1 :=
        sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (div_self_le_one _) hpos.le
    _ = A.card * (2 : ℝ) ^ (nT * Bt) := by simp [mul_comm]

/-- A zero normalizer forces a zero test. -/
theorem sr2lvkpe_test_of_Z {nT Bt : ℕ} {wt : ℕ → ℕ → ℝ} {T : ι → ℕ → ℕ → ℕ → ℕ → ℝ}
    (hwt : ∀ l₁ l₂, 0 ≤ wt l₁ l₂) (hT : ∀ α l₁ l₂ x y, 0 ≤ T α l₁ l₂ x y) (α : ι)
    (hZ : sr2lvkpeZ nT Bt wt T α = 0) (φ : Fin (nT * Bt) → Fin 2) :
    sr2lvkpeTest wt T α φ = 0 := by
  have hsum := sr2lvkpe_test_sum (nT := nT) (Bt := Bt) wt T α
  rw [hZ, mul_zero] at hsum
  exact (sum_eq_zero_iff_of_nonneg fun ψ _ => sr2lvkpe_test_nonneg hwt hT α ψ).1 hsum φ
    (mem_univ _)

theorem sr2lvkpe_pot_nonneg {nT Bt : ℕ} (A : Finset ι) {wt : ℕ → ℕ → ℝ}
    {T : ι → ℕ → ℕ → ℕ → ℕ → ℝ} (hwt : ∀ l₁ l₂, 0 ≤ wt l₁ l₂)
    (hT : ∀ α l₁ l₂ x y, 0 ≤ T α l₁ l₂ x y) (φ : Fin (nT * Bt) → Fin 2) :
    0 ≤ sr2lvkpePot A wt T φ :=
  sum_nonneg fun α _ => div_nonneg (sr2lvkpe_test_nonneg hwt hT α φ)
    (sr2lvkpe_Z_nonneg nT Bt hwt hT α)

/-- `pe_step`. -/
theorem sr2lvkpe_step {nT Bt D : ℕ} (A : Finset ι) (wt : ℕ → ℕ → ℝ)
    (T : ι → ℕ → ℕ → ℕ → ℕ → ℝ) (pre : List ℕ) (hlen : pre.length < nT * Bt)
    (hlt : ∀ x ∈ pre, x < 2) :
    ∃ d < 2, sr2lvkpePe nT Bt D A wt T (pre ++ [d]) ≤ sr2lvkpePe nT Bt D A wt T pre :=
  sr2lceInt_step (by norm_num) D _ pre hlen hlt

/-- **`pe_final`**: at a good frame every test is at most `(|A| + 1/D)` times its mean. -/
theorem sr2lvkpe_final {nT Bt D : ℕ} (hD : 0 < D) (A : Finset ι) {wt : ℕ → ℕ → ℝ}
    {T : ι → ℕ → ℕ → ℕ → ℕ → ℝ} (hwt : ∀ l₁ l₂, 0 ≤ wt l₁ l₂)
    (hT : ∀ α l₁ l₂ x y, 0 ≤ T α l₁ l₂ x y) (φ : Fin (nT * Bt) → Fin 2)
    (hφ : sr2lvkpePe nT Bt D A wt T (sr2lcDigits φ) ≤ sr2lvkpePe nT Bt D A wt T [])
    {α : ι} (hα : α ∈ A) :
    sr2lvkpeTest wt T α φ ≤ ((A.card : ℝ) + 1 / D) * sr2lvkpeZ nT Bt wt T α := by
  have hfin := sr2lceInt_final hD _ (sr2lvkpe_pot_nonneg A hwt hT) φ hφ
  have hmean := sr2lvkpe_mean (nT := nT) (Bt := Bt) A wt T
  have hZ0 := sr2lvkpe_Z_nonneg nT Bt hwt hT α
  rcases hZ0.lt_or_eq with hZ | hZ
  · have hterm : sr2lvkpeTest wt T α φ / sr2lvkpeZ nT Bt wt T α ≤ sr2lvkpePot A wt T φ :=
      single_le_sum (f := fun α => sr2lvkpeTest wt T α φ / sr2lvkpeZ nT Bt wt T α)
        (fun β _ => div_nonneg (sr2lvkpe_test_nonneg hwt hT β φ)
          (sr2lvkpe_Z_nonneg nT Bt hwt hT β)) hα
    rw [div_le_iff₀ hZ] at hterm
    have : sr2lvkpePot A wt T φ ≤ (A.card : ℝ) + 1 / D := by linarith
    nlinarith
  · rw [sr2lvkpe_test_of_Z hwt hT α hZ.symm φ, ← hZ, mul_zero]

/-! ## The capped estimator (`pe_word`) -/

/-- The estimator capped at `D |A| + 1` (above its initial value). -/
noncomputable def sr2lvkpePeC (nT Bt D : ℕ) (A : Finset ι) (wt : ℕ → ℕ → ℝ)
    (T : ι → ℕ → ℕ → ℕ → ℕ → ℝ) (pre : List ℕ) : ℕ :=
  min (sr2lvkpePe nT Bt D A wt T pre) (D * A.card + 1)

theorem sr2lvkpe_init_le {nT Bt D : ℕ} (A : Finset ι) (wt : ℕ → ℕ → ℝ)
    (T : ι → ℕ → ℕ → ℕ → ℕ → ℝ) : sr2lvkpePe nT Bt D A wt T [] ≤ D * A.card := by
  unfold sr2lvkpePe sr2lceInt
  have h := sr2lvkpe_mean (nT := nT) (Bt := Bt) A wt T
  have h2 : (D : ℝ) * sr2lceMean (sr2lvkpePot (nT := nT) (Bt := Bt) A wt T) [] ≤
      ((D * A.card : ℕ) : ℝ) := by
    push_cast; exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  exact (Nat.floor_le_floor h2).trans (Nat.floor_natCast _).le

theorem sr2lvkpe_peC_init {nT Bt D : ℕ} (A : Finset ι) (wt : ℕ → ℕ → ℝ)
    (T : ι → ℕ → ℕ → ℕ → ℕ → ℝ) :
    sr2lvkpePeC nT Bt D A wt T [] = sr2lvkpePe nT Bt D A wt T [] := by
  have := sr2lvkpe_init_le (nT := nT) (Bt := Bt) (D := D) A wt T
  unfold sr2lvkpePeC; omega

theorem sr2lvkpe_peC_le {nT Bt D : ℕ} (A : Finset ι) (wt : ℕ → ℕ → ℝ)
    (T : ι → ℕ → ℕ → ℕ → ℕ → ℝ) (pre : List ℕ) :
    sr2lvkpePeC nT Bt D A wt T pre ≤ D * A.card + 1 :=
  min_le_right _ _

theorem sr2lvkpe_peC_step {nT Bt D : ℕ} (A : Finset ι) (wt : ℕ → ℕ → ℝ)
    (T : ι → ℕ → ℕ → ℕ → ℕ → ℝ) (pre : List ℕ) (hlen : pre.length < nT * Bt)
    (hlt : ∀ x ∈ pre, x < 2) :
    ∃ d < 2, sr2lvkpePeC nT Bt D A wt T (pre ++ [d]) ≤ sr2lvkpePeC nT Bt D A wt T pre := by
  obtain ⟨d, hd, h⟩ := sr2lvkpe_step (D := D) A wt T pre hlen hlt
  exact ⟨d, hd, by unfold sr2lvkpePeC; omega⟩

/-- A good frame for the capped estimator is good for the estimator. -/
theorem sr2lvkpe_peC_good {nT Bt D : ℕ} (A : Finset ι) (wt : ℕ → ℕ → ℝ)
    (T : ι → ℕ → ℕ → ℕ → ℕ → ℝ) {pre : List ℕ}
    (h : sr2lvkpePeC nT Bt D A wt T pre ≤ sr2lvkpePeC nT Bt D A wt T []) :
    sr2lvkpePe nT Bt D A wt T pre ≤ sr2lvkpePe nT Bt D A wt T [] := by
  have h0 := sr2lvkpe_init_le (nT := nT) (Bt := Bt) (D := D) A wt T
  rw [sr2lvkpe_peC_init] at h
  unfold sr2lvkpePeC at h
  omega

/-! ## Rational local factors: `2^{−⌊e⌋}` -/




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
# Shared-rows 2.8532298: exchange moments of a projected visible word (`ModSr2LayVisMomentProj`)

concise §4 "Visible" (projected omitted section) and §5 ("For a projected omitted section use
the smaller of its uniform score and `y₀ + a₀`"): the omitted permutation of a tag `λ` is read
from a table at the key `(chunk λ, str λ)`: its projected chunk and a free menu string
`str λ ∈ Fin A` (rate `a₀`). Distinct keys have independent uniform table entries (the χ
factor); equal keys (same chunk, probability `1/A` over the strings) cost nothing. Hence, at
every power `u` of a list simultaneously, some choice of fixed sets, strings and table has

`Σ_{λ₁ ≠ λ₂} 2^{−u e(λ₁, λ₂)} ≤ |us| · Σ_{λ₁ ≠ λ₂} sec_f(u) · (sec_o(u) + [chunk λ₁ = chunk λ₂] / A)`

(`sr2lvmp_proj_exists`). With balanced chunks the bracket sums to `|τ|²/(Y A)`, i.e. the rate
`2k − (y₀ + a₀)`, which the ledger's menu guard `σ ≤ y₀ + a₀ − χ(R − m, o, u)` puts below the χ
term.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Over all per-coordinate choices from `C`, a test on one coordinate sums to `|C|^(n−1)` times
its sum. -/
theorem sr2lvmp_pi_single_sum {τ β : Type*} [Fintype τ] [DecidableEq τ] [DecidableEq β]
    (C : Finset β) (g : β → ℝ) (a : τ) :
    ∑ s ∈ Fintype.piFinset (fun _ : τ => C), g (s a) =
      (C.card : ℝ) ^ (Fintype.card τ - 1) * ∑ x ∈ C, g x := by
  have hexp : ∀ s ∈ Fintype.piFinset (fun _ : τ => C),
      g (s a) = ∑ x ∈ C, g x * ∏ i, (if i = a then (if s i = x then (1 : ℝ) else 0) else 1) := by
    intro s hs
    have hsa : s a ∈ C := Fintype.mem_piFinset.mp hs a
    have hprod : ∀ x, ∏ i, (if i = a then (if s i = x then (1 : ℝ) else 0) else 1) =
        (if s a = x then 1 else 0) := by
      intro x
      rw [← Finset.prod_erase_mul _ _ (mem_univ a), Finset.prod_eq_one]
      · simp
      · intro i hi; simp [(mem_erase.mp hi).1]
    simp_rw [hprod]
    rw [sum_eq_single (s a)]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact absurd hsa h
  rw [sum_congr rfl hexp, sum_comm, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [← mul_sum, mul_comm]
  congr 1
  rw [← Finset.prod_univ_sum (t := fun _ : τ => C)
    (f := fun i z => if i = a then (if z = x then (1 : ℝ) else 0) else 1)]
  rw [← Finset.prod_erase_mul _ _ (mem_univ a)]
  have ha : ∑ z ∈ C, (if a = a then (if z = x then (1 : ℝ) else 0) else 1) = 1 := by simp [hx]
  rw [ha, mul_one, Finset.prod_congr rfl (g := fun _ => (C.card : ℝ))]
  · rw [prod_const, card_erase_of_mem (mem_univ a), card_univ]
  · intro i hi; simp [(mem_erase.mp hi).1]

/-- Table sum at two keys: `Σ_tab g(tab k₁, tab k₂) ≤ |C|^{|K|} (sec + [k₁ = k₂])` when the
diagonal of `g` is `1` and the pair sum is at most `|C|² sec`. -/
theorem sr2lvmp_table_le {K β : Type*} [Fintype K] [DecidableEq K] [DecidableEq β]
    (C : Finset β) (g : β → β → ℝ) (sec : ℝ) (hsec : 0 ≤ sec) (hdiag : ∀ x ∈ C, g x x = 1)
    (hpair : ∑ x ∈ C, ∑ y ∈ C, g x y ≤ (C.card : ℝ) ^ 2 * sec) (k₁ k₂ : K) :
    ∑ t ∈ Fintype.piFinset (fun _ : K => C), g (t k₁) (t k₂) ≤
      (C.card : ℝ) ^ Fintype.card K * (sec + if k₁ = k₂ then 1 else 0) := by
  by_cases hk : k₁ = k₂
  · subst hk
    rw [sr2lvmp_pi_single_sum C (fun x => g x x) k₁, sum_congr rfl hdiag]
    simp only [sum_const, nsmul_eq_mul, mul_one, ite_true]
    have hK : 1 ≤ Fintype.card K := Fintype.card_pos_iff.mpr ⟨k₁⟩
    have : (C.card : ℝ) ^ (Fintype.card K - 1) * C.card = (C.card : ℝ) ^ Fintype.card K := by
      rw [← pow_succ, Nat.sub_add_cancel hK]
    rw [this]
    have : (0 : ℝ) ≤ (C.card : ℝ) ^ Fintype.card K := by positivity
    nlinarith
  · rw [sr2lvm_pi_pair_sum C g hk]
    simp only [hk, ite_false, add_zero]
    have h2 : 2 ≤ Fintype.card K := by
      have := Fintype.card_le_of_injective (fun b : Bool => if b then k₁ else k₂) (by
        intro a b hab; cases a <;> cases b <;> simp_all [eq_comm])
      simpa using this
    calc (C.card : ℝ) ^ (Fintype.card K - 2) * ∑ x ∈ C, ∑ y ∈ C, g x y
        ≤ (C.card : ℝ) ^ (Fintype.card K - 2) * ((C.card : ℝ) ^ 2 * sec) :=
          mul_le_mul_of_nonneg_left hpair (by positivity)
      _ = (C.card : ℝ) ^ Fintype.card K * sec := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h2]





end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: one good menu table per block type (`ModSr2LayVisKindProjTable`)

The omitted
permutation of a projected cell is read from a **finite local table** `T : κ × Fin A → subsets`
at the key (chunk, menu string). The table is one constant per cell type (it is repeated over the
`t` repetitions of `incPhi`), chosen once by finite search; the per-tag menu strings are the
`N`-dependent digits.

`sr2lvkpt_good_table`: for every finite set of powers `us`, some table has, at every power,

`Σ_{k₁, k₂ ∈ κ × Fin A} 2^{−u |T k₁ \ T k₂|} ≤ |us| · (|K|² · sec(u) + |K|)`, `|K| = |κ| · A`,

the mean over uniform tables (distinct keys independent, `sr2lvmp_table_le`) times the number of
tests (`sr2lsf_exists_tests_le`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The table test at power `u`: the sum over all ordered key pairs. -/
noncomputable def sr2lvkptTest {K : Type*} [Fintype K] {Mo Fo : ℕ}
    (T : K → Finset (Fin (Mo + Fo))) (u : ℚ) : ℝ :=
  ∑ k₁ : K, ∑ k₂ : K, (2 : ℝ) ^ (-(u : ℝ) * ((T k₁ \ T k₂).card : ℝ))

theorem sr2lvkptTest_nonneg {K : Type*} [Fintype K] {Mo Fo : ℕ}
    (T : K → Finset (Fin (Mo + Fo))) (u : ℚ) : 0 ≤ sr2lvkptTest T u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity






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
# Shared-rows 2.8532298: menu tables with bounded rows, exact section mean (`ModSr2LayVisKindProjTableRowE`)

Prefix `sr2lvkpte`. As `ModSr2LayVisKindProjTableRow`, but against the **exact** section mean
`sr2lvkpteSec Mo Fo u = |subs|^{−2} Σ_{S₁,S₂} 2^{−u|S₁ \ S₂|}` instead of the χ-bound
`sr2lvmSec`, so it needs no χ preconditions (only `u ≥ 0`), main-approved 2026-12-22 for the
projected `pe_final` (the per-cell χ comparison is then done at a fixed tilt, `srChi_sound`).

`sr2lvkpte_good_table_row`: some table of `Fo`-subsets has, at every power `u ∈ us` (`u ≥ 0`),
* the pair test `≤ 2|us| (|K|² sec(u) + |K| + 1)`;
* every row `≤ 2 |K| sec(u) + log₂ (2 |us| |K|) + 2`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The pair factor of two subsets at power `u`. -/
noncomputable def sr2lvkpteF {n : ℕ} (u : ℚ) (S₁ S₂ : Finset (Fin n)) : ℝ :=
  (2 : ℝ) ^ (-(u : ℝ) * ((S₁ \ S₂).card : ℝ))

theorem sr2lvkpte_F_nonneg {n : ℕ} (u : ℚ) (S₁ S₂ : Finset (Fin n)) : 0 ≤ sr2lvkpteF u S₁ S₂ := by
  unfold sr2lvkpteF; positivity

/-- **The exact section mean** `|subs|^{−2} Σ_{S₁,S₂} 2^{−u|S₁ \ S₂|}` (no χ preconditions). -/
noncomputable def sr2lvkpteSec (Mo Fo : ℕ) (u : ℚ) : ℝ :=
  (∑ S₁ ∈ sr2lvmSubs Mo Fo, ∑ S₂ ∈ sr2lvmSubs Mo Fo, sr2lvkpteF u S₁ S₂) /
    ((sr2lvmSubs Mo Fo).card : ℝ) ^ 2

theorem sr2lvkpte_sec_nonneg (Mo Fo : ℕ) (u : ℚ) : 0 ≤ sr2lvkpteSec Mo Fo u := by
  unfold sr2lvkpteSec
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sr2lvkpte_F_nonneg _ _ _)
    (by positivity)

/-- The pair sum is `|subs|²` times the exact mean. -/
theorem sr2lvkpte_pair_le (Mo Fo : ℕ) (u : ℚ) :
    ∑ S₁ ∈ sr2lvmSubs Mo Fo, ∑ S₂ ∈ sr2lvmSubs Mo Fo, (2 : ℝ) ^ (-(u : ℝ) * ((S₁ \ S₂).card : ℝ)) ≤
      ((sr2lvmSubs Mo Fo).card : ℝ) ^ 2 * sr2lvkpteSec Mo Fo u := by
  have hpos : (0 : ℝ) < ((sr2lvmSubs Mo Fo).card : ℝ) ^ 2 := by
    have := sr2lvmSubs_card_pos Mo Fo; positivity
  unfold sr2lvkpteSec
  rw [mul_div_cancel₀ _ hpos.ne']
  rfl

/-- **Mean of the table test** over uniform tables of `Fo`-subsets (exact section mean). -/
theorem sr2lvkpte_mean {K : Type*} [Fintype K] [DecidableEq K] (Mo Fo : ℕ) (u : ℚ) :
    ∑ T ∈ Fintype.piFinset (fun _ : K => sr2lvmSubs Mo Fo), sr2lvkptTest T u ≤
      ((sr2lvmSubs Mo Fo).card : ℝ) ^ Fintype.card K *
        ((Fintype.card K : ℝ) ^ 2 * sr2lvkpteSec Mo Fo u + Fintype.card K) := by
  unfold sr2lvkptTest
  rw [sum_comm]
  have h1 : ∀ k₁ : K, ∑ T ∈ Fintype.piFinset (fun _ : K => sr2lvmSubs Mo Fo),
      ∑ k₂ : K, (2 : ℝ) ^ (-(u : ℝ) * ((T k₁ \ T k₂).card : ℝ)) ≤
      ∑ k₂ : K, ((sr2lvmSubs Mo Fo).card : ℝ) ^ Fintype.card K *
        (sr2lvkpteSec Mo Fo u + if k₁ = k₂ then 1 else 0) := by
    intro k₁
    rw [sum_comm]
    exact sum_le_sum fun k₂ _ => sr2lvmp_table_le (sr2lvmSubs Mo Fo)
      (fun x y => (2 : ℝ) ^ (-(u : ℝ) * ((x \ y).card : ℝ))) (sr2lvkpteSec Mo Fo u)
      (sr2lvkpte_sec_nonneg _ _ _) (fun x _ => by simp) (sr2lvkpte_pair_le Mo Fo u) k₁ k₂
  refine (sum_le_sum fun k₁ _ => h1 k₁).trans (le_of_eq ?_)
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq,
    mem_univ, ite_true, mul_one]
  ring

/-- **All rows are equal**: the row sum of a subset depends only on its size. -/
theorem sr2lvkpte_row_inv (Mo Fo : ℕ) (u : ℚ) {S₁ S₁' : Finset (Fin (Mo + Fo))}
    (h : S₁.card = S₁'.card) :
    ∑ S₂ ∈ sr2lvmSubs Mo Fo, sr2lvkpteF u S₁ S₂ = ∑ S₂ ∈ sr2lvmSubs Mo Fo, sr2lvkpteF u S₁' S₂ := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq S₁ S₁' h
  rw [← hσ]
  refine Finset.sum_nbij' (fun S => S.map σ.toEmbedding) (fun S => S.map σ.symm.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [sr2lvmSubs, mem_powersetCard, subset_univ, true_and, card_map] at hS ⊢; exact hS
  · intro S hS
    simp only [sr2lvmSubs, mem_powersetCard, subset_univ, true_and, card_map] at hS ⊢; exact hS
  · intro S _
    simp [Finset.map_map]
  · intro S _
    simp [Finset.map_map]
  · intro S _
    unfold sr2lvkpteF
    rw [← Finset.map_sdiff, card_map]

/-- **Row bound**: every row of the subset pair matrix is at most `|subs| · sec(u)`. -/
theorem sr2lvkpte_row_le (Mo Fo : ℕ) (u : ℚ) {S₁ : Finset (Fin (Mo + Fo))}
    (hS : S₁ ∈ sr2lvmSubs Mo Fo) :
    ∑ S₂ ∈ sr2lvmSubs Mo Fo, sr2lvkpteF u S₁ S₂ ≤ ((sr2lvmSubs Mo Fo).card : ℝ) * sr2lvkpteSec Mo Fo u := by
  have hall : ∀ S ∈ sr2lvmSubs Mo Fo, ∑ S₂ ∈ sr2lvmSubs Mo Fo, sr2lvkpteF u S S₂ =
      ∑ S₂ ∈ sr2lvmSubs Mo Fo, sr2lvkpteF u S₁ S₂ := by
    intro S hS'
    apply sr2lvkpte_row_inv
    simp only [sr2lvmSubs, mem_powersetCard] at hS hS'
    rw [hS.2, hS'.2]
  have hp := sr2lvkpte_pair_le Mo Fo u
  have e : ∑ S ∈ sr2lvmSubs Mo Fo, ∑ S₂ ∈ sr2lvmSubs Mo Fo, sr2lvkpteF u S S₂ =
      ((sr2lvmSubs Mo Fo).card : ℝ) * ∑ S₂ ∈ sr2lvmSubs Mo Fo, sr2lvkpteF u S₁ S₂ := by
    rw [Finset.sum_congr rfl hall, sum_const, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (sr2lvmSubs Mo Fo).card := by exact_mod_cast sr2lvmSubs_card_pos Mo Fo
  change ∑ S ∈ sr2lvmSubs Mo Fo, ∑ S₂ ∈ sr2lvmSubs Mo Fo, sr2lvkpteF u S S₂ ≤ _ at hp
  rw [e, sq, mul_assoc] at hp
  exact le_of_mul_le_mul_left hp hpos

/-- The pair factor is at most `1` on subsets of the table's size. -/
theorem sr2lvkpte_F_le_one {n : ℕ} (u : ℚ) (hu : 0 ≤ u)
    (S₁ S₂ : Finset (Fin n)) : sr2lvkpteF u S₁ S₂ ≤ 1 := by
  unfold sr2lvkpteF
  have hu0 : (0 : ℝ) ≤ u := by exact_mod_cast hu
  apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
  have : (0 : ℝ) ≤ ((S₁ \ S₂).card : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- `2^x ≤ 1 + x` on `[0, 1]`. -/
theorem sr2lvkpte_two_rpow_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (2 : ℝ) ^ x ≤ 1 + x := by
  have := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) h0 h1
  norm_num at this ⊢; linarith

/-- The exponential row test of row `k₁`. -/
noncomputable def sr2lvkpteRow {K : Type*} [Fintype K] [DecidableEq K] {n : ℕ}
    (T : K → Finset (Fin n)) (u : ℚ) (k₁ : K) : ℝ :=
  ∏ k₂ ∈ univ.erase k₁, (1 + sr2lvkpteF u (T k₁) (T k₂))

theorem sr2lvkpte_row_nonneg {K : Type*} [Fintype K] [DecidableEq K] {n : ℕ}
    (T : K → Finset (Fin n)) (u : ℚ) (k₁ : K) : 0 ≤ sr2lvkpteRow T u k₁ :=
  prod_nonneg fun k _ => by have := sr2lvkpte_F_nonneg u (T k₁) (T k); linarith

/-- **Mean of the row test** over uniform tables: `≤ |subs|^{|K|} (1 + sec)^{|K| − 1}`. -/
theorem sr2lvkpte_row_mean {K : Type*} [Fintype K] [DecidableEq K] (Mo Fo : ℕ) (u : ℚ)
    (k₁ : K) :
    ∑ T ∈ Fintype.piFinset (fun _ : K => sr2lvmSubs Mo Fo), sr2lvkpteRow T u k₁ ≤
      ((sr2lvmSubs Mo Fo).card : ℝ) ^ Fintype.card K *
        (1 + sr2lvkpteSec Mo Fo u) ^ (Fintype.card K - 1) := by
  classical
  set C := sr2lvmSubs Mo Fo
  set g : Finset (Fin (Mo + Fo)) → K → Finset (Fin (Mo + Fo)) → ℝ := fun S i x =>
    if i = k₁ then (if x = S then 1 else 0) else 1 + sr2lvkpteF u S x
  have hsplit : ∀ T ∈ Fintype.piFinset (fun _ : K => C),
      sr2lvkpteRow T u k₁ = ∑ S ∈ C, ∏ i, g S i (T i) := by
    intro T hT
    have hk : T k₁ ∈ C := Fintype.mem_piFinset.mp hT k₁
    have e : ∀ S, ∏ i, g S i (T i) =
        (if T k₁ = S then 1 else 0) * ∏ i ∈ univ.erase k₁, (1 + sr2lvkpteF u S (T i)) := by
      intro S
      rw [← Finset.mul_prod_erase univ (fun i => g S i (T i)) (mem_univ k₁)]
      congr 1
      · simp [g]
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp [g, (Finset.ne_of_mem_erase hi)]
    simp only [e, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq C (T k₁)]
    simp [hk, sr2lvkpteRow]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
  have hS : ∀ S ∈ C, ∑ T ∈ Fintype.piFinset (fun _ : K => C), ∏ i, g S i (T i) ≤
      ((C.card : ℝ) * (1 + sr2lvkpteSec Mo Fo u)) ^ (Fintype.card K - 1) := by
    intro S hS
    rw [← Finset.prod_univ_sum (fun _ : K => C) (fun i x => g S i x)]
    rw [← Finset.mul_prod_erase univ (fun i => ∑ x ∈ C, g S i x) (mem_univ k₁)]
    have h1 : ∑ x ∈ C, g S k₁ x = 1 := by simp [g, hS]
    rw [h1, one_mul]
    have hcard : (univ.erase k₁).card = Fintype.card K - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ]
    rw [← hcard, ← Finset.prod_const]
    refine Finset.prod_le_prod (fun i _ => sum_nonneg fun x _ => ?_) fun i hi => ?_
    · simp only [g]; split_ifs <;> linarith [sr2lvkpte_F_nonneg u S x]
    · simp only [g, Finset.ne_of_mem_erase hi, ite_false, sum_add_distrib, sum_const, nsmul_eq_mul,
        mul_one]
      have := sr2lvkpte_row_le Mo Fo u hS
      change ∑ x ∈ C, sr2lvkpteF u S x ≤ _ at this
      linarith
  calc ∑ S ∈ C, ∑ T ∈ Fintype.piFinset (fun _ : K => C), ∏ i, g S i (T i)
      ≤ ∑ _S ∈ C, ((C.card : ℝ) * (1 + sr2lvkpteSec Mo Fo u)) ^ (Fintype.card K - 1) :=
        sum_le_sum hS
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_pow]
        have h0 : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨k₁⟩
        have : (C.card : ℝ) * (C.card : ℝ) ^ (Fintype.card K - 1) =
            (C.card : ℝ) ^ Fintype.card K := by
          rw [← pow_succ', Nat.sub_add_cancel h0]
        rw [← mul_assoc, this]

/-- `2^{Σ f} ≤ Π (1 + f)` for `f ∈ [0, 1]`. -/
theorem sr2lvkpte_rpow_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ 1) : (2 : ℝ) ^ (∑ i ∈ s, f i) ≤ ∏ i ∈ s, (1 + f i) := by
  rw [Real.rpow_sum_of_pos (by norm_num)]
  exact Finset.prod_le_prod (fun i _ => by positivity)
    fun i hi => sr2lvkpte_two_rpow_le (h0 i hi) (h1 i hi)

/-- **A good table with bounded rows** exists for any finite set of powers. -/
theorem sr2lvkpte_good_table_row {K : Type*} [Fintype K] [DecidableEq K] (Mo Fo : ℕ)
    (us : Finset ℚ) (hus : ∀ u ∈ us, 0 ≤ u) :
    ∃ T : K → Finset (Fin (Mo + Fo)), (∀ k, T k ∈ sr2lvmSubs Mo Fo) ∧
      (∀ u ∈ us, sr2lvkptTest T u ≤
        2 * (us.card : ℝ) * ((Fintype.card K : ℝ) ^ 2 * sr2lvkpteSec Mo Fo u + Fintype.card K + 1)) ∧
      ∀ u ∈ us, ∀ k₁ : K, ∑ k₂ : K, (2 : ℝ) ^ (-(u : ℝ) * ((T k₁ \ T k₂).card : ℝ)) ≤
        2 * (Fintype.card K : ℝ) * sr2lvkpteSec Mo Fo u +
          Real.logb 2 (2 * (us.card : ℝ) * Fintype.card K) + 2 := by
  classical
  set C := sr2lvmSubs Mo Fo
  set U := Fintype.piFinset (fun _ : K => C)
  set κ : ℝ := ((Fintype.card K : ℕ) : ℝ)
  have hU : U.Nonempty := by
    obtain ⟨x, hx⟩ := card_pos.mp (sr2lvmSubs_card_pos Mo Fo)
    exact ⟨fun _ => x, Fintype.mem_piFinset.mpr fun _ => hx⟩
  have hUc : (U.card : ℝ) = (C.card : ℝ) ^ Fintype.card K := by
    simp [U, Fintype.card_piFinset, prod_const, card_univ]
  have hUpos : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have hsec : ∀ u, 0 ≤ sr2lvkpteSec Mo Fo u := fun u => sr2lvkpte_sec_nonneg _ _ _
  set P : ℚ → ℝ := fun u => κ ^ 2 * sr2lvkpteSec Mo Fo u + κ + 1
  set R : ℚ → ℝ := fun u => (1 + sr2lvkpteSec Mo Fo u) ^ (Fintype.card K - 1)
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have hP : ∀ u, 0 < P u := fun u => by have := hsec u; simp only [P]; positivity
  have hR : ∀ u, 1 ≤ R u := fun u => one_le_pow₀ (by linarith [hsec u])
  set gK : ℝ := κ + 1
  set g : (K → Finset (Fin (Mo + Fo))) → ℝ := fun T => ∑ u ∈ us,
    (sr2lvkptTest T u / P u + (∑ k₁, sr2lvkpteRow T u k₁) / (gK * R u))
  obtain ⟨T, hT, hg⟩ := sr2lsf_exists_le_mean U hU g
  have hTm : ∀ k, T k ∈ C := Fintype.mem_piFinset.mp hT
  -- the mean of `g`
  have hmean : ∑ y ∈ U, g y ≤ U.card * (2 * us.card) := by
    simp only [g]
    rw [Finset.sum_comm]
    calc ∑ u ∈ us, ∑ y ∈ U, (sr2lvkptTest y u / P u + (∑ k₁, sr2lvkpteRow y u k₁) / (gK * R u))
        ≤ ∑ _u ∈ us, ((U.card : ℝ) + U.card) := by
          refine sum_le_sum fun u hu => ?_
          rw [sum_add_distrib, ← sum_div, ← sum_div]
          have h1 : ∑ y ∈ U, sr2lvkptTest y u ≤ U.card * P u := by
            have := sr2lvkpte_mean (K := K) Mo Fo u
            rw [← hUc] at this
            refine this.trans ?_
            simp only [P, κ]
            have := hUpos.le
            nlinarith
          have h2 : ∑ y ∈ U, ∑ k₁, sr2lvkpteRow y u k₁ ≤ U.card * (gK * R u) := by
            rw [Finset.sum_comm]
            calc ∑ k₁, ∑ y ∈ U, sr2lvkpteRow y u k₁ ≤ ∑ _k₁ : K, (U.card : ℝ) * R u := by
                  refine sum_le_sum fun k₁ _ => ?_
                  have := sr2lvkpte_row_mean (K := K) Mo Fo u k₁
                  rw [← hUc] at this; exact this
              _ = κ * (U.card * R u) := by rw [sum_const, card_univ, nsmul_eq_mul]
              _ ≤ U.card * (gK * R u) := by
                  have := hR u
                  simp only [gK]; nlinarith
          have hd1 : (∑ y ∈ U, sr2lvkptTest y u) / P u ≤ U.card :=
            (div_le_iff₀ (hP u)).2 h1
          have hd2 : (∑ y ∈ U, ∑ k₁, sr2lvkpteRow y u k₁) / (gK * R u) ≤ U.card :=
            (div_le_iff₀ (by have := hR u; simp only [gK]; positivity)).2 h2
          linarith
      _ = U.card * (2 * us.card) := by rw [sum_const, nsmul_eq_mul]; ring
  have hgT : g T ≤ 2 * us.card := by
    have := hg.trans hmean
    exact le_of_mul_le_mul_left this hUpos
  -- each summand of `g T` is nonnegative
  have hterm : ∀ u ∈ us, sr2lvkptTest T u / P u + (∑ k₁, sr2lvkpteRow T u k₁) / (gK * R u) ≤
      2 * us.card := by
    intro u hu
    refine le_trans ?_ hgT
    refine single_le_sum (f := fun u => sr2lvkptTest T u / P u +
      (∑ k₁, sr2lvkpteRow T u k₁) / (gK * R u)) (fun u' _ => ?_) hu
    have := hR u'
    have : 0 ≤ sr2lvkptTest T u' / P u' := div_nonneg (sr2lvkptTest_nonneg T u') (hP u').le
    have : 0 ≤ (∑ k₁, sr2lvkpteRow T u' k₁) / (gK * R u') :=
      div_nonneg (sum_nonneg fun k _ => sr2lvkpte_row_nonneg T u' k) (by simp only [gK]; positivity)
    linarith
  refine ⟨T, hTm, fun u hu => ?_, fun u hu k₁ => ?_⟩
  · have h := hterm u hu
    have hr : 0 ≤ (∑ k₁, sr2lvkpteRow T u k₁) / (gK * R u) :=
      div_nonneg (sum_nonneg fun k _ => sr2lvkpte_row_nonneg T u k)
        (by have := hR u; simp only [gK]; positivity)
    have h' : sr2lvkptTest T u / P u ≤ 2 * us.card := by linarith
    rw [div_le_iff₀ (hP u)] at h'
    simp only [P, κ] at h'; linarith
  · have h := hterm u hu
    have ht : 0 ≤ sr2lvkptTest T u / P u := div_nonneg (sr2lvkptTest_nonneg T u) (hP u).le
    have hRu := hR u
    have hgR : 0 < gK * R u := by simp only [gK]; positivity
    have hrow : sr2lvkpteRow T u k₁ ≤ 2 * us.card * (gK * R u) := by
      have h1 : (∑ k, sr2lvkpteRow T u k) / (gK * R u) ≤ 2 * us.card := by linarith
      rw [div_le_iff₀ hgR] at h1
      exact (single_le_sum (fun k _ => sr2lvkpte_row_nonneg T u k) (mem_univ k₁)).trans h1
    -- the row sum off the diagonal
    set s := ∑ k₂ ∈ univ.erase k₁, sr2lvkpteF u (T k₁) (T k₂)
    have hexp : (2 : ℝ) ^ s ≤ sr2lvkpteRow T u k₁ :=
      sr2lvkpte_rpow_sum_le _ _ (fun i _ => sr2lvkpte_F_nonneg u _ _)
        (fun i _ => sr2lvkpte_F_le_one u (hus u hu) _ _)
    have hus : (1 : ℝ) ≤ us.card := by exact_mod_cast card_pos.mpr ⟨u, hu⟩
    have hκ1 : (1 : ℝ) ≤ κ := by
      have : 1 ≤ Fintype.card K := Fintype.card_pos_iff.mpr ⟨k₁⟩
      simp only [κ]; exact_mod_cast this
    have hA : (0 : ℝ) < 2 * us.card * κ := by positivity
    have hbound : (2 : ℝ) ^ s ≤ (2 * us.card * κ) * (2 * R u) := by
      refine hexp.trans (hrow.trans ?_)
      have h1 := mul_nonneg (sub_nonneg.2 hκ1) (zero_le_one.trans hRu)
      have h2 : (0 : ℝ) ≤ 2 * us.card := by positivity
      have h3 : (κ + 1) * R u ≤ κ * (2 * R u) := by nlinarith
      calc 2 * (us.card : ℝ) * (gK * R u) = 2 * us.card * ((κ + 1) * R u) := rfl
        _ ≤ 2 * us.card * (κ * (2 * R u)) := mul_le_mul_of_nonneg_left h3 h2
        _ = _ := by ring
    have hs : s ≤ Real.logb 2 ((2 * us.card * κ) * (2 * R u)) :=
      (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).2 hbound
    have hR0 : (0 : ℝ) < R u := by linarith
    rw [Real.logb_mul hA.ne' (by positivity), Real.logb_mul (by norm_num) hR0.ne',
      Real.logb_self_eq_one (by norm_num)] at hs
    -- `log₂ R ≤ (κ − 1) · 2 sec`
    have hlogR : Real.logb 2 (R u) ≤ 2 * κ * sr2lvkpteSec Mo Fo u := by
      simp only [R]
      rw [Real.logb_pow]
      have hl : Real.logb 2 (1 + sr2lvkpteSec Mo Fo u) ≤ 2 * sr2lvkpteSec Mo Fo u := by
        have hs0 := hsec u
        rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + sr2lvkpteSec Mo Fo u by linarith)
        have := Real.log_two_gt_d9
        nlinarith
      have hk : ((Fintype.card K - 1 : ℕ) : ℝ) ≤ κ := by
        simp only [κ]; exact_mod_cast Nat.sub_le _ _
      have hl0 : 0 ≤ Real.logb 2 (1 + sr2lvkpteSec Mo Fo u) :=
        Real.logb_nonneg (by norm_num) (by linarith [hsec u])
      calc ((Fintype.card K - 1 : ℕ) : ℝ) * Real.logb 2 (1 + sr2lvkpteSec Mo Fo u)
          ≤ κ * (2 * sr2lvkpteSec Mo Fo u) := mul_le_mul hk hl hl0 hκ
        _ = _ := by ring
    -- add the diagonal term
    have hdiag : ∑ k₂ : K, (2 : ℝ) ^ (-(u : ℝ) * ((T k₁ \ T k₂).card : ℝ)) = 1 + s := by
      rw [← Finset.add_sum_erase univ _ (mem_univ k₁)]
      simp [s, sr2lvkpteF]
    rw [hdiag]
    simp only [κ] at hs hlogR ⊢
    linarith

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
# Shared-rows 2.8532298: the projected visible frame family (`ModSr2LayVisKindProjFam`)

Definitions only (prefix `sr2lvkp`). The family `sr2lvkpFam S L W : ℚ → Sr2lcFamMap` of the
projected visible route (`sr2lvkp_data`), on the menu `sr2lvkpMenu L W`: the dense templates
`sr2lvkdTy` (already the sparse factors for projected words) at the **projected base**
`sr2lvkpMB L W = sr2lvkdM L W · Dp · 2^p`, `p` least with `sr2lvkpBig` (copies long enough for the
per-copy W12 overhead; the dense base can be as small as `1`). It is the dense family
`sr2lvkdFam` (ModSr2LayVisKindFam) with three changes:

1. **Table-derived omitted sets.** A block `j` is *projected* when its template is a sparse
   factor (`sr2lvkpIsP`). Its omitted section is cut into cells (ModSr2LayVisKindProjFrame), one
   per copy `(s, j, c)`, `s < t`, `c < ks j`, of `LA + LB` slots (`A = ACU`, `B = CU` of one copy).
   In a cell the forbidden set is the constant table entry `tab j (chunk) (string)`
   (`sr2lvkpTab`, a good table of `sr2lvkpte_good_table_row` for the block's powers).
   The cell numbers (`sr2lvkpCellsOf`): `δ = log₂ kE + 2` ordinal bits, `ac = min LA (⌊M a/c⌋ − δ)`
   string bits, `fc = LB + ac` sources (`mc = LA − ac` targets), `yc = min ⌊M y/c⌋
   (LABU − fc − δ)` chunk bits, `kE = (LA + LB + LABU)/4 + 16`.
   Dense blocks keep the dense sections (`sr2lvkdGeoOf` with projected omitted widths zeroed).
2. **Per-(tag, cell) string digits.** The tag word has `Bt = NF + NOd + t · Σ_j ks j · ac j`
   bits: the dense digits, then one `ac`-bit string per projected cell.
3. **The sparse frame**: `sr2lakfFrame` of `Sr2lvkpfDat.pts` with the W12 records
   `sr2lvkpfLoc` (ModSr2LayVisKindProjFrame); the labelling is the dense `sr2lvlLab` of the full
   geometry `par`, so every tuple fact transfers (`Sr2lvkpxSame`, ModSr2LayVisKindProjXfer).

Copies: a projected block's copy covers `c = A − X` units (its axes are divided by `c`), so
`n_j = ⌈λ_j c_j Lr / M⌉` there and `⌈λ_j Lr / M⌉` for dense blocks.

**Estimator** (rational, ModSr2LayVisKindProjEst): `pe = sr2lvkpePeC nT Bt 1 A wt T` with
`T α l₁ l₂ X₁ X₂ = Π_j Π_{cells c} 2^{−⌊u_{jα} σ_c⌋}` (`sr2lvkpTq`, dyadic per-cell factors
`sr2lvkpCF` over the dense section cells and the projected table cells), and the
integer pair weight `sr2lvkpWq` (as `sr2lvkdWq`, for the full geometry).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Block types -/

/-- Block `j` is projected: its template is a sparse factor. -/
def sr2lvkpIsPF : IncFactor → Bool
  | .sparse _ _ => true
  | .dense _ _ _ _ => false

/-- Group `g` is a projected block. -/
noncomputable def sr2lvkpIsP (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g : ℕ) : Bool :=
  if h : g < L.nb then sr2lvkpIsPF (sr2lvkdTy L W ⟨g, h⟩) else false

/-- The template of group `g` (a dense dummy outside `nb`). -/
noncomputable def sr2lvkpTyN (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g : ℕ) : IncFactor :=
  if h : g < L.nb then sr2lvkdTy L W ⟨g, h⟩ else .dense 1 1 1 1

/-- The projection rates `(y, extra)` of group `g` (`0` if unprojected or outside `nb`). -/
noncomputable def sr2lvkpProjYA (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g : ℕ) : ℚ × ℚ :=
  if h : g < L.nb then
    match (W ⟨g, h⟩).proj with
    | some b => (b.y, b.extra)
    | none => (0, 0)
  else (0, 0)

/-- Column count `c = A − X` of group `g` (`1` outside `nb`). -/
noncomputable def sr2lvkpCq (L : Sr2LaySpec) (g : ℕ) : ℚ :=
  if h : g < L.nb then (L.blk ⟨g, h⟩).s.A - (L.blk ⟨g, h⟩).s.X else 1

/-- `⌊M x / c⌋` for group `g` at base `M`, `c = A − X` of its state. -/
noncomputable def sr2lvkpBitsAt (L : Sr2LaySpec) (M g : ℕ) (x : ℚ) : ℕ :=
  if g < L.nb then ⌊(M : ℚ) * (x / sr2lvkpCq L g)⌋₊ else 0

/-- Per-copy bits `(LA, LB, LABU)` of group `g` at base `M`: the exponents of `ACU`, `CU`,
`ABU`. -/
noncomputable def sr2lvkpLABAt (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (M g : ℕ) :
    ℕ × ℕ × ℕ :=
  (Nat.log 2 ((sr2lvkpTyN L W g).dims1 M).ACU,
    Nat.log 2 ((sr2lvkpTyN L W g).dims1 M).CU,
    Nat.log 2 ((sr2lvkpTyN L W g).dims1 M).ABU)

/-- Balancing parameter at base `M`. -/
noncomputable def sr2lvkpKEAt (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (M g : ℕ) : ℕ :=
  ((sr2lvkpLABAt L W M g).1 + (sr2lvkpLABAt L W M g).2.1 + (sr2lvkpLABAt L W M g).2.2) / 4 + 16

/-- Ordinal bits at base `M`. -/
noncomputable def sr2lvkpDeltaAt (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (M g : ℕ) : ℕ :=
  Nat.log 2 (sr2lvkpKEAt L W M g) + 2

/-- **Large base**: at base `M` every projected block's copy is long enough that the per-copy
W12 overhead (ordinal bits `δ`, the `|us|` factor of the cell moment) fits into the string bits
and into the menu margin `σ ≤ y + a − χ` (`Sr2VisCoreOK.menu`), and the per-cell losses of the
projected moment (`(1 + u) δ + O(1)` bits) fit into `M σ/(16c)` (`64 δ + 384`, main-approved 2026-12-22, raised from `16 δ + 64`). -/
def sr2lvkpBig (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (M : ℕ) : Prop :=
  ∀ g < L.nb, sr2lvkpIsP L W g = true →
    sr2lvkpDeltaAt L W M g ≤ sr2lvkpBitsAt L M g (sr2lvkpProjYA L W g).2 ∧
    (64 * sr2lvkpDeltaAt L W M g + 2 * Nat.log 2 (L.na 0 + 1) + 384 : ℚ) ≤
      (M : ℚ) * (sr2LSlack / sr2lvkpCq L g)

/-- The weaker form `4δ + 2 log₂(na+1) + 64 ≤ Mσ/c` of the large-base margin (the form used by
the frame, cost and crossing proofs; `sr2lvkpBig` asks for `64δ + 384`, main-approved 2026-12-22 for
the per-cell losses of the projected `pe_final`). -/
theorem sr2lvkp_big_four {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {M : ℕ}
    (hBig : sr2lvkpBig L W M) (g : ℕ) (h : g < L.nb) (hP : sr2lvkpIsP L W g = true) :
    (4 * sr2lvkpDeltaAt L W M g + 2 * Nat.log 2 (L.na 0 + 1) + 64 : ℚ) ≤
      (M : ℚ) * (sr2LSlack / sr2lvkpCq L g) := by
  have h2 := (hBig g h hP).2
  have : (0 : ℚ) ≤ sr2lvkpDeltaAt L W M g := Nat.cast_nonneg _
  linarith

/-- The sparse-axis denominators: `den(y_j/c_j) · den((w_j − G_j + k_j − y_j)/c_j)` over all
blocks (`y = 0` for unprojected words). A multiple makes the chunk bits `M y/c` and the middle
bits `M (w − G + k − y)/c` of every projected copy exact (main-approved fix, 2026-12-22: the
floor losses are `Θ(n/M)` bits, which the `nη` slack of `hMP` cannot absorb). -/
noncomputable def sr2lvkpDp (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ :=
  ∏ j : Fin L.nb, ((sr2lvkpProjYA L W j.val).1 / sr2lvkpCq L j.val).den *
    (((L.blk j).w - (L.blk j).s.G + (W j).k - (sr2lvkpProjYA L W j.val).1) /
      sr2lvkpCq L j.val).den

/-- The base before doubling: the dense base times the sparse-axis denominators. -/
noncomputable def sr2lvkpM0 (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ :=
  sr2lvkdM L W * sr2lvkpDp L W

/-- The doubling exponent of the projected base: the least `p` with `sr2lvkpBig` at
`sr2lvkpM0 · 2^p` (`0` if there is none). -/
noncomputable def sr2lvkpP (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ := by
  classical
  exact if h : ∃ p, sr2lvkpBig L W (sr2lvkpM0 L W * 2 ^ p) then Nat.find h else 0

/-- **The projected base** `M = sr2lvkdM · Dp · 2^p` (a multiple of the dense base and of the
sparse-axis denominators, so the dense axes and the projected chunk/middle axes stay
integral). -/
noncomputable def sr2lvkpMB (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ :=
  sr2lvkpM0 L W * 2 ^ sr2lvkpP L W

/-- **The menu of the projected route**: the dense templates at the projected base. -/
noncomputable def sr2lvkpMenu (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) :
    List (List IncFactor × ℕ) :=
  sr2itMenu (sr2lvkdTy L W) (sr2lvkdB L W) (sr2lvkpMB L W)

/-- `⌊M x / c⌋` for group `g` at the projected base. -/
noncomputable def sr2lvkpBits (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g : ℕ) (x : ℚ) : ℕ :=
  sr2lvkpBitsAt L (sr2lvkpMB L W) g x

/-! ## 2. Cell numbers and tables -/

/-- Per-copy bits `(LA, LB, LABU)` of group `g`: the exponents of `ACU`, `CU`, `ABU`. -/
noncomputable def sr2lvkpLAB (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g : ℕ) : ℕ × ℕ × ℕ :=
  sr2lvkpLABAt L W (sr2lvkpMB L W) g

/-- Balancing parameter. -/
noncomputable def sr2lvkpKE (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g : ℕ) : ℕ :=
  sr2lvkpKEAt L W (sr2lvkpMB L W) g

/-- Ordinal bits `δ = log₂ kE + 2` (`2 kE < 2^δ`). -/
noncomputable def sr2lvkpDelta (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g : ℕ) : ℕ :=
  sr2lvkpDeltaAt L W (sr2lvkpMB L W) g

/-- String bits per cell. -/
noncomputable def sr2lvkpAc (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g : ℕ) : ℕ :=
  min (sr2lvkpLAB L W g).1 (sr2lvkpBits L W g (sr2lvkpProjYA L W g).2 - sr2lvkpDelta L W g)

/-- Source slots per cell. -/
noncomputable def sr2lvkpFc (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g : ℕ) : ℕ :=
  (sr2lvkpLAB L W g).2.1 + sr2lvkpAc L W g

/-- Chunk bits per cell: `⌊M y/c⌋` (the second argument is at least that once `ac ≤ ⌊M a/c⌋ − δ`;
it keeps `yc + fc + δ ≤ LABU` structural). -/
noncomputable def sr2lvkpYc (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g : ℕ) : ℕ :=
  min (sr2lvkpBits L W g (sr2lvkpProjYA L W g).1)
    ((sr2lvkpLAB L W g).2.2 - sr2lvkpFc L W g - sr2lvkpDelta L W g)

/-- The powers of block `g`'s alternatives. -/
noncomputable def sr2lvkpUs (L : Sr2LaySpec) (g : ℕ) : Finset ℚ :=
  if h : g < L.nb then (range (L.na 0)).image fun α => (L.alt ⟨g, h⟩ 0 α).u else ∅

/-- The nonnegative powers of block `g`'s alternatives (all of them under the core guards). -/
noncomputable def sr2lvkpUsP (L : Sr2LaySpec) (g : ℕ) : Finset ℚ :=
  (sr2lvkpUs L g).filter fun u => 0 ≤ u

/-- **The constant table of group `g`** on keys `(chunk, string)`: a good table
(`sr2lvkpte_good_table_row`: bounded pair test and bounded rows against the **exact** section
mean `sr2lvkpteSec`, main-approved 2026-12-22) of `fc`-subsets of the `LA − ac + fc` cell slots,
at the nonnegative powers of the block. -/
noncomputable def sr2lvkpTabF (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g : ℕ) :
    Fin (2 ^ sr2lvkpYc L W g) × Fin (2 ^ sr2lvkpAc L W g) →
      Finset (Fin (((sr2lvkpLAB L W g).1 - sr2lvkpAc L W g) + sr2lvkpFc L W g)) := by
  classical
  exact Classical.choose (sr2lvkpte_good_table_row (K := Fin (2 ^ sr2lvkpYc L W g) ×
    Fin (2 ^ sr2lvkpAc L W g)) ((sr2lvkpLAB L W g).1 - sr2lvkpAc L W g) (sr2lvkpFc L W g)
    (sr2lvkpUsP L g) fun _ hu => (mem_filter.1 hu).2)

/-- The table on natural keys (chunk and string reduced mod their ranges), as slot sets. -/
noncomputable def sr2lvkpTab (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g ch st : ℕ) :
    Finset ℕ :=
  (sr2lvkpTabF L W g (⟨ch % 2 ^ sr2lvkpYc L W g, Nat.mod_lt _ (by positivity)⟩,
    ⟨st % 2 ^ sr2lvkpAc L W g, Nat.mod_lt _ (by positivity)⟩)).map Fin.valEmbedding

/-! ## 3. One instance: copies, cells, geometry -/

/-- Copy weights `λ_j c_j` (projected) or `λ_j` (dense). -/
noncomputable def sr2lvkpLam (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (N : ℕ) (es : List ℕ)
    (j : Fin L.nb) : ℚ :=
  L.lam (sr2lvkdXs N es) j *
    (if sr2lvkpIsP L W j.val then (L.blk j).s.A - (L.blk j).s.X else 1)

/-- Real copies per block. -/
noncomputable def sr2lvkpNs (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : Fin L.nb → ℕ :=
  sr2lnkNs (fun j => ((sr2lvkpLam L W N es j : ℚ) : ℝ)) (sr2lvkdLr L η N) (sr2lvkpMB L W)

/-- The repetitions `t`. -/
noncomputable def sr2lvkpT (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : ℕ :=
  sr2itRep (sr2lvkdK L W) (∑ j, sr2lvkpNs L W η N es j)

/-- The copies per mixed block. -/
noncomputable def sr2lvkpKs (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : Fin L.nb → ℕ :=
  fun j => sr2itCopies (sr2lvkpT L W η N es) (sr2lvkpNs L W η N es j)

/-- Copies of group `g` (`0` outside `nb`). -/
noncomputable def sr2lvkpKk (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (g : ℕ) : ℕ :=
  if h : g < L.nb then sr2lvkpKs L W η N es ⟨g, h⟩ else 0

/-- **The menu entry** of an instance. -/
noncomputable def sr2lvkpEnt (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : List IncFactor × ℕ :=
  (sr2itFactors (sr2lvkdTy L W) (sr2lvkpKs L W η N es), sr2lvkpMB L W)

/-- Width of one repetition of projected cells for per-cell widths `x`, and the offset of
`(g, c)` inside a repetition. -/
noncomputable def sr2lvkpRepW (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (x : ℕ → ℕ) : ℕ :=
  ∑ g ∈ range L.nb, if sr2lvkpIsP L W g then sr2lvkpKk L W η N es g * x g else 0

noncomputable def sr2lvkpOff (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (x : ℕ → ℕ) (s g c : ℕ) : ℕ :=
  s * sr2lvkpRepW L W η N es x +
    (∑ g' ∈ range g, if sr2lvkpIsP L W g' then sr2lvkpKk L W η N es g' * x g' else 0) + c * x g

/-- The dense part of the geometry: projected omitted widths zeroed. -/
noncomputable def sr2lvkpGd (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (N : ℕ) (es : List ℕ) :
    Sr2lvkdGeo L.nb :=
  { sr2lvkdGeoOf L W N es with
    mO := fun j => if sr2lvkpIsP L W j.val then 0 else (sr2lvkdGeoOf L W N es).mO j
    fO := fun j => if sr2lvkpIsP L W j.val then 0 else (sr2lvkdGeoOf L W N es).fO j }

/-- Total chunk bits. -/
noncomputable def sr2lvkpChunkBits (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : ℕ :=
  sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpYc L W)

/-- Low tag bits (the chunks take the top `ChunkBits` bits of the tag). -/
noncomputable def sr2lvkpNKr (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : ℕ :=
  (sr2lvkpGd L W N es).nK - sr2lvkpChunkBits L W η N es

/-- **The cell layout** of an instance. -/
noncomputable def sr2lvkpCellsOf (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : Sr2lvkpfCells where
  isP := sr2lvkpIsP L W
  LA g := (sr2lvkpLAB L W g).1
  LB g := (sr2lvkpLAB L W g).2.1
  fc := sr2lvkpFc L W
  yc := sr2lvkpYc L W
  ac := sr2lvkpAc L W
  kE := sr2lvkpKE L W
  oc := sr2lvkpOff L W η N es fun g => (sr2lvkpLAB L W g).1 + (sr2lvkpLAB L W g).2.1
  ro := fun s g c => (sr2lvkpGd L W N es).FO + sr2lvkpOff L W η N es (sr2lvkpFc L W) s g c
  ko := fun s g c => sr2lvkpNKr L W η N es + sr2lvkpOff L W η N es (sr2lvkpYc L W) s g c
  so := fun s g c => (sr2lvkpGd L W N es).Bt + sr2lvkpOff L W η N es (sr2lvkpAc L W) s g c
  tab := sr2lvkpTab L W

/-- Bits per tag word. -/
noncomputable def sr2lvkpBt (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : ℕ :=
  (sr2lvkpGd L W N es).Bt + sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpAc L W)

/-- **The full bit geometry** under the tag words `word`. -/
noncomputable def sr2lvkpPar (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (word : ℕ → ℕ) : Sr2lvgPar :=
  let Gd := sr2lvkpGd L W N es
  let C := sr2lvkpCellsOf L W η N es
  let t := sr2lvkpT L W η N es
  ⟨Gd.nK, Gd.NF, Gd.FF,
    Gd.NO + t * sr2lvkpRepW L W η N es (fun g => (sr2lvkpLAB L W g).1 + (sr2lvkpLAB L W g).2.1),
    Gd.FO + t * sr2lvkpRepW L W η N es (sr2lvkpFc L W),
    fun l => Gd.SF (word l),
    fun l => Gd.SO (word l) ∪ C.projSO t L.nb (sr2lvkpKk L W η N es) Gd.NO l (word l)⟩

/-- Crossing count of block `j` between (tag, word) pairs. -/
noncomputable def sr2lvkpSigJ (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (l₁ X₁ l₂ X₂ : ℕ) (j : Fin L.nb) : ℕ :=
  ((sr2lvkpGd L W N es).sigJ X₁ X₂ j) +
    if sr2lvkpIsP L W j.val then
      ∑ s ∈ range (sr2lvkpT L W η N es), ∑ c ∈ range (sr2lvkpKk L W η N es j.val),
        ((sr2lvkpCellsOf L W η N es).cellSet l₁ X₁ s j.val c \
          (sr2lvkpCellsOf L W η N es).cellSet l₂ X₂ s j.val c).card
    else 0

/-- The per-block crossing counts. -/
noncomputable def sr2lvkpSig (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (l₁ X₁ l₂ X₂ : ℕ) : List ℕ :=
  List.ofFn (sr2lvkpSigJ L W η N es l₁ X₁ l₂ X₂)

/-! ## 4. Estimator data -/

/-- **Dyadic cell factor** `2^{−⌊u σ_c⌋}` of one cell with crossing count `σ_c` (main-approved,
2026-12-22: `pe` must be exact with `poly(N)`-size words; `θ^σ` has superpolynomial
denominators). `≥ 2^{−u σ_c}` and `≤ 2 · 2^{−u σ_c}` for `u ≥ 0`. -/
noncomputable def sr2lvkpCF (u : ℚ) (σc : ℕ) : ℚ := (1 / 2 : ℚ) ^ ⌊u * σc⌋₊

/-- Crossing count of dense fixed-section cell `i` of block `j`. -/
def sr2lvkpSecFC {nb : ℕ} (G : Sr2lvkdGeo nb) (X₁ X₂ : ℕ) (j : Fin nb) (i : Fin (G.nc + 1)) :
    ℕ :=
  (sr2lvkdCell (G.mF j) (G.fF j) (G.nc + 1) (X₁ / 2 ^ G.offF j) i \
    sr2lvkdCell (G.mF j) (G.fF j) (G.nc + 1) (X₂ / 2 ^ G.offF j) i).card

/-- Crossing count of dense omitted-section cell `i` of block `j` (`0` for projected blocks,
whose dense omitted widths are zero in `sr2lvkpGd`). -/
def sr2lvkpSecOC {nb : ℕ} (G : Sr2lvkdGeo nb) (X₁ X₂ : ℕ) (j : Fin nb) (i : Fin (G.nc + 1)) :
    ℕ :=
  (sr2lvkdCell (G.mO j) (G.fO j) (G.nc + 1) (X₁ / 2 ^ (G.NF + G.offO j)) i \
    sr2lvkdCell (G.mO j) (G.fO j) (G.nc + 1) (X₂ / 2 ^ (G.NF + G.offO j)) i).card

/-- Crossing count of projected cell `(s, j, c)` between (tag, word) pairs. -/
noncomputable def sr2lvkpCellC (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (l₁ X₁ l₂ X₂ s g c : ℕ) : ℕ :=
  ((sr2lvkpCellsOf L W η N es).cellSet l₁ X₁ s g c \
    (sr2lvkpCellsOf L W η N es).cellSet l₂ X₂ s g c).card

/-- The local factor of block `j` at power `u`: the product of the dyadic cell factors over the
dense fixed cells, the dense omitted cells and (projected blocks) the table cells `(s, c)`. -/
noncomputable def sr2lvkpTqJ (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (u : ℚ) (l₁ l₂ X₁ X₂ : ℕ) (j : Fin L.nb) : ℚ :=
  (∏ i, sr2lvkpCF u (sr2lvkpSecFC (sr2lvkpGd L W N es) X₁ X₂ j i)) *
    (∏ i, sr2lvkpCF u (sr2lvkpSecOC (sr2lvkpGd L W N es) X₁ X₂ j i)) *
    if sr2lvkpIsP L W j.val then
      ∏ s ∈ range (sr2lvkpT L W η N es), ∏ c ∈ range (sr2lvkpKk L W η N es j.val),
        sr2lvkpCF u (sr2lvkpCellC L W η N es l₁ X₁ l₂ X₂ s j.val c)
    else 1

/-- **The local factor** (dyadic rational): `Π_j Π_{cells c of j} 2^{−⌊u_{jα} σ_c⌋}`. It is
`≥ 2^{−Σ_j u_{jα} σ_j}` and at most that times `2^{#cells}`. -/
noncomputable def sr2lvkpTq (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (α l₁ l₂ X₁ X₂ : ℕ) : ℚ :=
  ∏ j, sr2lvkpTqJ L W η N es (L.alt j 0 α).u l₁ l₂ X₁ X₂ j

/-- The integer pair weight (as `sr2lvkdWq`, for the full target widths `MF + MO`). -/
noncomputable def sr2lvkpWq (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (η : ℚ) (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (l₁ _l₂ : ℕ) : ℕ :=
  let g := sr2lvkpPar L W η N es fun _ => 0
  sr2lvkdPw N ((S.st (sr2lvkdXs N es)).R + (S.st (sr2lvkdXs N es)).B - L.k (sr2lvkdXs N es)) +
    2 ^ (g.MF + g.MO) * (numR / 2 ^ (g.MF + g.MO) + 1) *
      sr2lvkdPw N ((S.st (sr2lvkdXs N es)).B - L.k (sr2lvkdXs N es)) +
    sr2lvkdMass inst π g.nK l₁

/-- The slack multiplier of the projected route, `⌈(Σ_j |price_j| + 8)/σ⌉ + 16`: the tensor
length `Lr = n (1 + η/σ)` costs about `n η · price/σ` (as the dense `sr2lvkdKeta`). -/
noncomputable def sr2lvkpKη (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ :=
  ⌈(∑ j, |(sr2lvkdTy L W j).price| + 8) / (sr2LSlack : ℝ)⌉₊ + 16

/-! ## 5. The family -/

/-- The sparse-frame data under the tag words `word`. -/
noncomputable def sr2lvkpDat (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (word : ℕ → ℕ) : Sr2lvkpfDat where
  par := sr2lvkpPar L W η N es word
  NOd := (sr2lvkpGd L W N es).NO
  FOd := (sr2lvkpGd L W N es).FO
  nKr := sr2lvkpNKr L W η N es
  C := sr2lvkpCellsOf L W η N es
  t := sr2lvkpT L W η N es
  H := L.nb
  kk := sr2lvkpKk L W η N es

/-- Middle radix per copy: `2^{LABU}` (projected) or `1`. -/
noncomputable def sr2lvkpAbu (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g : ℕ) : ℕ :=
  if sr2lvkpIsP L W g then 2 ^ (sr2lvkpLAB L W g).2.2 else 1

/-- The tag words of the digits (`Bt` binary digits per tag, `sr2lveWordN`). -/
noncomputable def sr2lvkpWord (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) :
    ℕ → ℕ :=
  sr2lveWordN φ

/-- The sparse frame of the digits. -/
noncomputable def sr2lvkpFrameOf (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) :
    Sr2lcFrame numR numJ nP :=
  let d := sr2lvkpDat L W η N es (sr2lvkpWord L W η N es φ)
  sr2lakfFrame (sr2lvkpEnt L W η N es) (sr2lvkpT L W η N es)
    (sr2lvkpfLoc d.C d.kk (sr2lvkpAbu L W)) (d.pts numR numJ nP π) π

/-- The labelling of the digits (the dense labelling of the full geometry). -/
noncomputable def sr2lvkpLabOf (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v₀ : Fin numR) (j₀ : Fin numJ)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) :
    Sr2lvtLab numR numJ nP :=
  let word := sr2lvkpWord L W η N es φ
  sr2lvlLab (sr2lvkpPar L W η N es word)
    (fun l₁ l₂ => sr2lvkpSig L W η N es l₁ (word l₁) l₂ (word l₂)) π v₀ j₀

/-- **The projected visible family** on one instance. -/
noncomputable def sr2lvkpFamAt (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (η : ℚ) (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) : Sr2lcFam numR numJ w nP :=
  let nT := 2 ^ (sr2lvkpGd L W N es).nK
  let Bt := sr2lvkpBt L W η N es
  let wt : ℕ → ℕ → ℝ := fun l₁ l₂ => (sr2lvkpWq S L W η N es inst π l₁ l₂ : ℝ)
  let T : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun α l₁ l₂ X₁ X₂ =>
    (sr2lvkpTq L W η N es α l₁ l₂ X₁ X₂ : ℝ)
  let H := sr2lvkdHist S η N es
  { nd := nT * Bt
    rad := 2
    nPv := nP
    hPv := le_rfl
    frame := fun φ => sr2lvkpFrameOf L W η N es π φ
    tups := fun φ ξ => if h : 0 < numR ∧ 0 < numJ then
        sr2lvtTups inst π (sr2lvkpFrameOf L W η N es π φ) rd ξ
          (sr2lvkpLabOf L W η N es π ⟨0, h.1⟩ ⟨0, h.2⟩ φ)
      else []
    etup := fun φ x => if h : 0 < numR ∧ 0 < numJ then
        (sr2lvkpLabOf L W η N es π ⟨0, h.1⟩ ⟨0, h.2⟩ φ).etup x
      else 0
    pe := sr2lvkpePeC nT Bt 1 (range (L.na 0)) wt T
    peB := sr2lvkpePeC nT Bt 1 (range (L.na 0)) wt T []
    si := sr2lvkdSi η H.1 H.2.1 H.2.2
    tile := sr2lvkdTile η H.1 H.2.1 H.2.2 }

/-- **The projected visible family map** `sr2lvkpFam S L W : ℚ → Sr2lcFamMap`. -/
noncomputable def sr2lvkpFam (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) :
    ℚ → Sr2lcFamMap :=
  fun η N es _ _ _ _ _ inst π rd => sr2lvkpFamAt S L W η N es inst π rd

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
# Shared-rows 2.8532298: projected visible math, transfer layer (`ModSr2LayVisKindProjMath`)

Labelling facts depend only on the edge set, so they transfer between two frames with the same
keys and classes (`Sr2lvkpxSame`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nP : ℕ}

/-- **Labelling soundness transfers** between frames with the same keys. -/
theorem sr2lvkpm_lab_xfer (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    {F G : Sr2lcFrame numR numJ nP} (h : Sr2lvkpxSame F G) (lab : Sr2lvtLab numR numJ nP)
    (hlab : Sr2lvtLabOK inst π F lab) (hrp : Sr2lvtRpOK inst π F lab) :
    Sr2lvtLabOK inst π G lab ∧ Sr2lvtRpOK inst π G lab := by
  unfold Sr2lvtLabOK Sr2lvtRpOK at *
  rw [← sr2lvkpx_edges inst π h]
  exact ⟨hlab, hrp⟩

/-- Key classes transfer (`keycls`). -/
theorem sr2lvkpm_keycls_xfer {F G : Sr2lcFrame numR numJ nP} (h : Sr2lvkpxSame F G)
    (D : Fin numR × Fin nP) :
    (univ.filter fun P => G.bin P = G.bin D ∧ G.row P = G.row D).card =
      (univ.filter fun P => F.bin P = F.bin D ∧ F.row P = F.row D).card := by
  rw [sr2lvkpx_keycls h D]

/-- The class map of the sparse frame is the dense point class. -/
theorem sr2lvkpm_cls (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)
    (π : Fin numJ → Fin nP) (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (g : Sr2lvgPar) (ent : List IncFactor × ℕ) (t : ℕ) (P : Fin numR × Fin nP) :
    ((sr2lvgFrame g ent t (numR := numR) π).cls P).val =
      ((sr2lvkpFrameOf L W η N es (numR := numR) π φ).cls P).val := rfl

/-- **Same keys from a key equivalence**: if the sparse key relation agrees with the dense one,
the frames are `Sr2lvkpxSame` (classes agree by `sr2lvkpm_cls`). -/
theorem sr2lvkpm_same (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (π : Fin numJ → Fin nP)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (g : Sr2lvgPar) (ent : List IncFactor × ℕ) (t : ℕ)
    (hkey : ∀ P Q, ((sr2lvgFrame g ent t (numR := numR) π).bin P =
        (sr2lvgFrame g ent t π).bin Q ∧
        (sr2lvgFrame g ent t (numR := numR) π).row P = (sr2lvgFrame g ent t π).row Q) ↔
      ((sr2lvkpFrameOf L W η N es (numR := numR) π φ).bin P =
        (sr2lvkpFrameOf L W η N es π φ).bin Q ∧
        (sr2lvkpFrameOf L W η N es (numR := numR) π φ).row P =
          (sr2lvkpFrameOf L W η N es π φ).row Q)) :
    Sr2lvkpxSame (sr2lvgFrame g ent t (numR := numR) π)
      (sr2lvkpFrameOf L W η N es (numR := numR) π φ) :=
  ⟨hkey, fun P => sr2lvkpm_cls L W η N es π φ g ent t P⟩

/-! ## Local records -/

/-- The trivial record (dense groups) is valid. -/
theorem sr2lvkpm_triv_valid : sr2lvkpfTriv.Valid where
  pre_len := rfl
  inv_len := rfl
  pre_lt x hx := by
    have : x = 0 := by simp [sr2lvkpfTriv] at hx; omega
    subst this; simp [sr2lvkpfTriv, Sr2IncRec.preF]
  inv_pre x hx := by
    have : x = 0 := by simp [sr2lvkpfTriv] at hx; omega
    subst this; simp [sr2lvkpfTriv, Sr2IncRec.preF, Sr2IncRec.invF]
  pre_inv y hy := by
    have : y = 0 := by simp [sr2lvkpfTriv] at hy; omega
    subst this; simp [sr2lvkpfTriv, Sr2IncRec.preF, Sr2IncRec.invF]
  adj_len := rfl
  adj_lt key x hx := by
    simp only [sr2lvkpfTriv, Sr2IncRec.names] at hx ⊢
    rcases key with _ | key
    · simp at hx; omega
    · simp at hx
  ord key hk a ha := by
    have hs := Sr2IncRec.sufs_lt (R := sr2lvkpfTriv) key a (by simp [sr2lvkpfTriv])
    have hnd := Sr2IncRec.sufs_nodup (R := sr2lvkpfTriv) key a
    have hsub : (Sr2IncRec.sufs sr2lvkpfTriv key a).toFinset ⊆ {0} := by
      intro s h
      have := hs s (List.mem_toFinset.mp h)
      simp [sr2lvkpfTriv] at this
      simp [this]
    have := card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd] at this
    simpa [sr2lvkpfTriv] using this

/-- A dense group's record is the trivial record. -/
theorem sr2lvkpm_rec_dense (C : Sr2lvkpfCells) {g : ℕ} (hg : C.isP g = false) :
    sr2lvkpfRec C g = sr2lvkpfTriv := by
  simp [sr2lvkpfRec, hg]

/-- A dense group's local name and key are `0`. -/
theorem sr2lvkpm_yN_dense (d : Sr2lvkpfDat) {g : ℕ} (hg : d.C.isP g = false) (v a s c : ℕ) :
    d.yN v a s g c = 0 ∧ d.keyN a s g c = 0 := by
  simp [Sr2lvkpfDat.yN, Sr2lvkpfDat.keyN, hg]

/-- A projected key splits into its chunk and its cell sources. -/
theorem sr2lvkpm_key_split (d : Sr2lvkpfDat) {g : ℕ} (hg : d.C.isP g = true) (a s c : ℕ) :
    d.keyN a s g c / 2 ^ d.C.fc g = d.C.chunk (d.par.tag a) s g c ∧
      d.keyN a s g c % 2 ^ d.C.fc g =
        a / 2 ^ (d.par.nK + d.par.FF + d.C.ro s g c) % 2 ^ d.C.fc g := by
  have hlt : a / 2 ^ (d.par.nK + d.par.FF + d.C.ro s g c) % 2 ^ d.C.fc g < 2 ^ d.C.fc g :=
    Nat.mod_lt _ (by positivity)
  simp only [Sr2lvkpfDat.keyN, hg, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- Projected keys are below `nKey = 2^{yc + fc}`. -/
theorem sr2lvkpm_key_lt (d : Sr2lvkpfDat) {g : ℕ} (hg : d.C.isP g = true) (a s c : ℕ) :
    d.keyN a s g c < sr2lvkpfNKey d.C g := by
  have h1 : d.C.chunk (d.par.tag a) s g c < 2 ^ d.C.yc g := Nat.mod_lt _ (by positivity)
  have h2 : a / 2 ^ (d.par.nK + d.par.FF + d.C.ro s g c) % 2 ^ d.C.fc g < 2 ^ d.C.fc g :=
    Nat.mod_lt _ (by positivity)
  simp only [Sr2lvkpfDat.keyN, hg, ↓reduceIte, sr2lvkpfNKey]
  calc _ < d.C.chunk (d.par.tag a) s g c * 2 ^ d.C.fc g + 2 ^ d.C.fc g := by omega
    _ = (d.C.chunk (d.par.tag a) s g c + 1) * 2 ^ d.C.fc g := by ring
    _ ≤ 2 ^ d.C.yc g * 2 ^ d.C.fc g := Nat.mul_le_mul_right _ h1
    _ = 2 ^ (d.C.yc g + d.C.fc g) := (pow_add _ _ _).symm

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
# Shared-rows 2.8532298: the key equivalence of the projected frame (`ModSr2LayVisKindProjKey`)

Step 1 of `sr2lvkp_math` (prefix `sr2lvkpk`). The sparse affine frame `sr2lakfFrame` of the point
data `Sr2lvkpfDat.pts` has the same key relation as the dense frame `sr2lvgFrame par ent t π`:

* generic (`sr2lvkpk_affine_key`): in any affine frame with valid local tables, equal (bin, row)
  means equal outer bin, row prefix and local names at every `(s, g, c)` (the W12 prefix map
  `preF` is a bijection on `< A·B`);
* dense (`sr2lvkpk_dense_key`): equal (bin, row) means equal dense bin, unused targets and
  omitted word on `[0, NO)`;
* projected (`sr2lvkpk_key`): when the cells lie in `[NOd, NO)` and tile it, the two agree.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Codes -/

theorem sr2lvkpk_code_iff {bs : List ℕ} {t pre pre' : ℕ} {dig dig' : ℕ → ℕ → ℕ}
    (hpos : 0 < bs.prod) (hd : Sr2lnkfDigOK bs t dig) (hd' : Sr2lnkfDigOK bs t dig') :
    sr2lnkfEnc bs t pre dig = sr2lnkfEnc bs t pre' dig' ↔
      pre = pre' ∧ ∀ s < t, ∀ g < bs.length, dig s g = dig' s g := by
  refine ⟨sr2lnkf_enc_inj hpos hd hd', fun ⟨hp, hg⟩ => ?_⟩
  unfold sr2lnkfEnc sr2lnkfLow
  rw [hp, sr2itEncD_congr fun s hs => sr2itEncS_congr bs (hg s hs)]

theorem sr2lvkpk_encD_iff {A k n : ℕ} (hA : 0 < A) {f f' : ℕ → ℕ}
    (hf : ∀ c < k, f c < A) (hf' : ∀ c < k, f' c < A) (hn : n = A ^ k) :
    sr2itEncD A f k % n = sr2itEncD A f' k % n ↔ ∀ c < k, f c = f' c := by
  subst hn
  rw [Nat.mod_eq_of_lt (sr2itEncD_lt hf), Nat.mod_eq_of_lt (sr2itEncD_lt hf')]
  refine ⟨fun h c hc => ?_, fun h => sr2itEncD_congr h⟩
  rw [← sr2itEncD_digit hA hf c hc, ← sr2itEncD_digit hA hf' c hc, h]

theorem sr2lvkpk_local_iff {R : Sr2IncRec} (hV : R.Valid) (hB : 0 < R.B) {y y' : ℕ}
    (hy : y < R.A * R.B) (hy' : y' < R.A * R.B) :
    (R.preF y / R.B % R.A = R.preF y' / R.B % R.A ∧ R.preF y % R.B = R.preF y' % R.B) ↔
      y = y' := by
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => h ▸ ⟨rfl, rfl⟩⟩
  have l1 : R.preF y / R.B < R.A := (Nat.div_lt_iff_lt_mul hB).2 (hV.pre_lt y hy)
  have l2 : R.preF y' / R.B < R.A := (Nat.div_lt_iff_lt_mul hB).2 (hV.pre_lt y' hy')
  rw [Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2] at h1
  have : R.preF y = R.preF y' := by
    rw [← Nat.div_add_mod (R.preF y) R.B, ← Nat.div_add_mod (R.preF y') R.B, h1, h2]
  rw [← hV.inv_pre y hy, ← hV.inv_pre y' hy', this]

theorem sr2lvkpk_split {n x y x' y' : ℕ} (hx : x < n) (hx' : x' < n) :
    x + n * y = x' + n * y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    have hn : 0 < n := by omega
    have h1 := congrArg (· % n) h
    have h2 := congrArg (· / n) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at h1
    simp only [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hx',
      zero_add] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem sr2lvkpk_enc_iff {n : ℕ} {f g : ℕ → Bool} :
    sr2lvgEnc n f = sr2lvgEnc n g ↔ ∀ i < n, f i = g i := by
  refine ⟨fun h i hi => sr2lvg_enc_eq h hi, fun h => ?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [sr2lvg_enc_testBit, sr2lvg_enc_testBit]
  by_cases hi : i < n
  · simp [hi, h i hi]
  · simp [hi]

/-! ## 2. Generic affine key -/

section Affine

variable {ent : List IncFactor × ℕ} {t : ℕ} {loc : Sr2lakLoc} {numR numJ nP : ℕ}
  (D : Sr2lakPts numR numJ nP) (π : Fin numJ → Fin nP)

/-- Group digits agree iff the local names agree at every copy. -/
theorem sr2lvkpk_group_iff (hloc : Sr2lakLocOK ent loc) {g : ℕ}
    (hg : g < (sr2lnkfUs ent).length) (P Q : Fin numR × Fin nP) (s : ℕ)
    (hy : ∀ c < loc.kk g, D.y P s g c < (loc.R g).A * (loc.R g).B ∧
      D.y Q s g c < (loc.R g).A * (loc.R g).B) :
    (sr2lakfAcu loc D ent P s g = sr2lakfAcu loc D ent Q s g ∧
      sr2lakfCu loc D ent P s g = sr2lakfCu loc D ent Q s g) ↔
      ∀ c < loc.kk g, D.y P s g c = D.y Q s g c := by
  obtain ⟨hV, hA, hB, -, -, -, hAg, -, hCg⟩ := hloc g hg
  have hacu : ∀ (P : Fin numR × Fin nP) c, c < loc.kk g →
      sr2lakfAcuC loc D P s g c < (loc.R g).A := fun _ _ _ => Nat.mod_lt _ hA
  have hcu : ∀ (P : Fin numR × Fin nP) c, c < loc.kk g →
      sr2lakfCuC loc D P s g c < (loc.R g).B := fun _ _ _ => Nat.mod_lt _ hB
  unfold sr2lakfAcu sr2lakfCu
  rw [sr2lvkpk_encD_iff hA (hacu P) (hacu Q) hAg, sr2lvkpk_encD_iff hB (hcu P) (hcu Q) hCg]
  constructor
  · rintro ⟨h1, h2⟩ c hc
    exact (sr2lvkpk_local_iff hV hB (hy c hc).1 (hy c hc).2).1 ⟨h1 c hc, h2 c hc⟩
  · intro h
    exact ⟨fun c hc => by unfold sr2lakfAcuC; rw [h c hc],
      fun c hc => by unfold sr2lakfCuC; rw [h c hc]⟩

/-- **Key relation of an affine frame**: equal outer bin, row prefix and local names. -/
theorem sr2lvkpk_affine_key (hloc : Sr2lakLocOK ent loc)
    (hy : ∀ P s g c, s < t → g < (sr2lnkfUs ent).length → c < loc.kk g →
      D.y P s g c < (loc.R g).A * (loc.R g).B)
    (P Q : Fin numR × Fin nP) :
    ((sr2lakfFrame ent t loc D π).bin P = (sr2lakfFrame ent t loc D π).bin Q ∧
      (sr2lakfFrame ent t loc D π).row P = (sr2lakfFrame ent t loc D π).row Q) ↔
    (D.outer P = D.outer Q ∧ D.rpre P = D.rpre Q ∧
      ∀ s < t, ∀ g < (sr2lnkfUs ent).length, ∀ c < loc.kk g, D.y P s g c = D.y Q s g c) := by
  obtain ⟨hAp, -, hCp⟩ := sr2lnkf_prods ent
  obtain ⟨-, -, -, pA, -, pC⟩ := sr2lnkf_mixDims_pos ent.2 ent.1
  set Ad := sr2lakfAddr ent t loc D π with hAd
  have eb : (sr2lakfFrame ent t loc D π).bin P = (sr2lakfFrame ent t loc D π).bin Q ↔
      Ad.binN P = Ad.binN Q := Fin.ext_iff
  have er : (sr2lakfFrame ent t loc D π).row P = (sr2lakfFrame ent t loc D π).row Q ↔
      Ad.rowN P = Ad.rowN Q := Fin.ext_iff
  rw [eb, er]
  unfold Sr2lnkfAddr.binN Sr2lnkfAddr.rowN
  rw [sr2lvkpk_code_iff (hAp ▸ pA) (Ad.acu_ok P) (Ad.acu_ok Q),
    sr2lvkpk_code_iff (hCp ▸ pC) (Ad.cu_ok P) (Ad.cu_ok Q), sr2lnkf_lenA, sr2lnkf_lenC]
  have hgrp : ∀ s < t, ∀ g < (sr2lnkfUs ent).length,
      (Ad.acu P s g = Ad.acu Q s g ∧ Ad.cu P s g = Ad.cu Q s g) ↔
        ∀ c < loc.kk g, D.y P s g c = D.y Q s g c := fun s hs g hg =>
    sr2lvkpk_group_iff D hloc hg P Q s fun c hc => ⟨hy P s g c hs hg hc, hy Q s g c hs hg hc⟩
  constructor
  · rintro ⟨⟨ho, ha⟩, ⟨hr, hc⟩⟩
    exact ⟨ho, hr, fun s hs g hg => (hgrp s hs g hg).1 ⟨ha s hs g hg, hc s hs g hg⟩⟩
  · rintro ⟨ho, hr, h⟩
    exact ⟨⟨ho, fun s hs g hg => ((hgrp s hs g hg).2 (h s hs g hg)).1⟩,
      ⟨hr, fun s hs g hg => ((hgrp s hs g hg).2 (h s hs g hg)).2⟩⟩

end Affine

/-! ## 3. Dense key -/

/-- **Key relation of the dense frame.** -/
theorem sr2lvkpk_dense_key (g : Sr2lvgPar) (ent : List IncFactor × ℕ) (t : ℕ)
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (P Q : Fin numR × Fin nP) :
    ((sr2lvgFrame g ent t (numR := numR) π).bin P = (sr2lvgFrame g ent t π).bin Q ∧
      (sr2lvgFrame g ent t (numR := numR) π).row P = (sr2lvgFrame g ent t π).row Q) ↔
    (g.binN P.1.val P.2.val = g.binN Q.1.val Q.2.val ∧ g.unT P.1.val = g.unT Q.1.val ∧
      ∀ i < g.NO, g.ow (g.tag P.2.val) P.1.val P.2.val i =
        g.ow (g.tag Q.2.val) Q.1.val Q.2.val i) := by
  have eb : (sr2lvgFrame g ent t (numR := numR) π).bin P = (sr2lvgFrame g ent t π).bin Q ↔
      g.binN P.1.val P.2.val = g.binN Q.1.val Q.2.val := Fin.ext_iff
  have er : (sr2lvgFrame g ent t (numR := numR) π).row P = (sr2lvgFrame g ent t π).row Q ↔
      g.rowN P.1.val P.2.val = g.rowN Q.1.val Q.2.val := Fin.ext_iff
  rw [eb, er]
  unfold Sr2lvgPar.rowN
  rw [sr2lvkpk_split (sr2lvg_enc_lt _ _) (sr2lvg_enc_lt _ _), sr2lvkpk_enc_iff]
  tauto

/-! ## 4. The projected point data -/

namespace Sr2lvkpfDat

variable (d : Sr2lvkpfDat)

theorem outerN_iff (nP v a v' a' : ℕ) (ha : a < nP) (ha' : a' < nP) :
    d.outerN nP v a = d.outerN nP v' a' ↔ d.par.binN v a = d.par.binN v' a' ∧
      d.par.unT v = d.par.unT v' :=
  sr2lvkpk_split (d.par.binN_lt v ha) (d.par.binN_lt v' ha')

theorem yN_iff {v a v' a' s g c : ℕ} (hP : d.C.isP g = true) :
    d.yN v a s g c = d.yN v' a' s g c ↔ ∀ i < d.C.Lc g,
      d.par.ow (d.par.tag a) v a (d.NOd + d.C.oc s g c + i) =
        d.par.ow (d.par.tag a') v' a' (d.NOd + d.C.oc s g c + i) := by
  simp only [yN, hP, ↓reduceIte]
  exact sr2lvkpk_enc_iff

theorem yN_lt (v a s g c : ℕ) : d.yN v a s g c < 2 ^ d.C.Lc g := by
  unfold yN
  split_ifs
  · exact sr2lvg_enc_lt _ _
  · positivity

end Sr2lvkpfDat

/-- **The key equivalence** of the projected sparse frame and the dense frame, when the cells of
the projected groups lie in `[NOd, NO)` and tile it. -/
theorem sr2lvkpk_key (d : Sr2lvkpfDat) {ent : List IncFactor × ℕ} {t : ℕ} {loc : Sr2lakLoc}
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (hloc : Sr2lakLocOK ent loc)
    (hAB : ∀ g < (sr2lnkfUs ent).length, d.C.isP g = true →
      2 ^ d.C.Lc g ≤ (loc.R g).A * (loc.R g).B)
    (hNOd : d.NOd ≤ d.par.NO)
    (hcell : ∀ s < t, ∀ g < (sr2lnkfUs ent).length, d.C.isP g = true → ∀ c < loc.kk g,
      d.NOd + d.C.oc s g c + d.C.Lc g ≤ d.par.NO)
    (htile : ∀ i, d.NOd ≤ i → i < d.par.NO → ∃ s < t, ∃ g < (sr2lnkfUs ent).length,
      d.C.isP g = true ∧ ∃ c < loc.kk g, ∃ i' < d.C.Lc g, i = d.NOd + d.C.oc s g c + i')
    (P Q : Fin numR × Fin nP) :
    ((sr2lvgFrame d.par ent t (numR := numR) π).bin P = (sr2lvgFrame d.par ent t π).bin Q ∧
      (sr2lvgFrame d.par ent t (numR := numR) π).row P = (sr2lvgFrame d.par ent t π).row Q) ↔
    ((sr2lakfFrame ent t loc (d.pts numR numJ nP π) π).bin P =
        (sr2lakfFrame ent t loc (d.pts numR numJ nP π) π).bin Q ∧
      (sr2lakfFrame ent t loc (d.pts numR numJ nP π) π).row P =
        (sr2lakfFrame ent t loc (d.pts numR numJ nP π) π).row Q) := by
  have hy : ∀ (P : Fin numR × Fin nP) s g c, s < t → g < (sr2lnkfUs ent).length →
      c < loc.kk g → (d.pts numR numJ nP π).y P s g c < (loc.R g).A * (loc.R g).B := by
    intro P s g c _ hg _
    obtain ⟨-, hA, hB, -⟩ := hloc g hg
    show d.yN P.1.val P.2.val s g c < _
    cases hP : d.C.isP g
    · simp only [Sr2lvkpfDat.yN, hP]; exact Nat.mul_pos hA hB
    · exact lt_of_lt_of_le (d.yN_lt _ _ _ _ _) (hAB g hg hP)
  rw [sr2lvkpk_dense_key, sr2lvkpk_affine_key _ π hloc hy]
  show _ ↔ (d.outerN nP P.1.val P.2.val = d.outerN nP Q.1.val Q.2.val ∧
      d.rpreN P.1.val P.2.val = d.rpreN Q.1.val Q.2.val ∧
      ∀ s < t, ∀ g < (sr2lnkfUs ent).length, ∀ c < loc.kk g,
        d.yN P.1.val P.2.val s g c = d.yN Q.1.val Q.2.val s g c)
  rw [d.outerN_iff nP _ _ _ _ P.2.2 Q.2.2]
  unfold Sr2lvkpfDat.rpreN
  rw [sr2lvkpk_enc_iff]
  constructor
  · rintro ⟨hb, hu, hw⟩
    refine ⟨⟨hb, hu⟩, fun i hi => hw i (by omega), fun s hs g hg c hc => ?_⟩
    cases hP : d.C.isP g
    · simp [Sr2lvkpfDat.yN, hP]
    · rw [d.yN_iff hP]
      intro i hi
      exact hw _ (by have := hcell s hs g hg hP c hc; omega)
  · rintro ⟨⟨hb, hu⟩, hw, hy'⟩
    refine ⟨hb, hu, fun i hi => ?_⟩
    by_cases h0 : i < d.NOd
    · exact hw i h0
    · obtain ⟨s, hs, g, hg, hP, c, hc, i', hi', rfl⟩ := htile i (by omega) hi
      exact (d.yN_iff hP).1 (hy' s hs g hg c hc) i' hi'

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
# Shared-rows 2.8532298: dimensions of a projected visible factor (`ModSr2LayVisKindProjDims`)

Hence one copy of
its block factor at block size `M` has (`sr2lvkpd_dims1`)

* `BC = 2^M` (columns), `AC = 1` (no rows outside the `U` leg),
* `ACU = 2^⌊M (R − m + a)/c⌋` (the row **prefix**: omitted targets + menu string),
* `CU = 2^⌊M (o − a)/c⌋` (the row **suffix**),
* `ABU = 2^⌊M (o + y)/c⌋` (omitted sources + chunk; content `< capacity` for the ordinal),
* `AB = 2^⌊M (w − G + k − y)/c⌋` (slot + the rest of the tag).
-/

namespace APSPResearch.Modular.SharedRows

/-- The gate of a projected word's product. -/
theorem sr2lvkpd_gate (W : Sr2VisWord) (s : Sr2Lists) (w d : ℚ) {b : Sr2Projection}
    (hb : W.proj = some b) :
    (W.prod s w d).gate = some ⟨s.R - W.m + W.o, W.o + b.y, W.o - b.extra, b.fan⟩ := by
  simp [Sr2VisWord.prod, hb]

/-- The block factor of a sparse projected word. -/
theorem sr2lvkpd_factor (W : Sr2VisWord) (s : Sr2Lists) (w d : ℚ) (k : ℕ) {b : Sr2Projection}
    (hb : W.proj = some b) (hd : (W.prod s w d).isDense = false) :
    sr2lvcFactor W s w d k = .sparse ((W.prod s w d).axes
      ⟨s.R - W.m + W.o, W.o + b.y, W.o - b.extra, b.fan⟩) k := by
  unfold sr2lvcFactor
  rw [hd, sr2lvkpd_gate W s w d hb]

/-- **One copy of a sparse projected factor** at block size `M`. -/
theorem sr2lvkpd_dims1 (W : Sr2VisWord) (s : Sr2Lists) (w d : ℚ) (k M : ℕ) {b : Sr2Projection}
    (hb : W.proj = some b) (hd : (W.prod s w d).isDense = false) :
    (sr2lvcFactor W s w d k).dims1 M =
      ⟨2 ^ M, 2 ^ ⌊(M : ℚ) * ((w - s.G + W.k - b.y) / (s.A - s.X))⌋₊, 1,
        2 ^ ⌊(M : ℚ) * ((s.R - W.m + b.extra) / (s.A - s.X))⌋₊,
        2 ^ ⌊(M : ℚ) * ((W.o + b.y) / (s.A - s.X))⌋₊,
        2 ^ ⌊(M : ℚ) * ((W.o - b.extra) / (s.A - s.X))⌋₊⟩ := by
  rw [sr2lvkpd_factor W s w d k hb hd]
  simp only [IncFactor.dims1, ShareDims.ofAxes, Sr2ProductRec.axes, Sr2ProductRec.l,
    Sr2ProductRec.u, Sr2ProductRec.c, Sr2VisWord.prod]
  refine ShareDims.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _ |>.mpr ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · congr 2; ring
  · rw [Nat.floor_eq_zero.mpr]
    · rfl
    · refine lt_of_eq_of_lt ?_ one_pos
      ring
  · congr 2; ring
  · rfl
  · rfl

/-- The multiplicity of a block factor. -/
theorem sr2lvkpd_mult (W : Sr2VisWord) (s : Sr2Lists) (w d : ℚ) (k : ℕ) :
    (sr2lvcFactor W s w d k).mult = k := by
  unfold sr2lvcFactor; split <;> rfl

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
# Shared-rows 2.8532298: the local tables of the projected frame (`ModSr2LayVisKindProjLoc`)

Step 3 (first half) of `sr2lvkp_math` (prefix `sr2lvkpl`): `Sr2lakLocOK` for the projected entry
and the W12 records `sr2lvkpfRec`.

* `sr2lvkpl_names_card`: a key has at most `2^LA` names (union over `2^ac` strings of fibres of
  size `2^{LA + LB − fc}`).
* `sr2lvkpl_valid`: the balanced record is valid under `Sr2lvkpfBalHyp`.
* `sr2lvkpl_fc_le`: at the projected base (`sr2lvkpBig`), `fc + δ ≤ LABU`.
* `sr2lvkpl_locOK`: `Sr2lakLocOK (sr2lvkpEnt …) (sr2lvkpfLoc …)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Counting names -/

theorem sr2lvkpl_fiber_card {T : Finset ℕ} {n : ℕ} (hT : T ⊆ range n) (k : ℕ) :
    ((range (2 ^ n)).filter fun y => sr2lvkpfSrcOf T y = k).card ≤ 2 ^ (n - T.card) := by
  have hc : (range n \ T).card = n - T.card := by rw [card_sdiff_of_subset hT, card_range]
  calc _ ≤ (range (2 ^ (range n \ T).card)).card := by
        refine card_le_card_of_injOn (fun y => sr2lvgPack (range n \ T) fun i => y.testBit i)
          ?_ ?_
        · intro y _; exact mem_range.2 (sr2lvg_pack_lt _ _)
        · intro y hy y' hy' h
          simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hy hy'
          unfold sr2lvkpfSrcOf at hy hy'
          have hT' := hy.2.trans hy'.2.symm
          apply Nat.eq_of_testBit_eq
          intro i
          by_cases hiT : i ∈ T
          · exact sr2lvg_pack_eq hT' hiT
          by_cases hin : i < n
          · exact sr2lvg_pack_eq h (mem_sdiff.2 ⟨mem_range.2 hin, hiT⟩)
          · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy.1
                (Nat.pow_le_pow_right two_pos (by omega))),
              Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy'.1
                (Nat.pow_le_pow_right two_pos (by omega)))]
    _ = 2 ^ (n - T.card) := by rw [card_range, hc]

/-- **Names of a key**: at most `2^LA`. -/
theorem sr2lvkpl_names_card (C : Sr2lvkpfCells) (g key : ℕ)
    (htab : ∀ s, C.tab g (key / 2 ^ C.fc g) s ⊆ range (C.LA g + C.LB g) ∧
      (C.tab g (key / 2 ^ C.fc g) s).card = C.fc g)
    (hac : C.ac g ≤ C.LA g) (hfc : C.fc g = C.LB g + C.ac g) :
    (sr2lvkpfNames C g key).card ≤ 2 ^ C.LA g := by
  classical
  have hsub : (sr2lvkpfNames C g key).map Fin.valEmbedding ⊆
      (range (2 ^ C.ac g)).biUnion fun s => (range (2 ^ (C.LA g + C.LB g))).filter fun y =>
        sr2lvkpfSrcOf (C.tab g (key / 2 ^ C.fc g) s) y = key % 2 ^ C.fc g := by
    intro x hx
    simp only [mem_map, sr2lvkpfNames, mem_filter, mem_univ, true_and,
      Fin.valEmbedding_apply] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    unfold sr2lvkpfIsName at hy
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at hy
    obtain ⟨s, hs, he⟩ := hy
    simp only [mem_biUnion, mem_range, mem_filter]
    exact ⟨s, hs, by rw [pow_add]; exact y.isLt, he⟩
  calc (sr2lvkpfNames C g key).card = ((sr2lvkpfNames C g key).map Fin.valEmbedding).card :=
        (card_map _).symm
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ _s ∈ range (2 ^ C.ac g), 2 ^ (C.LA g + C.LB g - C.fc g) := by
        refine card_biUnion_le.trans (sum_le_sum fun s _ => ?_)
        have := sr2lvkpl_fiber_card (htab s).1 (key % 2 ^ C.fc g)
        rwa [(htab s).2] at this
    _ = 2 ^ C.LA g := by
        rw [sum_const, card_range, smul_eq_mul, ← pow_add]; congr 1; omega

/-! ## 2. The records -/

theorem sr2lvkpl_rec_P (C : Sr2lvkpfCells) {g : ℕ} (hP : C.isP g = true) :
    (sr2lvkpfRec C g).A = 2 ^ C.LA g ∧ (sr2lvkpfRec C g).B = 2 ^ C.LB g ∧
      (sr2lvkpfRec C g).E = 2 * C.kE g ∧ (sr2lvkpfRec C g).nKey = sr2lvkpfNKey C g := by
  simp [sr2lvkpfRec, hP, sr2ifOfPerm]

theorem sr2lvkpl_adj (C : Sr2lvkpfCells) (g : ℕ) :
    Sr2IfAdjRep (fun key : Fin (sr2lvkpfNKey C g) => sr2lvkpfNames C g key.val)
      (sr2lvkpfAdj C g) := by
  refine ⟨by simp [sr2lvkpfAdj], fun key x => ?_⟩
  rw [List.getD_eq_getElem _ _ (by simp [sr2lvkpfAdj])]
  simp only [sr2lvkpfAdj, List.getElem_map, List.getElem_range, List.mem_filter, List.mem_range,
    sr2lvkpfNames, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hx, hn⟩; exact ⟨⟨x, hx⟩, hn, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y.isLt, hy⟩

/-- **The balanced record is valid.** -/
theorem sr2lvkpl_valid (C : Sr2lvkpfCells) {g : ℕ} (hP : C.isP g = true)
    (hB : Sr2lvkpfBalHyp C g) : (sr2lvkpfRec C g).Valid := by
  have hs := Classical.choose_spec (sr2if_balanced_exists (fun key : Fin (sr2lvkpfNKey C g) =>
    sr2lvkpfNames C g key.val) (by positivity) hB.1 hB.2.1 hB.2.2)
  have hσ : sr2lvkpfSigma C g = Classical.choose (sr2if_balanced_exists
      (fun key : Fin (sr2lvkpfNKey C g) => sr2lvkpfNames C g key.val) (by positivity) hB.1
        hB.2.1 hB.2.2) := by
    unfold sr2lvkpfSigma; rw [dif_pos hB]
  simp only [sr2lvkpfRec, hP, ↓reduceIte, hσ]
  exact (hs [] (sr2lvkpfAdj C g) (sr2lvkpl_adj C g)).1

/-! ## 3. Block numbers at a base -/

section Inst

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)

theorem sr2lvkpl_isP {g : ℕ} (h : g < L.nb) (hP : sr2lvkpIsP L W g = true) :
    ∃ b, (W ⟨g, h⟩).proj = some b ∧
      ((W ⟨g, h⟩).prod (L.blk ⟨g, h⟩).s (L.blk ⟨g, h⟩).w (L.blk ⟨g, h⟩).d).isDense = false := by
  unfold sr2lvkpIsP at hP
  rw [dif_pos h] at hP
  unfold sr2lvkdTy sr2lvcFactor at hP
  split at hP
  · rename_i gg hd hg
    cases hb : (W ⟨g, h⟩).proj with
    | none => simp [Sr2VisWord.prod, hb] at hg
    | some b => exact ⟨b, rfl, hd⟩
  · simp [sr2lvkpIsPF] at hP

theorem sr2lvkpl_cq {g : ℕ} (h : g < L.nb) :
    sr2lvkpCq L g = (L.blk ⟨g, h⟩).s.A - (L.blk ⟨g, h⟩).s.X := by
  simp [sr2lvkpCq, h]

theorem sr2lvkpl_bits {g : ℕ} (h : g < L.nb) (M : ℕ) (x : ℚ) :
    sr2lvkpBitsAt L M g x = ⌊(M : ℚ) * (x / sr2lvkpCq L g)⌋₊ := by
  simp [sr2lvkpBitsAt, h]

theorem sr2lvkpl_ya {g : ℕ} (h : g < L.nb) {b : Sr2Projection} (hb : (W ⟨g, h⟩).proj = some b) :
    sr2lvkpProjYA L W g = (b.y, b.extra) := by
  simp [sr2lvkpProjYA, h, hb]

theorem sr2lvkpl_lab {g : ℕ} (h : g < L.nb) {b : Sr2Projection}
    (hb : (W ⟨g, h⟩).proj = some b)
    (hd : ((W ⟨g, h⟩).prod (L.blk ⟨g, h⟩).s (L.blk ⟨g, h⟩).w (L.blk ⟨g, h⟩).d).isDense = false)
    (M : ℕ) :
    sr2lvkpLABAt L W M g =
      (⌊(M : ℚ) * (((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m + b.extra) / sr2lvkpCq L g)⌋₊,
        ⌊(M : ℚ) * (((W ⟨g, h⟩).o - b.extra) / sr2lvkpCq L g)⌋₊,
        ⌊(M : ℚ) * (((W ⟨g, h⟩).o + b.y) / sr2lvkpCq L g)⌋₊) := by
  have hT : sr2lvkpTyN L W g =
      sr2lvcFactor (W ⟨g, h⟩) (L.blk ⟨g, h⟩).s (L.blk ⟨g, h⟩).w (L.blk ⟨g, h⟩).d 1 := by
    simp [sr2lvkpTyN, h, sr2lvkdTy]
  simp only [sr2lvkpLABAt, hT, sr2lvkpd_dims1 _ _ _ _ 1 M hb hd,
    Nat.log_pow (by norm_num : 1 < 2), sr2lvkpl_cq L h]

/-- A dense group's copy has trivial `ACU`, `ABU`, `CU`. -/
theorem sr2lvkpl_dense_dims {g : ℕ} (hP : sr2lvkpIsP L W g = false) (M : ℕ) :
    ((sr2lvkpTyN L W g).dims1 M).ACU = 1 ∧ ((sr2lvkpTyN L W g).dims1 M).ABU = 1 ∧
      ((sr2lvkpTyN L W g).dims1 M).CU = 1 := by
  unfold sr2lvkpTyN
  unfold sr2lvkpIsP at hP
  split_ifs with h
  · rw [dif_pos h] at hP
    revert hP
    cases sr2lvkdTy L W ⟨g, h⟩ with
    | sparse a k => simp [sr2lvkpIsPF]
    | dense l w c k => intro _; simp [IncFactor.dims1]
  · simp [IncFactor.dims1]

theorem sr2lvkpl_floor_add {x y z : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : x + y ≤ z) :
    ⌊x⌋₊ + ⌊y⌋₊ ≤ ⌊z⌋₊ := by
  apply Nat.le_floor
  push_cast
  linarith [Nat.floor_le hx, Nat.floor_le hy]

/-- At a large base the column count is positive. -/
theorem sr2lvkpl_cq_pos {M : ℕ} (hBig : sr2lvkpBig L W M) {g : ℕ} (h : g < L.nb)
    (hP : sr2lvkpIsP L W g = true) : 0 < sr2lvkpCq L g := by
  by_contra hc
  rw [not_lt] at hc
  have h2 := sr2lvkp_big_four hBig g h hP
  have hσ : (0 : ℚ) ≤ sr2LSlack := by sr2_slack
  have : (M : ℚ) * (sr2LSlack / sr2lvkpCq L g) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (div_nonpos_of_nonneg_of_nonpos hσ hc)
  have h0 : (0 : ℚ) ≤ 4 * sr2lvkpDeltaAt L W M g + 2 * Nat.log 2 (L.na 0 + 1) := by positivity
  linarith

/-- **Room for key and ordinal**: `fc + δ ≤ LABU` and `ac ≤ LA`, at a large base. -/
theorem sr2lvkpl_fc_le (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) {g : ℕ} (h : g < L.nb)
    (hP : sr2lvkpIsP L W g = true) :
    sr2lvkpFc L W g + sr2lvkpDelta L W g ≤ (sr2lvkpLAB L W g).2.2 ∧
      sr2lvkpAc L W g ≤ (sr2lvkpLAB L W g).1 := by
  obtain ⟨b, hb, hd⟩ := sr2lvkpl_isP L W h hP
  have hc := sr2lvkpl_cq_pos L W hBig h hP
  obtain ⟨-, hy, he, hoe, -, -⟩ := (hW ⟨g, h⟩).menu b hb
  have hσ : (0 : ℚ) < sr2LSlack := by sr2_slack
  have hδ := (hBig g h hP).1
  have hLAB : sr2lvkpLAB L W g = _ := sr2lvkpl_lab L W h hb hd (sr2lvkpMB L W)
  have hbits : sr2lvkpBits L W g (sr2lvkpProjYA L W g).2 =
      ⌊(sr2lvkpMB L W : ℚ) * (b.extra / sr2lvkpCq L g)⌋₊ := by
    unfold sr2lvkpBits; rw [sr2lvkpl_ya L W h hb, sr2lvkpl_bits L h]
  rw [sr2lvkpl_ya L W h hb, sr2lvkpl_bits L h] at hδ
  dsimp only at hδ
  refine ⟨?_, min_le_left _ _⟩
  unfold sr2lvkpFc sr2lvkpAc
  rw [hbits, hLAB]
  simp only
  have hfl := sr2lvkpl_floor_add (x := (sr2lvkpMB L W : ℚ) * (((W ⟨g, h⟩).o - b.extra) /
      sr2lvkpCq L g)) (y := (sr2lvkpMB L W : ℚ) * (b.extra / sr2lvkpCq L g))
    (z := (sr2lvkpMB L W : ℚ) * (((W ⟨g, h⟩).o + b.y) / sr2lvkpCq L g))
    (by apply mul_nonneg (Nat.cast_nonneg _); apply div_nonneg <;> linarith)
    (by apply mul_nonneg (Nat.cast_nonneg _); apply div_nonneg <;> linarith)
    (by rw [← mul_add, ← add_div]; apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply div_le_div_of_nonneg_right _ hc.le; linarith)
  unfold sr2lvkpDelta
  have := min_le_right ⌊(sr2lvkpMB L W : ℚ) * (((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m + b.extra) /
    sr2lvkpCq L g)⌋₊ (⌊(sr2lvkpMB L W : ℚ) * (b.extra / sr2lvkpCq L g)⌋₊ -
      sr2lvkpDeltaAt L W (sr2lvkpMB L W) g)
  omega

end Inst

/-! ## 4. Tables and the projected entry -/

theorem sr2lvkpl_map_sub {n : ℕ} (T : Finset (Fin n)) : T.map Fin.valEmbedding ⊆ range n := by
  intro x hx
  simp only [mem_map, Fin.valEmbedding_apply] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact mem_range.2 y.isLt


/-- **Table entries** are `fc`-subsets of the `LA − ac + fc` cell slots. -/
theorem sr2lvkpl_tab_ok (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g ch st : ℕ) :
    sr2lvkpTab L W g ch st ⊆ range (((sr2lvkpLAB L W g).1 - sr2lvkpAc L W g) + sr2lvkpFc L W g) ∧
      (sr2lvkpTab L W g ch st).card = sr2lvkpFc L W g := by
  refine ⟨sr2lvkpl_map_sub _, ?_⟩
  unfold sr2lvkpTab
  rw [card_map]
  unfold sr2lvkpTabF
  have := (Classical.choose_spec (sr2lvkpte_good_table_row (K := Fin (2 ^ sr2lvkpYc L W g) ×
    Fin (2 ^ sr2lvkpAc L W g)) ((sr2lvkpLAB L W g).1 - sr2lvkpAc L W g) (sr2lvkpFc L W g)
    (sr2lvkpUsP L g) fun _ hu => (mem_filter.1 hu).2)).1
    (⟨ch % 2 ^ sr2lvkpYc L W g, Nat.mod_lt _ (by positivity)⟩,
      ⟨st % 2 ^ sr2lvkpAc L W g, Nat.mod_lt _ (by positivity)⟩)
  exact (mem_powersetCard.1 this).2

section Ent

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lvkpl_us_len : (sr2lnkfUs (sr2lvkpEnt L W η N es)).length = L.nb := by
  simp [sr2lnkfUs, incMixUs, sr2lvkpEnt, sr2itFactors]

theorem sr2lvkpl_us_get {g : ℕ} (h : g < L.nb) :
    (sr2lnkfA (sr2lvkpEnt L W η N es)).getD g 1 =
        ((sr2lvkpTyN L W g).dims1 (sr2lvkpMB L W)).ACU ^ sr2lvkpKk L W η N es g ∧
      (sr2lnkfB (sr2lvkpEnt L W η N es)).getD g 1 =
        ((sr2lvkpTyN L W g).dims1 (sr2lvkpMB L W)).ABU ^ sr2lvkpKk L W η N es g ∧
      (sr2lnkfC (sr2lvkpEnt L W η N es)).getD g 1 =
        ((sr2lvkpTyN L W g).dims1 (sr2lvkpMB L W)).CU ^ sr2lvkpKk L W η N es g := by
  have hm : (sr2lvkdTy L W ⟨g, h⟩).mult = 1 := sr2lvkpd_mult _ _ _ _ 1
  have hA := sr2lnkf_lenA (sr2lvkpEnt L W η N es)
  have hB := sr2lnkf_lenB (sr2lvkpEnt L W η N es)
  have hC := sr2lnkf_lenC (sr2lvkpEnt L W η N es)
  rw [sr2lvkpl_us_len] at hA hB hC
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
    List.getD_eq_getElem _ _ (by omega)]
  simp [sr2lnkfA, sr2lnkfB, sr2lnkfC, sr2lnkfUs, incMixUs, sr2lvkpEnt, sr2itFactors,
    sr2itScale_dims1, sr2itScale_mult, incDimsPow, sr2lvkpTyN, h, sr2lvkpKk, hm]

/-- A projected copy's dimensions are the powers `2^LA`, `2^LABU`, `2^LB`. -/
theorem sr2lvkpl_dims_P (M : ℕ) {g : ℕ} (h : g < L.nb) (hP : sr2lvkpIsP L W g = true) :
    ((sr2lvkpTyN L W g).dims1 M).ACU = 2 ^ (sr2lvkpLABAt L W M g).1 ∧
      ((sr2lvkpTyN L W g).dims1 M).ABU = 2 ^ (sr2lvkpLABAt L W M g).2.2 ∧
      ((sr2lvkpTyN L W g).dims1 M).CU = 2 ^ (sr2lvkpLABAt L W M g).2.1 := by
  obtain ⟨b, hb, hd⟩ := sr2lvkpl_isP L W h hP
  have hT : sr2lvkpTyN L W g =
      sr2lvcFactor (W ⟨g, h⟩) (L.blk ⟨g, h⟩).s (L.blk ⟨g, h⟩).w (L.blk ⟨g, h⟩).d 1 := by
    simp [sr2lvkpTyN, h, sr2lvkdTy]
  simp only [sr2lvkpLABAt, hT, sr2lvkpd_dims1 _ _ _ _ 1 M hb hd,
    Nat.log_pow (by norm_num : 1 < 2), and_self]

end Ent

/-- `2 kE < 2^δ`. -/
theorem sr2lvkpl_two_kE_lt (k : ℕ) : 2 * k < 2 ^ (Nat.log 2 k + 2) := by
  have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
  rw [show Nat.log 2 k + 2 = (Nat.log 2 k).succ + 1 from rfl, pow_succ]
  omega

/-- **The balancing hypotheses** of a projected group at the projected base. -/
theorem sr2lvkpl_balHyp (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) {g : ℕ} (h : g < L.nb)
    (hP : sr2lvkpIsP L W g = true) :
    Sr2lvkpfBalHyp (sr2lvkpCellsOf L W η N es) g ∧
      sr2lvkpfNKey (sr2lvkpCellsOf L W η N es) g * (2 * sr2lvkpKE L W g) ≤
        2 ^ (sr2lvkpLAB L W g).2.2 := by
  obtain ⟨hfc, hac⟩ := sr2lvkpl_fc_le L W hW hBig h hP
  have hyc : sr2lvkpYc L W g + sr2lvkpFc L W g + sr2lvkpDelta L W g ≤ (sr2lvkpLAB L W g).2.2 := by
    have := min_le_right (sr2lvkpBits L W g (sr2lvkpProjYA L W g).1)
      ((sr2lvkpLAB L W g).2.2 - sr2lvkpFc L W g - sr2lvkpDelta L W g)
    unfold sr2lvkpYc; omega
  have hk : sr2lvkpKE L W g = ((sr2lvkpLAB L W g).1 + (sr2lvkpLAB L W g).2.1 +
      (sr2lvkpLAB L W g).2.2) / 4 + 16 := rfl
  have hfc' : sr2lvkpFc L W g = (sr2lvkpLAB L W g).2.1 + sr2lvkpAc L W g := rfl
  refine ⟨⟨by show 16 ≤ sr2lvkpKE L W g; omega, fun key => ?_, ?_⟩, ?_⟩
  · refine sr2lvkpl_names_card _ g key.val (fun s => ?_) hac hfc'
    obtain ⟨h1, h2⟩ := sr2lvkpl_tab_ok L W g (key.val / 2 ^ sr2lvkpFc L W g) s
    refine ⟨fun x hx => ?_, h2⟩
    have := mem_range.1 (h1 hx)
    show x ∈ range ((sr2lvkpLAB L W g).1 + (sr2lvkpLAB L W g).2.1)
    exact mem_range.2 (by omega)
  · show 2 ^ (sr2lvkpYc L W g + sr2lvkpFc L W g) * 2 ^ (sr2lvkpLAB L W g).1 ≤
      2 ^ (2 * (2 * sr2lvkpKE L W g))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · show 2 ^ (sr2lvkpYc L W g + sr2lvkpFc L W g) * (2 * sr2lvkpKE L W g) ≤ _
    have h2 := sr2lvkpl_two_kE_lt (sr2lvkpKE L W g)
    calc _ ≤ 2 ^ (sr2lvkpYc L W g + sr2lvkpFc L W g) * 2 ^ sr2lvkpDelta L W g :=
          Nat.mul_le_mul_left _ h2.le
      _ = 2 ^ (sr2lvkpYc L W g + sr2lvkpFc L W g + sr2lvkpDelta L W g) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hyc

/-- **`Sr2lakLocOK` of the projected entry** at the projected base. -/
theorem sr2lvkpl_locOK (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) :
    Sr2lakLocOK (sr2lvkpEnt L W η N es)
      (sr2lvkpfLoc (sr2lvkpCellsOf L W η N es) (sr2lvkpKk L W η N es) (sr2lvkpAbu L W)) := by
  intro g hg
  rw [sr2lvkpl_us_len] at hg
  obtain ⟨eA, eB, eC⟩ := sr2lvkpl_us_get L W η N es hg
  rw [eA, eB, eC]
  cases hP : sr2lvkpIsP L W g
  · obtain ⟨dA, dB, dC⟩ := sr2lvkpl_dense_dims L W hP (sr2lvkpMB L W)
    have hR : (sr2lvkpfLoc (sr2lvkpCellsOf L W η N es) (sr2lvkpKk L W η N es)
        (sr2lvkpAbu L W)).R g = sr2lvkpfTriv := sr2lvkpm_rec_dense _ hP
    have hab : sr2lvkpAbu L W g = 1 := by simp [sr2lvkpAbu, hP]
    simp only [sr2lvkpfLoc] at hR hab ⊢
    rw [hR, hab, dA, dB, dC]
    exact ⟨sr2lvkpm_triv_valid, by simp [sr2lvkpfTriv], by simp [sr2lvkpfTriv], one_pos,
      by simp [sr2lvkpfTriv], by simp [sr2lvkpfTriv], by simp [sr2lvkpfTriv],
      by simp, by simp [sr2lvkpfTriv]⟩
  · obtain ⟨hBal, hKE⟩ := sr2lvkpl_balHyp L W η N es hW hBig hg hP
    obtain ⟨rA, rB, rE, rK⟩ := sr2lvkpl_rec_P (sr2lvkpCellsOf L W η N es) (g := g) hP
    obtain ⟨dA, dB, dC⟩ := sr2lvkpl_dims_P L W (sr2lvkpMB L W) hg hP
    have hab : sr2lvkpAbu L W g = 2 ^ (sr2lvkpLAB L W g).2.2 := by simp [sr2lvkpAbu, hP]
    simp only [sr2lvkpfLoc]
    rw [rA, rB, rE, rK, hab, dA, dB, dC]
    exact ⟨sr2lvkpl_valid _ hP hBal, by positivity, by positivity, by positivity,
      by have := hBal.1; omega, hKE, rfl, rfl, rfl⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage D1: the digit count is positive (`ModSr2Hub2PlanQCoreDEdNd`)

Prefix `sr2h2qdnd`. A layout with a block has at least one digit.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2h2qdnd_pos (lay : Sr2lakLay) (h : 1 ≤ lay.nB) : 0 < sr2lagND lay := by
  unfold sr2lagND sr2lagOFoff
  have hmem : 0 ∈ range lay.nB := mem_range.2 (by omega)
  have h1 : 2 ^ ((lay.ty 0).ap + (lay.ty 0).tp) * sr2lagOW lay 0 ≤
      ∑ i ∈ range lay.nB, 2 ^ ((lay.ty i).ap + (lay.ty i).tp) * sr2lagOW lay i :=
    single_le_sum (f := fun i => 2 ^ ((lay.ty i).ap + (lay.ty i).tp) * sr2lagOW lay i)
      (fun _ _ => Nat.zero_le _) hmem
  have h2 : 0 < 2 ^ ((lay.ty 0).ap + (lay.ty 0).tp) * sr2lagOW lay 0 :=
    Nat.mul_pos (Nat.two_pow_pos _) (by unfold sr2lagOW; omega)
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
# W16(a) affine kind, piece C: `J` reads only `T` digits (`ModSr2LayAffineKindRecipeJT`)

Prefix `sr2lakrj`. Per type, `nJ ≤ dX_k + sp` since `sp = nJ − dX` (truncated); summing over
blocks gives `JT ≤ dX + SP` for every layout of the recipe (no spec hypothesis needed).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable (L : Sr2LaySpec) (n : ℕ)

/-- Per type index: `nJ ≤ dX_k + sp`. -/
theorem sr2lakrj_nJ_le (k : ℕ) :
    (sr2lakTys L n k).nJ ≤ sr2lakDXk L n k + (sr2lakTys L n k).sp := by
  unfold sr2lakTys sr2lakDXk
  split_ifs with h
  · unfold sr2lakTy sr2lakTyR sr2lakTy0
    cases hr : (L.blk ⟨k, h⟩).lrec <;> simp [sr2lakTyA, sr2lakrTyNil, sr2lakrSp] <;> omega
  · simp [sr2lakrTyNil]

/-- **`JT ≤ dX + SP`** for every layout `sr2lakLay L n η N es`. -/
theorem sr2lakrj_JT_le (η : ℚ) (N : ℕ) (es : List ℕ) :
    (sr2lakLay L n η N es).JT ≤ (sr2lakLay L n η N es).dX + (sr2lakLay L n η N es).SP := by
  unfold Sr2lakLay.JT Sr2lakLay.SP Sr2lakLay.tot Sr2lakLay.off Sr2lakLay.ty
  show ∑ i ∈ range (sr2lakBlks L n η N es).length,
      (sr2lakTys L n ((sr2lakBlks L n η N es).getD i 0)).nJ ≤
    ∑ β ∈ range (sr2lakBlks L n η N es).length,
      sr2lakDXk L n ((sr2lakBlks L n η N es).getD β 0) +
    ∑ i ∈ range (sr2lakBlks L n η N es).length,
      (sr2lakTys L n ((sr2lakBlks L n η N es).getD i 0)).sp
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun β _ => sr2lakrj_nJ_le L n _


end APSPResearch.Modular.SharedRows

end
end

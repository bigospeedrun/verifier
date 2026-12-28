module

public import Submission.M11
public import Submission.M129
public import Submission.M130
public import Submission.M131
public import Submission.M133
public import Submission.M134
public import Submission.M135
public import Submission.M139
public import Submission.M143
public import Submission.M165
public import Submission.M166
public import Submission.M167
public import Submission.M168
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
# WP3a: the radix-product reads with the param block BELOW the scratch block (`ModSr2LayNestedKindRamTuAsWP3a`)

Prefix `sr2lnkrtTuAsWP3`. Agent WP3, 2026-12-24. Copy of `Sr2lnkrexrH`, `rR`, `nE`, `sr2lnkrtEdSg_pv` with the field
`kB : PB + D <= P` replaced by `kB : P + kOff + G <= PB` (the Tu param block lies below the scratch block `Scr`; the stage
hypothesis `hG` quantifies over `mu''` agreeing with `mu` only below `Scr`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- `Sr2lnkrexrH` with the `ks` cells BELOW the scratch block. -/
structure Sr2lnkrwp3H (Λ : Sr2lnkrexrL) (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ) (env : List ℕ) (P t Kc : ℕ)
    (ks : ℕ → ℕ) : Prop where
  lP : Λ.lP < env.length
  lt : Λ.lt < env.length
  lK : Λ.lK < env.length
  vP : env.getD Λ.lP 0 = P
  vt : env.getD Λ.lt 0 = t
  vK : env.getD Λ.lK 0 = Kc
  hks : ∀ g < Λ.G, ν (P + (Λ.kOff + g)) = ks g
  kS : P + Λ.kOff + Λ.G ≤ S
  kB : P + Λ.kOff + Λ.G ≤ PB
  Kc0 : 0 < Kc
  ksle : ∀ g < Λ.G, ks g ≤ Kc
  SW : (S : ℤ) ≤ W

variable {F : Sr2lnkrexrF} {Λ : Sr2lnkrexrL}

theorem Sr2lnkrwp3H.app {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {P t Kc : ℕ}
    {ks : ℕ → ℕ} (H : Sr2lnkrwp3H Λ W S PB D ν env P t Kc ks) (xs : List ℕ) :
    Sr2lnkrwp3H Λ W S PB D ν (env ++ xs) P t Kc ks where
  lP := by simp; have := H.lP; omega
  lt := by simp; have := H.lt; omega
  lK := by simp; have := H.lK; omega
  vP := by rw [sr2lnkrexm_getD_left _ H.lP, H.vP]
  vt := by rw [sr2lnkrexm_getD_left _ H.lt, H.vt]
  vK := by rw [sr2lnkrexm_getD_left _ H.lK, H.vK]
  hks := H.hks
  kS := H.kS
  kB := H.kB
  Kc0 := H.Kc0
  ksle := H.ksle
  SW := H.SW

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {P t Kc : ℕ} {ks : ℕ → ℕ}

set_option maxHeartbeats 4000000 in
/-- **A radix.** -/
theorem rR2 (H : Sr2lnkrwp3H Λ W S PB D ν env P t Kc ks) (hℓ : env.length = ℓ) {ie : Sr2lnkrexE}
    {i ti : ℕ} (hi : Sr2lnkrexG W S PB D ν ie env i ti) (hin : i < t * Λ.G * Kc * F.nk)
    {wm : ℕ} (hwl : ∀ x ∈ F.wl, x ≤ wm)
    (hW : ((sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrexrR F Λ ℓ ie) env ((F.bs Λ t Kc ks).getD i 1)
      (ti + sr2lnkrexrTR (t * Λ.G * Kc * F.nk) F.wl.length wm) := by
  subst hℓ
  set n := t * Λ.G * Kc * F.nk with hn
  have hWn : ∀ a : ℕ, a ≤ sr2lnkrexrB n Kc Λ.G F.nk F.wl.length wm → (a : ℤ) ≤ W :=
    fun a ha => le_trans (by exact_mod_cast ha) hW
  have hG : 0 < Λ.G := by
    rcases Nat.eq_zero_or_pos Λ.G with h | h
    · rw [hn, h] at hin; simp at hin
    · exact h
  have hnk : 0 < F.nk := by
    rcases Nat.eq_zero_or_pos F.nk with h | h
    · rw [hn, h] at hin; simp at hin
    · exact h
  have hKc := H.Kc0
  have hGn1 : F.nk ≤ Λ.G * F.nk := Nat.le_mul_of_pos_left _ hG
  have hGn2 : Λ.G ≤ Λ.G * F.nk := Nat.le_mul_of_pos_right _ hnk
  have hp1 : 1 ≤ 2 ^ wm := Nat.one_le_two_pow
  unfold sr2lnkrexrB at hWn
  set ℓ := env.length with hℓ
  -- level ℓ: i, ℓ+1: i/nk, ℓ+2: g
  set e1 := env ++ [i] with he1
  set e2 := e1 ++ [i / F.nk] with he2
  set gg := i / F.nk / Kc % Λ.G with hgg
  set e3 := e2 ++ [gg] with he3
  have l1 : e1.length = ℓ + 1 := by simp [he1, hℓ]
  have l2 : e2.length = ℓ + 2 := by simp [he2, l1]
  have l3 : e3.length = ℓ + 3 := by simp [he3, l2]
  have hi_n : i / F.nk ≤ n := (Nat.div_le_self _ _).trans hin.le
  have g0 : e3.getD ℓ 0 = i := by
    rw [he3, he2, he1, List.append_assoc, List.append_assoc, ← Nat.add_zero ℓ, hℓ,
      sr2lnkrexm_getD_app]; simp
  have g1 : e3.getD (ℓ + 1) 0 = i / F.nk := by
    rw [he3, he2, he1, List.append_assoc, List.append_assoc, hℓ, sr2lnkrexm_getD_app]; simp
  have g2 : e3.getD (ℓ + 2) 0 = gg := by
    rw [he3, he2, he1, List.append_assoc, List.append_assoc, hℓ, sr2lnkrexm_getD_app]; simp
  have H3 := H.app ([i] ++ [i / F.nk] ++ [gg])
  rw [← List.append_assoc, ← List.append_assoc, ← he1, ← he2, ← he3] at H3
  have H2 := H.app ([i] ++ [i / F.nk])
  rw [← List.append_assoc, ← he1, ← he2] at H2
  have H1 := H.app [i]
  rw [← he1] at H1
  -- step 2: i / nk
  have s2 : Sr2lnkrexG W S PB D ν (.div (.v ℓ) (.c F.nk)) e1 (i / F.nk)
      (15 + 10 + 25 + srDivNatSteps i F.nk) :=
    div (vat (by rw [l1]; omega) (sr2lnkrexr_getD_last _ _ _ hℓ)
      (hWn i (by omega))) (c (hWn _ (by omega))) hnk (hWn _ (by omega))
  -- step 3: g
  have vq : Sr2lnkrexG W S PB D ν (.v (ℓ + 1)) e2 (i / F.nk) 15 :=
    vat (by rw [l2]; omega) (sr2lnkrexr_getD_last _ _ _ l1.symm) (hWn _ (by omega))
  have vK2 : Sr2lnkrexG W S PB D ν (.v Λ.lK) e2 Kc 15 := vat H2.lK H2.vK (hWn _ (by omega))
  have hqK : i / F.nk / Kc ≤ n := (Nat.div_le_self _ _).trans hi_n
  have s3a := div vq vK2 hKc (hWn _ (by omega))
  have s3 := md (ℓ := ℓ + 2) l2 s3a (c (env := e2 ++ [i / F.nk / Kc]) (hWn Λ.G (by omega)))
    hG (hWn _ (by omega))
  -- step 4: the test
  have vq3 : Sr2lnkrexG W S PB D ν (.v (ℓ + 1)) e3 (i / F.nk) 15 :=
    vat (by rw [l3]; omega) g1 (hWn _ (by omega))
  have vK3 : Sr2lnkrexG W S PB D ν (.v Λ.lK) (e3 ++ [i / F.nk]) Kc 15 :=
    vat (H3.app _).lK (H3.app _).vK (hWn _ (by omega))
  have tc := md (ℓ := ℓ + 3) l3 vq3 vK3 hKc (hWn _ (by omega))
  have hg_lt : gg < Λ.G := Nat.mod_lt _ hG
  have hPS : P + Λ.kOff + Λ.G ≤ S := H.kS
  have hSW := H.SW
  have hWS : ∀ a : ℕ, a ≤ S → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hSW
  have vP3 : Sr2lnkrexG W S PB D ν (.v Λ.lP) e3 P 15 := vat H3.lP H3.vP (hWS P (by omega))
  have vg3 : Sr2lnkrexG W S PB D ν (.v (ℓ + 2)) e3 gg 15 :=
    vat (by rw [l3]; omega) g2 (hWn _ (by omega))
  have addr := add vP3 (add (c (hWS Λ.kOff (by omega))) vg3 (hWS _ (by omega))) (hWS _ (by omega))
  have ldk := ldv addr (by omega) (Or.inl (by have := H.kB; omega)) (H.hks gg hg_lt)
    (hWn _ (by have := H.ksle gg hg_lt; omega))
  have vi3 : Sr2lnkrexG W S PB D ν (.v ℓ) e3 i 15 := vat (by rw [l3]; omega) g0 (hWn i (by omega))
  have hq : i % F.nk < F.nk := Nat.mod_lt _ hnk
  have hgn : gg * F.nk + i % F.nk ≤ Λ.G * F.nk := by
    have : (gg + 1) * F.nk ≤ Λ.G * F.nk := Nat.mul_le_mul_right _ hg_lt
    rw [add_mul] at this; omega
  have imd := md (ℓ := ℓ + 3) l3 vi3 (c (env := e3 ++ [i]) (hWn F.nk (by omega))) hnk
    (hWn _ (by omega))
  have idx := add (mul vg3 (c (hWn F.nk (by omega))) (hWn _ (by omega))) imd
    (hWn _ (by omega))
  have hwl' : ∀ y ∈ F.wl, (y : ℤ) ≤ W := fun y hy => hWn y (by have := hwl y hy; omega)
  have tb := tab idx hwl' (hWn _ (by omega))
  have hwle : F.wl.getD (gg * F.nk + i % F.nk) 0 ≤ wm := by
    rw [List.getD_eq_getElem?_getD]
    cases h : F.wl[gg * F.nk + i % F.nk]? with
    | none => simp
    | some y => simpa using hwl y (List.mem_of_getElem? h)
  have h2w : 2 ^ F.wl.getD (gg * F.nk + i % F.nk) 0 ≤ 2 ^ wm :=
    Nat.pow_le_pow_right (by norm_num) hwle
  have pw := pow2 tb (hWn _ (by omega))
  have tlt := Sr2lnkrexG.lt tc ldk (fun _ => pw) (fun _ => c (hWn 1 (by omega)))
  have hall := lett hi (lett s2 (lett s3 tlt))
  have hval : (F.bs Λ t Kc ks).getD i 1 =
      if i / F.nk % Kc < ks gg then 2 ^ F.wl.getD (gg * F.nk + i % F.nk) 0 else 1 := by
    unfold Sr2lnkrexrF.bs
    rw [sr2lnkl_bs_getD_pos _ hin]
    rfl
  rw [hval]
  refine hall.mono ?_
  have d1 := sr2lnkrexr_divs i F.nk
  have d2 := sr2lnkrexr_divs (i / F.nk) Kc
  have d3 := sr2lnkrexr_divs (i / F.nk / Kc) Λ.G
  have d4 := sr2lnkrexr_divs (i / F.nk) Kc
  have d5 := sr2lnkrexr_divs i F.nk
  have : 30 * F.wl.getD (gg * F.nk + i % F.nk) 0 ≤ 30 * wm := by omega
  unfold sr2lnkrexrTR
  simp only [max_def]
  split_ifs <;> omega

theorem nE2 {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrwp3H Λ W S PB D ν env P t Kc ks) (nk : ℕ)
    (hW : ((t * Λ.G * Kc * nk + t * Λ.G * Kc + t * Λ.G + t + Λ.G + Kc + nk : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (Λ.nE nk) env (t * Λ.G * Kc * nk) 110 := by
  have hWn : ∀ a : ℕ, a ≤ t * Λ.G * Kc * nk + t * Λ.G * Kc + t * Λ.G + t + Λ.G + Kc + nk →
      (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hW
  unfold Sr2lnkrexrL.nE
  exact (mul (mul (mul (vat H.lt H.vt (hWn t (by omega))) (c (hWn Λ.G (by omega)))
    (hWn _ (by omega))) (vat H.lK H.vK (hWn Kc (by omega))) (hWn _ (by omega)))
    (c (hWn nk (by omega))) (hWn _ (by omega))).mono (by omega)

set_option maxHeartbeats 2000000 in
/-- **The product of a radix list.** -/
theorem sr2lnkrwp3_pv {F : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {env : List ℕ} {P t Kc : ℕ}
    {ks : ℕ → ℕ} (H : Sr2lnkrwp3H Λ W S PB D ν env P t Kc ks) {ℓ wm : ℕ}
    (hℓ : env.length = ℓ) (hwl : ∀ x ∈ F.wl, x ≤ wm)
    (hW : ((sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm +
      t * Λ.G * Kc * F.nk + t * Λ.G * Kc + t * Λ.G + t + (F.bs Λ t Kc ks).prod : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgPV F Λ ℓ) env (F.bs Λ t Kc ks).prod
      (sr2lnkrtEdSgPVT (t * Λ.G * Kc * F.nk) F.wl.length wm) := by
  have hWn : ∀ a : ℕ, a ≤ sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm +
      t * Λ.G * Kc * F.nk + t * Λ.G * Kc +
      t * Λ.G + t + (F.bs Λ t Kc ks).prod → (a : ℤ) ≤ W :=
    fun a ha => le_trans (by exact_mod_cast ha) hW
  have hB : t * Λ.G * Kc * F.nk + Kc + Λ.G + F.nk + 8 ≤
      sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm := by
    unfold sr2lnkrexrB
    generalize 2 ^ wm = p
    omega
  have hlen := sr2lnkrexr_bs_len (F := F) (Λ := Λ) t Kc ks
  have gn := nE2 H F.nk (hWn _ (by omega))
  have hp := prod (fun j => (F.bs Λ t Kc ks).getD j 1) gn (by
      have := hWn (t * Λ.G * Kc * F.nk + 1) (by omega); push_cast at this; exact this)
    (fun j hj => by
      have hv : Sr2lnkrexG W S PB D ν (.v ℓ) (env ++ [j]) j 15 :=
        vat (by simp [hℓ]) (sr2lnkrexr_getD_last _ _ _ hℓ.symm) (hWn j (by omega))
      exact (rR2 (ℓ := ℓ + 1) (H.app [j]) (by simp [hℓ]) hv hj hwl (hWn _ (by omega))))
    (fun j hj => hWn _ (by
      have h1 := sr2lnkrexr_partial_le (F := F) (Λ := Λ) t Kc ks 0 0 (Nat.zero_le _)
      have : ∏ i ∈ range j, (F.bs Λ t Kc ks).getD i 1 ≤ (F.bs Λ t Kc ks).prod := by
        have h2 := sr2lnkrexr_partial_le (F := F) (Λ := Λ) t Kc ks 0 (j - 1)
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0; simp only [range_zero, prod_empty]
          exact List.prod_pos fun a ha => by
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
            have := sr2lnkrexr_bs_pos (F := F) (Λ := Λ) t Kc ks k
            rwa [List.getD_eq_getElem _ _ hk] at this
        · rw [sr2lnkrexr_prod_eq (F.bs Λ t Kc ks)]
          exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_subset_range.2 (by omega))
            fun k _ _ => sr2lnkrexr_bs_pos t Kc ks _
      omega))
  rw [← hlen, ← sr2lnkrexr_prod_eq] at hp
  refine hp.mono ?_
  unfold sr2lnkrtEdSgPVT
  have : (t * Λ.G * Kc * F.nk) * (15 + sr2lnkrexrTR (t * Λ.G * Kc * F.nk) F.wl.length wm + 50) ≤
      (t * Λ.G * Kc * F.nk) * (sr2lnkrexrTR (t * Λ.G * Kc * F.nk) F.wl.length wm + 100) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [hlen]; omega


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
# W16(a) affine kind RAM, wEdges: generic expression macros (`ModSr2LayAffineKindRamEdEx`)

Prefix `sr2lake6`. Macros of the expression language (ModSr2LayNestedKindRamPeEx) with rules of
the calculus `Sr2lnkrexG`, at an environment of length `ℓ`:
* `sr2lake6DdE ℓ tab pR pD d`: the code `Σ_{i<d} (f i + 17 − g i) % 17 · 17^i` of the difference
  of two digit rows `f = TAB[pR·d + ·]`, `g = TAB[pD·d + ·]` (**`sr2lake6_ddE`**);
* `sr2lake6XE a wt`: the flag `[WT ≤ ν a]` (**`sr2lake6_xE`**);
* `sr2lake6RkE ℓ rel code wt`: the rank `#{k' < k : X k'}` (**`sr2lake6_rkE`**);
* `sr2lake6ZE ℓ rel code wt rb vv`: the crossing values
  `Σ_{k<WT} [X k ∧ RB[vv·WT + k] = 1] · 2^{rank k}` (**`sr2lake6_zE`**).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- A read below the block. -/
theorem sr2lake6_rd {env : List ℕ} {a : Sr2lnkrexE} {x ta y : ℕ}
    (ha : Sr2lnkrexG W S PB D ν a env x ta) (hx : x < PB) (hPS : PB ≤ S) (hy : ν x = y)
    (hW : (y : ℤ) ≤ W) : Sr2lnkrexG W S PB D ν (.ld a) env y (ta + 15) :=
  ldv ha (by omega) (Or.inl hx) hy hW

/-- A variable of a prefix of the environment. -/
theorem sr2lake6_vp {env : List ℕ} (xs : List ℕ) {k y : ℕ} (hk : k < env.length)
    (hy : env.getD k 0 = y) (hW : (y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.v k) (env ++ xs) y 15 :=
  vat (by simp; omega) (by rw [sr2lnkrexm_getD_left _ hk, hy]) hW

/-- The last variable. -/
theorem sr2lake6_vl (env : List ℕ) {y : ℕ} (hW : (y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.v env.length) (env ++ [y]) y 15 :=
  vat (by simp) (by rw [← Nat.add_zero env.length, sr2lnkrexm_getD_app]; rfl) hW

end Sr2lnkrexG

/-! ## 1. Codes of digit differences -/

/-- One digit of a difference: `(x + 17 − y) % 17` for digits `x, y < 17` (at levels `ℓ+1, ℓ+2`). -/
def sr2lake6D1E (ℓ : ℕ) : Sr2lnkrexE :=
  lt (v (ℓ + 1)) (v (ℓ + 2)) (sub (add (v (ℓ + 1)) (c 17)) (v (ℓ + 2))) (sub (v (ℓ + 1)) (v (ℓ + 2)))

/-- **The code of a digit difference** (env length `ℓ`; the loop index at `ℓ`). -/
def sr2lake6DdE (ℓ tab pR pD d : ℕ) : Sr2lnkrexE :=
  red .sum (v d) (c 0)
    (lett (ld (add (v tab) (add (mul (v pR) (v d)) (v ℓ))))
      (lett (ld (add (v tab) (add (mul (v pD) (v d)) (v ℓ))))
        (mul (sr2lake6D1E ℓ) (red .prod (v ℓ) (c 1) (c 17)))))

/-- The time bound of `sr2lake6DdE`. -/
def sr2lake6DdT (d : ℕ) : ℕ := d * (60 * d + 700) + 100

theorem sr2lake6_digsum_lt (f : ℕ → ℕ) : ∀ n, ∑ i ∈ range n, f i % 17 * 17 ^ i < 17 ^ n
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ, pow_succ]
    have h1 := sr2lake6_digsum_lt f n
    have h2 : f n % 17 * 17 ^ n ≤ 16 * 17 ^ n := Nat.mul_le_mul_right _ (by omega)
    omega

theorem sr2lake6_d1 {x y : ℕ} (hx : x < 17) (hy : y < 17) :
    (if x < y then x + 17 - y else x - y) = (x + 17 - y) % 17 := by
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]
  · rw [show x + 17 - y = (x - y) + 17 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 1000000 in
theorem sr2lake6_d1E {env : List ℕ} {ℓ i x y : ℕ} (hℓ : env.length = ℓ) (hx : x < 17)
    (hy : y < 17) (hW : (40 : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lake6D1E ℓ) (env ++ [i, x, y]) ((x + 17 - y) % 17) 150 := by
  subst hℓ
  have e : ∀ k : ℕ, (env ++ [i, x, y]).getD (env.length + k) 0 = [i, x, y].getD k 0 :=
    fun k => sr2lnkrexm_getD_app _ _ k
  have vx : Sr2lnkrexG W S PB D ν (.v (env.length + 1)) (env ++ [i, x, y]) x 15 :=
    vat (by simp) (by rw [e]; rfl) (by push_cast; omega)
  have vy : Sr2lnkrexG W S PB D ν (.v (env.length + 2)) (env ++ [i, x, y]) y 15 :=
    vat (by simp) (by rw [e]; rfl) (by push_cast; omega)
  have h := lt vx vy
    (p := Sr2lnkrexE.sub (Sr2lnkrexE.add (Sr2lnkrexE.v (env.length + 1)) (Sr2lnkrexE.c 17))
      (Sr2lnkrexE.v (env.length + 2)))
    (q := Sr2lnkrexE.sub (Sr2lnkrexE.v (env.length + 1)) (Sr2lnkrexE.v (env.length + 2)))
    (fun _ => sub (add vx (c (by omega)) (by push_cast; omega)) vy) (fun _ => sub vx vy)
  rw [sr2lake6_d1 hx hy] at h
  exact h.mono (by omega)

set_option maxHeartbeats 2000000 in
/-- **The digit-difference code.** -/
theorem sr2lake6_ddE {env : List ℕ} {ℓ tab pR pD d T r q dd : ℕ} (f g : ℕ → ℕ)
    (hℓ : env.length = ℓ) (htab : tab < ℓ) (hpR : pR < ℓ) (hpD : pD < ℓ) (hd : d < ℓ)
    (eT : env.getD tab 0 = T) (er : env.getD pR 0 = r) (eq' : env.getD pD 0 = q)
    (ed : env.getD d 0 = dd)
    (hf : ∀ i < dd, ν (T + r * dd + i) = (f i : ℤ) ∧ f i < 17 ∧ T + r * dd + i < PB)
    (hg : ∀ i < dd, ν (T + q * dd + i) = (g i : ℤ) ∧ g i < 17 ∧ T + q * dd + i < PB)
    (hPS : PB ≤ S) (hSW : ((S + 17 ^ dd + 40 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lake6DdE ℓ tab pR pD d) env
      (∑ i ∈ range dd, (f i + 17 - g i) % 17 * 17 ^ i) (sr2lake6DdT dd) := by
  subst hℓ
  have hWn : ∀ n : ℕ, n ≤ S + 17 ^ dd + 40 → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast hn) hSW
  have h17 : 1 ≤ 17 ^ dd := Nat.one_le_pow _ _ (by norm_num)
  have hdd : dd < 17 ^ dd := Nat.lt_pow_self (by norm_num)
  have vd := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := d) (by omega) ed
    (hWn dd (by omega))
  have hd1 : (dd : ℤ) + 1 ≤ W := by have := hWn (dd + 1) (by omega); push_cast at this; exact this
  refine (sum (fun i => (f i + 17 - g i) % 17 * 17 ^ i) vd hd1 (tb := 60 * dd + 600)
    (fun i hi => ?_) ?_).mono ?_
  · obtain ⟨f1, f2, f3⟩ := hf i hi
    obtain ⟨g1, g2, g3⟩ := hg i hi
    set e1 := env ++ [i] with he1
    have vT := sr2lake6_vp (W := W) (S := S) (PB := PB) (D := D) (ν := ν) [i] (by omega) eT
      (hWn T (by omega))
    have vr := sr2lake6_vp (W := W) (S := S) (PB := PB) (D := D) (ν := ν) [i] (by omega) er
      (hWn r (by nlinarith))
    have vq := sr2lake6_vp (W := W) (S := S) (PB := PB) (D := D) (ν := ν) [i] (by omega) eq'
      (hWn q (by nlinarith))
    have vd' := sr2lake6_vp (W := W) (S := S) (PB := PB) (D := D) (ν := ν) [i] (by omega) ed
      (hWn dd (by omega))
    have vi := sr2lake6_vl (W := W) (S := S) (PB := PB) (D := D) (ν := ν) env (y := i)
      (hWn i (by omega))
    have aR := add vT (add (mul vr vd' (hWn _ (by nlinarith))) vi (hWn _ (by omega)))
      (hWn _ (by omega))
    rw [← Nat.add_assoc] at aR
    have lR := sr2lake6_rd aR f3 hPS f1 (hWn _ (by omega))
    -- second read, one level deeper
    have vT2 := sr2lake6_vp (W := W) (S := S) (PB := PB) (D := D) (ν := ν) [i, f i] (by omega) eT
      (hWn T (by omega))
    have vq2 := sr2lake6_vp (W := W) (S := S) (PB := PB) (D := D) (ν := ν) [i, f i] (by omega) eq'
      (hWn q (by nlinarith))
    have vd2 := sr2lake6_vp (W := W) (S := S) (PB := PB) (D := D) (ν := ν) [i, f i] (by omega) ed
      (hWn dd (by omega))
    have vi2 : Sr2lnkrexG W S PB D ν (.v env.length) (env ++ [i, f i]) i 15 :=
      vat (by simp) (by rw [← Nat.add_zero env.length, sr2lnkrexm_getD_app]; rfl) (hWn i (by omega))
    have aD := add vT2 (add (mul vq2 vd2 (hWn _ (by nlinarith))) vi2 (hWn _ (by omega)))
      (hWn _ (by omega))
    rw [← Nat.add_assoc] at aD
    have lD := sr2lake6_rd aD g3 hPS g1 (hWn _ (by omega))
    -- the digit times `17^i`
    have dg := sr2lake6_d1E (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env)
      (ℓ := env.length) (i := i) rfl f2 g2 (hWn 40 (by omega))
    have vi3 : Sr2lnkrexG W S PB D ν (.v env.length) (env ++ [i, f i, g i]) i 15 :=
      vat (by simp) (by rw [← Nat.add_zero env.length, sr2lnkrexm_getD_app]; rfl)
        (hWn i (by omega))
    have hpw : ∀ j ≤ i, 17 ^ j ≤ 17 ^ dd := fun j hj =>
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hi1 : (i : ℤ) + 1 ≤ W := by have := hWn (i + 1) (by omega); push_cast at this; exact this
    have pr := prod (fun _ => 17) vi3 hi1 (tb := 10) (fun _ _ => c (hWn 17 (by omega))) (fun j hj => by
        rw [prod_const, card_range]; exact hWn _ (by have := hpw j hj; omega))
    rw [prod_const, card_range] at pr
    have hdl : (f i + 17 - g i) % 17 * 17 ^ i ≤ 17 ^ dd := by
      have : (f i + 17 - g i) % 17 ≤ 16 := by omega
      have : 17 ^ (i + 1) ≤ 17 ^ dd := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : (f i + 17 - g i) % 17 * 17 ^ i ≤ 16 * 17 ^ i := Nat.mul_le_mul_right _ (by omega)
      rw [pow_succ] at this; omega
    have mu := mul dg pr (hWn _ (by omega))
    have e2 : env ++ [i] ++ [f i] = env ++ [i, f i] := by simp
    have e3 : env ++ [i, f i] ++ [g i] = env ++ [i, f i, g i] := by simp
    have hl := lett lR (by rw [e2]; exact lett lD (by rw [e3]; exact mu))
    refine hl.mono ?_
    have : i * (10 + 50) ≤ dd * 60 := Nat.mul_le_mul (by omega) le_rfl
    omega
  · have := sr2lake6_digsum_lt (fun i => f i + 17 - g i) dd
    exact hWn _ (by omega)
  · unfold sr2lake6DdT; nlinarith

end Sr2lnkrexG

/-! ## 2. Flags, ranks and crossing values -/

/-- The flag `[WT ≤ ν a]` (`WT` at level `wt`). -/
def sr2lake6XE (a : Sr2lnkrexE) (wt : ℕ) : Sr2lnkrexE := lt (ld a) (v wt) (c 0) (c 1)

/-- The table address `REL + C·WT + k` from levels. -/
def sr2lake6RA (rel code wt k : ℕ) : Sr2lnkrexE := add (v rel) (add (mul (v code) (v wt)) (v k))

/-- The rank `Σ_{k' < k} X k'` (env length `ℓ`, `k` at level `kk`). -/
def sr2lake6RkE (ℓ kk rel code wt : ℕ) : Sr2lnkrexE :=
  red .sum (v kk) (c 0) (sr2lake6XE (sr2lake6RA rel code wt ℓ) wt)

/-- **The crossing values** `Σ_{k<WT} [X k ∧ RB[vv·WT + k] = 1] · 2^{rank k}` (env length `ℓ`). -/
def sr2lake6ZE (ℓ rel code wt rb vv : ℕ) : Sr2lnkrexE :=
  red .sum (v wt) (c 0)
    (lett (sr2lake6XE (sr2lake6RA rel code wt ℓ) wt)
      (lett (ld (sr2lake6RA rb vv wt ℓ))
        (eq (mul (v (ℓ + 1)) (v (ℓ + 2))) (c 1) (pow2 (sr2lake6RkE (ℓ + 3) ℓ rel code wt)) (c 0))))

/-- The time bound of `sr2lake6ZE`. -/
def sr2lake6ZT (WT : ℕ) : ℕ := WT * (300 * WT + 900) + 100

theorem sr2lake6_sum_toNat (p : ℕ → Bool) (n : ℕ) :
    ∑ j ∈ range n, (p j).toNat = ((List.range n).filter p).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sr2lake3_filter_succ, List.length_append]
    cases p n <;> simp

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lake6_xE {env : List ℕ} {a : Sr2lnkrexE} {x ta r wt WT : ℕ}
    (ha : Sr2lnkrexG W S PB D ν a env x ta) (hx : x < PB) (hPS : PB ≤ S) (hy : ν x = r)
    (hrW : (r : ℤ) ≤ W) (hwt : wt < env.length) (ewt : env.getD wt 0 = WT) (hWT : (WT : ℤ) ≤ W)
    (h1 : (1 : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lake6XE a wt) env (decide (WT ≤ r)).toNat (ta + 60) := by
  have l := sr2lake6_rd ha hx hPS hy hrW
  have := lt l (vat hwt ewt hWT) (p := Sr2lnkrexE.c 0) (q := Sr2lnkrexE.c 1)
    (fun _ => c (by omega)) (fun _ => c h1)
  have e : (if r < WT then 0 else 1) = (decide (WT ≤ r)).toNat := by
    by_cases h : WT ≤ r <;> simp [h] <;> omega
  rw [e] at this
  exact this.mono (by omega)

/-- The context of the REL reads: `REL` at `rel`, the code `C` at `code`, `WT` at `wt`. -/
structure Sr2lake6RelCx (W : ℤ) (S PB : ℕ) (ν : ℕ → ℤ) (env : List ℕ) (rel code wt : ℕ)
    (REL C WT : ℕ) (p : ℕ → Bool) : Prop where
  hrel : rel < env.length
  hcode : code < env.length
  hwt : wt < env.length
  erel : env.getD rel 0 = REL
  ecode : env.getD code 0 = C
  ewt : env.getD wt 0 = WT
  rd : ∀ k < WT, ∃ r : ℕ, ν (REL + C * WT + k) = r ∧ (r : ℤ) ≤ W ∧ p k = decide (WT ≤ r) ∧
    REL + C * WT + k < PB
  hPS : PB ≤ S
  hSW : ((S + 2 ^ WT + WT + 40 : ℕ) : ℤ) ≤ W

theorem Sr2lake6RelCx.app {W : ℤ} {S PB : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {rel code wt REL C WT : ℕ}
    {p : ℕ → Bool} (H : Sr2lake6RelCx W S PB ν env rel code wt REL C WT p) (xs : List ℕ) :
    Sr2lake6RelCx W S PB ν (env ++ xs) rel code wt REL C WT p where
  hrel := by simp; have := H.hrel; omega
  hcode := by simp; have := H.hcode; omega
  hwt := by simp; have := H.hwt; omega
  erel := by rw [sr2lnkrexm_getD_left _ H.hrel, H.erel]
  ecode := by rw [sr2lnkrexm_getD_left _ H.hcode, H.ecode]
  ewt := by rw [sr2lnkrexm_getD_left _ H.hwt, H.ewt]
  rd := H.rd
  hPS := H.hPS
  hSW := H.hSW

theorem sr2lake6_le4 {n WT : ℕ} (S : ℕ) (h : n ≤ WT + 40) : n ≤ S + 2 ^ WT + WT + 40 := by
  generalize 2 ^ WT = t; omega

theorem Sr2lake6RelCx.wn {W : ℤ} {S PB : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {rel code wt REL C WT : ℕ}
    {p : ℕ → Bool} (H : Sr2lake6RelCx W S PB ν env rel code wt REL C WT p) {n : ℕ}
    (hn : n ≤ S + 2 ^ WT + WT + 40) : (n : ℤ) ≤ W :=
  le_trans (by exact_mod_cast hn) H.hSW

set_option maxHeartbeats 1000000 in
/-- One flag read `X k` at the last level `k` of the environment. -/
theorem sr2lake6_xk {env : List ℕ} {rel code wt REL C WT k : ℕ} {p : ℕ → Bool}
    (H : Sr2lake6RelCx W S PB ν env rel code wt REL C WT p) (hk : k < WT) :
    Sr2lnkrexG W S PB D ν (sr2lake6XE (sr2lake6RA rel code wt env.length) wt) (env ++ [k])
      (p k).toNat 200 := by
  obtain ⟨r, h1, h2, h3, h4⟩ := H.rd k hk
  have hCW : C ≤ C * WT := Nat.le_mul_of_pos_right C (by omega)
  have hPS := H.hPS
  have h2W : WT < 2 ^ WT := Nat.lt_two_pow_self
  have H' := H.app [k]
  have hle : REL + C * WT + k ≤ S := by have := H.hPS; omega
  have vR := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) H'.hrel H'.erel (H.wn (by omega))
  have vC := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) H'.hcode H'.ecode
    (H.wn (n := C) (by omega))
  have vW := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) H'.hwt H'.ewt (H.wn (by omega))
  have vk := sr2lake6_vl (W := W) (S := S) (PB := PB) (D := D) (ν := ν) env (y := k)
    (H.wn (by omega))
  have a := add vR (add (mul vC vW (H.wn (by omega))) vk (H.wn (by omega))) (H.wn (by omega))
  rw [← Nat.add_assoc] at a
  have h1W : (1 : ℤ) ≤ W := by have := H.wn (n := 1) (by omega); simpa using this
  have := sr2lake6_xE a h4 H.hPS h1 h2 H'.hwt H'.ewt (H.wn (by omega)) h1W
  rw [← h3] at this
  exact this.mono (by omega)

set_option maxHeartbeats 1000000 in
/-- **The rank** `#{k' < K : X k'}` (env length `ℓ`, `K ≤ WT` at level `kk`). -/
theorem sr2lake6_rkE {env : List ℕ} {ℓ kk rel code wt REL C WT K : ℕ} {p : ℕ → Bool}
    (hℓ : env.length = ℓ) (H : Sr2lake6RelCx W S PB ν env rel code wt REL C WT p)
    (hkk : kk < ℓ) (ek : env.getD kk 0 = K) (hK : K ≤ WT) :
    Sr2lnkrexG W S PB D ν (sr2lake6RkE ℓ kk rel code wt) env ((List.range K).filter p).length
      (55 + WT * 250) := by
  subst hℓ
  have vK := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hkk ek
    (H.wn (sr2lake6_le4 S (by omega)))
  have hK1 : (K : ℤ) + 1 ≤ W := by
    have := H.wn (n := K + 1) (sr2lake6_le4 S (by omega)); push_cast at this; exact this
  have hs := sum (fun k => (p k).toNat) vK hK1 (tb := 200) (fun k hk => sr2lake6_xk H (by omega)) (by
      rw [sr2lake6_sum_toNat]
      have := List.length_filter_le p (List.range K)
      simp only [List.length_range] at this
      exact H.wn (sr2lake6_le4 S (by omega)))
  rw [sr2lake6_sum_toNat] at hs
  refine hs.mono ?_
  have : K * (200 + 50) ≤ WT * 250 := Nat.mul_le_mul (by omega) le_rfl
  omega

theorem sr2lake6_zsum_lt (p g : ℕ → Bool) (n : ℕ) :
    (∑ k ∈ range n, if p k = true ∧ g k = true then 2 ^ ((List.range k).filter p).length else 0)
      < 2 ^ n := by
  rw [← sr2lake3_bits_filter]
  refine lt_of_lt_of_le (sr2lalb_bits_lt _ _) (Nat.pow_le_pow_right (by norm_num) ?_)
  have := List.length_filter_le p (List.range n)
  simpa using this

set_option maxHeartbeats 2000000 in
/-- **The crossing values.** `RB[V·WT + k] = g k` (as `0/1`) at levels `rb`, `vv`. -/
theorem sr2lake6_zE {env : List ℕ} {ℓ rel code wt rb vv REL C WT RB V : ℕ} {p g : ℕ → Bool}
    (hℓ : env.length = ℓ) (H : Sr2lake6RelCx W S PB ν env rel code wt REL C WT p)
    (hrb : rb < ℓ) (hvv : vv < ℓ) (erb : env.getD rb 0 = RB) (evv : env.getD vv 0 = V)
    (hg : ∀ k < WT, ν (RB + V * WT + k) = ((g k).toNat : ℤ) ∧ RB + V * WT + k < PB) :
    Sr2lnkrexG W S PB D ν (sr2lake6ZE ℓ rel code wt rb vv) env
      (∑ k ∈ range WT, if p k = true ∧ g k = true then
        2 ^ ((List.range k).filter p).length else 0) (sr2lake6ZT WT) := by
  subst hℓ
  have hPS := H.hPS
  have hwn : ∀ n, n ≤ WT + 40 → (n : ℤ) ≤ W := fun n hn => H.wn (sr2lake6_le4 S hn)
  have hW1 : (1 : ℤ) ≤ W := by simpa using hwn 1 (by omega)
  have vW := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) H.hwt H.ewt (hwn WT (by omega))
  have hWT1 : (WT : ℤ) + 1 ≤ W := by have := hwn (WT + 1) (by omega); push_cast at this; exact this
  refine (sum (fun k => if p k = true ∧ g k = true then
      2 ^ ((List.range k).filter p).length else 0) vW hWT1 (tb := 300 * WT + 800)
    (fun k hk => ?_) ?_).mono ?_
  · have xk := sr2lake6_xk (D := D) H hk
    obtain ⟨g1, g2⟩ := hg k hk
    have hCW : V ≤ V * WT := Nat.le_mul_of_pos_right V (by omega)
    have H1 := H.app [k]
    have hRBw : ∀ n, n ≤ S → (n : ℤ) ≤ W := fun n hn => H.wn (by generalize 2 ^ WT = t; omega)
    have vR := sr2lake6_vp (W := W) (S := S) (PB := PB) (D := D) (ν := ν) [k, (p k).toNat]
      (by omega) erb (hRBw RB (by omega))
    have vV := sr2lake6_vp (W := W) (S := S) (PB := PB) (D := D) (ν := ν) [k, (p k).toNat]
      (by omega) evv (hRBw V (by omega))
    have vW2 := sr2lake6_vp (W := W) (S := S) (PB := PB) (D := D) (ν := ν) [k, (p k).toNat]
      H.hwt H.ewt (hwn WT (by omega))
    have vk : Sr2lnkrexG W S PB D ν (.v env.length) (env ++ [k, (p k).toNat]) k 15 :=
      vat (by simp) (by rw [← Nat.add_zero env.length, sr2lnkrexm_getD_app]; rfl)
        (hwn k (by omega))
    have a := add vR (add (mul vV vW2 (hRBw _ (by omega))) vk (hRBw _ (by omega)))
      (hRBw _ (by omega))
    rw [← Nat.add_assoc] at a
    have lb := sr2lake6_rd a g2 hPS g1 (by cases g k <;> simp <;> omega)
    -- the branch at `env ++ [k, x, b]`
    have H3 := H.app [k, (p k).toNat, (g k).toNat]
    have vx : Sr2lnkrexG W S PB D ν (.v (env.length + 1)) (env ++ [k, (p k).toNat, (g k).toNat]) (p k).toNat 15 :=
      vat (by simp) (by rw [sr2lnkrexm_getD_app]; rfl)
        (by cases p k <;> simp <;> omega)
    have vb : Sr2lnkrexG W S PB D ν (.v (env.length + 2)) (env ++ [k, (p k).toNat, (g k).toNat]) (g k).toNat 15 :=
      vat (by simp) (by rw [sr2lnkrexm_getD_app]; rfl)
        (by cases g k <;> simp <;> omega)
    have mxb := mul vx vb (by cases p k <;> cases g k <;> simp <;> omega)
    have rk := sr2lake6_rkE (D := D) (ℓ := env.length + 3) (kk := env.length) (by simp) H3
      (by omega) (by rw [← Nat.add_zero env.length, sr2lnkrexm_getD_app]; rfl) hk.le
    have hrk : ((List.range k).filter p).length ≤ k := by
      have := List.length_filter_le p (List.range k); simpa using this
    have hpw : 2 ^ ((List.range k).filter p).length ≤ 2 ^ WT :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have pw := pow2 rk (H.wn (by generalize 2 ^ WT = t at hpw; omega))
    have br := eq mxb (c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [k, (p k).toNat, (g k).toNat]) (n := 1) hW1)
      (q := Sr2lnkrexE.c 0) (fun _ => pw) (fun _ => c (n := 0) (by omega))
    have ev : (if (p k).toNat * (g k).toNat = 1 then 2 ^ ((List.range k).filter p).length else 0) =
        (if p k = true ∧ g k = true then 2 ^ ((List.range k).filter p).length else 0) := by
      cases p k <;> cases g k <;> simp
    rw [ev] at br
    have e2 : env ++ [k] ++ [(p k).toNat] = env ++ [k, (p k).toNat] := by simp
    have e3' : env ++ [k, (p k).toNat] ++ [(g k).toNat] = env ++ [k, (p k).toNat, (g k).toNat] := by
      simp
    have hl := lett xk (by rw [e2]; exact lett lb (by rw [e3']; exact br))
    refine hl.mono ?_
    have : 30 * ((List.range k).filter p).length ≤ 30 * WT := by omega
    omega
  · have := sr2lake6_zsum_lt p g WT
    exact H.wn (by generalize 2 ^ WT = t at this; omega)
  · unfold sr2lake6ZT; nlinarith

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
# Kind RAM library: a two-index table filled by an expression (`ModSr2LayVisKindProjRamFrLp`)

Family-agnostic (prefix `sr2lkrf2`). `sr2lkrf2Body iX` (`iX` = the fill procedure
`sr2lakrfxBody iE`, ModSr2LayAffineKindRamFrX), args `[n1, n2, nc, TAB, PB, CTX]`, runs one flat
loop over the rows `i < n1·n2` with the counters `l₁ = i / n2`, `l₂ = i % n2` (no division).
Each round stores `CTX[0] := l₁`, `CTX[1] := l₂` and fills row `i` (`nc` entries at
`TAB + i·nc`) with the expression (env `[nc, TAB + i·nc, PB, CTX, c]`), so the expression reads
its two row indices from the context record.

**`sr2lkrf2_meets`**: `TAB[(l₁·n2 + l₂)·nc + c] = f l₁ l₂ c`, and every cell below `PB` outside the
table and the two counter cells is kept. Time `sr2lkrf2T n1 n2 nc tE`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The loop body. Locals: `0 n1, 1 n2, 2 nc, 3 TAB, 4 PB, 5 CTX, 6 i, 7 l₁, 8 l₂, 9 n1·n2,
10 junk`. -/
def sr2lkrf2Round (iX : ℕ) : Stmt :=
  .store (v 5) (v 7) ;; (.store (v 5 +' k 1) (v 8) ;;
  (.call iX [v 2, v 3 +' v 6 *' v 2, v 4, v 5] 10 ;;
  .ite (.eq (v 8 +' k 1) (v 1)) (.set 8 (k 0) ;; .set 7 (v 7 +' k 1)) (.set 8 (v 8 +' k 1))))

/-- The two-index fill procedure. -/
def sr2lkrf2Body (iX : ℕ) : Stmt :=
  .set 9 (v 0 *' v 1) ;; (.set 7 (k 0) ;; (.set 8 (k 0) ;;
  (Stmt.for 6 (v 9) (sr2lkrf2Round iX) ;; .set 0 (k 0))))

/-- Time of the two-index fill procedure. -/
def sr2lkrf2T (n1 n2 nc tE : ℕ) : ℕ := n1 * n2 * (sr2lakrfxT nc tE + 80) + 30

/-- The cells kept by the procedure (below `PB`). -/
def Sr2lkrf2Out (CTX TAB n PB a : ℕ) : Prop :=
  a < PB ∧ (a < CTX ∨ (CTX + 2 ≤ a ∧ a < TAB) ∨ TAB + n ≤ a)

set_option maxHeartbeats 8000000 in
/-- **The two-index fill procedure meets** its contract. -/
theorem sr2lkrf2_meets {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d D : ℕ}
    {e : Sr2lnkrexE} (hp : P[p]? = some (sr2lkrf2Body iX))
    (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog e))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {n1 n2 nc TAB PB CTX tE : ℕ} {f : ℕ → ℕ → ℕ → ℕ}
    (hCT : CTX + 2 ≤ TAB) (hTP : TAB + n1 * n2 * nc ≤ PB) (hD : 5 + sr2lnkrexDep e ≤ D)
    (hsp : PB + D ≤ lim.space) (hnn : n1 * n2 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hval : ∀ l₁ < n1, ∀ l₂ < n2, ∀ c < nc, ∀ ν : ℕ → ℤ,
      (∀ a, Sr2lkrf2Out CTX TAB (n1 * n2 * nc) PB a → ν a = μ a) →
      ν CTX = (l₁ : ℤ) → ν (CTX + 1) = (l₂ : ℤ) →
      Sr2lnkrexG lim.word lim.space PB D ν e
        (sr2lakrfxEnv nc (TAB + (l₁ * n2 + l₂) * nc) PB CTX c) (f l₁ l₂ c) tE) :
    Meets lim P p d [(n1 : ℤ), (n2 : ℤ), (nc : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T n1 n2 nc tE)
      fun res μ' => res = 0 ∧
        (∀ l₁ < n1, ∀ l₂ < n2, ∀ c < nc,
          μ' (TAB + (l₁ * n2 + l₂) * nc + c) = (f l₁ l₂ c : ℤ)) ∧
        ∀ a, Sr2lkrf2Out CTX TAB (n1 * n2 * nc) PB a → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lkrf2Body sr2lkrf2T
  have hspz : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hnnz : ((n1 : ℤ) * n2) ≤ lim.space := by exact_mod_cast hnn
  have hnT0 : (0 : ℤ) ≤ (n1 : ℤ) * n2 := by positivity
  light_set ((n1 : ℤ) * n2)
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  let I : ℕ → State → Prop := fun i σ => ∃ μ' : ℕ → ℤ, ∃ z : ℤ,
    σ = ⟨frame [(n1 : ℤ), (n2 : ℤ), (nc : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ), (i : ℤ),
      ((i / n2 : ℕ) : ℤ), ((i % n2 : ℕ) : ℤ), (n1 : ℤ) * n2, z], μ'⟩ ∧
      (∀ i' < i, ∀ c < nc, μ' (TAB + i' * nc + c) = (f (i' / n2) (i' % n2) c : ℤ)) ∧
      ∀ a, a < PB → (a < CTX ∨ (CTX + 2 ≤ a ∧ a < TAB) ∨ TAB + i * nc ≤ a) → μ' a = μ a
  refine Ends.next (n1 * n2 * (sr2lakrfxT nc tE + 80) + 10)
    (Ends.for I (n1 * n2) (sr2lakrfxT nc tE + 72) ?start ?round ?done ?bound
    (by push_cast; omega) (by simp only [Expr.cost]; ring_nf; omega))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  case start =>
    refine ⟨μ, 0, ?_, fun i' hi' => absurd hi' (Nat.not_lt_zero _), fun a _ _ => rfl⟩
    simp only [State.mk.injEq, and_true]
    rw [update_frame_setLocal]
    funext i
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [frame]
  case bound =>
    rintro i σ hi - ⟨μ', z, rfl, -⟩
    simp [frame]
  case done =>
    rintro σ - ⟨μ', z, rfl, hG1, hG2⟩
    refine Ends.setLast ?_ (by simp; linarith) (by simp [Expr.cost])
    refine ⟨by simp, fun l₁ hl₁ l₂ hl₂ c hc => ?_, fun a ⟨ha1, ha2⟩ => hG2 a ha1 ha2⟩
    have hlt : l₁ * n2 + l₂ < n1 * n2 := by
      have := sr2lvkdsl_mul n2 hl₁; omega
    have e := hG1 _ hlt c hc
    have hq : (l₁ * n2 + l₂) / n2 = l₁ ∧ (l₁ * n2 + l₂) % n2 = l₂ :=
      (Nat.div_mod_unique (by omega)).2 ⟨by ring, hl₂⟩
    rw [hq.1, hq.2] at e
    exact e
  case round =>
    rintro i σ hi - ⟨μ', z, rfl, hG1, hG2⟩
    have hn2 : 0 < n2 := by
      rcases Nat.eq_zero_or_pos n2 with h | h
      · subst h; simp at hi
      · exact h
    have hl₁ : i / n2 < n1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)
    have hl₂ : i % n2 < n2 := Nat.mod_lt _ hn2
    have hdm : i / n2 * n2 + i % n2 = i := Nat.div_add_mod' i n2
    have hinc := sr2lvkdsl_mul nc hi
    have hTi : TAB + i * nc + nc ≤ PB := by omega
    -- the two counter stores
    have hCz : (CTX : ℤ) + 1 + 1 ≤ lim.space := by exact_mod_cast (show CTX + 2 ≤ lim.space by omega)
    have hq1 : ((i / n2 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show i / n2 ≤ lim.space by
      have : i / n2 ≤ i := Nat.div_le_self _ _; omega)
    have hq2 : ((i % n2 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show i % n2 ≤ lim.space by
      have : i % n2 ≤ i := Nat.mod_le _ _; omega)
    light_store CTX ((i / n2 : ℕ) : ℤ)
    light_store (CTX + 1) ((i % n2 : ℕ) : ℤ)
    -- the row fill
    set μ2 := Function.update (Function.update μ' CTX ((i / n2 : ℕ) : ℤ)) (CTX + 1)
      ((i % n2 : ℕ) : ℤ) with hμ2
    have hrow := sr2lakrfx_meets (lim := lim) (P := P) (d := d + 1) (D := D) (μ := μ2)
      (n := nc) (OUT := TAB + i * nc) (PB := PB) (CTX := CTX) (tE := tE)
      (f := f (i / n2) (i % n2)) hX hE hdiv hpow hlog (by omega) hD hsp hsw
      (le_trans (by exact_mod_cast (show CTX ≤ lim.space by omega)) hsw) (by omega)
      (fun c hc ν hag => by
        have := hval (i / n2) hl₁ (i % n2) hl₂ c hc ν (fun a ⟨ha1, ha2⟩ => by
            have hout : a < TAB + i * nc ∨ TAB + i * nc + nc ≤ a := by
              have : i * nc + nc ≤ n1 * n2 * nc := hinc; omega
            rw [hag a ha1 hout, hμ2, Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]
            exact hG2 a ha1 (by
              rcases ha2 with h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (by omega))))
          (by rw [hag CTX (by omega) (Or.inl (by omega)), hμ2, Function.update_of_ne (by omega),
            Function.update_self])
          (by rw [hag (CTX + 1) (by omega) (Or.inl (by omega)), hμ2, Function.update_self])
        rwa [hdm] at this)
    have hOz : ((TAB + i * nc : ℕ) : ℤ) = (TAB : ℤ) + (i : ℤ) * (nc : ℤ) := by push_cast; ring
    light_call hrow using hOz with r1 μ1 ⟨hP1, hP2⟩
    have hmem : (∀ i' < i + 1, ∀ c < nc, μ1 (TAB + i' * nc + c) =
        (f (i' / n2) (i' % n2) c : ℤ)) ∧
        ∀ a, a < PB → (a < CTX ∨ (CTX + 2 ≤ a ∧ a < TAB) ∨ TAB + (i + 1) * nc ≤ a) →
          μ1 a = μ a := by
      refine ⟨fun i' hi' c hc => ?_, fun a ha1 ha2 => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | rfl
        · have := sr2lvkdsl_mul nc h
          rw [hP2 _ (by omega) (Or.inl (by omega)), hμ2, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
          exact hG1 i' h c hc
        · exact hP1 c hc
      · rw [Nat.add_mul, one_mul] at ha2
        rcases ha2 with h | h | h
        · rw [hP2 a ha1 (Or.inl (by omega)), hμ2, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
          exact hG2 a ha1 (Or.inl h)
        · rw [hP2 a ha1 (Or.inl (by omega)), hμ2, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
          exact hG2 a ha1 (Or.inr (Or.inl h))
        · rw [hP2 a ha1 (Or.inr (by omega)), hμ2, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
          exact hG2 a ha1 (Or.inr (Or.inr (by omega)))
    obtain ⟨hst1, hst2⟩ := sr2lvkdsl_step (i := i) hn2
    have hqz : ((i / n2 : ℕ) : ℤ) + 1 ≤ lim.space := by
      exact_mod_cast (show i / n2 + 1 ≤ lim.space by
        have : i / n2 < n1 := hl₁
        have : n1 ≤ n1 * n2 := Nat.le_mul_of_pos_right _ hn2
        omega)
    have hrz : ((i % n2 : ℕ) : ℤ) + 1 ≤ lim.space := by
      exact_mod_cast (show i % n2 + 1 ≤ lim.space by
        have hn1 : 0 < n1 := by
          rcases Nat.eq_zero_or_pos n1 with h | h
          · subst h; simp at hi
          · exact h
        have : n2 ≤ n1 * n2 := Nat.le_mul_of_pos_left _ hn1
        omega)
    have c1 : ((i / n2 : ℕ) : ℤ) = (i : ℤ) / (n2 : ℤ) := Int.natCast_div i n2
    have c2 : ((i % n2 : ℕ) : ℤ) = (i : ℤ) % (n2 : ℤ) := Int.natCast_mod i n2
    have y0 : (0 : ℤ) ≤ (i : ℤ) / (n2 : ℤ) := by rw [← c1]; positivity
    have y1 : (i : ℤ) / (n2 : ℤ) + 1 ≤ lim.space := by rw [← c1]; exact hqz
    have y2 : (0 : ℤ) ≤ (i : ℤ) % (n2 : ℤ) := by rw [← c2]; positivity
    have y3 : (i : ℤ) % (n2 : ℤ) + 1 ≤ lim.space := by rw [← c2]; exact hrz
    light_if f1 f2 : i % n2 + 1 = n2
    · obtain ⟨e1, e2⟩ := hst1 f1
      have x1 : ((i + 1 : ℕ) : ℤ) / (n2 : ℤ) = ((i / n2 : ℕ) : ℤ) + 1 := by
        rw [← Int.natCast_div, e1]; push_cast; ring
      have x2 : ((i + 1 : ℕ) : ℤ) % (n2 : ℤ) = 0 := by
        rw [← Int.natCast_mod, e2]; rfl
      have x1' : ((i : ℤ) + 1) / (n2 : ℤ) = ((i / n2 : ℕ) : ℤ) + 1 := by rw [← x1]; push_cast; rfl
      have x2' : ((i : ℤ) + 1) % (n2 : ℤ) = 0 := by rw [← x2]; push_cast; rfl
      have y4 : ((i : ℤ) + 1) / (n2 : ℤ) = (i : ℤ) / (n2 : ℤ) + 1 := by rw [x1', c1]
      light_set (0 : ℤ) using x1, x2, x1', x2', hqz, y0, y1, y4
      light_set (((i / n2 : ℕ) : ℤ) + 1) using x1, x2, x1', x2', hqz, y0, y1, y4
      refine ⟨by simp, μ1, r1, ?_, hmem.1, hmem.2⟩
      simp only [State.mk.injEq, and_true]
      rw [update_frame_setLocal]
      simp only [setLocal, e1, e2]
      push_cast
      rfl
    · obtain ⟨e1, e2⟩ := hst2 f2
      have x1 : ((i + 1 : ℕ) : ℤ) / (n2 : ℤ) = ((i / n2 : ℕ) : ℤ) := by
        rw [← Int.natCast_div, e1]
      have x2 : ((i + 1 : ℕ) : ℤ) % (n2 : ℤ) = ((i % n2 : ℕ) : ℤ) + 1 := by
        rw [← Int.natCast_mod, e2]; push_cast; ring
      have x1' : ((i : ℤ) + 1) / (n2 : ℤ) = ((i / n2 : ℕ) : ℤ) := by rw [← x1]; push_cast; rfl
      have x2' : ((i : ℤ) + 1) % (n2 : ℤ) = ((i % n2 : ℕ) : ℤ) + 1 := by rw [← x2]; push_cast; rfl
      have y4 : ((i : ℤ) + 1) / (n2 : ℤ) = (i : ℤ) / (n2 : ℤ) := by rw [x1', c1]
      have y5 : ((i : ℤ) + 1) % (n2 : ℤ) = (i : ℤ) % (n2 : ℤ) + 1 := by rw [x2', c2]
      light_set (((i % n2 : ℕ) : ℤ) + 1) using x1, x2, x1', x2', hrz, y0, y1, y2, y3, y4, y5
      refine ⟨by simp, μ1, r1, ?_, hmem.1, hmem.2⟩
      simp only [State.mk.injEq, and_true]
      rw [update_frame_setLocal]
      simp only [setLocal, e1, e2]
      push_cast
      rfl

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
# W16(a) affine kind RAM, wFrame item (c'): the digit fills (`ModSr2LayAffineKindRamFrYf`)

Prefix `sr2lakrfy`. The two-index fill `sr2lkrf2_meets` (FrLp) with the digit expressions
`sr2lakrfyE Rs Y0 K0 Ab k` (FrYe), context `DCX` (`+0 l₁, +1 l₂` written by the fill; `+2 G,
+3 nP, +4 nB, +5 GRC, +6 KK, +7 SL, +8 YB, +9 KB, +10 POOL`). All tables read lie in
`[DCX + 11, TAB)`, the output follows at `TAB`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-- The value of a point-row digit entry `(l₁, l₂, c)`, `c = s·G + g`. -/
def sr2lakrfyFv (Rs : List Sr2IncRec) (Y0 K0 Ab : List ℕ) (k : ℕ) (slf ybf kbf grc kk : ℕ → ℕ)
    (G nB nP l₁ a c : ℕ) : ℕ :=
  sr2itEncD (sr2lakrfyDv Rs Ab k (grc (c % G)))
    (sr2lakrfyDig Rs Y0 K0 Ab k slf ybf kbf (grc (c % G)) ((c / G * nB + c % G) * nB)
      ((l₁ * nP + a) * nB)) (kk (c % G))

set_option maxHeartbeats 8000000 in
/-- **The point digit fill** (`k = 0` acu, `k = 1` cu): `TAB[(l₁·nP + l₂)·tG + c]` is the
digit of point `(l₁, l₂)` at column `c`. -/
theorem sr2lakrfy_fill01 {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d D : ℕ}
    (Rs : List Sr2IncRec) (Y0 K0 Ab : List ℕ) (k : ℕ) (hk01 : k = 0 ∨ k = 1)
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakrfyE Rs Y0 K0 Ab k)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hD : 5 + sr2lnkrexDep (sr2lakrfyE Rs Y0 K0 Ab k) ≤ D)
    {μ : ℕ → ℤ} {numR nP t G nB DCX GRCp KKp SLp YBp TAB PB V X : ℕ} {grc kk slf ybf : ℕ → ℕ}
    (hDG : DCX + 11 ≤ GRCp) (hGK : GRCp + G ≤ KKp) (hKS : KKp + G ≤ SLp)
    (hSY : SLp + t * nB * nB ≤ YBp) (hYT : YBp + numR * nP * nB ≤ TAB)
    (hTP : TAB + numR * nP * (t * G) ≤ PB) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hm2 : μ (DCX + 2) = (G : ℤ)) (hm3 : μ (DCX + 3) = (nP : ℤ)) (hm4 : μ (DCX + 4) = (nB : ℤ))
    (hm5 : μ (DCX + 5) = (GRCp : ℤ)) (hm6 : μ (DCX + 6) = (KKp : ℤ))
    (hm7 : μ (DCX + 7) = (SLp : ℤ)) (hm8 : μ (DCX + 8) = (YBp : ℤ))
    (hGRC : ∀ g < G, μ (GRCp + g) = (grc g : ℤ)) (hKK : ∀ g < G, μ (KKp + g) = (kk g : ℤ))
    (hSL : ∀ x < t * nB * nB, μ (SLp + x) = (slf x : ℤ))
    (hYB : ∀ x < numR * nP * nB, μ (YBp + x) = (ybf x : ℤ))
    (hG1 : 1 ≤ G) (hGB : G ≤ nB)
    (hgrc : ∀ g < G, ∃ h : grc g < Rs.length, 0 < Rs[grc g].A ∧ 0 < Rs[grc g].B)
    (hkk : ∀ g < G, kk g ≤ nB) (hslf : ∀ x < t * nB * nB, slf x ≤ nB)
    (hnn : numR * nP ≤ lim.space) (htG : t * G ≤ lim.space)
    (hV : (numR * nP ≤ V ∧ t * G ≤ V ∧ t * nB * nB ≤ V) ∧ (∀ g < G, grc g ≤ V) ∧ (∀ x < numR * nP * nB, ybf x ≤ V) ∧
      (∀ x ∈ Ab, x ≤ V) ∧ Ab.length ≤ V ∧ (∀ x ∈ Y0, x ≤ V) ∧ Y0.length ≤ V)
    (hW : ((sr2lakrfyBw Rs lim.space V : ℕ) : ℤ) ≤ lim.word)
    (hXb : (∀ g < G, kk g ≤ X) ∧ Ab.length ≤ X ∧ Y0.length ≤ X)
    (hDK : ∀ g < G, ((sr2lakrfyDv Rs Ab k (grc g) ^ kk g : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(numR : ℤ), (nP : ℤ), ((t * G : ℕ) : ℤ), (TAB : ℤ), (PB : ℤ), (DCX : ℤ)] μ
      (sr2lkrf2T numR nP (t * G) (sr2lakrfyTe Rs X t))
      fun res μ' => res = 0 ∧
        (∀ l₁ < numR, ∀ l₂ < nP, ∀ c < t * G,
          μ' (TAB + (l₁ * nP + l₂) * (t * G) + c) =
            (sr2lakrfyFv Rs Y0 K0 Ab k slf ybf ybf grc kk G nB nP l₁ l₂ c : ℤ)) ∧
        ∀ a, Sr2lkrf2Out DCX TAB (numR * nP * (t * G)) PB a → μ' a = μ a := by
  obtain ⟨⟨hSV1, hSV3, hSV4⟩, hgV, hyV, hAb, hAbl, hY0, hY0l⟩ := hV
  have hnB1 : 1 ≤ nB := by omega
  refine sr2lkrf2_meets (f := fun l₁ l₂ c => sr2lakrfyFv Rs Y0 K0 Ab k slf ybf ybf grc kk G nB nP
    l₁ l₂ c) hp hX hE hdiv hpow hlog (by omega) hTP hD hsp hnn hsw hd ?_
  intro l₁ hl₁ l₂ hl₂ c hc ν hag h0 h1
  have hR : ∀ a, DCX + 2 ≤ a → a < TAB → ν a = μ a := fun a h1 h2 =>
    hag a ⟨by omega, Or.inr (Or.inl ⟨h1, h2⟩)⟩
  have hcg : c % G < G := Nat.mod_lt _ (by omega)
  have hcs : c / G < t := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hc
  obtain ⟨hrl, hA0, hB0⟩ := hgrc (c % G) hcg
  have hkkg := hkk (c % G) hcg
  -- the slot block
  have hslb1 : (c / G * nB + c % G + 1) * nB ≤ t * nB * nB := by
    have : c / G * nB + c % G + 1 ≤ t * nB := by nlinarith
    calc (c / G * nB + c % G + 1) * nB ≤ (t * nB) * nB := Nat.mul_le_mul_right _ this
      _ = t * nB * nB := rfl
  have hPn1 : (l₁ * nP + l₂ + 1) * nB ≤ numR * nP * nB := by
    have : l₁ * nP + l₂ + 1 ≤ numR * nP := by nlinarith
    exact Nat.mul_le_mul_right _ this
  have hslbS : (c / G * nB + c % G) * nB ≤ lim.space := by
    have : (c / G * nB + c % G) * nB ≤ (c / G * nB + c % G + 1) * nB :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hPnS : (l₁ * nP + l₂) * nB ≤ lim.space := by
    have : (l₁ * nP + l₂) * nB ≤ (l₁ * nP + l₂ + 1) * nB := Nat.mul_le_mul_right _ (by omega)
    omega
  have hl1V : l₁ ≤ V := by
    have := Nat.le_mul_of_pos_right numR (show 0 < nP by omega); omega
  have hl2V : l₂ ≤ V := by
    have := Nat.le_mul_of_pos_left nP (show 0 < numR by omega); omega
  have hcV : c ≤ V := by omega
  have htV : t ≤ V := by
    have := Nat.le_mul_of_pos_right t (show 0 < G by omega); omega
  have hnBV : nB ≤ V := by
    have h1 : nB ≤ t * nB := Nat.le_mul_of_pos_left nB (lt_of_le_of_lt (Nat.zero_le _) hcs)
    have h2 : t * nB ≤ t * nB * nB := Nat.le_mul_of_pos_right _ (show 0 < nB by omega)
    omega
  have hnPV : nP ≤ V := by
    have := Nat.le_mul_of_pos_left nP (show 0 < numR by omega); omega
  have H := sr2lakrfy_e01 (W := lim.word) (S := lim.space) (PB := PB) (D := D) (ν := ν)
    Rs Y0 K0 Ab k hk01 (nc := t * G) (OUT := TAB + (l₁ * nP + l₂) * (t * G)) (DCX := DCX)
    (i := c) (l₁ := l₁) (l₂ := l₂) (G := G) (nB := nB) (nP := nP) (GRCp := GRCp) (KKp := KKp)
    (SLp := SLp) (YBp := YBp) (r := grc (c % G)) (kk := kk (c % G)) (t := t) (V := V) (X := X)
    (slf := slf) (ybf := ybf) (kbf := ybf)
    h0 h1 (by rw [hR _ (by omega) (by omega), hm2]) (by rw [hR _ (by omega) (by omega), hm3])
    (by rw [hR _ (by omega) (by omega), hm4]) (by rw [hR _ (by omega) (by omega), hm5])
    (by rw [hR _ (by omega) (by omega), hm6]) (by rw [hR _ (by omega) (by omega), hm7])
    (by rw [hR _ (by omega) (by omega), hm8]) (by omega) (by omega) hG1 hcs hnB1
    (by rw [hR _ (by omega) (by omega), hGRC _ hcg]) (by omega)
    (by rw [hR _ (by omega) (by omega), hKK _ hcg]) (by omega) hrl hA0 hB0 hslbS hPnS
    (fun c' hc' => by
      have hx : (c / G * nB + c % G) * nB + c' < t * nB * nB := by nlinarith
      exact ⟨by rw [hR _ (by omega) (by omega), hSL _ hx], by omega,
        (hslf _ hx).trans (by omega)⟩)
    (fun c' hc' hne => by
      have hx : (c / G * nB + c % G) * nB + c' < t * nB * nB := by nlinarith
      have hsl := hslf _ hx
      unfold sr2lakrfySlv at hne ⊢
      have hy : (l₁ * nP + l₂) * nB + (slf ((c / G * nB + c % G) * nB + c') - 1) <
          numR * nP * nB := by
        have : (l₁ * nP + l₂ + 1) * nB = (l₁ * nP + l₂) * nB + nB := by ring
        omega
      exact ⟨by rw [hR _ (by omega) (by omega), hYB _ hy], by omega, hyV _ hy⟩)
    ⟨by omega, by nlinarith, hcV, hl1V, hl2V, by omega, hnBV, hnPV,
      hgV _ hcg, by omega, htV, hAb, hAbl, hY0, hY0l⟩ hW ⟨hXb.1 _ hcg, hXb.2.1, hXb.2.2⟩ (hDK _ hcg)
  exact H

set_option maxHeartbeats 8000000 in
/-- **The donor digit fill** (abu): `TAB[(l₁·numJ + l₂)·tG + c]` is the digit of donor
`(l₁, l₂)` (point `(l₁, POOL[l₂])`) at column `c`. -/
theorem sr2lakrfy_fill2 {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d D : ℕ}
    (Rs : List Sr2IncRec) (Y0 K0 Ab : List ℕ)
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakrfyE Rs Y0 K0 Ab 2)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hD : 5 + sr2lnkrexDep (sr2lakrfyE Rs Y0 K0 Ab 2) ≤ D)
    {μ : ℕ → ℤ} {numR nP numJ t G nB DCX GRCp KKp SLp YBp KBp POOLp TAB PB V X : ℕ}
    {grc kk slf ybf kbf pool : ℕ → ℕ}
    (hDG : DCX + 11 ≤ GRCp) (hGK : GRCp + G ≤ KKp) (hKS : KKp + G ≤ SLp)
    (hSY : SLp + t * nB * nB ≤ YBp) (hYK : YBp + numR * nP * nB ≤ KBp)
    (hKO : KBp + numR * nP * nB ≤ POOLp) (hOT : POOLp + numJ ≤ TAB)
    (hTP : TAB + numR * numJ * (t * G) ≤ PB) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hm2 : μ (DCX + 2) = (G : ℤ)) (hm3 : μ (DCX + 3) = (nP : ℤ)) (hm4 : μ (DCX + 4) = (nB : ℤ))
    (hm5 : μ (DCX + 5) = (GRCp : ℤ)) (hm6 : μ (DCX + 6) = (KKp : ℤ))
    (hm7 : μ (DCX + 7) = (SLp : ℤ)) (hm8 : μ (DCX + 8) = (YBp : ℤ))
    (hm9 : μ (DCX + 9) = (KBp : ℤ)) (hm10 : μ (DCX + 10) = (POOLp : ℤ))
    (hGRC : ∀ g < G, μ (GRCp + g) = (grc g : ℤ)) (hKK : ∀ g < G, μ (KKp + g) = (kk g : ℤ))
    (hSL : ∀ x < t * nB * nB, μ (SLp + x) = (slf x : ℤ))
    (hYB : ∀ x < numR * nP * nB, μ (YBp + x) = (ybf x : ℤ))
    (hKB : ∀ x < numR * nP * nB, μ (KBp + x) = (kbf x : ℤ))
    (hPO : ∀ j < numJ, μ (POOLp + j) = (pool j : ℤ)) (hpool : ∀ j < numJ, pool j < nP)
    (hG1 : 1 ≤ G) (hGB : G ≤ nB)
    (hgrc : ∀ g < G, ∃ h : grc g < Rs.length, 0 < Rs[grc g].A ∧ 0 < Rs[grc g].B)
    (hkk : ∀ g < G, kk g ≤ nB) (hslf : ∀ x < t * nB * nB, slf x ≤ nB)
    (hnn : numR * numJ ≤ lim.space) (hnP : numR * nP ≤ lim.space) (htG : t * G ≤ lim.space)
    (hV : (numR * nP ≤ V ∧ numR * numJ ≤ V ∧ t * G ≤ V ∧ t * nB * nB ≤ V) ∧ (∀ g < G, grc g ≤ V) ∧ (∀ x < numR * nP * nB, ybf x ≤ V) ∧
      (∀ x < numR * nP * nB, kbf x ≤ V) ∧
      (∀ x ∈ Ab, x ≤ V) ∧ Ab.length ≤ V ∧ (∀ x ∈ Y0, x ≤ V) ∧ Y0.length ≤ V ∧
      (∀ x ∈ K0, x ≤ V) ∧ K0.length ≤ V)
    (hab : ∀ g < G, 1 ≤ Ab.getD (grc g) 0)
    (hW : ((sr2lakrfyBw Rs lim.space V : ℕ) : ℤ) ≤ lim.word)
    (hXb : (∀ g < G, kk g ≤ X) ∧ Ab.length ≤ X ∧ Y0.length ≤ X ∧ K0.length ≤ X ∧
      (∀ x ∈ K0, x ≤ X) ∧ (∀ x ∈ Ab, x ≤ X) ∧ (∀ x < numR * nP * nB, kbf x ≤ X))
    (hDK : ∀ g < G, ((sr2lakrfyDv Rs Ab 2 (grc g) ^ kk g : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(numR : ℤ), (numJ : ℤ), ((t * G : ℕ) : ℤ), (TAB : ℤ), (PB : ℤ), (DCX : ℤ)] μ
      (sr2lkrf2T numR numJ (t * G) (sr2lakrfyTe Rs X t))
      fun res μ' => res = 0 ∧
        (∀ l₁ < numR, ∀ l₂ < numJ, ∀ c < t * G,
          μ' (TAB + (l₁ * numJ + l₂) * (t * G) + c) =
            (sr2lakrfyFv Rs Y0 K0 Ab 2 slf ybf kbf grc kk G nB nP l₁ (pool l₂) c : ℤ)) ∧
        ∀ a, Sr2lkrf2Out DCX TAB (numR * numJ * (t * G)) PB a → μ' a = μ a := by
  obtain ⟨⟨hSV1, hSV2, hSV3, hSV4⟩, hgV, hyV, hkV, hAb, hAbl, hY0, hY0l, hK0, hK0l⟩ := hV
  have hnB1 : 1 ≤ nB := by omega
  refine sr2lkrf2_meets (f := fun l₁ l₂ c => sr2lakrfyFv Rs Y0 K0 Ab 2 slf ybf kbf grc kk G nB nP
    l₁ (pool l₂) c) hp hX hE hdiv hpow hlog (by omega) hTP hD hsp hnn hsw hd ?_
  intro l₁ hl₁ l₂ hl₂ c hc ν hag h0 h1
  have hR : ∀ a, DCX + 2 ≤ a → a < TAB → ν a = μ a := fun a h1 h2 =>
    hag a ⟨by omega, Or.inr (Or.inl ⟨h1, h2⟩)⟩
  have hcg : c % G < G := Nat.mod_lt _ (by omega)
  have hcs : c / G < t := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hc
  obtain ⟨hrl, hA0, hB0⟩ := hgrc (c % G) hcg
  have hkkg := hkk (c % G) hcg
  -- the slot block
  have hslb1 : (c / G * nB + c % G + 1) * nB ≤ t * nB * nB := by
    have : c / G * nB + c % G + 1 ≤ t * nB := by nlinarith
    calc (c / G * nB + c % G + 1) * nB ≤ (t * nB) * nB := Nat.mul_le_mul_right _ this
      _ = t * nB * nB := rfl
  have hav := hpool l₂ hl₂
  have hPn1 : (l₁ * nP + pool l₂ + 1) * nB ≤ numR * nP * nB := by
    have : l₁ * nP + pool l₂ + 1 ≤ numR * nP := by nlinarith
    exact Nat.mul_le_mul_right _ this
  have hslbS : (c / G * nB + c % G) * nB ≤ lim.space := by
    have : (c / G * nB + c % G) * nB ≤ (c / G * nB + c % G + 1) * nB :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hPnS : (l₁ * nP + pool l₂) * nB ≤ lim.space := by
    have : (l₁ * nP + pool l₂) * nB ≤ (l₁ * nP + pool l₂ + 1) * nB :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hl1V : l₁ ≤ V := by
    have := Nat.le_mul_of_pos_right numR (show 0 < numJ by omega); omega
  have hl2V : l₂ ≤ V := by
    have := Nat.le_mul_of_pos_left numJ (show 0 < numR by omega); omega
  have hcV : c ≤ V := by omega
  have htV : t ≤ V := by
    have := Nat.le_mul_of_pos_right t (show 0 < G by omega); omega
  have hnBV : nB ≤ V := by
    have h1 : nB ≤ t * nB := Nat.le_mul_of_pos_left nB (lt_of_le_of_lt (Nat.zero_le _) hcs)
    have h2 : t * nB ≤ t * nB * nB := Nat.le_mul_of_pos_right _ (show 0 < nB by omega)
    omega
  have hnPV : nP ≤ V := by
    have := Nat.le_mul_of_pos_left nP (show 0 < numR by omega); omega
  have havV : pool l₂ ≤ V := by omega
  have H := sr2lakrfy_e2 (W := lim.word) (S := lim.space) (PB := PB) (D := D) (ν := ν)
    Rs Y0 K0 Ab (nc := t * G) (OUT := TAB + (l₁ * numJ + l₂) * (t * G)) (DCX := DCX)
    (i := c) (l₁ := l₁) (l₂ := l₂) (G := G) (nB := nB) (nP := nP) (GRCp := GRCp) (KKp := KKp)
    (SLp := SLp) (YBp := YBp) (KBp := KBp) (POOLp := POOLp) (av := pool l₂)
    (r := grc (c % G)) (kk := kk (c % G)) (t := t) (V := V) (X := X)
    (slf := slf) (ybf := ybf) (kbf := kbf)
    h0 h1 (by rw [hR _ (by omega) (by omega), hm2]) (by rw [hR _ (by omega) (by omega), hm3])
    (by rw [hR _ (by omega) (by omega), hm4]) (by rw [hR _ (by omega) (by omega), hm5])
    (by rw [hR _ (by omega) (by omega), hm6]) (by rw [hR _ (by omega) (by omega), hm7])
    (by rw [hR _ (by omega) (by omega), hm8]) (by rw [hR _ (by omega) (by omega), hm9])
    (by rw [hR _ (by omega) (by omega), hm10]) (by omega) (by omega)
    (by rw [hR _ (by omega) (by omega), hPO _ hl₂]) (by omega) havV hG1 hcs hnB1
    (by rw [hR _ (by omega) (by omega), hGRC _ hcg]) (by omega)
    (by rw [hR _ (by omega) (by omega), hKK _ hcg]) (by omega) hrl hA0 hB0 (hab _ hcg) hslbS hPnS
    (fun c' hc' => by
      have hx : (c / G * nB + c % G) * nB + c' < t * nB * nB := by nlinarith
      exact ⟨by rw [hR _ (by omega) (by omega), hSL _ hx], by omega,
        (hslf _ hx).trans (by omega)⟩)
    (fun c' hc' hne => by
      have hx : (c / G * nB + c % G) * nB + c' < t * nB * nB := by nlinarith
      have hsl := hslf _ hx
      unfold sr2lakrfySlv at hne ⊢
      have hy : (l₁ * nP + pool l₂) * nB + (slf ((c / G * nB + c % G) * nB + c') - 1) <
          numR * nP * nB := by
        have : (l₁ * nP + pool l₂ + 1) * nB = (l₁ * nP + pool l₂) * nB + nB := by ring
        omega
      exact ⟨by rw [hR _ (by omega) (by omega), hYB _ hy], by omega, hyV _ hy⟩)
    (fun c' hc' hne => by
      have hx : (c / G * nB + c % G) * nB + c' < t * nB * nB := by nlinarith
      have hsl := hslf _ hx
      unfold sr2lakrfySlv at hne ⊢
      have hy : (l₁ * nP + pool l₂) * nB + (slf ((c / G * nB + c % G) * nB + c') - 1) <
          numR * nP * nB := by
        have : (l₁ * nP + pool l₂ + 1) * nB = (l₁ * nP + pool l₂) * nB + nB := by ring
        omega
      exact ⟨by rw [hR _ (by omega) (by omega), hKB _ hy], by omega, hkV _ hy⟩)
    ⟨by omega, by
        have h1 : l₁ * numJ + l₂ + 1 ≤ numR * numJ := by nlinarith
        have h2 := Nat.mul_le_mul_right (t * G) h1
        have h3 : (l₁ * numJ + l₂ + 1) * (t * G) = (l₁ * numJ + l₂) * (t * G) + t * G := by ring
        omega, hcV, hl1V, hl2V, by omega, hnBV, hnPV,
      hgV _ hcg, by omega, htV, hAb, hAbl, hY0, hY0l, hK0, hK0l⟩ hW
    ⟨hXb.1 _ hcg, hXb.2.1, hXb.2.2.1, hXb.2.2.2.1, hXb.2.2.2.2.1, hXb.2.2.2.2.2.1⟩
    (fun c' hc' hne => by
      have hx : (c / G * nB + c % G) * nB + c' < t * nB * nB := by nlinarith
      have hsl := hslf _ hx
      unfold sr2lakrfySlv at hne ⊢
      have hy : (l₁ * nP + pool l₂) * nB + (slf ((c / G * nB + c % G) * nB + c') - 1) <
          numR * nP * nB := by
        have : (l₁ * nP + pool l₂ + 1) * nB = (l₁ * nP + pool l₂) * nB + nB := by ring
        omega
      exact hXb.2.2.2.2.2.2 _ hy)
    (hDK _ hcg)
  exact H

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
# W16(a) affine kind RAM, wFrame: the refined-type codes as an expression (`ModSr2LayAffineKindRamFrGe`)

Prefix `sr2lakrfg`. The expression `sr2lakrfgERC SM tys` (for the fill procedure
`sr2lakrfx_meets`, entry index `β` at level 4, context record at level 3) computes the code
`sr2lakrfgRC φ SM β = blkTy β · SM + seedCode φ β` of block `β` from the layout record (`LAY`
at `CTX[0]`) and the digits (`FR` at `CTX[1]`). The per-type constants (`nO`, `nO!`,
`2^(ap+tp)`, `seedW`) are constant tables (`sr2lakrfgTN` …) of the `nTy` types.

**`sr2lakrfg_eRC`**: value, safety and time (`Sr2lnkrexG`), time `sr2lakrfgTRC Kn Kk R`, with
`Kn ≥ nO`, `Kk ≥ 2^(ap+tp)` for all types and `R ≥ rad`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-! ## 1. Constant tables and the expression -/

section Tabs

variable (lay : Sr2lakLay)

def sr2lakrfgTN : List ℕ := (List.range lay.nTy).map fun j => (lay.tys j).nO
def sr2lakrfgTF : List ℕ := (List.range lay.nTy).map fun j => Nat.factorial (lay.tys j).nO
def sr2lakrfgTK : List ℕ := (List.range lay.nTy).map fun j => 2 ^ ((lay.tys j).ap + (lay.tys j).tp)
def sr2lakrfgTS : List ℕ := (List.range lay.nTy).map fun j => sr2lagSeedW (lay.tys j)

theorem sr2lakrfg_tab_get {f : ℕ → ℕ} {j : ℕ} (hj : j < lay.nTy) :
    ((List.range lay.nTy).map f).getD j 0 = f j := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]; simp

end Tabs

/-- The inner digit sum of a key code (levels: `FR 6`, `o 12`, `q 13`). -/
def sr2lakrfgEQ : Sr2lnkrexE :=
  mul (red .prod (v 13) (c 1) (c 272))
    (sr2lnkrexmMd 14 (ld (add (add (add (v 6) (v 12)) (c 1)) (v 13))) (c 272))

/-- The key code `KCode φ β κ` (levels: `FR 6`, `b0 8`, `nO 9`, `F 10`, `κ 11`). -/
def sr2lakrfgEKC : Sr2lnkrexE :=
  lett (add (v 8) (mul (v 11) (add (v 9) (c 1))))
    (add (sr2lnkrexmMd 13 (ld (add (v 6) (v 12))) (v 10))
      (mul (v 10) (red .sum (v 9) (c 0) sr2lakrfgEQ)))

/-- **The code of block `β`** (env `[n, OUT, PB, CTX, β]`). -/
def sr2lakrfgERC (SM : ℕ) (lay : Sr2lakLay) : Sr2lnkrexE :=
  lett (ld (add (v 3) (c 0))) <|
  lett (ld (add (v 3) (c 1))) <|
  lett (ld (add (v 5) (add (c 28) (mul (c 18) (v 4))))) <|
  lett (add (ld (add (v 5) (c 15))) (ld (add (v 5) (add (c 45) (mul (c 18) (v 4)))))) <|
  lett (tab (sr2lakrfgTN lay) (v 7)) <|
  lett (tab (sr2lakrfgTF lay) (v 7)) <|
  add (mul (v 7) (c SM))
    (red .sum (tab (sr2lakrfgTK lay) (v 7)) (c 0)
      (mul (red .prod (v 11) (c 1) (tab (sr2lakrfgTS lay) (v 7))) sr2lakrfgEKC))

/-! ## 2. Generic rules -/

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- A power `x^m` by a product loop over a body of constant value. -/
theorem sr2lakrfg_pow {env : List ℕ} {n b : Sr2lnkrexE} {m x tn tb : ℕ}
    (hn : Sr2lnkrexG W S PB D ν n env m tn) (hm : (m : ℤ) + 1 ≤ W)
    (hb : ∀ j < m, Sr2lnkrexG W S PB D ν b (env ++ [j]) x tb)
    (hW : ((x ^ m : ℕ) : ℤ) ≤ W) (hx : 1 ≤ x) :
    Sr2lnkrexG W S PB D ν (.red .prod n (.c 1) b) env (x ^ m) (10 + tn + 30 + m * (tb + 50)) := by
  have h := prod (fun _ => x) hn hm hb (fun j hj => by
    rw [prod_const, card_range]
    exact le_trans (by exact_mod_cast Nat.pow_le_pow_right hx hj) hW)
  rwa [prod_const, card_range] at h

end Sr2lnkrexG

/-! ## 3. The value of the code expression -/

section Val

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- The time bound of the key code (`Kn ≥ nO`, `R ≥ rad`). -/
def sr2lakrfgTKC (Kn R : ℕ) : ℕ := 3000 + 90 * R + Kn * (Kn * 60 + 600 + 30 * R)

/-- The time bound of the block code (`Kk ≥ 2^(ap+tp)`). -/
def sr2lakrfgTRC (Kn Kk R : ℕ) (lay : Sr2lakLay) : ℕ :=
  1000 + 60 * (lay.nTy + 1) + Kk * (Kk * (15 * (lay.nTy + 1) + 100) + sr2lakrfgTKC Kn R + 200)

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The key code.** -/
theorem sr2lakrfg_eKC {env : List ℕ} {FR β κ Kn R : ℕ} (hlen : env.length = 11)
    (h6 : env.getD 6 0 = FR) (h8 : env.getD 8 0 = sr2lagOFix lay β 0)
    (h9 : env.getD 9 0 = (lay.ty β).nO) (h10 : env.getD 10 0 = Nat.factorial (lay.ty β).nO)
    (hβ : β < lay.nB) (hκ : κ < 2 ^ ((lay.ty β).ap + (lay.ty β).tp))
    (hFR : ∀ i < sr2lagND lay, ν (FR + i) = (sr2lagD φ i : ℤ))
    (hFS : FR + sr2lagND lay ≤ PB) (hPS : PB ≤ S)
    (hrad : sr2lagRad lay ≤ R) (hKn : (lay.ty β).nO ≤ Kn)
    (hW : ((S + sr2lagNSeed (lay.ty β) + 2 * R + 2 ^ ((lay.ty β).ap + (lay.ty β).tp) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lakrfgEKC (env ++ [κ]) (sr2lagKCode φ β κ) (sr2lakrfgTKC Kn R) := by
  set nO := (lay.ty β).nO with hnO
  set F := Nat.factorial nO with hF
  set o := sr2lagOFix lay β κ with ho
  have hSW : sr2lagSeedW (lay.ty β) ≤ sr2lagNSeed (lay.ty β) := by
    unfold sr2lagNSeed
    exact Nat.le_self_pow (pow_pos (by norm_num : 0 < 2) _).ne' _
  have hpw : 272 ^ nO ≤ sr2lagSeedW (lay.ty β) := by
    unfold sr2lagSeedW; exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  have hnOs : nO + 1 ≤ sr2lagNSeed (lay.ty β) := by
    have := Nat.lt_pow_self (show 1 < 272 by norm_num) (n := nO)
    omega
  have hWn : ∀ x : ℕ, x ≤ S + sr2lagNSeed (lay.ty β) + 2 * R → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast (show x ≤ S + sr2lagNSeed (lay.ty β) + 2 * R +
      2 ^ ((lay.ty β).ap + (lay.ty β).tp) by omega)) hW
  have hND : ∀ j < sr2lagOW lay β, o + j < sr2lagND lay := fun j hj => sr2lsec_OFix_lt lay hβ hκ hj
  have hOW : sr2lagOW lay β = nO + 1 := by unfold sr2lagOW; omega
  have hND0 := hND 0 (by omega)
  have hFlt : F ≤ sr2lagSeedW (lay.ty β) := by
    unfold sr2lagSeedW; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hdig : ∀ i, sr2lagD φ i < sr2lagRad lay := fun i => by
    unfold sr2lagD; split_ifs
    · exact (φ _).isLt
    · exact Nat.pos_of_ne_zero (by unfold sr2lagRad; positivity)
  have hFpos : 1 ≤ F := Nat.factorial_pos _
  have h272 : 272 ≤ R := by
    unfold sr2lagRad at hrad; have := Nat.factorial_pos lay.nmax; nlinarith
  -- levels of `env ++ [κ]`
  set e1 := env ++ [κ] with he1
  have hl1 : e1.length = 12 := by simp [he1, hlen]
  have g6 : e1.getD 6 0 = FR := by rw [he1, sr2lnkrexm_getD_left _ (by omega)]; exact h6
  have g8 : e1.getD 8 0 = sr2lagOFix lay β 0 := by
    rw [he1, sr2lnkrexm_getD_left _ (by omega)]; exact h8
  have g9 : e1.getD 9 0 = nO := by rw [he1, sr2lnkrexm_getD_left _ (by omega)]; exact h9
  have g10 : e1.getD 10 0 = F := by rw [he1, sr2lnkrexm_getD_left _ (by omega)]; exact h10
  have g11 : e1.getD 11 0 = κ := by
    rw [he1, show (11 : ℕ) = env.length + 0 by omega, sr2lnkrexm_getD_app]; rfl
  have hOFix : sr2lagOFix lay β 0 + κ * (nO + 1) = o := by
    rw [ho]; unfold sr2lagOFix; rw [hOW.symm]; ring
  have hoS : o < S := by omega
  -- `o`
  have Go : Sr2lnkrexG W S PB D ν (add (v 8) (mul (v 11) (add (v 9) (c 1)))) e1 o (15 + (15 + (15 + 10 + 20) + 20) + 20) := by
    have a8 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 8) (by omega) g8
      (hWn _ (by omega))
    have a11 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 11) (by omega)
      g11 (hWn _ (by have : κ ≤ κ * (nO + 1) := Nat.le_mul_of_pos_right _ (by omega); omega))
    have a9 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 9) (by omega) g9
      (hWn _ (by omega))
    have a9c := Sr2lnkrexG.add a9 (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := e1) (n := 1) (hWn 1 (by omega))) (hWn _ (by omega))
    have m := Sr2lnkrexG.mul a11 a9c (hWn _ (by omega))
    have := Sr2lnkrexG.add a8 m (by rw [hOFix]; exact hWn _ (by omega))
    rwa [hOFix] at this
  -- the inner environment
  set e2 := e1 ++ [o] with he2
  have hl2 : e2.length = 13 := by simp [he2, hl1]
  have f6 : e2.getD 6 0 = FR := by rw [he2, sr2lnkrexm_getD_left _ (by omega)]; exact g6
  have f9 : e2.getD 9 0 = nO := by rw [he2, sr2lnkrexm_getD_left _ (by omega)]; exact g9
  have f10 : e2.getD 10 0 = F := by rw [he2, sr2lnkrexm_getD_left _ (by omega)]; exact g10
  have f12 : e2.getD 12 0 = o := by
    rw [he2, show (12 : ℕ) = e1.length + 0 by omega, sr2lnkrexm_getD_app]; rfl
  -- first term
  have Gd0 : Sr2lnkrexG W S PB D ν (ld (add (v 6) (v 12))) e2 (sr2lagD φ o) (15 + 15 + 20 + 15) := by
    have a := Sr2lnkrexG.add
      (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 6) (by omega) f6
        (hWn _ (by omega)))
      (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 12) (by omega) f12
        (hWn _ (by omega))) (hWn _ (by omega))
    exact Sr2lnkrexG.ldv a (by omega) (Or.inl (by omega)) (hFR o hND0)
      (hWn _ (by have := hdig o; omega))
  have Gm0 := Sr2lnkrexG.md (hℓ := hl2) Gd0
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 10)
      (by simp [hl2]) (by rw [sr2lnkrexm_getD_left _ (by omega)]; exact f10) (hWn _ (by omega)))
    hFpos (hWn _ (by have := hdig o; omega))
  -- the digit sum
  have Gq : ∀ q < nO, Sr2lnkrexG W S PB D ν sr2lakrfgEQ (e2 ++ [q])
      (272 ^ q * (sr2lagD φ (o + 1 + q) % 272)) (Kn * 60 + 500 + 30 * R) := by
    intro q hq
    set e3 := e2 ++ [q] with he3
    have hl3 : e3.length = 14 := by simp [he3, hl2]
    have k6 : e3.getD 6 0 = FR := by rw [he3, sr2lnkrexm_getD_left _ (by omega)]; exact f6
    have k12 : e3.getD 12 0 = o := by rw [he3, sr2lnkrexm_getD_left _ (by omega)]; exact f12
    have k13 : e3.getD 13 0 = q := by
      rw [he3, show (13 : ℕ) = e2.length + 0 by omega, sr2lnkrexm_getD_app]; rfl
    have hq1 : o + 1 + q < sr2lagND lay := by
      have := hND (1 + q) (by omega); omega
    have hpq : 272 ^ q ≤ 272 ^ nO := Nat.pow_le_pow_right (by norm_num) hq.le
    have Gp := Sr2lnkrexG.sr2lakrfg_pow (x := 272) (m := q)
      (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 13) (by omega) k13
        (hWn _ (by omega)))
      (by have := hWn (q + 1) (by omega); push_cast at this ⊢; linarith)
      (fun j _ => Sr2lnkrexG.c (hWn 272 (by omega)))
      (hWn _ (by omega)) (by norm_num)
    have Ga := Sr2lnkrexG.add (Sr2lnkrexG.add (Sr2lnkrexG.add
      (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 6) (by omega) k6
        (hWn _ (by omega)))
      (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 12) (by omega) k12
        (hWn _ (by omega))) (hWn _ (by omega)))
      (Sr2lnkrexG.c (hWn 1 (by omega))) (hWn _ (by omega)))
      (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 13) (by omega) k13
        (hWn _ (by omega))) (hWn (FR + o + 1 + q) (by omega))
    have hd1 := hdig (o + 1 + q)
    have Gl := Sr2lnkrexG.ldv Ga (by omega) (Or.inl (by omega))
      (by rw [show FR + o + 1 + q = FR + (o + 1 + q) by omega]; exact hFR _ hq1)
      (hWn _ (by omega))
    have Gm := Sr2lnkrexG.md (hℓ := hl3) Gl
      (Sr2lnkrexG.c (hWn 272 (by omega))) (by norm_num) (hWn _ (by omega))
    have hmv : 272 ^ q * (sr2lagD φ (o + 1 + q) % 272) ≤ 272 ^ nO := by
      have h1 : sr2lagD φ (o + 1 + q) % 272 < 272 := Nat.mod_lt _ (by norm_num)
      calc 272 ^ q * (sr2lagD φ (o + 1 + q) % 272) ≤ 272 ^ q * 272 :=
            Nat.mul_le_mul_left _ h1.le
        _ = 272 ^ (q + 1) := by ring
        _ ≤ 272 ^ nO := Nat.pow_le_pow_right (by norm_num) hq
    refine (Sr2lnkrexG.mul Gp Gm (hWn _ (by omega))).mono ?_
    have hds : srDivNatSteps (sr2lagD φ (o + 1 + q)) 272 ≤ 30 * R + 35 := by
      unfold srDivNatSteps
      have := Nat.div_le_self (sr2lagD φ (o + 1 + q)) 272
      have := hdig (o + 1 + q); omega
    have hqm : q * (10 + 50) ≤ Kn * 60 := by nlinarith
    omega
  have hsumlt : ∑ q ∈ range nO, 272 ^ q * (sr2lagD φ (o + 1 + q) % 272) < 272 ^ nO :=
    sr2lago_digits_lt _ (fun q => Nat.mod_lt _ (by norm_num)) _
  have Gs := Sr2lnkrexG.sum _ (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (k := 9) (by omega) f9 (hWn _ (by omega)))
    (by have := hWn (nO + 1) (by omega); push_cast at this ⊢; linarith) Gq (hWn _ (by omega))
  have hKC : F * (∑ q ∈ range nO, 272 ^ q * (sr2lagD φ (o + 1 + q) % 272)) < sr2lagSeedW (lay.ty β) := by
    have : F * (∑ q ∈ range nO, 272 ^ q * (sr2lagD φ (o + 1 + q) % 272) + 1) ≤ F * 272 ^ nO :=
      Nat.mul_le_mul_left _ hsumlt
    unfold sr2lagSeedW; rw [← hF, ← hnO]; nlinarith
  have Gms := Sr2lnkrexG.mul (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (k := 10) (by omega) f10 (hWn _ (by omega))) Gs (hWn _ (by omega))
  have hval : sr2lagD φ o % F + F * ∑ q ∈ range nO, 272 ^ q * (sr2lagD φ (o + 1 + q) % 272) =
      sr2lagKCode φ β κ := rfl
  have Gadd := Sr2lnkrexG.add Gm0 Gms (by rw [hval]; exact hWn _ (by
    have := sr2lag_kcode_lt φ β κ; omega))
  rw [hval] at Gadd
  refine (Sr2lnkrexG.lett Go Gadd).mono ?_
  have hds : srDivNatSteps (sr2lagD φ o) F ≤ 30 * R + 35 := by
    unfold srDivNatSteps
    have := Nat.div_le_self (sr2lagD φ o) F
    have := hdig o; omega
  have hnm : nO * (Kn * 60 + 500 + 30 * R + 50) ≤ Kn * (Kn * 60 + 600 + 30 * R) := by
    have := Nat.mul_le_mul_right (Kn * 60 + 550 + 30 * R) hKn
    nlinarith
  unfold sr2lakrfgTKC
  omega

set_option maxHeartbeats 4000000 in
/-- **The code of block `β`** (`sr2lakrfgERC`): value `sr2lakrfgRC φ SM β`. -/
theorem sr2lakrfg_eRC {SM n OUT CTX LAY FR β Kn Kk R : ℕ}
    (hC0 : ν (CTX + 0) = (LAY : ℤ)) (hC1 : ν (CTX + 1) = (FR : ℤ)) (hCP : CTX + 2 ≤ PB)
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB)
    (hFR : ∀ i < sr2lagND lay, ν (FR + i) = (sr2lagD φ i : ℤ))
    (hFS : FR + sr2lagND lay ≤ PB) (hPS : PB ≤ S) (hβ : β < lay.nB)
    (hty : lay.blkTy β < lay.nTy)
    (hSM : ∀ j < lay.nTy, sr2lagNSeed (lay.tys j) + 2 ^ ((lay.tys j).ap + (lay.tys j).tp) ≤ SM)
    (hKn : ∀ j < lay.nTy, (lay.tys j).nO ≤ Kn)
    (hKk : ∀ j < lay.nTy, 2 ^ ((lay.tys j).ap + (lay.tys j).tp) ≤ Kk)
    (hrad : sr2lagRad lay ≤ R) (hW : ((S + (lay.nTy + 1) * SM + 2 * R : ℕ) : ℤ) ≤ W)
    (hn : n ≤ S) (hOUT : OUT ≤ S) :
    Sr2lnkrexG W S PB D ν (sr2lakrfgERC SM lay) [n, OUT, PB, CTX, β] (sr2lakrfgRC φ SM β)
      (sr2lakrfgTRC Kn Kk R lay) := by
  set j := lay.blkTy β with hj
  have hty' : lay.ty β = lay.tys j := rfl
  have hSMj := hSM j hty
  have hWn : ∀ x : ℕ, x ≤ S + (lay.nTy + 1) * SM + 2 * R → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hjSM : j * SM + SM ≤ (lay.nTy + 1) * SM := by
    have := Nat.mul_le_mul_right SM (show j + 1 ≤ lay.nTy + 1 by omega); rw [Nat.add_mul, one_mul] at this
    exact this
  have hNS1 : 1 ≤ sr2lagNSeed (lay.ty β) := Nat.one_le_iff_ne_zero.2 (by
    unfold sr2lagNSeed; exact pow_ne_zero _ (sr2lag_seedW_pos _).ne')
  have hSW : sr2lagSeedW (lay.ty β) ≤ sr2lagNSeed (lay.ty β) := by
    unfold sr2lagNSeed
    exact Nat.le_self_pow (pow_pos (by norm_num : 0 < 2) _).ne' _
  have hSM1 : 1 ≤ SM := by
    have := Nat.one_le_two_pow (n := (lay.tys j).ap + (lay.tys j).tp); omega
  have hjj : j ≤ j * SM := Nat.le_mul_of_pos_right _ hSM1
  have hnT : lay.nTy + 1 ≤ (lay.nTy + 1) * SM := Nat.le_mul_of_pos_right _ hSM1
  have hSMle : SM ≤ (lay.nTy + 1) * SM := Nat.le_mul_of_pos_left _ (by omega)
  -- the reads
  set e0 : List ℕ := [n, OUT, PB, CTX, β] with he0
  have Gv : ∀ {env : List ℕ} {k x : ℕ}, k < env.length → env.getD k 0 = x →
      x ≤ S + (lay.nTy + 1) * SM + 2 * R → Sr2lnkrexG W S PB D ν (v k) env x 15 :=
    fun hk hx hb => Sr2lnkrexG.vat hk hx (hWn _ hb)
  have Gc : ∀ {env : List ℕ} {x : ℕ}, x ≤ S + (lay.nTy + 1) * SM + 2 * R →
      Sr2lnkrexG W S PB D ν (c x) env x 10 := fun hb => Sr2lnkrexG.c (hWn _ hb)
  have GLy := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (env := e0) (k := 3) (x := CTX) (by simp [he0]) (by simp [he0]) (by omega))
      (Gc (env := e0) (x := 0) (by omega)) (hWn _ (by omega))) (by omega) (Or.inl (by omega)) hC0
      (hWn _ (by omega))
  set e1 := e0 ++ [LAY] with he1
  have GF := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (env := e1) (k := 3) (x := CTX) (by simp [he1, he0]) (by simp [he1, he0])
      (by omega)) (Gc (env := e1) (x := 1) (by omega)) (hWn _ (by omega))) (by omega)
      (Or.inl (by omega)) hC1 (hWn _ (by omega))
  set e2 := e1 ++ [FR] with he2
  have hb0 : ν (LAY + (28 + 18 * β + 0)) = (((sr2lakqBlk lay β).getD 0 0 : ℕ) : ℤ) :=
    sr2lakqk_seg_blk hlay hβ (by norm_num)
  have Gj := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (env := e2) (k := 5) (x := LAY) (by simp [he2, he1, he0]) (by simp [he2, he1, he0])
      (by omega)) (Sr2lnkrexG.add (Gc (x := 28) (by omega)) (Sr2lnkrexG.mul (Gc (x := 18) (by omega))
        (Gv (env := e2) (k := 4) (x := β) (by simp [he2, he1, he0]) (by simp [he2, he1, he0]) (by omega)) (hWn _ (by omega)))
        (hWn _ (by omega))) (hWn _ (by omega))) (by omega) (Or.inl (by omega))
      (show ν (LAY + (28 + 18 * β)) = (j : ℤ) by
        have := hb0; simp only [Nat.add_zero] at this; rw [this]; rfl) (hWn _ (by omega))
  set e3 := e2 ++ [j] with he3
  have hb17 : ν (LAY + (28 + 18 * β + 17)) = (((sr2lakqBlk lay β).getD 17 0 : ℕ) : ℤ) :=
    sr2lakqk_seg_blk hlay hβ (by norm_num)
  have hh15 : ν (LAY + 15) = (((sr2lakqHdr lay).getD 15 0 : ℕ) : ℤ) :=
    sr2lakqk_seg_hdr hlay (by norm_num)
  have hND1 := sr2lsec_OFix_lt lay hβ (κ := 0) (by positivity) (j := 0) (by unfold sr2lagOW; omega)
  have hOF0 : sr2lagOffOF lay + sr2lagOFoff lay β = sr2lagOFix lay β 0 := by
    unfold sr2lagOFix; ring
  have Gb := Sr2lnkrexG.add
    (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (env := e3) (k := 5) (x := LAY) (by simp [he3, he2, he1, he0]) (by simp [he3, he2, he1, he0])
      (by omega)) (Gc (x := 15) (by omega)) (hWn _ (by omega))) (by omega) (Or.inl (by omega))
      (show ν (LAY + 15) = (sr2lagOffOF lay : ℤ) by rw [hh15]; rfl) (hWn _ (by omega)))
    (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (env := e3) (k := 5) (x := LAY) (by simp [he3, he2, he1, he0]) (by simp [he3, he2, he1, he0])
      (by omega)) (Sr2lnkrexG.add (Gc (x := 45) (by omega)) (Sr2lnkrexG.mul (Gc (x := 18) (by omega))
        (Gv (env := e3) (k := 4) (x := β) (by simp [he3, he2, he1, he0]) (by simp [he3, he2, he1, he0]) (by omega)) (hWn _ (by omega)))
        (hWn _ (by omega))) (hWn _ (by omega))) (by omega) (Or.inl (by omega))
      (show ν (LAY + (45 + 18 * β)) = (sr2lagOFoff lay β : ℤ) by
        rw [show 45 + 18 * β = 28 + 18 * β + 17 by omega, hb17]; rfl) (hWn _ (by omega)))
    (by rw [hOF0]; exact hWn _ (by omega))
  rw [hOF0] at Gb
  set e4 := e3 ++ [sr2lagOFix lay β 0] with he4
  have hnO : (sr2lakrfgTN lay).getD j 0 = (lay.ty β).nO := sr2lakrfg_tab_get lay hty
  have hFt : (sr2lakrfgTF lay).getD j 0 = Nat.factorial (lay.ty β).nO := sr2lakrfg_tab_get lay hty
  have hKt : (sr2lakrfgTK lay).getD j 0 = 2 ^ ((lay.ty β).ap + (lay.ty β).tp) :=
    sr2lakrfg_tab_get lay hty
  have hSt : (sr2lakrfgTS lay).getD j 0 = sr2lagSeedW (lay.ty β) := sr2lakrfg_tab_get lay hty
  have htabW : ∀ (f : ℕ → ℕ), (∀ j' < lay.nTy, f j' ≤ SM) →
      (∀ y ∈ (List.range lay.nTy).map f, (y : ℤ) ≤ W) ∧
        ((((List.range lay.nTy).map f).length : ℕ) : ℤ) ≤ W := by
    intro f hf
    refine ⟨fun y hy => ?_, ?_⟩
    · obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hy
      exact hWn _ (by have := hf j' (List.mem_range.1 hj'); omega)
    · simp only [List.length_map, List.length_range]
      exact hWn _ (by omega)
  have hfac : ∀ j' < lay.nTy, Nat.factorial (lay.tys j').nO ≤ SM := fun j' hj' => by
    have h1 : Nat.factorial (lay.tys j').nO ≤ sr2lagSeedW (lay.tys j') := by
      unfold sr2lagSeedW; exact Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : sr2lagSeedW (lay.tys j') ≤ sr2lagNSeed (lay.tys j') := by
      unfold sr2lagNSeed; exact Nat.le_self_pow (pow_pos (by norm_num : 0 < 2) _).ne' _
    exact (h1.trans h2).trans (le_trans (Nat.le_add_right _ _) (hSM j' hj'))
  have hnOle : ∀ j' < lay.nTy, (lay.tys j').nO ≤ SM := fun j' hj' => by
    have := hfac j' hj'; have := Nat.self_le_factorial (lay.tys j').nO; omega
  have hSWle : ∀ j' < lay.nTy, sr2lagSeedW (lay.tys j') ≤ SM := fun j' hj' => by
    have h2 : sr2lagSeedW (lay.tys j') ≤ sr2lagNSeed (lay.tys j') := by
      unfold sr2lagNSeed; exact Nat.le_self_pow (pow_pos (by norm_num : 0 < 2) _).ne' _
    exact h2.trans (le_trans (Nat.le_add_right _ _) (hSM j' hj'))
  have hKle : ∀ j' < lay.nTy, 2 ^ ((lay.tys j').ap + (lay.tys j').tp) ≤ SM := fun j' hj' =>
    le_trans (Nat.le_add_left _ _) (hSM j' hj')
  have hSMb : sr2lagNSeed (lay.ty β) + 2 ^ ((lay.ty β).ap + (lay.ty β).tp) ≤ SM := hSMj
  have hKb : 2 ^ ((lay.ty β).ap + (lay.ty β).tp) ≤ SM := hKle j hty
  have h2b := Nat.one_le_two_pow (n := (lay.ty β).ap + (lay.ty β).tp)
  have GtN := Sr2lnkrexG.tab (l := sr2lakrfgTN lay) (Gv (env := e4) (k := 7) (x := j) (by simp [he4, he3, he2, he1, he0]) (by simp [he4, he3, he2, he1, he0])
      (by omega)) (htabW _ hnOle).1 (htabW _ hnOle).2
  rw [hnO] at GtN
  set e5 := e4 ++ [(lay.ty β).nO] with he5
  have GtF := Sr2lnkrexG.tab (l := sr2lakrfgTF lay) (Gv (env := e5) (k := 7) (x := j) (by simp [he5, he4, he3, he2, he1, he0]) (by simp [he5, he4, he3, he2, he1, he0])
      (by omega)) (htabW _ hfac).1 (htabW _ hfac).2
  rw [hFt] at GtF
  set e6 := e5 ++ [Nat.factorial (lay.ty β).nO] with he6
  have hl6 : e6.length = 11 := by simp [he6, he5, he4, he3, he2, he1, he0]
  -- the sum over keys
  have Gbody : ∀ κ < 2 ^ ((lay.ty β).ap + (lay.ty β).tp), Sr2lnkrexG W S PB D ν
      (mul (red .prod (v 11) (c 1) (tab (sr2lakrfgTS lay) (v 7))) sr2lakrfgEKC) (e6 ++ [κ])
      (sr2lagSeedW (lay.ty β) ^ κ * sr2lagKCode φ β κ)
      (Kk * (15 * (lay.nTy + 1) + 100) + sr2lakrfgTKC Kn R + 150) := by
    intro κ hκ
    have hκ' : κ < SM := lt_of_lt_of_le hκ hKb
    have hpowle : sr2lagSeedW (lay.ty β) ^ κ * sr2lagSeedW (lay.ty β) ≤ sr2lagNSeed (lay.ty β) := by
      rw [← pow_succ]; unfold sr2lagNSeed
      exact Nat.pow_le_pow_right (sr2lag_seedW_pos _) hκ
    have hpow1 : sr2lagSeedW (lay.ty β) ^ κ ≤ sr2lagNSeed (lay.ty β) :=
      le_trans (Nat.le_mul_of_pos_right _ (sr2lag_seedW_pos _)) hpowle
    have Gp := Sr2lnkrexG.sr2lakrfg_pow (x := sr2lagSeedW (lay.ty β)) (m := κ)
      (Gv (env := e6 ++ [κ]) (k := 11) (by simp [hl6]) (by
        rw [show (11 : ℕ) = e6.length + 0 by omega, sr2lnkrexm_getD_app]; rfl)
        (by have := hKle j hty; omega))
      (by have := hWn (κ + 1) (by have := hKle j hty; omega); push_cast at this ⊢; linarith)
      (fun i _ => by
        have h := Sr2lnkrexG.tab (l := sr2lakrfgTS lay) (Gv (env := e6 ++ [κ] ++ [i]) (k := 7)
          (x := j) (by simp [hl6]) (by simp [he6, he5, he4, he3, he2, he1, he0]) (by omega))
          (htabW _ hSWle).1 (htabW _ hSWle).2
        rwa [hSt] at h)
      (hWn _ (by omega)) (sr2lag_seedW_pos _)
    have Gk := sr2lakrfg_eKC φ (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e6)
      (FR := FR) (β := β) (κ := κ) (Kn := Kn) (R := R) hl6
      (by simp [he6, he5, he4, he3, he2, he1, he0]) (by simp [he6, he5, he4, he3, he2, he1, he0])
      (by simp [he6, he5, he4, he3, he2, he1, he0]) (by simp [he6, he5, he4, he3, he2, he1, he0]) hβ hκ hFR hFS hPS hrad (hKn j hty)
      (hWn _ (by have := hKle j hty; omega))
    have hkc := sr2lag_kcode_lt φ β κ
    have hm : sr2lagSeedW (lay.ty β) ^ κ * sr2lagKCode φ β κ ≤ sr2lagNSeed (lay.ty β) :=
      le_trans (Nat.mul_le_mul_left _ hkc.le) hpowle
    refine (Sr2lnkrexG.mul Gp Gk (hWn _ (by omega))).mono ?_
    have hKκ : κ ≤ Kk := le_trans hκ.le (hKk j hty)
    have : κ * (15 + 15 * ((sr2lakrfgTS lay).length + 1) + 50) ≤
        Kk * (15 * (lay.nTy + 1) + 100) := by
      simp only [sr2lakrfgTS, List.length_map, List.length_range]
      nlinarith
    omega
  have Gsum := Sr2lnkrexG.sum _ (Sr2lnkrexG.tab (l := sr2lakrfgTK lay) (Gv (env := e6) (k := 7) (x := j) (by omega)
      (by simp [he6, he5, he4, he3, he2, he1, he0]) (by omega)) (htabW _ hKle).1 (htabW _ hKle).2)
    (by rw [hKt]; have := hWn (2 ^ ((lay.ty β).ap + (lay.ty β).tp) + 1)
          (by have := hKle j hty; omega); push_cast at this ⊢; linarith)
    (by rw [hKt]; exact Gbody)
    (by rw [hKt]; exact hWn _ (by have := sr2lag_seed_lt φ β; unfold sr2lagSeedCode at this; omega))
  rw [hKt] at Gsum
  have hseed : ∑ κ ∈ range (2 ^ ((lay.ty β).ap + (lay.ty β).tp)),
      sr2lagSeedW (lay.ty β) ^ κ * sr2lagKCode φ β κ = sr2lagSeedCode φ β := rfl
  rw [hseed] at Gsum
  have hsd := sr2lag_seed_lt φ β
  have Gm := Sr2lnkrexG.mul (Gv (env := e6) (k := 7) (x := j) (by omega) (by simp [he6, he5, he4, he3, he2, he1, he0])
    (by omega)) (Gc (x := SM) (by omega)) (hWn _ (by omega))
  have Gtop := Sr2lnkrexG.add Gm Gsum (hWn _ (by omega))
  have hRC : j * SM + sr2lagSeedCode φ β = sr2lakrfgRC φ SM β := rfl
  rw [hRC] at Gtop
  refine (Sr2lnkrexG.lett GLy (Sr2lnkrexG.lett GF (Sr2lnkrexG.lett Gj (Sr2lnkrexG.lett Gb
    (Sr2lnkrexG.lett GtN (Sr2lnkrexG.lett GtF Gtop)))))).mono ?_
  simp only [sr2lakrfgTN, sr2lakrfgTF, sr2lakrfgTK, List.length_map, List.length_range]
  unfold sr2lakrfgTRC
  have hKκ := hKk j hty
  have : 2 ^ ((lay.ty β).ap + (lay.ty β).tp) * (Kk * (15 * (lay.nTy + 1) + 100) +
      sr2lakrfgTKC Kn R + 150 + 50) ≤ Kk * (Kk * (15 * (lay.nTy + 1) + 100) +
      sr2lakrfgTKC Kn R + 200) := Nat.mul_le_mul_right _ hKκ
  omega

end Val

/-! ## 4. The fill of the code table -/

section Fill

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- **The code table.** The fill procedure (`sr2lakrfx_meets`) of `sr2lakrfgERC SM lay` writes
`RC[β] = sr2lakrfgRC φ SM β` for `β < nB`. The context record (`CTX[0] = LAY`, `CTX[1] = FR`),
the layout record and the digits all lie below the table. -/
theorem sr2lakrfg_rc_meets {lim : Limits} {P : Program} {p iE iDiv iPow iLog d D : ℕ}
    {SM : ℕ} (hp : P[p]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakrfgERC SM lay)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {RCp PB CTX LAY FR Kn Kk R : ℕ}
    (hC0 : μ (CTX + 0) = (LAY : ℤ)) (hC1 : μ (CTX + 1) = (FR : ℤ)) (hCP : CTX + 2 ≤ RCp)
    (hlay : Seg μ LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ RCp)
    (hFR : ∀ i < sr2lagND lay, μ (FR + i) = (sr2lagD φ i : ℤ)) (hFS : FR + sr2lagND lay ≤ RCp)
    (hRP : RCp + lay.nB ≤ PB)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hSM : ∀ j < lay.nTy, sr2lagNSeed (lay.tys j) + 2 ^ ((lay.tys j).ap + (lay.tys j).tp) ≤ SM)
    (hKn : ∀ j < lay.nTy, (lay.tys j).nO ≤ Kn)
    (hKk : ∀ j < lay.nTy, 2 ^ ((lay.tys j).ap + (lay.tys j).tp) ≤ Kk)
    (hrad : sr2lagRad lay ≤ R)
    (hW : ((lim.space + (lay.nTy + 1) * SM + 2 * R : ℕ) : ℤ) ≤ lim.word)
    (hD : 5 + sr2lnkrexDep (sr2lakrfgERC SM lay) ≤ D) (hsp : PB + D ≤ lim.space)
    (hd : d + 1 < lim.depth) :
    Meets lim P p d [(lay.nB : ℤ), (RCp : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lakrfxT lay.nB (sr2lakrfgTRC Kn Kk R lay))
      (fun _ μ' => (∀ β < lay.nB, μ' (RCp + β) = (sr2lakrfgRC φ SM β : ℤ)) ∧
        ∀ a < PB, (a < RCp ∨ RCp + lay.nB ≤ a) → μ' a = μ a) := by
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show lim.space ≤ lim.space + (lay.nTy + 1) * SM + 2 * R by omega)) hW
  have hCTX : (CTX : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show CTX ≤ lim.space by omega)) hsw
  refine sr2lakrfx_meets hp hE hdiv hpow hlog hRP hD hsp hsw hCTX hd fun β hβ ν hag => ?_
  have hlen := sr2lakqk_lay_len lay
  have hlayν : Seg ν LAY (sr2lakqLay lay) := fun i hi => by
    rw [hag _ (by omega) (Or.inl (by omega))]; exact hlay i hi
  exact sr2lakrfg_eRC φ (S := lim.space) (D := D) (n := lay.nB) (OUT := RCp)
    (by rw [hag _ (by omega) (Or.inl (by omega)), hC0])
    (by rw [hag _ (by omega) (Or.inl (by omega)), hC1]) (by omega) hlayν (by omega)
    (fun i hi => by rw [hag _ (by omega) (Or.inl (by omega)), hFR i hi]) (by omega) (by omega) hβ
    (hty β hβ) hSM hKn hKk hrad hW (by omega) (by omega)

end Fill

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
# W16(a) affine kind RAM, point data: the block of a global site (`ModSr2LayAffineKindRamFrPtsSb`)

Prefix `sr2lakptSb`. A global fixed site `s < mF` is `(β, q)` with `s = off nF β + q`
(`sr2lagFS`), an omitted site `s < mO` likewise with `nO` (`sr2lagOS`). The block is a count:

    sr2lakptSB lay f s = #{β < nB : off f (β + 1) ≤ s}

(`sr2lakpt_SB_spec`: `off f β ≤ s < off f β + f (ty β)` at `β = SB s`), so `sr2lagFS s =
(SB s, s − off nF (SB s))` (`sr2lakpt_FS_SB`) and likewise `sr2lagOS` (`sr2lakpt_OS_SB`).

The expression `sr2lakptSbE e lay f` (env `[n, OUT, PB, CTX, s]`, `CTX[0] = LAY`) computes it from
the layout record (`e` = the index of `off f β` in the block record: `1` for `nF`, `2` for `nO`)
and the constant table of `f` over the types (`sr2lakptTab`). `sr2lakptSb_meets`: the fill
(`sr2lakrfx_meets`) writes `SBT[s] = SB s` for `s < tot f`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-! ## 1. The count -/

section Count

variable (lay : Sr2lakLay)

/-- A per-type constant table. -/
def sr2lakptTab (f : Sr2lakTy → ℕ) : List ℕ := (List.range lay.nTy).map fun j => f (lay.tys j)

theorem sr2lakpt_tab_get (f : Sr2lakTy → ℕ) {j : ℕ} (hj : j < lay.nTy) :
    (sr2lakptTab lay f).getD j 0 = f (lay.tys j) := by
  unfold sr2lakptTab
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]; simp

theorem sr2lakpt_tab_len (f : Sr2lakTy → ℕ) : (sr2lakptTab lay f).length = lay.nTy := by
  simp [sr2lakptTab]

/-- The block of site `s`. -/
def sr2lakptSB (f : Sr2lakTy → ℕ) (s : ℕ) : ℕ :=
  ((range lay.nB).filter fun β => lay.off f (β + 1) ≤ s).card

theorem sr2lakpt_off_succ (f : Sr2lakTy → ℕ) (β : ℕ) :
    lay.off f (β + 1) = lay.off f β + f (lay.ty β) := by
  unfold Sr2lakLay.off; rw [sum_range_succ]

theorem sr2lakpt_off_mono (f : Sr2lakTy → ℕ) {a b : ℕ} (h : a ≤ b) : lay.off f a ≤ lay.off f b := by
  unfold Sr2lakLay.off
  exact sum_le_sum_of_subset (range_subset_range.2 h)

/-- **The block of a site.** -/
theorem sr2lakpt_SB_spec (f : Sr2lakTy → ℕ) {s : ℕ} (hs : s < lay.tot f) :
    sr2lakptSB lay f s < lay.nB ∧ lay.off f (sr2lakptSB lay f s) ≤ s ∧
      s < lay.off f (sr2lakptSB lay f s) + f (lay.ty (sr2lakptSB lay f s)) := by
  have hex : ∃ β, s < lay.off f (β + 1) := ⟨lay.nB, lt_of_lt_of_le hs
    (sr2lakpt_off_mono lay f (Nat.le_succ _))⟩
  classical
  set c := Nat.find hex with hc
  have hcs : s < lay.off f (c + 1) := Nat.find_spec hex
  have hmin : ∀ β < c, lay.off f (β + 1) ≤ s := fun β hβ => by
    have := Nat.find_min hex hβ; omega
  have hnB : 0 < lay.nB := by
    rcases Nat.eq_zero_or_pos lay.nB with h0 | h0
    · exfalso; unfold Sr2lakLay.tot Sr2lakLay.off at hs; rw [h0] at hs; simp at hs
    · exact h0
  have hcn : c < lay.nB := by
    by_contra h
    have := hmin (lay.nB - 1) (by omega)
    rw [show lay.nB - 1 + 1 = lay.nB by omega] at this
    unfold Sr2lakLay.tot at hs; omega
  have hfil : ((range lay.nB).filter fun β => lay.off f (β + 1) ≤ s) = range c := by
    ext β
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      have := sr2lakpt_off_mono lay f (show c + 1 ≤ β + 1 by omega)
      omega
    · intro h; exact ⟨by omega, hmin β h⟩
  have hSB : sr2lakptSB lay f s = c := by unfold sr2lakptSB; rw [hfil, card_range]
  rw [hSB]
  refine ⟨hcn, ?_, by rw [← sr2lakpt_off_succ]; exact hcs⟩
  rcases Nat.eq_zero_or_pos c with h0 | hpos
  · rw [h0]; unfold Sr2lakLay.off; simp
  · have := hmin (c - 1) (by omega)
    rwa [show c - 1 + 1 = c by omega] at this

theorem sr2lakpt_FS_SB {s : ℕ} (hs : s < lay.mF) :
    sr2lagFS (lay := lay) s = (sr2lakptSB lay (·.nF) s, s - lay.off (·.nF) (sr2lakptSB lay (·.nF) s)) := by
  obtain ⟨h1, h2, h3⟩ := sr2lakpt_SB_spec lay (·.nF) hs
  have := sr2lalr_fSite lay h1 (q := s - lay.off (·.nF) (sr2lakptSB lay (·.nF) s)) (by omega)
  rwa [show lay.off (·.nF) (sr2lakptSB lay (·.nF) s) + (s - lay.off (·.nF) (sr2lakptSB lay (·.nF) s))
    = s by omega] at this

theorem sr2lakpt_OS_SB {s : ℕ} (hs : s < lay.mO) :
    sr2lagOS (lay := lay) s = (sr2lakptSB lay (·.nO) s, s - lay.off (·.nO) (sr2lakptSB lay (·.nO) s)) := by
  obtain ⟨h1, h2, h3⟩ := sr2lakpt_SB_spec lay (·.nO) hs
  have := sr2lalr_oSite lay h1 (q := s - lay.off (·.nO) (sr2lakptSB lay (·.nO) s)) (by omega)
  rwa [show lay.off (·.nO) (sr2lakptSB lay (·.nO) s) + (s - lay.off (·.nO) (sr2lakptSB lay (·.nO) s))
    = s by omega] at this

theorem sr2lakpt_SB_sum (f : Sr2lakTy → ℕ) (s : ℕ) :
    ∑ β ∈ range lay.nB, (if s < lay.off f β + f (lay.ty β) then 0 else 1) = sr2lakptSB lay f s := by
  unfold sr2lakptSB
  rw [card_filter]
  refine sum_congr rfl fun β _ => ?_
  rw [sr2lakpt_off_succ]
  by_cases h : s < lay.off f β + f (lay.ty β)
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]

end Count

/-! ## 2. The expression -/

/-- Levels: `4 s`, `5 LAY`; loop index `6 β`; `7` the block record address. -/
def sr2lakptSbE (e : ℕ) (lay : Sr2lakLay) (f : Sr2lakTy → ℕ) : Sr2lnkrexE :=
  lett (ld (add (v 3) (c 0))) <|
  red .sum (ld (add (v 5) (c 0))) (c 0) <|
    lett (add (v 5) (add (c 28) (mul (c 18) (v 6)))) <|
      lt (v 4) (add (ld (add (v 7) (c e))) (tab (sr2lakptTab lay f) (ld (v 7)))) (c 0) (c 1)

/-- Time of the expression. -/
def sr2lakptSbT (nB nTy : ℕ) : ℕ := 400 + nB * (400 + 15 * nTy)

section Val

variable {lay : Sr2lakLay} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The value of the block expression.** -/
theorem sr2lakpt_sbE {e : ℕ} {f : Sr2lakTy → ℕ} {n OUT CTX LAY s K : ℕ}
    (he : e < 18) (hef : ∀ β < lay.nB, (sr2lakqBlk lay β).getD e 0 = lay.off f β)
    (hC0 : ν (CTX + 0) = (LAY : ℤ)) (hCP : CTX + 1 ≤ PB)
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hK : ∀ j < lay.nTy, f (lay.tys j) ≤ K) (hfK : lay.tot f ≤ K) (hTK : lay.nTy + 1 ≤ K)
    (hW : ((S + 2 * K : ℕ) : ℤ) ≤ W) (hn : n ≤ S) (hOUT : OUT ≤ S) (hs : s ≤ S) :
    Sr2lnkrexG W S PB D ν (sr2lakptSbE e lay f) [n, OUT, PB, CTX, s] (sr2lakptSB lay f s)
      (sr2lakptSbT lay.nB lay.nTy) := by
  have hWn : ∀ x : ℕ, x ≤ S + 2 * K → (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hW
  have hnB : lay.nB ≤ S := by omega
  have hoff : ∀ β < lay.nB, lay.off f β + f (lay.ty β) ≤ K := fun β hβ => by
    rw [← sr2lakpt_off_succ]
    exact le_trans (sr2lakpt_off_mono lay f (by omega)) hfK
  set e0 : List ℕ := [n, OUT, PB, CTX, s] with he0
  have GLy := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
      (ν := ν) (env := e0) (k := 3) (y := CTX) (by simp [he0]) (by simp [he0]) (hWn _ (by omega)))
      (Sr2lnkrexG.c (hWn 0 (by omega))) (hWn _ (by omega))) (by omega) (Or.inl (by omega)) hC0
      (hWn _ (by omega))
  set e1 := e0 ++ [LAY] with he1
  have hh0 : ν (LAY + 0) = (lay.nB : ℤ) := by
    rw [sr2lakqk_seg_hdr hlay (by norm_num)]; rfl
  have GnB := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
      (ν := ν) (env := e1) (k := 5) (y := LAY) (by simp [he1, he0]) (by simp [he1, he0])
      (hWn _ (by omega))) (Sr2lnkrexG.c (hWn 0 (by omega))) (hWn _ (by omega))) (by omega)
      (Or.inl (by omega)) hh0 (hWn _ (by omega))
  have Gbody : ∀ β < lay.nB, Sr2lnkrexG W S PB D ν
      (lett (add (v 5) (add (c 28) (mul (c 18) (v 6))))
        (lt (v 4) (add (ld (add (v 7) (c e))) (tab (sr2lakptTab lay f) (ld (v 7)))) (c 0) (c 1)))
      (e1 ++ [β]) (if s < lay.off f β + f (lay.ty β) then 0 else 1) (350 + 15 * lay.nTy) := by
    intro β hβ
    set e2 := e1 ++ [β] with he2
    have Ga := Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := e2) (k := 5) (y := LAY) (by simp [he2, he1, he0]) (by simp [he2, he1, he0])
      (hWn _ (by omega))) (Sr2lnkrexG.add (Sr2lnkrexG.c (hWn 28 (by omega)))
        (Sr2lnkrexG.mul (Sr2lnkrexG.c (hWn 18 (by omega)))
          (Sr2lnkrexG.vat (k := 6) (y := β) (by simp [he2, he1, he0]) (by simp [he2, he1, he0])
            (hWn _ (by omega))) (hWn _ (by omega))) (hWn _ (by omega))) (hWn _ (by omega))
    set e3 := e2 ++ [LAY + (28 + 18 * β)] with he3
    have hl3 : e3.length = 8 := by simp [he3, he2, he1, he0]
    have g7 : e3.getD 7 0 = LAY + (28 + 18 * β) := by
      rw [show (7 : ℕ) = e2.length + 0 by simp [he2, he1, he0], sr2lnkrexm_getD_app]; rfl
    have rE : ν (LAY + (28 + 18 * β) + e) = (lay.off f β : ℤ) := by
      rw [show LAY + (28 + 18 * β) + e = LAY + (28 + 18 * β + e) by omega,
        sr2lakqk_seg_blk hlay hβ he, hef β hβ]
    have rT : ν (LAY + (28 + 18 * β)) = (lay.blkTy β : ℤ) := by
      have := sr2lakqk_seg_blk hlay hβ (e := 0) (by norm_num)
      simp only [Nat.add_zero] at this; rw [this]; rfl
    have hoβ := hoff β hβ
    have Goff := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB)
      (D := D) (ν := ν) (env := e3) (k := 7) (by omega) g7 (hWn _ (by omega)))
      (Sr2lnkrexG.c (hWn e (by omega))) (hWn _ (by omega))) (by omega) (Or.inl (by omega)) rE
      (hWn _ (by omega))
    have hTy := hty β hβ
    have Gty := Sr2lnkrexG.ldv (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB)
      (D := D) (ν := ν) (env := e3) (k := 7) (by omega) g7 (hWn _ (by omega))) (by omega)
      (Or.inl (by omega)) rT (hWn _ (by omega))
    have Gtab := Sr2lnkrexG.tab (l := sr2lakptTab lay f) Gty
      (fun y hy => by
        unfold sr2lakptTab at hy
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
        exact hWn _ (by have := hK j (List.mem_range.1 hj); omega))
      (by rw [sr2lakpt_tab_len]; exact hWn _ (by omega))
    rw [sr2lakpt_tab_get lay f hTy] at Gtab
    have Gsum := Sr2lnkrexG.add Goff Gtab (hWn _ (by
      show lay.off f β + f (lay.ty β) ≤ _; omega))
    have Gs := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e3) (k := 4)
      (y := s) (by omega) (by simp [he3, he2, he1, he0]) (hWn _ (by omega))
    have Glt := Sr2lnkrexG.lt Gs Gsum (fun _ => Sr2lnkrexG.c (hWn 0 (by omega)))
      (fun _ => Sr2lnkrexG.c (hWn 1 (by omega)))
    refine (Sr2lnkrexG.lett Ga Glt).mono ?_
    rw [sr2lakpt_tab_len]
    simp only [max_self]
    omega
  have hnB1 : ((lay.nB : ℕ) : ℤ) + 1 ≤ W := by
    have := hWn (lay.nB + 1) (by omega); push_cast at this; exact this
  have Gs := Sr2lnkrexG.sum _ GnB hnB1 Gbody (by rw [sr2lakpt_SB_sum]; exact hWn _ (by
        have : sr2lakptSB lay f s ≤ lay.nB := by
          unfold sr2lakptSB; exact (card_filter_le _ _).trans (by simp)
        omega))
  rw [sr2lakpt_SB_sum] at Gs
  refine (Sr2lnkrexG.lett GLy Gs).mono ?_
  unfold sr2lakptSbT
  have : lay.nB * (350 + 15 * lay.nTy + 50) = lay.nB * (400 + 15 * lay.nTy) := by ring
  omega

end Val

/-! ## 3. The fill -/

section Fill

variable {lay : Sr2lakLay}

/-- **The site-block table.** `SBT[s] = SB s` for `s < tot f`; the context record (`CTX[0] =
LAY`) and the layout record lie below the table. -/
theorem sr2lakptSb_meets {lim : Limits} {P : Program} {p iE iDiv iPow iLog d D : ℕ}
    {e : ℕ} {f : Sr2lakTy → ℕ} (hp : P[p]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptSbE e lay f)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (he : e < 18) (hef : ∀ β < lay.nB, (sr2lakqBlk lay β).getD e 0 = lay.off f β)
    {μ : ℕ → ℤ} {SBT PB CTX LAY K : ℕ}
    (hC0 : μ (CTX + 0) = (LAY : ℤ)) (hCP : CTX + 1 ≤ SBT)
    (hlay : Seg μ LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ SBT)
    (hSP : SBT + lay.tot f ≤ PB)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hK : ∀ j < lay.nTy, f (lay.tys j) ≤ K) (hfK : lay.tot f ≤ K) (hTK : lay.nTy + 1 ≤ K)
    (hW : ((lim.space + 2 * K : ℕ) : ℤ) ≤ lim.word)
    (hD : 5 + sr2lnkrexDep (sr2lakptSbE e lay f) ≤ D) (hsp : PB + D ≤ lim.space)
    (hd : d + 1 < lim.depth) :
    Meets lim P p d [(lay.tot f : ℤ), (SBT : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lakrfxT (lay.tot f) (sr2lakptSbT lay.nB lay.nTy))
      (fun _ μ' => (∀ s < lay.tot f, μ' (SBT + s) = (sr2lakptSB lay f s : ℤ)) ∧
        ∀ a < PB, (a < SBT ∨ SBT + lay.tot f ≤ a) → μ' a = μ a) := by
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show lim.space ≤ lim.space + 2 * K by omega)) hW
  have hCTX : (CTX : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show CTX ≤ lim.space by omega)) hsw
  refine sr2lakrfx_meets hp hE hdiv hpow hlog hSP hD hsp hsw hCTX hd fun s hs ν hag => ?_
  have hlayν : Seg ν LAY (sr2lakqLay lay) := fun i hi => by
    have : i < 28 + 18 * lay.nB := by rwa [sr2lakqk_lay_len] at hi
    rw [hag _ (by omega) (Or.inl (by omega))]; exact hlay i hi
  exact sr2lakpt_sbE (S := lim.space) (D := D) (n := lay.tot f) (OUT := SBT) he hef
    (by rw [hag _ (by omega) (Or.inl (by omega)), hC0]) (by omega) hlayν (by omega) (by omega)
    hty hK hfK hTK hW (by omega) (by omega) (by omega)

end Fill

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
# W16(a) affine kind RAM, class tests: one step of the cross-block DP (`ModSr2LayAffineKindRamQDConv`)

Prefix `sr2lakqd`. The procedure `sr2lakqdConvBody`, args `[OLD, LEN, LAW, SP, SH, A, NEW]`
(`A : ℤ`), with `OLD[x] = F x` (`x < LEN`) and `LAW[s] = g s` (`s ≤ SP`), writes
`NEW[y] = sr2lakqdCv F g Xf LEN (SP + 1) y = Σ_{x < LEN} Σ_{s ≤ SP} [x + Xf s = y] F x g s` for
`y < LEN + 2 SH`, with `Xf s = (SH + A s).toNat` (`|A| · SP ≤ SH`), and keeps every cell outside
`[NEW, NEW + LEN + 2 SH)` (`sr2lakqdConv_meets`, time `sr2lakqdConvT`).

The DP link `sr2lakqd_law_succ_cv`: when `F = Law_j` on `[0, LEN)` and `Law_j` vanishes beyond,
`Law_{j+1} y = Cv y` for the part law `LB = sr2lakqdLB` of `lawB`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Math -/

/-- The double sum of one DP step. -/
def sr2lakqdCv (F g Xf : ℕ → ℕ) (n m y : ℕ) : ℕ :=
  ∑ x ∈ range n, ∑ s ∈ range m, if x + Xf s = y then F x * g s else 0

theorem sr2lakqd_cv_succ (F g Xf : ℕ → ℕ) (n m y : ℕ) :
    sr2lakqdCv F g Xf (n + 1) m y =
      sr2lakqdCv F g Xf n m y + ∑ s ∈ range m, if n + Xf s = y then F n * g s else 0 := by
  unfold sr2lakqdCv; rw [sum_range_succ]

theorem sr2lakqd_cv_mono (F g Xf : ℕ → ℕ) {n n' : ℕ} (h : n ≤ n') (m y : ℕ) :
    sr2lakqdCv F g Xf n m y ≤ sr2lakqdCv F g Xf n' m y := by
  unfold sr2lakqdCv
  exact sum_le_sum_of_subset (range_subset_range.2 h)


/-- A partial inner sum is at most the next outer sum. -/
theorem sr2lakqd_cv_part (F g Xf : ℕ → ℕ) (n m s0 y : ℕ) (hs0 : s0 ≤ m) :
    sr2lakqdCv F g Xf n m y + (∑ s ∈ range s0, if n + Xf s = y then F n * g s else 0) ≤
      sr2lakqdCv F g Xf (n + 1) m y := by
  rw [sr2lakqd_cv_succ]
  exact Nat.add_le_add_left (sum_le_sum_of_subset (range_subset_range.2 hs0)) _

/-- The convolution vanishes beyond the sum of the bounds of the part laws. -/
theorem sr2lakqd_law_zero (LB : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (hB : ∀ j t, B j < t → LB j t = 0) :
    ∀ j x, ∑ i ∈ range j, B i < x → sr2lakqdLaw LB j x = 0
  | 0, x, hx => by simp [sr2lakqdLaw]; omega
  | j + 1, x, hx => by
    rw [sum_range_succ] at hx
    simp only [sr2lakqdLaw]
    refine sum_eq_zero fun t ht => ?_
    rcases Nat.lt_or_ge (B j) t with h | h
    · rw [hB j t h, mul_zero]
    · rw [sr2lakqd_law_zero LB B hB j (x - t) (by omega), zero_mul]

/-- **The DP link**: one convolution step is the double sum `Cv` over the support of `Law_j`. -/
theorem sr2lakqd_law_succ_cv (LB : ℕ → ℕ → ℕ) (j n m : ℕ) (Xf g : ℕ → ℕ)
    (hLB : ∀ t, LB j t = ∑ s ∈ range m, if Xf s = t then g s else 0)
    (hz : ∀ x, n ≤ x → sr2lakqdLaw LB j x = 0) (y : ℕ) :
    sr2lakqdLaw LB (j + 1) y = sr2lakqdCv (sr2lakqdLaw LB j) g Xf n m y := by
  simp only [sr2lakqdLaw, hLB, mul_sum]
  unfold sr2lakqdCv
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  -- both sides: [Xf s ≤ y] Law_j (y − Xf s) g s
  have hl : ∑ t ∈ range (y + 1), sr2lakqdLaw LB j (y - t) * (if Xf s = t then g s else 0) =
      if Xf s ≤ y then sr2lakqdLaw LB j (y - Xf s) * g s else 0 := by
    simp only [mul_ite, mul_zero]
    rw [sum_ite_eq (range (y + 1)) (Xf s)]
    simp only [mem_range]
    split_ifs <;> first | rfl | omega
  have hr : ∑ x ∈ range n, (if x + Xf s = y then sr2lakqdLaw LB j x * g s else 0) =
      if Xf s ≤ y then sr2lakqdLaw LB j (y - Xf s) * g s else 0 := by
    have e : ∀ x ∈ range n, (if x + Xf s = y then sr2lakqdLaw LB j x * g s else 0) =
        if y - Xf s = x ∧ Xf s ≤ y then sr2lakqdLaw LB j x * g s else 0 := by
      intro x _
      by_cases h : x + Xf s = y
      · rw [if_pos h, if_pos ⟨by omega, by omega⟩]
      · rw [if_neg h, if_neg fun h' => h (by omega)]
    rw [sum_congr rfl e]
    by_cases hy : Xf s ≤ y
    · simp only [hy, and_true, if_true]
      rw [sum_ite_eq]
      simp only [mem_range]
      split_ifs with h1
      · rfl
      · rw [hz (y - Xf s) (by omega), zero_mul]
    · simp [hy]
  rw [hl, hr]

/-! ## 2. The procedure -/

/-- Zero `NEW[0 .. LEN + 2 SH)`. Locals: `0 OLD, 1 LEN, 2 LAW, 3 SP, 4 SH, 5 A, 6 NEW, 7 x, 8 s`. -/
def sr2lakqdZero : Stmt := Stmt.for 7 (v 1 +' v 4 +' v 4) (.store (v 6 +' v 7) (k 0))

/-- The inner store: `NEW[x + SH + A s] += OLD[x] · LAW[s]`. -/
def sr2lakqdStep : Stmt :=
  .store (v 6 +' v 7 +' v 4 +' v 5 *' v 8)
    (M (v 6 +' v 7 +' v 4 +' v 5 *' v 8) +' M (v 0 +' v 7) *' M (v 2 +' v 8))

/-- The inner loop over `s ≤ SP`. -/
def sr2lakqdInner : Stmt := Stmt.for 8 (v 3 +' k 1) sr2lakqdStep

/-- **One DP step**: args `[OLD, LEN, LAW, SP, SH, A, NEW]`. -/
def sr2lakqdConvBody : Stmt := sr2lakqdZero ;; Stmt.for 7 (v 1) sr2lakqdInner ;; .set 0 (k 0)

/-- Time of one DP step. -/
def sr2lakqdConvT (LEN SP SH : ℕ) : ℕ := 20 * (LEN + 2 * SH) + LEN * (40 * SP + 60) + 30

set_option maxHeartbeats 8000000 in
/-- **One DP step meets** its contract. -/
theorem sr2lakqdConv_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lakqdConvBody) (hstd : Std lim) {μ : ℕ → ℤ}
    {OLD LEN LAW SP SH NEW W : ℕ} {A : ℤ} (F g : ℕ → ℕ)
    (hF : ∀ x < LEN, μ (OLD + x) = F x) (hg : ∀ s ≤ SP, μ (LAW + s) = g s)
    (hOLD : OLD + LEN ≤ NEW) (hLAW : LAW + SP + 1 ≤ NEW)
    (hA : |A| * (SP : ℤ) ≤ (SH : ℤ))
    (hsp : NEW + LEN + 2 * SH ≤ lim.space)
    (hW : ∀ y, sr2lakqdCv F g (fun s => ((SH : ℤ) + A * s).toNat) LEN (SP + 1) y ≤ W)
    (hWw : (W : ℤ) + lim.space ≤ lim.word) :
    Meets lim P p d [(OLD : ℤ), (LEN : ℤ), (LAW : ℤ), (SP : ℤ), (SH : ℤ), A, (NEW : ℤ)] μ
      (sr2lakqdConvT LEN SP SH) fun r μ' => r = 0 ∧
        (∀ y < LEN + 2 * SH, μ' (NEW + y) =
          (sr2lakqdCv F g (fun s => ((SH : ℤ) + A * s).toNat) LEN (SP + 1) y : ℤ)) ∧
        ∀ a, (a < NEW ∨ NEW + LEN + 2 * SH ≤ a) → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lakqdConvBody sr2lakqdConvT
  have hsw := hstd.space_le
  set Xf : ℕ → ℕ := fun s => ((SH : ℤ) + A * s).toNat with hXf
  have hXv : ∀ s ≤ SP, (Xf s : ℤ) = (SH : ℤ) + A * s ∧ Xf s ≤ 2 * SH := by
    intro s hs
    have h1 : |A * (s : ℤ)| ≤ (SH : ℤ) := by
      rw [abs_mul, Nat.abs_cast]
      exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (abs_nonneg A)) hA
    rw [abs_le] at h1
    refine ⟨Int.toNat_of_nonneg (by omega), ?_⟩
    have : (Xf s : ℤ) = (SH : ℤ) + A * s := Int.toNat_of_nonneg (by omega)
    omega
  set L0 : List ℤ := [(OLD : ℤ), (LEN : ℤ), (LAW : ℤ), (SP : ℤ), (SH : ℤ), A, (NEW : ℤ)] with hL0
  -- zero loop
  refine Ends.next (17 * (LEN + 2 * SH) + 10) (Ends.forFrame (l := L0)
    (fun j μ' => (∀ y < j, μ' (NEW + y) = 0) ∧ ∀ a, (a < NEW ∨ NEW + j ≤ a) → μ' a = μ a)
    (LEN + 2 * SH) ⟨fun y hy => absurd hy (by omega), fun _ _ => rfl⟩ ?zr ?zd ?zb (by omega)
    (by simp only [Stmt.blockCost, Expr.cost]; omega)) (by omega)
  case zb => intro j μ' hj _; light_side [hL0]
  case zr =>
    rintro j μ' hj ⟨h1, h2⟩
    light_store (NEW + j) 0 using hL0
    refine ⟨rfl, fun y hy => ?_, fun a ha => ?_⟩
    · by_cases e : y = j
      · subst e; simp
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact h1 y (by omega)
    · dsimp only; rw [Function.update_of_ne (by omega)]; exact h2 a (by omega)
  case zd =>
    rintro μ1 ⟨hz1, hz2⟩
    -- the outer loop
    set n0 := LEN + 2 * SH with hn0
    let I : ℕ → (ℕ → ℤ) → Prop := fun x μ' =>
      (∀ y < n0, μ' (NEW + y) = (sr2lakqdCv F g Xf x (SP + 1) y : ℤ)) ∧
        ∀ a, (a < NEW ∨ NEW + n0 ≤ a) → μ' a = μ a
    have hI0 : I 0 μ1 := ⟨fun y hy => by rw [hz1 y hy]; simp [sr2lakqdCv], hz2⟩
    refine Ends.next (LEN * (40 * SP + 56) + 6) (Ends.forScratch (l := setLocal L0 7 n0) [8] I LEN
      (40 * SP + 48) hI0 ?or ?od ?ob (by simp [sr2lakqdInner, sr2lakqdStep, Stmt.assigns]) (by simp)
      (by omega) (by simp only [Expr.cost]; ring_nf; omega)) (by ring_nf; omega)
    case ob => intro j loc' μ' hj _; light_side [hL0]
    case od =>
      rintro loc' μ' ⟨h1, h2⟩
      refine Ends.setLast ⟨by simp, fun y hy => h1 y hy, fun a ha => h2 a (by omega)⟩ (by light_side)
        (by simp only [Expr.cost]; ring_nf; omega)
    case or =>
      rintro x loc' μ' hx ⟨h1, h2⟩
      unfold sr2lakqdInner
      set l2 := setLocal (refreshLocals (setLocal L0 7 n0) loc' [8]) 7 x with hl2
      let J : ℕ → (ℕ → ℤ) → Prop := fun s0 μ'' =>
        (∀ y < n0, μ'' (NEW + y) = (sr2lakqdCv F g Xf x (SP + 1) y : ℤ) +
          ((∑ s ∈ range s0, if x + Xf s = y then F x * g s else 0 : ℕ) : ℤ)) ∧
          ∀ a, (a < NEW ∨ NEW + n0 ≤ a) → μ'' a = μ a
      refine Ends.forFrame (l := l2) J (SP + 1) ⟨fun y hy => by simp [h1 y hy], h2⟩ ?ir ?id ?ib
        (by omega) (by simp only [sr2lakqdStep, Stmt.blockCost, Expr.cost]; omega)
      case ib => intro j μ'' hj _; light_side [hl2, hL0]
      case id =>
        rintro μ'' ⟨j1, j2⟩
        refine ⟨fun y hy => ?_, j2⟩
        dsimp only
        rw [j1 y hy, sr2lakqd_cv_succ]; push_cast; ring
      case ir =>
        rintro s μ'' hs ⟨j1, j2⟩
        obtain ⟨hXs, hX2⟩ := hXv s (by omega)
        have hy : x + Xf s < n0 := by omega
        have hFx := hF x hx
        have hgs := hg s (by omega)
        have hold : μ'' (OLD + x) = F x := by rw [j2 _ (Or.inl (by omega))]; exact hFx
        have hlaw : μ'' (LAW + s) = g s := by rw [j2 _ (Or.inl (by omega))]; exact hgs
        have hcur := j1 (x + Xf s) hy
        set cur := sr2lakqdCv F g Xf x (SP + 1) (x + Xf s) +
          ∑ s' ∈ range s, (if x + Xf s' = x + Xf s then F x * g s' else 0) with hcur_def
        have hcurle : cur + F x * g s ≤ W := by
          have h3 := sr2lakqd_cv_part F g Xf x (SP + 1) (s + 1) (x + Xf s) (by omega)
          rw [sum_range_succ, if_pos rfl] at h3
          have h4 := sr2lakqd_cv_mono F g Xf (show x + 1 ≤ LEN by omega) (SP + 1) (x + Xf s)
          have h5 := hW (x + Xf s)
          omega
        have hcur' : μ'' (NEW + (x + Xf s)) = ((cur : ℕ) : ℤ) := by
          rw [hcur, hcur_def]; push_cast; ring
        have haddr : ((NEW : ℤ) + (x : ℤ) + (SH : ℤ) + A * (s : ℤ)) = ((NEW + (x + Xf s) : ℕ) : ℤ) := by
          push_cast; rw [hXs]; ring
        have hFg : ((F x : ℤ) * (g s : ℤ)) = ((F x * g s : ℕ) : ℤ) := by push_cast; ring
        have hAs : |A * (s : ℤ)| ≤ (SH : ℤ) := by
          rw [abs_mul, Nat.abs_cast]
          exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show s ≤ SP by omega))
            (abs_nonneg A)) hA
        rw [abs_le] at hAs
        have hcW : ((cur + F x * g s : ℕ) : ℤ) + lim.space ≤ lim.word := by
          have : ((cur + F x * g s : ℕ) : ℤ) ≤ W := by exact_mod_cast hcurle
          omega
        have hFgW : ((F x * g s : ℕ) : ℤ) ≤ ((cur + F x * g s : ℕ) : ℤ) := by
          exact_mod_cast Nat.le_add_left _ _
        have hfr : setLocal l2 8 (s : ℤ) = [(OLD : ℤ), (LEN : ℤ), (LAW : ℤ), (SP : ℤ), (SH : ℤ), A,
            (NEW : ℤ), (x : ℤ), (s : ℤ)] := by simp [hl2, hL0]
        rw [hfr]
        have hld : μ'' ((NEW : ℤ) + (x : ℤ) + (SH : ℤ) + A * (s : ℤ)).toNat = ((cur : ℕ) : ℤ) := by
          rw [haddr, Int.toNat_natCast]; exact hcur'
        have hld1 : μ'' ((OLD : ℤ) + (x : ℤ)).toNat = (F x : ℤ) := by
          rw [show ((OLD : ℤ) + (x : ℤ)).toNat = OLD + x by omega]; exact hold
        have hld2 : μ'' ((LAW : ℤ) + (s : ℤ)).toNat = (g s : ℤ) := by
          rw [show ((LAW : ℤ) + (s : ℤ)).toNat = LAW + s by omega]; exact hlaw
        refine Ends.storeTo (NEW + (x + Xf s)) (((cur + F x * g s : ℕ) : ℤ)) ?_ ?_
          (by simp only [sr2lakqdStep, Stmt.blockCost, le_refl])
        swap
        · simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_succ,
            List.getD_cons_zero, hld, hld1, hld2, Limits.Addr]
          rw [hFg]
          simp only [true_and, and_true, abs_le, Nat.cast_add] at hcW ⊢
          have hO : OLD + x < lim.space := by omega
          have hL : LAW + s < lim.space := by omega
          refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, by rw [hXs]; ring⟩, ⟨⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩,
            ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, by omega⟩ <;> omega
        refine ⟨rfl, fun y hy' => ?_, fun a ha => ?_⟩
        · rw [sum_range_succ]
          by_cases e : y = x + Xf s
          · subst e
            dsimp only
            simp only [Function.update_self]
            rw [hcur_def]; push_cast; ring
          · dsimp only
            rw [Function.update_of_ne (by omega), j1 y hy', if_neg (by omega)]
            simp
        · dsimp only; rw [Function.update_of_ne (by omega)]; exact j2 a ha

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
# W16(a) affine kind RAM, class tests: the code odometer (`ModSr2LayAffineKindRamQNOdo`)

Prefix `sr2lakqn` (E4c/E4d). Light has no constant-time division, so the main loop over the
base-tuple codes `c < NTb` keeps the mixed-radix digits of `c` (radices low first, `sr2lakqbDec`)
in memory and increments them in place.

* `sr2lakqnNewD d r i`: digit `i` after the increment (`sr2lakqn_dec_succ`:
  `Dec rs (v+1) = new digits of Dec rs v`).
* `sr2lakqnIncBody`, args `[G, RS, len]`: increments the digit vector at `G` (radices at `RS`)
  (`sr2lakqnInc_meets`, time `sr2lakqnIncT len = 60 len + 20`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Math -/

/-- All digits below `i` are at their maximum (the carry reaches `i`). -/
def sr2lakqnAM (d r : ℕ → ℕ) (i : ℕ) : Prop := ∀ i' < i, ¬ d i' + 1 < r i'

instance (d r : ℕ → ℕ) (i : ℕ) : Decidable (sr2lakqnAM d r i) := by
  unfold sr2lakqnAM; infer_instance

/-- Digit `i` after the increment. -/
def sr2lakqnNewD (d r : ℕ → ℕ) (i : ℕ) : ℕ :=
  if sr2lakqnAM d r i then (if d i + 1 < r i then d i + 1 else 0) else d i

theorem sr2lakqn_am_succ (d r : ℕ → ℕ) (i : ℕ) :
    sr2lakqnAM d r (i + 1) ↔ sr2lakqnAM d r i ∧ ¬ d i + 1 < r i := by
  unfold sr2lakqnAM
  constructor
  · intro h; exact ⟨fun i' hi' => h i' (by omega), h i (by omega)⟩
  · rintro ⟨h1, h2⟩ i' hi'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | rfl
    · exact h1 i' h
    · exact h2

/-- **The increment of the decoded digits**. -/
theorem sr2lakqn_dec_succ : ∀ (rs : List ℕ) (v i : ℕ), (∀ r ∈ rs, 0 < r) → i < rs.length →
    (sr2lakqbDec rs (v + 1)).getD i 0 =
      sr2lakqnNewD (fun j => (sr2lakqbDec rs v).getD j 0) (fun j => rs.getD j 1) i
  | [], _, _, _, h => by simp at h
  | r :: rs, v, i, hpos, hi => by
    have hr : 0 < r := hpos r (by simp)
    have hrs : ∀ r ∈ rs, 0 < r := fun r' h => hpos r' (by simp [h])
    by_cases hc : v % r + 1 < r
    · have hm : (v + 1) % r = v % r + 1 := by
        rw [Nat.add_mod, Nat.one_mod_eq_one.2 (by omega)]; exact Nat.mod_eq_of_lt hc
      have hd : (v + 1) / r = v / r := by
        have h1 := Nat.div_add_mod (v + 1) r
        have h2 := Nat.div_add_mod v r
        rw [hm] at h1
        have : r * ((v + 1) / r) = r * (v / r) := by omega
        exact Nat.eq_of_mul_eq_mul_left hr this
      rcases i with _ | i
      · simp [sr2lakqbDec, sr2lakqnNewD, sr2lakqnAM, hm, hc]
      · have hnam : ¬ sr2lakqnAM (fun j => (sr2lakqbDec (r :: rs) v).getD j 0)
            (fun j => (r :: rs).getD j 1) (i + 1) := fun h => h 0 (Nat.succ_pos i) (by simpa [sr2lakqbDec])
        simp only [sr2lakqnNewD, if_neg hnam]
        simp [sr2lakqbDec, hd]
    · have hv : v + 1 = r * (v / r + 1) := by
        have h2 := Nat.div_add_mod v r
        have h3 := Nat.mod_lt v hr
        rw [mul_add]; omega
      have hm : (v + 1) % r = 0 := by rw [hv, Nat.mul_mod_right]
      have hd : (v + 1) / r = v / r + 1 := by rw [hv, Nat.mul_div_cancel_left _ hr]
      rcases i with _ | i
      · simp [sr2lakqbDec, sr2lakqnNewD, sr2lakqnAM, hm, hc]
      · simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
        have ih := sr2lakqn_dec_succ rs (v / r) i hrs hi
        have ham : sr2lakqnAM (fun j => (sr2lakqbDec (r :: rs) v).getD j 0)
            (fun j => (r :: rs).getD j 1) (i + 1) ↔
            sr2lakqnAM (fun j => (sr2lakqbDec rs (v / r)).getD j 0) (fun j => rs.getD j 1) i := by
          unfold sr2lakqnAM
          constructor
          · intro h i' hi'; simpa [sr2lakqbDec] using h (i' + 1) (by omega)
          · intro h i' hi'
            rcases i' with _ | i'
            · simpa [sr2lakqbDec] using hc
            · simpa [sr2lakqbDec] using h i' (by omega)
        have e1 : (sr2lakqbDec (r :: rs) (v + 1)).getD (i + 1) 0 =
            (sr2lakqbDec rs (v / r + 1)).getD i 0 := by simp [sr2lakqbDec, hd]
        rw [e1, ih, sr2lakqnNewD, sr2lakqnNewD]
        have e2 : (sr2lakqbDec (r :: rs) v).getD (i + 1) 0 = (sr2lakqbDec rs (v / r)).getD i 0 := by
          simp [sr2lakqbDec]
        have e3 : (r :: rs).getD (i + 1) 1 = rs.getD i 1 := by simp
        simp only [e2, e3]
        by_cases h : sr2lakqnAM (fun j => (sr2lakqbDec rs (v / r)).getD j 0) (fun j => rs.getD j 1) i
        · rw [if_pos h, if_pos (ham.2 h)]
        · rw [if_neg h, if_neg (fun h' => h (ham.1 h'))]

/-! ## 2. The procedure -/

/-- One digit. Locals: `0 G, 1 RS, 2 len, 3 i, 4 carry`. -/
def sr2lakqnIncStep : Stmt :=
  .ite (v 4 =' k 0) .skip
    (.ite (M (v 0 +' v 3) +' k 1 <' M (v 1 +' v 3))
      (.store (v 0 +' v 3) (M (v 0 +' v 3) +' k 1) ;; .set 4 (k 0))
      (.store (v 0 +' v 3) (k 0)))

/-- **The odometer increment**: args `[G, RS, len]`. -/
def sr2lakqnIncBody : Stmt :=
  .set 4 (k 1) ;; Stmt.for 3 (v 2) sr2lakqnIncStep ;; .set 0 (k 0)

/-- Time of the increment. -/
def sr2lakqnIncT (len : ℕ) : ℕ := 60 * len + 20

/-- Memory after `j` digits. -/
def sr2lakqnIncMem (μ : ℕ → ℤ) (G : ℕ) (d r : ℕ → ℕ) (j : ℕ) : ℕ → ℤ := fun a =>
  if G ≤ a ∧ a < G + j then (sr2lakqnNewD d r (a - G) : ℤ) else μ a

set_option maxHeartbeats 8000000 in
/-- **The increment meets** its contract. -/
theorem sr2lakqnInc_meets {lim : Limits} {P : Program} {p dp : ℕ}
    (hp : P[p]? = some sr2lakqnIncBody) (hstd : Std lim) {μ : ℕ → ℤ} {G RS len W : ℕ}
    (d r : ℕ → ℕ) (hd : ∀ i < len, μ (G + i) = d i) (hr : ∀ i < len, μ (RS + i) = r i)
    (hdr : ∀ i < len, d i < r i) (hrW : ∀ i < len, r i ≤ W)
    (hRG : RS + len ≤ G ∨ G + len ≤ RS)
    (hsG : G + len ≤ lim.space) (hsR : RS + len ≤ lim.space)
    (hWw : (W : ℤ) + lim.space ≤ lim.word) :
    Meets lim P p dp [(G : ℤ), (RS : ℤ), (len : ℤ)] μ (sr2lakqnIncT len) fun res μ' =>
      res = 0 ∧ μ' = sr2lakqnIncMem μ G d r len := by
  refine Meets.of_body hp ?_
  unfold sr2lakqnIncBody sr2lakqnIncT
  have hsw := hstd.space_le
  have hnW : (len : ℤ) ≤ lim.word := by
    have : (len : ℤ) ≤ lim.space := by exact_mod_cast (show len ≤ lim.space by omega)
    omega
  have hW0 : (0 : ℤ) ≤ W := by positivity
  set Lf : ℕ → ℕ → List ℤ := fun j c => [(G : ℤ), (RS : ℤ), (len : ℤ), (j : ℤ), (c : ℤ)] with hLf
  refine Ends.setThen ?_ (by simp; have := hstd.const_le; omega) (by light_time)
  refine Ends.next (len * 58 + 6) (Ends.for (fun j σ =>
      σ = ⟨frame (Lf j (if sr2lakqnAM d r j then 1 else 0)), sr2lakqnIncMem μ G d r j⟩)
      len 50 ?st ?rd ?dn ?bd hnW (by simp only [Expr.cost]; omega))
    (by simp only [Expr.cost]; omega)
  case st =>
    simp only [State.mk.injEq]
    refine ⟨?_, ?_⟩
    · funext i
      simp only [frame, Function.update_apply, hLf, setLocal]
      rcases i with _ | _ | _ | _ | _ | i <;> simp [sr2lakqnAM]
    · funext a; simp [sr2lakqnIncMem]
  case bd => rintro j σ - - rfl; simp [hLf]
  case dn =>
    rintro σ - rfl
    exact Ends.setLast ⟨by simp, rfl⟩ (by simp; omega) (by simp only [Expr.cost]; omega)
  case rd =>
    rintro j σ hj - rfl
    have hdj := hd j hj
    have hrj := hr j hj
    have hdrj := hdr j hj
    have hrWj := hrW j hj
    have hmd : sr2lakqnIncMem μ G d r j (G + j) = (d j : ℤ) := by
      simp [sr2lakqnIncMem, hdj]
    have hmr : sr2lakqnIncMem μ G d r j (RS + j) = (r j : ℤ) := by
      simp only [sr2lakqnIncMem]; rw [if_neg (by omega), hrj]
    have hmd' : sr2lakqnIncMem μ G d r j ((G : ℤ) + (j : ℤ)).toNat = (d j : ℤ) := by
      rw [show ((G : ℤ) + (j : ℤ)).toNat = G + j by omega]; exact hmd
    have hmr' : sr2lakqnIncMem μ G d r j ((RS : ℤ) + (j : ℤ)).toNat = (r j : ℤ) := by
      rw [show ((RS : ℤ) + (j : ℤ)).toNat = RS + j by omega]; exact hmr
    unfold sr2lakqnIncStep
    by_cases ham : sr2lakqnAM d r j
    · have hsafe1 : Cond.Safe lim ⟨frame (Lf j 1), sr2lakqnIncMem μ G d r j⟩
          (Light.v 4 =' k 0) := by simp [hLf]; omega
      simp only [if_pos ham]
      refine Ends.iteLast (fun hc => absurd hc (by simp [hLf])) (fun _ => ?_) hsafe1
        (by light_time)
      have hsafe2 : Cond.Safe lim ⟨frame (Lf j 1), sr2lakqnIncMem μ G d r j⟩
          (M (Light.v 0 +' Light.v 3) +' k 1 <' M (Light.v 1 +' Light.v 3)) := by
        simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, hLf, List.getD_cons_succ,
          List.getD_cons_zero, Limits.Addr, true_and, abs_le, hmd', hmr', Nat.cast_ofNat]
        constructorm* _ ∧ _ <;> first | trivial | omega
      by_cases hc : d j + 1 < r j
      · refine Ends.iteLast (fun _ => ?_) (fun hc' => absurd ?_ hc') hsafe2 (by light_time)
        · refine Ends.storeToThen (G + j) ((d j + 1 : ℕ) : ℤ) ?_ ?_ (by light_time)
          rotate_left
          · simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, hLf, List.getD_cons_succ,
              List.getD_cons_zero, Limits.Addr, true_and, abs_le, hmd', Nat.cast_ofNat]
            constructorm* _ ∧ _ <;> first | trivial | omega
          · refine Ends.set (by simp; omega) (by light_time) ?_
            have ham1 : ¬ sr2lakqnAM d r (j + 1) := fun h => ((sr2lakqn_am_succ d r j).1 h).2 hc
            refine ⟨by simp [hLf], ?_⟩
            simp only [State.mk.injEq]
            refine ⟨?_, ?_⟩
            · funext i
              simp only [frame, Function.update_apply, hLf, setLocal, Expr.val]
              rcases i with _ | _ | _ | _ | _ | i <;> simp [ham1]
            · funext a
              simp only [Function.update_apply, sr2lakqnIncMem]
              by_cases ha : a = G + j
              · subst ha
                rw [if_pos rfl, if_pos ⟨by omega, by omega⟩]
                simp [sr2lakqnNewD, ham, hc]
              · rw [if_neg ha]
                by_cases hin : G ≤ a ∧ a < G + j
                · rw [if_pos hin, if_pos ⟨hin.1, by omega⟩]
                · rw [if_neg hin, if_neg (by omega)]
        · simp only [Cond.Holds, Expr.val, Op.eval, frame, hLf, List.getD_cons_succ,
            List.getD_cons_zero, hmd', hmr', Nat.cast_ofNat]
          exact_mod_cast hc
      · refine Ends.iteLast (fun hc' => absurd hc' ?_) (fun _ => ?_) hsafe2 (by light_time)
        · simp only [Cond.Holds, Expr.val, Op.eval, frame, hLf, List.getD_cons_succ,
            List.getD_cons_zero, hmd', hmr', Nat.cast_ofNat]
          exact_mod_cast hc
        · have ham1 : sr2lakqnAM d r (j + 1) := (sr2lakqn_am_succ d r j).2 ⟨ham, hc⟩
          refine Ends.storeTo (G + j) 0 ⟨by simp [hLf], ?_⟩ ?_ (by light_time)
          rotate_left
          · simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, hLf, List.getD_cons_succ,
              List.getD_cons_zero, Limits.Addr, true_and, abs_le]
            constructorm* _ ∧ _ <;> first | trivial | omega
          simp only [State.mk.injEq]
          refine ⟨?_, ?_⟩
          · funext i
            simp only [frame, Function.update_apply, hLf]
            rcases i with _ | _ | _ | _ | _ | i <;> simp [ham1]
          · funext a
            simp only [Function.update_apply, sr2lakqnIncMem]
            by_cases ha : a = G + j
            · subst ha
              rw [if_pos rfl, if_pos ⟨by omega, by omega⟩]
              simp [sr2lakqnNewD, ham, hc]
            · rw [if_neg ha]
              by_cases hin : G ≤ a ∧ a < G + j
              · rw [if_pos hin, if_pos ⟨hin.1, by omega⟩]
              · rw [if_neg hin, if_neg (by omega)]
    · simp only [if_neg ham]
      refine Ends.iteLast (fun _ => Ends.skip ?_) (fun hc => absurd (by simp [hLf]) hc)
        (by simp [hLf]; omega) (by light_time)
      have ham1 : ¬ sr2lakqnAM d r (j + 1) := fun h => ham ((sr2lakqn_am_succ d r j).1 h).1
      refine ⟨by simp [hLf], ?_⟩
      simp only [State.mk.injEq]
      refine ⟨?_, ?_⟩
      · funext i
        simp only [frame, Function.update_apply, hLf]
        rcases i with _ | _ | _ | _ | _ | i <;> simp [ham1, ham]
      · funext a
        simp only [sr2lakqnIncMem]
        by_cases ha : a = G + j
        · subst ha
          rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩]
          simp [sr2lakqnNewD, ham, hdj]
        · by_cases hin : G ≤ a ∧ a < G + j
          · rw [if_pos hin, if_pos ⟨hin.1, by omega⟩]
          · rw [if_neg hin, if_neg (by omega)]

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
# W16(a) affine kind RAM, point data: dot products over `F₁₇` (`ModSr2LayAffineKindRamFrPtsDot`)

Prefix `sr2lakpt`. `sr2lakptDotBody`, args `[d, A, X, MT]`: with `A[l] = a l < 17`,
`X[l] = x l < 17` (`l < d`) and the residue table `MT[j] = j % 17` (`j < 289`), returns
`(Σ_{l<d} a l · x l) % 17` and keeps the memory (`sr2lakptDot_meets`, time `30 d + 20`).
`sr2lakptMtBody`, args `[MT]`, writes the residue table (`sr2lakptMt_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Math -/

/-- The running residue of a dot product. -/
def sr2lakptDotR (a x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => (sr2lakptDotR a x j + a j * x j) % 17

theorem sr2lakpt_dotR_eq (a x : ℕ → ℕ) :
    ∀ j, sr2lakptDotR a x j = (∑ l ∈ range j, a l * x l) % 17
  | 0 => rfl
  | j + 1 => by
    rw [sr2lakptDotR, sr2lakpt_dotR_eq a x j, sum_range_succ, Nat.add_mod, Nat.mod_mod,
      ← Nat.add_mod]

theorem sr2lakpt_dotR_lt (a x : ℕ → ℕ) (j : ℕ) : sr2lakptDotR a x j < 17 := by
  cases j <;> simp only [sr2lakptDotR] <;> omega

/-! ## 2. The residue table -/

/-- Args `[MT]`; counter `1`. `MT[j] := j % 17` for `j < 289`, by `MT[j] = MT[j − 17]`. -/
def sr2lakptMtBody : Stmt :=
  Stmt.for 1 (k 289)
    (.ite (.lt (v 1) (k 17)) (.store (v 0 +' v 1) (v 1))
      (.store (v 0 +' v 1) (M (v 0 +' v 1 -' k 17))))

/-- Time of the residue table. -/
def sr2lakptMtT : ℕ := 289 * 40 + 10

/-- The memory after `j` entries. -/
def sr2lakptMtM (μ : ℕ → ℤ) (MT j : ℕ) (a : ℕ) : ℤ :=
  if MT ≤ a ∧ a < MT + j then (((a - MT) % 17 : ℕ) : ℤ) else μ a

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The residue table.** -/
theorem sr2lakptMt_meets {lim : Limits} {P : Program} {p d : ℕ} (hp : P[p]? = some sr2lakptMtBody)
    {μ : ℕ → ℤ} {MT : ℕ} (hsp : MT + 289 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(MT : ℤ)] μ sr2lakptMtT
      (fun _ μ' => (∀ j < 289, μ' (MT + j) = ((j % 17 : ℕ) : ℤ)) ∧
        ∀ a, (a < MT ∨ MT + 289 ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lakptMtBody sr2lakptMtT
  have hw' : (289 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 289 ≤ lim.space)) hsw
  refine Ends.forFrame (fun j μ' => μ' = sr2lakptMtM μ MT j) 289 ?_ ?_ ?_ ?_ hw'
    (by simp only [Stmt.blockCost, Expr.cost, Cond.cost]; norm_num)
  · funext a; simp [sr2lakptMtM]
  · rintro j μ' hj rfl
    have hupd : ∀ z : ℕ, z = j % 17 →
        Function.update (sr2lakptMtM μ MT j) (MT + j) (z : ℤ) = sr2lakptMtM μ MT (j + 1) := by
      rintro z rfl
      funext a
      simp only [Function.update_apply, sr2lakptMtM]
      by_cases ha : a = MT + j
      · subst ha; rw [if_pos rfl, if_pos (by omega), show MT + j - MT = j by omega]
      · rw [if_neg ha]
        by_cases h1 : MT ≤ a ∧ a < MT + j
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
    light_if h1 h2 : j < 17
    · light_store (MT + j) (j : ℤ)
      refine ⟨by simp, ?_⟩
      exact_mod_cast hupd j (Nat.mod_eq_of_lt h1).symm
    · have hrd : sr2lakptMtM μ MT j (((MT : ℤ) + (j : ℤ) - 17).toNat) = (((j - 17) % 17 : ℕ) : ℤ) := by
        rw [show ((MT : ℤ) + (j : ℤ) - 17).toNat = MT + (j - 17) by omega]
        simp only [sr2lakptMtM]; rw [if_pos (by omega), show MT + (j - 17) - MT = j - 17 by omega]
      have hlt : (j - 17) % 17 < 17 := Nat.mod_lt _ (by norm_num)
      light_store (MT + j) ((((j - 17) % 17 : ℕ) : ℤ)) using hrd
      refine ⟨by simp, ?_⟩
      refine hupd _ ?_
      rw [show j = (j - 17) + 17 by omega, Nat.add_mod_right]; simp
  · rintro μ' rfl
    refine ⟨fun i hi => ?_, fun a ha => ?_⟩
    · simp only [sr2lakptMtM]; rw [if_pos (by omega), show MT + i - MT = i by omega]
    · simp only [sr2lakptMtM]; rw [if_neg (by omega)]
  · intro j μ' hj _
    simpa using hw'

/-! ## 3. The dot product -/

/-- Args `[d, A, X, MT]`; accumulator `4`, counter `5`. -/
def sr2lakptDotBody : Stmt :=
  .set 4 (k 0) ;;
  Stmt.for 5 (v 0) (.set 4 (M (v 3 +' v 4 +' M (v 1 +' v 5) *' M (v 2 +' v 5)))) ;;
  .set 0 (v 4)

/-- Time of the dot product. -/
def sr2lakptDotT (d : ℕ) : ℕ := 30 * d + 20

set_option maxHeartbeats 4000000 in
/-- **The dot product over `F₁₇`.** -/
theorem sr2lakptDot_meets {lim : Limits} {P : Program} {p dp : ℕ}
    (hp : P[p]? = some sr2lakptDotBody) (hstd : Std lim) {μ : ℕ → ℤ} {d A X MT : ℕ}
    (a x : ℕ → ℕ) (hA : ∀ l < d, μ (A + l) = a l) (hX : ∀ l < d, μ (X + l) = x l)
    (ha : ∀ l < d, a l < 17) (hx : ∀ l < d, x l < 17)
    (hMT : ∀ j < 289, μ (MT + j) = ((j % 17 : ℕ) : ℤ))
    (hsA : A + d ≤ lim.space) (hsX : X + d ≤ lim.space) (hsM : MT + 289 ≤ lim.space) :
    Meets lim P p dp [(d : ℤ), (A : ℤ), (X : ℤ), (MT : ℤ)] μ (sr2lakptDotT d) fun r μ' =>
      r = (((∑ l ∈ range d, a l * x l) % 17 : ℕ) : ℤ) ∧ μ' = μ := by
  refine Meets.of_body hp ?_
  unfold sr2lakptDotBody sr2lakptDotT
  have hsw := hstd.space_le
  have hcw := hstd.const_le
  set L0 : List ℤ := [(d : ℤ), (A : ℤ), (X : ℤ), (MT : ℤ)] with hL0
  let I : ℕ → State → Prop := fun c σ =>
    σ = ⟨frame (L0 ++ [(sr2lakptDotR a x c : ℤ), (c : ℤ)]), μ⟩
  refine Ends.setToThen (0 : ℤ) ?_ (by simp <;> omega) (by light_time)
  refine Ends.next (d * 24 + 6)
    (Ends.forVar I d (fun _ => 16) ?start ?round ?done ?bound
      (by have : (d : ℤ) ≤ lim.space := by exact_mod_cast (show d ≤ lim.space by omega)
          omega)
      (by simp [Expr.cost] <;> omega)) (by simp only [Expr.cost]; omega)
  case start =>
    show _ = _
    simp only [State.mk.injEq, and_true]
    rw [update_frame_setLocal]
    funext i
    simp only [hL0, setLocal, frame]
    rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [sr2lakptDotR]
  case bound =>
    rintro c σ hc - rfl
    simp [hL0, frame]
  case done =>
    rintro σ - rfl
    exact Ends.setTo ((sr2lakptDotR a x d : ℤ)) ⟨by simp [frame, hL0, sr2lakpt_dotR_eq], rfl⟩
      (by simp [frame, hL0]) (by light_time)
  case round =>
    rintro c σ hc - rfl
    have e1 := hA c hc
    have e2 := hX c hc
    have l1 := ha c hc
    have l2 := hx c hc
    have hr := sr2lakpt_dotR_lt a x c
    have hprod : a c * x c ≤ 16 * 16 := Nat.mul_le_mul (by omega) (by omega)
    have hidx : sr2lakptDotR a x c + a c * x c < 289 := by omega
    have e3 := hMT _ hidx
    have e3' : μ (((MT : ℤ) + ((sr2lakptDotR a x c : ℕ) : ℤ) + (a c : ℤ) * (x c : ℤ)).toNat) =
        ((sr2lakptDotR a x (c + 1) : ℕ) : ℤ) := by
      rw [show ((MT : ℤ) + ((sr2lakptDotR a x c : ℕ) : ℤ) + (a c : ℤ) * (x c : ℤ)).toNat =
        MT + (sr2lakptDotR a x c + a c * x c) by push_cast; omega, e3]; rfl
    have hpz : (a c : ℤ) * (x c : ℤ) ≤ 256 := by exact_mod_cast hprod
    have hpz0 : (0 : ℤ) ≤ (a c : ℤ) * (x c : ℤ) := by positivity
    refine Ends.setTo ((sr2lakptDotR a x (c + 1) : ℤ)) ?_ ?_ (by light_time)
    · refine ⟨by simp [frame, hL0], ?_⟩
      show _ = _
      simp only [State.mk.injEq, and_true]
      rw [update_frame_setLocal]
      simp [hL0]
    · simp [Expr.Gives, frame, hL0, Limits.Addr, abs_le, e1, e2, e3'] <;> omega

/-! ## 4. The code of a shifted word -/

/-- Horner from the top site: `Hr (t+1) = Hr t · 2^17 + w (m − 1 − t)`. -/
def sr2lakptHr (w : ℕ → ℕ) (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => sr2lakptHr w m t * 2 ^ 17 + w (m - 1 - t)

theorem sr2lakpt_hr_eq (w : ℕ → ℕ) (m : ℕ) :
    ∀ t ≤ m, sr2lakptHr w m t = ∑ u ∈ range t, w (m - t + u) * 2 ^ (17 * u)
  | 0, _ => rfl
  | t + 1, ht => by
    rw [sr2lakptHr, sr2lakpt_hr_eq w m t (by omega), sum_range_succ' _ t, sum_mul]
    have e1 : ∀ u ∈ range t, w (m - t + u) * 2 ^ (17 * u) * 2 ^ 17 =
        w (m - (t + 1) + (u + 1)) * 2 ^ (17 * (u + 1)) := fun u _ => by
      rw [show m - (t + 1) + (u + 1) = m - t + u by omega, mul_assoc, ← pow_add]
      ring_nf
    rw [sum_congr rfl e1, show m - (t + 1) + 0 = m - 1 - t by omega]
    simp

theorem sr2lakpt_hr_lt (w : ℕ → ℕ) (m : ℕ) (hw : ∀ s < m, w s < 2 ^ 17) :
    ∀ t ≤ m, sr2lakptHr w m t < 2 ^ (17 * t)
  | 0, _ => by simp [sr2lakptHr]
  | t + 1, ht => by
    have ih := sr2lakpt_hr_lt w m hw t (by omega)
    have h1 := hw (m - 1 - t) (by omega)
    rw [sr2lakptHr, show 17 * (t + 1) = 17 * t + 17 by ring, pow_add]
    have : sr2lakptHr w m t + 1 ≤ 2 ^ (17 * t) := ih
    nlinarith

theorem sr2lakpt_hr_full (w : ℕ → ℕ) (m : ℕ) :
    sr2lakptHr w m m = ∑ s ∈ range m, w s * 2 ^ (17 * s) := by
  rw [sr2lakpt_hr_eq w m m le_rfl]; simp

/-- The shifted site number `RotE (dot_s · 2^17 + dec s)` of site `s`. -/
def sr2lakptScW (d : ℕ) (mat : ℕ → ℕ → ℕ) (x dec : ℕ → ℕ) (s : ℕ) : ℕ :=
  sr2lakptRotE (((∑ l ∈ range d, mat s l * x l) % 17) * 2 ^ 17 + dec s)

/-- Args `[m, d, MAT, XD, DEC, ROT, MT]`; accumulator `7`, counter `8`, dot `9`, row address `10`.
Returns `Σ_{s<m} RotE (((MAT_s · XD) % 17) · 2^17 + DEC[s]) · 2^{17 s}`. -/
def sr2lakptCodeBody (iDot : ℕ) : Stmt :=
  .set 7 (k 0) ;; .set 10 (v 2 +' v 0 *' v 1) ;;
  Stmt.for 8 (v 0)
    (.set 10 (v 10 -' v 1) ;;
     .call iDot [v 1, v 10, v 3, v 6] 9 ;;
     .set 7 (v 7 *' k (2 ^ 17) +' M (v 5 +' v 9 *' k (2 ^ 17) +' M (v 4 +' v 0 -' v 8 -' k 1)))) ;;
  .set 0 (v 7)

/-- Time of the code procedure. -/
def sr2lakptCodeT (m d : ℕ) : ℕ := m * (30 * d + 80) + 40

set_option maxHeartbeats 8000000 in
/-- **The code of a shifted word.** -/
theorem sr2lakptCode_meets {lim : Limits} {P : Program} {p iDot dp : ℕ}
    (hp : P[p]? = some (sr2lakptCodeBody iDot)) (hdot : P[iDot]? = some sr2lakptDotBody)
    (hstd : Std lim) (hdp : dp + 1 ≤ lim.depth) {μ : ℕ → ℤ} {m d MAT XD DEC ROT MT : ℕ}
    (mat : ℕ → ℕ → ℕ) (x dec : ℕ → ℕ)
    (hMAT : ∀ s < m, ∀ l < d, μ (MAT + s * d + l) = mat s l) (hX : ∀ l < d, μ (XD + l) = x l)
    (hmat : ∀ s < m, ∀ l < d, mat s l < 17) (hx : ∀ l < d, x l < 17)
    (hD : ∀ s < m, μ (DEC + s) = dec s) (hdec : ∀ s < m, dec s < 2 ^ 17)
    (hR : ∀ i < 17 * 2 ^ 17, μ (ROT + i) = sr2lakptRotE i)
    (hMT : ∀ j < 289, μ (MT + j) = ((j % 17 : ℕ) : ℤ))
    (hsA : MAT + m * d ≤ lim.space) (hsX : XD + d ≤ lim.space) (hsD : DEC + m ≤ lim.space)
    (hsR : ROT + 17 * 2 ^ 17 ≤ lim.space) (hsM : MT + 289 ≤ lim.space)
    (hW : ((2 ^ (17 * m) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p dp [(m : ℤ), (d : ℤ), (MAT : ℤ), (XD : ℤ), (DEC : ℤ), (ROT : ℤ), (MT : ℤ)] μ
      (sr2lakptCodeT m d) fun r μ' =>
      r = ((∑ s ∈ range m, sr2lakptScW d mat x dec s * 2 ^ (17 * s) : ℕ) : ℤ) ∧ μ' = μ := by
  refine Meets.of_body hp ?_
  unfold sr2lakptCodeBody sr2lakptCodeT
  have hsw := hstd.space_le
  have hcw := hstd.const_le
  set w : ℕ → ℕ := sr2lakptScW d mat x dec with hw
  have hwlt : ∀ s < m, w s < 2 ^ 17 := fun s _ => sr2lakpt_rotE_lt _
  have hpm : 1 ≤ 2 ^ (17 * m) := Nat.one_le_two_pow
  set L0 : List ℤ := [(m : ℤ), (d : ℤ), (MAT : ℤ), (XD : ℤ), (DEC : ℤ), (ROT : ℤ), (MT : ℤ)]
    with hL0
  let I : ℕ → State → Prop := fun c σ => ∃ z : ℤ,
    σ = ⟨frame (L0 ++ [(sr2lakptHr w m c : ℤ), (c : ℤ), z, ((MAT + (m - c) * d : ℕ) : ℤ)]), μ⟩
  have hmd : (m : ℤ) * (d : ℤ) ≤ lim.space := by
    have : m * d ≤ lim.space := by omega
    exact_mod_cast this
  refine Ends.setToThen (0 : ℤ) ?_ (by simp <;> omega) (by light_time)
  have hmd0 : (0 : ℤ) ≤ (m : ℤ) * (d : ℤ) := by positivity
  refine Ends.setToThen ((MAT + m * d : ℕ) : ℤ) ?_ (by
    simp [hL0, abs_le, -abs_mul]; omega) (by light_time)
  have hmono : m * (30 * d + 73) ≤ m * (30 * d + 80) := Nat.mul_le_mul_left _ (by omega)
  refine Ends.next (m * (30 * d + 73) + 6)
    (Ends.forVar I m (fun _ => 30 * d + 65) ?start ?round ?done ?bound
      (by have : (m : ℤ) ≤ lim.space := by exact_mod_cast (show m ≤ lim.space by omega)
          omega)
      (by simp only [Expr.cost, sum_const, card_range, smul_eq_mul]; ring_nf; omega))
    (by simp only [Expr.cost]; omega)
  case start =>
    refine ⟨0, ?_⟩
    simp only [State.mk.injEq, and_true]
    try rw [update_frame_setLocal]
    funext i
    simp only [hL0, setLocal, frame]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [sr2lakptHr]
  case bound =>
    rintro c σ hc - ⟨z, rfl⟩
    simp [hL0, frame]
  case done =>
    rintro σ - ⟨z, rfl⟩
    have hlt := sr2lakpt_hr_lt w m hwlt m le_rfl
    exact Ends.setTo ((sr2lakptHr w m m : ℤ)) ⟨by
      simp [frame, hL0, sr2lakpt_hr_full], rfl⟩ (by simp [frame, hL0]) (by light_time)
  case round =>
    rintro c σ hc - ⟨z, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = m - 1 - c := ⟨_, rfl⟩
    have hms : m - c = s + 1 := by omega
    have hra : MAT + (m - c) * d = MAT + s * d + d := by rw [hms]; ring
    have hsd : s * d + d ≤ m * d := by
      have : (s + 1) * d ≤ m * d := Nat.mul_le_mul_right _ (by omega)
      linarith
    have hsdZ : (s : ℤ) * (d : ℤ) + (d : ℤ) ≤ (m : ℤ) * (d : ℤ) := by exact_mod_cast hsd
    have hsd0 : (0 : ℤ) ≤ (s : ℤ) * (d : ℤ) := by positivity
    rw [hra]
    refine Ends.setToThen ((MAT + s * d : ℕ) : ℤ) ?_ (by
      simp [frame, hL0, abs_le, -abs_mul]; omega) (by light_time)
    have hfact := sr2lakptDot_meets (lim := lim) (P := P) (dp := dp + 1) hdot hstd
      (μ := μ) (d := d) (A := MAT + s * d) (X := XD) (MT := MT) (mat s) x
      (fun l hl => hMAT s (by omega) l hl) hX
      (fun l hl => hmat s (by omega) l hl) hx hMT (by linarith) hsX hsM
    light_call hfact using sr2lakptDotT, hL0 with r μ1 ⟨rfl, hμ1⟩
    subst μ1
    have hdl := hdec s (by omega)
    have hdv := hD s (by omega)
    set e := (∑ l ∈ range d, mat s l * x l) % 17 with he
    have hel : e < 17 := Nat.mod_lt _ (by norm_num)
    have hidx : e * 2 ^ 17 + dec s < 17 * 2 ^ 17 := by omega
    have hrv := hR _ hidx
    have hws : w s = sr2lakptRotE (e * 2 ^ 17 + dec s) := rfl
    have hhlt := sr2lakpt_hr_lt w m hwlt c (by omega)
    have hnext : sr2lakptHr w m (c + 1) = sr2lakptHr w m c * 2 ^ 17 + w s := by
      rw [sr2lakptHr, hs]
    have hbig : sr2lakptHr w m (c + 1) < 2 ^ (17 * m) := by
      have := sr2lakpt_hr_lt w m hwlt (c + 1) (by omega)
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hwl := hwlt s (by omega)
    have rd1 : μ (((DEC : ℤ) + (m : ℤ) - (c : ℤ) - 1).toNat) = (dec s : ℤ) := by
      rw [show ((DEC : ℤ) + (m : ℤ) - (c : ℤ) - 1).toNat = DEC + s by omega, hdv]
    have rd2 : μ (((ROT : ℤ) + (e : ℤ) * 131072 + (dec s : ℤ)).toNat) = (w s : ℤ) := by
      rw [show ((ROT : ℤ) + (e : ℤ) * 131072 + (dec s : ℤ)).toNat = ROT + (e * 2 ^ 17 + dec s) by
        push_cast; omega, hrv, hws]
    have hnz : ((sr2lakptHr w m (c + 1) : ℕ) : ℤ) =
        ((sr2lakptHr w m c : ℕ) : ℤ) * 131072 + (w s : ℤ) := by
      rw [hnext]; push_cast; ring
    have hbz : ((sr2lakptHr w m (c + 1) : ℕ) : ℤ) ≤ lim.word := by
      have : ((sr2lakptHr w m (c + 1) : ℕ) : ℤ) < ((2 ^ (17 * m) : ℕ) : ℤ) := by exact_mod_cast hbig
      omega
    have hez : (e : ℤ) * 131072 ≤ 16 * 131072 := by
      have : (e : ℤ) ≤ 16 := by exact_mod_cast (show e ≤ 16 by omega)
      omega
    have rd1' : μ (DEC + m - c - 1) = (dec s : ℤ) := by
      rw [show DEC + m - c - 1 = DEC + s by omega, hdv]
    light_set ((sr2lakptHr w m (c + 1) : ℕ) : ℤ) using rd1, rd1', rd2, hnz, hL0, sr2lakptDotT
    refine ⟨by simp [hL0], (e : ℤ), ?_⟩
    simp only [State.mk.injEq, and_true]
    funext i
    simp only [hL0, setLocal, frame, Function.update_apply]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      simp [show MAT + (m - (c + 1)) * d = MAT + s * d by rw [show m - (c + 1) = s by omega]]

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
# W16(a) affine kind RAM, point data: memory views, fills, digits (`ModSr2LayAffineKindRamFrPtsFill`)

Prefix `sr2lakpt`.
* `sr2lakptPut μ A n f`: the memory `μ` with `f 0, …, f (n−1)` at `A, …, A+n−1`.
* `sr2lakptFillBody`, args `[n, A, x]`: `A[l] := x` for `l < n` (`sr2lakptFill_meets`, the final
  memory is `sr2lakptPut μ A n (fun _ => x)`).
* `sr2lakpt_dec_rep`: the odometer digits in a uniform radix `R` are `t / R^l % R`.
* Best-so-far scans: `sr2lakptBest g NC t`, `sr2lakptArgB g NC t` (first strict minimum).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Memory views -/

/-- The memory `μ` with `f l` at `A + l` for `l < n`. -/
def sr2lakptPut (μ : ℕ → ℤ) (A n : ℕ) (f : ℕ → ℤ) : ℕ → ℤ := fun a =>
  if A ≤ a ∧ a < A + n then f (a - A) else μ a

theorem sr2lakpt_put_in (μ : ℕ → ℤ) (A n : ℕ) (f : ℕ → ℤ) {l : ℕ} (hl : l < n) :
    sr2lakptPut μ A n f (A + l) = f l := by
  simp only [sr2lakptPut]; rw [if_pos (by omega), show A + l - A = l by omega]

theorem sr2lakpt_put_out (μ : ℕ → ℤ) (A n : ℕ) (f : ℕ → ℤ) {a : ℕ} (ha : a < A ∨ A + n ≤ a) :
    sr2lakptPut μ A n f a = μ a := by
  simp only [sr2lakptPut]; rw [if_neg (by omega)]

theorem sr2lakpt_put_zero (μ : ℕ → ℤ) (A : ℕ) (f : ℕ → ℤ) : sr2lakptPut μ A 0 f = μ := by
  funext a; simp only [sr2lakptPut]; rw [if_neg (by omega)]

theorem sr2lakpt_put_succ (μ : ℕ → ℤ) (A j : ℕ) (f : ℕ → ℤ) :
    Function.update (sr2lakptPut μ A j f) (A + j) (f j) = sr2lakptPut μ A (j + 1) f := by
  funext a
  simp only [Function.update_apply, sr2lakptPut]
  by_cases ha : a = A + j
  · subst ha; rw [if_pos rfl, if_pos (by omega), show A + j - A = j by omega]
  · rw [if_neg ha]
    by_cases h1 : A ≤ a ∧ a < A + j
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

theorem sr2lakpt_incMem_eq (μ : ℕ → ℤ) (G : ℕ) (d r : ℕ → ℕ) (n : ℕ) :
    sr2lakqnIncMem μ G d r n = sr2lakptPut μ G n fun i => (sr2lakqnNewD d r i : ℤ) := rfl

/-! ## 2. Fill -/

/-- Args `[n, A, x]`; counter `3`. `A[l] := x` for `l < n`. Returns 0. -/
def sr2lakptFillBody : Stmt :=
  Stmt.for 3 (v 0) (.store (v 1 +' v 3) (v 2)) ;; .set 0 (k 0)

/-- Time of the fill. -/
def sr2lakptFillT (n : ℕ) : ℕ := 20 * n + 10

set_option maxHeartbeats 4000000 in
/-- **The fill.** -/
theorem sr2lakptFill_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lakptFillBody) (hstd : Std lim) {μ : ℕ → ℤ} {n A : ℕ} {x : ℤ}
    (hs : A + n ≤ lim.space) (hx : |x| ≤ lim.word) :
    Meets lim P p d [(n : ℤ), (A : ℤ), x] μ (sr2lakptFillT n) fun r μ' =>
      r = 0 ∧ μ' = sr2lakptPut μ A n fun _ => x := by
  refine Meets.of_body hp ?_
  unfold sr2lakptFillBody sr2lakptFillT
  have hsw := hstd.space_le
  set L0 : List ℤ := [(n : ℤ), (A : ℤ), x] with hL0
  let I : ℕ → State → Prop := fun c σ =>
    σ = ⟨frame (L0 ++ [(c : ℤ)]), sr2lakptPut μ A c fun _ => x⟩
  refine Ends.next (n * 16 + 6)
    (Ends.forVar I n (fun _ => 8) ?start ?round ?done ?bound (by
      have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
      omega) (by simp [Expr.cost] <;> omega)) (by omega)
  case start =>
    show _ = _
    simp only [State.mk.injEq, sr2lakpt_put_zero, and_true]
    rw [update_frame_setLocal]
    funext i
    simp only [hL0, setLocal, frame]
    rcases i with _ | _ | _ | _ | i <;> simp
  case bound =>
    rintro c σ hc - rfl
    simp [hL0, frame]
  case done =>
    rintro σ - rfl
    exact Ends.setLast ⟨rfl, rfl⟩ (by simp; have := hstd.const_le; omega)
      (by simp only [Expr.cost]; omega)
  case round =>
    rintro c σ hc - rfl
    have hx' := abs_le.mp hx
    refine Ends.storeTo (A + c) x ?_ (by light_side [hL0]) (by light_time)
    refine ⟨by simp [hL0], ?_⟩
    show _ = _
    simp only [State.mk.injEq]
    refine ⟨?_, sr2lakpt_put_succ μ A c (fun _ => x)⟩
    rw [update_frame_setLocal]
    simp [hL0]

/-! ## 3. Odometer digits in a uniform radix -/

theorem sr2lakpt_dec_rep (R : ℕ) :
    ∀ (d t l : ℕ), l < d → (sr2lakqbDec (List.replicate d R) t).getD l 0 = t / R ^ l % R
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | d + 1, t, 0, _ => by simp [sr2lakqbDec, List.replicate_succ]
  | d + 1, t, l + 1, h => by
    rw [List.replicate_succ]
    simp only [sr2lakqbDec, List.getD_cons_succ]
    rw [sr2lakpt_dec_rep R d (t / R) l (by omega), Nat.div_div_eq_div_mul, pow_succ, mul_comm (R ^ l)]

theorem sr2lakpt_newD_congr {d d' r r' : ℕ → ℕ} {l : ℕ} (hd : ∀ j ≤ l, d j = d' j)
    (hr : ∀ j ≤ l, r j = r' j) : sr2lakqnNewD d r l = sr2lakqnNewD d' r' l := by
  have ham : sr2lakqnAM d r l ↔ sr2lakqnAM d' r' l := by
    unfold sr2lakqnAM
    constructor
    · intro h i hi; rw [← hd i hi.le, ← hr i hi.le]; exact h i hi
    · intro h i hi; rw [hd i hi.le, hr i hi.le]; exact h i hi
  unfold sr2lakqnNewD
  by_cases h : sr2lakqnAM d r l
  · rw [if_pos h, if_pos (ham.1 h), hd l le_rfl, hr l le_rfl]
  · rw [if_neg h, if_neg (fun h' => h (ham.2 h')), hd l le_rfl]

/-- The increment of a uniform-radix odometer: new digit `l` is digit `l` of `t + 1`. -/
theorem sr2lakpt_inc_rep {R : ℕ} (hR : 0 < R) {d t l : ℕ} (hl : l < d) :
    sr2lakqnNewD (fun j => t / R ^ j % R) (fun _ => R) l = (t + 1) / R ^ l % R := by
  have h1 := sr2lakqn_dec_succ (List.replicate d R) t l (by simp [hR])
    (by simpa using hl)
  rw [sr2lakpt_dec_rep R d (t + 1) l hl] at h1
  rw [h1]
  refine sr2lakpt_newD_congr (fun j hj => (sr2lakpt_dec_rep R d t j (by omega)).symm)
    (fun j hj => ?_)
  rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp

/-! ## 4. First strict minimum of a scan -/

section Best

variable (g : ℕ → ℕ) (NC : ℕ)

/-- The best value after `t` candidates (`NC` before the first). -/
def sr2lakptBest : ℕ → ℕ
  | 0 => NC
  | t + 1 => if g t < sr2lakptBest t then g t else sr2lakptBest t

/-- The first candidate with the best value. -/
def sr2lakptArgB : ℕ → ℕ
  | 0 => 0
  | t + 1 => if g t < sr2lakptBest g NC t then t else sr2lakptArgB t

theorem sr2lakpt_best_le : ∀ t, sr2lakptBest g NC t ≤ NC
  | 0 => le_rfl
  | t + 1 => by
    have := sr2lakpt_best_le t
    simp only [sr2lakptBest]; split_ifs <;> omega

theorem sr2lakpt_best_le_g : ∀ t, ∀ i < t, sr2lakptBest g NC t ≤ g i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | t + 1, i, hi => by
    have ih := sr2lakpt_best_le_g t
    simp only [sr2lakptBest]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · have := ih i h; split_ifs <;> omega
    · split_ifs <;> omega

variable {g NC}

theorem sr2lakpt_argB (hg : ∀ i, g i < NC) :
    ∀ t, 0 < t → sr2lakptArgB g NC t < t ∧ sr2lakptBest g NC t = g (sr2lakptArgB g NC t) ∧
      ∀ i < sr2lakptArgB g NC t, g (sr2lakptArgB g NC t) < g i
  | 0, h => absurd h (lt_irrefl 0)
  | t + 1, _ => by
    simp only [sr2lakptArgB, sr2lakptBest]
    by_cases hc : g t < sr2lakptBest g NC t
    · rw [if_pos hc, if_pos hc]
      refine ⟨by omega, rfl, fun i hi => ?_⟩
      exact lt_of_lt_of_le hc (sr2lakpt_best_le_g g NC t i hi)
    · rw [if_neg hc, if_neg hc]
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · subst h0
        exact absurd (hg 0) (by simpa [sr2lakptBest] using hc)
      · obtain ⟨h1, h2, h3⟩ := sr2lakpt_argB hg t hpos
        exact ⟨by omega, h2, h3⟩


end Best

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
# W16(a) affine kind RAM, point data: the orbit-minimum scan of one word (`ModSr2LayAffineKindRamFrPtsScan`)

Prefix `sr2lakpt`. Generic over the matrix. For one word `DEC` (site numbers `dec s < 2^17`,
`s < m`) and a matrix `MAT` (`m × d`, entries `< 17`), the scan runs over the codes `t < NX` of
the vectors `x` (digits `sr2lakptDig t l = t / 17^l % 17`, kept in `XD` by the odometer) and
computes the codes

    g t = Σ_{s<m} RotE (((MAT_s · x_t) % 17) · 2^17 + dec s) · 2^{17 s}

(`sr2lakptScG`). `sr2lakptScanBody`, args `[m, d, MAT, XD, DEC, ROT, MT, RS, NX, NC, ARG, nCp]`,
returns the least `g t` (`sr2lakptBest`, sentinel `NC > g`) and copies the first `nCp` digits of the
first minimizer (`sr2lakptArgB`) to `ARG` (**`sr2lakptScan_meets`**). It writes only `XD` and `ARG`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- Digit `l` of the vector code `t`. -/
def sr2lakptDig (t l : ℕ) : ℕ := t / 17 ^ l % 17

theorem sr2lakpt_dig_lt (t l : ℕ) : sr2lakptDig t l < 17 := Nat.mod_lt _ (by norm_num)

/-- The code of the shifted word at the vector code `t`. -/
def sr2lakptScG (m d : ℕ) (mat : ℕ → ℕ → ℕ) (dec : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ s ∈ range m, sr2lakptScW d mat (sr2lakptDig t) dec s * 2 ^ (17 * s)

theorem sr2lakpt_scG_lt (m d : ℕ) (mat : ℕ → ℕ → ℕ) (dec : ℕ → ℕ) (t : ℕ) :
    sr2lakptScG m d mat dec t < 2 ^ (17 * m) := by
  have h := sr2lakpt_hr_lt (sr2lakptScW d mat (sr2lakptDig t) dec) m
    (fun s _ => sr2lakpt_rotE_lt _) m le_rfl
  rwa [sr2lakpt_hr_full] at h

/-- Args `[m, d, MAT, XD, DEC, ROT, MT, RS, NX, NC, ARG, nCp]`; best `12`, counter `13`,
code `14`, scratch `15`. -/
def sr2lakptScanBody (iFill iCode iCopy iInc : ℕ) : Stmt :=
  .set 12 (v 9) ;;
  .call iFill [v 1, v 3, k 0] 15 ;;
  Stmt.for 13 (v 8)
    (.call iCode [v 0, v 1, v 2, v 3, v 4, v 5, v 6] 14 ;;
     .ite (.lt (v 14) (v 12)) (.set 12 (v 14) ;; .call iCopy [v 11, v 3, v 10] 15) .skip ;;
     .call iInc [v 3, v 7, v 1] 15) ;;
  .set 0 (v 12)

/-- Time of the scan. -/
def sr2lakptScanT (m d NX : ℕ) : ℕ := NX * (sr2lakptCodeT m d + 100 * d + 120) + 20 * d + 40

/-- The facts the scan needs about the memory and the limits. -/
structure Sr2lakptScanH (lim : Limits) (μ : ℕ → ℤ) (m d MAT XD DEC ROT MT RS NX NC ARG nCp : ℕ)
    (mat : ℕ → ℕ → ℕ) (dec : ℕ → ℕ) : Prop where
  hMAT : ∀ s < m, ∀ l < d, μ (MAT + s * d + l) = mat s l
  hmat : ∀ s < m, ∀ l < d, mat s l < 17
  hD : ∀ s < m, μ (DEC + s) = dec s
  hdec : ∀ s < m, dec s < 2 ^ 17
  hR : ∀ i < 17 * 2 ^ 17, μ (ROT + i) = sr2lakptRotE i
  hMT : ∀ j < 289, μ (MT + j) = ((j % 17 : ℕ) : ℤ)
  hRS : ∀ l < d, μ (RS + l) = 17
  hcp : nCp ≤ d
  hNC : NC = 2 ^ (17 * m)
  sA : MAT + m * d ≤ lim.space
  sX : XD + d ≤ lim.space
  sD : DEC + m ≤ lim.space
  sR : ROT + 17 * 2 ^ 17 ≤ lim.space
  sM : MT + 289 ≤ lim.space
  sS : RS + d ≤ lim.space
  sG : ARG + nCp ≤ lim.space
  /-- `XD` and `ARG` are apart from the inputs and from each other. -/
  xA : XD + d ≤ MAT ∨ MAT + m * d ≤ XD
  xD : XD + d ≤ DEC ∨ DEC + m ≤ XD
  xR : XD + d ≤ ROT ∨ ROT + 17 * 2 ^ 17 ≤ XD
  xM : XD + d ≤ MT ∨ MT + 289 ≤ XD
  xS : XD + d ≤ RS ∨ RS + d ≤ XD
  xG : XD + d ≤ ARG ∨ ARG + nCp ≤ XD
  gA : ARG + nCp ≤ MAT ∨ MAT + m * d ≤ ARG
  gD : ARG + nCp ≤ DEC ∨ DEC + m ≤ ARG
  gR : ARG + nCp ≤ ROT ∨ ROT + 17 * 2 ^ 17 ≤ ARG
  gM : ARG + nCp ≤ MT ∨ MT + 289 ≤ ARG
  gS : ARG + nCp ≤ RS ∨ RS + d ≤ ARG
  hW : ((NC + NX + 17 : ℕ) : ℤ) + lim.space ≤ lim.word

set_option maxHeartbeats 16000000 in
/-- **The orbit-minimum scan of one word.** -/
theorem sr2lakptScan_meets {lim : Limits} {P : Program} {p iFill iCode iCopy iInc iDot dp : ℕ}
    (hp : P[p]? = some (sr2lakptScanBody iFill iCode iCopy iInc))
    (hfill : P[iFill]? = some sr2lakptFillBody) (hcode : P[iCode]? = some (sr2lakptCodeBody iDot))
    (hdot : P[iDot]? = some sr2lakptDotBody) (hcopy : P[iCopy]? = some sr2lkreCopyBody)
    (hinc : P[iInc]? = some sr2lakqnIncBody)
    (hstd : Std lim) (hdp : dp + 2 ≤ lim.depth) {μ : ℕ → ℤ}
    {m d MAT XD DEC ROT MT RS NX NC ARG nCp : ℕ} {mat : ℕ → ℕ → ℕ} {dec : ℕ → ℕ}
    (H : Sr2lakptScanH lim μ m d MAT XD DEC ROT MT RS NX NC ARG nCp mat dec) :
    Meets lim P p dp [(m : ℤ), (d : ℤ), (MAT : ℤ), (XD : ℤ), (DEC : ℤ), (ROT : ℤ), (MT : ℤ),
      (RS : ℤ), (NX : ℤ), (NC : ℤ), (ARG : ℤ), (nCp : ℤ)] μ (sr2lakptScanT m d NX) fun r μ' =>
      r = (sr2lakptBest (sr2lakptScG m d mat dec) NC NX : ℤ) ∧
      (0 < NX → ∀ l < nCp,
        μ' (ARG + l) = sr2lakptDig (sr2lakptArgB (sr2lakptScG m d mat dec) NC NX) l) ∧
      ∀ a, (a < XD ∨ XD + d ≤ a) → (a < ARG ∨ ARG + nCp ≤ a) → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lakptScanBody sr2lakptScanT
  obtain ⟨hMAT, hmat, hD, hdec, hR, hMT, hRS, hcp, hNC, sA, sX, sD, sR, sM, sS, sG, xA, xD, xR,
    xM, xS, xG, gA, gD, gR, gM, gS, hW⟩ := H
  have hsw := hstd.space_le
  have hcw := hstd.const_le
  set g := sr2lakptScG m d mat dec with hg
  have hgNC : ∀ i, g i < NC := fun i => hNC ▸ sr2lakpt_scG_lt m d mat dec i
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hW' : (NC : ℤ) + (NX : ℤ) + 17 + lim.space ≤ lim.word := by push_cast at hW; exact hW
  have hNX0 : (0 : ℤ) ≤ (NX : ℤ) := by positivity
  have hNC0 : (0 : ℤ) ≤ (NC : ℤ) := by positivity
  have hNCw : ((2 ^ (17 * m) : ℕ) : ℤ) ≤ lim.word := by rw [← hNC]; omega
  set L0 : List ℤ := [(m : ℤ), (d : ℤ), (MAT : ℤ), (XD : ℤ), (DEC : ℤ), (ROT : ℤ), (MT : ℤ),
      (RS : ℤ), (NX : ℤ), (NC : ℤ), (ARG : ℤ), (nCp : ℤ)] with hL0
  let Mx : ℕ → (ℕ → ℤ) → Prop := fun t μ' => (∀ l < d, μ' (XD + l) = sr2lakptDig t l) ∧
    (0 < t → ∀ l < nCp, μ' (ARG + l) = sr2lakptDig (sr2lakptArgB g NC t) l) ∧
    (∀ a, (a < XD ∨ XD + d ≤ a) → (a < ARG ∨ ARG + nCp ≤ a) → μ' a = μ a)
  let I : ℕ → State → Prop := fun t σ => ∃ (cd z : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (L0 ++ [(sr2lakptBest g NC t : ℤ), (t : ℤ), cd, z]), μ'⟩ ∧ Mx t μ'
  refine Ends.setToThen (NC : ℤ) ?_ (by light_side [hL0]) (by light_time)
  light_call (sr2lakptFill_meets (lim := lim) (P := P) (d := dp + 1) hfill hstd (μ := μ) (n := d)
    (A := XD) (x := 0) sX (by simp; omega)) using sr2lakptFillT, hL0 with r1 μ1 ⟨rfl, rfl⟩
  have hmono : NX * (sr2lakptCodeT m d + 100 * d + 108) ≤
      NX * (sr2lakptCodeT m d + 100 * d + 120) := Nat.mul_le_mul_left _ (by omega)
  refine Ends.next (NX * (sr2lakptCodeT m d + 100 * d + 108) + 6)
    (Ends.forVar I NX (fun _ => sr2lakptCodeT m d + 100 * d + 100) ?start ?round ?done ?bound
      (by omega)
      (by simp only [Expr.cost, sum_const, card_range, smul_eq_mul]; ring_nf; omega))
    (by simp [Expr.cost, sr2lakptFillT]; omega)
  case start =>
    refine ⟨0, 0, sr2lakptPut μ XD d (fun _ => 0), ?_, fun l hl => ?_,
      fun h => absurd h (lt_irrefl 0), fun a h1 _ => ?_⟩
    · simp only [State.mk.injEq, and_true]
      funext i
      simp only [hL0, setLocal, frame, Function.update_apply]
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
        simp [sr2lakptBest]
    · rw [sr2lakpt_put_in _ _ _ _ hl]; simp [sr2lakptDig]
    · exact sr2lakpt_put_out _ _ _ _ h1
  case bound =>
    rintro t σ - - ⟨cd, z, μ', rfl, -⟩
    simp [hL0, frame]
  case done =>
    rintro σ - ⟨cd, z, μ', rfl, hX, hA, hO⟩
    have hb := sr2lakpt_best_le g NC NX
    exact Ends.setTo ((sr2lakptBest g NC NX : ℕ) : ℤ) ⟨by simp [hL0], hA, hO⟩
      (by light_side [hL0]) (by simp [Expr.cost, sr2lakptFillT]; omega)
  case round =>
    rintro t σ ht - ⟨cd, z, μ', rfl, hX, hA, hO⟩
    have rdMAT : ∀ s < m, ∀ l < d, μ' (MAT + s * d + l) = mat s l := by
      intro s hs l hl
      have hsl : s * d + l < m * d := by
        have : (s + 1) * d ≤ m * d := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      rw [hO _ (by omega) (by omega)]; exact hMAT s hs l hl
    have rdD : ∀ s < m, μ' (DEC + s) = dec s := fun s hs => by
      rw [hO _ (by omega) (by omega)]; exact hD s hs
    have rdR : ∀ i < 17 * 2 ^ 17, μ' (ROT + i) = sr2lakptRotE i := fun i hi => by
      rw [hO _ (by omega) (by omega)]; exact hR i hi
    have rdMT : ∀ j < 289, μ' (MT + j) = ((j % 17 : ℕ) : ℤ) := fun j hj => by
      rw [hO _ (by omega) (by omega)]; exact hMT j hj
    have rdX : ∀ l < d, μ' (XD + l) = (sr2lakptDig t l : ℤ) := hX
    light_call (sr2lakptCode_meets (lim := lim) (P := P) (dp := dp + 1) hcode hdot hstd
      (by omega) (μ := μ') mat (sr2lakptDig t) dec rdMAT rdX hmat (fun l _ => sr2lakpt_dig_lt t l)
      rdD hdec rdR rdMT sA sX sD sR sM hNCw) using sr2lakptCodeT, hL0 with r2 μ2 ⟨hr2, hμ2⟩
    subst μ2
    obtain rfl : r2 = ((g t : ℕ) : ℤ) := hr2
    have hgt := hgNC t
    have hBt := sr2lakpt_best_le g NC t
    have hpiece : Ends lim P dp
        (.ite (.lt (v 14) (v 12)) (.set 12 (v 14) ;; .call iCopy [v 11, v 3, v 10] 15) .skip)
        ⟨frame (setLocal (L0 ++ [(sr2lakptBest g NC t : ℤ), (t : ℤ), cd, z]) 14 (g t : ℤ)), μ'⟩
        (20 * d + 40) (fun σ' => ∃ (z' : ℤ) (μ'' : ℕ → ℤ),
          σ' = ⟨frame (L0 ++ [(sr2lakptBest g NC (t + 1) : ℤ), (t : ℤ), (g t : ℤ), z']), μ''⟩ ∧
          (∀ l < d, μ'' (XD + l) = sr2lakptDig t l) ∧
          (∀ l < nCp, μ'' (ARG + l) = sr2lakptDig (sr2lakptArgB g NC (t + 1)) l) ∧
          (∀ a, (a < XD ∨ XD + d ≤ a) → (a < ARG ∨ ARG + nCp ≤ a) → μ'' a = μ a)) := by
      refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by light_side [hL0]) (by light_time)
      · have hlt : g t < sr2lakptBest g NC t := by
          have : ((g t : ℕ) : ℤ) < ((sr2lakptBest g NC t : ℕ) : ℤ) := by
            simpa [hL0, frame] using hc
          exact_mod_cast this
        light_set ((g t : ℕ) : ℤ) using hL0
        light_call (sr2lkreCopy_meets (lim := lim) (P := P) (d := dp + 1) hcopy (μ := μ')
          (n := nCp) (SRC := XD) (DST := ARG) (by omega) (by omega) sG (by omega))
          using sr2lkreCopyT, hL0 with r3 μ3 ⟨rfl, hc3, hk3⟩
        refine ⟨0, μ3, ?_, fun l hl => ?_, fun l hl => ?_, fun a h1 h2 => ?_⟩
        · simp only [State.mk.injEq, and_true]
          funext i
          simp only [hL0, setLocal, frame, Function.update_apply]
          rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
            simp [sr2lakptBest, hlt]
        · rw [hk3 _ (by omega)]; exact hX l hl
        · rw [hc3 l hl, hX l (by omega)]; simp [sr2lakptArgB, hlt]
        · rw [hk3 _ h2]; exact hO a h1 h2
      · have hlt : ¬ g t < sr2lakptBest g NC t := by
          intro h; apply hc; simpa [hL0, frame] using h
        have htp : 0 < t := by
          rcases Nat.eq_zero_or_pos t with h0 | h0
          · subst h0; exact absurd (hgNC 0) (by simpa [sr2lakptBest] using hlt)
          · exact h0
        refine Ends.skip ⟨z, μ', ?_, hX, fun l hl => ?_, hO⟩
        · simp only [State.mk.injEq, and_true]
          funext i
          simp only [hL0, setLocal, frame, Function.update_apply]
          rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
            simp [sr2lakptBest, hlt]
        · rw [hA htp l hl]; simp [sr2lakptArgB, hlt]
    light_piece hpiece using hL0 with σ'' ⟨z', μ'', rfl, hX'', hA'', hO''⟩
    have rdRS : ∀ l < d, μ'' (RS + l) = ((17 : ℕ) : ℤ) := fun l hl => by
      rw [hO'' _ (by omega) (by omega)]; exact hRS l hl
    light_call (sr2lakqnInc_meets (lim := lim) (P := P) (dp := dp + 1) hinc hstd (μ := μ'')
      (G := XD) (RS := RS) (len := d) (W := 17) (sr2lakptDig t) (fun _ => 17)
      (fun l hl => hX'' l hl) rdRS (fun l _ => sr2lakpt_dig_lt t l) (fun _ _ => le_rfl) xS.symm sX sS
      (by push_cast; omega)) using sr2lakqnIncT, hL0 with r4 μ4 ⟨rfl, rfl⟩
    refine ⟨by simp [hL0], (g t : ℤ), 0, sr2lakqnIncMem μ'' XD (sr2lakptDig t) (fun _ => 17) d, ?_, fun l hl => ?_, fun _ l hl => ?_,
      fun a h1 h2 => ?_⟩
    · simp only [State.mk.injEq, and_true]
      funext i
      simp only [hL0, setLocal, frame, Function.update_apply]
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp
    · rw [sr2lakpt_incMem_eq, sr2lakpt_put_in _ _ _ _ hl]
      have := sr2lakpt_inc_rep (R := 17) (by norm_num) (d := d) (t := t) hl
      have e : sr2lakptDig t = fun j => t / 17 ^ j % 17 := rfl
      rw [e, this]; rfl
    · rw [sr2lakpt_incMem_eq, sr2lakpt_put_out _ _ _ _ (by omega)]; exact hA'' l hl
    · rw [sr2lakpt_incMem_eq, sr2lakpt_put_out _ _ _ _ h1]; exact hO'' a h1 h2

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
# W16(a) affine kind RAM, point data: the global word pass (`ModSr2LayAffineKindRamFrPtsPass`)

Prefix `sr2lakpt`. For every word code `c < NC = 2^{17m}`, run the orbit-minimum scan
(ModSr2LayAffineKindRamFrPtsScan) on the word of code `c` (its site numbers are the base-`2^17`
digits of `c`, kept in an odometer at `DEC`), and store

    MIN[c] = best value of the scan,     ARGT[c·nCp + l] = digit l of the first argmin (l < nCp).

With the matrix of `−PF` (resp. `−PO`) this is `codeS (CA u)` and the digits of `CX u`
(resp. `codeS (PRep w)` and the digits of the canonical `k`), by ModSr2LayAffineKindRamFrPtsScM.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The base-`2^17` digits of a word code. -/
def sr2lakptDigR (c s : ℕ) : ℕ := c / (2 ^ 17) ^ s % 2 ^ 17

theorem sr2lakpt_digR_lt (c s : ℕ) : sr2lakptDigR c s < 2 ^ 17 := Nat.mod_lt _ (by norm_num)

/-- The scan values of the word of code `c`. -/
def sr2lakptGP (m d : ℕ) (mat : ℕ → ℕ → ℕ) (c : ℕ) : ℕ → ℕ :=
  sr2lakptScG m d mat (sr2lakptDigR c)

theorem sr2lakpt_blk_lt {c' c l n : ℕ} (hc : c' < c) (hl : l < n) : c' * n + l < c * n := by
  have : (c' + 1) * n ≤ c * n := Nat.mul_le_mul_right _ hc
  nlinarith

/-- Args `[m, d, MAT, XD, DEC, ROT, MT, RS, NX, NC, ARGT, nCp, MIN, RS2]`; counter `14`, best `15`,
scratch `16`. -/
def sr2lakptPassBody (iFill iScan iInc : ℕ) : Stmt :=
  .call iFill [v 0, v 4, k 0] 16 ;;
  Stmt.for 14 (v 9)
    (.call iScan [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10 +' v 14 *' v 11, v 11]
        15 ;;
     .store (v 12 +' v 14) (v 15) ;;
     .call iInc [v 4, v 13, v 0] 16) ;;
  .set 0 (k 0)

/-- Time of the pass. -/
def sr2lakptPassT (m d NX NC : ℕ) : ℕ :=
  NC * (sr2lakptScanT m d NX + sr2lakqnIncT m + 110) + 20 * m + 40

/-- The facts the pass needs. Read regions `MAT, ROT, MT, RS, RS2`; written regions
`XD, DEC, ARGT (NC·nCp cells), MIN (NC cells)`. -/
structure Sr2lakptPassH (lim : Limits) (μ : ℕ → ℤ)
    (m d MAT XD DEC ROT MT RS NX NC ARGT nCp MIN RS2 : ℕ) (mat : ℕ → ℕ → ℕ) : Prop where
  hMAT : ∀ s < m, ∀ l < d, μ (MAT + s * d + l) = mat s l
  hmat : ∀ s < m, ∀ l < d, mat s l < 17
  hR : ∀ i < 17 * 2 ^ 17, μ (ROT + i) = sr2lakptRotE i
  hMT : ∀ j < 289, μ (MT + j) = ((j % 17 : ℕ) : ℤ)
  hRS : ∀ l < d, μ (RS + l) = 17
  hRS2 : ∀ s < m, μ (RS2 + s) = ((2 ^ 17 : ℕ) : ℤ)
  hcp : nCp ≤ d
  hNC : NC = 2 ^ (17 * m)
  sA : MAT + m * d ≤ lim.space
  sX : XD + d ≤ lim.space
  sD : DEC + m ≤ lim.space
  sR : ROT + 17 * 2 ^ 17 ≤ lim.space
  sM : MT + 289 ≤ lim.space
  sS : RS + d ≤ lim.space
  sQ : RS2 + m ≤ lim.space
  sG : ARGT + NC * nCp ≤ lim.space
  sN : MIN + NC ≤ lim.space
  /-- Written regions are apart from each other ... -/
  wXD : XD + d ≤ DEC ∨ DEC + m ≤ XD
  wXG : XD + d ≤ ARGT ∨ ARGT + NC * nCp ≤ XD
  wXN : XD + d ≤ MIN ∨ MIN + NC ≤ XD
  wDG : DEC + m ≤ ARGT ∨ ARGT + NC * nCp ≤ DEC
  wDN : DEC + m ≤ MIN ∨ MIN + NC ≤ DEC
  wGN : ARGT + NC * nCp ≤ MIN ∨ MIN + NC ≤ ARGT
  /-- ... and from the read regions. -/
  rXA : XD + d ≤ MAT ∨ MAT + m * d ≤ XD
  rXR : XD + d ≤ ROT ∨ ROT + 17 * 2 ^ 17 ≤ XD
  rXM : XD + d ≤ MT ∨ MT + 289 ≤ XD
  rXS : XD + d ≤ RS ∨ RS + d ≤ XD
  rXQ : XD + d ≤ RS2 ∨ RS2 + m ≤ XD
  rDA : DEC + m ≤ MAT ∨ MAT + m * d ≤ DEC
  rDR : DEC + m ≤ ROT ∨ ROT + 17 * 2 ^ 17 ≤ DEC
  rDM : DEC + m ≤ MT ∨ MT + 289 ≤ DEC
  rDS : DEC + m ≤ RS ∨ RS + d ≤ DEC
  rDQ : DEC + m ≤ RS2 ∨ RS2 + m ≤ DEC
  rGA : ARGT + NC * nCp ≤ MAT ∨ MAT + m * d ≤ ARGT
  rGR : ARGT + NC * nCp ≤ ROT ∨ ROT + 17 * 2 ^ 17 ≤ ARGT
  rGM : ARGT + NC * nCp ≤ MT ∨ MT + 289 ≤ ARGT
  rGS : ARGT + NC * nCp ≤ RS ∨ RS + d ≤ ARGT
  rGQ : ARGT + NC * nCp ≤ RS2 ∨ RS2 + m ≤ ARGT
  rNA : MIN + NC ≤ MAT ∨ MAT + m * d ≤ MIN
  rNR : MIN + NC ≤ ROT ∨ ROT + 17 * 2 ^ 17 ≤ MIN
  rNM : MIN + NC ≤ MT ∨ MT + 289 ≤ MIN
  rNS : MIN + NC ≤ RS ∨ RS + d ≤ MIN
  rNQ : MIN + NC ≤ RS2 ∨ RS2 + m ≤ MIN
  hW : ((NC + NX + 2 ^ 17 : ℕ) : ℤ) + lim.space ≤ lim.word

/-- Outside the written regions. -/
def sr2lakptPassOut (m d XD DEC NC ARGT nCp MIN a : ℕ) : Prop :=
  (a < XD ∨ XD + d ≤ a) ∧ (a < DEC ∨ DEC + m ≤ a) ∧ (a < ARGT ∨ ARGT + NC * nCp ≤ a) ∧
    (a < MIN ∨ MIN + NC ≤ a)

set_option maxHeartbeats 16000000 in
/-- **The global word pass.** -/
theorem sr2lakptPass_meets {lim : Limits} {P : Program}
    {p iFill iScan iCode iCopy iInc iDot dp : ℕ}
    (hp : P[p]? = some (sr2lakptPassBody iFill iScan iInc))
    (hscan : P[iScan]? = some (sr2lakptScanBody iFill iCode iCopy iInc))
    (hfill : P[iFill]? = some sr2lakptFillBody) (hcode : P[iCode]? = some (sr2lakptCodeBody iDot))
    (hdot : P[iDot]? = some sr2lakptDotBody) (hcopy : P[iCopy]? = some sr2lkreCopyBody)
    (hinc : P[iInc]? = some sr2lakqnIncBody)
    (hstd : Std lim) (hdp : dp + 3 ≤ lim.depth) {μ : ℕ → ℤ}
    {m d MAT XD DEC ROT MT RS NX NC ARGT nCp MIN RS2 : ℕ} {mat : ℕ → ℕ → ℕ}
    (H : Sr2lakptPassH lim μ m d MAT XD DEC ROT MT RS NX NC ARGT nCp MIN RS2 mat) :
    Meets lim P p dp [(m : ℤ), (d : ℤ), (MAT : ℤ), (XD : ℤ), (DEC : ℤ), (ROT : ℤ), (MT : ℤ),
      (RS : ℤ), (NX : ℤ), (NC : ℤ), (ARGT : ℤ), (nCp : ℤ), (MIN : ℤ), (RS2 : ℤ)] μ
      (sr2lakptPassT m d NX NC) fun r μ' =>
      r = 0 ∧ (∀ c < NC, μ' (MIN + c) = (sr2lakptBest (sr2lakptGP m d mat c) NC NX : ℤ)) ∧
      (0 < NX → ∀ c < NC, ∀ l < nCp, μ' (ARGT + c * nCp + l) =
        sr2lakptDig (sr2lakptArgB (sr2lakptGP m d mat c) NC NX) l) ∧
      ∀ a, sr2lakptPassOut m d XD DEC NC ARGT nCp MIN a → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lakptPassBody sr2lakptPassT
  have hMAT := H.hMAT; have hmat := H.hmat; have hR := H.hR; have hMT := H.hMT
  have hRS := H.hRS; have hRS2 := H.hRS2; have hcp := H.hcp; have hNC := H.hNC
  have sA := H.sA; have sX := H.sX; have sD := H.sD; have sR := H.sR; have sM := H.sM
  have sS := H.sS; have sQ := H.sQ; have sG := H.sG; have sN := H.sN; have hW := H.hW
  -- the read regions lie outside the written ones (disjunctions are kept out of the context)
  have oA : ∀ a, MAT ≤ a → a < MAT + m * d → sr2lakptPassOut m d XD DEC NC ARGT nCp MIN a :=
    fun a h1 h2 => by
      have := H.rXA; have := H.rDA; have := H.rGA; have := H.rNA
      exact ⟨by omega, by omega, by omega, by omega⟩
  have oR : ∀ a, ROT ≤ a → a < ROT + 17 * 2 ^ 17 → sr2lakptPassOut m d XD DEC NC ARGT nCp MIN a :=
    fun a h1 h2 => by
      have := H.rXR; have := H.rDR; have := H.rGR; have := H.rNR
      exact ⟨by omega, by omega, by omega, by omega⟩
  have oM : ∀ a, MT ≤ a → a < MT + 289 → sr2lakptPassOut m d XD DEC NC ARGT nCp MIN a :=
    fun a h1 h2 => by
      have := H.rXM; have := H.rDM; have := H.rGM; have := H.rNM
      exact ⟨by omega, by omega, by omega, by omega⟩
  have oS : ∀ a, RS ≤ a → a < RS + d → sr2lakptPassOut m d XD DEC NC ARGT nCp MIN a :=
    fun a h1 h2 => by
      have := H.rXS; have := H.rDS; have := H.rGS; have := H.rNS
      exact ⟨by omega, by omega, by omega, by omega⟩
  have oQ : ∀ a, RS2 ≤ a → a < RS2 + m → sr2lakptPassOut m d XD DEC NC ARGT nCp MIN a :=
    fun a h1 h2 => by
      have := H.rXQ; have := H.rDQ; have := H.rGQ; have := H.rNQ
      exact ⟨by omega, by omega, by omega, by omega⟩
  have hsw := hstd.space_le
  have hcw := hstd.const_le
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hW' : (NC : ℤ) + (NX : ℤ) + 2 ^ 17 + lim.space ≤ lim.word := by push_cast at hW; exact hW
  have hNX0 : (0 : ℤ) ≤ (NX : ℤ) := by positivity
  have hNC0 : (0 : ℤ) ≤ (NC : ℤ) := by positivity
  set L0 : List ℤ := [(m : ℤ), (d : ℤ), (MAT : ℤ), (XD : ℤ), (DEC : ℤ), (ROT : ℤ), (MT : ℤ),
      (RS : ℤ), (NX : ℤ), (NC : ℤ), (ARGT : ℤ), (nCp : ℤ), (MIN : ℤ), (RS2 : ℤ)] with hL0
  let Out := sr2lakptPassOut m d XD DEC NC ARGT nCp MIN
  let I : ℕ → State → Prop := fun c σ => ∃ (z1 z2 : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (L0 ++ [(c : ℤ), z1, z2]), μ'⟩ ∧
    (∀ s < m, μ' (DEC + s) = sr2lakptDigR c s) ∧
    (∀ c' < c, μ' (MIN + c') = (sr2lakptBest (sr2lakptGP m d mat c') NC NX : ℤ)) ∧
    (0 < NX → ∀ c' < c, ∀ l < nCp, μ' (ARGT + c' * nCp + l) =
      sr2lakptDig (sr2lakptArgB (sr2lakptGP m d mat c') NC NX) l) ∧
    (∀ a, Out a → μ' a = μ a)
  light_call (sr2lakptFill_meets (lim := lim) (P := P) (d := dp + 1) hfill hstd (μ := μ) (n := m)
    (A := DEC) (x := 0) sD (by simp; omega)) using sr2lakptFillT, hL0 with r1 μ1 ⟨rfl, rfl⟩
  have hmono : NC * (sr2lakptScanT m d NX + sr2lakqnIncT m + 108) ≤
      NC * (sr2lakptScanT m d NX + sr2lakqnIncT m + 110) := Nat.mul_le_mul_left _ (by omega)
  refine Ends.next (NC * (sr2lakptScanT m d NX + sr2lakqnIncT m + 108) + 6)
    (Ends.forVar I NC (fun _ => sr2lakptScanT m d NX + sr2lakqnIncT m + 100) ?start ?round ?done
      ?bound (by omega)
      (by simp only [Expr.cost, sum_const, card_range, smul_eq_mul]; ring_nf; omega))
    (by simp [Expr.cost, sr2lakptFillT]; omega)
  case start =>
    refine ⟨0, 0, sr2lakptPut μ DEC m (fun _ => 0), ?_, fun s hs => ?_, fun c h => absurd h (by omega),
      fun _ c h => absurd h (by omega), fun a ha => ?_⟩
    · simp only [State.mk.injEq, and_true]
      funext i
      simp only [hL0, setLocal, frame, Function.update_apply]
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp
    · rw [sr2lakpt_put_in _ _ _ _ hs]; simp [sr2lakptDigR]
    · obtain ⟨-, h2, -, -⟩ := ha
      exact sr2lakpt_put_out _ _ _ _ h2
  case bound =>
    rintro c σ - - ⟨z1, z2, μ', rfl, -⟩
    simp [hL0, frame]
  case done =>
    rintro σ - ⟨z1, z2, μ', rfl, -, hN, hA, hO⟩
    exact Ends.setTo 0 ⟨by simp [hL0], hN, fun h c hc => hA h c hc, hO⟩
      (by light_side [hL0]) (by simp [Expr.cost, sr2lakptFillT]; omega)
  case round =>
    rintro c σ hc - ⟨z1, z2, μ', rfl, hD, hN, hA, hO⟩
    have hcb : c * nCp + nCp ≤ NC * nCp := by
      have := Nat.mul_le_mul_right nCp (show c + 1 ≤ NC by omega)
      nlinarith
    have sG' : ARGT + c * nCp + nCp ≤ lim.space := by omega
    -- reads
    have rdMAT : ∀ s < m, ∀ l < d, μ' (MAT + s * d + l) = mat s l := by
      intro s hs l hl
      have hsl : s * d + l < m * d := by
        have : (s + 1) * d ≤ m * d := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      rw [hO _ (oA _ (by omega) (by omega))]; exact hMAT s hs l hl
    have rdR : ∀ i < 17 * 2 ^ 17, μ' (ROT + i) = sr2lakptRotE i := fun i hi => by
      rw [hO _ (oR _ (by omega) (by omega))]; exact hR i hi
    have rdMT : ∀ j < 289, μ' (MT + j) = ((j % 17 : ℕ) : ℤ) := fun j hj => by
      rw [hO _ (oM _ (by omega) (by omega))]; exact hMT j hj
    have rdRS : ∀ l < d, μ' (RS + l) = 17 := fun l hl => by
      rw [hO _ (oS _ (by omega) (by omega))]; exact hRS l hl
    have HS : Sr2lakptScanH lim μ' m d MAT XD DEC ROT MT RS NX NC (ARGT + c * nCp) nCp mat
        (sr2lakptDigR c) :=
      ⟨rdMAT, hmat, hD, fun s _ => sr2lakpt_digR_lt c s, rdR, rdMT, rdRS, hcp, hNC, sA, sX, sD, sR,
        sM, sS, sG', H.rXA, H.wXD, H.rXR, H.rXM, H.rXS, by have := H.wXG; omega,
        by have := H.rGA; omega, by have := H.wDG; omega, by have := H.rGR; omega,
        by have := H.rGM; omega, by have := H.rGS; omega, by push_cast; omega⟩
    light_call (sr2lakptScan_meets (lim := lim) (P := P) (dp := dp + 1) hscan hfill hcode hdot hcopy
      hinc hstd (by omega) HS) using hL0 with r2 μ2 ⟨hr2, hA2, hO2⟩
    subst hr2
    have hb := sr2lakpt_best_le (sr2lakptScG m d mat (sr2lakptDigR c)) NC NX
    refine Ends.storeToThen (MIN + c)
      ((sr2lakptBest (sr2lakptScG m d mat (sr2lakptDigR c)) NC NX : ℕ) : ℤ) ?_
      (by light_side [hL0]) (by light_time)
    set μ3 := Function.update μ2 (MIN + c)
      ((sr2lakptBest (sr2lakptScG m d mat (sr2lakptDigR c)) NC NX : ℕ) : ℤ) with hμ3
    have rdD : ∀ s < m, μ3 (DEC + s) = sr2lakptDigR c s := fun s hs => by
      have := H.wDN; have := H.wXD; have := H.wDG
      rw [hμ3, Function.update_of_ne (by omega), hO2 _ (by omega) (by omega)]; exact hD s hs
    have rdQ : ∀ s < m, μ3 (RS2 + s) = ((2 ^ 17 : ℕ) : ℤ) := fun s hs => by
      have := H.rNQ; have := H.rXQ; have := H.rGQ
      rw [hμ3, Function.update_of_ne (by omega), hO2 _ (by omega) (by omega),
        hO _ (oQ _ (by omega) (by omega))]; exact hRS2 s hs
    light_call (sr2lakqnInc_meets (lim := lim) (P := P) (dp := dp + 1) hinc hstd (μ := μ3)
      (G := DEC) (RS := RS2) (len := m) (W := 2 ^ 17) (sr2lakptDigR c) (fun _ => 2 ^ 17)
      rdD rdQ (fun s _ => sr2lakpt_digR_lt c s) (fun _ _ => le_rfl) H.rDQ.symm sD sQ
      (by push_cast; omega)) using sr2lakqnIncT, hL0 with r4 μ4 ⟨rfl, rfl⟩
    refine ⟨by simp [hL0], ((sr2lakptBest (sr2lakptScG m d mat (sr2lakptDigR c)) NC NX : ℕ) : ℤ), 0,
      sr2lakqnIncMem μ3 DEC (sr2lakptDigR c) (fun _ => 2 ^ 17) m, ?_,
      fun s hs => ?_, fun c' hc' => ?_, fun hNX c' hc' l hl => ?_, fun a ha => ?_⟩
    · simp only [State.mk.injEq, and_true]
      funext i
      simp only [hL0, setLocal, frame, Function.update_apply]
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp
    · rw [sr2lakpt_incMem_eq, sr2lakpt_put_in _ _ _ _ hs]
      have := sr2lakpt_inc_rep (R := 2 ^ 17) (by norm_num) (d := m) (t := c) hs
      have e : sr2lakptDigR c = fun j => c / (2 ^ 17) ^ j % 2 ^ 17 := rfl
      rw [e, this]; rfl
    · have := H.wDN; have := H.wXN; have := H.wGN
      rw [sr2lakpt_incMem_eq, sr2lakpt_put_out _ _ _ _ (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h | rfl
      · rw [hμ3, Function.update_of_ne (by omega), hO2 _ (by omega) (by omega)]; exact hN c' h
      · rw [hμ3, Function.update_self]; rfl
    · have hbl : c' * nCp + l < c * nCp + nCp := by
        have := sr2lakpt_blk_lt (show c' < c + 1 by omega) hl
        rwa [Nat.add_mul, one_mul] at this
      have := H.wDG; have := H.wXG; have := H.wGN
      rw [sr2lakpt_incMem_eq, sr2lakpt_put_out _ _ _ _ (by omega), hμ3,
        Function.update_of_ne (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h | rfl
      · have hbl' := sr2lakpt_blk_lt h hl
        rw [hO2 _ (by omega) (by omega)]; exact hA hNX c' h l hl
      · exact hA2 hNX l hl
    · obtain ⟨h1, h2, h3, h4⟩ := ha
      rw [sr2lakpt_incMem_eq, sr2lakpt_put_out _ _ _ _ h2, hμ3, Function.update_of_ne (by omega),
        hO2 _ h1 (by omega)]
      exact hO a ⟨h1, h2, h3, h4⟩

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
# W16(a) affine kind RAM, point data: what the orbit-minimum scan computes
(`ModSr2LayAffineKindRamFrPtsScM`)

Prefix `sr2lakpt`. The scan (ModSr2LayAffineKindRamFrPtsScan) of a word `u` with the digit matrix of
an additive map `f : F₁₇^d → F₁₇^m` visits `t < 17^d` and computes the code of the word shifted by
`f(decV t)` at every site (`sr2lakpt_scG_code`). Every additive map is a matrix (`sr2lakpt_hom_mat`).

* The fixed pass (matrix of `−PF`) gives `codeS (CA u)` (`sr2lakpt_fixed_best`) and the digits of
  `CX u` (`sr2lakpt_fixed_arg`).
* The omitted pass (matrix of `−PO`) on `w = O (−CX u) 0 v` gives `codeS (CB u v)` and the digits of
  `CK u v` (`sr2lakpt_pure_best`, `sr2lakpt_pure_arg`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Digit matrices -/

/-- The digit matrix of `E` on `ℕ × ℕ` (`0` out of range). -/
def sr2lakptMat {m d : ℕ} (E : Fin m → Fin d → ZMod 17) (s l : ℕ) : ℕ :=
  if h : s < m ∧ l < d then (E ⟨s, h.1⟩ ⟨l, h.2⟩).val else 0

theorem sr2lakpt_mat_lt {m d : ℕ} (E : Fin m → Fin d → ZMod 17) (s l : ℕ) :
    sr2lakptMat E s l < 17 := by
  unfold sr2lakptMat; split_ifs
  · exact ZMod.val_lt _
  · norm_num

/-- The matrix of an additive map. -/
def sr2lakptHomE {m d : ℕ} (f : (Fin d → ZMod 17) →+ (Fin m → ZMod 17)) :
    Fin m → Fin d → ZMod 17 := fun s i => f (Pi.single i 1) s

/-- **Every additive map is its matrix.** -/
theorem sr2lakpt_hom_mat {m d : ℕ} (f : (Fin d → ZMod 17) →+ (Fin m → ZMod 17))
    (x : Fin d → ZMod 17) (s : Fin m) : f x s = ∑ i : Fin d, sr2lakptHomE f s i * x i := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (Pi.single i (x i) : Fin d → ZMod 17) = (x i).val • Pi.single i 1 := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [h1, map_nsmul, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  rfl

/-- The digits of the code vector. -/
theorem sr2lakpt_decV_val (d : ℕ) {t : ℕ} (ht : t < 17 ^ d) (l : Fin d) :
    (sr2lakptDecV d t l).val = sr2lakptDig t l := by
  unfold sr2lakptDecV sr2lakptDig
  have : (Fin.ofNat (17 ^ d) t : Fin (17 ^ d)) = ⟨t, ht⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt ht])
  rw [this]
  exact finFunctionFinEquiv_symm_apply_val _ _

theorem sr2lakpt_dig_decV (d : ℕ) {t : ℕ} (ht : t < 17 ^ d) (l : Fin d) :
    ((sr2lakptDig t l : ℕ) : ZMod 17) = sr2lakptDecV d t l := by
  rw [← sr2lakpt_decV_val d ht l, ZMod.natCast_zmod_val]

/-- The digits of a vector are the digits of its code. -/
theorem sr2lakpt_dig_codeV (d : ℕ) (x : Fin d → ZMod 17) (l : Fin d) :
    sr2lakptDig (sr2lagCodeV d x) l = (x l).val := by
  rw [← sr2lakpt_decV_val d (sr2lakpt_codeV_lt d x), sr2lakpt_decV_codeV]

/-! ## 2. The scanned code -/

/-- **The scan value at `t`** is the code of the word shifted by `E · decV t`. -/
theorem sr2lakpt_scG_code {m d : ℕ} (E : Fin m → Fin d → ZMod 17) (u : SrSites17 m) {t : ℕ}
    (ht : t < 17 ^ d) :
    sr2lakptScG m d (sr2lakptMat E) (sr2lakptSN u) t =
      sr2lagCodeS m (fun s => srShift17ActWord (∑ i : Fin d, E s i * sr2lakptDecV d t i) (u s)) := by
  rw [sr2lakpt_codeS]
  unfold sr2lakptScG
  rw [← Fin.sum_univ_eq_sum_range (fun s => sr2lakptScW d (sr2lakptMat E) (sr2lakptDig t)
    (sr2lakptSN u) s * 2 ^ (17 * s)) m]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hb : (∑ l ∈ range d, sr2lakptMat E s l * sr2lakptDig t l) % 17 =
      (∑ i : Fin d, E s i * sr2lakptDecV d t i).val := by
    rw [← Fin.sum_univ_eq_sum_range (fun l => sr2lakptMat E s l * sr2lakptDig t l) d,
      ← ZMod.val_natCast, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_mul, sr2lakpt_dig_decV d ht]
    congr 1
    simp only [sr2lakptMat, dif_pos (And.intro s.isLt i.isLt), ZMod.natCast_zmod_val]
  have hu : sr2lakptSN u s = sr2lakptW (u s) := by simp [sr2lakptSN, s.isLt]
  unfold sr2lakptScW
  rw [hb, hu, sr2lakpt_rot_shift, pow_mul]

/-! ## 3. Scans over the whole group -/

section Group

variable {m d : ℕ} (G : (Fin d → ZMod 17) → SrSites17 m)

/-- If a scan's value at `t` is `codeS (G (decV t))`, its best value is the least code over the
image, and its first argmin is the least code of a vector reaching it. -/
theorem sr2lakpt_scan_group {g : ℕ → ℕ} (hg : ∀ t < 17 ^ d, g t = sr2lagCodeS m (G (sr2lakptDecV d t)))
    (hNC : ∀ i, g i < 2 ^ (17 * m)) :
    sr2lakptBest g (2 ^ (17 * m)) (17 ^ d) =
      (univ.image fun x => sr2lagCodeS m (G x)).min' ⟨_, mem_image_of_mem _ (mem_univ 0)⟩ ∧
    sr2lakptArgB g (2 ^ (17 * m)) (17 ^ d) < 17 ^ d ∧
    G (sr2lakptDecV d (sr2lakptArgB g (2 ^ (17 * m)) (17 ^ d))) =
      sr2lakptDec m (sr2lakptBest g (2 ^ (17 * m)) (17 ^ d)) ∧
    ∀ i < sr2lakptArgB g (2 ^ (17 * m)) (17 ^ d),
      G (sr2lakptDecV d i) ≠ G (sr2lakptDecV d (sr2lakptArgB g (2 ^ (17 * m)) (17 ^ d))) := by
  have hpos : 0 < 17 ^ d := by positivity
  obtain ⟨h1, h2, h3⟩ := sr2lakpt_argB hNC (17 ^ d) hpos
  set t₀ := sr2lakptArgB g (2 ^ (17 * m)) (17 ^ d)
  refine ⟨?_, h1, ?_, fun i hi he => ?_⟩
  · refine (sr2lakpt_min_image_codes d (fun x => sr2lagCodeS m (G x)) (fun i hi => ?_) h1 ?_ _).symm
    · rw [← hg i hi]; exact sr2lakpt_best_le_g g _ _ i hi
    · rw [h2, hg t₀ h1]
  · rw [h2, hg t₀ h1, sr2lakpt_dec_code]
  · have := h3 i hi
    rw [hg t₀ h1, hg i (by omega), he] at this
    exact lt_irrefl _ this

end Group

/-! ## 4. The fixed pass -/

section Fixed

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- The matrix of `−PF`. -/
def sr2lakptNF : Fin lay.mF → Fin lay.dX → ZMod 17 := fun s i => -sr2lagE φ s i

theorem sr2lakpt_NF_act (u : SrSites17 lay.mF) (x : Fin lay.dX → ZMod 17) :
    (fun s => srShift17ActWord (∑ i : Fin lay.dX, sr2lakptNF φ s i * x i) (u s)) =
      (sr2lagAct φ).F (-x) u := by
  funext s
  show _ = srShift17ActWord (sr2lagPF φ (-x) s) (u s)
  congr 1
  simp [sr2lagPF, sr2lakptNF]

/-- The fixed scan of `u`. -/
def sr2lakptGF (u : SrSites17 lay.mF) : ℕ → ℕ :=
  sr2lakptScG lay.mF lay.dX (sr2lakptMat (sr2lakptNF φ)) (sr2lakptSN u)

/-- **The fixed scan's best value is the code of `CA u`.** -/
theorem sr2lakpt_fixed_best (u : SrSites17 lay.mF) :
    sr2lakptBest (sr2lakptGF φ u) (2 ^ (17 * lay.mF)) (17 ^ lay.dX) =
      sr2lagCodeS lay.mF (sr2lagCA φ u) := by
  have hg : ∀ t < 17 ^ lay.dX, sr2lakptGF φ u t =
      sr2lagCodeS lay.mF ((sr2lagAct φ).F (-(sr2lakptDecV lay.dX t)) u) := fun t ht => by
    unfold sr2lakptGF; rw [sr2lakpt_scG_code _ _ ht, sr2lakpt_NF_act]
  obtain ⟨h, -⟩ := sr2lakpt_scan_group (fun x => (sr2lagAct φ).F (-x) u) hg
    (fun i => sr2lakpt_scG_lt _ _ _ _ i)
  rw [h, sr2lakpt_codeCA]
  refine sr2lakpt_min'_congr ?_ _ _
  ext c
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨x, hx⟩ => ⟨-x, hx⟩, fun ⟨x, hx⟩ => ⟨-x, by rw [neg_neg]; exact hx⟩⟩

/-- **The fixed scan's first argmin is the code of `CX u`.** -/
theorem sr2lakpt_fixed_arg (u : SrSites17 lay.mF) :
    sr2lakptArgB (sr2lakptGF φ u) (2 ^ (17 * lay.mF)) (17 ^ lay.dX) =
      sr2lagCodeV lay.dX (sr2lagCX φ u) := by
  have hg : ∀ t < 17 ^ lay.dX, sr2lakptGF φ u t =
      sr2lagCodeS lay.mF ((sr2lagAct φ).F (-(sr2lakptDecV lay.dX t)) u) := fun t ht => by
    unfold sr2lakptGF; rw [sr2lakpt_scG_code _ _ ht, sr2lakpt_NF_act]
  obtain ⟨-, h1, h2, h3⟩ := sr2lakpt_scan_group (fun x => (sr2lagAct φ).F (-x) u) hg
    (fun i => sr2lakpt_scG_lt _ _ _ _ i)
  rw [sr2lakpt_fixed_best, sr2lakpt_dec_code] at h2
  set t₀ := sr2lakptArgB (sr2lakptGF φ u) (2 ^ (17 * lay.mF)) (17 ^ lay.dX)
  have key : ∀ y : Fin lay.dX → ZMod 17,
      (sr2lagAct φ).F y (sr2lagCA φ u) = u ↔ (sr2lagAct φ).F (-y) u = sr2lagCA φ u := by
    intro y
    constructor
    · intro h
      calc (sr2lagAct φ).F (-y) u = (sr2lagAct φ).F (-y) ((sr2lagAct φ).F y (sr2lagCA φ u)) := by
            rw [h]
        _ = sr2lagCA φ u := by rw [← (sr2lagAct φ).F_add, neg_add_cancel, (sr2lagAct φ).F_zero]
    · intro h
      calc (sr2lagAct φ).F y (sr2lagCA φ u) = (sr2lagAct φ).F y ((sr2lagAct φ).F (-y) u) := by
            rw [h]
        _ = u := by rw [← (sr2lagAct φ).F_add, add_neg_cancel, (sr2lagAct φ).F_zero]
  refine (sr2lakpt_CX_first φ u h1 ((key _).2 h2) fun i hi he => ?_).symm
  exact h3 i hi (((key _).1 he).trans h2.symm)

/-- The digits of `CX u` are the digits of the argmin. -/
theorem sr2lakpt_fixed_dig (u : SrSites17 lay.mF) (l : Fin lay.dX) :
    sr2lakptDig (sr2lakptArgB (sr2lakptGF φ u) (2 ^ (17 * lay.mF)) (17 ^ lay.dX)) l =
      (sr2lagCX φ u l).val := by
  rw [sr2lakpt_fixed_arg, sr2lakpt_dig_codeV]

end Fixed

/-! ## 5. The omitted pass -/

section Pure

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- The matrix of `−PO`. -/
def sr2lakptNO : Fin lay.mO → Fin lay.dZ → ZMod 17 := fun s i => -sr2lakptHomE (sr2lagPO φ) s i

theorem sr2lakpt_NO_act (w : SrSites17 lay.mO) (k : Fin lay.dZ → ZMod 17) :
    (fun s => srShift17ActWord (∑ i : Fin lay.dZ, sr2lakptNO φ s i * k i) (w s)) =
      (sr2lagAct φ).O 0 (-k) w := by
  funext s
  show _ = srShift17ActWord (sr2lagPFO φ 0 s + sr2lagPO φ (-k) s) (w s)
  congr 1
  rw [map_zero, Pi.zero_apply, zero_add, sr2lakpt_hom_mat]
  simp [sr2lakptNO]

/-- The omitted scan of `w`. -/
def sr2lakptGO (w : SrSites17 lay.mO) : ℕ → ℕ :=
  sr2lakptScG lay.mO lay.dZ (sr2lakptMat (sr2lakptNO φ)) (sr2lakptSN w)

theorem sr2lakpt_GO_eq (w : SrSites17 lay.mO) :
    ∀ t < 17 ^ lay.dZ, sr2lakptGO φ w t =
      sr2lagCodeS lay.mO ((sr2lagAct φ).O 0 (-(sr2lakptDecV lay.dZ t)) w) := fun t ht => by
  unfold sr2lakptGO; rw [sr2lakpt_scG_code _ _ ht, sr2lakpt_NO_act]

/-- **The omitted scan's best value is the code of `PRep w`.** -/
theorem sr2lakpt_pure_best (w : SrSites17 lay.mO) :
    sr2lakptBest (sr2lakptGO φ w) (2 ^ (17 * lay.mO)) (17 ^ lay.dZ) =
      sr2lagCodeS lay.mO (sr2lagPRep φ w) := by
  obtain ⟨h, -⟩ := sr2lakpt_scan_group (fun k => (sr2lagAct φ).O 0 (-k) w) (sr2lakpt_GO_eq φ w)
    (fun i => sr2lakpt_scG_lt _ _ _ _ i)
  rw [h, sr2lakpt_codePRep]
  refine sr2lakpt_min'_congr ?_ _ _
  ext c
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨x, hx⟩ => ⟨-x, hx⟩, fun ⟨x, hx⟩ => ⟨-x, by rw [neg_neg]; exact hx⟩⟩

theorem sr2lakpt_CK_O (u : SrSites17 lay.mF) (v : SrSites17 lay.mO) :
    (sr2lagAct φ).O 0 (sr2lagCK φ u v) (sr2lagCB φ u v) =
      (sr2lagAct φ).O (-(sr2lagCX φ u)) 0 v := by
  unfold sr2lagCK sr2lagCB sr2lagCX
  letI := sr2lagOrdS lay.mF; letI := sr2lagOrdS lay.mO
  letI := sr2lagOrdV lay.dX; letI := sr2lagOrdV lay.dZ
  unfold canonK
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (canonK_fiber_nonempty _ u v))).2

theorem sr2lakpt_CK_le (u : SrSites17 lay.mF) (v : SrSites17 lay.mO) (k : Fin lay.dZ → ZMod 17)
    (hk : (sr2lagAct φ).O 0 k (sr2lagCB φ u v) = (sr2lagAct φ).O (-(sr2lagCX φ u)) 0 v) :
    sr2lagCodeV lay.dZ (sr2lagCK φ u v) ≤ sr2lagCodeV lay.dZ k := by
  unfold sr2lagCK
  letI := sr2lagOrdS lay.mF; letI := sr2lagOrdS lay.mO
  letI := sr2lagOrdV lay.dX; letI := sr2lagOrdV lay.dZ
  unfold canonK
  refine (Finset.min'_le _ k ?_ : _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hk

/-- **The omitted scan of `w = O (−CX u) 0 v` has first argmin the code of `CK u v`.** -/
theorem sr2lakpt_pure_arg (u : SrSites17 lay.mF) (v : SrSites17 lay.mO) :
    sr2lakptArgB (sr2lakptGO φ ((sr2lagAct φ).O (-(sr2lagCX φ u)) 0 v)) (2 ^ (17 * lay.mO))
        (17 ^ lay.dZ) = sr2lagCodeV lay.dZ (sr2lagCK φ u v) := by
  set w := (sr2lagAct φ).O (-(sr2lagCX φ u)) 0 v
  obtain ⟨-, h1, h2, h3⟩ := sr2lakpt_scan_group (fun k => (sr2lagAct φ).O 0 (-k) w)
    (sr2lakpt_GO_eq φ w) (fun i => sr2lakpt_scG_lt _ _ _ _ i)
  have hw : sr2lagCB φ u v = sr2lagPRep φ w := sr2lakpt_CB φ u v
  rw [sr2lakpt_pure_best, sr2lakpt_dec_code, ← hw] at h2
  set t₀ := sr2lakptArgB (sr2lakptGO φ w) (2 ^ (17 * lay.mO)) (17 ^ lay.dZ)
  have key : ∀ y : Fin lay.dZ → ZMod 17,
      (sr2lagAct φ).O 0 y (sr2lagCB φ u v) = w ↔ (sr2lagAct φ).O 0 (-y) w = sr2lagCB φ u v := by
    intro y
    constructor
    · intro h
      calc (sr2lagAct φ).O 0 (-y) w = (sr2lagAct φ).O 0 (-y) ((sr2lagAct φ).O 0 y (sr2lagCB φ u v)) :=
            by rw [h]
        _ = sr2lagCB φ u v := by
          rw [← (sr2lagAct φ).O_add, add_zero, neg_add_cancel, (sr2lagAct φ).O_zero]
    · intro h
      calc (sr2lagAct φ).O 0 y (sr2lagCB φ u v) = (sr2lagAct φ).O 0 y ((sr2lagAct φ).O 0 (-y) w) :=
            by rw [h]
        _ = w := by rw [← (sr2lagAct φ).O_add, add_zero, add_neg_cancel, (sr2lagAct φ).O_zero]
  have hle := sr2lakpt_CK_le φ u v _ ((key _).2 h2)
  rw [sr2lakpt_codeV_decV _ h1] at hle
  by_contra hne
  have hlt : sr2lagCodeV lay.dZ (sr2lagCK φ u v) < t₀ := lt_of_le_of_ne hle (Ne.symm hne)
  apply h3 _ hlt
  rw [sr2lakpt_decV_codeV, (key _).1 (sr2lakpt_CK_O φ u v), h2]

theorem sr2lakpt_pure_dig (u : SrSites17 lay.mF) (v : SrSites17 lay.mO) (l : Fin lay.dZ) :
    sr2lakptDig (sr2lakptArgB (sr2lakptGO φ ((sr2lagAct φ).O (-(sr2lagCX φ u)) 0 v))
        (2 ^ (17 * lay.mO)) (17 ^ lay.dZ)) l = (sr2lagCK φ u v l).val := by
  rw [sr2lakpt_pure_arg, sr2lakpt_dig_codeV]

end Pure

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, point data: what the global passes store (`ModSr2LayAffineKindRamFrPtsGlob`)

Prefix `sr2lakpt`. The pass (ModSr2LayAffineKindRamFrPtsPass) visits the word codes `c` with the
digits `sr2lakptDigR c`, which are the site numbers of the word `sr2lakptDec m c`
(`sr2lakpt_digR_SN`). Hence, with the matrix of `−PF` (`sr2lakpt_glob_fixed`):

    MIN[c] = codeS (CA (Dec c)),   ARGT[c·dX + l] = (CX (Dec c) l).val,

and with the matrix of `−PO` (`sr2lakpt_glob_pure`): `MIN[c] = codeS (PRep (Dec c))`, and for
`Dec c = O (−CX u) 0 v` the argmin digits are those of `CK u v`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lakpt_digR_SN (m : ℕ) {c s : ℕ} (hc : c < 2 ^ (17 * m)) (hs : s < m) :
    sr2lakptDigR c s = sr2lakptSN (sr2lakptDec m c) s := by
  have hc' : c < (2 ^ 17) ^ m := by rwa [← pow_mul]
  unfold sr2lakptSN sr2lakptDigR
  rw [dif_pos hs]
  unfold sr2lakptW sr2lakptDec
  rw [Equiv.apply_symm_apply]
  have : (Fin.ofNat ((2 ^ 17) ^ m) c : Fin ((2 ^ 17) ^ m)) = ⟨c, hc'⟩ :=
    Fin.ext (by rw [Fin.val_ofNat]; exact Nat.mod_eq_of_lt hc')
  rw [this, finFunctionFinEquiv_symm_apply_val]

theorem sr2lakpt_scG_congr (m d : ℕ) (mat : ℕ → ℕ → ℕ) {dec dec' : ℕ → ℕ}
    (h : ∀ s < m, dec s = dec' s) : sr2lakptScG m d mat dec = sr2lakptScG m d mat dec' := by
  funext t
  unfold sr2lakptScG sr2lakptScW
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [h s (Finset.mem_range.1 hs)]

theorem sr2lakpt_GP_SN (m d : ℕ) (mat : ℕ → ℕ → ℕ) {c : ℕ} (hc : c < 2 ^ (17 * m)) :
    sr2lakptGP m d mat c = sr2lakptScG m d mat (sr2lakptSN (sr2lakptDec m c)) :=
  sr2lakpt_scG_congr m d mat fun _ hs => sr2lakpt_digR_SN m hc hs

section Glob

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- **The fixed pass stores the fixed representatives and transporters.** -/
theorem sr2lakpt_glob_fixed {c : ℕ} (hc : c < 2 ^ (17 * lay.mF)) :
    sr2lakptBest (sr2lakptGP lay.mF lay.dX (sr2lakptMat (sr2lakptNF φ)) c) (2 ^ (17 * lay.mF))
        (17 ^ lay.dX) = sr2lagCodeS lay.mF (sr2lagCA φ (sr2lakptDec lay.mF c)) ∧
    ∀ l : Fin lay.dX,
      sr2lakptDig (sr2lakptArgB (sr2lakptGP lay.mF lay.dX (sr2lakptMat (sr2lakptNF φ)) c)
        (2 ^ (17 * lay.mF)) (17 ^ lay.dX)) l = (sr2lagCX φ (sr2lakptDec lay.mF c) l).val := by
  rw [sr2lakpt_GP_SN _ _ _ hc]
  exact ⟨sr2lakpt_fixed_best φ _, sr2lakpt_fixed_dig φ _⟩

/-- **The omitted pass stores the pure representatives and the canonical `k`.** -/
theorem sr2lakpt_glob_pure {c : ℕ} (hc : c < 2 ^ (17 * lay.mO)) :
    sr2lakptBest (sr2lakptGP lay.mO lay.dZ (sr2lakptMat (sr2lakptNO φ)) c) (2 ^ (17 * lay.mO))
        (17 ^ lay.dZ) = sr2lagCodeS lay.mO (sr2lagPRep φ (sr2lakptDec lay.mO c)) := by
  rw [sr2lakpt_GP_SN _ _ _ hc]
  exact sr2lakpt_pure_best φ _

theorem sr2lakpt_glob_pureK (u : SrSites17 lay.mF) (v : SrSites17 lay.mO) (l : Fin lay.dZ) :
    sr2lakptDig (sr2lakptArgB (sr2lakptGP lay.mO lay.dZ (sr2lakptMat (sr2lakptNO φ))
        (sr2lagCodeS lay.mO ((sr2lagAct φ).O (-(sr2lagCX φ u)) 0 v)))
        (2 ^ (17 * lay.mO)) (17 ^ lay.dZ)) l = (sr2lagCK φ u v l).val := by
  have hc : sr2lagCodeS lay.mO ((sr2lagAct φ).O (-(sr2lagCX φ u)) 0 v) < 2 ^ (17 * lay.mO) := by
    rw [pow_mul]; exact sr2lakpt_codeS_lt _ _
  rw [sr2lakpt_GP_SN _ _ _ hc, sr2lakpt_dec_code]
  exact sr2lakpt_pure_dig φ u v l

end Glob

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
# W16(a) affine kind RAM, point data: the mod-17 table and the fixed matrix
(`ModSr2LayAffineKindRamFrPtsMat`)

Prefix `sr2lakpt`.
* `sr2lakptMtN_meets`: args `[MT, n]`, `MT[j] := j % 17` for `j < n` (a running remainder).
* `sr2lakptNeg_meets`: args `[n, MAT, FR, MT]`, `MAT[j] := MT[17 − MT[FR[j]]]` for `j < n`, i.e.
  `(17 − FR[j] % 17) % 17`, the value of `−(FR[j] : ZMod 17)` (`sr2lakpt_negv`). With the E digits
  (`FR[0 .. mF·dX)`) this is the matrix of `−PF` read by the fixed pass.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- Args `[MT, n]`; counter `2`, remainder `3`. -/
def sr2lakptMtNBody : Stmt :=
  .set 3 (k 0) ;;
  Stmt.for 2 (v 1)
    (.store (v 0 +' v 2) (v 3) ;; .set 3 (v 3 +' k 1) ;;
     .ite (.lt (v 3) (k 17)) .skip (.set 3 (k 0))) ;;
  .set 0 (k 0)

def sr2lakptMtNT (n : ℕ) : ℕ := 40 * n + 20

set_option maxHeartbeats 4000000 in
/-- **The mod-17 table.** -/
theorem sr2lakptMtN_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lakptMtNBody) (hstd : Std lim) {μ : ℕ → ℤ} {MT n : ℕ}
    (hs : MT + n ≤ lim.space) :
    Meets lim P p d [(MT : ℤ), (n : ℤ)] μ (sr2lakptMtNT n) fun r μ' =>
      r = 0 ∧ μ' = sr2lakptPut μ MT n fun j => ((j % 17 : ℕ) : ℤ) := by
  refine Meets.of_body hp ?_
  unfold sr2lakptMtNBody sr2lakptMtNT
  have hsw := hstd.space_le
  have hcw := hstd.const_le
  set L0 : List ℤ := [(MT : ℤ), (n : ℤ)] with hL0
  let I : ℕ → State → Prop := fun c σ =>
    σ = ⟨frame (L0 ++ [(c : ℤ), ((c % 17 : ℕ) : ℤ)]), sr2lakptPut μ MT c fun j => ((j % 17 : ℕ) : ℤ)⟩
  refine Ends.setToThen 0 ?_ (by light_side [hL0]) (by light_time)
  refine Ends.next (n * 30 + 6)
    (Ends.forVar I n (fun _ => 22) ?start ?round ?done ?bound (by
      have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
      omega) (by simp [Expr.cost] <;> omega)) (by simp [Expr.cost]; omega)
  case start =>
    show _ = _
    simp only [State.mk.injEq, sr2lakpt_put_zero, and_true]
    funext i
    simp only [hL0, setLocal, frame, Function.update_apply]
    rcases i with _ | _ | _ | _ | i <;> simp
  case bound =>
    rintro c σ hc - rfl
    simp [hL0, frame]
  case done =>
    rintro σ - rfl
    exact Ends.setLast ⟨rfl, rfl⟩ (by simp; omega) (by simp only [Expr.cost]; omega)
  case round =>
    rintro c σ hc - rfl
    have h17 : ((c % 17 : ℕ) : ℤ) < 17 := by have := Nat.mod_lt c (show 17 > 0 by norm_num); omega
    refine Ends.storeToThen (MT + c) ((c % 17 : ℕ) : ℤ) ?_ (by light_side [hL0]) (by light_time)
    refine Ends.setToThen (((c % 17 : ℕ) : ℤ) + 1) ?_ (by light_side [hL0]) (by light_time)
    refine Ends.iteLast (fun hc' => ?_) (fun hc' => ?_) (by light_side [hL0]) (by light_time)
    · refine Ends.skip ⟨by simp [hL0], ?_⟩
      have hlt : c % 17 + 1 < 17 := by
        have : ((c % 17 : ℕ) : ℤ) + 1 < 17 := by simpa [hL0, frame] using hc'
        omega
      show _ = _
      simp only [State.mk.injEq]
      refine ⟨?_, sr2lakpt_put_succ μ MT c _⟩
      funext i
      simp only [hL0, setLocal, frame, Function.update_apply]
      rcases i with _ | _ | _ | _ | i <;> simp <;> omega
    · refine Ends.setTo 0 ⟨by simp [hL0], ?_⟩ (by light_side [hL0]) (by light_time)
      have hge : ¬ c % 17 + 1 < 17 := by
        intro h; apply hc'
        have : ((c % 17 : ℕ) : ℤ) + 1 < 17 := by exact_mod_cast h
        simpa [hL0, frame] using this
      show _ = _
      simp only [State.mk.injEq]
      refine ⟨?_, sr2lakpt_put_succ μ MT c _⟩
      funext i
      simp only [hL0, setLocal, frame, Function.update_apply]
      rcases i with _ | _ | _ | _ | i <;> simp <;> omega

/-- The value of `−x` in `F₁₇`. -/
theorem sr2lakpt_negv (x : ℕ) : (-((x : ℕ) : ZMod 17)).val = (17 - x % 17) % 17 := by
  rw [ZMod.neg_val', ZMod.val_natCast]

/-- Args `[n, MAT, FR, MT]`; counter `4`. -/
def sr2lakptNegBody : Stmt :=
  Stmt.for 4 (v 0) (.store (v 1 +' v 4) (M (v 3 +' (k 17 -' M (v 3 +' M (v 2 +' v 4)))))) ;;
  .set 0 (k 0)

def sr2lakptNegT (n : ℕ) : ℕ := 30 * n + 10

set_option maxHeartbeats 4000000 in
/-- **Negated residues of a digit array.** -/
theorem sr2lakptNeg_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lakptNegBody) (hstd : Std lim) {μ : ℕ → ℤ} {n MAT FR MT R : ℕ}
    (D : ℕ → ℕ) (hD : ∀ j < n, μ (FR + j) = D j) (hDR : ∀ j < n, D j < R) (hR : 18 ≤ R)
    (hMT : ∀ i < R, μ (MT + i) = ((i % 17 : ℕ) : ℤ))
    (hsA : MAT + n ≤ lim.space) (hsF : FR + n ≤ lim.space) (hsM : MT + R ≤ lim.space)
    (hAF : MAT + n ≤ FR ∨ FR + n ≤ MAT) (hAM : MAT + n ≤ MT ∨ MT + R ≤ MAT) :
    Meets lim P p d [(n : ℤ), (MAT : ℤ), (FR : ℤ), (MT : ℤ)] μ (sr2lakptNegT n) fun r μ' =>
      r = 0 ∧ μ' = sr2lakptPut μ MAT n fun j => (((17 - D j % 17) % 17 : ℕ) : ℤ) := by
  refine Meets.of_body hp ?_
  unfold sr2lakptNegBody sr2lakptNegT
  have hsw := hstd.space_le
  have hcw := hstd.const_le
  set L0 : List ℤ := [(n : ℤ), (MAT : ℤ), (FR : ℤ), (MT : ℤ)] with hL0
  let f : ℕ → ℤ := fun j => (((17 - D j % 17) % 17 : ℕ) : ℤ)
  let I : ℕ → State → Prop := fun c σ =>
    σ = ⟨frame (L0 ++ [(c : ℤ)]), sr2lakptPut μ MAT c f⟩
  refine Ends.next (n * 26 + 6)
    (Ends.forVar I n (fun _ => 18) ?start ?round ?done ?bound (by
      have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
      omega) (by simp [Expr.cost] <;> omega)) (by omega)
  case start =>
    show _ = _
    simp only [State.mk.injEq, sr2lakpt_put_zero, and_true]
    rw [update_frame_setLocal]
    funext i
    simp only [hL0, setLocal, frame]
    rcases i with _ | _ | _ | _ | _ | i <;> simp
  case bound =>
    rintro c σ hc - rfl
    simp [hL0, frame]
  case done =>
    rintro σ - rfl
    exact Ends.setLast ⟨rfl, rfl⟩ (by simp; omega) (by simp only [Expr.cost]; omega)
  case round =>
    rintro c σ hc - rfl
    have hDc := hDR c hc
    have r1 : sr2lakptPut μ MAT c f (FR + c) = (D c : ℤ) := by
      rw [sr2lakpt_put_out _ _ _ _ (by omega)]; exact hD c hc
    have r2 : sr2lakptPut μ MAT c f (MT + D c) = ((D c % 17 : ℕ) : ℤ) := by
      rw [sr2lakpt_put_out _ _ _ _ (by omega)]; exact hMT _ hDc
    have hm := Nat.mod_lt (D c) (show 17 > 0 by norm_num)
    have r3 : sr2lakptPut μ MAT c f (MT + (17 - D c % 17)) = (((17 - D c % 17) % 17 : ℕ) : ℤ) := by
      rw [sr2lakpt_put_out _ _ _ _ (by omega)]; exact hMT _ (by omega)
    have r1' : sr2lakptPut μ MAT c f (FR + c) = ((D c : ℕ) : ℤ) := r1
    have e3 : ((MT : ℤ) + (17 - ((D c : ℕ) : ℤ) % 17)).toNat = MT + (17 - D c % 17) := by omega
    have r3' : sr2lakptPut μ MAT c f ((MT : ℤ) + (17 - ((D c : ℕ) : ℤ) % 17)).toNat =
        (((17 - D c % 17) % 17 : ℕ) : ℤ) := by rw [e3]; exact r3
    refine Ends.storeTo (MAT + c) (((17 - D c % 17) % 17 : ℕ) : ℤ) ?_
      (by light_side [hL0, r1, r2, r3, r3']) (by light_time)
    refine ⟨by simp [hL0], ?_⟩
    show _ = _
    simp only [State.mk.injEq]
    refine ⟨?_, sr2lakpt_put_succ μ MAT c f⟩
    rw [update_frame_setLocal]
    simp [hL0]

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
# W16(a) affine kind RAM, point data: the fixed matrix from the digits (`ModSr2LayAffineKindRamFrPtsMatB`)

Prefix `sr2lakpt`. `sr2lakptNeg_meets` on the digits `D = sr2lagD φ`, `n = mF·dX`, writes the matrix
read by the fixed pass: `MAT[s·dX + l] = sr2lakptMat (sr2lakptNF φ) s l` (`sr2lakpt_NF_mat`,
`sr2lakpt_NF_put`). The E digits are the first family (`sr2lakpt_offP_le`), and digits are below
the radix (`sr2lakpt_D_lt`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2lakpt_offP_le : lay.mF * lay.dX ≤ sr2lagND lay := by
  unfold sr2lagND sr2lagOffOF sr2lagOffFF sr2lagOffT sr2lagOffP
  omega

theorem sr2lakpt_D_lt (j : ℕ) : sr2lagD φ j < sr2lagRad lay := by
  unfold sr2lagD
  split_ifs
  · exact (φ _).isLt
  · unfold sr2lagRad; positivity

theorem sr2lakpt_NF_mat {s l : ℕ} (hs : s < lay.mF) (hl : l < lay.dX) :
    sr2lakptMat (sr2lakptNF φ) s l = (17 - sr2lagD φ (s * lay.dX + l) % 17) % 17 := by
  simp only [sr2lakptMat, dif_pos (And.intro hs hl), sr2lakptNF, sr2lagE, sr2lagF17]
  rw [sr2lakpt_negv, Nat.mod_mod]

/-- **The memory after `sr2lakptNeg_meets` is the fixed matrix.** -/
theorem sr2lakpt_NF_put (μ : ℕ → ℤ) (MAT : ℕ) {s l : ℕ} (hs : s < lay.mF) (hl : l < lay.dX) :
    sr2lakptPut μ MAT (lay.mF * lay.dX)
        (fun j => (((17 - sr2lagD φ j % 17) % 17 : ℕ) : ℤ)) (MAT + s * lay.dX + l) =
      sr2lakptMat (sr2lakptNF φ) s l := by
  have hsl : s * lay.dX + l < lay.mF * lay.dX := by
    have : (s + 1) * lay.dX ≤ lay.mF * lay.dX := Nat.mul_le_mul_right _ hs
    nlinarith
  rw [add_assoc, sr2lakpt_put_in _ _ _ _ hsl, sr2lakpt_NF_mat φ hs hl]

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
# W16(a) affine kind RAM, point data: a global pass with its own tables (`ModSr2LayAffineKindRamFrPtsTP`)

Prefix `sr2lakptTP`. `sr2lakptTPBody`, args `[m, d, MAT, SC, NX, NC]`: the matrix `mat` lies at
`MAT` (`MAT[s·d + l]`, below `SC`). The procedure builds its read tables in the scratch above its
outputs and runs the pass (ModSr2LayAffineKindRamFrPtsPass). Layout from `SC`:

    MIN  = SC            (NC cells)        MIN[c]
    ARGT = SC + NC       (NC·d cells)      ARGT[c·d + l]
    E    = SC + NC + NC·d: MT (289), ROT (17·2^17), RS (d), RS2 (m), XD (d), DEC (m)

`sr2lakptTP_meets`: the outputs of the pass at `SC`, `SC + NC`, every cell below `SC` kept.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- `289 + 17·2^17`: the offset of RS above `E`. -/
def sr2lakptTPK : ℕ := 2228513

theorem sr2lakptTPK_eq : sr2lakptTPK = 289 + 17 * 2 ^ 17 := rfl

/-- The procedure indices of a table pass. -/
structure Sr2lakptTPIx where
  mt : ℕ
  rot : ℕ
  fill : ℕ
  pass : ℕ
  scan : ℕ
  code : ℕ
  copy : ℕ
  inc : ℕ
  dot : ℕ

/-- Args `0 m, 1 d, 2 MAT, 3 SC, 4 NX, 5 NC`; local `6 = E`, `7` junk. -/
def sr2lakptTPBody (x : Sr2lakptTPIx) : Stmt :=
  .set 6 (v 3 +' v 5 +' v 5 *' v 1) ;;
  .call x.mt [v 6] 7 ;;
  .call x.rot [v 6 +' k 289] 7 ;;
  .call x.fill [v 1, v 6 +' k 2228513, k 17] 7 ;;
  .call x.fill [v 0, v 6 +' k 2228513 +' v 1, k 131072] 7 ;;
  .call x.pass [v 0, v 1, v 2, v 6 +' k 2228513 +' v 1 +' v 0,
    v 6 +' k 2228513 +' v 1 +' v 0 +' v 1, v 6 +' k 289, v 6, v 6 +' k 2228513, v 4, v 5,
    v 3 +' v 5, v 1, v 3, v 6 +' k 2228513 +' v 1] 7

/-- The program holds the procedures. -/
structure Sr2lakptTPProg (P : Program) (x : Sr2lakptTPIx) : Prop where
  mt : P[x.mt]? = some sr2lakptMtBody
  rot : P[x.rot]? = some sr2lakptRotBody
  fill : P[x.fill]? = some sr2lakptFillBody
  pass : P[x.pass]? = some (sr2lakptPassBody x.fill x.scan x.inc)
  scan : P[x.scan]? = some (sr2lakptScanBody x.fill x.code x.copy x.inc)
  code : P[x.code]? = some (sr2lakptCodeBody x.dot)
  dot : P[x.dot]? = some sr2lakptDotBody
  copy : P[x.copy]? = some sr2lkreCopyBody
  inc : P[x.inc]? = some sr2lakqnIncBody

/-- The first cell after the scratch of a table pass. -/
def sr2lakptTPEnd (m d SC NC : ℕ) : ℕ := SC + NC + NC * d + sr2lakptTPK + 2 * d + 2 * m

/-- Time of a table pass. -/
def sr2lakptTPT (m d NX NC : ℕ) : ℕ :=
  sr2lakptMtT + sr2lakptRotT + sr2lakptFillT d + sr2lakptFillT m + sr2lakptPassT m d NX NC + 200

set_option maxHeartbeats 8000000 in
/-- **A global pass with its own tables.** -/
theorem sr2lakptTP_meets {lim : Limits} {P : Program} {p dp : ℕ} {x : Sr2lakptTPIx}
    (hp : P[p]? = some (sr2lakptTPBody x)) (hP : Sr2lakptTPProg P x)
    (hstd : Std lim) (hdp : dp + 4 ≤ lim.depth) {μ : ℕ → ℤ}
    {m d MAT SC NX NC : ℕ} {mat : ℕ → ℕ → ℕ}
    (hMAT : ∀ s < m, ∀ l < d, μ (MAT + s * d + l) = mat s l)
    (hmat : ∀ s < m, ∀ l < d, mat s l < 17)
    (hMS : MAT + m * d ≤ SC) (hNC : NC = 2 ^ (17 * m))
    (hsp : sr2lakptTPEnd m d SC NC ≤ lim.space)
    (hW : ((NC + NX + 2 ^ 17 : ℕ) : ℤ) + lim.space ≤ lim.word) :
    Meets lim P p dp [(m : ℤ), (d : ℤ), (MAT : ℤ), (SC : ℤ), (NX : ℤ), (NC : ℤ)] μ
      (sr2lakptTPT m d NX NC) fun _ μ' =>
      (∀ c < NC, μ' (SC + c) = (sr2lakptBest (sr2lakptGP m d mat c) NC NX : ℤ)) ∧
      (0 < NX → ∀ c < NC, ∀ l < d, μ' (SC + NC + c * d + l) =
        sr2lakptDig (sr2lakptArgB (sr2lakptGP m d mat c) NC NX) l) ∧
      ∀ a < SC, μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lakptTPBody sr2lakptTPT
  unfold sr2lakptTPEnd at hsp
  rw [sr2lakptTPK_eq] at hsp
  have hsw := hstd.space_le
  have hcw := hstd.const_le
  obtain ⟨Q, hQ⟩ : ∃ q, NC * d = q := ⟨_, rfl⟩
  rw [hQ] at hsp
  set E := SC + NC + Q with hE
  have hQw : ((NC : ℤ) * (d : ℤ)) = (Q : ℤ) := by rw [← hQ]; push_cast; ring
  have hEw : (E : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show E ≤ lim.space by omega)) hsw
  have hNCw : (NC : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show NC ≤ lim.space by omega)) hsw
  have hdw : (d : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show d ≤ lim.space by omega)) hsw
  have hQw' : (Q : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show Q ≤ lim.space by omega)) hsw
  have h0 : (0 : ℤ) ≤ (NC : ℤ) * (d : ℤ) := by positivity
  light_set ((E : ℕ) : ℤ) using hE, hQw
  -- 1. the residue table at `E`
  light_call (sr2lakptMt_meets (lim := lim) (P := P) (d := dp + 1) hP.mt (μ := μ) (MT := E)
    (by omega) hsw) with r1 μ1 ⟨c1, k1⟩
  -- 2. the shift table at `E + 289`
  light_call (sr2lakptRot_meets (lim := lim) (P := P) (d := dp + 1) hP.rot (μ := μ1)
    (SH := E + 289) (by omega) hsw) with r2 μ2 ⟨c2, k2⟩
  -- 3. the radices
  light_call (sr2lakptFill_meets (lim := lim) (P := P) (d := dp + 1) hP.fill hstd (μ := μ2)
    (n := d) (A := E + 2228513) (x := 17) (by omega) (by simp; omega)) using sr2lakptFillT
    with r3 μ3 ⟨-, hm3⟩
  subst hm3
  light_call (sr2lakptFill_meets (lim := lim) (P := P) (d := dp + 1) hP.fill hstd
    (μ := sr2lakptPut μ2 (E + 2228513) d fun _ => 17)
    (n := m) (A := E + 2228513 + d) (x := ((2 ^ 17 : ℕ) : ℤ)) (by omega) (by simp; omega))
    using sr2lakptFillT with r4 μ4 ⟨-, hm4⟩
  subst hm4
  set μ4 := sr2lakptPut (sr2lakptPut μ2 (E + 2228513) d fun _ => 17) (E + 2228513 + d) m
    (fun _ => ((2 ^ 17 : ℕ) : ℤ)) with hμ4
  -- reads of the tables
  have g4 : ∀ a, (a < E + 2228513 ∨ E + 2228513 + d + m ≤ a) → μ4 a = μ2 a := fun a ha => by
    rw [hμ4, sr2lakpt_put_out _ _ _ _ (by omega), sr2lakpt_put_out _ _ _ _ (by omega)]
  have g2 : ∀ a, (a < E ∨ E + 2228513 + d + m ≤ a) → μ4 a = μ a := fun a ha => by
    rw [g4 a (by omega), k2 a (by omega), k1 a (by omega)]
  have rMAT : ∀ s < m, ∀ l < d, μ4 (MAT + s * d + l) = mat s l := fun s hs l hl => by
    have : s * d + l < m * d := by
      have : (s + 1) * d ≤ m * d := Nat.mul_le_mul_right _ hs
      nlinarith
    rw [g2 _ (Or.inl (by omega))]; exact hMAT s hs l hl
  have rROT : ∀ i < 17 * 2 ^ 17, μ4 (E + 289 + i) = sr2lakptRotE i := fun i hi => by
    rw [g4 _ (Or.inl (by omega))]; exact c2 i hi
  have rMT : ∀ j < 289, μ4 (E + j) = ((j % 17 : ℕ) : ℤ) := fun j hj => by
    rw [g4 _ (Or.inl (by omega)), k2 _ (Or.inl (by omega))]; exact c1 j hj
  have rRS : ∀ l < d, μ4 (E + 2228513 + l) = 17 := fun l hl => by
    rw [hμ4, sr2lakpt_put_out _ _ _ _ (by omega), sr2lakpt_put_in _ _ _ _ hl]
  have rRS2 : ∀ s < m, μ4 (E + 2228513 + d + s) = ((2 ^ 17 : ℕ) : ℤ) := fun s hs => by
    rw [hμ4, sr2lakpt_put_in _ _ _ _ hs]
  have H : Sr2lakptPassH lim μ4 m d MAT (E + 2228513 + d + m) (E + 2228513 + d + m + d)
      (E + 289) E (E + 2228513) NX NC (SC + NC) d SC (E + 2228513 + d) mat :=
    { hMAT := rMAT, hmat := hmat, hR := rROT, hMT := rMT, hRS := rRS, hRS2 := rRS2,
      hcp := le_rfl, hNC := hNC,
      sA := by omega, sX := by omega, sD := by omega, sR := by omega, sM := by omega,
      sS := by omega, sQ := by omega, sG := by rw [hQ]; omega, sN := by omega,
      wXD := by omega, wXG := by rw [hQ]; omega, wXN := by omega, wDG := by rw [hQ]; omega,
      wDN := by omega, wGN := by rw [hQ]; omega,
      rXA := by omega, rXR := by omega, rXM := by omega, rXS := by omega, rXQ := by omega,
      rDA := by omega, rDR := by omega, rDM := by omega, rDS := by omega, rDQ := by omega,
      rGA := by rw [hQ]; omega, rGR := by rw [hQ]; omega, rGM := by rw [hQ]; omega,
      rGS := by rw [hQ]; omega, rGQ := by rw [hQ]; omega,
      rNA := by omega, rNR := by omega, rNM := by omega, rNS := by omega, rNQ := by omega,
      hW := hW }
  light_call (sr2lakptPass_meets (lim := lim) (P := P) (dp := dp + 1) hP.pass hP.scan hP.fill
    hP.code hP.dot hP.copy hP.inc hstd (by omega) H) using hQw with r5 μ5 ⟨-, hN, hA, hO⟩
  refine ⟨hN, hA, fun a ha => ?_⟩
  show μ5 a = μ a
  rw [hO a ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩,
    g2 a (Or.inl (by omega))]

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
# W16(a) affine kind RAM, point data: the matrix of `−PO` (`ModSr2LayAffineKindRamFrPtsNo`)

Prefix `sr2lakptNo`. The omitted pass reads the matrix `sr2lakptMat (sr2lakptNO φ)` of `−PO`
(ModSr2LayAffineKindRamFrPtsScM). At an omitted site `s = (β, q)` (`τ = ty β`,
`A = ap + tp + nJ` of `τ`) and a column `l < dZ` (`sr2lakpt_NO_val`):

    NO[s, l] = (17 − X % 17) % 17,   X = Σ_{r < ρ_τ} (Lt_τ q (A + r)).val · (P-digit (β, r, dX + l) % 17)

with the P-digit `D(OffP + (off ρ β + r)·dIn + c)`. The expression `sr2lakptNoE lay` computes it
from the layout record, the digits and the site-block table (ModSr2LayAffineKindRamFrPtsSb);
`Lt` is a constant table over the types (`sr2lakptLtT`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-! ## 1. The value -/

section Math

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- The local input offset of the pure digits: `ap + tp + nJ`. -/
def sr2lakptA (τ : Sr2lakTy) : ℕ := τ.ap + τ.tp + τ.nJ

/-- The P digit of block `β`, row `r`, column `c` (as a number). -/
def sr2lakptPv (β r c : ℕ) : ℕ :=
  sr2lagD φ (sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn + c)

/-- The natural number `X` of the `(β, q)` entry in column `l`. -/
def sr2lakptNoX (β q l : ℕ) : ℕ :=
  ∑ r ∈ range (lay.ty β).rho,
    ((lay.ty β).Lt q (sr2lakptA (lay.ty β) + r)).val * (sr2lakptPv φ β r (lay.dX + l) % 17)

theorem sr2lakpt_M_zero (m : ℕ) : sr2lagM φ 0 (fun _ => 0) m = 0 := by
  unfold sr2lagM; split_ifs <;> simp

theorem sr2lakpt_PO_single (s : Fin lay.mO) (l : Fin lay.dZ) :
    sr2lagPO φ (Pi.single l 1) s =
      ((sr2lakptNoX φ (sr2lagOS (lay := lay) s.val).1 (sr2lagOS (lay := lay) s.val).2 l.val : ℕ) :
        ZMod 17) := by
  show sr2lagOH φ 0 (Pi.single l 1) _ _ = _
  set β := (sr2lagOS (lay := lay) s.val).1
  set q := (sr2lagOS (lay := lay) s.val).2
  unfold sr2lagOH sr2lagLoc sr2lakptNoX
  have hn : (lay.ty β).nIn = sr2lakptA (lay.ty β) + (lay.ty β).rho := rfl
  rw [hn, sum_range_add]
  have h1 : ∑ c ∈ range (sr2lakptA (lay.ty β)), (lay.ty β).Lt q c *
      sr2lagInp (lay := lay) β (fun _ => 0) (fun _ => 0) (sr2lagJ φ 0 (fun _ => 0) β)
        (sr2lagPout φ 0 (Pi.single l 1) (fun _ => 0) β) c = 0 := by
    refine sum_eq_zero fun c hc => ?_
    have hc' := mem_range.1 hc
    unfold sr2lakptA at hc'
    unfold sr2lagInp sr2lagJ
    split_ifs <;> simp [sr2lakpt_M_zero]
  rw [h1, zero_add, Nat.cast_sum]
  refine sum_congr rfl fun r _ => ?_
  have hi : sr2lagInp (lay := lay) β (fun _ => 0) (fun _ => 0) (sr2lagJ φ 0 (fun _ => 0) β)
      (sr2lagPout φ 0 (Pi.single l 1) (fun _ => 0) β) (sr2lakptA (lay.ty β) + r) =
      sr2lagPout φ 0 (Pi.single l 1) (fun _ => 0) β r := by
    unfold sr2lagInp sr2lakptA
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    congr 1; omega
  rw [hi]
  have hp : sr2lagPout φ 0 (Pi.single l 1) (fun _ => 0) β r = sr2lagP φ β r (lay.dX + l.val) := by
    unfold sr2lagPout
    simp only [Pi.zero_apply, mul_zero, sum_const_zero, zero_add, add_zero]
    rw [sum_eq_single l (fun i _ hi => by rw [Pi.single_eq_of_ne hi, mul_zero])
      (fun h => absurd (mem_univ l) h), Pi.single_eq_same, mul_one]
  rw [hp]
  unfold sr2lagP sr2lagF17 sr2lakptPv
  push_cast
  rw [ZMod.natCast_val, ZMod.cast_id', id]

/-- **The `−PO` matrix entry.** -/
theorem sr2lakpt_NO_val {s l : ℕ} (hs : s < lay.mO) (hl : l < lay.dZ) :
    sr2lakptMat (sr2lakptNO φ) s l =
      (17 - sr2lakptNoX φ (sr2lagOS (lay := lay) s).1 (sr2lagOS (lay := lay) s).2 l % 17) % 17 := by
  simp only [sr2lakptMat, dif_pos (And.intro hs hl), sr2lakptNO, sr2lakptHomE]
  rw [sr2lakpt_PO_single φ ⟨s, hs⟩ ⟨l, hl⟩, sr2lakpt_negv]

end Math

/-! ## 2. Constant tables -/

section Tabs

variable (lay : Sr2lakLay)

/-- Bounds of the local site and input indices over all types. -/
def sr2lakptLQ : ℕ := ∑ j ∈ range lay.nTy, (lay.tys j).nO
def sr2lakptLC : ℕ := ∑ j ∈ range lay.nTy, (lay.tys j).nIn
def sr2lakptLR : ℕ := ∑ j ∈ range lay.nTy, (lay.tys j).rho

/-- The local tables `Lt` of all types, flattened: `(τ·LQ + q)·LC + c`. -/
def sr2lakptLtT : List ℕ :=
  (List.range (lay.nTy * (sr2lakptLQ lay * sr2lakptLC lay))).map fun i =>
    ((lay.tys (i / (sr2lakptLQ lay * sr2lakptLC lay))).Lt
      (i / sr2lakptLC lay % sr2lakptLQ lay) (i % sr2lakptLC lay)).val

theorem sr2lakpt_ltT_len : (sr2lakptLtT lay).length = lay.nTy * (sr2lakptLQ lay * sr2lakptLC lay) := by
  simp [sr2lakptLtT]

theorem sr2lakpt_le_sumT (f : Sr2lakTy → ℕ) {j : ℕ} (hj : j < lay.nTy) :
    f (lay.tys j) ≤ ∑ i ∈ range lay.nTy, f (lay.tys i) :=
  single_le_sum (f := fun i => f (lay.tys i)) (fun _ _ => Nat.zero_le _) (mem_range.2 hj)

theorem sr2lakpt_ltT_get {j q c : ℕ} (hj : j < lay.nTy) (hq : q < sr2lakptLQ lay)
    (hc : c < sr2lakptLC lay) :
    (sr2lakptLtT lay).getD (j * (sr2lakptLQ lay * sr2lakptLC lay) + q * sr2lakptLC lay + c) 0 =
      ((lay.tys j).Lt q c).val := by
  set Q := sr2lakptLQ lay
  set C := sr2lakptLC lay
  have hi : j * (Q * C) + q * C + c = (j * Q + q) * C + c := by ring
  have hlt : (j * Q + q) * C + c < lay.nTy * (Q * C) := by
    have h1 : (j * Q + q + 1) * C ≤ (j * Q + Q) * C := Nat.mul_le_mul_right _ (by omega)
    have h2 : (j * Q + Q) * C = (j + 1) * (Q * C) := by ring
    have h3 : (j + 1) * (Q * C) ≤ lay.nTy * (Q * C) := Nat.mul_le_mul_right _ hj
    nlinarith
  rw [hi]
  unfold sr2lakptLtT
  rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
  simp only [List.getElem_map, List.getElem_range]
  have hC : 0 < C := by omega
  have e1 : ((j * Q + q) * C + c) % C = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  have e2 : ((j * Q + q) * C + c) / C = j * Q + q := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hC, Nat.div_eq_of_lt hc, zero_add]
  have e3 : ((j * Q + q) * C + c) / (Q * C) = j := by
    rw [mul_comm Q C, ← Nat.div_div_eq_div_mul, e2, Nat.add_comm, mul_comm j Q,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hq, zero_add]
  rw [e1, e2, e3, Nat.add_comm, mul_comm j Q, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]

/-- The word bound of the matrix expressions. -/
def sr2lakptNoK : ℕ :=
  lay.nTy * (sr2lakptLQ lay * sr2lakptLC lay) + 289 * (sr2lakptLR lay + 1) +
    sr2lakptLQ lay * sr2lakptLC lay + sr2lakptLC lay + lay.nTy + 100

end Tabs

/-! ## 3. The expression -/

/-- Levels: `4 l`, `5 s`, `6 LAY`, `7 FR`, `8 β`, `9` block record, `10 τ`, `11 q`, `12 dIn`,
`13` the address of the P digit of row `0`, column `dX + l`; loop index `14 r`. -/
def sr2lakptNoE (lay : Sr2lakLay) : Sr2lnkrexE :=
  lett (ld (add (v 3) (c 0))) <|
  lett (ld (add (v 3) (c 2))) <|
  lett (ld (add (v 3) (c 3))) <|
  lett (ld (add (ld (add (v 3) (c 4))) (v 5))) <|
  lett (add (v 6) (add (c 28) (mul (c 18) (v 8)))) <|
  lett (ld (v 9)) <|
  lett (sub (v 5) (ld (add (v 9) (c 2)))) <|
  lett (ld (add (v 6) (c 11))) <|
  lett (add (add (add (v 7) (ld (add (v 6) (c 12)))) (mul (ld (add (v 9) (c 3))) (v 12)))
    (add (ld (add (v 6) (c 1))) (v 4))) <|
  sr2lnkrexmMd 14 (sub (c 17) (sr2lnkrexmMd 14
    (red .sum (tab (sr2lakptTab lay (·.rho)) (v 10)) (c 0)
      (mul (tab (sr2lakptLtT lay)
          (add (add (mul (v 10) (c (sr2lakptLQ lay * sr2lakptLC lay))) (mul (v 11) (c (sr2lakptLC lay))))
            (add (tab (sr2lakptTab lay sr2lakptA) (v 10)) (v 14))))
        (sr2lnkrexmMd 15 (ld (add (v 13) (mul (v 14) (v 12)))) (c 17))))
    (c 17))) (c 17)

/-- Time of the expression (`R ≥ rad`). -/
def sr2lakptNoT (lay : Sr2lakLay) (R : ℕ) : ℕ :=
  5000 + 100 * sr2lakptNoK lay + 4 * R +
    sr2lakptLR lay * (2000 + 30 * sr2lakptNoK lay + 4 * R)

/-! ## 4. The value of the expression -/

section Val

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lakpt_P_idx_lt {β r c : ℕ} (hβ : β < lay.nB) (hr : r < (lay.ty β).rho)
    (hc : c < lay.dIn) :
    sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn + c < sr2lagND lay := by
  have h1 : lay.off (·.rho) β + r < lay.RHO := by
    have e1 := sr2lakpt_off_succ lay (·.rho) β
    have e2 := sr2lakpt_off_mono lay (·.rho) (show β + 1 ≤ lay.nB by omega)
    unfold Sr2lakLay.RHO Sr2lakLay.tot; omega
  have h2 : (lay.off (·.rho) β + r) * lay.dIn + c < lay.RHO * lay.dIn := by
    have : (lay.off (·.rho) β + r + 1) * lay.dIn ≤ lay.RHO * lay.dIn := Nat.mul_le_mul_right _ h1
    nlinarith
  have h3 : sr2lagOffT lay = sr2lagOffP lay + lay.RHO * lay.dIn := rfl
  unfold sr2lagND sr2lagOffOF sr2lagOffFF
  omega

theorem sr2lakpt_offRho_le {β : ℕ} (hβ : β < lay.nB) : lay.off (·.rho) β ≤ lay.RHO :=
  sr2lakpt_off_mono lay _ hβ.le



end Val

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
# W16(a) affine kind RAM, point data: the matrix of `−PFO` (`ModSr2LayAffineKindRamFrPtsFo`)

Prefix `sr2lakptFo`. The per-point shift `w' = O (−CX U) 0 V` adds, at an omitted site `s`,
`PFO (−x) s = Σ_l NFO[s, l] · x_l` with `NFO = −HomE PFO` (`sr2lakptNFO`). At `s = (β, q)`
(`τ = ty β`) and a column `l < dX` (`sr2lakpt_NFO_val`):

    NFO[s, l] = (17 − Y % 17) % 17,
    Y = Σ_{c < nJ} (Lt q (ap + tp + c)).val · Jv β c l + Σ_{r < ρ} (Lt q (A + r)).val · (P-digit (β, r, l) % 17)

with `m = off nJ β + c` and `Jv = [m = l]` if `m < dX`, else the T digit `D(OffT + (m − dX)·dX + l) % 17`.
The expression `sr2lakptFoE lay` computes it (context `CTX = [s, ·, LAY, FR, SBT]`, as for
`sr2lakptNoE`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-! ## 1. The value -/

section Math

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- The `J` coefficient of column `l` at chunk entry `c` of block `β`. -/
def sr2lakptJv (β c l : ℕ) : ℕ :=
  if lay.off (·.nJ) β + c < lay.dX then (if lay.off (·.nJ) β + c = l then 1 else 0)
  else sr2lagD φ (sr2lagOffT lay + (lay.off (·.nJ) β + c - lay.dX) * lay.dX + l) % 17

/-- The `J` part of the `(β, q)` entry in column `l`. -/
def sr2lakptFoJ (β q l : ℕ) : ℕ :=
  ∑ c ∈ range (lay.ty β).nJ,
    ((lay.ty β).Lt q ((lay.ty β).ap + (lay.ty β).tp + c)).val * sr2lakptJv φ β c l

/-- The pure part of the `(β, q)` entry in column `l`. -/
def sr2lakptFoP (β q l : ℕ) : ℕ :=
  ∑ r ∈ range (lay.ty β).rho,
    ((lay.ty β).Lt q (sr2lakptA (lay.ty β) + r)).val * (sr2lakptPv φ β r l % 17)

/-- The `(β, q)` entry in column `l`, as a number. -/
def sr2lakptFoX (β q l : ℕ) : ℕ := sr2lakptFoJ φ β q l + sr2lakptFoP φ β q l

theorem sr2lakpt_Jv_cast (β c : ℕ) (l : Fin lay.dX) :
    sr2lagJ φ (Pi.single l 1) (fun _ => 0) β c = ((sr2lakptJv φ β c l.val : ℕ) : ZMod 17) := by
  unfold sr2lagJ sr2lagM sr2lakptJv
  by_cases hm : lay.off (·.nJ) β + c < lay.dX
  · rw [dif_pos hm, if_pos hm]
    by_cases he : lay.off (·.nJ) β + c = l.val
    · rw [if_pos he, show (⟨lay.off (·.nJ) β + c, hm⟩ : Fin lay.dX) = l from Fin.ext he,
        Pi.single_eq_same]; simp
    · rw [if_neg he, Pi.single_eq_of_ne (fun h => he (congrArg Fin.val h))]; simp
  · rw [dif_neg hm, if_neg hm, zero_add]
    rw [sum_eq_single l (fun i _ hi => by rw [Pi.single_eq_of_ne hi, mul_zero])
      (fun h => absurd (mem_univ l) h), Pi.single_eq_same, mul_one]
    unfold sr2lagT sr2lagF17
    rfl

theorem sr2lakpt_PFO_single (s : Fin lay.mO) (l : Fin lay.dX) :
    sr2lagPFO φ (Pi.single l 1) s =
      ((sr2lakptFoX φ (sr2lagOS (lay := lay) s.val).1 (sr2lagOS (lay := lay) s.val).2 l.val : ℕ) :
        ZMod 17) := by
  show sr2lagOH φ (Pi.single l 1) 0 _ _ = _
  set β := (sr2lagOS (lay := lay) s.val).1
  set q := (sr2lagOS (lay := lay) s.val).2
  unfold sr2lagOH sr2lagLoc sr2lakptFoX sr2lakptFoJ sr2lakptFoP
  have hn : (lay.ty β).nIn = ((lay.ty β).ap + (lay.ty β).tp) + (lay.ty β).nJ + (lay.ty β).rho := rfl
  rw [hn, sum_range_add, sum_range_add]
  have h1 : ∑ c ∈ range ((lay.ty β).ap + (lay.ty β).tp), (lay.ty β).Lt q c *
      sr2lagInp (lay := lay) β (fun _ => 0) (fun _ => 0) (sr2lagJ φ (Pi.single l 1) (fun _ => 0) β)
        (sr2lagPout φ (Pi.single l 1) 0 (fun _ => 0) β) c = 0 := by
    refine sum_eq_zero fun c hc => ?_
    have hc' := mem_range.1 hc
    unfold sr2lagInp
    split_ifs <;> first | simp | omega
  rw [h1, zero_add, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  congr 1
  · refine sum_congr rfl fun c hc => ?_
    have hc' := mem_range.1 hc
    have hi : sr2lagInp (lay := lay) β (fun _ => 0) (fun _ => 0)
        (sr2lagJ φ (Pi.single l 1) (fun _ => 0) β) (sr2lagPout φ (Pi.single l 1) 0 (fun _ => 0) β)
        ((lay.ty β).ap + (lay.ty β).tp + c) = sr2lagJ φ (Pi.single l 1) (fun _ => 0) β c := by
      unfold sr2lagInp
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      congr 1; omega
    rw [hi, sr2lakpt_Jv_cast, Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', id]
  · refine sum_congr rfl fun r _ => ?_
    have hi : sr2lagInp (lay := lay) β (fun _ => 0) (fun _ => 0)
        (sr2lagJ φ (Pi.single l 1) (fun _ => 0) β) (sr2lagPout φ (Pi.single l 1) 0 (fun _ => 0) β)
        ((lay.ty β).ap + (lay.ty β).tp + (lay.ty β).nJ + r) =
        sr2lagPout φ (Pi.single l 1) 0 (fun _ => 0) β r := by
      unfold sr2lagInp
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      congr 1; omega
    rw [hi]
    have hp : sr2lagPout φ (Pi.single l 1) 0 (fun _ => 0) β r = sr2lagP φ β r l.val := by
      unfold sr2lagPout
      simp only [Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
      rw [sum_eq_single l (fun i _ hi => by rw [Pi.single_eq_of_ne hi, mul_zero])
        (fun h => absurd (mem_univ l) h), Pi.single_eq_same, mul_one]
    rw [hp]
    unfold sr2lagP sr2lagF17 sr2lakptPv sr2lakptA
    push_cast
    rw [ZMod.natCast_val, ZMod.cast_id', id]

/-- The matrix of `−PFO`. -/
def sr2lakptNFO : Fin lay.mO → Fin lay.dX → ZMod 17 := fun s i => -sr2lakptHomE (sr2lagPFO φ) s i

/-- `PFO (−x) = Σ_l NFO[·, l] · x_l`. -/
theorem sr2lakpt_NFO_act (x : Fin lay.dX → ZMod 17) (s : Fin lay.mO) :
    sr2lagPFO φ (-x) s = ∑ i : Fin lay.dX, sr2lakptNFO φ s i * x i := by
  rw [sr2lakpt_hom_mat]
  simp only [sr2lakptNFO, Pi.neg_apply, mul_neg, neg_mul]

/-- **The `−PFO` matrix entry.** -/
theorem sr2lakpt_NFO_val {s l : ℕ} (hs : s < lay.mO) (hl : l < lay.dX) :
    sr2lakptMat (sr2lakptNFO φ) s l =
      (17 - sr2lakptFoX φ (sr2lagOS (lay := lay) s).1 (sr2lagOS (lay := lay) s).2 l % 17) % 17 := by
  simp only [sr2lakptMat, dif_pos (And.intro hs hl), sr2lakptNFO, sr2lakptHomE]
  rw [sr2lakpt_PFO_single φ ⟨s, hs⟩ ⟨l, hl⟩, sr2lakpt_negv]

end Math

/-! ## 2. Constants and the expression -/

section Tabs

variable (lay : Sr2lakLay)

/-- The bound of the `J` chunk lengths over all types. -/
def sr2lakptLJ : ℕ := ∑ j ∈ range lay.nTy, (lay.tys j).nJ

/-- `ap + tp` of a type. -/
def sr2lakptApTp (τ : Sr2lakTy) : ℕ := τ.ap + τ.tp

/-- The word bound of the `−PFO` expression. -/
def sr2lakptFoK : ℕ := sr2lakptNoK lay + 289 * (sr2lakptLJ lay + 1)

end Tabs

/-- Levels: `4 l`, `5 s`, `6 LAY`, `7 FR`, `8 β`, `9` block record, `10 τ`, `11 q`, `12 dIn`,
`13` the address of the P digit of row `0`, column `l`, `14 dX`, `15 off nJ β`, `16 FR + OffT + l`;
loop index `17`. -/
def sr2lakptFoE (lay : Sr2lakLay) : Sr2lnkrexE :=
  lett (ld (add (v 3) (c 0))) <|
  lett (ld (add (v 3) (c 2))) <|
  lett (ld (add (v 3) (c 3))) <|
  lett (ld (add (ld (add (v 3) (c 4))) (v 5))) <|
  lett (add (v 6) (add (c 28) (mul (c 18) (v 8)))) <|
  lett (ld (v 9)) <|
  lett (sub (v 5) (ld (add (v 9) (c 2)))) <|
  lett (ld (add (v 6) (c 11))) <|
  lett (add (add (add (v 7) (ld (add (v 6) (c 12)))) (mul (ld (add (v 9) (c 3))) (v 12))) (v 4)) <|
  lett (ld (add (v 6) (c 1))) <|
  lett (ld (add (v 9) (c 4))) <|
  lett (add (add (v 7) (ld (add (v 6) (c 13)))) (v 4)) <|
  sr2lnkrexmMd 17 (sub (c 17) (sr2lnkrexmMd 17
    (add
      (red .sum (tab (sr2lakptTab lay (·.nJ)) (v 10)) (c 0)
        (mul (tab (sr2lakptLtT lay)
            (add (add (mul (v 10) (c (sr2lakptLQ lay * sr2lakptLC lay))) (mul (v 11) (c (sr2lakptLC lay))))
              (add (tab (sr2lakptTab lay sr2lakptApTp) (v 10)) (v 17))))
          (Sr2lnkrexE.lt (add (v 15) (v 17)) (v 14)
            (Sr2lnkrexE.eq (add (v 15) (v 17)) (v 4) (c 1) (c 0))
            (sr2lnkrexmMd 18 (ld (add (v 16) (mul (sub (add (v 15) (v 17)) (v 14)) (v 14)))) (c 17)))))
      (red .sum (tab (sr2lakptTab lay (·.rho)) (v 10)) (c 0)
        (mul (tab (sr2lakptLtT lay)
            (add (add (mul (v 10) (c (sr2lakptLQ lay * sr2lakptLC lay))) (mul (v 11) (c (sr2lakptLC lay))))
              (add (tab (sr2lakptTab lay sr2lakptA) (v 10)) (v 17))))
          (sr2lnkrexmMd 18 (ld (add (v 13) (mul (v 17) (v 12)))) (c 17)))))
    (c 17))) (c 17)

/-- Time of the expression (`R ≥ rad`). -/
def sr2lakptFoT (lay : Sr2lakLay) (R : ℕ) : ℕ :=
  8000 + 100 * sr2lakptFoK lay + 4 * R +
    (sr2lakptLR lay + sr2lakptLJ lay) * (2000 + 30 * sr2lakptFoK lay + 4 * R)

theorem sr2lakpt_foE_dep (lay : Sr2lakLay) : 5 + sr2lnkrexDep (sr2lakptFoE lay) ≤ 60 := by
  simp only [sr2lakptFoE, sr2lnkrexmMd, sr2lnkrexDep]
  decide  -- closed after unfolding: `.c _` has depth 1 (CONSOL)

/-! ## 3. The value of the expression -/

section Val

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lakpt_T_idx_lt (hJ : lay.JT ≤ lay.dX + lay.SP) {β c l : ℕ} (hβ : β < lay.nB)
    (hc : c < (lay.ty β).nJ) (hm : ¬ lay.off (·.nJ) β + c < lay.dX) (hl : l < lay.dX) :
    sr2lagOffT lay + (lay.off (·.nJ) β + c - lay.dX) * lay.dX + l < sr2lagND lay := by
  have h1 : lay.off (·.nJ) β + c < lay.JT := by
    have e1 := sr2lakpt_off_succ lay (·.nJ) β
    have e2 := sr2lakpt_off_mono lay (·.nJ) (show β + 1 ≤ lay.nB by omega)
    unfold Sr2lakLay.JT Sr2lakLay.tot; omega
  have h2 : (lay.off (·.nJ) β + c - lay.dX) * lay.dX + l < lay.SP * lay.dX := by
    have : (lay.off (·.nJ) β + c - lay.dX + 1) * lay.dX ≤ lay.SP * lay.dX :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  unfold sr2lagND sr2lagOffOF sr2lagOffFF
  omega


end Val

/-! ## 4. The fill -/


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
# W16(a) affine kind RAM, point data: the omitted global pass (`ModSr2LayAffineKindRamFrPtsOx`)

Prefix `sr2lakptOx`. `sr2lakptOxBody`, args `[m, d, SC, NX, NC, CTX]` (`m = mO`, `d = dZ`,
`NX = 17^dZ`, `NC = 2^{17 mO}`). The context record is `CTX = [·, ·, LAY, FR, SBT]` (the first two
cells are the counters of the two-index fill; `SBT` the omitted site-block table,
ModSr2LayAffineKindRamFrPtsSb). The procedure writes the matrix of `−PO` at `SC`
(`sr2lkrf2_meets` with `sr2lakptNoE`, rows `s < mO`, one column block of `dZ` entries), then
runs the table pass (ModSr2LayAffineKindRamFrPtsTP) at `SC' = SC + mO·dZ`.

**`sr2lakptOx_meets`**: for every word code `c < 2^{17 mO}`

    MIN[c]       = μ' (SC' + c)             = codeS (PRep (Dec c))
    ARGT[c·dZ+l] = μ' (SC' + NC + c·dZ + l) = digit l of the first argmin

(at `c = codeS (O (−CX u) 0 v)` these digits are `CK u v`, `sr2lakpt_glob_pureK`), and every cell
below `SC` is kept except the two counter cells `CTX, CTX + 1`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The procedure indices of the omitted pass. -/
structure Sr2lakptOxIx extends Sr2lakptTPIx where
  f2 : ℕ
  fx : ℕ
  eNo : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ
  tp : ℕ

/-- Args `0 m, 1 d, 2 SC, 3 NX, 4 NC, 5 CTX`; local `6` junk. -/
def sr2lakptOxBody (x : Sr2lakptOxIx) : Stmt :=
  .call x.f2 [v 0, k 1, v 1, v 2, v 2 +' v 0 *' v 1, v 5] 6 ;;
  .call x.tp [v 0, v 1, v 2, v 2 +' v 0 *' v 1, v 3, v 4] 6

/-- The program holds the procedures. -/
structure Sr2lakptOxProg (P : Program) (x : Sr2lakptOxIx) (lay : Sr2lakLay) : Prop extends
    Sr2lakptTPProg P x.toSr2lakptTPIx where
  f2 : P[x.f2]? = some (sr2lkrf2Body x.fx)
  fx : P[x.fx]? = some (sr2lakrfxBody x.eNo)
  eNo : P[x.eNo]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog (sr2lakptNoE lay))
  div : P[x.iDiv]? = some srDivNatBody
  pow : P[x.iPow]? = some paPow2Body
  log : P[x.iLog]? = some srLog2Body
  tp : P[x.tp]? = some (sr2lakptTPBody x.toSr2lakptTPIx)

/-- Time of the omitted pass. -/
def sr2lakptOxT (lay : Sr2lakLay) (R NX NC : ℕ) : ℕ :=
  sr2lkrf2T lay.mO 1 lay.dZ (sr2lakptNoT lay R) + sr2lakptTPT lay.mO lay.dZ NX NC + 100

/-- The scratch depth of the matrix expression. -/
theorem sr2lakpt_noE_dep (lay : Sr2lakLay) : 5 + sr2lnkrexDep (sr2lakptNoE lay) ≤ 60 := by
  simp only [sr2lakptNoE, sr2lnkrexmMd, sr2lnkrexDep]
  decide  -- closed after unfolding: `.c _` has depth 1 (CONSOL)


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
# W16(a) affine kind RAM, point data: the fixed global pass (`ModSr2LayAffineKindRamFrPtsFx`)

Prefix `sr2lakptFx`. `sr2lakptFxBody`, args `[m, d, FR, SC, NX, NC, R]` (`m = mF`, `d = dX`,
`NX = 17^dX`, `NC = 2^{17 mF}`, `R ≥ rad`): the residue table `MT[j] = j % 17` (`j < R`) at `SC`,
the matrix of `−PF` at `SC + R` (`sr2lakptNeg_meets` on the E digits), then the table pass
(ModSr2LayAffineKindRamFrPtsTP) at `SC' = SC + R + mF·dX`.

**`sr2lakptFx_meets`**: for every word code `c < 2^{17 mF}`

    MIN[c]        = μ' (SC' + c)              = codeS (CA (Dec c))
    ARGT[c·dX+l]  = μ' (SC' + NC + c·dX + l)  = (CX (Dec c) l).val

and every cell below `SC` is kept.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The procedure indices of the fixed pass. -/
structure Sr2lakptFxIx extends Sr2lakptTPIx where
  mtn : ℕ
  neg : ℕ
  tp : ℕ

/-- Args `0 m, 1 d, 2 FR, 3 SC, 4 NX, 5 NC, 6 R`; local `7` junk. -/
def sr2lakptFxBody (x : Sr2lakptFxIx) : Stmt :=
  .call x.mtn [v 3, v 6] 7 ;;
  .call x.neg [v 0 *' v 1, v 3 +' v 6, v 2, v 3] 7 ;;
  .call x.tp [v 0, v 1, v 3 +' v 6, v 3 +' v 6 +' v 0 *' v 1, v 4, v 5] 7

/-- The program holds the procedures. -/
structure Sr2lakptFxProg (P : Program) (x : Sr2lakptFxIx) : Prop extends
    Sr2lakptTPProg P x.toSr2lakptTPIx where
  mtn : P[x.mtn]? = some sr2lakptMtNBody
  neg : P[x.neg]? = some sr2lakptNegBody
  tp : P[x.tp]? = some (sr2lakptTPBody x.toSr2lakptTPIx)

/-- Time of the fixed pass. -/
def sr2lakptFxT (m d NX NC R : ℕ) : ℕ :=
  sr2lakptMtNT R + sr2lakptNegT (m * d) + sr2lakptTPT m d NX NC + 100

set_option maxHeartbeats 8000000 in
/-- **The fixed global pass.** -/
theorem sr2lakptFx_meets {lim : Limits} {P : Program} {p dp : ℕ} {x : Sr2lakptFxIx}
    (hp : P[p]? = some (sr2lakptFxBody x)) (hP : Sr2lakptFxProg P x)
    (hstd : Std lim) (hdp : dp + 5 ≤ lim.depth) {μ : ℕ → ℤ}
    {lay : Sr2lakLay} (φ : Sr2lakDig lay) {FR SC NX NC R : ℕ}
    (hFR : ∀ j < lay.mF * lay.dX, μ (FR + j) = (sr2lagD φ j : ℤ))
    (hFS : FR + lay.mF * lay.dX ≤ SC) (hR : sr2lagRad lay ≤ R) (hR18 : 18 ≤ R)
    (hNX : NX = 17 ^ lay.dX) (hNC : NC = 2 ^ (17 * lay.mF))
    (hsp : sr2lakptTPEnd lay.mF lay.dX (SC + R + lay.mF * lay.dX) NC ≤ lim.space)
    (hW : ((NC + NX + 2 ^ 17 : ℕ) : ℤ) + lim.space ≤ lim.word) :
    Meets lim P p dp [(lay.mF : ℤ), (lay.dX : ℤ), (FR : ℤ), (SC : ℤ), (NX : ℤ), (NC : ℤ), (R : ℤ)]
      μ (sr2lakptFxT lay.mF lay.dX NX NC R) fun _ μ' =>
      (∀ c < NC, μ' (SC + R + lay.mF * lay.dX + c) =
        (sr2lagCodeS lay.mF (sr2lagCA φ (sr2lakptDec lay.mF c)) : ℤ)) ∧
      (∀ c < NC, ∀ l : Fin lay.dX, μ' (SC + R + lay.mF * lay.dX + NC + c * lay.dX + l.val) =
        ((sr2lagCX φ (sr2lakptDec lay.mF c) l).val : ℤ)) ∧
      ∀ a < SC, μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lakptFxBody sr2lakptFxT
  have hsw := hstd.space_le
  have hcw := hstd.const_le
  obtain ⟨n, hn⟩ : ∃ q, lay.mF * lay.dX = q := ⟨_, rfl⟩
  rw [hn] at hFS hsp ⊢
  have hFR' : ∀ j < n, μ (FR + j) = (sr2lagD φ j : ℤ) := fun j hj => hFR j (by omega)
  have hnw : ((lay.mF : ℤ) * (lay.dX : ℤ)) = (n : ℤ) := by rw [← hn]; push_cast; ring
  have hEnd : SC + R + n + NC ≤ lim.space := by unfold sr2lakptTPEnd at hsp; omega
  have h0 : (0 : ℤ) ≤ (lay.mF : ℤ) * (lay.dX : ℤ) := by positivity
  -- 1. the residue table at `SC`
  light_call (sr2lakptMtN_meets (lim := lim) (P := P) (d := dp + 1) hP.mtn hstd (μ := μ)
    (MT := SC) (n := R) (by omega)) using sr2lakptMtNT with r1 μ1 ⟨-, hm1⟩
  subst hm1
  -- 2. the matrix of `−PF` at `SC + R`
  light_call (sr2lakptNeg_meets (lim := lim) (P := P) (d := dp + 1) hP.neg hstd
    (μ := sr2lakptPut μ SC R fun j => ((j % 17 : ℕ) : ℤ)) (n := n) (MAT := SC + R) (FR := FR)
    (MT := SC) (R := R) (sr2lagD φ)
    (fun j hj => by rw [sr2lakpt_put_out _ _ _ _ (Or.inl (by omega))]; exact hFR' j hj)
    (fun j _ => lt_of_lt_of_le (sr2lakpt_D_lt φ j) hR) hR18
    (fun i hi => sr2lakpt_put_in _ _ _ _ hi) (by omega) (by omega) (by omega)
    (Or.inr (by omega)) (Or.inr le_rfl)) using hnw, sr2lakptNegT with r2 μ2 ⟨-, hm2⟩
  subst hm2
  set μ2 := sr2lakptPut (sr2lakptPut μ SC R fun j => ((j % 17 : ℕ) : ℤ)) (SC + R) n
    (fun j => (((17 - sr2lagD φ j % 17) % 17 : ℕ) : ℤ)) with hμ2
  have rMAT : ∀ s < lay.mF, ∀ l < lay.dX,
      μ2 (SC + R + s * lay.dX + l) = (sr2lakptMat (sr2lakptNF φ) s l : ℤ) := fun s hs l hl => by
    rw [hμ2, ← hn]; exact sr2lakpt_NF_put φ _ _ hs hl
  -- 3. the table pass at `SC + R + n`
  light_call (sr2lakptTP_meets (lim := lim) (P := P) (dp := dp + 1) hP.tp hP.toSr2lakptTPProg hstd
    (by omega) (μ := μ2) (m := lay.mF) (d := lay.dX) (MAT := SC + R) (SC := SC + R + n) (NX := NX)
    (NC := NC) (mat := sr2lakptMat (sr2lakptNF φ)) rMAT
    (fun s _ l _ => sr2lakpt_mat_lt _ s l) (by omega) hNC hsp hW) using hnw, sr2lakptTPT
    with r3 μ3 ⟨hN, hA, hO⟩
  have hNX0 : 0 < NX := by rw [hNX]; positivity
  refine ⟨fun c hc => ?_, fun c hc l => ?_, fun a ha => ?_⟩
  · show μ3 _ = _
    rw [hN c hc, ← (sr2lakpt_glob_fixed φ (hNC ▸ hc)).1, hNC, hNX]
  · show μ3 _ = _
    rw [hA hNX0 c hc l.val l.isLt, ← (sr2lakpt_glob_fixed φ (hNC ▸ hc)).2 l, hNC, hNX]
  · show μ3 a = μ a
    rw [hO a (by omega), hμ2, sr2lakpt_put_out _ _ _ _ (Or.inl (by omega)),
      sr2lakpt_put_out _ _ _ _ (Or.inl (by omega))]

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
# W16(a) affine kind RAM, point data: the prefix count of fixed points (`ModSr2LayAffineKindRamFrPtsRk`)

Prefix `sr2lakptRk`. `sr2lakptRk_meets`: args `[A, RK, n]`, with `A[c] = g c` for `c < n`, writes
`RK[c] = #{c' < c : g c' = c'}` for `c ≤ n` (a running counter). With `g c = MIN_F[c] =
code (CA (dec c))` this is `RankA` at representatives (`sr2lakpt_rankA`), and `RK[n]` is `|RepsX|`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The number of fixed points of `g` below `c`. -/
def sr2lakptRkCnt (g : ℕ → ℕ) (c : ℕ) : ℕ := ((range c).filter fun i => g i = i).card

theorem sr2lakpt_rkCnt_succ (g : ℕ → ℕ) (c : ℕ) :
    sr2lakptRkCnt g (c + 1) = sr2lakptRkCnt g c + if g c = c then 1 else 0 := by
  unfold sr2lakptRkCnt
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rw [add_zero]

theorem sr2lakpt_rkCnt_le (g : ℕ → ℕ) (c : ℕ) : sr2lakptRkCnt g c ≤ c := by
  unfold sr2lakptRkCnt
  exact le_trans (card_filter_le _ _) (by simp)

/-- Args `[A, RK, n]`; counter `3`, running count `4`. -/
def sr2lakptRkBody : Stmt :=
  .set 4 (k 0) ;;
  Stmt.for 3 (v 2)
    (.store (v 1 +' v 3) (v 4) ;;
     .ite (.eq (M (v 0 +' v 3)) (v 3)) (.set 4 (v 4 +' k 1)) .skip) ;;
  .store (v 1 +' v 2) (v 4) ;;
  .set 0 (k 0)

def sr2lakptRkT (n : ℕ) : ℕ := 40 * n + 40

set_option maxHeartbeats 4000000 in
/-- **The prefix count of fixed points.** -/
theorem sr2lakptRk_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lakptRkBody) (hstd : Std lim) {μ : ℕ → ℤ} {A RK n : ℕ}
    (g : ℕ → ℕ) (hA : ∀ c < n, μ (A + c) = (g c : ℤ))
    (hgw : ∀ c < n, (g c : ℤ) ≤ lim.word) (hsA : A + n ≤ lim.space) (hsR : RK + n + 1 ≤ lim.space)
    (hAR : A + n ≤ RK ∨ RK + n + 1 ≤ A) :
    Meets lim P p d [(A : ℤ), (RK : ℤ), (n : ℤ)] μ (sr2lakptRkT n) fun r μ' =>
      r = 0 ∧ μ' = sr2lakptPut μ RK (n + 1) fun c => ((sr2lakptRkCnt g c : ℕ) : ℤ) := by
  refine Meets.of_body hp ?_
  unfold sr2lakptRkBody sr2lakptRkT
  have hsw := hstd.space_le
  have hcw := hstd.const_le
  set L0 : List ℤ := [(A : ℤ), (RK : ℤ), (n : ℤ)] with hL0
  let f : ℕ → ℤ := fun c => ((sr2lakptRkCnt g c : ℕ) : ℤ)
  let I : ℕ → State → Prop := fun c σ =>
    σ = ⟨frame (L0 ++ [(c : ℤ), f c]), sr2lakptPut μ RK c f⟩
  refine Ends.setToThen 0 ?_ (by light_side [hL0]) (by light_time)
  refine Ends.next (n * 34 + 6)
    (Ends.forVar I n (fun _ => 26) ?start ?round ?done ?bound (by
      have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
      omega) (by simp [Expr.cost] <;> omega)) (by simp [Expr.cost]; omega)
  case start =>
    show _ = _
    simp only [State.mk.injEq, sr2lakpt_put_zero, and_true]
    funext i
    simp only [hL0, setLocal, frame, Function.update_apply, f, sr2lakptRkCnt]
    rcases i with _ | _ | _ | _ | _ | i <;> simp
  case bound =>
    rintro c σ hc - rfl
    simp [hL0, frame]
  case done =>
    rintro σ - rfl
    have hfn : f n ≤ lim.space := by
      have := sr2lakpt_rkCnt_le g n; simp only [f]; omega
    refine Ends.storeToThen (RK + n) (f n) ?_ (by light_side [hL0]) (by light_time)
    refine Ends.setLast ⟨rfl, ?_⟩ (by simp; omega) (by simp only [Expr.cost]; omega)
    show _ = _
    exact sr2lakpt_put_succ μ RK n f
  case round =>
    rintro c σ hc - rfl
    have hfc : f c ≤ c := by have := sr2lakpt_rkCnt_le g c; simp only [f]; omega
    have rA : sr2lakptPut μ RK c f (A + c) = (g c : ℤ) := by
      rw [sr2lakpt_put_out _ _ _ _ (by omega)]; exact hA c hc
    refine Ends.storeToThen (RK + c) (f c) ?_ (by light_side [hL0]) (by light_time)
    have rA' : Function.update (sr2lakptPut μ RK c f) (RK + c) (f c) (A + c) = (g c : ℤ) := by
      rw [Function.update_of_ne (by omega), rA]
    have e3 : ((A : ℤ) + (c : ℤ)).toNat = A + c := by omega
    have rA'' : Function.update (sr2lakptPut μ RK c f) (RK + c) (f c) ((A : ℤ) + (c : ℤ)).toNat =
        (g c : ℤ) := by rw [e3]; exact rA'
    have hf0 : 0 ≤ f c := by simp only [f]; positivity
    have hgW := hgw c hc
    refine Ends.iteLast (fun hc' => ?_) (fun hc' => ?_) (by light_side [hL0, rA', rA'']) (by light_time)
    · have heq : g c = c := by
        have : ((g c : ℕ) : ℤ) = (c : ℤ) := by simpa [hL0, frame, rA', rA''] using hc'
        exact_mod_cast this
      refine Ends.setTo (f c + 1) ⟨by simp [hL0], ?_⟩ (by light_side [hL0]) (by light_time)
      show _ = _
      simp only [State.mk.injEq]
      refine ⟨?_, sr2lakpt_put_succ μ RK c f⟩
      have hf1 : f (c + 1) = f c + 1 := by
        simp only [f]; rw [sr2lakpt_rkCnt_succ, if_pos heq]; push_cast; ring
      funext i
      simp only [hL0, setLocal, frame, Function.update_apply, hf1]
      rcases i with _ | _ | _ | _ | _ | i <;> simp <;> omega
    · have hne : g c ≠ c := by
        intro h; apply hc'; simp [hL0, frame, rA', rA'', h]
      refine Ends.skip ⟨by simp [hL0], ?_⟩
      show _ = _
      simp only [State.mk.injEq]
      refine ⟨?_, sr2lakpt_put_succ μ RK c f⟩
      have hf1 : f (c + 1) = f c := by
        simp only [f]; rw [sr2lakpt_rkCnt_succ, if_neg hne, add_zero]
      funext i
      simp only [hL0, setLocal, frame, Function.update_apply, hf1]
      rcases i with _ | _ | _ | _ | _ | i <;> simp <;> omega

/-! ## The ranks of fixed representatives -/

section Rank

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- The fixed pass table `MIN_F` as a function of the code. -/
def sr2lakptRkG (c : ℕ) : ℕ := sr2lagCodeS lay.mF (sr2lagCA φ (sr2lakptDec lay.mF c))

theorem sr2lakpt_rkG_iff {c : ℕ} (hc : c < (2 ^ 17) ^ lay.mF) :
    sr2lakptRkG φ c = c ↔ sr2lagCA φ (sr2lakptDec lay.mF c) = sr2lakptDec lay.mF c := by
  unfold sr2lakptRkG
  constructor
  · intro h
    have := congrArg (sr2lakptDec lay.mF) h
    rwa [sr2lakpt_dec_code] at this
  · intro h; rw [h, sr2lakpt_code_dec _ hc]

/-- **`RK[code (CA u)] = RankA u`.** -/
theorem sr2lakpt_rk_rankA (u : SrSites17 lay.mF) :
    sr2lakptRkCnt (sr2lakptRkG φ) (sr2lagCodeS lay.mF (sr2lagCA φ u)) = sr2lagRankA φ u := by
  rw [sr2lakpt_rankA]
  unfold sr2lakptRkCnt
  congr 1
  refine filter_congr fun c hc => ?_
  exact sr2lakpt_rkG_iff φ (lt_trans (mem_range.1 hc) (sr2lakpt_codeS_lt _ _))

/-- **`RK[2^{17 mF}] = |RepsX|`.** -/
theorem sr2lakpt_rk_card :
    sr2lakptRkCnt (sr2lakptRkG φ) ((2 ^ 17) ^ lay.mF) = (sr2lagRepsX φ).card := by
  unfold sr2lakptRkCnt
  rw [filter_congr (fun c hc => sr2lakpt_rkG_iff φ (mem_range.1 hc)),
    ← sr2lakpt_card_lt lay.mF (fun a => sr2lagCA φ a = a) le_rfl]
  congr 1
  ext a
  simp only [mem_filter, mem_univ, true_and, sr2lakpt_repsX_iff, and_iff_left_iff_imp]
  exact fun _ => sr2lakpt_codeS_lt _ _

end Rank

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
# W16(a) affine kind RAM, point data: the name key of a pure representative
(`ModSr2LayAffineKindRamFrPtsNm`)

Prefix `sr2lakptNm`. RankB counts the pure representatives below `b` with the same local names
(`sr2lakpt_rankB`). The RAM compares one number instead of the name list:

    NmK b = Σ_{β < nB} nm b β · 2^{17 · off nO β},   nm b β = 0 (dense) or LName β (BlkW b β)

with `nm b β < 2^{17 nO_β}` (`sr2lakpt_nm_lt`), so `Names b = Names b' ↔ NmK b = NmK b'`
(`sr2lakpt_names_iff`) and `NmK b < 2^{17 mO}` (`sr2lakpt_nmK_lt`). The mixed radix lemma is
`sr2lakpt_mixed_inj`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Mixed radix -/

/-- Offsets of the widths `w`. -/
def sr2lakptNmO (w : ℕ → ℕ) (β : ℕ) : ℕ := ∑ i ∈ range β, w i

/-- The mixed-radix number of the digits `f`. -/
def sr2lakptNmS (w f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ β ∈ range n, f β * 2 ^ sr2lakptNmO w β

theorem sr2lakpt_nmS_lt (w f : ℕ → ℕ) : ∀ n, (∀ β < n, f β < 2 ^ w β) →
    sr2lakptNmS w f n < 2 ^ sr2lakptNmO w n
  | 0, _ => by simp [sr2lakptNmS, sr2lakptNmO]
  | n + 1, h => by
    have ih := sr2lakpt_nmS_lt w f n fun β hβ => h β (by omega)
    have hn := h n (by omega)
    unfold sr2lakptNmS sr2lakptNmO at *
    rw [sum_range_succ, sum_range_succ, pow_add]
    have : f n * 2 ^ (∑ i ∈ range n, w i) + 2 ^ (∑ i ∈ range n, w i) ≤
        2 ^ (∑ i ∈ range n, w i) * 2 ^ w n := by
      rw [mul_comm (2 ^ (∑ i ∈ range n, w i)) (2 ^ w n), ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hn
    omega

/-- **Mixed radix numbers are injective** in digits below their radices. -/
theorem sr2lakpt_mixed_inj (w f g : ℕ → ℕ) : ∀ n, (∀ β < n, f β < 2 ^ w β) →
    (∀ β < n, g β < 2 ^ w β) → sr2lakptNmS w f n = sr2lakptNmS w g n → ∀ β < n, f β = g β
  | 0, _, _, _, β, hβ => absurd hβ (Nat.not_lt_zero _)
  | n + 1, hf, hg, h, β, hβ => by
    have hfn := sr2lakpt_nmS_lt w f n fun β hβ => hf β (by omega)
    have hgn := sr2lakpt_nmS_lt w g n fun β hβ => hg β (by omega)
    have hS : ∀ F : ℕ → ℕ, sr2lakptNmS w F (n + 1) =
        sr2lakptNmS w F n + F n * 2 ^ sr2lakptNmO w n := fun F => by
      unfold sr2lakptNmS; rw [sum_range_succ]
    rw [hS, hS] at h
    have hp : 0 < 2 ^ sr2lakptNmO w n := by positivity
    have h1 : f n = g n := by
      have : (sr2lakptNmS w f n + f n * 2 ^ sr2lakptNmO w n) / 2 ^ sr2lakptNmO w n =
          (sr2lakptNmS w g n + g n * 2 ^ sr2lakptNmO w n) / 2 ^ sr2lakptNmO w n := by rw [h]
      rwa [Nat.add_mul_div_right _ _ hp, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hfn,
        Nat.div_eq_of_lt hgn, zero_add, zero_add] at this
    rcases Nat.lt_succ_iff_lt_or_eq.1 hβ with hβ' | rfl
    · rw [h1] at h
      exact sr2lakpt_mixed_inj w f g n (fun β hβ => hf β (by omega)) (fun β hβ => hg β (by omega))
        (by omega) β hβ'
    · exact h1

/-! ## 2. The name key -/

section Names

variable {lay : Sr2lakLay}

/-- The name of block `β` of a pure word (`0` at dense blocks). -/
def sr2lakptNmB (b : SrSites17 lay.mO) (β : ℕ) : ℕ :=
  if (lay.ty β).dense then 0 else sr2lagLName (lay := lay) β (sr2lagBlkW b β)

/-- The name widths `17 · nO`. -/
def sr2lakptNmW (lay : Sr2lakLay) (β : ℕ) : ℕ := 17 * (lay.ty β).nO

/-- **The name key.** -/
def sr2lakptNmK (b : SrSites17 lay.mO) : ℕ :=
  sr2lakptNmS (sr2lakptNmW lay) (sr2lakptNmB b) lay.nB

theorem sr2lakpt_nmO (β : ℕ) : sr2lakptNmO (sr2lakptNmW lay) β = 17 * lay.off (·.nO) β := by
  unfold sr2lakptNmO sr2lakptNmW Sr2lakLay.off
  rw [mul_sum]

/-- Local names are below `2^{17 nO}`. -/
theorem sr2lakpt_lname_lt (β : ℕ) (w : SrSites17 (lay.ty β).nO) :
    sr2lagLName (lay := lay) β w < 2 ^ (17 * (lay.ty β).nO) := by
  unfold sr2lagLName
  have hc := sr2lakpt_codeS_lt (lay.ty β).nO (sr2lagLRep (lay := lay) β w)
  rw [← pow_mul] at hc
  refine lt_of_le_of_lt ?_ hc
  calc _ ≤ (range (sr2lagCodeS _ (sr2lagLRep (lay := lay) β w))).card :=
        card_le_card_of_injOn (sr2lagCodeS _) (fun r hr => by
          simp only [coe_filter, Set.mem_setOf_eq] at hr
          simpa using hr.2)
          (fun a _ b _ h => sr2lagCodeS_inj _ h)
    _ = _ := card_range _

theorem sr2lakpt_nm_lt (b : SrSites17 lay.mO) (β : ℕ) :
    sr2lakptNmB b β < 2 ^ sr2lakptNmW lay β := by
  unfold sr2lakptNmB sr2lakptNmW
  split_ifs
  · positivity
  · exact sr2lakpt_lname_lt β _

theorem sr2lakpt_nmK_lt (b : SrSites17 lay.mO) : sr2lakptNmK b < 2 ^ (17 * lay.mO) := by
  have := sr2lakpt_nmS_lt (sr2lakptNmW lay) (sr2lakptNmB b) lay.nB fun β _ => sr2lakpt_nm_lt b β
  rwa [sr2lakpt_nmO] at this

/-- **Equal names iff equal keys.** -/
theorem sr2lakpt_names_iff (b b' : SrSites17 lay.mO) :
    sr2lagNames b = sr2lagNames b' ↔ sr2lakptNmK b = sr2lakptNmK b' := by
  have hN : ∀ c : SrSites17 lay.mO, sr2lagNames c = (List.range lay.nB).map (sr2lakptNmB c) :=
    fun c => rfl
  rw [hN, hN]
  constructor
  · intro h
    have h' : ∀ β < lay.nB, sr2lakptNmB b β = sr2lakptNmB b' β := fun β hβ =>
      (List.map_inj_left.1 h) β (List.mem_range.2 hβ)
    unfold sr2lakptNmK sr2lakptNmS
    exact sum_congr rfl fun β hβ => by rw [h' β (mem_range.1 hβ)]
  · intro h
    have := sr2lakpt_mixed_inj (sr2lakptNmW lay) _ _ lay.nB (fun β _ => sr2lakpt_nm_lt b β)
      (fun β _ => sr2lakpt_nm_lt b' β) h
    exact List.map_inj_left.2 fun β hβ => this β (List.mem_range.1 hβ)

end Names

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
# W16(a) affine kind RAM, point data: ranks among fixed points with the same key
(`ModSr2LayAffineKindRamFrPtsRb`)

Prefix `sr2lakptRb`. `sr2lakptRb_meets`: args `[G, KEY, CNT, RKB, n, nK]`, with `G[c] = g c`,
`KEY[c] = key c < nK` (`c < n`): zeroes `CNT[0 .. nK)`, then for `c = 0, 1, …` writes
`RKB[c] = CNT[key c]` and increments `CNT[key c]` when `g c = c`. So

    RKB[c] = #{c' < c : g c' = c' ∧ key c' = key c}     (sr2lakptRbC g key c (key c)).

With `g = MIN_O` (pure representatives) and `key = NmK ∘ dec` this is `RankB`
(`sr2lakpt_rb_rankB`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The fixed points of `g` below `c` with key `x`. -/
def sr2lakptRbC (g key : ℕ → ℕ) (c x : ℕ) : ℕ :=
  ((range c).filter fun i => g i = i ∧ key i = x).card


theorem sr2lakpt_rbC_succ (g key : ℕ → ℕ) (c x : ℕ) :
    sr2lakptRbC g key (c + 1) x = sr2lakptRbC g key c x + if g c = c ∧ key c = x then 1 else 0 := by
  unfold sr2lakptRbC
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rw [add_zero]

theorem sr2lakpt_rbC_le (g key : ℕ → ℕ) (c x : ℕ) : sr2lakptRbC g key c x ≤ c := by
  unfold sr2lakptRbC
  exact le_trans (card_filter_le _ _) (by simp)

/-- The memory after `c` rounds of the counting loop. -/
def sr2lakptRbM (μ : ℕ → ℤ) (g key : ℕ → ℕ) (CNT nK RKB c : ℕ) : ℕ → ℤ :=
  sr2lakptPut (sr2lakptPut μ CNT nK fun x => ((sr2lakptRbC g key c x : ℕ) : ℤ)) RKB c
    fun c' => ((sr2lakptRbC g key c' (key c') : ℕ) : ℤ)

theorem sr2lakpt_rbM_eval (μ : ℕ → ℤ) (g key : ℕ → ℕ) (CNT nK RKB c a : ℕ) :
    sr2lakptRbM μ g key CNT nK RKB c a =
      if RKB ≤ a ∧ a < RKB + c then ((sr2lakptRbC g key (a - RKB) (key (a - RKB)) : ℕ) : ℤ)
      else if CNT ≤ a ∧ a < CNT + nK then ((sr2lakptRbC g key c (a - CNT) : ℕ) : ℤ) else μ a :=
  rfl

theorem sr2lakpt_rbM_yes {μ : ℕ → ℤ} {g key : ℕ → ℕ} {CNT nK RKB n c : ℕ} (hc : c < n)
    (hk : key c < nK) (hd : RKB + n ≤ CNT ∨ CNT + nK ≤ RKB) (hr : g c = c) :
    Function.update (Function.update (sr2lakptRbM μ g key CNT nK RKB c) (RKB + c)
      ((sr2lakptRbC g key c (key c) : ℕ) : ℤ)) (CNT + key c)
      ((sr2lakptRbC g key c (key c) : ℕ) + 1 : ℤ) = sr2lakptRbM μ g key CNT nK RKB (c + 1) := by
  funext a
  rw [Function.update_apply, Function.update_apply, sr2lakpt_rbM_eval, sr2lakpt_rbM_eval]
  by_cases h1 : a = CNT + key c
  · subst h1
    rw [if_pos rfl, if_neg (by omega), if_pos (by omega), show CNT + key c - CNT = key c by omega,
      sr2lakpt_rbC_succ, if_pos ⟨hr, rfl⟩]
    push_cast; ring
  rw [if_neg h1]
  by_cases h2 : a = RKB + c
  · subst h2
    rw [if_pos rfl, if_pos (by omega), show RKB + c - RKB = c by omega]
  rw [if_neg h2]
  by_cases h3 : RKB ≤ a ∧ a < RKB + c
  · rw [if_pos h3, if_pos (by omega)]
  rw [if_neg h3, if_neg (show ¬(RKB ≤ a ∧ a < RKB + (c + 1)) by omega)]
  by_cases h4 : CNT ≤ a ∧ a < CNT + nK
  · rw [if_pos h4, if_pos h4, sr2lakpt_rbC_succ, if_neg (by omega), add_zero]
  · rw [if_neg h4, if_neg h4]

theorem sr2lakpt_rbM_no {μ : ℕ → ℤ} {g key : ℕ → ℕ} {CNT nK RKB n c : ℕ} (hc : c < n)
    (hd : RKB + n ≤ CNT ∨ CNT + nK ≤ RKB) (hr : ¬ g c = c) :
    Function.update (sr2lakptRbM μ g key CNT nK RKB c) (RKB + c)
      ((sr2lakptRbC g key c (key c) : ℕ) : ℤ) = sr2lakptRbM μ g key CNT nK RKB (c + 1) := by
  funext a
  rw [Function.update_apply, sr2lakpt_rbM_eval, sr2lakpt_rbM_eval]
  by_cases h2 : a = RKB + c
  · subst h2
    rw [if_pos rfl, if_pos (by omega), show RKB + c - RKB = c by omega]
  rw [if_neg h2]
  by_cases h3 : RKB ≤ a ∧ a < RKB + c
  · rw [if_pos h3, if_pos (by omega)]
  rw [if_neg h3, if_neg (show ¬(RKB ≤ a ∧ a < RKB + (c + 1)) by omega)]
  by_cases h4 : CNT ≤ a ∧ a < CNT + nK
  · rw [if_pos h4, if_pos h4, sr2lakpt_rbC_succ, if_neg (by tauto), add_zero]
  · rw [if_neg h4, if_neg h4]

theorem sr2lakpt_rbM_zero (μ : ℕ → ℤ) (g key : ℕ → ℕ) (CNT nK RKB : ℕ) :
    sr2lakptRbM μ g key CNT nK RKB 0 = sr2lakptPut μ CNT nK fun _ => 0 := by
  unfold sr2lakptRbM
  rw [sr2lakpt_put_zero]
  congr 1

theorem sr2lakpt_rbM_read {μ : ℕ → ℤ} {g key : ℕ → ℕ} {CNT nK RKB c a : ℕ}
    (ha : (a < RKB ∨ RKB + c ≤ a) ∧ (a < CNT ∨ CNT + nK ≤ a)) :
    sr2lakptRbM μ g key CNT nK RKB c a = μ a := by
  unfold sr2lakptRbM
  rw [sr2lakpt_put_out _ _ _ _ ha.1, sr2lakpt_put_out _ _ _ _ ha.2]

theorem sr2lakpt_rbM_cnt {μ : ℕ → ℤ} {g key : ℕ → ℕ} {CNT nK RKB c x : ℕ} (hx : x < nK)
    (ha : CNT + x < RKB ∨ RKB + c ≤ CNT + x) :
    sr2lakptRbM μ g key CNT nK RKB c (CNT + x) = ((sr2lakptRbC g key c x : ℕ) : ℤ) := by
  unfold sr2lakptRbM
  rw [sr2lakpt_put_out _ _ _ _ ha, sr2lakpt_put_in _ _ _ _ hx]

/-- Args `[G, KEY, CNT, RKB, n, nK]`; counter `6`, key `7`. -/
def sr2lakptRbBody : Stmt :=
  Stmt.for 6 (v 5) (.store (v 2 +' v 6) (k 0)) ;;
  Stmt.for 6 (v 4)
    (.set 7 (M (v 1 +' v 6)) ;;
     .store (v 3 +' v 6) (M (v 2 +' v 7)) ;;
     .ite (.eq (M (v 0 +' v 6)) (v 6)) (.store (v 2 +' v 7) (M (v 2 +' v 7) +' k 1)) .skip) ;;
  .set 0 (k 0)

def sr2lakptRbT (n nK : ℕ) : ℕ := 30 * nK + 60 * n + 40

set_option maxHeartbeats 8000000 in
/-- **Ranks among fixed points with the same key.** -/
theorem sr2lakptRb_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lakptRbBody) (hstd : Std lim) {μ : ℕ → ℤ} {G KEY CNT RKB n nK : ℕ}
    (g key : ℕ → ℕ) (hG : ∀ c < n, μ (G + c) = (g c : ℤ)) (hK : ∀ c < n, μ (KEY + c) = (key c : ℤ))
    (hkn : ∀ c < n, key c < nK) (hgw : ∀ c < n, (g c : ℤ) ≤ lim.word)
    (hsG : G + n ≤ lim.space) (hsK : KEY + n ≤ lim.space) (hsC : CNT + nK ≤ lim.space)
    (hsR : RKB + n ≤ lim.space)
    (hdCR : RKB + n ≤ CNT ∨ CNT + nK ≤ RKB)
    (hdGC : G + n ≤ CNT ∨ CNT + nK ≤ G) (hdGR : G + n ≤ RKB ∨ RKB + n ≤ G)
    (hdKC : KEY + n ≤ CNT ∨ CNT + nK ≤ KEY) (hdKR : KEY + n ≤ RKB ∨ RKB + n ≤ KEY) :
    Meets lim P p d [(G : ℤ), (KEY : ℤ), (CNT : ℤ), (RKB : ℤ), (n : ℤ), (nK : ℤ)] μ
      (sr2lakptRbT n nK) fun r μ' =>
      r = 0 ∧ μ' = sr2lakptRbM μ g key CNT nK RKB n := by
  refine Meets.of_body hp ?_
  unfold sr2lakptRbBody sr2lakptRbT
  have hsw := hstd.space_le
  have hcw := hstd.const_le
  set L0 : List ℤ := [(G : ℤ), (KEY : ℤ), (CNT : ℤ), (RKB : ℤ), (n : ℤ), (nK : ℤ)] with hL0
  -- 1. zero the counters
  let I1 : ℕ → State → Prop := fun x σ =>
    σ = ⟨frame (L0 ++ [(x : ℤ)]), sr2lakptPut μ CNT x fun _ => 0⟩
  refine Ends.next (nK * 26 + 6)
    (Ends.forVar I1 nK (fun _ => 18) ?start ?round ?done ?bound (by
      have : (nK : ℤ) ≤ lim.space := by exact_mod_cast (show nK ≤ lim.space by omega)
      omega) (by simp [Expr.cost] <;> omega)) (by simp [Expr.cost]; omega)
  case start =>
    show _ = _
    simp only [State.mk.injEq, sr2lakpt_put_zero, and_true]
    rw [update_frame_setLocal]
    funext i
    simp only [hL0, setLocal, frame]
    rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp
  case bound =>
    rintro c σ hc - rfl
    simp [hL0, frame]
  case round =>
    rintro x σ hx - rfl
    refine Ends.storeTo (CNT + x) 0 ?_ (by light_side [hL0]) (by light_time)
    refine ⟨by simp [hL0], ?_⟩
    show _ = _
    simp only [State.mk.injEq]
    refine ⟨?_, sr2lakpt_put_succ μ CNT x _⟩
    rw [update_frame_setLocal]
    simp [hL0]
  case done =>
    rintro σ - rfl
    -- 2. the counting loop
    let I : ℕ → State → Prop := fun c σ => ∃ z : ℤ,
      σ = ⟨frame (L0 ++ [(c : ℤ), z]), sr2lakptRbM μ g key CNT nK RKB c⟩
    refine Ends.next (n * 52 + 6)
      (Ends.forVar I n (fun _ => 44) ?start2 ?round2 ?done2 ?bound2 (by
        have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
        omega) (by simp [Expr.cost] <;> omega)) (by simp [Expr.cost]; omega)
    case start2 =>
      refine ⟨0, ?_⟩
      show _ = _
      simp only [State.mk.injEq, sr2lakpt_rbM_zero, and_true]
      funext i
      simp only [hL0, setLocal, frame, Function.update_apply]
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp
    case bound2 =>
      rintro c σ hc - ⟨z, rfl⟩
      simp [hL0, frame]
    case done2 =>
      rintro σ - ⟨z, rfl⟩
      exact Ends.setLast ⟨rfl, rfl⟩ (by simp; omega) (by simp only [Expr.cost]; omega)
    case round2 =>
      rintro c σ hc - ⟨z, rfl⟩
      have hkc := hkn c hc
      have hR := sr2lakpt_rbC_le g key c (key c)
      have rK : sr2lakptRbM μ g key CNT nK RKB c (KEY + c) = (key c : ℤ) := by
        rw [sr2lakpt_rbM_read ⟨by omega, by omega⟩]; exact hK c hc
      have eK : ((KEY : ℤ) + (c : ℤ)).toNat = KEY + c := by omega
      have rK' : sr2lakptRbM μ g key CNT nK RKB c ((KEY : ℤ) + (c : ℤ)).toNat = (key c : ℤ) := by
        rw [eK]; exact rK
      refine Ends.setToThen (key c : ℤ) ?_ (by light_side [hL0, rK, rK']) (by light_time)
      have rC : sr2lakptRbM μ g key CNT nK RKB c (CNT + key c) =
          ((sr2lakptRbC g key c (key c) : ℕ) : ℤ) := sr2lakpt_rbM_cnt hkc (by omega)
      have eC : ((CNT : ℤ) + ((key c : ℕ) : ℤ)).toNat = CNT + key c := by omega
      have rC' : sr2lakptRbM μ g key CNT nK RKB c ((CNT : ℤ) + ((key c : ℕ) : ℤ)).toNat =
          ((sr2lakptRbC g key c (key c) : ℕ) : ℤ) := by rw [eC]; exact rC
      refine Ends.storeToThen (RKB + c) ((sr2lakptRbC g key c (key c) : ℕ) : ℤ) ?_
        (by light_side [hL0, rC, rC']) (by light_time)
      set μ1 := Function.update (sr2lakptRbM μ g key CNT nK RKB c) (RKB + c)
        ((sr2lakptRbC g key c (key c) : ℕ) : ℤ) with hμ1
      have rG : μ1 (G + c) = (g c : ℤ) := by
        rw [hμ1, Function.update_of_ne (by omega), sr2lakpt_rbM_read ⟨by omega, by omega⟩]
        exact hG c hc
      have eG : ((G : ℤ) + (c : ℤ)).toNat = G + c := by omega
      have rG' : μ1 ((G : ℤ) + (c : ℤ)).toNat = (g c : ℤ) := by rw [eG]; exact rG
      have rC1 : μ1 (CNT + key c) = ((sr2lakptRbC g key c (key c) : ℕ) : ℤ) := by
        rw [hμ1, Function.update_of_ne (by omega), rC]
      have rC1' : μ1 ((CNT : ℤ) + ((key c : ℕ) : ℤ)).toNat =
          ((sr2lakptRbC g key c (key c) : ℕ) : ℤ) := by rw [eC]; exact rC1
      have hgW := hgw c hc
      refine Ends.iteLast (fun hc' => ?_) (fun hc' => ?_)
        (by light_side [hL0, rG, rG']) (by light_time)
      · have heq : g c = c := by
          have : ((g c : ℕ) : ℤ) = (c : ℤ) := by simpa [hL0, frame, rG, rG'] using hc'
          exact_mod_cast this
        refine Ends.storeTo (CNT + key c) (((sr2lakptRbC g key c (key c) : ℕ) : ℤ) + 1)
          ⟨by simp [hL0], key c, ?_⟩ (by light_side [hL0, rC1, rC1']) (by light_time)
        show _ = _
        simp only [State.mk.injEq]
        refine ⟨?_, sr2lakpt_rbM_yes hc hkc hdCR heq⟩
        funext i
        simp only [hL0, setLocal, frame, Function.update_apply]
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp <;> omega
      · have hne : g c ≠ c := by
          intro h; apply hc'; simp [hL0, frame, rG, rG', h]
        refine Ends.skip ⟨by simp [hL0], key c, ?_⟩
        show _ = _
        simp only [State.mk.injEq]
        refine ⟨?_, sr2lakpt_rbM_no hc hdCR hne⟩
        funext i
        simp only [hL0, setLocal, frame, Function.update_apply]
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp <;> omega

/-! ## RankB -/

section Rank

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- The omitted pass table `MIN_O` as a function of the code. -/
def sr2lakptRbG (c : ℕ) : ℕ := sr2lagCodeS lay.mO (sr2lagPRep φ (sr2lakptDec lay.mO c))

/-- The name key of code `c`. -/
def sr2lakptRbK (lay : Sr2lakLay) (c : ℕ) : ℕ := sr2lakptNmK (sr2lakptDec lay.mO c)

theorem sr2lakpt_rbG_iff {c : ℕ} (hc : c < (2 ^ 17) ^ lay.mO) :
    sr2lakptRbG φ c = c ↔ sr2lagPRep φ (sr2lakptDec lay.mO c) = sr2lakptDec lay.mO c := by
  unfold sr2lakptRbG
  constructor
  · intro h
    have := congrArg (sr2lakptDec lay.mO) h
    rwa [sr2lakpt_dec_code] at this
  · intro h; rw [h, sr2lakpt_code_dec _ hc]

/-- **`RKB[code b] = RankB b`.** -/
theorem sr2lakpt_rb_rankB (b : SrSites17 lay.mO) :
    sr2lakptRbC (sr2lakptRbG φ) (sr2lakptRbK lay) (sr2lagCodeS lay.mO b)
      (sr2lakptRbK lay (sr2lagCodeS lay.mO b)) = sr2lagRankB φ b := by
  rw [sr2lakpt_rankB]
  unfold sr2lakptRbC
  congr 1
  refine filter_congr fun c hc => ?_
  have hc' := lt_trans (mem_range.1 hc) (sr2lakpt_codeS_lt _ _)
  rw [sr2lakpt_rbG_iff φ hc', sr2lakpt_names_iff]
  unfold sr2lakptRbK
  rw [sr2lakpt_dec_code]

end Rank

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, point data: the core's internal interface (`ModSr2LayAffineKindRamFrPtsCoreIf`)

Prefix `sr2lakpt` (core: `sr2lakptC*`). Definitions only. Agreed with the point-data partner
a6dbfaae19c3527e4 (KEY table, per-point fills).

**The context record** at `CTX` (`sr2lakptCxN = 40` cells, placed at `END2`, above the outputs):
`0, 1` the fill counters (scratch), `2 LAY, 3 FR, 4 SBO, 5 SBF, 6 SH, 7 MT, 8 MINF, 9 ARGF, 10 RKA,
11 MINO, 12 ARGO, 13 RKB, 14 NFO, 15 POOL, 16 O, 17 numR, 18 nP, 19 numJ, 20 SC`; cells `21 ..` are
the per-point stage's own pointers. `Sr2lakptTabs` states the record and the table contents.

**Code.** Every sub-procedure's code is a function of a *type skeleton* `T` (only `T.nTy`,
`T.tys` matter, `Sr2lakptSameTy T lay`). The recipe instantiates `T = sr2lakptSk L.nb (sr2lakTys L n)`,
so the code does not depend on `η N es`.

The partner's two procedures and the header stage enter the core as the contracts
`Sr2lakptKeyH`, `Sr2lakptPtH`, `Sr2lakptHdrH` (hypotheses of `sr2lakptCore_meets` until proved).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The type skeleton `(nTy, tys)` as a layout. -/
def sr2lakptSk (nT : ℕ) (tys : ℕ → Sr2lakTy) : Sr2lakLay := ⟨nT, tys, 0, fun _ => 0, 0, 0, 0⟩

/-- `T` has the types of `lay`. -/
def Sr2lakptSameTy (T lay : Sr2lakLay) : Prop := T.nTy = lay.nTy ∧ T.tys = lay.tys


/-- Expressions of the pieces depend on the layout only through the types. -/
theorem sr2lakpt_noE_sk (lay : Sr2lakLay) :
    sr2lakptNoE (sr2lakptSk lay.nTy lay.tys) = sr2lakptNoE lay := rfl
theorem sr2lakpt_foE_sk (lay : Sr2lakLay) :
    sr2lakptFoE (sr2lakptSk lay.nTy lay.tys) = sr2lakptFoE lay := rfl
theorem sr2lakpt_sbE_sk (e : ℕ) (lay : Sr2lakLay) (f : Sr2lakTy → ℕ) :
    sr2lakptSbE e (sr2lakptSk lay.nTy lay.tys) f = sr2lakptSbE e lay f := rfl

theorem sr2lakpt_sk_congr {T lay : Sr2lakLay} (h : Sr2lakptSameTy T lay) :
    sr2lakptSk T.nTy T.tys = sr2lakptSk lay.nTy lay.tys := by rw [h.1, h.2]

/-- Length of the context record. -/
def sr2lakptCxN : ℕ := 40

/-- The addresses and sizes held in the context record (`R` is the length of the mod-17 table). -/
structure Sr2lakptCx where
  LAY : ℕ
  FR : ℕ
  SBO : ℕ
  SBF : ℕ
  SH : ℕ
  MT : ℕ
  MINF : ℕ
  ARGF : ℕ
  RKA : ℕ
  MINO : ℕ
  ARGO : ℕ
  RKB : ℕ
  NFO : ℕ
  POOL : ℕ
  O : ℕ
  numR : ℕ
  nP : ℕ
  numJ : ℕ
  SC : ℕ
  R : ℕ

/-- A table `[A, A + n)` lies in the scratch of the core, `[CTX + 40, SC)`. -/
def Sr2lakptIn (CTX SC A n : ℕ) : Prop := CTX + sr2lakptCxN ≤ A ∧ A + n ≤ SC

/-- **The context record and the global tables** in memory. -/
structure Sr2lakptTabs (μ : ℕ → ℤ) (CTX : ℕ) (x : Sr2lakptCx) (lay : Sr2lakLay) (φ : Sr2lakDig lay)
    {numJ nP : ℕ} (π : Fin numJ → Fin nP) : Prop where
  c2 : μ (CTX + 2) = (x.LAY : ℤ)
  c3 : μ (CTX + 3) = (x.FR : ℤ)
  c4 : μ (CTX + 4) = (x.SBO : ℤ)
  c5 : μ (CTX + 5) = (x.SBF : ℤ)
  c6 : μ (CTX + 6) = (x.SH : ℤ)
  c7 : μ (CTX + 7) = (x.MT : ℤ)
  c8 : μ (CTX + 8) = (x.MINF : ℤ)
  c9 : μ (CTX + 9) = (x.ARGF : ℤ)
  c10 : μ (CTX + 10) = (x.RKA : ℤ)
  c11 : μ (CTX + 11) = (x.MINO : ℤ)
  c12 : μ (CTX + 12) = (x.ARGO : ℤ)
  c13 : μ (CTX + 13) = (x.RKB : ℤ)
  c14 : μ (CTX + 14) = (x.NFO : ℤ)
  c15 : μ (CTX + 15) = (x.POOL : ℤ)
  c16 : μ (CTX + 16) = (x.O : ℤ)
  c17 : μ (CTX + 17) = (x.numR : ℤ)
  c18 : μ (CTX + 18) = (x.nP : ℤ)
  c19 : μ (CTX + 19) = (x.numJ : ℤ)
  c20 : μ (CTX + 20) = (x.SC : ℤ)
  hnP : x.nP = nP
  hnumJ : x.numJ = numJ
  /-- inputs below `O` -/
  hlay : Seg μ x.LAY (sr2lakqLay lay)
  hlayB : x.LAY + (sr2lakqLay lay).length ≤ x.O
  hfr : ∀ i < sr2lagND lay, μ (x.FR + i) = (sr2lagD φ i : ℤ)
  hfrB : x.FR + sr2lagND lay ≤ x.O
  hpool : ∀ j : Fin numJ, μ (x.POOL + j.val) = ((π j).val : ℤ)
  hpoolB : x.POOL + numJ ≤ x.O
  /-- the record sits above the outputs -/
  ctx : sr2lakptEnd2 x.O x.numR nP numJ lay.nB lay.dX lay.dZ ≤ CTX
  /-- the tables -/
  sbo : ∀ s < lay.mO, μ (x.SBO + s) = (sr2lakptSB lay (·.nO) s : ℤ)
  sbf : ∀ s < lay.mF, μ (x.SBF + s) = (sr2lakptSB lay (·.nF) s : ℤ)
  sh : ∀ i < 17 * 2 ^ 17, μ (x.SH + i) = (sr2lakptRotE i : ℤ)
  mt : ∀ i < x.R, μ (x.MT + i) = ((i % 17 : ℕ) : ℤ)
  hR : sr2lagRad lay + 289 ≤ x.R
  minf : ∀ c < 2 ^ (17 * lay.mF),
    μ (x.MINF + c) = (sr2lagCodeS lay.mF (sr2lagCA φ (sr2lakptDec lay.mF c)) : ℤ)
  argf : ∀ c < 2 ^ (17 * lay.mF), ∀ l : Fin lay.dX,
    μ (x.ARGF + c * lay.dX + l.val) = ((sr2lagCX φ (sr2lakptDec lay.mF c) l).val : ℤ)
  rka : ∀ c ≤ 2 ^ (17 * lay.mF), μ (x.RKA + c) = (sr2lakptRkCnt (sr2lakptRkG φ) c : ℤ)
  mino : ∀ c < 2 ^ (17 * lay.mO),
    μ (x.MINO + c) = (sr2lagCodeS lay.mO (sr2lagPRep φ (sr2lakptDec lay.mO c)) : ℤ)
  argo : ∀ c < 2 ^ (17 * lay.mO), ∀ l < lay.dZ,
    μ (x.ARGO + c * lay.dZ + l) = (sr2lakptDig (sr2lakptArgB
      (sr2lakptGP lay.mO lay.dZ (sr2lakptMat (sr2lakptNO φ)) c) (2 ^ (17 * lay.mO))
        (17 ^ lay.dZ)) l : ℤ)
  rkb : ∀ c < 2 ^ (17 * lay.mO),
    μ (x.RKB + c) = (sr2lakptRbC (sr2lakptRbG φ) (sr2lakptRbK lay) c (sr2lakptRbK lay c) : ℤ)
  nfo : ∀ s < lay.mO, ∀ l < lay.dX,
    μ (x.NFO + s * lay.dX + l) = (sr2lakptMat (sr2lakptNFO φ) s l : ℤ)
  /-- the extents -/
  iSBO : Sr2lakptIn CTX x.SC x.SBO lay.mO
  iSBF : Sr2lakptIn CTX x.SC x.SBF lay.mF
  iSH : Sr2lakptIn CTX x.SC x.SH (17 * 2 ^ 17)
  iMT : Sr2lakptIn CTX x.SC x.MT x.R
  iMINF : Sr2lakptIn CTX x.SC x.MINF (2 ^ (17 * lay.mF))
  iARGF : Sr2lakptIn CTX x.SC x.ARGF (2 ^ (17 * lay.mF) * lay.dX)
  iRKA : Sr2lakptIn CTX x.SC x.RKA (2 ^ (17 * lay.mF) + 1)
  iMINO : Sr2lakptIn CTX x.SC x.MINO (2 ^ (17 * lay.mO))
  iARGO : Sr2lakptIn CTX x.SC x.ARGO (2 ^ (17 * lay.mO) * lay.dZ)
  iRKB : Sr2lakptIn CTX x.SC x.RKB (2 ^ (17 * lay.mO))
  iNFO : Sr2lakptIn CTX x.SC x.NFO (lay.mO * lay.dX)

/-- The header facts at `O`. -/
def Sr2lakptHdrAt (μ : ℕ → ℤ) (O : ℕ) (lay : Sr2lakLay) (φ : Sr2lakDig lay) (numR : ℕ)
    {numJ nP : ℕ} (π : Fin numJ → Fin nP) : Prop :=
  μ O = ((sr2lagPts lay φ π : Sr2lakPts numR numJ nP).nOut : ℤ) ∧
  μ (O + 1) = ((sr2lagPts lay φ π : Sr2lakPts numR numJ nP).nRP : ℤ) ∧
  μ (O + 2) = ((sr2lagPts lay φ π : Sr2lakPts numR numJ nP).nMP : ℤ)

/-! ## The contracts of the stages written elsewhere -/

/-- **KEY table** (partner): a 1-index fill, args `[(2^17)^mO, KEY, PB, CTX]`, LAY at `CTX + 2`.
Scratch `DK lay` cells from `PB` on, word bound `WK lay`. -/
def Sr2lakptKeyH (cK : Sr2lakLay → ℕ → List Stmt) (TK DK WK : Sr2lakLay → ℕ) : Prop :=
  ∀ (T lay : Sr2lakLay), Sr2lakptSameTy T lay → ∀ (P : Program) (b : ℕ), Sr2lakptCode (cK T) P b →
  ∀ (lim : Limits) (dp : ℕ) (μ : ℕ → ℤ) (KEY PB CTX LAY : ℕ),
    Std lim → dp + 4 ≤ lim.depth → μ (CTX + 2) = (LAY : ℤ) → Seg μ LAY (sr2lakqLay lay) →
    LAY + (sr2lakqLay lay).length ≤ CTX → CTX + 3 ≤ KEY → KEY + (2 ^ 17) ^ lay.mO ≤ PB →
    PB + DK lay ≤ lim.space → ((lim.space + WK lay : ℕ) : ℤ) ≤ lim.word → (lim.space : ℤ) ≤ lim.word →
    (∀ β < lay.nB, lay.blkTy β < lay.nTy) →
    Meets lim P b dp [(((2 ^ 17) ^ lay.mO : ℕ) : ℤ), (KEY : ℤ), (PB : ℤ), (CTX : ℤ)] μ (TK lay)
      (fun _ μ' => (∀ c < (2 ^ 17) ^ lay.mO, μ' (KEY + c) = (sr2lakptRbK lay c : ℤ)) ∧
        ∀ a < PB, (a < KEY ∨ KEY + (2 ^ 17) ^ lay.mO ≤ a) → μ' a = μ a)

/-- **Per-point stage** (partner): args `[numR, nP, numJ, CTX]`, the tables `Sr2lakptTabs`, the
header at `O`. Writes all point fields at `O`, keeps everything below `OUTER = O + 3`. Scratch
`DP` cells from `SC` on, word bound `WP`. -/
def Sr2lakptPtH (cP : Sr2lakLay → ℕ → List Stmt) (TP DP WP : ℕ → ℕ → ℕ → Sr2lakLay → ℕ) :
    Prop :=
  ∀ (T lay : Sr2lakLay), Sr2lakptSameTy T lay → ∀ (P : Program) (b : ℕ), Sr2lakptCode (cP T) P b →
  ∀ (lim : Limits) (dp : ℕ) (μ : ℕ → ℤ) (φ : Sr2lakDig lay) {numJ nP : ℕ}
    (π : Fin numJ → Fin nP) (numR CTX : ℕ) (x : Sr2lakptCx),
    Std lim → dp + 8 ≤ lim.depth → Sr2lakptTabs μ CTX x lay φ π → x.numR = numR →
    (∀ β < lay.nB, lay.blkTy β < lay.nTy) → lay.JT ≤ lay.dX + lay.SP →
    Sr2lakptHdrAt μ x.O lay φ numR π →
    x.SC + DP numR nP numJ lay ≤ lim.space → ((lim.space + WP numR nP numJ lay : ℕ) : ℤ) ≤ lim.word →
    (lim.space : ℤ) ≤ lim.word →
    Meets lim P b dp [(numR : ℤ), (nP : ℤ), (numJ : ℤ), (CTX : ℤ)] μ (TP numR nP numJ lay)
      (fun _ μ' => Sr2lakptAt μ' x.O lay φ numR π ∧ ∀ a < sr2lakptOUTER x.O, μ' a = μ a)

/-- **Header stage** (core owner): args `[numR, nP, numJ, CTX]`; writes `O, O + 1, O + 2`. -/
def Sr2lakptHdrH (cH : Sr2lakLay → ℕ → List Stmt) (TH DH WH : ℕ → ℕ → ℕ → Sr2lakLay → ℕ) :
    Prop :=
  ∀ (T lay : Sr2lakLay), Sr2lakptSameTy T lay → ∀ (P : Program) (b : ℕ), Sr2lakptCode (cH T) P b →
  ∀ (lim : Limits) (dp : ℕ) (μ : ℕ → ℤ) (φ : Sr2lakDig lay) {numJ nP : ℕ}
    (π : Fin numJ → Fin nP) (numR CTX : ℕ) (x : Sr2lakptCx),
    Std lim → dp + 8 ≤ lim.depth → Sr2lakptTabs μ CTX x lay φ π → x.numR = numR →
    (∀ β < lay.nB, lay.blkTy β < lay.nTy) →
    x.SC + DH numR nP numJ lay ≤ lim.space → ((lim.space + WH numR nP numJ lay : ℕ) : ℤ) ≤ lim.word →
    (lim.space : ℤ) ≤ lim.word →
    Meets lim P b dp [(numR : ℤ), (nP : ℤ), (numJ : ℤ), (CTX : ℤ)] μ (TH numR nP numJ lay)
      (fun _ μ' => Sr2lakptHdrAt μ' x.O lay φ numR π ∧
        ∀ a < x.SC, (a < x.O ∨ x.O + 3 ≤ a) → μ' a = μ a)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, point data: the core's addresses, code and statement
(`ModSr2LayAffineKindRamFrPtsCoreDef`)

Prefix `sr2lakptC`. Definitions only.

**Memory plan** above the outputs (`E = END2 = sr2lakptEnd2 O numR nP numJ nB dX dZ`,
`NCF = 2^{17 mF}`, `NCO = 2^{17 mO}`, `R = rad + 289`, `TPK = 289 + 17·2^17`):

    CTX  = E                       record: cells 2..20 (`Sr2lakptTabs`), 40..52 the extras
    SBO  = CTX + 64     (mO)       SBF = SBO + mO (mF)      MT = SBF + mF (R)
    SH   = MT + R  (17·2^17)       FXS = SH + 17·2^17      (Fx: its MT, its MAT, then TP)
    MINF = FXS + R + mF·dX         ARGF = MINF + NCF        RKA = TPEnd mF dX MINF NCF (NCF+1)
    OXS  = RKA + NCF + 1           MINO = OXS + mO·dZ       ARGO = MINO + NCO
    KEY  = TPEnd mO dZ MINO NCO    CNT = KEY + NCO          RKB = CNT + NCO
    NFO  = RKB + NCO  (mO·dX)      SC  = NFO + mO·dX + 64   (header/per-point scratch)

Extras at `CTX + 40 + i`: `[mF, mO, dX, dZ, NCF, NCO, 17^dX, 17^dZ, FXS, OXS, KEY, CNT, R]`.

**Code** (`sr2lakptCCode X T b`, indices relative to `b`): 0 top, 1–5 stages A–E, 6–15 the TP
family, 16 MtN, 17 Neg, 18 Fx, 19 div, 20 pow2, 21 log2, 22 pow17, 23–25 the NO fill, 26 Ox,
27–29 the NFO fill, 30–33 the two SB fills, 34 Rk, 35 Rb; then the KEY code, the header code
and the per-point code of the bundle `X` (`Sr2lakptExt`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Addresses -/

section Addr

variable (lay : Sr2lakLay) (O numR nP numJ : ℕ)

def sr2lakptCR : ℕ := sr2lagRad lay + 289
def sr2lakptCNF : ℕ := 2 ^ (17 * lay.mF)
def sr2lakptCNO : ℕ := 2 ^ (17 * lay.mO)
def sr2lakptCCTX : ℕ := sr2lakptEnd2 O numR nP numJ lay.nB lay.dX lay.dZ
def sr2lakptCSBO : ℕ := sr2lakptCCTX lay O numR nP numJ + 64
def sr2lakptCSBF : ℕ := sr2lakptCSBO lay O numR nP numJ + lay.mO
def sr2lakptCMT : ℕ := sr2lakptCSBF lay O numR nP numJ + lay.mF
def sr2lakptCSH : ℕ := sr2lakptCMT lay O numR nP numJ + sr2lakptCR lay
def sr2lakptCFXS : ℕ := sr2lakptCSH lay O numR nP numJ + 17 * 2 ^ 17
def sr2lakptCMINF : ℕ := sr2lakptCFXS lay O numR nP numJ + sr2lakptCR lay + lay.mF * lay.dX
def sr2lakptCARGF : ℕ := sr2lakptCMINF lay O numR nP numJ + sr2lakptCNF lay
def sr2lakptCRKA : ℕ :=
  sr2lakptTPEnd lay.mF lay.dX (sr2lakptCMINF lay O numR nP numJ) (sr2lakptCNF lay)
def sr2lakptCOXS : ℕ := sr2lakptCRKA lay O numR nP numJ + sr2lakptCNF lay + 1
def sr2lakptCMINO : ℕ := sr2lakptCOXS lay O numR nP numJ + lay.mO * lay.dZ
def sr2lakptCARGO : ℕ := sr2lakptCMINO lay O numR nP numJ + sr2lakptCNO lay
def sr2lakptCKEY : ℕ :=
  sr2lakptTPEnd lay.mO lay.dZ (sr2lakptCMINO lay O numR nP numJ) (sr2lakptCNO lay)
def sr2lakptCCNT : ℕ := sr2lakptCKEY lay O numR nP numJ + sr2lakptCNO lay
def sr2lakptCRKB : ℕ := sr2lakptCCNT lay O numR nP numJ + sr2lakptCNO lay
def sr2lakptCNFO : ℕ := sr2lakptCRKB lay O numR nP numJ + sr2lakptCNO lay
def sr2lakptCSC : ℕ := sr2lakptCNFO lay O numR nP numJ + lay.mO * lay.dX + 64

variable (POOL FR LAY : ℕ)

/-- **The record values** of the core. -/
def sr2lakptCX : Sr2lakptCx where
  LAY := LAY
  FR := FR
  SBO := sr2lakptCSBO lay O numR nP numJ
  SBF := sr2lakptCSBF lay O numR nP numJ
  SH := sr2lakptCSH lay O numR nP numJ
  MT := sr2lakptCMT lay O numR nP numJ
  MINF := sr2lakptCMINF lay O numR nP numJ
  ARGF := sr2lakptCARGF lay O numR nP numJ
  RKA := sr2lakptCRKA lay O numR nP numJ
  MINO := sr2lakptCMINO lay O numR nP numJ
  ARGO := sr2lakptCARGO lay O numR nP numJ
  RKB := sr2lakptCRKB lay O numR nP numJ
  NFO := sr2lakptCNFO lay O numR nP numJ
  POOL := POOL
  O := O
  numR := numR
  nP := nP
  numJ := numJ
  SC := sr2lakptCSC lay O numR nP numJ
  R := sr2lakptCR lay



end Addr

/-! ## 2. Bodies -/

/-- `17^e`. Args `[e]`; locals `1` power, `2` counter. -/
def sr2lakptP17Body : Stmt :=
  .set 1 (k 1) ;;
  .set 2 (k 0) ;;
  .while (v 2 <' v 0) (
    .set 1 (v 1 *' k 17) ;;
    .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 1)

/-- The END2 expression from args `[numR, nP, numJ, POOL, FR, LAY, O]`. -/
def sr2lakptCE2 : Expr :=
  v 6 +' k 3 +' (v 0 *' v 1) *' (k 2 +' k 2 *' M (v 5) +' M (v 5 +' k 1) +' M (v 5 +' k 2)) +'
    v 0 *' v 2

/-- **The top body** (args `[numR, nP, numJ, POOL, FR, LAY, O]`; local `7 = CTX`, `8` junk). -/
def sr2lakptCTop (iA iB iC iD iE iH iP : ℕ) : Stmt :=
  .set 7 sr2lakptCE2 ;;
  .call iA [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] 8 ;;
  .call iB [v 7] 8 ;;
  .call iC [v 7] 8 ;;
  .call iD [v 7] 8 ;;
  .call iE [v 7] 8 ;;
  .call iH [v 0, v 1, v 2, v 7] 8 ;;
  .call iP [v 0, v 1, v 2, v 7] 8 ;;
  .set 0 (v 7)

/-- **Stage A**, the record (args `[numR, nP, numJ, POOL, FR, LAY, O, CTX]`). -/
def sr2lakptCA (iPow iP17 : ℕ) : Stmt :=
  .set 8 (M (v 5 +' k 8)) ;;
  .set 9 (M (v 5 +' k 9)) ;;
  .set 10 (M (v 5 +' k 1)) ;;
  .set 11 (M (v 5 +' k 2)) ;;
  .set 12 (M (v 5 +' k 17) +' k 289) ;;
  .call iPow [k 17 *' v 8] 13 ;;
  .call iPow [k 17 *' v 9] 14 ;;
  .call iP17 [v 10] 15 ;;
  .call iP17 [v 11] 16 ;;
  .set 17 (v 7 +' k 64) ;;
  .set 18 (v 17 +' v 9) ;;
  .set 19 (v 18 +' v 8) ;;
  .set 20 (v 19 +' v 12) ;;
  .set 21 (v 20 +' k 2228224) ;;
  .set 22 (v 21 +' v 12 +' v 8 *' v 10) ;;
  .set 23 (v 22 +' v 13) ;;
  .set 24 (v 22 +' v 13 +' v 13 *' v 10 +' k 2228513 +' k 2 *' v 10 +' k 2 *' v 8) ;;
  .set 25 (v 24 +' v 13 +' k 1) ;;
  .set 26 (v 25 +' v 9 *' v 11) ;;
  .set 27 (v 26 +' v 14) ;;
  .set 28 (v 26 +' v 14 +' v 14 *' v 11 +' k 2228513 +' k 2 *' v 11 +' k 2 *' v 9) ;;
  .set 29 (v 28 +' v 14) ;;
  .set 30 (v 29 +' v 14) ;;
  .set 31 (v 30 +' v 14) ;;
  .set 32 (v 31 +' v 9 *' v 10 +' k 64) ;;
  .store (v 7 +' k 2) (v 5) ;; .store (v 7 +' k 3) (v 4) ;; .store (v 7 +' k 4) (v 17) ;;
  .store (v 7 +' k 5) (v 18) ;; .store (v 7 +' k 6) (v 20) ;; .store (v 7 +' k 7) (v 19) ;;
  .store (v 7 +' k 8) (v 22) ;; .store (v 7 +' k 9) (v 23) ;; .store (v 7 +' k 10) (v 24) ;;
  .store (v 7 +' k 11) (v 26) ;; .store (v 7 +' k 12) (v 27) ;; .store (v 7 +' k 13) (v 30) ;;
  .store (v 7 +' k 14) (v 31) ;; .store (v 7 +' k 15) (v 3) ;; .store (v 7 +' k 16) (v 6) ;;
  .store (v 7 +' k 17) (v 0) ;; .store (v 7 +' k 18) (v 1) ;; .store (v 7 +' k 19) (v 2) ;;
  .store (v 7 +' k 20) (v 32) ;;
  .store (v 7 +' k 40) (v 8) ;; .store (v 7 +' k 41) (v 9) ;; .store (v 7 +' k 42) (v 10) ;;
  .store (v 7 +' k 43) (v 11) ;; .store (v 7 +' k 44) (v 13) ;; .store (v 7 +' k 45) (v 14) ;;
  .store (v 7 +' k 46) (v 15) ;; .store (v 7 +' k 47) (v 16) ;; .store (v 7 +' k 48) (v 21) ;;
  .store (v 7 +' k 49) (v 25) ;; .store (v 7 +' k 50) (v 28) ;; .store (v 7 +' k 51) (v 29) ;;
  .store (v 7 +' k 52) (v 12) ;;
  .set 0 (k 0)

/-- A record cell. -/
abbrev sr2lakptCM (i : ℕ) : Expr := M (v 0 +' k i)

/-- **Stage B**: the SB tables, the mod-17 table and the Rot table (args `[CTX]`). -/
def sr2lakptCB (iXo iXf iMtn iRot : ℕ) : Stmt :=
  .call iXo [sr2lakptCM 41, sr2lakptCM 4, sr2lakptCM 4 +' sr2lakptCM 41, v 0 +' k 2] 1 ;;
  .call iXf [sr2lakptCM 40, sr2lakptCM 5, sr2lakptCM 5 +' sr2lakptCM 40, v 0 +' k 2] 1 ;;
  .call iMtn [sr2lakptCM 7, sr2lakptCM 52] 1 ;;
  .call iRot [sr2lakptCM 6] 1 ;;
  .set 0 (k 0)

/-- **Stage C**: the fixed pass and RankA (args `[CTX]`). -/
def sr2lakptCC (iFx iRk : ℕ) : Stmt :=
  .call iFx [sr2lakptCM 40, sr2lakptCM 42, sr2lakptCM 3, sr2lakptCM 48, sr2lakptCM 46,
    sr2lakptCM 44, sr2lakptCM 52] 1 ;;
  .call iRk [sr2lakptCM 8, sr2lakptCM 10, sr2lakptCM 44] 1 ;;
  .set 0 (k 0)

/-- **Stage D**: the omitted pass, the KEY table and RankB (args `[CTX]`). -/
def sr2lakptCD (iOx iK iRb : ℕ) : Stmt :=
  .call iOx [sr2lakptCM 41, sr2lakptCM 43, sr2lakptCM 49, sr2lakptCM 47, sr2lakptCM 45, v 0] 1 ;;
  .call iK [sr2lakptCM 45, sr2lakptCM 50, sr2lakptCM 50 +' sr2lakptCM 45, v 0] 1 ;;
  .call iRb [sr2lakptCM 11, sr2lakptCM 50, sr2lakptCM 51, sr2lakptCM 13, sr2lakptCM 45,
    sr2lakptCM 45] 1 ;;
  .set 0 (k 0)

/-- **Stage E**: the `−PFO` matrix (args `[CTX]`). -/
def sr2lakptCE (iF2 : ℕ) : Stmt :=
  .call iF2 [sr2lakptCM 41, k 1, sr2lakptCM 42, sr2lakptCM 14,
    sr2lakptCM 14 +' sr2lakptCM 41 *' sr2lakptCM 42, v 0] 1 ;;
  .set 0 (k 0)

/-! ## 3. Code -/

/-- The TP family at `b + 6 ..`. -/
def sr2lakptCTPx (b : ℕ) : Sr2lakptTPIx :=
  ⟨b + 6, b + 7, b + 8, b + 9, b + 10, b + 11, b + 13, b + 14, b + 12⟩

def sr2lakptCFxx (b : ℕ) : Sr2lakptFxIx :=
  ⟨sr2lakptCTPx b, b + 16, b + 17, b + 15⟩

def sr2lakptCOxx (b : ℕ) : Sr2lakptOxIx :=
  ⟨sr2lakptCTPx b, b + 23, b + 24, b + 25, b + 19, b + 20, b + 21, b + 15⟩

/-- The external procedures: KEY (partner), header, per-point (partner), with their costs. -/
structure Sr2lakptExt where
  cK : Sr2lakLay → ℕ → List Stmt
  TK : Sr2lakLay → ℕ
  DK : Sr2lakLay → ℕ
  WK : Sr2lakLay → ℕ
  cH : Sr2lakLay → ℕ → List Stmt
  TH : ℕ → ℕ → ℕ → Sr2lakLay → ℕ
  DH : ℕ → ℕ → ℕ → Sr2lakLay → ℕ
  WH : ℕ → ℕ → ℕ → Sr2lakLay → ℕ
  cP : Sr2lakLay → ℕ → List Stmt
  TP : ℕ → ℕ → ℕ → Sr2lakLay → ℕ
  DP : ℕ → ℕ → ℕ → Sr2lakLay → ℕ
  WP : ℕ → ℕ → ℕ → Sr2lakLay → ℕ

/-- The bundle meets its contracts. -/
structure Sr2lakptExtOK (X : Sr2lakptExt) : Prop where
  key : Sr2lakptKeyH X.cK X.TK X.DK X.WK
  hdr : Sr2lakptHdrH X.cH X.TH X.DH X.WH
  pt : Sr2lakptPtH X.cP X.TP X.DP X.WP

/-- Offsets of the external codes. -/
def sr2lakptCoK (b : ℕ) : ℕ := b + 36
def sr2lakptCoH (X : Sr2lakptExt) (T : Sr2lakLay) (b : ℕ) : ℕ :=
  sr2lakptCoK b + (X.cK T (sr2lakptCoK b)).length
def sr2lakptCoP (X : Sr2lakptExt) (T : Sr2lakLay) (b : ℕ) : ℕ :=
  sr2lakptCoH X T b + (X.cH T (sr2lakptCoH X T b)).length

/-- The 36 fixed bodies at `b`. -/
def sr2lakptCFix (X : Sr2lakptExt) (T : Sr2lakLay) (b : ℕ) : List Stmt :=
  [sr2lakptCTop (b + 1) (b + 2) (b + 3) (b + 4) (b + 5) (sr2lakptCoH X T b) (sr2lakptCoP X T b),
    sr2lakptCA (b + 20) (b + 22), sr2lakptCB (b + 30) (b + 32) (b + 16) (b + 7),
    sr2lakptCC (b + 18) (b + 34), sr2lakptCD (b + 26) (sr2lakptCoK b) (b + 35),
    sr2lakptCE (b + 27),
    sr2lakptMtBody, sr2lakptRotBody, sr2lakptFillBody, sr2lakptPassBody (b + 8) (b + 10) (b + 14),
    sr2lakptScanBody (b + 8) (b + 11) (b + 13) (b + 14), sr2lakptCodeBody (b + 12),
    sr2lakptDotBody, sr2lkreCopyBody, sr2lakqnIncBody, sr2lakptTPBody (sr2lakptCTPx b),
    sr2lakptMtNBody, sr2lakptNegBody, sr2lakptFxBody (sr2lakptCFxx b), srDivNatBody, paPow2Body,
    srLog2Body, sr2lakptP17Body,
    sr2lkrf2Body (b + 24), sr2lakrfxBody (b + 25),
    sr2lnkrexBody 5 2 (b + 19) (b + 20) (b + 21) (sr2lakptNoE T),
    sr2lakptOxBody (sr2lakptCOxx b),
    sr2lkrf2Body (b + 28), sr2lakrfxBody (b + 29),
    sr2lnkrexBody 5 2 (b + 19) (b + 20) (b + 21) (sr2lakptFoE T),
    sr2lakrfxBody (b + 31), sr2lnkrexBody 5 2 (b + 19) (b + 20) (b + 21) (sr2lakptSbE 2 T (·.nO)),
    sr2lakrfxBody (b + 33), sr2lnkrexBody 5 2 (b + 19) (b + 20) (b + 21) (sr2lakptSbE 1 T (·.nF)),
    sr2lakptRkBody, sr2lakptRbBody]

theorem sr2lakpt_cFix_len (X : Sr2lakptExt) (T : Sr2lakLay) (b : ℕ) :
    (sr2lakptCFix X T b).length = 36 := rfl

/-- **The core code** at `b`. -/
def sr2lakptCCode (X : Sr2lakptExt) (T : Sr2lakLay) (b : ℕ) : List Stmt :=
  sr2lakptCFix X T b ++ X.cK T (sr2lakptCoK b) ++ X.cH T (sr2lakptCoH X T b) ++
    X.cP T (sr2lakptCoP X T b)

/-! ## 4. Costs -/

/-- The per-type sum of the fixed slot counts (bounds the `nF` table constants of stage B). -/
def sr2lakptLF (lay : Sr2lakLay) : ℕ := ∑ j ∈ Finset.range lay.nTy, (lay.tys j).nF

section Cost

variable (X : Sr2lakptExt) (numR nP numJ : ℕ) (lay : Sr2lakLay)

/-- Stage times. -/
def sr2lakptCTA : ℕ := 30 * (17 * lay.mF) + 30 * (17 * lay.mO) + 40 * (lay.dX + lay.dZ) + 1000
def sr2lakptCTB : ℕ :=
  sr2lakrfxT lay.mO (sr2lakptSbT lay.nB lay.nTy) + sr2lakrfxT lay.mF (sr2lakptSbT lay.nB lay.nTy) +
    sr2lakptMtNT (sr2lakptCR lay) + sr2lakptRotT + 200
def sr2lakptCTC : ℕ :=
  sr2lakptFxT lay.mF lay.dX (17 ^ lay.dX) (sr2lakptCNF lay) (sr2lakptCR lay) +
    sr2lakptRkT (sr2lakptCNF lay) + 200
def sr2lakptCTD : ℕ :=
  sr2lakptOxT lay (sr2lakptCR lay) (17 ^ lay.dZ) (sr2lakptCNO lay) + X.TK lay +
    sr2lakptRbT (sr2lakptCNO lay) (sr2lakptCNO lay) + 200
def sr2lakptCTE : ℕ := sr2lkrf2T lay.mO 1 lay.dX (sr2lakptFoT lay (sr2lakptCR lay)) + 200

/-- Cells used from `O` on (`dIn + RHO`: the matrix fills need `dIn, RHO ≤ space`). -/
def sr2lakptCCells : ℕ :=
  sr2lakptCSC lay 0 numR nP numJ + X.DK lay + X.DH numR nP numJ lay + X.DP numR nP numJ lay +
    sr2lagRad lay + lay.dIn + lay.RHO + 1000

/-- The word bound (beyond `lim.space`). -/
def sr2lakptCWord : ℕ :=
  2 * (sr2lakptCNF lay + 17 ^ lay.dX + sr2lakptCNO lay + 17 ^ lay.dZ + 2 ^ 17) +
    2 * (sr2lakptNoK lay + sr2lakptFoK lay) + 4 * sr2lakptCR lay + 2 * (lay.nTy + 1) +
    2 * (lay.mF + lay.mO + lay.dX + lay.dZ + 1) +
    2 * (sr2lakptLQ lay + sr2lakptLF lay) + lay.dIn +
    X.WK lay + X.WH numR nP numJ lay + X.WP numR nP numJ lay + 1000

/-- The time of the core. -/
def sr2lakptCTime : ℕ :=
  sr2lakptCTA lay + sr2lakptCTB lay + sr2lakptCTC lay + sr2lakptCTD X lay + sr2lakptCTE lay +
    X.TH numR nP numJ lay + X.TP numR nP numJ lay + 200

end Cost

/-! ## 5. The core statement -/

/-- **The generic point-data core** at an arbitrary layout `lay` with types `T`. -/
def Sr2lakptCoreSpec (X : Sr2lakptExt) : Prop :=
  ∀ (T lay : Sr2lakLay), Sr2lakptSameTy T lay →
  ∀ (P : Program) (b : ℕ), Sr2lakptCode (sr2lakptCCode X T) P b → ∀ (R : Program)
    (lim : Limits) (dp : ℕ) (φ : Sr2lakDig lay) {numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (numR : ℕ) (μ : ℕ → ℤ) (POOL FR LAY O : ℕ),
    Std lim → dp + 12 ≤ lim.depth →
    Sr2lcDigitsAt μ FR (sr2lcDigits φ) → FR + sr2lagND lay ≤ O →
    Seg μ LAY (sr2lakqLay lay) → LAY + (sr2lakqLay lay).length ≤ O →
    (∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ)) → POOL + numJ ≤ O →
    (∀ β < lay.nB, lay.blkTy β < lay.nTy) → lay.JT ≤ lay.dX + lay.SP →
    O + sr2lakptCCells X numR nP numJ lay ≤ lim.space →
    ((lim.space + sr2lakptCWord X numR nP numJ lay : ℕ) : ℤ) ≤ lim.word →
    Meets lim (P ++ R) b dp (sr2lakptArgs numR nP numJ POOL FR LAY O) μ
      (sr2lakptCTime X numR nP numJ lay)
      (fun res μ' => res = (sr2lakptEnd2 O numR nP numJ lay.nB lay.dX lay.dZ : ℤ) ∧
        Sr2lakptAt μ' O lay φ numR π ∧ ∀ a < O, μ' a = μ a)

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
# W16(a) affine kind RAM: the param block in closed form (`ModSr2LayAffineKindRamPar`)

Prefix `sr2lakrp`. Pure math for the param procedure of the affine RAM half (`sr2lakd_ram`).
The dims of the affine family at `(η, N, es)` are `nd = sr2lagND lay`, `rad = sr2lagRad lay`,
`si = sr2lakSi S η N es` with `lay = sr2lakLay L n η N es`; all depend on `(η, N, es)` only
through the block counts `ns_j = sr2lakNs L n η N es j` (and the tile index).

* `sr2lakrp_sumk`: a sum over blocks of a function of the block type is `Σ_j ns_j g_j`.
* `sr2lakrp_nd`: `sr2lagND lay = sr2lakrpND L n ns` (closed form over the per-type constants).
* `sr2lakrp_nmax`: `lay.nmax = sup_{j : ns_j > 0} max(nF_j, nO_j)`, so
  `sr2lagRad lay = 272 · (that)!` (`sr2lakrp_rad`).
* The tile index: reuse `sr2lnkrs_si_eq` (the affine `si` is the nested grid index by `rfl`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. The block counts as linear forms -/

/-- The scale `(1 + η/δ)/bw` of `Lr / bw`. -/
noncomputable def sr2lakrpSc (L : Sr2LaySpec) (n : ℕ) (η : ℚ) : ℚ :=
  (1 + η / sr2lnksDel L) / sr2lakBw L n

/-- **The linear form of `ns_j`**, stored at offset `o`. -/
noncomputable def sr2lakrpNsLS (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (j : Fin L.nb) (o : ℕ) :
    Sr2lvkdrLS :=
  ⟨List.ofFn fun r : Fin L.nb => if r = j then 1 else 0, sr2lakrpSc L n η,
    sr2lakrpSc L n η, true, o⟩

theorem sr2lakrp_sc_nonneg {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) {η : ℚ} (hη : 0 ≤ η) : 0 ≤ sr2lakrpSc L n η := by
  have := sr2laksg_del_pos hk hL
  unfold sr2lakrpSc; positivity

/-- **`ns_j` from the λ table.** -/
theorem sr2lakrp_ns_val {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    {lf : ℕ → ℤ × ℤ} (hT : Sr2lnkrpTab L N es lf) (j : Fin L.nb) (o : ℕ) :
    (sr2lakrpNsLS L n η j o).val lf (Nat.log2 N) = sr2lakNs L n η N es j := by
  have hsc := sr2lakrp_sc_nonneg hk hL n hη
  rw [Sr2lvkdrLS.val_eq _ hsc hsc lf (fun r hr => by
    simp only [sr2lakrpNsLS, List.length_ofFn] at hr
    exact (hT ⟨r, hr⟩).1)]
  simp only [sr2lakrpNsLS, ite_true]
  rw [sr2lnkrp_qsum_ind hT j]
  unfold sr2lakNs sr2laksgNs sr2lnkNs sr2lnksLr
  rw [show ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) * ((((Nat.log2 N : ℚ) + 1) *
      (1 + η / sr2lnksDel L) : ℚ) : ℝ) / (sr2lakBp L (sr2lakNw L n) : ℝ) =
      ((L.lam (es.map (srExchRate N)) j * (sr2lakrpSc L n η * (Nat.log2 N : ℕ) +
        sr2lakrpSc L n η) : ℚ) : ℝ) by
    unfold sr2lakrpSc sr2lakBw sr2lnksXs; push_cast; ring, sr2lnkrp_ceil_cast]

/-! ## 2. Sums over blocks -/

section Blocks

variable (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- **A sum over blocks of a function of the block type index.** -/
theorem sr2lakrp_sumk (g : ℕ → ℕ) :
    ∑ β ∈ range (sr2lakBlks L n η N es).length, g ((sr2lakBlks L n η N es).getD β 0) =
      ∑ j : Fin L.nb, sr2lakNs L n η N es j * g j.val := by
  rw [sr2lakrt_range_getD g]
  unfold sr2lakBlks
  rw [List.map_flatMap, sr2lakrt_sum_flatMap]
  simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
  rw [Fin.sum_univ_def]


/-- Membership in the block list. -/
theorem sr2lakrp_mem_blks {k : ℕ} :
    k ∈ sr2lakBlks L n η N es ↔ ∃ j : Fin L.nb, 0 < sr2lakNs L n η N es j ∧ k = j.val := by
  unfold sr2lakBlks
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_replicate]
  constructor
  · rintro ⟨j, ⟨h0, rfl⟩⟩; exact ⟨j, Nat.pos_of_ne_zero h0, rfl⟩
  · rintro ⟨j, h0, rfl⟩; exact ⟨j, Nat.pos_iff_ne_zero.mp h0, rfl⟩

end Blocks

/-! ## 3. The number of digits -/

/-- Per-type total `Σ_j ns_j f(type j)`. -/
noncomputable def sr2lakrpT (L : Sr2LaySpec) (n : ℕ) (ns : Fin L.nb → ℕ) (f : Sr2lakTy → ℕ) : ℕ :=
  ∑ j : Fin L.nb, ns j * f (sr2lakTy L n j)

/-- Per-index total `Σ_j ns_j g(j)`. -/
noncomputable def sr2lakrpK (L : Sr2LaySpec) (ns : Fin L.nb → ℕ) (g : ℕ → ℕ) : ℕ :=
  ∑ j : Fin L.nb, ns j * g j.val

/-- **The closed form of `sr2lagND`** over block counts `ns`. -/
noncomputable def sr2lakrpND (L : Sr2LaySpec) (n : ℕ) (ns : Fin L.nb → ℕ) : ℕ :=
  sr2lakrpT L n ns (·.nF) * sr2lakrpK L ns (sr2lakDXk L n) +
    sr2lakrpT L n ns (·.rho) * (sr2lakrpK L ns (sr2lakDXk L n) + sr2lakrpK L ns (sr2lakDZk L n) +
      (sr2lakrpT L n ns (·.ap) + sr2lakrpT L n ns (·.sp) + sr2lakrpT L n ns (·.rl)) +
      (sr2lakrpT L n ns (·.tp) + sr2lakrpT L n ns (·.rt))) +
    sr2lakrpT L n ns (·.sp) * sr2lakrpK L ns (sr2lakDXk L n) +
    2 ^ sr2lakrpT L n ns (·.ap) * 17 ^ sr2lakrpT L n ns (·.sp) * 2 ^ sr2lakrpT L n ns (·.rl) *
      sr2lakrpT L n ns (fun τ => 1 + τ.nF) +
    sr2lakrpT L n ns (fun τ => 2 ^ (τ.ap + τ.tp) * (1 + τ.nO))

section ND

variable (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lakrp_dX :
    (sr2lakLay L n η N es).dX = sr2lakrpK L (sr2lakNs L n η N es) (sr2lakDXk L n) :=
  sr2lakrp_sumk L n η N es _

theorem sr2lakrp_dZ :
    (sr2lakLay L n η N es).dZ = sr2lakrpK L (sr2lakNs L n η N es) (sr2lakDZk L n) :=
  sr2lakrp_sumk L n η N es _

theorem sr2lakrp_tot (f : Sr2lakTy → ℕ) :
    (sr2lakLay L n η N es).tot f = sr2lakrpT L n (sr2lakNs L n η N es) f :=
  sr2lakrt_tot L n η N es f

/-- **`nd` in closed form.** -/
theorem sr2lakrp_nd :
    sr2lagND (sr2lakLay L n η N es) = sr2lakrpND L n (sr2lakNs L n η N es) := by
  have hFFW : sr2lagFFW (sr2lakLay L n η N es) =
      (sr2lakLay L n η N es).tot (fun τ => 1 + τ.nF) := rfl
  have hOF : sr2lagOFoff (sr2lakLay L n η N es) (sr2lakLay L n η N es).nB =
      (sr2lakLay L n η N es).tot (fun τ => 2 ^ (τ.ap + τ.tp) * (1 + τ.nO)) := rfl
  have hrho : (sr2lakLay L n η N es).off (·.rho) (sr2lakLay L n η N es).nB =
      (sr2lakLay L n η N es).tot (·.rho) := rfl
  unfold sr2lagND sr2lagOffOF sr2lagOffFF sr2lagOffT sr2lagOffP
  rw [hFFW, hOF, hrho]
  simp only [Sr2lakLay.labS, Sr2lakLay.dIn, Sr2lakLay.mF, Sr2lakLay.AP, Sr2lakLay.SP,
    Sr2lakLay.RL, Sr2lakLay.TP, Sr2lakLay.RT, sr2lakrp_tot, sr2lakrp_dX, sr2lakrp_dZ]
  rfl

end ND

/-! ## 4. The radix -/

/-- The slot maximum of type `j`. -/
noncomputable def sr2lakrpMx (L : Sr2LaySpec) (n : ℕ) (j : Fin L.nb) : ℕ :=
  max (sr2lakTy L n j).nF (sr2lakTy L n j).nO

/-- **The closed form of `nmax`**: the largest slot count over the types that occur. -/
noncomputable def sr2lakrpNmax (L : Sr2LaySpec) (n : ℕ) (ns : Fin L.nb → ℕ) : ℕ :=
  univ.sup fun j => if 0 < ns j then sr2lakrpMx L n j else 0

theorem sr2lakrp_foldr_max_le (l : List ℕ) (c : ℕ) : l.foldr max 0 ≤ c ↔ ∀ x ∈ l, x ≤ c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

section Rad

variable (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lakrp_ty_of {β : ℕ} (hβ : β < (sr2lakBlks L n η N es).length) {j : Fin L.nb}
    (e : (sr2lakBlks L n η N es)[β] = j.val) : (sr2lakLay L n η N es).ty β = sr2lakTy L n j := by
  show sr2lakTys L n ((sr2lakBlks L n η N es).getD β 0) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hβ, Option.getD_some, e]
  unfold sr2lakTys
  simp only [j.isLt, ↓reduceDIte]

theorem sr2lakrp_nmax_le (c : ℕ) :
    (sr2lakLay L n η N es).nmax ≤ c ↔
      ∀ j : Fin L.nb, 0 < sr2lakNs L n η N es j → sr2lakrpMx L n j ≤ c := by
  unfold Sr2lakLay.nmax
  rw [sr2lakrp_foldr_max_le]
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp]
  constructor
  · intro h j hj
    have hmem : j.val ∈ sr2lakBlks L n η N es := (sr2lakrp_mem_blks L n η N es).2 ⟨j, hj, rfl⟩
    obtain ⟨β, hβ, e⟩ := List.getElem_of_mem hmem
    have := h _ β hβ rfl
    rw [sr2lakrp_ty_of L n η N es hβ e] at this
    exact this
  · intro h x β hβ hx
    subst hx
    have hβ' : β < (sr2lakBlks L n η N es).length := hβ
    obtain ⟨j, hj, e⟩ := (sr2lakrp_mem_blks L n η N es).1 (List.getElem_mem hβ')
    rw [sr2lakrp_ty_of L n η N es hβ' e]
    exact h j hj

theorem sr2lakrp_nmax :
    (sr2lakLay L n η N es).nmax = sr2lakrpNmax L n (sr2lakNs L n η N es) := by
  apply le_antisymm
  · rw [sr2lakrp_nmax_le]
    intro j hj
    have := Finset.le_sup (f := fun j => if 0 < sr2lakNs L n η N es j then sr2lakrpMx L n j else 0)
      (Finset.mem_univ j)
    simp only [hj, ite_true] at this
    exact this
  · unfold sr2lakrpNmax
    refine Finset.sup_le fun j _ => ?_
    split_ifs with hj
    · exact ((sr2lakrp_nmax_le L n η N es _).1 le_rfl) j hj
    · exact Nat.zero_le _

/-- **The radix in closed form.** -/
theorem sr2lakrp_rad :
    sr2lagRad (sr2lakLay L n η N es) =
      272 * (sr2lakrpNmax L n (sr2lakNs L n η N es)).factorial := by
  unfold sr2lagRad; rw [sr2lakrp_nmax]

end Rad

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
# W16(a) affine kind RAM: the param machine (`ModSr2LayAffineKindRamPm`)

Prefix `sr2lakrm`. The block machine (ModSr2LayKindRamLibIns) of the affine param procedure, run
after the head and the zero phase of the generic param procedure `sr2lnkrqBody`
(ModSr2LayNestedKindRamPq). `17^SP` has no instruction; the post-phase
(ModSr2LayAffineKindRamPost) writes `nd = A + B · 17^SP` into cell `0`.

**Layout** (`M = 7 + nb`, `np = M + 32 + nb`):

    0 nd (post-phase)   1 rad   2 si   3 unused
    4 + j        ns_j (linear form, j < nb)
    4 + nb + i   uncapped tile index i (linear form, i < 3)
    M            scratch
    M + 1 + q    T_q = Σ_j ns_j W_q(j), q < 12:
                 0 nF, 1 rho, 2 ap, 3 sp, 4 rl, 5 tp, 6 rt, 7 1+nF, 8 2^(ap+tp)(1+nO),
                 9 dX_j, 10 dZ_j, 11 one
    M + 13       Σ ns + 1
    M + 14       dIn = DX + DZ + AP + SP + RL + TP + RT
    M + 15..17   nF·DX, RHO·dIn, SP·DX
    M + 18       A = nF·DX + RHO·dIn + SP·DX + OW
    M + 19..21   2^AP, 2^RL, their product
    M + 22       B = 2^AP 2^RL · Σ(1+nF)
    M + 23       key = Σ_j [ns_j > 0] 2^j
    M + 24..26   capped tile indices
    M + 32 + j   [ns_j > 0] (j < nb)

`rad = radTab[key]` (a program constant table indexed by the occupied-type mask),
`si = ((i₀ (cap+1)) + i₁)(cap+1) + i₂`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. The machine -/

/-- Machine base. -/
def sr2lakrmM (nb : ℕ) : ℕ := 7 + nb

/-- Words of the param block. -/
def sr2lakrmNp (nb : ℕ) : ℕ := sr2lakrmM nb + 32 + nb

/-- The twelve dot loops `T_q`. -/
def sr2lakrmDots (nb : ℕ) (W : ℕ → ℕ → ℕ) : ℕ → List Sr2lkriIns
  | 0 => []
  | Q + 1 => sr2lakrmDots nb W Q ++ sr2lnkrmDot (sr2lakrmM nb + 1 + Q) (sr2lakrmM nb) 4 (W Q) nb

/-- The straight-line middle: `Σ ns + 1`, `dIn`, `A`, `B`. -/
def sr2lakrmMid (M : ℕ) : List Sr2lkriIns :=
  [.addc (M + 13) (M + 12) 1,
    .add (M + 14) (M + 10) (M + 11), .add (M + 14) (M + 14) (M + 3),
    .add (M + 14) (M + 14) (M + 4), .add (M + 14) (M + 14) (M + 5),
    .add (M + 14) (M + 14) (M + 6), .add (M + 14) (M + 14) (M + 7),
    .mul (M + 15) (M + 1) (M + 10), .mul (M + 16) (M + 2) (M + 14), .mul (M + 17) (M + 4) (M + 10),
    .add (M + 18) (M + 15) (M + 16), .add (M + 18) (M + 18) (M + 17),
    .add (M + 18) (M + 18) (M + 9),
    .pow2 (M + 19) (M + 3), .pow2 (M + 20) (M + 5), .mul (M + 21) (M + 19) (M + 20),
    .mul (M + 22) (M + 21) (M + 8)]

/-- The tail: radix lookup and tile index. -/
def sr2lakrmTail (nb M : ℕ) (radTab : List ℕ) (cap : ℕ) : List Sr2lkriIns :=
  [.tab 1 (M + 23) radTab,
    .minc (M + 24) (4 + nb) cap, .minc (M + 25) (5 + nb) cap, .minc (M + 26) (6 + nb) cap,
    .mulc 2 (M + 24) (cap + 1), .add 2 2 (M + 25), .mulc 2 2 (cap + 1), .add 2 2 (M + 26)]

/-- **The affine param machine.** -/
def sr2lakrmL (nb : ℕ) (W : ℕ → ℕ → ℕ) (radTab : List ℕ) (cap : ℕ) : List Sr2lkriIns :=
  sr2lakrmDots nb W 12 ++ sr2lakrmMid (sr2lakrmM nb) ++
    sr2lnkrmCd (sr2lakrmM nb + 32) 4 (sr2lakrmM nb + 13) nb ++
    sr2lnkrmDot (sr2lakrmM nb + 23) (sr2lakrmM nb) (sr2lakrmM nb + 32) (fun j => 2 ^ j) nb ++
    sr2lakrmTail nb (sr2lakrmM nb) radTab cap

/-! ## 2. Offsets -/

theorem sr2lakrm_offs_dots {nb : ℕ} {W : ℕ → ℕ → ℕ} :
    ∀ Q ≤ 12, ∀ i ∈ sr2lakrmDots nb W Q, ∀ x ∈ i.offs, x < sr2lakrmNp nb
  | 0, _ => by simp [sr2lakrmDots]
  | Q + 1, hQ => by
    intro i hi
    simp only [sr2lakrmDots, List.mem_append] at hi
    rcases hi with hi | hi
    · exact sr2lakrm_offs_dots Q (by omega) i hi
    · exact sr2lnkrm_offs_dot (by unfold sr2lakrmNp; omega) (by unfold sr2lakrmNp; omega)
        (by unfold sr2lakrmNp sr2lakrmM; omega) i hi

theorem sr2lakrm_offs (nb : ℕ) (W : ℕ → ℕ → ℕ) (radTab : List ℕ) (cap : ℕ) :
    ∀ i ∈ sr2lakrmL nb W radTab cap, ∀ x ∈ i.offs, x < sr2lakrmNp nb := by
  intro i hi
  simp only [sr2lakrmL, List.mem_append] at hi
  rcases hi with (((hi | hi) | hi) | hi) | hi
  · exact sr2lakrm_offs_dots 12 le_rfl i hi
  · intro x hx
    simp only [sr2lakrmMid, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;>
      simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      unfold sr2lakrmNp sr2lakrmM at * <;> omega
  · exact sr2lnkrm_offs_cd (by unfold sr2lakrmNp; omega) (by unfold sr2lakrmNp sr2lakrmM; omega)
      (by unfold sr2lakrmNp; omega) i hi
  · exact sr2lnkrm_offs_dot (by unfold sr2lakrmNp; omega) (by unfold sr2lakrmNp; omega)
      (by unfold sr2lakrmNp; omega) i hi
  · intro x hx
    simp only [sr2lakrmTail, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      unfold sr2lakrmNp sr2lakrmM at * <;> omega

/-! ## 3. The run -/

/-- The dot total `T_q` of a block. -/
def sr2lakrmTq (nb : ℕ) (W : ℕ → ℕ → ℕ) (g0 : ℕ → ℤ) (q : ℕ) : ℤ :=
  ∑ j ∈ range nb, g0 (4 + j) * (W q j : ℤ)

theorem sr2lakrm_dots_run (nb : ℕ) (W : ℕ → ℕ → ℕ) (g0 : ℕ → ℤ) :
    ∀ Q ≤ 12, (∀ q < Q, g0 (sr2lakrmM nb + 1 + q) = 0) →
      (∀ q < Q, sr2lkriRun 0 (sr2lakrmDots nb W Q) g0 (sr2lakrmM nb + 1 + q) =
        sr2lakrmTq nb W g0 q) ∧
      ∀ x, x ≠ sr2lakrmM nb → (∀ q < Q, x ≠ sr2lakrmM nb + 1 + q) →
        sr2lkriRun 0 (sr2lakrmDots nb W Q) g0 x = g0 x
  | 0, _, _ => ⟨fun q hq => absurd hq (by omega), fun x _ _ => rfl⟩
  | Q + 1, hQ, hz => by
    obtain ⟨ih1, ih2⟩ := sr2lakrm_dots_run nb W g0 Q (by omega) fun q hq => hz q (by omega)
    simp only [sr2lakrmDots, sr2lkriRun_append]
    have hA : ∀ j < nb, sr2lkriRun 0 (sr2lakrmDots nb W Q) g0 (4 + j) = g0 (4 + j) :=
      fun j hj => ih2 _ (by unfold sr2lakrmM; omega) fun q hq => by unfold sr2lakrmM; omega
    refine ⟨fun q hq => ?_, fun x h1 h2 => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
      · rw [sr2lnkrm_dot_keep (by omega) (by omega), ih1 q hq]
      · rw [sr2lnkrm_dot_run _ (by omega) nb (fun j hj => by unfold sr2lakrmM; omega),
          ih2 _ (by omega) (fun q hq => by omega), hz q (by omega), zero_add]
        unfold sr2lakrmTq
        exact sum_congr rfl fun j hj => by rw [hA j (mem_range.1 hj)]
    · rw [sr2lnkrm_dot_keep (h2 Q (by omega)) h1, ih2 x h1 fun q hq => h2 q (by omega)]

/-- The occupied flag of a count. -/
def sr2lakrmB (a T : ℤ) : ℤ := sr2lnkrmCv a T

/-- **The cells after the machine** (from a zeroed block `g0`). -/
structure Sr2lakrmOut (nb : ℕ) (W : ℕ → ℕ → ℕ) (radTab : List ℕ) (cap : ℕ) (g0 g : ℕ → ℤ) :
    Prop where
  rad : g 1 = ((radTab.getD (∑ j ∈ range nb, sr2lakrmB (g0 (4 + j))
    (sr2lakrmTq nb W g0 11 + 1) * (2 ^ j : ℕ)).toNat 0 : ℕ) : ℤ)
  si : g 2 = (sr2lnkrvIx cap (g0 (4 + nb)) * (cap + 1) + sr2lnkrvIx cap (g0 (5 + nb))) *
    (cap + 1) + sr2lnkrvIx cap (g0 (6 + nb))
  sp : g (sr2lakrmM nb + 4) = sr2lakrmTq nb W g0 3
  A : g (sr2lakrmM nb + 18) = sr2lakrmTq nb W g0 0 * sr2lakrmTq nb W g0 9 +
    sr2lakrmTq nb W g0 1 * (sr2lakrmTq nb W g0 9 + sr2lakrmTq nb W g0 10 + sr2lakrmTq nb W g0 2 +
      sr2lakrmTq nb W g0 3 + sr2lakrmTq nb W g0 4 + sr2lakrmTq nb W g0 5 + sr2lakrmTq nb W g0 6) +
    sr2lakrmTq nb W g0 3 * sr2lakrmTq nb W g0 9 + sr2lakrmTq nb W g0 8
  B : g (sr2lakrmM nb + 22) = ((2 ^ (sr2lakrmTq nb W g0 2).toNat : ℕ) : ℤ) *
    ((2 ^ (sr2lakrmTq nb W g0 4).toNat : ℕ) : ℤ) * sr2lakrmTq nb W g0 7

/-- Zeroed machine cells. -/
def Sr2lakrmZ (nb : ℕ) (g0 : ℕ → ℤ) : Prop := ∀ r < 32 + nb, g0 (sr2lakrmM nb + r) = 0

/-- Read a straight-line run. -/
macro "sr2lakrm_ev" : tactic => `(tactic| (
  simp only [sr2lkriRun]
  repeat (first
    | (rw [sr2lnkrv_step_eq (by rfl)]; simp only [Sr2lkriIns.val])
    | (rw [sr2lnkrv_step_ne (by simp only [Sr2lkriIns.o]; omega)]))))

set_option maxHeartbeats 4000000 in
/-- **The values of the affine param machine.** -/
theorem sr2lakrm_out (nb : ℕ) (W : ℕ → ℕ → ℕ) (radTab : List ℕ) (cap : ℕ) (g0 : ℕ → ℤ)
    (hz : Sr2lakrmZ nb g0) :
    Sr2lakrmOut nb W radTab cap g0 (sr2lkriRun 0 (sr2lakrmL nb W radTab cap) g0) := by
  set M := sr2lakrmM nb with hM
  have hM' : M = 7 + nb := rfl
  obtain ⟨d1, d2⟩ := sr2lakrm_dots_run nb W g0 12 le_rfl fun q hq => by
    rw [add_assoc]; exact hz _ (by omega)
  unfold sr2lakrmL
  simp only [sr2lkriRun_append]
  generalize e1 : sr2lkriRun 0 (sr2lakrmDots nb W 12) g0 = g1 at d1 d2
  -- facts on g1
  have g1T : ∀ q < 12, g1 (M + 1 + q) = sr2lakrmTq nb W g0 q := d1
  have g1lo : ∀ x < M, g1 x = g0 x := fun x hx => d2 x (by omega) fun q _ => by omega
  have g1hi : ∀ x, M + 13 ≤ x → g1 x = g0 x := fun x hx => d2 x (by omega) fun q _ => by omega
  -- the middle
  generalize e2 : sr2lkriRun 0 (sr2lakrmMid M) g1 = g2
  have g2T : ∀ q < 12, g2 (M + 1 + q) = sr2lakrmTq nb W g0 q := by
    intro q hq; rw [← e2]; unfold sr2lakrmMid; sr2lakrm_ev; exact g1T q hq
  have g2lo : ∀ x < M, g2 x = g0 x := by
    intro x hx; rw [← e2]; unfold sr2lakrmMid; sr2lakrm_ev; exact g1lo x hx
  have g2hi : ∀ x, M + 23 ≤ x → g2 x = g0 x := by
    intro x hx; rw [← e2]; unfold sr2lakrmMid; sr2lakrm_ev; exact g1hi x (by omega)
  have g213 : g2 (M + 13) = sr2lakrmTq nb W g0 11 + 1 := by
    rw [← e2]; unfold sr2lakrmMid; sr2lakrm_ev
    rw [show M + 12 = M + 1 + 11 by omega, g1T 11 (by norm_num)]; norm_num
  have g2A : g2 (M + 18) = sr2lakrmTq nb W g0 0 * sr2lakrmTq nb W g0 9 +
      sr2lakrmTq nb W g0 1 * (sr2lakrmTq nb W g0 9 + sr2lakrmTq nb W g0 10 +
        sr2lakrmTq nb W g0 2 + sr2lakrmTq nb W g0 3 + sr2lakrmTq nb W g0 4 +
        sr2lakrmTq nb W g0 5 + sr2lakrmTq nb W g0 6) +
      sr2lakrmTq nb W g0 3 * sr2lakrmTq nb W g0 9 + sr2lakrmTq nb W g0 8 := by
    rw [← e2]; unfold sr2lakrmMid; sr2lakrm_ev
    have t : ∀ q < 12, ∀ y, y = M + 1 + q → g1 y = sr2lakrmTq nb W g0 q :=
      fun q hq y hy => hy ▸ g1T q hq
    rw [t 0 (by norm_num) (M + 1) (by omega), t 9 (by norm_num) (M + 10) (by omega),
      t 1 (by norm_num) (M + 2) (by omega), t 10 (by norm_num) (M + 11) (by omega),
      t 2 (by norm_num) (M + 3) (by omega), t 3 (by norm_num) (M + 4) (by omega),
      t 4 (by norm_num) (M + 5) (by omega), t 5 (by norm_num) (M + 6) (by omega),
      t 6 (by norm_num) (M + 7) (by omega), t 8 (by norm_num) (M + 9) (by omega)]
  have g2B : g2 (M + 22) = ((2 ^ (sr2lakrmTq nb W g0 2).toNat : ℕ) : ℤ) *
      ((2 ^ (sr2lakrmTq nb W g0 4).toNat : ℕ) : ℤ) * sr2lakrmTq nb W g0 7 := by
    rw [← e2]; unfold sr2lakrmMid; sr2lakrm_ev
    rw [show M + 3 = M + 1 + 2 by omega, show M + 5 = M + 1 + 4 by omega,
      show M + 8 = M + 1 + 7 by omega, g1T 2 (by norm_num), g1T 4 (by norm_num),
      g1T 7 (by norm_num)]
  -- the flags
  obtain ⟨c1, c2⟩ := sr2lnkrm_cd_run (O := M + 32) (A := 4) (b := M + 13) (fun j => by omega)
    nb (by omega) g2
  generalize e3 : sr2lkriRun 0 (sr2lnkrmCd (M + 32) 4 (M + 13) nb) g2 = g3 at c1 c2
  have g3B : ∀ j < nb, g3 (M + 32 + j) = sr2lakrmB (g0 (4 + j)) (sr2lakrmTq nb W g0 11 + 1) := by
    intro j hj
    rw [c1 j hj, g2lo _ (by omega), g213]; rfl
  have g3k : ∀ x, x < M + 32 → g3 x = g2 x := fun x hx => c2 x fun j _ => by omega
  -- the key
  have k1 := sr2lnkrm_dot_run (acc := M + 23) (tmp := M) (A := M + 32) (fun j => 2 ^ j)
    (by omega) nb (fun j _ => ⟨by omega, by omega⟩) g3
  have k2 : ∀ x, x ≠ M + 23 → x ≠ M → sr2lkriRun 0 (sr2lnkrmDot (M + 23) M (M + 32)
      (fun j => 2 ^ j) nb) g3 x = g3 x := fun x h1 h2 => sr2lnkrm_dot_keep h1 h2 g3
  generalize e4 : sr2lkriRun 0 (sr2lnkrmDot (M + 23) M (M + 32) (fun j => 2 ^ j) nb) g3 = g4
    at k1 k2
  have g4key : g4 (M + 23) = ∑ j ∈ range nb, sr2lakrmB (g0 (4 + j))
      (sr2lakrmTq nb W g0 11 + 1) * (2 ^ j : ℕ) := by
    rw [k1, g3k _ (by omega), g2hi _ le_rfl, show M + 23 = sr2lakrmM nb + 23 from rfl,
      hz 23 (by omega), zero_add]
    exact sum_congr rfl fun j hj => by rw [g3B j (mem_range.1 hj)]
  have g4lo : ∀ x < M, g4 x = g0 x := fun x hx => by
    rw [k2 x (by omega) (by omega), g3k x (by omega), g2lo x hx]
  have g4sp : g4 (M + 4) = sr2lakrmTq nb W g0 3 := by
    rw [k2 _ (by omega) (by omega), g3k _ (by omega), show M + 4 = M + 1 + 3 by omega,
      g2T 3 (by norm_num)]
  have g4A := (k2 (M + 18) (by omega) (by omega)).trans ((g3k _ (by omega)).trans g2A)
  have g4B := (k2 (M + 22) (by omega) (by omega)).trans ((g3k _ (by omega)).trans g2B)
  -- the tail
  unfold sr2lakrmTail
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · sr2lakrm_ev; rw [g4key]
  · sr2lakrm_ev
    rw [g4lo _ (by omega), g4lo _ (by omega), g4lo _ (by omega)]
    simp only [sr2lnkrvIx]
    push_cast; ring
  · sr2lakrm_ev; exact g4sp
  · sr2lakrm_ev; exact g4A
  · sr2lakrm_ev; exact g4B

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
# W16(a) affine kind RAM: forms, weights and values of the param machine (`ModSr2LayAffineKindRamPb`)

Prefix `sr2lakrb`. Instantiates the machine `sr2lakrmL` (ModSr2LayAffineKindRamPm) for the
affine recipe: linear forms `sr2lakrbSs` (`ns_j` at `4 + j`, the nested tile forms
`sr2lakrbSsS` at `4 + nb + i`), weights `sr2lakrbW`, the radix table `sr2lakrbRadTab`, and
proves **`sr2lakrb_vals`**: on the canonical block `G0 = sr2lnkrqG0 L ss N es` the run has
`rad` at cell `1`, `si` at cell `2`, and `A + B · 17^SP = nd` from cells `M+18, M+22, M+4`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Def

variable (L : Sr2LaySpec) (n : ℕ) (η : ℚ)

/-- The `ns_j` forms. -/
noncomputable def sr2lakrbSsN : List Sr2lvkdrLS :=
  List.ofFn fun j : Fin L.nb => sr2lakrpNsLS L n η j (4 + j)

/-- The uncapped tile-index forms (as the nested kind's `sr2lnkrbSsS`). -/
def sr2lakrbSsS : List Sr2lvkdrLS :=
  List.ofFn fun i : Fin 3 => { sr2lvkdpbSiS (sr2lnkrsF L i) η η i with o := 4 + L.nb + i }

/-- All linear forms of the affine param block. -/
noncomputable def sr2lakrbSs : List Sr2lvkdrLS := sr2lakrbSsN L n η ++ sr2lakrbSsS L η

/-- The dot weights `W_q(j)`. -/
noncomputable def sr2lakrbW (q j : ℕ) : ℕ :=
  match q with
  | 0 => (sr2lakTys L n j).nF
  | 1 => (sr2lakTys L n j).rho
  | 2 => (sr2lakTys L n j).ap
  | 3 => (sr2lakTys L n j).sp
  | 4 => (sr2lakTys L n j).rl
  | 5 => (sr2lakTys L n j).tp
  | 6 => (sr2lakTys L n j).rt
  | 7 => 1 + (sr2lakTys L n j).nF
  | 8 => 2 ^ ((sr2lakTys L n j).ap + (sr2lakTys L n j).tp) * (1 + (sr2lakTys L n j).nO)
  | 9 => sr2lakDXk L n j
  | 10 => sr2lakDZk L n j
  | _ => 1

/-- The largest slot count over a mask of occupied types. -/
noncomputable def sr2lakrbNmaxM (m : ℕ) : ℕ :=
  univ.sup fun j : Fin L.nb => if m / 2 ^ (j : ℕ) % 2 = 1 then sr2lakrpMx L n j else 0

/-- **The radix table** (a program constant): `272 · (nmax of the mask)!`. -/
noncomputable def sr2lakrbRadTab : List ℕ :=
  List.ofFn fun m : Fin (2 ^ L.nb) => 272 * (sr2lakrbNmaxM L n m).factorial

/-- **The affine param machine.** -/
noncomputable def sr2lakrbL : List Sr2lkriIns :=
  sr2lakrmL L.nb (sr2lakrbW L n) (sr2lakrbRadTab L n) (sr2lnkhCap η)

end Def

theorem sr2lakrb_mem_N {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {s : Sr2lvkdrLS}
    (hs : s ∈ sr2lakrbSsN L n η) : ∃ j : Fin L.nb, s = sr2lakrpNsLS L n η j (4 + j) := by
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hs
  exact ⟨j, rfl⟩

theorem sr2lakrb_mem_S {L : Sr2LaySpec} {η : ℚ} {s : Sr2lvkdrLS} (hs : s ∈ sr2lakrbSsS L η) :
    ∃ i : Fin 3, s = { sr2lvkdpbSiS (sr2lnkrsF L i) η η i with o := 4 + L.nb + i } := by
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hs
  exact ⟨i, rfl⟩

theorem sr2lakrb_tab (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) :
    Sr2lnkrpTab L N es (sr2lvkdqLf0 L N es) := fun r => sr2lvkdq_lf0 L N es r

theorem sr2lakrb_sum_fin {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ j ∈ range n, f j = ∑ j : Fin n, f j := (Fin.sum_univ_eq_sum_range f n).symm

/-- **The shape of the affine forms.** -/
theorem sr2lakrb_shape {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) {η : ℚ} (hη : 0 ≤ η) :
    Sr2lnkrqShape L.nb (sr2lakrmNp L.nb) (sr2lakrbSs L n η) := by
  have hNo : (sr2lakrbSsN L n η).map (·.o) = List.ofFn fun j : Fin L.nb => 4 + (j : ℕ) := by
    simp [sr2lakrbSsN, sr2lakrpNsLS, List.map_ofFn, Function.comp_def]
  have hSo : (sr2lakrbSsS L η).map (·.o) = List.ofFn fun i : Fin 3 => 4 + L.nb + (i : ℕ) := by
    simp [sr2lakrbSsS]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold sr2lakrbSs
    rw [List.map_append, List.nodup_append, hNo, hSo]
    refine ⟨List.nodup_ofFn_ofInjective (fun a b h => Fin.ext (by simpa using h)),
      List.nodup_ofFn_ofInjective (fun a b h => Fin.ext (by simpa using h)), ?_⟩
    intro a ha b hb hab
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 ha
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hb
    have := j.isLt
    dsimp only at hab
    omega
  · intro s hs
    unfold sr2lakrmNp sr2lakrmM
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨j, rfl⟩ := sr2lakrb_mem_N hs
      have := j.isLt
      simp only [sr2lakrpNsLS]
      omega
    · obtain ⟨i, rfl⟩ := sr2lakrb_mem_S hs
      have := i.isLt
      simp only
      omega
  · intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨j, rfl⟩ := sr2lakrb_mem_N hs
      simp [sr2lakrpNsLS]
    · obtain ⟨i, rfl⟩ := sr2lakrb_mem_S hs
      simp [sr2lvkdpbSiS]
  · intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨j, rfl⟩ := sr2lakrb_mem_N hs
      exact sr2lakrp_sc_nonneg hk hL n hη
    · obtain ⟨i, rfl⟩ := sr2lakrb_mem_S hs
      simp [sr2lvkdpbSiS]
  · intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨j, rfl⟩ := sr2lakrb_mem_N hs
      exact sr2lakrp_sc_nonneg hk hL n hη
    · obtain ⟨i, rfl⟩ := sr2lakrb_mem_S hs
      simp [sr2lvkdpbSiS]

/-- **The linear-form cells of `G0`.** -/
theorem sr2lakrb_g0 {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) {η : ℚ} (hη : 0 ≤ η) (N : ℕ) (es : List ℕ) :
    Sr2lakrmZ L.nb (sr2lnkrqG0 L (sr2lakrbSs L n η) N es) ∧
      (∀ j : Fin L.nb, sr2lnkrqG0 L (sr2lakrbSs L n η) N es (4 + j) =
        (sr2lakNs L n η N es j : ℤ)) ∧
      ∀ i : Fin 3, sr2lnkrqG0 L (sr2lakrbSs L n η) N es (4 + L.nb + i) =
        ((sr2lvkdpbSiS (sr2lnkrsF L i) η η i).val (sr2lvkdqLf0 L N es) (Nat.log2 N) : ℤ) := by
  have hs := sr2lakrb_shape hk hL n hη
  refine ⟨?_, fun j => ?_, fun i => ?_⟩
  · intro r hr
    unfold sr2lnkrqG0
    refine sr2lvkdrLinMem_not_mem 0 _ _ _ _ _ fun s hs' => ?_
    unfold sr2lakrmM
    rcases List.mem_append.1 hs' with hs' | hs'
    · obtain ⟨j, rfl⟩ := sr2lakrb_mem_N hs'
      have := j.isLt
      simp only [sr2lakrpNsLS]
      omega
    · obtain ⟨i, rfl⟩ := sr2lakrb_mem_S hs'
      have := i.isLt
      simp only
      omega
  · have hm : sr2lakrpNsLS L n η j (4 + j) ∈ sr2lakrbSs L n η :=
      List.mem_append_left _ ((List.mem_ofFn' _ _).2 ⟨j, rfl⟩)
    have := sr2lvkdrLinMem_mem 0 (sr2lvkdqLf0 L N es) (Nat.log2 N) _ (fun _ => 0) hs.nodup _ hm
    have e : (sr2lakrpNsLS L n η j (4 + j)).o = 4 + j := rfl
    rw [e, Nat.zero_add] at this
    unfold sr2lnkrqG0
    rw [this]
    exact_mod_cast sr2lakrp_ns_val hk hL n hη (sr2lakrb_tab L N es) j (4 + j)
  · have hm : { sr2lvkdpbSiS (sr2lnkrsF L i) η η i with o := 4 + L.nb + i } ∈
        sr2lakrbSs L n η :=
      List.mem_append_right _ ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩)
    have := sr2lvkdrLinMem_mem 0 (sr2lvkdqLf0 L N es) (Nat.log2 N) _ (fun _ => 0) hs.nodup _ hm
    simp only [Nat.zero_add] at this
    unfold sr2lnkrqG0
    rw [this]
    rfl

/-! ## Bits of the occupied-type mask -/

theorem sr2lakrb_bits (b : ℕ → ℕ) (hb : ∀ j, b j ≤ 1) : ∀ J : ℕ,
    (∑ j ∈ range J, b j * 2 ^ j) < 2 ^ J ∧
      ∀ i < J, (∑ j ∈ range J, b j * 2 ^ j) / 2 ^ i % 2 = b i
  | 0 => ⟨by simp, fun i hi => absurd hi (by omega)⟩
  | J + 1 => by
    obtain ⟨ih1, ih2⟩ := sr2lakrb_bits b hb J
    rw [sum_range_succ]
    have hJ := hb J
    refine ⟨?_, fun i hi => ?_⟩
    · rw [pow_succ]
      have : b J * 2 ^ J ≤ 2 ^ J := by nlinarith [Nat.one_le_two_pow (n := J)]
      omega
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · have e : 2 ^ J = 2 ^ i * 2 ^ (J - i) := by
          rw [← pow_add]; congr 1; omega
        rw [e, show b J * (2 ^ i * 2 ^ (J - i)) = (b J * 2 ^ (J - i)) * 2 ^ i by ring,
          Nat.add_mul_div_right _ _ (by positivity)]
        have e2 : 2 ^ (J - i) = 2 * 2 ^ (J - i - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [e2, show b J * (2 * 2 ^ (J - i - 1)) = 2 * (b J * 2 ^ (J - i - 1)) by ring,
          Nat.add_mul_mod_self_left, ih2 i hi]
      · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt ih1, zero_add]
        omega

/-! ## The values -/

/-- The occupied flag. -/
theorem sr2lakrb_flag (a T : ℕ) (h : a < T) :
    sr2lakrmB (a : ℤ) (T : ℤ) = ((if 0 < a then 1 else 0 : ℕ) : ℤ) := by
  unfold sr2lakrmB sr2lnkrmCv
  simp only [Int.toNat_natCast]
  split_ifs with ha
  · have : (a + T - 1) / T = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [this]
  · rw [Nat.div_eq_of_lt (by omega)]

theorem sr2lakrb_tys (L : Sr2LaySpec) (n : ℕ) (j : Fin L.nb) :
    sr2lakTys L n j = sr2lakTy L n j := by
  unfold sr2lakTys; simp only [j.isLt, ↓reduceDIte]

/-- The dot totals on `G0`. -/
theorem sr2lakrb_tq {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) {η : ℚ} (hη : 0 ≤ η) (N : ℕ) (es : List ℕ) (q : ℕ) :
    sr2lakrmTq L.nb (sr2lakrbW L n) (sr2lnkrqG0 L (sr2lakrbSs L n η) N es) q =
      ((∑ j : Fin L.nb, sr2lakNs L n η N es j * sr2lakrbW L n q j : ℕ) : ℤ) := by
  obtain ⟨-, hN, -⟩ := sr2lakrb_g0 hk hL n hη N es
  unfold sr2lakrmTq
  rw [sr2lakrb_sum_fin L.nb (fun j => sr2lnkrqG0 L (sr2lakrbSs L n η) N es (4 + j) *
    (sr2lakrbW L n q j : ℤ))]
  push_cast
  exact sum_congr rfl fun j _ => by rw [hN j]

/-- A per-type weight total. -/
theorem sr2lakrb_T (L : Sr2LaySpec) (n : ℕ) (ns : Fin L.nb → ℕ) (f : Sr2lakTy → ℕ) (q : ℕ)
    (hq : ∀ j : Fin L.nb, sr2lakrbW L n q j = f (sr2lakTys L n j)) :
    ∑ j : Fin L.nb, ns j * sr2lakrbW L n q j = sr2lakrpT L n ns f := by
  unfold sr2lakrpT
  exact sum_congr rfl fun j _ => by rw [hq j, sr2lakrb_tys]

/-- The occupied mask and the radix table. -/
theorem sr2lakrb_rad_tab (L : Sr2LaySpec) (n : ℕ) (ns : Fin L.nb → ℕ) :
    (sr2lakrbRadTab L n).getD (∑ j ∈ range L.nb,
      (if h : j < L.nb then (if 0 < ns ⟨j, h⟩ then 1 else 0) else 0) * 2 ^ j) 0 =
      272 * (sr2lakrpNmax L n ns).factorial := by
  set b : ℕ → ℕ := fun j => if h : j < L.nb then (if 0 < ns ⟨j, h⟩ then 1 else 0) else 0 with hb
  have hb1 : ∀ j, b j ≤ 1 := fun j => by simp only [hb]; split_ifs <;> omega
  obtain ⟨hlt, hbit⟩ := sr2lakrb_bits b hb1 L.nb
  have hM : sr2lakrbNmaxM L n (∑ j ∈ range L.nb, b j * 2 ^ j) = sr2lakrpNmax L n ns := by
    unfold sr2lakrbNmaxM sr2lakrpNmax
    congr 1
    funext j
    rw [hbit j j.isLt]
    by_cases h : 0 < ns j <;> simp [hb, h]
  unfold sr2lakrbRadTab
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hlt), List.getElem_ofFn]
  rw [← hM]

set_option maxHeartbeats 2000000 in
/-- **The values of the affine param machine** on the canonical block. -/
theorem sr2lakrb_vals {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) {η : ℚ} (hη : 0 < η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    sr2lkriRun 0 (sr2lakrbL L n η) (sr2lnkrqG0 L (sr2lakrbSs L n η) N es) 1 =
        (sr2lagRad (sr2lakLay L n η N es) : ℤ) ∧
      sr2lkriRun 0 (sr2lakrbL L n η) (sr2lnkrqG0 L (sr2lakrbSs L n η) N es) 2 =
        (sr2lakSi S η N es : ℤ) ∧
      sr2lkriRun 0 (sr2lakrbL L n η) (sr2lnkrqG0 L (sr2lakrbSs L n η) N es)
          (sr2lakrmM L.nb + 4) = (sr2lakrpT L n (sr2lakNs L n η N es) (·.sp) : ℤ) ∧
      sr2lkriRun 0 (sr2lakrbL L n η) (sr2lnkrqG0 L (sr2lakrbSs L n η) N es)
          (sr2lakrmM L.nb + 18) +
        sr2lkriRun 0 (sr2lakrbL L n η) (sr2lnkrqG0 L (sr2lakrbSs L n η) N es)
          (sr2lakrmM L.nb + 22) * 17 ^ sr2lakrpT L n (sr2lakNs L n η N es) (·.sp) =
        (sr2lagND (sr2lakLay L n η N es) : ℤ) := by
  obtain ⟨hz, hN, hS⟩ := sr2lakrb_g0 hk hL n hη.le N es
  set G0 := sr2lnkrqG0 L (sr2lakrbSs L n η) N es with hG0
  set ns := sr2lakNs L n η N es with hns
  have O := sr2lakrm_out L.nb (sr2lakrbW L n) (sr2lakrbRadTab L n) (sr2lnkhCap η) G0 hz
  have hq := sr2lakrb_tq hk hL n hη.le N es
  rw [← hG0] at hq
  unfold sr2lakrbL
  have tT : ∀ (q : ℕ) (f : Sr2lakTy → ℕ), (∀ j : Fin L.nb, sr2lakrbW L n q j = f (sr2lakTys L n j)) →
      sr2lakrmTq L.nb (sr2lakrbW L n) G0 q = (sr2lakrpT L n ns f : ℤ) := by
    intro q f hf; rw [hq, sr2lakrb_T L n ns f q hf]
  have tK : ∀ (q : ℕ) (g : ℕ → ℕ), (∀ j : Fin L.nb, sr2lakrbW L n q j = g j) →
      sr2lakrmTq L.nb (sr2lakrbW L n) G0 q = (sr2lakrpK L ns g : ℤ) := by
    intro q g hf; rw [hq]; unfold sr2lakrpK; congr 1; exact sum_congr rfl fun j _ => by rw [hf j]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [O.rad, sr2lakrp_rad]
    have hT11 : sr2lakrmTq L.nb (sr2lakrbW L n) G0 11 + 1 = (((∑ j, ns j) + 1 : ℕ) : ℤ) := by
      rw [hq]; simp only [sr2lakrbW, mul_one]; push_cast; rfl
    have hkey : (∑ j ∈ range L.nb, sr2lakrmB (G0 (4 + j))
        (sr2lakrmTq L.nb (sr2lakrbW L n) G0 11 + 1) * ((2 ^ j : ℕ) : ℤ)) =
        ((∑ j ∈ range L.nb, (if h : j < L.nb then (if 0 < ns ⟨j, h⟩ then 1 else 0) else 0) *
          2 ^ j : ℕ) : ℤ) := by
      push_cast
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.1 hj
      have e := hN ⟨j, hj'⟩
      simp only at e
      have hle : ns ⟨j, hj'⟩ ≤ ∑ i, ns i :=
        Finset.single_le_sum (f := ns) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      rw [e, hT11, sr2lakrb_flag _ _ (by omega)]
      simp only [hj', ↓reduceDIte]
    rw [hkey, Int.toNat_natCast, sr2lakrb_rad_tab]
  · rw [O.si]
    unfold sr2lakSi
    rw [sr2lnkrs_si_eq hL hη (sr2lakrb_tab L N es) hdom (Nat.log2 N) 0 0 0]
    have e0 := hS ⟨0, by norm_num⟩
    have e1 := hS ⟨1, by norm_num⟩
    have e2 := hS ⟨2, by norm_num⟩
    simp only [Nat.add_zero] at e0 e1 e2
    rw [show 5 + L.nb = 4 + L.nb + 1 by omega, show 6 + L.nb = 4 + L.nb + 2 by omega, e0, e1, e2]
    unfold sr2lnkhEnc sr2lnkrsIx sr2lnkrvIx
    push_cast
    rfl
  · rw [O.sp]; exact tT 3 (·.sp) fun j => rfl
  · rw [O.A, O.B, sr2lakrp_nd]
    rw [tT 0 (·.nF) (fun j => rfl), tT 1 (·.rho) (fun j => rfl), tT 2 (·.ap) (fun j => rfl),
      tT 3 (·.sp) (fun j => rfl), tT 4 (·.rl) (fun j => rfl), tT 5 (·.tp) (fun j => rfl),
      tT 6 (·.rt) (fun j => rfl), tT 7 (fun τ => 1 + τ.nF) (fun j => rfl),
      tT 8 (fun τ => 2 ^ (τ.ap + τ.tp) * (1 + τ.nO)) (fun j => rfl),
      tK 9 (sr2lakDXk L n) (fun j => rfl), tK 10 (sr2lakDZk L n) (fun j => rfl)]
    simp only [Int.toNat_natCast]
    unfold sr2lakrpND
    push_cast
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
# W16(a) affine kind RAM: safety of the param machine (`ModSr2LayAffineKindRamPs`)

Prefix `sr2lakrs`. `sr2lakrs_ok`: the run of `sr2lakrmL` (ModSr2LayAffineKindRamPm) from a
zeroed block is safe under a word bound `sr2lakrsW`, once the `ns` cells are in `[0, B]`, the
weights are `≤ wm` and the tile cells are `≥ 0`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option maxHeartbeats 4000000 in
/-- **Safety of the middle.** -/
theorem sr2lakrs_mid_ok (M : ℕ) (g : ℕ → ℤ) (V : ℕ)
    (hg : ∀ q < 12, 0 ≤ g (M + 1 + q) ∧ g (M + 1 + q) ≤ V) (Wd : ℤ)
    (hWd : ((2 ^ V * 2 ^ V * (V + 1) + 9 * (V + 1) ^ 2 : ℕ) : ℤ) ≤ Wd) :
    sr2lkriOkL Wd 0 (sr2lakrmMid M) g := by
  have t : ∀ q < 12, ∀ y, y = M + 1 + q → (0 ≤ g y ∧ g y ≤ V) := fun q hq y hy => hy ▸ hg q hq
  obtain ⟨a0, b0⟩ := t 0 (by norm_num) (M + 1) rfl
  obtain ⟨a1, b1⟩ := t 1 (by norm_num) (M + 2) rfl
  obtain ⟨a2, b2⟩ := t 2 (by norm_num) (M + 3) rfl
  obtain ⟨a3, b3⟩ := t 3 (by norm_num) (M + 4) rfl
  obtain ⟨a4, b4⟩ := t 4 (by norm_num) (M + 5) rfl
  obtain ⟨a5, b5⟩ := t 5 (by norm_num) (M + 6) rfl
  obtain ⟨a6, b6⟩ := t 6 (by norm_num) (M + 7) rfl
  obtain ⟨a7, b7⟩ := t 7 (by norm_num) (M + 8) rfl
  obtain ⟨a8, b8⟩ := t 8 (by norm_num) (M + 9) rfl
  obtain ⟨a9, b9⟩ := t 9 (by norm_num) (M + 10) rfl
  obtain ⟨a10, b10⟩ := t 10 (by norm_num) (M + 11) rfl
  obtain ⟨a11, b11⟩ := t 11 (by norm_num) (M + 12) rfl
  simp only [sr2lakrmMid, sr2lkriOkL, sr2lkriStep, sr2lkriG, Nat.zero_add, Sr2lkriIns.Ok,
    Sr2lkriIns.val, Sr2lkriIns.o, Function.update_apply, add_right_inj,
    Nat.reduceEqDiff, ↓reduceIte, and_true]
  have hV : (V : ℤ) + 1 ≤ ((2 ^ V : ℕ) : ℤ) := by exact_mod_cast Nat.lt_two_pow_self
  have hP : ∀ x : ℤ, 0 ≤ x → x ≤ V → (2 : ℤ) ^ x.toNat ≤ ((2 ^ V : ℕ) : ℤ) := fun x h0 h1 => by
    have : 2 ^ x.toNat ≤ 2 ^ V := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have p2 := hP _ a2 b2
  have p4 := hP _ a4 b4
  have t2 : ((g (M + 3)).toNat : ℤ) = g (M + 3) := Int.toNat_of_nonneg a2
  have t4 : ((g (M + 5)).toNat : ℤ) = g (M + 5) := Int.toNat_of_nonneg a4
  have q2 : (0 : ℤ) ≤ (2 : ℤ) ^ (g (M + 3)).toNat := by positivity
  have q4 : (0 : ℤ) ≤ (2 : ℤ) ^ (g (M + 5)).toNat := by positivity
  push_cast at hWd hV p2 p4 ⊢
  rw [t2, t4]
  generalize (2 : ℤ) ^ (g (M + 3)).toNat = P2 at p2 q2 ⊢
  generalize (2 : ℤ) ^ (g (M + 5)).toNat = P4 at p4 q4 ⊢
  generalize (2 : ℤ) ^ V = E at hWd hV p2 p4
  have hE0 : 0 ≤ E := by linarith
  have hV0 : (0 : ℤ) ≤ V := by positivity
  have m1 : g (M + 1) * g (M + 10) ≤ V * V := mul_le_mul b0 b9 a9 hV0
  have m3 : g (M + 4) * g (M + 10) ≤ V * V := mul_le_mul b3 b9 a9 hV0
  have s14 : 0 ≤ g (M + 10) + g (M + 11) + g (M + 3) + g (M + 4) + g (M + 5) + g (M + 6) +
      g (M + 7) := by linarith
  have m2 : g (M + 2) * (g (M + 10) + g (M + 11) + g (M + 3) + g (M + 4) + g (M + 5) +
      g (M + 6) + g (M + 7)) ≤ V * (7 * V) := mul_le_mul b1 (by linarith) s14 hV0
  have n1 := mul_nonneg a0 a9
  have n2 := mul_nonneg a1 s14
  have n3 := mul_nonneg a3 a9
  have e1 : P2 * P4 ≤ E * E := mul_le_mul p2 p4 q4 hE0
  have e2 : P2 * P4 * g (M + 8) ≤ E * E * V := mul_le_mul e1 b7 a7 (by positivity)
  have e0 := mul_nonneg q2 q4
  have e3 := mul_nonneg e0 a7
  have hVV : (V : ℤ) * V ≤ (V + 1) ^ 2 := by nlinarith
  have hEV : E * E * V ≤ E * E * (V + 1) := by nlinarith
  have hE1 : E ≤ E * E := by nlinarith
  simp only [abs_le]
  and_intros
  all_goals linarith

/-- **Safety of the dot loops.** -/
theorem sr2lakrs_dots_ok (nb : ℕ) (W : ℕ → ℕ → ℕ) (g0 : ℕ → ℤ) (Wd : ℤ)
    (hz : ∀ q < 12, g0 (sr2lakrmM nb + 1 + q) = 0) (hns : ∀ j < nb, 0 ≤ g0 (4 + j))
    (hc : ∀ q < 12, ∀ j < nb, (W q j : ℤ) ≤ Wd) (hs : ∀ q < 12, sr2lakrmTq nb W g0 q ≤ Wd) :
    ∀ Q ≤ 12, sr2lkriOkL Wd 0 (sr2lakrmDots nb W Q) g0
  | 0, _ => by simp [sr2lakrmDots, sr2lkriOkL]
  | Q + 1, hQ => by
    simp only [sr2lakrmDots, sr2lkriOkL_append]
    refine ⟨sr2lakrs_dots_ok nb W g0 Wd hz hns hc hs Q (by omega), ?_⟩
    obtain ⟨-, d2⟩ := sr2lakrm_dots_run nb W g0 Q (by omega) fun q hq => hz q (by omega)
    have hA : ∀ j < nb, sr2lkriRun 0 (sr2lakrmDots nb W Q) g0 (4 + j) = g0 (4 + j) :=
      fun j hj => d2 _ (by unfold sr2lakrmM; omega) fun q hq => by unfold sr2lakrmM; omega
    have hacc : sr2lkriRun 0 (sr2lakrmDots nb W Q) g0 (sr2lakrmM nb + 1 + Q) = 0 := by
      rw [d2 _ (by omega) fun q hq => by omega, hz Q (by omega)]
    refine sr2lnkrm_dot_ok (W Q) (by omega) Wd nb (fun j hj => by unfold sr2lakrmM; omega) _
      (by rw [hacc]) (fun j hj => by rw [hA j hj]; exact hns j hj)
      (fun j hj => hc Q (by omega) j hj) ?_
    rw [hacc, zero_add]
    have := hs Q (by omega)
    unfold sr2lakrmTq at this
    rwa [sum_congr rfl fun j hj => by rw [hA j (mem_range.1 hj)]]

set_option maxHeartbeats 2000000 in
/-- **Safety of the tail.** -/
theorem sr2lakrs_tail_ok (nb : ℕ) (radTab : List ℕ) (cap : ℕ) (g : ℕ → ℤ) (Wd : ℤ)
    (hk : 0 ≤ g (sr2lakrmM nb + 23)) (h0 : 0 ≤ g (4 + nb)) (h1 : 0 ≤ g (5 + nb))
    (h2 : 0 ≤ g (6 + nb)) (hR : ∀ x ∈ radTab, (x : ℤ) ≤ Wd) (hl : (radTab.length : ℤ) ≤ Wd)
    (hc : (((cap + 2) ^ 3 : ℕ) : ℤ) ≤ Wd) :
    sr2lkriOkL Wd 0 (sr2lakrmTail nb (sr2lakrmM nb) radTab cap) g := by
  have hM : sr2lakrmM nb = 7 + nb := rfl
  generalize sr2lakrmM nb = M at hM hk ⊢
  subst hM
  simp (disch := (set_option lincert false in omega)) only [sr2lakrmTail, sr2lkriOkL, sr2lkriStep, sr2lkriG, Nat.zero_add,
    Sr2lkriIns.Ok, Sr2lkriIns.val, Sr2lkriIns.o, Function.update_of_ne, Function.update_self,
    and_true]
  have m0 : 0 ≤ min (g (4 + nb)) (cap : ℤ) := le_min h0 (by positivity)
  have m1 : 0 ≤ min (g (5 + nb)) (cap : ℤ) := le_min h1 (by positivity)
  have m2 : 0 ≤ min (g (6 + nb)) (cap : ℤ) := le_min h2 (by positivity)
  have n0 : min (g (4 + nb)) (cap : ℤ) ≤ cap := min_le_right _ _
  have n1 : min (g (5 + nb)) (cap : ℤ) ≤ cap := min_le_right _ _
  have n2 : min (g (6 + nb)) (cap : ℤ) ≤ cap := min_le_right _ _
  generalize min (g (4 + nb)) (cap : ℤ) = x0 at m0 n0 ⊢
  generalize min (g (5 + nb)) (cap : ℤ) = x1 at m1 n1 ⊢
  generalize min (g (6 + nb)) (cap : ℤ) = x2 at m2 n2 ⊢
  push_cast at hc ⊢
  have hc0 : (0 : ℤ) ≤ cap := by positivity
  have p0 : x0 * (cap + 1) ≤ cap * (cap + 1) := by nlinarith
  have p1 : (x0 * (cap + 1) + x1) * (cap + 1) ≤ (cap * (cap + 1) + cap) * (cap + 1) := by nlinarith
  have q0 : 0 ≤ x0 * (cap + 1) := by positivity
  have q1 : 0 ≤ (x0 * (cap + 1) + x1) * (cap + 1) := by positivity
  have hb : ((cap : ℤ) * (cap + 1) + cap) * (cap + 1) + cap ≤ (cap + 2) ^ 3 := by nlinarith
  simp only [abs_le]
  and_intros
  all_goals first | assumption | linarith

/-- The word bound of the machine (`V = nb·B·wm` bounds every dot total). -/
def sr2lakrsW (nb B wm R len cap : ℕ) : ℕ :=
  2 ^ (nb * B * wm) * 2 ^ (nb * B * wm) * (nb * B * wm + 1) + 9 * (nb * B * wm + 1) ^ 2 +
    2 ^ nb + R + len + (cap + 2) ^ 3 + B + 2 * (nb * B * wm) + wm + 10

theorem sr2lakrs_tq_le (nb : ℕ) (W : ℕ → ℕ → ℕ) (g0 : ℕ → ℤ) {B wm : ℕ}
    (hns : ∀ j < nb, 0 ≤ g0 (4 + j) ∧ g0 (4 + j) ≤ B) (hw : ∀ j < nb, W q j ≤ wm) :
    0 ≤ sr2lakrmTq nb W g0 q ∧ sr2lakrmTq nb W g0 q ≤ ((nb * B * wm : ℕ) : ℤ) := by
  unfold sr2lakrmTq
  constructor
  · exact sum_nonneg fun j hj => mul_nonneg (hns j (mem_range.1 hj)).1 (by positivity)
  · calc ∑ j ∈ range nb, g0 (4 + j) * (W q j : ℤ) ≤ ∑ j ∈ range nb, (B : ℤ) * wm :=
          sum_le_sum fun j hj => mul_le_mul (hns j (mem_range.1 hj)).2
            (by exact_mod_cast hw j (mem_range.1 hj)) (by positivity) (by positivity)
      _ = ((nb * B * wm : ℕ) : ℤ) := by simp; ring

set_option maxHeartbeats 4000000 in
/-- **Safety of the affine param machine** from a zeroed block. -/
theorem sr2lakrs_ok (nb : ℕ) (W : ℕ → ℕ → ℕ) (radTab : List ℕ) (cap : ℕ) (g0 : ℕ → ℤ)
    (hz : Sr2lakrmZ nb g0) {B wm R : ℕ} (hns : ∀ j < nb, 0 ≤ g0 (4 + j) ∧ g0 (4 + j) ≤ B)
    (hti : ∀ i < 3, 0 ≤ g0 (4 + nb + i)) (hw : ∀ q < 12, ∀ j < nb, W q j ≤ wm)
    (hw11 : ∀ j < nb, W 11 j = 1) (hR : ∀ x ∈ radTab, x ≤ R) (Wd : ℤ) (hWd : (sr2lakrsW nb B wm R radTab.length cap : ℤ) ≤ Wd) :
    sr2lkriOkL Wd 0 (sr2lakrmL nb W radTab cap) g0 := by
  set V := nb * B * wm with hVd
  have hT := fun q (hq : q < 12) => sr2lakrs_tq_le nb W g0 hns (hw q hq)
  unfold sr2lakrsW at hWd
  rw [← hVd] at hWd
  push_cast at hWd
  have hE : (0 : ℤ) ≤ 2 ^ V * 2 ^ V * (V + 1) := by positivity
  have hE2 : (0 : ℤ) ≤ 2 ^ nb := by positivity
  have f1 : (0 : ℤ) ≤ ((cap : ℤ) + 2) ^ 3 := by positivity
  have f2 : (0 : ℤ) ≤ R := by positivity
  have f3 : (0 : ℤ) ≤ radTab.length := by positivity
  have f4 : (0 : ℤ) ≤ B := by positivity
  have f5 : (0 : ℤ) ≤ V := by positivity
  have f6 : (0 : ℤ) ≤ wm := by positivity
  have hsq : (V : ℤ) + 1 ≤ (V + 1) ^ 2 := by nlinarith
  have hA : 9 * ((V : ℤ) + 1) ^ 2 + 2 * V + wm + B + (cap + 2) ^ 3 + 2 ^ nb + R +
      radTab.length + 10 ≤ Wd := by linarith
  have hB : 2 ^ V * 2 ^ V * ((V : ℤ) + 1) + 9 * (V + 1) ^ 2 ≤ Wd := by linarith
  set M := sr2lakrmM nb with hM
  have hM' : M = 7 + nb := rfl
  obtain ⟨d1, d2⟩ := sr2lakrm_dots_run nb W g0 12 le_rfl fun q hq => by
    rw [add_assoc]; exact hz _ (by omega)
  unfold sr2lakrmL
  simp only [sr2lkriOkL_append, sr2lkriRun_append]
  have okD := sr2lakrs_dots_ok nb W g0 Wd (fun q hq => by rw [add_assoc]; exact hz _ (by omega))
      (fun j hj => (hns j hj).1)
      (fun q hq j hj => by
        have : (W q j : ℤ) ≤ wm := by exact_mod_cast hw q hq j hj
        linarith)
      (fun q hq => by have := (hT q hq).2; linarith) 12 le_rfl
  generalize e1 : sr2lkriRun 0 (sr2lakrmDots nb W 12) g0 = g1 at d1 d2 ⊢
  have okM : sr2lkriOkL Wd 0 (sr2lakrmMid M) g1 :=
    sr2lakrs_mid_ok M g1 V (fun q hq => by rw [d1 q hq]; exact_mod_cast hT q hq) Wd
      (by push_cast; linarith)
  have g1lo : ∀ x < M, g1 x = g0 x := fun x hx => d2 x (by omega) fun q _ => by omega
  have g1hi : ∀ x, M + 13 ≤ x → g1 x = g0 x := fun x hx => d2 x (by omega) fun q _ => by omega
  generalize e2 : sr2lkriRun 0 (sr2lakrmMid M) g1 = g2
  have g2lo : ∀ x < M, g2 x = g0 x := by
    intro x hx; rw [← e2]; unfold sr2lakrmMid; sr2lakrm_ev; exact g1lo x hx
  have g2hi : ∀ x, M + 23 ≤ x → g2 x = g0 x := by
    intro x hx; rw [← e2]; unfold sr2lakrmMid; sr2lakrm_ev; exact g1hi x (by omega)
  have g213 : g2 (M + 13) = sr2lakrmTq nb W g0 11 + 1 := by
    rw [← e2]; unfold sr2lakrmMid; sr2lakrm_ev
    rw [show M + 12 = M + 1 + 11 by omega, d1 11 (by norm_num)]; norm_num
  have T11 := hT 11 (by norm_num)
  have okC : sr2lkriOkL Wd 0 (sr2lnkrmCd (M + 32) 4 (M + 13) nb) g2 := by
    refine sr2lnkrm_cd_ok (fun j => by omega) Wd nb (by omega) g2 (by rw [g213]; linarith)
      fun j hj => ?_
    rw [g2lo _ (by omega), g213]
    have := hns j hj
    constructor <;> linarith
  obtain ⟨c1, c2⟩ := sr2lnkrm_cd_run (O := M + 32) (A := 4) (b := M + 13) (fun j => by omega) nb
    (by omega) g2
  generalize e3 : sr2lkriRun 0 (sr2lnkrmCd (M + 32) 4 (M + 13) nb) g2 = g3 at c1 c2 ⊢
  have g3B : ∀ j < nb, 0 ≤ g3 (M + 32 + j) ∧ g3 (M + 32 + j) ≤ 1 := by
    intro j hj
    rw [c1 j hj, g2lo _ (by omega), g213]
    unfold sr2lnkrmCv
    have h0 : 0 ≤ sr2lakrmTq nb W g0 11 := T11.1
    have hle : g0 (4 + j) ≤ sr2lakrmTq nb W g0 11 := by
      unfold sr2lakrmTq
      rw [sum_congr rfl fun i hi => by rw [hw11 i (mem_range.1 hi)]]
      have := Finset.single_le_sum (f := fun i => g0 (4 + i) * ((1 : ℕ) : ℤ))
        (fun i hi => mul_nonneg (hns i (mem_range.1 hi)).1 (by norm_num)) (mem_range.2 hj)
      simpa using this
    have ha := (hns j hj).1
    constructor
    · positivity
    · have e1 : ((g0 (4 + j)).toNat : ℤ) = g0 (4 + j) := Int.toNat_of_nonneg ha
      have e2 : ((sr2lakrmTq nb W g0 11 + 1).toNat : ℤ) = sr2lakrmTq nb W g0 11 + 1 :=
        Int.toNat_of_nonneg (by linarith)
      have : ((g0 (4 + j)).toNat + (sr2lakrmTq nb W g0 11 + 1).toNat - 1) /
          (sr2lakrmTq nb W g0 11 + 1).toNat < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
      have : ((g0 (4 + j)).toNat + (sr2lakrmTq nb W g0 11 + 1).toNat - 1) /
          (sr2lakrmTq nb W g0 11 + 1).toNat ≤ 1 := by omega
      exact_mod_cast this
  have g3k : ∀ x, x < M + 32 → g3 x = g2 x := fun x hx => c2 x fun j _ => by omega
  have okK : sr2lkriOkL Wd 0 (sr2lnkrmDot (M + 23) M (M + 32) (fun j => 2 ^ j) nb) g3 := by
    refine sr2lnkrm_dot_ok (fun j => 2 ^ j) (by omega) Wd nb (fun j _ => ⟨by omega, by omega⟩) g3
      (by rw [g3k _ (by omega), g2hi _ le_rfl, hz 23 (by omega)])
      (fun j hj => (g3B j hj).1) (fun j hj => ?_) ?_
    · have : 2 ^ j ≤ 2 ^ nb := Nat.pow_le_pow_right (by norm_num) hj.le
      have : ((2 ^ j : ℕ) : ℤ) ≤ 2 ^ nb := by exact_mod_cast this
      linarith
    · rw [g3k _ (by omega), g2hi _ le_rfl, hz 23 (by omega), zero_add]
      calc ∑ j ∈ range nb, g3 (M + 32 + j) * ((2 ^ j : ℕ) : ℤ) ≤
            ∑ j ∈ range nb, ((2 ^ j : ℕ) : ℤ) :=
            sum_le_sum fun j hj => by
              have := g3B j (mem_range.1 hj)
              nlinarith [show (0 : ℤ) ≤ ((2 ^ j : ℕ) : ℤ) by positivity]
        _ ≤ 2 ^ nb := by
            have : ∑ j ∈ range nb, 2 ^ j < 2 ^ nb := by
              have h1 := @Nat.one_le_two_pow nb
              rw [Nat.geomSum_eq (le_refl 2)]; omega
            push_cast at this ⊢; linarith
        _ ≤ Wd := by linarith
  have k1 := sr2lnkrm_dot_run (acc := M + 23) (tmp := M) (A := M + 32) (fun j => 2 ^ j)
    (by omega) nb (fun j _ => ⟨by omega, by omega⟩) g3
  have k2 : ∀ x, x ≠ M + 23 → x ≠ M → sr2lkriRun 0 (sr2lnkrmDot (M + 23) M (M + 32)
      (fun j => 2 ^ j) nb) g3 x = g3 x := fun x h1 h2 => sr2lnkrm_dot_keep h1 h2 g3
  generalize e4 : sr2lkriRun 0 (sr2lnkrmDot (M + 23) M (M + 32) (fun j => 2 ^ j) nb) g3 = g4
    at k1 k2 ⊢
  refine ⟨⟨⟨⟨okD, okM⟩, okC⟩, okK⟩, ?_⟩
  have hkey : 0 ≤ g4 (M + 23) := by
    rw [k1, g3k _ (by omega), g2hi _ le_rfl, hz 23 (by omega), zero_add]
    exact sum_nonneg fun j hj => mul_nonneg (g3B j (mem_range.1 hj)).1 (by positivity)
  have lo : ∀ x < M, g4 x = g0 x := fun x hx => by
    rw [k2 x (by omega) (by omega), g3k x (by omega), g2lo x hx]
  refine sr2lakrs_tail_ok nb radTab cap g4 Wd hkey ?_ ?_ ?_ (fun x hx => ?_) (by linarith)
    (by push_cast; linarith)
  · rw [lo _ (by omega)]; simpa using hti 0 (by norm_num)
  · rw [lo _ (by omega)]; have := hti 1 (by norm_num); rwa [show 4 + nb + 1 = 5 + nb by omega] at this
  · rw [lo _ (by omega)]; have := hti 2 (by norm_num); rwa [show 4 + nb + 2 = 6 + nb by omega] at this
  · have : (x : ℤ) ≤ R := by exact_mod_cast hR x hx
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
# W16(a) affine kind RAM: the param procedure with the `17^SP` post-phase (`ModSr2LayAffineKindRamPost`)

Prefix `sr2lakrx`. The block machine has no power of `17`, so the affine param procedure is

    PB' := PB ; _ := parQ(N, PB', es…) ; z := pow17(PB'[M + 4]) ; PB'[0] := PB'[M + 18] + PB'[M + 22] · z

where `parQ` is the generic param procedure `sr2lnkrqBody` (ModSr2LayNestedKindRamPq) on the
affine machine and `pow17` is `a1sKPow17Body` (ModA1sKDot). **`sr2lakrx_meets`** (generic in the
block `blk` written by `parQ`): the procedure writes `blk.set 0 (A + B · 17^SP)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The affine param body** (args `[N, PB] ++ es`, `m` parameters; `M` the machine base). -/
def sr2lakrxBody (M m iQ iPw : ℕ) : Stmt :=
  .set (m + 2) (v 1) ;;
    (.call iQ ([v 0, v (m + 2)] ++ (List.range m).map fun i => v (m + 2 - m + i)) (m + 3) ;;
      (.call iPw [.load (v (m + 2) +' k (M + 4))] (m + 3) ;;
        .store (v (m + 2)) (.load (v (m + 2) +' k (M + 18)) +'
          .load (v (m + 2) +' k (M + 22)) *' v (m + 3))))

theorem sr2lakrx_seg_set {μ : ℕ → ℤ} {PB : ℕ} {blk : List ℤ} (h : Seg μ PB blk) (x : ℤ) :
    Seg (Function.update μ PB x) PB (blk.set 0 x) := by
  intro i hi
  rw [List.length_set] at hi
  rw [List.getElem_set]
  by_cases h0 : i = 0
  · subst h0; simp
  · rw [Function.update_of_ne (by omega), if_neg (Ne.symm h0)]
    exact h i hi

theorem sr2lakrx_cost (m : ℕ) :
    (List.map Expr.cost (List.map (fun i => v (m + 2 - m + i)) (List.range m))).sum = m := by
  have h : ∀ l : List ℕ, (List.map Expr.cost (l.map fun i => v (m + 2 - m + i))).sum =
      l.length := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Expr.cost]; omega
  rw [h, List.length_range]

set_option maxHeartbeats 1000000 in
/-- **The affine param procedure meets** its contract, given the generic procedure's. -/
theorem sr2lakrx_meets {lim : Limits} {P : Program} {p iQ iPw dp M m : ℕ}
    (hp : P[p]? = some (sr2lakrxBody M m iQ iPw)) (hpw : P[iPw]? = some a1sKPow17Body)
    {N PB : ℕ} {es : List ℕ} (hm : es.length = m) {μ : ℕ → ℤ} {TQ : ℕ} {blk : List ℤ}
    (hQ : Meets lim P iQ (dp + 1) ([(N : ℤ), (PB : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ TQ
      (fun _ μ' => Seg μ' PB blk ∧ ∀ a < PB, μ' a = μ a))
    (hlen : M + 23 ≤ blk.length) {SP : ℕ} {A B : ℤ}
    (hSP : blk[M + 4]'(by omega) = (SP : ℤ)) (hA : blk[M + 18]'(by omega) = A)
    (hB : blk[M + 22]'(by omega) = B)
    (hw17 : ((17 ^ SP + SP + 20 : ℕ) : ℤ) ≤ lim.word) (hwA : |A + B * ((17 ^ SP : ℕ) : ℤ)| ≤ lim.word)
    (hwB : |B * ((17 ^ SP : ℕ) : ℤ)| ≤ lim.word)
    (hwA0 : |A| ≤ lim.word) (hwB0 : |B| ≤ lim.word)
    (hsp : PB + blk.length ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd : dp + 1 < lim.depth) :
    Meets lim P p dp ([(N : ℤ), (PB : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (TQ + 30 * SP + 2 * m + 120)
      (fun _ μ' => Seg μ' PB (blk.set 0 (A + B * ((17 ^ SP : ℕ) : ℤ))) ∧
        ∀ a < PB, μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lakrxBody
  set vals := [(N : ℤ), (PB : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) with hvals
  have hv1 : frame vals 1 = (PB : ℤ) := by simp [hvals, frame]
  have hPBw : |(PB : ℤ)| ≤ lim.word := by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by exact_mod_cast (show PB ≤ lim.space by omega)) hsw
  refine Ends.setThen ?_ trivial (by simp [Expr.cost])
  simp only [Expr.val]
  rw [hv1]
  have hargs := sr2lkrw_vals_par (pre := [(N : ℤ), (PB : ℤ)])
    (esv := es.map (fun e : ℕ => (e : ℤ))) (n := m + 2) (m := m) (by simp [hm]; omega) (by simp [hm])
    (by simp) (PB : ℤ) μ
  simp only [List.getD_cons_zero] at hargs
  refine Ends.callThen hQ (fun r μ₁ hR => ?_) ⟨fun e he => by
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at he
      rcases he with ((rfl | rfl) | ⟨_, _, rfl⟩) <;> trivial, hargs⟩ (by omega) ?_
  · obtain ⟨hseg, hkeep⟩ := hR
    set loc := Function.update (Function.update (frame vals) (m + 2) (PB : ℤ)) (m + 3) r with hloc
    have hl2 : loc (m + 2) = (PB : ℤ) := by
      rw [hloc, Function.update_of_ne (by omega), Function.update_self]
    have c4 : μ₁ (PB + (M + 4)) = (SP : ℤ) := by rw [hseg (M + 4) (by omega), hSP]
    have c18 : μ₁ (PB + (M + 18)) = A := by rw [hseg (M + 18) (by omega), hA]
    have c22 : μ₁ (PB + (M + 22)) = B := by rw [hseg (M + 22) (by omega), hB]
    have ad : ∀ x : ℕ, x < lim.space → lim.Addr (x : ℤ) := fun x hx =>
      ⟨by positivity, by exact_mod_cast hx⟩
    have a4 : ((PB : ℤ) + ((M + 4 : ℕ) : ℤ)).toNat = PB + (M + 4) := by omega
    have a18 : ((PB : ℤ) + ((M + 18 : ℕ) : ℤ)).toNat = PB + (M + 18) := by omega
    have a22 : ((PB : ℤ) + ((M + 22 : ℕ) : ℤ)).toNat = PB + (M + 22) := by omega
    have hMw : |(PB : ℤ) + ((M + 22 : ℕ) : ℤ)| ≤ lim.word := by
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (by exact_mod_cast (show PB + (M + 22) ≤ lim.space by omega)) hsw
    have hMw4 : |(PB : ℤ) + ((M + 4 : ℕ) : ℤ)| ≤ lim.word := by
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (by exact_mod_cast (show PB + (M + 4) ≤ lim.space by omega)) hsw
    have hMw18 : |(PB : ℤ) + ((M + 18 : ℕ) : ℤ)| ≤ lim.word := by
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (by exact_mod_cast (show PB + (M + 18) ≤ lim.space by omega)) hsw
    have hpow := a1sKPow17_meets (lim := lim) (P := P) (d := dp + 1) hpw μ₁ (e := SP) hw17
    have hl2' : loc (m + 2) = (PB : ℤ) := hl2
    have e18 : ∀ c : ℕ, ((PB : ℤ) + (c : ℤ)).toNat = PB + c := fun c => by omega
    have c4' : μ₁ ((PB : ℤ) + ((M : ℤ) + 4)).toNat = (SP : ℤ) := by
      rw [show ((PB : ℤ) + ((M : ℤ) + 4)).toNat = PB + (M + 4) by omega]; exact c4
    have c18' : μ₁ ((PB : ℤ) + ((M : ℤ) + 18)).toNat = A := by
      rw [show ((PB : ℤ) + ((M : ℤ) + 18)).toNat = PB + (M + 18) by omega]; exact c18
    have c22' : μ₁ ((PB : ℤ) + ((M : ℤ) + 22)).toNat = B := by
      rw [show ((PB : ℤ) + ((M : ℤ) + 22)).toNat = PB + (M + 22) by omega]; exact c22
    refine Ends.callThen hpow (fun r' μ₂ hR' => ?_) ⟨fun e he => ?_, ?_⟩ (by omega) ?_
    · obtain ⟨rfl, rfl⟩ := hR'
      have l2 : Function.update loc (m + 3) ((17 ^ SP : ℕ) : ℤ) (m + 2) = (PB : ℤ) := by
        rw [Function.update_of_ne (by omega), hl2']
      have l3 : Function.update loc (m + 3) ((17 ^ SP : ℕ) : ℤ) (m + 3) = ((17 ^ SP : ℕ) : ℤ) :=
        Function.update_self _ _ _
      generalize Function.update loc (m + 3) ((17 ^ SP : ℕ) : ℤ) = loc' at l2 l3
      refine Ends.storeLast ?_ ?_ (by simp only [Expr.cost, List.map_append, List.sum_append, sr2lakrx_cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *; omega)
      · simp only [Expr.val, Op.eval, l2, l3, Int.toNat_natCast]
        refine ⟨?_, fun a ha => ?_⟩
        · have := sr2lakrx_seg_set hseg (A + B * ((17 ^ SP : ℕ) : ℤ))
          rw [e18, e18, c18, c22] at *
          convert this using 2
        · rw [Function.update_of_ne (by omega), hkeep a ha]
      · have hw' : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
          le_trans (by exact_mod_cast hx) hsw
        generalize hX : ((17 ^ SP : ℕ) : ℤ) = X at hwA hwB
        generalize hY : B * X = Y at hwA hwB
        rw [abs_le] at hwA hwB hwA0 hwB0
        light_side [l2, l3, c18', c22', hX, hY]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      light_side [hl2']
    · simp [Expr.val, Op.eval, hl2', c4']
    · simp only [Expr.cost, List.map_append, List.sum_append, sr2lakrx_cost, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil] at *; omega
  · simp only [Expr.cost, sr2lakrx_cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.map_append, List.sum_append] at *; omega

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
# W16(a) affine kind RAM: the param procedure instance (`ModSr2LayAffineKindRamPp`)

Prefix `sr2lakrv`. Instantiates the generic param procedure (`sr2lnkrq_par_meets`,
ModSr2LayNestedKindRamPq) with the affine forms `sr2lakrbSs L n η` and machine `sr2lakrbL L n η`,
then the `17^SP` post-phase (`sr2lakrx_meets`):

* `sr2lakrv_ns_le`: `ns_j ≤ B(N) = ⌈Sc⌉ (log₂ N + 1)` (from `λ_j ≤ 1`).
* `sr2lakrv_ok`: the machine is safe at `G0` under `sr2lakrvVeng` (the `hok` of the generic
  procedure); `sr2lakrv_cells`: the post-phase inputs `SP, A, B` are bounded by `V(N)`.
* `sr2lakrv_need_poly`: `PolyNeedN` of the need `sr2lakrvNeed`.
* **`sr2lakrv_par_meets`**: the affine param procedure writes `sr2lakrvPar L n η N es`
  (`= sr2lnkrqPar … .set 0 nd`), whose entries `0, 1, 2` are `nd, rad, si` (`sr2lakrv_par_get`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. The bound on `ns_j` -/

/-- `Bc = ⌈Sc⌉₊`. -/
noncomputable def sr2lakrvBc (L : Sr2LaySpec) (n : ℕ) (η : ℚ) : ℕ := ⌈sr2lakrpSc L n η⌉₊

/-- `B(N) = Bc (log₂ N + 1)`. -/
def sr2lakrvB (Bc N : ℕ) : ℕ := Bc * (Nat.log2 N + 1)

theorem sr2lakrv_lam_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {xs : List ℚ}
    (hdom : S.dom xs) (j : Fin L.nb) : 0 ≤ L.lam xs j ∧ L.lam xs j ≤ 1 := by
  refine ⟨hL.lam_nonneg _ hdom j, ?_⟩
  rw [← hL.lam_sum _ hdom]
  exact Finset.single_le_sum (f := fun i => L.lam xs i) (fun i _ => hL.lam_nonneg _ hdom i)
    (Finset.mem_univ j)

theorem sr2lakrv_ns_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) (j : Fin L.nb) :
    sr2lakNs L n η N es j ≤ sr2lakrvB (sr2lakrvBc L n η) N := by
  obtain ⟨l0, l1⟩ := sr2lakrv_lam_le hL hdom j
  have hsc := sr2lakrp_sc_nonneg hk hL n hη
  unfold sr2lakNs sr2laksgNs sr2lnkNs sr2lnksLr
  apply Nat.ceil_le.2
  rw [show ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) * ((((Nat.log2 N : ℚ) + 1) *
      (1 + η / sr2lnksDel L) : ℚ) : ℝ) / (sr2lakBp L (sr2lakNw L n) : ℝ) =
      ((L.lam (es.map (srExchRate N)) j * (sr2lakrpSc L n η * (Nat.log2 N : ℕ) +
        sr2lakrpSc L n η) : ℚ) : ℝ) by
    unfold sr2lakrpSc sr2lakBw sr2lnksXs; push_cast; ring]
  have hq : L.lam (es.map (srExchRate N)) j * (sr2lakrpSc L n η * (Nat.log2 N : ℕ) +
      sr2lakrpSc L n η) ≤ ((sr2lakrvB (sr2lakrvBc L n η) N : ℕ) : ℚ) := by
    unfold sr2lakrvB sr2lakrvBc
    have hc := Nat.le_ceil (sr2lakrpSc L n η)
    have h0 : 0 ≤ sr2lakrpSc L n η * (Nat.log2 N : ℕ) + sr2lakrpSc L n η := by positivity
    calc _ ≤ 1 * (sr2lakrpSc L n η * (Nat.log2 N : ℕ) + sr2lakrpSc L n η) :=
          mul_le_mul_of_nonneg_right l1 h0
      _ = sr2lakrpSc L n η * ((Nat.log2 N : ℕ) + 1) := by ring
      _ ≤ (⌈sr2lakrpSc L n η⌉₊ : ℚ) * ((Nat.log2 N : ℕ) + 1) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by push_cast; ring
  exact_mod_cast hq

/-! ## 2. Safety and the word bound -/

/-- The weight bound `wm = 1 + Σ_{q<12} Σ_{j<nb} W_q(j)`. -/
@[irreducible] noncomputable def sr2lakrvWm (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  1 + ∑ q ∈ range 12, ∑ j ∈ range L.nb, sr2lakrbW L n q j

/-- The radix-table bound. -/
@[irreducible] noncomputable def sr2lakrvR (L : Sr2LaySpec) (n : ℕ) : ℕ := (sr2lakrbRadTab L n).sum

/-- `V(N) = nb · B(N) · wm` bounds every dot total. -/
noncomputable def sr2lakrvV (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) : ℕ :=
  L.nb * sr2lakrvB (sr2lakrvBc L n η) N * sr2lakrvWm L n

/-- The word of the `17^SP` post-phase. -/
def sr2lakrvWp (V : ℕ) : ℕ := 10 * (V + 1) ^ 2 + 2 ^ V * 2 ^ V * (V + 1) * 17 ^ V + 17 ^ V + V + 20

/-- **The machine word** of the affine param procedure (machine + post-phase). -/
noncomputable def sr2lakrvVeng (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) : ℕ :=
  sr2lakrsW L.nb (sr2lakrvB (sr2lakrvBc L n η) N) (sr2lakrvWm L n) (sr2lakrvR L n) (2 ^ L.nb)
    (sr2lnkhCap η) + sr2lakrvWp (sr2lakrvV L n η N)

theorem sr2lakrv_wm (L : Sr2LaySpec) (n : ℕ) {q j : ℕ} (hq : q < 12) (hj : j < L.nb) :
    sr2lakrbW L n q j ≤ sr2lakrvWm L n := by
  have h1 := Finset.single_le_sum (f := fun j => sr2lakrbW L n q j) (fun _ _ => Nat.zero_le _)
    (mem_range.2 hj)
  have h2 := Finset.single_le_sum (f := fun q => ∑ j ∈ range L.nb, sr2lakrbW L n q j)
    (fun _ _ => Nat.zero_le _) (mem_range.2 hq)
  unfold sr2lakrvWm
  omega

theorem sr2lakrv_ns_cells {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    ∀ j < L.nb, 0 ≤ sr2lnkrqG0 L (sr2lakrbSs L n η) N es (4 + j) ∧
      sr2lnkrqG0 L (sr2lakrbSs L n η) N es (4 + j) ≤ (sr2lakrvB (sr2lakrvBc L n η) N : ℤ) := by
  obtain ⟨-, hN, -⟩ := sr2lakrb_g0 hk hL n hη N es
  intro j hj
  rw [hN ⟨j, hj⟩]
  exact ⟨by positivity, by exact_mod_cast sr2lakrv_ns_le hk hL n hη hdom ⟨j, hj⟩⟩

set_option maxHeartbeats 3000000 in
/-- **The affine machine is safe at `G0`** (the `hok` of the generic procedure). -/
theorem sr2lakrv_ok {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) {η : ℚ} (hη : 0 ≤ η) (N : ℕ) (es : List ℕ) (Wd : ℤ)
    (hdom : S.dom (es.map (srExchRate N))) (hW : (sr2lakrvVeng L n η N : ℤ) ≤ Wd) :
    sr2lkriOkL Wd 0 (sr2lakrbL L n η) (sr2lnkrqG0 L (sr2lakrbSs L n η) N es) := by
  have hg := sr2lakrb_g0 hk hL n hη N es
  have hz := hg.1
  have hS := hg.2.2
  have hti : ∀ i < 3, 0 ≤ sr2lnkrqG0 L (sr2lakrbSs L n η) N es (4 + L.nb + i) := by
    intro i hi; rw [hS ⟨i, hi⟩]; positivity
  have hw11 : ∀ j < L.nb, sr2lakrbW L n 11 j = 1 := fun j _ => by simp [sr2lakrbW]
  have hR : ∀ x ∈ sr2lakrbRadTab L n, x ≤ sr2lakrvR L n := fun x hx => by
    unfold sr2lakrvR; exact List.le_sum_of_mem hx
  have hl : (sr2lakrbRadTab L n).length = 2 ^ L.nb := by simp [sr2lakrbRadTab]
  have hWd : (sr2lakrsW L.nb (sr2lakrvB (sr2lakrvBc L n η) N) (sr2lakrvWm L n) (sr2lakrvR L n)
      (sr2lakrbRadTab L n).length (sr2lnkhCap η) : ℤ) ≤ Wd := by
    rw [hl]
    refine le_trans ?_ hW
    unfold sr2lakrvVeng
    push_cast
    have : (0 : ℤ) ≤ (sr2lakrvWp (sr2lakrvV L n η N) : ℤ) := by positivity
    linarith
  unfold sr2lakrbL
  exact sr2lakrs_ok L.nb (sr2lakrbW L n) (sr2lakrbRadTab L n) (sr2lnkhCap η) _ hz
    (sr2lakrv_ns_cells hk hL n hη hdom) hti (fun q hq j hj => sr2lakrv_wm L n hq hj) hw11 hR Wd hWd

/-- The post-phase arithmetic. -/
theorem sr2lakrv_post_arith (V : ℕ) (t : ℕ → ℤ) (ht : ∀ q < 12, 0 ≤ t q ∧ t q ≤ V) :
    0 ≤ t 0 * t 9 + t 1 * (t 9 + t 10 + t 2 + t 3 + t 4 + t 5 + t 6) + t 3 * t 9 + t 8 ∧
      t 0 * t 9 + t 1 * (t 9 + t 10 + t 2 + t 3 + t 4 + t 5 + t 6) + t 3 * t 9 + t 8 ≤
        ((10 * (V + 1) ^ 2 : ℕ) : ℤ) ∧
      0 ≤ ((2 ^ (t 2).toNat : ℕ) : ℤ) * ((2 ^ (t 4).toNat : ℕ) : ℤ) * t 7 ∧
      ((2 ^ (t 2).toNat : ℕ) : ℤ) * ((2 ^ (t 4).toNat : ℕ) : ℤ) * t 7 ≤
        ((2 ^ V * 2 ^ V * (V + 1) : ℕ) : ℤ) := by
  obtain ⟨a0, b0⟩ := ht 0 (by norm_num)
  obtain ⟨a1, b1⟩ := ht 1 (by norm_num)
  obtain ⟨a2, b2⟩ := ht 2 (by norm_num)
  obtain ⟨a3, b3⟩ := ht 3 (by norm_num)
  obtain ⟨a4, b4⟩ := ht 4 (by norm_num)
  obtain ⟨a5, b5⟩ := ht 5 (by norm_num)
  obtain ⟨a6, b6⟩ := ht 6 (by norm_num)
  obtain ⟨a7, b7⟩ := ht 7 (by norm_num)
  obtain ⟨a8, b8⟩ := ht 8 (by norm_num)
  obtain ⟨a9, b9⟩ := ht 9 (by norm_num)
  obtain ⟨a10, b10⟩ := ht 10 (by norm_num)
  have hP : ∀ x : ℤ, 0 ≤ x → x ≤ V → ((2 ^ x.toNat : ℕ) : ℤ) ≤ ((2 ^ V : ℕ) : ℤ) :=
    fun x h0 h1 => by
      have : 2 ^ x.toNat ≤ 2 ^ V := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
  have p2 := hP _ a2 b2
  have p4 := hP _ a4 b4
  have q2 : (0 : ℤ) ≤ ((2 ^ (t 2).toNat : ℕ) : ℤ) := by positivity
  have q4 : (0 : ℤ) ≤ ((2 ^ (t 4).toNat : ℕ) : ℤ) := by positivity
  generalize ((2 ^ (t 2).toNat : ℕ) : ℤ) = P2 at p2 q2 ⊢
  generalize ((2 ^ (t 4).toNat : ℕ) : ℤ) = P4 at p4 q4 ⊢
  have hV0 : (0 : ℤ) ≤ V := by positivity
  push_cast at p2 p4 ⊢
  generalize (2 : ℤ) ^ V = E at p2 p4 ⊢
  generalize (V : ℤ) = v at *
  have hE0 : 0 ≤ E := le_trans q2 p2
  have s14 : 0 ≤ t 9 + t 10 + t 2 + t 3 + t 4 + t 5 + t 6 := by linarith
  have m1 := mul_le_mul b0 b9 a9 hV0
  have m2 := mul_le_mul b1 (show t 9 + t 10 + t 2 + t 3 + t 4 + t 5 + t 6 ≤ 7 * v by linarith)
    s14 hV0
  have m3 := mul_le_mul b3 b9 a9 hV0
  have n1 := mul_nonneg a0 a9
  have n2 := mul_nonneg a1 s14
  have n3 := mul_nonneg a3 a9
  have e1 : P2 * P4 ≤ E * E := mul_le_mul p2 p4 q4 hE0
  have e2 : P2 * P4 * t 7 ≤ E * E * v := mul_le_mul e1 b7 a7 (by positivity)
  have e0 := mul_nonneg (mul_nonneg q2 q4) a7
  have hEV : E * E * v ≤ E * E * (v + 1) := by nlinarith [mul_nonneg hE0 hE0]
  refine ⟨by linarith, by nlinarith, e0, by linarith⟩

/-- **The post-phase inputs** on the canonical block: `0 ≤ SP ≤ V`, `0 ≤ A ≤ 10 (V+1)²`,
`0 ≤ B ≤ 2^V 2^V (V+1)`. -/
theorem sr2lakrv_cells {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    0 ≤ sr2lkriRun 0 (sr2lakrbL L n η) (sr2lnkrqG0 L (sr2lakrbSs L n η) N es)
        (sr2lakrmM L.nb + 4) ∧
      sr2lkriRun 0 (sr2lakrbL L n η) (sr2lnkrqG0 L (sr2lakrbSs L n η) N es)
        (sr2lakrmM L.nb + 4) ≤ (sr2lakrvV L n η N : ℤ) ∧
      0 ≤ sr2lkriRun 0 (sr2lakrbL L n η) (sr2lnkrqG0 L (sr2lakrbSs L n η) N es)
        (sr2lakrmM L.nb + 18) ∧
      sr2lkriRun 0 (sr2lakrbL L n η) (sr2lnkrqG0 L (sr2lakrbSs L n η) N es)
        (sr2lakrmM L.nb + 18) ≤ ((10 * (sr2lakrvV L n η N + 1) ^ 2 : ℕ) : ℤ) ∧
      0 ≤ sr2lkriRun 0 (sr2lakrbL L n η) (sr2lnkrqG0 L (sr2lakrbSs L n η) N es)
        (sr2lakrmM L.nb + 22) ∧
      sr2lkriRun 0 (sr2lakrbL L n η) (sr2lnkrqG0 L (sr2lakrbSs L n η) N es)
        (sr2lakrmM L.nb + 22) ≤
          ((2 ^ sr2lakrvV L n η N * 2 ^ sr2lakrvV L n η N * (sr2lakrvV L n η N + 1) : ℕ) : ℤ) := by
  obtain ⟨hz, -, -⟩ := sr2lakrb_g0 hk hL n hη N es
  set G0 := sr2lnkrqG0 L (sr2lakrbSs L n η) N es
  have O := sr2lakrm_out L.nb (sr2lakrbW L n) (sr2lakrbRadTab L n) (sr2lnkhCap η) G0 hz
  unfold sr2lakrbL
  have hT : ∀ q < 12, 0 ≤ sr2lakrmTq L.nb (sr2lakrbW L n) G0 q ∧
      sr2lakrmTq L.nb (sr2lakrbW L n) G0 q ≤ (sr2lakrvV L n η N : ℤ) := fun q hq =>
    sr2lakrs_tq_le L.nb (sr2lakrbW L n) G0 (sr2lakrv_ns_cells hk hL n hη hdom)
      (fun j hj => sr2lakrv_wm L n hq hj)
  rw [O.sp, O.A, O.B]
  obtain ⟨A0, A1, B0, B1⟩ := sr2lakrv_post_arith (sr2lakrvV L n η N)
    (sr2lakrmTq L.nb (sr2lakrbW L n) G0) hT
  exact ⟨(hT 3 (by norm_num)).1, (hT 3 (by norm_num)).2, A0, A1, B0, B1⟩

/-! ## 3. The `par` contract -/

/-- The need of the affine param procedure (the generic need, one call level deeper). -/
noncomputable def sr2lakrvNeed (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (KL : ℕ) (needL : List ℕ → Need)
    (ps : List ℕ) : Need :=
  ⟨(sr2lnkrqNeed (sr2lakrmNp L.nb) L.nb (sr2lakrbSs L n η) KL needL (sr2lakrvVeng L n η) ps).word,
    (sr2lnkrqNeed (sr2lakrmNp L.nb) L.nb (sr2lakrbSs L n η) KL needL (sr2lakrvVeng L n η) ps).cells,
    (sr2lnkrqNeed (sr2lakrmNp L.nb) L.nb (sr2lakrbSs L n η) KL needL (sr2lakrvVeng L n η)
      ps).depth + 1⟩

/-- `SP = Σ_j ns_j sp_j`. -/
noncomputable def sr2lakrvSP (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lakrpT L n (sr2lakNs L n η N es) (·.sp)

/-- The time of the affine param procedure. -/
noncomputable def sr2lakrvT (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (m CL KL N : ℕ) (es : List ℕ) : ℕ :=
  sr2lnkrqT L (sr2lakrmNp L.nb) (sr2lakrbSs L n η) (sr2lakrbL L n η) m CL KL N es +
    30 * sr2lakrvSP L n η N es + 2 * m + 120

/-- **The affine param block**: the generic block with `nd` in cell `0`. -/
noncomputable def sr2lakrvPar (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : List ℤ :=
  (sr2lnkrqPar L (sr2lakrmNp L.nb) (sr2lakrbSs L n η) (sr2lakrbL L n η) N es).set 0
    (sr2lagND (sr2lakLay L n η N es) : ℤ)

theorem sr2lakrv_par_length (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    (sr2lakrvPar L n η N es).length = sr2lakrmNp L.nb := by
  simp [sr2lakrvPar, sr2lnkrqPar_length]

/-- **The first three entries** of the affine param block: `nd, rad, si`. -/
theorem sr2lakrv_par_get {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) {η : ℚ} (hη : 0 < η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) (h3 : 3 ≤ (sr2lakrvPar L n η N es).length) :
    (sr2lakrvPar L n η N es)[0]'(by omega) = (sr2lagND (sr2lakLay L n η N es) : ℤ) ∧
      (sr2lakrvPar L n η N es)[1]'(by omega) = (sr2lagRad (sr2lakLay L n η N es) : ℤ) ∧
      (sr2lakrvPar L n η N es)[2]'(by omega) = (sr2lakSi S η N es : ℤ) := by
  obtain ⟨v1, v2, -, -⟩ := sr2lakrb_vals hk hL n hη hdom
  refine ⟨by simp [sr2lakrvPar], ?_, ?_⟩
  · simp only [sr2lakrvPar, List.getElem_set, sr2lnkrqPar, List.getElem_ofFn]; simpa using v1
  · simp only [sr2lakrvPar, List.getElem_set, sr2lnkrqPar, List.getElem_ofFn]; simpa using v2

theorem sr2lakrv_wp_le {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {KL : ℕ} {needL : List ℕ → Need}
    {N : ℕ} {lim : Limits} (h : ((sr2lakrvNeed L n η KL needL [N]).word : ℤ) ≤ lim.word) :
    (sr2lakrvWp (sr2lakrvV L n η N) : ℤ) ≤ lim.word := by
  refine le_trans ?_ h
  have : sr2lakrvWp (sr2lakrvV L n η N) ≤ (sr2lakrvNeed L n η KL needL [N]).word := by
    have h1 : sr2lakrvWp (sr2lakrvV L n η N) ≤ sr2lakrvVeng L n η N := Nat.le_add_left _ _
    simp only [sr2lakrvNeed, sr2lnkrqNeed, List.getD_cons_zero]
    omega
  exact_mod_cast this

set_option maxHeartbeats 2000000 in
/-- **The param procedure of the affine kind meets the `par` contract.** -/
theorem sr2lakrv_par_meets {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) {η : ℚ} (hη : 0 < η) {m : ℕ} (har : Sr2Arity S m)
    {P : Program} {p iQ iPw iLam iLog iDiv iPow CL KL : ℕ} {needL : List ℕ → Need}
    (hp : P[p]? = some (sr2lakrxBody (sr2lakrmM L.nb) m iQ iPw))
    (hq : P[iQ]? = some (sr2lnkrqBody (sr2lakrmNp L.nb) (sr2lakrbSs L n η) (sr2lakrbL L n η) m
      iLam iLog iDiv iPow))
    (hpw : P[iPw]? = some a1sKPow17Body)
    (hlog : P[iLog]? = some srLog2Body) (hdiv : P[iDiv]? = some srDivNatBody)
    (hpow : P[iPow]? = some paPow2Body)
    (hlam : ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (OUT : ℕ) (μ : ℕ → ℤ),
      es.length = m → S.dom (es.map (srExchRate N)) → (needL [N]).Ok lim OUT dp →
      Meets lim P iLam dp ([(N : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
        (CL * (Nat.log2 N + es.sum + 2) ^ KL)
        (fun _ μ' => sr2lvkdqLamPost L N KL OUT es μ' ∧ ∀ a < OUT, μ' a = μ a))
    (lim : Limits) (dp N : ℕ) (es : List ℕ) (μ : ℕ → ℤ) (PB : ℕ)
    (hdom : S.dom (es.map (srExchRate N)))
    (hneed : (sr2lakrvNeed L n η KL needL [N]).Ok lim PB dp) :
    Meets lim P p dp ([(N : ℤ), (PB : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (sr2lakrvT L n η m CL KL N es)
      (fun _ μ' => Seg μ' PB (sr2lakrvPar L n η N es) ∧ ∀ a < PB, μ' a = μ a) := by
  have hm : es.length = m := by simpa using har _ hdom
  have hWp := sr2lakrv_wp_le hneed.word
  obtain ⟨hw, hc, hsw, hdp⟩ := hneed
  simp only [sr2lakrvNeed] at hw hc hdp
  have hQ := sr2lnkrq_par_meets S L (l := sr2lakrbL L n η) (sr2lakrb_shape hk hL n hη.le)
    (sr2lakrm_offs L.nb _ _ _) har hq hlog hdiv hpow hlam
    (fun N es Wd hd hW => sr2lakrv_ok hk hL n hη.le N es Wd hd hW) lim (dp + 1) N es μ PB hdom
    ⟨hw, hc, hsw, by omega⟩
  have hc' := hc
  have hdp' := hdp
  simp only [sr2lnkrqNeed, List.getD_cons_zero] at hc' hdp'
  have hv := sr2lakrb_vals hk hL n hη hdom
  have v3 := hv.2.2.1
  have v4 := hv.2.2.2
  have hcl := sr2lakrv_cells hk hL n hη.le hdom
  have hlen := sr2lnkrqPar_length L (sr2lakrmNp L.nb) (sr2lakrbSs L n η) (sr2lakrbL L n η) N es
  have hnp : sr2lakrmM L.nb + 23 ≤ sr2lakrmNp L.nb := by unfold sr2lakrmNp; omega
  have eg : ∀ i (h : i < (sr2lnkrqPar L (sr2lakrmNp L.nb) (sr2lakrbSs L n η) (sr2lakrbL L n η) N
      es).length), (sr2lnkrqPar L (sr2lakrmNp L.nb) (sr2lakrbSs L n η) (sr2lakrbL L n η) N es)[i] =
        sr2lkriRun 0 (sr2lakrbL L n η) (sr2lnkrqG0 L (sr2lakrbSs L n η) N es) i := fun i h => by
    simp [sr2lnkrqPar]
  unfold sr2lakrvT sr2lakrvSP sr2lakrvPar
  generalize sr2lkriRun 0 (sr2lakrbL L n η) (sr2lnkrqG0 L (sr2lakrbSs L n η) N es) = G
    at eg v3 v4 hcl
  generalize sr2lnkrqPar L (sr2lakrmNp L.nb) (sr2lakrbSs L n η) (sr2lakrbL L n η) N es = blk
    at eg hlen hQ ⊢
  generalize sr2lakrvV L n η N = V at hWp hcl
  generalize sr2lakrpT L n (sr2lakNs L n η N es) (·.sp) = SP at v3 v4 ⊢
  generalize (sr2lagND (sr2lakLay L n η N es) : ℤ) = nd at v4 ⊢
  generalize sr2lakrmM L.nb = M at hnp v3 v4 hcl hp ⊢
  generalize sr2lnkrqT L (sr2lakrmNp L.nb) (sr2lakrbSs L n η) (sr2lakrbL L n η) m CL KL N es = TQ
    at hQ ⊢
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hcl
  have hSPV : SP ≤ V := by rw [v3] at c1; exact_mod_cast c1
  have h17 : 17 ^ SP ≤ 17 ^ V := Nat.pow_le_pow_right (by norm_num) hSPV
  unfold sr2lakrvWp at hWp
  push_cast at hWp c3 c5
  have h17' : ((17 ^ SP : ℕ) : ℤ) ≤ (17 : ℤ) ^ V := by exact_mod_cast h17
  have h17p : (0 : ℤ) ≤ ((17 ^ SP : ℕ) : ℤ) := by exact_mod_cast Nat.zero_le _
  have h171 : (1 : ℤ) ≤ ((17 ^ SP : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have hSPV' : (SP : ℤ) ≤ V := by exact_mod_cast hSPV
  have t1 : (0 : ℤ) ≤ 2 ^ V * 2 ^ V * ((V : ℤ) + 1) * 17 ^ V := by positivity
  have t2 : (0 : ℤ) ≤ 10 * ((V : ℤ) + 1) ^ 2 := by positivity
  have t3 : (0 : ℤ) ≤ 2 ^ V * 2 ^ V * ((V : ℤ) + 1) := by positivity
  have t4 : (0 : ℤ) ≤ 17 ^ V := by positivity
  have hw17 : ((17 ^ SP + SP + 20 : ℕ) : ℤ) ≤ lim.word := by
    have : ((17 ^ SP + SP + 20 : ℕ) : ℤ) = ((17 ^ SP : ℕ) : ℤ) + SP + 20 := by push_cast; ring
    rw [this]; linarith
  have hBX : G (M + 22) * ((17 ^ SP : ℕ) : ℤ) ≤ 2 ^ V * 2 ^ V * ((V : ℤ) + 1) * 17 ^ V :=
    mul_le_mul c5 h17' h17p t3
  have hBX0 : 0 ≤ G (M + 22) * ((17 ^ SP : ℕ) : ℤ) := mul_nonneg c4 h17p
  have hB1 : G (M + 22) * 1 ≤ G (M + 22) * ((17 ^ SP : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_left h171 c4
  have hA : |G (M + 18) + G (M + 22) * ((17 ^ SP : ℕ) : ℤ)| ≤ lim.word ∧
      |G (M + 22) * ((17 ^ SP : ℕ) : ℤ)| ≤ lim.word ∧ |G (M + 18)| ≤ lim.word ∧
      |G (M + 22)| ≤ lim.word := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonneg hBX0]; linarith
    · rw [abs_of_nonneg c2]; linarith
    · rw [abs_of_nonneg c4]; linarith
  have hsp : PB + blk.length ≤ lim.space := by rw [hlen]; omega
  have H := sr2lakrx_meets (lim := lim) (P := P) (dp := dp) (M := M) hp hpw hm hQ (by omega)
    (SP := SP) (A := G (M + 18)) (B := G (M + 22)) (by rw [eg]; exact v3) (by rw [eg])
    (by rw [eg]) hw17 hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 hsp hsw (by omega)

  refine H.mono le_rfl fun r μ' h => ⟨?_, h.2⟩
  have e : G (M + 18) + G (M + 22) * ((17 ^ SP : ℕ) : ℤ) = nd := by
    rw [← v4]; push_cast; rfl
  rw [e] at h
  exact h.1

/-! ## 4. Polynomial bounds -/

/-- `f N ≤ A (N + 1)^e`. -/
def Sr2lakrvPB (f : ℕ → ℕ) : Prop := ∃ A e : ℕ, ∀ N, f N ≤ A * (N + 1) ^ e

theorem sr2lakrv_pb_mono {f g : ℕ → ℕ} (h : Sr2lakrvPB g) (hfg : ∀ N, f N ≤ g N) :
    Sr2lakrvPB f := by
  obtain ⟨A, e, h⟩ := h
  exact ⟨A, e, fun N => (hfg N).trans (h N)⟩

theorem sr2lakrv_pb_const (c : ℕ) : Sr2lakrvPB fun _ => c := ⟨c, 0, fun N => by simp⟩

theorem sr2lakrv_pb_id : Sr2lakrvPB fun N => N + 1 := ⟨1, 1, fun N => by simp⟩

theorem sr2lakrv_pb_log : Sr2lakrvPB fun N => Nat.log2 N + 1 :=
  sr2lakrv_pb_mono sr2lakrv_pb_id fun N => by have := Nat.log2_le_self N; omega

theorem sr2lakrv_pb_add {f g : ℕ → ℕ} (hf : Sr2lakrvPB f) (hg : Sr2lakrvPB g) :
    Sr2lakrvPB fun N => f N + g N := by
  obtain ⟨A, e, hf⟩ := hf
  obtain ⟨B, d, hg⟩ := hg
  refine ⟨A + B, e + d, fun N => ?_⟩
  have h1 : (N + 1) ^ e ≤ (N + 1) ^ (e + d) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (N + 1) ^ d ≤ (N + 1) ^ (e + d) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hf N; have := hg N
  have := Nat.mul_le_mul_left A h1; have := Nat.mul_le_mul_left B h2
  show f N + g N ≤ _
  rw [add_mul]; omega

theorem sr2lakrv_pb_mul {f g : ℕ → ℕ} (hf : Sr2lakrvPB f) (hg : Sr2lakrvPB g) :
    Sr2lakrvPB fun N => f N * g N := by
  obtain ⟨A, e, hf⟩ := hf
  obtain ⟨B, d, hg⟩ := hg
  refine ⟨A * B, e + d, fun N => ?_⟩
  calc f N * g N ≤ (A * (N + 1) ^ e) * (B * (N + 1) ^ d) := Nat.mul_le_mul (hf N) (hg N)
    _ = A * B * (N + 1) ^ (e + d) := by rw [pow_add]; ring

theorem sr2lakrv_pb_pow {f : ℕ → ℕ} (hf : Sr2lakrvPB f) (k : ℕ) :
    Sr2lakrvPB fun N => f N ^ k := by
  induction k with
  | zero => simpa using sr2lakrv_pb_const 1
  | succ k ih => simpa [pow_succ] using sr2lakrv_pb_mul ih hf

theorem sr2lakrv_two_pow_log (a N : ℕ) : 2 ^ (a * (Nat.log2 N + 1)) ≤ 2 ^ a * (N + 1) ^ a := by
  have h : 2 ^ Nat.log2 N ≤ N + 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · exact (Nat.log2_self_le (by omega)).trans (by omega)
  rw [← mul_pow, mul_comm a, pow_mul, pow_succ]
  exact Nat.pow_le_pow_left (by rw [mul_comm]; exact Nat.mul_le_mul_left 2 h) _

theorem sr2lakrv_pb_exp (a : ℕ) : Sr2lakrvPB fun N => 2 ^ (a * (Nat.log2 N + 1)) :=
  ⟨2 ^ a, a, fun N => sr2lakrv_two_pow_log a N⟩

/-- `V(N) = a (log₂ N + 1)`. -/
theorem sr2lakrv_V_eq (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) :
    sr2lakrvV L n η N = L.nb * sr2lakrvBc L n η * sr2lakrvWm L n * (Nat.log2 N + 1) := by
  unfold sr2lakrvV sr2lakrvB; ring

/-- The machine word is polynomial. -/
theorem sr2lakrv_veng_pb (L : Sr2LaySpec) (n : ℕ) (η : ℚ) :
    Sr2lakrvPB (sr2lakrvVeng L n η) := by
  obtain ⟨a, hVe⟩ : ∃ a, ∀ N, sr2lakrvV L n η N = a * (Nat.log2 N + 1) :=
    ⟨_, sr2lakrv_V_eq L n η⟩
  have hV : Sr2lakrvPB fun N => sr2lakrvV L n η N :=
    sr2lakrv_pb_mono (sr2lakrv_pb_mul (sr2lakrv_pb_const a) sr2lakrv_pb_log)
      fun N => le_of_eq (hVe N)
  have hB : Sr2lakrvPB fun N => sr2lakrvB (sr2lakrvBc L n η) N := by
    unfold sr2lakrvB
    exact sr2lakrv_pb_mul (sr2lakrv_pb_const _) sr2lakrv_pb_log
  have h2 : Sr2lakrvPB fun N => 2 ^ sr2lakrvV L n η N :=
    sr2lakrv_pb_mono (sr2lakrv_pb_exp a) fun N => le_of_eq (by rw [hVe N])
  have h17 : Sr2lakrvPB fun N => 17 ^ sr2lakrvV L n η N := by
    refine sr2lakrv_pb_mono (sr2lakrv_pb_exp (5 * a)) fun N => ?_
    rw [hVe N, show 5 * a * (Nat.log2 N + 1) = 5 * (a * (Nat.log2 N + 1)) by ring]
    generalize a * (Nat.log2 N + 1) = x
    rw [pow_mul]
    exact Nat.pow_le_pow_left (show 17 ≤ 2 ^ 5 by norm_num) _
  have hV1 := sr2lakrv_pb_add hV (sr2lakrv_pb_const 1)
  have hall := sr2lakrv_pb_add
    (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add
      (sr2lakrv_pb_mul (sr2lakrv_pb_mul h2 h2) hV1)
      (sr2lakrv_pb_mul (sr2lakrv_pb_const 9) (sr2lakrv_pb_pow hV1 2)))
      (sr2lakrv_pb_const (2 ^ L.nb + sr2lakrvR L n + 2 ^ L.nb + (sr2lnkhCap η + 2) ^ 3 +
        sr2lakrvWm L n + 10 + 20)))
      hB) (sr2lakrv_pb_mul (sr2lakrv_pb_const 3) hV))
      (sr2lakrv_pb_mul (sr2lakrv_pb_const 10) (sr2lakrv_pb_pow hV1 2)))
    (sr2lakrv_pb_add (sr2lakrv_pb_mul (sr2lakrv_pb_mul (sr2lakrv_pb_mul h2 h2) hV1) h17) h17)
  refine sr2lakrv_pb_mono hall fun N => le_of_eq ?_
  have e : L.nb * sr2lakrvB (sr2lakrvBc L n η) N * sr2lakrvWm L n = sr2lakrvV L n η N := rfl
  unfold sr2lakrvVeng sr2lakrsW
  rw [e]
  generalize sr2lakrvV L n η N = V
  unfold sr2lakrvWp
  ring

theorem sr2lakrv_getD_le_prod (ps : List ℕ) (i : ℕ) :
    ps.getD i 0 + 1 ≤ (ps.map (· + 1)).prod := by
  induction ps generalizing i with
  | nil => simp
  | cons q ps ih =>
    have hpos : 1 ≤ (ps.map (· + 1)).prod := List.one_le_prod_of_one_le (by simp)
    cases i with
    | zero => simp only [List.getD_cons_zero, List.map_cons, List.prod_cons]; nlinarith
    | succ i =>
      simp only [List.getD_cons_succ, List.map_cons, List.prod_cons]
      have := ih i; nlinarith

/-- A need that only reads its first parameter, with polynomial fields, is polynomial. -/
theorem sr2lakrv_polyNeedN {need : List ℕ → Need} {f : ℕ → Need}
    (he : ∀ ps, need ps = f (ps.getD 0 0)) (hw : Sr2lakrvPB fun N => (f N).word)
    (hc : Sr2lakrvPB fun N => (f N).cells) (hd : Sr2lakrvPB fun N => (f N).depth) :
    PolyNeedN need := by
  obtain ⟨A, e, h⟩ := sr2lakrv_pb_add (sr2lakrv_pb_add hw hc) hd
  refine ⟨A, e, fun ps => ?_⟩
  have hA : A ≤ 2 ^ A := Nat.lt_two_pow_self.le
  have hX := sr2lakrv_getD_le_prod ps 0
  have hp : (ps.getD 0 0 + 1) ^ e ≤ (ps.map (· + 1)).prod ^ e := Nat.pow_le_pow_left hX e
  have h1 := h (ps.getD 0 0)
  simp only at h1
  have h2 := Nat.mul_le_mul_left A hp
  have h3 := Nat.mul_le_mul_right ((ps.map (· + 1)).prod ^ e) hA
  rw [he]
  simp only [polyBound]
  refine ⟨by omega, by omega, by omega⟩

theorem sr2lakrv_pb_of_poly {need : List ℕ → Need} (h : PolyNeedN need) :
    (Sr2lakrvPB fun N => (need [N]).word) ∧ (Sr2lakrvPB fun N => (need [N]).cells) ∧
      (Sr2lakrvPB fun N => (need [N]).depth) := by
  obtain ⟨s, k, h⟩ := h
  have e : ∀ N, polyBound s k [N] = 2 ^ s * (N + 1) ^ k := fun N => by simp [polyBound]
  exact ⟨⟨2 ^ s, k, fun N => (e N) ▸ (h [N]).1⟩, ⟨2 ^ s, k, fun N => (e N) ▸ (h [N]).2.1⟩,
    ⟨2 ^ s, k, fun N => (e N) ▸ (h [N]).2.2⟩⟩

/-- The word bound of a list of forms with `≤ nb` coefficients is polynomial in `U`. -/
theorem sr2lakrv_wl_le (ss : List Sr2lvkdrLS) (nb : ℕ) (hlen : ∀ s ∈ ss, s.c.length ≤ nb)
    {U : ℕ} (hU : 1 ≤ U) :
    sr2lnkrqWl ss U ≤ (ss.map fun s => 4 * (sr2lvkdrAbs s.as + 1) * (s.pa + s.qa + s.Dd + 1)).sum *
      U ^ (nb + 1) := by
  unfold sr2lnkrqWl
  rw [← List.sum_map_mul_right]
  refine List.sum_le_sum fun s hs => ?_
  unfold Sr2lvkdrLS.W
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hU (by have := hlen s hs; omega))

/-- **The need of the affine param procedure is polynomial.** -/
theorem sr2lakrv_need_poly {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) {η : ℚ} (hη : 0 ≤ η) (KL : ℕ) {needL : List ℕ → Need}
    (hpl : PolyNeedN needL) : PolyNeedN (sr2lakrvNeed L n η KL needL) := by
  have hs := sr2lakrb_shape hk hL n hη
  obtain ⟨pw, pc, pd⟩ := sr2lakrv_pb_of_poly hpl
  set ss := sr2lakrbSs L n η
  set Cw := (ss.map fun s => 4 * (sr2lvkdrAbs s.as + 1) * (s.pa + s.qa + s.Dd + 1)).sum
  have hU : Sr2lakrvPB fun N => sr2lvkdqU KL N := by
    refine sr2lakrv_pb_mono (sr2lakrv_pb_pow (sr2lakrv_pb_mul (sr2lakrv_pb_const 2)
      sr2lakrv_pb_id) (KL + 1)) fun N => ?_
    unfold sr2lvkdqU
    exact Nat.pow_le_pow_left (by omega) _
  have hWl : Sr2lakrvPB fun N => sr2lnkrqWl ss (sr2lvkdqU KL N) :=
    sr2lakrv_pb_mono (sr2lakrv_pb_mul (sr2lakrv_pb_const Cw) (sr2lakrv_pb_pow hU (L.nb + 1)))
      fun N => sr2lakrv_wl_le ss L.nb hs.len (Nat.one_le_pow _ _ (by omega))
  refine sr2lakrv_polyNeedN (f := fun N => sr2lakrvNeed L n η KL needL [N]) (fun ps => rfl) ?_ ?_ ?_
  · exact sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add pw hWl)
      (sr2lakrv_veng_pb L n η)) (sr2lakrv_pb_mul (sr2lakrv_pb_const 2)
        (sr2lakrv_pb_mono (f := fun N => N) sr2lakrv_pb_id fun N => by omega)))
      (sr2lakrv_pb_const 2)
  · exact sr2lakrv_pb_add (sr2lakrv_pb_const _) pc
  · exact sr2lakrv_pb_add (sr2lakrv_pb_add pd (sr2lakrv_pb_const 1)) (sr2lakrv_pb_const 1)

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
# W16(a) affine kind, piece C sizes: the tuple count (`ModSr2LayAffineKindRecipeSzTupCnt`)

Prefix `sr2lakzv`. The tuple list `sr2lagTups φ` of the affine labelling has at most
`NTb · 2^{FT + OT}` entries, `NTb = (labS labT 17^dX 17^dZ) · (labS labT)` (`sr2lakzv_tups_len`).
At the recipe layout (`8 ≤ b_w σ`, `0 < η ≤ ηmax`) the crossing factor is
`2^{FT+OT} ≤ sr2lcPow C K N (mix tgt + (η/δ) Σ_j |R_j|)` (`sr2lakzv_cross_pow`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

/-! ## 1. The tuple list -/

section List

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2lakzv_sig_le (τ : Sr2lagTb) : sr2lagSig φ τ ≤ lay.FT + lay.OT := by
  unfold sr2lagSig sr2lagCrF sr2lagCrO
  have h1 := List.length_filter_le (fun k => sr2lagIsSrcF (lay := lay)
    (sr2lagSrcF φ τ ((sr2lagPos lay true false).getD k (0, 0, 0)))) (List.range lay.FT)
  have h2 := List.length_filter_le (fun k => sr2lagIsSrcO (lay := lay)
    (sr2lagSrcO φ τ ((sr2lagPos lay false false).getD k (0, 0, 0)))) (List.range lay.OT)
  simp only [List.length_range] at h1 h2
  omega

/-- **The tuple count** `|tups| ≤ NTb · 2^{FT + OT}`. -/
theorem sr2lakzv_tups_len : (sr2lagTups φ).length ≤ sr2lagNTb lay * 2 ^ (lay.FT + lay.OT) := by
  unfold sr2lagTups
  rw [List.length_flatMap]
  have h : ∀ c ∈ List.range (sr2lagNTb lay),
      (if sr2lagTbOK (sr2lagTbOf lay c) then
        (List.range (2 ^ sr2lagSig φ (sr2lagTbOf lay c))).map fun z => (c, z) else []).length ≤
        2 ^ (lay.FT + lay.OT) := by
    intro c _
    split_ifs
    · simp only [List.length_map, List.length_range]
      exact Nat.pow_le_pow_right (by norm_num) (sr2lakzv_sig_le φ _)
    · simp
  calc ((List.range (sr2lagNTb lay)).map fun c => (if sr2lagTbOK (sr2lagTbOf lay c) then
        (List.range (2 ^ sr2lagSig φ (sr2lagTbOf lay c))).map fun z => (c, z) else []).length).sum
      ≤ ((List.range (sr2lagNTb lay)).map fun _ => 2 ^ (lay.FT + lay.OT)).sum :=
        List.sum_le_sum (fun c hc => h c hc)
    _ = _ := by simp

/-- `NTb = KEY · (labS · labT)`. -/
theorem sr2lakzv_NTb_eq : sr2lagNTb lay =
    (lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ) * (lay.labS * lay.labT) := by
  unfold sr2lagNTb; ring

end List

/-! ## 2. The crossing factor `2^{FT + OT}` at the recipe layout -/

section Pow

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- Target and source rates of an affine block are nonnegative (`b_w > 0`). -/
theorem sr2lakzv_tgt_nonneg (hbw : 0 < sr2lakBw L n) (j : Fin L.nb) :
    0 ≤ sr2lakoTgt (L.blk j) ∧ 0 ≤ sr2stCrossCap (L.blk j) := by
  obtain ⟨h1, h2⟩ := sr2lakrt_sec hk hL n j
  have hb : (0 : ℚ) < sr2lakBw L n := by exact_mod_cast hbw
  have c1 : (0 : ℚ) ≤ (((sr2lakTy L n j).fT + (sr2lakTy L n j).oT : ℕ) : ℚ) := Nat.cast_nonneg _
  have c2 : (0 : ℚ) ≤ (((sr2lakTy L n j).fS + (sr2lakTy L n j).oS : ℕ) : ℚ) := Nat.cast_nonneg _
  rw [h1] at c1; rw [h2] at c2
  exact ⟨(mul_nonneg_iff_of_pos_left hb).1 c1, (mul_nonneg_iff_of_pos_left hb).1 c2⟩

include hk hL in
/-- Per affine block: `t + tgt + σ ≤ R` (row fit), `σ ≤ t`, and `tgt ≤ |R|`. -/
theorem sr2lakzv_tgt_le (hbw : 0 < sr2lakBw L n) (j : Fin L.nb) :
    (L.pop j 0).t + sr2lakoTgt (L.blk j) + sr2LSlack ≤ (L.blk j).s.R ∧
      sr2LSlack ≤ (L.pop j 0).t ∧ sr2lakoTgt (L.blk j) ≤ |(L.blk j).s.R| := by
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hA := sr2la_affOK_of_blockOK (hL.blk j) hr
  have ht := (sr2lakrk_pop hk hL j hr (p := 0) (by norm_num)).2
  have htg : sr2lakoTgt (L.blk j) =
      (sr2LEvalF a pw.1).target + (sr2LEvalO a pw.1 pw.2).target := by
    unfold sr2lakoTgt; rw [hr]
  have h1 := hA.rowFit
  have h2 := hA.t_pos
  have hσ := sr2LSlack_pos
  have h0 := (sr2lakzv_tgt_nonneg hk hL n hbw j).1
  have hR := le_abs_self (L.blk j).s.R
  rw [ht, htg] at *
  refine ⟨by linarith, h2, by linarith⟩

theorem sr2lakzv_absR_le (L : Sr2LaySpec) (j : Fin L.nb) :
    |(L.blk j).s.R| ≤ ∑ i, |(L.blk i).s.R| :=
  Finset.single_le_sum (f := fun i => |(L.blk i).s.R|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)

include hk hL in
/-- **The crossing factor**: `2^{FT + OT} ≤ sr2lcPow C K N (mix tgt + (η/δ) Σ_j |R_j|)`. -/
theorem sr2lakzv_cross_pow (hbw : 0 < sr2lakBw L n) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) (K : ℕ) :
    (((2 ^ ((sr2lakLay L n η N es).FT + (sr2lakLay L n η N es).OT) : ℕ)) : ℝ) ≤
      sr2lcPow ((2 : ℝ) ^ ((2 * ∑ i, |(L.blk i).s.R| : ℚ) : ℝ) *
          (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2lakoTgt (L.blk j) : ℚ) : ℝ))) K N
        (L.mix (es.map (srExchRate N)) (fun j => sr2lakoTgt (L.blk j)) +
          η / sr2lnksDel L * ∑ i, |(L.blk i).s.R|) := by
  have hg0 : ∀ j, 0 ≤ sr2lakoTgt (L.blk j) := fun j => (sr2lakzv_tgt_nonneg hk hL n hbw j).1
  have hg1 : ∀ j, sr2lakoTgt (L.blk j) ≤ ∑ i, |(L.blk i).s.R| :=
    fun j => (sr2lakzv_tgt_le hk hL n hbw j).2.2.trans (sr2lakzv_absR_le L j)
  have hP := sr2lakrk_powG hk hL n hη hηm hN hdom (fun j => sr2lakoTgt (L.blk j)) hg0 hg1 K
  have eT : (sr2lakLay L n η N es).FT + (sr2lakLay L n η N es).OT =
      ∑ j : Fin L.nb, sr2lakNs L n η N es j * ((sr2lakTy L n j).fT + (sr2lakTy L n j).oT) := by
    show (sr2lakLay L n η N es).tot (·.fT) + (sr2lakLay L n η N es).tot (·.oT) = _
    rw [sr2lakrt_tot_add, sr2lakrt_tot]
  have hE : ((((2 ^ ((sr2lakLay L n η N es).FT + (sr2lakLay L n η N es).OT) : ℕ)) : ℝ)) =
      (2 : ℝ) ^ (∑ j, (sr2lakNs L n η N es j : ℝ) *
        ((sr2lakBw L n : ℝ) * ((sr2lakoTgt (L.blk j) : ℚ) : ℝ))) := by
    rw [eT, Nat.cast_pow, ← Real.rpow_natCast]
    congr 1
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := (sr2lakrt_sec hk hL n j).1
    have h' : ((((sr2lakTy L n j).fT + (sr2lakTy L n j).oT : ℕ) : ℚ) : ℝ) =
        (((sr2lakBw L n * sr2lakoTgt (L.blk j) : ℚ)) : ℝ) := by rw [h]
    push_cast at h'
    rw [h']
  rw [hE]
  refine hP.trans (sr2lcPow_mono (by positivity) K hN ?_)
  obtain ⟨hq0, -⟩ := sr2lakrk_q hk hL hη hηm
  have hlam := hL.lam_nonneg _ hdom
  have hm := sr2lakrt_mix_le hlam (hL.lam_sum _ hdom) _ hg0
  have hS : ∑ j, sr2lakoTgt (L.blk j) ≤ ∑ i, |(L.blk i).s.R| :=
    Finset.sum_le_sum fun j _ => (sr2lakzv_tgt_le hk hL n hbw j).2.2
  have := mul_le_mul_of_nonneg_left (hm.trans hS) hq0
  linarith

end Pow

end APSPResearch.Modular.SharedRows

end
end

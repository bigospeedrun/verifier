module

public import Submission.M124
public import Submission.M127
public import Submission.M131
public import Submission.M132
public import Submission.M133
public import Submission.M135
public import Submission.M139
public meta import Submission.M3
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
# Nested kind RAM, edge writer: the tag table (`ModSr2LayNestedKindRamEdTt`)

Prefix `sr2lnkrtEdTt`. Item 3 (first half) of the Ed plan: the tag table
`ν (TT + 2x) = lamOf x`, `ν (TT + 2x + 1) = famIx (lamOf x)` for `x < nTag`.
* `sr2lnkrtEdTtLE`: the tag word `lamOf x` of the tag index `x` (level `lx`): the FT-digits of
  `x` re-encoded in the pool family FA, fields `q ≥ 2` zero (**`Sr2lnkrexG.sr2lnkrtEdTt_lam`**);
  the bridge **`sr2lnkrtEdTt_lam_eq`** gives `sr2lnkrtEdEnLamOf`.
* `sr2lnkrtEdTtVE`: the table value of row `r` (args `[r, x, cnt, v, j, C, PB]`, the staging
  prefix `sr2lnkrtEdSgPre`): `lamOf (r / 2)` for even `r`, its family index for odd `r`
  (**`Sr2lnkrexG.sr2lnkrtEdTt_V`**); `sr2lnkrtEdTtAE` the address `TT + r` (context cell 16).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- `i ↦ (i / 5)·2 + i % 5` (`i` at level `l`, environment length `ℓ`). -/
def sr2lnkrtEdTtI52 (ℓ l : ℕ) : Sr2lnkrexE :=
  add (mul (Sr2lnkrexE.div (v l) (c 5)) (c 2)) (sr2lnkrexmMd ℓ (v l) (c 5))

/-- **The tag word of the tag index at level `lx`** (environment length `ℓ`). -/
def sr2lnkrtEdTtLE (FT FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ℓ lx : ℕ) : Sr2lnkrexE :=
  sr2lnkrexeEnc FA Λ ℓ (Sr2lnkrexE.lt (sr2lnkrexmMd (ℓ + 1) (v ℓ) (c 5)) (c 2)
    (sr2lnkrexrDigL FT Λ (ℓ + 1) (v lx) (sr2lnkrtEdTtI52 (ℓ + 2) ℓ)) (c 0))

/-- The flat tag word. -/
abbrev sr2lnkrtEdTtL (FT FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (t Kc : ℕ) (ks : ℕ → ℕ) (x : ℕ) :
    ℕ :=
  sr2itEncS (FA.bs Λ t Kc ks) fun i =>
    (if i % 5 < 2 then incSplitDigit (FT.bs Λ t Kc ks) x (i / 5 * 2 + i % 5) else 0) %
      (FA.bs Λ t Kc ks).getD i 1

/-- The time of the tag word. -/
def sr2lnkrtEdTtLT (nA nT lA lT wm X _PA PT : ℕ) : ℕ :=
  sr2lnkrexeTE nA lA wm (2 ^ wm) (1500 + 60 * nA + sr2lnkrexeTDL X PT nT lT wm)

section Geo

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) (t : ℕ)

theorem sr2lnkrtEdTt_lam_eq (x : ℕ) :
    sr2lnkrtEdEnLamOf Γ t Y x = sr2itEncS (sr2lnkrtEdStBA (Γ := Γ) t) fun i =>
      (if i % 5 < 2 then incSplitDigit (sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Y.rT) x
        (i / 5 * 2 + i % 5) else 0) % (sr2lnkrtEdStBA (Γ := Γ) t).getD i 1 := by
  unfold sr2lnkrtEdEnLamOf sr2lnklEnc
  refine sr2itEncS_congr _ fun j hj => ?_
  rw [sr2lnkl_bs_len] at hj
  rw [sr2lnkl_bs_getD_pos _ hj]
  beta_reduce
  by_cases h : j % 5 < 2
  · have hj2 : j / 5 * 2 + j % 5 < t * sr2lnklG ent * Γ.Kc * 2 := by
      have : j / 5 < t * sr2lnklG ent * Γ.Kc := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]; exact hj
      omega
    rw [if_pos (by omega : j % 5 ≤ 1), if_pos h]
    unfold sr2lnklFld
    have e := sr2lnkrtEdSt_ix (t := t) (G := sr2lnklG ent) (Kc := Γ.Kc) (nk := 2) hj2 2
    have e1 : (j / 5 * 2 + j % 5) / 2 = j / 5 := by omega
    have e2 : (j / 5 * 2 + j % 5) % 2 = j % 5 := by omega
    rw [e1, e2] at e
    rw [e]
  · rw [if_neg (by omega : ¬ j % 5 ≤ 1), if_neg h]

end Geo

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lnkrtEdTt_i52 {env : List ℕ} {ℓ l i : ℕ} (hℓ : env.length = ℓ) (hl : l < ℓ)
    (vi : env.getD l 0 = i) (hW : ((5 * i + 8 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdTtI52 ℓ l) env (i / 5 * 2 + i % 5) (400 + 30 * i) := by
  have hWn : ∀ a : ℕ, a ≤ 5 * i + 8 → (a : ℤ) ≤ W := fun a ha =>
    le_trans (by exact_mod_cast ha) hW
  have g1 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (hℓ ▸ hl) vi (hWn i (by omega))
  have g2 : Sr2lnkrexG W S PB D ν (.c 2) env 2 10 := c (hWn 2 (by omega))
  have g5' : Sr2lnkrexG W S PB D ν (.c 5) (env ++ [i]) 5 10 := c (hWn 5 (by omega))
  have g5 : Sr2lnkrexG W S PB D ν (.c 5) env 5 10 := c (hWn 5 (by omega))
  have gd := div g1 g5 (by norm_num) (hWn _ (by omega))
  have gm := mul gd g2 (hWn _ (by omega))
  have gr := md hℓ g1 g5' (by norm_num) (hWn _ (by omega))
  have ga := add gm gr (hWn _ (by omega))
  exact ga.mono (by unfold srDivNatSteps; omega)

set_option maxHeartbeats 4000000 in
/-- **The tag word of a tag index**, flat form (see `sr2lnkrtEdTt_lam_eq`). -/
theorem sr2lnkrtEdTt_lam {FT FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} (hT : FT.nk = 2)
    (hA : FA.nk = 5) {env : List ℕ} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks)
    {ℓ lx x X wm : ℕ} (hℓ : env.length = ℓ) (hlx : lx < ℓ) (vx : env.getD lx 0 = x)
    (hxX : x ≤ X) (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm)
    (hW : ((16 * sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t FA.wl.length
      FT.wl.length wm (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod X : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdTtLE FT FA Λ ℓ lx) env (sr2lnkrtEdTtL FT FA Λ t Kc ks x)
      (sr2lnkrtEdTtLT (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) FA.wl.length FT.wl.length wm X
        (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod) := by
  obtain ⟨nkT, wlT⟩ := FT
  obtain ⟨nkA, wlA⟩ := FA
  obtain rfl : nkT = 2 := hT
  obtain rfl : nkA = 5 := hA
  dsimp only at hW hwA hwT ⊢
  have hWn : ∀ y : ℕ, y ≤ 16 * sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t
      wlA.length wlT.length wm (Sr2lnkrexrF.bs ⟨5, wlA⟩ Λ t Kc ks).prod
      (Sr2lnkrexrF.bs ⟨2, wlT⟩ Λ t Kc ks).prod X → (y : ℤ) ≤ W :=
    fun y hy => le_trans (by exact_mod_cast hy) hW
  have oneT := sr2lnkrexe_bs_one (F := ⟨2, wlT⟩) (Λ := Λ) t Kc ks
  have hv : ∀ i < t * Λ.G * Kc * 5,
      Sr2lnkrexG W S PB D ν (Sr2lnkrexE.lt (sr2lnkrexmMd (ℓ + 1) (.v ℓ) (.c 5)) (.c 2)
          (sr2lnkrexrDigL ⟨2, wlT⟩ Λ (ℓ + 1) (.v lx) (sr2lnkrtEdTtI52 (ℓ + 2) ℓ)) (.c 0))
        (env ++ [i])
        (if i % 5 < 2 then incSplitDigit (Sr2lnkrexrF.bs ⟨2, wlT⟩ Λ t Kc ks) x (i / 5 * 2 + i % 5)
          else 0)
        (1500 + 60 * (t * Λ.G * Kc * 5) + sr2lnkrexeTDL X (Sr2lnkrexrF.bs ⟨2, wlT⟩ Λ t Kc ks).prod
          (t * Λ.G * Kc * 2) wlT.length wm) := fun i hi => by
    have l1 : (env ++ [i]).length = ℓ + 1 := by simp [hℓ]
    have gi := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [i]) (k := ℓ)
      (by omega) (sr2lnkrexr_getD_last _ _ _ hℓ.symm) (hWn i (by unfold sr2lnkrtEdStM; omega))
    have g5 : Sr2lnkrexG W S PB D ν (.c 5) (env ++ [i] ++ [i]) 5 10 :=
      c (hWn 5 (by unfold sr2lnkrtEdStM; omega))
    have g2 : Sr2lnkrexG W S PB D ν (.c 2) (env ++ [i]) 2 10 :=
      c (hWn 2 (by unfold sr2lnkrtEdStM; omega))
    have g0 : Sr2lnkrexG W S PB D ν (.c 0) (env ++ [i]) 0 10 := c (hWn 0 (by omega))
    have gm := md l1 gi g5 (by norm_num) (hWn _ (by unfold sr2lnkrtEdStM; omega))
    have gl := lt gm g2 (vq := 0)
      (tp := 450 + 30 * (t * Λ.G * Kc * 5) + sr2lnkrexeTDL X
        (Sr2lnkrexrF.bs ⟨2, wlT⟩ Λ t Kc ks).prod (t * Λ.G * Kc * 2) wlT.length wm)
      (tq := 450 + 30 * (t * Λ.G * Kc * 5) + sr2lnkrexeTDL X
        (Sr2lnkrexrF.bs ⟨2, wlT⟩ Λ t Kc ks).prod (t * Λ.G * Kc * 2) wlT.length wm)
      (fun h5 => by
        have gx := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [i])
          (k := lx) (by omega) (by rw [sr2lnkrexm_getD_left _ (by omega), vx])
          (hWn x (by unfold sr2lnkrtEdStM; omega))
        have gj := sr2lnkrtEdTt_i52 (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
          (env := env ++ [i] ++ [x]) (ℓ := ℓ + 2) (l := ℓ) (i := i) (by simp [hℓ]) (by omega)
          (by rw [sr2lnkrexm_getD_left _ (by simp; omega)]
              exact sr2lnkrexr_getD_last _ _ _ hℓ.symm)
          (hWn _ (by unfold sr2lnkrtEdStM; omega))
        have hin : i / 5 * 2 + i % 5 < t * Λ.G * Kc * 2 := by
          have : i / 5 < t * Λ.G * Kc := by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; exact hi
          omega
        have hd := rDigL (F := ⟨2, wlT⟩) (X := X) (H.app [i]) l1 gx gj hxX
          (by dsimp only; exact hin) hwT (hWn _ (by dsimp only; unfold sr2lnkrtEdStM; omega))
        dsimp only at hd
        exact hd.mono (by omega))
      (fun _ => g0.mono (by omega))
    rw [max_self] at gl
    exact gl.mono (by unfold srDivNatSteps; have := Nat.div_le_self i 5; omega)
  have hvV : ∀ i < t * Λ.G * Kc * 5,
      (if i % 5 < 2 then incSplitDigit (Sr2lnkrexrF.bs ⟨2, wlT⟩ Λ t Kc ks) x (i / 5 * 2 + i % 5)
        else 0) ≤ 2 ^ wm := fun i _ => by
    split_ifs
    · exact sr2lnkrtEdSt_dig_wm (F := ⟨2, wlT⟩) hwT t Kc ks x _
    · exact Nat.zero_le _
  exact rEnc (F := ⟨5, wlA⟩) (Λ := Λ) H hℓ hv hvV hwA (hWn _ (by
    dsimp only; unfold sr2lnkrtEdStM sr2lnkrexrB; omega))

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
# Nested kind RAM, edge writer: the tag table values (`ModSr2LayNestedKindRamEdTv`)

Prefix `sr2lnkrtEdTv`. The value expression `sr2lnkrtEdTvE` of the tag table fill
(args `[r, x, cnt, v, j, C, PB]`, the staging prefix `sr2lnkrtEdSgPre`): row `r < 2·nTag` holds
`lamOf (r / 2)` for even `r` and `famIx (lamOf (r / 2))` for odd `r`
(**`Sr2lnkrexG.sr2lnkrtEdTv`**); the address `sr2lnkrtEdTvAE` is `TT + r` (context cell 16,
**`Sr2lnkrexG.sr2lnkrtEdTv_A`**).
-/

namespace APSPResearch.Modular.SharedRows

/-- The tag table value of row `r`. -/
def sr2lnkrtEdTvE (HY : List ℕ) (FT FA FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (mo : ℕ) :
    Sr2lnkrexE :=
  sr2lnkrtEdSgPre mo (.lett (sr2lnkrexmLdiv 14 (.v 0) (.c 2)) (.lett (sr2lnkrtEdTtLE FT FA Λ 15 14)
    (.eq (.sub (.v 0) (.mul (.c 2) (.v 14))) (.c 0) (.v 15) (sr2lnkrtEdStFxE FF FA HY Λ 16 15))))

/-- The tag table address `TT + r`. -/
def sr2lnkrtEdTvAE : Sr2lnkrexE := .add (sr2lnkrtEdSgRd 5 16) (.v 0)

/-- The tag table value. -/
def sr2lnkrtEdTvV (HY : List ℕ) (FT FA FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (t Kc : ℕ)
    (ks : ℕ → ℕ) (r : ℕ) : ℕ :=
  if r % 2 = 0 then sr2lnkrtEdTtL FT FA Λ t Kc ks (r / 2)
  else sr2lnkrtEdSvFx FF FA HY Λ t Kc ks (sr2lnkrtEdTtL FT FA Λ t Kc ks (r / 2))

/-- **The facts of one tag table call.** -/
structure Sr2lnkrtEdTvH (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ) (HY : List ℕ) (FT FA FF : Sr2lnkrexrF)
    (Λ : Sr2lnkrexrL) (mo C P t Kc FR nT nF nB : ℕ) (ks : ℕ → ℕ) (X wm M : ℕ) : Prop where
  pre : Sr2lnkrtEdSgPH W S PB D ν mo C P t Kc FR nT nF nB M
  lP : Λ.lP = 7
  lt : Λ.lt = 8
  lK : Λ.lK = 9
  hks : ∀ g < Λ.G, ν (P + (Λ.kOff + g)) = ks g
  kS : P + Λ.kOff + Λ.G ≤ S
  Kc0 : 0 < Kc
  ksle : ∀ g < Λ.G, ks g ≤ Kc
  nkT : FT.nk = 2
  nkA : FA.nk = 5
  nkF : FF.nk = 2
  wT : ∀ y ∈ FT.wl, y ≤ wm
  wA : ∀ y ∈ FA.wl, y ≤ wm
  wFF : ∀ y ∈ FF.wl, y ≤ wm
  wY : ∀ y ∈ HY, y ≤ wm
  WL : ((16 * sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t FA.wl.length
      FT.wl.length wm (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod X : ℕ) : ℤ) ≤ W
  WFx : ((16 * (sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t FA.wl.length
    FF.wl.length wm (FA.bs Λ t Kc ks).prod (FF.bs Λ t Kc ks).prod X + HY.length) : ℕ) : ℤ) ≤ W
  LX : ∀ x < nT, sr2lnkrtEdTtL FT FA Λ t Kc ks x ≤ X
  nX : nT ≤ X
  hM : 16 * (2 * nT + 4) ≤ M
  XM : X ≤ M

/-- The time of one tag table value. -/
def sr2lnkrtEdTvT (TL TF nT : ℕ) : ℕ := TL + TF + sr2lnkrexmLdT (2 * nT) 2 + 1000

theorem sr2lnkrtEdTv_ldT_mono {x x' y : ℕ} (h : x ≤ x') :
    sr2lnkrexmLdT x y ≤ sr2lnkrexmLdT x' y := sr2lnkrexm_ldT_mono h le_rfl

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 8000000 in
/-- **The tag table value.** -/
theorem sr2lnkrtEdTv {HY : List ℕ} {FT FA FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL}
    {mo C P t Kc FR nT nF nB : ℕ} {ks : ℕ → ℕ} {X wm M : ℕ}
    (H : Sr2lnkrtEdTvH W S PB D ν HY FT FA FF Λ mo C P t Kc FR nT nF nB ks X wm M)
    {env : List ℕ} {r : ℕ} (hl : env.length = 7) (h0 : env.getD 0 0 = r)
    (h5 : env.getD 5 0 = C) (hr : r < 2 * nT) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdTvE HY FT FA FF Λ mo) env
      (sr2lnkrtEdTvV HY FT FA FF Λ t Kc ks r)
      (sr2lnkrtEdTvT
        (sr2lnkrtEdTtLT (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) FA.wl.length FT.wl.length wm X
          (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod)
        (sr2lnkrtEdStFxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FF.wl.length wm X
          (FA.bs Λ t Kc ks).prod HY.length) nT) := by
  have pre := H.pre
  have hWn : ∀ x : ℕ, x ≤ M → (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) pre.MW
  have hM := H.hM
  unfold sr2lnkrtEdTvT
  refine (sr2lnkrtEdSg_pre pre hl h5 ?_).mono (le_refl _)
  set e7 := env ++ [P, t, Kc, FR, nT, nF, nB] with he7
  have he7l : e7.length = 14 := by simp [he7, hl]
  have R : ∀ (xs : List ℕ) (k : ℕ) {y : ℕ}, k < xs.length → xs.getD k 0 = y →
      7 + k < (env ++ xs).length ∧ (env ++ xs).getD (7 + k) 0 = y := fun xs k y hk hy =>
    ⟨by simp [hl]; omega, by rw [sr2lnkrtEdSv_gd xs hl, hy]⟩
  have RH : ∀ xs : List ℕ, Sr2lnkrexrH Λ W S PB D ν (e7 ++ xs) P t Kc ks := fun xs =>
    { lP := by rw [H.lP]; simp only [he7, List.length_append, hl, List.length_cons, List.length_nil]; omega
      lt := by rw [H.lt]; simp only [he7, List.length_append, hl, List.length_cons, List.length_nil]; omega
      lK := by rw [H.lK]; simp only [he7, List.length_append, hl, List.length_cons, List.length_nil]; omega
      vP := by rw [H.lP, he7, List.append_assoc]; exact (R _ 0 (by simp) rfl).2
      vt := by rw [H.lt, he7, List.append_assoc]; exact (R _ 1 (by simp) rfl).2
      vK := by rw [H.lK, he7, List.append_assoc]; exact (R _ 2 (by simp) rfl).2
      hks := H.hks
      kS := H.kS
      kB := pre.Pout
      Kc0 := H.Kc0
      ksle := H.ksle
      SW := pre.SW }
  have up : ∀ {e : List ℕ} (xs : List ℕ) {k y : ℕ}, k < e.length ∧ e.getD k 0 = y →
      k < (e ++ xs).length ∧ (e ++ xs).getD k 0 = y := fun xs _ _ h => sr2lnkrtEdX_gl xs h.1 h.2
  have last : ∀ (e : List ℕ) (x : ℕ) {n : ℕ}, e.length = n →
      n < (e ++ [x]).length ∧ (e ++ [x]).getD n 0 = x :=
    fun e x n h => ⟨by simp [h], sr2lnkrexr_getD_last _ _ _ h.symm⟩
  have Vv := fun {e : List ℕ} {k y : ℕ} (h : k < e.length ∧ e.getD k 0 = y) (hy : y ≤ M) =>
    sr2lnkrtEdW5_vl (S := S) (PB := PB) (D := D) (ν := ν) pre.MW h hy
  have v0 : 0 < e7.length ∧ e7.getD 0 0 = r :=
    ⟨by omega, by rw [he7, sr2lnkrexm_getD_left _ (by omega), h0]⟩
  -- q = r / 2
  have gq := ldiv he7l (Vv v0 (by omega)) (c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := e7 ++ [r]) (n := 2) (hWn 2 (by omega))) (by norm_num)
    (hWn _ (by omega))
  set q := r / 2 with hq
  set e8 := e7 ++ [q] with he8
  have he8l : e8.length = 15 := by simp [he8, he7l]
  have vq := last e7 q he7l
  have hqX : q ≤ X := by have := H.nX; omega
  have gL := sr2lnkrtEdTt_lam H.nkT H.nkA (RH [q]) he8l (by omega) vq.2 hqX H.wA H.wT H.WL
  set lam := sr2lnkrtEdTtL FT FA Λ t Kc ks q with hlam
  set e9 := e8 ++ [lam] with he9
  have he9l : e9.length = 16 := by simp [he9, he8l]
  have vlam := last e8 lam he8l
  have hlX : lam ≤ X := H.LX q (by omega)
  have gF := sr2lnkrtEdSt_fx (ℓ := 16) H.nkF H.nkA ((RH [q]).app [lam]) he9l (by omega) vlam.2
    hlX H.wA H.wFF H.wY H.WFx
  have v0' : 0 < e9.length ∧ e9.getD 0 0 = r := up [lam] (up [q] v0)
  have v14 : 14 < e9.length ∧ e9.getD 14 0 = q := up [lam] vq
  have gs := sub (Vv v0' (by omega)) (mul (c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := e9) (n := 2) (hWn 2 (by omega))) (Vv v14 (by omega)) (hWn _ (by omega)))
  have g0 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e9) (n := 0)
    (hWn 0 (by omega))
  have T := sr2lnkrtEdStFxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FF.wl.length wm X
    (FA.bs Λ t Kc ks).prod HY.length
  have he := eq gs g0 (tp := 15 + sr2lnkrtEdStFxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5)
      FA.wl.length FF.wl.length wm X (FA.bs Λ t Kc ks).prod HY.length)
    (tq := 15 + sr2lnkrtEdStFxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5)
      FA.wl.length FF.wl.length wm X (FA.bs Λ t Kc ks).prod HY.length)
    (fun _ => (Vv (last e8 lam he8l) (le_trans hlX H.XM)).mono (by omega))
    (fun _ => gF.mono (by omega))
  rw [max_self] at he
  have hall := lett gq (lett gL he)
  have hv : (if r - 2 * q = 0 then lam else sr2lnkrtEdSvFx FF FA HY Λ t Kc ks lam) =
      sr2lnkrtEdTvV HY FT FA FF Λ t Kc ks r := by
    unfold sr2lnkrtEdTvV
    by_cases h : r % 2 = 0
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  rw [hv] at hall
  refine hall.mono ?_
  have := sr2lnkrtEdTv_ldT_mono (x := r) (x' := 2 * nT) (y := 2) (by omega)
  omega

/-- **The tag table address.** -/
theorem sr2lnkrtEdTv_A {env : List ℕ} {r C TT : ℕ} (hl : 5 < env.length)
    (h0 : env.getD 0 0 = r) (hC : env.getD 5 0 = C) (hCS : C + 16 < S) (hSW : (S : ℤ) ≤ W)
    (hout : C + 16 < PB ∨ PB + D ≤ C + 16) (h16 : ν (C + 16) = TT) (hTT : TT + r ≤ S) :
    Sr2lnkrexG W S PB D ν sr2lnkrtEdTvAE env (TT + r) 100 := by
  have hW : ∀ n : ℕ, n ≤ S → (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hSW
  have c16 := sr2lnkrtEdRx_cx (W := W) (D := D) (ν := ν) (k := 16) hl hC (by omega) hout h16
    (hW _ (by omega)) hSW
  have vr := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 0) (by omega) h0
    (hW r (by omega))
  exact (add c16 vr (hW _ hTT)).mono (by omega)

end Sr2lnkrexG

theorem Sr2lnkrtEdTvH.congrZ {W : ℤ} {S PB D : ℕ} {ν ν' : ℕ → ℤ} {HY : List ℕ}
    {FT FA FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {mo C P t Kc FR nT nF nB : ℕ} {ks : ℕ → ℕ}
    {X wm M : ℕ} (H : Sr2lnkrtEdTvH W S PB D ν HY FT FA FF Λ mo C P t Kc FR nT nF nB ks X wm M)
    (Z : ℕ → Prop) (hν : ∀ a, (a < PB ∨ PB + D ≤ a) → ¬ Z a → ν' a = ν a)
    (hZC : ∀ k < 18, ¬ Z (C + k)) (hZP : ∀ i < Λ.kOff + Λ.G + mo + 15, ¬ Z (P + i)) :
    Sr2lnkrtEdTvH W S PB D ν' HY FT FA FF Λ mo C P t Kc FR nT nF nB ks X wm M where
  pre := H.pre.congrZ Z hν hZC fun i hi => hZP i (by omega)
  lP := H.lP
  lt := H.lt
  lK := H.lK
  hks := fun g hg => by
    rw [hν _ (Or.inr (by have := H.pre.Pout; omega)) (hZP _ (by omega)), H.hks g hg]
  kS := H.kS
  Kc0 := H.Kc0
  ksle := H.ksle
  nkT := H.nkT
  nkA := H.nkA
  nkF := H.nkF
  wT := H.wT
  wA := H.wA
  wFF := H.wFF
  wY := H.wY
  WL := H.WL
  WFx := H.WFx
  LX := H.LX
  nX := H.nX
  hM := H.hM
  XM := H.XM

open Light

set_option maxHeartbeats 2000000 in
/-- **The tag table address procedure.** -/
theorem sr2lnkrtEdTv_A_meets {lim : Limits} {P : Program} {dp p iDiv iPow iLog PB D : ℕ}
    (hp : P[p]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog sr2lnkrtEdTvAE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {r x c vv j C TT : ℕ} {μ : ℕ → ℤ}
    (hD : 7 + sr2lnkrexDep sr2lnkrtEdTvAE ≤ D) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : dp < lim.depth)
    (hCS : C + 16 < lim.space) (hout : C + 16 < PB ∨ PB + D ≤ C + 16)
    (h16 : μ (C + 16) = TT) (hTT : TT + r ≤ lim.space) :
    Meets lim P p dp [(r : ℤ), (x : ℤ), (c : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ), (PB : ℤ)] μ 180
      fun res μ' => res = ((TT + r : ℕ) : ℤ) ∧ ∀ a, ¬ (PB ≤ a ∧ a < PB + D) → μ' a = μ a := by
  have hi := sr2lnkrtEdSw_in (PB := PB) (D := D) (args := [r, x, c, vv, j, C, PB]) (μ := μ)
    (by have := sr2lnkrex_dep_pos sr2lnkrtEdTvAE; simp; omega)
  have hG := Sr2lnkrexG.sr2lnkrtEdTv_A (W := lim.word) (S := lim.space) (PB := PB) (D := D)
    (ν := sr2lnkrtEdIn PB ([r, x, c, vv, j, C, PB].map fun a : ℕ => (a : ℤ)) μ)
    (env := [r, x, c, vv, j, C, PB]) (r := r) (C := C) (by simp) rfl rfl hCS hsw hout
    (by rw [hi _ hout, h16]) hTT
  have hm := sr2lnkrtEdRx_meets hp hdiv hpow hlog (args := [r, x, c, vv, j, C, PB]) (μ := μ) rfl
    (by norm_num) rfl hD hsp hsw hd hG
  simp only [List.map_cons, List.map_nil] at hm
  exact hm.mono (by norm_num) fun res μ' ⟨h1, h2⟩ =>
    ⟨h1, fun a ha => h2 a (by show a < PB ∨ PB + D ≤ a; omega)⟩

set_option maxHeartbeats 2000000 in
/-- **The tag table value procedure.** -/
theorem sr2lnkrtEdTv_V_meets {lim : Limits} {P : Program} {dp p iDiv iPow iLog PB D : ℕ}
    {HY : List ℕ} {FT FA FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {mo C Pp t Kc FR nT nF nB : ℕ}
    {ks : ℕ → ℕ} {X wm M : ℕ}
    (hp : P[p]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog (sr2lnkrtEdTvE HY FT FA FF Λ mo)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {r x c vv j : ℕ} {μ : ℕ → ℤ}
    (H : Sr2lnkrtEdTvH lim.word lim.space PB D μ HY FT FA FF Λ mo C Pp t Kc FR nT nF nB ks X wm M)
    (hD : 7 + sr2lnkrexDep (sr2lnkrtEdTvE HY FT FA FF Λ mo) ≤ D)
    (hsp : PB + D ≤ lim.space) (hd : dp < lim.depth) (hr : r < 2 * nT) :
    Meets lim P p dp [(r : ℤ), (x : ℤ), (c : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ), (PB : ℤ)] μ
      (sr2lnkrtEdTvT
        (sr2lnkrtEdTtLT (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) FA.wl.length FT.wl.length wm X
          (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod)
        (sr2lnkrtEdStFxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FF.wl.length wm X
          (FA.bs Λ t Kc ks).prod HY.length) nT + 80)
      fun res μ' => res = (sr2lnkrtEdTvV HY FT FA FF Λ t Kc ks r : ℤ) ∧
        ∀ a, ¬ (PB ≤ a ∧ a < PB + D) → μ' a = μ a := by
  have hi := sr2lnkrtEdSw_in (PB := PB) (D := D) (args := [r, x, c, vv, j, C, PB]) (μ := μ)
    (by have := sr2lnkrex_dep_pos (sr2lnkrtEdTvE HY FT FA FF Λ mo); simp; omega)
  have hG := Sr2lnkrexG.sr2lnkrtEdTv (H.congrZ (fun _ => False) (fun a ha _ => hi a ha)
      (fun _ _ h => h) (fun _ _ h => h)) (env := [r, x, c, vv, j, C, PB]) (r := r)
    (by simp) rfl rfl hr
  have hm := sr2lnkrtEdRx_meets hp hdiv hpow hlog (args := [r, x, c, vv, j, C, PB]) (μ := μ) rfl
    (by norm_num) rfl hD hsp H.pre.SW hd hG
  simp only [List.map_cons, List.map_nil] at hm
  exact hm.mono (by omega) fun res μ' ⟨h1, h2⟩ =>
    ⟨h1, fun a ha => h2 a (by show a < PB ∨ PB + D ≤ a; omega)⟩

set_option maxHeartbeats 4000000 in
/-- **The tag table fill**: the fill loop `sr2lnkrtEdRvFBody iS` with `nW = 2·nTag`, address
`sr2lnkrtEdTvAE` and value `sr2lnkrtEdTvE` writes `ν (TT + r) = sr2lnkrtEdTvV r`. -/
theorem sr2lnkrtEdTv_fill {lim : Limits} {P : Program} {dp p iS iA iV iDiv iPow iLog PB D : ℕ}
    {HY : List ℕ} {FT FA FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {mo C Pp t Kc FR nT nF nB : ℕ}
    {ks : ℕ → ℕ} {X wm M TT : ℕ}
    (hp : P[p]? = some (sr2lnkrtEdRvFBody iS)) (hs : P[iS]? = some (sr2lnkrtEdRvSBody iA iV))
    (hA : P[iA]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog sr2lnkrtEdTvAE))
    (hV : P[iV]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog (sr2lnkrtEdTvE HY FT FA FF Λ mo)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ}
    (H : Sr2lnkrtEdTvH lim.word lim.space PB D μ HY FT FA FF Λ mo C Pp t Kc FR nT nF nB ks X wm M)
    (hDA : 7 + sr2lnkrexDep sr2lnkrtEdTvAE ≤ D)
    (hDV : 7 + sr2lnkrexDep (sr2lnkrtEdTvE HY FT FA FF Λ mo) ≤ D)
    (hsp : PB + D ≤ lim.space) (hd : dp + 3 < lim.depth)
    (hC0 : μ C = PB) (h16 : μ (C + 16) = TT) (hCS : C + 17 < lim.space)
    (hTT : TT + 2 * nT ≤ lim.space) (hTo : PB + D ≤ TT)
    (hCo : ∀ k < 18, C + k < PB ∨ PB + D ≤ C + k)
    (hZC : ∀ k < 18, ¬ (TT ≤ C + k ∧ C + k < TT + 2 * nT))
    (hZP : ∀ i < Λ.kOff + Λ.G + mo + 15, ¬ (TT ≤ Pp + i ∧ Pp + i < TT + 2 * nT)) :
    Meets lim P p dp [((2 * nT : ℕ) : ℤ), (0 : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ),
        ((0 : ℕ) : ℤ), (C : ℤ)] μ
      (sr2lnkrtEdRvFT (2 * nT) 180 (sr2lnkrtEdTvT
        (sr2lnkrtEdTtLT (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) FA.wl.length FT.wl.length wm X
          (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod)
        (sr2lnkrtEdStFxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FF.wl.length wm X
          (FA.bs Λ t Kc ks).prod HY.length) nT + 80))
      fun res μ' => (∀ r < 2 * nT, μ' (TT + r) = (sr2lnkrtEdTvV HY FT FA FF Λ t Kc ks r : ℤ)) ∧
        ∀ a, ¬ (PB ≤ a ∧ a < PB + D) → ¬ (TT ≤ a ∧ a < TT + 2 * nT) → μ' a = μ a := by
  have hsw := H.pre.SW
  have hF := sr2lnkrtEdRvF_meets (Bk := fun a => PB ≤ a ∧ a < PB + D) (lim := lim) (d := dp)
    (x := 0) (c := 0) (vv := 0) (j := 0) (C := C) (PB := PB) (acc := 0) hp hs
    (fun μ' => ∀ a, ¬ (PB ≤ a ∧ a < PB + D) → ¬ (TT ≤ a ∧ a < TT + 2 * nT) → μ' a = μ a)
    (fun a => TT ≤ a ∧ a < TT + 2 * nT) (fun r => TT + r)
    (fun r => (sr2lnkrtEdTvV HY FT FA FF Λ t Kc ks r : ℤ)) (fun _ _ _ => rfl)
    (fun μ1 μ2 h1 h12 a ha hz => by rw [h12 a ha hz, h1 a ha hz])
    (fun μ' h => by
      rw [h C (by have := hCo 0 (by omega); simp at this ⊢; omega)
        (by have := hZC 0 (by omega); simpa using this)]
      exact hC0)
    (by have := hCo 0 (by omega); simp at this ⊢; omega) (by omega)
    (fun r hr μ' h => sr2lnkrtEdTv_A_meets hA hdiv hpow hlog hDA hsp hsw (by omega) (by omega)
      (hCo 16 (by omega))
      (by rw [h _ (by have := hCo 16 (by omega); omega) (hZC 16 (by omega)), h16]) (by omega))
    (fun r hr μ' h => sr2lnkrtEdTv_V_meets hV hdiv hpow hlog
      (H.congrZ (fun a => TT ≤ a ∧ a < TT + 2 * nT)
        (fun a ha hz => h a (by omega) hz) hZC hZP) hDV hsp (by omega) hr)
    (fun r hr => ⟨by omega, by omega⟩) (fun r hr => by omega) (fun r hr => by omega)
    (fun r hr r' hr' h => by omega) (by have := hTT; push_cast; omega) (by omega)
  exact hF.mono le_rfl fun res μ' ⟨_, _, h3, h4⟩ => ⟨h3, h4⟩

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
# `sr2lnkra_ed_done`: the tag fill bundle `Sr2lnkrtEdTvH` of the instance (`ModSr2LayNestedKindRamEdDn15a`)

Prefix `sr2lnkre`. Agent G1.

## PUBLISHED STATEMENTS
* `sr2lnkreTvZ nT nF nB Kc G t X wm Wn lA lT lF lH pA pT pF` (the atoms of the fill; `4 + nT + nF + nB + Kc + 2G + t + tG + X +
  wm + 2^wm + Wn + 3 nB Wn + 2^(3 nB Wn) + lA + lT + lF + lH + pA + pT + pF`). Single numeric hypothesis
  `hZ : 128 * sr2lnkreTvZ nT nF nB Kc Λ.G t X (sr2lnkreWm L nc) Wn FA.wl.length FT.wl.length FF.wl.length HY.length
  (FA.bs..).prod (FT.bs..).prod (FF.bs..).prod ≤ M`, `(M : ℤ) ≤ lim.word`. From `sr2lnkreZb ... ≤ M` of
  `Sr2lnkreCallNum` via `sr2lnkreTvZ_le_Zs (hJ4 : 6 Λ.G + 4 ≤ J) hWn` (Dn15d).
* `sr2lnkre_TvH hk hL nc om hη hX hdom ht hKc hnT hnF hnB hks hseg SW MW C6 C7 CS PS Cout Pout FRS kS Kc0 hWn nX' hXA hZ`:
  `Sr2lnkrtEdTvH W Sp PB D ν (sr2lnkreHY L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L)
  (sr2lnkrmM L.nb) C P t Kc FR nT nF nB ks X (sr2lnkreWm L nc) M`, with `t = sr2lnksT`, `Kc = Γ.Kc`, `nT = Z.nTag t`,
  `nF = Z.nFam t`, `nB = Z.nBlk t`, `ks = Γ.ks`, `hseg : Seg ν P (sr2lnkrfPar ..)`, `nX' : nT ≤ X`,
  `hXA : prod FA.bs ≤ X + 1` (gives `LX`), `kS : P + (mM + 32) + L.nb ≤ Sp`, `PS : P + (mM + 14) < Sp`.
* `sr2lnkre_TvH_cs`: same at `sr2lnkrtEdCsM C 0 (TopBVals PB nW REC SIDE EX w P FR POOL LO numJ numR nPv B DW DL TT nWD np1) μ`
  from `hseg : Seg μ P par` (original memory), `hC : PB + D ≤ C`, `hCP : C + 19 ≤ P`, `CS : C + 7 < Sp`, `FRS : FR ≤ Sp`.
* `sr2lnkre_hTT` (take as `hTT` of `sr2lnkre_assemble`, with `RT := sr2lnkreTvPost PB D TT (2 * nT) tv M1`, `TT1 := sr2lnkreTvTT1 ..`):
  `Meets lim Q iTT dpt [2 nT, 0, 0, 0, 0, 0, C] (sr2lnkrtEdCsM C 0 (TopBVals ..) μ) (sr2lnkreTvTT1 HY FT FA FF Λ t Kc nT X wm ks)
  (sr2lnkreTvPost PB D TT (2 * nT) (fun r => (sr2lnkrtEdTvV .. r : ℤ)) (sr2lnkrtEdCsM ..))`.
  Hypotheses: the program facts `hp hs hA hV hdiv hpow hlog` (`Q[iTT] = RvFBody iS`, ...), the instance equations, `hsw`, `MW`,
  `hC : PB + D ≤ C`, `hTTe : TT = C + 19`, `hTP : TT + 2 nT ≤ P`, `hTs : TT + 2 nT ≤ lim.space`, `PS`, `FRS`, `kS`, `Kc0`, `hWn`,
  `nX'`, `hXA`, `hZ`, **`hDA : 7 + sr2lnkrexDep sr2lnkrtEdTvAE ≤ D`**, **`hDV : 7 + sr2lnkrexDep (sr2lnkrtEdTvE HY FT FA FF Λ mo) ≤ D`**
  (the expression block size `D` must cover these two), `hsp : PB + D ≤ lim.space`, `hd : dpt + 3 < lim.depth`.
  Free instance choice: `X` with `nT ≤ X`, `prod FA.bs ≤ X + 1`, `X ≤ M` (follows from `hZ`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The atoms the tag fill needs. -/
def sr2lnkreTvZ (nT nF nB Kc G t X wm Wn lA lT lF lH pA pT pF : ℕ) : ℕ :=
  4 + nT + nF + nB + Kc + 2 * G + t + t * G + X + wm + 2 ^ wm + Wn + 3 * nB * Wn + 2 ^ (3 * nB * Wn) +
    lA + lT + lF + lH + pA + pT + pF

/-- The two word bounds and the `M` bounds from the atom sum (pure arithmetic). -/
theorem sr2lnkre_tvz_arith {nT nF nB Kc G t X wm Wn lA lT lF lH pA pT pF M : ℕ}
    (hnB : t * G * Kc = nB) (hWn : 1 ≤ Wn)
    (hZ : 128 * sr2lnkreTvZ nT nF nB Kc G t X wm Wn lA lT lF lH pA pT pF ≤ M) :
    16 * sr2lnkrtEdStM (t * G * Kc * 5) (t * G * Kc * 2) Kc G t lA lT wm pA pT X ≤ M ∧
    16 * (sr2lnkrtEdStM (t * G * Kc * 5) (t * G * Kc * 2) Kc G t lA lF wm pA pF X + lH) ≤ M ∧
    16 * (2 * nT + 4) ≤ M ∧ X ≤ M ∧ t + Kc + nT + nF + nB ≤ M := by
  have q1 := Nat.two_pow_pos wm
  have q2 := Nat.two_pow_pos (3 * nB * Wn)
  have q3 : 3 * nB ≤ 3 * nB * Wn := by nlinarith
  have q4 : 3 * nB * Wn < 2 ^ (3 * nB * Wn) := Nat.lt_two_pow_self
  unfold sr2lnkreTvZ at hZ
  unfold sr2lnkrtEdStM sr2lnkrexrB
  rw [hnB]
  generalize 2 ^ wm = a at *
  generalize 2 ^ (3 * nB * Wn) = b at *
  generalize 3 * nB * Wn = c at *
  generalize t * G = d at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

section TvH

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
  (hX : Sr2lnkrbXOk L.nb nX ssX) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))

include hη hX hdom

set_option maxHeartbeats 4000000 in
/-- **The tag fill bundle** for the instance. -/
theorem sr2lnkre_TvH {W : ℤ} {Sp PB D C P FR M X Wn t Kc nT nF nB : ℕ} {ν : ℕ → ℤ} {ks : ℕ → ℕ}
    (ht : t = sr2lnksT L nc η N es) (hKc : Kc = (sr2lnkreΓ hk hL nc om η N es).Kc)
    (hnT : nT = (sr2lnkreZ hk hL nc om η N es).nTag t)
    (hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam t)
    (hnB : nB = (sr2lnkreZ hk hL nc om η N es).nBlk t)
    (hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks)
    (hseg : Seg ν P (sr2lnkrfPar L nc η nX ssX N es))
    (SW : (Sp : ℤ) ≤ W) (MW : (M : ℤ) ≤ W)
    (C6 : ν (C + 6) = P) (C7 : ν (C + 7) = FR)
    (CS : C + 7 < Sp) (PS : P + (sr2lnkrmM L.nb + 14) < Sp)
    (Cout : ∀ k < 8, C + k < PB ∨ PB + D ≤ C + k) (Pout : PB + D ≤ P) (FRS : FR ≤ Sp)
    (kS : P + (sr2lnkrmM L.nb + 32) + L.nb ≤ Sp) (Kc0 : 0 < Kc) (hWn : 1 ≤ Wn)
    (nX' : nT ≤ X) (hXA : ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod ≤ X + 1)
    (hZ : 128 * sr2lnkreTvZ nT nF nB Kc (sr2lnkreΛ L).G t X (sr2lnkreWm L nc) Wn
      (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (sr2lnkreFF L nc).wl.length
      (sr2lnkreHY L nc).length ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod
      ((sr2lnkreFT L nc).bs (sr2lnkreΛ L) t Kc ks).prod
      ((sr2lnkreFF L nc).bs (sr2lnkreΛ L) t Kc ks).prod ≤ M) :
    Sr2lnkrtEdTvH W Sp PB D ν (sr2lnkreHY L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkreFF L nc)
      (sr2lnkreΛ L) (sr2lnkrmM L.nb) C P t Kc FR nT nF nB ks X (sr2lnkreWm L nc) M := by
  have hnBe : t * (sr2lnkreΛ L).G * Kc = nB := by
    subst ht hKc hnB; unfold Sr2lnkdSplit.nBlk; rw [sr2lnkre_G nc η N es]
  obtain ⟨aWL, aWFx, ahM, aXM, abd⟩ := sr2lnkre_tvz_arith hnBe hWn hZ
  have hMW' : (M : ℤ) ≤ W := MW
  have hpre : Sr2lnkrtEdSgPH W Sp PB D ν (sr2lnkrmM L.nb) C P t Kc FR nT nF nB M := by
    subst ht hKc hnT hnF hnB
    exact sr2lnkre_SgPH hk hL nc om hη hX hdom hseg SW MW C6 C7 CS PS Cout Pout FRS abd
  have hV := sr2lnkrfPB_vals hk hL nc om hη hX hdom
  refine ⟨hpre, rfl, rfl, rfl, ?_, kS, Kc0, ?_, rfl, rfl, rfl, fun y hy => sr2lnkreFT_le nc hy,
    fun y hy => sr2lnkreFA_le nc hy, fun y hy => sr2lnkreFF_le nc hy,
    fun y hy => sr2lnkreHY_le nc hy, ?_, ?_, ?_, nX', ahM, aXM⟩
  · intro g hg
    have hg' : g < L.nb := hg
    have hl : sr2lnkrmM L.nb + 32 + g < (sr2lnkrfPar L nc η nX ssX N es).length := by
      rw [sr2lnkrfPar_length]; simp only [sr2lnkrmM, sr2lnkrmNp, sr2lnkrmX]; omega
    have e := sr2lnkrf_seg_get hseg hl
    subst ht hKc hks
    rw [show P + ((sr2lnkreΛ L).kOff + g) = P + (sr2lnkrmM L.nb + 32 + g) from by
      show P + (sr2lnkrmM L.nb + 32 + g) = _; rfl, e, (hV.ks ⟨g, hg'⟩)]
    rw [sr2lnks_geo_ks]; simp [sr2lnklmKs, hg']
  · intro g hg
    subst hks hKc
    exact (sr2lnkreΓ hk hL nc om η N es).ks_le g
  · exact_mod_cast le_trans (by exact_mod_cast aWL) hMW'
  · exact_mod_cast le_trans (by exact_mod_cast aWFx) hMW'
  · intro x hx
    have hlt : sr2lnkrtEdTtL (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkreΛ L) t Kc ks x <
        ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod := by
      refine sr2itEncS_lt _ _ fun j hj => Nat.mod_lt _ ?_
      have := Sr2lnkrexG.sr2lnkrexr_bs_pos (F := sr2lnkreFA L nc) (Λ := sr2lnkreΛ L) t Kc ks j
      omega
    omega

end TvH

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
# Nested kind RAM, wTups front end: the staged donor word (`ModSr2LayNestedKindRamTuNxD`)

Prefix `sr2lnkrtTuNx`.
`sr2lnkrtTuNxDwE … mo ℓ lP lFR lv la lr` (environment length `ℓ`; levels `P` (param block),
`FR` (frame digits), `v'`, `a₁` (pool word), `r < 3 nB`): pushes `t, Kc, nT, nF, nB`
(`ν (P + mo + 2, 3, 9, 11, 14)`, levels `ℓ … ℓ+4`; the radix layout has `Λ.lP = lP`,
`Λ.lt = ℓ`, `Λ.lK = ℓ + 1`), `tx`, `fx` of `a₁` (EdSt, levels `ℓ+5, ℓ+6`), `β = r / 3`,
`k = r % 3`, then Ed's donor word `sr2lnkrtEdW5E`.
**`Sr2lnkrexG.sr2lnkrtTuNx_dw`**: value `sr2lnkrtTuNxDwV` (= `sr2lnkrtEdW5V` at the EdSv flat
`tx`, `fx`), time `sr2lnkrtTuNxDwT` (uniform: depends on `nB`, not on `r`).
The instance value is Ed's `sr2lnkrtEdW5_eq` (ModSr2LayNestedKindRamEdW5b) once `tx`, `fx` are
the instance `tagIx`, `famIx` (EdSt `sr2lnkrtEdSt_tx_eq`, `_fx_eq`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- **The staged donor word.** -/
def sr2lnkrtTuNxDwE (Tab Meta WF WO HY : List ℕ) (FV FA FT FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (mo ℓ lP lFR lv la lr : ℕ) : Sr2lnkrexE :=
  lett (sr2lnkrtEdSgRd lP (mo + 2)) (lett (sr2lnkrtEdSgRd lP (mo + 3))
  (lett (sr2lnkrtEdSgRd lP (mo + 9)) (lett (sr2lnkrtEdSgRd lP (mo + 11))
  (lett (sr2lnkrtEdSgRd lP (mo + 14))
  (lett (sr2lnkrtEdStTxE FT FA Λ (ℓ + 5) la) (lett (sr2lnkrtEdStFxE FF FA HY Λ (ℓ + 6) la)
  (lett (.div (.v lr) (.c 3)) (lett (sr2lnkrexmMd (ℓ + 8) (.v lr) (.c 3))
  (sr2lnkrtEdW5E Tab Meta WF WO FV FA Λ (ℓ + 9) lFR (ℓ + 2) (ℓ + 3) (ℓ + 4) lv la (ℓ + 5)
    (ℓ + 6) (ℓ + 7) (ℓ + 8))))))))))

/-- **Its value.** -/
abbrev sr2lnkrtTuNxDwV (Tab Meta WF WO HY : List ℕ) (FV FA FT FF : Sr2lnkrexrF)
    (Λ : Sr2lnkrexrL) (t Kc : ℕ) (ks dg : ℕ → ℕ) (nT nF nB vv a r : ℕ) : ℕ :=
  sr2lnkrtEdW5V Tab Meta WF WO (FV.bs Λ t Kc ks) (FA.bs Λ t Kc ks) Λ.G Kc FV.nk FA.nk ks dg
    nT nF nB vv a (sr2lnkrtEdSvTx FT FA Λ t Kc ks a) (sr2lnkrtEdSvFx FF FA HY Λ t Kc ks a)
    (r / 3) (r % 3)

/-- **Its time** (`TW` the donor-word time at `β = nB`, `TTx`, `TFx` the index times). -/
def sr2lnkrtTuNxDwT (TW TTx TFx nB : ℕ) : ℕ := TW + TTx + TFx + 200 * nB + 1500

/-- **The facts of a staged donor word.** -/
structure Sr2lnkrtTuNxDwH (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ) (Tab Meta WF WO HY : List ℕ)
    (FV FA FT FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (mo P t Kc FR nT nF nB : ℕ)
    (ks dg : ℕ → ℕ) (X wm M Dm Wm Rm : ℕ) : Prop where
  SW : (S : ℤ) ≤ W
  MW : (M : ℤ) ≤ W
  Pt : ν (P + (mo + 2)) = t
  PK : ν (P + (mo + 3)) = Kc
  PT : ν (P + (mo + 9)) = nT
  PF : ν (P + (mo + 11)) = nF
  PN : ν (P + (mo + 14)) = nB
  PS : P + (mo + 14) < S
  Pout : PB + D ≤ P
  bd : t + Kc + nT + nF + nB ≤ M
  B : Sr2lnkrtEdW5B W Tab Meta WF WO FV FA Λ t Kc ks X wm M Dm Wm Rm
  hks : ∀ g < Λ.G, ν (P + (Λ.kOff + g)) = ks g
  kS : P + Λ.kOff + Λ.G ≤ S
  Kc0 : 0 < Kc
  ksle : ∀ g < Λ.G, ks g ≤ Kc
  SM : S ≤ M
  hnB : nB = t * Λ.G * Kc
  hFR : FR + nB * (nT + nF) ≤ PB ∨ PB + D ≤ FR
  hFS : FR + nB * (nT + nF) ≤ S
  hdg : ∀ i < nB * (nT + nF), ν (FR + i) = (dg i : ℤ)
  hdD : ∀ i < nB * (nT + nF), dg i ≤ Dm
  hb : nT + nF + 2 * nB ≤ M
  hb3 : 3 * nB + 8 ≤ M
  nkT : FT.nk = 2
  wT : ∀ y ∈ FT.wl, y ≤ wm
  wY : ∀ y ∈ HY, y ≤ wm
  WTx : ((16 * (sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t FA.wl.length
    FT.wl.length wm (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod X + HY.length) : ℕ) : ℤ) ≤ W
  XM : X ≤ M
  txT : ∀ a ≤ X, sr2lnkrtEdSvTx FT FA Λ t Kc ks a < nT
  fxF : ∀ a ≤ X, sr2lnkrtEdSvFx FF FA HY Λ t Kc ks a < nF
  nkF : FF.nk = 2
  wFF : ∀ y ∈ FF.wl, y ≤ wm
  WFx : ((16 * (sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t FA.wl.length
    FF.wl.length wm (FA.bs Λ t Kc ks).prod (FF.bs Λ t Kc ks).prod X + HY.length) : ℕ) : ℤ) ≤ W

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lnkrtTuNx_dgl {env : List ℕ} (xs : List ℕ) {k y : ℕ}
    (h : k < env.length ∧ env.getD k 0 = y) : k < (env ++ xs).length ∧ (env ++ xs).getD k 0 = y :=
  sr2lnkrtEdX_gl xs h.1 h.2

theorem sr2lnkrtTuNx_dgr {env : List ℕ} {ℓ : ℕ} (hℓ : env.length = ℓ) (xs : List ℕ) (i : ℕ)
    {y : ℕ} (hi : i < xs.length) (hy : xs.getD i 0 = y) :
    ℓ + i < (env ++ xs).length ∧ (env ++ xs).getD (ℓ + i) 0 = y :=
  ⟨by simp [hℓ]; omega, by rw [sr2lnkrtEdDt_gd env xs hℓ i, hy]⟩

set_option maxHeartbeats 2000000 in
/-- The five param reads (environment `env`, result `env ++ [t, Kc, nT, nF, nB]`). -/
theorem sr2lnkrtTuNx_dwpre {Tab Meta WF WO HY : List ℕ} {FV FA FT FF : Sr2lnkrexrF}
    {Λ : Sr2lnkrexrL} {mo P t Kc FR nT nF nB : ℕ} {ks dg : ℕ → ℕ} {X wm M Dm Wm Rm : ℕ}
    (H : Sr2lnkrtTuNxDwH W S PB D ν Tab Meta WF WO HY FV FA FT FF Λ mo P t Kc FR nT nF nB ks dg
      X wm M Dm Wm Rm) {env : List ℕ} {lP : ℕ} (vP : lP < env.length ∧ env.getD lP 0 = P)
    {b : Sr2lnkrexE} {y tb : ℕ}
    (hb : Sr2lnkrexG W S PB D ν b (env ++ [t, Kc, nT, nF, nB]) y tb) :
    Sr2lnkrexG W S PB D ν (.lett (sr2lnkrtEdSgRd lP (mo + 2)) (.lett (sr2lnkrtEdSgRd lP (mo + 3))
      (.lett (sr2lnkrtEdSgRd lP (mo + 9)) (.lett (sr2lnkrtEdSgRd lP (mo + 11))
      (.lett (sr2lnkrtEdSgRd lP (mo + 14)) b))))) env y (tb + 400) := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) H.MW
  have hPo : ∀ k, P + k < PB ∨ PB + D ≤ P + k := fun k => Or.inr (by have := H.Pout; omega)
  have bd := H.bd
  have hPS := H.PS
  have L := fun (xs : List ℕ) => sr2lnkrtTuNx_dgl xs vP
  have r1 := sr2lnkrtEdRx_cx (W := W) (D := D) (ν := ν) (k := mo + 2) (L []).1 (L []).2
    (by omega) (hPo _) H.Pt (hWn _ (by omega)) H.SW
  have r2 := sr2lnkrtEdRx_cx (W := W) (D := D) (ν := ν) (k := mo + 3) (L [t]).1 (L [t]).2
    (by omega) (hPo _) H.PK (hWn _ (by omega)) H.SW
  have r3 := sr2lnkrtEdRx_cx (W := W) (D := D) (ν := ν) (k := mo + 9) (L [t, Kc]).1
    (L [t, Kc]).2 (by omega) (hPo _) H.PT (hWn _ (by omega)) H.SW
  have r4 := sr2lnkrtEdRx_cx (W := W) (D := D) (ν := ν) (k := mo + 11) (L [t, Kc, nT]).1
    (L [t, Kc, nT]).2 (by omega) (hPo _) H.PF (hWn _ (by omega)) H.SW
  have r5 := sr2lnkrtEdRx_cx (W := W) (D := D) (ν := ν) (k := mo + 14) (L [t, Kc, nT, nF]).1
    (L [t, Kc, nT, nF]).2 (by omega) (hPo _) H.PN (hWn _ (by omega)) H.SW
  have r1' : Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgRd lP (mo + 2)) env t 60 := by
    simpa only [List.append_nil] using r1
  have r3' : Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgRd lP (mo + 9)) (env ++ [t] ++ [Kc]) nT 60 := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using r3
  have r4' : Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgRd lP (mo + 11))
      (env ++ [t] ++ [Kc] ++ [nT]) nF 60 := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using r4
  have r5' : Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgRd lP (mo + 14))
      (env ++ [t] ++ [Kc] ++ [nT] ++ [nF]) nB 60 := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using r5
  have hb' : Sr2lnkrexG W S PB D ν b (env ++ [t] ++ [Kc] ++ [nT] ++ [nF] ++ [nB]) y tb := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hb
  exact (lett r1' (lett r2 (lett r3' (lett r4' (lett r5' hb'))))).mono (by omega)

set_option maxHeartbeats 8000000 in
/-- **The staged donor word.** -/
theorem sr2lnkrtTuNx_dw {Tab Meta WF WO HY : List ℕ} {FV FA FT FF : Sr2lnkrexrF}
    {Λ : Sr2lnkrexrL} {mo P t Kc FR nT nF nB : ℕ} {ks dg : ℕ → ℕ} {X wm M Dm Wm Rm : ℕ}
    (H : Sr2lnkrtTuNxDwH W S PB D ν Tab Meta WF WO HY FV FA FT FF Λ mo P t Kc FR nT nF nB ks dg
      X wm M Dm Wm Rm) {env : List ℕ} {ℓ lP lFR lv la lr vv a r : ℕ} (hℓ : env.length = ℓ)
    (hΛP : Λ.lP = lP) (hΛt : Λ.lt = ℓ) (hΛK : Λ.lK = ℓ + 1)
    (vP : lP < ℓ ∧ env.getD lP 0 = P) (vFR : lFR < ℓ ∧ env.getD lFR 0 = FR)
    (vv' : lv < ℓ ∧ env.getD lv 0 = vv) (va : la < ℓ ∧ env.getD la 0 = a)
    (vr : lr < ℓ ∧ env.getD lr 0 = r) (hr : r < 3 * nB) (hvX : vv ≤ X) (haX : a ≤ X) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuNxDwE Tab Meta WF WO HY FV FA FT FF Λ mo ℓ lP lFR lv la lr)
      env (sr2lnkrtTuNxDwV Tab Meta WF WO HY FV FA FT FF Λ t Kc ks dg nT nF nB vv a r)
      (sr2lnkrtTuNxDwT
        (sr2lnkrtEdW5T (sr2lnkrtEdW5TF FV Λ t Kc ks X wm) (sr2lnkrtEdW5TF FA Λ t Kc ks X wm)
          WF.length WO.length wm (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) nB)
        (sr2lnkrtEdStTxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FT.wl.length wm X
          (FA.bs Λ t Kc ks).prod)
        (sr2lnkrtEdStFxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FF.wl.length wm X
          (FA.bs Λ t Kc ks).prod HY.length) nB) := by
  have hWn : ∀ x : ℕ, x ≤ M → (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) H.MW
  have bd := H.bd
  have hb3 := H.hb3
  have hXM := H.XM
  set tx := sr2lnkrtEdSvTx FT FA Λ t Kc ks a with htx
  set fx := sr2lnkrtEdSvFx FF FA HY Λ t Kc ks a with hfx
  set ys : List ℕ := [t, Kc, nT, nF, nB, tx, fx, r / 3, r % 3] with hys
  -- base and pushed levels at every prefix
  have BL : ∀ (xs : List ℕ) {k y : ℕ}, k < ℓ ∧ env.getD k 0 = y →
      k < (env ++ xs).length ∧ (env ++ xs).getD k 0 = y := fun xs k y h =>
    sr2lnkrtTuNx_dgl xs ⟨by omega, h.2⟩
  have RH : ∀ xs : List ℕ, Sr2lnkrexrH Λ W S PB D ν (env ++ [t, Kc, nT, nF, nB] ++ xs) P t Kc ks :=
    fun xs =>
    { lP := by rw [hΛP]; simp [hℓ]; omega
      lt := by rw [hΛt]; simp [hℓ]
      lK := by rw [hΛK]; simp [hℓ]
      vP := by rw [hΛP, List.append_assoc]; exact (BL _ vP).2
      vt := by
        rw [hΛt, List.append_assoc]
        exact (sr2lnkrtTuNx_dgr hℓ ([t, Kc, nT, nF, nB] ++ xs) 0 (by simp) rfl).2
      vK := by
        rw [hΛK, List.append_assoc]
        exact (sr2lnkrtTuNx_dgr hℓ ([t, Kc, nT, nF, nB] ++ xs) 1 (by simp) rfl).2
      hks := H.hks
      kS := H.kS
      kB := H.Pout
      Kc0 := H.Kc0
      ksle := H.ksle
      SW := H.SW }
  have e5l : (env ++ [t, Kc, nT, nF, nB]).length = ℓ + 5 := by simp [hℓ]
  have va5 := BL [t, Kc, nT, nF, nB] va
  have gTx := sr2lnkrtEdSt_tx (ℓ := ℓ + 5) (la := la) (a := a) H.nkT H.B.nkA (RH []) (by simpa using e5l)
    (by omega) (by simpa using va5.2) haX H.B.wA H.wT
    (le_trans (by exact_mod_cast (Nat.mul_le_mul_left 16 (Nat.le_add_right _ HY.length))) H.WTx)
  rw [List.append_nil] at gTx
  have e6l : (env ++ [t, Kc, nT, nF, nB] ++ [tx]).length = ℓ + 6 := by simp [hℓ]
  have gFx := sr2lnkrtEdSt_fx (la := la) (a := a) H.nkF H.B.nkA (RH [tx]) e6l (by omega)
    (sr2lnkrtTuNx_dgl [tx] va5).2 haX H.B.wA H.wFF H.wY H.WFx
  -- `β = r / 3`, `k = r % 3`
  set e7 := env ++ [t, Kc, nT, nF, nB] ++ [tx] ++ [fx] with he7
  have e7l : e7.length = ℓ + 7 := by simp [he7, hℓ]
  have vr7 : lr < e7.length ∧ e7.getD lr 0 = r := by
    have := BL ([t, Kc, nT, nF, nB] ++ [tx] ++ [fx]) vr
    simpa only [he7, List.append_assoc] using this
  have gβ := div (sr2lnkrtEdW5_vl (S := S) (PB := PB) (D := D) (ν := ν) H.MW vr7 (by omega))
    (c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e7) (n := 3) (hWn 3 (by omega)))
    (by norm_num) (hWn _ (by omega))
  set e8 := e7 ++ [r / 3] with he8
  have e8l : e8.length = ℓ + 8 := by simp [he8, e7l]
  have gk := md e8l (sr2lnkrtEdW5_vl (S := S) (PB := PB) (D := D) (ν := ν) H.MW
      (sr2lnkrtTuNx_dgl [r / 3] vr7) (by omega))
    (c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e8 ++ [r]) (n := 3)
      (hWn 3 (by omega))) (by norm_num) (hWn _ (by omega))
  set e9 := e8 ++ [r % 3] with he9
  have e9l : e9.length = ℓ + 9 := by simp [he9, e8l]
  have he9 : e9 = env ++ ys := by simp [he9, he8, he7, hys]
  -- the donor word
  have G9 : ∀ i (hi : i < 9) {y : ℕ}, ys.getD i 0 = y →
      ℓ + i < ℓ + 9 ∧ e9.getD (ℓ + i) 0 = y := fun i hi y hy =>
    ⟨by omega, by rw [he9]; exact (sr2lnkrtTuNx_dgr hℓ ys i (by simp [hys]; omega) hy).2⟩
  have B9 : ∀ {k y : ℕ}, k < ℓ ∧ env.getD k 0 = y → k < ℓ + 9 ∧ e9.getD k 0 = y :=
    fun h => ⟨by omega, by rw [he9]; exact (BL ys h).2⟩
  have RH9 : Sr2lnkrexrH Λ W S PB D ν e9 P t Kc ks := by
    rw [he9]; simpa only [hys, List.append_assoc, List.cons_append, List.nil_append] using
      RH [tx, fx, r / 3, r % 3]
  have hβ : r / 3 < nB := by omega
  have g5 := sr2lnkrtEdW5 (lFR := lFR) (lnT := ℓ + 2) (lnF := ℓ + 3) (lnB := ℓ + 4) (lv := lv)
    (la := la) (ltx := ℓ + 5) (lfx := ℓ + 6) (lβ := ℓ + 7) (lk := ℓ + 8) (β := r / 3)
    (k := r % 3) H.B RH9 H.SM e9l (B9 vFR) (G9 2 (by omega) (y := nT) rfl) (G9 3 (by omega) (y := nF) rfl)
    (G9 4 (by omega) (y := nB) rfl) (B9 vv') (B9 va) (G9 5 (by omega) (y := tx) rfl) (G9 6 (by omega) (y := fx) rfl)
    (G9 7 (by omega) (y := r / 3) rfl) (G9 8 (by omega) (y := r % 3) rfl) H.hnB hβ (Nat.mod_lt _ (by norm_num))
    (H.txT a haX) (H.fxF a haX) hvX haX H.hFR H.hFS H.hdg H.hdD H.hb
  have tm := sr2lnkrtEdW5T_mono (sr2lnkrtEdW5TF FV Λ t Kc ks X wm)
    (sr2lnkrtEdW5TF FA Λ t Kc ks X wm) WF.length WO.length wm
    (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) hβ.le
  have ds := sr2lnkrexr_divs r 3
  have hb9 := lett gβ (lett gk g5)
  have hpre := lett gTx (lett gFx hb9)
  have hpre' : Sr2lnkrexG W S PB D ν _ (env ++ [t, Kc, nT, nF, nB]) _ _ := hpre
  refine (sr2lnkrtTuNx_dwpre H ⟨by omega, vP.2⟩ hpre').mono ?_
  unfold sr2lnkrtTuNxDwT
  omega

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
# Nested kind RAM, wTups front end: the staged donor word, bridges (`ModSr2LayNestedKindRamTuNxDb`)

Prefix `sr2lnkrtTuNx`.
* **`sr2lnkrtTuNx_tx_eq`**, **`sr2lnkrtTuNx_fx_eq`**: the EdSv flat `tx`, `fx` are `Z.tagIx`,
  `Z.famIx` (radix lists the instance ones; `HY[2g] = hi g`, `HY[2g+1] = yi g`).
* **`sr2lnkrtTuNx_dw_eq`**: on the nested instance the staged word `sr2lnkrtTuNxDwV … r`
  (`r < 3 nB`) is `Γ.nktRd (Γ.nktBit (Z.fp t φ) t v' a₁) s g c k` with `β = r / 3`,
  `s = β / Kc / G`, `g = β / Kc % G`, `c = β % Kc`, `k = r % 3`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Gen

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)

/-- **The flat tag index is `tagIx`.** -/
theorem sr2lnkrtTuNx_tx_eq {FT FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {Kc : ℕ} {ks : ℕ → ℕ}
    (hbT : FT.bs Λ t Kc ks = sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Z.rT)
    (hbA : FA.bs Λ t Kc ks = sr2lnkrtEdStBA (Γ := Γ) t) (a : ℕ) :
    sr2lnkrtEdSvTx FT FA Λ t Kc ks a = Z.tagIx t a := by
  rw [sr2lnkrtEdSt_tx_eq]; unfold sr2lnkrtEdSvTx; rw [hbT, hbA]

/-- **The flat family index is `famIx`.** -/
theorem sr2lnkrtTuNx_fx_eq {FF FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {Kc : ℕ} {ks : ℕ → ℕ}
    {HY : List ℕ} (hK : Kc = Γ.Kc) (hG : Λ.G = sr2lnklG ent)
    (hbF : FF.bs Λ t Kc ks = sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Z.rF)
    (hbA : FA.bs Λ t Kc ks = sr2lnkrtEdStBA (Γ := Γ) t)
    (hHY : ∀ g < sr2lnklG ent, HY.getD (g * 2) 0 = Z.hi g ∧ HY.getD (g * 2 + 1) 0 = Z.yi g)
    (a : ℕ) : sr2lnkrtEdSvFx FF FA HY Λ t Kc ks a = Z.famIx t a := by
  rw [sr2lnkrtEdSt_fx_eq]; unfold sr2lnkrtEdSvFx; rw [hbF, hbA]
  refine sr2itEncS_congr _ fun j hj => ?_
  rw [sr2lnkl_bs_len] at hj
  have hG0 : 0 < sr2lnklG ent := Nat.pos_of_ne_zero fun h => by simp [h] at hj
  have hgl : j / 2 / Γ.Kc % sr2lnklG ent < sr2lnklG ent := Nat.mod_lt _ hG0
  obtain ⟨h0, h1⟩ := hHY _ hgl
  rw [hK, hG]
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [h]; simp only [Nat.add_zero, if_true]; rw [h0]
  · rw [h, h1]; simp

end Gen

section Geo

variable {L : Sr2LaySpec} {nc : ℕ} {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc} {om : Sr2lnkxOm L nc}
  {η : ℚ} {N : ℕ} {es : List ℕ}


end Geo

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
# Nested kind RAM, frame writer: the constant W12 digit tables (`ModSr2LayNestedKindRamFrW12`)

Prefix `sr2lnkrf`. The per-copy digits `Γ.bAcu`, `Γ.bCu`, `Γ.bAbu` of a sparse block depend only
on three small fields: the omitted-target field `x = vf₁ < 2^{oT}`, the omitted-source field
`y = af₃ < 2^{oS}` and the chunk field `z = af₁ < 2^{ch}`, through the constant W12 record of the
group (`sr2lnkbAcu/Cu/Abu (oT g) (oS g) (ch g) (om g)`). So they are table lookups.

`sr2lnkrfW12Tab L nc om`: section `3g + κ` (`κ = 0` acu, `1` cu, `2` abu) has
`2^{oT g + oS g + ch g}` entries, entry `(x·2^{oS} + y)·2^{ch} + z`
(`sr2lnkrf_w12_get`). Offsets `sr2lnkrfW12Off g κ`. `sr2lnkrf_w12_bAcu` etc.: the lookup at
the fields of a point is the geometry's per-copy digit.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section W12

variable (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc)

/-- Entry `(x, y, z)` of W12 table kind `κ` of group `g`. -/
noncomputable def sr2lnkrfW12E (g κ x y z : ℕ) : ℕ :=
  if κ = 0 then sr2lnkbAcu (sr2lnksOT L nc g) (sr2lnksOS L nc g) (sr2lnksCH L nc g) (om g) x y z
  else if κ = 1 then
    sr2lnkbCu (sr2lnksOT L nc g) (sr2lnksOS L nc g) (sr2lnksCH L nc g) (om g) x y z
  else sr2lnkbAbu (sr2lnksOT L nc g) (sr2lnksOS L nc g) (sr2lnksCH L nc g) (om g) x y z

/-- Section length `2^{oT + oS + ch}`. -/
def sr2lnkrfW12L (j : ℕ) : ℕ :=
  2 ^ (sr2lnksOT L nc (j / 3) + sr2lnksOS L nc (j / 3) + sr2lnksCH L nc (j / 3))

/-- Section entries: index `i = (x·2^{oS} + y)·2^{ch} + z`. -/
noncomputable def sr2lnkrfW12S (j i : ℕ) : ℕ :=
  sr2lnkrfW12E L nc om (j / 3) (j % 3)
    (i / 2 ^ sr2lnksCH L nc (j / 3) / 2 ^ sr2lnksOS L nc (j / 3))
    (i / 2 ^ sr2lnksCH L nc (j / 3) % 2 ^ sr2lnksOS L nc (j / 3))
    (i % 2 ^ sr2lnksCH L nc (j / 3))

/-- **The W12 tables** (program constants). -/
noncomputable def sr2lnkrfW12Tab : List ℕ :=
  sr2lnkrfCat (3 * L.nb) (sr2lnkrfW12L L nc) (sr2lnkrfW12S L nc om)

/-- Start of table `(g, κ)`. -/
def sr2lnkrfW12Off (g κ : ℕ) : ℕ := sr2lnkrfCOff (sr2lnkrfW12L L nc) (3 * g + κ)

/-- The W12 index of three fields. -/
def sr2lnkrfW12Ix (g x y z : ℕ) : ℕ :=
  (x * 2 ^ sr2lnksOS L nc g + y) * 2 ^ sr2lnksCH L nc g + z

theorem sr2lnkrf_w12_ix_lt {g x y z : ℕ} (hx : x < 2 ^ sr2lnksOT L nc g)
    (hy : y < 2 ^ sr2lnksOS L nc g) (hz : z < 2 ^ sr2lnksCH L nc g) :
    sr2lnkrfW12Ix L nc g x y z < 2 ^ (sr2lnksOT L nc g + sr2lnksOS L nc g + sr2lnksCH L nc g) := by
  unfold sr2lnkrfW12Ix
  rw [pow_add, pow_add]
  exact sr2lnkf_mul_add_lt (sr2lnkf_mul_add_lt hx hy) hz

/-- **Lookup in the W12 tables.** -/
theorem sr2lnkrf_w12_get {g κ x y z : ℕ} (hg : g < L.nb) (hκ : κ < 3)
    (hx : x < 2 ^ sr2lnksOT L nc g) (hy : y < 2 ^ sr2lnksOS L nc g)
    (hz : z < 2 ^ sr2lnksCH L nc g) :
    (sr2lnkrfW12Tab L nc om).getD (sr2lnkrfW12Off L nc g κ + sr2lnkrfW12Ix L nc g x y z) 0 =
      sr2lnkrfW12E L nc om g κ x y z := by
  have e1 : (3 * g + κ) / 3 = g := by omega
  have e2 : (3 * g + κ) % 3 = κ := by omega
  have hi : sr2lnkrfW12Ix L nc g x y z < sr2lnkrfW12L L nc (3 * g + κ) := by
    unfold sr2lnkrfW12L; rw [e1]; exact sr2lnkrf_w12_ix_lt L nc hx hy hz
  unfold sr2lnkrfW12Tab sr2lnkrfW12Off
  rw [sr2lnkrf_cat_get _ _ (by omega) hi]
  unfold sr2lnkrfW12S sr2lnkrfW12Ix
  obtain ⟨d1, d2⟩ := sr2lnkl_divmod (x := x * 2 ^ sr2lnksOS L nc g + y) hz
  obtain ⟨d3, d4⟩ := sr2lnkl_divmod (x := x) hy
  rw [e1, e2, d1, d2, d3, d4]

/-- The W12 meta table: `[W12Off g 0, W12Off g 1, W12Off g 2, 2^{oS g}, 2^{ch g}]` at `5g`. -/
def sr2lnkrfW12Meta : List ℕ :=
  sr2lnkrfCat L.nb (fun _ => 5) fun g i =>
    [sr2lnkrfW12Off L nc g 0, sr2lnkrfW12Off L nc g 1, sr2lnkrfW12Off L nc g 2,
      2 ^ sr2lnksOS L nc g, 2 ^ sr2lnksCH L nc g].getD i 0

theorem sr2lnkrf_w12meta_get {g i : ℕ} (hg : g < L.nb) (hi : i < 5) :
    (sr2lnkrfW12Meta L nc).getD (5 * g + i) 0 =
      [sr2lnkrfW12Off L nc g 0, sr2lnkrfW12Off L nc g 1, sr2lnkrfW12Off L nc g 2,
        2 ^ sr2lnksOS L nc g, 2 ^ sr2lnksCH L nc g].getD i 0 := by
  have hc : sr2lnkrfCOff (fun _ => 5) g = 5 * g := by simp [sr2lnkrfCOff, mul_comm]
  unfold sr2lnkrfW12Meta
  rw [← hc, sr2lnkrf_cat_get _ _ hg hi]

end W12

/-! ## Bridges to the instance geometry -/

section Geo

variable {L : Sr2LaySpec} {nc : ℕ} {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc} {om : Sr2lnkxOm L nc}
  {η : ℚ} {N : ℕ} {es : List ℕ}

/-- **The per-copy digits are W12 lookups** at the fields `vf₁`, `af₃`, `af₁`. -/
theorem sr2lnkrf_w12_geo (t v a s g c : ℕ) :
    (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).bAcu t v a s g c =
        sr2lnkrfW12E L nc om g 0 ((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).vf t v s g c 1)
          ((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).af t a s g c 3)
          ((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).af t a s g c 1) ∧
      (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).bCu t v a s g c =
        sr2lnkrfW12E L nc om g 1 ((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).vf t v s g c 1)
          ((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).af t a s g c 3)
          ((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).af t a s g c 1) ∧
      (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).bAbu t v a s g c =
        sr2lnkrfW12E L nc om g 2 ((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).vf t v s g c 1)
          ((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).af t a s g c 3)
          ((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).af t a s g c 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [sr2lnkrfW12E] <;> rfl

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
# Kind RAM library: a table filled by an expression (`ModSr2LayAffineKindRamFrX`)

Prefix `sr2lakrfx`. Family-agnostic. `sr2lakrfxBody iE`, args `[n, OUT, PB, CTX]`, writes

    OUT[i] := sr2lnkrexEv ν e [n, OUT, PB, CTX, i]      (i < n)

by calling the expression procedure `sr2lnkrexBody 5 2 iDiv iPow iLog e` (ModSr2LayNestedKindRamPeEx)
at `iE` once per entry. `PB ≥ OUT + n` is the expression's scratch block; the expression may read
any memory below `PB` outside the table (usually through the context record at `CTX`).

**`sr2lakrfx_meets`**: if for every `i < n` and every memory `ν` that agrees with the input memory
below `PB` outside `[OUT, OUT + n)` the expression has value `f i`, is safe and runs in `tE` steps
(`Sr2lnkrexG`), then the table holds `f` and every cell below `PB` outside the table is kept.
Time `sr2lakrfxT n tE = n (tE + 120) + 10`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The fill procedure. Locals: `0 n, 1 OUT, 2 PB, 3 CTX, 4 i, 5 x`. -/
def sr2lakrfxBody (iE : ℕ) : Stmt :=
  Stmt.for 4 (v 0)
    (.call iE [v 0, v 1, v 2, v 3, v 4] 5 ;; .store (v 1 +' v 4) (v 5))

/-- Time of the fill procedure. -/
def sr2lakrfxT (n tE : ℕ) : ℕ := n * (tE + 120) + 10

/-- The environment of entry `i`. -/
def sr2lakrfxEnv (n OUT PB CTX i : ℕ) : List ℕ := [n, OUT, PB, CTX, i]

/-- The expression's memory agrees with the input outside the table, below `PB`. -/
def Sr2lakrfxAg (μ ν : ℕ → ℤ) (OUT n PB : ℕ) : Prop :=
  ∀ a < PB, (a < OUT ∨ OUT + n ≤ a) → ν a = μ a

set_option maxHeartbeats 4000000 in
/-- **The fill procedure meets** its contract. -/
theorem sr2lakrfx_meets {lim : Limits} {P : Program} {p iE iDiv iPow iLog d D : ℕ}
    {e : Sr2lnkrexE} (hp : P[p]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog e))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {n OUT PB CTX tE : ℕ} {f : ℕ → ℕ}
    (hOP : OUT + n ≤ PB) (hD : 5 + sr2lnkrexDep e ≤ D) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hCTX : (CTX : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hval : ∀ i < n, ∀ ν : ℕ → ℤ, Sr2lakrfxAg μ ν OUT n PB →
      Sr2lnkrexG lim.word lim.space PB D ν e (sr2lakrfxEnv n OUT PB CTX i) (f i) tE) :
    Meets lim P p d [(n : ℤ), (OUT : ℤ), (PB : ℤ), (CTX : ℤ)] μ (sr2lakrfxT n tE)
      (fun _ μ' => (∀ i < n, μ' (OUT + i) = (f i : ℤ)) ∧
        ∀ a < PB, (a < OUT ∨ OUT + n ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lakrfxBody sr2lakrfxT
  have hn : n ≤ lim.space := by omega
  refine Ends.for (fun j σ => ∃ (x : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame [(n : ℤ), (OUT : ℤ), (PB : ℤ),
      (CTX : ℤ), (j : ℤ), x], μ'⟩ ∧ ∀ a < PB, μ' a = sr2lkrftM μ OUT f j a) n
      (tE + 105) ?start ?round ?done ?bound
    (by omega) (by simp only [Expr.cost]; nlinarith)
  case start =>
    refine ⟨0, μ, ?_, fun a _ => ?_⟩
    · simp only [State.mk.injEq, and_true]
      funext i
      simp only [frame, Function.update_apply]
      rcases i with _ | _ | _ | _ | _ | _ | i <;> simp
    · simp [sr2lkrftM]
  case bound =>
    rintro j σ - - ⟨x, μ', rfl, -⟩
    simp
  case done =>
    rintro σ - ⟨x, μ', rfl, hM⟩
    refine ⟨fun i hi => ?_, fun a ha ha' => ?_⟩
    · show μ' (OUT + i) = _
      rw [hM _ (by omega)]
      simp only [sr2lkrftM]
      rw [if_pos (by omega), show OUT + i - OUT = i by omega]
    · show μ' a = _
      rw [hM _ ha]
      simp only [sr2lkrftM]
      rw [if_neg (by omega)]
  case round =>
    rintro j σ hj - ⟨x, μ', rfl, hM⟩
    have hag : Sr2lakrfxAg μ (sr2lnkrtEdIn PB [(n : ℤ), (OUT : ℤ), (PB : ℤ), (CTX : ℤ), (j : ℤ)] μ')
        OUT n PB := by
      intro a ha hout
      have e1 : sr2lnkrtEdIn PB [(n : ℤ), (OUT : ℤ), (PB : ℤ), (CTX : ℤ), (j : ℤ)] μ' a = μ' a := by
        unfold sr2lnkrtEdIn sr2lnkrtEdInN; rw [if_neg (by simp; omega)]
      rw [e1, hM a ha]
      simp only [sr2lkrftM]; rw [if_neg (by omega)]
    have hG := hval j hj _ hag
    have henv : ([(n : ℤ), (OUT : ℤ), (PB : ℤ), (CTX : ℤ), (j : ℤ)] : List ℤ).map Int.toNat =
        sr2lakrfxEnv n OUT PB CTX j := by
      simp [sr2lakrfxEnv]
    have hcall := sr2lnkrex_meets (lim := lim) (P := P) (dp := d + 1) (p := iE) (na := 5) (pb := 2)
      (PB := PB) (D := D) (e := e)
      (args := [(n : ℤ), (OUT : ℤ), (PB : ℤ), (CTX : ℤ), (j : ℤ)]) (μ := μ') hE hdiv hpow hlog rfl
      (by omega) (by simp) hD hsp hsw hd
      (by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> positivity)
      (by rw [henv]; exact hG.2.1)
    rw [henv, hG.1] at hcall
    have hT := hG.2.2
    refine (hcall.mono (T' := 10 * 5 + tE + 10) (by omega) (fun _ _ h => h)) |> fun hc => ?_
    light_call hc with r μ'' ⟨rfl, hm⟩
    have hfj : ((f j : ℕ) : ℤ) ≤ lim.word := hG.le
    light_store (OUT + j) ((f j : ℕ) : ℤ)
    refine ⟨by simp, ((f j : ℕ) : ℤ), Function.update μ'' (OUT + j) ((f j : ℕ) : ℤ), ?_, ?_⟩
    · simp only [State.mk.injEq, and_true]
      funext i
      simp only [frame, Function.update_apply]
      rcases i with _ | _ | _ | _ | _ | _ | i <;> simp
    · intro a ha
      rw [← sr2lkrft_M_succ]
      simp only [Function.update_apply]
      split_ifs with h
      · rfl
      · rw [hm a ha, hM a ha]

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
# Nested kind RAM, frame writer: the `Φ` procedure (`ModSr2LayNestedKindRamFrPhiL`)

Prefix `sr2lnkrfPh`. Generic in the constant tables. `sr2lnkrfPhTopBody iPhi iCnt`, args
`[KS, PHI, SC]`: the count fill writes `N = PA · PB · PC` at `SC`, the `Φ` fill writes
`Φ[i] = sr2lnkrfPhEv … i` for `i < N` at `PHI`, and the procedure returns `N`
(**`sr2lnkrfPh_top_meets`**). Scratch `[SC, SC + 1 + sr2lnkrfPhD)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-- The `Φ` procedure. Locals `0 KS, 1 PHI, 2 SC, 3` junk, `4 N`. -/
def sr2lnkrfPhTopBody (iPhi iCnt : ℕ) : Stmt :=
  .call iCnt [k 1, v 2, v 2 +' k 1, v 0] 3 ;;
  .set 4 (M (v 2)) ;;
  .call iPhi [v 4, v 1, v 2 +' k 1, v 0] 3 ;;
  .set 0 (v 4)

/-- The expression block of both fills. -/
def sr2lnkrfPhD : ℕ :=
  5 + max (sr2lnkrexDep (sr2lnkrfPhEE 0 [] [] [] [] [])) (sr2lnkrexDep (sr2lnkrfPhNE 0 [] [] []))

theorem sr2lnkrfPh_depE (nb : ℕ) (LA LB LC LO PSI : List ℕ) :
    5 + sr2lnkrexDep (sr2lnkrfPhEE nb LA LB LC LO PSI) ≤ sr2lnkrfPhD := by
  have : sr2lnkrexDep (sr2lnkrfPhEE nb LA LB LC LO PSI) =
      sr2lnkrexDep (sr2lnkrfPhEE 0 [] [] [] [] []) := rfl
  unfold sr2lnkrfPhD; omega

theorem sr2lnkrfPh_depN (nb : ℕ) (LA LB LC : List ℕ) :
    5 + sr2lnkrexDep (sr2lnkrfPhNE nb LA LB LC) ≤ sr2lnkrfPhD := by
  have : sr2lnkrexDep (sr2lnkrfPhNE nb LA LB LC) = sr2lnkrexDep (sr2lnkrfPhNE 0 [] [] []) := rfl
  unfold sr2lnkrfPhD; omega

/-- Time of the `Φ` procedure. -/
def sr2lnkrfPhRT (nb K Z Y : ℕ) : ℕ :=
  sr2lakrfxT 1 (sr2lnkrfPhNT nb K Z) + sr2lakrfxT Y (sr2lnkrfPhET nb K Z Y) + 100

/-- The procedures of the `Φ` stage. -/
structure Sr2lnkrfPhProg (P : Program) (nb : ℕ) (LA LB LC LO PSI : List ℕ)
    (iPhi ePhi iCnt eCnt iDiv iPow iLog : ℕ) : Prop where
  phi : P[iPhi]? = some (sr2lakrfxBody ePhi)
  ephi : P[ePhi]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lnkrfPhEE nb LA LB LC LO PSI))
  cnt : P[iCnt]? = some (sr2lakrfxBody eCnt)
  ecnt : P[eCnt]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lnkrfPhNE nb LA LB LC))
  div : P[iDiv]? = some srDivNatBody
  pow : P[iPow]? = some paPow2Body
  log : P[iLog]? = some srLog2Body

theorem Sr2lnkrfPhH.tr {μ ν : ℕ → ℤ} {S PB S' PB' nb : ℕ} {LA LB LC LO PSI : List ℕ}
    {ks : ℕ → ℕ} {KS K Y V Z : ℕ} (H : Sr2lnkrfPhH μ S PB nb LA LB LC LO PSI ks KS K Y V Z)
    (h : ∀ m < nb, ν (KS + m) = μ (KS + m)) (hS : KS + nb ≤ S') (hP : KS + nb ≤ PB') :
    Sr2lnkrfPhH ν S' PB' nb LA LB LC LO PSI ks KS K Y V Z :=
  { H with mks := fun m hm => (h m hm).trans (H.mks m hm), kS := hS, kP := hP }

set_option maxHeartbeats 8000000 in
/-- **The `Φ` procedure meets** its contract. -/
theorem sr2lnkrfPh_top_meets {lim : Limits} {P : Program} {p d : ℕ} {nb : ℕ}
    {LA LB LC LO PSI : List ℕ} {iPhi ePhi iCnt eCnt iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lnkrfPhTopBody iPhi iCnt))
    (hP : Sr2lnkrfPhProg P nb LA LB LC LO PSI iPhi ePhi iCnt eCnt iDiv iPow iLog)
    {μ : ℕ → ℤ} {ks : ℕ → ℕ} {KS PHI SC K Y Z : ℕ} {Φ : List ℤ}
    (H : Sr2lnkrfPhH μ lim.space SC nb LA LB LC LO PSI ks KS K Y (lim.space + K) Z)
    (hN : sr2lnkrfPhPr nb LA ks * sr2lnkrfPhPr nb LB ks * sr2lnkrfPhPr nb LC ks ≤ Y)
    (hΦl : Φ.length = sr2lnkrfPhPr nb LA ks * sr2lnkrfPhPr nb LB ks * sr2lnkrfPhPr nb LC ks)
    (hΦ : ∀ i < Φ.length, Φ.getD i 0 = (sr2lnkrfPhEv nb LA LB LC LO PSI ks i : ℤ))
    (hK : KS + nb ≤ PHI ∨ PHI + Φ.length ≤ KS) (hS : PHI + Φ.length ≤ SC)
    (hsp : SC + 1 + sr2lnkrfPhD ≤ lim.space)
    (hW : ((64 * (Y + Z + 2) : ℕ) : ℤ) ≤ lim.word)
    (hV : ((Y + (lim.space + K) + Z + 2 : ℕ) : ℤ) ≤ lim.word)
    (hd : d + 2 < lim.depth) :
    Meets lim P p d [(KS : ℤ), (PHI : ℤ), (SC : ℤ)] μ (sr2lnkrfPhRT nb K Z Y)
      (fun r μ' => r = (Φ.length : ℤ) ∧ Seg μ' PHI Φ ∧ (∀ x < PHI, μ' x = μ x) ∧
        ∀ x, PHI + Φ.length ≤ x → x < SC → μ' x = μ x) := by
  refine Meets.of_body hp ?_
  unfold sr2lnkrfPhTopBody sr2lnkrfPhRT
  set N := Φ.length with hNdef
  have hWn : ∀ m : ℕ, m ≤ Y + (lim.space + K) + Z + 2 → (m : ℤ) ≤ lim.word :=
    fun m hm => le_trans (by exact_mod_cast hm) hV
  have hsw : (lim.space : ℤ) ≤ lim.word := hWn _ (by omega)
  have hKSs : KS + nb ≤ SC := H.kP
  have hCTX : (KS : ℤ) ≤ lim.word := hWn _ (by omega)
  -- 1. the count
  have hf1 := sr2lakrfx_meets (lim := lim) (P := P) (d := d + 1) (μ := μ) (n := 1) (OUT := SC)
    (PB := SC + 1) (CTX := KS) (tE := sr2lnkrfPhNT nb K Z) (f := fun _ => N) hP.cnt hP.ecnt
    hP.div hP.pow hP.log le_rfl (sr2lnkrfPh_depN nb LA LB LC) (by omega) hsw hCTX (by omega)
    (fun i hi ν hag => by
      have H' := H.tr (ν := ν) (S' := lim.space) (PB' := SC + 1)
        (fun m hm => hag _ (by omega) (Or.inl (by omega))) H.kS (by omega)
      have e := Sr2lnkrexG.sr2lnkrfPh_ne (W := lim.word) (D := sr2lnkrfPhD)
        (E := sr2lakrfxEnv 1 SC (SC + 1) KS i) H' rfl rfl hN hW hV
      rw [← hΦl] at e
      exact e)
  light_call hf1 with r1 μ1 ⟨c1, k1⟩
  have hN1 : μ1 SC = (N : ℤ) := by simpa using c1 0 (by omega)
  light_set (N : ℤ) using hN1
  have hNY : N ≤ Y := by omega
  -- 2. the entries
  have hf2 := sr2lakrfx_meets (lim := lim) (P := P) (d := d + 1) (μ := μ1) (n := N) (OUT := PHI)
    (PB := SC + 1) (CTX := KS) (tE := sr2lnkrfPhET nb K Z Y)
    (f := sr2lnkrfPhEv nb LA LB LC LO PSI ks) hP.phi hP.ephi
    hP.div hP.pow hP.log (by omega) (sr2lnkrfPh_depE nb LA LB LC LO PSI) (by omega) hsw hCTX
    (by omega)
    (fun i hi ν hag => by
      have H' := H.tr (ν := ν) (S' := lim.space) (PB' := SC + 1)
        (fun m hm => by
          refine (hag _ (by omega) (by omega)).trans ?_
          exact k1 _ (by omega) (Or.inl (by omega))) H.kS (by omega)
      exact Sr2lnkrexG.sr2lnkrfPh_ee (W := lim.word) (D := sr2lnkrfPhD)
        (E := sr2lakrfxEnv N PHI (SC + 1) KS i) H' rfl rfl rfl (by omega) hW hV)
  have hT2 : sr2lakrfxT N (sr2lnkrfPhET nb K Z Y) ≤ sr2lakrfxT Y (sr2lnkrfPhET nb K Z Y) := by
    unfold sr2lakrfxT; have := Nat.mul_le_mul_right (sr2lnkrfPhET nb K Z Y + 120) hNY; omega
  light_call (hf2.mono (T' := sr2lakrfxT Y (sr2lnkrfPhET nb K Z Y)) hT2 (fun _ _ h => h))
    with r2 μ2 ⟨c2, k2⟩
  light_set (N : ℤ)
  refine ⟨rfl, fun i hi => ?_, fun x hx => ?_, fun x hx1 hx2 => ?_⟩
  · show μ2 (PHI + i) = _
    rw [c2 i hi, ← hΦ i hi, List.getD_eq_getElem _ _ hi]
  · show μ2 x = _
    rw [k2 _ (by omega) (Or.inl hx), k1 _ (by omega) (Or.inl (by omega))]
  · show μ2 x = _
    rw [k2 _ (by omega) (Or.inr hx1), k1 _ (by omega) (Or.inl hx2)]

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
# Nested kind RAM, frame writer: the `Φ` entries are the W12 table (`ModSr2LayNestedKindRamFrPhiM`)

Prefix `sr2lnkrfPh`. Pure math. If the group triples are `us[g] = (A_g^k_g, B_g^k_g, C_g^k_g)`,
the group tables are `φs g = sr2itPowTab (A_g, B_g, C_g) k_g ψ_g` with `ψ_g` binary, and the
constant table `PSI` holds `ψ_g x y z` at `LO[g] + (x B_g + y) C_g + z`, then
`sr2itPhi us φs` is the list of the `sr2lnkrfPhEv` values (**`sr2lnkrfPh_math`**).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lnkrfPh_lprod (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).prod = ∏ m ∈ range n, f m
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, sr2lnkrfPh_lprod f n,
      prod_range_succ]
    simp

theorem sr2lnkrfPh_ldrop (f : ℕ → ℕ) (n j : ℕ) :
    (((List.range n).map f).drop (j + 1)).prod = ∏ m ∈ range (n - j - 1), f (j + 1 + m) := by
  have : ((List.range n).map f).drop (j + 1) = (List.range (n - j - 1)).map (fun m => f (j + 1 + m)) := by
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp only [List.getElem_drop, List.getElem_map, List.getElem_range]
  rw [this, sr2lnkrfPh_lprod]

theorem sr2lnkrfPh_lgetD (f : ℕ → ℕ) {n j : ℕ} (hj : j < n) :
    ((List.range n).map f).getD j 1 = f j := by
  simp [List.getD_eq_getElem?_getD, hj]

/-- `us` as range maps. -/
theorem sr2lnkrfPh_us {us : List (ℕ × ℕ × ℕ)} {nb : ℕ} {LA LB LC : List ℕ} {ks : ℕ → ℕ}
    (hl : us.length = nb)
    (hus : ∀ g < nb, us[g]? = some (LA.getD g 0 ^ ks g, LB.getD g 0 ^ ks g, LC.getD g 0 ^ ks g)) :
    us.map (·.1) = (List.range nb).map (fun g => LA.getD g 0 ^ ks g) ∧
      us.map (·.2.1) = (List.range nb).map (fun g => LB.getD g 0 ^ ks g) ∧
      us.map (·.2.2) = (List.range nb).map (fun g => LC.getD g 0 ^ ks g) := by
  have hg : ∀ g (h : g < us.length), us[g] =
      (LA.getD g 0 ^ ks g, LB.getD g 0 ^ ks g, LC.getD g 0 ^ ks g) := fun g h => by
    have := hus g (by omega)
    rw [List.getElem?_eq_getElem h] at this
    exact Option.some.inj this
  refine ⟨List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_,
    List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_,
    List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_⟩ <;>
  · simp only [List.getElem_map, List.getElem_range]
    rw [hg i (by simpa using h1)]

theorem sr2lnkrfPh_tonat {z : ℤ} (h : z = 0 ∨ z = 1) : ((z.toNat : ℕ) : ℤ) = z := by
  rcases h with rfl | rfl <;> rfl

set_option maxHeartbeats 4000000 in
/-- **The `Φ` entries.** -/
theorem sr2lnkrfPh_math {us : List (ℕ × ℕ × ℕ)} {φs : ℕ → ℕ → ℕ → ℕ → ℤ} {nb : ℕ}
    {LA LB LC LO PSI : List ℕ} {ks : ℕ → ℕ} {ψ : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : us.length = nb)
    (hus : ∀ g < nb, us[g]? = some (LA.getD g 0 ^ ks g, LB.getD g 0 ^ ks g, LC.getD g 0 ^ ks g))
    (hφ : ∀ g < nb, φs g = sr2itPowTab (LA.getD g 0, LB.getD g 0, LC.getD g 0) (ks g) (ψ g))
    (hA : ∀ g < nb, 1 ≤ LA.getD g 0) (hB : ∀ g < nb, 1 ≤ LB.getD g 0)
    (hC : ∀ g < nb, 1 ≤ LC.getD g 0)
    (hψ : ∀ g < nb, ∀ x < LA.getD g 0, ∀ y < LB.getD g 0, ∀ z < LC.getD g 0,
      PSI.getD (LO.getD g 0 + ((x * LB.getD g 0 + y) * LC.getD g 0 + z)) 0 = (ψ g x y z).toNat)
    (hb : ∀ g < nb, ∀ x y z, ψ g x y z = 0 ∨ ψ g x y z = 1) :
    sr2itPhi us φs = (List.range (sr2lnkrfPhPr nb LA ks * sr2lnkrfPhPr nb LB ks *
      sr2lnkrfPhPr nb LC ks)).map fun i => (sr2lnkrfPhEv nb LA LB LC LO PSI ks i : ℤ) := by
  obtain ⟨e1, e2, e3⟩ := sr2lnkrfPh_us hl hus
  have p1 : (us.map (·.1)).prod = sr2lnkrfPhPr nb LA ks := by rw [e1, sr2lnkrfPh_lprod]; rfl
  have p2 : (us.map (·.2.1)).prod = sr2lnkrfPhPr nb LB ks := by rw [e2, sr2lnkrfPh_lprod]; rfl
  have p3 : (us.map (·.2.2)).prod = sr2lnkrfPhPr nb LC ks := by rw [e3, sr2lnkrfPh_lprod]; rfl
  have dA : ∀ x j, j < nb → incSplitDigit (us.map (·.1)) x j = sr2lnkrfPhGd nb LA ks x j :=
    fun x j hj => by
      unfold incSplitDigit sr2lnkrfPhGd sr2lnkrfPhSf
      rw [e1, sr2lnkrfPh_ldrop, sr2lnkrfPh_lgetD _ hj]
  have dB : ∀ x j, j < nb → incSplitDigit (us.map (·.2.1)) x j = sr2lnkrfPhGd nb LB ks x j :=
    fun x j hj => by
      unfold incSplitDigit sr2lnkrfPhGd sr2lnkrfPhSf
      rw [e2, sr2lnkrfPh_ldrop, sr2lnkrfPh_lgetD _ hj]
  have dC : ∀ x j, j < nb → incSplitDigit (us.map (·.2.2)) x j = sr2lnkrfPhGd nb LC ks x j :=
    fun x j hj => by
      unfold incSplitDigit sr2lnkrfPhGd sr2lnkrfPhSf
      rw [e3, sr2lnkrfPh_ldrop, sr2lnkrfPh_lgetD _ hj]
  unfold sr2itPhi
  rw [p1, p2, p3, hl]
  refine List.map_congr_left fun i _ => ?_
  unfold sr2lnkrfPhEv
  push_cast
  refine prod_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [hφ j hj, dA _ _ hj, dB _ _ hj, dC _ _ hj]
  unfold sr2itPowTab sr2lnkrfPhBj
  push_cast
  refine prod_congr rfl fun cc _ => ?_
  simp only [incDigit]
  have hA1 := hA j hj; have hB1 := hB j hj; have hC1 := hC j hj
  rw [hψ j hj _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)),
    sr2lnkrfPh_tonat (hb j hj _ _ _)]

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
# Nested kind RAM, frame writer: the `Φ` stage of an instance (`ModSr2LayNestedKindRamFrPhiC`)

Prefix `sr2lnkrfPh`. The constant tables of the nested frame (`L`, `nc`, `om` only), the library
`sr2lnkrfPhLib L nc om b iDiv` (7 procedures, top at `b + 6`, args `[KS, PHI, SC]`), and
**`sr2lnkrfPh_meets`**: with the copy counts `Γ.ks g` at `KS + g`, the top procedure writes
`Φ = sr2itPhi (sr2lnkfUs ent) Γ.phis` at `PHI` and returns `|Φ|`; it writes only in
`[PHI, PHI + |Φ|)` and `[SC, SC + sr2lnkrfPhS L nc Kc)`. Bounds depend on `L, nc, Kc` only.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Tab

variable (L : Sr2LaySpec) (nc : ℕ)

/-- The per-block dims of group `j`. -/
def sr2lnkrfPhU (j : ℕ) : ℕ × ℕ × ℕ := sr2lnklmU (sr2lnkTy L (sr2lnkpN L nc)) (sr2lnkM L) j

def sr2lnkrfPhLA : List ℕ := (List.range L.nb).map fun j => (sr2lnkrfPhU L nc j).1
def sr2lnkrfPhLB : List ℕ := (List.range L.nb).map fun j => (sr2lnkrfPhU L nc j).2.1
def sr2lnkrfPhLC : List ℕ := (List.range L.nb).map fun j => (sr2lnkrfPhU L nc j).2.2

/-- Size of the `ψ` table of group `j`. -/
def sr2lnkrfPhTL (j : ℕ) : ℕ :=
  (sr2lnkrfPhU L nc j).1 * (sr2lnkrfPhU L nc j).2.1 * (sr2lnkrfPhU L nc j).2.2

def sr2lnkrfPhLO : List ℕ := (List.range L.nb).map (sr2lnkrfCOff (sr2lnkrfPhTL L nc))

/-- The block table of group `j` (`1` on dense groups). -/
noncomputable def sr2lnkrfPhPsi (om : Sr2lnkxOm L nc) (j : ℕ) : ℕ → ℕ → ℕ → ℤ :=
  if sr2lnklmDense (sr2lnkTy L (sr2lnkpN L nc)) j then fun _ _ _ => 1 else
    (sr2lnkbRec (sr2lnksOT L nc j) (sr2lnksOS L nc j) (sr2lnksCH L nc j) (om j)).phi

/-- The concatenated block tables. -/
noncomputable def sr2lnkrfPhPSI (om : Sr2lnkxOm L nc) : List ℕ :=
  sr2lnkrfCat L.nb (sr2lnkrfPhTL L nc) fun j i =>
    (sr2lnkrfPhPsi L nc om j (i / (sr2lnkrfPhU L nc j).2.2 / (sr2lnkrfPhU L nc j).2.1)
      (i / (sr2lnkrfPhU L nc j).2.2 % (sr2lnkrfPhU L nc j).2.1)
      (i % (sr2lnkrfPhU L nc j).2.2)).toNat

/-- **The library** (7 procedures at `b`; top at `b + 6`). -/
noncomputable def sr2lnkrfPhLib (om : Sr2lnkxOm L nc) (b iDiv : ℕ) : List Stmt :=
  [sr2lakrfxBody (b + 1),
   sr2lnkrexBody 5 2 iDiv (b + 4) (b + 5)
     (sr2lnkrfPhEE L.nb (sr2lnkrfPhLA L nc) (sr2lnkrfPhLB L nc) (sr2lnkrfPhLC L nc)
       (sr2lnkrfPhLO L nc) (sr2lnkrfPhPSI L nc om)),
   sr2lakrfxBody (b + 3),
   sr2lnkrexBody 5 2 iDiv (b + 4) (b + 5)
     (sr2lnkrfPhNE L.nb (sr2lnkrfPhLA L nc) (sr2lnkrfPhLB L nc) (sr2lnkrfPhLC L nc)),
   paPow2Body, srLog2Body, sr2lnkrfPhTopBody b (b + 2)]

theorem sr2lnkrfPh_lib_len (om : Sr2lnkxOm L nc) (b iDiv : ℕ) :
    (sr2lnkrfPhLib L nc om b iDiv).length = 7 := rfl

/-- The value bound. -/
def sr2lnkrfPhY (Kc : ℕ) : ℕ :=
  ∏ j ∈ range L.nb, ((sr2lnkrfPhU L nc j).1 * (sr2lnkrfPhU L nc j).2.1 *
    (sr2lnkrfPhU L nc j).2.2) ^ Kc

/-- The table bound. -/
def sr2lnkrfPhZ (Kc : ℕ) : ℕ :=
  Kc + L.nb + sr2lnkrfCOff (sr2lnkrfPhTL L nc) L.nb +
    ∑ j ∈ range L.nb, ((sr2lnkrfPhU L nc j).1 + (sr2lnkrfPhU L nc j).2.1 +
      (sr2lnkrfPhU L nc j).2.2) + 1

/-- **Time** of the `Φ` stage. -/
def sr2lnkrfPhT (Kc : ℕ) : ℕ :=
  sr2lnkrfPhRT L.nb Kc (sr2lnkrfPhZ L nc Kc) (sr2lnkrfPhY L nc Kc)

/-- **Scratch** of the `Φ` stage, from `SC`. -/
def sr2lnkrfPhS (_L : Sr2LaySpec) (_nc _Kc : ℕ) : ℕ := 1 + sr2lnkrfPhD

/-- **Word** bound of the `Φ` stage: `sr2lnkrfPhW + space ≤ word`. -/
def sr2lnkrfPhW (Kc : ℕ) : ℕ := 64 * (sr2lnkrfPhY L nc Kc + Kc + sr2lnkrfPhZ L nc Kc + 2)

theorem sr2lnkrfPh_LA_getD {j : ℕ} (hj : j < L.nb) :
    (sr2lnkrfPhLA L nc).getD j 0 = (sr2lnkrfPhU L nc j).1 := by
  simp [sr2lnkrfPhLA, List.getD_eq_getElem?_getD, hj]

theorem sr2lnkrfPh_LB_getD {j : ℕ} (hj : j < L.nb) :
    (sr2lnkrfPhLB L nc).getD j 0 = (sr2lnkrfPhU L nc j).2.1 := by
  simp [sr2lnkrfPhLB, List.getD_eq_getElem?_getD, hj]

theorem sr2lnkrfPh_LC_getD {j : ℕ} (hj : j < L.nb) :
    (sr2lnkrfPhLC L nc).getD j 0 = (sr2lnkrfPhU L nc j).2.2 := by
  simp [sr2lnkrfPhLC, List.getD_eq_getElem?_getD, hj]

theorem sr2lnkrfPh_LO_getD {j : ℕ} (hj : j < L.nb) :
    (sr2lnkrfPhLO L nc).getD j 0 = sr2lnkrfCOff (sr2lnkrfPhTL L nc) j := by
  simp [sr2lnkrfPhLO, List.getD_eq_getElem?_getD, hj]

theorem sr2lnkrfPh_psi_bin (om : Sr2lnkxOm L nc) (j x y z : ℕ) :
    sr2lnkrfPhPsi L nc om j x y z = 0 ∨ sr2lnkrfPhPsi L nc om j x y z = 1 := by
  unfold sr2lnkrfPhPsi
  split_ifs
  · exact Or.inr rfl
  · exact Sr2IncRec.phi_bin _ _ _

theorem sr2lnkrfPh_PSI_le (om : Sr2lnkxOm L nc) : ∀ y ∈ sr2lnkrfPhPSI L nc om, y ≤ 1 := by
  intro y hy
  unfold sr2lnkrfPhPSI sr2lnkrfCat at hy
  simp only [List.mem_flatMap, List.mem_ofFn] at hy
  obtain ⟨j, -, i, rfl⟩ := hy
  rcases sr2lnkrfPh_psi_bin L nc om j (i / (sr2lnkrfPhU L nc j).2.2 / (sr2lnkrfPhU L nc j).2.1)
    (i / (sr2lnkrfPhU L nc j).2.2 % (sr2lnkrfPhU L nc j).2.1) (i % (sr2lnkrfPhU L nc j).2.2) with
    h | h <;> simp only [h] <;> decide

theorem sr2lnkrfPh_PSI_len (om : Sr2lnkxOm L nc) :
    (sr2lnkrfPhPSI L nc om).length = sr2lnkrfCOff (sr2lnkrfPhTL L nc) L.nb :=
  sr2lnkrf_cat_len _ _ _

theorem sr2lnkrfPh_dm {x y z B C : ℕ} (hy : y < B) (hz : z < C) :
    ((x * B + y) * C + z) / C / B = x ∧ ((x * B + y) * C + z) / C % B = y ∧
      ((x * B + y) * C + z) % C = z := by
  have d1 : ((x * B + y) * C + z) / C = x * B + y := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hz, zero_add]
  have d2 : ((x * B + y) * C + z) % C = z := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz]
  have d3 : (x * B + y) / B = x := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hy, zero_add]
  have d4 : (x * B + y) % B = y := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  rw [d1, d3, d4, d2]; exact ⟨rfl, rfl, rfl⟩

theorem sr2lnkrfPh_PSI_get (om : Sr2lnkxOm L nc) {j x y z : ℕ} (hj : j < L.nb)
    (hx : x < (sr2lnkrfPhU L nc j).1) (hy : y < (sr2lnkrfPhU L nc j).2.1)
    (hz : z < (sr2lnkrfPhU L nc j).2.2) :
    (sr2lnkrfPhPSI L nc om).getD (sr2lnkrfCOff (sr2lnkrfPhTL L nc) j +
      ((x * (sr2lnkrfPhU L nc j).2.1 + y) * (sr2lnkrfPhU L nc j).2.2 + z)) 0 =
      (sr2lnkrfPhPsi L nc om j x y z).toNat := by
  have i1 := Sr2lnkrexG.sr2lnkrfPh_mal hx hy
  have i2 := Sr2lnkrexG.sr2lnkrfPh_mal i1 hz
  unfold sr2lnkrfPhPSI
  rw [sr2lnkrf_cat_get _ _ hj i2]
  obtain ⟨d1, d2, d3⟩ := sr2lnkrfPh_dm (x := x) hy hz
  rw [d1, d2, d3]

end Tab

section Geo

variable {L : Sr2LaySpec} {nc : ℕ} {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc} {η : ℚ} {N : ℕ}
  {es : List ℕ} {om : Sr2lnkxOm L nc}

theorem sr2lnkrfPh_U_pos (hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc) (j : ℕ) :
    1 ≤ (sr2lnkrfPhU L nc j).1 ∧ 1 ≤ (sr2lnkrfPhU L nc j).2.1 ∧ 1 ≤ (sr2lnkrfPhU L nc j).2.2 := by
  unfold sr2lnkrfPhU
  cases hd : sr2lnklmDense (sr2lnkTy L (sr2lnkpN L nc)) j
  · have a := hcap.capA j hd
    have b := hcap.capB j hd
    have c := hcap.capC j hd
    have k16 := sr2lnkb_K_ge (sr2lnksOT L nc j) (sr2lnksOS L nc j) (sr2lnksCH L nc j)
    have p1 := Nat.one_le_two_pow (n := sr2lnksOT L nc j)
    have p2 := Nat.one_le_two_pow (n := sr2lnksOS L nc j + sr2lnksCH L nc j)
    have p3 := Nat.one_le_two_pow (n := sr2lnksOS L nc j)
    have p4 : 1 ≤ 2 ^ (sr2lnksOS L nc j + sr2lnksCH L nc j) *
        (2 * sr2lnkbK (sr2lnksOT L nc j) (sr2lnksOS L nc j) (sr2lnksCH L nc j)) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    exact ⟨by omega, by omega, by omega⟩
  · rw [sr2lnklm_dU _ _ _ hd]; exact ⟨le_rfl, le_rfl, le_rfl⟩

/-- The group tables are `ks`-fold powers of `sr2lnkrfPhPsi`. -/
theorem sr2lnkrfPh_phis (g : ℕ) :
    (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).phis g =
      sr2itPowTab (sr2lnkrfPhU L nc g) ((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks g)
        (sr2lnkrfPhPsi L nc om g) := by
  show (if sr2lnklmDense (sr2lnkTy L (sr2lnkpN L nc)) g then fun _ _ _ => 1 else _) = _
  unfold sr2lnkrfPhPsi
  cases hd : sr2lnklmDense (sr2lnkTy L (sr2lnkpN L nc)) g
  · rfl
  · funext a b c
    simp [sr2itPowTab]

theorem sr2lnkrfPh_PrABC_le {ks : ℕ → ℕ} {Kc : ℕ} (hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc)
    (hks : ∀ g, ks g ≤ Kc) :
    sr2lnkrfPhPr L.nb (sr2lnkrfPhLA L nc) ks * sr2lnkrfPhPr L.nb (sr2lnkrfPhLB L nc) ks *
      sr2lnkrfPhPr L.nb (sr2lnkrfPhLC L nc) ks ≤ sr2lnkrfPhY L nc Kc := by
  unfold sr2lnkrfPhPr sr2lnkrfPhY
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => Nat.zero_le _) fun j hj => ?_
  rw [mem_range] at hj
  rw [sr2lnkrfPh_LA_getD L nc hj, sr2lnkrfPh_LB_getD L nc hj, sr2lnkrfPh_LC_getD L nc hj,
    ← mul_pow, ← mul_pow]
  obtain ⟨a, b, c⟩ := sr2lnkrfPh_U_pos hcap j
  exact Nat.pow_le_pow_right (Nat.mul_pos (Nat.mul_pos a b) c) (hks j)

set_option maxHeartbeats 8000000 in
/-- **The `Φ` stage of the nested frame.** -/
theorem sr2lnkrfPh_meets {lim : Limits} {P : Program} {b iDiv dp : ℕ} {μ : ℕ → ℤ}
    {KS PHI SC : ℕ}
    (hLib : ∀ i < (sr2lnkrfPhLib L nc om b iDiv).length,
      P[b + i]? = (sr2lnkrfPhLib L nc om b iDiv)[i]?)
    (hdv : P[iDiv]? = some srDivNatBody)
    (hKS : ∀ g < L.nb, μ (KS + g) = ((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks g : ℤ))
    (hK : KS + L.nb ≤ PHI ∨
      PHI + (sr2itPhi (sr2lnkfUs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
        (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).phis).length ≤ KS)
    (hKSC : KS + L.nb ≤ SC)
    (hS : PHI + (sr2itPhi (sr2lnkfUs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
      (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).phis).length ≤ SC)
    (hsp : SC + sr2lnkrfPhS L nc (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).Kc ≤
      lim.space)
    (hw : ((sr2lnkrfPhW L nc (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).Kc +
      lim.space : ℕ) : ℤ) ≤ lim.word)
    (hd : dp + 2 < lim.depth) :
    Meets lim P (b + 6) dp [(KS : ℤ), (PHI : ℤ), (SC : ℤ)] μ
      (sr2lnkrfPhT L nc (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).Kc)
      (fun r μ' =>
        r = ((sr2itPhi (sr2lnkfUs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
          (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).phis).length : ℤ) ∧
        Seg μ' PHI (sr2itPhi (sr2lnkfUs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
          (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).phis) ∧
        (∀ x < PHI, μ' x = μ x) ∧
        ∀ x, PHI + (sr2itPhi (sr2lnkfUs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
          (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).phis).length ≤ x → x < SC →
          μ' x = μ x) := by
  set LA := sr2lnkrfPhLA L nc
  set LB := sr2lnkrfPhLB L nc
  set LC := sr2lnkrfPhLC L nc
  set LO := sr2lnkrfPhLO L nc
  set PSI := sr2lnkrfPhPSI L nc om
  set Y := sr2lnkrfPhY L nc (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).Kc with hY
  set Z := sr2lnkrfPhZ L nc (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).Kc with hZ
  -- the program
  have hl : ∀ i (h : i < 7), P[b + i]? = (sr2lnkrfPhLib L nc om b iDiv)[i]? := fun i h => hLib i h
  have hProg : Sr2lnkrfPhProg P L.nb LA LB LC LO PSI b (b + 1) (b + 2) (b + 3) iDiv (b + 4)
      (b + 5) :=
    { phi := by simpa [sr2lnkrfPhLib] using hl 0 (by omega)
      ephi := by simpa [sr2lnkrfPhLib] using hl 1 (by omega)
      cnt := by simpa [sr2lnkrfPhLib] using hl 2 (by omega)
      ecnt := by simpa [sr2lnkrfPhLib] using hl 3 (by omega)
      div := hdv
      pow := by simpa [sr2lnkrfPhLib] using hl 4 (by omega)
      log := by simpa [sr2lnkrfPhLib] using hl 5 (by omega) }
  have htop : P[b + 6]? = some (sr2lnkrfPhTopBody b (b + 2)) := by simpa [sr2lnkrfPhLib] using hl 6 (by omega)
  -- the math
  have hpos := sr2lnkrfPh_U_pos hcap
  have hA1 : ∀ m < L.nb, 1 ≤ LA.getD m 0 := fun m hm => by
    rw [sr2lnkrfPh_LA_getD L nc hm]; exact (hpos m).1
  have hB1 : ∀ m < L.nb, 1 ≤ LB.getD m 0 := fun m hm => by
    rw [sr2lnkrfPh_LB_getD L nc hm]; exact (hpos m).2.1
  have hC1 : ∀ m < L.nb, 1 ≤ LC.getD m 0 := fun m hm => by
    rw [sr2lnkrfPh_LC_getD L nc hm]; exact (hpos m).2.2
  have hlen : (sr2lnkfUs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)).length = L.nb := sr2lnks_G L _ nc η N es
  have hΦ := sr2lnkrfPh_math (us := sr2lnkfUs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)) (φs := (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).phis) (LO := LO) (PSI := PSI)
    (ks := (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks) (ψ := sr2lnkrfPhPsi L nc om) hlen
    (fun g hg => by
      rw [sr2lnkrfPh_LA_getD L nc hg, sr2lnkrfPh_LB_getD L nc hg, sr2lnkrfPh_LC_getD L nc hg]
      exact sr2lnklm_us_getD (sr2lnkTy L (sr2lnkpN L nc)) (sr2lnksKs L nc η N es) (sr2lnkM L) hg)
    (fun g hg => by
      rw [sr2lnkrfPh_LA_getD L nc hg, sr2lnkrfPh_LB_getD L nc hg, sr2lnkrfPh_LC_getD L nc hg]
      exact sr2lnkrfPh_phis (hcap := hcap) (η := η) (N := N) (es := es) (om := om) g)
    hA1 hB1 hC1
    (fun g hg x hx y hy z hz => by
      rw [sr2lnkrfPh_LA_getD L nc hg] at hx
      rw [sr2lnkrfPh_LB_getD L nc hg] at hy ⊢
      rw [sr2lnkrfPh_LC_getD L nc hg] at hz ⊢
      rw [sr2lnkrfPh_LO_getD L nc hg]
      exact sr2lnkrfPh_PSI_get L nc om hg hx hy hz)
    (fun g _ x y z => sr2lnkrfPh_psi_bin L nc om g x y z)
  set Φ := sr2itPhi (sr2lnkfUs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)) (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).phis with hΦdef
  have hNle := sr2lnkrfPh_PrABC_le (ks := (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks) hcap (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks_le
  have hΦl : Φ.length = sr2lnkrfPhPr L.nb LA (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks * sr2lnkrfPhPr L.nb LB (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks *
      sr2lnkrfPhPr L.nb LC (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks := by rw [hΦ]; simp
  have hΦg : ∀ i < Φ.length, Φ.getD i 0 = (sr2lnkrfPhEv L.nb LA LB LC LO PSI (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks i : ℤ) :=
    fun i hi => by
      rw [hΦl] at hi
      rw [hΦ]; simp [List.getD_eq_getElem?_getD, hi]
  -- the bounds
  have pA1 := sr2lnkrfPh_pr_pos (ks := (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks) hA1
  have pB1 := sr2lnkrfPh_pr_pos (ks := (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks) hB1
  have pC1 := sr2lnkrfPh_pr_pos (ks := (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks) hC1
  have pA : sr2lnkrfPhPr L.nb LA (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks ≤ Y := le_trans (by
    calc sr2lnkrfPhPr L.nb LA (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks ≤ sr2lnkrfPhPr L.nb LA (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks * sr2lnkrfPhPr L.nb LB (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks :=
          Nat.le_mul_of_pos_right _ pB1
      _ ≤ _ := Nat.le_mul_of_pos_right _ pC1) hNle
  have pB : sr2lnkrfPhPr L.nb LB (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks ≤ Y := le_trans (by
    calc sr2lnkrfPhPr L.nb LB (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks ≤ sr2lnkrfPhPr L.nb LA (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks * sr2lnkrfPhPr L.nb LB (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks :=
          Nat.le_mul_of_pos_left _ pA1
      _ ≤ _ := Nat.le_mul_of_pos_right _ pC1) hNle
  have pC : sr2lnkrfPhPr L.nb LC (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks ≤ Y :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos pA1 pB1)) hNle
  have hsum : ∀ j < L.nb, (sr2lnkrfPhU L nc j).1 + (sr2lnkrfPhU L nc j).2.1 +
      (sr2lnkrfPhU L nc j).2.2 ≤ Z := fun j hj => by
    have := single_le_sum (f := fun j => (sr2lnkrfPhU L nc j).1 + (sr2lnkrfPhU L nc j).2.1 +
      (sr2lnkrfPhU L nc j).2.2) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)
    simp only [hZ, sr2lnkrfPhZ]; omega
  have hoffZ : sr2lnkrfCOff (sr2lnkrfPhTL L nc) L.nb ≤ Z := by simp only [hZ, sr2lnkrfPhZ]; omega
  have hnbZ : L.nb ≤ Z := by simp only [hZ, sr2lnkrfPhZ]; omega
  have hKZ : (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).Kc ≤ Z := by simp only [hZ, sr2lnkrfPhZ]; omega
  have memA : ∀ y ∈ LA, y ≤ Z := fun y hy => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    have := hsum j (List.mem_range.mp hj); omega
  have memB : ∀ y ∈ LB, y ≤ Z := fun y hy => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    have := hsum j (List.mem_range.mp hj); omega
  have memC : ∀ y ∈ LC, y ≤ Z := fun y hy => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    have := hsum j (List.mem_range.mp hj); omega
  have memO : ∀ y ∈ LO, y ≤ Z := fun y hy => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    have := sr2lnkrf_coff_mono (sr2lnkrfPhTL L nc) (List.mem_range.mp hj); omega
  have hPl : PSI.length = sr2lnkrfCOff (sr2lnkrfPhTL L nc) L.nb := sr2lnkrfPh_PSI_len L nc om
  have hS' : sr2lnkrfPhS L nc (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).Kc = 1 + sr2lnkrfPhD := rfl
  have H : Sr2lnkrfPhH μ lim.space SC L.nb LA LB LC LO PSI (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks KS (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).Kc Y (lim.space + (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).Kc) Z :=
    { mks := hKS
      kS := by omega
      kP := hKSC
      kK := fun m _ => (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks_le m
      A1 := hA1
      B1 := hB1
      C1 := hC1
      AZ := memA
      BZ := memB
      CZ := memC
      OZ := memO
      PZ := sr2lnkrfPh_PSI_le L nc om
      Al := by simp [LA, sr2lnkrfPhLA]; omega
      Bl := by simp [LB, sr2lnkrfPhLB]; omega
      Cl := by simp [LC, sr2lnkrfPhLC]; omega
      Ol := by simp [LO, sr2lnkrfPhLO]; omega
      Pl := by omega
      off := fun m hm => by
        rw [sr2lnkrfPh_LO_getD L nc hm, sr2lnkrfPh_LA_getD L nc hm, sr2lnkrfPh_LB_getD L nc hm,
          sr2lnkrfPh_LC_getD L nc hm, hPl]
        exact sr2lnkrf_coff_mono (sr2lnkrfPhTL L nc) hm
      pA := pA
      pB := pB
      pC := pC
      KSZ := by omega
      KZ := hKZ }
  have hW : ((64 * (Y + Z + 2) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by unfold sr2lnkrfPhW at hw; exact_mod_cast (show 64 * (Y + Z + 2)
      ≤ 64 * (Y + (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).Kc + Z + 2) + lim.space by omega)) hw
  have hV : ((Y + (lim.space + (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).Kc) + Z + 2 : ℕ) : ℤ)
      ≤ lim.word :=
    le_trans (by unfold sr2lnkrfPhW at hw; exact_mod_cast (show Y + (lim.space +
      (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).Kc) + Z + 2
      ≤ 64 * (Y + (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).Kc + Z + 2) + lim.space by omega)) hw
  exact sr2lnkrfPh_top_meets htop hProg H hNle hΦl hΦg hK hS (by omega) hW hV hd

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
# Nested kind RAM, frame writer: a two-index fill with the full frame (`ModSr2LayNestedKindRamFrWrFl`)

Prefix `sr2lnkrfWr`. Family-agnostic. `sr2lnkrfWrFlBody iE` (args `[n1, n2, TAB, PB, CTX]`)
runs one flat loop over `i < n1·n2` with the counters `l₁ = i / n2`, `l₂ = i % n2` (no division)
and stores `TAB[i] := e(l₁, l₂)`, where `e` is the expression procedure
`sr2lnkrexBody 7 6 iDiv iPow iLog e` called with `[0, 0, 0, l₁, l₂, CTX, PB]` (the argument
shape of the Ed staging expressions, ModSr2LayNestedKindRamEdSg: `l₁` at level 3, `l₂` at 4, the
context record at 5).

Unlike `sr2lkrf2` (ModSr2LayVisKindProjRamFrLp), the expression may read memory **above** its
block `[PB, PB + D)` (the param block of a consumer sits there, `Sr2lnkrexrH.kB`): every cell
outside the block and the table is kept, and the value hypothesis is asked for every memory that
agrees with the input there (**`sr2lnkrfWrFl_meets`**). Time `sr2lnkrfWrFlT n1 n2 tE`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The loop body. Locals: `0 n1, 1 n2, 2 TAB, 3 PB, 4 CTX, 5 i, 6 l₁, 7 l₂, 8 n1·n2,
9 value`. -/
def sr2lnkrfWrFlRound (iE : ℕ) : Stmt :=
  .call iE [k 0, k 0, k 0, v 6, v 7, v 4, v 3] 9 ;; (.store (v 2 +' v 5) (v 9) ;;
  .ite (.eq (v 7 +' k 1) (v 1)) (.set 7 (k 0) ;; .set 6 (v 6 +' k 1)) (.set 7 (v 7 +' k 1)))

/-- **The two-index fill procedure.** -/
def sr2lnkrfWrFlBody (iE : ℕ) : Stmt :=
  .set 8 (v 0 *' v 1) ;; (.set 6 (k 0) ;; (.set 7 (k 0) ;;
  (Stmt.for 5 (v 8) (sr2lnkrfWrFlRound iE) ;; .set 0 (k 0))))

/-- Time of the fill. -/
def sr2lnkrfWrFlT (n1 n2 tE : ℕ) : ℕ := n1 * n2 * (tE + 200) + 30

/-- The cells kept by the fill: outside the block and outside the table. -/
def Sr2lnkrfWrFlOut (PB D TAB n a : ℕ) : Prop :=
  (a < PB ∨ PB + D ≤ a) ∧ (a < TAB ∨ TAB + n ≤ a)

/-- The expression call in the form of the round. -/
theorem sr2lnkrfWrFl_call {lim : Limits} {P : Program} {dp iE iDiv iPow iLog PB D : ℕ}
    {e : Sr2lnkrexE} (hE : P[iE]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog e))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {l₁ l₂ CTX val t : ℕ}
    (hD : 7 + sr2lnkrexDep e ≤ D) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : dp < lim.depth)
    (hG : Sr2lnkrexG lim.word lim.space PB D
      (sr2lnkrtEdIn PB [(0 : ℤ), (0 : ℤ), (0 : ℤ), (l₁ : ℤ), (l₂ : ℤ), (CTX : ℤ), (PB : ℤ)] μ) e
        [0, 0, 0, l₁, l₂, CTX, PB] val t) :
    Meets lim P iE dp [(0 : ℤ), (0 : ℤ), (0 : ℤ), (l₁ : ℤ), (l₂ : ℤ), (CTX : ℤ), (PB : ℤ)] μ (t + 90)
      fun res μ' => res = (val : ℤ) ∧ ∀ a, (a < PB ∨ PB + D ≤ a) → μ' a = μ a := by
  have h := sr2lnkrtEdRx_meets (lim := lim) (P := P) (dp := dp) (na := 7) (pb := 6)
    (args := [0, 0, 0, l₁, l₂, CTX, PB]) (μ := μ) (val := val) (t := t) hE hdiv hpow hlog rfl
    (by norm_num) rfl hD hsp hsw hd (by simpa using hG)
  simp only [List.map_cons, List.map_nil] at h
  exact h.mono (by omega) fun _ _ h => h

set_option maxHeartbeats 8000000 in
/-- **The two-index fill meets** its contract. -/
theorem sr2lnkrfWrFl_meets {lim : Limits} {P : Program} {p iE iDiv iPow iLog d D : ℕ}
    {e : Sr2lnkrexE} (hp : P[p]? = some (sr2lnkrfWrFlBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog e))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {n1 n2 TAB PB CTX tE : ℕ} {f : ℕ → ℕ → ℕ}
    (hTB : TAB + n1 * n2 ≤ PB ∨ PB + D ≤ TAB) (hTS : TAB + n1 * n2 ≤ lim.space)
    (hD : 7 + sr2lnkrexDep e ≤ D) (hsp : PB + D ≤ lim.space) (hC : CTX ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hval : ∀ l₁ < n1, ∀ l₂ < n2, ∀ ν : ℕ → ℤ,
      (∀ a, Sr2lnkrfWrFlOut PB D TAB (n1 * n2) a → ν a = μ a) →
      Sr2lnkrexG lim.word lim.space PB D ν e [0, 0, 0, l₁, l₂, CTX, PB] (f l₁ l₂) tE) :
    Meets lim P p d [(n1 : ℤ), (n2 : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lnkrfWrFlT n1 n2 tE)
      fun res μ' => res = 0 ∧
        (∀ l₁ < n1, ∀ l₂ < n2, μ' (TAB + (l₁ * n2 + l₂)) = (f l₁ l₂ : ℤ)) ∧
        ∀ a, Sr2lnkrfWrFlOut PB D TAB (n1 * n2) a → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lnkrfWrFlBody sr2lnkrfWrFlT
  have hspz : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hnn : n1 * n2 ≤ lim.space := by omega
  have hnnz : ((n1 : ℤ) * n2) ≤ lim.space := by exact_mod_cast hnn
  have hnT0 : (0 : ℤ) ≤ (n1 : ℤ) * n2 := by positivity
  light_set ((n1 : ℤ) * n2)
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  let I : ℕ → State → Prop := fun i σ => ∃ μ' : ℕ → ℤ, ∃ z : ℤ,
    σ = ⟨frame [(n1 : ℤ), (n2 : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ), (i : ℤ),
      ((i / n2 : ℕ) : ℤ), ((i % n2 : ℕ) : ℤ), (n1 : ℤ) * n2, z], μ'⟩ ∧
      (∀ i' < i, μ' (TAB + i') = (f (i' / n2) (i' % n2) : ℤ)) ∧
      ∀ a, (a < PB ∨ PB + D ≤ a) → (a < TAB ∨ TAB + i ≤ a) → μ' a = μ a
  refine Ends.next (n1 * n2 * (tE + 200) + 10)
    (Ends.for I (n1 * n2) (tE + 180) ?start ?round ?done ?bound
    (by push_cast; omega) (by simp only [Expr.cost]; ring_nf; omega))
    (by simp only [Expr.cost]; omega)
  case start =>
    refine ⟨μ, 0, ?_, fun i' hi' => absurd hi' (Nat.not_lt_zero _), fun a _ _ => rfl⟩
    simp only [State.mk.injEq, and_true]
    rw [update_frame_setLocal]
    funext i
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [frame]
  case bound =>
    rintro i σ hi - ⟨μ', z, rfl, -⟩
    simp [frame]
  case done =>
    rintro σ - ⟨μ', z, rfl, hG1, hG2⟩
    refine Ends.setLast ?_ (by simp; linarith) (by simp [Expr.cost])
    refine ⟨by simp, fun l₁ hl₁ l₂ hl₂ => ?_, fun a ⟨ha1, ha2⟩ => hG2 a ha1 ha2⟩
    have hlt : l₁ * n2 + l₂ < n1 * n2 := by
      have := sr2lvkdsl_mul n2 hl₁; omega
    have e := hG1 _ hlt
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
    have hTi : TAB + i + 1 ≤ lim.space := by omega
    have hagr : ∀ a, Sr2lnkrfWrFlOut PB D TAB (n1 * n2) a →
        sr2lnkrtEdIn PB [(0 : ℤ), (0 : ℤ), (0 : ℤ), ((i / n2 : ℕ) : ℤ), ((i % n2 : ℕ) : ℤ), (CTX : ℤ), (PB : ℤ)] μ' a =
          μ a := fun a ⟨ha1, ha2⟩ => by
      have hna : a < PB ∨ PB + 7 ≤ a := by
        rcases ha1 with h | h
        · exact Or.inl h
        · right; have := sr2lnkrex_dep_pos e; omega
      rw [sr2lnkrtEd_in_out (by simpa using hna)]
      exact hG2 a ha1 (by rcases ha2 with h | h; exact Or.inl h; exact Or.inr (by omega))
    have hGv := hval (i / n2) hl₁ (i % n2) hl₂ _ hagr
    have hcall := sr2lnkrfWrFl_call (lim := lim) (P := P) (dp := d + 1) (μ := μ')
      (l₁ := i / n2) (l₂ := i % n2) (CTX := CTX) (val := f (i / n2) (i % n2)) (t := tE)
      hE hdiv hpow hlog hD hsp hsw (by omega) hGv
    have hfW : ((f (i / n2) (i % n2) : ℕ) : ℤ) ≤ lim.word := hGv.le
    have hq1 : ((i / n2 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show i / n2 ≤ lim.space by
      have : i / n2 ≤ i := Nat.div_le_self _ _; omega)
    have hq2 : ((i % n2 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show i % n2 ≤ lim.space by
      have : i % n2 ≤ i := Nat.mod_le _ _; omega)
    have hCz : (CTX : ℤ) ≤ lim.space := by exact_mod_cast hC
    have hPz : (PB : ℤ) ≤ lim.space := by exact_mod_cast (show PB ≤ lim.space by omega)
    light_call hcall with r1 μ1 ⟨hr1, hP2⟩
    subst hr1
    have hTz : ((TAB + i : ℕ) : ℤ) = (TAB : ℤ) + (i : ℤ) := by push_cast; ring
    light_store (TAB + i) ((f (i / n2) (i % n2) : ℕ) : ℤ) using hTz
    set μ2 := Function.update μ1 (TAB + i) ((f (i / n2) (i % n2) : ℕ) : ℤ) with hμ2
    have hmem : (∀ i' < i + 1, μ2 (TAB + i') = (f (i' / n2) (i' % n2) : ℤ)) ∧
        ∀ a, (a < PB ∨ PB + D ≤ a) → (a < TAB ∨ TAB + (i + 1) ≤ a) → μ2 a = μ a := by
      refine ⟨fun i' hi' => ?_, fun a ha1 ha2 => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | rfl
        · have hne : TAB + i' ≠ TAB + i := by omega
          rw [hμ2, Function.update_of_ne hne]
          have hout : TAB + i' < PB ∨ PB + D ≤ TAB + i' := by omega
          rw [hP2 _ hout]
          exact hG1 i' h
        · rw [hμ2, Function.update_self]
      · have hne : a ≠ TAB + i := by omega
        rw [hμ2, Function.update_of_ne hne, hP2 a ha1]
        exact hG2 a ha1 (by omega)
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
      refine ⟨by simp, μ2, ((f (i / n2) (i % n2) : ℕ) : ℤ), ?_, hmem.1, hmem.2⟩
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
      refine ⟨by simp, μ2, ((f (i / n2) (i % n2) : ℕ) : ℤ), ?_, hmem.1, hmem.2⟩
      simp only [State.mk.injEq, and_true]
      rw [update_frame_setLocal]
      simp only [setLocal, e1, e2]
      push_cast
      rfl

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
# Nested kind RAM, frame writer: the prelude and the class expression (`ModSr2LayNestedKindRamFrWrCl`)

Prefix `sr2lnkrfWr`. The fill expressions of the frame tables are called with
`[0, 0, 0, l₁, l₂, C, PB]` (ModSr2LayNestedKindRamFrWrFl), the argument shape of the Ed staging
expressions (context record `C`: cell 6 the param base `P`, cell 7 `FR`, cell 8 `POOL`).
* `sr2lnkrfWrClE mo FA Λ = sr2lnkrtEdSgPre mo (sr2lnkrfWrClB FA Λ)`: the **class**
  `tag t a + PA · v` of the point `(v, a)` (levels 3, 4), with `PA = μ (P + 3)`, after the Ed
  staging prefix (ModSr2LayNestedKindRamEdSg, levels `7 … 13` = `P, t, Kc, FR, nT, nF, nB`);
  **`Sr2lnkrexG.sr2lnkrfWrCl`** (the body).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- **The class body** (after the staging prefix `sr2lnkrtEdSgPre`, environment length `14`):
row word `v` at level 3, pool word `a` at level 4, `PA = ν (P + 3)`. -/
def sr2lnkrfWrClB (FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) : Sr2lnkrexE :=
  .add (sr2lnkrtEdStTgE FA Λ 14 4) (.mul (sr2lnkrtEdSgRd 7 3) (.v 3))

/-- **The class expression** (args `[0, 0, 0, v, a, C, PB]`). -/
def sr2lnkrfWrClE (mo : ℕ) (FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) : Sr2lnkrexE :=
  sr2lnkrtEdSgPre mo (sr2lnkrfWrClB FA Λ)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The class** `tag t a + PA · v` of the point `(v, a)`. -/
theorem sr2lnkrfWrCl {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {FA : Sr2lnkrexrF}
    {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ} (HA : Sr2lnkrefkH Γ FA Λ ks wm) {env : List ℕ}
    {P t : ℕ} (H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks) (hlP : Λ.lP = 7) {v a X : ℕ}
    (hℓ : env.length = 14) (vv : env.getD 3 0 = v) (va : env.getD 4 0 = a) (haX : a ≤ X)
    (hP3 : ν (P + 3) = Γ.PA t) (hP3S : P + 3 < S)
    (hW : ((16 * sr2lnkrtEdStM (t * Λ.G * Γ.Kc * 5) 0 Γ.Kc Λ.G t FA.wl.length 0 wm
      (FA.bs Λ t Γ.Kc ks).prod 0 X : ℕ) : ℤ) ≤ W)
    (hWc : ((Γ.PA t * (v + 1) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfWrClB FA Λ) env (Γ.tag t a + Γ.PA t * v)
      (sr2lnkrtEdStTgT (t * Λ.G * Γ.Kc * 5) FA.wl.length wm X (FA.bs Λ t Γ.Kc ks).prod + 120) := by
  have hSW := H.SW
  have hSn : ∀ n : ℕ, n < S → (n : ℤ) ≤ W := fun n h => le_trans (by exact_mod_cast h.le) hSW
  have hPA : Γ.PA t * v ≤ Γ.PA t * (v + 1) := Nat.mul_le_mul_left _ (Nat.le_succ v)
  have htl := Γ.tag_lt t a
  have hPv : Γ.tag t a + Γ.PA t * v ≤ Γ.PA t * (v + 1) := by rw [Nat.mul_succ]; omega
  have hWn : ∀ y : ℕ, y ≤ Γ.PA t * (v + 1) → (y : ℤ) ≤ W :=
    fun y hy => le_trans (by exact_mod_cast hy) hWc
  have gT := sr2lnkrtEdSt_tg HA.nA H hℓ (by omega) va haX HA.mA hW
  have e : Γ.tag t a = sr2itEncS (FA.bs Λ t Γ.Kc ks) fun i =>
      (if i % 5 < 2 then incSplitDigit (FA.bs Λ t Γ.Kc ks) a i else 0) %
        (FA.bs Λ t Γ.Kc ks).getD i 1 := by
    rw [HA.bsA t]; exact sr2lnkrtEdSt_tg_eq (Γ := Γ) t a
  rw [← e] at gT
  have g3 := sr2lnkrtEdRx_cx (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (lC := 7) (k := 3)
    (by omega) (by rw [← hlP]; exact H.vP) hP3S (Or.inr (by have := H.kB; omega)) hP3 (hWn _ (by
      have : Γ.PA t ≤ Γ.PA t * (v + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos v)
      omega)) hSW
  have gv := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 3) (by omega) vv
    (hWn v (by
      have : 0 < Γ.PA t := lt_of_le_of_lt (Nat.zero_le _) htl
      have : v + 1 ≤ Γ.PA t * (v + 1) := Nat.le_mul_of_pos_left _ this
      omega))
  have gm := mul g3 gv (hWn _ hPA)
  exact (add gT gm (hWn _ hPv)).mono (by omega)

theorem sr2lnkrfWr_gd {env : List ℕ} (xs : List ℕ) (hl : env.length = 7) (k : ℕ) :
    (env ++ xs).getD (7 + k) 0 = xs.getD k 0 := by
  rw [← hl]; exact sr2lnkrexm_getD_app _ _ _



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
# Nested kind RAM, frame writer: the flat Horner codes as expressions (`ModSr2LayNestedKindRamFrWrHo`)

Prefix `sr2lnkrfWr`. Generic. The bin, row and middle numbers are flat Horner values
`sr2lnkrfHo pre (sr2lnkrfFR G Kc ks u) (sr2lnkrfFD t G Kc ks dn b) (t·G·Kc)`
(`sr2lnkrf_fenc_flat`, ModSr2LayNestedKindRamFrBin).
* **`Sr2lnkrexG.sr2lnkrfWr_ho`**: a `fold` loop whose body steps the Horner value computes it.
* `sr2lnkrfWrBkE Λ UL DN Wt Me κ X Y Z ℓ`: the **step** at flat position `p` (level `ℓ`) and
  accumulator `acc` (level `ℓ + 1`): with `c' = p % Kc`, `g = p / Kc % G`, `s' = p / Kc / G`,
  `k = ks g` (param block), it returns `acc · R + Dg` where `R = UL[g]` on real copies
  (`c' < k`), else `1`, and `Dg` is `0` off real sparse copies (`DN[g] ≠ 0` means dense), else
  the table entry `Wt[Me[5g+κ] + (x · Me[5g+3] + y) · Me[5g+4] + z]` of the fields `x, y, z`
  (expressions `X, Y, Z` at the block `s = t − 1 − s'` (level `ℓ + 6`), `g` (level `ℓ + 3`),
  `c = k − 1 − c'` (level `ℓ + 7`)) (**`Sr2lnkrexG.sr2lnkrfWr_bk`**).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- Entry `5 g + i` of the meta table (`g` at level `lg`). -/
def sr2lnkrfWrMe (Me : List ℕ) (lg i : ℕ) : Sr2lnkrexE := tab Me (add (mul (c 5) (v lg)) (c i))

/-- The digit of a real sparse copy (environment length `ℓ + 6`). -/
def sr2lnkrfWrDgE (Wt Me : List ℕ) (κ : ℕ) (X Y Z : Sr2lnkrexE) (ℓ : ℕ) : Sr2lnkrexE :=
  tab Wt (add (sr2lnkrfWrMe Me (ℓ + 3) κ)
    (add (mul (add (mul X (sr2lnkrfWrMe Me (ℓ + 3) 3)) Y) (sr2lnkrfWrMe Me (ℓ + 3) 4)) Z))

/-- The digit of a real sparse copy with its block coordinates `s` (level `ℓ + 6`) and `c`
(level `ℓ + 7`) (environment length `ℓ + 6`). -/
def sr2lnkrfWrDlE (Λ : Sr2lnkrexrL) (Wt Me : List ℕ) (κ : ℕ) (X Y Z : Sr2lnkrexE) (ℓ : ℕ) :
    Sr2lnkrexE :=
  lett (sub (sub (v Λ.lt) (c 1)) (v (ℓ + 4)))
    (lett (sub (sub (v (ℓ + 5)) (c 1)) (v (ℓ + 2))) (sr2lnkrfWrDgE Wt Me κ X Y Z ℓ))

/-- **The Horner step** at position `p` (level `ℓ`), accumulator at level `ℓ + 1`. -/
def sr2lnkrfWrBkE (Λ : Sr2lnkrexrL) (UL DN Wt Me : List ℕ) (κ : ℕ) (X Y Z : Sr2lnkrexE)
    (ℓ : ℕ) : Sr2lnkrexE :=
  lett (sr2lnkrexmMd (ℓ + 2) (v ℓ) (v Λ.lK))
  (lett (sr2lnkrexmMd (ℓ + 3) (Sr2lnkrexE.div (v ℓ) (v Λ.lK)) (c Λ.G))
  (lett (Sr2lnkrexE.div (Sr2lnkrexE.div (v ℓ) (v Λ.lK)) (c Λ.G))
  (lett (ld (add (v Λ.lP) (add (c Λ.kOff) (v (ℓ + 3)))))
  (add (mul (v (ℓ + 1)) (Sr2lnkrexE.lt (v (ℓ + 2)) (v (ℓ + 5)) (tab UL (v (ℓ + 3))) (c 1)))
    (Sr2lnkrexE.lt (v (ℓ + 2)) (v (ℓ + 5))
      (Sr2lnkrexE.eq (tab DN (v (ℓ + 3))) (c 0) (sr2lnkrfWrDlE Λ Wt Me κ X Y Z ℓ) (c 0))
      (c 0))))))

/-- The table value of the digit. -/
def sr2lnkrfWrDg (Wt Me : List ℕ) (κ g x y z : ℕ) : ℕ :=
  Wt.getD (Me.getD (5 * g + κ) 0 + ((x * Me.getD (5 * g + 3) 0 + y) * Me.getD (5 * g + 4) 0 + z)) 0

/-- The time of the step. -/
def sr2lnkrfWrBkT (UL DN Wt Me : List ℕ) (m tX tY tZ : ℕ) : ℕ :=
  tX + tY + tZ + 15 * (UL.length + DN.length + Wt.length + 3 * Me.length) + 300 * m + 5000

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

/-- **The Horner loop.** -/
theorem sr2lnkrfWr_ho {n z b : Sr2lnkrexE} {m pre tz tn tb : ℕ} {r d : ℕ → ℕ}
    (hz : Sr2lnkrexG W S PB D ν z env pre tz) (hn : Sr2lnkrexG W S PB D ν n env m tn)
    (hm : (m : ℤ) + 1 ≤ W)
    (hb : ∀ j < m, Sr2lnkrexG W S PB D ν b (env ++ [j, sr2lnkrfHo pre r d j])
      (sr2lnkrfHo pre r d (j + 1)) tb)
    (hW : ∀ j < m, ((sr2lnkrfHo pre r d (j + 1) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.red .fold n z b) env (sr2lnkrfHo pre r d m)
      (tz + tn + 30 + m * (tb + 50)) :=
  red (fun j => sr2lnkrfHo pre r d j) hz hn hm rfl fun j hj =>
    ⟨sr2lnkrfHo pre r d (j + 1), hb j hj, rfl, hW j hj⟩

theorem sr2lnkrfWr_at {ℓ : ℕ} (hℓ : env.length = ℓ) (xs : List ℕ) (k : ℕ) :
    (env ++ xs).getD (ℓ + k) 0 = xs.getD k 0 := by
  subst hℓ; exact sr2lnkrexm_getD_app _ _ _

theorem sr2lnkrfWr_lett {a b : Sr2lnkrexE} {xs : List ℕ} {x y ta tb : ℕ}
    (ha : Sr2lnkrexG W S PB D ν a (env ++ xs) x ta)
    (hb : Sr2lnkrexG W S PB D ν b (env ++ (xs ++ [x])) y tb) :
    Sr2lnkrexG W S PB D ν (.lett a b) (env ++ xs) y (ta + tb + 15) :=
  lett ha (by rwa [List.append_assoc])

set_option maxHeartbeats 16000000 in
/-- **The Horner step.** -/
theorem sr2lnkrfWr_bk {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {UL DN Wt Me : List ℕ} {κ ℓ m M : ℕ} (hκ : κ < 3)
    {X Y Z : Sr2lnkrexE} {fx fy fz : ℕ → ℕ → ℕ → ℕ} {tX tY tZ : ℕ}
    (hℓ : env.length = ℓ) (hm : m = t * Λ.G * Kc) (hMW : (M : ℤ) ≤ W)
    (hMb : m + Kc + Λ.G + P + Λ.kOff + t + UL.length + DN.length + Wt.length + Me.length +
      5 * Λ.G + 5 ≤ M)
    (hUL : ∀ y ∈ UL, y ≤ M) (hDN : ∀ y ∈ DN, y ≤ M) (hWt : ∀ y ∈ Wt, y ≤ M)
    (hMe : ∀ y ∈ Me, y ≤ M) (hMe4 : ∀ g < Λ.G, 1 ≤ Me.getD (5 * g + 4) 0)
    (hix : ∀ s < t, ∀ g < Λ.G, ∀ cc < ks g,
      Me.getD (5 * g + κ) 0 + ((fx s g cc * Me.getD (5 * g + 3) 0 + fy s g cc) *
        Me.getD (5 * g + 4) 0 + fz s g cc) ≤ M)
    (hXYZ : ∀ (p acc : ℕ), p < m → p % Kc < ks (p / Kc % Λ.G) →
      Sr2lnkrexG W S PB D ν X (env ++ [p, acc, p % Kc, p / Kc % Λ.G, p / Kc / Λ.G,
          ks (p / Kc % Λ.G), t - 1 - p / Kc / Λ.G, ks (p / Kc % Λ.G) - 1 - p % Kc])
        (fx (t - 1 - p / Kc / Λ.G) (p / Kc % Λ.G) (ks (p / Kc % Λ.G) - 1 - p % Kc)) tX ∧
      Sr2lnkrexG W S PB D ν Y (env ++ [p, acc, p % Kc, p / Kc % Λ.G, p / Kc / Λ.G,
          ks (p / Kc % Λ.G), t - 1 - p / Kc / Λ.G, ks (p / Kc % Λ.G) - 1 - p % Kc])
        (fy (t - 1 - p / Kc / Λ.G) (p / Kc % Λ.G) (ks (p / Kc % Λ.G) - 1 - p % Kc)) tY ∧
      Sr2lnkrexG W S PB D ν Z (env ++ [p, acc, p % Kc, p / Kc % Λ.G, p / Kc / Λ.G,
          ks (p / Kc % Λ.G), t - 1 - p / Kc / Λ.G, ks (p / Kc % Λ.G) - 1 - p % Kc])
        (fz (t - 1 - p / Kc / Λ.G) (p / Kc % Λ.G) (ks (p / Kc % Λ.G) - 1 - p % Kc)) tZ)
    {p acc : ℕ} (hp : p < m) (haccW : (acc : ℤ) ≤ W)
    (hacc : ((acc * sr2lnkrfFR Λ.G Kc ks (fun g => UL.getD g 0) p +
      sr2lnkrfFD t Λ.G Kc ks (fun g => decide (DN.getD g 0 ≠ 0))
        (fun s g cc => sr2lnkrfWrDg Wt Me κ g (fx s g cc) (fy s g cc) (fz s g cc)) p : ℕ) : ℤ) ≤
      W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfWrBkE Λ UL DN Wt Me κ X Y Z ℓ) (env ++ [p, acc])
      (acc * sr2lnkrfFR Λ.G Kc ks (fun g => UL.getD g 0) p +
        sr2lnkrfFD t Λ.G Kc ks (fun g => decide (DN.getD g 0 ≠ 0))
          (fun s g cc => sr2lnkrfWrDg Wt Me κ g (fx s g cc) (fy s g cc) (fz s g cc)) p)
      (sr2lnkrfWrBkT UL DN Wt Me m tX tY tZ) := by
  have hWn : ∀ y : ℕ, y ≤ M → (y : ℤ) ≤ W := fun y hy => le_trans (by exact_mod_cast hy) hMW
  have Kc0 := H.Kc0
  have hG0 : 0 < Λ.G := by
    rcases Nat.eq_zero_or_pos Λ.G with h | h
    · subst hm; rw [h] at hp; simp at hp
    · exact h
  set c' := p % Kc with hc'
  set g := p / Kc % Λ.G with hg
  set s' := p / Kc / Λ.G with hs'
  set k := ks g with hk
  have hgG : g < Λ.G := Nat.mod_lt _ hG0
  have hpK : p / Kc ≤ p := Nat.div_le_self _ _
  have hs'le : s' ≤ p := le_trans (Nat.div_le_self _ _) hpK
  have hs't : s' < t := by
    rw [hs', Nat.div_div_eq_div_mul]
    exact Nat.div_lt_of_lt_mul (by rw [hm] at hp; nlinarith [hp])
  have hkK : k ≤ Kc := H.ksle g hgG
  have hc'K : c' < Kc := Nat.mod_lt _ Kc0
  have hks' := H.hks g hgG
  clear_value c' g s' k
  have l1 := H.lK; have l2 := H.lP; have l3 := H.lt
  -- the environment levels
  have e0 : ∀ xs : List ℕ, (env ++ xs).getD Λ.lK 0 = Kc := fun xs => by
    rw [sr2lnkrexm_getD_left _ H.lK, H.vK]
  have e1 : ∀ xs : List ℕ, (env ++ xs).getD Λ.lP 0 = P := fun xs => by
    rw [sr2lnkrexm_getD_left _ H.lP, H.vP]
  have e2 : ∀ xs : List ℕ, (env ++ xs).getD Λ.lt 0 = t := fun xs => by
    rw [sr2lnkrexm_getD_left _ H.lt, H.vt]
  have ea := sr2lnkrfWr_at (env := env) hℓ
  -- c'
  have gp := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [p, acc]) (k := ℓ)
    (by simp [hℓ]) (by rw [← Nat.add_zero ℓ, ea]; rfl) (hWn p (by omega))
  have gK := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [p, acc] ++ [p])
    (k := Λ.lK) (by simp; omega) (by rw [List.append_assoc]; exact e0 _) (hWn Kc (by omega))
  have g1 := md (ℓ := ℓ + 2) (by simp [hℓ]) gp gK (by omega) (hWn _ (by omega))
  -- g
  have gp1 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [p, acc, c'])
    (k := ℓ) (by simp [hℓ]) (by rw [← Nat.add_zero ℓ, ea]; rfl) (hWn p (by omega))
  have gK1 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [p, acc, c'])
    (k := Λ.lK) (by simp; omega) (e0 _) (hWn Kc (by omega))
  have gd1 := div gp1 gK1 (by omega) (hWn _ (by omega))
  have gG := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [p, acc, c'] ++
    [p / Kc]) (n := Λ.G) (hWn _ (by omega))
  have g2 := md (ℓ := ℓ + 3) (by simp [hℓ]) gd1 gG hG0 (hWn _ (by omega))
  -- s'
  have gp2 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ [p, acc, c', g]) (k := ℓ) (by simp [hℓ]) (by rw [← Nat.add_zero ℓ, ea]; rfl)
    (hWn p (by omega))
  have gK2 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ [p, acc, c', g]) (k := Λ.lK) (by simp; omega) (e0 _) (hWn Kc (by omega))
  have gd2 := div gp2 gK2 (by omega) (hWn _ (by omega))
  have gG2 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ [p, acc, c', g]) (n := Λ.G) (hWn _ (by omega))
  have g3 := div gd2 gG2 hG0 (hWn _ (by omega))
  -- k = ks g
  have gP3 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ [p, acc, c', g, s']) (k := Λ.lP) (by simp; omega) (e1 _) (hWn P (by omega))
  have gO3 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ [p, acc, c', g, s']) (n := Λ.kOff) (hWn _ (by omega))
  have gg3 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ [p, acc, c', g, s']) (k := ℓ + 3) (by simp [hℓ]) (by rw [ea]; rfl)
    (hWn g (by omega))
  have hkS := H.kS
  have hkB := H.kB
  have g4 := ldv (add gP3 (add gO3 gg3 (hWn _ (by omega))) (hWn _ (by omega))) (by omega)
    (Or.inr (by omega)) (by rw [hks', hk]) (hWn k (by omega))
  -- the body at `E = env ++ [p, acc, c', g, s', k]`
  have eE : ∀ j : ℕ, j < 6 → ℓ + j < (env ++ [p, acc, c', g, s', k]).length := fun j hj => by
    simp [hℓ]; omega
  have gacc := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ [p, acc, c', g, s', k]) (k := ℓ + 1) (eE 1 (by omega)) (by rw [ea]; rfl)
    haccW
  set E := env ++ [p, acc, c', g, s', k] with hE
  have lE : E.length = ℓ + 6 := by simp [hE, hℓ]
  have tW : ∀ l : List ℕ, (∀ y ∈ l, y ≤ M) → ∀ y ∈ l, (y : ℤ) ≤ W := fun l h1 y hy => hWn y (h1 y hy)
  have vc := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := ℓ + 2)
    (by omega) (by rw [hE, ea]; rfl) (hWn c' (by omega))
  have vk := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := ℓ + 5)
    (by omega) (by rw [hE, ea]; rfl) (hWn k (by omega))
  have vg := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := ℓ + 3)
    (by omega) (by rw [hE, ea]; rfl) (hWn g (by omega))
  have gUL := tab vg (tW UL hUL) (hWn _ (by omega))
  have gR := lt vc vk (fun _ => gUL) (fun _ => c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := E) (n := 1) (hWn _ (by omega)))
  have gDN := tab vg (tW DN hDN) (hWn _ (by omega))
  have g0 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (n := 0)
    (hWn _ (by omega))
  -- the digit of a real copy
  have hdig : c' < k → Sr2lnkrexG W S PB D ν (sr2lnkrfWrDlE Λ Wt Me κ X Y Z ℓ) E
      (sr2lnkrfWrDg Wt Me κ g (fx (t - 1 - s') g (k - 1 - c')) (fy (t - 1 - s') g (k - 1 - c'))
        (fz (t - 1 - s') g (k - 1 - c')))
      (tX + tY + tZ + 15 * (Wt.length + 3 * Me.length) + 1000) := fun hck => by
    have gt := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := Λ.lt)
      (by omega) (e2 _) (hWn t (by omega))
    have gs' := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := ℓ + 4)
      (by omega) (by rw [hE, ea]; rfl) (hWn s' (by omega))
    have gs := sub (sub gt (c (n := 1) (hWn _ (by omega)))) gs'
    have vk' := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E ++ [t - 1 - s'])
      (k := ℓ + 5) (by simp [lE]) (by rw [sr2lnkrexm_getD_left _ (by omega)]; rw [hE, ea]; rfl)
      (hWn k (by omega))
    have vc' := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E ++ [t - 1 - s'])
      (k := ℓ + 2) (by simp [lE]) (by rw [sr2lnkrexm_getD_left _ (by omega)]; rw [hE, ea]; rfl)
      (hWn c' (by omega))
    have gcc := sub (sub vk' (c (n := 1) (hWn _ (by omega)))) vc'
    have hE2 : E ++ [t - 1 - s'] ++ [k - 1 - c'] =
        env ++ [p, acc, c', g, s', k, t - 1 - s', k - 1 - c'] := by simp [hE]
    obtain ⟨hX, hY, hZ⟩ := hXYZ p acc hp (by rw [← hc', ← hg, ← hk]; exact hck)
    rw [← hc', ← hg, ← hs', ← hk] at hX hY hZ
    rw [← hE2] at hX hY hZ
    set E2 := E ++ [t - 1 - s'] ++ [k - 1 - c'] with hE2d
    have lE2 : E2.length = ℓ + 8 := by simp [hE2d, lE]
    have vg2 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E2) (k := ℓ + 3)
      (by omega) (by rw [hE2, ea]; rfl) (hWn g (by omega))
    have gMe : ∀ i : ℕ, i < 5 → Sr2lnkrexG W S PB D ν (sr2lnkrfWrMe Me (ℓ + 3) i) E2
        (Me.getD (5 * g + i) 0) (15 * (Me.length + 1) + 90) := fun i hi =>
      (tab (add (mul (c (n := 5) (hWn _ (by omega))) vg2 (hWn _ (by omega)))
        (c (n := i) (hWn _ (by omega))) (hWn _ (by omega))) (tW Me hMe)
        (hWn _ (by omega))).mono (by omega)
    have hscc : k - 1 - c' < ks g := by rw [← hk]; omega
    have hst : t - 1 - s' < t := by omega
    have hb := hix _ hst g hgG _ hscc
    have hM4 := hMe4 g hgG
    have b1 : fx (t - 1 - s') g (k - 1 - c') * Me.getD (5 * g + 3) 0 +
        fy (t - 1 - s') g (k - 1 - c') ≤ (fx (t - 1 - s') g (k - 1 - c') *
          Me.getD (5 * g + 3) 0 + fy (t - 1 - s') g (k - 1 - c')) * Me.getD (5 * g + 4) 0 :=
      Nat.le_mul_of_pos_right _ hM4
    have gxm := mul hX (gMe 3 (by norm_num)) (hWn _ (by omega))
    have gxy := add gxm hY (hWn _ (by omega))
    have gxyz := add (mul gxy (gMe 4 (by norm_num)) (hWn _ (by omega))) hZ (hWn _ (by omega))
    have gk : Sr2lnkrexG W S PB D ν (sr2lnkrfWrMe Me (ℓ + 3) κ) E2 (Me.getD (5 * g + κ) 0)
        (15 * (Me.length + 1) + 90) :=
      (tab (add (mul (c (n := 5) (hWn _ (by omega))) vg2 (hWn _ (by omega)))
        (c (n := κ) (hWn _ (by omega))) (hWn _ (by omega))) (tW Me hMe)
        (hWn _ (by omega))).mono (by omega)
    have gi := add gk gxyz (hWn _ (by omega))
    have gW := tab gi (tW Wt hWt) (hWn _ (by omega))
    exact (lett gs (lett gcc gW)).mono (by omega)
  have gD := lt vc vk (fun hck => eq gDN g0 (fun _ => hdig hck) (fun _ => c (W := W) (S := S)
    (PB := PB) (D := D) (ν := ν) (env := E) (n := 0) (hWn _ (by omega)))) (fun _ => g0)
  have eR : sr2lnkrfFR Λ.G Kc ks (fun g => UL.getD g 0) p = if c' < k then UL.getD g 0 else 1 := by
    unfold sr2lnkrfFR; rw [← hc', ← hg, ← hk]
  have eD : sr2lnkrfFD t Λ.G Kc ks (fun g => decide (DN.getD g 0 ≠ 0))
      (fun s g cc => sr2lnkrfWrDg Wt Me κ g (fx s g cc) (fy s g cc) (fz s g cc)) p =
      if c' < k then (if DN.getD g 0 = 0 then sr2lnkrfWrDg Wt Me κ g
        (fx (t - 1 - s') g (k - 1 - c')) (fy (t - 1 - s') g (k - 1 - c'))
        (fz (t - 1 - s') g (k - 1 - c')) else 0) else 0 := by
    unfold sr2lnkrfFD; rw [← hc', ← hg, ← hs', ← hk]
    by_cases h1 : c' < k <;> by_cases h2 : DN.getD g 0 = 0 <;> simp [h1, h2]
  rw [eR, eD] at hacc ⊢
  have gm := mul gacc gR (by
    refine le_trans ?_ hacc; exact_mod_cast Nat.le_add_right _ _)
  have gs := add gm gD hacc
  rw [← hc'] at g1
  rw [← hg] at g2
  rw [← hs'] at g3
  have d1 := sr2lnkrexr_divs p Kc
  have d2 := sr2lnkrexr_divs (p / Kc) Λ.G
  have hUt : 15 * (UL.length + 1) ≤ 15 * UL.length + 15 := by omega
  refine (sr2lnkrfWr_lett g1 (sr2lnkrfWr_lett g2 (sr2lnkrfWr_lett g3 (sr2lnkrfWr_lett g4
    gs)))).mono ?_
  unfold sr2lnkrfWrBkT
  have : max (15 * (UL.length + 1) + 15 + 0) 10 ≤ 15 * UL.length + 30 := by omega
  have : max (15 * (DN.length + 1) + 15 + 10 + 12 +
      max (tX + tY + tZ + 15 * (Wt.length + 3 * Me.length) + 1000) 10) 10 ≤
      tX + tY + tZ + 15 * (Wt.length + 3 * Me.length + DN.length) + 1100 := by omega
  omega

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
# Nested kind RAM, frame writer: block coordinates and two-field codes (`ModSr2LayNestedKindRamFrWrRp`)

Prefix `sr2lnkrfWr`. Generic.
* `sr2lnkrfWrBlkE Λ nk ℓ b`: at flat index `i` (level `ℓ`) of a code with `nk` fields, binds
  `β = i / nk` (level `ℓ + 1`), `c = β % Kc` (`ℓ + 2`), `g = β / Kc % G` (`ℓ + 3`),
  `s = β / Kc / G` (`ℓ + 4`), then runs `b` (**`Sr2lnkrexG.sr2lnkrfWr_blk`**).
* `sr2lnkrfWr2E F₁ F₂ Λ ℓ l₁ q₁ l₂ q₂`: the field value of a two-field code (`nk = 2`): field
  `q₁` of `x₁` (family `F₁`) at even `i`, field `q₂` of `x₂` (family `F₂`) at odd `i`
  (**`Sr2lnkrexG.sr2lnkrfWr_2`**). With `rEnc` (ModSr2LayNestedKindRamPeExE) this computes
  codes such as the row prefix `rpreN`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- **The block coordinates** of flat index `i` (level `ℓ`). -/
def sr2lnkrfWrBlkE (Λ : Sr2lnkrexrL) (nk ℓ : ℕ) (b : Sr2lnkrexE) : Sr2lnkrexE :=
  lett (Sr2lnkrexE.div (v ℓ) (c nk))
  (lett (sr2lnkrexmMd (ℓ + 2) (v (ℓ + 1)) (v Λ.lK))
  (lett (sr2lnkrexmMd (ℓ + 3) (Sr2lnkrexE.div (v (ℓ + 1)) (v Λ.lK)) (c Λ.G))
  (lett (Sr2lnkrexE.div (Sr2lnkrexE.div (v (ℓ + 1)) (v Λ.lK)) (c Λ.G)) b)))

/-- **A two-field code value** at flat index `i` (level `ℓ`, environment length `ℓ + 1`). -/
def sr2lnkrfWr2E (F₁ F₂ : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ℓ l₁ q₁ l₂ q₂ : ℕ) : Sr2lnkrexE :=
  sr2lnkrfWrBlkE Λ 2 ℓ
    (Sr2lnkrexE.eq (sr2lnkrexmMd (ℓ + 5) (v ℓ) (c 2)) (c 0)
      (sr2lnkrtEdDwFd F₁ Λ (ℓ + 5) l₁ (ℓ + 4) (ℓ + 3) (ℓ + 2) q₁)
      (sr2lnkrtEdDwFd F₂ Λ (ℓ + 5) l₂ (ℓ + 4) (ℓ + 3) (ℓ + 2) q₂))

/-- The value of a two-field code at flat index `i`. -/
def sr2lnkrfWr2V (bs₁ bs₂ : List ℕ) (G Kc nk₁ nk₂ x₁ q₁ x₂ q₂ i : ℕ) : ℕ :=
  if i % 2 = 0 then incSplitDigit bs₁ x₁ (sr2lnklIx G Kc nk₁ (i / 2 / Kc / G) (i / 2 / Kc % G)
    (i / 2 % Kc) q₁)
  else incSplitDigit bs₂ x₂ (sr2lnklIx G Kc nk₂ (i / 2 / Kc / G) (i / 2 / Kc % G) (i / 2 % Kc) q₂)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

set_option maxHeartbeats 4000000 in
/-- **The block coordinates.** -/
theorem sr2lnkrfWr_blk {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {nk ℓ i M y tb : ℕ} {b : Sr2lnkrexE}
    (hℓ : env.length = ℓ) (hnk : 0 < nk) (hi : i < t * Λ.G * Kc * nk) (hMW : (M : ℤ) ≤ W)
    (hM : t * Λ.G * Kc * nk + Kc + Λ.G + nk + 2 ≤ M)
    (hb : Sr2lnkrexG W S PB D ν b (env ++ [i, i / nk, i / nk % Kc, i / nk / Kc % Λ.G,
      i / nk / Kc / Λ.G]) y tb) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfWrBlkE Λ nk ℓ b) (env ++ [i]) y (tb + 200 * i + 2000) := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have Kc0 := H.Kc0
  have hG0 : 0 < Λ.G := by
    rcases Nat.eq_zero_or_pos Λ.G with h | h
    · rw [h] at hi; simp at hi
    · exact h
  have ea := sr2lnkrfWr_at (env := env) hℓ
  have e0 : ∀ xs : List ℕ, (env ++ xs).getD Λ.lK 0 = Kc := fun xs => by
    rw [sr2lnkrexm_getD_left _ H.lK, H.vK]
  have l1 := H.lK
  have hq : i / nk ≤ i := Nat.div_le_self _ _
  have hq2 : i / nk / Kc ≤ i := le_trans (Nat.div_le_self _ _) hq
  have gi := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [i]) (k := ℓ)
    (by simp [hℓ]) (by rw [← Nat.add_zero ℓ, ea]; rfl) (hWn i (by omega))
  have g1 := div gi (c (n := nk) (hWn _ (by omega))) hnk (hWn _ (by omega))
  have vβ := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [i, i / nk])
    (k := ℓ + 1) (y := i / nk) (by simp [hℓ]) (by rw [ea]; try rfl) (hWn _ (by omega))
  have vK := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ [i, i / nk] ++ [i / nk]) (k := Λ.lK) (by simp; omega)
    (by rw [List.append_assoc]; exact e0 _) (hWn Kc (by omega))
  have g2 := md (ℓ := ℓ + 2) (by simp [hℓ]) vβ vK Kc0 (hWn _ (by omega))
  have vβ' := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ [i, i / nk, i / nk % Kc]) (k := ℓ + 1) (y := i / nk) (by simp [hℓ]) (by rw [ea]; try rfl)
    (hWn _ (by omega))
  have vK' := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ [i, i / nk, i / nk % Kc]) (k := Λ.lK) (by simp; omega) (e0 _)
    (hWn Kc (by omega))
  have g3 := md (ℓ := ℓ + 3) (by simp [hℓ]) (div vβ' vK' Kc0 (hWn _ (by omega)))
    (c (n := Λ.G) (hWn _ (by omega))) hG0 (hWn _ (by omega))
  have vβ'' := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ [i, i / nk, i / nk % Kc, i / nk / Kc % Λ.G]) (k := ℓ + 1) (y := i / nk)
    (by simp [hℓ])
    (by rw [ea]; try rfl) (hWn _ (by omega))
  have vK'' := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ [i, i / nk, i / nk % Kc, i / nk / Kc % Λ.G]) (k := Λ.lK) (by simp; omega)
    (e0 _) (hWn Kc (by omega))
  have g4 := div (div vβ'' vK'' Kc0 (hWn _ (by omega))) (c (n := Λ.G) (hWn _ (by omega))) hG0
    (hWn _ (by omega))
  have d1 := sr2lnkrexr_divs i nk
  have d2 := sr2lnkrexr_divs (i / nk) Kc
  have d3 := sr2lnkrexr_divs (i / nk / Kc) Λ.G
  exact (sr2lnkrfWr_lett g1 (sr2lnkrfWr_lett g2 (sr2lnkrfWr_lett g3 (sr2lnkrfWr_lett g4
    hb)))).mono (by omega)

set_option maxHeartbeats 8000000 in
/-- **A two-field code value.** -/
theorem sr2lnkrfWr_2 {F₁ F₂ : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {ℓ l₁ q₁ l₂ q₂ x₁ x₂ X wm M i : ℕ}
    (hℓ : env.length = ℓ) (hi : i < t * Λ.G * Kc * 2) (hMW : (M : ℤ) ≤ W)
    (hM : t * Λ.G * Kc * 2 + Kc + Λ.G + 4 ≤ M)
    (v₁ : l₁ < ℓ ∧ env.getD l₁ 0 = x₁) (v₂ : l₂ < ℓ ∧ env.getD l₂ 0 = x₂)
    (hq₁ : q₁ < F₁.nk) (hq₂ : q₂ < F₂.nk) (hx₁ : x₁ ≤ X) (hx₂ : x₂ ≤ X)
    (hw₁ : ∀ y ∈ F₁.wl, y ≤ wm) (hw₂ : ∀ y ∈ F₂.wl, y ≤ wm)
    (hW₁ : ((sr2lnkrtEdDwB (t * Λ.G * Kc * F₁.nk) Kc Λ.G F₁.nk F₁.wl.length wm t
      (F₁.bs Λ t Kc ks).prod X : ℕ) : ℤ) ≤ W)
    (hW₂ : ((sr2lnkrtEdDwB (t * Λ.G * Kc * F₂.nk) Kc Λ.G F₂.nk F₂.wl.length wm t
      (F₂.bs Λ t Kc ks).prod X : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfWr2E F₁ F₂ Λ ℓ l₁ q₁ l₂ q₂) (env ++ [i])
      (sr2lnkrfWr2V (F₁.bs Λ t Kc ks) (F₂.bs Λ t Kc ks) Λ.G Kc F₁.nk F₂.nk x₁ q₁ x₂ q₂ i)
      (sr2lnkrtEdDwFdT X (F₁.bs Λ t Kc ks).prod (t * Λ.G * Kc * F₁.nk) F₁.wl.length wm +
        sr2lnkrtEdDwFdT X (F₂.bs Λ t Kc ks).prod (t * Λ.G * Kc * F₂.nk) F₂.wl.length wm +
        300 * i + 4000) := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  obtain ⟨hs, hg, hc, -, -⟩ := sr2lnkl_ix_surj hi
  set E := env ++ [i, i / 2, i / 2 % Kc, i / 2 / Kc % Λ.G, i / 2 / Kc / Λ.G] with hE
  have lE : E.length = ℓ + 5 := by rw [hE]; simp [hℓ]
  have ea := sr2lnkrfWr_at (env := env) hℓ
  have gE : ∀ j y, j < 5 → [i, i / 2, i / 2 % Kc, i / 2 / Kc % Λ.G, i / 2 / Kc / Λ.G].getD j 0 = y →
      ℓ + j < ℓ + 5 ∧ E.getD (ℓ + j) 0 = y := fun j y hj hy => by
    refine ⟨by omega, ?_⟩; rw [hE, ea]; exact hy
  have HE := H.app [i, i / 2, i / 2 % Kc, i / 2 / Kc % Λ.G, i / 2 / Kc / Λ.G]
  have lt₁ : l₁ < ℓ + 5 ∧ E.getD l₁ 0 = x₁ := ⟨by omega, by
    rw [hE, sr2lnkrexm_getD_left _ (by omega)]; exact v₁.2⟩
  have lt₂ : l₂ < ℓ + 5 ∧ E.getD l₂ 0 = x₂ := ⟨by omega, by
    rw [hE, sr2lnkrexm_getD_left _ (by omega)]; exact v₂.2⟩
  have f₁ := sr2lnkrtEdDw_fd (ℓ := ℓ + 5) HE lE lt₁ (gE 4 _ (by omega) rfl) (gE 3 _ (by omega) rfl)
    (gE 2 _ (by omega) rfl) hs hg hc hq₁ hx₁ hw₁ hW₁
  have f₂ := sr2lnkrtEdDw_fd (ℓ := ℓ + 5) HE lE lt₂ (gE 4 _ (by omega) rfl) (gE 3 _ (by omega) rfl)
    (gE 2 _ (by omega) rfl) hs hg hc hq₂ hx₂ hw₂ hW₂
  have vi := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := ℓ)
    (by omega) (by rw [← Nat.add_zero ℓ]; exact (gE 0 _ (by omega) rfl).2) (hWn i (by omega))
  have gm := md (ℓ := ℓ + 5) lE vi (c (n := 2) (hWn _ (by omega))) (by norm_num)
    (hWn _ (by omega))
  have gq := eq gm (c (n := 0) (hWn _ (by omega))) (fun _ => f₁) (fun _ => f₂)
  have d := sr2lnkrexr_divs i 2
  have hb := sr2lnkrfWr_blk (nk := 2) H hℓ (by norm_num) hi hMW (by omega) gq
  refine hb.mono (by omega)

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
# Nested kind RAM, frame writer: radix bundles and the row prefix (`ModSr2LayNestedKindRamFrWrPr`)

Prefix `sr2lnkrfWr`.
* `Sr2lnkrfWrFH Γ F Λ ks nk w wm`: the radix family `F` has `nk` fields and widths `w` on the
  groups of `Γ` (like `Sr2lnkrefkH` for `wA`); `Sr2lnkrfWrFH.bs`: its radix list is
  `sr2lnklBs t G Kc nk (sr2lnklR Γ.ks w)`. Use it with `Γ.wV` (nk 2), `Γ.wA` (5), `Γ.wR` (2),
  `Γ.wO` (2), `Γ.wM` (4), `Γ.wJ` (1).
* `sr2lnkrfWrRpE FR FV FA Λ ℓ lv la`: **the row prefix** `Γ.rpreN t v a` of the row word at
  level `lv` and the pool word at level `la` (an `rEnc` over `FR` of the two-field code
  `vf₁ / af₃`); **`Sr2lnkrexG.sr2lnkrfWr_rp`**, value bridge `sr2lnkrfWr_rpre_eq`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- **A radix family bundle**: `F` has `nk` fields of widths `w` (groups of `Γ`). -/
structure Sr2lnkrfWrFH {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (F : Sr2lnkrexrF)
    (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) (nk : ℕ) (w : ℕ → ℕ → ℕ) (wm : ℕ) : Prop where
  G : Λ.G = sr2lnklG ent
  nkE : F.nk = nk
  wE : ∀ g < Λ.G, ∀ q < nk, F.w g q = w g q
  ksE : ∀ g < Λ.G, ks g = Γ.ks g
  mE : ∀ y ∈ F.wl, y ≤ wm

theorem Sr2lnkrfWrFH.bs {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {F : Sr2lnkrexrF}
    {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {nk : ℕ} {w : ℕ → ℕ → ℕ} {wm : ℕ}
    (H : Sr2lnkrfWrFH Γ F Λ ks nk w wm) (t : ℕ) :
    F.bs Λ t Γ.Kc ks = sr2lnklBs t (sr2lnklG ent) Γ.Kc nk (sr2lnklR Γ.ks w) := by
  rw [sr2lnkretx_fam_bs (w := w) H.ksE (fun g hg q hq => H.wE g hg q (H.nkE ▸ hq)), H.G, H.nkE]

/-- The rA bundle as a family bundle. -/
theorem Sr2lnkrefkH.fh {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {FA : Sr2lnkrexrF}
    {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ} (H : Sr2lnkrefkH Γ FA Λ ks wm) :
    Sr2lnkrfWrFH Γ FA Λ ks 5 Γ.wA wm :=
  ⟨H.G, H.nA, H.wA, H.ks, H.mA⟩

/-- **The row prefix** (row word at level `lv`, pool word at level `la`, environment length `ℓ`). -/
def sr2lnkrfWrRpE (FR FV FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ℓ lv la : ℕ) : Sr2lnkrexE :=
  sr2lnkrexeEnc FR Λ ℓ (sr2lnkrfWr2E FV FA Λ ℓ lv 1 la 3)

/-- The time of the row prefix. -/
def sr2lnkrfWrRpT (nB lR lV lA wm X PV PA : ℕ) : ℕ :=
  sr2lnkrexeTE (nB * 2) lR wm (2 ^ wm)
    (sr2lnkrtEdDwFdT X PV (nB * 2) lV wm + sr2lnkrtEdDwFdT X PA (nB * 5) lA wm + 300 * (nB * 2) +
      4000)

section Bridge

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {FR FV FA : Sr2lnkrexrF}
  {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}

/-- **The row prefix value.** -/
theorem sr2lnkrfWr_rpre_eq (HR : Sr2lnkrfWrFH Γ FR Λ ks 2 Γ.wR wm)
    (HV : Sr2lnkrfWrFH Γ FV Λ ks 2 Γ.wV wm) (HA : Sr2lnkrfWrFH Γ FA Λ ks 5 Γ.wA wm)
    (t v a : ℕ) :
    sr2itEncS (FR.bs Λ t Γ.Kc ks) (fun i => sr2lnkrfWr2V (FV.bs Λ t Γ.Kc ks)
      (FA.bs Λ t Γ.Kc ks) Λ.G Γ.Kc FV.nk FA.nk v 1 a 3 i % (FR.bs Λ t Γ.Kc ks).getD i 1) =
      Γ.rpreN t v a := by
  rw [HR.bs t, HV.bs t, HA.bs t, HV.nkE, HA.nkE, HR.G]
  unfold Sr2lnklGeo.rpreN sr2lnklEnc
  refine sr2itEncS_congr _ fun j hj => ?_
  rw [sr2lnkl_bs_len] at hj
  rw [sr2lnkl_bs_getD_pos _ hj]
  beta_reduce
  unfold sr2lnkrfWr2V
  by_cases h : j % 2 = 0
  · simp only [h, ↓reduceIte]; rfl
  · simp only [h, ↓reduceIte]; rfl

end Bridge

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- **Every radix of a family is at most `2^wm`** (any index). -/
theorem sr2lnkrfd_bs_getD_le2 {F : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} (t Kc : ℕ) (ks : ℕ → ℕ) {wm : ℕ}
    (hwl : ∀ y ∈ F.wl, y ≤ wm) (i : ℕ) : (F.bs Λ t Kc ks).getD i 1 ≤ 2 ^ wm := by
  by_cases hi : i < t * Λ.G * Kc * F.nk
  · unfold Sr2lnkrexrF.bs
    rw [sr2lnkl_bs_getD_pos _ hi]
    unfold sr2lnklR
    split_ifs
    · refine Nat.pow_le_pow_right (by norm_num) ?_
      unfold Sr2lnkrexrF.w
      rw [List.getD_eq_getElem?_getD]
      generalize (i / F.nk / Kc % Λ.G) * F.nk + i % F.nk = idx
      cases h : F.wl[idx]? with
      | none => simp
      | some y => simpa using hwl y (List.mem_of_getElem? h)
    · exact Nat.one_le_two_pow
  · have hl := sr2lnkrexr_bs_len (F := F) (Λ := Λ) t Kc ks
    rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.one_le_two_pow


set_option maxHeartbeats 4000000 in
/-- **The row prefix** `Γ.rpreN t v a`. -/
theorem sr2lnkrfWr_rp {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {FR FV FA : Sr2lnkrexrF}
    {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ} (HR : Sr2lnkrfWrFH Γ FR Λ ks 2 Γ.wR wm)
    (HV : Sr2lnkrfWrFH Γ FV Λ ks 2 Γ.wV wm) (HA : Sr2lnkrfWrFH Γ FA Λ ks 5 Γ.wA wm)
    {env : List ℕ} {P t : ℕ} (H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks)
    {ℓ lv la v a X M : ℕ} (hℓ : env.length = ℓ) (vv : lv < ℓ ∧ env.getD lv 0 = v)
    (va : la < ℓ ∧ env.getD la 0 = a) (hvX : v ≤ X) (haX : a ≤ X) (hMW : (M : ℤ) ≤ W)
    (hM : t * Λ.G * Γ.Kc * 2 + Γ.Kc + Λ.G + 4 ≤ M)
    (hWV : ((sr2lnkrtEdDwB (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G 2 FV.wl.length wm t
      (FV.bs Λ t Γ.Kc ks).prod X : ℕ) : ℤ) ≤ W)
    (hWA : ((sr2lnkrtEdDwB (t * Λ.G * Γ.Kc * 5) Γ.Kc Λ.G 5 FA.wl.length wm t
      (FA.bs Λ t Γ.Kc ks).prod X : ℕ) : ℤ) ≤ W)
    (hWR : ((sr2lnkrexrB (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G 2 FR.wl.length wm +
      t * Λ.G * Γ.Kc * 2 + t * Λ.G * Γ.Kc + t * Λ.G + t + (FR.bs Λ t Γ.Kc ks).prod +
        2 ^ wm : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfWrRpE FR FV FA Λ ℓ lv la) env (Γ.rpreN t v a)
      (sr2lnkrfWrRpT (t * Λ.G * Γ.Kc) FR.wl.length FV.wl.length FA.wl.length wm X
        (FV.bs Λ t Γ.Kc ks).prod (FA.bs Λ t Γ.Kc ks).prod) := by
  have nR := HR.nkE
  have nV := HV.nkE
  have nA := HA.nkE
  have oneV := sr2lnkrexe_bs_one (F := FV) (Λ := Λ) t Γ.Kc ks
  have oneA := sr2lnkrexe_bs_one (F := FA) (Λ := Λ) t Γ.Kc ks
  have hv : ∀ i < t * Λ.G * Γ.Kc * FR.nk, Sr2lnkrexG W S PB D ν (sr2lnkrfWr2E FV FA Λ ℓ lv 1 la 3)
      (env ++ [i]) (sr2lnkrfWr2V (FV.bs Λ t Γ.Kc ks) (FA.bs Λ t Γ.Kc ks) Λ.G Γ.Kc FV.nk FA.nk
        v 1 a 3 i)
      (sr2lnkrtEdDwFdT X (FV.bs Λ t Γ.Kc ks).prod (t * Λ.G * Γ.Kc * 2) FV.wl.length wm +
        sr2lnkrtEdDwFdT X (FA.bs Λ t Γ.Kc ks).prod (t * Λ.G * Γ.Kc * 5) FA.wl.length wm +
        300 * (t * Λ.G * Γ.Kc * 2) + 4000) := fun i hi => by
    rw [nR] at hi
    have h := sr2lnkrfWr_2 (F₁ := FV) (F₂ := FA) (q₁ := 1) (q₂ := 3) H hℓ hi hMW hM vv va
      (by rw [nV]; norm_num) (by rw [nA]; norm_num) hvX haX HV.mE HA.mE
      (by rw [nV]; exact hWV) (by rw [nA]; exact hWA)
    refine h.mono ?_
    rw [nV, nA]; omega
  have hvV : ∀ i < t * Λ.G * Γ.Kc * FR.nk, sr2lnkrfWr2V (FV.bs Λ t Γ.Kc ks) (FA.bs Λ t Γ.Kc ks)
      Λ.G Γ.Kc FV.nk FA.nk v 1 a 3 i ≤ 2 ^ wm :=
    fun i _ => by
    unfold sr2lnkrfWr2V
    split_ifs
    · exact (sr2lnkretx_dig_lt oneV v _).le.trans (sr2lnkrfd_bs_getD_le2 t Γ.Kc ks HV.mE _)
    · exact (sr2lnkretx_dig_lt oneA a _).le.trans (sr2lnkrfd_bs_getD_le2 t Γ.Kc ks HA.mE _)
  have h := rEnc (F := FR) H hℓ hv hvV HR.mE (by rw [nR]; exact hWR)
  rw [sr2lnkrfWr_rpre_eq HR HV HA] at h
  refine h.mono ?_
  rw [nR]
  unfold sr2lnkrfWrRpT
  rw [show t * Λ.G * Γ.Kc * 2 = t * Λ.G * Γ.Kc * 2 from rfl,
    show t * Λ.G * Γ.Kc * 5 = t * Λ.G * Γ.Kc * 5 from rfl]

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
# `sr2lnkra_fr_done`: the bridge from the flat Horner fold to the frame codes
(`ModSr2LayNestedKindRamFrDoneBr`)

Prefix `sr2lnkrfd`. Program constants `sr2lnkrfdDN` (dense flags) and `sr2lnkrfdUL κ` (the group
radix list of kind `κ = 0, 1, 2` = ACU, CU, ABU). **`sr2lnkrfd_enc_flat`**: for the instance
geometry `Γ = sr2lnksGeo …`, the frame code of kind `κ` over the group digits `Γ.gAcu/gCu/gAbu` is
the flat Horner value over the W12 table lookups (the form `sr2lnkrfWr_ho` computes).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable (L : Sr2LaySpec) (nc : ℕ)

/-- The dense flags of the groups (`1` dense). -/
def sr2lnkrfdDN : List ℕ :=
  (List.range L.nb).map fun g => if sr2lnklmDense (sr2lnkTy L (sr2lnkpN L nc)) g then 1 else 0

/-- The group radix list of kind `κ` (`0` ACU, `1` CU, `2` ABU). -/
def sr2lnkrfdUL (κ : ℕ) : List ℕ :=
  if κ = 0 then sr2lnkrfPhLA L nc else if κ = 1 then sr2lnkrfPhLC L nc else sr2lnkrfPhLB L nc

theorem sr2lnkrfd_DN_getD {g : ℕ} (hg : g < L.nb) :
    (sr2lnkrfdDN L nc).getD g 0 ≠ 0 ↔ sr2lnklmDense (sr2lnkTy L (sr2lnkpN L nc)) g = true := by
  simp only [sr2lnkrfdDN, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hg,
    Option.map_some, Option.getD_some]
  split_ifs with h <;> simp [h]

theorem sr2lnkrfd_UL_getD {κ g : ℕ} (hκ : κ < 3) (hg : g < L.nb) :
    (sr2lnkrfdUL L nc κ).getD g 0 =
      if κ = 0 then (sr2lnkrfPhU L nc g).1 else if κ = 1 then (sr2lnkrfPhU L nc g).2.2
        else (sr2lnkrfPhU L nc g).2.1 := by
  unfold sr2lnkrfdUL
  split_ifs <;> first | exact sr2lnkrfPh_LA_getD L nc hg | exact sr2lnkrfPh_LB_getD L nc hg |
    exact sr2lnkrfPh_LC_getD L nc hg

section Geo

variable {L nc} {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc} {om : Sr2lnkxOm L nc} {η : ℚ} {N : ℕ}
  {es : List ℕ}

theorem sr2lnkrfd_G : sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) = L.nb :=
  sr2lnklm_G _ _ _

/-- The digit of the W12 lookup is the per-copy digit of the geometry. -/
theorem sr2lnkrfd_dg {κ g s c t v a : ℕ} (hκ : κ < 3) (hg : g < L.nb) (hs : s < t)
    (hc : c < (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks g) :
    sr2lnkrfWrDg (sr2lnkrfW12Tab L nc om) (sr2lnkrfW12Meta L nc) κ g
      ((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).vf t v s g c 1)
      ((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).af t a s g c 3)
      ((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).af t a s g c 1) =
    if κ = 0 then (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).bAcu t v a s g c
    else if κ = 1 then (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).bCu t v a s g c
    else (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).bAbu t v a s g c := by
  have hg' : g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) := by
    rw [sr2lnkrfd_G]; exact hg
  set Γ := sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om with hΓ
  have hx : Γ.vf t v s g c 1 < 2 ^ sr2lnksOT L nc g := Γ.oT_lt hs hg' hc v
  have hy : Γ.af t a s g c 3 < 2 ^ sr2lnksOS L nc g := Γ.oS_lt hs hg' hc a
  have hz : Γ.af t a s g c 1 < 2 ^ sr2lnksCH L nc g := Γ.ch_lt hs hg' hc a
  have m0 := sr2lnkrf_w12meta_get L nc hg (show κ < 5 by omega)
  have m3 := sr2lnkrf_w12meta_get L nc hg (show 3 < 5 by omega)
  have m4 := sr2lnkrf_w12meta_get L nc hg (show 4 < 5 by omega)
  have hget := sr2lnkrf_w12_get L nc om (κ := κ) hg hκ hx hy hz
  obtain ⟨g0, g1, g2⟩ := sr2lnkrf_w12_geo (L := L) (nc := nc) (hcap := hcap) (om := om) (η := η)
    (N := N) (es := es) t v a s g c
  unfold sr2lnkrfWrDg
  rw [m3, m4]
  have e0 : (sr2lnkrfW12Meta L nc).getD (5 * g + κ) 0 = sr2lnkrfW12Off L nc g κ := by
    rw [m0]; interval_cases κ <;> rfl
  rw [e0]
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  have : sr2lnkrfW12Off L nc g κ + ((Γ.vf t v s g c 1 * 2 ^ sr2lnksOS L nc g + Γ.af t a s g c 3) *
      2 ^ sr2lnksCH L nc g + Γ.af t a s g c 1) =
      sr2lnkrfW12Off L nc g κ + sr2lnkrfW12Ix L nc g (Γ.vf t v s g c 1) (Γ.af t a s g c 3)
        (Γ.af t a s g c 1) := rfl
  rw [this, hget]
  interval_cases κ
  · simpa using g0.symm
  · simpa using g1.symm
  · simpa using g2.symm

/-- The W12 lookup index is inside the table. -/
theorem sr2lnkrfd_ix_lt {κ g s c t v a : ℕ} (hκ : κ < 3) (hg : g < L.nb) (hs : s < t)
    (hc : c < (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks g) :
    (sr2lnkrfW12Meta L nc).getD (5 * g + κ) 0 +
      ((((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).vf t v s g c 1 *
          (sr2lnkrfW12Meta L nc).getD (5 * g + 3) 0 +
        (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).af t a s g c 3) *
        (sr2lnkrfW12Meta L nc).getD (5 * g + 4) 0) +
        (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).af t a s g c 1) <
      (sr2lnkrfW12Tab L nc om).length := by
  have hg' : g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) := by
    rw [sr2lnkrfd_G]; exact hg
  set Γ := sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om with hΓ
  have hx : Γ.vf t v s g c 1 < 2 ^ sr2lnksOT L nc g := Γ.oT_lt hs hg' hc v
  have hy : Γ.af t a s g c 3 < 2 ^ sr2lnksOS L nc g := Γ.oS_lt hs hg' hc a
  have hz : Γ.af t a s g c 1 < 2 ^ sr2lnksCH L nc g := Γ.ch_lt hs hg' hc a
  have m0 := sr2lnkrf_w12meta_get L nc hg (show κ < 5 by omega)
  have m3 := sr2lnkrf_w12meta_get L nc hg (show 3 < 5 by omega)
  have m4 := sr2lnkrf_w12meta_get L nc hg (show 4 < 5 by omega)
  have e0 : (sr2lnkrfW12Meta L nc).getD (5 * g + κ) 0 = sr2lnkrfW12Off L nc g κ := by
    rw [m0]; interval_cases κ <;> rfl
  rw [m3, m4, e0]
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  have hi := sr2lnkrf_w12_ix_lt L nc hx hy hz
  have e1 : (3 * g + κ) / 3 = g := by omega
  have hmono := sr2lnkrf_coff_mono (sr2lnkrfW12L L nc) (j := 3 * g + κ) (m := 3 * L.nb)
    (by omega)
  have hlen : (sr2lnkrfW12Tab L nc om).length = sr2lnkrfCOff (sr2lnkrfW12L L nc) (3 * L.nb) :=
    sr2lnkrf_cat_len _ _ _
  have hl : sr2lnkrfW12L L nc (3 * g + κ) = 2 ^ (sr2lnksOT L nc g + sr2lnksOS L nc g +
      sr2lnksCH L nc g) := by unfold sr2lnkrfW12L; rw [e1]
  have : sr2lnkrfW12Off L nc g κ + ((Γ.vf t v s g c 1 * 2 ^ sr2lnksOS L nc g + Γ.af t a s g c 3) *
      2 ^ sr2lnksCH L nc g + Γ.af t a s g c 1) < sr2lnkrfCOff (sr2lnkrfW12L L nc) (3 * L.nb) := by
    unfold sr2lnkrfW12Off
    have : (Γ.vf t v s g c 1 * 2 ^ sr2lnksOS L nc g + Γ.af t a s g c 3) *
      2 ^ sr2lnksCH L nc g + Γ.af t a s g c 1 < sr2lnkrfW12L L nc (3 * g + κ) := by
      rw [hl]; exact hi
    omega
  rw [hlen]; exact this

end Geo

section Enc

variable {L nc} {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc} {om : Sr2lnkxOm L nc} {η : ℚ} {N : ℕ}
  {es : List ℕ}

/-- The radix list of kind `κ` of an entry. -/
def sr2lnkrfdBs (ent : List IncFactor × ℕ) (κ : ℕ) : List ℕ :=
  if κ = 0 then sr2lnkfA ent else if κ = 1 then sr2lnkfC ent else sr2lnkfB ent

/-- The group digit of kind `κ` of the geometry. -/
noncomputable def sr2lnkrfdGd {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (κ t v a s g : ℕ) :
    ℕ :=
  if κ = 0 then Γ.gAcu t v a s g else if κ = 1 then Γ.gCu t v a s g else Γ.gAbu t v a s g

theorem sr2lnkrfd_enc_congr {bs : List ℕ} {t pre : ℕ} {d d' : ℕ → ℕ → ℕ}
    (h : ∀ s < t, ∀ g < bs.length, d s g = d' s g) :
    sr2lnkfEnc bs t pre d = sr2lnkfEnc bs t pre d' := by
  unfold sr2lnkfEnc sr2lnkfLow
  congr 1
  refine sr2itEncD_congr fun s hs => ?_
  exact sr2itEncS_congr _ fun g hg => by rw [h s hs g hg]

/-- **The frame code of kind `κ` is the flat Horner value over W12 lookups.** -/
theorem sr2lnkrfd_enc_flat {κ : ℕ} (hκ : κ < 3) (t v a pre : ℕ) :
    sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) κ) t pre
      (sr2lnkrfdGd (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om) κ t v a) =
    sr2lnkrfHo pre
      (sr2lnkrfFR L.nb (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).Kc
        (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks (fun g => (sr2lnkrfdUL L nc κ).getD g 0))
      (sr2lnkrfFD t L.nb (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).Kc
        (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks
        (fun g => decide ((sr2lnkrfdDN L nc).getD g 0 ≠ 0))
        (fun s g cc => sr2lnkrfWrDg (sr2lnkrfW12Tab L nc om) (sr2lnkrfW12Meta L nc) κ g
          ((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).vf t v s g cc 1)
          ((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).af t a s g cc 3)
          ((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).af t a s g cc 1)))
      (t * (L.nb * (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).Kc)) := by
  set Γ := sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om with hΓ
  have hG := sr2lnkrfd_G (L := L) (nc := nc) (η := η) (N := N) (es := es)
  have hlen : (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) κ).length = L.nb := by
    unfold sr2lnkrfdBs
    split_ifs
    · rw [sr2lnkf_lenA]; exact hG
    · rw [sr2lnkf_lenC]; exact hG
    · rw [sr2lnkf_lenB]; exact hG
  have hUL : ∀ g < L.nb, (sr2lnkrfdUL L nc κ).getD g 0 = if κ = 0 then (Γ.u g).1 else
      if κ = 1 then (Γ.u g).2.2 else (Γ.u g).2.1 := fun g hg => sr2lnkrfd_UL_getD L nc hκ hg
  rw [← sr2lnkrf_fenc_flat t L.nb Γ.Kc Γ.ks (fun g => (sr2lnkrfdUL L nc κ).getD g 0)
    (fun g => decide ((sr2lnkrfdDN L nc).getD g 0 ≠ 0))
    (fun s g cc => sr2lnkrfWrDg (sr2lnkrfW12Tab L nc om) (sr2lnkrfW12Meta L nc) κ g
      (Γ.vf t v s g cc 1) (Γ.af t a s g cc 3) (Γ.af t a s g cc 1)) _ pre hlen
    (fun g _ => Γ.ks_le g) ?hbs ?hdn]
  · refine sr2lnkrfd_enc_congr fun s hs g hg => ?_
    rw [hlen] at hg
    have hg' : g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) := by rw [hG]; exact hg
    unfold sr2lnkrfGD sr2lnkrfdGd
    have hd : decide ((sr2lnkrfdDN L nc).getD g 0 ≠ 0) = Γ.dense g := by
      have := sr2lnkrfd_DN_getD L nc hg
      show _ = sr2lnklmDense (sr2lnkTy L (sr2lnkpN L nc)) g
      rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact this
    beta_reduce
    rw [hd, hUL g hg]
    cases hden : Γ.dense g
    · interval_cases κ
      · simp only [Sr2lnklGeo.gAcu, hden, Bool.false_eq_true, ite_false, ite_true]
        refine sr2itEncD_congr fun c hc => ?_
        rw [sr2lnkrfd_dg hκ hg hs hc]; rfl
      · simp only [Sr2lnklGeo.gCu, hden, Bool.false_eq_true, ite_false, ite_true,
          show (1 : ℕ) ≠ 0 by omega]
        refine sr2itEncD_congr fun c hc => ?_
        rw [sr2lnkrfd_dg hκ hg hs hc]; rfl
      · simp only [Sr2lnklGeo.gAbu, hden, Bool.false_eq_true, ite_false, ite_true,
          show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
        refine sr2itEncD_congr fun c hc => ?_
        rw [sr2lnkrfd_dg hκ hg hs hc]; rfl
    · interval_cases κ <;> simp [Sr2lnklGeo.gAcu, Sr2lnklGeo.gCu, Sr2lnklGeo.gAbu, hden]
  · intro g hg
    have hg' : g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) := by rw [hG]; exact hg
    rw [hUL g hg]
    unfold sr2lnkrfdBs
    interval_cases κ
    · simpa using Γ.hA g hg'
    · simpa using Γ.hC g hg'
    · simpa using Γ.hB g hg'
  · intro g hg hdn
    have hg' : g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) := by rw [hG]; exact hg
    have hdn' : Γ.dense g = true := by
      have := (sr2lnkrfd_DN_getD L nc hg).1 (by simpa using hdn)
      exact this
    rw [hUL g hg, Γ.dU g hdn']
    interval_cases κ <;> simp

end Enc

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
# `sr2lnkra_fr_done`: the radix products of the frame codes (`ModSr2LayNestedKindRamFrDoneHp`)

Prefix `sr2lnkrfd`. The frame sizes `nBin = nOut · ACU^t`, `nRow`, `nMid` involve the products
`(sr2lnkfA ent).prod` etc. of the group radix lists.
* `sr2lnkrfd_bs_prod`: `(Bs κ).prod = ∏_{g < nb} UL κ [g] ^ ks g`.
* `sr2lnkrfdPrE`: `∏_{s<t} ∏_{g<nb} ∏_{c<ks g} UL[g]` as an expression; **`sr2lnkrfd_pr`**: its value
  `(∏_g UL[g]^{ks g})^t`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lnkrfd_map_prod (f : ℕ → ℕ) : ∀ n : ℕ, ((List.range n).map f).prod = ∏ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.prod_append, Finset.prod_range_succ,
      sr2lnkrfd_map_prod f n]; simp

theorem sr2lnkrfd_list_prod (l : List ℕ) (n : ℕ) (hl : l.length = n) :
    l.prod = ∏ i ∈ range n, l.getD i 1 := by
  rw [← sr2lnkrfd_map_prod]
  congr 1
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

section Geo

variable {L : Sr2LaySpec} {nc : ℕ} {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc}
  {om : Sr2lnkxOm L nc} {η : ℚ} {N : ℕ} {es : List ℕ}

/-- **The product of the radix list of kind `κ`** as a product over groups of copy powers. -/
theorem sr2lnkrfd_bs_prod {κ : ℕ} (hκ : κ < 3) :
    (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) κ).prod =
      ∏ g ∈ range L.nb, ((sr2lnkrfdUL L nc κ).getD g 0) ^
        (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks g := by
  set Γ := sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om with hΓ
  have hG := sr2lnkrfd_G (L := L) (nc := nc) (η := η) (N := N) (es := es)
  have hlen : (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) κ).length = L.nb := by
    unfold sr2lnkrfdBs
    split_ifs
    · rw [sr2lnkf_lenA]; exact hG
    · rw [sr2lnkf_lenC]; exact hG
    · rw [sr2lnkf_lenB]; exact hG
  rw [sr2lnkrfd_list_prod _ _ hlen]
  refine Finset.prod_congr rfl fun g hg => ?_
  have hg' : g < L.nb := Finset.mem_range.mp hg
  have hg'' : g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) := by rw [hG]; exact hg'
  have hU : (sr2lnkrfdUL L nc κ).getD g 0 = if κ = 0 then (Γ.u g).1 else
      if κ = 1 then (Γ.u g).2.2 else (Γ.u g).2.1 := sr2lnkrfd_UL_getD L nc hκ hg'
  rw [hU]
  unfold sr2lnkrfdBs
  interval_cases κ
  · simpa using Γ.hA g hg''
  · simpa using Γ.hC g hg''
  · simpa using Γ.hB g hg''

end Geo

/-- **The product expression**: `t` at level `lt`, `P` at level `lP`, the copy counts at
`P + kOff + g`, the radix table `tbl`; `ℓ = env.length`. -/
def sr2lnkrfdPrE (lP lt kOff nb ℓ : ℕ) (tbl : List ℕ) : Sr2lnkrexE :=
  .red .prod (.v lt) (.c 1)
    (.red .prod (.c nb) (.c 1)
      (.red .prod (.ld (.add (.add (.v lP) (.c kOff)) (.v (ℓ + 1)))) (.c 1)
        (.tab tbl (.v (ℓ + 1)))))

/-- Its time bound. -/
def sr2lnkrfdPrT (t nb Kc len : ℕ) : ℕ :=
  100 + t * (50 + nb * (200 + Kc * (15 * (len + 1) + 200) + 50) + 50)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The radix product** `(∏_g UL[g]^{ks g})^t`. -/
theorem sr2lnkrfd_pr {env : List ℕ} {lP lt kOff nb ℓ P t Kc : ℕ} {tbl : List ℕ} {ks : ℕ → ℕ}
    (hℓ : env.length = ℓ) (hlP : lP < ℓ) (hP : env.getD lP 0 = P) (hlt : lt < ℓ)
    (ht : env.getD lt 0 = t) (hS : P + kOff + nb ≤ S)
    (hout : ∀ g < nb, P + kOff + g < PB ∨ PB + D ≤ P + kOff + g)
    (hks : ∀ g < nb, ν (P + kOff + g) = (ks g : ℤ)) (hKc : ∀ g < nb, ks g ≤ Kc)
    (hpos : ∀ g < nb, 1 ≤ tbl.getD g 0) (hglen : nb ≤ tbl.length) (hSW : (S : ℤ) ≤ W)
    (hT : ∀ y ∈ tbl, (y : ℤ) ≤ W) (hlen : (tbl.length : ℤ) ≤ W)
    (hkW : (Kc : ℤ) + 1 ≤ W) (hnb : (nb : ℤ) + 1 ≤ W) (htW : (t : ℤ) + 1 ≤ W)
    (hkO : (kOff : ℤ) ≤ W)
    (hQ : ((∏ g ∈ range nb, tbl.getD g 0 ^ ks g : ℕ) : ℤ) ≤ W)
    (hQt : (((∏ g ∈ range nb, tbl.getD g 0 ^ ks g) ^ t : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfdPrE lP lt kOff nb ℓ tbl) env
      ((∏ g ∈ range nb, tbl.getD g 0 ^ ks g) ^ t) (sr2lnkrfdPrT t nb Kc tbl.length) := by
  have hSn : ∀ x : ℕ, x ≤ S → (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hSW
  have hu1 : ∀ g < nb, 1 ≤ tbl.getD g 0 ^ ks g := fun g hg => Nat.one_le_pow _ _ (hpos g hg)
  have hQ1 : 1 ≤ ∏ g ∈ range nb, tbl.getD g 0 ^ ks g :=
    Nat.succ_le_of_lt (Finset.prod_pos (fun g hg => hu1 g (mem_range.mp hg)))
  set Q := ∏ g ∈ range nb, tbl.getD g 0 ^ ks g with hQdef
  have hle1 : ∀ g < nb, tbl.getD g 0 ^ ks g ≤ Q := fun g hg =>
    Finset.single_le_prod' (f := fun g => tbl.getD g 0 ^ ks g)
      (fun g hg => hu1 g (mem_range.mp hg)) (mem_range.mpr hg)
  have hWn : ∀ x : ℕ, x ≤ Q → (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hQ
  -- innermost
  have gI : ∀ g < nb, ∀ s c : ℕ, Sr2lnkrexG W S PB D ν (.tab tbl (.v (ℓ + 1)))
      (env ++ [s, g, c]) (tbl.getD g 0) (15 + 15 * (tbl.length + 1)) := by
    intro g hg s c
    have e : (env ++ [s, g, c]).getD (ℓ + 1) 0 = g := by
      rw [← hℓ]; simp [List.getD_eq_getElem?_getD]
    have hgW : (g : ℤ) ≤ W := by
      have : (g : ℤ) ≤ nb := by exact_mod_cast hg.le
      omega
    have gv := v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [s, g, c])
      (k := ℓ + 1) (by simp [hℓ]) (by rw [e]; exact hgW)
    rw [e] at gv
    exact (tab gv hT hlen).mono le_rfl
  -- inner product over copies
  have gM : ∀ g < nb, ∀ s : ℕ, Sr2lnkrexG W S PB D ν
      (.red .prod (.ld (.add (.add (.v lP) (.c kOff)) (.v (ℓ + 1)))) (.c 1) (.tab tbl (.v (ℓ + 1))))
      (env ++ [s, g]) (tbl.getD g 0 ^ ks g)
      (200 + Kc * (15 * (tbl.length + 1) + 200)) := by
    intro g hg s
    have e1 : (env ++ [s, g]).getD lP 0 = P := by
      rw [sr2lnkrexm_getD_left _ (by omega), hP]
    have e2 : (env ++ [s, g]).getD (ℓ + 1) 0 = g := by
      rw [← hℓ]; simp [List.getD_eq_getElem?_getD]
    have g1 := v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [s, g]) (k := lP)
      (by simp [hℓ]; omega) (by rw [e1]; exact hSn _ (by omega))
    have g2 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [s, g])
      (n := kOff) hkO
    have g3 := v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [s, g])
      (k := ℓ + 1) (by simp [hℓ]) (by rw [e2]; exact hSn _ (by omega))
    rw [e1] at g1
    rw [e2] at g3
    have g12 := add g1 g2 (hSn _ (by omega))
    have g123 := add g12 g3 (hSn _ (by omega))
    have gn := ldv g123 (by omega) (hout g hg) (hks g hg)
      (by have h := hKc g hg; omega)
    have hp := prod (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [s, g])
      (n := .ld (.add (.add (.v lP) (.c kOff)) (.v (ℓ + 1)))) (b := .tab tbl (.v (ℓ + 1)))
      (m := ks g) (tn := _) (tb := 15 + 15 * (tbl.length + 1)) (fun _ => tbl.getD g 0) gn
      (by have := hKc g hg; omega) (fun c _ => by simpa using gI g hg s c)
      (fun j hj => by
        simp only [Finset.prod_const, Finset.card_range]
        exact hWn _ (le_trans (Nat.pow_le_pow_right (hpos g hg) hj) (hle1 g hg)))
    simp only [Finset.prod_const, Finset.card_range] at hp
    refine hp.mono ?_
    have hk := hKc g hg
    have : ks g * (15 + 15 * (tbl.length + 1) + 50) ≤ Kc * (15 * (tbl.length + 1) + 200) :=
      Nat.mul_le_mul hk (by omega)
    omega
  -- middle product over groups
  have gO : ∀ s : ℕ, Sr2lnkrexG W S PB D ν
      (.red .prod (.c nb) (.c 1)
        (.red .prod (.ld (.add (.add (.v lP) (.c kOff)) (.v (ℓ + 1)))) (.c 1)
          (.tab tbl (.v (ℓ + 1)))))
      (env ++ [s]) Q (50 + nb * (200 + Kc * (15 * (tbl.length + 1) + 200) + 50)) := by
    intro s
    have hn := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [s]) (n := nb)
      (by omega)
    have hp := prod (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [s])
      (m := nb) (f := fun g => tbl.getD g 0 ^ ks g) hn (by omega)
      (fun g hg => by simpa using gM g hg s)
      (fun j hj => by
        exact hWn _ (Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_subset_range.mpr hj)
          (fun g hg _ => hu1 g (mem_range.mp hg))))
    refine hp.mono ?_
    omega
  have hn := v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (k := lt)
    (by omega) (by rw [ht]; omega)
  rw [ht] at hn
  have hp := prod (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (m := t)
    (f := fun _ => Q) hn (by omega) (fun s _ => by simpa using gO s)
    (fun j hj => by
      simp only [Finset.prod_const, Finset.card_range]
      exact le_trans (by exact_mod_cast Nat.pow_le_pow_right hQ1 hj) hQt)
  simp only [Finset.prod_const, Finset.card_range] at hp
  refine hp.mono ?_
  unfold sr2lnkrfdPrT
  nlinarith

end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lnkra_fr_done`: the flat Horner fold as one expression (`ModSr2LayNestedKindRamFrDoneFold`)

Prefix `sr2lnkrfd`. Generic. `sr2lnkrfdFoldE n z UL DN Wt Me κ X Y Z ℓ` is the fold loop over `n`
(`= t·G·Kc`) from the init expression `z`, with the Horner step `sr2lnkrfWrBkE` (level `ℓ` =
environment length). **`Sr2lnkrexG.sr2lnkrfd_fold`**: value `sr2lnkrfHo pre r d m`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- The loop bound `t · G · Kc` (environment of any length). -/
def sr2lnkrfdNE (Λ : Sr2lnkrexrL) : Sr2lnkrexE := mul (mul (v Λ.lt) (c Λ.G)) (v Λ.lK)

/-- The fold from `z` with the Horner step. -/
def sr2lnkrfdFoldE (z : Sr2lnkrexE) (Λ : Sr2lnkrexrL) (UL DN Wt Me : List ℕ) (κ : ℕ)
    (X Y Z : Sr2lnkrexE) (ℓ : ℕ) : Sr2lnkrexE :=
  .red .fold (sr2lnkrfdNE Λ) z (sr2lnkrfWrBkE Λ UL DN Wt Me κ X Y Z ℓ)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

/-- The value of the loop bound. -/
theorem sr2lnkrfd_n {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks)
    (hW : ((t * Λ.G * Kc : ℕ) : ℤ) ≤ W) (hW' : ((t * Λ.G : ℕ) : ℤ) ≤ W) (htW : (t : ℤ) ≤ W)
    (hGW : (Λ.G : ℤ) ≤ W) (hKW : (Kc : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfdNE Λ) env (t * Λ.G * Kc) 100 := by
  have vt := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) H.lt H.vt htW
  have vK := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) H.lK H.vK hKW
  have g1 := mul vt (c (n := Λ.G) hGW) hW'
  have g2 := mul g1 vK hW
  exact g2.mono (by omega)

set_option maxHeartbeats 8000000 in
/-- **The fold**: the flat Horner value. -/
theorem sr2lnkrfd_fold {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {UL DN Wt Me : List ℕ} {κ ℓ m M : ℕ}
    (hκ : κ < 3) {X Y Z : Sr2lnkrexE} {fx fy fz : ℕ → ℕ → ℕ → ℕ} {tX tY tZ : ℕ}
    (hℓ : env.length = ℓ) (hm : m = t * Λ.G * Kc) (hMW : (M : ℤ) ≤ W)
    (hMb : m + Kc + Λ.G + P + Λ.kOff + t + UL.length + DN.length + Wt.length + Me.length +
      5 * Λ.G + 5 ≤ M)
    (hUL : ∀ y ∈ UL, y ≤ M) (hDN : ∀ y ∈ DN, y ≤ M) (hWt : ∀ y ∈ Wt, y ≤ M)
    (hMe : ∀ y ∈ Me, y ≤ M) (hMe4 : ∀ g < Λ.G, 1 ≤ Me.getD (5 * g + 4) 0)
    (hix : ∀ s < t, ∀ g < Λ.G, ∀ cc < ks g,
      Me.getD (5 * g + κ) 0 + ((fx s g cc * Me.getD (5 * g + 3) 0 + fy s g cc) *
        Me.getD (5 * g + 4) 0 + fz s g cc) ≤ M)
    (hXYZ : ∀ (p acc : ℕ), p < m → p % Kc < ks (p / Kc % Λ.G) →
      Sr2lnkrexG W S PB D ν X (env ++ [p, acc, p % Kc, p / Kc % Λ.G, p / Kc / Λ.G,
          ks (p / Kc % Λ.G), t - 1 - p / Kc / Λ.G, ks (p / Kc % Λ.G) - 1 - p % Kc])
        (fx (t - 1 - p / Kc / Λ.G) (p / Kc % Λ.G) (ks (p / Kc % Λ.G) - 1 - p % Kc)) tX ∧
      Sr2lnkrexG W S PB D ν Y (env ++ [p, acc, p % Kc, p / Kc % Λ.G, p / Kc / Λ.G,
          ks (p / Kc % Λ.G), t - 1 - p / Kc / Λ.G, ks (p / Kc % Λ.G) - 1 - p % Kc])
        (fy (t - 1 - p / Kc / Λ.G) (p / Kc % Λ.G) (ks (p / Kc % Λ.G) - 1 - p % Kc)) tY ∧
      Sr2lnkrexG W S PB D ν Z (env ++ [p, acc, p % Kc, p / Kc % Λ.G, p / Kc / Λ.G,
          ks (p / Kc % Λ.G), t - 1 - p / Kc / Λ.G, ks (p / Kc % Λ.G) - 1 - p % Kc])
        (fz (t - 1 - p / Kc / Λ.G) (p / Kc % Λ.G) (ks (p / Kc % Λ.G) - 1 - p % Kc)) tZ)
    {z : Sr2lnkrexE} {pre tz : ℕ} (hz : Sr2lnkrexG W S PB D ν z env pre tz)
    (hHW : ∀ j ≤ m, ((sr2lnkrfHo pre (sr2lnkrfFR Λ.G Kc ks (fun g => UL.getD g 0))
      (sr2lnkrfFD t Λ.G Kc ks (fun g => decide (DN.getD g 0 ≠ 0))
        (fun s g cc => sr2lnkrfWrDg Wt Me κ g (fx s g cc) (fy s g cc) (fz s g cc))) j : ℕ) : ℤ) ≤ W)
    (hmW : (m : ℤ) + 1 ≤ W) (hn : ((t * Λ.G : ℕ) : ℤ) ≤ W) (hn' : ((t * Λ.G * Kc : ℕ) : ℤ) ≤ W)
    (htW : (t : ℤ) ≤ W) (hGW : (Λ.G : ℤ) ≤ W) (hKW : (Kc : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfdFoldE z Λ UL DN Wt Me κ X Y Z ℓ) env
      (sr2lnkrfHo pre (sr2lnkrfFR Λ.G Kc ks (fun g => UL.getD g 0))
        (sr2lnkrfFD t Λ.G Kc ks (fun g => decide (DN.getD g 0 ≠ 0))
          (fun s g cc => sr2lnkrfWrDg Wt Me κ g (fx s g cc) (fy s g cc) (fz s g cc))) m)
      (tz + 100 + 30 + m * (sr2lnkrfWrBkT UL DN Wt Me m tX tY tZ + 50)) := by
  have hn0 := sr2lnkrfd_n H (hm ▸ hn') hn htW hGW hKW
  refine sr2lnkrfWr_ho hz (hm ▸ hn0) hmW ?_ fun j hj => hHW (j + 1) hj
  intro j hj
  exact sr2lnkrfWr_bk H hκ hℓ hm hMW hMb hUL hDN hWt hMe hMe4 hix hXYZ hj (hHW j hj.le)
    (hHW (j + 1) hj)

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
# `sr2lnkra_fr_done`: the frame code of kind `κ` as an expression (`ModSr2LayNestedKindRamFrDoneKd`)

Prefix `sr2lnkrfd`. **`Sr2lnkrexG.sr2lnkrfd_kind`**: the fold `sr2lnkrfdFoldE z …` of kind `κ`
(0 bin, 1 row, 2 middle) with the field expressions `vf₁` (row word at level `lv`), `af₃`, `af₁`
(pool word at level `la`) has the value `sr2lnkfEnc (bs κ) t pre (Γ.gκ t v a)` when the init
expression `z` has the value `pre`. The flat radix bundles `Sr2lnkrfWrFH` are those of `WrPr`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- The field expressions of the fold at environment length `ℓ + 8`. -/
abbrev sr2lnkrfdFx (FV : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ℓ lv : ℕ) : Sr2lnkrexE :=
  sr2lnkrtEdDwFd FV Λ (ℓ + 8) lv (ℓ + 6) (ℓ + 3) (ℓ + 7) 1
abbrev sr2lnkrfdFy (FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ℓ la : ℕ) : Sr2lnkrexE :=
  sr2lnkrtEdDwFd FA Λ (ℓ + 8) la (ℓ + 6) (ℓ + 3) (ℓ + 7) 3
abbrev sr2lnkrfdFz (FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ℓ la : ℕ) : Sr2lnkrexE :=
  sr2lnkrtEdDwFd FA Λ (ℓ + 8) la (ℓ + 6) (ℓ + 3) (ℓ + 7) 1

/-- The kind expression. -/
def sr2lnkrfdKindE (z : Sr2lnkrexE) (FV FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (UL DN Wt Me : List ℕ)
    (κ ℓ lv la : ℕ) : Sr2lnkrexE :=
  sr2lnkrfdFoldE z Λ UL DN Wt Me κ (sr2lnkrfdFx FV Λ ℓ lv) (sr2lnkrfdFy FA Λ ℓ la)
    (sr2lnkrfdFz FA Λ ℓ la) ℓ

/-- A field of the radix bundle is the geometry's field. -/
theorem sr2lnkrfd_fd_eq {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {F : Sr2lnkrexrF}
    {Λ : Sr2lnkrexrL} {nk : ℕ} {w : ℕ → ℕ → ℕ} {wm : ℕ} {t : ℕ}
    (H : Sr2lnkrfWrFH Γ F Λ Γ.ks nk w wm) (x s g c q : ℕ) :
    incSplitDigit (F.bs Λ t Γ.Kc Γ.ks) x (sr2lnklIx Λ.G Γ.Kc F.nk s g c q) =
      sr2lnklFld t (sr2lnklG ent) Γ.Kc nk (sr2lnklR Γ.ks w) x s g c q := by
  rw [H.bs t, H.nkE, H.G]; rfl

theorem sr2lnkrfd_ho_mono (top : ℕ) (r d : ℕ → ℕ) : ∀ {k : ℕ}, (∀ i < k, 1 ≤ r i) →
    ∀ j ≤ k, sr2lnkrfHo top r d j ≤ sr2lnkrfHo top r d k
  | 0, _, j, hj => by
    have : j = 0 := by omega
    subst this; exact le_rfl
  | k + 1, hr, j, hj => by
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · have ih := sr2lnkrfd_ho_mono (k := k) top r d (fun i hi => hr i (by omega)) j (by omega)
      refine le_trans ih ?_
      show sr2lnkrfHo top r d k ≤ sr2lnkrfHo top r d k * r k + d k
      have := Nat.le_mul_of_pos_right (sr2lnkrfHo top r d k) (hr k (by omega))
      omega
    · have : j = k + 1 := by omega
      subst this; exact le_rfl

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {L : Sr2LaySpec} {nc : ℕ} {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc} {om : Sr2lnkxOm L nc}
  {η : ℚ} {N : ℕ} {es : List ℕ}

set_option maxHeartbeats 16000000 in
/-- **The frame code of kind `κ`.** -/
theorem sr2lnkrfd_kind {κ : ℕ} (hκ : κ < 3)
    {Γ : Sr2lnklGeo (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)}
    (hΓ : Γ = sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om) {FV FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {wm : ℕ}
    (HV : Sr2lnkrfWrFH Γ FV Λ
      Γ.ks 2
      Γ.wV wm)
    (HA : Sr2lnkrfWrFH Γ FA Λ
      Γ.ks 5
      Γ.wA wm)
    {P t : ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc
      Γ.ks)
    {ℓ lv la v a X M : ℕ} (hℓ : env.length = ℓ) (vv : lv < ℓ ∧ env.getD lv 0 = v)
    (va : la < ℓ ∧ env.getD la 0 = a) (hvX : v ≤ X) (haX : a ≤ X) (hMW : (M : ℤ) ≤ W)
    (hMb : t * Λ.G * Γ.Kc +
      Γ.Kc + Λ.G + P + Λ.kOff + t +
      (sr2lnkrfdUL L nc κ).length + (sr2lnkrfdDN L nc).length + (sr2lnkrfW12Tab L nc om).length +
      (sr2lnkrfW12Meta L nc).length + 5 * Λ.G + 5 ≤ M)
    (hUL : ∀ y ∈ sr2lnkrfdUL L nc κ, y ≤ M) (hDN : ∀ y ∈ sr2lnkrfdDN L nc, y ≤ M)
    (hWt : ∀ y ∈ sr2lnkrfW12Tab L nc om, y ≤ M) (hMe : ∀ y ∈ sr2lnkrfW12Meta L nc, y ≤ M)
    (hWV : ((sr2lnkrtEdDwB (t * Λ.G * Γ.Kc * 2)
      Γ.Kc Λ.G 2 FV.wl.length wm t
      (FV.bs Λ t Γ.Kc
        Γ.ks).prod X : ℕ) : ℤ) ≤ W)
    (hWA : ((sr2lnkrtEdDwB (t * Λ.G * Γ.Kc * 5)
      Γ.Kc Λ.G 5 FA.wl.length wm t
      (FA.bs Λ t Γ.Kc
        Γ.ks).prod X : ℕ) : ℤ) ≤ W)
    {z : Sr2lnkrexE} {pre tz : ℕ} (hz : Sr2lnkrexG W S PB D ν z env pre tz)
    (hULpos : ∀ g < Λ.G, 1 ≤ (sr2lnkrfdUL L nc κ).getD g 0)
    (hfin : ((sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) κ) t pre
      (sr2lnkrfdGd Γ κ t v a) : ℕ) : ℤ) ≤ W)
    (hmW : ((t * Λ.G * Γ.Kc : ℕ) : ℤ) + 1 ≤ W)
    (hn : ((t * Λ.G : ℕ) : ℤ) ≤ W) (htW : (t : ℤ) ≤ W) (hGW : (Λ.G : ℤ) ≤ W)
    (hKW : (Γ.Kc : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν
      (sr2lnkrfdKindE z FV FA Λ (sr2lnkrfdUL L nc κ) (sr2lnkrfdDN L nc) (sr2lnkrfW12Tab L nc om)
        (sr2lnkrfW12Meta L nc) κ ℓ lv la) env
      (sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) κ) t pre
        (sr2lnkrfdGd Γ κ t v a))
      (tz + 100 + 30 + t * Λ.G * Γ.Kc *
        (sr2lnkrfWrBkT (sr2lnkrfdUL L nc κ) (sr2lnkrfdDN L nc) (sr2lnkrfW12Tab L nc om)
          (sr2lnkrfW12Meta L nc) (t * Λ.G * Γ.Kc)
          (sr2lnkrtEdDwFdT X (FV.bs Λ t Γ.Kc
            Γ.ks).prod
            (t * Λ.G * Γ.Kc * 2) FV.wl.length wm)
          (sr2lnkrtEdDwFdT X (FA.bs Λ t Γ.Kc
            Γ.ks).prod
            (t * Λ.G * Γ.Kc * 5) FA.wl.length wm)
          (sr2lnkrtEdDwFdT X (FA.bs Λ t Γ.Kc
            Γ.ks).prod
            (t * Λ.G * Γ.Kc * 5) FA.wl.length wm)
          + 50)) := by
  classical
  subst hΓ
  set Γ := sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om with hΓ
  have hGL : Λ.G = L.nb := by rw [HV.G]; exact sr2lnkrfd_G
  have hmW' : ((t * Λ.G * Γ.Kc : ℕ) : ℤ) ≤ W := by linarith
  have hMe4 : ∀ g < Λ.G, 1 ≤ (sr2lnkrfW12Meta L nc).getD (5 * g + 4) 0 := fun g hg => by
    have := sr2lnkrf_w12meta_get L nc (show g < L.nb by rw [← hGL]; exact hg)
      (show 4 < 5 by norm_num)
    rw [this]; simp only [List.getD_cons_succ, List.getD_cons_zero]
    exact Nat.one_le_two_pow
  have hix : ∀ s < t, ∀ g < Λ.G, ∀ cc < Γ.ks g,
      (sr2lnkrfW12Meta L nc).getD (5 * g + κ) 0 + ((Γ.vf t v s g cc 1 *
        (sr2lnkrfW12Meta L nc).getD (5 * g + 3) 0 + Γ.af t a s g cc 3) *
        (sr2lnkrfW12Meta L nc).getD (5 * g + 4) 0 + Γ.af t a s g cc 1) ≤ M := by
    intro s hs g hg cc hcc
    have := sr2lnkrfd_ix_lt (hcap := hcap) (om := om) (η := η) (N := N) (es := es) (v := v)
      (a := a) hκ (show g < L.nb by rw [← hGL]; exact hg) hs hcc
    exact le_trans this.le (by omega)
  have hXYZ : ∀ (p acc : ℕ), p < t * Λ.G * Γ.Kc → p % Γ.Kc < Γ.ks (p / Γ.Kc % Λ.G) →
      Sr2lnkrexG W S PB D ν (sr2lnkrfdFx FV Λ ℓ lv) (env ++ [p, acc, p % Γ.Kc,
        p / Γ.Kc % Λ.G, p / Γ.Kc / Λ.G, Γ.ks (p / Γ.Kc % Λ.G), t - 1 - p / Γ.Kc / Λ.G,
        Γ.ks (p / Γ.Kc % Λ.G) - 1 - p % Γ.Kc])
        (Γ.vf t v (t - 1 - p / Γ.Kc / Λ.G) (p / Γ.Kc % Λ.G)
          (Γ.ks (p / Γ.Kc % Λ.G) - 1 - p % Γ.Kc) 1)
        (sr2lnkrtEdDwFdT X (FV.bs Λ t Γ.Kc Γ.ks).prod (t * Λ.G * Γ.Kc * 2) FV.wl.length wm) ∧
      Sr2lnkrexG W S PB D ν (sr2lnkrfdFy FA Λ ℓ la) (env ++ [p, acc, p % Γ.Kc,
        p / Γ.Kc % Λ.G, p / Γ.Kc / Λ.G, Γ.ks (p / Γ.Kc % Λ.G), t - 1 - p / Γ.Kc / Λ.G,
        Γ.ks (p / Γ.Kc % Λ.G) - 1 - p % Γ.Kc])
        (Γ.af t a (t - 1 - p / Γ.Kc / Λ.G) (p / Γ.Kc % Λ.G)
          (Γ.ks (p / Γ.Kc % Λ.G) - 1 - p % Γ.Kc) 3)
        (sr2lnkrtEdDwFdT X (FA.bs Λ t Γ.Kc Γ.ks).prod (t * Λ.G * Γ.Kc * 5) FA.wl.length wm) ∧
      Sr2lnkrexG W S PB D ν (sr2lnkrfdFz FA Λ ℓ la) (env ++ [p, acc, p % Γ.Kc,
        p / Γ.Kc % Λ.G, p / Γ.Kc / Λ.G, Γ.ks (p / Γ.Kc % Λ.G), t - 1 - p / Γ.Kc / Λ.G,
        Γ.ks (p / Γ.Kc % Λ.G) - 1 - p % Γ.Kc])
        (Γ.af t a (t - 1 - p / Γ.Kc / Λ.G) (p / Γ.Kc % Λ.G)
          (Γ.ks (p / Γ.Kc % Λ.G) - 1 - p % Γ.Kc) 1)
        (sr2lnkrtEdDwFdT X (FA.bs Λ t Γ.Kc Γ.ks).prod (t * Λ.G * Γ.Kc * 5) FA.wl.length wm) := by
    intro p acc hp hpk
    have Kc0 := H.Kc0
    have hG0 : 0 < Λ.G := by
      rcases Nat.eq_zero_or_pos Λ.G with h | h
      · rw [h] at hp; simp at hp
      · exact h
    set g := p / Γ.Kc % Λ.G with hg
    set s' := p / Γ.Kc / Λ.G with hs'
    set c' := p % Γ.Kc with hc'
    have hgG : g < Λ.G := Nat.mod_lt _ hG0
    have hs't : s' < t := by
      rw [hs', Nat.div_div_eq_div_mul]
      exact Nat.div_lt_of_lt_mul (by nlinarith [hp])
    have hkK : Γ.ks g ≤ Γ.Kc := H.ksle g hgG
    have hcc : Γ.ks g - 1 - c' < Γ.Kc := by omega
    have ht0 : 0 < t := lt_of_le_of_lt (Nat.zero_le _) hs't
    have hst : t - 1 - s' < t := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt ht0 one_pos)
    clear_value g s' c'
    set E := env ++ [p, acc, c', g, s', Γ.ks g, t - 1 - s', Γ.ks g - 1 - c'] with hE
    have lE : E.length = ℓ + 8 := by rw [hE]; simp [hℓ]
    have ea := sr2lnkrfWr_at (env := env) hℓ
    have gE : ∀ j y, j < 8 → [p, acc, c', g, s', Γ.ks g, t - 1 - s',
        Γ.ks g - 1 - c'].getD j 0 = y → ℓ + j < ℓ + 8 ∧ E.getD (ℓ + j) 0 = y :=
      fun j y hj hy => ⟨by omega, by rw [hE, ea]; exact hy⟩
    have HE := H.app [p, acc, c', g, s', Γ.ks g, t - 1 - s', Γ.ks g - 1 - c']
    have lt₁ : lv < ℓ + 8 ∧ E.getD lv 0 = v := ⟨by omega, by
      rw [hE, sr2lnkrexm_getD_left _ (by omega)]; exact vv.2⟩
    have lt₂ : la < ℓ + 8 ∧ E.getD la 0 = a := ⟨by omega, by
      rw [hE, sr2lnkrexm_getD_left _ (by omega)]; exact va.2⟩
    have fx := sr2lnkrtEdDw_fd (F := FV) (q := 1) (ℓ := ℓ + 8) HE lE lt₁ (gE 6 _ (by omega) rfl)
      (gE 3 _ (by omega) rfl) (gE 7 _ (by omega) rfl) hst hgG hcc
      (by rw [HV.nkE]; norm_num) hvX HV.mE (by rw [HV.nkE]; exact hWV)
    have fy := sr2lnkrtEdDw_fd (F := FA) (q := 3) (ℓ := ℓ + 8) HE lE lt₂ (gE 6 _ (by omega) rfl)
      (gE 3 _ (by omega) rfl) (gE 7 _ (by omega) rfl) hst hgG hcc
      (by rw [HA.nkE]; norm_num) haX HA.mE (by rw [HA.nkE]; exact hWA)
    have fz := sr2lnkrtEdDw_fd (F := FA) (q := 1) (ℓ := ℓ + 8) HE lE lt₂ (gE 6 _ (by omega) rfl)
      (gE 3 _ (by omega) rfl) (gE 7 _ (by omega) rfl) hst hgG hcc
      (by rw [HA.nkE]; norm_num) haX HA.mE (by rw [HA.nkE]; exact hWA)
    have e6 : [p, acc, c', g, s', Γ.ks g, t - 1 - s', Γ.ks g - 1 - c'].getD 6 0 = t - 1 - s' := rfl
    have e3 : [p, acc, c', g, s', Γ.ks g, t - 1 - s', Γ.ks g - 1 - c'].getD 3 0 = g := rfl
    have e7 : [p, acc, c', g, s', Γ.ks g, t - 1 - s', Γ.ks g - 1 - c'].getD 7 0 =
      Γ.ks g - 1 - c' := rfl
    rw [sr2lnkrfd_fd_eq HV, e6, e3, e7, HV.nkE] at fx
    rw [sr2lnkrfd_fd_eq HA, e6, e3, e7, HA.nkE] at fy fz
    exact ⟨fx, fy, fz⟩
  have hval : sr2lnkrfHo pre
      (sr2lnkrfFR Λ.G Γ.Kc Γ.ks (fun g => (sr2lnkrfdUL L nc κ).getD g 0))
      (sr2lnkrfFD t Λ.G Γ.Kc Γ.ks (fun g => decide ((sr2lnkrfdDN L nc).getD g 0 ≠ 0))
        (fun s g cc => sr2lnkrfWrDg (sr2lnkrfW12Tab L nc om) (sr2lnkrfW12Meta L nc) κ g
          (Γ.vf t v s g cc 1) (Γ.af t a s g cc 3) (Γ.af t a s g cc 1)))
      (t * Λ.G * Γ.Kc) =
      sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) κ) t pre
        (sr2lnkrfdGd Γ κ t v a) := by
    rw [hGL, mul_assoc]; exact (sr2lnkrfd_enc_flat hκ t v a pre).symm
  have hHW : ∀ j ≤ t * Λ.G * Γ.Kc, ((sr2lnkrfHo pre
        (sr2lnkrfFR Λ.G Γ.Kc Γ.ks (fun g => (sr2lnkrfdUL L nc κ).getD g 0))
        (sr2lnkrfFD t Λ.G Γ.Kc Γ.ks (fun g => decide ((sr2lnkrfdDN L nc).getD g 0 ≠ 0))
          (fun s g cc => sr2lnkrfWrDg (sr2lnkrfW12Tab L nc om) (sr2lnkrfW12Meta L nc) κ g
            (Γ.vf t v s g cc 1) (Γ.af t a s g cc 3) (Γ.af t a s g cc 1))) j : ℕ) : ℤ) ≤ W := by
    intro j hj
    refine le_trans ?_ hfin
    rw [← hval]
    exact_mod_cast sr2lnkrfd_ho_mono _ _ _ (fun i hi => by
      have hG0 : 0 < Λ.G := by
        rcases Nat.eq_zero_or_pos Λ.G with h | h
        · rw [h] at hi; simp at hi
        · exact h
      unfold sr2lnkrfFR
      split_ifs
      · exact hULpos _ (Nat.mod_lt _ hG0)
      · exact le_rfl) j hj
  have hfold := sr2lnkrfd_fold (κ := κ) (fx := fun s g cc => Γ.vf t v s g cc 1)
    (fy := fun s g cc => Γ.af t a s g cc 3) (fz := fun s g cc => Γ.af t a s g cc 1)
    (X := sr2lnkrfdFx FV Λ ℓ lv) (Y := sr2lnkrfdFy FA Λ ℓ la) (Z := sr2lnkrfdFz FA Λ ℓ la)
    H hκ hℓ rfl hMW hMb hUL hDN hWt hMe hMe4 hix hXYZ hz hHW hmW hn hmW' htW hGW hKW
  rw [← hval]
  exact hfold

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
# Nested kind RAM, frame writer: the staging prefix with address-free word bounds
(`ModSr2LayNestedKindRamFrWrPrS`)

Prefix `sr2lnkrfWr`. The Ed prefix bundle `Sr2lnkrtEdSgPH` bounds `P + t + Kc + FR + …` by
`M ≤ W`, a sum of two addresses, which the frame driver cannot supply (`P`, `FR` are only
`< S`). `Sr2lnkrfWrPH` asks `S ≤ M`, `FR < S` and bounds only the non-addresses
`t + Kc + nT + nF + nB ≤ M`.
* **`Sr2lnkrexG.sr2lnkrfWr_pre`**: the prefix `sr2lnkrtEdSgPre mo b` (same expression).
* `sr2lnkrfWr_HP`: the radix data after the prefix.
* **`Sr2lnkrexG.sr2lnkrfWrClE_gP`**: the class expression under `Sr2lnkrfWrPH`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- The facts the prefix reads (address-free word bound). -/
structure Sr2lnkrfWrPH (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ) (mo C P t Kc FR nT nF nB M : ℕ) :
    Prop where
  SW : (S : ℤ) ≤ W
  MW : (M : ℤ) ≤ W
  C6 : ν (C + 6) = P
  C7 : ν (C + 7) = FR
  Pt : ν (P + (mo + 2)) = t
  PK : ν (P + (mo + 3)) = Kc
  PT : ν (P + (mo + 9)) = nT
  PF : ν (P + (mo + 11)) = nF
  PN : ν (P + (mo + 14)) = nB
  CS : C + 7 < S
  PS : P + (mo + 14) < S
  Cout : ∀ k < 8, C + k < PB ∨ PB + D ≤ C + k
  Pout : PB + D ≤ P
  SM : S ≤ M
  FRS : FR < S
  bd : t + Kc + nT + nF + nB ≤ M

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 2000000 in
/-- **The prefix** (address-free bounds). -/
theorem sr2lnkrfWr_pre {mo C P t Kc FR nT nF nB M : ℕ}
    (H : Sr2lnkrfWrPH W S PB D ν mo C P t Kc FR nT nF nB M) {env : List ℕ}
    (hl : env.length = 7) (hC : env.getD 5 0 = C) {b : Sr2lnkrexE} {y tb : ℕ}
    (hb : Sr2lnkrexG W S PB D ν b (env ++ [P, t, Kc, FR, nT, nF, nB]) y tb) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgPre mo b) env y (tb + 600) := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) H.MW
  have hPo : ∀ k, P + k < PB ∨ PB + D ≤ P + k := fun k => Or.inr (by have := H.Pout; omega)
  have bd := H.bd
  have hSM := H.SM
  have hPS := H.PS
  have hFRS := H.FRS
  have l5 : ∀ xs : List ℕ, 5 < (env ++ xs).length ∧ (env ++ xs).getD 5 0 = C := fun xs =>
    ⟨by simp [hl]; omega, by rw [sr2lnkrexm_getD_left _ (by omega), hC]⟩
  have l7 : ∀ xs : List ℕ, 7 < (env ++ [P] ++ xs).length ∧ (env ++ [P] ++ xs).getD 7 0 = P :=
    fun xs => ⟨by simp [hl], by
      rw [sr2lnkrexm_getD_left _ (by simp [hl]), sr2lnkrexr_getD_last _ _ _ hl.symm]⟩
  have r1 := sr2lnkrtEdRx_cx (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (k := 6)
    (by omega) hC (by have := H.CS; omega) (H.Cout 6 (by omega)) H.C6 (hWn _ (by omega)) H.SW
  have r2 := sr2lnkrtEdRx_cx (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := mo + 2)
    (l7 []).1 (l7 []).2 (by omega) (hPo _) H.Pt (hWn _ (by omega)) H.SW
  have r3 := sr2lnkrtEdRx_cx (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := mo + 3)
    (l7 [t]).1 (l7 [t]).2 (by omega) (hPo _) H.PK (hWn _ (by omega)) H.SW
  have r4 := sr2lnkrtEdRx_cx (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 7)
    (l5 [P, t, Kc]).1 (l5 [P, t, Kc]).2 (by have := H.CS; omega) (H.Cout 7 (by omega)) H.C7
    (hWn _ (by omega)) H.SW
  have r5 := sr2lnkrtEdRx_cx (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := mo + 9)
    (l7 [t, Kc, FR]).1 (l7 [t, Kc, FR]).2 (by omega) (hPo _) H.PT
    (hWn _ (by omega)) H.SW
  have r6 := sr2lnkrtEdRx_cx (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := mo + 11)
    (l7 [t, Kc, FR, nT]).1 (l7 [t, Kc, FR, nT]).2 (by omega) (hPo _) H.PF
    (hWn _ (by omega)) H.SW
  have r7 := sr2lnkrtEdRx_cx (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := mo + 14)
    (l7 [t, Kc, FR, nT, nF]).1 (l7 [t, Kc, FR, nT, nF]).2 (by omega) (hPo _) H.PN
    (hWn _ (by omega)) H.SW
  have hb' : Sr2lnkrexG W S PB D ν b
      (env ++ [P] ++ [t] ++ [Kc] ++ [FR] ++ [nT] ++ [nF] ++ [nB]) y tb := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hb
  have r2' : Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgRd 7 (mo + 2)) (env ++ [P]) t 60 := by
    simpa only [List.append_nil] using r2
  have r4' : Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgRd 5 7) (env ++ [P] ++ [t] ++ [Kc]) FR 60 := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using r4
  have r5' : Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgRd 7 (mo + 9))
      (env ++ [P] ++ [t] ++ [Kc] ++ [FR]) nT 60 := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using r5
  have r6' : Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgRd 7 (mo + 11))
      (env ++ [P] ++ [t] ++ [Kc] ++ [FR] ++ [nT]) nF 60 := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using r6
  have r7' : Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgRd 7 (mo + 14))
      (env ++ [P] ++ [t] ++ [Kc] ++ [FR] ++ [nT] ++ [nF]) nB 60 := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using r7
  exact (lett r1 (lett r2' (lett r3 (lett r4' (lett r5' (lett r6' (lett r7' hb'))))))).mono
    (by omega)

/-- The radix data after the prefix (address-free bundle). -/
theorem sr2lnkrfWr_HP {Λ : Sr2lnkrexrL} {mo C P t Kc FR nT nF nB M : ℕ} {ks : ℕ → ℕ}
    (HP : Sr2lnkrfWrPH W S PB D ν mo C P t Kc FR nT nF nB M) (hlP : Λ.lP = 7) (hlt : Λ.lt = 8)
    (hlK : Λ.lK = 9) (hks : ∀ g < Λ.G, ν (P + (Λ.kOff + g)) = ks g)
    (kS : P + Λ.kOff + Λ.G ≤ S) (Kc0 : 0 < Kc) (ksle : ∀ g < Λ.G, ks g ≤ Kc) {env : List ℕ}
    (hl : env.length = 7) :
    Sr2lnkrexrH Λ W S PB D ν (env ++ [P, t, Kc, FR, nT, nF, nB]) P t Kc ks where
  lP := by simp [hl, hlP]
  lt := by simp [hl, hlt]
  lK := by simp [hl, hlK]
  vP := by rw [hlP, sr2lnkrfWr_gd _ hl 0]; rfl
  vt := by rw [hlt, sr2lnkrfWr_gd _ hl 1]; rfl
  vK := by rw [hlK, sr2lnkrfWr_gd _ hl 2]; rfl
  hks := hks
  kS := kS
  kB := HP.Pout
  Kc0 := Kc0
  ksle := ksle
  SW := HP.SW

set_option maxHeartbeats 2000000 in
/-- **The class expression** at the call environment `[0, 0, 0, v, a, C, PB]`
(address-free bundle). -/
theorem sr2lnkrfWrClE_gP {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {FA : Sr2lnkrexrF}
    {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ} (HA : Sr2lnkrefkH Γ FA Λ ks wm)
    {mo C P t FR nT nF nB M : ℕ}
    (HP : Sr2lnkrfWrPH W S PB D ν mo C P t Γ.Kc FR nT nF nB M) (hlP : Λ.lP = 7)
    (hlt : Λ.lt = 8) (hlK : Λ.lK = 9) (hks : ∀ g < Λ.G, ν (P + (Λ.kOff + g)) = ks g)
    (kS : P + Λ.kOff + Λ.G ≤ S) (Kc0 : 0 < Γ.Kc) (ksle : ∀ g < Λ.G, ks g ≤ Γ.Kc)
    {env : List ℕ} {v a X : ℕ} (hl : env.length = 7) (hC : env.getD 5 0 = C)
    (vv : env.getD 3 0 = v) (va : env.getD 4 0 = a) (haX : a ≤ X)
    (hP3 : ν (P + 3) = Γ.PA t) (hP3S : P + 3 < S)
    (hW : ((16 * sr2lnkrtEdStM (t * Λ.G * Γ.Kc * 5) 0 Γ.Kc Λ.G t FA.wl.length 0 wm
      (FA.bs Λ t Γ.Kc ks).prod 0 X : ℕ) : ℤ) ≤ W)
    (hWc : ((Γ.PA t * (v + 1) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfWrClE mo FA Λ) env (Γ.tag t a + Γ.PA t * v)
      (sr2lnkrtEdStTgT (t * Λ.G * Γ.Kc * 5) FA.wl.length wm X (FA.bs Λ t Γ.Kc ks).prod + 720) := by
  have H := sr2lnkrfWr_HP HP hlP hlt hlK hks kS Kc0 ksle hl
  have h := sr2lnkrfWrCl HA H hlP (by simp [hl])
    (by rw [sr2lnkrexm_getD_left _ (by omega), vv])
    (by rw [sr2lnkrexm_getD_left _ (by omega), va]) haX hP3 hP3S hW hWc
  exact (sr2lnkrfWr_pre HP hl hC h).mono (by omega)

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
# `sr2lnkra_fr_done`: the ROW table expression (`ModSr2LayNestedKindRamFrDoneRow`)

Prefix `sr2lnkrfd`. `sr2lnkrfdRowE`: at the call environment `[0, 0, 0, v, a, C, PB]` (row word
`v` at level 3, pool word `a` at level 4), after the staging prefix `sr2lnkrtEdSgPre` it runs the
row-prefix expression `sr2lnkrfWrRpE` as the init of the kind-1 fold. **`Sr2lnkrexG.sr2lnkrfd_row`**:
its value is `Γ.addr.rowN (v, a) = sr2lnkfEnc (sr2lnkfC ent) t (Γ.rpreN t v a) (Γ.gCu t v a)`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- **The ROW table expression** (environment length `7` at entry, `14` after the prefix). -/
def sr2lnkrfdRowE (mo : ℕ) (FR FV FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (UL DN Wt Me : List ℕ) :
    Sr2lnkrexE :=
  sr2lnkrtEdSgPre mo
    (sr2lnkrfdKindE (sr2lnkrfWrRpE FR FV FA Λ 14 3 4) FV FA Λ UL DN Wt Me 1 14 3 4)

/-- The time of a kind fold (`m = t G Kc`, `prV`, `prA` the products of the `v`, `a` radix lists). -/
def sr2lnkrfdKT (UL DN Wt Me : List ℕ) (m X prV prA lV lA wm tz : ℕ) : ℕ :=
  tz + 100 + 30 + m * (sr2lnkrfWrBkT UL DN Wt Me m
    (sr2lnkrtEdDwFdT X prV (m * 2) lV wm) (sr2lnkrtEdDwFdT X prA (m * 5) lA wm)
    (sr2lnkrtEdDwFdT X prA (m * 5) lA wm) + 50)

/-- The facts of a kind fold that do not depend on the init or the point. -/
structure Sr2lnkrfdKH (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (κ : ℕ) (W : ℤ)
    {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (FV FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (wm P t X M : ℕ) : Prop where
  hMW : (M : ℤ) ≤ W
  hMb : t * Λ.G * Γ.Kc + Γ.Kc + Λ.G + P + Λ.kOff + t + (sr2lnkrfdUL L nc κ).length +
    (sr2lnkrfdDN L nc).length + (sr2lnkrfW12Tab L nc om).length +
    (sr2lnkrfW12Meta L nc).length + 5 * Λ.G + 5 ≤ M
  hUL : ∀ y ∈ sr2lnkrfdUL L nc κ, y ≤ M
  hDN : ∀ y ∈ sr2lnkrfdDN L nc, y ≤ M
  hWt : ∀ y ∈ sr2lnkrfW12Tab L nc om, y ≤ M
  hMe : ∀ y ∈ sr2lnkrfW12Meta L nc, y ≤ M
  hWV : ((sr2lnkrtEdDwB (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G 2 FV.wl.length wm t
    (FV.bs Λ t Γ.Kc Γ.ks).prod X : ℕ) : ℤ) ≤ W
  hWA : ((sr2lnkrtEdDwB (t * Λ.G * Γ.Kc * 5) Γ.Kc Λ.G 5 FA.wl.length wm t
    (FA.bs Λ t Γ.Kc Γ.ks).prod X : ℕ) : ℤ) ≤ W
  hmW : ((t * Λ.G * Γ.Kc : ℕ) : ℤ) + 1 ≤ W
  hn : ((t * Λ.G : ℕ) : ℤ) ≤ W
  htW : (t : ℤ) ≤ W
  hGW : (Λ.G : ℤ) ≤ W
  hKW : (Γ.Kc : ℤ) ≤ W
  hULpos : ∀ g < Λ.G, 1 ≤ (sr2lnkrfdUL L nc κ).getD g 0

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}
  {L : Sr2LaySpec} {nc : ℕ} {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc} {om : Sr2lnkxOm L nc}
  {η : ℚ} {N : ℕ} {es : List ℕ}

set_option maxHeartbeats 16000000 in
/-- **The ROW table value** at `(v, a)`. -/
theorem sr2lnkrfd_row {Γ : Sr2lnklGeo (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)}
    (hΓ : Γ = sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om)
    {FRf FV FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {wm : ℕ}
    (HR : Sr2lnkrfWrFH Γ FRf Λ Γ.ks 2 Γ.wR wm) (HV : Sr2lnkrfWrFH Γ FV Λ Γ.ks 2 Γ.wV wm)
    (HA : Sr2lnkrfWrFH Γ FA Λ Γ.ks 5 Γ.wA wm)
    {mo C P t FR nT nF nB M X : ℕ}
    (HP : Sr2lnkrfWrPH W S PB D ν mo C P t Γ.Kc FR nT nF nB M) (hlP : Λ.lP = 7)
    (hlt : Λ.lt = 8) (hlK : Λ.lK = 9) (hks : ∀ g < Λ.G, ν (P + (Λ.kOff + g)) = Γ.ks g)
    (kS : P + Λ.kOff + Λ.G ≤ S) (Kc0 : 0 < Γ.Kc) (ksle : ∀ g < Λ.G, Γ.ks g ≤ Γ.Kc)
    {env : List ℕ} {v a : ℕ} (hl : env.length = 7) (hC : env.getD 5 0 = C)
    (vv : env.getD 3 0 = v) (va : env.getD 4 0 = a) (hvX : v ≤ X) (haX : a ≤ X)
    (KH : Sr2lnkrfdKH L nc om 1 W Γ FV FA Λ wm P t X M)
    (hM : t * Λ.G * Γ.Kc * 2 + Γ.Kc + Λ.G + 4 ≤ M)
    (hWR : ((sr2lnkrexrB (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G 2 FRf.wl.length wm +
      t * Λ.G * Γ.Kc * 2 + t * Λ.G * Γ.Kc + t * Λ.G + t + (FRf.bs Λ t Γ.Kc Γ.ks).prod +
        2 ^ wm : ℕ) : ℤ) ≤ W)
    (hfin : ((sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) 1) t
      (Γ.rpreN t v a) (sr2lnkrfdGd Γ 1 t v a) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν
      (sr2lnkrfdRowE mo FRf FV FA Λ (sr2lnkrfdUL L nc 1) (sr2lnkrfdDN L nc)
        (sr2lnkrfW12Tab L nc om) (sr2lnkrfW12Meta L nc)) env
      (sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) 1) t (Γ.rpreN t v a)
        (sr2lnkrfdGd Γ 1 t v a))
      (sr2lnkrfdKT (sr2lnkrfdUL L nc 1) (sr2lnkrfdDN L nc) (sr2lnkrfW12Tab L nc om)
        (sr2lnkrfW12Meta L nc) (t * Λ.G * Γ.Kc) X (FV.bs Λ t Γ.Kc Γ.ks).prod
        (FA.bs Λ t Γ.Kc Γ.ks).prod FV.wl.length FA.wl.length wm
        (sr2lnkrfWrRpT (t * Λ.G * Γ.Kc) FRf.wl.length FV.wl.length FA.wl.length wm X
          (FV.bs Λ t Γ.Kc Γ.ks).prod (FA.bs Λ t Γ.Kc Γ.ks).prod) + 600) := by
  have H := sr2lnkrfWr_HP HP hlP hlt hlK hks kS Kc0 ksle hl
  have e14 : (env ++ [P, t, Γ.Kc, FR, nT, nF, nB]).length = 14 := by simp [hl]
  have vv' : 3 < 14 ∧
      (env ++ [P, t, Γ.Kc, FR, nT, nF, nB]).getD 3 0 = v := ⟨by omega, by
    rw [sr2lnkrexm_getD_left _ (by omega), vv]⟩
  have va' : 4 < 14 ∧
      (env ++ [P, t, Γ.Kc, FR, nT, nF, nB]).getD 4 0 = a := ⟨by omega, by
    rw [sr2lnkrexm_getD_left _ (by omega), va]⟩
  have hrp := sr2lnkrfWr_rp (Γ := Γ) HR HV HA H (ℓ := 14) (lv := 3) (la := 4) (X := X) (M := M)
    e14 vv' va' hvX haX KH.hMW hM KH.hWV KH.hWA hWR
  have hk := sr2lnkrfd_kind (hcap := hcap) (om := om) (η := η) (N := N) (es := es) (κ := 1)
    (by norm_num) hΓ HV HA H (ℓ := 14) (lv := 3) (la := 4) e14 vv' va' hvX haX KH.hMW KH.hMb KH.hUL KH.hDN KH.hWt KH.hMe
    KH.hWV KH.hWA hrp KH.hULpos hfin KH.hmW KH.hn KH.htW KH.hGW KH.hKW
  exact (sr2lnkrfWr_pre HP hl hC hk).mono (by unfold sr2lnkrfdKT; omega)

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
# `sr2lnkra_fr_done`: the menu index word `ie` (`ModSr2LayNestedKindRamFrDoneIe`)

Prefix `sr2lnkrfdIe`. The nested menu `sr2lnkMenu L n` is `(piFinset …).toList.map …`, whose order is
not given by a formula, so the header word `ie` is read from a **constant table** (`tab` of the
expression language) at the code `Σ_j ks_j · (2^kb)^j` of the copy counts (`ks_j ≤ B < 2^kb`),
which the expression reads from the param block at `P + M + 32 + j`.
* `sr2lnkrfdIe_get`: `menu[tab[code ks]]? = some (sr2itFactors ty ks, M)` (pure).
* `Sr2lnkrexG.sr2lnkrfdIe_g`: the expression `sr2lnkrfdIeE` has that value.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The code of a digit vector at base `b`. -/
def sr2lnkrfdIeCode (b nb : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ range nb, f j * b ^ j

theorem sr2lnkrfdIe_lt (b : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ j < n, f j < b) →
    sr2lnkrfdIeCode b n f < b ^ n := by
  intro n
  induction n with
  | zero => intro f _; simp [sr2lnkrfdIeCode]
  | succ n ih =>
    intro f hf
    unfold sr2lnkrfdIeCode at *
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih f (fun j hj => hf j (by omega))
    have h2 := hf n (by omega)
    have h3 : f n * b ^ n ≤ (b - 1) * b ^ n := Nat.mul_le_mul_right _ (by omega)
    have h4 : (b - 1) * b ^ n + b ^ n = b ^ n * b := by
      obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    omega

theorem sr2lnkrfdIe_dig (b : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ j < n, f j < b) → ∀ i < n,
    sr2lnkrfdIeCode b n f / b ^ i % b = f i := by
  intro n
  induction n with
  | zero => intro f _ i hi; omega
  | succ n ih =>
    intro f hf i hi
    have hb : 0 < b := by have := hf 0 (by omega); omega
    unfold sr2lnkrfdIeCode at *
    rw [Finset.sum_range_succ']
    have e : (∑ j ∈ range n, f (j + 1) * b ^ (j + 1)) + f 0 * b ^ 0 =
        f 0 + b * ∑ j ∈ range n, f (j + 1) * b ^ j := by
      rw [Finset.mul_sum]
      simp only [pow_zero, mul_one, pow_succ]
      rw [add_comm]; congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    cases i with
    | zero =>
      simp only [pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0 (by omega))]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have h1 : (f 0 + b * ∑ j ∈ range n, f (j + 1) * b ^ j) / b =
          ∑ j ∈ range n, f (j + 1) * b ^ j := by
        rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hf 0 (by omega)), zero_add]
      rw [h1]
      exact ih (fun j => f (j + 1)) (fun j hj => hf _ (by omega)) i (by omega)

open Classical in
/-- **The menu index table**: entry `c` is the index of the entry of the digit vector `c`. -/
noncomputable def sr2lnkrfdIeTab (L : Sr2LaySpec) (n kb : ℕ) : List ℕ :=
  (List.range ((2 ^ kb) ^ L.nb)).map fun c =>
    (sr2lnkMenu L n).idxOf (sr2itFactors (sr2lnkTy L n)
      (fun j : Fin L.nb => c / (2 ^ kb) ^ (j : ℕ) % 2 ^ kb), sr2lnkM L)

/-- **The table gives the menu index.** -/
theorem sr2lnkrfdIe_get (L : Sr2LaySpec) (n : ℕ) {kb : ℕ} (ks : Fin L.nb → ℕ) (f : ℕ → ℕ)
    (hf : ∀ j (h : j < L.nb), f j = ks ⟨j, h⟩) (hk : ∀ j, ks j < 2 ^ kb)
    (hmem : (sr2itFactors (sr2lnkTy L n) ks, sr2lnkM L) ∈ sr2lnkMenu L n) :
    (sr2lnkMenu L n)[(sr2lnkrfdIeTab L n kb).getD (sr2lnkrfdIeCode (2 ^ kb) L.nb f) 0]? =
      some (sr2itFactors (sr2lnkTy L n) ks, sr2lnkM L) := by
  classical
  have hfk : ∀ j < L.nb, f j < 2 ^ kb := fun j hj => by rw [hf j hj]; exact hk _
  have hlt := sr2lnkrfdIe_lt (2 ^ kb) L.nb f hfk
  have hget : (sr2lnkrfdIeTab L n kb).getD (sr2lnkrfdIeCode (2 ^ kb) L.nb f) 0 =
      (sr2lnkMenu L n).idxOf (sr2itFactors (sr2lnkTy L n)
        (fun j : Fin L.nb => sr2lnkrfdIeCode (2 ^ kb) L.nb f / (2 ^ kb) ^ (j : ℕ) % 2 ^ kb),
          sr2lnkM L) := by
    unfold sr2lnkrfdIeTab
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
    simp
  have hks : (fun j : Fin L.nb => sr2lnkrfdIeCode (2 ^ kb) L.nb f / (2 ^ kb) ^ (j : ℕ) % 2 ^ kb)
      = ks := by
    funext j
    rw [sr2lnkrfdIe_dig (2 ^ kb) L.nb f hfk j j.isLt, hf j j.isLt]
  rw [hget, hks, List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hmem),
    List.getElem_idxOf]

/-- **The `ie` expression**: the table at the code of the copy counts `ν (P + M + 32 + j)`,
`P` at level `lP`, loop index at level `lv = env.length`. -/
def sr2lnkrfdIeE (lP lv nb M kb : ℕ) (tbl : List ℕ) : Sr2lnkrexE :=
  .tab tbl (.red .sum (.c nb) (.c 0)
    (.mul (.ld (.add (.add (.v lP) (.c (M + 32))) (.v lv))) (.pow2 (.mul (.c kb) (.v lv)))))

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The `ie` word.** -/
theorem sr2lnkrfdIe_g {env : List ℕ} {lP lv nb M kb P : ℕ} {tbl : List ℕ} {f : ℕ → ℕ}
    (hlv : env.length = lv) (hlP : lP < lv) (hP : env.getD lP 0 = P)
    (hS : P + (M + 32) + nb ≤ S)
    (hout : ∀ j < nb, P + (M + 32) + j < PB ∨ PB + D ≤ P + (M + 32) + j)
    (hν : ∀ j < nb, ν (P + (M + 32) + j) = (f j : ℤ)) (hSW : (S : ℤ) ≤ W)
    (hcode : ((sr2lnkrfdIeCode (2 ^ kb) nb f : ℕ) : ℤ) ≤ W)
    (hpw : ((2 ^ (kb * nb) + kb * nb + 1 : ℕ) : ℤ) ≤ W) (hnb : (nb : ℤ) + 1 ≤ W)
    (hM : ((M + 32 : ℕ) : ℤ) ≤ W)
    (hT : ∀ y ∈ tbl, (y : ℤ) ≤ W) (hlen : (tbl.length : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfdIeE lP lv nb M kb tbl) env
      (tbl.getD (sr2lnkrfdIeCode (2 ^ kb) nb f) 0)
      (15 * (tbl.length + 1) + 50 + nb * (350 + 30 * (kb * nb))) := by
  have hSn : ∀ x : ℕ, x ≤ S → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hSW
  have hterm : ∀ j < nb, f j * 2 ^ (kb * j) ≤ sr2lnkrfdIeCode (2 ^ kb) nb f := by
    intro j hj
    unfold sr2lnkrfdIeCode
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => f j * (2 ^ kb) ^ j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj))
    rw [pow_mul]
  have hcW : ∀ j < nb, ((f j * 2 ^ (kb * j) : ℕ) : ℤ) ≤ W := fun j hj =>
    le_trans (by exact_mod_cast hterm j hj) hcode
  have hbody : ∀ j < nb, Sr2lnkrexG W S PB D ν
      (.mul (.ld (.add (.add (.v lP) (.c (M + 32))) (.v lv)))
        (.pow2 (.mul (.c kb) (.v lv)))) (env ++ [j]) (f j * 2 ^ (kb * j))
      (300 + 30 * (kb * nb)) := by
    intro j hj
    have hl : (env ++ [j]).length = lv + 1 := by simp [hlv]
    have e1 : (env ++ [j]).getD lP 0 = P := by rw [sr2lnkrexm_getD_left _ (by omega), hP]
    have e3 : (env ++ [j]).getD lv 0 = j := by rw [← hlv]; simp
    have g1 := v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [j]) (k := lP)
      (by omega) (by rw [e1]; exact hSn _ (by omega))
    have g2 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [j]) (n := M + 32)
      hM
    have g3 := v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [j]) (k := lv)
      (by omega) (by rw [e3]; exact hSn _ (by omega))
    rw [e1] at g1
    rw [e3] at g3
    have g12 := add g1 g2 (hSn _ (by omega))
    have g123 := add g12 g3 (hSn _ (by omega))
    have hfj : f j ≤ f j * 2 ^ (kb * j) := Nat.le_mul_of_pos_right _ (by positivity)
    have g4 := ldv g123 (by omega) (hout j hj) (hν j hj)
      (le_trans (by exact_mod_cast hfj) (hcW j hj))
    have hkj : kb * j ≤ kb * nb := Nat.mul_le_mul_left _ (by omega)
    have h2le : 2 ^ (kb * j) ≤ 2 ^ (kb * nb) := Nat.pow_le_pow_right (by norm_num) hkj
    have hp1 : 0 < 2 ^ (kb * nb) := by positivity
    have hp2 : 0 < 2 ^ (kb * j) := by positivity
    have hkn : kb ≤ kb * nb := Nat.le_mul_of_pos_right kb (show 0 < nb by omega)
    have h5 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [j]) (n := kb)
      (le_trans (by exact_mod_cast (show kb ≤ 2 ^ (kb * nb) + kb * nb + 1 by
        omega)) hpw)
    have g6 := v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [j]) (k := lv)
      (by omega) (by rw [e3]; exact hSn _ (by omega))
    rw [e3] at g6
    have g7 := mul h5 g6 (le_trans (by exact_mod_cast (show kb * j ≤ 2 ^ (kb * nb) + kb * nb + 1
      by omega)) hpw)
    have g8 := pow2 g7 (le_trans (by exact_mod_cast (show 2 ^ (kb * j) + kb * j + 1 ≤
      2 ^ (kb * nb) + kb * nb + 1 by omega)) hpw)
    exact (mul g4 g8 (hcW j hj)).mono (by omega)
  have hn := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := nb)
    (by omega)
  have hs := sum (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (b := .mul
    (.ld (.add (.add (.v lP) (.c (M + 32))) (.v lv))) (.pow2 (.mul (.c kb) (.v lv))))
    (fun j => f j * 2 ^ (kb * j)) hn hnb hbody (by
      have : (∑ j ∈ range nb, f j * 2 ^ (kb * j)) = sr2lnkrfdIeCode (2 ^ kb) nb f := by
        unfold sr2lnkrfdIeCode
        exact Finset.sum_congr rfl fun j _ => by rw [pow_mul]
      rw [this]; exact hcode)
  have hs' : (∑ j ∈ range nb, f j * 2 ^ (kb * j)) = sr2lnkrfdIeCode (2 ^ kb) nb f := by
    unfold sr2lnkrfdIeCode
    exact Finset.sum_congr rfl fun j _ => by rw [pow_mul]
  rw [hs'] at hs
  have ht := tab (l := tbl) hs hT hlen
  refine ht.mono ?_
  have : nb * (300 + 30 * (kb * nb) + 50) = nb * (350 + 30 * (kb * nb)) := by ring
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
# `sr2lnkra_fr_done`: the header words (`ModSr2LayNestedKindRamFrDoneHe`)

Prefix `sr2lnkrfd`. The header values `nOut`, `nBin`, `nRow`, `nMid`, `nCls` as expressions at the
environment after the staging prefix (length `14`; `P, t, Kc, FR, nT, nF, nB` at levels `7 … 13`,
the context record `C` at level 5, `numJ = C + 10`, `numR = C + 11`, `nPv = C + 12`, `nP = C + 9`).
* `sr2lnkrfdOutE`: `PO · ((numR / PV + 1) · (nPv / PA + 1))`;
* `sr2lnkrfdRowN`: `PR · Cp`; `sr2lnkrfdMidN`: `PM · (numJ / nP / PJ + 1) · Bp`;
* the products `Ap, Cp, Bp` are `sr2lnkrfdPrE` (UL tables of kind 0, 1, 2).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The width bound and word bound of a radix family (for `sr2lnkrtEdSg_pv`). -/
structure Sr2lnkrfdPvB (W : ℤ) (F : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (t Kc : ℕ) (ks : ℕ → ℕ)
    (wm : ℕ) : Prop where
  hw : ∀ y ∈ F.wl, y ≤ wm
  hW : ((sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm +
      t * Λ.G * Kc * F.nk + t * Λ.G * Kc + t * Λ.G + t + (F.bs Λ t Kc ks).prod : ℕ) : ℤ) ≤ W

/-- The time of a radix product. -/
def sr2lnkrfdPvT (F : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (t Kc wm : ℕ) : ℕ :=
  sr2lnkrtEdSgPVT (t * Λ.G * Kc * F.nk) F.wl.length wm

/-- **`nOut`**. -/
def sr2lnkrfdOutE (FO FV FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) : Sr2lnkrexE :=
  mul (sr2lnkrtEdSgPV FO Λ 14)
    (mul (add (sr2lnkrexmLdiv 14 (sr2lnkrfdRd 11) (sr2lnkrtEdSgPV FV Λ 15)) (c 1))
      (add (sr2lnkrexmLdiv 14 (sr2lnkrfdRd 12) (sr2lnkrtEdSgPV FA Λ 15)) (c 1)))

/-- **`nRow = PR · Cp`**. -/
def sr2lnkrfdRowN (FR : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (Cp : Sr2lnkrexE) : Sr2lnkrexE :=
  mul (sr2lnkrtEdSgPV FR Λ 14) Cp

/-- **`nMid = PM · (numJ / nP / PJ + 1) · Bp`**. -/
def sr2lnkrfdMidN (FM FJ : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (Bp : Sr2lnkrexE) : Sr2lnkrexE :=
  mul (mul (sr2lnkrtEdSgPV FM Λ 14)
    (add (sr2lnkrexmLdiv 14 (sr2lnkrexmLdiv 14 (sr2lnkrfdRd 10) (sr2lnkrfdRd 9))
      (sr2lnkrtEdSgPV FJ Λ 15)) (c 1))) Bp

/-- **The 12 header words** in table order `ie, t, nBin, nRow, nMid, BIN, ROW, MID, PHI, nCls, PCL,
nOut` (environment length `14`). -/
def sr2lnkrfdHeList (eIe : Sr2lnkrexE) (FO FV FA FR FM FJ : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (Ap Cp Bp : Sr2lnkrexE) : List Sr2lnkrexE :=
  [eIe, v 8, mul (sr2lnkrfdOutE FO FV FA Λ) Ap, sr2lnkrfdRowN FR Λ Cp,
    sr2lnkrfdMidN FM FJ Λ Bp, sr2lnkrfdWBin, sr2lnkrfdWRow, sr2lnkrfdWMid, sr2lnkrfdWPhi,
    sr2lnkrfdWCls (sr2lnkrtEdSgPV FA Λ 14), sr2lnkrfdWPcl, sr2lnkrfdOutE FO FV FA Λ]

/-- **The header expression**: called with `[0, 0, 0, 0, i, C, PB]`. -/
def sr2lnkrfdHeE (mo : ℕ) (eIe : Sr2lnkrexE) (FO FV FA FR FM FJ : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (Ap Cp Bp : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lnkrtEdSgPre mo (sr2lnkrfdSl 4 0 (sr2lnkrfdHeList eIe FO FV FA FR FM FJ Λ Ap Cp Bp))


namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- A radix product with the bundled bounds. -/
theorem sr2lnkrfd_pvb {F : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {env : List ℕ} {P t Kc : ℕ}
    {ks : ℕ → ℕ} (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {ℓ wm : ℕ}
    (hℓ : env.length = ℓ) (B : Sr2lnkrfdPvB W F Λ t Kc ks wm) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgPV F Λ ℓ) env (F.bs Λ t Kc ks).prod
      (sr2lnkrfdPvT F Λ t Kc wm) :=
  sr2lnkrtEdSg_pv H hℓ B.hw B.hW

theorem sr2lnkrfd_pv_pos (F : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (t Kc : ℕ) (ks : ℕ → ℕ) :
    1 ≤ (F.bs Λ t Kc ks).prod :=
  List.prod_pos (fun x hx => sr2lnkrexe_bs_one (F := F) (Λ := Λ) t Kc ks x hx)

set_option maxHeartbeats 4000000 in
/-- **`nOut`.** -/
theorem sr2lnkrfd_out {FO FV FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {env : List ℕ} {P t Kc : ℕ}
    {ks : ℕ → ℕ} (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {C numJ numR nPv OUT wm : ℕ}
    (R : Sr2lnkrfdRc W S PB D ν C numJ numR nPv OUT) (hℓ : env.length = 14)
    (hC : env.getD 5 0 = C) (BO : Sr2lnkrfdPvB W FO Λ t Kc ks wm)
    (BV : Sr2lnkrfdPvB W FV Λ t Kc ks wm) (BA : Sr2lnkrfdPvB W FA Λ t Kc ks wm)
    (hLd1 : ((16 * (numR + (FV.bs Λ t Kc ks).prod + 2) : ℕ) : ℤ) ≤ W)
    (hLd2 : ((16 * (nPv + (FA.bs Λ t Kc ks).prod + 2) : ℕ) : ℤ) ≤ W)
    (hWo : (((FO.bs Λ t Kc ks).prod * ((numR / (FV.bs Λ t Kc ks).prod + 1) *
      (nPv / (FA.bs Λ t Kc ks).prod + 1)) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfdOutE FO FV FA Λ) env
      ((FO.bs Λ t Kc ks).prod * ((numR / (FV.bs Λ t Kc ks).prod + 1) *
        (nPv / (FA.bs Λ t Kc ks).prod + 1)))
      (sr2lnkrfdPvT FO Λ t Kc wm + sr2lnkrfdPvT FV Λ t Kc wm + sr2lnkrfdPvT FA Λ t Kc wm +
        sr2lnkrexmLdT numR (FV.bs Λ t Kc ks).prod + sr2lnkrexmLdT nPv (FA.bs Λ t Kc ks).prod +
        600) := by
  have pV := sr2lnkrfd_pv_pos FV Λ t Kc ks
  have pA := sr2lnkrfd_pv_pos FA Λ t Kc ks
  have pO := sr2lnkrfd_pv_pos FO Λ t Kc ks
  have hl5 : 5 < env.length := by omega
  have gR := sr2lnkrfd_rdc R hl5 hC (k := 11) (by norm_num) (by norm_num) R.c11 R.bR
  have gP := sr2lnkrfd_rdc R hl5 hC (k := 12) (by norm_num) (by norm_num) R.c12 R.bP
  have gPV := fun x : ℕ => sr2lnkrfd_pvb (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (H.app [x]) (ℓ := 15) (by simp [hℓ]) BV
  have gPA := fun x : ℕ => sr2lnkrfd_pvb (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (H.app [x]) (ℓ := 15) (by simp [hℓ]) BA
  have gPO := sr2lnkrfd_pvb H hℓ BO
  have d1 := ldiv hℓ gR (gPV numR) pV hLd1
  have d2 := ldiv hℓ gP (gPA nPv) pA hLd2
  generalize (FO.bs Λ t Kc ks).prod = PO at *
  generalize (FV.bs Λ t Kc ks).prod = PV at *
  generalize (FA.bs Λ t Kc ks).prod = PA at *
  have hq1 : numR / PV + 1 ≤ (numR / PV + 1) * (nPv / PA + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hq2 : nPv / PA + 1 ≤ (numR / PV + 1) * (nPv / PA + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hQ : (numR / PV + 1) * (nPv / PA + 1) ≤ PO * ((numR / PV + 1) * (nPv / PA + 1)) :=
    Nat.le_mul_of_pos_left _ pO
  have hWn : ∀ y : ℕ, y ≤ PO * ((numR / PV + 1) * (nPv / PA + 1)) → (y : ℤ) ≤ W :=
    fun y hy => le_trans (by exact_mod_cast hy) hWo
  have c1 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := 1)
    (hWn 1 (by nlinarith [Nat.one_le_iff_ne_zero.mpr (Nat.succ_ne_zero (numR / PV)),
      Nat.zero_le (nPv / PA)]))
  have a1 := add d1 c1 (hWn _ (by omega))
  have a2 := add d2 c1 (hWn _ (by omega))
  have m1 := mul a1 a2 (hWn _ hQ)
  have m2 := mul gPO m1 hWo
  exact m2.mono (by omega)

set_option maxHeartbeats 4000000 in
/-- **The slot quotient** `numJ / nP / PJ + 1`. -/
theorem sr2lnkrfd_nmq {FJ : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {env : List ℕ} {P t Kc : ℕ}
    {ks : ℕ → ℕ} (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {C numJ numR nPv OUT nP wm : ℕ}
    (R : Sr2lnkrfdRc W S PB D ν C numJ numR nPv OUT) (hℓ : env.length = 14)
    (hC : env.getD 5 0 = C) (BJ : Sr2lnkrfdPvB W FJ Λ t Kc ks wm)
    (hC9 : ν (C + 9) = nP) (hC9S : C + 9 < S) (hC9o : C + 9 < PB ∨ PB + D ≤ C + 9)
    (hnP : 1 ≤ nP) (hWP : (nP : ℤ) ≤ W)
    (hLd1 : ((16 * (numJ + nP + 2) : ℕ) : ℤ) ≤ W)
    (hLd2 : ((16 * (numJ / nP + (FJ.bs Λ t Kc ks).prod + 2) : ℕ) : ℤ) ≤ W)
    (hWq : ((numJ / nP / (FJ.bs Λ t Kc ks).prod + 1 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν
      (Sr2lnkrexE.add (sr2lnkrexmLdiv 14 (sr2lnkrexmLdiv 14 (sr2lnkrfdRd 10) (sr2lnkrfdRd 9))
        (sr2lnkrtEdSgPV FJ Λ 15)) (Sr2lnkrexE.c 1)) env
      (numJ / nP / (FJ.bs Λ t Kc ks).prod + 1)
      (sr2lnkrfdPvT FJ Λ t Kc wm + sr2lnkrexmLdT numJ nP +
        sr2lnkrexmLdT (numJ / nP) (FJ.bs Λ t Kc ks).prod + 500) := by
  have pJ := sr2lnkrfd_pv_pos FJ Λ t Kc ks
  have hl5 : 5 < env.length := by omega
  have gJ := sr2lnkrfd_rdc R hl5 hC (k := 10) le_rfl (by norm_num) R.c10 R.bJ
  have gN := fun x : ℕ => sr2lnkrfd_rd (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ [x]) (by simp; omega) (by rw [sr2lnkrexm_getD_left _ hl5, hC]) hC9S hC9o hC9
    hWP R.SW
  have gPJ := fun x : ℕ => sr2lnkrfd_pvb (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (H.app [x]) (ℓ := 15) (by simp [hℓ]) BJ
  have d1 := ldiv hℓ gJ (gN numJ) hnP hLd1
  have d2 := ldiv hℓ d1 (gPJ (numJ / nP)) pJ hLd2
  have c1 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := 1)
    (le_trans (by exact_mod_cast (Nat.le_add_left 1 _ : 1 ≤ numJ / nP / (FJ.bs Λ t Kc ks).prod + 1)) hWq)
  exact (add d2 c1 hWq).mono (by omega)

end Sr2lnkrexG

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The header word `i`** from the 12 word judgements (uniform time `T`). -/
theorem sr2lnkrfd_hdr {mo C P t Kc FR nT nF nB M : ℕ}
    (HP : Sr2lnkrfWrPH W S PB D ν mo C P t Kc FR nT nF nB M) {env : List ℕ}
    (hl : env.length = 7) (hC : env.getD 5 0 = C) {es : List Sr2lnkrexE} (hlen : es.length = 12)
    {i : ℕ} (hi : i < 12) (vi : env.getD 4 0 = i) (hW : (12 : ℤ) ≤ W) {hv : ℕ → ℕ} {T : ℕ}
    (h : ∀ i < 12, Sr2lnkrexG W S PB D ν (es.getD i (Sr2lnkrexE.c 0))
      (env ++ [P, t, Kc, FR, nT, nF, nB]) (hv i) T) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgPre mo (sr2lnkrfdSl 4 0 es)) env (hv i)
      (40 * 12 + T + 600) := by
  have hl' : 4 < (env ++ [P, t, Kc, FR, nT, nF, nB]).length := by simp [hl]
  have g := sr2lnkrfdSl_g (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hl' es 0 i
    (by omega) (by rw [sr2lnkrexm_getD_left _ (by omega), vi]; simp)
    (by rw [hlen]; simpa using hW) (h i hi)
  rw [hlen] at g
  exact (sr2lnkrfWr_pre HP hl hC g).mono (by omega)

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
# `sr2lnkra_fr_done`: the radix families of the outer bin, row prefix, middle and slot
(`ModSr2LayNestedKindRamFrDoneFm`)

Prefix `sr2lnkrfd`. Program constants `sr2lnkrfdFO` (`wO`, `nk = 2`), `sr2lnkrfdFR` (`wR`, `nk = 2`),
`sr2lnkrfdFM` (`wM`, `nk = 4`), `sr2lnkrfdFJ` (`wJ`, `nk = 1`) of `(L, nc)` only, their family
bundles `Sr2lnkrfWrFH` against the geometry of every instance, and the width bound
`sr2lnkrfdWm` (the Ed bound `sr2lnkreWm` plus the slot widths).
-/

namespace APSPResearch.Modular.SharedRows

section Fm

variable (L : Sr2LaySpec) (nc : ℕ)

/-- Widths `fT + fS, us` of the outer bin. -/
def sr2lnkrfdFO : Sr2lnkrexrF where
  nk := 2
  wl := (List.range (2 * L.nb)).map fun i =>
    if i % 2 = 0 then sr2lnksFT L nc (i / 2) + sr2lnksFS L nc (i / 2) else sr2lnksUS L nc (i / 2)

/-- Widths `oT, oS` of the row prefix (dense groups). -/
def sr2lnkrfdFR : Sr2lnkrexrF where
  nk := 2
  wl := (List.range (2 * L.nb)).map fun i =>
    if sr2lnklmDense (sr2lnkTy L (sr2lnkpN L nc)) (i / 2) = true then
      (if i % 2 = 0 then sr2lnksOT L nc (i / 2) else sr2lnksOS L nc (i / 2)) else 0

/-- Widths `sl, tg, ch, oS` of the middle prefix. -/
def sr2lnkrfdFM : Sr2lnkrexrF where
  nk := 4
  wl := (List.range (4 * L.nb)).map fun i =>
    if i % 4 = 0 then sr2lnksSL L nc (i / 4) else if i % 4 = 1 then sr2lnksTG L nc (i / 4) else
      if sr2lnklmDense (sr2lnkTy L (sr2lnkpN L nc)) (i / 4) = true then
        (if i % 4 = 2 then sr2lnksCH L nc (i / 4) else sr2lnksOS L nc (i / 4)) else 0

/-- Width `sl` of the slot word. -/
def sr2lnkrfdFJ : Sr2lnkrexrF where
  nk := 1
  wl := (List.range L.nb).map fun i => sr2lnksSL L nc i

/-- A bound of every width of the Fr families. -/
def sr2lnkrfdWm : ℕ := sr2lnkreWm L nc + ∑ g ∈ Finset.range L.nb, sr2lnksSL L nc g

theorem sr2lnkrfd_getD_map' {n i : ℕ} (hi : i < n) (f : ℕ → ℕ) :
    ((List.range n).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem sr2lnkrfd_mem_map {n : ℕ} {f : ℕ → ℕ} {y : ℕ} (h : y ∈ (List.range n).map f) :
    ∃ i < n, f i = y := by
  obtain ⟨i, hi, e⟩ := List.mem_map.1 h
  exact ⟨i, List.mem_range.1 hi, e⟩

theorem sr2lnkrfd_SL_le {g : ℕ} (hg : g < L.nb) : sr2lnksSL L nc g ≤ sr2lnkrfdWm L nc := by
  have h := Finset.single_le_sum (f := fun g => sr2lnksSL L nc g) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 hg)
  unfold sr2lnkrfdWm; omega

theorem sr2lnkrfd_w_le {g : ℕ} (hg : g < L.nb) {x : ℕ}
    (hx : x = sr2lnksFT L nc g ∨ x = sr2lnksFS L nc g ∨ x = sr2lnksOT L nc g ∨
      x = sr2lnksOS L nc g ∨ x = sr2lnksTG L nc g ∨ x = sr2lnksCH L nc g ∨ x = sr2lnksUS L nc g) :
    x ≤ sr2lnkrfdWm L nc := by
  have := sr2lnkre_w_le L nc hg hx
  unfold sr2lnkrfdWm; omega

theorem sr2lnkrfdFO_le {y : ℕ} (h : y ∈ (sr2lnkrfdFO L nc).wl) : y ≤ sr2lnkrfdWm L nc := by
  obtain ⟨i, hi, rfl⟩ := sr2lnkrfd_mem_map h
  have hg : i / 2 < L.nb := by omega
  split_ifs
  · have h1 := sr2lnkrfd_w_le L nc hg (x := sr2lnksFT L nc (i / 2)) (Or.inl rfl)
    have h2 := sr2lnkrfd_w_le L nc hg (x := sr2lnksFS L nc (i / 2)) (Or.inr (Or.inl rfl))
    have h3 := Finset.single_le_sum (f := fun g => sr2lnksFT L nc g + sr2lnksFS L nc g +
      sr2lnksOT L nc g + sr2lnksOS L nc g + sr2lnksTG L nc g + sr2lnksCH L nc g +
      sr2lnksUS L nc g + sr2lnkreHi L nc g + sr2lnkreYi L nc g)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hg)
    unfold sr2lnkrfdWm sr2lnkreWm; omega
  · exact sr2lnkrfd_w_le L nc hg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

theorem sr2lnkrfdFR_le {y : ℕ} (h : y ∈ (sr2lnkrfdFR L nc).wl) : y ≤ sr2lnkrfdWm L nc := by
  obtain ⟨i, hi, rfl⟩ := sr2lnkrfd_mem_map h
  have hg : i / 2 < L.nb := by omega
  split_ifs
  · exact sr2lnkrfd_w_le L nc hg (Or.inr (Or.inr (Or.inl rfl)))
  · exact sr2lnkrfd_w_le L nc hg (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Nat.zero_le _

theorem sr2lnkrfdFM_le {y : ℕ} (h : y ∈ (sr2lnkrfdFM L nc).wl) : y ≤ sr2lnkrfdWm L nc := by
  obtain ⟨i, hi, rfl⟩ := sr2lnkrfd_mem_map h
  have hg : i / 4 < L.nb := by omega
  split_ifs
  · exact sr2lnkrfd_SL_le L nc hg
  · exact sr2lnkrfd_w_le L nc hg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact sr2lnkrfd_w_le L nc hg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact sr2lnkrfd_w_le L nc hg (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Nat.zero_le _

theorem sr2lnkrfdFJ_le {y : ℕ} (h : y ∈ (sr2lnkrfdFJ L nc).wl) : y ≤ sr2lnkrfdWm L nc := by
  obtain ⟨i, hi, rfl⟩ := sr2lnkrfd_mem_map h
  exact sr2lnkrfd_SL_le L nc hi

end Fm

section Inst

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lnkrfdFO_H :
    Sr2lnkrfWrFH (sr2lnkreΓ hk hL nc om η N es) (sr2lnkrfdFO L nc) (sr2lnkreΛ L)
      (sr2lnkreΓ hk hL nc om η N es).ks 2 (sr2lnkreΓ hk hL nc om η N es).wO (sr2lnkrfdWm L nc) where
  G := sr2lnkre_G nc η N es
  nkE := rfl
  wE := by
    intro g hg q hq
    have hq' : q < 2 := hq
    unfold Sr2lnkrexrF.w sr2lnkrfdFO
    dsimp only
    rw [sr2lnkrfd_getD_map' (by have : g < L.nb := hg; omega)]
    obtain ⟨h1, h2⟩ := sr2lnkre_idx2 (g := g) hq'
    simp only [h1, h2]
    unfold Sr2lnklGeo.wO
    split_ifs <;> rfl
  ksE := fun _ _ => rfl
  mE := fun _ hy => sr2lnkrfdFO_le L nc hy

theorem sr2lnkrfdFR_H :
    Sr2lnkrfWrFH (sr2lnkreΓ hk hL nc om η N es) (sr2lnkrfdFR L nc) (sr2lnkreΛ L)
      (sr2lnkreΓ hk hL nc om η N es).ks 2 (sr2lnkreΓ hk hL nc om η N es).wR (sr2lnkrfdWm L nc) where
  G := sr2lnkre_G nc η N es
  nkE := rfl
  wE := by
    intro g hg q hq
    have hq' : q < 2 := hq
    unfold Sr2lnkrexrF.w sr2lnkrfdFR
    dsimp only
    rw [sr2lnkrfd_getD_map' (by have : g < L.nb := hg; omega)]
    obtain ⟨h1, h2⟩ := sr2lnkre_idx2 (g := g) hq'
    simp only [h1, h2]
    unfold Sr2lnklGeo.wR
    split_ifs <;> first | rfl | simp_all [sr2lnkreΓ, sr2lnksGeo, sr2lnklmGeo]
  ksE := fun _ _ => rfl
  mE := fun _ hy => sr2lnkrfdFR_le L nc hy

theorem sr2lnkre_idx4 {g q : ℕ} (hq : q < 4) : (g * 4 + q) % 4 = q ∧ (g * 4 + q) / 4 = g := by
  omega

theorem sr2lnkrfdFM_H :
    Sr2lnkrfWrFH (sr2lnkreΓ hk hL nc om η N es) (sr2lnkrfdFM L nc) (sr2lnkreΛ L)
      (sr2lnkreΓ hk hL nc om η N es).ks 4 (sr2lnkreΓ hk hL nc om η N es).wM (sr2lnkrfdWm L nc) where
  G := sr2lnkre_G nc η N es
  nkE := rfl
  wE := by
    intro g hg q hq
    have hq' : q < 4 := hq
    unfold Sr2lnkrexrF.w sr2lnkrfdFM
    dsimp only
    rw [sr2lnkrfd_getD_map' (by have : g < L.nb := hg; omega)]
    obtain ⟨h1, h2⟩ := sr2lnkre_idx4 (g := g) hq'
    simp only [h1, h2]
    unfold Sr2lnklGeo.wM
    interval_cases q <;> simp_all [sr2lnkreΓ, sr2lnksGeo, sr2lnklmGeo]
  ksE := fun _ _ => rfl
  mE := fun _ hy => sr2lnkrfdFM_le L nc hy

theorem sr2lnkrfdFJ_H :
    Sr2lnkrfWrFH (sr2lnkreΓ hk hL nc om η N es) (sr2lnkrfdFJ L nc) (sr2lnkreΛ L)
      (sr2lnkreΓ hk hL nc om η N es).ks 1 (sr2lnkreΓ hk hL nc om η N es).wJ (sr2lnkrfdWm L nc) where
  G := sr2lnkre_G nc η N es
  nkE := rfl
  wE := by
    intro g hg q hq
    have hq' : q = 0 := by have : q < 1 := hq; omega
    subst hq'
    unfold Sr2lnkrexrF.w sr2lnkrfdFJ
    dsimp only
    rw [Nat.mul_one, Nat.add_zero, sr2lnkrfd_getD_map' (by have : g < L.nb := hg; omega)]
    rfl
  ksE := fun _ _ => rfl
  mE := fun _ hy => sr2lnkrfdFJ_le L nc hy

theorem sr2lnkrfdWm_ge : sr2lnkreWm L nc ≤ sr2lnkrfdWm L nc := Nat.le_add_right _ _

theorem sr2lnkrfdFV_H :
    Sr2lnkrfWrFH (sr2lnkreΓ hk hL nc om η N es) (sr2lnkreFV L nc) (sr2lnkreΛ L)
      (sr2lnkreΓ hk hL nc om η N es).ks 2 (sr2lnkreΓ hk hL nc om η N es).wV (sr2lnkrfdWm L nc) where
  G := sr2lnkre_G nc η N es
  nkE := rfl
  wE := fun g hg q hq => sr2lnkre_FV_w hk hL nc om η N es g hg q hq
  ksE := fun _ _ => rfl
  mE := fun _ hy => le_trans (sr2lnkreFV_le nc hy) (sr2lnkrfdWm_ge nc)

theorem sr2lnkrfdFA_kH :
    Sr2lnkrefkH (sr2lnkreΓ hk hL nc om η N es) (sr2lnkreFA L nc) (sr2lnkreΛ L)
      (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrfdWm L nc) :=
  { sr2lnkre_FA_H hk hL nc om η N es with
    mA := fun _ hy => le_trans (sr2lnkreFA_le nc hy) (sr2lnkrfdWm_ge nc) }

theorem sr2lnkrfdFA_H :
    Sr2lnkrfWrFH (sr2lnkreΓ hk hL nc om η N es) (sr2lnkreFA L nc) (sr2lnkreΛ L)
      (sr2lnkreΓ hk hL nc om η N es).ks 5 (sr2lnkreΓ hk hL nc om η N es).wA (sr2lnkrfdWm L nc) :=
  (sr2lnkrfdFA_kH hk hL nc om η N es).fh

end Inst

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
# Nested kind RAM, frame writer driver: the tables and `Φ` (`ModSr2LayNestedKindRamFrWrDrB`)

Prefix `sr2lnkrfWrDr`. Generic (no family). The procedure `sr2lnkrfWrDrBBody` (args
`[numR, numJ, OUT, P, nPv, PCL, BIN, ROW, MID, PHI, PB]`) runs five two-index fills
(`sr2lnkrfWrFl_meets`): the 12-word header at `OUT` (`1 × 12`), then `PCL`, `BIN`, `ROW`
(`numR × nPv`) and `MID` (`numR × numJ`). Each fill is called with the context record `C = PHI`
and the expression block `PB`. Then it calls the `Φ` stage with `[P + mo + 32, PHI, P + np]`, and
it returns `PHI + |Φ|`.

**`sr2lnkrfWrDrB_meets`**: the expressions may read any cell below `OUT`, the context record
`[PHI, PB)` and the cells from `PB + D` on, all as at entry (`Sr2lnkrfWrDrV`). The `Φ` stage is
given abstractly (`hΦ`, for every memory that agrees with the entry from `PB + D` on).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The tables and `Φ`. Locals: `0 numR, 1 numJ, 2 OUT, 3 P, 4 nPv, 5 PCL, 6 BIN, 7 ROW,
8 MID, 9 PHI, 10 PB, 11 junk, 12 |Φ|`. -/
def sr2lnkrfWrDrBBody (pH pC pB pR pM pΦ mo np : ℕ) : Stmt :=
  .call pH [k 1, k 12, v 2, v 10, v 9] 11 ;;
  (.call pC [v 0, v 4, v 5, v 10, v 9] 11 ;;
  (.call pB [v 0, v 4, v 6, v 10, v 9] 11 ;;
  (.call pR [v 0, v 4, v 7, v 10, v 9] 11 ;;
  (.call pM [v 0, v 1, v 8, v 10, v 9] 11 ;;
  (.call pΦ [v 3 +' k (mo + 32), v 9, v 3 +' k np] 12 ;;
  .set 0 (v 9 +' v 12))))))

/-- Its time. -/
def sr2lnkrfWrDrBT (numR numJ nPv tH tC tB tR tM tΦ : ℕ) : ℕ :=
  sr2lnkrfWrFlT 1 12 tH + sr2lnkrfWrFlT numR nPv tC + sr2lnkrfWrFlT numR nPv tB +
    sr2lnkrfWrFlT numR nPv tR + sr2lnkrfWrFlT numR numJ tM + tΦ + 100

/-- The cells an expression of the driver may read: below `OUT`, the context record `[PHI, PB)`
and from `PB + D` on. -/
def Sr2lnkrfWrDrRd (OUT PHI PB D : ℕ) (μ ν : ℕ → ℤ) : Prop :=
  (∀ a < OUT, ν a = μ a) ∧ (∀ a, PHI ≤ a → a < PB → ν a = μ a) ∧ ∀ a, PB + D ≤ a → ν a = μ a

/-- The fill hypothesis of one table. -/
def Sr2lnkrfWrDrV (W : ℤ) (S OUT PHI PB D : ℕ) (μ : ℕ → ℤ) (e : Sr2lnkrexE) (n1 n2 : ℕ)
    (f : ℕ → ℕ → ℕ) (tE : ℕ) : Prop :=
  ∀ ν : ℕ → ℤ, Sr2lnkrfWrDrRd OUT PHI PB D μ ν → ∀ l₁ < n1, ∀ l₂ < n2,
    Sr2lnkrexG W S PB D ν e [0, 0, 0, l₁, l₂, PHI, PB] (f l₁ l₂) tE

/-- The table facts after the fills. -/
structure Sr2lnkrfWrDrTabs (μ : ℕ → ℤ) (numR numJ nPv OUT PCL BIN ROW MID : ℕ)
    (fH fC fB fR fM : ℕ → ℕ → ℕ) : Prop where
  hd : ∀ i < 12, μ (OUT + i) = (fH 0 i : ℤ)
  cls : ∀ l₁ < numR, ∀ l₂ < nPv, μ (PCL + (l₁ * nPv + l₂)) = (fC l₁ l₂ : ℤ)
  bin : ∀ l₁ < numR, ∀ l₂ < nPv, μ (BIN + (l₁ * nPv + l₂)) = (fB l₁ l₂ : ℤ)
  row : ∀ l₁ < numR, ∀ l₂ < nPv, μ (ROW + (l₁ * nPv + l₂)) = (fR l₁ l₂ : ℤ)
  mid : ∀ l₁ < numR, ∀ l₂ < numJ, μ (MID + (l₁ * numJ + l₂)) = (fM l₁ l₂ : ℤ)

theorem sr2lnkrfWrDr_rd_trans {OUT PHI PB D : ℕ} {μ μ1 ν : ℕ → ℤ}
    (h1 : Sr2lnkrfWrDrRd OUT PHI PB D μ μ1) (h2 : Sr2lnkrfWrDrRd OUT PHI PB D μ1 ν) :
    Sr2lnkrfWrDrRd OUT PHI PB D μ ν :=
  ⟨fun a ha => (h2.1 a ha).trans (h1.1 a ha),
    fun a h h' => (h2.2.1 a h h').trans (h1.2.1 a h h'),
    fun a ha => (h2.2.2 a ha).trans (h1.2.2 a ha)⟩

/-- A fill whose table lies in `[OUT, PHI)` keeps the read cells. -/
theorem sr2lnkrfWrDr_rd_fill {OUT PHI PB D TAB n : ℕ} {μ μ' : ℕ → ℤ} (hT : OUT ≤ TAB)
    (hT' : TAB + n ≤ PHI) (hPB : PHI ≤ PB)
    (h : ∀ a, Sr2lnkrfWrFlOut PB D TAB n a → μ' a = μ a) :
    Sr2lnkrfWrDrRd OUT PHI PB D μ μ' :=
  ⟨fun a ha => h a ⟨Or.inl (by omega), Or.inl (by omega)⟩,
    fun a h1 h2 => h a ⟨Or.inl h2, Or.inr (by omega)⟩,
    fun a ha => h a ⟨Or.inr ha, Or.inr (by omega)⟩⟩

theorem sr2lnkrfWrDr_rd_refl {OUT PHI PB D : ℕ} (μ : ℕ → ℤ) : Sr2lnkrfWrDrRd OUT PHI PB D μ μ :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- A fill as used by the driver. -/
theorem sr2lnkrfWrDr_fill {lim : Limits} {P : Program} {p iE iDiv iPow iLog d D : ℕ}
    {e : Sr2lnkrexE} (hp : P[p]? = some (sr2lnkrfWrFlBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog e))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ0 μ : ℕ → ℤ} {n1 n2 TAB OUT PHI PB tE : ℕ} {f : ℕ → ℕ → ℕ}
    (hT : OUT ≤ TAB) (hT' : TAB + n1 * n2 ≤ PHI) (hPB : PHI ≤ PB) (hsp : PB + D ≤ lim.space)
    (hD : 7 + sr2lnkrexDep e ≤ D) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hμ : Sr2lnkrfWrDrRd OUT PHI PB D μ0 μ)
    (hval : Sr2lnkrfWrDrV lim.word lim.space OUT PHI PB D μ0 e n1 n2 f tE) :
    Meets lim P p d [(n1 : ℤ), (n2 : ℤ), (TAB : ℤ), (PB : ℤ), (PHI : ℤ)] μ
      (sr2lnkrfWrFlT n1 n2 tE)
      fun res μ' => res = 0 ∧
        (∀ l₁ < n1, ∀ l₂ < n2, μ' (TAB + (l₁ * n2 + l₂)) = (f l₁ l₂ : ℤ)) ∧
        ∀ a, Sr2lnkrfWrFlOut PB D TAB (n1 * n2) a → μ' a = μ a :=
  sr2lnkrfWrFl_meets hp hE hdiv hpow hlog (Or.inl (by omega)) (by omega) hD hsp (by omega) hsw hd
    fun l₁ hl₁ l₂ hl₂ ν hν =>
      hval ν (sr2lnkrfWrDr_rd_trans hμ (sr2lnkrfWrDr_rd_fill hT hT' hPB hν)) l₁ hl₁ l₂ hl₂

/-- An index of a two-index table. -/
theorem sr2lnkrfWrDr_idx {l₁ n1 l₂ n2 : ℕ} (h1 : l₁ < n1) (h2 : l₂ < n2) :
    l₁ * n2 + l₂ < n1 * n2 := by
  have : (l₁ + 1) * n2 ≤ n1 * n2 := Nat.mul_le_mul_right _ h1
  nlinarith

set_option maxHeartbeats 8000000 in
/-- **The tables and `Φ`.** -/
theorem sr2lnkrfWrDrB_meets {lim : Limits} {P : Program} {p pH pC pB pR pM pΦ iH iC iB iR iM
      iDiv iPow iLog mo np d D : ℕ} {eH eC eB eR eM : Sr2lnkrexE}
    (hp : P[p]? = some (sr2lnkrfWrDrBBody pH pC pB pR pM pΦ mo np))
    (qH : P[pH]? = some (sr2lnkrfWrFlBody iH)) (qC : P[pC]? = some (sr2lnkrfWrFlBody iC))
    (qB : P[pB]? = some (sr2lnkrfWrFlBody iB)) (qR : P[pR]? = some (sr2lnkrfWrFlBody iR))
    (qM : P[pM]? = some (sr2lnkrfWrFlBody iM))
    (eqH : P[iH]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog eH))
    (eqC : P[iC]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog eC))
    (eqB : P[iB]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog eB))
    (eqR : P[iR]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog eR))
    (eqM : P[iM]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog eM))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {numR numJ OUT PB0 nPv PCL BIN ROW MID PHI PB : ℕ}
    {fH fC fB fR fM : ℕ → ℕ → ℕ} {tH tC tB tR tM tΦ lΦ : ℕ} {Φ : List ℤ}
    (hPCL : PCL = OUT + 12) (hBIN : BIN = PCL + numR * nPv) (hROW : ROW = BIN + numR * nPv)
    (hMID : MID = ROW + numR * nPv) (hPHI : PHI = MID + numR * numJ) (hPB : PHI ≤ PB)
    (hDP : PB + D ≤ PB0) (hsp : PB0 + mo + 32 + np ≤ lim.space) (hEND : PHI + lΦ ≤ lim.space)
    (dH : 7 + sr2lnkrexDep eH ≤ D) (dC : 7 + sr2lnkrexDep eC ≤ D)
    (dB : 7 + sr2lnkrexDep eB ≤ D) (dR : 7 + sr2lnkrexDep eR ≤ D)
    (dM : 7 + sr2lnkrexDep eM ≤ D)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (vH : Sr2lnkrfWrDrV lim.word lim.space OUT PHI PB D μ eH 1 12 fH tH)
    (vC : Sr2lnkrfWrDrV lim.word lim.space OUT PHI PB D μ eC numR nPv fC tC)
    (vB : Sr2lnkrfWrDrV lim.word lim.space OUT PHI PB D μ eB numR nPv fB tB)
    (vR : Sr2lnkrfWrDrV lim.word lim.space OUT PHI PB D μ eR numR nPv fR tR)
    (vM : Sr2lnkrfWrDrV lim.word lim.space OUT PHI PB D μ eM numR numJ fM tM)
    (hΦ : ∀ ν : ℕ → ℤ, (∀ a, PB + D ≤ a → ν a = μ a) →
      Meets lim P pΦ (d + 1) [((PB0 + mo + 32 : ℕ) : ℤ), (PHI : ℤ), ((PB0 + np : ℕ) : ℤ)] ν tΦ
        fun r ν' => r = (lΦ : ℤ) ∧ Seg ν' PHI Φ ∧ ∀ x < PHI, ν' x = ν x) :
    Meets lim P p d [(numR : ℤ), (numJ : ℤ), (OUT : ℤ), (PB0 : ℤ), (nPv : ℤ), (PCL : ℤ),
        (BIN : ℤ), (ROW : ℤ), (MID : ℤ), (PHI : ℤ), (PB : ℤ)] μ
      (sr2lnkrfWrDrBT numR numJ nPv tH tC tB tR tM tΦ)
      fun res μ' => res = ((PHI + lΦ : ℕ) : ℤ) ∧
        Sr2lnkrfWrDrTabs μ' numR numJ nPv OUT PCL BIN ROW MID fH fC fB fR fM ∧
        Seg μ' PHI Φ ∧ ∀ a < OUT, μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lnkrfWrDrBBody sr2lnkrfWrDrBT
  have hsp0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hPBs : PB0 + mo + 32 + np ≤ lim.space := hsp
  have z1 : ((PB0 + mo + 32 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega)
  have z2 : ((PB0 + np : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega)
  have z3 : ((PHI + lΦ : ℕ) : ℤ) = (PHI : ℤ) + (lΦ : ℤ) := by push_cast; ring
  have z4 : ((PHI + lΦ : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hEND
  -- header
  have f1 := sr2lnkrfWrDr_fill (d := d + 1) (μ := μ) qH eqH hdiv hpow hlog (TAB := OUT)
    (by omega) (by omega) hPB (by omega) dH hsw (by omega) (sr2lnkrfWrDr_rd_refl μ) vH
  light_call f1 with r1 μ1 ⟨-, t1, k1⟩
  have m1 := sr2lnkrfWrDr_rd_fill (OUT := OUT) (PHI := PHI) (D := D) le_rfl (by omega) hPB k1
  -- PCL
  have f2 := sr2lnkrfWrDr_fill (d := d + 1) (μ := μ1) qC eqC hdiv hpow hlog (TAB := PCL)
    (by omega) (by omega) hPB (by omega) dC hsw (by omega) m1 vC
  light_call f2 with r2 μ2 ⟨-, t2, k2⟩
  have m2 := sr2lnkrfWrDr_rd_trans m1
    (sr2lnkrfWrDr_rd_fill (OUT := OUT) (PHI := PHI) (D := D) (by omega) (by omega) hPB k2)
  -- BIN
  have f3 := sr2lnkrfWrDr_fill (d := d + 1) (μ := μ2) qB eqB hdiv hpow hlog (TAB := BIN)
    (by omega) (by omega) hPB (by omega) dB hsw (by omega) m2 vB
  light_call f3 with r3 μ3 ⟨-, t3, k3⟩
  have m3 := sr2lnkrfWrDr_rd_trans m2
    (sr2lnkrfWrDr_rd_fill (OUT := OUT) (PHI := PHI) (D := D) (by omega) (by omega) hPB k3)
  -- ROW
  have f4 := sr2lnkrfWrDr_fill (d := d + 1) (μ := μ3) qR eqR hdiv hpow hlog (TAB := ROW)
    (by omega) (by omega) hPB (by omega) dR hsw (by omega) m3 vR
  light_call f4 with r4 μ4 ⟨-, t4, k4⟩
  have m4 := sr2lnkrfWrDr_rd_trans m3
    (sr2lnkrfWrDr_rd_fill (OUT := OUT) (PHI := PHI) (D := D) (by omega) (by omega) hPB k4)
  -- MID
  have f5 := sr2lnkrfWrDr_fill (d := d + 1) (μ := μ4) qM eqM hdiv hpow hlog (TAB := MID)
    (by omega) (by omega) hPB (by omega) dM hsw (by omega) m4 vM
  light_call f5 with r5 μ5 ⟨-, t5, k5⟩
  have m5 := sr2lnkrfWrDr_rd_trans m4
    (sr2lnkrfWrDr_rd_fill (OUT := OUT) (PHI := PHI) (D := D) (by omega) (by omega) hPB k5)
  -- Φ
  have f6 := hΦ μ5 m5.2.2
  have e1 : ((PB0 + mo + 32 : ℕ) : ℤ) = (PB0 : ℤ) + ((mo + 32 : ℕ) : ℤ) := by push_cast; ring
  have e2 : ((PB0 + np : ℕ) : ℤ) = (PB0 : ℤ) + (np : ℤ) := by push_cast; ring
  light_call f6 using e1, e2 with r6 μ6 ⟨rfl, hseg, k6⟩
  light_set (((PHI + lΦ : ℕ) : ℤ)) using z3, z4
  -- the tables survive the later fills and `Φ`
  have k21 : ∀ a < PCL, μ2 a = μ1 a := fun a ha => k2 a ⟨Or.inl (by omega), Or.inl ha⟩
  have k32 : ∀ a < BIN, μ3 a = μ2 a := fun a ha => k3 a ⟨Or.inl (by omega), Or.inl ha⟩
  have k43 : ∀ a < ROW, μ4 a = μ3 a := fun a ha => k4 a ⟨Or.inl (by omega), Or.inl ha⟩
  have k54 : ∀ a < MID, μ5 a = μ4 a := fun a ha => k5 a ⟨Or.inl (by omega), Or.inl ha⟩
  refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, hseg, fun a ha => ?_⟩
  · intro i hi
    dsimp only
    have := t1 0 (by omega) i hi
    simp only [Nat.zero_mul, Nat.zero_add] at this
    rw [k6 _ (by omega), k54 _ (by omega), k43 _ (by omega), k32 _ (by omega),
      k21 _ (by omega), this]
  · intro l₁ h₁ l₂ h₂
    dsimp only
    have := sr2lnkrfWrDr_idx h₁ h₂
    rw [k6 _ (by omega), k54 _ (by omega), k43 _ (by omega), k32 _ (by omega),
      t2 l₁ h₁ l₂ h₂]
  · intro l₁ h₁ l₂ h₂
    dsimp only
    have := sr2lnkrfWrDr_idx h₁ h₂
    rw [k6 _ (by omega), k54 _ (by omega), k43 _ (by omega), t3 l₁ h₁ l₂ h₂]
  · intro l₁ h₁ l₂ h₂
    dsimp only
    have := sr2lnkrfWrDr_idx h₁ h₂
    rw [k6 _ (by omega), k54 _ (by omega), t4 l₁ h₁ l₂ h₂]
  · intro l₁ h₁ l₂ h₂
    dsimp only
    have := sr2lnkrfWrDr_idx h₁ h₂
    rw [k6 _ (by omega), t5 l₁ h₁ l₂ h₂]
  · dsimp only
    rw [k6 _ (by omega)]; exact m5.1 a ha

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
# `sr2lnkra_fr_done`: the context facts (`ModSr2LayNestedKindRamFrDoneCx`)

Prefix `sr2lnkrfd`. The facts the Fr expressions read, for every memory `ν` that agrees with the
entry memory `μ` on the cells the driver lets an expression read (below `OUT`, the record
`[PHI, PB)`, and from `PB + D` on):
* `Sr2lnkrfdMF μ C P FR POOL nP numJ numR nPv OUT par`: the context record cells `C + 6 … C + 13`
  and the param block at `P`;
* `Sr2lnkrfdMF.rd`: transfer to `ν`;
* `sr2lnkrfd_PH`: the staging prefix bundle `Sr2lnkrfWrPH` from the param block.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The memory facts at the entry of the driver. -/
structure Sr2lnkrfdMF (μ : ℕ → ℤ) (C P FR POOL nP numJ numR nPv OUT : ℕ) (par : List ℤ) : Prop where
  c6 : μ (C + 6) = P
  c7 : μ (C + 7) = FR
  c8 : μ (C + 8) = POOL
  c9 : μ (C + 9) = nP
  c10 : μ (C + 10) = numJ
  c11 : μ (C + 11) = numR
  c12 : μ (C + 12) = nPv
  c13 : μ (C + 13) = OUT
  seg : Seg μ P par

/-- **Transfer** to a memory that agrees on the driver's read cells. -/
theorem Sr2lnkrfdMF.rd {μ ν : ℕ → ℤ} {C P FR POOL nP numJ numR nPv OUT : ℕ} {par : List ℤ}
    {PB D : ℕ} (h : Sr2lnkrfdMF μ C P FR POOL nP numJ numR nPv OUT par)
    (hν : Sr2lnkrfWrDrRd OUT C PB D μ ν) (hPB : C + 14 ≤ PB) (hP : PB + D ≤ P) :
    Sr2lnkrfdMF ν C P FR POOL nP numJ numR nPv OUT par := by
  have r : ∀ k, k < 14 → ν (C + k) = μ (C + k) := fun k hk =>
    hν.2.1 _ (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r 6 (by norm_num)]; exact h.c6
  · rw [r 7 (by norm_num)]; exact h.c7
  · rw [r 8 (by norm_num)]; exact h.c8
  · rw [r 9 (by norm_num)]; exact h.c9
  · rw [r 10 (by norm_num)]; exact h.c10
  · rw [r 11 (by norm_num)]; exact h.c11
  · rw [r 12 (by norm_num)]; exact h.c12
  · rw [r 13 (by norm_num)]; exact h.c13
  · intro i hi
    rw [hν.2.2 _ (by omega)]; exact h.seg i hi

section PH

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
  (hX : Sr2lnkrbXOk L.nb nX ssX) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))

include hη hX hdom

/-- **The staging prefix facts** (address-free bound) from the param block. -/
theorem sr2lnkrfd_PH {W : ℤ} {S' PB D C P FR M : ℕ} {ν : ℕ → ℤ}
    (hseg : Seg ν P (sr2lnkrfPar L nc η nX ssX N es))
    (SW : (S' : ℤ) ≤ W) (MW : (M : ℤ) ≤ W) (SM : S' ≤ M)
    (C6 : ν (C + 6) = P) (C7 : ν (C + 7) = FR)
    (CS : C + 7 < S') (PS : P + (sr2lnkrmM L.nb + 14) < S')
    (Cout : ∀ k < 8, C + k < PB ∨ PB + D ≤ C + k) (Pout : PB + D ≤ P) (FRS : FR < S')
    (bd : sr2lnksT L nc η N es + (sr2lnkreΓ hk hL nc om η N es).Kc +
        (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) +
        (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es) +
        (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) ≤ M) :
    Sr2lnkrfWrPH W S' PB D ν (sr2lnkrmM L.nb) C P (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc FR
      ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es))
      ((sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es))
      ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) M where
  SW := SW
  MW := MW
  C6 := C6
  C7 := C7
  Pt := by
    have h := (sr2lnkrfPB_vals hk hL nc om hη hX hdom).t
    have hl : sr2lnkrmM L.nb + 2 < (sr2lnkrfPar L nc η nX ssX N es).length := by
      rw [sr2lnkrfPar_length]; simp only [sr2lnkrmNp, sr2lnkrmX, sr2lnkrmM]; omega
    rw [sr2lnkrf_seg_get hseg hl, h]
  PK := by
    have h := (sr2lnkrfPB_vals hk hL nc om hη hX hdom).kc
    have hl : sr2lnkrmM L.nb + 3 < (sr2lnkrfPar L nc η nX ssX N es).length := by
      rw [sr2lnkrfPar_length]; simp only [sr2lnkrmNp, sr2lnkrmX, sr2lnkrmM]; omega
    rw [sr2lnkrf_seg_get hseg hl, h]
  PT := by
    have h := (sr2lnkrfPB_vals hk hL nc om hη hX hdom).ntag
    have hl : sr2lnkrmM L.nb + 9 < (sr2lnkrfPar L nc η nX ssX N es).length := by
      rw [sr2lnkrfPar_length]; simp only [sr2lnkrmNp, sr2lnkrmX, sr2lnkrmM]; omega
    rw [sr2lnkrf_seg_get hseg hl, h]
  PF := by
    have h := (sr2lnkrfPB_vals hk hL nc om hη hX hdom).nfam
    have hl : sr2lnkrmM L.nb + 11 < (sr2lnkrfPar L nc η nX ssX N es).length := by
      rw [sr2lnkrfPar_length]; simp only [sr2lnkrmNp, sr2lnkrmX, sr2lnkrmM]; omega
    rw [sr2lnkrf_seg_get hseg hl, h]
  PN := by
    have h := (sr2lnkrfPB_vals hk hL nc om hη hX hdom).nblk
    have hl : sr2lnkrmM L.nb + 14 < (sr2lnkrfPar L nc η nX ssX N es).length := by
      rw [sr2lnkrfPar_length]; simp only [sr2lnkrmNp, sr2lnkrmX, sr2lnkrmM]; omega
    rw [sr2lnkrf_seg_get hseg hl, h]
  CS := CS
  PS := PS
  Cout := Cout
  Pout := Pout
  SM := SM
  FRS := FRS
  bd := bd

/-- The param cell `P + 3` is `PA`. -/
theorem sr2lnkrfd_pa {P : ℕ} {ν : ℕ → ℤ}
    (hseg : Seg ν P (sr2lnkrfPar L nc η nX ssX N es)) :
    ν (P + 3) = ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) : ℤ) := by
  have h := (sr2lnkrfPB_vals hk hL nc om hη hX hdom).pa
  have hl : 3 < (sr2lnkrfPar L nc η nX ssX N es).length := by
    rw [sr2lnkrfPar_length]; simp only [sr2lnkrmNp, sr2lnkrmX, sr2lnkrmM]; omega
  rw [sr2lnkrf_seg_get hseg hl, h]

/-- The param cells `P + M + 32 + g` are the copy counts. -/
theorem sr2lnkrfd_ks {P : ℕ} {ν : ℕ → ℤ}
    (hseg : Seg ν P (sr2lnkrfPar L nc η nX ssX N es)) {g : ℕ} (hg : g < L.nb) :
    ν (P + (sr2lnkrmM L.nb + 32 + g)) = ((sr2lnkreΓ hk hL nc om η N es).ks g : ℤ) := by
  have h := (sr2lnkrfPB_vals hk hL nc om hη hX hdom).ks ⟨g, hg⟩
  have hl : sr2lnkrmM L.nb + 32 + g < (sr2lnkrfPar L nc η nX ssX N es).length := by
    rw [sr2lnkrfPar_length]; simp only [sr2lnkrmNp, sr2lnkrmX, sr2lnkrmM]; omega
  rw [sr2lnkrf_seg_get hseg hl, h]
  rw [sr2lnks_geo_ks]; simp [sr2lnklmKs, hg]

end PH

section ULpos

variable {L : Sr2LaySpec} (nc : ℕ)

/-- **The group radix tables are positive** (`hULpos` of the kind folds). -/
theorem sr2lnkrfd_ULpos (hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc) {κ : ℕ} (hκ : κ < 3)
    {g : ℕ} (hg : g < L.nb) : 1 ≤ (sr2lnkrfdUL L nc κ).getD g 0 := by
  rw [sr2lnkrfd_UL_getD L nc hκ hg]
  obtain ⟨a, b, c⟩ := sr2lnkrfPh_U_pos hcap g
  split_ifs
  · exact a
  · exact c
  · exact b

end ULpos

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
# `sr2lnkra_fr_done`: the header table hypothesis, generic part (`ModSr2LayNestedKindRamFrDoneTh`)

Prefix `sr2lnkrfd`. `sr2lnkrfdHv` is the vector of the 12 header words as a function of the
instance numbers; **`Sr2lnkrexG.sr2lnkrfd_he_g`**: the header expression `sr2lnkrfdHeE` has value
`sr2lnkrfdHv … i` at the call environment `[0, 0, 0, 0, i, C, PB]`, `i < 12` (the judgements of
`ie`, `Ap`, `Cp`, `Bp` are hypotheses; time uniform in `i`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The header words `ie, t, nBin, nRow, nMid, BIN, ROW, MID, PHI, nCls, PCL, nOut`. -/
def sr2lnkrfdHv (ieV t OUT numR numJ nPv nP PO PV PA PR PM PJ Ap Cp Bp : ℕ) : ℕ → ℕ
  | 0 => ieV
  | 1 => t
  | 2 => PO * ((numR / PV + 1) * (nPv / PA + 1)) * Ap
  | 3 => PR * Cp
  | 4 => PM * (numJ / nP / PJ + 1) * Bp
  | 5 => OUT + 12 + numR * nPv
  | 6 => OUT + 12 + numR * nPv + numR * nPv
  | 7 => OUT + 12 + numR * nPv + numR * nPv + numR * nPv
  | 8 => OUT + 12 + numR * nPv + numR * nPv + numR * nPv + numR * numJ
  | 9 => PA * numR
  | 10 => OUT + 12
  | _ => PO * ((numR / PV + 1) * (nPv / PA + 1))

/-- The uniform time of a header word. -/
def sr2lnkrfdHeT (tIe tA tC tB pO pV pA pR pM pJ l1 l2 l3 l4 : ℕ) : ℕ :=
  40 * 12 + (tIe + tA + tC + tB + pO + pV + pA + pR + pM + pJ + l1 + l2 + l3 + l4 + 3000) + 600

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 16000000 in
/-- **The header word `i`.** -/
theorem sr2lnkrfd_he_g {FO FV FA FR FM FJ : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {mo C P t Kc FR0 nT nF nB M : ℕ}
    {ks : ℕ → ℕ} {wm numJ numR nPv OUT nP : ℕ} {eIe Ap Cp Bp : Sr2lnkrexE} {ieV Av Cv Bv tIe tA tC tB : ℕ}
    (HP : Sr2lnkrfWrPH W S PB D ν mo C P t Kc FR0 nT nF nB M) (hlP : Λ.lP = 7) (hlt : Λ.lt = 8)
    (hlK : Λ.lK = 9) (hks : ∀ g < Λ.G, ν (P + (Λ.kOff + g)) = ks g)
    (kS : P + Λ.kOff + Λ.G ≤ S) (Kc0 : 0 < Kc) (ksle : ∀ g < Λ.G, ks g ≤ Kc)
    (R : Sr2lnkrfdRc W S PB D ν C numJ numR nPv OUT)
    (hC9 : ν (C + 9) = nP) (hC9S : C + 9 < S) (hC9o : C + 9 < PB ∨ PB + D ≤ C + 9)
    (hnP : 1 ≤ nP) (hWP : (nP : ℤ) ≤ W)
    (BO : Sr2lnkrfdPvB W FO Λ t Kc ks wm) (BV : Sr2lnkrfdPvB W FV Λ t Kc ks wm)
    (BA : Sr2lnkrfdPvB W FA Λ t Kc ks wm) (BR : Sr2lnkrfdPvB W FR Λ t Kc ks wm)
    (BM : Sr2lnkrfdPvB W FM Λ t Kc ks wm) (BJ : Sr2lnkrfdPvB W FJ Λ t Kc ks wm)
    (hLd1 : ((16 * (numR + (FV.bs Λ t Kc ks).prod + 2) : ℕ) : ℤ) ≤ W)
    (hLd2 : ((16 * (nPv + (FA.bs Λ t Kc ks).prod + 2) : ℕ) : ℤ) ≤ W)
    (hLd3 : ((16 * (numJ + nP + 2) : ℕ) : ℤ) ≤ W)
    (hLd4 : ((16 * (numJ / nP + (FJ.bs Λ t Kc ks).prod + 2) : ℕ) : ℤ) ≤ W)
    (hWq : ((numJ / nP / (FJ.bs Λ t Kc ks).prod + 1 : ℕ) : ℤ) ≤ W)
    (hWo : (((FO.bs Λ t Kc ks).prod * ((numR / (FV.bs Λ t Kc ks).prod + 1) *
      (nPv / (FA.bs Λ t Kc ks).prod + 1)) : ℕ) : ℤ) ≤ W)
    (hWbin : (((FO.bs Λ t Kc ks).prod * ((numR / (FV.bs Λ t Kc ks).prod + 1) *
      (nPv / (FA.bs Λ t Kc ks).prod + 1)) * Av : ℕ) : ℤ) ≤ W)
    (hWrow : (((FR.bs Λ t Kc ks).prod * Cv : ℕ) : ℤ) ≤ W)
    (hWmid1 : (((FM.bs Λ t Kc ks).prod * (numJ / nP / (FJ.bs Λ t Kc ks).prod + 1) : ℕ) : ℤ) ≤ W)
    (hWmid : (((FM.bs Λ t Kc ks).prod * (numJ / nP / (FJ.bs Λ t Kc ks).prod + 1) * Bv : ℕ) : ℤ) ≤ W)
    (hWad : ((OUT + 12 + 3 * (numR * nPv) + numR * numJ : ℕ) : ℤ) ≤ W)
    (hWcl : (((FA.bs Λ t Kc ks).prod * numR : ℕ) : ℤ) ≤ W) (htW : (t : ℤ) ≤ W) (h12 : (12 : ℤ) ≤ W)
    {env : List ℕ} (hl : env.length = 7) (hC : env.getD 5 0 = C)
    {i : ℕ} (hi : i < 12) (vi : env.getD 4 0 = i)
    (gIe : Sr2lnkrexG W S PB D ν eIe (env ++ [P, t, Kc, FR0, nT, nF, nB]) ieV tIe)
    (gA : Sr2lnkrexG W S PB D ν Ap (env ++ [P, t, Kc, FR0, nT, nF, nB]) Av tA)
    (gC : Sr2lnkrexG W S PB D ν Cp (env ++ [P, t, Kc, FR0, nT, nF, nB]) Cv tC)
    (gB : Sr2lnkrexG W S PB D ν Bp (env ++ [P, t, Kc, FR0, nT, nF, nB]) Bv tB) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfdHeE mo eIe FO FV FA FR FM FJ Λ Ap Cp Bp) env
      (sr2lnkrfdHv ieV t OUT numR numJ nPv nP (FO.bs Λ t Kc ks).prod (FV.bs Λ t Kc ks).prod
        (FA.bs Λ t Kc ks).prod (FR.bs Λ t Kc ks).prod (FM.bs Λ t Kc ks).prod
        (FJ.bs Λ t Kc ks).prod Av Cv Bv i)
      (sr2lnkrfdHeT tIe tA tC tB (sr2lnkrfdPvT FO Λ t Kc wm) (sr2lnkrfdPvT FV Λ t Kc wm)
        (sr2lnkrfdPvT FA Λ t Kc wm) (sr2lnkrfdPvT FR Λ t Kc wm) (sr2lnkrfdPvT FM Λ t Kc wm)
        (sr2lnkrfdPvT FJ Λ t Kc wm) (sr2lnkrexmLdT numR (FV.bs Λ t Kc ks).prod)
        (sr2lnkrexmLdT nPv (FA.bs Λ t Kc ks).prod) (sr2lnkrexmLdT numJ nP)
        (sr2lnkrexmLdT (numJ / nP) (FJ.bs Λ t Kc ks).prod)) := by
  unfold sr2lnkrfdHeT
  have H14 := sr2lnkrfWr_HP HP hlP hlt hlK hks kS Kc0 ksle hl
  set e := env ++ [P, t, Kc, FR0, nT, nF, nB] with he
  have l14 : e.length = 14 := by simp [he, hl]
  have hC14 : e.getD 5 0 = C := by rw [he, sr2lnkrexm_getD_left _ (by omega), hC]
  have l5 : 5 < e.length := by omega
  have gOut := sr2lnkrfd_out (FO := FO) (FV := FV) (FA := FA) H14 R l14 hC14 BO BV BA hLd1 hLd2 hWo
  have gNq := sr2lnkrfd_nmq (FJ := FJ) H14 R l14 hC14 BJ hC9 hC9S hC9o hnP hWP hLd3 hLd4 hWq
  have gPR := sr2lnkrfd_pvb H14 l14 BR
  have gPM := sr2lnkrfd_pvb H14 l14 BM
  have gPA := sr2lnkrfd_pvb H14 l14 BA
  obtain ⟨wPcl, wBin, wRow, wMid, wPhi⟩ := sr2lnkrfd_wadr R l5 hC14 hWad
  have gCls := sr2lnkrfd_wcls R l5 hC14 gPA hWcl
  have gT := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (k := 8) (by omega)
    (by rw [he]; exact sr2lnkrfWr_gd _ hl 1) htW
  have mo1 := sr2lnkrexm_ldT_mono (x := numR) (y := (FV.bs Λ t Kc ks).prod) le_rfl le_rfl
  have hv := fun i => sr2lnkrfdHv ieV t OUT numR numJ nPv nP (FO.bs Λ t Kc ks).prod
    (FV.bs Λ t Kc ks).prod (FA.bs Λ t Kc ks).prod (FR.bs Λ t Kc ks).prod (FM.bs Λ t Kc ks).prod
    (FJ.bs Λ t Kc ks).prod Av Cv Bv i
  have hbin := mul gOut gA hWbin
  have hrow := mul gPR gC hWrow
  have hmid := mul (mul gPM gNq hWmid1) gB hWmid
  have hall : ∀ i < 12, Sr2lnkrexG W S PB D ν
      ((sr2lnkrfdHeList eIe FO FV FA FR FM FJ Λ Ap Cp Bp).getD i (Sr2lnkrexE.c 0)) e
      (sr2lnkrfdHv ieV t OUT numR numJ nPv nP (FO.bs Λ t Kc ks).prod (FV.bs Λ t Kc ks).prod
        (FA.bs Λ t Kc ks).prod (FR.bs Λ t Kc ks).prod (FM.bs Λ t Kc ks).prod
        (FJ.bs Λ t Kc ks).prod Av Cv Bv i)
      (tIe + tA + tC + tB +
        sr2lnkrfdPvT FO Λ t Kc wm + sr2lnkrfdPvT FV Λ t Kc wm + sr2lnkrfdPvT FA Λ t Kc wm +
        sr2lnkrfdPvT FR Λ t Kc wm + sr2lnkrfdPvT FM Λ t Kc wm + sr2lnkrfdPvT FJ Λ t Kc wm +
        sr2lnkrexmLdT numR (FV.bs Λ t Kc ks).prod + sr2lnkrexmLdT nPv (FA.bs Λ t Kc ks).prod +
        sr2lnkrexmLdT numJ nP + sr2lnkrexmLdT (numJ / nP) (FJ.bs Λ t Kc ks).prod + 3000) := by
    intro i hi
    interval_cases i
    · exact (by simpa [sr2lnkrfdHeList, sr2lnkrfdHv] using gIe.mono (by omega))
    · exact (by simpa [sr2lnkrfdHeList, sr2lnkrfdHv] using gT.mono (by omega))
    · exact (by simpa [sr2lnkrfdHeList, sr2lnkrfdHv] using hbin.mono (by omega))
    · exact (by simpa [sr2lnkrfdHeList, sr2lnkrfdHv, sr2lnkrfdRowN] using hrow.mono (by omega))
    · exact (by simpa [sr2lnkrfdHeList, sr2lnkrfdHv, sr2lnkrfdMidN] using hmid.mono (by omega))
    · exact (by simpa [sr2lnkrfdHeList, sr2lnkrfdHv] using wBin.mono (by omega))
    · exact (by simpa [sr2lnkrfdHeList, sr2lnkrfdHv] using wRow.mono (by omega))
    · exact (by simpa [sr2lnkrfdHeList, sr2lnkrfdHv] using wMid.mono (by omega))
    · exact (by simpa [sr2lnkrfdHeList, sr2lnkrfdHv] using wPhi.mono (by omega))
    · exact (by simpa [sr2lnkrfdHeList, sr2lnkrfdHv] using gCls.mono (by omega))
    · exact (by simpa [sr2lnkrfdHeList, sr2lnkrfdHv] using wPcl.mono (by omega))
    · exact (by simpa [sr2lnkrfdHeList, sr2lnkrfdHv] using gOut.mono (by omega))
  exact sr2lnkrfd_hdr (hv := fun i => sr2lnkrfdHv ieV t OUT numR numJ nPv nP
    (FO.bs Λ t Kc ks).prod (FV.bs Λ t Kc ks).prod (FA.bs Λ t Kc ks).prod (FR.bs Λ t Kc ks).prod
    (FM.bs Λ t Kc ks).prod (FJ.bs Λ t Kc ks).prod Av Cv Bv i) HP hl hC (by simp [sr2lnkrfdHeList])
    hi vi h12 hall

end Sr2lnkrexG

section Inst

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
  (hX : Sr2lnkrbXOk L.nb nX ssX) {N : ℕ} {es : List ℕ} (hdom : S0.dom (es.map (srExchRate N)))

include hη hX hdom

/-- The radix products of kind `κ` as read by `sr2lnkrfd_pr`. -/
noncomputable def sr2lnkrfdPrV (κ : ℕ) : ℕ :=
  (∏ g ∈ range L.nb, (sr2lnkrfdUL L nc κ).getD g 0 ^
    (sr2lnkreΓ hk hL nc om η N es).ks g) ^ sr2lnksT L nc η N es

omit hη hX hdom in
theorem sr2lnkrfdUL_length (κ : ℕ) (hκ : κ < 3) : (sr2lnkrfdUL L nc κ).length = L.nb := by
  unfold sr2lnkrfdUL
  split_ifs <;> simp [sr2lnkrfPhLA, sr2lnkrfPhLB, sr2lnkrfPhLC]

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
# `sr2lnkra_fr_done`: the header table hypothesis, instance (`ModSr2LayNestedKindRamFrDoneTv`)

Prefix `sr2lnkrfd`. **`sr2lnkrfd_vH`**: `Sr2lnkrfWrDrV` of the 12-word header (`n1 = 1`, `n2 = 12`) for
the concrete families of `(L, nc)`, from `sr2lnkrfd_he_g`, the radix products `sr2lnkrfd_pr`
(kinds 0, 1, 2) and the `ie` judgement (hypothesis `hIe`, proved from `sr2lnkrfdIe_g`).
All word bounds are hypotheses.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

theorem sr2lnkrfd_aux3 {A B C : ℕ} {W : ℤ} (hA : 1 ≤ A) (hC : 1 ≤ C)
    (h : ((A * B * C : ℕ) : ℤ) ≤ W) : ((B : ℕ) : ℤ) ≤ W ∧ ((A * B : ℕ) : ℤ) ≤ W := by
  have h2 : A * B ≤ A * B * C := Nat.le_mul_of_pos_right _ hC
  have h1 : B ≤ A * B * C := le_trans (Nat.le_mul_of_pos_left _ hA) h2
  exact ⟨le_trans (by exact_mod_cast h1) h, le_trans (by exact_mod_cast h2) h⟩

section Tv

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
  (hX : Sr2lnkrbXOk L.nb nX ssX) {N : ℕ} {es : List ℕ} (hdom : S0.dom (es.map (srExchRate N)))

include hη hX hdom

omit hη hX hdom in
/-- The header words of the instance. -/
noncomputable def sr2lnkrfdHvI (ieV OUT numR numJ nPv nP : ℕ) : ℕ → ℕ :=
  sr2lnkrfdHv ieV (sr2lnksT L nc η N es) OUT numR numJ nPv nP
    ((sr2lnkrfdFO L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod
    ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod
    ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod
    ((sr2lnkrfdFR L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod
    ((sr2lnkrfdFM L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod
    ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod
    (sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 0)
    (sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 1)
    (sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 2)

omit hη hX hdom in
theorem sr2lnkrfd_PrV_pos {κ : ℕ} (hκ : κ < 3) :
    1 ≤ sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) κ := by
  unfold sr2lnkrfdPrV
  refine Nat.one_le_pow _ _ (Finset.prod_pos fun g hg => ?_)
  exact pow_pos (sr2lnkrfd_ULpos nc (sr2lnkp_caps hk hL nc) hκ (Finset.mem_range.1 hg)) _

omit hη hX hdom in
/-- The environment of a header expression after the staging prefix. -/
noncomputable def sr2lnkrfdE14 (l₁ l₂ PHI PB P FR : ℕ) : List ℕ :=
  [0, 0, 0, l₁, l₂, PHI, PB] ++ [P, sr2lnksT L nc η N es, (sr2lnkreΓ hk hL nc om η N es).Kc, FR,
    (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es),
    (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es),
    (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)]

set_option maxHeartbeats 16000000 in
/-- **The header table hypothesis.** -/
theorem sr2lnkrfd_vH {W : ℤ} {S PB D : ℕ} {μ : ℕ → ℤ} {PHI P FR POOL nP numJ numR nPv OUT : ℕ}
    (hF : Sr2lnkrfdMF μ PHI P FR POOL nP numJ numR nPv OUT (sr2lnkrfPar L nc η nX ssX N es))
    (hPB : PHI + 14 ≤ PB) (hP : PB + D ≤ P) {M : ℕ}
    (SW : (S : ℤ) ≤ W) (MW : (M : ℤ) ≤ W) (SM : S ≤ M)
    (CS : PHI + 13 < S) (PS : P + (sr2lnkrmM L.nb + 14) < S) (FRS : FR < S)
    (bd : sr2lnksT L nc η N es + (sr2lnkreΓ hk hL nc om η N es).Kc +
        (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) +
        (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es) +
        (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) ≤ M)
    (kS : P + (sr2lnkrmM L.nb + 32) + L.nb ≤ S) (Kc0 : 0 < (sr2lnkreΓ hk hL nc om η N es).Kc)
    (bJ : (numJ : ℤ) ≤ W) (bR : (numR : ℤ) ≤ W) (bP : (nPv : ℤ) ≤ W) (bO : (OUT : ℤ) ≤ W)
    (hnP : 1 ≤ nP) (hWP : (nP : ℤ) ≤ W) {wm : ℕ} {eIe : Sr2lnkrexE} {ieV tIe : ℕ}
    (hIe : ∀ ν : ℕ → ℤ, Sr2lnkrfWrDrRd OUT PHI PB D μ ν → ∀ l₂ < 12,
      Sr2lnkrexG W S PB D ν eIe (sr2lnkrfdE14 hk hL nc om (η := η) (N := N) (es := es) 0 l₂ PHI PB P FR)
        ieV tIe)
    (BO : Sr2lnkrfdPvB W (sr2lnkrfdFO L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks wm)
    (BV : Sr2lnkrfdPvB W (sr2lnkreFV L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks wm)
    (BA : Sr2lnkrfdPvB W (sr2lnkreFA L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks wm)
    (BR : Sr2lnkrfdPvB W (sr2lnkrfdFR L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks wm)
    (BM : Sr2lnkrfdPvB W (sr2lnkrfdFM L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks wm)
    (BJ : Sr2lnkrfdPvB W (sr2lnkrfdFJ L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks wm)
    (hPr : ∀ κ < 3, (∀ y ∈ sr2lnkrfdUL L nc κ, (y : ℤ) ≤ W) ∧
      ((sr2lnkrfdUL L nc κ).length : ℤ) ≤ W ∧
      ((sr2lnkreΓ hk hL nc om η N es).Kc : ℤ) + 1 ≤ W ∧ (L.nb : ℤ) + 1 ≤ W ∧
      (sr2lnksT L nc η N es : ℤ) + 1 ≤ W ∧ ((sr2lnkreΛ L).kOff : ℤ) ≤ W ∧
      ((∏ g ∈ range L.nb, (sr2lnkrfdUL L nc κ).getD g 0 ^
        (sr2lnkreΓ hk hL nc om η N es).ks g : ℕ) : ℤ) ≤ W ∧
      ((sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) κ : ℕ) : ℤ) ≤ W)
    (hLd1 : ((16 * (numR + ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod + 2) : ℕ) : ℤ) ≤ W)
    (hLd2 : ((16 * (nPv + ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod + 2) : ℕ) : ℤ) ≤ W)
    (hLd3 : ((16 * (numJ + nP + 2) : ℕ) : ℤ) ≤ W)
    (hLd4 : ((16 * (numJ / nP + ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod + 2) : ℕ) : ℤ) ≤ W)
    (hnBin : ((sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es) ieV OUT numR numJ nPv nP 2 : ℕ) : ℤ) ≤ W)
    (hnRow : ((sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es) ieV OUT numR numJ nPv nP 3 : ℕ) : ℤ) ≤ W)
    (hnMid : ((sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es) ieV OUT numR numJ nPv nP 4 : ℕ) : ℤ) ≤ W)
    (hWad : ((OUT + 12 + 3 * (numR * nPv) + numR * numJ : ℕ) : ℤ) ≤ W)
    (hWcl : ((sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es) ieV OUT numR numJ nPv nP 9 : ℕ) : ℤ) ≤ W)
    (htW : (sr2lnksT L nc η N es : ℤ) ≤ W) (h12 : (12 : ℤ) ≤ W) :
    Sr2lnkrfWrDrV W S OUT PHI PB D μ
      (sr2lnkrfdHeE (sr2lnkrmM L.nb) eIe (sr2lnkrfdFO L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc)
        (sr2lnkrfdFR L nc) (sr2lnkrfdFM L nc) (sr2lnkrfdFJ L nc) (sr2lnkreΛ L)
        (sr2lnkrfdPrE 7 8 (sr2lnkreΛ L).kOff L.nb 14 (sr2lnkrfdUL L nc 0))
        (sr2lnkrfdPrE 7 8 (sr2lnkreΛ L).kOff L.nb 14 (sr2lnkrfdUL L nc 1))
        (sr2lnkrfdPrE 7 8 (sr2lnkreΛ L).kOff L.nb 14 (sr2lnkrfdUL L nc 2)))
      1 12 (fun _ l₂ => sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es) ieV OUT numR numJ nPv nP l₂)
      (sr2lnkrfdHeT tIe
        (sr2lnkrfdPrT (sr2lnksT L nc η N es) L.nb (sr2lnkreΓ hk hL nc om η N es).Kc
          (sr2lnkrfdUL L nc 0).length)
        (sr2lnkrfdPrT (sr2lnksT L nc η N es) L.nb (sr2lnkreΓ hk hL nc om η N es).Kc
          (sr2lnkrfdUL L nc 1).length)
        (sr2lnkrfdPrT (sr2lnksT L nc η N es) L.nb (sr2lnkreΓ hk hL nc om η N es).Kc
          (sr2lnkrfdUL L nc 2).length)
        (sr2lnkrfdPvT (sr2lnkrfdFO L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
          (sr2lnkreΓ hk hL nc om η N es).Kc wm)
        (sr2lnkrfdPvT (sr2lnkreFV L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
          (sr2lnkreΓ hk hL nc om η N es).Kc wm)
        (sr2lnkrfdPvT (sr2lnkreFA L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
          (sr2lnkreΓ hk hL nc om η N es).Kc wm)
        (sr2lnkrfdPvT (sr2lnkrfdFR L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
          (sr2lnkreΓ hk hL nc om η N es).Kc wm)
        (sr2lnkrfdPvT (sr2lnkrfdFM L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
          (sr2lnkreΓ hk hL nc om η N es).Kc wm)
        (sr2lnkrfdPvT (sr2lnkrfdFJ L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
          (sr2lnkreΓ hk hL nc om η N es).Kc wm)
        (sr2lnkrexmLdT numR ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
          (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod)
        (sr2lnkrexmLdT nPv ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
          (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod)
        (sr2lnkrexmLdT numJ nP)
        (sr2lnkrexmLdT (numJ / nP) ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
          (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod)) := by
  intro ν hν l₁ h₁ l₂ h₂
  have hl₁ : l₁ = 0 := by omega
  subst hl₁
  have hF' := hF.rd hν hPB hP
  have HP := sr2lnkrfd_PH hk hL nc om hη hX hdom hF'.seg SW MW SM hF'.c6 hF'.c7 (by omega) PS
    (fun k hk' => Or.inl (by omega)) hP FRS bd
  have R : Sr2lnkrfdRc W S PB D ν PHI numJ numR nPv OUT :=
    ⟨hF'.c10, hF'.c11, hF'.c12, hF'.c13, CS, fun k h1 h2 => Or.inl (by omega), SW, bJ, bR, bP, bO⟩
  have ksle := (sr2lnkreΓ hk hL nc om η N es).ks_le
  have hcap := sr2lnkp_caps hk hL nc
  have hprj : ∀ κ (hκ : κ < 3), Sr2lnkrexG W S PB D ν
      (sr2lnkrfdPrE 7 8 (sr2lnkreΛ L).kOff L.nb 14 (sr2lnkrfdUL L nc κ))
      ([0, 0, 0, 0, l₂, PHI, PB] ++ [P, sr2lnksT L nc η N es, (sr2lnkreΓ hk hL nc om η N es).Kc, FR,
        (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es),
        (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es),
        (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)])
      (sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) κ)
      (sr2lnkrfdPrT (sr2lnksT L nc η N es) L.nb (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkrfdUL L nc κ).length) := by
    intro κ hκ
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hPr κ hκ
    have hlen := sr2lnkrfdUL_length (L := L) nc κ hκ
    exact Sr2lnkrexG.sr2lnkrfd_pr (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := [0, 0, 0, 0, l₂, PHI, PB] ++ [P, sr2lnksT L nc η N es,
        (sr2lnkreΓ hk hL nc om η N es).Kc, FR,
        (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es),
        (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es),
        (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)])
      (lP := 7) (lt := 8) (kOff := (sr2lnkreΛ L).kOff) (nb := L.nb) (ℓ := 14) (P := P)
      (t := sr2lnksT L nc η N es) (Kc := (sr2lnkreΓ hk hL nc om η N es).Kc)
      (tbl := sr2lnkrfdUL L nc κ) (ks := (sr2lnkreΓ hk hL nc om η N es).ks)
      (by simp) (by simp) (by simp) (by simp) (by simp) kS
      (fun g hg => Or.inr (by omega))
      (fun g hg => by
        have := sr2lnkrfd_ks hk hL nc om hη hX hdom hF'.seg hg
        simpa [sr2lnkreΛ, Nat.add_assoc] using this)
      (fun g hg => ksle g) (fun g hg => sr2lnkrfd_ULpos nc hcap hκ hg) (by omega) SW p1 p2 p3 p4 p5
      p6 p7 p8
  have pV := Sr2lnkrexG.sr2lnkrfd_pv_pos (sr2lnkreFV L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
    (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks
  have pO := Sr2lnkrexG.sr2lnkrfd_pv_pos (sr2lnkrfdFO L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
    (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks
  have pR := Sr2lnkrexG.sr2lnkrfd_pv_pos (sr2lnkrfdFR L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
    (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks
  have pM := Sr2lnkrexG.sr2lnkrfd_pv_pos (sr2lnkrfdFM L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
    (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks
  have a0 := sr2lnkrfd_PrV_pos hk hL nc om (η := η) (N := N) (es := es) (κ := 0) (by norm_num)
  have a1 := sr2lnkrfd_PrV_pos hk hL nc om (η := η) (N := N) (es := es) (κ := 1) (by norm_num)
  have a2 := sr2lnkrfd_PrV_pos hk hL nc om (η := η) (N := N) (es := es) (κ := 2) (by norm_num)
  have e2 : sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es) ieV OUT numR numJ nPv nP 2 =
    ((sr2lnkrfdFO L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
      (sr2lnkreΓ hk hL nc om η N es).ks).prod * ((numR / ((sr2lnkreFV L nc).bs (sr2lnkreΛ L)
      (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
      (sr2lnkreΓ hk hL nc om η N es).ks).prod + 1) * (nPv / ((sr2lnkreFA L nc).bs (sr2lnkreΛ L)
      (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
      (sr2lnkreΓ hk hL nc om η N es).ks).prod + 1)) *
      sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 0 := rfl
  have aux3m := sr2lnkrfd_aux3 (A := ((sr2lnkrfdFM L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod)
    (B := numJ / nP / ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod + 1)
    (C := sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 2) pM a2 hnMid
  have aux3o := sr2lnkrfd_aux3 (A := ((sr2lnkrfdFO L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod)
    (B := (numR / ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod + 1) *
      (nPv / ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod + 1))
    (C := sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 0) pO a0 hnBin
  have hd := Sr2lnkrexG.sr2lnkrfd_he_g (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (FO := sr2lnkrfdFO L nc) (FV := sr2lnkreFV L nc) (FA := sr2lnkreFA L nc)
    (FR := sr2lnkrfdFR L nc) (FM := sr2lnkrfdFM L nc) (FJ := sr2lnkrfdFJ L nc) (Λ := sr2lnkreΛ L)
    (ks := (sr2lnkreΓ hk hL nc om η N es).ks) (wm := wm) (numJ := numJ) (numR := numR)
    (nPv := nPv) (OUT := OUT) (nP := nP) (eIe := eIe)
    (Ap := sr2lnkrfdPrE 7 8 (sr2lnkreΛ L).kOff L.nb 14 (sr2lnkrfdUL L nc 0))
    (Cp := sr2lnkrfdPrE 7 8 (sr2lnkreΛ L).kOff L.nb 14 (sr2lnkrfdUL L nc 1))
    (Bp := sr2lnkrfdPrE 7 8 (sr2lnkreΛ L).kOff L.nb 14 (sr2lnkrfdUL L nc 2))
    (ieV := ieV) HP (by rfl) (by rfl) (by rfl)
    (fun g hg => by
      have := sr2lnkrfd_ks hk hL nc om hη hX hdom hF'.seg hg
      simpa [sr2lnkreΛ, Nat.add_assoc] using this)
    kS Kc0 (fun g _ => ksle g) R hF'.c9 (by omega) (Or.inl (by omega)) hnP hWP BO BV BA BR BM BJ
    hLd1 hLd2 hLd3 hLd4 (aux3m.1) (aux3o.2) hnBin hnRow (aux3m.2) hnMid hWad hWcl htW h12
    (env := [0, 0, 0, 0, l₂, PHI, PB]) rfl rfl (i := l₂) h₂ rfl (hIe ν hν l₂ h₂)
    (hprj 0 (by norm_num)) (hprj 1 (by norm_num)) (hprj 2 (by norm_num))
  exact hd

end Tv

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
# `sr2lnkra_fr_done`: the middle prefix code (`ModSr2LayNestedKindRamFrDoneMp`)

Prefix `sr2lnkrfd`. The middle code `Γ.mpreEnc t x a` is an `rEnc` over the radix family `FM`
(4 fields) of the four-field code `(jf x, af₀ a, af₁ a, af₃ a)`: `sr2lnkrfdMpE` computes the
field of flat index `i` (**`Sr2lnkrexG.sr2lnkrfd_mp`**), `sr2lnkrfdMcE` the code, value
`Γ.mpreEnc t x a` (**`Sr2lnkrexG.sr2lnkrfd_mc`**).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- **The four-field value** at flat index `i` (level `ℓ`, environment length `ℓ + 1`): slot word
`x` at level `lx` (family `FJ`, 1 field), pool word `a` at level `la` (family `FA`). -/
def sr2lnkrfdMpE (FJ FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ℓ lx la : ℕ) : Sr2lnkrexE :=
  sr2lnkrfWrBlkE Λ 4 ℓ
    (Sr2lnkrexE.eq (sr2lnkrexmMd (ℓ + 5) (v ℓ) (c 4)) (c 0)
      (sr2lnkrtEdDwFd FJ Λ (ℓ + 5) lx (ℓ + 4) (ℓ + 3) (ℓ + 2) 0)
      (Sr2lnkrexE.eq (sr2lnkrexmMd (ℓ + 5) (v ℓ) (c 4)) (c 1)
        (sr2lnkrtEdDwFd FA Λ (ℓ + 5) la (ℓ + 4) (ℓ + 3) (ℓ + 2) 0)
        (Sr2lnkrexE.eq (sr2lnkrexmMd (ℓ + 5) (v ℓ) (c 4)) (c 2)
          (sr2lnkrtEdDwFd FA Λ (ℓ + 5) la (ℓ + 4) (ℓ + 3) (ℓ + 2) 1)
          (sr2lnkrtEdDwFd FA Λ (ℓ + 5) la (ℓ + 4) (ℓ + 3) (ℓ + 2) 3))))

/-- The value of the four-field code at flat index `i`. -/
def sr2lnkrfdMpV (bsJ bsA : List ℕ) (G Kc nkJ nkA x a i : ℕ) : ℕ :=
  if i % 4 = 0 then incSplitDigit bsJ x (sr2lnklIx G Kc nkJ (i / 4 / Kc / G) (i / 4 / Kc % G)
    (i / 4 % Kc) 0)
  else if i % 4 = 1 then incSplitDigit bsA a (sr2lnklIx G Kc nkA (i / 4 / Kc / G)
    (i / 4 / Kc % G) (i / 4 % Kc) 0)
  else if i % 4 = 2 then incSplitDigit bsA a (sr2lnklIx G Kc nkA (i / 4 / Kc / G)
    (i / 4 / Kc % G) (i / 4 % Kc) 1)
  else incSplitDigit bsA a (sr2lnklIx G Kc nkA (i / 4 / Kc / G) (i / 4 / Kc % G)
    (i / 4 % Kc) 3)


/-- **The middle code** (an `rEnc` over `FM`). -/
def sr2lnkrfdMcE (FM FJ FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ℓ lx la : ℕ) : Sr2lnkrexE :=
  sr2lnkrexeEnc FM Λ ℓ (sr2lnkrfdMpE FJ FA Λ ℓ lx la)

/-- The time of the middle code. -/
def sr2lnkrfdMcT (nB lM lJ lA wm X PJ PA : ℕ) : ℕ :=
  sr2lnkrexeTE (nB * 4) lM wm (2 ^ wm)
    (sr2lnkrtEdDwFdT X PJ (nB * 1) lJ wm + sr2lnkrtEdDwFdT X PA (nB * 5) lA wm + 300 * (nB * 4) +
      4000)

section Bridge

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {FM FJ FA : Sr2lnkrexrF}
  {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}

/-- **The middle code value.** -/
theorem sr2lnkrfd_mpre_eq (HM : Sr2lnkrfWrFH Γ FM Λ ks 4 Γ.wM wm)
    (HJ : Sr2lnkrfWrFH Γ FJ Λ ks 1 Γ.wJ wm) (HA : Sr2lnkrfWrFH Γ FA Λ ks 5 Γ.wA wm)
    (t x a : ℕ) :
    sr2itEncS (FM.bs Λ t Γ.Kc ks) (fun i => sr2lnkrfdMpV (FJ.bs Λ t Γ.Kc ks)
      (FA.bs Λ t Γ.Kc ks) Λ.G Γ.Kc FJ.nk FA.nk x a i % (FM.bs Λ t Γ.Kc ks).getD i 1) =
      Γ.mpreEnc t x a := by
  rw [HM.bs t, HJ.bs t, HA.bs t, HJ.nkE, HA.nkE, HM.G]
  unfold Sr2lnklGeo.mpreEnc sr2lnklEnc
  refine sr2itEncS_congr _ fun j hj => ?_
  rw [sr2lnkl_bs_len] at hj
  rw [sr2lnkl_bs_getD_pos _ hj]
  beta_reduce
  unfold sr2lnkrfdMpV
  by_cases h0 : j % 4 = 0
  · simp only [h0, ↓reduceIte]; rfl
  · by_cases h1 : j % 4 = 1
    · simp only [h0, h1, ↓reduceIte]; rfl
    · by_cases h2 : j % 4 = 2
      · simp only [h0, h1, h2, ↓reduceIte]; rfl
      · simp only [h0, h1, h2, ↓reduceIte]; rfl

end Bridge

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

set_option maxHeartbeats 16000000 in
/-- **A four-field value.** -/
theorem sr2lnkrfd_mp {FJ FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {ℓ lx la x a X wm M i : ℕ}
    (hℓ : env.length = ℓ) (hi : i < t * Λ.G * Kc * 4) (hMW : (M : ℤ) ≤ W)
    (hM : t * Λ.G * Kc * 4 + Kc + Λ.G + 6 ≤ M)
    (v₁ : lx < ℓ ∧ env.getD lx 0 = x) (v₂ : la < ℓ ∧ env.getD la 0 = a)
    (hnJ : FJ.nk = 1) (hnA : FA.nk = 5) (hxX : x ≤ X) (haX : a ≤ X)
    (hwJ : ∀ y ∈ FJ.wl, y ≤ wm) (hwA : ∀ y ∈ FA.wl, y ≤ wm)
    (hWJ : ((sr2lnkrtEdDwB (t * Λ.G * Kc * FJ.nk) Kc Λ.G FJ.nk FJ.wl.length wm t
      (FJ.bs Λ t Kc ks).prod X : ℕ) : ℤ) ≤ W)
    (hWA : ((sr2lnkrtEdDwB (t * Λ.G * Kc * FA.nk) Kc Λ.G FA.nk FA.wl.length wm t
      (FA.bs Λ t Kc ks).prod X : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfdMpE FJ FA Λ ℓ lx la) (env ++ [i])
      (sr2lnkrfdMpV (FJ.bs Λ t Kc ks) (FA.bs Λ t Kc ks) Λ.G Kc FJ.nk FA.nk x a i)
      (sr2lnkrtEdDwFdT X (FJ.bs Λ t Kc ks).prod (t * Λ.G * Kc * FJ.nk) FJ.wl.length wm +
        sr2lnkrtEdDwFdT X (FA.bs Λ t Kc ks).prod (t * Λ.G * Kc * FA.nk) FA.wl.length wm +
        300 * i + 4000) := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  obtain ⟨hs, hg, hc, -, -⟩ := sr2lnkl_ix_surj hi
  set E := env ++ [i, i / 4, i / 4 % Kc, i / 4 / Kc % Λ.G, i / 4 / Kc / Λ.G] with hE
  have lE : E.length = ℓ + 5 := by rw [hE]; simp [hℓ]
  have ea := sr2lnkrfWr_at (env := env) hℓ
  have gE : ∀ j y, j < 5 → [i, i / 4, i / 4 % Kc, i / 4 / Kc % Λ.G, i / 4 / Kc / Λ.G].getD j 0 = y →
      ℓ + j < ℓ + 5 ∧ E.getD (ℓ + j) 0 = y := fun j y hj hy => by
    refine ⟨by omega, ?_⟩; rw [hE, ea]; exact hy
  have HE := H.app [i, i / 4, i / 4 % Kc, i / 4 / Kc % Λ.G, i / 4 / Kc / Λ.G]
  have lt₁ : lx < ℓ + 5 ∧ E.getD lx 0 = x := ⟨by omega, by
    rw [hE, sr2lnkrexm_getD_left _ (by omega)]; exact v₁.2⟩
  have lt₂ : la < ℓ + 5 ∧ E.getD la 0 = a := ⟨by omega, by
    rw [hE, sr2lnkrexm_getD_left _ (by omega)]; exact v₂.2⟩
  have fJ := sr2lnkrtEdDw_fd (F := FJ) (q := 0) (ℓ := ℓ + 5) HE lE lt₁ (gE 4 _ (by omega) rfl)
    (gE 3 _ (by omega) rfl) (gE 2 _ (by omega) rfl) hs hg hc (by rw [hnJ]; norm_num) hxX hwJ hWJ
  have fA0 := sr2lnkrtEdDw_fd (F := FA) (q := 0) (ℓ := ℓ + 5) HE lE lt₂ (gE 4 _ (by omega) rfl)
    (gE 3 _ (by omega) rfl) (gE 2 _ (by omega) rfl) hs hg hc (by rw [hnA]; norm_num) haX hwA hWA
  have fA1 := sr2lnkrtEdDw_fd (F := FA) (q := 1) (ℓ := ℓ + 5) HE lE lt₂ (gE 4 _ (by omega) rfl)
    (gE 3 _ (by omega) rfl) (gE 2 _ (by omega) rfl) hs hg hc (by rw [hnA]; norm_num) haX hwA hWA
  have fA3 := sr2lnkrtEdDw_fd (F := FA) (q := 3) (ℓ := ℓ + 5) HE lE lt₂ (gE 4 _ (by omega) rfl)
    (gE 3 _ (by omega) rfl) (gE 2 _ (by omega) rfl) hs hg hc (by rw [hnA]; norm_num) haX hwA hWA
  have vi := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := ℓ)
    (by omega) (by rw [← Nat.add_zero ℓ]; exact (gE 0 _ (by omega) rfl).2) (hWn i (by omega))
  have gm := md (ℓ := ℓ + 5) lE vi (c (n := 4) (hWn _ (by omega))) (by norm_num)
    (hWn _ (by omega))
  have g0 := eq gm (c (n := 0) (hWn _ (by omega))) (fun _ => fJ) (fun _ =>
    eq gm (c (n := 1) (hWn _ (by omega))) (fun _ => fA0) (fun _ =>
      eq gm (c (n := 2) (hWn _ (by omega))) (fun _ => fA1) (fun _ => fA3)))
  have d := sr2lnkrexr_divs i 4
  have hb := sr2lnkrfWr_blk (nk := 4) H hℓ (by norm_num) hi hMW (by omega) g0
  refine hb.mono ?_
  rw [hnJ, hnA] at *
  simp only [max_def]
  split_ifs <;> omega

set_option maxHeartbeats 8000000 in
/-- **The middle code** `Γ.mpreEnc t x a`. -/
theorem sr2lnkrfd_mc {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {FM FJ FA : Sr2lnkrexrF}
    {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ} (HM : Sr2lnkrfWrFH Γ FM Λ ks 4 Γ.wM wm)
    (HJ : Sr2lnkrfWrFH Γ FJ Λ ks 1 Γ.wJ wm) (HA : Sr2lnkrfWrFH Γ FA Λ ks 5 Γ.wA wm)
    {P t : ℕ} (H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks)
    {ℓ lx la x a X M : ℕ} (hℓ : env.length = ℓ) (v₁ : lx < ℓ ∧ env.getD lx 0 = x)
    (v₂ : la < ℓ ∧ env.getD la 0 = a) (hxX : x ≤ X) (haX : a ≤ X) (hMW : (M : ℤ) ≤ W)
    (hM : t * Λ.G * Γ.Kc * 4 + Γ.Kc + Λ.G + 6 ≤ M)
    (hWJ : ((sr2lnkrtEdDwB (t * Λ.G * Γ.Kc * 1) Γ.Kc Λ.G 1 FJ.wl.length wm t
      (FJ.bs Λ t Γ.Kc ks).prod X : ℕ) : ℤ) ≤ W)
    (hWA : ((sr2lnkrtEdDwB (t * Λ.G * Γ.Kc * 5) Γ.Kc Λ.G 5 FA.wl.length wm t
      (FA.bs Λ t Γ.Kc ks).prod X : ℕ) : ℤ) ≤ W)
    (hWM : ((sr2lnkrexrB (t * Λ.G * Γ.Kc * 4) Γ.Kc Λ.G 4 FM.wl.length wm +
      t * Λ.G * Γ.Kc * 4 + t * Λ.G * Γ.Kc + t * Λ.G + t + (FM.bs Λ t Γ.Kc ks).prod +
        2 ^ wm : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfdMcE FM FJ FA Λ ℓ lx la) env (Γ.mpreEnc t x a)
      (sr2lnkrfdMcT (t * Λ.G * Γ.Kc) FM.wl.length FJ.wl.length FA.wl.length wm X
        (FJ.bs Λ t Γ.Kc ks).prod (FA.bs Λ t Γ.Kc ks).prod) := by
  have nM := HM.nkE
  have nJ := HJ.nkE
  have nA := HA.nkE
  have oneJ := sr2lnkrexe_bs_one (F := FJ) (Λ := Λ) t Γ.Kc ks
  have oneA := sr2lnkrexe_bs_one (F := FA) (Λ := Λ) t Γ.Kc ks
  have hv : ∀ i < t * Λ.G * Γ.Kc * FM.nk, Sr2lnkrexG W S PB D ν (sr2lnkrfdMpE FJ FA Λ ℓ lx la)
      (env ++ [i]) (sr2lnkrfdMpV (FJ.bs Λ t Γ.Kc ks) (FA.bs Λ t Γ.Kc ks) Λ.G Γ.Kc FJ.nk FA.nk
        x a i)
      (sr2lnkrtEdDwFdT X (FJ.bs Λ t Γ.Kc ks).prod (t * Λ.G * Γ.Kc * 1) FJ.wl.length wm +
        sr2lnkrtEdDwFdT X (FA.bs Λ t Γ.Kc ks).prod (t * Λ.G * Γ.Kc * 5) FA.wl.length wm +
        300 * (t * Λ.G * Γ.Kc * 4) + 4000) := fun i hi => by
    rw [nM] at hi
    have h := sr2lnkrfd_mp (FJ := FJ) (FA := FA) H hℓ hi hMW hM v₁ v₂ nJ nA hxX haX HJ.mE HA.mE
      (by rw [nJ]; exact hWJ) (by rw [nA]; exact hWA)
    refine h.mono ?_
    rw [nJ, nA]; omega
  have hvV : ∀ i < t * Λ.G * Γ.Kc * FM.nk, sr2lnkrfdMpV (FJ.bs Λ t Γ.Kc ks)
      (FA.bs Λ t Γ.Kc ks) Λ.G Γ.Kc FJ.nk FA.nk x a i ≤ 2 ^ wm := fun i _ => by
    unfold sr2lnkrfdMpV
    split_ifs
    · exact (sr2lnkretx_dig_lt oneJ x _).le.trans (sr2lnkrfd_bs_getD_le2 t Γ.Kc ks HJ.mE _)
    all_goals exact (sr2lnkretx_dig_lt oneA a _).le.trans (sr2lnkrfd_bs_getD_le2 t Γ.Kc ks HA.mE _)
  have h := rEnc (F := FM) H hℓ hv hvV HM.mE (by rw [nM]; exact hWM)
  rw [sr2lnkrfd_mpre_eq HM HJ HA] at h
  refine h.mono ?_
  rw [nM]
  unfold sr2lnkrfdMcT
  omega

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
# `sr2lnkra_fr_done`: the MID table expression (`ModSr2LayNestedKindRamFrDoneMid`)

Prefix `sr2lnkrfd`. `sr2lnkrfdMidE`: at the call environment `[0, 0, 0, v, j, C, PB]` (row word `v`
at level 3, donor index `j` at level 4), after the staging prefix it pushes the pool word
`a = ν (POOL + j)` (level 14, `POOL = ν (C + 8)`), the slot word `x = j / nP` (level 15,
`nP = ν (C + 9)`), and runs the kind-2 fold from the init `mpreEnc t x a + PM (x / PJ)`.
**`Sr2lnkrexG.sr2lnkrfd_mid`**: value `sr2lnkfEnc (sr2lnkfB ent) t (Γ.mpreN t x a) (Γ.gAbu t v a)`
= `midN v j` of the address data.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- The init of the middle fold (environment length `16`: pool word at 14, slot word at 15). -/
def sr2lnkrfdMidZ (FM FJ FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) : Sr2lnkrexE :=
  add (sr2lnkrfdMcE FM FJ FA Λ 16 15 14)
    (mul (sr2lnkrtEdSgPV FM Λ 16) (sr2lnkrexmLdiv 16 (v 15) (sr2lnkrtEdSgPV FJ Λ 17)))

/-- **The MID table expression.** -/
def sr2lnkrfdMidE (mo : ℕ) (FM FJ FV FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (UL DN Wt Me : List ℕ) :
    Sr2lnkrexE :=
  sr2lnkrtEdSgPre mo
    (.lett (.ld (.add (sr2lnkrtEdSgRd 5 8) (.v 4)))
      (.lett (sr2lnkrexmLdiv 15 (.v 4) (sr2lnkrtEdSgRd 5 9))
        (sr2lnkrfdKindE (sr2lnkrfdMidZ FM FJ FA Λ) FV FA Λ UL DN Wt Me 2 16 3 14)))

/-- The time of the MID expression. -/
def sr2lnkrfdMidT (UL DN Wt Me : List ℕ) (m X prV prA lV lA wm tMc tPM tPJ tL1 tL2 : ℕ) : ℕ :=
  sr2lnkrfdKT UL DN Wt Me m X prV prA lV lA wm (tMc + tPM + tPJ + tL2 + 400) + tL1 + 1500

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}
  {L : Sr2LaySpec} {nc : ℕ} {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc} {om : Sr2lnkxOm L nc}
  {η : ℚ} {N : ℕ} {es : List ℕ}

set_option maxHeartbeats 32000000 in
/-- **The MID table value** at `(v, j)`. -/
theorem sr2lnkrfd_mid {Γ : Sr2lnklGeo (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)}
    (hΓ : Γ = sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om)
    {FM FJ FV FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {wm : ℕ}
    (HM : Sr2lnkrfWrFH Γ FM Λ Γ.ks 4 Γ.wM wm) (HJ : Sr2lnkrfWrFH Γ FJ Λ Γ.ks 1 Γ.wJ wm)
    (HV : Sr2lnkrfWrFH Γ FV Λ Γ.ks 2 Γ.wV wm) (HA : Sr2lnkrfWrFH Γ FA Λ Γ.ks 5 Γ.wA wm)
    {mo C P t FR nT nF nB M X POOL nP j v a : ℕ}
    (HP : Sr2lnkrfWrPH W S PB D ν mo C P t Γ.Kc FR nT nF nB M) (hlP : Λ.lP = 7)
    (hlt : Λ.lt = 8) (hlK : Λ.lK = 9) (hks : ∀ g < Λ.G, ν (P + (Λ.kOff + g)) = Γ.ks g)
    (kS : P + Λ.kOff + Λ.G ≤ S) (Kc0 : 0 < Γ.Kc) (ksle : ∀ g < Λ.G, Γ.ks g ≤ Γ.Kc)
    {env : List ℕ} (hl : env.length = 7) (hC : env.getD 5 0 = C)
    (vv : env.getD 3 0 = v) (vj : env.getD 4 0 = j)
    (hC8 : ν (C + 8) = POOL) (hC8S : C + 8 < S) (hC8o : C + 8 < PB ∨ PB + D ≤ C + 8)
    (hC9 : ν (C + 9) = nP) (hC9S : C + 9 < S) (hC9o : C + 9 < PB ∨ PB + D ≤ C + 9)
    (hnP : 1 ≤ nP) (hPj : POOL + j < S) (hPo : POOL + j < PB ∨ PB + D ≤ POOL + j)
    (ha : ν (POOL + j) = a) (hvX : v ≤ X) (haX : a ≤ X) (hxX : j / nP ≤ X)
    (hWPOOL : (POOL : ℤ) ≤ W) (hWj : (j : ℤ) ≤ W) (hWPj : ((POOL + j : ℕ) : ℤ) ≤ W)
    (hWa : (a : ℤ) ≤ W) (hWnP : (nP : ℤ) ≤ W) (hLd1 : ((16 * (j + nP + 2) : ℕ) : ℤ) ≤ W)
    (hLd2 : ((16 * (j / nP + (FJ.bs Λ t Γ.Kc Γ.ks).prod + 2) : ℕ) : ℤ) ≤ W)
    (hWJ' : ((sr2lnkrexrB (t * Λ.G * Γ.Kc * FJ.nk) Γ.Kc Λ.G FJ.nk FJ.wl.length wm +
      t * Λ.G * Γ.Kc * FJ.nk + t * Λ.G * Γ.Kc + t * Λ.G + t + (FJ.bs Λ t Γ.Kc Γ.ks).prod : ℕ) : ℤ)
        ≤ W)
    (hWM' : ((sr2lnkrexrB (t * Λ.G * Γ.Kc * FM.nk) Γ.Kc Λ.G FM.nk FM.wl.length wm +
      t * Λ.G * Γ.Kc * FM.nk + t * Λ.G * Γ.Kc + t * Λ.G + t + (FM.bs Λ t Γ.Kc Γ.ks).prod : ℕ) : ℤ)
        ≤ W)
    (hWmul : (((FM.bs Λ t Γ.Kc Γ.ks).prod * (j / nP / (FJ.bs Λ t Γ.Kc Γ.ks).prod) : ℕ) : ℤ) ≤ W)
    (hWpre : ((Γ.mpreN t (j / nP) a : ℕ) : ℤ) ≤ W)
    (KH : Sr2lnkrfdKH L nc om 2 W Γ FV FA Λ wm P t X M)
    (hM : t * Λ.G * Γ.Kc * 4 + Γ.Kc + Λ.G + 6 ≤ M)
    (hWJ : ((sr2lnkrtEdDwB (t * Λ.G * Γ.Kc * 1) Γ.Kc Λ.G 1 FJ.wl.length wm t
      (FJ.bs Λ t Γ.Kc Γ.ks).prod X : ℕ) : ℤ) ≤ W)
    (hWM : ((sr2lnkrexrB (t * Λ.G * Γ.Kc * 4) Γ.Kc Λ.G 4 FM.wl.length wm +
      t * Λ.G * Γ.Kc * 4 + t * Λ.G * Γ.Kc + t * Λ.G + t + (FM.bs Λ t Γ.Kc Γ.ks).prod +
        2 ^ wm : ℕ) : ℤ) ≤ W)
    (hfin : ((sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) 2) t
      (Γ.mpreN t (j / nP) a) (sr2lnkrfdGd Γ 2 t v a) : ℕ) : ℤ) ≤ W) :
    ∃ T, Sr2lnkrexG W S PB D ν
      (sr2lnkrfdMidE mo FM FJ FV FA Λ (sr2lnkrfdUL L nc 2) (sr2lnkrfdDN L nc)
        (sr2lnkrfW12Tab L nc om) (sr2lnkrfW12Meta L nc)) env
      (sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) 2) t
        (Γ.mpreN t (j / nP) a) (sr2lnkrfdGd Γ 2 t v a)) T ∧
      T ≤ sr2lnkrfdMidT (sr2lnkrfdUL L nc 2) (sr2lnkrfdDN L nc) (sr2lnkrfW12Tab L nc om)
        (sr2lnkrfW12Meta L nc) (t * Λ.G * Γ.Kc) X (FV.bs Λ t Γ.Kc Γ.ks).prod
        (FA.bs Λ t Γ.Kc Γ.ks).prod FV.wl.length FA.wl.length wm
        (sr2lnkrfdMcT (t * Λ.G * Γ.Kc) FM.wl.length FJ.wl.length FA.wl.length wm X
          (FJ.bs Λ t Γ.Kc Γ.ks).prod (FA.bs Λ t Γ.Kc Γ.ks).prod)
        (sr2lnkrtEdSgPVT (t * Λ.G * Γ.Kc * FM.nk) FM.wl.length wm)
        (sr2lnkrtEdSgPVT (t * Λ.G * Γ.Kc * FJ.nk) FJ.wl.length wm)
        (sr2lnkrexmLdT j nP) (sr2lnkrexmLdT (j / nP) (FJ.bs Λ t Γ.Kc Γ.ks).prod) := by
  classical
  have H14 := sr2lnkrfWr_HP HP hlP hlt hlK hks kS Kc0 ksle hl
  set e14 := env ++ [P, t, Γ.Kc, FR, nT, nF, nB] with he14
  have l14 : e14.length = 14 := by simp [he14, hl]
  have up : ∀ {e : List ℕ} (xs : List ℕ) {k y : ℕ}, k < e.length ∧ e.getD k 0 = y →
      k < (e ++ xs).length ∧ (e ++ xs).getD k 0 = y := fun xs k y h => ⟨by simp; omega, by rw [sr2lnkrexm_getD_left _ h.1]; exact h.2⟩
  have last : ∀ (e : List ℕ) (x : ℕ) {n : ℕ}, e.length = n →
      n < (e ++ [x]).length ∧ (e ++ [x]).getD n 0 = x :=
    fun e x n h => ⟨by simp [h], sr2lnkrexr_getD_last _ _ _ h.symm⟩
  have v5 : 5 < e14.length ∧ e14.getD 5 0 = C := ⟨by omega, by
    rw [he14, sr2lnkrexm_getD_left _ (by omega), hC]⟩
  have v4 : 4 < e14.length ∧ e14.getD 4 0 = j := ⟨by omega, by
    rw [he14, sr2lnkrexm_getD_left _ (by omega), vj]⟩
  have v3 : 3 < e14.length ∧ e14.getD 3 0 = v := ⟨by omega, by
    rw [he14, sr2lnkrexm_getD_left _ (by omega), vv]⟩
  have gPOOL := sr2lnkrtEdRx_cx (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e14)
    (k := 8) v5.1 v5.2 hC8S hC8o hC8 hWPOOL HP.SW
  have gj := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e14) v4.1 v4.2 hWj
  have gA := ldv (add gPOOL gj hWPj) hPj hPo ha hWa
  set e15 := e14 ++ [a] with he15
  have l15 : e15.length = 15 := by simp [he15, l14]
  have v4' := up [a] v4
  have v5' := up [a] v5
  have gj' := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e15) v4'.1 v4'.2 hWj
  have gnP := sr2lnkrtEdRx_cx (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e15 ++ [j])
    (k := 9) (up [j] v5').1 (up [j] v5').2 hC9S hC9o hC9 hWnP HP.SW
  have gx := ldiv l15 gj' gnP hnP hLd1
  set e16 := e15 ++ [j / nP] with he16
  have l16 : e16.length = 16 := by simp [he16, l15]
  have H16 : Sr2lnkrexrH Λ W S PB D ν e16 P t Γ.Kc Γ.ks := (H14.app [a]).app [j / nP]
  have x15 : 15 < 16 ∧ e16.getD 15 0 = j / nP := by
    have := last e15 (j / nP) l15
    exact ⟨by omega, this.2⟩
  have a14 : 14 < 16 ∧ e16.getD 14 0 = a := by
    have := up [j / nP] (last e14 a l14)
    exact ⟨by omega, this.2⟩
  have gMc := sr2lnkrfd_mc (Γ := Γ) HM HJ HA H16 (ℓ := 16) (lx := 15) (la := 14) (x := j / nP)
    (a := a) (X := X) (M := M) l16 x15 a14 hxX haX KH.hMW hM hWJ KH.hWA hWM
  have gPM := sr2lnkrtEdSg_pv (F := FM) (ℓ := 16) H16 l16 HM.mE hWM'
  have gPJ := sr2lnkrtEdSg_pv (F := FJ) (ℓ := 17) (H16.app [j / nP]) (by simp [l16]) HJ.mE hWJ'
  have gv15 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e16) (by omega) x15.2
    (le_trans (by exact_mod_cast Nat.div_le_self j nP) hWj)
  have hpvJ : 1 ≤ (FJ.bs Λ t Γ.Kc Γ.ks).prod :=
    List.prod_pos (fun x hx => sr2lnkrexe_bs_one (F := FJ) (Λ := Λ) t Γ.Kc Γ.ks x hx)
  have gdiv := ldiv l16 gv15 gPJ hpvJ hLd2
  have gmul := mul gPM gdiv hWmul
  have hmeq : Γ.mpreEnc t (j / nP) a + (FM.bs Λ t Γ.Kc Γ.ks).prod *
      (j / nP / (FJ.bs Λ t Γ.Kc Γ.ks).prod) = Γ.mpreN t (j / nP) a := by
    unfold Sr2lnklGeo.mpreN Sr2lnklGeo.PM Sr2lnklGeo.PJ
    rw [HM.bs t, HJ.bs t]; rfl
  have gz := add gMc gmul (by rw [hmeq]; exact hWpre)
  rw [hmeq] at gz
  have gk := sr2lnkrfd_kind (hcap := hcap) (om := om) (η := η) (N := N) (es := es) (κ := 2)
    (by norm_num) hΓ HV HA H16 (ℓ := 16) (lv := 3) (la := 14) l16 (by have := up [j / nP] (up [a] v3); exact ⟨by omega, this.2⟩) a14
    hvX haX KH.hMW KH.hMb KH.hUL KH.hDN KH.hWt KH.hMe KH.hWV KH.hWA gz KH.hULpos hfin KH.hmW
    KH.hn KH.htW KH.hGW KH.hKW
  have g2 := lett gx gk
  have g1 := lett gA g2
  have g0 := sr2lnkrfWr_pre HP hl hC g1
  refine ⟨_, g0, ?_⟩
  unfold sr2lnkrfdMidT sr2lnkrfdKT
  have := gmul.2.2
  have := gdiv.2.2
  have := gPM.2.2
  omega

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
# `sr2lnkra_fr_done`: the ROW and MID table hypotheses (`ModSr2LayNestedKindRamFrDoneTr`)

Prefix `sr2lnkrfd`. **`sr2lnkrfd_vR`**, **`sr2lnkrfd_vM`**: `Sr2lnkrfWrDrV` instances of the ROW and
MID tables, from `sr2lnkrfd_row`/`sr2lnkrfd_mid` (model: `sr2lnkrfd_vC`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The time of the ROW expression (uniform in `(v, a)`). -/
noncomputable def sr2lnkrfdRowTm (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (t Kc : ℕ) (ks : ℕ → ℕ) (X : ℕ) : ℕ :=
  sr2lnkrfdKT (sr2lnkrfdUL L nc 1) (sr2lnkrfdDN L nc)
    (sr2lnkrfW12Tab L nc om) (sr2lnkrfW12Meta L nc) (t * (sr2lnkreΛ L).G * Kc) X
    ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod
    ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod (sr2lnkreFV L nc).wl.length
    (sr2lnkreFA L nc).wl.length (sr2lnkrfdWm L nc)
    (sr2lnkrfWrRpT (t * (sr2lnkreΛ L).G * Kc) (sr2lnkrfdFR L nc).wl.length
      (sr2lnkreFV L nc).wl.length (sr2lnkreFA L nc).wl.length (sr2lnkrfdWm L nc) X
      ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod
      ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod) + 600


theorem sr2lnkrfdMidT_mono (UL DN Wt Me : List ℕ) (m X prV prA lV lA wm tMc tPM tPJ tL1 tL2 tL1' tL2' : ℕ)
    (h1 : tL1 ≤ tL1') (h2 : tL2 ≤ tL2') :
    sr2lnkrfdMidT UL DN Wt Me m X prV prA lV lA wm tMc tPM tPJ tL1 tL2 ≤
      sr2lnkrfdMidT UL DN Wt Me m X prV prA lV lA wm tMc tPM tPJ tL1' tL2' := by
  unfold sr2lnkrfdMidT sr2lnkrfdKT
  omega

section Tr

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
  (hX : Sr2lnkrbXOk L.nb nX ssX) {N : ℕ} {es : List ℕ} (hdom : S0.dom (es.map (srExchRate N)))

include hη hX hdom

set_option maxHeartbeats 16000000 in
/-- **The ROW table hypothesis.** -/
theorem sr2lnkrfd_vR {W : ℤ} {S PB D : ℕ} {μ : ℕ → ℤ} {PHI P FR POOL nP numJ numR nPv OUT : ℕ}
    (hF : Sr2lnkrfdMF μ PHI P FR POOL nP numJ numR nPv OUT (sr2lnkrfPar L nc η nX ssX N es))
    (hPB : PHI + 14 ≤ PB) (hP : PB + D ≤ P) {M X : ℕ}
    (SW : (S : ℤ) ≤ W) (MW : (M : ℤ) ≤ W) (SM : S ≤ M)
    (CS : PHI + 7 < S) (PS : P + (sr2lnkrmM L.nb + 14) < S) (FRS : FR < S)
    (bd : sr2lnksT L nc η N es + (sr2lnkreΓ hk hL nc om η N es).Kc +
        (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) +
        (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es) +
        (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) ≤ M)
    (kS : P + (sr2lnkrmM L.nb + 32) + L.nb ≤ S) (Kc0 : 0 < (sr2lnkreΓ hk hL nc om η N es).Kc)
    (hvX : numR ≤ X) (haX : nPv ≤ X)
    (KH : Sr2lnkrfdKH L nc om 1 W (sr2lnkreΓ hk hL nc om η N es) (sr2lnkreFV L nc) (sr2lnkreFA L nc)
      (sr2lnkreΛ L) (sr2lnkrfdWm L nc) P (sr2lnksT L nc η N es) X M)
    (hM : sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * 2 +
      (sr2lnkreΓ hk hL nc om η N es).Kc + L.nb + 4 ≤ M)
    (hWR : ((sr2lnkrexrB (sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * 2)
      (sr2lnkreΓ hk hL nc om η N es).Kc L.nb 2 (sr2lnkrfdFR L nc).wl.length (sr2lnkrfdWm L nc) +
      sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * 2 +
      sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc +
      sr2lnksT L nc η N es * L.nb + sr2lnksT L nc η N es +
      ((sr2lnkrfdFR L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
        (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod +
      2 ^ sr2lnkrfdWm L nc : ℕ) : ℤ) ≤ W)
    (hfin : ∀ v < numR, ∀ a < nPv,
      ((sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) 1) (sr2lnksT L nc η N es)
      ((sr2lnkreΓ hk hL nc om η N es).rpreN (sr2lnksT L nc η N es) v a)
      (sr2lnkrfdGd (sr2lnkreΓ hk hL nc om η N es) 1 (sr2lnksT L nc η N es) v a) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrfWrDrV W S OUT PHI PB D μ
      (sr2lnkrfdRowE (sr2lnkrmM L.nb) (sr2lnkrfdFR L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc)
        (sr2lnkreΛ L) (sr2lnkrfdUL L nc 1) (sr2lnkrfdDN L nc) (sr2lnkrfW12Tab L nc om)
        (sr2lnkrfW12Meta L nc))
      numR nPv
      (fun v a => sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) 1)
        (sr2lnksT L nc η N es) ((sr2lnkreΓ hk hL nc om η N es).rpreN (sr2lnksT L nc η N es) v a)
        (sr2lnkrfdGd (sr2lnkreΓ hk hL nc om η N es) 1 (sr2lnksT L nc η N es) v a))
      (sr2lnkrfdRowTm L nc om (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks X) := by
  intro ν hν l₁ h₁ l₂ h₂
  have hF' := hF.rd hν hPB hP
  have HP := sr2lnkrfd_PH hk hL nc om hη hX hdom hF'.seg SW MW SM hF'.c6 hF'.c7 CS PS
    (fun k hk' => Or.inl (by omega)) hP FRS bd
  have ksle := (sr2lnkreΓ hk hL nc om η N es).ks_le
  exact Sr2lnkrexG.sr2lnkrfd_row (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (hcap := sr2lnkp_caps hk hL nc) (om := om) (hΓ := rfl)
    (sr2lnkrfdFR_H hk hL nc om η N es) (sr2lnkrfdFV_H hk hL nc om η N es)
    (sr2lnkrfdFA_H hk hL nc om η N es) HP (by rfl) (by rfl) (by rfl)
    (fun g hg => by
      have := sr2lnkrfd_ks hk hL nc om hη hX hdom hF'.seg hg
      simpa [sr2lnkreΛ, Nat.add_assoc] using this)
    kS Kc0 (fun g _ => ksle g)
    (env := [0, 0, 0, l₁, l₂, PHI, PB]) (v := l₁) (a := l₂) (X := X) rfl rfl rfl rfl
    (by omega) (by omega) KH hM hWR (hfin l₁ h₁ l₂ h₂)

omit hη hX hdom in
/-- The time of the MID expression (uniform in `(v, j)`). -/
noncomputable def sr2lnkrfdMidTm (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (t Kc : ℕ)
    (ks : ℕ → ℕ) (X numJ nP : ℕ) : ℕ :=
  sr2lnkrfdMidT (sr2lnkrfdUL L nc 2) (sr2lnkrfdDN L nc) (sr2lnkrfW12Tab L nc om)
    (sr2lnkrfW12Meta L nc) (t * (sr2lnkreΛ L).G * Kc) X
    ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod
    ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod (sr2lnkreFV L nc).wl.length
    (sr2lnkreFA L nc).wl.length (sr2lnkrfdWm L nc)
    (sr2lnkrfdMcT (t * (sr2lnkreΛ L).G * Kc) (sr2lnkrfdFM L nc).wl.length
      (sr2lnkrfdFJ L nc).wl.length (sr2lnkreFA L nc).wl.length (sr2lnkrfdWm L nc) X
      ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) t Kc ks).prod
      ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod)
    (sr2lnkrtEdSgPVT (t * (sr2lnkreΛ L).G * Kc * (sr2lnkrfdFM L nc).nk)
      (sr2lnkrfdFM L nc).wl.length (sr2lnkrfdWm L nc))
    (sr2lnkrtEdSgPVT (t * (sr2lnkreΛ L).G * Kc * (sr2lnkrfdFJ L nc).nk)
      (sr2lnkrfdFJ L nc).wl.length (sr2lnkrfdWm L nc))
    (sr2lnkrexmLdT numJ nP)
    (sr2lnkrexmLdT (numJ / nP) ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) t Kc ks).prod)

set_option maxHeartbeats 16000000 in
/-- **The MID table hypothesis.** `aOf j` is the pool word `μ (POOL + j)`. -/
theorem sr2lnkrfd_vM {W : ℤ} {S PB D : ℕ} {μ : ℕ → ℤ} {PHI P FR POOL nP numJ numR nPv OUT : ℕ}
    (hF : Sr2lnkrfdMF μ PHI P FR POOL nP numJ numR nPv OUT (sr2lnkrfPar L nc η nX ssX N es))
    (hPB : PHI + 14 ≤ PB) (hP : PB + D ≤ P) {M X : ℕ}
    (SW : (S : ℤ) ≤ W) (MW : (M : ℤ) ≤ W) (SM : S ≤ M)
    (CS : PHI + 13 < S) (PS : P + (sr2lnkrmM L.nb + 14) < S) (FRS : FR < S)
    (bd : sr2lnksT L nc η N es + (sr2lnkreΓ hk hL nc om η N es).Kc +
        (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) +
        (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es) +
        (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) ≤ M)
    (kS : P + (sr2lnkrmM L.nb + 32) + L.nb ≤ S) (Kc0 : 0 < (sr2lnkreΓ hk hL nc om η N es).Kc)
    (hvX : numR ≤ X) (hnP : 1 ≤ nP) (hPO : POOL + numJ ≤ OUT) (hOP : OUT ≤ PHI)
    (hPS : POOL + numJ ≤ S) (aOf : ℕ → ℕ) (hPool : ∀ j < numJ, μ (POOL + j) = (aOf j : ℤ))
    (haX : ∀ j < numJ, aOf j ≤ X) (hjX : numJ ≤ X)
    (hWPOOL : ((POOL + numJ : ℕ) : ℤ) ≤ W) (hWj : (numJ : ℤ) ≤ W)
    (hWa : ∀ j < numJ, ((aOf j : ℕ) : ℤ) ≤ W) (hWnP : (nP : ℤ) ≤ W)
    (hLd1 : ((16 * (numJ + nP + 2) : ℕ) : ℤ) ≤ W)
    (hLd2 : ((16 * (numJ / nP + ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod + 2) : ℕ) : ℤ) ≤ W)
    (hWJ' : ((sr2lnkrexrB (sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * (sr2lnkrfdFJ L nc).nk)
      (sr2lnkreΓ hk hL nc om η N es).Kc L.nb (sr2lnkrfdFJ L nc).nk (sr2lnkrfdFJ L nc).wl.length
      (sr2lnkrfdWm L nc) +
      sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * (sr2lnkrfdFJ L nc).nk +
      sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc +
      sr2lnksT L nc η N es * L.nb + sr2lnksT L nc η N es +
      ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
        (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod : ℕ) : ℤ) ≤ W)
    (hWM' : ((sr2lnkrexrB (sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * (sr2lnkrfdFM L nc).nk)
      (sr2lnkreΓ hk hL nc om η N es).Kc L.nb (sr2lnkrfdFM L nc).nk (sr2lnkrfdFM L nc).wl.length
      (sr2lnkrfdWm L nc) +
      sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * (sr2lnkrfdFM L nc).nk +
      sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc +
      sr2lnksT L nc η N es * L.nb + sr2lnksT L nc η N es +
      ((sr2lnkrfdFM L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
        (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod : ℕ) : ℤ) ≤ W)
    (hWmul : ∀ j < numJ, ((((sr2lnkrfdFM L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod *
      (j / nP / ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod) : ℕ) : ℤ) ≤ W)
    (hWpre : ∀ j < numJ, (((sr2lnkreΓ hk hL nc om η N es).mpreN (sr2lnksT L nc η N es) (j / nP)
      (aOf j) : ℕ) : ℤ) ≤ W)
    (KH : Sr2lnkrfdKH L nc om 2 W (sr2lnkreΓ hk hL nc om η N es) (sr2lnkreFV L nc) (sr2lnkreFA L nc)
      (sr2lnkreΛ L) (sr2lnkrfdWm L nc) P (sr2lnksT L nc η N es) X M)
    (hM : sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * 4 +
      (sr2lnkreΓ hk hL nc om η N es).Kc + L.nb + 6 ≤ M)
    (hWJ : ((sr2lnkrtEdDwB (sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * 1)
      (sr2lnkreΓ hk hL nc om η N es).Kc L.nb 1 (sr2lnkrfdFJ L nc).wl.length (sr2lnkrfdWm L nc)
      (sr2lnksT L nc η N es)
      ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
        (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod X : ℕ) : ℤ) ≤ W)
    (hWM : ((sr2lnkrexrB (sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * 4)
      (sr2lnkreΓ hk hL nc om η N es).Kc L.nb 4 (sr2lnkrfdFM L nc).wl.length (sr2lnkrfdWm L nc) +
      sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * 4 +
      sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc +
      sr2lnksT L nc η N es * L.nb + sr2lnksT L nc η N es +
      ((sr2lnkrfdFM L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
        (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod +
      2 ^ sr2lnkrfdWm L nc : ℕ) : ℤ) ≤ W)
    (hfin : ∀ v < numR, ∀ j < numJ,
      ((sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) 2) (sr2lnksT L nc η N es)
      ((sr2lnkreΓ hk hL nc om η N es).mpreN (sr2lnksT L nc η N es) (j / nP) (aOf j))
      (sr2lnkrfdGd (sr2lnkreΓ hk hL nc om η N es) 2 (sr2lnksT L nc η N es) v (aOf j)) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrfWrDrV W S OUT PHI PB D μ
      (sr2lnkrfdMidE (sr2lnkrmM L.nb) (sr2lnkrfdFM L nc) (sr2lnkrfdFJ L nc) (sr2lnkreFV L nc)
        (sr2lnkreFA L nc) (sr2lnkreΛ L) (sr2lnkrfdUL L nc 2) (sr2lnkrfdDN L nc)
        (sr2lnkrfW12Tab L nc om) (sr2lnkrfW12Meta L nc))
      numR numJ
      (fun v j => sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) 2)
        (sr2lnksT L nc η N es) ((sr2lnkreΓ hk hL nc om η N es).mpreN (sr2lnksT L nc η N es) (j / nP)
          (aOf j)) (sr2lnkrfdGd (sr2lnkreΓ hk hL nc om η N es) 2 (sr2lnksT L nc η N es) v (aOf j)))
      (sr2lnkrfdMidTm L nc om (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks X numJ nP) := by
  intro ν hν l₁ h₁ l₂ h₂
  have hF' := hF.rd hν hPB hP
  have HP := sr2lnkrfd_PH hk hL nc om hη hX hdom hF'.seg SW MW SM hF'.c6 hF'.c7 (by omega) PS
    (fun k hk' => Or.inl (by omega)) hP FRS bd
  have ksle := (sr2lnkreΓ hk hL nc om η N es).ks_le
  have hνa : ν (POOL + l₂) = (aOf l₂ : ℤ) := by
    rw [hν.1 _ (by omega)]; exact hPool l₂ h₂
  have hW1 : ∀ x : ℕ, x ≤ POOL + numJ → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hWPOOL
  obtain ⟨T, hg, hT⟩ := Sr2lnkrexG.sr2lnkrfd_mid (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (hcap := sr2lnkp_caps hk hL nc) (om := om) (hΓ := rfl)
    (sr2lnkrfdFM_H hk hL nc om η N es) (sr2lnkrfdFJ_H hk hL nc om η N es)
    (sr2lnkrfdFV_H hk hL nc om η N es) (sr2lnkrfdFA_H hk hL nc om η N es) HP (by rfl) (by rfl)
    (by rfl)
    (fun g hg => by
      have := sr2lnkrfd_ks hk hL nc om hη hX hdom hF'.seg hg
      simpa [sr2lnkreΛ, Nat.add_assoc] using this)
    kS Kc0 (fun g _ => ksle g)
    (env := [0, 0, 0, l₁, l₂, PHI, PB]) (v := l₁) (j := l₂) (X := X) (POOL := POOL) (nP := nP)
    (a := aOf l₂) rfl rfl rfl rfl
    hF'.c8 (by omega) (Or.inl (by omega)) hF'.c9 (by omega) (Or.inl (by omega)) hnP
    (by omega) (Or.inl (by omega)) hνa (by omega) (haX l₂ h₂)
    (le_trans (Nat.div_le_self _ _) (by omega)) (hW1 POOL (by omega)) (hW1 l₂ (by omega))
    (hW1 _ (by omega)) (hWa l₂ h₂) hWnP
    (le_trans (by exact_mod_cast (by omega : 16 * (l₂ + nP + 2) ≤ 16 * (numJ + nP + 2))) hLd1)
    (le_trans (by exact_mod_cast (by
      have := Nat.div_le_div_right (c := nP) (show l₂ ≤ numJ by omega)
      omega : 16 * (l₂ / nP + ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod + 2) ≤
      16 * (numJ / nP + ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod + 2))) hLd2)
    hWJ' hWM' (hWmul l₂ h₂) (hWpre l₂ h₂) KH hM hWJ hWM (hfin l₁ h₁ l₂ h₂)
  have hl1 : sr2lnkrexmLdT l₂ nP ≤ sr2lnkrexmLdT numJ nP :=
    sr2lnkrexm_ldT_mono (by omega) le_rfl
  have hl2 : sr2lnkrexmLdT (l₂ / nP) ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤
      sr2lnkrexmLdT (numJ / nP) ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod :=
    sr2lnkrexm_ldT_mono (Nat.div_le_div_right (by omega)) le_rfl
  have hle : T ≤ sr2lnkrfdMidTm L nc om (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks X numJ nP := by
    exact le_trans hT (sr2lnkrfdMidT_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl1 hl2)
  exact hg.mono hle

end Tr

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
# `sr2lnkra_fr_done`: the staged donor word (`ModSr2LayNestedKindRamFrDoneW5`)

Prefix `sr2lnkrfd`. **`sr2lnkrfd_hw5`**: for the instance, the donor word `sr2lnkrtEdW5V` (with the
frame digits `dig φ`) is the table entry `Γ.nktRd (Γ.nktBit (Z.fp t φ) t v a) …`; the hypothesis
`hw5` of `sr2lnkrfd_bin`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section W5

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

set_option maxHeartbeats 8000000 in
theorem sr2lnkrfd_hw5 {t Kc nT nF nB : ℕ} {ks dg : ℕ → ℕ} {rad : ℕ}
    (ht : t = sr2lnksT L nc η N es) (hKc : Kc = (sr2lnkreΓ hk hL nc om η N es).Kc)
    (hnT : nT = (sr2lnkreZ hk hL nc om η N es).nTag t)
    (hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam t)
    (hnB : nB = (sr2lnkreZ hk hL nc om η N es).nBlk t)
    (hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks)
    (φ : Fin ((sr2lnkreZ hk hL nc om η N es).nd t) → Fin rad)
    (hdg : ∀ i, dg i = Sr2lnkdSplit.dig φ i) (v a : ℕ) {β k : ℕ} (hβ : β < nB) (hk3 : k < 3) :
    sr2lnkrtEdW5V (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
      ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks) ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks)
      (sr2lnkreΛ L).G Kc (sr2lnkreFV L nc).nk (sr2lnkreFA L nc).nk ks dg nT nF nB v a
      (sr2lnkrtEdSvTx (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkreΛ L) t Kc ks a)
      (sr2lnkrtEdSvFx (sr2lnkreFF L nc) (sr2lnkreFA L nc) (sr2lnkreHY L nc) (sr2lnkreΛ L) t Kc ks a)
      β k =
    (sr2lnkreΓ hk hL nc om η N es).nktRd
      ((sr2lnkreΓ hk hL nc om η N es).nktBit ((sr2lnkreZ hk hL nc om η N es).fp t φ) t v a)
      (β / Kc / L.nb) (β / Kc % L.nb) (β % Kc) k := by
  have hGe : sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) = L.nb :=
    sr2lnks_G _ _ _ _ _ _
  have hbV : (sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks =
      sr2lnklBs t L.nb Kc 2 (sr2lnkreΓ hk hL nc om η N es).rV := by
    subst hKc hks
    rw [(sr2lnkrfdFV_H hk hL nc om η N es).bs t, hGe]; rfl
  have hbA : (sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks =
      sr2lnklBs t L.nb Kc 5 (sr2lnkreΓ hk hL nc om η N es).rA := by
    subst hKc hks
    rw [(sr2lnkrfdFA_H hk hL nc om η N es).bs t, hGe]; rfl
  have hA' : (sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks =
      sr2lnkrtEdStBA (Γ := sr2lnkreΓ hk hL nc om η N es) t := by
    rw [hbA, hKc]; unfold sr2lnkrtEdStBA; rw [hGe]
  have hbT := sr2lnkre_FT_bs (hk := hk) (hL := hL) nc om η N es t
  have hbF := sr2lnkre_FF_bs (hk := hk) (hL := hL) nc om η N es t
  subst hKc hks
  have htx : sr2lnkrtEdSvTx (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkreΛ L) t
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks a =
      (sr2lnkreZ hk hL nc om η N es).tagIx t a :=
    sr2lnkrtTuNx_tx_eq (sr2lnkreZ hk hL nc om η N es) t (by rw [hbT, hGe]) hA' a
  have hfx : sr2lnkrtEdSvFx (sr2lnkreFF L nc) (sr2lnkreFA L nc) (sr2lnkreHY L nc) (sr2lnkreΛ L) t
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks a =
      (sr2lnkreZ hk hL nc om η N es).famIx t a :=
    sr2lnkrtTuNx_fx_eq (sr2lnkreZ hk hL nc om η N es) t rfl (by rw [sr2lnkre_G nc η N es]) hbF hA'
      (fun g hg => by
        have hg' : g < L.nb := by rw [← hGe]; exact hg
        have h0 := sr2lnkreHY_get (L := L) (nc := nc) hg' (q := 0) (by norm_num)
        have h1 := sr2lnkreHY_get (L := L) (nc := nc) hg' (q := 1) (by norm_num)
        simp only [Nat.add_zero, if_true, one_ne_zero, if_false] at h0 h1
        exact ⟨h0, h1⟩) a
  rw [htx, hfx]
  subst hnT hnF hnB
  exact sr2lnkrtEdW5_eq (hcap := sr2lnkp_caps hk hL nc) (om := om) (η := η) (N := N) (es := es) t φ
    rfl rfl hbV hbA (fun g hg => (sr2lnkreWF_get (L := L) (nc := nc) hg))
    (fun g hg => (sr2lnkreWO_get (L := L) (nc := nc) hg)) (fun g hg => rfl) hdg rfl rfl rfl rfl rfl
    hβ hk3

end W5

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
# Nested kind RAM, frame writer: the outer code of the bin (`ModSr2LayNestedKindRamFrWrBn`)

Prefix `sr2lnkrfWr`.
* `sr2lnkrfWrBnVE …`: at flat index `i` (level `ℓ`), the donor word `sr2lnkrtEdW5E` at block
  `β = i / 2` and kind `k = 2 · (i % 2)` (`0` the fixed word, `2` the unused sources)
  (**`Sr2lnkrexG.sr2lnkrfWr_bnv`**).
* `sr2lnkrfWrBnEE … = sr2lnkrexeEnc FO Λ ℓ (sr2lnkrfWrBnVE …)`: **the outer code**
  `Γ.outerEnc fp t v a` (**`Sr2lnkrexG.sr2lnkrfWr_bne`**), given the donor word bridge
  (`sr2lnkrtEdW5_eq` on the instance) as hypothesis `hw5`; pure bridge `sr2lnkrfWr_outer_eq`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- The donor word of flat index `i` (level `ℓ`, environment length `ℓ + 1`). -/
def sr2lnkrfWrBnVE (Tab Meta WF WO : List ℕ) (FV FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (ℓ lFR lnT lnF lnB lv la ltx lfx : ℕ) : Sr2lnkrexE :=
  lett (Sr2lnkrexE.div (v ℓ) (c 2)) (lett (mul (c 2) (sr2lnkrexmMd (ℓ + 2) (v ℓ) (c 2)))
    (sr2lnkrtEdW5E Tab Meta WF WO FV FA Λ (ℓ + 3) lFR lnT lnF lnB lv la ltx lfx (ℓ + 1) (ℓ + 2)))

/-- **The outer code** (environment length `ℓ`). -/
def sr2lnkrfWrBnEE (Tab Meta WF WO : List ℕ) (FO FV FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (ℓ lFR lnT lnF lnB lv la ltx lfx : ℕ) : Sr2lnkrexE :=
  sr2lnkrexeEnc FO Λ ℓ (sr2lnkrfWrBnVE Tab Meta WF WO FV FA Λ ℓ lFR lnT lnF lnB lv la ltx lfx)

/-- The time of one donor word. -/
def sr2lnkrfWrBnVT (TW nB : ℕ) : ℕ := TW + 200 * nB + 600

section Bridge

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent}

/-- **The outer code value**, from the donor word bridge. -/
theorem sr2lnkrfWr_outer_eq {FO : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
    (HO : Sr2lnkrfWrFH Γ FO Λ ks 2 Γ.wO wm)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (t v a : ℕ)
    (w5 : ℕ → ℕ → ℕ)
    (hw5 : ∀ β < t * sr2lnklG ent * Γ.Kc, ∀ k < 3, w5 β k =
      Γ.nktRd (Γ.nktBit fp t v a) (β / Γ.Kc / sr2lnklG ent) (β / Γ.Kc % sr2lnklG ent)
        (β % Γ.Kc) k) :
    sr2itEncS (FO.bs Λ t Γ.Kc ks) (fun i => w5 (i / 2) (2 * (i % 2)) %
      (FO.bs Λ t Γ.Kc ks).getD i 1) = Γ.outerEnc fp t v a := by
  rw [HO.bs t]
  unfold Sr2lnklGeo.outerEnc sr2lnklEnc
  refine sr2itEncS_congr _ fun j hj => ?_
  rw [sr2lnkl_bs_len] at hj
  rw [sr2lnkl_bs_getD_pos _ hj]
  beta_reduce
  obtain ⟨hs, hg, hc, -, -⟩ := sr2lnkl_ix_surj hj
  have hβ : j / 2 < t * sr2lnklG ent * Γ.Kc := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]; exact hj
  have hk : 2 * (j % 2) < 3 := by omega
  rw [hw5 _ hβ _ hk, Γ.sr2lnkrtEdNb_rd fp hs hg hc hk]
  unfold Sr2lnklGeo.rO sr2lnklR
  by_cases hcs : j / 2 % Γ.Kc < Γ.ks (j / 2 / Γ.Kc % sr2lnklG ent)
  · simp only [hcs, ↓reduceIte]
    unfold Sr2lnklGeo.nktWord
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · simp [h]
    · simp [h]
  · simp only [hcs, ↓reduceIte, Nat.mod_one]

end Bridge

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 8000000 in
/-- **The donor word of a flat index.** -/
theorem sr2lnkrfWr_bnv {Tab Meta WF WO : List ℕ} {FV FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL}
    {env : List ℕ} {P t Kc : ℕ} {ks : ℕ → ℕ} {X wm M Dm Wm Rm : ℕ}
    (B : Sr2lnkrtEdW5B W Tab Meta WF WO FV FA Λ t Kc ks X wm M Dm Wm Rm)
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) (hSM : S ≤ M)
    {ℓ lFR lnT lnF lnB lv la ltx lfx : ℕ} (hℓ : env.length = ℓ)
    {FR nT nF nB vv a tx fx : ℕ} {dg : ℕ → ℕ}
    (vFR : lFR < ℓ ∧ env.getD lFR 0 = FR) (vnT : lnT < ℓ ∧ env.getD lnT 0 = nT)
    (vnF : lnF < ℓ ∧ env.getD lnF 0 = nF) (vnB : lnB < ℓ ∧ env.getD lnB 0 = nB)
    (vv' : lv < ℓ ∧ env.getD lv 0 = vv) (va : la < ℓ ∧ env.getD la 0 = a)
    (vtx : ltx < ℓ ∧ env.getD ltx 0 = tx) (vfx : lfx < ℓ ∧ env.getD lfx 0 = fx)
    (hnB : nB = t * Λ.G * Kc) (htx : tx < nT)
    (hfx : fx < nF) (hvX : vv ≤ X) (haX : a ≤ X) (hFR : FR + nB * (nT + nF) ≤ PB ∨ PB + D ≤ FR)
    (hFS : FR + nB * (nT + nF) ≤ S)
    (hdg : ∀ i < nB * (nT + nF), ν (FR + i) = (dg i : ℤ))
    (hdD : ∀ i < nB * (nT + nF), dg i ≤ Dm) (hb : nT + nF + 2 * nB ≤ M)
    {i : ℕ} (hi : i < nB * 2) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfWrBnVE Tab Meta WF WO FV FA Λ ℓ lFR lnT lnF lnB lv la ltx lfx)
      (env ++ [i])
      (sr2lnkrtEdW5V Tab Meta WF WO (FV.bs Λ t Kc ks) (FA.bs Λ t Kc ks) Λ.G Kc FV.nk FA.nk ks dg
        nT nF nB vv a tx fx (i / 2) (2 * (i % 2)))
      (sr2lnkrfWrBnVT (sr2lnkrtEdW5T (sr2lnkrtEdW5TF FV Λ t Kc ks X wm)
        (sr2lnkrtEdW5TF FA Λ t Kc ks X wm) WF.length WO.length wm
        (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) nB) nB) := by
  have hWn : ∀ x : ℕ, x ≤ M → (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) B.MW
  have up : ∀ {e : List ℕ} (xs : List ℕ) {k y : ℕ}, k < e.length ∧ e.getD k 0 = y →
      k < (e ++ xs).length ∧ (e ++ xs).getD k 0 = y := fun xs _ _ h => sr2lnkrtEdX_gl xs h.1 h.2
  have last : ∀ (e : List ℕ) (x : ℕ) {n : ℕ}, e.length = n →
      n < (e ++ [x]).length ∧ (e ++ [x]).getD n 0 = x :=
    fun e x n h => ⟨by simp [h], sr2lnkrexr_getD_last _ _ _ h.symm⟩
  have hβ : i / 2 < nB := by omega
  have l1 : (env ++ [i]).length = ℓ + 1 := by simp [hℓ]
  have vi := last env i hℓ
  have gβ := div (vat vi.1 vi.2 (hWn i (by omega)))
    (c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [i]) (n := 2)
      (hWn 2 (by omega))) (by norm_num) (hWn _ (by omega))
  set e2 := env ++ [i] ++ [i / 2] with he2
  have l2 : e2.length = ℓ + 2 := by simp [he2, hℓ]
  have vi2 := up [i / 2] vi
  have gm := md l2 (vat vi2.1 vi2.2 (hWn i (by omega)))
    (c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e2 ++ [i]) (n := 2)
      (hWn 2 (by omega))) (by norm_num) (hWn _ (by omega))
  have gk := mul (c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e2) (n := 2)
    (hWn 2 (by omega))) gm (hWn _ (by omega))
  set e3 := e2 ++ [2 * (i % 2)] with he3
  have l3 : e3.length = ℓ + 3 := by simp [he3, l2]
  have U : ∀ {k y : ℕ}, k < ℓ ∧ env.getD k 0 = y → k < ℓ + 3 ∧ e3.getD k 0 = y := fun h =>
    ⟨by omega, (up [2 * (i % 2)] (up [i / 2] (up [i] (hℓ ▸ h)))).2⟩
  have H3 : Sr2lnkrexrH Λ W S PB D ν e3 P t Kc ks := by
    have := H.app [i, i / 2, 2 * (i % 2)]
    simpa [he3, he2] using this
  have vβ : ℓ + 1 < ℓ + 3 ∧ e3.getD (ℓ + 1) 0 = i / 2 :=
    ⟨by omega, (up [2 * (i % 2)] (last (env ++ [i]) (i / 2) l1)).2⟩
  have vk : ℓ + 2 < ℓ + 3 ∧ e3.getD (ℓ + 2) 0 = 2 * (i % 2) := ⟨by omega, (last e2 _ l2).2⟩
  have g5 := sr2lnkrtEdW5 (lFR := lFR) (lnT := lnT) (lnF := lnF) (lnB := lnB) (lv := lv)
    (la := la) (ltx := ltx) (lfx := lfx) (lβ := ℓ + 1) (lk := ℓ + 2) (β := i / 2)
    (k := 2 * (i % 2)) B H3 hSM l3 (U vFR) (U vnT) (U vnF) (U vnB) (U vv') (U va) (U vtx)
    (U vfx) vβ vk hnB hβ (by omega) htx hfx hvX haX hFR hFS hdg hdD hb
  have hmono := sr2lnkrtEdW5T_mono (sr2lnkrtEdW5TF FV Λ t Kc ks X wm)
    (sr2lnkrtEdW5TF FA Λ t Kc ks X wm) WF.length WO.length wm
    (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) hβ.le
  have d1 := sr2lnkrexr_divs i 2
  refine (lett gβ (lett gk g5)).mono ?_
  unfold sr2lnkrfWrBnVT
  omega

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
# Nested kind RAM, frame writer: the outer bin (`ModSr2LayNestedKindRamFrWrBnO`)

Prefix `sr2lnkrfWr`.
* **`Sr2lnkrexG.sr2lnkrfWr_bne`**: `sr2lnkrfWrBnEE …` computes `Γ.outerEnc fp t v a`.
* `sr2lnkrfWrBnOvE FV Λ ℓ lv la lC oR`: the overflow `v / PV + (numR / PV + 1) · (a / PA)`
  (`numR = ν (C + oR)`, `PA = ν (P + 3)`; long divisions) (**`Sr2lnkrexG.sr2lnkrfWr_bnov`**).
* `sr2lnkrfWrBnOE … = add (BnEE …) (mul PO (BnOvE …))`: **the outer bin**
  `Γ.outerN fp t numR v a` (**`Sr2lnkrexG.sr2lnkrfWr_bno`**).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- The overflow `v / PV + (numR / PV + 1) · (a / PA)` (environment length `ℓ`). -/
def sr2lnkrfWrBnOvE (FV : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ℓ lv la lC oR : ℕ) : Sr2lnkrexE :=
  add (sr2lnkrexmLdiv ℓ (v lv) (sr2lnkrtEdSgPV FV Λ (ℓ + 1)))
    (mul (add (sr2lnkrexmLdiv ℓ (sr2lnkrtEdSgRd lC oR) (sr2lnkrtEdSgPV FV Λ (ℓ + 1))) (c 1))
      (sr2lnkrexmLdiv ℓ (v la) (sr2lnkrtEdSgRd Λ.lP 3)))

/-- **The outer bin** (environment length `ℓ`). -/
def sr2lnkrfWrBnOE (Tab Meta WF WO : List ℕ) (FO FV FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (ℓ lFR lnT lnF lnB lv la ltx lfx lC oR : ℕ) : Sr2lnkrexE :=
  add (sr2lnkrfWrBnEE Tab Meta WF WO FO FV FA Λ ℓ lFR lnT lnF lnB lv la ltx lfx)
    (mul (sr2lnkrtEdSgPV FO Λ ℓ) (sr2lnkrfWrBnOvE FV Λ ℓ lv la lC oR))

/-- The time of the overflow. -/
def sr2lnkrfWrBnOvT (TPV X PV PA : ℕ) : ℕ :=
  2 * TPV + 2 * sr2lnkrexmLdT X PV + sr2lnkrexmLdT X PA + 400

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 8000000 in
/-- **The outer code** `Γ.outerEnc fp t v a`. -/
theorem sr2lnkrfWr_bne {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent}
    {Tab Meta WF WO : List ℕ} {FO FV FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL}
    {env : List ℕ} {P t : ℕ} {ks : ℕ → ℕ} {X wm M Dm Wm Rm : ℕ}
    (HO : Sr2lnkrfWrFH Γ FO Λ ks 2 Γ.wO wm)
    (B : Sr2lnkrtEdW5B W Tab Meta WF WO FV FA Λ t Γ.Kc ks X wm M Dm Wm Rm)
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks) (hSM : S ≤ M)
    {ℓ lFR lnT lnF lnB lv la ltx lfx : ℕ} (hℓ : env.length = ℓ)
    {FR nT nF nB vv a tx fx : ℕ} {dg : ℕ → ℕ}
    (vFR : lFR < ℓ ∧ env.getD lFR 0 = FR) (vnT : lnT < ℓ ∧ env.getD lnT 0 = nT)
    (vnF : lnF < ℓ ∧ env.getD lnF 0 = nF) (vnB : lnB < ℓ ∧ env.getD lnB 0 = nB)
    (vv' : lv < ℓ ∧ env.getD lv 0 = vv) (va : la < ℓ ∧ env.getD la 0 = a)
    (vtx : ltx < ℓ ∧ env.getD ltx 0 = tx) (vfx : lfx < ℓ ∧ env.getD lfx 0 = fx)
    (hnB : nB = t * Λ.G * Γ.Kc) (htx : tx < nT)
    (hfx : fx < nF) (hvX : vv ≤ X) (haX : a ≤ X) (hFR : FR + nB * (nT + nF) ≤ PB ∨ PB + D ≤ FR)
    (hFS : FR + nB * (nT + nF) ≤ S)
    (hdg : ∀ i < nB * (nT + nF), ν (FR + i) = (dg i : ℤ))
    (hdD : ∀ i < nB * (nT + nF), dg i ≤ Dm) (hb : nT + nF + 2 * nB ≤ M)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    (hw5 : ∀ β < t * sr2lnklG ent * Γ.Kc, ∀ k < 3,
      sr2lnkrtEdW5V Tab Meta WF WO (FV.bs Λ t Γ.Kc ks) (FA.bs Λ t Γ.Kc ks) Λ.G Γ.Kc FV.nk FA.nk
        ks dg nT nF nB vv a tx fx β k =
      Γ.nktRd (Γ.nktBit fp t vv a) (β / Γ.Kc / sr2lnklG ent) (β / Γ.Kc % sr2lnklG ent)
        (β % Γ.Kc) k)
    {V : ℕ} (hV : ∀ g < sr2lnklG ent, ∀ k < 3, 2 ^ Γ.nktWd g k ≤ V)
    (hWO : ((sr2lnkrexrB (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G 2 FO.wl.length wm +
      t * Λ.G * Γ.Kc * 2 + t * Λ.G * Γ.Kc + t * Λ.G + t + (FO.bs Λ t Γ.Kc ks).prod + V : ℕ) : ℤ)
        ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfWrBnEE Tab Meta WF WO FO FV FA Λ ℓ lFR lnT lnF lnB lv la ltx lfx)
      env (Γ.outerEnc fp t vv a)
      (sr2lnkrexeTE (nB * 2) FO.wl.length wm V
        (sr2lnkrfWrBnVT (sr2lnkrtEdW5T (sr2lnkrtEdW5TF FV Λ t Γ.Kc ks X wm)
          (sr2lnkrtEdW5TF FA Λ t Γ.Kc ks X wm) WF.length WO.length wm
          (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) nB) nB)) := by
  have nO := HO.nkE
  have hG := HO.G
  have hv : ∀ i < t * Λ.G * Γ.Kc * FO.nk, Sr2lnkrexG W S PB D ν
      (sr2lnkrfWrBnVE Tab Meta WF WO FV FA Λ ℓ lFR lnT lnF lnB lv la ltx lfx) (env ++ [i])
      (sr2lnkrtEdW5V Tab Meta WF WO (FV.bs Λ t Γ.Kc ks) (FA.bs Λ t Γ.Kc ks) Λ.G Γ.Kc FV.nk FA.nk
        ks dg nT nF nB vv a tx fx (i / 2) (2 * (i % 2)))
      (sr2lnkrfWrBnVT (sr2lnkrtEdW5T (sr2lnkrtEdW5TF FV Λ t Γ.Kc ks X wm)
        (sr2lnkrtEdW5TF FA Λ t Γ.Kc ks X wm) WF.length WO.length wm
        (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) nB) nB) := fun i hi =>
    sr2lnkrfWr_bnv B H hSM hℓ vFR vnT vnF vnB vv' va vtx vfx hnB htx hfx hvX haX hFR hFS hdg
      hdD hb (by rw [hnB]; rw [nO] at hi; exact hi)
  have hvV : ∀ i < t * Λ.G * Γ.Kc * FO.nk,
      sr2lnkrtEdW5V Tab Meta WF WO (FV.bs Λ t Γ.Kc ks) (FA.bs Λ t Γ.Kc ks) Λ.G Γ.Kc FV.nk FA.nk
        ks dg nT nF nB vv a tx fx (i / 2) (2 * (i % 2)) ≤ V := fun i hi => by
    rw [nO, hG] at hi
    have hβ : i / 2 < t * sr2lnklG ent * Γ.Kc := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; exact hi
    have hK0 : 0 < Γ.Kc := H.Kc0
    have hg : i / 2 / Γ.Kc % sr2lnklG ent < sr2lnklG ent :=
      Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by rw [h] at hi; simp at hi)
    rw [hw5 _ hβ _ (by omega)]
    exact le_trans (Γ.sr2lnkrtEdNb_rd_lt _ _ _ _ _).le (hV _ hg _ (by omega))
  have h := rEnc (F := FO) H hℓ hv hvV HO.mE (by rw [nO]; exact hWO)
  rw [sr2lnkrfWr_outer_eq HO fp t vv a _ hw5] at h
  refine h.mono ?_
  rw [nO, hnB]

set_option maxHeartbeats 8000000 in
/-- **The overflow** `v / PV + (numR / PV + 1) · (a / PA)`. -/
theorem sr2lnkrfWr_bnov {FV : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {env : List ℕ} {P t Kc : ℕ}
    {ks : ℕ → ℕ} (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {ℓ lv la lC oR vv a C numR PA X
      wm : ℕ}
    (hℓ : env.length = ℓ) (vv' : lv < ℓ ∧ env.getD lv 0 = vv) (va : la < ℓ ∧ env.getD la 0 = a)
    (vC : lC < ℓ ∧ env.getD lC 0 = C) (hCS : C + oR < S)
    (hCo : C + oR < PB ∨ PB + D ≤ C + oR) (hCR : ν (C + oR) = numR)
    (hPA : ν (P + 3) = PA) (hP3 : P + 3 < S) (PA1 : 1 ≤ PA)
    (hvX : vv ≤ X) (haX : a ≤ X) (hRX : numR ≤ X) (hwV : ∀ y ∈ FV.wl, y ≤ wm)
    (WPV : ((sr2lnkrexrB (t * Λ.G * Kc * FV.nk) Kc Λ.G FV.nk FV.wl.length wm +
      t * Λ.G * Kc * FV.nk + t * Λ.G * Kc + t * Λ.G + t + (FV.bs Λ t Kc ks).prod : ℕ) : ℤ) ≤ W)
    (WLd : ((16 * (X + (FV.bs Λ t Kc ks).prod + PA + 2) : ℕ) : ℤ) ≤ W)
    (hWv : ((vv / (FV.bs Λ t Kc ks).prod + (numR / (FV.bs Λ t Kc ks).prod + 1) * (a / PA) : ℕ) :
      ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfWrBnOvE FV Λ ℓ lv la lC oR) env
      (vv / (FV.bs Λ t Kc ks).prod + (numR / (FV.bs Λ t Kc ks).prod + 1) * (a / PA))
      (sr2lnkrfWrBnOvT (sr2lnkrtEdSgPVT (t * Λ.G * Kc * FV.nk) FV.wl.length wm) X
        (FV.bs Λ t Kc ks).prod PA) := by
  set PV := (FV.bs Λ t Kc ks).prod with hPVd
  have hpv : 1 ≤ PV := List.prod_pos (fun x hx => sr2lnkrexe_bs_one (F := FV) (Λ := Λ) t Kc ks x hx)
  have hX : ∀ y : ℕ, y ≤ 16 * (X + PV + PA + 2) → (y : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast hy) WLd
  have hSW := H.SW
  have hPout := H.kB
  have gpv : ∀ x : ℕ, Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgPV FV Λ (ℓ + 1)) (env ++ [x]) PV
      (sr2lnkrtEdSgPVT (t * Λ.G * Kc * FV.nk) FV.wl.length wm) := fun x =>
    sr2lnkrtEdSg_pv (H.app [x]) (by simp [hℓ]) hwV WPV
  have g1 := ldiv hℓ (vat (by rw [hℓ]; exact vv'.1) vv'.2 (hX vv (by omega))) (gpv vv) hpv (hX _ (by omega))
  have gR := sr2lnkrtEdRx_cx (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env)
    (k := oR) (by omega) vC.2 hCS hCo hCR (hX numR (by omega)) hSW
  have g2 := ldiv hℓ gR (gpv numR) hpv (hX _ (by omega))
  have hq2 : numR / PV ≤ numR := Nat.div_le_self _ _
  have g2' := add g2 (c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := 1)
    (hX 1 (by omega))) (hX _ (by omega))
  have gA := sr2lnkrtEdRx_cx (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [a])
    (k := 3) (lC := Λ.lP) (by simp; have := H.lP; omega)
    (by rw [sr2lnkrexm_getD_left _ H.lP, H.vP]) hP3 (Or.inr (by omega)) hPA (hX PA (by omega)) hSW
  have g3 := ldiv hℓ (vat (by rw [hℓ]; exact va.1) va.2 (hX a (by omega))) gA PA1 (hX _ (by omega))
  have hle1 : (numR / PV + 1) * (a / PA) ≤ vv / PV + (numR / PV + 1) * (a / PA) := Nat.le_add_left _ _
  have g4 := mul g2' g3 (le_trans (by exact_mod_cast hle1) hWv)
  have g5 := add g1 g4 hWv
  refine g5.mono ?_
  unfold sr2lnkrfWrBnOvT
  have m1 := sr2lnkrexm_ldT_mono (x := vv) (y := PV) hvX le_rfl
  have m2 := sr2lnkrexm_ldT_mono (x := numR) (y := PV) hRX le_rfl
  have m3 := sr2lnkrexm_ldT_mono (x := a) (y := PA) haX le_rfl
  omega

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
# `sr2lnkra_fr_done`: the outer bin value (`ModSr2LayNestedKindRamFrDoneBno`)

Prefix `sr2lnkrfd`. **`Sr2lnkrexG.sr2lnkrfd_bno`**: `sr2lnkrfWrBnOE …` (outer code plus
`PO ·` overflow) has the value `Γ.outerN fp t numR v a`, `numR = ν (C + oR)`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- The time of the outer bin. -/
def sr2lnkrfdBnoT (T1 TPO T2 : ℕ) : ℕ := T1 + TPO + T2 + 100

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 16000000 in
/-- **The outer bin.** -/
theorem sr2lnkrfd_bno {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent}
    {Tab Meta WF WO : List ℕ} {FO FV FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL}
    {env : List ℕ} {P t : ℕ} {ks : ℕ → ℕ} {X wm M Dm Wm Rm : ℕ}
    (HO : Sr2lnkrfWrFH Γ FO Λ ks 2 Γ.wO wm) (HV : Sr2lnkrfWrFH Γ FV Λ ks 2 Γ.wV wm)
    (B : Sr2lnkrtEdW5B W Tab Meta WF WO FV FA Λ t Γ.Kc ks X wm M Dm Wm Rm)
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks) (hSM : S ≤ M)
    {ℓ lFR lnT lnF lnB lv la ltx lfx lC oR : ℕ} (hℓ : env.length = ℓ)
    {FR nT nF nB vv a tx fx C numR PA : ℕ} {dg : ℕ → ℕ}
    (vFR : lFR < ℓ ∧ env.getD lFR 0 = FR) (vnT : lnT < ℓ ∧ env.getD lnT 0 = nT)
    (vnF : lnF < ℓ ∧ env.getD lnF 0 = nF) (vnB : lnB < ℓ ∧ env.getD lnB 0 = nB)
    (vv' : lv < ℓ ∧ env.getD lv 0 = vv) (va : la < ℓ ∧ env.getD la 0 = a)
    (vtx : ltx < ℓ ∧ env.getD ltx 0 = tx) (vfx : lfx < ℓ ∧ env.getD lfx 0 = fx)
    (vC : lC < ℓ ∧ env.getD lC 0 = C) (hCS : C + oR < S)
    (hCo : C + oR < PB ∨ PB + D ≤ C + oR) (hCR : ν (C + oR) = numR)
    (hPA : ν (P + 3) = PA) (hP3 : P + 3 < S) (PA1 : 1 ≤ PA) (hPAe : PA = Γ.PA t)
    (hnB : nB = t * Λ.G * Γ.Kc) (htx : tx < nT)
    (hfx : fx < nF) (hvX : vv ≤ X) (haX : a ≤ X) (hRX : numR ≤ X)
    (hFR : FR + nB * (nT + nF) ≤ PB ∨ PB + D ≤ FR)
    (hFS : FR + nB * (nT + nF) ≤ S)
    (hdg : ∀ i < nB * (nT + nF), ν (FR + i) = (dg i : ℤ))
    (hdD : ∀ i < nB * (nT + nF), dg i ≤ Dm) (hb : nT + nF + 2 * nB ≤ M)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    (hw5 : ∀ β < t * sr2lnklG ent * Γ.Kc, ∀ k < 3,
      sr2lnkrtEdW5V Tab Meta WF WO (FV.bs Λ t Γ.Kc ks) (FA.bs Λ t Γ.Kc ks) Λ.G Γ.Kc FV.nk FA.nk
        ks dg nT nF nB vv a tx fx β k =
      Γ.nktRd (Γ.nktBit fp t vv a) (β / Γ.Kc / sr2lnklG ent) (β / Γ.Kc % sr2lnklG ent)
        (β % Γ.Kc) k)
    {V : ℕ} (hV : ∀ g < sr2lnklG ent, ∀ k < 3, 2 ^ Γ.nktWd g k ≤ V)
    (hWO : ((sr2lnkrexrB (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G 2 FO.wl.length wm +
      t * Λ.G * Γ.Kc * 2 + t * Λ.G * Γ.Kc + t * Λ.G + t + (FO.bs Λ t Γ.Kc ks).prod + V : ℕ) : ℤ)
        ≤ W)
    (WPV : ((sr2lnkrexrB (t * Λ.G * Γ.Kc * FV.nk) Γ.Kc Λ.G FV.nk FV.wl.length wm +
      t * Λ.G * Γ.Kc * FV.nk + t * Λ.G * Γ.Kc + t * Λ.G + t + (FV.bs Λ t Γ.Kc ks).prod : ℕ) : ℤ)
        ≤ W)
    (WPO : ((sr2lnkrexrB (t * Λ.G * Γ.Kc * FO.nk) Γ.Kc Λ.G FO.nk FO.wl.length wm +
      t * Λ.G * Γ.Kc * FO.nk + t * Λ.G * Γ.Kc + t * Λ.G + t + (FO.bs Λ t Γ.Kc ks).prod : ℕ) : ℤ)
        ≤ W)
    (WLd : ((16 * (X + (FV.bs Λ t Γ.Kc ks).prod + PA + 2) : ℕ) : ℤ) ≤ W)
    (hWv : ((vv / (FV.bs Λ t Γ.Kc ks).prod + (numR / (FV.bs Λ t Γ.Kc ks).prod + 1) * (a / PA) : ℕ) :
      ℤ) ≤ W)
    (hWm : (((FO.bs Λ t Γ.Kc ks).prod * (vv / (FV.bs Λ t Γ.Kc ks).prod +
      (numR / (FV.bs Λ t Γ.Kc ks).prod + 1) * (a / PA)) : ℕ) : ℤ) ≤ W)
    (hWo : ((Γ.outerN fp t numR vv a : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν
      (sr2lnkrfWrBnOE Tab Meta WF WO FO FV FA Λ ℓ lFR lnT lnF lnB lv la ltx lfx lC oR) env
      (Γ.outerN fp t numR vv a)
      (sr2lnkrfdBnoT
        (sr2lnkrexeTE (nB * 2) FO.wl.length wm V
          (sr2lnkrfWrBnVT (sr2lnkrtEdW5T (sr2lnkrtEdW5TF FV Λ t Γ.Kc ks X wm)
            (sr2lnkrtEdW5TF FA Λ t Γ.Kc ks X wm) WF.length WO.length wm
            (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) nB) nB))
        (sr2lnkrtEdSgPVT (t * Λ.G * Γ.Kc * FO.nk) FO.wl.length wm)
        (sr2lnkrfWrBnOvT (sr2lnkrtEdSgPVT (t * Λ.G * Γ.Kc * FV.nk) FV.wl.length wm) X
          (FV.bs Λ t Γ.Kc ks).prod PA)) := by
  have nO := HO.nkE
  have g1 := sr2lnkrfWr_bne (Γ := Γ) HO B H hSM hℓ vFR vnT vnF vnB vv' va vtx vfx hnB htx hfx
    hvX haX hFR hFS hdg hdD hb fp hw5 hV hWO
  have gPO := sr2lnkrtEdSg_pv (F := FO) (ℓ := ℓ) H hℓ HO.mE WPO
  have gov := sr2lnkrfWr_bnov (FV := FV) H hℓ vv' va vC hCS hCo hCR hPA hP3 PA1 hvX haX hRX
    B.wV WPV WLd hWv
  have hpo : (FO.bs Λ t Γ.Kc ks).prod = Γ.PO t := by rw [HO.bs t]; rfl
  have hpv : (FV.bs Λ t Γ.Kc ks).prod = Γ.PV t := by rw [HV.bs t]; rfl
  have gm := mul gPO gov hWm
  have ga := add g1 gm (by
    have : Γ.outerN fp t numR vv a = Γ.outerEnc fp t vv a + (FO.bs Λ t Γ.Kc ks).prod *
        (vv / (FV.bs Λ t Γ.Kc ks).prod + (numR / (FV.bs Λ t Γ.Kc ks).prod + 1) * (a / PA)) := by
      unfold Sr2lnklGeo.outerN; rw [hpo, hpv, hPAe]
    rw [← this]; exact hWo)
  have : Γ.outerEnc fp t vv a + (FO.bs Λ t Γ.Kc ks).prod *
        (vv / (FV.bs Λ t Γ.Kc ks).prod + (numR / (FV.bs Λ t Γ.Kc ks).prod + 1) * (a / PA)) =
      Γ.outerN fp t numR vv a := by
    unfold Sr2lnklGeo.outerN; rw [hpo, hpv, hPAe]
  rw [this] at ga
  refine ga.mono ?_
  unfold sr2lnkrfdBnoT
  omega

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
# `sr2lnkra_fr_done`: the BIN table expression (`ModSr2LayNestedKindRamFrDoneBin`)

Prefix `sr2lnkrfd`. Called with `[0, 0, 0, v, a, C, PB]` (row word `v` at level 3, pool word index
`a` at level 4): after the prefix (levels `7..13`) it stages the compact tag index `tx` (level 14)
and the family index `fx` (level 15) of `a`, and runs the kind-0 fold from the outer bin.
**`Sr2lnkrexG.sr2lnkrfd_bin`**: value `sr2lnkfEnc (sr2lnkfA ent) t (Γ.outerN fp t numR v a)
(Γ.gAcu t v a)`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- **The BIN table expression.** -/
def sr2lnkrfdBinE (mo : ℕ) (Tab Meta WF WO HY : List ℕ) (FO FV FA FT FF : Sr2lnkrexrF)
    (Λ : Sr2lnkrexrL) (UL DN Wt Me : List ℕ) : Sr2lnkrexE :=
  sr2lnkrtEdSgPre mo
    (.lett (sr2lnkrtEdStTxE FT FA Λ 14 4)
    (.lett (sr2lnkrtEdStFxE FF FA HY Λ 15 4)
      (sr2lnkrfdKindE (sr2lnkrfWrBnOE Tab Meta WF WO FO FV FA Λ 16 10 11 12 13 3 4 14 15 5 11)
        FV FA Λ UL DN Wt Me 0 16 3 4)))

/-- The time of the BIN expression. -/
def sr2lnkrfdBinT (UL DN Wt Me : List ℕ) (m X prV prA lV lA wm tTx tFx tBno : ℕ) : ℕ :=
  sr2lnkrfdKT UL DN Wt Me m X prV prA lV lA wm (tTx + tFx + tBno + 700)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}
  {L : Sr2LaySpec} {nc : ℕ} {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc} {om : Sr2lnkxOm L nc}
  {η : ℚ} {N : ℕ} {es : List ℕ}

/-- The prefix facts of a staging bundle. -/
theorem sr2lnkrfd_pH {Tab Meta WF WO HY : List ℕ} {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL}
    {mo C P t Kc FR nT nF nB POOL : ℕ} {ks dg : ℕ → ℕ} {X wm M Dm Wm Rm PA : ℕ}
    (H : Sr2lnkrtEdSvH W S PB D ν Tab Meta WF WO HY FV FA FT FF Λ mo C P t Kc FR nT nF nB POOL ks
      dg X wm M Dm Wm Rm PA) (hFRS : FR < S) :
    Sr2lnkrfWrPH W S PB D ν mo C P t Kc FR nT nF nB M where
  SW := H.pre.SW
  MW := H.pre.MW
  C6 := H.pre.C6
  C7 := H.pre.C7
  Pt := H.pre.Pt
  PK := H.pre.PK
  PT := H.pre.PT
  PF := H.pre.PF
  PN := H.pre.PN
  CS := H.pre.CS
  PS := H.pre.PS
  Cout := H.pre.Cout
  Pout := H.pre.Pout
  SM := H.SM
  FRS := hFRS
  bd := H.pre.bd

set_option maxHeartbeats 32000000 in
/-- **The BIN table value** at `(v, a)`. -/
theorem sr2lnkrfd_bin {Γ : Sr2lnklGeo (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)}
    (hΓ : Γ = sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om)
    {Tab Meta WF WO HY : List ℕ} {FO FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL}
    {mo C P t FR nT nF nB POOL : ℕ} {dg : ℕ → ℕ} {X wm M Dm Wm Rm PA numR v a : ℕ}
    (HO : Sr2lnkrfWrFH Γ FO Λ Γ.ks 2 Γ.wO wm) (HV : Sr2lnkrfWrFH Γ FV Λ Γ.ks 2 Γ.wV wm)
    (HA : Sr2lnkrfWrFH Γ FA Λ Γ.ks 5 Γ.wA wm)
    (HS : Sr2lnkrtEdSvH W S PB D ν Tab Meta WF WO HY FV FA FT FF Λ mo C P t Γ.Kc FR nT nF nB POOL
      Γ.ks dg X wm M Dm Wm Rm PA) (hFRS : FR < S)
    {env : List ℕ} (hl : env.length = 7) (hC : env.getD 5 0 = C)
    (vv : env.getD 3 0 = v) (va : env.getD 4 0 = a)
    (hCS : C + 11 < S) (hCo : C + 11 < PB ∨ PB + D ≤ C + 11) (hCR : ν (C + 11) = numR)
    (hP3 : P + 3 < S) (hPAe : PA = Γ.PA t) (hvX : v ≤ X) (haX : a ≤ X) (hRX : numR ≤ X)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    (hw5 : ∀ β < t * sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) * Γ.Kc, ∀ k < 3,
      sr2lnkrtEdW5V Tab Meta WF WO (FV.bs Λ t Γ.Kc Γ.ks) (FA.bs Λ t Γ.Kc Γ.ks) Λ.G Γ.Kc FV.nk
        FA.nk Γ.ks dg nT nF nB v a (sr2lnkrtEdSvTx FT FA Λ t Γ.Kc Γ.ks a)
        (sr2lnkrtEdSvFx FF FA HY Λ t Γ.Kc Γ.ks a) β k =
      Γ.nktRd (Γ.nktBit fp t v a) (β / Γ.Kc / sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
        (β / Γ.Kc % sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)) (β % Γ.Kc) k)
    {V : ℕ} (hV : ∀ g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es), ∀ k < 3,
      2 ^ Γ.nktWd g k ≤ V)
    (hWO : ((sr2lnkrexrB (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G 2 FO.wl.length wm +
      t * Λ.G * Γ.Kc * 2 + t * Λ.G * Γ.Kc + t * Λ.G + t + (FO.bs Λ t Γ.Kc Γ.ks).prod + V : ℕ) :
        ℤ) ≤ W)
    (WPO : ((sr2lnkrexrB (t * Λ.G * Γ.Kc * FO.nk) Γ.Kc Λ.G FO.nk FO.wl.length wm +
      t * Λ.G * Γ.Kc * FO.nk + t * Λ.G * Γ.Kc + t * Λ.G + t + (FO.bs Λ t Γ.Kc Γ.ks).prod : ℕ) :
        ℤ) ≤ W)
    (hWv : ((v / (FV.bs Λ t Γ.Kc Γ.ks).prod +
      (numR / (FV.bs Λ t Γ.Kc Γ.ks).prod + 1) * (a / PA) : ℕ) : ℤ) ≤ W)
    (hWm : (((FO.bs Λ t Γ.Kc Γ.ks).prod * (v / (FV.bs Λ t Γ.Kc Γ.ks).prod +
      (numR / (FV.bs Λ t Γ.Kc Γ.ks).prod + 1) * (a / PA)) : ℕ) : ℤ) ≤ W)
    (hWo : ((Γ.outerN fp t numR v a : ℕ) : ℤ) ≤ W)
    (KH : Sr2lnkrfdKH L nc om 0 W Γ FV FA Λ wm P t X M)
    (hfin : ((sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) 0) t
      (Γ.outerN fp t numR v a) (sr2lnkrfdGd Γ 0 t v a) : ℕ) : ℤ) ≤ W) :
    ∃ T, Sr2lnkrexG W S PB D ν
      (sr2lnkrfdBinE mo Tab Meta WF WO HY FO FV FA FT FF Λ (sr2lnkrfdUL L nc 0)
        (sr2lnkrfdDN L nc) (sr2lnkrfW12Tab L nc om) (sr2lnkrfW12Meta L nc)) env
      (sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) 0) t
        (Γ.outerN fp t numR v a) (sr2lnkrfdGd Γ 0 t v a)) T ∧
      T ≤ sr2lnkrfdBinT (sr2lnkrfdUL L nc 0) (sr2lnkrfdDN L nc) (sr2lnkrfW12Tab L nc om)
        (sr2lnkrfW12Meta L nc) (t * Λ.G * Γ.Kc) X (FV.bs Λ t Γ.Kc Γ.ks).prod
        (FA.bs Λ t Γ.Kc Γ.ks).prod FV.wl.length FA.wl.length wm
        (sr2lnkrtEdStTxT (t * Λ.G * Γ.Kc * 2) (t * Λ.G * Γ.Kc * 5) FA.wl.length FT.wl.length wm X
          (FA.bs Λ t Γ.Kc Γ.ks).prod)
        (sr2lnkrtEdStFxT (t * Λ.G * Γ.Kc * 2) (t * Λ.G * Γ.Kc * 5) FA.wl.length FF.wl.length wm X
          (FA.bs Λ t Γ.Kc Γ.ks).prod HY.length)
        (sr2lnkrfdBnoT
          (sr2lnkrexeTE (nB * 2) FO.wl.length wm V
            (sr2lnkrfWrBnVT (sr2lnkrtEdW5T (sr2lnkrtEdW5TF FV Λ t Γ.Kc Γ.ks X wm)
              (sr2lnkrtEdW5TF FA Λ t Γ.Kc Γ.ks X wm) WF.length WO.length wm
              (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) nB) nB))
          (sr2lnkrtEdSgPVT (t * Λ.G * Γ.Kc * FO.nk) FO.wl.length wm)
          (sr2lnkrfWrBnOvT (sr2lnkrtEdSgPVT (t * Λ.G * Γ.Kc * FV.nk) FV.wl.length wm) X
            (FV.bs Λ t Γ.Kc Γ.ks).prod PA)) := by
  classical
  have HP := sr2lnkrfd_pH HS hFRS
  have H14 := sr2lnkrfWr_HP HP HS.lP HS.lt HS.lK HS.hks HS.kS HS.Kc0 HS.ksle hl
  set e14 := env ++ [P, t, Γ.Kc, FR, nT, nF, nB] with he14
  have l14 : e14.length = 14 := by simp [he14, hl]
  have up : ∀ {e : List ℕ} (xs : List ℕ) {k y : ℕ}, k < e.length ∧ e.getD k 0 = y →
      k < (e ++ xs).length ∧ (e ++ xs).getD k 0 = y := fun xs k y h =>
    ⟨by simp; omega, by rw [sr2lnkrexm_getD_left _ h.1]; exact h.2⟩
  have last : ∀ (e : List ℕ) (x : ℕ) {n : ℕ}, e.length = n →
      n < (e ++ [x]).length ∧ (e ++ [x]).getD n 0 = x :=
    fun e x n h => ⟨by simp [h], sr2lnkrexr_getD_last _ _ _ h.symm⟩
  have g7 : ∀ k (hk : k < 7) {y : ℕ}, [P, t, Γ.Kc, FR, nT, nF, nB].getD k 0 = y →
      7 + k < e14.length ∧ e14.getD (7 + k) 0 = y := fun k hk y hy =>
    ⟨by simp [he14, hl]; omega, by rw [he14, sr2lnkrtEdSv_gd _ hl, hy]⟩
  have lft : ∀ {k y : ℕ}, k < 7 → env.getD k 0 = y → k < e14.length ∧ e14.getD k 0 = y :=
    fun hk hy => ⟨by omega, by rw [he14, sr2lnkrexm_getD_left _ (by omega), hy]⟩
  have v3 := lft (k := 3) (by omega) vv
  have v4 := lft (k := 4) (by omega) va
  have v5 := lft (k := 5) (by omega) hC
  have vP : 7 < e14.length ∧ e14.getD 7 0 = P := g7 0 (by omega) rfl
  have vFR : 10 < e14.length ∧ e14.getD 10 0 = FR := g7 3 (by omega) rfl
  have vnT : 11 < e14.length ∧ e14.getD 11 0 = nT := g7 4 (by omega) rfl
  have vnF : 12 < e14.length ∧ e14.getD 12 0 = nF := g7 5 (by omega) rfl
  have vnB : 13 < e14.length ∧ e14.getD 13 0 = nB := g7 6 (by omega) rfl
  have WTx' : ((16 * sr2lnkrtEdStM (t * Λ.G * Γ.Kc * 5) (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G t
      FA.wl.length FT.wl.length wm (FA.bs Λ t Γ.Kc Γ.ks).prod (FT.bs Λ t Γ.Kc Γ.ks).prod X : ℕ) :
      ℤ) ≤ W :=
    le_trans (by exact_mod_cast (Nat.mul_le_mul_left 16 (Nat.le_add_right _ HY.length))) HS.WTx
  have gTx := sr2lnkrtEdSt_tx (ℓ := 14) HS.nkT HS.B.nkA H14 l14 (by omega) v4.2 haX HS.B.wA HS.wT
    WTx'
  set tx := sr2lnkrtEdSvTx FT FA Λ t Γ.Kc Γ.ks a with htx
  set fx := sr2lnkrtEdSvFx FF FA HY Λ t Γ.Kc Γ.ks a with hfx
  have e15l : (e14 ++ [tx]).length = 15 := by simp [l14]
  have gFx := sr2lnkrtEdSt_fx (ℓ := 15) HS.nkF HS.B.nkA (H14.app [tx]) e15l (by omega)
    (up [tx] v4).2 haX HS.B.wA HS.wFF HS.wY HS.WFx
  set e16 := e14 ++ [tx] ++ [fx] with he16
  have l16 : e16.length = 16 := by simp [he16, l14]
  have U : ∀ {k y : ℕ}, k < e14.length ∧ e14.getD k 0 = y → k < 16 ∧ e16.getD k 0 = y := fun h =>
    ⟨by have := (up [fx] (up [tx] h)).1; rw [l16] at this; exact this, (up [fx] (up [tx] h)).2⟩
  have H16 : Sr2lnkrexrH Λ W S PB D ν e16 P t Γ.Kc Γ.ks := (H14.app [tx]).app [fx]
  have vtx : 14 < 16 ∧ e16.getD 14 0 = tx := by
    have := up [fx] (last e14 tx l14); exact ⟨by omega, this.2⟩
  have vfx : 15 < 16 ∧ e16.getD 15 0 = fx := by
    have := last (e14 ++ [tx]) fx e15l; exact ⟨by omega, this.2⟩
  have gb := sr2lnkrfd_bno (Γ := Γ) (ℓ := 16) (lFR := 10) (lnT := 11) (lnF := 12) (lnB := 13)
    (lv := 3) (la := 4) (ltx := 14) (lfx := 15) (lC := 5) (oR := 11) HO HV HS.B H16 HS.SM l16
    (U vFR) (U vnT) (U vnF) (U vnB) (U v3) (U v4) vtx vfx (U v5) hCS hCo hCR HS.hPA hP3 HS.PA1
    hPAe HS.hnB (HS.txT a haX) (HS.fxF a haX) hvX haX hRX HS.hFR HS.hFS HS.hdg HS.hdD HS.hb fp
    hw5 hV hWO HS.WPV WPO HS.WLd hWv hWm hWo
  have gk := sr2lnkrfd_kind (hcap := hcap) (om := om) (η := η) (N := N) (es := es) (κ := 0)
    (by norm_num) hΓ HV HA H16 (ℓ := 16) (lv := 3) (la := 4) l16 (U v3) (U v4)
    hvX haX KH.hMW KH.hMb KH.hUL KH.hDN KH.hWt KH.hMe KH.hWV KH.hWA gb KH.hULpos hfin KH.hmW
    KH.hn KH.htW KH.hGW KH.hKW
  have g2 := lett gFx gk
  have g1 := lett gTx g2
  have g0 := sr2lnkrfWr_pre HP hl hC g1
  refine ⟨_, g0, ?_⟩
  unfold sr2lnkrfdBinT sr2lnkrfdKT
  omega

end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lnkra_fr_done`: the BIN table hypothesis (`ModSr2LayNestedKindRamFrDoneTb`)

Prefix `sr2lnkrfd`. **`sr2lnkrfd_vB`**: `Sr2lnkrfWrDrV` of the BIN table, from `sr2lnkrfd_bin`, the staging
bundle (hypothesis `hSv`, a function of the memory; discharged by `sr2lnkrfd_SvH`) and `sr2lnkrfd_hw5`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The time of the BIN expression (uniform in `(v, a)`). -/
noncomputable def sr2lnkrfdBinTm (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (t Kc : ℕ)
    (ks : ℕ → ℕ) (X wm V PA nT nF nB Dm Rm : ℕ) : ℕ :=
  sr2lnkrfdBinT (sr2lnkrfdUL L nc 0) (sr2lnkrfdDN L nc) (sr2lnkrfW12Tab L nc om)
    (sr2lnkrfW12Meta L nc) (t * (sr2lnkreΛ L).G * Kc) X
    ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod
    ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod (sr2lnkreFV L nc).wl.length
    (sr2lnkreFA L nc).wl.length wm
    (sr2lnkrtEdStTxT (t * (sr2lnkreΛ L).G * Kc * 2) (t * (sr2lnkreΛ L).G * Kc * 5)
      (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length wm X
      ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod)
    (sr2lnkrtEdStFxT (t * (sr2lnkreΛ L).G * Kc * 2) (t * (sr2lnkreΛ L).G * Kc * 5)
      (sr2lnkreFA L nc).wl.length (sr2lnkreFF L nc).wl.length wm X
      ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod (sr2lnkreHY L nc).length)
    (sr2lnkrfdBnoT
      (sr2lnkrexeTE (nB * 2) (sr2lnkrfdFO L nc).wl.length wm V
        (sr2lnkrfWrBnVT (sr2lnkrtEdW5T (sr2lnkrtEdW5TF (sr2lnkreFV L nc) (sr2lnkreΛ L) t Kc ks X wm)
          (sr2lnkrtEdW5TF (sr2lnkreFA L nc) (sr2lnkreΛ L) t Kc ks X wm)
          (sr2lnkreWF L nc).length (sr2lnkreWO L nc).length wm
          (sr2lnkrtEdXTET (sr2lnkrfTab L nc om).length (sr2lnkrfMeta L nc).length Dm Rm) nB) nB))
      (sr2lnkrtEdSgPVT (t * (sr2lnkreΛ L).G * Kc * (sr2lnkrfdFO L nc).nk)
        (sr2lnkrfdFO L nc).wl.length wm)
      (sr2lnkrfWrBnOvT (sr2lnkrtEdSgPVT (t * (sr2lnkreΛ L).G * Kc * (sr2lnkreFV L nc).nk)
        (sr2lnkreFV L nc).wl.length wm) X ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod PA))


section Tb

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}


end Tb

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
# `sr2lnkra_fr_done`: the entry body (`ModSr2LayNestedKindRamFrDoneEn`)

Prefix `sr2lnkrfd`. `sr2lnkrfdBody m hb mo np`: the entry of the wFrame package. Locals (args at
`0 … 16 + m`): `0 N, 1 numR, 3 numJ, 11 nP, 12 POOL, 14 FR, 15 OUT`, `16 + m = P`. Temporaries (overwriting
unused args): `13 P, 2 nPv, 4 PCL, 5 BIN, 6 ROW, 7 MID, 8 PHI, 9 PB, 10 junk`. It computes
`nPv = max nP PA` (`PA = mem[P + 3]`), the table addresses `PCL = OUT + 12`, `BIN = PCL + numR nPv`,
`ROW`, `MID`, `PHI = MID + numR numJ`, `PB = PHI + 18`, stores the record cells `PHI + 6 … PHI + 13`
(`P, FR, POOL, nP, numJ, numR, nPv, OUT`), calls the driver (at `hb + 17`) and returns its result.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The memory after the eight record stores. -/
def sr2lnkrfdRec (μ : ℕ → ℤ) (PHI P FR POOL nP numJ numR nPv OUT : ℕ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update μ (PHI + 6) (P : ℤ)) (PHI + 7) (FR : ℤ))
    (PHI + 8) (POOL : ℤ)) (PHI + 9) (nP : ℤ)) (PHI + 10) (numJ : ℤ)) (PHI + 11) (numR : ℤ))
    (PHI + 12) (nPv : ℤ)) (PHI + 13) (OUT : ℤ)

theorem sr2lnkrfdRec_ne {μ : ℕ → ℤ} {PHI P FR POOL nP numJ numR nPv OUT a : ℕ}
    (h : a < PHI + 6 ∨ PHI + 13 < a) :
    sr2lnkrfdRec μ PHI P FR POOL nP numJ numR nPv OUT a = μ a := by
  unfold sr2lnkrfdRec
  rcases h with h | h <;>
  simp [Function.update_of_ne (show a ≠ PHI + 6 by omega), Function.update_of_ne (show a ≠ PHI + 7 by omega),
    Function.update_of_ne (show a ≠ PHI + 8 by omega), Function.update_of_ne (show a ≠ PHI + 9 by omega),
    Function.update_of_ne (show a ≠ PHI + 10 by omega), Function.update_of_ne (show a ≠ PHI + 11 by omega),
    Function.update_of_ne (show a ≠ PHI + 12 by omega), Function.update_of_ne (show a ≠ PHI + 13 by omega)]

theorem sr2lnkrfdRec_MF {μ : ℕ → ℤ} {PHI P FR POOL nP numJ numR nPv OUT : ℕ} {par : List ℤ}
    (hseg : Seg μ P par) (hP : PHI + 13 < P) :
    Sr2lnkrfdMF (sr2lnkrfdRec μ PHI P FR POOL nP numJ numR nPv OUT) PHI P FR POOL nP numJ numR nPv OUT par := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try (unfold sr2lnkrfdRec; simp; done)
  intro i hi
  rw [sr2lnkrfdRec_ne (by omega)]; exact hseg i hi

/-- The entry body after `nPv` is known (locals: `13 P, 2 nPv`). -/
def sr2lnkrfdRest (hb : ℕ) : Stmt :=
  .set 4 (v 15 +' k 12) ;;
  (.set 5 (v 4 +' v 1 *' v 2) ;;
  (.set 6 (v 5 +' v 1 *' v 2) ;;
  (.set 7 (v 6 +' v 1 *' v 2) ;;
  (.set 8 (v 7 +' v 1 *' v 3) ;;
  (.set 9 (v 8 +' k 18) ;;
  (.store (v 8 +' k 6) (v 13) ;;
  (.store (v 8 +' k 7) (v 14) ;;
  (.store (v 8 +' k 8) (v 12) ;;
  (.store (v 8 +' k 9) (v 11) ;;
  (.store (v 8 +' k 10) (v 3) ;;
  (.store (v 8 +' k 11) (v 1) ;;
  (.store (v 8 +' k 12) (v 2) ;;
  (.store (v 8 +' k 13) (v 15) ;;
  (.call (hb + 17) [v 1, v 3, v 15, v 13, v 2, v 4, v 5, v 6, v 7, v 8, v 9] 10 ;;
  .set 0 (v 10)))))))))))))))

/-- The entry body. -/
def sr2lnkrfdBody (m hb : ℕ) : Stmt :=
  .set 13 (v (16 + m)) ;;
  (.set 2 (.load (v 13 +' k 3)) ;;
  (.ite (v 2 <' v 11) (.set 2 (v 11)) .skip ;;
  sr2lnkrfdRest hb))

/-- The postcondition of the entry. -/
def sr2lnkrfdPost (numR numJ nPv OUT PCL BIN ROW MID PHI lΦ : ℕ) (Φ : List ℤ)
    (fH fC fB fR fM : ℕ → ℕ → ℕ) (μ : ℕ → ℤ) : State → Prop :=
  fun σ' => σ'.loc 0 = ((PHI + lΦ : ℕ) : ℤ) ∧
    Sr2lnkrfWrDrTabs σ'.mem numR numJ nPv OUT PCL BIN ROW MID fH fC fB fR fM ∧
    Seg σ'.mem PHI Φ ∧ ∀ a < OUT, σ'.mem a = μ a

theorem sr2lnkrfd_setV {lim : Limits} {Pr : Program} {d : ℕ} {loc μ : ℕ → ℤ} {T x : ℕ} {e : Expr}
    {s : Stmt} {Q : State → Prop} (z : ℤ) (hv : e.val ⟨loc, μ⟩ = z)
    (hs : e.Safe lim ⟨loc, μ⟩ := by light_side) (hT : e.cost + 1 ≤ T := by light_time)
    (h : Ends lim Pr d s ⟨Function.update loc x z, μ⟩ (T - (e.cost + 1)) Q) :
    Ends lim Pr d (.set x e ;; s) ⟨loc, μ⟩ T Q := by
  refine Ends.setThen ?_ hs hT
  rw [hv]; exact h

theorem sr2lnkrfd_storeV {lim : Limits} {Pr : Program} {d : ℕ} {loc μ : ℕ → ℤ} {T : ℕ} {a e : Expr}
    {s : Stmt} {Q : State → Prop} (b : ℕ) (z : ℤ) (ha : a.val ⟨loc, μ⟩ = (b : ℤ))
    (hv : e.val ⟨loc, μ⟩ = z)
    (hs : a.Safe lim ⟨loc, μ⟩ ∧ e.Safe lim ⟨loc, μ⟩ ∧ lim.Addr (a.val ⟨loc, μ⟩) := by light_side)
    (hT : a.cost + e.cost + 1 ≤ T := by light_time)
    (h : Ends lim Pr d s ⟨loc, Function.update μ b z⟩ (T - (a.cost + e.cost + 1)) Q) :
    Ends lim Pr d (.store a e ;; s) ⟨loc, μ⟩ T Q := by
  refine Ends.storeThen ?_ hs hT
  rw [ha, hv]; simpa using h

/-- The arguments of the entry: the locals at `0, 1, 3, 11, 12, 14, 15, 16 + m`. -/
theorem sr2lnkrfd_args {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (N POOL SLOTS FR OUT P : ℕ) (es : List ℕ) {m : ℕ}
    (hm : es.length = m) :
    frame (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [(P : ℤ)]) 0 = (N : ℤ) ∧
    frame (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [(P : ℤ)]) 1 = (numR : ℤ) ∧
    frame (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [(P : ℤ)]) 3 = (numJ : ℤ) ∧
    frame (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [(P : ℤ)]) 11 = (nP : ℤ) ∧
    frame (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [(P : ℤ)]) 12 = (POOL : ℤ) ∧
    frame (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [(P : ℤ)]) 14 = (FR : ℤ) ∧
    frame (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [(P : ℤ)]) 15 = (OUT : ℤ) ∧
    frame (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [(P : ℤ)]) (16 + m) = (P : ℤ) := by
  have h14 := sr2lkrw_args_len csr N nP POOL SLOTS
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [frame, List.getD_eq_getElem?_getD, sr2lcArgs, sr2stCsrArgs]
  · simp [frame, List.getD_eq_getElem?_getD, sr2lcArgs, sr2stCsrArgs]
  · simp [frame, List.getD_eq_getElem?_getD, sr2lcArgs, sr2stCsrArgs]
  · simp [frame, List.getD_eq_getElem?_getD, sr2lcArgs, sr2stCsrArgs]
  · simp [frame, List.getD_eq_getElem?_getD, sr2lcArgs, sr2stCsrArgs]
  · simp [frame, List.getD_eq_getElem?_getD, sr2lcArgs, sr2stCsrArgs]
  · simp [frame, List.getD_eq_getElem?_getD, sr2lcArgs, sr2stCsrArgs]
  · simp only [frame, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp [h14, hm]; omega)]
    simp [h14, hm, show 16 + m - (14 + (m + 2)) = 0 by omega]


set_option maxHeartbeats 16000000 in
/-- **The entry body meets its contract.** The five table hypotheses and `Φ` are given at every
memory with the record stored (and agreeing with the entry memory below `OUT` and from `PB + D` on). -/
theorem sr2lnkrfd_entry {lim : Limits} {Q : Program} {i hb nl m dp mo np : ℕ}
    {eH eC eB eR eM : Sr2lnkrexE}
    (hp : Q[i]? = some (sr2lnkrfdBody m hb))
    (hDr : Q[hb + 17]? = some (sr2lnkrfWrDrBBody hb (hb + 1) (hb + 2) (hb + 3) (hb + 4) (hb + 16) mo np))
    (qH : Q[hb]? = some (sr2lnkrfWrFlBody (hb + 5))) (qC : Q[hb + 1]? = some (sr2lnkrfWrFlBody (hb + 6)))
    (qB : Q[hb + 2]? = some (sr2lnkrfWrFlBody (hb + 7))) (qR : Q[hb + 3]? = some (sr2lnkrfWrFlBody (hb + 8)))
    (qM : Q[hb + 4]? = some (sr2lnkrfWrFlBody (hb + 9)))
    (eqH : Q[hb + 5]? = some (sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl eH))
    (eqC : Q[hb + 6]? = some (sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl eC))
    (eqB : Q[hb + 7]? = some (sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl eB))
    (eqR : Q[hb + 8]? = some (sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl eR))
    (eqM : Q[hb + 9]? = some (sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl eM))
    (hdiv : Q[nl + 1]? = some srDivNatBody) (hpow : Q[nl + 2]? = some paPow2Body)
    (hlog : Q[nl]? = some srLog2Body)
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {N POOL SLOTS FR OUT P PA nPv D PCL BIN ROW MID PHI PB : ℕ}
    (es : List ℕ) (hm : es.length = m) {par : List ℤ} (hseg : Seg μ P par) (hPA : μ (P + 3) = PA)
    (hnPv : nPv = max nP PA) (h3 : 3 < par.length)
    {fH fC fB fR fM : ℕ → ℕ → ℕ} {tH tC tB tR tM tΦ lΦ : ℕ} {Φ : List ℤ}
    (hPCL : PCL = OUT + 12) (hBIN : BIN = PCL + numR * nPv) (hROW : ROW = BIN + numR * nPv)
    (hMID : MID = ROW + numR * nPv) (hPHI : PHI = MID + numR * numJ) (hPB : PB = PHI + 18)
    (hDP : PB + D ≤ P) (hsp : P + mo + 32 + np ≤ lim.space) (hEND : PHI + lΦ ≤ lim.space)
    (dH : 7 + sr2lnkrexDep eH ≤ D) (dC : 7 + sr2lnkrexDep eC ≤ D)
    (dB : 7 + sr2lnkrexDep eB ≤ D) (dR : 7 + sr2lnkrexDep eR ≤ D)
    (dM : 7 + sr2lnkrexDep eM ≤ D)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : dp + 1 + 2 < lim.depth)
    (hV : ∀ μ1 : ℕ → ℤ, Sr2lnkrfdMF μ1 PHI P FR POOL nP numJ numR nPv OUT par →
      (∀ a < OUT, μ1 a = μ a) → (∀ a, PB + D ≤ a → μ1 a = μ a) →
      Sr2lnkrfWrDrV lim.word lim.space OUT PHI PB D μ1 eH 1 12 fH tH ∧
      Sr2lnkrfWrDrV lim.word lim.space OUT PHI PB D μ1 eC numR nPv fC tC ∧
      Sr2lnkrfWrDrV lim.word lim.space OUT PHI PB D μ1 eB numR nPv fB tB ∧
      Sr2lnkrfWrDrV lim.word lim.space OUT PHI PB D μ1 eR numR nPv fR tR ∧
      Sr2lnkrfWrDrV lim.word lim.space OUT PHI PB D μ1 eM numR numJ fM tM)
    (hΦ : ∀ μ1 : ℕ → ℤ, Sr2lnkrfdMF μ1 PHI P FR POOL nP numJ numR nPv OUT par →
      (∀ a < OUT, μ1 a = μ a) → (∀ a, PB + D ≤ a → μ1 a = μ a) →
      ∀ ν : ℕ → ℤ, (∀ a, PB + D ≤ a → ν a = μ1 a) →
      Meets lim Q (hb + 16) (dp + 1 + 1) [((P + mo + 32 : ℕ) : ℤ), (PHI : ℤ), ((P + np : ℕ) : ℤ)] ν tΦ
        fun r ν' => r = (lΦ : ℤ) ∧ Seg ν' PHI Φ ∧ ∀ x < PHI, ν' x = ν x) :
    Meets lim Q i dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [(P : ℤ)]) μ
      (sr2lnkrfWrDrBT numR numJ nPv tH tC tB tR tM tΦ + 200)
      fun res μ' => res = ((PHI + lΦ : ℕ) : ℤ) ∧
        Sr2lnkrfWrDrTabs μ' numR numJ nPv OUT PCL BIN ROW MID fH fC fB fR fM ∧
        Seg μ' PHI Φ ∧ ∀ a < OUT, μ' a = μ a := by
  refine Meets.of_body hp ?_
  obtain ⟨h0, h1, h3', h11, h12, h14, h15, h16⟩ := sr2lnkrfd_args csr N POOL SLOTS FR OUT P es hm
  unfold sr2lnkrfdBody
  generalize frame (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [(P : ℤ)]) = loc at h0 h1 h3' h11 h12 h14 h15 h16 ⊢
  have hPs : P + 3 < lim.space := by omega
  have hPA3 := hseg 3 h3
  have rest : ∀ (loc1 : ℕ → ℤ) (T : ℕ), loc1 1 = numR → loc1 3 = numJ → loc1 11 = nP →
      loc1 12 = POOL → loc1 13 = P → loc1 14 = FR → loc1 15 = OUT → loc1 2 = nPv →
      sr2lnkrfWrDrBT numR numJ nPv tH tC tB tR tM tΦ + 150 ≤ T →
      Ends lim Q dp (sr2lnkrfdRest hb) ⟨loc1, μ⟩ T
        (sr2lnkrfdPost numR numJ nPv OUT PCL BIN ROW MID PHI lΦ Φ fH fC fB fR fM μ) := by
    intro loc1 T e1 e3 e11 e12 e13 e14 e15 e2 hT
    have zPCL : (PCL : ℤ) = OUT + 12 := by rw [hPCL]; push_cast; ring
    have zBIN : (BIN : ℤ) = PCL + numR * nPv := by rw [hBIN]; push_cast; ring
    have zROW : (ROW : ℤ) = BIN + numR * nPv := by rw [hROW]; push_cast; ring
    have zMID : (MID : ℤ) = ROW + numR * nPv := by rw [hMID]; push_cast; ring
    have zPHI : (PHI : ℤ) = MID + numR * numJ := by rw [hPHI]; push_cast; ring
    have zPB : (PB : ℤ) = PHI + 18 := by rw [hPB]; push_cast; ring
    have hPHI18 : PHI + 18 ≤ P := by omega
    have hPsp : (P : ℤ) < lim.word := by
      have : (lim.space : ℤ) ≤ lim.word := hsw
      omega
    unfold sr2lnkrfdRest
    refine sr2lnkrfd_setV (PCL : ℤ) (by simp [Expr.val, Op.eval, e15, zPCL]) (by light_side [e15]) (by light_time) ?_
    refine sr2lnkrfd_setV (BIN : ℤ) (by simp [Expr.val, Op.eval, e1, e2, zBIN]) (by light_side [e1, e2]) (by light_time) ?_
    refine sr2lnkrfd_setV (ROW : ℤ) (by simp [Expr.val, Op.eval, e1, e2, zROW]) (by light_side [e1, e2]) (by light_time) ?_
    refine sr2lnkrfd_setV (MID : ℤ) (by simp [Expr.val, Op.eval, e1, e2, zMID]) (by light_side [e1, e2]) (by light_time) ?_
    refine sr2lnkrfd_setV (PHI : ℤ) (by simp [Expr.val, Op.eval, e1, e3, zPHI]) (by light_side [e1, e3]) (by light_time) ?_
    refine sr2lnkrfd_setV (PB : ℤ) (by simp [Expr.val, Op.eval, zPB]) (by light_side) (by light_time) ?_
    refine sr2lnkrfd_storeV (PHI + 6) (P : ℤ) (by simp [Expr.val, Op.eval]) (by simp [Expr.val, e13]) (by light_side [e13]) (by light_time) ?_
    refine sr2lnkrfd_storeV (PHI + 7) (FR : ℤ) (by simp [Expr.val, Op.eval]) (by simp [Expr.val, e14]) (by light_side [e14]) (by light_time) ?_
    refine sr2lnkrfd_storeV (PHI + 8) (POOL : ℤ) (by simp [Expr.val, Op.eval]) (by simp [Expr.val, e12]) (by light_side [e12]) (by light_time) ?_
    refine sr2lnkrfd_storeV (PHI + 9) (nP : ℤ) (by simp [Expr.val, Op.eval]) (by simp [Expr.val, e11]) (by light_side [e11]) (by light_time) ?_
    refine sr2lnkrfd_storeV (PHI + 10) (numJ : ℤ) (by simp [Expr.val, Op.eval]) (by simp [Expr.val, e3]) (by light_side [e3]) (by light_time) ?_
    refine sr2lnkrfd_storeV (PHI + 11) (numR : ℤ) (by simp [Expr.val, Op.eval]) (by simp [Expr.val, e1]) (by light_side [e1]) (by light_time) ?_
    refine sr2lnkrfd_storeV (PHI + 12) (nPv : ℤ) (by simp [Expr.val, Op.eval]) (by simp [Expr.val, e2]) (by light_side [e2]) (by light_time) ?_
    refine sr2lnkrfd_storeV (PHI + 13) (OUT : ℤ) (by simp [Expr.val, Op.eval]) (by simp [Expr.val, e15]) (by light_side [e15]) (by light_time) ?_
    have hmf := sr2lnkrfdRec_MF (PHI := PHI) (P := P) (FR := FR) (POOL := POOL) (nP := nP)
      (numJ := numJ) (numR := numR) (nPv := nPv) (OUT := OUT) hseg (by omega)
    have ag1 : ∀ a < OUT, sr2lnkrfdRec μ PHI P FR POOL nP numJ numR nPv OUT a = μ a :=
      fun a ha => sr2lnkrfdRec_ne (by omega)
    have ag2 : ∀ a, PB + D ≤ a → sr2lnkrfdRec μ PHI P FR POOL nP numJ numR nPv OUT a = μ a :=
      fun a ha => sr2lnkrfdRec_ne (by omega)
    obtain ⟨vH, vC, vB, vR, vM⟩ := hV _ hmf ag1 ag2
    have fD := sr2lnkrfWrDrB_meets (d := dp + 1) hDr qH qC qB qR qM eqH eqC eqB eqR eqM hdiv hpow hlog
      hPCL hBIN hROW hMID hPHI (by omega) hDP hsp hEND dH dC dB dR dM hsw (by omega) vH vC vB vR vM
      (hΦ _ hmf ag1 ag2)
    refine Ends.callThen fD ?_ (by light_side [e1, e3, e15, e13, e2]) (by omega) (by light_time)
    rintro r μ' ⟨hr, htabs, hseg', hlt⟩
    refine Ends.setLast ?_ (by light_side) (by light_time)
    refine ⟨?_, htabs, hseg', fun a ha => ?_⟩
    · simp [Expr.val, hr]
    · simp only
      rw [hlt a ha]; exact ag1 a ha
  refine Ends.setThen ?_ (by light_side [h16]) (by light_time)
  simp only [Expr.val, h16]
  refine Ends.setThen ?_ (by light_side [h16, hPA3]) (by light_time)
  have eA : Expr.val ⟨Function.update loc 13 (P : ℤ), μ⟩ (Expr.op Op.add (v 13) (k 3)).load = (PA : ℤ) := by
    have hp3 : ((P : ℤ) + 3).toNat = P + 3 := by omega
    simp [Expr.val, Op.eval, hp3, hPA]
  rw [eA]
  refine Ends.iteThen (fun hc => ?_) (fun hc => ?_) (by light_side [h11]) (by light_time)
  · refine Ends.setThen ?_ (by light_side [h11]) (by light_time)
    simp only [Expr.val, Function.update_self, h11]
    have hlt : PA < nP := by
      simp only [Cond.Holds, Expr.val, Function.update_self, h11] at hc
      simp [Expr.val, h11] at hc; omega
    refine rest _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [h1, h3', h11, h12, h14, h15, h16] <;> try omega
  · refine Ends.skipThen ?_
    have hge : nP ≤ PA := by
      simp only [Cond.Holds, Expr.val, Function.update_self, h11] at hc
      simp [Expr.val, h11] at hc; omega
    refine rest _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [h1, h3', h11, h12, h14, h15, h16] <;> try omega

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
# `sr2lnkra_fr_done`: the helper list (`ModSr2LayNestedKindRamFrDoneHl`)

Prefix `sr2lnkrfd`. `sr2lnkrfdH`: the helpers of the wFrame package at `hb, hb + 1, …`:
`0..4` the five fill procedures (header, PCL, BIN, ROW, MID; expression bodies at `hb + 5 .. hb + 9`),
`5..9` the expression bodies, `10..16` the `Φ` library (top at `hb + 16`), `17` the driver.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The helpers of the wFrame package. -/
noncomputable def sr2lnkrfdH (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (nl hb mo np : ℕ)
    (eH eC eB eR eM : Sr2lnkrexE) : List Stmt :=
  [sr2lnkrfWrFlBody (hb + 5), sr2lnkrfWrFlBody (hb + 6), sr2lnkrfWrFlBody (hb + 7),
   sr2lnkrfWrFlBody (hb + 8), sr2lnkrfWrFlBody (hb + 9),
   sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl eH, sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl eC,
   sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl eB, sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl eR,
   sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl eM] ++
  sr2lnkrfPhLib L nc om (hb + 10) (nl + 1) ++
  [sr2lnkrfWrDrBBody hb (hb + 1) (hb + 2) (hb + 3) (hb + 4) (hb + 16) mo np]

theorem sr2lnkrfdH_length (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (nl hb mo np : ℕ)
    (eH eC eB eR eM : Sr2lnkrexE) : (sr2lnkrfdH L nc om nl hb mo np eH eC eB eR eM).length = 18 := by
  simp [sr2lnkrfdH, sr2lnkrfPh_lib_len]

/-- **Locations** of the helpers from `Sr2lnkraAt`. -/
theorem sr2lnkrfd_at {Q : Program} {L : Sr2LaySpec} {nc : ℕ} {om : Sr2lnkxOm L nc}
    {nl i hb mo np : ℕ} {eH eC eB eR eM : Sr2lnkrexE} {body : Stmt}
    (h : Sr2lnkraAt Q nl i hb body (sr2lnkrfdH L nc om nl hb mo np eH eC eB eR eM)) :
    Q[hb + 17]? = some (sr2lnkrfWrDrBBody hb (hb + 1) (hb + 2) (hb + 3) (hb + 4) (hb + 16) mo np) ∧
    Q[hb]? = some (sr2lnkrfWrFlBody (hb + 5)) ∧ Q[hb + 1]? = some (sr2lnkrfWrFlBody (hb + 6)) ∧
    Q[hb + 2]? = some (sr2lnkrfWrFlBody (hb + 7)) ∧ Q[hb + 3]? = some (sr2lnkrfWrFlBody (hb + 8)) ∧
    Q[hb + 4]? = some (sr2lnkrfWrFlBody (hb + 9)) ∧
    Q[hb + 5]? = some (sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl eH) ∧
    Q[hb + 6]? = some (sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl eC) ∧
    Q[hb + 7]? = some (sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl eB) ∧
    Q[hb + 8]? = some (sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl eR) ∧
    Q[hb + 9]? = some (sr2lnkrexBody 7 6 (nl + 1) (nl + 2) nl eM) ∧
    (∀ j < 7, Q[hb + 10 + j]? = (sr2lnkrfPhLib L nc om (hb + 10) (nl + 1))[j]?) ∧
    Q[nl + 1]? = some srDivNatBody ∧ Q[nl + 2]? = some paPow2Body ∧ Q[nl]? = some srLog2Body ∧
    Q[i]? = some body := by
  obtain ⟨hlog, hdiv, hpow, hbody, hH⟩ := h
  have hl := sr2lnkrfdH_length L nc om nl hb mo np eH eC eB eR eM
  have g : ∀ j < 18, Q[hb + j]? = (sr2lnkrfdH L nc om nl hb mo np eH eC eB eR eM)[j]? :=
    fun j hj => hH j (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdiv, hpow, hlog, hbody⟩
  · rw [g 17 (by omega)]
    unfold sr2lnkrfdH
    rw [List.append_assoc, List.getElem?_append_right (by simp),
      List.getElem?_append_right (by simp [sr2lnkrfPh_lib_len])]
    simp [sr2lnkrfPh_lib_len]
  · rw [show hb = hb + 0 from rfl, g 0 (by omega)]; simp [sr2lnkrfdH]
  · rw [g 1 (by omega)]; simp [sr2lnkrfdH]
  · rw [g 2 (by omega)]; simp [sr2lnkrfdH]
  · rw [g 3 (by omega)]; simp [sr2lnkrfdH]
  · rw [g 4 (by omega)]; simp [sr2lnkrfdH]
  · rw [g 5 (by omega)]; simp [sr2lnkrfdH]
  · rw [g 6 (by omega)]; simp [sr2lnkrfdH]
  · rw [g 7 (by omega)]; simp [sr2lnkrfdH]
  · rw [g 8 (by omega)]; simp [sr2lnkrfdH]
  · rw [g 9 (by omega)]; simp [sr2lnkrfdH]
  · intro j hj
    rw [Nat.add_assoc, g (10 + j) (by omega)]
    simp only [sr2lnkrfdH, List.append_assoc]
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil]
    rw [show 10 + j - (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = j - 0 by omega]
    rw [Nat.sub_zero, List.getElem?_append_left (by simp [sr2lnkrfPh_lib_len]; omega)]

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
# `sr2lnkra_fr_done`: the `Φ` stage hypothesis of the entry (`ModSr2LayNestedKindRamFrDonePh`)

Prefix `sr2lnkrfd`. **`sr2lnkrfd_hPhi`**: for every memory `ν` that agrees with the record memory `μ1` from `PB + D` on,
the `Φ` library (top at `hb + 16`) meets the contract `hΦ` of `sr2lnkrfd_entry`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Ph

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
  (hX : Sr2lnkrbXOk L.nb nX ssX) {N : ℕ} {es : List ℕ} (hdom : S0.dom (es.map (srExchRate N)))

include hη hX hdom

theorem sr2lnkrfd_hPhi {lim : Limits} {Q : Program} {hb nl dp mo np : ℕ} {μ1 ν : ℕ → ℤ}
    {P PHI PB D FR POOL nP numJ numR nPv OUT : ℕ}
    (hLib : ∀ j < 7, Q[hb + 10 + j]? = (sr2lnkrfPhLib L nc om (hb + 10) (nl + 1))[j]?)
    (hdv : Q[nl + 1]? = some srDivNatBody)
    (hMF : Sr2lnkrfdMF μ1 PHI P FR POOL nP numJ numR nPv OUT (sr2lnkrfPar L nc η nX ssX N es))
    (hag : ∀ a, PB + D ≤ a → ν a = μ1 a) (hP : PB + D ≤ P)
    (hmo : mo = sr2lnkrmM L.nb) (hnp : sr2lnkrmM L.nb + 32 + L.nb ≤ np)
    (hPΦ : PHI + (sr2itPhi (sr2lnkfUs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
        (sr2lnkreΓ hk hL nc om η N es).phis).length ≤ P)
    (hsp : P + np + sr2lnkrfPhS L nc (sr2lnkreΓ hk hL nc om η N es).Kc ≤ lim.space)
    (hw : ((sr2lnkrfPhW L nc (sr2lnkreΓ hk hL nc om η N es).Kc + lim.space : ℕ) : ℤ) ≤ lim.word)
    (hd : dp + 2 + 2 < lim.depth) :
    Meets lim Q (hb + 16) (dp + 1 + 1) [((P + mo + 32 : ℕ) : ℤ), (PHI : ℤ), ((P + np : ℕ) : ℤ)] ν
      (sr2lnkrfPhT L nc (sr2lnkreΓ hk hL nc om η N es).Kc)
      fun r ν' => r = ((sr2itPhi (sr2lnkfUs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
          (sr2lnkreΓ hk hL nc om η N es).phis).length : ℤ) ∧
        Seg ν' PHI (sr2itPhi (sr2lnkfUs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
          (sr2lnkreΓ hk hL nc om η N es).phis) ∧ ∀ x < PHI, ν' x = ν x := by
  subst hmo
  have hsegν : Seg ν P (sr2lnkrfPar L nc η nX ssX N es) := by
    intro i hi
    rw [hag _ (by omega)]; exact hMF.seg i hi
  have hPΦ' : PHI + (sr2itPhi (sr2lnkfUs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
      (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).phis).length ≤ P := hPΦ
  have h := sr2lnkrfPh_meets (L := L) (nc := nc) (om := om) (hcap := sr2lnkp_caps hk hL nc) (η := η)
    (N := N) (es := es) (b := hb + 10) (iDiv := nl + 1) (dp := dp + 1 + 1) (μ := ν)
    (KS := P + sr2lnkrmM L.nb + 32) (PHI := PHI) (SC := P + np) hLib hdv
    (fun g hg => by
      have := sr2lnkrfd_ks hk hL nc om hη hX hdom hsegν hg
      rw [show P + sr2lnkrmM L.nb + 32 + g = P + (sr2lnkrmM L.nb + 32 + g) by omega]
      exact this)
    (Or.inr (by omega)) (by omega) (by omega) hsp hw hd
  exact h.mono le_rfl fun r ν' ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩

end Ph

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
# `sr2lnkra_fr_done`: the menu index (`ModSr2LayNestedKindRamFrDoneIx`)

Prefix `sr2lnkrfd`. The `ie` expression `sr2lnkrfdIeE 7 14 L.nb (sr2lnkrmM L.nb) (sr2lnkB L) tbl` over the table
`sr2lnkrfdIeTab L (sr2lnkpN L nc) (sr2lnkB L)`; its value `sr2lnkrfdIeV` and the menu fact `sr2lnkrfd_hie`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The menu index table of `(L, nc)` (`kb = sr2lnkB L` bits per copy count). -/
noncomputable def sr2lnkrfdIeTb (L : Sr2LaySpec) (nc : ℕ) : List ℕ :=
  sr2lnkrfdIeTab L (sr2lnkpN L nc) (sr2lnkB L)

/-- The `ie` expression of the header. -/
noncomputable def sr2lnkrfdIeX (L : Sr2LaySpec) (nc : ℕ) : Sr2lnkrexE :=
  sr2lnkrfdIeE 7 14 L.nb (sr2lnkrmM L.nb) (sr2lnkB L) (sr2lnkrfdIeTb L nc)

section Ix

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

/-- The value of the `ie` expression. -/
noncomputable def sr2lnkrfdIeV : ℕ :=
  (sr2lnkrfdIeTb L nc).getD (sr2lnkrfdIeCode (2 ^ sr2lnkB L) L.nb (sr2lnkreΓ hk hL nc om η N es).ks) 0

/-- **The menu index** is the index of the instance entry. -/
theorem sr2lnkrfd_hie (hnc : 0 < nc) (hdom : S0.dom (sr2lnksXs N es))
    (hLr : (sr2lnkK L : ℝ) * sr2lnkBp L nc ≤ sr2lnksLr L η N) :
    (sr2lnkMenu L (sr2lnkpN L nc))[sr2lnkrfdIeV hk hL nc om (η := η) (N := N) (es := es)]? =
      some (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) := by
  have hks := (sr2lnks_group hL hnc hdom hLr).2.1
  have hmem := sr2lnks_ent_mem (n := sr2lnkpN L nc) hL hnc hdom hLr
  have := sr2lnkrfdIe_get L (sr2lnkpN L nc) (kb := sr2lnkB L) (sr2lnksKs L nc η N es)
    (sr2lnkreΓ hk hL nc om η N es).ks
    (fun j h => by rw [sr2lnks_geo_ks]; simp [sr2lnklmKs, h])
    (fun j => lt_of_le_of_lt (hks j) (Nat.lt_two_pow_self)) hmem
  exact this

end Ix

/-- The time of the `ie` word. -/
noncomputable def sr2lnkrfdIeT (L : Sr2LaySpec) (nc : ℕ) : ℕ :=
  15 * ((sr2lnkrfdIeTb L nc).length + 1) + 50 + L.nb * (350 + 30 * (sr2lnkB L * L.nb))

section Ix2

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
  (hX : Sr2lnkrbXOk L.nb nX ssX) {N : ℕ} {es : List ℕ} (hdom : S0.dom (es.map (srExchRate N)))

include hη hX hdom

set_option maxHeartbeats 4000000 in
/-- **The `ie` judgement** (the hypothesis `hIe` of `sr2lnkrfd_vH`). -/
theorem sr2lnkrfd_hIe {W : ℤ} {S PB D : ℕ} {μ : ℕ → ℤ} {PHI P FR POOL nP numJ numR nPv OUT : ℕ}
    (hF : Sr2lnkrfdMF μ PHI P FR POOL nP numJ numR nPv OUT (sr2lnkrfPar L nc η nX ssX N es))
    (hPB : PHI + 14 ≤ PB) (hP : PB + D ≤ P) (SW : (S : ℤ) ≤ W)
    (kS : P + (sr2lnkrmM L.nb + 32) + L.nb ≤ S)
    (hcode : ((sr2lnkrfdIeCode (2 ^ sr2lnkB L) L.nb (sr2lnkreΓ hk hL nc om η N es).ks : ℕ) : ℤ) ≤ W)
    (hpw : ((2 ^ (sr2lnkB L * L.nb) + sr2lnkB L * L.nb + 1 : ℕ) : ℤ) ≤ W) (hnb : (L.nb : ℤ) + 1 ≤ W)
    (hM : ((sr2lnkrmM L.nb + 32 : ℕ) : ℤ) ≤ W) (hT : ∀ y ∈ sr2lnkrfdIeTb L nc, (y : ℤ) ≤ W)
    (hlen : ((sr2lnkrfdIeTb L nc).length : ℤ) ≤ W) :
    ∀ ν : ℕ → ℤ, Sr2lnkrfWrDrRd OUT PHI PB D μ ν → ∀ l₂ < 12,
      Sr2lnkrexG W S PB D ν (sr2lnkrfdIeX L nc)
        (sr2lnkrfdE14 hk hL nc om (η := η) (N := N) (es := es) 0 l₂ PHI PB P FR)
        (sr2lnkrfdIeV hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkrfdIeT L nc) := by
  intro ν hν l₂ _
  have hF' := hF.rd hν hPB hP
  exact Sr2lnkrexG.sr2lnkrfdIe_g (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := sr2lnkrfdE14 hk hL nc om (η := η) (N := N) (es := es) 0 l₂ PHI PB P FR)
    (lP := 7) (lv := 14) (nb := L.nb) (M := sr2lnkrmM L.nb) (kb := sr2lnkB L) (P := P)
    (tbl := sr2lnkrfdIeTb L nc) (f := (sr2lnkreΓ hk hL nc om η N es).ks)
    (by simp [sr2lnkrfdE14]) (by norm_num) (by simp [sr2lnkrfdE14]) kS
    (fun j hj => Or.inr (by omega))
    (fun j hj => by
      have := sr2lnkrfd_ks hk hL nc om hη hX hdom hF'.seg hj
      rw [show P + (sr2lnkrmM L.nb + 32) + j = P + (sr2lnkrmM L.nb + 32 + j) by omega]; exact this)
    SW hcode hpw hnb hM hT hlen

end Ix2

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
# `sr2lnkra_fr_done`: the common word bound `Zb` of the numeric side conditions (`ModSr2LayNestedKindRamFrDoneNm`)

Prefix `sr2lnkrfd`. Every word bound of the header/PCL/BIN/ROW/MID instances (`sr2lnkrfd_v*`) is a
consequence of

  `sr2lnkrfdNmC * sr2lnkrfdNmZ … ≤ lim.word`            (`C = sr2lnkrfdNmC`)

and the size facts `X`-bounds. `Zb = sr2lnkrfdNmZ t Kc nT nF nB PA pO pV pA pR pM pJ q0 q1 q2 u0 u1 u2 X wm cst nb`:
`t = sr2lnksT`, `Kc`, `nT nF nB` = `nTag nFam nBlk` of the split at `t`, `pO pV pA pR pM pJ` = `.prod` of the
families `sr2lnkrfdFO sr2lnkreFV sr2lnkreFA sr2lnkrfdFR sr2lnkrfdFM sr2lnkrfdFJ` (`bs Λ t Kc ks`),
`PA = Γ.PA t`, `q0 q1 q2 = sr2lnkrfdPrV 0 1 2`, `u0 u1 u2 = ∏ g<nb, UL κ g ^ ks g`, `X` the time parameter
(a function of `(N, es)` only), `wm = sr2lnkrfdWm L nc`, `cst = sr2lnkrfdNmCst L nc`, `nb = L.nb`.
Size facts to supply: `numR, numJ, nP, nPv, PA ≤ X`, `nBin, nRow, nMid ≤ X` (header words), `N ≥ N0`.
-/

namespace APSPResearch.Modular.SharedRows

/-- The constant multiplier of `Zb`. -/
def sr2lnkrfdNmC : ℕ := 4000

/-- The constants of the `ie` word: table, code range. -/
noncomputable def sr2lnkrfdNmCie (L : Sr2LaySpec) (nc : ℕ) : ℕ :=
  (2 ^ sr2lnkB L) ^ L.nb + sr2lnkB L * L.nb + (sr2lnkrfdIeTb L nc).sum + (sr2lnkrfdIeTb L nc).length +
    sr2lnkrmM L.nb + L.nb + 100

/-- The constants of `(L, nc)`: memory offsets, the radix lists, the `ie` table. -/
noncomputable def sr2lnkrfdNmCst (L : Sr2LaySpec) (nc : ℕ) : ℕ :=
  1 + sr2lnkrmM L.nb + 40 * L.nb + (sr2lnkrfdUL L nc 0).sum + (sr2lnkrfdUL L nc 1).sum +
    (sr2lnkrfdUL L nc 2).sum + sr2lnkrfdNmCie L nc

/-- **The bound `Zb`.** -/
def sr2lnkrfdNmZ (t Kc nT nF nB PA pO pV pA pR pM pJ q0 q1 q2 u0 u1 u2 X wm cst nb : ℕ) : ℕ :=
  1 + cst + t + Kc + t * nb + t * nb * Kc + nT + nF + nB + PA + pO + pV + pA + pR + pM + pJ +
    q0 + q1 + q2 + u0 + u1 + u2 + X + X * X + 2 ^ wm + wm

section Zo

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- **`Zb` of the instance `(η, N, es)`**, with the time parameter `X`. -/
noncomputable def sr2lnkrfdNmZo (X : ℕ) : ℕ :=
  sr2lnkrfdNmZ (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
    ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es))
    ((sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es))
    ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es))
    ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es))
    ((sr2lnkrfdFO L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
      (sr2lnkreΓ hk hL nc om η N es).ks).prod
    ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
      (sr2lnkreΓ hk hL nc om η N es).ks).prod
    ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
      (sr2lnkreΓ hk hL nc om η N es).ks).prod
    ((sr2lnkrfdFR L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
      (sr2lnkreΓ hk hL nc om η N es).ks).prod
    ((sr2lnkrfdFM L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
      (sr2lnkreΓ hk hL nc om η N es).ks).prod
    ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
      (sr2lnkreΓ hk hL nc om η N es).ks).prod
    (sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 0)
    (sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 1)
    (sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 2)
    (∏ g ∈ Finset.range L.nb, (sr2lnkrfdUL L nc 0).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g)
    (∏ g ∈ Finset.range L.nb, (sr2lnkrfdUL L nc 1).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g)
    (∏ g ∈ Finset.range L.nb, (sr2lnkrfdUL L nc 2).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g)
    X (sr2lnkrfdWm L nc) (sr2lnkrfdNmCst L nc) L.nb

end Zo

/-- **Every atom is `≤ Zb`** (all facts with coefficient `1`, for `omega`). -/
theorem sr2lnkrfdNmZ_atoms {L : Sr2LaySpec} {nc Z t Kc nT nF nB PA pO pV pA pR pM pJ q0 q1 q2 u0 u1 u2 X wm : ℕ}
    (hZ : Z = sr2lnkrfdNmZ t Kc nT nF nB PA pO pV pA pR pM pJ q0 q1 q2 u0 u1 u2 X wm
      (sr2lnkrfdNmCst L nc) L.nb) :
    1 ≤ Z ∧ t ≤ Z ∧ Kc ≤ Z ∧ t * L.nb ≤ Z ∧ t * L.nb * Kc ≤ Z ∧ nT ≤ Z ∧ nF ≤ Z ∧ nB ≤ Z ∧
    PA ≤ Z ∧ pO ≤ Z ∧ pV ≤ Z ∧ pA ≤ Z ∧ pR ≤ Z ∧ pM ≤ Z ∧ pJ ≤ Z ∧ q0 ≤ Z ∧ q1 ≤ Z ∧ q2 ≤ Z ∧
    u0 ≤ Z ∧ u1 ≤ Z ∧ u2 ≤ Z ∧ X ≤ Z ∧ X * X ≤ Z ∧ 2 ^ wm ≤ Z ∧ wm ≤ Z ∧ L.nb ≤ Z ∧
    sr2lnkrmM L.nb ≤ Z ∧ (sr2lnkrfdUL L nc 0).sum ≤ Z ∧ (sr2lnkrfdUL L nc 1).sum ≤ Z ∧
    (sr2lnkrfdUL L nc 2).sum ≤ Z ∧ t + Kc + nT + nF + nB ≤ Z ∧
    sr2lnkrfdNmCie L nc ≤ Z := by
  have h2 : 0 < 2 ^ wm := by positivity
  subst hZ
  unfold sr2lnkrfdNmZ sr2lnkrfdNmCst
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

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
# `sr2lnkra_fr_done`: the frame location (`ModSr2LayNestedKindRamFrDoneFl`)

Prefix `sr2lnkrfd`. `sr2lnkrfd_frameLoc`: the tables written by the driver (header values `sr2lnkrfdHvI`,
`tag + PA·v`, the three encodings) give `Sr2lcFrameLoc` of the instance frame `sr2lnkdFrame`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

section Fl

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

theorem sr2lnkrfd_hv_prod_PO :
    ((sr2lnkrfdFO L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod =
      (sr2lnkreΓ hk hL nc om η N es).PO (sr2lnksT L nc η N es) := by
  rw [(sr2lnkrfdFO_H hk hL nc om η N es).bs]; rfl

theorem sr2lnkrfd_hv_prod_PV :
    ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod =
      (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es) := by
  rw [(sr2lnkrfdFV_H hk hL nc om η N es).bs]; rfl

theorem sr2lnkrfd_hv_prod_PA :
    ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod =
      (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) := by
  rw [(sr2lnkrfdFA_H hk hL nc om η N es).bs]; rfl

theorem sr2lnkrfd_hv_prod_PR :
    ((sr2lnkrfdFR L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod =
      (sr2lnkreΓ hk hL nc om η N es).PR (sr2lnksT L nc η N es) := by
  rw [(sr2lnkrfdFR_H hk hL nc om η N es).bs]; rfl

theorem sr2lnkrfd_hv_prod_PM :
    ((sr2lnkrfdFM L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod =
      (sr2lnkreΓ hk hL nc om η N es).PM (sr2lnksT L nc η N es) := by
  rw [(sr2lnkrfdFM_H hk hL nc om η N es).bs]; rfl

theorem sr2lnkrfd_hv_prod_PJ :
    ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod =
      (sr2lnkreΓ hk hL nc om η N es).PJ (sr2lnksT L nc η N es) := by
  rw [(sr2lnkrfdFJ_H hk hL nc om η N es).bs]; rfl

set_option maxHeartbeats 8000000 in
/-- **The frame location** of the written tables. -/
theorem sr2lnkrfd_frameLoc {numR numJ nP nPv OUT PCL BIN ROW MID PHI END ieV : ℕ} {μ' : ℕ → ℤ}
    (π : Fin numJ → Fin nP)
    (φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) →
      Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es))
    (hnPv : nPv = sr2lnkdNPv L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es nP)
    (hie : (sr2lnkMenu L (sr2lnkpN L nc))[ieV]? = some (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
    (aOf : ℕ → ℕ) (haOf : ∀ j : Fin numJ, aOf j = (π j).val)
    (tabs : Sr2lnkrfWrDrTabs μ' numR numJ nPv OUT PCL BIN ROW MID
      (fun _ l₂ => sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es) ieV OUT numR numJ nPv nP l₂)
      (fun v a => (sr2lnkreΓ hk hL nc om η N es).tag (sr2lnksT L nc η N es) a +
        (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) * v)
      (fun v a => sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) 0) (sr2lnksT L nc η N es)
        ((sr2lnkreΓ hk hL nc om η N es).outerN ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
          (sr2lnksT L nc η N es) numR v a)
        (sr2lnkrfdGd (sr2lnkreΓ hk hL nc om η N es) 0 (sr2lnksT L nc η N es) v a))
      (fun v a => sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) 1) (sr2lnksT L nc η N es)
        ((sr2lnkreΓ hk hL nc om η N es).rpreN (sr2lnksT L nc η N es) v a)
        (sr2lnkrfdGd (sr2lnkreΓ hk hL nc om η N es) 1 (sr2lnksT L nc η N es) v a))
      (fun v j => sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) 2) (sr2lnksT L nc η N es)
        ((sr2lnkreΓ hk hL nc om η N es).mpreN (sr2lnksT L nc η N es) (j / nP) (aOf j))
        (sr2lnkrfdGd (sr2lnkreΓ hk hL nc om η N es) 2 (sr2lnksT L nc η N es) v (aOf j))))
    (hPCL : PCL = OUT + 12) (hBIN : BIN = PCL + numR * nPv) (hROW : ROW = BIN + numR * nPv)
    (hMID : MID = ROW + numR * nPv) (hPHI : PHI = MID + numR * numJ)
    (hphi : Seg μ' PHI (sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es
      (numR := numR) π φ).Φ)
    (hEND : PHI + (sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es
      (numR := numR) π φ).Φ.length ≤ END) :
    Sr2lcFrameLoc μ' OUT END (sr2lnkMenu L (sr2lnkpN L nc))
      (sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es (numR := numR) π φ) := by
  subst hnPv
  have hd := tabs.hd
  have hA0 : (∏ g ∈ range L.nb, (sr2lnkrfdUL L nc 0).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g) =
      (sr2lnkfA (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)).prod := by
    rw [← sr2lnkrfd_bs_prod (hcap := sr2lnkp_caps hk hL nc) (om := om) (η := η) (N := N) (es := es)
      (by norm_num)]; simp [sr2lnkrfdBs]
  have hC0 : (∏ g ∈ range L.nb, (sr2lnkrfdUL L nc 1).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g) =
      (sr2lnkfC (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)).prod := by
    rw [← sr2lnkrfd_bs_prod (hcap := sr2lnkp_caps hk hL nc) (om := om) (η := η) (N := N) (es := es)
      (by norm_num)]; simp [sr2lnkrfdBs]
  have hB0 : (∏ g ∈ range L.nb, (sr2lnkrfdUL L nc 2).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g) =
      (sr2lnkfB (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)).prod := by
    rw [← sr2lnkrfd_bs_prod (hcap := sr2lnkp_caps hk hL nc) (om := om) (η := η) (N := N) (es := es)
      (by norm_num)]; simp [sr2lnkrfdBs]
  refine sr2lnkrf_frameLoc (ie := ieV) (BIN := BIN) (ROW := ROW) (MID := MID) (PHI := PHI) (PCL := PCL)
    hie ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hphi ?_ ?_ ?_ ?_ ?_ ?_
  · have := hd 0 (by norm_num)
    simpa [sr2lnkrfdHvI, sr2lnkrfdHv] using this
  · have := hd 1 (by norm_num)
    simpa [sr2lnkrfdHvI, sr2lnkrfdHv, sr2lnkdFrame, sr2lnkfFrame] using this
  · have := hd 2 (by norm_num)
    simp only [sr2lnkrfdHvI, sr2lnkrfdHv, sr2lnkrfdPrV, sr2lnkrfd_hv_prod_PO hk hL nc om,
      sr2lnkrfd_hv_prod_PV hk hL nc om, sr2lnkrfd_hv_prod_PA hk hL nc om, hA0] at this
    rw [this]; rfl
  · have := hd 3 (by norm_num)
    simp only [sr2lnkrfdHvI, sr2lnkrfdHv, sr2lnkrfdPrV, sr2lnkrfd_hv_prod_PR hk hL nc om, hC0] at this
    rw [this]; rfl
  · have := hd 4 (by norm_num)
    simp only [sr2lnkrfdHvI, sr2lnkrfdHv, sr2lnkrfdPrV, sr2lnkrfd_hv_prod_PM hk hL nc om,
      sr2lnkrfd_hv_prod_PJ hk hL nc om, hB0] at this
    rw [this]; rfl
  · have := hd 5 (by norm_num)
    simp only [sr2lnkrfdHvI, sr2lnkrfdHv] at this
    rw [this, hBIN, hPCL] <;> push_cast <;> try ring_nf
  · have := hd 6 (by norm_num)
    simp only [sr2lnkrfdHvI, sr2lnkrfdHv] at this
    rw [this, hROW, hBIN, hPCL] <;> push_cast <;> try ring_nf
  · have := hd 7 (by norm_num)
    simp only [sr2lnkrfdHvI, sr2lnkrfdHv] at this
    rw [this, hMID, hROW, hBIN, hPCL] <;> push_cast <;> try ring_nf
  · have := hd 8 (by norm_num)
    simp only [sr2lnkrfdHvI, sr2lnkrfdHv] at this
    rw [this, hPHI, hMID, hROW, hBIN, hPCL] <;> push_cast <;> try ring_nf
  · have := hd 9 (by norm_num)
    simp only [sr2lnkrfdHvI, sr2lnkrfdHv, sr2lnkrfd_hv_prod_PA hk hL nc om] at this
    rw [this]; simp [sr2lnkdFrame, sr2lnkfFrame, Sr2lnklGeo.addr, Nat.mul_comm]
  · have := hd 10 (by norm_num)
    simp only [sr2lnkrfdHvI, sr2lnkrfdHv] at this
    rw [this, hPCL]
  · have := hd 11 (by norm_num)
    simp only [sr2lnkrfdHvI, sr2lnkrfdHv, sr2lnkrfd_hv_prod_PO hk hL nc om,
      sr2lnkrfd_hv_prod_PV hk hL nc om, sr2lnkrfd_hv_prod_PA hk hL nc om] at this
    rw [this]; rfl
  · intro v a
    have := tabs.cls v v.isLt a a.isLt
    rw [Nat.add_assoc, this]; rfl
  · intro v a
    have := tabs.bin v v.isLt a a.isLt
    rw [Nat.add_assoc, this]
    simp [sr2lnkdFrame, sr2lnkfFrame, Sr2lnklGeo.addr, Sr2lnkfAddr.binN, sr2lnkrfdBs]
    refine congrArg (sr2lnkfEnc _ _ _) ?_
    funext s g; simp [sr2lnkrfdGd]
  · intro v a
    have := tabs.row v v.isLt a a.isLt
    rw [Nat.add_assoc, this]
    simp [sr2lnkdFrame, sr2lnkfFrame, Sr2lnklGeo.addr, Sr2lnkfAddr.rowN, sr2lnkrfdBs]
    refine congrArg (sr2lnkfEnc _ _ _) ?_
    funext s g; simp [sr2lnkrfdGd]
  · intro v j
    have := tabs.mid v v.isLt j j.isLt
    rw [Nat.add_assoc, this, haOf j]
    simp [sr2lnkdFrame, sr2lnkfFrame, Sr2lnklGeo.addr, Sr2lnkfAddr.midN, sr2lnkrfdBs]
    refine congrArg (sr2lnkfEnc _ _ _) ?_
    funext s g; simp [sr2lnkrfdGd]; rfl
  · omega
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, hEND⟩


end Fl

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
# `sr2lnkra_fr_done`: numeric side conditions, common part (`ModSr2LayNestedKindRamFrDoneN2a`)

Prefix `sr2lnkrfd`. `sr2lnkrfdZ2` = N1's `sr2lnkrfdNmZ` at the instance; `Sr2lnkrfdAt`: its atoms are `≤ Z2`;
`sr2lnkrfdN2K`: the further constants of the kind folds (lengths and sums of the lookup lists);
`sr2lnkrfd_KH_nums`: the `Sr2lnkrfdKH` structure from `P + 2 Z2 + K2 ≤ S`, `4000 Z2 ≤ W`, `S ≤ W`.
-/

namespace APSPResearch.Modular.SharedRows

section N2a

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

/-- **`Zb`** of the instance (N1's `sr2lnkrfdNmZ`); `X` the time parameter. -/
noncomputable def sr2lnkrfdZ2 (X : ℕ) : ℕ :=
  sr2lnkrfdNmZ (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
      ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es))
      ((sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es))
      ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es))
      ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es))
      ((sr2lnkrfdFO L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkrfdFR L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkrfdFM L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      (sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 0)
      (sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 1)
      (sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 2)
      (∏ g ∈ Finset.range L.nb, (sr2lnkrfdUL L nc 0).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g)
      (∏ g ∈ Finset.range L.nb, (sr2lnkrfdUL L nc 1).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g)
      (∏ g ∈ Finset.range L.nb, (sr2lnkrfdUL L nc 2).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g)
      X (sr2lnkrfdWm L nc) (sr2lnkrfdNmCst L nc) L.nb

omit hk hL in
/-- The further constants (lengths and sums of the lookup lists, table constants). -/
noncomputable def sr2lnkrfdN2K : ℕ :=
  (sr2lnkrfdDN L nc).length + (sr2lnkrfdDN L nc).sum + (sr2lnkrfW12Tab L nc om).length +
  (sr2lnkrfW12Tab L nc om).sum + (sr2lnkrfW12Meta L nc).length + (sr2lnkrfW12Meta L nc).sum +
  (sr2lnkrfdUL L nc 0).length + (sr2lnkrfdUL L nc 1).length + (sr2lnkrfdUL L nc 2).length

/-- The atoms of `Z2`. -/
structure Sr2lnkrfdAt (X Z : ℕ) : Prop where
  one : 1 ≤ Z
  s1 : sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc + sr2lnksT L nc η N es +
    (sr2lnkreΓ hk hL nc om η N es).Kc + sr2lnkrmM L.nb + 40 * L.nb + 1 ≤ Z
  s2 : sr2lnksT L nc η N es + (sr2lnkreΓ hk hL nc om η N es).Kc +
    (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) +
    (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es) +
    (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) ≤ Z
  mo : sr2lnkrmM L.nb ≤ Z
  nb : 40 * L.nb ≤ Z
  ul0 : (sr2lnkrfdUL L nc 0).sum ≤ Z
  ul1 : (sr2lnkrfdUL L nc 1).sum ≤ Z
  ul2 : (sr2lnkrfdUL L nc 2).sum ≤ Z
  t : sr2lnksT L nc η N es ≤ Z
  Kc : (sr2lnkreΓ hk hL nc om η N es).Kc ≤ Z
  tnb : sr2lnksT L nc η N es * L.nb ≤ Z
  tnbKc : sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc ≤ Z
  nT : (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) ≤ Z
  nF : (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es) ≤ Z
  nB : (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) ≤ Z
  PA : (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) ≤ Z
  pO : ((sr2lnkrfdFO L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ Z
  pV : ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ Z
  pA : ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ Z
  pR : ((sr2lnkrfdFR L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ Z
  pM : ((sr2lnkrfdFM L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ Z
  pJ : ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ Z
  Xa : X ≤ Z
  XXa : X * X ≤ Z
  p2 : 2 ^ sr2lnkrfdWm L nc ≤ Z
  wm : sr2lnkrfdWm L nc ≤ Z

/-- Put all atom facts into the context. -/
macro "n2at" A:ident : tactic =>
  `(tactic| (have := ($A).one; have := ($A).s1; have := ($A).s2; have := ($A).mo; have := ($A).nb; have := ($A).ul0; have := ($A).ul1; have := ($A).ul2; have := ($A).t; have := ($A).Kc; have := ($A).tnb; have := ($A).tnbKc; have := ($A).nT; have := ($A).nF; have := ($A).nB; have := ($A).PA; have := ($A).pO; have := ($A).pV; have := ($A).pA; have := ($A).pR; have := ($A).pM; have := ($A).pJ; have := ($A).Xa; have := ($A).XXa; have := ($A).p2; have := ($A).wm))

theorem sr2lnkrfdZ2_at (X : ℕ) :
    Sr2lnkrfdAt hk hL nc om (η := η) (N := N) (es := es) X (sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X) := by
  have hp2 : 0 < 2 ^ sr2lnkrfdWm L nc := by positivity
  unfold sr2lnkrfdZ2 sr2lnkrfdNmZ sr2lnkrfdNmCst
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals omega

theorem sr2lnkrfdFV_wl_length : (sr2lnkreFV L nc).wl.length = 2 * L.nb := by simp [sr2lnkreFV]
theorem sr2lnkrfdFA_wl_length : (sr2lnkreFA L nc).wl.length = 5 * L.nb := by simp [sr2lnkreFA]
theorem sr2lnkrfdFT_wl_length : (sr2lnkreFT L nc).wl.length = 2 * L.nb := by simp [sr2lnkreFT]
theorem sr2lnkrfdFF_wl_length : (sr2lnkreFF L nc).wl.length = 2 * L.nb := by simp [sr2lnkreFF]
theorem sr2lnkrfdFO_wl_length : (sr2lnkrfdFO L nc).wl.length = 2 * L.nb := by simp [sr2lnkrfdFO]
theorem sr2lnkrfdFR_wl_length : (sr2lnkrfdFR L nc).wl.length = 2 * L.nb := by simp [sr2lnkrfdFR]
theorem sr2lnkrfdFM_wl_length : (sr2lnkrfdFM L nc).wl.length = 4 * L.nb := by simp [sr2lnkrfdFM]
theorem sr2lnkrfdFJ_wl_length : (sr2lnkrfdFJ L nc).wl.length = L.nb := by simp [sr2lnkrfdFJ]
theorem sr2lnkreHY_length' : (sr2lnkreHY L nc).length = 2 * L.nb := by simp [sr2lnkreHY]

set_option maxHeartbeats 8000000 in
/-- **The kind-fold bundle** from the word bound and the space bound. -/
theorem sr2lnkrfd_KH_nums {κ : ℕ} (hκ : κ < 3) {W : ℤ} {S P X : ℕ}
    (hSW : (S : ℤ) ≤ W)
    (hZW : ((4000 * sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X : ℕ) : ℤ) ≤ W)
    (hS : P + 5 * sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X +
      sr2lnkrfdN2K nc om ≤ S) :
    Sr2lnkrfdKH L nc om κ W (sr2lnkreΓ hk hL nc om η N es) (sr2lnkreFV L nc) (sr2lnkreFA L nc)
      (sr2lnkreΛ L) (sr2lnkrfdWm L nc) P (sr2lnksT L nc η N es) X S := by
  have A := sr2lnkrfdZ2_at hk hL nc om (η := η) (N := N) (es := es) X
  n2at A
  generalize sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X = Z at *
  have hp2 : 0 < 2 ^ sr2lnkrfdWm L nc := by positivity
  unfold sr2lnkrfdN2K at hS
  have hs : ∀ y ∈ sr2lnkrfdUL L nc κ, y ≤ Z := by
    intro y hy
    have := List.le_sum_of_mem hy
    interval_cases κ <;> omega
  have hnb := hL.nb_pos
  have u0 := sr2lnkrfdUL_length (L := L) nc 0 (by norm_num)
  have u1 := sr2lnkrfdUL_length (L := L) nc 1 (by norm_num)
  have u2 := sr2lnkrfdUL_length (L := L) nc 2 (by norm_num)
  have hlen : (sr2lnkrfdUL L nc κ).length = L.nb := sr2lnkrfdUL_length nc κ hκ
  have l1 := sr2lnkrfdFV_wl_length (L := L) nc
  have l2 := sr2lnkrfdFA_wl_length (L := L) nc
  have e1 : (sr2lnkreΛ L).G = L.nb := rfl
  have e2 : (sr2lnkreΛ L).kOff = sr2lnkrmM L.nb + 32 := rfl
  refine ⟨hSW, ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun g hg => sr2lnkrfd_ULpos nc (sr2lnkp_caps hk hL nc) hκ (by rwa [e1] at hg)⟩
  · rw [e1, e2]; omega
  · have := List.le_sum_of_mem hy; interval_cases κ <;> omega
  · have := List.le_sum_of_mem hy; omega
  · have := List.le_sum_of_mem hy; omega
  · have := List.le_sum_of_mem hy; omega
  · refine le_trans ?_ hZW
    unfold sr2lnkrtEdDwB sr2lnkrexrB
    rw [e1, l1]
    exact_mod_cast (by omega : _ ≤ 4000 * Z)
  · refine le_trans ?_ hZW
    unfold sr2lnkrtEdDwB sr2lnkrexrB
    rw [e1, l2]
    exact_mod_cast (by omega : _ ≤ 4000 * Z)
  · refine le_trans ?_ hZW; rw [e1]; exact_mod_cast (by omega : _ ≤ 4000 * Z)
  · refine le_trans ?_ hZW; rw [e1]; exact_mod_cast (by omega : _ ≤ 4000 * Z)
  · refine le_trans ?_ hZW; exact_mod_cast (by omega : _ ≤ 4000 * Z)
  · refine le_trans ?_ hZW; rw [e1]; exact_mod_cast (by omega : _ ≤ 4000 * Z)
  · refine le_trans ?_ hZW; exact_mod_cast (by omega : _ ≤ 4000 * Z)

end N2a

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
# `sr2lnkra_fr_done`: the BIN bundle with a general donor-word bound `Wm` (`ModSr2LayNestedKindRamFrDoneN2e`)

Prefix `sr2lnkrfd`. `sr2lnkrfd_SvH'`, `sr2lnkrfd_W5B'`, `sr2lnkrfd_hSv'`, `sr2lnkrfd_vB'` are copies of the unprimed
theorems with the table word bound `sr2lnkreTbW L nc om` replaced by a variable `Wm` (the condition `cwW :
FV.prod + 2^wm * FA.prod <= sr2lnkreTbW` is false for large `N`). `sr2lnkre_XTB'`: `Sr2lnkrtEdXTB` for any `Wm >= TbW`
(hypothesis `TbK + Wm <= M`). The package must use the primed theorems.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section XTB

variable {L : Sr2LaySpec} (nc : ℕ) (om : Sr2lnkxOm L nc)

theorem sr2lnkre_XTB' {Dm M Wm : ℕ} (hWm0 : sr2lnkreTbW L nc om ≤ Wm)
    (hM : sr2lnkreTbK L nc om Dm + Wm ≤ M) :
    Sr2lnkrtEdXTB (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (6 * L.nb) Dm Wm
      (sr2lnkreTbR L nc) M where
  tab y hy := (List.le_sum_of_mem hy).trans hWm0
  tabl := by unfold sr2lnkreTbK at hM; omega
  mt y hy := by
    have := List.le_sum_of_mem hy
    unfold sr2lnkreTbK at hM; omega
  mtl := by unfold sr2lnkreTbK at hM; omega
  R1 j hj := by
    have := sr2lnkrf_meta_get L nc (g := j / 6) (κ := j % 6) (by omega) (Nat.mod_lt _ (by norm_num))
    have e : 6 * (j / 6) + j % 6 = j := by omega
    rw [e] at this
    rw [this.2.2]; exact sr2lnkrtEdX_TR_pos L nc _ _
  Rm j hj := by
    have := sr2lnkrf_meta_get L nc (g := j / 6) (κ := j % 6) (by omega) (Nat.mod_lt _ (by norm_num))
    have e : 6 * (j / 6) + j % 6 = j := by omega
    rw [e] at this
    rw [this.2.2]
    exact Finset.single_le_sum (f := fun j => sr2lnkrfTR L nc (j / 6) (j % 6)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hj)
  bd j hj := by
    have := sr2lnkrf_meta_get L nc (g := j / 6) (κ := j % 6) (by omega) (Nat.mod_lt _ (by norm_num))
    have e : 6 * (j / 6) + j % 6 = j := by omega
    rw [e] at this
    rw [this.1, this.2.1, this.2.2]
    have h := Finset.single_le_sum (f := fun j => 16 * (Dm + sr2lnkrfTR L nc (j / 6) (j % 6) + 2) + 3 * j + 2 +
      sr2lnkrfTOff L nc (j / 6) (j % 6) +
      sr2lnkrfTR L nc (j / 6) (j % 6) * 2 ^ sr2lnkrfTW L nc (j / 6) (j % 6) + sr2lnkreTbW L nc om)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
    unfold sr2lnkreTbK at hM
    omega

end XTB

section SvH

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
  (hX : Sr2lnkrbXOk L.nb nX ssX) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))

include hη hX hdom

theorem sr2lnkrfd_SvH' {W : ℤ} {Wm : ℕ} {Sp PB D C P FR POOL M X Dm PA t Kc nT nF nB : ℕ} {ν : ℕ → ℤ}
    {ks dg : ℕ → ℕ} {wm : ℕ} (hwmG : sr2lnkreWm L nc ≤ wm)
    (ht : t = sr2lnksT L nc η N es) (hKc : Kc = (sr2lnkreΓ hk hL nc om η N es).Kc)
    (hnT : nT = (sr2lnkreZ hk hL nc om η N es).nTag t)
    (hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam t)
    (hnB : nB = (sr2lnkreZ hk hL nc om η N es).nBlk t)
    (hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks)
    (hPA : PA = (sr2lnkreΓ hk hL nc om η N es).PA t)
    (hseg : Seg ν P (sr2lnkrfPar L nc η nX ssX N es))
    (SW : (Sp : ℤ) ≤ W) (MW : (M : ℤ) ≤ W)
    (C6 : ν (C + 6) = P) (C7 : ν (C + 7) = FR)
    (CS : C + 17 < Sp) (PS : P + (sr2lnkrmM L.nb + 14) < Sp)
    (Cout : ∀ k < 18, C + k < PB ∨ PB + D ≤ C + k) (Pout : PB + D ≤ P) (FRS : FR + nB * (nT + nF) ≤ Sp)
    (bd : t + Kc + nT + nF + nB ≤ M)
    (B : Sr2lnkrtEdW5B W (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
      (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreΛ L) t Kc ks X (wm) M Dm
      Wm (sr2lnkreTbR L nc))
    (kS : P + (sr2lnkrmM L.nb + 32) + L.nb ≤ Sp) (Kc0 : 0 < Kc) (SM : Sp ≤ M) (C8 : ν (C + 8) = POOL)
    (POOLS : POOL + 1 ≤ Sp) (PA1 : 1 ≤ PA)
    (hFR : FR + nB * (nT + nF) ≤ PB ∨ PB + D ≤ FR)
    (hdg : ∀ i < nB * (nT + nF), ν (FR + i) = (dg i : ℤ)) (hdD : ∀ i < nB * (nT + nF), dg i ≤ Dm)
    (hb : nT + nF + 2 * nB ≤ M) (hb3 : 3 * nB + 8 ≤ M)
    (WTx : ((16 * (sr2lnkrtEdStM (t * (sr2lnkreΛ L).G * Kc * 5) (t * (sr2lnkreΛ L).G * Kc * 2) Kc
      (sr2lnkreΛ L).G t (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (wm)
      ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod ((sr2lnkreFT L nc).bs (sr2lnkreΛ L) t Kc ks).prod X +
      (sr2lnkreHY L nc).length) : ℕ) : ℤ) ≤ W)
    (WTg : ((16 * sr2lnkrtEdStM (t * (sr2lnkreΛ L).G * Kc * 5) 0 Kc (sr2lnkreΛ L).G t
      (sr2lnkreFA L nc).wl.length 0 (wm) ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod 0 X :
      ℕ) : ℤ) ≤ W)
    (WPV : ((sr2lnkrexrB (t * (sr2lnkreΛ L).G * Kc * (sr2lnkreFV L nc).nk) Kc (sr2lnkreΛ L).G
      (sr2lnkreFV L nc).nk (sr2lnkreFV L nc).wl.length (wm) +
      t * (sr2lnkreΛ L).G * Kc * (sr2lnkreFV L nc).nk + t * (sr2lnkreΛ L).G * Kc + t * (sr2lnkreΛ L).G + t +
      ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod : ℕ) : ℤ) ≤ W)
    (WLd : ((16 * (X + ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod + PA + 2) : ℕ) : ℤ) ≤ W)
    (PAM : PA ≤ M) (XM : X ≤ M)
    (WFx : ((16 * (sr2lnkrtEdStM (t * (sr2lnkreΛ L).G * Kc * 5) (t * (sr2lnkreΛ L).G * Kc * 2) Kc
      (sr2lnkreΛ L).G t (sr2lnkreFA L nc).wl.length (sr2lnkreFF L nc).wl.length (wm)
      ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod ((sr2lnkreFF L nc).bs (sr2lnkreΛ L) t Kc ks).prod X +
      (sr2lnkreHY L nc).length) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrtEdSvH W Sp PB D ν (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc)
      (sr2lnkreWO L nc) (sr2lnkreHY L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc)
      (sr2lnkreFF L nc) (sr2lnkreΛ L) (sr2lnkrmM L.nb) C P t Kc FR nT nF nB POOL ks dg X
      (wm) M Dm Wm (sr2lnkreTbR L nc) PA := by
  subst ht hKc hnT hnF hnB hks hPA
  have hV := sr2lnkrfPB_vals hk hL nc om hη hX hdom
  have hnbL := hL.nb_pos
  have hl3 : 3 < (sr2lnkrfPar L nc η nX ssX N es).length := by
    rw [sr2lnkrfPar_length]; unfold sr2lnkrmNp sr2lnkrmX; omega
  have hwm : ∀ y, y ∈ (sr2lnkreHY L nc) → y ≤ wm := fun y hy => le_trans (sr2lnkreHY_le nc hy) hwmG
  refine ⟨sr2lnkre_SgPH hk hL nc om hη hX hdom hseg SW MW C6 C7 (by omega) PS
    (fun k hk' => Cout k (by omega)) Pout (by omega) bd, B, rfl, rfl, rfl, ?_, kS, Kc0, ?_, SM, C8,
    fun k hk' => Cout k hk', by omega, POOLS, ?_, PA1, by unfold Sr2lnkdSplit.nBlk; rw [sr2lnkre_G nc η N es], hFR, by omega, hdg, hdD, hb, hb3, rfl,
    fun y hy => le_trans (sr2lnkreFT_le nc hy) hwmG, fun y hy => hwm y hy, WTx, WTg, WPV, WLd, PAM, XM,
    fun a _ => sr2lnkre_txT hk hL nc om η N es _ a, fun a _ => sr2lnkre_fxF hk hL nc om η N es _ a, rfl,
    fun y hy => le_trans (sr2lnkreFF_le nc hy) hwmG, WFx⟩
  · intro g hg
    have hg' : g < L.nb := hg
    have hl : sr2lnkrmM L.nb + 32 + g < (sr2lnkrfPar L nc η nX ssX N es).length := by
      rw [sr2lnkrfPar_length]; simp only [sr2lnkrmM, sr2lnkrmNp, sr2lnkrmX]; omega
    have e := sr2lnkrf_seg_get hseg hl
    rw [show P + ((sr2lnkreΛ L).kOff + g) = P + (sr2lnkrmM L.nb + 32 + g) from by
      show P + (sr2lnkrmM L.nb + 32 + g) = _; rfl, e, (hV.ks ⟨g, hg'⟩)]
    rw [sr2lnks_geo_ks]; simp [sr2lnklmKs, hg']
  · intro g hg
    exact (sr2lnkreΓ hk hL nc om η N es).ks_le g
  · have hl : 3 < (sr2lnkrfPar L nc η nX ssX N es).length := hl3
    have e := sr2lnkrf_seg_get hseg hl
    rw [e, hV.pa]

end SvH

section W5

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (nc : ℕ) (om : Sr2lnkxOm L nc)

/-- **The W5 bundle** for the instance: the word bounds are the only hypotheses. -/
theorem sr2lnkrfd_W5B' {W : ℤ} {Wm : ℕ} {t Kc X M Dm : ℕ} {ks : ℕ → ℕ} {wm : ℕ} (hwmG : sr2lnkreWm L nc ≤ wm)
    (hWm0 : sr2lnkreTbW L nc om ≤ Wm) (hM : sr2lnkreTbK L nc om Dm + Wm ≤ M) (MW : (M : ℤ) ≤ W)
    (BV : ((sr2lnkrtEdDwB (t * (sr2lnkreΛ L).G * Kc * (sr2lnkreFV L nc).nk) Kc (sr2lnkreΛ L).G
      (sr2lnkreFV L nc).nk (sr2lnkreFV L nc).wl.length (wm) t
      ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod X : ℕ) : ℤ) ≤ W)
    (BA : ((sr2lnkrtEdDwB (t * (sr2lnkreΛ L).G * Kc * (sr2lnkreFA L nc).nk) Kc (sr2lnkreΛ L).G
      (sr2lnkreFA L nc).nk (sr2lnkreFA L nc).wl.length (wm) t
      ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod X : ℕ) : ℤ) ≤ W)
    (BcF : ((((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod +
      2 ^ wm * ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod + 2 ^ wm +
      wm + (sr2lnkreWF L nc).length + (sr2lnkreΛ L).G + 2 : ℕ) : ℤ) ≤ W)
    (BcO : ((((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod +
      2 ^ wm * ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod + 2 ^ wm +
      wm + (sr2lnkreWO L nc).length + (sr2lnkreΛ L).G + 2 : ℕ) : ℤ) ≤ W)
    (hnb : 0 < L.nb)
    (cwW : ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod +
      2 ^ wm * ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod ≤ Wm)
    (fdD : ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod ≤ Dm)
    (GM : 6 * (sr2lnkreΛ L).G + 6 + (sr2lnkreΛ L).kOff ≤ M) :
    Sr2lnkrtEdW5B W (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
      (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreΛ L) t Kc ks X (wm) M Dm Wm (sr2lnkreTbR L nc) where
  TB := sr2lnkre_XTB' nc om hWm0 hM
  MW := MW
  nkV := rfl
  nkA := rfl
  wV := fun y hy => le_trans (sr2lnkreFV_le nc hy) hwmG
  wA := fun y hy => le_trans (sr2lnkreFA_le nc hy) hwmG
  wF := fun y hy => le_trans (sr2lnkreWF_le nc hy) hwmG
  wO := fun y hy => le_trans (sr2lnkreWO_le nc hy) hwmG
  BV := BV
  BA := BA
  BcF := BcF
  BcO := BcO
  cwW := cwW
  fdD := fdD
  G1 := hnb
  GM := GM

end W5

section Sd

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
  (hX : Sr2lnkrbXOk L.nb nX ssX) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))

include hη hX hdom

theorem sr2lnkrfd_hSv' {W : ℤ} {Wm : ℕ} {Sp PB D C P FR POOL M X Dm PA t Kc nT nF nB : ℕ} {μ : ℕ → ℤ} {nP numJ numR nPv OUT rad : ℕ}
    {ks dg : ℕ → ℕ} {wm : ℕ} (hwmG : sr2lnkreWm L nc ≤ wm)
    (ht : t = sr2lnksT L nc η N es) (hKc : Kc = (sr2lnkreΓ hk hL nc om η N es).Kc)
    (hnT : nT = (sr2lnkreZ hk hL nc om η N es).nTag t)
    (hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam t)
    (hnB : nB = (sr2lnkreZ hk hL nc om η N es).nBlk t)
    (hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks)
    (hPA : PA = (sr2lnkreΓ hk hL nc om η N es).PA t)
    
    (SW : (Sp : ℤ) ≤ W) (MW : (M : ℤ) ≤ W)
     
    (CS : C + 17 < Sp) (PS : P + (sr2lnkrmM L.nb + 14) < Sp)
     (Pout : PB + D ≤ P) (FRS : FR + nB * (nT + nF) ≤ Sp)
    (bd : t + Kc + nT + nF + nB ≤ M)
    (B : Sr2lnkrtEdW5B W (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
      (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreΛ L) t Kc ks X (wm) M Dm
      Wm (sr2lnkreTbR L nc))
    (kS : P + (sr2lnkrmM L.nb + 32) + L.nb ≤ Sp) (Kc0 : 0 < Kc) (SM : Sp ≤ M) 
    (POOLS : POOL + 1 ≤ Sp) (PA1 : 1 ≤ PA)
    
     (hdD : ∀ i < nB * (nT + nF), dg i ≤ Dm)
    (hb : nT + nF + 2 * nB ≤ M) (hb3 : 3 * nB + 8 ≤ M)
    (WTx : ((16 * (sr2lnkrtEdStM (t * (sr2lnkreΛ L).G * Kc * 5) (t * (sr2lnkreΛ L).G * Kc * 2) Kc
      (sr2lnkreΛ L).G t (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (wm)
      ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod ((sr2lnkreFT L nc).bs (sr2lnkreΛ L) t Kc ks).prod X +
      (sr2lnkreHY L nc).length) : ℕ) : ℤ) ≤ W)
    (WTg : ((16 * sr2lnkrtEdStM (t * (sr2lnkreΛ L).G * Kc * 5) 0 Kc (sr2lnkreΛ L).G t
      (sr2lnkreFA L nc).wl.length 0 (wm) ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod 0 X :
      ℕ) : ℤ) ≤ W)
    (WPV : ((sr2lnkrexrB (t * (sr2lnkreΛ L).G * Kc * (sr2lnkreFV L nc).nk) Kc (sr2lnkreΛ L).G
      (sr2lnkreFV L nc).nk (sr2lnkreFV L nc).wl.length (wm) +
      t * (sr2lnkreΛ L).G * Kc * (sr2lnkreFV L nc).nk + t * (sr2lnkreΛ L).G * Kc + t * (sr2lnkreΛ L).G + t +
      ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod : ℕ) : ℤ) ≤ W)
    (WLd : ((16 * (X + ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod + PA + 2) : ℕ) : ℤ) ≤ W)
    (PAM : PA ≤ M) (XM : X ≤ M)
    (WFx : ((16 * (sr2lnkrtEdStM (t * (sr2lnkreΛ L).G * Kc * 5) (t * (sr2lnkreΛ L).G * Kc * 2) Kc
      (sr2lnkreΛ L).G t (sr2lnkreFA L nc).wl.length (sr2lnkreFF L nc).wl.length (wm)
      ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod ((sr2lnkreFF L nc).bs (sr2lnkreΛ L) t Kc ks).prod X +
      (sr2lnkreHY L nc).length) : ℕ) : ℤ) ≤ W)
    (φ : Fin ((sr2lnkreZ hk hL nc om η N es).nd t) → Fin rad)
    (hdgφ : ∀ i, dg i = Sr2lnkdSplit.dig φ i)
    (hMF : Sr2lnkrfdMF μ C P FR POOL nP numJ numR nPv OUT (sr2lnkrfPar L nc η nX ssX N es))
    (hDg : Sr2lcDigitsAt μ FR (sr2lcDigits φ)) (hFRO : FR + nB * (nT + nF) ≤ OUT)
    (hOC : OUT ≤ C) (hCB : C + 18 ≤ PB) :
    ∀ ν : ℕ → ℤ, Sr2lnkrfWrDrRd OUT C PB D μ ν →
    Sr2lnkrtEdSvH W Sp PB D ν (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc)
      (sr2lnkreWO L nc) (sr2lnkreHY L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc)
      (sr2lnkreFF L nc) (sr2lnkreΛ L) (sr2lnkrmM L.nb) C P t Kc FR nT nF nB POOL ks dg X
      (wm) M Dm Wm (sr2lnkreTbR L nc) PA  := by
  have hnd : nB * (nT + nF) = (sr2lnkreZ hk hL nc om η N es).nd t := by
    subst hnT hnF hnB; rfl
  intro ν hν
  have hM := hMF.rd hν (by omega) Pout
  have hdg' : ∀ i < nB * (nT + nF), ν (FR + i) = (dg i : ℤ) := by
    intro i hi
    rw [hν.1 _ (by omega)]
    have hi' : i < (sr2lnkreZ hk hL nc om η N es).nd t := by rw [← hnd]; exact hi
    have hl : i < (sr2lcDigits φ).length := by simp [sr2lcDigits, hi']
    have := hDg i hl
    rw [this, hdgφ, Sr2lnkdSplit.dig, dif_pos hi']
    simp [sr2lcDigits]
  exact sr2lnkrfd_SvH' hk hL nc om hη hX hdom hwmG ht hKc hnT hnF hnB hks hPA hM.seg SW MW hM.c6 hM.c7
    CS PS (fun k hk' => Or.inl (by omega)) Pout FRS bd B kS Kc0 SM hM.c8 POOLS PA1 (Or.inl (by omega)) hdg' hdD hb hb3
    WTx WTg WPV WLd PAM XM WFx

end Sd

section Tb

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

set_option maxHeartbeats 32000000 in
/-- **The BIN table hypothesis.** All names `t, Kc, …` are generic with equations; `hSv` is the
staging bundle at every memory that agrees with `μ` on the driver's read cells. -/
theorem sr2lnkrfd_vB' {W : ℤ} {Wm : ℕ} {S PB D : ℕ} {μ : ℕ → ℤ} {PHI P FR POOL nP numJ numR nPv OUT : ℕ}
    {t Kc nT nF nB PA X M Dm V wm : ℕ} {ks dg : ℕ → ℕ} {rad : ℕ}
    (ht : t = sr2lnksT L nc η N es) (hKc : Kc = (sr2lnkreΓ hk hL nc om η N es).Kc)
    (hnT : nT = (sr2lnkreZ hk hL nc om η N es).nTag t)
    (hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam t)
    (hnB : nB = (sr2lnkreZ hk hL nc om η N es).nBlk t)
    (hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks)
    (hPA : PA = (sr2lnkreΓ hk hL nc om η N es).PA t)
    (hwm : wm = sr2lnkrfdWm L nc)
    (φ : Fin ((sr2lnkreZ hk hL nc om η N es).nd t) → Fin rad)
    (hdg : ∀ i, dg i = Sr2lnkdSplit.dig φ i)
    (hCR : μ (PHI + 11) = numR) (hPB : PHI + 14 ≤ PB)
    (hSv : ∀ ν : ℕ → ℤ, Sr2lnkrfWrDrRd OUT PHI PB D μ ν →
      Sr2lnkrtEdSvH W S PB D ν (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc)
        (sr2lnkreWO L nc) (sr2lnkreHY L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc)
        (sr2lnkreFF L nc) (sr2lnkreΛ L) (sr2lnkrmM L.nb) PHI P t Kc FR nT nF nB POOL ks dg X wm M Dm
        Wm (sr2lnkreTbR L nc) PA)
    (hFRS : FR < S) (hCS : PHI + 11 < S) (hP3 : P + 3 < S) (hvX : numR ≤ X) (haX : nPv ≤ X)
    (hCo : PHI + 11 < PB)
    (hV : ∀ g < L.nb, ∀ k < 3, 2 ^ (sr2lnkreΓ hk hL nc om η N es).nktWd g k ≤ V)
    (hWO : ((sr2lnkrexrB (t * (sr2lnkreΛ L).G * Kc * 2) Kc (sr2lnkreΛ L).G 2
      (sr2lnkrfdFO L nc).wl.length wm + t * (sr2lnkreΛ L).G * Kc * 2 + t * (sr2lnkreΛ L).G * Kc +
      t * (sr2lnkreΛ L).G + t + ((sr2lnkrfdFO L nc).bs (sr2lnkreΛ L) t Kc ks).prod + V : ℕ) : ℤ) ≤ W)
    (WPO : ((sr2lnkrexrB (t * (sr2lnkreΛ L).G * Kc * (sr2lnkrfdFO L nc).nk) Kc (sr2lnkreΛ L).G
      (sr2lnkrfdFO L nc).nk (sr2lnkrfdFO L nc).wl.length wm +
      t * (sr2lnkreΛ L).G * Kc * (sr2lnkrfdFO L nc).nk + t * (sr2lnkreΛ L).G * Kc +
      t * (sr2lnkreΛ L).G + t + ((sr2lnkrfdFO L nc).bs (sr2lnkreΛ L) t Kc ks).prod : ℕ) : ℤ) ≤ W)
    (hWv : ∀ v < numR, ∀ a < nPv, ((v / ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod +
      (numR / ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod + 1) * (a / PA) : ℕ) : ℤ) ≤ W)
    (hWm : ∀ v < numR, ∀ a < nPv, ((((sr2lnkrfdFO L nc).bs (sr2lnkreΛ L) t Kc ks).prod *
      (v / ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod +
      (numR / ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod + 1) * (a / PA)) : ℕ) : ℤ) ≤ W)
    (hWo : ∀ v < numR, ∀ a < nPv, (((sr2lnkreΓ hk hL nc om η N es).outerN ((sr2lnkreZ hk hL nc om η N es).fp t φ) t numR v a : ℕ) : ℤ) ≤ W)
    (KH : Sr2lnkrfdKH L nc om 0 W (sr2lnkreΓ hk hL nc om η N es) (sr2lnkreFV L nc) (sr2lnkreFA L nc)
      (sr2lnkreΛ L) wm P t X M)
    (hfin : ∀ v < numR, ∀ a < nPv,
      ((sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) 0) t
      ((sr2lnkreΓ hk hL nc om η N es).outerN ((sr2lnkreZ hk hL nc om η N es).fp t φ) t numR v a)
      (sr2lnkrfdGd (sr2lnkreΓ hk hL nc om η N es) 0 t v a) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrfWrDrV W S OUT PHI PB D μ
      (sr2lnkrfdBinE (sr2lnkrmM L.nb) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc)
        (sr2lnkreWO L nc) (sr2lnkreHY L nc) (sr2lnkrfdFO L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc)
        (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L) (sr2lnkrfdUL L nc 0) (sr2lnkrfdDN L nc)
        (sr2lnkrfW12Tab L nc om) (sr2lnkrfW12Meta L nc))
      numR nPv
      (fun v a => sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) 0) t
        ((sr2lnkreΓ hk hL nc om η N es).outerN ((sr2lnkreZ hk hL nc om η N es).fp t φ) t numR v a)
        (sr2lnkrfdGd (sr2lnkreΓ hk hL nc om η N es) 0 t v a))
      (sr2lnkrfdBinTm L nc om t Kc ks X wm V PA nT nF nB Dm
        (sr2lnkreTbR L nc)) := by
  intro ν hν l₁ h₁ l₂ h₂
  have hGe : sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) = L.nb := sr2lnks_G _ _ _ _ _ _
  have HS := hSv ν hν
  have hCRν : ν (PHI + 11) = numR := by
    rw [hν.2.1 (PHI + 11) (by omega) (by omega)]; exact hCR
  have hw5 : ∀ β < t * sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) *
      (sr2lnkreΓ hk hL nc om η N es).Kc, ∀ k < 3,
      sr2lnkrtEdW5V (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
        ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t (sr2lnkreΓ hk hL nc om η N es).Kc
          (sr2lnkreΓ hk hL nc om η N es).ks)
        ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t (sr2lnkreΓ hk hL nc om η N es).Kc
          (sr2lnkreΓ hk hL nc om η N es).ks)
        (sr2lnkreΛ L).G (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreFV L nc).nk (sr2lnkreFA L nc).nk
        (sr2lnkreΓ hk hL nc om η N es).ks dg nT nF nB l₁ l₂
        (sr2lnkrtEdSvTx (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkreΛ L) t
          (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks l₂)
        (sr2lnkrtEdSvFx (sr2lnkreFF L nc) (sr2lnkreFA L nc) (sr2lnkreHY L nc) (sr2lnkreΛ L) t
          (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks l₂) β k =
      (sr2lnkreΓ hk hL nc om η N es).nktRd
        ((sr2lnkreΓ hk hL nc om η N es).nktBit
          ((sr2lnkreZ hk hL nc om η N es).fp t φ) t l₁ l₂)
        (β / (sr2lnkreΓ hk hL nc om η N es).Kc / sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
        (β / (sr2lnkreΓ hk hL nc om η N es).Kc % sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
        (β % (sr2lnkreΓ hk hL nc om η N es).Kc) k := by
    intro β hβ k hk3
    rw [hGe] at hβ ⊢
    subst ht hKc hnT hnF hnB hks
    exact sr2lnkrfd_hw5 hk hL nc om η N es rfl rfl rfl rfl rfl rfl φ hdg l₁ l₂ (by unfold Sr2lnkdSplit.nBlk; rw [hGe]; exact hβ) hk3
  subst ht hKc hnT hnF hnB hks hPA hwm
  obtain ⟨T, hg, hT⟩ := Sr2lnkrexG.sr2lnkrfd_bin (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (hcap := sr2lnkp_caps hk hL nc) (om := om) (hΓ := rfl)
    (sr2lnkrfdFO_H hk hL nc om η N es) (sr2lnkrfdFV_H hk hL nc om η N es)
    (sr2lnkrfdFA_H hk hL nc om η N es) HS hFRS
    (env := [0, 0, 0, l₁, l₂, PHI, PB]) (v := l₁) (a := l₂) rfl rfl rfl rfl hCS (Or.inl hCo)
    hCRν hP3 rfl (by omega) (by omega) hvX _ hw5 (V := V)
    (fun g hg k hk => hV g (by rw [← hGe]; exact hg) k hk) hWO WPO (hWv l₁ h₁ l₂ h₂)
    (hWm l₁ h₁ l₂ h₂) (hWo l₁ h₁ l₂ h₂) KH (hfin l₁ h₁ l₂ h₂)
  exact hg.mono hT

end Tb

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
# W16(d) nested kind RAM: prefix descriptors as expressions (`ModSr2LayNestedKindRamPeDd`)

Prefix `sr2lnkredd`.  The descriptor `sr2lnkrcmD rad pre i`
(`pre[i]` if `i < |pre|`, else `rad`) reads the prefix digits at `FR` (`Sr2lcDigitsAt`).
`sr2lnkreddE ie ℓ lpl lFR rad` binds the index `ie` and tests it against `|pre|` (level `lpl`);
**`Sr2lnkrexG.dsc`** gives its value, safety and time `ti + 130`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- **The descriptor expression** (index `ie` at length `ℓ`; `|pre|`, `FR` at levels `lpl`,
`lFR`; the constant radix `rad`). -/
def sr2lnkreddE (ie : Sr2lnkrexE) (ℓ lpl lFR rad : ℕ) : Sr2lnkrexE :=
  lett ie (lt (v ℓ) (v lpl) (ld (add (v lFR) (v ℓ))) (c rad))

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

/-- **The descriptor `sr2lnkrcmD rad pre i`.** The prefix lies below the block
(`FR + |pre| ≤ PB`) and inside the space (`FR + |pre| ≤ S`). -/
theorem dsc {ie : Sr2lnkrexE} {i ti : ℕ} (hie : Sr2lnkrexG W S PB D ν ie env i ti) {ℓ lpl lFR : ℕ}
    (hℓ : env.length = ℓ) {pre : List ℕ} {FR rad : ℕ} (hpl : lpl < ℓ) (hFR : lFR < ℓ)
    (vpl : env.getD lpl 0 = pre.length) (vFR : env.getD lFR 0 = FR)
    (hdig : Sr2lcDigitsAt ν FR pre) (hB : FR + pre.length ≤ PB) (hS : FR + pre.length ≤ S)
    (hpre : ∀ x ∈ pre, (x : ℤ) ≤ W) (hW : ((FR + pre.length + rad : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkreddE ie ℓ lpl lFR rad) env (sr2lnkrcmD rad pre i) (ti + 130) := by
  subst hℓ
  have hWn : ∀ a : ℕ, a ≤ FR + pre.length + rad → (a : ℤ) ≤ W := fun a ha =>
    le_trans (by exact_mod_cast ha) hW
  set e1 := env ++ [i] with he1
  have l1 : e1.length = env.length + 1 := by simp [he1]
  have gi : Sr2lnkrexG W S PB D ν (.v env.length) e1 i 15 :=
    vat (by omega) (sr2lnkrexr_getD_last _ _ _ rfl) hie.le
  have gpl : Sr2lnkrexG W S PB D ν (.v lpl) e1 pre.length 15 :=
    vat (by omega) (by rw [sr2lnkrexm_getD_left _ hpl, vpl]) (hWn _ (by omega))
  have gFR : Sr2lnkrexG W S PB D ν (.v lFR) e1 FR 15 :=
    vat (by omega) (by rw [sr2lnkrexm_getD_left _ hFR, vFR]) (hWn _ (by omega))
  have hlt := lt (p := .ld (.add (.v lFR) (.v env.length))) (q := .c rad) gi gpl
    (vp := pre.getD i 0) (tp := 15 + 15 + 20 + 15) (vq := rad) (tq := 10)
    (fun h => by
      have hx : ν (FR + i) = ((pre.getD i 0 : ℕ) : ℤ) := by
        rw [hdig i h, List.getD_eq_getElem _ _ h]
      have hpW : ((pre.getD i 0 : ℕ) : ℤ) ≤ W := by
        rw [List.getD_eq_getElem _ _ h]; exact hpre _ (List.getElem_mem h)
      exact ldv (add gFR gi (hWn _ (by omega))) (by omega) (Or.inl (by omega))
        hx hpW)
    (fun _ => Sr2lnkrexG.c (hWn rad (by omega)))
  have := lett hie hlt
  unfold sr2lnkreddE
  unfold sr2lnkrcmD
  refine this.mono ?_
  have := le_max_left (15 + 15 + 20 + 15) 10
  simp only [Nat.max_def] at *; split_ifs at * <;> omega

end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lnkra_ed_done`: the tag fill result as the read invariant (`ModSr2LayNestedKindRamEdDn11k`)

Prefix `sr2lnkre`. `sr2lnkre_fill_rd`: the post of `sr2lnkrtEdTv_fill` (table cells `TT + r` hold `tv r`, all other cells outside
the expression block `Bk` and the table are unchanged from `M1 = sr2lnkrtEdCsM ..`) gives the global read invariant
`sr2lnkrtEdPqG Rs μ0` at the memory `μ0` that is `tv` on the table and `M1` elsewhere, when the read set `Rs` avoids `Bk`.
This is how `hPh` of `sr2lnkre_assemble` is obtained from `sr2lnkre_run_meets` (`h0 : RdG μ`).
-/

namespace APSPResearch.Modular.SharedRows

/-- The memory after the tag fill. -/
def sr2lnkreFillMem (TT n : ℕ) (tv : ℕ → ℤ) (M1 : ℕ → ℤ) : ℕ → ℤ :=
  fun a => if TT ≤ a ∧ a < TT + n then tv (a - TT) else M1 a

theorem sr2lnkre_fill_rd {Rs Bk : ℕ → Prop} {TT n : ℕ} {M1 μ2 : ℕ → ℤ} {tv : ℕ → ℤ}
    (hRsB : ∀ a, Rs a → ¬ Bk a)
    (h1 : ∀ r < n, μ2 (TT + r) = tv r)
    (h2 : ∀ a, ¬ Bk a → ¬ (TT ≤ a ∧ a < TT + n) → μ2 a = M1 a) :
    sr2lnkrtEdPqG Rs (sr2lnkreFillMem TT n tv M1) μ2 := by
  intro a ha
  unfold sr2lnkreFillMem
  by_cases hT : TT ≤ a ∧ a < TT + n
  · rw [if_pos hT]
    have := h1 (a - TT) (by omega)
    rw [show TT + (a - TT) = a by omega] at this
    exact this
  · rw [if_neg hT]; exact h2 a (hRsB a ha) hT

/-- The filled memory agrees with the stored record outside the table. -/
theorem sr2lnkreFillMem_out {TT n : ℕ} {tv M1 : ℕ → ℤ} {a : ℕ} (h : ¬ (TT ≤ a ∧ a < TT + n)) :
    sr2lnkreFillMem TT n tv M1 a = M1 a := by
  unfold sr2lnkreFillMem; rw [if_neg h]

theorem sr2lnkreFillMem_in {TT n : ℕ} {tv M1 : ℕ → ℤ} {r : ℕ} (h : r < n) :
    sr2lnkreFillMem TT n tv M1 (TT + r) = tv r := by
  unfold sr2lnkreFillMem; rw [if_pos (by omega)]; simp

end APSPResearch.Modular.SharedRows

end
end

module

public import Submission.M133
public import Submission.M136
public meta import Submission.M3
public import Submission.M50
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
# W16(a) affine kind RAM, wTups: the header prefix of an expression (`ModSr2LayAffineKindRamTuPre`)

Prefix `sr2lake3`. Generic. `sr2lake3Pre kH t K b` binds the header words `H[t], …, H[t + K − 1]`
(`H` at level `kH`) as `lett`s, then runs `b`: the body sees word `t + s` at level
`ℓ + s` (`ℓ` the length of the environment at the start). **`Sr2lnkrexG.pre`**.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- Bind the header words `t, …, t + K − 1`, then `b`. -/
def sr2lake3Pre (kH : ℕ) : ℕ → ℕ → Sr2lnkrexE → Sr2lnkrexE
  | _, 0, b => b
  | t, K + 1, b => lett (ld (add (v kH) (c t))) (sr2lake3Pre kH (t + 1) K b)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- **The header prefix.** -/
theorem pre {kH H : ℕ} (hv : ℕ → ℕ) {b : Sr2lnkrexE} {y tb : ℕ} (hSW : (S : ℤ) ≤ W) (K : ℕ) :
    ∀ (t : ℕ) (env : List ℕ), kH < env.length → env.getD kH 0 = H →
      H + t + K ≤ S →
      (∀ s < K, ν (H + (t + s)) = (hv (t + s) : ℤ) ∧ (H + (t + s) < PB ∨ PB + D ≤ H + (t + s)) ∧
        (hv (t + s) : ℤ) ≤ W) →
      Sr2lnkrexG W S PB D ν b (env ++ (List.range K).map fun s => hv (t + s)) y tb →
      Sr2lnkrexG W S PB D ν (sr2lake3Pre kH t K b) env y (tb + 80 * K) := by
  induction K with
  | zero => intro t env _ _ _ _ hb; simpa [sr2lake3Pre] using hb
  | succ K ih =>
    intro t env hk eH hS hw hb
    simp only [sr2lake3Pre]
    have hHt : ((H + t : ℕ) : ℤ) ≤ W := le_trans (by exact_mod_cast (show H + t ≤ S by omega)) hSW
    have vH := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hk eH
      (le_trans (by exact_mod_cast (show H ≤ H + t by omega)) hHt)
    have ct := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := t)
      (le_trans (by exact_mod_cast (show t ≤ H + t by omega)) hHt)
    obtain ⟨h1, h2, h3⟩ := hw 0 (by omega)
    simp only [Nat.add_zero] at h1 h2 h3
    have ldd := ldv (add vH ct hHt) (show H + t < S by omega) h2 h1 h3
    have hk' : kH < (env ++ [hv t]).length := by simp; omega
    have eH' : (env ++ [hv t]).getD kH 0 = H := by rw [sr2lnkrexm_getD_left _ hk, eH]
    have hS' : H + (t + 1) + K ≤ S := by omega
    have hw' : ∀ s < K, ν (H + (t + 1 + s)) = (hv (t + 1 + s) : ℤ) ∧
        (H + (t + 1 + s) < PB ∨ PB + D ≤ H + (t + 1 + s)) ∧ (hv (t + 1 + s) : ℤ) ≤ W := by
      intro s hs
      have := hw (s + 1) (by omega)
      rw [show t + (s + 1) = t + 1 + s by omega] at this
      exact this
    have e : env ++ [hv t] ++ (List.range K).map (fun s => hv (t + 1 + s)) =
        env ++ (List.range (K + 1)).map fun s => hv (t + s) := by
      rw [List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, Nat.add_zero, List.append_assoc,
        List.singleton_append]
      congr 2
      refine List.map_congr_left fun s _ => ?_
      simp only [Function.comp_apply]; congr 1; omega
    have hb' : Sr2lnkrexG W S PB D ν b
        (env ++ [hv t] ++ (List.range K).map fun s => hv (t + 1 + s)) y tb := by rw [e]; exact hb
    exact (lett ldd (ih (t + 1) (env ++ [hv t]) hk' eH' hS' hw' hb')).mono (by omega)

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
# Nested kind RAM, wTups front end: the block-decode fill expression (`ModSr2LayNestedKindRamTuBq`)

Prefix `sr2lnkrtTuBq`. Generic.

`sr2lnkrtTuBqE K e` at `[H, PB, i]`: header `H[0 … K)` = `[OFF, m, dv, …]` (the extra words are
context for `e`); `u = i / dv`, `f = i − dv·u`, `τ` by binary search on the prefix table `OFF`
(`off 0 … off m`), `r = u − off τ`; then `e` at `[H, PB, i] ++ hdr ++ [u, f, τ, r]`
(**`Sr2lnkrtTuBqEnv`**: length `7 + K`, `f, τ, r` at `4 + K, 5 + K, 6 + K`).
**`Sr2lnkrexG.sr2lnkrtTuBq_G`**: value `V τ r f` for `τ < m`, `r < off (τ+1) − off τ`, `f < dv`.
Used for the JOF table (`OFF` = PJ, `dv = 1`) and the staged row words (`OFF` = RB, `dv = 3nB`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- **The block-decode expression.** -/
def sr2lnkrtTuBqE (K : ℕ) (e : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lake3Pre 0 0 K
    (lett (sr2lnkrexmLdiv (3 + K) (v 2) (v 5))
      (lett (sub (v 2) (mul (v 5) (v (3 + K))))
        (sr2lnkrtTuDcE (5 + K) 3 4 (3 + K) e)))

/-- The environment the body sees. -/
def Sr2lnkrtTuBqEnv (K H PB : ℕ) (hv : ℕ → ℕ) (f τ r : ℕ) (xs : List ℕ) : Prop :=
  xs.length = 7 + K ∧ xs.getD 0 0 = H ∧ xs.getD 1 0 = PB ∧ (∀ s < K, xs.getD (3 + s) 0 = hv s) ∧
    xs.getD (4 + K) 0 = f ∧ xs.getD (5 + K) 0 = τ ∧ xs.getD (6 + K) 0 = r

/-- Time of the block-decode expression. -/
def sr2lnkrtTuBqT (K n m t : ℕ) : ℕ :=
  80 * K + sr2lnkrexmLdT (n + 1) (n + 1) + sr2lnkrtTuDcTm m + t + 300

theorem sr2lnkrtTuBq_hdr_getD (K : ℕ) (hv : ℕ → ℕ) (H PB i s : ℕ) (hs : s < K) :
    ([H, PB, i] ++ (List.range K).map hv).getD (3 + s) 0 = hv s := by
  rw [show 3 + s = ([H, PB, i] : List ℕ).length + s by simp, sr2lnkrexm_getD_app]
  simp [List.getD_eq_getElem?_getD, hs]

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 8000000 in
/-- **The block-decode rule** (`n` bounds the index, `m` the block count). -/
theorem sr2lnkrtTuBq_G {K : ℕ} (hK : 3 ≤ K) {e : Sr2lnkrexE} {H i : ℕ} (hv : ℕ → ℕ)
    (off : ℕ → ℕ) (hmono : Monotone off) (h0 : off 0 = 0) {m dv n t : ℕ} (V : ℕ → ℕ → ℕ → ℕ)
    (hi : i < dv * off m) (hn : i ≤ n) (hdv : 1 ≤ dv) (hdvn : dv ≤ n) (hm : off m ≤ n)
    (hH : H + K ≤ PB) (hPS : PB ≤ S) (hhdr : ∀ s < K, ν (H + s) = (hv s : ℤ) ∧ (hv s : ℤ) ≤ W)
    (h1 : hv 1 = m) (h2 : hv 2 = dv)
    (hoff : ∀ c ≤ m, ν (hv 0 + c) = (off c : ℤ) ∧ hv 0 + c < PB)
    (hW : ((S + 16 * (2 * n + m + 8) : ℕ) : ℤ) ≤ W)
    (he : ∀ τ < m, ∀ r < off (τ + 1) - off τ, ∀ f < dv, ∀ xs, Sr2lnkrtTuBqEnv K H PB hv f τ r xs →
      Sr2lnkrexG W S PB D ν e xs (V τ r f) t) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuBqE K e) [H, PB, i]
      (V (sr2lnkrtTuDcT off m (i / dv)) (i / dv - off (sr2lnkrtTuDcT off m (i / dv))) (i % dv))
      (sr2lnkrtTuBqT K n m t) := by
  set M := S + 16 * (2 * n + m + 8) with hM
  have hWn : ∀ x ≤ M, (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hW
  have hSW : (S : ℤ) ≤ W := hWn S (by omega)
  refine mono (t := sr2lnkrtTuBqT K n m t - 80 * K + 80 * K) ?_
    (by unfold sr2lnkrtTuBqT; omega)
  refine pre (kH := 0) (H := H) hv hSW K 0 [H, PB, i] (by simp) rfl (by omega)
    (fun s hs => ?_) ?_
  · obtain ⟨a1, a2⟩ := hhdr s hs
    simp only [Nat.zero_add]; exact ⟨a1, Or.inl (by omega), a2⟩
  simp only [Nat.zero_add]
  set E0 := [H, PB, i] ++ (List.range K).map hv with hE0
  have hl0 : E0.length = 3 + K := by simp [hE0]; omega
  have g0 : ∀ k < 3, E0.getD k 0 = ([H, PB, i] : List ℕ).getD k 0 := fun k hk =>
    sr2lnkrexm_getD_left _ (by simpa using hk)
  have gh : ∀ s < K, E0.getD (3 + s) 0 = hv s := fun s hs => sr2lnkrtTuBq_hdr_getD K hv H PB i s hs
  have hdvW : (dv : ℤ) ≤ W := by rw [← h2]; exact (hhdr 2 (by omega)).2
  -- level 3+K: u
  set u := i / dv with hu
  have huf : i - dv * u = i % dv := by rw [Nat.mod_def]
  have hum : u < off m := by
    rw [hu]; exact Nat.div_lt_of_lt_mul hi
  have vi := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E0) (k := 2)
    (by omega) (by rw [g0 2 (by omega)]; rfl) (hWn i (by omega))
  have vdv : Sr2lnkrexG W S PB D ν (.v 5) (E0 ++ [i]) dv 15 :=
    vat (by simp; omega) (by rw [sr2lnkrexm_getD_left _ (by omega), h2.symm]; simpa using gh 2 (by omega))
      hdvW
  have gu := ldiv (ℓ := 3 + K) hl0 vi vdv hdv (hWn _ (by omega))
  set E1 := E0 ++ [u] with hE1
  have g1 : ∀ k < 3 + K, E1.getD k 0 = E0.getD k 0 := fun k hk =>
    sr2lnkrexm_getD_left _ (by omega)
  have g1u : E1.getD (3 + K) 0 = u := by
    rw [hE1, ← hl0, ← Nat.add_zero E0.length, sr2lnkrexm_getD_app]; rfl
  -- level 4+K: f
  have hdu : dv * u ≤ i := Nat.mul_div_le i dv
  have gf := sub (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E1) (k := 2)
      (by simp [hE1]; omega) (by rw [g1 2 (by omega), g0 2 (by omega)]; rfl) (hWn i (by omega)))
    (mul (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E1) (k := 5)
      (by simp [hE1]; omega) (by rw [g1 5 (by omega), h2.symm]; simpa using gh 2 (by omega)) hdvW)
      (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E1)
      (k := 3 + K) (by simp [hE1]; omega) g1u (hWn u (by have := Nat.div_le_self i dv; omega)))
      (hWn _ (by omega)))
  rw [huf] at gf
  set E2 := E1 ++ [i % dv] with hE2
  have hl2 : E2.length = 5 + K := by simp [hE2, hE1]; omega
  have g2 : ∀ k < 4 + K, E2.getD k 0 = E1.getD k 0 := fun k hk =>
    sr2lnkrexm_getD_left _ (by simp [hE1]; omega)
  have g2f : E2.getD (4 + K) 0 = i % dv := by
    rw [hE2, show 4 + K = E1.length + 0 by simp [hE1]; omega, sr2lnkrexm_getD_app]; rfl
  -- the decode
  have htab : ∀ c ≤ m, ν (hv 0 + c) = (off c : ℤ) ∧ hv 0 + c < S ∧
      (hv 0 + c < PB ∨ PB + D ≤ hv 0 + c) ∧ (off c : ℤ) ≤ W := by
    intro c hc
    obtain ⟨a1, a2⟩ := hoff c hc
    have := hmono hc
    exact ⟨a1, by omega, Or.inl a2, hWn _ (by omega)⟩
  obtain ⟨s1, s2, s3⟩ := sr2lnkrtTuDc_spec h0 hum
  set τ := sr2lnkrtTuDcT off m u with hτ
  set E3 := E2 ++ [τ, u - off τ] with hE3
  have hl3 : E3.length = 7 + K := by simp [hE3, hl2]; omega
  have g3 : ∀ k < 5 + K, E3.getD k 0 = E2.getD k 0 := fun k hk =>
    sr2lnkrexm_getD_left _ (by omega)
  have hEnv : Sr2lnkrtTuBqEnv K H PB hv (i % dv) τ (u - off τ) E3 := by
    refine ⟨hl3, ?_, ?_, fun s hs => ?_, ?_, ?_, ?_⟩
    · rw [g3 _ (by omega), g2 _ (by omega), g1 _ (by omega), g0 _ (by omega)]; rfl
    · rw [g3 _ (by omega), g2 _ (by omega), g1 _ (by omega), g0 _ (by omega)]; rfl
    · rw [g3 _ (by omega), g2 _ (by omega), g1 _ (by omega), gh s hs]
    · rw [g3 _ (by omega), g2f]
    · rw [hE3, ← hl2, ← Nat.add_zero E2.length, sr2lnkrexm_getD_app]; rfl
    · rw [hE3, show 6 + K = E2.length + 1 by omega, sr2lnkrexm_getD_app]; rfl
  have hb := he τ s1 (u - off τ) (by omega) (i % dv) (Nat.mod_lt _ (by omega)) E3 hEnv
  have hdc := sr2lnkrtTuDc (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E2)
    (ℓ := 5 + K) (kA := 3) (km := 4) (kg := 3 + K) (A := hv 0) (m := m) (g := u)
    off hmono h0 hl2 (by omega) (by omega) (by omega)
    (by rw [g2 _ (by omega), g1 _ (by omega)]; simpa using gh 0 (by omega))
    (by rw [g2 _ (by omega), g1 _ (by omega), h1.symm]; simpa using gh 1 (by omega))
    (by rw [g2 _ (by omega), g1u]) htab hSW (hWn _ (by omega)) hb
  have htop := lett gu (lett gf hdc)
  have hT1 := sr2lnkrexm_ldT_mono (x := i) (y := dv) (X := n + 1) (Y := n + 1) (by omega) (by omega)
  refine htop.mono ?_
  unfold sr2lnkrtTuBqT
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
# W16(a) affine kind RAM, wTups: a call-fill of a verified expression (`ModSr2LayAffineKindRamTuFx`)

Prefix `sr2lake3`. Generic glue between the call-fill loop (ModSr2LayAffineKindRamTuFill) and the
expression procedures `sr2lnkrexBody 3 1 …` (ModSr2LayNestedKindRamPeEx): if, at every round `i`
and every memory `μc` the loop may see, the expression `e` has value `val i` at the environment
`[H, PB, i]` (calculus `Sr2lnkrexG` at the memory `sr2lnkrtEdIn PB [H, PB, i] μc`), then the fill
writes `A[i] = val i` (**`sr2lake3FillX_meets`**). The same for the scatter
(**`sr2lake3ScatX_meets`**).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The expression procedure of a fill (args `[H, PB, i]`, block base argument `1`). -/
def sr2lake3XBody (iDiv iPow iLog : ℕ) (e : Sr2lnkrexE) : Stmt := sr2lnkrexBody 3 1 iDiv iPow iLog e

/-- One call of an expression procedure. -/
theorem sr2lake3X_call {lim : Limits} {P : Program} {q dp iDiv iPow iLog : ℕ} {e : Sr2lnkrexE}
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog e))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {H PB D i y t : ℕ} {μ : ℕ → ℤ}
    (hD : 3 + sr2lnkrexDep e ≤ D) (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd : dp < lim.depth)
    (hG : Sr2lnkrexG lim.word lim.space PB D (sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μ) e
      [H, PB, i] y t) :
    Meets lim P q dp [(H : ℤ), (PB : ℤ), (i : ℤ)] μ (t + 40)
      fun r μ'' => r = (y : ℤ) ∧ ∀ x < PB, μ'' x = μ x := by
  have hmap : ([(H : ℤ), (PB : ℤ), (i : ℤ)].map Int.toNat) = [H, PB, i] := by simp
  have hm := sr2lnkrex_meets (lim := lim) (dp := dp) (PB := PB) (D := D) (e := e)
    (args := [(H : ℤ), (PB : ℤ), (i : ℤ)]) (μ := μ) hq hdiv hpow hlog rfl (by norm_num) rfl
    hD hsp hsw hd (by simp) (by rw [hmap]; exact hG.2.1)
  rw [hmap] at hm
  refine hm.mono (by have := hG.2.2; omega) fun r μ' ⟨h1, h2⟩ => ⟨by rw [h1, hG.1], h2⟩

/-- **A fill of an expression.** -/
theorem sr2lake3FillX_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    {e : Sr2lnkrexE} (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog e))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A n H PB D t : ℕ} (val : ℕ → ℕ)
    (hAP : A + n ≤ PB) (hD : 3 + sr2lnkrexDep e ≤ D) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hG : ∀ i < n, ∀ μc : ℕ → ℤ, (∀ i' < i, μc (A + i') = (val i' : ℤ)) →
      (∀ x < PB, (x < A ∨ A + i ≤ x) → μc x = μ x) →
      Sr2lnkrexG lim.word lim.space PB D (sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc) e
        [H, PB, i] (val i) t) :
    Meets lim P p d [(A : ℤ), (n : ℤ), (H : ℤ), (PB : ℤ)] μ (sr2lake3FillT n (t + 40))
      fun r μ' => r = 0 ∧ (∀ i < n, μ' (A + i) = (val i : ℤ)) ∧
        ∀ x < PB, (x < A ∨ A + n ≤ x) → μ' x = μ x :=
  sr2lake3Fill_meets hp (fun i => (val i : ℤ)) hAP (by omega) hsw (by omega)
    fun i hi μc h1 h2 => sr2lake3X_call hq hdiv hpow hlog hD hsp hsw hd (hG i hi μc h1 h2)

/-- **A scatter of an expression.** -/
theorem sr2lake3ScatX_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    {e : Sr2lnkrexE} (hp : P[p]? = some (sr2lake3ScatBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog e))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A n K H PB D t : ℕ} (adr : ℕ → ℕ)
    (hAP : A + K ≤ PB) (hD : 3 + sr2lnkrexDep e ≤ D) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hnw : (n : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hadr : ∀ i < n, adr i < K)
    (hG : ∀ i < n, ∀ μc : ℕ → ℤ, (∀ x < PB, (x < A ∨ A + K ≤ x) → μc x = μ x) →
      Sr2lnkrexG lim.word lim.space PB D (sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc) e
        [H, PB, i] (adr i) t) :
    Meets lim P p d [(A : ℤ), (n : ℤ), (H : ℤ), (PB : ℤ)] μ (sr2lake3FillT n (t + 40))
      fun r μ' => r = 0 ∧ (∀ x < K, μ' (A + x) = sr2lake3Sc n adr (fun x => μ (A + x)) n x) ∧
        ∀ x < PB, (x < A ∨ A + K ≤ x) → μ' x = μ x :=
  sr2lake3Scat_meets hp adr hAP (by omega) hsw hnw (by omega) hadr
    fun i hi μc h1 => sr2lake3X_call hq hdiv hpow hlog hD hsp hsw hd (hG i hi μc h1)

/-- Reading the memory of an expression call below the block. -/
theorem sr2lake3_edIn_lt {PB : ℕ} {args : List ℤ} {μ : ℕ → ℤ} {x : ℕ} (hx : x < PB) :
    sr2lnkrtEdIn PB args μ x = μ x := sr2lnkrtEd_in_out (Or.inl hx)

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
# W16(a) affine kind RAM, wTups: generic fill expressions (`ModSr2LayAffineKindRamTuGen`)

Prefix `sr2lake3`. Family-agnostic expressions for the call-fill loop, at env `[H, PB, i]`:
* **prefix sums** `sr2lake3PsE` (header `[A, T1, T2, fl]`, `A` the table itself):
  `A[i] = i = 0 ? 0 : A[i−1] + T1[i−1]·(fl = 0 ? 1 : T2[i−1])`; rule **`sr2lake3_psE`**;
* **interleave** `sr2lake3IlE` (header `[m, (K, S', M, B, Sx) per word]`): entry `i = m·τ + w` is
  `K_w + S'_w·τ + M_w·ν(B_w + Sx_w·τ)`; rule **`sr2lake3_ilE`**;
* **strided copy** `sr2lake3CpE` (header `[B, St, m]`): entry `i` is
  `ν(B + St·(i/m) + i % m)`; rule **`sr2lake3_cpE`**.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

theorem sr2lake3g_divmod {i n m : ℕ} (hi : i < n * m) : i / m < n ∧ i % m < m ∧ 0 < m := by
  have hm : 0 < m := by rcases Nat.eq_zero_or_pos m with h | h <;> simp_all
  exact ⟨Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), Nat.mod_lt _ hm, hm⟩

/-! ## 1. Prefix sums -/

/-- Prefix sums: header `[A, T1, T2, fl]` at levels `3 … 6`, then `j = i − 1` at `7`. -/
def sr2lake3PsE : Sr2lnkrexE :=
  sr2lake3Pre 0 0 4
    (eq (v 2) (c 0) (c 0)
      (lett (sub (v 2) (c 1))
        (add (ld (add (v 3) (v 7)))
          (mul (ld (add (v 4) (v 7))) (eq (v 6) (c 0) (c 1) (ld (add (v 5) (v 7))))))))

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The prefix-sum rule.** -/
theorem sr2lake3_psE {H A T1 T2 fl i Bd : ℕ} (f g val : ℕ → ℕ)
    (hH : ∀ s < 4, ν (H + s) = (([A, T1, T2, fl] : List ℕ).getD s 0 : ℤ) ∧ H + s < PB)
    (hPS : PB ≤ S) (hhv : A ≤ S ∧ T1 ≤ S ∧ T2 ≤ S)
    (hA : ∀ j < i, ν (A + j) = (val j : ℤ) ∧ A + j < PB)
    (hT1 : ∀ j < i, ν (T1 + j) = (f j : ℤ) ∧ T1 + j < PB)
    (hT2 : fl ≠ 0 → ∀ j < i, ν (T2 + j) = (g j : ℤ) ∧ T2 + j < PB)
    (h0 : val 0 = 0) (hs : ∀ j < i, val (j + 1) = val j + f j * (if fl = 0 then 1 else g j))
    (hb : ∀ j < i, val j ≤ Bd ∧ f j ≤ Bd ∧ (fl ≠ 0 → g j ≤ Bd) ∧ val (j + 1) ≤ Bd)
    (hW : ((S + Bd + fl + i + 1 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lake3PsE [H, PB, i] (val i) 800 := by
  have hWn : ∀ x : ℕ, x ≤ S + Bd + fl + i + 1 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (Int.ofNat_le.mpr hx) hW
  have hSW : (S : ℤ) ≤ W := hWn S (by omega)
  have hHS : H + 4 ≤ S := by have := (hH 3 (by norm_num)).2; omega
  refine mono (t := 480 + 80 * 4) ?_ (by norm_num)
  refine pre (kH := 0) (H := H) (fun s => ([A, T1, T2, fl] : List ℕ).getD s 0) hSW 4 0
    [H, PB, i] (by simp) rfl (by simpa using hHS) (fun s hs => ?_) ?_
  · obtain ⟨h1, h2⟩ := hH s hs
    refine ⟨by simpa using h1, Or.inl (by simpa using h2), hWn _ ?_⟩
    simp only [Nat.zero_add]
    interval_cases s <;> simp <;> omega
  have he : [H, PB, i] ++ (List.range 4).map (fun s => ([A, T1, T2, fl] : List ℕ).getD (0 + s) 0) =
      [H, PB, i, A, T1, T2, fl] := by simp [List.range_succ]
  rw [he]
  have V : ∀ (e : List ℕ) (k y : ℕ), k < e.length → e.getD k 0 = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (.v k) e y 15 := fun e k y h1 h2 h3 => vat h1 h2 h3
  have v2 := V [H, PB, i, A, T1, T2, fl] 2 i (by simp) rfl (hWn i (by omega))
  have c0 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := [H, PB, i, A, T1, T2, fl])
    (n := 0) (hWn 0 (by omega))
  have hq : ¬ i = 0 → Sr2lnkrexG W S PB D ν
      (.lett (.sub (.v 2) (.c 1))
        (.add (.ld (.add (.v 3) (.v 7)))
          (.mul (.ld (.add (.v 4) (.v 7))) (.eq (.v 6) (.c 0) (.c 1) (.ld (.add (.v 5) (.v 7)))))))
      [H, PB, i, A, T1, T2, fl] (val i) 400 := by
    intro hne
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hji : j < j + 1 := by omega
    have s1 := sub v2 (c (env := [H, PB, j + 1, A, T1, T2, fl]) (n := 1) (hWn 1 (by omega)))
    rw [Nat.add_sub_cancel] at s1
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hb j hji
    obtain ⟨a1, a2⟩ := hA j hji
    obtain ⟨t1, t2⟩ := hT1 j hji
    have e1 : [H, PB, j + 1, A, T1, T2, fl] ++ [j] = [H, PB, j + 1, A, T1, T2, fl, j] := rfl
    have vj := V [H, PB, j + 1, A, T1, T2, fl, j] 7 j (by simp) rfl (hWn j (by omega))
    have lA := ldv (add (V [H, PB, j + 1, A, T1, T2, fl, j] 3 A (by simp) rfl (hWn A (by omega)))
      vj (hWn _ (by omega))) (by omega) (Or.inl a2) a1 (hWn _ (by omega))
    have lT := ldv (add (V [H, PB, j + 1, A, T1, T2, fl, j] 4 T1 (by simp) rfl
      (hWn T1 (by omega))) vj (hWn _ (by omega))) (by omega) (Or.inl t2) t1 (hWn _ (by omega))
    have vfl := V [H, PB, j + 1, A, T1, T2, fl, j] 6 fl (by simp) rfl (hWn fl (by omega))
    have hg : Sr2lnkrexG W S PB D ν (.eq (.v 6) (.c 0) (.c 1) (.ld (.add (.v 5) (.v 7))))
        [H, PB, j + 1, A, T1, T2, fl, j] (if fl = 0 then 1 else g j) 102 := by
      have := eq vfl (c (env := [H, PB, j + 1, A, T1, T2, fl, j]) (n := 0) (hWn 0 (by omega)))
        (p := Sr2lnkrexE.c 1) (vp := 1) (tp := 10) (fun _ => c (hWn 1 (by omega)))
        (fun hfl => by
          obtain ⟨g1, g2⟩ := hT2 hfl j hji
          exact ldv (add (V [H, PB, j + 1, A, T1, T2, fl, j] 5 T2 (by simp) rfl
            (hWn T2 (by omega))) vj (hWn _ (by omega))) (by omega) (Or.inl g2) g1
            (hWn _ (by have := hb3 hfl; omega)))
      refine this.mono ?_
      simp only [max_def]; split_ifs <;> omega
    have hgb : f j * (if fl = 0 then 1 else g j) ≤ Bd := by have := hs j hji; omega
    have mm := mul lT hg (hWn _ (by omega))
    have aa := add lA mm (hWn _ (by rw [← hs j hji]; omega))
    rw [← hs j hji, ← e1] at aa
    exact (lett s1 aa).mono (by omega)
  have h := eq v2 c0 (p := Sr2lnkrexE.c 0) (vp := 0) (tp := 10)
    (fun _ => c (hWn 0 (by omega))) hq
  have e : (if i = 0 then 0 else val i) = val i := by
    split_ifs with h0'
    · subst h0'; exact h0.symm
    · rfl
  rw [e] at h
  exact h.mono (by simp only [max_def]; split_ifs <;> omega)

end Sr2lnkrexG

/-! ## 2. Interleave -/

/-- Interleave: `m` at 3, `τ` at 4, `w` at 5, the word base `H + 1 + 5w` at 6. -/
def sr2lake3IlE : Sr2lnkrexE :=
  lett (ld (v 0))
    (lett (sr2lnkrexmLdiv 4 (v 2) (v 3))
      (lett (sr2lnkrexmLmd 5 (v 2) (v 3))
        (lett (add (add (v 0) (c 1)) (mul (c 5) (v 5)))
          (add (add (ld (v 6)) (mul (ld (add (v 6) (c 1))) (v 4)))
            (mul (ld (add (v 6) (c 2)))
              (ld (add (ld (add (v 6) (c 3))) (mul (ld (add (v 6) (c 4))) (v 4)))))))))

/-- The interleave value. -/
def sr2lake3IlV (hd : ℕ → ℕ → ℕ) (R : ℕ → ℕ → ℕ) (w τ : ℕ) : ℕ :=
  hd w 0 + hd w 1 * τ + hd w 2 * R w τ

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}


end Sr2lnkrexG

/-! ## 3. Strided copy -/

/-- Strided copy: header `[B, St, m]` at `3 … 5`, `τ` at 6, `r` at 7. -/
def sr2lake3CpE : Sr2lnkrexE :=
  sr2lake3Pre 0 0 3
    (lett (sr2lnkrexmLdiv 6 (v 2) (v 5))
      (lett (sr2lnkrexmLmd 7 (v 2) (v 5)) (ld (add (add (v 3) (mul (v 4) (v 6))) (v 7)))))

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The strided-copy rule.** -/
theorem sr2lake3_cpE {H B St m n i Bd : ℕ} (R : ℕ → ℕ → ℕ)
    (hH : ∀ s < 3, ν (H + s) = (([B, St, m] : List ℕ).getD s 0 : ℤ) ∧ H + s < PB)
    (hR : ∀ τ < n, ∀ r < m, ν (B + St * τ + r) = (R τ r : ℤ) ∧ B + St * τ + r < PB ∧ R τ r ≤ Bd)
    (hPS : PB ≤ S) (hi : i < n * m) (hSt : St ≤ S)
    (hW : ((S + 16 * (Bd + i + m + 2) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lake3CpE [H, PB, i] (R (i / m) (i % m))
      (2 * sr2lnkrexmLdT i m + 700) := by
  have hWn : ∀ x : ℕ, x ≤ S + 16 * (Bd + i + m + 2) → (x : ℤ) ≤ W := fun x hx =>
    le_trans (Int.ofNat_le.mpr hx) hW
  have hSW : (S : ℤ) ≤ W := hWn S (by omega)
  obtain ⟨hτ, hrm, hm0⟩ := sr2lake3g_divmod hi
  have hτi : i / m ≤ i := Nat.div_le_self i m
  generalize hτd : i / m = τ at hτ hτi
  generalize hrd : i % m = r at hrm
  obtain ⟨q1, q2, q3⟩ := hR τ hτ r hrm
  have hBS : B ≤ S := by omega
  have hHS : H + 3 ≤ S := by have := (hH 2 (by norm_num)).2; omega
  refine mono (t := 2 * sr2lnkrexmLdT i m + 400 + 80 * 3) ?_ (by omega)
  refine pre (kH := 0) (H := H) (fun s => ([B, St, m] : List ℕ).getD s 0) hSW 3 0
    [H, PB, i] (by simp) rfl (by simpa using hHS) (fun s hs => ?_) ?_
  · obtain ⟨h1, h2⟩ := hH s hs
    refine ⟨by simpa using h1, Or.inl (by simpa using h2), hWn _ ?_⟩
    simp only [Nat.zero_add]
    interval_cases s <;> simp <;> omega
  have he : [H, PB, i] ++ (List.range 3).map (fun s => ([B, St, m] : List ℕ).getD (0 + s) 0) =
      [H, PB, i, B, St, m] := by simp [List.range_succ]
  rw [he]
  have V : ∀ (e : List ℕ) (k y : ℕ), k < e.length → e.getD k 0 = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (.v k) e y 15 := fun e k y h1 h2 h3 => vat h1 h2 h3
  have dv := ldiv (env := [H, PB, i, B, St, m]) (ℓ := 6) (by simp)
    (V [H, PB, i, B, St, m] 2 i (by simp) rfl (hWn i (by omega)))
    (V ([H, PB, i, B, St, m] ++ [i]) 5 m (by simp) rfl (hWn m (by omega))) hm0 (hWn _ (by omega))
  rw [hτd] at dv
  have md := lmd (env := [H, PB, i, B, St, m, τ]) (ℓ := 7) (by simp)
    (V [H, PB, i, B, St, m, τ] 2 i (by simp) rfl (hWn i (by omega)))
    (V ([H, PB, i, B, St, m, τ] ++ [i]) 5 m (by simp) rfl (hWn m (by omega))) hm0
    (hWn _ (by omega))
  rw [hrd] at md
  have ad := add (add (V [H, PB, i, B, St, m, τ, r] 3 B (by simp) rfl (hWn B (by omega)))
    (mul (V [H, PB, i, B, St, m, τ, r] 4 St (by simp) rfl (hWn St (by omega)))
      (V [H, PB, i, B, St, m, τ, r] 6 τ (by simp) rfl (hWn τ (by omega))) (hWn _ (by omega)))
    (hWn _ (by omega))) (V [H, PB, i, B, St, m, τ, r] 7 r (by simp) rfl (hWn r (by omega)))
    (hWn _ (by omega))
  have ld' := ldv ad (by omega) (Or.inl q2) q1 (hWn _ (by omega))
  exact (lett dv (lett md ld')).mono (by omega)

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
# Hub planner core, stage C decoder: the expression rules at a memory (`ModSr2Hub2PlanQCoreCDecG`)

Prefix `sr2h2qccd`. `sr2h2qccd_sE_mem` / `sr2h2qccd_dE_mem`: the rules `sr2h2qccd_sE` /
`sr2h2qccd_dE` with their hypotheses phrased as table facts about the memory `ν` (header words,
`NE`, `SUB`, `BIN`, `MID` tables as functions `neF`, `subF`, `binF`, `midF`) and one size bound `Z`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Mem

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- The scatter address value of round `i`. -/
def sr2h2qccdAdrG (n nS K0 P0 nM : ℕ) (neF subF binF midF : ℕ → ℕ) (i : ℕ) : ℕ :=
  if neF i = 0 then K0 else binF (i / n * nS + subF (i % n)) / P0 * nM + midF i

/-- **The scatter address rule at a memory.** -/
theorem sr2h2qccd_sE_mem {H n nS SB BI MI P0 tt nM NE K0 N Z i : ℕ}
    (neF subF binF midF : ℕ → ℕ) (hN : N = n * n)
    (h0 : ν H = n) (h1 : ν (H + 1) = nS) (h2 : ν (H + 2) = SB) (h3 : ν (H + 3) = BI)
    (h4 : ν (H + 4) = MI) (h5 : ν (H + 5) = P0) (h6 : ν (H + 6) = tt) (h7 : ν (H + 7) = nM)
    (h8 : ν (H + 8) = NE) (h9 : ν (H + 9) = K0)
    (hneT : ∀ i < N, ν (NE + i) = neF i) (hsT : ∀ j < n, ν (SB + j) = subF j)
    (hbT : ∀ x < n * nS, ν (BI + x) = binF x) (hmT : ∀ i < N, ν (MI + i) = midF i)
    (aH : H + 9 < PB) (aNE : NE + N ≤ PB) (aSB : SB + n ≤ PB) (aBI : BI + n * nS ≤ PB)
    (aMI : MI + N ≤ PB) (hPS : PB ≤ S) (hSW : (S : ℤ) ≤ W)
    (hn : 1 ≤ n) (hP : 1 ≤ P0) (hi : i < N)
    (hnZ : n ≤ Z) (hNZ : N ≤ Z) (hnSZ : nS ≤ Z) (hP0Z : P0 ≤ Z) (httZ : tt + 1 ≤ Z) (hnMZ : nM ≤ Z)
    (hK0Z : K0 ≤ Z) (hnsZ : n * nS ≤ Z) (hpowZ : P0 ^ tt ≤ Z)
    (hsubZ : ∀ j < n, subF j < nS) (hbinZ : ∀ x < n * nS, binF x ≤ Z)
    (hmidZ : ∀ i < N, midF i ≤ Z) (hneZ : ∀ i < N, neF i ≤ 1)
    (hresZ : ∀ i < N,
      binF (i / n * nS + subF (i % n)) / P0 ^ tt * nM + midF i ≤ Z)
    (hZW : ((16 * (2 * Z + 2) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2h2qccdSE [H, PB, i]
      (sr2h2qccdAdrG n nS K0 (P0 ^ tt) nM neF subF binF midF i)
      (sr2h2qccdSET N n Z (P0 ^ tt) tt) := by
  have hZw : (Z : ℤ) ≤ W := le_trans (by exact_mod_cast (by omega : Z ≤ 16 * (2 * Z + 2))) hZW
  have hin : i / n < n := by
    rw [hN] at hi; exact Nat.div_lt_of_lt_mul hi
  have hjn : i % n < n := Nat.mod_lt _ (by omega)
  have hs := hsubZ _ hjn
  have hx : i / n * nS + subF (i % n) < n * nS := by
    have := Nat.mul_le_mul_right nS (Nat.succ_le_of_lt hin)
    rw [Nat.succ_mul] at this; omega
  have hb := hbinZ _ hx
  have hm := hmidZ i hi
  have hne := hneZ i hi
  have key := sr2h2qccd_sE (H := H) (i := i) (n := n) (nS := nS) (SB := SB) (BI := BI) (MI := MI)
    (P0 := P0) (tt := tt) (nM := nM) (NE := NE) (K0 := K0) (N := N) (ne := neF i)
    (s := subF (i % n)) (b := binF (i / n * nS + subF (i % n))) (m := midF i) (Bm := Z)
    (V := max S Z) (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 (hneT i hi) (hsT _ hjn) (hbT _ hx) (hmT i hi)
    aH (by have := hi; omega) (by omega) (by omega) (by omega) hPS hSW hn hP hi hb
    (by rw [Nat.cast_max]; exact max_le hSW hZw)
    (by have : N + n + 2 ≤ 2 * Z + 2 := by omega
        refine le_trans (by exact_mod_cast Nat.mul_le_mul_left 16 this) hZW)
    (by have : Z + P0 ^ tt + 2 ≤ 2 * Z + 2 := by omega
        refine le_trans (by exact_mod_cast Nat.mul_le_mul_left 16 this) hZW)
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  · unfold sr2h2qccdAdrG
    split_ifs with h
    · simpa [h] using key
    · simpa [h] using key
  · have := hresZ i hi
    omega

end Mem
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
# W16(a) affine kind RAM, wTups: the generic VOFA/JOFA decode expression (`ModSr2LayAffineKindRamTuVoE`)

Prefix `sr2lake3v`. ONE expression `sr2lake3vGE fin` for both the receiver-row table VOFA and the
donor-name table JOFA. Entry `g` of the flat table, header (14 words at `H`, levels `3 … 16`)
`[PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1, X2]`:

* `17` `τ = bs(PX, nT, g)` (the tuple), `18` `ρ = g − PX[τ]`, `19` `c = TC[τ]`, `20` `z = TZ[τ]`,
  `21` `c·Wd`, `22` `nN = Σ_{k<Wd} (1 − FC[c·Wd + k])`;
* `23` `lo = ρ % 2^nN`, `24` `hi = ρ / 2^nN`, `25` `slot = hi / M`, `26` `inv = hi % M`,
  `27` `u = inv / NOv`, `28` `ov = inv % NOv`, `29` `lt = c / K1 % K2` (all long division);
* `30` `SS = Σ_{k<Wd} [(FC[c·Wd+k] = 0 ? lo : z).testBit (FI[c·Wd+k])]·2^k`,
  `31` `x = u + 2^U·SS + 2^(U+Wd)·(ov·K2 + lt)`;
* then `fin` (VOFA: `x < numR ? x : 0`; JOFA: `x < nP ? INV[slot·nP + x] − 1 : 0`).

Rules: `sr2lake3v_gA` (header to level 22), `sr2lake3v_gM` (levels 23–29), `sr2lake3v_gB`
(levels 30, 31 and `fin`), and the composite **`sr2lake3v_gE`**.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- Levels `23 … 29`. -/
def sr2lake3vGM (b : Sr2lnkrexE) : Sr2lnkrexE :=
  lett (sr2lnkrexmLmd 23 (v 18) (pow2 (v 22)))
   (lett (sr2lnkrexmLdiv 24 (v 18) (pow2 (v 22)))
    (lett (sr2lnkrexmLdiv 25 (v 24) (v 12))
     (lett (sr2lnkrexmLmd 26 (v 24) (v 12))
      (lett (sr2lnkrexmLdiv 27 (v 26) (v 11))
       (lett (sr2lnkrexmLmd 28 (v 26) (v 11))
        (lett (sr2lnkrexmLmd 29 (sr2lnkrexmLdiv 29 (v 19) (v 13)) (v 14)) b))))))

/-- The bit sum (level 30). -/
def sr2lake3vGBs : Sr2lnkrexE :=
  sr2lkrtaSS 9 (c 1)
    (sr2lkrtaTb 31 (eq (ld (add (v 7) (add (v 21) (v 30)))) (c 0) (v 23) (v 20))
      (ld (add (v 8) (add (v 21) (v 30)))))
    (v 30)

/-- The assembled word (level 31). -/
def sr2lake3vGBx : Sr2lnkrexE :=
  add (v 27) (add (mul (pow2 (v 10)) (v 30))
    (mul (pow2 (add (v 10) (v 9))) (add (mul (v 28) (v 14)) (v 29))))

/-- Levels `30, 31`, then `fin`. -/
def sr2lake3vGB (fin : Sr2lnkrexE) : Sr2lnkrexE := lett sr2lake3vGBs (lett sr2lake3vGBx fin)

/-- The header and levels `17 … 22`. -/
def sr2lake3vGA (b : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lake3Pre 0 0 14
    (lett (sr2lake3BsE 17 3 4 2)
      (lett (sub (v 2) (ld (add (v 3) (v 17))))
        (lett (ld (add (v 5) (v 17)))
          (lett (ld (add (v 6) (v 17)))
            (lett (mul (v 19) (v 9))
              (lett (red .sum (v 9) (c 0) (sub (c 1) (ld (add (v 7) (add (v 21) (v 22)))))) b))))))

/-- **The decode expression.** -/
def sr2lake3vGE (fin : Sr2lnkrexE) : Sr2lnkrexE := sr2lake3vGA (sr2lake3vGM (sr2lake3vGB fin))

/-- The bit sum value. -/
def sr2lake3vSS (gC gI : ℕ → ℕ) (Wd lo z : ℕ) : ℕ :=
  ∑ k ∈ range Wd, ((if gC k = 0 then lo else z).testBit (gI k)).toNat * 2 ^ k

/-- The assembled word. -/
def sr2lake3vX (U Wd u SS ov K2 lt : ℕ) : ℕ := u + (2 ^ U * SS + 2 ^ (U + Wd) * (ov * K2 + lt))

/-- Times. -/
def sr2lake3vGMT (G Wd M NOv Bc K1 K2 : ℕ) : ℕ :=
  2 * sr2lnkrexmLdT G (2 ^ Wd) + 2 * sr2lnkrexmLdT G M + 2 * sr2lnkrexmLdT M NOv +
    sr2lnkrexmLdT Bc K1 + sr2lnkrexmLdT Bc K2 + 60 * Wd + 2000

def sr2lake3vGBT (Wd U Bu : ℕ) : ℕ :=
  Wd * (sr2lkrtaTbT Bu + 30 * Wd + 500) + 60 * U + 30 * Wd + 800

def sr2lake3vGAT (nT Wd : ℕ) : ℕ := sr2lake3BsT nT + 200 * Wd + 2000

theorem sr2lake3v_geom (n : ℕ) : ∑ k ∈ range n, 2 ^ k < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; omega

theorem sr2lake3v_ss_lt (gC gI : ℕ → ℕ) (Wd lo z : ℕ) : sr2lake3vSS gC gI Wd lo z < 2 ^ Wd := by
  refine lt_of_le_of_lt ?_ (sr2lake3v_geom Wd)
  refine sum_le_sum fun k _ => ?_
  generalize ((if gC k = 0 then lo else z).testBit (gI k)) = b
  cases b <;> simp

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 8000000 in
/-- **Levels 23–29.** -/
theorem sr2lake3v_gM {b : Sr2lnkrexE} {y tb : ℕ}
    {H g PX nT TC TZ FC FI Wd U NOv M K1 K2 X1 X2 τ ρ c z cW nN lo hi sl iv u ov lt : ℕ}
    {G Bc : ℕ} (hρ : ρ ≤ G) (hn : nN ≤ Wd) (hM : 1 ≤ M) (hNO : 1 ≤ NOv) (hK1 : 1 ≤ K1)
    (hK2 : 1 ≤ K2) (hc : c ≤ Bc)
    (hlo : ρ % 2 ^ nN = lo) (hhi : ρ / 2 ^ nN = hi) (hsl : hi / M = sl) (hiv : hi % M = iv)
    (hu : iv / NOv = u) (hov : iv % NOv = ov) (hlt : c / K1 % K2 = lt)
    (hW : ((S + 16 * (G + 2 ^ Wd + M + NOv + K1 + K2 + Bc + 8) : ℕ) : ℤ) ≤ W)
    (hb : Sr2lnkrexG W S PB D ν b
      [H, PB, g, PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1, X2, τ, ρ, c, z, cW, nN,
        lo, hi, sl, iv, u, ov, lt] y tb) :
    Sr2lnkrexG W S PB D ν (sr2lake3vGM b)
      [H, PB, g, PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1, X2, τ, ρ, c, z, cW, nN] y
      (tb + sr2lake3vGMT G Wd M NOv Bc K1 K2) := by
  subst hlo hhi hsl hiv hu hov hlt
  generalize hPW : 2 ^ Wd = PW at hW
  have hWn : ∀ n : ℕ, n ≤ S + 16 * (G + PW + M + NOv + K1 + K2 + Bc + 8) → (n : ℤ) ≤ W :=
    fun n hn => le_trans (Int.ofNat_le.mpr hn) hW
  have hpn : 2 ^ nN ≤ PW := hPW ▸ Nat.pow_le_pow_right (by norm_num) hn
  have hnl : nN < 2 ^ nN := Nat.lt_two_pow_self
  have hp1 : 1 ≤ 2 ^ nN := Nat.one_le_two_pow
  have hhi : ρ / 2 ^ nN ≤ G := le_trans (Nat.div_le_self _ _) hρ
  have hiv : ρ / 2 ^ nN % M < M := Nat.mod_lt _ (by omega)
  have hcK : c / K1 ≤ Bc := le_trans (Nat.div_le_self _ _) hc
  have V : ∀ (e : List ℕ) (k y : ℕ), k < e.length → e.getD k 0 = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (.v k) e y 15 := fun e k y h1 h2 h3 => vat h1 h2 h3
  -- lo
  have l1 := lmd (ℓ := 23) (env := [H, PB, g, PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1,
      X2, τ, ρ, c, z, cW, nN]) rfl (V _ 18 ρ (by simp) rfl (hWn ρ (by omega)))
    (pow2 (V _ 22 nN (by simp) rfl (hWn nN (by omega))) (hWn _ (by omega))) hp1
    (hWn _ (by omega))
  have l2 := ldiv (ℓ := 24) (env := [H, PB, g, PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1,
      X2, τ, ρ, c, z, cW, nN, ρ % 2 ^ nN]) rfl (V _ 18 ρ (by simp) rfl (hWn ρ (by omega)))
    (pow2 (V _ 22 nN (by simp) rfl (hWn nN (by omega))) (hWn _ (by omega))) hp1
    (hWn _ (by omega))
  have l3 := ldiv (ℓ := 25) (env := [H, PB, g, PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1,
      X2, τ, ρ, c, z, cW, nN, ρ % 2 ^ nN, ρ / 2 ^ nN]) rfl
    (V _ 24 (ρ / 2 ^ nN) (by simp) rfl (hWn _ (by omega))) (V _ 12 M (by simp) rfl (hWn M (by omega))) hM
    (hWn _ (by omega))
  have l4 := lmd (ℓ := 26) (env := [H, PB, g, PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1,
      X2, τ, ρ, c, z, cW, nN, ρ % 2 ^ nN, ρ / 2 ^ nN, ρ / 2 ^ nN / M]) rfl
    (V _ 24 (ρ / 2 ^ nN) (by simp) rfl (hWn _ (by omega))) (V _ 12 M (by simp) rfl (hWn M (by omega))) hM
    (hWn _ (by omega))
  have l5 := ldiv (ℓ := 27) (env := [H, PB, g, PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1,
      X2, τ, ρ, c, z, cW, nN, ρ % 2 ^ nN, ρ / 2 ^ nN, ρ / 2 ^ nN / M, ρ / 2 ^ nN % M]) rfl
    (V _ 26 (ρ / 2 ^ nN % M) (by simp) rfl (hWn _ (by omega))) (V _ 11 NOv (by simp) rfl (hWn NOv (by omega)))
    hNO (hWn _ (by omega))
  have l6 := lmd (ℓ := 28) (env := [H, PB, g, PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1,
      X2, τ, ρ, c, z, cW, nN, ρ % 2 ^ nN, ρ / 2 ^ nN, ρ / 2 ^ nN / M, ρ / 2 ^ nN % M,
      ρ / 2 ^ nN % M / NOv]) rfl
    (V _ 26 (ρ / 2 ^ nN % M) (by simp) rfl (hWn _ (by omega))) (V _ 11 NOv (by simp) rfl (hWn NOv (by omega)))
    hNO (hWn _ (by omega))
  have l7i := ldiv (ℓ := 29) (env := [H, PB, g, PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1,
      X2, τ, ρ, c, z, cW, nN, ρ % 2 ^ nN, ρ / 2 ^ nN, ρ / 2 ^ nN / M, ρ / 2 ^ nN % M,
      ρ / 2 ^ nN % M / NOv, ρ / 2 ^ nN % M % NOv]) rfl
    (V _ 19 c (by simp) rfl (hWn c (by omega))) (V _ 13 K1 (by simp) rfl (hWn K1 (by omega)))
    hK1 (hWn _ (by omega))
  have l7 := lmd (ℓ := 29) (env := [H, PB, g, PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1,
      X2, τ, ρ, c, z, cW, nN, ρ % 2 ^ nN, ρ / 2 ^ nN, ρ / 2 ^ nN / M, ρ / 2 ^ nN % M,
      ρ / 2 ^ nN % M / NOv, ρ / 2 ^ nN % M % NOv]) rfl l7i
    (V _ 14 K2 (by simp) rfl (hWn K2 (by omega))) hK2 (hWn _ (by omega))
  refine (lett l1 (lett l2 (lett l3 (lett l4 (lett l5 (lett l6 (lett l7 hb))))))).mono ?_
  have t1 := sr2lnkrexm_ldT_mono (x := ρ) (X := G) (y := 2 ^ nN) (Y := PW) hρ hpn
  have t2 := sr2lnkrexm_ldT_mono (x := ρ / 2 ^ nN) (X := G) (y := M) (Y := M) hhi le_rfl
  have t3 := sr2lnkrexm_ldT_mono (x := ρ / 2 ^ nN % M) (X := M) (y := NOv) (Y := NOv)
    hiv.le le_rfl
  have t4 := sr2lnkrexm_ldT_mono (x := c) (X := Bc) (y := K1) (Y := K1) hc le_rfl
  have t5 := sr2lnkrexm_ldT_mono (x := c / K1) (X := Bc) (y := K2) (Y := K2) hcK le_rfl
  unfold sr2lake3vGMT
  rw [hPW]
  omega

set_option maxHeartbeats 8000000 in
/-- **Levels 30, 31 and `fin`.** -/
theorem sr2lake3v_gB {fin : Sr2lnkrexE} {y tf : ℕ}
    {H g PX nT TC TZ FC FI Wd U NOv M K1 K2 X1 X2 τ ρ cc z cW nN lo hi sl iv u ov lt SS x : ℕ}
    (gC gI : ℕ → ℕ) {Bu Bv Kx : ℕ} (hPS : PB ≤ S)
    (hC : ∀ k < Wd, ν (FC + (cW + k)) = (gC k : ℤ) ∧ FC + (cW + k) < PB ∧ gC k ≤ 1)
    (hI : ∀ k < Wd, ν (FI + (cW + k)) = (gI k : ℤ) ∧ FI + (cW + k) < PB ∧ gI k + 1 ≤ Bu)
    (hz : z < 2 ^ Bu) (hlo : lo < 2 ^ Bu) (hWB : Wd ≤ Bu)
    (hu : u ≤ Bv) (hov : ov ≤ Bv) (hK2 : K2 ≤ Bv) (hlt : lt ≤ Bv)
    (hKx : Bv + 2 ^ U * 2 ^ Wd + 2 ^ (U + Wd) * (Bv * Bv + Bv + 1) ≤ Kx)
    (hSS : sr2lake3vSS gC gI Wd lo z = SS) (hx : sr2lake3vX U Wd u SS ov K2 lt = x)
    (hW : ((S + 32 * (Kx + 2 * 2 ^ Bu + Bu + 8) : ℕ) : ℤ) ≤ W)
    (hfin : (x : ℤ) ≤ W → Sr2lnkrexG W S PB D ν fin
      [H, PB, g, PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1, X2, τ, ρ, cc, z, cW, nN,
        lo, hi, sl, iv, u, ov, lt, SS, x] y tf) :
    Sr2lnkrexG W S PB D ν (sr2lake3vGB fin)
      [H, PB, g, PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1, X2, τ, ρ, cc, z, cW, nN,
        lo, hi, sl, iv, u, ov, lt] y (tf + sr2lake3vGBT Wd U Bu) := by
  have hSSl := sr2lake3v_ss_lt gC gI Wd lo z
  rw [hSS] at hSSl
  subst hx
  have hWp : 2 ^ Wd ≤ 2 ^ Bu := Nat.pow_le_pow_right (by norm_num) hWB
  have hUl : U < 2 ^ U := Nat.lt_two_pow_self
  have hWl : Wd < 2 ^ Wd := Nat.lt_two_pow_self
  have hBl : Bu < 2 ^ Bu := Nat.lt_two_pow_self
  have hUW : 2 ^ (U + Wd) = 2 ^ U * 2 ^ Wd := pow_add _ _ _
  have hUWl : U + Wd < 2 ^ (U + Wd) := Nat.lt_two_pow_self
  have hm1 : 2 ^ U * SS ≤ 2 ^ U * 2 ^ Wd := Nat.mul_le_mul_left _ hSSl.le
  have hm2 : ov * K2 ≤ Bv * Bv := Nat.mul_le_mul hov hK2
  have hm3 : 2 ^ (U + Wd) * (ov * K2 + lt) ≤ 2 ^ (U + Wd) * (Bv * Bv + Bv + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hm4 : 2 ^ (U + Wd) ≤ 2 ^ (U + Wd) * (Bv * Bv + Bv + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hm5 : 2 ^ U ≤ 2 ^ U * 2 ^ Wd := Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
  have hm6 : Bv * Bv + Bv + 1 ≤ 2 ^ (U + Wd) * (Bv * Bv + Bv + 1) :=
    Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
  generalize hPB : 2 ^ Bu = PBu at hW hz hlo hWp hBl
  have hWn : ∀ n : ℕ, n ≤ S + 32 * (Kx + 2 * PBu + Bu + 8) → (n : ℤ) ≤ W := fun n hn =>
    le_trans (Int.ofNat_le.mpr hn) hW
  have V : ∀ (e : List ℕ) (k y : ℕ), k < e.length → e.getD k 0 = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (.v k) e y 15 := fun e k y h1 h2 h3 => vat h1 h2 h3
  -- the bit sum
  have rB : ∀ k < Wd, Sr2lnkrexG W S PB D ν
      (sr2lkrtaTb 31 (.eq (.ld (.add (.v 7) (.add (.v 21) (.v 30)))) (.c 0) (.v 23) (.v 20))
        (.ld (.add (.v 8) (.add (.v 21) (.v 30)))))
      ([H, PB, g, PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1, X2, τ, ρ, cc, z, cW, nN,
        lo, hi, sl, iv, u, ov, lt] ++ [k])
      ((if gC k = 0 then lo else z).testBit (gI k)).toNat (sr2lkrtaTbT Bu + 237) := by
    intro k hk
    obtain ⟨c1, c2, c3⟩ := hC k hk
    obtain ⟨i1, i2, i3⟩ := hI k hk
    set E := [H, PB, g, PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1, X2, τ, ρ, cc,
        z, cW, nN, lo, hi, sl, iv, u, ov, lt] ++ [k] with hE
    have aC := add (V E 7 FC (by simp [hE]) (by rw [hE]; rfl) (hWn FC (by omega)))
      (add (V E 21 cW (by simp [hE]) (by rw [hE]; rfl) (hWn cW (by omega)))
        (V E 30 k (by simp [hE]) (by rw [hE]; rfl)
        (hWn k (by omega))) (hWn _ (by omega))) (hWn _ (by omega))
    have lC := ldv aC (by omega) (Or.inl c2) c1 (hWn _ (by omega))
    have e := eq lC (c (hWn 0 (by omega)))
      (fun _ => V E 23 lo (by simp [hE]) (by rw [hE]; rfl) (hWn lo (by omega)))
      (fun _ => V E 20 z (by simp [hE]) (by rw [hE]; rfl) (hWn z (by omega)))
    have hxv : (if gC k = 0 then lo else z) < PBu := by split_ifs <;> assumption
    set E' := E ++ [if gC k = 0 then lo else z] with hE'
    have aI := add (V E' 8 FI (by simp [hE', hE]) (by rw [hE', hE]; rfl) (hWn FI (by omega)))
      (add (V E' 21 cW (by simp [hE', hE]) (by rw [hE', hE]; rfl) (hWn cW (by omega)))
        (V E' 30 k (by simp [hE', hE]) (by rw [hE', hE]; rfl)
        (hWn k (by omega))) (hWn _ (by omega))) (hWn _ (by omega))
    have lI := ldv aI (by omega) (Or.inl i2) i1 (hWn _ (by omega))
    have hp : 2 ^ (gI k + 1) ≤ PBu := hPB ▸ Nat.pow_le_pow_right (by norm_num) i3
    have hgi : gI k < PBu := by omega
    have t := tb (ℓ := 31) (by simp [hE]) e lI (hWn (32 * ((if gC k = 0 then lo else z) +
      2 ^ (gI k + 1) + gI k + 2)) (by
        generalize (if gC k = 0 then lo else z) = X at hxv ⊢
        generalize 2 ^ (gI k + 1) = Y at hp ⊢
        omega))
    have := sr2lkrta_tbT0_le (x := if gC k = 0 then lo else z) (i := gI k) (B := Bu)
      (by rw [hPB]; exact hxv) i3
    refine t.mono ?_
    have : max 15 15 = 15 := rfl
    omega
  have ss := slotSum (kn := 9) (n := Wd) (wB := Wd)
    (env := [H, PB, g, PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1, X2, τ, ρ, cc, z, cW, nN,
        lo, hi, sl, iv, u, ov, lt]) (by simp) rfl
    (by have := hWn (Wd + 1) (by omega); push_cast at this; exact this)
    (cv := fun _ => 1) (fun k hk => c (hWn 1 (by omega))) rB
    (fun k hk => V _ 30 k (by simp) rfl (hWn k (by omega)))
    (fun k hk => ⟨le_rfl, by
      generalize ((if gC k = 0 then lo else z).testBit (gI k)) = b; cases b <;> simp⟩)
    (fun k hk => hk.le)
    (fun k hk => hWn _ (by
      have : 2 ^ k ≤ 2 ^ Wd := Nat.pow_le_pow_right (by norm_num) hk.le
      omega))
    (by
      have e : ∑ s ∈ range Wd, 1 * ((if gC s = 0 then lo else z).testBit (gI s)).toNat * 2 ^ s =
          SS := by rw [← hSS]; unfold sr2lake3vSS; simp only [one_mul]
      rw [e]; exact hWn SS (by omega))
  have e : ∑ s ∈ range Wd, 1 * ((if gC s = 0 then lo else z).testBit (gI s)).toNat * 2 ^ s =
      SS := by rw [← hSS]; unfold sr2lake3vSS; simp only [one_mul]
  rw [e] at ss
  -- the word
  have p1 := pow2 (V [H, PB, g, PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1, X2, τ, ρ, cc, z,
      cW, nN, lo, hi, sl, iv, u, ov, lt, SS] 10 U (by simp) rfl (hWn U (by omega)))
    (hWn _ (by omega))
  have m1 := mul p1 (V _ 30 SS (by simp) rfl (hWn SS (by omega))) (hWn _ (by omega))
  have p2 := pow2 (add (V [H, PB, g, PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1, X2, τ, ρ, cc,
      z, cW, nN, lo, hi, sl, iv, u, ov, lt, SS] 10 U (by simp) rfl (hWn U (by omega)))
    (V _ 9 Wd (by simp) rfl (hWn Wd (by omega))) (hWn _ (by omega))) (hWn _ (by omega))
  have m2 := mul (V [H, PB, g, PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1, X2, τ, ρ, cc,
      z, cW, nN, lo, hi, sl, iv, u, ov, lt, SS] 28 ov (by simp) rfl (hWn ov (by omega)))
    (V _ 14 K2 (by simp) rfl (hWn K2 (by omega))) (hWn _ (by omega))
  have a2 := add m2 (V _ 29 lt (by simp) rfl (hWn lt (by omega))) (hWn _ (by omega))
  have m3 := mul p2 a2 (hWn _ (by omega))
  have a3 := add m1 m3 (hWn _ (by omega))
  have a4 := add (V _ 27 u (by simp) rfl (hWn u (by omega))) a3 (hWn _ (by omega))
  refine (lett ss (lett a4 (hfin a4.le))).mono ?_
  have : Wd * (10 + (sr2lkrtaTbT Bu + 237) + 15 + 30 * Wd + 200) ≤
      Wd * (sr2lkrtaTbT Bu + 30 * Wd + 500) := Nat.mul_le_mul_left _ (by omega)
  unfold sr2lake3vGBT
  omega

set_option maxHeartbeats 8000000 in
/-- **The header and levels 17–22.** -/
theorem sr2lake3v_gA {b : Sr2lnkrexE} {y tb : ℕ}
    {H g PX nT TC TZ FC FI Wd U NOv M K1 K2 X1 X2 τ ρ cc z nN G Bh : ℕ} (off gC : ℕ → ℕ)
    (hH : ∀ s < 14, ν (H + s) =
      (([PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1, X2] : List ℕ).getD s 0 : ℤ) ∧
      H + s < PB ∧
      ([PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1, X2] : List ℕ).getD s 0 ≤ S + Bh)
    (hPS : PB ≤ S)
    (hoff : ∀ t ≤ nT, ν (PX + t) = (off t : ℤ) ∧ PX + t < PB ∧ off t ≤ G) (hg : g ≤ G)
    (hτ : sr2lake3BsIt off nT g (Nat.log2 nT + 1) (Nat.log2 nT + 1) = τ)
    (hρ : g - off τ = ρ)
    (hc : ν (TC + τ) = (cc : ℤ) ∧ TC + τ < PB) (hz : ν (TZ + τ) = (z : ℤ) ∧ TZ + τ < PB)
    (hC : ∀ k < Wd, ν (FC + (cc * Wd + k)) = (gC k : ℤ) ∧ FC + (cc * Wd + k) < PB ∧ gC k ≤ 1)
    (hnN : ∑ k ∈ range Wd, (1 - gC k) = nN)
    (hW : ((S + 16 * (Bh + nT + G + cc * Wd + cc + z + Wd + 8) : ℕ) : ℤ) ≤ W)
    (hb : Sr2lnkrexG W S PB D ν b
      [H, PB, g, PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1, X2, τ, ρ, cc, z, cc * Wd, nN]
      y tb) :
    Sr2lnkrexG W S PB D ν (sr2lake3vGA b) [H, PB, g] y (tb + sr2lake3vGAT nT Wd) := by
  subst hnN hρ
  generalize hCW : cc * Wd = CW at hW hC hb
  have hWn : ∀ n : ℕ, n ≤ S + 16 * (Bh + nT + G + CW + cc + z + Wd + 8) → (n : ℤ) ≤ W :=
    fun n hn => le_trans (Int.ofNat_le.mpr hn) hW
  have hSW : (S : ℤ) ≤ W := hWn S (by omega)
  have hHS : H + 14 ≤ S := by have := (hH 13 (by norm_num)).2.1; omega
  have hτn : τ ≤ nT := hτ ▸ sr2lake3_bsIt_le off nT g _ _
  obtain ⟨o1, o2, o3⟩ := hoff τ hτn
  have hsC : ∑ k ∈ range Wd, (1 - gC k) ≤ Wd := by
    calc ∑ k ∈ range Wd, (1 - gC k) ≤ ∑ _k ∈ range Wd, 1 := sum_le_sum fun _ _ => by omega
      _ = Wd := by simp
  refine Sr2lnkrexG.mono (t := tb + sr2lake3vGAT nT Wd - 80 * 14 + 80 * 14) ?_
    (by unfold sr2lake3vGAT; omega)
  refine Sr2lnkrexG.pre (kH := 0) (H := H)
    (fun s => ([PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1, X2] : List ℕ).getD s 0) hSW 14 0
    [H, PB, g] (by simp) rfl (by simpa using hHS) (fun s hs => ?_) ?_
  · obtain ⟨h1, h2, h3⟩ := hH s hs
    refine ⟨by simpa using h1, Or.inl (by simpa using h2), hWn _ ?_⟩
    simp only [Nat.zero_add]; omega
  have he : [H, PB, g] ++ (List.range 14).map
      (fun s => ([PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1, X2] : List ℕ).getD (0 + s) 0) =
      [H, PB, g, PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1, X2] := by
    simp [List.range_succ]
  rw [he]
  have hPX := (hH 0 (by norm_num)).2.2
  have hTC := (hH 2 (by norm_num)).2.2
  have hTZ := (hH 3 (by norm_num)).2.2
  have hFC := (hH 4 (by norm_num)).2.2
  have hWd := (hH 6 (by norm_num)).2.2
  have hnT := (hH 1 (by norm_num)).2.2
  simp only [List.getD_cons_succ, List.getD_cons_zero] at hPX hTC hTZ hFC hWd hnT
  have V : ∀ (e : List ℕ) (k y : ℕ), k < e.length → e.getD k 0 = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (.v k) e y 15 := fun e k y h1 h2 h3 => vat h1 h2 h3
  -- τ
  have lτ := bs (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (ℓ := 17) (kA := 3) (km := 4) (kg := 2) (A := PX) (m := nT) (g := g)
    (env := [H, PB, g, PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1, X2]) off rfl
    (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl
    (fun t ht => by
      obtain ⟨q1, q2, q3⟩ := hoff t ht
      exact ⟨q1, by omega, Or.inl q2, hWn _ (by omega)⟩) hSW (hWn _ (by omega))
  rw [hτ] at lτ
  set E18 := [H, PB, g, PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1, X2, τ] with hE18
  have lρ := sub (V E18 2 g (by simp [hE18]) (by rw [hE18]; rfl) (hWn g (by omega)))
    (ldv (add (V E18 3 PX (by simp [hE18]) (by rw [hE18]; rfl) (hWn PX (by omega)))
      (V E18 17 τ (by simp [hE18]) (by rw [hE18]; rfl) (hWn τ (by omega))) (hWn _ (by omega)))
      (by omega) (Or.inl o2) o1 (hWn _ (by omega)))
  set E19 := E18 ++ [g - off τ] with hE19
  have lc := ldv (add (V E19 5 TC (by simp [hE19, hE18]) (by rw [hE19, hE18]; rfl)
      (hWn TC (by omega)))
    (V E19 17 τ (by simp [hE19, hE18]) (by rw [hE19, hE18]; rfl) (hWn τ (by omega)))
      (hWn _ (by omega))) (by omega) (Or.inl hc.2) hc.1 (hWn cc (by omega))
  set E20 := E19 ++ [cc] with hE20
  have lz := ldv (add (V E20 6 TZ (by simp [hE20, hE19, hE18]) (by rw [hE20, hE19, hE18]; rfl)
      (hWn TZ (by omega)))
    (V E20 17 τ (by simp [hE20, hE19, hE18]) (by rw [hE20, hE19, hE18]; rfl) (hWn τ (by omega)))
      (hWn _ (by omega))) (by omega) (Or.inl hz.2) hz.1 (hWn z (by omega))
  set E21 := E20 ++ [z] with hE21
  have lb := mul (V E21 19 cc (by simp [hE21, hE20, hE19, hE18])
      (by rw [hE21, hE20, hE19, hE18]; rfl) (hWn cc (by omega)))
    (V E21 9 Wd (by simp [hE21, hE20, hE19, hE18]) (by rw [hE21, hE20, hE19, hE18]; rfl)
      (hWn Wd (by omega))) (by rw [hCW]; exact hWn CW (by omega))
  rw [hCW] at lb
  set E22 := E21 ++ [CW] with hE22
  have hl22 : E22.length = 22 := by simp [hE22, hE21, hE20, hE19, hE18]
  have rC : ∀ k < Wd, Sr2lnkrexG W S PB D ν
      (.sub (.c 1) (.ld (.add (.v 7) (.add (.v 21) (.v 22))))) (E22 ++ [k]) (1 - gC k) 137 := by
    intro k hk
    obtain ⟨c1, c2, c3⟩ := hC k hk
    have g7 : (E22 ++ [k]).getD 7 0 = FC := by rw [hE22, hE21, hE20, hE19, hE18]; rfl
    have g21 : (E22 ++ [k]).getD 21 0 = CW := by rw [hE22, hE21, hE20, hE19, hE18]; rfl
    have g22 : (E22 ++ [k]).getD 22 0 = k := by rw [hE22, hE21, hE20, hE19, hE18]; rfl
    have a := add (V _ 7 FC (by simp [hl22]) g7 (hWn FC (by omega)))
      (add (V _ 21 CW (by simp [hl22]) g21 (hWn CW (by omega)))
        (V _ 22 k (by simp [hl22]) g22 (hWn k (by omega))) (hWn _ (by omega)))
      (hWn _ (by omega))
    have l := ldv a (by omega) (Or.inl c2) c1 (hWn _ (by omega))
    exact sub (c (hWn 1 (by omega))) l
  have lN := sum (fun k => 1 - gC k) (V E22 9 Wd (by omega)
      (by rw [hE22, hE21, hE20, hE19, hE18]; rfl) (hWn Wd (by omega)))
    (by have := hWn (Wd + 1) (by omega); push_cast at this; exact this) rC
    (hWn _ (by omega))
  refine (lett lτ (lett lρ (lett lc (lett lz (lett lb (lett lN hb)))))).mono ?_
  have : Wd * (137 + 50) ≤ 200 * Wd := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  unfold sr2lake3vGAT
  omega

set_option maxHeartbeats 4000000 in
/-- **The decode expression rule.** -/
theorem sr2lake3v_gE {fin : Sr2lnkrexE} {y tf : ℕ}
    {H g PX nT TC TZ FC FI Wd U NOv M K1 K2 X1 X2 τ ρ cc z nN lo hi sl iv u ov lt SS x : ℕ}
    {G Bh Bc Bu Bv Kx : ℕ} (off gC gI : ℕ → ℕ)
    (hH : ∀ s < 14, ν (H + s) =
      (([PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1, X2] : List ℕ).getD s 0 : ℤ) ∧
      H + s < PB ∧
      ([PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1, X2] : List ℕ).getD s 0 ≤ S + Bh)
    (hPS : PB ≤ S)
    (hoff : ∀ t ≤ nT, ν (PX + t) = (off t : ℤ) ∧ PX + t < PB ∧ off t ≤ G) (hg : g ≤ G)
    (hτ : sr2lake3BsIt off nT g (Nat.log2 nT + 1) (Nat.log2 nT + 1) = τ)
    (hρ : g - off τ = ρ)
    (hc : ν (TC + τ) = (cc : ℤ) ∧ TC + τ < PB) (hz : ν (TZ + τ) = (z : ℤ) ∧ TZ + τ < PB)
    (hC : ∀ k < Wd, ν (FC + (cc * Wd + k)) = (gC k : ℤ) ∧ FC + (cc * Wd + k) < PB ∧ gC k ≤ 1)
    (hI : ∀ k < Wd, ν (FI + (cc * Wd + k)) = (gI k : ℤ) ∧ FI + (cc * Wd + k) < PB ∧
      gI k + 1 ≤ Bu)
    (hnN : ∑ k ∈ range Wd, (1 - gC k) = nN)
    (hlo : ρ % 2 ^ nN = lo) (hhi : ρ / 2 ^ nN = hi) (hsl : hi / M = sl) (hiv : hi % M = iv)
    (hu : iv / NOv = u) (hov : iv % NOv = ov) (hlt : cc / K1 % K2 = lt)
    (hSS : sr2lake3vSS gC gI Wd lo z = SS) (hx : sr2lake3vX U Wd u SS ov K2 lt = x)
    (hM : 1 ≤ M) (hNO : 1 ≤ NOv) (hK1 : 1 ≤ K1) (hK2 : 1 ≤ K2)
    (hMB : M ≤ Bv) (hNB : NOv ≤ Bv) (hK1B : K1 ≤ Bv) (hK2B : K2 ≤ Bv) (hcB : cc ≤ Bc)
    (hzB : z < 2 ^ Bu) (hWB : Wd ≤ Bu)
    (hKx : Bv + 2 ^ U * 2 ^ Wd + 2 ^ (U + Wd) * (Bv * Bv + Bv + 1) ≤ Kx)
    (hW : ((S + 32 * (Bh + nT + G + cc * Wd + Bc + z + 4 * Bv + Kx + 2 * 2 ^ Bu + Bu + 8) : ℕ) : ℤ)
      ≤ W)
    (hfin : (x : ℤ) ≤ W → Sr2lnkrexG W S PB D ν fin
      [H, PB, g, PX, nT, TC, TZ, FC, FI, Wd, U, NOv, M, K1, K2, X1, X2, τ, ρ, cc, z, cc * Wd, nN,
        lo, hi, sl, iv, u, ov, lt, SS, x] y tf) :
    Sr2lnkrexG W S PB D ν (sr2lake3vGE fin) [H, PB, g] y
      (tf + sr2lake3vGBT Wd U Bu + sr2lake3vGMT G Wd M NOv Bc K1 K2 + sr2lake3vGAT nT Wd) := by
  have hsC : ∑ k ∈ range Wd, (1 - gC k) ≤ Wd := by
    calc ∑ k ∈ range Wd, (1 - gC k) ≤ ∑ _k ∈ range Wd, 1 := sum_le_sum fun _ _ => by omega
      _ = Wd := by simp
  have hnW : nN ≤ Wd := hnN ▸ hsC
  have hτn : τ ≤ nT := hτ ▸ sr2lake3_bsIt_le off nT g _ _
  have hρG : ρ ≤ G := by have := (hoff τ hτn).2.2; omega
  have hloB : lo < 2 ^ Bu := by
    have h1 : lo < 2 ^ nN := hlo ▸ Nat.mod_lt _ Nat.one_le_two_pow
    have h2 : 2 ^ nN ≤ 2 ^ Bu := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hivM : iv < M := hiv ▸ Nat.mod_lt _ (by omega)
  have huB : u ≤ Bv := by have := hu ▸ Nat.div_le_self iv NOv; omega
  have hovB : ov ≤ Bv := by have := hov ▸ Nat.mod_lt iv (show 0 < NOv by omega); omega
  have hltB : lt ≤ Bv := by have := hlt ▸ Nat.mod_lt (cc / K1) (show 0 < K2 by omega); omega
  have hWp : 2 ^ Wd ≤ 2 ^ Bu := Nat.pow_le_pow_right (by norm_num) hWB
  have hBl : Bu < 2 ^ Bu := Nat.lt_two_pow_self
  generalize hPB : 2 ^ Bu = PBu at hW hWp hBl
  have hWn : ∀ n : ℕ, n ≤ S + 32 * (Bh + nT + G + cc * Wd + Bc + z + 4 * Bv + Kx + 2 * PBu + Bu + 8) →
      (n : ℤ) ≤ W := fun n hn => le_trans (Int.ofNat_le.mpr hn) hW
  have hB := sr2lake3v_gB (S := S) (PB := PB) (D := D) (ν := ν) (W := W) gC gI (Bv := Bv)
    (Kx := Kx) hPS hC hI hzB hloB hWB huB hovB hK2B hltB hKx hSS hx
    (hWn _ (by rw [← hPB]; omega)) hfin
  have hMm := sr2lake3v_gM (G := G) (Bc := Bc) hρG hnW hM hNO hK1 hK2 hcB hlo hhi hsl hiv hu hov
    hlt (hWn _ (by omega)) hB
  exact sr2lake3v_gA (Bh := Bh) off gC hH hPS hoff hg hτ hρ hc hz hC hnN (hWn _ (by omega)) hMm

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
# W16(a) affine kind RAM, wTups: the SIG blocks (`ModSr2LayAffineKindRamTuSg`)

Prefix `sr2lake3t`. **`sr2lake3t_sig_meets`**: the call-fill of the strided copy `sr2lake3CpE`
(rule `sr2lake3_cpE`) over `i < nT·nb` with header `[CLS + 2, 1 + nb, nb]` at `H` copies the
signature words of the wEdges class table (`CLS[1 + (1+nb)τ + 1 + r]`) to
`SIGA + nb·τ + r` (`τ < nT`, `r < nb`), the SIG block of tuple `τ` named by TT word 5
(ModSr2LayAffineKindRamTuTt).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The SIG header. -/
def sr2lake3tSgH (CLS nb : ℕ) : List ℕ := [CLS + 2, 1 + nb, nb]

/-- The scratch block of the strided copy. -/
def sr2lake3tCpD : ℕ := 3 + sr2lnkrexDep sr2lake3CpE

/-- The time of the SIG fill. -/
def sr2lake3tSgT (nT nb : ℕ) : ℕ :=
  sr2lake3FillT (nT * nb) (2 * sr2lnkrexmLdT (nT * nb + nb) (nT * nb + nb) + 700 + 40)

set_option maxHeartbeats 4000000 in
/-- **The SIG fill.** -/
theorem sr2lake3t_sig_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3CpE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A nT nb H PB CLS B : ℕ}
    (sg : ℕ → ℕ → ℕ)
    (hH : ∀ s < 3, μ (H + s) = ((sr2lake3tSgH CLS nb).getD s 0 : ℤ))
    (hHo : H + 3 ≤ A ∨ A + nT * nb ≤ H) (hHP : H + 3 ≤ PB)
    (hR : ∀ τ < nT, ∀ r < nb, μ (CLS + 1 + (1 + nb) * τ + 1 + r) = (sg τ r : ℤ) ∧
      CLS + 1 + (1 + nb) * τ + 1 + r < PB ∧
      (CLS + 1 + (1 + nb) * τ + 1 + r < A ∨ A + nT * nb ≤ CLS + 1 + (1 + nb) * τ + 1 + r) ∧
      sg τ r ≤ B)
    (hAP : A + nT * nb ≤ PB) (hsp : PB + sr2lake3tCpD ≤ lim.space)
    (hW : ((lim.space + 16 * (B + nT * nb + nb + 2) : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(A : ℤ), ((nT * nb : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ (sr2lake3tSgT nT nb)
      fun r μ' => r = 0 ∧
        (∀ τ < nT, ∀ r < nb, μ' (A + nb * τ + r) = (sg τ r : ℤ)) ∧
        ∀ x < PB, (x < A ∨ A + nT * nb ≤ x) → μ' x = μ x := by
  have hm := sr2lake3FillX_meets (D := sr2lake3tCpD)
    (t := 2 * sr2lnkrexmLdT (nT * nb + nb) (nT * nb + nb) + 700) hp hq hdiv hpow hlog (μ := μ)
    (A := A) (n := nT * nb) (H := H) (PB := PB) (fun i => sg (i / nb) (i % nb)) hAP le_rfl hsp
    hsw hd (fun i hi μc h1 h2 => ?_)
  · refine hm.mono le_rfl fun r μ' ⟨h1, h2, h3⟩ => ⟨h1, fun τ hτ r hr => ?_, h3⟩
    have hi : nb * τ + r < nT * nb := by
      have : nb * τ + r < nb * (τ + 1) := by rw [Nat.mul_succ]; omega
      have : nb * (τ + 1) ≤ nb * nT := Nat.mul_le_mul_left _ hτ
      rw [Nat.mul_comm nT]; omega
    have := h2 (nb * τ + r) hi
    have hnb : 0 < nb := by omega
    rw [show nb * τ + r = r + nb * τ by ring, Nat.add_mul_div_left _ _ hnb,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr, Nat.zero_add] at this
    rw [add_assoc, show nb * τ + r = r + nb * τ by ring]
    exact this
  have hin : ∀ x < PB, (x < A ∨ A + nT * nb ≤ x) →
      sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc x = μ x := fun x hx hx' => by
    rw [sr2lake3_edIn_lt hx, h2 x hx (by omega)]
  obtain ⟨-, -, hnb⟩ := sr2lake3g_divmod hi
  have hmn := sr2lnkrexm_ldT_mono (x := i) (y := nb) (X := nT * nb + nb) (Y := nT * nb + nb)
    (by omega) (by omega)
  refine (Sr2lnkrexG.sr2lake3_cpE (H := H) (B := CLS + 2) (St := 1 + nb) (m := nb) (n := nT)
    (i := i) (Bd := B) sg (fun s hs => ⟨?_, by omega⟩) (fun τ hτ r hr => ?_) (by omega) hi
    (by
      have h0 : 0 < nT := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
      have := (hR 0 h0 (nb - 1) (by omega)).2.1
      simp only [Nat.mul_zero, Nat.add_zero] at this; omega) (by
      exact le_trans (by exact_mod_cast (show lim.space + 16 * (B + i + nb + 2) ≤
        lim.space + 16 * (B + nT * nb + nb + 2) by omega)) hW)).mono (by omega)
  · rw [hin _ (by omega) (by omega), hH s hs]; rfl
  · obtain ⟨a1, a2, a3, a4⟩ := hR τ hτ r hr
    have e : CLS + 2 + (1 + nb) * τ + r = CLS + 1 + (1 + nb) * τ + 1 + r := by ring
    rw [e]
    exact ⟨by rw [hin _ a2 a3, a1], a2, a4⟩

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
# W16(a) affine kind RAM, wTups: the prefix-sum tables PV / PJ / SB (`ModSr2LayAffineKindRamTuTtPs`)

Prefix `sr2lake3t`. **`sr2lake3t_ps_meets`**: the call-fill of `sr2lake3PsE` (rule `sr2lake3_psE`)
over `i ≤ nT`, header `[A, T1, T2, fl]` at `H` (`A` the table itself), writes
`A[i] = Σ_{j<i} T1[j] · (fl = 0 ? 1 : T2[j])`. Use: PV (`T1 = CR`, `fl = 0`), PJ (`T1 = CJ`,
`fl = 0`), SB (`T1 = CR`, `T2 = CJ`, `fl = 1`: `sr2lkrtSB`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The prefix-sum value. -/
def sr2lake3tPsV (f g : ℕ → ℕ) (fl i : ℕ) : ℕ :=
  ∑ j ∈ range i, f j * (if fl = 0 then 1 else g j)

theorem sr2lake3t_psV_succ (f g : ℕ → ℕ) (fl j : ℕ) :
    sr2lake3tPsV f g fl (j + 1) = sr2lake3tPsV f g fl j + f j * (if fl = 0 then 1 else g j) :=
  sum_range_succ _ _

theorem sr2lake3t_psV_mono (f g : ℕ → ℕ) (fl : ℕ) {i i' : ℕ} (h : i ≤ i') :
    sr2lake3tPsV f g fl i ≤ sr2lake3tPsV f g fl i' :=
  sum_le_sum_of_subset (by intro x hx; simp at hx ⊢; omega)

/-- The scratch block of the prefix-sum procedure. -/
def sr2lake3tPsD : ℕ := 3 + sr2lnkrexDep sr2lake3PsE

/-- The time of a prefix fill over `i ≤ nT`. -/
def sr2lake3tPsT (nT : ℕ) : ℕ := sr2lake3FillT (nT + 1) (800 + 40)

set_option maxHeartbeats 4000000 in
/-- **A prefix-sum fill.** -/
theorem sr2lake3t_ps_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3PsE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A nT H PB T1 T2 fl B : ℕ}
    (f g : ℕ → ℕ)
    (hH : ∀ s < 4, μ (H + s) = (([A, T1, T2, fl] : List ℕ).getD s 0 : ℤ))
    (hHo : H + 4 ≤ A ∨ A + nT + 1 ≤ H) (hHP : H + 4 ≤ PB)
    (hT1 : ∀ j < nT, μ (T1 + j) = (f j : ℤ) ∧ T1 + j < PB ∧ (T1 + j < A ∨ A + nT + 1 ≤ T1 + j))
    (hT2 : fl ≠ 0 → ∀ j < nT, μ (T2 + j) = (g j : ℤ) ∧ T2 + j < PB ∧
      (T2 + j < A ∨ A + nT + 1 ≤ T2 + j))
    (hT12 : T1 ≤ lim.space ∧ T2 ≤ lim.space)
    (hB : sr2lake3tPsV f g fl nT ≤ B ∧ ∀ j < nT, f j ≤ B ∧ (fl ≠ 0 → g j ≤ B))
    (hAP : A + nT + 1 ≤ PB) (hsp : PB + sr2lake3tPsD ≤ lim.space)
    (hW : ((lim.space + B + fl + nT + 1 : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(A : ℤ), ((nT + 1 : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ (sr2lake3tPsT nT)
      fun r μ' => r = 0 ∧ (∀ i ≤ nT, μ' (A + i) = (sr2lake3tPsV f g fl i : ℤ)) ∧
        ∀ x < PB, (x < A ∨ A + nT + 1 ≤ x) → μ' x = μ x := by
  have hm := sr2lake3FillX_meets (D := sr2lake3tPsD) (t := 800) hp hq hdiv hpow hlog (μ := μ)
    (A := A) (n := nT + 1) (H := H) (PB := PB) (fun i => sr2lake3tPsV f g fl i) (by omega)
    le_rfl hsp hsw hd (fun i hi μc h1 h2 => ?_)
  · refine hm.mono le_rfl fun r μ' ⟨h1, h2, h3⟩ => ⟨h1, fun i hi => h2 i (by omega),
      fun x hx hx' => h3 x hx (by omega)⟩
  have hin : ∀ x < PB, (x < A ∨ A + nT + 1 ≤ x) →
      sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc x = μ x := fun x hx hx' => by
    rw [sr2lake3_edIn_lt hx, h2 x hx (by omega)]
  have hmo : ∀ j ≤ nT, sr2lake3tPsV f g fl j ≤ B := fun j hj =>
    (sr2lake3t_psV_mono f g fl hj).trans hB.1
  refine Sr2lnkrexG.sr2lake3_psE (H := H) (A := A) (T1 := T1) (T2 := T2) (fl := fl) (i := i)
    (Bd := B) f g (fun j => sr2lake3tPsV f g fl j) (fun s hs => ⟨?_, by omega⟩) (by omega)
    ⟨by omega, hT12.1, hT12.2⟩ (fun j hj => ⟨?_, by omega⟩) (fun j hj => ?_)
    (fun hfl j hj => ?_) (by simp [sr2lake3tPsV]) (fun j _ => sr2lake3t_psV_succ f g fl j)
    (fun j hj => ⟨hmo j (by omega), (hB.2 j (by omega)).1, (hB.2 j (by omega)).2,
      hmo (j + 1) (by omega)⟩)
    (le_trans (by exact_mod_cast (show lim.space + B + fl + i + 1 ≤
      lim.space + B + fl + nT + 1 by omega)) hW)
  · rw [hin _ (by omega) (by omega), hH s hs]
  · rw [sr2lake3_edIn_lt (by omega), h1 j hj]
  · obtain ⟨a1, a2, a3⟩ := hT1 j (by omega)
    exact ⟨by rw [hin _ a2 a3, a1], a2⟩
  · obtain ⟨a1, a2, a3⟩ := hT2 hfl j (by omega)
    exact ⟨by rw [hin _ a2 a3, a1], a2⟩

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
# W16(a) affine kind RAM, wTups: the 8-word tuple table TT (`ModSr2LayAffineKindRamTuTt`)

Prefix `sr2lake3t`. **`sr2lake3t_tt_meets`**: the call-fill of the interleave expression
`sr2lake3IlE` (rule `sr2lake3_ilE`, ModSr2LayAffineKindRamTuGen) over `i < 8 nT`, with the 41-word
header `sr2lake3tTtH` at `H`, writes the core's tuple table (`Sr2lkrtCoreIn.ttab`):

  `TT[8τ + w] = (pop τ, cR τ, cJ τ, VOFA + pv τ, JOFA + pj τ, SIGA + nb·τ, nb, sb τ)_w`,

where `pop τ = CLS[1 + (1+nb)τ]` (the wEdges class table), `cR τ = CR[τ]`, `cJ τ = CJ[τ]`,
`pv τ = PV[τ]`, `pj τ = PJ[τ]`, `sb τ = SB[τ]` are read from memory. The SIG block of tuple `τ` is
then at `SIGA + nb·τ` (the strided copy of ModSr2LayAffineKindRamTuSg).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The TT header (41 words): `m = 8`, then `(K, S', M, B, Sx)` for each of the 8 words. Words 5
and 6 read `ν(H) · 0`. -/
def sr2lake3tTtH (CLS nb CR CJ VOFA PV JOFA PJ SIGA SB H : ℕ) : List ℕ :=
  [8, 0, 0, 1, CLS + 1, 1 + nb, 0, 0, 1, CR, 1, 0, 0, 1, CJ, 1, VOFA, 0, 1, PV, 1,
    JOFA, 0, 1, PJ, 1, SIGA, nb, 0, H, 0, nb, 0, 0, H, 0, 0, 0, 1, SB, 1]


/-- The table read of word `w`. -/
def sr2lake3tTtR (pop cR cJ pv pj sb : ℕ → ℕ) (w τ : ℕ) : ℕ :=
  if w = 0 then pop τ else if w = 1 then cR τ else if w = 2 then cJ τ else if w = 3 then pv τ
  else if w = 4 then pj τ else if w = 7 then sb τ else 8

/-- The scratch block of the interleave procedure. -/
def sr2lake3tIlD : ℕ := 3 + sr2lnkrexDep sr2lake3IlE

/-- The time of the TT fill. -/
def sr2lake3tTtT (nT : ℕ) : ℕ :=
  sr2lake3FillT (8 * nT) (2 * sr2lnkrexmLdT (8 * nT + 8) (8 * nT + 8) + 1200 + 40)

/-- The TT words. -/
def sr2lake3tTtV (nb VOFA JOFA SIGA : ℕ) (pop cR cJ pv pj sb : ℕ → ℕ) (w τ : ℕ) : ℕ :=
  if w = 0 then pop τ else if w = 1 then cR τ else if w = 2 then cJ τ else if w = 3 then VOFA + pv τ
  else if w = 4 then JOFA + pj τ else if w = 5 then SIGA + nb * τ else if w = 6 then nb
  else sb τ

theorem sr2lake3t_ilV {CLS nb CR CJ VOFA PV JOFA PJ SIGA SB H : ℕ} {pop cR cJ pv pj sb : ℕ → ℕ}
    {w τ : ℕ} (hw : w < 8) :
    sr2lake3IlV (fun w t => (sr2lake3tTtH CLS nb CR CJ VOFA PV JOFA PJ SIGA SB H).getD
        (1 + 5 * w + t) 0) (sr2lake3tTtR pop cR cJ pv pj sb) w τ =
      sr2lake3tTtV nb VOFA JOFA SIGA pop cR cJ pv pj sb w τ := by
  unfold sr2lake3IlV sr2lake3tTtR sr2lake3tTtV
  interval_cases w <;> simp [sr2lake3tTtH]


end APSPResearch.Modular.SharedRows

end
end

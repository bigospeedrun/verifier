module

public import Submission.M119
public import Submission.M127
public import Submission.M128
public import Submission.M129
public import Submission.M131
public import Submission.M132
public import Submission.M134
public import Submission.M135
public import Submission.M137
public import Submission.M139
public import Submission.M140
public meta import Submission.M3
public import Submission.M50
public import Submission.M72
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
# Nested kind RAM, wTups: a block-decoded table stage (`ModSr2LayNestedKindRamTuBqS`)

Prefix `sr2lnkrtTuBqS`. Generic. **`sr2lnkrtTuBqS_meets`**: the stage `sr2lnkrtTuK_meets` for the
expression `sr2lnkrtTuBqE K e`: header `hv 0 = OFF, hv 1 = m, hv 2 = dv, …`, prefix table `off`
(`m + 1` cells at `OFF`, below `PB`), table cell `i` = `V τ ρ f` with `τ, ρ, f` the block decode of
`i`. **`sr2lnkrtTuBqS_val`**: the cell `(off τ + ρ) * dv + f` holds `V τ ρ f`.
This is the shape of the WB (`dv = nW`), NB and JOF (`dv = 1`) tables.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The quantified rule shape of `sr2lnkrtTuBqS_meets`. -/
def Sr2lnkrtTuBqSQ (PB D A n H K : ℕ) (hvf : ℕ → ℕ) (μ : ℕ → ℤ) (m dv : ℕ) (off : ℕ → ℕ)
    (Pr : (ℕ → ℤ) → ℕ → ℕ → ℕ → List ℕ → Prop) : Prop :=
  ∀ ν : ℕ → ℤ, (∀ s < K, ν (H + s) = (hvf s : ℤ)) →
    (∀ x, sr2lnkrtTuXzO PB D x → (x < H ∨ H + K ≤ x) → (x < A ∨ A + n ≤ x) → ν x = μ x) →
    ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, ∀ f < dv, ∀ xs,
      Sr2lnkrtTuBqEnv K H PB hvf f τ ρ xs → Pr ν τ ρ f xs

/-- The decoded value of cell `i`. -/
def sr2lnkrtTuBqSVal (off : ℕ → ℕ) (m dv : ℕ) (V : ℕ → ℕ → ℕ → ℕ) (i : ℕ) : ℕ :=
  V (sr2lnkrtTuDcT off m (i / dv)) (i / dv - off (sr2lnkrtTuDcT off m (i / dv))) (i % dv)

/-- The cell index of block `τ`, row `ρ`, word `f` decodes back. -/
theorem sr2lnkrtTuBqS_val {off : ℕ → ℕ} (hmono : Monotone off) {m dv τ ρ f : ℕ} (hτ : τ < m)
    (hρ : ρ < off (τ + 1) - off τ) (hf : f < dv) (V : ℕ → ℕ → ℕ → ℕ) :
    sr2lnkrtTuBqSVal off m dv V ((off τ + ρ) * dv + f) = V τ ρ f := by
  have hdv : 0 < dv := by omega
  have e1 : ((off τ + ρ) * dv + f) / dv = off τ + ρ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hdv, Nat.div_eq_of_lt hf]; simp
  have e2 : ((off τ + ρ) * dv + f) % dv = f := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hf]
  have e3 : sr2lnkrtTuDcT off m (off τ + ρ) = τ :=
    sr2lnkrtTuDc_eq hmono hτ (by omega) (by omega)
  unfold sr2lnkrtTuBqSVal
  rw [e1, e2, e3]; congr 1; omega

set_option maxHeartbeats 4000000 in
/-- **A block-decoded table stage.** -/
theorem sr2lnkrtTuBqS_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D K : ℕ}
    {e : Sr2lnkrexE} (hK : 3 ≤ K) (hvf : ℕ → ℕ)
    (hp : P[p]? = some (sr2lake3sStBody fp ((List.range K).map hvf).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE K e)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A n H PB t nb : ℕ}
    (off : ℕ → ℕ) (hmono : Monotone off) (h0 : off 0 = 0) {m dv : ℕ} (V : ℕ → ℕ → ℕ → ℕ)
    (hn : n = dv * off m) (hnb : n ≤ nb) (hdv : 1 ≤ dv) (hdvn : dv ≤ nb) (hm : off m ≤ nb)
    (h1 : hvf 1 = m) (h2 : hvf 2 = dv)
    (hAO : A + n ≤ PB ∨ PB + D ≤ A) (hAS : A + n ≤ lim.space)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE K e) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hHP : H + K ≤ PB) (hHA : H + K ≤ A ∨ A + n ≤ H)
    (hvW : ∀ s < K, ((hvf s : ℕ) : ℤ) ≤ lim.word)
    (hOffμ : ∀ c ≤ m, μ (hvf 0 + c) = (off c : ℤ)) (hOffB : hvf 0 + m < PB)
    (hOffH : hvf 0 + m < H ∨ H + K ≤ hvf 0) (hOffA : hvf 0 + m < A ∨ A + n ≤ hvf 0)
    (hW : ((lim.space + 16 * (2 * nb + m + 8) : ℕ) : ℤ) ≤ lim.word)
    (he : ∀ ν : ℕ → ℤ, (∀ s < K, ν (H + s) = (hvf s : ℤ)) →
      (∀ x, sr2lnkrtTuXzO PB D x → (x < H ∨ H + K ≤ x) → (x < A ∨ A + n ≤ x) → ν x = μ x) →
      ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, ∀ f < dv, ∀ xs,
      Sr2lnkrtTuBqEnv K H PB hvf f τ ρ xs → Sr2lnkrexG lim.word lim.space PB D ν e xs (V τ ρ f) t) :
    Meets lim P p d (sr2lake3sStArgs A n H PB ((List.range K).map hvf)) μ
      (sr2lnkrtTuKT K n (sr2lnkrtTuBqT K nb m t))
      (sr2lnkrtTuKPost PB D A n H ((List.range K).map hvf) (sr2lnkrtTuBqSVal off m dv V) μ) := by
  have hlen : ((List.range K).map hvf).length = K := by simp
  have hget : ∀ s < K, ((List.range K).map hvf).getD s 0 = hvf s := fun s hs => by
    simp [List.getD_eq_getElem?_getD, hs]
  have := sr2lnkrtTuK_meets (lim := lim) (P := P) (p := p) (d := d) (fp := fp) (q := q)
    (iDiv := iDiv) (iPow := iPow) (iLog := iLog) (D := D) (e := sr2lnkrtTuBqE K e)
    (hv := (List.range K).map hvf) hp hfp hq hdiv hpow hlog (μ := μ) (A := A) (n := n) (H := H)
    (PB := PB) (tq := sr2lnkrtTuBqT K nb m t) (sr2lnkrtTuBqSVal off m dv V) hAO hAS hD hsp hsw hd
    (by rw [hlen]; exact hHP) (by rw [hlen]; exact hHA) ?_
  · rw [hlen] at this; exact this
  intro i hi ν hν
  have hdvi : i < dv * off m := hn ▸ hi
  have hhdr : ∀ s < K, ν (H + s) = (hvf s : ℤ) ∧ (hvf s : ℤ) ≤ lim.word := fun s hs => by
    refine ⟨?_, hvW s hs⟩
    have := hν.hd (s := s) (by rw [hlen]; exact hs)
    rwa [hget s hs] at this
  have hoff : ∀ c ≤ m, ν (hvf 0 + c) = (off c : ℤ) ∧ hvf 0 + c < PB := fun c hc => by
    refine ⟨?_, by omega⟩
    rw [hν.keep (by omega) ?_ ?_, hOffμ c hc]
    · rcases hOffH with h | h
      · left; omega
      · right; rw [hlen]; omega
    · rcases hOffA with h | h
      · left; omega
      · right; omega
  have hb := Sr2lnkrexG.sr2lnkrtTuBq_G (W := lim.word) (S := lim.space) (PB := PB) (D := D) (ν := ν)
    (hK := hK) (e := e) (H := H) (i := i) hvf off hmono h0 (m := m) (dv := dv) (n := nb) (t := t)
    V hdvi (by omega) hdv hdvn hm hHP (by omega) hhdr h1 h2 hoff hW
    (fun τ hτ ρ hρ f hf xs hxs => he ν (fun s hs => by
        have := hν.hd (s := s) (by rw [hlen]; exact hs)
        rwa [hget s hs] at this) (fun x hx hH hA => by
        refine hν.2.2 x hx ?_ (by rcases hA with h | h <;> [left; right] <;> omega)
        rw [hlen]; exact hH) τ hτ ρ hρ f hf xs hxs)
  exact hb

/-- **The post in block form**: cell `(off τ + ρ) * dv + f` of the table holds `V τ ρ f`. -/
theorem sr2lnkrtTuBqS_post {PB D A n H : ℕ} {hv : List ℕ} {off : ℕ → ℕ} (hmono : Monotone off)
    {m dv : ℕ} (V : ℕ → ℕ → ℕ → ℕ) {μ μ' : ℕ → ℤ} {r : ℤ}
    (hn : n = dv * off m)
    (h : sr2lnkrtTuKPost PB D A n H hv (sr2lnkrtTuBqSVal off m dv V) μ r μ') {τ ρ f : ℕ}
    (hτ : τ < m) (hρ : ρ < off (τ + 1) - off τ) (hf : f < dv) :
    μ' (A + ((off τ + ρ) * dv + f)) = (V τ ρ f : ℕ) := by
  have hi : (off τ + ρ) * dv + f < n := by
    have h1 : off (τ + 1) ≤ off m := hmono (by omega)
    have h2 : off τ + ρ + 1 ≤ off m := by omega
    rw [hn]
    calc (off τ + ρ) * dv + f < (off τ + ρ) * dv + dv := by omega
      _ = (off τ + ρ + 1) * dv := by ring
      _ ≤ off m * dv := Nat.mul_le_mul_right _ h2
      _ = dv * off m := by ring
  rw [h.2.1 _ hi, sr2lnkrtTuBqS_val hmono hτ hρ hf V]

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
# Nested kind RAM, wTups: the per-tuple parameter prefix (`ModSr2LayNestedKindRamTuPf`)

Prefix `sr2lnkrtTuPf`. Generic. A table-body expression that needs per-tuple parameters
(`x = REP τ`, `κ`, `b`, `λ`, read from a tuple table `T[w τ + k]`) is written as the `lett` prefix
`sr2lnkrtTuPfE e1 e2 e3 e4 body`; the body then runs at the environment `xs ++ [x, κ, b, λ]`.
**`sr2lnkrtTuPfQ`**: the body rule shape at the prefixed environment, and
**`sr2lnkrtTuPfQ.toBq`** turns it into `Sr2lnkrtTuBqSQ` for the prefixed expression.
-/

namespace APSPResearch.Modular.SharedRows

/-- The read `T[w * τ + k]` (table address at level `lT`, tuple index at level `lτ`). -/
def sr2lnkrtTuPfRd (lT lτ w k : ℕ) : Sr2lnkrexE :=
  .ld (.add (.v lT) (.add (.mul (.v lτ) (.c w)) (.c k)))

/-- The four-read `lett` prefix. -/
def sr2lnkrtTuPfE (e1 e2 e3 e4 body : Sr2lnkrexE) : Sr2lnkrexE :=
  .lett e1 (.lett e2 (.lett e3 (.lett e4 body)))

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

/-- **The tuple-table read.** -/
theorem sr2lnkrtTuPf_rd {lT lτ w k T τ y M : ℕ} (hT : lT < env.length ∧ env.getD lT 0 = T)
    (hτ : lτ < env.length ∧ env.getD lτ 0 = τ) (hS : T + (τ * w + k) < S)
    (hout : T + (τ * w + k) < PB ∨ PB + D ≤ T + (τ * w + k))
    (hy : ν (T + (τ * w + k)) = y) (hyW : (y : ℤ) ≤ W) (hMW : (M : ℤ) ≤ W)
    (hM : T + (τ * w + k) + w + τ + 1 ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuPfRd lT lτ w k) env y 130 := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have gT := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hT.1 hT.2 (hWn T (by omega))
  have gτ := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hτ.1 hτ.2 (hWn τ (by omega))
  have gw := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := w)
    (hWn w (by omega))
  have gk := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := k)
    (hWn k (by omega))
  have gm := mul gτ gw (hWn _ (by nlinarith))
  have ga := add gm gk (hWn _ (by omega))
  have gs := add gT ga (hWn _ (by omega))
  exact (ldv gs hS hout hy hyW).mono (by omega)

/-- **The four-read prefix.** -/
theorem sr2lnkrtTuPf_G {e1 e2 e3 e4 body : Sr2lnkrexE} {x κ b l v t t1 t2 t3 t4 : ℕ}
    (h1 : Sr2lnkrexG W S PB D ν e1 env x t1)
    (h2 : Sr2lnkrexG W S PB D ν e2 (env ++ [x]) κ t2)
    (h3 : Sr2lnkrexG W S PB D ν e3 (env ++ [x, κ]) b t3)
    (h4 : Sr2lnkrexG W S PB D ν e4 (env ++ [x, κ, b]) l t4)
    (hb : Sr2lnkrexG W S PB D ν body (env ++ [x, κ, b, l]) v t) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuPfE e1 e2 e3 e4 body) env v
      (t1 + (t2 + (t3 + (t4 + t + 15) + 15) + 15) + 15) := by
  have h3' : Sr2lnkrexG W S PB D ν e3 (env ++ [x] ++ [κ]) b t3 := by simpa using h3
  have h4' : Sr2lnkrexG W S PB D ν e4 (env ++ [x] ++ [κ] ++ [b]) l t4 := by simpa using h4
  have hb' : Sr2lnkrexG W S PB D ν body (env ++ [x] ++ [κ] ++ [b] ++ [l]) v t := by simpa using hb
  exact lett h1 (lett h2 (lett h3' (lett h4' hb')))

end Sr2lnkrexG

/-- The body rule shape at the prefixed environment `xs ++ pf τ`. -/
def Sr2lnkrtTuPfQ (PB D A n H K : ℕ) (hvf : ℕ → ℕ) (μ : ℕ → ℤ) (m dv : ℕ) (off : ℕ → ℕ)
    (pf : ℕ → List ℕ)
    (Pr : (ℕ → ℤ) → ℕ → ℕ → ℕ → List ℕ → Prop) : Prop :=
  Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ ρ f xs => Pr ν τ ρ f (xs ++ pf τ)

/-- A region `[a, a + len)` that the round never touches: outside the frame `[PB, PB + D)`, the
header `[H, H + K)` and the table `[A, A + n)`. -/
def Sr2lnkrtTuKeep (PB D A n H K a len : ℕ) : Prop :=
  (a + len ≤ PB ∨ PB + D ≤ a) ∧ (a + len ≤ H ∨ H + K ≤ a) ∧ (a + len ≤ A ∨ A + n ≤ a)

theorem Sr2lnkrtTuKeep.eq {PB D A n H K a len : ℕ} {μ ν : ℕ → ℤ}
    (hk : ∀ x, sr2lnkrtTuXzO PB D x → (x < H ∨ H + K ≤ x) → (x < A ∨ A + n ≤ x) → ν x = μ x)
    (h : Sr2lnkrtTuKeep PB D A n H K a len) {x : ℕ} (h1 : a ≤ x) (h2 : x < a + len) :
    ν x = μ x := by
  obtain ⟨h3, h4, h5⟩ := h
  refine hk x ?_ ?_ ?_
  · unfold sr2lnkrtTuXzO; omega
  · omega
  · omega

theorem Sr2lnkrtTuKeep.sub {PB D A n H K a len a' len' : ℕ}
    (h : Sr2lnkrtTuKeep PB D A n H K a len) (h1 : a ≤ a') (h2 : a' + len' ≤ a + len) :
    Sr2lnkrtTuKeep PB D A n H K a' len' := by
  obtain ⟨h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **The prefix body rule to the block-decode rule.** -/
theorem sr2lnkrtTuPfQ_toBq {W : ℤ} {S PB D A n H K m dv t t1 t2 t3 t4 : ℕ} {hvf : ℕ → ℕ}
    {μ : ℕ → ℤ} {off : ℕ → ℕ} {e1 e2 e3 e4 body : Sr2lnkrexE} {V : ℕ → ℕ → ℕ → ℕ}
    (xv' κv' bv' lv' : ℕ → ℕ)
    (h1 : Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ _ _ xs =>
      Sr2lnkrexG W S PB D ν e1 xs (xv' τ) t1)
    (h2 : Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ _ _ xs =>
      Sr2lnkrexG W S PB D ν e2 (xs ++ [xv' τ]) (κv' τ) t2)
    (h3 : Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ _ _ xs =>
      Sr2lnkrexG W S PB D ν e3 (xs ++ [xv' τ, κv' τ]) (bv' τ) t3)
    (h4 : Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ _ _ xs =>
      Sr2lnkrexG W S PB D ν e4 (xs ++ [xv' τ, κv' τ, bv' τ]) (lv' τ) t4)
    (hb : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (fun τ => [xv' τ, κv' τ, bv' τ, lv' τ])
      fun ν τ ρ f env => Sr2lnkrexG W S PB D ν body env (V τ ρ f) t) :
    Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ ρ f xs =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuPfE e1 e2 e3 e4 body) xs (V τ ρ f)
        (t1 + (t2 + (t3 + (t4 + t + 15) + 15) + 15) + 15) := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  exact Sr2lnkrexG.sr2lnkrtTuPf_G (h1 ν hh hk τ hτ ρ hρ f hf xs hxs)
    (h2 ν hh hk τ hτ ρ hρ f hf xs hxs) (h3 ν hh hk τ hτ ρ hρ f hf xs hxs)
    (h4 ν hh hk τ hτ ρ hρ f hf xs hxs) (hb ν hh hk τ hτ ρ hρ f hf xs hxs)

/-- **A tuple-table read as a block-decode rule** (the read levels lie below the Bq environment). -/
theorem sr2lnkrtTuPf_rdQ {W : ℤ} {S PB D A n H K m dv w k T M : ℕ} {hvf : ℕ → ℕ}
    {μ : ℕ → ℤ} {off : ℕ → ℕ} {y : ℕ → ℕ} (sT : ℕ) (hsT : sT < K) (hvT : hvf sT = T)
    (ex : ℕ → List ℕ)
    (hS : ∀ τ < m, T + (τ * w + k) < S)
    (hKeep : ∀ τ < m, Sr2lnkrtTuKeep PB D A n H K (T + (τ * w + k)) 1)
    (hμ : ∀ τ < m, μ (T + (τ * w + k)) = y τ) (hyW : ∀ τ, (y τ : ℤ) ≤ W) (hMW : (M : ℤ) ≤ W)
    (hM : ∀ τ < m, T + (τ * w + k) + w + τ + 1 ≤ M) :
    Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ _ _ xs =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuPfRd (3 + sT) (5 + K) w k) (xs ++ ex τ) (y τ) 130 := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  obtain ⟨hl, -, -, hhv, -, hτx, -⟩ := hxs
  have hKp := hKeep τ hτ
  have hyn : ν (T + (τ * w + k)) = y τ := by
    rw [hKp.eq hk (by omega) (by omega), hμ τ hτ]
  refine Sr2lnkrexG.sr2lnkrtTuPf_rd (T := T) (τ := τ) (M := M) ⟨by simp; omega, ?_⟩
    ⟨by simp; omega, ?_⟩ (hS τ hτ) ?_ hyn (hyW τ) hMW (hM τ hτ)
  · rw [sr2lnkrexm_getD_left _ (by omega), hhv sT hsT, hvT]
  · rw [sr2lnkrexm_getD_left _ (by omega), hτx]
  · obtain ⟨h3 | h3, -, -⟩ := hKp <;> [left; right] <;> omega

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
# Nested kind RAM, wTups: the instance frame (`ModSr2LayNestedKindRamTuFm`)

Prefix `sr2lnkrtTuFm`. Generic. **`Sr2lnkrtTuFrame`** bundles, at the stage memory `μ`, the memory
facts every Nx / Ed builder reads (the radix data of `Sr2lnkrexrH`, the digit frame
`Sr2lnkrtTuNxFr`) together with the header slots that carry their addresses; **`.at_env`** delivers
`Sr2lnkrtTuAt`, the hypothesis record of the builders (`sr2lnkrtTuNx_tB`, `_eB`, `_rlB`, ...), at the
round memory `ν` and the prefixed block-decode environment `xs ++ [x, κ, b, λ]`
(`x` at level `7 + K`, `κ` at `8 + K`; every other level is a header slot `3 + s`).
-/

namespace APSPResearch.Modular.SharedRows

/-- The memory part of `Sr2lnkrexrH` (every field that does not mention the environment). -/
structure Sr2lnkrtTuFmR (Λ : Sr2lnkrexrL) (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ) (P Kc : ℕ)
    (ks : ℕ → ℕ) : Prop where
  hks : ∀ g < Λ.G, ν (P + (Λ.kOff + g)) = ks g
  kS : P + Λ.kOff + Λ.G ≤ S
  kB : PB + D ≤ P
  Kc0 : 0 < Kc
  ksle : ∀ g < Λ.G, ks g ≤ Kc
  SW : (S : ℤ) ≤ W

/-- Level `l` of `env` holds `v`. -/
def Sr2lnkrtTuLvl (env : List ℕ) (l v : ℕ) : Prop := l < env.length ∧ env.getD l 0 = v

theorem Sr2lnkrtTuLvl.app {env : List ℕ} {l v : ℕ} (h : Sr2lnkrtTuLvl env l v) (xs : List ℕ) :
    Sr2lnkrtTuLvl (env ++ xs) l v :=
  ⟨by simp; have := h.1; omega, by rw [sr2lnkrexm_getD_left _ h.1, h.2]⟩

/-- A header slot of the block-decode environment. -/
theorem sr2lnkrtTuLvl_hdr {K H PB f τ ρ s : ℕ} {hvf : ℕ → ℕ} {xs : List ℕ}
    (hxs : Sr2lnkrtTuBqEnv K H PB hvf f τ ρ xs) (hs : s < K) :
    Sr2lnkrtTuLvl xs (3 + s) (hvf s) := ⟨by rw [hxs.1]; omega, hxs.2.2.2.1 s hs⟩

/-- **The memory frame** (at the stage memory `μ`). -/
structure Sr2lnkrtTuFrame (Λ : Sr2lnkrexrL) (W : ℤ) (S PB D A n H K : ℕ) (hvf : ℕ → ℕ)
    (μ : ℕ → ℤ) (P t Kc : ℕ) (ks : ℕ → ℕ) (FR nT nF nB Dm : ℕ) (dg : ℕ → ℕ)
    (sP st sK sFR snT snF snB : ℕ) : Prop where
  R : Sr2lnkrtTuFmR Λ W S PB D μ P Kc ks
  F : Sr2lnkrtTuNxFr S PB D μ FR nT nF nB dg Dm
  keepR : Sr2lnkrtTuKeep PB D A n H K (P + Λ.kOff) Λ.G
  keepF : Sr2lnkrtTuKeep PB D A n H K FR (nB * (nT + nF))
  lP : Λ.lP = 3 + sP
  lt : Λ.lt = 3 + st
  lK : Λ.lK = 3 + sK
  sPK : sP < K
  stK : st < K
  sKK : sK < K
  sFRK : sFR < K
  snTK : snT < K
  snFK : snF < K
  snBK : snB < K
  hP : hvf sP = P
  ht : hvf st = t
  hK : hvf sK = Kc
  hFR : hvf sFR = FR
  hnT : hvf snT = nT
  hnF : hvf snF = nF
  hnB : hvf snB = nB

/-- **The hypothesis record of the Nx / Ed builders** at the round memory and the environment. -/
structure Sr2lnkrtTuAt (Λ : Sr2lnkrexrL) (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ) (env : List ℕ)
    (P t Kc : ℕ) (ks : ℕ → ℕ) (FR nT nF nB Dm : ℕ) (dg : ℕ → ℕ)
    (lFR lnT lnF lnB lx lκ x κ : ℕ) : Prop where
  H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks
  F : Sr2lnkrtTuNxFr S PB D ν FR nT nF nB dg Dm
  vFR : lFR < env.length ∧ env.getD lFR 0 = FR
  vnT : lnT < env.length ∧ env.getD lnT 0 = nT
  vnF : lnF < env.length ∧ env.getD lnF 0 = nF
  vnB : lnB < env.length ∧ env.getD lnB 0 = nB
  vx : lx < env.length ∧ env.getD lx 0 = x
  vκ : lκ < env.length ∧ env.getD lκ 0 = κ
  hlK : Λ.lK < env.length
  hnB : nB = t * Λ.G * Kc

theorem Sr2lnkrtTuFmR.xfer {Λ : Sr2lnkrexrL} {W : ℤ} {S PB D A n H K P Kc : ℕ} {ks : ℕ → ℕ}
    {μ ν : ℕ → ℤ} (R : Sr2lnkrtTuFmR Λ W S PB D μ P Kc ks)
    (hk : ∀ x, sr2lnkrtTuXzO PB D x → (x < H ∨ H + K ≤ x) → (x < A ∨ A + n ≤ x) → ν x = μ x)
    (hKeep : Sr2lnkrtTuKeep PB D A n H K (P + Λ.kOff) Λ.G) :
    Sr2lnkrtTuFmR Λ W S PB D ν P Kc ks :=
  ⟨fun g hg => by rw [hKeep.eq hk (by omega) (by omega)]; exact R.hks g hg,
    R.kS, R.kB, R.Kc0, R.ksle, R.SW⟩

theorem Sr2lnkrtTuNxFr.xfer {S PB D A n H K FR nT nF nB Dm : ℕ} {dg : ℕ → ℕ} {μ ν : ℕ → ℤ}
    (F : Sr2lnkrtTuNxFr S PB D μ FR nT nF nB dg Dm)
    (hk : ∀ x, sr2lnkrtTuXzO PB D x → (x < H ∨ H + K ≤ x) → (x < A ∨ A + n ≤ x) → ν x = μ x)
    (hKeep : Sr2lnkrtTuKeep PB D A n H K FR (nB * (nT + nF))) :
    Sr2lnkrtTuNxFr S PB D ν FR nT nF nB dg Dm :=
  ⟨F.hFR, F.hFS, fun i hi => by rw [hKeep.eq hk (by omega) (by omega)]; exact F.hdg i hi,
    F.dgD⟩

/-- **The frame at the round.** `pf τ = [x, κ, b, λ]` is the prefix; `x, κ` sit at `7 + K`, `8 + K`. -/
theorem Sr2lnkrtTuFrame.at_env {Λ : Sr2lnkrexrL} {W : ℤ} {S PB D A n H K : ℕ} {hvf : ℕ → ℕ}
    {μ : ℕ → ℤ} {P t Kc : ℕ} {ks : ℕ → ℕ} {FR nT nF nB Dm : ℕ} {dg : ℕ → ℕ}
    {sP st sK sFR snT snF snB : ℕ}
    (Fm : Sr2lnkrtTuFrame Λ W S PB D A n H K hvf μ P t Kc ks FR nT nF nB Dm dg sP st sK sFR snT snF snB)
    (hnB : nB = t * Λ.G * Kc)
    {ν : ℕ → ℤ}
    (hk : ∀ x, sr2lnkrtTuXzO PB D x → (x < H ∨ H + K ≤ x) → (x < A ∨ A + n ≤ x) → ν x = μ x)
    {f τ ρ : ℕ} {xs : List ℕ} (hxs : Sr2lnkrtTuBqEnv K H PB hvf f τ ρ xs) {x κ b l : ℕ} :
    Sr2lnkrtTuAt Λ W S PB D ν (xs ++ [x, κ, b, l]) P t Kc ks FR nT nF nB Dm dg
      (3 + sFR) (3 + snT) (3 + snF) (3 + snB) (7 + K) (8 + K) x κ := by
  have R' := Fm.R.xfer hk Fm.keepR
  have hdr := fun s (hs : s < K) => (sr2lnkrtTuLvl_hdr hxs hs).app [x, κ, b, l]
  have hlen : (xs ++ [x, κ, b, l]).length = 11 + K := by simp [hxs.1]; omega
  have hP := hdr sP Fm.sPK; have ht := hdr st Fm.stK; have hK := hdr sK Fm.sKK
  rw [Fm.hP] at hP; rw [Fm.ht] at ht; rw [Fm.hK] at hK
  have hFR' := hdr sFR Fm.sFRK; have hnT' := hdr snT Fm.snTK; have hnF' := hdr snF Fm.snFK
  have hnB' := hdr snB Fm.snBK
  rw [Fm.hFR] at hFR'; rw [Fm.hnT] at hnT'; rw [Fm.hnF] at hnF'; rw [Fm.hnB] at hnB'
  have hxl : (xs ++ [x, κ, b, l]).getD (7 + K) 0 = x := by
    have := sr2lnkrexm_getD_app xs [x, κ, b, l] 0
    rw [hxs.1] at this; simpa using this
  have hκl : (xs ++ [x, κ, b, l]).getD (8 + K) 0 = κ := by
    have := sr2lnkrexm_getD_app xs [x, κ, b, l] 1
    rw [hxs.1] at this; simpa [show 7 + K + 1 = 8 + K by omega] using this
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, R'.hks, R'.kS, R'.kB, R'.Kc0, R'.ksle, R'.SW⟩,
    Fm.F.xfer hk Fm.keepF, hFR', hnT', hnF', hnB', ⟨by omega, hxl⟩, ⟨by omega, hκl⟩, ?_, hnB⟩
  · rw [Fm.lP]; exact hP.1
  · rw [Fm.lt]; exact ht.1
  · rw [Fm.lK]; exact hK.1
  · rw [Fm.lP]; exact hP.2
  · rw [Fm.lt]; exact ht.2
  · rw [Fm.lK]; exact hK.2
  · rw [Fm.lK]; exact hK.1

/-- **The frame as a block-decode rule**: every builder rule stated at the prefixed environment
follows from its `Sr2lnkrtTuAt` form. -/
theorem Sr2lnkrtTuFrame.toPfQ {Λ : Sr2lnkrexrL} {W : ℤ} {S PB D A n H K : ℕ} {hvf : ℕ → ℕ}
    {μ : ℕ → ℤ} {P t Kc : ℕ} {ks : ℕ → ℕ} {FR nT nF nB Dm : ℕ} {dg : ℕ → ℕ}
    {sP st sK sFR snT snF snB m dv : ℕ} {off : ℕ → ℕ}
    (Fm : Sr2lnkrtTuFrame Λ W S PB D A n H K hvf μ P t Kc ks FR nT nF nB Dm dg sP st sK sFR snT snF snB)
    (hnB : nB = t * Λ.G * Kc) (xv κv bv lv : ℕ → ℕ)
    {Pr : (ℕ → ℤ) → ℕ → ℕ → ℕ → List ℕ → Prop}
    (hPr : ∀ ν τ ρ f env, τ < m →
      Sr2lnkrtTuAt Λ W S PB D ν env P t Kc ks FR nT nF nB Dm dg (3 + sFR) (3 + snT) (3 + snF)
        (3 + snB) (7 + K) (8 + K) (xv τ) (κv τ) → Pr ν τ ρ f env) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (fun τ => [xv τ, κv τ, bv τ, lv τ]) Pr := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  exact hPr ν τ ρ f _ hτ (Fm.at_env hnB hk hxs)

/-- **The staged WB block frame** (memory `μ`, table `WB[(off τ + ρ) * nW + 3 β + k]`, `nW = 3 nB`). -/
structure Sr2lnkrtTuFrameB (S PB D A n H K : ℕ) (μ : ℕ → ℤ) (WB nB m : ℕ) (off : ℕ → ℕ)
    (Wm : ℕ) (wd : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop where
  mono : Monotone off
  keepWB : Sr2lnkrtTuKeep PB D A n H K WB (off m * (3 * nB))
  wbPB : WB + off m * (3 * nB) ≤ PB ∨ PB + D ≤ WB
  wbS : WB + off m * (3 * nB) ≤ S
  hwd : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, ∀ β < nB, ∀ k < 3,
    μ (WB + (off τ + ρ) * (3 * nB) + 3 * β + k) = wd τ ρ β k
  wdW : ∀ τ ρ β k, wd τ ρ β k ≤ Wm

/-- **The staged block data of row `(τ, ρ)`** at the round memory. -/
theorem Sr2lnkrtTuFrameB.bk {S PB D A n H K WB nB m : ℕ} {μ ν : ℕ → ℤ} {off : ℕ → ℕ}
    {Wm : ℕ} {wd : ℕ → ℕ → ℕ → ℕ → ℕ} (B : Sr2lnkrtTuFrameB S PB D A n H K μ WB nB m off Wm wd)
    (hk : ∀ x, sr2lnkrtTuXzO PB D x → (x < H ∨ H + K ≤ x) → (x < A ∨ A + n ≤ x) → ν x = μ x)
    {FR nT nF Dm : ℕ} {dg : ℕ → ℕ} (F : Sr2lnkrtTuNxFr S PB D ν FR nT nF nB dg Dm)
    {τ ρ : ℕ} (hτ : τ < m) (hρ : ρ < off (τ + 1) - off τ) :
    Sr2lnkrtEdXBk S PB D ν FR (WB + (off τ + ρ) * (3 * nB)) nT nF nB (wd τ ρ) dg Wm Dm := by
  have h1 : off (τ + 1) ≤ off m := B.mono (by omega)
  have h2 : (off τ + ρ + 1) * (3 * nB) ≤ off m * (3 * nB) :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : (off τ + ρ + 1) * (3 * nB) = (off τ + ρ) * (3 * nB) + 3 * nB := by ring
  rw [h3] at h2
  have hS := B.wbS
  refine ⟨F.hFR, ?_, F.hFS, by omega, ?_, F.hdg, fun β _ k _ => B.wdW τ ρ β k, F.dgD⟩
  · rcases B.wbPB with h | h <;> [left; right] <;> omega
  · intro β hβ k hk3
    have hβ3 : 3 * β + k < 3 * nB := by omega
    have hle : (off τ + ρ) * (3 * nB) + (3 * β + k) < off m * (3 * nB) := by omega
    rw [show WB + (off τ + ρ) * (3 * nB) + 3 * β + k = WB + ((off τ + ρ) * (3 * nB) + (3 * β + k))
      by ring, B.keepWB.eq hk (by omega) (by omega),
      show WB + ((off τ + ρ) * (3 * nB) + (3 * β + k)) = WB + (off τ + ρ) * (3 * nB) + 3 * β + k
        by ring]
    exact B.hwd τ hτ ρ hρ β hβ k hk3

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the per-tuple parameter columns, prefix (`ModSr2LayNestedKindRamTuPt`)

Prefix `sr2lnkrtTuPt`. Generic. The parameter table of tuple `τ` is four columns `C_k[τ]`
(`k = 0..3`: `x`, `κ`, `b`, `λ`), each filled by a header-reading stage (`sr2lnkrtTuKPm_meets`, body
at `[H, PB, i] ++ hv`, `i = τ`). With `q = REP[τ]`, edge row `EDG + 1 + 5 q + (v', j, v, a, τ)`,
`a₁ = POOL[j]`: `x = tagIx a`, `κ = famIx a`, `b = [famIx a ≠ famIx a₁]`, `λ = tagIx a₁`.
**`sr2lnkrtTuPtE lR lE lP ℓ body`** reads `q, j, a, a₁` (levels `ℓ .. ℓ+3`, `ℓ` = the header
environment length), rule **`sr2lnkrtTuPt_G`**.
Then `sr2lnkrtTuPt_hrad` gives the radix record `Sr2lnkrexrH` at any header environment.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- The four-read prefix: `q = REP[i]`, `j`, `a` of edge `q`, `a₁ = POOL[j]`. -/
def sr2lnkrtTuPtE (lR lE lP ℓ : ℕ) (body : Sr2lnkrexE) : Sr2lnkrexE :=
  .lett (.ld (.add (.v lR) (.v 2)))
    (.lett (.ld (.add (.v lE) (.add (.mul (.v ℓ) (.c 5)) (.c 2))))
      (.lett (.ld (.add (.v lE) (.add (.mul (.v ℓ) (.c 5)) (.c 4))))
        (.lett (.ld (.add (.v lP) (.v (ℓ + 1)))) body)))

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- A level read. -/
theorem sr2lnkrtTuPt_lv {env : List ℕ} {l a : ℕ} (h : Sr2lnkrtTuLvl env l a) (hW : (a : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.v l) env a 15 := by
  have := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) h.1 h.2 hW
  exact this


end Sr2lnkrexG

/-- The memory / level facts of the four reads (the hypotheses of `sr2lnkrtTuPt_G`). -/
structure Sr2lnkrtTuPtRd (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ) (env : List ℕ)
    (lR lE lP R E Pl i q j a a1 M : ℕ) : Prop where
  hR : Sr2lnkrtTuLvl env lR R
  hE : Sr2lnkrtTuLvl env lE E
  hP : Sr2lnkrtTuLvl env lP Pl
  hi : Sr2lnkrtTuLvl env 2 i
  hq : ν (R + i) = q
  hj : ν (E + (q * 5 + 2)) = j
  ha : ν (E + (q * 5 + 4)) = a
  ha1 : ν (Pl + j) = a1
  hSq : R + i < S
  hSj : E + (q * 5 + 2) < S
  hSa : E + (q * 5 + 4) < S
  hS1 : Pl + j < S
  hOq : R + i < PB ∨ PB + D ≤ R + i
  hOj : E + (q * 5 + 2) < PB ∨ PB + D ≤ E + (q * 5 + 2)
  hOa : E + (q * 5 + 4) < PB ∨ PB + D ≤ E + (q * 5 + 4)
  hO1 : Pl + j < PB ∨ PB + D ≤ Pl + j
  hMW : (M : ℤ) ≤ W
  hM : R + E + Pl + i + q + j + a + a1 + 5 * q + 10 ≤ M


/-- The extended-environment level facts. -/
theorem sr2lnkrtTuPt_lva (env : List ℕ) (q j a a1 : ℕ) :
    Sr2lnkrtTuLvl (env ++ [q, j, a, a1]) (env.length + 2) a ∧
      Sr2lnkrtTuLvl (env ++ [q, j, a, a1]) (env.length + 3) a1 := by
  have h2 := sr2lnkrexm_getD_app env [q, j, a, a1] 2
  have h3 := sr2lnkrexm_getD_app env [q, j, a, a1] 3
  exact ⟨⟨by simp, by simpa using h2⟩, ⟨by simp, by simpa using h3⟩⟩

/-- **The radix record at a header environment.** -/
theorem Sr2lnkrtTuFrame.hrad {Λ : Sr2lnkrexrL} {W : ℤ} {S PB D A n H K : ℕ} {hvf : ℕ → ℕ}
    {μ : ℕ → ℤ} {P t Kc : ℕ} {ks : ℕ → ℕ} {FR nT nF nB Dm : ℕ} {dg : ℕ → ℕ}
    {sP st sK sFR snT snF snB : ℕ}
    (Fm : Sr2lnkrtTuFrame Λ W S PB D A n H K hvf μ P t Kc ks FR nT nF nB Dm dg sP st sK sFR snT snF snB)
    {ν : ℕ → ℤ}
    (hk : ∀ x, sr2lnkrtTuXzO PB D x → (x < H ∨ H + K ≤ x) → (x < A ∨ A + n ≤ x) → ν x = μ x)
    {env : List ℕ} (hdr : ∀ s < K, Sr2lnkrtTuLvl env (3 + s) (hvf s)) :
    Sr2lnkrexrH Λ W S PB D ν env P t Kc ks := by
  have R' := Fm.R.xfer hk Fm.keepR
  have hP := hdr sP Fm.sPK; have ht := hdr st Fm.stK; have hK := hdr sK Fm.sKK
  rw [Fm.hP] at hP; rw [Fm.ht] at ht; rw [Fm.hK] at hK
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, R'.hks, R'.kS, R'.kB, R'.Kc0, R'.ksle, R'.SW⟩
  · rw [Fm.lP]; exact hP.1
  · rw [Fm.lt]; exact ht.1
  · rw [Fm.lK]; exact hK.1
  · rw [Fm.lP]; exact hP.2
  · rw [Fm.lt]; exact ht.2
  · rw [Fm.lK]; exact hK.2

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the parameter-column reads from the round memory (`ModSr2LayNestedKindRamTuPtN`)

Prefix `sr2lnkrtTuPtN`. Generic. **`sr2lnkrtTuPtN_rd`**: the read facts `Sr2lnkrtTuPtRd` of the column
prefix at the stage environment `[H, PB, i] ++ hv`, from the round memory hypothesis
`sr2lnkrtTuKNu` and the start-memory values of `REP`, the edge table and `POOL`.
-/

namespace APSPResearch.Modular.SharedRows

/-- A cell untouched by a stage round: below `PB`, outside the header and the table. -/
def Sr2lnkrtTuPtOk (PB H hl A n x : ℕ) : Prop :=
  x < PB ∧ (x < H ∨ H + hl ≤ x) ∧ (x < A ∨ A + n ≤ x)

theorem sr2lnkrtTuPtN_keep {PB D A H : ℕ} {hv : List ℕ} {val : ℕ → ℕ} {μ ν : ℕ → ℤ} {i n x : ℕ}
    (h : sr2lnkrtTuKNu PB D A H hv val μ i ν) (hi : i ≤ n)
    (hx : Sr2lnkrtTuPtOk PB H hv.length A n x) : ν x = μ x :=
  h.keep hx.1 hx.2.1 (by rcases hx.2.2 with h | h <;> [left; right] <;> omega)


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the donor-address column `dw` (`ModSr2LayNestedKindRamTuPtD`)

Prefix `sr2lnkrtTuPtD`. Generic. The fifth per-tuple parameter `dw[τ] = DWE + REP[τ] * nW` (the staged
donor-word address of tuple `τ`) as a column stage: **`sr2lnkrtTuPtD_meets`** (the `sr2lnkrtTuPtM_meets` shape
with the fixed body `DWE + q * nW`, `q = REP[i]` at the first `PtE` level; header slots `sD`, `snW`).
Result: `T[i] = DWE + qf i * nW` for `i < n`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

/-- The column body: `DWE + q * nW`. -/
def sr2lnkrtTuPtDE (sD snW ℓ : ℕ) : Sr2lnkrexE := .add (.v (3 + sD)) (.mul (.v ℓ) (.v (3 + snW)))



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the column rules in the `hcol` shape of the stage (`ModSr2LayNestedKindRamTuPtS`)

Prefix `sr2lnkrtTuPtS`. Generic. **`sr2lnkrtTuPtS_x`**, **`_l`**, **`_k`**, **`_b`**: the `hcol` argument of
`sr2lnkrtTuPtM_meets` for the four columns (body at `ℓ = 3 + |hv| + 4`, level `3 + |hv| + 2` is `a`, `+ 3` is `a₁`). The value is any `val` that equals the flat encoding
(`hval`), so the stage statement is in terms of `val`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

theorem sr2lnkrtTuPtS_len (H PB i : ℕ) (hv : List ℕ) : ([H, PB, i] ++ hv).length = 3 + hv.length := by
  simp; omega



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
# Nested kind RAM, wTups: the Nx builders as block-decode rules (`ModSr2LayNestedKindRamTuFq`)

Prefix `sr2lnkrtTuFq`. **`sr2lnkrtTuFq_tB`**: the target-mask builder `sr2lnkrtTuNx_tB` as a
`Sr2lnkrtTuPfQ` rule from the instance frame `Sr2lnkrtTuFrame`: its `Sr2lnkrexrH` / `Sr2lnkrtTuNxFr` /
level hypotheses are discharged by `Sr2lnkrtTuFrame.toPfQ`; only the numeric bounds stay.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexG



/-- **The real-position mask builder as a block-decode rule.** -/
theorem sr2lnkrtTuFq_rlB {W : ℤ} {S PB D A n H K : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ}
    {mb dv : ℕ} {WM0 WM1 WM2 : List ℕ} {Dm : ℕ}
    {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ} {FR nT nF nB : ℕ}
    {dg : ℕ → ℕ} {sP st sK sFR snT snF snB : ℕ}
    (Fm : Sr2lnkrtTuFrame Λ W S PB D A n H K hvf μ P t Kc ks FR nT nF nB Dm dg
      sP st sK sFR snT snF snB)
    (xv κv bv lv : ℕ → ℕ) {M Wn mk Wm w0 w1 w2 : ℕ} (hnB : nB = t * Λ.G * Kc)
    (hMW : (M : ℤ) ≤ W) (hG : 1 ≤ Λ.G) (hWn : 1 ≤ Wn) (hmM : mk ≤ M)
    (hV : mk + Wn + Kc + 3 * Λ.G + 16 * (Wm + 2 ^ Wn + 4) + Wn + 8 ≤ M)
    (hwm0 : ∀ y ∈ WM0, y ≤ w0) (hwm1 : ∀ y ∈ WM1, y ≤ w1) (hwm2 : ∀ y ∈ WM2, y ≤ w2)
    (h0 : 2 ^ w0 ≤ Wm) (h1 : 2 ^ w1 ≤ Wm) (h2 : 2 ^ w2 ≤ Wm)
    (hM0 : 2 ^ w0 + w0 + WM0.length + Λ.G + 2 ≤ M) (hM1 : 2 ^ w1 + w1 + WM1.length + Λ.G + 2 ≤ M)
    (hM2 : 2 ^ w2 + w2 + WM2.length + Λ.G + 2 ≤ M) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off (fun τ => [xv τ, κv τ, bv τ, lv τ])
      fun ν _ _ _ env =>
        Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtTuNxRlB WM0 WM1 WM2 Λ Wn) env mk
          (fun p => sr2lnkrtTuNxMkV3 ks Wn Λ.G Kc p
            (2 ^ WM0.getD (p / Wn / 3 / Kc % Λ.G) 0 - 1) (2 ^ WM1.getD (p / Wn / 3 / Kc % Λ.G) 0 - 1)
            (2 ^ WM2.getD (p / Wn / 3 / Kc % Λ.G) 0 - 1))
          (sr2lnkrtTuNxMkT3 (15 * WM0.length + 30 * w0 + 200) (15 * WM1.length + 30 * w1 + 200)
            (15 * WM2.length + 30 * w2 + 200) Wm Wn mk) := by
  refine Fm.toPfQ hnB xv κv bv lv (fun ν τ ρ f env hτ A => ?_)
  exact sr2lnkrtTuNx_rlB A.H hMW A.hlK hG hWn hmM hV hwm0 hwm1 hwm2 h0 h1 h2 hM0 hM1 hM2

/-- **Selector wrappers**: the donor-bit prefix `bv τ = [bb τ]` at level `9 + K`. -/
theorem sr2lnkrtTuFq_rsB {W : ℤ} {S PB D A n H K : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ}
    {mb dv mk : ℕ} {pf : ℕ → List ℕ} {bb : ℕ → Bool} {eT eE eP : ℕ → ℕ → Sr2lnkrexE}
    {T E Pm : ℕ → ℕ → Bool} {tT tE tP : ℕ}
    (hpf : ∀ τ, (pf τ).getD 2 0 = if bb τ then 1 else 0) (hpl : ∀ τ, 3 ≤ (pf τ).length)
    (hW1 : (1 : ℤ) ≤ W)
    (hT : Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eT env mk (fun p => if T τ p then 1 else 0) tT)
    (hE : Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eE env mk (fun p => if E τ p then 1 else 0) tE)
    (hP : Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eP env mk (fun p => if Pm τ p then 1 else 0) tP) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtTuNxAnd (sr2lnkrtTuNxQB (9 + K) eT eE) eP) env mk
        (fun p => if ((if bb τ then E τ p else T τ p) && Pm τ p) then 1 else 0)
        (40 + tT + tE + tP + 20) := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  have hb : (9 + K) < (xs ++ pf τ).length ∧ (xs ++ pf τ).getD (9 + K) 0 = if bb τ then 1 else 0 := by
    have := hpl τ
    have e := sr2lnkrexm_getD_app xs (pf τ) 2
    rw [hxs.1] at e
    refine ⟨by simp [hxs.1]; omega, ?_⟩
    rw [show 9 + K = 7 + K + 2 by omega, e]; exact hpf τ
  exact Sr2lnkrtTuNxB.sr2lnkrtTuNxSl_rsB hb.1 hb.2 hW1 (hT ν hh hk τ hτ ρ hρ f hf xs hxs)
    (hE ν hh hk τ hτ ρ hρ f hf xs hxs) (hP ν hh hk τ hτ ρ hρ f hf xs hxs)

/-- The NS selector. -/
theorem sr2lnkrtTuFq_nsB {W : ℤ} {S PB D A n H K : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ}
    {mb dv mk : ℕ} {pf : ℕ → List ℕ} {bb : ℕ → Bool} {eT eE eP eR : ℕ → ℕ → Sr2lnkrexE}
    {T E Pm Rm : ℕ → ℕ → Bool} {tT tE tP tR : ℕ}
    (hpf : ∀ τ, (pf τ).getD 2 0 = if bb τ then 1 else 0) (hpl : ∀ τ, 3 ≤ (pf τ).length)
    (hW1 : (1 : ℤ) ≤ W)
    (hT : Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eT env mk (fun p => if T τ p then 1 else 0) tT)
    (hE : Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eE env mk (fun p => if E τ p then 1 else 0) tE)
    (hP : Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eP env mk (fun p => if Pm τ p then 1 else 0) tP)
    (hR : Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eR env mk (fun p => if Rm τ p then 1 else 0) tR) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtTuNxNs eR eP (sr2lnkrtTuNxQB (9 + K) eT eE)) env mk
        (fun p => if (Rm τ p && !Pm τ p && !(if bb τ then E τ p else T τ p)) then 1 else 0)
        (tR + tP + (40 + tT + tE) + 120) := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  have hb : (9 + K) < (xs ++ pf τ).length ∧ (xs ++ pf τ).getD (9 + K) 0 = if bb τ then 1 else 0 := by
    have := hpl τ
    have e := sr2lnkrexm_getD_app xs (pf τ) 2
    rw [hxs.1] at e
    refine ⟨by simp [hxs.1]; omega, ?_⟩
    rw [show 9 + K = 7 + K + 2 by omega, e]; exact hpf τ
  exact Sr2lnkrtTuNxB.sr2lnkrtTuNxSl_nsB hb.1 hb.2 hW1 (hT ν hh hk τ hτ ρ hρ f hf xs hxs)
    (hE ν hh hk τ hτ ρ hρ f hf xs hxs) (hP ν hh hk τ hτ ρ hρ f hf xs hxs) (hR ν hh hk τ hτ ρ hρ f hf xs hxs)

/-- The ZS selector. -/
theorem sr2lnkrtTuFq_zsB {W : ℤ} {S PB D A n H K : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ}
    {mb dv mk : ℕ} {pf : ℕ → List ℕ} {bb : ℕ → Bool} {eT eE eP : ℕ → ℕ → Sr2lnkrexE}
    {T E Pm : ℕ → ℕ → Bool} {tT tE tP : ℕ}
    (hpf : ∀ τ, (pf τ).getD 2 0 = if bb τ then 1 else 0) (hpl : ∀ τ, 3 ≤ (pf τ).length)
    (hW1 : (1 : ℤ) ≤ W)
    (hT : Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eT env mk (fun p => if T τ p then 1 else 0) tT)
    (hE : Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eE env mk (fun p => if E τ p then 1 else 0) tE)
    (hP : Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eP env mk (fun p => if Pm τ p then 1 else 0) tP) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtTuNxSlZs (sr2lnkrtTuNxQB (9 + K) eT eE) eP) env mk
        (fun p => if ((if bb τ then E τ p else T τ p) && !Pm τ p) then 1 else 0)
        (40 + tT + tE + (tP + 27 + 10) + 20 + 10) := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  have hb : (9 + K) < (xs ++ pf τ).length ∧ (xs ++ pf τ).getD (9 + K) 0 = if bb τ then 1 else 0 := by
    have := hpl τ
    have e := sr2lnkrexm_getD_app xs (pf τ) 2
    rw [hxs.1] at e
    refine ⟨by simp [hxs.1]; omega, ?_⟩
    rw [show 9 + K = 7 + K + 2 by omega, e]; exact hpf τ
  exact Sr2lnkrtTuNxB.sr2lnkrtTuNxSl_zsB hb.1 hb.2 hW1 (hT ν hh hk τ hτ ρ hρ f hf xs hxs)
    (hE ν hh hk τ hτ ρ hρ f hf xs hxs) (hP ν hh hk τ hτ ρ hρ f hf xs hxs)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the fifth prefix slot (`ModSr2LayNestedKindRamTuP5`)

Prefix `sr2lnkrtTuP5`. Generic. The per-tuple prefix is `[x, κ, b, λ, dw]` (`dw` at level `11 + K`, the
staged donor-word address `DWE + REP[τ] * nW`). The fifth read is a `lett` inside the four-read prefix,
so `sr2lnkrtTuPfQ_toBq` is reused. **`sr2lnkrtTuP5_ext`** moves a mask-builder rule from the four-slot
prefix to the five-slot prefix (builders are environment-generic: `Sr2lnkrtTuNxB.sr2lnkrtTuNx_app`) and
rewrites its value; **`sr2lnkrtTuP5_toBq`** turns the five-slot body rule into `Sr2lnkrtTuBqSQ`.
-/

namespace APSPResearch.Modular.SharedRows

/-- The five-read prefix (the fifth read is a `lett` inside the four-read prefix). -/
def sr2lnkrtTuP5E (e1 e2 e3 e4 e5 body : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lnkrtTuPfE e1 e2 e3 e4 (.lett e5 body)


/-- **The five-slot body rule to the block-decode rule.** -/
theorem sr2lnkrtTuP5_toBq {W : ℤ} {S PB D A n H K m dv t t1 t2 t3 t4 t5 : ℕ} {hvf : ℕ → ℕ}
    {μ : ℕ → ℤ} {off : ℕ → ℕ} {e1 e2 e3 e4 e5 body : Sr2lnkrexE} {V : ℕ → ℕ → ℕ → ℕ}
    (xv' κv' bv' lv' dw' : ℕ → ℕ)
    (h1 : Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ _ _ xs =>
      Sr2lnkrexG W S PB D ν e1 xs (xv' τ) t1)
    (h2 : Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ _ _ xs =>
      Sr2lnkrexG W S PB D ν e2 (xs ++ [xv' τ]) (κv' τ) t2)
    (h3 : Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ _ _ xs =>
      Sr2lnkrexG W S PB D ν e3 (xs ++ [xv' τ, κv' τ]) (bv' τ) t3)
    (h4 : Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ _ _ xs =>
      Sr2lnkrexG W S PB D ν e4 (xs ++ [xv' τ, κv' τ, bv' τ]) (lv' τ) t4)
    (h5 : Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ _ _ xs =>
      Sr2lnkrexG W S PB D ν e5 (xs ++ [xv' τ, κv' τ, bv' τ, lv' τ]) (dw' τ) t5)
    (hb : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off
      (fun τ => [xv' τ, κv' τ, bv' τ, lv' τ, dw' τ])
      fun ν τ ρ f env => Sr2lnkrexG W S PB D ν body env (V τ ρ f) t) :
    Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ ρ f xs =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuP5E e1 e2 e3 e4 e5 body) xs (V τ ρ f)
        (t1 + (t2 + (t3 + (t4 + (t5 + t + 15) + 15) + 15) + 15) + 15) := by
  refine sr2lnkrtTuPfQ_toBq (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4) (body := .lett e5 body)
    (t := t5 + t + 15) xv' κv' bv' lv' h1 h2 h3 h4 ?_
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  have := hb ν hh hk τ hτ ρ hρ f hf xs hxs
  have h5' := h5 ν hh hk τ hτ ρ hρ f hf xs hxs
  exact Sr2lnkrexG.lett h5' (by simpa using this)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the sixth prefix slot (`ModSr2LayNestedKindRamTuP6`)

Prefix `sr2lnkrtTuP6`. Generic. The per-tuple prefix is `[x, κ, b, λ, dw, κ₁]`: `κ₁ = famIx a₁` at level
`12 + K` is the family index of the donor label `a₁` (the `P` mask `nktTgt λ` needs `φ_{β, famIx a₁}`;
for `b = 1` this differs from `κ = famIx a`). The fifth and sixth reads are `lett`s inside the four-read
prefix. **`sr2lnkrtTuP6_ext`** moves a mask rule to the six-slot prefix, **`sr2lnkrtTuP6_toBq`** turns the
six-slot body rule into `Sr2lnkrtTuBqSQ`.
-/

namespace APSPResearch.Modular.SharedRows

/-- The six-read prefix. -/
def sr2lnkrtTuP6E (e1 e2 e3 e4 e5 e6 body : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lnkrtTuPfE e1 e2 e3 e4 (.lett e5 (.lett e6 body))

/-- **A mask-builder rule moves to the six-slot prefix, with a rewritten value.** -/
theorem sr2lnkrtTuP6_ext {W : ℤ} {S PB D A n H K m dv N t : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ}
    {off : ℕ → ℕ} {pf : ℕ → List ℕ} (ex ex' : ℕ → ℕ) {eS : ℕ → ℕ → Sr2lnkrexE}
    {val val' : ℕ → ℕ → ℕ}
    (h : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eS env N (val τ) t)
    (hv : ∀ τ < m, ∀ p < N, val τ p = val' τ p) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (fun τ => pf τ ++ [ex τ, ex' τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eS env N (val' τ) t := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  have h1 := (h ν hh hk τ hτ ρ hρ f hf xs hxs).sr2lnkrtTuNx_app [ex τ, ex' τ]
  show Sr2lnkrtTuNxB W S PB D ν eS (xs ++ (pf τ ++ [ex τ, ex' τ])) N (val' τ) t
  rw [← List.append_assoc]
  intro ys p hp
  rw [← hv τ hτ p hp]
  exact h1 ys p hp

/-- **The six-slot body rule to the block-decode rule.** -/
theorem sr2lnkrtTuP6_toBq {W : ℤ} {S PB D A n H K m dv t t1 t2 t3 t4 t5 t6 : ℕ} {hvf : ℕ → ℕ}
    {μ : ℕ → ℤ} {off : ℕ → ℕ} {e1 e2 e3 e4 e5 e6 body : Sr2lnkrexE} {V : ℕ → ℕ → ℕ → ℕ}
    (xv' κv' bv' lv' dw' k1' : ℕ → ℕ)
    (h1 : Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ _ _ xs =>
      Sr2lnkrexG W S PB D ν e1 xs (xv' τ) t1)
    (h2 : Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ _ _ xs =>
      Sr2lnkrexG W S PB D ν e2 (xs ++ [xv' τ]) (κv' τ) t2)
    (h3 : Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ _ _ xs =>
      Sr2lnkrexG W S PB D ν e3 (xs ++ [xv' τ, κv' τ]) (bv' τ) t3)
    (h4 : Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ _ _ xs =>
      Sr2lnkrexG W S PB D ν e4 (xs ++ [xv' τ, κv' τ, bv' τ]) (lv' τ) t4)
    (h5 : Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ _ _ xs =>
      Sr2lnkrexG W S PB D ν e5 (xs ++ [xv' τ, κv' τ, bv' τ, lv' τ]) (dw' τ) t5)
    (h6 : Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ _ _ xs =>
      Sr2lnkrexG W S PB D ν e6 (xs ++ [xv' τ, κv' τ, bv' τ, lv' τ, dw' τ]) (k1' τ) t6)
    (hb : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off
      (fun τ => [xv' τ, κv' τ, bv' τ, lv' τ, dw' τ, k1' τ])
      fun ν τ ρ f env => Sr2lnkrexG W S PB D ν body env (V τ ρ f) t) :
    Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ ρ f xs =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuP6E e1 e2 e3 e4 e5 e6 body) xs (V τ ρ f)
        (t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t + 15) + 15) + 15) + 15) + 15) + 15) := by
  refine sr2lnkrtTuP5_toBq (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5)
    (body := .lett e6 body) (t := t6 + t + 15) xv' κv' bv' lv' dw' h1 h2 h3 h4 h5 ?_
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  have := hb ν hh hk τ hτ ρ hρ f hf xs hxs
  have h6' := h6 ν hh hk τ hτ ρ hρ f hf xs hxs
  exact Sr2lnkrexG.lett h6' (by simpa using this)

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
Prefix `sr2lnkrtTuAsQT`. Background: `srDivNatSteps a b = 30 * (a / b) + 35` is linear in the QUOTIENT. A stage time that bounds the
quotient by a global size (the position count `N`, a global total, `Zb`) is quadratic in that size.

## Audit table (tail stages; "per element" = per loop iteration of the stage)

| stage | elements | true quotient | bound used | verdict / fix |
|---|---|---|---|---|
| PS, NL col, IB/SB (`TlPs/TlNl/ChAPk`), EI/ED/PH'/LOFF/LVAL (`TlCp/TlCz`), EOX/sT (`TlST`), TT (`TlTT`) | n | none (Bq uses long division `sr2lnkrexmLdT`) | polylog | OK |
| ITM (`TlIt/TlItC`, `sr2lnkrtTuIpT`) | 4 nU | none (two long divisions `Ldiv`) | `2 LdT (4nU+4) + DcTm nT + …` polylog | OK |
| unsorted rows `TlSr` (`sr2lnkrtTuSrT`), sort, Et (`EtT`), Ts (`TsT`) | 8n / nE | none (long division by constant / by nJ+1) | polylog | OK |
| Gs start / scatter, Ed (`TlEd`), Cp/Cz | linear loops | none | `m (tS+…)` | OK (tS of sub-rules see below) |
| **SIG** (`TlSg`, `sr2lnkrtTuTlSgMT`) | `nT * nG` cells, each a loop over `N = nktNPos` positions | `p / DD ≤ N / DD = t G` (`DD = W 3 Kc`), `p/DD/nG ≤ N/DD` | `N` (old: `90 N + 500` per position) | QUADRATIC in `N` per cell. FIXED: new `sr2lnkrtTuTlSgMT2 Q` with `Q ≥ N / DD` (`90 Q + 500`), theorems `TlSgG_B2 / TlSgM_B2 / TlSg_hb2`; old names kept (`Q = N`). Consumers (`AsTL2`, `AsTL4`, `AsG3a`, `AsSg`) must switch to `_hb2` and `SgMT2 (N / DD)`. |
| **donor bit** `sr2lnkrtTuNxDbE` (used by the per-edge tables ERW/ENM (`TlEr`, `TlEn`), the front masks WB/NB (`InWb`, `StWb`, `Wb6`, `Nb6`, `WbI`, `NbI`), Ed) | one per bit position `p < N = nW Wn` | `p / Wn` up to `nW` (TRUE quotient large: it is the word index) | old `2 (30 N + 35)`; with `Nx_db2` `2 (30 Q + 35)`, `Q = N / Wn = nW` | still `nW` per bit => `nW^2 Wn` per edge. FIXED by a long-division builder (below): `O(polylog)` per bit. |
| rows `RwG` (`sr2lnkrtTuRwGvoT RB`), JOF (`DpI`, `JofI`, `DpIR`) | chain B (owner QB) | see QB | `30 RB + 35` x3 | not mine; true quotients: `nR / PV`, `c2`, `ρ / c2 ≤ nR / PV`; `RB ≥ nR, c2 (nR/PV+1)`, so tighten to those |
| DWE (`ChADw`, `NxD`), `ChAMk`, `AsB2` | front chain | QF / QB | | not mine |

Quotient-parameter forms added (all compiled):
* `sr2lnkrtTuNxDbT2 Wn Q Wm = 2 (30 Q + 35) + 30 Wn + LdT Wm (2^Wn) + LdT Wm 2 + 1000` (`NxB`; `NxDbT = NxDbT2` is `rfl`),
  theorem `sr2lnkrtTuNx_db2` (hyp `N / Wn ≤ Q`); `sr2lnkrtTuNx_db` kept as the `Q = N` corollary (Ed files unchanged).
* `sr2lnkrtTuTlSgMT2 Q tT tE tP = tP + (40 + tT + tE + 60) + 20 + (90 Q + 500) + 20` (`TlSg`, hyp `N / DD ≤ Q`).
* NEW (this file): long-division donor bit `sr2lnkrtTuAsQTDbE lDW Wn ℓ lp` with value `sr2lnkrtTuNxDbV` and time
  `sr2lnkrtTuAsQTDbT Wn N Wm = LdT (N+1) Wn + 30 Wn + LdT Wm (2^Wn) + LdT Wm 2 + 1500` (theorem `sr2lnkrtTuAsQT_db`,
  `Sr2lnkrtTuNxB` form; `sr2lnkrtTuAsQT_dbQ` the `Sr2lnkrtTuPfQ` form of `DbQ`). Its word hypothesis is
  `hM : 16 * (Wm + 2 ^ Wn + N + 4) + Wn + DW + nW + 2 ≤ M` (the long division needs `16 (p + Wn + 2) ≤ W`).
  Per bit the time is polylog in `N`: `LdT (N+1) Wn = 400 + srLog2Steps (N+1) + srLog2Steps Wn + (log2 (N+1) + 2)(30 log2 (N+1) + 700)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- **The donor bit with long division** (replaces `sr2lnkrtTuNxDbE`; levels: `q` at `ℓ`, word at `ℓ + 1`, bit index at `ℓ + 2`). -/
def sr2lnkrtTuAsQTDbE (lDW Wn ℓ lp : ℕ) : Sr2lnkrexE :=
  lett (sr2lnkrexmLdiv ℓ (v lp) (c Wn))
    (lett (ld (add (v lDW) (v ℓ)))
      (lett (sub (v lp) (mul (c Wn) (v ℓ))) (sr2lnkrtEdXBt (ℓ + 3) (ℓ + 1) (ℓ + 2))))

/-- Its time. -/
def sr2lnkrtTuAsQTDbT (Wn N Wm : ℕ) : ℕ :=
  sr2lnkrexmLdT (N + 1) Wn + 30 * Wn + sr2lnkrexmLdT Wm (2 ^ Wn) + sr2lnkrexmLdT Wm 2 + 1500

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The long-division donor bit builder.** -/
theorem sr2lnkrtTuAsQT_db {env : List ℕ} {lDW DW Wn N nW Wm M : ℕ} {wd : ℕ → ℕ}
    (hl : lDW < env.length) (vDW : env.getD lDW 0 = DW) (hW1 : 1 ≤ Wn) (hN : N ≤ nW * Wn)
    (hwd : ∀ j < nW, ν (DW + j) = wd j) (hwm : ∀ j < nW, wd j ≤ Wm)
    (hDW : DW + nW ≤ PB ∨ PB + D ≤ DW) (hDS : DW + nW ≤ S) (hSW : (S : ℤ) ≤ W)
    (hMW : (M : ℤ) ≤ W) (hM : 16 * (Wm + 2 ^ Wn + N + 4) + Wn + DW + nW + 2 ≤ M) :
    Sr2lnkrtTuNxB W S PB D ν (fun ℓ lp => sr2lnkrtTuAsQTDbE lDW Wn ℓ lp) env N
      (sr2lnkrtTuNxDbV Wn wd) (sr2lnkrtTuAsQTDbT Wn N Wm) := by
  intro xs p hp
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  set L := env.length + xs.length with hL
  set e := env ++ xs ++ [p] with he
  have el : e.length = L + 1 := by simp [he, hL]; omega
  have vp : L < e.length ∧ e.getD L 0 = p := by
    refine ⟨by omega, ?_⟩
    have := sr2lnkrexm_getD_app (env ++ xs) [p] 0
    simp only [List.length_append, Nat.add_zero] at this; rw [he, hL, this]; rfl
  have vD : lDW < e.length ∧ e.getD lDW 0 = DW := by
    refine ⟨by omega, ?_⟩
    rw [he, List.append_assoc, sr2lnkrexm_getD_left _ hl, vDW]
  have hq : p / Wn < nW := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  have hpi : p % Wn < Wn := Nat.mod_lt _ (by omega)
  have hqp : p / Wn ≤ p := Nat.div_le_self _ _
  have hp2 : 2 ^ Wn ≥ Wn := (Nat.lt_two_pow_self).le
  have h2W : 1 ≤ 2 ^ Wn := Nat.one_le_two_pow
  have gq := ldiv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (ℓ := L + 1) el
    (vat vp.1 vp.2 (hWn p (by omega)))
    (c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e ++ [p]) (n := Wn) (hWn Wn (by omega)))
    hW1 (by
      have : 16 * (p + Wn + 2) ≤ M := by omega
      exact_mod_cast le_trans (by exact_mod_cast this) hMW)
  unfold sr2lnkrtTuNxDbV
  generalize hq0 : p / Wn = q0 at hq hqp gq ⊢
  have hwq := hwm _ hq
  have hel : (e ++ [q0]).length = L + 2 := by simp [el]
  have gA := add (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e ++ [q0]) (k := lDW) (by omega)
      (by rw [sr2lnkrexm_getD_left _ vD.1]; exact vD.2) (hWn DW (by omega)))
    (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e ++ [q0]) (k := L + 1) (by omega)
      (by rw [show L + 1 = e.length by omega]; simpa using sr2lnkrexm_getD_app e [q0] 0) (hWn q0 (by omega)))
    (hWn _ (by omega))
  have hS1 : DW + q0 < S := by omega
  have hO1 : DW + q0 < PB ∨ PB + D ≤ DW + q0 := by
    rcases hDW with h | h
    · left; omega
    · right; omega
  have gw := ldv gA hS1 hO1 (hwd _ hq) (hWn _ (by omega))
  set e1 := e ++ [q0] ++ [wd q0] with he1
  have e1l : e1.length = L + 3 := by simp [he1, el]
  have gp1 : Sr2lnkrexG W S PB D ν (.v L) e1 p 15 :=
    vat (by omega) (by rw [he1, sr2lnkrexm_getD_left _ (by omega), sr2lnkrexm_getD_left _ (by omega)]; exact vp.2)
      (hWn p (by omega))
  have gq1 : Sr2lnkrexG W S PB D ν (.v (L + 1)) e1 q0 15 :=
    vat (by omega) (by rw [he1, sr2lnkrexm_getD_left _ (by omega)]
                       rw [show L + 1 = e.length by omega]; simpa using sr2lnkrexm_getD_app e [q0] 0) (hWn q0 (by omega))
  have gW := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e1) (n := Wn) (hWn Wn (by omega))
  have hmul : Wn * q0 ≤ p := by rw [← hq0]; exact Nat.mul_div_le p Wn
  have gm := mul gW gq1 (hWn _ (by omega))
  have gs := sub gp1 gm
  have hmod : p - Wn * q0 = p % Wn := by rw [← hq0, Nat.mod_eq_sub_mul_div]
  rw [hmod] at gs
  have i0 : p % Wn = p % Wn := rfl
  generalize hi0 : p % Wn = i0 at hpi gs ⊢
  set e2 := e1 ++ [i0] with he2
  have e2l : e2.length = L + 4 := by simp [he2, e1l]
  have h2 : 2 ^ i0 ≤ 2 ^ Wn := Nat.pow_le_pow_right (by norm_num) hpi.le
  have gb := sr2lnkrtEdX_bt (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := e2) (ℓ := L + 4) (lw := L + 2) (li := L + 3) (w := wd q0)
    (i := i0) (M := M) e2l (by omega) (by omega)
    (by
      have e3 : e2 = e ++ [q0, wd q0, i0] := by simp [he2, he1]
      rw [e3, show L + 2 = e.length + 1 by omega]
      simpa using sr2lnkrexm_getD_app e [q0, wd q0, i0] 1)
    (by rw [he2, ← e1l]; simpa using sr2lnkrexm_getD_app e1 [i0] 0) hMW (by omega)
  have all := lett gq (lett gw (lett gs gb))
  refine all.mono ?_
  unfold sr2lnkrtTuAsQTDbT sr2lnkrtEdXBtT
  have := sr2lnkrexm_ldT_mono hwq h2
  have := sr2lnkrexm_ldT_mono hwq (le_refl 2)
  have := sr2lnkrexm_ldT_mono (show p ≤ N + 1 by omega) (le_refl Wn)
  omega

end Sr2lnkrexG

open Sr2lnkrexG in
/-- **The long-division donor bit as a block-decode rule** (like `sr2lnkrtTuDbQ_db`; word hypothesis `hM` with `16 * (… + N + 4)`). -/
theorem sr2lnkrtTuAsQT_dbQ {W : ℤ} {S PB D A n H K : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ}
    {mb dv N Wn nW Wm M j : ℕ} {pf : ℕ → List ℕ} {dw : ℕ → ℕ} {wd : ℕ → ℕ → ℕ}
    (hpf : ∀ τ, (pf τ).getD j 0 = dw τ) (hpl : ∀ τ, j < (pf τ).length)
    (hW1 : 1 ≤ Wn) (hN : N ≤ nW * Wn)
    (hwd : ∀ τ < mb, ∀ i < nW, μ (dw τ + i) = wd τ i)
    (hKeep : ∀ τ < mb, Sr2lnkrtTuKeep PB D A n H K (dw τ) nW)
    (hwm : ∀ τ < mb, ∀ i < nW, wd τ i ≤ Wm)
    (hDS : ∀ τ < mb, dw τ + nW ≤ S) (hSW : (S : ℤ) ≤ W) (hMW : (M : ℤ) ≤ W)
    (hM : ∀ τ < mb, 16 * (Wm + 2 ^ Wn + N + 4) + Wn + dw τ + nW + 2 ≤ M) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν (fun ℓ lp => sr2lnkrtTuAsQTDbE (7 + K + j) Wn ℓ lp) env N
        (sr2lnkrtTuNxDbV Wn (wd τ)) (sr2lnkrtTuAsQTDbT Wn N Wm) := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  have hlv : (7 + K + j) < (xs ++ pf τ).length ∧ (xs ++ pf τ).getD (7 + K + j) 0 = dw τ := by
    have := hpl τ
    have e := sr2lnkrexm_getD_app xs (pf τ) j
    rw [hxs.1] at e
    refine ⟨by simp [hxs.1]; omega, ?_⟩
    rw [e]; exact hpf τ
  have hKp := hKeep τ hτ
  refine sr2lnkrtTuAsQT_db hlv.1 hlv.2 hW1 hN ?_ (hwm τ hτ) ?_ (hDS τ hτ) hSW hMW (hM τ hτ)
  · intro i hi
    rw [hKp.eq hk (by omega) (by omega), hwd τ hτ i hi]
  · rcases hKp.1 with h | h <;> [left; right] <;> omega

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
# Nested kind RAM, wTups: the WB stage rule at the prefixed environment (`ModSr2LayNestedKindRamTuWbP`)

Prefix `sr2lnkrtTuWbP`. Generic. **`sr2lnkrtTuWbP_rule`**: like `sr2lnkrtTuWbS_rule`, but the body runs at
`xs ++ pf τ` (`pf τ` the per-tuple parameter prefix of length `pl`): the word expression is
`sr2lnkrtTuNxWbE (7 + K + pl) (4 + K) (6 + K) …`, and the selectors are rules of
`Sr2lnkrtTuPfQ` form (discharge them with `Sr2lnkrtTuFrame.toPfQ`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- **The WB body rule at the prefixed environment.** -/
theorem sr2lnkrtTuWbP_rule {W : ℤ} {S PB D A n H K m dv Wn N Cb R M tR tZ tD pl : ℕ}
    {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ} {pf : ℕ → List ℕ} (hpl : ∀ τ, (pf τ).length = pl)
    {eRS eZS eDb : ℕ → ℕ → Sr2lnkrexE}
    {sR sZ : ℕ → ℕ → Bool} {db : ℕ → ℕ → ℕ}
    (hR : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eRS env N (fun p => if sR τ p then 1 else 0) tR)
    (hZ : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eZS env N (fun p => if sZ τ p then 1 else 0) tZ)
    (hD : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eDb env N (db τ) tD)
    (hdb : ∀ τ p, db τ p ≤ 1) (hW1 : 1 ≤ Wn) (hdvN : dv * Wn ≤ N)
    (hCb : ∀ τ < m, ((range N).filter fun q => sR τ q).card ≤ Cb)
    (hρ : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, ρ ≤ R) (hMW : (M : ℤ) ≤ W)
    (hM : 16 * (R + 2 ^ Cb + 4) + Cb + N + 2 ^ Wn + Wn + 2 ≤ M) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ ρ f env =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuNxWbE (7 + K + pl) (4 + K) (6 + K) Wn eRS eZS eDb) env
        (sr2lnkrtTuNxWbV Wn f ρ (sR τ) (sZ τ) (db τ)) (sr2lnkrtTuNxWbT Wn N tR tZ tD Cb R) := by
  intro ν hh hk τ hτ ρ hρ' f hf xs hxs
  have hl : (xs ++ pf τ).length = 7 + K + pl := by simp [hxs.1, hpl]
  have hvf' : (4 + K) < (xs ++ pf τ).length ∧ (xs ++ pf τ).getD (4 + K) 0 = f := by
    refine ⟨by omega, ?_⟩
    rw [sr2lnkrexm_getD_left _ (by rw [hxs.1]; omega)]; exact hxs.2.2.2.2.1
  have hvρ : (6 + K) < (xs ++ pf τ).length ∧ (xs ++ pf τ).getD (6 + K) 0 = ρ := by
    refine ⟨by omega, ?_⟩
    rw [sr2lnkrexm_getD_left _ (by rw [hxs.1]; omega)]; exact hxs.2.2.2.2.2.2
  exact Sr2lnkrexG.sr2lnkrtTuNx_wb hl (by omega) hvf'.2 (by omega) hvρ.2
    (hR ν hh hk τ hτ ρ hρ' f hf xs hxs) (hZ ν hh hk τ hτ ρ hρ' f hf xs hxs)
    (hD ν hh hk τ hτ ρ hρ' f hf xs hxs) (hdb τ) hW1
    (le_trans (Nat.mul_le_mul_right _ (by omega : f + 1 ≤ dv)) hdvN) (hCb τ hτ)
    (hρ τ hτ ρ hρ') hMW hM

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the WB body at the five-slot prefix (`ModSr2LayNestedKindRamTuWbI`)

Prefix `sr2lnkrtTuWbI`. Generic. The per-tuple prefix is `pf τ = [x, κ, b, λ, dw]` with `b = [bb τ]`
(levels `7 + K .. 11 + K`). **`sr2lnkrtTuWbI_rule`**: the WB body rule from the three mask rules
(target mask `T`, envelope mask `E`, parameter mask `P`, each a `Sr2lnkrtTuPfQ` rule in the `if`-form at the
five-slot prefix: move the `Fq_tB` / `Fq_eB` / `Fl_tB` rules with `sr2lnkrtTuP5_ext`) and the donor-word
data (`sr2lnkrtTuAsQT_dbQ`). Selection: `RS = (if b then E else T) && P`, `ZS = (if b then E else T) && !P`.
-/

namespace APSPResearch.Modular.SharedRows

open Light


/-- The `RS` selector value. -/
def sr2lnkrtTuWbIR (b T E P : Bool) : Bool := (if b then E else T) && P

/-- The `ZS` selector value. -/
def sr2lnkrtTuWbIZ (b T E P : Bool) : Bool := (if b then E else T) && !P




end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the WB body at the six-slot prefix (`ModSr2LayNestedKindRamTuWb6`)

Prefix `sr2lnkrtTuWb6`. Generic. The per-tuple prefix is `pf τ = [x, κ, b, λ, dw]` with `b = [bb τ]`
(levels `7 + K .. 11 + K`). **`sr2lnkrtTuWb6_rule`**: the WB body rule from the three mask rules
(target mask `T`, envelope mask `E`, parameter mask `P`, each a `Sr2lnkrtTuPfQ` rule in the `if`-form at the
five-slot prefix: move the `Fq_tB` / `Fq_eB` / `Fl_tB` rules with `sr2lnkrtTuP5_ext`) and the donor-word
data (`sr2lnkrtTuAsQT_dbQ`). Selection: `RS = (if b then E else T) && P`, `ZS = (if b then E else T) && !P`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The six-slot prefix. -/
def sr2lnkrtTuWb6Pf (xv κv lv dw k1 : ℕ → ℕ) (bb : ℕ → Bool) (τ : ℕ) : List ℕ :=
  [xv τ, κv τ, if bb τ then 1 else 0, lv τ, dw τ, k1 τ]

/-- The WB body expression at the five-slot prefix. -/
def sr2lnkrtTuWb6Body (K Wn : ℕ) (eT eE eP : ℕ → ℕ → Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lnkrtTuNxWbE (7 + K + 6) (4 + K) (6 + K) Wn
    (fun ℓ lp => sr2lnkrtTuNxAnd (sr2lnkrtTuNxQB (9 + K) eT eE) eP ℓ lp)
    (fun ℓ lp => sr2lnkrtTuNxSlZs (sr2lnkrtTuNxQB (9 + K) eT eE) eP ℓ lp)
    (fun ℓ lp => sr2lnkrtTuAsQTDbE (7 + K + 4) Wn ℓ lp)

set_option maxHeartbeats 4000000 in
/-- **The WB body rule at the five-slot prefix.** -/
theorem sr2lnkrtTuWb6_rule {W : ℤ} {S PB D A n H K m dv Wn N Cb R M tT tE tP : ℕ}
    {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ} {Wm nW : ℕ}
    {xv κv lv dw k1 : ℕ → ℕ} {bb : ℕ → Bool} {wd : ℕ → ℕ → ℕ} {eT eE eP : ℕ → ℕ → Sr2lnkrexE}
    {T E Pm : ℕ → ℕ → Bool}
    (hT : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (sr2lnkrtTuWb6Pf xv κv lv dw k1 bb)
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eT env N (fun p => if T τ p then 1 else 0) tT)
    (hE : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (sr2lnkrtTuWb6Pf xv κv lv dw k1 bb)
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eE env N (fun p => if E τ p then 1 else 0) tE)
    (hP : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (sr2lnkrtTuWb6Pf xv κv lv dw k1 bb)
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eP env N (fun p => if Pm τ p then 1 else 0) tP)
    (hW1' : (1 : ℤ) ≤ W)
    -- donor words
    (hN : N ≤ nW * Wn)
    (hwd : ∀ τ < m, ∀ i < nW, μ (dw τ + i) = wd τ i)
    (hKeep : ∀ τ < m, Sr2lnkrtTuKeep PB D A n H K (dw τ) nW)
    (hwm : ∀ τ < m, ∀ i < nW, wd τ i ≤ Wm)
    (hDS : ∀ τ < m, dw τ + nW ≤ S) (hSW : (S : ℤ) ≤ W) (hMW' : (M : ℤ) ≤ W)
    (hMd : ∀ τ < m, 16 * (Wm + 2 ^ Wn + N + 4) + Wn + dw τ + nW + 2 ≤ M)
    -- numeric
    (hW1 : 1 ≤ Wn) (hdvN : dv * Wn ≤ N)
    (hCb : ∀ τ < m, ((Finset.range N).filter fun q =>
      sr2lnkrtTuWbIR (bb τ) (T τ q) (E τ q) (Pm τ q) = true).card ≤ Cb)
    (hρ : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, ρ ≤ R) (hMW : (M : ℤ) ≤ W)
    (hM : 16 * (R + 2 ^ Cb + 4) + Cb + N + 2 ^ Wn + Wn + 2 ≤ M) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (sr2lnkrtTuWb6Pf xv κv lv dw k1 bb)
      fun ν τ ρ f env =>
      Sr2lnkrexG W S PB D ν
        (sr2lnkrtTuWb6Body K Wn eT eE eP) env
        (sr2lnkrtTuNxWbV Wn f ρ (fun p => sr2lnkrtTuWbIR (bb τ) (T τ p) (E τ p) (Pm τ p))
          (fun p => sr2lnkrtTuWbIZ (bb τ) (T τ p) (E τ p) (Pm τ p))
          (sr2lnkrtTuNxDbV Wn (wd τ)))
        (sr2lnkrtTuNxWbT Wn N (40 + tT + tE + tP + 20) (40 + tT + tE + (tP + 27 + 10) + 20 + 10)
          (sr2lnkrtTuAsQTDbT Wn N Wm) Cb R) := by
  have hpf : ∀ τ, (sr2lnkrtTuWb6Pf xv κv lv dw k1 bb τ).getD 2 0 = if bb τ then 1 else 0 :=
    fun τ => by simp [sr2lnkrtTuWb6Pf]
  have hpl : ∀ τ, 3 ≤ (sr2lnkrtTuWb6Pf xv κv lv dw k1 bb τ).length :=
    fun τ => by simp [sr2lnkrtTuWb6Pf]
  have hR := sr2lnkrtTuFq_rsB (bb := bb) hpf hpl hW1' hT hE hP
  have hZ := sr2lnkrtTuFq_zsB (bb := bb) hpf hpl hW1' hT hE hP
  have hD := sr2lnkrtTuAsQT_dbQ (j := 4) (hvf := hvf) (μ := μ) (pf := sr2lnkrtTuWb6Pf xv κv lv dw k1 bb) (dw := dw)
    (N := N) (Wn := Wn) (nW := nW) (Wm := Wm) (M := M) (mb := m) (dv := dv) (off := off) (wd := wd)
    (fun τ => by simp [sr2lnkrtTuWb6Pf]) (fun τ => by simp [sr2lnkrtTuWb6Pf]) hW1 hN hwd hKeep hwm
    hDS hSW hMW' hMd
  exact (sr2lnkrtTuWbP_rule (pl := 6) (fun τ => by simp [sr2lnkrtTuWb6Pf]) hR hZ hD
    (fun τ p => by
      show sr2lnkrtTuNxDbV Wn (wd τ) p ≤ 1
      unfold sr2lnkrtTuNxDbV
      exact Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num)))
    hW1 hdvN hCb hρ hMW hM : _)


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the NB body at the five-slot prefix (`ModSr2LayNestedKindRamTuNbI`)

Prefix `sr2lnkrtTuNbI`. Generic. NB is WB with `RS := NS` (names of the real positions outside `P` and `Q`)
and `ρ := nm` the name index (the block row): `sr2lnkrtTuNbI_rule` is `sr2lnkrtTuWbI_rule` with the
selector `sr2lnkrtTuFq_nsB` (extra mask rule `hRl`, the real-position mask `Fq_rlB`). The prefix is
`sr2lnkrtTuWbIPf`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The `NS` selector value. -/
def sr2lnkrtTuNbIR (b T E P Rl : Bool) : Bool := Rl && !P && !(if b then E else T)

/-- The `ZS` selector value. -/
def sr2lnkrtTuNbIZ (b T E P : Bool) : Bool := (if b then E else T) && !P





end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the NB body at the five-slot prefix (`ModSr2LayNestedKindRamTuNb6`)

Prefix `sr2lnkrtTuNb6`. Generic. NB is WB with `RS := NS` (names of the real positions outside `P` and `Q`)
and `ρ := nm` the name index (the block row): `sr2lnkrtTuNb6_rule` is `sr2lnkrtTuWbI_rule` with the
selector `sr2lnkrtTuFq_nsB` (extra mask rule `hRl`, the real-position mask `Fq_rlB`). The prefix is
`sr2lnkrtTuWbIPf`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The NB body expression at the six-slot prefix. -/
def sr2lnkrtTuNb6Body (K Wn : ℕ) (eT eE eP eR : ℕ → ℕ → Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lnkrtTuNxWbE (7 + K + 6) (4 + K) (6 + K) Wn
    (fun ℓ lp => sr2lnkrtTuNxNs eR eP (sr2lnkrtTuNxQB (9 + K) eT eE) ℓ lp)
    (fun ℓ lp => sr2lnkrtTuNxSlZs (sr2lnkrtTuNxQB (9 + K) eT eE) eP ℓ lp)
    (fun ℓ lp => sr2lnkrtTuAsQTDbE (7 + K + 4) Wn ℓ lp)

set_option maxHeartbeats 4000000 in
/-- **The WB body rule at the five-slot prefix.** -/
theorem sr2lnkrtTuNb6_rule {W : ℤ} {S PB D A n H K m dv Wn N Cb R M tT tE tP tR : ℕ}
    {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ} {Wm nW : ℕ}
    {xv κv lv dw k1 : ℕ → ℕ} {bb : ℕ → Bool} {wd : ℕ → ℕ → ℕ} {eT eE eP eR : ℕ → ℕ → Sr2lnkrexE}
    {T E Pm Rm : ℕ → ℕ → Bool}
    (hT : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (sr2lnkrtTuWb6Pf xv κv lv dw k1 bb)
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eT env N (fun p => if T τ p then 1 else 0) tT)
    (hE : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (sr2lnkrtTuWb6Pf xv κv lv dw k1 bb)
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eE env N (fun p => if E τ p then 1 else 0) tE)
    (hP : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (sr2lnkrtTuWb6Pf xv κv lv dw k1 bb)
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eP env N (fun p => if Pm τ p then 1 else 0) tP)
    (hRl : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (sr2lnkrtTuWb6Pf xv κv lv dw k1 bb)
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eR env N (fun p => if Rm τ p then 1 else 0) tR)
    (hW1' : (1 : ℤ) ≤ W)
    -- donor words
    (hN : N ≤ nW * Wn)
    (hwd : ∀ τ < m, ∀ i < nW, μ (dw τ + i) = wd τ i)
    (hKeep : ∀ τ < m, Sr2lnkrtTuKeep PB D A n H K (dw τ) nW)
    (hwm : ∀ τ < m, ∀ i < nW, wd τ i ≤ Wm)
    (hDS : ∀ τ < m, dw τ + nW ≤ S) (hSW : (S : ℤ) ≤ W) (hMW' : (M : ℤ) ≤ W)
    (hMd : ∀ τ < m, 16 * (Wm + 2 ^ Wn + N + 4) + Wn + dw τ + nW + 2 ≤ M)
    -- numeric
    (hW1 : 1 ≤ Wn) (hdvN : dv * Wn ≤ N)
    (hCb : ∀ τ < m, ((Finset.range N).filter fun q =>
      sr2lnkrtTuNbIR (bb τ) (T τ q) (E τ q) (Pm τ q) (Rm τ q) = true).card ≤ Cb)
    (hρ : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, ρ ≤ R) (hMW : (M : ℤ) ≤ W)
    (hM : 16 * (R + 2 ^ Cb + 4) + Cb + N + 2 ^ Wn + Wn + 2 ≤ M) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (sr2lnkrtTuWb6Pf xv κv lv dw k1 bb)
      fun ν τ ρ f env =>
      Sr2lnkrexG W S PB D ν
        (sr2lnkrtTuNb6Body K Wn eT eE eP eR) env
        (sr2lnkrtTuNxWbV Wn f ρ (fun p => sr2lnkrtTuNbIR (bb τ) (T τ p) (E τ p) (Pm τ p) (Rm τ p))
          (fun p => sr2lnkrtTuNbIZ (bb τ) (T τ p) (E τ p) (Pm τ p))
          (sr2lnkrtTuNxDbV Wn (wd τ)))
        (sr2lnkrtTuNxWbT Wn N (tR + tP + (40 + tT + tE) + 120) (40 + tT + tE + (tP + 27 + 10) + 20 + 10)
          (sr2lnkrtTuAsQTDbT Wn N Wm) Cb R) := by
  have hpf : ∀ τ, (sr2lnkrtTuWb6Pf xv κv lv dw k1 bb τ).getD 2 0 = if bb τ then 1 else 0 :=
    fun τ => by simp [sr2lnkrtTuWb6Pf]
  have hpl : ∀ τ, 3 ≤ (sr2lnkrtTuWb6Pf xv κv lv dw k1 bb τ).length :=
    fun τ => by simp [sr2lnkrtTuWb6Pf]
  have hR := sr2lnkrtTuFq_nsB (bb := bb) hpf hpl hW1' hT hE hP hRl
  have hZ := sr2lnkrtTuFq_zsB (bb := bb) hpf hpl hW1' hT hE hP
  have hD := sr2lnkrtTuAsQT_dbQ (j := 4) (hvf := hvf) (μ := μ) (pf := sr2lnkrtTuWb6Pf xv κv lv dw k1 bb) (dw := dw)
    (N := N) (Wn := Wn) (nW := nW) (Wm := Wm) (M := M) (mb := m) (dv := dv) (off := off) (wd := wd)
    (fun τ => by simp [sr2lnkrtTuWb6Pf]) (fun τ => by simp [sr2lnkrtTuWb6Pf]) hW1 hN hwd hKeep hwm
    hDS hSW hMW' hMd
  exact (sr2lnkrtTuWbP_rule (pl := 6) (fun τ => by simp [sr2lnkrtTuWb6Pf]) hR hZ hD
    (fun τ p => by
      show sr2lnkrtTuNxDbV Wn (wd τ) p ≤ 1
      unfold sr2lnkrtTuNxDbV
      exact Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num)))
    hW1 hdvN hCb hρ hMW hM : _)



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
# Nested kind RAM, wTups: the memory layout and the context (`ModSr2LayNestedKindRamTuLay`)

Prefix `sr2lnkrtTuLay`. Generic. **DESIGN of the whole tuple writer's concrete instantiation.**

## 1. Where things live
The radix data of the builders
(`Sr2lnkrexrH`) wants the param copy at `P := PB + D` (`Sr2lnkrexrH.kB`). Everything the tuple writer builds
lies in `[TUP + 1 + 16 nT, EDGE)` (below `PB`, so every table has `A + n ≤ PB`): the front-end tables below, then
(still to be laid out, after `sr2lnkrtTuLayEnd`) TT, SIG, ITM, EOX, entries, sorted rows, sT, back-end scratch
(RECE ...). Region addresses are a BUMP ALLOCATION from `B0 = TUP + 1 + 16 nT`: each region start is the
previous start plus the previous length, the lengths being polynomial in the size record
`Sr2lnkrtTuSz` (`nT, nE, nW = 3 nB, totW = Σ cR, totN = Σ 2^|NS τ|, totJ = Σ cJ, nInv`). No address depends on
`lim.space` or on a choice; all are `B0 + (sum of the preceding lengths)`.

## 2. The regions (in order, `sr2lnkrtTuLayHv` has the same names), length in cells
| region | length | content / writer stage |
| `H`   | `K = 31` | stage header (written by every stage's `sr2lake3sStBody`) |
| `OW`  | `nT+1` | prefix `off τ = Σ_{τ'<τ} cR τ'` (WB / row / rcl / vOf block offsets), prefix-sum stage `Xp` |
| `ON`  | `nT+1` | prefix `noff τ = Σ 2^|NS τ'|` (NB blocks; DP decode `NO`) |
| `OJ`  | `nT+1` | prefix `PJ τ = Σ cJ τ'` (JOF offsets) |
| `REP` | `nT`   | `REP[τ]` = a representative edge `q < nE` of tuple τ (scatter stage `TuQr`; zeroed first) |
| `Cx Ck Cb Cl Cd Ck1` | `nT` each | six per-tuple COLUMNS `x κ b λ dw κ₁` (`PtM_meets` + `PtS_x/_k/_b/_l`, `PtD_meets`, `PtS_k1`) |
| `DWE` | `nE*nW` | the staged donor words of every edge (`DWE + q * nW + 3β + k`; fill `sr2lnkrtTuNxDwE`) |
| `WB`  | `nW*totW` | WB table (`Wb6_meets`, cell `(off τ + ρ) * nW + f`) |
| `NB`  | `nW*totN` | NB table (`Nb6_meets`, offsets `noff`, `m = nT`, `dv = nW`) |
| `RCL` | `nI*totW` | rcl table, cell `(off τ + ρ)·nI + g` (`PfM_meets` with `dv = nI`; `rt = if b then MKT[κ·nI+g] else κ`) |
| `VOF` | `nI*totW` | vOf table, same cells (row at the label tag `x_g = if b then MKX[..] else x`) |
| `INV` | `nInv` | jOf inverse table (`TuJi`: `INV[s * nPv + a]`, zeroed first) |
| `JOF` | `totJ` | JOF table (`PfM_meets` with `JofI_rule` + `DpIR_rule`, offsets `PJ`, `dv = 1`) |
`sr2lnkrtTuLayEnd` is the end of `JOF`. The row / vOf / rcl stages read `WB`; the JOF stage reads `NB`, `INV`, `ON`.

## 3. The common header (31 slots, the SAME for every stage)
`hvf s = sr2lnkrtTuHvf h off m dv s`. Slots `0 1 2` are `OFF m dv` of the stage (the base of its block prefix
table, the number of tuples, the block width; the column / fill stages put `0 0 0`, and so does any stage
that does not use block decode). Slots `3 ..`: `sP`=3 (`P = PB + D`, the param copy) `st`=4 (`t`) `sK`=5 (`Kc`)
`sFR`=6 `snT`=7 `snF`=8 `snB`=9 (frame, in the order of `Sr2lnkrtTuFrame`), `sWB`=10 `sO`=11 (the base of `OW`)
`snW`=12 `sPV`=13 (row rule), `sNB`=14 `sNO`=15 (base of `ON`) `sPA`=16 `sSL`=17 `sAO`=18 (DP rule), `sInv`=19
`snPv`=20 (JOF rule), `sREP`=21 `sEDGE`=22 `sPOOL`=23 `sDWE`=24 (column reads), `sCx`..`sCk1` = 25..30 (the
bases of the six columns for `sr2lnkrtTuPf_rdQ`). Since every stage rewrites the whole header at `H`, a later
stage sees the same frame slots; only slots `0 1 2` change.

## 4. The stage chain (each stage = one `Meets lim P p d (sr2lake3sStArgs A n H PB hv) μ T post`)
Stage memory `μ_k` = output of stage k-1; every stage keeps every cell outside `[H, H+K) ∪ [A, A+n)` below `PB`
(`sr2lnkrtTuKPost`). Order, with the generic stage lemma and the instance data it still needs:
1.
2. `REP`: zero fill (`TuXz`) then scatter (`TuQr_meets`).
3. Columns `Cx Ck Cb Cl Cd Ck1`: `sr2lnkrtTuPtM_meets` (resp. `PtD_meets`) with `hcol := PtS_x/_k/_b/_l/_k1`.
4. `DWE`: per-edge fill with `sr2lnkrtTuNxDwE` (rule `sr2lnkrtTuNx_dw`, bridge `_dw_eq`).
5. `WB`: `Wb6_meets` (reads `r1..r6 = Pf_rdQ` of the six columns at header slots 25..30; `hb = StWb_hb` with
   masks `Fq_tB / Fq_eB / Fl6_tB` through `StBv_t / _e`); post `BqS_post` + `Br_wbV`.
6. `NB`: `Nb6_meets` (same reads, `hb = StNb_hb`, extra `Fq_rlB` mask).
7. `RCL`, `VOF`: `PfM_meets` (prefix reads: `x, κ, b, λ` columns `Cx Ck Cb Cl`), `hb` from `RcP_rcl` / `RcP_vof`
   with the row rule `RwR_rule` (needs `Sr2lnkrtTuFrameB` at the `WB` table).
8.
9. Later regions (after `Layend`): TT, SIG, ITM / IB, EOX, entry table, sorted rows, `sT`, then `Be_meets`
   (back end; `Sr2lnkrtTuBeIn` is assembled from the posts above).

## 5. The context
**`Sr2lnkrtTuCtx`** (Prop) = facts that do not change from stage to stage: the layout inequalities
(`B0 ≤ H`, `Layend ≤ EDGE`, `EDGE < PB`, `PB + D ≤ P`), the numbers `lim.space ≥ P + kOff + G`, `lim.space ≤ lim.word`,
the start-memory frame (`Sr2lnkrtTuFmR`, `Sr2lnkrtTuNxFr`) at the external cells (digits `FR`, ks cells at
`P + kOff`, the param copy), and the sizes `nB = t * G * Kc`, `nW = 3 nB`. **`Sr2lnkrtTuCtx.frame`** delivers
`Sr2lnkrtTuFrame` for ANY stage `(A, n)` inside the layout and any stage memory that agrees with the start memory
on the external cells (`x < B0 ∨ Layend ≤ x`). Per stage one states the pre-memory as the posts of the earlier
stages (`sr2lnkrtTuKPost`, which also keeps the external cells), so no stage hypothesis mentions another stage.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Number of header slots. -/
def sr2lnkrtTuLayK : ℕ := 99

/-- Number of named/reserved extra header slots (`ex i` = header slot `35 + i`). -/
abbrev sr2lnkrtTuLayExN : ℕ := 64

/-- Number of fixed (non-extra) header slots. -/
abbrev sr2lnkrtTuLayK0 : ℕ := 35

/-- The header values (`hv` slots `3 ..`; slots `0 1 2` are stage-specific). -/
structure Sr2lnkrtTuHv where
  P : ℕ
  t : ℕ
  Kc : ℕ
  FR : ℕ
  nT : ℕ
  nF : ℕ
  nB : ℕ
  WB : ℕ
  O : ℕ
  nW : ℕ
  PV : ℕ
  NB : ℕ
  NO : ℕ
  PA : ℕ
  SL : ℕ
  AO : ℕ
  INV : ℕ
  nPv : ℕ
  REP : ℕ
  EDGE : ℕ
  POOL : ℕ
  DWE : ℕ
  Cx : ℕ
  Ck : ℕ
  Cb : ℕ
  Cl : ℕ
  Cd : ℕ
  Ck1 : ℕ
  MKT : ℕ
  MKX : ℕ
  nI : ℕ
  nR : ℕ
  /-- The TAG count `Z.nTag t` (header slot 7, the radix of the digit frame). `nT` is the TUPLE count. -/
  nTg : ℕ
  /-- RUNTIME CONSTANT SLOTS (TDL, 2026-12-23): `ex i` is header slot `35 + i` (`i < 64`; names/meanings in `ModSr2LayNestedKindRamTuAsTD4`). -/
  ex : ℕ → ℕ := fun _ => 0

/-- Slot indices (in the order of `sr2lnkrtTuHvf`). -/
abbrev sr2lnkrtTuSlP : ℕ := 3
abbrev sr2lnkrtTuSlt : ℕ := 4
abbrev sr2lnkrtTuSlK : ℕ := 5
abbrev sr2lnkrtTuSlFR : ℕ := 6
abbrev sr2lnkrtTuSlnT : ℕ := 7
abbrev sr2lnkrtTuSlnF : ℕ := 8
abbrev sr2lnkrtTuSlnB : ℕ := 9
abbrev sr2lnkrtTuSlWB : ℕ := 10
abbrev sr2lnkrtTuSlO : ℕ := 11
abbrev sr2lnkrtTuSlnW : ℕ := 12
abbrev sr2lnkrtTuSlPV : ℕ := 13
abbrev sr2lnkrtTuSlNB : ℕ := 14
abbrev sr2lnkrtTuSlNO : ℕ := 15
abbrev sr2lnkrtTuSlPA : ℕ := 16
abbrev sr2lnkrtTuSlSL : ℕ := 17
abbrev sr2lnkrtTuSlAO : ℕ := 18
abbrev sr2lnkrtTuSlInv : ℕ := 19
abbrev sr2lnkrtTuSlnPv : ℕ := 20
abbrev sr2lnkrtTuSlREP : ℕ := 21
abbrev sr2lnkrtTuSlEDGE : ℕ := 22
abbrev sr2lnkrtTuSlPOOL : ℕ := 23
abbrev sr2lnkrtTuSlDWE : ℕ := 24
abbrev sr2lnkrtTuSlCx : ℕ := 25
abbrev sr2lnkrtTuSlCk : ℕ := 26
abbrev sr2lnkrtTuSlCb : ℕ := 27
abbrev sr2lnkrtTuSlCl : ℕ := 28
abbrev sr2lnkrtTuSlCd : ℕ := 29
abbrev sr2lnkrtTuSlCk1 : ℕ := 30
abbrev sr2lnkrtTuSlMKT : ℕ := 31
abbrev sr2lnkrtTuSlMKX : ℕ := 32
abbrev sr2lnkrtTuSlnI : ℕ := 33
abbrev sr2lnkrtTuSlnR : ℕ := 34

/-- **The header** of a stage: `off m dv` then the common values. -/
def sr2lnkrtTuHvf (h : Sr2lnkrtTuHv) (off m dv : ℕ) : ℕ → ℕ
  | 0 => off | 1 => m | 2 => dv | 3 => h.P | 4 => h.t | 5 => h.Kc | 6 => h.FR | 7 => h.nTg
  | 8 => h.nF | 9 => h.nB | 10 => h.WB | 11 => h.O | 12 => h.nW | 13 => h.PV | 14 => h.NB
  | 15 => h.NO | 16 => h.PA | 17 => h.SL | 18 => h.AO | 19 => h.INV | 20 => h.nPv
  | 21 => h.REP | 22 => h.EDGE | 23 => h.POOL | 24 => h.DWE | 25 => h.Cx | 26 => h.Ck
  | 27 => h.Cb | 28 => h.Cl | 29 => h.Cd | 30 => h.Ck1 | 31 => h.MKT | 32 => h.MKX | 33 => h.nI | 34 => h.nR
  | s + 35 => if s < 64 then h.ex s else 0

/-- The header as a list (the stage argument). -/
def sr2lnkrtTuHvL (h : Sr2lnkrtTuHv) (off m dv : ℕ) : List ℕ :=
  (List.range sr2lnkrtTuLayK).map (sr2lnkrtTuHvf h off m dv)

theorem sr2lnkrtTuHvL_len (h : Sr2lnkrtTuHv) (off m dv : ℕ) :
    (sr2lnkrtTuHvL h off m dv).length = sr2lnkrtTuLayK := by simp [sr2lnkrtTuHvL]

theorem sr2lnkrtTuHvL_getD (h : Sr2lnkrtTuHv) (off m dv s : ℕ) (hs : s < sr2lnkrtTuLayK) :
    (sr2lnkrtTuHvL h off m dv).getD s 0 = sr2lnkrtTuHvf h off m dv s := by
  simp [sr2lnkrtTuHvL, List.getD_eq_getElem?_getD, hs]

/-- The sizes of the instance (all polynomial in the instance sizes). -/
structure Sr2lnkrtTuSz where
  nT : ℕ
  nE : ℕ
  nW : ℕ
  totW : ℕ
  totN : ℕ
  totJ : ℕ
  nInv : ℕ
  nI : ℕ
  nMK : ℕ
  /-- The tag count `Z.nTag t`. -/
  nTg : ℕ

/-- The region starts, a bump allocation from `B0`. Each is the previous plus the previous length. -/
def sr2lnkrtTuLayH (B0 : ℕ) : ℕ := B0
def sr2lnkrtTuLayOW (B0 : ℕ) : ℕ := sr2lnkrtTuLayH B0 + sr2lnkrtTuLayK
def sr2lnkrtTuLayON (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuLayOW B0 + (z.nT + 1)
def sr2lnkrtTuLayOJ (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuLayON B0 z + (z.nT + 1)
def sr2lnkrtTuLayREP (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuLayOJ B0 z + (z.nT + 1)
def sr2lnkrtTuLayCx (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuLayREP B0 z + z.nT
def sr2lnkrtTuLayCk (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuLayCx B0 z + z.nT
def sr2lnkrtTuLayCb (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuLayCk B0 z + z.nT
def sr2lnkrtTuLayCl (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuLayCb B0 z + z.nT
def sr2lnkrtTuLayCd (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuLayCl B0 z + z.nT
def sr2lnkrtTuLayCk1 (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuLayCd B0 z + z.nT
def sr2lnkrtTuLayDWE (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuLayCk1 B0 z + z.nT
/-- LY1: the five front-chain scratch tables ID, CR, CN, CJ, ONES (`5 nT + 2` cells, see `ChAID`) sit at `DWE + nE*nW`, i.e. BEFORE `WB`, at addresses independent of the totals. -/
def sr2lnkrtTuLayWB (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuLayDWE B0 z + z.nE * z.nW + (5 * z.nT + 2)
def sr2lnkrtTuLayNB (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuLayWB B0 z + z.nW * z.totW
def sr2lnkrtTuLayMKT (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuLayNB B0 z + z.nW * z.totN
def sr2lnkrtTuLayMKX (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuLayMKT B0 z + z.nMK
def sr2lnkrtTuLayRCL (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuLayMKX B0 z + z.nMK
def sr2lnkrtTuLayVOF (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuLayRCL B0 z + z.nI * z.totW
def sr2lnkrtTuLayINV (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuLayVOF B0 z + z.nI * z.totW
def sr2lnkrtTuLayJOF (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuLayINV B0 z + z.nInv
def sr2lnkrtTuLayEnd (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuLayJOF B0 z + z.totJ

/-- The header values at the layout: the layout addresses, plus the external values
`(P, t, Kc, FR, nF, nB, PV, PA, SL, AO, nPv, EDGE, POOL)` of the instance. -/
def sr2lnkrtTuLayHv (B0 : ℕ) (z : Sr2lnkrtTuSz) (P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ) :
    Sr2lnkrtTuHv where
  P := P
  t := t
  Kc := Kc
  FR := FR
  nT := z.nT
  nF := nF
  nB := nB
  WB := sr2lnkrtTuLayWB B0 z
  O := sr2lnkrtTuLayOW B0
  nW := z.nW
  PV := PV
  NB := sr2lnkrtTuLayNB B0 z
  NO := sr2lnkrtTuLayON B0 z
  PA := PA
  SL := SL
  AO := AO
  INV := sr2lnkrtTuLayINV B0 z
  nPv := nPv
  REP := sr2lnkrtTuLayREP B0 z
  EDGE := EDGE
  POOL := POOL
  DWE := sr2lnkrtTuLayDWE B0 z
  Cx := sr2lnkrtTuLayCx B0 z
  Ck := sr2lnkrtTuLayCk B0 z
  Cb := sr2lnkrtTuLayCb B0 z
  Cl := sr2lnkrtTuLayCl B0 z
  Cd := sr2lnkrtTuLayCd B0 z
  Ck1 := sr2lnkrtTuLayCk1 B0 z
  MKT := sr2lnkrtTuLayMKT B0 z
  MKX := sr2lnkrtTuLayMKX B0 z
  nI := z.nI
  nR := numR
  nTg := z.nTg

/-- The layout is monotone: every region start is at least `B0 + K`, and `Layend` is the end. -/
theorem sr2lnkrtTuLay_mono (B0 : ℕ) (z : Sr2lnkrtTuSz) :
    B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuLayOW B0 ∧ sr2lnkrtTuLayOW B0 + (z.nT + 1) ≤ sr2lnkrtTuLayON B0 z ∧
    sr2lnkrtTuLayON B0 z + (z.nT + 1) ≤ sr2lnkrtTuLayOJ B0 z ∧
    sr2lnkrtTuLayOJ B0 z + (z.nT + 1) ≤ sr2lnkrtTuLayREP B0 z ∧
    sr2lnkrtTuLayREP B0 z + z.nT ≤ sr2lnkrtTuLayCx B0 z ∧
    sr2lnkrtTuLayCk1 B0 z + z.nT ≤ sr2lnkrtTuLayDWE B0 z ∧
    sr2lnkrtTuLayDWE B0 z + z.nE * z.nW ≤ sr2lnkrtTuLayWB B0 z ∧
    sr2lnkrtTuLayWB B0 z + z.nW * z.totW ≤ sr2lnkrtTuLayNB B0 z ∧
    sr2lnkrtTuLayNB B0 z + z.nW * z.totN ≤ sr2lnkrtTuLayMKT B0 z ∧
    sr2lnkrtTuLayMKT B0 z + z.nMK ≤ sr2lnkrtTuLayMKX B0 z ∧
    sr2lnkrtTuLayMKX B0 z + z.nMK ≤ sr2lnkrtTuLayRCL B0 z ∧
    sr2lnkrtTuLayRCL B0 z + z.nI * z.totW ≤ sr2lnkrtTuLayVOF B0 z ∧
    sr2lnkrtTuLayVOF B0 z + z.nI * z.totW ≤ sr2lnkrtTuLayINV B0 z ∧
    sr2lnkrtTuLayINV B0 z + z.nInv ≤ sr2lnkrtTuLayJOF B0 z ∧
    sr2lnkrtTuLayJOF B0 z + z.totJ ≤ sr2lnkrtTuLayEnd B0 z := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [sr2lnkrtTuLayOW, sr2lnkrtTuLayH, sr2lnkrtTuLayON, sr2lnkrtTuLayOJ, sr2lnkrtTuLayREP,
      sr2lnkrtTuLayCx, sr2lnkrtTuLayCk, sr2lnkrtTuLayCb, sr2lnkrtTuLayCl, sr2lnkrtTuLayCd,
      sr2lnkrtTuLayCk1, sr2lnkrtTuLayDWE, sr2lnkrtTuLayWB, sr2lnkrtTuLayNB, sr2lnkrtTuLayMKT, sr2lnkrtTuLayMKX,
      sr2lnkrtTuLayRCL, sr2lnkrtTuLayVOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayJOF, sr2lnkrtTuLayEnd]



/-- Cells outside the layout `[B0, E)` that are visible to the expression machine agree with `μ0`. -/
def Sr2lnkrtTuExt (PB D B0 E : ℕ) (μ0 μ : ℕ → ℤ) : Prop :=
  ∀ x, sr2lnkrtTuXzO PB D x → (x < B0 ∨ E ≤ x) → μ x = μ0 x

/-- **The context**: facts that do not change from stage to stage (start memory `μ0`, layout `[B0, E)`). -/
structure Sr2lnkrtTuCtx (Λ : Sr2lnkrexrL) (W : ℤ) (S PB D B0 E : ℕ) (μ0 : ℕ → ℤ)
    (h : Sr2lnkrtTuHv) (ks : ℕ → ℕ) (dg : ℕ → ℕ) (Dm : ℕ) : Prop where
  R : Sr2lnkrtTuFmR Λ W S PB D μ0 h.P h.Kc ks
  F : Sr2lnkrtTuNxFr S PB D μ0 h.FR h.nTg h.nF h.nB dg Dm
  hnB : h.nB = h.t * Λ.G * h.Kc
  extR : E ≤ h.P + Λ.kOff ∨ h.P + Λ.kOff + Λ.G ≤ B0
  extF : E ≤ h.FR ∨ h.FR + h.nB * (h.nTg + h.nF) ≤ B0
  lP : Λ.lP = 3 + sr2lnkrtTuSlP
  lt : Λ.lt = 3 + sr2lnkrtTuSlt
  lK : Λ.lK = 3 + sr2lnkrtTuSlK
  BE : B0 ≤ E
  EPB : E ≤ PB

/-- **The frame at any stage memory that agrees with the start memory outside the layout.** -/
theorem Sr2lnkrtTuCtx.frame {Λ : Sr2lnkrexrL} {W : ℤ} {S PB D B0 E : ℕ} {μ0 μ : ℕ → ℤ}
    {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ W S PB D B0 E μ0 h ks dg Dm) (hx : Sr2lnkrtTuExt PB D B0 E μ0 μ)
    {A n H : ℕ} (hA : B0 ≤ A ∧ A + n ≤ E) (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (off m dv : ℕ) :
    Sr2lnkrtTuFrame Λ W S PB D A n H sr2lnkrtTuLayK (sr2lnkrtTuHvf h off m dv) μ h.P h.t h.Kc ks
      h.FR h.nTg h.nF h.nB Dm dg sr2lnkrtTuSlP sr2lnkrtTuSlt sr2lnkrtTuSlK sr2lnkrtTuSlFR
      sr2lnkrtTuSlnT sr2lnkrtTuSlnF sr2lnkrtTuSlnB := by
  have hPB := C.EPB
  have hkP : ∀ g < Λ.G, μ (h.P + (Λ.kOff + g)) = μ0 (h.P + (Λ.kOff + g)) := by
    intro g hg
    refine hx _ (Or.inr ?_) ?_
    · have := C.R.kB; omega
    · have := C.extR; omega
  refine ⟨⟨fun g hg => by rw [hkP g hg]; exact C.R.hks g hg, C.R.kS, C.R.kB, C.R.Kc0, C.R.ksle,
    C.R.SW⟩, ⟨C.F.hFR, C.F.hFS, fun i hi => ?_, C.F.dgD⟩, ?_, ?_, C.lP, C.lt, C.lK,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩
  · rw [hx _ (by rcases C.F.hFR with h1 | h1 <;> [exact Or.inl (by omega); exact Or.inr (by omega)]) ?_]
    · exact C.F.hdg i hi
    · have := C.extF
      have h2 : (i + 1) ≤ h.nB * (h.nTg + h.nF) := hi
      omega
  · have := C.extR
    have := C.R.kB
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · have := C.extF
    have := C.F.hFS
    have := C.F.hFR
    refine ⟨?_, ?_, ?_⟩ <;> omega

theorem sr2lnkrtTuHvL_fun (h : Sr2lnkrtTuHv) (off m dv : ℕ) :
    (fun s => (sr2lnkrtTuHvL h off m dv).getD s 0) = sr2lnkrtTuHvf h off m dv := by
  funext s
  by_cases hs : s < sr2lnkrtTuLayK
  · exact sr2lnkrtTuHvL_getD h off m dv s hs
  · have h1 : (sr2lnkrtTuHvL h off m dv)[s]? = none := by
      rw [List.getElem?_eq_none]; rw [sr2lnkrtTuHvL_len]; omega
    have h2 : sr2lnkrtTuHvf h off m dv s = 0 := by
      unfold sr2lnkrtTuLayK at hs
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 35 := ⟨s - 35, by omega⟩
      simp only [sr2lnkrtTuHvf]
      rw [if_neg (by omega)]
    rw [h2, List.getD_eq_getElem?_getD, h1]; rfl

/-- Extra slot `i` of the header is header slot `35 + i`. -/
abbrev sr2lnkrtTuSlEx (i : ℕ) : ℕ := 35 + i

theorem sr2lnkrtTuHvf_ex (h : Sr2lnkrtTuHv) (a b c i : ℕ) (hi : i < 64) :
    sr2lnkrtTuHvf h a b c (sr2lnkrtTuSlEx i) = h.ex i := by
  simp only [sr2lnkrtTuSlEx, Nat.add_comm 35 i, sr2lnkrtTuHvf]; rw [if_pos hi]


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
# Nested kind RAM, wTups: the target-mask builder at the six-slot prefix (`ModSr2LayNestedKindRamTuFl6`)

Prefix `sr2lnkrtTuFl6`. The prefix is `[x, κ, b, λ, dw, κ₁]` at levels `7 + K .. 12 + K`. The `P` mask
`nktTgt λ` needs the tag index `λ` (`10 + K`) and the family index `κ₁` of the donor label (`12 + K`):
`Sr2lnkrtTuFrame.at_env6` (the `Sr2lnkrtTuAt` record), `.toPfQ6`, **`sr2lnkrtTuFl6_tB`**.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexG

/-- **The frame at the round.** `pf τ = [x, κ, b, λ]` is the prefix; `x, κ` sit at `7 + K`, `8 + K`. -/
theorem Sr2lnkrtTuFrame.at_env6 {Λ : Sr2lnkrexrL} {W : ℤ} {S PB D A n H K : ℕ} {hvf : ℕ → ℕ}
    {μ : ℕ → ℤ} {P t Kc : ℕ} {ks : ℕ → ℕ} {FR nT nF nB Dm : ℕ} {dg : ℕ → ℕ}
    {sP st sK sFR snT snF snB : ℕ}
    (Fm : Sr2lnkrtTuFrame Λ W S PB D A n H K hvf μ P t Kc ks FR nT nF nB Dm dg sP st sK sFR snT snF snB)
    (hnB : nB = t * Λ.G * Kc)
    {ν : ℕ → ℤ}
    (hk : ∀ x, sr2lnkrtTuXzO PB D x → (x < H ∨ H + K ≤ x) → (x < A ∨ A + n ≤ x) → ν x = μ x)
    {f τ ρ : ℕ} {xs : List ℕ} (hxs : Sr2lnkrtTuBqEnv K H PB hvf f τ ρ xs) {x κ b l dw k1 : ℕ} :
    Sr2lnkrtTuAt Λ W S PB D ν (xs ++ [x, κ, b, l, dw, k1]) P t Kc ks FR nT nF nB Dm dg
      (3 + sFR) (3 + snT) (3 + snF) (3 + snB) (10 + K) (12 + K) l k1 := by
  have R' := Fm.R.xfer hk Fm.keepR
  have hdr := fun s (hs : s < K) => (sr2lnkrtTuLvl_hdr hxs hs).app [x, κ, b, l, dw, k1]
  have hlen : (xs ++ [x, κ, b, l, dw, k1]).length = 13 + K := by simp [hxs.1]; omega
  have hP := hdr sP Fm.sPK; have ht := hdr st Fm.stK; have hK := hdr sK Fm.sKK
  rw [Fm.hP] at hP; rw [Fm.ht] at ht; rw [Fm.hK] at hK
  have hFR' := hdr sFR Fm.sFRK; have hnT' := hdr snT Fm.snTK; have hnF' := hdr snF Fm.snFK
  have hnB' := hdr snB Fm.snBK
  rw [Fm.hFR] at hFR'; rw [Fm.hnT] at hnT'; rw [Fm.hnF] at hnF'; rw [Fm.hnB] at hnB'
  have hxl : (xs ++ [x, κ, b, l, dw, k1]).getD (10 + K) 0 = l := by
    have := sr2lnkrexm_getD_app xs [x, κ, b, l, dw, k1] 3
    rw [hxs.1] at this; simpa [show 7 + K + 3 = 10 + K by omega] using this
  have hκl : (xs ++ [x, κ, b, l, dw, k1]).getD (12 + K) 0 = k1 := by
    have := sr2lnkrexm_getD_app xs [x, κ, b, l, dw, k1] 5
    rw [hxs.1] at this; simpa [show 7 + K + 5 = 12 + K by omega] using this
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, R'.hks, R'.kS, R'.kB, R'.Kc0, R'.ksle, R'.SW⟩,
    Fm.F.xfer hk Fm.keepF, hFR', hnT', hnF', hnB', ⟨by omega, hxl⟩, ⟨by omega, hκl⟩, ?_, hnB⟩
  · rw [Fm.lP]; exact hP.1
  · rw [Fm.lt]; exact ht.1
  · rw [Fm.lK]; exact hK.1
  · rw [Fm.lP]; exact hP.2
  · rw [Fm.lt]; exact ht.2
  · rw [Fm.lK]; exact hK.2
  · rw [Fm.lK]; exact hK.1

/-- The same as `Sr2lnkrtTuFrame.toPfQ`, with the tag index read at the `λ` slot. -/
theorem Sr2lnkrtTuFrame.toPfQ6 {Λ : Sr2lnkrexrL} {W : ℤ} {S PB D A n H K : ℕ} {hvf : ℕ → ℕ}
    {μ : ℕ → ℤ} {P t Kc : ℕ} {ks : ℕ → ℕ} {FR nT nF nB Dm : ℕ} {dg : ℕ → ℕ}
    {sP st sK sFR snT snF snB m dv : ℕ} {off : ℕ → ℕ}
    (Fm : Sr2lnkrtTuFrame Λ W S PB D A n H K hvf μ P t Kc ks FR nT nF nB Dm dg sP st sK sFR snT snF snB)
    (hnB : nB = t * Λ.G * Kc) (xv κv bv lv dw k1 : ℕ → ℕ)
    {Pr : (ℕ → ℤ) → ℕ → ℕ → ℕ → List ℕ → Prop}
    (hPr : ∀ ν τ ρ f env, τ < m →
      Sr2lnkrtTuAt Λ W S PB D ν env P t Kc ks FR nT nF nB Dm dg (3 + sFR) (3 + snT) (3 + snF)
        (3 + snB) (10 + K) (12 + K) (lv τ) (k1 τ) → Pr ν τ ρ f env) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (fun τ => [xv τ, κv τ, bv τ, lv τ, dw τ, k1 τ]) Pr := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  exact hPr ν τ ρ f _ hτ (Fm.at_env6 hnB hk hxs)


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
# Nested kind RAM, wTups: the WB / NB value bridges (`ModSr2LayNestedKindRamTuBrW`)

Prefix `sr2lnkrtTuBr`. Pure. The selector values of the WB / NB rules (`sr2lnkrtTuWbIR/Z`, `sr2lnkrtTuNbIR/Z`,
built from the four mask functions `T E Pm Rl`) decide the sets `RS, ZS, NS` once the masks decide
`Q = if b then env κ else Tgt κ`, `Tgt l`, `Real`:
* **`sr2lnkrtTuBr_wbV`**: `sr2lnkrtTuNxWbV Wn r ρ (WbIR …) (WbIZ …) db = nktRd (sr2lnktF … z ρ 0) s g c k`;
* **`sr2lnkrtTuBr_nbV`**: `sr2lnkrtTuNxWbV Wn r nm (NbIR …) (NbIZ …) db = nktRd (sr2lnktF … z 0 nm) s g c k`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Lab

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)

theorem sr2lnkrtTuBr_wbV {b : Bool} {l κ ρ Wn r s g c k : ℕ} {T E Pm : ℕ → Bool} {db : ℕ → ℕ}
    (f : ℕ → Bool)
    (hQ : ∀ p, (if b then E p else T p) = true ↔ p ∈ sr2lnktQ Γ t fp Y b κ)
    (hP : ∀ p, Pm p = true ↔ p ∈ Γ.nktTgt fp t l)
    (hdb : ∀ p ∈ sr2lnktZS Γ t fp Y b l κ, db p = if f p then 1 else 0)
    (hQr : sr2lnktQ Γ t fp Y b κ ⊆ Γ.nktReal t) (hg : g < sr2lnklG ent) (hc : c < Γ.Kc)
    (hk : k < 3) (hr : r = ((s * sr2lnklG ent + g) * Γ.Kc + c) * 3 + k) (hWn : Wn = Γ.nktW) :
    sr2lnkrtTuNxWbV Wn r ρ (fun p => sr2lnkrtTuWbIR b (T p) (E p) (Pm p))
      (fun p => sr2lnkrtTuWbIZ b (T p) (E p) (Pm p)) db =
      Γ.nktRd (sr2lnktF Γ t fp Y b l κ (sr2lvgPack (sr2lnktZS Γ t fp Y b l κ) f) ρ 0) s g c k := by
  refine sr2lnkrtTuNx_wb_eq Γ t fp Y f ?_ ?_ hdb hQr hg hc hk hr hWn
  · intro p
    unfold sr2lnktRS sr2lnkrtTuWbIR
    rw [Bool.and_eq_true, hQ, hP, Finset.mem_inter]
  · intro p
    unfold sr2lnktZS sr2lnkrtTuWbIZ
    rw [Bool.and_eq_true, hQ, Bool.not_eq_true', Finset.mem_sdiff, ← Bool.not_eq_true, hP]

theorem sr2lnkrtTuBr_nbV {b : Bool} {l κ nm Wn r s g c k : ℕ} {T E Pm Rl : ℕ → Bool}
    {db : ℕ → ℕ} (f : ℕ → Bool)
    (hQ : ∀ p, (if b then E p else T p) = true ↔ p ∈ sr2lnktQ Γ t fp Y b κ)
    (hP : ∀ p, Pm p = true ↔ p ∈ Γ.nktTgt fp t l) (hRl : ∀ p, Rl p = true ↔ p ∈ Γ.nktReal t)
    (hdb : ∀ p ∈ sr2lnktZS Γ t fp Y b l κ, db p = if f p then 1 else 0)
    (hQr : sr2lnktQ Γ t fp Y b κ ⊆ Γ.nktReal t) (hg : g < sr2lnklG ent) (hc : c < Γ.Kc)
    (hk : k < 3) (hr : r = ((s * sr2lnklG ent + g) * Γ.Kc + c) * 3 + k) (hWn : Wn = Γ.nktW) :
    sr2lnkrtTuNxWbV Wn r nm (fun p => sr2lnkrtTuNbIR b (T p) (E p) (Pm p) (Rl p))
      (fun p => sr2lnkrtTuNbIZ b (T p) (E p) (Pm p)) db =
      Γ.nktRd (sr2lnktF Γ t fp Y b l κ (sr2lvgPack (sr2lnktZS Γ t fp Y b l κ) f) 0 nm) s g c k := by
  refine sr2lnkrtTuDp_wb_eq Γ t fp Y f ?_ ?_ hdb hQr (fun p hp => (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hp).1).1) hg hc hk hr hWn
  · intro p
    unfold sr2lnktNS sr2lnkrtTuNbIR
    have hq := hQ p
    have hr := hRl p
    have hp := hP p
    simp only [Bool.and_eq_true, Bool.not_eq_true', Finset.mem_sdiff]
    cases hRlp : Rl p <;> cases hPp : Pm p <;> cases hQp : (if b then E p else T p) <;>
      simp_all
  · intro p
    unfold sr2lnktZS sr2lnkrtTuNbIZ
    rw [Bool.and_eq_true, hQ, Bool.not_eq_true', Finset.mem_sdiff, ← Bool.not_eq_true, hP]

/-- A target indicator as a set indicator (on positions). -/
theorem sr2lnkrtTuBr_tgt_ite (lam : ℕ) {p : ℕ} (hp : p < Γ.nktNPos t) :
    (if Γ.nktIsT fp t lam p = true then 1 else 0 : ℕ) =
      if decide (p ∈ Γ.nktTgt fp t lam) = true then 1 else 0 := by
  have : p ∈ Γ.nktTgt fp t lam ↔ Γ.nktIsT fp t lam p = true := by
    unfold Sr2lnklGeo.nktTgt; simp [hp]
  simp only [decide_eq_true_eq, this]

/-- An envelope indicator as a set indicator (on positions). -/
theorem sr2lnkrtTuBr_env_ite (Z : Sr2lnkdSplit Γ) {κ : ℕ} {p : ℕ} (hp : p < Γ.nktNPos t)
    (hE : (sr2lnktYOf Z t fp).env κ = sr2lnktEnvF Z t fp κ) :
    (if sr2lnktIsE Z t fp κ p = true then 1 else 0 : ℕ) =
      if decide (p ∈ (sr2lnktYOf Z t fp).env κ) = true then 1 else 0 := by
  have : p ∈ (sr2lnktYOf Z t fp).env κ ↔ sr2lnktIsE Z t fp κ p = true := by
    rw [hE]; unfold sr2lnktEnvF; simp [hp]
  simp only [decide_eq_true_eq, this]

end Lab

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the WB stage from the mask builders (`ModSr2LayNestedKindRamTuStWb`)

Prefix `sr2lnkrtTuStWb`. Generic. `sr2lnkrtTuStWb_rw` rewrites the value of a mask rule at the same prefix;
**`sr2lnkrtTuStWb_hb`** builds the WB body rule `sr2lnkrtTuWb6_rule` from the three mask-builder rules
(`Fq_tB` / `Fq_eB` at the four-slot prefix, extended by `P6_ext dw k1`; `Fl6_tB` at the six-slot prefix) and
the value equalities `hTv hEv hPv` (the `tval` / `eval` bridges).
-/

namespace APSPResearch.Modular.SharedRows

/-- Rewrite the value of a mask rule at the same prefix. -/
theorem sr2lnkrtTuStWb_rw {W : ℤ} {S PB D A n H K m dv N t : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ}
    {off : ℕ → ℕ} {pf : ℕ → List ℕ} {eS : ℕ → ℕ → Sr2lnkrexE} {val val' : ℕ → ℕ → ℕ}
    (h : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eS env N (val τ) t)
    (hv : ∀ τ < m, ∀ p < N, val τ p = val' τ p) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eS env N (val' τ) t := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  have h1 := h ν hh hk τ hτ ρ hρ f hf xs hxs
  intro ys p hp
  rw [← hv τ hτ p hp]
  exact h1 ys p hp

set_option maxHeartbeats 4000000 in
/-- **The WB body rule from the mask builders.** `hT0 / hE0` are the four-slot `Fq_tB` / `Fq_eB` rules with
`bv := fun τ => if bb τ then 1 else 0`, `hP6` the six-slot `Fl6_tB` rule. -/
theorem sr2lnkrtTuStWb_hb {W : ℤ} {S PB D A n H K m dv Wn N Cb R M tT tE tP : ℕ}
    {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ} {Wm nW : ℕ}
    {xv κv lv dw k1 : ℕ → ℕ} {bb : ℕ → Bool} {wd : ℕ → ℕ → ℕ} {eT eE eP : ℕ → ℕ → Sr2lnkrexE}
    {T E Pm : ℕ → ℕ → Bool} {vT vE vP : ℕ → ℕ → ℕ}
    (hT0 : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off
      (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eT env N (vT τ) tT)
    (hE0 : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off
      (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eE env N (vE τ) tE)
    (hP6 : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off
      (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ, dw τ, k1 τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eP env N (vP τ) tP)
    (hTv : ∀ τ < m, ∀ p < N, vT τ p = if T τ p then 1 else 0)
    (hEv : ∀ τ < m, ∀ p < N, vE τ p = if E τ p then 1 else 0)
    (hPv : ∀ τ < m, ∀ p < N, vP τ p = if Pm τ p then 1 else 0)
    (hW1' : (1 : ℤ) ≤ W)
    (hN : N ≤ nW * Wn)
    (hwd : ∀ τ < m, ∀ i < nW, μ (dw τ + i) = wd τ i)
    (hKeep : ∀ τ < m, Sr2lnkrtTuKeep PB D A n H K (dw τ) nW)
    (hwm : ∀ τ < m, ∀ i < nW, wd τ i ≤ Wm)
    (hDS : ∀ τ < m, dw τ + nW ≤ S) (hSW : (S : ℤ) ≤ W) (hMW' : (M : ℤ) ≤ W)
    (hMd : ∀ τ < m, 16 * (Wm + 2 ^ Wn + N + 4) + Wn + dw τ + nW + 2 ≤ M)
    (hW1 : 1 ≤ Wn) (hdvN : dv * Wn ≤ N)
    (hCb : ∀ τ < m, ((Finset.range N).filter fun q =>
      sr2lnkrtTuWbIR (bb τ) (T τ q) (E τ q) (Pm τ q) = true).card ≤ Cb)
    (hρ : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, ρ ≤ R) (hMW : (M : ℤ) ≤ W)
    (hM : 16 * (R + 2 ^ Cb + 4) + Cb + N + 2 ^ Wn + Wn + 2 ≤ M) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (sr2lnkrtTuWb6Pf xv κv lv dw k1 bb)
      fun ν τ ρ f env =>
      Sr2lnkrexG W S PB D ν
        (sr2lnkrtTuWb6Body K Wn eT eE eP) env
        (sr2lnkrtTuNxWbV Wn f ρ (fun p => sr2lnkrtTuWbIR (bb τ) (T τ p) (E τ p) (Pm τ p))
          (fun p => sr2lnkrtTuWbIZ (bb τ) (T τ p) (E τ p) (Pm τ p))
          (sr2lnkrtTuNxDbV Wn (wd τ)))
        (sr2lnkrtTuNxWbT Wn N (40 + tT + tE + tP + 20) (40 + tT + tE + (tP + 27 + 10) + 20 + 10)
          (sr2lnkrtTuAsQTDbT Wn N Wm) Cb R) :=
  sr2lnkrtTuWb6_rule
    (sr2lnkrtTuP6_ext (ex := dw) (ex' := k1) hT0 hTv)
    (sr2lnkrtTuP6_ext (ex := dw) (ex' := k1) hE0 hEv)
    (sr2lnkrtTuStWb_rw hP6 hPv)
    hW1' hN hwd hKeep hwm hDS hSW hMW' hMd hW1 hdvN hCb hρ hMW hM

set_option maxHeartbeats 4000000 in
/-- **The NB body rule from the mask builders** (`hR0` = the `Fq_rlB` rule at the four-slot prefix). -/
theorem sr2lnkrtTuStNb_hb {W : ℤ} {S PB D A n H K m dv Wn N Cb R M tT tE tP tR : ℕ}
    {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ} {Wm nW : ℕ}
    {xv κv lv dw k1 : ℕ → ℕ} {bb : ℕ → Bool} {wd : ℕ → ℕ → ℕ}
    {eT eE eP eR : ℕ → ℕ → Sr2lnkrexE}
    {T E Pm Rm : ℕ → ℕ → Bool} {vT vE vP vR : ℕ → ℕ → ℕ}
    (hT0 : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off
      (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eT env N (vT τ) tT)
    (hE0 : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off
      (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eE env N (vE τ) tE)
    (hP6 : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off
      (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ, dw τ, k1 τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eP env N (vP τ) tP)
    (hR0 : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off
      (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eR env N (vR τ) tR)
    (hTv : ∀ τ < m, ∀ p < N, vT τ p = if T τ p then 1 else 0)
    (hEv : ∀ τ < m, ∀ p < N, vE τ p = if E τ p then 1 else 0)
    (hPv : ∀ τ < m, ∀ p < N, vP τ p = if Pm τ p then 1 else 0)
    (hRv : ∀ τ < m, ∀ p < N, vR τ p = if Rm τ p then 1 else 0)
    (hW1' : (1 : ℤ) ≤ W)
    (hN : N ≤ nW * Wn)
    (hwd : ∀ τ < m, ∀ i < nW, μ (dw τ + i) = wd τ i)
    (hKeep : ∀ τ < m, Sr2lnkrtTuKeep PB D A n H K (dw τ) nW)
    (hwm : ∀ τ < m, ∀ i < nW, wd τ i ≤ Wm)
    (hDS : ∀ τ < m, dw τ + nW ≤ S) (hSW : (S : ℤ) ≤ W) (hMW' : (M : ℤ) ≤ W)
    (hMd : ∀ τ < m, 16 * (Wm + 2 ^ Wn + N + 4) + Wn + dw τ + nW + 2 ≤ M)
    (hW1 : 1 ≤ Wn) (hdvN : dv * Wn ≤ N)
    (hCb : ∀ τ < m, ((Finset.range N).filter fun q =>
      sr2lnkrtTuNbIR (bb τ) (T τ q) (E τ q) (Pm τ q) (Rm τ q) = true).card ≤ Cb)
    (hρ : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, ρ ≤ R) (hMW : (M : ℤ) ≤ W)
    (hM : 16 * (R + 2 ^ Cb + 4) + Cb + N + 2 ^ Wn + Wn + 2 ≤ M) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (sr2lnkrtTuWb6Pf xv κv lv dw k1 bb)
      fun ν τ ρ f env =>
      Sr2lnkrexG W S PB D ν
        (sr2lnkrtTuNb6Body K Wn eT eE eP eR) env
        (sr2lnkrtTuNxWbV Wn f ρ (fun p => sr2lnkrtTuNbIR (bb τ) (T τ p) (E τ p) (Pm τ p) (Rm τ p))
          (fun p => sr2lnkrtTuNbIZ (bb τ) (T τ p) (E τ p) (Pm τ p))
          (sr2lnkrtTuNxDbV Wn (wd τ)))
        (sr2lnkrtTuNxWbT Wn N (tR + tP + (40 + tT + tE) + 120) (40 + tT + tE + (tP + 27 + 10) + 20 + 10)
          (sr2lnkrtTuAsQTDbT Wn N Wm) Cb R) :=
  sr2lnkrtTuNb6_rule
    (sr2lnkrtTuP6_ext (ex := dw) (ex' := k1) hT0 hTv)
    (sr2lnkrtTuP6_ext (ex := dw) (ex' := k1) hE0 hEv)
    (sr2lnkrtTuStWb_rw hP6 hPv)
    (sr2lnkrtTuP6_ext (ex := dw) (ex' := k1) hR0 hRv)
    hW1' hN hwd hKeep hwm hDS hSW hMW' hMd hW1 hdvN hCb hρ hMW hM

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
# Nested kind RAM, wTups: a block-decoded stage at the layout (`ModSr2LayNestedKindRamTuInBq`)

Prefix `sr2lnkrtTuInBq`. **`sr2lnkrtTuInBq_meets`**: `sr2lnkrtTuBqS_meets` at the common header
`sr2lnkrtTuHvL h offA m dv` (slot 0 = the base `offA` of the block prefix table, slot 1 = `m`, slot 2 = `dv`),
output table `A` of `n = dv * off m` cells inside the layout. The caller gives the expression `e` and its rule `he`
(WB / NB: `sr2lnkrtTuP6_toBq` of `Wb6_meets`-style reads and `sr2lnkrtTuStWb_hb` / `StNb_hb`; row / vOf / rcl / JOF:
`sr2lnkrtTuPfQ_toBq`), so the layout plumbing (header facts, bounds) lives here.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuInBq_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {H A n offA m dv nb t : ℕ} {μ : ℕ → ℤ} {e : Sr2lnkrexE} {V : ℕ → ℕ → ℕ → ℕ} (off : ℕ → ℕ)
    (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ A ∧ A + n ≤ E) (hHA : H + sr2lnkrtTuLayK ≤ A ∨ A + n ≤ H)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h offA m dv).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK e)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hmono : Monotone off) (h0 : off 0 = 0)
    (hn : n = dv * off m) (hnb : n ≤ nb) (hdv : 1 ≤ dv) (hdvn : dv ≤ nb) (hm : off m ≤ nb)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK e) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h offA m dv s : ℕ) : ℤ) ≤ lim.word)
    (hOffμ : ∀ c ≤ m, μ (offA + c) = (off c : ℤ))
    (hOffr : B0 ≤ offA ∧ offA + m < E)
    (hOffH : offA + m < H ∨ H + sr2lnkrtTuLayK ≤ offA) (hOffA : offA + m < A ∨ A + n ≤ offA)
    (hW : ((lim.space + 16 * (2 * nb + m + 8) : ℕ) : ℤ) ≤ lim.word)
    (he : Sr2lnkrtTuBqSQ PB D A n H sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA m dv) μ m dv off
      fun ν τ ρ f xs => Sr2lnkrexG lim.word lim.space PB D ν e xs (V τ ρ f) t) :
    Meets lim P p d (sr2lake3sStArgs A n H PB (sr2lnkrtTuHvL h offA m dv)) μ
      (sr2lnkrtTuKT sr2lnkrtTuLayK n (sr2lnkrtTuBqT sr2lnkrtTuLayK nb m t))
      (sr2lnkrtTuKPost PB D A n H (sr2lnkrtTuHvL h offA m dv) (sr2lnkrtTuBqSVal off m dv V) μ) := by
  have hPB := C.EPB
  exact sr2lnkrtTuBqS_meets (by decide) (sr2lnkrtTuHvf h offA m dv) hp hfp hq hdiv hpow hlog off hmono h0 V
    hn hnb hdv hdvn hm rfl rfl (Or.inl (by omega)) (by omega) hD hsp hsw hd (by omega) hHA hvW hOffμ
    (by show offA + m < PB; omega) hOffH hOffA hW he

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
# Nested kind RAM, wTups: a column read at the layout (`ModSr2LayNestedKindRamTuInRd`)

Prefix `sr2lnkrtTuInRd`. **`sr2lnkrtTuInRd_col`**: the read `sr2lnkrtTuPfRd (3 + sT) (5 + K) 1 0` of the tuple column at
header slot `sT` (a column of `m` cells at `T`) as a block-decode rule: the form of the reads `r1 .. r6` of
`sr2lnkrtTuWb6_meets` / `Nb6_meets` / `PfM_meets`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuInRd_col {W : ℤ} {S PB D A n H K m dv T M sT : ℕ} {hvf : ℕ → ℕ}
    {μ : ℕ → ℤ} {off : ℕ → ℕ} {y : ℕ → ℕ} (hsT : sT < K) (hvT : hvf sT = T)
    (ex : ℕ → List ℕ) (hTS : T + m ≤ S)
    (hTr : (T + m ≤ PB ∨ PB + D ≤ T) ∧ (T + m ≤ H ∨ H + K ≤ T) ∧ (T + m ≤ A ∨ A + n ≤ T))
    (hμ : ∀ τ < m, μ (T + τ) = y τ) (hyW : ∀ τ, (y τ : ℤ) ≤ W) (hMW : (M : ℤ) ≤ W)
    (hM : T + 2 * m + 2 ≤ M) :
    Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ _ _ xs =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuPfRd (3 + sT) (5 + K) 1 0) (xs ++ ex τ) (y τ) 130 :=
  sr2lnkrtTuPf_rdQ (w := 1) (k := 0) sT hsT hvT ex (fun τ hτ => by omega)
    (fun τ hτ => by
      obtain ⟨h1, h2, h3⟩ := hTr
      refine ⟨?_, ?_, ?_⟩ <;> omega)
    (fun τ hτ => by simpa using hμ τ hτ) hyW hMW (fun τ hτ => by omega)

/-- The first read: no earlier prefix slot. -/
theorem sr2lnkrtTuInRd_col0 {W : ℤ} {S PB D A n H K m dv T M sT : ℕ} {hvf : ℕ → ℕ}
    {μ : ℕ → ℤ} {off : ℕ → ℕ} {y : ℕ → ℕ} (hsT : sT < K) (hvT : hvf sT = T) (hTS : T + m ≤ S)
    (hTr : (T + m ≤ PB ∨ PB + D ≤ T) ∧ (T + m ≤ H ∨ H + K ≤ T) ∧ (T + m ≤ A ∨ A + n ≤ T))
    (hμ : ∀ τ < m, μ (T + τ) = y τ) (hyW : ∀ τ, (y τ : ℤ) ≤ W) (hMW : (M : ℤ) ≤ W)
    (hM : T + 2 * m + 2 ≤ M) :
    Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν τ _ _ xs =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuPfRd (3 + sT) (5 + K) 1 0) xs (y τ) 130 := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  simpa using sr2lnkrtTuInRd_col hsT hvT (fun _ => []) hTS hTr hμ hyW hMW hM ν hh hk τ hτ ρ hρ f hf xs hxs

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the six column reads at the layout (`ModSr2LayNestedKindRamTuInSix`)

Prefix `sr2lnkrtTuInSix`. **`sr2lnkrtTuInSix_toBq`**: a body rule at the six-slot prefix `[x, κ, b, λ, dw, κ₁]` plus the
six column reads (header slots `Cx Ck Cb Cl Cd Ck1`, `sr2lnkrtTuInRd_col`) give the block-decode rule of the
six-read prefix expression `sr2lnkrtTuP6E (rd Cx) ... (rd Ck1) body` (the expression of the WB and NB stages).
`sr2lnkrtTuInRdE sT` is the read expression.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The read expression of the column at header slot `sT`. -/
abbrev sr2lnkrtTuInRdE (K sT : ℕ) : Sr2lnkrexE := sr2lnkrtTuPfRd (3 + sT) (5 + K) 1 0

/-- One column's facts at the layout. -/
structure Sr2lnkrtTuInCol (W : ℤ) (S PB D A n H K m : ℕ) (μ : ℕ → ℤ) (T : ℕ) (y : ℕ → ℕ) (M : ℕ) :
    Prop where
  hTS : T + m ≤ S
  hTr : (T + m ≤ PB ∨ PB + D ≤ T) ∧ (T + m ≤ H ∨ H + K ≤ T) ∧ (T + m ≤ A ∨ A + n ≤ T)
  hμ : ∀ τ < m, μ (T + τ) = y τ
  hyW : ∀ τ, (y τ : ℤ) ≤ W
  hM : T + 2 * m + 2 ≤ M

theorem sr2lnkrtTuInSix_toBq {W : ℤ} {S PB D A n H m dv t M : ℕ} {h : Sr2lnkrtTuHv} {offA : ℕ}
    {μ : ℕ → ℤ} {off : ℕ → ℕ} {body : Sr2lnkrexE} {V : ℕ → ℕ → ℕ → ℕ}
    (hMW : (M : ℤ) ≤ W) (xv κv bv lv dw k1 : ℕ → ℕ)
    (c1 : Sr2lnkrtTuInCol W S PB D A n H sr2lnkrtTuLayK m μ h.Cx xv M)
    (c2 : Sr2lnkrtTuInCol W S PB D A n H sr2lnkrtTuLayK m μ h.Ck κv M)
    (c3 : Sr2lnkrtTuInCol W S PB D A n H sr2lnkrtTuLayK m μ h.Cb bv M)
    (c4 : Sr2lnkrtTuInCol W S PB D A n H sr2lnkrtTuLayK m μ h.Cl lv M)
    (c5 : Sr2lnkrtTuInCol W S PB D A n H sr2lnkrtTuLayK m μ h.Cd dw M)
    (c6 : Sr2lnkrtTuInCol W S PB D A n H sr2lnkrtTuLayK m μ h.Ck1 k1 M)
    (hb : Sr2lnkrtTuPfQ PB D A n H sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA m dv) μ m dv off
      (fun τ => [xv τ, κv τ, bv τ, lv τ, dw τ, k1 τ])
      fun ν τ ρ f env => Sr2lnkrexG W S PB D ν body env (V τ ρ f) t) :
    Sr2lnkrtTuBqSQ PB D A n H sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA m dv) μ m dv off
      fun ν τ ρ f xs => Sr2lnkrexG W S PB D ν
        (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx)
          (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb)
          (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd)
          (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1) body) xs (V τ ρ f)
        (130 + (130 + (130 + (130 + (130 + (130 + t + 15) + 15) + 15) + 15) + 15) + 15) :=
  sr2lnkrtTuP6_toBq xv κv bv lv dw k1
    (sr2lnkrtTuInRd_col0 (K := sr2lnkrtTuLayK) (sT := sr2lnkrtTuSlCx) (by decide) rfl c1.hTS c1.hTr c1.hμ c1.hyW hMW c1.hM)
    (sr2lnkrtTuInRd_col (K := sr2lnkrtTuLayK) (sT := sr2lnkrtTuSlCk) (by decide) rfl (fun τ => [xv τ]) c2.hTS c2.hTr c2.hμ c2.hyW hMW c2.hM)
    (sr2lnkrtTuInRd_col (K := sr2lnkrtTuLayK) (sT := sr2lnkrtTuSlCb) (by decide) rfl (fun τ => [xv τ, κv τ]) c3.hTS c3.hTr c3.hμ c3.hyW hMW c3.hM)
    (sr2lnkrtTuInRd_col (K := sr2lnkrtTuLayK) (sT := sr2lnkrtTuSlCl) (by decide) rfl (fun τ => [xv τ, κv τ, bv τ]) c4.hTS c4.hTr c4.hμ c4.hyW hMW c4.hM)
    (sr2lnkrtTuInRd_col (K := sr2lnkrtTuLayK) (sT := sr2lnkrtTuSlCd) (by decide) rfl (fun τ => [xv τ, κv τ, bv τ, lv τ]) c5.hTS c5.hTr c5.hμ c5.hyW hMW c5.hM)
    (sr2lnkrtTuInRd_col (K := sr2lnkrtTuLayK) (sT := sr2lnkrtTuSlCk1) (by decide) rfl (fun τ => [xv τ, κv τ, bv τ, lv τ, dw τ]) c6.hTS c6.hTr c6.hμ c6.hyW hMW c6.hM)
    hb

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups chain A: the post of the front chain (`ModSr2LayNestedKindRamTuChAEnd`)

Prefix `sr2lnkrtTuChAEnd`.
All cell facts are at the stage memory;
`Sr2lnkrtTuInCol` for a column at a later stage `(A, n, H)` follows from `.col*` with `sr2lnkrtTuInCh_col`-style
disjointness (the layout regions are disjoint by `sr2lnkrtTuLay_mono`).
-/

namespace APSPResearch.Modular.SharedRows

/-- The scratch region after `LayEnd` (agreed with B; order ID, CR, CN, CJ, ONES so that every Xp input `X + (nT+1) ≤ ChAE`): `ID` (`nT + 1` cells), `ONES` (`nT + 1`), `CR`, `CN`, `CJ` (`nT` each).
`ChAE` is its end = the start of B's tail = the end `E` of the front-chain layout. -/
def sr2lnkrtTuChAID (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuLayDWE B0 z + z.nE * z.nW
def sr2lnkrtTuChACR (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuChAID B0 z + (z.nT + 1)
def sr2lnkrtTuChACN (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuChACR B0 z + z.nT
def sr2lnkrtTuChACJ (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuChACN B0 z + z.nT
def sr2lnkrtTuChAONES (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuChACJ B0 z + z.nT
/-- LY1: now `LayEnd + (5nT+2)` (the `5nT+2` cells after `LayEnd` are unused padding kept so `ChAE_eq` is unchanged); `ChAONES + (nT+1) = LayWB`. -/
def sr2lnkrtTuChAE (B0 : ℕ) (z : Sr2lnkrtTuSz) : ℕ := sr2lnkrtTuLayEnd B0 z + (5 * z.nT + 2)

theorem sr2lnkrtTuChAE_eq (B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuChAE B0 z = sr2lnkrtTuLayEnd B0 z + (5 * z.nT + 2) := by
  rfl

/-- **The post of the front chain** (after NB). `E` is the end of the scratch region (`ChAE`). -/
structure Sr2lnkrtTuChAPost (PB D B0 E : ℕ) (μ0 μ : ℕ → ℤ) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (off noff pj : ℕ → ℕ) (qf xv κv bv lv dw k1 : ℕ → ℕ) (mkT mkX : ℕ → ℕ → ℕ)
    (wd nd : ℕ → ℕ → ℕ → ℕ → ℕ) (cr cn cj : ℕ → ℕ) : Prop where
  /-- memory agrees with the start memory outside the layout -/
  ext : Sr2lnkrtTuExt PB D B0 E μ0 μ
  /-- the layout -/
  lay : E = sr2lnkrtTuChAE B0 z ∧ h.nT = z.nT ∧ h.nI = z.nI
  /-- block offsets: `off τ = Σ_{τ'<τ} cR`, monotone, from 0, total `totW` -/
  offMono : Monotone off
  off0 : off 0 = 0
  offEnd : off h.nT = z.totW
  noffMono : Monotone noff
  noff0 : noff 0 = 0
  noffEnd : noff h.nT = z.totN
  pjMono : Monotone pj
  pj0 : pj 0 = 0
  pjEnd : pj h.nT = z.totJ
  hOW : ∀ τ ≤ h.nT, μ (h.O + τ) = off τ
  /-- the scratch tables `CR`, `CN`, `CJ` (per-tuple block width, `2^|NS|`, `cJ`) and the prefix-sum steps -/
  hCR : ∀ τ < h.nT, μ (sr2lnkrtTuChACR B0 z + τ) = cr τ
  hCN : ∀ τ < h.nT, μ (sr2lnkrtTuChACN B0 z + τ) = cn τ
  hCJ : ∀ τ < h.nT, μ (sr2lnkrtTuChACJ B0 z + τ) = cj τ
  offStep : ∀ τ < h.nT, off (τ + 1) = off τ + cr τ
  noffStep : ∀ τ < h.nT, noff (τ + 1) = noff τ + cn τ
  pjStep : ∀ τ < h.nT, pj (τ + 1) = pj τ + cj τ
  hON : ∀ τ ≤ h.nT, μ (h.NO + τ) = noff τ
  hOJ : ∀ τ ≤ h.nT, μ (sr2lnkrtTuLayOJ B0 z + τ) = pj τ
  hREP : ∀ τ < h.nT, μ (h.REP + τ) = qf τ
  /-- the six columns -/
  hCx : ∀ τ < h.nT, μ (h.Cx + τ) = xv τ
  hCk : ∀ τ < h.nT, μ (h.Ck + τ) = κv τ
  hCb : ∀ τ < h.nT, μ (h.Cb + τ) = bv τ
  hCl : ∀ τ < h.nT, μ (h.Cl + τ) = lv τ
  hCd : ∀ τ < h.nT, μ (h.Cd + τ) = dw τ
  hCk1 : ∀ τ < h.nT, μ (h.Ck1 + τ) = k1 τ
  /-- the label tables -/
  hMKT : ∀ κ < h.nF, ∀ g < h.nI, μ (h.MKT + (κ * h.nI + g)) = mkT κ g
  hMKX : ∀ κ < h.nF, ∀ g < h.nI, μ (h.MKX + (κ * h.nI + g)) = mkX κ g
  /-- WB: cell `(off τ + ρ) * nW + 3 β + k` -/
  hWB : ∀ τ < h.nT, ∀ ρ < off (τ + 1) - off τ, ∀ β < h.nB, ∀ k < 3,
    μ (h.WB + (off τ + ρ) * (3 * h.nB) + 3 * β + k) = wd τ ρ β k
  /-- NB: cell `(noff τ + ρ) * nW + 3 β + k` -/
  hNB : ∀ τ < h.nT, ∀ ρ < noff (τ + 1) - noff τ, ∀ β < h.nB, ∀ k < 3,
    μ (h.NB + (noff τ + ρ) * (3 * h.nB) + 3 * β + k) = nd τ ρ β k

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the post of chain B (`ModSr2LayNestedKindRamTuChBPost`)

Prefix `sr2lnkrtTuChBPost`. **`Sr2lnkrtTuChBPost`** = what the tail-table stages and the final assembly may assume of the
stage memory `μ` after the RCL, VOF, INV and JOF stages: the front-chain post (all A tables, still valid, `Ext` kept) plus
* `hRCL`  : `μ (LayRCL + ((off τ + ρ) * nI + f)) = rclv τ ρ f` for `τ < nT, ρ < off (τ+1) - off τ, f < nI`
  (`rclv = bvC·mktC + (1 - bvC)·Lam[xvC] + PA·RvC`, see `sr2lnkrtTuChB9Rcl_meets`);
* `hVOF`  : `μ (LayVOF + ((off τ + ρ) * nI + f)) = vofv τ ρ f` (`if RvC < nR then RvC + 1 else 0`, `ChB11Vof_meets`);
* `hINV`  : `μ (LayINV + x) = inv0 x` for `x < nInv` (`inv0 (s * nPv + a)` = the `find?` form of `ChB14Ji_meets`);
* `hJOF`  : `μ (LayJOF + (pj τ + j)) = jofv τ j` for `τ < nT, j < pj (τ+1) - pj τ`
  (`jofv τ j = JofSV inv0 nPv (· % SL) Dp τ j 0`, `ChB13Jof_meets`; the lab's `jOf` by `sr2lnkrtTuChBJofSV_eq`).
The value functions are parameters; the lab bridges (`ChB_row_eq`, `ChBJofSV_eq`) rewrite them to the lab's `rcl`, `vOf`, `jOf`.
-/

namespace APSPResearch.Modular.SharedRows

structure Sr2lnkrtTuChBPost (PB D B0 E : ℕ) (μ0 μ : ℕ → ℤ) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (off noff pj : ℕ → ℕ) (qf xv κv bv lv dw k1 : ℕ → ℕ) (mkT mkX : ℕ → ℕ → ℕ)
    (wd nd : ℕ → ℕ → ℕ → ℕ → ℕ) (cr cn cj : ℕ → ℕ)
    (rclv vofv : ℕ → ℕ → ℕ → ℕ) (inv0 : ℕ → ℕ) (jofv : ℕ → ℕ → ℕ) : Prop where
  A : Sr2lnkrtTuChAPost PB D B0 E μ0 μ h z off noff pj qf xv κv bv lv dw k1 mkT mkX wd nd cr cn cj
  hRCL : ∀ τ < h.nT, ∀ ρ < off (τ + 1) - off τ, ∀ f < h.nI,
    μ (sr2lnkrtTuLayRCL B0 z + ((off τ + ρ) * h.nI + f)) = (rclv τ ρ f : ℕ)
  hVOF : ∀ τ < h.nT, ∀ ρ < off (τ + 1) - off τ, ∀ f < h.nI,
    μ (sr2lnkrtTuLayVOF B0 z + ((off τ + ρ) * h.nI + f)) = (vofv τ ρ f : ℕ)
  hINV : ∀ x < z.nInv, μ (sr2lnkrtTuLayINV B0 z + x) = (inv0 x : ℕ)
  hJOF : ∀ τ < h.nT, ∀ j < pj (τ + 1) - pj τ, μ (sr2lnkrtTuLayJOF B0 z + (pj τ + j)) = (jofv τ j : ℕ)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the receiver row at the staged WB block (`ModSr2LayNestedKindRamTuRw`)

Prefix `sr2lnkrtTuRw`. Generic. The row `(τ, ρ)` of the WB table is the staged block at
`DW = WB + (off τ + ρ) * nW` (`nW = 3 nB`); `sr2lnkrtTuRwDwE` computes it from the header slots
(`WB`, `OFF`, `nW`) and the block-decode levels `τ = 5 + K`, `ρ = 6 + K`; **`sr2lnkrtTuRw_rule`** is the
`Sr2lnkrtEdXR` row (`sr2lnkrtEdX_R`, value `sr2itEncS … + PV · ρ`) after `lett DW`, as a `Sr2lnkrtTuPfQ` rule
at the four-slot prefix `[x, κ, b, λ]` (the row body does not use `b, λ`).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexG

/-- The staged-block address `WB + (OFF[τ] + ρ) * nW`. -/
def sr2lnkrtTuRwDwE (lWB lO lτ lρ lnW : ℕ) : Sr2lnkrexE :=
  .add (.v lWB) (.mul (.add (.ld (.add (.v lO) (.v lτ))) (.v lρ)) (.v lnW))



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the JOF stage (`ModSr2LayNestedKindRamTuJofS`)

Prefix `sr2lnkrtTuJofS`. Generic. The JOF table is the block-decoded stage
(`sr2lnkrtTuBqS_meets`, `off` = PJ, `dv = 1`) with the body `sr2lnkrtTuDpJofE inv slot nPv dp`:
cell `PJ τ + j'` holds `dp < nPv ? INV[slot * nPv + dp] : 0`. The four sub-expressions are
supplied by the caller as rules at the block-decode environment (`Sr2lnkrtTuBqSQ`); the INV cells
are read from the start memory (below `PB`, outside the header and the JOF table).
**`sr2lnkrtTuJofS_rule`**: the body rule for `sr2lnkrtTuBqS_meets` (value `sr2lnkrtTuJofSV`).
-/

namespace APSPResearch.Modular.SharedRows

/-- The JOF value. -/
def sr2lnkrtTuJofSV (inv0 : ℕ → ℕ) (npv : ℕ) (sl dpv : ℕ → ℕ → ℕ) (τ ρ _f : ℕ) : ℕ :=
  if dpv τ ρ < npv then inv0 (sl τ ρ * npv + dpv τ ρ) else 0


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
# Nested kind RAM, wTups: vOf / rcl / JOF rules at the prefixed environment (`ModSr2LayNestedKindRamTuRcP`)

Prefix `sr2lnkrtTuRcP`, `sr2lnkrtTuJofP`. The statements of `sr2lnkrtTuRcS_vof`, `_rcl` and
`sr2lnkrtTuJofS_rule` with the body at `xs ++ pf τ` (`Sr2lnkrtTuPfQ`).
-/

namespace APSPResearch.Modular.SharedRows



/-- Prefixed version of `sr2lnkrtTuJofS_rule`. -/
theorem sr2lnkrtTuJofP_rule {W : ℤ} {S PB D A n H K m dv INVA npv nInv ti ts tn td : ℕ}
    {hvf : ℕ → ℕ} {pf : ℕ → List ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ} {inv slot nPvE dp : Sr2lnkrexE}
    {inv0 : ℕ → ℕ} {sl dpv : ℕ → ℕ → ℕ}
    (hi : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ ρ _ env =>
      Sr2lnkrexG W S PB D ν inv env INVA ti)
    (hs : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ ρ _ env =>
      Sr2lnkrexG W S PB D ν slot env (sl τ ρ) ts)
    (hn : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ ρ _ env =>
      Sr2lnkrexG W S PB D ν nPvE env npv tn)
    (hd : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ ρ _ env =>
      Sr2lnkrexG W S PB D ν dp env (dpv τ ρ) td)
    (hSW : (S : ℤ) ≤ W) (hPS : PB ≤ S)
    (hI : ∀ x < nInv, μ (INVA + x) = (inv0 x : ℤ)) (hIB : INVA + nInv ≤ PB)
    (hIH : INVA + nInv ≤ H ∨ H + K ≤ INVA) (hIA : INVA + nInv ≤ A ∨ A + n ≤ INVA)
    (hdl : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, dpv τ ρ < npv → sl τ ρ * npv + dpv τ ρ < nInv)
    (hyW : ∀ x < nInv, (inv0 x : ℤ) ≤ W) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ ρ f env =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuDpJofE inv slot nPvE dp) env
        (sr2lnkrtTuJofSV inv0 npv sl dpv τ ρ f)
        (td + tn + 12 + max (ti + ((ts + tn + 20) + td + 20) + 20 + 15) 10) := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  have h0 : ((0 : ℕ) : ℤ) ≤ W := by
    have : (0 : ℤ) ≤ S := by positivity
    exact_mod_cast this.trans hSW
  have key : ∀ k : ℕ, k < PB → (k : ℤ) ≤ W := fun k hk' => by
    have : (k : ℤ) ≤ S := by exact_mod_cast (by omega : k ≤ S)
    exact this.trans hSW
  have hy : dpv τ ρ < npv → ν (INVA + (sl τ ρ * npv + dpv τ ρ)) =
      (inv0 (sl τ ρ * npv + dpv τ ρ) : ℤ) := fun h => by
    have hl := hdl τ hτ ρ hρ h
    rw [hk _ (Or.inl (by omega)) ?_ ?_]
    · exact hI _ hl
    · rcases hIH with h' | h'
      · left; omega
      · right; omega
    · rcases hIA with h' | h'
      · left; omega
      · right; omega
  exact Sr2lnkrexG.sr2lnkrtTuDp_jof (inv := inv) (slot := slot) (nPvE := nPvE) (dp := dp)
    (y := inv0 (sl τ ρ * npv + dpv τ ρ))
    (hi ν hh hk τ hτ ρ hρ f hf xs hxs) (hs ν hh hk τ hτ ρ hρ f hf xs hxs)
    (hn ν hh hk τ hτ ρ hρ f hf xs hxs) (hd ν hh hk τ hτ ρ hρ f hf xs hxs) h0
    (fun h => key _ (by have := hdl τ hτ ρ hρ h; omega))
    (fun h => key _ (by have := hdl τ hτ ρ hρ h; omega))
    (fun h => key _ (by have := hdl τ hτ ρ hρ h; omega))
    (fun h => by have := hdl τ hτ ρ hρ h; omega)
    (fun h => by have := hdl τ hτ ρ hρ h; omega)
    hy (fun h => hyW _ (hdl τ hτ ρ hρ h))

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
# Nested kind RAM, wTups: the label-aware row rule (`ModSr2LayNestedKindRamTuRwG`)

Prefix `sr2lnkrtTuRwG`. Generic.
The table cell `(off τ + ρ) * nI + g`
(block-decode word `f = g < dv = nI`) therefore computes
`xg = b * MKX[κ * nI + f] + (1 - b) * x` first (`sr2lnkrtTuRwGxE`), then the block address `DW`, then the row at
`x := xg`. Also the label-aware `vOf` / `rcl` wrappers (`sr2lnkrtTuRcG_vof` / `_rcl`) with values `rv τ ρ f`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexG

/-- `xg = b * MKX[κ * nI + f] + (1 - b) * x` (environment `xs ++ [x, κ, b, λ]`, `f` at `4 + K`). -/
def sr2lnkrtTuRwGxE (lMX lnI lκ lf lb lx : ℕ) : Sr2lnkrexE :=
  .add (.mul (.v lb) (.ld (.add (.v lMX) (.add (.mul (.v lκ) (.v lnI)) (.v lf)))))
    (.mul (.sub (.c 1) (.v lb)) (.v lx))

theorem sr2lnkrtTuRwG_x {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
    {lMX lnI lκ lf lb lx MX nI κ f b x y M : ℕ}
    (vMX : lMX < env.length ∧ env.getD lMX 0 = MX) (vnI : lnI < env.length ∧ env.getD lnI 0 = nI)
    (vκ : lκ < env.length ∧ env.getD lκ 0 = κ) (vf : lf < env.length ∧ env.getD lf 0 = f)
    (vb : lb < env.length ∧ env.getD lb 0 = b) (vx : lx < env.length ∧ env.getD lx 0 = x)
    (hS : MX + (κ * nI + f) < S) (hout : MX + (κ * nI + f) < PB ∨ PB + D ≤ MX + (κ * nI + f))
    (hy : ν (MX + (κ * nI + f)) = y) (hb1 : b ≤ 1) (hMW : (M : ℤ) ≤ W)
    (hM : MX + (κ * nI + f) + y + x + κ + f + nI + b + 5 ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuRwGxE lMX lnI lκ lf lb lx) env (b * y + (1 - b) * x) 280 := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have g1 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vb.1 vb.2 (hWn _ (by omega))
  have g2 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vκ.1 vκ.2 (hWn _ (by omega))
  have g3 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vnI.1 vnI.2 (hWn _ (by omega))
  have g4 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vf.1 vf.2 (hWn _ (by omega))
  have g5 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vMX.1 vMX.2 (hWn _ (by omega))
  have g6 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vx.1 vx.2 (hWn _ (by omega))
  have g7 := mul g2 g3 (hWn _ (by omega))
  have g8 := add g7 g4 (hWn _ (by omega))
  have g9 := add g5 g8 (hWn _ (by omega))
  have g10 := ldv g9 hS hout hy (hWn _ (by omega))
  have hby : b * y ≤ y := by interval_cases b <;> simp
  have hbx : (1 - b) * x ≤ x := by interval_cases b <;> simp
  have g11 := mul g1 g10 (hWn (b * y) (by omega))
  have g12 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := 1) (hWn 1 (by omega))
  have g13 := sub g12 g1
  have g14 := mul g13 g6 (hWn ((1 - b) * x) (by omega))
  have g15 := add g11 g14 (hWn _ (by omega))
  exact g15.mono (by omega)






/-- Label-aware `vOf` rule (`rv τ ρ f` the row). -/
theorem sr2lnkrtTuRcG_vof {W : ℤ} {S PB D A n H K m dv tr tn nr : ℕ} {hvf : ℕ → ℕ} {pf : ℕ → List ℕ}
    {μ : ℕ → ℤ} {off : ℕ → ℕ} {row nRE : Sr2lnkrexE} {rv : ℕ → ℕ → ℕ → ℕ}
    (hr : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ ρ f env =>
      Sr2lnkrexG W S PB D ν row env (rv τ ρ f) tr)
    (hn : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν _ _ _ env =>
      Sr2lnkrexG W S PB D ν nRE env nr tn)
    (h1 : ∀ τ ρ f, ((rv τ ρ f + 1 : ℕ) : ℤ) ≤ W) (hW1 : (1 : ℤ) ≤ W) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ ρ f env =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuRcVofE row nRE) env
        (if rv τ ρ f < nr then rv τ ρ f + 1 else 0) (tr + tn + 12 + max (tr + 10 + 20) 10) := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  exact Sr2lnkrexG.sr2lnkrtTuRc_vof (hr ν hh hk τ hτ ρ hρ f hf xs hxs)
    (hn ν hh hk τ hτ ρ hρ f hf xs hxs) (h1 τ ρ f) (by exact_mod_cast hW1)
    (by have : (0 : ℤ) ≤ 1 := by norm_num
        exact_mod_cast this.trans hW1)

/-- Label-aware `rcl` rule. -/
theorem sr2lnkrtTuRcG_rcl {W : ℤ} {S PB D A n H K m dv tr tp tw : ℕ} {hvf : ℕ → ℕ} {pf : ℕ → List ℕ}
    {μ : ℕ → ℤ} {off : ℕ → ℕ} {rt pa row : Sr2lnkrexE} {av bv rv : ℕ → ℕ → ℕ → ℕ}
    (ht : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ ρ f env =>
      Sr2lnkrexG W S PB D ν rt env (av τ ρ f) tr)
    (hp : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ ρ f env =>
      Sr2lnkrexG W S PB D ν pa env (bv τ ρ f) tp)
    (hw : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ ρ f env =>
      Sr2lnkrexG W S PB D ν row env (rv τ ρ f) tw)
    (hm : ∀ τ ρ f, ((bv τ ρ f * rv τ ρ f : ℕ) : ℤ) ≤ W)
    (hs : ∀ τ ρ f, ((av τ ρ f + bv τ ρ f * rv τ ρ f : ℕ) : ℤ) ≤ W) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ ρ f env =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuRcRclE rt pa row) env (av τ ρ f + bv τ ρ f * rv τ ρ f)
        (tr + (tp + tw + 20) + 20) := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  exact Sr2lnkrexG.sr2lnkrtTuRc_rcl (ht ν hh hk τ hτ ρ hρ f hf xs hxs)
    (hp ν hh hk τ hτ ρ hρ f hf xs hxs) (hw ν hh hk τ hτ ρ hρ f hf xs hxs) (hm τ ρ f) (hs τ ρ f)

/-- A header slot as a body rule (`pa = PA` slot 16, `nRE = numR` slot `snR`, `PV`, ...). -/
theorem sr2lnkrtTuRwG_hdrP {W : ℤ} {S PB D A n H K : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ}
    {mb dv : ℕ} {pf : ℕ → List ℕ} {s : ℕ} (hs : s < K) (hW : ((hvf s : ℕ) : ℤ) ≤ W) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf
      fun ν _ _ _ env => Sr2lnkrexG W S PB D ν (.v (3 + s)) env (hvf s) 15 := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  have := (sr2lnkrtTuLvl_hdr hxs hs).app (pf τ)
  exact Sr2lnkrexG.vat this.1 this.2 hW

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
# WP5e: removing the artificial `1 <= nE` (`ModSr2LayNestedKindRamTuAsWP5ea`)

Prefix `sr2lnkrtTuAsWP5e`. Agent WP5e, 2026-12-24.

## FINDING (for main)
`hnE1 : 1 <= pl.nE` is used ONLY as `dv <= nb` (`dv = 1`, `nb = nE`) in the block-decode rule `sr2lnkrtTuBq_G` via `sr2lnkrtTuBqS_meets (hdvn : dv <= nb)`,
reached by chain `InBq_meets (hdvn) <- TlEd_meets (hnE) <- AsG4_ed (hnE) <- Sr2lnkrtTuTLEd.hnE (record field, TL3) <- AsTL_ed (N.hnE)`; and NU3a `_ed` / NU8c `_ec/eg/er/en_of` / NU9Hyp
`hnE1` merely forward it. NOTHING divides by `nE` or uses `nE - 1` (the two `nE - 1` in ChAQz/Qr are guarded by `hed (nE-1)` after `Nat.eq_zero_or_pos`).
`dv <= nb` is DERIVABLE from any iteration `i < dv * off m = n <= nb` (then `off m >= 1`), so it is not needed at all, even for `nE = 0` (no iteration, nothing to decode).
The EXPENSIVE part: `Sr2lnkrtTuTLEd` (with `hnE` field) is a field type of the big record `Sr2lnkrtTuNum` (TM1; ~30 consumer files), so priming the record is NOT viable.
DESIGN (a-minimal): new lemmas WP5ea (`sr2lnkrtTuBqS_meets'`, `sr2lnkrtTuInBq_meets'`), WP5eb (`sr2lnkrtTuTlEd_meets'`, `sr2lnkrtTuAsG4_ed'`), WP5ec (`sr2lnkrtTuAsTL_ed'` taking the record WITHOUT `hnE`); then
IN-PLACE patches by main (exact list in the WP5eb/WP5ec docstring / final report).

## nE = 0 AND numI = 0 (message from main): ONE uniform treatment
* Independence: `sr2lcEdges` depends on `inst.L` (indexed by `numR numJ` only), `π`, `F`; `numI` only enters `inst.T`, `inst.E`. So `numI = 0` does NOT force `nE = 0` and `nE = 0` does not force `numI = 0` (L may be nonempty with `numI = 0`; all `L` empty with `numI > 0`). Both degenerate cases (and both together) must be handled.
* Uniform method = "premise is only the guard of an empty iteration": every `1 <= nE` / `1 <= nI` / `1 <= dv` in the BqS-based stage chain is exactly `hdv : 1 <= dv` / `hdvn : dv <= nb` of `sr2lnkrtTuBqS_meets`, and both are DERIVABLE from an iteration `i < dv * off m`. `sr2lnkrtTuBqS_meets'` / `sr2lnkrtTuInBq_meets'` here drop BOTH, so for `dv = nI` (ChB1/B3/B9/B11/B13 stages: `hnI1 : 1 <= h.nI`, `hdvn : h.nI <= nb`) and `dv = 1, nb = nE` (edge stages) the guards disappear with no case split. Callers of the primed lemmas need only `n = dv * off m`, `n <= nb`, `off m <= nb`.
* STILL OPEN for numI = 0 (not mine): `hnI : 1 <= q.nIc` in TD6a/TD13a/TD15a (`sr2lnkrtTuAsTDQT_ok`, used only for `numJ+1 <= (numJ+1)*nIc` inside an omega address-bound block: check which conjunct; with `nIc = 0` the ST table has `stLen = 0` cells, `phA = stA`), and `hnI1 : 1 <= h.nI` in TD14b/ChB9/ChB11/ChBFront (the latter become unnecessary via the primed rule, but those files' statements have it as a hypothesis; copy+prime them).
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 4000000 in
/-- **A block-decoded table stage, `1 ≤ dv` and `dv ≤ nb` NOT assumed** (derived from an iteration `i < dv * off m`; legal for `n = 0`). -/
theorem sr2lnkrtTuBqS_meets' {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D K : ℕ}
    {e : Sr2lnkrexE} (hK : 3 ≤ K) (hvf : ℕ → ℕ)
    (hp : P[p]? = some (sr2lake3sStBody fp ((List.range K).map hvf).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE K e)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A n H PB t nb : ℕ}
    (off : ℕ → ℕ) (hmono : Monotone off) (h0 : off 0 = 0) {m dv : ℕ} (V : ℕ → ℕ → ℕ → ℕ)
    (hn : n = dv * off m) (hnb : n ≤ nb) (hm : off m ≤ nb)
    (h1 : hvf 1 = m) (h2 : hvf 2 = dv)
    (hAO : A + n ≤ PB ∨ PB + D ≤ A) (hAS : A + n ≤ lim.space)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE K e) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hHP : H + K ≤ PB) (hHA : H + K ≤ A ∨ A + n ≤ H)
    (hvW : ∀ s < K, ((hvf s : ℕ) : ℤ) ≤ lim.word)
    (hOffμ : ∀ c ≤ m, μ (hvf 0 + c) = (off c : ℤ)) (hOffB : hvf 0 + m < PB)
    (hOffH : hvf 0 + m < H ∨ H + K ≤ hvf 0) (hOffA : hvf 0 + m < A ∨ A + n ≤ hvf 0)
    (hW : ((lim.space + 16 * (2 * nb + m + 8) : ℕ) : ℤ) ≤ lim.word)
    (he : ∀ ν : ℕ → ℤ, (∀ s < K, ν (H + s) = (hvf s : ℤ)) →
      (∀ x, sr2lnkrtTuXzO PB D x → (x < H ∨ H + K ≤ x) → (x < A ∨ A + n ≤ x) → ν x = μ x) →
      ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, ∀ f < dv, ∀ xs,
      Sr2lnkrtTuBqEnv K H PB hvf f τ ρ xs → Sr2lnkrexG lim.word lim.space PB D ν e xs (V τ ρ f) t) :
    Meets lim P p d (sr2lake3sStArgs A n H PB ((List.range K).map hvf)) μ
      (sr2lnkrtTuKT K n (sr2lnkrtTuBqT K nb m t))
      (sr2lnkrtTuKPost PB D A n H ((List.range K).map hvf) (sr2lnkrtTuBqSVal off m dv V) μ) := by
  have hlen : ((List.range K).map hvf).length = K := by simp
  have hget : ∀ s < K, ((List.range K).map hvf).getD s 0 = hvf s := fun s hs => by
    simp [List.getD_eq_getElem?_getD, hs]
  have := sr2lnkrtTuK_meets (lim := lim) (P := P) (p := p) (d := d) (fp := fp) (q := q)
    (iDiv := iDiv) (iPow := iPow) (iLog := iLog) (D := D) (e := sr2lnkrtTuBqE K e)
    (hv := (List.range K).map hvf) hp hfp hq hdiv hpow hlog (μ := μ) (A := A) (n := n) (H := H)
    (PB := PB) (tq := sr2lnkrtTuBqT K nb m t) (sr2lnkrtTuBqSVal off m dv V) hAO hAS hD hsp hsw hd
    (by rw [hlen]; exact hHP) (by rw [hlen]; exact hHA) ?_
  · rw [hlen] at this; exact this
  intro i hi ν hν
  have hdvi : i < dv * off m := hn ▸ hi
  have hdv : 1 ≤ dv := by
    rcases Nat.eq_zero_or_pos dv with h0' | h0'
    · rw [h0'] at hdvi; omega
    · exact h0'
  have hdvn : dv ≤ nb := by
    have hpos : 0 < off m := by
      rcases Nat.eq_zero_or_pos (off m) with h0' | h0'
      · rw [h0'] at hdvi; omega
      · exact h0'
    have : dv ≤ dv * off m := Nat.le_mul_of_pos_right dv hpos
    omega
  have hhdr : ∀ s < K, ν (H + s) = (hvf s : ℤ) ∧ (hvf s : ℤ) ≤ lim.word := fun s hs => by
    refine ⟨?_, hvW s hs⟩
    have := hν.hd (s := s) (by rw [hlen]; exact hs)
    rwa [hget s hs] at this
  have hoff : ∀ c ≤ m, ν (hvf 0 + c) = (off c : ℤ) ∧ hvf 0 + c < PB := fun c hc => by
    refine ⟨?_, by omega⟩
    rw [hν.keep (by omega) ?_ ?_, hOffμ c hc]
    · rcases hOffH with h | h
      · left; omega
      · right; rw [hlen]; omega
    · rcases hOffA with h | h
      · left; omega
      · right; omega
  have hb := Sr2lnkrexG.sr2lnkrtTuBq_G (W := lim.word) (S := lim.space) (PB := PB) (D := D) (ν := ν)
    (hK := hK) (e := e) (H := H) (i := i) hvf off hmono h0 (m := m) (dv := dv) (n := nb) (t := t)
    V hdvi (by omega) hdv hdvn hm hHP (by omega) hhdr h1 h2 hoff hW
    (fun τ hτ ρ hρ f hf xs hxs => he ν (fun s hs => by
        have := hν.hd (s := s) (by rw [hlen]; exact hs)
        rwa [hget s hs] at this) (fun x hx hH hA => by
        refine hν.2.2 x hx ?_ (by rcases hA with h | h <;> [left; right] <;> omega)
        rw [hlen]; exact hH) τ hτ ρ hρ f hf xs hxs)
  exact hb

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuInBq_meets' {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {H A n offA m dv nb t : ℕ} {μ : ℕ → ℤ} {e : Sr2lnkrexE} {V : ℕ → ℕ → ℕ → ℕ} (off : ℕ → ℕ)
    (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ A ∧ A + n ≤ E) (hHA : H + sr2lnkrtTuLayK ≤ A ∨ A + n ≤ H)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h offA m dv).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK e)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hmono : Monotone off) (h0 : off 0 = 0)
    (hn : n = dv * off m) (hnb : n ≤ nb) (hm : off m ≤ nb)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK e) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h offA m dv s : ℕ) : ℤ) ≤ lim.word)
    (hOffμ : ∀ c ≤ m, μ (offA + c) = (off c : ℤ))
    (hOffr : B0 ≤ offA ∧ offA + m < E)
    (hOffH : offA + m < H ∨ H + sr2lnkrtTuLayK ≤ offA) (hOffA : offA + m < A ∨ A + n ≤ offA)
    (hW : ((lim.space + 16 * (2 * nb + m + 8) : ℕ) : ℤ) ≤ lim.word)
    (he : Sr2lnkrtTuBqSQ PB D A n H sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA m dv) μ m dv off
      fun ν τ ρ f xs => Sr2lnkrexG lim.word lim.space PB D ν e xs (V τ ρ f) t) :
    Meets lim P p d (sr2lake3sStArgs A n H PB (sr2lnkrtTuHvL h offA m dv)) μ
      (sr2lnkrtTuKT sr2lnkrtTuLayK n (sr2lnkrtTuBqT sr2lnkrtTuLayK nb m t))
      (sr2lnkrtTuKPost PB D A n H (sr2lnkrtTuHvL h offA m dv) (sr2lnkrtTuBqSVal off m dv V) μ) := by
  have hPB := C.EPB
  exact sr2lnkrtTuBqS_meets' (by decide) (sr2lnkrtTuHvf h offA m dv) hp hfp hq hdiv hpow hlog off hmono h0 V
    hn hnb hm rfl rfl (Or.inl (by omega)) (by omega) hD hsp hsw hd (by omega) hHA hvW hOffμ
    (by show offA + m < PB; omega) hOffH hOffA hW he

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the four-slot-prefix stage at the layout (`ModSr2LayNestedKindRamTuInPf`)

Prefix `sr2lnkrtTuInPf`. **`sr2lnkrtTuInPf_meets`**: `sr2lnkrtTuInBq_meets` for `sr2lnkrtTuPfE (rd s1) (rd s2) (rd s3) (rd s4)
body` (the stage shape of RCL, VOF, JOF).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuInPf_toBq {W : ℤ} {S PB D A n H m dv t M : ℕ} {h : Sr2lnkrtTuHv} {offA : ℕ}
    {μ : ℕ → ℤ} {off : ℕ → ℕ} {body : Sr2lnkrexE} {V : ℕ → ℕ → ℕ → ℕ}
    {s1 s2 s3 s4 T1 T2 T3 T4 : ℕ} (hs1 : s1 < sr2lnkrtTuLayK) (hs2 : s2 < sr2lnkrtTuLayK)
    (hs3 : s3 < sr2lnkrtTuLayK) (hs4 : s4 < sr2lnkrtTuLayK)
    (hv1 : sr2lnkrtTuHvf h offA m dv s1 = T1) (hv2 : sr2lnkrtTuHvf h offA m dv s2 = T2)
    (hv3 : sr2lnkrtTuHvf h offA m dv s3 = T3) (hv4 : sr2lnkrtTuHvf h offA m dv s4 = T4)
    (hMW : (M : ℤ) ≤ W) (xv κv bv lv : ℕ → ℕ)
    (c1 : Sr2lnkrtTuInCol W S PB D A n H sr2lnkrtTuLayK m μ T1 xv M)
    (c2 : Sr2lnkrtTuInCol W S PB D A n H sr2lnkrtTuLayK m μ T2 κv M)
    (c3 : Sr2lnkrtTuInCol W S PB D A n H sr2lnkrtTuLayK m μ T3 bv M)
    (c4 : Sr2lnkrtTuInCol W S PB D A n H sr2lnkrtTuLayK m μ T4 lv M)
    (hb : Sr2lnkrtTuPfQ PB D A n H sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA m dv) μ m dv off
      (fun τ => [xv τ, κv τ, bv τ, lv τ])
      fun ν τ ρ f env => Sr2lnkrexG W S PB D ν body env (V τ ρ f) t) :
    Sr2lnkrtTuBqSQ PB D A n H sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA m dv) μ m dv off
      fun ν τ ρ f xs => Sr2lnkrexG W S PB D ν
        (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK s1) (sr2lnkrtTuInRdE sr2lnkrtTuLayK s2)
          (sr2lnkrtTuInRdE sr2lnkrtTuLayK s3) (sr2lnkrtTuInRdE sr2lnkrtTuLayK s4) body) xs (V τ ρ f)
        (130 + (130 + (130 + (130 + t + 15) + 15) + 15) + 15) :=
  sr2lnkrtTuPfQ_toBq xv κv bv lv
    (sr2lnkrtTuInRd_col0 hs1 hv1 c1.hTS c1.hTr c1.hμ c1.hyW hMW c1.hM)
    (sr2lnkrtTuInRd_col hs2 hv2 (fun τ => [xv τ]) c2.hTS c2.hTr c2.hμ c2.hyW hMW c2.hM)
    (sr2lnkrtTuInRd_col hs3 hv3 (fun τ => [xv τ, κv τ]) c3.hTS c3.hTr c3.hμ c3.hyW hMW c3.hM)
    (sr2lnkrtTuInRd_col hs4 hv4 (fun τ => [xv τ, κv τ, bv τ]) c4.hTS c4.hTr c4.hμ c4.hyW hMW c4.hM)
    hb

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuInPf_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {H A n offA m dv nb t M : ℕ} {μ : ℕ → ℤ} {body : Sr2lnkrexE} {V : ℕ → ℕ → ℕ → ℕ}
    (off : ℕ → ℕ)
    (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ A ∧ A + n ≤ E) (hHA : H + sr2lnkrtTuLayK ≤ A ∨ A + n ≤ H)
    {s1 s2 s3 s4 T1 T2 T3 T4 : ℕ} (hs1 : s1 < sr2lnkrtTuLayK) (hs2 : s2 < sr2lnkrtTuLayK)
    (hs3 : s3 < sr2lnkrtTuLayK) (hs4 : s4 < sr2lnkrtTuLayK)
    (hv1 : sr2lnkrtTuHvf h offA m dv s1 = T1) (hv2 : sr2lnkrtTuHvf h offA m dv s2 = T2)
    (hv3 : sr2lnkrtTuHvf h offA m dv s3 = T3) (hv4 : sr2lnkrtTuHvf h offA m dv s4 = T4)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h offA m dv).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK s1) (sr2lnkrtTuInRdE sr2lnkrtTuLayK s2)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK s3) (sr2lnkrtTuInRdE sr2lnkrtTuLayK s4) body))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hmono : Monotone off) (h0 : off 0 = 0)
    (hn : n = dv * off m) (hnb : n ≤ nb) (hdv : 1 ≤ dv) (hdvn : dv ≤ nb) (hm : off m ≤ nb)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK s1) (sr2lnkrtTuInRdE sr2lnkrtTuLayK s2)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK s3) (sr2lnkrtTuInRdE sr2lnkrtTuLayK s4) body)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h offA m dv s : ℕ) : ℤ) ≤ lim.word)
    (hOffμ : ∀ c ≤ m, μ (offA + c) = (off c : ℤ))
    (hOffr : B0 ≤ offA ∧ offA + m < E)
    (hOffH : offA + m < H ∨ H + sr2lnkrtTuLayK ≤ offA) (hOffA : offA + m < A ∨ A + n ≤ offA)
    (hW : ((lim.space + 16 * (2 * nb + m + 8) : ℕ) : ℤ) ≤ lim.word)
    {xv κv bv lv : ℕ → ℕ} (hMW : (M : ℤ) ≤ lim.word)
    (c1 : Sr2lnkrtTuInCol lim.word lim.space PB D A n H sr2lnkrtTuLayK m μ T1 xv M)
    (c2 : Sr2lnkrtTuInCol lim.word lim.space PB D A n H sr2lnkrtTuLayK m μ T2 κv M)
    (c3 : Sr2lnkrtTuInCol lim.word lim.space PB D A n H sr2lnkrtTuLayK m μ T3 bv M)
    (c4 : Sr2lnkrtTuInCol lim.word lim.space PB D A n H sr2lnkrtTuLayK m μ T4 lv M)
    (hb : Sr2lnkrtTuPfQ PB D A n H sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA m dv) μ m dv off
      (fun τ => [xv τ, κv τ, bv τ, lv τ])
      fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν body env (V τ ρ f) t) :
    Meets lim P p d (sr2lake3sStArgs A n H PB (sr2lnkrtTuHvL h offA m dv)) μ
      (sr2lnkrtTuKT sr2lnkrtTuLayK n (sr2lnkrtTuBqT sr2lnkrtTuLayK nb m
        (130 + (130 + (130 + (130 + t + 15) + 15) + 15) + 15)))
      (sr2lnkrtTuKPost PB D A n H (sr2lnkrtTuHvL h offA m dv) (sr2lnkrtTuBqSVal off m dv V) μ) :=
  sr2lnkrtTuInBq_meets C off hH hAr hHA hp hfp hq hdiv hpow hlog hmono h0 hn hnb hdv hdvn hm hD hsp hsw hd
    hvW hOffμ hOffr hOffH hOffA hW
    (sr2lnkrtTuInPf_toBq hs1 hs2 hs3 hs4 hv1 hv2 hv3 hv4 hMW xv κv bv lv c1 c2 c3 c4 hb)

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
# WP5h: remove `hnI1 : 1 <= h.nI` from the BqS-based chain (`ModSr2LayNestedKindRamTuAsWP5ha`)

Prefix `sr2lnkrtTuAsWP5h`. Agent WP5h, 2026-12-24.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 4000000 in
/-- **A block-decoded table stage, `1 ≤ dv` and `dv ≤ nb` NOT assumed** (derived from an iteration `i < dv * off m`; legal for `n = 0`). -/
theorem sr2lnkrtTuAsWP5hBqS_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D K : ℕ}
    {e : Sr2lnkrexE} (hK : 3 ≤ K) (hvf : ℕ → ℕ)
    (hp : P[p]? = some (sr2lake3sStBody fp ((List.range K).map hvf).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE K e)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A n H PB t nb : ℕ}
    (off : ℕ → ℕ) (hmono : Monotone off) (h0 : off 0 = 0) {m dv : ℕ} (V : ℕ → ℕ → ℕ → ℕ)
    (hn : n = dv * off m) (hnb : n ≤ nb)
    (h1 : hvf 1 = m) (h2 : hvf 2 = dv)
    (hAO : A + n ≤ PB ∨ PB + D ≤ A) (hAS : A + n ≤ lim.space)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE K e) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hHP : H + K ≤ PB) (hHA : H + K ≤ A ∨ A + n ≤ H)
    (hvW : ∀ s < K, ((hvf s : ℕ) : ℤ) ≤ lim.word)
    (hOffμ : ∀ c ≤ m, μ (hvf 0 + c) = (off c : ℤ)) (hOffB : hvf 0 + m < PB)
    (hOffH : hvf 0 + m < H ∨ H + K ≤ hvf 0) (hOffA : hvf 0 + m < A ∨ A + n ≤ hvf 0)
    (hW : ((lim.space + 16 * (2 * nb + m + 8) : ℕ) : ℤ) ≤ lim.word)
    (he : ∀ ν : ℕ → ℤ, (∀ s < K, ν (H + s) = (hvf s : ℤ)) →
      (∀ x, sr2lnkrtTuXzO PB D x → (x < H ∨ H + K ≤ x) → (x < A ∨ A + n ≤ x) → ν x = μ x) →
      ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, ∀ f < dv, ∀ xs,
      Sr2lnkrtTuBqEnv K H PB hvf f τ ρ xs → Sr2lnkrexG lim.word lim.space PB D ν e xs (V τ ρ f) t) :
    Meets lim P p d (sr2lake3sStArgs A n H PB ((List.range K).map hvf)) μ
      (sr2lnkrtTuKT K n (sr2lnkrtTuBqT K nb m t))
      (sr2lnkrtTuKPost PB D A n H ((List.range K).map hvf) (sr2lnkrtTuBqSVal off m dv V) μ) := by
  have hlen : ((List.range K).map hvf).length = K := by simp
  have hget : ∀ s < K, ((List.range K).map hvf).getD s 0 = hvf s := fun s hs => by
    simp [List.getD_eq_getElem?_getD, hs]
  have := sr2lnkrtTuK_meets (lim := lim) (P := P) (p := p) (d := d) (fp := fp) (q := q)
    (iDiv := iDiv) (iPow := iPow) (iLog := iLog) (D := D) (e := sr2lnkrtTuBqE K e)
    (hv := (List.range K).map hvf) hp hfp hq hdiv hpow hlog (μ := μ) (A := A) (n := n) (H := H)
    (PB := PB) (tq := sr2lnkrtTuBqT K nb m t) (sr2lnkrtTuBqSVal off m dv V) hAO hAS hD hsp hsw hd
    (by rw [hlen]; exact hHP) (by rw [hlen]; exact hHA) ?_
  · rw [hlen] at this; exact this
  intro i hi ν hν
  have hdvi : i < dv * off m := hn ▸ hi
  have hdv : 1 ≤ dv := by
    rcases Nat.eq_zero_or_pos dv with h0' | h0'
    · rw [h0'] at hdvi; omega
    · exact h0'
  have hdvn : dv ≤ nb := by
    have hpos : 0 < off m := by
      rcases Nat.eq_zero_or_pos (off m) with h0' | h0'
      · rw [h0'] at hdvi; omega
      · exact h0'
    have : dv ≤ dv * off m := Nat.le_mul_of_pos_right dv hpos
    omega
  have hm : off m ≤ nb := by
    have hpos : 0 < off m := by
      rcases Nat.eq_zero_or_pos (off m) with h0' | h0'
      · rw [h0'] at hdvi; omega
      · exact h0'
    have : off m ≤ dv * off m := Nat.le_mul_of_pos_left _ hdv
    omega
  have hhdr : ∀ s < K, ν (H + s) = (hvf s : ℤ) ∧ (hvf s : ℤ) ≤ lim.word := fun s hs => by
    refine ⟨?_, hvW s hs⟩
    have := hν.hd (s := s) (by rw [hlen]; exact hs)
    rwa [hget s hs] at this
  have hoff : ∀ c ≤ m, ν (hvf 0 + c) = (off c : ℤ) ∧ hvf 0 + c < PB := fun c hc => by
    refine ⟨?_, by omega⟩
    rw [hν.keep (by omega) ?_ ?_, hOffμ c hc]
    · rcases hOffH with h | h
      · left; omega
      · right; rw [hlen]; omega
    · rcases hOffA with h | h
      · left; omega
      · right; omega
  have hb := Sr2lnkrexG.sr2lnkrtTuBq_G (W := lim.word) (S := lim.space) (PB := PB) (D := D) (ν := ν)
    (hK := hK) (e := e) (H := H) (i := i) hvf off hmono h0 (m := m) (dv := dv) (n := nb) (t := t)
    V hdvi (by omega) hdv hdvn hm hHP (by omega) hhdr h1 h2 hoff hW
    (fun τ hτ ρ hρ f hf xs hxs => he ν (fun s hs => by
        have := hν.hd (s := s) (by rw [hlen]; exact hs)
        rwa [hget s hs] at this) (fun x hx hH hA => by
        refine hν.2.2 x hx ?_ (by rcases hA with h | h <;> [left; right] <;> omega)
        rw [hlen]; exact hH) τ hτ ρ hρ f hf xs hxs)
  exact hb

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAsWP5hInBq_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {H A n offA m dv nb t : ℕ} {μ : ℕ → ℤ} {e : Sr2lnkrexE} {V : ℕ → ℕ → ℕ → ℕ} (off : ℕ → ℕ)
    (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ A ∧ A + n ≤ E) (hHA : H + sr2lnkrtTuLayK ≤ A ∨ A + n ≤ H)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h offA m dv).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK e)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hmono : Monotone off) (h0 : off 0 = 0)
    (hn : n = dv * off m) (hnb : n ≤ nb)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK e) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h offA m dv s : ℕ) : ℤ) ≤ lim.word)
    (hOffμ : ∀ c ≤ m, μ (offA + c) = (off c : ℤ))
    (hOffr : B0 ≤ offA ∧ offA + m < E)
    (hOffH : offA + m < H ∨ H + sr2lnkrtTuLayK ≤ offA) (hOffA : offA + m < A ∨ A + n ≤ offA)
    (hW : ((lim.space + 16 * (2 * nb + m + 8) : ℕ) : ℤ) ≤ lim.word)
    (he : Sr2lnkrtTuBqSQ PB D A n H sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA m dv) μ m dv off
      fun ν τ ρ f xs => Sr2lnkrexG lim.word lim.space PB D ν e xs (V τ ρ f) t) :
    Meets lim P p d (sr2lake3sStArgs A n H PB (sr2lnkrtTuHvL h offA m dv)) μ
      (sr2lnkrtTuKT sr2lnkrtTuLayK n (sr2lnkrtTuBqT sr2lnkrtTuLayK nb m t))
      (sr2lnkrtTuKPost PB D A n H (sr2lnkrtTuHvL h offA m dv) (sr2lnkrtTuBqSVal off m dv V) μ) := by
  have hPB := C.EPB
  exact sr2lnkrtTuAsWP5hBqS_meets (by decide) (sr2lnkrtTuHvf h offA m dv) hp hfp hq hdiv hpow hlog off hmono h0 V
    hn hnb rfl rfl (Or.inl (by omega)) (by omega) hD hsp hsw hd (by omega) hHA hvW hOffμ
    (by show offA + m < PB; omega) hOffH hOffA hW he

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAsWP5hInPf_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {H A n offA m dv nb t M : ℕ} {μ : ℕ → ℤ} {body : Sr2lnkrexE} {V : ℕ → ℕ → ℕ → ℕ}
    (off : ℕ → ℕ)
    (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ A ∧ A + n ≤ E) (hHA : H + sr2lnkrtTuLayK ≤ A ∨ A + n ≤ H)
    {s1 s2 s3 s4 T1 T2 T3 T4 : ℕ} (hs1 : s1 < sr2lnkrtTuLayK) (hs2 : s2 < sr2lnkrtTuLayK)
    (hs3 : s3 < sr2lnkrtTuLayK) (hs4 : s4 < sr2lnkrtTuLayK)
    (hv1 : sr2lnkrtTuHvf h offA m dv s1 = T1) (hv2 : sr2lnkrtTuHvf h offA m dv s2 = T2)
    (hv3 : sr2lnkrtTuHvf h offA m dv s3 = T3) (hv4 : sr2lnkrtTuHvf h offA m dv s4 = T4)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h offA m dv).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK s1) (sr2lnkrtTuInRdE sr2lnkrtTuLayK s2)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK s3) (sr2lnkrtTuInRdE sr2lnkrtTuLayK s4) body))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hmono : Monotone off) (h0 : off 0 = 0)
    (hn : n = dv * off m) (hnb : n ≤ nb)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK s1) (sr2lnkrtTuInRdE sr2lnkrtTuLayK s2)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK s3) (sr2lnkrtTuInRdE sr2lnkrtTuLayK s4) body)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h offA m dv s : ℕ) : ℤ) ≤ lim.word)
    (hOffμ : ∀ c ≤ m, μ (offA + c) = (off c : ℤ))
    (hOffr : B0 ≤ offA ∧ offA + m < E)
    (hOffH : offA + m < H ∨ H + sr2lnkrtTuLayK ≤ offA) (hOffA : offA + m < A ∨ A + n ≤ offA)
    (hW : ((lim.space + 16 * (2 * nb + m + 8) : ℕ) : ℤ) ≤ lim.word)
    {xv κv bv lv : ℕ → ℕ} (hMW : (M : ℤ) ≤ lim.word)
    (c1 : Sr2lnkrtTuInCol lim.word lim.space PB D A n H sr2lnkrtTuLayK m μ T1 xv M)
    (c2 : Sr2lnkrtTuInCol lim.word lim.space PB D A n H sr2lnkrtTuLayK m μ T2 κv M)
    (c3 : Sr2lnkrtTuInCol lim.word lim.space PB D A n H sr2lnkrtTuLayK m μ T3 bv M)
    (c4 : Sr2lnkrtTuInCol lim.word lim.space PB D A n H sr2lnkrtTuLayK m μ T4 lv M)
    (hb : Sr2lnkrtTuPfQ PB D A n H sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA m dv) μ m dv off
      (fun τ => [xv τ, κv τ, bv τ, lv τ])
      fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν body env (V τ ρ f) t) :
    Meets lim P p d (sr2lake3sStArgs A n H PB (sr2lnkrtTuHvL h offA m dv)) μ
      (sr2lnkrtTuKT sr2lnkrtTuLayK n (sr2lnkrtTuBqT sr2lnkrtTuLayK nb m
        (130 + (130 + (130 + (130 + t + 15) + 15) + 15) + 15)))
      (sr2lnkrtTuKPost PB D A n H (sr2lnkrtTuHvL h offA m dv) (sr2lnkrtTuBqSVal off m dv V) μ) :=
  sr2lnkrtTuAsWP5hInBq_meets C off hH hAr hHA hp hfp hq hdiv hpow hlog hmono h0 hn hnb hD hsp hsw hd
    hvW hOffμ hOffr hOffH hOffA hW
    (sr2lnkrtTuInPf_toBq hs1 hs2 hs3 hs4 hv1 hv2 hv3 hv4 hMW xv κv bv lv c1 c2 c3 c4 hb)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: RCL and VOF stage instances (`ModSr2LayNestedKindRamTuChB1`)

Prefix `sr2lnkrtTuChB`. Generic. The receiving tag word of label `g` is
`rt = b * MKT[κ * nI + g] + (1 - b) * Lam[x]` (inside tuples the tag word is the tuple's own tag `a = lam (tagIx a)`;
`Lam` is the tag-word table `Sr2lnkrtEdEnLam`, a constant list of the program).
-/

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG







/-- The VOF body: `if row < numR then row + 1 else 0`. -/
def sr2lnkrtTuChBVofE (row : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lnkrtTuRcVofE row (.v (3 + sr2lnkrtTuSlnR))



set_option maxHeartbeats 4000000 in
/-- **The VOF stage at the layout.** -/
theorem sr2lnkrtTuChBVof_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {H A n offA m dv nb M : ℕ} {μ : ℕ → ℤ} {row : Sr2lnkrexE} {tw : ℕ}
    (rv : ℕ → ℕ → ℕ → ℕ) (off : ℕ → ℕ)
    (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ A ∧ A + n ≤ E) (hHA : H + sr2lnkrtTuLayK ≤ A ∨ A + n ≤ H)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h offA m dv).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuChBVofE row)))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hmono : Monotone off) (h0 : off 0 = 0)
    (hn : n = dv * off m) (hnb : n ≤ nb)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuChBVofE row))) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h offA m dv s : ℕ) : ℤ) ≤ lim.word)
    (hOffμ : ∀ c ≤ m, μ (offA + c) = (off c : ℤ))
    (hOffr : B0 ≤ offA ∧ offA + m < E)
    (hOffH : offA + m < H ∨ H + sr2lnkrtTuLayK ≤ offA) (hOffA : offA + m < A ∨ A + n ≤ offA)
    (hW : ((lim.space + 16 * (2 * nb + m + 8) : ℕ) : ℤ) ≤ lim.word)
    {xv κv bv lv : ℕ → ℕ} (hMW : (M : ℤ) ≤ lim.word)
    (c1 : Sr2lnkrtTuInCol lim.word lim.space PB D A n H sr2lnkrtTuLayK m μ h.Cx xv M)
    (c2 : Sr2lnkrtTuInCol lim.word lim.space PB D A n H sr2lnkrtTuLayK m μ h.Ck κv M)
    (c3 : Sr2lnkrtTuInCol lim.word lim.space PB D A n H sr2lnkrtTuLayK m μ h.Cb bv M)
    (c4 : Sr2lnkrtTuInCol lim.word lim.space PB D A n H sr2lnkrtTuLayK m μ h.Cl lv M)
    (hw : Sr2lnkrtTuPfQ PB D A n H sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA m dv) μ m dv off
      (fun τ => [xv τ, κv τ, bv τ, lv τ])
      fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν row env (rv τ ρ f) tw)
    (h1 : ∀ τ ρ f, ((rv τ ρ f + 1 : ℕ) : ℤ) ≤ lim.word) (hW1 : (1 : ℤ) ≤ lim.word) :
    Meets lim P p d (sr2lake3sStArgs A n H PB (sr2lnkrtTuHvL h offA m dv)) μ
      (sr2lnkrtTuKT sr2lnkrtTuLayK n (sr2lnkrtTuBqT sr2lnkrtTuLayK nb m
        (130 + (130 + (130 + (130 + (tw + 15 + 12 + max (tw + 10 + 20) 10) + 15) + 15) + 15) + 15)))
      (sr2lnkrtTuKPost PB D A n H (sr2lnkrtTuHvL h offA m dv) (sr2lnkrtTuBqSVal off m dv
        fun τ ρ f => if rv τ ρ f < h.nR then rv τ ρ f + 1 else 0) μ) := by
  have hpa := sr2lnkrtTuRwG_hdrP (W := lim.word) (S := lim.space) (PB := PB) (D := D) (A := A) (n := n) (H := H)
    (K := sr2lnkrtTuLayK) (hvf := sr2lnkrtTuHvf h offA m dv) (μ := μ) (off := off) (mb := m) (dv := dv)
    (pf := fun τ => [xv τ, κv τ, bv τ, lv τ]) (s := sr2lnkrtTuSlnR) (by decide) (hvW _ (by decide))
  have hb := sr2lnkrtTuRcG_vof (nr := h.nR) hw hpa h1 hW1
  exact sr2lnkrtTuAsWP5hInPf_meets C off hH hAr hHA (s1 := sr2lnkrtTuSlCx) (s2 := sr2lnkrtTuSlCk)
    (s3 := sr2lnkrtTuSlCb) (s4 := sr2lnkrtTuSlCl) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl hp hfp hq hdiv hpow hlog hmono h0 hn hnb hD hsp hsw hd hvW hOffμ hOffr hOffH hOffA hW
    hMW c1 c2 c3 c4 hb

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

open Sr2lnkrexE

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

set_option maxHeartbeats 4000000 in
/-- **`DecF` of a block.** -/
theorem sr2lnkrtTuAsB_dF {Tab Meta : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W) (hSM : S ≤ M)
    {ℓ lFR lDW lnT lnF lnB lx lκ lβ lg : ℕ} (hℓ : env.length = ℓ)
    {FR DW nT nF nB x κ β g w0 dI dP : ℕ}
    (vFR : lFR < ℓ ∧ env.getD lFR 0 = FR) (vDW : lDW < ℓ ∧ env.getD lDW 0 = DW)
    (vnT : lnT < ℓ ∧ env.getD lnT 0 = nT) (vnF : lnF < ℓ ∧ env.getD lnF 0 = nF)
    (vnB : lnB < ℓ ∧ env.getD lnB 0 = nB) (vx : lx < ℓ ∧ env.getD lx 0 = x)
    (vκ : lκ < ℓ ∧ env.getD lκ 0 = κ) (vβ : lβ < ℓ ∧ env.getD lβ 0 = β)
    (vg : lg < ℓ ∧ env.getD lg 0 = g) (hJ : 6 * g + 3 < J)
    (hFR : (FR + (nB * nT + (β * nF + κ)) < PB ∧ FR + (β * nT + x) < PB) ∨ PB + D ≤ FR)
    (hDW : DW + 3 * β + 3 ≤ PB ∨ PB + D ≤ DW)
    (hSP : FR + (nB * nT + (β * nF + κ)) < S) (hSW : DW + 3 * β < S)
    (hSI : FR + (β * nT + x) < S)
    (hw0 : ν (DW + 3 * β) = w0) (hdP : ν (FR + (nB * nT + (β * nF + κ))) = dP)
    (hdI : ν (FR + (β * nT + x)) = dI) (hw0W : w0 ≤ Wm) (hdPD : dP ≤ Dm) (hdID : dI ≤ Dm)
    (hV1 : FR + (nT + nF + nB + x + κ + β) ≤ M) (hV2 : DW + (nT + nF + nB + x + κ + β) ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdXDF Tab Meta ℓ lFR lDW lnT lnF lnB lx lκ lβ lg) env
      (sr2lnkrtEdXTEv Tab Meta (6 * g + 2) dI (sr2lnkrtEdXTEv Tab Meta (6 * g + 3) dP w0))
      (sr2lnkrtEdXDFT (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)) := by
  subst hℓ
  have hWm := HT.WmM (j := 6 * g + 3) hJ
  have hDm : Dm ≤ M := by have := HT.bd _ hJ; omega
  have hgM : 6 * g + 3 ≤ M := by have := HT.bd _ hJ; omega
  have h48 : 32 ≤ M := by have := HT.bd _ hJ; omega
  -- level 0: the section `6g + 3`
  have g3 : Sr2lnkrexG W S PB D ν (.add (.mul (.c 6) (.v lg)) (.c 3)) env (6 * g + 3) 75 :=
    (add (mul (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 6) hMW (by omega)) (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vg (by omega))
      (le_trans (by exact_mod_cast (show 6 * g ≤ M by omega)) hMW))
      (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 3) hMW (by omega))
      (le_trans (by exact_mod_cast hgM) hMW)).mono (by omega)
  -- level 1: `dφ`
  have hP : ∀ e : List ℕ, (∀ k y, k < env.length → env.getD k 0 = y → k < e.length ∧ e.getD k 0 = y) →
      Sr2lnkrexG W S PB D ν
      (.ld (.add (.v lFR) (.add (.mul (.v lnB) (.v lnT)) (.add (.mul (.v lβ) (.v lnF)) (.v lκ))))) e dP 205 := by
    intro e he
    have a1 := mul (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vβ.1 vβ.2) (by omega))
      (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vnF.1 vnF.2) (by omega))
      (le_trans (by exact_mod_cast (show β * nF ≤ M by omega)) hMW)
    have a2 := add a1 (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vκ.1 vκ.2) (by omega))
      (le_trans (by exact_mod_cast (show β * nF + κ ≤ M by omega)) hMW)
    have a3 := mul (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vnB.1 vnB.2) (by omega))
      (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vnT.1 vnT.2) (by omega))
      (le_trans (by exact_mod_cast (show nB * nT ≤ M by omega)) hMW)
    have a4 := add a3 a2 (le_trans (by exact_mod_cast
      (show nB * nT + (β * nF + κ) ≤ M by omega)) hMW)
    have a5 := add (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vFR.1 vFR.2) (by omega)) a4
      (le_trans (by exact_mod_cast (show FR + (nB * nT + (β * nF + κ)) ≤ M by omega)) hMW)
    exact (ldv a5 hSP (hFR.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hdP (le_trans (by exact_mod_cast hdPD.trans hDm) hMW)).mono
      (by omega)
  have hW0 : ∀ e : List ℕ, (∀ k y, k < env.length → env.getD k 0 = y → k < e.length ∧ e.getD k 0 = y) →
      Sr2lnkrexG W S PB D ν (.ld (.add (.v lDW) (.mul (.c 3) (.v lβ)))) e w0 95 := by
    intro e he
    have a1 := mul (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 3) hMW (by omega)) (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vβ.1 vβ.2) (by omega))
      (le_trans (by exact_mod_cast (show 3 * β ≤ M by omega)) hMW)
    have a2 := add (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vDW.1 vDW.2) (by omega)) a1
      (le_trans (by exact_mod_cast (show DW + 3 * β ≤ M by omega)) hMW)
    exact (ldv a2 hSW (hDW.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hw0 (le_trans (by exact_mod_cast hw0W.trans hWm) hMW)).mono
      (by omega)
  have hI : ∀ e : List ℕ, (∀ k y, k < env.length → env.getD k 0 = y → k < e.length ∧ e.getD k 0 = y) →
      Sr2lnkrexG W S PB D ν (.ld (.add (.v lFR) (.add (.mul (.v lβ) (.v lnT)) (.v lx)))) e dI 135 := by
    intro e he
    have a1 := mul (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vβ.1 vβ.2) (by omega))
      (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vnT.1 vnT.2) (by omega))
      (le_trans (by exact_mod_cast (show β * nT ≤ M by omega)) hMW)
    have a2 := add a1 (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vx.1 vx.2) (by omega))
      (le_trans (by exact_mod_cast (show β * nT + x ≤ M by omega)) hMW)
    have a3 := add (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vFR.1 vFR.2) (by omega)) a2
      (le_trans (by exact_mod_cast (show FR + (β * nT + x) ≤ M by omega)) hMW)
    exact (ldv a3 hSI (hFR.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hdI (le_trans (by exact_mod_cast hdID.trans hDm) hMW)).mono
      (by omega)
  have hsec : ∀ e : List ℕ, (∀ k y, k < env.length → env.getD k 0 = y → k < e.length ∧ e.getD k 0 = y) →
      ∀ k ≤ 3, Sr2lnkrexG W S PB D ν (.add (.mul (.c 6) (.v lg)) (.c k)) e (6 * g + k) 75 := by
    intro e he k hk
    exact (add (mul (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 6) hMW (by omega)) (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vg.1 vg.2) (by omega))
      (le_trans (by exact_mod_cast (show 6 * g ≤ M by omega)) hMW))
      (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := k) hMW (by omega))
      (le_trans (by exact_mod_cast (show 6 * g + k ≤ M by omega)) hMW)).mono (by omega)
  -- the environments
  set u := sr2lnkrtEdXTEv Tab Meta (6 * g + 3) dP w0 with hu
  set e1 := env ++ [6 * g + 3]
  set e2 := e1 ++ [dP]
  set e3 := e2 ++ [w0]
  set e4 := e3 ++ [u]
  set e5 := e4 ++ [6 * g + 2]
  have l1 : e1.length = env.length + 1 := by simp [e1]
  have l2 : e2.length = env.length + 2 := by simp [e2, l1]
  have l3 : e3.length = env.length + 3 := by simp [e3, l2]
  have l4 : e4.length = env.length + 4 := by simp [e4, l3]
  have l5 : e5.length = env.length + 5 := by simp [e5, l4]
  have ext : ∀ (e : List ℕ) (xs : List ℕ), (∀ k y, k < env.length → env.getD k 0 = y →
      k < e.length ∧ e.getD k 0 = y) → ∀ k y, k < env.length → env.getD k 0 = y →
      k < (e ++ xs).length ∧ (e ++ xs).getD k 0 = y := fun e xs he k y hk hy =>
    sr2lnkrtEdX_gl xs (he k y hk hy).1 (he k y hk hy).2
  have h0 : ∀ k y, k < env.length → env.getD k 0 = y → k < env.length ∧ env.getD k 0 = y :=
    fun _ _ hk hy => ⟨hk, hy⟩
  have h1 := ext env [6 * g + 3] h0
  have h2 := ext e1 [dP] h1
  have h3 := ext e2 [w0] h2
  have h4 := ext e3 [u] h3
  have h5 := ext e4 [6 * g + 2] h4
  -- the inner lookup at `e3`
  have p0 : env.length < e3.length ∧ e3.getD env.length 0 = 6 * g + 3 :=
    sr2lnkrtEdX_gl [w0] (sr2lnkrtEdX_gl [dP] (sr2lnkrtEdX_glast env _).1 (sr2lnkrtEdX_glast env _).2).1
      (sr2lnkrtEdX_gl [dP] (sr2lnkrtEdX_glast env _).1 (sr2lnkrtEdX_glast env _).2).2
  have p1 : env.length + 1 < e3.length ∧ e3.getD (env.length + 1) 0 = dP := by
    have := sr2lnkrtEdX_gl [w0] (sr2lnkrtEdX_glast e1 dP).1 (sr2lnkrtEdX_glast e1 dP).2
    rwa [l1] at this
  have p2 : env.length + 2 < e3.length ∧ e3.getD (env.length + 2) 0 = w0 := by
    have := sr2lnkrtEdX_glast e2 w0; rwa [l2] at this
  have t1 := sr2lnkrtEdX_teB (S := S) (PB := PB) (D := D) (ν := ν) HT hMW l3 (by omega) (by omega) (by omega) p0.2 p1.2 p2.2 hJ hdPD hw0W
  -- the outer lookup at `e5 ++ [dI]`
  set e6 := e5 ++ [dI]
  have l6 : e6.length = env.length + 6 := by simp [e6, l5]
  have q4 : env.length + 4 < e6.length ∧ e6.getD (env.length + 4) 0 = 6 * g + 2 := by
    have := sr2lnkrtEdX_gl [dI] (sr2lnkrtEdX_glast e4 (6 * g + 2)).1 (sr2lnkrtEdX_glast e4 _).2
    rwa [l4] at this
  have q5 : env.length + 5 < e6.length ∧ e6.getD (env.length + 5) 0 = dI := by
    have := sr2lnkrtEdX_glast e5 dI; rwa [l5] at this
  have q3 : env.length + 3 < e6.length ∧ e6.getD (env.length + 3) 0 = u := by
    have h1 := sr2lnkrtEdX_glast e3 u
    have h2 := sr2lnkrtEdX_gl [6 * g + 2] h1.1 h1.2
    have h3 := sr2lnkrtEdX_gl [dI] h2.1 h2.2
    rw [l3] at h3; exact h3
  have t2 := sr2lnkrtEdX_teB (S := S) (PB := PB) (D := D) (ν := ν) HT hMW l6 (by omega) (by omega) (by omega) q4.2 q5.2 q3.2
    (by omega : 6 * g + 2 < J) hdID (sr2lnkrtEdX_tev_le HT _ _ _)
  have all := lett (hsec env h0 3 le_rfl) (lett (hP e1 h1) (lett (hW0 e2 h2) (lett t1
    (lett (hsec e4 h4 2 (by omega)) (lett (hI e5 h5) t2)))))
  refine all.mono ?_
  unfold sr2lnkrtEdXDFT
  omega

set_option maxHeartbeats 4000000 in
/-- **The row field** at a flat index. -/
theorem sr2lnkrtTuAsB_fR {Tab Meta : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W) (hSM : S ≤ M)
    {FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks)
    {FR DW nT nF nB : ℕ} {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ}
    (B : Sr2lnkrtEdXBk S PB D ν FR DW nT nF nB wd dg Wm Dm) (hnB : nB = t * Λ.G * Kc)
    (hJ : 6 * Λ.G ≤ J)
    {ℓ lFR lDW lnT lnF lnB lx lκ : ℕ} (hℓ : env.length = ℓ + 1) {x κ i X wm : ℕ}
    (vFR : lFR < ℓ ∧ env.getD lFR 0 = FR) (vDW : lDW < ℓ ∧ env.getD lDW 0 = DW)
    (vnT : lnT < ℓ ∧ env.getD lnT 0 = nT) (vnF : lnF < ℓ ∧ env.getD lnF 0 = nF)
    (vnB : lnB < ℓ ∧ env.getD lnB 0 = nB) (vx : lx < ℓ ∧ env.getD lx 0 = x)
    (vκ : lκ < ℓ ∧ env.getD lκ 0 = κ) (vi : env.getD ℓ 0 = i) (hi : i < nB * 2)
    (hx : x < nT) (hκ : κ < nF) (hFT : FT.nk = 2) (hxX : x ≤ X) (hwl : ∀ y ∈ FT.wl, y ≤ wm)
    (hWD : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * FT.nk) Kc Λ.G FT.nk FT.wl.length wm +
      t * Λ.G * Kc * FT.nk + t * Λ.G * Kc + t * Λ.G + t + (FT.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ)
        ≤ W)
    (hdD : ∀ j, incSplitDigit (FT.bs Λ t Kc ks) x j ≤ Dm)
    (hV1 : FR + (nT + nF + nB + x + κ + 2 * nB + Kc + Λ.G) ≤ M) (hV2 : DW + (nT + nF + nB + x + κ + 2 * nB + Kc + Λ.G) ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdXRF Tab Meta FT Λ ℓ lFR lDW lnT lnF lnB lx lκ) env
      (sr2lnkrtEdXRV Tab Meta (FT.bs Λ t Kc ks) Λ.G Kc nT nF nB x κ wd dg i)
      (sr2lnkrtEdXRFT (nB * 2) (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
        (sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk) FT.wl.length wm)) := by
  have hG : 0 < Λ.G := by
    rcases Nat.eq_zero_or_pos Λ.G with h | h
    · rw [hnB, h] at hi; simp at hi
    · exact h
  have hK := H.Kc0
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  set β := i / 2 with hβ
  have hβn : β < nB := by omega
  set g := β / Kc % Λ.G with hg
  have hgG : g < Λ.G := Nat.mod_lt _ hG
  have hiM : i ≤ M := by omega
  -- the index, `β` and `g`
  have gi : Sr2lnkrexG W S PB D ν (.v ℓ) env i 15 := vat (by omega) vi (hWn i hiM)
  have gβ : Sr2lnkrexG W S PB D ν (.div (.v ℓ) (.c 2)) env β (50 + srDivNatSteps i 2) :=
    (Sr2lnkrexG.div gi (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 2) hMW
      (by omega)) (by norm_num) (hWn (i + 2 + 1) (by omega))).mono (by omega)
  set e1 := env ++ [β]
  have l1 : e1.length = ℓ + 2 := by simp [e1, hℓ]
  have vβ1 : ℓ + 1 < e1.length ∧ e1.getD (ℓ + 1) 0 = β := by
    have := sr2lnkrtEdX_glast env β; rw [hℓ] at this; exact this
  have vK1 := sr2lnkrtEdX_gl [β] H.lK H.vK
  have gq : Sr2lnkrexG W S PB D ν (.div (.v (ℓ + 1)) (.v Λ.lK)) e1 (β / Kc)
      (55 + srDivNatSteps β Kc) :=
    (Sr2lnkrexG.div (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vβ1 (by omega))
      (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vK1 (by omega)) hK
      (hWn (β + Kc + 1) (by omega))).mono (by omega)
  have hqβ : β / Kc ≤ β := Nat.div_le_self _ _
  have gg := md (ℓ := ℓ + 2) l1 gq (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν)
    (env := e1 ++ [β / Kc]) (n := Λ.G) hMW (by omega)) hG (hWn (β / Kc + Λ.G + 1) (by omega))
  rw [← hg] at gg
  set e2 := e1 ++ [g]
  have l2 : e2.length = ℓ + 3 := by simp [e2, l1]
  have lift2 : ∀ {k y : ℕ}, k < ℓ → env.getD k 0 = y → k < ℓ + 3 ∧ e2.getD k 0 = y :=
    fun hk hy => ⟨by omega, (sr2lnkrtEdX_gl [g] (sr2lnkrtEdX_gl [β] (by omega) hy).1
      (sr2lnkrtEdX_gl [β] (by omega) hy).2).2⟩
  have vβ2 : ℓ + 1 < ℓ + 3 ∧ e2.getD (ℓ + 1) 0 = β := ⟨by omega, (sr2lnkrtEdX_gl [g] vβ1.1 vβ1.2).2⟩
  have vg2 : ℓ + 2 < ℓ + 3 ∧ e2.getD (ℓ + 2) 0 = g := by
    have := sr2lnkrtEdX_glast e1 g; rw [l1] at this; exact ⟨by omega, this.2⟩
  have vi2 : ℓ < e2.length ∧ e2.getD ℓ 0 = i := by
    have h := sr2lnkrtEdX_gl [β] (show ℓ < env.length by omega) vi
    exact sr2lnkrtEdX_gl [g] h.1 h.2
  -- the test `i % 2 = 0`
  have gm := md (ℓ := ℓ + 3) l2 (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vi2 hiM)
    (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := e2 ++ [i]) (n := 2) hMW
      (by omega)) (by norm_num) (hWn (i + 2 + 1) (by omega))
  have g0 := sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := e2) (n := 0) hMW
    (by omega)
  -- the two branches
  have hFRS := B.FRS
  have hβnT : β * nT + x < nB * (nT + nF) := by
    have : β * nT + nT ≤ nB * nT := by nlinarith
    nlinarith
  have hβnF : nB * nT + (β * nF + κ) < nB * (nT + nF) := by
    have : β * nF + nF ≤ nB * nF := by nlinarith
    nlinarith
  have hDWS := B.DWS
  have bF := sr2lnkrtTuAsB_dF (S := S) (PB := PB) (D := D) (ν := ν) HT hMW hSM l2
    (lift2 vFR.1 vFR.2) (lift2 vDW.1 vDW.2) (lift2 vnT.1 vnT.2) (lift2 vnF.1 vnF.2)
    (lift2 vnB.1 vnB.2) (lift2 vx.1 vx.2) (lift2 vκ.1 vκ.2) vβ2 vg2 (show 6 * g + 3 < J by omega)
    (B.hFR.elim (fun h => Or.inl ⟨by omega, by omega⟩) Or.inr)
    (B.hDW.elim (fun h => Or.inl (by omega)) Or.inr)
    (by omega) (by omega) (by omega)
    (by have := B.hwd β hβn 0 (by norm_num); simpa using this) (B.hdg _ hβnF) (B.hdg _ hβnT)
    (B.wdW β hβn 0 (by norm_num)) (B.dgD _ hβnF) (B.dgD _ hβnT) (by omega) (by omega)
  have hin : 2 * β + 1 < t * Λ.G * Kc * FT.nk := by rw [hFT, ← hnB]; omega
  have bO := sr2lnkrtEdX_dO (S := S) (PB := PB) (D := D) (ν := ν) HT hMW hSM
    ((H.app [β]).app [g]) l2
    (lift2 vDW.1 vDW.2) (lift2 vx.1 vx.2) vβ2 vg2 (show 6 * g + 5 < J by omega)
    (B.hDW.elim (fun h => Or.inl (by omega)) Or.inr) (by omega)
    (B.hwd β hβn 1 (by norm_num)) (B.wdW β hβn 1 (by norm_num)) hin hxX hwl hWD (hdD _)
    (by omega)
  have all := lett gβ (lett gg (Sr2lnkrexG.eq gm g0 (fun _ => bF) (fun _ => bO)))
  have hv : sr2lnkrtEdXRV Tab Meta (FT.bs Λ t Kc ks) Λ.G Kc nT nF nB x κ wd dg i =
      if i % 2 = 0 then sr2lnkrtEdXTEv Tab Meta (6 * g + 2) (dg (β * nT + x))
          (sr2lnkrtEdXTEv Tab Meta (6 * g + 3) (dg (nB * nT + (β * nF + κ))) (wd β 0))
        else sr2lnkrtEdXTEv Tab Meta (6 * g + 5) (incSplitDigit (FT.bs Λ t Kc ks) x (2 * β + 1))
          (wd β 1) := rfl
  rw [hv]
  refine all.mono ?_
  have d1 := sr2lnkrexr_divs i 2
  have d2 := sr2lnkrexr_divs β Kc
  have d3 := sr2lnkrexr_divs (β / Kc) Λ.G
  have d4 := sr2lnkrexr_divs i 2
  have hmax := max_le_add_of_nonneg (a := sr2lnkrtEdXDFT (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm))
    (b := sr2lnkrtEdXDOT (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
      (sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk) FT.wl.length wm))
    (Nat.zero_le _) (Nat.zero_le _)
  unfold sr2lnkrtEdXRFT
  omega


set_option maxHeartbeats 8000000 in
/-- **The pool field** at a flat index. -/
theorem sr2lnkrtTuAsB_fA {Tab Meta : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W) (hSM : S ≤ M)
    {FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {FTl OTl : List ℕ} {wf : ℕ}
    (hFTl : ∀ y ∈ FTl, y ≤ wf) (hOTl : ∀ y ∈ OTl, y ≤ wf)
    (hwf : 16 * (Wm + 2 ^ wf + 2) + 2 ^ wf + wf + 1 + FTl.length + OTl.length ≤ M)
    {FR DW nT nF nB : ℕ} {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ}
    (B : Sr2lnkrtEdXBk S PB D ν FR DW nT nF nB wd dg Wm Dm) (hnB : nB = t * Λ.G * Kc)
    (hJ : 6 * Λ.G ≤ J)
    {ℓ lFR lDW lnT lnF lnB lx lκ : ℕ} (hℓ : env.length = ℓ + 1) {x κ i X wm : ℕ}
    (vFR : lFR < ℓ ∧ env.getD lFR 0 = FR) (vDW : lDW < ℓ ∧ env.getD lDW 0 = DW)
    (vnT : lnT < ℓ ∧ env.getD lnT 0 = nT) (vnF : lnF < ℓ ∧ env.getD lnF 0 = nF)
    (vnB : lnB < ℓ ∧ env.getD lnB 0 = nB) (vx : lx < ℓ ∧ env.getD lx 0 = x)
    (vκ : lκ < ℓ ∧ env.getD lκ 0 = κ) (vi : env.getD ℓ 0 = i) (hi : i < nB * 5)
    (hx : x < nT) (hκ : κ < nF) (hFT : FT.nk = 2) (hxX : x ≤ X) (hwl : ∀ y ∈ FT.wl, y ≤ wm)
    (hWD : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * FT.nk) Kc Λ.G FT.nk FT.wl.length wm +
      t * Λ.G * Kc * FT.nk + t * Λ.G * Kc + t * Λ.G + t + (FT.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ)
        ≤ W)
    (hdD : ∀ j, incSplitDigit (FT.bs Λ t Kc ks) x j ≤ Dm)
    (hV1 : FR + (nT + nF + nB + x + κ + 5 * nB + Kc + Λ.G) ≤ M) (hV2 : DW + (nT + nF + nB + x + κ + 5 * nB + Kc + Λ.G) ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdXAF Tab Meta FT Λ FTl OTl ℓ lFR lDW lnT lnF lnB lx lκ) env
      (sr2lnkrtEdXAV Tab Meta (FT.bs Λ t Kc ks) FTl OTl Λ.G Kc nT nF nB x κ wd dg i)
      (sr2lnkrtEdXAFT (nB * 5) (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
        (sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk) FT.wl.length wm)
        (FTl.length + OTl.length) wf Wm) := by
  have hG : 0 < Λ.G := by
    rcases Nat.eq_zero_or_pos Λ.G with h | h
    · rw [hnB, h] at hi; simp at hi
    · exact h
  have hK := H.Kc0
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have hwfM : wf ≤ M := by
    have h1 : wf ≤ 16 * (Wm + 2 ^ wf + 2) + 2 ^ wf + wf + 1 + FTl.length + OTl.length := by
      generalize 2 ^ wf = z; omega
    exact h1.trans hwf
  have hLM : FTl.length + OTl.length ≤ M := by
    have h1 : FTl.length + OTl.length ≤
        16 * (Wm + 2 ^ wf + 2) + 2 ^ wf + wf + 1 + FTl.length + OTl.length := by
      generalize 2 ^ wf = z; omega
    exact h1.trans hwf
  have hW16 : 16 * (Wm + 2 ^ wf + 2) ≤ M := by
    have h1 : 16 * (Wm + 2 ^ wf + 2) ≤
        16 * (Wm + 2 ^ wf + 2) + 2 ^ wf + wf + 1 + FTl.length + OTl.length := by
      generalize 2 ^ wf = z; omega
    exact h1.trans hwf
  set β := i / 5 with hβ
  have hβn : β < nB := by omega
  set g := β / Kc % Λ.G with hg
  have hgG : g < Λ.G := Nat.mod_lt _ hG
  set q := i % 5 with hq
  have hq5 : q < 5 := Nat.mod_lt _ (by norm_num)
  have hiM : i ≤ M := by omega
  have gi : Sr2lnkrexG W S PB D ν (.v ℓ) env i 15 := vat (by omega) vi (hWn i hiM)
  have gβ : Sr2lnkrexG W S PB D ν (.div (.v ℓ) (.c 5)) env β (50 + srDivNatSteps i 5) :=
    (Sr2lnkrexG.div gi (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 5) hMW
      (by omega)) (by norm_num) (hWn (i + 5 + 1) (by omega))).mono (by omega)
  set e1 := env ++ [β]
  have l1 : e1.length = ℓ + 2 := by simp [e1, hℓ]
  have vβ1 : ℓ + 1 < e1.length ∧ e1.getD (ℓ + 1) 0 = β := by
    have := sr2lnkrtEdX_glast env β; rw [hℓ] at this; exact this
  have vK1 := sr2lnkrtEdX_gl [β] H.lK H.vK
  have gq : Sr2lnkrexG W S PB D ν (.div (.v (ℓ + 1)) (.v Λ.lK)) e1 (β / Kc)
      (55 + srDivNatSteps β Kc) :=
    (Sr2lnkrexG.div (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vβ1 (by omega))
      (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vK1 (by omega)) hK
      (hWn (β + Kc + 1) (by omega))).mono (by omega)
  have hqβ : β / Kc ≤ β := Nat.div_le_self _ _
  have gg := md (ℓ := ℓ + 2) l1 gq (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν)
    (env := e1 ++ [β / Kc]) (n := Λ.G) hMW (by omega)) hG (hWn (β / Kc + Λ.G + 1) (by omega))
  rw [← hg] at gg
  set e2 := e1 ++ [g]
  have l2 : e2.length = ℓ + 3 := by simp [e2, l1]
  have vi2 : ℓ < e2.length ∧ e2.getD ℓ 0 = i := by
    have h := sr2lnkrtEdX_gl [β] (show ℓ < env.length by omega) vi
    exact sr2lnkrtEdX_gl [g] h.1 h.2
  have gqq := md (ℓ := ℓ + 3) l2 (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vi2 hiM)
    (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := e2 ++ [i]) (n := 5) hMW
      (by omega)) (by norm_num) (hWn (i + 5 + 1) (by omega))
  rw [← hq] at gqq
  set e3 := e2 ++ [q]
  have l3 : e3.length = ℓ + 4 := by simp [e3, l2]
  have lift3 : ∀ {k y : ℕ}, k < ℓ → env.getD k 0 = y → k < ℓ + 4 ∧ e3.getD k 0 = y :=
    fun hk hy => ⟨by omega, (sr2lnkrtEdX_gl [q] (sr2lnkrtEdX_gl [g] (sr2lnkrtEdX_gl [β]
      (by omega) hy).1 (sr2lnkrtEdX_gl [β] (by omega) hy).2).1
      (sr2lnkrtEdX_gl [g] (sr2lnkrtEdX_gl [β] (by omega) hy).1
        (sr2lnkrtEdX_gl [β] (by omega) hy).2).2).2⟩
  have vβ3 : ℓ + 1 < ℓ + 4 ∧ e3.getD (ℓ + 1) 0 = β :=
    ⟨by omega, (sr2lnkrtEdX_gl [q] (sr2lnkrtEdX_gl [g] vβ1.1 vβ1.2).1
      (sr2lnkrtEdX_gl [g] vβ1.1 vβ1.2).2).2⟩
  have vg3 : ℓ + 2 < ℓ + 4 ∧ e3.getD (ℓ + 2) 0 = g := by
    have h := sr2lnkrtEdX_glast e1 g; rw [l1] at h
    exact ⟨by omega, (sr2lnkrtEdX_gl [q] h.1 h.2).2⟩
  have vq3 : ℓ + 3 < ℓ + 4 ∧ e3.getD (ℓ + 3) 0 = q := by
    have h := sr2lnkrtEdX_glast e2 q; rw [l2] at h; exact ⟨by omega, h.2⟩
  have H3 := ((H.app [β]).app [g]).app [q]
  have gvq := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) (env := e3) hMW
    ⟨by omega, vq3.2⟩ (show q ≤ M by omega)
  have c2 := sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := e3) (n := 2) hMW (by omega)
  have c3 := sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := e3) (n := 3) hMW (by omega)
  -- branch `q < 2`: the digit
  have bD : q < 2 → Sr2lnkrexG W S PB D ν
      (sr2lnkrexrDigL FT Λ (ℓ + 4) (.v lx) (.add (.mul (.c 2) (.v (ℓ + 1))) (.v (ℓ + 3)))) e3
      (incSplitDigit (FT.bs Λ t Kc ks) x (2 * β + q))
      (15 + 80 + sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk) FT.wl.length wm) := by
    intro hq2
    have vβ' := sr2lnkrtEdX_gl [x] (by omega : ℓ + 1 < e3.length) vβ3.2
    have vq' := sr2lnkrtEdX_gl [x] (by omega : ℓ + 3 < e3.length) vq3.2
    have gix : Sr2lnkrexG W S PB D ν (.add (.mul (.c 2) (.v (ℓ + 1))) (.v (ℓ + 3))) (e3 ++ [x])
        (2 * β + q) 80 :=
      (add (mul (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 2) hMW (by omega))
        (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vβ' (by omega))
        (hWn (2 * β) (by omega)))
        (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vq' (by omega))
        (hWn (2 * β + q) (show 2 * β + q ≤ M by
          have h1 : 2 * β + q ≤ 5 * nB := by omega
          exact h1.trans (by omega)))).mono (by omega)
    have hin : 2 * β + q < t * Λ.G * Kc * FT.nk := by rw [hFT, ← hnB]; omega
    have vx3 : lx < e3.length ∧ e3.getD lx 0 = x := ⟨by omega, (lift3 vx.1 vx.2).2⟩
    exact (rDigL H3 l3 (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vx3 (by omega)) gix hxX hin hwl hWD).mono (by omega)
  have hFRS := B.FRS
  have hβnT : β * nT + x < nB * (nT + nF) := by
    have : β * nT + nT ≤ nB * nT := by nlinarith
    nlinarith
  have hβnF : nB * nT + (β * nF + κ) < nB * (nT + nF) := by
    have : β * nF + nF ≤ nB * nF := by nlinarith
    nlinarith
  have hDWS := B.DWS
  have hWm : Wm ≤ M := HT.WmM (j := 6 * g + 3) (by omega)
  set dFv := sr2lnkrtEdXTEv Tab Meta (6 * g + 2) (dg (β * nT + x))
    (sr2lnkrtEdXTEv Tab Meta (6 * g + 3) (dg (nB * nT + (β * nF + κ))) (wd β 0)) with hdFv
  set dOv := sr2lnkrtEdXTEv Tab Meta (6 * g + 5) (incSplitDigit (FT.bs Λ t Kc ks) x (2 * β + 1))
    (wd β 1) with hdOv
  have tF := sr2lnkrtTuAsB_dF (S := S) (PB := PB) (D := D) (ν := ν) HT hMW hSM l3
    (lift3 vFR.1 vFR.2) (lift3 vDW.1 vDW.2) (lift3 vnT.1 vnT.2) (lift3 vnF.1 vnF.2)
    (lift3 vnB.1 vnB.2) (lift3 vx.1 vx.2) (lift3 vκ.1 vκ.2) vβ3 vg3 (show 6 * g + 3 < J by omega)
    (B.hFR.elim (fun h => Or.inl ⟨by omega, by omega⟩) Or.inr)
    (B.hDW.elim (fun h => Or.inl (by omega)) Or.inr)
    (by omega) (by omega) (by omega)
    (by have := B.hwd β hβn 0 (by norm_num); simpa using this) (B.hdg _ hβnF) (B.hdg _ hβnT)
    (B.wdW β hβn 0 (by norm_num)) (B.dgD _ hβnF) (B.dgD _ hβnT) (by omega) (by omega)
  rw [← hdFv] at tF
  have hin : 2 * β + 1 < t * Λ.G * Kc * FT.nk := by rw [hFT, ← hnB]; omega
  have tO := sr2lnkrtEdX_dO (S := S) (PB := PB) (D := D) (ν := ν) HT hMW hSM H3 l3
    (lift3 vDW.1 vDW.2) (lift3 vx.1 vx.2) vβ3 vg3 (show 6 * g + 5 < J by omega)
    (B.hDW.elim (fun h => Or.inl (by omega)) Or.inr) (by omega)
    (B.hwd β hβn 1 (by norm_num)) (B.wdW β hβn 1 (by norm_num)) hin hxX hwl hWD (hdD _)
    (by omega)
  rw [← hdOv] at tO
  -- the width shifts
  have shift : ∀ (Tl : List ℕ), (∀ y ∈ Tl, y ≤ wf) → Tl.length ≤ FTl.length + OTl.length →
      ∀ a : ℕ, a ≤ Wm → Sr2lnkrexG W S PB D ν (.pow2 (.tab Tl (.v (ℓ + 2)))) (e3 ++ [a])
        (2 ^ Tl.getD g 0) (15 + 15 * (Tl.length + 1) + 50 + 30 * wf) := by
    intro Tl hTl hTlen a ha
    have hy : Tl.getD g 0 ≤ wf := by
      rw [List.getD_eq_getElem?_getD]
      cases h : Tl[g]? with
      | none => simp
      | some y => simpa using hTl y (List.mem_of_getElem? h)
    have hp : 2 ^ Tl.getD g 0 ≤ 2 ^ wf := Nat.pow_le_pow_right (by norm_num) hy
    have vg' := sr2lnkrtEdX_gl [a] (by omega : ℓ + 2 < e3.length) vg3.2
    have gt := Sr2lnkrexG.tab (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vg' (by omega))
      (fun y hy' => hWn y (le_trans (hTl y hy') hwfM)) (hWn Tl.length (hTlen.trans hLM))
    exact (Sr2lnkrexG.pow2 gt (hWn (2 ^ Tl.getD g 0 + Tl.getD g 0 + 1) (by omega))).mono (by
      have := Nat.mul_le_mul_left 30 hy; omega)
  have bF : q = 2 → Sr2lnkrexG W S PB D ν
      (sr2lnkrexmLdiv (ℓ + 4) (sr2lnkrtEdXDF Tab Meta (ℓ + 4) lFR lDW lnT lnF lnB lx lκ (ℓ + 1) (ℓ + 2))
        (.pow2 (.tab FTl (.v (ℓ + 2))))) e3 (dFv / 2 ^ FTl.getD g 0)
      (sr2lnkrtEdXDFT (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) +
        (15 + 15 * (FTl.length + 1) + 50 + 30 * wf) + sr2lnkrexmLdT Wm (2 ^ wf)) := by
    intro _
    have hy : FTl.getD g 0 ≤ wf := by
      rw [List.getD_eq_getElem?_getD]
      cases h : FTl[g]? with
      | none => simp
      | some y => simpa using hFTl y (List.mem_of_getElem? h)
    have hp : 2 ^ FTl.getD g 0 ≤ 2 ^ wf := Nat.pow_le_pow_right (by norm_num) hy
    have hle := sr2lnkrtEdX_tev_le HT (6 * g + 2) (dg (β * nT + x))
      (sr2lnkrtEdXTEv Tab Meta (6 * g + 3) (dg (nB * nT + (β * nF + κ))) (wd β 0))
    rw [← hdFv] at hle
    have h := ldiv l3 tF (shift FTl hFTl (by omega) dFv hle) Nat.one_le_two_pow
      (hWn (16 * (dFv + 2 ^ FTl.getD g 0 + 2))
        (le_trans (Nat.mul_le_mul_left 16 (Nat.add_le_add_right (Nat.add_le_add (hle.trans le_rfl) hp) 2)) hW16))
    refine h.mono ?_
    have := sr2lnkrexm_ldT_mono hle hp
    omega
  have bO : q = 3 → Sr2lnkrexG W S PB D ν
      (sr2lnkrexmLdiv (ℓ + 4) (sr2lnkrtEdXDO Tab Meta FT Λ (ℓ + 4) lDW lx (ℓ + 1) (ℓ + 2))
        (.pow2 (.tab OTl (.v (ℓ + 2))))) e3 (dOv / 2 ^ OTl.getD g 0)
      (sr2lnkrtEdXDOT (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
        (sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk) FT.wl.length wm) +
        (15 + 15 * (OTl.length + 1) + 50 + 30 * wf) + sr2lnkrexmLdT Wm (2 ^ wf)) := by
    intro _
    have hy : OTl.getD g 0 ≤ wf := by
      rw [List.getD_eq_getElem?_getD]
      cases h : OTl[g]? with
      | none => simp
      | some y => simpa using hOTl y (List.mem_of_getElem? h)
    have hp : 2 ^ OTl.getD g 0 ≤ 2 ^ wf := Nat.pow_le_pow_right (by norm_num) hy
    have hle := sr2lnkrtEdX_tev_le HT (6 * g + 5) (incSplitDigit (FT.bs Λ t Kc ks) x (2 * β + 1))
      (wd β 1)
    rw [← hdOv] at hle
    have h := ldiv l3 tO (shift OTl hOTl (by omega) dOv hle) Nat.one_le_two_pow
      (hWn (16 * (dOv + 2 ^ OTl.getD g 0 + 2))
        (le_trans (Nat.mul_le_mul_left 16 (Nat.add_le_add_right (Nat.add_le_add (hle.trans le_rfl) hp) 2)) hW16))
    refine h.mono ?_
    have := sr2lnkrexm_ldT_mono hle hp
    omega
  have bW : Sr2lnkrexG W S PB D ν (.ld (.add (.add (.v lDW) (.mul (.c 3) (.v (ℓ + 1)))) (.c 2))) e3
      (wd β 2) 125 := by
    have vDW3 := lift3 vDW.1 vDW.2
    have a1 := mul (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 3) hMW (by omega))
      (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW ⟨by omega, vβ3.2⟩ (by omega))
      (hWn (3 * β) (by omega))
    have a2 := add (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW ⟨by omega, vDW3.2⟩
      (by omega)) a1 (hWn (DW + 3 * β) (by omega))
    have a3 := add a2 (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 2) hMW (by omega))
      (hWn (DW + 3 * β + 2) (by omega))
    exact (ldv a3 (by omega) (B.hDW.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) (B.hwd β hβn 2 (by norm_num))
      (hWn (wd β 2) (by have := B.wdW β hβn 2 (by norm_num); omega))).mono (by omega)
  have all := lett gβ (lett gg (lett gqq (Sr2lnkrexG.lt gvq c2 bD (fun _ =>
    Sr2lnkrexG.eq gvq c2 bF (fun _ => Sr2lnkrexG.eq gvq c3 bO (fun _ => bW))))))
  have hv : sr2lnkrtEdXAV Tab Meta (FT.bs Λ t Kc ks) FTl OTl Λ.G Kc nT nF nB x κ wd dg i =
      if q < 2 then incSplitDigit (FT.bs Λ t Kc ks) x (2 * β + q)
      else if q = 2 then dFv / 2 ^ FTl.getD g 0
      else if q = 3 then dOv / 2 ^ OTl.getD g 0 else wd β 2 := rfl
  rw [hv]
  refine all.mono ?_
  have d1 := sr2lnkrexr_divs i 5
  have d2 := sr2lnkrexr_divs β Kc
  have d3 := sr2lnkrexr_divs (β / Kc) Λ.G
  unfold sr2lnkrtEdXAFT sr2lnkrtEdXDOT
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


namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexG

/-- **The block address.** -/
theorem sr2lnkrtTuAsB_dw {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
    {lWB lO lτ lρ lnW WB O τ ρ nW oτ M : ℕ}
    (vWB : lWB < env.length ∧ env.getD lWB 0 = WB) (vO : lO < env.length ∧ env.getD lO 0 = O)
    (vτ : lτ < env.length ∧ env.getD lτ 0 = τ) (vρ : lρ < env.length ∧ env.getD lρ 0 = ρ)
    (vnW : lnW < env.length ∧ env.getD lnW 0 = nW)
    (hS : O + τ < S) (hout : O + τ < PB ∨ PB + D ≤ O + τ) (hy : ν (O + τ) = oτ)
    (hMW : (M : ℤ) ≤ W)
    (hM1 : WB + (oτ + ρ + nW + (oτ + ρ) * nW + 2) ≤ M)
    (hM2 : O + (τ + oτ + ρ + nW + (oτ + ρ) * nW + 2) ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuRwDwE lWB lO lτ lρ lnW) env (WB + (oτ + ρ) * nW) 170 := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have g1 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vWB.1 vWB.2 (hWn _ (by omega))
  have g2 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vO.1 vO.2 (hWn _ (by omega))
  have g3 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vτ.1 vτ.2 (hWn _ (by omega))
  have g4 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vρ.1 vρ.2 (hWn _ (by omega))
  have g5 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vnW.1 vnW.2 (hWn _ (by omega))
  have g6 := add g2 g3 (hWn _ (by omega))
  have g7 := ldv g6 hS hout hy (hWn _ (by omega))
  have g8 := add g7 g4 (hWn _ (by omega))
  have g9 := mul g8 g5 (hWn _ (by omega))
  have g10 := add g1 g9 (hWn _ (by omega))
  exact g10.mono (by omega)



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the row rule instantiated at the layout (`ModSr2LayNestedKindRamTuChB7`)

Prefix `sr2lnkrtTuChB7`. Generic. `Sr2lnkrtTuChB7I` bundles the stage-independent numeric facts of
`sr2lnkrtTuRwG_rule` (one big bound `Mn ≤ M` replaces the per-cell bounds); `sr2lnkrtTuChB7_pfq` is the row rule as a
`PfQ` with the CLAMPED value `sr2lnkrtTuChB7RvC` (`0` outside the valid range).
-/

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

/-- The row value of the rule at `(τ, ρ, f)`. -/
def sr2lnkrtTuChB7Rv (Λ : Sr2lnkrexrL) (FV FT : Sr2lnkrexrF) (Tab Meta : List ℕ) (h : Sr2lnkrtTuHv)
    (ks dg : ℕ → ℕ) (mkx xv κv bv : ℕ → ℕ) (wd : ℕ → ℕ → ℕ → ℕ → ℕ) (c2 : ℕ → ℕ) (τ ρ f : ℕ) : ℕ :=
  sr2itEncS (FV.bs Λ h.t h.Kc ks) (fun i => sr2lnkrtEdXRV Tab Meta (FT.bs Λ h.t h.Kc ks) Λ.G h.Kc h.nTg h.nF
    h.nB (bv τ * mkx (κv τ * h.nI + f) + (1 - bv τ) * xv τ) (κv τ) (wd τ ρ) dg i %
      (FV.bs Λ h.t h.Kc ks).getD i 1) + h.PV * (ρ / c2 τ)

/-- The clamped value. -/
def sr2lnkrtTuChB7RvC (Λ : Sr2lnkrexrL) (FV FT : Sr2lnkrexrF) (Tab Meta : List ℕ) (h : Sr2lnkrtTuHv)
    (ks dg : ℕ → ℕ) (mkx xv κv bv : ℕ → ℕ) (wd : ℕ → ℕ → ℕ → ℕ → ℕ) (c2 : ℕ → ℕ) (off : ℕ → ℕ) (m dv : ℕ)
    (τ ρ f : ℕ) : ℕ :=
  if τ < m ∧ ρ < off (τ + 1) - off τ ∧ f < dv then
    sr2lnkrtTuChB7Rv Λ FV FT Tab Meta h ks dg mkx xv κv bv wd c2 τ ρ f else 0


/-- The one big bound. -/
def sr2lnkrtTuChB7Mn (Λ : Sr2lnkrexrL) (FV : Sr2lnkrexrF) (h : Sr2lnkrtTuHv) (ks : ℕ → ℕ) (off : ℕ → ℕ)
    (m : ℕ) : ℕ :=
  max (max (h.FR + (3 * m + h.nF * h.nI + 2 * h.nTg + 2 * h.nF + 2 * h.nI + 3 * h.nB + h.Kc + Λ.G +
    3 * off m + off m * (3 * h.nB) + h.PV * off m + h.PV + (FV.bs Λ h.t h.Kc ks).prod + h.nR + 30)) (h.WB + (3 * m + h.nF * h.nI + 2 * h.nTg + 2 * h.nF + 2 * h.nI + 3 * h.nB + h.Kc + Λ.G +
    3 * off m + off m * (3 * h.nB) + h.PV * off m + h.PV + (FV.bs Λ h.t h.Kc ks).prod + h.nR + 30))) (max (h.O + (3 * m + h.nF * h.nI + 2 * h.nTg + 2 * h.nF + 2 * h.nI + 3 * h.nB + h.Kc + Λ.G +
    3 * off m + off m * (3 * h.nB) + h.PV * off m + h.PV + (FV.bs Λ h.t h.Kc ks).prod + h.nR + 30)) (h.MKX + (3 * m + h.nF * h.nI + 2 * h.nTg + 2 * h.nF + 2 * h.nI + 3 * h.nB + h.Kc + Λ.G +
    3 * off m + off m * (3 * h.nB) + h.PV * off m + h.PV + (FV.bs Λ h.t h.Kc ks).prod + h.nR + 30)))

/-- **Stage-independent facts of the row rule.** -/
structure Sr2lnkrtTuChB7I (W : ℤ) (S : ℕ) (Λ : Sr2lnkrexrL) (FV FT : Sr2lnkrexrF) (Tab Meta : List ℕ)
    (h : Sr2lnkrtTuHv) (ks : ℕ → ℕ) (off : ℕ → ℕ) (m dv : ℕ) (J Dm Wm Rm M wm wmV : ℕ)
    (mkx xv κv bv lv : ℕ → ℕ) (wd : ℕ → ℕ → ℕ → ℕ → ℕ) (c2 : ℕ → ℕ) : Prop where
  HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M
  MW : (M : ℤ) ≤ W
  SM : S ≤ M
  hJ : 6 * Λ.G ≤ J
  hFT : FT.nk = 2
  hFV : FV.nk = 2
  hnW : h.nW = 3 * h.nB
  hPV1 : 1 ≤ h.PV
  hc2 : ∀ τ < m, 1 ≤ c2 τ ∧ off (τ + 1) = off τ + c2 τ * (h.nR / h.PV + 1)
  hxT : ∀ τ < m, xv τ < h.nTg
  hmkT : ∀ i < h.nF * h.nI, mkx i < h.nTg
  hlT : ∀ τ < m, lv τ < h.nTg
  hbb : ∀ τ < m, bv τ ≤ 1
  hκF : ∀ τ < m, κv τ < h.nF
  hdv : dv ≤ h.nI
  hwl : ∀ y ∈ FT.wl, y ≤ wm
  hwlV : ∀ y ∈ FV.wl, y ≤ wmV
  hWD : ((16 * (sr2lnkrexrB (h.t * Λ.G * h.Kc * FT.nk) h.Kc Λ.G FT.nk FT.wl.length wm +
      h.t * Λ.G * h.Kc * FT.nk + h.t * Λ.G * h.Kc + h.t * Λ.G + h.t + (FT.bs Λ h.t h.Kc ks).prod + h.nTg + 4) : ℕ) : ℤ)
        ≤ W
  hdD : ∀ x < h.nTg, ∀ j, incSplitDigit (FT.bs Λ h.t h.Kc ks) x j ≤ Dm
  hWV : ((sr2lnkrexrB (h.t * Λ.G * h.Kc * FV.nk) h.Kc Λ.G FV.nk FV.wl.length wmV +
      h.t * Λ.G * h.Kc * FV.nk + h.t * Λ.G * h.Kc + h.t * Λ.G + h.t + (FV.bs Λ h.t h.Kc ks).prod + Wm : ℕ) : ℤ) ≤ W
  wdW : ∀ τ ρ β k, wd τ ρ β k ≤ Wm
  big : sr2lnkrtTuChB7Mn Λ FV h ks off m ≤ M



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
# Nested kind RAM, wTups: the stage pack from the front-chain post (`ModSr2LayNestedKindRamTuChB8`)

Prefix `sr2lnkrtTuChB8`. Generic. From `Sr2lnkrtTuChAPost` at the stage memory and a stage table `(A, n)` that lies
at or after the RCL region (header at `H = B0`), **`sr2lnkrtTuChB8_pack`** produces everything the label stages
(RCL, VOF, JOF, ...) read: the block frame `B`, the `O`/`MKX`/`MKT` cells with their keep facts, and the columns
(`Sr2lnkrtTuInCol` for the CLAMPED columns `sr2lnkrtTuChB8Cl`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A column clamped to `0` outside `[0, m)`. -/
def sr2lnkrtTuChB8Cl (m : ℕ) (y : ℕ → ℕ) (τ : ℕ) : ℕ := if τ < m then y τ else 0

/-- The flattened label tables. -/
def sr2lnkrtTuChB8Fl (nI : ℕ) (f : ℕ → ℕ → ℕ) (i : ℕ) : ℕ := f (i / nI) (i % nI)

/-- Clamped to `[0, N)`. -/
def sr2lnkrtTuChB8ClN (N : ℕ) (y : ℕ → ℕ) (i : ℕ) : ℕ := if i < N then y i else 0



/-- **The pack** for a stage with table `(A, n)` and header `B0`. -/
structure Sr2lnkrtTuChB8P (W : ℤ) (S PB D A n : ℕ) (μ : ℕ → ℤ) (h : Sr2lnkrtTuHv) (B0 : ℕ) (off : ℕ → ℕ)
    (Wm M : ℕ) (wd : ℕ → ℕ → ℕ → ℕ → ℕ) (xv κv bv lv : ℕ → ℕ) (mkx mkt : ℕ → ℕ) : Prop where
  B : Sr2lnkrtTuFrameB S PB D A n B0 sr2lnkrtTuLayK μ h.WB h.nB h.nT off Wm wd
  hOS : ∀ τ ≤ h.nT, h.O + τ < S
  hOK : ∀ τ ≤ h.nT, Sr2lnkrtTuKeep PB D A n B0 sr2lnkrtTuLayK (h.O + τ) 1
  hOμ : ∀ τ ≤ h.nT, μ (h.O + τ) = (off τ : ℤ)
  hMXS : h.MKX + h.nF * h.nI ≤ S
  hMXK : Sr2lnkrtTuKeep PB D A n B0 sr2lnkrtTuLayK h.MKX (h.nF * h.nI)
  hMXμ : ∀ i < h.nF * h.nI, μ (h.MKX + i) = (mkx i : ℤ)
  hMTS : h.MKT + h.nF * h.nI ≤ S
  hMTK : Sr2lnkrtTuKeep PB D A n B0 sr2lnkrtTuLayK h.MKT (h.nF * h.nI)
  hMTμ : ∀ i < h.nF * h.nI, μ (h.MKT + i) = (mkt i : ℤ)
  c1 : Sr2lnkrtTuInCol W S PB D A n B0 sr2lnkrtTuLayK h.nT μ h.Cx xv M
  c2 : Sr2lnkrtTuInCol W S PB D A n B0 sr2lnkrtTuLayK h.nT μ h.Ck κv M
  c3 : Sr2lnkrtTuInCol W S PB D A n B0 sr2lnkrtTuLayK h.nT μ h.Cb bv M
  c4 : Sr2lnkrtTuInCol W S PB D A n B0 sr2lnkrtTuLayK h.nT μ h.Cl lv M


theorem sr2lnkrtTuChB8_col {W : ℤ} {S PB D A n H K m T M : ℕ} {μ : ℕ → ℤ} (y : ℕ → ℕ)
    (hTS : T + m ≤ S)
    (hTr : (T + m ≤ PB ∨ PB + D ≤ T) ∧ (T + m ≤ H ∨ H + K ≤ T) ∧ (T + m ≤ A ∨ A + n ≤ T))
    (hμ : ∀ τ < m, μ (T + τ) = (y τ : ℤ)) (hyW : ∀ τ, ((sr2lnkrtTuChB8Cl m y τ : ℕ) : ℤ) ≤ W)
    (hM : T + 2 * m + 2 ≤ M) :
    Sr2lnkrtTuInCol W S PB D A n H K m μ T (sr2lnkrtTuChB8Cl m y) M :=
  ⟨hTS, hTr, fun τ hτ => by simp [sr2lnkrtTuChB8Cl, hτ, hμ τ hτ], hyW, hM⟩

theorem sr2lnkrtTuChB8_fl {nF nI : ℕ} {y : ℕ → ℕ → ℕ} {μ : ℕ → ℤ} {T : ℕ}
    (hμ : ∀ κ < nF, ∀ g < nI, μ (T + (κ * nI + g)) = (y κ g : ℤ)) :
    ∀ i < nF * nI, μ (T + i) = (sr2lnkrtTuChB8Fl nI y i : ℕ) := by
  intro i hi
  have hI : 0 < nI := by
    rcases Nat.eq_zero_or_pos nI with h0 | h0
    · subst h0; simp at hi
    · exact h0
  have h1 : i / nI < nF := by
    rw [Nat.div_lt_iff_lt_mul hI]; exact hi
  have h2 : i % nI < nI := Nat.mod_lt _ hI
  have := hμ (i / nI) h1 (i % nI) h2
  rw [show i / nI * nI + i % nI = i by
    have := Nat.div_add_mod i nI; rw [Nat.mul_comm] at this; omega] at this
  exact this


theorem sr2lnkrtTuChB8_keep {PB D A n H K a len E : ℕ} (h1 : a + len ≤ E) (hEP : E ≤ PB) (h2 : H + K ≤ a)
    (h3 : a + len ≤ A) : Sr2lnkrtTuKeep PB D A n H K a len :=
  ⟨Or.inl (by omega), Or.inr h2, Or.inl h3⟩

set_option maxHeartbeats 4000000 in
/-- **The pack theorem.** -/
theorem sr2lnkrtTuChB8_pack {lim : Limits} {Λ : Sr2lnkrexrL} {PB B0 E D : ℕ} {μ0 μ : ℕ → ℤ}
    {z : Sr2lnkrtTuSz} {P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ}
    {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0
      (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ks dg Dm)
    (hsp : PB + D ≤ lim.space)
    {A n : ℕ} (hAs : sr2lnkrtTuLayRCL B0 z ≤ A) (hAE : A + n ≤ E) (hMK : z.nMK = nF * z.nI)
    {off noff pj : ℕ → ℕ} {qf xv κv bv lv dw k1 : ℕ → ℕ} {mkT mkX : ℕ → ℕ → ℕ} {wd nd : ℕ → ℕ → ℕ → ℕ → ℕ} {cr cn cj : ℕ → ℕ}
    (Po : Sr2lnkrtTuChAPost PB D B0 E μ0 μ (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) z
      off noff pj qf xv κv bv lv dw k1 mkT mkX wd nd cr cn cj)
    {Tab Meta : List ℕ} {FV FT : Sr2lnkrexrF} {J Wm Rm M wm wmV dv : ℕ} {c2 : ℕ → ℕ}
    (R : Sr2lnkrtTuChB7I lim.word lim.space Λ FV FT Tab Meta
      (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ks off z.nT dv J Dm Wm Rm M wm wmV
      (sr2lnkrtTuChB8Fl z.nI mkX) (sr2lnkrtTuChB8Cl z.nT xv) (sr2lnkrtTuChB8Cl z.nT κv)
      (sr2lnkrtTuChB8Cl z.nT bv) (sr2lnkrtTuChB8Cl z.nT lv) wd c2) :
    Sr2lnkrtTuChB8P lim.word lim.space PB D A n μ (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR)
      B0 off Wm M wd (sr2lnkrtTuChB8Cl z.nT xv)
      (sr2lnkrtTuChB8Cl z.nT κv) (sr2lnkrtTuChB8Cl z.nT bv) (sr2lnkrtTuChB8Cl z.nT lv)
      (sr2lnkrtTuChB8Fl z.nI mkX) (sr2lnkrtTuChB8ClN (nF * z.nI) (sr2lnkrtTuChB8Fl z.nI mkT)) := by
  have lay := sr2lnkrtTuLay_mono B0 z
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩ := lay
  have hE := Po.lay.1
  rw [sr2lnkrtTuChAE_eq] at hE
  have hEP := C.EPB
  have hB0 := C.BE
  have eCk : sr2lnkrtTuLayCk B0 z = sr2lnkrtTuLayCx B0 z + z.nT := rfl
  have eCb : sr2lnkrtTuLayCb B0 z = sr2lnkrtTuLayCk B0 z + z.nT := rfl
  have eCl : sr2lnkrtTuLayCl B0 z = sr2lnkrtTuLayCb B0 z + z.nT := rfl
  have eCd : sr2lnkrtTuLayCd B0 z = sr2lnkrtTuLayCl B0 z + z.nT := rfl
  have eCk1 : sr2lnkrtTuLayCk1 B0 z = sr2lnkrtTuLayCd B0 z + z.nT := rfl
  have eRCL : sr2lnkrtTuLayRCL B0 z = sr2lnkrtTuLayMKX B0 z + z.nMK := rfl
  have hbig := R.big
  dsimp only [sr2lnkrtTuChB7Mn, sr2lnkrtTuLayHv] at hbig
  have hnW := R.hnW
  dsimp only [sr2lnkrtTuLayHv] at hnW
  have hoffE : off z.nT = z.totW := Po.offEnd
  have hCW : ∀ y : ℕ → ℕ, (∀ τ < z.nT, y τ ≤ M) →
      ∀ τ, ((sr2lnkrtTuChB8Cl z.nT y τ : ℕ) : ℤ) ≤ lim.word := by
    intro y hy τ
    have hMW := R.MW
    have : sr2lnkrtTuChB8Cl z.nT y τ ≤ M := by
      unfold sr2lnkrtTuChB8Cl
      split_ifs with hτ
      · exact hy τ hτ
      · omega
    exact le_trans (by exact_mod_cast this) hMW
  have hkS : lim.space ≥ PB := by omega
  refine ⟨⟨Po.offMono, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [sr2lnkrtTuLayHv]
    rw [hoffE, ← hnW, Nat.mul_comm]
    exact sr2lnkrtTuChB8_keep (by omega) hEP (by omega) (by omega)
  · dsimp only [sr2lnkrtTuLayHv]
    rw [hoffE, ← hnW, Nat.mul_comm]
    left; omega
  · dsimp only [sr2lnkrtTuLayHv]
    rw [hoffE, ← hnW, Nat.mul_comm]
    omega
  · intro τ hτ ρ hρ β hβ k hk
    exact Po.hWB τ hτ ρ hρ β hβ k hk
  · exact R.wdW
  · intro τ hτ; dsimp only [sr2lnkrtTuLayHv] at hτ ⊢; omega
  · intro τ hτ; dsimp only [sr2lnkrtTuLayHv] at hτ ⊢
    exact sr2lnkrtTuChB8_keep (by omega) hEP (by omega) (by omega)
  · intro τ hτ; exact Po.hOW τ hτ
  · dsimp only [sr2lnkrtTuLayHv]; rw [← hMK]; omega
  · dsimp only [sr2lnkrtTuLayHv]; rw [← hMK]
    exact sr2lnkrtTuChB8_keep (by omega) hEP (by omega) (by omega)
  · intro i hi
    exact sr2lnkrtTuChB8_fl (nF := nF) (y := mkX) (μ := μ) (T := sr2lnkrtTuLayMKX B0 z) Po.hMKX i hi
  · dsimp only [sr2lnkrtTuLayHv]; rw [← hMK]; omega
  · dsimp only [sr2lnkrtTuLayHv]; rw [← hMK]
    exact sr2lnkrtTuChB8_keep (by omega) hEP (by omega) (by omega)
  · intro i hi
    dsimp only [sr2lnkrtTuLayHv] at hi ⊢
    have := sr2lnkrtTuChB8_fl (nF := nF) (y := mkT) (μ := μ) (T := sr2lnkrtTuLayMKT B0 z) Po.hMKT i hi
    simp only [sr2lnkrtTuChB8ClN, if_pos hi]
    exact this
  · dsimp only [sr2lnkrtTuLayHv]
    refine sr2lnkrtTuChB8_col xv (by omega) (sr2lnkrtTuChB8_keep (by omega) hEP (by omega) (by omega))
      (fun τ hτ => Po.hCx τ hτ) (hCW xv ?_) (by omega)
    intro τ hτ; have := R.hxT τ hτ; simp [sr2lnkrtTuChB8Cl, hτ, sr2lnkrtTuLayHv] at this; omega
  · dsimp only [sr2lnkrtTuLayHv]
    refine sr2lnkrtTuChB8_col κv (by omega) (sr2lnkrtTuChB8_keep (by omega) hEP (by omega) (by omega))
      (fun τ hτ => Po.hCk τ hτ) (hCW κv ?_) (by omega)
    intro τ hτ; have := R.hκF τ hτ; simp [sr2lnkrtTuChB8Cl, hτ, sr2lnkrtTuLayHv] at this; omega
  · dsimp only [sr2lnkrtTuLayHv]
    refine sr2lnkrtTuChB8_col bv (by omega) (sr2lnkrtTuChB8_keep (by omega) hEP (by omega) (by omega))
      (fun τ hτ => Po.hCb τ hτ) (hCW bv ?_) (by omega)
    intro τ hτ; have := R.hbb τ hτ; simp [sr2lnkrtTuChB8Cl, hτ, sr2lnkrtTuLayHv] at this; omega
  · dsimp only [sr2lnkrtTuLayHv]
    refine sr2lnkrtTuChB8_col lv (by omega) (sr2lnkrtTuChB8_keep (by omega) hEP (by omega) (by omega))
      (fun τ hτ => Po.hCl τ hτ) (hCW lv ?_) (by omega)
    intro τ hτ; have := R.hlT τ hτ; simp [sr2lnkrtTuChB8Cl, hτ, sr2lnkrtTuLayHv] at this; omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: chaining the stages (`ModSr2LayNestedKindRamTuInCh`)

Prefix `sr2lnkrtTuInCh`. Generic. After a stage `(A, n, H)` with post `sr2lnkrtTuKPost`:
* **`sr2lnkrtTuInCh_ext`**: the memory still agrees with the start memory outside the layout (`Sr2lnkrtTuExt`);
* **`sr2lnkrtTuInCh_col`**: the table `A` holds `val` and is a column (`Sr2lnkrtTuInCol`) for the next stage;
* **`sr2lnkrtTuInCh_keep`**: a table that held `y` before the stage still holds it after (the stage's table and header
  are disjoint from it).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkrtTuInCh_ext {PB D B0 E A n H : ℕ} {μ0 μ μ' : ℕ → ℤ} {hv : List ℕ} {val : ℕ → ℕ} {r : ℤ}
    (hx : Sr2lnkrtTuExt PB D B0 E μ0 μ) (hA : B0 ≤ A ∧ A + n ≤ E) (hH : B0 ≤ H ∧ H + hv.length ≤ E)
    (hP : sr2lnkrtTuKPost PB D A n H hv val μ r μ') : Sr2lnkrtTuExt PB D B0 E μ0 μ' := by
  intro x hxO hxe
  rw [hP.2.2.2 x hxO (by omega) (by omega)]
  exact hx x hxO hxe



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
# Nested kind RAM, wTups: transporting the front-chain post over a later stage (`ModSr2LayNestedKindRamTuChB10`)

Prefix `sr2lnkrtTuChB10`. Generic. **`sr2lnkrtTuChB10_step`**: if a stage with header `B0` and table `(A, n)`,
`RCL ≤ A`, `A + n ≤ LayEnd`, ran from memory `μ` satisfying `Sr2lnkrtTuChAPost`, then `μ'` satisfies it too.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkrtTuChB10_cell {a b β k nB : ℕ} (hβ : β < nB) (hk : k < 3) (hab : a + 1 ≤ b) :
    a * (3 * nB) + 3 * β + k < b * (3 * nB) := by
  have h1 : (a + 1) * (3 * nB) ≤ b * (3 * nB) := Nat.mul_le_mul_right _ hab
  nlinarith

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuChB10_step {PB D B0 E : ℕ} {μ0 μ μ' : ℕ → ℤ} {z : Sr2lnkrtTuSz}
    {P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ}
    {off noff pj cr cn cj : ℕ → ℕ} {qf xv κv bv lv dw k1 : ℕ → ℕ} {mkT mkX : ℕ → ℕ → ℕ}
    {wd nd : ℕ → ℕ → ℕ → ℕ → ℕ}
    (Po : Sr2lnkrtTuChAPost PB D B0 E μ0 μ (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) z
      off noff pj qf xv κv bv lv dw k1 mkT mkX wd nd cr cn cj)
    (hEP : E ≤ PB) (hB0 : B0 ≤ E)
    {A n r : ℕ} {hv : List ℕ} {val : ℕ → ℕ} (hP : sr2lnkrtTuKPost PB D A n B0 hv val μ r μ')
    (hhv : hv.length = sr2lnkrtTuLayK) (hAs : sr2lnkrtTuLayRCL B0 z ≤ A) (hAE : A + n ≤ sr2lnkrtTuLayEnd B0 z)
    (hMK : z.nMK = nF * z.nI) (hnW : z.nW = 3 * nB) :
    Sr2lnkrtTuChAPost PB D B0 E μ0 μ' (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) z
      off noff pj qf xv κv bv lv dw k1 mkT mkX wd nd cr cn cj := by
  have lay := sr2lnkrtTuLay_mono B0 z
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩ := lay
  have hE := Po.lay.1
  have hE2 := sr2lnkrtTuChAE_eq B0 z
  have eCk : sr2lnkrtTuLayCk B0 z = sr2lnkrtTuLayCx B0 z + z.nT := rfl
  have eCb : sr2lnkrtTuLayCb B0 z = sr2lnkrtTuLayCk B0 z + z.nT := rfl
  have eCl : sr2lnkrtTuLayCl B0 z = sr2lnkrtTuLayCb B0 z + z.nT := rfl
  have eCd : sr2lnkrtTuLayCd B0 z = sr2lnkrtTuLayCl B0 z + z.nT := rfl
  have eCk1 : sr2lnkrtTuLayCk1 B0 z = sr2lnkrtTuLayCd B0 z + z.nT := rfl
  have eRCL : sr2lnkrtTuLayRCL B0 z = sr2lnkrtTuLayMKX B0 z + z.nMK := rfl
  have eON : sr2lnkrtTuChAID B0 z = sr2lnkrtTuLayDWE B0 z + z.nE * z.nW := rfl
  have eCR : sr2lnkrtTuChACR B0 z = sr2lnkrtTuLayDWE B0 z + z.nE * z.nW + (z.nT + 1) := rfl
  have eCN : sr2lnkrtTuChACN B0 z = sr2lnkrtTuChACR B0 z + z.nT := rfl
  have eCJ : sr2lnkrtTuChACJ B0 z = sr2lnkrtTuChACN B0 z + z.nT := rfl
  have eONES : sr2lnkrtTuChAONES B0 z = sr2lnkrtTuChACJ B0 z + z.nT := rfl
  have hCJE : sr2lnkrtTuChAONES B0 z + (z.nT + 1) = sr2lnkrtTuLayWB B0 z := by
    simp only [sr2lnkrtTuChAONES, sr2lnkrtTuChACJ, sr2lnkrtTuChACN, sr2lnkrtTuChACR, sr2lnkrtTuChAID, sr2lnkrtTuLayWB]; ring
  have tr : ∀ x, B0 + sr2lnkrtTuLayK ≤ x → x < E → (x < sr2lnkrtTuLayRCL B0 z ∨ sr2lnkrtTuLayEnd B0 z ≤ x) →
      μ' x = μ x := by
    intro x h1 h2 h3
    refine hP.2.2.2 x (Or.inl (by omega)) (Or.inr (by omega)) ?_
    rcases h3 with h3 | h3
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hnT : (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR).nT = z.nT := rfl
  have hKmul : ∀ κ g, κ < nF → g < z.nI → κ * z.nI + g < nF * z.nI := by
    intro κ g hκ hg
    have h2 : (κ + 1) * z.nI ≤ nF * z.nI := Nat.mul_le_mul_right _ hκ
    nlinarith
  have hext := sr2lnkrtTuInCh_ext (A := A) (n := n) (H := B0) Po.ext (by omega) (by rw [hhv]; omega) hP
  refine ⟨hext, Po.lay, Po.offMono, Po.off0, Po.offEnd, Po.noffMono, Po.noff0, Po.noffEnd,
    Po.pjMono, Po.pj0, Po.pjEnd, ?_, ?_, ?_, ?_, Po.offStep, Po.noffStep, Po.pjStep, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    exact (tr (sr2lnkrtTuLayOW B0 + τ) (by omega) (by omega) (by omega)).trans (Po.hOW τ hτ)
  · intro τ hτ
    exact (tr (sr2lnkrtTuChACR B0 z + τ) (by omega) (by omega) (by omega)).trans (Po.hCR τ hτ)
  · intro τ hτ
    exact (tr (sr2lnkrtTuChACN B0 z + τ) (by omega) (by omega) (by omega)).trans (Po.hCN τ hτ)
  · intro τ hτ
    exact (tr (sr2lnkrtTuChACJ B0 z + τ) (by omega) (by omega) (by omega)).trans (Po.hCJ τ hτ)
  · intro τ hτ
    exact (tr (sr2lnkrtTuLayON B0 z + τ) (by omega) (by omega) (by omega)).trans (Po.hON τ hτ)
  · intro τ hτ
    exact (tr (sr2lnkrtTuLayOJ B0 z + τ) (by omega) (by omega) (by omega)).trans (Po.hOJ τ hτ)
  · intro τ hτ
    exact (tr (sr2lnkrtTuLayREP B0 z + τ) (by omega) (by omega) (by omega)).trans (Po.hREP τ hτ)
  · intro τ hτ
    exact (tr (sr2lnkrtTuLayCx B0 z + τ) (by omega) (by omega) (by omega)).trans (Po.hCx τ hτ)
  · intro τ hτ
    exact (tr (sr2lnkrtTuLayCk B0 z + τ) (by omega) (by omega) (by omega)).trans (Po.hCk τ hτ)
  · intro τ hτ
    exact (tr (sr2lnkrtTuLayCb B0 z + τ) (by omega) (by omega) (by omega)).trans (Po.hCb τ hτ)
  · intro τ hτ
    exact (tr (sr2lnkrtTuLayCl B0 z + τ) (by omega) (by omega) (by omega)).trans (Po.hCl τ hτ)
  · intro τ hτ
    exact (tr (sr2lnkrtTuLayCd B0 z + τ) (by omega) (by omega) (by omega)).trans (Po.hCd τ hτ)
  · intro τ hτ
    exact (tr (sr2lnkrtTuLayCk1 B0 z + τ) (by omega) (by omega) (by omega)).trans (Po.hCk1 τ hτ)
  · intro κ hκ g hg
    have := hKmul κ g hκ hg
    exact (tr (sr2lnkrtTuLayMKT B0 z + (κ * z.nI + g)) (by omega) (by omega) (by omega)).trans (Po.hMKT κ hκ g hg)
  · intro κ hκ g hg
    have := hKmul κ g hκ hg
    exact (tr (sr2lnkrtTuLayMKX B0 z + (κ * z.nI + g)) (by omega) (by omega) (by omega)).trans (Po.hMKX κ hκ g hg)
  · intro τ hτ ρ hρ β hβ k hk
    have h1 := sr2lnkrtTuChB10_cell (nB := nB) (a := off τ + ρ) (b := z.totW) hβ hk (by
      have := Po.offMono (show τ + 1 ≤ z.nT from hτ); have h3 := Po.offEnd; simp only [hnT] at h3; omega)
    have h3 : off τ + ρ + 1 ≤ z.totW := by
      have := Po.offMono (show τ + 1 ≤ z.nT from hτ); have h3 := Po.offEnd; simp only [hnT] at h3; omega
    have h4 : sr2lnkrtTuLayWB B0 z + z.totW * (3 * nB) ≤ sr2lnkrtTuLayNB B0 z := by
      rw [← hnW, Nat.mul_comm]; exact m8
    have := (tr (sr2lnkrtTuLayWB B0 z + (off τ + ρ) * (3 * nB) + 3 * β + k) (by omega) (by omega) (by omega))
    exact this.trans (Po.hWB τ hτ ρ hρ β hβ k hk)
  · intro τ hτ ρ hρ β hβ k hk
    have h1 := sr2lnkrtTuChB10_cell (nB := nB) (a := noff τ + ρ) (b := z.totN) hβ hk (by
      have := Po.noffMono (show τ + 1 ≤ z.nT from hτ); have h3 := Po.noffEnd; simp only [hnT] at h3; omega)
    have h4 : sr2lnkrtTuLayNB B0 z + z.totN * (3 * nB) ≤ sr2lnkrtTuLayMKT B0 z := by
      rw [← hnW, Nat.mul_comm]; exact m9
    have := (tr (sr2lnkrtTuLayNB B0 z + (noff τ + ρ) * (3 * nB) + 3 * β + k) (by omega) (by omega) (by omega))
    exact this.trans (Po.hNB τ hτ ρ hρ β hβ k hk)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the JOF stage at the instance (`ModSr2LayNestedKindRamTuChB12`)

Prefix `sr2lnkrtTuChB12`. Generic. The pool-decode value `sr2lnkrtTuChB12Dp` (pool `nktPool` encoding, rule
`sr2lnkrtTuDpIR_rule` over `NB`, `noff`, `NO`) feeds `sr2lnkrtTuChBJof_meets` with `off := pj` (header slot 0 = `LayOJ`),
`dv = 1`, table `LayJOF`, columns `Cl Ck1 Cb Cl`. Bundle `Sr2lnkrtTuChB12I` = the numeric facts.
-/

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

/-- The pool-decode value (the `dpv` of the JOF stage). -/
def sr2lnkrtTuChB12Dp (Λ : Sr2lnkrexrL) (FA FT : Sr2lnkrexrF) (Tab Meta FTl OTl : List ℕ) (h : Sr2lnkrtTuHv)
    (ks dg : ℕ → ℕ) (xv κv : ℕ → ℕ) (nd : ℕ → ℕ → ℕ → ℕ → ℕ) (τ ρ : ℕ) : ℕ :=
  sr2itEncS (FA.bs Λ h.t h.Kc ks) (fun i => sr2lnkrtEdXAV Tab Meta (FT.bs Λ h.t h.Kc ks) FTl OTl Λ.G h.Kc
    h.nTg h.nF h.nB (xv τ) (κv τ) (nd τ (ρ / h.SL / h.AO)) dg i % (FA.bs Λ h.t h.Kc ks).getD i 1)
    + h.PA * (ρ / h.SL % h.AO)


/-- The big bound of the JOF stage. -/
def sr2lnkrtTuChB12Mn (Λ : Sr2lnkrexrL) (FA : Sr2lnkrexrF) (h : Sr2lnkrtTuHv) (ks : ℕ → ℕ) (noff pj : ℕ → ℕ)
    (m : ℕ) : ℕ :=
  max (h.FR + (3 * m + 3 * noff m + noff m * (3 * h.nB) + 2 * h.nTg + 2 * h.nF + 6 * h.nB + h.Kc + Λ.G +
    3 * pj m + h.SL + h.AO + h.PA * h.AO + h.PA + (FA.bs Λ h.t h.Kc ks).prod + 30)) (max (h.NB + (3 * m + 3 * noff m + noff m * (3 * h.nB) + 2 * h.nTg + 2 * h.nF + 6 * h.nB + h.Kc + Λ.G +
    3 * pj m + h.SL + h.AO + h.PA * h.AO + h.PA + (FA.bs Λ h.t h.Kc ks).prod + 30)) (h.NO + (3 * m + 3 * noff m + noff m * (3 * h.nB) + 2 * h.nTg + 2 * h.nF + 6 * h.nB + h.Kc + Λ.G +
    3 * pj m + h.SL + h.AO + h.PA * h.AO + h.PA + (FA.bs Λ h.t h.Kc ks).prod + 30)))

/-- **Stage-independent facts of the JOF stage.** -/
structure Sr2lnkrtTuChB12I (W : ℤ) (S : ℕ) (Λ : Sr2lnkrexrL) (FA FT : Sr2lnkrexrF) (Tab Meta FTl OTl : List ℕ)
    (h : Sr2lnkrtTuHv) (ks : ℕ → ℕ) (noff pj cn cj : ℕ → ℕ) (m : ℕ) (J Dm Wm Rm M wm wmV wf : ℕ)
    (xv κv bv : ℕ → ℕ) (nd : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop where
  HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M
  MW : (M : ℤ) ≤ W
  SM : S ≤ M
  hJ : 6 * Λ.G ≤ J
  hFT : FT.nk = 2
  hFA : FA.nk = 5
  hnW : h.nW = 3 * h.nB
  hSL1 : 1 ≤ h.SL
  hAO1 : 1 ≤ h.AO
  hcj : ∀ τ < m, cj τ = h.SL * (h.AO * cn τ)
  hxT : ∀ τ < m, xv τ < h.nTg
  hκF : ∀ τ < m, κv τ < h.nF
  hbb : ∀ τ < m, bv τ ≤ 1
  hwl : ∀ y ∈ FT.wl, y ≤ wm
  hwlV : ∀ y ∈ FA.wl, y ≤ wmV
  hWD : ((16 * (sr2lnkrexrB (h.t * Λ.G * h.Kc * FT.nk) h.Kc Λ.G FT.nk FT.wl.length wm +
      h.t * Λ.G * h.Kc * FT.nk + h.t * Λ.G * h.Kc + h.t * Λ.G + h.t + (FT.bs Λ h.t h.Kc ks).prod + h.nTg + 4) : ℕ) : ℤ)
        ≤ W
  hdD : ∀ x < h.nTg, ∀ j, incSplitDigit (FT.bs Λ h.t h.Kc ks) x j ≤ Dm
  hWV : ((sr2lnkrexrB (h.t * Λ.G * h.Kc * FA.nk) h.Kc Λ.G FA.nk FA.wl.length wmV +
      h.t * Λ.G * h.Kc * FA.nk + h.t * Λ.G * h.Kc + h.t * Λ.G + h.t + (FA.bs Λ h.t h.Kc ks).prod + (Wm + Dm) : ℕ) : ℤ)
        ≤ W
  hFTl : ∀ y ∈ FTl, y ≤ wf
  hOTl : ∀ y ∈ OTl, y ≤ wf
  hwf : 16 * (Wm + 2 ^ wf + 2) + 2 ^ wf + wf + 1 + FTl.length + OTl.length ≤ M
  ndW : ∀ τ ρ β k, nd τ ρ β k ≤ Wm
  big : sr2lnkrtTuChB12Mn Λ FA h ks noff pj m ≤ M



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
# Nested kind RAM, wTups front end: the representative edges (`ModSr2LayNestedKindRamTuRp`)

Prefix `sr2lnkrtTuRp`. Generic.

The scatter `REP[τ(q)] := q` over the edges `q < nE` of the wEdges table (`τ(q)` = word
`EDG + 1 + 5q + 4`), run by `sr2lnkrtTuXs_meets` with the address expression
`sr2lnkrtTuRpAE` (header `μ H = EDG`) and the value expression `v 2`
(**`Sr2lnkrexG.sr2lnkrtTuRp_A`**, **`Sr2lnkrexG.sr2lnkrtTuRp_V`**). Last write wins, so
`REP[τ]` is *some* edge of tuple `τ` (**`sr2lnkrtTuRp_some`**).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- The address `τ(i)` (header word `0` = EDG). -/
def sr2lnkrtTuRpAE : Sr2lnkrexE :=
  ld (add (add (add (ld (v 0)) (c 1)) (mul (c 5) (v 2))) (c 4))

/-- **Last write wins**: the cell holds the value of some writer. -/
theorem sr2lnkrtTuRp_some {adr : ℕ → ℕ} {val : ℕ → ℤ} {c0 : ℕ → ℤ} {x : ℕ} :
    ∀ n, (∃ i < n, adr i = x) → ∃ i < n, adr i = x ∧ sr2lnkrtTuSvC adr val c0 n x = val i
  | 0, ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)
  | n + 1, ⟨i, hi, hx⟩ => by
    simp only [sr2lnkrtTuSvC]
    by_cases h : adr n = x
    · exact ⟨n, Nat.lt_succ_self n, h, by rw [if_pos h]⟩
    · rw [if_neg h]
      have hin : i < n := by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | h'
        · exact h'
        · subst h'; exact absurd hx h
      obtain ⟨j, hj, hj1, hj2⟩ := sr2lnkrtTuRp_some n ⟨i, hin, hx⟩
      exact ⟨j, by omega, hj1, hj2⟩

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 1000000 in
/-- **The address rule.** -/
theorem sr2lnkrtTuRp_A {H EDG i τ : ℕ} (hH : H < PB) (hPS : PB ≤ S) (hSW : (S : ℤ) ≤ W)
    (hW8 : (8 : ℤ) ≤ W) (h0 : ν H = EDG) (hA : EDG + 1 + 5 * i + 4 < PB)
    (hτ : ν (EDG + 1 + 5 * i + 4) = τ) (hτW : (τ : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lnkrtTuRpAE [H, PB, i] τ 200 := by
  have hWn : ∀ x < PB, (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast (show x ≤ S by omega)) hSW
  have vH := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := [H, PB, i]) (k := 0)
    (y := H) (by simp) rfl (hWn H hH)
  have vi := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := [H, PB, i]) (k := 2)
    (y := i) (by simp) rfl (hWn i (by omega))
  have l0 := ldv vH (by omega) (Or.inl hH) h0 (hWn EDG (by omega))
  have a1 := add l0 (c (by omega : ((1 : ℕ) : ℤ) ≤ W)) (hWn _ (by omega))
  have a2 := add a1 (mul (c (by omega : ((5 : ℕ) : ℤ) ≤ W)) vi (hWn _ (by omega))) (hWn _ (by omega))
  have a3 := add a2 (c (by omega : ((4 : ℕ) : ℤ) ≤ W)) (hWn _ hA)
  unfold sr2lnkrtTuRpAE
  exact (ldv a3 (by omega) (Or.inl hA) hτ hτW).mono (by omega)

/-- **The value rule.** -/
theorem sr2lnkrtTuRp_V {H i : ℕ} (hiW : (i : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.v 2) [H, PB, i] i 15 :=
  vat (by simp) rfl hiW

end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups front end: the REP stage (`ModSr2LayNestedKindRamTuQr`)

Prefix `sr2lnkrtTuQr`. Generic.

The stage `sr2lake3sStBody fp 1` (header `[EDG]` at `H`) runs the expression scatter
`sr2lnkrtTuSvBody q₁ q₂` with the address `sr2lnkrtTuRpAE` (word `EDG + 1 + 5i + 4` = `τ(i)`)
and the value `v 2` (= `i`). **`sr2lnkrtTuQr_meets`**: afterwards `REP[τ]` is an edge of `τ`,
for every `τ < nT` that has one. Frame: every cell below `PB` except `H` and `[REP, REP + nT)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Time of the REP stage. -/
def sr2lnkrtTuQrT (nE : ℕ) : ℕ := sr2lnkrtTuXsT nE 200 + 10 * 1 + 20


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
# Nested kind RAM, wTups chain A: the scatter and the REP stage with the full frame (`ModSr2LayNestedKindRamTuChAQz`)

Prefix `sr2lnkrtTuChAQz`. The scatter loop (`sr2lnkrtTuSv_meets`) and the REP stage (`sr2lnkrtTuQr_meets`) keep only
the cells below `PB`; here they keep every cell of an arbitrary predicate `O` outside the table (for the chain:
`sr2lnkrtTuXzO PB D`, so the radix parameter copy above the block survives and `Sr2lnkrtTuExt` is preserved).
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 2000000 in
/-- **The call-scatter loop with values.** -/
theorem sr2lnkrtTuChAQz_sv {lim : Limits} {P : Program} {p d q₁ q₂ : ℕ} (O : ℕ → Prop)
    (hp : P[p]? = some (sr2lnkrtTuSvBody q₁ q₂)) {μ : ℕ → ℤ} {A n K H PB tq : ℕ}
    (adr : ℕ → ℕ) (val : ℕ → ℤ)
    (hAO : ∀ x < K, O (A + x)) (hAS : A + K ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hnw : (n : ℤ) ≤ lim.word) (hd : d < lim.depth) (hadr : ∀ i < n, adr i < K)
    (hq₁ : ∀ i < n, ∀ μc : ℕ → ℤ, (∀ x, O x → (x < A ∨ A + K ≤ x) → μc x = μ x) →
      Meets lim P q₁ (d + 1) [(H : ℤ), (PB : ℤ), (i : ℤ)] μc tq
        fun r μ'' => r = (adr i : ℤ) ∧ ∀ x, O x → μ'' x = μc x)
    (hq₂ : ∀ i < n, ∀ μc : ℕ → ℤ, (∀ x, O x → (x < A ∨ A + K ≤ x) → μc x = μ x) →
      Meets lim P q₂ (d + 1) [(H : ℤ), (PB : ℤ), (i : ℤ)] μc tq
        fun r μ'' => r = val i ∧ ∀ x, O x → μ'' x = μc x) :
    Meets lim P p d [(A : ℤ), (n : ℤ), (H : ℤ), (PB : ℤ)] μ (sr2lnkrtTuSvT n tq) fun r μ' =>
      r = 0 ∧ (∀ x < K, μ' (A + x) = sr2lnkrtTuSvC adr val (fun x => μ (A + x)) n x) ∧
        ∀ x, O x → (x < A ∨ A + K ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  set L : List ℤ := [(A : ℤ), (n : ℤ), (H : ℤ), (PB : ℤ)] with hL
  let I : ℕ → State → Prop := fun i σ => (∀ t < 4, σ.loc t = L.getD t 0) ∧
    (∀ x < K, σ.mem (A + x) = sr2lnkrtTuSvC adr val (fun x => μ (A + x)) i x) ∧
    (∀ x, O x → (x < A ∨ A + K ≤ x) → σ.mem x = μ x)
  refine Ends.next (n * (2 * tq + 39) + 6)
    (Ends.forVar I n (fun _ => 2 * tq + 31) ?start ?round ?done ?bound hnw ?time) (by
      unfold sr2lnkrtTuSvT; simp [Expr.cost]
      have : n * (2 * tq + 40) = n * (2 * tq + 39) + n := by ring
      omega)
  case time =>
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    nlinarith
  case start =>
    refine ⟨fun t ht => ?_, fun x _ => rfl, fun x _ _ => rfl⟩
    simp only [Function.update_apply]
    rw [if_neg (by omega)]; rfl
  case bound =>
    rintro j σ - - ⟨hl, -, -⟩
    have h1 := hl 1 (by norm_num)
    exact ⟨trivial, by simpa [Expr.val, hL] using h1⟩
  case done =>
    rintro σ - ⟨-, hw, hfr⟩
    obtain ⟨loc, μc⟩ := σ
    exact Ends.setLast ⟨by simp [Expr.val], hw, hfr⟩ (by simp [Expr.Safe]; omega)
      (by unfold sr2lnkrtTuSvT; simp [Expr.cost]
          have : n * (2 * tq + 40) = n * (2 * tq + 39) + n := by ring
          omega)
  case round =>
    rintro j σ hj h4 ⟨hl, hw, hfr⟩
    obtain ⟨loc, μc⟩ := σ
    simp only at h4 hl hw hfr
    have h0 : loc 0 = A := by simpa [hL] using hl 0 (by norm_num)
    have h1 : loc 1 = n := by simpa [hL] using hl 1 (by norm_num)
    have h2 : loc 2 = H := by simpa [hL] using hl 2 (by norm_num)
    have h3 : loc 3 = PB := by simpa [hL] using hl 3 (by norm_num)
    refine Ends.callThen (hq₁ j hj μc hfr) (fun r μ₁ ⟨hr, hk₁⟩ => ?_)
      ⟨by simp, by simp [Expr.val, h2, h3, h4]⟩ hd (by simp [Expr.cost]; omega)
    subst hr
    have hfr₁ : ∀ x, O x → (x < A ∨ A + K ≤ x) → μ₁ x = μ x := fun x hx hx' =>
      (hk₁ x hx).trans (hfr x hx hx')
    refine Ends.callThen (hq₂ j hj μ₁ hfr₁) (fun r μ₂ ⟨hr, hk₂⟩ => ?_)
      ⟨by simp, by simp [Expr.val, Function.update_apply, h2, h3, h4]⟩ hd
      (by simp [Expr.cost]; omega)
    subst hr
    have hAj : A + adr j < lim.space := by have := hadr j hj; omega
    refine Ends.storeLast ?_ ⟨⟨trivial, trivial, ?_⟩, trivial, ?_⟩ (by simp [Expr.cost]; omega)
    · have ea : ((v 0 +' v 5).val ⟨Function.update (Function.update loc 5 (adr j : ℤ)) 6 (val j),
          μ₂⟩).toNat = A + adr j := by
        simp only [Expr.val, Op.eval, Function.update_apply]
        simp [h0]
      have ee : (v 6).val ⟨Function.update (Function.update loc 5 (adr j : ℤ)) 6 (val j), μ₂⟩ =
          val j := by
        simp [Expr.val]
      rw [ea, ee]
      refine ⟨by simp [Function.update_apply, h4], fun t ht => ?_, fun x hx => ?_,
        fun x hx hx' => ?_⟩
      · simp only [Function.update_apply]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact hl t ht
      · simp only [Function.update_apply, sr2lnkrtTuSvC]
        by_cases h : adr j = x
        · subst h; simp
        · rw [if_neg (by omega), if_neg h, hk₂ _ (hAO x hx), hk₁ _ (hAO x hx)]; exact hw x hx
      · simp only [Function.update_apply]
        rw [if_neg (by have := hadr j hj; omega), hk₂ x hx, hk₁ x hx]; exact hfr x hx hx'
    · simp only [Expr.val, Op.eval, Function.update_apply, abs_le]
      simp [h0]; constructor <;> push_cast <;> omega
    · simp only [Limits.Addr, Expr.val, Op.eval, Function.update_apply]
      simp [h0]; constructor <;> push_cast <;> omega



theorem sr2lnkrtTuChAQz_call {lim : Limits} {P : Program} {q iDiv iPow iLog D d : ℕ}
    {e : Sr2lnkrexE} (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog e))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μc : ℕ → ℤ} {H PB i tq y : ℕ}
    (hD : 3 + sr2lnkrexDep e ≤ D) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hG : Sr2lnkrexG lim.word lim.space PB D (sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc)
      e [H, PB, i] y tq) :
    Meets lim P q (d + 1) [(H : ℤ), (PB : ℤ), (i : ℤ)] μc (10 * 3 + tq + 10)
      fun r μ'' => r = (y : ℤ) ∧ ∀ x, sr2lnkrtTuXzO PB D x → μ'' x = μc x := by
  set args : List ℤ := [(H : ℤ), (PB : ℤ), (i : ℤ)] with hargs
  have henv : args.map Int.toNat = [H, PB, i] := by simp [hargs]
  have hcall := sr2lnkrtEdRx_meetsZ (lim := lim) (P := P) (dp := d + 1) (p := q) (na := 3) (pb := 1)
    (PB := PB) (D := D) (e := e) (args := args) (μ := μc) hq hdiv hpow hlog
    (by simp [hargs]) (by norm_num) (by simp [hargs]) hD hsp hsw hd
    (by
      intro a ha
      simp only [hargs, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> positivity)
    (by rw [henv]; exact hG.2.1)
  rw [henv, hG.1] at hcall
  exact hcall.mono (by have := hG.2.2; omega) fun r μ'' ⟨h1, h2⟩ => ⟨h1, fun x hx => h2 x hx⟩

set_option maxHeartbeats 1000000 in
/-- **The expression scatter with the full frame.** -/
theorem sr2lnkrtTuChAQz_xs {lim : Limits} {P : Program} {p d q₁ q₂ iDiv iPow iLog D : ℕ}
    {e₁ e₂ : Sr2lnkrexE} (hp : P[p]? = some (sr2lnkrtTuSvBody q₁ q₂))
    (hq₁ : P[q₁]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog e₁))
    (hq₂ : P[q₂]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog e₂))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A n K H PB tq : ℕ}
    (adr val : ℕ → ℕ) (hAO : A + K ≤ PB ∨ PB + D ≤ A) (hAS : A + K ≤ lim.space)
    (hD₁ : 3 + sr2lnkrexDep e₁ ≤ D)
    (hD₂ : 3 + sr2lnkrexDep e₂ ≤ D) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hnw : (n : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hadr : ∀ i < n, adr i < K)
    (hG : ∀ i < n, ∀ ν : ℕ → ℤ, (∀ x, sr2lnkrtTuXzO PB D x → (x < A ∨ A + K ≤ x) → ν x = μ x) →
      Sr2lnkrexG lim.word lim.space PB D ν e₁ [H, PB, i] (adr i) tq ∧
        Sr2lnkrexG lim.word lim.space PB D ν e₂ [H, PB, i] (val i) tq) :
    Meets lim P p d [(A : ℤ), (n : ℤ), (H : ℤ), (PB : ℤ)] μ (sr2lnkrtTuXsT n tq) fun r μ' =>
      r = 0 ∧ (∀ x < K, μ' (A + x) =
          sr2lnkrtTuSvC adr (fun i => (val i : ℤ)) (fun x => μ (A + x)) n x) ∧
        ∀ x, sr2lnkrtTuXzO PB D x → (x < A ∨ A + K ≤ x) → μ' x = μ x := by
  have hin : ∀ (i : ℕ) (μc : ℕ → ℤ), ∀ x, sr2lnkrtTuXzO PB D x →
      sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc x = μc x := fun _ _ x hx => by
    apply sr2lnkrtEd_in_out
    unfold sr2lnkrtTuXzO at hx
    simp; omega
  refine sr2lnkrtTuChAQz_sv (K := K) _ hp adr (fun i => (val i : ℤ)) (fun x hx => by
      unfold sr2lnkrtTuXzO; omega) hAS hsw hnw (by omega) hadr ?_ ?_
  · intro i hi μc hfr
    exact sr2lnkrtTuChAQz_call hq₁ hdiv hpow hlog hD₁ hsp hsw hd
      (hG i hi _ fun x hx hx' => by rw [hin i μc x hx]; exact hfr x hx hx').1
  · intro i hi μc hfr
    exact sr2lnkrtTuChAQz_call hq₂ hdiv hpow hlog hD₂ hsp hsw hd
      (hG i hi _ fun x hx hx' => by rw [hin i μc x hx]; exact hfr x hx hx').2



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
# Nested kind RAM, wTups: the INV scatter with the full frame (`ModSr2LayNestedKindRamTuChB14`)

Prefix `sr2lnkrtTuChB14`. `sr2lnkrtTuChB14Ji_meets` = `sr2lnkrtTuJi_meets` with the `sr2lnkrtTuXzO` frame
(`sr2lnkrtTuChAQz_xs`), so that `Sr2lnkrtTuExt` survives the INV stage.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {numJ nPv : ℕ} (π : Fin numJ → Fin nPv)

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuChB14Ji_meets {lim : Limits} {P : Program} {p d q₁ q₂ iDiv iPow iLog D : ℕ}
    (hp : P[p]? = some (sr2lnkrtTuSvBody q₁ q₂))
    (hq₁ : P[q₁]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuJiAdE))
    (hq₂ : P[q₂]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuJiValE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A H PB POOL nP' : ℕ}
    (hD₁ : 3 + sr2lnkrexDep sr2lnkrtTuJiAdE ≤ D) (hD₂ : 3 + sr2lnkrexDep sr2lnkrtTuJiValE ≤ D)
    (hAP : A + (numJ / nP' + 1) * nPv ≤ PB) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hnw : (numJ : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hnP : 1 ≤ nP')
    (hW : (((numJ / nP' + 1) * nPv + lim.space + 16 * (numJ + nP' + nPv + 8) : ℕ) : ℤ) ≤ lim.word)
    (hHd : ∀ s < 4, μ (H + s) = (([POOL, numJ, nP', nPv] : List ℕ).getD s 0 : ℤ) ∧ H + s < PB ∧
      (H + s < A ∨ A + (numJ / nP' + 1) * nPv ≤ H + s))
    (hpool : ∀ j < numJ, μ (POOL + j) = (sr2lnkrtTuJiPv π j : ℤ) ∧ POOL + j < PB ∧
      (POOL + j < A ∨ A + (numJ / nP' + 1) * nPv ≤ POOL + j))
    (hz : ∀ x < (numJ / nP' + 1) * nPv, μ (A + x) = 0) :
    Meets lim P p d [(A : ℤ), (numJ : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lnkrtTuXsT numJ (sr2lnkrtTuJiAdT numJ nP'))
      fun r μ' => r = 0 ∧ (∀ s ≤ numJ / nP', ∀ a < nPv, μ' (A + (s * nPv + a)) =
        (((List.finRange numJ).find? fun j => decide ((π j).val = a ∧ j.val / nP' = s)).elim 0
          fun j => j.val + 1 : ℕ)) ∧ ∀ x, sr2lnkrtTuXzO PB D x → (x < A ∨ A + (numJ / nP' + 1) * nPv ≤ x) →
        μ' x = μ x := by
  refine (sr2lnkrtTuChAQz_xs (K := (numJ / nP' + 1) * nPv) (H := H)
    (tq := sr2lnkrtTuJiAdT numJ nP') hp hq₁ hq₂
    hdiv hpow hlog (sr2lnkrtTuJiAd π nP') (fun i => sr2lnkrtTuJiVal (numJ := numJ) i) (Or.inl hAP) (by omega) hD₁ hD₂
    hsp hsw hnw hd (fun i hi => sr2lnkrtTuJi_ad_lt π nP' i hi) ?_).mono le_rfl ?_
  · intro i hi ν hfr
    have hH : ∀ s < 4, ν (H + s) = (([POOL, numJ, nP', nPv] : List ℕ).getD s 0 : ℤ) ∧
        H + s < PB := by
      intro s hs
      obtain ⟨h1, h2, h3⟩ := hHd s hs
      exact ⟨by rw [hfr _ (Or.inl h2) h3]; exact h1, h2⟩
    refine ⟨Sr2lnkrexG.sr2lnkrtTuJi_adE π hH (by omega) hi hnP (fun j hj => ?_) hW, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hpool j hj
      exact ⟨by rw [hfr _ (Or.inl h2) h3]; exact h1, h2⟩
    · have hH1 := hH 1 (by norm_num)
      have hPB1 := (hHd 1 (by norm_num)).2.1
      have hle : ∀ y : ℕ, y ≤ numJ + PB → (y : ℤ) ≤ lim.word := fun y hy => by
        have h2 : (numJ + PB : ℕ) ≤ (numJ / nP' + 1) * nPv + lim.space + 16 * (numJ + nP' + nPv + 8) := by
          have : PB ≤ lim.space := by omega
          omega
        exact le_trans (Int.ofNat_le.mpr (le_trans hy h2)) hW
      refine Sr2lnkrexG.mono (t := 150) ?_ (by unfold sr2lnkrtTuJiAdT; omega)
      exact Sr2lnkrexG.sr2lnkrtTuJi_valE (D := D) (S := lim.space) (PB := PB) (n := numJ) (y := sr2lnkrtTuJiVal (numJ := numJ) i) (by simpa using hH1.1) (by omega) hPB1 (hle (H + 1) (by omega))
        (hle H (by omega)) (hle 1 (by omega)) (hle numJ (by omega)) (hle i (by omega))
        (by unfold sr2lnkrtTuJiVal; omega)
  · rintro r μ' ⟨hr, hc, hk⟩
    refine ⟨hr, fun s hs a ha => ?_, hk⟩
    have hx : s * nPv + a < (numJ / nP' + 1) * nPv := by
      calc _ < (s + 1) * nPv := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have := hc _ hx
    rw [sr2lnkrtTuJi_inv π nP' s a ha _ (by simpa using hz _ hx)] at this
    exact_mod_cast this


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
# Nested kind RAM, wTups: the INV stages (`ModSr2LayNestedKindRamTuChB4`)

Prefix `sr2lnkrtTuChB`. Generic. INV is two stages (header `[POOL, numJ, nP, nPv]` at `H`, as in `sr2lnkrtTuQr_meets`):
* **`sr2lnkrtTuChBInvZ_meets`**: `sr2lake3sStBody fp 4` writing the 4-word header and zeroing `[A, A + K)`,
  `K = (numJ / nP + 1) * nPv` (`sr2lnkrtTuXz_meets` with the constant `0`);
* then **`sr2lnkrtTuJi_meets`** itself (its hypotheses `hHd hz` are the post of `InvZ`: `sr2lnkrtTuChBInvZ_hHd`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Time of the zeroing stage. -/
def sr2lnkrtTuChBInvZT (K : ℕ) : ℕ := sr2lnkrtTuXfT K 10 + 10 * 4 + 20

set_option maxHeartbeats 2000000 in
/-- **The INV zero stage** (writes the Ji header). -/
theorem sr2lnkrtTuChBInvZ_meets {lim : Limits} {P : Program} {p fp d q iDiv iPow iLog D : ℕ}
    (hp : P[p]? = some (sr2lake3sStBody fp 4))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (.c 0)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A H PB POOL numJ nP nPv : ℕ}
    (hAP : A + (numJ / nP + 1) * nPv ≤ PB) (hHs : H + 4 ≤ PB)
    (hD : 3 + sr2lnkrexDep (.c 0) ≤ D) (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hHA : H + 4 ≤ A ∨ A + (numJ / nP + 1) * nPv ≤ H) (hd : d + 2 < lim.depth) :
    Meets lim P p d (sr2lake3sStArgs A ((numJ / nP + 1) * nPv) H PB [POOL, numJ, nP, nPv]) μ
      (sr2lnkrtTuChBInvZT ((numJ / nP + 1) * nPv)) fun r μ' =>
      r = 0 ∧ (∀ s < 4, μ' (H + s) = (([POOL, numJ, nP, nPv] : List ℕ).getD s 0 : ℤ)) ∧
        (∀ x < (numJ / nP + 1) * nPv, μ' (A + x) = 0) ∧
        ∀ x, sr2lnkrtTuXzO PB D x → (x < H ∨ H + 4 ≤ x) → (x < A ∨ A + (numJ / nP + 1) * nPv ≤ x) →
          μ' x = μ x := by
  have hW0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hsw
  have hst := sr2lake3s_st_meets (hv := [POOL, numJ, nP, nPv]) (A := A) (n := (numJ / nP + 1) * nPv)
    (H := H) (PB := PB) (μ := μ) (d := d) (p := p) (fp := fp) (T := sr2lnkrtTuXfT ((numJ / nP + 1) * nPv) 10)
    (R := fun r μ' => r = 0 ∧ (∀ s < 4, μ' (H + s) = (([POOL, numJ, nP, nPv] : List ℕ).getD s 0 : ℤ)) ∧
        (∀ x < (numJ / nP + 1) * nPv, μ' (A + x) = 0) ∧
        ∀ x, sr2lnkrtTuXzO PB D x → (x < H ∨ H + 4 ≤ x) → (x < A ∨ A + (numJ / nP + 1) * nPv ≤ x) →
          μ' x = μ x) hp ?_ (by simp; omega) hsw (by omega)
  · exact hst
  · intro μ1 h1 h1o
    have hz := sr2lnkrtTuXz_meets (lim := lim) (P := P) (p := fp) (d := d + 1) (μ := μ1)
      (A := A) (n := (numJ / nP + 1) * nPv) (H := H) (PB := PB) (tq := 10) hfp hq hdiv hpow hlog
      (fun _ => 0) (Or.inl hAP) (by omega) hD hsp hsw (by omega)
      (fun i hi ν _ _ => Sr2lnkrexG.c (by exact_mod_cast hW0))
    refine hz.mono le_rfl fun r μ' ⟨hr, hc, hk⟩ => ⟨hr, fun s hs => ?_, fun x hx => by simpa using hc x hx, ?_⟩
    · rw [hk (H + s) (by unfold sr2lnkrtTuXzO; omega) ?_]
      · exact h1 s (by simpa using hs)
      · rcases hHA with h | h <;> [left; right] <;> omega
    · intro x hx hxH hxA
      rw [hk x hx hxA]
      exact h1o x (by simpa using hxH)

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
# Nested kind RAM, wTups: the INV chain bookkeeping (`ModSr2LayNestedKindRamTuChB15`)

Prefix `sr2lnkrtTuChB15`. Generic. `sr2lnkrtTuChB15_step_fr`: like `sr2lnkrtTuChB10_step` but from a raw frame fact
`hfr` (the frame of `InvZ` with header length `L = 4`, of `ChB14Ji_meets` with any `L`).
`sr2lnkrtTuChB15_jihyp`: the post of `InvZ` gives the hypotheses `hHd hpool hz` of `ChB14Ji_meets` at the new memory.
-/

namespace APSPResearch.Modular.SharedRows

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuChB15_step_fr {PB D B0 E : ℕ} {μ0 μ μ' : ℕ → ℤ} {z : Sr2lnkrtTuSz}
    {P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ}
    {off noff pj cr cn cj : ℕ → ℕ} {qf xv κv bv lv dw k1 : ℕ → ℕ} {mkT mkX : ℕ → ℕ → ℕ}
    {wd nd : ℕ → ℕ → ℕ → ℕ → ℕ}
    (Po : Sr2lnkrtTuChAPost PB D B0 E μ0 μ (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) z
      off noff pj qf xv κv bv lv dw k1 mkT mkX wd nd cr cn cj)
    (hEP : E ≤ PB) (hB0 : B0 ≤ E)
    {A n L : ℕ} (hfr : ∀ x, sr2lnkrtTuXzO PB D x → (x < B0 ∨ B0 + L ≤ x) → (x < A ∨ A + n ≤ x) → μ' x = μ x)
    (hL : L ≤ sr2lnkrtTuLayK) (hAs : sr2lnkrtTuLayRCL B0 z ≤ A) (hAE : A + n ≤ sr2lnkrtTuLayEnd B0 z)
    (hMK : z.nMK = nF * z.nI) (hnW : z.nW = 3 * nB) :
    Sr2lnkrtTuChAPost PB D B0 E μ0 μ' (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) z
      off noff pj qf xv κv bv lv dw k1 mkT mkX wd nd cr cn cj := by
  have lay := sr2lnkrtTuLay_mono B0 z
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩ := lay
  have hE := Po.lay.1
  have hE2 := sr2lnkrtTuChAE_eq B0 z
  have eCk : sr2lnkrtTuLayCk B0 z = sr2lnkrtTuLayCx B0 z + z.nT := rfl
  have eCb : sr2lnkrtTuLayCb B0 z = sr2lnkrtTuLayCk B0 z + z.nT := rfl
  have eCl : sr2lnkrtTuLayCl B0 z = sr2lnkrtTuLayCb B0 z + z.nT := rfl
  have eCd : sr2lnkrtTuLayCd B0 z = sr2lnkrtTuLayCl B0 z + z.nT := rfl
  have eCk1 : sr2lnkrtTuLayCk1 B0 z = sr2lnkrtTuLayCd B0 z + z.nT := rfl
  have eRCL : sr2lnkrtTuLayRCL B0 z = sr2lnkrtTuLayMKX B0 z + z.nMK := rfl
  have eON : sr2lnkrtTuChAID B0 z = sr2lnkrtTuLayDWE B0 z + z.nE * z.nW := rfl
  have eCR : sr2lnkrtTuChACR B0 z = sr2lnkrtTuLayDWE B0 z + z.nE * z.nW + (z.nT + 1) := rfl
  have eCN : sr2lnkrtTuChACN B0 z = sr2lnkrtTuChACR B0 z + z.nT := rfl
  have eCJ : sr2lnkrtTuChACJ B0 z = sr2lnkrtTuChACN B0 z + z.nT := rfl
  have eONES : sr2lnkrtTuChAONES B0 z = sr2lnkrtTuChACJ B0 z + z.nT := rfl
  have hCJE : sr2lnkrtTuChAONES B0 z + (z.nT + 1) = sr2lnkrtTuLayWB B0 z := by
    simp only [sr2lnkrtTuChAONES, sr2lnkrtTuChACJ, sr2lnkrtTuChACN, sr2lnkrtTuChACR, sr2lnkrtTuChAID, sr2lnkrtTuLayWB]; ring
  have tr : ∀ x, B0 + sr2lnkrtTuLayK ≤ x → x < E → (x < sr2lnkrtTuLayRCL B0 z ∨ sr2lnkrtTuLayEnd B0 z ≤ x) →
      μ' x = μ x := by
    intro x h1 h2 h3
    refine hfr x (Or.inl (by omega)) (Or.inr (by omega)) ?_
    rcases h3 with h3 | h3
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hnT : (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR).nT = z.nT := rfl
  have hKmul : ∀ κ g, κ < nF → g < z.nI → κ * z.nI + g < nF * z.nI := by
    intro κ g hκ hg
    have h2 : (κ + 1) * z.nI ≤ nF * z.nI := Nat.mul_le_mul_right _ hκ
    nlinarith
  have hext : Sr2lnkrtTuExt PB D B0 E μ0 μ' := by
    intro x hx he
    rw [hfr x hx (by omega) (by omega)]
    exact Po.ext x hx he
  refine ⟨hext, Po.lay, Po.offMono, Po.off0, Po.offEnd, Po.noffMono, Po.noff0, Po.noffEnd,
    Po.pjMono, Po.pj0, Po.pjEnd, ?_, ?_, ?_, ?_, Po.offStep, Po.noffStep, Po.pjStep, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    exact (tr (sr2lnkrtTuLayOW B0 + τ) (by omega) (by omega) (by omega)).trans (Po.hOW τ hτ)
  · intro τ hτ
    exact (tr (sr2lnkrtTuChACR B0 z + τ) (by omega) (by omega) (by omega)).trans (Po.hCR τ hτ)
  · intro τ hτ
    exact (tr (sr2lnkrtTuChACN B0 z + τ) (by omega) (by omega) (by omega)).trans (Po.hCN τ hτ)
  · intro τ hτ
    exact (tr (sr2lnkrtTuChACJ B0 z + τ) (by omega) (by omega) (by omega)).trans (Po.hCJ τ hτ)
  · intro τ hτ
    exact (tr (sr2lnkrtTuLayON B0 z + τ) (by omega) (by omega) (by omega)).trans (Po.hON τ hτ)
  · intro τ hτ
    exact (tr (sr2lnkrtTuLayOJ B0 z + τ) (by omega) (by omega) (by omega)).trans (Po.hOJ τ hτ)
  · intro τ hτ
    exact (tr (sr2lnkrtTuLayREP B0 z + τ) (by omega) (by omega) (by omega)).trans (Po.hREP τ hτ)
  · intro τ hτ
    exact (tr (sr2lnkrtTuLayCx B0 z + τ) (by omega) (by omega) (by omega)).trans (Po.hCx τ hτ)
  · intro τ hτ
    exact (tr (sr2lnkrtTuLayCk B0 z + τ) (by omega) (by omega) (by omega)).trans (Po.hCk τ hτ)
  · intro τ hτ
    exact (tr (sr2lnkrtTuLayCb B0 z + τ) (by omega) (by omega) (by omega)).trans (Po.hCb τ hτ)
  · intro τ hτ
    exact (tr (sr2lnkrtTuLayCl B0 z + τ) (by omega) (by omega) (by omega)).trans (Po.hCl τ hτ)
  · intro τ hτ
    exact (tr (sr2lnkrtTuLayCd B0 z + τ) (by omega) (by omega) (by omega)).trans (Po.hCd τ hτ)
  · intro τ hτ
    exact (tr (sr2lnkrtTuLayCk1 B0 z + τ) (by omega) (by omega) (by omega)).trans (Po.hCk1 τ hτ)
  · intro κ hκ g hg
    have := hKmul κ g hκ hg
    exact (tr (sr2lnkrtTuLayMKT B0 z + (κ * z.nI + g)) (by omega) (by omega) (by omega)).trans (Po.hMKT κ hκ g hg)
  · intro κ hκ g hg
    have := hKmul κ g hκ hg
    exact (tr (sr2lnkrtTuLayMKX B0 z + (κ * z.nI + g)) (by omega) (by omega) (by omega)).trans (Po.hMKX κ hκ g hg)
  · intro τ hτ ρ hρ β hβ k hk
    have h1 := sr2lnkrtTuChB10_cell (nB := nB) (a := off τ + ρ) (b := z.totW) hβ hk (by
      have := Po.offMono (show τ + 1 ≤ z.nT from hτ); have h3 := Po.offEnd; simp only [hnT] at h3; omega)
    have h3 : off τ + ρ + 1 ≤ z.totW := by
      have := Po.offMono (show τ + 1 ≤ z.nT from hτ); have h3 := Po.offEnd; simp only [hnT] at h3; omega
    have h4 : sr2lnkrtTuLayWB B0 z + z.totW * (3 * nB) ≤ sr2lnkrtTuLayNB B0 z := by
      rw [← hnW, Nat.mul_comm]; exact m8
    have := (tr (sr2lnkrtTuLayWB B0 z + (off τ + ρ) * (3 * nB) + 3 * β + k) (by omega) (by omega) (by omega))
    exact this.trans (Po.hWB τ hτ ρ hρ β hβ k hk)
  · intro τ hτ ρ hρ β hβ k hk
    have h1 := sr2lnkrtTuChB10_cell (nB := nB) (a := noff τ + ρ) (b := z.totN) hβ hk (by
      have := Po.noffMono (show τ + 1 ≤ z.nT from hτ); have h3 := Po.noffEnd; simp only [hnT] at h3; omega)
    have h4 : sr2lnkrtTuLayNB B0 z + z.totN * (3 * nB) ≤ sr2lnkrtTuLayMKT B0 z := by
      rw [← hnW, Nat.mul_comm]; exact m9
    have := (tr (sr2lnkrtTuLayNB B0 z + (noff τ + ρ) * (3 * nB) + 3 * β + k) (by omega) (by omega) (by omega))
    exact this.trans (Po.hNB τ hτ ρ hρ β hβ k hk)


theorem sr2lnkrtTuChB15_jihyp {numJ nPv nP' : ℕ} (π : Fin numJ → Fin nPv) {PB D A H POOL : ℕ}
    {μ μ1 : ℕ → ℤ}
    (hH1 : ∀ s < 4, μ1 (H + s) = (([POOL, numJ, nP', nPv] : List ℕ).getD s 0 : ℤ))
    (hz1 : ∀ x < (numJ / nP' + 1) * nPv, μ1 (A + x) = 0)
    (hfr : ∀ x, sr2lnkrtTuXzO PB D x → (x < H ∨ H + 4 ≤ x) → (x < A ∨ A + (numJ / nP' + 1) * nPv ≤ x) →
      μ1 x = μ x)
    (hHs : H + 4 ≤ PB) (hHA : H + 4 ≤ A ∨ A + (numJ / nP' + 1) * nPv ≤ H)
    (hpool : ∀ j < numJ, μ (POOL + j) = (sr2lnkrtTuJiPv π j : ℤ) ∧ POOL + j < PB ∧
      (POOL + j < H ∨ H + 4 ≤ POOL + j) ∧ (POOL + j < A ∨ A + (numJ / nP' + 1) * nPv ≤ POOL + j)) :
    (∀ s < 4, μ1 (H + s) = (([POOL, numJ, nP', nPv] : List ℕ).getD s 0 : ℤ) ∧ H + s < PB ∧
      (H + s < A ∨ A + (numJ / nP' + 1) * nPv ≤ H + s)) ∧
    (∀ j < numJ, μ1 (POOL + j) = (sr2lnkrtTuJiPv π j : ℤ) ∧ POOL + j < PB ∧
      (POOL + j < A ∨ A + (numJ / nP' + 1) * nPv ≤ POOL + j)) := by
  refine ⟨fun s hs => ⟨hH1 s hs, by omega, by rcases hHA with h | h <;> [left; right] <;> omega⟩, fun j hj => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hpool j hj
  exact ⟨by rw [hfr _ (Or.inl h2) h3 h4]; exact h1, h2, h4⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups chain A: sequencing constant-argument stage calls (`ModSr2LayNestedKindRamTuChASeq`)

Prefix `sr2lnkrtTuChASeq`. Generic. The front chain is a `Stmt` of `call`s with constant arguments (the stage addresses
are numbers), ending with `set 0 0`. **`sr2lnkrtTuChASeq_cons`**: one stage `Meets lim P p (d+1) args μ T1 R1` followed
by a tail that holds from every state with memory in `R1`. **`sr2lnkrtTuChASeq_last`**: the closing `set 0 (k 0)`.
`Sr2lnkrtTuChATail` is the tail predicate (independent of the locals, which constant-argument calls never read).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The call of stage `p` with constant arguments `args`, result into local 0. -/
def sr2lnkrtTuChASeqCall (p : ℕ) (args : List ℤ) : Stmt := .call p (args.map fun z => k z.toNat) 0

/-- The constant arguments `args` are all non-negative and within the word bound. -/
def Sr2lnkrtTuChASeqOk (W : ℤ) (args : List ℤ) : Prop := ∀ z ∈ args, 0 ≤ z ∧ z ≤ W







end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the whole chain B as ONE `Meets` (`ModSr2LayNestedKindRamTuChBFront`)

Prefix `sr2lnkrtTuChBFr`. **`sr2lnkrtTuChBFront_meets`**: starting from memory `μ` satisfying A's post
`Sr2lnkrtTuChAPost` (the front-chain post), the procedure `pB` with body

  `call pR a₁ ;; call pV a₂ ;; call pZ a₃ ;; call pJ a₄ ;; call pO a₅ ;; set 0 0`

(RCL, VOF, INV zero stage, INV scatter, JOF; all arguments are constants) ends with `r = 0` and
`Sr2lnkrtTuChBPost ... (rclv := ChBFrRclV ..) (vofv := ChBFrVofV ..) (inv0 := ChBFrInv π nPJ nPv) (jofv := ChBFrJofV ..)`,
in time `a₁.length + 2 + TR + (a₂.length + 2 + TV + (a₃.length + 2 + TZ + (a₄.length + 2 + TJ + (a₅.length + 2 + TO + 2))))`
(`TR = ChBFrTR`, `TV = ChBFrTV`, `TZ = ChBInvZT K`, `TJ = XsT numJ (JiAdT numJ nPJ)`, `TO = ChBFrTO`).
-/

namespace APSPResearch.Modular.SharedRows

open Light





/-- The VOF values. -/
def sr2lnkrtTuChBFrVofV (Λ : Sr2lnkrexrL) (FV FT : Sr2lnkrexrF) (Tab Meta : List ℕ) (h : Sr2lnkrtTuHv)
    (ks dg : ℕ → ℕ) (mkX : ℕ → ℕ → ℕ) (xv κv bv : ℕ → ℕ) (wd : ℕ → ℕ → ℕ → ℕ → ℕ) (c2 off : ℕ → ℕ)
    (τ ρ f : ℕ) : ℕ :=
  if sr2lnkrtTuChB7RvC Λ FV FT Tab Meta h ks dg (sr2lnkrtTuChB8Fl h.nI mkX)
      (sr2lnkrtTuChB8Cl h.nT xv) (sr2lnkrtTuChB8Cl h.nT κv) (sr2lnkrtTuChB8Cl h.nT bv) wd c2 off h.nT h.nI τ ρ f
        < h.nR then
    sr2lnkrtTuChB7RvC Λ FV FT Tab Meta h ks dg (sr2lnkrtTuChB8Fl h.nI mkX)
      (sr2lnkrtTuChB8Cl h.nT xv) (sr2lnkrtTuChB8Cl h.nT κv) (sr2lnkrtTuChB8Cl h.nT bv) wd c2 off h.nT h.nI τ ρ f + 1
  else 0

/-- The INV table: `inv0 (s * nPv + a) = ` the first name `j` with pool `a` and group `s`, plus one. -/
def sr2lnkrtTuChBFrInv {numJ nPv : ℕ} (π : Fin numJ → Fin nPv) (nP : ℕ) (x : ℕ) : ℕ :=
  ((List.finRange numJ).find? fun j => decide ((π j).val = x % nPv ∧ j.val / nP = x / nPv)).elim 0
    fun j => j.val + 1

/-- The JOF values. -/
def sr2lnkrtTuChBFrJofV (inv0 : ℕ → ℕ) (Λ : Sr2lnkrexrL) (FA FT : Sr2lnkrexrF) (Tab Meta FTl OTl : List ℕ)
    (h : Sr2lnkrtTuHv) (ks dg : ℕ → ℕ) (lv k1 : ℕ → ℕ) (nd : ℕ → ℕ → ℕ → ℕ → ℕ) (τ j : ℕ) : ℕ :=
  sr2lnkrtTuJofSV inv0 h.nPv (fun _ ρ => ρ % h.SL)
    (sr2lnkrtTuChB12Dp Λ FA FT Tab Meta FTl OTl h ks dg (sr2lnkrtTuChB8Cl h.nT lv)
      (sr2lnkrtTuChB8Cl h.nT k1) nd) τ j 0

theorem sr2lnkrtTuChBFr_inv_le {numJ nPv : ℕ} (π : Fin numJ → Fin nPv) (nP x : ℕ) :
    sr2lnkrtTuChBFrInv π nP x ≤ numJ := by
  unfold sr2lnkrtTuChBFrInv
  cases hf : (List.finRange numJ).find? fun j => decide ((π j).val = x % nPv ∧ j.val / nP = x / nPv) with
  | none => simp
  | some j => simp

/-- Arguments of a header-writing stage are in range. -/
theorem sr2lnkrtTuChBFr_ok {W : ℤ} {A n H PB : ℕ} {hv : List ℕ} (hA : (A : ℤ) ≤ W) (hn : (n : ℤ) ≤ W)
    (hH : (H : ℤ) ≤ W) (hP : (PB : ℤ) ≤ W) (hv' : ∀ x ∈ hv, (x : ℤ) ≤ W) :
    Sr2lnkrtTuChASeqOk W (sr2lake3sStArgs A n H PB hv) := by
  intro z hz
  simp only [sr2lake3sStArgs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hz
  rcases hz with (rfl | rfl | rfl | rfl) | ⟨x, hx, rfl⟩
  · exact ⟨Int.natCast_nonneg _, hA⟩
  · exact ⟨Int.natCast_nonneg _, hn⟩
  · exact ⟨Int.natCast_nonneg _, hH⟩
  · exact ⟨Int.natCast_nonneg _, hP⟩
  · exact ⟨Int.natCast_nonneg _, hv' x hx⟩

theorem sr2lnkrtTuChBFr_hvL {W : ℤ} (h : Sr2lnkrtTuHv) (off m dv : ℕ)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h off m dv s : ℕ) : ℤ) ≤ W) :
    ∀ x ∈ sr2lnkrtTuHvL h off m dv, (x : ℤ) ≤ W := by
  intro x hx
  simp only [sr2lnkrtTuHvL, List.mem_map, List.mem_range] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  exact hvW s hs


theorem sr2lnkrtTuChBFr_cell {a b nI f : ℕ} (hab : a + 1 ≤ b) (hf : f < nI) : a * nI + f < nI * b := by
  have h1 : (a + 1) * nI ≤ b * nI := Nat.mul_le_mul_right _ hab
  nlinarith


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
# Nested kind RAM, wTups package: numeric bundle of the B-chain (`ModSr2LayNestedKindRamTuAsB1`)

Prefix `sr2lnkrtTuAsB`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsB_cast {W : ℤ} {S Zb x : ℕ} (hW : ((S + 4000 * Zb : ℕ) : ℤ) ≤ W)
    (h : x ≤ S + 4000 * Zb) : (x : ℤ) ≤ W :=
  le_trans (by exact_mod_cast h) hW

/-- The numeric bundle of chain B (at the restricted space `S`). -/
structure Sr2lnkrtTuBNum (W : ℤ) (S Zb : ℕ) (Λ : Sr2lnkrexrL) (FV FT FA : Sr2lnkrexrF) (h : Sr2lnkrtTuHv)
    (ks : ℕ → ℕ) (Dm Wm wm wmV wf : ℕ) (FTl OTl : List ℕ) (totW totN totJ numJ nPJ nPv : ℕ) : Prop where
  one : 1 ≤ Zb
  hW : ((S + 4000 * Zb : ℕ) : ℤ) ≤ W
  aFR : h.FR ≤ S
  aWB : h.WB ≤ S
  aO : h.O ≤ S
  aMKX : h.MKX ≤ S
  aMKT : h.MKT ≤ S
  aNB : h.NB ≤ S
  aNO : h.NO ≤ S
  nkT : FT.nk = 2
  nkV : FV.nk = 2
  nkA : FA.nk = 5
  zt : h.t ≤ Zb
  zKc : h.Kc ≤ Zb
  zG : Λ.G ≤ Zb
  znT : h.nT ≤ Zb
  znTg : h.nTg ≤ Zb
  znF : h.nF ≤ Zb
  znB : h.nB ≤ Zb
  znI : h.nI ≤ Zb
  znR : h.nR ≤ Zb
  zPV : h.PV ≤ Zb
  zPA : h.PA ≤ Zb
  zSL : h.SL ≤ Zb
  zAO : h.AO ≤ Zb
  ztGK : h.t * Λ.G * h.Kc ≤ Zb
  ztG : h.t * Λ.G ≤ Zb
  znFI : h.nF * h.nI ≤ Zb
  znIW : h.nI * totW ≤ Zb
  zW3 : totW * (3 * h.nB) ≤ Zb
  zN3 : totN * (3 * h.nB) ≤ Zb
  zPVW : h.PV * totW ≤ Zb
  zPAO : h.PA * h.AO ≤ Zb
  zInv : (numJ / nPJ + 1) * nPv ≤ Zb
  zlT : FT.wl.length ≤ Zb
  zlV : FV.wl.length ≤ Zb
  zlA : FA.wl.length ≤ Zb
  z2wm : 2 ^ wm ≤ Zb
  zwm : wm ≤ Zb
  z2wmV : 2 ^ wmV ≤ Zb
  zwmV : wmV ≤ Zb
  z2wf : 2 ^ wf ≤ Zb
  zwf : wf ≤ Zb
  zpT : (FT.bs Λ h.t h.Kc ks).prod ≤ Zb
  zpV : (FV.bs Λ h.t h.Kc ks).prod ≤ Zb
  zpA : (FA.bs Λ h.t h.Kc ks).prod ≤ Zb
  zWm : Wm ≤ Zb
  zDm : Dm ≤ Zb
  zW : totW ≤ Zb
  zN : totN ≤ Zb
  zJ : totJ ≤ Zb
  zFTl : FTl.length ≤ Zb
  zOTl : OTl.length ≤ Zb
  znJ : numJ ≤ Zb
  znPJ : nPJ ≤ Zb
  znPv : nPv ≤ Zb

section
variable {W : ℤ} {S Zb : ℕ} {Λ : Sr2lnkrexrL} {FV FT FA : Sr2lnkrexrF} {h : Sr2lnkrtTuHv} {ks : ℕ → ℕ}
  {Dm Wm wm wmV wf : ℕ} {FTl OTl : List ℕ} {totW totN totJ numJ nPJ nPv : ℕ}

theorem Sr2lnkrtTuBNum.wd7 (B : Sr2lnkrtTuBNum W S Zb Λ FV FT FA h ks Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv) :
    ((16 * (sr2lnkrexrB (h.t * Λ.G * h.Kc * FT.nk) h.Kc Λ.G FT.nk FT.wl.length wm +
      h.t * Λ.G * h.Kc * FT.nk + h.t * Λ.G * h.Kc + h.t * Λ.G + h.t + (FT.bs Λ h.t h.Kc ks).prod + h.nTg + 4) : ℕ) : ℤ)
        ≤ W := by
  refine sr2lnkrtTuAsB_cast B.hW ?_
  have := B.nkT; unfold sr2lnkrexrB; rw [this]
  have := B.one; have := B.ztGK; have := B.zKc; have := B.zG; have := B.zlT; have := B.z2wm; have := B.zwm
  have := B.ztG; have := B.zt; have := B.zpT; have := B.znT; have := B.znTg
  omega

theorem Sr2lnkrtTuBNum.wv7 (B : Sr2lnkrtTuBNum W S Zb Λ FV FT FA h ks Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv) :
    ((sr2lnkrexrB (h.t * Λ.G * h.Kc * FV.nk) h.Kc Λ.G FV.nk FV.wl.length wmV +
      h.t * Λ.G * h.Kc * FV.nk + h.t * Λ.G * h.Kc + h.t * Λ.G + h.t + (FV.bs Λ h.t h.Kc ks).prod + Wm : ℕ) : ℤ) ≤ W := by
  refine sr2lnkrtTuAsB_cast B.hW ?_
  have := B.nkV; unfold sr2lnkrexrB; rw [this]
  have := B.one; have := B.ztGK; have := B.zKc; have := B.zG; have := B.zlV; have := B.z2wmV; have := B.zwmV
  have := B.ztG; have := B.zt; have := B.zpV; have := B.zWm
  omega

theorem Sr2lnkrtTuBNum.wd12 (B : Sr2lnkrtTuBNum W S Zb Λ FV FT FA h ks Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv) :
    ((16 * (sr2lnkrexrB (h.t * Λ.G * h.Kc * FT.nk) h.Kc Λ.G FT.nk FT.wl.length wm +
      h.t * Λ.G * h.Kc * FT.nk + h.t * Λ.G * h.Kc + h.t * Λ.G + h.t + (FT.bs Λ h.t h.Kc ks).prod + h.nTg + 4) : ℕ) : ℤ)
        ≤ W := B.wd7

theorem Sr2lnkrtTuBNum.wv12 (B : Sr2lnkrtTuBNum W S Zb Λ FV FT FA h ks Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv) :
    ((sr2lnkrexrB (h.t * Λ.G * h.Kc * FA.nk) h.Kc Λ.G FA.nk FA.wl.length wmV +
      h.t * Λ.G * h.Kc * FA.nk + h.t * Λ.G * h.Kc + h.t * Λ.G + h.t + (FA.bs Λ h.t h.Kc ks).prod + (Wm + Dm) : ℕ) : ℤ)
        ≤ W := by
  refine sr2lnkrtTuAsB_cast B.hW ?_
  have := B.nkA; unfold sr2lnkrexrB; rw [this]
  have := B.one; have := B.ztGK; have := B.zKc; have := B.zG; have := B.zlA; have := B.z2wmV; have := B.zwmV
  have := B.ztG; have := B.zt; have := B.zpA; have := B.zWm; have := B.zDm
  omega

/-- `big ≤ M` of the row rule with `M = S + 4000 Zb` (`off m = totW`; `Mn` is now a `max` of per-address sums). -/
theorem Sr2lnkrtTuBNum.big7 (B : Sr2lnkrtTuBNum W S Zb Λ FV FT FA h ks Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv)
    {off : ℕ → ℕ} (hoff : off h.nT = totW) :
    sr2lnkrtTuChB7Mn Λ FV h ks off h.nT ≤ S + 4000 * Zb := by
  unfold sr2lnkrtTuChB7Mn
  rw [hoff]
  have := B.one; have := B.aFR; have := B.aWB; have := B.aO; have := B.aMKX; have := B.znT; have := B.znTg; have := B.znFI
  have := B.znF; have := B.znI; have := B.znB; have := B.zKc; have := B.zG; have := B.zW; have := B.zW3
  have := B.zPVW; have := B.zPV; have := B.zpV; have := B.znR
  omega

theorem Sr2lnkrtTuBNum.big12 (B : Sr2lnkrtTuBNum W S Zb Λ FV FT FA h ks Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv)
    {noff pj : ℕ → ℕ} (hn : noff h.nT = totN) (hp : pj h.nT = totJ) :
    sr2lnkrtTuChB12Mn Λ FA h ks noff pj h.nT ≤ S + 4000 * Zb := by
  unfold sr2lnkrtTuChB12Mn
  rw [hn, hp]
  have := B.one; have := B.aFR; have := B.aNB; have := B.aNO; have := B.znT; have := B.znTg; have := B.zN; have := B.zN3
  have := B.znF; have := B.znB; have := B.zKc; have := B.zG; have := B.zJ; have := B.zSL; have := B.zAO
  have := B.zPAO; have := B.zPA; have := B.zpA
  omega

theorem Sr2lnkrtTuBNum.hwf (B : Sr2lnkrtTuBNum W S Zb Λ FV FT FA h ks Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv) :
    16 * (Wm + 2 ^ wf + 2) + 2 ^ wf + wf + 1 + FTl.length + OTl.length ≤ S + 4000 * Zb := by
  have := B.one; have := B.zWm; have := B.z2wf; have := B.zwf; have := B.zFTl; have := B.zOTl
  omega


theorem Sr2lnkrtTuBNum.hWJ (B : Sr2lnkrtTuBNum W S Zb Λ FV FT FA h ks Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv) :
    (((numJ / nPJ + 1) * nPv + S + 16 * (numJ + nPJ + nPv + 8) : ℕ) : ℤ) ≤ W := by
  refine sr2lnkrtTuAsB_cast B.hW ?_
  have := B.one; have := B.zInv; have := B.znJ; have := B.znPJ; have := B.znPv
  omega

theorem Sr2lnkrtTuBNum.hnJ (B : Sr2lnkrtTuBNum W S Zb Λ FV FT FA h ks Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv) :
    (numJ : ℤ) ≤ W := sr2lnkrtTuAsB_cast B.hW (by have := B.one; have := B.znJ; omega)

/-- `hbig2` of the RCL stage. -/
theorem Sr2lnkrtTuBNum.hbig2 (B : Sr2lnkrtTuBNum W S Zb Λ FV FT FA h ks Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv)
    {T1 : ℕ} (hT1 : T1 ≤ Zb) :
    h.MKT + h.nF * h.nI + 2 * T1 + 2 * h.nTg + h.nF + 2 * h.nI + 10 ≤ S + 4000 * Zb := by
  have := B.one; have := B.aMKT; have := B.znFI; have := B.znT; have := B.znTg; have := B.znF; have := B.znI
  omega

/-- `hdl`: the pool-decode index fits in the INV table. -/
theorem Sr2lnkrtTuBNum.hdl' {SLv nInv : ℕ} (hSL : SLv ≤ numJ / nPJ + 1) (hnInv : nInv = (numJ / nPJ + 1) * nPv)
    {ρ dp : ℕ} (hρ : ρ % SLv < SLv) (hdp : dp < nPv) : ρ % SLv * nPv + dp < nInv := by
  subst hnInv
  have h1 : (ρ % SLv + 1) * nPv ≤ (numJ / nPJ + 1) * nPv :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega


end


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
# Nested kind RAM, wTups package: B-chain numerics at one polynomial bound (`ModSr2LayNestedKindRamTuAsB4a`)

Prefix `sr2lnkrtTuAsB4`. Agent BN.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The bound `Zb` of the B bundle at the atom bound `M`. -/
def sr2lnkrtTuAsB4Zb (M : ℕ) : ℕ := 4 * M ^ 3

/-- All atoms of the B bundle are `≤ M` (single atoms only; products are derived). -/
structure Sr2lnkrtTuAsB4At (M : ℕ) (Λ : Sr2lnkrexrL) (FV FT FA : Sr2lnkrexrF) (h : Sr2lnkrtTuHv) (ks : ℕ → ℕ)
    (Dm Wm wm wmV wf : ℕ) (FTl OTl : List ℕ) (totW totN totJ numJ nPJ nPv : ℕ) : Prop where
  one : 1 ≤ M
  nkT : FT.nk = 2
  nkV : FV.nk = 2
  nkA : FA.nk = 5
  zt : h.t ≤ M
  zKc : h.Kc ≤ M
  zG : Λ.G ≤ M
  znT : h.nT ≤ M
  znTg : h.nTg ≤ M
  znF : h.nF ≤ M
  znB : h.nB ≤ M
  znI : h.nI ≤ M
  znR : h.nR ≤ M
  zPV : h.PV ≤ M
  zPA : h.PA ≤ M
  zSL : h.SL ≤ M
  zAO : h.AO ≤ M
  zlT : FT.wl.length ≤ M
  zlV : FV.wl.length ≤ M
  zlA : FA.wl.length ≤ M
  z2wm : 2 ^ wm ≤ M
  z2wmV : 2 ^ wmV ≤ M
  z2wf : 2 ^ wf ≤ M
  zpT : (FT.bs Λ h.t h.Kc ks).prod ≤ M
  zpV : (FV.bs Λ h.t h.Kc ks).prod ≤ M
  zpA : (FA.bs Λ h.t h.Kc ks).prod ≤ M
  zWm : Wm ≤ M
  zDm : Dm ≤ M
  zW : totW ≤ M
  zN : totN ≤ M
  zJ : totJ ≤ M
  zFTl : FTl.length ≤ M
  zOTl : OTl.length ≤ M
  znJ : numJ ≤ M
  znPJ : nPJ ≤ M
  znPv : nPv ≤ M

theorem sr2lnkrtTuAsB4_mul2 {M a b : ℕ} (ha : a ≤ M) (hb : b ≤ M) : a * b ≤ 4 * M ^ 3 := by
  have h1 : a * b ≤ M * M := Nat.mul_le_mul ha hb
  rcases Nat.eq_zero_or_pos M with h0 | h0
  · subst h0; simpa using h1
  · have : M * M ≤ M ^ 3 := by
      calc M * M = M * M * 1 := by ring
        _ ≤ M * M * M := Nat.mul_le_mul_left _ h0
        _ = M ^ 3 := by ring
    omega

theorem sr2lnkrtTuAsB4_mul3 {M a b c : ℕ} (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) : a * b * c ≤ 4 * M ^ 3 := by
  have : a * b * c ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  have e : M * M * M = M ^ 3 := by ring
  omega

theorem sr2lnkrtTuAsB4_mul3c {M a b : ℕ} (hM : 1 ≤ M) (ha : a ≤ M) (hb : b ≤ M) : a * (3 * b) ≤ 4 * M ^ 3 := by
  have h1 : a * b ≤ M * M := Nat.mul_le_mul ha hb
  have : M * M ≤ M ^ 3 := by
    calc M * M = M * M * 1 := by ring
      _ ≤ M * M * M := Nat.mul_le_mul_left _ hM
      _ = M ^ 3 := by ring
  have e : a * (3 * b) = 3 * (a * b) := by ring
  rw [e]; omega

theorem sr2lnkrtTuAsB4_le {M a : ℕ} (hM : 1 ≤ M) (ha : a ≤ M) : a ≤ 4 * M ^ 3 := by
  have : M ≤ M ^ 3 := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ 3 := Nat.pow_le_pow_right hM (by norm_num)
  omega

/-- **The B bundle from the atoms.** -/
theorem sr2lnkrtTuAsB4_bnum {W : ℤ} {S M : ℕ} {Λ : Sr2lnkrexrL} {FV FT FA : Sr2lnkrexrF} {h : Sr2lnkrtTuHv}
    {ks : ℕ → ℕ} {Dm Wm wm wmV wf : ℕ} {FTl OTl : List ℕ} {totW totN totJ numJ nPJ nPv : ℕ}
    (A : Sr2lnkrtTuAsB4At M Λ FV FT FA h ks Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv)
    (hW : ((S + 4000 * sr2lnkrtTuAsB4Zb M : ℕ) : ℤ) ≤ W)
    (aFR : h.FR ≤ S) (aWB : h.WB ≤ S) (aO : h.O ≤ S) (aMKX : h.MKX ≤ S) (aMKT : h.MKT ≤ S)
    (aNB : h.NB ≤ S) (aNO : h.NO ≤ S) :
    Sr2lnkrtTuBNum W S (sr2lnkrtTuAsB4Zb M) Λ FV FT FA h ks Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv := by
  have hM := A.one
  have l : ∀ {a : ℕ}, a ≤ M → a ≤ sr2lnkrtTuAsB4Zb M := fun {a} ha => sr2lnkrtTuAsB4_le hM ha
  have hwm : ∀ {x : ℕ}, 2 ^ x ≤ M → x ≤ M := fun {x} hx => (Nat.lt_two_pow_self (n := x)).le.trans hx
  have h1 : 1 ≤ sr2lnkrtTuAsB4Zb M := l hM
  have hdiv : numJ / nPJ + 1 ≤ M + 1 := by have := Nat.div_le_self numJ nPJ; have := A.znJ; omega
  refine ⟨h1, hW, aFR, aWB, aO, aMKX, aMKT, aNB, aNO, A.nkT, A.nkV, A.nkA, l A.zt, l A.zKc, l A.zG, l A.znT, l A.znTg,
    l A.znF, l A.znB, l A.znI, l A.znR, l A.zPV, l A.zPA, l A.zSL, l A.zAO,
    sr2lnkrtTuAsB4_mul3 A.zt A.zG A.zKc, sr2lnkrtTuAsB4_mul2 A.zt A.zG, sr2lnkrtTuAsB4_mul2 A.znF A.znI,
    sr2lnkrtTuAsB4_mul2 A.znI A.zW, ?_, ?_, sr2lnkrtTuAsB4_mul2 A.zPV A.zW, sr2lnkrtTuAsB4_mul2 A.zPA A.zAO,
    ?_, l A.zlT, l A.zlV, l A.zlA, l A.z2wm, l (hwm A.z2wm), l A.z2wmV, l (hwm A.z2wmV), l A.z2wf, l (hwm A.z2wf),
    l A.zpT, l A.zpV, l A.zpA, l A.zWm, l A.zDm, l A.zW, l A.zN, l A.zJ, l A.zFTl, l A.zOTl, l A.znJ, l A.znPJ,
    l A.znPv⟩
  · exact sr2lnkrtTuAsB4_mul3c hM A.zW A.znB
  · exact sr2lnkrtTuAsB4_mul3c hM A.zN A.znB
  · have h2 : (numJ / nPJ + 1) * nPv ≤ (M + 1) * M := Nat.mul_le_mul hdiv A.znPv
    have h3 : (M + 1) * M ≤ 2 * M ^ 3 := by
      have : M * M ≤ M ^ 3 := by
        calc M * M = M * M * 1 := by ring
          _ ≤ M * M * M := Nat.mul_le_mul_left _ hM
          _ = M ^ 3 := by ring
      nlinarith
    unfold sr2lnkrtTuAsB4Zb; omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDLT: the Tu-side radix layout `Λt`

`sr2lnkreΛ L` has the Ed levels `(lP, lt, lK) = (7, 8, 9)`, while the Tu block-decode environment
(`Sr2lnkrtTuBqEnv`, header slot `s` at level `3 + s`) and `Sr2lnkrtTuCtx` demand `(6, 7, 8)`.
`sr2lnkrtTuAsASMΛt L` is the Ed record with the Tu levels.  Every Tu builder consumed in the Tu
environment uses `Λt`; the Ed edge package keeps `sr2lnkreΛ L`.  `B4At`/`BNum` only read `Λ.G`
(through `bs`), so they transfer along `Λt` by `rfl`-fields.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The Tu-side radix layout: the Ed record with the levels of the Tu block-decode environment (header slot `s` at level `3 + s`). -/
def sr2lnkrtTuAsASMΛt (L : Sr2LaySpec) : Sr2lnkrexrL :=
  { sr2lnkreΛ L with lP := 3 + sr2lnkrtTuSlP, lt := 3 + sr2lnkrtTuSlt, lK := 3 + sr2lnkrtTuSlK }

theorem sr2lnkrtTuAsASMΛt_G (L : Sr2LaySpec) : (sr2lnkrtTuAsASMΛt L).G = (sr2lnkreΛ L).G := rfl

theorem sr2lnkrtTuAsASMΛt_B4At (L : Sr2LaySpec) {M : ℕ} {FV FT FA : Sr2lnkrexrF} {h : Sr2lnkrtTuHv}
    {ks : ℕ → ℕ} {Dm Wm wm wmV wf : ℕ} {FTl OTl : List ℕ} {totW totN totJ numJ nPJ nPv : ℕ}
    (B : Sr2lnkrtTuAsB4At M (sr2lnkreΛ L) FV FT FA h ks Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv) :
    Sr2lnkrtTuAsB4At M (sr2lnkrtTuAsASMΛt L) FV FT FA h ks Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv := by
  cases B; constructor <;> assumption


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
# Nested kind RAM: the parts from the packages (`ModSr2LayNestedKindRamAsm`)

Prefix `sr2lnkra`. From the λ program (`Sr2lvkdkLam`), the pe package `Sr2lnkraPe` and the three
consumer packages `Sr2lnkraPkg` (ModSr2LayNestedKindRamAsmStubs), `sr2lnkraParts` builds, for
every `0 < η ≤ sr2lnkEmax L`, the parts
`Sr2lkrwParts S L (sr2lnkMenu L (sr2lnkpN L nc)) η (sr2lnkraFam S L hk hL nc om η)`:

* program `sr2lnkrgP L nc η nX ssX m Pl il Cs` (`nX, ssX` from the pe package) with
  `Cs = [pe, fr, ed, tu] ++ (HPe ++ (HFr ++ (HEd ++ HTu)))`;
* `iPar = nl + 3`, `iDm = nl + 4`, `iPe = nl + 5`, `iFr = nl + 6`, `iEd = nl + 7`,
  `iTu = nl + 8`, helper bases `hb0 = nl + 9`, `hb1 = hb0 + |HPe|`, …;
* `c = 4 + Σ c0`, `d = Σ d0`, `needC` the sum of the four package needs.

The cost is in ModSr2LayNestedKindRamAsmCost.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Needs -/

/-- The sum of two needs. -/
def sr2lnkraAdd (a b : Need) : Need := ⟨a.word + b.word, a.cells + b.cells, a.depth + b.depth⟩

theorem sr2lnkra_ok_left {a b : Need} {lim : Limits} {fr dp : ℕ}
    (h : (sr2lnkraAdd a b).Ok lim fr dp) : a.Ok lim fr dp :=
  h.mono (by simp [sr2lnkraAdd]) (by simp [sr2lnkraAdd]) (by simp [sr2lnkraAdd])

theorem sr2lnkra_ok_right {a b : Need} {lim : Limits} {fr dp : ℕ}
    (h : (sr2lnkraAdd a b).Ok lim fr dp) : b.Ok lim fr dp :=
  h.mono (by simp [sr2lnkraAdd]) (by simp [sr2lnkraAdd]) (by simp [sr2lnkraAdd])

theorem sr2lnkra_pb_le {s k s' k' : ℕ} (hs : s ≤ s') (hk : k ≤ k') (ps : List ℕ) :
    polyBound s k ps ≤ polyBound s' k' ps := by
  have hU1 : 1 ≤ (ps.map (· + 1)).prod := by
    have := Light.one_le_polyBound 0 1 ps; simpa [polyBound] using this
  unfold polyBound
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hs) (Nat.pow_le_pow_right hU1 hk)

theorem sr2lnkra_poly_add {f g : List ℕ → Need} (hf : PolyNeedN f) (hg : PolyNeedN g) :
    PolyNeedN fun ps => sr2lnkraAdd (f ps) (g ps) := by
  obtain ⟨s1, k1, h1⟩ := hf
  obtain ⟨s2, k2, h2⟩ := hg
  refine ⟨s1 + s2 + 1, k1 + k2, fun ps => ?_⟩
  have e1 := sr2lnkra_pb_le (show s1 ≤ s1 + s2 by omega) (show k1 ≤ k1 + k2 by omega) ps
  have e2 := sr2lnkra_pb_le (show s2 ≤ s1 + s2 by omega) (show k2 ≤ k1 + k2 by omega) ps
  have e4 : polyBound (s1 + s2 + 1) (k1 + k2) ps = 2 * polyBound (s1 + s2) (k1 + k2) ps := by
    unfold polyBound; rw [pow_succ]; ring
  obtain ⟨a1, a2, a3⟩ := h1 ps
  obtain ⟨b1, b2, b3⟩ := h2 ps
  simp only [sr2lnkraAdd]
  refine ⟨by omega, by omega, by omega⟩

/-! ## 2. Code placement -/

theorem sr2lnkra_get_mid {α : Type*} (A B C : List α) (j : ℕ) (hj : j < B.length) :
    (A ++ (B ++ C))[A.length + j]? = B[j]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

/-! ## 3. The inputs -/

/-- **The components** of the nested parts. -/
structure Sr2lnkraIn (S : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) (om : Sr2lnkxOm L nc) (m : ℕ) where
  Pl : Program
  il : ℕ
  CL : ℕ
  KL : ℕ
  needL : List ℕ → Need
  hpl : PolyNeedN needL
  hlam : Sr2lvkdkLam S L m Pl il CL KL needL
  QP : Sr2lnkraPe S L hk hL nc om
  QF : Sr2lnkraPkg S L nc (Sr2lnkraFrC S L hk hL nc om)
  QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)
  QT : Sr2lnkraPkg S L nc (Sr2lnkraTuC S L hk hL nc om)

namespace Sr2lnkraIn

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested} {hL : Sr2LaySpecOK S L}
  {nc : ℕ} {om : Sr2lnkxOm L nc} {m : ℕ} (I : Sr2lnkraIn S L hk hL nc om m)

def nl : ℕ := I.Pl.length
def np (η : ℚ) : ℕ := sr2lnkrmNp L.nb (I.QP.nX η)
def hb0 : ℕ := I.nl + 9
def HP (η : ℚ) : List Stmt := I.QP.H η I.nl I.hb0 (I.np η)
def hb1 (η : ℚ) : ℕ := I.hb0 + (I.HP η).length
def HF (η : ℚ) : List Stmt := I.QF.H η I.nl (I.hb1 η) (I.np η)
def hb2 (η : ℚ) : ℕ := I.hb1 η + (I.HF η).length
def HE (η : ℚ) : List Stmt := I.QE.H η I.nl (I.hb2 η) (I.np η)
def hb3 (η : ℚ) : ℕ := I.hb2 η + (I.HE η).length
def HT (η : ℚ) : List Stmt := I.QT.H η I.nl (I.hb3 η) (I.np η)

/-- The four bodies. -/
def Bs (η : ℚ) : List Stmt :=
  [I.QP.body η I.nl I.hb0 (I.np η), I.QF.body η I.nl (I.hb1 η) (I.np η),
    I.QE.body η I.nl (I.hb2 η) (I.np η), I.QT.body η I.nl (I.hb3 η) (I.np η)]

/-- The consumer codes. -/
def Cs (η : ℚ) : Program := I.Bs η ++ (I.HP η ++ (I.HF η ++ (I.HE η ++ I.HT η)))

/-- The program of the parts. -/
noncomputable def P (η : ℚ) : Program :=
  sr2lnkrgP L nc η (I.QP.nX η) (I.QP.ssX η) m I.Pl I.il (I.Cs η)

/-- The consumer need. -/
def needC (η : ℚ) (ps : List ℕ) : Need :=
  sr2lnkraAdd (sr2lnkraAdd (I.QP.need η ps) (I.QF.need η ps))
    (sr2lnkraAdd (I.QE.need η ps) (I.QT.need η ps))

/-- The output-bound constants. -/
def c (η : ℚ) : ℕ := 4 + I.QP.c0 η + I.QF.c0 η + I.QE.c0 η + I.QT.c0 η
def d (η : ℚ) : ℕ := I.QF.d0 η + I.QE.d0 η + I.QT.d0 η

theorem bs_len (η : ℚ) : (I.Bs η).length = 4 := rfl

theorem get_cs (η : ℚ) (R : Program) (i : ℕ) (hi : i < (I.Cs η).length) :
    (I.P η ++ R)[I.nl + 5 + i]? = (I.Cs η)[i]? :=
  sr2lnkrg_get_cs L nc η _ _ m I.Pl I.il (I.Cs η) R i hi

theorem get_lib (η : ℚ) (R : Program) :
    (I.P η ++ R)[I.nl]? = some srLog2Body ∧ (I.P η ++ R)[I.nl + 1]? = some srDivNatBody ∧
      (I.P η ++ R)[I.nl + 2]? = some paPow2Body := by
  have g := sr2lnkrg_get L nc η (I.QP.nX η) (I.QP.ssX η) m I.Pl I.il (I.Cs η) R
  refine ⟨?_, ?_, ?_⟩
  · have := g 0 (by norm_num); rw [Nat.add_zero] at this; unfold P nl; rw [this]; rfl
  · have := g 1 (by norm_num); unfold P nl; rw [this]; rfl
  · have := g 2 (by norm_num); unfold P nl; rw [this]; rfl

theorem get_body (η : ℚ) (R : Program) (i : ℕ) (hi : i < 4) :
    (I.P η ++ R)[I.nl + 5 + i]? = (I.Bs η)[i]? := by
  rw [I.get_cs η R i (by unfold Cs; simp [bs_len]; omega)]
  unfold Cs
  exact List.getElem?_append_left (by rw [bs_len]; exact hi)

theorem get_H (η : ℚ) (R : Program) (A H B : List Stmt)
    (hC : I.Cs η = A ++ (H ++ B)) : ∀ j < H.length,
    (I.P η ++ R)[I.nl + 5 + A.length + j]? = H[j]? := by
  intro j hj
  rw [Nat.add_assoc, I.get_cs η R _ (by rw [hC]; simp; omega), hC]
  exact sr2lnkra_get_mid A H B j hj

theorem atP (η : ℚ) (R : Program) :
    Sr2lnkraAt (I.P η ++ R) I.nl (I.nl + 5) I.hb0 (I.QP.body η I.nl I.hb0 (I.np η)) (I.HP η) := by
  obtain ⟨l0, l1, l2⟩ := I.get_lib η R
  refine ⟨l0, l1, l2, by rw [show I.nl + 5 = I.nl + 5 + 0 from rfl, I.get_body η R 0 (by norm_num)]; rfl,
    fun j hj => ?_⟩
  have := I.get_H η R (I.Bs η) (I.HP η) (I.HF η ++ (I.HE η ++ I.HT η)) rfl j hj
  rw [bs_len] at this
  unfold hb0; rw [← this]

theorem atF (η : ℚ) (R : Program) :
    Sr2lnkraAt (I.P η ++ R) I.nl (I.nl + 6) (I.hb1 η) (I.QF.body η I.nl (I.hb1 η) (I.np η))
      (I.HF η) := by
  obtain ⟨l0, l1, l2⟩ := I.get_lib η R
  refine ⟨l0, l1, l2, by rw [show I.nl + 6 = I.nl + 5 + 1 from rfl, I.get_body η R 1 (by norm_num)]; rfl,
    fun j hj => ?_⟩
  have := I.get_H η R (I.Bs η ++ I.HP η) (I.HF η) (I.HE η ++ I.HT η)
    (by unfold Cs; simp [List.append_assoc]) j hj
  simp only [List.length_append, bs_len] at this
  unfold hb1 hb0; rw [← this]; congr 1; omega

theorem atE (η : ℚ) (R : Program) :
    Sr2lnkraAt (I.P η ++ R) I.nl (I.nl + 7) (I.hb2 η) (I.QE.body η I.nl (I.hb2 η) (I.np η))
      (I.HE η) := by
  obtain ⟨l0, l1, l2⟩ := I.get_lib η R
  refine ⟨l0, l1, l2, by rw [show I.nl + 7 = I.nl + 5 + 2 from rfl, I.get_body η R 2 (by norm_num)]; rfl,
    fun j hj => ?_⟩
  have := I.get_H η R (I.Bs η ++ I.HP η ++ I.HF η) (I.HE η) (I.HT η)
    (by unfold Cs; simp [List.append_assoc]) j hj
  simp only [List.length_append, bs_len] at this
  unfold hb2 hb1 hb0; rw [← this]; congr 1; omega

theorem atT (η : ℚ) (R : Program) :
    Sr2lnkraAt (I.P η ++ R) I.nl (I.nl + 8) (I.hb3 η) (I.QT.body η I.nl (I.hb3 η) (I.np η))
      (I.HT η) := by
  obtain ⟨l0, l1, l2⟩ := I.get_lib η R
  refine ⟨l0, l1, l2, by rw [show I.nl + 8 = I.nl + 5 + 3 from rfl, I.get_body η R 3 (by norm_num)]; rfl,
    fun j hj => ?_⟩
  have := I.get_H η R (I.Bs η ++ I.HP η ++ I.HF η ++ I.HE η) (I.HT η) []
    (by unfold Cs; simp [List.append_assoc]) j hj
  simp only [List.length_append, bs_len] at this
  unfold hb3 hb2 hb1 hb0; rw [← this]; congr 1; omega

theorem bnd_ge (η : ℚ) (N numR numI numJ w : ℕ) :
    4 ≤ sr2lkrwBnd (I.c η) (I.d η) (sr2lkrwPs N numR numI numJ w) := by
  unfold sr2lkrwBnd
  have h1 : 1 ≤ sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ I.d η :=
    Nat.one_le_pow _ _ (by unfold sr2lkrwSum; simp)
  have h4 : 4 ≤ I.c η := by unfold c; omega
  calc 4 ≤ I.c η := h4
    _ = I.c η * 1 := (mul_one _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ h1

theorem veng_le (η : ℚ) (ps : List ℕ) :
    sr2lnkrxVeng L nc η (ps.getD 0 0) ≤ (I.needC η ps).word := by
  have := I.QP.hveng η ps
  simp only [needC, sr2lnkraAdd]; omega

end Sr2lnkraIn

/-! ## 4. The parts -/

/-- **The parts of the nested kind** at `0 < η ≤ sr2lnkEmax L`. -/
noncomputable def sr2lnkraParts {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
    {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc} {m : ℕ} (har : Sr2Arity S m)
    (I : Sr2lnkraIn S L hk hL nc om m) (η : ℚ) (hη : 0 < η) (hηm : η ≤ sr2lnkEmax L) :
    Sr2lkrwParts S L (sr2lnkMenu L (sr2lnkpN L nc)) η (sr2lnkraFam S L hk hL nc om η) where
  P := I.P η
  iPar := I.nl + 3
  iDm := I.nl + 4
  iPe := I.nl + 5
  iFr := I.nl + 6
  iEd := I.nl + 7
  iTu := I.nl + 8
  N0 := max (max (I.QP.N0 η) (I.QF.N0 η)) (max (I.QE.N0 η) (I.QT.N0 η))
  np := I.np η
  parOf := sr2lnkraPar L nc η (I.QP.nX η) (I.QP.ssX η)
  c := I.c η
  d := I.d η
  needP := sr2lnkrqNeed (sr2lnkrmNp L.nb (I.QP.nX η)) L.nb (sr2lnkrbSs L nc η (I.QP.ssX η)) I.KL
    I.needL (sr2lnkrxVeng L nc η)
  needC := I.needC η
  hneedP := sr2lnkrx_need_poly hk hL nc hη.le (I.QP.hX η) I.KL I.hpl
  hneedC := sr2lnkra_poly_add (sr2lnkra_poly_add (I.QP.hneed η hη) (I.QF.hneed η hη))
    (sr2lnkra_poly_add (I.QE.hneed η hη) (I.QT.hneed η hη))
  Tpar := sr2lnkrqT L (sr2lnkrmNp L.nb (I.QP.nX η)) (sr2lnkrbSs L nc η (I.QP.ssX η))
    (sr2lnkrbL L nc η) m I.CL I.KL
  Tdm _ _ := 40
  Tpe := I.QP.T η
  Tfr := I.QF.T η
  Ted := I.QE.T η
  Ttu := I.QT.T η
  par := fun R lim dp N es μ PB hdom hneed =>
    sr2lnkrg_par hk hL nc hη.le (I.QP.hX η) har I.hlam (I.Cs η) R lim dp N es μ PB hdom hneed
  dims := fun R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS OUT _hN0 hpre hseg hneed =>
    sr2lnkrg_dims hk hL nc om (sr2lnkiLab hk hL nc om) (sr2lnkiEst hk hL nc S om) hη
      (I.QP.hX η) har I.Pl I.il (I.Cs η) R
      (fun N numR numI numJ w => sr2lkrwBnd (I.c η) (I.d η) (sr2lkrwPs N numR numI numJ w))
      (I.bnd_ge η) (I.needC η) (I.veng_le η) lim dp N es numR numI numJ w nP inst μ csr π POOL
      SLOTS OUT hpre hseg hneed
  pe := fun R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR BASE pre hN0 hpre hlen
      hrad hdig hFR hseg hneed =>
    I.QP.meets η (I.P η ++ R) I.nl (I.nl + 5) I.hb0 hη hηm (I.atP η R) (I.c η) (I.d η)
      (by unfold Sr2lnkraIn.c; omega) lim dp N
      es numR numI numJ w nP inst μ csr π POOL SLOTS FR BASE pre
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN0) hpre hlen hrad hdig hFR hseg
      (sr2lnkra_ok_left (sr2lnkra_ok_left hneed))
  wFrame := fun R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUT φ hN0 hpre hgood
      hdig hFR hseg hneed =>
    I.QF.meets η (I.P η ++ R) I.nl (I.nl + 6) (I.hb1 η) (I.QP.nX η) (I.QP.ssX η) hη hηm
      (I.QP.hX η) (I.atF η R) (I.c η) (I.d η) (by unfold Sr2lnkraIn.c; omega)
      (by unfold Sr2lnkraIn.d; omega) lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS
      FR OUT φ (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN0) hpre hgood hdig hFR
      hseg (sr2lnkra_ok_right (sr2lnkra_ok_left hneed))
  wEdges := fun R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUTC EDG φ hN0 hpre
      hgood hdig hFR hlt hseg hneed =>
    I.QE.meets η (I.P η ++ R) I.nl (I.nl + 7) (I.hb2 η) (I.QP.nX η) (I.QP.ssX η) hη hηm
      (I.QP.hX η) (I.atE η R) (I.c η) (I.d η) (by unfold Sr2lnkraIn.c; omega)
      (by unfold Sr2lnkraIn.d; omega) lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS
      FR OUTC EDG φ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN0) hpre hgood
      hdig hFR hlt hseg (sr2lnkra_ok_left (sr2lnkra_ok_right hneed))
  wTups := fun R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR PH TUP φ ξ hN0 hpre
      hgood hdig hFR hph hPH hseg hneed =>
    I.QT.meets η (I.P η ++ R) I.nl (I.nl + 8) (I.hb3 η) (I.QP.nX η) (I.QP.ssX η) hη hηm
      (I.QP.hX η) (I.atT η R) (I.c η) (I.d η) (by unfold Sr2lnkraIn.c; omega)
      (by unfold Sr2lnkraIn.d; omega) lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS
      FR PH TUP φ ξ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN0) hpre hgood
      hdig hFR hph hPH hseg (sr2lnkra_ok_right (sr2lnkra_ok_right hneed))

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
# S2a, rate sum: per-tuple costs to the correction budget (`ModSr2StepCorrSum`)

Pure math. A tuple `c` of a system with `Sr2TupOK` is charged at most
`M · (ω_c N^{−(b_{α(c)} + Σuσ_c)} + phase_c)` for the alternative `α(c)` its route picked; the
sum over the system is at most `M · C' (log N+1)^{2K0} N^{F − d + 2η}` by the moments, the
return (6) and the phase bound (5) with the setup estimate `d + k < w`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators

/-! ## 1. Regrouping a list sum by population -/

theorem sr2sc_range_sum (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i :=
  by intros; rfl

/-- Summing over a list whose items all have a population below `np` regroups by population. -/
theorem sr2sc_sum_by_pop {ι : Type*} (pop : ι → ℕ) (np : ℕ) (f : ι → ℝ) :
    ∀ sys : List ι, (∀ c ∈ sys, pop c < np) →
      (sys.map f).sum = ∑ p ∈ Finset.range np, ((sys.filter fun c => pop c = p).map f).sum
  | [], _ => by simp
  | c :: sys, h => by
    have ih := sr2sc_sum_by_pop pop np f sys (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    have hc : pop c < np := h c (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    rw [ih]
    have : ∀ p ∈ Finset.range np,
        ((if decide (pop c = p) = true then c :: sys.filter (fun c => decide (pop c = p))
          else sys.filter (fun c => decide (pop c = p))).map f).sum =
        (if p = pop c then f c else 0) + ((sys.filter fun c => pop c = p).map f).sum := by
      intro p _
      by_cases hp : pop c = p
      · subst hp; simp
      · have : p ≠ pop c := fun h' => hp h'.symm
        simp [hp, this]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [Finset.mem_range.2 hc]

/-- **Regrouped double sum.** If for every population `p` and alternative `α < na p` the
items of population `p` have `Σ X c α ≤ Y p α`, then `Σ_c Σ_{α < na (pop c)} X c α ≤
Σ_{p < np} Σ_{α < na p} Y p α`. -/
theorem sr2sc_double_sum_le {ι : Type*} (pop : ι → ℕ) (np : ℕ) (na : ℕ → ℕ)
    (X : ι → ℕ → ℝ) (Y : ℕ → ℕ → ℝ) (sys : List ι) (hpop : ∀ c ∈ sys, pop c < np)
    (hm : ∀ p < np, ∀ α < na p, ((sys.filter fun c => pop c = p).map fun c => X c α).sum ≤ Y p α) :
    (sys.map fun c => ((List.range (na (pop c))).map (X c)).sum).sum ≤
      ∑ p ∈ Finset.range np, ∑ α ∈ Finset.range (na p), Y p α := by
  rw [sr2sc_sum_by_pop pop np _ sys hpop]
  apply Finset.sum_le_sum
  intro p hp
  have hp' := Finset.mem_range.1 hp
  -- inside population `p`, `na (pop c) = na p`
  have h1 : ((sys.filter fun c => pop c = p).map
      fun c => ((List.range (na (pop c))).map (X c)).sum) =
      ((sys.filter fun c => pop c = p).map fun c => ∑ α ∈ Finset.range (na p), X c α) := by
    apply List.map_congr_left
    intro c hc
    have : pop c = p := by simpa using (List.mem_filter.1 hc).2
    rw [this, sr2sc_range_sum]
  rw [h1]
  -- swap the two sums
  have h2 : ∀ l : List ι, (l.map fun c => ∑ α ∈ Finset.range (na p), X c α).sum =
      ∑ α ∈ Finset.range (na p), (l.map fun c => X c α).sum := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih => simp [ih, Finset.sum_add_distrib]
  rw [h2]
  exact Finset.sum_le_sum fun α hα => hm p hp' α (Finset.mem_range.1 hα)


/-! ## 2. Per-tuple charges and the system sum -/

section Sys

variable {numR numJ w nP : ℕ}

/-- Routed charge of tuple `c` at alternative `α`: `ω_c N^{−(b_{pα} + Σuσ_c)}`. -/
noncomputable def sr2scOmB (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ)
    (N : ℕ) (es : List ℕ) (c : Sr2Tup numR numJ w nP) (α : ℕ) : ℝ :=
  sr2stOmega N (sr2stChild S L N es c.sig c.pop false) c *
    (N : ℝ) ^ (-((b c.pop α (es.map (srExchRate N)) + L.usig N c.pop α c.sig : ℚ) : ℝ))

/-- Phase charge of tuple `c` (the summand of `Sr2TupOK.phase`). -/
noncomputable def sr2scPh (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ)
    (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) (N : ℕ) (es : List ℕ) (c : Sr2Tup numR numJ w nP) : ℝ :=
  (c.redI (w - 1) (Nat.sub_le _ _) : ℝ) +
    ((List.range (L.na c.pop)).map fun α =>
      ((2 ^ (min w (srDyadicExpExact (Nat.log2 N) (wc c.pop N es c.sig))) : ℕ) : ℝ) *
        (N : ℝ) ^ (-((b c.pop α (es.map (srExchRate N)) + L.usig N c.pop α c.sig : ℚ) : ℝ)) *
        (c.redI (min w (srDyadicExpExact (Nat.log2 N) (wc c.pop N es c.sig)))
          (Nat.min_le_left _ _) : ℝ)).sum

lemma sr2scOmega_nonneg (N : ℕ) (cs : Sr2Lists) (c : Sr2Tup numR numJ w nP) :
    0 ≤ sr2stOmega N cs c := by
  unfold sr2stOmega
  have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  apply mul_nonneg _ (Real.rpow_nonneg h0 _)
  exact add_nonneg (add_nonneg (Real.rpow_nonneg h0 _) (Nat.cast_nonneg _))
    (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg h0 _))

lemma sr2scOmB_nonneg (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ)
    (N : ℕ) (es : List ℕ) (c : Sr2Tup numR numJ w nP) (α : ℕ) : 0 ≤ sr2scOmB S L b N es c α :=
  mul_nonneg (sr2scOmega_nonneg _ _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma sr2scPh_nonneg (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ)
    (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) (N : ℕ) (es : List ℕ) (c : Sr2Tup numR numJ w nP) :
    0 ≤ sr2scPh L b wc N es c := by
  unfold sr2scPh
  apply add_nonneg (Nat.cast_nonneg _)
  apply List.sum_nonneg
  intro x hx
  obtain ⟨α, -, rfl⟩ := List.mem_map.1 hx
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (Nat.cast_nonneg _)

/-- Number of (population, alternative) pairs. -/
def sr2scNA (L : Sr2LaySpec) : ℕ := ∑ p ∈ Finset.range L.np, L.na p

/-- **Moment sum.** `Σ_c Σ_α ω_c N^{−(b+Σuσ)} ≤ #alts · C0⁺ (log N+1)^K0 N^{F−d−σ/2+η}` (the
return (6) has `3σ/4`; the moments use `σ/4` of it). -/
theorem sr2sc_moment_sum {S : Sr2NodeSpec} {L : Sr2LaySpec} {b : ℕ → ℕ → List ℚ → ℚ}
    {wc : ℕ → ℕ → List ℕ → List ℕ → ℚ} {N : ℕ} {es : List ℕ} {η : ℚ} {C0 : ℝ} {K0 : ℕ}
    {sys : List (Sr2Tup numR numJ w nP)} (hT : Sr2TupOK S L b wc N es η C0 K0 sys) (hN : 1 ≤ N)
    (hret : ∀ p < L.np, ∀ α < L.na p,
      S.d (es.map (srExchRate N)) + 3 * sr2LSlack / 4 ≤
        b p α (es.map (srExchRate N)) + L.gain p α (es.map (srExchRate N))) :
    (sys.map fun c => ((List.range (L.na c.pop)).map (sr2scOmB S L b N es c)).sum).sum ≤
      (sr2scNA L : ℝ) * max C0 0 * (Real.log (N : ℝ) + 1) ^ K0 *
        (N : ℝ) ^ (((sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) -
          sr2LSlack / 2 + η : ℚ) : ℝ)) := by
  set xs := es.map (srExchRate N) with hxs
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  set Λ := (Real.log (N : ℝ) + 1) ^ K0 with hΛ
  have hΛ0 : 0 ≤ Λ := pow_nonneg (by linarith) _
  set E := (N : ℝ) ^ (((sr2fsF (S.st xs) - S.d xs - sr2LSlack / 2 + η : ℚ) : ℝ)) with hE
  refine le_trans (sr2sc_double_sum_le (fun c => c.pop) L.np L.na (sr2scOmB S L b N es)
    (fun _ _ => max C0 0 * Λ * E) sys hT.pop_lt ?_) ?_
  · intro p hp α hα
    have hm := hT.moment p hp α hα
    -- pull out `N^{-b}`
    have hsplit : ∀ c ∈ sys.filter (fun c => c.pop = p), sr2scOmB S L b N es c α =
        (N : ℝ) ^ (-((b p α xs : ℚ) : ℝ)) *
          (sr2stOmega N (sr2stChild S L N es c.sig c.pop false) c *
            (N : ℝ) ^ (-((L.usig N p α c.sig : ℚ) : ℝ))) := by
      intro c hc
      have hcp : c.pop = p := by simpa using (List.mem_filter.1 hc).2
      unfold sr2scOmB
      rw [hcp]
      have : (-((b p α xs + L.usig N p α c.sig : ℚ) : ℝ)) =
          (-((b p α xs : ℚ) : ℝ)) + (-((L.usig N p α c.sig : ℚ) : ℝ)) := by push_cast; ring
      rw [this, Real.rpow_add hN0]; ring
    rw [List.map_congr_left hsplit, List.sum_map_mul_left]
    have hb0 : 0 ≤ (N : ℝ) ^ (-((b p α xs : ℚ) : ℝ)) := Real.rpow_nonneg hN0.le _
    have hmc : C0 * Λ * (N : ℝ) ^ (((sr2fsF (S.st xs) - L.gain p α xs + sr2LSlack / 4 + η : ℚ) : ℝ)) ≤
        max C0 0 * Λ * (N : ℝ) ^ (((sr2fsF (S.st xs) - L.gain p α xs + sr2LSlack / 4 + η : ℚ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hΛ0)
        (Real.rpow_nonneg hN0.le _)
    calc (N : ℝ) ^ (-((b p α xs : ℚ) : ℝ)) * _
        ≤ (N : ℝ) ^ (-((b p α xs : ℚ) : ℝ)) *
            (max C0 0 * Λ * (N : ℝ) ^ (((sr2fsF (S.st xs) - L.gain p α xs + sr2LSlack / 4 + η : ℚ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (hm.trans hmc) hb0
      _ = max C0 0 * Λ * (N : ℝ) ^ (((sr2fsF (S.st xs) - L.gain p α xs - b p α xs + sr2LSlack / 4 + η : ℚ) : ℝ)) := by
          have : (((sr2fsF (S.st xs) - L.gain p α xs - b p α xs + sr2LSlack / 4 + η : ℚ) : ℝ)) =
              (-((b p α xs : ℚ) : ℝ)) + (((sr2fsF (S.st xs) - L.gain p α xs + sr2LSlack / 4 + η : ℚ) : ℝ)) := by
            push_cast; ring
          rw [this, Real.rpow_add hN0]; ring
      _ ≤ max C0 0 * Λ * E := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (le_max_right _ _) hΛ0)
          apply Real.rpow_le_rpow_of_exponent_le hN1
          have := hret p hp α hα
          exact_mod_cast (show sr2fsF (S.st xs) - L.gain p α xs - b p α xs + sr2LSlack / 4 + η ≤
            sr2fsF (S.st xs) - S.d xs - sr2LSlack / 2 + η by linarith)
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← Finset.sum_mul]
    unfold sr2scNA; push_cast; ring_nf; exact le_rfl

/-- Constant of the system sum. -/
noncomputable def sr2scKc (L : Sr2LaySpec) (C0 : ℝ) : ℝ :=
  ((sr2scNA L : ℝ) + 1) * max C0 0 + (sr2scNA L : ℝ) * max C0 0 ^ 2

lemma sr2scKc_nonneg (L : Sr2LaySpec) (C0 : ℝ) : 0 ≤ sr2scKc L C0 := by
  unfold sr2scKc; positivity

/-- **System sum.** If every tuple costs at most `M (N^{σ/2} Σ_α ω_c N^{−(b+Σuσ)} + phase_c)`, the whole
system costs at most `M · Kc · (log N+1)^{2K0} N^{F − d + 2η}`. -/
theorem sr2sc_sys_cost_le {S : Sr2NodeSpec} {L : Sr2LaySpec} {b : ℕ → ℕ → List ℚ → ℚ}
    {wc : ℕ → ℕ → List ℕ → List ℕ → ℚ} {N : ℕ} {es : List ℕ} {η : ℚ} {C0 : ℝ} {K0 : ℕ}
    {sys : List (Sr2Tup numR numJ w nP)} (hT : Sr2TupOK S L b wc N es η C0 K0 sys) (hN : 1 ≤ N)
    (hη : 0 ≤ η) (hdom : S.dom (es.map (srExchRate N))) (hset : Sr2StepSetup S L)
    (hret : ∀ p < L.np, ∀ α < L.na p,
      S.d (es.map (srExchRate N)) + 3 * sr2LSlack / 4 ≤
        b p α (es.map (srExchRate N)) + L.gain p α (es.map (srExchRate N)))
    (M : ℝ) (hM : 0 ≤ M) (cost : Sr2Tup numR numJ w nP → ℝ)
    (hcost : ∀ c ∈ sys, cost c ≤
      M * ((N : ℝ) ^ ((sr2LSlack / 2 : ℚ) : ℝ) *
        ((List.range (L.na c.pop)).map (sr2scOmB S L b N es c)).sum + sr2scPh L b wc N es c)) :
    (sys.map cost).sum ≤ M * sr2scKc L C0 * (Real.log (N : ℝ) + 1) ^ (2 * K0) *
      (N : ℝ) ^ (((sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + 2 * η : ℚ) : ℝ)) := by
  set xs := es.map (srExchRate N) with hxs
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hmom0 := sr2sc_moment_sum hT hN hret
  have hph := hT.phase
  set MS := (sys.map fun c => ((List.range (L.na c.pop)).map (sr2scOmB S L b N es c)).sum).sum
    with hMS
  have hMS0 : 0 ≤ MS := List.sum_nonneg fun x hx => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    exact List.sum_nonneg fun y hy => by
      obtain ⟨α, -, rfl⟩ := List.mem_map.1 hy
      exact sr2scOmB_nonneg _ _ _ _ _ _ _
  have hph'' : (sys.map (sr2scPh L b wc N es)).sum ≤
      C0 * (Real.log (N : ℝ) + 1) ^ K0 * (N : ℝ) ^ ((sr2LSlack / 4 + η : ℚ) : ℝ) *
        ((N : ℝ) ^ (((sr2fsF (S.st xs) + L.k xs + sr2LSlack / 4 - S.w xs : ℚ) : ℝ)) + MS) := hph
  -- the fixed slacks `A = N^{σ/2}` (sizes, in the charge) and `B = N^{σ/4}` (phases)
  set A := (N : ℝ) ^ ((sr2LSlack / 2 : ℚ) : ℝ) with hA
  set B := (N : ℝ) ^ ((sr2LSlack / 4 : ℚ) : ℝ) with hB
  have hsl : (0 : ℚ) ≤ sr2LSlack := by sr2_slack
  have hBA : B ≤ A := Real.rpow_le_rpow_of_exponent_le hN1 (by
    exact_mod_cast (show sr2LSlack / 4 ≤ sr2LSlack / 2 by linarith))
  have hB0 : 0 ≤ B := Real.rpow_nonneg hN0.le _
  have hBη : (N : ℝ) ^ ((sr2LSlack / 4 + η : ℚ) : ℝ) = B * (N : ℝ) ^ ((η : ℚ) : ℝ) := by
    rw [hB, ← Real.rpow_add hN0]; push_cast; ring_nf
  have hAm : A * (N : ℝ) ^ (((sr2fsF (S.st xs) - S.d xs - sr2LSlack / 2 + η : ℚ) : ℝ)) =
      (N : ℝ) ^ (((sr2fsF (S.st xs) - S.d xs + η : ℚ) : ℝ)) := by
    rw [hA, ← Real.rpow_add hN0]; push_cast; ring_nf
  have hBk : B * (N : ℝ) ^ (((sr2fsF (S.st xs) + L.k xs + sr2LSlack / 4 - S.w xs : ℚ) : ℝ)) =
      (N : ℝ) ^ (((sr2fsF (S.st xs) + L.k xs + sr2LSlack / 2 - S.w xs : ℚ) : ℝ)) := by
    rw [hB, ← Real.rpow_add hN0]; push_cast; ring_nf
  have hmom : A * MS ≤ (sr2scNA L : ℝ) * max C0 0 * (Real.log (N : ℝ) + 1) ^ K0 *
      (N : ℝ) ^ (((sr2fsF (S.st xs) - S.d xs + η : ℚ) : ℝ)) := by
    rw [← hAm]
    calc A * MS ≤ A * ((sr2scNA L : ℝ) * max C0 0 * (Real.log (N : ℝ) + 1) ^ K0 *
          (N : ℝ) ^ (((sr2fsF (S.st xs) - S.d xs - sr2LSlack / 2 + η : ℚ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hmom0 (Real.rpow_nonneg hN0.le _)
      _ = _ := by ring
  have hph' : (sys.map (sr2scPh L b wc N es)).sum ≤
      max C0 0 * (Real.log (N : ℝ) + 1) ^ K0 * (N : ℝ) ^ ((η : ℚ) : ℝ) *
        ((N : ℝ) ^ (((sr2fsF (S.st xs) + L.k xs + sr2LSlack / 2 - S.w xs : ℚ) : ℝ)) + A * MS) := by
    refine hph''.trans ?_
    rw [hBη, ← hBk]
    have hΛ0 : 0 ≤ (Real.log (N : ℝ) + 1) ^ K0 := pow_nonneg (by linarith) _
    have hNη0 : 0 ≤ (N : ℝ) ^ ((η : ℚ) : ℝ) := Real.rpow_nonneg hN0.le _
    have hEk : 0 ≤ (N : ℝ) ^ (((sr2fsF (S.st xs) + L.k xs + sr2LSlack / 4 - S.w xs : ℚ) : ℝ)) :=
      Real.rpow_nonneg hN0.le _
    generalize (Real.log (N : ℝ) + 1) ^ K0 = Λ at *
    generalize (N : ℝ) ^ ((η : ℚ) : ℝ) = Nη at *
    generalize (N : ℝ) ^ (((sr2fsF (S.st xs) + L.k xs + sr2LSlack / 4 - S.w xs : ℚ) : ℝ)) = Ek at *
    have hin : 0 ≤ Ek + MS := add_nonneg hEk hMS0
    calc C0 * Λ * (B * Nη) * (Ek + MS) ≤ max C0 0 * Λ * (B * Nη) * (Ek + MS) := by
          apply mul_le_mul_of_nonneg_right _ hin
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hΛ0)
            (mul_nonneg hB0 hNη0)
      _ = max C0 0 * Λ * Nη * (B * Ek + B * MS) := by ring
      _ ≤ max C0 0 * Λ * Nη * (B * Ek + A * MS) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hBA hMS0)
  -- the setup estimate: `F + k + σ/2 − w ≤ F − d` (`σ = sr2LSlack ≤ w − d − k`)
  obtain ⟨parent, t, -, hinv⟩ := hset xs hdom
  have hdk := hinv.dk
  have hE1 : (N : ℝ) ^ (((sr2fsF (S.st xs) + L.k xs + sr2LSlack / 2 - S.w xs : ℚ) : ℝ)) ≤
      (N : ℝ) ^ (((sr2fsF (S.st xs) - S.d xs : ℚ) : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le hN1
    exact_mod_cast (show sr2fsF (S.st xs) + L.k xs + sr2LSlack / 2 - S.w xs ≤
      sr2fsF (S.st xs) - S.d xs by linarith)
  -- abstract the powers
  have hsplit1 : (N : ℝ) ^ (((sr2fsF (S.st xs) - S.d xs + η : ℚ) : ℝ)) =
      (N : ℝ) ^ (((sr2fsF (S.st xs) - S.d xs : ℚ) : ℝ)) * (N : ℝ) ^ ((η : ℚ) : ℝ) := by
    rw [← Real.rpow_add hN0]; push_cast; ring_nf
  have hsplit2 : (N : ℝ) ^ (((sr2fsF (S.st xs) - S.d xs + 2 * η : ℚ) : ℝ)) =
      (N : ℝ) ^ (((sr2fsF (S.st xs) - S.d xs : ℚ) : ℝ)) * (N : ℝ) ^ ((η : ℚ) : ℝ) *
        (N : ℝ) ^ ((η : ℚ) : ℝ) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; push_cast; ring_nf
  have hNη : (1 : ℝ) ≤ (N : ℝ) ^ ((η : ℚ) : ℝ) :=
    Real.one_le_rpow hN1 (by exact_mod_cast hη)
  rw [hsplit1] at hmom
  rw [hsplit2]
  have hΛ1 : (1 : ℝ) ≤ (Real.log (N : ℝ) + 1) ^ K0 := one_le_pow₀ (by linarith)
  have hpow2 : (Real.log (N : ℝ) + 1) ^ (2 * K0) =
      (Real.log (N : ℝ) + 1) ^ K0 * (Real.log (N : ℝ) + 1) ^ K0 := by rw [two_mul, pow_add]
  rw [hpow2]
  have hEk0 : (0 : ℝ) ≤ (N : ℝ) ^ (((sr2fsF (S.st xs) + L.k xs + sr2LSlack / 2 - S.w xs : ℚ) : ℝ)) :=
    Real.rpow_nonneg hN0.le _
  have hAMS0 : 0 ≤ A * MS := mul_nonneg (Real.rpow_nonneg hN0.le _) hMS0
  generalize (Real.log (N : ℝ) + 1) ^ K0 = Λ at *
  generalize (N : ℝ) ^ ((η : ℚ) : ℝ) = Nη at *
  generalize (N : ℝ) ^ (((sr2fsF (S.st xs) - S.d xs : ℚ) : ℝ)) = E0 at *
  generalize (N : ℝ) ^ (((sr2fsF (S.st xs) + L.k xs + sr2LSlack / 2 - S.w xs : ℚ) : ℝ)) = Ek at *
  -- per-tuple bound summed
  have hsum : (sys.map cost).sum ≤ M * (A * MS + (sys.map (sr2scPh L b wc N es)).sum) := by
    rw [hMS, ← List.sum_map_mul_left, ← List.sum_map_add, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun c hc => hcost c hc
  have hC0 := le_max_right C0 0
  set C := max C0 0
  set nA : ℝ := (sr2scNA L : ℝ)
  have hnA : 0 ≤ nA := Nat.cast_nonneg _
  have hE00 : 0 ≤ E0 := le_trans hEk0 hE1
  have hph2 : (sys.map (sr2scPh L b wc N es)).sum ≤ C * Λ * Nη * (E0 + nA * C * Λ * (E0 * Nη)) := by
    refine hph'.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add hE1 hmom
  refine hsum.trans ?_
  unfold sr2scKc
  have hk : A * MS + (sys.map (sr2scPh L b wc N es)).sum ≤
      (nA * C * Λ * (E0 * Nη)) + C * Λ * Nη * (E0 + nA * C * Λ * (E0 * Nη)) := add_le_add hmom hph2
  refine (mul_le_mul_of_nonneg_left hk hM).trans ?_
  apply le_of_sub_nonneg
  clear * - hM hΛ1 hNη hnA hC0 hE00
  have hΛ0 : 0 ≤ Λ := by linarith
  have hNη0 : 0 ≤ Nη := by linarith
  have e1 : 0 ≤ Λ * Λ - Λ := by nlinarith
  have e2 : 0 ≤ Nη * Nη - Nη := by nlinarith
  have e3 : 0 ≤ (Λ * Λ) * (Nη * Nη) - Λ * Nη := by nlinarith [mul_le_mul hΛ1 hNη (by linarith) hΛ0]
  have e4 : 0 ≤ (Λ * Λ) * (Nη * Nη) - Λ * Λ * Nη := by nlinarith [mul_nonneg (mul_nonneg hΛ0 hΛ0) e2]
  have e5 : 0 ≤ C * nA * E0 := by positivity
  have e6 : 0 ≤ C * E0 := by positivity
  nlinarith [mul_nonneg hM (mul_nonneg e5 e3), mul_nonneg hM (mul_nonneg e6 e3),
    mul_nonneg hM (mul_nonneg (mul_nonneg e5 hC0) e4)]

/-! ## 3. Every routed tuple is charged at least one unit -/

lemma sr2sc_childF_swap (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es σs : List ℕ) (p : ℕ)
    (sw : Bool) : sr2fsF (sr2stChild S L N es σs p sw) = sr2fsF (sr2stChild S L N es σs p false) ∧
      (sr2stChild S L N es σs p sw).R = (sr2stChild S L N es σs p false).R := by
  cases sw <;> (simp [sr2stChild, Sr2Lists.child, sr2fsF]; try ring)

/-- `ω_c ≥ N^{F_c}`. -/
lemma sr2sc_omega_ge (N : ℕ) (hN : 1 ≤ N) (cs : Sr2Lists) (c : Sr2Tup numR numJ w nP) :
    (N : ℝ) ^ ((sr2fsF cs : ℚ) : ℝ) ≤ sr2stOmega N cs c := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold sr2stOmega
  have e : (N : ℝ) ^ ((sr2fsF cs : ℚ) : ℝ) =
      (N : ℝ) ^ ((cs.R : ℚ) : ℝ) * (N : ℝ) ^ (((cs.A + cs.B : ℚ)) : ℝ) := by
    rw [← Real.rpow_add hN0]; unfold sr2fsF; push_cast; ring_nf
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hN0.le _)
  have h1 : (0 : ℝ) ≤ (c.cR : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ (c.lMass : ℝ) / (N : ℝ) ^ ((cs.B : ℚ) : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hN0.le _)
  linarith

/-- **Unit charge.** By route soundness and the kid room, the routed alternative charges a tuple
at least `1`: `ω_c N^{−(b+Σuσ)} ≥ N^{F_c − (b+Σuσ)} ≥ N^{F_K − d_K} ≥ 1`. -/
theorem sr2sc_charge_ge_one {S : Sr2NodeSpec} {L : Sr2LaySpec} {b : ℕ → ℕ → List ℚ → ℚ} {n : ℕ}
    {kids : Fin n → Sr2NodeSpec} {route : Sr2Route n} (hroute : Sr2RouteOK S L b kids route)
    {N : ℕ} (hN : 1 ≤ N) {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))
    (c : Sr2Tup numR numJ w nP) (hpop : c.pop < L.np) (hsig : c.sig.length = L.nb)
    (hR : 0 ≤ (sr2stChild S L N es c.sig c.pop false).R)
    (hG : (sr2stChild S L N es c.sig c.pop false).G ≤ (sr2stChild S L N es c.sig c.pop false).B ∧
      (sr2stChild S L N es c.sig c.pop false).G ≤ (sr2stChild S L N es c.sig c.pop false).A) :
    1 ≤ ((List.range (L.na c.pop)).map (sr2scOmB S L b N es c)).sum := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨-, hR0, -, hroom, α, hα, hF, -⟩ := hroute N es c.sig c.pop hdom hpop hsig hR hG
  obtain ⟨hFsw, -⟩ := sr2sc_childF_swap S L N es c.sig c.pop
    (route (max 1 (Nat.log2 N)) c.pop es c.sig).2.2
  have hpad := sr2stPad_nonneg (sr2stChild S L N es c.sig c.pop
    (route (max 1 (Nat.log2 N)) c.pop es c.sig).2.2)
    ((kids (route (max 1 (Nat.log2 N)) c.pop es c.sig).1).st
      ((route (max 1 (Nat.log2 N)) c.pop es c.sig).2.1.map (srExchRate N)))
  set K := kids (route (max 1 (Nat.log2 N)) c.pop es c.sig).1
  set ys := (route (max 1 (Nat.log2 N)) c.pop es c.sig).2.1.map (srExchRate N)
  obtain ⟨hd0, hdA, hdB, -, -⟩ := hroom
  rw [hFsw] at hF
  set cs := sr2stChild S L N es c.sig c.pop false
  set q : ℚ := b c.pop α (es.map (srExchRate N)) + L.usig N c.pop α c.sig
  have hq : q ≤ sr2fsF cs := by
    have : 0 ≤ sr2fsF (K.st ys) - K.d ys := by unfold sr2fsF; linarith
    linarith
  have hterm : 1 ≤ sr2scOmB S L b N es c α := by
    unfold sr2scOmB
    calc (1 : ℝ) ≤ (N : ℝ) ^ (((sr2fsF cs - q : ℚ)) : ℝ) :=
          Real.one_le_rpow hN1 (by exact_mod_cast sub_nonneg.2 hq)
      _ = (N : ℝ) ^ ((sr2fsF cs : ℚ) : ℝ) * (N : ℝ) ^ (-((q : ℚ) : ℝ)) := by
          rw [← Real.rpow_add hN0]; push_cast; ring_nf
      _ ≤ sr2stOmega N cs c * (N : ℝ) ^ (-((q : ℚ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (sr2sc_omega_ge N hN cs c) (Real.rpow_nonneg hN0.le _)
  refine hterm.trans ?_
  apply List.single_le_sum (fun x hx => by
    obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx; exact sr2scOmB_nonneg _ _ _ _ _ _ _)
  exact List.mem_map.2 ⟨α, List.mem_range.2 hα, rfl⟩

/-- The size slack `N^{σ/2}` of the charge is at least one. -/
lemma sr2sc_slack_ge_one {N : ℕ} (hN : 1 ≤ N) : (1 : ℝ) ≤ (N : ℝ) ^ ((sr2LSlack / 2 : ℚ) : ℝ) :=
  Real.one_le_rpow (by exact_mod_cast hN) (by
    have : (0 : ℚ) ≤ sr2LSlack / 2 := by sr2_slack
    exact_mod_cast this)

/-- `x ≤ N^{σ/2} x` for `x ≥ 0`. -/
lemma sr2sc_le_slack_mul {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ (N : ℝ) ^ ((sr2LSlack / 2 : ℚ) : ℝ) * x :=
  le_mul_of_one_le_left hx (sr2sc_slack_ge_one hN)

end Sys

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# S2a split: the per-tuple corrector (`ModSr2StepCorrStubs`)

The glue is an outer loop over the tuples of the
system (16-word headers at `TUP + 1 + 16 t`), plus the rate sum `sr2sc_sys_cost_le`
(`ModSr2StepCorrSum`) and the unit charge `sr2sc_charge_ge_one`.

Per tuple `c` (header at `H`), the corrector:
1. reads the header and `σs`, calls the route (`Sr2RouteImpl`, scale `L = max 1 (log₂ N)`) and the
   kid's spec program (`Sr2SpecImpl`) to get kid `κ`, orientation `sw`, `es'`, and the kid's
   dyadic order `dyK`. It picks the call order `w' = min w (dyK + 4)`;
2. reduces the child keys mod `2^{w'}`, merges equal keys keeping inverse lists (W11,
   `sr2pmrBuildInv_ends`), and transposes if `sw`;
3. batches at the kid's capacities (W7, `ModSr2BatchRam*`), passing the batch mask to the kid
   (`SrNodeRate2` accepts masks);
4. expands each returned merged solution into child-record pairs, keeps those that solve at the
   full order `2^w`, expands `ePre × lPre`, and debits `(1, j)` at `(p, a)`, `p` the read
   preimage and `a` the donor preimage's own pool.

* kid calls: `#batches · N^{F_K − d_K + ε} ≤ N^{2η} ω_c N^{−(b+Σuσ)}` (W7 batch count,
  dominance, route), plus incidence `Iw(w') N^{w_K − d_K} ≤ 2^{4/3} q_c N^{−(b+Σuσ)} redI(q_c)`
  (merged ≤ unmerged by `pre_ne`, `w' ≥ dyK`, `d_K ≥ b + Σuσ`);
* copying and scanning: every batch and the tuple's own CSR are at most `N^{F_K − d_K}` per
  batch / `ω_c N^{−(b+Σuσ)}` per tuple, by `Sr2KidRoom` and dominance;
* expansions: `redI(w') ≤ redI(w − 1)` if `w − 1 ≤ dyK + 4`; otherwise `K.w < S.w`, the route
  gives `b + Σuσ ≤ K.w`, and `redI(dyK + 4) ≤ redI(q_c) ≤ 2^{4/3} q_c N^{−(b+Σuσ)} redI(q_c)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The per-tuple facts of `Sr2TupOK` (everything but the two sums). -/
structure Sr2CorrTupPre (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (η : ℚ)
    {numR numJ w nP : ℕ} (c : Sr2Tup numR numJ w nP) : Prop where
  pop_lt : c.pop < L.np
  sig_len : c.sig.length = L.nb
  child_R : 0 ≤ (sr2stChild S L N es c.sig c.pop false).R
  child_G :
    let cs := sr2stChild S L N es c.sig c.pop false
    cs.G ≤ cs.B ∧ cs.G ≤ cs.A
  pre_ne : (∀ ρ i' e, e ∈ c.ti.E ρ i' → (c.ePre ρ i' e).Nonempty) ∧
    (∀ ρ j' l, l ∈ c.ti.L ρ j' → (c.lPre ρ j' l).Nonempty)
  sizes :
    let cs := sr2stChild S L N es c.sig c.pop false
    c.cI ≤ srExpSizeExact N (cs.A - cs.X + sr2LSlack / 4 + η) ∧
      c.cJ ≤ srExpSizeExact N (cs.B - cs.G + sr2LSlack / 4 + η) ∧
      c.ti.capA ≤ srExpSizeExact N (cs.A + sr2LSlack / 4 + η)

/-- Per-tuple charge `N^{σ/2} Σ_α ω_c N^{−(b+Σuσ)} + phase_c` (the summands of `Sr2TupOK`; `N^{σ/2}`:
the size slack `σ/4` of `Sr2TupOK.sizes`, squared in the pipe cost). -/
noncomputable def sr2scCharge (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ)
    (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) (N : ℕ) (es : List ℕ) {numR numJ w nP : ℕ}
    (c : Sr2Tup numR numJ w nP) : ℝ :=
  (N : ℝ) ^ ((sr2LSlack / 2 : ℚ) : ℝ) * ((List.range (L.na c.pop)).map (sr2scOmB S L b N es c)).sum +
    sr2scPh L b wc N es c

/-- **Per-tuple corrector contract.** Args `[N, 2^w, nP, nReads, BUCKETS, H, TUP, TEND] ++ es`.
The tuple at header `H` (inside `[TUP, TEND)`, read correctly from any memory agreeing there) has
its foreign marks subtracted from the buckets; everything below `TEND` outside the buckets is
kept; scratch is `[TEND, ∞)`. Cost `⌈C (log N+1)^K N^{ε + 2η} · charge_c⌉`. -/
def Sr2CorrTupRate (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ) {n : ℕ}
    (kids : Fin n → Sr2NodeSpec) (route : Sr2Route n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℚ, 0 < η →
    ∃ (N0 : ℕ) (P : Program) (i : ℕ) (need : List ℕ → Need) (C : ℝ) (K : ℕ),
      1 ≤ N0 ∧ 0 ≤ C ∧ PolyNeedN need ∧
      ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numJ w nP : ℕ)
        (c : Sr2Tup numR numJ w nP) (μ : ℕ → ℤ) (nReads BUCKETS H TUP TEND : ℕ),
        N0 ≤ N → S.dom (es.map (srExchRate N)) →
        Sr2TightOrd N (S.w (es.map (srExchRate N))) w →
        Sr2CorrTupPre S L N es η c →
        (∀ μ'' : ℕ → ℤ, (∀ a, TUP ≤ a → a < TEND → μ'' a = μ a) → Sr2TupAt μ'' H c) →
        TUP ≤ H → H + 16 ≤ TEND →
        (∀ ρ i' e, ∀ q ∈ c.ePre ρ i' e, q.1 < nReads) →
        BUCKETS + 3 * (nReads * nP) ≤ TUP →
        (∀ p < nReads, ∀ a : Fin nP,
          (c.fCnt p a : ℤ) ≤ μ (BUCKETS + 3 * (p * nP + a.val) + 1) ∧ μ (BUCKETS + 3 * (p * nP + a.val) + 1) ≤ lim.word ∧
            (c.fSum p a : ℤ) ≤ μ (BUCKETS + 3 * (p * nP + a.val) + 2) ∧ μ (BUCKETS + 3 * (p * nP + a.val) + 2) ≤ lim.word) →
        (need [N, nReads, nP, 2 ^ w, TEND - TUP]).Ok lim TEND dp →
        Meets lim (P ++ R) i dp
          ([(N : ℤ), ((2 ^ w : ℕ) : ℤ), (nP : ℤ), (nReads : ℤ), (BUCKETS : ℤ), (H : ℤ), (TUP : ℤ),
            (TEND : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
          ⌈C * (Real.log (N : ℝ) + 1) ^ K * (N : ℝ) ^ (ε + 2 * (η : ℝ)) *
            sr2scCharge S L b (sr2stWc kids route) N es c⌉₊
          (fun _ μ' =>
            (∀ p < nReads, ∀ a : Fin nP,
              μ' (BUCKETS + 3 * (p * nP + a.val)) = μ (BUCKETS + 3 * (p * nP + a.val)) ∧
              μ' (BUCKETS + 3 * (p * nP + a.val) + 1) =
                μ (BUCKETS + 3 * (p * nP + a.val) + 1) - (c.fCnt p a : ℤ) ∧
              μ' (BUCKETS + 3 * (p * nP + a.val) + 2) =
                μ (BUCKETS + 3 * (p * nP + a.val) + 2) - (c.fSum p a : ℤ)) ∧
            ∀ a < TEND, (a < BUCKETS ∨ BUCKETS + 3 * (nReads * nP) ≤ a) → μ' a = μ a)

set_option linter.unusedVariables false in
/-- **S2a core: the per-tuple corrector** (route + spec call, reduce/merge/transpose (W11),
batch (W7) and kid calls, expansion, full-order filter, debit). -/
def sr2sc_tup_rate.stmt {S : Sr2NodeSpec} {L : Sr2LaySpec} {b : ℕ → ℕ → List ℚ → ℚ} {n : ℕ}
    {kids : Fin n → Sr2NodeSpec} {route : Sr2Route n} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L)
    (hret : ∀ xs, S.dom xs → ∀ p < L.np, ∀ α < L.na p,
      S.d xs + 3 * sr2LSlack / 4 ≤ b p α xs + L.gain p α xs)
    (hroute : Sr2RouteOK S L b kids route) (himpl : Sr2RouteImpl route) {m : ℕ}
    (har : Sr2Arity S m) {kar : Fin n → ℕ} (hkar : ∀ i, Sr2Arity (kids i) (kar i))
    (hkspec : ∀ i, Sr2SpecImpl (kids i) (kar i))
    (hk : ∀ i, SrNodeRate2 (kids i)) (hbd : Sr2DomBd S) (hkbd : ∀ i, Sr2DomBd (kids i)) (_ :
    Sr2CorrTupRate S L b kids route) :
    Prop := True

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# S2a, second split: the per-tuple corrector from its parts (`ModSr2StepCorrTupStubs`)

| Stub | Part | Size |
|---|---|---|
| `sr2sc_sols_rate` | **child solutions**: prep (route, kid spec, `w' = min w (dyK+4)`), reduce mod `2^{w'}`, merge with inverse lists (W11), transpose, batch (W7), kid calls, map back (and a direct branch if RouteOK gets one); writes every child-record pair solving mod `2^{w'}` as 4-word position records | L |
| `sr2sc_expand_rate` | **expansion + debit**: per record, full-order test, `ePre × lPre`, debit `(1, j)` at (read `p`, donor pool `a`) | M |
| `sr2sc_recs_le_redI` | math: #records `≤ redI(w')` (by `pre_ne`); `sr2sc_redI_anti` is proved | S |
| `sr2sc_recs_le_region`, `sr2sc_recOK_congr` | math: records and their reads live in `[TUP, TEND)` | S |
| `sr2sc_redI_order_le` | math, used inside part 2: at `w' = min w (dyK + 4)`, `redI(w') ≤ 4 · phase_c` | S |

**Glue** (`sr2sc_tup_rate_done`): call part 2 with `OUT = TEND`, then part 3 with `REC = TEND`,
`SCR = TEND + 4·nrec`. Cost: `⌈C₂ … charge⌉ + C₃ (nrec + redI(w) + 1) + O(1)`, with
`nrec ≤ redI(w') ≤ 4·phase_c`, `redI(w) ≤ redI(w − 1) ≤ phase_c`, `1 ≤ charge`.

**Record format.** A record `(v, eP, j, lP)` names a child row `v < cR`, an `E` position `eP` of
row `v`, a right name `j < cJ` and an `L` position `lP` of cell `(v, j)` of the tuple's CSR (the
addresses are the header words `H + 4 … H + 9`). It is *solving at `w'`* if
`2^{w'} ∣ E_D[eP] + L_VAL[lP] − T_TAB[E_I[eP]·cJ + j]` (`sr2scRecOK`). Each record is written as
4 words.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A position record solving at order `2^{w'}`, read through the header at `H`. -/
def sr2scRecOK (μ : ℕ → ℤ) (H cR cJ w' : ℕ) (r : ℕ × ℕ × ℕ × ℕ) : Prop :=
  r.1 < cR ∧ r.2.2.1 < cJ ∧
    μ ((μ (H + 5)).toNat + r.1) ≤ r.2.1 ∧ (r.2.1 : ℤ) < μ ((μ (H + 5)).toNat + r.1 + 1) ∧
    μ ((μ (H + 8)).toNat + r.1 * cJ + r.2.2.1) ≤ r.2.2.2 ∧
    (r.2.2.2 : ℤ) < μ ((μ (H + 8)).toNat + r.1 * cJ + r.2.2.1 + 1) ∧
    ((2 ^ w' : ℕ) : ℤ) ∣ μ ((μ (H + 7)).toNat + r.2.1) + μ ((μ (H + 9)).toNat + r.2.2.2) -
      μ ((μ (H + 4)).toNat + (μ ((μ (H + 6)).toNat + r.2.1)).toNat * cJ + r.2.2.1)

/-- Words of a record list. -/
def sr2scRecWords (recs : List (ℕ × ℕ × ℕ × ℕ)) : List ℤ :=
  recs.flatMap fun r => [(r.1 : ℤ), (r.2.1 : ℤ), (r.2.2.1 : ℤ), (r.2.2.2 : ℤ)]

/-- **Child-solutions contract.** Args `[N, 2^w, H, TUP, TEND, OUT] ++ es`. Writes at `OUT` the
records of every child-record pair solving at some order `w' ≤ w` with `redI(w') ≤ 4 phase_c`,
returns their number, keeps everything below `OUT`. Cost `⌈C (log N+1)^K N^{ε+2η} charge_c⌉`. -/
def Sr2CorrSolsRate (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ) {n : ℕ}
    (kids : Fin n → Sr2NodeSpec) (route : Sr2Route n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℚ, 0 < η →
    ∃ (N0 : ℕ) (P : Program) (i : ℕ) (need : List ℕ → Need) (C : ℝ) (K : ℕ),
      1 ≤ N0 ∧ 0 ≤ C ∧ PolyNeedN need ∧
      ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numJ w nP : ℕ)
        (c : Sr2Tup numR numJ w nP) (μ : ℕ → ℤ) (H TUP TEND OUT : ℕ),
        N0 ≤ N → S.dom (es.map (srExchRate N)) →
        Sr2TightOrd N (S.w (es.map (srExchRate N))) w →
        Sr2CorrTupPre S L N es η c →
        (∀ μ'' : ℕ → ℤ, (∀ a, TUP ≤ a → a < TEND → μ'' a = μ a) → Sr2TupAt μ'' H c) →
        TUP ≤ H → H + 16 ≤ TEND → TEND ≤ OUT →
        (need [N, 2 ^ w, TEND - TUP]).Ok lim OUT dp →
        Meets lim (P ++ R) i dp
          ([(N : ℤ), ((2 ^ w : ℕ) : ℤ), (H : ℤ), (TUP : ℤ), (TEND : ℤ), (OUT : ℤ)] ++
            es.map (fun e : ℕ => (e : ℤ))) μ
          ⌈C * (Real.log (N : ℝ) + 1) ^ K * (N : ℝ) ^ (ε + 2 * (η : ℝ)) *
            sr2scCharge S L b (sr2stWc kids route) N es c⌉₊
          (fun res μ' => ∃ (w' : ℕ) (hw : w' ≤ w) (recs : List (ℕ × ℕ × ℕ × ℕ)),
            (c.redI w' hw : ℝ) ≤ 4 * sr2scPh L b (sr2stWc kids route) N es c ∧
            recs.Nodup ∧ (∀ r, r ∈ recs ↔ sr2scRecOK μ H c.cR c.cJ w' r) ∧
            res = (recs.length : ℤ) ∧ Seg μ' OUT (sr2scRecWords recs) ∧
            ∀ a < OUT, μ' a = μ a)

/-- **Expansion contract.** Args `[2^w, nP, nReads, BUCKETS, H, REC, nrec, SCR]`. Given at `REC`
the records of every child-record pair solving at some `w' ≤ w`, subtracts the foreign marks of
the tuple and keeps everything below `SCR` outside the buckets. Cost `C (nrec + redI(w) + 1)`. -/
def Sr2CorrExpandRate : Prop :=
  ∃ (P : Program) (i : ℕ) (need : List ℕ → Need) (C : ℕ), PolyNeedN need ∧
    ∀ (R : Program) (lim : Limits) (dp : ℕ) (numR numJ w nP : ℕ) (c : Sr2Tup numR numJ w nP)
      (μ : ℕ → ℤ) (nReads BUCKETS H TUP TEND REC SCR w' : ℕ) (_hw : w' ≤ w)
      (recs : List (ℕ × ℕ × ℕ × ℕ)),
      (∀ μ'' : ℕ → ℤ, (∀ a, TUP ≤ a → a < TEND → μ'' a = μ a) → Sr2TupAt μ'' H c) →
      TUP ≤ H → H + 16 ≤ TEND →
      (∀ ρ i' e, ∀ q ∈ c.ePre ρ i' e, q.1 < nReads) →
      BUCKETS + 3 * (nReads * nP) ≤ TUP → TEND ≤ REC →
      recs.Nodup → (∀ r, r ∈ recs ↔ sr2scRecOK μ H c.cR c.cJ w' r) →
      Seg μ REC (sr2scRecWords recs) →
      (∀ p < nReads, ∀ a : Fin nP,
        (c.fCnt p a : ℤ) ≤ μ (BUCKETS + 3 * (p * nP + a.val) + 1) ∧ μ (BUCKETS + 3 * (p * nP + a.val) + 1) ≤ lim.word ∧
          (c.fSum p a : ℤ) ≤ μ (BUCKETS + 3 * (p * nP + a.val) + 2) ∧ μ (BUCKETS + 3 * (p * nP + a.val) + 2) ≤ lim.word) →
      REC + 4 * recs.length ≤ SCR →
      (need [2 ^ w, nP, nReads, recs.length]).Ok lim SCR dp →
      Meets lim (P ++ R) i dp
        [((2 ^ w : ℕ) : ℤ), (nP : ℤ), (nReads : ℤ), (BUCKETS : ℤ), (H : ℤ), (REC : ℤ),
          (recs.length : ℤ), (SCR : ℤ)] μ
        (C * (recs.length + c.redI w le_rfl + 1))
        (fun _ μ' =>
          (∀ p < nReads, ∀ a : Fin nP,
            μ' (BUCKETS + 3 * (p * nP + a.val)) = μ (BUCKETS + 3 * (p * nP + a.val)) ∧
            μ' (BUCKETS + 3 * (p * nP + a.val) + 1) =
              μ (BUCKETS + 3 * (p * nP + a.val) + 1) - (c.fCnt p a : ℤ) ∧
            μ' (BUCKETS + 3 * (p * nP + a.val) + 2) =
              μ (BUCKETS + 3 * (p * nP + a.val) + 2) - (c.fSum p a : ℤ)) ∧
          ∀ a < SCR, (a < BUCKETS ∨ BUCKETS + 3 * (nReads * nP) ≤ a) → μ' a = μ a)

set_option linter.unusedVariables false in
/-- **Part 2: child solutions** (prep, W11 merge, transpose, W7 batching, kid calls). -/
def sr2sc_sols_rate.stmt {S : Sr2NodeSpec} {L : Sr2LaySpec} {b : ℕ → ℕ → List ℚ → ℚ} {n : ℕ}
    {kids : Fin n → Sr2NodeSpec} {route : Sr2Route n} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L)
    (hret : ∀ xs, S.dom xs → ∀ p < L.np, ∀ α < L.na p,
      S.d xs + 3 * sr2LSlack / 4 ≤ b p α xs + L.gain p α xs)
    (hroute : Sr2RouteOK S L b kids route) (himpl : Sr2RouteImpl route) {m : ℕ}
    (har : Sr2Arity S m) {kar : Fin n → ℕ} (hkar : ∀ i, Sr2Arity (kids i) (kar i))
    (hkspec : ∀ i, Sr2SpecImpl (kids i) (kar i))
    (hk : ∀ i, SrNodeRate2 (kids i)) (hbd : Sr2DomBd S) (hkbd : ∀ i, Sr2DomBd (kids i)) (_ :
    Sr2CorrSolsRate S L b kids route) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Part 3: expansion and debit.** -/
def sr2sc_expand_rate.stmt (_ : Sr2CorrExpandRate) :
    Prop := True

/-- **Math: `redI` is antitone in the order.** -/
theorem sr2sc_redI_anti {numR numJ w nP : ℕ} (c : Sr2Tup numR numJ w nP) {w1 w2 : ℕ}
    (h12 : w1 ≤ w2) (h2 : w2 ≤ w) : c.redI w2 h2 ≤ c.redI w1 (h12.trans h2) := by
  have htr : ∀ x : ZMod (2 ^ w), reduceMod (h12.trans h2) x = reduceMod h12 (reduceMod h2 x) := by
    intro x; unfold reduceMod; rw [← RingHom.comp_apply, ZMod.castHom_comp]
  unfold Sr2Tup.redI
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    refine ⟨hs.1, hs.2.1, ?_⟩
    rw [htr, htr, htr, ← map_add, hs.2.2]
  · intros; exact Nat.zero_le _

set_option linter.unusedVariables false in
/-- **Math: records live in the tuple's region.** Distinct solving records number at most
`(TEND − TUP)^3` (`v·cJ + j` indexes `L_OFF`, `eP < eOff cR` indexes `E_I`, `lP < lOff (cR cJ)`
indexes `LP_OFF`, all inside `[TUP, TEND)` since they are read from any agreeing memory; take
`μ'' = −1` outside the region). -/
def sr2sc_recs_le_region.stmt {numR numJ w nP : ℕ} (c : Sr2Tup numR numJ w nP) (μ : ℕ → ℤ)
    (H TUP TEND : ℕ) (hat : ∀ μ'' : ℕ → ℤ, (∀ a, TUP ≤ a → a < TEND → μ'' a = μ a) →
      Sr2TupAt μ'' H c) (hH : TUP ≤ H) (hH' : H + 16 ≤ TEND)
    {w' : ℕ} (recs : List (ℕ × ℕ × ℕ × ℕ)) (hnd : recs.Nodup)
    (hrec : ∀ r ∈ recs, sr2scRecOK μ H c.cR c.cJ w' r) (_ : recs.length ≤ (TEND - TUP) ^ 3) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Math: `sr2scRecOK` reads only the tuple's region** (same `−1` argument). -/
def sr2sc_recOK_congr.stmt {numR numJ w nP : ℕ} (c : Sr2Tup numR numJ w nP) (μ μ' : ℕ → ℤ)
    (H TUP TEND : ℕ) (hat : ∀ μ'' : ℕ → ℤ, (∀ a, TUP ≤ a → a < TEND → μ'' a = μ a) →
      Sr2TupAt μ'' H c) (hH : TUP ≤ H) (hH' : H + 16 ≤ TEND)
    (hag : ∀ a, TUP ≤ a → a < TEND → μ' a = μ a) (w' : ℕ) (r : ℕ × ℕ × ℕ × ℕ) (_ :
    sr2scRecOK μ' H c.cR c.cJ w' r ↔ sr2scRecOK μ H c.cR c.cJ w' r) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Math: every record is a child-record pair with a preimage pair** (`pre_ne`). -/
def sr2sc_recs_le_redI.stmt {numR numJ w nP : ℕ} (c : Sr2Tup numR numJ w nP) (μ : ℕ → ℤ)
    (H TUP TEND : ℕ) (hat : ∀ μ'' : ℕ → ℤ, (∀ a, TUP ≤ a → a < TEND → μ'' a = μ a) →
      Sr2TupAt μ'' H c)
    (hne : (∀ ρ i' e, e ∈ c.ti.E ρ i' → (c.ePre ρ i' e).Nonempty) ∧
      (∀ ρ j' l, l ∈ c.ti.L ρ j' → (c.lPre ρ j' l).Nonempty))
    {w' : ℕ} (hw : w' ≤ w) (recs : List (ℕ × ℕ × ℕ × ℕ)) (hnd : recs.Nodup)
    (hrec : ∀ r, r ∈ recs ↔ sr2scRecOK μ H c.cR c.cJ w' r) (_ : recs.length ≤ c.redI w' hw) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Math (for part 2): the call order.** With `dyK = ⌊log₂N · K.w⌋` of the routed kid and
`w' = min w (dyK + 4)`, `redI(w') ≤ 4 phase_c`. Case `w − 1 ≤ dyK + 4`: the first phase term.
Otherwise `dyK < dyS`, so `K.w < S.w`, the route gives `b + Σuσ ≤ K.w`, and
`q_c N^{−(b+Σuσ)} ≥ 2^{−K.w−1} ≥ 2^{−4/3}` (`srExpSizeExact_ge_rpow`, `K.w ≤ S.w < 1/3`). -/
def sr2sc_redI_order_le.stmt {S : Sr2NodeSpec} {L : Sr2LaySpec} {b : ℕ → ℕ → List ℚ → ℚ} {n : ℕ}
    {kids : Fin n → Sr2NodeSpec} {route : Sr2Route n} (hset : Sr2StepSetup S L)
    (hroute : Sr2RouteOK S L b kids route) {N : ℕ} (hN : 2 ≤ N) {es : List ℕ} {η : ℚ}
    (hdom : S.dom (es.map (srExchRate N))) {numR numJ w nP : ℕ}
    (hord : Sr2TightOrd N (S.w (es.map (srExchRate N))) w) (c : Sr2Tup numR numJ w nP)
    (hpre : Sr2CorrTupPre S L N es η c) (_ :
    (c.redI (min w (srDyadicExpExact (Nat.log2 N) (sr2stWc kids route c.pop N es c.sig) + 4))
      (Nat.min_le_left _ _) : ℝ) ≤ 4 * sr2scPh L b (sr2stWc kids route) N es c) :
    Prop := True

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# S2a part 2 (child solutions), definitions (`ModSr2StepCorrSolsDefs`)

* `sr2so_pipe_rate` (RAM): the **per-kid pipeline** `Sr2SolsPipe K` for one node family `K` with
  `SrNodeRate2 K`: kid spec call, call order `w' = min w (dyK + 4)` (`sr2soOrd`), reduce mod
  `2^{w'}`, merge with inverse lists (W11), orient (`sw`), batch (W7) with kid calls, map back and
  expand to position records. Its cost is stated in the combinatorial terms of the tuple and the
  kid's dyadic capacities (`sr2soPipeCost`).
* `sr2so_cost_le` (math): for the routed kid, `sr2soPipeCost ≤ C (log N+1)^K N^{2η} charge_c`.

The glue (`ModSr2StepCorrSols`) reads the header, copies `es ++ σs`, computes
`max 1 (log₂ N)`, calls the route (`Sr2RouteImpl`), and dispatches on the kid index to the
pipeline of that kid (`es'` is passed in memory at `ESP`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Child-solution records solving at order `w'` written at `OUT` (the post of the pipeline). -/
def sr2soRecsPost (μ : ℕ → ℤ) (H cR cJ w' OUT : ℕ) : ℤ → (ℕ → ℤ) → Prop := fun res μ' =>
  ∃ recs : List (ℕ × ℕ × ℕ × ℕ), recs.Nodup ∧ (∀ r, r ∈ recs ↔ sr2scRecOK μ H cR cJ w' r) ∧
    res = (recs.length : ℤ) ∧ Seg μ' OUT (sr2scRecWords recs) ∧ ∀ a < OUT, μ' a = μ a

/-- Kid dyadic exponent `⌊log₂N · r⌋` at the kid parameters. -/
def sr2soDy (N : ℕ) (r : ℚ) : ℕ := srDyadicExpExact (Nat.log2 N) r

/-- The call order `w' = min w (dyK + 4)` of kid `K` at parameters `es'`. -/
def sr2soOrd (K : Sr2NodeSpec) (N : ℕ) (es' : List ℕ) (w : ℕ) : ℕ :=
  min w (sr2soDy N (K.w (es'.map (srExchRate N))) + 4)

theorem sr2soOrd_le (K : Sr2NodeSpec) (N : ℕ) (es' : List ℕ) (w : ℕ) :
    sr2soOrd K N es' w ≤ w := Nat.min_le_left _ _

/-- The batch capacities of kid `K` at `es'`, from its dyadic exponents:
`(S, nI, nJ, a, b) = (2^{dyR}, 2^{dyA − dyX}, 2^{dyB − dyG}, 2^{dyA}, 2^{dyB})`. -/
def sr2soCaps (K : Sr2NodeSpec) (N : ℕ) (es' : List ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let s := K.st (es'.map (srExchRate N))
  (2 ^ sr2soDy N s.R, 2 ^ (sr2soDy N s.A - sr2soDy N s.X), 2 ^ (sr2soDy N s.B - sr2soDy N s.G),
    2 ^ sr2soDy N s.A, 2 ^ sr2soDy N s.B)

section Tup

variable {numR numJ w nP : ℕ}

/-- `E` records of row `v` of the tuple instance. -/
def sr2soERow (c : Sr2Tup numR numJ w nP) (v : Fin c.cR) : ℕ := ∑ i, (c.ti.E v i).card

/-- `L` records of row `v` of the tuple instance. -/
def sr2soLRow (c : Sr2Tup numR numJ w nP) (v : Fin c.cR) : ℕ := ∑ j, (c.ti.L v j).card

/-- **Cost of the pipeline** of kid `K` on tuple `c` in orientation `sw` (`true`: transposed,
the kid's `E` side is the tuple's `L` side). With the kid's capacities
`(S, nI, nJ, a, b) = sr2soCaps`, oriented name counts `n1, n2`, row counts `r1 v, r2 v`,
`P = 1 + n1/nI`, `Q = 1 + n2/nJ`, `w' = sr2soOrd`:

* kid calls: `N^{F_K − d_K} · (P Q + S⁻¹ Σ_v (P + r1 v / a)(Q + r2 v / b))` (the W7 batch count
  times the per-batch budget; per-batch materialization `S + S a + S nJ + S b ≤ 4 N^{F_K−d_K}` by
  `Sr2KidRoom`), plus the incidence `(N^{w_K − d_K} + w + 1) · I_{w'}` (merged ≤ unmerged; also
  pays the outputs and the expansion, which locates merged keys by an `O(w)` search);
* merging (radix passes), orienting, per interval pair row scans and sub-tables:
  `(w + 1)(cR P Q + Σ_v (r1 v + r2 v) + cR (n1 + n2 + 1) + cI cJ + n1 + n2 + 1)`. -/
noncomputable def sr2soPipeCost (K : Sr2NodeSpec) (N : ℕ) (es' : List ℕ)
    (c : Sr2Tup numR numJ w nP) (sw : Bool) : ℝ :=
  let ys := es'.map (srExchRate N)
  let s := K.st ys
  let cp := sr2soCaps K N es'
  let n1 : ℝ := if sw then (c.cJ : ℝ) else (c.cI : ℝ)
  let n2 : ℝ := if sw then (c.cI : ℝ) else (c.cJ : ℝ)
  let r1 : Fin c.cR → ℝ := fun v => if sw then (sr2soLRow c v : ℝ) else (sr2soERow c v : ℝ)
  let r2 : Fin c.cR → ℝ := fun v => if sw then (sr2soERow c v : ℝ) else (sr2soLRow c v : ℝ)
  let P : ℝ := 1 + n1 / (cp.2.1 : ℝ)
  let Q : ℝ := 1 + n2 / (cp.2.2.1 : ℝ)
  (N : ℝ) ^ (((sr2fsF s - K.d ys : ℚ)) : ℝ) *
      (P * Q + (∑ v, (P + r1 v / (cp.2.2.2.1 : ℝ)) * (Q + r2 v / (cp.2.2.2.2 : ℝ))) / (cp.1 : ℝ)) +
    ((N : ℝ) ^ (((K.w ys - K.d ys : ℚ)) : ℝ) + (w : ℝ) + 1) *
      (reducedSolCount c.ti (sr2soOrd_le K N es' w) : ℝ) +
    ((w : ℝ) + 1) * ((c.cR : ℝ) * P * Q + ∑ v, (r1 v + r2 v) + (c.cR : ℝ) * (n1 + n2 + 1) +
      (c.cI : ℝ) * c.cJ + n1 + n2 + 1)

end Tup

/-- **Per-kid pipeline contract.** Args `[N, 2^w, H, TUP, TEND, OUT, sw, ESP, W]`, the kid
parameters `es'` at `ESP` (`ESP ≥ OUT + 4 (TEND − TUP)^3`, room for the records), scratch
`[W, ∞)`. Writes at `OUT` the records of every child-record pair of the tuple at `H` solving at
`w' = sr2soOrd K N es' w`, returns their number, keeps everything below `OUT`. Cost
`⌈C (log N+1)^K N^ε · sr2soPipeCost⌉`. -/
def Sr2SolsPipe (K : Sr2NodeSpec) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (N0 : ℕ) (P : Program) (i : ℕ) (need : List ℕ → Need) (C : ℝ) (Kp : ℕ),
      1 ≤ N0 ∧ 0 ≤ C ∧ PolyNeedN need ∧
      ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es' : List ℕ) (numR numJ w nP : ℕ)
        (c : Sr2Tup numR numJ w nP) (sw : Bool) (μ : ℕ → ℤ) (H TUP TEND OUT ESP W : ℕ),
        N0 ≤ N → K.dom (es'.map (srExchRate N)) →
        0 ≤ (K.st (es'.map (srExchRate N))).R →
        Sr2KidRoom (K.st (es'.map (srExchRate N))) (K.d (es'.map (srExchRate N))) →
        (∀ μ'' : ℕ → ℤ, (∀ a, TUP ≤ a → a < TEND → μ'' a = μ a) → Sr2TupAt μ'' H c) →
        TUP ≤ H → H + 16 ≤ TEND → TEND ≤ OUT → OUT + 4 * (TEND - TUP) ^ 3 ≤ ESP →
        (∀ q (hq : q < es'.length), μ (ESP + q) = (es'[q] : ℤ)) → ESP + es'.length ≤ W →
        (need [N, 2 ^ w, TEND - TUP]).Ok lim W dp →
        Meets lim (P ++ R) i dp
          [(N : ℤ), ((2 ^ w : ℕ) : ℤ), (H : ℤ), (TUP : ℤ), (TEND : ℤ), (OUT : ℤ),
            (if sw then 1 else 0), (ESP : ℤ), (W : ℤ)] μ
          ⌈C * (Real.log (N : ℝ) + 1) ^ Kp * (N : ℝ) ^ ε * sr2soPipeCost K N es' c sw⌉₊
          (sr2soRecsPost μ H c.cR c.cJ (sr2soOrd K N es' w) OUT)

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
# S2a part 2 (child solutions), parameter bounds (`ModSr2StepCorrSolsBd`)

The route call costs `C ((es ++ σs).sum + …)^K`. Its inputs are polylog in `N`:
* `sr2so_es_le`: served parameters are bounded (`Sr2DomBd`), so every `e ∈ es` is at most
  `B · max 1 (log₂ N)`;
* `sr2so_sig_le`: a tuple's crossing counts satisfy `σs.sum ≤ B · max 1 (log₂ N)`, since the child
  row rate `R − t − σ/L ≥ 0` and `R`, `t` are convex mixtures of block constants;
* `sr2so_log2_le`: `max 1 (log₂ N) ≤ 2 (log N + 1)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2so_lg_pos (N : ℕ) : (0 : ℚ) < (max 1 (Nat.log2 N) : ℚ) :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

/-- Served parameters are at most `B · max 1 (log₂ N)`. -/
theorem sr2so_es_le {S : Sr2NodeSpec} (hbd : Sr2DomBd S) :
    ∃ B : ℕ, ∀ (N : ℕ) (es : List ℕ), S.dom (es.map (srExchRate N)) →
      ∀ e ∈ es, e ≤ B * max 1 (Nat.log2 N) := by
  obtain ⟨B, hB⟩ := hbd
  refine ⟨⌈B⌉₊, fun N es hdom e he => ?_⟩
  have hx := hB _ hdom (srExchRate N e) (List.mem_map_of_mem he)
  have hL := sr2so_lg_pos N
  unfold srExchRate at hx
  rw [div_le_iff₀ hL] at hx
  have h1 : (e : ℚ) ≤ (⌈B⌉₊ : ℚ) * (max 1 (Nat.log2 N) : ℚ) :=
    le_trans hx (mul_le_mul_of_nonneg_right (Nat.le_ceil B) hL.le)
  have h2 : ((⌈B⌉₊ * max 1 (Nat.log2 N) : ℕ) : ℚ) = (⌈B⌉₊ : ℚ) * (max 1 (Nat.log2 N) : ℚ) := by
    push_cast; rfl
  exact_mod_cast h1.trans_eq h2.symm

theorem sr2so_sum_le {l : List ℕ} {c : ℕ} (h : ∀ e ∈ l, e ≤ c) : l.sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons]
    have := h a (by simp)
    have := ih (fun e he => h e (by simp [he]))
    nlinarith

/-- A convex mixture is at most the sum of absolute values. -/
theorem sr2so_mix_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {xs : List ℚ}
    (hdom : S.dom xs) (f : Fin L.nb → ℚ) : L.mix xs f ≤ ∑ j, |f j| := by
  unfold Sr2LaySpec.mix
  refine Finset.sum_le_sum fun j _ => ?_
  have h0 := hL.lam_nonneg xs hdom j
  have h1 : L.lam xs j ≤ 1 := by
    rw [← hL.lam_sum xs hdom]
    exact Finset.single_le_sum (fun i _ => hL.lam_nonneg xs hdom i) (Finset.mem_univ j)
  calc L.lam xs j * f j ≤ L.lam xs j * |f j| := mul_le_mul_of_nonneg_left (le_abs_self _) h0
    _ ≤ 1 * |f j| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = |f j| := one_mul _

/-- Crossing counts of a tuple with a nonnegative child row rate are `≤ B · max 1 (log₂ N)`. -/
theorem sr2so_sig_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) :
    ∃ B : ℕ, ∀ (N : ℕ) (es σs : List ℕ) (p : ℕ), S.dom (es.map (srExchRate N)) → p < L.np →
      0 ≤ (sr2stChild S L N es σs p false).R → σs.sum ≤ B * max 1 (Nat.log2 N) := by
  let Bq : ℚ := ∑ j : Fin L.nb, (|(L.blk j).s.R| +
    ∑ q ∈ Finset.range L.np, |(L.pop j q).t|)
  refine ⟨⌈Bq⌉₊, fun N es σs p hdom hp hR => ?_⟩
  set xs := es.map (srExchRate N)
  have hst := hL.st xs hdom
  simp only [sr2stChild, Sr2Lists.child, Bool.false_eq_true, if_false, ite_false] at hR
  rw [hst] at hR
  simp only [Sr2LaySpec.st] at hR
  have hmix : L.mix xs (fun j => (L.blk j).s.R) - L.mix xs (fun j => (L.pop j p).t) =
      L.mix xs (fun j => (L.blk j).s.R - (L.pop j p).t) := by
    unfold Sr2LaySpec.mix
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hle := sr2so_mix_le hL hdom (fun j => (L.blk j).s.R - (L.pop j p).t)
  have hB : ∑ j : Fin L.nb, |(L.blk j).s.R - (L.pop j p).t| ≤ Bq := by
    refine Finset.sum_le_sum fun j _ => ?_
    refine (abs_sub _ _).trans (add_le_add (le_refl _) ?_)
    exact Finset.single_le_sum (f := fun q => |(L.pop j q).t|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 hp)
  have hx : srExchRate N σs.sum ≤ Bq := by linarith
  have hL0 := sr2so_lg_pos N
  unfold srExchRate at hx
  rw [div_le_iff₀ hL0] at hx
  have h1 : (σs.sum : ℚ) ≤ (⌈Bq⌉₊ : ℚ) * (max 1 (Nat.log2 N) : ℚ) :=
    le_trans hx (mul_le_mul_of_nonneg_right (Nat.le_ceil Bq) hL0.le)
  have h2 : ((⌈Bq⌉₊ * max 1 (Nat.log2 N) : ℕ) : ℚ) = (⌈Bq⌉₊ : ℚ) * (max 1 (Nat.log2 N) : ℚ) := by
    push_cast; rfl
  exact_mod_cast h1.trans_eq h2.symm

/-- `max 1 (log₂ N) ≤ 2 (log N + 1)`. -/
theorem sr2so_log2_le {N : ℕ} (hN : 1 ≤ N) :
    ((max 1 (Nat.log2 N) : ℕ) : ℝ) ≤ 2 * (Real.log (N : ℝ) + 1) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog0 := Real.log_nonneg hN1
  rcases le_total 1 (Nat.log2 N) with h | h
  · rw [max_eq_right h]
    have hp : 2 ^ Nat.log2 N ≤ N := by
      rw [Nat.log2_eq_log_two]; exact Nat.pow_log_le_self 2 (by omega)
    have hpr : ((2 : ℝ)) ^ (Nat.log2 N) ≤ N := by exact_mod_cast hp
    have hl : (Nat.log2 N : ℝ) * Real.log 2 ≤ Real.log N := by
      have := Real.log_le_log (by positivity) hpr
      rwa [Real.log_pow] at this
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    nlinarith
  · rw [max_eq_left h]; push_cast; linarith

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
# S2a: corrections through the kids (`ModSr2StepCorr`)

Proves `sr2st_corr_of_kids_done : type_of% @sr2st_corr_of_kids` from the per-tuple corrector
`sr2sc_tup_rate` (`ModSr2StepCorrStubs`).

**Program.** Procedure `0` reads the tuple count at `TUP` and calls the per-tuple corrector
(linked behind it with `Program.behind`) on every header `TUP + 1 + 16 t`, forwarding the
parameters. Locals: arguments `0..6+m` (`m` = arity of `S`), count `7+m`, index `8+m`,
result sink `9+m`.

**Rate.** Per tuple `⌈C (log N+1)^K N^{ε+2η} charge_c⌉` plus a constant; the constant is paid
by `charge_c ≥ 1` (`sr2sc_charge_ge_one`), and the charges sum to `Kc (log N+1)^{2K0}
N^{F−d+2η}` (`sr2sc_sys_cost_le`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Where the tuple system lies -/

section Region

variable {numR numJ w nP : ℕ}

/-- From the locality of the tuple system: `TUP < TEND`, the count, and every 16-word header
lies inside `[TUP, TEND)` and is read correctly from any memory agreeing there. -/
theorem sr2sc_region {μ : ℕ → ℤ} {TUP TEND : ℕ} {sys : List (Sr2Tup numR numJ w nP)}
    (h : Sr2TupMemLoc μ TUP TEND sys) :
    TUP < TEND ∧ μ TUP = (sys.length : ℤ) ∧
      ∀ t (ht : t < sys.length), TUP + 1 + 16 * t + 16 ≤ TEND ∧
        ∀ μ'' : ℕ → ℤ, (∀ a, TUP ≤ a → a < TEND → μ'' a = μ a) →
          Sr2TupAt μ'' (TUP + 1 + 16 * t) (sys[t]'ht) := by
  classical
  let μ'' : ℕ → ℤ := fun a => if TUP ≤ a ∧ a < TEND then μ a else -1
  have hag : ∀ a, TUP ≤ a → a < TEND → μ'' a = μ a := fun a h1 h2 => by simp [μ'', h1, h2]
  have hm := h μ'' hag
  have hout : ∀ a, μ'' a ≠ -1 → TUP ≤ a ∧ a < TEND := by
    intro a ha
    by_contra hc
    exact ha (by simp [μ'', hc])
  refine ⟨?_, (h μ (fun _ _ _ => rfl)).1, fun t ht => ⟨?_, fun μ3 h3 => (h μ3 h3).2 t ht⟩⟩
  · have := hout TUP (by rw [hm.1]; omega)
    exact this.2
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h15, -⟩ :=
      hm.2 t ht
    have := hout (TUP + 1 + 16 * t + 15) (by rw [h15]; omega)
    omega

end Region

/-! ## 2. The program -/

/-- Arguments of the per-tuple call: `[N, 2^w, nP, nReads, BUCKETS, H, TUP, TEND] ++ es`, with
`H = TUP + 1 + 16 t`. -/
def sr2scArgs (m : ℕ) : List Expr :=
  [v 0, v 1, v 2, v 3, v 4, v 5 +' k 1 +' k 16 *' v (8 + m), v 5, v 6] ++
    (List.range m).map fun j => v (7 + j)

/-- The outer loop over the tuples (procedure `0`; the per-tuple corrector at `iT`). -/
def sr2scBody (m iT : ℕ) : Stmt :=
  .set (7 + m) (M (v 5)) ;; .set (8 + m) (k 0) ;;
  .while (v (8 + m) <' v (7 + m))
    (.call iT (sr2scArgs m) (9 + m) ;; .set (8 + m) (v (8 + m) +' k 1))

/-- The linked program: the outer loop, then the per-tuple corrector. -/
def sr2scProg (m iT : ℕ) (PT : Program) : Program :=
  Program.behind [sr2scBody m (iT + 1)] PT

theorem sr2scArgs_cost (m : ℕ) : ((sr2scArgs m).map Expr.cost).sum = 14 + m := by
  have : ((List.range m).map fun j => (v (7 + j) : Expr).cost) = List.replicate m 1 := by
    apply List.ext_getElem <;> simp
  simp only [sr2scArgs, List.map_append, List.sum_append, List.map_map, Function.comp_def, this,
    List.sum_replicate]
  simp [Expr.cost]

/-- The value list of the call. -/
theorem sr2scArgs_val {m : ℕ} {loc : ℕ → ℤ} (μ : ℕ → ℤ) {vals : List ℤ} (hlen : vals.length = 7 + m)
    (hloc : ∀ j < 7 + m, loc j = vals.getD j 0) (t : ℕ) (ht : loc (8 + m) = t) :
    (sr2scArgs m).map (·.val ⟨loc, μ⟩) =
      [vals.getD 0 0, vals.getD 1 0, vals.getD 2 0, vals.getD 3 0, vals.getD 4 0,
        vals.getD 5 0 + 1 + 16 * t, vals.getD 5 0, vals.getD 6 0] ++ vals.drop 7 := by
  simp only [sr2scArgs, List.map_append, List.map_cons, List.map_nil, List.map_map]
  congr 1
  · simp only [Expr.val, Op.eval, ht, hloc 0 (by omega), hloc 1 (by omega), hloc 2 (by omega),
      hloc 3 (by omega), hloc 4 (by omega), hloc 5 (by omega), hloc 6 (by omega)]
    push_cast; ring_nf
  · apply List.ext_getElem
    · simp [hlen]
    · intro j h1 h2
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply, Expr.val,
        List.getElem_drop]
      rw [hloc (7 + j) (by simp at h1; omega)]
      rw [List.getD_eq_getElem _ _ (by simp at h1; omega)]

/-! ## 3. The loop -/

section Loop

variable {numR numJ w nP : ℕ}

/-- A prefix sum plus the next term is at most the total (for the word bounds of the debits). -/
theorem sr2sc_take_add_le {α : Type*} (l : List α) (f : α → ℕ) (t : ℕ) (ht : t < l.length) :
    ((l.take t).map fun c => (f c : ℤ)).sum + (f (l[t]'ht) : ℤ) ≤ ((l.map f).sum : ℕ) := by
  have e1 : l.take (t + 1) = l.take t ++ [l[t]'ht] := List.take_succ_eq_append_getElem ht
  have e2 : ((l.map f).sum : ℤ) = ((l.take (t + 1)).map fun c => (f c : ℤ)).sum +
      ((l.drop (t + 1)).map fun c => (f c : ℤ)).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop, Nat.cast_list_sum,
      List.map_map]; rfl
  have e3 : 0 ≤ ((l.drop (t + 1)).map fun c => (f c : ℤ)).sum :=
    List.sum_nonneg fun x hx => by obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx; positivity
  rw [e2, e1, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  linarith

theorem sr2sc_take_nonneg {α : Type*} (l : List α) (f : α → ℕ) (t : ℕ) :
    0 ≤ ((l.take t).map fun c => (f c : ℤ)).sum :=
  List.sum_nonneg fun x hx => by obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx; positivity

/-- Memory after the first `t` tuples: bucket marks lowered by their foreign marks, tags and
everything else below `TEND` kept. -/
def sr2scMemInv (μ μ' : ℕ → ℤ) (sys : List (Sr2Tup numR numJ w nP)) (t nReads BUCKETS TEND : ℕ) :
    Prop :=
  (∀ p < nReads, ∀ a : Fin nP,
    μ' (BUCKETS + 3 * (p * nP + a.val)) = μ (BUCKETS + 3 * (p * nP + a.val)) ∧
    μ' (BUCKETS + 3 * (p * nP + a.val) + 1) = μ (BUCKETS + 3 * (p * nP + a.val) + 1) -
      ((sys.take t).map fun c => (c.fCnt p a : ℤ)).sum ∧
    μ' (BUCKETS + 3 * (p * nP + a.val) + 2) = μ (BUCKETS + 3 * (p * nP + a.val) + 2) -
      ((sys.take t).map fun c => (c.fSum p a : ℤ)).sum) ∧
  ∀ a < TEND, (a < BUCKETS ∨ BUCKETS + 3 * (nReads * nP) ≤ a) → μ' a = μ a

/-- The postcondition of one per-tuple call. -/
def sr2scStepPost (c : Sr2Tup numR numJ w nP) (nReads BUCKETS TEND : ℕ) (μ : ℕ → ℤ) :
    ℤ → (ℕ → ℤ) → Prop := fun _ μ' =>
  (∀ p < nReads, ∀ a : Fin nP,
    μ' (BUCKETS + 3 * (p * nP + a.val)) = μ (BUCKETS + 3 * (p * nP + a.val)) ∧
    μ' (BUCKETS + 3 * (p * nP + a.val) + 1) =
      μ (BUCKETS + 3 * (p * nP + a.val) + 1) - (c.fCnt p a : ℤ) ∧
    μ' (BUCKETS + 3 * (p * nP + a.val) + 2) =
      μ (BUCKETS + 3 * (p * nP + a.val) + 2) - (c.fSum p a : ℤ)) ∧
  ∀ a < TEND, (a < BUCKETS ∨ BUCKETS + 3 * (nReads * nP) ≤ a) → μ' a = μ a

theorem sr2scMemInv_zero (μ : ℕ → ℤ) (sys : List (Sr2Tup numR numJ w nP))
    (nReads BUCKETS TEND : ℕ) : sr2scMemInv μ μ sys 0 nReads BUCKETS TEND := by
  refine ⟨fun p _ a => ?_, fun _ _ _ => rfl⟩
  simp

theorem sr2scMemInv_succ {μ μt μ' : ℕ → ℤ} {sys : List (Sr2Tup numR numJ w nP)}
    {t nReads BUCKETS TEND : ℕ} (ht : t < sys.length) {r : ℤ}
    (hI : sr2scMemInv μ μt sys t nReads BUCKETS TEND)
    (hS : sr2scStepPost (sys[t]'ht) nReads BUCKETS TEND μt r μ') :
    sr2scMemInv μ μ' sys (t + 1) nReads BUCKETS TEND := by
  have htake : sys.take (t + 1) = sys.take t ++ [sys[t]'ht] := by
    rw [List.take_add_one, List.getElem?_eq_getElem ht]; rfl
  refine ⟨fun p hp a => ?_, fun a ha hb => (hS.2 a ha hb).trans (hI.2 a ha hb)⟩
  obtain ⟨h0, h1, h2⟩ := hS.1 p hp a
  obtain ⟨g0, g1, g2⟩ := hI.1 p hp a
  refine ⟨h0.trans g0, ?_, ?_⟩
  · rw [h1, g1, htake, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · rw [h2, g2, htake, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

/-- Invariant of the loop before round `t`. -/
def sr2scLoopInv (m : ℕ) (vals : List ℤ) (len : ℕ) (μ : ℕ → ℤ)
    (sys : List (Sr2Tup numR numJ w nP)) (nReads BUCKETS TEND : ℕ) (t : ℕ) (σ : State) : Prop :=
  (∀ j < 7 + m, σ.loc j = vals.getD j 0) ∧ σ.loc (7 + m) = len ∧ σ.loc (8 + m) = t ∧
    sr2scMemInv μ σ.mem sys t nReads BUCKETS TEND

/-- **The loop.** Given the per-tuple calls, the outer body ends after all tuples with the
memory invariant at `sys.length`. -/
theorem sr2sc_body_ends {lim : Limits} {Prog : Program} {d : ℕ} (m iTe : ℕ)
    {vals : List ℤ} (hlen : vals.length = 7 + m) {μ : ℕ → ℤ}
    {sys : List (Sr2Tup numR numJ w nP)} {nReads BUCKETS TUP TEND : ℕ}
    (h5 : vals.getD 5 0 = (TUP : ℤ)) (hcnt : μ TUP = (sys.length : ℤ))
    (hhd : ∀ t, t < sys.length → TUP + 1 + 16 * t + 16 ≤ TEND)
    (hTUP : TUP < lim.space) (hword : (TEND : ℤ) ≤ lim.word) (h16 : (16 : ℤ) ≤ lim.word)
    (hd : d < lim.depth) (Tt : ℕ → ℕ)
    (hcall : ∀ t (ht : t < sys.length) (μt : ℕ → ℤ),
      sr2scMemInv μ μt sys t nReads BUCKETS TEND →
      Meets lim Prog iTe (d + 1)
        ([vals.getD 0 0, vals.getD 1 0, vals.getD 2 0, vals.getD 3 0, vals.getD 4 0,
          vals.getD 5 0 + 1 + 16 * t, vals.getD 5 0, vals.getD 6 0] ++ vals.drop 7) μt (Tt t)
        (sr2scStepPost (sys[t]'ht) nReads BUCKETS TEND μt)) :
    Ends lim Prog d (sr2scBody m iTe) ⟨frame vals, μ⟩
      (∑ t ∈ Finset.range sys.length, (24 + m + Tt t) + 10)
      (fun σ' => sr2scMemInv μ σ'.mem sys sys.length nReads BUCKETS TEND) := by
  unfold sr2scBody
  have hv5 : frame vals 5 = (TUP : ℤ) := by simpa [frame] using h5
  refine Ends.setThen ?_ (by
    simp only [Expr.Safe, Expr.val, hv5, Limits.Addr, true_and]
    exact ⟨by positivity, by exact_mod_cast hTUP⟩) (by simp [Expr.cost])
  refine Ends.setThen ?_ (by simp only [Expr.Safe]; omega) (by simp [Expr.cost])
  have hI0 : sr2scLoopInv m vals sys.length μ sys nReads BUCKETS TEND 0
      ⟨Function.update (Function.update (frame vals) (7 + m) ((M (v 5)).val ⟨frame vals, μ⟩))
        (8 + m) ((k 0).val ⟨Function.update (frame vals) (7 + m)
          ((M (v 5)).val ⟨frame vals, μ⟩), μ⟩), μ⟩ := by
    refine ⟨fun j hj => ?_, ?_, ?_, sr2scMemInv_zero μ sys nReads BUCKETS TEND⟩
    · simp [Function.update_apply, show j ≠ 8 + m by omega, show j ≠ 7 + m by omega, frame]
    · simp only [Function.update_apply, Expr.val, hv5, Int.toNat_natCast, hcnt]
      simp
    · simp [Expr.val]
  refine (Ends.while (sr2scLoopInv m vals sys.length μ sys nReads BUCKETS TEND) sys.length
    (fun t => (14 + m) + 2 + Tt t + 4) hI0 ?_ ?_).mono ?_ (fun _ h => h)
  · rintro t ⟨loc, μt⟩ ht ⟨hloc, hc, htt, hmem⟩
    dsimp only at hloc hc htt hmem
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, hc, htt]; omega, ?_⟩
    have hhd' := hhd t ht
    have hTw : ((t + 1 : ℕ) : ℤ) ≤ lim.word := le_trans (by push_cast; omega) hword
    refine Ends.callThen (hcall t ht μt hmem) (fun r μ' hpost => ?_) ⟨?_, ?_⟩ hd ?_
    · refine Ends.setLast ?_ (by
        simp [Expr.Safe, Function.update_apply, htt]
        rw [abs_le]; push_cast at hTw; constructor <;> omega)
        (by rw [sr2scArgs_cost]; simp [Expr.cost])
      refine ⟨fun j hj => ?_, ?_, ?_, sr2scMemInv_succ ht hmem hpost⟩
      · simp [Function.update_apply, show j ≠ 8 + m by omega, show j ≠ 9 + m by omega, hloc j hj]
      · simp [Function.update_apply, show 7 + m ≠ 8 + m by omega, show 7 + m ≠ 9 + m by omega, hc]
      · simp [Function.update_apply, Expr.val, show 8 + m ≠ 9 + m by omega, htt]
    · intro e he
      simp only [sr2scArgs, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
        List.not_mem_nil, or_false] at he
      have h5' : loc 5 = (TUP : ℤ) := by rw [hloc 5 (by omega), h5]
      rcases he with he | ⟨j, -, rfl⟩
      · have hb : (TUP : ℤ) + 1 + 16 * t + 16 ≤ lim.word := le_trans (by exact_mod_cast hhd') hword
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Expr.Safe, Expr.val, Op.eval, h5', htt, abs_le] <;> omega
      · simp [Expr.Safe]
    · exact sr2scArgs_val μt hlen hloc t htt
    · rw [sr2scArgs_cost]; omega
  · rintro ⟨loc, μt⟩ ⟨hloc, hc, htt, hmem⟩
    dsimp only at hloc hc htt hmem
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, hc, htt], hmem⟩
  · simp only [Cond.cost, Expr.cost]
    have : ∀ t ∈ Finset.range sys.length, 1 + 1 + 1 + 1 + (14 + m + 2 + Tt t + 4) ≤ 24 + m + Tt t :=
      fun t _ => by omega
    have := Finset.sum_le_sum this
    omega

end Loop

/-! ## 4. Need, sums and the time bound -/

/-- Need of the linked program: the per-tuple need, one more call level, word `≥ 32`. -/
def sr2scNeed (needT : List ℕ → Need) (ps : List ℕ) : Need :=
  { word := max 32 (needT ps).word, cells := (needT ps).cells, depth := (needT ps).depth + 1 }

theorem sr2scNeed_poly {needT : List ℕ → Need} (h : PolyNeedN needT) : PolyNeedN (sr2scNeed needT) := by
  obtain ⟨s, kk, hb⟩ := h
  refine ⟨s + 5, kk, fun ps => ?_⟩
  have h32 : polyBound (s + 5) kk ps = 32 * polyBound s kk ps := by
    simp only [polyBound, pow_add]; ring
  have h1 := Light.one_le_polyBound s kk ps
  obtain ⟨hw, hc, hd⟩ := hb ps
  rw [h32]
  simp only [sr2scNeed]
  exact ⟨max_le (by omega) (by omega), by omega, by omega⟩

/-- A range sum over the indices of a list is the list sum. -/
theorem sr2sc_range_dite_sum {α : Type*} (f : α → ℝ) :
    ∀ l : List α, (∑ t ∈ Finset.range l.length, (if h : t < l.length then f (l[t]'h) else 0)) =
      (l.map f).sum
  | [] => by simp
  | c :: l => by
    have ih := sr2sc_range_dite_sum f l
    simp only [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    rw [← ih, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro t _
      by_cases h : t < l.length
      · simp [h]
      · simp [h]

/-- `F − d ≥ 0` at a served point, from the setup estimate. -/
theorem sr2sc_Fd_nonneg {S : Sr2NodeSpec} {L : Sr2LaySpec} (hset : Sr2StepSetup S L) {xs : List ℚ}
    (hdom : S.dom xs) : 0 ≤ sr2fsF (S.st xs) - S.d xs := by
  obtain ⟨parent, t, ht, hinv⟩ := hset xs hdom
  have h1 := hinv.RG; have h2 := hinv.G_lt; have h3 := hinv.w_lt; have h4 := hinv.dk
  have h5 := hinv.k_pos; have h6 := hinv.A_gt; have h7 := hinv.B_gt
  have hs : (0 : ℚ) ≤ sr2LSlack := by sr2_slack
  unfold sr2fsF; linarith

/-- Per-tuple time used by the glue. -/
noncomputable def sr2scTt (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ)
    (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) (N : ℕ) (es : List ℕ) (ε : ℝ) (η : ℚ) (CT : ℝ) (KT : ℕ)
    {numR numJ w nP : ℕ} (sys : List (Sr2Tup numR numJ w nP)) (t : ℕ) : ℕ :=
  if h : t < sys.length then
    ⌈CT * (Real.log (N : ℝ) + 1) ^ KT * (N : ℝ) ^ (ε + 2 * (η : ℝ)) *
      sr2scCharge S L b wc N es (sys[t]'h)⌉₊ else 0

/-- **Time of the whole loop** against the correction budget. -/
theorem sr2sc_time_le {S : Sr2NodeSpec} {L : Sr2LaySpec} {b : ℕ → ℕ → List ℚ → ℚ} {n : ℕ}
    {kids : Fin n → Sr2NodeSpec} {route : Sr2Route n} (hroute : Sr2RouteOK S L b kids route)
    (hset : Sr2StepSetup S L)
    (hret : ∀ xs, S.dom xs → ∀ p < L.np, ∀ α < L.na p,
      S.d xs + 3 * sr2LSlack / 4 ≤ b p α xs + L.gain p α xs)
    {N : ℕ} {es : List ℕ} {η : ℚ} {C0 : ℝ} {K0 : ℕ} {numR numJ w nP : ℕ}
    {sys : List (Sr2Tup numR numJ w nP)}
    (hT : Sr2TupOK S L b (sr2stWc kids route) N es η C0 K0 sys) (hN : 1 ≤ N) (hη : 0 ≤ η)
    (hdom : S.dom (es.map (srExchRate N))) {ε : ℝ} (hε : 0 ≤ ε) {CT : ℝ} (hCT : 0 ≤ CT)
    (KT m : ℕ) :
    ((∑ t ∈ Finset.range sys.length,
        (24 + m + sr2scTt S L b (sr2stWc kids route) N es ε η CT KT sys t) + 10 : ℕ) : ℝ) ≤
      sr2stBudget S (10 + (25 + (m : ℝ) + CT) * sr2scKc L C0) (KT + 2 * K0) (ε + 4 * (η : ℝ)) N
        (es.map (srExchRate N)) := by
  set xs := es.map (srExchRate N) with hxs
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hΛ1 : (1 : ℝ) ≤ Real.log (N : ℝ) + 1 := by linarith [Real.log_nonneg hN1]
  set ΛT := (Real.log (N : ℝ) + 1) ^ KT with hΛT
  set Λ0 := (Real.log (N : ℝ) + 1) ^ (2 * K0) with hΛ0
  have hΛT1 : 1 ≤ ΛT := one_le_pow₀ hΛ1
  have hΛ01 : 1 ≤ Λ0 := one_le_pow₀ hΛ1
  set Nε := (N : ℝ) ^ (ε + 2 * (η : ℝ)) with hNε
  have hNε1 : 1 ≤ Nε := Real.one_le_rpow hN1 (by positivity)
  set M : ℝ := (25 + (m : ℝ) + CT) * ΛT * Nε with hM
  have hM0 : 0 ≤ M := by positivity
  set Kc := sr2scKc L C0
  have hKc : 0 ≤ Kc := sr2scKc_nonneg L C0
  -- per tuple
  have hper : ∀ t ∈ Finset.range sys.length,
      ((24 + m + sr2scTt S L b (sr2stWc kids route) N es ε η CT KT sys t : ℕ) : ℝ) ≤
        (if h : t < sys.length then M * sr2scCharge S L b (sr2stWc kids route) N es (sys[t]'h)
          else 0) := by
    intro t ht
    have ht' := Finset.mem_range.1 ht
    rw [dif_pos ht']
    have hmem := List.getElem_mem ht'
    have hX1 : 1 ≤ sr2scCharge S L b (sr2stWc kids route) N es (sys[t]'ht') := by
      have h1 := sr2sc_charge_ge_one hroute hN hdom (sys[t]'ht') (hT.pop_lt _ hmem)
        (hT.sig_len _ hmem) (hT.child_R _ hmem) (hT.child_G _ hmem)
      have h1' := sr2sc_le_slack_mul hN (zero_le_one.trans h1)
      unfold sr2scCharge
      linarith [sr2scPh_nonneg L b (sr2stWc kids route) N es (sys[t]'ht')]
    set X := sr2scCharge S L b (sr2stWc kids route) N es (sys[t]'ht')
    have hTt : (sr2scTt S L b (sr2stWc kids route) N es ε η CT KT sys t : ℝ) ≤
        CT * ΛT * Nε * X + 1 := by
      unfold sr2scTt; rw [dif_pos ht']
      exact (Nat.ceil_lt_add_one (by positivity)).le
    push_cast
    have hA : 1 ≤ ΛT * Nε * X := by
      have := mul_le_mul hΛT1 hNε1 zero_le_one (by linarith)
      nlinarith
    have : (24 + m : ℝ) + 1 ≤ (25 + m) * (ΛT * Nε * X) := by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      nlinarith
    calc (24 : ℝ) + m + (sr2scTt S L b (sr2stWc kids route) N es ε η CT KT sys t : ℝ)
        ≤ 24 + m + (CT * ΛT * Nε * X + 1) := by linarith
      _ ≤ M * X := by rw [hM]; nlinarith
  -- sum
  have hsum := Finset.sum_le_sum hper
  rw [sr2sc_range_dite_sum (fun c => M * sr2scCharge S L b (sr2stWc kids route) N es c)] at hsum
  have hsys := sr2sc_sys_cost_le hT hN hη hdom hset (hret xs hdom) M hM0
    (fun c => M * sr2scCharge S L b (sr2stWc kids route) N es c) (fun c _ => le_rfl)
  -- powers
  have hFd := sr2sc_Fd_nonneg hset hdom
  have hE2 : (N : ℝ) ^ (((sr2fsF (S.st xs) - S.d xs + 2 * η : ℚ) : ℝ)) * Nε =
      (N : ℝ) ^ (((sr2fsF (S.st xs) - S.d xs : ℚ) : ℝ) + (ε + 4 * (η : ℝ))) := by
    rw [hNε, ← Real.rpow_add hN0]; push_cast; ring_nf
  have hEb1 : 1 ≤ (N : ℝ) ^ (((sr2fsF (S.st xs) - S.d xs : ℚ) : ℝ) + (ε + 4 * (η : ℝ))) :=
    Real.one_le_rpow hN1 (by
      have : (0 : ℝ) ≤ ((sr2fsF (S.st xs) - S.d xs : ℚ) : ℝ) := by exact_mod_cast hFd
      have : (0 : ℝ) ≤ (η : ℝ) := by exact_mod_cast hη
      linarith)
  have hpow : (Real.log (N : ℝ) + 1) ^ (KT + 2 * K0) = ΛT * Λ0 := by rw [pow_add]
  unfold sr2stBudget
  rw [hpow]
  rw [← hE2]
  generalize (N : ℝ) ^ (((sr2fsF (S.st xs) - S.d xs + 2 * η : ℚ) : ℝ)) = E2 at *
  have hE20 : 0 ≤ E2 := by
    by_contra hneg; rw [not_le] at hneg
    have : E2 * Nε < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
    linarith
  push_cast
  have h10 : (10 : ℝ) ≤ 10 * (ΛT * Λ0) * (E2 * Nε) := by
    have : 1 ≤ ΛT * Λ0 := by nlinarith
    nlinarith
  have hfin : M * Kc * Λ0 * E2 = (25 + (m : ℝ) + CT) * Kc * (ΛT * Λ0) * (E2 * Nε) := by rw [hM]; ring
  calc (∑ t ∈ Finset.range sys.length,
          ((24 : ℝ) + m + (sr2scTt S L b (sr2stWc kids route) N es ε η CT KT sys t : ℝ))) + 10
      ≤ M * Kc * Λ0 * E2 + 10 := by
        have := hsum.trans hsys
        push_cast at this
        linarith
    _ ≤ (10 + (25 + (m : ℝ) + CT) * Kc) * (ΛT * Λ0) * (E2 * Nε) := by rw [hfin]; nlinarith

/-! ## 5. S2a -/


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
# Nested kind RAM: the cost of the parts (`ModSr2LayNestedKindRamAsmCost`)

Prefix `sr2lnkra`. **`sr2lnkra_parts_cost`**: the `cost` field of `Sr2lnkRam` for the kind
procedures `(sr2lnkraParts har I η hη hηm).kindRam m har`. The pe term
`nd · rad · (Tpar + Tpe + c + 1)` is at most `nd · rad · (Tpe + 1) · (Tpar + c + 40)`. The first
factor is the pe package's `cost`, and the second is polylogarithmic (`sr2lnkrz_T_le`). The
consumer terms are their packages' `cost` plus polylog terms, using `F − d ≥ 0`
(`sr2sc_Fd_nonneg`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. `sr2lcPow` algebra (local copies) -/

theorem sr2lnkra_pmul {N : ℕ} (hN : 1 ≤ N) (C1 C2 : ℝ) (K1 K2 : ℕ) (r1 r2 : ℚ) :
    sr2lcPow C1 K1 N r1 * sr2lcPow C2 K2 N r2 = sr2lcPow (C1 * C2) (K1 + K2) N (r1 + r2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold sr2lcPow
  rw [Rat.cast_add, Real.rpow_add hN0, pow_add]
  ring

theorem sr2lnkra_ple {N : ℕ} (hN : 1 ≤ N) {C C' : ℝ} (hC : 0 ≤ C) (hCC : C ≤ C') {K K' : ℕ}
    (hK : K ≤ K') {r r' : ℚ} (hr : r ≤ r') : sr2lcPow C K N r ≤ sr2lcPow C' K' N r' := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 1 ≤ Real.log (N : ℝ) + 1 := by have := Real.log_nonneg hN1; linarith
  have h1 := sr2lcPow_mono hC K hN hr
  refine h1.trans ?_
  unfold sr2lcPow
  have hp : (Real.log (N : ℝ) + 1) ^ K ≤ (Real.log (N : ℝ) + 1) ^ K' := pow_le_pow_right₀ hx hK
  have hq : 0 ≤ (N : ℝ) ^ ((r' : ℚ) : ℝ) := by positivity
  have hp0 : 0 ≤ (Real.log (N : ℝ) + 1) ^ K := by positivity
  have := mul_le_mul hCC hp hp0 (hC.trans hCC)
  exact mul_le_mul_of_nonneg_right this hq

theorem sr2lnkra_pnonneg {N : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 ≤ C) (K : ℕ) (r : ℚ) :
    0 ≤ sr2lcPow C K N r := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 ≤ Real.log (N : ℝ) + 1 := by have := Real.log_nonneg hN1; linarith
  unfold sr2lcPow; positivity

/-- `log₂ N + 1 ≤ 4 (log N + 1)`. -/
theorem sr2lnkra_log2 {N : ℕ} (hN : 1 ≤ N) :
    ((Nat.log2 N : ℕ) : ℝ) + 1 ≤ 4 * (Real.log (N : ℝ) + 1) := by
  have h := sr2so_log2_le hN
  have h1 : ((Nat.log2 N : ℕ) : ℝ) ≤ ((max 1 (Nat.log2 N) : ℕ) : ℝ) := by
    exact_mod_cast le_max_right _ _
  have h2 : (1 : ℝ) ≤ ((max 1 (Nat.log2 N) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  linarith

/-- A polylog bound `u ≤ a (log₂ N + 1)` raised to `K`. -/
theorem sr2lnkra_polylog {N : ℕ} (hN : 1 ≤ N) {u a : ℕ} (hu : u ≤ a * (Nat.log2 N + 1))
    (c K : ℕ) : ((c * u ^ K : ℕ) : ℝ) ≤ sr2lcPow ((c : ℝ) * (4 * a) ^ K) K N 0 := by
  have hl := sr2lnkra_log2 hN
  have hu' : (u : ℝ) ≤ (4 * a) * (Real.log (N : ℝ) + 1) := by
    have : (u : ℝ) ≤ (a : ℝ) * ((Nat.log2 N : ℕ) + 1) := by exact_mod_cast hu
    nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  unfold sr2lcPow
  simp only [Rat.cast_zero, Real.rpow_zero, mul_one]
  push_cast
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu' K) (by positivity)

/-! ## 2. The param procedure is polylogarithmic -/

/-- **`Tpar + c` is polylogarithmic.** -/
theorem sr2lnkra_tpar {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) {m : ℕ} (har : Sr2Arity S m) (hbd : Sr2DomBd S) (nc : ℕ) {η : ℚ}
    (hη : 0 ≤ η) {nX : ℕ} {ssX : List Sr2lvkdrLS} (hX : Sr2lnkrbXOk L.nb nX ssX)
    (CL KL c : ℕ) :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ (N : ℕ) (es : List ℕ), 1 ≤ N →
      S.dom (es.map (srExchRate N)) →
      ((sr2lnkrqT L (sr2lnkrmNp L.nb nX) (sr2lnkrbSs L nc η ssX) (sr2lnkrbL L nc η) m CL KL N
        es + c : ℕ) : ℝ) ≤ sr2lcPow C K N 0 := by
  obtain ⟨B, hB⟩ := sr2so_es_le hbd
  set C0 := sr2lnkrzC L nc η nX ssX m CL
  refine ⟨((C0 + c : ℕ) : ℝ) * (4 * (m * B + 2 : ℕ)) ^ (KL + 1), KL + 1, by positivity,
    fun N es hN hdom => ?_⟩
  have h1 := sr2lnkrz_T_le hk hL nc hη hX m CL KL hdom
  have hlen : es.length = m := by have := har _ hdom; simpa using this
  have hs : es.sum ≤ es.length * (B * max 1 (Nat.log2 N)) := sr2so_sum_le (hB N es hdom)
  rw [hlen] at hs
  have hmx : max 1 (Nat.log2 N) ≤ Nat.log2 N + 1 := by omega
  have hu : Nat.log2 N + es.sum + 2 ≤ (m * B + 2) * (Nat.log2 N + 1) := by
    have : m * (B * max 1 (Nat.log2 N)) ≤ m * B * (Nat.log2 N + 1) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hmx
    nlinarith
  have hp := sr2lnkra_polylog hN hu (C0 + c) (KL + 1)
  have h1u : 1 ≤ (Nat.log2 N + es.sum + 2) ^ (KL + 1) := Nat.one_le_pow _ _ (by omega)
  have : sr2lnkrqT L (sr2lnkrmNp L.nb nX) (sr2lnkrbSs L nc η ssX) (sr2lnkrbL L nc η) m CL KL N
      es + c ≤ (C0 + c) * (Nat.log2 N + es.sum + 2) ^ (KL + 1) := by
    have : c ≤ c * (Nat.log2 N + es.sum + 2) ^ (KL + 1) := Nat.le_mul_of_pos_right _ h1u
    rw [add_mul]; exact Nat.add_le_add h1 this
  calc ((sr2lnkrqT L (sr2lnkrmNp L.nb nX) (sr2lnkrbSs L nc η ssX) (sr2lnkrbL L nc η) m CL KL N
        es + c : ℕ) : ℝ)
      ≤ (((C0 + c) * (Nat.log2 N + es.sum + 2) ^ (KL + 1) : ℕ) : ℝ) := by exact_mod_cast this
    _ ≤ _ := hp

/-! ## 3. The cost of the parts -/

set_option maxHeartbeats 4000000 in
/-- **The cost field** for the kind procedures of `sr2lnkraParts`. -/
theorem sr2lnkra_parts_cost {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
    {hL : Sr2LaySpecOK S L} (hset : Sr2StepSetup S L) {nc : ℕ} {om : Sr2lnkxOm L nc} {m : ℕ}
    (har : Sr2Arity S m) (hbd : Sr2DomBd S) (I : Sr2lnkraIn S L hk hL nc om m) (η : ℚ)
    (hη : 0 < η) (hηm : η ≤ sr2lnkEmax L) :
    ∃ (N0 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ}
      (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w),
      N0 ≤ N → S.dom (es.map (srExchRate N)) →
      (((sr2lnkraFam S L hk hL nc om η N es inst π rd).nd *
          (sr2lnkraFam S L hk hL nc om η N es inst π rd).rad *
          (((sr2lnkraParts har I η hη hηm).kindRam m har).Tpe N es + 1) +
          ((sr2lnkraParts har I η hη hηm).kindRam m har).Tdm N es +
          ((sr2lnkraParts har I η hη hηm).kindRam m har).Tfr N es +
          ((sr2lnkraParts har I η hη hηm).kindRam m har).Ted N es +
          ((sr2lnkraParts har I η hη hηm).kindRam m har).Ttu N es : ℕ) : ℝ) ≤
        sr2lcPow C K N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
          sr2lnkwKeta L * η) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 12 * I.d η + 2 * m + 33 := ⟨_, rfl⟩
  obtain ⟨NP, C1, K1, hC1, h1⟩ := I.QP.cost η hη hηm
  obtain ⟨C2, K2, hC2, h2⟩ := sr2lnkra_tpar hk hL har hbd nc hη.le (I.QP.hX η) I.CL I.KL (c + 40)
  obtain ⟨NF, CF, KF, hCF, hF⟩ := I.QF.cost η hη hηm
  obtain ⟨NE, CE, KE, hCE, hE⟩ := I.QE.cost η hη hηm
  obtain ⟨NT, CT, KT, hCT, hT⟩ := I.QT.cost η hη hηm
  set Kb := K1 + K2 + KF + KE + KT
  refine ⟨max (max 1 NP) (max NF (max NE NT)), C1 * C2 + 4 * C2 + CF + CE + CT, Kb,
    by positivity, fun N es numR numI numJ w nP inst π rd hN hdom => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNP : NP ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNF : NF ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNE : NE ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hN
  have hNT : NT ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hN
  have hFd := sr2sc_Fd_nonneg hset hdom
  set E := sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
    sr2lnkwKeta L * η
  have hE0 : 0 ≤ E := by
    have : (0 : ℚ) ≤ sr2lnkwKeta L * η := mul_nonneg (Nat.cast_nonneg _) hη.le
    simp only [E]; linarith
  have b1 := h1 N es inst π rd hNP hdom
  have b2 := h2 N es hN1 hdom
  have bF := hF N es hNF hdom
  have bE := hE N es hNE hdom
  have bT := hT N es hNT hdom
  have hEE : sr2lnkraE S L η N es = E := rfl
  rw [hEE] at b1 bF bE bT
  have r12 := sr2lnkra_pmul hN1 C1 C2 K1 K2 E 0
  rw [add_zero] at r12
  have r12' := sr2lnkra_ple hN1 (mul_nonneg hC1 hC2) le_rfl (show K1 + K2 ≤ Kb by omega)
    (le_refl E)
  have r2 := sr2lnkra_ple hN1 hC2 le_rfl (show K2 ≤ Kb by omega) hE0
  have rF := sr2lnkra_ple hN1 hCF le_rfl (show KF ≤ Kb by omega) (le_refl E)
  have rE := sr2lnkra_ple hN1 hCE le_rfl (show KE ≤ Kb by omega) (le_refl E)
  have rT := sr2lnkra_ple hN1 hCT le_rfl (show KT ≤ Kb by omega) (le_refl E)
  have p1 := sr2lnkra_pnonneg hN1 hC1 K1 E
  have esum : sr2lcPow (C1 * C2 + 4 * C2 + CF + CE + CT) Kb N E = sr2lcPow (C1 * C2) Kb N E +
      4 * sr2lcPow C2 Kb N E + sr2lcPow CF Kb N E + sr2lcPow CE Kb N E + sr2lcPow CT Kb N E := by
    unfold sr2lcPow; ring
  rw [esum]
  set TP := sr2lnkrqT L (sr2lnkrmNp L.nb (I.QP.nX η)) (sr2lnkrbSs L nc η (I.QP.ssX η))
    (sr2lnkrbL L nc η) m I.CL I.KL N es
  set ND := (sr2lnkraFam S L hk hL nc om η N es inst π rd).nd *
    (sr2lnkraFam S L hk hL nc om η N es inst π rd).rad
  set TQ := I.QP.T η N es
  set X := TP + (c + 40)
  have hTX : TP + TQ + 12 * I.d η + 2 * m + 3 + 30 + 1 ≤ (TQ + 1) * X := by
    have : (TQ + 1) * X = TQ * X + X := by ring
    have : TQ ≤ TQ * X := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hnat : ND * (TP + TQ + 12 * I.d η + 2 * m + 3 + 30 + 1) +
      (TP + 40 + 12 * I.d η + 2 * m + 1 + 30) +
      (TP + I.QF.T η N es + 12 * I.d η + 2 * m + 2 + 30) +
      (TP + I.QE.T η N es + 12 * I.d η + 2 * m + 3 + 30) +
      (TP + I.QT.T η N es + 12 * I.d η + 2 * m + 3 + 30) ≤
      ND * (TQ + 1) * X + 4 * X + I.QF.T η N es + I.QE.T η N es + I.QT.T η N es := by
    have := Nat.mul_le_mul_left ND hTX
    rw [← mul_assoc] at this
    omega
  have f1 : ((sr2lnkraParts har I η hη hηm).kindRam m har).Tpe N es =
      TP + TQ + 12 * I.d η + 2 * m + 3 + 30 := rfl
  have f2 : ((sr2lnkraParts har I η hη hηm).kindRam m har).Tdm N es =
      TP + 40 + 12 * I.d η + 2 * m + 1 + 30 := rfl
  have f3 : ((sr2lnkraParts har I η hη hηm).kindRam m har).Tfr N es =
      TP + I.QF.T η N es + 12 * I.d η + 2 * m + 2 + 30 := rfl
  have f4 : ((sr2lnkraParts har I η hη hηm).kindRam m har).Ted N es =
      TP + I.QE.T η N es + 12 * I.d η + 2 * m + 3 + 30 := rfl
  have f5 : ((sr2lnkraParts har I η hη hηm).kindRam m har).Ttu N es =
      TP + I.QT.T η N es + 12 * I.d η + 2 * m + 3 + 30 := rfl
  rw [f1, f2, f3, f4, f5]
  have hR := (Nat.cast_le (α := ℝ)).mpr hnat
  refine le_trans hR ?_
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg _
  have b2' : (X : ℝ) ≤ sr2lcPow C2 K2 N 0 := b2
  have hprod : ((ND * (TQ + 1) : ℕ) : ℝ) * (X : ℝ) ≤ sr2lcPow C1 K1 N E * sr2lcPow C2 K2 N 0 :=
    mul_le_mul b1 b2' hX0 p1
  rw [r12] at hprod
  have hcast : ((ND * (TQ + 1) * X + 4 * X + I.QF.T η N es + I.QE.T η N es + I.QT.T η N es : ℕ) :
      ℝ) = ((ND * (TQ + 1) : ℕ) : ℝ) * (X : ℝ) + 4 * (X : ℝ) + (I.QF.T η N es : ℝ) +
        (I.QE.T η N es : ℝ) + (I.QT.T η N es : ℝ) := by push_cast; ring
  rw [hcast]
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
# Copy of `sr2lnkrtEdX_dF` with `FR + DW` replaced by `max FR DW` (`ModSr2LayNestedKindRamEdDn17XD`)

Prefix `sr2lnkre`. Agent EA. Same proof as `ModSr2LayNestedKindRamEdXD`; name `sr2lnkrtEdX_dFm`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

set_option maxHeartbeats 4000000 in
/-- **`DecF` of a block.** -/
theorem sr2lnkrtEdX_dFm {Tab Meta : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W) (hSM : S ≤ M)
    {ℓ lFR lDW lnT lnF lnB lx lκ lβ lg : ℕ} (hℓ : env.length = ℓ)
    {FR DW nT nF nB x κ β g w0 dI dP : ℕ}
    (vFR : lFR < ℓ ∧ env.getD lFR 0 = FR) (vDW : lDW < ℓ ∧ env.getD lDW 0 = DW)
    (vnT : lnT < ℓ ∧ env.getD lnT 0 = nT) (vnF : lnF < ℓ ∧ env.getD lnF 0 = nF)
    (vnB : lnB < ℓ ∧ env.getD lnB 0 = nB) (vx : lx < ℓ ∧ env.getD lx 0 = x)
    (vκ : lκ < ℓ ∧ env.getD lκ 0 = κ) (vβ : lβ < ℓ ∧ env.getD lβ 0 = β)
    (vg : lg < ℓ ∧ env.getD lg 0 = g) (hJ : 6 * g + 3 < J)
    (hFR : (FR + (nB * nT + (β * nF + κ)) < PB ∧ FR + (β * nT + x) < PB) ∨ PB + D ≤ FR)
    (hDW : DW + 3 * β + 3 ≤ PB ∨ PB + D ≤ DW)
    (hSP : FR + (nB * nT + (β * nF + κ)) < S) (hSW : DW + 3 * β < S)
    (hSI : FR + (β * nT + x) < S)
    (hw0 : ν (DW + 3 * β) = w0) (hdP : ν (FR + (nB * nT + (β * nF + κ))) = dP)
    (hdI : ν (FR + (β * nT + x)) = dI) (hw0W : w0 ≤ Wm) (hdPD : dP ≤ Dm) (hdID : dI ≤ Dm)
    (hV : max FR DW + nT + nF + nB + x + κ + β ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdXDF Tab Meta ℓ lFR lDW lnT lnF lnB lx lκ lβ lg) env
      (sr2lnkrtEdXTEv Tab Meta (6 * g + 2) dI (sr2lnkrtEdXTEv Tab Meta (6 * g + 3) dP w0))
      (sr2lnkrtEdXDFT (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)) := by
  subst hℓ
  have hWm := HT.WmM (j := 6 * g + 3) hJ
  have hDm : Dm ≤ M := by have := HT.bd _ hJ; omega
  have hgM : 6 * g + 3 ≤ M := by have := HT.bd _ hJ; omega
  have h48 : 32 ≤ M := by have := HT.bd _ hJ; omega
  -- level 0: the section `6g + 3`
  have g3 : Sr2lnkrexG W S PB D ν (.add (.mul (.c 6) (.v lg)) (.c 3)) env (6 * g + 3) 75 :=
    (add (mul (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 6) hMW (by omega)) (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vg (by omega))
      (le_trans (by exact_mod_cast (show 6 * g ≤ M by omega)) hMW))
      (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 3) hMW (by omega))
      (le_trans (by exact_mod_cast hgM) hMW)).mono (by omega)
  -- level 1: `dφ`
  have hP : ∀ e : List ℕ, (∀ k y, k < env.length → env.getD k 0 = y → k < e.length ∧ e.getD k 0 = y) →
      Sr2lnkrexG W S PB D ν
      (.ld (.add (.v lFR) (.add (.mul (.v lnB) (.v lnT)) (.add (.mul (.v lβ) (.v lnF)) (.v lκ))))) e dP 205 := by
    intro e he
    have a1 := mul (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vβ.1 vβ.2) (by omega))
      (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vnF.1 vnF.2) (by omega))
      (le_trans (by exact_mod_cast (show β * nF ≤ M by omega)) hMW)
    have a2 := add a1 (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vκ.1 vκ.2) (by omega))
      (le_trans (by exact_mod_cast (show β * nF + κ ≤ M by omega)) hMW)
    have a3 := mul (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vnB.1 vnB.2) (by omega))
      (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vnT.1 vnT.2) (by omega))
      (le_trans (by exact_mod_cast (show nB * nT ≤ M by omega)) hMW)
    have a4 := add a3 a2 (le_trans (by exact_mod_cast
      (show nB * nT + (β * nF + κ) ≤ M by omega)) hMW)
    have a5 := add (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vFR.1 vFR.2) (by omega)) a4
      (le_trans (by exact_mod_cast (show FR + (nB * nT + (β * nF + κ)) ≤ M by omega)) hMW)
    exact (ldv a5 hSP (hFR.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hdP (le_trans (by exact_mod_cast hdPD.trans hDm) hMW)).mono
      (by omega)
  have hW0 : ∀ e : List ℕ, (∀ k y, k < env.length → env.getD k 0 = y → k < e.length ∧ e.getD k 0 = y) →
      Sr2lnkrexG W S PB D ν (.ld (.add (.v lDW) (.mul (.c 3) (.v lβ)))) e w0 95 := by
    intro e he
    have a1 := mul (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 3) hMW (by omega)) (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vβ.1 vβ.2) (by omega))
      (le_trans (by exact_mod_cast (show 3 * β ≤ M by omega)) hMW)
    have a2 := add (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vDW.1 vDW.2) (by omega)) a1
      (le_trans (by exact_mod_cast (show DW + 3 * β ≤ M by omega)) hMW)
    exact (ldv a2 hSW (hDW.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hw0 (le_trans (by exact_mod_cast hw0W.trans hWm) hMW)).mono
      (by omega)
  have hI : ∀ e : List ℕ, (∀ k y, k < env.length → env.getD k 0 = y → k < e.length ∧ e.getD k 0 = y) →
      Sr2lnkrexG W S PB D ν (.ld (.add (.v lFR) (.add (.mul (.v lβ) (.v lnT)) (.v lx)))) e dI 135 := by
    intro e he
    have a1 := mul (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vβ.1 vβ.2) (by omega))
      (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vnT.1 vnT.2) (by omega))
      (le_trans (by exact_mod_cast (show β * nT ≤ M by omega)) hMW)
    have a2 := add a1 (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vx.1 vx.2) (by omega))
      (le_trans (by exact_mod_cast (show β * nT + x ≤ M by omega)) hMW)
    have a3 := add (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vFR.1 vFR.2) (by omega)) a2
      (le_trans (by exact_mod_cast (show FR + (β * nT + x) ≤ M by omega)) hMW)
    exact (ldv a3 hSI (hFR.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hdI (le_trans (by exact_mod_cast hdID.trans hDm) hMW)).mono
      (by omega)
  have hsec : ∀ e : List ℕ, (∀ k y, k < env.length → env.getD k 0 = y → k < e.length ∧ e.getD k 0 = y) →
      ∀ k ≤ 3, Sr2lnkrexG W S PB D ν (.add (.mul (.c 6) (.v lg)) (.c k)) e (6 * g + k) 75 := by
    intro e he k hk
    exact (add (mul (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 6) hMW (by omega)) (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (he _ _ vg.1 vg.2) (by omega))
      (le_trans (by exact_mod_cast (show 6 * g ≤ M by omega)) hMW))
      (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := k) hMW (by omega))
      (le_trans (by exact_mod_cast (show 6 * g + k ≤ M by omega)) hMW)).mono (by omega)
  -- the environments
  set u := sr2lnkrtEdXTEv Tab Meta (6 * g + 3) dP w0 with hu
  set e1 := env ++ [6 * g + 3]
  set e2 := e1 ++ [dP]
  set e3 := e2 ++ [w0]
  set e4 := e3 ++ [u]
  set e5 := e4 ++ [6 * g + 2]
  have l1 : e1.length = env.length + 1 := by simp [e1]
  have l2 : e2.length = env.length + 2 := by simp [e2, l1]
  have l3 : e3.length = env.length + 3 := by simp [e3, l2]
  have l4 : e4.length = env.length + 4 := by simp [e4, l3]
  have l5 : e5.length = env.length + 5 := by simp [e5, l4]
  have ext : ∀ (e : List ℕ) (xs : List ℕ), (∀ k y, k < env.length → env.getD k 0 = y →
      k < e.length ∧ e.getD k 0 = y) → ∀ k y, k < env.length → env.getD k 0 = y →
      k < (e ++ xs).length ∧ (e ++ xs).getD k 0 = y := fun e xs he k y hk hy =>
    sr2lnkrtEdX_gl xs (he k y hk hy).1 (he k y hk hy).2
  have h0 : ∀ k y, k < env.length → env.getD k 0 = y → k < env.length ∧ env.getD k 0 = y :=
    fun _ _ hk hy => ⟨hk, hy⟩
  have h1 := ext env [6 * g + 3] h0
  have h2 := ext e1 [dP] h1
  have h3 := ext e2 [w0] h2
  have h4 := ext e3 [u] h3
  have h5 := ext e4 [6 * g + 2] h4
  -- the inner lookup at `e3`
  have p0 : env.length < e3.length ∧ e3.getD env.length 0 = 6 * g + 3 :=
    sr2lnkrtEdX_gl [w0] (sr2lnkrtEdX_gl [dP] (sr2lnkrtEdX_glast env _).1 (sr2lnkrtEdX_glast env _).2).1
      (sr2lnkrtEdX_gl [dP] (sr2lnkrtEdX_glast env _).1 (sr2lnkrtEdX_glast env _).2).2
  have p1 : env.length + 1 < e3.length ∧ e3.getD (env.length + 1) 0 = dP := by
    have := sr2lnkrtEdX_gl [w0] (sr2lnkrtEdX_glast e1 dP).1 (sr2lnkrtEdX_glast e1 dP).2
    rwa [l1] at this
  have p2 : env.length + 2 < e3.length ∧ e3.getD (env.length + 2) 0 = w0 := by
    have := sr2lnkrtEdX_glast e2 w0; rwa [l2] at this
  have t1 := sr2lnkrtEdX_teB (S := S) (PB := PB) (D := D) (ν := ν) HT hMW l3 (by omega) (by omega) (by omega) p0.2 p1.2 p2.2 hJ hdPD hw0W
  -- the outer lookup at `e5 ++ [dI]`
  set e6 := e5 ++ [dI]
  have l6 : e6.length = env.length + 6 := by simp [e6, l5]
  have q4 : env.length + 4 < e6.length ∧ e6.getD (env.length + 4) 0 = 6 * g + 2 := by
    have := sr2lnkrtEdX_gl [dI] (sr2lnkrtEdX_glast e4 (6 * g + 2)).1 (sr2lnkrtEdX_glast e4 _).2
    rwa [l4] at this
  have q5 : env.length + 5 < e6.length ∧ e6.getD (env.length + 5) 0 = dI := by
    have := sr2lnkrtEdX_glast e5 dI; rwa [l5] at this
  have q3 : env.length + 3 < e6.length ∧ e6.getD (env.length + 3) 0 = u := by
    have h1 := sr2lnkrtEdX_glast e3 u
    have h2 := sr2lnkrtEdX_gl [6 * g + 2] h1.1 h1.2
    have h3 := sr2lnkrtEdX_gl [dI] h2.1 h2.2
    rw [l3] at h3; exact h3
  have t2 := sr2lnkrtEdX_teB (S := S) (PB := PB) (D := D) (ν := ν) HT hMW l6 (by omega) (by omega) (by omega) q4.2 q5.2 q3.2
    (by omega : 6 * g + 2 < J) hdID (sr2lnkrtEdX_tev_le HT _ _ _)
  have all := lett (hsec env h0 3 le_rfl) (lett (hP e1 h1) (lett (hW0 e2 h2) (lett t1
    (lett (hsec e4 h4 2 (by omega)) (lett (hI e5 h5) t2)))))
  refine all.mono ?_
  unfold sr2lnkrtEdXDFT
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
# Copy of `sr2lnkrtEdX_fR`/`sr2lnkrtEdX_R` with the address sum `FR + DW` replaced by `max FR DW` (`ModSr2LayNestedKindRamEdDn17XR`)

Prefix `sr2lnkre`. Agent EA. The sum `FR + DW + ...` of the word bound `hV` cannot be bounded by `word` at the instance
(`FR`, `DW` are addresses near `lim.space`); `max FR DW + ...` can. Proofs identical to `ModSr2LayNestedKindRamEdXR`
(names `sr2lnkrtEdX_fRm`, `sr2lnkrtEdX_Rm`).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

set_option maxHeartbeats 4000000 in
/-- **The row field** at a flat index. -/
theorem sr2lnkrtEdX_fRm {Tab Meta : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W) (hSM : S ≤ M)
    {FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks)
    {FR DW nT nF nB : ℕ} {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ}
    (B : Sr2lnkrtEdXBk S PB D ν FR DW nT nF nB wd dg Wm Dm) (hnB : nB = t * Λ.G * Kc)
    (hJ : 6 * Λ.G ≤ J)
    {ℓ lFR lDW lnT lnF lnB lx lκ : ℕ} (hℓ : env.length = ℓ + 1) {x κ i X wm : ℕ}
    (vFR : lFR < ℓ ∧ env.getD lFR 0 = FR) (vDW : lDW < ℓ ∧ env.getD lDW 0 = DW)
    (vnT : lnT < ℓ ∧ env.getD lnT 0 = nT) (vnF : lnF < ℓ ∧ env.getD lnF 0 = nF)
    (vnB : lnB < ℓ ∧ env.getD lnB 0 = nB) (vx : lx < ℓ ∧ env.getD lx 0 = x)
    (vκ : lκ < ℓ ∧ env.getD lκ 0 = κ) (vi : env.getD ℓ 0 = i) (hi : i < nB * 2)
    (hx : x < nT) (hκ : κ < nF) (hFT : FT.nk = 2) (hxX : x ≤ X) (hwl : ∀ y ∈ FT.wl, y ≤ wm)
    (hWD : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * FT.nk) Kc Λ.G FT.nk FT.wl.length wm +
      t * Λ.G * Kc * FT.nk + t * Λ.G * Kc + t * Λ.G + t + (FT.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ)
        ≤ W)
    (hdD : ∀ j, incSplitDigit (FT.bs Λ t Kc ks) x j ≤ Dm)
    (hV : max FR DW + nT + nF + nB + x + κ + 2 * nB + Kc + Λ.G ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdXRF Tab Meta FT Λ ℓ lFR lDW lnT lnF lnB lx lκ) env
      (sr2lnkrtEdXRV Tab Meta (FT.bs Λ t Kc ks) Λ.G Kc nT nF nB x κ wd dg i)
      (sr2lnkrtEdXRFT (nB * 2) (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
        (sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk) FT.wl.length wm)) := by
  have hG : 0 < Λ.G := by
    rcases Nat.eq_zero_or_pos Λ.G with h | h
    · rw [hnB, h] at hi; simp at hi
    · exact h
  have hK := H.Kc0
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  set β := i / 2 with hβ
  have hβn : β < nB := by omega
  set g := β / Kc % Λ.G with hg
  have hgG : g < Λ.G := Nat.mod_lt _ hG
  have hiM : i ≤ M := by omega
  -- the index, `β` and `g`
  have gi : Sr2lnkrexG W S PB D ν (.v ℓ) env i 15 := vat (by omega) vi (hWn i hiM)
  have gβ : Sr2lnkrexG W S PB D ν (.div (.v ℓ) (.c 2)) env β (50 + srDivNatSteps i 2) :=
    (Sr2lnkrexG.div gi (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 2) hMW
      (by omega)) (by norm_num) (hWn (i + 2 + 1) (by omega))).mono (by omega)
  set e1 := env ++ [β]
  have l1 : e1.length = ℓ + 2 := by simp [e1, hℓ]
  have vβ1 : ℓ + 1 < e1.length ∧ e1.getD (ℓ + 1) 0 = β := by
    have := sr2lnkrtEdX_glast env β; rw [hℓ] at this; exact this
  have vK1 := sr2lnkrtEdX_gl [β] H.lK H.vK
  have gq : Sr2lnkrexG W S PB D ν (.div (.v (ℓ + 1)) (.v Λ.lK)) e1 (β / Kc)
      (55 + srDivNatSteps β Kc) :=
    (Sr2lnkrexG.div (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vβ1 (by omega))
      (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vK1 (by omega)) hK
      (hWn (β + Kc + 1) (by omega))).mono (by omega)
  have hqβ : β / Kc ≤ β := Nat.div_le_self _ _
  have gg := md (ℓ := ℓ + 2) l1 gq (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν)
    (env := e1 ++ [β / Kc]) (n := Λ.G) hMW (by omega)) hG (hWn (β / Kc + Λ.G + 1) (by omega))
  rw [← hg] at gg
  set e2 := e1 ++ [g]
  have l2 : e2.length = ℓ + 3 := by simp [e2, l1]
  have lift2 : ∀ {k y : ℕ}, k < ℓ → env.getD k 0 = y → k < ℓ + 3 ∧ e2.getD k 0 = y :=
    fun hk hy => ⟨by omega, (sr2lnkrtEdX_gl [g] (sr2lnkrtEdX_gl [β] (by omega) hy).1
      (sr2lnkrtEdX_gl [β] (by omega) hy).2).2⟩
  have vβ2 : ℓ + 1 < ℓ + 3 ∧ e2.getD (ℓ + 1) 0 = β := ⟨by omega, (sr2lnkrtEdX_gl [g] vβ1.1 vβ1.2).2⟩
  have vg2 : ℓ + 2 < ℓ + 3 ∧ e2.getD (ℓ + 2) 0 = g := by
    have := sr2lnkrtEdX_glast e1 g; rw [l1] at this; exact ⟨by omega, this.2⟩
  have vi2 : ℓ < e2.length ∧ e2.getD ℓ 0 = i := by
    have h := sr2lnkrtEdX_gl [β] (show ℓ < env.length by omega) vi
    exact sr2lnkrtEdX_gl [g] h.1 h.2
  -- the test `i % 2 = 0`
  have gm := md (ℓ := ℓ + 3) l2 (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vi2 hiM)
    (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := e2 ++ [i]) (n := 2) hMW
      (by omega)) (by norm_num) (hWn (i + 2 + 1) (by omega))
  have g0 := sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := e2) (n := 0) hMW
    (by omega)
  -- the two branches
  have hFRS := B.FRS
  have hβnT : β * nT + x < nB * (nT + nF) := by
    have : β * nT + nT ≤ nB * nT := by nlinarith
    nlinarith
  have hβnF : nB * nT + (β * nF + κ) < nB * (nT + nF) := by
    have : β * nF + nF ≤ nB * nF := by nlinarith
    nlinarith
  have hDWS := B.DWS
  have bF := sr2lnkrtEdX_dFm (S := S) (PB := PB) (D := D) (ν := ν) HT hMW hSM l2
    (lift2 vFR.1 vFR.2) (lift2 vDW.1 vDW.2) (lift2 vnT.1 vnT.2) (lift2 vnF.1 vnF.2)
    (lift2 vnB.1 vnB.2) (lift2 vx.1 vx.2) (lift2 vκ.1 vκ.2) vβ2 vg2 (show 6 * g + 3 < J by omega)
    (B.hFR.elim (fun h => Or.inl ⟨by omega, by omega⟩) Or.inr)
    (B.hDW.elim (fun h => Or.inl (by omega)) Or.inr)
    (by omega) (by omega) (by omega)
    (by have := B.hwd β hβn 0 (by norm_num); simpa using this) (B.hdg _ hβnF) (B.hdg _ hβnT)
    (B.wdW β hβn 0 (by norm_num)) (B.dgD _ hβnF) (B.dgD _ hβnT) (by omega)
  have hin : 2 * β + 1 < t * Λ.G * Kc * FT.nk := by rw [hFT, ← hnB]; omega
  have bO := sr2lnkrtEdX_dO (S := S) (PB := PB) (D := D) (ν := ν) HT hMW hSM
    ((H.app [β]).app [g]) l2
    (lift2 vDW.1 vDW.2) (lift2 vx.1 vx.2) vβ2 vg2 (show 6 * g + 5 < J by omega)
    (B.hDW.elim (fun h => Or.inl (by omega)) Or.inr) (by omega)
    (B.hwd β hβn 1 (by norm_num)) (B.wdW β hβn 1 (by norm_num)) hin hxX hwl hWD (hdD _)
    (by omega)
  have all := lett gβ (lett gg (Sr2lnkrexG.eq gm g0 (fun _ => bF) (fun _ => bO)))
  have hv : sr2lnkrtEdXRV Tab Meta (FT.bs Λ t Kc ks) Λ.G Kc nT nF nB x κ wd dg i =
      if i % 2 = 0 then sr2lnkrtEdXTEv Tab Meta (6 * g + 2) (dg (β * nT + x))
          (sr2lnkrtEdXTEv Tab Meta (6 * g + 3) (dg (nB * nT + (β * nF + κ))) (wd β 0))
        else sr2lnkrtEdXTEv Tab Meta (6 * g + 5) (incSplitDigit (FT.bs Λ t Kc ks) x (2 * β + 1))
          (wd β 1) := rfl
  rw [hv]
  refine all.mono ?_
  have d1 := sr2lnkrexr_divs i 2
  have d2 := sr2lnkrexr_divs β Kc
  have d3 := sr2lnkrexr_divs (β / Kc) Λ.G
  have d4 := sr2lnkrexr_divs i 2
  have hmax := max_le_add_of_nonneg (a := sr2lnkrtEdXDFT (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm))
    (b := sr2lnkrtEdXDOT (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
      (sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk) FT.wl.length wm))
    (Nat.zero_le _) (Nat.zero_le _)
  unfold sr2lnkrtEdXRFT
  omega

end Sr2lnkrexG

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}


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
# Copy of `sr2lnkrtEdX_fA`/`sr2lnkrtEdX_A` with the address sum `FR + DW` replaced by `max FR DW` (`ModSr2LayNestedKindRamEdDn17XA`)

Prefix `sr2lnkre`. Agent EA. The sum `FR + DW + ...` of the word bound `hV` cannot be bounded by `word` at the instance
(`FR`, `DW` are addresses near `lim.space`); `max FR DW + ...` can. Proofs identical to `ModSr2LayNestedKindRamEdXA`
(names `sr2lnkrtEdX_fAm`, `sr2lnkrtEdX_Am`).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

set_option maxHeartbeats 8000000 in
/-- **The pool field** at a flat index. -/
theorem sr2lnkrtEdX_fAm {Tab Meta : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W) (hSM : S ≤ M)
    {FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {FTl OTl : List ℕ} {wf : ℕ}
    (hFTl : ∀ y ∈ FTl, y ≤ wf) (hOTl : ∀ y ∈ OTl, y ≤ wf)
    (hwf : 16 * (Wm + 2 ^ wf + 2) + 2 ^ wf + wf + 1 + FTl.length + OTl.length ≤ M)
    {FR DW nT nF nB : ℕ} {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ}
    (B : Sr2lnkrtEdXBk S PB D ν FR DW nT nF nB wd dg Wm Dm) (hnB : nB = t * Λ.G * Kc)
    (hJ : 6 * Λ.G ≤ J)
    {ℓ lFR lDW lnT lnF lnB lx lκ : ℕ} (hℓ : env.length = ℓ + 1) {x κ i X wm : ℕ}
    (vFR : lFR < ℓ ∧ env.getD lFR 0 = FR) (vDW : lDW < ℓ ∧ env.getD lDW 0 = DW)
    (vnT : lnT < ℓ ∧ env.getD lnT 0 = nT) (vnF : lnF < ℓ ∧ env.getD lnF 0 = nF)
    (vnB : lnB < ℓ ∧ env.getD lnB 0 = nB) (vx : lx < ℓ ∧ env.getD lx 0 = x)
    (vκ : lκ < ℓ ∧ env.getD lκ 0 = κ) (vi : env.getD ℓ 0 = i) (hi : i < nB * 5)
    (hx : x < nT) (hκ : κ < nF) (hFT : FT.nk = 2) (hxX : x ≤ X) (hwl : ∀ y ∈ FT.wl, y ≤ wm)
    (hWD : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * FT.nk) Kc Λ.G FT.nk FT.wl.length wm +
      t * Λ.G * Kc * FT.nk + t * Λ.G * Kc + t * Λ.G + t + (FT.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ)
        ≤ W)
    (hdD : ∀ j, incSplitDigit (FT.bs Λ t Kc ks) x j ≤ Dm)
    (hV : max FR DW + nT + nF + nB + x + κ + 5 * nB + Kc + Λ.G ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdXAF Tab Meta FT Λ FTl OTl ℓ lFR lDW lnT lnF lnB lx lκ) env
      (sr2lnkrtEdXAV Tab Meta (FT.bs Λ t Kc ks) FTl OTl Λ.G Kc nT nF nB x κ wd dg i)
      (sr2lnkrtEdXAFT (nB * 5) (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
        (sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk) FT.wl.length wm)
        (FTl.length + OTl.length) wf Wm) := by
  have hG : 0 < Λ.G := by
    rcases Nat.eq_zero_or_pos Λ.G with h | h
    · rw [hnB, h] at hi; simp at hi
    · exact h
  have hK := H.Kc0
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have hwfM : wf ≤ M := by
    have h1 : wf ≤ 16 * (Wm + 2 ^ wf + 2) + 2 ^ wf + wf + 1 + FTl.length + OTl.length := by
      generalize 2 ^ wf = z; omega
    exact h1.trans hwf
  have hLM : FTl.length + OTl.length ≤ M := by
    have h1 : FTl.length + OTl.length ≤
        16 * (Wm + 2 ^ wf + 2) + 2 ^ wf + wf + 1 + FTl.length + OTl.length := by
      generalize 2 ^ wf = z; omega
    exact h1.trans hwf
  have hW16 : 16 * (Wm + 2 ^ wf + 2) ≤ M := by
    have h1 : 16 * (Wm + 2 ^ wf + 2) ≤
        16 * (Wm + 2 ^ wf + 2) + 2 ^ wf + wf + 1 + FTl.length + OTl.length := by
      generalize 2 ^ wf = z; omega
    exact h1.trans hwf
  set β := i / 5 with hβ
  have hβn : β < nB := by omega
  set g := β / Kc % Λ.G with hg
  have hgG : g < Λ.G := Nat.mod_lt _ hG
  set q := i % 5 with hq
  have hq5 : q < 5 := Nat.mod_lt _ (by norm_num)
  have hiM : i ≤ M := by omega
  have gi : Sr2lnkrexG W S PB D ν (.v ℓ) env i 15 := vat (by omega) vi (hWn i hiM)
  have gβ : Sr2lnkrexG W S PB D ν (.div (.v ℓ) (.c 5)) env β (50 + srDivNatSteps i 5) :=
    (Sr2lnkrexG.div gi (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 5) hMW
      (by omega)) (by norm_num) (hWn (i + 5 + 1) (by omega))).mono (by omega)
  set e1 := env ++ [β]
  have l1 : e1.length = ℓ + 2 := by simp [e1, hℓ]
  have vβ1 : ℓ + 1 < e1.length ∧ e1.getD (ℓ + 1) 0 = β := by
    have := sr2lnkrtEdX_glast env β; rw [hℓ] at this; exact this
  have vK1 := sr2lnkrtEdX_gl [β] H.lK H.vK
  have gq : Sr2lnkrexG W S PB D ν (.div (.v (ℓ + 1)) (.v Λ.lK)) e1 (β / Kc)
      (55 + srDivNatSteps β Kc) :=
    (Sr2lnkrexG.div (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vβ1 (by omega))
      (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vK1 (by omega)) hK
      (hWn (β + Kc + 1) (by omega))).mono (by omega)
  have hqβ : β / Kc ≤ β := Nat.div_le_self _ _
  have gg := md (ℓ := ℓ + 2) l1 gq (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν)
    (env := e1 ++ [β / Kc]) (n := Λ.G) hMW (by omega)) hG (hWn (β / Kc + Λ.G + 1) (by omega))
  rw [← hg] at gg
  set e2 := e1 ++ [g]
  have l2 : e2.length = ℓ + 3 := by simp [e2, l1]
  have vi2 : ℓ < e2.length ∧ e2.getD ℓ 0 = i := by
    have h := sr2lnkrtEdX_gl [β] (show ℓ < env.length by omega) vi
    exact sr2lnkrtEdX_gl [g] h.1 h.2
  have gqq := md (ℓ := ℓ + 3) l2 (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vi2 hiM)
    (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := e2 ++ [i]) (n := 5) hMW
      (by omega)) (by norm_num) (hWn (i + 5 + 1) (by omega))
  rw [← hq] at gqq
  set e3 := e2 ++ [q]
  have l3 : e3.length = ℓ + 4 := by simp [e3, l2]
  have lift3 : ∀ {k y : ℕ}, k < ℓ → env.getD k 0 = y → k < ℓ + 4 ∧ e3.getD k 0 = y :=
    fun hk hy => ⟨by omega, (sr2lnkrtEdX_gl [q] (sr2lnkrtEdX_gl [g] (sr2lnkrtEdX_gl [β]
      (by omega) hy).1 (sr2lnkrtEdX_gl [β] (by omega) hy).2).1
      (sr2lnkrtEdX_gl [g] (sr2lnkrtEdX_gl [β] (by omega) hy).1
        (sr2lnkrtEdX_gl [β] (by omega) hy).2).2).2⟩
  have vβ3 : ℓ + 1 < ℓ + 4 ∧ e3.getD (ℓ + 1) 0 = β :=
    ⟨by omega, (sr2lnkrtEdX_gl [q] (sr2lnkrtEdX_gl [g] vβ1.1 vβ1.2).1
      (sr2lnkrtEdX_gl [g] vβ1.1 vβ1.2).2).2⟩
  have vg3 : ℓ + 2 < ℓ + 4 ∧ e3.getD (ℓ + 2) 0 = g := by
    have h := sr2lnkrtEdX_glast e1 g; rw [l1] at h
    exact ⟨by omega, (sr2lnkrtEdX_gl [q] h.1 h.2).2⟩
  have vq3 : ℓ + 3 < ℓ + 4 ∧ e3.getD (ℓ + 3) 0 = q := by
    have h := sr2lnkrtEdX_glast e2 q; rw [l2] at h; exact ⟨by omega, h.2⟩
  have H3 := ((H.app [β]).app [g]).app [q]
  have gvq := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) (env := e3) hMW
    ⟨by omega, vq3.2⟩ (show q ≤ M by omega)
  have c2 := sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := e3) (n := 2) hMW (by omega)
  have c3 := sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := e3) (n := 3) hMW (by omega)
  -- branch `q < 2`: the digit
  have bD : q < 2 → Sr2lnkrexG W S PB D ν
      (sr2lnkrexrDigL FT Λ (ℓ + 4) (.v lx) (.add (.mul (.c 2) (.v (ℓ + 1))) (.v (ℓ + 3)))) e3
      (incSplitDigit (FT.bs Λ t Kc ks) x (2 * β + q))
      (15 + 80 + sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk) FT.wl.length wm) := by
    intro hq2
    have vβ' := sr2lnkrtEdX_gl [x] (by omega : ℓ + 1 < e3.length) vβ3.2
    have vq' := sr2lnkrtEdX_gl [x] (by omega : ℓ + 3 < e3.length) vq3.2
    have gix : Sr2lnkrexG W S PB D ν (.add (.mul (.c 2) (.v (ℓ + 1))) (.v (ℓ + 3))) (e3 ++ [x])
        (2 * β + q) 80 :=
      (add (mul (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 2) hMW (by omega))
        (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vβ' (by omega))
        (hWn (2 * β) (by omega)))
        (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vq' (by omega))
        (hWn (2 * β + q) (show 2 * β + q ≤ M by
          have h1 : 2 * β + q ≤ 5 * nB := by omega
          exact h1.trans (by omega)))).mono (by omega)
    have hin : 2 * β + q < t * Λ.G * Kc * FT.nk := by rw [hFT, ← hnB]; omega
    have vx3 : lx < e3.length ∧ e3.getD lx 0 = x := ⟨by omega, (lift3 vx.1 vx.2).2⟩
    exact (rDigL H3 l3 (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vx3 (by omega)) gix hxX hin hwl hWD).mono (by omega)
  have hFRS := B.FRS
  have hβnT : β * nT + x < nB * (nT + nF) := by
    have : β * nT + nT ≤ nB * nT := by nlinarith
    nlinarith
  have hβnF : nB * nT + (β * nF + κ) < nB * (nT + nF) := by
    have : β * nF + nF ≤ nB * nF := by nlinarith
    nlinarith
  have hDWS := B.DWS
  have hWm : Wm ≤ M := HT.WmM (j := 6 * g + 3) (by omega)
  set dFv := sr2lnkrtEdXTEv Tab Meta (6 * g + 2) (dg (β * nT + x))
    (sr2lnkrtEdXTEv Tab Meta (6 * g + 3) (dg (nB * nT + (β * nF + κ))) (wd β 0)) with hdFv
  set dOv := sr2lnkrtEdXTEv Tab Meta (6 * g + 5) (incSplitDigit (FT.bs Λ t Kc ks) x (2 * β + 1))
    (wd β 1) with hdOv
  have tF := sr2lnkrtEdX_dFm (S := S) (PB := PB) (D := D) (ν := ν) HT hMW hSM l3
    (lift3 vFR.1 vFR.2) (lift3 vDW.1 vDW.2) (lift3 vnT.1 vnT.2) (lift3 vnF.1 vnF.2)
    (lift3 vnB.1 vnB.2) (lift3 vx.1 vx.2) (lift3 vκ.1 vκ.2) vβ3 vg3 (show 6 * g + 3 < J by omega)
    (B.hFR.elim (fun h => Or.inl ⟨by omega, by omega⟩) Or.inr)
    (B.hDW.elim (fun h => Or.inl (by omega)) Or.inr)
    (by omega) (by omega) (by omega)
    (by have := B.hwd β hβn 0 (by norm_num); simpa using this) (B.hdg _ hβnF) (B.hdg _ hβnT)
    (B.wdW β hβn 0 (by norm_num)) (B.dgD _ hβnF) (B.dgD _ hβnT) (by omega)
  rw [← hdFv] at tF
  have hin : 2 * β + 1 < t * Λ.G * Kc * FT.nk := by rw [hFT, ← hnB]; omega
  have tO := sr2lnkrtEdX_dO (S := S) (PB := PB) (D := D) (ν := ν) HT hMW hSM H3 l3
    (lift3 vDW.1 vDW.2) (lift3 vx.1 vx.2) vβ3 vg3 (show 6 * g + 5 < J by omega)
    (B.hDW.elim (fun h => Or.inl (by omega)) Or.inr) (by omega)
    (B.hwd β hβn 1 (by norm_num)) (B.wdW β hβn 1 (by norm_num)) hin hxX hwl hWD (hdD _)
    (by omega)
  rw [← hdOv] at tO
  -- the width shifts
  have shift : ∀ (Tl : List ℕ), (∀ y ∈ Tl, y ≤ wf) → Tl.length ≤ FTl.length + OTl.length →
      ∀ a : ℕ, a ≤ Wm → Sr2lnkrexG W S PB D ν (.pow2 (.tab Tl (.v (ℓ + 2)))) (e3 ++ [a])
        (2 ^ Tl.getD g 0) (15 + 15 * (Tl.length + 1) + 50 + 30 * wf) := by
    intro Tl hTl hTlen a ha
    have hy : Tl.getD g 0 ≤ wf := by
      rw [List.getD_eq_getElem?_getD]
      cases h : Tl[g]? with
      | none => simp
      | some y => simpa using hTl y (List.mem_of_getElem? h)
    have hp : 2 ^ Tl.getD g 0 ≤ 2 ^ wf := Nat.pow_le_pow_right (by norm_num) hy
    have vg' := sr2lnkrtEdX_gl [a] (by omega : ℓ + 2 < e3.length) vg3.2
    have gt := Sr2lnkrexG.tab (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vg' (by omega))
      (fun y hy' => hWn y (le_trans (hTl y hy') hwfM)) (hWn Tl.length (hTlen.trans hLM))
    exact (Sr2lnkrexG.pow2 gt (hWn (2 ^ Tl.getD g 0 + Tl.getD g 0 + 1) (by omega))).mono (by
      have := Nat.mul_le_mul_left 30 hy; omega)
  have bF : q = 2 → Sr2lnkrexG W S PB D ν
      (sr2lnkrexmLdiv (ℓ + 4) (sr2lnkrtEdXDF Tab Meta (ℓ + 4) lFR lDW lnT lnF lnB lx lκ (ℓ + 1) (ℓ + 2))
        (.pow2 (.tab FTl (.v (ℓ + 2))))) e3 (dFv / 2 ^ FTl.getD g 0)
      (sr2lnkrtEdXDFT (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) +
        (15 + 15 * (FTl.length + 1) + 50 + 30 * wf) + sr2lnkrexmLdT Wm (2 ^ wf)) := by
    intro _
    have hy : FTl.getD g 0 ≤ wf := by
      rw [List.getD_eq_getElem?_getD]
      cases h : FTl[g]? with
      | none => simp
      | some y => simpa using hFTl y (List.mem_of_getElem? h)
    have hp : 2 ^ FTl.getD g 0 ≤ 2 ^ wf := Nat.pow_le_pow_right (by norm_num) hy
    have hle := sr2lnkrtEdX_tev_le HT (6 * g + 2) (dg (β * nT + x))
      (sr2lnkrtEdXTEv Tab Meta (6 * g + 3) (dg (nB * nT + (β * nF + κ))) (wd β 0))
    rw [← hdFv] at hle
    have h := ldiv l3 tF (shift FTl hFTl (by omega) dFv hle) Nat.one_le_two_pow
      (hWn (16 * (dFv + 2 ^ FTl.getD g 0 + 2))
        (le_trans (Nat.mul_le_mul_left 16 (Nat.add_le_add_right (Nat.add_le_add (hle.trans le_rfl) hp) 2)) hW16))
    refine h.mono ?_
    have := sr2lnkrexm_ldT_mono hle hp
    omega
  have bO : q = 3 → Sr2lnkrexG W S PB D ν
      (sr2lnkrexmLdiv (ℓ + 4) (sr2lnkrtEdXDO Tab Meta FT Λ (ℓ + 4) lDW lx (ℓ + 1) (ℓ + 2))
        (.pow2 (.tab OTl (.v (ℓ + 2))))) e3 (dOv / 2 ^ OTl.getD g 0)
      (sr2lnkrtEdXDOT (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
        (sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk) FT.wl.length wm) +
        (15 + 15 * (OTl.length + 1) + 50 + 30 * wf) + sr2lnkrexmLdT Wm (2 ^ wf)) := by
    intro _
    have hy : OTl.getD g 0 ≤ wf := by
      rw [List.getD_eq_getElem?_getD]
      cases h : OTl[g]? with
      | none => simp
      | some y => simpa using hOTl y (List.mem_of_getElem? h)
    have hp : 2 ^ OTl.getD g 0 ≤ 2 ^ wf := Nat.pow_le_pow_right (by norm_num) hy
    have hle := sr2lnkrtEdX_tev_le HT (6 * g + 5) (incSplitDigit (FT.bs Λ t Kc ks) x (2 * β + 1))
      (wd β 1)
    rw [← hdOv] at hle
    have h := ldiv l3 tO (shift OTl hOTl (by omega) dOv hle) Nat.one_le_two_pow
      (hWn (16 * (dOv + 2 ^ OTl.getD g 0 + 2))
        (le_trans (Nat.mul_le_mul_left 16 (Nat.add_le_add_right (Nat.add_le_add (hle.trans le_rfl) hp) 2)) hW16))
    refine h.mono ?_
    have := sr2lnkrexm_ldT_mono hle hp
    omega
  have bW : Sr2lnkrexG W S PB D ν (.ld (.add (.add (.v lDW) (.mul (.c 3) (.v (ℓ + 1)))) (.c 2))) e3
      (wd β 2) 125 := by
    have vDW3 := lift3 vDW.1 vDW.2
    have a1 := mul (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 3) hMW (by omega))
      (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW ⟨by omega, vβ3.2⟩ (by omega))
      (hWn (3 * β) (by omega))
    have a2 := add (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW ⟨by omega, vDW3.2⟩
      (by omega)) a1 (hWn (DW + 3 * β) (by omega))
    have a3 := add a2 (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 2) hMW (by omega))
      (hWn (DW + 3 * β + 2) (by omega))
    exact (ldv a3 (by omega) (B.hDW.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) (B.hwd β hβn 2 (by norm_num))
      (hWn (wd β 2) (by have := B.wdW β hβn 2 (by norm_num); omega))).mono (by omega)
  have all := lett gβ (lett gg (lett gqq (Sr2lnkrexG.lt gvq c2 bD (fun _ =>
    Sr2lnkrexG.eq gvq c2 bF (fun _ => Sr2lnkrexG.eq gvq c3 bO (fun _ => bW))))))
  have hv : sr2lnkrtEdXAV Tab Meta (FT.bs Λ t Kc ks) FTl OTl Λ.G Kc nT nF nB x κ wd dg i =
      if q < 2 then incSplitDigit (FT.bs Λ t Kc ks) x (2 * β + q)
      else if q = 2 then dFv / 2 ^ FTl.getD g 0
      else if q = 3 then dOv / 2 ^ OTl.getD g 0 else wd β 2 := rfl
  rw [hv]
  refine all.mono ?_
  have d1 := sr2lnkrexr_divs i 5
  have d2 := sr2lnkrexr_divs β Kc
  have d3 := sr2lnkrexr_divs (β / Kc) Λ.G
  unfold sr2lnkrtEdXAFT sr2lnkrtEdXDOT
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
# Log-time pool encoding (`ModSr2LayNestedKindRamEdDn19a`)

Prefix `sr2lnkreDn19`. Agent QX. `sr2lnkrtEdXAT` charges `sr2lnkrexeTE` with `30 * V`, `V = Wm + Dm` (repeated
subtraction in `val i % radix`), which is a power of `N` at the instance (`Dm >= radix`). Here the pool uses
`sr2lnkrexeEncL` (`PeExEL`, long division). **PUBLISHED STATEMENTS** (exact):
* `sr2lnkreDn19XA Tab Meta FA FT Λ FTl OTl ℓ lFR lDW lnT lnF lnB lx lκ lPA lao : Sr2lnkrexE` (same arguments as `sr2lnkrtEdXA`);
* `sr2lnkreDn19XAT n lenA wmA Wm tv = sr2lnkrexeTEL n lenA wmA Wm tv + 100`, with
  `sr2lnkrexeTEL n len wm V tv = 200 + n * (tv + sr2lnkrexrTR n len wm + sr2lnkrexrTS n len wm + sr2lnkrexmLdT V (2^wm) + 450)`
  and `sr2lnkrexmLdT x y = 400 + srLog2Steps x + srLog2Steps y + (Nat.log2 x + 2) * (30 * Nat.log2 x + 700)`;
* `Sr2lnkrexG.sr2lnkreDn19_AL`: **exactly the hypotheses and conclusion of `sr2lnkrtEdX_Am`** (Dn17XA) with
  `sr2lnkrtEdXA`/`sr2lnkrtEdXAT` replaced by `sr2lnkreDn19XA`/`sr2lnkreDn19XAT`, and ONE new hypothesis right after `hWV`:
  `(hW16 : ((16 * ((Wm + Dm) + 2 ^ wmV + 2) : ℕ) : ℤ) ≤ W)` (`hWV` unchanged).
* `sr2lnkreDn19XAT_le`: `sr2lnkreDn19XAT n len wm V tv <= 200 + n * (tv + TR + TS + sr2lnkrexmLdT V' (2^wm) + 450) + 100` for `V <= V'`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- The pool expression with long-division digits. -/
def sr2lnkreDn19XA (Tab Meta : List ℕ) (FA FT : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (FTl OTl : List ℕ)
    (ℓ lFR lDW lnT lnF lnB lx lκ lPA lao : ℕ) : Sr2lnkrexE :=
  add (sr2lnkrexeEncL FA Λ ℓ (sr2lnkrtEdXAF Tab Meta FT Λ FTl OTl ℓ lFR lDW lnT lnF lnB lx lκ))
    (mul (v lPA) (v lao))

/-- The time of the pool (log in `Wm + Dm`). -/
def sr2lnkreDn19XAT (n lenA wmA Wm tv : ℕ) : ℕ := sr2lnkrexeTEL n lenA wmA Wm tv + 100


namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

set_option maxHeartbeats 8000000 in
/-- **The receiver pool** with long-division digits: `Enc^L_{FA}(fields) + PA · aov`; time `sr2lnkreDn19XAT` (log in `Wm + Dm`). -/
theorem sr2lnkreDn19_AL {Tab Meta : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W) (hSM : S ≤ M)
    {FA FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {FTl OTl : List ℕ} {wf : ℕ}
    (hFTl : ∀ y ∈ FTl, y ≤ wf) (hOTl : ∀ y ∈ OTl, y ≤ wf)
    (hwf : 16 * (Wm + 2 ^ wf + 2) + 2 ^ wf + wf + 1 + FTl.length + OTl.length ≤ M)
    {FR DW nT nF nB : ℕ} {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ}
    (B : Sr2lnkrtEdXBk S PB D ν FR DW nT nF nB wd dg Wm Dm) (hnB : nB = t * Λ.G * Kc)
    (hJ : 6 * Λ.G ≤ J)
    {ℓ lFR lDW lnT lnF lnB lx lκ lPA lao : ℕ} (hℓ : env.length = ℓ) {x κ PA ao X wm wmV : ℕ}
    (vFR : lFR < ℓ ∧ env.getD lFR 0 = FR) (vDW : lDW < ℓ ∧ env.getD lDW 0 = DW)
    (vnT : lnT < ℓ ∧ env.getD lnT 0 = nT) (vnF : lnF < ℓ ∧ env.getD lnF 0 = nF)
    (vnB : lnB < ℓ ∧ env.getD lnB 0 = nB) (vx : lx < ℓ ∧ env.getD lx 0 = x)
    (vκ : lκ < ℓ ∧ env.getD lκ 0 = κ) (vPA : lPA < ℓ ∧ env.getD lPA 0 = PA)
    (vao : lao < ℓ ∧ env.getD lao 0 = ao)
    (hx : x < nT) (hκ : κ < nF) (hFT : FT.nk = 2) (hFA : FA.nk = 5) (hxX : x ≤ X)
    (hwl : ∀ y ∈ FT.wl, y ≤ wm)
    (hWD : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * FT.nk) Kc Λ.G FT.nk FT.wl.length wm +
      t * Λ.G * Kc * FT.nk + t * Λ.G * Kc + t * Λ.G + t + (FT.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ)
        ≤ W)
    (hdD : ∀ j, incSplitDigit (FT.bs Λ t Kc ks) x j ≤ Dm)
    (hwlV : ∀ y ∈ FA.wl, y ≤ wmV)
    (hWV : ((sr2lnkrexrB (t * Λ.G * Kc * FA.nk) Kc Λ.G FA.nk FA.wl.length wmV +
      t * Λ.G * Kc * FA.nk + t * Λ.G * Kc + t * Λ.G + t + (FA.bs Λ t Kc ks).prod + (Wm + Dm) : ℕ) : ℤ) ≤ W)
    (hW16 : ((16 * ((Wm + Dm) + 2 ^ wmV + 2) : ℕ) : ℤ) ≤ W)
    (hPM : (FA.bs Λ t Kc ks).prod + PA * ao + PA + ao ≤ M)
    (hV : max FR DW + nT + nF + nB + x + κ + 5 * nB + Kc + Λ.G ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkreDn19XA Tab Meta FA FT Λ FTl OTl ℓ lFR lDW lnT lnF lnB lx lκ lPA lao) env
      (sr2itEncS (FA.bs Λ t Kc ks) (fun i => sr2lnkrtEdXAV Tab Meta (FT.bs Λ t Kc ks) FTl OTl Λ.G Kc nT nF
          nB x κ wd dg i % (FA.bs Λ t Kc ks).getD i 1) + PA * ao)
      (sr2lnkreDn19XAT (t * Λ.G * Kc * FA.nk) FA.wl.length wmV (Wm + Dm)
        (sr2lnkrtEdXAFT (nB * 5) (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
          (sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk) FT.wl.length wm)
          (FTl.length + OTl.length) wf Wm)) := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have hE := rEncL (F := FA) H hℓ (ve := sr2lnkrtEdXAF Tab Meta FT Λ FTl OTl ℓ lFR lDW lnT lnF lnB lx lκ)
    (val := sr2lnkrtEdXAV Tab Meta (FT.bs Λ t Kc ks) FTl OTl Λ.G Kc nT nF nB x κ wd dg) (V := Wm + Dm)
    (fun i hi => sr2lnkrtEdX_fAm HT hMW hSM (H.app [i]) hFTl hOTl hwf B hnB hJ (by simp [hℓ])
      ⟨vFR.1, (sr2lnkrtEdX_gl [i] (by omega) vFR.2).2⟩ ⟨vDW.1, (sr2lnkrtEdX_gl [i] (by omega) vDW.2).2⟩
      ⟨vnT.1, (sr2lnkrtEdX_gl [i] (by omega) vnT.2).2⟩ ⟨vnF.1, (sr2lnkrtEdX_gl [i] (by omega) vnF.2).2⟩
      ⟨vnB.1, (sr2lnkrtEdX_gl [i] (by omega) vnB.2).2⟩ ⟨vx.1, (sr2lnkrtEdX_gl [i] (by omega) vx.2).2⟩
      ⟨vκ.1, (sr2lnkrtEdX_gl [i] (by omega) vκ.2).2⟩ (sr2lnkrexr_getD_last _ _ _ hℓ.symm)
      (by rw [hnB]; rw [hFA] at hi; exact hi) hx hκ hFT hxX hwl hWD hdD hV)
    (fun i hi => by
      unfold sr2lnkrtEdXAV sr2lnkrtEdXdF sr2lnkrtEdXdO
      split_ifs
      · have := hdD (2 * (i / 5) + i % 5); omega
      · exact (Nat.div_le_self _ _).trans ((sr2lnkrtEdX_tev_le HT _ _ _).trans (by omega))
      · exact (Nat.div_le_self _ _).trans ((sr2lnkrtEdX_tev_le HT _ _ _).trans (by omega))
      · have := B.wdW (i / 5) (by rw [hnB]; rw [hFA] at hi; omega) 2 (by norm_num); omega)
    hwlV hWV hW16
  have hlt : sr2itEncS (FA.bs Λ t Kc ks) (fun i => sr2lnkrtEdXAV Tab Meta (FT.bs Λ t Kc ks) FTl OTl Λ.G
      Kc nT nF nB x κ wd dg i % (FA.bs Λ t Kc ks).getD i 1) < (FA.bs Λ t Kc ks).prod :=
    sr2itEncS_lt _ _ fun j _ => Nat.mod_lt _ (by
      exact lt_of_lt_of_le Nat.zero_lt_one (sr2lnkrexr_bs_pos (F := FA) (Λ := Λ) t Kc ks j))
  have gP := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW ⟨by omega, vPA.2⟩ (by omega)
  have gv := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW ⟨by omega, vao.2⟩ (by omega)
  have gm := Sr2lnkrexG.mul gP gv (hWn (PA * ao) (by omega))
  refine (Sr2lnkrexG.add hE gm (hWn _ (by omega))).mono ?_
  unfold sr2lnkreDn19XAT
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
# Log-time row encoding (`ModSr2LayNestedKindRamEdDn19b`)

Prefix `sr2lnkreDn19`. Agent QX. Row analogue of `Dn19a` (`sr2lnkrtEdXRT` charges `30 * Wm`). **PUBLISHED STATEMENTS**:
* `sr2lnkreDn19XR` (arguments of `sr2lnkrtEdXR`), `sr2lnkreDn19XRT n lenV wmV Wm tv = sr2lnkrexeTEL n lenV wmV Wm tv + 100`;
* `Sr2lnkrexG.sr2lnkreDn19_RL`: hypotheses/conclusion of `sr2lnkrtEdX_Rm` (Dn17XR) with `sr2lnkrtEdXR/XRT` replaced by
  `sr2lnkreDn19XR/XRT`, and ONE new hypothesis right after `hWV`: `(hW16 : ((16 * (Wm + 2 ^ wmV + 2) : ℕ) : ℤ) ≤ W)`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- The row expression with long-division digits. -/
def sr2lnkreDn19XR (Tab Meta : List ℕ) (FV FT : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (ℓ lFR lDW lnT lnF lnB lx lκ lPV lvo : ℕ) : Sr2lnkrexE :=
  add (sr2lnkrexeEncL FV Λ ℓ (sr2lnkrtEdXRF Tab Meta FT Λ ℓ lFR lDW lnT lnF lnB lx lκ))
    (mul (v lPV) (v lvo))

/-- The time of the row (log in `Wm`). -/
def sr2lnkreDn19XRT (n lenV wmV Wm tv : ℕ) : ℕ := sr2lnkrexeTEL n lenV wmV Wm tv + 100

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

set_option maxHeartbeats 4000000 in
/-- **The receiver row** with long-division digits. -/
theorem sr2lnkreDn19_RL {Tab Meta : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W) (hSM : S ≤ M)
    {FV FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks)
    {FR DW nT nF nB : ℕ} {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ}
    (B : Sr2lnkrtEdXBk S PB D ν FR DW nT nF nB wd dg Wm Dm) (hnB : nB = t * Λ.G * Kc)
    (hJ : 6 * Λ.G ≤ J)
    {ℓ lFR lDW lnT lnF lnB lx lκ lPV lvo : ℕ} (hℓ : env.length = ℓ) {x κ PV vo X wm wmV : ℕ}
    (vFR : lFR < ℓ ∧ env.getD lFR 0 = FR) (vDW : lDW < ℓ ∧ env.getD lDW 0 = DW)
    (vnT : lnT < ℓ ∧ env.getD lnT 0 = nT) (vnF : lnF < ℓ ∧ env.getD lnF 0 = nF)
    (vnB : lnB < ℓ ∧ env.getD lnB 0 = nB) (vx : lx < ℓ ∧ env.getD lx 0 = x)
    (vκ : lκ < ℓ ∧ env.getD lκ 0 = κ) (vPV : lPV < ℓ ∧ env.getD lPV 0 = PV)
    (vvo : lvo < ℓ ∧ env.getD lvo 0 = vo)
    (hx : x < nT) (hκ : κ < nF) (hFT : FT.nk = 2) (hFV : FV.nk = 2) (hxX : x ≤ X)
    (hwl : ∀ y ∈ FT.wl, y ≤ wm)
    (hWD : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * FT.nk) Kc Λ.G FT.nk FT.wl.length wm +
      t * Λ.G * Kc * FT.nk + t * Λ.G * Kc + t * Λ.G + t + (FT.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ)
        ≤ W)
    (hdD : ∀ j, incSplitDigit (FT.bs Λ t Kc ks) x j ≤ Dm)
    (hwlV : ∀ y ∈ FV.wl, y ≤ wmV)
    (hWV : ((sr2lnkrexrB (t * Λ.G * Kc * FV.nk) Kc Λ.G FV.nk FV.wl.length wmV +
      t * Λ.G * Kc * FV.nk + t * Λ.G * Kc + t * Λ.G + t + (FV.bs Λ t Kc ks).prod + Wm : ℕ) : ℤ) ≤ W)
    (hW16 : ((16 * (Wm + 2 ^ wmV + 2) : ℕ) : ℤ) ≤ W)
    (hPM : (FV.bs Λ t Kc ks).prod + PV * vo + PV + vo ≤ M)
    (hV : max FR DW + nT + nF + nB + x + κ + 2 * nB + Kc + Λ.G ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkreDn19XR Tab Meta FV FT Λ ℓ lFR lDW lnT lnF lnB lx lκ lPV lvo) env
      (sr2itEncS (FV.bs Λ t Kc ks) (fun i => sr2lnkrtEdXRV Tab Meta (FT.bs Λ t Kc ks) Λ.G Kc nT nF nB
          x κ wd dg i % (FV.bs Λ t Kc ks).getD i 1) + PV * vo)
      (sr2lnkreDn19XRT (t * Λ.G * Kc * FV.nk) FV.wl.length wmV Wm
        (sr2lnkrtEdXRFT (nB * 2) (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
          (sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk) FT.wl.length wm))) := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have hE := rEncL (F := FV) H hℓ (ve := sr2lnkrtEdXRF Tab Meta FT Λ ℓ lFR lDW lnT lnF lnB lx lκ)
    (val := sr2lnkrtEdXRV Tab Meta (FT.bs Λ t Kc ks) Λ.G Kc nT nF nB x κ wd dg) (V := Wm)
    (fun i hi => sr2lnkrtEdX_fRm HT hMW hSM (H.app [i]) B hnB hJ (by simp [hℓ])
      ⟨vFR.1, (sr2lnkrtEdX_gl [i] (by omega) vFR.2).2⟩ ⟨vDW.1, (sr2lnkrtEdX_gl [i] (by omega) vDW.2).2⟩
      ⟨vnT.1, (sr2lnkrtEdX_gl [i] (by omega) vnT.2).2⟩ ⟨vnF.1, (sr2lnkrtEdX_gl [i] (by omega) vnF.2).2⟩
      ⟨vnB.1, (sr2lnkrtEdX_gl [i] (by omega) vnB.2).2⟩ ⟨vx.1, (sr2lnkrtEdX_gl [i] (by omega) vx.2).2⟩
      ⟨vκ.1, (sr2lnkrtEdX_gl [i] (by omega) vκ.2).2⟩ (sr2lnkrexr_getD_last _ _ _ hℓ.symm)
      (by rw [hnB]; rw [hFV] at hi; exact hi) hx hκ hFT hxX hwl hWD hdD hV)
    (fun i _ => by
      unfold sr2lnkrtEdXRV sr2lnkrtEdXdF sr2lnkrtEdXdO
      split_ifs <;> exact sr2lnkrtEdX_tev_le HT _ _ _) hwlV hWV hW16
  have hlt : sr2itEncS (FV.bs Λ t Kc ks) (fun i => sr2lnkrtEdXRV Tab Meta (FT.bs Λ t Kc ks) Λ.G
      Kc nT nF nB x κ wd dg i % (FV.bs Λ t Kc ks).getD i 1) < (FV.bs Λ t Kc ks).prod :=
    sr2itEncS_lt _ _ fun j _ => Nat.mod_lt _ (by
      exact lt_of_lt_of_le Nat.zero_lt_one (sr2lnkrexr_bs_pos (F := FV) (Λ := Λ) t Kc ks j))
  have gP := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW ⟨by omega, vPV.2⟩ (by omega)
  have gv := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW ⟨by omega, vvo.2⟩ (by omega)
  have gm := Sr2lnkrexG.mul gP gv (hWn (PV * vo) (by omega))
  refine (Sr2lnkrexG.add hE gm (hWn _ (by omega))).mono ?_
  unfold sr2lnkreDn19XRT
  omega

end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, edge writer: from the phase A records to the tail inputs (`ModSr2LayNestedKindRamEdRt`)

Prefix `sr2lnkrtEdRt`. Phase A (ModSr2LayNestedKindRamEdPl) leaves the records of its list `L`
at slots `0 … |L| − 1` (`Sr2lnkrtEdRwRec`, rows `sr2lnkrtEdSrRow` at `REC`, side rows
`popF :: sigF` of the tuple at `SIDE`). **`sr2lnkrtEdRt_tlL`** gives the tail layout
`Sr2lnkrtEdTlL` for `ys = L.zipIdx` and **`sr2lnkrtEdRt_side`** the tail's side-row
hypothesis, so `sr2lnkrtEdTl_meets` applies (with `hnd`/`hset` from `sr2lnkrtEdEn_nodup` /
`sr2lnkrtEdEn_toFinset` via `sr2lnkrtEdRw_fst`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Rt

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {t : ℕ}
  {fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))} {Y : Sr2lnktFS Γ}
  {numR numJ nPv : ℕ} {π : Fin numJ → Fin nPv} {B : ℕ}

/-- The side row of an edge: `pop :: sig` of its tuple. -/
def sr2lnkrtEdRtSide (Γ : Sr2lnklGeo ent) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
    (π : Fin numJ → Fin nPv) (popF : Bool × ℕ × ℕ × ℕ → ℕ) (sigF : Bool × ℕ × ℕ × ℕ → List ℕ)
    (x : Sr2lcEdge numR numJ nPv) : List ℤ :=
  (popF (sr2lnktEdgeT Γ t fp Y π x) : ℤ) ::
    (sigF (sr2lnktEdgeT Γ t fp Y π x)).map (fun u : ℕ => (u : ℤ))

/-- **The tail layout from the phase A records.** -/
theorem sr2lnkrtEdRt_tlL {lim : Limits} (lw kw : Sr2lcEdge numR numJ nPv → ℤ)
    (popF : Bool × ℕ × ℕ × ℕ → ℕ) (sigF : Bool × ℕ × ℕ × ℕ → List ℕ) (rowX : Sr2lcEdge numR numJ nPv → List ℤ)
    {nb REC SIDE EX cap EDG OUTC PB GS WS : ℕ} {μ : ℕ → ℤ} {L : List (Sr2lcEdge numR numJ nPv)}
    (h : sr2lnkrtEdPlRecs (Sr2lnkrtEdRwRec REC SIDE EX (1 + nb) cap
      (sr2lnkrtEdSrRow (fun x => sr2lnkrtEdKey B (sr2lnktEdgeT Γ t fp Y π x)) lw kw)
      (sr2lnkrtEdRtSide Γ t fp Y π popF sigF) rowX) μ 0 L)
    (hstd : Std lim)
    (hwd : ∀ x ∈ L, ∀ i < cap, ∀ f < 8, |(sr2lnkrtEdSrRow
      (fun x => sr2lnkrtEdKey B (sr2lnktEdgeT Γ t fp Y π x)) lw kw (x, i)).getD f 0| ≤ lim.word)
    (o0 : OUTC < EDG) (o1 : EDG + 2 + (6 + nb) * L.length ≤ PB) (o2 : PB + 16 ≤ REC)
    (o3 : REC + 8 * L.length ≤ GS) (o4 : GS + L.length ≤ WS) (o5 : WS + 8 * L.length ≤ SIDE)
    (o6 : SIDE + cap * (1 + nb) ≤ lim.space) :
    Sr2lnkrtEdTlL lim L.zipIdx
      (sr2lnkrtEdSrRow (fun x => sr2lnkrtEdKey B (sr2lnktEdgeT Γ t fp Y π x)) lw kw)
      nb L.length REC SIDE EDG OUTC PB GS WS cap μ where
  std := hstd
  len := List.length_zipIdx
  rl := fun _ _ => rfl
  seg := sr2lnkrtEdRw_seg (fun _ => rfl) h
  ix := fun p hp => (sr2lnkrtEdRw_side h p hp).1
  wd := fun p hp f hf => by
    have hx : p.1 ∈ L := by
      rw [← sr2lnkrtEdRw_fst L]; exact List.mem_map_of_mem hp
    exact hwd p.1 hx p.2 (sr2lnkrtEdRw_side h p hp).1 f hf
  o0 := o0
  o1 := o1
  o2 := o2
  o3 := o3
  o4 := o4
  o5 := o5
  o6 := o6

/-- **The tail's side rows from the phase A records.** -/
theorem sr2lnkrtEdRt_side (lw kw : Sr2lcEdge numR numJ nPv → ℤ)
    (popF : Bool × ℕ × ℕ × ℕ → ℕ) (sigF : Bool × ℕ × ℕ × ℕ → List ℕ)
    (rowX : Sr2lcEdge numR numJ nPv → List ℤ)
    {nb REC SIDE EX cap : ℕ} {μ : ℕ → ℤ} {L : List (Sr2lcEdge numR numJ nPv)}
    (h : sr2lnkrtEdPlRecs (Sr2lnkrtEdRwRec REC SIDE EX (1 + nb) cap
      (sr2lnkrtEdSrRow (fun x => sr2lnkrtEdKey B (sr2lnktEdgeT Γ t fp Y π x)) lw kw)
      (sr2lnkrtEdRtSide Γ t fp Y π popF sigF) rowX) μ 0 L) :
    ∀ q ∈ L.zipIdx, ∀ r < 1 + nb, μ (SIDE + q.2 * (1 + nb) + r) =
      ((popF (sr2lnktEdgeT Γ t fp Y π q.1) : ℤ) ::
        (sigF (sr2lnktEdgeT Γ t fp Y π q.1)).map (fun u : ℕ => (u : ℤ))).getD r 0 :=
  fun q hq r hr => (sr2lnkrtEdRw_side h q hq).2.1 r hr

end Rt

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, edge writer: tuple bits and crossing counts as slot passes (`ModSr2LayNestedKindRamEdZs`)

Prefix `sr2lnkrtEdZs`. Phase A gets the tuple bits `z` and the side row `sig` of an edge from
the slot pass `sr2lkrePassBody` (ModSr2LayKindRamLibEdgesPass), run over the positions
`s < nktNPos t`, with membership arrays of `P = Tgt λ` and of `Q = sr2lnktQ b κ`. The donor bits
are `f s = nktBit fp t v' a₁ s`, read from one bit array (`AB = VB`, identity rank table).
* **`sr2lnkrtEdZs_z`**: the pass with `(m1, m2) = (Q, P)` gives `Z = pack (Q \ P) f`, which is
  the tuple's `z`.
* **`sr2lnkrtEdZs_sig`**: the pass with `(m1, m2) = (P ∩ group g, Q)` gives
  `cnt = (sr2lnktSig b λ κ)[g]`.
* `sr2lnkrtEdZs_tgt_sub`, `sr2lnkrtEdZs_env_sub`: both sets lie in `range (nktNPos t)`, for the
  instance family structure `sr2lnktYOf`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Zs

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)


theorem sr2lnkrtEdZs_tgt_sub (l : ℕ) : Γ.nktTgt fp t l ⊆ range (Γ.nktNPos t) :=
  filter_subset _ _




/-- The instance envelopes lie among the positions. -/
theorem sr2lnkrtEdZs_env_sub (Z : Sr2lnkdSplit Γ) (κ : ℕ) :
    (sr2lnktYOf Z t fp).env κ ⊆ range (Γ.nktNPos t) := by
  intro p hp
  simp only [sr2lnktYOf, mem_union, mem_biUnion] at hp
  rcases hp with ⟨i, -, hi⟩ | hp
  · exact sr2lnkrtEdZs_tgt_sub Γ t fp _ hi
  · exact (filter_subset _ _) hp

theorem sr2lnkrtEdZs_Q_sub (Z : Sr2lnkdSplit Γ) (b : Bool) (κ : ℕ) :
    sr2lnktQ Γ t fp (sr2lnktYOf Z t fp) b κ ⊆ range (Γ.nktNPos t) := by
  unfold sr2lnktQ
  split_ifs
  · exact sr2lnkrtEdZs_env_sub Γ t fp Z κ
  · exact sr2lnkrtEdZs_tgt_sub Γ t fp κ

end Zs

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lnkra_ed_done`: natural-number size bounds (`ModSr2LayNestedKindRamEdDn7a`)

Prefix `sr2lnkre`. **`sr2lnkre_dims_nat`**: for `N ≥ 2^(K Bp)` and the domain hypothesis, the layout
sizes `nT = nTag t`, `nF = nFam t`, `PA` are at most `c · N^K` (`c K` depend on `L nc η` only).
`nB = nBlk t = L.nb` is `sr2lnkre_G`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lnkre_rpow_le_nat {N : ℕ} (hN : 1 ≤ N) {e : ℚ} (he : 0 ≤ e) :
    (N : ℝ) ^ (e : ℝ) ≤ (N : ℝ) ^ (⌈e⌉₊ : ℕ) := by
  have h : (e : ℝ) ≤ (⌈e⌉₊ : ℝ) := by exact_mod_cast Nat.le_ceil e
  calc (N : ℝ) ^ (e : ℝ) ≤ (N : ℝ) ^ ((⌈e⌉₊ : ℕ) : ℝ) := sr2lnkw_rpow_le hN h
    _ = _ := Real.rpow_natCast _ _

section Dims

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  {nc : ℕ}

theorem sr2lnkre_dims_nat (hnc : 0 < nc) (om : Sr2lnkxOm L nc)
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).nTag
        (sr2lnksT L nc η N es) ≤ N ^ (2 * sr2lnkvKt L η * sr2lnkwC L nc) ∧
    (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).nFam
        (sr2lnksT L nc η N es) ≤ N ^ (2 * sr2lnkvKt L η * sr2lnkwC L nc) ∧
    (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).PA
        (sr2lnksT L nc η N es) ≤ N ^ (2 * sr2lnkvKt L η * sr2lnkwC L nc) := by
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hN2 : 2 ≤ N := le_trans (by
    have : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos this) hN
  have hks := (sr2lnks_group hL hnc hdom hLr).2.1
  have htl : sr2lnksT L nc η N es ≤ sr2lnkvKt L η * (Nat.log2 N + 1) := by
    have h := sr2lnkv_tlog hk hL nc hnc hη hdom
    have hM := sr2lnkM_pos L
    nlinarith
  have hE : 2 ^ (sr2lnksT L nc η N es * sr2lnkwC L nc) ≤ N ^ (2 * sr2lnkvKt L η * sr2lnkwC L nc) :=
    sr2lnkw_two_pow_le hN2 htl _
  exact ⟨(sr2lnkw_nTag_le (hcap := sr2lnkp_caps hk hL nc) (om := om) hks _).trans hE,
    (sr2lnkw_nFam_le (hcap := sr2lnkp_caps hk hL nc) (om := om) hks _).trans hE,
    (sr2lnkw_PA_le (hcap := sr2lnkp_caps hk hL nc) (om := om) hks _).trans hE⟩

end Dims

end APSPResearch.Modular.SharedRows

end
end

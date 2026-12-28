module

public import Submission.M110
public import Submission.M119
public import Submission.M13
public import Submission.M140
public import Submission.M151
public import Submission.M162
public import Submission.M163
public import Submission.M164
public import Submission.M165
public import Submission.M167
public import Submission.M169
public import Submission.M172
public import Submission.M173
public import Submission.M186
public import Submission.M193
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
# Hub redesign planner: the need is polynomial (`ModSr2Hub2PlanQNeed`)

Prefix `sr2h2qn`. `sr2h2q_planNeed_poly_done : type_of% @sr2h2q_planNeed_poly`.

With `U = Π (p + 1)` over `ps`: `n + 1 ≤ U` and `q + 1 ≤ U` (`sr2h2qn_getD_le`), the child bound
`polyBound sC kC [n, n², n, n, 2q] ≤ 2^(sC+kC)·U^(6 kC)`, the monomials of the word and cell
counts are `≤ U^5`, and every field is `≤ 1024·M·U^K` with `M = 2^(s₁+s₂+sC+kC+10)`,
`K = k₁+k₂+6 kC+5`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The parameter product `Π (p + 1)`. -/
def sr2h2qnU (ps : List ℕ) : ℕ := (ps.map (· + 1)).prod

theorem sr2h2qn_U_pos (ps : List ℕ) : 1 ≤ sr2h2qnU ps := by
  induction ps with
  | nil => simp [sr2h2qnU]
  | cons a t ih =>
    simp only [sr2h2qnU, List.map_cons, List.prod_cons] at ih ⊢
    exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le a)) ih)

theorem sr2h2qn_getD_le (ps : List ℕ) (i : ℕ) : ps.getD i 0 + 1 ≤ sr2h2qnU ps := by
  induction ps generalizing i with
  | nil => simp [sr2h2qnU]
  | cons a t ih =>
    have hU := sr2h2qn_U_pos t
    simp only [sr2h2qnU, List.map_cons, List.prod_cons] at ih hU ⊢
    cases i with
    | zero => simpa using Nat.le_mul_of_pos_right (a + 1) hU
    | succ i =>
      simp only [List.getD_cons_succ]
      exact le_trans (ih i) (Nat.le_mul_of_pos_left _ (Nat.succ_pos a))

theorem sr2h2qn_polyBound (s k : ℕ) (ps : List ℕ) : polyBound s k ps = 2 ^ s * sr2h2qnU ps ^ k :=
  rfl

/-- The child bound at `[n, n², n, n, 2q]`. -/
theorem sr2h2qn_PC_le (sC kC : ℕ) {n q U : ℕ} (hn : n + 1 ≤ U) (hq : q + 1 ≤ U) :
    polyBound sC kC [n, n * n, n, n, 2 * q] ≤ 2 ^ (sC + kC) * U ^ (6 * kC) := by
  have hprod : (n + 1) * ((n * n + 1) * ((n + 1) * ((n + 1) * (2 * q + 1)))) ≤
      2 * U ^ 6 := by
    have h2 : n * n + 1 ≤ U * U := by nlinarith
    have h5 : 2 * q + 1 ≤ 2 * U := by omega
    calc (n + 1) * ((n * n + 1) * ((n + 1) * ((n + 1) * (2 * q + 1))))
        ≤ U * ((U * U) * (U * (U * (2 * U)))) := by gcongr
      _ = 2 * U ^ 6 := by ring
  simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  calc 2 ^ sC * ((n + 1) * ((n * n + 1) * ((n + 1) * ((n + 1) * (2 * q + 1))))) ^ kC
      ≤ 2 ^ sC * (2 * U ^ 6) ^ kC := by gcongr
    _ = 2 ^ (sC + kC) * U ^ (6 * kC) := by rw [mul_pow, ← pow_mul, pow_add]; ring

/-- `2^a·U^b ≤ M·W` for `a ≤ S`, `b ≤ K`. -/
theorem sr2h2qn_mono {a b S K U : ℕ} (hU : 1 ≤ U) (ha : a ≤ S) (hb : b ≤ K) :
    2 ^ a * U ^ b ≤ 2 ^ S * U ^ K :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ha) (Nat.pow_le_pow_right hU hb)

/-- **The planner need is polynomial.** -/
theorem sr2h2q_planNeed_poly_done : stub_pi% @sr2h2q_planNeed_poly.stmt := by
  intro coreNeed aBnd hc ha sC kC
  obtain ⟨s1, k1, h1⟩ := hc
  obtain ⟨s2, k2, h2⟩ := ha
  refine ⟨s1 + s2 + sC + kC + 20, k1 + k2 + 6 * kC + 5, fun ps => ?_⟩
  have hU := sr2h2qn_U_pos ps
  have hn := sr2h2qn_getD_le ps 0
  have hq := sr2h2qn_getD_le ps 1
  have hPC := sr2h2qn_PC_le sC kC hn hq
  obtain ⟨hw1, hc1, hd1⟩ := h1 ps
  have ha2 := h2 ps
  rw [sr2h2qn_polyBound] at hw1 hc1 hd1 ha2
  simp only [sr2h2qPlanNeed, sr2h2qCbig]
  set S := s1 + s2 + sC + kC + 10
  set K := k1 + k2 + 6 * kC + 5
  rw [sr2h2qn_polyBound (s1 + s2 + sC + kC + 20) K ps]
  have e10 : 2 ^ (s1 + s2 + sC + kC + 20) * sr2h2qnU ps ^ K =
      1024 * (2 ^ S * sr2h2qnU ps ^ K) := by
    rw [show s1 + s2 + sC + kC + 20 = S + 10 by omega, pow_add]; ring
  rw [e10]
  generalize hUd : sr2h2qnU ps = U at *
  generalize hnd : ps.getD 0 0 = n at *
  generalize hqd : ps.getD 1 0 = q at *
  have m1 : 2 ^ s1 * U ^ k1 ≤ 2 ^ S * U ^ K := sr2h2qn_mono hU (by omega) (by omega)
  have m2 : 2 ^ s2 * U ^ k2 ≤ 2 ^ S * U ^ K := sr2h2qn_mono hU (by omega) (by omega)
  have m3 : 2 ^ (sC + kC) * U ^ (6 * kC) ≤ 2 ^ S * U ^ K := sr2h2qn_mono hU (by omega) (by omega)
  have m0 : 2 ^ 0 * U ^ 5 ≤ 2 ^ S * U ^ K := sr2h2qn_mono hU (by omega) (by omega)
  have hn' : n ≤ U := by omega
  have hq' : q ≤ U := by omega
  have u5 : n * n * n * n * q ≤ U ^ 5 := by
    calc n * n * n * n * q ≤ U * U * U * U * U := by gcongr
      _ = U ^ 5 := by ring
  have u4 : n * n * n * q ≤ U ^ 5 := by
    calc n * n * n * q ≤ U * U * U * U * 1 := by rw [mul_one]; gcongr
      _ ≤ U * U * U * U * U := by gcongr
      _ = U ^ 5 := by ring
  have u3 : n * n * n ≤ U ^ 5 := by
    calc n * n * n = n * n * n * 1 * 1 := by ring
      _ ≤ U * U * U * U * U := by gcongr
      _ = U ^ 5 := by ring
  have u2 : n * n ≤ U ^ 5 := by
    calc n * n = n * n * 1 * 1 * 1 := by ring
      _ ≤ U * U * U * U * U := by gcongr
      _ = U ^ 5 := by ring
  have u2' : q * q ≤ U ^ 5 := by
    calc q * q = q * q * 1 * 1 * 1 := by ring
      _ ≤ U * U * U * U * U := by gcongr
      _ = U ^ 5 := by ring
  have u1 : q ≤ U ^ 5 := by
    calc q = q * 1 * 1 * 1 * 1 := by ring
      _ ≤ U * U * U * U * U := by gcongr
      _ = U ^ 5 := by ring
  have u0 : 1 ≤ U ^ 5 := Nat.one_le_pow _ _ hU
  simp only [pow_zero, one_mul] at m0
  generalize polyBound sC kC [n, n * n, n, n, 2 * q] = PC at *
  generalize 2 ^ S * U ^ K = MW at *
  generalize U ^ 5 = U5 at *
  generalize 2 ^ s1 * U ^ k1 = B1 at *
  generalize 2 ^ s2 * U ^ k2 = B2 at *
  generalize 2 ^ (sC + kC) * U ^ (6 * kC) = B3 at *
  generalize n * n * n * n * q = t5 at *
  generalize n * n * n * q = t4 at *
  generalize n * n * n = t3 at *
  generalize n * n = t2 at *
  generalize q * q = t2' at *
  refine ⟨?_, ?_, ?_⟩ <;> omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core (`ModSr2Hub2PlanQCore`)

Time `sr2plBudget (ΣC + 100) (Σk) srCeilExp2Q n` (stage F's exponent is `≤ srCeilExp2Q`,
`Sr2h2qcLibF`; the others `≤ 27/10`), need
`sr2h2qcNeed` (words, cells and depths of the stages summed, plus the extents), `AUX_END` within
`BASE + 5 + Σ ext`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Need and extent of the core -/

/-- The core's need: the stages' words, `5 +` extents `+` cells, `1 +` depths. -/
def sr2h2qcNeed (nds : List (List ℕ → Need)) (exs : List (List ℕ → ℕ)) (ps : List ℕ) : Need where
  word := ps.getD 0 0 ^ 6 + (nds.map fun f => (f ps).word).sum
  cells := 5 + (exs.map fun f => f ps).sum + (nds.map fun f => (f ps).cells).sum
  depth := 1 + (nds.map fun f => (f ps).depth).sum

/-- The core's extent bound. -/
def sr2h2qcABnd (exs : List (List ℕ → ℕ)) (ps : List ℕ) : ℕ := 5 + (exs.map fun f => f ps).sum

theorem sr2h2qc_sum_pb : ∀ (fs : List (List ℕ → ℕ)),
    (∀ f ∈ fs, ∃ s k : ℕ, ∀ ps, f ps ≤ polyBound s k ps) →
    ∃ s k : ℕ, ∀ ps, (fs.map fun f => f ps).sum ≤ polyBound s k ps
  | [], _ => ⟨0, 0, fun ps => by simp⟩
  | f :: fs, h => by
    obtain ⟨s1, k1, h1⟩ := h f (by simp)
    obtain ⟨s2, k2, h2⟩ := sr2h2qc_sum_pb fs fun g hg => h g (by simp [hg])
    refine ⟨s1 + s2 + 1, k1 + k2, fun ps => ?_⟩
    have a1 := sr2h2qc_pb_mono (show s1 ≤ s1 + s2 by omega) (show k1 ≤ k1 + k2 by omega) ps
    have a2 := sr2h2qc_pb_mono (show s2 ≤ s1 + s2 by omega) (show k2 ≤ k1 + k2 by omega) ps
    have a3 := sr2h2qc_pb_add (s1 + s2) 1 (k1 + k2) ps
    have := h1 ps
    have := h2 ps
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sr2h2qc_const_pb (c : ℕ) : ∃ s k : ℕ, ∀ ps : List ℕ, c ≤ polyBound s k ps :=
  ⟨c, 0, fun ps => by
    unfold polyBound
    simp only [pow_zero, mul_one]
    exact Nat.lt_two_pow_self.le⟩

theorem sr2h2qc_pow_pb (ps : List ℕ) : ps.getD 0 0 ^ 6 ≤ polyBound 0 6 ps := by
  unfold polyBound
  rw [pow_zero, one_mul]
  refine Nat.pow_le_pow_left ?_ 6
  cases ps with
  | nil => simp
  | cons x t =>
    simp only [List.getD_cons_zero, List.map_cons, List.prod_cons]
    have : 1 ≤ (t.map (· + 1)).prod := by
      apply List.one_le_prod_of_one_le
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨z, _, rfl⟩ := hy; omega
    nlinarith

theorem sr2h2qc_need_poly (nds : List (List ℕ → Need)) (exs : List (List ℕ → ℕ))
    (hn : ∀ f ∈ nds, PolyNeedN f) (hx : ∀ f ∈ exs, ∃ s k : ℕ, ∀ ps, f ps ≤ polyBound s k ps) :
    PolyNeedN (sr2h2qcNeed nds exs) := by
  have hw := sr2h2qc_sum_pb ((fun ps => ps.getD 0 0 ^ 6) :: nds.map fun f ps => (f ps).word)
    fun g hg => by
    simp only [List.mem_cons, List.mem_map] at hg
    rcases hg with rfl | ⟨f, hf, rfl⟩
    · exact ⟨0, 6, fun ps => sr2h2qc_pow_pb ps⟩
    · obtain ⟨s, k, h⟩ := hn f hf
      exact ⟨s, k, fun ps => (h ps).1⟩
  have hc := sr2h2qc_sum_pb ((fun _ => 5) :: exs ++ nds.map fun f ps => (f ps).cells) fun g hg => by
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hg
    rcases hg with rfl | hg | ⟨f, hf, rfl⟩
    · exact sr2h2qc_const_pb 5
    · exact hx g hg
    · obtain ⟨s, k, h⟩ := hn f hf
      exact ⟨s, k, fun ps => (h ps).2.1⟩
  have hd := sr2h2qc_sum_pb ((fun _ => 1) :: nds.map fun f ps => (f ps).depth) fun g hg => by
    simp only [List.mem_cons, List.mem_map] at hg
    rcases hg with rfl | ⟨f, hf, rfl⟩
    · exact sr2h2qc_const_pb 1
    · obtain ⟨s, k, h⟩ := hn f hf
      exact ⟨s, k, fun ps => (h ps).2.2⟩
  obtain ⟨s1, k1, h1⟩ := hw
  obtain ⟨s2, k2, h2⟩ := hc
  obtain ⟨s3, k3, h3⟩ := hd
  refine ⟨s1 + s2 + s3, k1 + k2 + k3, fun ps => ⟨?_, ?_, ?_⟩⟩
  · have := h1 ps
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at this
    exact this.trans (sr2h2qc_pb_mono (by omega) (by omega) ps)
  · have := h2 ps
    simp only [List.cons_append, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
      List.map_map, Function.comp_def] at this
    refine le_trans ?_ (this.trans (sr2h2qc_pb_mono (by omega) (by omega) ps))
    simp only [sr2h2qcNeed]
    omega
  · have := h3 ps
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at this
    exact this.trans (sr2h2qc_pb_mono (by omega) (by omega) ps)

theorem sr2h2qc_aBnd_poly (exs : List (List ℕ → ℕ))
    (hx : ∀ f ∈ exs, ∃ s k : ℕ, ∀ ps, f ps ≤ polyBound s k ps) :
    ∃ s k : ℕ, ∀ ps, sr2h2qcABnd exs ps ≤ polyBound s k ps :=
  sr2h2qc_sum_pb ((fun _ => 5) :: exs) fun g hg => by
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact sr2h2qc_const_pb 5
    · exact hx g hg

theorem sr2h2qc_okN0 {N0 N0' : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (h : Sr2PlanEnv.Ok N0' 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E) (hN : N0 ≤ N0') :
    Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E :=
  { h with hN0 := le_trans hN h.hN0 }

/-! ## 2. The core -/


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
# Hub redesign, root local steps: sums over merged pieces by key (`ModSr2Hub2RootLocKey`)

Prefix `sr2h2lk`. Piece-level counting for the local-steps clause `Sr2hrb2Loc`.
* `sr2h2lk_keys_le`: a sum over the merged piece keys of a key function `H` is at most the sum
  over tuples, column-chunk halves `cc < 2K` and row chunks `cr < NCh(rowPcs, bR)` of any
  bound `H'` of `H` that ignores the tag bin.
* `sr2h2lk_mch_sum`: the mass chunks of a list partition it.
* **`sr2h2lk_pm_sum`**: the piece masses `PM(τ, cr, cc)` (layer masses of the piece's rows on its
  column chunk) sum to at most `2·Σ_τ mass τ`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2h2lk_filterMap_le {α β : Type*} (l : List α) (F : α → Option β) (g : β → ℝ)
    (g' : α → ℝ) (hg : ∀ a b, F a = some b → g b ≤ g' a) (h0 : ∀ a, 0 ≤ g' a) :
    ((l.filterMap F).map g).sum ≤ (l.map g').sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.filterMap_cons]
    cases hF : F a with
    | none => simp only [List.map_cons, List.sum_cons]; linarith [h0 a]
    | some b => simp only [List.map_cons, List.sum_cons]; linarith [hg a b hF]

/-- Tags do not change the underlying list. -/
theorem sr2h2lk_tag_fst {α : Type*} (m : α → ℕ) (cap : ℕ) :
    ∀ (l : List α) (acc : ℕ), (sr2hp2cTagM m cap l acc).map Prod.fst = l
  | [], _ => rfl
  | x :: t, acc => by
    simp only [sr2hp2cTagM, List.map_cons]
    rw [sr2h2lk_tag_fst m cap t]

theorem sr2h2lk_filter_tag_sum {α : Type*} (g : α → ℕ) (K : ℕ) :
    ∀ t : List (α × ℕ),
      ∑ cl ∈ range K, (((t.filter fun y => decide (y.2 = cl)).map Prod.fst).map g).sum ≤
        ((t.map Prod.fst).map g).sum
  | [] => by simp
  | y :: t => by
    have ih := sr2h2lk_filter_tag_sum g K t
    have hy : ∑ cl ∈ range K, (if y.2 = cl then g y.1 else 0) ≤ g y.1 := by
      rw [Finset.sum_ite_eq]; split_ifs <;> omega
    have e : ∀ cl, (((y :: t).filter fun y => decide (y.2 = cl)).map Prod.fst).map g =
        (if y.2 = cl then [g y.1] else []) ++
          (((t.filter fun y => decide (y.2 = cl)).map Prod.fst).map g) := by
      intro cl
      by_cases h : y.2 = cl <;> simp [h]
    simp_rw [e, List.sum_append]
    rw [Finset.sum_add_distrib]
    have e2 : ∀ cl, ((if y.2 = cl then [g y.1] else []) : List ℕ).sum =
        (if y.2 = cl then g y.1 else 0) := by
      intro cl; split_ifs <;> simp
    simp_rw [e2]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **The mass chunks partition the list.** -/
theorem sr2h2lk_mch_sum {α : Type*} (m : α → ℕ) (cap : ℕ) (l : List α) (g : α → ℕ) (K : ℕ) :
    ∑ cl ∈ range K, ((sr2hp2cMCh m cap l cl).map g).sum ≤ (l.map g).sum := by
  unfold sr2hp2cMCh
  have := sr2h2lk_filter_tag_sum g K (sr2hp2cTagM m cap l 0)
  rwa [sr2h2lk_tag_fst] at this

section Key

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- **Keys by tuple, chunk and half** (general key function). -/
theorem sr2h2lk_keys_le (H : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ → ℝ) (H' : ℕ → ℕ → ℕ → ℝ)
    (hH : ∀ τ b cr cc, H (τ, b, cr, cc) ≤ H' τ.val cr cc) (h0 : ∀ τ cr cc, 0 ≤ H' τ cr cc) :
    ((sr2hp2cKeys E sub Fr lab).map H).sum ≤
      ∑ τ : Fin lab.nT,
        ∑ cc ∈ range (2 * sr2hpcNCh (sr2hpcCols E sub Fr lab τ.val)
            (sr2hpcBC (sr2hpcParT E lab τ.val))),
          ∑ cr ∈ range (sr2hpcNCh (sr2hp2cRowPcs E sub Fr lab τ.val (cc / 2))
            (sr2hpcBR (sr2hpcParT E lab τ.val))), H' τ.val cr cc := by
  unfold sr2hp2cKeys
  rw [sr2h2mn_flatMap_sum, ← Fin.sum_univ_def]
  refine sum_le_sum fun τ _ => ?_
  rw [sr2h2mn_flatMap_sum, sr2h2mn_range_sum]
  refine sum_le_sum fun cc _ => ?_
  rw [← sr2h2mn_range_sum]
  refine sr2h2lk_filterMap_le _ _ _ (fun cr => H' τ.val cr cc) (fun cr k hk => ?_)
    (fun cr => h0 _ _ _)
  obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 hk
  exact hH τ b cr cc

/-- Piece mass of key `(τ, cr, cc)`: the layer masses of its rows on its column chunk. -/
noncomputable def sr2h2lkPM (τ cr cc : ℕ) : ℕ :=
  ((sr2hp2cRowsK E sub Fr lab τ cr cc).map fun r =>
    (r.2.map (sr2hp2cMass E sub Fr lab τ (cc / 2))).sum).sum

theorem sr2h2lk_list_le {α : Type*} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := List.sum_le_sum h

theorem sr2h2lk_flatMap_sum {α β : Type*} (l : List α) (F : α → List β) (g : β → ℕ) :
    ((l.flatMap F).map g).sum = (l.map fun a => ((F a).map g).sum).sum := by
  rw [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]; rfl

theorem sr2h2lk_range_sum (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- The packed rows of one column chunk carry at most the layer masses of the tuple. -/
theorem sr2h2lk_rowPcs_mass (τ c : ℕ) :
    ((sr2hp2cRowPcs E sub Fr lab τ c).map fun r =>
        (r.2.map (sr2hp2cMass E sub Fr lab τ c)).sum).sum ≤
      ((sr2hpcRows E sub Fr lab τ).map (sr2hp2cMass E sub Fr lab τ c)).sum := by
  rw [← sr2h2mn_massV_sum]
  unfold sr2hp2cRowPcs
  rw [sr2h2lk_flatMap_sum]
  refine sr2h2lk_list_le _ _ _ fun v _ => ?_
  rw [List.map_map, sr2h2lk_range_sum]
  unfold sr2hp2cMassV
  exact sr2h2lk_mch_sum _ _ _ _ _

/-- **Piece masses by tuple**: at most twice the tuple mass. -/
theorem sr2h2lk_pm_tup (τ : ℕ) :
    ∑ cc ∈ range (2 * sr2hpcNCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ))),
        ∑ cr ∈ range (sr2hpcNCh (sr2hp2cRowPcs E sub Fr lab τ (cc / 2))
          (sr2hpcBR (sr2hpcParT E lab τ))), sr2h2lkPM E sub Fr lab τ cr cc ≤
      2 * sr2h2mnMass E sub Fr lab τ := by
  set K := sr2hpcNCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ))
  have h1 : ∀ cc, ∑ cr ∈ range (sr2hpcNCh (sr2hp2cRowPcs E sub Fr lab τ (cc / 2))
      (sr2hpcBR (sr2hpcParT E lab τ))), sr2h2lkPM E sub Fr lab τ cr cc ≤
      ((sr2hpcRows E sub Fr lab τ).map (sr2hp2cMass E sub Fr lab τ (cc / 2))).sum := by
    intro cc
    unfold sr2h2lkPM sr2hp2cRowsK
    rw [sr2h2mn_chunk_sum _ _ (sr2hpc_BR_pos _)]
    exact sr2h2lk_rowPcs_mass E sub Fr lab τ (cc / 2)
  have h2 : ∑ c ∈ range K, ((sr2hpcRows E sub Fr lab τ).map (sr2hp2cMass E sub Fr lab τ c)).sum ≤
      sr2h2mnMass E sub Fr lab τ := by
    rw [sr2h2mn_sum_comm]
    unfold sr2h2mnMass
    exact List.sum_le_sum fun x _ => sr2h2mn_mass_chunks E sub Fr lab τ x
  have h3 : ∀ K' : ℕ, ∑ cc ∈ range (2 * K'),
      ((sr2hpcRows E sub Fr lab τ).map (sr2hp2cMass E sub Fr lab τ (cc / 2))).sum =
      2 * ∑ c ∈ range K', ((sr2hpcRows E sub Fr lab τ).map (sr2hp2cMass E sub Fr lab τ c)).sum := by
    intro K'
    have := sr2h2mn_range_two (fun c =>
      (((sr2hpcRows E sub Fr lab τ).map (sr2hp2cMass E sub Fr lab τ c)).sum : ℝ)) K'
    exact_mod_cast this
  calc _ ≤ ∑ cc ∈ range (2 * K),
        ((sr2hpcRows E sub Fr lab τ).map (sr2hp2cMass E sub Fr lab τ (cc / 2))).sum :=
        sum_le_sum fun cc _ => h1 cc
    _ = _ := h3 K
    _ ≤ _ := Nat.mul_le_mul_left _ h2

end Key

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
# Hub redesign, root local steps: one merged piece (`ModSr2Hub2RootLocPc`)

Prefix `sr2h2lp`. For a canonical merged piece of a selection, with key `(τ, b, cr, cc)`,
`bR = bR(τ)`, `Q = n + q + 1` and `PM = sr2h2lkPM τ cr cc` (its layer masses):
* `pcNPre = PM`, `eOut ≤ PM`, `lOut ≤ R·I`, `R ≤ bR`, `J ≤ bC ≤ bR`, `I ≤ n`, `cand2 ≤ PM·n`;
* **`sr2h2lp_piece`**: `1 + locSteps + [tail]·1000(R+1)·Q ≤ 1000·(13·bR·Q + 2·PM + Iw + sols)`;
* `sr2h2lp_wt_one`: `wt2 ≥ 1` on non-tail pieces (`s_f ≤ w_f` on the family interval);
* `sr2h2lp_cand_tail`: on tail pieces `cand2/2^{wRed} ≤ PM·n/q` (full order).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2h2lp_toFinset_sum {α : Type*} [DecidableEq α] (l : List α) (f : α → ℕ) :
    ∑ x ∈ l.toFinset, f x ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem ha]; omega
    · rw [Finset.sum_insert ha]; omega

/-- The saving is at most the order on the family interval. -/
theorem sr2h2lp_sav_le_ord (f : Fin 6) {x : ℚ} (hx : srInFamInterval2 f x) :
    srFamSaving2 f x ≤ srFamOrder2 f x := by
  obtain ⟨h1, h2⟩ := hx
  unfold srFamSaving2 srFamOrder2
  fin_cases f <;>
    simp only [srFamAnchorL2, srFamAnchorR2, srFamAnchorW0_2, srFamAnchorW1_2, srFamAnchorD0_2,
      srFamAnchorD1_2, srFamStop2, srFamAnchorL2] at h1 h2 ⊢ <;>
    (rw [div_le_div_iff_of_pos_right (by norm_num)]; linarith)

section Gen

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)

theorem sr2h2lp_lay_LM (r' : Fin (G.pcs pc).rows.length) :
    ((G.pcLay pc r').map (sr2h2mdLM G pc)).sum = ∑ j' : Fin (G.pcs pc).cols.length,
      ((G.pcAct pc r' j').map fun x =>
        ((rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j')).card).sum := by
  symm
  simp only [Sr2hp2Geo.pcAct, sr2h2mn_filter_ite]
  rw [sr2h2mn_sum_comm]
  unfold sr2h2mdLM
  congr 1
  refine List.map_congr_left fun x _ => Finset.sum_congr rfl fun j' _ => ?_
  by_cases h : G.base.sub (G.pcJ pc j') = x.2.2 <;> simp [h]

theorem sr2h2lp_nPre_eq :
    G.pcNPre pc = ∑ r' : Fin (G.pcs pc).rows.length, ((G.pcLay pc r').map (sr2h2mdLM G pc)).sum := by
  unfold Sr2hp2Geo.pcNPre
  exact Finset.sum_congr rfl fun r' _ => (sr2h2lp_lay_LM G pc r').symm

theorem sr2h2lp_eOut_le : G.pcEOut pc ≤ G.pcNPre pc := by
  unfold Sr2hp2Geo.pcEOut Sr2hp2Geo.pcNPre Sr2hp2Geo.pcRowMass
  refine Finset.sum_le_sum fun r' _ => Finset.sum_le_sum fun j' _ => ?_
  unfold Sr2hp2Geo.pcE
  refine Finset.card_biUnion_le.trans ?_
  refine le_trans (Finset.sum_le_sum fun x _ => Finset.card_image_le) ?_
  exact sr2h2lp_toFinset_sum _ _

theorem sr2h2lp_lOut_le :
    G.pcLOut pc ≤ (G.pcs pc).rows.length * (G.pcs pc).slab.length := by
  unfold Sr2hp2Geo.pcLOut
  calc _ ≤ ∑ _r' : Fin (G.pcs pc).rows.length, ∑ _i' : Fin (G.pcs pc).slab.length, 1 :=
        Finset.sum_le_sum fun r' _ => Finset.sum_le_sum fun i' _ => by split_ifs <;> omega
    _ = _ := by simp

theorem sr2h2lp_cand_le :
    G.pcCand2 pc ≤ G.pcNPre pc * E.x.n := by
  rw [sr2h2lp_nPre_eq]
  exact sr2h2md_cand_le G pc

end Gen

/-- Pure arithmetic of the per-piece bound. -/
theorem sr2h2lp_arith {R J I eO lO nP W Iw sl n q bR PM T : ℝ} (hR : R ≤ bR) (hJ : J ≤ bR)
    (hI : I ≤ n) (_hR0 : 0 ≤ R) (hJ0 : 0 ≤ J) (hI0 : 0 ≤ I) (_hn0 : 0 ≤ n) (hq0 : 0 ≤ q)
    (hbR : 1 ≤ bR) (hJn : J ≤ n) (heO : eO ≤ PM) (hlO : lO ≤ R * I) (hnP : nP = PM)
    (hW : W ≤ 2 * q) (hT : T ≤ 1000 * (R + 1) * (n + q + 1)) :
    1 + 1000 * (R * J + R * I + J * I + eO + lO + nP + W + R + I + J + Iw + sl + n + 1) + T ≤
      1000 * (13 * bR * (n + q + 1) + 2 * PM + (Iw + sl)) := by
  set Q := n + q + 1
  have hQ1 : 1 ≤ Q := by simp only [Q]; linarith
  have a1 : R * J ≤ bR * Q := mul_le_mul hR (by simp only [Q]; linarith) hJ0 (by linarith)
  have a2 : R * I ≤ bR * Q := mul_le_mul hR (by simp only [Q]; linarith) hI0 (by linarith)
  have a3 : J * I ≤ bR * Q := mul_le_mul hJ (by simp only [Q]; linarith) hI0 (by linarith)
  have a4 : bR ≤ bR * Q := le_mul_of_one_le_right (by linarith) hQ1
  have a5 : Q ≤ bR * Q := le_mul_of_one_le_left (by linarith) hbR
  have a6 : (R + 1) * Q ≤ 2 * bR * Q := by nlinarith
  have hT' : T ≤ 1000 * (2 * bR * Q) := by
    calc T ≤ 1000 * (R + 1) * Q := hT
      _ = 1000 * ((R + 1) * Q) := by ring
      _ ≤ _ := by linarith
  simp only [Q] at *
  nlinarith

/-- **One merged piece** (geometry form). -/
theorem sr2h2lp_piece_gen {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools)
    (hq : E.x.q = 2 ^ E.w) (p : ℕ → Fin nPools) (Ad : Sr2hp2Addr E G) (pc : Fin G.nPc)
    (bR PM : ℕ) (hR : (G.pcs pc).rows.length ≤ bR) (hJ : (G.pcs pc).cols.length ≤ bR)
    (hI : (G.pcs pc).slab.length ≤ E.x.n) (hJn : (G.pcs pc).cols.length ≤ E.x.n) (hbR1 : 1 ≤ bR)
    (hPM : G.pcNPre pc = PM) (hs : (G.pcs pc).s = 1) :
    (1 : ℝ) + ((G.pcRec p Ad pc).locSteps : ℝ) +
        (if (G.pcRec p Ad pc).tail = true then
          (1000 * ((G.pcRec p Ad pc).R_rect + 1) * (E.x.n + E.x.q + 1) : ℝ) else 0) ≤
      1000 * (13 * (bR : ℝ) * (E.x.n + E.x.q + 1) + 2 * (PM : ℝ) +
        ((G.pcIw2 pc + G.pcSol2 pc : ℕ) : ℝ)) := by
  have heO := sr2h2lp_eOut_le G pc
  have hlO := sr2h2lp_lOut_le G pc
  have hW : 2 ^ ((G.pcs pc).wRed + (G.pcs pc).s) ≤ 2 * E.x.q := by
    rw [hs, pow_succ, hq, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (G.pcs pc).hwRed)
  have hloc : (((G.pcRec p Ad pc).locSteps : ℕ) : ℝ) = 1000 * (((G.pcs pc).rows.length : ℝ) *
      (G.pcs pc).cols.length + (G.pcs pc).rows.length * (G.pcs pc).slab.length +
      (G.pcs pc).cols.length * (G.pcs pc).slab.length + G.pcEOut pc + G.pcLOut pc + G.pcNPre pc +
      ((2 ^ ((G.pcs pc).wRed + (G.pcs pc).s) : ℕ) : ℝ) + (G.pcs pc).rows.length +
      (G.pcs pc).slab.length + (G.pcs pc).cols.length + G.pcIw2 pc + G.pcSol2 pc + E.x.n + 1) := by
    unfold Sr2HubPiece2.locSteps
    push_cast
    rfl
  rw [hloc]
  have hT : (if (G.pcRec p Ad pc).tail = true then
      (1000 * ((G.pcRec p Ad pc).R_rect + 1) * (E.x.n + E.x.q + 1) : ℝ) else 0) ≤
      1000 * (((G.pcs pc).rows.length : ℝ) + 1) * (E.x.n + E.x.q + 1) := by
    split_ifs
    · exact le_rfl
    · positivity
  have hPMr : ((G.pcNPre pc : ℕ) : ℝ) = (PM : ℝ) := by rw [hPM]
  have := sr2h2lp_arith (R := ((G.pcs pc).rows.length : ℝ)) (J := ((G.pcs pc).cols.length : ℝ))
    (I := ((G.pcs pc).slab.length : ℝ)) (n := (E.x.n : ℝ)) (q := (E.x.q : ℝ)) (bR := (bR : ℝ))
    (PM := (PM : ℝ)) (eO := (G.pcEOut pc : ℝ)) (lO := (G.pcLOut pc : ℝ)) (nP := (G.pcNPre pc : ℝ))
    (W := ((2 ^ ((G.pcs pc).wRed + (G.pcs pc).s) : ℕ) : ℝ))
    (Iw := (G.pcIw2 pc : ℝ)) (sl := (G.pcSol2 pc : ℝ))
    (by exact_mod_cast hR) (by exact_mod_cast hJ) (by exact_mod_cast hI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by exact_mod_cast hbR1) (by exact_mod_cast hJn)
    (by rw [← hPMr]; exact_mod_cast heO) (by exact_mod_cast hlO) hPMr
    (by exact_mod_cast hW) hT
  rw [Nat.cast_add]
  exact this

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M)

/-- The piece mass of a merged piece is its key's `PM`. -/
theorem sr2h2lp_nPre_PM {nPools : ℕ} (orig : Fin S.nSub → Fin nPools) (ξ : ℕ → ZMod (2 ^ E.w))
    (pc : Fin S.nPc2) :
    (S.geo2 orig ξ).pcNPre pc = sr2h2lkPM E S.sub S.Fr S.dat.lab (S.keys2.get pc).1.val
      (S.keys2.get pc).2.2.1 (S.keys2.get pc).2.2.2 := by
  set G := S.geo2 orig ξ
  set k := S.keys2.get pc
  set τ := k.1.val
  set c := k.2.2.2 / 2
  have hLM : ∀ x : (Fin E.x.n × Fin S.nSub) × (Fin E.x.n × Fin S.nSub),
      sr2h2mdLM G pc x = sr2hp2cMass E S.sub S.Fr S.dat.lab τ c x := by
    intro x
    refine Eq.trans ?_ (sr2h2mn_mass_eq E S.sub S.Fr S.dat.lab τ c x).symm
    unfold sr2h2mdLM Sr2hp2Geo.pcJ
    exact Fin.sum_univ_fun_getElem (sr2hp2cColCh E S.sub S.Fr S.dat.lab τ c) (fun j =>
      if S.sub j = x.2.2 then ((rootInstOfListInst E.x E.w).L x.2.1 j).card else 0)
  refine (sr2h2lp_nPre_eq G pc).trans ?_
  have e1 : ∀ r' : Fin (G.pcs pc).rows.length, ((G.pcLay pc r').map (sr2h2mdLM G pc)).sum =
      (((G.pcs pc).rows.get r').2.map (sr2hp2cMass E S.sub S.Fr S.dat.lab τ c)).sum := by
    intro r'
    unfold Sr2hp2Geo.pcLay
    exact congrArg List.sum (List.map_congr_left fun x _ => hLM x)
  rw [Finset.sum_congr rfl fun r' _ => e1 r']
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem (G.pcs pc).rows (fun r =>
    (r.2.map (sr2hp2cMass E S.sub S.Fr S.dat.lab τ c)).sum)

theorem sr2h2lp_R_le {nPools : ℕ} (orig : Fin S.nSub → Fin nPools) (ξ : ℕ → ZMod (2 ^ E.w))
    (pc : Fin S.nPc2) :
    ((S.geo2 orig ξ).pcs pc).rows.length ≤
      sr2hpcBR (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val) :=
  sr2hpc_ch_len _ _ _

theorem sr2h2lp_BC_le_BR (τ : ℕ) :
    sr2hpcBC (sr2hpcParT E S.dat.lab τ) ≤ sr2hpcBR (sr2hpcParT E S.dat.lab τ) := by
  unfold sr2hpcBC
  split_ifs with ht
  · unfold sr2hpcBR srExpSizeExact; exact Nat.one_le_two_pow
  · have hx : ¬ srTail2 < srExchRate (sr2hpcParT E S.dat.lab τ).N (sr2hpcParT E S.dat.lab τ).e :=
      fun h => ht ((sr2hpc_par_tail E _).2 h)
    have hx' : srExchRate (sr2hpcParT E S.dat.lab τ).N (sr2hpcParT E S.dat.lab τ).e ≤ 79 / 250 :=
      not_lt.1 hx
    unfold sr2hpcBR srExpSizeExact
    refine Nat.pow_le_pow_right (by norm_num) (srDyadicExpExact_mono _ ?_ ?_)
    · norm_num [srNu2]; linarith
    · linarith [show (0 : ℚ) ≤ srNu2 by norm_num [srNu2]]

theorem sr2h2lp_J_le {nPools : ℕ} (orig : Fin S.nSub → Fin nPools) (ξ : ℕ → ZMod (2 ^ E.w))
    (pc : Fin S.nPc2) :
    ((S.geo2 orig ξ).pcs pc).cols.length ≤
      sr2hpcBR (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val) :=
  (sr2hpc_ch_len _ _ _).trans (S.sr2h2lp_BC_le_BR _)

theorem sr2h2lp_I_le {nPools : ℕ} (orig : Fin S.nSub → Fin nPools) (ξ : ℕ → ZMod (2 ^ E.w))
    (pc : Fin S.nPc2) : ((S.geo2 orig ξ).pcs pc).slab.length ≤ E.x.n := by
  have := ((S.geo2 orig ξ).pcs pc).hslab.length_le_card
  simpa using this

/-- **One merged piece**: its count, local steps and tail probes. -/
theorem sr2h2lp_piece (hq : E.x.q = 2 ^ E.w) {nPools : ℕ} (orig : Fin S.nSub → Fin nPools)
    (p : ℕ → Fin nPools) (Ad : Sr2hp2Addr E (S.geo2 orig S.Fr.ξ)) (pc : Fin S.nPc2) :
    (1 : ℝ) + (((S.geo2 orig S.Fr.ξ).pcRec p Ad pc).locSteps : ℝ) +
        (if ((S.geo2 orig S.Fr.ξ).pcRec p Ad pc).tail = true then
          (1000 * (((S.geo2 orig S.Fr.ξ).pcRec p Ad pc).R_rect + 1) * (E.x.n + E.x.q + 1) : ℝ)
        else 0) ≤
      1000 * (13 * (sr2hpcBR (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val) : ℝ) *
          (E.x.n + E.x.q + 1) +
        2 * (sr2h2lkPM E S.sub S.Fr S.dat.lab (S.keys2.get pc).1.val
          (S.keys2.get pc).2.2.1 (S.keys2.get pc).2.2.2 : ℝ) +
        (((S.geo2 orig S.Fr.ξ).pcIw2 pc + (S.geo2 orig S.Fr.ξ).pcSol2 pc : ℕ) : ℝ)) := by
  have hJn : ((S.geo2 orig S.Fr.ξ).pcs pc).cols.length ≤ E.x.n := by
    have hnd : ((S.geo2 orig S.Fr.ξ).pcs pc).cols.Nodup :=
      sr2hpc_ch_nodup (sr2hpc_cols_nodup E S.sub S.Fr S.dat.lab _) _ _
    have := hnd.length_le_card
    simpa using this
  have hbR1 : 1 ≤ sr2hpcBR (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val) := by
    unfold sr2hpcBR srExpSizeExact; exact Nat.one_le_two_pow
  exact sr2h2lp_piece_gen (S.geo2 orig S.Fr.ξ) hq p Ad pc _ _ (S.sr2h2lp_R_le orig S.Fr.ξ pc)
    (S.sr2h2lp_J_le orig S.Fr.ξ pc) (S.sr2h2lp_I_le orig S.Fr.ξ pc) hJn hbR1
    (S.sr2h2lp_nPre_PM orig S.Fr.ξ pc) rfl

end Sr2hpySel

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
# Hub planner core, math: the address-free facts of one merged piece (`ModSr2Hub2PlanQCoreMathPc`)

Prefix `sr2h2qm`. For a canonical merged piece (key `(τ, b, cr, cc)`, parameters
`P = sr2hpcParT τ`, `N = sr2hpcN n`): `0 < J ≤ n`, `R ≤ bR ≤ N ≤ n`, `s = 1`, `N ≤ n`,
`J = 1` on tails, and the child size bounds `SrChildCallPre2` on non-tails (row mass
`≤ cap + bC ≤ 2·cap`, `sr2h2mr_mch_le`; slab half `≤ ⌈n/2⌉ ≤ 4·N^{1+J}`, `sr2hrj_half_le`;
`2^{wRed+1} ≤ 16·N^{w_f}`, `sr2hpc_par_pow`). **`sr2h2qm_pcOK`**: `Sr2h2qPcOK N0c` of every
piece once `2^{2·N0c} ≤ n`. No selection rule is needed.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Dyadic sizes -/

theorem sr2h2qm_dy_le (L : ℕ) {r : ℚ} (hr : r ≤ 1) : srDyadicExpExact L r ≤ L := by
  by_cases h0 : 0 ≤ r
  · have h := srDyadicExpExact_mono L h0 hr
    have e : srDyadicExpExact L 1 = L := by unfold srDyadicExpExact; simp
    omega
  · have hneg : r.num ≤ 0 := (Rat.num_neg.2 (lt_of_not_ge h0)).le
    unfold srDyadicExpExact
    rw [Int.toNat_eq_zero.2 hneg]
    simp

/-- `N = sr2hpcN n ≤ n` for `n > 0`. -/
theorem sr2h2qm_N_le {n : ℕ} (hn : 0 < n) : sr2hpcN n ≤ n := by
  unfold sr2hpcN
  refine le_trans (Nat.pow_le_pow_right (by norm_num) (show Nat.log2 n * 199401 / 200000 ≤ Nat.log2 n
    by omega)) ?_
  rw [Nat.log2_eq_log_two]
  exact Nat.pow_log_le_self 2 hn.ne'

/-- `srExpSizeExact N r ≤ N` for `r ≤ 1` and `N = sr2hpcN n`. -/
theorem sr2h2qm_size_le_N (n : ℕ) {r : ℚ} (hr : r ≤ 1) : srExpSizeExact (sr2hpcN n) r ≤ sr2hpcN n := by
  unfold srExpSizeExact
  have h := sr2h2qm_dy_le (Nat.log2 (sr2hpcN n)) hr
  have e : 2 ^ Nat.log2 (sr2hpcN n) = sr2hpcN n := by unfold sr2hpcN; rw [Nat.log2_two_pow]
  calc 2 ^ srDyadicExpExact (Nat.log2 (sr2hpcN n)) r ≤ 2 ^ Nat.log2 (sr2hpcN n) :=
        Nat.pow_le_pow_right (by norm_num) h
    _ = _ := e

/-- `N0c ≤ N` once `2^{2·N0c} ≤ n`. -/
theorem sr2h2qm_N0c_le {N0c n : ℕ} (hn : 2 ^ (2 * N0c) ≤ n) : N0c ≤ sr2hpcN n := by
  have hL : 2 * N0c ≤ Nat.log2 n := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by norm_num) hn
  unfold sr2hpcN
  have h1 : N0c ≤ Nat.log2 n * 199401 / 200000 := by omega
  exact h1.trans (Nat.lt_two_pow_self).le

/-! ## 2. Canonical pieces -/

section Canon

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

theorem sr2h2qm_cols_pos {k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ}
    (hk : k ∈ sr2hp2cKeys E sub Fr lab) : 0 < (sr2hp2cPiece E sub Fr lab k).cols.length := by
  have h := ((sr2h2y_mem_keys E sub Fr lab k).1 hk).1
  exact List.length_pos_of_ne_nil (sr2hpc_ch_ne_nil (sr2hpc_BC_pos _) (by omega))

theorem sr2h2qm_cols_le_n (k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ) :
    (sr2hp2cPiece E sub Fr lab k).cols.length ≤ E.x.n := by
  have := (sr2hpc_ch_nodup (sr2hpc_cols_nodup E sub Fr lab k.1)
    (sr2hpcBC (sr2hpcParT E lab k.1)) (k.2.2.2 / 2)).length_le_card
  simp only [Fintype.card_fin] at this
  exact this

theorem sr2h2qm_cols_le_bC (k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ) :
    (sr2hp2cPiece E sub Fr lab k).cols.length ≤ sr2hpcBC (sr2hpcParT E lab k.1) :=
  sr2hpc_ch_len _ _ _

theorem sr2h2qm_rows_le_bR (k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ) :
    (sr2hp2cPiece E sub Fr lab k).rows.length ≤ sr2hpcBR (sr2hpcParT E lab k.1) :=
  sr2hpc_ch_len _ _ _

theorem sr2h2qm_bR_le_N (τ : ℕ) : sr2hpcBR (sr2hpcParT E lab τ) ≤ sr2hpcN E.x.n := by
  unfold sr2hpcBR
  have hx := sr2hpc_x_nonneg (sr2hpcParT E lab τ).N (sr2hpcParT E lab τ).e
  exact sr2h2qm_size_le_N E.x.n (by linarith)

theorem sr2h2qm_tail_cols {k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ}
    (hk : k ∈ sr2hp2cKeys E sub Fr lab) (ht : (sr2hp2cPiece E sub Fr lab k).tail = true) :
    (sr2hp2cPiece E sub Fr lab k).cols.length = 1 := by
  have h1 := sr2h2qm_cols_pos E sub Fr lab hk
  have h2 := sr2h2qm_cols_le_bC E sub Fr lab k
  have ht' : (sr2hpcParT E lab k.1).tail = true := ht
  have e : sr2hpcBC (sr2hpcParT E lab k.1) = 1 := by unfold sr2hpcBC; rw [if_pos ht']
  omega

theorem sr2h2qm_slab_le (k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ) :
    (sr2hp2cPiece E sub Fr lab k).slab.length ≤ 4 * srExpSizeExact (sr2hpcN E.x.n) (1 + srJ2) :=
  (sr2hpc_slabH_len E sub Fr lab k.1 (k.2.2.2 % 2)).trans (sr2hrj_half_le E.x.n)

/-- A packed row is a block with one of its mass chunks. -/
theorem sr2h2qm_row_mem {τ c : ℕ}
    {row : Fin E.x.n × List ((Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub))}
    (h : row ∈ sr2hp2cRowPcs E sub Fr lab τ c) :
    ∃ v cl, row = (v, sr2hp2cLayCh E sub Fr lab τ c v cl) := by
  unfold sr2hp2cRowPcs at h
  obtain ⟨v, -, h⟩ := List.mem_flatMap.1 h
  obtain ⟨cl, -, rfl⟩ := List.mem_map.1 h
  exact ⟨v, cl, rfl⟩

/-- A layer's mass is at most the column chunk size `bC`. -/
theorem sr2h2qm_mass_le (τ c : ℕ) (x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) :
    sr2hp2cMass E sub Fr lab τ c x ≤ sr2hpcBC (sr2hpcParT E lab τ) := by
  unfold sr2hp2cMass
  refine (sr2hrj_sum_le_len _ _ fun j => sr2hrj_L_card E _ _).trans ?_
  exact (List.length_filter_le _ _).trans (sr2hpc_ch_len _ _ _)

/-- **Row mass of a packed row** `≤ cap + bC`. -/
theorem sr2h2qm_row_mass {τ c : ℕ}
    {row : Fin E.x.n × List ((Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub))}
    (h : row ∈ sr2hp2cRowPcs E sub Fr lab τ c) :
    (row.2.map (sr2hp2cMass E sub Fr lab τ c)).sum ≤
      sr2hp2cCap E (sr2hpcParT E lab τ) + sr2hpcBC (sr2hpcParT E lab τ) := by
  obtain ⟨v, cl, rfl⟩ := sr2h2qm_row_mem E sub Fr lab h
  unfold sr2hp2cLayCh
  exact sr2h2mr_mch_le _ _ cl _ (sr2h2mn_cap_pos E _) _
    fun y _ => sr2h2qm_mass_le E sub Fr lab τ c y

/-- On non-tails, `bC ≤ cap`. -/
theorem sr2h2qm_bC_le_cap (τ : ℕ) (ht : (sr2hpcParT E lab τ).tail = false) :
    sr2hpcBC (sr2hpcParT E lab τ) ≤ sr2hp2cCap E (sr2hpcParT E lab τ) := by
  unfold sr2hpcBC sr2hp2cCap
  rw [if_neg (by simp [ht])]
  have hx : ¬ srTail2 < srExchRate (sr2hpcParT E lab τ).N (sr2hpcParT E lab τ).e :=
    fun h => by have := (sr2hpc_par_tail E _).2 h; rw [ht] at this; exact Bool.false_ne_true this
  have hx' : srExchRate (sr2hpcParT E lab τ).N (sr2hpcParT E lab τ).e ≤ 79 / 250 := not_lt.1 hx
  have hx0 := sr2hpc_x_nonneg (sr2hpcParT E lab τ).N (sr2hpcParT E lab τ).e
  unfold srExpSizeExact
  refine Nat.pow_le_pow_right (by norm_num) (srDyadicExpExact_mono _ ?_ ?_)
  · norm_num [srNu2]; linarith
  · linarith

end Canon

/-! ## 3. Merged pieces of a selection -/

theorem sr2h2qm_rowMass_le {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)
    (r' : Fin (G.pcs pc).rows.length) :
    G.pcRowMass pc r' ≤ ((G.pcLay pc r').map (sr2h2mdLM G pc)).sum := by
  rw [sr2h2lp_lay_LM]
  unfold Sr2hp2Geo.pcRowMass
  refine Finset.sum_le_sum fun j' _ => ?_
  unfold Sr2hp2Geo.pcE
  refine Finset.card_biUnion_le.trans ?_
  refine le_trans (Finset.sum_le_sum fun x _ => Finset.card_image_le) ?_
  exact sr2h2lp_toFinset_sum _ _

theorem sr2h2qm_rowE_le {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)
    (r' : Fin (G.pcs pc).rows.length) : G.pcRowE pc r' ≤ (G.pcs pc).slab.length := by
  unfold Sr2hp2Geo.pcRowE
  calc _ ≤ ∑ _i' : Fin (G.pcs pc).slab.length, 1 :=
        Finset.sum_le_sum fun i' _ => sr2hrj_E_card E _ _
    _ = _ := by simp

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M) {nPools : ℕ}
  (orig : Fin S.nSub → Fin nPools) (ξ : ℕ → ZMod (2 ^ E.w))

theorem sr2h2qm_LM_eq (pc : Fin S.nPc2) (x : (Fin E.x.n × Fin S.nSub) × (Fin E.x.n × Fin S.nSub)) :
    sr2h2mdLM (S.geo2 orig ξ) pc x = sr2hp2cMass E S.sub S.Fr S.dat.lab (S.keys2.get pc).1.val
      ((S.keys2.get pc).2.2.2 / 2) x := by
  refine Eq.trans ?_ (sr2h2mn_mass_eq E S.sub S.Fr S.dat.lab _ _ x).symm
  unfold sr2h2mdLM Sr2hp2Geo.pcJ
  exact Fin.sum_univ_fun_getElem (sr2hp2cColCh E S.sub S.Fr S.dat.lab (S.keys2.get pc).1.val
    ((S.keys2.get pc).2.2.2 / 2)) (fun j =>
      if S.sub j = x.2.2 then ((rootInstOfListInst E.x E.w).L x.2.1 j).card else 0)

/-- **Child `capA`** of a non-tail merged piece: `≤ 2·cap`. -/
theorem sr2h2qm_capA (pc : Fin S.nPc2)
    (ht : (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val).tail = false) :
    ((S.geo2 orig ξ).pcChild pc).capA ≤
      4 * srExpSizeExact (sr2hpcN E.x.n) (1 - srNu2) := by
  show Finset.univ.sup ((S.geo2 orig ξ).pcRowMass pc) ≤ _
  refine Finset.sup_le fun r' _ => (sr2h2qm_rowMass_le (S.geo2 orig ξ) pc r').trans ?_
  have hmem : ((S.geo2 orig ξ).pcs pc).rows.get r' ∈ sr2hp2cRowPcs E S.sub S.Fr S.dat.lab
      (S.keys2.get pc).1.val ((S.keys2.get pc).2.2.2 / 2) :=
    sr2h2y_piece_rows_sub E S.sub S.Fr S.dat.lab _ (List.get_mem _ _)
  have h1 := sr2h2qm_row_mass E S.sub S.Fr S.dat.lab hmem
  have h2 := sr2h2qm_bC_le_cap E S.dat.lab _ ht
  have e : (((S.geo2 orig ξ).pcLay pc r').map (sr2h2mdLM (S.geo2 orig ξ) pc)).sum =
      ((((S.geo2 orig ξ).pcs pc).rows.get r').2.map (sr2hp2cMass E S.sub S.Fr S.dat.lab
        (S.keys2.get pc).1.val ((S.keys2.get pc).2.2.2 / 2))).sum :=
    congrArg List.sum (List.map_congr_left fun x _ => S.sr2h2qm_LM_eq orig ξ pc x)
  rw [e]
  have e2 : sr2hp2cCap E (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val) =
      srExpSizeExact (sr2hpcN E.x.n) (1 - srNu2) := rfl
  omega

/-- **`Sr2h2qPcOK` of every merged piece** (`2^{2·N0c} ≤ n`). -/
theorem sr2h2qm_pcOK {N0c : ℕ} (hn : 2 ^ (2 * N0c) ≤ E.x.n) (pc : Fin (S.geo2 orig ξ).nPc) :
    Sr2h2qPcOK N0c (S.geo2 orig ξ) pc := by
  have hk : S.keys2.get pc ∈ sr2hp2cKeys E S.sub S.Fr S.dat.lab := List.get_mem _ _
  have hR : ((S.geo2 orig ξ).pcs pc).rows.length ≤ sr2hpcN E.x.n :=
    (sr2h2qm_rows_le_bR E S.sub S.Fr S.dat.lab _).trans (sr2h2qm_bR_le_N E S.dat.lab _)
  have hNn := sr2h2qm_N_le S.hn
  refine ⟨sr2h2qm_cols_pos E S.sub S.Fr S.dat.lab hk, sr2h2qm_cols_le_n E S.sub S.Fr S.dat.lab _,
    ?_, rfl, hNn, sr2h2qm_tail_cols E S.sub S.Fr S.dat.lab hk, fun ht => ?_⟩
  · exact (hR.trans hNn).trans (Nat.le_mul_self _)
  have ht' : (sr2hpcPar E (S.dat.lab.sig (S.keys2.get pc).1.val)).tail = false := ht
  refine ⟨sr2h2qm_N0c_le hn, ?_⟩
  unfold SrChildCallPre2
  refine ⟨(sr2hpc_par_F E _ ht').2.2.1, ?_, ?_, ?_, ?_, ?_, sr2hpc_par_pow E _ ht'⟩
  · exact (sr2h2qm_rows_le_bR E S.sub S.Fr S.dat.lab _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  · have h := sr2h2qm_cols_le_bC E S.sub S.Fr S.dat.lab (S.keys2.get pc)
    have e : sr2hpcBC (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val) =
        srExpSizeExact (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val).N
          (1 - srNu2 - srExchRate (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val).N
            (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val).e) := by
      unfold sr2hpcBC; rw [if_neg (by simp [ht'])]
    rw [e] at h
    exact h.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  · exact sr2h2qm_slab_le E S.sub S.Fr S.dat.lab _
  · exact S.sr2h2qm_capA orig ξ pc ht'
  · show Finset.univ.sup ((S.geo2 orig ξ).pcRowE pc) ≤ _
    exact Finset.sup_le fun r' _ => (sr2h2qm_rowE_le (S.geo2 orig ξ) pc r').trans
      (sr2h2qm_slab_le E S.sub S.Fr S.dat.lab _)

end Sr2hpySel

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
# Hub planner core, math: slot counts of the debits (`ModSr2Hub2PlanQCoreMathW`)

Prefix `sr2h2qw`. Per slot `q = (r, a)`:
* `sr2h2qw_val`: a sum of unit incidences `(1, g x)` at `f x` has, at `q`, the count and the name
  sum of the incidences at `q`;
* **`sr2h2qw_deb_count`**: the debits of a merged piece at one slot number at most
  `Σ_{r', j'} c r' j'` for any bound `c` of the preimage sizes: the slot fixes the read, the read
  fixes the slab index (`hiMap`), `|L| ≤ 1` fixes `l` and then `d`;
* `sr2h2qw_pcRec_count`: for the plan pieces, `c` = installed records, so the bound is `pcNPre`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Values of incidence multisets -/

theorem sr2h2qw_countP_bind {α β : Type*} (s : Multiset α) (f : α → Multiset β) (P : β → Prop)
    [DecidablePred P] :
    Multiset.countP P (s.bind f) = (s.map fun a => Multiset.countP P (f a)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-- The value at `q` of unit incidences `(1, g x)` at slots `f x`. -/
theorem sr2h2qw_val {X : Type*} {K : ℕ} (m : Multiset X) (f : X → Fin K) (g : X → ℕ) (q : Fin K) :
    (m.map fun x => Pi.single (M := fun _ : Fin K => ℤ × ℤ) (f x) ((1 : ℤ), (g x : ℤ))).sum q =
      ((Multiset.countP (fun x => f x = q) m : ℤ),
        (((m.filter fun x => f x = q).map g).sum : ℤ)) := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp; rfl
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih]
    by_cases h : f a = q
    · rw [h, Pi.single_eq_same]
      ext <;> simp [h]; ring
    · rw [Pi.single_eq_of_ne' h]
      simp [h]

/-- A name sum of names `< n` is at most `n` times the count. -/
theorem sr2h2qw_sum_le {X : Type*} (m : Multiset X) (g : X → ℕ) (n : ℕ) (hg : ∀ x ∈ m, g x < n) :
    (m.map g).sum ≤ Multiset.card m * n := by
  have := Multiset.sum_le_card_nsmul (m.map g) n (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy; exact (hg x hx).le)
  simpa using this

/-! ## 2. Debits of one merged piece at one slot -/

theorem sr2h2qw_slot_read {E : Sr2PlanEnv} {nPools : ℕ} {r : Fin E.R} {a : Fin nPools}
    {q : Fin (E.R * nPools)} (h : sr2hbSlot E nPools r a = q) : r.val = q.val / nPools := by
  have hpos : 0 < nPools := a.pos
  rw [← h]
  show r.val = (r.val * nPools + a.val) / nPools
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt a.isLt, zero_add]

section Deb

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools}

/-- **Debits of a piece at one slot.** -/
theorem sr2h2qw_deb_count (pc : Sr2HubPiece2 E nPools p)
    (hL1 : ∀ r' i', (pc.child.L r' i').card ≤ 1) (c : Fin pc.R_rect → Fin pc.J_rect → ℕ)
    (hc : ∀ r' j' d, Multiset.card (pc.pre r' j' d) ≤ c r' j') (q : Fin (E.R * nPools)) :
    Multiset.countP (fun e => e.1 = q) pc.deb ≤ ∑ r', ∑ j', c r' j' := by
  classical
  unfold Sr2HubPiece2.deb
  rw [sr2h2qw_countP_bind]
  set A := ((srListSolsMasked pc.child pc.childMask) ×ˢ (Finset.univ : Finset (Fin E.R))).filter
    fun sr => E.readBlk sr.2 = pc.vRMap sr.1.v ∧ E.readI sr.2 = pc.iMap sr.1.j with hA
  have hterm : ∀ sr ∈ A, Multiset.countP (fun e => e.1 = q)
      ((pc.pre sr.1.v sr.1.i sr.1.d).map fun a => (sr2hbSlot E nPools sr.2 a, (pc.jMap sr.1.i).val)) ≤
      if sr.2.val = q.val / nPools then c sr.1.v sr.1.i else 0 := by
    intro sr _
    rw [Multiset.countP_map]
    split_ifs with hQ
    · exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (hc _ _ _)
    · refine le_of_eq (Multiset.card_eq_zero.2 (Multiset.filter_eq_nil.2 fun a _ ha => hQ ?_))
      exact sr2h2qw_slot_read ha
  have h1 : (A.val.map fun sr => Multiset.countP (fun e => e.1 = q)
      ((pc.pre sr.1.v sr.1.i sr.1.d).map fun a =>
        (sr2hbSlot E nPools sr.2 a, (pc.jMap sr.1.i).val))).sum ≤
      ∑ sr ∈ A.filter (fun sr => sr.2.val = q.val / nPools), c sr.1.v sr.1.i := by
    rw [Finset.sum_filter]
    exact Finset.sum_le_sum hterm
  refine h1.trans ?_
  have hinj : Set.InjOn (fun sr : SrSol pc.R_rect pc.J_rect pc.I_slab E.w × Fin E.R =>
      (sr.1.v, sr.1.i)) ↑(A.filter fun sr => sr.2.val = q.val / nPools) := by
    rintro ⟨s, r⟩ hs ⟨s', r'⟩ hs' he
    rw [Finset.mem_coe, Finset.mem_filter, hA, Finset.mem_filter, Finset.mem_product] at hs hs'
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨⟨hs1, -⟩, hb, hi⟩, hr⟩ := hs
    obtain ⟨⟨⟨hs1', -⟩, hb', hi'⟩, hr'⟩ := hs'
    dsimp only at hs1 hb hi hr hs1' hb' hi' hr'
    have err : r = r' := Fin.ext (hr.trans hr'.symm)
    subst err
    have hj : s.j = s'.j := pc.hiMap (hi.symm.trans hi')
    rw [mem_srListSolsMasked] at hs1 hs1'
    obtain ⟨-, -, hl, hsum⟩ := hs1
    obtain ⟨-, -, hl', hsum'⟩ := hs1'
    rw [he.1, hj] at hl
    have hll : s.l = s'.l := Finset.card_le_one.1 (hL1 _ _) _ hl _ hl'
    rw [he.2, hj, hll] at hsum
    have hdd : s.d = s'.d := by
      have := hsum.trans hsum'.symm
      exact add_right_cancel this
    obtain ⟨v, i, d, j, l⟩ := s
    obtain ⟨v', i', d', j', l'⟩ := s'
    simp only at he hj hll hdd
    obtain ⟨rfl, rfl⟩ := he
    subst hj hll hdd
    rfl
  rw [← Finset.sum_image (f := fun y : Fin pc.R_rect × Fin pc.J_rect => c y.1 y.2) hinj]
  refine (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans ?_
  exact (Fintype.sum_prod_type _).le

/-- Every debit name is a name. -/
theorem sr2h2qw_deb_name (pc : Sr2HubPiece2 E nPools p) :
    ∀ e ∈ pc.deb, e.2 < E.x.n := by
  intro e he
  unfold Sr2HubPiece2.deb at he
  obtain ⟨sr, -, he⟩ := Multiset.mem_bind.1 he
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 he
  exact (pc.jMap sr.1.i).isLt

end Deb

/-! ## 3. Plan pieces -/

namespace Sr2hp2Geo

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools)

theorem sr2h2qw_pre_card (pc : Fin G.nPc) (r' : Fin (G.pcs pc).rows.length)
    (j' : Fin (G.pcs pc).cols.length) (d : ZMod (2 ^ E.w)) :
    Multiset.card (G.pcPre pc r' j' d) ≤
      ((G.pcAct pc r' j').map fun x =>
        ((rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j')).card).sum := by
  unfold Sr2hp2Geo.pcPre
  rw [Multiset.card_bind]
  rw [show (((G.pcAct pc r' j').map fun x =>
      ((rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j')).card).sum) =
      (((G.pcAct pc r' j' : List G.Lay) : Multiset G.Lay).map fun x =>
        ((rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j')).card).sum by
    rw [Multiset.map_coe, Multiset.sum_coe]]
  refine Multiset.sum_map_le_sum_map _ _ fun x _ => ?_
  simp only [Function.comp, Multiset.card_map, Finset.card_val]
  exact Finset.card_filter_le _ _

/-- **Debits of a plan piece at one slot** `≤ pcNPre`. -/
theorem sr2h2qw_pcRec_count (p : ℕ → Fin nPools) (Ad : Sr2hp2Addr E G) (pc : Fin G.nPc)
    (q : Fin (E.R * nPools)) :
    Multiset.countP (fun e => e.1 = q) (G.pcRec p Ad pc).deb ≤ G.pcNPre pc := by
  have h := sr2h2qw_deb_count (G.pcRec p Ad pc) (fun r' i' => sr2hrj_E_card E _ _)
    (fun (r' : Fin (G.pcs pc).rows.length) (j' : Fin (G.pcs pc).cols.length) =>
      ((G.pcAct pc r' j').map fun x : G.Lay =>
        ((rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j')).card).sum)
    (fun r' j' d => G.sr2h2qw_pre_card pc r' j' d) q
  exact h

end Sr2hp2Geo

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
# Hub redesign planner: the piece count from the local-steps bound (`ModSr2Hub2PlanRCnt`)

Prefix `sr2h2r`. `Placed.nPieces_le : nPieces ≤ n²` (the descriptor region is `96·n²` words)
for any merged layout whose local steps satisfy the `Loc` clause of `DebCert` (and so for the
canonical merged pieces, by `Sr2hrb2Loc`): every piece has `locSteps ≥ 1000·(n + 1)`, and
`(log₂ n + 1)^k · n^{bill + δ₂} < 1000·n²·(n + 1)` for large `n` since `bill + δ₂ < 3`.
-/

namespace APSPResearch.Modular.SharedRows

/-- `bill + δ₂ < 2.9`. -/
theorem sr2h2r_exp_lt : ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) < 2.9 := by
  have : (srPrimaryBill2 + sr2hb2Delta : ℚ) < 29 / 10 := by
    unfold srPrimaryBill2 sr2hb2Delta; norm_num
  have h := (Rat.cast_lt (K := ℝ)).2 this
  rw [show ((29 / 10 : ℚ) : ℝ) = 2.9 by norm_num] at h
  exact h

/-- **Counting lemma**: for every `k` there is `N1` such that, for `n ≥ N1`, any `m` with
`m · 1000(n + 1) ≤ (log₂ n + 1)^k · n^{bill + δ₂}` has `m ≤ n²`. -/
theorem sr2h2r_count (k : ℕ) : ∃ N1 : ℕ, ∀ n m : ℕ, N1 ≤ n →
    (m : ℝ) * (1000 * ((n : ℝ) + 1)) ≤
      ((Nat.log2 n + 1 : ℕ) : ℝ) ^ k * (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) →
    m ≤ n * n := by
  obtain ⟨C, hC0, hC⟩ := sr_polylog_le_rpow k (show (0 : ℝ) < 0.05 by norm_num)
  -- choose `N1` with `C ≤ N1^{0.05}`
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℕ, C ≤ (N1 : ℝ) ^ (0.05 : ℝ) := by
    have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (0.05 : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop C)
    exact ⟨N, hN N le_rfl⟩
  refine ⟨max N1 1, fun n m hn hmain => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  set e : ℝ := ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) with he
  have he3 : e + 0.05 + 0.05 ≤ 3 := by have := sr2h2r_exp_lt; rw [← he] at this; linarith
  -- `C ≤ n^{0.05}`
  have hCn : C ≤ (n : ℝ) ^ (0.05 : ℝ) := by
    refine le_trans hN1 (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by norm_num))
    exact_mod_cast le_trans (le_max_left _ _) hn
  have hpl := hC n hn1
  have hne : (0 : ℝ) ≤ (n : ℝ) ^ e := Real.rpow_nonneg hn0.le _
  -- RHS ≤ n^3
  have hR : ((Nat.log2 n + 1 : ℕ) : ℝ) ^ k * (n : ℝ) ^ e ≤ (n : ℝ) ^ (3 : ℝ) := by
    calc ((Nat.log2 n + 1 : ℕ) : ℝ) ^ k * (n : ℝ) ^ e
        ≤ (C * (n : ℝ) ^ (0.05 : ℝ)) * (n : ℝ) ^ e := mul_le_mul_of_nonneg_right hpl hne
      _ ≤ ((n : ℝ) ^ (0.05 : ℝ) * (n : ℝ) ^ (0.05 : ℝ)) * (n : ℝ) ^ e := by
          refine mul_le_mul_of_nonneg_right ?_ hne
          exact mul_le_mul_of_nonneg_right hCn (Real.rpow_nonneg hn0.le _)
      _ = (n : ℝ) ^ (e + 0.05 + 0.05) := by
          rw [Real.rpow_add hn0, Real.rpow_add hn0]; ring
      _ ≤ (n : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hnR he3
  have h3 : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) * n * n := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  by_contra hlt
  push Not at hlt
  have hm : ((n * n + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hlt
  push_cast at hm
  have : ((n : ℝ) * n + 1) * (1000 * ((n : ℝ) + 1)) ≤ (n : ℝ) * n * n := by
    calc ((n : ℝ) * n + 1) * (1000 * ((n : ℝ) + 1))
        ≤ (m : ℝ) * (1000 * ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ ≤ _ := hmain.trans (hR.trans h3.le)
  nlinarith [this, hn0]

/-- Every merged piece has `locSteps ≥ 1000·(n + 1)`. -/
theorem sr2h2r_locSteps_ge {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools}
    (pc : Sr2HubPiece2 E nPools p) : 1000 * (E.x.n + 1) ≤ pc.locSteps := by
  unfold Sr2HubPiece2.locSteps
  exact Nat.mul_le_mul_left 1000 (Nat.add_le_add_right (Nat.le_add_left _ _) 1)

/-- **`Placed.nPieces_le` from the `Loc` clause**: for every `k` there is `N1` such that a merged
layout over `n ≥ N1` roots whose piece count plus local steps plus tail probes is at most
`(log₂ n + 1)^k · n^{bill + δ₂}` has at most `n²` pieces. -/
theorem sr2h2r_nPieces_le (k : ℕ) : ∃ N1 : ℕ, ∀ (E : Sr2PlanEnv) (nPools : ℕ)
    (p : ℕ → Fin nPools) (L : Sr2HubLayout2 E nPools p), N1 ≤ E.x.n →
    ((L.nPieces : ℝ) + ∑ pc, ((L.pieces pc).locSteps : ℝ) +
        ∑ pc ∈ Finset.univ.filter (fun pc => (L.pieces pc).tail = true),
          (1000 * ((L.pieces pc).R_rect + 1) * (E.x.n + E.x.q + 1) : ℝ)) ≤
      ((Nat.log2 E.x.n + 1 : ℕ) : ℝ) ^ k * (E.x.n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) →
    L.nPieces ≤ E.x.n * E.x.n := by
  obtain ⟨N1, hN1⟩ := sr2h2r_count k
  refine ⟨N1, fun E nPools p L hn hloc => hN1 E.x.n L.nPieces hn (le_trans ?_ hloc)⟩
  have h1 : (L.nPieces : ℝ) * (1000 * ((E.x.n : ℝ) + 1)) ≤ ∑ pc, ((L.pieces pc).locSteps : ℝ) := by
    calc (L.nPieces : ℝ) * (1000 * ((E.x.n : ℝ) + 1))
        = ∑ _pc : Fin L.nPieces, (1000 * ((E.x.n : ℝ) + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun pc _ => by
          have := sr2h2r_locSteps_ge (L.pieces pc)
          exact_mod_cast this
  have h2 : (0 : ℝ) ≤ ∑ pc ∈ Finset.univ.filter (fun pc => (L.pieces pc).tail = true),
      (1000 * ((L.pieces pc).R_rect + 1) * (E.x.n + E.x.q + 1) : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have h3 : (0 : ℝ) ≤ L.nPieces := Nat.cast_nonneg _
  linarith

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, math (`ModSr2Hub2PlanQCoreMath`)

Prefix `sr2h2qa`. **`sr2h2qc_math_done : type_of% @sr2h2qc_math`.**
* `nOuter ≤ n²`: `BinScale` (`sr2hrn_binScale_done`) gives `nOuter ≤ (log₂ n + 1)^k·n^{b + ε}`
  with `b < 1/2`, and `(log₂ n + 1)^k ≤ n` for large `n` (`sr2h2qa_polylog`);
* `Sr2h2qPcOK`: `sr2h2qm_pcOK` (ModSr2Hub2PlanQCoreMathPc);
* `Sr2h2qWords`: per slot, the own incidences number `≤ R·n ≤ n³` (names `< n`) and the foreign
  ones `≤ Σ_pc pcNPre ≤ n²·2n²` (`sr2h2qw_pcRec_count`), so every word is `≤ n⁶ ≤ word`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Arithmetic -/

/-- `(log₂ n + 1)^k ≤ n` for large `n`. -/
theorem sr2h2qa_polylog (k : ℕ) : ∃ N : ℕ, ∀ n, N ≤ n → (Nat.log2 n + 1) ^ k ≤ n := by
  obtain ⟨C, _, hC⟩ := sr_polylog_le_rpow k (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, C ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop C)
    exact ⟨N, hN N le_rfl⟩
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hCn : C ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
    hN.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast le_trans (le_max_left _ _) hn)
      (by norm_num))
  have h1 := hC n hn1
  have h2 : (((Nat.log2 n + 1 : ℕ) : ℝ) ^ k) ≤ (n : ℝ) := by
    calc _ ≤ C * (n : ℝ) ^ (1 / 2 : ℝ) := h1
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hCn (Real.rpow_nonneg hn0.le _)
      _ = (n : ℝ) := by
          rw [← Real.rpow_add hn0]; norm_num
  exact_mod_cast h2

/-- `srExpSizeExact n r ≤ n` for `r ≤ 1`, `n > 0`. -/
theorem sr2h2qa_size_le {n : ℕ} (hn : 0 < n) {r : ℚ} (hr : r ≤ 1) : srExpSizeExact n r ≤ n := by
  unfold srExpSizeExact
  refine le_trans (Nat.pow_le_pow_right (by norm_num) (sr2h2qm_dy_le _ hr)) ?_
  rw [Nat.log2_eq_log_two]
  exact Nat.pow_log_le_self 2 hn.ne'

/-- The bin exponent is below `1`. -/
theorem sr2h2qa_b_le : sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ≤ 1 := by
  have h1 := sr2hrnn_X_ge
  have h2 : srPrimaryBill2 + sr2hb2Delta < 29 / 10 := by
    unfold srPrimaryBill2 sr2hb2Delta; norm_num
  have h3 : (0 : ℚ) ≤ sr2hb2Delta := by unfold sr2hb2Delta; norm_num
  linarith

/-- The word arithmetic at `n ≥ 4`. -/
theorem sr2h2qa_arith {n a b A B : ℕ} (hn : 4 ≤ n) (ha : a ≤ n ^ 3) (hb : b ≤ 2 * n ^ 4)
    (hA : A ≤ n ^ 4) (hB : B ≤ 2 * n ^ 5) :
    a ≤ n ^ 6 ∧ A ≤ n ^ 6 ∧ B ≤ n ^ 6 ∧ a + b ≤ n ^ 6 ∧ A + B ≤ n ^ 6 ∧ B + b ≤ n ^ 6 := by
  have k3 : n ^ 3 * 4 ≤ n ^ 4 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hn
  have k4 : n ^ 4 * 4 ≤ n ^ 5 := by rw [pow_succ n 4]; exact Nat.mul_le_mul_left _ hn
  have k5 : n ^ 5 * 4 ≤ n ^ 6 := by rw [pow_succ n 5]; exact Nat.mul_le_mul_left _ hn
  generalize n ^ 3 = x3 at *
  generalize n ^ 4 = x4 at *
  generalize n ^ 5 = x5 at *
  generalize n ^ 6 = x6 at *
  omega

/-! ## 2. Words of a layout -/

section Words

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools}

theorem sr2h2qa_sols_card (r : Fin E.R) : (sr2plSols E r).card ≤ E.x.n := by
  unfold sr2plSols srInstSolSetMasked
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  simp

theorem sr2h2qa_own_card : Multiset.card (sr2hbOwn E) ≤ E.R * E.x.n := by
  unfold sr2hbOwn
  rw [Multiset.card_bind]
  have := Multiset.sum_le_card_nsmul
    (((Finset.univ : Finset (Fin E.R)).val).map
      (Multiset.card ∘ fun r => (sr2plSols E r).val.map fun j => (r, j))) E.x.n (fun y hy => by
        obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hy
        simp only [Function.comp, Multiset.card_map, Finset.card_val]
        exact sr2h2qa_sols_card r)
  simpa using this

theorem sr2h2qa_own_name : ∀ rj ∈ sr2hbOwn E, rj.2 < E.x.n := by
  intro rj h
  unfold sr2hbOwn at h
  obtain ⟨r, -, h⟩ := Multiset.mem_bind.1 h
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 h
  unfold sr2plSols srInstSolSetMasked at hj
  rw [Finset.mem_val] at hj
  obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hj
  exact j'.isLt

/-- **The word clauses** from per-slot foreign counts `≤ 2n⁴` with names `< n`. -/
theorem sr2h2qa_words (L : Sr2HubLayout2 E nPools p) (hn : 4 ≤ E.x.n) (hRn : E.R ≤ E.x.n * E.x.n)
    (hw : (E.x.n : ℤ) ^ 6 ≤ E.lim.word)
    (hfc : ∀ q, Multiset.countP (fun e => e.1 = q) L.fgn ≤ 2 * E.x.n ^ 4)
    (hfn : ∀ e ∈ L.fgn, e.2 < E.x.n) : Sr2h2qWords L := by
  classical
  set n := E.x.n
  -- own values
  have hown : ∀ q, sr2hbRawVal E nPools p (sr2hbOwn E) q =
      ((Multiset.countP (fun rj : Fin E.R × ℕ => sr2hbSlot E nPools rj.1 (p rj.2) = q)
          (sr2hbOwn E) : ℤ),
        (Nat.cast (R := ℤ) (((sr2hbOwn E).filter fun rj : Fin E.R × ℕ =>
          sr2hbSlot E nPools rj.1 (p rj.2) = q).map fun rj => rj.2).sum)) := fun q => by
    unfold sr2hbRawVal; exact sr2h2qw_val (sr2hbOwn E) (fun rj => sr2hbSlot E nPools rj.1 (p rj.2)) (fun rj => rj.2) q
  have hfgn : ∀ q, sr2hbSlotVal E nPools L.fgn q =
      ((Multiset.countP (fun e : Fin (E.R * nPools) × ℕ => e.1 = q) L.fgn : ℤ),
        (Nat.cast (R := ℤ) ((L.fgn.filter fun e : Fin (E.R * nPools) × ℕ => e.1 = q).map
          fun e => e.2).sum)) :=
    fun q => by unfold sr2hbSlotVal; exact sr2h2qw_val L.fgn (fun e => e.1) (fun e => e.2) q
  have hoc : Multiset.card (sr2hbOwn E) ≤ n ^ 3 := by
    have := sr2h2qa_own_card (E := E)
    have : E.R * n ≤ n * n * n := Nat.mul_le_mul_right _ hRn
    calc _ ≤ E.R * n := sr2h2qa_own_card
      _ ≤ n * n * n := this
      _ = n ^ 3 := by ring
  have key : ∀ q, ∃ a b A B : ℕ, sr2hbRawVal E nPools p (sr2hbOwn E) q = ((a : ℤ), (A : ℤ)) ∧
      sr2hbSlotVal E nPools L.fgn q = ((b : ℤ), (B : ℤ)) ∧
      a ≤ n ^ 3 ∧ b ≤ 2 * n ^ 4 ∧ A ≤ n ^ 4 ∧ B ≤ 2 * n ^ 5 := by
    intro q
    refine ⟨_, _, _, _, hown q, hfgn q, ?_, hfc q, ?_, ?_⟩
    · exact (Multiset.countP_le_card _ _).trans hoc
    · refine (sr2h2qw_sum_le _ _ n fun rj h => sr2h2qa_own_name rj (Multiset.mem_of_mem_filter h)).trans ?_
      have : Multiset.card ((sr2hbOwn E).filter fun rj : Fin E.R × ℕ =>
          sr2hbSlot E nPools rj.1 (p rj.2) = q) ≤ n ^ 3 :=
        (Multiset.card_le_card (Multiset.filter_le _ _)).trans hoc
      calc _ ≤ n ^ 3 * n := Nat.mul_le_mul_right _ this
        _ = n ^ 4 := by ring
    · refine (sr2h2qw_sum_le _ _ n fun e h => hfn e (Multiset.mem_of_mem_filter h)).trans ?_
      rw [← Multiset.countP_eq_card_filter]
      calc _ ≤ 2 * n ^ 4 * n := Nat.mul_le_mul_right _ (hfc q)
        _ = 2 * n ^ 5 := by ring
  have hwN : ∀ x : ℕ, x ≤ n ^ 6 → (x : ℤ) ≤ E.lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hw
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · obtain ⟨a, b, A, B, e1, -, ha, hb, hA, hB⟩ := key q
    obtain ⟨h1, h2, -⟩ := sr2h2qa_arith hn ha hb hA hB
    rw [e1]
    dsimp only
    exact ⟨by rw [abs_of_nonneg (by positivity)]; exact hwN _ h1,
      by rw [abs_of_nonneg (by positivity)]; exact hwN _ h2⟩
  · obtain ⟨a, b, A, B, -, e2, ha, hb, hA, hB⟩ := key q
    obtain ⟨-, -, h3, -⟩ := sr2h2qa_arith hn ha hb hA hB
    rw [e2]
    show |(B : ℤ)| ≤ _
    rw [abs_of_nonneg (by positivity)]; exact hwN _ h3
  · obtain ⟨a, b, A, B, e1, e2, ha, hb, hA, hB⟩ := key q
    obtain ⟨-, -, -, h4, h5, -⟩ := sr2h2qa_arith hn ha hb hA hB
    rw [e1, e2]
    simp only [Prod.fst_add, Prod.snd_add]
    exact ⟨by have := hwN _ h4; push_cast at this; exact this,
      by have := hwN _ h5; push_cast at this; exact this⟩
  · obtain ⟨a, b, A, B, -, e2, ha, hb, hA, hB⟩ := key q
    obtain ⟨-, -, -, -, -, h6⟩ := sr2h2qa_arith hn ha hb hA hB
    unfold sr2hbDebVal
    rw [e2]
    dsimp only
    have := hwN _ h6; push_cast at this; exact this

end Words

/-! ## 3. Merged pieces -/

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M) {nPools : ℕ}
  (orig : Fin S.nSub → Fin nPools) (ξ : ℕ → ZMod (2 ^ E.w))

/-- Installed records of a merged piece: `≤ n·2n`. -/
theorem sr2h2qa_nPre_le (pc : Fin (S.geo2 orig ξ).nPc) : (S.geo2 orig ξ).pcNPre pc ≤ E.x.n * (2 * E.x.n) := by
  rw [sr2h2lp_nPre_eq (S.geo2 orig ξ) pc]
  set τ := (S.keys2.get pc).1.val
  have hN := sr2h2qm_N_le S.hn
  have hcap : sr2hp2cCap E (sr2hpcParT E S.dat.lab τ) ≤ E.x.n :=
    (sr2h2qm_size_le_N E.x.n (by norm_num [srNu2])).trans hN
  have hbC : sr2hpcBC (sr2hpcParT E S.dat.lab τ) ≤ E.x.n :=
    ((S.sr2h2lp_BC_le_BR τ).trans (sr2h2qm_bR_le_N E S.dat.lab τ)).trans hN
  have hrow : ∀ r' : Fin ((S.geo2 orig ξ).pcs pc).rows.length,
      (((S.geo2 orig ξ).pcLay pc r').map (sr2h2mdLM (S.geo2 orig ξ) pc)).sum ≤ 2 * E.x.n := by
    intro r'
    have hmem : ((S.geo2 orig ξ).pcs pc).rows.get r' ∈ sr2hp2cRowPcs E S.sub S.Fr S.dat.lab
        τ ((S.keys2.get pc).2.2.2 / 2) :=
      sr2h2y_piece_rows_sub E S.sub S.Fr S.dat.lab _ (List.get_mem _ _)
    have h1 := sr2h2qm_row_mass E S.sub S.Fr S.dat.lab hmem
    have e : (((S.geo2 orig ξ).pcLay pc r').map (sr2h2mdLM (S.geo2 orig ξ) pc)).sum =
        ((((S.geo2 orig ξ).pcs pc).rows.get r').2.map (sr2hp2cMass E S.sub S.Fr S.dat.lab
          τ ((S.keys2.get pc).2.2.2 / 2))).sum :=
      congrArg List.sum (List.map_congr_left fun x _ => S.sr2h2qm_LM_eq orig ξ pc x)
    rw [e]; omega
  have hR : ((S.geo2 orig ξ).pcs pc).rows.length ≤ E.x.n :=
    ((sr2h2qm_rows_le_bR E S.sub S.Fr S.dat.lab _).trans (sr2h2qm_bR_le_N E S.dat.lab _)).trans hN
  calc _ ≤ ∑ _r' : Fin ((S.geo2 orig ξ).pcs pc).rows.length, 2 * E.x.n :=
        Finset.sum_le_sum fun r' _ => hrow r'
    _ = ((S.geo2 orig ξ).pcs pc).rows.length * (2 * E.x.n) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hR

/-- Per-slot foreign count of the merged plan. -/
theorem sr2h2qa_fgn_count (p : ℕ → Fin nPools) (Ad : Sr2hp2Addr E (S.geo2 orig ξ))
    (hnPc : (S.geo2 orig ξ).nPc ≤ E.x.n * E.x.n) (q : Fin (E.R * nPools)) :
    Multiset.countP (fun e => e.1 = q) (sr2hp2Layout p (S.geo2 orig ξ) Ad).fgn ≤ 2 * E.x.n ^ 4 := by
  show Multiset.countP (fun e => e.1 = q) (∑ pc, ((S.geo2 orig ξ).pcRec p Ad pc).deb) ≤ _
  calc Multiset.countP (fun e => e.1 = q) (∑ pc, ((S.geo2 orig ξ).pcRec p Ad pc).deb)
      = ∑ pc, (Multiset.countPAddMonoidHom fun e : Fin (E.R * nPools) × ℕ => e.1 = q)
        ((S.geo2 orig ξ).pcRec p Ad pc).deb :=
        map_sum (Multiset.countPAddMonoidHom fun e : Fin (E.R * nPools) × ℕ => e.1 = q) _ _
    _ ≤ ∑ _pc : Fin (S.geo2 orig ξ).nPc, E.x.n * (2 * E.x.n) :=
        Finset.sum_le_sum fun pc _ =>
          ((S.geo2 orig ξ).sr2h2qw_pcRec_count p Ad pc q).trans (S.sr2h2qa_nPre_le orig ξ pc)
    _ = (S.geo2 orig ξ).nPc * (E.x.n * (2 * E.x.n)) := by simp
    _ ≤ E.x.n * E.x.n * (E.x.n * (2 * E.x.n)) := Nat.mul_le_mul_right _ hnPc
    _ = 2 * E.x.n ^ 4 := by ring

theorem sr2h2qa_fgn_name (p : ℕ → Fin nPools) (Ad : Sr2hp2Addr E (S.geo2 orig ξ)) :
    ∀ e ∈ (sr2hp2Layout p (S.geo2 orig ξ) Ad).fgn, e.2 < E.x.n := by
  intro e he
  change e ∈ ∑ pc, ((S.geo2 orig ξ).pcRec p Ad pc).deb at he
  obtain ⟨pc, -, hpc⟩ := Multiset.mem_sum.1 he
  exact sr2h2qw_deb_name _ e hpc

end Sr2hpySel


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub redesign, root local steps: the total tuple mass (`ModSr2Hub2RootLocMass`)

Prefix `sr2h2lm`. Each donor generates at most `labS·labT·17^{dX}·17^{dZ}` edges ("`N^k` possible
directed edges"), so the tuple masses of a root selection sum to at most
`2·max(1, μ_tot)·labS·labT·17^{dX}·17^{dZ}` (**`sr2h2lm_mass`**). Proof: the hub class link
(`sr2h2mh_link`) with power `0` (factor `F = 1`), `A = 0`, `B = 1`, and the code count of each
donor label pair (`sr2h2lm_codes_mu`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Codes

variable (lay : Sr2lakLay) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
  (π : Fin numJ → Fin nP)

/-- Codes per donor label pair: `labS·labT·17^{dX}·17^{dZ}`. -/
def sr2h2lmD : ℕ := lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ

theorem sr2h2lm_NTb : sr2lagNTb lay = lay.labS * lay.labT * sr2h2lmD lay := by
  unfold sr2lagNTb sr2h2lmD; ring

theorem sr2h2lm_fiber_card (ls lt : ℕ) :
    ((range (sr2lagNTb lay)).filter fun c =>
        ((sr2lagTbOf lay c).lsD, (sr2lagTbOf lay c).ltD) = (ls, lt)).card ≤ sr2h2lmD lay := by
  set D' := 17 ^ lay.dZ * 17 ^ lay.dX * lay.labT * lay.labS
  have hD : D' = sr2h2lmD lay := by simp only [D']; unfold sr2h2lmD; ring
  rw [← hD]
  have hD0 : 0 < D' := by
    have := sr2lalb_labS_pos lay; have := sr2lalb_labT_pos lay
    simp only [D']; positivity
  have he : ∀ c, c / 17 ^ lay.dZ / 17 ^ lay.dX / lay.labT / lay.labS = c / D' := by
    intro c; simp only [D', Nat.div_div_eq_div_mul]
  calc _ ≤ (range D').card := by
        refine Finset.card_le_card_of_injOn (fun c => c % D') (fun c _ => ?_) ?_
        · exact mem_range.2 (Nat.mod_lt _ hD0)
        · intro c₁ h₁ c₂ h₂ hc
          simp only [coe_filter, Set.mem_setOf_eq, Prod.mk.injEq] at h₁ h₂
          obtain ⟨-, a₁, b₁⟩ := h₁
          obtain ⟨-, a₂, b₂⟩ := h₂
          simp only [sr2lagTbOf] at a₁ b₁ a₂ b₂
          rw [he] at a₁ b₁ a₂ b₂
          have e1 : c₁ / D' = c₂ / D' := by
            have k1 := Nat.div_add_mod (c₁ / D') lay.labT
            have k2 := Nat.div_add_mod (c₂ / D') lay.labT
            rw [a₁, b₁] at k1; rw [a₂, b₂] at k2; omega
          have k1 := Nat.div_add_mod c₁ D'
          have k2 := Nat.div_add_mod c₂ D'
          simp only at hc
          rw [e1, hc] at k1; omega
    _ = D' := card_range _

/-- **Label masses over all codes.** -/
theorem sr2h2lm_codes_mu :
    ∑ c ∈ range (sr2lagNTb lay), sr2lattMu lay inst π (sr2lagTbOf lay c).lsD (sr2lagTbOf lay c).ltD ≤
      sr2h2lmD lay * sr2lattMuTot inst := by
  have hmaps : ∀ c ∈ range (sr2lagNTb lay),
      ((sr2lagTbOf lay c).lsD, (sr2lagTbOf lay c).ltD) ∈ range lay.labS ×ˢ range lay.labT := by
    intro c hc
    obtain ⟨h1, h2⟩ := sr2late_tb_lt lay (mem_range.1 hc)
    exact mem_product.2 ⟨mem_range.2 h1, mem_range.2 h2⟩
  rw [← sum_fiberwise_of_maps_to hmaps, sum_product]
  have h1 : ∀ ls lt, ∑ c ∈ (range (sr2lagNTb lay)).filter (fun c =>
      ((sr2lagTbOf lay c).lsD, (sr2lagTbOf lay c).ltD) = (ls, lt)),
        sr2lattMu lay inst π (sr2lagTbOf lay c).lsD (sr2lagTbOf lay c).ltD ≤
      sr2h2lmD lay * sr2lattMu lay inst π ls lt := by
    intro ls lt
    calc _ = ∑ c ∈ (range (sr2lagNTb lay)).filter (fun c =>
          ((sr2lagTbOf lay c).lsD, (sr2lagTbOf lay c).ltD) = (ls, lt)),
            sr2lattMu lay inst π ls lt := by
          refine sum_congr rfl fun c hc => ?_
          have := (mem_filter.1 hc).2
          simp only [Prod.mk.injEq] at this
          rw [this.1, this.2]
      _ = _ * sr2lattMu lay inst π ls lt := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (sr2h2lm_fiber_card lay ls lt)
  calc _ ≤ ∑ ls ∈ range lay.labS, ∑ lt ∈ range lay.labT,
        sr2h2lmD lay * sr2lattMu lay inst π ls lt :=
        sum_le_sum fun ls _ => sum_le_sum fun lt _ => h1 ls lt
    _ = sr2h2lmD lay * ∑ ls ∈ range lay.labS, ∑ lt ∈ range lay.labT,
        sr2lattMu lay inst π ls lt := by rw [mul_sum]; simp_rw [mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (sr2latt_mu_sum_le lay inst π)

/-- The power-`0` class tests of both populations sum to at most `2·labS·labT·D`. -/
theorem sr2h2lm_cls0 (φ : Sr2lakDig lay) :
    ((sr2lattCls (fun _ => 0) (sr2lattW lay inst π) 0 φ : ℚ) : ℝ) +
        ((sr2lattCls (fun _ => 0) (sr2lattW lay inst π) 1 φ : ℚ) : ℝ) ≤
      2 * ((lay.labS * lay.labT : ℕ) : ℝ) * (sr2h2lmD lay : ℝ) := by
  have hF : ∀ τ, sr2lattF (lay := lay) (fun _ => 0) φ τ = 1 := by
    intro τ; unfold sr2lattF sr2lattExp; simp
  have hc : ∀ p, sr2lattCls (fun _ => 0) (sr2lattW lay inst π) p φ =
      ∑ c ∈ range (sr2lagNTb lay), if sr2lattIn lay p c then sr2lattW lay inst π (sr2lagTbOf lay c)
        else 0 := by
    intro p; unfold sr2lattCls; simp_rw [hF, mul_one]
  have h2 : sr2lattCls (fun _ => 0) (sr2lattW lay inst π) 0 φ +
      sr2lattCls (fun _ => 0) (sr2lattW lay inst π) 1 φ ≤
      ∑ c ∈ range (sr2lagNTb lay), sr2lattW lay inst π (sr2lagTbOf lay c) := by
    rw [hc, hc, ← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    have h0 := sr2lattW_nonneg lay inst π (sr2lagTbOf lay c)
    by_cases a : sr2lattIn lay 0 c
    · have b : ¬ sr2lattIn lay 1 c :=
        fun b => absurd (a.2.symm.trans b.2) (by norm_num)
      rw [if_pos a, if_neg b]; linarith
    · rw [if_neg a, zero_add]; split_ifs <;> linarith
  have hm : (0 : ℚ) < ((max 1 (sr2lattMuTot inst) : ℕ) : ℚ) := by
    have : 0 < max 1 (sr2lattMuTot inst) := lt_of_lt_of_le one_pos (le_max_left _ _)
    exact_mod_cast this
  have h3 : ∑ c ∈ range (sr2lagNTb lay), sr2lattW lay inst π (sr2lagTbOf lay c) ≤
      2 * ((lay.labS * lay.labT : ℕ) : ℚ) * (sr2h2lmD lay : ℚ) := by
    unfold sr2lattW
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, ← sum_div, ← mul_sum]
    have hmu : ((∑ c ∈ range (sr2lagNTb lay), sr2lattMu lay inst π (sr2lagTbOf lay c).lsD
        (sr2lagTbOf lay c).ltD : ℕ) : ℚ) ≤ (sr2h2lmD lay : ℚ) * ((max 1 (sr2lattMuTot inst) : ℕ) : ℚ) := by
      have := (sr2h2lm_codes_mu lay inst π).trans
        (Nat.mul_le_mul_left (sr2h2lmD lay) (le_max_right 1 (sr2lattMuTot inst)))
      exact_mod_cast this
    have hN : ((sr2lagNTb lay : ℕ) : ℚ) = ((lay.labS * lay.labT : ℕ) : ℚ) * (sr2h2lmD lay : ℚ) := by
      rw [sr2h2lm_NTb]; push_cast; ring
    rw [hN]
    rw [Nat.cast_sum] at hmu
    set Smu := ∑ c ∈ range (sr2lagNTb lay), ((sr2lattMu lay inst π (sr2lagTbOf lay c).lsD
        (sr2lagTbOf lay c).ltD : ℕ) : ℚ)
    set ST := ((lay.labS * lay.labT : ℕ) : ℚ)
    set Mx := ((max 1 (sr2lattMuTot inst) : ℕ) : ℚ)
    set D := (sr2h2lmD lay : ℚ)
    have hST : 0 ≤ ST := Nat.cast_nonneg _
    have key : ST * Smu / Mx ≤ ST * D := by
      rw [div_le_iff₀ hm]; nlinarith [mul_le_mul_of_nonneg_left hmu hST]
    have e : (lay.labS : ℚ) * (lay.labT : ℚ) = ST := by simp only [ST]; push_cast; ring
    have e2 : (lay.labS : ℚ) * (lay.labT : ℚ) * Smu / Mx = ST * Smu / Mx := by rw [e]
    linarith [key, e2]
  have h4 := h2.trans h3
  exact_mod_cast h4

end Codes

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {M : ℕ} (S : Sr2hpySel E sr2hrdD.rg M)

set_option maxHeartbeats 1600000 in
/-- **The total tuple mass of a root selection.** -/
theorem sr2h2lm_mass {nPools : ℕ} {orig : Fin S.nSub → Fin nPools} (hS : S.OK orig)
    (hT : Sr2hrdTB M E S.sub S.srk S.φ) (hM : 10 ^ 98 ≤ M) :
    ∑ τ : Fin S.dat.lab.nT, (sr2h2mnMass E S.sub S.Fr S.dat.lab τ.val : ℝ) ≤
      2 * ((max 1 (sr2lattMuTot (rootInstOfListInst E.x E.w)) : ℕ) : ℝ) *
        (sr2h2lmD (sr2hrdLay M E.x.n) : ℝ) := by
  classical
  have hR := sr2hrtRecC_done M hM
  have H := sr2lal_hyp (numR := E.x.n) S.φ (sr2hreP (SL := sr2hpySL E.x.n) (nSub := S.nSub))
    (sr2hrt_layOK hR E.x.n)
    (fun _ => sr2lag_rankB_lt (sr2hrt_layOK hR E.x.n) S.φ (sr2late_pinj S.φ (sr2hrd_tb_pi hT)) _ _)
  have hinj := sr2hre_E_inj (sr2hpySL_pos E.x.n) S.sub S.srk hS.hsubdec hS.hrk
  have hF1 : ∀ τ, ((sr2lattF (lay := sr2hrdLay M E.x.n) (fun _ => 0) S.φ τ : ℚ) : ℝ) = 1 := by
    intro τ; unfold sr2lattF sr2lattExp; simp
  have hlink : ∀ p : ℕ, ∑ τ ∈ range S.dat.lab.nT,
      (if S.dat.lab.pop τ = p then (sr2h2mnMass E S.sub S.Fr S.dat.lab τ : ℝ) else 0) ≤
      (0 + 1 * ((max 1 (sr2lattMuTot (rootInstOfListInst E.x E.w)) : ℕ) : ℝ) /
          (((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT : ℕ) : ℝ)) *
        ((sr2lattCls (fun _ => 0) (sr2lattW (sr2hrdLay M E.x.n) (rootInstOfListInst E.x E.w) S.sub)
          p S.φ : ℚ) : ℝ) := by
    intro p
    exact sr2h2mh_link S.φ (rootInstOfListInst E.x E.w) S.sub
      (sr2hreE (sr2hpySL_pos E.x.n) S.sub S.srk)
      (sr2hreInv (sr2hpySL_pos E.x.n) S.sub S.srk ⟨0, S.hn⟩) ⟨0, S.hn⟩
      (sr2hreE (sr2hpySL_pos E.x.n) S.sub S.srk ⟨0, S.hn⟩)
      ⟨fun _ => 0, fun _ => ⟨0, S.hn⟩, fun _ => 0⟩ H
      (sr2hre_inv_E (sr2hpySL_pos E.x.n) S.sub S.srk _ hinj)
      (sr2hre_P_E (sr2hpySL_pos E.x.n) S.sub S.srk) p (fun _ => 0) le_rfl zero_le_one
      (fun τ => (sr2h2mnMass E S.sub S.Fr S.dat.lab τ : ℝ))
      (fun τ _ _ => by
        simp only [sr2lattF, sr2lattExp, Finset.sum_const_zero, Int.floor_zero, neg_zero,
          zpow_zero, Rat.cast_one, mul_one, zero_mul, zero_add, one_mul]
        have hm : (sr2h2mnMass E S.sub S.Fr S.dat.lab τ : ℝ) =
            (sr2h2mhMass (rootInstOfListInst E.x E.w) S.sub (S.dat.frame S.sub) S.dat.lab τ : ℝ) := by
          rw [sr2h2mn_mass_edges E S.sub S.Fr S.dat.lab hS.hpair τ, sr2h2mh_mass_def, hS.frame]
        rw [hm]; exact le_rfl)
  have hsplit : ∑ τ : Fin S.dat.lab.nT, (sr2h2mnMass E S.sub S.Fr S.dat.lab τ.val : ℝ) =
      ∑ τ ∈ range S.dat.lab.nT,
        (if S.dat.lab.pop τ = 0 then (sr2h2mnMass E S.sub S.Fr S.dat.lab τ : ℝ) else 0) +
      ∑ τ ∈ range S.dat.lab.nT,
        (if S.dat.lab.pop τ = 1 then (sr2h2mnMass E S.sub S.Fr S.dat.lab τ : ℝ) else 0) := by
    rw [← sum_add_distrib, ← Fin.sum_univ_eq_sum_range (fun τ =>
      (if S.dat.lab.pop τ = 0 then (sr2h2mnMass E S.sub S.Fr S.dat.lab τ : ℝ) else 0) +
      (if S.dat.lab.pop τ = 1 then (sr2h2mnMass E S.sub S.Fr S.dat.lab τ : ℝ) else 0))]
    refine sum_congr rfl fun τ _ => ?_
    have hp : S.dat.lab.pop τ.val < 2 := sr2lag_pop_lt (lay := sr2hrdLay M E.x.n) S.φ
      (sr2hreP (SL := sr2hpySL E.x.n) (nSub := S.nSub)) ⟨0, S.hn⟩
      (sr2hreE (sr2hpySL_pos E.x.n) S.sub S.srk ⟨0, S.hn⟩) τ.val
    rcases (by omega : S.dat.lab.pop τ.val = 0 ∨ S.dat.lab.pop τ.val = 1) with h | h <;> simp [h]
  rw [hsplit]
  have hc := sr2h2lm_cls0 (sr2hrdLay M E.x.n) (rootInstOfListInst E.x E.w) S.sub S.φ
  have hST : (0 : ℝ) < (((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT : ℕ) : ℝ) := by
    have := sr2lalb_labS_pos (sr2hrdLay M E.x.n); have := sr2lalb_labT_pos (sr2hrdLay M E.x.n)
    positivity
  set m := ((max 1 (sr2lattMuTot (rootInstOfListInst E.x E.w)) : ℕ) : ℝ)
  set ST := (((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT : ℕ) : ℝ)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have h0 := hlink 0
  have h1 := hlink 1
  simp only [zero_add, one_mul] at h0 h1
  calc _ ≤ m / ST * ((sr2lattCls (fun _ => 0) (sr2lattW (sr2hrdLay M E.x.n)
          (rootInstOfListInst E.x E.w) S.sub) 0 S.φ : ℚ) : ℝ) +
        m / ST * ((sr2lattCls (fun _ => 0) (sr2lattW (sr2hrdLay M E.x.n)
          (rootInstOfListInst E.x E.w) S.sub) 1 S.φ : ℚ) : ℝ) := add_le_add h0 h1
    _ = m / ST * (((sr2lattCls (fun _ => 0) (sr2lattW (sr2hrdLay M E.x.n)
          (rootInstOfListInst E.x E.w) S.sub) 0 S.φ : ℚ) : ℝ) +
        ((sr2lattCls (fun _ => 0) (sr2lattW (sr2hrdLay M E.x.n)
          (rootInstOfListInst E.x E.w) S.sub) 1 S.φ : ℚ) : ℝ)) := by ring
    _ ≤ m / ST * (2 * ST * (sr2h2lmD (sr2hrdLay M E.x.n) : ℝ)) :=
        mul_le_mul_of_nonneg_left hc (div_nonneg hm0 hST.le)
    _ = _ := by field_simp

end Sr2hpySel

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
# Hub redesign, root local steps: row blocks times pieces, per tuple (`ModSr2Hub2RootLocTup`)

Prefix `sr2h2lt`. For a tuple `τ` with crossing count `σ`, `hv = 2^{−σ}`, `ta = 2^{L(1−ν)}`,
`tL = 2^L`, `κ = 2·CJ0/ta + 1`, and `cs τ` its piece count:
`bR·cs ≤ 2κ(tL + CR0)·hv + 4·mass/ta` (non-tail) and `bR·cs ≤ 2·CJ0(tL + CR0)·hv² + 4·mass/ta`
(tail, where `bC = 1`) (**`sr2h2lt_tup`**).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2h2lt_real_nt {K cols bC bl bR ms cap cJ cR CJ0 CR0 tE ta tL : ℝ}
    (hK : K ≤ cols / bC + 1) (hcols : cols ≤ cJ) (hbl : bl ≤ cR) (hcJ : cJ * tE = CJ0)
    (hcR : cR * tE = CR0) (hbC : ta / (2 * tE) ≤ bC) (hbR0 : 0 < bR) (hbR : bR * tE ≤ tL)
    (hcap : ta / 2 ≤ cap) (htE : 0 < tE) (hta : 0 < ta) (hcols0 : 0 ≤ cols)
    (hbl0 : 0 ≤ bl) (hms : 0 ≤ ms) (_hK0 : 0 ≤ K) :
    bR * (2 * K + 2 * (K * bl + ms / cap) / bR) ≤
      2 * (2 * CJ0 / ta + 1) * (tL + CR0) * tE⁻¹ + 4 * ms / ta := by
  have hbC0 : 0 < bC := lt_of_lt_of_le (by positivity) hbC
  have hcap0 : 0 < cap := lt_of_lt_of_le (by positivity) hcap
  have hcJ0 : 0 ≤ cJ := le_trans hcols0 hcols
  have h2C : ta ≤ 2 * tE * bC := by
    rw [div_le_iff₀ (by positivity)] at hbC; linarith
  have hκ : K ≤ 2 * CJ0 / ta + 1 := by
    refine hK.trans ?_
    have : cols / bC ≤ 2 * CJ0 / ta := by
      rw [div_le_div_iff₀ hbC0 hta]
      calc cols * ta ≤ cJ * ta := mul_le_mul_of_nonneg_right hcols hta.le
        _ ≤ cJ * (2 * tE * bC) := mul_le_mul_of_nonneg_left h2C hcJ0
        _ = 2 * (cJ * tE) * bC := by ring
        _ = 2 * CJ0 * bC := by rw [hcJ]
    linarith
  have e : bR * (2 * K + 2 * (K * bl + ms / cap) / bR) = 2 * K * (bR + bl) + 2 * (ms / cap) := by
    field_simp; ring
  rw [e]
  have hR' : bR ≤ tL * tE⁻¹ := by rw [le_mul_inv_iff₀ htE]; exact hbR
  have hl' : bl ≤ CR0 * tE⁻¹ := by rw [← hcR, mul_inv_cancel_right₀ htE.ne']; exact hbl
  have hm' : ms / cap ≤ 2 * ms / ta := by
    rw [div_le_div_iff₀ hcap0 hta]; nlinarith
  have hsum : bR + bl ≤ (tL + CR0) * tE⁻¹ := by rw [add_mul]; linarith
  have hCJ0' : 0 ≤ CJ0 := by rw [← hcJ]; positivity
  have h1 : K * (bR + bl) ≤ (2 * CJ0 / ta + 1) * ((tL + CR0) * tE⁻¹) :=
    mul_le_mul hκ hsum (add_nonneg hbR0.le hbl0)
      (add_nonneg (div_nonneg (mul_nonneg zero_le_two hCJ0') hta.le) zero_le_one)
  have e3 : 2 * K * (bR + bl) = 2 * (K * (bR + bl)) := by ring
  have e4 : 4 * ms / ta = 2 * (2 * ms / ta) := by ring
  have e5 : 2 * (2 * CJ0 / ta + 1) * (tL + CR0) * tE⁻¹ =
      2 * ((2 * CJ0 / ta + 1) * ((tL + CR0) * tE⁻¹)) := by ring
  rw [e3, e4, e5]
  linarith

theorem sr2h2lt_real_t {K cols bl bR ms cap cJ cR CJ0 CR0 tE ta tL : ℝ}
    (hK : K ≤ cols) (hcols : cols ≤ cJ) (hbl : bl ≤ cR) (hcJ : cJ * tE = CJ0)
    (hcR : cR * tE = CR0) (hbR0 : 0 < bR) (hbR : bR * tE ≤ tL)
    (hcap : ta / 2 ≤ cap) (htE : 0 < tE) (hta : 0 < ta)
    (hbl0 : 0 ≤ bl) (hms : 0 ≤ ms) (hK0 : 0 ≤ K) :
    bR * (2 * K + 2 * (K * bl + ms / cap) / bR) ≤
      2 * CJ0 * (tL + CR0) * tE⁻¹ ^ 2 + 4 * ms / ta := by
  have hcap0 : 0 < cap := lt_of_lt_of_le (by positivity) hcap
  have e : bR * (2 * K + 2 * (K * bl + ms / cap) / bR) = 2 * K * (bR + bl) + 2 * (ms / cap) := by
    field_simp; ring
  rw [e]
  have hR' : bR ≤ tL * tE⁻¹ := by rw [le_mul_inv_iff₀ htE]; exact hbR
  have hl' : bl ≤ CR0 * tE⁻¹ := by rw [← hcR, mul_inv_cancel_right₀ htE.ne']; exact hbl
  have hK' : K ≤ CJ0 * tE⁻¹ := by
    rw [← hcJ, mul_inv_cancel_right₀ htE.ne']; exact hK.trans hcols
  have hm' : ms / cap ≤ 2 * ms / ta := by
    rw [div_le_div_iff₀ hcap0 hta]; nlinarith
  have hsum : bR + bl ≤ (tL + CR0) * tE⁻¹ := by rw [add_mul]; linarith
  have hCJ0 : 0 ≤ CJ0 * tE⁻¹ := le_trans hK0 hK'
  have h1 : K * (bR + bl) ≤ (CJ0 * tE⁻¹) * ((tL + CR0) * tE⁻¹) :=
    mul_le_mul hK' hsum (by positivity) hCJ0
  have e2 : (CJ0 * tE⁻¹) * ((tL + CR0) * tE⁻¹) = CJ0 * (tL + CR0) * tE⁻¹ ^ 2 := by ring
  rw [e2] at h1
  have e3 : 2 * K * (bR + bl) = 2 * (K * (bR + bl)) := by ring
  have e4 : 4 * ms / ta = 2 * (2 * ms / ta) := by ring
  have e5 : 2 * CJ0 * (tL + CR0) * tE⁻¹ ^ 2 = 2 * (CJ0 * (tL + CR0) * tE⁻¹ ^ 2) := by ring
  rw [e3, e4, e5]
  linarith

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {M : ℕ} (S : Sr2hpySel E sr2hrdD.rg M)

/-- The piece count of a tuple. -/
noncomputable def sr2h2ltCs (τ : ℕ) : ℝ :=
  ∑ cc ∈ range (2 * sr2hpcNCh (sr2hpcCols E S.sub S.Fr S.dat.lab τ)
      (sr2hpcBC (sr2hpcParT E S.dat.lab τ))),
    (sr2hpcNCh (sr2hp2cRowPcs E S.sub S.Fr S.dat.lab τ (cc / 2))
      (sr2hpcBR (sr2hpcParT E S.dat.lab τ)) : ℝ)

/-- The bound of `bR·cs` of a tuple. -/
noncomputable def sr2h2ltB (τ : ℕ) : ℝ :=
  (if (sr2hpcParT E S.dat.lab τ).tail = true then
      2 * (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub : ℝ) *
        ((2 : ℝ) ^ ((sr2h2msL E.x.n : ℝ) * (1 + 1 / 10 ^ 7)) + (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n : ℝ)) *
        ((2 : ℝ)⁻¹ ^ sr2lagSig (lay := sr2hrdLay M E.x.n) S.φ
          (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ)) ^ 2
    else
      2 * (2 * (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub : ℝ) /
          (2 : ℝ) ^ ((sr2h2msL E.x.n : ℝ) * ((1 - srNu2 : ℚ) : ℝ)) + 1) *
        ((2 : ℝ) ^ (sr2h2msL E.x.n : ℝ) + (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n : ℝ)) *
        (2 : ℝ)⁻¹ ^ sr2lagSig (lay := sr2hrdLay M E.x.n) S.φ
          (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ))

set_option maxHeartbeats 1600000 in
/-- **One tuple**: row-block size times piece count. -/
theorem sr2h2lt_tup {nPools : ℕ} {orig : Fin S.nSub → Fin nPools} (hS : S.OK orig)
    (hlab : Sr2lvtLabOK (rootInstOfListInst E.x E.w) S.sub S.Fr.F S.dat.lab)
    (hT : Sr2hrdTB M E S.sub S.srk S.φ) (hL1 : 1 ≤ sr2h2msL E.x.n) (τ : ℕ)
    (hτ : τ < S.dat.lab.nT) :
    (sr2hpcBR (sr2hpcParT E S.dat.lab τ) : ℝ) * S.sr2h2ltCs τ ≤
      S.sr2h2ltB τ + 4 * (sr2h2mnMass E S.sub S.Fr S.dat.lab τ : ℝ) /
        (2 : ℝ) ^ ((sr2h2msL E.x.n : ℝ) * ((1 - srNu2 : ℚ) : ℝ)) := by
  set P := sr2hpcParT E S.dat.lab τ with hPdef
  set L := sr2h2msL E.x.n with hLdef
  have hPN : P.N = 2 ^ L := rfl
  set e := P.e with hedef
  have heσ : e = sr2lagSig (lay := sr2hrdLay M E.x.n) S.φ
      (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ) := S.sr2h2ms_lab_sig τ
  set x := srExchRate P.N P.e with hxdef
  have hxL : (L : ℝ) * (x : ℝ) = (e : ℝ) := by
    have : x = (e : ℚ) / (L : ℚ) := by
      rw [hxdef, hPN]; unfold srExchRate; rw [Nat.log2_two_pow, max_eq_right (by exact_mod_cast hL1)]
    have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    rw [this]; push_cast; field_simp
  have hx0 : 0 ≤ x := sr2hpc_x_nonneg _ _
  set tE : ℝ := (2 : ℝ) ^ e
  set ta : ℝ := (2 : ℝ) ^ ((L : ℝ) * ((1 - srNu2 : ℚ) : ℝ))
  set tL : ℝ := (2 : ℝ) ^ (L : ℝ)
  have htE : 0 < tE := by positivity
  have hta : 0 < ta := by positivity
  have hcap : ta / 2 ≤ ((sr2hp2cCap E P : ℕ) : ℝ) := by
    have h := sr2h2mi_ES_ge L (r := 1 - srNu2) (by norm_num [srNu2])
    unfold sr2hp2cCap; rw [hPN]
    refine le_trans (le_of_eq ?_) h
    simp only [ta]
    rw [div_eq_iff (by norm_num), show (2 : ℝ) ^ ((L : ℝ) * ((1 - srNu2 : ℚ) : ℝ) - 1) * 2 =
      (2 : ℝ) ^ ((L : ℝ) * ((1 - srNu2 : ℚ) : ℝ) - 1 + 1) by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]]
    congr 1; ring
  have hcJ : ((S.dat.lab.cJ τ : ℕ) : ℝ) * tE =
      (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub : ℝ) := by
    have := S.sr2h2ms_cJ_mul τ; simp only [tE]; exact_mod_cast this
  have hcR : ((S.dat.lab.cR τ : ℕ) : ℝ) * tE = (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n : ℝ) := by
    have := S.sr2h2ms_cR_mul τ; simp only [tE]; exact_mod_cast this
  have hcols : ((sr2hpcCols E S.sub S.Fr S.dat.lab τ).length : ℝ) ≤ (S.dat.lab.cJ τ : ℝ) := by
    exact_mod_cast sr2h2mt_cols_le E S.sub S.Fr S.dat.lab hS.hpair hlab τ
  have hbl : ((sr2hp2cBlocks E S.sub S.Fr S.dat.lab τ).length : ℝ) ≤ (S.dat.lab.cR τ : ℝ) := by
    exact_mod_cast sr2h2mt_blocks_le E S.sub S.Fr S.dat.lab hS.hpair hlab τ
  have hbR0 : (0 : ℝ) < ((sr2hpcBR P : ℕ) : ℝ) := by
    have : 0 < sr2hpcBR P := by unfold sr2hpcBR srExpSizeExact; positivity
    exact_mod_cast this
  have hB0 : 0 ≤ S.sr2h2ltB τ := by
    unfold sr2h2ltB; split_ifs <;> positivity
  have hm0 : 0 ≤ 4 * (sr2h2mnMass E S.sub S.Fr S.dat.lab τ : ℝ) / ta := by positivity
  -- empty tuples have no pieces
  by_cases hrows : sr2hpcRows E S.sub S.Fr S.dat.lab τ = []
  · have hcs0 : S.sr2h2ltCs τ = 0 := by
      unfold sr2h2ltCs
      refine Finset.sum_eq_zero fun cc _ => ?_
      have : sr2hp2cRowPcs E S.sub S.Fr S.dat.lab τ (cc / 2) = [] := by
        unfold sr2hp2cRowPcs sr2hp2cBlocks; rw [hrows]; rfl
      rw [this]; unfold sr2hpcNCh
      have := sr2hpc_BR_pos P
      simp only [List.length_nil, zero_add, Nat.cast_eq_zero]
      exact Nat.div_eq_of_lt (Nat.sub_lt (sr2hpc_BR_pos _) one_pos)
    rw [hcs0, mul_zero]; linarith
  have hcs := sr2h2mn_cnt_le E S.sub S.Fr S.dat.lab τ
  have hcs' : ((sr2hpcBR P : ℕ) : ℝ) * S.sr2h2ltCs τ ≤ ((sr2hpcBR P : ℕ) : ℝ) *
      (2 * (sr2hpcNCh (sr2hpcCols E S.sub S.Fr S.dat.lab τ) (sr2hpcBC P) : ℝ) +
        2 * ((sr2hpcNCh (sr2hpcCols E S.sub S.Fr S.dat.lab τ) (sr2hpcBC P) : ℝ) *
            (sr2hp2cBlocks E S.sub S.Fr S.dat.lab τ).length +
          (sr2h2mnMass E S.sub S.Fr S.dat.lab τ : ℝ) / sr2hp2cCap E P) / sr2hpcBR P) :=
    mul_le_mul_of_nonneg_left hcs hbR0.le
  refine hcs'.trans ?_
  have hv : (2 : ℝ)⁻¹ ^ sr2lagSig (lay := sr2hrdLay M E.x.n) S.φ
      (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ) = tE⁻¹ := by
    simp only [tE, ← heσ]; rw [inv_pow]
  -- tail tuples: `x ≤ 1 + 10⁻⁷` (F1); non-tail: `x ≤ 1`
  have hxT : P.tail = true → x ≤ 1 + 1 / 10 ^ 7 := by
    intro ht
    have hok := sr2hrd_tb_tail_ok hT S.hn τ (by exact hτ)
    have hrows' : sr2hrdRows E S.sub (S.dat.frame S.sub) S.dat.lab τ ≠ [] := by
      rw [← hS.frame, ← sr2hrd_rows_eq]; exact hrows
    by_contra hx
    exact hok ⟨hrows', ht, not_le.1 hx⟩
  have hx1 : P.tail = false → x ≤ 1 := by
    intro ht'
    obtain ⟨-, hF2, -, -⟩ := sr2hpc_par_F E (S.dat.lab.sig τ) ht'
    have := hF2.trans (sr2h2mi_stop_le _)
    linarith
  set tL' : ℝ := (2 : ℝ) ^ ((L : ℝ) * (1 + 1 / 10 ^ 7)) with htL'
  have hbR : P.tail = false → ((sr2hpcBR P : ℕ) : ℝ) * tE ≤ tL := by
    intro ht'
    have h := sr2h2mi_ES_le L (r := 1 - x) (by linarith [hx1 ht'])
    have e1 : (2 : ℝ) ^ ((L : ℝ) * ((1 - x : ℚ) : ℝ)) * tE = tL := by
      simp only [tE, tL]
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; linear_combination (-1 : ℝ) * hxL
    unfold sr2hpcBR; rw [hPN]
    calc _ ≤ (2 : ℝ) ^ ((L : ℝ) * ((1 - x : ℚ) : ℝ)) * tE := mul_le_mul_of_nonneg_right h htE.le
      _ = tL := e1
  have hbRT : P.tail = true → ((sr2hpcBR P : ℕ) : ℝ) * tE ≤ tL' := by
    intro ht
    have hxt := hxT ht
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    by_cases hx1' : x ≤ 1
    · have h := sr2h2mi_ES_le L (r := 1 - x) (by linarith)
      have e1 : (2 : ℝ) ^ ((L : ℝ) * ((1 - x : ℚ) : ℝ)) * tE = tL := by
        simp only [tE, tL]
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; linear_combination (-1 : ℝ) * hxL
      have hle : tL ≤ tL' := by
        simp only [tL, htL']
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith
      unfold sr2hpcBR; rw [hPN]
      calc _ ≤ (2 : ℝ) ^ ((L : ℝ) * ((1 - x : ℚ) : ℝ)) * tE :=
            mul_le_mul_of_nonneg_right h htE.le
        _ = tL := e1
        _ ≤ tL' := hle
    · have hneg : 1 - x ≤ 0 := by linarith [not_le.1 hx1']
      have hES : srExpSizeExact (2 ^ L) (1 - x) = 1 := by
        unfold srExpSizeExact srDyadicExpExact
        rw [Nat.log2_two_pow]
        have : (1 - x).num ≤ 0 := Rat.num_nonpos.2 hneg
        have h0 : (1 - x).num.toNat = 0 := Int.toNat_of_nonpos this
        rw [h0]; simp
      unfold sr2hpcBR; rw [hPN]
      rw [show srExpSizeExact (2 ^ L) (1 - srExchRate (2 ^ L) P.e) = 1 from hES]
      have hxR : (x : ℝ) ≤ 1 + 1 / 10 ^ 7 := by
        have := (Rat.cast_le (K := ℝ)).2 hxt; push_cast at this; exact this
      have : tE ≤ tL' := by
        simp only [tE, htL']
        rw [← Real.rpow_natCast, ← hxL]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        exact mul_le_mul_of_nonneg_left hxR hL0
      simpa using this
  unfold sr2h2ltB
  rw [hv]
  by_cases ht : P.tail = true
  · rw [if_pos ht]
    have hbC1 : sr2hpcBC P = 1 := by unfold sr2hpcBC; rw [if_pos ht]
    have hK : (sr2hpcNCh (sr2hpcCols E S.sub S.Fr S.dat.lab τ) (sr2hpcBC P) : ℝ) ≤
        ((sr2hpcCols E S.sub S.Fr S.dat.lab τ).length : ℝ) := by
      rw [hbC1]; unfold sr2hpcNCh; simp
    exact sr2h2lt_real_t hK hcols hbl hcJ hcR hbR0 (hbRT ht) hcap htE hta (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · rw [if_neg ht]
    have ht' : P.tail = false := by simpa using ht
    have hbR := hbR ht'
    have hν : (0 : ℚ) ≤ 1 - srNu2 - x := by
      obtain ⟨-, hF2, -, -⟩ := sr2hpc_par_F E (S.dat.lab.sig τ) ht'
      have := hF2.trans (sr2h2mi_stop_le _)
      norm_num [srNu2]; linarith
    have hbC : ta / (2 * tE) ≤ ((sr2hpcBC P : ℕ) : ℝ) := by
      have h := sr2h2mi_ES_ge L (r := 1 - srNu2 - x) hν
      unfold sr2hpcBC; rw [if_neg (by simp [ht'] : ¬ P.tail = true), hPN]
      refine le_trans (le_of_eq ?_) h
      simp only [ta, tE]
      rw [← Real.rpow_natCast, div_eq_iff (by positivity), show (2 : ℝ) * (2 : ℝ) ^ (e : ℝ) =
        (2 : ℝ) ^ ((e : ℝ) + 1) by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring,
        ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; linear_combination (1 : ℝ) * hxL
    exact sr2h2lt_real_nt (sr2h2mn_nch_le _ (sr2hpc_BC_pos P)) hcols hbl hcJ hcR hbC hbR0 hbR hcap
      htE hta (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)


end Sr2hpySel

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub redesign, root local steps: the row-block sum over pieces (`ModSr2Hub2RootLocCls`)

Prefix `sr2h2lc`.
* `sr2h2lc_D_le`: the codes per label pair are at most `2^{Λ k}` (`Λ = B·bw`);
* **`sr2h2lc_bR`**: `Σ_pc bR ≤ 2·An·ST·D + Σ_m At_m·Cls_m + 8·μ·D/ta`, where the non-tail
  tuples go through the power-`0` class link (`An = 2κ(tL + CR0)`) and the tail tuples through
  the class-`m` link with `2^{−2σ} ≤ 2^{−σ}·F_m·2^{−(1−u_m)L·79/250}`
  (`At_m = 2·CJ0(tL + CR0)·2^{−(1−u_m)L·79/250}`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The codes per donor label pair at the root layout. -/
theorem sr2h2lc_D_le (M n : ℕ) (hbw : 10 ^ 5 ≤ sr2hrtBw M) :
    (sr2h2lmD (sr2hrdLay M n) : ℝ) ≤
      (2 : ℝ) ^ (((sr2hplNB M n * sr2hrtBw M : ℕ) : ℝ) * (432668837 / 2500000000)) := by
  set B := sr2hplNB M n
  set bw := sr2hrtBw M
  set a := srCert2Primary.aff
  have hS := sr2h2mw_labS_le M n hbw
  have hT := sr2h2mw_labT_le M n
  have hX : 17 ^ (sr2hrdLay M n).dX ≤ 2 ^ (B * sr2lakrW bw (a.k - a.y - a.t - a.z)) := by
    show 17 ^ (B * sr2hrtDXb M) ≤ _
    rw [pow_mul', pow_mul']
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 17 (by positivity)) _
  have hZ : 17 ^ (sr2hrdLay M n).dZ ≤ 2 ^ (B * sr2lakrW bw a.z) := by
    show 17 ^ (B * sr2hrtDZb M) ≤ _
    rw [pow_mul', pow_mul']
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 17 (by positivity)) _
  have hD : sr2h2lmD (sr2hrdLay M n) ≤
      2 ^ (B * (sr2lakrW bw a.y + sr2lakrW bw a.t + sr2lakrW bw (a.k - a.y - a.t - a.z) +
        sr2lakrW bw a.z)) := by
    unfold sr2h2lmD
    rw [mul_add, mul_add, mul_add, pow_add, pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hS hT) hX) hZ
  have hW : ((sr2lakrW bw a.y + sr2lakrW bw a.t + sr2lakrW bw (a.k - a.y - a.t - a.z) +
      sr2lakrW bw a.z : ℕ) : ℚ) ≤ bw * (432668837 / 2500000000) := by
    have h1 := sr2hrnn_W_le bw (q := a.y) (by norm_num [a, srCert2Primary])
    have h2 := sr2hrnn_W_le bw (q := a.t) (by norm_num [a, srCert2Primary])
    have h3 := sr2hrnn_W_le bw (q := a.k - a.y - a.t - a.z) (by norm_num [a, srCert2Primary])
    have h4 := sr2hrnn_W_le bw (q := a.z) (by norm_num [a, srCert2Primary])
    have ek : a.k = 432668837 / 2500000000 := by norm_num [a, srCert2Primary]
    push_cast
    have : (bw : ℚ) * a.y + bw * a.t + bw * (a.k - a.y - a.t - a.z) + bw * a.z = bw * a.k := by ring
    rw [← ek]
    linarith
  have hD' : (sr2h2lmD (sr2hrdLay M n) : ℝ) ≤ ((2 ^ (B * (sr2lakrW bw a.y + sr2lakrW bw a.t +
      sr2lakrW bw (a.k - a.y - a.t - a.z) + sr2lakrW bw a.z)) : ℕ) : ℝ) := by exact_mod_cast hD
  refine hD'.trans ?_
  rw [Nat.cast_pow, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hW' : ((sr2lakrW bw a.y + sr2lakrW bw a.t + sr2lakrW bw (a.k - a.y - a.t - a.z) +
      sr2lakrW bw a.z : ℕ) : ℝ) ≤ (bw : ℝ) * (432668837 / 2500000000) := by
    have := (Rat.cast_le (K := ℝ)).2 hW; push_cast at this ⊢; exact this
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  push_cast
  calc (B : ℝ) * ((sr2lakrW bw a.y : ℝ) + sr2lakrW bw a.t + sr2lakrW bw (a.k - a.y - a.t - a.z) +
        sr2lakrW bw a.z) ≤ (B : ℝ) * ((bw : ℝ) * (432668837 / 2500000000)) := by
        apply mul_le_mul_of_nonneg_left _ hB0; push_cast at hW'; exact hW'
    _ = _ := by ring

/-- `2^{−σ} ≤ 2^{−(1−u)·L·79/250}·F` when `σ ≥ L·79/250`, `u ≤ 1`, `2^{−uσ} ≤ F`. -/
theorem sr2h2lc_hv {σ : ℕ} {L u F : ℝ} (hu : u ≤ 1) (hσ : L * (79 / 250) ≤ σ)
    (hF : (2 : ℝ) ^ (-(u * σ)) ≤ F) :
    (2 : ℝ)⁻¹ ^ σ ≤ (2 : ℝ) ^ (-((1 - u) * L * (79 / 250))) * F := by
  have e : (2 : ℝ)⁻¹ ^ σ = (2 : ℝ) ^ (-((1 - u) * σ)) * (2 : ℝ) ^ (-(u * σ)) := by
    rw [← Real.rpow_add (by norm_num), inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    congr 1; ring
  rw [e]
  have h1 : (2 : ℝ) ^ (-((1 - u) * σ)) ≤ (2 : ℝ) ^ (-((1 - u) * L * (79 / 250))) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (1 - u) * (L * (79 / 250)) ≤ (1 - u) * σ := mul_le_mul_of_nonneg_left hσ (by linarith)
    linarith
  exact mul_le_mul h1 hF (by positivity) (by positivity)

/-- The non-tail constant `An = 2κ(tL + CR0)`. -/
noncomputable def sr2h2lcAn (n CJ0 CR0 : ℕ) : ℝ :=
  2 * (2 * (CJ0 : ℝ) / (2 : ℝ) ^ ((sr2h2msL n : ℝ) * ((1 - srNu2 : ℚ) : ℝ)) + 1) *
    ((2 : ℝ) ^ (sr2h2msL n : ℝ) + (CR0 : ℝ))

/-- The tail constant `At = 2·CJ0(tL + CR0)·2^{−(1−u)L·79/250}`. -/
noncomputable def sr2h2lcAt (n : ℕ) (u : ℚ) (CJ0 CR0 : ℕ) : ℝ :=
  2 * (CJ0 : ℝ) * ((2 : ℝ) ^ ((sr2h2msL n : ℝ) * (1 + 1 / 10 ^ 7)) + (CR0 : ℝ)) *
    (2 : ℝ) ^ (-((1 - (u : ℝ)) * (sr2h2msL n : ℝ) * (79 / 250)))

theorem sr2h2lc_An_nonneg (n CJ0 CR0 : ℕ) : 0 ≤ sr2h2lcAn n CJ0 CR0 := by
  unfold sr2h2lcAn; positivity

theorem sr2h2lc_At_nonneg (n : ℕ) (u : ℚ) (CJ0 CR0 : ℕ) : 0 ≤ sr2h2lcAt n u CJ0 CR0 := by
  unfold sr2h2lcAt; positivity

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {M : ℕ} (S : Sr2hpySel E sr2hrdD.rg M)

/-- Split a tuple sum by population. -/
theorem sr2h2lc_split (g : ℕ → ℝ) :
    ∑ τ : Fin S.dat.lab.nT, g τ.val =
      ∑ τ ∈ range S.dat.lab.nT, (if S.dat.lab.pop τ = 0 then g τ else 0) +
      ∑ τ ∈ range S.dat.lab.nT, (if S.dat.lab.pop τ = 1 then g τ else 0) := by
  rw [← sum_add_distrib, ← Fin.sum_univ_eq_sum_range (fun τ =>
    (if S.dat.lab.pop τ = 0 then g τ else 0) + (if S.dat.lab.pop τ = 1 then g τ else 0))]
  refine sum_congr rfl fun τ _ => ?_
  have hp : S.dat.lab.pop τ.val < 2 := sr2lag_pop_lt (lay := sr2hrdLay M E.x.n) S.φ
    (sr2hreP (SL := sr2hpySL E.x.n) (nSub := S.nSub)) ⟨0, S.hn⟩
    (sr2hreE (sr2hpySL_pos E.x.n) S.sub S.srk ⟨0, S.hn⟩) τ.val
  rcases (by omega : S.dat.lab.pop τ.val = 0 ∨ S.dat.lab.pop τ.val = 1) with h | h <;> simp [h]

set_option maxHeartbeats 1600000 in
/-- The class link at a selection with `B = 0`. -/
theorem sr2h2lc_link {nPools : ℕ} {orig : Fin S.nSub → Fin nPools} (hS : S.OK orig)
    (hT : Sr2hrdTB M E S.sub S.srk S.φ) (hM : 10 ^ 98 ≤ M) (p : ℕ) (u : ℕ → ℚ) {A : ℝ}
    (hA : 0 ≤ A) (g : ℕ → ℝ)
    (hg : ∀ τ < S.dat.lab.nT, S.dat.lab.pop τ = p →
      g τ ≤ A * (2 : ℝ)⁻¹ ^ sr2lagSig (lay := sr2hrdLay M E.x.n) S.φ
          (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ) *
        ((sr2lattF (lay := sr2hrdLay M E.x.n) u S.φ
          (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ) : ℚ) : ℝ)) :
    ∑ τ ∈ range S.dat.lab.nT, (if S.dat.lab.pop τ = p then g τ else 0) ≤
      A * ((sr2lattCls u (sr2lattW (sr2hrdLay M E.x.n) (rootInstOfListInst E.x E.w) S.sub)
        p S.φ : ℚ) : ℝ) := by
  classical
  have hR := sr2hrtRecC_done M hM
  have H := sr2lal_hyp (numR := E.x.n) S.φ (sr2hreP (SL := sr2hpySL E.x.n) (nSub := S.nSub))
    (sr2hrt_layOK hR E.x.n)
    (fun _ => sr2lag_rankB_lt (sr2hrt_layOK hR E.x.n) S.φ (sr2late_pinj S.φ (sr2hrd_tb_pi hT)) _ _)
  have hinj := sr2hre_E_inj (sr2hpySL_pos E.x.n) S.sub S.srk hS.hsubdec hS.hrk
  have h := sr2h2mh_link S.φ (rootInstOfListInst E.x E.w) S.sub
    (sr2hreE (sr2hpySL_pos E.x.n) S.sub S.srk)
    (sr2hreInv (sr2hpySL_pos E.x.n) S.sub S.srk ⟨0, S.hn⟩) ⟨0, S.hn⟩
    (sr2hreE (sr2hpySL_pos E.x.n) S.sub S.srk ⟨0, S.hn⟩)
    ⟨fun _ => 0, fun _ => ⟨0, S.hn⟩, fun _ => 0⟩ H
    (sr2hre_inv_E (sr2hpySL_pos E.x.n) S.sub S.srk _ hinj)
    (sr2hre_P_E (sr2hpySL_pos E.x.n) S.sub S.srk) p u hA le_rfl g
    (fun τ hτ hp => by
      have := hg τ hτ hp
      rw [zero_mul, add_zero]
      exact this)
  rw [zero_mul, zero_div, add_zero] at h
  exact h

/-- Tail tuples cross at least `L·79/250` times. -/
theorem sr2h2lc_sig_tail (hL1 : 1 ≤ sr2h2msL E.x.n) (τ : ℕ)
    (ht : (sr2hpcParT E S.dat.lab τ).tail = true) :
    (sr2h2msL E.x.n : ℝ) * (79 / 250) ≤ (sr2lagSig (lay := sr2hrdLay M E.x.n) S.φ
      (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ) : ℝ) := by
  set P := sr2hpcParT E S.dat.lab τ
  set L := sr2h2msL E.x.n
  have hPN : P.N = 2 ^ L := rfl
  have heσ : P.e = sr2lagSig (lay := sr2hrdLay M E.x.n) S.φ
      (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ) := S.sr2h2ms_lab_sig τ
  have hx := (sr2hpc_par_tail E (S.dat.lab.sig τ)).1 ht
  have hL1' : (1 : ℚ) ≤ L := by exact_mod_cast hL1
  have hxe : srExchRate P.N P.e = (P.e : ℚ) / (L : ℚ) := by
    rw [hPN]; unfold srExchRate; rw [Nat.log2_two_pow, max_eq_right hL1']
  have hx' : (79 / 250 : ℚ) < (P.e : ℚ) / (L : ℚ) := by
    have : srTail2 < srExchRate P.N P.e := hx
    rw [hxe] at this; unfold srTail2 at this; exact this
  rw [lt_div_iff₀ (by linarith)] at hx'
  rw [← heσ]
  have : ((L : ℚ) * (79 / 250) : ℚ) ≤ (P.e : ℚ) := by linarith
  have h2 := (Rat.cast_le (K := ℝ)).2 this
  push_cast at h2
  exact h2

theorem sr2h2lc_U_le (p : ℕ) : sr2h2msU p ≤ 1 := by
  unfold sr2h2msU; split_ifs <;> norm_num [srCert2Primary]

/-- The non-tail part of the `bR·cs` bound. -/
noncomputable def sr2h2lcGN (τ : ℕ) : ℝ :=
  if (sr2hpcParT E S.dat.lab τ).tail = true then 0 else
    sr2h2lcAn E.x.n (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub)
        (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n) *
      (2 : ℝ)⁻¹ ^ sr2lagSig (lay := sr2hrdLay M E.x.n) S.φ
        (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ)

/-- The tail part of the `bR·cs` bound. -/
noncomputable def sr2h2lcGT (τ : ℕ) : ℝ :=
  if (sr2hpcParT E S.dat.lab τ).tail = true then
    2 * (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub : ℝ) *
      ((2 : ℝ) ^ ((sr2h2msL E.x.n : ℝ) * (1 + 1 / 10 ^ 7)) + (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n : ℝ)) *
      ((2 : ℝ)⁻¹ ^ sr2lagSig (lay := sr2hrdLay M E.x.n) S.φ
        (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ)) ^ 2
  else 0

theorem sr2h2lc_B_eq (τ : ℕ) : S.sr2h2ltB τ = S.sr2h2lcGN τ + S.sr2h2lcGT τ := by
  unfold sr2h2ltB sr2h2lcGN sr2h2lcGT sr2h2lcAn
  split_ifs <;> ring

set_option maxHeartbeats 1600000 in
/-- The non-tail parts: the power-`0` link. -/
theorem sr2h2lc_GN {nPools : ℕ} {orig : Fin S.nSub → Fin nPools} (hS : S.OK orig)
    (hT : Sr2hrdTB M E S.sub S.srk S.φ) (hM : 10 ^ 98 ≤ M) :
    ∑ τ : Fin S.dat.lab.nT, S.sr2h2lcGN τ.val ≤
      sr2h2lcAn E.x.n (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub)
          (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n) *
        (2 * (((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT : ℕ) : ℝ) *
          (sr2h2lmD (sr2hrdLay M E.x.n) : ℝ)) := by
  have hA := sr2h2lc_An_nonneg E.x.n (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub)
    (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n)
  have hg : ∀ p, ∀ τ < S.dat.lab.nT, S.dat.lab.pop τ = p →
      S.sr2h2lcGN τ ≤ sr2h2lcAn E.x.n (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub)
          (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n) * (2 : ℝ)⁻¹ ^ sr2lagSig (lay := sr2hrdLay M E.x.n) S.φ
          (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ) *
        ((sr2lattF (lay := sr2hrdLay M E.x.n) (fun _ => 0) S.φ
          (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ) : ℚ) : ℝ) := by
    intro p τ _ _
    have hF : ((sr2lattF (lay := sr2hrdLay M E.x.n) (fun _ => 0) S.φ
        (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ) : ℚ) : ℝ) = 1 := by
      simp only [sr2lattF, sr2lattExp, zero_mul, Finset.sum_const_zero, Int.floor_zero, neg_zero,
        zpow_zero, Rat.cast_one]
    rw [hF, mul_one]
    unfold sr2h2lcGN
    split_ifs
    · positivity
    · exact le_rfl
  have h0 := S.sr2h2lc_link hS hT hM 0 (fun _ => 0) hA _ (hg 0)
  have h1 := S.sr2h2lc_link hS hT hM 1 (fun _ => 0) hA _ (hg 1)
  have hc := sr2h2lm_cls0 (sr2hrdLay M E.x.n) (rootInstOfListInst E.x E.w) S.sub S.φ
  rw [S.sr2h2lc_split]
  calc _ ≤ _ := add_le_add h0 h1
    _ = sr2h2lcAn E.x.n (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub)
          (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n) *
        (((sr2lattCls (fun _ => 0) (sr2lattW (sr2hrdLay M E.x.n) (rootInstOfListInst E.x E.w) S.sub)
          0 S.φ : ℚ) : ℝ) + ((sr2lattCls (fun _ => 0) (sr2lattW (sr2hrdLay M E.x.n)
            (rootInstOfListInst E.x E.w) S.sub) 1 S.φ : ℚ) : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc hA

set_option maxHeartbeats 1600000 in
/-- The tail parts: the class-`m` links. -/
theorem sr2h2lc_GT {nPools : ℕ} {orig : Fin S.nSub → Fin nPools} (hS : S.OK orig)
    (hT : Sr2hrdTB M E S.sub S.srk S.φ) (hM : 10 ^ 98 ≤ M) (hL1 : 1 ≤ sr2h2msL E.x.n) :
    ∑ τ : Fin S.dat.lab.nT, S.sr2h2lcGT τ.val ≤
      sr2h2lcAt E.x.n (sr2h2msU 0) (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub)
          (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n) * ((sr2hrdCls M E S.sub 0 S.φ : ℚ) : ℝ) +
      sr2h2lcAt E.x.n (sr2h2msU 1) (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub)
          (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n) * ((sr2hrdCls M E S.sub 1 S.φ : ℚ) : ℝ) := by
  have hg : ∀ p, ∀ τ < S.dat.lab.nT, S.dat.lab.pop τ = p →
      S.sr2h2lcGT τ ≤ sr2h2lcAt E.x.n (sr2h2msU p)
          (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub)
          (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n) * (2 : ℝ)⁻¹ ^ sr2lagSig (lay := sr2hrdLay M E.x.n) S.φ
          (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ) *
        ((sr2lattF (lay := sr2hrdLay M E.x.n) (fun _ => sr2h2msU p) S.φ
          (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ) : ℚ) : ℝ) := by
    intro p τ _ _
    have hFp := sr2lattF_pos (lay := sr2hrdLay M E.x.n) (fun _ => sr2h2msU p) S.φ
      (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ)
    have hF0 : (0 : ℝ) ≤ ((sr2lattF (lay := sr2hrdLay M E.x.n) (fun _ => sr2h2msU p) S.φ
        (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ) : ℚ) : ℝ) := by exact_mod_cast hFp.le
    have hAt := sr2h2lc_At_nonneg E.x.n (sr2h2msU p)
      (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub)
      (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n)
    unfold sr2h2lcGT
    split_ifs with ht
    · have hσ := S.sr2h2lc_sig_tail hL1 τ ht
      have hF := sr2latt_rpow_le_F (lay := sr2hrdLay M E.x.n) (fun _ => sr2h2msU p) S.φ
        (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ)
      rw [S.sr2h2ms_exp_eq (sr2h2msU p) τ] at hF
      have hF' : (2 : ℝ) ^ (-((sr2h2msU p : ℝ) * (sr2lagSig (lay := sr2hrdLay M E.x.n) S.φ
          (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ) : ℝ))) ≤
          ((sr2lattF (lay := sr2hrdLay M E.x.n) (fun _ => sr2h2msU p) S.φ
            (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ) : ℚ) : ℝ) := by
        push_cast at hF; exact hF
      have hu : (sr2h2msU p : ℝ) ≤ 1 := by exact_mod_cast sr2h2lc_U_le p
      have hv := sr2h2lc_hv hu hσ hF'
      set hv0 := (2 : ℝ)⁻¹ ^ sr2lagSig (lay := sr2hrdLay M E.x.n) S.φ
        (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ)
      set Fq := ((sr2lattF (lay := sr2hrdLay M E.x.n) (fun _ => sr2h2msU p) S.φ
        (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ) : ℚ) : ℝ)
      set c := (2 : ℝ) ^ (-((1 - (sr2h2msU p : ℝ)) * (sr2h2msL E.x.n : ℝ) * (79 / 250)))
      set K := 2 * (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub : ℝ) *
        ((2 : ℝ) ^ ((sr2h2msL E.x.n : ℝ) * (1 + 1 / 10 ^ 7)) + (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n : ℝ))
      have hK : 0 ≤ K := by positivity
      have hv00 : 0 ≤ hv0 := by positivity
      have eAt : sr2h2lcAt E.x.n (sr2h2msU p)
          (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub)
          (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n) = K * c := rfl
      rw [eAt]
      calc K * hv0 ^ 2 = K * hv0 * hv0 := by ring
        _ ≤ K * hv0 * (c * Fq) := mul_le_mul_of_nonneg_left hv (mul_nonneg hK hv00)
        _ = K * c * hv0 * Fq := by ring
    · exact mul_nonneg (mul_nonneg hAt (by positivity)) hF0
  have h0 := S.sr2h2lc_link hS hT hM 0 (fun _ => sr2h2msU 0) (sr2h2lc_At_nonneg _ _ _ _) _ (hg 0)
  have h1 := S.sr2h2lc_link hS hT hM 1 (fun _ => sr2h2msU 1) (sr2h2lc_At_nonneg _ _ _ _) _ (hg 1)
  rw [S.sr2h2lc_split]
  exact add_le_add h0 h1

end Sr2hpySel

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, math: the frame edge count (`ModSr2Hub2PlanQCoreMathEd`)

Prefix `sr2h2qe`. **`sr2h2qc_edges_done : type_of% @sr2h2qc_edges`.** Every frame edge has
`|L| = 1` and a tuple `< nT` (label validity `sr2hrp_lab`), so `#edges ≤ Σ_τ mass τ`
(`sr2h2mn_mass_edges`) `≤ 2·max(1, μ)·D` (`sr2h2lm_mass`), with `μ = Σ|L| ≤ n²` and
`D ≤ 2^{Λ·k} ≤ 2^{(log₂ n + M)·0.1725…}` (`sr2h2lc_D_le`, `Λ = B·bw ≤ log₂ n + M`). For
`log₂ n ≥ M + 10` this is `≤ n²·2^{⌊0.38·log₂ n⌋}`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- `μ = Σ |L| ≤ n²` at the root. -/
theorem sr2h2qe_mu_le (E : Sr2PlanEnv) :
    sr2lattMuTot (rootInstOfListInst E.x E.w) ≤ E.x.n * E.x.n := by
  unfold sr2lattMuTot
  calc _ ≤ ∑ _v : Fin E.x.n, ∑ _j : Fin E.x.n, 1 :=
        Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun j _ => sr2hrj_L_card E v j
    _ = _ := by simp

/-- The final real inequality. -/
theorem sr2h2qe_real {lg M : ℕ} (hlg : M + 10 ≤ lg) {D : ℝ}
    (hD : D ≤ (2 : ℝ) ^ (((lg : ℝ) + M) * (432668837 / 2500000000))) :
    2 * D ≤ ((2 ^ (lg * 38 / 100) : ℕ) : ℝ) := by
  have hfl : ((lg * 38 : ℕ) : ℝ) - 99 ≤ ((lg * 38 / 100 : ℕ) : ℝ) * 100 := by
    have h1 := Nat.div_add_mod (lg * 38) 100
    have h2 := Nat.mod_lt (lg * 38) (show 0 < 100 by norm_num)
    have : lg * 38 ≤ (lg * 38 / 100) * 100 + 99 := by omega
    have : ((lg * 38 : ℕ) : ℝ) ≤ ((lg * 38 / 100 : ℕ) : ℝ) * 100 + 99 := by exact_mod_cast this
    linarith
  have hlgR : (M : ℝ) + 10 ≤ lg := by exact_mod_cast hlg
  have e : ((2 ^ (lg * 38 / 100) : ℕ) : ℝ) = (2 : ℝ) ^ (((lg * 38 / 100 : ℕ)) : ℝ) := by
    rw [Real.rpow_natCast]; push_cast; ring
  rw [e]
  calc 2 * D ≤ 2 * (2 : ℝ) ^ (((lg : ℝ) + M) * (432668837 / 2500000000)) := by linarith
    _ = (2 : ℝ) ^ (((lg : ℝ) + M) * (432668837 / 2500000000) + 1) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
        push_cast at hfl
        linarith

/-- **The edge count.** -/
theorem sr2h2qc_edges_done : stub_pi% @sr2h2qc_edges.stmt := by
  intro M hM
  obtain ⟨N2, hMn⟩ := sr2hrd_means_of (sr2hrh_thr_of sr2hrj_indMeans) sr2hrn_outTh M hM
  refine ⟨max (max N2 16) (2 ^ (M + 10)), fun N0 planNeed E hN1 hOk nPools S orig hS => ?_⟩
  have hN2 : N2 ≤ N0 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN1
  have hN16 : 16 ≤ N0 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN1
  have hnM : 2 ^ (M + 10) ≤ E.x.n := le_trans (le_trans (le_max_right _ _) hN1) hOk.hN0
  have hlg : M + 10 ≤ Nat.log2 E.x.n := by
    rw [Nat.log2_eq_log_two]; exact Nat.le_log_of_pow_le (by norm_num) hnM
  have hT : Sr2hrdTB M E S.sub S.srk S.φ := sr2hrm_test_le sr2hrdD S hS
    (hMn N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E hN2 hN16 hOk S.nSub S.sub S.srk hS.hpool).1
  have hlab : S.LabOK := sr2hrp_lab M hM E S orig hS hT
  set inst := rootInstOfListInst E.x E.w
  set ed := sr2lcEdges inst S.sub S.Fr.F
  -- every edge has a tuple `< nT`
  have hτ : ∀ x ∈ ed, S.dat.lab.etup x ∈ Finset.range S.dat.lab.nT := by
    intro x hx
    have hx' : x ∈ sr2lcEdges inst S.sub (S.dat.frame S.sub) := by rw [← hS.frame]; exact hx
    exact Finset.mem_range.2 (hlab x hx').1
  -- `#edges ≤ Σ |L| = Σ_τ mass τ`
  have h1 : ed.card ≤ ∑ x ∈ ed, (inst.L x.1 x.2.1).card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun x hx => ?_
    have hne : (inst.L x.1 x.2.1).Nonempty := (Finset.mem_filter.1 hx).2.1
    exact hne.card_pos
  have h2 : ∑ x ∈ ed, (inst.L x.1 x.2.1).card =
      ∑ τ : Fin S.dat.lab.nT, sr2h2mnMass E S.sub S.Fr S.dat.lab τ.val := by
    rw [← Finset.sum_fiberwise_of_maps_to hτ, Fin.sum_univ_eq_sum_range
      (fun τ => sr2h2mnMass E S.sub S.Fr S.dat.lab τ)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [sr2h2mn_mass_edges E S.sub S.Fr S.dat.lab hS.hpair τ]
  have h3 := S.sr2h2lm_mass hS hT hM
  -- `μ ≤ n²`, `D ≤ 2^{(lg + M) k}`
  have hn1 : 1 ≤ E.x.n * E.x.n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero S.hn.ne' S.hn.ne')
  have hμ : ((max 1 (sr2lattMuTot inst) : ℕ) : ℝ) ≤ ((E.x.n * E.x.n : ℕ) : ℝ) := by
    exact_mod_cast max_le hn1 (sr2h2qe_mu_le E)
  have hbw : 10 ^ 5 ≤ sr2hrtBw M := by have := sr2hrt_bw_add M; omega
  have hD := sr2h2lc_D_le M E.x.n hbw
  have hΛ : ((sr2hplNB M E.x.n * sr2hrtBw M : ℕ) : ℝ) ≤ (Nat.log2 E.x.n : ℝ) + M := by
    have h2 : sr2hplNB M E.x.n * sr2hrtBw M ≤ Nat.log2 E.x.n + M := by
      rw [mul_comm]; exact sr2hpl_nB_bw_le (show 0 < M by omega) E.x.n
    exact_mod_cast h2
  have hD' : (sr2h2lmD (sr2hrdLay M E.x.n) : ℝ) ≤
      (2 : ℝ) ^ (((Nat.log2 E.x.n : ℝ) + M) * (432668837 / 2500000000)) :=
    hD.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hΛ (by norm_num)))
  have h4 := sr2h2qe_real hlg hD'
  have hD0 : (0 : ℝ) ≤ (sr2h2lmD (sr2hrdLay M E.x.n) : ℝ) := Nat.cast_nonneg _
  have hfin : (ed.card : ℝ) ≤ ((E.x.n ^ 2 * 2 ^ (Nat.log2 E.x.n * 38 / 100) : ℕ) : ℝ) := by
    have e1 : (ed.card : ℝ) ≤ ∑ τ : Fin S.dat.lab.nT, (sr2h2mnMass E S.sub S.Fr S.dat.lab τ.val : ℝ) := by
      have := h1.trans h2.le
      exact_mod_cast this
    have e2 : ((E.x.n ^ 2 * 2 ^ (Nat.log2 E.x.n * 38 / 100) : ℕ) : ℝ) =
        ((E.x.n * E.x.n : ℕ) : ℝ) * ((2 ^ (Nat.log2 E.x.n * 38 / 100) : ℕ) : ℝ) := by
      push_cast; ring
    rw [e2]
    calc (ed.card : ℝ) ≤ 2 * ((max 1 (sr2lattMuTot inst) : ℕ) : ℝ) *
          (sr2h2lmD (sr2hrdLay M E.x.n) : ℝ) := e1.trans h3
      _ = ((max 1 (sr2lattMuTot inst) : ℕ) : ℝ) * (2 * (sr2h2lmD (sr2hrdLay M E.x.n) : ℝ)) := by
          ring
      _ ≤ _ := mul_le_mul hμ h4 (mul_nonneg (by norm_num) hD0) (Nat.cast_nonneg _)
  exact_mod_cast hfin

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, math: the outer-bin count (`ModSr2Hub2PlanQCoreMathO`)

Prefix `sr2h2qo`. **`sr2h2qc_nOut_done : type_of% @sr2h2qc_nOut`.** Test 3 at the selected
digits gives `nOut ≤ 7·θ₃ = 7(1 + θ)` (`sr2hrd_tb_out`), and `θ ≤ X/16` with `X ≥ 32`
(`sr2hrnq_theta`, with `X = srExpSizeExact n (b + 3/(2·10⁸))`), so `nOut ≤ X`. Since `b ≤ 0.34`, `X ≤ 2^{⌊0.35 log₂ n⌋}`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qo_exp_le (L : ℕ) :
    srDyadicExpExact L (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) ≤ L * 35 / 100 := by
  have hb : sr2LSPrimaryRec.b ≤ 34 / 100 := by decide +kernel
  have h0 := sr2hr_Bstar_nonneg.1
  have h := srDyadicExpExact_mono L (a := sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (b := 35 / 100) (by positivity) (by linarith)
  have e : srDyadicExpExact L (35 / 100) = L * 7 / 20 :=
    srDyadicExpExact_of_num_den L (by norm_num [Rat.num_div_eq_of_coprime])
      (by norm_num [Rat.den_div_eq_of_coprime])
  omega

/-- **The outer-bin count.** -/
theorem sr2h2qc_nOut_done : stub_pi% @sr2h2qc_nOut.stmt := by
  intro M hM
  obtain ⟨N2, hMn⟩ := sr2hrd_means_of (sr2hrh_thr_of sr2hrj_indMeans) sr2hrn_outTh M hM
  refine ⟨max (max N2 16) (2 ^ (10 ^ 98 * M)), fun N0 planNeed E hN1 hOk nPools S orig hS => ?_⟩
  have hN2 : N2 ≤ N0 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN1
  have hN16 : 16 ≤ N0 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN1
  have hnM : 2 ^ (10 ^ 98 * M) ≤ E.x.n := le_trans (le_trans (le_max_right _ _) hN1) hOk.hN0
  have hL : 10 ^ 98 * M ≤ Nat.log2 E.x.n := by
    rw [Nat.log2_eq_log_two]; exact Nat.le_log_of_pow_le (by norm_num) hnM
  have hT : Sr2hrdTB M E S.sub S.srk S.φ := sr2hrm_test_le sr2hrdD S hS
    (hMn N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E hN2 hN16 hOk S.nSub S.sub S.srk hS.hpool).1
  have hF : S.Fr.F = (sr2hrdDat M E S.sub S.srk S.hn S.φ).frame S.sub := hS.frame
  have hOut : ((S.Fr.F.nOut : ℕ) : ℚ) ≤ 7 * sr2hrdTh3 M E S.nSub := by
    have := sr2hrd_tb_out hT
    unfold sr2hrdOut at this
    rw [dif_pos S.hn, ← hF] at this
    exact this
  have ht := (sr2hrnq_theta hM hL hS.hnSub).1
  have h32 := (sr2hrnq_theta hM hL hS.hnSub).2
  have hX : ((S.Fr.F.nOut : ℕ) : ℚ) ≤
      (srExpSizeExact E.x.n (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) := by
    unfold sr2hrdTh3 at hOut
    generalize (srExpSizeExact E.x.n (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) = X at *
    generalize 2 * (sr2lagNInvS (sr2hrdLay M E.x.n) S.nSub : ℚ) *
      2 ^ (17 * (sr2hrdLay M E.x.n).mF) / 17 ^ (sr2hrdLay M E.x.n).dX = θ at *
    linarith
  have hX' : S.Fr.F.nOut ≤ srExpSizeExact E.x.n (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    exact_mod_cast hX
  exact hX'.trans (Nat.pow_le_pow_right (by norm_num) (sr2h2qo_exp_le _))

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage C: the frame (`ModSr2Hub2PlanQCoreC`)

Prefix `sr2h2qcc`.
The body (args `[TC, nPools, POOL_IN, BASE, RA, RB]`) is

```
x6 := FR(x0..x5)            -- dims at RB+3..RB+8, frame at RB+9, returns R1
x7 := DEC(x0..x6)           -- decoder table at R1, returns R2
x8 := M[TC+7] (= n);  M[RB] := RB + 9;  M[RB+1] := x6;  M[RB+2] := x8·x8;  x0 := x7
```

so region C is `[RB, R2)` with header `[FRM, DEC, Bd, BC, AB, AC, ACU, ABU, CU]`, `Bd = n²`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Code -/

/-- The stage C body. -/
def sr2h2qccBody (iF iD : ℕ) : Stmt :=
  sr2h2qcCall iF 6 ;; (sr2h2qcCall iD 7 ;;
    (.set 8 (.load (v 0 +' k 7)) ;; (.store (v 5) (v 5 +' k 9) ;; (.store (v 5 +' k 1) (v 6) ;;
      (.store (v 5 +' k 2) (v 8 *' v 8) ;; .set 0 (v 7))))))

/-- The stage C code at `o`: the body, then the two sub-stage codes. -/
def sr2h2qccCode (cs : List (ℕ → List Stmt)) (es : List ℕ) (o : ℕ) : List Stmt :=
  [sr2h2qccBody (sr2h2qcOff cs (o + 1) 0 + es.getD 0 0) (sr2h2qcOff cs (o + 1) 1 + es.getD 1 0)] ++
    sr2h2qcCat cs (o + 1)

theorem sr2h2qcc_code_body {Prog : Program} {o : ℕ} {cs : List (ℕ → List Stmt)} {es : List ℕ}
    (h : sr2hbAt Prog o (sr2h2qccCode cs es o)) :
    Prog[o]? = some (sr2h2qccBody (sr2h2qcOff cs (o + 1) 0 + es.getD 0 0)
      (sr2h2qcOff cs (o + 1) 1 + es.getD 1 0)) := by
  have := h 0 (by simp [sr2h2qccCode])
  simpa [sr2h2qccCode] using this

theorem sr2h2qcc_code_stage {Prog : Program} {o : ℕ} {cs : List (ℕ → List Stmt)} {es : List ℕ}
    (h : sr2hbAt Prog o (sr2h2qccCode cs es o)) (i : ℕ) (hi : i < cs.length) :
    sr2hbAt Prog (sr2h2qcOff cs (o + 1) i) ((cs.get ⟨i, hi⟩) (sr2h2qcOff cs (o + 1) i)) :=
  sr2h2qc_cat_at cs (o + 1) i hi (by
    have := sr2h2qc_at_right h
    simpa using this)

/-! ## 2. Need and extent -/

/-- The stage's need: `n²` words plus the sub-stages', `9 +` extents `+` cells, `1 +` depths. -/
def sr2h2qccNeed (nF nD : List ℕ → Need) (xF xD : List ℕ → ℕ) (ps : List ℕ) : Need where
  word := ps.getD 0 0 ^ 2 + (nF ps).word + (nD ps).word
  cells := 9 + xF ps + xD ps + (nF ps).cells + (nD ps).cells
  depth := 1 + (nF ps).depth + (nD ps).depth

/-- The stage's extent. -/
def sr2h2qccExt (xF xD : List ℕ → ℕ) (ps : List ℕ) : ℕ := 9 + xF ps + xD ps

theorem sr2h2qcc_const_pb (c : ℕ) : ∃ s k : ℕ, ∀ ps : List ℕ, c ≤ polyBound s k ps :=
  ⟨c, 0, fun ps => by
    unfold polyBound
    simp only [pow_zero, mul_one]
    exact Nat.lt_two_pow_self.le⟩

theorem sr2h2qcc_pow2_pb (ps : List ℕ) : ps.getD 0 0 ^ 2 ≤ polyBound 0 2 ps := by
  unfold polyBound
  rw [pow_zero, one_mul]
  refine Nat.pow_le_pow_left ?_ 2
  cases ps with
  | nil => simp
  | cons x t =>
    simp only [List.getD_cons_zero, List.map_cons, List.prod_cons]
    have : 1 ≤ (t.map (· + 1)).prod := by
      apply List.one_le_prod_of_one_le
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨z, _, rfl⟩ := hy; omega
    nlinarith

theorem sr2h2qcc_need_poly {nF nD : List ℕ → Need} {xF xD : List ℕ → ℕ} (hF : PolyNeedN nF)
    (hD : PolyNeedN nD) (hxF : ∃ s k : ℕ, ∀ ps, xF ps ≤ polyBound s k ps)
    (hxD : ∃ s k : ℕ, ∀ ps, xD ps ≤ polyBound s k ps) :
    PolyNeedN (sr2h2qccNeed nF nD xF xD) := by
  obtain ⟨s1, k1, h1⟩ := hF
  obtain ⟨s2, k2, h2⟩ := hD
  obtain ⟨s3, k3, h3⟩ := hxF
  obtain ⟨s4, k4, h4⟩ := hxD
  obtain ⟨s5, k5, h5⟩ := sr2h2qcc_const_pb 9
  have m : ∀ s k, s ≤ s1 + s2 + s3 + s4 + s5 → k ≤ k1 + k2 + k3 + k4 + k5 + 2 → ∀ ps,
      polyBound s k ps ≤ polyBound (s1 + s2 + s3 + s4 + s5) (k1 + k2 + k3 + k4 + k5 + 2) ps :=
    fun s k hs hk ps => sr2h2qc_pb_mono hs hk ps
  have e3 := fun ps => sr2h2qc_pb_add (s1 + s2 + s3 + s4 + s5) 3 (k1 + k2 + k3 + k4 + k5 + 2) ps
  refine ⟨s1 + s2 + s3 + s4 + s5 + 3, k1 + k2 + k3 + k4 + k5 + 2, fun ps => ⟨?_, ?_, ?_⟩⟩
  · have a := m 0 2 (by omega) (by omega) ps
    have b := m s1 k1 (by omega) (by omega) ps
    have c := m s2 k2 (by omega) (by omega) ps
    have := sr2h2qcc_pow2_pb ps
    have := (h1 ps).1
    have := (h2 ps).1
    have := e3 ps
    simp only [sr2h2qccNeed]
    omega
  · have a := m s5 k5 (by omega) (by omega) ps
    have b := m s1 k1 (by omega) (by omega) ps
    have c := m s2 k2 (by omega) (by omega) ps
    have b3 := m s3 k3 (by omega) (by omega) ps
    have b4 := m s4 k4 (by omega) (by omega) ps
    have := h5 ps
    have := (h1 ps).2.1
    have := (h2 ps).2.1
    have := h3 ps
    have := h4 ps
    have := e3 ps
    simp only [sr2h2qccNeed]
    omega
  · have a := m s5 k5 (by omega) (by omega) ps
    have b := m s1 k1 (by omega) (by omega) ps
    have c := m s2 k2 (by omega) (by omega) ps
    have := h5 ps
    have := (h1 ps).2.2
    have := (h2 ps).2.2
    have := e3 ps
    simp only [sr2h2qccNeed]
    omega

theorem sr2h2qcc_ext_poly {xF xD : List ℕ → ℕ} (hxF : ∃ s k : ℕ, ∀ ps, xF ps ≤ polyBound s k ps)
    (hxD : ∃ s k : ℕ, ∀ ps, xD ps ≤ polyBound s k ps) :
    ∃ s k : ℕ, ∀ ps, sr2h2qccExt xF xD ps ≤ polyBound s k ps := by
  obtain ⟨s3, k3, h3⟩ := hxF
  obtain ⟨s4, k4, h4⟩ := hxD
  obtain ⟨s5, k5, h5⟩ := sr2h2qcc_const_pb 9
  refine ⟨s3 + s4 + s5 + 2, k3 + k4 + k5, fun ps => ?_⟩
  have e := sr2h2qc_pb_add (s3 + s4 + s5) 2 (k3 + k4 + k5) ps
  have := sr2h2qc_pb_mono (show s3 ≤ s3 + s4 + s5 by omega) (show k3 ≤ k3 + k4 + k5 by omega) ps
  have := sr2h2qc_pb_mono (show s4 ≤ s3 + s4 + s5 by omega) (show k4 ≤ k3 + k4 + k5 by omega) ps
  have := sr2h2qc_pb_mono (show s5 ≤ s3 + s4 + s5 by omega) (show k5 ≤ k3 + k4 + k5 by omega) ps
  have := h3 ps
  have := h4 ps
  have := h5 ps
  unfold sr2h2qccExt
  omega

/-! ## 3. The post -/

section Post

variable {M : ℕ} {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} {BASE : ℕ}
  {μ0 μ μ1 μ2 μ3 : ℕ → ℤ} {RA RB R1 R2 ext : ℕ} {A : Sr2h2qcSub E nPools} {φ : Sr2h2qcDig M A}


end Post

/-! ## 4. The stage -/

theorem sr2h2qcc_okN0 {N0 N0' : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (h : Sr2PlanEnv.Ok N0' 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E) (hN : N0 ≤ N0') :
    Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E :=
  { h with hN0 := le_trans hN h.hN0 }


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage G (the bins): split and glue (`ModSr2Hub2PlanQCoreGStubs`)

Prefix `sr2h2qcg`.

* `sr2h2qcg_ram` (RAM): a stage library meeting `Sr2h2qcgSpecR`. That is the stage G contract
  with `Sr2h2qcBinsOut` replaced by `Sr2h2qcgRaw`, which drops the bins' `Ok` and adds
  `ipFr ≤ RG` for every bin arena.
* `sr2h2qcg_ok` (math): the bins of an `OK` selection with `max 1 n² ≤ Bd` are `Ok need_IP d`
  for every address record whose `ipFr`s lie below a base `X` at which a polynomial need `W`
  fits (`(W [n, q, K]).Ok E.lim X (d + 3)`).

The glue's need is `need_R + ext + W` (cells), with the `max` of the words and of the depths.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The RAM half's output and contract -/

/-- Stage G's RAM output: `Sr2h2qcBinsOut` without the bins' `Ok`, with `ipFr ≤ R` for every
bin arena. -/
def Sr2h2qcgRaw (E : Sr2PlanEnv) {nPools : ℕ} (G : Sr2hp2Geo E nPools) (Tb : Sr2h2qcTabD G)
    (POOL_IN BASE R : ℕ) (μ' : ℕ → ℤ) : Prop :=
  ∃ Ab : Sr2hpAddr E G.base, Ab.POOL_IN = POOL_IN ∧
    μ' BASE = (G.base.nOuter : ℤ) ∧ μ' (BASE + 1) = (G.nPc : ℤ) ∧ μ' (BASE + 2) = (Tb.PTS : ℤ) ∧
    μ' (BASE + 3) = (Tb.FREE0 : ℤ) ∧ μ' (BASE + 4) = (Ab.AUX_END : ℤ) ∧
    Tb.PEND ≤ Ab.AUX_END ∧ Ab.AUX_END ≤ R ∧
    (∀ μ'', Sr2h2qAgree E BASE Tb.FREE0 Tb.PEND Ab.AUX_END μ' μ'' →
      ∀ b, (G.base.binRec Ab b).InMem μ'') ∧
    (∀ (b : Fin G.base.nOuter) (j : Fin srRootBinDescStride),
      μ' (E.ctx.BDESC_BASE + b.val * srRootBinDescStride + j.val) = (G.base.binRec Ab b).desc j) ∧
    (∀ b, (G.base.binRec Ab b).ar.ROW_QUOT = Ab.AUX_END) ∧
    (∀ b, (Ab.ar b).ipFr ≤ R)

/-- The stage G contract with the RAM output `Sr2h2qcgRaw`. -/
def Sr2h2qcgSpecR (M : ℕ) : Sr2h2qcSpec :=
  fun Prog i E d nPools POOL_IN BASE p μ0 T ext nd =>
  ∀ (μ : ℕ → ℤ) (TF RA RB RC RD RE RF : ℕ) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A)
    (Fr : Sr2hpxFr E A.nSub) (ξ : ℕ → ZMod (2 ^ E.w))
    (Tb : Sr2h2qcTabD ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ)),
    Sr2h2qcCtxF M E p BASE μ0 μ TF RA RB RC RD RE RF A φ Fr ξ Tb → nd.Ok E.lim RF (d + 3) →
    Meets E.lim Prog i (d + 3) (sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC, RD, RE, RF]) μ T
      fun r μ' =>
      ∃ RG : ℕ, r = (RG : ℤ) ∧ RF ≤ RG ∧ RG ≤ RF + ext ∧
        (∀ a < RF, ¬ (E.ctx.BDESC_BASE ≤ a ∧ a < E.ctx.RDESC_BASE) →
          ¬ (BASE ≤ a ∧ a < BASE + 5) → μ' a = μ a) ∧
        Sr2h2qcgRaw E ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ) Tb POOL_IN BASE RG μ'

set_option linter.unusedVariables false in
def sr2h2qcg_ram.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcLib (Sr2h2qcgSpecR M)) :
    Prop := True

set_option linter.unusedVariables false in
/-- `W` dominates the
words of the bin products, `4·2^w`, `Bd ≤ 4n²`, the answers, and `need_IP` at the products'
`incProdTask.pars`, which are polynomial in `n` at fixed `M`. -/
def sr2h2qcg_ok.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → ∀ need_IP : List ℕ → Need, PolyNeedN need_IP →
    ∃ (N1 : ℕ) (W : List ℕ → Need), PolyNeedN W ∧
    ∀ (N0 : ℕ) (planNeed : List ℕ → Need) (E : Sr2PlanEnv), N1 ≤ N0 →
    Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E →
    ∀ (nPools : ℕ) (p : ℕ → Fin nPools) (S : Sr2hpySel E sr2hrdD.rg M)
      (orig : Fin S.nSub → Fin nPools), S.OK orig → 1 ≤ S.Fr.Bd → E.x.n * E.x.n ≤ S.Fr.Bd →
      (∀ j : Fin E.x.n, p j.val = orig (S.sub j)) →
      ∀ (Ab : Sr2hpAddr E (S.geo2 orig S.Fr.ξ).base) (X d : ℕ),
        (W [E.x.n, E.x.q, E.x.K]).Ok E.lim X (d + 3) → (∀ b, (Ab.ar b).ipFr ≤ X) →
        ∀ b, ((S.geo2 orig S.Fr.ξ).base.binRec Ab b).Ok need_IP d) :
    Prop := True

/-! ## 3. Glue -/

/-- The combined need: cells `need_R + ext + W`, word and depth the larger of the two. -/
def sr2h2qcgNeed (nR W : List ℕ → Need) (ext : List ℕ → ℕ) (ps : List ℕ) : Need :=
  ⟨max (nR ps).word (W ps).word, (nR ps).cells + ext ps + (W ps).cells,
    max (nR ps).depth (W ps).depth⟩

theorem sr2h2qcg_need_poly {nR W : List ℕ → Need} {ext : List ℕ → ℕ} (hR : PolyNeedN nR)
    (hW : PolyNeedN W) (hext : ∃ s k : ℕ, ∀ ps, ext ps ≤ polyBound s k ps) :
    PolyNeedN (sr2h2qcgNeed nR W ext) := by
  obtain ⟨s1, k1, h1⟩ := hR
  obtain ⟨s2, k2, h2⟩ := hW
  obtain ⟨s3, k3, h3⟩ := hext
  refine ⟨1 + ((1 + (s1 + s3)) + s2), (k1 + k3) + k2, fun ps => ?_⟩
  have hc : (sr2h2qcgNeed nR W ext ps).cells ≤ polyBound (1 + ((1 + (s1 + s3)) + s2))
      ((k1 + k3) + k2) ps :=
    Light.add_le_polyBound (Light.add_le_polyBound (h1 ps).2.1 (h3 ps)) (h2 ps).2.1
  have hw : (sr2h2qcgNeed nR W ext ps).word ≤ polyBound (1 + ((1 + (s1 + s3)) + s2))
      ((k1 + k3) + k2) ps := by
    have := Light.add_le_polyBound (Light.add_le_polyBound (h1 ps).1 (h3 ps)) (h2 ps).1
    exact le_trans (max_le (by omega) (by omega)) this
  have hd : (sr2h2qcgNeed nR W ext ps).depth ≤ polyBound (1 + ((1 + (s1 + s3)) + s2))
      ((k1 + k3) + k2) ps := by
    have := Light.add_le_polyBound (Light.add_le_polyBound (h1 ps).2.2 (h3 ps)) (h2 ps).2.2
    exact le_trans (max_le (by omega) (by omega)) this
  exact ⟨hw, hc, hd⟩

/-- `Sr2PlanEnv.Ok` at a smaller threshold. -/
theorem sr2h2qcg_envOk_mono {N0 N0' : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (h : Sr2PlanEnv.Ok N0' 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E) (hle : N0 ≤ N0') :
    Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E :=
  { h with hN0 := le_trans hle h.hN0 }


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub redesign, root local steps: the sums over merged pieces (`ModSr2Hub2RootLocSum`)

Prefix `sr2h2ls`. At a root selection, over all merged pieces:
* `sr2h2ls_PM`: `Σ PM ≤ 4·μ·D` (layer masses: keys, mass chunks, total tuple mass);
* `sr2h2ls_bR`: `Σ bR ≤ An·2·ST·D + Σ_m At_m·Cls_m + 8·μ·D/ta`;
* `sr2h2ls_cand`: `cand2/2^{wRed} ≤ [non-tail]·64·cnt2 + (n/q)·PM` (tails run at full order);
* `sr2h2ls_cnt`: the non-tail counts split by moment class.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {M : ℕ} (S : Sr2hpySel E sr2hrdD.rg M)

/-- The piece mass of a merged piece. -/
noncomputable abbrev sr2h2lsPM (pc : Fin S.nPc2) : ℕ :=
  sr2h2lkPM E S.sub S.Fr S.dat.lab (S.keys2.get pc).1.val (S.keys2.get pc).2.2.1 (S.keys2.get pc).2.2.2

set_option maxHeartbeats 1600000 in
theorem sr2h2ls_PM {nPools : ℕ} {orig : Fin S.nSub → Fin nPools} (hS : S.OK orig)
    (hT : Sr2hrdTB M E S.sub S.srk S.φ) (hM : 10 ^ 98 ≤ M) :
    ∑ pc : Fin S.nPc2, (S.sr2h2lsPM pc : ℝ) ≤
      4 * ((max 1 (sr2lattMuTot (rootInstOfListInst E.x E.w)) : ℕ) : ℝ) *
        (sr2h2lmD (sr2hrdLay M E.x.n) : ℝ) := by
  set H : Fin S.dat.lab.nT × Fin S.Fr.F.nOut × ℕ × ℕ → ℝ := fun k =>
    (sr2h2lkPM E S.sub S.Fr S.dat.lab k.1.val k.2.2.1 k.2.2.2 : ℝ)
  have e1 : ∑ pc : Fin S.nPc2, (S.sr2h2lsPM pc : ℝ) = (S.keys2.map H).sum := by
    show ∑ pc : Fin S.nPc2, H (S.keys2.get pc) = _
    simp only [List.get_eq_getElem]
    exact Fin.sum_univ_fun_getElem _ H
  rw [e1]
  refine (sr2h2lk_keys_le E S.sub S.Fr S.dat.lab H
    (fun τ cr cc => (sr2h2lkPM E S.sub S.Fr S.dat.lab τ cr cc : ℝ)) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
  have h2 : ∀ τ : Fin S.dat.lab.nT,
      ∑ cc ∈ range (2 * sr2hpcNCh (sr2hpcCols E S.sub S.Fr S.dat.lab τ.val)
          (sr2hpcBC (sr2hpcParT E S.dat.lab τ.val))),
        ∑ cr ∈ range (sr2hpcNCh (sr2hp2cRowPcs E S.sub S.Fr S.dat.lab τ.val (cc / 2))
          (sr2hpcBR (sr2hpcParT E S.dat.lab τ.val))),
          (sr2h2lkPM E S.sub S.Fr S.dat.lab τ.val cr cc : ℝ) ≤
        2 * (sr2h2mnMass E S.sub S.Fr S.dat.lab τ.val : ℝ) := by
    intro τ
    have := sr2h2lk_pm_tup E S.sub S.Fr S.dat.lab τ.val
    exact_mod_cast this
  refine (sum_le_sum fun τ _ => h2 τ).trans ?_
  rw [← mul_sum]
  have hm := S.sr2h2lm_mass hS hT hM
  linarith

set_option maxHeartbeats 1600000 in
theorem sr2h2ls_bR {nPools : ℕ} {orig : Fin S.nSub → Fin nPools} (hS : S.OK orig)
    (hT : Sr2hrdTB M E S.sub S.srk S.φ) (hM : 10 ^ 98 ≤ M) (hL1 : 1 ≤ sr2h2msL E.x.n) :
    ∑ pc : Fin S.nPc2, (sr2hpcBR (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val) : ℝ) ≤
      sr2h2lcAn E.x.n (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub)
          (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n) *
        (2 * (((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT : ℕ) : ℝ) *
          (sr2h2lmD (sr2hrdLay M E.x.n) : ℝ)) +
      (sr2h2lcAt E.x.n (sr2h2msU 0) (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub)
          (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n) * ((sr2hrdCls M E S.sub 0 S.φ : ℚ) : ℝ) +
        sr2h2lcAt E.x.n (sr2h2msU 1) (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub)
          (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n) * ((sr2hrdCls M E S.sub 1 S.φ : ℚ) : ℝ)) +
      8 * ((max 1 (sr2lattMuTot (rootInstOfListInst E.x E.w)) : ℕ) : ℝ) *
        (sr2h2lmD (sr2hrdLay M E.x.n) : ℝ) /
          (2 : ℝ) ^ ((sr2h2msL E.x.n : ℝ) * ((1 - srNu2 : ℚ) : ℝ)) := by
  classical
  have hlab : Sr2lvtLabOK (rootInstOfListInst E.x E.w) S.sub S.Fr.F S.dat.lab := by
    rw [hS.frame]
    exact (sr2hrd_hlab hT (sr2hrtRecC_done M hM) S.hn hS.hsubdec hS.hrk).1
  have hk := sr2h2mn_keys_le E S.sub S.Fr S.dat.lab
    (fun τ => (sr2hpcBR (sr2hpcParT E S.dat.lab τ.val) : ℝ)) (fun _ => Nat.cast_nonneg _)
  refine le_trans hk ?_
  have h2 : ∀ τ : Fin S.dat.lab.nT, (sr2hpcBR (sr2hpcParT E S.dat.lab τ.val) : ℝ) *
      S.sr2h2ltCs τ.val ≤ (S.sr2h2lcGN τ.val + S.sr2h2lcGT τ.val) +
        4 * (sr2h2mnMass E S.sub S.Fr S.dat.lab τ.val : ℝ) /
          (2 : ℝ) ^ ((sr2h2msL E.x.n : ℝ) * ((1 - srNu2 : ℚ) : ℝ)) := by
    intro τ
    rw [← S.sr2h2lc_B_eq]
    exact S.sr2h2lt_tup hS hlab hT hL1 τ.val τ.isLt
  refine (sum_le_sum fun τ _ => h2 τ).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  have hN := S.sr2h2lc_GN hS hT hM
  have hT' := S.sr2h2lc_GT hS hT hM hL1
  have hm := S.sr2h2lm_mass hS hT hM
  have e : ∑ τ : Fin S.dat.lab.nT, 4 * (sr2h2mnMass E S.sub S.Fr S.dat.lab τ.val : ℝ) /
      (2 : ℝ) ^ ((sr2h2msL E.x.n : ℝ) * ((1 - srNu2 : ℚ) : ℝ)) =
      4 * (∑ τ : Fin S.dat.lab.nT, (sr2h2mnMass E S.sub S.Fr S.dat.lab τ.val : ℝ)) /
        (2 : ℝ) ^ ((sr2h2msL E.x.n : ℝ) * ((1 - srNu2 : ℚ) : ℝ)) := by
    rw [← sum_div, ← mul_sum]
  rw [e]
  have hta : (0 : ℝ) < (2 : ℝ) ^ ((sr2h2msL E.x.n : ℝ) * ((1 - srNu2 : ℚ) : ℝ)) := by positivity
  have hdiv : 4 * (∑ τ : Fin S.dat.lab.nT, (sr2h2mnMass E S.sub S.Fr S.dat.lab τ.val : ℝ)) /
        (2 : ℝ) ^ ((sr2h2msL E.x.n : ℝ) * ((1 - srNu2 : ℚ) : ℝ)) ≤
      8 * ((max 1 (sr2lattMuTot (rootInstOfListInst E.x E.w)) : ℕ) : ℝ) *
        (sr2h2lmD (sr2hrdLay M E.x.n) : ℝ) /
          (2 : ℝ) ^ ((sr2h2msL E.x.n : ℝ) * ((1 - srNu2 : ℚ) : ℝ)) := by
    apply div_le_div_of_nonneg_right _ hta.le
    linarith
  linarith

theorem sr2h2ls_wRed_tail (pc : Fin S.nPc2) (ht : (S.pcs2 pc).tail = true) :
    (S.pcs2 pc).wRed = E.w := by
  have ht' : (sr2hpcPar E (S.dat.lab.sig (S.keys2.get pc).1.val)).tail = true := ht
  exact sr2hpc_par_wRed_tail E _ ht'

theorem sr2h2ls_cand_gen {cand pw PM n q cnt wt : ℝ} (t : Bool) (hq0 : 0 < q) (hc0 : 0 ≤ cand)
    (hpw : 0 < pw) (htail : t = true → pw = q) (hcand : cand ≤ PM * n)
    (hnt : t = false → wt * (cand / pw) ≤ 64 * cnt) (hwt : t = false → 1 ≤ wt) (hPM : 0 ≤ PM)
    (hn : 0 ≤ n) :
    cand / pw ≤ (if t = true then 0 else 64 * cnt) + n / q * PM := by
  have hd0 : 0 ≤ cand / pw := div_nonneg hc0 hpw.le
  have hx : 0 ≤ n / q * PM := mul_nonneg (div_nonneg hn hq0.le) hPM
  cases t
  · simp only [Bool.false_eq_true, if_false]
    have h1 := hnt rfl
    have h2 := hwt rfl
    have : cand / pw ≤ wt * (cand / pw) := le_mul_of_one_le_left hd0 h2
    linarith
  · simp only [if_true, zero_add]
    rw [htail rfl, div_le_iff₀ hq0]
    calc cand ≤ PM * n := hcand
      _ = n / q * PM * q := by field_simp

theorem sr2h2ls_wt_one (pc : Fin S.nPc2) (ht' : (S.pcs2 pc).tail = false) : 1 ≤ S.wt2 pc := by
  show 1 ≤ (2 : ℝ) ^ (⌈(Nat.log2 (S.pcs2 pc).N : ℚ) *
    (srFamOrder2 (S.pcs2 pc).f (srExchRate (S.pcs2 pc).N (S.pcs2 pc).e) -
      srFamSaving2 (S.pcs2 pc).f (srExchRate (S.pcs2 pc).N (S.pcs2 pc).e))⌉)
  apply one_le_zpow₀ (by norm_num)
  apply Int.ceil_nonneg
  obtain ⟨-, -, hF3, -⟩ := sr2hpc_par_F E (S.dat.lab.sig (S.keys2.get pc).1.val) ht'
  have := sr2h2lp_sav_le_ord _ hF3
  have hs : (0 : ℚ) ≤ srFamOrder2 (S.pcs2 pc).f (srExchRate (S.pcs2 pc).N (S.pcs2 pc).e) -
      srFamSaving2 (S.pcs2 pc).f (srExchRate (S.pcs2 pc).N (S.pcs2 pc).e) := by
    have : srFamSaving2 (S.pcs2 pc).f (srExchRate (S.pcs2 pc).N (S.pcs2 pc).e) ≤
        srFamOrder2 (S.pcs2 pc).f (srExchRate (S.pcs2 pc).N (S.pcs2 pc).e) := this
    linarith
  exact mul_nonneg (Nat.cast_nonneg _) hs

theorem sr2h2ls_aux {a b c n : ℕ} (h : a ≤ b * n) (e : b = c) : a ≤ c * n := e ▸ h

theorem sr2h2ls_auxR {a c n : ℕ} (h : a ≤ c * n) : (a : ℝ) ≤ (c : ℝ) * (n : ℝ) := by
  exact_mod_cast h

theorem sr2h2ls_pw_tail (hq : E.x.q = 2 ^ E.w) (pc : Fin S.nPc2) (ht : (S.pcs2 pc).tail = true) :
    (2 : ℝ) ^ (S.pcs2 pc).wRed = (E.x.q : ℝ) := by
  rw [S.sr2h2ls_wRed_tail pc ht, hq]; norm_num

set_option maxHeartbeats 1600000 in
/-- One merged piece's candidate term. -/
theorem sr2h2ls_cand (hlo : srQWinLo2 E.x.n ≤ E.x.q) (hq : E.x.q = 2 ^ E.w) {nPools : ℕ}
    (orig : Fin S.nSub → Fin nPools) (pc : Fin S.nPc2) :
    ((S.geo2 orig S.Fr.ξ).pcCand2 pc : ℝ) / 2 ^ (S.pcs2 pc).wRed ≤
      (if (S.pcs2 pc).tail = true then 0 else 64 * S.cnt2 pc) +
        (E.x.n : ℝ) / (E.x.q : ℝ) * (S.sr2h2lsPM pc : ℝ) := by
  have hc := sr2h2lp_cand_le (S.geo2 orig S.Fr.ξ) pc
  have hc2 := sr2h2ls_aux hc (S.sr2h2lp_nPre_PM orig S.Fr.ξ pc)
  have hc' : ((S.geo2 orig S.Fr.ξ).pcCand2 pc : ℝ) ≤ (S.sr2h2lsPM pc : ℝ) * (E.x.n : ℝ) :=
    sr2h2ls_auxR hc2
  have hq0 : (0 : ℝ) < (E.x.q : ℝ) := by rw [hq]; positivity
  exact sr2h2ls_cand_gen (S.pcs2 pc).tail hq0 (Nat.cast_nonneg _) (by positivity)
    (fun ht => S.sr2h2ls_pw_tail hq pc ht) hc'
    (fun ht => S.sr2h2mi_piece_le hlo hq orig S.Fr.ξ pc ht) (fun ht => S.sr2h2ls_wt_one pc ht)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The non-tail counts by moment class. -/
theorem sr2h2ls_cnt :
    ∑ pc : Fin S.nPc2, (if (S.pcs2 pc).tail = true then 0 else 64 * S.cnt2 pc) =
      64 * (∑ pc ∈ Finset.univ.filter (fun pc : Fin S.nPc2 =>
          S.rc (S.rk2 pc) = 0 ∧ (S.pcs2 pc).tail = false), S.cnt2 pc +
        ∑ pc ∈ Finset.univ.filter (fun pc : Fin S.nPc2 =>
          S.rc (S.rk2 pc) = 1 ∧ (S.pcs2 pc).tail = false), S.cnt2 pc) := by
  rw [sum_filter, sum_filter, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun pc _ => ?_
  have hr : S.rc (S.rk2 pc) = 0 ∨ S.rc (S.rk2 pc) = 1 := by
    unfold rc; split_ifs <;> simp
  by_cases ht : (S.pcs2 pc).tail = true
  · have : ¬ (S.pcs2 pc).tail = false := by simp [ht]
    simp [ht]
  · have ht' : (S.pcs2 pc).tail = false := by simpa using ht
    rcases hr with h | h <;> simp [ht', h]

end Sr2hpySel

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub redesign, root local steps: the local-steps clause (`ModSr2Hub2RootLocDone`)

Prefix `sr2h2ld`. **`sr2h2f_loc_done : type_of% @sr2h2f_loc`** (`Sr2hrb2Loc`).

Chain at a root selection (`Q = n + q + 1`, `μ = max(1, μ_tot)`, `D` codes per label pair):
* per piece (`sr2h2lp_piece`): `1 + locSteps + [tail]·1000(R+1)Q ≤ 1000(13·bR·Q + 2·PM + Iw + sols)`;
* `Σ (Iw + sols) = test2 2 ≤ 3·candTest2 2` (phase clause) and per piece
  `cand2/2^{wRed} ≤ [non-tail]·64·cnt2 + (n/q)·PM` (`sr2h2ls_cand`; tails at full order);
* `Σ PM ≤ 4μD` (`sr2h2ls_PM`), `Σ bR ≤ An·2·ST·D + Σ_m At_m·Cls_m + 8μD/ta` (`sr2h2ls_bR`);
* the non-tail counts of class `m` as in the moment clause:
  `≤ 193·28·32·2^{13+3M}·12·n^{bill+δ}` (`sr2h2md2_X`, `sr2h2md2_rhs`, `sr2hr2_endpoints_le`);
* the other terms by `ModSr2Hub2RootLocNum`. The binding exponents: tail probes
  `3 + 9.5·10⁻⁹ − c(1−u)·79/250 − θ g` (main class, margin `≈ 3·10⁻⁵` using `g ≥ 0.0467`) and
  the tail `Iw`, `3 + k − p` (margin `2.3·10⁻⁸`).
The constant `2^{55+3M}` is absorbed by `log₂ n + 1` for `log₂ n ≥ 2^{55+3M}`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The main-class gain is at least `0.0467`. -/
theorem sr2h2ld_gain_lo : (467 / 10000 : ℚ) ≤ (sr2LGains sr2hrqbA srCert2Primary.powers).1 := by
  decide +kernel

/-- The final real combination. -/
theorem sr2h2ld_fin {L SbR SPM t2 Q nq c0 c1 Cl0 Cl1 An At0 At1 STD2 mDta mD Bq0 Bq1 ST K Nb W : ℝ}
    (hL : L ≤ 1000 * (13 * Q * SbR + 2 * SPM + t2))
    (hbR : SbR ≤ An * STD2 + (At0 * Cl0 + At1 * Cl1) + mDta)
    (hPM : SPM ≤ 4 * mD) (ht2 : t2 ≤ 6 * (64 * (c0 + c1)) + 6 * (nq * SPM))
    (hc0 : c0 ≤ W) (hc1 : c1 ≤ W)
    (hCl0 : Cl0 ≤ 28 * ST * Bq0) (hCl1 : Cl1 ≤ 28 * ST * Bq1)
    (ha : Q * (An * STD2) ≤ 158384 * K ^ 3 * Nb)
    (hb0 : Q * At0 * (28 * ST * Bq0) ≤ 3319680 * K ^ 3 * Nb)
    (hb1 : Q * At1 * (28 * ST * Bq1) ≤ 3319680 * K ^ 3 * Nb)
    (hc : Q * mDta ≤ 1216 * K * Nb) (hd : (1 + nq) * mD ≤ 20 * K * Nb)
    (hW : W ≤ 193 * 10752 * 8192 * K ^ 3 * Nb)
    (hQ : 0 ≤ Q) (hAt0 : 0 ≤ At0) (hAt1 : 0 ≤ At1) (hnq : 0 ≤ nq) (hmD : 0 ≤ mD) (hK : 1 ≤ K)
    (hNb : 0 ≤ Nb) :
    L ≤ 2 ^ 55 * K ^ 3 * Nb := by
  have hK3 : K ≤ K ^ 3 := by
    simpa using pow_le_pow_right₀ hK (show 1 ≤ 3 by norm_num)
  have hKN : K * Nb ≤ K ^ 3 * Nb := mul_le_mul_of_nonneg_right hK3 hNb
  have e1 : Q * SbR ≤ Q * (An * STD2) + (Q * At0 * Cl0 + Q * At1 * Cl1) + Q * mDta := by
    have := mul_le_mul_of_nonneg_left hbR hQ; linarith
  have e2 : Q * At0 * Cl0 ≤ Q * At0 * (28 * ST * Bq0) :=
    mul_le_mul_of_nonneg_left hCl0 (mul_nonneg hQ hAt0)
  have e3 : Q * At1 * Cl1 ≤ Q * At1 * (28 * ST * Bq1) :=
    mul_le_mul_of_nonneg_left hCl1 (mul_nonneg hQ hAt1)
  have e4 : nq * SPM ≤ nq * (4 * mD) := mul_le_mul_of_nonneg_left hPM hnq
  have e5 : 2 * SPM + 6 * (nq * SPM) ≤ 24 * ((1 + nq) * mD) := by
    have : 0 ≤ nq * mD := mul_nonneg hnq hmD
    nlinarith
  have hK3N : 0 ≤ K ^ 3 * Nb := by positivity
  linarith

theorem sr2h2ld_sum_gen {n : ℕ} (f h : Fin n → ℝ) (t : Fin n → Bool) :
    (n : ℝ) + ∑ i, f i + ∑ i ∈ Finset.univ.filter (fun i => t i = true), h i =
      ∑ i, ((1 : ℝ) + f i + (if t i = true then h i else 0)) := by
  rw [sum_filter, sum_add_distrib, sum_add_distrib]
  simp

theorem sr2h2ld_lay_eq {E : Sr2PlanEnv} {nPools : ℕ} (p : ℕ → Fin nPools) (G : Sr2hp2Geo E nPools)
    (Ad : Sr2hp2Addr E G) :
    (((sr2hp2Layout p G Ad).nPieces : ℝ) +
        ∑ pc, (((sr2hp2Layout p G Ad).pieces pc).locSteps : ℝ) +
        ∑ pc ∈ Finset.univ.filter (fun pc => ((sr2hp2Layout p G Ad).pieces pc).tail = true),
          (1000 * (((sr2hp2Layout p G Ad).pieces pc).R_rect + 1) * (E.x.n + E.x.q + 1) : ℝ)) =
      ∑ pc : Fin G.nPc, ((1 : ℝ) + ((G.pcRec p Ad pc).locSteps : ℝ) +
        (if (G.pcRec p Ad pc).tail = true then
          (1000 * ((G.pcRec p Ad pc).R_rect + 1) * (E.x.n + E.x.q + 1) : ℝ) else 0)) :=
  sr2h2ld_sum_gen _ _ _

theorem sr2h2ld_sum_le {n : ℕ} (a b c d : Fin n → ℝ) (A : ℝ)
    (h : ∀ i, a i ≤ 1000 * (13 * b i * A + 2 * c i + d i)) :
    ∑ i, a i ≤ 1000 * (13 * A * ∑ i, b i + 2 * ∑ i, c i + ∑ i, d i) := by
  have e : 1000 * (13 * A * ∑ i, b i + 2 * ∑ i, c i + ∑ i, d i) =
      ∑ i, 1000 * (13 * b i * A + 2 * c i + d i) := by
    rw [← mul_sum]; congr 1
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, mul_sum, mul_sum]
    congr 1; congr 1; refine sum_congr rfl fun i _ => ?_; ring
  rw [e]; exact sum_le_sum fun i _ => h i

theorem sr2h2ld_test_gen {n : ℕ} (x y z : Fin n → ℝ) (T k Cn : ℝ)
    (hT : T ≤ 3 * ∑ i, 2 * x i) (hx : ∀ i, x i ≤ y i + k * z i) (hy : ∑ i, y i = 64 * Cn) :
    T ≤ 6 * (64 * Cn) + 6 * (k * ∑ i, z i) := by
  have h1 : ∑ i, x i ≤ ∑ i, (y i + k * z i) := sum_le_sum fun i _ => hx i
  rw [sum_add_distrib, ← mul_sum, hy] at h1
  rw [← mul_sum] at hT
  linarith

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {M : ℕ} (S : Sr2hpySel E sr2hrdD.rg M)

theorem sr2h2ld_test2_two {nPools : ℕ} (orig : Fin S.nSub → Fin nPools) (ξ : ℕ → ZMod (2 ^ E.w)) :
    S.test2 orig ξ 2 = ∑ pc : Fin S.nPc2,
      (((S.geo2 orig ξ).pcIw2 pc + (S.geo2 orig ξ).pcSol2 pc : ℕ) : ℝ) :=
  if_neg (by decide)

theorem sr2h2ld_cand2_two {nPools : ℕ} (orig : Fin S.nSub → Fin nPools) :
    S.candTest2 orig 2 = ∑ pc : Fin S.nPc2,
      2 * (((S.geo2 orig S.Fr.ξ).pcCand2 pc : ℝ) / 2 ^ (S.pcs2 pc).wRed) :=
  if_neg (by decide)

/-- The local-steps sum as a sum of per-piece terms. -/
theorem sr2h2ld_lhs (hq : E.x.q = 2 ^ E.w) {nPools : ℕ} (p : ℕ → Fin nPools)
    (orig : Fin S.nSub → Fin nPools) (Ad : Sr2hp2Addr E (S.geo2 orig S.Fr.ξ)) :
    (((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).nPieces : ℝ) +
        ∑ pc, (((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).locSteps : ℝ) +
        ∑ pc ∈ Finset.univ.filter
            (fun pc => ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).tail = true),
          (1000 * (((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).R_rect + 1) *
            (E.x.n + E.x.q + 1) : ℝ)) ≤
      1000 * (13 * ((E.x.n : ℝ) + E.x.q + 1) *
          ∑ pc : Fin S.nPc2, (sr2hpcBR (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val) : ℝ) +
        2 * ∑ pc : Fin S.nPc2, (S.sr2h2lsPM pc : ℝ) + S.test2 orig S.Fr.ξ 2) := by
  rw [sr2h2ld_lay_eq p (S.geo2 orig S.Fr.ξ) Ad, S.sr2h2ld_test2_two]
  exact sr2h2ld_sum_le (n := S.nPc2) _ _ _ _ _ (fun pc => S.sr2h2lp_piece hq orig p Ad pc)

/-- The `Iw + sols` test by the phase clause and the candidate terms. -/
theorem sr2h2ld_test (hlo : srQWinLo2 E.x.n ≤ E.x.q) (hq : E.x.q = 2 ^ E.w) {nPools : ℕ}
    {orig : Fin S.nSub → Fin nPools} (hph : Sr2h2sPhase S orig) :
    S.test2 orig S.Fr.ξ 2 ≤
      6 * (64 * (∑ pc ∈ Finset.univ.filter (fun pc : Fin S.nPc2 =>
          S.rc (S.rk2 pc) = 0 ∧ (S.pcs2 pc).tail = false), S.cnt2 pc +
        ∑ pc ∈ Finset.univ.filter (fun pc : Fin S.nPc2 =>
          S.rc (S.rk2 pc) = 1 ∧ (S.pcs2 pc).tail = false), S.cnt2 pc)) +
      6 * ((E.x.n : ℝ) / (E.x.q : ℝ) * ∑ pc : Fin S.nPc2, (S.sr2h2lsPM pc : ℝ)) := by
  have hT : S.test2 orig S.Fr.ξ 2 ≤ 3 * ∑ pc : Fin S.nPc2,
      2 * (((S.geo2 orig S.Fr.ξ).pcCand2 pc : ℝ) / 2 ^ (S.pcs2 pc).wRed) :=
    (hph 2).trans_eq (congrArg (3 * ·) (S.sr2h2ld_cand2_two orig))
  exact sr2h2ld_test_gen _ _ _ _ _ _ hT (fun pc => S.sr2h2ls_cand hlo hq orig pc) S.sr2h2ls_cnt

/-- The class test is at most `28·ST·Bq`. -/
theorem sr2h2ld_T7 (hT : Sr2hrdTB M E S.sub S.srk S.φ) (m : Fin 2) (Bq : ℚ)
    (hsec : Sr2lateSecOK (sr2hrdLay M E.x.n) (sr2h2mfU m.val) m.val Bq) :
    ((sr2hrdCls M E S.sub m.val S.φ : ℚ) : ℝ) ≤
      7 * (4 * (((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT : ℕ) : ℝ) * (Bq : ℝ)) := by
  have h3 := sr2hrd_tb_cls hT m.val m.isLt
  have h4 := sr2late_cls_mean_le (lay := sr2hrdLay M E.x.n) (inst := rootInstOfListInst E.x E.w)
    (π := S.sub) (sr2h2mfU m.val) m.val hsec
  have e : ((sr2hrdMean (sr2hrdCls M E S.sub m.val) : ℚ) : ℝ) =
      (∑ φ : Sr2lakDig (sr2hrdLay M E.x.n), ((sr2hrdCls M E S.sub m.val φ : ℚ) : ℝ)) /
        (Fintype.card (Sr2lakDig (sr2hrdLay M E.x.n)) : ℝ) := by
    unfold sr2hrdMean; push_cast; rfl
  have h3' : ((sr2hrdCls M E S.sub m.val S.φ : ℚ) : ℝ) ≤
      7 * ((sr2hrdMean (sr2hrdCls M E S.sub m.val) : ℚ) : ℝ) := by
    exact_mod_cast h3
  rw [e] at h3'
  exact h3'.trans (mul_le_mul_of_nonneg_left h4 (by norm_num))

theorem sr2h2ld_g (m : Fin 2) :
    0 ≤ ((sr2h2mfG m.val : ℚ) : ℝ) ∧ ((sr2h2mfG m.val : ℚ) : ℝ) ≤ 1 / 20 := by
  obtain ⟨hgp1, hgp2⟩ := sr2hrqb_gains_pos
  obtain ⟨hgu1, hgu2⟩ := sr2h2mf_gains
  fin_cases m
  · show (0 : ℝ) ≤ (((sr2LGains sr2hrqbA srCert2Primary.powers).1 : ℚ) : ℝ) ∧
      (((sr2LGains sr2hrqbA srCert2Primary.powers).1 : ℚ) : ℝ) ≤ 1 / 20
    refine ⟨by exact_mod_cast hgp1.le, ?_⟩
    have h := (Rat.cast_le (K := ℝ)).2 hgu1; push_cast at h; exact h
  · show (0 : ℝ) ≤ (((sr2LGains sr2hrqbA srCert2Primary.powers).2 : ℚ) : ℝ) ∧
      (((sr2LGains sr2hrqbA srCert2Primary.powers).2 : ℚ) : ℝ) ≤ 1 / 20
    refine ⟨by exact_mod_cast hgp2.le, ?_⟩
    have h := (Rat.cast_le (K := ℝ)).2 hgu2; push_cast at h; exact h

set_option maxHeartbeats 1600000 in
/-- The non-tail count of a class: the moment chain without the proxy step. -/
theorem sr2h2ld_cnt {nPools : ℕ} {p : ℕ → Fin nPools}
    {orig : Fin S.nSub → Fin nPools} (hC : Sr2hrb2Ctx M E p S orig) (hM : 10 ^ 98 ≤ M)
    (hL1 : 1 ≤ sr2h2msL E.x.n) (m : Fin 2) (hn1 : 1 ≤ E.x.n) :
    ∑ pc ∈ Finset.univ.filter (fun pc : Fin S.nPc2 =>
        S.rc (S.rk2 pc) = m ∧ (S.pcs2 pc).tail = false), S.cnt2 pc ≤
      193 * 10752 * 8192 * ((2 : ℝ) ^ (M : ℝ)) ^ 3 *
        (E.x.n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) := by
  have hS : S.OK orig := hC.1
  have hT : Sr2hrdTB M E S.sub S.srk S.φ := hC.2.2.2
  obtain ⟨Bq, hsec, hBq⟩ := sr2h2mf_Bq hM E.x.n m.val m.isLt
  have hBq0 : (0 : ℝ) ≤ (Bq : ℝ) := by
    refine le_trans (Finset.sum_nonneg fun c _ => ?_) (hsec 0 0)
    split_ifs
    · exact sr2lateSec_nonneg _ c
    · exact le_rfl
  have h2 := S.sr2h2ms_count hS hT hM hL1 m
  have hST : (0 : ℝ) < (((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (sr2h2md2_labS_pos (E := E) (M := M)) (sr2h2md2_labT_pos (E := E) (M := M))
  have hT7 := S.sr2h2ld_T7 hT m Bq hsec
  have hc0 : 0 ≤ ∑ pc ∈ Finset.univ.filter (fun pc : Fin S.nPc2 =>
      S.rc (S.rk2 pc) = m ∧ (S.pcs2 pc).tail = false), S.cnt2 pc :=
    Finset.sum_nonneg fun pc _ => by unfold cnt2; positivity
  have h1 : ∑ pc ∈ Finset.univ.filter (fun pc : Fin S.nPc2 =>
      S.rc (S.rk2 pc) = m ∧ (S.pcs2 pc).tail = false), S.cnt2 pc ≤
      193 * ∑ pc ∈ Finset.univ.filter (fun pc : Fin S.nPc2 =>
      S.rc (S.rk2 pc) = m ∧ (S.pcs2 pc).tail = false), S.cnt2 pc := by linarith
  have hcls := sr2h2md2_alg h1 h2 hT7 hST
    (sr2h2ms_A_nonneg _ _ _ _) (sr2h2ms_B_nonneg _ _) (Nat.cast_nonneg _) (sr2h2md2_AB _ _ _ _ _ _)
  -- class data
  have hugm : sr2plMoments.getD m.val (0, 0) ∈ sr2plMoments := by
    fin_cases m <;> simp [sr2plMoments]
  have hug : (sr2plMoments.getD m.val (0, 0)).1 = sr2h2msU m ∧
      (sr2plMoments.getD m.val (0, 0)).2 = sr2h2mfG m.val := by
    fin_cases m <;> exact ⟨rfl, rfl⟩
  have hg := sr2h2ld_g m
  have hX := S.sr2h2md2_X hS hM Bq _ hg.1 hg.2 hBq hBq0
  have hnR : (0 : ℝ) < E.x.n := by exact_mod_cast hn1
  have hend := sr2hr2_endpoints_le sr2pl_rootCharge_done hugm hn1
  rw [sr2h2md2_rhs E.x.n hnR _ _, hug.1, hug.2] at hend
  have he : 0 ≤ 3 - ((sr2h2mfG m.val : ℚ) : ℝ) + 1200001 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by linarith [hg.2]
  have h2n : (2 : ℝ) ^ ((Nat.log2 E.x.n : ℝ) * (3 - ((sr2h2mfG m.val : ℚ) : ℝ) + 1200001 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) ≤
      (E.x.n : ℝ) ^ (3 - ((sr2h2mfG m.val : ℚ) : ℝ) + 1200001 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    apply Real.rpow_le_rpow (by positivity) _ he
    exact_mod_cast Nat.log2_self_le (by omega : E.x.n ≠ 0)
  have hK : (2 : ℝ) ^ ((13 + 3 * M : ℕ) : ℝ) = 8192 * ((2 : ℝ) ^ (M : ℝ)) ^ 3 := by
    rw [Real.rpow_natCast, Real.rpow_natCast]; ring
  have hfin := sr2h2md2_fin hcls hX h2n (le_refl _) (sr2h2ms_Phi_nonneg _ _) (by positivity)
    (by positivity)
  rw [hK] at hfin
  have hK0 : (0 : ℝ) ≤ ((2 : ℝ) ^ (M : ℝ)) ^ 3 := by positivity
  calc _ ≤ 193 * 28 * 32 * (8192 * ((2 : ℝ) ^ (M : ℝ)) ^ 3) *
        ((E.x.n : ℝ) ^ (3 - ((sr2h2mfG m.val : ℚ) : ℝ) + 1200001 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) * sr2h2msPhi E.x.n (sr2h2msU m)) :=
        hfin
    _ ≤ 193 * 28 * 32 * (8192 * ((2 : ℝ) ^ (M : ℝ)) ^ 3) *
        (12 * (E.x.n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hend (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- **The width bounds at the root** (`sr2h2ln_base` at the root layout of a selection). -/
theorem sr2h2ld_root {nPools : ℕ} {orig : Fin S.nSub → Fin nPools} (hS : S.OK orig)
    (hM : 10 ^ 98 ≤ M) (hlo : srQWinLo2 E.x.n ≤ E.x.q) (hhi : E.x.q ≤ 16 * srQWinLo2 E.x.n) :
    let m := Nat.log2 E.x.n
    let Lr : ℝ := (sr2h2msL E.x.n : ℝ)
    let labS : ℝ := ((sr2hrdLay M E.x.n).labS : ℝ)
    let labT : ℝ := ((sr2hrdLay M E.x.n).labT : ℝ)
    let CJ0 : ℝ := (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub : ℝ)
    let CR0 : ℝ := (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n : ℝ)
    let μ : ℝ := ((max 1 (sr2lattMuTot (rootInstOfListInst E.x E.w)) : ℕ) : ℝ)
    let D : ℝ := (sr2h2lmD (sr2hrdLay M E.x.n) : ℝ)
    CJ0 * labS ≤ 130 * (2 : ℝ) ^ (M : ℝ) * sr2h2lnP m (799647887 / 2500000000 + 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) ∧
    ((2 : ℝ) ^ Lr + CR0) * labT ≤ 4 * (2 : ℝ) ^ (M : ℝ) * sr2h2lnP m 1 ∧
    labS ≤ (2 : ℝ) ^ (M : ℝ) * sr2h2lnP m (20647941 / 2500000000) ∧
    D ≤ (2 : ℝ) ^ (M : ℝ) * sr2h2lnP m (432668837 / 2500000000) ∧
    (E.x.n : ℝ) + E.x.q + 1 ≤ 19 * sr2h2lnP m 1 ∧
    1 / (2 : ℝ) ^ (Lr * (1 - 33 / 6250)) ≤ 2 * sr2h2lnP m (-(199401 / 200000 * (1 - 33 / 6250))) ∧
    μ ≤ 4 * sr2h2lnP m 2 ∧
    (E.x.n : ℝ) / E.x.q ≤ 4 * sr2h2lnP m (1 - 799647887 / 2500000000) ∧
    (199401 / 200000 : ℝ) * m - 1 ≤ Lr := by
  intro m Lr labS labT CJ0 CR0 μ D
  set n := E.x.n
  set lay := sr2hrdLay M n
  set B := sr2hplNB M n
  set bw := sr2hrtBw M
  have hn0 : 0 < n := S.hn
  have hM0 : 0 < M := by omega
  have hbw : 10 ^ 5 ≤ bw := by have := sr2hrt_bw_add M; simp only [bw]; omega
  have hbwM : bw ≤ M := sr2hrt_bw_le M
  have hnSub : 0 < S.nSub := Fin.pos (S.sub ⟨0, hn0⟩)
  have hL : Lr ≤ (199401 / 200000 : ℝ) * m := by
    have h := Nat.div_mul_le_self (m * 199401) 200000
    have h' : ((sr2h2msL n : ℕ) : ℝ) * 200000 ≤ (m : ℝ) * 199401 := by exact_mod_cast h
    simp only [Lr]; linarith
  have hLlo : (199401 / 200000 : ℝ) * m - 1 ≤ Lr := by
    have h := Nat.lt_div_mul_add (a := m * 199401) (b := 200000) (by norm_num)
    have h' : (m : ℝ) * 199401 < ((sr2h2msL n : ℕ) : ℝ) * 200000 + 200000 := by exact_mod_cast h
    simp only [Lr]; linarith
  have hΛ : ((B * bw : ℕ) : ℝ) ≤ (m : ℝ) + M := by
    have h1 := sr2hpl_nB_bw_le hM0 n
    have h2 : B * bw ≤ m + M := by rw [mul_comm]; exact h1
    exact_mod_cast h2
  have hn : (n : ℝ) ≤ 2 * (2 : ℝ) ^ (m : ℝ) := by
    have h := (Nat.lt_log2_self (n := n)).le
    have h' : (n : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast h
    rw [Real.rpow_natCast]; push_cast at h'; rw [pow_succ] at h'; linarith
  have hQe : ∀ x : ℕ, (x : ℝ) * 2500000000 ≤ (m : ℝ) * 799647887 →
      (m : ℝ) * 799647887 < (x : ℝ) * 2500000000 + 2500000000 →
      (2 : ℝ) ^ ((m : ℝ) * (799647887 / 2500000000) - 1) ≤ ((2 ^ x : ℕ) : ℝ) ∧
      ((2 ^ x : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * (799647887 / 2500000000)) := by
    intro x h1 h2
    rw [Nat.cast_pow, ← Real.rpow_natCast]; push_cast
    constructor <;> apply Real.rpow_le_rpow_of_exponent_le (by norm_num) <;> linarith
  have hW := hQe (srQWinExp2 n)
    (by have h := Nat.div_mul_le_self (m * 799647887) 2500000000
        have : ((srQWinExp2 n : ℕ) : ℝ) * 2500000000 ≤ ((m * 799647887 : ℕ) : ℝ) := by
          exact_mod_cast h
        push_cast at this; exact this)
    (by have h := Nat.lt_div_mul_add (a := m * 799647887) (b := 2500000000) (by norm_num)
        have : ((m * 799647887 : ℕ) : ℝ) < ((srQWinExp2 n : ℕ) : ℝ) * 2500000000 + 2500000000 := by
          exact_mod_cast h
        push_cast at this; exact this)
  have hqlo : (2 : ℝ) ^ ((m : ℝ) * (799647887 / 2500000000) - 1) ≤ (E.x.q : ℝ) := by
    refine hW.1.trans ?_
    have : srQWinLo2 n ≤ E.x.q := hlo
    unfold srQWinLo2 at this; exact_mod_cast this
  have hqhi : (E.x.q : ℝ) ≤ 16 * (2 : ℝ) ^ ((m : ℝ) * (799647887 / 2500000000)) := by
    have : E.x.q ≤ 16 * srQWinLo2 n := hhi
    unfold srQWinLo2 at this
    have h' : (E.x.q : ℝ) ≤ 16 * ((2 ^ srQWinExp2 n : ℕ) : ℝ) := by exact_mod_cast this
    exact h'.trans (mul_le_mul_of_nonneg_left hW.2 (by norm_num))
  have hSL : (sr2hpySL n : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * (799647887 / 2500000000)) := by
    unfold sr2hpySL
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h := Nat.div_mul_le_self (m * 799647887) 2500000000
    have h' : ((m * 799647887 / 2500000000 : ℕ) : ℝ) * 2500000000 ≤ (m : ℝ) * 799647887 := by
      exact_mod_cast h
    push_cast; linarith
  have hSub : (S.nSub : ℝ) ≤ 64 * (2 : ℝ) ^ ((m : ℝ) * (68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) := by
    have h := hS.hnSub
    have h' : (S.nSub : ℝ) ≤ 64 * ((2 ^ (m * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) : ℕ) : ℝ) := by exact_mod_cast h
    refine h'.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h2 := Nat.div_mul_le_self (m * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001) (10 ^ 98)
    have h2' : ((m * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98 : ℕ) : ℝ) * 10 ^ 98 ≤ (m : ℝ) * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 := by
      exact_mod_cast h2
    push_cast; linarith
  have hsrc : (lay.srcW : ℝ) ≤ (2 : ℝ) ^ (((B * bw : ℕ) : ℝ) * (1 - 799647887 / 2500000000)) := by
    have := sr2h2mw_srcW_le M n hbw; rw [sr2h2md2_p] at this; exact this
  have htgt : (lay.tgtW : ℝ) ≤ (2 : ℝ) ^ ((B * bw : ℕ) : ℝ) := by
    have h : (lay.tgtW : ℝ) ≤ ((2 ^ (B * bw) : ℕ) : ℝ) := by exact_mod_cast sr2h2mw_tgtW_le M n
    rw [Real.rpow_natCast]; push_cast at h ⊢; exact h
  have hlab : ∀ (q : ℚ) (X : ℕ), 0 ≤ q → X ≤ 2 ^ (B * sr2lakrW bw q) →
      (X : ℝ) ≤ (2 : ℝ) ^ (((B * bw : ℕ) : ℝ) * (q : ℝ)) := by
    intro q X hq hX
    have h1 : (X : ℝ) ≤ ((2 ^ (B * sr2lakrW bw q) : ℕ) : ℝ) := by exact_mod_cast hX
    refine h1.trans ?_
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h2 : (sr2lakrW bw q : ℚ) ≤ bw * q := sr2hrnn_W_le bw hq
    have h3 : (sr2lakrW bw q : ℝ) ≤ (bw : ℝ) * (q : ℝ) := by exact_mod_cast h2
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  have hlS := hlab srCert2Primary.aff.y lay.labS (by norm_num [srCert2Primary])
    (sr2h2mw_labS_le M n hbw)
  have hlT := hlab srCert2Primary.aff.t lay.labT (by norm_num [srCert2Primary])
    (sr2h2mw_labT_le M n)
  have ey : ((srCert2Primary.aff.y : ℚ) : ℝ) = 20647941 / 2500000000 := by
    norm_num [srCert2Primary]
  have et : ((srCert2Primary.aff.t : ℚ) : ℝ) = 2994981 / 1000000000 := by
    norm_num [srCert2Primary]
  rw [ey] at hlS; rw [et] at hlT
  have hJ := sr2h2mw_CJ0_le lay (sr2hpySL n * S.nSub) S.nSub
  rw [Nat.mul_div_cancel _ hnSub] at hJ
  have hJ' : CJ0 * labS ≤ ((sr2hpySL n : ℝ) + 1) * ((S.nSub : ℝ) + (lay.srcW : ℝ)) := by
    have : ((sr2hpySL n + 1 : ℕ) : ℝ) = (sr2hpySL n : ℝ) + 1 := by push_cast; ring
    rw [← this]
    simp only [CJ0, labS]
    unfold sr2h2mtCJ0
    rw [Nat.mul_div_cancel _ hnSub]
    exact hJ
  have hR := sr2h2mw_CR0_le lay n
  have hμ : μ ≤ (n : ℝ) ^ 2 := by
    have h1 : sr2lattMuTot (rootInstOfListInst E.x E.w) ≤ n * n := by
      unfold sr2lattMuTot
      calc ∑ v : Fin n, ∑ j : Fin n, ((rootInstOfListInst E.x E.w).L v j).card
          ≤ ∑ _v : Fin n, n := Finset.sum_le_sum fun v _ => (rootInstOfListInst E.x E.w).hcapB v
        _ = n * n := by simp
    have h2 : max 1 (sr2lattMuTot (rootInstOfListInst E.x E.w)) ≤ n * n :=
      max_le (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hn0.ne' hn0.ne')) h1
    have : μ ≤ ((n * n : ℕ) : ℝ) := by simp only [μ]; exact_mod_cast h2
    rw [sq]; push_cast at this ⊢; exact this
  have hD := sr2h2lc_D_le M n hbw
  have hb := sr2h2ln_base (m := m) (M := M) (Lr := Lr) (Λ := ((B * bw : ℕ) : ℝ)) (n := (n : ℝ))
    (q := (E.x.q : ℝ)) (SL := (sr2hpySL n : ℝ)) (nSub := (S.nSub : ℝ)) (srcW := (lay.srcW : ℝ))
    (tgtW := (lay.tgtW : ℝ)) (labS := labS) (labT := labT) (CJ0 := CJ0) (CR0 := CR0) (μ := μ)
    (D := D) (Nat.cast_nonneg _) hL hLlo hΛ hn hqlo hqhi hSL hSub hsrc htgt hlS hlT hD hJ' hR hμ
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2, hLlo⟩

end Sr2hpySel


/-- Exponent checks of the local-steps clause. -/
theorem sr2h2ld_exps {g0 g1 : ℝ} (hg0 : 467 / 10000 ≤ g0) (hg1 : 0 ≤ g1) :
    (11 / 5 : ℝ) ≤ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) ∧
    (3 - 799647887 / 2500000000 + 432668837 / 2500000000 : ℝ) ≤
      ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) ∧
    (2 + (799647887 / 2500000000 + 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) -
        199401 / 200000 * (1 - ((sr2h2msU 0 : ℚ) : ℝ)) * (79 / 250) +
        (7 / 10 ^ 93 - (1 - 1 / 10 ^ 92) * g0) + 1 / 10 ^ 7 : ℝ) ≤ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) ∧
    (2 + (799647887 / 2500000000 + 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) -
        199401 / 200000 * (1 - ((sr2h2msU 1 : ℚ) : ℝ)) * (79 / 250) +
        (7 / 10 ^ 93 - (1 - 1 / 10 ^ 92) * g1) + 1 / 10 ^ 7 : ℝ) ≤ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) := by
  have eb : ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) = 142660419 / 50000000 + 1200001 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    norm_num [srPrimaryBill2, sr2hb2Delta]
  have e0 : ((sr2h2msU 0 : ℚ) : ℝ) = 340689183881 / 500000000000 := by
    norm_num [sr2h2msU, srCert2Primary]
  have e1 : ((sr2h2msU 1 : ℚ) : ℝ) = 4569599801 / 10000000000 := by
    norm_num [sr2h2msU, srCert2Primary]
  rw [eb, e0, e1]
  refine ⟨by norm_num, by norm_num, by nlinarith, by nlinarith⟩

set_option maxHeartbeats 3200000 in
/-- **The local-steps clause** of the merged debit certificate. -/
theorem sr2h2f_loc_done : stub_pi% @sr2h2f_loc.stmt := by
  intro M hM
  refine ⟨1, 2 ^ (2 ^ (55 + 3 * M)), ?_⟩
  intro k hk N0 kThreshNum planNeed E hN1 hN0 hOk nPools p S orig Ad hC
  have hnN : 2 ^ (2 ^ (55 + 3 * M)) ≤ E.x.n := le_trans hN1 hOk.hN0
  have hn0 : E.x.n ≠ 0 := by
    have : 0 < 2 ^ (2 ^ (55 + 3 * M)) := by positivity
    omega
  have hn1 : 1 ≤ E.x.n := Nat.one_le_iff_ne_zero.2 hn0
  have hlgB : 2 ^ (55 + 3 * M) ≤ Nat.log2 E.x.n := (Nat.le_log2 hn0).2 hnN
  have h31 : 55 ≤ 2 ^ (55 + 3 * M) :=
    le_trans (by norm_num) (Nat.lt_two_pow_self (n := 55 + 3 * M)).le
  have hL1 : 1 ≤ sr2h2msL E.x.n := by
    show 1 ≤ Nat.log2 E.x.n * 199401 / 200000
    exact (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
  have hS : S.OK orig := hC.1
  have hph : Sr2h2sPhase S orig := hC.2.1
  have hT : Sr2hrdTB M E S.sub S.srk S.φ := hC.2.2.2
  have h_lhs := S.sr2h2ld_lhs hOk.hq p orig Ad
  have h_bR := S.sr2h2ls_bR hS hT hM hL1
  have h_PM := S.sr2h2ls_PM hS hT hM
  have h_t2 := S.sr2h2ld_test hOk.hwinLo hOk.hq hph
  have hc0 := S.sr2h2ld_cnt hC hM hL1 0 hn1
  have hc1 := S.sr2h2ld_cnt hC hM hL1 1 hn1
  obtain ⟨Bq0, hsec0, hBq0⟩ := sr2h2mf_Bq hM E.x.n 0 (by norm_num)
  obtain ⟨Bq1, hsec1, hBq1⟩ := sr2h2mf_Bq hM E.x.n 1 (by norm_num)
  have hBq00 : (0 : ℝ) ≤ (Bq0 : ℝ) := by
    refine le_trans (Finset.sum_nonneg fun c _ => ?_) (hsec0 0 0)
    split_ifs
    · exact sr2lateSec_nonneg _ c
    · exact le_rfl
  have hBq10 : (0 : ℝ) ≤ (Bq1 : ℝ) := by
    refine le_trans (Finset.sum_nonneg fun c _ => ?_) (hsec1 0 0)
    split_ifs
    · exact sr2lateSec_nonneg _ c
    · exact le_rfl
  have hCl0 : ((sr2hrdCls M E S.sub 0 S.φ : ℚ) : ℝ) ≤
      28 * (((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT : ℕ) : ℝ) * (Bq0 : ℝ) := by
    have h := S.sr2h2ld_T7 hT 0 Bq0 hsec0
    exact le_of_le_of_eq h (by ring)
  have hCl1 : ((sr2hrdCls M E S.sub 1 S.φ : ℚ) : ℝ) ≤
      28 * (((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT : ℕ) : ℝ) * (Bq1 : ℝ) := by
    have h := S.sr2h2ld_T7 hT 1 Bq1 hsec1
    exact le_of_le_of_eq h (by ring)
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := S.sr2h2ld_root hS hM hOk.hwinLo hOk.hwinHi
  set lg := Nat.log2 E.x.n
  set K := (2 : ℝ) ^ (M : ℝ)
  set b := ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ)
  set Nb := (E.x.n : ℝ) ^ b
  have hb0 : 0 ≤ b := by simp only [b]; norm_num [srPrimaryBill2, sr2hb2Delta]
  have h2n : (2 : ℝ) ^ (lg : ℝ) ≤ (E.x.n : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.log2_self_le hn0
  have hPb : ∀ r : ℝ, r ≤ b → sr2h2lnP lg r ≤ Nb := fun r hr =>
    (sr2h2ln_P_mono lg hr).trans (sr2h2ln_P_le lg h2n hb0)
  have hgl := (Rat.cast_le (K := ℝ)).2 sr2h2ld_gain_lo
  push_cast at hgl
  have hg1 := Sr2hpySel.sr2h2ld_g 1
  obtain ⟨x1, x2, x3, x4⟩ := sr2h2ld_exps (g0 := ((sr2h2mfG 0 : ℚ) : ℝ))
    (g1 := ((sr2h2mfG 1 : ℚ) : ℝ)) hgl hg1.1
  have hK1 : (1 : ℝ) ≤ K := sr2h2mu_one_le (Nat.cast_nonneg _)
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hlS0 : (0 : ℝ) ≤ ((sr2hrdLay M E.x.n).labS : ℝ) := Nat.cast_nonneg _
  have hlT0 : (0 : ℝ) ≤ ((sr2hrdLay M E.x.n).labT : ℝ) := Nat.cast_nonneg _
  have hJ0 : (0 : ℝ) ≤ (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub : ℝ) :=
    Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n : ℝ) := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ (sr2h2lmD (sr2hrdLay M E.x.n) : ℝ) := Nat.cast_nonneg _
  have hμ0 : (0 : ℝ) ≤ ((max 1 (sr2lattMuTot (rootInstOfListInst E.x E.w)) : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ (E.x.n : ℝ) + E.x.q + 1 := by positivity
  have hnq0 : (0 : ℝ) ≤ (E.x.n : ℝ) / E.x.q := by positivity
  have hNb0 : 0 ≤ Nb := by simp only [Nb]; positivity
  have hK3 : (0 : ℝ) ≤ K ^ 3 := by positivity
  have hnu := sr2h2md2_nu
  have ha := sr2h2ln_an r1 r2 r3 r4 r5 r6 hlS0 hlT0 hJ0 hR0 hD0 hQ0
  have ha' : ((E.x.n : ℝ) + E.x.q + 1) *
      (sr2h2lcAn E.x.n (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub)
          (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n) *
        (2 * (((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT : ℕ) : ℝ) *
          (sr2h2lmD (sr2hrdLay M E.x.n) : ℝ))) ≤ 158384 * K ^ 3 * Nb := by
    refine le_trans (le_of_eq ?_) (ha.trans (mul_le_mul_of_nonneg_left (hPb _ x1)
      (mul_nonneg (by norm_num) hK3)))
    unfold sr2h2lcAn; rw [hnu]; push_cast; ring
  have hbt : ∀ (mm : Fin 2) (Bq : ℚ), (Bq : ℝ) ≤ 3 * (2 : ℝ) ^ ((7 / 10 ^ 93 : ℝ) * ((lg : ℝ) + M)) *
        (2 : ℝ) ^ (-((1 - 1 / 10 ^ 92 : ℝ) * ((sr2h2mfG mm.val : ℚ) : ℝ) * (lg : ℝ))) →
      0 ≤ (Bq : ℝ) →
      (2 + (799647887 / 2500000000 + 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) -
        199401 / 200000 * (1 - ((sr2h2msU mm.val : ℚ) : ℝ)) * (79 / 250) +
        (7 / 10 ^ 93 - (1 - 1 / 10 ^ 92) * ((sr2h2mfG mm.val : ℚ) : ℝ)) + 1 / 10 ^ 7 : ℝ) ≤ b →
      ((E.x.n : ℝ) + E.x.q + 1) *
          sr2h2lcAt E.x.n (sr2h2msU mm.val)
            (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub)
            (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n) *
        (28 * (((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT : ℕ) : ℝ) * (Bq : ℝ)) ≤
        3319680 * K ^ 3 * Nb := by
    intro mm Bq hBq hBq0 hx
    have hu0 : (0 : ℝ) ≤ ((sr2h2msU mm.val : ℚ) : ℝ) := by exact_mod_cast sr2h2ms_U_nonneg _
    have hu1 : ((sr2h2msU mm.val : ℚ) : ℝ) ≤ 1 := by exact_mod_cast Sr2hpySel.sr2h2lc_U_le _
    have hLm : ((sr2h2msL E.x.n : ℕ) : ℝ) ≤ (lg : ℝ) := by
      have : sr2h2msL E.x.n ≤ lg := by
        show Nat.log2 E.x.n * 199401 / 200000 ≤ lg
        exact Nat.div_le_of_le_mul (by omega)
      exact_mod_cast this
    have h := sr2h2ln_at (g := ((sr2h2mfG mm.val : ℚ) : ℝ)) hu0 hu1 (Nat.cast_nonneg _) hLm r9 r1 r2 r5 hBq hlS0 hlT0 hJ0
      hR0 hQ0 hBq0
    refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_left (hPb _ hx)
      (mul_nonneg (by norm_num) hK3)))
    unfold sr2h2lcAt; push_cast; ring
  have hb0' := hbt 0 Bq0 hBq0 hBq00 x3
  have hb1' := hbt 1 Bq1 hBq1 hBq10 x4
  have hc := sr2h2ln_mu r4 r5 r6 r7 hμ0 hD0 hQ0
  have hc' : ((E.x.n : ℝ) + E.x.q + 1) *
      (8 * ((max 1 (sr2lattMuTot (rootInstOfListInst E.x E.w)) : ℕ) : ℝ) *
        (sr2h2lmD (sr2hrdLay M E.x.n) : ℝ) /
          (2 : ℝ) ^ ((sr2h2msL E.x.n : ℝ) * ((1 - srNu2 : ℚ) : ℝ))) ≤ 1216 * K * Nb := by
    rw [hnu]
    exact hc.trans (mul_le_mul_of_nonneg_left (hPb _ x1) (mul_nonneg (by norm_num) hK0))
  have hd := sr2h2ln_iw r4 r7 r8 hμ0 hD0 hnq0
  have hd' := hd.trans (mul_le_mul_of_nonneg_left (hPb _ x2) (mul_nonneg (by norm_num) hK0))
  have hfin := sr2h2ld_fin h_lhs h_bR (by linarith) h_t2 hc0 hc1 hCl0 hCl1 ha' hb0' hb1' hc' hd'
    le_rfl hQ0 (sr2h2lc_At_nonneg _ _ _ _) (sr2h2lc_At_nonneg _ _ _ _) hnq0
    (mul_nonneg hμ0 hD0) hK1 hNb0
  refine hfin.trans (mul_le_mul_of_nonneg_right ?_ hNb0)
  have h1 : (2 : ℝ) ^ 55 * K ^ 3 = ((2 ^ (55 + 3 * M) : ℕ) : ℝ) := by
    simp only [K]; rw [Real.rpow_natCast]; push_cast; ring
  have h2 : ((2 ^ (55 + 3 * M) : ℕ) : ℝ) ≤ ((lg + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 ^ (55 + 3 * M) ≤ lg + 1)
  have h3 : ((lg + 1 : ℕ) : ℝ) ≤ ((lg + 1 : ℕ) : ℝ) ^ k := by
    have : (1 : ℝ) ≤ ((lg + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ lg + 1)
    calc ((lg + 1 : ℕ) : ℝ) = ((lg + 1 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ this hk
  rw [h1]; exact h2.trans h3

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage G: pure facts of the bins (`ModSr2Hub2PlanQCoreGMath`)

Prefix `sr2h2qcgm`. Pieces of `sr2h2qcg_ok` (ModSr2Hub2PlanQCoreGStubs) that hold for every
geometry `G : Sr2hpGeo`:

* `sr2h2qcgm_donors_nodup`, `sr2h2qcgm_donors_mem`: the fields `hnd`, `hen` of
  `Sr2HubBin.Ok` for `G.binRec Ab b`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hpGeo E nPools)

/-- The donors of an outer bin are distinct. -/
theorem sr2h2qcgm_donors_nodup (b : Fin G.nOuter) : (G.donors b).Nodup := by
  unfold Sr2hpGeo.donors
  refine List.nodup_flatMap.2 ⟨fun v _ => ?_, ?_⟩
  · exact ((List.nodup_finRange _).filter _).map fun j₁ j₂ h => by
      simpa using congrArg Prod.snd h
  · refine (List.nodup_finRange E.x.n).pairwise_of_forall_ne fun v₁ _ v₂ _ hne => ?_
    rw [Function.onFun, List.disjoint_left]
    intro x h₁ h₂
    simp only [List.mem_map] at h₁ h₂
    obtain ⟨j₁, -, rfl⟩ := h₁
    obtain ⟨j₂, -, h⟩ := h₂
    exact hne (congrArg Prod.fst h).symm

/-- A cell is a donor of `b` iff its `L` cell in the bin's instance is nonempty. -/
theorem sr2h2qcgm_donors_mem (b : Fin G.nOuter) (bj : Fin E.x.n × Fin E.x.n) :
    bj ∈ G.donors b ↔ ((G.binInst b).L bj.1 bj.2).Nonempty := by
  unfold Sr2hpGeo.donors
  simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, List.mem_filter,
    decide_eq_true_eq, true_and]
  constructor
  · rintro ⟨v, j, hj, rfl⟩; exact hj
  · intro h; exact ⟨bj.1, bj.2, h, rfl⟩

/-- The `hnd`/`hen` fields for the bin records. -/
theorem sr2h2qcgm_binRec_donors (Ab : Sr2hpAddr E G) (b : Fin G.nOuter) :
    (G.binRec Ab b).donors.Nodup ∧
      ∀ bj : Fin E.x.n × Fin E.x.n, bj ∈ (G.binRec Ab b).donors ↔
        ((G.binRec Ab b).inst.L bj.1 bj.2).Nonempty :=
  ⟨sr2h2qcgm_donors_nodup G b, sr2h2qcgm_donors_mem G b⟩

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
# Hub planner core, stage B: the mass-table writer (`ModSr2Hub2PlanQCoreBMass`)

Prefix `sr2h2qcBm`. **`sr2h2qcB_mass_done : type_of% @sr2h2qcB_mass`.**

The code is `[wrap, outer, inner, div, pow2, log2]`, where `[outer, …]` is the affine mass writer
`sr2lake0mCode` (ModSr2LayAffineKindRamE0MDone, generic in the layout through its context
`sr2lake0mCtx`). `wrap` calls it with the 16 arguments it reads (`numR` at 1, `numJ` at 3,
`L_OFF` at 9, `nP` at 11, the pool map `SUB` at 12, `LAY` at 14, `MT = OUT` at 15) and returns
`OUT + labS · labT + 1`.

* Need: word and cells `numR·numJ·2^w + 2 (nP + numR + numJ) + nB·W + 2 labS·labT + 50`, depth 3
  (`lOff (numR·numJ) ≤ numR·numJ·2^w` by `hl_len`).
* Time: `sr2lake0mT c + 310 ≤ (1000 W + 3000) · X · (log₂ n + 1)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. The need -/

/-- The `n`-part of the need. -/
noncomputable def sr2h2qcBmF (M n : ℕ) : ℕ :=
  sr2h2qcBfW M * sr2hplNB M n + 2 * ((sr2hrdLay M n).labS * (sr2hrdLay M n).labT) + 50

/-- The need, in `[n, nP, numR, numI, numJ, 2^w]`. -/
noncomputable def sr2h2qcBmNeed (M : ℕ) (ps : List ℕ) : Need :=
  ⟨ps.getD 2 0 * ps.getD 4 0 * ps.getD 5 0 + 2 * (ps.getD 1 0 + ps.getD 2 0 + ps.getD 4 0) +
      sr2h2qcBmF M (ps.getD 0 0),
    ps.getD 2 0 * ps.getD 4 0 * ps.getD 5 0 + 2 * (ps.getD 1 0 + ps.getD 2 0 + ps.getD 4 0) +
      sr2h2qcBmF M (ps.getD 0 0), 3⟩

theorem sr2h2qcBm_need_poly {M : ℕ} (hM : 0 < M) : PolyNeedN (sr2h2qcBmNeed M) := by
  have hF : Sr2lakrvPB (sr2h2qcBmF M) :=
    sr2lakrv_pb_add (sr2lakrv_pb_add (sr2h2qcBf_nB_pb hM _)
      (sr2lakrv_pb_mul (sr2lakrv_pb_const 2) (sr2h2qcBf_lab_pb hM))) (sr2lakrv_pb_const 50)
  exact sr2h2qcBf_polyN hF 3 fun ps => ⟨le_rfl, le_rfl, le_rfl⟩

/-! ## 2. The `L` offsets -/

theorem sr2h2qcBm_lOff_le {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) : ∀ k ≤ numR * numJ, csr.lOff k ≤ k * 2 ^ w := by
  intro k
  induction k with
  | zero => intro _; rw [csr.hlOff_zero]; simp
  | succ k ih =>
    intro hk
    have hk' : k < numR * numJ := by omega
    have hJ : 0 < numJ := by
      rcases Nat.eq_zero_or_pos numJ with h | h
      · rw [h, mul_zero] at hk'; omega
      · exact h
    have hv : k / numJ < numR := by
      rw [Nat.div_lt_iff_lt_mul hJ]; exact hk'
    have hj : k % numJ < numJ := Nat.mod_lt _ hJ
    have he : k / numJ * numJ + k % numJ = k := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod k numJ
    have hl := csr.hl_len ⟨k / numJ, hv⟩ ⟨k % numJ, hj⟩
    simp only at hl
    rw [he] at hl
    have hm := csr.hlOff_mono k hk'
    have := ih hk'.le
    rw [Nat.succ_mul]
    omega

/-! ## 3. The code -/

/-- The 16 arguments of the affine mass writer. -/
def sr2h2qcBmArgs : List Expr :=
  [k 0, v 2, k 0, v 3, k 0, k 0, k 0, k 0, k 0, v 4, k 0, v 1, v 5, k 0, v 6, v 7]

/-- The result `OUT + labS · labT + 1`. -/
def sr2h2qcBmRet : Expr := v 7 +' (.load (v 6 +' k 18) *' .load (v 6 +' k 19)) +' k 1

/-- The wrapper. Locals `0 n, 1 nP, 2 numR, 3 numJ, 4 L_OFF, 5 SUB, 6 LAY, 7 OUT, 8 junk`. -/
def sr2h2qcBmBody (o : ℕ) : Stmt := .call (o + 1) sr2h2qcBmArgs 8 ;; .set 0 sr2h2qcBmRet

/-- **The code** `[wrap, outer, inner, div, pow2, log2]`. -/
def sr2h2qcBmCode (o : ℕ) : List Stmt := sr2h2qcBmBody o :: sr2lake0mCode (o + 1)

/-! ## 4. The wrapper meets -/

theorem sr2h2qcBm_seg_left {μ : ℕ → ℤ} {a : ℕ} {l₁ l₂ : List ℤ} (h : Seg μ a (l₁ ++ l₂)) :
    Seg μ a l₁ := fun i hi => by
  have := h i (by simp; omega)
  rwa [List.getElem_append_left hi] at this

theorem sr2h2qcBm_rec_len (M n nP : ℕ) :
    (sr2h2qcBRec M n nP).length = (sr2lakqLay (sr2hrdLay M n)).length + 5 := by
  simp [sr2h2qcBRec, sr2h2qcBSc]

theorem sr2h2qcBm_mass_len (M n : ℕ) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) :
    (sr2lakqMass (sr2hrdLay M n) inst π).length =
      (sr2hrdLay M n).labS * (sr2hrdLay M n).labT + 1 := by
  simp [sr2lakqMass]

section Meets

variable {M : ℕ} {Prog : Program} {o : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The wrapper meets** at the exact time `sr2lake0mT c + 310`. -/
theorem sr2h2qcBm_meets (hAt : sr2hbAt Prog o (sr2h2qcBmCode o)) (lim : Limits) (d n : ℕ)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (μ : ℕ → ℤ) (csr : SrListCsr inst μ) (SUB LAY OUT : ℕ)
    (hlo : csr.L_OFF + numR * numJ + 1 ≤ OUT)
    (hlr : ∀ p < csr.lOff (numR * numJ),
      0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (hsub : ∀ j : Fin numJ, μ (SUB + j.val) = ((π j).val : ℤ)) (hsubO : SUB + numJ ≤ OUT)
    (hseg : Seg μ LAY (sr2h2qcBRec M n nP)) (hlayO : LAY + (sr2h2qcBRec M n nP).length ≤ OUT)
    (hok : (sr2h2qcBmNeed M [n, nP, numR, numI, numJ, 2 ^ w]).Ok lim OUT d) :
    Meets lim Prog (o + 0) d [(n : ℤ), (nP : ℤ), (numR : ℤ), (numJ : ℤ), (csr.L_OFF : ℤ),
        (SUB : ℤ), (LAY : ℤ), (OUT : ℤ)] μ
      (sr2lake0mT (sr2lake0mCtx (sr2hrdLay M n) inst csr π SUB LAY OUT) + 310)
      fun r μ' => r = ((OUT + (sr2lakqMass (sr2hrdLay M n) inst π).length : ℕ) : ℤ) ∧
        Seg μ' OUT (sr2lakqMass (sr2hrdLay M n) inst π) ∧ ∀ a < OUT, μ' a = μ a := by
  set lay := sr2hrdLay M n with hlayd
  set c := sr2lake0mCtx lay inst csr π SUB LAY OUT with hc
  have hp0 : Prog[o + 0]? = some (sr2h2qcBmBody o) := by
    have := hAt 0 (by simp [sr2h2qcBmCode]); simpa [sr2h2qcBmCode] using this
  have hcode : ∀ j < (sr2lake0mCode (o + 1)).length,
      Prog[o + 1 + j]? = (sr2lake0mCode (o + 1))[j]? := fun j hj => by
    have := hAt (j + 1) (by simp only [sr2h2qcBmCode, List.length_cons]; omega)
    rw [show o + 1 + j = o + (j + 1) by omega, this, List.getElem?_eq_getElem hj]
    simp [sr2h2qcBmCode]
  have hlen28 := sr2lakqep_lay_len lay
  have hrl := sr2h2qcBm_rec_len M n nP
  have hsegL : Seg μ LAY (sr2lakqLay lay) := sr2h2qcBm_seg_left hseg
  have hdr : ∀ i, i < 28 → μ (LAY + i) = (((sr2lakqHdr lay).getD i 0 : ℕ) : ℤ) := fun i hi =>
    sr2lakqep_hdr hsegL hi
  have hS1 := sr2h2qcBf_labS_pos M n
  have hT1 := sr2h2qcBf_labT_pos M n
  have hSle := sr2h2qcBf_labS_le M n
  have hTle := sr2h2qcBf_labT_le M n
  have hxx := sr2h2qcBf_xS_xT M n
  rw [Nat.mul_comm] at hxx
  rw [← hlayd] at hS1 hT1 hSle hTle hxx hrl
  have hloL := sr2h2qcBm_lOff_le csr _ le_rfl
  obtain ⟨hw, hcl, hsw, hdp⟩ := hok
  simp only [sr2h2qcBmNeed, sr2h2qcBmF, List.getD_cons_succ, List.getD_cons_zero] at hw hcl hdp
  rw [← hlayd] at hw hcl
  generalize hMM : lay.labS * lay.labT = MM at hw hcl hSle hTle
  generalize hRJ : numR * numJ = RJ at hw hcl hloL hlo
  generalize hRJW : RJ * 2 ^ w = RJW at hw hcl hloL
  generalize hNW : sr2h2qcBfW M * sr2hplNB M n = NW at hw hcl hxx
  have hW : ∀ x : ℕ, x ≤ RJW + 2 * (nP + numR + numJ) + (NW + 2 * MM + 50) →
      (x : ℤ) ≤ lim.word := fun x hx => le_trans (by exact_mod_cast hx) hw
  have hH : Sr2lake0mH c lim.word lim.space :=
    { labS1 := hS1
      labT1 := hT1
      lay := by show LAY + 27 ≤ OUT; omega
      pool := by show SUB + numJ ≤ OUT; omega
      loff := by show csr.L_OFF + numR * numJ < OUT; rw [hRJ]; omega
      mt := le_rfl
      sp := by
        show OUT + lay.labS * lay.labT + 1 + 46 + nP + numR ≤ lim.space
        omega
      sw := hsw
      pj := fun j hj => by
        show (if h : j < numJ then (π ⟨j, h⟩).val else 0) < nP
        rw [dif_pos (show j < numJ from hj)]; exact (π _).isLt
      mono := fun k hk' => csr.hlOff_mono k hk'
      lo_le := by show csr.lOff (numR * numJ) ≤ lim.space; rw [hRJ]; omega
      wS := hW _ (by show 2 * nP + (lay.US + lay.OS + lay.FS) + lay.labS + 2 ≤ _; omega)
      wT := hW _ (by show 2 * numR + (lay.UT + lay.OT + lay.FT) + lay.labT + 2 ≤ _; omega)
      wJ := hW _ (by show numJ + 1 ≤ _; omega) }
  have hM : Sr2lake0mM c μ :=
    { labS := by have h := hdr 18 (by norm_num); simp [sr2lakqHdr] at h; exact h
      labT := by have h := hdr 19 (by norm_num); simp [sr2lakqHdr] at h; exact h
      US := by have h := hdr 21 (by norm_num); simp [sr2lakqHdr] at h; exact h
      OS := by have h := hdr 22 (by norm_num); simp [sr2lakqHdr] at h; exact h
      FS := by have h := hdr 23 (by norm_num); simp [sr2lakqHdr] at h; exact h
      UT := by have h := hdr 24 (by norm_num); simp [sr2lakqHdr] at h; exact h
      OT := by have h := hdr 25 (by norm_num); simp [sr2lakqHdr] at h; exact h
      FT := by have h := hdr 26 (by norm_num); simp [sr2lakqHdr] at h; exact h
      pool := fun j hj => by
        show μ (SUB + j) = ((if h : j < numJ then (π ⟨j, h⟩).val else 0 : ℕ) : ℤ)
        rw [dif_pos (show j < numJ from hj)]; exact hsub ⟨j, hj⟩
      loff := fun k hk' => csr.hlOff_mem k hk' }
  have hm := sr2lake0m_meets (lim := lim) (P := Prog) (base := o + 1) (dp := d + 1) hcode hH hM
    (args := [0, (numR : ℤ), 0, (numJ : ℤ), 0, 0, 0, 0, 0, (csr.L_OFF : ℤ), 0, (nP : ℤ),
      (SUB : ℤ), 0, (LAY : ℤ), (OUT : ℤ)])
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega)
  have hLS : μ (LAY + 18) = lay.labS := hM.labS
  have hLT : μ (LAY + 19) = lay.labT := hM.labT
  have hlenM := sr2h2qcBm_mass_len M n inst π
  rw [← hlayd] at hlenM
  have hlr' : ∀ p < csr.lOff (numR * numJ),
      0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ) := hlr
  refine Meets.of_body hp0 ?_
  unfold sr2h2qcBmBody
  refine Ends.callToThen hm (fun r μ' hR => ?_) ?_ (by omega) ?_
  · obtain ⟨h1, h2, h3⟩ := hR
    have hMT : c.MT = OUT := rfl
    have hcM : c.M = lay.labS * lay.labT := rfl
    have hcR : c.numR = numR := rfl
    rw [hMT] at h1 h2 h3
    rw [hcM, hcR] at h1 h2
    have hLS' : μ' (LAY + 18) = lay.labS := by rw [h3 _ (by omega)]; exact hLS
    have hLT' : μ' (LAY + 19) = lay.labT := by rw [h3 _ (by omega)]; exact hLT
    refine Ends.setTo ((OUT + lay.labS * lay.labT + 1 : ℕ) : ℤ) ?_ ?_ ?_
    · dsimp only
      refine ⟨?_, fun i hi => ?_, h3⟩
      · simp only [frame, setLocal, List.getD_cons_zero, hlenM]; push_cast; ring
      rw [hlenM] at hi
      by_cases hi' : i < lay.labS * lay.labT
      · have e : μ' (OUT + i) = (c.acc numR 0 i : ℤ) := h1 i hi'
        rw [e, (sr2lake0m_acc_eq hlr' SUB LAY OUT i hT1 :
          c.acc numR 0 i = sr2lattMu lay inst π (i / lay.labT) (i % lay.labT))]
        simp [sr2lakqMass, List.getElem_append, hi']
      · have hiM : i = lay.labS * lay.labT := by omega
        subst hiM
        have e : μ' (OUT + lay.labS * lay.labT) = ((max 1 (c.tot numR 0) : ℕ) : ℤ) := h2
        rw [(sr2lake0m_tot_eq' hlr' SUB LAY OUT : c.tot numR 0 = sr2lattMuTot inst)] at e
        rw [e]
        simp [sr2lakqMass, List.getElem_append]
    · have hA : ∀ x : ℕ, x ≤ lim.space → |(x : ℤ)| ≤ lim.word := fun x hx => by
        rw [abs_of_nonneg (by positivity)]; exact le_trans (by exact_mod_cast hx) hsw
      have e18 : ((LAY : ℤ) + 18).toNat = LAY + 18 := by omega
      have e19 : ((LAY : ℤ) + 19).toNat = LAY + 19 := by omega
      simp only [sr2h2qcBmRet, Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, Limits.Addr,
        true_and, setLocal, List.getD_cons_succ, List.getD_cons_zero, Nat.cast_ofNat, e18, e19,
        hLS', hLT']
      have hcl' : OUT + lay.labS * lay.labT + 1 ≤ lim.space := by rw [hMM]; omega
      have hZ : (OUT : ℤ) + (lay.labS : ℤ) * (lay.labT : ℤ) + 1 ≤ (lim.space : ℤ) := by
        exact_mod_cast hcl'
      have hS0 : (1 : ℤ) ≤ (lay.labS : ℤ) := by exact_mod_cast hS1
      have hT0 : (1 : ℤ) ≤ (lay.labT : ℤ) := by exact_mod_cast hT1
      have hSZ : (lay.labS : ℤ) ≤ (lay.labS : ℤ) * (lay.labT : ℤ) := by
        exact_mod_cast Nat.le_mul_of_pos_right _ hT1
      have hTZ : (lay.labT : ℤ) ≤ (lay.labS : ℤ) * (lay.labT : ℤ) := by
        exact_mod_cast Nat.le_mul_of_pos_left _ hS1
      have hLZ : (LAY : ℤ) + 19 < (lim.space : ℤ) := by
        have : LAY + 19 < lim.space := by omega
        exact_mod_cast this
      refine ⟨?_, by push_cast; ring⟩
      simp only [abs_le]
      repeat' apply And.intro
      all_goals omega
    · simp [sr2h2qcBmRet, sr2h2qcBmArgs, Expr.cost]
      omega
  · simp [sr2h2qcBmArgs, Expr.Safe, Expr.val, frame]
    have : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
    omega
  · simp [sr2h2qcBmArgs, Expr.cost]
    omega

end Meets

/-! ## 5. Time and the contract -/

theorem sr2h2qcBm_T_le {M : ℕ} (hM : 0 < M) (n : ℕ) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (SUB LAY OUT : ℕ) :
    sr2lake0mT (sr2lake0mCtx (sr2hrdLay M n) inst csr π SUB LAY OUT) + 310 ≤
      (1000 * sr2h2qcBfW M + 3000) * (numR * numJ + numR + n + nP +
        (sr2hrdLay M n).labS * (sr2hrdLay M n).labT + 1) * (Nat.log2 n + 1) ^ 1 := by
  have h := sr2lake0m_T_le (sr2lake0mCtx (sr2hrdLay M n) inst csr π SUB LAY OUT)
  have hxx := sr2h2qcBf_xS_xT M n
  have hnB := sr2h2qcBf_nB_le M n hM
  have e1 : (sr2lake0mCtx (sr2hrdLay M n) inst csr π SUB LAY OUT).M =
      (sr2hrdLay M n).labS * (sr2hrdLay M n).labT := rfl
  have e2 : (sr2lake0mCtx (sr2hrdLay M n) inst csr π SUB LAY OUT).xS +
      (sr2lake0mCtx (sr2hrdLay M n) inst csr π SUB LAY OUT).xT =
      (sr2hrdLay M n).US + (sr2hrdLay M n).OS + (sr2hrdLay M n).FS + ((sr2hrdLay M n).UT +
        (sr2hrdLay M n).OT + (sr2hrdLay M n).FT) := rfl
  have e3 : (sr2lake0mCtx (sr2hrdLay M n) inst csr π SUB LAY OUT).nP = nP := rfl
  have e4 : (sr2lake0mCtx (sr2hrdLay M n) inst csr π SUB LAY OUT).numR = numR := rfl
  have e5 : (sr2lake0mCtx (sr2hrdLay M n) inst csr π SUB LAY OUT).numJ = numJ := rfl
  rw [e1, e3, e4, e5] at h
  rw [hxx] at e2
  generalize sr2lake0mT (sr2lake0mCtx (sr2hrdLay M n) inst csr π SUB LAY OUT) = T at h ⊢
  generalize (sr2lake0mCtx (sr2hrdLay M n) inst csr π SUB LAY OUT).xS = xS at h e2
  generalize (sr2lake0mCtx (sr2hrdLay M n) inst csr π SUB LAY OUT).xT = xT at h e2
  generalize (sr2hrdLay M n).labS * (sr2hrdLay M n).labT = MM at h ⊢
  generalize numR * numJ = RJ at h ⊢
  have hL0 : 0 < Nat.log2 n + 1 := by omega
  generalize Nat.log2 n + 1 = L at hnB hL0 ⊢
  generalize sr2h2qcBfW M = W at e2 ⊢
  generalize sr2hplNB M n = b at e2 hnB
  generalize hX : RJ + numR + n + nP + MM + 1 = X
  have hWb : W * b ≤ W * L := Nat.mul_le_mul_left _ hnB
  have hY1 : X ≤ X * L := Nat.le_mul_of_pos_right _ (by omega)
  have hY2 : L ≤ X * L := Nat.le_mul_of_pos_left _ (by omega)
  have hY3 : W * L ≤ W * (X * L) := Nat.mul_le_mul_left _ hY2
  have e : (1000 * W + 3000) * X * L ^ 1 = 1000 * (W * (X * L)) + 3000 * (X * L) := by ring
  rw [e, mul_comm W b] at *
  omega

/-- **The mass-table writer.** -/
theorem sr2h2qcB_mass_done : stub_pi% @sr2h2qcB_mass.stmt := by
  intro M hM
  have hM0 : 0 < M := lt_of_lt_of_le (by norm_num) hM
  refine ⟨sr2h2qcBmCode, 0, 1000 * sr2h2qcBfW M + 3000, 1, sr2h2qcBmNeed M,
    sr2h2qcBm_need_poly hM0, fun Prog o hAt => ?_⟩
  intro lim d n numR numI numJ w nP inst π μ csr SUB LAY OUT _ hlo hlr hsub hsubO hseg hlayO hok
  exact (sr2h2qcBm_meets hAt lim d n inst π μ csr SUB LAY OUT hlo hlr hsub hsubO hseg hlayO
    hok).mono_time (sr2h2qcBm_T_le hM0 n inst π csr SUB LAY OUT)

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
# Hub planner core, stage D: the labelling tables (`ModSr2Hub2PlanQCoreD`)

Prefix `sr2h2qcd`.
The body (args `[TC, nPools, POOL_IN, BASE, RA, RB, RC]`) is

```
x7 := ED(x0..x6)       -- CLS at RC+1, nb = 1 at RC+2, edges at RC+3, classes at CLS; returns R1
M[RC] := RC + 3;  x0 := x7
```

The sub-stage's tables use the affine labelling `sr2lagLab φ sub v₀ j₀` and the root frame
`sr2h2qccF`. They are the selection's (`sr2h2qcd_etup_eq`, `sr2h2qcd_cls_eq`, `OK.frame`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The stage D body. -/
def sr2h2qcdBody (iE : ℕ) : Stmt :=
  sr2h2qcCall iE 7 ;; (.store (v 6) (v 6 +' k 3) ;; .set 0 (v 7))

/-- The stage D code at `o`. -/
def sr2h2qcdCode (c : ℕ → List Stmt) (e o : ℕ) : List Stmt :=
  [sr2h2qcdBody (sr2h2qcOff [c] (o + 1) 0 + e)] ++ sr2h2qcCat [c] (o + 1)

theorem sr2h2qcd_code_body {Prog : Program} {o : ℕ} {c : ℕ → List Stmt} {e : ℕ}
    (h : sr2hbAt Prog o (sr2h2qcdCode c e o)) :
    Prog[o]? = some (sr2h2qcdBody (sr2h2qcOff [c] (o + 1) 0 + e)) := by
  have := h 0 (by simp [sr2h2qcdCode])
  simpa [sr2h2qcdCode] using this

theorem sr2h2qcd_code_stage {Prog : Program} {o : ℕ} {c : ℕ → List Stmt} {e : ℕ}
    (h : sr2hbAt Prog o (sr2h2qcdCode c e o)) :
    sr2hbAt Prog (sr2h2qcOff [c] (o + 1) 0) (c (sr2h2qcOff [c] (o + 1) 0)) :=
  sr2h2qc_cat_at [c] (o + 1) 0 (by simp) (by
    have := sr2h2qc_at_right h
    simpa using this)

/-- The stage's need. -/
def sr2h2qcdNeed (nE : List ℕ → Need) (xE : List ℕ → ℕ) (ps : List ℕ) : Need where
  word := (nE ps).word
  cells := 3 + xE ps + (nE ps).cells
  depth := 1 + (nE ps).depth

theorem sr2h2qcd_need_poly {nE : List ℕ → Need} {xE : List ℕ → ℕ} (hE : PolyNeedN nE)
    (hxE : ∃ s k : ℕ, ∀ ps, xE ps ≤ polyBound s k ps) : PolyNeedN (sr2h2qcdNeed nE xE) := by
  obtain ⟨s1, k1, h1⟩ := hE
  obtain ⟨s2, k2, h2⟩ := hxE
  obtain ⟨s3, k3, h3⟩ := sr2h2qcc_const_pb 3
  refine ⟨s1 + s2 + s3 + 2, k1 + k2 + k3, fun ps => ⟨?_, ?_, ?_⟩⟩
  all_goals
    have e := sr2h2qc_pb_add (s1 + s2 + s3) 2 (k1 + k2 + k3) ps
    have := sr2h2qc_pb_mono (show s1 ≤ s1 + s2 + s3 by omega) (show k1 ≤ k1 + k2 + k3 by omega) ps
    have := sr2h2qc_pb_mono (show s2 ≤ s1 + s2 + s3 by omega) (show k2 ≤ k1 + k2 + k3 by omega) ps
    have := sr2h2qc_pb_mono (show s3 ≤ s1 + s2 + s3 by omega) (show k3 ≤ k1 + k2 + k3 by omega) ps
    have := h1 ps
    have := h2 ps
    have := h3 ps
    simp only [sr2h2qcdNeed]
    omega

theorem sr2h2qcd_ext_poly {xE : List ℕ → ℕ} (hxE : ∃ s k : ℕ, ∀ ps, xE ps ≤ polyBound s k ps) :
    ∃ s k : ℕ, ∀ ps, 3 + xE ps ≤ polyBound s k ps := by
  obtain ⟨s2, k2, h2⟩ := hxE
  obtain ⟨s3, k3, h3⟩ := sr2h2qcc_const_pb 3
  refine ⟨s2 + s3 + 1, k2 + k3, fun ps => ?_⟩
  have e := sr2h2qc_pb_add (s2 + s3) 1 (k2 + k3) ps
  have := sr2h2qc_pb_mono (show s2 ≤ s2 + s3 by omega) (show k2 ≤ k2 + k3 by omega) ps
  have := sr2h2qc_pb_mono (show s3 ≤ s2 + s3 by omega) (show k3 ≤ k2 + k3 by omega) ps
  have := h2 ps
  have := h3 ps
  omega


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
# Hub redesign planner RAM: the donor table (`ModSr2Hub2PlanQBodyDon`)

Prefix `sr2h2q`. `sr2h2q_don_meets`: the run of `sr2h2qDonBody` (ModSr2Hub2PlanQMain). With the
cells `DON[0, n²)` at `−1` beforehand and root `L` cells of size `≤ 1`, it writes the `hdon` table
of `Sr2h2rCtxAt` and changes nothing else.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Don

variable {n w : ℕ} {inst : SrListInst n n n w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)

/-- An in-range key word. -/
def sr2h2qInR (w : ℕ) (x : ℤ) : Prop := 0 ≤ x ∧ x < ((2 ^ w : ℕ) : ℤ)

/-- The donor word `c` of slice `i` after its positions below `P`. -/
def sr2h2qDonOK (i P : ℕ) (c : ℤ) : Prop :=
  (c = -1 ∧ ∀ p, csr.lOff i ≤ p → p < P → ¬ sr2h2qInR w (μ0 (csr.L_VAL + p))) ∨
  (∃ p, csr.lOff i ≤ p ∧ p < P ∧ sr2h2qInR w (μ0 (csr.L_VAL + p)) ∧ μ0 (csr.L_VAL + p) = c)

/-- The donor invariant after the slices below `i`. -/
def sr2h2qDonInv (DON i : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ a, (a < DON ∨ DON + i ≤ a) → μ' a = μ0 a) ∧
  ∀ i' < i, sr2h2qDonOK csr i' (csr.lOff (i' + 1)) (μ' (DON + i'))

theorem sr2h2q_donOK_start {i : ℕ} : sr2h2qDonOK csr i (csr.lOff i) (-1) :=
  Or.inl ⟨rfl, fun _ h1 h2 => absurd h2 (not_lt.2 h1)⟩

theorem sr2h2q_donOK_skip {i P : ℕ} {c : ℤ} (h : sr2h2qDonOK csr i P c)
    (hx : ¬ sr2h2qInR w (μ0 (csr.L_VAL + P))) : sr2h2qDonOK csr i (P + 1) c := by
  rcases h with ⟨hc, hno⟩ | ⟨p, h1, h2, h3, h4⟩
  · refine Or.inl ⟨hc, fun p h1 h2 => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | rfl
    · exact hno p h1 h
    · exact hx
  · exact Or.inr ⟨p, h1, by omega, h3, h4⟩

theorem sr2h2q_donOK_hit {i P : ℕ} (hP : csr.lOff i ≤ P)
    (hx : sr2h2qInR w (μ0 (csr.L_VAL + P))) :
    sr2h2qDonOK csr i (P + 1) (μ0 (csr.L_VAL + P)) :=
  Or.inr ⟨P, hP, Nat.lt_succ_self P, hx, rfl⟩

/-- The `hdon` form of a finished slice. -/
theorem sr2h2q_donOK_done (hcard : ∀ v j, (inst.L v j).card ≤ 1) (v : Fin n) (j : Fin n)
    {c : ℤ} (h : sr2h2qDonOK csr (v.val * n + j.val) (csr.lOff (v.val * n + j.val + 1)) c) :
    ((inst.L v j).val.map fun z => (z.val : ℤ)) = if 0 ≤ c then {c} else 0 := by
  rcases h with ⟨rfl, hno⟩ | ⟨p, h1, h2, ⟨hx0, hx1⟩, hc⟩
  · have hE : inst.L v j = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro l hl
      obtain ⟨p, h1, h2, h3⟩ := (csr.hl_mem_iff v j l).1 hl
      have := ZMod.val_lt l
      exact hno p h1 h2 ⟨by rw [h3]; positivity, by rw [h3]; exact_mod_cast this⟩
    rw [hE]
    simp
  · subst hc
    have hxlt : (μ0 (csr.L_VAL + p)).toNat < 2 ^ w := by omega
    have hval : (((μ0 (csr.L_VAL + p)).toNat : ℕ) : ZMod (2 ^ w)).val =
        (μ0 (csr.L_VAL + p)).toNat := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hxlt]
    have hl : (((μ0 (csr.L_VAL + p)).toNat : ℕ) : ZMod (2 ^ w)) ∈ inst.L v j := by
      rw [csr.hl_mem_iff]
      refine ⟨p, h1, h2, ?_⟩
      rw [hval]; omega
    obtain ⟨z, hz⟩ := Finset.card_le_one_iff_subset_singleton.1 (hcard v j)
    have hzl := hz hl
    rw [Finset.mem_singleton] at hzl
    have hE : inst.L v j = {(((μ0 (csr.L_VAL + p)).toNat : ℕ) : ZMod (2 ^ w))} := by
      rw [hzl]
      exact Finset.Subset.antisymm hz (Finset.singleton_subset_iff.2 (hzl ▸ hl))
    rw [hE, if_pos hx0]
    simp only [Finset.singleton_val, Multiset.map_singleton, hval]
    congr 1
    omega

theorem sr2h2q_donInv_step {DON i : ℕ} {μ' μ'' : ℕ → ℤ} (hI : sr2h2qDonInv csr DON i μ')
    (hfr : ∀ a, a ≠ DON + i → μ'' a = μ' a)
    (hok : sr2h2qDonOK csr i (csr.lOff (i + 1)) (μ'' (DON + i))) :
    sr2h2qDonInv csr DON (i + 1) μ'' := by
  obtain ⟨h1, h2⟩ := hI
  refine ⟨fun a ha => by rw [hfr a (by omega)]; exact h1 a (by omega), fun i' hi' => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | rfl
  · rw [hfr _ (by omega)]; exact h2 i' h
  · exact hok

/-- The sum of the slice lengths. -/
theorem sr2h2q_lOff_tel : ∀ m ≤ n * n,
    ∑ j ∈ Finset.range m, (csr.lOff (j + 1) - csr.lOff j) = csr.lOff m := by
  intro m
  induction m with
  | zero => intro _; simp [csr.hlOff_zero]
  | succ m ih =>
    intro hm
    rw [Finset.sum_range_succ, ih (by omega)]
    have := csr.lOff_mono_le (show m ≤ m + 1 by omega) hm
    omega

/-- **The donor table.** -/
theorem sr2h2q_don_meets {lim : Limits} {P : Program} {pI d : ℕ}
    (hp : P[pI]? = some sr2h2qDonBody) {DON : ℕ}
    (hcard : ∀ v j, (inst.L v j).card ≤ 1)
    (hl1 : csr.L_OFF + n * n + 1 ≤ DON) (hl2 : csr.L_VAL + csr.lOff (n * n) ≤ DON)
    (hsp : DON + n * n ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (h2w : ((2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hinit : ∀ a < n * n, μ0 (DON + a) = -1) :
    Meets lim P pI d [(csr.L_OFF : ℤ), (csr.L_VAL : ℤ), ((n * n : ℕ) : ℤ), ((2 ^ w : ℕ) : ℤ),
      (DON : ℤ)] μ0 (sr2h2qDonT n (csr.lOff (n * n))) fun _ μ' =>
        (∀ a, (a < DON ∨ DON + n * n ≤ a) → μ' a = μ0 a) ∧
        ∀ v j : Fin n, ((inst.L v j).val.map fun z => (z.val : ℤ)) =
          if 0 ≤ μ' (DON + v.val * n + j.val) then {μ' (DON + v.val * n + j.val)} else 0 := by
  refine Meets.of_body hp ?_
  have hnw : ((n * n : ℕ) : ℤ) ≤ lim.word := by omega
  have hstart : sr2h2qDonInv csr DON 0 μ0 :=
    ⟨fun _ _ => rfl, fun i' h => absurd h (Nat.not_lt_zero _)⟩
  refine sr2h2q_forShapeVar (β := ℤ × ℤ × ℤ)
    (fun i s μ' => ⟨frame [(csr.L_OFF : ℤ), (csr.L_VAL : ℤ), ((n * n : ℕ) : ℤ),
      ((2 ^ w : ℕ) : ℤ), (DON : ℤ), (i : ℤ), s.1, s.2.1, s.2.2], μ'⟩)
    (fun i μ' => sr2h2qDonInv csr DON i μ') (n * n)
    (fun i => 40 * (csr.lOff (i + 1) - csr.lOff i) + 50) (0, 0, 0) hstart ?_ ?_ ?_ ?_ ?_ ?_
    hnw ?_
  · intro i s μ' hi hI
    have hrd : ∀ a, a < DON → μ' a = μ0 a := fun a ha => hI.1 a (Or.inl ha)
    have hlo := csr.hlOff_mem i hi.le
    have hhi := csr.hlOff_mem (i + 1) hi
    have hlo' : μ' (csr.L_OFF + i) = (csr.lOff i : ℤ) := by rw [hrd _ (by omega)]; exact hlo
    have hhi' : μ' (csr.L_OFF + i + 1) = (csr.lOff (i + 1) : ℤ) := by
      rw [hrd _ (by omega)]; exact hhi
    have hmono := csr.lOff_mono_le (show i ≤ i + 1 by omega) hi
    have hlen := csr.lOff_mono_le (show i + 1 ≤ n * n by omega) le_rfl
    have hD0 : μ' (DON + i) = -1 := by
      rw [hI.1 _ (Or.inr le_rfl)]; exact hinit i hi
    light_set ((csr.lOff i : ℕ) : ℤ) using hlo'
    light_set ((csr.lOff (i + 1) : ℕ) : ℤ) using hhi', sr2h2q_toNat_add1
    refine Ends.whileConst (fun jj σ => ∃ (x : ℤ) (μ'' : ℕ → ℤ), σ = ⟨frame [(csr.L_OFF : ℤ),
        (csr.L_VAL : ℤ), ((n * n : ℕ) : ℤ), ((2 ^ w : ℕ) : ℤ), (DON : ℤ), (i : ℤ),
        ((csr.lOff i + jj : ℕ) : ℤ), ((csr.lOff (i + 1) : ℕ) : ℤ), x], μ''⟩ ∧
        (∀ a, a ≠ DON + i → μ'' a = μ' a) ∧
        sr2h2qDonOK csr i (csr.lOff i + jj) (μ'' (DON + i)))
      (csr.lOff (i + 1) - csr.lOff i) 36
      ⟨s.2.2, μ', by simp, fun _ _ => rfl, by rw [hD0, add_zero]; exact sr2h2q_donOK_start csr⟩
      ?_ ?_ ?_
    · rintro jj _ hj ⟨x, μ'', rfl, hfr, hok⟩
      have hqlt : csr.lOff i + jj < csr.lOff (i + 1) := by omega
      obtain ⟨q, hqdef⟩ : ∃ q, csr.lOff i + jj = q := ⟨_, rfl⟩
      rw [hqdef] at hqlt hok ⊢
      have hX : μ'' (csr.L_VAL + q) = μ0 (csr.L_VAL + q) := by
        rw [hfr _ (by omega)]; exact hrd _ (by omega)
      refine ⟨⟨trivial, trivial⟩, by simp; omega, ?_⟩
      light_set (μ0 (csr.L_VAL + q)) using hX
      light_if h1 h2 : μ0 (csr.L_VAL + q) < 0
      · light_set ((q + 1 : ℕ) : ℤ)
        refine ⟨μ0 (csr.L_VAL + q), μ'', ?_, hfr, ?_⟩
        · simp only [setLocal]
          rw [show csr.lOff i + (jj + 1) = q + 1 by omega]
        · rw [show csr.lOff i + (jj + 1) = q + 1 by omega]
          exact sr2h2q_donOK_skip csr hok fun h => by have := h.1; omega
      · light_if h3 h4 : μ0 (csr.L_VAL + q) < ((2 ^ w : ℕ) : ℤ)
        · light_store (DON + i) (μ0 (csr.L_VAL + q))
          light_set ((q + 1 : ℕ) : ℤ)
          refine ⟨μ0 (csr.L_VAL + q), Function.update μ'' (DON + i) (μ0 (csr.L_VAL + q)), ?_, fun a ha => ?_, ?_⟩
          · simp only [setLocal]
            rw [show csr.lOff i + (jj + 1) = q + 1 by omega]
          · rw [Function.update_of_ne ha]; exact hfr a ha
          · rw [show csr.lOff i + (jj + 1) = q + 1 by omega, Function.update_self]
            exact sr2h2q_donOK_hit csr (by omega) ⟨by omega, h3⟩
        · light_set ((q + 1 : ℕ) : ℤ)
          refine ⟨μ0 (csr.L_VAL + q), μ'', ?_, hfr, ?_⟩
          · simp only [setLocal]
            rw [show csr.lOff i + (jj + 1) = q + 1 by omega]
          · rw [show csr.lOff i + (jj + 1) = q + 1 by omega]
            exact sr2h2q_donOK_skip csr hok fun h => by have := h.2; omega
    · rintro _ ⟨x, μ'', rfl, hfr, hok⟩
      refine ⟨⟨trivial, trivial⟩, by simp; omega, ?_⟩
      refine ⟨(((csr.lOff i + (csr.lOff (i + 1) - csr.lOff i) : ℕ) : ℤ),
        ((csr.lOff (i + 1) : ℕ) : ℤ), x), μ'', rfl, ?_⟩
      rw [show csr.lOff i + (csr.lOff (i + 1) - csr.lOff i) = csr.lOff (i + 1) by omega]
        at hok
      exact sr2h2q_donInv_step csr hI hfr hok
    · simp only [Cond.cost, Expr.cost]
      omega
  · intro s μ' hI
    refine ⟨fun a ha => hI.1 a ha, fun v j => ?_⟩
    have hvj : v.val * n + j.val < n * n := by
      have := Nat.mul_le_mul_right n v.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
    rw [show DON + v.val * n + j.val = DON + (v.val * n + j.val) by omega]
    exact sr2h2q_donOK_done csr hcard v j (hI.2 _ hvj)
  · rw [update_frame_setLocal]
    simp only [setLocal]
    rw [← sr2h2q_frame_pad, ← sr2h2q_frame_pad, ← sr2h2q_frame_pad]
    rfl
  · intro j s μ' hj _
    simp
  · intro j s μ'; simp
  · intro j s μ'; simp [update_frame_setLocal]
  · simp only [Expr.cost, sr2h2qDonT]
    have h1 : ∑ j ∈ Finset.range (n * n), (1 + (40 * (csr.lOff (j + 1) - csr.lOff j) + 50) + 7) =
        40 * csr.lOff (n * n) + 58 * (n * n) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, sr2h2q_lOff_tel csr _ le_rfl]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      ring
    rw [h1]
    omega

end Don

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
# Hub redesign planner RAM: moving a list CSR to another memory (`ModSr2Hub2PlanQCsr`)

Prefix `sr2h2q`. `sr2h2q_csrX`: a list CSR stays a CSR (same addresses and data) in a memory
that agrees below `X`, when all its regions lie below `X`. `sr2h2q_lOff_le`: the `L` total is at
most `numR·numJ·2^w`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}

/-- The `L` total is at most `numR·numJ·2^w`. -/
theorem sr2h2q_lOff_le (csr : SrListCsr inst μ) :
    ∀ idx ≤ numR * numJ, csr.lOff idx ≤ idx * 2 ^ w := by
  intro idx
  induction idx with
  | zero => intro _; rw [csr.hlOff_zero]; simp
  | succ m ih =>
    intro hm
    have hJ : 0 < numJ := by
      rcases Nat.eq_zero_or_pos numJ with h | h
      · subst h; simp at hm
      · exact h
    have hv : m / numJ < numR := by
      rw [Nat.div_lt_iff_lt_mul hJ]; omega
    have hdm := Nat.div_add_mod m numJ
    have hl := csr.hl_len ⟨m / numJ, hv⟩ ⟨m % numJ, Nat.mod_lt _ hJ⟩
    simp only at hl
    rw [show m / numJ * numJ + m % numJ = m by rw [mul_comm]; omega] at hl
    have hmono := csr.hlOff_mono m (by omega)
    have := ih (by omega)
    rw [Nat.succ_mul]
    omega

/-- **A CSR in an agreeing memory.** -/
def sr2h2q_csrX (csr : SrListCsr inst μ) {μ' : ℕ → ℤ} (X : ℕ)
    (hag : ∀ a, a < X → μ' a = μ a)
    (hT : csr.T_TAB + numI * numJ ≤ X) (hE : csr.E_OFF + numR + 1 ≤ X)
    (hI : csr.E_I + csr.eOff numR ≤ X) (hD : csr.E_D + csr.eOff numR ≤ X)
    (hLo : csr.L_OFF + numR * numJ + 1 ≤ X) (hLv : csr.L_VAL + csr.lOff (numR * numJ) ≤ X) :
    SrListCsr inst μ' where
  T_TAB := csr.T_TAB
  E_OFF := csr.E_OFF
  E_I := csr.E_I
  E_D := csr.E_D
  L_OFF := csr.L_OFF
  L_VAL := csr.L_VAL
  eOff := csr.eOff
  eI := csr.eI
  eD := csr.eD
  lOff := csr.lOff
  hT := fun i j => by
    have hij : i.val * numJ + j.val < numI * numJ := by
      have := Nat.mul_le_mul_right numJ i.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
    rw [hag _ (by omega)]; exact csr.hT i j
  heOff_zero := csr.heOff_zero
  heOff_mono := csr.heOff_mono
  heOff_mem := fun v hv => (hag _ (by omega)).trans (csr.heOff_mem v hv)
  he_mem := fun p hp => ⟨(hag _ (by omega)).trans (csr.he_mem p hp).1,
    (hag _ (by omega)).trans (csr.he_mem p hp).2⟩
  he_sound := csr.he_sound
  he_nodup := csr.he_nodup
  he_complete := csr.he_complete
  hlOff_zero := csr.hlOff_zero
  hlOff_mono := csr.hlOff_mono
  hlOff_mem := fun idx hidx => (hag _ (by omega)).trans (csr.hlOff_mem idx hidx)
  hl_len := csr.hl_len
  hl_sorted := fun v j p₁ p₂ h1 h2 h3 => by
    have hvj : v.val * numJ + j.val + 1 ≤ numR * numJ := by
      have := Nat.mul_le_mul_right numJ v.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
    have ht := csr.lOff_mono_le hvj le_rfl
    rw [hag _ (by omega), hag _ (by omega)]
    exact csr.hl_sorted v j p₁ p₂ h1 h2 h3
  hl_mem_iff := fun v j l => by
    rw [csr.hl_mem_iff v j l]
    have hvj : v.val * numJ + j.val + 1 ≤ numR * numJ := by
      have := Nat.mul_le_mul_right numJ v.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
    have ht := csr.lOff_mono_le hvj le_rfl
    constructor <;> rintro ⟨p, h1, h2, h3⟩ <;> refine ⟨p, h1, h2, ?_⟩
    · rwa [hag _ (by omega)]
    · rwa [hag _ (by omega)] at h3

@[simp] theorem sr2h2q_csrX_eOff (csr : SrListCsr inst μ) {μ' : ℕ → ℤ} (X : ℕ) (hag) (hT hE hI hD
    hLo hLv) : (sr2h2q_csrX csr (μ' := μ') X hag hT hE hI hD hLo hLv).eOff = csr.eOff := rfl

@[simp] theorem sr2h2q_csrX_E_OFF (csr : SrListCsr inst μ) {μ' : ℕ → ℤ} (X : ℕ) (hag) (hT hE hI
    hD hLo hLv) : (sr2h2q_csrX csr (μ' := μ') X hag hT hE hI hD hLo hLv).E_OFF = csr.E_OFF := rfl

@[simp] theorem sr2h2q_csrX_E_I (csr : SrListCsr inst μ) {μ' : ℕ → ℤ} (X : ℕ) (hag) (hT hE hI
    hD hLo hLv) : (sr2h2q_csrX csr (μ' := μ') X hag hT hE hI hD hLo hLv).E_I = csr.E_I := rfl

@[simp] theorem sr2h2q_csrX_E_D (csr : SrListCsr inst μ) {μ' : ℕ → ℤ} (X : ℕ) (hag) (hT hE hI
    hD hLo hLv) : (sr2h2q_csrX csr (μ' := μ') X hag hT hE hI hD hLo hLv).E_D = csr.E_D := rfl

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
# Hub redesign planner RAM: phase A of the planner body (`ModSr2Hub2PlanQBodyA`)

Prefix `sr2h2q`. Phase A of `sr2h2qMain` (`sr2h2q_bodyA`): the loads from `TALLY_CTX`,
`DENSE, DON := −1` (one fill of `2n²` cells), the dense scatter of the root `E` CSR, the donor
table of the root `L` CSR, and `MODT`. Layout from `PS = PLAN_SCR`: `DENSE = PS`,
`DON = PS + n²`, `MODT = PS + 2n²`, `CB = MODT + (w+1)·q`, `BASE = CB + 17`.

Also the loads of the context words (`sr2h2qLd`, `sr2h2q_ld_of`) and the transport of the
table forms across memories (`sr2h2q_cell_congr`, `sr2h2q_mod_congr`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Loads from `TALLY_CTX` -/

/-- The context words that the planner body reads. -/
def sr2h2qLd (E : Sr2PlanEnv) (μ' : ℕ → ℤ) : Prop :=
  μ' ((E.ctx.TALLY_CTX : ℤ) + 2).toNat = (E.ctx.RDESC_BASE : ℤ) ∧
  μ' ((E.ctx.TALLY_CTX : ℤ) + 3).toNat = (E.ctx.RAW_OUT : ℤ) ∧
  μ' ((E.ctx.TALLY_CTX : ℤ) + 4).toNat = (E.ctx.ACC_CNT : ℤ) ∧
  μ' ((E.ctx.TALLY_CTX : ℤ) + 5).toNat = (E.ctx.ACC_SUM : ℤ) ∧
  μ' ((E.ctx.TALLY_CTX : ℤ) + 6).toNat = (E.ctx.NPIECES_CELL : ℤ) ∧
  μ' ((E.ctx.TALLY_CTX : ℤ) + 7).toNat = (E.x.n : ℤ) ∧
  μ' ((E.ctx.TALLY_CTX : ℤ) + 8).toNat = (E.x.q : ℤ) ∧
  μ' ((E.ctx.TALLY_CTX : ℤ) + 9).toNat = ((E.w + 1 : ℕ) : ℤ) ∧
  μ' ((E.ctx.TALLY_CTX : ℤ) + 12).toNat = (E.csr.T_TAB : ℤ) ∧
  μ' ((E.ctx.TALLY_CTX : ℤ) + 13).toNat = (E.csr.E_OFF : ℤ) ∧
  μ' ((E.ctx.TALLY_CTX : ℤ) + 14).toNat = (E.csr.E_I : ℤ) ∧
  μ' ((E.ctx.TALLY_CTX : ℤ) + 15).toNat = (E.csr.E_D : ℤ) ∧
  μ' ((E.ctx.TALLY_CTX : ℤ) + 16).toNat = (E.csr.L_OFF : ℤ) ∧
  μ' ((E.ctx.TALLY_CTX : ℤ) + 17).toNat = (E.csr.L_VAL : ℤ) ∧
  μ' ((E.ctx.TALLY_CTX : ℤ) + 19).toNat = (E.T_MASKED : ℤ) ∧
  μ' ((E.ctx.TALLY_CTX : ℤ) + 23).toNat = (E.READ_IDX : ℤ) ∧
  μ' ((E.ctx.TALLY_CTX : ℤ) + 25).toNat = (E.PLAN_SCR : ℤ)

theorem sr2h2q_ld_of {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) {μ' : ℕ → ℤ}
    (hag : ∀ a, a < E.ctx.TALLY_CTX + 32 → μ' a = E.μ2 a) : sr2h2qLd E μ' := by
  obtain ⟨-, -, c2, c3, c4, c5, c6, c7, c8, c9, -, -, c12, c13, c14, c15, c16, c17, -, c19, -, -,
    -, c23, -, c25⟩ := hOk.hctx
  have hld : ∀ c : ℕ, c < 32 → μ' ((E.ctx.TALLY_CTX : ℤ) + (c : ℤ)).toNat =
      E.μ2 (E.ctx.TALLY_CTX + c) := fun c hc => by
    rw [show ((E.ctx.TALLY_CTX : ℤ) + (c : ℤ)).toNat = E.ctx.TALLY_CTX + c by omega]
    exact hag _ (by omega)
  exact ⟨by simpa [c2] using hld 2 (by norm_num), by simpa [c3] using hld 3 (by norm_num),
    by simpa [c4] using hld 4 (by norm_num), by simpa [c5] using hld 5 (by norm_num),
    by simpa [c6] using hld 6 (by norm_num), by simpa [c7] using hld 7 (by norm_num),
    by simpa [c8] using hld 8 (by norm_num), by simpa [c9] using hld 9 (by norm_num),
    by simpa [c12] using hld 12 (by norm_num), by simpa [c13] using hld 13 (by norm_num),
    by simpa [c14] using hld 14 (by norm_num), by simpa [c15] using hld 15 (by norm_num),
    by simpa [c16] using hld 16 (by norm_num), by simpa [c17] using hld 17 (by norm_num),
    by simpa [c19] using hld 19 (by norm_num), by simpa [c23] using hld 23 (by norm_num),
    by simpa [c25] using hld 25 (by norm_num)⟩

/-! ## 2. Root facts and transport of the tables -/

/-- Root `E` cells have at most one key. -/
theorem sr2h2q_root_cardE (x : ListInst) (w : ℕ) (v i : Fin x.n) :
    ((rootInstOfListInst x w).E v i).card ≤ 1 := by
  simp only [rootInstOfListInst, SrListInst.ofRoot]
  split_ifs <;> simp

/-- Root `L` cells have at most one key. -/
theorem sr2h2q_root_cardL (x : ListInst) (w : ℕ) (v j : Fin x.n) :
    ((rootInstOfListInst x w).L v j).card ≤ 1 := by
  simp only [rootInstOfListInst, SrListInst.ofRoot]
  split_ifs <;> simp

/-- The root `E` total is at most `n²`. -/
theorem sr2h2q_root_eOff {x : ListInst} {w : ℕ} {μ' : ℕ → ℤ}
    (csr : SrListCsr (rootInstOfListInst x w) μ') : csr.eOff x.n ≤ x.n * x.n := by
  have := sr2bd2_eOff_le_capA csr
  simpa [rootInstOfListInst, SrListInst.ofRoot] using this

/-- A dense table form moves to a memory that agrees on its `n²` cells. -/
theorem sr2h2q_cell_congr {n X : ℕ} {μ1 μ2 : ℕ → ℤ} (f : Fin n → Fin n → Multiset ℤ)
    (h : ∀ a, X ≤ a → a < X + n * n → μ2 a = μ1 a)
    (hf : ∀ v i : Fin n, f v i =
      if 0 ≤ μ1 (X + v.val * n + i.val) then {μ1 (X + v.val * n + i.val)} else 0) :
    ∀ v i : Fin n, f v i =
      if 0 ≤ μ2 (X + v.val * n + i.val) then {μ2 (X + v.val * n + i.val)} else 0 := by
  intro v i
  have : (v.val + 1) * n ≤ n * n := Nat.mul_le_mul_right _ v.isLt
  rw [Nat.succ_mul] at this
  have hi := i.isLt
  rw [h _ (by omega) (by omega)]
  exact hf v i

/-- The `MODT` form moves to a memory that agrees on its cells. -/
theorem sr2h2q_mod_congr {w X : ℕ} {μ1 μ2 : ℕ → ℤ}
    (h : ∀ a, X ≤ a → a < X + (w + 1) * 2 ^ w → μ2 a = μ1 a)
    (hf : ∀ r ≤ w, ∀ x < 2 ^ w, μ1 (X + r * 2 ^ w + x) = ((x % 2 ^ r : ℕ) : ℤ)) :
    ∀ r ≤ w, ∀ x < 2 ^ w, μ2 (X + r * 2 ^ w + x) = ((x % 2 ^ r : ℕ) : ℤ) := by
  intro r hr x hx
  have : (r + 1) * 2 ^ w ≤ (w + 1) * 2 ^ w := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at this
  rw [h _ (by omega) (by omega)]
  exact hf r hr x hx

/-- The root CSR in a memory that agrees with `μ2` below `TALLY_CTX`. -/
def sr2h2qCsrAt {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) (μ' : ℕ → ℤ)
    (hag : ∀ a, a < E.ctx.TALLY_CTX → μ' a = E.μ2 a) :
    SrListCsr (rootInstOfListInst E.x E.w) μ' :=
  sr2h2q_csrX E.csr E.ctx.TALLY_CTX hag
    (by have := hOk.hcsrLay; omega)
    (by have := hOk.hcsrLay; omega)
    (by have := hOk.hcsrLay; have := sr2h2q_root_eOff E.csr; omega)
    (by have := hOk.hcsrLay; have := sr2h2q_root_eOff E.csr; omega)
    (by have := hOk.hcsrLay; omega)
    (by
      have := hOk.hcsrLay
      have h1 := sr2h2q_lOff_le E.csr (E.x.n * E.x.n) le_rfl
      have h2 : E.x.n * E.x.n * 2 ^ E.w = E.x.n * E.x.n * E.x.q := by rw [hOk.hq]
      omega)

section CsrAt

variable {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
  (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) (μ' : ℕ → ℤ) (hag)

@[simp] theorem sr2h2q_csrAt_lOff : (sr2h2qCsrAt hOk μ' hag).lOff = E.csr.lOff := rfl
@[simp] theorem sr2h2q_csrAt_eOff : (sr2h2qCsrAt hOk μ' hag).eOff = E.csr.eOff := rfl
@[simp] theorem sr2h2q_csrAt_E_OFF : (sr2h2qCsrAt hOk μ' hag).E_OFF = E.csr.E_OFF := rfl
@[simp] theorem sr2h2q_csrAt_E_I : (sr2h2qCsrAt hOk μ' hag).E_I = E.csr.E_I := rfl
@[simp] theorem sr2h2q_csrAt_E_D : (sr2h2qCsrAt hOk μ' hag).E_D = E.csr.E_D := rfl
@[simp] theorem sr2h2q_csrAt_L_OFF : (sr2h2qCsrAt hOk μ' hag).L_OFF = E.csr.L_OFF := rfl
@[simp] theorem sr2h2q_csrAt_L_VAL : (sr2h2qCsrAt hOk μ' hag).L_VAL = E.csr.L_VAL := rfl

end CsrAt

/-! ## 3. Phase A -/

/-- Time of phase A (`nL` = the root `L` total). -/
def sr2h2qTA (n q w nL : ℕ) : ℕ :=
  26 * (n * n) + sr2h2qDenseT n (n * n) + sr2h2qDonT n nL + sr2h2qModtT w q + 200

/-- The tables after phase A at memory `μA` (entry memory `μ`). -/
structure Sr2h2qAOut (E : Sr2PlanEnv) (μ μA : ℕ → ℤ) : Prop where
  hfr : ∀ a, (a < E.PLAN_SCR ∨ E.PLAN_SCR + 2 * (E.x.n * E.x.n) + (E.w + 1) * E.x.q ≤ a) →
    μA a = μ a
  hdense : ∀ v i : Fin E.x.n,
    (((rootInstOfListInst E.x E.w).E v i).val.map fun z => (z.val : ℤ)) =
      if 0 ≤ μA (E.PLAN_SCR + v.val * E.x.n + i.val) then
        {μA (E.PLAN_SCR + v.val * E.x.n + i.val)} else 0
  hdon : ∀ v j : Fin E.x.n,
    (((rootInstOfListInst E.x E.w).L v j).val.map fun z => (z.val : ℤ)) =
      if 0 ≤ μA (E.PLAN_SCR + E.x.n * E.x.n + v.val * E.x.n + j.val) then
        {μA (E.PLAN_SCR + E.x.n * E.x.n + v.val * E.x.n + j.val)} else 0
  hmod : ∀ r ≤ E.w, ∀ x < 2 ^ E.w,
    μA (E.PLAN_SCR + E.x.n * E.x.n + E.x.n * E.x.n + r * 2 ^ E.w + x) = ((x % 2 ^ r : ℕ) : ℤ)

/-- **Phase A** of the planner body, in continuation form. -/
theorem sr2h2q_bodyA {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) {Prog : Program} {d iF iD iDo iMo : ℕ}
    (hF : Prog[iF]? = some Light.fillBody) (hD : Prog[iD]? = some sr2h2qDenseBody)
    (hDo : Prog[iDo]? = some sr2h2qDonBody)
    (hMo : Prog[iMo]? = some sr2h2qModtBody) {nPools POOL_IN : ℕ} {μ : ℕ → ℤ}
    (hstat : ∀ a, a < E.ctx.TALLY_CTX + 32 → μ a = E.μ2 a)
    (hsp : E.PLAN_SCR + 2 * (E.x.n * E.x.n) + (E.w + 1) * E.x.q + 17 ≤ E.lim.space)
    (hstd : Std E.lim) (hword : ((2 * E.x.q : ℕ) : ℤ) ≤ E.lim.word)
    (hdep : d + 2 < E.lim.depth) (rest : Stmt) (T : ℕ) (Q : State → Prop)
    (hT : sr2h2qTA E.x.n E.x.q E.w (E.csr.lOff (E.x.n * E.x.n)) ≤ T)
    (hk : ∀ (r : ℤ) (μA : ℕ → ℤ), Sr2h2qAOut E μ μA →
      Ends E.lim Prog (d + 1) rest
        ⟨frame [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (E.x.n : ℤ), (E.x.q : ℤ),
          (E.w : ℤ), (E.PLAN_SCR : ℤ), ((E.PLAN_SCR + E.x.n * E.x.n + E.x.n * E.x.n : ℕ) : ℤ),
          ((E.PLAN_SCR + E.x.n * E.x.n + E.x.n * E.x.n + (E.w + 1) * E.x.q : ℕ) : ℤ),
          ((E.PLAN_SCR + E.x.n * E.x.n + E.x.n * E.x.n + (E.w + 1) * E.x.q + 17 : ℕ) : ℤ), r],
          μA⟩
        (T - sr2h2qTA E.x.n E.x.q E.w (E.csr.lOff (E.x.n * E.x.n))) Q) :
    Ends E.lim Prog (d + 1)
      (.set 3 (M (v 0 +' k 7)) ;; .set 4 (M (v 0 +' k 8)) ;; .set 5 (M (v 0 +' k 9) -' k 1) ;;
        .set 6 (M (v 0 +' k 25)) ;; .set 7 (v 6 +' v 3 *' v 3 +' v 3 *' v 3) ;;
        .set 8 (v 7 +' (v 5 +' k 1) *' v 4) ;; .set 9 (v 8 +' k 17) ;;
        .call iF [v 6, v 3 *' v 3 +' v 3 *' v 3, k 0 -' k 1] 10 ;;
        .call iD [M (v 0 +' k 13), M (v 0 +' k 14), M (v 0 +' k 15), v 3, v 6] 10 ;;
        .call iDo [M (v 0 +' k 16), M (v 0 +' k 17), v 3 *' v 3, v 4, v 6 +' v 3 *' v 3] 10 ;;
        .call iMo [v 7, v 5, v 4] 10 ;; rest)
      ⟨frame [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ)], μ⟩ T Q := by
  have hsw := hstd.space_le
  have hlay := hOk.hcsrLay
  have hl7 := hOk.hl7
  have hl6 := hOk.hl6
  have hl5 := hOk.hl5
  have hl4 := hOk.hl4
  have hl3 := hOk.hl3
  have hl2 := hOk.hl2
  have hl1 := hOk.hl1
  have hq := hOk.hq
  have hTCPS : E.ctx.TALLY_CTX + 32 ≤ E.PLAN_SCR := by omega
  obtain ⟨-, -, -, -, -, h7, h8, h9, -, -, -, -, -, -, -, -, h25⟩ := sr2h2q_ld_of hOk hstat
  have hw1 : E.w + 1 ≤ E.x.q := by rw [hq]; exact Nat.lt_two_pow_self
  have hq1 : 1 ≤ E.x.q := by rw [hq]; exact Nat.one_le_two_pow
  have hwq : E.w + 1 ≤ (E.w + 1) * E.x.q := Nat.le_mul_of_pos_right _ hq1
  have hnS : E.x.n ≤ E.lim.space := by
    rcases Nat.eq_zero_or_pos E.x.n with h | h
    · omega
    · have := Nat.le_mul_of_pos_left E.x.n h; omega
  have hqS : E.x.q ≤ E.lim.space := by have := Nat.le_mul_of_pos_left E.x.q (show 0 < E.w + 1 by omega); omega
  have hnZ : (E.x.n : ℤ) ≤ E.lim.word := by omega
  have hqZ : (E.x.q : ℤ) ≤ E.lim.word := by omega
  have e1 : (((E.w + 1) * E.x.q : ℕ) : ℤ) = ((E.w : ℤ) + 1) * E.x.q := by push_cast; ring
  have e2 : ((E.x.n * E.x.n : ℕ) : ℤ) = (E.x.n : ℤ) * E.x.n := by push_cast; ring
  have hnnZ : (E.x.n : ℤ) * E.x.n ≤ E.lim.word := by rw [← e2]; omega
  have hwqZ : ((E.w : ℤ) + 1) * E.x.q ≤ E.lim.word := by rw [← e1]; omega
  have hlo := sr2h2q_lOff_le E.csr (E.x.n * E.x.n) le_rfl
  simp only [sr2h2qTA] at hT hk
  light_set (E.x.n : ℤ) using h7
  light_set (E.x.q : ℤ) using h8
  light_set (E.w : ℤ) using h9
  light_set (E.PLAN_SCR : ℤ) using h25
  light_set ((E.PLAN_SCR + E.x.n * E.x.n + E.x.n * E.x.n : ℕ) : ℤ)
  light_set ((E.PLAN_SCR + E.x.n * E.x.n + E.x.n * E.x.n + (E.w + 1) * E.x.q : ℕ) : ℤ)
  light_set ((E.PLAN_SCR + E.x.n * E.x.n + E.x.n * E.x.n + (E.w + 1) * E.x.q + 17 : ℕ) : ℤ)
  -- DENSE, DON := −1
  have hfill := Light.fill_meets (d := d + 1 + 1) (μ := μ) (dst := E.PLAN_SCR)
    (n := E.x.n * E.x.n + E.x.n * E.x.n) (x := -1) hF hsw (by omega)
  light_call hfill with _ μ1 ⟨hseg1, hso1⟩
  have hfr1 : ∀ a, (a < E.PLAN_SCR ∨ E.PLAN_SCR + (E.x.n * E.x.n + E.x.n * E.x.n) ≤ a) →
      μ1 a = μ a := fun a ha => hso1 a ha
  have hm1 : ∀ i < E.x.n * E.x.n + E.x.n * E.x.n, μ1 (E.PLAN_SCR + i) = -1 := fun i hi => by
    have := hseg1 i (by simpa using hi)
    simpa using this
  have hag1 : ∀ a, a < E.ctx.TALLY_CTX + 32 → μ1 a = E.μ2 a := fun a ha => by
    rw [hfr1 a (Or.inl (by omega))]; exact hstat a ha
  obtain ⟨-, -, -, -, -, -, -, -, -, h13', h14', h15', -, -, -, -, -⟩ := sr2h2q_ld_of hOk hag1
  -- the dense scatter
  have hD1 := sr2h2q_dense_meets (lim := E.lim) (d := d + 1 + 1) (DENSE := E.PLAN_SCR)
    (sr2h2qCsrAt hOk μ1 fun a ha => hag1 a (by omega)) hD (sr2h2q_root_cardE E.x E.w)
    (by simpa using sr2h2q_root_eOff E.csr) (by simp; omega) (by simp; omega) (by simp; omega)
    (by omega) hsw (by rw [← hq]; omega) (fun a ha => hm1 a (by omega))
  simp only [sr2h2q_csrAt_E_OFF, sr2h2q_csrAt_E_I, sr2h2q_csrAt_E_D] at hD1
  light_call hD1 using h13', h14', h15' with _ μ2 ⟨hfr2, hden2⟩
  have hag2 : ∀ a, a < E.ctx.TALLY_CTX + 32 → μ2 a = E.μ2 a := fun a ha => by
    rw [hfr2 a (Or.inl (by omega))]; exact hag1 a ha
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h16', h17', -, -, -⟩ := sr2h2q_ld_of hOk hag2
  -- the donor table
  have hDo1 := sr2h2q_don_meets (lim := E.lim) (d := d + 1 + 1)
    (DON := E.PLAN_SCR + E.x.n * E.x.n)
    (sr2h2qCsrAt hOk μ2 fun a ha => hag2 a (by omega)) hDo (sr2h2q_root_cardL E.x E.w)
    (by simp; omega) (by simp; rw [← hq] at hlo; omega) (by omega) hsw (by rw [← hq]; omega)
    (fun a ha => by
      rw [hfr2 _ (Or.inr (by omega))]
      rw [show E.PLAN_SCR + E.x.n * E.x.n + a = E.PLAN_SCR + (E.x.n * E.x.n + a) by omega]
      exact hm1 _ (by omega))
  simp only [sr2h2q_csrAt_L_OFF, sr2h2q_csrAt_L_VAL, sr2h2q_csrAt_lOff] at hDo1
  light_call hDo1 using h16', h17', hq with _ μ3 ⟨hfr3, hdon3⟩
  -- MODT
  have hMo1 := sr2h2q_modt_meets (lim := E.lim) (d := d + 1 + 1) (μ0 := μ3)
    (MODT := E.PLAN_SCR + E.x.n * E.x.n + E.x.n * E.x.n) (w := E.w) hMo
    (by rw [← hq]; omega) hsw (by rw [pow_succ, ← hq]; push_cast at hword ⊢; omega)
  light_call hMo1 using hq.symm with _ μ4 ⟨hfr4, hmod4⟩
  have hq' : (E.w + 1) * 2 ^ E.w = (E.w + 1) * E.x.q := by rw [hq]
  refine (hk _ μ4 ⟨fun a ha => ?_, ?_, ?_, hmod4⟩).mono ?_ fun _ h => h
  · rw [hfr4 a (by omega), hfr3 a (by omega), hfr2 a (by omega), hfr1 a (by omega)]
  · refine sr2h2q_cell_congr _ (fun a h1 h2 => ?_) hden2
    rw [hfr4 a (Or.inl (by omega)), hfr3 a (Or.inl (by omega))]
  · refine sr2h2q_cell_congr _ (fun a h1 h2 => ?_) hdon3
    rw [hfr4 a (Or.inl (by omega))]
  · simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fillTime, ← hq]
    omega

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
# Hub planner core, stage D1: budget arithmetic (`ModSr2Hub2PlanQCoreDEdB`)

Prefix `sr2h2qdb2`. At `e = 27/10`: `S n := srExpSizeExact n (27/10) = 2^⌊L·27/10⌋` (`L = log₂ n`),
`n ≤ 2 S`, `EB ≤ 4 S`; the layout-writer time (with `nSub ≤ 64 n`) and the small costs of the body
fit `sr2plBudget`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qdb2_S (n : ℕ) : srExpSizeExact n (27 / 10) = 2 ^ (Nat.log2 n * 27 / 10) := by
  unfold srExpSizeExact srDyadicExpExact
  have h1 : ((27 : ℚ) / 10).num = 27 := by norm_num
  have h2 : ((27 : ℚ) / 10).den = 10 := by norm_num
  rw [h1, h2]; rfl

theorem sr2h2qdb2_n_le {n : ℕ} (hn : 1 ≤ n) : n ≤ 2 * srExpSizeExact n (27 / 10) := by
  rw [sr2h2qdb2_S]
  have h1 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h2 : 2 ^ (Nat.log2 n + 1) ≤ 2 * 2 ^ (Nat.log2 n * 27 / 10) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  omega

theorem sr2h2qdb2_EB_le {n : ℕ} (hn : 1 ≤ n) : sr2h2qdEB n ≤ 4 * srExpSizeExact n (27 / 10) := by
  rw [sr2h2qdb2_S]
  unfold sr2h2qdEB
  have h1 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h2 : n * n ≤ 2 ^ (Nat.log2 n + 1) * 2 ^ (Nat.log2 n + 1) := Nat.mul_le_mul h1.le h1.le
  have h3 : 2 ^ (Nat.log2 n + 1) * 2 ^ (Nat.log2 n + 1) = 4 * 2 ^ (2 * Nat.log2 n) := by
    rw [← pow_add, show Nat.log2 n + 1 + (Nat.log2 n + 1) = 2 + 2 * Nat.log2 n by ring, pow_add]
    norm_num
  calc n * n * 2 ^ (Nat.log2 n * 38 / 100) ≤ 4 * 2 ^ (2 * Nat.log2 n) * 2 ^ (Nat.log2 n * 38 / 100) :=
        Nat.mul_le_mul_right _ (h2.trans h3.le)
    _ = 4 * 2 ^ (2 * Nat.log2 n + Nat.log2 n * 38 / 100) := by rw [pow_add]; ring
    _ ≤ 4 * 2 ^ (Nat.log2 n * 27 / 10) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- The layout writer's time shape, with `nSub ≤ 64 n`. -/
theorem sr2h2qdb2_lay {n nSub : ℕ} (hn : 1 ≤ n) (hs : nSub ≤ 64 * n) (C k : ℕ) :
    C * (n + nSub + 1) * (Nat.log2 n + 1) ^ k ≤ sr2plBudget (132 * C) k (27 / 10) n := by
  unfold sr2plBudget
  have h := sr2h2qdb2_n_le hn
  generalize srExpSizeExact n (27 / 10) = S at h ⊢
  generalize (Nat.log2 n + 1) ^ k = Q
  calc C * (n + nSub + 1) * Q ≤ C * (132 * S) * Q := by
        apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; omega
    _ = 132 * C * Q * S := by ring

/-- The small costs of the body. -/
theorem sr2h2qdb2_rest {n : ℕ} (hn : 1 ≤ n) :
    srLog2Steps n + srDivNatSteps (Nat.log2 n * 38) 100 + (30 * (Nat.log2 n * 38 / 100) + 30) +
      sr2crCopySteps (1 + 5 * sr2h2qdEB n) + 1000 ≤ sr2plBudget 1540 1 (27 / 10) n := by
  have h := sr2h2qdb2_EB_le hn
  unfold sr2plBudget srLog2Steps srDivNatSteps sr2crCopySteps
  simp only [pow_one]
  generalize srExpSizeExact n (27 / 10) = S at h ⊢
  have hS : 1 ≤ S := by
    rcases Nat.eq_zero_or_pos S with h0 | h0
    · subst h0; have := sr2h2qdb2_EB_le hn; simp at h
      unfold sr2h2qdEB at h; have : 0 < n * n * 2 ^ (Nat.log2 n * 38 / 100) :=
        Nat.mul_pos (Nat.mul_pos hn hn) (Nat.two_pow_pos _)
      omega
    · exact h0
  generalize sr2h2qdEB n = B at h ⊢
  have hL : (Nat.log2 n * 38) / 100 ≤ Nat.log2 n := by omega
  generalize Nat.log2 n = L at hL ⊢
  have : (1540 * (L + 1)) * S ≥ 1540 * (L + 1) := Nat.le_mul_of_pos_right _ hS
  nlinarith [Nat.mul_le_mul_left (L + 1) h, Nat.mul_le_mul_left (L+1) hS]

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
# Hub planner core, stage D1: need arithmetic (`ModSr2Hub2PlanQCoreDEdN`)

Prefix `sr2h2qdn`. Polynomial-bound helpers and the layout writer's need with `nSub ≤ 64 n`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qdn_head (ps : List ℕ) : ps.getD 0 0 + 1 ≤ (ps.map (· + 1)).prod := by
  cases ps with
  | nil => simp
  | cons a t =>
    simp only [List.getD_cons_zero, List.map_cons, List.prod_cons]
    have : 1 ≤ (t.map (· + 1)).prod := by
      apply List.one_le_prod_of_one_le
      intro x hx; simp only [List.mem_map] at hx; obtain ⟨y, _, rfl⟩ := hx; omega
    exact Nat.le_mul_of_pos_right _ this

/-- A sum of two polynomially bounded terms. -/
theorem sr2h2qdn_pb_sum {a b : List ℕ → ℕ} {s1 k1 s2 k2 : ℕ}
    (ha : ∀ ps, a ps ≤ polyBound s1 k1 ps) (hb : ∀ ps, b ps ≤ polyBound s2 k2 ps) :
    ∀ ps, a ps + b ps ≤ polyBound (s1 + s2 + 1) (k1 + k2) ps := fun ps => by
  have e := sr2h2qc_pb_add (s1 + s2) 1 (k1 + k2) ps
  have := sr2h2qc_pb_mono (show s1 ≤ s1 + s2 by omega) (show k1 ≤ k1 + k2 by omega) ps
  have := sr2h2qc_pb_mono (show s2 ≤ s1 + s2 by omega) (show k2 ≤ k1 + k2 by omega) ps
  have := ha ps; have := hb ps
  omega

theorem sr2h2qdn_pb_const (c : ℕ) : ∃ s k, ∀ ps : List ℕ, c ≤ polyBound s k ps :=
  ⟨c, 0, fun ps => by
    unfold polyBound
    simp only [pow_zero, mul_one]
    exact (Nat.lt_two_pow_self).le⟩

/-- `n + 1 ≤ polyBound 0 1`. -/
theorem sr2h2qdn_pb_head (ps : List ℕ) : ps.getD 0 0 + 1 ≤ polyBound 0 1 ps := by
  unfold polyBound; simpa using sr2h2qdn_head ps

/-- The doubled argument list `[n, 64 n]`. -/
theorem sr2h2qdn_dbl {nd : List ℕ → Need} (h : PolyNeedN nd) :
    PolyNeedN (fun ps => nd [ps.getD 0 0, 64 * ps.getD 0 0]) := by
  obtain ⟨s, k, hb⟩ := h
  have key : ∀ ps : List ℕ, polyBound s k [ps.getD 0 0, 64 * ps.getD 0 0] ≤
      polyBound (s + 6 * k) (2 * k) ps := fun ps => by
    unfold polyBound
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have h1 := sr2h2qdn_head ps
    generalize (ps.map (· + 1)).prod = P at h1
    generalize ps.getD 0 0 = a at h1 ⊢
    have h2 : (a + 1) * (64 * a + 1) ≤ 64 * P ^ 2 := by nlinarith
    calc 2 ^ s * ((a + 1) * (64 * a + 1)) ^ k ≤ 2 ^ s * (64 * P ^ 2) ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
      _ = 2 ^ (s + 6 * k) * P ^ (2 * k) := by
          rw [mul_pow, ← pow_mul, pow_add, show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul]; ring
  exact ⟨s + 6 * k, 2 * k, fun ps => ⟨(hb _).1.trans (key ps), (hb _).2.1.trans (key ps),
    (hb _).2.2.trans (key ps)⟩⟩

/-- The layout writer's need is monotone in the sub-pool count. -/
theorem sr2h2qdn_lay_mono (M n : ℕ) {s t : ℕ} (h : s ≤ t) :
    (sr2h2qcBlNeed M [n, s]).word ≤ (sr2h2qcBlNeed M [n, t]).word ∧
    (sr2h2qcBlNeed M [n, s]).cells ≤ (sr2h2qcBlNeed M [n, t]).cells ∧
    (sr2h2qcBlNeed M [n, s]).depth ≤ (sr2h2qcBlNeed M [n, t]).depth := by
  refine ⟨?_, le_rfl, le_rfl⟩
  simp only [sr2h2qcBlNeed, List.getD_cons_zero, List.getD_cons_succ]
  have : sr2h2qcBlSW M n s ≤ sr2h2qcBlSW M n t := by
    unfold sr2h2qcBlSW sr2h2qcBsW
    have := Nat.div_le_div_right (c := 2 ^ ((sr2h2qcBlA M) * sr2hplNB M n) *
      17 ^ ((sr2hrtTy M).sp * sr2hplNB M n)) h
    gcongr
  omega

end APSPResearch.Modular.SharedRows

namespace APSPResearch.Modular.SharedRows

open Light

/-- A bound in `[n]` is a bound in any list with head `n`. -/
theorem sr2h2qdn_head_pb (s k : ℕ) (ps : List ℕ) :
    polyBound s k [ps.getD 0 0] ≤ polyBound s k ps := by
  unfold polyBound
  have h1 := sr2h2qdn_head ps
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)

theorem sr2h2qdn_sgl {nd : List ℕ → Need} (h : PolyNeedN nd) :
    PolyNeedN (fun ps => nd [ps.getD 0 0]) := by
  obtain ⟨s, k, hb⟩ := h
  exact ⟨s, k, fun ps => ⟨(hb _).1.trans (sr2h2qdn_head_pb s k ps),
    (hb _).2.1.trans (sr2h2qdn_head_pb s k ps), (hb _).2.2.trans (sr2h2qdn_head_pb s k ps)⟩⟩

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
# Hub planner core, stage D1: the explicit-form wEdges core (`ModSr2Hub2PlanQCoreDEdK`)

Prefix `sr2h2qdk`. `sr2h2qdk_core`: the proof of `sr2lake6_core` (ModSr2LayAffineKindRamEdCoreW),
restated with the explicit code `sr2lake6CoreCode`, time `sr2lake6T`, bound `sr2lake6Sr`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The explicit need of the core. -/
def sr2h2qdkNeed (lay : Sr2lakLay) (numR nP EB : ℕ) : Need :=
  ⟨sr2lake6Sr lay numR nP EB + sr2lake6Xs lay numR nP EB,
    sr2lake6Sr lay numR nP EB + sr2lake6Xs lay numR nP EB, 10⟩

/-- **The core in explicit form.** -/
theorem sr2h2qdk_core {codeE : ℕ → ℕ → List Stmt} {CEt : ℕ} (hEt : Sr2lkrgEtSpec codeE CEt)
    {codeW : ℕ → List Stmt} {CW : ℕ} (hW : Sr2lkrgSpecE codeW CW) :
    Sr2lake6CoreSpecE (sr2lake6CoreCode codeE codeW)
      (fun lay numR _ nP EB => sr2h2qdkNeed lay numR nP EB)
      (fun lay numR numJ nP EB => sr2lake6T CW CEt lay numR numJ nP EB)
      (fun lay numR _ nP EB => sr2lake6Sr lay numR nP EB) := by
  intro P b hcode lim dp numR numI numJ w nP inst π F lay φ v₀ j₀ μ BIN ROW LOFF POOL LAY CXP CKP
    REL OUTC O EB hbin hrow hL hpool hEB hSeg hcx hck hRel hBIN hROW hLOFF hPOOL hLAYO hCXO hCKO
    hRELO hOU hOk
  obtain ⟨hOw, hOc, hOs, hOd⟩ := hOk
  simp only [sr2h2qdkNeed] at hOw hOc hOd
  have hsp : O + sr2lake6Sr lay numR nP EB ≤ lim.space := by omega
  have hXz : ((O + sr2lake6Sr lay numR nP EB : ℕ) : ℤ) + sr2lake6Xs lay numR nP EB ≤ lim.word := by
    have : ((O + (sr2lake6Sr lay numR nP EB + sr2lake6Xs lay numR nP EB) : ℕ) : ℤ) ≤
        lim.space := by exact_mod_cast hOc
    push_cast at this ⊢; linarith
  have hS' : Std { lim with space := O + sr2lake6Sr lay numR nP EB } := by
    have h1 : ((100 : ℕ) : ℤ) ≤ sr2lake6Xs lay numR nP EB := by
      exact_mod_cast sr2lake6_b_100 lay numR nP EB
    have h2 : (0 : ℤ) ≤ ((O + sr2lake6Sr lay numR nP EB : ℕ) : ℤ) := Nat.cast_nonneg _
    have h3 : (0 : ℤ) ≤ sr2lake6Xs lay numR nP EB := Nat.cast_nonneg _
    exact ⟨by show ((O + sr2lake6Sr lay numR nP EB : ℕ) : ℤ) ≤ lim.word; linarith,
      by push_cast at h1; linarith⟩
  have hch := sr2lake6_chain (lim := { lim with space := O + sr2lake6Sr lay numR nP EB })
    hEt hW (sr2lake6_code_E hcode) (sr2lake6_code_W hcode) (sr2lake6_code_fix hcode) inst π F lay
    φ v₀ j₀ hbin hrow hL hpool hEB hSeg hcx hck hRel hBIN hROW hLOFF hPOOL hLAYO hCXO hCKO hRELO
    hOU hS' le_rfl hXz (by show dp + 6 < lim.depth; omega)
    (Q := Sr2lake6PostQ inst π F lay φ v₀ j₀ μ OUTC O (sr2lake6Sr lay numR nP EB))
    (sr2lake6_hq inst π F lay φ v₀ j₀ μ OUTC O EB hEB)
  obtain ⟨σ', c, he, hc, hq⟩ := hch
  have hT := sr2lake6_T_le (CW := CW) (CEt := CEt) φ (numJ := numJ) (nP := nP) (numR := numR) hEB
  obtain ⟨body, hb, σ'', c', he', hc', hq', -⟩ := APSPResearch.Frontier.Meets.space_frame (S := O + sr2lake6Sr lay numR nP EB)
    (lim := lim) (P := P) (p := b) (d := dp) (vals := sr2lake6CoreArgs numR numJ nP BIN ROW LOFF POOL LAY lay.nTy CXP CKP REL OUTC O EB)
    (μ := μ) (T := sr2lake6T CW CEt lay numR numJ nP EB) (R := fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧ O < CLS ∧
        O + 1 + 5 * (sr2lcEdges inst π F).card ≤ CLS ∧ CLS ≤ END ∧
        END ≤ O + sr2lake6Sr lay numR nP EB ∧
        Sr2lcEdgesLoc μ' O CLS lay.nTy END inst π F (sr2lagLab φ π v₀ j₀).etup
          (sr2lake4Cls φ) ∧ ∀ a < O, a ≠ OUTC → μ' a = μ a) hsp
    ⟨_, sr2lake6_code_body hcode, σ', c, he, le_trans hc hT, hq⟩
  exact ⟨body, hb, σ'', c', he', hc', hq'⟩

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
# Hub planner core, stage D1: the core library at the root (`ModSr2Hub2PlanQCoreDEdG`)

Prefix `sr2h2qdg`. Rates of the core's space `sr2lake6Sr`, word `sr2lake6Xs` and time at
`nP = 64 n`, `EB = sr2h2qdEB n`; monotonicity in `nP`; the library `sr2h2qdg_core`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Rate

variable {M : ℕ}

theorem sr2h2qdg_GTs (n : ℕ) : sr2lake6GTs (sr2hrdLay M n) = 0 := by
  simp [sr2lake6GTs, sr2lake4GT, sr2hrdLay, sr2hplLay]

theorem sr2h2qdg_Dsum : Sr2h2qdxB 0 fun _ => sr2lake6Dsum := sr2h2qdx_const 0 _

theorem sr2h2qdg_Sr (hM : 0 < M) :
    Sr2h2qdxB 246 fun n => sr2lake6Sr (sr2hrdLay M n) n (64 * n) (sr2h2qdEB n) := by
  have u : ∀ {p : ℕ} {f : ℕ → ℕ}, Sr2h2qdxB p f → p ≤ 246 → Sr2h2qdxB 246 f :=
    fun h hp => sr2h2qdx_mono h hp
  have a1 : Sr2h2qdxB 246 fun n => 5 * sr2h2qdEB n := u (sr2h2qdx_smul 5 sr2h2qdc_EB) (by norm_num)
  have a2 : Sr2h2qdxB 246 fun n => 19 * (n * (64 * n)) :=
    u (sr2h2qdx_smul 19 (sr2h2qdx_mul sr2h2qdx_id (sr2h2qdx_smul 64 sr2h2qdx_id))) (by norm_num)
  have a3 : Sr2h2qdxB 246 fun n => n * sr2lake4WT (sr2hrdLay M n) :=
    u (sr2h2qdx_mul sr2h2qdx_id (sr2h2qdc_WT hM)) (by norm_num)
  have a4 : Sr2h2qdxB 246 fun n => 64 * n := u (sr2h2qdx_smul 64 sr2h2qdx_id) (by norm_num)
  have a5 : Sr2h2qdxB 246 fun n => n := u sr2h2qdx_id (by norm_num)
  have a6 : Sr2h2qdxB 246 fun n => sr2lagNTb (sr2hrdLay M n) := u (sr2h2qdc_NTb145 hM) (by norm_num)
  have a7 : Sr2h2qdxB 246 fun n => sr2lake6Dsum := u sr2h2qdg_Dsum (by norm_num)
  have c : Sr2h2qdxB 246 fun _ => 1 + 64 + 53 + 1 := sr2h2qdx_const 246 _
  have := sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add
    (sr2h2qdx_add (sr2h2qdx_add a1 a2) a3) a4) a5) a6) (sr2h2qdz_ClNB hM)) a7) c
  exact sr2h2qdx_le this fun n _ => by unfold sr2lake6Sr; omega

theorem sr2h2qdg_Z (hM : 0 < M) : Sr2h2qdxB 246 fun n => sr2lake6Z (sr2hrdLay M n) := by
  have u : ∀ {p : ℕ} {f : ℕ → ℕ}, Sr2h2qdxB p f → p ≤ 246 → Sr2h2qdxB 246 f :=
    fun h hp => sr2h2qdx_mono h hp
  have s1 := u (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdc_UT hM) (sr2h2qdc_OT hM)) (sr2h2qdc_FT hM))
    (by norm_num : 0 ≤ 246)
  have s2 := u (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdc_US hM) (sr2h2qdc_OS hM)) (sr2h2qdc_FS hM))
    (by norm_num : 0 ≤ 246)
  have tb : Sr2h2qdxB 246 fun n => sr2lake6TB (sr2hrdLay M n) :=
    sr2h2qdx_mono (sr2h2qdx_mul (sr2h2qdc_NTb145 hM) (sr2h2qdz_pow2WT hM)) (by norm_num)
  have w : Sr2h2qdxB 246 fun n => sr2lake4W (sr2hrdLay M n) :=
    u (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdc_FT hM) (sr2h2qdc_OT hM)) (sr2h2qdc_FS hM))
      (sr2h2qdc_OS hM)) (by norm_num)
  have := sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add
    (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add
    (sr2h2qdx_add (sr2h2qdx_add
    (u (sr2h2qdz_pow2WT hM) (by norm_num)) (u (sr2h2qdc_WT hM) (by norm_num))) tb)
    (u (sr2h2qdc_NTb145 hM) (by norm_num))) w) s1) s2)
    (u (sr2h2qdc_p17X hM) (by norm_num))) (u (sr2h2qdc_p17Z hM) (by norm_num)))
    (u (sr2h2qdc_dX hM) (by norm_num))) (u (sr2h2qdc_dZ hM) (by norm_num)))
    (u (sr2h2qdc_labS hM) (by norm_num))) (u (sr2h2qdc_labT hM) (by norm_num)))
    (sr2h2qdx_const 246 1)) (sr2h2qdz_ClNB hM)
  exact sr2h2qdx_le this fun n _ => by
    unfold sr2lake6Z; rw [sr2h2qdg_GTs, sr2h2qdz_nTy] <;> omega

theorem sr2h2qdg_X (hM : 0 < M) :
    Sr2h2qdxB 246 fun n => sr2lake6Sr (sr2hrdLay M n) n (64 * n) (sr2h2qdEB n) +
      sr2lake6Xs (sr2hrdLay M n) n (64 * n) (sr2h2qdEB n) := by
  have := sr2h2qdx_add (sr2h2qdg_Sr hM) (sr2h2qdx_add (sr2h2qdx_smul 64
    (sr2h2qdx_add (sr2h2qdg_Sr hM) (sr2h2qdg_Z hM))) (sr2h2qdx_const 246 1000))
  exact sr2h2qdx_le this fun n _ => by unfold sr2lake6Xs; omega

theorem sr2h2qdg_Sr_mono (lay : Sr2lakLay) (numR EB : ℕ) {s t : ℕ} (h : s ≤ t) :
    sr2lake6Sr lay numR s EB ≤ sr2lake6Sr lay numR t EB := by
  have := Nat.mul_le_mul_left numR h
  unfold sr2lake6Sr; omega

theorem sr2h2qdg_Xs_mono (lay : Sr2lakLay) (numR EB : ℕ) {s t : ℕ} (h : s ≤ t) :
    sr2lake6Xs lay numR s EB ≤ sr2lake6Xs lay numR t EB := by
  have := sr2h2qdg_Sr_mono lay numR EB h
  unfold sr2lake6Xs; omega

/-- **The core time at `nP = 64 n` has rate 246.** -/
theorem sr2h2qdg_Tm (hM : 0 < M) (CW CEt : ℕ) :
    Sr2h2qdxB 246 fun n => sr2lake6T CW CEt (sr2hrdLay M n) n n (64 * n) (sr2h2qdEB n) := by
  have u : ∀ {p : ℕ} {f : ℕ → ℕ}, Sr2h2qdxB p f → p ≤ 246 → Sr2h2qdxB 246 f :=
    fun h hp => sr2h2qdx_mono h hp
  have e : Sr2h2qdxB 246 fun n => CEt * (sr2h2qdEB n * (sr2lake6CbT (sr2hrdLay M n) + 1) + 1) :=
    u (sr2h2qdx_smul CEt (sr2h2qdx_add (sr2h2qdx_mono (sr2h2qdx_mul0 sr2h2qdc_EB
      (sr2h2qdx_add (sr2h2qdc_CbT hM) (sr2h2qdx_const 0 1))) le_rfl) (sr2h2qdx_const 238 1)))
      (by norm_num)
  have := sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add
    (u (sr2h2qdc_TE CW) (by norm_num)) (u (sr2h2qdc_dd hM) (by norm_num)))
    (sr2h2qdx_const 246 (53 * (12 + 6)))) (u (sr2h2qdc_PtRT hM) (by norm_num)))
    (u (sr2h2qdc_ToffRT hM) (by norm_num))) (sr2h2qdc_ClRT hM)) (sr2h2qdx_add e (sr2h2qdx_const 246 300))
  exact sr2h2qdx_le this fun n _ => by unfold sr2lake6T; omega

end Rate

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
# Hub planner core, stage D1: the core library, assembled (`ModSr2Hub2PlanQCoreDEdL`)

Prefix `sr2h2qdl2`. `sr2h2qdl2_core : ∀ M ≥ 10^12, ∃ bnd, Sr2h2qcBLib (Sr2h2qdrCore M bnd) ∧ ...`
(the `hCoreL` hypothesis of `sr2h2qcd_ed_done_of`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section HX

variable {M : ℕ}

/-- The polynomial bound of `hX0` at `nSub = 64 n`. -/
noncomputable def sr2h2qdl2H (M n : ℕ) : ℕ :=
  (4 + 5 * sr2h2qdEB n + (28 + 18 * (sr2hrdLay M n).nB + 5)) + 3 + 2 * (n * (64 * n)) + n * n +
    2 * (n * (64 * n) * (sr2hrdLay M n).nB) + n * (64 * n) * (sr2hrdLay M n).dX +
    n * (64 * n) * (sr2hrdLay M n).dZ +
    (sr2lagNTb (sr2hrdLay M n) * sr2lake4WT (sr2hrdLay M n) + sr2lake4WT (sr2hrdLay M n)) +
    sr2lake6Sr (sr2hrdLay M n) n (64 * n) (sr2h2qdEB n)

theorem sr2h2qdl2_H_le (n s : ℕ) (hs : s ≤ 64 * n) :
    sr2lake4RelEnd (sr2hrdLay M n) (sr2lakptEnd2
      (4 + 5 * sr2h2qdEB n + (sr2h2qcBRec M n s).length) n s n (sr2hrdLay M n).nB
      (sr2hrdLay M n).dX (sr2hrdLay M n).dZ) + sr2lake6Sr (sr2hrdLay M n) n s (sr2h2qdEB n) ≤
      sr2h2qdl2H M n := by
  rw [sr2h2qcBm_rec_len, sr2lakrfl_lay_len]
  have m1 : n * s ≤ n * (64 * n) := Nat.mul_le_mul_left _ hs
  have m2 : n * s * (sr2hrdLay M n).nB ≤ n * (64 * n) * (sr2hrdLay M n).nB :=
    Nat.mul_le_mul_right _ m1
  have m3 : n * s * (sr2hrdLay M n).dX ≤ n * (64 * n) * (sr2hrdLay M n).dX :=
    Nat.mul_le_mul_right _ m1
  have m4 : n * s * (sr2hrdLay M n).dZ ≤ n * (64 * n) * (sr2hrdLay M n).dZ :=
    Nat.mul_le_mul_right _ m1
  have m5 := sr2h2qdg_Sr_mono (sr2hrdLay M n) n (sr2h2qdEB n) hs
  unfold sr2h2qdl2H sr2lake4RelEnd sr2lakptEnd2 sr2lakptEnd
  omega

theorem sr2h2qdl2_H_rate (hM : 0 < M) : Sr2h2qdxB 246 fun n => sr2h2qdl2H M n := by
  have u : ∀ {p : ℕ} {f : ℕ → ℕ}, Sr2h2qdxB p f → p ≤ 246 → Sr2h2qdxB 246 f :=
    fun h hp => sr2h2qdx_mono h hp
  have nn : Sr2h2qdxB 200 fun n => n * (64 * n) :=
    sr2h2qdx_mul sr2h2qdx_id (sr2h2qdx_smul 64 sr2h2qdx_id)
  have nB : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).nB :=
    sr2h2qdz_small hM 1 fun n _ => by simp [sr2hrdLay, sr2hplLay]
  have t1 : Sr2h2qdxB 246 fun n => 4 + 5 * sr2h2qdEB n + (28 + 18 * (sr2hrdLay M n).nB + 5) :=
    sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_const 246 4) (u (sr2h2qdx_smul 5 sr2h2qdc_EB) (by norm_num)))
      (u (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_const 0 28) (sr2h2qdx_smul 18 nB))
        (sr2h2qdx_const 0 5)) (by norm_num))
  have t2 : Sr2h2qdxB 246 fun n => n * n := u (sr2h2qdx_mul sr2h2qdx_id sr2h2qdx_id) (by norm_num)
  have t3 : Sr2h2qdxB 246 fun n => n * (64 * n) * (sr2hrdLay M n).nB :=
    u (sr2h2qdx_mul0 nn nB) (by norm_num)
  have t4 : Sr2h2qdxB 246 fun n => n * (64 * n) * (sr2hrdLay M n).dX :=
    u (sr2h2qdx_mul0 nn (sr2h2qdc_dX hM)) (by norm_num)
  have t5 : Sr2h2qdxB 246 fun n => n * (64 * n) * (sr2hrdLay M n).dZ :=
    u (sr2h2qdx_mul0 nn (sr2h2qdc_dZ hM)) (by norm_num)
  have t6 : Sr2h2qdxB 246 fun n => sr2lagNTb (sr2hrdLay M n) * sr2lake4WT (sr2hrdLay M n) +
      sr2lake4WT (sr2hrdLay M n) :=
    sr2h2qdx_add (u (sr2h2qdx_mul (sr2h2qdc_NTb145 hM) (sr2h2qdc_WT hM)) (by norm_num))
      (u (sr2h2qdc_WT hM) (by norm_num))
  have := sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add
    (sr2h2qdx_add (sr2h2qdx_add t1 (sr2h2qdx_const 246 3)) (sr2h2qdx_smul 2 (u nn (by norm_num)))) t2)
    (sr2h2qdx_smul 2 t3)) t4) t5) t6) (sr2h2qdg_Sr hM)
  exact sr2h2qdx_le this fun n _ => by unfold sr2h2qdl2H; omega

theorem sr2h2qdl2_hX0 (hM : 0 < M) : ∃ sX kX : ℕ, ∀ n s : ℕ, s ≤ 64 * n →
    sr2lake4RelEnd (sr2hrdLay M n) (sr2lakptEnd2
      (4 + 5 * sr2h2qdEB n + (sr2h2qcBRec M n s).length) n s n (sr2hrdLay M n).nB
      (sr2hrdLay M n).dX (sr2hrdLay M n).dZ) + sr2lake6Sr (sr2hrdLay M n) n s (sr2h2qdEB n) ≤
      polyBound sX kX [n] := by
  obtain ⟨A, e, h⟩ := sr2h2qdx_pb (sr2h2qdl2_H_rate hM)
  refine ⟨A, e, fun n s hs => (sr2h2qdl2_H_le n s hs).trans ((h n).trans ?_)⟩
  unfold polyBound
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

end HX

section Lib

variable {M : ℕ}

/-- The need of the core library (a function of `[n]`). -/
noncomputable def sr2h2qdl2Need (M : ℕ) (ps : List ℕ) : Need :=
  ⟨sr2lake6Sr (sr2hrdLay M (ps.getD 0 0)) (ps.getD 0 0) (64 * ps.getD 0 0) (sr2h2qdEB (ps.getD 0 0)) +
    sr2lake6Xs (sr2hrdLay M (ps.getD 0 0)) (ps.getD 0 0) (64 * ps.getD 0 0) (sr2h2qdEB (ps.getD 0 0)),
   sr2lake6Sr (sr2hrdLay M (ps.getD 0 0)) (ps.getD 0 0) (64 * ps.getD 0 0) (sr2h2qdEB (ps.getD 0 0)) +
    sr2lake6Xs (sr2hrdLay M (ps.getD 0 0)) (ps.getD 0 0) (64 * ps.getD 0 0) (sr2h2qdEB (ps.getD 0 0)),
   10⟩

theorem sr2h2qdl2_need_poly (hM : 0 < M) : PolyNeedN (sr2h2qdl2Need M) :=
  sr2lakrv_polyNeedN (f := fun n => ⟨sr2lake6Sr (sr2hrdLay M n) n (64 * n) (sr2h2qdEB n) +
      sr2lake6Xs (sr2hrdLay M n) n (64 * n) (sr2h2qdEB n),
    sr2lake6Sr (sr2hrdLay M n) n (64 * n) (sr2h2qdEB n) +
      sr2lake6Xs (sr2hrdLay M n) n (64 * n) (sr2h2qdEB n), 10⟩) (fun ps => rfl)
    (sr2h2qdx_pb (sr2h2qdg_X hM)) (sr2h2qdx_pb (sr2h2qdg_X hM)) (sr2lakrv_pb_const 10)

theorem sr2h2qdl2_code {Prog : Program} {o : ℕ} {code : ℕ → List Stmt}
    (h : sr2hbAt Prog o (code o)) : Sr2lkrgCode code Prog o := fun i hi =>
  (h i hi).trans (List.getElem?_eq_getElem hi).symm

/-- **The wEdges core library at the root.** -/
theorem sr2h2qdl2_core (hM : 0 < M) :
    ∃ bnd : ℕ → ℕ → ℕ, Sr2h2qcBLib (Sr2h2qdrCore M bnd) ∧
      ∃ sX kX : ℕ, ∀ n s : ℕ, s ≤ 64 * n →
        sr2lake4RelEnd (sr2hrdLay M n) (sr2lakptEnd2
          (4 + 5 * sr2h2qdEB n + (sr2h2qcBRec M n s).length) n s n (sr2hrdLay M n).nB
          (sr2hrdLay M n).dX (sr2hrdLay M n).dZ) + bnd n s ≤ polyBound sX kX [n] := by
  obtain ⟨codeE, CEt, hEt⟩ := sr2lkrgEt_goal
  obtain ⟨codeW, CW, hW⟩ := sr2lkrgWE_goal
  have spec := sr2h2qdk_core hEt hW
  obtain ⟨C, k, hbud⟩ := sr2h2qdx_budget (sr2h2qdg_Tm hM CW CEt) (by norm_num)
  refine ⟨fun n s => sr2lake6Sr (sr2hrdLay M n) n s (sr2h2qdEB n), ⟨sr2lake6CoreCode codeE codeW,
    0, C, k, sr2h2qdl2Need M, sr2h2qdl2_need_poly hM, fun Prog o hat => ?_⟩, sr2h2qdl2_hX0 hM⟩
  intro lim d n nSub numI w inst π F φ v₀ j₀ μ BIN ROW LOFF POOL LAY CXP CKP REL OUTC O hs hbin hrow
    hL hpool hEB hSeg hcx hck hRel hBIN hROW hLOFF hPOOL hLAYO hCXO hCKO hRELO hOU hn hOk
  have hle : sr2lake6Sr (sr2hrdLay M n) n nSub (sr2h2qdEB n) +
      sr2lake6Xs (sr2hrdLay M n) n nSub (sr2h2qdEB n) ≤
      sr2lake6Sr (sr2hrdLay M n) n (64 * n) (sr2h2qdEB n) +
      sr2lake6Xs (sr2hrdLay M n) n (64 * n) (sr2h2qdEB n) := by
    have := sr2h2qdg_Sr_mono (sr2hrdLay M n) n (sr2h2qdEB n) hs
    have := sr2h2qdg_Xs_mono (sr2hrdLay M n) n (sr2h2qdEB n) hs
    omega
  have hok : (sr2h2qdkNeed (sr2hrdLay M n) n nSub (sr2h2qdEB n)).Ok lim O d :=
    Need.Ok.mono (r := sr2h2qdl2Need M [n]) hOk hle (Nat.add_le_add_left hle O) le_rfl
  have hm := spec Prog (o + 0) (sr2h2qdl2_code (by simpa using hat)) lim d inst π F (sr2hrdLay M n) φ
    v₀ j₀ μ BIN ROW LOFF POOL LAY CXP CKP REL OUTC O (sr2h2qdEB n) hbin hrow hL hpool hEB hSeg hcx hck
    hRel hBIN hROW hLOFF hPOOL hLAYO hCXO hCKO hRELO hOU hok
  refine hm.mono ?_ fun res μ' ⟨CLS, END, h1, h2, _, h3, h4, h5, h6, h7⟩ =>
    ⟨CLS, END, h1, h2, h3, h4, h5, h6, h7⟩
  exact (sr2h2qdc_T_mono CW CEt _ n n (sr2h2qdEB n) (hs : nSub ≤ 64 * n)).trans (hbud n hn)

end Lib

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
# W16(a) affine kind RAM, REL: the size expression (`ModSr2LayAffineKindRamRelLN`)

Prefix `sr2lake5l`. The expression `sr2lake5lEN` computes the length `NTb · WT + WT` of the
REL/GT array from the layout header (`LAY` at level 1): `labS` (field 18), `labT` (19), `dX` (1),
`dZ` (2), `FT` (26), `OT` (25). `sr2lake5l_eN`: its value, under `Sr2lake5Cx L (4 Y) W` and the
size facts.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The array length `NTb · WT + WT`. -/
def sr2lake5lEN : Sr2lnkrexE :=
  .add (.mul (.mul (.mul (.mul (.mul (.mul (sr2lake5eH 18) (sr2lake5eH 19)) (sr2lake5eH 18))
    (sr2lake5eH 19)) (sr2lake5eP17 (sr2lake5eH 1))) (sr2lake5eP17 (sr2lake5eH 2)))
    (.add (sr2lake5eH 26) (sr2lake5eH 25))) (.add (sr2lake5eH 26) (sr2lake5eH 25))

/-- The array length. -/
def sr2lake5lN (lay : Sr2lakLay) : ℕ := sr2lagNTb lay * sr2lake4WT lay + sr2lake4WT lay

theorem sr2lake5l_NTb_pos (lay : Sr2lakLay) : 0 < sr2lagNTb lay := by
  have := sr2lalb_labS_pos lay; have := sr2lalb_labT_pos lay
  unfold sr2lagNTb; positivity

theorem sr2lake5l_N_le (lay : Sr2lakLay) :
    sr2lake5lN lay ≤ 2 * (sr2lagNTb lay * (sr2lake4WT lay + 1)) := by
  have := sr2lake5l_NTb_pos lay
  have : sr2lake4WT lay ≤ sr2lagNTb lay * (sr2lake4WT lay + 1) := by nlinarith
  unfold sr2lake5lN; nlinarith

namespace Sr2lake5G

variable {L Y : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {lay : Sr2lakLay} {φ : Sr2lakDig lay} {FR LAY : ℕ} {K : Sr2lake5K}

theorem lhdr (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (h1 : 1 < env.length) (h1v : env.getD 1 0 = LAY) {e x : ℕ} (he : e < 28)
    (hv : (sr2lakqHdr lay).getD e 0 = x) (hx : x < 2 ^ Y) :
    Sr2lake5G L W S PB D ν (sr2lake5eH e) env x := by
  rw [← hv]
  exact eH cx hm he h1 h1v (by rw [hv]; exact sr2lake5_pow4 hx)

theorem sr2lake5l_lt_of_mul {x y B : ℕ} (hy : 0 < y) (h : x * y < B) : x < B :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hy) h

set_option maxHeartbeats 1000000 in
/-- **The size expression.** -/
theorem lN (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (h1 : 1 < env.length) (h1v : env.getD 1 0 = LAY) :
    Sr2lake5G L W S PB D ν sr2lake5lEN env (sr2lake5lN lay) := by
  have hS := sr2lalb_labS_pos lay
  have hT := sr2lalb_labT_pos lay
  have hX : 0 < 17 ^ lay.dX := by positivity
  have hZ : 0 < 17 ^ lay.dZ := by positivity
  have hNT := sy.NT
  have hP := sr2lake5l_NTb_pos lay
  have b6 : sr2lagNTb lay * sr2lake4WT lay < 2 ^ Y :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hNT
  have b5 : sr2lagNTb lay < 2 ^ Y := sr2lake5l_lt_of_mul (by omega) hNT
  have bW : sr2lake4WT lay < 2 ^ Y :=
    lt_of_le_of_lt (by nlinarith : sr2lake4WT lay ≤ sr2lagNTb lay * (sr2lake4WT lay + 1)) hNT
  have b5' : lay.labS * lay.labT * lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ < 2 ^ Y := b5
  have b4 := sr2lake5l_lt_of_mul hZ b5'
  have b3 := sr2lake5l_lt_of_mul hX b4
  have b2 := sr2lake5l_lt_of_mul hT b3
  have b1 := sr2lake5l_lt_of_mul hS b2
  have bS := sr2lake5l_lt_of_mul hT b1
  have bT : lay.labT < 2 ^ Y := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hS) b1
  have bX : 17 ^ lay.dX < 2 ^ Y := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) b4
  have bZ : 17 ^ lay.dZ < 2 ^ Y := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) b5'
  have hdX : lay.dX ≤ L := by
    have := sy.sz; have := cx.hL; unfold sr2lakqSz at *; omega
  have hdZ : lay.dZ ≤ L := by
    have := sy.sz; have := cx.hL; unfold sr2lakqSz at *; omega
  have hdXY : lay.dX < 2 ^ Y := by
    have := sy.sz; exact sy.lt (by unfold sr2lakqSz at *; omega)
  have hdZY : lay.dZ < 2 ^ Y := by
    have := sy.sz; exact sy.lt (by unfold sr2lakqSz at *; omega)
  have gS := lhdr (D := D) cx hm h1 h1v (e := 18) (x := lay.labS) (by norm_num) rfl bS
  have gT := lhdr (D := D) cx hm h1 h1v (e := 19) (x := lay.labT) (by norm_num) rfl bT
  have gX := lhdr (D := D) cx hm h1 h1v (e := 1) (x := lay.dX) (by norm_num) rfl hdXY
  have gZ := lhdr (D := D) cx hm h1 h1v (e := 2) (x := lay.dZ) (by norm_num) rfl hdZY
  have gF := lhdr (D := D) cx hm h1 h1v (e := 26) (x := lay.FT) (by norm_num) rfl
    (show lay.FT < 2 ^ Y from sy.lt sy.FT)
  have gO := lhdr (D := D) cx hm h1 h1v (e := 25) (x := lay.OT) (by norm_num) rfl
    (show lay.OT < 2 ^ Y from sy.lt sy.OT)
  have gW : Sr2lake5G L W S PB D ν (.add (sr2lake5eH 26) (sr2lake5eH 25)) env (sr2lake4WT lay) :=
    addY cx gF gO (sy.lt sy.FT) (sy.lt sy.OT)
  have gPX := eP17 cx gX hdX (sr2lake5_pow4 bX)
  have gPZ := eP17 cx gZ hdZ (sr2lake5_pow4 bZ)
  have g1 := mulY cx gS gT bS bT
  have g2 := mulY cx g1 gS b1 bS
  have g3 := mulY cx g2 gT b2 bT
  have g4 := mulY cx g3 gPX b3 bX
  have g5 := mulY cx g4 gPZ b4 bZ
  have g6 := mulY cx g5 gW b5' bW
  exact add g6 gW (cx.le (sr2lake5_add4 b6 bW))

end Sr2lake5G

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
# W16(a) affine kind RAM, REL: constants and size facts at the recipe layout
(`ModSr2LayAffineKindRamRelLS`)

Prefix `sr2lake5l`.
* `sr2lake5lK L n`: the table constants (`nT = nb`, types `sr2lakTys L n`,
  `Wb = Wc + Σ_j nJ_j`, `Rc = 272 · Wc!`), and the link `sr2lake5l_LK`.
* `sr2lake5lY L n t = 40 t + C0 + TL + 10` (`C0 = 10 + 2^Wc (1 + Wc)`): for every
  `t ≥ Wc · nB, Wu · nB`, the size facts `Sr2lake5Sy lay K (Y t)` hold (`sr2lake5l_Sy`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

/-- The width bound `Wb = Wc + Σ_j nJ_j`. -/
noncomputable def sr2lake5lWb (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  sr2lakzwWc L n + ∑ j : Fin L.nb, (sr2lakTy L n j).nJ

/-- **The table constants** at `(L, n)`. -/
noncomputable def sr2lake5lK (L : Sr2LaySpec) (n : ℕ) : Sr2lake5K :=
  ⟨L.nb, sr2lakTys L n, sr2lake5lWb L n, sr2lakqenRc L n⟩

/-- The digit-count constant `C0 = 10 + 2^Wc (1 + Wc)`. -/
noncomputable def sr2lake5lC0 (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  10 + 2 ^ sr2lakzwWc L n * (1 + sr2lakzwWc L n)

/-- **The size** `Y(t) = 40 t + C0 + TL + 10`. -/
noncomputable def sr2lake5lY (L : Sr2LaySpec) (n t : ℕ) : ℕ :=
  40 * t + sr2lake5lC0 L n + sr2lake5TL (sr2lake5lK L n) + 10

section Sz

variable (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lake5l_Wc_pos : 1 ≤ sr2lakzwWc L n := by unfold sr2lakzwWc; omega

theorem sr2lake5l_ty_le (j : ℕ) (hj : j < L.nb) :
    (sr2lakTys L n j).nF ≤ sr2lake5lWb L n ∧ (sr2lakTys L n j).nO ≤ sr2lake5lWb L n ∧
      (sr2lakTys L n j).nIn ≤ sr2lake5lWb L n := by
  have hge := sr2lakzw_Wc_ge L n ⟨j, hj⟩
  have hJ := Finset.single_le_sum (f := fun j : Fin L.nb => (sr2lakTy L n j).nJ)
    (fun _ _ => Nat.zero_le _) (mem_univ ⟨j, hj⟩)
  unfold sr2lakTys; rw [dif_pos hj]
  unfold sr2lakzwWt at hge
  unfold sr2lake5lWb Sr2lakTy.nIn
  refine ⟨by omega, by omega, by omega⟩

/-- **The link** at the recipe layout. -/
theorem sr2lake5l_LK : Sr2lake5LK (sr2lakLay L n η N es) (sr2lake5lK L n) where
  bt := sr2lakro_blkTy_lt L n η N es
  ty := fun _ _ => rfl
  nF := fun j hj => (sr2lake5l_ty_le L n j hj).1
  nO := fun j hj => (sr2lake5l_ty_le L n j hj).2.1
  nIn := fun j hj => (sr2lake5l_ty_le L n j hj).2.2
  rad := sr2lakzw_rad_le L n η N es

theorem sr2lake5l_NTb_le {lay : Sr2lakLay} {T : ℕ} (hAP : lay.AP ≤ T) (hSP : lay.SP ≤ T)
    (hRL : lay.RL ≤ T) (hTP : lay.TP ≤ T) (hRT : lay.RT ≤ T) (hdX : lay.dX ≤ T)
    (hdZ : lay.dZ ≤ T) : sr2lagNTb lay ≤ 2 ^ (28 * T) := by
  have p2 : ∀ d, d ≤ T → 2 ^ d ≤ 2 ^ T := fun d hd => Nat.pow_le_pow_right (by norm_num) hd
  have p17 : ∀ d, d ≤ T → 17 ^ d ≤ 32 ^ T := fun d hd =>
    (Nat.pow_le_pow_left (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) hd)
  have hlabS : lay.labS ≤ 2 ^ T * 32 ^ T * 2 ^ T :=
    Nat.mul_le_mul (Nat.mul_le_mul (p2 _ hAP) (p17 _ hSP)) (p2 _ hRL)
  have hlabT : lay.labT ≤ 2 ^ T * 2 ^ T := Nat.mul_le_mul (p2 _ hTP) (p2 _ hRT)
  have e : 2 ^ (28 * T) = (2 ^ T * 32 ^ T * 2 ^ T) * (2 ^ T * 2 ^ T) * (2 ^ T * 32 ^ T * 2 ^ T) *
      (2 ^ T * 2 ^ T) * 32 ^ T * 32 ^ T := by
    rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul]
    simp only [← pow_add]; congr 1; ring
  rw [e]
  unfold sr2lagNTb
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul hlabS hlabT) hlabS) hlabT) (p17 _ hdX)) (p17 _ hdZ)

set_option maxHeartbeats 2000000 in
/-- **The size facts** at the recipe layout. -/
theorem sr2lake5l_Sy {t : ℕ}
    (hT : sr2lakzwWc L n * (sr2lakLay L n η N es).nB ≤ t)
    (hU : sr2lake0mWu L n * (sr2lakLay L n η N es).nB ≤ t) :
    Sr2lake5Sy (sr2lakLay L n η N es) (sr2lake5lK L n) (sr2lake5lY L n t) := by
  set lay := sr2lakLay L n η N es with hlay
  set W := sr2lakzwWc L n
  set T := W * lay.nB with hTd
  have hW1 : 1 ≤ W := sr2lake5l_Wc_pos L n
  have hge := sr2lakzw_Wc_ge L n
  have tl : ∀ f : Sr2lakTy → ℕ, (∀ j : Fin L.nb, f (sr2lakTy L n j) ≤ W) → lay.tot f ≤ T :=
    fun f hf => sr2lakzw_tot_le L n η N es f hf
  have hmF : lay.mF ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hmO : lay.mO ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hSP : lay.SP ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hAP : lay.AP ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hRL : lay.RL ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hTP : lay.TP ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hRT : lay.RT ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hRHO : lay.RHO ≤ T := tl _ fun j => by
    have := hge j; unfold sr2lakzwWt at this; show (sr2lakTy L n j).rho ≤ W; omega
  have hdX : lay.dX ≤ T := sr2lakzw_blk_le L n η N es (sr2lakDXk L n) fun j => by
    have := hge j; omega
  have hdZ : lay.dZ ≤ T := sr2lakzw_blk_le L n η N es (sr2lakDZk L n) fun j => by
    have := hge j; omega
  have hnB : lay.nB ≤ T := Nat.le_mul_of_pos_left _ hW1
  have hx := sr2lake0m_x_le L n η N es
  rw [← hlay] at hx
  have hC0 : sr2lake5lC0 L n < 2 ^ sr2lake5lC0 L n := Nat.lt_two_pow_self
  have hY : sr2lake5lY L n t = 40 * t + sr2lake5lC0 L n + sr2lake5TL (sr2lake5lK L n) + 10 := rfl
  -- the digit count
  have hND : sr2lagND lay < 2 ^ sr2lake5lY L n t := by
    have h1 := sr2lakzw_nd_le L n η N es
    rw [← hlay] at h1
    have e1 : (10 + 2 ^ sr2lakzwWc L n * (1 + sr2lakzwWc L n)) = sr2lake5lC0 L n := rfl
    rw [e1] at h1
    calc sr2lagND lay < 2 ^ sr2lake5lC0 L n * 2 ^ (8 * T) :=
          lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_right hC0 (by positivity))
      _ = 2 ^ (sr2lake5lC0 L n + 8 * T) := by rw [pow_add]
      _ ≤ 2 ^ sr2lake5lY L n t := Nat.pow_le_pow_right (by norm_num) (by rw [hY]; omega)
  -- the table count
  have hNT : sr2lagNTb lay * (sr2lake4WT lay + 1) < 2 ^ sr2lake5lY L n t := by
    have hNTb := sr2lake5l_NTb_le hAP hSP hRL hTP hRT hdX hdZ
    have hWT : sr2lake4WT lay + 1 ≤ 2 ^ (3 * t) := by
      have h1 : sr2lake4WT lay + 1 ≤ 2 ^ sr2lake4WT lay := Nat.lt_two_pow_self
      have h2 : sr2lake4WT lay ≤ 3 * t := by
        unfold sr2lake4WT
        have := Nat.mul_le_mul_left 3 hU; omega
      exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
    calc sr2lagNTb lay * (sr2lake4WT lay + 1) ≤ 2 ^ (28 * T) * 2 ^ (3 * t) :=
          Nat.mul_le_mul hNTb hWT
      _ = 2 ^ (28 * T + 3 * t) := by rw [pow_add]
      _ < 2 ^ sr2lake5lY L n t := Nat.pow_lt_pow_right (by norm_num) (by rw [hY]; omega)
  have hU3 : 3 * (sr2lake0mWu L n * lay.nB) ≤ 3 * t := Nat.mul_le_mul_left 3 hU
  exact
    { Y2 := by rw [hY]; omega
      TL := by rw [hY]; omega
      Wb1 := by show 1 ≤ sr2lake5lWb L n; unfold sr2lake5lWb; omega
      sz := by unfold sr2lakqSz; rw [hY]; omega
      FT := by rw [hY]; omega
      OT := by rw [hY]; omega
      FS := by rw [hY]; omega
      OS := by rw [hY]; omega
      ND := hND
      NT := hNT }

theorem sr2lake5l_Y10 (t : ℕ) : 10 ≤ sr2lake5lY L n t := by unfold sr2lake5lY; omega

theorem sr2lake5l_Y_mono {t t' : ℕ} (h : t ≤ t') : sr2lake5lY L n t ≤ sr2lake5lY L n t' := by
  unfold sr2lake5lY; omega

end Sz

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
# W16(a) affine kind RAM, REL: the package (`ModSr2LayAffineKindRamRelLG`)

Prefix `sr2lake5l`. **`sr2lake5l_goal`: `Sr2lake5EntJ (sr2lake5lK L n) e → Sr2lake4RelGoal S L n`.**

* Code `[top, fill, entry e, size eN, div, pow2, log2]` at `b … b + 6`; scratch depth
  `D = 5 + Dep e + Dep eN`.
* Sizes: `t_t = (Wc + Wu) · nB` (layout) for time, `t_N = (Wc + Wu) · nb · B(N)` for the need
  (`nB ≤ nb · B(N)`); `Y = sr2lake5lY L n t`; the expressions run under
  `Sr2lake5Cx L_t (4 Y_t) word` with `L_t = 8 Y_t + 4`.
* Need: word `2^(8 Y_N + 4)`, cells `2^(Y_N + 1) + D`, depth 3.
* Time: `TB L_t e ≤ Nd e (100 + 30 L_t)(L_t + 1)^{Dp e}` and `L_t + 1 ≤ A (Sz + 1)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSectionVars false

/-! ## 1. Memory -/

theorem sr2lake5l_M {lay : Sr2lakLay} {φ : Sr2lakDig lay} {μ ν : ℕ → ℤ} {FR LAY O S PB : ℕ}
    {W : ℤ} (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ)) (hfr : FR + sr2lagND lay ≤ O)
    (hlay : Seg μ LAY (sr2lakqLay lay)) (hlayl : LAY + (sr2lakqLay lay).length ≤ O)
    (hag : ∀ a < O, ν a = μ a) (hOP : O ≤ PB) (hPS : PB ≤ S) (hSW : (S : ℤ) ≤ W) :
    Sr2lake5M lay φ S PB W ν FR LAY := by
  have hseg : Seg ν LAY (sr2lakqLay lay) := fun i hi => by
    rw [hag _ (by omega)]; exact hlay i hi
  have hlen := sr2lakqk_lay_len lay
  refine ⟨fun s hs => ?_, fun e he => sr2lakqep_hdr hseg he,
    fun β hβ e he => sr2lakqk_seg_blk hseg hβ he, by omega, by omega, hPS, hSW⟩
  rw [hag _ (by omega)]
  have hl : s < (sr2lcDigits φ).length := by simp [sr2lcDigits, hs]
  rw [hdig s hl]
  simp [sr2lcDigits, sr2lagD, hs]

/-! ## 2. Code -/

/-- The scratch depth. -/
def sr2lake5lD (e : Sr2lnkrexE) : ℕ := 5 + sr2lnkrexDep e + sr2lnkrexDep sr2lake5lEN

/-- **The code** `[top, fill, entry, size, div, pow2, log2]`. -/
def sr2lake5lCode (e : Sr2lnkrexE) (b : ℕ) : List Stmt :=
  [sr2lake5lTop (b + 3) (b + 1), sr2lake5lFill (b + 2),
    sr2lnkrexBody 5 4 (b + 4) (b + 5) (b + 6) e,
    sr2lnkrexBody 5 4 (b + 4) (b + 5) (b + 6) sr2lake5lEN, srDivNatBody, paPow2Body, srLog2Body]

/-! ## 3. Sizes -/

/-- The size for time, `(Wc + Wu) · nB`. -/
noncomputable def sr2lake5lTt (L : Sr2LaySpec) (n : ℕ) (lay : Sr2lakLay) : ℕ :=
  (sr2lakzwWc L n + sr2lake0mWu L n) * lay.nB

/-- The size for the need, `(Wc + Wu) · nb · B(N)`. -/
noncomputable def sr2lake5lTN (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) : ℕ :=
  (sr2lakzwWc L n + sr2lake0mWu L n) * (L.nb * sr2lakrvB (sr2lakrvBc L n η) N)

/-- The loop bound for time. -/
noncomputable def sr2lake5lLt (L : Sr2LaySpec) (n : ℕ) (lay : Sr2lakLay) : ℕ :=
  8 * sr2lake5lY L n (sr2lake5lTt L n lay) + 4

/-- **The need.** -/
noncomputable def sr2lake5lNeedF (L : Sr2LaySpec) (n : ℕ) (e : Sr2lnkrexE) (η : ℚ) (N : ℕ) :
    Need :=
  ⟨2 ^ (8 * sr2lake5lY L n (sr2lake5lTN L n η N) + 4),
    2 ^ (sr2lake5lY L n (sr2lake5lTN L n η N) + 1) + sr2lake5lD e, 3⟩

noncomputable def sr2lake5lNeed (L : Sr2LaySpec) (n : ℕ) (e : Sr2lnkrexE) (η : ℚ) (ps : List ℕ) :
    Need := sr2lake5lNeedF L n e η (ps.getD 0 0)

/-- **The time.** -/
noncomputable def sr2lake5lTime (L : Sr2LaySpec) (n : ℕ) (e : Sr2lnkrexE) (η : ℚ) (N : ℕ)
    (es : List ℕ) : ℕ :=
  sr2lake5lTT (sr2lake5lN (sr2lakLay L n η N es))
    (sr2lake5TB (sr2lake5lLt L n (sr2lakLay L n η N es)) sr2lake5lEN)
    (sr2lake5TB (sr2lake5lLt L n (sr2lakLay L n η N es)) e)

theorem sr2lake5l_pb_aux (a C D : ℕ) :
    (Sr2lakrvPB fun N => 2 ^ (8 * ((40 * a) * (Nat.log2 N + 1) + C) + 4)) ∧
    (Sr2lakrvPB fun N => 2 ^ ((40 * a) * (Nat.log2 N + 1) + C + 1) + D) := by
  have e1 : ∀ N, 2 ^ (8 * ((40 * a) * (Nat.log2 N + 1) + C) + 4) =
      2 ^ (8 * C + 4) * 2 ^ ((320 * a) * (Nat.log2 N + 1)) := fun N => by
    rw [← pow_add]; congr 1; ring
  have e2 : ∀ N, 2 ^ ((40 * a) * (Nat.log2 N + 1) + C + 1) + D =
      2 ^ (C + 1) * 2 ^ ((40 * a) * (Nat.log2 N + 1)) + D := fun N => by
    rw [← pow_add]; congr 2; ring
  simp only [e1, e2]
  exact ⟨sr2lakrv_pb_mul (sr2lakrv_pb_const _) (sr2lakrv_pb_exp _),
    sr2lakrv_pb_add (sr2lakrv_pb_mul (sr2lakrv_pb_const _) (sr2lakrv_pb_exp _))
      (sr2lakrv_pb_const _)⟩

theorem sr2lake5l_need_poly (L : Sr2LaySpec) (n : ℕ) (e : Sr2lnkrexE) (η : ℚ) :
    PolyNeedN (sr2lake5lNeed L n e η) := by
  have eY : ∀ N, sr2lake5lY L n (sr2lake5lTN L n η N) =
      (40 * ((sr2lakzwWc L n + sr2lake0mWu L n) * (L.nb * sr2lakrvBc L n η))) *
        (Nat.log2 N + 1) + (sr2lake5lC0 L n + sr2lake5TL (sr2lake5lK L n) + 10) :=
    fun N => by unfold sr2lake5lY sr2lake5lTN sr2lakrvB; ring
  have h := sr2lake5l_pb_aux ((sr2lakzwWc L n + sr2lake0mWu L n) * (L.nb * sr2lakrvBc L n η))
    (sr2lake5lC0 L n + sr2lake5TL (sr2lake5lK L n) + 10) (sr2lake5lD e)
  simp only [← eY] at h
  exact sr2lakrv_polyNeedN (f := sr2lake5lNeedF L n e η) (fun ps => rfl) h.1 h.2
    (sr2lakrv_pb_const 3)

/-! ## 4. Time -/

theorem sr2lake5l_tb {Lt Sz A d nd c : ℕ} (hL : Lt + 1 ≤ A * (Sz + 1)) (hd : d + 1 ≤ c)
    (hA : 1 ≤ A) :
    nd * (100 + 30 * Lt) * (Lt + 1) ^ d ≤ 100 * nd * A ^ c * (Sz + 1) ^ c := by
  have h1 : (Lt + 1) ^ (d + 1) ≤ A ^ c * (Sz + 1) ^ c := by
    calc (Lt + 1) ^ (d + 1) ≤ (A * (Sz + 1)) ^ (d + 1) := Nat.pow_le_pow_left hL _
      _ = A ^ (d + 1) * (Sz + 1) ^ (d + 1) := mul_pow _ _ _
      _ ≤ A ^ c * (Sz + 1) ^ c := Nat.mul_le_mul (Nat.pow_le_pow_right hA hd)
          (Nat.pow_le_pow_right (by omega) hd)
  have h2 : nd * (100 + 30 * Lt) * (Lt + 1) ^ d ≤ 100 * nd * (Lt + 1) ^ (d + 1) := by
    rw [pow_succ]
    have : 100 + 30 * Lt ≤ 100 * (Lt + 1) := by omega
    calc nd * (100 + 30 * Lt) * (Lt + 1) ^ d ≤ nd * (100 * (Lt + 1)) * (Lt + 1) ^ d :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
      _ = 100 * nd * ((Lt + 1) ^ d * (Lt + 1)) := by ring
  calc _ ≤ 100 * nd * (Lt + 1) ^ (d + 1) := h2
    _ ≤ 100 * nd * (A ^ c * (Sz + 1) ^ c) := Nat.mul_le_mul_left _ h1
    _ = _ := by ring

/-- The loop-bound constant `A` with `L_t + 1 ≤ A (Sz + 1)`. -/
noncomputable def sr2lake5lA (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  320 * (sr2lakzwWc L n + sr2lake0mWu L n) + 8 * (sr2lake5lC0 L n +
    sr2lake5TL (sr2lake5lK L n) + 10) + 5

theorem sr2lake5l_Lt_aux {w C nB Sz : ℕ} (hnB : nB ≤ Sz) :
    8 * (40 * (w * nB) + C) + 4 + 1 ≤ (320 * w + 8 * C + 5) * (Sz + 1) := by
  have h1 : w * nB ≤ w * Sz := Nat.mul_le_mul_left _ hnB
  have e : (320 * w + 8 * C + 5) * (Sz + 1) = 320 * (w * Sz) + 320 * w + (8 * C + 5) * (Sz + 1) := by
    ring
  have : 8 * C + 5 ≤ (8 * C + 5) * (Sz + 1) := Nat.le_mul_of_pos_right _ (by omega)
  rw [e]; omega

theorem sr2lake5l_Lt_le (L : Sr2LaySpec) (n : ℕ) (lay : Sr2lakLay) :
    sr2lake5lLt L n lay + 1 ≤ sr2lake5lA L n * (sr2lakqSz lay + 1) := by
  have hnB : lay.nB ≤ sr2lakqSz lay := by unfold sr2lakqSz; omega
  have h := sr2lake5l_Lt_aux (w := sr2lakzwWc L n + sr2lake0mWu L n)
    (C := sr2lake5lC0 L n + sr2lake5TL (sr2lake5lK L n) + 10) hnB
  have e1 : sr2lake5lLt L n lay = 8 * (40 * ((sr2lakzwWc L n + sr2lake0mWu L n) * lay.nB) +
      (sr2lake5lC0 L n + sr2lake5TL (sr2lake5lK L n) + 10)) + 4 := by
    unfold sr2lake5lLt sr2lake5lY sr2lake5lTt; ring
  have e2 : sr2lake5lA L n = 320 * (sr2lakzwWc L n + sr2lake0mWu L n) +
      8 * (sr2lake5lC0 L n + sr2lake5TL (sr2lake5lK L n) + 10) + 5 := rfl
  rw [e1, e2]; exact h

/-- The time constants. -/
noncomputable def sr2lake5lCt (L : Sr2LaySpec) (n : ℕ) (e : Sr2lnkrexE) : ℕ :=
  100 * sr2lake5Nd sr2lake5lEN * sr2lake5lA L n ^ (sr2lake5Dp e + sr2lake5Dp sr2lake5lEN + 1) +
    2 * (100 * sr2lake5Nd e * sr2lake5lA L n ^ (sr2lake5Dp e + sr2lake5Dp sr2lake5lEN + 1) + 120)
    + 210

theorem sr2lake5l_time_aux {A Lt Sz X n tN tE ndE ndN dE dN : ℕ} (hA : 1 ≤ A)
    (hLt : Lt + 1 ≤ A * (Sz + 1)) (hE : tE ≤ ndE * (100 + 30 * Lt) * (Lt + 1) ^ dE)
    (hN : tN ≤ ndN * (100 + 30 * Lt) * (Lt + 1) ^ dN) (hn : n ≤ 2 * X) :
    tN + (n * (tE + 120) + 10) + 200 ≤
      (100 * ndN * A ^ (dE + dN + 1) + 2 * (100 * ndE * A ^ (dE + dN + 1) + 120) + 210) *
        (X + 1) * (Sz + 1) ^ (dE + dN + 1) := by
  have hE' := hE.trans (sr2lake5l_tb (c := dE + dN + 1) hLt (by omega) hA)
  have hN' := hN.trans (sr2lake5l_tb (c := dE + dN + 1) hLt (by omega) hA)
  have hQ1 : 1 ≤ (Sz + 1) ^ (dE + dN + 1) := Nat.one_le_pow _ _ (by omega)
  generalize (Sz + 1) ^ (dE + dN + 1) = Q at hE' hN' hQ1 ⊢
  generalize 100 * ndE * A ^ (dE + dN + 1) = ce at hE' hN' ⊢
  generalize 100 * ndN * A ^ (dE + dN + 1) = cn at hE' hN' ⊢
  have h1 : tE + 120 ≤ (ce + 120) * Q := by nlinarith
  have h2 : n * (tE + 120) ≤ 2 * X * ((ce + 120) * Q) := Nat.mul_le_mul hn h1
  have e3 : (cn + 2 * (ce + 120) + 210) * (X + 1) * Q =
      cn * Q * (X + 1) + 2 * X * ((ce + 120) * Q) + 2 * ((ce + 120) * Q) + 210 * Q * (X + 1) := by
    ring
  rw [e3]
  have h4 : cn * Q ≤ cn * Q * (X + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h5 : 210 ≤ 210 * Q * (X + 1) := by
    have : 1 ≤ Q * (X + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  omega

theorem sr2lake5l_time_le (L : Sr2LaySpec) (n : ℕ) (e : Sr2lnkrexE) (η : ℚ) (N : ℕ)
    (es : List ℕ) :
    sr2lake5lTime L n e η N es ≤ sr2lake4RelT (sr2lake5lCt L n e)
      (sr2lake5Dp e + sr2lake5Dp sr2lake5lEN + 1) 1 (sr2lakLay L n η N es) := by
  have hA : 1 ≤ sr2lake5lA L n := by unfold sr2lake5lA; omega
  unfold sr2lake5lTime sr2lake4RelT sr2lake5lTT sr2lake5lT sr2lake5lCt
  exact sr2lake5l_time_aux (A := sr2lake5lA L n) (Lt := sr2lake5lLt L n (sr2lakLay L n η N es))
    (Sz := sr2lakqSz (sr2lakLay L n η N es))
    (X := sr2lagNTb (sr2lakLay L n η N es) * (sr2lake4WT (sr2lakLay L n η N es) + 1))
    (n := sr2lake5lN (sr2lakLay L n η N es)) (ndE := sr2lake5Nd e) (ndN := sr2lake5Nd sr2lake5lEN)
    (dE := sr2lake5Dp e) (dN := sr2lake5Dp sr2lake5lEN) hA (sr2lake5l_Lt_le L n _) (sr2lake5_TB_le _ e)
    (sr2lake5_TB_le _ sr2lake5lEN) (sr2lake5l_N_le _)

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
# W16(a) affine kind RAM, REL: the contract (`ModSr2LayAffineKindRamRelLC`)

Prefix `sr2lake5l`.
* `sr2lake5l_core`: the code meets the REL contract on any layout with the size facts at `Y_t`,
  the link, and limits for a size `Y_N ≥ Y_t` (generic in `lay`, so no `set` shadows `φ`).
* `sr2lake5l_goal`: **`Sr2lake5EntJ (sr2lake5lK L n) e → Sr2lake4RelGoal S L n`**.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSectionVars false

theorem sr2lake5l_divmod {c k WT : ℕ} (hk : k < WT) :
    (c * WT + k) / WT = c ∧ (c * WT + k) % WT = k := by
  have hT : 0 < WT := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hT, Nat.div_eq_of_lt hk, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

/-- **The REL table** from the array of entries. -/
theorem sr2lake5l_relAt {lay : Sr2lakLay} {φ : Sr2lakDig lay} {μ : ℕ → ℤ} {O : ℕ}
    (h : ∀ i < sr2lake5lN lay, μ (O + i) = (sr2lake5Ent φ i : ℤ)) : Sr2lake4RelAt μ O φ := by
  refine ⟨fun c hc k hk => ?_, fun k hk => ?_⟩
  · have hlt : c * sr2lake4WT lay + k < sr2lagNTb lay * sr2lake4WT lay := by
      have : (c + 1) * sr2lake4WT lay ≤ sr2lagNTb lay * sr2lake4WT lay :=
        Nat.mul_le_mul_right _ hc
      rw [Nat.add_mul, one_mul] at this; omega
    have := h (c * sr2lake4WT lay + k) (by unfold sr2lake5lN; omega)
    rw [← Nat.add_assoc] at this
    rw [this]
    unfold sr2lake5Ent
    rw [if_pos hlt, (sr2lake5l_divmod hk).1, (sr2lake5l_divmod hk).2]
  · have := h (sr2lagNTb lay * sr2lake4WT lay + k) (by unfold sr2lake5lN; omega)
    rw [← Nat.add_assoc] at this
    rw [this]
    unfold sr2lake5Ent
    rw [if_neg (by omega), Nat.add_sub_cancel_left]

set_option maxHeartbeats 4000000 in
/-- **The core**: the code meets the contract on a layout with the size facts. -/
theorem sr2lake5l_core {lay : Sr2lakLay} {φ : Sr2lakDig lay} {K : Sr2lake5K} {e : Sr2lnkrexE}
    (hJ : Sr2lake5EntJ K e) {Yt YN : ℕ} (sy : Sr2lake5Sy lay K Yt) (lk : Sr2lake5LK lay K)
    (hJT : lay.JT ≤ lay.dX + lay.SP) (hY10 : 10 ≤ Yt) (hYN : Yt ≤ YN)
    {P : Program} {b : ℕ} (hcode : Sr2lakptCode (sr2lake5lCode e) P b) (R : Program)
    {lim : Limits} {dp : ℕ} {μ : ℕ → ℤ} {FR LAY O : ℕ}
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ)) (hfr : FR + sr2lagND lay ≤ O)
    (hlay : Seg μ LAY (sr2lakqLay lay)) (hlayl : LAY + (sr2lakqLay lay).length ≤ O)
    (hw : ((2 ^ (8 * YN + 4) : ℕ) : ℤ) ≤ lim.word)
    (hc : O + (2 ^ (YN + 1) + sr2lake5lD e) ≤ lim.space)
    (hs : (lim.space : ℤ) ≤ lim.word) (hd : dp + 3 ≤ lim.depth) :
    Meets lim (P ++ R) b dp (sr2lake4RelArgs FR LAY O) μ
      (sr2lake5lTT (sr2lake5lN lay) (sr2lake5TB (8 * Yt + 4) sr2lake5lEN)
        (sr2lake5TB (8 * Yt + 4) e))
      (fun res μ' => res = (sr2lake4RelEnd lay O : ℤ) ∧ Sr2lake4RelAt μ' O φ ∧
        ∀ a < O, μ' a = μ a) := by
  have hP : ∀ i (h : i < (sr2lake5lCode e b).length),
      (P ++ R)[b + i]? = some ((sr2lake5lCode e b)[i]) := fun i h =>
    getElem?_append_of_eq_some (hcode i h) R
  have h0 := hP 0 (by simp [sr2lake5lCode])
  have h1 := hP 1 (by simp [sr2lake5lCode])
  have h2 := hP 2 (by simp [sr2lake5lCode])
  have h3 := hP 3 (by simp [sr2lake5lCode])
  have h4 := hP 4 (by simp [sr2lake5lCode])
  have h5 := hP 5 (by simp [sr2lake5lCode])
  have h6 := hP 6 (by simp [sr2lake5lCode])
  simp only [sr2lake5lCode, add_zero, List.getElem_cons_zero, List.getElem_cons_succ]
    at h0 h1 h2 h3 h4 h5 h6
  have hpw : 2 ^ (8 * Yt + 4) ≤ 2 ^ (8 * YN + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have cx : Sr2lake5Cx (8 * Yt + 4) (4 * Yt) lim.word :=
    ⟨le_trans (by exact_mod_cast (by
      rw [show 2 * (4 * Yt) + 4 = 8 * Yt + 4 by ring]; exact hpw)) hw, by omega, by omega⟩
  have hNle := sr2lake5l_N_le lay
  have hNT := sy.NT
  have hY : 2 ^ Yt ≤ 2 ^ YN := Nat.pow_le_pow_right (by norm_num) hYN
  have hn : sr2lake5lN lay ≤ 2 ^ (YN + 1) := by rw [pow_succ]; omega
  have hm := sr2lake5l_top (lim := lim) (P := P ++ R) (p := b) (iN := b + 3) (iF := b + 1)
    (iE := b + 2) (iDiv := b + 4) (iPow := b + 5) (iLog := b + 6) (d := dp)
    (D := sr2lake5lD e) (e := e) (eN := sr2lake5lEN) (μ := μ) (FR := FR) (LAY := LAY) (O := O)
    (n := sr2lake5lN lay) (tN := sr2lake5TB (8 * Yt + 4) sr2lake5lEN)
    (tE := sr2lake5TB (8 * Yt + 4) e) (f := sr2lake5Ent φ) h0 h1 h2 h3 h4 h5 h6
    (by unfold sr2lake5lD; omega) (by unfold sr2lake5lD; omega) (by omega) hs (by omega)
    (fun ν hag => Sr2lake5G.lN cx (sr2lake5l_M hdig hfr hlay hlayl hag le_rfl (by omega) hs) sy
      (by simp [sr2lake5lEnv]) (by simp [sr2lake5lEnv]))
    (fun i hi ν hag => hJ (8 * Yt + 4) Yt lim.word lim.space (O + sr2lake5lN lay)
      (sr2lake5lD e) ν lay φ FR LAY O i cx
      (sr2lake5l_M hdig hfr hlay hlayl hag (by omega) (by omega) hs) sy lk hY10 hJT hi)
  refine hm.mono le_rfl fun res μ' ⟨hr, hv, hk⟩ => ⟨?_, sr2lake5l_relAt hv, hk⟩
  rw [hr]; unfold sr2lake4RelEnd sr2lake5lN; push_cast; ring

set_option maxHeartbeats 2000000 in
/-- **The REL goal** from the entry judgement. -/
theorem sr2lake5l_goal {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) {e : Sr2lnkrexE} (hJ : Sr2lake5EntJ (sr2lake5lK L n) e) :
    Sr2lake4RelGoal S L n := by
  refine ⟨fun _ => sr2lake5lCode e, sr2lake5lNeed L n e, sr2lake5lTime L n e,
    fun η _ => sr2lake5l_need_poly L n e η, fun η hη => ?_,
    fun η _ => ⟨_, _, _, fun N es => sr2lake5l_time_le L n e η N es⟩⟩
  intro P b hcode R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS OUT FR LAY O φ hpre
    hOUT hdig hfr hlay hlayl hok
  have hdom := hpre.dom
  have hnB := sr2lake0m_nB_le hk hL n hη hdom
  have htt : sr2lake5lTt L n (sr2lakLay L n η N es) ≤ sr2lake5lTN L n η N :=
    Nat.mul_le_mul_left _ hnB
  have sy := sr2lake5l_Sy L n η N es (t := sr2lake5lTt L n (sr2lakLay L n η N es))
    (by unfold sr2lake5lTt; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    (by unfold sr2lake5lTt; exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  obtain ⟨hw, hc, hs, hd⟩ := hok
  simp only [sr2lake5lNeed, sr2lake5lNeedF, List.getD_cons_zero] at hw hc hd
  exact sr2lake5l_core hJ sy (sr2lake5l_LK L n η N es) (sr2lakrj_JT_le L n η N es)
    (sr2lake5l_Y10 L n _) (sr2lake5l_Y_mono L n htt) hcode R hdig hfr hlay hlayl hw hc hs hd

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
# W16(a) affine kind RAM, REL: the entry expression (`ModSr2LayAffineKindRamRelVt`)

Prefix `sr2lake5`. **`sr2lake5_ent`**: the entry expression `sr2lake5eEnt K` satisfies the
entry judgement `Sr2lake5EntJ K` (levels `5 … 17`: header fields, `WT`, `17^dX`, `17^dZ`,
`M = NTb·WT`; then the REL row or the block-type row).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

namespace Sr2lake5G

variable {L Y : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {lay : Sr2lakLay} {φ : Sr2lakDig lay} {FR LAY : ℕ} {K : Sr2lake5K}

/-- A header field, read through `LAY` at level 1. -/
theorem hd (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY) {f : ℕ → ℕ}
    {n : ℕ} (a : Sr2lake5At f n env) (hn : 1 < n) (h1 : f 1 = LAY) {e x : ℕ} (he : e < 28)
    (hv : (sr2lakqHdr lay).getD e 0 = x) (hx : x < 2 ^ Y) :
    Sr2lake5G L W S PB D ν (sr2lake5eH e) env x := by
  rw [← hv]
  exact eH cx hm he (by rw [a.len]; exact hn) (by rw [a.get 1 hn, h1])
    (by rw [hv]; exact sr2lake5_pow4 hx)

/-- The level values of the entry expression. -/
def sr2lake5TopF (lay : Sr2lakLay) (FR LAY O I PB : ℕ) (j : ℕ) : ℕ :=
  [FR, LAY, O, I, PB, lay.nB, sr2lagND lay, lay.dX, lay.dZ, lay.FT, lay.OT, lay.FS,
    sr2lake4WT lay, 17 ^ lay.dX, 17 ^ lay.dZ, lay.labS, lay.labT,
    sr2lagNTb lay * sr2lake4WT lay].getD j 0

end Sr2lake5G

open Sr2lake5G in
set_option maxHeartbeats 1000000 in
/-- **The entry expression satisfies the entry judgement.** -/
theorem sr2lake5_ent (K : Sr2lake5K) : Sr2lake5EntJ K (sr2lake5eEnt K) := by
  intro L Y W S PB D ν lay φ FR LAY O I cx hm sy lk hY hJ hI
  have hsz := sy.sz
  unfold sr2lakqSz at hsz
  have hNT := sy.NT
  have hNTb := sy.NTb
  have hFT := sy.FT
  have hOT := sy.OT
  have hFS := sy.FS
  have hND := sy.ND
  have hWT1 : 1 ≤ sr2lake4WT lay := by
    rcases Nat.eq_zero_or_pos (sr2lake4WT lay) with h | h
    · rw [h, Nat.mul_zero] at hI; omega
    · exact h
  have hWTY : sr2lake4WT lay < 2 ^ Y := by
    have := sr2lake5_4Y hY; unfold sr2lake4WT; omega
  have hM : sr2lagNTb lay * sr2lake4WT lay < 2 ^ Y := by
    have : sr2lagNTb lay * (sr2lake4WT lay + 1) = sr2lagNTb lay * sr2lake4WT lay + sr2lagNTb lay :=
      by ring
    omega
  have hNM : sr2lagNTb lay ≤ sr2lagNTb lay * sr2lake4WT lay := Nat.le_mul_of_pos_right _ hWT1
  obtain ⟨hX, hZ⟩ := sr2lake5_17dXZ lay
  obtain ⟨hlS, hlT⟩ := sr2lake5_lab_le lay
  have hS := sr2lalb_labS_pos lay
  have hT := sr2lalb_labT_pos lay
  have hX1 : 1 ≤ 17 ^ lay.dX := Nat.one_le_pow _ _ (by norm_num)
  have hZ1 : 1 ≤ 17 ^ lay.dZ := Nat.one_le_pow _ _ (by norm_num)
  -- the partial products
  have p1 : lay.labS * lay.labT ≤ lay.labS * lay.labT * lay.labS := Nat.le_mul_of_pos_right _ hS
  have p2 : lay.labS * lay.labT * lay.labS ≤ lay.labS * lay.labT * lay.labS * lay.labT :=
    Nat.le_mul_of_pos_right _ hT
  have p3 : lay.labS * lay.labT * lay.labS * lay.labT ≤
      lay.labS * lay.labT * lay.labS * lay.labT * 17 ^ lay.dX := Nat.le_mul_of_pos_right _ hX1
  have p4 : lay.labS * lay.labT * lay.labS * lay.labT * 17 ^ lay.dX ≤ sr2lagNTb lay :=
    Nat.le_mul_of_pos_right _ hZ1
  -- the levels
  obtain ⟨f, ef⟩ : ∃ f, f = sr2lake5TopF lay FR LAY O I PB := ⟨_, rfl⟩
  have a0 : Sr2lake5At f 5 [FR, LAY, O, I, PB] :=
    ⟨rfl, fun j hj => by rw [ef]; interval_cases j <;> try rfl⟩
  have F1 : f 1 = LAY := by rw [ef]; try rfl
  unfold sr2lake5eEnt
  -- 5 … 11: header fields
  refine lett (hd (S := S) (PB := PB) (D := D) (ν := ν) cx hm a0 (by norm_num) F1 (e := 0)
    (x := lay.nB) (by norm_num) rfl (sy.lt (by omega))) ?_
  have a1 := a0.snoc (x := lay.nB) (by rw [ef]; try rfl)
  refine lett (hd (S := S) (PB := PB) (D := D) (ν := ν) cx hm a1 (by norm_num) F1 (e := 16)
    (x := sr2lagND lay) (by norm_num) rfl hND) ?_
  have a2 := a1.snoc (x := sr2lagND lay) (by rw [ef]; try rfl)
  refine lett (hd (S := S) (PB := PB) (D := D) (ν := ν) cx hm a2 (by norm_num) F1 (e := 1)
    (x := lay.dX) (by norm_num) rfl (sy.lt (by omega))) ?_
  have a3 := a2.snoc (x := lay.dX) (by rw [ef]; try rfl)
  refine lett (hd (S := S) (PB := PB) (D := D) (ν := ν) cx hm a3 (by norm_num) F1 (e := 2)
    (x := lay.dZ) (by norm_num) rfl (sy.lt (by omega))) ?_
  have a4 := a3.snoc (x := lay.dZ) (by rw [ef]; try rfl)
  refine lett (hd (S := S) (PB := PB) (D := D) (ν := ν) cx hm a4 (by norm_num) F1 (e := 26)
    (x := lay.FT) (by norm_num) rfl (sy.lt hFT)) ?_
  have a5 := a4.snoc (x := lay.FT) (by rw [ef]; try rfl)
  refine lett (hd (S := S) (PB := PB) (D := D) (ν := ν) cx hm a5 (by norm_num) F1 (e := 25)
    (x := lay.OT) (by norm_num) rfl (sy.lt hOT)) ?_
  have a6 := a5.snoc (x := lay.OT) (by rw [ef]; try rfl)
  refine lett (hd (S := S) (PB := PB) (D := D) (ν := ν) cx hm a6 (by norm_num) F1 (e := 23)
    (x := lay.FS) (by norm_num) rfl (sy.lt hFS)) ?_
  have a7 := a6.snoc (x := lay.FS) (by rw [ef]; try rfl)
  -- 12: WT
  have A12 : Sr2lake5G L W S PB D ν (.add (.v 9) (.v 10)) _ (sr2lake4WT lay) :=
    addY cx (rdY cx a7 (j := 9) (by norm_num) (by rw [ef]; try rfl) (sy.lt hFT))
      (rdY cx a7 (j := 10) (by norm_num) (by rw [ef]; try rfl) (sy.lt hOT)) (sy.lt hFT) (sy.lt hOT)
  refine lett A12 ?_
  have a8 := a7.snoc (x := sr2lake4WT lay) (by rw [ef]; try rfl)
  -- 13, 14: the powers of 17
  refine lett (p17Y cx (rdY cx a8 (j := 7) (y := lay.dX) (by norm_num) (by rw [ef]; try rfl) (sy.lt (by omega)))
    (by omega) (by omega)) ?_
  have a9 := a8.snoc (x := 17 ^ lay.dX) (by rw [ef]; try rfl)
  refine lett (p17Y cx (rdY cx a9 (j := 8) (y := lay.dZ) (by norm_num) (by rw [ef]; try rfl) (sy.lt (by omega)))
    (by omega) (by omega)) ?_
  have a10 := a9.snoc (x := 17 ^ lay.dZ) (by rw [ef]; try rfl)
  -- 15, 16: the label counts
  refine lett (hd (S := S) (PB := PB) (D := D) (ν := ν) cx hm a10 (by norm_num) F1 (e := 18)
    (x := lay.labS) (by norm_num) rfl (by omega)) ?_
  have a11 := a10.snoc (x := lay.labS) (by rw [ef]; try rfl)
  refine lett (hd (S := S) (PB := PB) (D := D) (ν := ν) cx hm a11 (by norm_num) F1 (e := 19)
    (x := lay.labT) (by norm_num) rfl (by omega)) ?_
  have a12 := a11.snoc (x := lay.labT) (by rw [ef]; try rfl)
  -- 17: M = NTb · WT
  have r15 := rdY (S := S) (PB := PB) (D := D) (ν := ν) cx a12 (j := 15) (by norm_num)
    (by rw [ef]; try rfl) (show lay.labS < 2 ^ Y by omega)
  have r16 := rdY (S := S) (PB := PB) (D := D) (ν := ν) cx a12 (j := 16) (by norm_num)
    (by rw [ef]; try rfl) (show lay.labT < 2 ^ Y by omega)
  have A17 : Sr2lake5G L W S PB D ν
      (.mul (.mul (.mul (.mul (.mul (.mul (.v 15) (.v 16)) (.v 15)) (.v 16)) (.v 13)) (.v 14))
        (.v 12)) _ (sr2lagNTb lay * sr2lake4WT lay) :=
    mul (mul (mul (mul (mul (mul r15 r16 (cx.le (sr2lake5_pow4 (by omega)))) r15
      (cx.le (sr2lake5_pow4 (by omega)))) r16 (cx.le (sr2lake5_pow4 (by omega))))
      (rdY cx a12 (j := 13) (by norm_num) (by rw [ef]; try rfl) (show 17 ^ lay.dX < 2 ^ Y by omega))
      (cx.le (sr2lake5_pow4 (by omega))))
      (rdY cx a12 (j := 14) (by norm_num) (by rw [ef]; try rfl) (show 17 ^ lay.dZ < 2 ^ Y by omega))
      (cx.le (sr2lake5_pow4 hNTb)))
      (rdY cx a12 (j := 12) (by norm_num) (by rw [ef]; try rfl) hWTY) (cx.le (sr2lake5_pow4 hM))
  refine lett A17 ?_
  have a13 := a12.snoc (x := sr2lagNTb lay * sr2lake4WT lay) (by rw [ef]; try rfl)
  -- the split
  have fb : Sr2lake5FB lay FR LAY f := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [ef]; try rfl)
  have ft : Sr2lake5FT lay I f := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [ef]; try rfl)
  have hI4 : I < 2 ^ (4 * Y) := lt_of_lt_of_le hI (sr2lake5_add4 hM hWTY).le
  rw [show sr2lake5Ent φ I = if I < sr2lagNTb lay * sr2lake4WT lay then
    sr2lake4Rel φ (I / sr2lake4WT lay) (I % sr2lake4WT lay)
    else sr2lake4GT lay (I - sr2lagNTb lay * sr2lake4WT lay) from rfl]
  refine Sr2lake5G.lt (rdK cx a13 (j := 3) (by norm_num) (by rw [ef]; try rfl) hI4)
    (rdK cx a13 (j := 17) (by norm_num) (by rw [ef]; try rfl) (sr2lake5_pow4 hM)) (fun h => ?_) (fun h => ?_)
  · exact rel cx hm sy lk hY hJ fb ft a13 h
  · exact gt cx hm sy lk hY fb ft a13 (by omega) hI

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
# Hub planner core, stage D1: REL at the root, constants and sizes (`ModSr2Hub2PlanQCoreDEdRa`)

Prefix `sr2h2qdra`. The root REL table constants `sr2h2qdraK M` (one type `sr2hrtTy M`), the link
`Sr2lake5LK`, and the size facts `Sr2lake5Sy` at `Y = B·cY + cY + TL`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {M : ℕ}

/-- The table constants. -/
noncomputable def sr2h2qdraK (M : ℕ) : Sr2lake5K :=
  ⟨1, fun _ => sr2hrtTy M, (sr2hrtTy M).nF + (sr2hrtTy M).nO + (sr2hrtTy M).nIn + 1,
    272 * Nat.factorial (max (sr2hrtTy M).nF (sr2hrtTy M).nO)⟩

theorem sr2h2qdra_LK (hM : 0 < M) (n : ℕ) : Sr2lake5LK (sr2hrdLay M n) (sr2h2qdraK M) where
  bt := fun β _ => by show (sr2hrdLay M n).blkTy β < 1; show 0 < 1; norm_num
  ty := fun β _ => rfl
  nF := fun j _ => by
    show (sr2hrtTy M).nF ≤ (sr2hrtTy M).nF + (sr2hrtTy M).nO + (sr2hrtTy M).nIn + 1; omega
  nO := fun j _ => by
    show (sr2hrtTy M).nO ≤ (sr2hrtTy M).nF + (sr2hrtTy M).nO + (sr2hrtTy M).nIn + 1; omega
  nIn := fun j _ => by
    show (sr2hrtTy M).nIn ≤ (sr2hrtTy M).nF + (sr2hrtTy M).nO + (sr2hrtTy M).nIn + 1; omega
  rad := (sr2h2qcB_rad M n hM).le

/-- The size constant. -/
def sr2h2qdraC (M : ℕ) : ℕ := 20 * M + 20

/-- **The size** `Y = B·cY + cY + TL`. -/
noncomputable def sr2h2qdraY (M n : ℕ) : ℕ :=
  sr2hplNB M n * sr2h2qdraC M + sr2h2qdraC M + sr2lake5TL (sr2h2qdraK M)

section Fields

theorem sr2h2qdra_tot_le (n : ℕ) (f : Sr2lakTy → ℕ) {c : ℕ} (h : f (sr2hrtTy M) ≤ c) :
    (sr2hrdLay M n).tot f ≤ sr2hplNB M n * c := by
  rw [sr2h2qcBf_tot]; exact Nat.mul_le_mul_left _ h

theorem sr2h2qdra_oS_le : (sr2hrtTy M).oS ≤ M := by
  have h := sr2hrnn_oS_le M
  have hb : (sr2hrtBw M : ℚ) ≤ M := by exact_mod_cast sr2hrt_bw_le M
  have h2 : ((sr2hrtTy M).oS : ℚ) ≤ M := by
    refine h.trans ?_
    have : (0 : ℚ) ≤ sr2hrtBw M := Nat.cast_nonneg _
    nlinarith
  exact_mod_cast h2

theorem sr2h2qdra_tp_le : (sr2hrtTy M).tp ≤ M := by
  have := sr2h2qcB_tprt_le M; omega
theorem sr2h2qdra_rt_le : (sr2hrtTy M).rt ≤ M := by
  have := sr2h2qcB_tprt_le M; omega
theorem sr2h2qdra_ap_le : (sr2hrtTy M).ap ≤ M := by
  have := sr2hrt_apt_le M; omega

end Fields

section Sy

theorem sr2h2qdra_NDNT (hM : 0 < M) (n : ℕ) :
    sr2lagND (sr2hrdLay M n) * (sr2lagNTb (sr2hrdLay M n) + 1) ≤
      2 ^ (4 * (sr2hplNB M n * M) + 2 * sr2hplNB M n + M + 5) := by
  have hc := sr2h2qcB_size_core M n
  have hx := sr2h2qcB_exp_le M
  set B := sr2hplNB M n
  set E := 3 * sr2h2qcBe1 M + 2 * sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t +
    sr2lakrW (sr2hrtBw M) srCert2Primary.aff.z with hE
  have hE2 : E ≤ 2 * M := by omega
  have hX : B * (M + 1) ≤ 2 ^ (B * (M + 1)) := Nat.lt_two_pow_self.le
  have h1 : 22 * (B * (M + 1)) ^ 2 * 2 ^ M * 2 ^ (B * E) ≤
      2 ^ 5 * (2 ^ (B * (M + 1)) * 2 ^ (B * (M + 1))) * 2 ^ M * 2 ^ (2 * (B * M)) := by
    refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) ?_) le_rfl)
      (Nat.pow_le_pow_right (by norm_num) ?_)
    · rw [sq]; exact Nat.mul_le_mul hX hX
    · have := Nat.mul_le_mul_left B hE2; nlinarith
  refine hc.trans (h1.trans (le_of_eq ?_))
  rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
  congr 1; ring

theorem sr2h2qdra_Sy (hM : 0 < M) (n : ℕ) :
    Sr2lake5Sy (sr2hrdLay M n) (sr2h2qdraK M) (sr2h2qdraY M n) := by
  have hB1 := sr2hpl_nB_pos hM n
  have hND := sr2h2qdra_NDNT hM n
  have hndp := sr2h2qdnd_pos (sr2hrdLay M n) hB1
  have hWT := sr2h2qdz_WT (M := M) n
  have hBM : (sr2hplNB M n) ≤ (sr2hplNB M n) * M := Nat.le_mul_of_pos_right _ hM
  have e1 : (sr2hplNB M n) * sr2h2qdraC M = 20 * ((sr2hplNB M n) * M) + 20 * (sr2hplNB M n) := by unfold sr2h2qdraC; ring
  have fT : ∀ f : Sr2lakTy → ℕ, f (sr2hrtTy M) ≤ M → (sr2hrdLay M n).tot f ≤ (sr2hplNB M n) * M :=
    fun f h => sr2h2qdra_tot_le n f h
  have hmF : (sr2hrdLay M n).mF ≤ (sr2hplNB M n) * M := fT (·.nF) (sr2h2qcB_nF_le M)
  have hmO : (sr2hrdLay M n).mO ≤ (sr2hplNB M n) * M := fT (·.nO) (sr2hrt_nO_le M)
  have hRHO : (sr2hrdLay M n).RHO ≤ (sr2hplNB M n) * M := fT (·.rho) (sr2h2qcB_rho_le M)
  have hAP : (sr2hrdLay M n).AP ≤ (sr2hplNB M n) * M := fT (·.ap) sr2h2qdra_ap_le
  have hSP : (sr2hrdLay M n).SP ≤ (sr2hplNB M n) * M := fT (·.sp) (sr2h2qcB_sp_le M)
  have hRL : (sr2hrdLay M n).RL ≤ (sr2hplNB M n) * M := fT (·.rl) (sr2h2qcB_rl_le M)
  have hTP : (sr2hrdLay M n).TP ≤ (sr2hplNB M n) * M := fT (·.tp) sr2h2qdra_tp_le
  have hRT : (sr2hrdLay M n).RT ≤ (sr2hplNB M n) * M := fT (·.rt) sr2h2qdra_rt_le
  have hOS : (sr2hrdLay M n).OS ≤ (sr2hplNB M n) * M := fT (·.oS) sr2h2qdra_oS_le
  have hFS : (sr2hrdLay M n).FS ≤ 17 * ((sr2hplNB M n) * M) := by
    have h0 : (sr2hrdLay M n).FS ≤ (sr2hplNB M n) * (17 * M) := sr2h2qdra_tot_le n (·.fS) (c := 17 * M)
      ((sr2hrnq_fS_le (M := M)).trans (Nat.mul_le_mul_left _ (sr2h2qcB_nF_le M)))
    calc _ ≤ (sr2hplNB M n) * (17 * M) := h0
      _ = 17 * ((sr2hplNB M n) * M) := by ring
  have hdX : (sr2hrdLay M n).dX ≤ (sr2hplNB M n) * M := by
    rw [sr2h2qdz_dX]; exact Nat.mul_le_mul_left _ (sr2h2qcB_dXb_le M)
  have hdZ : (sr2hrdLay M n).dZ ≤ (sr2hplNB M n) * M := by
    rw [sr2h2qdz_dZ]; exact Nat.mul_le_mul_left _ (sr2h2qcB_dZb_le M)
  have hY : sr2h2qdraY M n = 20 * ((sr2hplNB M n) * M) + 20 * (sr2hplNB M n) + sr2h2qdraC M + sr2lake5TL (sr2h2qdraK M) := by
    unfold sr2h2qdraY; rw [e1]
  have hC : sr2h2qdraC M = 20 * M + 20 := rfl
  have hY1 : 20 * ((sr2hplNB M n) * M) + 20 * (sr2hplNB M n) ≤ sr2h2qdraY M n := by omega
  have hnB : (sr2hrdLay M n).nB = (sr2hplNB M n) := rfl
  have hFT : (sr2hrdLay M n).FT ≤ (sr2hplNB M n) * M := by
    have : (sr2hrdLay M n).FT ≤ sr2lake4WT (sr2hrdLay M n) := Nat.le_add_right _ _
    omega
  have hOT : (sr2hrdLay M n).OT ≤ (sr2hplNB M n) * M := by
    have : (sr2hrdLay M n).OT ≤ sr2lake4WT (sr2hrdLay M n) := Nat.le_add_left _ _
    omega
  have hex : 2 ^ (4 * ((sr2hplNB M n) * M) + 2 * (sr2hplNB M n) + M + 5) < 2 ^ (sr2h2qdraY M n) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  refine ⟨by omega, by omega, (by show 1 ≤ _ + _ + _ + 1; omega), ?_, by omega, by omega, by omega,
    by omega, ?_, ?_⟩
  · unfold sr2lakqSz; omega
  · exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (lt_of_le_of_lt hND hex)
  · have h2 : sr2lake4WT (sr2hrdLay M n) + 1 ≤ 2 ^ ((sr2hplNB M n) * M) :=
      (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by norm_num) hWT)
    have h3 : sr2lagNTb (sr2hrdLay M n) + 1 ≤
        sr2lagND (sr2hrdLay M n) * (sr2lagNTb (sr2hrdLay M n) + 1) :=
      Nat.le_mul_of_pos_left _ hndp
    calc sr2lagNTb (sr2hrdLay M n) * (sr2lake4WT (sr2hrdLay M n) + 1)
        ≤ (sr2lagNTb (sr2hrdLay M n) + 1) * 2 ^ ((sr2hplNB M n) * M) :=
          Nat.mul_le_mul (Nat.le_succ _) h2
      _ ≤ 2 ^ (4 * ((sr2hplNB M n) * M) + 2 * (sr2hplNB M n) + M + 5) * 2 ^ ((sr2hplNB M n) * M) := Nat.mul_le_mul_right _ (h3.trans hND)
      _ = 2 ^ (4 * ((sr2hplNB M n) * M) + 2 * (sr2hplNB M n) + M + 5 + (sr2hplNB M n) * M) := (pow_add _ _ _).symm
      _ < 2 ^ (sr2h2qdraY M n) := Nat.pow_lt_pow_right (by norm_num) (by omega)

end Sy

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
# Hub planner core, stage D1: REL at the root, time and library (`ModSr2Hub2PlanQCoreDEdRb`)

Prefix `sr2h2qdrb`. The syntactic time `sr2lake5TB L e` is polynomial in `L`; the REL time at
the root size `Y` has rate `145`; `sr2h2qdrb_rel`: the REL library at the root (the `hRelL`
hypothesis of `sr2h2qcd_ed_done_of`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qdrb_TB (e : Sr2lnkrexE) : Sr2lakrvPB fun L => sr2lake5TB L e := by
  induction e with
  | c n => exact sr2lakrv_pb_const 10
  | v k => exact sr2lakrv_pb_const 15
  | add a b iha ihb =>
    simpa [sr2lake5TB] using sr2lakrv_pb_add (sr2lakrv_pb_add iha ihb) (sr2lakrv_pb_const 20)
  | mul a b iha ihb =>
    simpa [sr2lake5TB] using sr2lakrv_pb_add (sr2lakrv_pb_add iha ihb) (sr2lakrv_pb_const 20)
  | sub a b iha ihb =>
    simpa [sr2lake5TB] using sr2lakrv_pb_add (sr2lakrv_pb_add iha ihb) (sr2lakrv_pb_const 27)
  | div a b iha ihb =>
    have hl : Sr2lakrvPB fun L : ℕ => 30 * L + 35 :=
      sr2lakrv_pb_mono (sr2lakrv_pb_mul (sr2lakrv_pb_const 35) sr2lakrv_pb_id) fun L => by omega
    simpa [sr2lake5TB] using sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add iha ihb)
      (sr2lakrv_pb_const 25)) hl
  | pow2 a iha =>
    have hl : Sr2lakrvPB fun L : ℕ => 50 + 30 * L :=
      sr2lakrv_pb_mono (sr2lakrv_pb_mul (sr2lakrv_pb_const 50) sr2lakrv_pb_id) fun L => by omega
    exact sr2lakrv_pb_mono (sr2lakrv_pb_add iha hl) fun L => by simp [sr2lake5TB]; omega
  | log2 a iha =>
    have hl : Sr2lakrvPB fun L : ℕ => 65 + 30 * L :=
      sr2lakrv_pb_mono (sr2lakrv_pb_mul (sr2lakrv_pb_const 65) sr2lakrv_pb_id) fun L => by omega
    exact sr2lakrv_pb_mono (sr2lakrv_pb_add iha hl) fun L => by simp [sr2lake5TB]; omega
  | tab l a iha =>
    exact sr2lakrv_pb_mono (sr2lakrv_pb_add iha (sr2lakrv_pb_const (15 * (l.length + 1))))
      fun L => by simp [sr2lake5TB]
  | ld a iha =>
    exact sr2lakrv_pb_mono (sr2lakrv_pb_add iha (sr2lakrv_pb_const 15)) fun L => by simp [sr2lake5TB]
  | lt a b x y iha ihb ihx ihy =>
    refine sr2lakrv_pb_mono (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add
      iha ihb) (sr2lakrv_pb_const 12)) ihx) ihy) fun L => ?_
    simp only [sr2lake5TB]; have := max_le_add_of_nonneg (Nat.zero_le (sr2lake5TB L x))
      (Nat.zero_le (sr2lake5TB L y)); omega
  | eq a b x y iha ihb ihx ihy =>
    refine sr2lakrv_pb_mono (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add
      iha ihb) (sr2lakrv_pb_const 12)) ihx) ihy) fun L => ?_
    simp only [sr2lake5TB]; have := max_le_add_of_nonneg (Nat.zero_le (sr2lake5TB L x))
      (Nat.zero_le (sr2lake5TB L y)); omega
  | red k n z b ihn ihz ihb =>
    have hb : Sr2lakrvPB fun L : ℕ => (L + 1) * (sr2lake5TB L b + 50) :=
      sr2lakrv_pb_mul sr2lakrv_pb_id (sr2lakrv_pb_add ihb (sr2lakrv_pb_const 50))
    refine sr2lakrv_pb_mono (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add ihz ihn)
      (sr2lakrv_pb_const 30)) hb) fun L => ?_
    simp only [sr2lake5TB]
    have : L * (sr2lake5TB L b + 50) ≤ (L + 1) * (sr2lake5TB L b + 50) :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    omega
  | lett a b iha ihb =>
    simpa [sr2lake5TB] using sr2lakrv_pb_add (sr2lakrv_pb_add iha ihb) (sr2lakrv_pb_const 15)

section Time

variable {M : ℕ}

theorem sr2h2qdrb_Y_le (hM : 0 < M) (n : ℕ) :
    sr2h2qdraY M n + 1 ≤ (2 * sr2h2qdraC M + sr2lake5TL (sr2h2qdraK M) + 1) * (Nat.log2 n + 1) := by
  have hB := sr2hpl_nB_le_log hM n
  have := Nat.mul_le_mul_right (sr2h2qdraC M) hB
  unfold sr2h2qdraY
  nlinarith

theorem sr2h2qdrb_TBY (hM : 0 < M) (e : Sr2lnkrexE) :
    Sr2h2qdxB 0 fun n => sr2lake5TB (8 * sr2h2qdraY M n + 4) e := by
  obtain ⟨A, k, h⟩ := sr2h2qdrb_TB e
  rw [sr2h2qdx_zero_iff]
  set c := 2 * sr2h2qdraC M + sr2lake5TL (sr2h2qdraK M) + 1
  refine ⟨A * (8 * c + 5) ^ k, k, fun n hn => ?_⟩
  have hY : sr2h2qdraY M n + 1 ≤ c * (Nat.log2 n + 1) := sr2h2qdrb_Y_le hM n
  have h1 : 8 * sr2h2qdraY M n + 4 + 1 ≤ (8 * c + 5) * (Nat.log2 n + 1) := by nlinarith
  calc sr2lake5TB (8 * sr2h2qdraY M n + 4) e ≤ A * (8 * sr2h2qdraY M n + 4 + 1) ^ k := h _
    _ ≤ A * ((8 * c + 5) * (Nat.log2 n + 1)) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 k)
    _ = A * (8 * c + 5) ^ k * (Nat.log2 n + 1) ^ k := by rw [mul_pow]; ring

theorem sr2h2qdrb_N (hM : 0 < M) :
    Sr2h2qdxB 145 fun n => sr2lake5lN (sr2hrdLay M n) := by
  have := sr2h2qdx_add (sr2h2qdx_mono (sr2h2qdx_mul (sr2h2qdc_NTb145 hM) (sr2h2qdc_WT hM))
    (by norm_num : 145 + 0 ≤ 145)) (sr2h2qdx_mono (sr2h2qdc_WT hM) (by norm_num))
  exact sr2h2qdx_le this fun n _ => by unfold sr2lake5lN; exact le_rfl

theorem sr2h2qdrb_time (hM : 0 < M) (e : Sr2lnkrexE) :
    Sr2h2qdxB 145 fun n => sr2lake5lTT (sr2lake5lN (sr2hrdLay M n))
      (sr2lake5TB (8 * sr2h2qdraY M n + 4) sr2lake5lEN) (sr2lake5TB (8 * sr2h2qdraY M n + 4) e) := by
  have hN := sr2h2qdrb_N hM
  have h1 : Sr2h2qdxB 145 fun n => sr2lake5lN (sr2hrdLay M n) *
      (sr2lake5TB (8 * sr2h2qdraY M n + 4) e + 120) + 10 :=
    sr2h2qdx_add (sr2h2qdx_mul0 hN (sr2h2qdx_add (sr2h2qdrb_TBY hM e) (sr2h2qdx_const 0 120)))
      (sr2h2qdx_const 145 10)
  have := sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_mono (sr2h2qdrb_TBY hM sr2lake5lEN) (by norm_num)) h1)
    (sr2h2qdx_const 145 200)
  exact sr2h2qdx_le this fun n _ => by unfold sr2lake5lTT sr2lake5lT; omega

end Time

section Lib

variable {M : ℕ}

/-- The REL expression at the root. -/
noncomputable abbrev sr2h2qdrbE (M : ℕ) : Sr2lnkrexE := sr2lake5eEnt (sr2h2qdraK M)

/-- The REL need (a function of `[n]`). -/
noncomputable def sr2h2qdrbNeed (M : ℕ) (ps : List ℕ) : Need :=
  ⟨2 ^ (8 * sr2h2qdraY M (ps.getD 0 0) + 4),
    2 ^ (sr2h2qdraY M (ps.getD 0 0) + 1) + sr2lake5lD (sr2h2qdrbE M), 3⟩

theorem sr2h2qdrb_need_poly (hM : 0 < M) : PolyNeedN (sr2h2qdrbNeed M) := by
  obtain ⟨hw, hc⟩ := sr2lake5l_pb_aux (sr2h2qdraC M) (sr2h2qdraC M + sr2lake5TL (sr2h2qdraK M))
    (sr2lake5lD (sr2h2qdrbE M))
  have hY : ∀ N, sr2h2qdraY M N ≤ (40 * sr2h2qdraC M) * (Nat.log2 N + 1) +
      (sr2h2qdraC M + sr2lake5TL (sr2h2qdraK M)) := fun N => by
    have hB := sr2hpl_nB_le_log hM N
    have := Nat.mul_le_mul_right (sr2h2qdraC M) hB
    unfold sr2h2qdraY
    nlinarith
  refine sr2lakrv_polyNeedN (f := fun N => ⟨2 ^ (8 * sr2h2qdraY M N + 4),
    2 ^ (sr2h2qdraY M N + 1) + sr2lake5lD (sr2h2qdrbE M), 3⟩) (fun ps => rfl) ?_ ?_
    (sr2lakrv_pb_const 3)
  · exact sr2lakrv_pb_mono hw fun N => Nat.pow_le_pow_right (by norm_num) (by have := hY N; omega)
  · exact sr2lakrv_pb_mono hc fun N =>
      Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num) (by have := hY N; omega)) _

/-- **REL at the root** (`hRelL`). -/
theorem sr2h2qdrb_rel (hM : 0 < M) : Sr2h2qcBLib (Sr2h2qdrRel M) := by
  obtain ⟨C, k, hbud⟩ := sr2h2qdx_budget (sr2h2qdrb_time hM (sr2h2qdrbE M)) (by norm_num)
  refine ⟨sr2lake5lCode (sr2h2qdrbE M), 0, C, k, sr2h2qdrbNeed M, sr2h2qdrb_need_poly hM,
    fun Prog o hat => ?_⟩
  intro lim d n φ μ FR LAY O hn hdig hfr hlay hlayl hok
  obtain ⟨hw, hc, hs, hd⟩ := hok
  simp only [sr2h2qdrbNeed, List.getD_cons_zero] at hw hc hd
  have hJT : (sr2hrdLay M n).JT ≤ (sr2hrdLay M n).dX + (sr2hrdLay M n).SP :=
    sr2hpl_JT_le (sr2hrt_nJ_le M)
  have hY10 : 10 ≤ sr2h2qdraY M n := by unfold sr2h2qdraY sr2h2qdraC; omega
  have hm := sr2lake5l_core (lay := sr2hrdLay M n) (φ := φ) (sr2lake5_ent (sr2h2qdraK M))
    (sr2h2qdra_Sy hM n) (sr2h2qdra_LK hM n) hJT hY10 le_rfl (P := Prog) (b := o + 0)
    (fun i h => by simpa using hat i h) [] hdig hfr hlay hlayl (by exact_mod_cast hw) (by omega) hs
    (by omega)
  rw [List.append_nil] at hm
  exact hm.mono (hbud n hn) fun _ _ h => h

end Lib

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage G RAM: the passes and their contracts (`ModSr2Hub2PlanQCoreGRS`)

Prefix `sr2h2qcgr`. `sr2h2qcg_ram` (ModSr2Hub2PlanQCoreGStubs) is the composition
(ModSr2Hub2PlanQCoreGR, `sr2h2qcg_ram_done`) of four RAM passes and one pure post lemma. The body
(args `[TC, nPools, POOL_IN, BASE, RA, RB, RC, RD, RE, RF]`) is

```
x10 := P(x0..x9)     -- point tables at RF:  OUTER, inner bin, phase (3·n·nSub words)
x11 := L(x0..x10)    -- per-bin compacted L CSR and donors at R1, header 4 words per bin
x12 := Q(x0..x11)    -- one global stable counting sort of the queries at R2
x13 := W(x0..x12)    -- AUX cells [R3, R3+3), bin descriptors, result block; returns ipFr
x0 := x13
```

`AUX_END = R3 + 3` is every bin's `ROW_QUOT`, and the common scratch chain above it ends at
`ipFr = RAW_OUT` (`sr2h2qcgrIp`). The pass outputs are stated in RAM terms: root `L` values of
`E.μ2`, filtered to the range `[0, 2^w)` (the root CSR may hold junk outside it, see
`sr2h2q_donOK`), and the bin donors as the kept cells with a nonempty filtered slice.
`sr2h2qcgr_post` turns them into `Sr2h2qcgRaw`.

Time (agreed with main): P `n·nSub·nOut ≲ n^2.03`, L `nOut·(n²+1) + n²q ≲ n^2.35`, Q
`3·R·nSub + nOut ≲ n^2.681`, W `nOut·(56 + O(t))`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Pass data -/

section Data

variable (E : Sr2PlanEnv) {nSub : ℕ}

theorem sr2h2qcgr_npos {c : ℕ} (h : c < E.x.n * E.x.n) : 0 < E.x.n := by
  rcases Nat.eq_zero_or_pos E.x.n with h0 | h0
  · rw [h0] at h; simp at h
  · exact h0

/-- Row of cell `c = v·n + j`. -/
def sr2h2qcgrV {c : ℕ} (h : c < E.x.n * E.x.n) : Fin E.x.n :=
  ⟨c / E.x.n, Nat.div_lt_of_lt_mul h⟩

/-- Name of cell `c = v·n + j`. -/
def sr2h2qcgrJ {c : ℕ} (h : c < E.x.n * E.x.n) : Fin E.x.n :=
  ⟨c % E.x.n, Nat.mod_lt _ (sr2h2qcgr_npos E h)⟩

/-- An `L` word in range `[0, 2^w)`. -/
def sr2h2qcgrInR (x : ℤ) : Bool := decide (0 ≤ x ∧ x < ((2 ^ E.w : ℕ) : ℤ))

/-- The in-range root `L` words of cell `c`, in CSR order. -/
def sr2h2qcgrSl (c : ℕ) : List ℤ :=
  ((List.range (E.csr.lOff (c + 1) - E.csr.lOff c)).map fun k =>
    E.μ2 (E.csr.L_VAL + E.csr.lOff c + k)).filter (sr2h2qcgrInR E)

variable {E}

/-- Cell `c` belongs to outer bin `b`. -/
def sr2h2qcgrKeep (Fr : Sr2hpxFr E nSub) (sub : Fin E.x.n → Fin nSub) (b c : ℕ) : Bool :=
  if h : c < E.x.n * E.x.n then
    decide ((Fr.outer (sr2h2qcgrV E h, sub (sr2h2qcgrJ E h))).val = b)
  else false

/-- Length of cell `c` in the CSR of bin `b`. -/
def sr2h2qcgrLen (Fr : Sr2hpxFr E nSub) (sub : Fin E.x.n → Fin nSub) (b c : ℕ) : ℕ :=
  if sr2h2qcgrKeep Fr sub b c then (sr2h2qcgrSl E c).length else 0

/-- The `L` offsets of bin `b`. -/
def sr2h2qcgrLOff (Fr : Sr2hpxFr E nSub) (sub : Fin E.x.n → Fin nSub) (b idx : ℕ) : ℕ :=
  ∑ c ∈ Finset.range idx, sr2h2qcgrLen Fr sub b c

/-- The donor cells of bin `b` (kept, nonempty), row major. -/
def sr2h2qcgrDon (Fr : Sr2hpxFr E nSub) (sub : Fin E.x.n → Fin nSub) (b : ℕ) : List ℕ :=
  (List.range E.x.n).flatMap fun v =>
    ((List.range E.x.n).filter fun j =>
      sr2h2qcgrKeep Fr sub b (v * E.x.n + j) && !(sr2h2qcgrSl E (v * E.x.n + j)).isEmpty).map
      fun j => v * E.x.n + j

/-- Query offsets: `qs b = Σ_{c < b} |qList c|`. -/
def sr2h2qcgrQs {nPools : ℕ} (G : Sr2hpGeo E nPools) (b : ℕ) : ℕ :=
  ∑ c ∈ Finset.range b, if h : c < G.nOuter then (G.qList ⟨c, h⟩).length else 0

end Data

/-! ## 2. Pass tables -/

section Tabs

variable {E : Sr2PlanEnv} {nSub : ℕ}

/-- **Pass P** at `S`: `OUTER[P]`, inner bin, phase of every point `P = v·nSub + a`. -/
def Sr2h2qcgrPtsAt (Fr : Sr2hpxFr E nSub) (S : ℕ) (μ : ℕ → ℤ) : Prop :=
  ∀ (v : Fin E.x.n) (a : Fin nSub),
    μ (S + v.val * nSub + a.val) = ((Fr.outer (v, a)).val : ℤ) ∧
    μ (S + E.x.n * nSub + v.val * nSub + a.val) = ((Fr.inner (v, a)).val : ℤ) ∧
    μ (S + 2 * (E.x.n * nSub) + v.val * nSub + a.val) = ((Fr.ξ (Fr.F.cls (v, a)).val).val : ℤ)

/-- **Pass L** at `[S, R)`: per bin `b < nOut` the header `[LO b, LV b, DN b, |Don b|]` at `S + 4b`,
the offsets at `LO b`, the compacted values at `LV b`, the donors at `DN b`. -/
def Sr2h2qcgrLAt (Fr : Sr2hpxFr E nSub) (sub : Fin E.x.n → Fin nSub) (S R : ℕ)
    (LO LV DN : ℕ → ℕ) (μ : ℕ → ℤ) : Prop :=
  ∀ b < Fr.F.nOut,
    μ (S + 4 * b) = (LO b : ℤ) ∧ μ (S + 4 * b + 1) = (LV b : ℤ) ∧
    μ (S + 4 * b + 2) = (DN b : ℤ) ∧ μ (S + 4 * b + 3) = ((sr2h2qcgrDon Fr sub b).length : ℤ) ∧
    S + 4 * Fr.F.nOut ≤ LO b ∧ LO b + E.x.n * E.x.n + 1 ≤ LV b ∧
    LV b + sr2h2qcgrLOff Fr sub b (E.x.n * E.x.n) ≤ DN b ∧
    DN b + 2 * (sr2h2qcgrDon Fr sub b).length ≤ R ∧
    (∀ idx ≤ E.x.n * E.x.n, μ (LO b + idx) = (sr2h2qcgrLOff Fr sub b idx : ℤ)) ∧
    (∀ c < E.x.n * E.x.n, sr2h2qcgrKeep Fr sub b c = true →
      ∀ k (hk : k < (sr2h2qcgrSl E c).length),
        μ (LV b + sr2h2qcgrLOff Fr sub b c + k) = (sr2h2qcgrSl E c)[k]) ∧
    (∀ k (hk : k < (sr2h2qcgrDon Fr sub b).length),
      μ (DN b + 2 * k) = (((sr2h2qcgrDon Fr sub b)[k] / E.x.n : ℕ) : ℤ) ∧
      μ (DN b + 2 * k + 1) = (((sr2h2qcgrDon Fr sub b)[k] % E.x.n : ℕ) : ℤ))

/-- **Pass Q** at `S`: the query offsets `qs b` (`b ≤ nOuter`) at `S + b`, then the global
arrays `QR`, `QP` (each `R·nSub` long) with bin `b`'s queries at `qs b`. -/
def Sr2h2qcgrQAt {nPools : ℕ} (G : Sr2hpGeo E nPools) (S : ℕ) (μ : ℕ → ℤ) : Prop :=
  (∀ b ≤ G.nOuter, μ (S + b) = (sr2h2qcgrQs G b : ℤ)) ∧
  ∀ (b : Fin G.nOuter) (q : Fin (G.qList b).length),
    μ (S + G.nOuter + 1 + sr2h2qcgrQs G b.val + q.val) = (((G.qList b).get q).1.val : ℤ) ∧
    μ (S + G.nOuter + 1 + E.R * G.nSub + sr2h2qcgrQs G b.val + q.val) =
      (((G.qList b).get q).2.val : ℤ)

end Tabs

/-! ## 3. The scratch chain and the descriptor words -/

section Words

variable {E : Sr2PlanEnv} {nSub : ℕ} (Fr : Sr2hpxFr E nSub)

/-- `PHI_OUT` above `ROW_QUOT = AX`. -/
def sr2h2qcgrPO (AX : ℕ) : ℕ := AX + 2 * Fr.F.nRow + 2 * Fr.F.nMid

/-- `X_OUT`. -/
def sr2h2qcgrXO (AX : ℕ) : ℕ :=
  sr2h2qcgrPO Fr AX + Fr.F.dims.ACU * Fr.F.dims.ABU * Fr.F.dims.CU

/-- `Y_OUT`. -/
def sr2h2qcgrYO (AX : ℕ) : ℕ :=
  sr2h2qcgrXO Fr AX + Fr.F.dims.AB ^ Fr.F.t * Fr.F.dims.AC ^ Fr.F.t * Fr.F.dims.ACU ^ Fr.F.t *
    Fr.F.dims.ABU ^ Fr.F.t * (2 * 2 ^ E.w)

/-- `Z_OUT`. -/
def sr2h2qcgrZO (AX : ℕ) : ℕ :=
  sr2h2qcgrYO Fr AX + Fr.F.dims.BC ^ Fr.F.t * Fr.F.dims.AB ^ Fr.F.t * Fr.F.dims.ABU ^ Fr.F.t *
    (2 * 2 ^ E.w)

/-- `ipFr = RAW_OUT`: the end of the common scratch. -/
def sr2h2qcgrIp (AX : ℕ) : ℕ :=
  sr2h2qcgrZO Fr AX + Fr.F.dims.BC ^ Fr.F.t * Fr.F.dims.AC ^ Fr.F.t * Fr.F.dims.ACU ^ Fr.F.t *
    Fr.F.dims.CU ^ Fr.F.t * (4 * 2 ^ E.w - 1)

/-- The 49 frame words of bin `b` (the order of `Sr2HubBin.frameWords`). Inputs: the sub-pool
table `SUB`, the frame tables `ROW, MID, PHI`, the decoder `DEC`, the point tables at `P1`, the
bin's `L` CSR `LO, LV`, donors `DN` (`nD` of them), the query arrays at `Q` (offset `qs`, `nQ`
queries), and `AX = AUX_END`. -/
def sr2h2qcgrWords (SUB ROW MID PHI DEC P1 LO LV DN nD Q qs nQ AX b : ℕ) : List ℤ :=
  let d := Fr.F.dims
  let t := Fr.F.t
  [(Fr.F.nRow : ℤ), Fr.F.nMid, E.x.n, nSub, E.x.n, 2 ^ E.w, nD,
    d.BC ^ t, d.AB ^ t, d.AC ^ t, d.ACU ^ t, d.ABU ^ t, d.CU ^ t, d.ACU * d.ABU * d.CU,
    SUB, P1 + E.x.n * nSub, ROW, P1 + 2 * (E.x.n * nSub),
    LV, LO, MID, DN, DEC + b * Fr.F.nMid, E.T_MASKED, PHI,
    AX, AX + Fr.F.nRow, AX + 2 * Fr.F.nRow, AX + 2 * Fr.F.nRow + Fr.F.nMid, sr2h2qcgrPO Fr AX,
    sr2h2qcgrXO Fr AX, sr2h2qcgrYO Fr AX,
    d.BC, d.AB, d.AC, d.ACU, d.ABU, d.CU, t, Fr.Bd, sr2h2qcgrZO Fr AX, sr2h2qcgrIp Fr AX,
    sr2h2qcgrIp Fr AX, nQ, Q + Fr.F.nOut + 1 + qs, Q + Fr.F.nOut + 1 + E.R * nSub + qs,
    E.READ_BLK, E.READ_I, E.READ_D]

end Words

/-! ## 4. The pass contracts -/

section Specs

/-- The selection's geometry (bins of the frame `{Fr with ξ}`). -/
noncomputable abbrev sr2h2qcgrG (M : ℕ) {E : Sr2PlanEnv} {nPools : ℕ} (A : Sr2h2qcSub E nPools)
    (φ : Sr2h2qcDig M A) (Fr : Sr2hpxFr E A.nSub) (ξ : ℕ → ZMod (2 ^ E.w)) :
    Sr2hpGeo E nPools :=
  ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ).base

/-- **Pass P, the points**: args `[…, RF]`; writes `[RF, R1)`, keeps memory below `RF`. -/
def Sr2h2qcgrSpecP (M : ℕ) : Sr2h2qcSpec := fun Prog i E d nPools POOL_IN BASE p μ0 T ext nd =>
  ∀ (μ : ℕ → ℤ) (TF RA RB RC RD RE RF : ℕ) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A)
    (Fr : Sr2hpxFr E A.nSub) (ξ : ℕ → ZMod (2 ^ E.w))
    (Tb : Sr2h2qcTabD ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ)),
    Sr2h2qcCtxF M E p BASE μ0 μ TF RA RB RC RD RE RF A φ Fr ξ Tb → nd.Ok E.lim RF (d + 3) →
    Meets E.lim Prog i (d + 3) (sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC, RD, RE, RF]) μ T
      fun r μ' =>
      ∃ R1 : ℕ, Sr2h2qcRet RF ext μ r μ' R1 ∧ RF + 3 * (E.x.n * A.nSub) ≤ R1 ∧
        Sr2h2qcLoc (Sr2h2qcgrPtsAt { Fr with ξ := ξ } RF) μ' RF R1

/-- **Pass L, the bin CSRs and donors**: args `[…, RF, R1]`; writes `[R1, R2)`. -/
def Sr2h2qcgrSpecL (M : ℕ) : Sr2h2qcSpec := fun Prog i E d nPools POOL_IN BASE p μ0 T ext nd =>
  ∀ (μ : ℕ → ℤ) (TF RA RB RC RD RE RF R1 : ℕ) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A)
    (Fr : Sr2hpxFr E A.nSub) (ξ : ℕ → ZMod (2 ^ E.w))
    (Tb : Sr2h2qcTabD ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ)),
    Sr2h2qcCtxF M E p BASE μ0 μ TF RA RB RC RD RE RF A φ Fr ξ Tb →
    RF + 3 * (E.x.n * A.nSub) ≤ R1 →
    Sr2h2qcLoc (Sr2h2qcgrPtsAt { Fr with ξ := ξ } RF) μ RF R1 → nd.Ok E.lim R1 (d + 3) →
    Meets E.lim Prog i (d + 3) (sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC, RD, RE, RF, R1]) μ
      T fun r μ' =>
      ∃ (R2 : ℕ) (LO LV DN : ℕ → ℕ), Sr2h2qcRet R1 ext μ r μ' R2 ∧
        Sr2h2qcLoc (Sr2h2qcgrLAt { Fr with ξ := ξ } A.sub R1 R2 LO LV DN) μ' R1 R2

/-- **Pass Q, the query sort**: args `[…, RF, R1, R2]`; writes `[R2, R3)`. -/
def Sr2h2qcgrSpecQ (M : ℕ) : Sr2h2qcSpec := fun Prog i E d nPools POOL_IN BASE p μ0 T ext nd =>
  ∀ (μ : ℕ → ℤ) (TF RA RB RC RD RE RF R1 R2 : ℕ) (A : Sr2h2qcSub E nPools)
    (φ : Sr2h2qcDig M A) (Fr : Sr2hpxFr E A.nSub) (ξ : ℕ → ZMod (2 ^ E.w))
    (Tb : Sr2h2qcTabD ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ)),
    Sr2h2qcCtxF M E p BASE μ0 μ TF RA RB RC RD RE RF A φ Fr ξ Tb →
    RF + 3 * (E.x.n * A.nSub) ≤ R1 → R1 ≤ R2 →
    Sr2h2qcLoc (Sr2h2qcgrPtsAt { Fr with ξ := ξ } RF) μ RF R1 → nd.Ok E.lim R2 (d + 3) →
    Meets E.lim Prog i (d + 3)
      (sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC, RD, RE, RF, R1, R2]) μ T fun r μ' =>
      ∃ R3 : ℕ, Sr2h2qcRet R2 ext μ r μ' R3 ∧
        R2 + Fr.F.nOut + 1 + 2 * (E.R * A.nSub) ≤ R3 ∧
        Sr2h2qcLoc (Sr2h2qcgrQAt (sr2h2qcgrG M A φ Fr ξ) R2) μ' R2 R3

/-- **Pass W, the words**: args `[…, RF, R1, R2, R3]`. With the header values `SUB, ORIG` (region
A), `FRM, DEC` (region C) and the frame tables `ROW, MID, PHI`, it writes `[R3, R3 + 3) =
[ORIG, nPools, RAW_OUT]`, the descriptors of all bins (`AX = R3 + 3`) and the result block, and
returns `ipFr`. -/
def Sr2h2qcgrSpecW (M : ℕ) : Sr2h2qcSpec := fun Prog i E d nPools POOL_IN BASE p μ0 T ext nd =>
  ∀ (μ : ℕ → ℤ) (TF RA RB RC RD RE RF R1 R2 R3 : ℕ) (LO LV DN : ℕ → ℕ)
    (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A) (Fr : Sr2hpxFr E A.nSub)
    (ξ : ℕ → ZMod (2 ^ E.w)) (Tb : Sr2h2qcTabD ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ))
    (SUB ORIG FRM DEC ROW MID PHI : ℕ),
    Sr2h2qcCtxF M E p BASE μ0 μ TF RA RB RC RD RE RF A φ Fr ξ Tb →
    RF + 3 * (E.x.n * A.nSub) ≤ R1 → R2 + Fr.F.nOut + 1 + 2 * (E.R * A.nSub) ≤ R3 →
    Sr2h2qcLoc (Sr2h2qcgrPtsAt { Fr with ξ := ξ } RF) μ RF R1 →
    Sr2h2qcLoc (Sr2h2qcgrLAt { Fr with ξ := ξ } A.sub R1 R2 LO LV DN) μ R1 R2 →
    Sr2h2qcLoc (Sr2h2qcgrQAt (sr2h2qcgrG M A φ Fr ξ) R2) μ R2 R3 →
    μ (BASE + 6) = (SUB : ℤ) → μ (BASE + 8) = (ORIG : ℤ) → μ RB = (FRM : ℤ) →
    μ (RB + 1) = (DEC : ℤ) → μ (FRM + 6) = (ROW : ℤ) → μ (FRM + 7) = (MID : ℤ) →
    μ (FRM + 8) = (PHI : ℤ) → nd.Ok E.lim R3 (d + 3) →
    Meets E.lim Prog i (d + 3)
      (sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC, RD, RE, RF, R1, R2, R3]) μ T fun r μ' =>
      r = (sr2h2qcgrIp Fr (R3 + 3) : ℤ) ∧ sr2h2qcgrIp Fr (R3 + 3) ≤ R3 + ext ∧
        (∀ a < R3, ¬ (E.ctx.BDESC_BASE ≤ a ∧ a < E.ctx.RDESC_BASE) →
          ¬ (BASE ≤ a ∧ a < BASE + 5) → μ' a = μ a) ∧
        μ' R3 = (ORIG : ℤ) ∧ μ' (R3 + 1) = (nPools : ℤ) ∧ μ' (R3 + 2) = (E.ctx.RAW_OUT : ℤ) ∧
        (∀ b < Fr.F.nOut, ∀ j < srRootBinDescStride,
          μ' (E.ctx.BDESC_BASE + b * srRootBinDescStride + j) =
            (sr2h2qcgrWords Fr SUB ROW MID PHI DEC RF (LO b) (LV b) (DN b)
              (sr2h2qcgrDon { Fr with ξ := ξ } A.sub b).length R2
              (sr2h2qcgrQs (sr2h2qcgrG M A φ Fr ξ) b)
              (sr2h2qcgrQs (sr2h2qcgrG M A φ Fr ξ) (b + 1) -
                sr2h2qcgrQs (sr2h2qcgrG M A φ Fr ξ) b) (R3 + 3) b).getD j 0) ∧
        μ' BASE = (Fr.F.nOut : ℤ) ∧
        μ' (BASE + 1) = (((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ).nPc : ℤ) ∧
        μ' (BASE + 2) = (Tb.PTS : ℤ) ∧ μ' (BASE + 3) = (Tb.FREE0 : ℤ) ∧
        μ' (BASE + 4) = ((R3 + 3 : ℕ) : ℤ)

end Specs

set_option linter.unusedVariables false in
/-- **Stub: pass P**, the point tables (outer and inner bin by repeated subtraction of
`nIn = ACU^t`, phase `PH[PCL[P]]`). -/
def sr2h2qcgr_P.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcLib (Sr2h2qcgrSpecP M)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Stub: pass L**, per bin `b`: `LO_b[c] = Σ_{c' < c} len`, the in-range root words of the
kept cells, the donors (kept, nonempty). -/
def sr2h2qcgr_L.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcLib (Sr2h2qcgrSpecL M)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Stub: pass Q**, a stable counting sort of the pairs `(r, s)` (read major) by
`OUTER[readBlk r · nSub + s]`. -/
def sr2h2qcgr_Q.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcLib (Sr2h2qcgrSpecQ M)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Stub: pass W**, the AUX cells, the descriptors (powers `d^t` by a loop) and the result
block. -/
def sr2h2qcgr_W.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcLib (Sr2h2qcgrSpecW M)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Stub (pure): the post.** The pass tables at `μ3` (after P, L, Q) and pass W's words at `μ4`
give stage G's RAM output at `RG = ipFr`. Proved in ModSr2Hub2PlanQCoreGRPost (arena fields,
`InMem` from the tables, the descriptors). -/
def sr2h2qcgr_post.stmt {M : ℕ} (hM : 10 ^ 98 ≤ M) {N0 : ℕ} {planNeed : List ℕ → Need}
    {E : Sr2PlanEnv} (hE : Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E) {d nPools POOL_IN BASE : ℕ}
    {p : ℕ → Fin nPools} {μ0 μ3 μ4 : ℕ → ℤ} (hpre : Sr2PlanCallPre E d nPools POOL_IN p μ0)
    (hBASE : E.PLAN_SCR ≤ BASE) {TF RA RB RC RD RE RF R1 R2 R3 : ℕ} {LO LV DN : ℕ → ℕ}
    {A : Sr2h2qcSub E nPools} {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub}
    {ξ : ℕ → ZMod (2 ^ E.w)} {Tb : Sr2h2qcTabD ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ)}
    {SUB ORIG FRM DEC ROW MID PHI : ℕ}
    (hctx : Sr2h2qcCtxF M E p BASE μ0 μ3 TF RA RB RC RD RE RF A φ Fr ξ Tb)
    (h1 : RF + 3 * (E.x.n * A.nSub) ≤ R1) (h12 : R1 ≤ R2)
    (h3 : R2 + Fr.F.nOut + 1 + 2 * (E.R * A.nSub) ≤ R3)
    (hP : Sr2h2qcLoc (Sr2h2qcgrPtsAt { Fr with ξ := ξ } RF) μ3 RF R1)
    (hL : Sr2h2qcLoc (Sr2h2qcgrLAt { Fr with ξ := ξ } A.sub R1 R2 LO LV DN) μ3 R1 R2)
    (hQ : Sr2h2qcLoc (Sr2h2qcgrQAt (sr2h2qcgrG M A φ Fr ξ) R2) μ3 R2 R3)
    (eSUB : μ3 (BASE + 6) = (SUB : ℤ)) (eORIG : μ3 (BASE + 8) = (ORIG : ℤ))
    (eFRM : μ3 RB = (FRM : ℤ)) (eDEC : μ3 (RB + 1) = (DEC : ℤ)) (eROW : μ3 (FRM + 6) = (ROW : ℤ))
    (eMID : μ3 (FRM + 7) = (MID : ℤ)) (ePHI : μ3 (FRM + 8) = (PHI : ℤ))
    (wk : ∀ a < R3, ¬ (E.ctx.BDESC_BASE ≤ a ∧ a < E.ctx.RDESC_BASE) →
      ¬ (BASE ≤ a ∧ a < BASE + 5) → μ4 a = μ3 a)
    (w0 : μ4 R3 = (ORIG : ℤ)) (w1 : μ4 (R3 + 1) = (nPools : ℤ))
    (w2 : μ4 (R3 + 2) = (E.ctx.RAW_OUT : ℤ))
    (wd : ∀ b < Fr.F.nOut, ∀ j < srRootBinDescStride,
      μ4 (E.ctx.BDESC_BASE + b * srRootBinDescStride + j) =
        (sr2h2qcgrWords Fr SUB ROW MID PHI DEC RF (LO b) (LV b) (DN b)
          (sr2h2qcgrDon { Fr with ξ := ξ } A.sub b).length R2
          (sr2h2qcgrQs (sr2h2qcgrG M A φ Fr ξ) b)
          (sr2h2qcgrQs (sr2h2qcgrG M A φ Fr ξ) (b + 1) -
            sr2h2qcgrQs (sr2h2qcgrG M A φ Fr ξ) b) (R3 + 3) b).getD j 0)
    (r0 : μ4 BASE = (Fr.F.nOut : ℤ))
    (r1 : μ4 (BASE + 1) = (((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ).nPc : ℤ))
    (r2 : μ4 (BASE + 2) = (Tb.PTS : ℤ)) (r3 : μ4 (BASE + 3) = (Tb.FREE0 : ℤ))
    (r4 : μ4 (BASE + 4) = ((R3 + 3 : ℕ) : ℤ))
    (hsp : sr2h2qcgrIp Fr (R3 + 3) + 2 * (E.R * A.nSub) ≤ E.lim.space) (_ :
    Sr2h2qcgRaw E ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ) Tb POOL_IN BASE
      (sr2h2qcgrIp Fr (R3 + 3)) μ4) :
    Prop := True

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage G RAM: composition (`ModSr2Hub2PlanQCoreGR`)

Prefix `sr2h2qcgr`. **`sr2h2qcg_ram_done : type_of% @sr2h2qcg_ram`**, from the passes P, L, Q, W
and the post `sr2h2qcgr_post` of ModSr2Hub2PlanQCoreGRS. The body is

```
x10 := P(x0..x9);  x11 := L(x0..x10);  x12 := Q(x0..x11);  x13 := W(x0..x12);  x0 := x13
```
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Code -/

/-- The stage G body. -/
def sr2h2qcgrBody (iP iL iQ iW : ℕ) : Stmt :=
  sr2h2qcCall iP 10 ;; (sr2h2qcCall iL 11 ;; (sr2h2qcCall iQ 12 ;; (sr2h2qcCall iW 13 ;;
    .set 0 (v 13))))

/-- The stage G code at `o`: the body, then the four pass codes. -/
def sr2h2qcgrCode (cs : List (ℕ → List Stmt)) (es : List ℕ) (o : ℕ) : List Stmt :=
  [sr2h2qcgrBody (sr2h2qcOff cs (o + 1) 0 + es.getD 0 0) (sr2h2qcOff cs (o + 1) 1 + es.getD 1 0)
    (sr2h2qcOff cs (o + 1) 2 + es.getD 2 0) (sr2h2qcOff cs (o + 1) 3 + es.getD 3 0)] ++
    sr2h2qcCat cs (o + 1)

theorem sr2h2qcgr_code_body {Prog : Program} {o : ℕ} {cs : List (ℕ → List Stmt)} {es : List ℕ}
    (h : sr2hbAt Prog o (sr2h2qcgrCode cs es o)) :
    Prog[o]? = some (sr2h2qcgrBody (sr2h2qcOff cs (o + 1) 0 + es.getD 0 0)
      (sr2h2qcOff cs (o + 1) 1 + es.getD 1 0) (sr2h2qcOff cs (o + 1) 2 + es.getD 2 0)
      (sr2h2qcOff cs (o + 1) 3 + es.getD 3 0)) := by
  have := h 0 (by simp [sr2h2qcgrCode])
  simpa [sr2h2qcgrCode] using this

theorem sr2h2qcgr_code_stage {Prog : Program} {o : ℕ} {cs : List (ℕ → List Stmt)}
    {es : List ℕ} (h : sr2hbAt Prog o (sr2h2qcgrCode cs es o)) (i : ℕ) (hi : i < cs.length) :
    sr2hbAt Prog (sr2h2qcOff cs (o + 1) i) ((cs.get ⟨i, hi⟩) (sr2h2qcOff cs (o + 1) i)) :=
  sr2h2qc_cat_at cs (o + 1) i hi (by
    have := sr2h2qc_at_right h
    simpa using this)

/-! ## 2. Need and extent -/

/-- The stage's need: the passes' words, extents, cells and depths, plus `128·n³` cells for the
bins' `RAW_OUT` above `ipFr`. -/
def sr2h2qcgrNeed (nP nL nQ nW : List ℕ → Need) (xP xL xQ xW : List ℕ → ℕ) (ps : List ℕ) :
    Need where
  word := (nP ps).word + (nL ps).word + (nQ ps).word + (nW ps).word
  cells := xP ps + xL ps + xQ ps + xW ps + (nP ps).cells + (nL ps).cells + (nQ ps).cells +
    (nW ps).cells + 128 * ps.getD 0 0 ^ 3
  depth := 1 + (nP ps).depth + (nL ps).depth + (nQ ps).depth + (nW ps).depth

/-- The stage's extent. -/
def sr2h2qcgrExt (xP xL xQ xW : List ℕ → ℕ) (ps : List ℕ) : ℕ := xP ps + xL ps + xQ ps + xW ps

theorem sr2h2qcgr_pow3_pb (ps : List ℕ) : ps.getD 0 0 ^ 3 ≤ polyBound 0 3 ps := by
  unfold polyBound
  rw [pow_zero, one_mul]
  refine Nat.pow_le_pow_left ?_ 3
  cases ps with
  | nil => simp
  | cons x t =>
    simp only [List.getD_cons_zero, List.map_cons, List.prod_cons]
    have : 1 ≤ (t.map (· + 1)).prod := by
      apply List.one_le_prod_of_one_le
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨z, _, rfl⟩ := hy; omega
    nlinarith

theorem sr2h2qcgr_need_poly {nP nL nQ nW : List ℕ → Need} {xP xL xQ xW : List ℕ → ℕ}
    (hP : PolyNeedN nP) (hL : PolyNeedN nL) (hQ : PolyNeedN nQ) (hW : PolyNeedN nW)
    (hxP : ∃ s k : ℕ, ∀ ps, xP ps ≤ polyBound s k ps)
    (hxL : ∃ s k : ℕ, ∀ ps, xL ps ≤ polyBound s k ps)
    (hxQ : ∃ s k : ℕ, ∀ ps, xQ ps ≤ polyBound s k ps)
    (hxW : ∃ s k : ℕ, ∀ ps, xW ps ≤ polyBound s k ps) :
    PolyNeedN (sr2h2qcgrNeed nP nL nQ nW xP xL xQ xW) := by
  obtain ⟨s1, k1, h1⟩ := hP
  obtain ⟨s2, k2, h2⟩ := hL
  obtain ⟨s3, k3, h3⟩ := hQ
  obtain ⟨s4, k4, h4⟩ := hW
  obtain ⟨s5, k5, h5⟩ := hxP
  obtain ⟨s6, k6, h6⟩ := hxL
  obtain ⟨s7, k7, h7⟩ := hxQ
  obtain ⟨s8, k8, h8⟩ := hxW
  set S := s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + 7
  set K := k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + 3
  have m : ∀ s k, s ≤ S → k ≤ K → ∀ ps, polyBound s k ps ≤ polyBound S K ps :=
    fun s k hs hk ps => sr2h2qc_pb_mono hs hk ps
  refine ⟨S + 4, K, fun ps => ⟨?_, ?_, ?_⟩⟩
  all_goals
    have e4 := sr2h2qc_pb_add S 4 K ps
    have b1 := m s1 k1 (by omega) (by omega) ps
    have b2 := m s2 k2 (by omega) (by omega) ps
    have b3 := m s3 k3 (by omega) (by omega) ps
    have b4 := m s4 k4 (by omega) (by omega) ps
    simp only [sr2h2qcgrNeed]
  · have := (h1 ps).1; have := (h2 ps).1; have := (h3 ps).1; have := (h4 ps).1
    omega
  · have b5 := m s5 k5 (by omega) (by omega) ps
    have b6 := m s6 k6 (by omega) (by omega) ps
    have b7 := m s7 k7 (by omega) (by omega) ps
    have b8 := m s8 k8 (by omega) (by omega) ps
    have b9 := m 7 3 (by omega) (by omega) ps
    have e7 := sr2h2qc_pb_add 0 7 3 ps
    have := sr2h2qcgr_pow3_pb ps
    have := (h1 ps).2.1; have := (h2 ps).2.1; have := (h3 ps).2.1; have := (h4 ps).2.1
    have := h5 ps; have := h6 ps; have := h7 ps; have := h8 ps
    simp only [zero_add] at e7
    omega
  · have b9 := m 0 0 (by omega) (by omega) ps
    have := sr2h2qc_pb_one 0 0 ps
    have := (h1 ps).2.2; have := (h2 ps).2.2; have := (h3 ps).2.2; have := (h4 ps).2.2
    omega

theorem sr2h2qcgr_ext_poly {xP xL xQ xW : List ℕ → ℕ}
    (hxP : ∃ s k : ℕ, ∀ ps, xP ps ≤ polyBound s k ps)
    (hxL : ∃ s k : ℕ, ∀ ps, xL ps ≤ polyBound s k ps)
    (hxQ : ∃ s k : ℕ, ∀ ps, xQ ps ≤ polyBound s k ps)
    (hxW : ∃ s k : ℕ, ∀ ps, xW ps ≤ polyBound s k ps) :
    ∃ s k : ℕ, ∀ ps, sr2h2qcgrExt xP xL xQ xW ps ≤ polyBound s k ps := by
  obtain ⟨s5, k5, h5⟩ := hxP
  obtain ⟨s6, k6, h6⟩ := hxL
  obtain ⟨s7, k7, h7⟩ := hxQ
  obtain ⟨s8, k8, h8⟩ := hxW
  refine ⟨s5 + s6 + s7 + s8 + 2, k5 + k6 + k7 + k8, fun ps => ?_⟩
  have e := sr2h2qc_pb_add (s5 + s6 + s7 + s8) 2 (k5 + k6 + k7 + k8) ps
  have := sr2h2qc_pb_mono (show s5 ≤ s5 + s6 + s7 + s8 by omega)
    (show k5 ≤ k5 + k6 + k7 + k8 by omega) ps
  have := sr2h2qc_pb_mono (show s6 ≤ s5 + s6 + s7 + s8 by omega)
    (show k6 ≤ k5 + k6 + k7 + k8 by omega) ps
  have := sr2h2qc_pb_mono (show s7 ≤ s5 + s6 + s7 + s8 by omega)
    (show k7 ≤ k5 + k6 + k7 + k8 by omega) ps
  have := sr2h2qc_pb_mono (show s8 ≤ s5 + s6 + s7 + s8 by omega)
    (show k8 ≤ k5 + k6 + k7 + k8 by omega) ps
  have := h5 ps; have := h6 ps; have := h7 ps; have := h8 ps
  unfold sr2h2qcgrExt
  omega

/-! ## 3. Keeping the context, sizes -/

theorem sr2h2qcgr_ctxF_keep {M : ℕ} {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools}
    {BASE : ℕ} {μ0 μ μ' : ℕ → ℤ} {TF RA RB RC RD RE RF : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)}
    {Tb : Sr2h2qcTabD ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ)}
    (h : Sr2h2qcCtxF M E p BASE μ0 μ TF RA RB RC RD RE RF A φ Fr ξ Tb)
    (hk : ∀ a < RF, μ' a = μ a) :
    Sr2h2qcCtxF M E p BASE μ0 μ' TF RA RB RC RD RE RF A φ Fr ξ Tb := by
  obtain ⟨hE, hEF, t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11⟩ := h
  have hle := sr2h2qc_ctxE_le hE
  refine ⟨sr2h2qc_ctxE_keep hE fun a ha => hk a (by omega), hEF, ?_, ?_, ?_, ?_, t4, t5, ?_, ?_,
    t8, t9, t10, t11⟩
  · rw [hk _ (by omega), t0]
  · rw [hk _ (by omega), t1]
  · rw [hk _ (by omega), t2]
  · rw [hk _ (by omega), t3]
  · intro k; rw [hk _ (by have := k.isLt; omega), t6 k]
  · intro μ'' h''
    exact t7 μ'' fun a h1 h2 => (h'' a h1 h2).trans (hk a (by omega))

theorem sr2h2qcgr_nSub_le {E : Sr2PlanEnv} {nPools : ℕ} {A : Sr2h2qcSub E nPools}
    {p : ℕ → Fin nPools} (h : A.OK p) : A.nSub ≤ 64 * E.x.n := by
  have h1 := h.hnSub
  have h2 : Nat.log2 E.x.n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98 ≤ Nat.log2 E.x.n :=
    Nat.div_le_of_le_mul (by omega)
  have h3 : 2 ^ Nat.log2 E.x.n ≤ E.x.n := Nat.log2_self_le (by have := A.hn; omega)
  have h4 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h2
  omega

theorem sr2h2qcgr_raw_le {E : Sr2PlanEnv} {nSub : ℕ} (hR : E.R ≤ E.x.n * E.x.n)
    (hS : nSub ≤ 64 * E.x.n) : 2 * (E.R * nSub) ≤ 128 * E.x.n ^ 3 := by
  have := Nat.mul_le_mul hR hS
  have e : E.x.n * E.x.n * (64 * E.x.n) = 64 * E.x.n ^ 3 := by ring
  omega

/-! ## 4. The stage -/


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub redesign planner RAM: the context-block stores (`ModSr2Hub2PlanQBodyCB`)

Prefix `sr2h2q`. `sr2h2q_cb_ends`: the 17 stores `sr2h2qCB` of the planner body write the
context block at `CB` (`sr2h2qCBW`) and change nothing else. The loads read `TALLY_CTX + c`
below `CB`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The context block after the stores (entry memory `μ`). -/
def sr2h2qCBW (TC CB : ℕ) (x1 x2 x3 x4 x5 x6 x7 x14 : ℤ) (μ μs : ℕ → ℤ) : Prop :=
  (∀ a, (a < CB ∨ CB + 17 ≤ a) → μs a = μ a) ∧
  μs CB = x3 ∧ μs (CB + 1) = x4 ∧ μs (CB + 2) = μ ((TC : ℤ) + 16).toNat ∧
  μs (CB + 3) = μ ((TC : ℤ) + 17).toNat ∧ μs (CB + 4) = μ ((TC : ℤ) + 12).toNat ∧
  μs (CB + 5) = μ ((TC : ℤ) + 19).toNat ∧ μs (CB + 6) = x6 ∧ μs (CB + 7) = x7 ∧
  μs (CB + 8) = μ ((TC : ℤ) + 23).toNat ∧ μs (CB + 9) = x14 ∧ μs (CB + 10) = x1 ∧
  μs (CB + 11) = μ ((TC : ℤ) + 4).toNat ∧ μs (CB + 12) = μ ((TC : ℤ) + 5).toNat ∧
  μs (CB + 13) = x2 ∧ μs (CB + 14) = x5 ∧ μs (CB + 15) = x4 ∧ μs (CB + 16) = x6 + x3 * x3

/-- Side conditions of a store whose value is read below the block. -/
local macro "cb_side" : tactic =>
  `(tactic| (simp [Limits.Addr, abs_le, -abs_mul]; simp (disch := omega) only [Function.update_of_ne, and_true]; omega))

/-- **The context-block stores.** -/
theorem sr2h2q_cb_ends {lim : Limits} {P : Program} {d : ℕ} (hstd : Std lim) {TC CB : ℕ}
    {x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 : ℤ} {μ : ℕ → ℤ}
    (hTC : TC + 32 ≤ CB) (hCB : CB + 17 ≤ lim.space)
    (h33 : |x3 * x3| ≤ lim.word) (h63 : |x6 + x3 * x3| ≤ lim.word) :
    Ends lim P d sr2h2qCB
      ⟨frame [(TC : ℤ), x1, x2, x3, x4, x5, x6, x7, (CB : ℤ), x9, x10, x11, x12, x13, x14, x15],
        μ⟩ 160
      (fun σ => σ.loc = frame [(TC : ℤ), x1, x2, x3, x4, x5, x6, x7, (CB : ℤ), x9, x10, x11, x12,
          x13, x14, x15] ∧ sr2h2qCBW TC CB x1 x2 x3 x4 x5 x6 x7 x14 μ σ.mem) := by
  have hsw := hstd.space_le
  have hcw := hstd.const_le
  rw [abs_le] at h33 h63
  unfold sr2h2qCB
  light_store CB x3
  light_store (CB + 1) x4
  refine Ends.storeToThen (CB + 2) (μ ((TC : ℤ) + 16).toNat) ?_ (by cb_side) (by light_time)
  refine Ends.storeToThen (CB + 3) (μ ((TC : ℤ) + 17).toNat) ?_ (by cb_side) (by light_time)
  refine Ends.storeToThen (CB + 4) (μ ((TC : ℤ) + 12).toNat) ?_ (by cb_side) (by light_time)
  refine Ends.storeToThen (CB + 5) (μ ((TC : ℤ) + 19).toNat) ?_ (by cb_side) (by light_time)
  light_store (CB + 6) x6
  light_store (CB + 7) x7
  refine Ends.storeToThen (CB + 8) (μ ((TC : ℤ) + 23).toNat) ?_ (by cb_side) (by light_time)
  light_store (CB + 9) x14
  light_store (CB + 10) x1
  refine Ends.storeToThen (CB + 11) (μ ((TC : ℤ) + 4).toNat) ?_ (by cb_side) (by light_time)
  refine Ends.storeToThen (CB + 12) (μ ((TC : ℤ) + 5).toNat) ?_ (by cb_side) (by light_time)
  light_store (CB + 13) x2
  light_store (CB + 14) x5
  light_store (CB + 15) x4
  light_store (CB + 16) (x6 + x3 * x3)
  refine ⟨rfl, fun a ha => ?_, ?_⟩
  · simp (disch := omega) only [Function.update_of_ne]
  · simp (disch := omega) only [Function.update_of_ne, Function.update_self, and_true]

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
# Hub redesign planner RAM: phase B of the planner body (`ModSr2Hub2PlanQBodyB`)

Prefix `sr2h2q`. Phase B of `sr2h2qMain` (`sr2h2q_bodyB`): the core call at `BASE`, the loads of
its result block (`nPc, PTS, FREE0, AUX_END`) and of `RDESC_BASE`, and the context block `CB`
(`sr2h2q_cb_ends`). In continuation form, for any post `CO` of the core.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Time of phase B (core time `Tc`). -/
def sr2h2qTB (Tc : ℕ) : ℕ := Tc + 200

/-- **Phase B** of the planner body. -/
theorem sr2h2q_bodyB {E : Sr2PlanEnv} {Prog : Program} {d iC : ℕ} {nPools POOL_IN : ℕ}
    {CB : ℕ} {r : ℤ} {μA : ℕ → ℤ} {Tc : ℕ} {CO : (ℕ → ℤ) → Prop} (hstd : Std E.lim)
    (hcall : Meets E.lim Prog iC (d + 1 + 1)
      [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ), ((CB + 17 : ℕ) : ℤ)] μA Tc
      fun _ μc => CO μc)
    (hCOld : ∀ μc, CO μc → sr2h2qLd E μc)
    (hdep : d + 1 < E.lim.depth)
    (hTC : E.ctx.TALLY_CTX + 32 ≤ CB) (hCB : CB + 17 ≤ E.lim.space)
    (hCOsp : ∀ μc, CO μc → CB + 17 + 5 ≤ E.lim.space)
    (hn : |(E.x.n : ℤ) * E.x.n| ≤ E.lim.word)
    (hPS : |(E.PLAN_SCR : ℤ) + E.x.n * E.x.n| ≤ E.lim.word)
    {MODT : ℤ} (rest : Stmt) (T : ℕ) (Q : State → Prop) (hT : sr2h2qTB Tc ≤ T)
    (hk : ∀ (r' : ℤ) (μc μs : ℕ → ℤ), CO μc →
      sr2h2qCBW E.ctx.TALLY_CTX CB nPools POOL_IN E.x.n E.x.q E.w E.PLAN_SCR MODT
        (μc (((CB + 17 : ℕ) : ℤ) + 4).toNat) μc μs →
      Ends E.lim Prog (d + 1) rest
        ⟨frame [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (E.x.n : ℤ), (E.x.q : ℤ),
          (E.w : ℤ), (E.PLAN_SCR : ℤ), MODT, (CB : ℤ), ((CB + 17 : ℕ) : ℤ), r',
          μc (((CB + 17 : ℕ) : ℤ) + 1).toNat, μc (((CB + 17 : ℕ) : ℤ) + 2).toNat,
          μc (((CB + 17 : ℕ) : ℤ) + 3).toNat, μc (((CB + 17 : ℕ) : ℤ) + 4).toNat,
          (E.ctx.RDESC_BASE : ℤ)], μs⟩ (T - sr2h2qTB Tc) Q) :
    Ends E.lim Prog (d + 1)
      (.call iC [v 0, v 1, v 2, v 9] 10 ;;
        .set 11 (M (v 9 +' k 1)) ;; .set 12 (M (v 9 +' k 2)) ;; .set 13 (M (v 9 +' k 3)) ;;
        .set 14 (M (v 9 +' k 4)) ;; .set 15 (M (v 0 +' k 2)) ;; sr2h2qCB ;; rest)
      ⟨frame [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (E.x.n : ℤ), (E.x.q : ℤ),
        (E.w : ℤ), (E.PLAN_SCR : ℤ), MODT, (CB : ℤ), ((CB + 17 : ℕ) : ℤ), r], μA⟩ T Q := by
  have hsw := hstd.space_le
  unfold sr2h2qTB at hT hk
  light_call hcall with r' μc hCO
  obtain ⟨h2, -⟩ := hCOld μc hCO
  have hsp := hCOsp μc hCO
  light_set (μc (((CB + 17 : ℕ) : ℤ) + 1).toNat)
  light_set (μc (((CB + 17 : ℕ) : ℤ) + 2).toNat)
  light_set (μc (((CB + 17 : ℕ) : ℤ) + 3).toNat)
  light_set (μc (((CB + 17 : ℕ) : ℤ) + 4).toNat)
  light_set (E.ctx.RDESC_BASE : ℤ) using h2
  simp only [setLocal]
  refine Ends.pieceThen (sr2h2q_cb_ends (P := Prog) (d := d + 1) hstd hTC (by omega) hn hPS)
    (fun σ' ⟨hloc, hW⟩ => ?_) (by light_time)
  obtain ⟨loc, mem⟩ := σ'
  simp only at hloc hW
  subst hloc
  exact (hk r' μc mem hCO hW).mono (by light_time) fun _ h => h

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
# Hub redesign planner RAM: phase C of the planner body (`ModSr2Hub2PlanQBodyC`)

Prefix `sr2h2q`. Phase C of `sr2h2qMain` (`sr2h2q_bodyC_run`): the piece loop
(`sr2h2q_loop_ends`), zeroing `[RAW_OUT, NPIECES_CELL)`, `NPIECES_CELL := nPc`, and the result
`M[BASE]`. Its post lists the facts that `sr2h2q_post_of` needs.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Time of phase C (loop time `TL`). -/
def sr2h2qTC (E : Sr2PlanEnv) (TL : ℕ) : ℕ :=
  TL + 13 * (E.ctx.NPIECES_CELL - E.ctx.RAW_OUT) + 60

/-- The facts after phase C. -/
def sr2h2qCPost {E : Sr2PlanEnv} {nPools : ℕ} (p : ℕ → Fin nPools) (G : Sr2hp2Geo E nPools)
    (ta : Fin G.nPc → Sr2h2rTabAd) (POOL_IN MODT SCR FREE0 BASE : ℕ) (μs : ℕ → ℤ)
    (σ : State) : Prop :=
  ∃ (F : ℕ) (pas : ℕ → Sr2hp2PcAddr) (μL : ℕ → ℤ),
    sr2h2qLInv p G ta POOL_IN MODT SCR FREE0 E.ctx.RDESC_BASE μs G.nPc F pas μL ∧
    (∀ a, (a < E.ctx.RAW_OUT ∨ E.ctx.NPIECES_CELL < a) → σ.mem a = μL a) ∧
    (∀ a, E.ctx.RAW_OUT ≤ a → a < E.ctx.NPIECES_CELL → σ.mem a = 0) ∧
    σ.mem E.ctx.NPIECES_CELL = (G.nPc : ℤ) ∧ σ.loc 0 = μs BASE

/-- **Phase C** of the planner body. -/
theorem sr2h2q_bodyC_run {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) {nPools : ℕ} (p : ℕ → Fin nPools)
    (G : Sr2hp2Geo E nPools) (ta : Fin G.nPc → Sr2h2rTabAd) {Prog : Program} {d iF iM : ℕ}
    (hF : Prog[iF]? = some Light.fillBody)
    (POOL_IN CB DENSE DON MODT SCR FREE0 PEND PTS BASE : ℕ) (PT : Fin G.nPc → ℕ)
    (μs : ℕ → ℤ) (x1 x2 x3 x4 x5 x6 x7 r0 x14 : ℤ)
    (hMat : ∀ (μ : ℕ → ℤ) (pc : Fin G.nPc) (FREE DESC : ℕ),
      (∀ μ' : ℕ → ℤ, (∀ x, (x < FREE ∨ FREE + sr2h2qSz G pc (ta pc) ≤ x) → μ' x = μ x) →
        Sr2h2rCtxAt E μ' CB DENSE DON MODT SCR nPools POOL_IN ∧
          Sr2h2rTabAt G pc μ' (PT pc) (ta pc)) →
      Sr2h2rInSp E CB DENSE DON SCR nPools G pc (PT pc) (ta pc) E.lim →
      FREE + sr2h2qSz G pc (ta pc) ≤ SCR → DESC + srRootDebitFixedDescStride ≤ FREE →
      MODT + (E.w + 1) * 2 ^ E.w ≤ FREE → DESC + srRootDebitFixedDescStride ≤ MODT →
      Meets E.lim Prog iM (d + 1 + 1) [(CB : ℤ), (PT pc : ℤ), (FREE : ℤ), (DESC : ℤ)] μ
        (sr2h2qT G pc (ta pc)) (sr2h2qMatPost p G ta POOL_IN MODT SCR pc FREE DESC μ))
    (hCtx : ∀ μ' : ℕ → ℤ, (∀ x, (x < FREE0 ∨ PEND ≤ x) →
      (x < E.ctx.RDESC_BASE ∨ E.ctx.RDESC_BASE + 96 * G.nPc ≤ x) → μ' x = μs x) →
      Sr2h2rCtxAt E μ' CB DENSE DON MODT SCR nPools POOL_IN)
    (hTab : ∀ μ' : ℕ → ℤ, (∀ x, (x < FREE0 ∨ PEND ≤ x) →
      (x < E.ctx.RDESC_BASE ∨ E.ctx.RDESC_BASE + 96 * G.nPc ≤ x) → μ' x = μs x) →
      ∀ pc, Sr2h2rTabAt G pc μ' (PT pc) (ta pc))
    (hInSp : ∀ pc : Fin G.nPc, Sr2h2rInSp E CB DENSE DON SCR nPools G pc (PT pc) (ta pc) E.lim)
    (hPT : ∀ pc : Fin G.nPc, μs (PTS + pc.val) = (PT pc : ℤ))
    (hPTS1 : PTS + G.nPc ≤ FREE0) (hPTS2 : E.ctx.RDESC_BASE + 96 * G.nPc ≤ PTS)
    (hsz : FREE0 + ∑ k, sr2h2qSz G k (ta k) ≤ PEND) (hPS : PEND ≤ SCR)
    (hMODT : MODT + (E.w + 1) * 2 ^ E.w ≤ FREE0)
    (hRM : E.ctx.RDESC_BASE + 96 * G.nPc ≤ MODT)
    (hspace : SCR ≤ E.lim.space) (hstd : Std E.lim) (hdep : d + 2 < E.lim.depth)
    (hstat : ∀ a, a < E.ctx.TALLY_CTX + 32 → μs a = E.μ2 a)
    (hB1 : E.PLAN_SCR ≤ BASE) (hB2 : BASE < FREE0) (hMB : MODT ≤ BASE) :
    Ends E.lim Prog (d + 1)
      (sr2h2qLoop iM ;; .call iF [M (v 0 +' k 3), M (v 0 +' k 6) -' M (v 0 +' k 3), k 0] 10 ;;
        .store (M (v 0 +' k 6)) (v 11) ;; .set 0 (M (v 9)))
      ⟨frame [(E.ctx.TALLY_CTX : ℤ), x1, x2, x3, x4, x5, x6, x7, (CB : ℤ), (BASE : ℤ), r0,
        (G.nPc : ℤ), (PTS : ℤ), (FREE0 : ℤ), x14, (E.ctx.RDESC_BASE : ℤ)], μs⟩
      (sr2h2qTC E (sr2h2qLoopT G ta))
      (sr2h2qCPost p G ta POOL_IN MODT SCR FREE0 BASE μs) := by
  have hsw := hstd.space_le
  have hl7 := hOk.hl7
  have hl6 := hOk.hl6
  have hl5 := hOk.hl5
  have hl4 := hOk.hl4
  have hl3 := hOk.hl3
  have hl2 := hOk.hl2
  have hl1 := hOk.hl1
  have hloop := sr2h2q_loop_ends p G ta (lim := E.lim) (Prog := Prog) (dl := d + 1) (iMat := iM)
    POOL_IN CB DENSE DON MODT SCR FREE0 PEND PTS E.ctx.RDESC_BASE PT μs
    (E.ctx.TALLY_CTX : ℤ) x1 x2 x3 x4 x5 x6 x7 (BASE : ℤ) r0 x14 hMat hCtx hTab hInSp hPT hPTS1
    hPTS2 hsz hPS hMODT hRM hspace hstd (by omega)
  unfold sr2h2qTC
  refine Ends.pieceThen hloop (fun σ ⟨r, F, pas, μL, hσ, hI⟩ => ?_) (by omega)
  subst hσ
  obtain ⟨hF0, hF1, hfr, hpc⟩ := id hI
  have hagL : ∀ a, a < E.ctx.TALLY_CTX + 32 → μL a = E.μ2 a := fun a ha => by
    rw [hfr a (Or.inl (by omega)) (Or.inl (by omega))]; exact hstat a ha
  obtain ⟨-, h3, -, -, h6, -⟩ := sr2h2q_ld_of hOk hagL
  have hfill := Light.fill_meets (d := d + 1 + 1) (μ := μL) (dst := E.ctx.RAW_OUT)
    (n := E.ctx.NPIECES_CELL - E.ctx.RAW_OUT) (x := 0) hF hsw (by omega)
  light_call hfill using h3, h6 with _ μF1 ⟨hseg, hso⟩
  have hfrF : ∀ a, (a < E.ctx.RAW_OUT ∨ E.ctx.NPIECES_CELL ≤ a) → μF1 a = μL a := fun a ha =>
    hso a (ha.imp id fun h => by omega)
  have h6' : μF1 ((E.ctx.TALLY_CTX : ℤ) + 6).toNat = (E.ctx.NPIECES_CELL : ℤ) := by
    rw [show ((E.ctx.TALLY_CTX : ℤ) + 6).toNat = E.ctx.TALLY_CTX + 6 by omega,
      hfrF _ (Or.inl (by omega))]
    rw [show ((E.ctx.TALLY_CTX : ℤ) + 6).toNat = E.ctx.TALLY_CTX + 6 by omega] at h6
    exact h6
  have hnP : (G.nPc : ℤ) ≤ E.lim.word := by omega
  light_store E.ctx.NPIECES_CELL (G.nPc : ℤ) using h6'
  have hB : Function.update μF1 E.ctx.NPIECES_CELL (G.nPc : ℤ) BASE = μs BASE := by
    rw [Function.update_of_ne (by omega), hfrF _ (Or.inr (by omega)),
      hfr _ (Or.inl hB2) (Or.inr (by omega))]
  light_set (μs BASE) using hB
  refine ⟨F, pas, μL, hI, fun a ha => ?_, fun a h1 h2 => ?_, Function.update_self .., by simp⟩
  · dsimp only
    rcases ha with ha | ha
    · rw [Function.update_of_ne (by omega), hfrF a (Or.inl ha)]
    · rw [Function.update_of_ne (by omega), hfrF a (Or.inr (by omega))]
  · dsimp only
    rw [Function.update_of_ne (by omega)]
    have := hseg (a - E.ctx.RAW_OUT) (by simp; omega)
    simp only [List.getElem_replicate] at this
    rw [show E.ctx.RAW_OUT + (a - E.ctx.RAW_OUT) = a by omega] at this
    exact this

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub redesign planner RAM: helpers for the planner body (`ModSr2Hub2PlanQBodyD`)

Prefix `sr2h2q`. Address facts used to assemble the run of `sr2h2qMain`:
* `sr2h2q_need_facts`: the word, cell and depth bounds of `sr2h2qPlanNeed`;
* `sr2h2q_hC_of`: the child need of a piece at `AUX_END + c` (the `hC` of `sr2h2q_post_of`);
* `sr2h2q_ctxAt_of`: the context block `Sr2h2rCtxAt` from phase A's tables and the stores;
* `sr2h2q_time_sum`: the phase times add up to `sr2h2qBodyT`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The bounds of the planner need. -/
theorem sr2h2q_need_facts {N0 : ℕ} {coreNeed : List ℕ → Need} {aBnd : List ℕ → ℕ} {sC kC : ℕ}
    {E : Sr2PlanEnv} (hOk : Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 (sr2h2qPlanNeed coreNeed aBnd sC kC) E) :
    ((8 * E.x.q + E.x.n * E.x.n * E.x.n + 1 + (coreNeed [E.x.n, E.x.q, E.x.K]).word +
        polyBound sC kC [E.x.n, E.x.n * E.x.n, E.x.n, E.x.n, 2 * E.x.q] : ℕ) : ℤ) ≤ E.lim.word ∧
    E.PLAN_SCR + (2 * (E.x.n * E.x.n) + E.x.q * E.x.q + 17 +
        (coreNeed [E.x.n, E.x.q, E.x.K]).cells + aBnd [E.x.n, E.x.q, E.x.K] +
        sr2h2qCbig E.x.n E.x.q +
        polyBound sC kC [E.x.n, E.x.n * E.x.n, E.x.n, E.x.n, 2 * E.x.q]) ≤ E.lim.space ∧
    E.dp + 1 + (7 + (coreNeed [E.x.n, E.x.q, E.x.K]).depth +
        polyBound sC kC [E.x.n, E.x.n * E.x.n, E.x.n, E.x.n, 2 * E.x.q]) ≤ E.lim.depth := by
  have h := hOk.hneed
  exact ⟨by simpa [sr2h2qPlanNeed] using h.word, by simpa [sr2h2qPlanNeed] using h.cells,
    by simpa [sr2h2qPlanNeed] using h.depth⟩

/-- The child need of a piece (`hC` of `sr2h2q_post_of`). -/
theorem sr2h2q_hC_of {needC : List ℕ → Need} {sC kC : ℕ}
    (hneedC : ∀ ps, (needC ps).word ≤ polyBound sC kC ps ∧ (needC ps).cells ≤ polyBound sC kC ps ∧
      (needC ps).depth ≤ polyBound sC kC ps)
    {lim : Limits} {AUX d n q : ℕ}
    (hw : ((polyBound sC kC [n, n * n, n, n, 2 * q] : ℕ) : ℤ) ≤ lim.word)
    (hc : AUX + sr2h2qCbig n q + polyBound sC kC [n, n * n, n, n, 2 * q] ≤ lim.space)
    (hsp : (lim.space : ℤ) ≤ lim.word)
    (hd : d + 6 + polyBound sC kC [n, n * n, n, n, 2 * q] ≤ lim.depth) :
    ∀ (N R J I x c : ℕ), N ≤ n → R ≤ n * n → J ≤ n → I ≤ n → x ≤ 2 * q →
      c ≤ sr2h2qCbig n q → (needC [N, R, J, I, x]).Ok lim (AUX + c) (d + 6) := by
  intro N R J I x c hN hR hJ hI hx hc'
  have hm : polyBound sC kC [N, R, J, I, x] ≤ polyBound sC kC [n, n * n, n, n, 2 * q] := by
    refine sr2h2q_polyBound_mono sC kC rfl fun i hi => ?_
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simpa
  obtain ⟨h1, h2, h3⟩ := hneedC [N, R, J, I, x]
  have hw' : (needC [N, R, J, I, x]).word ≤ polyBound sC kC [n, n * n, n, n, 2 * q] :=
    le_trans h1 hm
  exact ⟨le_trans (by exact_mod_cast hw') hw, by omega, hsp, by omega⟩

/-- **The context block** at a memory `μ'` that agrees with the stores `μs` on the static area
and `[PS, CB + 17)`, where `μs` agrees with the core's memory `μc`, and `μc` with phase A's `μA`. -/
theorem sr2h2q_ctxAt_of {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) {μ μA μc μs μ' : ℕ → ℤ} {nPools POOL_IN AUX CB : ℕ}
    (hCB : CB = E.PLAN_SCR + E.x.n * E.x.n + E.x.n * E.x.n + (E.w + 1) * E.x.q)
    (hA : Sr2h2qAOut E μ μA) (hstat : ∀ a, a < E.ctx.TALLY_CTX + 32 → μ a = E.μ2 a)
    (hW : sr2h2qCBW E.ctx.TALLY_CTX CB nPools POOL_IN E.x.n
      E.x.q E.w E.PLAN_SCR ((E.PLAN_SCR + E.x.n * E.x.n + E.x.n * E.x.n : ℕ) : ℤ) (AUX : ℤ)
      μc μs)
    (hld : sr2h2qLd E μc)
    (hcA : ∀ a, (a < E.ctx.TALLY_CTX + 32 ∨
      (E.PLAN_SCR ≤ a ∧ a < CB)) →
      μc a = μA a)
    (hag : ∀ a, (a < E.ctx.TALLY_CTX + 32 ∨ (E.PLAN_SCR ≤ a ∧
      a < CB + 17)) →
      μ' a = μs a) :
    Sr2h2rCtxAt E μ' CB
      E.PLAN_SCR (E.PLAN_SCR + E.x.n * E.x.n) (E.PLAN_SCR + E.x.n * E.x.n + E.x.n * E.x.n) AUX
      nPools POOL_IN := by
  have hq := hOk.hq
  have hl7 := hOk.hl7
  have hl6 := hOk.hl6
  have hl5 := hOk.hl5
  have hl4 := hOk.hl4
  have hl3 := hOk.hl3
  have hl2 := hOk.hl2
  have hl1 := hOk.hl1
  have hTCPS : E.ctx.TALLY_CTX + 32 ≤ E.PLAN_SCR := by omega
  obtain ⟨hfrW, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16⟩ := hW
  obtain ⟨-, -, c4, c5, -, -, -, -, c12, -, -, -, c16, c17, c19, c23, -⟩ := hld
  -- `μ'` agrees with `μA` below `CB` (static area and `[PS, CB)`)
  have hA' : ∀ a, (a < E.ctx.TALLY_CTX + 32 ∨ (E.PLAN_SCR ≤ a ∧
      a < CB)) → μ' a = μA a :=
    fun a ha => by
      rw [hag a (ha.imp id fun h => ⟨h.1, by omega⟩), hfrW a (Or.inl (by omega)), hcA a ha]
  have hCBj : ∀ j < 17, μ' (CB + j) =
      μs (CB + j) :=
    fun j hj => hag _ (Or.inr ⟨by omega, by omega⟩)
  have hCB0 := hCBj 0 (by norm_num)
  simp only [add_zero] at hCB0
  have hq' : (E.w + 1) * 2 ^ E.w = (E.w + 1) * E.x.q := by rw [hq]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun a ha => ?_,
    ?_, ?_, ?_⟩
  · rw [hCB0, w0]
  · rw [hCBj 1 (by norm_num), w1, ← hq]
  · rw [hCBj 2 (by norm_num), w2, c16]
  · rw [hCBj 3 (by norm_num), w3, c17]
  · rw [hCBj 4 (by norm_num), w4, c12]
  · rw [hCBj 5 (by norm_num), w5, c19]
  · rw [hCBj 6 (by norm_num), w6]
  · rw [hCBj 7 (by norm_num), w7]
  · rw [hCBj 8 (by norm_num), w8, c23]
  · rw [hCBj 9 (by norm_num), w9]
  · rw [hCBj 10 (by norm_num), w10]
  · rw [hCBj 11 (by norm_num), w11, c4]
  · rw [hCBj 12 (by norm_num), w12, c5]
  · rw [hCBj 13 (by norm_num), w13]
  · rw [hCBj 14 (by norm_num), w14]
  · rw [hCBj 15 (by norm_num), w15]
  · rw [hCBj 16 (by norm_num), w16]; push_cast; ring
  · rw [hA' a (Or.inl (by omega)), hA.hfr a (Or.inl (by omega))]; exact hstat a (by omega)
  · exact sr2h2q_cell_congr _ (fun a h1 h2 => hA' a (Or.inr ⟨h1, by omega⟩)) hA.hdense
  · refine sr2h2q_mod_congr (fun a h1 h2 => hA' a (Or.inr ⟨by omega, by omega⟩)) hA.hmod
  · exact sr2h2q_cell_congr _ (fun a h1 h2 => hA' a (Or.inr ⟨by omega, by omega⟩)) hA.hdon

/-- The phase times add up to the body time. -/
theorem sr2h2q_time_sum {E : Sr2PlanEnv} (CQ kQ : ℕ) (eQ : ℚ) {nL TL : ℕ}
    (hq : E.x.q = 2 ^ E.w) (hnL : nL ≤ E.x.n * E.x.n * E.x.q)
    (hTL : TL ≤ sr2plBudget CQ kQ eQ E.x.n + 50 * (E.x.n * E.x.n) + 10)
    (hX : E.ctx.NPIECES_CELL - E.ctx.RAW_OUT = 4 * (E.x.n * E.x.n * 2 ^ E.B)) :
    sr2h2qTA E.x.n E.x.q E.w nL + sr2h2qTB (sr2plBudget CQ kQ eQ E.x.n) + sr2h2qTC E TL ≤
      sr2h2qBodyT E CQ kQ eQ := by
  unfold sr2h2qTA sr2h2qTB sr2h2qTC sr2h2qBodyT sr2h2qDenseT sr2h2qDonT sr2h2qModtT
  rw [hX]
  have : E.x.n ≤ E.x.n * E.x.n ∨ E.x.n = 0 := by
    rcases Nat.eq_zero_or_pos E.x.n with h | h
    · exact Or.inr h
    · exact Or.inl (Nat.le_mul_of_pos_left _ h)
  omega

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
# Hub redesign planner RAM: phase C from the core's post (`ModSr2Hub2PlanQBodyE`)

Prefix `sr2h2q`. `sr2h2q_bodyC`: after the core call and the context block (phase B), the rest of
`sr2h2qMain` (`sr2h2q_bodyC_run`) ends in the planner post `Sr2h2qPlanPost`
(`sr2h2q_post_of`). Also `sr2h2q_pools_word` (pool ids are words) and `sr2h2q_loopT_le`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Pool ids are words. -/
theorem sr2h2q_pools_word {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) (hstd : Std E.lim) {nPools : ℕ}
    (hnP : nPools ≤ 2 ^ E.B) : (nPools : ℤ) ≤ E.lim.word := by
  have hsw := hstd.space_le
  have hcw := hstd.const_le
  have hl6 := hOk.hl6
  have hl5 := hOk.hl5
  have hl4 := hOk.hl4
  have hl3 := hOk.hl3
  have hl2 := hOk.hl2
  have hl1 := hOk.hl1
  have hsp : E.PLAN_SCR ≤ E.lim.space := by have := hOk.hneed.cells; omega
  rcases Nat.eq_zero_or_pos E.x.n with h0 | h0
  · have hK := hOk.hKthr
    rw [h0] at hK
    simp only [Nat.log2_zero, zero_mul, Nat.zero_div, pow_zero] at hK
    have hB := hOk.hB
    have hK1 := hOk.hK1
    have hK' : E.x.K = 1 := by omega
    rw [hK'] at hB
    have h8 : Nat.log2 (8 * 1) = 3 := by decide
    rw [h8] at hB
    rw [hB] at hnP
    norm_num at hnP
    omega
  · have h1 : 1 ≤ E.x.n * E.x.n := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h2 : 2 ^ E.B ≤ E.x.n * E.x.n * 2 ^ E.B := Nat.le_mul_of_pos_left _ (by omega)
    omega

/-- The loop time is within the core budget and `50` per piece. -/
theorem sr2h2q_loopT_le {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools)
    (ta : Fin G.nPc → Sr2h2rTabAd) :
    sr2h2qLoopT G ta = ∑ k, sr2h2qT G k (ta k) + 50 * G.nPc + 10 := by
  unfold sr2h2qLoopT
  rw [Finset.sum_add_distrib, sr2h2q_tN_sum]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub redesign planner RAM: the end of the planner body (`ModSr2Hub2PlanQBodyF`)

Prefix `sr2h2q`. `sr2h2q_bodyC`: from the core's post at `μc` and the context block at `μs`, the
rest of `sr2h2qMain` (piece loop, tallies zeroed, `NPIECES_CELL`, result) ends in the planner
post `Sr2h2qPlanPost`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **Phase C from the core's post.** -/
theorem sr2h2q_bodyC {rg : Sr2hpRootGeo} {Mb : ℕ} {need_IP : List ℕ → Need} {N0c : ℕ}
    {needC : List ℕ → Need} {Prog : Program} {iF iM : ℕ}
    (hF : Prog[iF]? = some Light.fillBody)
    {N0 CQ kQ : ℕ} {eQ : ℚ} {coreNeed : List ℕ → Need} {aBnd : List ℕ → ℕ} {sC kC : ℕ}
    (hneedC : ∀ ps, (needC ps).word ≤ polyBound sC kC ps ∧ (needC ps).cells ≤ polyBound sC kC ps ∧
      (needC ps).depth ≤ polyBound sC kC ps)
    {E : Sr2PlanEnv} (hOk : Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 (sr2h2qPlanNeed coreNeed aBnd sC kC) E)
    {d nPools POOL_IN : ℕ} {p : ℕ → Fin nPools} {μ : ℕ → ℤ}
    (hpre : Sr2PlanCallPre E d nPools POOL_IN p μ) (hd : d ≤ E.dp)
    (hMat : ∀ (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc) (μ' : ℕ → ℤ)
      (CB DENSE DON MODT SCR PT FREE DESC : ℕ) (a : Sr2h2rTabAd),
      (∀ μ'' : ℕ → ℤ, (∀ x, (x < FREE ∨ FREE + sr2h2qSz G pc a ≤ x) → μ'' x = μ' x) →
        Sr2h2rCtxAt E μ'' CB DENSE DON MODT SCR nPools POOL_IN ∧ Sr2h2rTabAt G pc μ'' PT a) →
      Sr2h2rInSp E CB DENSE DON SCR nPools G pc PT a E.lim →
      0 < (G.pcs pc).cols.length →
      FREE + sr2h2qSz G pc a ≤ SCR → SCR ≤ E.lim.space →
      DESC + srRootDebitFixedDescStride ≤ FREE → MODT + (E.w + 1) * 2 ^ E.w ≤ FREE →
      DESC + srRootDebitFixedDescStride ≤ MODT →
      Meets E.lim Prog iM (d + 2) [(CB : ℤ), (PT : ℤ), (FREE : ℤ), (DESC : ℤ)] μ'
        (sr2h2qT G pc a) (sr2h2qMatPost p G (fun _ => a) POOL_IN MODT SCR pc FREE DESC μ'))
    {CB : ℕ} (hCB : CB = E.PLAN_SCR + E.x.n * E.x.n + E.x.n * E.x.n + (E.w + 1) * E.x.q)
    {μA μc μs : ℕ → ℤ} (r' : ℤ) (hA : Sr2h2qAOut E μ μA)
    (hCO : Sr2h2qCoreOut rg Mb need_IP N0c (aBnd [E.x.n, E.x.q, E.x.K])
      (sr2plBudget CQ kQ eQ E.x.n) E d nPools POOL_IN (CB + 17) p μA μc)
    (hW : sr2h2qCBW E.ctx.TALLY_CTX CB nPools POOL_IN E.x.n E.x.q E.w E.PLAN_SCR
      ((E.PLAN_SCR + E.x.n * E.x.n + E.x.n * E.x.n : ℕ) : ℤ)
      (μc (((CB + 17 : ℕ) : ℤ) + 4).toNat) μc μs) :
    Ends E.lim Prog (d + 1)
      (sr2h2qLoop iM ;; .call iF [M (v 0 +' k 3), M (v 0 +' k 6) -' M (v 0 +' k 3), k 0] 10 ;;
        .store (M (v 0 +' k 6)) (v 11) ;; .set 0 (M (v 9)))
      ⟨frame [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (E.x.n : ℤ), (E.x.q : ℤ),
        (E.w : ℤ), (E.PLAN_SCR : ℤ), ((E.PLAN_SCR + E.x.n * E.x.n + E.x.n * E.x.n : ℕ) : ℤ),
        (CB : ℤ), ((CB + 17 : ℕ) : ℤ), r',
        μc (((CB + 17 : ℕ) : ℤ) + 1).toNat, μc (((CB + 17 : ℕ) : ℤ) + 2).toNat,
        μc (((CB + 17 : ℕ) : ℤ) + 3).toNat, μc (((CB + 17 : ℕ) : ℤ) + 4).toNat,
        (E.ctx.RDESC_BASE : ℤ)], μs⟩
      (sr2h2qTC E (sr2plBudget CQ kQ eQ E.x.n + 50 * (E.x.n * E.x.n) + 10))
      (fun σ' => Sr2h2qPlanPost rg (fun S orig => S.OK2 orig) Mb need_IP N0c needC E d nPools
        POOL_IN p μ (σ'.loc 0) σ'.mem) := by
  obtain ⟨S, orig, Ab, FREE0, PEND, PTS, PT, ta, hOK2, hsub, hPOOL, hb0, hb1, hb2, hb3, hb4, hP1,
    hP2, hPTv, hsz, hPA, hAB, hfrc, htabs, htabin, hbdesc, hrowq, hbinOk, hnO, hnP, hpcOK,
    hwords, hTs⟩ := hCO
  obtain ⟨hNw, hNc, hNd⟩ := sr2h2q_need_facts hOk
  have hlay := hOk.hcsrLay
  have hstd : Std E.lim := ⟨hOk.hneed.space, by
    have := hOk.hl7; have := hOk.hl6; have := hOk.hl5; have := hOk.hl4; have := hOk.hl3
    have := hOk.hl2; have := hOk.hl1; have := hOk.hneed.space; omega⟩
  have hsw := hstd.space_le
  have hq := hOk.hq
  have hl7 := hOk.hl7
  have hl6 := hOk.hl6
  have hl5 := hOk.hl5
  have hl4 := hOk.hl4
  have hl3 := hOk.hl3
  have hl2 := hOk.hl2
  have hl1 := hOk.hl1
  have hTL : sr2hbTallyLo E = E.ctx.RAW_OUT - 3 * (E.x.n * E.x.n * 2 ^ E.B) := rfl
  have hw1 : E.w + 1 ≤ E.x.q := by rw [hq]; exact Nat.lt_two_pow_self
  have hwq : (E.w + 1) * E.x.q ≤ E.x.q * E.x.q := Nat.mul_le_mul_right _ hw1
  have hq' : (E.w + 1) * 2 ^ E.w = (E.w + 1) * E.x.q := by rw [hq]
  have h96 : 96 * (S.geo2 orig S.Fr.ξ).nPc ≤ 96 * (E.x.n * E.x.n) := Nat.mul_le_mul_left _ hnP
  have hTCPS : E.ctx.TALLY_CTX + 32 ≤ E.PLAN_SCR := by omega
  have hAUX : Ab.AUX_END ≤ E.lim.space := by omega
  -- the loaded words
  have e1 : μc (((CB + 17 : ℕ) : ℤ) + 1).toNat = ((S.geo2 orig S.Fr.ξ).nPc : ℤ) := by
    rw [show (((CB + 17 : ℕ) : ℤ) + 1).toNat = CB + 17 + 1 by omega]; exact hb1
  have e2 : μc (((CB + 17 : ℕ) : ℤ) + 2).toNat = (PTS : ℤ) := by
    rw [show (((CB + 17 : ℕ) : ℤ) + 2).toNat = CB + 17 + 2 by omega]; exact hb2
  have e3 : μc (((CB + 17 : ℕ) : ℤ) + 3).toNat = (FREE0 : ℤ) := by
    rw [show (((CB + 17 : ℕ) : ℤ) + 3).toNat = CB + 17 + 3 by omega]; exact hb3
  have e4 : μc (((CB + 17 : ℕ) : ℤ) + 4).toNat = (Ab.AUX_END : ℤ) := by
    rw [show (((CB + 17 : ℕ) : ℤ) + 4).toNat = CB + 17 + 4 by omega]; exact hb4
  rw [e1, e2, e3, e4]
  rw [e4] at hW
  have hfrW := hW.1
  -- memories below `CB`
  have hcA : ∀ a, (a < E.ctx.TALLY_CTX + 32 ∨ (E.PLAN_SCR ≤ a ∧ a < CB)) → μc a = μA a :=
    fun a ha => hfrc a (by omega) (by omega)
  have hstat : ∀ a, a < E.ctx.TALLY_CTX + 32 → μ a = E.μ2 a := fun a ha =>
    hpre.2.2.2.1 a ((hOk.hstat a).2 ha)
  have hstatA : ∀ a, a < E.ctx.TALLY_CTX + 32 → μA a = E.μ2 a := fun a ha => by
    rw [hA.hfr a (Or.inl (by omega))]; exact hstat a ha
  have hld : sr2h2qLd E μc := sr2h2q_ld_of hOk fun a ha => by
    rw [hcA a (Or.inl ha)]; exact hstatA a ha
  have hstatS : ∀ a, a < E.ctx.TALLY_CTX + 32 → μs a = E.μ2 a := fun a ha => by
    rw [hfrW a (Or.inl (by omega)), hcA a (Or.inl ha)]; exact hstatA a ha
  -- the context block and the tables for memories the loop keeps
  have hCtx : ∀ μ' : ℕ → ℤ, (∀ x, (x < FREE0 ∨ PEND ≤ x) →
      (x < E.ctx.RDESC_BASE ∨ E.ctx.RDESC_BASE + 96 * (S.geo2 orig S.Fr.ξ).nPc ≤ x) →
        μ' x = μs x) →
      Sr2h2rCtxAt E μ' CB E.PLAN_SCR (E.PLAN_SCR + E.x.n * E.x.n)
        (E.PLAN_SCR + E.x.n * E.x.n + E.x.n * E.x.n) Ab.AUX_END nPools POOL_IN :=
    fun μ' hag => sr2h2q_ctxAt_of hOk hCB hA hstat hW hld hcA
      fun a ha => hag a (Or.inl (by omega)) (by omega)
  have hTab : ∀ μ' : ℕ → ℤ, (∀ x, (x < FREE0 ∨ PEND ≤ x) →
      (x < E.ctx.RDESC_BASE ∨ E.ctx.RDESC_BASE + 96 * (S.geo2 orig S.Fr.ξ).nPc ≤ x) →
        μ' x = μs x) →
      ∀ pc, Sr2h2rTabAt (S.geo2 orig S.Fr.ξ) pc μ' (PT pc) (ta pc) := by
    intro μ' hag
    refine (htabs μ' ⟨fun a ha => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_,
      fun a h1 h2 => ?_⟩).2
    · rw [hag a (Or.inl (by omega)) (Or.inl (by omega)), hfrW a (Or.inl (by omega))]
    · rw [hag a (Or.inl (by omega)) (Or.inl (by omega)), hfrW a (Or.inl (by omega))]
    · rw [hag a (Or.inl (by omega)) (Or.inr (by omega)), hfrW a (Or.inr (by omega))]
    · rw [hag a (Or.inr (by omega)) (Or.inr (by omega)), hfrW a (Or.inr (by omega))]
  have hpools := sr2h2q_pools_word hOk hstd hpre.2.2.1
  have hInSp : ∀ pc, Sr2h2rInSp E CB E.PLAN_SCR (E.PLAN_SCR + E.x.n * E.x.n) Ab.AUX_END nPools
      (S.geo2 orig S.Fr.ξ) pc (PT pc) (ta pc) E.lim :=
    fun pc => ⟨by omega, by omega, by omega, by omega, htabin pc, hpools⟩
  have hPT : ∀ pc : Fin (S.geo2 orig S.Fr.ξ).nPc, μs (PTS + pc.val) = (PT pc : ℤ) := fun pc => by
    rw [hfrW _ (Or.inr (by omega))]; exact hPTv pc
  refine (sr2h2q_bodyC_run hOk p (S.geo2 orig S.Fr.ξ) ta hF POOL_IN CB E.PLAN_SCR
    (E.PLAN_SCR + E.x.n * E.x.n) (E.PLAN_SCR + E.x.n * E.x.n + E.x.n * E.x.n) Ab.AUX_END FREE0
    PEND PTS (CB + 17) PT μs (nPools : ℤ) (POOL_IN : ℤ) (E.x.n : ℤ) (E.x.q : ℤ) (E.w : ℤ)
    (E.PLAN_SCR : ℤ) ((E.PLAN_SCR + E.x.n * E.x.n + E.x.n * E.x.n : ℕ) : ℤ) r'
    (Ab.AUX_END : ℤ)
    (fun μ0 pc FREE DESC hst hIn hs1 hs2 hs3 hs4 => hMat _ pc μ0 CB E.PLAN_SCR
      (E.PLAN_SCR + E.x.n * E.x.n) (E.PLAN_SCR + E.x.n * E.x.n + E.x.n * E.x.n) Ab.AUX_END
      (PT pc) FREE DESC (ta pc) hst hIn (hpcOK pc).hJ_pos hs1 hAUX hs2 hs3 hs4)
    hCtx hTab hInSp hPT hP2 (by omega) hsz hPA (by omega) (by omega) hAUX hstd (by omega)
    hstatS (by omega) (by omega) (by omega)).mono ?_ ?_
  · unfold sr2h2qTC
    rw [sr2h2q_loopT_le]
    omega
  rintro σ' ⟨F, pas, μL, hLInv, hFL, hzero, hnp, hres⟩
  have hFP : F ≤ PEND := by
    have := hLInv.2.1
    rw [sr2h2q_szN_sum] at this
    omega
  have hpw : ((2 ^ (E.w + 3) + E.x.n * E.x.n * E.x.n + 1 : ℕ) : ℤ) ≤ E.lim.word := by
    have h8 : 2 ^ (E.w + 3) = 8 * E.x.q := by rw [hq, pow_add]; ring
    rw [h8]
    push_cast at hNw ⊢
    omega
  exact sr2h2q_post_of hOk hpre S orig rfl Ab FREE0 PEND ta (CB + 17) CB
    (E.PLAN_SCR + E.x.n * E.x.n + E.x.n * E.x.n) F pas μc μs μL σ'.mem (σ'.loc 0) hOK2 hsub
    hPOOL (by rw [hres, hfrW _ (Or.inr le_rfl), hb0]) (by omega) (by omega) le_rfl (by omega)
    (by omega) hPA
    (fun a ha => by rw [hfrc a (by omega) (by omega), hA.hfr a (Or.inl (by omega))])
    (fun μ' h => (htabs μ' h).1) hbdesc hrowq hbinOk hnO hnP hpcOK hwords hfrW hLInv hFP hFL
    hzero hnp (by omega) hpw
    (sr2h2q_hC_of hneedC (by push_cast at hNw ⊢; omega) (by omega) hsw (by omega))

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub redesign planner RAM: the run of the planner body (`ModSr2Hub2PlanQBodyDone`)

Prefix `sr2h2q`.
The phase times add up by `sr2h2q_time_sum`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The run of the planner body.** -/
theorem sr2h2q_body_ends_done : stub_pi% @sr2h2q_body_ends.stmt := by
  intro rg Mb need_IP N0c needC Prog iF iD iDo iMo iC iM hF hD hDo hMo N0 CQ kQ eQ coreNeed aBnd
    sC kC hneedC E hOk d nPools POOL_IN p μ hpre hd hCore hMat
  obtain ⟨hNw, hNc, hNd⟩ := sr2h2q_need_facts hOk
  have hword2 : ((2 * E.x.q : ℕ) : ℤ) ≤ E.lim.word := by
    have h := hNw; push_cast at h ⊢; omega
  have hcw : ((coreNeed [E.x.n, E.x.q, E.x.K]).word : ℤ) ≤ E.lim.word := by
    have h := hNw; push_cast at h ⊢; omega
  have hlay := hOk.hcsrLay
  have hstd : Std E.lim := ⟨hOk.hneed.space, by
    have := hOk.hl7; have := hOk.hl6; have := hOk.hl5; have := hOk.hl4; have := hOk.hl3
    have := hOk.hl2; have := hOk.hl1; have := hOk.hneed.space; omega⟩
  have hsw := hstd.space_le
  have hq := hOk.hq
  have hl7 := hOk.hl7
  have hl6 := hOk.hl6
  have hl5 := hOk.hl5
  have hl4 := hOk.hl4
  have hl3 := hOk.hl3
  have hl2 := hOk.hl2
  have hl1 := hOk.hl1
  have hTL : sr2hbTallyLo E = E.ctx.RAW_OUT - 3 * (E.x.n * E.x.n * 2 ^ E.B) := rfl
  have hw1 : E.w + 1 ≤ E.x.q := by rw [hq]; exact Nat.lt_two_pow_self
  have hwq : (E.w + 1) * E.x.q ≤ E.x.q * E.x.q := Nat.mul_le_mul_right _ hw1
  have hTCPS : E.ctx.TALLY_CTX + 32 ≤ E.PLAN_SCR := by omega
  have hstat : ∀ a, a < E.ctx.TALLY_CTX + 32 → μ a = E.μ2 a := fun a ha =>
    hpre.2.2.2.1 a ((hOk.hstat a).2 ha)
  have hnL : E.csr.lOff (E.x.n * E.x.n) ≤ E.x.n * E.x.n * E.x.q := by
    have := sr2h2q_lOff_le E.csr (E.x.n * E.x.n) le_rfl
    rwa [← hq] at this
  have hX : E.ctx.NPIECES_CELL - E.ctx.RAW_OUT = 4 * (E.x.n * E.x.n * 2 ^ E.B) := by omega
  have hTS := sr2h2q_time_sum (E := E) CQ kQ eQ hq hnL le_rfl hX
  have e2 : ((E.x.n * E.x.n : ℕ) : ℤ) = (E.x.n : ℤ) * E.x.n := by push_cast; ring
  have hnn : E.x.n * E.x.n ≤ E.lim.space := by omega
  have hn : |(E.x.n : ℤ) * E.x.n| ≤ E.lim.word := by
    rw [abs_le, ← e2]; constructor <;> omega
  have hPS : |(E.PLAN_SCR : ℤ) + E.x.n * E.x.n| ≤ E.lim.word := by
    rw [abs_le, ← e2]; constructor <;> omega
  unfold sr2h2qMain
  refine sr2h2q_bodyA hOk hF hD hDo hMo hstat (by omega) hstd hword2
    (by omega) _ _ _ (by omega) fun r μA hA => ?_
  have hpreA : Sr2PlanCallPre E d nPools POOL_IN p μA := by
    refine ⟨hpre.1, hpre.2.1, hpre.2.2.1, fun a ha => ?_, fun u hu => ?_, hpre.2.2.2.2.2.1,
      hpre.2.2.2.2.2.2⟩
    · have := (hOk.hstat a).1 ha
      rw [hA.hfr a (Or.inl (by omega))]; exact hpre.2.2.2.1 a ha
    · have hno := hpre.2.2.2.2.2.2 (POOL_IN + u) ⟨by omega, by omega⟩
      have hlt : POOL_IN + u < sr2hbTallyLo E := by
        by_contra h
        exact hno ((hOk.hout _).2 (by omega))
      rw [hA.hfr _ (Or.inl (by omega))]; exact hpre.2.2.2.2.1 u hu
  have hcN : (coreNeed [E.x.n, E.x.q, E.x.K]).Ok E.lim
      (E.PLAN_SCR + E.x.n * E.x.n + E.x.n * E.x.n + (E.w + 1) * E.x.q + 17) (d + 2) :=
    ⟨hcw, by omega, hsw, by omega⟩
  refine sr2h2q_bodyB (CB := E.PLAN_SCR + E.x.n * E.x.n + E.x.n * E.x.n + (E.w + 1) * E.x.q)
    hstd (hCore _ μA hpreA (by omega) hcN) (fun μc hCO => ?_) (by omega) (by omega) (by omega)
    (fun μc hCO => ?_) hn hPS _ _ _ (by omega) fun r' μc μs hCO hW => ?_
  · obtain ⟨S, orig, Ab, FREE0, PEND, PTS, PT, ta, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hfrc, -⟩ := hCO
    exact sr2h2q_ld_of hOk fun a ha => by
      rw [hfrc a (by omega) (by omega), hA.hfr a (Or.inl (by omega))]; exact hstat a ha
  · obtain ⟨S, orig, Ab, FREE0, PEND, PTS, PT, ta, -, -, -, -, -, -, -, -, hP1, hP2, -, hsz, hPA,
      hAB, -⟩ := hCO
    omega
  · exact (sr2h2q_bodyC hF hneedC hOk hpre hd hMat rfl r' hA hCO hW).mono (by omega)
      fun _ h => h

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
# Hub planner core, stage G RAM, pass P: the point loop (`ModSr2Hub2PlanQCoreGRPA`)

Prefix `sr2h2qcgrp`. The loop of pass P on abstract tables. Locals: `9 RF`, `14 BIN`, `15 PCL`,
`17 PH`, `18 nOut`, `19 nIn`, `21 N`, `26 RF + N`, `27 RF + 2N`; counters `22` (point), `25`
(subtraction); scratch `23` (remainder), `24` (quotient). For every point `p < N`:

```
x23 := BIN[p];  x24 := 0
for x25 < nOut: if x23 < nIn then skip else (x23 := x23 − nIn; x24 := x24 + 1)
M[RF + p] := x24;  M[RF + N + p] := x23;  M[RF + 2N + p] := PH[PCL[p]]
```
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Code -/

/-- One subtraction step. -/
def sr2h2qcgrpStep : Stmt :=
  .ite (v 23 <' v 19) .skip (.set 23 (v 23 -' v 19) ;; .set 24 (v 24 +' k 1))

/-- One point. -/
def sr2h2qcgrpRow : Stmt :=
  .set 23 (M (v 14 +' v 22)) ;; (.set 24 (k 0) ;; (Stmt.for 25 (v 18) sr2h2qcgrpStep ;;
    (.store (v 9 +' v 22) (v 24) ;; (.store (v 26 +' v 22) (v 23) ;;
      .store (v 27 +' v 22) (M (v 17 +' M (v 15 +' v 22)))))))

/-- All points. -/
def sr2h2qcgrpRows : Stmt := Stmt.for 22 (v 21) sr2h2qcgrpRow

/-! ## 2. Arithmetic of repeated subtraction -/

theorem sr2h2qcgrp_ar1 {x nIn j : ℕ} (_hpos : 0 < nIn) :
    min j (x / nIn) * nIn ≤ x :=
  le_trans (Nat.mul_le_mul_right _ (min_le_right _ _)) (Nat.div_mul_le_self x nIn)

theorem sr2h2qcgrp_ar2 {x nIn j : ℕ} (hpos : 0 < nIn) (h : x - min j (x / nIn) * nIn < nIn) :
    min (j + 1) (x / nIn) = min j (x / nIn) := by
  have h1 := sr2h2qcgrp_ar1 (x := x) (j := j) hpos
  have h2 : x / nIn ≤ min j (x / nIn) := by
    rw [Nat.div_le_iff_le_mul_add_pred hpos]
    have : (min j (x / nIn) + 1) * nIn = min j (x / nIn) * nIn + nIn := by ring
    rw [Nat.mul_comm] at this ⊢
    omega
  omega

theorem sr2h2qcgrp_ar3 {x nIn j : ℕ} (hpos : 0 < nIn) (h : ¬ x - min j (x / nIn) * nIn < nIn) :
    min (j + 1) (x / nIn) = min j (x / nIn) + 1 ∧
      x - min (j + 1) (x / nIn) * nIn = x - min j (x / nIn) * nIn - nIn := by
  have h1 := sr2h2qcgrp_ar1 (x := x) (j := j) hpos
  have h3 : min j (x / nIn) + 1 ≤ x / nIn := by
    rw [Nat.le_div_iff_mul_le hpos]
    have : (min j (x / nIn) + 1) * nIn = min j (x / nIn) * nIn + nIn := by ring
    omega
  have e : min (j + 1) (x / nIn) = min j (x / nIn) + 1 := by omega
  refine ⟨e, ?_⟩
  rw [e]
  have : (min j (x / nIn) + 1) * nIn = min j (x / nIn) * nIn + nIn := by ring
  omega

/-! ## 3. The subtraction loop -/

theorem sr2h2qcgrp_inner_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ}
    {x nIn nOut : ℕ} (h23 : loc 23 = x) (h24 : loc 24 = 0) (h19 : loc 19 = nIn)
    (h18 : loc 18 = nOut) (hpos : 0 < nIn) (hx : x < nOut * nIn)
    (hw : ((nOut * nIn : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d (Stmt.for 25 (v 18) sr2h2qcgrpStep) ⟨loc, μ⟩ (20 * nOut + 6) fun σ =>
      σ.mem = μ ∧ σ.loc 23 = ((x % nIn : ℕ) : ℤ) ∧ σ.loc 24 = ((x / nIn : ℕ) : ℤ) ∧
      ∀ y, y ≠ 23 → y ≠ 24 → y ≠ 25 → σ.loc y = loc y := by
  have hq : x / nIn < nOut := (Nat.div_lt_iff_lt_mul hpos).2 hx
  have hnw : nOut ≤ nOut * nIn := Nat.le_mul_of_pos_right _ hpos
  have hnw' : (nOut : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hnw) hw
  refine Ends.for (fun j σ => σ.mem = μ ∧
      σ.loc 23 = ((x - min j (x / nIn) * nIn : ℕ) : ℤ) ∧ σ.loc 24 = ((min j (x / nIn) : ℕ) : ℤ) ∧
      ∀ y, y ≠ 23 → y ≠ 24 → y ≠ 25 → σ.loc y = loc y) nOut 12 ?_ ?_ ?_ ?_ hnw' (by simp only [Expr.cost]; omega)
  · refine ⟨rfl, ?_, ?_, fun y h1 h2 h3 => ?_⟩
    · simp [Function.update_of_ne, h23]
    · simp [Function.update_of_ne, h24]
    · simp [Function.update_of_ne h3]
  · rintro j ⟨l, m⟩ hj hc ⟨hm, hl23, hl24, hly⟩
    dsimp only at hm hl23 hl24 hly hc ⊢
    have hl19 : l 19 = nIn := by rw [hly 19 (by omega) (by omega) (by omega), h19]
    have ha1 := sr2h2qcgrp_ar1 (x := x) (j := j) hpos
    unfold sr2h2qcgrpStep
    refine Ends.iteLast (fun hc' => ?_) (fun hc' => ?_) ⟨trivial, trivial⟩ (by simp [Cond.cost, Expr.cost])
    · have hlt : x - min j (x / nIn) * nIn < nIn := by
        simp only [Cond.Holds, Expr.val, hl23, hl19] at hc'; exact_mod_cast hc'
      have e := sr2h2qcgrp_ar2 hpos hlt
      refine Ends.skip ⟨hc, hm, ?_, ?_, fun y h1 h2 h3 => ?_⟩
      · simp only [Function.update_of_ne (show (23 : ℕ) ≠ 25 by omega), hl23, e]
      · simp only [Function.update_of_ne (show (24 : ℕ) ≠ 25 by omega), hl24, e]
      · rw [Function.update_of_ne h3]; exact hly y h1 h2 h3
    · have hge : ¬ x - min j (x / nIn) * nIn < nIn := by
        simp only [Cond.Holds, Expr.val, hl23, hl19] at hc'; exact_mod_cast hc'
      obtain ⟨e1, e2⟩ := sr2h2qcgrp_ar3 hpos hge
      have hle : min j (x / nIn) + 1 ≤ nOut := by omega
      refine sr_setThen _ ?_ (sr_gv_subN (sr_gv_var hl23) (sr_gv_var hl19) (by omega)
        (le_trans (by exact_mod_cast (show x - min j (x / nIn) * nIn - nIn ≤ nOut * nIn by
          have : x ≤ nOut * nIn := hx.le
          omega)) hw)) (by simp [Expr.cost])
      refine sr_set _ ?_ (sr_gv_addN (a := min j (x / nIn)) (b := 1)
        (sr_gv_var (by rw [Function.update_of_ne (by omega)]; exact hl24))
        (sr_gv_const (c := 1) (by
          have : (1 : ℤ) ≤ nOut := by exact_mod_cast (show 1 ≤ nOut by omega)
          push_cast; linarith))
        (le_trans (by exact_mod_cast hle) hnw')) (by simp [Expr.cost])
      refine ⟨?_, hm, ?_, ?_, fun y h1 h2 h3 => ?_⟩
      · dsimp only; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hc]
      · dsimp only; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self, e2]
      · dsimp only; rw [Function.update_of_ne (by omega), Function.update_self, e1]
      · dsimp only; rw [Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1,
          hly y h1 h2 h3]
  · rintro ⟨l, m⟩ - ⟨hm, hl23, hl24, hly⟩
    have e : min nOut (x / nIn) = x / nIn := min_eq_right hq.le
    refine ⟨hm, ?_, ?_, hly⟩
    · rw [hl23, e, Nat.mod_eq_sub_mul_div, Nat.mul_comm]
    · rw [hl24, e]
  · rintro j ⟨l, m⟩ - - ⟨-, -, -, hly⟩
    have := hly 18 (by omega) (by omega) (by omega)
    dsimp only at this
    exact ⟨trivial, by simp [Expr.val, this, h18]⟩

/-! ## 4. All points -/

/-- The memory after the first `j` points. -/
def Sr2h2qcgrpMem (μ0 : ℕ → ℤ) (RF N nIn : ℕ) (bin ph : ℕ → ℕ) (j : ℕ) (μ : ℕ → ℤ) : Prop :=
  (∀ p < j, μ (RF + p) = ((bin p / nIn : ℕ) : ℤ) ∧ μ (RF + N + p) = ((bin p % nIn : ℕ) : ℤ) ∧
    μ (RF + 2 * N + p) = (ph p : ℤ)) ∧
  ∀ a, a < RF ∨ RF + 3 * N ≤ a → μ a = μ0 a

theorem sr2h2qcgrp_rows_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ}
    {RF BIN PCL PH nOut nIn N : ℕ} {bin cls ph : ℕ → ℕ}
    (h9 : loc 9 = RF) (h14 : loc 14 = BIN) (h15 : loc 15 = PCL) (h17 : loc 17 = PH)
    (h18 : loc 18 = nOut) (h19 : loc 19 = nIn) (h21 : loc 21 = N) (h26 : loc 26 = ((RF + N : ℕ) : ℤ))
    (h27 : loc 27 = ((RF + 2 * N : ℕ) : ℤ)) (hpos : 0 < nIn)
    (hw : ((nOut * nIn : ℕ) : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hsp : RF + 3 * N ≤ lim.space)
    (hT : ∀ p < N, μ (BIN + p) = bin p ∧ μ (PCL + p) = cls p ∧ μ (PH + cls p) = ph p ∧
      BIN + p < RF ∧ PCL + p < RF ∧ PH + cls p < RF ∧ bin p < nOut * nIn) :
    Ends lim P d sr2h2qcgrpRows ⟨loc, μ⟩ (N * (20 * nOut + 50) + 6) fun σ =>
      Sr2h2qcgrpMem μ RF N nIn bin ph N σ.mem ∧ σ.loc 21 = N ∧
        σ.loc 27 = ((RF + 2 * N : ℕ) : ℤ) := by
  have hNw : (N : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show N ≤ lim.space by omega)) hsw
  have hsW : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hsw
  unfold sr2h2qcgrpRows
  refine Ends.for (fun j σ => (∀ y, y ≠ 22 → y ≠ 23 → y ≠ 24 → y ≠ 25 → σ.loc y = loc y) ∧
      Sr2h2qcgrpMem μ RF N nIn bin ph j σ.mem) N (20 * nOut + 40) ?_ ?_ ?_ ?_ hNw
      (by simp [Expr.cost]; ring_nf; omega)
  · refine ⟨fun y h1 _ _ _ => by simp [Function.update_of_ne h1], fun p hp => absurd hp (by omega),
      fun a _ => rfl⟩
  · rintro j ⟨l, m⟩ hj hc ⟨hly, hmem, hout⟩
    dsimp only at hly hmem hout hc ⊢
    have L : ∀ y, y ≠ 22 → y ≠ 23 → y ≠ 24 → y ≠ 25 → l y = loc y := hly
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hT j hj
    have m1 : m (BIN + j) = bin j := by rw [hout _ (Or.inl t4)]; exact t1
    have m2 : m (PCL + j) = cls j := by rw [hout _ (Or.inl t5)]; exact t2
    have m3 : m (PH + cls j) = ph j := by rw [hout _ (Or.inl t6)]; exact t3
    unfold sr2h2qcgrpRow
    refine sr_setThen _ ?_ (sr_gv_load (sr_gv_addN (a := BIN) (b := j)
      (sr_gv_var (by rw [L 14 (by omega) (by omega) (by omega) (by omega), h14]))
      (sr_gv_var hc) (hsW _ (by omega))) (by omega) m1) (by simp [Expr.cost])
    refine sr_setThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (le_trans (by simp) hNw)) (by simp [Expr.cost])
    refine sr_next (20 * nOut + 6) (sr2h2qcgrp_inner_ends (x := bin j)
      (by rw [Function.update_of_ne (by omega), Function.update_self])
      (by simp)
      (by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        L 19 (by omega) (by omega) (by omega) (by omega), h19])
      (by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        L 18 (by omega) (by omega) (by omega) (by omega), h18]) hpos t7 hw) (by simp only [Expr.cost]; omega) ?_
    rintro ⟨l', m'⟩ ⟨hm', h23', h24', hy'⟩
    dsimp only at hm' h23' h24' hy' ⊢
    subst m'
    have L' : ∀ y, y ≠ 22 → y ≠ 23 → y ≠ 24 → y ≠ 25 → l' y = loc y := fun y h1 h2 h3 h4 => by
      rw [hy' y h2 h3 h4, Function.update_of_ne h3, Function.update_of_ne h2, L y h1 h2 h3 h4]
    have h22' : l' 22 = j := by
      rw [hy' 22 (by omega) (by omega) (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hc]
    refine sr_storeThen (RF + j) _ ?_ ⟨sr_gv_addN
      (sr_gv_var (by rw [L' 9 (by omega) (by omega) (by omega) (by omega), h9]))
      (sr_gv_var h22') (hsW _ (by omega)), sr_gv_var h24', by omega⟩ (by simp [Expr.cost])
    refine sr_storeThen (RF + N + j) _ ?_ ⟨sr_gv_addN
      (sr_gv_var (by rw [L' 26 (by omega) (by omega) (by omega) (by omega), h26]))
      (sr_gv_var h22') (hsW _ (by omega)), sr_gv_var h23', by omega⟩ (by simp [Expr.cost])
    have m2' : Function.update (Function.update m (RF + j) ((bin j / nIn : ℕ) : ℤ)) (RF + N + j)
        ((bin j % nIn : ℕ) : ℤ) (PCL + j) = cls j := by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), m2]
    have m3' : Function.update (Function.update m (RF + j) ((bin j / nIn : ℕ) : ℤ)) (RF + N + j)
        ((bin j % nIn : ℕ) : ℤ) (PH + cls j) = ph j := by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), m3]
    refine sr_store (RF + 2 * N + j) _ ?_ ⟨sr_gv_addN
      (sr_gv_var (by rw [L' 27 (by omega) (by omega) (by omega) (by omega), h27]))
      (sr_gv_var h22') (hsW _ (by omega)),
      sr_gv_load (sr_gv_addN (sr_gv_var (by rw [L' 17 (by omega) (by omega) (by omega) (by omega), h17]))
        (sr_gv_load (sr_gv_addN (sr_gv_var (by rw [L' 15 (by omega) (by omega) (by omega) (by omega), h15]))
          (sr_gv_var h22') (hsW _ (by omega))) (by omega) m2') (hsW _ (by omega))) (by omega) m3',
      by omega⟩ (by simp only [Expr.cost]; omega)
    refine ⟨h22', fun y h1 h2 h3 h4 => ?_, fun p hp => ?_, fun a ha => ?_⟩
    · dsimp only; rw [Function.update_of_ne h1]; exact L' y h1 h2 h3 h4
    · dsimp only
      simp only [Function.update_apply]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
      · obtain ⟨e1, e2, e3⟩ := hmem p hp
        refine ⟨?_, ?_, ?_⟩
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact e1
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact e2
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact e3
      · refine ⟨?_, ?_, ?_⟩
        · rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
        · rw [if_neg (by omega), if_pos rfl]
        · rw [if_pos rfl]
    · dsimp only
      simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact hout a ha
  · rintro ⟨l, m⟩ - ⟨hly, hm⟩
    exact ⟨hm, by rw [hly 21 (by omega) (by omega) (by omega) (by omega), h21],
      by rw [hly 27 (by omega) (by omega) (by omega) (by omega), h27]⟩
  · rintro j ⟨l, m⟩ - - ⟨hly, -⟩
    have := hly 21 (by omega) (by omega) (by omega) (by omega)
    dsimp only at this
    exact ⟨trivial, by simp [Expr.val, this, h21]⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2h2qcf`. Stage F (`sr2h2qc_F`, the piece tables of `geo2`) is split into
* `sr2h2qcf_ram`: the RAM stage. Its contract `Sr2h2qcfSpecR` is `Sr2h2qcSpecF` without the
  materializer-time clause `Σ sr2h2qT ≤ T` (post `Sr2h2qcfTabsAt`).
* `sr2h2qcf_time`: the materializer time as math. `sr2h2qT` depends on the table addresses only
  through `incOff R`, and every table fixes that value (`sr2h2qcf_incOff_eq`): it is the
  incidence count `sr2h2qcfNInc`. So the time is the address-free `sr2h2qcfT`. Its sum over the
  pieces of a selection with the merged rule is at most `sr2plBudget C k srCeilExp2Q n`.

The time cannot be bounded at `27/10`: tail pieces have `R·I ≈ R·n/2`, which is the order of the
direct-tail cost. Only the local-steps clause (`Sr2hrb2Loc`, `sr2h2f_loc_done`) bounds it, by
`polylog · n^{bill + δ₂}` with `bill + δ₂ < srCeilExp2Q`. That clause bounds every term of
`sr2h2rPcT` (`R·J`, `R·I`, `J·I`, `R`, `J`, `I`, `n`) through `locSteps`, except the incidence
count. **Incidences:** `sr2h2rIncM` keeps only the layers with a nonempty donor cell (approved by main
and the RTab owner, 2026-12-23). So `nInc ≤ pcNPre` (`sr2h2qcf_nInc_le`), and `pcNPre` is part
of `locSteps`. A second note for the
prover: `Sr2hrb2Loc` is stated at an address record `Ad`. `locSteps` does not depend on it, but
the proof still needs an inhabitant of `Sr2hp2Addr`, or a Loc that holds for every `Ad`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The incidence count and the address-free materializer time -/

/-- The incidence count of piece `pc`: `Σ_{r'} |sr2h2rIncM pc r'|`. -/
def sr2h2qcfNInc {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc) : ℕ :=
  ∑ r' : Fin (G.pcs pc).rows.length, Multiset.card (G.sr2h2rIncM pc r')

/-- The materializer time of piece `pc` (address-free). -/
def sr2h2qcfT {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc) : ℕ :=
  sr2h2rPcT (sr2h2qcfNInc G pc) (G.pcs pc).rows.length (G.pcs pc).cols.length
    (G.pcs pc).slab.length E.x.n

/-- **Every table fixes `incOff R`**: it is the incidence count. -/
theorem sr2h2qcf_incOff_eq {E : Sr2PlanEnv} {nPools : ℕ} {G : Sr2hp2Geo E nPools}
    {pc : Fin G.nPc} {μ : ℕ → ℤ} {PT : ℕ} {a : Sr2h2rTabAd} (h : Sr2h2rTabAt G pc μ PT a) :
    a.incOff (G.pcs pc).rows.length = sr2h2qcfNInc G pc := by
  set R := (G.pcs pc).rows.length with hR
  let f : ℕ → ℕ := fun r => if hr : r < R then Multiset.card (G.sr2h2rIncM pc ⟨r, hr⟩) else 0
  have hd : ∀ r (hr : r < R), Multiset.card (G.sr2h2rIncM pc ⟨r, hr⟩) =
      a.incOff (r + 1) - a.incOff r := by
    intro r hr
    have := congrArg Multiset.card (h.hinc ⟨r, hr⟩)
    rw [← this, Multiset.coe_card, List.length_map, List.length_range]
  have hsum : sr2h2qcfNInc G pc = ∑ r ∈ Finset.range R, f r := by
    unfold sr2h2qcfNInc
    rw [← Fin.sum_univ_eq_sum_range f R]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr : r.val < R := r.isLt
    simp only [f, hr, dite_true]
  have key : ∀ m ≤ R, a.incOff m = ∑ r ∈ Finset.range m, f r := by
    intro m
    induction m with
    | zero => intro _; simp [h.hinc0]
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have hmR : m < R := by omega
      have hf : f m = a.incOff (m + 1) - a.incOff m := by
        simp only [f, hmR, dite_true]; exact hd m hmR
      have := h.hincMono m hmR
      omega
  rw [hsum]
  exact key R le_rfl

theorem sr2h2qcf_T_eq {E : Sr2PlanEnv} {nPools : ℕ} {G : Sr2hp2Geo E nPools}
    {pc : Fin G.nPc} {μ : ℕ → ℤ} {PT : ℕ} {a : Sr2h2rTabAd} (h : Sr2h2rTabAt G pc μ PT a) :
    sr2h2qT G pc a = sr2h2qcfT G pc := by
  unfold sr2h2qT sr2h2qcfT
  rw [sr2h2qcf_incOff_eq h]

theorem sr2h2qcf_filter_len_le {α : Type*} (l : List α) (g : α → ℕ) (q : α → Bool)
    (hq : ∀ x ∈ l, q x = true → 1 ≤ g x) : (l.filter q).length ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons y t ih =>
    have ht := ih fun x hx => hq x (List.mem_cons_of_mem _ hx)
    rcases h : q y with _ | _
    · rw [List.filter_cons_of_neg (by simp [h])]
      simp only [List.map_cons, List.sum_cons]
      omega
    · rw [List.filter_cons_of_pos h]
      have := hq y List.mem_cons_self h
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

/-- **The incidence count is at most the installed donor records** (`sr2h2rIncM` keeps only the
layers with a nonempty donor cell). -/
theorem sr2h2qcf_nInc_le {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc) :
    sr2h2qcfNInc G pc ≤ G.pcNPre pc := by
  unfold sr2h2qcfNInc Sr2hp2Geo.pcNPre
  refine Finset.sum_le_sum fun r' _ => ?_
  unfold Sr2hp2Geo.sr2h2rIncM
  rw [Sr2hp2Geo.sr2h2r_univ_bind, Multiset.card_sum]
  refine Finset.sum_le_sum fun j' _ => ?_
  rw [Multiset.card_map, Multiset.coe_card]
  refine sr2h2qcf_filter_len_le _ _ _ fun x _ hx => ?_
  rw [decide_eq_true_iff] at hx
  exact Finset.card_pos.2 hx

/-! ## 2. The RAM contract -/

/-- Region F without the time clause. -/
def Sr2h2qcfTabsAt {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (Tb : Sr2h2qcTabD G)
    (S R : ℕ) (μ : ℕ → ℤ) : Prop :=
  μ S = (G.nPc : ℤ) ∧ μ (S + 1) = (Tb.PTS : ℤ) ∧ μ (S + 2) = (Tb.FREE0 : ℤ) ∧
    μ (S + 3) = (Tb.PEND : ℤ) ∧
    S + 4 ≤ Tb.PTS ∧ Tb.PTS + G.nPc ≤ Tb.FREE0 ∧
    (∀ k : Fin G.nPc, μ (Tb.PTS + k.val) = (Tb.PT k : ℤ)) ∧
    (∀ μ' : ℕ → ℤ, (∀ a, S ≤ a → a < Tb.FREE0 → μ' a = μ a) →
      ∀ k, Sr2h2rTabAt G k μ' (Tb.PT k) (Tb.ta k)) ∧
    (∀ k, Sr2h2rTabIn G k (Tb.PT k) (Tb.ta k) Tb.FREE0) ∧
    Tb.FREE0 + ∑ k, sr2h2qSz G k (Tb.ta k) ≤ Tb.PEND ∧ Tb.PEND ≤ R

/-- With the time clause in the address-free form, the region F facts. -/
theorem sr2h2qcf_tabsAt {E : Sr2PlanEnv} {nPools : ℕ} {G : Sr2hp2Geo E nPools}
    {Tb : Sr2h2qcTabD G} {S R T : ℕ} {μ : ℕ → ℤ} (h : Sr2h2qcfTabsAt G Tb S R μ)
    (hT : ∑ k, sr2h2qcfT G k ≤ T) : Sr2h2qcTabsAt G Tb S R T μ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_⟩
  have hk := h8 μ fun _ _ _ => rfl
  calc ∑ k, sr2h2qT G k (Tb.ta k) = ∑ k, sr2h2qcfT G k :=
        Finset.sum_congr rfl fun k _ => sr2h2qcf_T_eq (hk k)
    _ ≤ T := hT

/-- **The RAM contract of stage F**: `Sr2h2qcSpecF` without the time clause. -/
def Sr2h2qcfSpecR (M : ℕ) : Sr2h2qcSpec := fun Prog i E d nPools POOL_IN BASE p μ0 T ext nd =>
  ∀ (μ : ℕ → ℤ) (RA RB RC RD RE : ℕ) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A)
    (Fr : Sr2hpxFr E A.nSub) (ξ : ℕ → ZMod (2 ^ E.w)),
    Sr2h2qcCtxE M E p BASE μ0 μ RA RB RC RD RE A φ Fr ξ → nd.Ok E.lim RE (d + 3) →
    Meets E.lim Prog i (d + 3) (sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC, RD, RE]) μ T
      fun r μ' =>
      ∃ RF : ℕ, Sr2h2qcRet RE ext μ r μ' RF ∧
        ∃ Tb : Sr2h2qcTabD ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ),
          Sr2h2qcfTabsAt ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ) Tb RE RF μ'

set_option linter.unusedVariables false in
/-- **Stub: the RAM stage F.** It enumerates the canonical merged pieces `sr2hp2cKeys`
(rectangles from the edge table of region D, child parameters `sr2hpcPar (sig τ)` from its class
table, phases from region E) and writes each piece table (header 17 words, `incOff 0 = 0`). -/
def sr2h2qcf_ram.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcLibF (Sr2h2qcfSpecR M)) :
    Prop := True

/-- **The materializer time** of the canonical merged pieces of a selection with the merged
rule, through the local-steps clause (proved in `ModSr2Hub2PlanQCoreFTime`). -/
def Sr2h2qcfTime : Prop := ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ N1 C k : ℕ,
    ∀ (N0 : ℕ) (planNeed : List ℕ → Need) (E : Sr2PlanEnv), N1 ≤ N0 →
    Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E →
    ∀ (nPools : ℕ) (p : ℕ → Fin nPools) (S : Sr2hpySel E sr2hrdD.rg M)
      (orig : Fin S.nSub → Fin nPools), S.OK2 orig → (∀ j : Fin E.x.n, p j.val = orig (S.sub j)) →
      ∑ pc, sr2h2qcfT (S.geo2 orig S.Fr.ξ) pc ≤ sr2plBudget C k srCeilExp2Q E.x.n

end APSPResearch.Modular.SharedRows

end
end

import Lists

/-! Controls for the metric TSP statement (Big O Speedrun). Not trusted: they show that `Bound` means what the board says.
1. `hasRatio_mono`, `bound_mono`: a smaller saving is a weaker claim.
2. `hasRatio_iff_cheapest`: "at most `r` times each tour" says "at most `r` times a cheapest tour".
3. `not_hasRatio`, `not_bound`: no ratio below 1, so no saving above 1/2. The statement is not true for each number.
4. `encodeNats_injective`: two different lists of numbers have different texts, so the machine can read the whole instance.
5. `natural_costs`: rational costs become natural numbers by one common factor.
6. `three_cities`: an example of a complete algorithm in our machine model. On 3 cities, the machine that always writes `0, 1, 2` is
   optimal. So the machine, the texts, the random bits and the finite alphabets fit together.
No machine for all `n` is built here. Bounds for all `n`, such as 3/2, need the proof of an author. -/
namespace BigOSpeedrun.MetricTSP.Validation

open Turing Computability BigOSpeedrun.MetricTSP.Tools

theorem hasRatio_mono {r r' : ℚ} (h : r ≤ r') : HasRatio r → HasRatio r' := by
  rintro ⟨a, b, tour, M, hM, H⟩
  exact ⟨a, b, tour, M, hM, fun I τ => (H I τ).trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))⟩

theorem bound_mono {s s' : ℚ} (h : s' ≤ s) : Bound s → Bound s' :=
  hasRatio_mono (by linarith)

theorem bound_iff (s : ℚ) : Bound s ↔ HasRatio (3 / 2 - s) := by
  simp [Bound]

theorem exists_cheapest (I : Instance) : ∃ σ, ∀ τ, I.cost σ ≤ I.cost τ :=
  Finite.exists_min I.cost

/-- For one instance and `r ≥ 0`: a number is at most `r` times each tour when it is at most `r` times a cheapest one. -/
theorem hasRatio_iff_cheapest (I : Instance) (x r : ℚ) (hr : 0 ≤ r) (σ : Equiv.Perm (Fin I.n)) (hσ : ∀ τ, I.cost σ ≤ I.cost τ) :
    (∀ τ, x ≤ r * (I.cost τ : ℚ)) ↔ x ≤ r * (I.cost σ : ℚ) :=
  ⟨fun h => h σ, fun h τ => h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hσ τ) hr)⟩

/-- Three cities with all costs 1. -/
def unit3 : Instance where
  n := 3
  three_le := le_rfl
  c u v := if u = v then 0 else 1
  self u := by simp
  symm u v := by simp [eq_comm]
  triangle := by decide

theorem unit3_cost (σ : Equiv.Perm (Fin 3)) : unit3.cost σ = 3 := by
  revert σ
  show ∀ σ : Equiv.Perm (Fin 3), (∑ i, if σ i = σ (finRotate 3 i) then 0 else 1) = 3
  decide

theorem not_hasRatio {r : ℚ} (h : r < 1) : ¬ HasRatio r := by
  rintro ⟨a, b, tour, M, hM, H⟩
  have := H unit3 (Equiv.refl _)
  have hs : ∀ σ : Equiv.Perm (Fin unit3.n), unit3.cost σ = 3 := unit3_cost
  simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul] at this
  rw [Nat.cast_mul, mul_div_assoc, mul_comm, div_mul_cancel₀ _ (by positivity)] at this
  norm_num at this
  linarith

theorem not_bound {s : ℚ} (h : 1 / 2 < s) : ¬ Bound s :=
  not_hasRatio (by norm_num; linarith)

theorem encodeNats_injective : Function.Injective encodeNats := by
  have key : ∀ (d d' : List Bool) (s s' : List (Option Bool)), d.map some ++ none :: s = d'.map some ++ none :: s' → d = d' ∧ s = s' := by
    intro d
    induction d with
    | nil => intro d' s s' h; cases d' <;> simp_all
    | cons x d ih =>
      intro d' s s' h
      cases d' with
      | nil => simp at h
      | cons y d' =>
        simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at h
        obtain ⟨h1, h2⟩ := ih d' s s' h.2
        exact ⟨by rw [h.1, h1], h2⟩
  intro l
  induction l with
  | nil => intro l' h; cases l' <;> simp_all [encodeNats]
  | cons x l ih =>
    intro l' h
    cases l' with
    | nil => simp [encodeNats] at h
    | cons y l' =>
      simp only [encodeNats, List.flatMap_cons, List.append_assoc, List.singleton_append] at h
      obtain ⟨h1, h2⟩ := key _ _ _ _ h
      have h3 : x = y := by rw [← decode_encodeNat x, h1, decode_encodeNat]
      rw [h3, ih h2]

/-- Rational costs: one factor `D` makes all of them natural numbers, and the three rules stay true. -/
theorem natural_costs {n : ℕ} (c : Fin n → Fin n → ℚ) (h0 : ∀ u v, 0 ≤ c u v) (self : ∀ u, c u u = 0) (symm : ∀ u v, c u v = c v u)
    (triangle : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ (D : ℕ) (c' : Fin n → Fin n → ℕ), 0 < D ∧ (∀ u v, (c' u v : ℚ) = D * c u v) ∧
      (∀ u, c' u u = 0) ∧ (∀ u v, c' u v = c' v u) ∧ ∀ u v w, c' u w ≤ c' u v + c' v w := by
  have key : ∀ u v, ∃ m : ℕ, (m : ℚ) = ((∏ u, ∏ v, (c u v).den : ℕ) : ℚ) * c u v := by
    intro u v
    obtain ⟨k, hk⟩ : (c u v).den ∣ ∏ u, ∏ v, (c u v).den :=
      (Finset.dvd_prod_of_mem (fun v => (c u v).den) (Finset.mem_univ v)).trans
        (Finset.dvd_prod_of_mem (fun u => ∏ v, (c u v).den) (Finset.mem_univ u))
    refine ⟨k * (c u v).num.toNat, ?_⟩
    have hn : ((c u v).num.toNat : ℚ) = (c u v).num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (h0 u v))
    have hd : ((c u v).den : ℚ) * c u v = (c u v).num := by
      rw [mul_comm]; exact Rat.mul_den_eq_num _
    rw [hk]; push_cast; rw [hn, ← hd]; ring
  choose c' hc' using key
  have hD : 0 < ∏ u, ∏ v, (c u v).den := Finset.prod_pos fun u _ => Finset.prod_pos fun v _ => (c u v).den_pos
  refine ⟨_, c', hD, hc', fun u => ?_, fun u v => ?_, fun u v w => ?_⟩
  · have := hc' u u; rw [self, mul_zero] at this; exact_mod_cast this
  · have := hc' u v; rw [symm, ← hc' v u] at this; exact_mod_cast this
  · have : (c' u w : ℚ) ≤ c' u v + c' v w := by
      rw [hc', hc', hc', ← mul_add]
      exact mul_le_mul_of_nonneg_left (triangle u v w) (Nat.cast_nonneg _)
    exact_mod_cast this

/-! ### A complete example: three cities -/

/-- Read the input to its end, then write the text of `0, 1, 2`. -/
def constProgram : TM2.Stmt (fun _ : Unit => Option Bool) Unit Bool :=
  .pop () (fun _ x => x.isSome) <| .branch id (.goto fun _ => ()) <|
    .push () (fun _ => none) <| .push () (fun _ => some true) <| .push () (fun _ => some false) <| .push () (fun _ => none) <|
    .push () (fun _ => some true) <| .push () (fun _ => none) .halt

def constTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Option Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
  m _ := constProgram

theorem text_012 : encodeNats [0, 1, 2] = [none, some true, none, some false, some true, none] := by
  decide

theorem constTM_run (l : List (Option Bool)) (v : Bool) :
    (flip bind constTM.step)^[l.length + 1] (some ⟨some (), v, fun _ => l⟩) =
      some ⟨none, false, fun _ => encodeNats [0, 1, 2]⟩ := by
  have one (l : List (Option Bool)) (v : Bool) : flip bind constTM.step (some ⟨some (), v, fun _ => l⟩) =
      some (TM2.stepAux constProgram v fun _ => l) := rfl
  rw [text_012]
  induction l generalizing v with
  | nil => exact (one _ _).trans (congrArg some (congrArg (TM2.Cfg.mk none false) (funext fun _ => rfl)))
  | cons x l ih =>
    rw [List.length_cons, Function.iterate_succ_apply, one]
    have : TM2.stepAux constProgram v (fun _ => x :: l) = ⟨some (), true, fun _ => l⟩ :=
      congrArg (TM2.Cfg.mk (some ()) true) (funext fun _ => rfl)
    rw [this]
    exact ih true

/-- The machine that always writes `0, 1, 2`. -/
noncomputable def constMachine : TM2ComputableInPolyTime encodeNats encodeNats fun _ => [0, 1, 2] where
  tm := constTM
  inputAlphabet := Equiv.refl (Option Bool)
  outputAlphabet := Equiv.refl (Option Bool)
  time := Polynomial.X + 1
  outputsFun l :=
    { steps := (encodeNats l).length + 1
      steps_le_m := by simp
      evals_in_steps := by
        have h0 : initList constTM ((encodeNats l).map (Equiv.refl (Option Bool)).invFun) = ⟨some (), false, fun _ => encodeNats l⟩ :=
          congrArg (TM2.Cfg.mk (some ()) false) (funext fun _ => List.map_id _)
        have h1 : haltList constTM ((encodeNats [0, 1, 2]).map (Equiv.refl (Option Bool)).invFun) =
            ⟨none, false, fun _ => encodeNats [0, 1, 2]⟩ :=
          congrArg (TM2.Cfg.mk none false) (funext fun _ => List.map_id _)
        exact (congrArg (fun z => (flip bind constTM.step)^[(encodeNats l).length + 1] (some z)) h0).trans
          ((constTM_run _ _).trans (congrArg some h1.symm)) }

theorem three_tours (I : Instance) (h : I.n = 3) : ∀ τ, listCost I [0, 1, 2] = I.cost τ := by
  obtain ⟨n, h3, c, self, symm, triangle⟩ := I
  subst h
  intro τ
  have H : ∀ τ : Equiv.Perm (Fin 3), (τ 0, τ 1, τ 2) ∈
      [((0 : Fin 3), (1 : Fin 3), (2 : Fin 3)), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)] := by decide
  have hc : Instance.cost ⟨3, h3, c, self, symm, triangle⟩ τ = c (τ 0) (τ 1) + c (τ 1) (τ 2) + c (τ 2) (τ 0) := by
    simp only [Instance.cost]
    rw [Fin.sum_univ_three]
    rfl
  have hl : listCost ⟨3, h3, c, self, symm, triangle⟩ [0, 1, 2] = c 0 1 + c 1 2 + c 2 0 := by
    simp [listCost, add_assoc]
  rw [hc, hl]
  have h1 := symm 0 1
  have h2 := symm 1 2
  have h3 := symm 2 0
  have := H τ
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  rcases this with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a, b, c] <;> omega

/-- On the instances with 3 cities, one machine with finite alphabets reads the instance and the random bits, runs in polynomial time and
writes a cheapest tour. The texts and the machine model are those of `HasRatio`. -/
theorem three_cities :
    (∃ M : TM2ComputableInPolyTime
        (fun x : {I : Instance // I.n = 3} × List Bool => x.1.1.text.map Sum.inl ++ x.2.map Sum.inr) encodeNats fun _ => [0, 1, 2],
      ∀ k, Finite (M.tm.Γ k)) ∧
    ∀ I : Instance, I.n = 3 → [0, 1, 2].Perm (List.range I.n) ∧ ∀ τ, listCost I [0, 1, 2] ≤ I.cost τ := by
  constructor
  · obtain ⟨M, hM⟩ := ignoreBits (R := Bool) constMachine fun _ => inferInstanceAs (Finite (Option Bool))
    exact ⟨restrict M (fun x => (x.1.1.numbers, x.2)) (fun _ => rfl) (fun _ => rfl), hM⟩
  · intro I h
    exact ⟨by rw [h]; decide, fun τ => (three_tours I h τ).le⟩

end BigOSpeedrun.MetricTSP.Validation

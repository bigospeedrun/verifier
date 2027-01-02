import Tools

/-! Tools for authors, part 2: algorithms on lists of numbers. Not trusted, and not part of any target.
`listCost` is `tourCost` with `dist` from Mahdi JafariRaviz's statement (github.com/mahdi-jfri/MetricTSPBelow3Over2,
MetricTSP/Comparator/Challenge.lean at 46e728bc, Apache License 2.0; see LICENSE and NOTICE), for our `Instance`. -/
namespace BigOSpeedrun.MetricTSP.Tools

open Turing Computability

/-- The cost of the closed walk through the cities of a list, in the order of the list. -/
def listCost (I : Instance) (l : List ℕ) : ℕ :=
  ((l.zip (l.rotate 1)).map fun p => if h : p.1 < I.n ∧ p.2 < I.n then I.c ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else 0).sum

/-- A list with each of the numbers `0, …, n - 1` once is a tour. -/
theorem exists_tour {n : ℕ} {l : List ℕ} (h : l.Perm (List.range n)) :
    ∃ σ : Equiv.Perm (Fin n), (List.ofFn fun i => (σ i : ℕ)) = l := by
  have hl : l.length = n := by simpa using h.length_eq
  have hlt (i : Fin n) : l[i.val]'(by omega) < n := List.mem_range.mp (h.mem_iff.mp (List.getElem_mem _))
  have hinj : Function.Injective fun i : Fin n => (⟨l[i.val]'(by omega), hlt i⟩ : Fin n) := by
    intro i j hij
    have hn : l.Nodup := h.nodup_iff.mpr List.nodup_range
    exact Fin.ext ((List.Nodup.getElem_inj_iff hn).mp (Fin.mk.inj_iff.mp hij))
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), ?_⟩
  apply List.ext_getElem <;> simp [hl]

theorem finRotate_val {n : ℕ} (i : Fin n) : (finRotate n i : ℕ) = (i + 1) % n := by
  cases n with
  | zero => exact i.elim0
  | succ m => rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

theorem listCost_tour (I : Instance) (σ : Equiv.Perm (Fin I.n)) :
    listCost I (List.ofFn fun i => (σ i : ℕ)) = I.cost σ := by
  have hz : (List.ofFn fun i => (σ i : ℕ)).zip ((List.ofFn fun i => (σ i : ℕ)).rotate 1) =
      List.ofFn fun i => ((σ i : ℕ), (σ (finRotate I.n i) : ℕ)) := by
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      have hj : j < I.n := by simpa using h2
      have hr : finRotate I.n ⟨j, hj⟩ = ⟨(j + 1) % I.n, Nat.mod_lt _ (by omega)⟩ := Fin.ext (finRotate_val _)
      simp only [List.getElem_zip, List.getElem_rotate, List.getElem_ofFn, List.length_ofFn, hr]
  rw [listCost, hz, List.map_ofFn, List.sum_ofFn]
  simp [Instance.cost]

/-- A randomized algorithm on lists of numbers. `g` reads the numbers of the instance and a list of random bits; the input is written as
in Mathlib's encoding of pairs. On each instance and each string of `I.numBits a b` bits it returns each city once. -/
theorem hasRatio_of_lists (r : ℚ) (a b : ℕ) (g : List ℕ × List Bool → List ℕ)
    (M : TM2ComputableInPolyTime (fun x => (encodeNats x.1).map Sum.inl ++ x.2.map Sum.inr) encodeNats g)
    (htour : ∀ (I : Instance) (ω : Fin (I.numBits a b) → Bool), (g (I.numbers, List.ofFn ω)).Perm (List.range I.n))
    (hcost : ∀ (I : Instance) (τ : Equiv.Perm (Fin I.n)),
      (∑ ω : Fin (I.numBits a b) → Bool, (listCost I (g (I.numbers, List.ofFn ω)) : ℚ)) / 2 ^ I.numBits a b ≤ r * I.cost τ) :
    HasRatio r := by
  choose tour ht using fun I ω => exists_tour (htour I ω)
  obtain ⟨M', hM'⟩ := finiteAlphabets (restrict M (eb' := encodeNats) (ea' := Input.text (a := a) (b := b))
    (f' := fun x => List.ofFn fun i => (tour x.1 x.2 i : ℕ)) (fun x => (x.1.numbers, List.ofFn x.2)) (fun _ => rfl)
    (fun x => by rw [ht]))
  refine ⟨a, b, tour, M', hM', fun I τ => ?_⟩
  have := hcost I τ
  simp only [← ht, listCost_tour] at this
  push_cast
  exact this

/-- A deterministic algorithm on lists of numbers. `g` reads the numbers of the instance and returns each city once. -/
theorem hasRatio_of_deterministic (r : ℚ) (g : List ℕ → List ℕ) (M : TM2ComputableInPolyTime encodeNats encodeNats g)
    (htour : ∀ I : Instance, (g I.numbers).Perm (List.range I.n))
    (hcost : ∀ (I : Instance) (τ : Equiv.Perm (Fin I.n)), (listCost I (g I.numbers) : ℚ) ≤ r * I.cost τ) :
    HasRatio r := by
  obtain ⟨M₁, h₁⟩ := finiteAlphabets M
  obtain ⟨M₂, _⟩ := ignoreBits (R := Bool) M₁ h₁
  refine hasRatio_of_lists r 0 0 _ M₂ (fun I _ => htour I) fun I τ => ?_
  refine le_trans (le_of_eq ?_) (hcost I τ)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

end BigOSpeedrun.MetricTSP.Tools

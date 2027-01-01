import Lists

/-! A control for the metric TSP statement: the theorem of Karlin, Klein and Oveis Gharan, as Mahdi JafariRaviz states it in Lean
(github.com/mahdi-jfri/MetricTSPBelow3Over2, MetricTSP/Comparator/Challenge.lean at 46e728bc, Apache License 2.0; see LICENSE and NOTICE),
gives `Bound (1 / 10 ^ 36)`. The definitions `IsMetric`, `dist`, `tourCost`, `optCost` and `instanceList` are copied from that file; in
`optCost`, his `IsTour` is written out. The hypothesis `KKOStatement` is his `ImprovedApproximationStatement`, with `IsTour` and the two
encodings written out. His proof is not used and was not run here. Not trusted, and not part of any target. -/
namespace BigOSpeedrun.MetricTSP.Outside

open Turing Computability BigOSpeedrun.MetricTSP.Tools

def IsMetric {n : ℕ} (c : Fin n → Fin n → ℕ) : Prop :=
  (∀ u v, c u v = c v u) ∧ ∀ u v w, c u w ≤ c u v + c v w

def dist {n : ℕ} (c : Fin n → Fin n → ℕ) (u v : ℕ) : ℕ :=
  if h : u < n ∧ v < n then c ⟨u, h.1⟩ ⟨v, h.2⟩ else 0

def tourCost {n : ℕ} (c : Fin n → Fin n → ℕ) (t : List ℕ) : ℕ :=
  ((t.zip (t.rotate 1)).map fun p => dist c p.1 p.2).sum

noncomputable def optCost {n : ℕ} (c : Fin n → Fin n → ℕ) : ℕ :=
  sInf {x | ∃ t : List ℕ, t.Perm (List.range n) ∧ tourCost c t = x}

def instanceList {n : ℕ} (c : Fin n → Fin n → ℕ) : List ℕ :=
  n :: (List.finRange n).flatMap fun u => (List.finRange n).map fun v => c u v

def KKOStatement : Prop :=
  ∃ ε : ℝ, 1 / 10 ^ 36 < ε ∧ ∃ k : ℕ, ∃ f : List ℕ × List Bool → List ℕ,
    Nonempty (TM2ComputableInPolyTime (fun x => (encodeNats x.1).map Sum.inl ++ x.2.map Sum.inr) encodeNats f) ∧
    ∀ (n : ℕ) (c : Fin n → Fin n → ℕ), IsMetric c →
      (∀ r : Fin (n ^ k) → Bool, (f (instanceList c, List.ofFn r)).Perm (List.range n)) ∧
      (∑ r : Fin (n ^ k) → Bool, (tourCost c (f (instanceList c, List.ofFn r)) : ℝ)) / 2 ^ (n ^ k) ≤ (3 / 2 - ε) * optCost c

theorem bound_of_kko (h : KKOStatement) : Bound (1 / 10 ^ 36) := by
  obtain ⟨ε, hε, k, f, ⟨M⟩, H⟩ := h
  have hb (I : Instance) : I.numBits k 0 = I.n ^ k := by simp [Instance.numBits]
  have hm (I : Instance) : IsMetric I.c := ⟨I.symm, I.triangle⟩
  have key : HasRatio (3 / 2 - 1 / 10 ^ 36) := by
    refine hasRatio_of_lists _ k 0 f M (fun I => ?_) fun I τ => ?_
    · rw [hb]; exact (H I.n I.c (hm I)).1
    · rw [hb]
      have h1 := (H I.n I.c (hm I)).2
      have h2 : optCost I.c ≤ I.cost τ := by
        refine Nat.sInf_le ⟨List.ofFn fun i => (τ i : ℕ), ?_, listCost_tour I τ⟩
        refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun x => ?_
        · exact List.nodup_ofFn.mpr fun i j hij => τ.injective (Fin.ext hij)
        · rw [List.mem_ofFn, List.mem_range]
          exact ⟨by rintro ⟨i, rfl⟩; exact (τ i).2, fun hx => ⟨τ.symm ⟨x, hx⟩, by simp⟩⟩
      have h3 : (3 / 2 - ε) * (optCost I.c : ℝ) ≤ (3 / 2 - 1 / 10 ^ 36) * (I.cost τ : ℝ) := by
        have h2' : (optCost I.c : ℝ) ≤ I.cost τ := by exact_mod_cast h2
        have h0 : (0 : ℝ) ≤ optCost I.c := Nat.cast_nonneg _
        have hp : (0 : ℝ) ≤ 3 / 2 - 1 / 10 ^ 36 := by norm_num
        exact (mul_le_mul_of_nonneg_right (by linarith) h0).trans (mul_le_mul_of_nonneg_left h2' hp)
      have h4 : (∑ r : Fin (I.n ^ k) → Bool, (listCost I (f (I.numbers, List.ofFn r)) : ℝ)) / 2 ^ (I.n ^ k)
          ≤ (3 / 2 - 1 / 10 ^ 36) * (I.cost τ : ℝ) := h1.trans h3
      rw [← Rat.cast_le (K := ℝ)]
      push_cast
      exact h4
  rwa [Bound, show (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) - 1 / 10 ^ 36) = 3 / 2 - 1 / 10 ^ 36 by norm_num]

end BigOSpeedrun.MetricTSP.Outside
#print axioms BigOSpeedrun.MetricTSP.Outside.bound_of_kko

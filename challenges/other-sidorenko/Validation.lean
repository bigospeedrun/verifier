import Statement

/-! Controls for the Sidorenko statement (Big O Speedrun, verifier #478). Not trusted: they show that `Bound` means what the board says.
1. `bound_mono`: a larger `C` is a weaker claim.
2. `gain_eq`: for dimensions 0 and 2, our gain `q ^ (∑ h)` is OpenAI's `q ^ ((2/3) * ∑ h (h + 1) / 2)`.
3. `support_iff`: our condition on the 28 pairs says that OpenAI's separation excess is zero.
4. `bound_of_weighted`: a bound in OpenAI's notation gives `Bound C`.
5. `not_bound_zero`: the statement is not vacuous: `Bound 0` is false. -/

namespace BigOSpeedrun.Sidorenko.Validation

open Module OAI.SidorenkoCounterexample
open scoped BigOperators

theorem bound_mono {C C' : ℕ} (hC : C ≤ C') (h : Bound C) : Bound C' := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun D => |A D|, ?_⟩
  intro K E _ _ _ _ _ ω h2 ha hω D hD hCD h hh hs
  have hc : (C : ℝ) ≤ C' := by exact_mod_cast hC
  have hq : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  refine (hA K E ω h2 ha hω D hD (hC.trans hCD) h hh hs).trans ?_
  have h1 : A D * (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 ≤ |A D| * (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hq (by linarith)) (by positivity) (by positivity)

/-- OpenAI's `triangular`, written out. -/
theorem sum_triangular (h : Fin 33 → ℕ) (hh : ∀ e, h e = 0 ∨ h e = 2) :
    (2 / 3 : ℝ) * ∑ e, ((h e : ℝ) * (h e + 1) / 2) = ((∑ e, h e : ℕ) : ℝ) := by
  rw [Finset.mul_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  rcases hh e with he | he <;> norm_num [he]

theorem gain_eq {q : ℝ} (h : Fin 33 → ℕ) (hh : ∀ e, h e = 0 ∨ h e = 2) :
    q ^ ((2 / 3 : ℝ) * ∑ e, ((h e : ℝ) * (h e + 1) / 2)) = q ^ (∑ e, h e) := by
  rw [sum_triangular h hh, Real.rpow_natCast]

/-- OpenAI's `separationExcess`, written out, is zero exactly on the supported profiles. -/
theorem support_iff (h : Fin 33 → ℕ) :
    (∑ e, ((separationCount e : ℝ) - 1) / 6 * ((h e : ℝ) * (h e + 1) / 2)) = 0 ↔
      ∀ e, separationCount e = 1 ∨ h e = 0 := by
  have hpos : ∀ e, 1 ≤ separationCount e := by decide
  have hp (e : Fin 33) : (0 : ℝ) ≤ (separationCount e : ℝ) - 1 := by
    have := hpos e
    have : (1 : ℝ) ≤ separationCount e := by exact_mod_cast this
    linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun e _ => by have := hp e; positivity)]
  constructor
  · intro H e
    rcases mul_eq_zero.mp (H e (Finset.mem_univ e)) with h1 | h1
    · left
      have : (separationCount e : ℝ) = 1 := by linarith
      exact_mod_cast this
    · right
      have h3 : (h e : ℝ) * (h e + 1) = 0 := by linarith
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact_mod_cast h4
      · have : (0 : ℝ) ≤ h e := Nat.cast_nonneg _
        linarith
  · intro H e _
    rcases H e with h1 | h1 <;> simp [h1]

/-- A bound in OpenAI's notation (`triangular n = n * (n + 1) / 2`) gives ours. -/
theorem bound_of_weighted (C : ℕ) (A : ℕ → ℝ)
    (H : ∀ (K E : Type) [Field K] [Fintype K] [AddCommGroup E] [Module K E] [Finite E]
      (ω : LinearMap.BilinForm K E), (2 : K) ≠ 0 → ω.IsAlt → ω.Nondegenerate →
      ∀ D : ℕ, 2 * D = finrank K E → C ≤ D →
      ∀ h : Fin 33 → ℕ, (∀ e, h e = 0 ∨ h e = 2) → (∀ e, separationCount e = 1 ∨ h e = 0) →
        (Nat.card (NonDirectPairProfile ω h) : ℝ) *
            (Fintype.card K : ℝ) ^ ((2 / 3 : ℝ) * ∑ e, ((h e : ℝ) * (h e + 1) / 2)) ≤
          A D * (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 * (Fintype.card K : ℝ) ^ (-(D : ℝ) + C)) :
    Bound C := by
  refine ⟨A, ?_⟩
  intro K E _ _ _ _ _ ω h2 ha hω D hD hCD h hh hs
  have := H K E ω (by rwa [← one_add_one_eq_two]) ha hω D hD hCD h hh hs
  rwa [gain_eq h hh] at this

/-! ### `Bound 0` is false

In dimension 4 (`D = 2`), put the Lagrangians of the vertices 2, 4, 5, 7 equal to one plane and the nine others equal to a
complementary plane. Then 19 of the 28 pairs have dimension 2 and all the others 0. This one family has the gain `q ^ 38`, and there are
at most `4 * q ^ 3` Lagrangians, so `Bound 0` would give `q ^ 38 ≤ constant * q ^ 39 * q ^ (-2)` for every odd `q`. -/

section Zero
variable (K : Type) [Field K]

abbrev V := (K × K) × (K × K)

/-- The standard symplectic form on `K ^ 4`. -/
def form : LinearMap.BilinForm K (V K) :=
  LinearMap.mk₂ K (fun x y => x.1.1 * y.2.1 + x.1.2 * y.2.2 - x.2.1 * y.1.1 - x.2.2 * y.1.2)
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)

theorem form_apply (x y : V K) :
    form K x y = x.1.1 * y.2.1 + x.1.2 * y.2.2 - x.2.1 * y.1.1 - x.2.2 * y.1.2 := rfl

theorem form_alt : (form K).IsAlt := by
  intro x; rw [form_apply]; ring

theorem form_left {x : V K} (h : ∀ y, form K x y = 0) : x = 0 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  have h1 := h ((0, 0), (1, 0))
  have h2 := h ((0, 0), (0, 1))
  have h3 := h ((1, 0), (0, 0))
  have h4 := h ((0, 1), (0, 0))
  simp [form_apply] at h1 h2 h3 h4
  simp [h1, h2, h3, h4]

theorem form_nondegenerate : (form K).Nondegenerate := by
  refine ⟨fun x h => form_left K h, fun y h => form_left K fun x => ?_⟩
  have h1 : form K y x = -form K x y := by rw [form_apply, form_apply]; ring
  rw [h1, h x, neg_zero]

theorem finrank_V : finrank K (V K) = 4 := by simp [Module.finrank_prod]

def P₀ : Submodule K (V K) := LinearMap.ker (LinearMap.snd K (K × K) (K × K))
def P₁ : Submodule K (V K) := LinearMap.ker (LinearMap.fst K (K × K) (K × K))

theorem finrank_P₀ : finrank K (P₀ K) = 2 := by
  rw [P₀, LinearMap.ker_snd, LinearMap.finrank_range_of_inj LinearMap.inl_injective]; simp [Module.finrank_prod]
theorem finrank_P₁ : finrank K (P₁ K) = 2 := by
  rw [P₁, LinearMap.ker_fst, LinearMap.finrank_range_of_inj LinearMap.inr_injective]; simp [Module.finrank_prod]

theorem P_inf : P₁ K ⊓ P₀ K = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨x, y⟩ ⟨h1, h0⟩
  have h1 : x = 0 := h1
  have h0 : y = 0 := h0
  simp [h1, h0]

theorem orthogonal_P₀ : (form K).orthogonal (P₀ K) = P₀ K := by
  ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h
    have h1 := h ((1, 0), (0, 0)) (show ((0, 0) : K × K) = 0 from rfl)
    have h2 := h ((0, 1), (0, 0)) (show ((0, 0) : K × K) = 0 from rfl)
    simp [form_apply] at h1 h2
    show ((c, d) : K × K) = 0
    simp [h1, h2]
  · rintro h ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ h'
    have h : ((c, d) : K × K) = 0 := h
    have h' : ((c', d') : K × K) = 0 := h'
    simp only [Prod.mk_eq_zero] at h h'
    simp [form_apply, h, h']

theorem orthogonal_P₁ : (form K).orthogonal (P₁ K) = P₁ K := by
  ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h
    have h1 := h ((0, 0), (1, 0)) (show ((0, 0) : K × K) = 0 from rfl)
    have h2 := h ((0, 0), (0, 1)) (show ((0, 0) : K × K) = 0 from rfl)
    simp [form_apply] at h1 h2
    show ((a, b) : K × K) = 0
    simp [h1, h2]
  · rintro h ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ h'
    have h : ((a, b) : K × K) = 0 := h
    have h' : ((a', b') : K × K) = 0 := h'
    simp only [Prod.mk_eq_zero] at h h'
    simp [form_apply, h, h']

/-- The vertices whose Lagrangian is the second plane. -/
def S : Finset (Fin 13) := {2, 4, 5, 7}
/-- The dimensions of the example. -/
def dims (e : Fin 33) : ℕ := if pairVertices e ⊆ S ∨ Disjoint (pairVertices e) S then 2 else 0

theorem dims_sum : ∑ e, dims e = 38 := by decide
theorem dims_support : ∀ e, separationCount e = 1 ∨ dims e = 0 := by decide
theorem dims_or (e : Fin 33) : dims e = 0 ∨ dims e = 2 := by unfold dims; split <;> simp
theorem pair_nonempty : ∀ e, (pairVertices e).Nonempty := by decide

def family (i : Fin 13) : SymplecticLagrangian (form K) :=
  if i ∈ S then ⟨P₁ K, orthogonal_P₁ K⟩ else ⟨P₀ K, orthogonal_P₀ K⟩

theorem pairSpaces_disjoint {e : Fin 33} (h : Disjoint (pairVertices e) S) : pairSpaces (form K) (family K) e = P₀ K := by
  unfold pairSpaces
  rw [Finset.inf_congr rfl (g := fun _ => P₀ K), Finset.inf_const (pair_nonempty e)]
  intro i hi
  simp [family, Finset.disjoint_left.mp h hi]

theorem pairSpaces_subset {e : Fin 33} (h : pairVertices e ⊆ S) : pairSpaces (form K) (family K) e = P₁ K := by
  unfold pairSpaces
  rw [Finset.inf_congr rfl (g := fun _ => P₁ K), Finset.inf_const (pair_nonempty e)]
  intro i hi
  simp [family, h hi]

theorem pairSpaces_finrank (e : Fin 33) : finrank K (pairSpaces (form K) (family K) e) = dims e := by
  by_cases h1 : pairVertices e ⊆ S
  · rw [pairSpaces_subset K h1, finrank_P₁]; simp [dims, h1]
  by_cases h0 : Disjoint (pairVertices e) S
  · rw [pairSpaces_disjoint K h0, finrank_P₀]; simp [dims, h0]
  have hb : pairSpaces (form K) (family K) e = ⊥ := by
    obtain ⟨i, hi, hiS⟩ := Finset.not_subset.mp h1
    obtain ⟨j, hj, hjS⟩ := Finset.not_disjoint_iff.mp h0
    rw [eq_bot_iff, ← P_inf K]
    refine le_inf ?_ ?_
    · refine (Finset.inf_le hj).trans (le_of_eq ?_); simp [family, hjS]
    · refine (Finset.inf_le hi).trans (le_of_eq ?_); simp [family, hiS]
  rw [hb]; simp [dims, h0, h1]

theorem family_nondirect : ¬ iSupIndep (pairSpaces (form K) (family K)) := by
  intro h
  have hd := h.pairwiseDisjoint (show (1 : Fin 33) ≠ 3 by decide)
  have h1 : pairSpaces (form K) (family K) 1 = P₀ K := pairSpaces_disjoint K (by decide)
  have h3 : pairSpaces (form K) (family K) 3 = P₀ K := pairSpaces_disjoint K (by decide)
  simp only [Function.onFun, h1, h3, disjoint_self] at hd
  have := finrank_P₀ K
  rw [hd] at this
  simp at this

instance : Nonempty (NonDirectPairProfile (form K) dims) :=
  ⟨⟨⟨family K, pairSpaces_finrank K⟩, family_nondirect K⟩⟩

variable [Fintype K]

theorem finite_submodule : Finite (Submodule K (V K)) :=
  Finite.of_injective (fun L => (L : Set (V K))) SetLike.coe_injective

theorem one_le_card : 1 ≤ Nat.card (NonDirectPairProfile (form K) dims) := by
  have := finite_submodule K
  exact Nat.card_pos

theorem finrank_lagrangian (L : SymplecticLagrangian (form K)) : finrank K L.val = 2 := by
  have h := LinearMap.BilinForm.finrank_orthogonal (form_nondegenerate K) L.val
  have hl := Submodule.finrank_le L.val
  rw [L.property, finrank_V] at h
  rw [finrank_V] at hl
  omega

/-- Ordered pairs `(x, y)` with `x ≠ 0` and `form x y = 0`. -/
abbrev OrthoPair := Σ x : {x : V K // x ≠ 0}, LinearMap.ker (form K x.val)

theorem card_orthoPair_le : Nat.card (OrthoPair K) ≤ Fintype.card K ^ 7 := by
  classical
  have hk (x : {x : V K // x ≠ 0}) : Nat.card (LinearMap.ker (form K x.val)) = Fintype.card K ^ 3 := by
    have hne : form K x.val ≠ 0 := fun h => x.property (form_left K fun y => by rw [h]; rfl)
    have := Module.Dual.finrank_ker_add_one_of_ne_zero (f := form K x.val) hne
    rw [finrank_V] at this
    rw [Module.natCard_eq_pow_finrank (K := K), show finrank K (LinearMap.ker (form K x.val)) = 3 by omega, Nat.card_eq_fintype_card]
  rw [Nat.card_sigma, Finset.sum_congr rfl (fun x _ => hk x), Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have : Fintype.card {x : V K // x ≠ 0} ≤ Fintype.card K ^ 4 := by
    refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
    simp [V, Fintype.card_prod]; ring
  calc _ ≤ Fintype.card K ^ 4 * Fintype.card K ^ 3 := Nat.mul_le_mul_right _ this
    _ = _ := by ring

/-- Every Lagrangian with two units and two scalars gives an ordered basis of it: `x = a b₀ + c b₁`, `y = t x + s b₁`. -/
theorem card_lagrangian_mul_le :
    Nat.card (SymplecticLagrangian (form K)) * (Fintype.card K - 1) ^ 2 * Fintype.card K ^ 2 ≤ Fintype.card K ^ 7 := by
  classical
  have := finite_submodule K
  let b (L : SymplecticLagrangian (form K)) : Basis (Fin 2) K L.val := Module.finBasisOfFinrankEq K L.val (finrank_lagrangian K L)
  let x (L : SymplecticLagrangian (form K)) (a : Kˣ) (c : K) : L.val := (a : K) • b L 0 + c • b L 1
  let y (L : SymplecticLagrangian (form K)) (a : Kˣ) (c t : K) (s : Kˣ) : L.val := t • x L a c + (s : K) • b L 1
  have hx0 (L a c) : (b L).repr (x L a c) 0 = a := by simp [x]
  have hx1 (L a c) : (b L).repr (x L a c) 1 = c := by simp [x]
  have hy0 (L a c t s) : (b L).repr (y L a c t s) 0 = t * a := by simp [y, x]
  have hy1 (L a c t s) : (b L).repr (y L a c t s) 1 = t * c + s := by simp [y, x]
  have hxne (L a c) : (x L a c : V K) ≠ 0 := by
    intro h
    have h : x L a c = 0 := Subtype.ext h
    have := hx0 L a c
    rw [h] at this
    exact a.ne_zero (by simpa using this.symm)
  have hort (L a c t s) : form K (x L a c : V K) (y L a c t s : V K) = 0 := by
    have hy : (y L a c t s : V K) ∈ (form K).orthogonal L.val := by rw [L.property]; exact (y L a c t s).property
    exact hy _ (x L a c).property
  let Φ : SymplecticLagrangian (form K) × (Kˣ × Kˣ) × (K × K) → OrthoPair K := fun p =>
    ⟨⟨x p.1 p.2.1.1 p.2.2.1, hxne _ _ _⟩, ⟨y p.1 p.2.1.1 p.2.2.1 p.2.2.2 p.2.1.2, hort _ _ _ _ _⟩⟩
  have hspan (L a c t s) : Submodule.span K {(x L a c : V K), (y L a c t s : V K)} = L.val := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro v (rfl | rfl)
      · exact (x L a c).property
      · exact (y L a c t s).property
    · have hb1 : (b L 1 : V K) ∈ Submodule.span K {(x L a c : V K), (y L a c t s : V K)} := by
        have : (b L 1 : V K) = ((s⁻¹ : Kˣ) : K) • ((y L a c t s : V K) - t • (x L a c : V K)) := by
          simp [y, smul_smul]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span (by simp))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      have hb0 : (b L 0 : V K) ∈ Submodule.span K {(x L a c : V K), (y L a c t s : V K)} := by
        have : (b L 0 : V K) = ((a⁻¹ : Kˣ) : K) • ((x L a c : V K) - c • (b L 1 : V K)) := by
          simp [x, smul_smul]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.smul_mem _ _ hb1))
      intro v hv
      have := (b L).sum_repr ⟨v, hv⟩
      have hv' : v = (b L).repr ⟨v, hv⟩ 0 • (b L 0 : V K) + (b L).repr ⟨v, hv⟩ 1 • (b L 1 : V K) := by
        have := congrArg (Subtype.val) this
        rw [Fin.sum_univ_two] at this
        exact this.symm
      rw [hv']
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hb0) (Submodule.smul_mem _ _ hb1)
  have hΦ : Function.Injective Φ := by
    rintro ⟨L, ⟨a, s⟩, ⟨c, t⟩⟩ ⟨L', ⟨a', s'⟩, ⟨c', t'⟩⟩ h
    have h1 : (x L a c : V K) = x L' a' c' := congrArg (fun p : OrthoPair K => p.1.val) h
    have h2 : (y L a c t s : V K) = y L' a' c' t' s' := congrArg (fun p : OrthoPair K => (p.2 : V K)) h
    have hL : L = L' := Subtype.ext (by rw [← hspan L a c t s, ← hspan L' a' c' t' s', h1, h2])
    subst hL
    have h1 : x L a c = x L a' c' := Subtype.ext h1
    have h2 : y L a c t s = y L a' c' t' s' := Subtype.ext h2
    have ha : a = a' := Units.ext (by rw [← hx0 L a c, h1, hx0])
    have hc : c = c' := by rw [← hx1 L a c, h1, hx1]
    subst ha hc
    have ht : t = t' := by
      have := hy0 L a c t s
      rw [h2, hy0] at this
      exact (mul_right_cancel₀ a.ne_zero this).symm
    subst ht
    have hs : s = s' := Units.ext (by
      have := hy1 L a c t s
      rw [h2, hy1] at this
      exact (add_left_cancel this).symm)
    subst hs
    rfl
  have hle := (Nat.card_le_card_of_injective Φ hΦ).trans (card_orthoPair_le K)
  have hu : Nat.card Kˣ = Fintype.card K - 1 := by rw [Nat.card_eq_fintype_card, Fintype.card_units]
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, hu, Nat.card_eq_fintype_card (α := K)] at hle
  calc _ = Nat.card (SymplecticLagrangian (form K)) *
      ((Fintype.card K - 1) * (Fintype.card K - 1) * (Fintype.card K * Fintype.card K)) := by ring
    _ ≤ _ := hle

theorem card_lagrangian_le : (Nat.card (SymplecticLagrangian (form K)) : ℝ) ≤ 4 * (Fintype.card K : ℝ) ^ 3 := by
  have h := card_lagrangian_mul_le K
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card K = r + 2 := ⟨_, (Nat.sub_add_cancel hq).symm⟩
  generalize Nat.card (SymplecticLagrangian (form K)) = n at h ⊢
  generalize Fintype.card K = q at h hq hr ⊢
  have h1 : q ≤ 2 * (q - 1) := by omega
  have h2 : n * q ^ 4 ≤ 4 * q ^ 3 * q ^ 4 := by
    calc n * q ^ 4 = n * q ^ 2 * q ^ 2 := by ring
      _ ≤ n * (2 * (q - 1)) ^ 2 * q ^ 2 := by gcongr
      _ = 4 * (n * (q - 1) ^ 2 * q ^ 2) := by ring
      _ ≤ 4 * q ^ 7 := by gcongr
      _ = _ := by ring
  have h3 : n ≤ 4 * q ^ 3 := Nat.le_of_mul_le_mul_right h2 (by positivity)
  exact_mod_cast h3

end Zero

theorem not_bound_zero : ¬ Bound 0 := by
  rintro ⟨A, hA⟩
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (⌈|A 2| * 4 ^ 13⌉₊ + 3)
  have : Fact p.Prime := ⟨hpp⟩
  have h2 : (1 + 1 : ZMod p) ≠ 0 := by
    intro h
    have h : ((2 : ℕ) : ZMod p) = 0 := by push_cast; rw [← h]; ring
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
    omega
  have h := hA (ZMod p) (V (ZMod p)) (form (ZMod p)) h2 (form_alt _) (form_nondegenerate _) 2 (by rw [finrank_V]) (by norm_num)
    dims dims_or dims_support
  rw [dims_sum, ZMod.card] at h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hc : (1 : ℝ) ≤ Nat.card (NonDirectPairProfile (form (ZMod p)) dims) := by exact_mod_cast one_le_card (ZMod p)
  have hl := card_lagrangian_le (ZMod p)
  rw [ZMod.card] at hl
  have he : (p : ℝ) ^ (-((2 : ℕ) : ℝ) + ((0 : ℕ) : ℝ)) = ((p : ℝ) ^ 2)⁻¹ := by
    rw [Nat.cast_zero, add_zero, Real.rpow_neg hp0.le, Real.rpow_natCast]
  rw [he] at h
  have h3 : (p : ℝ) ^ 38 ≤ |A 2| * (4 * (p : ℝ) ^ 3) ^ 13 * ((p : ℝ) ^ 2)⁻¹ := by
    calc (p : ℝ) ^ 38 = 1 * (p : ℝ) ^ 38 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ _ := h
      _ ≤ |A 2| * (Nat.card (SymplecticLagrangian (form (ZMod p))) : ℝ) ^ 13 * ((p : ℝ) ^ 2)⁻¹ := by
        gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr
  have h4 : |A 2| * (4 * (p : ℝ) ^ 3) ^ 13 * ((p : ℝ) ^ 2)⁻¹ = |A 2| * 4 ^ 13 * (p : ℝ) ^ 37 := by
    field_simp
  rw [h4, show (p : ℝ) ^ 38 = p * (p : ℝ) ^ 37 by ring] at h3
  have h5 : (p : ℝ) ≤ |A 2| * 4 ^ 13 := le_of_mul_le_mul_right h3 (by positivity)
  have h6 := Nat.le_ceil (|A 2| * 4 ^ 13)
  have h7 : ((⌈|A 2| * 4 ^ 13⌉₊ + 3 : ℕ) : ℝ) ≤ p := by exact_mod_cast hp
  push_cast at h7
  linarith

end BigOSpeedrun.Sidorenko.Validation
#print axioms BigOSpeedrun.Sidorenko.Validation.not_bound_zero
#print axioms BigOSpeedrun.Sidorenko.Validation.bound_of_weighted
#print axioms BigOSpeedrun.Sidorenko.Validation.support_iff

module

public import Submission.M13
public import Submission.M40
public import Submission.M5
public import Submission.M51
public import Submission.M54
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Base copy of `ModAcbPre` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModAcbPre` itself is unchanged.

-- Base copy of `ModA1sIncPrefix` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModA1sIncPrefix` itself is unchanged.

section

@[expose] public section


namespace APSPResearch
namespace Modular

open Finset

private def cnt (N B : ℕ) (H : Finset (Fin N)) : ℕ :=
  ((univ : Finset (Equiv.Perm (Fin N))).filter fun σ => ∀ s ∈ H, (σ s : ℕ) < B).card

private lemma exists_perm_map (N : ℕ) (H H' : Finset (Fin N)) (h : H.card = H'.card) :
    ∃ τ : Equiv.Perm (Fin N), ∀ x, x ∈ H ↔ τ x ∈ H' := by
  have e : {x // x ∈ H} ≃ {x // x ∈ H'} := by
    refine Fintype.equivOfCardEq ?_
    simpa using h
  refine ⟨Equiv.extendSubtype e, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact Equiv.extendSubtype_mem e x hx
  · by_contra hn
    exact Equiv.extendSubtype_not_mem e x hn hx

private lemma cnt_symm (N B : ℕ) (H H' : Finset (Fin N)) (h : H.card = H'.card) :
    cnt N B H = cnt N B H' := by
  obtain ⟨τ, hτ⟩ := exists_perm_map N H H' h
  unfold cnt
  refine Finset.card_nbij' (fun σ => σ * τ⁻¹) (fun σ => σ * τ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_univ, true_and, Equiv.Perm.coe_mul, Function.comp_apply] at hσ ⊢
    intro s hs
    apply hσ
    rw [hτ]; simpa using hs
  · intro σ hσ
    simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_univ, true_and, Equiv.Perm.coe_mul, Function.comp_apply] at hσ ⊢
    intro s hs
    exact hσ _ ((hτ s).1 hs)
  · intro σ _; simp
  · intro σ _; simp

private lemma card_pre (N B : ℕ) (hB : B ≤ N) (σ : Equiv.Perm (Fin N)) :
    (univ.filter fun x : Fin N => (σ x : ℕ) < B).card = B := by
  have : (univ.filter fun x : Fin N => (σ x : ℕ) < B).card =
      (univ.filter fun y : Fin N => (y : ℕ) < B).card := by
    refine Finset.card_nbij' σ σ.symm ?_ ?_ ?_ ?_ <;> intro x hx <;> simp_all
  rw [this, Fin.card_filter_val_lt]
  exact min_eq_right hB

private lemma double_count (N B h : ℕ) (hB : B ≤ N) :
    ∑ H ∈ powersetCard h (univ : Finset (Fin N)), cnt N B H = N.factorial * B.choose h := by
  unfold cnt
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ σ : Equiv.Perm (Fin N), (∑ H ∈ powersetCard h (univ : Finset (Fin N)),
      if ∀ s ∈ H, (σ s : ℕ) < B then 1 else 0) = B.choose h := by
    intro σ
    rw [← Finset.card_filter]
    have : (powersetCard h (univ : Finset (Fin N))).filter (fun H => ∀ s ∈ H, (σ s : ℕ) < B) =
        powersetCard h (univ.filter fun x : Fin N => (σ x : ℕ) < B) := by
      ext H
      simp only [mem_filter, mem_powersetCard, subset_iff, mem_univ]
      constructor
      · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨fun x hx => ⟨trivial, h2 x hx⟩, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨fun _ _ => trivial, h2⟩, fun x hx => (h1 hx).2⟩
    rw [this, card_powersetCard, card_pre N B hB σ]
  simp_rw [this]
  simp [Finset.sum_const, Fintype.card_perm, mul_comm]

private lemma desc_ratio (B N h : ℕ) (hB : B ≤ N) :
    B.descFactorial h * N ^ h ≤ B ^ h * N.descFactorial h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have key : (B - h) * N ≤ B * (N - h) := by
      rcases le_total h B with h1 | h1
      · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h1
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hB
        have : h + b + d - h = b + d := by omega
        simp only [Nat.add_sub_cancel_left, this]
        nlinarith
      · simp [Nat.sub_eq_zero_of_le h1]
    calc (B - h) * B.descFactorial h * (N ^ h * N)
        = ((B - h) * N) * (B.descFactorial h * N ^ h) := by ring
      _ ≤ (B * (N - h)) * (B ^ h * N.descFactorial h) := Nat.mul_le_mul key ih
      _ = (B ^ h * B) * ((N - h) * N.descFactorial h) := by ring

theorem modA_prefix_bound_done : stub_pi% @modA_prefix_bound.stmt := by
  intro N B h S hB hN
  set A := (univ : Finset (Equiv.Perm (Fin N))).filter fun σ =>
    h ≤ (S.filter fun s => (σ s : ℕ) < B).card with hA
  have hsN : S.card ≤ N := by simpa using Finset.card_le_univ S
  by_cases hhs : S.card < h
  · have : A = ∅ := by
      rw [hA, Finset.filter_eq_empty_iff]
      intro σ _
      have := Finset.card_filter_le S (fun s => (σ s : ℕ) < B)
      omega
    rw [this]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  push_neg at hhs
  have hAle : A.card ≤ ∑ H ∈ powersetCard h S, cnt N B H := by
    have hsub : A ⊆ (powersetCard h S).biUnion (fun H =>
        (univ : Finset (Equiv.Perm (Fin N))).filter fun σ => ∀ s ∈ H, (σ s : ℕ) < B) := by
      intro σ hσ
      rw [hA, mem_filter] at hσ
      obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hσ.2
      rw [mem_biUnion]
      refine ⟨T, ?_, ?_⟩
      · rw [mem_powersetCard]
        exact ⟨fun x hx => (mem_filter.1 (hT hx)).1, hTc⟩
      · simp only [mem_filter, mem_univ, true_and]
        exact fun x hx => (mem_filter.1 (hT hx)).2
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  obtain ⟨H0, hH0⟩ : (powersetCard h S).Nonempty := powersetCard_nonempty.2 hhs
  have hH0c : H0.card = h := (mem_powersetCard.1 hH0).2
  have hsum : ∑ H ∈ powersetCard h S, cnt N B H = S.card.choose h * cnt N B H0 := by
    rw [Finset.sum_congr rfl (g := fun _ => cnt N B H0), Finset.sum_const, card_powersetCard]
    · simp
    · intro H hH
      exact cnt_symm N B H H0 (by rw [(mem_powersetCard.1 hH).2, hH0c])
  have hdc : N.choose h * cnt N B H0 = N.factorial * B.choose h := by
    rw [← double_count N B h hB,
      Finset.sum_congr rfl (g := fun _ => cnt N B H0), Finset.sum_const, card_powersetCard]
    · simp
    · intro H hH
      exact cnt_symm N B H H0 (by rw [(mem_powersetCard.1 hH).2, hH0c])
  have hdr := desc_ratio B N h hB
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hdr
  have hCN : 0 < N.choose h := Nat.choose_pos (hhs.trans hsN)
  have hh : (0:ℝ) < h.factorial := by exact_mod_cast h.factorial_pos
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hdr' : (B.choose h : ℝ) * (N:ℝ)^h ≤ (B:ℝ)^h * (N.choose h) := by
    have : (h.factorial * B.choose h * N ^ h : ℝ) ≤ (B:ℝ) ^ h * (h.factorial * N.choose h) := by
      exact_mod_cast hdr
    nlinarith
  have hdcR : (N.choose h : ℝ) * (cnt N B H0 : ℝ) = N.factorial * B.choose h := by exact_mod_cast hdc
  have hCNR : (0:ℝ) < N.choose h := by exact_mod_cast hCN
  have hc : (cnt N B H0 : ℝ) * (N:ℝ)^h ≤ N.factorial * (B:ℝ)^h := by
    have h1 : (N.choose h : ℝ) * ((cnt N B H0 : ℝ) * (N:ℝ)^h) ≤ (N.choose h : ℝ) * (N.factorial * (B:ℝ)^h) := by
      calc (N.choose h : ℝ) * ((cnt N B H0 : ℝ) * (N:ℝ)^h)
          = ((N.choose h : ℝ) * (cnt N B H0 : ℝ)) * (N:ℝ)^h := by ring
        _ = N.factorial * ((B.choose h : ℝ) * (N:ℝ)^h) := by rw [hdcR]; ring
        _ ≤ N.factorial * ((B:ℝ)^h * (N.choose h)) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h1 hCNR
  have hAR : (A.card : ℝ) ≤ (S.card.choose h : ℝ) * (cnt N B H0 : ℝ) := by
    have := hAle.trans (hsum.le)
    exact_mod_cast this
  have hch : (S.card.choose h : ℝ) ≤ (S.card : ℝ)^h / h.factorial := Nat.choose_le_pow_div h S.card
  have hNh : (0:ℝ) < (N:ℝ)^h := by positivity
  have hc' : (cnt N B H0 : ℝ) ≤ N.factorial * ((B:ℝ)^h / (N:ℝ)^h) := by
    rw [← mul_div_assoc, le_div_iff₀ hNh]; exact hc
  calc (A.card : ℝ) ≤ (S.card.choose h : ℝ) * (cnt N B H0 : ℝ) := hAR
    _ ≤ ((S.card : ℝ)^h / h.factorial) * (N.factorial * ((B:ℝ)^h / (N:ℝ)^h)) :=
        mul_le_mul hch hc' (by positivity) (by positivity)
    _ = _ := by rw [div_pow, mul_pow]; field_simp

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
Simultaneously balance every projected middle in one table.  The names
are padded to A prefixes times B suffixes. This uses the proved version
of the one-prefix estimate. Given at most A neighbors per key, fewer
than h! tests suffice to use h ordinal values in every prefix.
-/

namespace APSPResearch.Modular.A1IncPrefix
open Finset

variable {A B : ℕ}

def preIx (x : Fin (A * B)) : Fin A := (finProdFinEquiv.symm x).1
def suffix (x : Fin (A * B)) : Fin B := (finProdFinEquiv.symm x).2

/-- Move one prefix to the first interval, preserving all suffixes. -/
def move (a : Fin A) (B : ℕ) : Equiv.Perm (Fin (A * B)) :=
  (finProdFinEquiv.symm.trans
    ((Equiv.swap a (⟨0, Nat.zero_lt_of_lt a.isLt⟩ : Fin A)).prodCongr (Equiv.refl (Fin B)))).trans
    finProdFinEquiv

theorem move_lt (a : Fin A) (x : Fin (A * B)) (h : preIx x = a) :
    (move a B x).val < B := by
  have hm : (move a B x).val =
      (suffix x).val + B * (Equiv.swap a (⟨0, Nat.zero_lt_of_lt a.isLt⟩ : Fin A) (preIx x)).val := rfl
  rw [hm, h, Equiv.swap_apply_left]
  simp

def bad (S : Finset (Fin (A * B))) (a : Fin A) (h : ℕ) :=
  (univ : Finset (Equiv.Perm (Fin (A * B)))).filter fun σ =>
    h ≤ (S.filter fun x => preIx (σ x) = a).card

theorem bad_bound (S : Finset (Fin (A * B))) (a : Fin A) (h : ℕ) (hb : 0 < B)
    (hs : S.card ≤ A) :
    (bad S a h).card * h.factorial ≤ (A * B).factorial := by
  have ha : 0 < A := Nat.zero_lt_of_lt a.isLt
  have hn := Nat.mul_pos ha hb
  let F := (univ : Finset (Equiv.Perm (Fin (A * B)))).filter fun σ =>
    h ≤ (S.filter fun x => (σ x).val < B).card
  have sub : (bad S a h).card ≤ F.card := by
    apply card_le_card_of_injOn (fun σ => move a B * σ)
    · intro σ hσ
      refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hσ).2.trans (card_le_card ?_)⟩
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1, move_lt a (σ x) (mem_filter.mp hx).2⟩
    · exact (mul_right_injective (move a B)).injOn
  have hreal : (F.card : ℝ) ≤ ((A*B).factorial : ℝ) *
      ((S.card : ℝ) * B / (A*B : ℕ)) ^ h / h.factorial :=
    modA_prefix_bound_done _ B h S (Nat.le_mul_of_pos_left B ha) hn
  have le : (S.card : ℝ) * B / (A*B : ℕ) ≤ 1 := by
    apply (div_le_one (by exact_mod_cast hn)).2
    exact_mod_cast Nat.mul_le_mul_right B hs
  have le' := pow_le_one₀ (show (0:ℝ) ≤ (S.card : ℝ) * B / (A*B : ℕ) by positivity) le (n := h)
  have bound := (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos h)).mp hreal
  have hr := bound.trans (mul_le_of_le_one_right (by positivity) le')
  exact (Nat.mul_le_mul_right _ sub).trans (by exact_mod_cast hr)

/-- A single permutation works for every prefix and every projected key.
It can be found by a finite search at fixed block size. -/
theorem simultaneous {ι : Type*} [Fintype ι] (S : ι → Finset (Fin (A * B)))
    (h : ℕ) (hb : 0 < B) (hs : ∀ k, (S k).card ≤ A)
    (ht : Fintype.card ι * A < h.factorial) :
    ∃ σ : Equiv.Perm (Fin (A * B)), ∀ k a,
      ((S k).filter fun x => preIx (σ x) = a).card < h := by
  classical
  let tests := (univ : Finset (ι × Fin A))
  let F (p : ι × Fin A) := bad (S p.1) p.2 h
  let U := tests.biUnion F
  have hsmall : U.card * h.factorial < (A * B).factorial * h.factorial := by
    calc
      U.card * h.factorial ≤ (∑ p ∈ tests, (F p).card) * h.factorial :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ p ∈ tests, (F p).card * h.factorial := by rw [sum_mul]
      _ ≤ ∑ _ ∈ tests, (A * B).factorial :=
        sum_le_sum fun p _ => bad_bound (S p.1) p.2 h hb (hs p.1)
      _ = (A * B).factorial * (Fintype.card ι * A) := by simp [tests, mul_comm]
      _ < _ := Nat.mul_lt_mul_of_pos_left ht (Nat.factorial_pos _)
  have hcard : U.card < (univ : Finset (Equiv.Perm (Fin (A * B)))).card := by
    simpa [Fintype.card_perm] using Nat.lt_of_mul_lt_mul_right hsmall
  obtain ⟨σ, _, hσ⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine ⟨σ, fun k a => ?_⟩
  by_contra! hc
  exact hσ (mem_biUnion.mpr ⟨(k, a), mem_univ _, mem_filter.mpr ⟨mem_univ _, hc⟩⟩)

/-- The ordinal menu covers all tests whenever the number of tests is at
most 2^(2M), M is even, and M ≥ 32. -/
theorem factorial_budget (k : ℕ) (hk : 16 ≤ k) :
    2 ^ (2 * (2 * k)) < (2 * k).factorial := by
  have hp : 16 ^ k < (k + 1) ^ k :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  calc
    2 ^ (2 * (2 * k)) = 16 ^ k := by rw [← mul_assoc, pow_mul]; rfl
    _ < (k + 1) ^ k := hp
    _ ≤ k.factorial * (k + 1) ^ k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ (2 * k).factorial := by rw [two_mul]; exact Nat.factorial_mul_pow_le_factorial

end APSPResearch.Modular.A1IncPrefix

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
# Shared-Rows Deterministic Conditional-Expectation & Projection Foundations (`ModSrMomentSub`)

1. **Method of Conditional Expectations (`srCondSum`, `srGreedyChoice`, `srGreedy_potential_le`)**:
   Coordinate-by-coordinate deterministic greedy minimization of any nonnegative potential
   `Φ : (Fin K → Fin D) → ℕ` (or normalized simultaneous test sum `∑ r, T r / B r`), proving:
   - `srGreedy_potential_le`: `D ^ K * Φ ω* ≤ ∑ ω, Φ ω` (realized potential ≤ expectation);
   - `srSimultaneous_tests_of_potential`: every normalized test simultaneously meets its budget;
   - `srFailure_zero_of_expect_lt_one`: any integer failure count with expectation `< 1` is `0`.
2. **`srContactCert` Primary Mask-Section Parameters & Moment Bounds**:
   - `srContactCert_primary_prime`: `srContactCert.primary.masks.prime = 17` (`decide +kernel`);
   - `srContactCert_primary_proj_rank`: strict rank margins `a' < y` (`pa < v`) and
     `a' + x_f' < y + f_X` (`pa + xf < v + f_X`) on `srContactCert.primary` (`decide +kernel`);
   - `srDerandMask_moment_bounds_pure`: exact realized moment bounds
     `∑ τ ∈ pop i ω*, 2 ^ (-(u_i * e τ)) ≤ C * n ^ (v + s + a_i - S_i)` across all 6 root classes
     `(SN, DN, SK, DK, DS, DD)` + `χ` (`srChi_unlike_perm_sound`) + `ψ` (`srPsi_sound`).
3. **Full-Rank Linear Projection & Bounded-Orbit Degree**:
   - `srLinProj_annihilator_expect_lt_one`: for `a' < y` and `a' + x_f' < y + f_X`, the expected
     number of nonzero annihilators `(u, v) ∈ F₂^{a'} × F₂^{x_f'}` is `< 1`;
   - `srLinProj_fullRank_of_zero_annih`: zero annihilators implies full row rank (`Surjective`);
   - `srIncDims_prefix_len` & `srOrbit_degree_bound`: exact prefix length `r - d = n' + b'` and
     bounded-orbit degree `≤ 2 ^ (n' + b')` even with stabilizers (reusing `a1Packet_degree`).
4. **Finite Prefix-Balancing & Enlarged Middle**:
   - `srPrefixBal_exists` (reusing `A1IncPrefix.table` and `A1IncPrefix.factorial_budget`),
     showing the output suffix is a partial function of `(prefix, enlarged middle)` with
     ordinal `< h` (`O(log M)` bits).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

/-! ## 1. Method of Conditional Expectations (Coordinate-by-Coordinate Greedy Selection) -/

/-- Partial assignment compatibility: `ω` agrees with `pref : Fin i → Fin D` on the first `i` coords. -/
def srAgreesPref {K D i : ℕ} (hi : i ≤ K) (pref : Fin i → Fin D) (ω : Fin K → Fin D) : Prop :=
  ∀ j : Fin i, ω ⟨j.val, lt_of_lt_of_le j.isLt hi⟩ = pref j

instance {K D i : ℕ} (hi : i ≤ K) (pref : Fin i → Fin D) (ω : Fin K → Fin D) :
    Decidable (srAgreesPref hi pref ω) :=
  inferInstanceAs (Decidable (∀ j : Fin i, ω ⟨j.val, lt_of_lt_of_le j.isLt hi⟩ = pref j))












/-! ## 2. `srContactCert` Primary Mask-Section Parameters & Moment Bounds -/












/-- 1. A balancing permutation `σ : Equiv.Perm (Fin (A * B))`, and
2. A partial suffix function `lookup : ι → Fin A → ℕ → ℕ` (with `0` reserved, values `≤ B`)
   such that every `(key, x ∈ S key)` has a neighbor ordinal `u < 2 * k` placed in the enlarged
   middle `(key, u)` recovering `suffix (σ x) + 1`! -/
theorem srPrefixBal_exists {ι : Type*} [Fintype ι] {A B k : ℕ}
    (S : ι → Finset (Fin (A * B))) (hb : 0 < B) (hk : 16 ≤ k)
    (hs : ∀ key, (S key).card ≤ A) (ht : Fintype.card ι * A ≤ 2 ^ (2 * (2 * k))) :
    ∃ (σ : Equiv.Perm (Fin (A * B))) (lookup : ι → Fin A → ℕ → ℕ),
      (∀ key a u, lookup key a u ≤ B) ∧
      (∀ key a, ((S key).filter fun x => A1IncPrefix.preIx (σ x) = a).card < 2 * k) ∧
      ∀ key, ∀ x ∈ S key, ∃ u < 2 * k,
        lookup key (A1IncPrefix.preIx (σ x)) u = (A1IncPrefix.suffix (σ x)).val + 1 := by
  have hlt : Fintype.card ι * A < (2 * k).factorial :=
    lt_of_le_of_lt ht (A1IncPrefix.factorial_budget k hk)
  obtain ⟨σ, hσ⟩ := A1IncPrefix.simultaneous S (2 * k) hb hs hlt
  let names (key : ι) (a : Fin A) := ((S key).filter fun x => A1IncPrefix.preIx (σ x) = a).toList
  let lookup := fun key a (u : ℕ) =>
    if hu : u < (names key a).length then (A1IncPrefix.suffix (σ (names key a)[u])).val + 1 else 0
  refine ⟨σ, lookup, ?_, hσ, ?_⟩
  · intro key a u
    dsimp only [lookup]
    split
    · exact (A1IncPrefix.suffix _).isLt
    · exact Nat.zero_le _
  · intro key x hx
    let a := A1IncPrefix.preIx (σ x)
    have hm : x ∈ names key a := mem_toList.mpr (mem_filter.mpr ⟨hx, rfl⟩)
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hm
    have hlen : (names key a).length < 2 * k := by simpa [names] using hσ key a
    refine ⟨i, hi.trans hlen, ?_⟩
    change lookup key a i = _
    dsimp only [lookup]
    rw [dif_pos hi, heq]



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
# W12: the functional incidence finite interface (`ModSr2IncFun`)

For one endpoint block we record (`Sr2IncRec`):
* the **actual** local permutations `loc` (stored, so that the type of a block is the endpoint
  together with its whole local indicator);
* the prefix permutation `pre` on the row names `x < A * B` and its inverse `preInv`;
* per projected middle `key`, the incident row names `adj key`.

From these, per (prefix `a`, projected middle `key`) we build the list of **distinct** suffixes
(`Sr2IncRec.sufs`), by first-match insertion (`sr2ifIns`). The new middle coordinate is the old
projected middle followed by the ordinal (`Sr2IncRec.mid key u = key * E + u`), the lookup table
(`Sr2IncRec.lk`) stores `0` for an empty entry and `1 + suffix` otherwise, and the functional
indicator is `Φ(acu, abu, cu) = [lk (abu / E) acu (abu % E) = cu + 1]` (`Sr2IncRec.phi`). The
right operand is copied at every ordinal (`sr2ifCopy`).

Main results:
* `Sr2IncRec.phi_sum`: summing the functional indicator against the copied right operand over
  all enlarged middles equals the sum over projected middles of the **existential** incidence
  relation, each incidence counted exactly once (`sr2ifLk_sum`).
* `Sr2IncRec.lk_ordOf`, `Sr2IncRec.mid_lt`: explicit addresses (the ordinal of an incidence is
  `idxOf` in the suffix list), so a native caller never needs an existential witness.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

/-! ## 1. First-match insertion and distinct suffix lists -/

/-- First-match insertion: keep `l` if `s` already occurs in it, else append `s`. -/
def sr2ifIns (l : List ℕ) (s : ℕ) : List ℕ := if s ∈ l then l else l ++ [s]

/-- One insertion step for prefix `a`: a name `x` with `pre x / B = a` inserts `pre x % B`. -/
def sr2ifStep (B : ℕ) (pre : ℕ → ℕ) (a : ℕ) (l : List ℕ) (x : ℕ) : List ℕ :=
  if pre x / B = a then sr2ifIns l (pre x % B) else l

/-- The distinct suffixes at prefix `a` of the names `names`, in first-insertion order. -/
def sr2ifSufs (B : ℕ) (pre : ℕ → ℕ) (a : ℕ) (names : List ℕ) : List ℕ :=
  names.foldl (sr2ifStep B pre a) []

theorem sr2ifIns_mem {l : List ℕ} {s t : ℕ} : s ∈ sr2ifIns l t ↔ s ∈ l ∨ s = t := by
  unfold sr2ifIns
  split_ifs with h
  · constructor
    · exact Or.inl
    · rintro (h' | rfl)
      · exact h'
      · exact h
  · simp

theorem sr2ifIns_nodup {l : List ℕ} (hl : l.Nodup) (t : ℕ) : (sr2ifIns l t).Nodup := by
  unfold sr2ifIns
  split_ifs with h
  · exact hl
  · rw [List.nodup_append_comm]
    exact List.nodup_cons.2 ⟨h, hl⟩


theorem sr2ifFold_mem (B : ℕ) (pre : ℕ → ℕ) (a s : ℕ) :
    ∀ (names l : List ℕ), s ∈ names.foldl (sr2ifStep B pre a) l ↔
      s ∈ l ∨ ∃ x ∈ names, pre x / B = a ∧ pre x % B = s
  | [], l => by simp
  | x :: xs, l => by
    rw [List.foldl_cons, sr2ifFold_mem B pre a s xs]
    unfold sr2ifStep
    split_ifs with hx
    · rw [sr2ifIns_mem]
      constructor
      · rintro ((h | rfl) | ⟨y, hy, h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨x, List.mem_cons_self .., hx, rfl⟩
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h1, h2⟩
      · rintro (h | ⟨y, hy, h1, h2⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact Or.inl (Or.inr h2.symm)
          · exact Or.inr ⟨y, hy, h1, h2⟩
    · constructor
      · rintro (h | ⟨y, hy, h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h1, h2⟩
      · rintro (h | ⟨y, hy, h1, h2⟩)
        · exact Or.inl h
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact absurd h1 hx
          · exact Or.inr ⟨y, hy, h1, h2⟩

theorem sr2ifFold_nodup (B : ℕ) (pre : ℕ → ℕ) (a : ℕ) :
    ∀ (names l : List ℕ), l.Nodup → (names.foldl (sr2ifStep B pre a) l).Nodup
  | [], _, hl => hl
  | x :: xs, l, hl => by
    rw [List.foldl_cons]
    refine sr2ifFold_nodup B pre a xs _ ?_
    unfold sr2ifStep
    split_ifs
    · exact sr2ifIns_nodup hl _
    · exact hl


theorem sr2ifSufs_mem {B : ℕ} {pre : ℕ → ℕ} {a s : ℕ} {names : List ℕ} :
    s ∈ sr2ifSufs B pre a names ↔ ∃ x ∈ names, pre x / B = a ∧ pre x % B = s := by
  unfold sr2ifSufs
  rw [sr2ifFold_mem]
  simp

theorem sr2ifSufs_nodup (B : ℕ) (pre : ℕ → ℕ) (a : ℕ) (names : List ℕ) :
    (sr2ifSufs B pre a names).Nodup :=
  sr2ifFold_nodup B pre a names [] List.nodup_nil

/-- The suffix list is no longer than the number of distinct names with prefix `a`. -/
theorem sr2ifSufs_length_le (B : ℕ) (pre : ℕ → ℕ) (a : ℕ) (names : List ℕ) :
    (sr2ifSufs B pre a names).length ≤
      (names.toFinset.filter fun x => pre x / B = a).card := by
  rw [← List.toFinset_card_of_nodup (sr2ifSufs_nodup B pre a names)]
  refine le_trans (card_le_card ?_) (card_image_le (f := fun x => pre x % B))
  intro s hs
  rw [List.mem_toFinset, sr2ifSufs_mem] at hs
  obtain ⟨x, hx, h1, h2⟩ := hs
  exact mem_image.2 ⟨x, mem_filter.2 ⟨List.mem_toFinset.2 hx, h1⟩, h2⟩



/-! ## 2. Lookup with a reserved zero, and exact-once ordinals -/

/-- Lookup in a suffix list: `0` for an empty entry, `1 + suffix` otherwise. -/
def sr2ifLk (l : List ℕ) (u : ℕ) : ℕ := if h : u < l.length then l[u] + 1 else 0



/-- The ordinal of a present suffix recovers it. -/
theorem sr2ifLk_idxOf {l : List ℕ} {s : ℕ} (hs : s ∈ l) : sr2ifLk l (l.idxOf s) = s + 1 := by
  unfold sr2ifLk
  rw [dif_pos (List.idxOf_lt_length_iff.2 hs), List.getElem_idxOf]


/-! ## 3. Enlarged middles -/

theorem sr2if_mid_div {E key u : ℕ} (hu : u < E) : (key * E + u) / E = key := by
  rw [Nat.mul_comm key E, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, add_zero]

theorem sr2if_mid_mod {E key u : ℕ} (hu : u < E) : (key * E + u) % E = u := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu]

theorem sr2if_mid_lt {E n key u : ℕ} (hk : key < n) (hu : u < E) : key * E + u < n * E := by
  have := Nat.mul_le_mul_right E (show key + 1 ≤ n from hk)
  rw [Nat.succ_mul] at this
  omega






/-! ## 4. The endpoint record -/

/-- **Finite incidence record of one endpoint block.** All fields are plain tables, so a native
caller reads addresses directly. -/
structure Sr2IncRec where
  /-- Number of prefixes (the `ACU` digit). -/
  A : ℕ
  /-- Number of suffixes (the `CU` digit). -/
  B : ℕ
  /-- Ordinal radix: the middle is enlarged by this factor. -/
  E : ℕ
  /-- Number of old projected middles. -/
  nKey : ℕ
  /-- The actual local permutations (tables). They are part of the block type. -/
  loc : List (List ℕ)
  /-- Prefix permutation on names `x < A * B`: `pre[x] / B` is the prefix, `pre[x] % B` the
  suffix. -/
  pre : List ℕ
  /-- Its inverse. -/
  preInv : List ℕ
  /-- Incident row names of each old projected middle. -/
  adj : List (List ℕ)

namespace Sr2IncRec

variable (R : Sr2IncRec)

/-- The prefix permutation as a function. -/
def preF (x : ℕ) : ℕ := R.pre.getD x 0

/-- The inverse prefix permutation as a function. -/
def invF (y : ℕ) : ℕ := R.preInv.getD y 0

/-- Incident names of the old middle `key`. -/
def names (key : ℕ) : List ℕ := R.adj.getD key []

/-- Distinct suffixes at (old middle `key`, prefix `a`), in first-insertion order. -/
def sufs (key a : ℕ) : List ℕ := sr2ifSufs R.B R.preF a (R.names key)

/-- The lookup table: `0` when empty, `1 + suffix` otherwise. -/
def lk (key a u : ℕ) : ℕ := sr2ifLk (R.sufs key a) u

/-- The enlarged middle: old projected middle followed by the ordinal. -/
def mid (key u : ℕ) : ℕ := key * R.E + u

/-- The ordinal of suffix `s` at (`key`, `a`): its first (and only) position. -/
def ordOf (key a s : ℕ) : ℕ := (R.sufs key a).idxOf s

/-- The existential incidence relation on (old middle, row prefix, row suffix). -/
def Inc (key acu cu : ℕ) : Prop := ∃ x ∈ R.names key, R.preF x = acu * R.B + cu

instance (key acu cu : ℕ) : Decidable (R.Inc key acu cu) := by
  unfold Inc; infer_instance

/-- **The functional indicator** at (row prefix, enlarged middle, row suffix). -/
def phi (acu abu cu : ℕ) : ℤ := if R.lk (abu / R.E) acu (abu % R.E) = cu + 1 then 1 else 0


/-- `Φ` as a flat list in the `IncProdInst` layout `(acu * ABU + abu) * CU + cu`. -/
def phiList (ABU : ℕ) : List ℤ :=
  (List.range (R.A * ABU * R.B)).map fun idx =>
    R.phi (idx / R.B / ABU) (idx / R.B % ABU) (idx % R.B)

/-- Validity of the record. -/
structure Valid : Prop where
  pre_len : R.pre.length = R.A * R.B
  inv_len : R.preInv.length = R.A * R.B
  pre_lt : ∀ x < R.A * R.B, R.preF x < R.A * R.B
  inv_pre : ∀ x < R.A * R.B, R.invF (R.preF x) = x
  pre_inv : ∀ y < R.A * R.B, R.preF (R.invF y) = y
  adj_len : R.adj.length = R.nKey
  adj_lt : ∀ key, ∀ x ∈ R.names key, x < R.A * R.B
  ord : ∀ key < R.nKey, ∀ a < R.A, (R.sufs key a).length ≤ R.E

variable {R}

theorem mem_sufs {key a s : ℕ} :
    s ∈ R.sufs key a ↔ ∃ x ∈ R.names key, R.preF x / R.B = a ∧ R.preF x % R.B = s :=
  sr2ifSufs_mem

theorem sufs_nodup (key a : ℕ) : (R.sufs key a).Nodup := sr2ifSufs_nodup _ _ _ _

theorem sufs_lt (key a : ℕ) (hB : 0 < R.B) : ∀ s ∈ R.sufs key a, s < R.B := by
  intro s hs
  obtain ⟨x, _, _, rfl⟩ := mem_sufs.1 hs
  exact Nat.mod_lt _ hB


theorem inc_iff {key acu cu : ℕ} (hc : cu < R.B) : R.Inc key acu cu ↔ cu ∈ R.sufs key acu := by
  rw [mem_sufs]
  constructor
  · rintro ⟨x, hx, he⟩
    refine ⟨x, hx, ?_, ?_⟩
    · rw [he, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, add_zero]
    · rw [he, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]
  · rintro ⟨x, hx, h1, h2⟩
    refine ⟨x, hx, ?_⟩
    rw [← h1, ← h2]
    exact (Nat.div_add_mod' _ _).symm


/-- **Explicit address.** An incidence is found at the ordinal `ordOf`. -/
theorem lk_ordOf {key acu cu : ℕ} (hc : cu < R.B) (h : R.Inc key acu cu) :
    R.lk key acu (R.ordOf key acu cu) = cu + 1 :=
  sr2ifLk_idxOf ((inc_iff hc).1 h)

theorem ordOf_lt (hV : R.Valid) {key acu cu : ℕ} (hk : key < R.nKey) (ha : acu < R.A)
    (hc : cu < R.B) (h : R.Inc key acu cu) : R.ordOf key acu cu < R.E :=
  lt_of_lt_of_le (List.idxOf_lt_length_iff.2 ((inc_iff hc).1 h)) (hV.ord key hk acu ha)

theorem mid_lt {key u : ℕ} (hk : key < R.nKey) (hu : u < R.E) : R.mid key u < R.nKey * R.E :=
  sr2if_mid_lt hk hu

theorem mid_div {key u : ℕ} (hu : u < R.E) : R.mid key u / R.E = key := sr2if_mid_div hu

theorem mid_mod {key u : ℕ} (hu : u < R.E) : R.mid key u % R.E = u := sr2if_mid_mod hu


theorem phi_mid {acu key u cu : ℕ} (hu : u < R.E) :
    R.phi acu (R.mid key u) cu = if R.lk key acu u = cu + 1 then 1 else 0 := by
  unfold phi; rw [mid_div hu, mid_mod hu]

theorem phi_bin (acu abu cu : ℕ) : R.phi acu abu cu = 0 ∨ R.phi acu abu cu = 1 := by
  unfold phi; split_ifs <;> simp


/-- An enlarged middle at an incidence is accepted exactly at the recorded suffix. -/
theorem phi_at_ordOf (hV : R.Valid) {key acu cu : ℕ} (hk : key < R.nKey) (ha : acu < R.A)
    (hc : cu < R.B) (h : R.Inc key acu cu) :
    R.phi acu (R.mid key (R.ordOf key acu cu)) cu = 1 := by
  rw [phi_mid (ordOf_lt hV hk ha hc h), if_pos (lk_ordOf hc h)]



/-- An incidence lies at an old middle in range. -/
theorem inc_key_lt (hV : R.Valid) {key acu cu : ℕ} (h : R.Inc key acu cu) : key < R.nKey := by
  obtain ⟨x, hx, _⟩ := h
  by_contra hk
  have : R.names key = [] := by
    unfold names; rw [List.getD_eq_default _ _ (by rw [hV.adj_len]; omega)]
  rw [this] at hx; simp at hx

/-- An incidence has its row prefix in range. -/
theorem inc_acu_lt (hV : R.Valid) {key acu cu : ℕ} (_hc : cu < R.B) (h : R.Inc key acu cu) :
    acu < R.A := by
  obtain ⟨x, hx, he⟩ := h
  have hx' := hV.pre_lt x (hV.adj_lt _ x hx)
  rw [he] at hx'
  by_contra ha
  have := Nat.mul_le_mul_right R.B (not_lt.1 ha)
  omega

/-- The ordinal of an incidence fits the radix (no range hypotheses needed). -/
theorem ordOf_lt' (hV : R.Valid) {key acu cu : ℕ} (hc : cu < R.B) (h : R.Inc key acu cu) :
    R.ordOf key acu cu < R.E :=
  ordOf_lt hV (inc_key_lt hV h) (inc_acu_lt hV hc h) hc h

/-! ### Flat tables -/







/-! ## 5. Equality with the A1 functional indicator (`ModA1Fmt`, `A1IncPlan`) -/










end Sr2IncRec

/-! ## 6. Prefix balancing (`srPrefixBal_exists`) -/

theorem sr2if_preIx_val {A B : ℕ} (z : Fin (A * B)) : (A1IncPrefix.preIx z).val = z.val / B := rfl

theorem sr2if_suffix_val {A B : ℕ} (z : Fin (A * B)) : (A1IncPrefix.suffix z).val = z.val % B :=
  rfl

/-- The table of a permutation of `Fin (A * B)`. -/
def sr2ifPermTab {A B : ℕ} (σ : Equiv.Perm (Fin (A * B))) : List ℕ :=
  (List.range (A * B)).map fun x => if h : x < A * B then (σ ⟨x, h⟩).val else 0

theorem sr2ifPermTab_length {A B : ℕ} (σ : Equiv.Perm (Fin (A * B))) :
    (sr2ifPermTab σ).length = A * B := by simp [sr2ifPermTab]

theorem sr2ifPermTab_getD {A B : ℕ} (σ : Equiv.Perm (Fin (A * B))) {x : ℕ} (hx : x < A * B) :
    (sr2ifPermTab σ).getD x 0 = (σ ⟨x, hx⟩).val := by
  rw [List.getD_eq_getElem _ _ (by rw [sr2ifPermTab_length]; exact hx)]
  simp [sr2ifPermTab, hx]

/-- The record of a balanced permutation `σ` and incidence lists `adj`. -/
def sr2ifOfPerm (A B E nKey : ℕ) (loc : List (List ℕ)) (σ : Equiv.Perm (Fin (A * B)))
    (adj : List (List ℕ)) : Sr2IncRec :=
  ⟨A, B, E, nKey, loc, sr2ifPermTab σ, sr2ifPermTab σ.symm, adj⟩

/-- `adj` lists exactly the names of `S key`. -/
def Sr2IfAdjRep {nKey A B : ℕ} (S : Fin nKey → Finset (Fin (A * B))) (adj : List (List ℕ)) :
    Prop :=
  adj.length = nKey ∧ ∀ key : Fin nKey, ∀ x, x ∈ adj.getD key [] ↔ ∃ y ∈ S key, y.val = x

theorem sr2ifOfPerm_preF {A B E nKey : ℕ} {loc : List (List ℕ)} {σ : Equiv.Perm (Fin (A * B))}
    {adj : List (List ℕ)} (y : Fin (A * B)) :
    (sr2ifOfPerm A B E nKey loc σ adj).preF y.val = (σ y).val :=
  sr2ifPermTab_getD σ y.isLt

/-- **Validity of the balanced record.** -/
theorem sr2ifOfPerm_valid {nKey A B E : ℕ} (loc : List (List ℕ))
    (S : Fin nKey → Finset (Fin (A * B))) (σ : Equiv.Perm (Fin (A * B)))
    {adj : List (List ℕ)} (hadj : Sr2IfAdjRep S adj)
    (hbal : ∀ (key : Fin nKey) (a : Fin A),
      ((S key).filter fun x => A1IncPrefix.preIx (σ x) = a).card ≤ E) :
    (sr2ifOfPerm A B E nKey loc σ adj).Valid := by
  set R := sr2ifOfPerm A B E nKey loc σ adj
  have hpre : ∀ x (hx : x < A * B), R.preF x = (σ ⟨x, hx⟩).val := fun x hx =>
    sr2ifPermTab_getD σ hx
  have hinv : ∀ x (hx : x < A * B), R.invF x = (σ.symm ⟨x, hx⟩).val := fun x hx =>
    sr2ifPermTab_getD σ.symm hx
  refine ⟨sr2ifPermTab_length σ, sr2ifPermTab_length σ.symm, fun x hx => ?_, fun x hx => ?_,
    fun y hy => ?_, hadj.1, fun key x hx => ?_, fun key hk a ha => ?_⟩
  · rw [hpre x hx]; exact (σ _).isLt
  · rw [hinv _ (by rw [hpre x hx]; exact (σ _).isLt)]
    simp only [hpre x hx, Fin.eta, Equiv.symm_apply_apply]
  · rw [hpre _ (by rw [hinv y hy]; exact (σ.symm _).isLt)]
    simp only [hinv y hy, Fin.eta, Equiv.apply_symm_apply]
  · by_cases hk : key < nKey
    · obtain ⟨y, _, rfl⟩ := (hadj.2 ⟨key, hk⟩ x).1 hx
      exact y.isLt
    · have : R.names key = [] := by
        change adj.getD key [] = []
        rw [List.getD_eq_default _ _ (by rw [hadj.1]; omega)]
      rw [this] at hx; simp at hx
  · refine le_trans (sr2ifSufs_length_le _ _ _ _) (le_trans ?_ (hbal ⟨key, hk⟩ ⟨a, ha⟩))
    refine le_trans (card_le_card ?_) (card_image_le (f := Fin.val))
    intro x hx
    rw [mem_filter, List.mem_toFinset] at hx
    obtain ⟨y, hy, rfl⟩ := (hadj.2 ⟨key, hk⟩ x).1 hx.1
    refine mem_image.2 ⟨y, mem_filter.2 ⟨hy, ?_⟩, rfl⟩
    apply Fin.ext
    rw [sr2if_preIx_val]
    change (σ y).val / B = a
    rw [← hx.2]
    exact (congrArg (· / B) (hpre y.val y.isLt)).symm

/-- Every member of `S key` is an incidence of the record, at prefix and suffix of `σ y`. -/
theorem sr2ifOfPerm_inc {nKey A B E : ℕ} (loc : List (List ℕ))
    (S : Fin nKey → Finset (Fin (A * B))) (σ : Equiv.Perm (Fin (A * B)))
    {adj : List (List ℕ)} (hadj : Sr2IfAdjRep S adj) {key : Fin nKey} {y : Fin (A * B)}
    (hy : y ∈ S key) :
    (sr2ifOfPerm A B E nKey loc σ adj).Inc key (A1IncPrefix.preIx (σ y)) (A1IncPrefix.suffix (σ y)) := by
  refine ⟨y.val, (hadj.2 key y.val).2 ⟨y, hy, rfl⟩, ?_⟩
  rw [sr2ifOfPerm_preF, sr2if_preIx_val, sr2if_suffix_val]
  change (σ y).val = (σ y).val / B * B + (σ y).val % B
  exact (Nat.div_add_mod' _ _).symm

/-- **Balanced finite interface.** Under the hypotheses of `srPrefixBal_exists`, there is a
prefix permutation `σ` such that for every incidence list `adj` of `S` the record with ordinal
radix `2k` is valid, and every `y ∈ S key` has the **explicit** enlarged middle
`mid key (ordOf …) < nKey * 2k` at which the indicator is `1`. -/
theorem sr2if_balanced_exists {nKey A B k : ℕ} (S : Fin nKey → Finset (Fin (A * B)))
    (hb : 0 < B) (hk : 16 ≤ k) (hs : ∀ key, (S key).card ≤ A)
    (ht : nKey * A ≤ 2 ^ (2 * (2 * k))) :
    ∃ σ : Equiv.Perm (Fin (A * B)), ∀ (loc : List (List ℕ)) (adj : List (List ℕ)),
      Sr2IfAdjRep S adj →
      let R := sr2ifOfPerm A B (2 * k) nKey loc σ adj
      R.Valid ∧ ∀ (key : Fin nKey), ∀ y ∈ S key,
        R.Inc key (A1IncPrefix.preIx (σ y)) (A1IncPrefix.suffix (σ y)) ∧
        R.ordOf key (A1IncPrefix.preIx (σ y)) (A1IncPrefix.suffix (σ y)) < 2 * k ∧
        R.lk key (A1IncPrefix.preIx (σ y))
            (R.ordOf key (A1IncPrefix.preIx (σ y)) (A1IncPrefix.suffix (σ y))) =
          (A1IncPrefix.suffix (σ y)).val + 1 ∧
        R.mid key (R.ordOf key (A1IncPrefix.preIx (σ y)) (A1IncPrefix.suffix (σ y))) <
          nKey * (2 * k) ∧
        R.phi (A1IncPrefix.preIx (σ y))
            (R.mid key (R.ordOf key (A1IncPrefix.preIx (σ y)) (A1IncPrefix.suffix (σ y))))
            (A1IncPrefix.suffix (σ y)) = 1 := by
  obtain ⟨σ, _, _, hbal, _⟩ := srPrefixBal_exists S hb hk hs (by rwa [Fintype.card_fin])
  refine ⟨σ, fun loc adj hadj => ?_⟩
  intro R
  have hV : R.Valid := sr2ifOfPerm_valid loc S σ hadj fun key a => (hbal key a).le
  refine ⟨hV, fun key y hy => ?_⟩
  have hinc := sr2ifOfPerm_inc (E := 2 * k) loc S σ hadj hy
  have hc : (A1IncPrefix.suffix (σ y)).val < R.B := (A1IncPrefix.suffix (σ y)).isLt
  have hord := Sr2IncRec.ordOf_lt' hV hc hinc
  exact ⟨hinc, hord, Sr2IncRec.lk_ordOf hc hinc, Sr2IncRec.mid_lt key.isLt hord,
    Sr2IncRec.phi_at_ordOf hV key.isLt (A1IncPrefix.preIx (σ y)).isLt hc hinc⟩



end APSPResearch.Modular.SharedRows

end
end

module

public import Submission.M104
public import Submission.M51
public import Submission.M54
public import Submission.M66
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
# W14: type grouping for mixed and actual tables (`ModSr2IncTypes`)

A *type* is the endpoint together with its whole local indicator; there
are `H` of them (`H = H_b` is fixed once `b` is). With multiplicities `n_i`, `T = Σ n_i`, a constant
`K` chosen after `H`, `t = ⌊T/K⌋` and `k_i = ⌈n_i/t⌉`, one mixed block with `k_i` copies of type
`i`, repeated `t` times, holds all real blocks.

1. **Counting** (`sr2itRep`, `sr2itCopies`): `n_i ≤ t·k_i ≤ n_i + t − 1`, `k_i = 0` iff `n_i = 0`,
   `Σ k_i < 2K + H` (`sr2it_copies_sum_lt`), padding `Σ (t k_i − n_i) ≤ (t−1)·H`, and the
   **extra rate** `t Σ k_i c_i ≤ Σ n_i c_i + (T/K) Σ c_i` (`sr2it_cost_le`), i.e. `O(H/K)` relative to
   `T`. The coefficient bound `Bd ≤ 2^{M t κ}` of `IncProdRate` with one `κ` (`sr2it_bd_le`).
2. **The finite menu** (`sr2itFactors`, `sr2itMenu`): for type templates `ty i : IncFactor` (a sparse
   factor `.sparse a_i m_i` with `m_i = b′C_i/M` from W13, or a dense one), the entry for copy
   counts `ks` is `[ty_i scaled by ks i]`; all entries with `ks ≤ B` form a finite menu. Prices add
   (`sr2itFactors_price`); `IncProdRate` holds for it (`sr2itMenu_incProdRate`) and for every
   admissible menu (`sr2it_okMenu_incProdRate`, from the proved IP parts).
3. **`IncPhiSplit` from per-group tables** (`sr2itPhi`, `sr2itPhi_split`, `sr2itPhi_mix`): the flat
   `Φ` whose entries are products of one table per group satisfies `IncPhiSplit`, is `0/1` if the
   tables are, and has the right length. Per factor, the `k`-fold power of a block table
   (`sr2itPowTab`).
4. **The `t`-th power is the product of all slot tables** (`sr2it_incPhi_eq`,
   `sr2it_incPhi_types`), **dummy slots** at a fixed valid triple have weight one
   (`sr2it_incPhi_real`), and **empty support gives zero** (`sr2it_incPhi_zero`,
   `sr2it_incProdCoeff_zero`).
5. **The two digit orders** (`sr2itEncD` for `incDigit`, block 0 least significant; `sr2itEncS`
   for `incSplitDigit`, group 0 most significant) with inverses, and the slot coordinate
   permutation `sr2itFlat`/`sr2itSlot` (`sr2itSlot_flat`, `sr2itFlat_slot`, `sr2itFlat_lt`);
   real occurrence `r` of a type sits at slot `(r / k, r % k)` (`sr2itSlotOf_*`).
-/

namespace APSPResearch
namespace Modular

open Finset

/-! ## 1. Counting -/

/-- `t = ⌊T/K⌋`. -/
def sr2itRep (K T : ℕ) : ℕ := T / K

/-- `k = ⌈n/t⌉`. -/
def sr2itCopies (t n : ℕ) : ℕ := (n + t - 1) / t

theorem sr2itRep_pos {K T : ℕ} (hK : 0 < K) (hT : K ≤ T) : 0 < sr2itRep K T := Nat.div_pos hT hK

theorem sr2itRep_le_div (K T : ℕ) : (sr2itRep K T : ℝ) ≤ (T : ℝ) / K := Nat.cast_div_le

/-- `T < K·t + K`. -/
theorem sr2itRep_lt (K T : ℕ) (hK : 0 < K) : T < K * sr2itRep K T + K := by
  unfold sr2itRep
  have h1 := Nat.div_add_mod T K
  have h2 := Nat.mod_lt T hK
  omega


theorem sr2itCopies_ge {t : ℕ} (ht : 0 < t) (n : ℕ) : n ≤ t * sr2itCopies t n := by
  unfold sr2itCopies
  have h2 := Nat.div_add_mod (n + t - 1) t
  have h3 := Nat.mod_lt (n + t - 1) ht
  omega

theorem sr2itCopies_le (t n : ℕ) : t * sr2itCopies t n ≤ n + (t - 1) := by
  unfold sr2itCopies
  have h2 := Nat.div_add_mod (n + t - 1) t
  omega



/-- **Factor count.** `Σ k_i < 2K + H` (handoff: "at most `2K+H_b` factors"). -/
theorem sr2it_copies_sum_lt {H K : ℕ} (ns : Fin H → ℕ) (hK : 0 < K) (hT : K ≤ ∑ i, ns i) :
    ∑ i, sr2itCopies (sr2itRep K (∑ i, ns i)) (ns i) < 2 * K + H := by
  set T := ∑ i, ns i with hTdef
  set t := sr2itRep K T with htdef
  have ht : 0 < t := sr2itRep_pos hK hT
  have h1 : t * ∑ i, sr2itCopies t (ns i) ≤ T + H * (t - 1) := by
    rw [Finset.mul_sum]
    calc ∑ i, t * sr2itCopies t (ns i) ≤ ∑ i, (ns i + (t - 1)) :=
          Finset.sum_le_sum fun i _ => sr2itCopies_le t (ns i)
      _ = T + H * (t - 1) := by
          rw [Finset.sum_add_distrib]; simp [T]
  have h2 := sr2itRep_lt K T hK
  rw [← htdef] at h2
  have h3 : K ≤ K * t := Nat.le_mul_of_pos_right K ht
  have h4 : H * (t - 1) ≤ H * t := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h5 : t * (2 * K + H) = 2 * (K * t) + H * t := by ring
  have h6 : t * ∑ i, sr2itCopies t (ns i) < t * (2 * K + H) := by omega
  exact Nat.lt_of_mul_lt_mul_left h6



/-- **Extra rate `O(H/K)`.** For nonnegative per-copy costs `c_i`,
`t Σ k_i c_i ≤ Σ n_i c_i + (T/K) Σ c_i`. -/
theorem sr2it_cost_le {H K : ℕ} (ns : Fin H → ℕ) (c : Fin H → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (sr2itRep K (∑ i, ns i) : ℝ) * ∑ i, (sr2itCopies (sr2itRep K (∑ i, ns i)) (ns i) : ℝ) * c i ≤
      ∑ i, (ns i : ℝ) * c i + ((∑ i, ns i : ℕ) : ℝ) / K * ∑ i, c i := by
  set T := ∑ i, ns i
  set t := sr2itRep K T
  have htT : (t : ℝ) ≤ (T : ℝ) / K := sr2itRep_le_div K T
  have hsum : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ => hc i
  have hstep : ∀ i, (t : ℝ) * ((sr2itCopies t (ns i) : ℝ) * c i) ≤ (ns i : ℝ) * c i + t * c i := by
    intro i
    have h1 : (t * sr2itCopies t (ns i) : ℕ) ≤ ns i + t := by
      have := sr2itCopies_le t (ns i); omega
    have h1' : (t : ℝ) * (sr2itCopies t (ns i) : ℝ) ≤ (ns i : ℝ) + t := by exact_mod_cast h1
    nlinarith [hc i]
  calc (t : ℝ) * ∑ i, (sr2itCopies t (ns i) : ℝ) * c i
        = ∑ i, (t : ℝ) * ((sr2itCopies t (ns i) : ℝ) * c i) := by rw [Finset.mul_sum]
    _ ≤ ∑ i, ((ns i : ℝ) * c i + t * c i) := Finset.sum_le_sum fun i _ => hstep i
    _ = ∑ i, (ns i : ℝ) * c i + t * ∑ i, c i := by rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ i, (ns i : ℝ) * c i + (T : ℝ) / K * ∑ i, c i := by gcongr


/-! ## 2. The finite menu -/

/-- `k` copies of a factor template (multiplicity scaled by `k`). -/
def sr2itScale (k : ℕ) : IncFactor → IncFactor
  | .sparse a m => .sparse a (k * m)
  | .dense l w c m => .dense l w c (k * m)


theorem sr2itScale_price (k : ℕ) (f : IncFactor) : (sr2itScale k f).price = (k : ℝ) * f.price := by
  cases f <;> simp [sr2itScale, IncFactor.price] <;> ring

theorem sr2itScale_dims1 (k M : ℕ) (f : IncFactor) : (sr2itScale k f).dims1 M = f.dims1 M := by
  cases f <;> rfl

theorem sr2itScale_mult (k : ℕ) (f : IncFactor) : (sr2itScale k f).mult = k * f.mult := by
  cases f <;> rfl

/-- The mixed block of a grouping: one factor per type, `ks i` copies of template `ty i`
(a factor with `ks i = 0` has trivial dimensions and price `0`). -/
def sr2itFactors {H : ℕ} (ty : Fin H → IncFactor) (ks : Fin H → ℕ) : List IncFactor :=
  List.ofFn fun i => sr2itScale (ks i) (ty i)


/-- **Price of a grouped block**: `Σ_i k_i · price(ty i)`. -/
theorem sr2itFactors_price {H : ℕ} (ty : Fin H → IncFactor) (ks : Fin H → ℕ) :
    incMixPrice (sr2itFactors ty ks) = ∑ i, (ks i : ℝ) * (ty i).price := by
  simp only [incMixPrice, sr2itFactors, List.map_ofFn, List.sum_ofFn, Function.comp_def,
    sr2itScale_price]


/-- The finite menu of all groupings with at most `B` copies per type, at base `M`
(`B = 2K + H` suffices by `sr2it_copies_sum_lt`). -/
noncomputable def sr2itMenu {H : ℕ} (ty : Fin H → IncFactor) (B M : ℕ) :
    List (List IncFactor × ℕ) :=
  (Fintype.piFinset fun _ : Fin H => Finset.range (B + 1)).toList.map
    fun ks => (sr2itFactors ty ks, M)

theorem sr2itMenu_mem {H : ℕ} (ty : Fin H → IncFactor) {B : ℕ} (M : ℕ) {ks : Fin H → ℕ}
    (hks : ∀ i, ks i ≤ B) : (sr2itFactors ty ks, M) ∈ sr2itMenu ty B M := by
  refine List.mem_map.mpr ⟨ks, ?_, rfl⟩
  rw [Finset.mem_toList, Fintype.mem_piFinset]
  intro i; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hks i))






/-! ## 3. `Φ` from one table per group -/

/-- Flat `U`-leg table whose entry is the product over groups of `φs j` at the group digits
(group 0 most significant, `incSplitDigit`). -/
def sr2itPhi (us : List (ℕ × ℕ × ℕ)) (φs : ℕ → ℕ → ℕ → ℕ → ℤ) : List ℤ :=
  (List.range ((us.map (·.1)).prod * (us.map (·.2.1)).prod * (us.map (·.2.2)).prod)).map
    fun idx => ∏ j ∈ range us.length,
      φs j (incSplitDigit (us.map (·.1)) (idx / (us.map (·.2.2)).prod / (us.map (·.2.1)).prod) j)
        (incSplitDigit (us.map (·.2.1)) (idx / (us.map (·.2.2)).prod % (us.map (·.2.1)).prod) j)
        (incSplitDigit (us.map (·.2.2)) (idx % (us.map (·.2.2)).prod) j)

theorem sr2itPhi_length (us : List (ℕ × ℕ × ℕ)) (φs : ℕ → ℕ → ℕ → ℕ → ℤ) :
    (sr2itPhi us φs).length =
      (us.map (·.1)).prod * (us.map (·.2.1)).prod * (us.map (·.2.2)).prod := by
  simp [sr2itPhi]

private theorem sr2it_mul_add_lt {a b A B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B :=
  calc a * B + b < a * B + B := by omega
    _ = (a + 1) * B := by ring
    _ ≤ A * B := Nat.mul_le_mul_right _ ha

private theorem sr2it_divmod {x y C : ℕ} (hy : y < C) : (x * C + y) % C = y ∧ (x * C + y) / C = x := by
  have hC : 0 < C := by omega
  rw [add_comm]
  exact ⟨by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy],
    by rw [Nat.add_mul_div_right _ _ hC, Nat.div_eq_of_lt hy, zero_add]⟩

theorem sr2itPhi_getD (us : List (ℕ × ℕ × ℕ)) (φs : ℕ → ℕ → ℕ → ℕ → ℤ) {acu abu cu : ℕ}
    (hacu : acu < (us.map (·.1)).prod) (habu : abu < (us.map (·.2.1)).prod)
    (hcu : cu < (us.map (·.2.2)).prod) :
    (sr2itPhi us φs).getD ((acu * (us.map (·.2.1)).prod + abu) * (us.map (·.2.2)).prod + cu) 0 =
      ∏ j ∈ range us.length,
        φs j (incSplitDigit (us.map (·.1)) acu j) (incSplitDigit (us.map (·.2.1)) abu j)
          (incSplitDigit (us.map (·.2.2)) cu j) := by
  have hidx := sr2it_mul_add_lt (sr2it_mul_add_lt hacu habu) hcu
  obtain ⟨h1, h2⟩ := sr2it_divmod (x := acu * (us.map (·.2.1)).prod + abu) hcu
  obtain ⟨h3, h4⟩ := sr2it_divmod (x := acu) habu
  simp only [sr2itPhi, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx,
    Option.map_some, Option.getD_some, h1, h2, h3, h4]

/-- **`IncPhiSplit` from per-group tables.** -/
theorem sr2itPhi_split (us : List (ℕ × ℕ × ℕ)) (φs : ℕ → ℕ → ℕ → ℕ → ℤ) (d : ShareDims)
    (hA : d.ACU = (us.map (·.1)).prod) (hB : d.ABU = (us.map (·.2.1)).prod)
    (hC : d.CU = (us.map (·.2.2)).prod) : IncPhiSplit us d (sr2itPhi us φs) := by
  refine ⟨hA, hB, hC, φs, fun acu hacu abu habu cu hcu => ?_⟩
  rw [hB, hC]
  exact sr2itPhi_getD us φs (hA ▸ hacu) (hB ▸ habu) (hC ▸ hcu)

/-- The same at a mixed block. -/
theorem sr2itPhi_mix (fs : List IncFactor) (M : ℕ) (φs : ℕ → ℕ → ℕ → ℕ → ℤ) :
    IncPhiSplit (incMixUs fs M) (incMixDims fs M) (sr2itPhi (incMixUs fs M) φs) ∧
      (sr2itPhi (incMixUs fs M) φs).length =
        (incMixDims fs M).ACU * (incMixDims fs M).ABU * (incMixDims fs M).CU := by
  obtain ⟨h1, h2, h3⟩ := ipUs_prod M fs
  exact ⟨sr2itPhi_split _ φs _ h1.symm h2.symm h3.symm, by rw [sr2itPhi_length, h1, h2, h3]⟩

theorem sr2it_prod01 {ι : Type*} (s : Finset ι) (f : ι → ℤ) (h : ∀ i ∈ s, f i = 0 ∨ f i = 1) :
    ∏ i ∈ s, f i = 0 ∨ ∏ i ∈ s, f i = 1 := by
  refine Finset.prod_induction f (fun v => v = 0 ∨ v = 1) ?_ (Or.inr rfl) h
  rintro a b (rfl | rfl) (rfl | rfl) <;> simp

/-- `0/1` tables give a `0/1` `Φ`. -/
theorem sr2itPhi_bin (us : List (ℕ × ℕ × ℕ)) {φs : ℕ → ℕ → ℕ → ℕ → ℤ}
    (h : ∀ j a b c, φs j a b c = 0 ∨ φs j a b c = 1) : ∀ v ∈ sr2itPhi us φs, v = 0 ∨ v = 1 := by
  intro v hv
  simp only [sr2itPhi, List.mem_map, List.mem_range] at hv
  obtain ⟨_, _, rfl⟩ := hv
  exact sr2it_prod01 _ _ fun j _ => h _ _ _ _

/-- The `k`-fold Kronecker power of one block table `ψ` on `u = (ACU₁, ABU₁, CU₁)` (copy `c` is
digit `c`, least significant first, as in `incPhi`). -/
def sr2itPowTab (u : ℕ × ℕ × ℕ) (k : ℕ) (ψ : ℕ → ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ :=
  fun a b c => ∏ cc ∈ range k, ψ (incDigit u.1 a cc) (incDigit u.2.1 b cc) (incDigit u.2.2 c cc)

theorem sr2itPowTab_bin (u : ℕ × ℕ × ℕ) (k : ℕ) {ψ : ℕ → ℕ → ℕ → ℤ}
    (h : ∀ a b c, ψ a b c = 0 ∨ ψ a b c = 1) (a b c : ℕ) :
    sr2itPowTab u k ψ a b c = 0 ∨ sr2itPowTab u k ψ a b c = 1 :=
  sr2it_prod01 _ _ fun _ _ => h _ _ _


/-! ## 4. The `t`-th power -/








/-! ## 5. The two digit orders and the slot permutation -/

/-- Encoding for `incDigit` (digit `s` has weight `D^s`). -/
def sr2itEncD (D : ℕ) (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => sr2itEncD D g t + g t * D ^ t

theorem sr2itEncD_lt {D : ℕ} {g : ℕ → ℕ} : ∀ {t : ℕ}, (∀ s < t, g s < D) → sr2itEncD D g t < D ^ t
  | 0, _ => by simp [sr2itEncD]
  | t + 1, hg => by
    have ih := sr2itEncD_lt (t := t) fun s hs => hg s (by omega)
    have h1 : (g t + 1) * D ^ t ≤ D * D ^ t := Nat.mul_le_mul_right _ (hg t (by omega))
    rw [add_mul, one_mul] at h1
    simp only [sr2itEncD, pow_succ, mul_comm (D ^ t) D]
    omega

theorem sr2itEncD_congr {D : ℕ} {g g' : ℕ → ℕ} : ∀ {t : ℕ}, (∀ s < t, g s = g' s) →
    sr2itEncD D g t = sr2itEncD D g' t
  | 0, _ => rfl
  | t + 1, h => by
    simp only [sr2itEncD, sr2itEncD_congr (t := t) fun s hs => h s (by omega), h t (by omega)]

theorem sr2itEncD_digit {D : ℕ} (hD : 0 < D) {g : ℕ → ℕ} : ∀ {t : ℕ}, (∀ s < t, g s < D) →
    ∀ s < t, incDigit D (sr2itEncD D g t) s = g s
  | 0, _, s, hs => absurd hs (Nat.not_lt_zero _)
  | t + 1, hg, s, hs => by
    have hlt := sr2itEncD_lt (t := t) fun s' hs' => hg s' (by omega)
    unfold incDigit
    simp only [sr2itEncD]
    rcases Nat.lt_or_ge s t with hst | hst
    · have hpow : D ^ t = D ^ s * (D ^ (t - s - 1) * D) := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      rw [hpow, show g t * (D ^ s * (D ^ (t - s - 1) * D)) = g t * D ^ (t - s - 1) * D * D ^ s by
          ring, Nat.add_mul_div_right _ _ (pow_pos hD s), Nat.add_mul_mod_self_right]
      exact sr2itEncD_digit hD (fun s' hs' => hg s' (by omega)) s hst
    · have hst' : s = t := by omega
      subst hst'
      rw [Nat.add_mul_div_right _ _ (pow_pos hD s), Nat.div_eq_of_lt hlt, zero_add,
        Nat.mod_eq_of_lt (hg s (by omega))]

theorem sr2itEncD_mod (D v : ℕ) : ∀ t : ℕ, sr2itEncD D (incDigit D v) t = v % D ^ t
  | 0 => by simp [sr2itEncD, Nat.mod_one]
  | t + 1 => by
    rw [sr2itEncD, sr2itEncD_mod D v t, Nat.mod_pow_succ, incDigit, mul_comm]

theorem sr2itEncD_digits {D v t : ℕ} (hv : v < D ^ t) : sr2itEncD D (incDigit D v) t = v := by
  rw [sr2itEncD_mod, Nat.mod_eq_of_lt hv]

/-- Encoding for `incSplitDigit` (group 0 most significant). -/
def sr2itEncS : List ℕ → (ℕ → ℕ) → ℕ
  | [], _ => 0
  | _ :: bs, g => g 0 * bs.prod + sr2itEncS bs (fun j => g (j + 1))

theorem sr2itEncS_lt : ∀ (bs : List ℕ) (g : ℕ → ℕ), (∀ j < bs.length, g j < bs.getD j 1) →
    sr2itEncS bs g < bs.prod
  | [], _, _ => by simp [sr2itEncS]
  | b :: bs, g, hg => by
    have ih := sr2itEncS_lt bs (fun j => g (j + 1)) fun j hj => by
      simpa using hg (j + 1) (by simp; omega)
    have h0 : g 0 < b := by simpa using hg 0 (by simp)
    have h1 : (g 0 + 1) * bs.prod ≤ b * bs.prod := Nat.mul_le_mul_right _ h0
    rw [add_mul, one_mul] at h1
    simp only [sr2itEncS, List.prod_cons]
    omega

theorem sr2itEncS_congr : ∀ (bs : List ℕ) {g g' : ℕ → ℕ}, (∀ j < bs.length, g j = g' j) →
    sr2itEncS bs g = sr2itEncS bs g'
  | [], _, _, _ => rfl
  | _ :: bs, g, g', h => by
    simp only [sr2itEncS, h 0 (by simp),
      sr2itEncS_congr bs (g := fun j => g (j + 1)) (g' := fun j => g' (j + 1))
        fun j hj => h (j + 1) (by simp; omega)]

theorem sr2itEncS_digit : ∀ (bs : List ℕ) (g : ℕ → ℕ), (∀ j < bs.length, g j < bs.getD j 1) →
    ∀ j < bs.length, incSplitDigit bs (sr2itEncS bs g) j = g j
  | [], _, _, j, hj => absurd hj (by simp)
  | b :: bs, g, hg, j, hj => by
    have hlt := sr2itEncS_lt bs (fun j => g (j + 1)) fun j hj => by
      simpa using hg (j + 1) (by simp; omega)
    have hall := sr2itEncS_lt (b :: bs) g hg
    simp only [List.prod_cons] at hall
    obtain ⟨hm, hd⟩ := sr2it_divmod (x := g 0) hlt
    cases j with
    | zero =>
      rw [ipDigit_zero b bs _ hall]
      simp only [sr2itEncS]; exact hd
    | succ j =>
      rw [ipDigit_succ]
      simp only [sr2itEncS]; rw [hm]
      exact sr2itEncS_digit bs _ (fun j hj => by simpa using hg (j + 1) (by simp; omega)) j
        (by simpa using hj)

theorem sr2itEncS_digits : ∀ (bs : List ℕ) {v : ℕ}, v < bs.prod →
    sr2itEncS bs (incSplitDigit bs v) = v
  | [], v, hv => by simp at hv; simp [sr2itEncS, hv]
  | b :: bs, v, hv => by
    simp only [List.prod_cons] at hv
    have hP : 0 < bs.prod := by
      rcases Nat.eq_zero_or_pos bs.prod with h | h
      · rw [h, mul_zero] at hv; omega
      · exact h
    simp only [sr2itEncS]
    rw [ipDigit_zero b bs v hv]
    have hfun : (fun j => incSplitDigit (b :: bs) v (j + 1)) = incSplitDigit bs (v % bs.prod) :=
      funext fun j => ipDigit_succ b bs v j
    rw [hfun, sr2itEncS_digits bs (Nat.mod_lt v hP), Nat.div_add_mod']

theorem sr2it_splitDigit_lt (bs : List ℕ) (v j : ℕ) (h : 0 < bs.getD j 1) :
    incSplitDigit bs v j < bs.getD j 1 := Nat.mod_lt _ h



/-- Shape hypotheses: group `j` has `kk j` copies of a block of size `ub j`, and `D = Π groups`. -/
structure Sr2itShape (D : ℕ) (bs : List ℕ) (ub kk : ℕ → ℕ) : Prop where
  grp : ∀ j < bs.length, bs.getD j 1 = ub j ^ kk j
  pos : ∀ j < bs.length, 0 < ub j
  prod : D = bs.prod









end Modular
end APSPResearch

end
end

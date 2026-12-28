module

public import Submission.M111
public import Submission.M116
public import Submission.M117
public import Submission.M119
public import Submission.M127
public meta import Submission.M3
public import Submission.M35
public import Submission.M53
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
# W16(d) nested kind: the cell-factorized rational estimator (`ModSr2LayNestedKindEst`)

Generic in the digits
`Fin nd → Fin rad`.

**Data.** A *cell* `c` reads the digit values at the indices `c.ix` and returns a rational
local factor `c.loc` of them (`Sr2lnkeCell.ev`). A *term* is a weight times a product of cells
(`Sr2lnkeTerm.ev`); a *test* is a list of terms (`sr2lnkeTest`). For the nested kind, a term is a
tag pair (weight = mass/row count) and its cells are the blocks `β`, each reading the `ι`/`φ`
digits of the two tags in block `β` with the local factor `θ^{σ_β}`.

**The estimator** (`sr2lnkePe`) is defined by the cell-factorized formula
`pe pre = min ⌊D · Σ_{i < nA} (Σ_terms wt · Π_cells cellMean c pre) / Z_i⌋ (D·nA + 1)`, with
`cellMean c pre` the mean of `c.loc` over the digits of `c.ix` left free by the prefix
(`rad^{|c.ix|}` assignments, `Sr2lnkeCell.cm`), and `Z_i` the same at the empty prefix. So a
call costs (number of terms) × (cells per term) × `rad^{max |c.ix|}`.

**Proved:**
* `sr2lnke_ext_eq`: completions of a valid prefix form a box `Fintype.piFinset`.
* `sr2lnke_box_mul`: on a box, the mean of `f · h` with `f`, `h` depending on complementary
  coordinates is the product of the means (by the mixing involution).
* `sr2lnke_cell_mean`: the conditional mean of a cell is `Sr2lnkeCell.cm`.
* `sr2lnke_term_mean`: if the cells of a term read pairwise disjoint digits, its conditional mean is
  `wt · Π cellMean` (the cell factorization).
* `sr2lnke_pe_eq`: at valid prefixes, `pe` is `min ⌊D · mean of pot⌋ …` with
  `pot = Σ_i test_i / Z_i`.
* `sr2lnke_pe_step`, `sr2lnke_pe_init`, `sr2lnke_pe_le` (`pe_word`), and
  `sr2lnke_pe_final`: at a good frame, `test_i φ ≤ (nA + 1/D) · Z_i`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Cells, terms, tests -/

/-- The value of digit `i` (`0` out of range). -/
def sr2lnkeDig {nd rad : ℕ} (φ : Fin nd → Fin rad) (i : ℕ) : ℕ :=
  if h : i < nd then (φ ⟨i, h⟩).val else 0

/-- A cell: digit indices and a rational local factor of their values. -/
structure Sr2lnkeCell where
  ix : List ℕ
  loc : List ℕ → ℚ

/-- The value of a cell at digits `φ`. -/
def Sr2lnkeCell.ev {nd rad : ℕ} (c : Sr2lnkeCell) (φ : Fin nd → Fin rad) : ℚ :=
  c.loc (c.ix.map (sr2lnkeDig φ))

/-- A term: a weight times a product of cells. -/
structure Sr2lnkeTerm where
  wt : ℚ
  cells : List Sr2lnkeCell

def Sr2lnkeTerm.ev {nd rad : ℕ} (t : Sr2lnkeTerm) (φ : Fin nd → Fin rad) : ℚ :=
  t.wt * (t.cells.map fun c => c.ev φ).prod

/-- A test: a sum of terms. -/
def sr2lnkeTest {nd rad : ℕ} (ts : List Sr2lnkeTerm) (φ : Fin nd → Fin rad) : ℚ :=
  (ts.map fun t => t.ev φ).sum

/-! ## 2. Boxes -/

/-- The digit box of a prefix: fixed digits below its length, free above. -/
def sr2lnkeBox (rad : ℕ) (pre : List ℕ) {nd : ℕ} (i : Fin nd) : Finset (Fin rad) :=
  if h : i.val < pre.length then
    (if h' : pre[i.val] < rad then {⟨pre[i.val], h'⟩} else ∅)
  else univ

/-- A prefix is valid: not longer than `nd`, digits below `rad`. -/
def Sr2lnkeValid (nd rad : ℕ) (pre : List ℕ) : Prop :=
  pre.length ≤ nd ∧ ∀ x ∈ pre, x < rad

theorem sr2lnke_ext_eq {nd rad : ℕ} {pre : List ℕ} (hv : Sr2lnkeValid nd rad pre) :
    sr2lceExt nd rad pre = Fintype.piFinset (sr2lnkeBox rad pre (nd := nd)) := by
  ext φ
  simp only [sr2lceExt, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  rw [List.prefix_iff_eq_take]
  constructor
  · intro h i
    unfold sr2lnkeBox
    split
    · rename_i hi
      have hx : pre[i.val] = (φ i).val := by
        rw [List.getElem_of_eq h hi]
        simp [sr2lcDigits]
      rw [dif_pos (hx ▸ (φ i).isLt), mem_singleton]
      exact Fin.ext hx.symm
    · exact mem_univ _
  · intro h
    apply List.ext_getElem
    · simp [sr2lce_digits_length, hv.1]
    · intro n h1 h2
      have hn : n < nd := lt_of_lt_of_le h1 hv.1
      have hi := h ⟨n, hn⟩
      unfold sr2lnkeBox at hi
      rw [dif_pos h1] at hi
      split at hi
      · rw [mem_singleton] at hi
        simp only [List.getElem_take, sr2lcDigits, List.getElem_ofFn, hi]
      · simp at hi

/-! ## 3. Locality and the mixing involution -/

/-- `f` depends only on the coordinates in `P`. -/
def Sr2lnkeLoc {ι X : Type*} (P : ι → Prop) (f : (ι → X) → ℚ) : Prop :=
  ∀ φ ψ : ι → X, (∀ i, P i → φ i = ψ i) → f φ = f ψ

theorem sr2lnke_loc_mono {ι X : Type*} {P Q : ι → Prop} {f : (ι → X) → ℚ}
    (hf : Sr2lnkeLoc P f) (hPQ : ∀ i, P i → Q i) : Sr2lnkeLoc Q f :=
  fun φ ψ h => hf φ ψ fun i hi => h i (hPQ i hi)

/-- Mixing: `φ` on `p`, `ψ` off `p`. -/
def sr2lnkeMix {ι X : Type*} (p : ι → Prop) [DecidablePred p] (φ ψ : ι → X) : ι → X :=
  fun i => if p i then φ i else ψ i

/-- **Box means are multiplicative** over complementary coordinates. -/
theorem sr2lnke_box_mul {ι X : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq X]
    (t : ι → Finset X) (p : ι → Prop) [DecidablePred p] (f h : (ι → X) → ℚ)
    (hf : Sr2lnkeLoc p f) (hh : Sr2lnkeLoc (fun i => ¬ p i) h) :
    (∑ φ ∈ Fintype.piFinset t, f φ * h φ) * ((Fintype.piFinset t).card : ℚ) =
      (∑ φ ∈ Fintype.piFinset t, f φ) * (∑ φ ∈ Fintype.piFinset t, h φ) := by
  set s := Fintype.piFinset t
  have hmix : ∀ φ ∈ s, ∀ ψ ∈ s, sr2lnkeMix p φ ψ ∈ s := by
    intro φ hφ ψ hψ
    rw [Fintype.mem_piFinset] at hφ hψ ⊢
    intro i; unfold sr2lnkeMix; split
    · exact hφ i
    · exact hψ i
  rw [sum_mul_sum, ← sum_product']
  have e1 : ∀ x ∈ s ×ˢ s, f x.1 * h x.2 =
      (fun y : (ι → X) × (ι → X) => f y.1 * h y.1)
        (sr2lnkeMix p x.1 x.2, sr2lnkeMix p x.2 x.1) := by
    intro x _
    simp only
    congr 1
    · exact hf _ _ fun i hi => by simp [sr2lnkeMix, hi]
    · exact hh _ _ fun i hi => by simp [sr2lnkeMix, hi]
  rw [sum_congr rfl e1]
  have key : ∑ x ∈ s ×ˢ s, (fun y : (ι → X) × (ι → X) => f y.1 * h y.1)
      (sr2lnkeMix p x.1 x.2, sr2lnkeMix p x.2 x.1) = ∑ x ∈ s ×ˢ s, f x.1 * h x.1 :=
    sum_nbij' (fun x => (sr2lnkeMix p x.1 x.2, sr2lnkeMix p x.2 x.1))
      (fun x => (sr2lnkeMix p x.1 x.2, sr2lnkeMix p x.2 x.1))
      (fun x hx => by
        rw [mem_product] at hx ⊢
        exact ⟨hmix _ hx.1 _ hx.2, hmix _ hx.2 _ hx.1⟩)
      (fun x hx => by
        rw [mem_product] at hx ⊢
        exact ⟨hmix _ hx.1 _ hx.2, hmix _ hx.2 _ hx.1⟩)
      (fun x _ => by
        ext i <;> simp only [sr2lnkeMix] <;> split <;> simp_all)
      (fun x _ => by
        ext i <;> simp only [sr2lnkeMix] <;> split <;> simp_all)
      (fun x _ => rfl)
  rw [key, sum_product]
  simp only [sum_const, nsmul_eq_mul]
  rw [sum_mul]
  refine sum_congr rfl fun φ _ => ?_
  ring

/-- Box mean of `f` over a finset. -/
def sr2lnkeAvg {Φ : Type*} (s : Finset Φ) (f : Φ → ℚ) : ℚ := (∑ φ ∈ s, f φ) / (s.card : ℚ)

theorem sr2lnke_avg_mul {ι X : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq X]
    (t : ι → Finset X) (p : ι → Prop) [DecidablePred p] (f h : (ι → X) → ℚ)
    (hf : Sr2lnkeLoc p f) (hh : Sr2lnkeLoc (fun i => ¬ p i) h) :
    sr2lnkeAvg (Fintype.piFinset t) (fun φ => f φ * h φ) =
      sr2lnkeAvg (Fintype.piFinset t) f * sr2lnkeAvg (Fintype.piFinset t) h := by
  have := sr2lnke_box_mul t p f h hf hh
  unfold sr2lnkeAvg
  rcases eq_or_ne ((Fintype.piFinset t).card : ℚ) 0 with h0 | h0
  · simp only [h0, div_zero, zero_mul]
  · rw [div_mul_div_comm, ← this]
    field_simp

theorem sr2lnke_avg_add {Φ : Type*} (s : Finset Φ) (f g : Φ → ℚ) :
    sr2lnkeAvg s (fun φ => f φ + g φ) = sr2lnkeAvg s f + sr2lnkeAvg s g := by
  unfold sr2lnkeAvg; rw [sum_add_distrib, add_div]

theorem sr2lnke_avg_cmul {Φ : Type*} (s : Finset Φ) (a : ℚ) (f : Φ → ℚ) :
    sr2lnkeAvg s (fun φ => a * f φ) = a * sr2lnkeAvg s f := by
  unfold sr2lnkeAvg; rw [← mul_sum, mul_div_assoc]

theorem sr2lnke_avg_div {Φ : Type*} (s : Finset Φ) (a : ℚ) (f : Φ → ℚ) :
    sr2lnkeAvg s (fun φ => f φ / a) = sr2lnkeAvg s f / a := by
  unfold sr2lnkeAvg; rw [← sum_div]; ring

theorem sr2lnke_avg_sum {Φ κ : Type*} (s : Finset Φ) (I : Finset κ) (f : κ → Φ → ℚ) :
    sr2lnkeAvg s (fun φ => ∑ i ∈ I, f i φ) = ∑ i ∈ I, sr2lnkeAvg s (f i) := by
  unfold sr2lnkeAvg; rw [sum_comm, sum_div]

theorem sr2lnke_avg_const {Φ : Type*} (s : Finset Φ) (hs : s.Nonempty) (a : ℚ) :
    sr2lnkeAvg s (fun _ => a) = a := by
  unfold sr2lnkeAvg
  rw [sum_const, nsmul_eq_mul]
  have : (s.card : ℚ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  field_simp

/-! ## 4. Splitting a box along a coordinate set -/

theorem sr2lnke_sum_split {ι X : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq X]
    (p : ι → Prop) [DecidablePred p] (t : ι → Finset X) (F : (ι → X) → ℚ) :
    ∑ φ ∈ Fintype.piFinset t, F φ =
      ∑ a ∈ Fintype.piFinset (fun j : Subtype p => t j.1),
        ∑ b ∈ Fintype.piFinset (fun j : {i // ¬ p i} => t j.1),
          F ((Equiv.piEquivPiSubtypeProd p (fun _ => X)).symm (a, b)) := by
  rw [← sum_product' (f := fun a b =>
    F ((Equiv.piEquivPiSubtypeProd p (fun _ => X)).symm (a, b)))]
  refine sum_equiv (Equiv.piEquivPiSubtypeProd p (fun _ => X)) (fun φ => ?_)
    (fun φ _ => congrArg F (Equiv.symm_apply_apply _ φ).symm)
  simp only [Fintype.mem_piFinset, mem_product, Equiv.piEquivPiSubtypeProd]
  constructor
  · intro h; exact ⟨fun j => h j.1, fun j => h j.1⟩
  · rintro ⟨h1, h2⟩ i
    by_cases hi : p i
    · exact h1 ⟨i, hi⟩
    · exact h2 ⟨i, hi⟩

/-! ## 5. Cells: locality and the local mean -/

/-- A cell read on an assignment of its own digits only. -/
def Sr2lnkeCell.evA (c : Sr2lnkeCell) {nd rad : ℕ}
    (a : (j : {i : Fin nd // i.val ∈ c.ix}) → Fin rad) : ℚ :=
  c.loc (c.ix.map fun i => if h : i < nd ∧ i ∈ c.ix then (a ⟨⟨i, h.1⟩, h.2⟩).val else 0)

/-- **The conditional mean of a cell**: the mean of its local factor over the assignments of
its digits that agree with the prefix (`rad^{|c.ix|}` of them at most). -/
def Sr2lnkeCell.cm (c : Sr2lnkeCell) (nd rad : ℕ) (pre : List ℕ) : ℚ :=
  sr2lnkeAvg (Fintype.piFinset fun j : {i : Fin nd // i.val ∈ c.ix} => sr2lnkeBox rad pre j.1)
    c.evA

theorem sr2lnke_cell_loc {nd rad : ℕ} (c : Sr2lnkeCell) :
    Sr2lnkeLoc (fun i : Fin nd => i.val ∈ c.ix) (fun φ : Fin nd → Fin rad => c.ev φ) := by
  intro φ ψ h
  unfold Sr2lnkeCell.ev
  refine congrArg c.loc (List.map_congr_left fun i hi => ?_)
  unfold sr2lnkeDig
  split
  · rename_i hn; rw [h ⟨i, hn⟩ hi]
  · rfl

theorem sr2lnke_box_ne {nd rad : ℕ} (hrad : 0 < rad) {pre : List ℕ}
    (hv : ∀ x ∈ pre, x < rad) (i : Fin nd) : (sr2lnkeBox rad pre i).Nonempty := by
  unfold sr2lnkeBox
  split
  · rename_i h
    rw [dif_pos (hv _ (List.getElem_mem h))]
    exact singleton_nonempty _
  · exact ⟨⟨0, hrad⟩, mem_univ _⟩

/-- **Cell means**: the box mean of a cell is its local mean. -/
theorem sr2lnke_cell_mean {nd rad : ℕ} (hrad : 0 < rad) {pre : List ℕ}
    (hv : ∀ x ∈ pre, x < rad) (c : Sr2lnkeCell) :
    sr2lnkeAvg (Fintype.piFinset (sr2lnkeBox rad pre (nd := nd)))
      (fun φ : Fin nd → Fin rad => c.ev φ) = c.cm nd rad pre := by
  have hev : ∀ a b, c.ev ((Equiv.piEquivPiSubtypeProd (fun i : Fin nd => i.val ∈ c.ix)
      (fun _ => Fin rad)).symm (a, b)) = c.evA a := by
    intro a b
    unfold Sr2lnkeCell.ev Sr2lnkeCell.evA
    congr 1
    refine List.map_congr_left fun i hi => ?_
    unfold sr2lnkeDig
    by_cases hn : i < nd
    · rw [dif_pos hn, dif_pos ⟨hn, hi⟩]
      simp [Equiv.piEquivPiSubtypeProd, hi]
    · rw [dif_neg hn, dif_neg (fun h => hn h.1)]
  set B := Fintype.piFinset (fun j : {i : Fin nd // ¬ (i.val ∈ c.ix)} => sr2lnkeBox rad pre j.1)
  have hB : (B.card : ℚ) ≠ 0 := by
    have : B.Nonempty := Fintype.piFinset_nonempty.2 fun j => sr2lnke_box_ne hrad hv j.1
    exact_mod_cast this.card_pos.ne'
  have h1 := sr2lnke_sum_split (fun i : Fin nd => i.val ∈ c.ix) (sr2lnkeBox rad pre)
    (fun φ => c.ev φ)
  have h2 := sr2lnke_sum_split (fun i : Fin nd => i.val ∈ c.ix) (sr2lnkeBox rad pre)
    (fun _ => (1 : ℚ))
  simp only [hev, sum_const, nsmul_eq_mul, mul_one] at h1 h2
  have hA : ((Fintype.piFinset fun j : {i : Fin nd // i.val ∈ c.ix} =>
      sr2lnkeBox rad pre j.1).card : ℚ) ≠ 0 := by
    have : (Fintype.piFinset fun j : {i : Fin nd // i.val ∈ c.ix} =>
        sr2lnkeBox rad pre j.1).Nonempty :=
      Fintype.piFinset_nonempty.2 fun j => sr2lnke_box_ne hrad hv j.1
    exact_mod_cast this.card_pos.ne'
  unfold sr2lnkeAvg Sr2lnkeCell.cm sr2lnkeAvg
  rw [h1, ← mul_sum, h2, div_eq_div_iff (mul_ne_zero hA hB) hA]
  ring

/-! ## 6. Terms: the cell factorization -/

/-- Cells of a term read pairwise disjoint digits. -/
def Sr2lnkeTerm.Disj (t : Sr2lnkeTerm) : Prop :=
  t.cells.Pairwise fun c c' => ∀ x ∈ c.ix, x ∉ c'.ix

/-- The conditional mean of a term by the cell formula. -/
def Sr2lnkeTerm.cm (t : Sr2lnkeTerm) (nd rad : ℕ) (pre : List ℕ) : ℚ :=
  t.wt * (t.cells.map fun c => c.cm nd rad pre).prod

theorem sr2lnke_prod_loc {nd rad : ℕ} :
    ∀ cs : List Sr2lnkeCell, Sr2lnkeLoc (fun i : Fin nd => ∃ c ∈ cs, i.val ∈ c.ix)
      (fun φ : Fin nd → Fin rad => (cs.map fun c => c.ev φ).prod)
  | [] => fun _ _ _ => rfl
  | c :: cs => by
    intro φ ψ h
    simp only [List.map_cons, List.prod_cons]
    exact congrArg₂ (· * ·) (sr2lnke_cell_loc c φ ψ (fun i hi => h i ⟨c, List.mem_cons_self .., hi⟩))
      (sr2lnke_prod_loc cs φ ψ (fun i ⟨c', hc', hi⟩ => h i ⟨c', List.mem_cons_of_mem _ hc', hi⟩))

theorem sr2lnke_prod_mean {nd rad : ℕ} (hrad : 0 < rad) {pre : List ℕ}
    (hv : ∀ x ∈ pre, x < rad) :
    ∀ cs : List Sr2lnkeCell, cs.Pairwise (fun c c' => ∀ x ∈ c.ix, x ∉ c'.ix) →
      sr2lnkeAvg (Fintype.piFinset (sr2lnkeBox rad pre (nd := nd)))
        (fun φ : Fin nd → Fin rad => (cs.map fun c => c.ev φ).prod) =
        (cs.map fun c => c.cm nd rad pre).prod
  | [], _ => by
    simp only [List.map_nil, List.prod_nil]
    exact sr2lnke_avg_const _ (Fintype.piFinset_nonempty.2 fun j => sr2lnke_box_ne hrad hv j) 1
  | c :: cs, hp => by
    rw [List.pairwise_cons] at hp
    simp only [List.map_cons, List.prod_cons]
    rw [sr2lnke_avg_mul _ (fun i : Fin nd => i.val ∈ c.ix) _ _ (sr2lnke_cell_loc c)
      (sr2lnke_loc_mono (sr2lnke_prod_loc cs) fun i ⟨c', hc', hi⟩ hic => hp.1 c' hc' _ hic hi),
      sr2lnke_cell_mean hrad hv, sr2lnke_prod_mean hrad hv cs hp.2]

/-- **The cell factorization** of a term's conditional mean. -/
theorem sr2lnke_term_mean {nd rad : ℕ} (hrad : 0 < rad) {pre : List ℕ}
    (hv : ∀ x ∈ pre, x < rad) (t : Sr2lnkeTerm) (ht : t.Disj) :
    sr2lnkeAvg (Fintype.piFinset (sr2lnkeBox rad pre (nd := nd)))
      (fun φ : Fin nd → Fin rad => t.ev φ) = t.cm nd rad pre := by
  unfold Sr2lnkeTerm.ev Sr2lnkeTerm.cm
  rw [sr2lnke_avg_cmul, sr2lnke_prod_mean hrad hv _ ht]

/-! ## 7. The estimator -/

/-- **Estimator data**: `nA` tests, test `i` a list of terms, integer scale `D`. -/
structure Sr2lnkeData where
  nA : ℕ
  tst : ℕ → List Sr2lnkeTerm
  D : ℕ

/-- Every term of every test has disjoint cells, all weights and local factors are `≥ 0`. -/
structure Sr2lnkeData.OK (E : Sr2lnkeData) : Prop where
  disj : ∀ i, ∀ t ∈ E.tst i, t.Disj
  wt : ∀ i, ∀ t ∈ E.tst i, 0 ≤ t.wt
  loc : ∀ i, ∀ t ∈ E.tst i, ∀ c ∈ t.cells, ∀ v, 0 ≤ c.loc v
  D_pos : 0 < E.D

/-- The conditional mean of a test, by the cell formula. -/
def sr2lnkeTestCm (ts : List Sr2lnkeTerm) (nd rad : ℕ) (pre : List ℕ) : ℚ :=
  (ts.map fun t => t.cm nd rad pre).sum

/-- The normalizer of test `i`: its mean. -/
def Sr2lnkeData.Z (E : Sr2lnkeData) (nd rad : ℕ) (i : ℕ) : ℚ :=
  sr2lnkeTestCm (E.tst i) nd rad []

/-- The conditional mean of the potential, by the cell formula. -/
def Sr2lnkeData.potCm (E : Sr2lnkeData) (nd rad : ℕ) (pre : List ℕ) : ℚ :=
  ∑ i ∈ range E.nA, sr2lnkeTestCm (E.tst i) nd rad pre / E.Z nd rad i

/-- **The estimator** `min ⌊D · potCm pre⌋ (D·nA + 1)`. -/
def Sr2lnkeData.pe (E : Sr2lnkeData) (nd rad : ℕ) (pre : List ℕ) : ℕ :=
  min ⌊(E.D : ℚ) * E.potCm nd rad pre⌋₊ (E.D * E.nA + 1)

/-- The potential `Σ_i test_i / Z_i`. -/
def Sr2lnkeData.pot (E : Sr2lnkeData) {nd rad : ℕ} (φ : Fin nd → Fin rad) : ℚ :=
  ∑ i ∈ range E.nA, sr2lnkeTest (E.tst i) φ / E.Z nd rad i

theorem sr2lnke_meanQ_eq {nd rad : ℕ} {pre : List ℕ} (hv : Sr2lnkeValid nd rad pre)
    (f : (Fin nd → Fin rad) → ℚ) :
    sr2lakrMeanQ f pre = sr2lnkeAvg (Fintype.piFinset (sr2lnkeBox rad pre (nd := nd))) f := by
  unfold sr2lakrMeanQ sr2lnkeAvg; rw [sr2lnke_ext_eq hv]

theorem sr2lnke_test_mean {nd rad : ℕ} (hrad : 0 < rad) {pre : List ℕ}
    (hv : ∀ x ∈ pre, x < rad) :
    ∀ ts : List Sr2lnkeTerm, (∀ t ∈ ts, t.Disj) →
      sr2lnkeAvg (Fintype.piFinset (sr2lnkeBox rad pre (nd := nd)))
        (fun φ : Fin nd → Fin rad => sr2lnkeTest ts φ) = sr2lnkeTestCm ts nd rad pre
  | [], _ => by
    unfold sr2lnkeTest sr2lnkeTestCm sr2lnkeAvg; simp
  | t :: ts, h => by
    unfold sr2lnkeTest sr2lnkeTestCm
    simp only [List.map_cons, List.sum_cons]
    rw [sr2lnke_avg_add, sr2lnke_term_mean hrad hv t (h t List.mem_cons_self)]
    have := sr2lnke_test_mean (nd := nd) hrad hv ts fun t' ht' => h t' (List.mem_cons_of_mem _ ht')
    unfold sr2lnkeTest sr2lnkeTestCm at this
    rw [this]

/-- **The cell formula is the conditional mean** of the potential at valid prefixes. -/
theorem sr2lnke_potCm_eq (E : Sr2lnkeData) (hE : E.OK) {nd rad : ℕ} (hrad : 0 < rad)
    {pre : List ℕ} (hv : Sr2lnkeValid nd rad pre) :
    E.potCm nd rad pre = sr2lakrMeanQ (fun φ : Fin nd → Fin rad => E.pot φ) pre := by
  rw [sr2lnke_meanQ_eq hv]
  unfold Sr2lnkeData.pot Sr2lnkeData.potCm
  rw [sr2lnke_avg_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sr2lnke_avg_div, sr2lnke_test_mean hrad hv.2 _ (hE.disj i)]

theorem sr2lnke_valid_nil (nd rad : ℕ) : Sr2lnkeValid nd rad [] :=
  ⟨Nat.zero_le _, fun _ h => absurd h (List.not_mem_nil)⟩

theorem sr2lnke_Z_eq (E : Sr2lnkeData) (hE : E.OK) {nd rad : ℕ} (hrad : 0 < rad) (i : ℕ) :
    E.Z nd rad i = sr2lakrMeanQ (fun φ : Fin nd → Fin rad => sr2lnkeTest (E.tst i) φ) [] := by
  rw [sr2lnke_meanQ_eq (sr2lnke_valid_nil nd rad), Sr2lnkeData.Z,
    sr2lnke_test_mean hrad (fun _ h => absurd h List.not_mem_nil) _ (hE.disj i)]

theorem sr2lnke_term_nonneg (E : Sr2lnkeData) (hE : E.OK) {nd rad : ℕ} (i : ℕ)
    (φ : Fin nd → Fin rad) : 0 ≤ sr2lnkeTest (E.tst i) φ := by
  unfold sr2lnkeTest
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  unfold Sr2lnkeTerm.ev
  refine mul_nonneg (hE.wt i t ht) (List.prod_nonneg fun y hy => ?_)
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
  exact hE.loc i t ht c hc _

theorem sr2lnke_Z_nonneg (E : Sr2lnkeData) (hE : E.OK) {nd rad : ℕ} (hrad : 0 < rad) (i : ℕ) :
    0 ≤ E.Z nd rad i := by
  rw [sr2lnke_Z_eq E hE hrad]
  unfold sr2lakrMeanQ
  exact div_nonneg (sum_nonneg fun φ _ => sr2lnke_term_nonneg E hE i φ) (Nat.cast_nonneg _)

theorem sr2lnke_pot_nonneg (E : Sr2lnkeData) (hE : E.OK) {nd rad : ℕ} (hrad : 0 < rad)
    (φ : Fin nd → Fin rad) : 0 ≤ E.pot φ :=
  sum_nonneg fun i _ => div_nonneg (sr2lnke_term_nonneg E hE i φ) (sr2lnke_Z_nonneg E hE hrad i)

/-- The mean of the potential is at most the number of tests. -/
theorem sr2lnke_potCm_nil_le (E : Sr2lnkeData) {nd rad : ℕ} :
    E.potCm nd rad [] ≤ E.nA := by
  unfold Sr2lnkeData.potCm
  calc ∑ i ∈ range E.nA, sr2lnkeTestCm (E.tst i) nd rad [] / E.Z nd rad i
      ≤ ∑ _i ∈ range E.nA, (1 : ℚ) := sum_le_sum fun i _ => div_self_le_one _
    _ = E.nA := by simp

/-- The estimator equals the integer conditional mean of the potential (uncapped form). -/
theorem sr2lnke_floor_eq (E : Sr2lnkeData) (hE : E.OK) {nd rad : ℕ} (hrad : 0 < rad)
    {pre : List ℕ} (hv : Sr2lnkeValid nd rad pre) :
    ⌊(E.D : ℚ) * E.potCm nd rad pre⌋₊ =
      sr2lceInt E.D (fun φ : Fin nd → Fin rad => ((E.pot φ : ℚ) : ℝ)) pre := by
  rw [sr2lakr_int_eq, sr2lnke_potCm_eq E hE hrad hv]

theorem sr2lnke_floor_nil_le (E : Sr2lnkeData) {nd rad : ℕ} :
    ⌊(E.D : ℚ) * E.potCm nd rad []⌋₊ ≤ E.D * E.nA := by
  have h := sr2lnke_potCm_nil_le E (nd := nd) (rad := rad)
  have h2 : (E.D : ℚ) * E.potCm nd rad [] ≤ ((E.D * E.nA : ℕ) : ℚ) := by
    push_cast; exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  exact (Nat.floor_le_floor h2).trans (Nat.floor_natCast _).le

/-- **`pe_step`.** -/
theorem sr2lnke_pe_step (E : Sr2lnkeData) (hE : E.OK) {nd rad : ℕ} (hrad : 0 < rad)
    (pre : List ℕ) (hlen : pre.length < nd) (hlt : ∀ x ∈ pre, x < rad) :
    ∃ d < rad, E.pe nd rad (pre ++ [d]) ≤ E.pe nd rad pre := by
  obtain ⟨d, hd, h⟩ := sr2lceInt_step hrad E.D
    (fun φ : Fin nd → Fin rad => ((E.pot φ : ℚ) : ℝ)) pre hlen hlt
  have hv' : Sr2lnkeValid nd rad (pre ++ [d]) := ⟨by simp; omega, fun x hx => by
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hlt x hx
    · exact hd⟩
  refine ⟨d, hd, ?_⟩
  unfold Sr2lnkeData.pe
  rw [sr2lnke_floor_eq E hE hrad hv', sr2lnke_floor_eq E hE hrad ⟨hlen.le, hlt⟩]
  omega

theorem sr2lnke_pe_le (E : Sr2lnkeData) (nd rad : ℕ) (pre : List ℕ) :
    E.pe nd rad pre ≤ E.D * E.nA + 1 :=
  min_le_right _ _

/-- **`pe_final`**: at a good frame (`pe φ ≤ pe []`), every test is at most
`(nA + 1/D) · Z_i`. -/
theorem sr2lnke_pe_final (E : Sr2lnkeData) (hE : E.OK) {nd rad : ℕ} (hrad : 0 < rad)
    (φ : Fin nd → Fin rad) (hφ : E.pe nd rad (sr2lcDigits φ) ≤ E.pe nd rad [])
    {i : ℕ} (hi : i < E.nA) :
    sr2lnkeTest (E.tst i) φ ≤ ((E.nA : ℚ) + 1 / E.D) * E.Z nd rad i := by
  have hvφ : Sr2lnkeValid nd rad (sr2lcDigits φ) :=
    ⟨(sr2lce_digits_length φ).le, fun x hx => by
      simp only [sr2lcDigits, List.mem_ofFn] at hx
      obtain ⟨s, rfl⟩ := hx
      exact (φ s).isLt⟩
  have h0 := sr2lnke_floor_nil_le E (nd := nd) (rad := rad)
  have hle : sr2lceInt E.D (fun φ : Fin nd → Fin rad => ((E.pot φ : ℚ) : ℝ)) (sr2lcDigits φ) ≤
      sr2lceInt E.D (fun φ : Fin nd → Fin rad => ((E.pot φ : ℚ) : ℝ)) [] := by
    rw [← sr2lnke_floor_eq E hE hrad hvφ, ← sr2lnke_floor_eq E hE hrad (sr2lnke_valid_nil nd rad)]
    unfold Sr2lnkeData.pe at hφ
    omega
  have hfin := sr2lceInt_final hE.D_pos _ (fun ψ => by exact_mod_cast sr2lnke_pot_nonneg E hE hrad ψ)
    φ hle
  rw [← sr2lakr_mean_cast, ← sr2lnke_potCm_eq E hE hrad (sr2lnke_valid_nil nd rad)] at hfin
  have hpot : E.pot φ ≤ E.nA + 1 / E.D := by
    have h1 := sr2lnke_potCm_nil_le E (nd := nd) (rad := rad)
    have : (E.pot φ : ℝ) ≤ ((E.potCm nd rad [] + 1 / E.D : ℚ) : ℝ) := by push_cast; exact hfin
    have := (Rat.cast_le (K := ℝ)).1 this
    linarith
  have hZ0 := sr2lnke_Z_nonneg E hE hrad (nd := nd) i
  rcases hZ0.lt_or_eq with hZ | hZ
  · have hterm : sr2lnkeTest (E.tst i) φ / E.Z nd rad i ≤ E.pot φ :=
      single_le_sum (f := fun i => sr2lnkeTest (E.tst i) φ / E.Z nd rad i)
        (fun j _ => div_nonneg (sr2lnke_term_nonneg E hE j φ) (sr2lnke_Z_nonneg E hE hrad j))
        (mem_range.2 hi)
    rw [div_le_iff₀ hZ] at hterm
    nlinarith
  · -- zero mean: the test vanishes
    rw [← hZ, mul_zero]
    have hm := sr2lnke_Z_eq E hE hrad (nd := nd) i
    rw [← hZ] at hm
    unfold sr2lakrMeanQ at hm
    have hc : ((sr2lceExt nd rad []).card : ℚ) ≠ 0 := by
      have := sr2lce_ext_nonempty (nd := nd) hrad [] (Nat.zero_le _) (fun _ h => absurd h List.not_mem_nil)
      exact_mod_cast this.card_pos.ne'
    have hs := (div_eq_zero_iff.1 hm.symm).resolve_right hc
    have hall := (sum_eq_zero_iff_of_nonneg fun ψ _ => sr2lnke_term_nonneg E hE i ψ).1 hs
    have hmem : φ ∈ sr2lceExt nd rad [] := by simp [sr2lceExt]
    exact (hall φ hmem).le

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
# W16(d) nested kind: the layout geometry at a grouped menu entry (`ModSr2LayNestedKindFamLayMenu`)

For a grouping entry `ent = (sr2itFactors ty ks, M)` (W14 `sr2itMenu`; nested: `ty = sr2lnkTy L n`,
`M = sr2lnkM L`), group `g < H` is `ks g` copies of the template `ty g`, and one copy (one *block*
of length `b′`) has the dims of all `mult (ty g)` unit copies:
`u g = dims1(ty g)^{mult (ty g)}` (`sr2lnklmU`). Then the group dims are `u g ^ ks g`
(`sr2lnklm_hA/hB/hC`), dense templates have `u g = (1, 1, 1)` (`sr2lnklm_dU`), and
`sr2lnklmGeo` builds the layout geometry `Sr2lnklGeo ent` from content widths, omitted
permutations and the three capacity facts (content fits the per-block dims). Only those capacity
facts (`2^{oT} ≤ ACU₁`, `2^{oS+ch} · 2K ≤ ABU₁`, `2^{oS} ≤ CU₁`, sparse groups) are left to the
size arithmetic.
-/

namespace APSPResearch.Modular.SharedRows

/-- Per-block dims of template `g` (all of its `mult` unit copies); `(1, 1, 1)` past `H`. -/
def sr2lnklmU {H : ℕ} (ty : Fin H → IncFactor) (M g : ℕ) : ℕ × ℕ × ℕ :=
  if h : g < H then
    ((incDimsPow ((ty ⟨g, h⟩).dims1 M) (ty ⟨g, h⟩).mult).ACU,
      (incDimsPow ((ty ⟨g, h⟩).dims1 M) (ty ⟨g, h⟩).mult).ABU,
      (incDimsPow ((ty ⟨g, h⟩).dims1 M) (ty ⟨g, h⟩).mult).CU)
  else (1, 1, 1)

/-- Copy counts as a function on `ℕ` (`0` past `H`). -/
def sr2lnklmKs {H : ℕ} (ks : Fin H → ℕ) (g : ℕ) : ℕ := if h : g < H then ks ⟨g, h⟩ else 0

/-- Whether group `g` is dense (`true` past `H`). -/
def sr2lnklmDense {H : ℕ} (ty : Fin H → IncFactor) (g : ℕ) : Bool :=
  if h : g < H then
    (match ty ⟨g, h⟩ with
      | .dense .. => true
      | .sparse .. => false)
  else true

theorem sr2lnklm_G {H : ℕ} (ty : Fin H → IncFactor) (ks : Fin H → ℕ) (M : ℕ) :
    sr2lnklG (sr2itFactors ty ks, M) = H := by
  simp [sr2lnklG, sr2lnkfUs, incMixUs, sr2itFactors]

/-- The group triple of a grouping entry. -/
theorem sr2lnklm_us_getD {H : ℕ} (ty : Fin H → IncFactor) (ks : Fin H → ℕ) (M : ℕ) {g : ℕ}
    (hg : g < H) :
    (sr2lnkfUs (sr2itFactors ty ks, M))[g]? =
      some ((sr2lnklmU ty M g).1 ^ sr2lnklmKs ks g, (sr2lnklmU ty M g).2.1 ^ sr2lnklmKs ks g,
        (sr2lnklmU ty M g).2.2 ^ sr2lnklmKs ks g) := by
  simp only [sr2lnkfUs, incMixUs, sr2itFactors, List.getElem?_map, List.getElem?_ofFn,
    sr2lnklmU, sr2lnklmKs, hg, dite_true, Option.map_some, sr2itScale_dims1, sr2itScale_mult,
    incDimsPow]
  simp only [Option.some.injEq, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> rw [← pow_mul, Nat.mul_comm]

theorem sr2lnklm_hA {H : ℕ} (ty : Fin H → IncFactor) (ks : Fin H → ℕ) (M : ℕ) :
    ∀ g < sr2lnklG (sr2itFactors ty ks, M),
      (sr2lnkfA (sr2itFactors ty ks, M)).getD g 1 = (sr2lnklmU ty M g).1 ^ sr2lnklmKs ks g := by
  intro g hg
  rw [sr2lnklm_G] at hg
  simp only [sr2lnkfA, List.getD_eq_getElem?_getD, List.getElem?_map,
    sr2lnklm_us_getD ty ks M hg, Option.map_some, Option.getD_some]

theorem sr2lnklm_hB {H : ℕ} (ty : Fin H → IncFactor) (ks : Fin H → ℕ) (M : ℕ) :
    ∀ g < sr2lnklG (sr2itFactors ty ks, M),
      (sr2lnkfB (sr2itFactors ty ks, M)).getD g 1 = (sr2lnklmU ty M g).2.1 ^ sr2lnklmKs ks g := by
  intro g hg
  rw [sr2lnklm_G] at hg
  simp only [sr2lnkfB, List.getD_eq_getElem?_getD, List.getElem?_map,
    sr2lnklm_us_getD ty ks M hg, Option.map_some, Option.getD_some]

theorem sr2lnklm_hC {H : ℕ} (ty : Fin H → IncFactor) (ks : Fin H → ℕ) (M : ℕ) :
    ∀ g < sr2lnklG (sr2itFactors ty ks, M),
      (sr2lnkfC (sr2itFactors ty ks, M)).getD g 1 = (sr2lnklmU ty M g).2.2 ^ sr2lnklmKs ks g := by
  intro g hg
  rw [sr2lnklm_G] at hg
  simp only [sr2lnkfC, List.getD_eq_getElem?_getD, List.getElem?_map,
    sr2lnklm_us_getD ty ks M hg, Option.map_some, Option.getD_some]

/-- Dense groups have trivial per-block `U` dims. -/
theorem sr2lnklm_dU {H : ℕ} (ty : Fin H → IncFactor) (M g : ℕ)
    (hd : sr2lnklmDense ty g = true) : sr2lnklmU ty M g = (1, 1, 1) := by
  unfold sr2lnklmDense at hd
  unfold sr2lnklmU
  split_ifs with hg
  · simp only [hg, ↓reduceDIte] at hd
    revert hd
    cases ty ⟨g, hg⟩ with
    | sparse a k => intro hd; exact absurd hd (by simp)
    | dense l w c k => intro _; simp [IncFactor.dims1, incDimsPow]
  · rfl

/-- **The layout geometry of a grouping entry**, from content widths, constant omitted
permutations and the capacity facts of the sparse groups. -/
def sr2lnklmGeo {H : ℕ} (ty : Fin H → IncFactor) (ks : Fin H → ℕ) (M Kc : ℕ)
    (hKc : ∀ g, sr2lnklmKs ks g ≤ Kc) (fT fS oT oS tg ch us sl : ℕ → ℕ)
    (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (oT g + oS g)))
    (capA : ∀ g, sr2lnklmDense ty g = false → 2 ^ oT g ≤ (sr2lnklmU ty M g).1)
    (capB : ∀ g, sr2lnklmDense ty g = false →
      2 ^ (oS g + ch g) * (2 * sr2lnkbK (oT g) (oS g) (ch g)) ≤ (sr2lnklmU ty M g).2.1)
    (capC : ∀ g, sr2lnklmDense ty g = false → 2 ^ oS g ≤ (sr2lnklmU ty M g).2.2) :
    Sr2lnklGeo (sr2itFactors ty ks, M) where
  Kc := Kc
  ks := sr2lnklmKs ks
  ks_le := hKc
  dense := sr2lnklmDense ty
  u := sr2lnklmU ty M
  fT := fT
  fS := fS
  oT := oT
  oS := oS
  tg := tg
  ch := ch
  us := us
  sl := sl
  om := om
  hA := sr2lnklm_hA ty ks M
  hB := sr2lnklm_hB ty ks M
  hC := sr2lnklm_hC ty ks M
  capA := capA
  capB := capB
  capC := capC
  dU g hd := sr2lnklm_dU ty M g hd

/-- **Per-block exponents of a sparse template**: with exact floors at `M` and `m·M = b′·C`
(`sr2lnkMult_spec`), `u = (2^{eA}, 2^{eB}, 2^{eC})` with `eA = b′C(r − d)`, `eB = b′C·m_U` and
`eC = b′C·d`. Feed these to `sr2ib_capacity_nat` for the capacity facts of `sr2lnklmGeo`. -/
theorem sr2lnklm_U_sparse {H : ℕ} (ty : Fin H → IncFactor) (M bp : ℕ) {g : ℕ} (hg : g < H)
    {a : IncAxes} {m : ℕ} (hty : ty ⟨g, hg⟩ = .sparse a m) (hex : Sr2ibExact a M) {C : ℚ}
    (hm : (m : ℚ) * M = (bp : ℚ) * C) :
    ∃ eA eB eC : ℕ, sr2lnklmU ty M g = (2 ^ eA, 2 ^ eB, 2 ^ eC) ∧
      (eA : ℚ) = bp * C * (a.r - a.d) ∧ (eB : ℚ) = bp * C * a.m ∧ (eC : ℚ) = bp * C * a.d := by
  refine ⟨⌊(M : ℚ) * (a.r - a.d)⌋₊ * m, ⌊(M : ℚ) * a.m⌋₊ * m, ⌊(M : ℚ) * a.d⌋₊ * m, ?_, ?_, ?_,
    ?_⟩
  · simp [sr2lnklmU, hg, hty, IncFactor.dims1, ShareDims.ofAxes, incDimsPow, IncFactor.mult,
      ← pow_mul]
  · push_cast
    rw [hex _ (by simp [sr2ibRates])]
    linear_combination (a.r - a.d) * hm
  · push_cast
    rw [hex _ (by simp [sr2ibRates])]
    linear_combination a.m * hm
  · push_cast
    rw [hex _ (by simp [sr2ibRates])]
    linear_combination a.d * hm

/-! ## Glue to the family fields -/


/-- No slot overflow once the slot capacity exceeds the slot count. -/
theorem sr2lnklm_slot_ov {numJ nP SLOTS PJ : ℕ} (hJ : numJ ≤ nP * SLOTS) (hS : SLOTS < PJ) :
    numJ / nP / PJ = 0 :=
  Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.div_le_of_le_mul hJ) hS)

/-- The outer-bin count is at most `4 PO` once the row and pool words fit their fields. -/
theorem sr2lnklm_nOut_le {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t numR numJ nP nPv : ℕ)
    (π : Fin numJ → Fin nPv) (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    (hR : numR ≤ Γ.PV t) (hA : nPv ≤ Γ.PA t) :
    (Γ.addr t numR numJ nP nPv π fp).nOut ≤ 4 * Γ.PO t := by
  show Γ.PO t * ((numR / Γ.PV t + 1) * (nPv / Γ.PA t + 1)) ≤ 4 * Γ.PO t
  have h1 : numR / Γ.PV t ≤ 1 := Nat.div_le_of_le_mul (by simpa using hR)
  have h2 : nPv / Γ.PA t ≤ 1 := Nat.div_le_of_le_mul (by simpa using hA)
  have h3 : (numR / Γ.PV t + 1) * (nPv / Γ.PA t + 1) ≤ 2 * 2 :=
    Nat.mul_le_mul (by omega) (by omega)
  calc Γ.PO t * ((numR / Γ.PV t + 1) * (nPv / Γ.PA t + 1)) ≤ Γ.PO t * (2 * 2) :=
        Nat.mul_le_mul_left _ h3
    _ = 4 * Γ.PO t := by ring

/-! ## Capacities of the flat codes -/

theorem sr2lnklm_prod_range_mul (f : ℕ → ℕ) (n : ℕ) : ∀ m : ℕ,
    ∏ i ∈ Finset.range (m * n), f i = ∏ a ∈ Finset.range m, ∏ b ∈ Finset.range n, f (a * n + b)
  | 0 => by simp
  | m + 1 => by
    rw [Nat.succ_mul, Finset.prod_range_add, sr2lnklm_prod_range_mul f n m,
      Finset.prod_range_succ]

/-- The capacity of a flat code is the `t`-th power of one repetition. -/
theorem sr2lnklm_bs_prod (t G Kc nk : ℕ) (r : ℕ → ℕ → ℕ → ℕ) :
    (sr2lnklBs t G Kc nk r).prod =
      (∏ g ∈ Finset.range G, ∏ c ∈ Finset.range Kc, ∏ q ∈ Finset.range nk, r g c q) ^ t := by
  unfold sr2lnklBs
  rw [List.prod_ofFn]
  rw [Fin.prod_univ_eq_prod_range (fun i => r (i / nk / Kc % G) (i / nk % Kc) (i % nk))]
  rw [sr2lnklm_prod_range_mul _ nk, sr2lnklm_prod_range_mul _ Kc, sr2lnklm_prod_range_mul _ G,
    ← Finset.card_range t, ← Finset.prod_const, Finset.card_range]
  refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun g hg =>
    Finset.prod_congr rfl fun c hc => Finset.prod_congr rfl fun q hq => ?_
  obtain ⟨d1, d2, d3, -⟩ := sr2lnkl_ix_dec (s := s) (Finset.mem_range.mp hg)
    (Finset.mem_range.mp hc) (Finset.mem_range.mp hq)
  unfold sr2lnklIx at d1 d2 d3
  rw [d1, d2, d3]

/-- **Capacity of a flat code with radices `sr2lnklR`**: `2^{t Σ_g ks g Σ_q w g q}`. -/
theorem sr2lnklm_bsR_prod (t G Kc nk : ℕ) (ks : ℕ → ℕ) (w : ℕ → ℕ → ℕ)
    (hks : ∀ g, ks g ≤ Kc) :
    (sr2lnklBs t G Kc nk (sr2lnklR ks w)).prod =
      2 ^ (t * ∑ g ∈ Finset.range G, ks g * ∑ q ∈ Finset.range nk, w g q) := by
  rw [sr2lnklm_bs_prod]
  have hg : ∀ g ∈ Finset.range G, ∏ c ∈ Finset.range Kc, ∏ q ∈ Finset.range nk,
      sr2lnklR ks w g c q = 2 ^ (ks g * ∑ q ∈ Finset.range nk, w g q) := by
    intro g _
    have e1 : ∀ c ∈ Finset.range Kc, ∏ q ∈ Finset.range nk, sr2lnklR ks w g c q =
        if c < ks g then 2 ^ ∑ q ∈ Finset.range nk, w g q else 1 := by
      intro c _
      unfold sr2lnklR
      split_ifs
      · exact Finset.prod_pow_eq_pow_sum _ _ _
      · simp
    have hf : (Finset.range Kc).filter (fun c => c < ks g) = Finset.range (ks g) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨lt_of_lt_of_le h (hks g), h⟩
    rw [Finset.prod_congr rfl e1, ← Finset.prod_filter, Finset.prod_const, hf, Finset.card_range,
      ← pow_mul, Nat.mul_comm]
  rw [Finset.prod_congr rfl hg, Finset.prod_pow_eq_pow_sum, ← pow_mul, Nat.mul_comm]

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
# W16(d) nested kind, item 2 (geometry): position counts of one block (`ModSr2LayNestedKindGeom`)

A block of type `j` at length `b′ = sr2lnkBp L n` has `b′·q` positions for every rate `q` of its
nested record (natural by `sr2lnk_bp_rate_nat`).

| part | positions | goes to |
|---|---|---|
| fixed word | `m` targets, `b = S − o_i` individual sources, `f` family sources | outer bin |
| unused sources | `U = B − w − k − b − f − o_i − o_f` | outer bin |
| omitted word | `n_o = R − m` targets, `o_i`, `o_f` sources | inner bin (`n_o`) + row (`o`) |
| tag | `k` (family `k − h`, individual `h`); chunks `y_i ⊂ h`, `y_f ⊂ k − h` | middle |
| slot | `w − G` | middle |

* `Sr2lnkPos`, `sr2lnkPosRow`, `sr2lnkPosOf`: the natural position counts;
* `sr2lnkPos_eqs`: (outer) fixed word + unused sources = `b′ · B_*` with
  `B_* = B − w − k − o + m` (`sr2lnkOuterOf`, the outer bin of the price ledger);
  (pool) tag + all sources = `b′ (B − w)` (the pool bits);
  (targets) targets `m + n_o = b′ R` (the row bits);
* `sr2lnk_rates_ok`, `sr2lnk_cross_B`: the guards in rate form (envelope room `U ≥ σ`), and the child's
  `G′ ≤ B′` holds with margin `w − G` in both populations.
-/

namespace APSPResearch.Modular.SharedRows

/-- Natural position counts of one block. -/
structure Sr2lnkPos where
  /-- Fixed targets `m`. -/
  m : ℕ
  /-- Fixed individual sources `b = S − o_i`. -/
  b : ℕ
  /-- Fixed family sources `f`. -/
  f : ℕ
  /-- Omitted targets `n_o = R − m`. -/
  no : ℕ
  /-- Omitted individual sources `o_i`. -/
  oi : ℕ
  /-- Omitted family sources `o_f`. -/
  of : ℕ
  /-- Individual chunk `y_i`. -/
  yi : ℕ
  /-- Family chunk `y_f`. -/
  yf : ℕ
  /-- Tag `k`. -/
  k : ℕ
  /-- Individual name `h`. -/
  h : ℕ
  /-- Unused sources `U`. -/
  U : ℕ
  /-- Slot `w − G`. -/
  slot : ℕ

/-- `⌊b′ q⌋` as a natural number. -/
def sr2lnkP (L : Sr2LaySpec) (n : ℕ) (q : ℚ) : ℕ := ⌊(sr2lnkBp L n : ℚ) * q⌋₊

/-- Position counts of a nested anchor `row` at state `s` and order `bw`. -/
def sr2lnkPosRow (L : Sr2LaySpec) (n : ℕ) (s : Sr2Lists) (bw : ℚ) (row : Sr2HighAnchor) :
    Sr2lnkPos :=
  let P := sr2lnkP L n
  { m := P row.m, b := P row.S - P row.chunks.1, f := P row.f, no := P (s.R - row.m),
    oi := P row.chunks.1, of := P row.chunks.2.1, yi := P row.chunks.2.2.1,
    yf := P row.chunks.2.2.2, k := P row.k, h := P row.h,
    U := P s.B - P bw - P row.k - P row.S - P row.f - P row.chunks.2.1,
    slot := P bw - P s.G }

/-- **Position counts of block type `j`** at block length `b′` (all zero for a non-nested
record, which never occurs in a nested spec). -/
def sr2lnkPosOf (L : Sr2LaySpec) (n : ℕ) (j : Fin L.nb) : Sr2lnkPos :=
  match (L.blk j).lrec with
  | .nested _ row _ => sr2lnkPosRow L n (L.blk j).s (L.blk j).w row
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- A rate of a block record times `b′` is its natural position count. -/
theorem sr2lnkP_cast (L : Sr2LaySpec) (n : ℕ) (j : Fin L.nb) {q : ℚ}
    (hq : q ∈ sr2lnkRatesOf (L.blk j)) (hq0 : 0 ≤ q) :
    ((sr2lnkP L n q : ℕ) : ℚ) = (sr2lnkBp L n : ℚ) * q :=
  sr2lnk_bp_rate_nat L n j hq hq0

/-- `⌊c q⌋₊` is monotone in `q`. -/
theorem sr2lnkP_mono (L : Sr2LaySpec) (n : ℕ) {q q' : ℚ} (h : q ≤ q') :
    sr2lnkP L n q ≤ sr2lnkP L n q' :=
  Nat.floor_le_floor (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

/-- **The guards of a nested block in rate form.** Every rate used by the position counts is
nonnegative, and the envelope room, the strict order `G < w` and the chunk bounds hold. -/
theorem sr2lnk_rates_ok {b : Sr2Block} {pc : ℚ} {row : Sr2HighAnchor} {grouped : Bool}
    (hr : b.lrec = .nested pc row grouped) (hb : Sr2BlockOK b) :
    0 ≤ row.m ∧ 0 ≤ row.f ∧ 0 ≤ row.chunks.1 ∧ 0 ≤ row.chunks.2.1 ∧ 0 ≤ row.chunks.2.2.1 ∧
      0 ≤ row.chunks.2.2.2 ∧ 0 ≤ row.h ∧ row.h ≤ row.k ∧ row.chunks.1 ≤ row.S ∧
      0 ≤ b.s.R - row.m ∧ 0 ≤ b.s.G ∧ b.s.G < b.w ∧ 0 ≤ row.k ∧
      sr2LSlack ≤ b.s.B - b.w - row.k - (row.S - row.chunks.1) - row.f -
        (row.chunks.1 + row.chunks.2.1) := by
  obtain ⟨_, hw, _, H⟩ := sr2ln_blk_ok hr hb
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hst := H.state
  have := H.env_kh; have := H.env_m; have := H.env_f; have := H.env_n; have := H.env_room
  have hG := hst.G_lt; have := hst.G_nonneg; have := hst.k_pos
  have hfam := H.family
  have hh : 0 ≤ row.h := by
    split_ifs at hfam with hg
    · linarith [hfam.1]
    · rw [hfam.1]
  rcases H.innerChunk with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ <;>
  rcases H.outerChunk with ⟨h5, h6⟩ | ⟨h5, h6, h7⟩ <;>
  · have hS : 0 ≤ row.S := by
      split_ifs at hfam with hg
      · linarith [hfam.2]
      · rw [hfam.2]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, hh,
      by linarith, by linarith, by linarith, by assumption, by rw [hw]; exact hG, by linarith,
      by rw [hw] at *; linarith⟩

/-- **`G′ ≤ B′` for the child of either population, with margin.** Outside (`y = k`, `D = S`)
the crossing is at most `f + o_f`; inside (`y = k`, `D = 0`) at most `S`. Both leave
`B′ − G′ ≥ w − G + σ`. -/
theorem sr2lnk_cross_B {b : Sr2Block} {pc : ℚ} {row : Sr2HighAnchor} {grouped : Bool}
    (hr : b.lrec = .nested pc row grouped) (hb : Sr2BlockOK b) :
    b.s.G + (row.f + row.chunks.2.1) + (b.w - b.s.G) + sr2LSlack ≤ b.s.B - row.k - row.S ∧
      b.s.G + row.S + (b.w - b.s.G) + sr2LSlack ≤ b.s.B - row.k := by
  obtain ⟨_, hf, _, hof, _, _, _, _, _, _, _, _, _, hroom⟩ := sr2lnk_rates_ok hr hb
  constructor <;> linarith

/-- **The three position identities of a nested block** (rates times `b′`): targets
`m + n_o = b′ R`; pool bits `k + b + f + o_i + o_f + U = b′ (B − w)`; outer bin
`m + b + f + U = b′ B_*` (`sr2lnkOuterOf`). -/
theorem sr2lnkPos_eqs {L : Sr2LaySpec} (n : ℕ) {j : Fin L.nb} {pc : ℚ} {row : Sr2HighAnchor}
    {grouped : Bool} (hr : (L.blk j).lrec = .nested pc row grouped) (hb : Sr2BlockOK (L.blk j)) :
    let P := sr2lnkPosOf L n j
    ((P.m + P.no : ℕ) : ℚ) = (sr2lnkBp L n : ℚ) * (L.blk j).s.R ∧
      ((P.k + P.b + P.f + P.oi + P.of + P.U : ℕ) : ℚ) =
        (sr2lnkBp L n : ℚ) * ((L.blk j).s.B - (L.blk j).w) ∧
      ((P.m + P.b + P.f + P.U : ℕ) : ℚ) = (sr2lnkBp L n : ℚ) * sr2lnkOuterOf (L.blk j) := by
  intro P
  obtain ⟨hm, hf, hoi, hof, _, _, hh, hhk, hoiS, hno, hG0, hGw, hk, hroom⟩ :=
    sr2lnk_rates_ok hr hb
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have mem : ∀ q ∈ [(L.blk j).s.R, (L.blk j).s.B, (L.blk j).w, (L.blk j).s.G, row.k, row.m,
      row.f, row.S, row.chunks.1, row.chunks.2.1, (L.blk j).s.R - row.m],
      q ∈ sr2lnkRatesOf (L.blk j) := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    simp only [sr2lnkRatesOf, hr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases hq with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  have c := fun q hq hq0 => sr2lnkP_cast L n j (q := q) (mem q hq) hq0
  set bp : ℚ := (sr2lnkBp L n : ℚ)
  have hbp : 0 ≤ bp := Nat.cast_nonneg _
  have hR := c (L.blk j).s.R (by simp) (by linarith)
  have hB := c (L.blk j).s.B (by simp) (by linarith)
  have hw := c (L.blk j).w (by simp) (by linarith)
  have hkk := c row.k (by simp) hk
  have hmm := c row.m (by simp) hm
  have hff := c row.f (by simp) hf
  have hS := c row.S (by simp) (by linarith)
  have hoi' := c row.chunks.1 (by simp) hoi
  have hof' := c row.chunks.2.1 (by simp) hof
  have hno' := c ((L.blk j).s.R - row.m) (by simp) hno
  have hP : P = sr2lnkPosRow L n (L.blk j).s (L.blk j).w row := by
    simp only [P, sr2lnkPosOf, hr]
  have hSoi : sr2lnkP L n row.chunks.1 ≤ sr2lnkP L n row.S := sr2lnkP_mono L n hoiS
  have hroom' : bp * (L.blk j).w + bp * row.k + bp * row.S + bp * row.f + bp * row.chunks.2.1 ≤
      bp * (L.blk j).s.B := by nlinarith
  have hUle : sr2lnkP L n (L.blk j).w + sr2lnkP L n row.k + sr2lnkP L n row.S +
      sr2lnkP L n row.f + sr2lnkP L n row.chunks.2.1 ≤ sr2lnkP L n (L.blk j).s.B := by
    have : ((sr2lnkP L n (L.blk j).w + sr2lnkP L n row.k + sr2lnkP L n row.S +
      sr2lnkP L n row.f + sr2lnkP L n row.chunks.2.1 : ℕ) : ℚ) ≤
        (sr2lnkP L n (L.blk j).s.B : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have eb : ((P.b : ℕ) : ℚ) = bp * row.S - bp * row.chunks.1 := by
    rw [hP]; simp only [sr2lnkPosRow]; push_cast [Nat.cast_sub hSoi]; linarith
  have eU : ((P.U : ℕ) : ℚ) = bp * (L.blk j).s.B - bp * (L.blk j).w - bp * row.k -
      bp * row.S - bp * row.f - bp * row.chunks.2.1 := by
    rw [hP]; simp only [sr2lnkPosRow]
    rw [Nat.sub_sub, Nat.sub_sub, Nat.sub_sub, Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast; linarith
  have em : ((P.m : ℕ) : ℚ) = bp * row.m := by rw [hP]; exact hmm
  have eno : ((P.no : ℕ) : ℚ) = bp * ((L.blk j).s.R - row.m) := by rw [hP]; exact hno'
  have ek : ((P.k : ℕ) : ℚ) = bp * row.k := by rw [hP]; exact hkk
  have ef : ((P.f : ℕ) : ℚ) = bp * row.f := by rw [hP]; exact hff
  have eoi : ((P.oi : ℕ) : ℚ) = bp * row.chunks.1 := by rw [hP]; exact hoi'
  have eof : ((P.of : ℕ) : ℚ) = bp * row.chunks.2.1 := by rw [hP]; exact hof'
  have hout : sr2lnkOuterOf (L.blk j) =
      (L.blk j).s.B - (L.blk j).w - row.k - (row.chunks.1 + row.chunks.2.1) + row.m := by
    simp only [sr2lnkOuterOf, hr]
  refine ⟨?_, ?_, ?_⟩
  · push_cast; rw [em, eno]; ring
  · push_cast; rw [ek, eb, ef, eoi, eof, eU]; ring
  · push_cast; rw [em, eb, ef, eU, hout]; ring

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
# W16(d) nested kind: content widths and word sizes (`ModSr2LayNestedKindFamSize`)

**Content vs capacity.** The menu `sr2lnkMenu L n` has blocks of capacity length `b′ = sr2lnkBp L n`.
The words of a block use the *content* length `b = sr2lnkBp L nc` (`nc ≤ n`): content positions are
`sr2lnkPosOf L nc j` (natural, exact). Per group `g = j` (`sr2lnks*W`):
`fT = m`, `fS = b + f`, `oT = n_o`, `oS = o_i + o_f`, `tg = k − y_i − y_f`, `ch = y_i + y_f`,
`us = U`, `sl = w − G` (all `0` past `nb`). The capacity facts (`Sr2lnksCaps`) are a hypothesis
on `(n, nc)`; with them `sr2lnksGeo` is the layout geometry `Sr2lnklGeo` at the instance's entry.

**Instance grouping.** Content scale `Lr = (log₂N + 1)(1 + η/δ)` (`sr2lnksLr`) with the rate floor
`δ = sr2lnksDel L` (`≤ σ`, `≤ w_j − G_j`); `ns, t, ks` by W14 (`sr2lnk_group` with `bp = b`).
The entry is `sr2lnksEnt` (on the menu once `Lr ≥ K b`, `sr2lnks_ent_mem`).

**Sizes** (`sr2lnks_numR_lt`, `sr2lnks_nP_lt`, `sr2lnks_slots_lt`): under `Sr2SizeEta` and
`Sr2PoolIn` at `η ≥ 0`, `numR < PV t`, `nP < PA t` and `SLOTS < PJ t`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Content widths -/

/-- Content positions of template `g` at content multiplier `nc` (zero past `nb`). -/
def sr2lnksPos (L : Sr2LaySpec) (nc g : ℕ) : Sr2lnkPos :=
  if h : g < L.nb then sr2lnkPosOf L nc ⟨g, h⟩ else ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def sr2lnksFT (L : Sr2LaySpec) (nc g : ℕ) : ℕ := (sr2lnksPos L nc g).m
def sr2lnksFS (L : Sr2LaySpec) (nc g : ℕ) : ℕ := (sr2lnksPos L nc g).b + (sr2lnksPos L nc g).f
def sr2lnksOT (L : Sr2LaySpec) (nc g : ℕ) : ℕ := (sr2lnksPos L nc g).no
def sr2lnksOS (L : Sr2LaySpec) (nc g : ℕ) : ℕ := (sr2lnksPos L nc g).oi + (sr2lnksPos L nc g).of
def sr2lnksTG (L : Sr2LaySpec) (nc g : ℕ) : ℕ :=
  (sr2lnksPos L nc g).k - (sr2lnksPos L nc g).yi - (sr2lnksPos L nc g).yf
def sr2lnksCH (L : Sr2LaySpec) (nc g : ℕ) : ℕ := (sr2lnksPos L nc g).yi + (sr2lnksPos L nc g).yf
def sr2lnksUS (L : Sr2LaySpec) (nc g : ℕ) : ℕ := (sr2lnksPos L nc g).U
def sr2lnksSL (L : Sr2LaySpec) (nc g : ℕ) : ℕ := (sr2lnksPos L nc g).slot

/-- **The capacity facts** of the content widths against the capacity dims of the nested menu at
multiplier `n` (sparse groups). -/
structure Sr2lnksCaps (L : Sr2LaySpec) (n nc : ℕ) : Prop where
  capA : ∀ g, sr2lnklmDense (sr2lnkTy L n) g = false →
    2 ^ sr2lnksOT L nc g ≤ (sr2lnklmU (sr2lnkTy L n) (sr2lnkM L) g).1
  capB : ∀ g, sr2lnklmDense (sr2lnkTy L n) g = false →
    2 ^ (sr2lnksOS L nc g + sr2lnksCH L nc g) *
        (2 * sr2lnkbK (sr2lnksOT L nc g) (sr2lnksOS L nc g) (sr2lnksCH L nc g)) ≤
      (sr2lnklmU (sr2lnkTy L n) (sr2lnkM L) g).2.1
  capC : ∀ g, sr2lnklmDense (sr2lnkTy L n) g = false →
    2 ^ sr2lnksOS L nc g ≤ (sr2lnklmU (sr2lnkTy L n) (sr2lnkM L) g).2.2

/-! ## 2. The rate floor -/

/-- `min` of a list with a default. -/
theorem sr2lnks_foldr_min_le (l : List ℚ) (a : ℚ) :
    l.foldr min a ≤ a ∧ ∀ x ∈ l, l.foldr min a ≤ x := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨(min_le_right _ _).trans ih.1, min_le_left _ _, fun x hx =>
      (min_le_right _ _).trans (ih.2 x hx)⟩

theorem sr2lnks_foldr_min_pos (l : List ℚ) {a : ℚ} (ha : 0 < a) (hl : ∀ x ∈ l, 0 < x) :
    0 < l.foldr min a := by
  induction l with
  | nil => simpa using ha
  | cons y l ih =>
    simp only [List.foldr_cons]
    exact lt_min (hl y (by simp)) (ih fun x hx => hl x (by simp [hx]))

/-- **The rate floor** `δ = min(σ, min_j (w_j − G_j))`. -/
def sr2lnksDel (L : Sr2LaySpec) : ℚ :=
  ((List.finRange L.nb).map fun j => (L.blk j).w - (L.blk j).s.G).foldr min sr2LSlack

theorem sr2lnksDel_le_slack (L : Sr2LaySpec) : sr2lnksDel L ≤ sr2LSlack :=
  (sr2lnks_foldr_min_le _ _).1

theorem sr2lnksDel_le (L : Sr2LaySpec) (j : Fin L.nb) :
    sr2lnksDel L ≤ (L.blk j).w - (L.blk j).s.G :=
  (sr2lnks_foldr_min_le _ _).2 _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)

/-- Per-block rates of a nested spec: `R_j ≥ σ`, `B_j − w_j ≥ σ`, `G_j < w_j`. -/
theorem sr2lnks_blk_rates {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (j : Fin L.nb) :
    sr2LSlack ≤ (L.blk j).s.R ∧ sr2LSlack ≤ (L.blk j).s.B - (L.blk j).w ∧
      (L.blk j).s.G < (L.blk j).w := by
  obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
  obtain ⟨_, hw, _, H⟩ := sr2ln_blk_ok hr (hL.blk j)
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have h1 := H.state.RG; have h2 := H.state.G_lt; have h3 := H.state.w_lt
  have h4 := H.state.B_gt
  rw [hw]
  refine ⟨by linarith, by linarith, h2⟩

theorem sr2lnksDel_pos {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) : 0 < sr2lnksDel L := by
  refine sr2lnks_foldr_min_pos _ sr2LSlack_pos fun x hx => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
  have := (sr2lnks_blk_rates hk hL j).2.2
  linarith

/-! ## 3. Instance grouping -/

/-- The parameters `xs`. -/
def sr2lnksXs (N : ℕ) (es : List ℕ) : List ℚ := es.map (srExchRate N)

/-- **The content scale** `Lr = (log₂ N + 1)(1 + η/δ)`. -/
noncomputable def sr2lnksLr (L : Sr2LaySpec) (η : ℚ) (N : ℕ) : ℝ :=
  (((Nat.log2 N : ℚ) + 1) * (1 + η / sr2lnksDel L) : ℚ)

/-- Real blocks per type (content length `b = sr2lnkBp L nc`). -/
noncomputable def sr2lnksNs (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    Fin L.nb → ℕ :=
  sr2lnkNs (fun j => ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ)) (sr2lnksLr L η N) (sr2lnkBp L nc)

/-- The repetitions `t`. -/
noncomputable def sr2lnksT (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2itRep (sr2lnkK L) (∑ j, sr2lnksNs L nc η N es j)

/-- The copies per type. -/
noncomputable def sr2lnksKs (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    Fin L.nb → ℕ :=
  fun j => sr2itCopies (sr2lnksT L nc η N es) (sr2lnksNs L nc η N es j)

/-- **The menu entry** of an instance. -/
noncomputable def sr2lnksEnt (L : Sr2LaySpec) (n nc : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    List IncFactor × ℕ :=
  (sr2itFactors (sr2lnkTy L n) (sr2lnksKs L nc η N es), sr2lnkM L)

/-- The copy-index padding `Kc = Σ_j ks_j`. -/
noncomputable def sr2lnksKc (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  ∑ j, sr2lnksKs L nc η N es j

theorem sr2lnks_kc_le (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (g : ℕ) :
    sr2lnklmKs (sr2lnksKs L nc η N es) g ≤ sr2lnksKc L nc η N es := by
  unfold sr2lnklmKs
  split_ifs with hg
  · exact Finset.single_le_sum (f := fun j => sr2lnksKs L nc η N es j)
      (fun _ _ => Nat.zero_le _) (mem_univ _)
  · exact Nat.zero_le _

/-- **The layout geometry** of an instance (omitted permutations `om` per group and chunk). -/
noncomputable def sr2lnksGeo (L : Sr2LaySpec) (n nc : ℕ) (hcap : Sr2lnksCaps L n nc) (η : ℚ)
    (N : ℕ) (es : List ℕ)
    (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g))) :
    Sr2lnklGeo (sr2lnksEnt L n nc η N es) :=
  sr2lnklmGeo (sr2lnkTy L n) (sr2lnksKs L nc η N es) (sr2lnkM L) (sr2lnksKc L nc η N es)
    (sr2lnks_kc_le L nc η N es) (sr2lnksFT L nc) (sr2lnksFS L nc) (sr2lnksOT L nc)
    (sr2lnksOS L nc) (sr2lnksTG L nc) (sr2lnksCH L nc) (sr2lnksUS L nc) (sr2lnksSL L nc) om
    hcap.capA hcap.capB hcap.capC

/-! ## 4. The grouping facts -/

/-- **The grouping of an instance**: once `K b ≤ Lr`, `t > 0`, `ks_j ≤ B`, and the coverage
`λ_j Lr ≤ t ks_j b`. -/
theorem sr2lnks_group {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {nc : ℕ}
    (hnc : 0 < nc) {η : ℚ} {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lnksXs N es))
    (hLr : (sr2lnkK L : ℝ) * sr2lnkBp L nc ≤ sr2lnksLr L η N) :
    0 < sr2lnksT L nc η N es ∧ (∀ j, sr2lnksKs L nc η N es j ≤ sr2lnkB L) ∧
      ∀ j, ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) * sr2lnksLr L η N ≤
        ((sr2lnksT L nc η N es * sr2lnksKs L nc η N es j * sr2lnkBp L nc : ℕ) : ℝ) := by
  have hbp : 0 < sr2lnkBp L nc :=
    Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hlam : ∀ j, (0 : ℝ) ≤ ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) := fun j => by
    exact_mod_cast hL.lam_nonneg _ hdom j
  have hsum : ∑ j, ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) = 1 := by
    rw [← Rat.cast_sum, hL.lam_sum _ hdom, Rat.cast_one]
  obtain ⟨ht, hks, hcov, -⟩ := sr2lnk_group _ hlam hsum hbp (sr2lnkK_pos L) hLr
    (fun _ => (0 : ℝ)) (fun _ => le_rfl)
  refine ⟨ht, fun j => ?_, hcov⟩
  exact (hks j).trans (by unfold sr2lnkB; omega)

/-- The entry of an instance is on the menu once the grouping holds. -/
theorem sr2lnks_ent_mem {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {n nc : ℕ}
    (hnc : 0 < nc) {η : ℚ} {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lnksXs N es))
    (hLr : (sr2lnkK L : ℝ) * sr2lnkBp L nc ≤ sr2lnksLr L η N) :
    sr2lnksEnt L n nc η N es ∈ sr2lnkMenu L n :=
  sr2lnkMenu_mem L n (sr2lnks_group hL hnc hdom hLr).2.1

/-! ## 5. Sizes -/

/-- `2^{⌊log₂N (r + η)⌋} < 2^e` once `e ≥ (log₂N + 1)(1 + η/δ) r` with `δ ≤ r`. -/
theorem sr2lnks_exp_lt {N : ℕ} {δ r η : ℚ} (hδ : 0 < δ) (hr : δ ≤ r) (hη : 0 ≤ η) {e : ℕ}
    (he : ((((Nat.log2 N : ℚ) + 1) * (1 + η / δ) : ℚ) : ℝ) * (r : ℝ) ≤ e) :
    srExpSizeExact N (r + η) < 2 ^ e := by
  unfold srExpSizeExact
  apply Nat.pow_lt_pow_right (by norm_num)
  have h1 := srDyadicExpExact_le_mul (Nat.log2 N) (r := r + η) (by linarith)
  have hδr : ((1 + η / δ) * r : ℚ) ≥ r + η := by
    rw [add_mul, one_mul, div_mul_eq_mul_div, ge_iff_le, add_le_add_iff_left,
      le_div_iff₀ hδ]
    exact mul_le_mul_of_nonneg_left hr hη
  have h2 : ((Nat.log2 N : ℚ) : ℝ) * ((r + η : ℚ) : ℝ) <
      ((((Nat.log2 N : ℚ) + 1) * (1 + η / δ) : ℚ) : ℝ) * (r : ℝ) := by
    rw [← Rat.cast_mul, ← Rat.cast_mul, Rat.cast_lt]
    have hl : (0 : ℚ) ≤ Nat.log2 N := Nat.cast_nonneg _
    have hrη : 0 < r + η := by linarith
    nlinarith
  have h3 : ((srDyadicExpExact (Nat.log2 N) (r + η) : ℕ) : ℝ) < (e : ℝ) := by
    refine lt_of_le_of_lt ?_ (h2.trans_le he)
    simpa using h1
  exact_mod_cast h3

/-- **Coverage of a word**: per-type position counts `cnt_j = b ρ_j` and coverage
`λ_j Lr ≤ t ks_j b` give `Lr Σ_j λ_j ρ_j ≤ t Σ_j ks_j cnt_j`. -/
theorem sr2lnks_cover {H : ℕ} (lam : Fin H → ℝ) (Lr : ℝ) (t b : ℕ) (ks cnt : Fin H → ℕ)
    (ρ : Fin H → ℝ) (hρ : ∀ j, 0 ≤ ρ j) (hcov : ∀ j, lam j * Lr ≤ ((t * ks j * b : ℕ) : ℝ))
    (hc : ∀ j, (cnt j : ℝ) = b * ρ j) :
    Lr * ∑ j, lam j * ρ j ≤ ((t * ∑ j, ks j * cnt j : ℕ) : ℝ) := by
  rw [Finset.mul_sum]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have := mul_le_mul_of_nonneg_right (hcov j) (hρ j)
  push_cast at this
  rw [hc j]
  nlinarith

/-- A flat-code exponent over `range nb` as a sum over `Fin nb`. -/
theorem sr2lnks_sum_range {H : ℕ} (ks : Fin H → ℕ) (f : ℕ → ℕ) :
    ∑ g ∈ range H, sr2lnklmKs ks g * f g = ∑ j : Fin H, ks j * f j := by
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [sr2lnklmKs, j.isLt]

/-- **The size core**: per-type counts `cnt_j = b ρ_j` with mixed rate `r = Σ λ_j ρ_j ≥ δ` give
`2^{⌊log₂N (r + η)⌋} < 2^{t Σ ks_j cnt_j}` once the grouping holds. -/
theorem sr2lnks_size_core {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) {nc : ℕ} (hnc : 0 < nc) {η : ℚ} (hη : 0 ≤ η) {N : ℕ}
    {es : List ℕ} (hdom : S.dom (sr2lnksXs N es))
    (hLr : (sr2lnkK L : ℝ) * sr2lnkBp L nc ≤ sr2lnksLr L η N) (cnt : Fin L.nb → ℕ)
    (ρ : Fin L.nb → ℚ) (hρ : ∀ j, 0 ≤ ρ j) (hc : ∀ j, (cnt j : ℚ) = sr2lnkBp L nc * ρ j)
    (hr : sr2lnksDel L ≤ L.mix (sr2lnksXs N es) ρ) :
    srExpSizeExact N (L.mix (sr2lnksXs N es) ρ + η) <
      2 ^ (sr2lnksT L nc η N es * ∑ j, sr2lnksKs L nc η N es j * cnt j) := by
  apply sr2lnks_exp_lt (sr2lnksDel_pos hk hL) hr hη
  have hcov := (sr2lnks_group hL hnc hdom hLr).2.2
  have h := sr2lnks_cover (fun j => ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ)) (sr2lnksLr L η N)
    (sr2lnksT L nc η N es) (sr2lnkBp L nc) (sr2lnksKs L nc η N es) cnt (fun j => (ρ j : ℝ))
    (fun j => by exact_mod_cast hρ j) hcov (fun j => by exact_mod_cast hc j)
  refine le_trans (le_of_eq ?_) h
  unfold sr2lnksLr Sr2LaySpec.mix
  push_cast
  rfl

/-- **Exact content counts of a nested block** (rationals): targets `m + n_o = b R`; pool bits
`(k − y_i − y_f) + (y_i + y_f) + (b + f) + (o_i + o_f) + U = b (B − w)`; slot `= b (w − G)`. -/
theorem sr2lnks_counts {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) (j : Fin L.nb) :
    ((sr2lnksFT L nc j + sr2lnksOT L nc j : ℕ) : ℚ) = sr2lnkBp L nc * (L.blk j).s.R ∧
      ((sr2lnksTG L nc j + sr2lnksCH L nc j + sr2lnksFS L nc j + sr2lnksOS L nc j +
        sr2lnksUS L nc j : ℕ) : ℚ) = sr2lnkBp L nc * ((L.blk j).s.B - (L.blk j).w) ∧
      ((sr2lnksSL L nc j : ℕ) : ℚ) = sr2lnkBp L nc * ((L.blk j).w - (L.blk j).s.G) := by
  obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
  have hb := hL.blk j
  obtain ⟨e1, e2, -⟩ := sr2lnkPos_eqs nc hr hb
  obtain ⟨_, hw, _, H⟩ := sr2ln_blk_ok hr hb
  obtain ⟨_, _, _, _, hyi, hyf, hh, hhk, _, _, hG0, hGw, hk0, _⟩ := sr2lnk_rates_ok hr hb
  have hP : sr2lnksPos L nc j = sr2lnkPosOf L nc j := by simp [sr2lnksPos, j.isLt]
  have hPr : sr2lnkPosOf L nc j = sr2lnkPosRow L nc (L.blk j).s (L.blk j).w row := by
    simp only [sr2lnkPosOf, hr]
  have mem : ∀ q ∈ [row.chunks.2.2.1, row.chunks.2.2.2, row.k, (L.blk j).w, (L.blk j).s.G],
      q ∈ sr2lnkRatesOf (L.blk j) := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    simp only [sr2lnkRatesOf, hr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases hq with h | h | h | h | h <;> subst h <;> simp
  have c := fun q hq hq0 => sr2lnkP_cast L nc j (q := q) (mem q hq) hq0
  have hyk : row.chunks.2.2.1 + row.chunks.2.2.2 ≤ row.k := by
    have hic := H.innerChunk; have hoc := H.outerChunk
    rcases hic with ⟨-, h1⟩ | ⟨-, -, -, h1⟩ <;> rcases hoc with ⟨-, h2⟩ | ⟨-, -, h2⟩ <;> linarith
  have cyi := c row.chunks.2.2.1 (by simp) hyi
  have cyf := c row.chunks.2.2.2 (by simp) hyf
  have ck := c row.k (by simp) hk0
  have cw := c (L.blk j).w (by simp) (by linarith)
  have cG := c (L.blk j).s.G (by simp) hG0
  have hbp : (0 : ℚ) ≤ sr2lnkBp L nc := Nat.cast_nonneg _
  have hyk' : sr2lnkP L nc row.chunks.2.2.1 + sr2lnkP L nc row.chunks.2.2.2 ≤ sr2lnkP L nc row.k := by
    have : ((sr2lnkP L nc row.chunks.2.2.1 + sr2lnkP L nc row.chunks.2.2.2 : ℕ) : ℚ) ≤
        (sr2lnkP L nc row.k : ℕ) := by push_cast; rw [cyi, cyf, ck]; nlinarith
    exact_mod_cast this
  have hGw' : sr2lnkP L nc (L.blk j).s.G ≤ sr2lnkP L nc (L.blk j).w := sr2lnkP_mono L nc hGw.le
  refine ⟨?_, ?_, ?_⟩
  · simp only [sr2lnksFT, sr2lnksOT, hP]; exact e1
  · simp only [sr2lnksTG, sr2lnksCH, sr2lnksFS, sr2lnksOS, sr2lnksUS, hP]
    rw [← e2]
    have hy : (sr2lnkPosOf L nc j).yi + (sr2lnkPosOf L nc j).yf ≤ (sr2lnkPosOf L nc j).k := by
      rw [hPr]; exact hyk'
    congr 1
    omega
  · simp only [sr2lnksSL, hP, hPr, sr2lnkPosRow]
    rw [Nat.cast_sub hGw', cw, cG]; ring

/-! ## 6. The word capacities of the geometry -/

section Words

variable (L : Sr2LaySpec) (n nc : ℕ) (hcap : Sr2lnksCaps L n nc) (η : ℚ) (N : ℕ) (es : List ℕ)
  (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))

theorem sr2lnks_geo_ks : (sr2lnksGeo L n nc hcap η N es om).ks = sr2lnklmKs (sr2lnksKs L nc η N es) :=
  rfl

theorem sr2lnks_G : sr2lnklG (sr2lnksEnt L n nc η N es) = L.nb := sr2lnklm_G _ _ _

/-- The row-word capacity `PV t = 2^{t Σ_j ks_j (m_j + n_oj)}`. -/
theorem sr2lnks_PV (t : ℕ) : (sr2lnksGeo L n nc hcap η N es om).PV t =
    2 ^ (t * ∑ j : Fin L.nb, sr2lnksKs L nc η N es j * (sr2lnksFT L nc j + sr2lnksOT L nc j)) := by
  unfold Sr2lnklGeo.PV Sr2lnklGeo.rV
  rw [sr2lnklm_bsR_prod _ _ _ _ _ _ (sr2lnksGeo L n nc hcap η N es om).ks_le, sr2lnks_G,
    sr2lnks_geo_ks, sr2lnks_sum_range]
  congr 2

/-- The pool-word capacity `PA t = 2^{t Σ_j ks_j (tg + ch + fS + oS + us)_j}`. -/
theorem sr2lnks_PA (t : ℕ) : (sr2lnksGeo L n nc hcap η N es om).PA t =
    2 ^ (t * ∑ j : Fin L.nb, sr2lnksKs L nc η N es j * (sr2lnksTG L nc j + sr2lnksCH L nc j +
      sr2lnksFS L nc j + sr2lnksOS L nc j + sr2lnksUS L nc j)) := by
  unfold Sr2lnklGeo.PA Sr2lnklGeo.rA
  rw [sr2lnklm_bsR_prod _ _ _ _ _ _ (sr2lnksGeo L n nc hcap η N es om).ks_le, sr2lnks_G,
    sr2lnks_geo_ks, sr2lnks_sum_range]
  congr 2
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [Finset.sum_range_succ, Sr2lnklGeo.wA, sr2lnksGeo, sr2lnklmGeo]

/-- The slot-word capacity `PJ t = 2^{t Σ_j ks_j sl_j}`. -/
theorem sr2lnks_PJ (t : ℕ) : (sr2lnksGeo L n nc hcap η N es om).PJ t =
    2 ^ (t * ∑ j : Fin L.nb, sr2lnksKs L nc η N es j * sr2lnksSL L nc j) := by
  unfold Sr2lnklGeo.PJ Sr2lnklGeo.rJ
  rw [sr2lnklm_bsR_prod _ _ _ _ _ _ (sr2lnksGeo L n nc hcap η N es om).ks_le, sr2lnks_G,
    sr2lnks_geo_ks, sr2lnks_sum_range]
  simp [Sr2lnklGeo.wJ, sr2lnksGeo, sr2lnklmGeo]

end Words

/-- A mixture of rates `≥ c` is `≥ c`. -/
theorem sr2lnks_mix_ge {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {xs : List ℚ}
    (hdom : S.dom xs) (ρ : Fin L.nb → ℚ) {c : ℚ} (hc : ∀ j, c ≤ ρ j) : c ≤ L.mix xs ρ := by
  unfold Sr2LaySpec.mix
  calc c = ∑ j, L.lam xs j * c := by rw [← Finset.sum_mul, hL.lam_sum xs hdom, one_mul]
    _ ≤ ∑ j, L.lam xs j * ρ j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j) (hL.lam_nonneg xs hdom j)

theorem sr2lnks_mix_sub (L : Sr2LaySpec) (xs : List ℚ) (f g : Fin L.nb → ℚ) :
    L.mix xs f - L.mix xs g = L.mix xs fun j => f j - g j := by
  unfold Sr2LaySpec.mix
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ## 7. The three size facts -/

section Sizes

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  {n nc : ℕ} (hcap : Sr2lnksCaps L n nc) (hnc : 0 < nc) {η : ℚ} (hη : 0 ≤ η) {N : ℕ}
  {es : List ℕ} (hdom : S.dom (sr2lnksXs N es))
  (hLr : (sr2lnkK L : ℝ) * sr2lnkBp L nc ≤ sr2lnksLr L η N)
  (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))
include hk hL hnc hη hdom hLr

/-- **Rows fit the row word**: `numR ≤ N^{R+η}` gives `numR < PV t`. -/
theorem sr2lnks_numR_lt {numR : ℕ}
    (hR : numR ≤ srExpSizeExact N ((S.st (sr2lnksXs N es)).R + η)) :
    numR < (sr2lnksGeo L n nc hcap η N es om).PV (sr2lnksT L nc η N es) := by
  rw [sr2lnks_PV]
  refine lt_of_le_of_lt hR ?_
  rw [hL.st _ hdom]
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  refine sr2lnks_size_core hk hL hnc hη hdom hLr _ (fun j => (L.blk j).s.R)
    (fun j => by linarith [(sr2lnks_blk_rates hk hL j).1])
    (fun j => (sr2lnks_counts hk hL nc j).1) ?_
  exact sr2lnks_mix_ge hL hdom _ fun j =>
    (sr2lnksDel_le_slack L).trans (sr2lnks_blk_rates hk hL j).1

/-- **Pools fit the pool word**: `nP ≤ N^{B−w+η}` gives `nP < PA t`. -/
theorem sr2lnks_nP_lt {nP : ℕ}
    (hP : nP ≤ srExpSizeExact N ((S.st (sr2lnksXs N es)).B - S.w (sr2lnksXs N es) + η)) :
    nP < (sr2lnksGeo L n nc hcap η N es om).PA (sr2lnksT L nc η N es) := by
  rw [sr2lnks_PA]
  refine lt_of_le_of_lt hP ?_
  rw [hL.st _ hdom, hL.w _ hdom]
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have e : (L.st (sr2lnksXs N es)).B - L.mix (sr2lnksXs N es) (fun j => (L.blk j).w) =
      L.mix (sr2lnksXs N es) fun j => (L.blk j).s.B - (L.blk j).w :=
    sr2lnks_mix_sub L _ _ _
  rw [e]
  refine sr2lnks_size_core hk hL hnc hη hdom hLr _ (fun j => (L.blk j).s.B - (L.blk j).w)
    (fun j => by linarith [(sr2lnks_blk_rates hk hL j).2.1])
    (fun j => (sr2lnks_counts hk hL nc j).2.1) ?_
  exact sr2lnks_mix_ge hL hdom _ fun j =>
    (sr2lnksDel_le_slack L).trans (sr2lnks_blk_rates hk hL j).2.1

/-- **Slots fit the slot word**: `SLOTS ≤ N^{w−G+η}` gives `SLOTS < PJ t`. -/
theorem sr2lnks_slots_lt {SLOTS : ℕ}
    (hS : SLOTS ≤ srExpSizeExact N (S.w (sr2lnksXs N es) - (S.st (sr2lnksXs N es)).G + η)) :
    SLOTS < (sr2lnksGeo L n nc hcap η N es om).PJ (sr2lnksT L nc η N es) := by
  rw [sr2lnks_PJ]
  refine lt_of_le_of_lt hS ?_
  rw [hL.st _ hdom, hL.w _ hdom]
  have e : L.mix (sr2lnksXs N es) (fun j => (L.blk j).w) - (L.st (sr2lnksXs N es)).G =
      L.mix (sr2lnksXs N es) fun j => (L.blk j).w - (L.blk j).s.G :=
    sr2lnks_mix_sub L _ _ _
  rw [e]
  refine sr2lnks_size_core hk hL hnc hη hdom hLr _ (fun j => (L.blk j).w - (L.blk j).s.G)
    (fun j => by linarith [(sr2lnks_blk_rates hk hL j).2.2])
    (fun j => (sr2lnks_counts hk hL nc j).2.2) ?_
  exact sr2lnks_mix_ge hL hdom _ fun j => sr2lnksDel_le L j

end Sizes

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(d) nested kind: the frame digits `fp` (`ModSr2LayNestedKindFamDigit`)

**Tag split.** In block `(s, g, c)` the pool word carries the tag fields `a0 = af … 0` (tag minus
chunks, `tg` bits) and `a1 = af … 1` (chunks, `ch = y_i + y_f` bits). The **individual** part is
`(a0 mod 2^{hi g}, a1 mod 2^{yi g})` with `hi = h − y_i`; the **family** part is
`(a0 / 2^{hi g}, a1 / 2^{yi g})` (`k − h − y_f` and `y_f` bits).

**Compact indices.** `tagIx t a` is the flat code of all blocks' `(a0, a1)` (capacity
`nTag t`), `famIx t a` the flat code of their family parts (capacity `nFam t`).

**Digits.** Radix `rad` (a constant common multiple of the factorials, `sr2lnkdRad`), `nd =
nBlk·(nTag + nFam)` with `nBlk = t·G·Kc`. Digit `ιIx β λ = β·nTag + λ` decodes (Lehmer code,
`sr2lnkdPerm`) the individual permutation `ι_{β,λ}` of the `m + b` fixed targets and individual
sources; digit `φIx β F = nBlk·nTag + β·nFam + F` decodes the family permutation `φ_{β,F}` of the
`m + b + f` fixed positions. The block permutation of a tag word `x` is
`fp β x = φ_{β, famIx x} ∘ (ι_{β, tagIx x} ⊕ id_f)` (`sr2lnkdFp`), in the form `FamLay` wants
(`Γ.fixW fp`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Lehmer decoding -/

/-- **Lehmer decoding** of a number into a permutation of `Fin n` (onto from `range n!`). -/
def sr2lnkdPerm : (n : ℕ) → ℕ → Equiv.Perm (Fin n)
  | 0, _ => 1
  | n + 1, x => Equiv.Perm.decomposeFin.symm
      (⟨x % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩, sr2lnkdPerm n (x / (n + 1)))

/-- Decoding only sees `x mod n!`. -/
theorem sr2lnkdPerm_mod : ∀ (n x : ℕ), sr2lnkdPerm n (x % n.factorial) = sr2lnkdPerm n x
  | 0, _ => rfl
  | n + 1, x => by
    simp only [sr2lnkdPerm, Nat.factorial_succ]
    have h1 : x % ((n + 1) * n.factorial) % (n + 1) = x % (n + 1) := Nat.mod_mul_right_mod _ _ _
    have h2 : x % ((n + 1) * n.factorial) / (n + 1) = x / (n + 1) % n.factorial :=
      Nat.mod_mul_right_div_self _ _ _
    rw [h2, sr2lnkdPerm_mod n]
    congr 3

/-- Decoding is onto from `range n!`. -/
theorem sr2lnkdPerm_surj : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
    ∃ x < n.factorial, sr2lnkdPerm n x = σ
  | 0, σ => ⟨0, Nat.factorial_pos 0, Subsingleton.elim _ _⟩
  | n + 1, σ => by
    obtain ⟨y, hy, hyσ⟩ := sr2lnkdPerm_surj n (Equiv.Perm.decomposeFin σ).2
    have hlt := (Equiv.Perm.decomposeFin σ).1.isLt
    refine ⟨(Equiv.Perm.decomposeFin σ).1.val + (n + 1) * y, ?_, ?_⟩
    · rw [Nat.factorial_succ]
      nlinarith
    · simp only [sr2lnkdPerm]
      rw [Equiv.symm_apply_eq]
      have h1 : ((Equiv.Perm.decomposeFin σ).1.val + (n + 1) * y) % (n + 1) =
          (Equiv.Perm.decomposeFin σ).1.val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      have h2 : ((Equiv.Perm.decomposeFin σ).1.val + (n + 1) * y) / (n + 1) = y := by
        rw [Nat.add_mul_div_left _ _ (Nat.succ_pos n), Nat.div_eq_of_lt hlt, zero_add]
      refine Prod.ext ?_ ?_
      · exact Fin.ext h1
      · simp only [h2, hyσ]

/-! ## 2. Extension and casts -/

/-- `ι ⊕ id` on `Fin (p + q)`. -/
def sr2lnkdExt {p q : ℕ} (ι : Equiv.Perm (Fin p)) : Equiv.Perm (Fin (p + q)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr ι (Equiv.refl _))

/-- A permutation along `p = q`. -/
def sr2lnkdCast {p q : ℕ} (h : p = q) (σ : Equiv.Perm (Fin p)) : Equiv.Perm (Fin q) :=
  (finCongr h).permCongr σ

/-! ## 3. Tag indices and digits of a layout geometry -/

/-- The individual/family widths of a group: `hi` (individual tag bits outside the chunks) and
`yi` (individual chunk bits); `bW`/`fW` split the fixed sources (`fS = bW + fW`). -/
structure Sr2lnkdSplit {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) where
  hi : ℕ → ℕ
  yi : ℕ → ℕ
  bW : ℕ → ℕ
  fW : ℕ → ℕ
  hS : ∀ g, Γ.fS g = bW g + fW g
  /-- Omitted individual sources `o_i` (the omitted envelope is `ΩF([0, oT + oi))`). -/
  oi : ℕ → ℕ

namespace Sr2lnkdSplit

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ)

/-- Radices of the compact tag code (`tg`, `ch` bits per block). -/
def rT (_ : Sr2lnkdSplit Γ) : ℕ → ℕ → ℕ → ℕ := sr2lnklR Γ.ks fun g q => if q = 0 then Γ.tg g else Γ.ch g

/-- Radices of the compact family code (`tg − hi`, `ch − yi` bits per block). -/
def rF : ℕ → ℕ → ℕ → ℕ :=
  sr2lnklR Γ.ks fun g q => if q = 0 then Γ.tg g - Z.hi g else Γ.ch g - Z.yi g

/-- The compact tag index of a (pool or tag) word. -/
def tagIx (Y : Sr2lnkdSplit Γ) (t a : ℕ) : ℕ :=
  sr2lnklEnc t (sr2lnklG ent) Γ.Kc 2 Y.rT fun s g c q => Γ.af t a s g c q

/-- The compact family index of a word. -/
def famIx (t a : ℕ) : ℕ :=
  sr2lnklEnc t (sr2lnklG ent) Γ.Kc 2 Z.rF fun s g c q =>
    if q = 0 then Γ.af t a s g c 0 / 2 ^ Z.hi g else Γ.af t a s g c 1 / 2 ^ Z.yi g

/-- Number of tags and of families (code capacities). -/
def nTag (Y : Sr2lnkdSplit Γ) (t : ℕ) : ℕ := (sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Y.rT).prod
def nFam (t : ℕ) : ℕ := (sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Z.rF).prod

/-- Number of block slots `t·G·Kc` (padding copies included). -/
def nBlk (_ : Sr2lnkdSplit Γ) (t : ℕ) : ℕ := t * sr2lnklG ent * Γ.Kc

/-- Flat block index. -/
def bIx (_ : Sr2lnkdSplit Γ) (s g c : ℕ) : ℕ := (s * sr2lnklG ent + g) * Γ.Kc + c

/-- **Number of digits**: one per (block, tag) and one per (block, family). -/
def nd (t : ℕ) : ℕ := Z.nBlk t * (Z.nTag t + Z.nFam t)

/-- Digit index of `ι_{β,λ}`. -/
def ιIx (t s g c x : ℕ) : ℕ := Z.bIx s g c * Z.nTag t + Z.tagIx t x

/-- Digit index of `φ_{β,F}`. -/
def φIx (t s g c x : ℕ) : ℕ :=
  Z.nBlk t * Z.nTag t + Z.bIx s g c * Z.nFam t + Z.famIx t x

/-- The value of digit `i` (`0` out of range). -/
def dig {nd rad : ℕ} (φ : Fin nd → Fin rad) (i : ℕ) : ℕ := if h : i < nd then (φ ⟨i, h⟩).val else 0

/-- **The block permutation** of tag word `x` under digits `φ`:
`φ_{β, famIx x} ∘ (ι_{β, tagIx x} ⊕ id)`, cast to `Fin (fT + fS)`. -/
def fp (t : ℕ) {rad : ℕ} (φ : Fin (Z.nd t) → Fin rad) (s g c x : ℕ) :
    Equiv.Perm (Fin (Γ.fT g + Γ.fS g)) :=
  sr2lnkdCast (by rw [Z.hS g, Nat.add_assoc])
      (sr2lnkdPerm (Γ.fT g + Z.bW g + Z.fW g) (dig φ (Z.φIx t s g c x))) *
    sr2lnkdCast (by rw [Z.hS g, Nat.add_assoc])
      (sr2lnkdExt (q := Z.fW g) (sr2lnkdPerm (Γ.fT g + Z.bW g) (dig φ (Z.ιIx t s g c x))))

end Sr2lnkdSplit

/-- **The radix**: `Π_{g < G} (fT + bW)! (fT + fS)!` — a common multiple of all the factorials
(so a uniform digit decodes to a uniform permutation, `sr2lnkdPerm_mod`). -/
def sr2lnkdRad {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) : ℕ :=
  ∏ g ∈ range (sr2lnklG ent), (Γ.fT g + Z.bW g).factorial * (Γ.fT g + Γ.fS g).factorial

theorem sr2lnkdRad_pos {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) :
    0 < sr2lnkdRad Z :=
  Finset.prod_pos fun _ _ => Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

theorem sr2lnkdRad_dvd {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ)
    {g : ℕ} (hg : g < sr2lnklG ent) :
    (Γ.fT g + Z.bW g).factorial ∣ sr2lnkdRad Z ∧ (Γ.fT g + Γ.fS g).factorial ∣ sr2lnkdRad Z := by
  have h := Finset.dvd_prod_of_mem
    (fun g => (Γ.fT g + Z.bW g).factorial * (Γ.fT g + Γ.fS g).factorial) (mem_range.mpr hg)
  exact ⟨(Dvd.intro _ rfl).trans h, (Dvd.intro_left _ rfl).trans h⟩

/-! ## 4. The nested split of the size geometry -/

/-- The individual/family split of the instance geometry `sr2lnksGeo` (`hi = h − y_i`,
`yi = y_i`, `bW = b`, `fW = f`). -/
def sr2lnkdSplitOf (L : Sr2LaySpec) (n nc : ℕ) (hcap : Sr2lnksCaps L n nc) (η : ℚ) (N : ℕ)
    (es : List ℕ) (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g))) :
    Sr2lnkdSplit (sr2lnksGeo L n nc hcap η N es om) where
  hi g := (sr2lnksPos L nc g).h - (sr2lnksPos L nc g).yi
  yi g := (sr2lnksPos L nc g).yi
  bW g := (sr2lnksPos L nc g).b
  fW g := (sr2lnksPos L nc g).f
  hS _ := rfl
  oi g := (sr2lnksPos L nc g).oi

/-! ## 5. The frame of an instance -/

section Frame

variable (L : Sr2LaySpec) (n nc : ℕ) (hcap : Sr2lnksCaps L n nc)
  (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g))) (η : ℚ) (N : ℕ)
  (es : List ℕ)

/-- The pool box of an instance: `max nP (PA t)` (`= PA t` once pools fit). -/
noncomputable def sr2lnkdNPv (nP : ℕ) : ℕ :=
  max nP ((sr2lnksGeo L n nc hcap η N es om).PA (sr2lnksT L nc η N es))

/-- Number of frame digits of an instance. -/
noncomputable def sr2lnkdNd : ℕ :=
  (sr2lnkdSplitOf L n nc hcap η N es om).nd (sr2lnksT L nc η N es)

/-- Radix of the frame digits of an instance. -/
noncomputable def sr2lnkdRadOf : ℕ := sr2lnkdRad (sr2lnkdSplitOf L n nc hcap η N es om)

/-- **The frame** of an instance at digits `φ` (on the pool box). -/
noncomputable def sr2lnkdFrame {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (φ : Fin (sr2lnkdNd L n nc hcap om η N es) → Fin (sr2lnkdRadOf L n nc hcap om η N es)) :
    Sr2lcFrame numR numJ (sr2lnkdNPv L n nc hcap om η N es nP) :=
  sr2lnkfFrame ((sr2lnksGeo L n nc hcap η N es om).addr (sr2lnksT L nc η N es) numR numJ nP
      (sr2lnkdNPv L n nc hcap om η N es nP) (fun j => Fin.castLE (le_max_left _ _) (π j))
      ((sr2lnkdSplitOf L n nc hcap η N es om).fp (sr2lnksT L nc η N es) φ))
    (sr2lnksGeo L n nc hcap η N es om).phis

/-- **Soundness of the instance frame** from the three dims bounds and the pool map. -/
theorem sr2lnkd_frame_ok {numR numI numJ w nP : ℕ} {menu : List (List IncFactor × ℕ)}
    {inst : SrListInst numR numI numJ w} (π : Fin numJ → Fin nP)
    (φ : Fin (sr2lnkdNd L n nc hcap om η N es) → Fin (sr2lnkdRadOf L n nc hcap om η N es))
    (hent : sr2lnksEnt L n nc η N es ∈ menu)
    (hI : numI ≤ (incMixDims (sr2lnksEnt L n nc η N es).1 (sr2lnksEnt L n nc η N es).2).BC ^
      sr2lnksT L nc η N es)
    (hRP : (sr2lnksGeo L n nc hcap η N es om).PR (sr2lnksT L nc η N es) ≤
      (incMixDims (sr2lnksEnt L n nc η N es).1 (sr2lnksEnt L n nc η N es).2).AC ^
        sr2lnksT L nc η N es)
    (hMP : (sr2lnksGeo L n nc hcap η N es om).PM (sr2lnksT L nc η N es) *
        (numJ / nP / (sr2lnksGeo L n nc hcap η N es om).PJ (sr2lnksT L nc η N es) + 1) ≤
      (incMixDims (sr2lnksEnt L n nc η N es).1 (sr2lnksEnt L n nc η N es).2).AB ^
        sr2lnksT L nc η N es)
    (hπ : ∀ j j' : Fin numJ, π j = π j' → j.val / nP = j'.val / nP → j = j') :
    Sr2lcFrameOK menu inst (fun j => Fin.castLE (le_max_left _ _) (π j))
      (sr2lnkdFrame L n nc hcap om η N es (numR := numR) π φ) :=
  sr2lnkl_ok _ _ _ _ hent hI hRP hMP fun j j' he hs =>
    hπ j j' (Fin.castLE_injective _ he) hs

end Frame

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
# W16(d) nested kind: the concrete cells of the estimator (`ModSr2LayNestedKindEstC`)

For a digit split `Y : Sr2lnkdSplit Γ` at power `t`:
* `sr2lnkecBlocks Γ t`: the real blocks `β = (s, g, c)` (`s < t`, `g < G`, `c < ks g`), nodup.
* `sr2lnkecIx Y t β x₁ x₂ = [ιIx β x₁, ιIx β x₂, φIx β x₁, φIx β x₂]`: the four digits of block
  `β` read by the pair `(x₁, x₂)` (donor tag word, receiver tag word).
* `sr2lnkecTerm Y t wt x₁ x₂ loc`: weight `wt` times one cell per real block, with local factor
  `loc β`.
* **`sr2lnkec_term_disj`**: the cells of a term read pairwise disjoint digits (digit indices are
  `bIx`-major; `tagIx < nTag`, `famIx < nFam`, `bIx < nBlk`).
* The local factors: `sr2lnkecSigIn` / `sr2lnkecSigOut` are the fixed-word crossing counts of a
  block decoded from the four digits (`sr2lnTgt ι₁ φ₁ ∖ sr2lnTgt ι₂ φ₂`, resp.
  `sr2lnTgt ι₁ φ₁ ∖ sr2lnEnv φ₂`, Lehmer decoding `sr2lnkdPerm`); `sr2lnkecLoc θ o σ d =
  θ^{σ d + o}` with the omitted crossing `o` of the block (a constant of the pair, since the
  omitted permutations are the fixed `om`).
* `sr2lnkecData`: estimator data from tests given as lists of `(wt, x₁, x₂, loc)`;
  `sr2lnkec_ok`: `Sr2lnkeData.OK` from `wt ≥ 0`, `θ ≥ 0`, `0 < D`.
-/

set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Finset

section Cells

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent)

/-- The real blocks `(s, g, c)` with `s < t`, `g < G`, `c < ks g`. -/
def sr2lnkecBlocks (t : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range t).flatMap fun s => (List.range (sr2lnklG ent)).flatMap fun g =>
    (List.range (Γ.ks g)).map fun c => (s, g, c)

theorem sr2lnkec_mem_blocks {t : ℕ} {β : ℕ × ℕ × ℕ} :
    β ∈ sr2lnkecBlocks Γ t ↔ β.1 < t ∧ β.2.1 < sr2lnklG ent ∧ β.2.2 < Γ.ks β.2.1 := by
  obtain ⟨s, g, c⟩ := β
  simp only [sr2lnkecBlocks, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨s', hs, g', hg, c', hc, rfl, rfl, rfl⟩
    exact ⟨hs, hg, hc⟩
  · rintro ⟨hs, hg, hc⟩
    exact ⟨s, hs, g, hg, c, hc, rfl, rfl, rfl⟩

theorem sr2lnkec_blocks_nodup (t : ℕ) : (sr2lnkecBlocks Γ t).Nodup := by
  unfold sr2lnkecBlocks
  refine List.nodup_flatMap.2 ⟨fun s _ => List.nodup_flatMap.2 ⟨fun g _ =>
      (List.nodup_range).map fun c c' h => by simpa using h, ?_⟩, ?_⟩
  · refine (List.nodup_range).pairwise_of_forall_ne fun g _ g' _ hne => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_range]
    rintro _ ⟨c, _, rfl⟩ ⟨c', _, h⟩
    simp only [Prod.mk.injEq] at h
    exact hne h.2.1.symm
  · refine (List.nodup_range).pairwise_of_forall_ne fun s _ s' _ hne => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_flatMap, List.mem_map, List.mem_range]
    rintro _ ⟨g, _, c, _, rfl⟩ ⟨g', _, c', _, h⟩
    simp only [Prod.mk.injEq] at h
    exact hne h.1.symm

end Cells

section Split

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent}

theorem sr2lnkec_tagIx_lt (Y : Sr2lnkdSplit Γ) (t x : ℕ) : Y.tagIx t x < Y.nTag t :=
  sr2lnkl_enc_lt (sr2lnklR_pos _ _) _

theorem sr2lnkec_famIx_lt (Y : Sr2lnkdSplit Γ) (t x : ℕ) : Y.famIx t x < Y.nFam t :=
  sr2lnkl_enc_lt (sr2lnklR_pos _ _) _

theorem sr2lnkec_bIx_lt (Y : Sr2lnkdSplit Γ) {t s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent)
    (hc : c < Γ.Kc) : Y.bIx s g c < Y.nBlk t := by
  unfold Sr2lnkdSplit.bIx Sr2lnkdSplit.nBlk
  exact sr2lnkf_mul_add_lt (sr2lnkf_mul_add_lt hs hg) hc

theorem sr2lnkec_bIx_inj (Y : Sr2lnkdSplit Γ) {s g c s' g' c' : ℕ} (hg : g < sr2lnklG ent)
    (hc : c < Γ.Kc) (hg' : g' < sr2lnklG ent) (hc' : c' < Γ.Kc)
    (h : Y.bIx s g c = Y.bIx s' g' c') : s = s' ∧ g = g' ∧ c = c' := by
  unfold Sr2lnkdSplit.bIx at h
  obtain ⟨a1, a2⟩ := sr2lnkl_divmod (x := s * sr2lnklG ent + g) hc
  obtain ⟨b1, b2⟩ := sr2lnkl_divmod (x := s' * sr2lnklG ent + g') hc'
  have e1 : s * sr2lnklG ent + g = s' * sr2lnklG ent + g' := by rw [← a1, ← b1, h]
  have e2 : c = c' := by rw [← a2, ← b2, h]
  obtain ⟨c1, c2⟩ := sr2lnkl_divmod (x := s) hg
  obtain ⟨d1, d2⟩ := sr2lnkl_divmod (x := s') hg'
  exact ⟨by rw [← c1, ← d1, e1], by rw [← c2, ← d2, e1], e2⟩

/-- The block owning a digit index (`ι` digits first, then `φ` digits). -/
def sr2lnkecOwn (Y : Sr2lnkdSplit Γ) (t i : ℕ) : ℕ :=
  if i < Y.nBlk t * Y.nTag t then i / Y.nTag t else (i - Y.nBlk t * Y.nTag t) / Y.nFam t

theorem sr2lnkec_own_iota (Y : Sr2lnkdSplit Γ) {t s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent)
    (hc : c < Γ.Kc) (x : ℕ) : sr2lnkecOwn Y t (Y.ιIx t s g c x) = Y.bIx s g c := by
  have hb := sr2lnkec_bIx_lt Y hs hg hc
  have hx := sr2lnkec_tagIx_lt Y t x
  unfold sr2lnkecOwn Sr2lnkdSplit.ιIx
  rw [if_pos (sr2lnkf_mul_add_lt hb hx)]
  exact (sr2lnkl_divmod hx).1

theorem sr2lnkec_own_phi (Y : Sr2lnkdSplit Γ) (t s g c : ℕ) (x : ℕ) : sr2lnkecOwn Y t (Y.φIx t s g c x) = Y.bIx s g c := by
  have hx := sr2lnkec_famIx_lt Y t x
  unfold sr2lnkecOwn Sr2lnkdSplit.φIx
  rw [if_neg (by omega), Nat.add_assoc, Nat.add_sub_cancel_left]
  exact (sr2lnkl_divmod hx).1

/-- The four digits of block `β` read by the pair `(x₁, x₂)`. -/
def sr2lnkecIx (Y : Sr2lnkdSplit Γ) (t : ℕ) (β : ℕ × ℕ × ℕ) (x₁ x₂ : ℕ) : List ℕ :=
  [Y.ιIx t β.1 β.2.1 β.2.2 x₁, Y.ιIx t β.1 β.2.1 β.2.2 x₂, Y.φIx t β.1 β.2.1 β.2.2 x₁,
    Y.φIx t β.1 β.2.1 β.2.2 x₂]

theorem sr2lnkec_own_ix (Y : Sr2lnkdSplit Γ) {t : ℕ} {β : ℕ × ℕ × ℕ}
    (hβ : β ∈ sr2lnkecBlocks Γ t) (x₁ x₂ : ℕ) :
    ∀ i ∈ sr2lnkecIx Y t β x₁ x₂, sr2lnkecOwn Y t i = Y.bIx β.1 β.2.1 β.2.2 := by
  obtain ⟨hs, hg, hc⟩ := (sr2lnkec_mem_blocks Γ).1 hβ
  have hc' := lt_of_lt_of_le hc (Γ.ks_le _)
  intro i hi
  simp only [sr2lnkecIx, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact sr2lnkec_own_iota Y hs hg hc' _
  · exact sr2lnkec_own_iota Y hs hg hc' _
  · exact sr2lnkec_own_phi Y _ _ _ _ _
  · exact sr2lnkec_own_phi Y _ _ _ _ _

/-- **A nested term**: weight `wt` and one cell per real block, reading the four digits of the
pair `(x₁, x₂)` with local factor `loc β`. -/
def sr2lnkecTerm (Y : Sr2lnkdSplit Γ) (t : ℕ) (wt : ℚ) (x₁ x₂ : ℕ)
    (loc : ℕ × ℕ × ℕ → List ℕ → ℚ) : Sr2lnkeTerm where
  wt := wt
  cells := (sr2lnkecBlocks Γ t).map fun β => ⟨sr2lnkecIx Y t β x₁ x₂, loc β⟩

/-- **Distinct blocks read disjoint digits.** -/
theorem sr2lnkec_term_disj (Y : Sr2lnkdSplit Γ) (t : ℕ) (wt : ℚ) (x₁ x₂ : ℕ)
    (loc : ℕ × ℕ × ℕ → List ℕ → ℚ) : (sr2lnkecTerm Y t wt x₁ x₂ loc).Disj := by
  unfold Sr2lnkeTerm.Disj sr2lnkecTerm
  simp only
  rw [List.pairwise_map]
  have hnd := sr2lnkec_blocks_nodup Γ t
  refine List.Pairwise.imp_of_mem ?_ hnd
  intro β β' hβ hβ' hne x hx hx'
  have h1 := sr2lnkec_own_ix Y hβ x₁ x₂ x hx
  have h2 := sr2lnkec_own_ix Y hβ' x₁ x₂ x hx'
  obtain ⟨_, hg, hc⟩ := (sr2lnkec_mem_blocks Γ).1 hβ
  obtain ⟨_, hg', hc'⟩ := (sr2lnkec_mem_blocks Γ).1 hβ'
  obtain ⟨e1, e2, e3⟩ := sr2lnkec_bIx_inj Y hg (lt_of_lt_of_le hc (Γ.ks_le _)) hg'
    (lt_of_lt_of_le hc' (Γ.ks_le _)) (h1.symm.trans h2)
  exact hne (Prod.ext e1 (Prod.ext e2 e3))

end Split

/-! ## Local factors: block crossings decoded from the four digits -/

/-- Fixed-word crossing of a block **within a family**: donor targets `sr2lnTgt ι₁ φ₁` not
among the receiver's `sr2lnTgt ι₂ φ₂` (digits `[ι₁, ι₂, φ₁, φ₂]`). -/
def sr2lnkecSigIn (m b f : ℕ) (d : List ℕ) : ℕ :=
  (sr2lnTgt (sr2lnkdPerm (m + b) (d.getD 0 0)) (sr2lnkdPerm (m + b + f) (d.getD 2 0)) \
    sr2lnTgt (sr2lnkdPerm (m + b) (d.getD 1 0)) (sr2lnkdPerm (m + b + f) (d.getD 3 0))).card

/-- Fixed-word crossing of a block **across families**: donor targets outside the receiving
family's envelope `sr2lnEnv φ₂`. -/
def sr2lnkecSigOut (m b f : ℕ) (d : List ℕ) : ℕ :=
  (sr2lnTgt (sr2lnkdPerm (m + b) (d.getD 0 0)) (sr2lnkdPerm (m + b + f) (d.getD 2 0)) \
    sr2lnEnv (sr2lnkdPerm (m + b + f) (d.getD 3 0))).card

/-- The local factor `θ^{σ d + o}` (`o` the omitted crossing of the block). -/
def sr2lnkecLoc (θ : ℚ) (o : ℕ) (σ : List ℕ → ℕ) (d : List ℕ) : ℚ := θ ^ (σ d + o)

theorem sr2lnkec_loc_nonneg {θ : ℚ} (hθ : 0 ≤ θ) (o : ℕ) (σ : List ℕ → ℕ) (d : List ℕ) :
    0 ≤ sr2lnkecLoc θ o σ d := pow_nonneg hθ _

/-! ## Estimator data -/

/-- A test entry: weight, donor tag word, receiver tag word, per-block local factor. -/
abbrev Sr2lnkecEntry := ℚ × ℕ × ℕ × (ℕ × ℕ × ℕ → List ℕ → ℚ)

/-- **Concrete nested estimator data**: test `i` has one term per entry. -/
def sr2lnkecData {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) (t nA D : ℕ)
    (tst : ℕ → List Sr2lnkecEntry) : Sr2lnkeData where
  nA := nA
  tst i := (tst i).map fun e => sr2lnkecTerm Y t e.1 e.2.1 e.2.2.1 e.2.2.2
  D := D

/-- **Soundness** of the concrete data: weights and local factors nonnegative, `0 < D`. -/
theorem sr2lnkec_ok {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    (t nA D : ℕ) (tst : ℕ → List Sr2lnkecEntry) (hD : 0 < D)
    (hwt : ∀ i, ∀ e ∈ tst i, 0 ≤ e.1) (hloc : ∀ i, ∀ e ∈ tst i, ∀ β v, 0 ≤ e.2.2.2 β v) :
    (sr2lnkecData Y t nA D tst).OK where
  disj i t' ht := by
    obtain ⟨e, _, rfl⟩ := List.mem_map.1 ht
    exact sr2lnkec_term_disj Y t _ _ _ _
  wt i t' ht := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
    exact hwt i e he
  loc i t' ht c hc v := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
    obtain ⟨β, _, rfl⟩ := List.mem_map.1 hc
    exact hloc i e he β v
  D_pos := hD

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
# W16(d) nested kind: soundness of the nested labelling (`ModSr2LayNestedKindTupOK`)

Nested item 3 (tuples), part 4. Prefix `sr2lnkt`.

`sr2lnkt_lab_ok`: `Sr2ltmLabOK inst π F (sr2lnktLab Γ t fp Y pIn pOut nP π)` on the nested frame
`F = sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis`. The hypotheses are:
* `Sr2lnktFSOK` (family structure);
* `nPv = PA t` (holds under `Sr2lcPre`, see `sr2lnks_nP_lt`);
* pool and slot injectivity of `π`.

Remaining, in order:
1. Instance wrapper: `lab := sr2lnktLab Γ t (Z.fp t φ) (sr2lnktYOf Z t (Z.fp t φ)) 0 (L.np-1) nP
   (castLE ∘ π)`, at Γ = `sr2lnksGeo`, Z = `sr2lnkdSplitOf`. It needs:
   * `hZ : hi g ≤ tg g ∧ yi g ≤ ch g`, i.e. `P h − P yi ≤ P k − P yi − P yf` (anchor fact);
   * `hPv` from `sr2lnks_nP_lt`;
   * `hdec` (pool/slot injectivity of the instance π).
2. Tuple fields:
   * `pop_lt` and `sig_len` (`sr2lnks_G`) are easy;
   * `sig_le` needs `|nktTgt| ≤ t·Σ ks (fT+oT)`;
   * `sizes` needs `|RS|`, `|NS|` against the child state;
   * `cand` via `sr2ltm_cand` + `sr2lvkdt_omega`.
3. Per-pair bound `M` on `|Q ∖ P|`, for `sr2lnkt_trips_len`. The per-pair donor mass is done:
   `sr2lnkt_mass_pair`, in ModSr2LayNestedKindTupCnt.

Pitfalls:
* Use `(numR := numR)` on `lab.nT`.
* Unfold lab fields with `have : lab.f x = … := rfl` plus `rw`. A `show` with holes can time
  out in whnf.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section OK

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)

/-! ## 1. Small arithmetic -/

theorem sr2lnkt_lt_mul {x n y Y : ℕ} (hx : x < n) (hy : y ≤ Y) : x + n * y < n * (Y + 1) := by
  have := Nat.mul_le_mul_left n hy
  rw [Nat.mul_succ]; omega

theorem sr2lnkt_lt_mul' {x n y Y : ℕ} (hx : x < n) (hy : y < Y) : x + n * y < n * Y := by
  have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hy)
  rw [Nat.mul_succ] at this; omega

theorem sr2lnkt_find {n : ℕ} (p : Fin n → Bool) (j : Fin n) (hj : p j = true)
    (huniq : ∀ k, p k = true → k = j) : (List.finRange n).find? p = some j := by
  cases h : (List.finRange n).find? p with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd hj (by simpa using h j (List.mem_finRange j))
  | some k => rw [huniq k (List.find?_some h)]

theorem sr2lnkt_dif_some {n r : ℕ} (v : Fin n) (hr : r = v.val) :
    (if h : r < n then some (⟨r, h⟩ : Fin n) else none) = some v := by
  subst hr; simp

theorem sr2lnkt_dif_fin {n r : ℕ} (v d : Fin n) (hr : r = v.val) :
    (if h : r < n then (⟨r, h⟩ : Fin n) else d) = v := by
  subst hr; simp

/-! ## 2. The rebuilt donor bits -/

theorem sr2lnkt_F_Q {b : Bool} {l κ : ℕ} (f : ℕ → Bool) (w nm : ℕ) {p : ℕ}
    (hp : p ∈ sr2lnktQ Γ t fp Y b κ) :
    sr2lnktF Γ t fp Y b l κ (sr2lvgPack (sr2lnktZS Γ t fp Y b l κ) f)
      (sr2lvgPack (sr2lnktRS Γ t fp Y b l κ) f + 2 ^ (sr2lnktRS Γ t fp Y b l κ).card * w) nm p =
      f p := by
  unfold sr2lnktF
  by_cases h1 : p ∈ sr2lnktRS Γ t fp Y b l κ
  · rw [if_pos h1, sr2lvl_testBit_split (sr2lvg_pack_lt _ _), if_pos (sr2lvg_rank_lt h1),
      sr2lvg_pack_testBit _ h1]
  · have h2 : p ∈ sr2lnktZS Γ t fp Y b l κ := by
      simp only [sr2lnktRS, sr2lnktZS, mem_inter, mem_sdiff] at h1 ⊢; tauto
    rw [if_neg h1, if_pos h2, sr2lvg_pack_testBit _ h2]

theorem sr2lnkt_F_src {b : Bool} {l κ : ℕ} (f : ℕ → Bool) (ρ : ℕ) {p : ℕ}
    (hp : p ∈ Γ.nktReal t \ Γ.nktTgt fp t l) :
    sr2lnktF Γ t fp Y b l κ (sr2lvgPack (sr2lnktZS Γ t fp Y b l κ) f) ρ
      (sr2lvgPack (sr2lnktNS Γ t fp Y b l κ) f) p = f p := by
  unfold sr2lnktF
  have h1 : p ∉ sr2lnktRS Γ t fp Y b l κ := by
    simp only [sr2lnktRS, mem_inter, mem_sdiff] at hp ⊢; tauto
  rw [if_neg h1]
  by_cases h2 : p ∈ sr2lnktZS Γ t fp Y b l κ
  · rw [if_pos h2, sr2lvg_pack_testBit _ h2]
  · have h3 : p ∈ sr2lnktNS Γ t fp Y b l κ := by
      simp only [sr2lnktZS, sr2lnktNS, mem_sdiff] at h2 hp ⊢; tauto
    rw [if_neg h2, if_pos h3, sr2lvg_pack_testBit _ h3]

/-! ## 3. Labels -/

/-- **The labels of an edge tuple**: each label's receiving tag is a tag word other than the
donor's, gives back the same pair `(b, κ)` and label `g`, and has its targets inside `Q`. -/
theorem sr2lnkt_label (hY : Sr2lnktFSOK Γ t fp Y) {a₁ a : ℕ} {b : Bool} {κ g : ℕ}
    (hne : Γ.tag t a ≠ Γ.tag t a₁) (hb : sr2lnktB Γ Y (Γ.tag t a₁) (Γ.tag t a) = b)
    (hκ : sr2lnktK Γ Y (Γ.tag t a₁) (Γ.tag t a) = κ) (hg : g < if b then Y.nInd else 1) :
    Γ.tag t (sr2lnktRT Γ Y b κ g) = sr2lnktRT Γ Y b κ g ∧
      sr2lnktRT Γ Y b κ g ≠ Γ.tag t a₁ ∧
      sr2lnktB Γ Y (Γ.tag t a₁) (sr2lnktRT Γ Y b κ g) = b ∧
      sr2lnktK Γ Y (Γ.tag t a₁) (sr2lnktRT Γ Y b κ g) = κ ∧
      (if b then Y.ind (sr2lnktRT Γ Y b κ g) else 0) = g ∧
      Γ.nktTgt fp t (sr2lnktRT Γ Y b κ g) ⊆ sr2lnktQ Γ t fp Y b κ := by
  rcases b with _ | _
  · have hg0 : g = 0 := by simp only [Bool.false_eq_true, ↓reduceIte] at hg; omega
    subst hg0
    unfold sr2lnktK at hκ
    rw [hb] at hκ
    simp only [Bool.false_eq_true, ↓reduceIte] at hκ
    subst hκ
    simp only [sr2lnktRT, sr2lnktQ, Bool.false_eq_true, ↓reduceIte]
    refine ⟨Γ.nkt_tag_tag t a, hne, hb, ?_, by simp, by simp⟩
    unfold sr2lnktK; rw [hb]; rfl
  · simp only [↓reduceIte] at hg
    have hfam : Y.fam (Γ.tag t a) ≠ Y.fam (Γ.tag t a₁) := by
      simpa [sr2lnktB] using hb
    unfold sr2lnktK at hκ
    rw [hb, if_pos rfl] at hκ
    subst hκ
    simp only [sr2lnktRT, sr2lnktQ, ↓reduceIte]
    refine ⟨hY.tag_mk a g hg, fun h => hfam ?_, ?_, ?_, hY.ind_mk a g hg, ?_⟩
    · rw [← h, hY.fam_mk a g hg]
    · unfold sr2lnktB; rw [hY.fam_mk a g hg]; exact hb
    · unfold sr2lnktK sr2lnktB; rw [hY.fam_mk a g hg]; simp [hfam]
    · have := hY.env_sub (Y.mkT (Y.fam (Γ.tag t a)) g)
      rwa [hY.tag_mk a g hg, hY.fam_mk a g hg] at this

/-- The label of an edge gives back its receiving tag. -/
theorem sr2lnkt_rt_eg (hY : Sr2lnktFSOK Γ t fp Y) (a₁ a : ℕ) :
    sr2lnktRT Γ Y (sr2lnktB Γ Y (Γ.tag t a₁) (Γ.tag t a)) (sr2lnktK Γ Y (Γ.tag t a₁) (Γ.tag t a))
      (if sr2lnktB Γ Y (Γ.tag t a₁) (Γ.tag t a) then Y.ind (Γ.tag t a) else 0) = Γ.tag t a := by
  unfold sr2lnktRT sr2lnktK
  cases sr2lnktB Γ Y (Γ.tag t a₁) (Γ.tag t a)
  · rfl
  · exact hY.mk_tag a

/-! ## 4. Edges of the nested frame -/

variable {numR numI numJ w nP nPv : ℕ} (inst : SrListInst numR numI numJ w)
  (π : Fin numJ → Fin nPv)

theorem sr2lnkt_rec_of_same {v₁ a₁ v a : ℕ} (hS : Γ.nktSame fp t v₁ a₁ v a) :
    Γ.nktRow fp t (Γ.tag t a) (Γ.nktBit fp t v₁ a₁) (v₁ / Γ.PV t) = v ∧
      Γ.nktPool fp t (Γ.tag t a) (Γ.nktBit fp t v₁ a₁) (a₁ / Γ.PA t) = a := by
  rw [Γ.nkt_bit_eq fp hS, hS.1, hS.2.1]
  exact ⟨Γ.nkt_row_rec fp t v a, Γ.nkt_pool_rec fp t v a⟩

/-- **An edge**: enabled donor, same physical words, distinct tags. -/
theorem sr2lnkt_edge {x : Sr2lcEdge numR numJ nPv}
    (hx : x ∈ sr2lcEdges inst π (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis)) :
    (inst.L x.1 x.2.1).Nonempty ∧
      Γ.nktSame fp t x.1.val (π x.2.1).val x.2.2.1.val x.2.2.2.val ∧
      Γ.tag t x.2.2.2.val ≠ Γ.tag t (π x.2.1).val := by
  simp only [sr2lcEdges, mem_filter, mem_univ, true_and] at hx
  obtain ⟨hL, hne, hb, hr⟩ := hx
  have hS := (sr2lnkt_key_iff Γ t fp (nP := nP) π (x.1, π x.2.1) (x.2.2.1, x.2.2.2)).1 ⟨hb, hr⟩
  refine ⟨hL, hS, fun ht => hne ?_⟩
  obtain ⟨h1, h2⟩ := sr2lnkt_rec_of_same Γ t fp hS
  rw [ht, Γ.nkt_row_rec] at h1
  rw [ht, Γ.nkt_pool_rec] at h2
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- **A new edge** from a donor at another tag word. -/
theorem sr2lnkt_new_edge {x : Sr2lcEdge numR numJ nPv}
    (hx : x ∈ sr2lcEdges inst π (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis))
    {lam : ℕ} (hlam : Γ.tag t lam = lam) (hne : lam ≠ Γ.tag t (π x.2.1).val)
    (hv : Γ.nktRow fp t lam (Γ.nktBit fp t x.1.val (π x.2.1).val) (x.1.val / Γ.PV t) < numR)
    (ha : Γ.nktPool fp t lam (Γ.nktBit fp t x.1.val (π x.2.1).val) ((π x.2.1).val / Γ.PA t) <
      nPv) :
    ((x.1, x.2.1, ⟨_, hv⟩, ⟨_, ha⟩) : Sr2lcEdge numR numJ nPv) ∈
      sr2lcEdges inst π (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) := by
  obtain ⟨hL, -, -⟩ := sr2lnkt_edge Γ t fp inst π hx
  obtain ⟨htag, hS⟩ := Γ.nkt_rec_same fp t x.1.val (π x.2.1).val lam hlam
  obtain ⟨hb, hr⟩ := (sr2lnkt_key_iff Γ t fp (nP := nP) π (x.1, π x.2.1) (⟨_, hv⟩, ⟨_, ha⟩)).2 hS
  simp only [sr2lcEdges, mem_filter, mem_univ, true_and]
  refine ⟨hL, fun h => hne ?_, hb, hr⟩
  have h2 := congrArg (fun P : Fin numR × Fin nPv => P.2.val) h
  simp only at h2
  rw [h2, htag]

/-! ## 5. Field equations -/

section Fields

variable (pIn pOut : ℕ)

theorem sr2lnkt_tr_idx (F : Sr2lcFrame numR numJ nPv) {e : Bool × ℕ × ℕ × ℕ}
    (he : e ∈ sr2lnktTrips Γ t fp Y inst π F) :
    (sr2lnktTrips Γ t fp Y inst π F).idxOf e < (sr2lnktTrips Γ t fp Y inst π F).length ∧
      sr2lnktTr Γ t fp Y inst π F ((sr2lnktTrips Γ t fp Y inst π F).idxOf e) = e := by
  have hlt := List.idxOf_lt_length_iff.2 he
  refine ⟨hlt, ?_⟩
  simp only [sr2lnktTr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
    Option.getD_some, List.getElem_idxOf]

/-- The tuple of an edge (any frame). -/
theorem sr2lnkt_etup (F : Sr2lcFrame numR numJ nPv) {x : Sr2lcEdge numR numJ nPv}
    (hx : x ∈ sr2lcEdges inst π F) :
    (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).etup x <
        (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).nT ∧
      sr2lnktTr Γ t fp Y inst π F ((sr2lnktLab Γ t fp Y inst π F pIn pOut nP).etup x) =
        sr2lnktTupOf Γ t fp Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val)
          (Γ.nktBit fp t x.1.val (π x.2.1).val) :=
  sr2lnkt_tr_idx Γ t fp Y inst π F (sr2lnkt_trip_mem Γ t fp Y inst π F hx)

end Fields

/-! ## 6. Soundness -/

/-- **The nested labelling is sound.** -/
theorem sr2lnkt_lab_ok (hY : Sr2lnktFSOK Γ t fp Y) (hPv : nPv = Γ.PA t)
    (hdec : ∀ j j' : Fin numJ, π j = π j' → j.val / nP = j'.val / nP → j = j')
    (pIn pOut : ℕ) :
    Sr2ltmLabOK inst π (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis)
      (sr2lnktLab Γ t fp Y inst π (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) pIn pOut
        nP) := by
  set F := sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis with hF
  set lab := sr2lnktLab Γ t fp Y inst π F pIn pOut nP with hlab
  -- the receiving row of the edge's own label
  have hrow : ∀ x ∈ sr2lcEdges inst π F,
      sr2lnktRow Γ t fp Y (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).1 (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.1
        (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.2.1 (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.2.2
        (lab.erow x) (lab.eg x) = x.2.2.1.val ∧
      sr2lnktRT Γ Y (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).1 (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.2.1
        (lab.eg x) = Γ.tag t x.2.2.2.val := by
    intro x hx
    obtain ⟨-, hS, hne⟩ := sr2lnkt_edge Γ t fp inst π hx
    rw [(sr2lnkt_etup Γ t fp Y inst π pIn pOut F hx).2]
    have hrt := sr2lnkt_rt_eg Γ t fp Y hY (π x.2.1).val x.2.2.2.val
    have heg : lab.eg x = if sr2lnktB Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val) then
        Y.ind (Γ.tag t x.2.2.2.val) else 0 := rfl
    have herow : lab.erow x = sr2lvgPack (sr2lnktRS Γ t fp Y
          (sr2lnktB Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val)) (Γ.tag t (π x.2.1).val)
          (sr2lnktK Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val)))
          (Γ.nktBit fp t x.1.val (π x.2.1).val) +
        2 ^ (sr2lnktRS Γ t fp Y
          (sr2lnktB Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val)) (Γ.tag t (π x.2.1).val)
          (sr2lnktK Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val))).card *
          (x.1.val / Γ.PV t) := rfl
    rw [heg]
    refine ⟨?_, hrt⟩
    have hgl : (if sr2lnktB Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val) then
        Y.ind (Γ.tag t x.2.2.2.val) else 0) <
        if sr2lnktB Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val) then Y.nInd else 1 := by
      split_ifs
      · exact hY.ind_lt _
      · exact Nat.one_pos
    have hsub := (sr2lnkt_label Γ t fp Y hY hne rfl rfl hgl).2.2.2.2.2
    rw [hrt] at hsub
    simp only [sr2lnktTupOf]
    rw [herow]
    unfold sr2lnktRow
    rw [hrt, sr2lnkt_div_split (sr2lvg_pack_lt _ _),
      Γ.nkt_row_local fp t _ (f' := Γ.nktBit fp t x.1.val (π x.2.1).val)
        (fun p hp => sr2lnkt_F_Q Γ t fp Y _ _ _ (hsub hp))]
    exact (sr2lnkt_rec_of_same Γ t fp hS).1
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · -- lt
    obtain ⟨-, -, hne⟩ := sr2lnkt_edge Γ t fp inst π hx
    obtain ⟨hlt, htr⟩ := sr2lnkt_etup Γ t fp Y inst π pIn pOut F hx
    refine ⟨hlt, ?_, ?_, ?_⟩
    · show _ < 2 ^ (sr2lnktRS Γ t fp Y (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).1 _ _).card * _
      rw [htr]
      exact sr2lnkt_lt_mul (sr2lvg_pack_lt _ _) (Nat.div_le_div_right x.1.isLt.le)
    · show _ < sr2lvgSL numJ nP * (sr2lnktAO Γ t nPv * 2 ^ (sr2lnktNS Γ t fp Y
        (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).1 _ _).card)
      rw [htr]
      exact sr2lnkt_lt_mul' (sr2lvg_slot_lt x.2.1) (sr2lnkt_lt_mul'
        (Nat.lt_succ_of_le (Nat.div_le_div_right (π x.2.1).isLt.le)) (sr2lvg_pack_lt _ _))
    · show (if _ then _ else 0) < (if (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).1 then _ else 1)
      rw [htr]
      simp only [sr2lnktTupOf]
      by_cases hb : sr2lnktB Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val) = true
      · simp [hb, hY.ind_lt]
      · simp [hb]
  · -- dec
    obtain ⟨-, hS, hne⟩ := sr2lnkt_edge Γ t fp inst π hx
    obtain ⟨-, htr⟩ := sr2lnkt_etup Γ t fp Y inst π pIn pOut F hx
    refine ⟨sr2lnkt_dif_some _ (hrow x hx).1, ?_⟩
    show (List.finRange numJ).find? _ = _
    have hSL := sr2lvg_slot_lt (nP := nP) x.2.1
    have hAO : (π x.2.1).val / Γ.PA t < sr2lnktAO Γ t nPv :=
      Nat.lt_succ_of_le (Nat.div_le_div_right (π x.2.1).isLt.le)
    have hn : lab.ename x = x.2.1.val / nP + sr2lvgSL numJ nP * ((π x.2.1).val / Γ.PA t +
        sr2lnktAO Γ t nPv * sr2lvgPack (sr2lnktNS Γ t fp Y
          (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).1 (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.1
          (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.2.1) (Γ.nktBit fp t x.1.val (π x.2.1).val)) := by
      rw [htr]; rfl
    have h1 : lab.ename x % sr2lvgSL numJ nP = x.2.1.val / nP := by
      rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hSL]
    have h2 : lab.ename x / sr2lvgSL numJ nP = (π x.2.1).val / Γ.PA t +
        sr2lnktAO Γ t nPv * sr2lvgPack (sr2lnktNS Γ t fp Y
          (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).1 (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.1
          (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.2.1) (Γ.nktBit fp t x.1.val (π x.2.1).val) := by
      rw [hn, Nat.add_mul_div_left _ _ (show 0 < sr2lvgSL numJ nP from Nat.succ_pos _), Nat.div_eq_of_lt hSL,
        zero_add]
    have h3 : lab.ename x / sr2lvgSL numJ nP % sr2lnktAO Γ t nPv = (π x.2.1).val / Γ.PA t := by
      rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hAO]
    have h4 : lab.ename x / sr2lvgSL numJ nP / sr2lnktAO Γ t nPv = sr2lvgPack (sr2lnktNS Γ t fp Y
          (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).1 (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.1
          (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.2.1) (Γ.nktBit fp t x.1.val (π x.2.1).val) := by
      rw [h2, Nat.add_mul_div_left _ _ (show 0 < sr2lnktAO Γ t nPv from Nat.succ_pos _), Nat.div_eq_of_lt hAO,
        zero_add]
    have hDP : sr2lnktDP Γ t fp Y (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).1
        (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.1 (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.2.1
        (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.2.2
        (lab.ename x / sr2lvgSL numJ nP / sr2lnktAO Γ t nPv)
        (lab.ename x / sr2lvgSL numJ nP % sr2lnktAO Γ t nPv) = (π x.2.1).val := by
      rw [h3, h4, htr]
      simp only [sr2lnktTupOf, sr2lnktDP]
      rw [Γ.nkt_pool_local fp t _ (f' := Γ.nktBit fp t x.1.val (π x.2.1).val)
        (fun p hp => sr2lnkt_F_src Γ t fp Y _ _ hp)]
      exact Γ.nkt_pool_rec fp t _ _
    refine sr2lnkt_find _ x.2.1 ?_ fun k hk => ?_
    · simp only [decide_eq_true_eq]
      exact ⟨hDP.symm, h1.symm⟩
    · simp only [decide_eq_true_eq] at hk
      exact hdec k x.2.1 (Fin.ext (hk.1.trans hDP)) (hk.2.trans h1)
  · -- rcv
    obtain ⟨-, hS, -⟩ := sr2lnkt_edge Γ t fp inst π hx
    show (if h : Γ.nktPool fp t (sr2lnktRT Γ Y (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).1
      (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.2.1 (lab.eg x)) _ _ < nPv then _ else _) = _
    rw [(hrow x hx).2]
    exact sr2lnkt_dif_fin _ _ (sr2lnkt_rec_of_same Γ t fp hS).2
  · -- cls
    show Γ.tag t x.2.2.2.val + Γ.PA t * x.2.2.1.val = (if true = true then _ else _)
    rw [if_pos rfl]
    show _ = sr2lnktRT Γ Y (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).1
      (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.2.1 (lab.eg x) + Γ.PA t * sr2lnktRow Γ t fp Y
        (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).1 (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.1
        (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.2.1 (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.2.2
        (lab.erow x) (lab.eg x)
    rw [(hrow x hx).1, (hrow x hx).2]
  · -- all
    intro g hg v hv
    obtain ⟨-, hS, hne⟩ := sr2lnkt_edge Γ t fp inst π hx
    obtain ⟨-, htr⟩ := sr2lnkt_etup Γ t fp Y inst π pIn pOut F hx
    have hg' : g < if sr2lnktB Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val) then Y.nInd
        else 1 := by
      have : lab.nLab (lab.etup x) =
          if (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).1 then Y.nInd else 1 := rfl
      rw [this, htr] at hg; exact hg
    obtain ⟨hlt, hlne, hB, hK, hG, hsub⟩ := sr2lnkt_label Γ t fp Y hY hne rfl rfl hg'
    set lam := sr2lnktRT Γ Y (sr2lnktB Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val))
      (sr2lnktK Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val)) g with hlamdef
    set f₁ := Γ.nktBit fp t x.1.val (π x.2.1).val with hf₁
    have hvrow : sr2lnktRow Γ t fp Y (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).1
        (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.1 (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.2.1
        (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.2.2 (lab.erow x) g =
        Γ.nktRow fp t lam f₁ (x.1.val / Γ.PV t) := by
      have he : lab.erow x = sr2lvgPack (sr2lnktRS Γ t fp Y
            (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).1 (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.1
            (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.2.1) f₁ +
          2 ^ (sr2lnktRS Γ t fp Y (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).1
            (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.1 (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.2.1).card *
            (x.1.val / Γ.PV t) := by rw [htr]; rfl
      rw [he, htr]
      simp only [sr2lnktTupOf, sr2lnktRow]
      rw [sr2lnkt_div_split (sr2lvg_pack_lt _ _)]
      exact Γ.nkt_row_local fp t _ (fun p hp => sr2lnkt_F_Q Γ t fp Y _ _ _ (hsub hp)) _
    have hvr : Γ.nktRow fp t lam f₁ (x.1.val / Γ.PV t) < numR := by
      have hv' := hv
      change (if h : sr2lnktRow Γ t fp Y _ _ _ _ _ _ < numR then _ else none) = _ at hv'
      rw [hvrow] at hv'
      split_ifs at hv' with h
      exact h
    have hvv : v.val = Γ.nktRow fp t lam f₁ (x.1.val / Γ.PV t) := by
      have hv' := hv
      change (if h : sr2lnktRow Γ t fp Y _ _ _ _ _ _ < numR then _ else none) = _ at hv'
      rw [hvrow, dif_pos hvr] at hv'
      exact (congrArg Fin.val (Option.some_injective _ hv')).symm
    have hpa : Γ.nktPool fp t lam f₁ ((π x.2.1).val / Γ.PA t) < nPv := by
      have h0 : (π x.2.1).val / Γ.PA t = 0 := Nat.div_eq_of_lt (hPv ▸ (π x.2.1).isLt)
      rw [h0, hPv]
      unfold Sr2lnklGeo.nktPool
      rw [Nat.mul_zero, Nat.add_zero]
      exact sr2lnkl_enc_lt (sr2lnklR_pos _ _) _
    have hrcv : lab.rcv (lab.etup x) (x.1, x.2.1) g = ⟨_, hpa⟩ := by
      show (if h : Γ.nktPool fp t (sr2lnktRT Γ Y (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).1
        (sr2lnktTr Γ t fp Y inst π F (lab.etup x)).2.2.1 g) _ _ < nPv then _ else _) = _
      rw [htr]
      exact sr2lnkt_dif_fin _ _ rfl
    have hvF : v = ⟨_, hvr⟩ := Fin.ext hvv
    rw [hrcv, hvF]
    have hnew := sr2lnkt_new_edge Γ t fp inst π hx hlt hlne hvr hpa
    obtain ⟨htag, -⟩ := Γ.nkt_rec_same fp t x.1.val (π x.2.1).val lam hlt
    refine ⟨hnew, ?_, ?_, ?_, ?_⟩
    · show (sr2lnktTrips Γ t fp Y inst π F).idxOf (sr2lnktTupOf Γ t fp Y _ (Γ.tag t
        (Γ.nktPool fp t lam f₁ ((π x.2.1).val / Γ.PA t))) _) = lab.etup x
      rw [htag]
      show _ = (sr2lnktTrips Γ t fp Y inst π F).idxOf _
      simp only [sr2lnktTupOf, hB, hK]
    · show sr2lvgPack (sr2lnktRS Γ t fp Y (sr2lnktB Γ Y _ (Γ.tag t
        (Γ.nktPool fp t lam f₁ ((π x.2.1).val / Γ.PA t)))) _ _) _ + _ = lab.erow x
      rw [htag, hB, hK]
      rfl
    · show _ + sr2lvgSL numJ nP * (_ + sr2lnktAO Γ t nPv * sr2lvgPack (sr2lnktNS Γ t fp Y
        (sr2lnktB Γ Y _ (Γ.tag t (Γ.nktPool fp t lam f₁ ((π x.2.1).val / Γ.PA t)))) _ _) _) =
        lab.ename x
      rw [htag, hB, hK]
      rfl
    · show (if sr2lnktB Γ Y _ (Γ.tag t (Γ.nktPool fp t lam f₁ ((π x.2.1).val / Γ.PA t))) then
        Y.ind (Γ.tag t (Γ.nktPool fp t lam f₁ ((π x.2.1).val / Γ.PA t))) else 0) = g
      rw [htag, hB]
      exact hG

end OK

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
# W16(d) nested kind: the instance family structure (`ModSr2LayNestedKindTupFam`)

Nested item 3 (tuples), part 5. Prefix `sr2lnkt`.

From a digit split `Z : Sr2lnkdSplit Γ` (ModSr2LayNestedKindFamDigit), with `hi ≤ tg` and
`yi ≤ ch`, the family structure `sr2lnktYOf Z t fp` consists of:
* family `Z.famIx t` (high parts `(a0 / 2^hi, a1 / 2^yi)`);
* individual `sr2lnktInd` (low parts `(a0 mod 2^hi, a1 mod 2^yi)`), with `nInd = sr2lnktNI`;
* `mkT κ i`, which joins the two parts;
* the envelope `env κ`: the targets of the family's individuals together with the full envelope
  `sr2lnktEnvF` (fixed `Φ_κ([0, fT + bW))`, omitted `ΩF_κ([0, oT + oi))`).

`sr2lnkt_yOf_ok : Sr2lnktFSOK Γ t fp (sr2lnktYOf Z t fp)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section YFam

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)

/-- Individual widths. -/
def sr2lnktWI (g q : ℕ) : ℕ := if q = 0 then Z.hi g else Z.yi g

/-- Individual radices. -/
def sr2lnktRI : ℕ → ℕ → ℕ → ℕ := sr2lnklR Γ.ks (sr2lnktWI Z)

/-- The individual index of a word. -/
def sr2lnktInd (a : ℕ) : ℕ :=
  sr2lnklEnc t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Z) fun s g c q =>
    Γ.af t a s g c q % 2 ^ sr2lnktWI Z g q

/-- Number of individuals. -/
def sr2lnktNI : ℕ := (sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Z)).prod

/-- The tag word of individual `i` of family `κ`. -/
def sr2lnktMk (κ i : ℕ) : ℕ :=
  sr2lnklEnc t (sr2lnklG ent) Γ.Kc 5 Γ.rA fun s g c q =>
    if q ≤ 1 then sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 Z.rF κ s g c q * 2 ^ sr2lnktWI Z g q +
      sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Z) i s g c q else 0

/-- Position `p` is in the **full envelope** of family `κ` (reference tag `x₀ = mkT κ 0`): a
fixed position whose preimage under `fp x₀` is among the first `fT + bW` (the image of the
individual positions under the family permutation), or an omitted position whose preimage under
the omitted permutation of `x₀` is among the first `oT + oi`. -/
def sr2lnktIsE (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (κ p : ℕ) : Bool :=
  Γ.nktRB t p &&
    (if Γ.nktK p = 0 then
      (if h : Γ.nktI p < Γ.fT (Γ.nktG p) + Γ.fS (Γ.nktG p) then
        decide (((fp (Γ.nktS p) (Γ.nktG p) (Γ.nktC p) (sr2lnktMk Z t κ 0)).symm ⟨_, h⟩).val <
          Γ.fT (Γ.nktG p) + Z.bW (Γ.nktG p))
      else false)
    else if Γ.nktK p = 1 then
      (if h : Γ.nktI p < Γ.oT (Γ.nktG p) + Γ.oS (Γ.nktG p) then
        decide (((Γ.nktPO t (sr2lnktMk Z t κ 0) (Γ.nktS p) (Γ.nktG p) (Γ.nktC p)).symm
          ⟨_, h⟩).val < Γ.oT (Γ.nktG p) + Z.oi (Γ.nktG p))
      else false)
    else false)

def sr2lnktEnvF (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (κ : ℕ) :
    Finset ℕ :=
  (range (Γ.nktNPos t)).filter fun p => sr2lnktIsE Z t fp κ p = true

/-- **The instance family structure.** The envelope is the union of the targets of the family's
individuals and the full envelope; for the two-level permutations of an instance the targets lie
in the full envelope, so `env κ = sr2lnktEnvF κ` (ModSr2LayNestedKindTupEnv). -/
def sr2lnktYOf (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) : Sr2lnktFS Γ where
  fam := Z.famIx t
  ind := sr2lnktInd Z t
  nInd := sr2lnktNI Z t
  mkT := sr2lnktMk Z t
  env κ := ((range (sr2lnktNI Z t)).biUnion fun i => Γ.nktTgt fp t (sr2lnktMk Z t κ i)) ∪
    sr2lnktEnvF Z t fp κ

variable {Z t}

theorem sr2lnkt_wA {g q : ℕ} (hZ : Z.hi g ≤ Γ.tg g ∧ Z.yi g ≤ Γ.ch g) (hq : q < 2) :
    Γ.wA g q = (if q = 0 then Γ.tg g - Z.hi g else Γ.ch g - Z.yi g) + sr2lnktWI Z g q := by
  rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
  · simp only [Sr2lnklGeo.wA, sr2lnktWI, ↓reduceIte]; omega
  · simp only [Sr2lnklGeo.wA, sr2lnktWI, one_ne_zero, ↓reduceIte]; omega

theorem sr2lnkt_rF {g c q : ℕ} (hc : c < Γ.ks g) :
    Z.rF g c q = 2 ^ (if q = 0 then Γ.tg g - Z.hi g else Γ.ch g - Z.yi g) := by
  unfold Sr2lnkdSplit.rF; rw [sr2lnklR_of_lt _ _ hc]

theorem sr2lnkt_rI {g c q : ℕ} (hc : c < Γ.ks g) : sr2lnktRI Z g c q = 2 ^ sr2lnktWI Z g q := by
  unfold sr2lnktRI; rw [sr2lnklR_of_lt _ _ hc]

/-- Family fields. -/
theorem sr2lnkt_fam_fld (hZ : ∀ g, Z.hi g ≤ Γ.tg g ∧ Z.yi g ≤ Γ.ch g) {s g c q : ℕ} (hs : s < t)
    (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (hq : q < 2) (x : ℕ) :
    sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 Z.rF (Z.famIx t x) s g c q =
      Γ.af t x s g c q / 2 ^ sr2lnktWI Z g q := by
  have hr : ∀ g c q, 0 < Z.rF g c q := sr2lnklR_pos _ _
  unfold Sr2lnkdSplit.famIx
  rw [sr2lnkl_enc_fld hr _ hs hg (lt_of_lt_of_le hc (Γ.ks_le g)) hq, sr2lnkt_rF hc]
  have hb := Γ.af_lt hs hg hc (by omega : q < 5) x
  rw [sr2lnkt_wA (hZ g) hq] at hb
  have hv : (if q = 0 then Γ.af t x s g c 0 / 2 ^ Z.hi g else Γ.af t x s g c 1 / 2 ^ Z.yi g) =
      Γ.af t x s g c q / 2 ^ sr2lnktWI Z g q := by
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> simp [sr2lnktWI]
  rw [hv]
  refine Nat.mod_eq_of_lt ?_
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  exact hb

/-- Individual fields. -/
theorem sr2lnkt_ind_fld {s g c q : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g)
    (hq : q < 2) (x : ℕ) :
    sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Z) (sr2lnktInd Z t x) s g c q =
      Γ.af t x s g c q % 2 ^ sr2lnktWI Z g q := by
  have hr : ∀ g c q, 0 < sr2lnktRI Z g c q := sr2lnklR_pos _ _
  unfold sr2lnktInd
  rw [sr2lnkl_enc_fld hr _ hs hg (lt_of_lt_of_le hc (Γ.ks_le g)) hq, sr2lnkt_rI hc, Nat.mod_mod]

/-- Fields of a joined tag word. -/
theorem sr2lnkt_mk_af (hZ : ∀ g, Z.hi g ≤ Γ.tg g ∧ Z.yi g ≤ Γ.ch g) {s g c q : ℕ} (hs : s < t)
    (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (hq : q < 5) (κ i : ℕ) :
    Γ.af t (sr2lnktMk Z t κ i) s g c q =
      if q ≤ 1 then sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 Z.rF κ s g c q * 2 ^ sr2lnktWI Z g q +
        sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Z) i s g c q else 0 := by
  have hr : ∀ g c q, 0 < Γ.rA g c q := sr2lnklR_pos _ _
  have hcK := lt_of_lt_of_le hc (Γ.ks_le g)
  show sr2lnklFld t (sr2lnklG ent) Γ.Kc 5 Γ.rA _ s g c q = _
  unfold sr2lnktMk
  rw [sr2lnkl_enc_fld hr _ hs hg hcK hq, Γ.rA_eq hc]
  split_ifs with h1
  · refine Nat.mod_eq_of_lt ?_
    have hrF : ∀ g c q, 0 < Z.rF g c q := sr2lnklR_pos _ _
    have hrI : ∀ g c q, 0 < sr2lnktRI Z g c q := sr2lnklR_pos _ _
    have hF := sr2lnkl_fld_lt hrF hs hg hcK (by omega : q < 2) κ
    have hI := sr2lnkl_fld_lt hrI hs hg hcK (by omega : q < 2) i
    rw [sr2lnkt_rF hc] at hF
    rw [sr2lnkt_rI hc] at hI
    rw [sr2lnkt_wA (hZ g) (by omega), pow_add]
    calc _ < sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 Z.rF κ s g c q * 2 ^ sr2lnktWI Z g q +
          2 ^ sr2lnktWI Z g q := by omega
      _ = (sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 Z.rF κ s g c q + 1) * 2 ^ sr2lnktWI Z g q := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hF
  · exact Nat.zero_mod _

/-- **The instance family structure is sound.** -/
theorem sr2lnkt_yOf_ok (hZ : ∀ g, Z.hi g ≤ Γ.tg g ∧ Z.yi g ≤ Γ.ch g)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) :
    Sr2lnktFSOK Γ t fp (sr2lnktYOf Z t fp) := by
  have hrA : ∀ g c q, 0 < Γ.rA g c q := sr2lnklR_pos _ _
  have hrF : ∀ g c q, 0 < Z.rF g c q := sr2lnklR_pos _ _
  have hrI : ∀ g c q, 0 < sr2lnktRI Z g c q := sr2lnklR_pos _ _
  -- the tag fields above `1` vanish
  have htag2 : ∀ a, ∀ s < t, ∀ g < sr2lnklG ent, ∀ c < Γ.Kc, ∀ q < 5, ¬ q ≤ 1 →
      Γ.af t (Γ.tag t a) s g c q = 0 := by
    intro a s hs g hg c hc q hq h1
    show sr2lnklFld t (sr2lnklG ent) Γ.Kc 5 Γ.rA (Γ.tag t a) s g c q = 0
    unfold Sr2lnklGeo.tag
    rw [sr2lnkl_enc_fld hrA _ hs hg hc hq, if_neg h1, Nat.zero_mod]
  have hmk_lt : ∀ κ i, sr2lnktMk Z t κ i < Γ.PA t := fun κ i => sr2lnkl_enc_lt hrA _
  have hdiv : ∀ x y, x < Γ.PA t → y < Γ.PA t →
      x / (sr2lnklBs t (sr2lnklG ent) Γ.Kc 5 Γ.rA).prod =
        y / (sr2lnklBs t (sr2lnklG ent) Γ.Kc 5 Γ.rA).prod := fun x y hx hy => by
    rw [Nat.div_eq_of_lt (show x < (sr2lnklBs t (sr2lnklG ent) Γ.Kc 5 Γ.rA).prod from hx),
      Nat.div_eq_of_lt (show y < (sr2lnklBs t (sr2lnklG ent) Γ.Kc 5 Γ.rA).prod from hy)]
  have htag_mk : ∀ κ i, Γ.tag t (sr2lnktMk Z t κ i) = sr2lnktMk Z t κ i := by
    intro κ i
    refine sr2lnkl_eq hrA (hdiv _ _ (Γ.tag_lt t _) (hmk_lt κ i))
      fun s hs g hg c hcK q hq h1 => ?_
    have hc := sr2lnklR_ne_one h1
    show Γ.af t _ s g c q = Γ.af t _ s g c q
    by_cases hq1 : q ≤ 1
    · exact Γ.nkt_af_tag hs hg hcK hq1 _
    · rw [htag2 _ s hs g hg c hcK q hq hq1, sr2lnkt_mk_af hZ hs hg hc hq, if_neg hq1]
  have hfam_lt : ∀ x, Z.famIx t x < (sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Z.rF).prod :=
    fun x => sr2lnkl_enc_lt hrF _
  -- division of a joined field
  have hsplit : ∀ κ i, ∀ s < t, ∀ g < sr2lnklG ent, ∀ c < Γ.ks g, ∀ q < 2,
      Γ.af t (sr2lnktMk Z t κ i) s g c q / 2 ^ sr2lnktWI Z g q =
        sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 Z.rF κ s g c q ∧
      Γ.af t (sr2lnktMk Z t κ i) s g c q % 2 ^ sr2lnktWI Z g q =
        sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Z) i s g c q := by
    intro κ i s hs g hg c hc q hq
    have hI := sr2lnkl_fld_lt hrI hs hg (lt_of_lt_of_le hc (Γ.ks_le g)) hq i
    rw [sr2lnkt_rI hc] at hI
    rw [sr2lnkt_mk_af hZ hs hg hc (by omega), if_pos (by omega)]
    constructor
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hI, zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hI]
  refine ⟨fun a => ?_, fun a => (sr2lnkl_enc_lt hrI _ : sr2lnktInd Z t _ < sr2lnktNI Z t),
    fun a i _ => htag_mk _ i,
    fun a i hi => ?_, fun a i hi => ?_, fun a => ?_⟩
  · -- mk_tag
    show sr2lnktMk Z t (Z.famIx t (Γ.tag t a)) (sr2lnktInd Z t (Γ.tag t a)) = Γ.tag t a
    refine sr2lnkl_eq hrA (hdiv _ _ (hmk_lt _ _) (Γ.tag_lt t _))
      fun s hs g hg c hcK q hq h1 => ?_
    have hc := sr2lnklR_ne_one h1
    show Γ.af t _ s g c q = Γ.af t _ s g c q
    rw [sr2lnkt_mk_af hZ hs hg hc hq]
    split_ifs with hq1
    · rw [sr2lnkt_fam_fld hZ hs hg hc (by omega), sr2lnkt_ind_fld hs hg hc (by omega),
        Nat.div_add_mod']
    · rw [htag2 _ s hs g hg c hcK q hq hq1]
  · -- fam_mk
    show Z.famIx t (sr2lnktMk Z t (Z.famIx t (Γ.tag t a)) i) = Z.famIx t (Γ.tag t a)
    refine sr2lnkl_eq hrF (by rw [Nat.div_eq_of_lt (hfam_lt _), Nat.div_eq_of_lt (hfam_lt _)])
      fun s hs g hg c hcK q hq h1 => ?_
    have hc := sr2lnklR_ne_one h1
    rw [sr2lnkt_fam_fld hZ hs hg hc hq, (hsplit _ i s hs g hg c hc q hq).1]
  · -- ind_mk
    show sr2lnktInd Z t (sr2lnktMk Z t (Z.famIx t (Γ.tag t a)) i) = i
    refine sr2lnkl_eq hrI (by rw [Nat.div_eq_of_lt (show sr2lnktInd Z t _ <
      (sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Z)).prod from sr2lnkl_enc_lt hrI _),
      Nat.div_eq_of_lt
      (show i < (sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Z)).prod from hi)])
      fun s hs g hg c hcK q hq h1 => ?_
    have hc := sr2lnklR_ne_one h1
    rw [sr2lnkt_ind_fld hs hg hc hq, (hsplit _ i s hs g hg c hc q hq).2]
  · -- env_sub
    intro p hp
    refine mem_union_left _ <| mem_biUnion.2 ⟨sr2lnktInd Z t (Γ.tag t a),
      mem_range.2 (sr2lnkl_enc_lt hrI _ : sr2lnktInd Z t _ < sr2lnktNI Z t), ?_⟩
    have hmk : sr2lnktMk Z t (Z.famIx t (Γ.tag t a)) (sr2lnktInd Z t (Γ.tag t a)) = Γ.tag t a := by
      refine sr2lnkl_eq hrA (hdiv _ _ (hmk_lt _ _) (Γ.tag_lt t _))
        fun s hs g hg c hcK q hq h1 => ?_
      have hc := sr2lnklR_ne_one h1
      show Γ.af t _ s g c q = Γ.af t _ s g c q
      rw [sr2lnkt_mk_af hZ hs hg hc hq]
      split_ifs with hq1
      · rw [sr2lnkt_fam_fld hZ hs hg hc (by omega), sr2lnkt_ind_fld hs hg hc (by omega),
          Nat.div_add_mod']
      · rw [htag2 _ s hs g hg c hcK q hq hq1]
    show p ∈ Γ.nktTgt fp t (sr2lnktMk Z t (Z.famIx t (Γ.tag t a)) (sr2lnktInd Z t (Γ.tag t a)))
    rw [hmk]; exact hp

end YFam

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
# W16(d) nested kind: the bridge from tuple crossings to cells (`ModSr2LayNestedKindBridge`)

Prefix `sr2lnkbr`.

Bridge lemmas:
* `sr2lnkbrPart Γ s g c k A`: the positions of `A` in word kind `k` of block `(s, g, c)`.
* `sr2lnkbr_part_tgtF` / `_tgtO`: the fixed / omitted part of `nktTgt fp t λ` at a real block is
  the image under `nktPos s g c k` of `sr2lnkbrTf (fp λ)` / `sr2lnkbrTf (nktPO λ)`.
* `sr2lnkbr_tgt_cast`, `sr2lnkbr_tf_fp`: for `fp = cast(P_φ) * cast(ext P_ι)` that set is the
  cast of `sr2lnTgt P_ι P_φ`.
* **`sr2lnkbr_fix_in`**: the fixed part of `nktTgt x₁ ∖ nktTgt x₂` at `β` has card
  `sr2lnkecSigIn (fT g) (bW g) (fW g)` of the four digits `sr2lnkecIx Y t β x₁ x₂`.
* **`sr2lnkbr_fix_out`**: `sr2lnkecSigOut … ≤` the fixed part of `nktTgt x₁ ∖ Q` if every fixed
  position of `Q` is a target of a word in `x₂`'s family.
* `sr2lnkbr_part1_tgt`: the omitted part does not depend on `fp`.
* `sr2lnkbr_group_card`, `sr2lnkbr_card_groups`: group counts split into block parts.
* `sr2lnkbr_tgt_card`: `|nktTgt fp t λ| = sr2lnkbrPc Γ t = Σ_{real blocks} (fT + oT)`.
-/

set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Finset

section Cast

theorem sr2lnkbr_ext_castAdd {m b f : ℕ} (ι : Equiv.Perm (Fin (m + b))) (z : Fin (m + b)) :
    sr2lnkdExt (q := f) ι (Fin.castAdd f z) = Fin.castAdd f (ι z) := by
  simp [sr2lnkdExt, Equiv.permCongr_apply]

theorem sr2lnkbr_ext_natAdd {m b f : ℕ} (ι : Equiv.Perm (Fin (m + b))) (z : Fin f) :
    sr2lnkdExt (q := f) ι (Fin.natAdd (m + b) z) = Fin.natAdd (m + b) z := by
  simp [sr2lnkdExt, Equiv.permCongr_apply]

theorem sr2lnkbr_ext_symm_castAdd {m b f : ℕ} (ι : Equiv.Perm (Fin (m + b))) (z : Fin (m + b)) :
    (sr2lnkdExt (q := f) ι).symm (Fin.castAdd f z) = Fin.castAdd f (ι.symm z) := by
  rw [Equiv.symm_apply_eq, sr2lnkbr_ext_castAdd, Equiv.apply_symm_apply]

theorem sr2lnkbr_ext_symm_natAdd {m b f : ℕ} (ι : Equiv.Perm (Fin (m + b))) (z : Fin f) :
    (sr2lnkdExt (q := f) ι).symm (Fin.natAdd (m + b) z) = Fin.natAdd (m + b) z := by
  rw [Equiv.symm_apply_eq, sr2lnkbr_ext_natAdd]

/-- Membership in `sr2lnTgt` through the inverse permutations. -/
theorem sr2lnkbr_mem_tgt {m b f : ℕ} (ι : Equiv.Perm (Fin (m + b)))
    (φ : Equiv.Perm (Fin (m + b + f))) (x : Fin (m + b + f)) :
    x ∈ sr2lnTgt ι φ ↔ ((sr2lnkdExt (q := f) ι).symm (φ.symm x)).val < m := by
  unfold sr2lnTgt
  rw [Finset.mem_map_equiv]
  generalize φ.symm x = y
  refine Fin.addCases (fun z => ?_) (fun z => ?_) y
  · rw [sr2lnkbr_ext_symm_castAdd]
    simp only [Fin.coe_castAdd, mem_map, Fin.castAddEmb_apply, Equiv.coe_toEmbedding,
      sr2lnT0, mem_univ, true_and]
    constructor
    · rintro ⟨w, ⟨v, ⟨a, rfl⟩, rfl⟩, hw⟩
      have := Fin.castAdd_injective _ _ hw
      subst this
      simp
    · intro h
      refine ⟨z, ⟨ι.symm z, ⟨⟨(ι.symm z).val, h⟩, Fin.ext rfl⟩, by simp⟩, rfl⟩
  · rw [sr2lnkbr_ext_symm_natAdd]
    simp only [Fin.coe_natAdd, mem_map, Fin.castAddEmb_apply, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨w, -, hw⟩
      have := congrArg Fin.val hw
      simp at this; omega
    · intro h; omega

theorem sr2lnkbr_cast_apply {p q : ℕ} (h : p = q) (σ : Equiv.Perm (Fin p)) (x : Fin p) :
    sr2lnkdCast h σ (finCongr h x) = finCongr h (σ x) := by
  subst h; simp [sr2lnkdCast]

theorem sr2lnkbr_cast_symm_apply {p q : ℕ} (h : p = q) (σ : Equiv.Perm (Fin p)) (x : Fin p) :
    (sr2lnkdCast h σ).symm (finCongr h x) = finCongr h (σ.symm x) := by
  rw [Equiv.symm_apply_eq, sr2lnkbr_cast_apply, Equiv.apply_symm_apply]

/-- The target set of the cast nested permutation is the cast of `sr2lnTgt`. -/
theorem sr2lnkbr_tgt_cast {m b f n : ℕ} (h : m + b + f = n) (ι : Equiv.Perm (Fin (m + b)))
    (φ : Equiv.Perm (Fin (m + b + f))) :
    (univ.filter fun i : Fin n =>
        ((sr2lnkdCast h φ * sr2lnkdCast h (sr2lnkdExt (q := f) ι)).symm i).val < m) =
      (sr2lnTgt ι φ).map (finCongr h).toEmbedding := by
  ext i
  obtain ⟨x, rfl⟩ := (finCongr h).surjective i
  rw [mem_filter, Finset.mem_map_equiv, Equiv.symm_apply_apply, sr2lnkbr_mem_tgt]
  rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, sr2lnkbr_cast_symm_apply,
    sr2lnkbr_cast_symm_apply]
  simp only [mem_univ, true_and, finCongr_apply, Fin.coe_cast]

end Cast

section Part

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent)

/-- The positions of `A` in word kind `k` of block `(s, g, c)`. -/
def sr2lnkbrPart (s g c k : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.filter fun p => Γ.nktS p = s ∧ Γ.nktG p = g ∧ Γ.nktC p = c ∧ Γ.nktK p = k

theorem sr2lnkbr_pos_eq (p : ℕ) :
    Γ.nktPos (Γ.nktS p) (Γ.nktG p) (Γ.nktC p) (Γ.nktK p) (Γ.nktI p) = p := by
  unfold Sr2lnklGeo.nktPos Sr2lnklGeo.nktS Sr2lnklGeo.nktG Sr2lnklGeo.nktC Sr2lnklGeo.nktK
    Sr2lnklGeo.nktI
  rw [Nat.div_add_mod', Nat.div_add_mod', Nat.div_add_mod', Nat.div_add_mod']

theorem sr2lnkbr_part_sdiff (s g c k : ℕ) (A B : Finset ℕ) :
    sr2lnkbrPart Γ s g c k (A \ B) = sr2lnkbrPart Γ s g c k A \ sr2lnkbrPart Γ s g c k B := by
  ext p; simp only [sr2lnkbrPart, mem_filter, mem_sdiff]; tauto

theorem sr2lnkbr_pos_inj (s g c k : ℕ) : Function.Injective fun i : ℕ => Γ.nktPos s g c k i := by
  intro i j h; simp only [Sr2lnklGeo.nktPos] at h; omega

/-- The target positions of a fixed word, as a subset of its slots. -/
def sr2lnkbrTf {n m : ℕ} (e : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => (e.symm i).val < m

/-- **The fixed part of a target set** at a real block. -/
theorem sr2lnkbr_part_tgtF (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {t s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (lam : ℕ) :
    sr2lnkbrPart Γ s g c 0 (Γ.nktTgt fp t lam) =
      (sr2lnkbrTf (m := Γ.fT g) (fp s g c lam)).image fun i => Γ.nktPos s g c 0 i.val := by
  ext p
  simp only [sr2lnkbrPart, sr2lnkbrTf, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨hp, rfl, rfl, rfl, hk⟩
    simp only [Sr2lnklGeo.nktTgt, mem_filter, Sr2lnklGeo.nktIsT, hk, ↓reduceIte,
      Bool.and_eq_true] at hp
    obtain ⟨-, -, hp⟩ := hp
    split_ifs at hp with h
    · refine ⟨⟨Γ.nktI p, h⟩, by simpa using hp, ?_⟩
      have := sr2lnkbr_pos_eq Γ p
      rw [hk] at this
      exact this
  · rintro ⟨i, hi, rfl⟩
    have hmem := Γ.nkt_pos_mem_tgtF fp hs hg hc lam ((fp s g c lam).symm i) hi
    rw [Equiv.apply_symm_apply] at hmem
    have hw := Γ.nkt_wd_lt hg 0
    simp only [Sr2lnklGeo.nktWd, ↓reduceIte] at hw
    obtain ⟨d1, d2, d3, d4, d5⟩ := Γ.nkt_pos_dec (s := s) hg
      (lt_of_lt_of_le hc (Γ.ks_le g)) (by norm_num : 0 < 3) (lt_trans i.isLt hw)
    exact ⟨hmem, d5, d4, d3, d2⟩

/-- **Fixed crossings** of two target sets at a real block. -/
theorem sr2lnkbr_fix_card (fp fp' : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {t s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (lam lam' : ℕ) :
    (sr2lnkbrPart Γ s g c 0 (Γ.nktTgt fp t lam \ Γ.nktTgt fp' t lam')).card =
      (sr2lnkbrTf (m := Γ.fT g) (fp s g c lam) \ sr2lnkbrTf (m := Γ.fT g) (fp' s g c lam')).card := by
  rw [sr2lnkbr_part_sdiff, sr2lnkbr_part_tgtF Γ fp hs hg hc, sr2lnkbr_part_tgtF Γ fp' hs hg hc,
    ← image_sdiff _ _ (fun i j h => Fin.ext (sr2lnkbr_pos_inj Γ s g c 0 h)),
    card_image_of_injective _ (fun i j h => Fin.ext (sr2lnkbr_pos_inj Γ s g c 0 h))]

/-- **Fixed crossings against a covered set**: if the fixed part of `Q` lies in the image of
`E`, the fixed part of `nktTgt λ ∖ Q` has at least `|Tf ∖ E|` positions. -/
theorem sr2lnkbr_fix_card_ge (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {t s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (lam : ℕ)
    (Q : Finset ℕ) (E : Finset (Fin (Γ.fT g + Γ.fS g)))
    (hQ : sr2lnkbrPart Γ s g c 0 Q ⊆ E.image fun i => Γ.nktPos s g c 0 i.val) :
    (sr2lnkbrTf (m := Γ.fT g) (fp s g c lam) \ E).card ≤
      (sr2lnkbrPart Γ s g c 0 (Γ.nktTgt fp t lam \ Q)).card := by
  rw [sr2lnkbr_part_sdiff, sr2lnkbr_part_tgtF Γ fp hs hg hc]
  have hinj : Function.Injective fun i : Fin (Γ.fT g + Γ.fS g) => Γ.nktPos s g c 0 i.val :=
    fun i j h => Fin.ext (sr2lnkbr_pos_inj Γ s g c 0 h)
  calc (sr2lnkbrTf (m := Γ.fT g) (fp s g c lam) \ E).card
      = ((sr2lnkbrTf (m := Γ.fT g) (fp s g c lam) \ E).image
          fun i => Γ.nktPos s g c 0 i.val).card := (card_image_of_injective _ hinj).symm
    _ ≤ _ := by
      refine card_le_card ?_
      rw [image_sdiff _ _ hinj]
      exact sdiff_subset_sdiff le_rfl hQ

end Part

section Digits

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent}

/-- The fixed target slots of the digit permutation are the cast of `sr2lnTgt` of the decoded
digits. -/
theorem sr2lnkbr_tf_fp (Y : Sr2lnkdSplit Γ) {t rad : ℕ} (φ : Fin (Y.nd t) → Fin rad)
    (s g c x : ℕ) :
    sr2lnkbrTf (m := Γ.fT g) (Y.fp t φ s g c x) =
      (sr2lnTgt (sr2lnkdPerm (Γ.fT g + Y.bW g) (sr2lnkeDig φ (Y.ιIx t s g c x)))
        (sr2lnkdPerm (Γ.fT g + Y.bW g + Y.fW g) (sr2lnkeDig φ (Y.φIx t s g c x)))).map
        (finCongr (by rw [Y.hS g, Nat.add_assoc])).toEmbedding := by
  unfold sr2lnkbrTf Sr2lnkdSplit.fp
  exact sr2lnkbr_tgt_cast _ _ _

/-- **Inside bridge**: the fixed part of `nktTgt x₁ ∖ nktTgt x₂` at a real block has the card
`sr2lnkecSigIn` of the four digits of the block. -/
theorem sr2lnkbr_fix_in (Y : Sr2lnkdSplit Γ) {t rad : ℕ} (φ : Fin (Y.nd t) → Fin rad)
    {s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (x₁ x₂ : ℕ) :
    (sr2lnkbrPart Γ s g c 0 (Γ.nktTgt (Y.fp t φ) t x₁ \ Γ.nktTgt (Y.fp t φ) t x₂)).card =
      sr2lnkecSigIn (Γ.fT g) (Y.bW g) (Y.fW g)
        ((sr2lnkecIx Y t (s, g, c) x₁ x₂).map (sr2lnkeDig φ)) := by
  rw [sr2lnkbr_fix_card Γ _ _ hs hg hc, sr2lnkbr_tf_fp, sr2lnkbr_tf_fp, ← Finset.map_sdiff, card_map]
  rfl


end Digits

section Omit

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent)

/-- The omitted part of a target set does not depend on the digit permutations. -/
theorem sr2lnkbr_part1_tgt (fp fp' : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    (t lam s g c : ℕ) :
    sr2lnkbrPart Γ s g c 1 (Γ.nktTgt fp t lam) = sr2lnkbrPart Γ s g c 1 (Γ.nktTgt fp' t lam) := by
  ext p
  simp only [sr2lnkbrPart, mem_filter]
  constructor <;> rintro ⟨h1, h3, h4, h5, h6⟩ <;> refine ⟨?_, h3, h4, h5, h6⟩ <;>
    simpa [Sr2lnklGeo.nktTgt, Sr2lnklGeo.nktIsT, h6] using h1

theorem sr2lnkbr_part_biUnion (s g c k : ℕ) (I : Finset ℕ) (A : ℕ → Finset ℕ) :
    sr2lnkbrPart Γ s g c k (I.biUnion A) = I.biUnion fun i => sr2lnkbrPart Γ s g c k (A i) := by
  unfold sr2lnkbrPart; exact filter_biUnion _ _ _

/-- A target position is real and of word kind `0` or `1`. -/
theorem sr2lnkbr_tgt_pos (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {t lam p : ℕ} (hp : p ∈ Γ.nktTgt fp t lam) :
    (Γ.nktS p < t ∧ Γ.nktG p < sr2lnklG ent ∧ Γ.nktC p < Γ.ks (Γ.nktG p)) ∧
      (Γ.nktK p = 0 ∨ Γ.nktK p = 1) := by
  simp only [Sr2lnklGeo.nktTgt, Sr2lnklGeo.nktIsT, mem_filter, Bool.and_eq_true] at hp
  obtain ⟨-, hrb, h⟩ := hp
  refine ⟨(Γ.nkt_rb_iff t p).1 hrb, ?_⟩
  split_ifs at h with h0 h1 <;> simp_all

/-- **Per-group crossings split into block parts**: the positions of group `j` of a subset of a
target set are the fixed and omitted parts of the real blocks `(s, j, c)`. -/
theorem sr2lnkbr_group_card {t : ℕ} (A : Finset ℕ) (hA : ∀ p ∈ A,
      (Γ.nktS p < t ∧ Γ.nktG p < sr2lnklG ent ∧ Γ.nktC p < Γ.ks (Γ.nktG p)) ∧
        (Γ.nktK p = 0 ∨ Γ.nktK p = 1)) (j : ℕ) :
    (A.filter fun p => Γ.nktG p = j).card =
      ∑ s ∈ range t, ∑ c ∈ range (Γ.ks j),
        ((sr2lnkbrPart Γ s j c 0 A).card + (sr2lnkbrPart Γ s j c 1 A).card) := by
  have H : ∀ p ∈ A.filter (fun p => Γ.nktG p = j),
      (Γ.nktS p, Γ.nktC p, Γ.nktK p) ∈ range t ×ˢ (range (Γ.ks j) ×ˢ range 2) := by
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨⟨h1, -, h3⟩, h4⟩ := hA p hp.1
    rw [hp.2] at h3
    simp only [mem_product, mem_range]
    exact ⟨h1, h3, by omega⟩
  rw [card_eq_sum_card_fiberwise H, sum_product]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_range_succ, sum_range_one]
  congr 1 <;> (congr 1; ext p; simp only [sr2lnkbrPart, mem_filter, Prod.mk.injEq]; tauto)

/-- A set of real positions splits by group. -/
theorem sr2lnkbr_card_groups (A : Finset ℕ) (hA : ∀ p ∈ A, Γ.nktG p < sr2lnklG ent) :
    A.card = ∑ j ∈ range (sr2lnklG ent), (A.filter fun p => Γ.nktG p = j).card :=
  card_eq_sum_card_fiberwise fun p hp => mem_range.2 (hA p hp)

theorem sr2lnkbr_tf_card {n m : ℕ} (hm : m ≤ n) (e : Equiv.Perm (Fin n)) :
    (sr2lnkbrTf (m := m) e).card = m := by
  have : sr2lnkbrTf (m := m) e = (univ.filter fun i : Fin n => i.val < m).map e.toEmbedding := by
    ext i; simp [sr2lnkbrTf, Finset.mem_map_equiv]
  rw [this, card_map]
  rw [show (univ.filter fun i : Fin n => i.val < m) = (range m).attachFin
    (fun x hx => lt_of_lt_of_le (mem_range.1 hx) hm) from by ext i; simp]
  simp

/-- **The omitted part of a target set** at a real block. -/
theorem sr2lnkbr_part_tgtO (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {t s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (lam : ℕ) :
    sr2lnkbrPart Γ s g c 1 (Γ.nktTgt fp t lam) =
      (sr2lnkbrTf (m := Γ.oT g) (Γ.nktPO t lam s g c)).image
        fun i => Γ.nktPos s g c 1 i.val := by
  ext p
  simp only [sr2lnkbrPart, sr2lnkbrTf, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨hp, rfl, rfl, rfl, hk⟩
    simp only [Sr2lnklGeo.nktTgt, mem_filter, Sr2lnklGeo.nktIsT, hk, one_ne_zero, ↓reduceIte,
      Bool.and_eq_true] at hp
    obtain ⟨-, -, hp⟩ := hp
    split_ifs at hp with h
    · refine ⟨⟨Γ.nktI p, h⟩, by simpa using hp, ?_⟩
      have := sr2lnkbr_pos_eq Γ p
      rw [hk] at this
      exact this
  · rintro ⟨i, hi, rfl⟩
    have hmem := Γ.nkt_pos_mem_tgtO fp hs hg hc lam ((Γ.nktPO t lam s g c).symm i) hi
    rw [Equiv.apply_symm_apply] at hmem
    have hw := Γ.nkt_wd_lt hg 1
    simp only [Sr2lnklGeo.nktWd, one_ne_zero, ↓reduceIte] at hw
    obtain ⟨d1, d2, d3, d4, d5⟩ := Γ.nkt_pos_dec (s := s) hg
      (lt_of_lt_of_le hc (Γ.ks_le g)) (by norm_num : 1 < 3) (lt_trans i.isLt hw)
    exact ⟨hmem, d5, d4, d3, d2⟩

/-- The number of target positions of a tag word: `Σ_{real blocks} (fT + oT)`. -/
def sr2lnkbrPc (t : ℕ) : ℕ :=
  ∑ j ∈ range (sr2lnklG ent), ∑ s ∈ range t, ∑ c ∈ range (Γ.ks j), (Γ.fT j + Γ.oT j)

/-- **Every target set has `sr2lnkbrPc` positions.** -/
theorem sr2lnkbr_tgt_card (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    (t lam : ℕ) : (Γ.nktTgt fp t lam).card = sr2lnkbrPc Γ t := by
  have hpos := fun p (hp : p ∈ Γ.nktTgt fp t lam) => sr2lnkbr_tgt_pos Γ fp hp
  rw [sr2lnkbr_card_groups Γ _ fun p hp => (hpos p hp).1.2.1]
  unfold sr2lnkbrPc
  refine sum_congr rfl fun j hj => ?_
  rw [sr2lnkbr_group_card Γ _ hpos j]
  refine sum_congr rfl fun s hs => sum_congr rfl fun c hc => ?_
  have hs' := mem_range.1 hs; have hj' := mem_range.1 hj; have hc' := mem_range.1 hc
  rw [sr2lnkbr_part_tgtF Γ fp hs' hj' hc', sr2lnkbr_part_tgtO Γ fp hs' hj' hc',
    card_image_of_injective _ (fun i j h => Fin.ext (sr2lnkbr_pos_inj Γ s _ c 0 h)),
    card_image_of_injective _ (fun i j h => Fin.ext (sr2lnkbr_pos_inj Γ s _ c 1 h)),
    sr2lnkbr_tf_card (by omega), sr2lnkbr_tf_card (by omega)]

end Omit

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
# W16(d) nested kind: the analytic moment bound of one tuple (`ModSr2LayNestedKindLinkMom`)

Prefix `sr2lnkm`.

For a tuple `c` of population `p` with crossings `σ = c.sig` and the child at `σ = []`,
`c0 = sr2stChild S L N es [] p false` (rates `R0, A0, B0`):
* `sr2lnkm_child`: the child at `σ` has `R = R0 − Σσ/ℓ`, `A = A0`, `B = B0` (`ℓ = max 1 log₂N`);
* `sr2lnkm_exch_le`: `N^{−u σ/ℓ} ≤ 2^{−u σ}` (`N ≥ 2`, `u ≥ 0`);
* `sr2lnkm_usig_le`: `N^{−usig} ≤ Π_j θ_j^{σ_j}` for `θ_j ≥ 2^{−u_j}`, `u_j ≥ 0`;
* **`sr2lnkm_moment_le`**: the moment of a multi-receiver system `sr2ltmTups … lab` is at most the
  sum over `τ < lab.nT` of population `p` of the right side of `sr2lnkm_term_le`.
* **`sr2lnkm_term_le`**: `ω_c N^{−usig} ≤ N^{A0+B0} (N^{R0} 2^{−Σσ} + cR + lMass N^{−B0}) Π_j θ_j^{σ_j}`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- **The child at `σ`** differs from the child at `[]` only in `R`. -/
theorem sr2lnkm_child (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es σs : List ℕ) (p : ℕ) :
    (sr2stChild S L N es σs p false).R =
        (sr2stChild S L N es [] p false).R - srExchRate N σs.sum ∧
      (sr2stChild S L N es σs p false).A = (sr2stChild S L N es [] p false).A ∧
      (sr2stChild S L N es σs p false).B = (sr2stChild S L N es [] p false).B := by
  simp only [sr2stChild, Sr2Lists.child, Bool.false_eq_true, ↓reduceIte, List.sum_nil,
    srExchRate, Nat.cast_zero, zero_div, add_zero]
  refine ⟨by ring, ?_, ?_⟩ <;> simp

theorem sr2lnkm_log2_pos {N : ℕ} (hN : 2 ≤ N) : 1 ≤ Nat.log2 N := by
  rw [Nat.log2_eq_log_two]; exact Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)

/-- `N^{−u σ/ℓ} ≤ 2^{−u σ}`. -/
theorem sr2lnkm_exch_le {N : ℕ} (hN : 2 ≤ N) {u : ℚ} (hu : 0 ≤ u) (σ : ℕ) :
    (N : ℝ) ^ (-((u * srExchRate N σ : ℚ) : ℝ)) ≤ (2 : ℝ) ^ (-((u : ℝ) * σ)) := by
  have hl := sr2lnkm_log2_pos hN
  have hmax : (max 1 (Nat.log2 N) : ℚ) = (Nat.log2 N : ℚ) := by
    rw [max_eq_right]; exact_mod_cast hl
  have hlpos : (0 : ℝ) < Nat.log2 N := by exact_mod_cast hl
  have hpow : ((2 : ℝ) ^ Nat.log2 N) ≤ N := by
    exact_mod_cast Nat.log2_self_le (by omega)
  have he : ((u * srExchRate N σ : ℚ) : ℝ) = (u : ℝ) * σ / Nat.log2 N := by
    unfold srExchRate; rw [hmax]; push_cast; ring
  rw [he]
  have hx : 0 ≤ (u : ℝ) * σ / Nat.log2 N := by
    have : (0 : ℝ) ≤ u := by exact_mod_cast hu
    positivity
  calc (N : ℝ) ^ (-((u : ℝ) * σ / Nat.log2 N))
      ≤ ((2 : ℝ) ^ Nat.log2 N) ^ (-((u : ℝ) * σ / Nat.log2 N)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hpow (by linarith)
    _ = (2 : ℝ) ^ (-((u : ℝ) * σ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1; field_simp

/-- `N^{−usig} ≤ Π_j θ_j^{σ_j}`. -/
theorem sr2lnkm_usig_le (L : Sr2LaySpec) {N : ℕ} (hN : 2 ≤ N) (p α : ℕ) (σs : List ℕ)
    (θ : Fin L.nb → ℝ) (hu : ∀ j, 0 ≤ (L.alt j p α).u)
    (hθ : ∀ j, (2 : ℝ) ^ (-((L.alt j p α).u : ℝ)) ≤ θ j) :
    (N : ℝ) ^ (-((L.usig N p α σs : ℚ) : ℝ)) ≤ ∏ j, θ j ^ σs.getD j 0 := by
  unfold Sr2LaySpec.usig
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [Rat.cast_sum, ← sum_neg_distrib, Real.rpow_sum_of_pos hN0]
  refine prod_le_prod (fun j _ => by positivity) fun j _ => ?_
  refine (sr2lnkm_exch_le hN (hu j) _).trans ?_
  have h2 : (2 : ℝ) ^ (-((L.alt j p α).u : ℝ) * (σs.getD j 0 : ℝ)) =
      ((2 : ℝ) ^ (-((L.alt j p α).u : ℝ))) ^ σs.getD j 0 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [neg_mul_eq_neg_mul, h2]
  exact pow_le_pow_left₀ (by positivity) (hθ j) _

/-- **The moment term of one tuple.** -/
theorem sr2lnkm_term_le (S : Sr2NodeSpec) (L : Sr2LaySpec) {N : ℕ} (hN : 2 ≤ N) (es : List ℕ)
    {numR numJ w nP : ℕ} (c : Sr2Tup numR numJ w nP) (α : ℕ) (θ : Fin L.nb → ℝ)
    (hu : ∀ j, 0 ≤ (L.alt j c.pop α).u)
    (hθ : ∀ j, (2 : ℝ) ^ (-((L.alt j c.pop α).u : ℝ)) ≤ θ j) :
    sr2stOmega N (sr2stChild S L N es c.sig c.pop false) c *
        (N : ℝ) ^ (-((L.usig N c.pop α c.sig : ℚ) : ℝ)) ≤
      (N : ℝ) ^ ((((sr2stChild S L N es [] c.pop false).A +
          (sr2stChild S L N es [] c.pop false).B : ℚ)) : ℝ) *
        ((N : ℝ) ^ (((sr2stChild S L N es [] c.pop false).R : ℚ) : ℝ) *
            (2 : ℝ) ^ (-(c.sig.sum : ℝ)) + c.cR +
          c.lMass * (N : ℝ) ^ (-(((sr2stChild S L N es [] c.pop false).B : ℚ) : ℝ))) *
        ∏ j, θ j ^ c.sig.getD j 0 := by
  obtain ⟨hR, hA, hB⟩ := sr2lnkm_child S L N es c.sig c.pop
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hθ0 : ∀ j, 0 ≤ θ j := fun j => le_trans (by positivity) (hθ j)
  have hus := sr2lnkm_usig_le L hN c.pop α c.sig θ hu hθ
  have hRle : (N : ℝ) ^ (((sr2stChild S L N es c.sig c.pop false).R : ℚ) : ℝ) ≤
      (N : ℝ) ^ (((sr2stChild S L N es [] c.pop false).R : ℚ) : ℝ) *
        (2 : ℝ) ^ (-(c.sig.sum : ℝ)) := by
    rw [hR, Rat.cast_sub, sub_eq_add_neg, Real.rpow_add hN0]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := sr2lnkm_exch_le hN (u := 1) zero_le_one c.sig.sum
    simpa using this
  unfold sr2stOmega
  rw [hA, hB, Real.rpow_neg hN0.le]
  rw [Real.rpow_neg hN0.le] at hus
  have hpos : 0 ≤ (N : ℝ) ^ ((((sr2stChild S L N es [] c.pop false).A +
      (sr2stChild S L N es [] c.pop false).B : ℚ)) : ℝ) := by positivity
  calc ((N : ℝ) ^ (((sr2stChild S L N es c.sig c.pop false).R : ℚ) : ℝ) + c.cR +
          c.lMass / (N : ℝ) ^ (((sr2stChild S L N es [] c.pop false).B : ℚ) : ℝ)) *
        (N : ℝ) ^ ((((sr2stChild S L N es [] c.pop false).A +
          (sr2stChild S L N es [] c.pop false).B : ℚ)) : ℝ) *
        ((N : ℝ) ^ ((L.usig N c.pop α c.sig : ℚ) : ℝ))⁻¹
      ≤ ((N : ℝ) ^ (((sr2stChild S L N es [] c.pop false).R : ℚ) : ℝ) *
            (2 : ℝ) ^ (-(c.sig.sum : ℝ)) + c.cR +
          c.lMass * ((N : ℝ) ^ (((sr2stChild S L N es [] c.pop false).B : ℚ) : ℝ))⁻¹) *
        (N : ℝ) ^ ((((sr2stChild S L N es [] c.pop false).A +
          (sr2stChild S L N es [] c.pop false).B : ℚ)) : ℝ) *
        ∏ j, θ j ^ c.sig.getD j 0 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hpos) hus (by positivity)
          (mul_nonneg (by positivity) hpos)
        rw [div_eq_mul_inv]
        linarith
    _ = _ := by rw [Real.rpow_neg hN0.le]; ring

/-- The right side of `sr2lnkm_term_le` for crossings `σ`, row count `cR`, mass `m`. -/
noncomputable def sr2lnkmBd (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (p : ℕ)
    (θ : Fin L.nb → ℝ) (σ : List ℕ) (cR m : ℕ) : ℝ :=
  (N : ℝ) ^ ((((sr2stChild S L N es [] p false).A + (sr2stChild S L N es [] p false).B : ℚ)) : ℝ) *
    ((N : ℝ) ^ (((sr2stChild S L N es [] p false).R : ℚ) : ℝ) * (2 : ℝ) ^ (-(σ.sum : ℝ)) + cR +
      m * (N : ℝ) ^ (-(((sr2stChild S L N es [] p false).B : ℚ) : ℝ))) *
    ∏ j, θ j ^ σ.getD j 0

/-- **The moment of a multi-receiver system**, tuple by tuple. -/
theorem sr2lnkm_moment_le (S : Sr2NodeSpec) (L : Sr2LaySpec) {N : ℕ} (hN : 2 ≤ N)
    (es : List ℕ) {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w)
    (ξ : ℕ → ZMod (2 ^ w)) (lab : Sr2ltmLab numR numJ nPv) (nP p α : ℕ) (θ : Fin L.nb → ℝ)
    (hu : ∀ j, 0 ≤ (L.alt j p α).u) (hθ : ∀ j, (2 : ℝ) ^ (-((L.alt j p α).u : ℝ)) ≤ θ j) :
    sr2lcMoment S L N es (sr2ltmTups inst π F rd ξ lab nP) p α ≤
      (((List.range lab.nT).filter fun τ => lab.pop τ = p).map fun τ =>
        sr2lnkmBd S L N es p θ (lab.sig τ) (lab.cR τ)
          (sr2ltmTup inst π F rd ξ lab nP τ).lMass).sum := by
  unfold sr2lcMoment sr2ltmTups
  rw [List.filter_map, List.map_map]
  refine List.sum_le_sum fun τ hτ => ?_
  have hp : lab.pop τ = p := by
    have := (List.mem_filter.1 hτ).2; exact of_decide_eq_true this
  have h := sr2lnkm_term_le S L hN es (sr2ltmTup inst π F rd ξ lab nP τ) α θ
    (by simpa [sr2ltmTup, hp] using hu) (by simpa [sr2ltmTup, hp] using hθ)
  simp only [Function.comp, sr2lnkmBd]
  simpa [sr2ltmTup, hp] using h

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
# W16(d) nested kind: block means of the concrete cells (`ModSr2LayNestedKindLinkBlk`)

Prefix `sr2lnklb`.

* `sr2lnklb_perm_sum`: **Lehmer uniformity**. If `n! ∣ rad`, a uniform digit `d < rad` decodes
  (`sr2lnkdPerm n d`) to a uniform permutation: `Σ_d F (P d) = (rad / n!) Σ_σ F σ`.
* `sr2lnklb_coord_le`: a sum over all digit vectors is at most `card · M` if, for every value of
  the other digits, the sum over one digit is at most `rad · M`.
* `sr2lnklb_cm_eq`: the cell mean at the empty prefix is the plain mean of `c.ev`.
* **`sr2lnklb_in_cm_le`** (inside cell `[i₁, i₂, i₃, i₃]`, receiver digit `i₂` distinct from
  `i₁`, `i₃`) and **`sr2lnklb_out_cm_le`** (outside cell `[i₁, i₂, i₃, i₄]`, receiver family
  digit `i₄` distinct from `i₁`, `i₃`): the cell mean is at most `θ^o · M` whenever, for every
  donor `(ι₁, φ₁)`, the receiver-permutation sum of `θ^{σ}` is at most `n! · M`.
  The bound `M` comes from `sr2ln_inside_mean_le` / `sr2ln_outside_mean_le`: `sr2lnklb_in_M`,
  `sr2lnklb_out_M` (any rational `M ≥ (1+ε)^m (n+1) 2^{−Bχ}`, for `θ ≤ (1+ε) 2^{−u}`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Lehmer uniformity -/

theorem sr2lnklb_sum_mod (k : ℕ) (G : ℕ → ℚ) :
    ∀ q : ℕ, ∑ x ∈ range (k * q), G (x % k) = q * ∑ x ∈ range k, G x
  | 0 => by simp
  | q + 1 => by
    rw [Nat.mul_succ, sum_range_add, sr2lnklb_sum_mod k G q]
    have : ∑ x ∈ range k, G ((k * q + x) % k) = ∑ x ∈ range k, G x :=
      sum_congr rfl fun x hx => by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 hx)]
    rw [this]; push_cast; ring

theorem sr2lnklb_perm_range (n : ℕ) (F : Equiv.Perm (Fin n) → ℚ) :
    ∑ x ∈ range n.factorial, F (sr2lnkdPerm n x) = ∑ σ, F σ := by
  have hsurj : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin n))),
      ∃ a, ∃ (_ : a ∈ range n.factorial), sr2lnkdPerm n a = σ := fun σ _ => by
    obtain ⟨x, hx, h⟩ := sr2lnkdPerm_surj n σ
    exact ⟨x, mem_range.2 hx, h⟩
  have hcard : (range n.factorial).card ≤ (univ : Finset (Equiv.Perm (Fin n))).card := by
    simp [Fintype.card_perm]
  exact sum_bij (fun x _ => sr2lnkdPerm n x) (fun _ _ => mem_univ _)
    (inj_on_of_surj_on_of_card_le (fun x _ => sr2lnkdPerm n x) (fun _ _ => mem_univ _)
      hsurj hcard) hsurj (fun _ _ => rfl)

/-- **Lehmer uniformity**: a uniform digit decodes to a uniform permutation. -/
theorem sr2lnklb_perm_sum {n rad : ℕ} (hdvd : n.factorial ∣ rad) (F : Equiv.Perm (Fin n) → ℚ) :
    ∑ d : Fin rad, F (sr2lnkdPerm n d.val) = ((rad / n.factorial : ℕ) : ℚ) * ∑ σ, F σ := by
  obtain ⟨q, hq⟩ := hdvd
  rw [Fin.sum_univ_eq_sum_range (fun x => F (sr2lnkdPerm n x)), hq,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos n)]
  have h1 : ∑ x ∈ range (n.factorial * q), F (sr2lnkdPerm n x) =
      ∑ x ∈ range (n.factorial * q), F (sr2lnkdPerm n (x % n.factorial)) :=
    sum_congr rfl fun x _ => by rw [sr2lnkdPerm_mod]
  rw [h1, sr2lnklb_sum_mod n.factorial (fun x => F (sr2lnkdPerm n x)) q, sr2lnklb_perm_range]

/-- Lehmer uniformity, mean form: the digit sum is `rad` times the permutation mean. -/
theorem sr2lnklb_perm_sum_le {n rad : ℕ} (hdvd : n.factorial ∣ rad) (F : Equiv.Perm (Fin n) → ℚ)
    {M : ℚ} (hM : ∑ σ, F σ ≤ n.factorial * M) :
    ∑ d : Fin rad, F (sr2lnkdPerm n d.val) ≤ rad * M := by
  rw [sr2lnklb_perm_sum hdvd]
  obtain ⟨q, rfl⟩ := hdvd
  rw [Nat.mul_div_cancel_left _ (Nat.factorial_pos n)]
  have hq : (0 : ℚ) ≤ q := Nat.cast_nonneg _
  calc (q : ℚ) * ∑ σ, F σ ≤ q * (n.factorial * M) := mul_le_mul_of_nonneg_left hM hq
    _ = ((n.factorial * q : ℕ) : ℚ) * M := by push_cast; ring

/-! ## 2. One coordinate -/

/-- Sum over all digit vectors, one digit at a time. -/
theorem sr2lnklb_coord_le {nd rad : ℕ} (i : Fin nd) (G : (Fin nd → Fin rad) → ℚ) {M : ℚ}
    (h : ∀ ψ : {j // j ≠ i} → Fin rad,
      ∑ d : Fin rad, G ((Equiv.piSplitAt i (fun _ => Fin rad)).symm (d, ψ)) ≤ rad * M) :
    ∑ φ, G φ ≤ (Fintype.card (Fin nd → Fin rad) : ℚ) * M := by
  set e := Equiv.piSplitAt i (fun _ : Fin nd => Fin rad)
  have h1 : ∑ φ, G φ = ∑ x : Fin rad × ({j // j ≠ i} → Fin rad), G (e.symm x) :=
    (Equiv.sum_comp e.symm G).symm
  rw [h1, Fintype.sum_prod_type, sum_comm]
  have hc : Fintype.card (Fin nd → Fin rad) =
      rad * Fintype.card ({j // j ≠ i} → Fin rad) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
  calc ∑ ψ : {j // j ≠ i} → Fin rad, ∑ d : Fin rad, G (e.symm (d, ψ))
      ≤ ∑ _ψ : {j // j ≠ i} → Fin rad, (rad : ℚ) * M := sum_le_sum fun ψ _ => h ψ
    _ = (Fintype.card (Fin nd → Fin rad) : ℚ) * M := by
        rw [sum_const, nsmul_eq_mul, hc, card_univ]; push_cast; ring

theorem sr2lnklb_split_at {nd rad : ℕ} (i : Fin nd) (d : Fin rad) (ψ : {j // j ≠ i} → Fin rad) :
    (Equiv.piSplitAt i (fun _ => Fin rad)).symm (d, ψ) i = d := by
  simp [Equiv.piSplitAt_symm_apply]

theorem sr2lnklb_split_ne {nd rad : ℕ} {i j : Fin nd} (d : Fin rad)
    (ψ : {j // j ≠ i} → Fin rad) (hj : j ≠ i) :
    (Equiv.piSplitAt i (fun _ => Fin rad)).symm (d, ψ) j = ψ ⟨j, hj⟩ := by
  simp [Equiv.piSplitAt_symm_apply, hj]

/-! ## 3. Cell means at the empty prefix -/

theorem sr2lnklb_cm_eq {nd rad : ℕ} (hrad : 0 < rad) (c : Sr2lnkeCell) :
    c.cm nd rad [] =
      (∑ φ : Fin nd → Fin rad, c.ev φ) / (Fintype.card (Fin nd → Fin rad) : ℚ) := by
  rw [← sr2lnke_cell_mean hrad (fun _ h => absurd h List.not_mem_nil)]
  have hb : Fintype.piFinset (sr2lnkeBox rad [] (nd := nd)) = univ := by
    ext φ; simp [sr2lnkeBox]
  unfold sr2lnkeAvg
  rw [hb, card_univ]

/-- Mean bound from a one-coordinate bound. -/
theorem sr2lnklb_cm_le {nd rad : ℕ} (hrad : 0 < rad) (c : Sr2lnkeCell) (i : Fin nd) {M : ℚ}
    (h : ∀ ψ : {j // j ≠ i} → Fin rad,
      ∑ d : Fin rad, c.ev ((Equiv.piSplitAt i (fun _ => Fin rad)).symm (d, ψ)) ≤ rad * M) :
    c.cm nd rad [] ≤ M := by
  rw [sr2lnklb_cm_eq hrad]
  have hpos : (0 : ℚ) < Fintype.card (Fin nd → Fin rad) := by
    have : Nonempty (Fin nd → Fin rad) := ⟨fun _ => ⟨0, hrad⟩⟩
    exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hpos, mul_comm]
  exact sr2lnklb_coord_le i _ h

/-! ## 4. Inside and outside cells -/

theorem sr2lnklb_dig {nd rad : ℕ} (φ : Fin nd → Fin rad) {i : ℕ} (hi : i < nd) :
    sr2lnkeDig φ i = (φ ⟨i, hi⟩).val := by
  simp [sr2lnkeDig, hi]

/-- **Inside cell mean.** Cell `[i₁, i₂, i₃, i₃]` (donor individual, receiver individual, common
family digit), local factor `θ^{σ_in + o}`. If for every donor `(ι₁, φ)` the receiver sum
`Σ_{ι₂} θ^{|Tgt ι₁ φ ∖ Tgt ι₂ φ|}` is at most `(m+b)! · M`, the cell mean is at most `θ^o M`. -/
theorem sr2lnklb_in_cm_le {nd rad m b f : ℕ} (hrad : 0 < rad) (hdvd : (m + b).factorial ∣ rad)
    {θ : ℚ} (hθ : 0 ≤ θ) (o : ℕ) {i₁ i₂ i₃ : ℕ} (h₁ : i₁ < nd) (h₂ : i₂ < nd) (h₃ : i₃ < nd)
    (h21 : i₂ ≠ i₁) (h23 : i₂ ≠ i₃) {M : ℚ}
    (hM : ∀ (ι₁ : Equiv.Perm (Fin (m + b))) (φ : Equiv.Perm (Fin (m + b + f))),
      ∑ ι₂, θ ^ (sr2lnTgt ι₁ φ \ sr2lnTgt ι₂ φ).card ≤ (m + b).factorial * M) :
    (⟨[i₁, i₂, i₃, i₃], sr2lnkecLoc θ o (sr2lnkecSigIn m b f)⟩ : Sr2lnkeCell).cm nd rad [] ≤
      θ ^ o * M := by
  refine sr2lnklb_cm_le hrad _ ⟨i₂, h₂⟩ fun ψ => ?_
  have n1 : (⟨i₁, h₁⟩ : Fin nd) ≠ ⟨i₂, h₂⟩ := fun h => h21 (congrArg Fin.val h).symm
  have n3 : (⟨i₃, h₃⟩ : Fin nd) ≠ ⟨i₂, h₂⟩ := fun h => h23 (congrArg Fin.val h).symm
  set ι₁ := sr2lnkdPerm (m + b) (ψ ⟨⟨i₁, h₁⟩, n1⟩).val
  set φ := sr2lnkdPerm (m + b + f) (ψ ⟨⟨i₃, h₃⟩, n3⟩).val
  have hev : ∀ d : Fin rad, Sr2lnkeCell.ev (⟨[i₁, i₂, i₃, i₃], sr2lnkecLoc θ o
      (sr2lnkecSigIn m b f)⟩ : Sr2lnkeCell) ((Equiv.piSplitAt ⟨i₂, h₂⟩ (fun _ => Fin rad)).symm (d, ψ)) =
      θ ^ o * (fun ι₂ => θ ^ (sr2lnTgt ι₁ φ \ sr2lnTgt ι₂ φ).card) (sr2lnkdPerm (m + b) d.val) := by
    intro d
    simp only [Sr2lnkeCell.ev, List.map_cons, List.map_nil, sr2lnklb_dig _ h₁, sr2lnklb_dig _ h₂,
      sr2lnklb_dig _ h₃, sr2lnklb_split_at, sr2lnklb_split_ne _ _ n1,
      sr2lnklb_split_ne _ _ n3, sr2lnkecLoc, sr2lnkecSigIn, List.getD_cons_zero,
      List.getD_cons_succ]
    rw [pow_add, mul_comm]
  simp only [hev]
  rw [← mul_sum]
  have h := sr2lnklb_perm_sum_le (rad := rad) hdvd _ (hM ι₁ φ)
  calc θ ^ o * ∑ d : Fin rad, _ ≤ θ ^ o * (rad * M) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg hθ _)
    _ = rad * (θ ^ o * M) := by ring

/-- **Outside cell mean.** Cell `[i₁, i₂, i₃, i₄]` (donor individual, receiver individual, donor
family, receiver family digit), local factor `θ^{σ_out + o}`. If for every donor `(ι₁, φ₁)` the
receiver sum `Σ_{φ₂} θ^{|Tgt ι₁ φ₁ ∖ Env φ₂|}` is at most `(m+b+f)! · M`, the cell mean is at
most `θ^o M`. -/
theorem sr2lnklb_out_cm_le {nd rad m b f : ℕ} (hrad : 0 < rad)
    (hdvd : (m + b + f).factorial ∣ rad) {θ : ℚ} (hθ : 0 ≤ θ) (o : ℕ) {i₁ i₂ i₃ i₄ : ℕ}
    (h₁ : i₁ < nd) (h₂ : i₂ < nd) (h₃ : i₃ < nd) (h₄ : i₄ < nd)
    (h41 : i₄ ≠ i₁) (h43 : i₄ ≠ i₃) {M : ℚ}
    (hM : ∀ (ι₁ : Equiv.Perm (Fin (m + b))) (φ₁ : Equiv.Perm (Fin (m + b + f))),
      ∑ φ₂, θ ^ (sr2lnTgt ι₁ φ₁ \ sr2lnEnv φ₂).card ≤ (m + b + f).factorial * M) :
    (⟨[i₁, i₂, i₃, i₄], sr2lnkecLoc θ o (sr2lnkecSigOut m b f)⟩ : Sr2lnkeCell).cm nd rad [] ≤
      θ ^ o * M := by
  refine sr2lnklb_cm_le hrad _ ⟨i₄, h₄⟩ fun ψ => ?_
  have n1 : (⟨i₁, h₁⟩ : Fin nd) ≠ ⟨i₄, h₄⟩ := fun h => h41 (congrArg Fin.val h).symm
  have n3 : (⟨i₃, h₃⟩ : Fin nd) ≠ ⟨i₄, h₄⟩ := fun h => h43 (congrArg Fin.val h).symm
  set ι₁ := sr2lnkdPerm (m + b) (ψ ⟨⟨i₁, h₁⟩, n1⟩).val
  set φ₁ := sr2lnkdPerm (m + b + f) (ψ ⟨⟨i₃, h₃⟩, n3⟩).val
  have hev : ∀ d : Fin rad, Sr2lnkeCell.ev (⟨[i₁, i₂, i₃, i₄], sr2lnkecLoc θ o
      (sr2lnkecSigOut m b f)⟩ : Sr2lnkeCell)
        ((Equiv.piSplitAt ⟨i₄, h₄⟩ (fun _ => Fin rad)).symm (d, ψ)) =
      θ ^ o * (fun φ₂ => θ ^ (sr2lnTgt ι₁ φ₁ \ sr2lnEnv φ₂).card)
        (sr2lnkdPerm (m + b + f) d.val) := by
    intro d
    simp only [Sr2lnkeCell.ev, List.map_cons, List.map_nil, sr2lnklb_dig _ h₁, sr2lnklb_dig _ h₂,
      sr2lnklb_dig _ h₃, sr2lnklb_dig _ h₄, sr2lnklb_split_at, sr2lnklb_split_ne _ _ n1,
      sr2lnklb_split_ne _ _ n3, sr2lnkecLoc, sr2lnkecSigOut, List.getD_cons_zero,
      List.getD_cons_succ]
    rw [pow_add, mul_comm]
  simp only [hev]
  rw [← mul_sum]
  have h := sr2lnklb_perm_sum_le (rad := rad) hdvd _ (hM ι₁ φ₁)
  calc θ ^ o * ∑ d : Fin rad, _ ≤ θ ^ o * (rad * M) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg hθ _)
    _ = rad * (θ ^ o * M) := by ring

/-! ## 5. The block bounds `M` from the permutation means -/

/-- A rational `θ ≤ (1+ε) 2^{−u}` to the power `k ≤ m` is at most `(1+ε)^m 2^{−u k}`. -/
theorem sr2lnklb_theta_pow {θ : ℚ} (hθ0 : 0 ≤ θ) {u : ℚ} {ε : ℝ} (hε : 0 ≤ ε)
    (hθ : (θ : ℝ) ≤ (1 + ε) * (2 : ℝ) ^ (-(u : ℝ))) {k m : ℕ} (hk : k ≤ m) :
    ((θ ^ k : ℚ) : ℝ) ≤ (1 + ε) ^ m * (2 : ℝ) ^ (-(u : ℝ) * (k : ℝ)) := by
  push_cast
  have h1 : (θ : ℝ) ^ k ≤ ((1 + ε) * (2 : ℝ) ^ (-(u : ℝ))) ^ k :=
    pow_le_pow_left₀ (by exact_mod_cast hθ0) hθ k
  have h2 : ((1 + ε) * (2 : ℝ) ^ (-(u : ℝ))) ^ k = (1 + ε) ^ k * (2 : ℝ) ^ (-(u : ℝ) * (k : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(u : ℝ))), ← Real.rpow_mul (by norm_num)]
  have h3 : (1 + ε) ^ k ≤ (1 + ε) ^ m := pow_le_pow_right₀ (by linarith) hk
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))

/-- **Inside block bound `M`** from `sr2ln_inside_mean_le`. -/
theorem sr2lnklb_in_M {mr br u : ℚ} (hm : 0 < mr) (hb : 0 < br) (hu : 0 < u)
    (hz : 0 < srChiZ mr br u 0) {B m b f : ℕ} (hB : 0 < B) (hM : (m : ℚ) = B * mr)
    (hb' : (b : ℚ) = B * br) {θ : ℚ} (hθ0 : 0 ≤ θ) {ε : ℝ} (hε : 0 ≤ ε)
    (hθ : (θ : ℝ) ≤ (1 + ε) * (2 : ℝ) ^ (-(u : ℝ))) {M : ℚ}
    (hMr : (1 + ε) ^ m * (((m + 0 + b + 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (-((B : ℝ) * (srChi mr br u 0 : ℝ)))) ≤ M)
    (ι₁ : Equiv.Perm (Fin (m + b))) (φ : Equiv.Perm (Fin (m + b + f))) :
    ∑ ι₂, θ ^ (sr2lnTgt ι₁ φ \ sr2lnTgt ι₂ φ).card ≤ (m + b).factorial * M := by
  have hmean := sr2ln_inside_mean_le hm hb hu hz hB hM hb' ι₁ φ
  have hc : (Fintype.card (Equiv.Perm (Fin (m + b))) : ℝ) = (m + b).factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [hc, div_le_iff₀ (by positivity)] at hmean
  have hk : ∀ ι₂ : Equiv.Perm (Fin (m + b)), (sr2lnTgt ι₁ φ \ sr2lnTgt ι₂ φ).card ≤ m :=
    fun ι₂ => (card_le_card sdiff_subset).trans (sr2lnTgt_card ι₁ φ).le
  have : ((∑ ι₂, θ ^ (sr2lnTgt ι₁ φ \ sr2lnTgt ι₂ φ).card : ℚ) : ℝ) ≤
      (((m + b).factorial * M : ℚ) : ℝ) := by
    push_cast
    calc ∑ ι₂ : Equiv.Perm (Fin (m + b)), (θ : ℝ) ^ (sr2lnTgt ι₁ φ \ sr2lnTgt ι₂ φ).card
        ≤ ∑ ι₂ : Equiv.Perm (Fin (m + b)), (1 + ε) ^ m *
            (2 : ℝ) ^ (-(u : ℝ) * ((sr2lnTgt ι₁ φ \ sr2lnTgt ι₂ φ).card : ℝ)) :=
          sum_le_sum fun ι₂ _ => by exact_mod_cast sr2lnklb_theta_pow hθ0 hε hθ (hk ι₂)
      _ = (1 + ε) ^ m * ∑ ι₂ : Equiv.Perm (Fin (m + b)),
            (2 : ℝ) ^ (-(u : ℝ) * ((sr2lnTgt ι₁ φ \ sr2lnTgt ι₂ φ).card : ℝ)) := by
          rw [mul_sum]
      _ ≤ (1 + ε) ^ m * ((((m + 0 + b + 1 : ℕ) : ℝ) *
            (2 : ℝ) ^ (-((B : ℝ) * (srChi mr br u 0 : ℝ)))) * ((m + b).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hmean (by positivity)
      _ ≤ ((m + b).factorial : ℝ) * M := by
          rw [← mul_assoc, mul_comm]
          exact mul_le_mul_of_nonneg_left hMr (by positivity)
  exact_mod_cast this

/-- **Outside block bound `M`** from `sr2ln_outside_mean_le`. -/
theorem sr2lnklb_out_M {mr fr br u : ℚ} (hm : 0 < mr) (hf : 0 < fr) (hb : 0 ≤ br) (hu : 0 < u)
    (hz : 0 < srChiZ mr fr u br) {B m b f : ℕ} (hB : 0 < B) (hM : (m : ℚ) = B * mr)
    (hF : (f : ℚ) = B * fr) (hb' : (b : ℚ) = B * br) {θ : ℚ} (hθ0 : 0 ≤ θ) {ε : ℝ} (hε : 0 ≤ ε)
    (hθ : (θ : ℝ) ≤ (1 + ε) * (2 : ℝ) ^ (-(u : ℝ))) {M : ℚ}
    (hMr : (1 + ε) ^ m * (((m + b + f + 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (-((B : ℝ) * (srChi mr fr u br : ℝ)))) ≤ M)
    (ι₁ : Equiv.Perm (Fin (m + b))) (φ₁ : Equiv.Perm (Fin (m + b + f))) :
    ∑ φ₂, θ ^ (sr2lnTgt ι₁ φ₁ \ sr2lnEnv φ₂).card ≤ (m + b + f).factorial * M := by
  have hmean := sr2ln_outside_mean_le hm hf hb hu hz hB hM hF hb' ι₁ φ₁
  have hc : (Fintype.card (Equiv.Perm (Fin (m + b + f))) : ℝ) = (m + b + f).factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [hc, div_le_iff₀ (by positivity)] at hmean
  have hk : ∀ φ₂ : Equiv.Perm (Fin (m + b + f)), (sr2lnTgt ι₁ φ₁ \ sr2lnEnv φ₂).card ≤ m :=
    fun φ₂ => (card_le_card sdiff_subset).trans (sr2lnTgt_card ι₁ φ₁).le
  have : ((∑ φ₂, θ ^ (sr2lnTgt ι₁ φ₁ \ sr2lnEnv φ₂).card : ℚ) : ℝ) ≤
      (((m + b + f).factorial * M : ℚ) : ℝ) := by
    push_cast
    calc ∑ φ₂ : Equiv.Perm (Fin (m + b + f)), (θ : ℝ) ^ (sr2lnTgt ι₁ φ₁ \ sr2lnEnv φ₂).card
        ≤ ∑ φ₂ : Equiv.Perm (Fin (m + b + f)), (1 + ε) ^ m *
            (2 : ℝ) ^ (-(u : ℝ) * ((sr2lnTgt ι₁ φ₁ \ sr2lnEnv φ₂).card : ℝ)) :=
          sum_le_sum fun φ₂ _ => by exact_mod_cast sr2lnklb_theta_pow hθ0 hε hθ (hk φ₂)
      _ = (1 + ε) ^ m * ∑ φ₂ : Equiv.Perm (Fin (m + b + f)),
            (2 : ℝ) ^ (-(u : ℝ) * ((sr2lnTgt ι₁ φ₁ \ sr2lnEnv φ₂).card : ℝ)) := by
          rw [mul_sum]
      _ ≤ (1 + ε) ^ m * ((((m + b + f + 1 : ℕ) : ℝ) *
            (2 : ℝ) ^ (-((B : ℝ) * (srChi mr fr u br : ℝ)))) * ((m + b + f).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hmean (by positivity)
      _ ≤ ((m + b + f).factorial : ℝ) * M := by
          rw [← mul_assoc, mul_comm]
          exact mul_le_mul_of_nonneg_left hMr (by positivity)
  exact_mod_cast this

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
# W16(d) nested kind: means of the concrete terms (`ModSr2LayNestedKindLinkTerm`)

Prefix `sr2lnklt`.

* `sr2lnklt_prod_le`: products of nonnegative factors are monotone (list form).
* `sr2lnklt_cell_cm_nonneg`: cell means of nonnegative cells are nonnegative.
* `sr2lnklt_iotaIx_lt`, `sr2lnklt_phiIx_lt`: the digit indices of a real block are `< nd`.
* **`sr2lnklt_in_cm_le`**: an inside term (same family `famIx x₁ = famIx x₂`, distinct tags
  `tagIx x₁ ≠ tagIx x₂`) with local factors `θ_β^{σ_in + o_β}` has mean
  `≤ wt · Π_β θ_β^{o_β} M_β` given the per-block permutation bounds `M_β` (`sr2lnklb_in_M`).
* **`sr2lnklt_out_cm_le`**: an outside term (`famIx x₁ ≠ famIx x₂`), with `θ_β^{σ_out + o_β}`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lnklt_prod_le {α : Type*} (f g : α → ℚ) :
    ∀ l : List α, (∀ a ∈ l, 0 ≤ f a) → (∀ a ∈ l, f a ≤ g a) →
      (l.map f).prod ≤ (l.map g).prod
  | [], _, _ => le_rfl
  | a :: l, h0, h1 => by
    simp only [List.map_cons, List.prod_cons]
    have hf : 0 ≤ (l.map f).prod :=
      List.prod_nonneg fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact h0 y (List.mem_cons_of_mem _ hy)
    have ih := sr2lnklt_prod_le f g l (fun x hx => h0 x (List.mem_cons_of_mem _ hx))
      (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
    have ha := h1 a List.mem_cons_self
    have h0a := h0 a List.mem_cons_self
    calc f a * (l.map f).prod ≤ g a * (l.map f).prod := mul_le_mul_of_nonneg_right ha hf
      _ ≤ g a * (l.map g).prod := mul_le_mul_of_nonneg_left ih (h0a.trans ha)

theorem sr2lnklt_cell_cm_nonneg {nd rad : ℕ} (hrad : 0 < rad) (c : Sr2lnkeCell)
    (hc : ∀ v, 0 ≤ c.loc v) : 0 ≤ c.cm nd rad [] := by
  rw [sr2lnklb_cm_eq hrad]
  exact div_nonneg (sum_nonneg fun φ _ => hc _) (Nat.cast_nonneg _)

section Split

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent}

theorem sr2lnklt_iotaIx_lt (Y : Sr2lnkdSplit Γ) {t : ℕ} {β : ℕ × ℕ × ℕ}
    (hβ : β ∈ sr2lnkecBlocks Γ t) (x : ℕ) : Y.ιIx t β.1 β.2.1 β.2.2 x < Y.nd t := by
  obtain ⟨hs, hg, hc⟩ := (sr2lnkec_mem_blocks Γ).1 hβ
  have hb := sr2lnkec_bIx_lt Y hs hg (lt_of_lt_of_le hc (Γ.ks_le _))
  have hx := sr2lnkec_tagIx_lt Y t x
  have h1 : Y.ιIx t β.1 β.2.1 β.2.2 x < Y.nBlk t * Y.nTag t := sr2lnkf_mul_add_lt hb hx
  unfold Sr2lnkdSplit.nd
  nlinarith [Nat.zero_le (Y.nBlk t * Y.nFam t)]

theorem sr2lnklt_iotaIx_lt_nBlk (Y : Sr2lnkdSplit Γ) {t : ℕ} {β : ℕ × ℕ × ℕ}
    (hβ : β ∈ sr2lnkecBlocks Γ t) (x : ℕ) :
    Y.ιIx t β.1 β.2.1 β.2.2 x < Y.nBlk t * Y.nTag t := by
  obtain ⟨hs, hg, hc⟩ := (sr2lnkec_mem_blocks Γ).1 hβ
  exact sr2lnkf_mul_add_lt (sr2lnkec_bIx_lt Y hs hg (lt_of_lt_of_le hc (Γ.ks_le _)))
    (sr2lnkec_tagIx_lt Y t x)

theorem sr2lnklt_phiIx_lt (Y : Sr2lnkdSplit Γ) {t : ℕ} {β : ℕ × ℕ × ℕ}
    (hβ : β ∈ sr2lnkecBlocks Γ t) (x : ℕ) : Y.φIx t β.1 β.2.1 β.2.2 x < Y.nd t := by
  obtain ⟨hs, hg, hc⟩ := (sr2lnkec_mem_blocks Γ).1 hβ
  have hb := sr2lnkec_bIx_lt Y hs hg (lt_of_lt_of_le hc (Γ.ks_le _))
  have hx := sr2lnkec_famIx_lt Y t x
  have h1 : Y.bIx β.1 β.2.1 β.2.2 * Y.nFam t + Y.famIx t x < Y.nBlk t * Y.nFam t :=
    sr2lnkf_mul_add_lt hb hx
  unfold Sr2lnkdSplit.nd Sr2lnkdSplit.φIx
  nlinarith

theorem sr2lnklt_phiIx_ge (Y : Sr2lnkdSplit Γ) (t s g c x : ℕ) :
    Y.nBlk t * Y.nTag t ≤ Y.φIx t s g c x := by
  unfold Sr2lnkdSplit.φIx; omega

theorem sr2lnklt_iotaIx_ne (Y : Sr2lnkdSplit Γ) (t s g c : ℕ) {x₁ x₂ : ℕ}
    (h : Y.tagIx t x₁ ≠ Y.tagIx t x₂) : Y.ιIx t s g c x₂ ≠ Y.ιIx t s g c x₁ := by
  unfold Sr2lnkdSplit.ιIx; omega

theorem sr2lnklt_phiIx_ne (Y : Sr2lnkdSplit Γ) (t s g c : ℕ) {x₁ x₂ : ℕ}
    (h : Y.famIx t x₁ ≠ Y.famIx t x₂) : Y.φIx t s g c x₂ ≠ Y.φIx t s g c x₁ := by
  unfold Sr2lnkdSplit.φIx; omega

theorem sr2lnklt_phiIx_eq (Y : Sr2lnkdSplit Γ) (t s g c : ℕ) {x₁ x₂ : ℕ}
    (h : Y.famIx t x₁ = Y.famIx t x₂) : Y.φIx t s g c x₂ = Y.φIx t s g c x₁ := by
  unfold Sr2lnkdSplit.φIx; omega

/-- The inside local factor of block `β = (s, g, c)`: `θ_g^{σ_in + o_β}` on the fixed word
`(fT g, bW g, fW g)`. -/
def sr2lnkltLocIn (Y : Sr2lnkdSplit Γ) (θ : ℕ → ℚ) (o : ℕ × ℕ × ℕ → ℕ) (β : ℕ × ℕ × ℕ) :
    List ℕ → ℚ :=
  sr2lnkecLoc (θ β.2.1) (o β) (sr2lnkecSigIn (Γ.fT β.2.1) (Y.bW β.2.1) (Y.fW β.2.1))

/-- The outside local factor of block `β`: `θ_g^{σ_out + o_β}`. -/
def sr2lnkltLocOut (Y : Sr2lnkdSplit Γ) (θ : ℕ → ℚ) (o : ℕ × ℕ × ℕ → ℕ) (β : ℕ × ℕ × ℕ) :
    List ℕ → ℚ :=
  sr2lnkecLoc (θ β.2.1) (o β) (sr2lnkecSigOut (Γ.fT β.2.1) (Y.bW β.2.1) (Y.fW β.2.1))

/-- **Inside term mean.** -/
theorem sr2lnklt_in_cm_le (Y : Sr2lnkdSplit Γ) {t rad : ℕ} (hrad : 0 < rad)
    (hdvd : ∀ g < sr2lnklG ent, (Γ.fT g + Y.bW g).factorial ∣ rad) {θ : ℕ → ℚ} (hθ : ∀ g, 0 ≤ θ g)
    (o : ℕ × ℕ × ℕ → ℕ) {wt : ℚ} (hwt : 0 ≤ wt) {x₁ x₂ : ℕ}
    (hfam : Y.famIx t x₁ = Y.famIx t x₂) (htag : Y.tagIx t x₁ ≠ Y.tagIx t x₂)
    (M : ℕ → ℚ)
    (hM : ∀ g < sr2lnklG ent, ∀ (ι₁ : Equiv.Perm (Fin (Γ.fT g + Y.bW g)))
      (φ : Equiv.Perm (Fin (Γ.fT g + Y.bW g + Y.fW g))),
      ∑ ι₂, θ g ^ (sr2lnTgt ι₁ φ \ sr2lnTgt ι₂ φ).card ≤ (Γ.fT g + Y.bW g).factorial * M g) :
    (sr2lnkecTerm Y t wt x₁ x₂ (sr2lnkltLocIn Y θ o)).cm (Y.nd t) rad [] ≤
      wt * ((sr2lnkecBlocks Γ t).map fun β => θ β.2.1 ^ o β * M β.2.1).prod := by
  unfold Sr2lnkeTerm.cm sr2lnkecTerm
  simp only [List.map_map]
  refine mul_le_mul_of_nonneg_left (sr2lnklt_prod_le _ _ _ (fun β _ =>
    sr2lnklt_cell_cm_nonneg hrad _ fun v => sr2lnkec_loc_nonneg (hθ _) _ _ v) fun β hβ => ?_) hwt
  simp only [Function.comp, sr2lnkecIx]
  rw [sr2lnklt_phiIx_eq Y t _ _ _ hfam]
  have hg := ((sr2lnkec_mem_blocks Γ).1 hβ).2.1
  exact sr2lnklb_in_cm_le hrad (hdvd _ hg) (hθ _) (o β) (sr2lnklt_iotaIx_lt Y hβ x₁)
    (sr2lnklt_iotaIx_lt Y hβ x₂) (sr2lnklt_phiIx_lt Y hβ x₁) (sr2lnklt_iotaIx_ne Y t _ _ _ htag)
    (fun h => by
      have := sr2lnklt_phiIx_ge Y t β.1 β.2.1 β.2.2 x₁
      have := sr2lnklt_iotaIx_lt_nBlk Y hβ x₂
      omega) (hM β.2.1 hg)

/-- **Outside term mean.** -/
theorem sr2lnklt_out_cm_le (Y : Sr2lnkdSplit Γ) {t rad : ℕ} (hrad : 0 < rad)
    (hdvd : ∀ g < sr2lnklG ent, (Γ.fT g + Y.bW g + Y.fW g).factorial ∣ rad) {θ : ℕ → ℚ} (hθ : ∀ g, 0 ≤ θ g)
    (o : ℕ × ℕ × ℕ → ℕ) {wt : ℚ} (hwt : 0 ≤ wt) {x₁ x₂ : ℕ}
    (hfam : Y.famIx t x₁ ≠ Y.famIx t x₂) (M : ℕ → ℚ)
    (hM : ∀ g < sr2lnklG ent, ∀ (ι₁ : Equiv.Perm (Fin (Γ.fT g + Y.bW g)))
      (φ₁ : Equiv.Perm (Fin (Γ.fT g + Y.bW g + Y.fW g))),
      ∑ φ₂, θ g ^ (sr2lnTgt ι₁ φ₁ \ sr2lnEnv φ₂).card ≤
        (Γ.fT g + Y.bW g + Y.fW g).factorial * M g) :
    (sr2lnkecTerm Y t wt x₁ x₂ (sr2lnkltLocOut Y θ o)).cm (Y.nd t) rad [] ≤
      wt * ((sr2lnkecBlocks Γ t).map fun β => θ β.2.1 ^ o β * M β.2.1).prod := by
  unfold Sr2lnkeTerm.cm sr2lnkecTerm
  simp only [List.map_map]
  refine mul_le_mul_of_nonneg_left (sr2lnklt_prod_le _ _ _ (fun β _ =>
    sr2lnklt_cell_cm_nonneg hrad _ fun v => sr2lnkec_loc_nonneg (hθ _) _ _ v) fun β hβ => ?_) hwt
  simp only [Function.comp, sr2lnkecIx]
  have hg := ((sr2lnkec_mem_blocks Γ).1 hβ).2.1
  exact sr2lnklb_out_cm_le hrad (hdvd _ hg) (hθ _) (o β) (sr2lnklt_iotaIx_lt Y hβ x₁)
    (sr2lnklt_iotaIx_lt Y hβ x₂) (sr2lnklt_phiIx_lt Y hβ x₁) (sr2lnklt_phiIx_lt Y hβ x₂)
    (fun h => by
      have := sr2lnklt_phiIx_ge Y t β.1 β.2.1 β.2.2 x₂
      have := sr2lnklt_iotaIx_lt_nBlk Y hβ x₁
      omega) (sr2lnklt_phiIx_ne Y t _ _ _ hfam) (hM β.2.1 hg)

end Split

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
# W16(d) nested kind: tuple count and per-pair donor mass (`ModSr2LayNestedKindTupCnt`)

Nested item 3 (tuples), part 6. Prefix `sr2lnkt`.

* `sr2lnkt_trips_len_le` (ModSr2LayNestedKindTupLab): `|trips| ≤ |edges|`.
* `sr2lnkt_trips_count`: at most `2^{|Q ∖ P|}` listed tuples per pair `(b, λ, κ)`;
  `sr2lnkt_trips_pr`: on the nested frame, every listed tuple's pair is in `sr2lnktPairs`.
* `sr2lnkt_mass_le`: the builder-level mass bound. A family of tuples `T` whose edges have
  (tuple, row, name) determined by the donor has `Σ_{τ∈T} lMass τ ≤ Σ_{D∈S} |L D|`.
* `sr2lnkt_mass_pair`: for the nested labelling, the tuples of one pair `(b, λ, κ)` (all `z`)
  have total mass at most the mass of the donors with tag `λ`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Tuple count -/

section Count

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)



/-- Every listed tuple has `z < 2^{|Q ∖ P|}` (any frame). -/
theorem sr2lnkt_trips_z_lt {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) {e : Bool × ℕ × ℕ × ℕ}
    (he : e ∈ sr2lnktTrips Γ t fp Y inst π F) :
    e.2.2.2 < 2 ^ (sr2lnktZS Γ t fp Y e.1 e.2.1 e.2.2.1).card := by
  obtain ⟨x, -, rfl⟩ := (sr2lnkt_trips_mem_iff Γ t fp Y inst π F).1 he
  exact sr2lvg_pack_lt _ _

/-- **At most `2^{|Q ∖ P|}` tuples per pair** (any frame). -/
theorem sr2lnkt_trips_count {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (k : Bool × ℕ × ℕ) :
    (sr2lnktTrips Γ t fp Y inst π F).countP (fun e => decide ((e.1, e.2.1, e.2.2.1) = k)) ≤
      2 ^ (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card := by
  set T := sr2lnktTrips Γ t fp Y inst π F
  rw [List.countP_eq_length_filter]
  set Fl := T.filter (fun e => decide ((e.1, e.2.1, e.2.2.1) = k))
  have hnd : Fl.Nodup := (sr2lnkt_trips_nodup Γ t fp Y inst π F).filter _
  have hinj : ∀ e ∈ Fl, ∀ e' ∈ Fl, e.2.2.2 = e'.2.2.2 → e = e' := by
    intro e he e' he' hz
    have h1 := of_decide_eq_true (List.mem_filter.1 he).2
    have h2 := of_decide_eq_true (List.mem_filter.1 he').2
    obtain ⟨b, l, κ, z⟩ := e
    obtain ⟨b', l', κ', z'⟩ := e'
    have h12 := h1.trans h2.symm
    simp only [Prod.mk.injEq] at h12 hz ⊢
    exact ⟨h12.1, h12.2.1, h12.2.2, hz⟩
  have hnd2 : (Fl.map fun e => e.2.2.2).Nodup := hnd.map_on hinj
  have hsub : (Fl.map fun e => e.2.2.2).toFinset ⊆ range (2 ^ (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card) := by
    intro z hz
    rw [List.mem_toFinset, List.mem_map] at hz
    obtain ⟨e, he, rfl⟩ := hz
    have hk := of_decide_eq_true (List.mem_filter.1 he).2
    have hlt := sr2lnkt_trips_z_lt Γ t fp Y inst π F (List.mem_filter.1 he).1
    rw [mem_range]
    rw [← hk]; exact hlt
  have := card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd2, List.length_map, card_range] at this
  exact this

/-- **Listed tuples come from pairs** (nested frame). -/
theorem sr2lnkt_trips_pr {numR numI numJ w nP nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) {e : Bool × ℕ × ℕ × ℕ}
    (he : e ∈ sr2lnktTrips Γ t fp Y inst π
      (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis)) :
    (e.1, e.2.1, e.2.2.1) ∈ sr2lnktPairs Γ t Y := by
  obtain ⟨x, hx, rfl⟩ := (sr2lnkt_trips_mem_iff Γ t fp Y inst π _).1 he
  obtain ⟨-, -, hne⟩ := sr2lnkt_edge Γ t fp inst π hx
  set a₁ := (π x.2.1).val
  set a := x.2.2.2.val
  show (sr2lnktB Γ Y (Γ.tag t a₁) (Γ.tag t a), Γ.tag t a₁, sr2lnktK Γ Y (Γ.tag t a₁) (Γ.tag t a)) ∈
    sr2lnktPairs Γ t Y
  unfold sr2lnktPairs sr2lnktK sr2lnktB
  by_cases hf : Y.fam (Γ.tag t a) = Y.fam (Γ.tag t a₁)
  · simp only [hf, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨_, sr2lnkt_tag_mem Γ t a₁, ?_⟩)
    refine List.mem_map.2 ⟨Γ.tag t a, ?_, rfl⟩
    simp [sr2lnkt_tag_mem Γ t a, hf, hne]
  · simp only [hf, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨_, sr2lnkt_tag_mem Γ t a₁, ?_⟩)
    refine List.mem_map.2 ⟨Y.fam (Γ.tag t a), ?_, rfl⟩
    simp only [List.mem_filter, List.mem_dedup, List.mem_map, bne_iff_ne, ne_eq]
    exact ⟨⟨_, sr2lnkt_tag_mem Γ t a, rfl⟩, hf⟩

end Count

/-! ## 2. Donor mass -/

theorem sr2lnkt_sum_fin_le {n k c : ℕ} (g : Fin n → ℕ) (h0 : ∀ i : Fin n, i.val ≠ k → g i = 0)
    (hc : ∀ i, g i ≤ c) : ∑ i, g i ≤ c := by
  by_cases hk : k < n
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun i _ hi => h0 i (fun h => hi (Fin.ext h))) (by simp)]
    exact hc _
  · rw [Finset.sum_eq_zero fun i _ => h0 i (by omega)]; exact Nat.zero_le _

theorem sr2lnkt_sum_set_le {T : Finset ℕ} {k c : ℕ} (g : ℕ → ℕ)
    (h0 : ∀ τ ∈ T, τ ≠ k → g τ = 0) (hc : ∀ τ ∈ T, g τ ≤ c) : ∑ τ ∈ T, g τ ≤ c := by
  by_cases hk : k ∈ T
  · rw [Finset.sum_eq_single k h0 (fun h => absurd hk h)]; exact hc k hk
  · rw [Finset.sum_eq_zero fun τ hτ => h0 τ hτ (fun h => hk (h ▸ hτ))]; exact Nat.zero_le _

section Mass

variable {numR numI numJ w nPv : ℕ}

/-- **Builder-level donor mass.** If every edge of a tuple in `T` has its donor in `S` and its
(tuple, row, name) given by `key` of the donor, the masses of `T` sum to at most `S`'s. -/
theorem sr2lnkt_mass_le (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (nP : ℕ) (T : Finset ℕ) (S : Finset (Fin numR × Fin numJ))
    (key : Fin numR × Fin numJ → ℕ × ℕ × ℕ)
    (hkey : ∀ x ∈ sr2lcEdges inst π F, lab.etup x ∈ T →
      (x.1, x.2.1) ∈ S ∧ (lab.etup x, lab.erow x, lab.ename x) = key (x.1, x.2.1)) :
    ∑ τ ∈ T, (sr2ltmTup inst π F rd ξ lab nP τ).lMass ≤ ∑ D ∈ S, (inst.L D.1 D.2).card := by
  simp only [sr2ltm_lMass]
  have hmem : ∀ τ ∈ T, ∀ (ρ j' : ℕ) (D : Fin numR × Fin numJ),
      D ∈ sr2ltmDon inst π F lab τ ρ j' → D ∈ S ∧ key D = (τ, ρ, j') := by
    intro τ hτ ρ j' D hD
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hD
    simp only [sr2ltmAt, mem_filter] at hx
    obtain ⟨hx, h1, h2, h3⟩ := hx
    obtain ⟨hS, hk⟩ := hkey x hx (h1 ▸ hτ)
    exact ⟨hS, by rw [← hk, h1, h2, h3]⟩
  have hrw : ∀ τ ∈ T, ∀ (ρ : Fin (lab.cR τ)) (j' : Fin (lab.cJ τ)),
      ∑ D ∈ sr2ltmDon inst π F lab τ ρ.val j'.val, (inst.L D.1 D.2).card =
        ∑ D ∈ S, if D ∈ sr2ltmDon inst π F lab τ ρ.val j'.val then (inst.L D.1 D.2).card
          else 0 := by
    intro τ hτ ρ j'
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 fun D hD => (hmem τ hτ _ _ D hD).1]
  rw [Finset.sum_congr rfl fun τ hτ => Finset.sum_congr rfl fun ρ _ =>
    Finset.sum_congr rfl fun j' _ => hrw τ hτ ρ j']
  rw [Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun ρ _ => Finset.sum_comm]
  rw [Finset.sum_congr rfl fun τ _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun D _ => ?_
  refine sr2lnkt_sum_set_le (k := (key D).1) _ (fun τ hτ hne => ?_) (fun τ hτ => ?_)
  · refine Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun j' _ => if_neg fun hD => hne ?_
    rw [(hmem τ hτ _ _ D hD).2]
  · refine sr2lnkt_sum_fin_le (k := (key D).2.1) _ (fun ρ hne => ?_) (fun ρ => ?_)
    · refine Finset.sum_eq_zero fun j' _ => if_neg fun hD => hne ?_
      rw [(hmem τ hτ _ _ D hD).2]
    · refine sr2lnkt_sum_fin_le (k := (key D).2.2) _ (fun j' hne => if_neg fun hD => hne ?_)
        (fun j' => ?_)
      · rw [(hmem τ hτ _ _ D hD).2]
      · split_ifs <;> simp

end Mass

/-! ## 3. The nested per-pair mass -/

section Pair

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
  {numR numI numJ w nP nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)

/-- **Per-pair donor mass**: the tuples of pair `(b, λ, κ)` (all `z`) carry at most the list
mass of the donors with tag `λ`, at every digit vector and every frame `F`. -/
theorem sr2lnkt_mass_pair (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w)) (pIn pOut : ℕ)
    (b : Bool) (l κ : ℕ) :
    ∑ τ ∈ (range (sr2lnktTrips Γ t fp Y inst π F).length).filter (fun τ =>
        (sr2lnktTr Γ t fp Y inst π F τ).1 = b ∧ (sr2lnktTr Γ t fp Y inst π F τ).2.1 = l ∧
          (sr2lnktTr Γ t fp Y inst π F τ).2.2.1 = κ),
      (sr2ltmTup inst π F rd ξ
        (sr2lnktLab Γ t fp Y inst π F pIn pOut nP) nP τ).lMass ≤
      ∑ D ∈ (univ : Finset (Fin numR × Fin numJ)).filter (fun D => Γ.tag t (π D.2).val = l),
        (inst.L D.1 D.2).card := by
  refine sr2lnkt_mass_le inst π F rd ξ _ nP _ _ (fun D =>
    ((sr2lnktTrips Γ t fp Y inst π F).idxOf (b, l, κ,
        sr2lvgPack (sr2lnktZS Γ t fp Y b l κ) (Γ.nktBit fp t D.1.val (π D.2).val)),
      sr2lvgPack (sr2lnktRS Γ t fp Y b l κ) (Γ.nktBit fp t D.1.val (π D.2).val) +
        2 ^ (sr2lnktRS Γ t fp Y b l κ).card * (D.1.val / Γ.PV t),
      D.2.val / nP + sr2lvgSL numJ nP * ((π D.2).val / Γ.PA t + sr2lnktAO Γ t nPv *
        sr2lvgPack (sr2lnktNS Γ t fp Y b l κ) (Γ.nktBit fp t D.1.val (π D.2).val)))) ?_
  intro x hx hT
  obtain ⟨-, htr⟩ := sr2lnkt_etup Γ t fp Y inst π pIn pOut F hx
  simp only [mem_filter, mem_range] at hT
  obtain ⟨-, h1, h2, h3⟩ := hT
  rw [htr] at h1 h2 h3
  simp only [sr2lnktTupOf] at h1 h2 h3
  refine ⟨by simp [h2], ?_⟩
  have e1 : (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).etup x = (sr2lnktTrips Γ t fp Y inst π F).idxOf
      (sr2lnktB Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val), Γ.tag t (π x.2.1).val,
        sr2lnktK Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val),
        sr2lvgPack (sr2lnktZS Γ t fp Y (sr2lnktB Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val))
          (Γ.tag t (π x.2.1).val) (sr2lnktK Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val)))
          (Γ.nktBit fp t x.1.val (π x.2.1).val)) := rfl
  have e2 : (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).erow x =
      sr2lvgPack (sr2lnktRS Γ t fp Y (sr2lnktB Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val))
        (Γ.tag t (π x.2.1).val) (sr2lnktK Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val)))
        (Γ.nktBit fp t x.1.val (π x.2.1).val) +
      2 ^ (sr2lnktRS Γ t fp Y (sr2lnktB Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val))
        (Γ.tag t (π x.2.1).val) (sr2lnktK Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val))).card *
        (x.1.val / Γ.PV t) := rfl
  have e3 : (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).ename x = x.2.1.val / nP + sr2lvgSL numJ nP *
      ((π x.2.1).val / Γ.PA t + sr2lnktAO Γ t nPv *
        sr2lvgPack (sr2lnktNS Γ t fp Y
          (sr2lnktB Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val))
          (Γ.tag t (π x.2.1).val) (sr2lnktK Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val)))
          (Γ.nktBit fp t x.1.val (π x.2.1).val)) := rfl
  rw [e1, e2, e3, h1, h3, h2]

end Pair

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(d) nested kind: the slack cap `ηmax` (`ModSr2LayNestedKindEmax`)

Prefix `sr2lnkEmax`. The nested kind's math holds only at slacks `0 < η ≤ sr2lnkEmax L =
σ δ / 16`, where `δ = sr2lnksDel L`. The crossing counts scale with the content scale
`Lr = (log₂N + 1)(1 + η/δ)`. For `child_R` and `child_G` the overshoot `(η/δ)·R` must stay
below `σ/4` (main-approved, 2026-12-22).

Also `Sr2lnkxOmOK L nc om` (main-approved): the omitted chunk permutations have the two-level
family structure `om g a = ΩF_g(a / 2^{y_i}) ∘ (ΩI_g(a) ⊕ id_{o_f})`. Within a family all tags
share the omitted envelope `ΩF([0, n_o + o_i))`.
-/

namespace APSPResearch.Modular.SharedRows

/-- The sum of the absolute block key rates `Σ_j |k_j|` (a rational). -/
def sr2lnkEmaxKs (L : Sr2LaySpec) : ℚ := ∑ j : Fin L.nb, |sr2stBlockK (L.blk j)|

theorem sr2lnkEmaxKs_nonneg (L : Sr2LaySpec) : 0 ≤ sr2lnkEmaxKs L :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- **The slack cap of the nested kind**: `σ δ / (16 (Σ_j |k_j| + 2))` (2026-12-23: the factor
`Σ|k| + 2` keeps the `η`-terms `Kk · η` of the pe time below its cost margins for every layout). -/
def sr2lnkEmax (L : Sr2LaySpec) : ℚ := sr2LSlack * sr2lnksDel L / (16 * (sr2lnkEmaxKs L + 2))

theorem sr2lnkEmax_pos {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) : 0 < sr2lnkEmax L := by
  unfold sr2lnkEmax
  have := sr2lnksDel_pos hk hL
  have := sr2LSlack_pos
  have := sr2lnkEmaxKs_nonneg L
  positivity

/-- The old cap `σ δ / 16` still bounds `η`. -/
theorem sr2lnkEmax_le (L : Sr2LaySpec) (hδ : 0 ≤ sr2lnksDel L) :
    sr2lnkEmax L ≤ sr2LSlack * sr2lnksDel L / 16 := by
  unfold sr2lnkEmax
  have h0 := sr2lnkEmaxKs_nonneg L
  have hσ := sr2LSlack_pos
  have h1 : (0 : ℚ) ≤ sr2LSlack * sr2lnksDel L := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **Structured omitted permutations**: a family permutation `ΩF g F` of the `n_o + o_i + o_f`
omitted positions, indexed by the family part `F = a / 2^{y_i}` of the chunk word `a`, after an
individual permutation `ΩI g a` of the first `n_o + o_i` positions (identity on the `o_f`
family sources). -/
def Sr2lnkxOmOK (L : Sr2LaySpec) (nc : ℕ)
    (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g))) : Prop :=
  ∃ (ΩF : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))
    (ΩI : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi))),
    ∀ g a, om g a = ΩF g (a / 2 ^ (sr2lnksPos L nc g).yi) *
      sr2lnkdCast (by unfold sr2lnksOS; rw [Nat.add_assoc])
        (sr2lnkdExt (q := (sr2lnksPos L nc g).of) (ΩI g a))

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
# W16(d) nested kind: the full outside envelope (`ModSr2LayNestedKindTupEnv`)

Nested item 3 (tuples), envelope. Prefix `sr2lnkte`.

`env κ` of `sr2lnktYOf` (ModSr2LayNestedKindTupFam) is `(∪_i Tgt(mkT κ i)) ∪ sr2lnktEnvF κ`. The
full envelope `sr2lnktEnvF κ` consists, per real block, of the `fT + bW` fixed positions
`fp x₀ ([0, fT + bW))` and the `oT + oi` omitted positions `PO x₀ ([0, oT + oi))` of the
reference tag `x₀ = mkT κ 0`.

* `sr2lnkte_part0` / `sr2lnkte_part1`: the fixed / omitted part of `sr2lnktEnvF κ` at a real
  block, as images under `nktPos` (`sr2lnkbrTf` with `m = fT + bW` / `m = oT + oi`).
* `sr2lnkte_env_part1`: the omitted part of `env κ` does not depend on `fp`.
* `Sr2lnkteTwo Z t fp`: the two-level property of the fixed and omitted permutations (a target of
  a tag lies in the reference tag's individual positions whenever the families agree).
* **`sr2lnkte_env_eq`**: under `Sr2lnkteTwo`, `env κ = sr2lnktEnvF κ` for the family `κ` of a tag.
* `sr2lnkte_envF_card`: `|sr2lnktEnvF κ| = Σ_{real blocks} (fT + bW + oT + oi)` (if `bW ≤ fS`,
  `oi ≤ oS`).
* `sr2lnkte_two`: the cancellation `(Φ ∘ ext ι')⁻¹ (Φ ∘ ext ι) r < a + b` for `r < a + b`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- **Two-level cancellation**: under a common family permutation `Φ`, an individual position
`r < a + b` stays among the first `a + b`. -/
theorem sr2lnkte_two {a b f n : ℕ} (h : a + b + f = n) (Φ : Equiv.Perm (Fin (a + b + f)))
    (ι ι' : Equiv.Perm (Fin (a + b))) (r : Fin n) (hr : r.val < a + b) :
    (Equiv.symm (sr2lnkdCast h Φ * sr2lnkdCast h (sr2lnkdExt (q := f) ι'))
      ((sr2lnkdCast h Φ * sr2lnkdCast h (sr2lnkdExt (q := f) ι)) r)).val < a + b := by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
  subst h
  have e : r = Fin.castAdd f ⟨r.val, hr⟩ := Fin.ext rfl
  have c : ∀ σ : Equiv.Perm (Fin (a + b + f)), sr2lnkdCast rfl σ = σ := fun σ => by
    ext x; simp [sr2lnkdCast]
  rw [c, c, e, sr2lnkbr_ext_castAdd, sr2lnkbr_ext_symm_castAdd]
  simp

/-- The individual extensions keep an individual position individual. -/
theorem sr2lnkte_ext {a b f n : ℕ} (h : a + b + f = n) (ι ι' : Equiv.Perm (Fin (a + b)))
    (r : Fin n) (hr : r.val < a + b) :
    ((sr2lnkdCast h (sr2lnkdExt (q := f) ι')).symm
      (sr2lnkdCast h (sr2lnkdExt (q := f) ι) r)).val < a + b := by
  subst h
  have e : r = Fin.castAdd f ⟨r.val, hr⟩ := Fin.ext rfl
  have c : ∀ σ : Equiv.Perm (Fin (a + b + f)), sr2lnkdCast rfl σ = σ := fun σ => by
    ext x; simp [sr2lnkdCast]
  rw [c, c, e, sr2lnkbr_ext_castAdd, sr2lnkbr_ext_symm_castAdd]
  simp

/-- A common left factor cancels. -/
theorem sr2lnkte_cancel {n : ℕ} (Φ E E' : Equiv.Perm (Fin n)) (r : Fin n) :
    (Φ * E').symm ((Φ * E) r) = E'.symm (E r) := by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_apply_apply]

/-- **The full fixed envelope of a nested permutation** is the cast of `sr2lnEnv`. -/
theorem sr2lnkte_env_cast {m b f n : ℕ} (h : m + b + f = n) (ι : Equiv.Perm (Fin (m + b)))
    (φ : Equiv.Perm (Fin (m + b + f))) :
    (univ.filter fun i : Fin n =>
        ((sr2lnkdCast h φ * sr2lnkdCast h (sr2lnkdExt (q := f) ι)).symm i).val < m + b) =
      (sr2lnEnv φ).map (finCongr h).toEmbedding := by
  subst h
  have c : ∀ σ : Equiv.Perm (Fin (m + b + f)), sr2lnkdCast rfl σ = σ := fun σ => by
    ext x; simp [sr2lnkdCast]
  ext x
  rw [c, c, mem_filter, Finset.mem_map_equiv]
  simp only [mem_univ, true_and, finCongr_refl, Equiv.refl_symm, Equiv.refl_apply]
  unfold sr2lnEnv sr2lnInd
  rw [Finset.mem_map_equiv, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
  generalize φ.symm x = y
  refine Fin.addCases (fun z => ?_) (fun z => ?_) y
  · rw [sr2lnkbr_ext_symm_castAdd]
    simp
  · rw [sr2lnkbr_ext_symm_natAdd]
    simp only [Fin.coe_natAdd, mem_map, mem_univ, true_and, Fin.castAddEmb_apply]
    constructor
    · intro h; omega
    · rintro ⟨w, hw⟩
      have := congrArg Fin.val hw
      simp at this; omega

section Gen

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))

theorem sr2lnkte_mem0 {s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g)
    (κ : ℕ) (r : Fin (Γ.fT g + Γ.fS g)) (hr : r.val < Γ.fT g + Z.bW g) :
    Γ.nktPos s g c 0 (fp s g c (sr2lnktMk Z t κ 0) r).val ∈ sr2lnktEnvF Z t fp κ := by
  have hw := Γ.nkt_wd_lt hg 0
  simp only [Sr2lnklGeo.nktWd, ↓reduceIte] at hw
  have hi : (fp s g c (sr2lnktMk Z t κ 0) r).val < Γ.nktW := lt_trans (Fin.isLt _) hw
  have hcK := lt_of_lt_of_le hc (Γ.ks_le g)
  obtain ⟨d1, d2, d3, d4, d5⟩ := Γ.nkt_pos_dec (s := s) hg hcK (by norm_num : 0 < 3) hi
  have hlt := Γ.nkt_pos_lt hs hg hcK (by norm_num : 0 < 3) hi
  generalize Γ.nktPos s g c 0 (fp s g c (sr2lnktMk Z t κ 0) r).val = p at d1 d2 d3 d4 d5 hlt ⊢
  subst d3 d4 d5
  simp only [sr2lnktEnvF, mem_filter, mem_range, sr2lnktIsE, Bool.and_eq_true]
  refine ⟨hlt, by simp [Sr2lnklGeo.nktRB, hs, hg, hc], ?_⟩
  have hI : Γ.nktI p < Γ.fT (Γ.nktG p) + Γ.fS (Γ.nktG p) := d1 ▸ (Fin.isLt _)
  rw [if_pos d2, dif_pos hI, decide_eq_true_eq]
  have e : (⟨Γ.nktI p, hI⟩ : Fin _) = fp _ _ _ (sr2lnktMk Z t κ 0) r := Fin.ext d1
  rw [e, Equiv.symm_apply_apply]
  exact hr

theorem sr2lnkte_mem1 {s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g)
    (κ : ℕ) (r : Fin (Γ.oT g + Γ.oS g)) (hr : r.val < Γ.oT g + Z.oi g) :
    Γ.nktPos s g c 1 (Γ.nktPO t (sr2lnktMk Z t κ 0) s g c r).val ∈ sr2lnktEnvF Z t fp κ := by
  have hw := Γ.nkt_wd_lt hg 1
  simp only [Sr2lnklGeo.nktWd, one_ne_zero, ↓reduceIte] at hw
  have hi : (Γ.nktPO t (sr2lnktMk Z t κ 0) s g c r).val < Γ.nktW := lt_trans (Fin.isLt _) hw
  have hcK := lt_of_lt_of_le hc (Γ.ks_le g)
  obtain ⟨d1, d2, d3, d4, d5⟩ := Γ.nkt_pos_dec (s := s) hg hcK (by norm_num : 1 < 3) hi
  have hlt := Γ.nkt_pos_lt hs hg hcK (by norm_num : 1 < 3) hi
  generalize Γ.nktPos s g c 1 (Γ.nktPO t (sr2lnktMk Z t κ 0) s g c r).val = p at d1 d2 d3 d4 d5 hlt ⊢
  subst d3 d4 d5
  simp only [sr2lnktEnvF, mem_filter, mem_range, sr2lnktIsE, Bool.and_eq_true]
  refine ⟨hlt, by simp [Sr2lnklGeo.nktRB, hs, hg, hc], ?_⟩
  have hI : Γ.nktI p < Γ.oT (Γ.nktG p) + Γ.oS (Γ.nktG p) := d1 ▸ (Fin.isLt _)
  rw [if_neg (by omega), if_pos d2, dif_pos hI, decide_eq_true_eq]
  have e : (⟨Γ.nktI p, hI⟩ : Fin _) = Γ.nktPO t (sr2lnktMk Z t κ 0) _ _ _ r := Fin.ext d1
  rw [e, Equiv.symm_apply_apply]
  exact hr

/-- **The fixed part of the full envelope** at a real block. -/
theorem sr2lnkte_part0 {s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g)
    (κ : ℕ) :
    sr2lnkbrPart Γ s g c 0 (sr2lnktEnvF Z t fp κ) =
      (sr2lnkbrTf (m := Γ.fT g + Z.bW g) (fp s g c (sr2lnktMk Z t κ 0))).image
        fun i => Γ.nktPos s g c 0 i.val := by
  ext p
  simp only [sr2lnkbrPart, sr2lnkbrTf, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨hp, rfl, rfl, rfl, hk⟩
    simp only [sr2lnktEnvF, mem_filter, sr2lnktIsE, hk, ↓reduceIte, Bool.and_eq_true] at hp
    obtain ⟨-, -, hp⟩ := hp
    split_ifs at hp with h
    · refine ⟨⟨Γ.nktI p, h⟩, by simpa using hp, ?_⟩
      have := sr2lnkbr_pos_eq Γ p
      rw [hk] at this
      exact this
  · rintro ⟨i, hi, rfl⟩
    have hmem := sr2lnkte_mem0 Z t fp hs hg hc κ ((fp s g c (sr2lnktMk Z t κ 0)).symm i) hi
    rw [Equiv.apply_symm_apply] at hmem
    have hw := Γ.nkt_wd_lt hg 0
    simp only [Sr2lnklGeo.nktWd, ↓reduceIte] at hw
    obtain ⟨d1, d2, d3, d4, d5⟩ := Γ.nkt_pos_dec (s := s) hg
      (lt_of_lt_of_le hc (Γ.ks_le g)) (by norm_num : 0 < 3) (lt_trans i.isLt hw)
    exact ⟨hmem, d5, d4, d3, d2⟩

/-- **The omitted part of the full envelope** at a real block. -/
theorem sr2lnkte_part1 {s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g)
    (κ : ℕ) :
    sr2lnkbrPart Γ s g c 1 (sr2lnktEnvF Z t fp κ) =
      (sr2lnkbrTf (m := Γ.oT g + Z.oi g) (Γ.nktPO t (sr2lnktMk Z t κ 0) s g c)).image
        fun i => Γ.nktPos s g c 1 i.val := by
  ext p
  simp only [sr2lnkbrPart, sr2lnkbrTf, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨hp, rfl, rfl, rfl, hk⟩
    simp only [sr2lnktEnvF, mem_filter, sr2lnktIsE, hk, one_ne_zero, ↓reduceIte,
      Bool.and_eq_true] at hp
    obtain ⟨-, -, hp⟩ := hp
    split_ifs at hp with h
    · refine ⟨⟨Γ.nktI p, h⟩, by simpa using hp, ?_⟩
      have := sr2lnkbr_pos_eq Γ p
      rw [hk] at this
      exact this
  · rintro ⟨i, hi, rfl⟩
    have hmem := sr2lnkte_mem1 Z t fp hs hg hc κ
      ((Γ.nktPO t (sr2lnktMk Z t κ 0) s g c).symm i) hi
    rw [Equiv.apply_symm_apply] at hmem
    have hw := Γ.nkt_wd_lt hg 1
    simp only [Sr2lnklGeo.nktWd, one_ne_zero, ↓reduceIte] at hw
    obtain ⟨d1, d2, d3, d4, d5⟩ := Γ.nkt_pos_dec (s := s) hg
      (lt_of_lt_of_le hc (Γ.ks_le g)) (by norm_num : 1 < 3) (lt_trans i.isLt hw)
    exact ⟨hmem, d5, d4, d3, d2⟩

/-- A position of the full envelope is real and of word kind `0` or `1`. -/
theorem sr2lnkte_pos {κ p : ℕ} (hp : p ∈ sr2lnktEnvF Z t fp κ) :
    (Γ.nktS p < t ∧ Γ.nktG p < sr2lnklG ent ∧ Γ.nktC p < Γ.ks (Γ.nktG p)) ∧
      (Γ.nktK p = 0 ∨ Γ.nktK p = 1) := by
  simp only [sr2lnktEnvF, sr2lnktIsE, mem_filter, Bool.and_eq_true] at hp
  obtain ⟨-, hrb, h⟩ := hp
  refine ⟨(Γ.nkt_rb_iff t p).1 hrb, ?_⟩
  split_ifs at h with h0 h1 <;> simp_all

/-- The full envelope does not depend on `fp` in the omitted word. -/
theorem sr2lnkte_envF_part1 (fp' : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    (s g c κ : ℕ) :
    sr2lnkbrPart Γ s g c 1 (sr2lnktEnvF Z t fp κ) =
      sr2lnkbrPart Γ s g c 1 (sr2lnktEnvF Z t fp' κ) := by
  ext p
  simp only [sr2lnkbrPart, mem_filter]
  constructor <;> rintro ⟨h1, h3, h4, h5, h6⟩ <;> refine ⟨?_, h3, h4, h5, h6⟩ <;>
    simpa [sr2lnktEnvF, sr2lnktIsE, h6] using h1

/-- **The omitted part of `env κ` does not depend on `fp`.** -/
theorem sr2lnkte_env_part1 (fp' : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    (s g c κ : ℕ) :
    sr2lnkbrPart Γ s g c 1 ((sr2lnktYOf Z t fp).env κ) =
      sr2lnkbrPart Γ s g c 1 ((sr2lnktYOf Z t fp').env κ) := by
  have hu : ∀ A B : Finset ℕ, sr2lnkbrPart Γ s g c 1 (A ∪ B) =
      sr2lnkbrPart Γ s g c 1 A ∪ sr2lnkbrPart Γ s g c 1 B := fun A B => filter_union _ _ _
  show sr2lnkbrPart Γ s g c 1 (((range (sr2lnktNI Z t)).biUnion fun i =>
      Γ.nktTgt fp t (sr2lnktMk Z t κ i)) ∪ sr2lnktEnvF Z t fp κ) =
    sr2lnkbrPart Γ s g c 1 (((range (sr2lnktNI Z t)).biUnion fun i =>
      Γ.nktTgt fp' t (sr2lnktMk Z t κ i)) ∪ sr2lnktEnvF Z t fp' κ)
  rw [hu, hu, sr2lnkbr_part_biUnion, sr2lnkbr_part_biUnion, sr2lnkte_envF_part1 Z t fp fp']
  congr 1
  refine biUnion_congr rfl fun i _ => sr2lnkbr_part1_tgt Γ fp fp' t _ s g c

/-- **The two-level property** of the fixed and omitted permutations: a target position of a
tag `x` is among the first `fT + bW` / `oT + oi` positions of any tag `x'` of the same family. -/
def Sr2lnkteTwo : Prop :=
  (∀ s g c x x', Z.famIx t x = Z.famIx t x' → s < t → g < sr2lnklG ent → c < Γ.ks g →
    ∀ r : Fin (Γ.fT g + Γ.fS g), r.val < Γ.fT g →
      ((fp s g c x').symm (fp s g c x r)).val < Γ.fT g + Z.bW g) ∧
  (∀ s g c x x', Z.famIx t x = Z.famIx t x' → s < t → g < sr2lnklG ent → c < Γ.ks g →
    ∀ r : Fin (Γ.oT g + Γ.oS g), r.val < Γ.oT g →
      ((Γ.nktPO t x' s g c).symm (Γ.nktPO t x s g c r)).val < Γ.oT g + Z.oi g)

/-- A target set of a tag lies in the full envelope of its family. -/
theorem sr2lnkte_tgt_sub (hE : Sr2lnkteTwo Z t fp) {x κ : ℕ}
    (hx : Z.famIx t x = Z.famIx t (sr2lnktMk Z t κ 0)) :
    Γ.nktTgt fp t x ⊆ sr2lnktEnvF Z t fp κ := by
  intro p hp
  simp only [Sr2lnklGeo.nktTgt, sr2lnktEnvF, mem_filter, Sr2lnklGeo.nktIsT, sr2lnktIsE,
    Bool.and_eq_true] at hp ⊢
  obtain ⟨hlt, hrb, h⟩ := hp
  obtain ⟨hs, hg, hc⟩ := (Γ.nkt_rb_iff t p).1 hrb
  refine ⟨hlt, hrb, ?_⟩
  by_cases h0 : Γ.nktK p = 0
  · rw [if_pos h0] at h ⊢
    by_cases hI : Γ.nktI p < Γ.fT (Γ.nktG p) + Γ.fS (Γ.nktG p)
    · rw [dif_pos hI] at h ⊢
      rw [decide_eq_true_eq] at h ⊢
      have := hE.1 _ _ _ x _ hx hs hg hc _ h
      rwa [Equiv.apply_symm_apply] at this
    · rw [dif_neg hI] at h; exact absurd h (by simp)
  · rw [if_neg h0] at h ⊢
    by_cases h1 : Γ.nktK p = 1
    · rw [if_pos h1] at h ⊢
      by_cases hI : Γ.nktI p < Γ.oT (Γ.nktG p) + Γ.oS (Γ.nktG p)
      · rw [dif_pos hI] at h ⊢
        rw [decide_eq_true_eq] at h ⊢
        have := hE.2 _ _ _ x _ hx hs hg hc _ h
        rwa [Equiv.apply_symm_apply] at this
      · rw [dif_neg hI] at h; exact absurd h (by simp)
    · rw [if_neg h1] at h; exact absurd h (by simp)

/-- **The envelope is the full envelope** for the family of a tag. -/
theorem sr2lnkte_env_eq (hZ : ∀ g, Z.hi g ≤ Γ.tg g ∧ Z.yi g ≤ Γ.ch g)
    (hE : Sr2lnkteTwo Z t fp) (a : ℕ) :
    (sr2lnktYOf Z t fp).env (Z.famIx t (Γ.tag t a)) =
      sr2lnktEnvF Z t fp (Z.famIx t (Γ.tag t a)) := by
  have hY := sr2lnkt_yOf_ok (t := t) hZ fp
  have hpos : 0 < sr2lnktNI Z t := lt_of_le_of_lt (Nat.zero_le _) (hY.ind_lt a)
  show ((range (sr2lnktNI Z t)).biUnion fun i => Γ.nktTgt fp t
      (sr2lnktMk Z t (Z.famIx t (Γ.tag t a)) i)) ∪ sr2lnktEnvF Z t fp (Z.famIx t (Γ.tag t a)) = _
  refine union_eq_right.2 (biUnion_subset.2 fun i hi => sr2lnkte_tgt_sub Z t fp hE ?_)
  have h1 := hY.fam_mk a i (mem_range.1 hi)
  have h2 := hY.fam_mk a 0 hpos
  exact h1.trans h2.symm

/-- **The size of the full envelope**: `Σ_{real blocks} (fT + bW + oT + oi)`. -/
theorem sr2lnkte_envF_card (hb : ∀ g, Z.bW g ≤ Γ.fS g) (ho : ∀ g, Z.oi g ≤ Γ.oS g) (κ : ℕ) :
    (sr2lnktEnvF Z t fp κ).card = ∑ j ∈ range (sr2lnklG ent), ∑ s ∈ range t,
      ∑ c ∈ range (Γ.ks j), (Γ.fT j + Z.bW j + (Γ.oT j + Z.oi j)) := by
  have hpos := fun p (hp : p ∈ sr2lnktEnvF Z t fp κ) => sr2lnkte_pos Z t fp hp
  rw [sr2lnkbr_card_groups Γ _ fun p hp => (hpos p hp).1.2.1]
  refine sum_congr rfl fun j hj => ?_
  rw [sr2lnkbr_group_card Γ _ hpos j]
  refine sum_congr rfl fun s hs => sum_congr rfl fun c hc => ?_
  have hs' := mem_range.1 hs; have hj' := mem_range.1 hj; have hc' := mem_range.1 hc
  rw [sr2lnkte_part0 Z t fp hs' hj' hc', sr2lnkte_part1 Z t fp hs' hj' hc',
    card_image_of_injective _ (fun i j h => Fin.ext (sr2lnkbr_pos_inj Γ s _ c 0 h)),
    card_image_of_injective _ (fun i j h => Fin.ext (sr2lnkbr_pos_inj Γ s _ c 1 h)),
    sr2lnkbr_tf_card (by have := hb j; omega), sr2lnkbr_tf_card (by have := ho j; omega)]

end Gen

/-- The omitted cancellation: a common left factor `Φ` and an individual extension. -/
theorem sr2lnkte_om_cancel {a b f n : ℕ} (h : a + b + f = n) (Φ : Equiv.Perm (Fin n))
    (ι ι' : Equiv.Perm (Fin (a + b))) (r : Fin n) (hr : r.val < a + b) :
    ((Φ * sr2lnkdCast h (sr2lnkdExt (q := f) ι')).symm
      ((Φ * sr2lnkdCast h (sr2lnkdExt (q := f) ι)) r)).val < a + b := by
  rw [sr2lnkte_cancel]; exact sr2lnkte_ext h ι ι' r hr

section Inst

/-- **The two-level property on an instance**: the digit permutations `Y.fp t φ` are two-level by
construction, the omitted ones by `Sr2lnkxOmOK`. -/
theorem sr2lnkte_two_inst (L : Sr2LaySpec) (n nc : ℕ) (hcap : Sr2lnksCaps L n nc) (η : ℚ) (N : ℕ)
    (es : List ℕ) (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))
    (hom : Sr2lnkxOmOK L nc om)
    (hZ : ∀ g, (sr2lnkdSplitOf L n nc hcap η N es om).hi g ≤
      (sr2lnksGeo L n nc hcap η N es om).tg g ∧
      (sr2lnkdSplitOf L n nc hcap η N es om).yi g ≤ (sr2lnksGeo L n nc hcap η N es om).ch g)
    (t : ℕ) {rad : ℕ} (ψ : Fin ((sr2lnkdSplitOf L n nc hcap η N es om).nd t) → Fin rad) :
    Sr2lnkteTwo (sr2lnkdSplitOf L n nc hcap η N es om) t
      ((sr2lnkdSplitOf L n nc hcap η N es om).fp t ψ) := by
  refine ⟨fun s g c x x' hx hs hg hc r hr => ?_, fun s g c x x' hx hs hg hc r hr => ?_⟩
  · have e : Sr2lnkdSplit.dig ψ ((sr2lnkdSplitOf L n nc hcap η N es om).φIx t s g c x') = Sr2lnkdSplit.dig ψ ((sr2lnkdSplitOf L n nc hcap η N es om).φIx t s g c x) := by
      simp only [Sr2lnkdSplit.φIx, hx]
    unfold Sr2lnkdSplit.fp
    rw [e]
    exact sr2lnkte_two _ _ _ _ r (by omega)
  · have hfx := sr2lnkt_fam_fld (Z := sr2lnkdSplitOf L n nc hcap η N es om) (t := t) hZ hs hg hc (q := 1) (by norm_num) x
    have hfx' := sr2lnkt_fam_fld (Z := sr2lnkdSplitOf L n nc hcap η N es om) (t := t) hZ hs hg hc (q := 1) (by norm_num) x'
    rw [hx] at hfx
    have hd : (sr2lnksGeo L n nc hcap η N es om).af t x s g c 1 / 2 ^ (sr2lnksPos L nc g).yi =
        (sr2lnksGeo L n nc hcap η N es om).af t x' s g c 1 / 2 ^ (sr2lnksPos L nc g).yi := hfx.symm.trans hfx'
    unfold Sr2lnklGeo.nktPO
    split_ifs with hdn
    · simp only [Equiv.Perm.one_apply, Equiv.Perm.one_symm]; omega
    · obtain ⟨ΩF, ΩI, hΩ⟩ := hom
      show ((om g ((sr2lnksGeo L n nc hcap η N es om).af t x' s g c 1)).symm (om g ((sr2lnksGeo L n nc hcap η N es om).af t x s g c 1) r)).val <
        sr2lnksOT L nc g + (sr2lnksPos L nc g).oi
      rw [hΩ g ((sr2lnksGeo L n nc hcap η N es om).af t x s g c 1), hΩ g ((sr2lnksGeo L n nc hcap η N es om).af t x' s g c 1), hd]
      exact sr2lnkte_om_cancel _ _ _ _ r (lt_of_lt_of_le hr (Nat.le_add_right _ _))

/-- **The fixed part of the full envelope** for the digit permutations: the cast of `sr2lnEnv`
of the family digit of the reference tag. -/
theorem sr2lnkte_tf_env {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    {t rad : ℕ} (φ : Fin (Y.nd t) → Fin rad) (s g c x : ℕ) :
    sr2lnkbrTf (m := Γ.fT g + Y.bW g) (Y.fp t φ s g c x) =
      (sr2lnEnv (sr2lnkdPerm (Γ.fT g + Y.bW g + Y.fW g) (sr2lnkeDig φ (Y.φIx t s g c x)))).map
        (finCongr (by rw [Y.hS g, Nat.add_assoc])).toEmbedding := by
  unfold sr2lnkbrTf Sr2lnkdSplit.fp
  exact sr2lnkte_env_cast _ _ _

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
# Shared-rows 2.8532298: exchange moments of visible words at several powers (`ModSr2LayVisMoment`)

concise §5 "Uniform permutations", "Selection rule": the visible core (`sr2lvc_core`) needs, for
every power alternative `u_α` of a word at once, the realized moment
`Σ_{λ₁ ≠ λ₂} 2^{−u_α e(λ₁, λ₂)} ≤ #alts · #pairs · Π_sections (M+F+1) 2^{−χ(M, F, u_α)}`,
where `e` counts the bits a tag's forbidden set leaves outside another's (fixed and omitted
sections). This file proves:

* `sr2lvm_multi_avg`: several nonnegative tests over one finite choice space have a common point
  where every test is at most `#tests` times its mean (minimize the sum of normalized tests);
* `sr2lvm_pi_pair_sum`: over independent per-tag choices, a test on two distinct tags has the
  pair mean;
* `sr2lvm_visible_exists`: the visible moments at a list of powers (`u = 0` allowed: the trivial
  test), with an optional omitted section.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Several tests at one point -/




/-! ## 2. Pair tests over independent per-tag choices -/

/-- Over all per-tag choices from `C`, a test on two distinct tags `a ≠ b` sums to
`|C|^(n−2)` times its sum over pairs. -/
theorem sr2lvm_pi_pair_sum {τ β : Type*} [Fintype τ] [DecidableEq τ] [DecidableEq β]
    (C : Finset β) (g : β → β → ℝ) {a b : τ} (hab : a ≠ b) :
    ∑ s ∈ Fintype.piFinset (fun _ : τ => C), g (s a) (s b) =
      (C.card : ℝ) ^ (Fintype.card τ - 2) * ∑ x ∈ C, ∑ y ∈ C, g x y := by
  -- expand `g (s a) (s b)` over the values
  have hexp : ∀ s ∈ Fintype.piFinset (fun _ : τ => C),
      g (s a) (s b) = ∑ x ∈ C, ∑ y ∈ C, g x y *
        ∏ i, (if i = a then (if s i = x then (1 : ℝ) else 0)
          else if i = b then (if s i = y then 1 else 0) else 1) := by
    intro s hs
    have hsa : s a ∈ C := Fintype.mem_piFinset.mp hs a
    have hsb : s b ∈ C := Fintype.mem_piFinset.mp hs b
    have hprod : ∀ x y, ∏ i, (if i = a then (if s i = x then (1 : ℝ) else 0)
          else if i = b then (if s i = y then 1 else 0) else 1) =
        (if s a = x then 1 else 0) * (if s b = y then 1 else 0) := by
      intro x y
      rw [← Finset.prod_erase_mul _ _ (mem_univ a),
        ← Finset.prod_erase_mul _ _ (mem_erase.mpr ⟨hab.symm, mem_univ b⟩)]
      rw [Finset.prod_eq_one]
      · simp only [hab.symm, ite_true, ite_false, one_mul]
        split_ifs <;> simp
      · intro i hi
        simp only [mem_erase] at hi
        simp [hi.1, hi.2.1]
    simp_rw [hprod]
    rw [sum_eq_single (s a), sum_eq_single (s b)]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · intro h; exact absurd hsb h
    · intro x _ hx
      apply sum_eq_zero; intro y _; simp [Ne.symm hx]
    · intro h; exact absurd hsa h
  rw [sum_congr rfl hexp, sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [← mul_sum]
  have hcount : ∑ s ∈ Fintype.piFinset (fun _ : τ => C),
      ∏ i, (if i = a then (if s i = x then (1 : ℝ) else 0)
          else if i = b then (if s i = y then 1 else 0) else 1) =
      (C.card : ℝ) ^ (Fintype.card τ - 2) := by
    rw [← Finset.prod_univ_sum (t := fun _ : τ => C)
      (f := fun i z => if i = a then (if z = x then (1 : ℝ) else 0)
          else if i = b then (if z = y then 1 else 0) else 1)]
    rw [← Finset.prod_erase_mul _ _ (mem_univ a),
      ← Finset.prod_erase_mul _ _ (mem_erase.mpr ⟨hab.symm, mem_univ b⟩)]
    have ha : ∑ z ∈ C, (if a = a then (if z = x then (1 : ℝ) else 0)
        else if a = b then (if z = y then 1 else 0) else 1) = 1 := by
      simp [hx]
    have hb : ∑ z ∈ C, (if b = a then (if z = x then (1 : ℝ) else 0)
        else if b = b then (if z = y then 1 else 0) else 1) = 1 := by
      simp [hab.symm, hy]
    rw [ha, hb, mul_one, mul_one]
    rw [Finset.prod_congr rfl (g := fun _ => (C.card : ℝ))]
    · rw [prod_const]
      congr 1
      rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, mem_univ b⟩), card_erase_of_mem (mem_univ a),
        card_univ]
      omega
    · intro i hi
      simp only [mem_erase] at hi
      simp [hi.1, hi.2.1]
  rw [hcount, mul_comm]

/-! ## 3. One section -/

/-- The `F`-subsets of `M + F` positions (a section's forbidden sets). -/
def sr2lvmSubs (M F : ℕ) : Finset (Finset (Fin (M + F))) := (univ : Finset (Fin (M + F))).powersetCard F



theorem sr2lvmSubs_card_pos (M F : ℕ) : 0 < (sr2lvmSubs M F).card := by
  simp only [sr2lvmSubs, card_powersetCard, card_univ, Fintype.card_fin]
  exact Nat.choose_pos (by omega)


/-! ## 4. Visible words at several powers -/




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
# Shared-rows 2.8532298: the tag-pair estimator of visible frames (`ModSr2LayVisKindEst`)

Generic (dense visible and projected visible kinds). The frame digits are **binary**: tag
`l < nT` owns the `Bt` digits `φ (q + Bt·l)`, `q < Bt`, read as the tag word
`X_l = Σ_q φ(q + Bt·l) 2^q < 2^Bt` (`sr2lveWord`). A kind decodes the word into its per-tag
choice `ch X_l` (forbidden sets, menu strings, …).

**The potential** (`sr2lvePot`), for alternatives `α ∈ A`, a per-pair weight `wt l₁ l₂ ≥ 0`
(masses, row counts) and the **per-pair local factor** `T α c₁ c₂ ≥ 0` of two choices
(e.g. `Π_j 2^{−u_{jα} σ_j(c₁, c₂)}`), is
`Σ_α test_α(φ) / Z_α`, `test_α(φ) = Σ_{l₁ ≠ l₂ < nT} wt l₁ l₂ · T α (ch X_{l₁}) (ch X_{l₂})`,
normalized by its exact mean `Z_α = Σ_{l₁ ≠ l₂} wt l₁ l₂ · pm_α` with the pair mean
`pm_α = 4^{−Bt} Σ_{x, y < 2^Bt} T α (ch x) (ch y)` (`sr2lvePm`, `sr2lveZ`).

**The estimator** is `pe = sr2lceInt D pot` with threshold `peB = pe []`:
* `sr2lve_step` (`pe_step`), `peB = pe []` (`pe_init`);
* `sr2lve_mean`: the mean of `pot` over all digits is `#{α ∈ A : Z_α ≠ 0} ≤ |A|`;
* `sr2lve_final` (`pe_final`): at a good frame (`pe φ ≤ peB`), for every `α ∈ A`,
  `test_α(φ) ≤ (|A| + 1/D) · Z_α`.
The kind then bounds `Z_α` (pair means from `sr2lvm_sec_pair_le`) and its moments by `test_α`.

**Rationality (required by main, 2026-12-22).** A kind's `wt` and `T` must be casts of rational
(better: integer and rational) values computable by exact integer arithmetic, e.g.
`T α c₁ c₂ = Π_j θ_{jα}^{σ_j}` with a rational `θ ≥ 2^{−u}` within `1 + 1/n²`
(`sr2lvkdTheta`, ModSr2LayVisKindFam), never real powers `2^{−u}`: the RAM `pe` computes
`⌊D · mean⌋` exactly, and `Z_α`, the pair means and the conditional means are then rational.
The projected kind reuses this estimator with its own rational `T`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Tag words -/

/-- The word of tag `l`: its `Bt` binary digits `φ (q + Bt·l)`, least significant first. -/
def sr2lveWord {nT Bt : ℕ} (φ : Fin (nT * Bt) → Fin 2) (l : Fin nT) : Fin (2 ^ Bt) :=
  finFunctionFinEquiv fun q : Fin Bt => φ (finProdFinEquiv (l, q))

/-- The word of a tag given as a number (`0` outside `nT`). -/
def sr2lveWordN {nT Bt : ℕ} (φ : Fin (nT * Bt) → Fin 2) (l : ℕ) : ℕ :=
  if h : l < nT then (sr2lveWord φ ⟨l, h⟩).val else 0


/-- Binary digits are tag words. -/
def sr2lveEquiv (nT Bt : ℕ) : (Fin (nT * Bt) → Fin 2) ≃ (Fin nT → Fin (2 ^ Bt)) :=
  ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (Fin 2))).trans
    (Equiv.curry (Fin nT) (Fin Bt) (Fin 2))).trans
    (Equiv.arrowCongr (Equiv.refl (Fin nT)) finFunctionFinEquiv)

theorem sr2lveEquiv_apply {nT Bt : ℕ} (φ : Fin (nT * Bt) → Fin 2) (l : Fin nT) :
    sr2lveEquiv nT Bt φ l = sr2lveWord φ l := rfl

/-- **Pair sums over the digits**: a test on the words of two distinct tags sums to
`2^{Bt (nT − 2)}` times its sum over pairs of words. -/
theorem sr2lve_pair_sum {nT Bt : ℕ} (g : ℕ → ℕ → ℝ) {l₁ l₂ : ℕ} (h₁ : l₁ < nT) (h₂ : l₂ < nT)
    (hne : l₁ ≠ l₂) :
    ∑ φ : Fin (nT * Bt) → Fin 2, g (sr2lveWordN φ l₁) (sr2lveWordN φ l₂) =
      ((2 ^ Bt : ℕ) : ℝ) ^ (nT - 2) * ∑ x ∈ range (2 ^ Bt), ∑ y ∈ range (2 ^ Bt), g x y := by
  have e1 : ∀ φ : Fin (nT * Bt) → Fin 2, g (sr2lveWordN φ l₁) (sr2lveWordN φ l₂) =
      (fun s : Fin nT → Fin (2 ^ Bt) => g (s ⟨l₁, h₁⟩).val (s ⟨l₂, h₂⟩).val)
        (sr2lveEquiv nT Bt φ) := by
    intro φ
    simp [sr2lveWordN, h₁, h₂, sr2lveEquiv_apply]
  simp_rw [e1]
  rw [Equiv.sum_comp (sr2lveEquiv nT Bt)
    (fun s : Fin nT → Fin (2 ^ Bt) => g (s ⟨l₁, h₁⟩).val (s ⟨l₂, h₂⟩).val)]
  have hab : (⟨l₁, h₁⟩ : Fin nT) ≠ ⟨l₂, h₂⟩ := fun h => hne (congrArg Fin.val h)
  have := sr2lvm_pi_pair_sum (τ := Fin nT) (C := (univ : Finset (Fin (2 ^ Bt))))
    (fun x y => g x.val y.val) hab
  rw [Fintype.piFinset_univ] at this
  rw [this, card_univ, Fintype.card_fin, Fintype.card_fin]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun x => ∑ y ∈ range (2 ^ Bt), g x y)]
  refine sum_congr rfl fun x _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun y => g x.val y)]

/-! ## 2. The potential -/

variable {ι β : Type*}

/-- The test of alternative `α` at digits `φ`. -/
noncomputable def sr2lveTest {nT Bt : ℕ} (ch : ℕ → β) (wt : ℕ → ℕ → ℝ) (T : ι → β → β → ℝ)
    (α : ι) (φ : Fin (nT * Bt) → Fin 2) : ℝ :=
  ∑ l₁ ∈ range nT, ∑ l₂ ∈ range nT,
    if l₁ = l₂ then 0 else wt l₁ l₂ * T α (ch (sr2lveWordN φ l₁)) (ch (sr2lveWordN φ l₂))

/-- The pair mean of the local factor over two uniform words. -/
noncomputable def sr2lvePm (Bt : ℕ) (ch : ℕ → β) (T : ι → β → β → ℝ) (α : ι) : ℝ :=
  (∑ x ∈ range (2 ^ Bt), ∑ y ∈ range (2 ^ Bt), T α (ch x) (ch y)) / ((2 ^ Bt : ℕ) : ℝ) ^ 2

/-- The normalizer: the exact mean of the test. -/
noncomputable def sr2lveZ (nT Bt : ℕ) (ch : ℕ → β) (wt : ℕ → ℕ → ℝ) (T : ι → β → β → ℝ)
    (α : ι) : ℝ :=
  (∑ l₁ ∈ range nT, ∑ l₂ ∈ range nT, if l₁ = l₂ then 0 else wt l₁ l₂) * sr2lvePm Bt ch T α

/-- **The potential.** -/
noncomputable def sr2lvePot {nT Bt : ℕ} (A : Finset ι) (ch : ℕ → β) (wt : ℕ → ℕ → ℝ)
    (T : ι → β → β → ℝ) (φ : Fin (nT * Bt) → Fin 2) : ℝ :=
  ∑ α ∈ A, sr2lveTest ch wt T α φ / sr2lveZ nT Bt ch wt T α

/-- **The estimator** `⌊D · conditional mean of the potential⌋`. -/
noncomputable def sr2lvePe (nT Bt D : ℕ) (A : Finset ι) (ch : ℕ → β) (wt : ℕ → ℕ → ℝ)
    (T : ι → β → β → ℝ) : List ℕ → ℕ :=
  sr2lceInt (nd := nT * Bt) (rad := 2) D (sr2lvePot A ch wt T)

/-- The sum of a test over all digits is `2^{nT Bt}` times its normalizer. -/
theorem sr2lve_test_sum {nT Bt : ℕ} (ch : ℕ → β) (wt : ℕ → ℕ → ℝ) (T : ι → β → β → ℝ)
    (α : ι) :
    ∑ φ : Fin (nT * Bt) → Fin 2, sr2lveTest ch wt T α φ =
      ((2 : ℝ) ^ (nT * Bt)) * sr2lveZ nT Bt ch wt T α := by
  unfold sr2lveTest sr2lveZ
  rw [sum_comm]
  simp_rw [sum_mul]
  rw [mul_sum]
  refine sum_congr rfl fun l₁ hl₁ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun l₂ hl₂ => ?_
  by_cases h : l₁ = l₂
  · simp [h]
  · simp only [h, ite_false]
    rw [← mul_sum]
    have := sr2lve_pair_sum (nT := nT) (Bt := Bt) (fun x y => T α (ch x) (ch y))
      (mem_range.1 hl₁) (mem_range.1 hl₂) h
    rw [this]
    have hn : 2 ≤ nT := by
      have := mem_range.1 hl₁; have := mem_range.1 hl₂; omega
    unfold sr2lvePm
    have hpos : (0 : ℝ) < ((2 ^ Bt : ℕ) : ℝ) := by positivity
    have hpow : ((2 ^ Bt : ℕ) : ℝ) ^ (nT - 2) * ((2 ^ Bt : ℕ) : ℝ) ^ 2 = (2 : ℝ) ^ (nT * Bt) := by
      rw [← pow_add, Nat.sub_add_cancel hn]
      push_cast
      rw [← pow_mul, mul_comm]
    field_simp
    rw [← hpow]
    ring

/-- **The mean of the potential** is the number of alternatives with a nonzero normalizer. -/
theorem sr2lve_mean {nT Bt : ℕ} (A : Finset ι) (ch : ℕ → β) (wt : ℕ → ℕ → ℝ)
    (T : ι → β → β → ℝ) :
    sr2lceMean (sr2lvePot (nT := nT) (Bt := Bt) A ch wt T) [] ≤ A.card := by
  rw [sr2lce_init]
  have hcard : (Fintype.card (Fin (nT * Bt) → Fin 2) : ℝ) = (2 : ℝ) ^ (nT * Bt) := by
    simp
  rw [hcard]
  unfold sr2lvePot
  rw [sum_comm]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (nT * Bt) := by positivity
  rw [div_le_iff₀ hpos]
  calc ∑ α ∈ A, ∑ φ : Fin (nT * Bt) → Fin 2,
        sr2lveTest ch wt T α φ / sr2lveZ nT Bt ch wt T α
      = ∑ α ∈ A, (2 : ℝ) ^ (nT * Bt) * (sr2lveZ nT Bt ch wt T α / sr2lveZ nT Bt ch wt T α) := by
        refine sum_congr rfl fun α _ => ?_
        rw [← sum_div, sr2lve_test_sum]
        ring
    _ ≤ ∑ _α ∈ A, (2 : ℝ) ^ (nT * Bt) * 1 :=
        sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (div_self_le_one _) hpos.le
    _ = A.card * (2 : ℝ) ^ (nT * Bt) := by simp [mul_comm]

/-- `pe_step`. -/
theorem sr2lve_step {nT Bt D : ℕ} (A : Finset ι) (ch : ℕ → β) (wt : ℕ → ℕ → ℝ)
    (T : ι → β → β → ℝ) (pre : List ℕ) (hlen : pre.length < nT * Bt)
    (hlt : ∀ x ∈ pre, x < 2) :
    ∃ d < 2, sr2lvePe nT Bt D A ch wt T (pre ++ [d]) ≤ sr2lvePe nT Bt D A ch wt T pre :=
  sr2lceInt_step (by norm_num) D _ pre hlen hlt

theorem sr2lve_test_nonneg {nT Bt : ℕ} (ch : ℕ → β) {wt : ℕ → ℕ → ℝ} {T : ι → β → β → ℝ}
    (hwt : ∀ l₁ l₂, 0 ≤ wt l₁ l₂) (hT : ∀ α c₁ c₂, 0 ≤ T α c₁ c₂) (α : ι)
    (φ : Fin (nT * Bt) → Fin 2) : 0 ≤ sr2lveTest ch wt T α φ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split
    · exact le_rfl
    · exact mul_nonneg (hwt _ _) (hT _ _ _)

theorem sr2lve_Z_nonneg (nT Bt : ℕ) (ch : ℕ → β) {wt : ℕ → ℕ → ℝ} {T : ι → β → β → ℝ}
    (hwt : ∀ l₁ l₂, 0 ≤ wt l₁ l₂) (hT : ∀ α c₁ c₂, 0 ≤ T α c₁ c₂) (α : ι) :
    0 ≤ sr2lveZ nT Bt ch wt T α := by
  unfold sr2lveZ sr2lvePm
  refine mul_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_)
    (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hT _ _ _) (by positivity))
  split
  · exact le_rfl
  · exact hwt _ _

/-- A zero normalizer forces a zero test. -/
theorem sr2lve_test_of_Z {nT Bt : ℕ} (ch : ℕ → β) {wt : ℕ → ℕ → ℝ} {T : ι → β → β → ℝ}
    (hwt : ∀ l₁ l₂, 0 ≤ wt l₁ l₂) (hT : ∀ α c₁ c₂, 0 ≤ T α c₁ c₂) (α : ι)
    (hZ : sr2lveZ nT Bt ch wt T α = 0) (φ : Fin (nT * Bt) → Fin 2) :
    sr2lveTest ch wt T α φ = 0 := by
  have hsum := sr2lve_test_sum (nT := nT) (Bt := Bt) ch wt T α
  rw [hZ, mul_zero] at hsum
  have h0 := (sum_eq_zero_iff_of_nonneg fun ψ _ => sr2lve_test_nonneg ch hwt hT α ψ).1 hsum
  exact h0 φ (mem_univ _)

theorem sr2lve_pot_nonneg {nT Bt : ℕ} (A : Finset ι) (ch : ℕ → β) {wt : ℕ → ℕ → ℝ}
    {T : ι → β → β → ℝ} (hwt : ∀ l₁ l₂, 0 ≤ wt l₁ l₂) (hT : ∀ α c₁ c₂, 0 ≤ T α c₁ c₂)
    (φ : Fin (nT * Bt) → Fin 2) : 0 ≤ sr2lvePot A ch wt T φ :=
  sum_nonneg fun α _ => div_nonneg (sr2lve_test_nonneg ch hwt hT α φ)
    (sr2lve_Z_nonneg nT Bt ch hwt hT α)

/-- **`pe_final`**: at a good frame every test is at most `(|A| + 1/D)` times its mean. -/
theorem sr2lve_final {nT Bt D : ℕ} (hD : 0 < D) (A : Finset ι) (ch : ℕ → β)
    {wt : ℕ → ℕ → ℝ} {T : ι → β → β → ℝ} (hwt : ∀ l₁ l₂, 0 ≤ wt l₁ l₂)
    (hT : ∀ α c₁ c₂, 0 ≤ T α c₁ c₂) (φ : Fin (nT * Bt) → Fin 2)
    (hφ : sr2lvePe nT Bt D A ch wt T (sr2lcDigits φ) ≤ sr2lvePe nT Bt D A ch wt T [])
    {α : ι} (hα : α ∈ A) :
    sr2lveTest ch wt T α φ ≤ ((A.card : ℝ) + 1 / D) * sr2lveZ nT Bt ch wt T α := by
  have hfin := sr2lceInt_final hD _ (sr2lve_pot_nonneg A ch hwt hT) φ hφ
  have hmean := sr2lve_mean (nT := nT) (Bt := Bt) A ch wt T
  have hZ0 := sr2lve_Z_nonneg nT Bt ch hwt hT α
  rcases hZ0.lt_or_eq with hZ | hZ
  · have hterm : sr2lveTest ch wt T α φ / sr2lveZ nT Bt ch wt T α ≤ sr2lvePot A ch wt T φ :=
      single_le_sum (f := fun α => sr2lveTest ch wt T α φ / sr2lveZ nT Bt ch wt T α)
        (fun β _ => div_nonneg (sr2lve_test_nonneg ch hwt hT β φ)
          (sr2lve_Z_nonneg nT Bt ch hwt hT β)) hα
    rw [div_le_iff₀ hZ] at hterm
    have : sr2lvePot A ch wt T φ ≤ (A.card : ℝ) + 1 / D := by linarith
    nlinarith
  · rw [sr2lve_test_of_Z ch hwt hT α hZ.symm φ, ← hZ, mul_zero]

/-! ## 3. The capped estimator (`pe_word`) -/

/-- The estimator capped at `D |A| + 1` (above its initial value). -/
noncomputable def sr2lvePeC (nT Bt D : ℕ) (A : Finset ι) (ch : ℕ → β) (wt : ℕ → ℕ → ℝ)
    (T : ι → β → β → ℝ) (pre : List ℕ) : ℕ :=
  min (sr2lvePe nT Bt D A ch wt T pre) (D * A.card + 1)

theorem sr2lve_init_le {nT Bt D : ℕ} (A : Finset ι) (ch : ℕ → β) (wt : ℕ → ℕ → ℝ)
    (T : ι → β → β → ℝ) : sr2lvePe nT Bt D A ch wt T [] ≤ D * A.card := by
  unfold sr2lvePe sr2lceInt
  have h := sr2lve_mean (nT := nT) (Bt := Bt) A ch wt T
  have h2 : (D : ℝ) * sr2lceMean (sr2lvePot (nT := nT) (Bt := Bt) A ch wt T) [] ≤
      ((D * A.card : ℕ) : ℝ) := by
    push_cast; exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  exact (Nat.floor_le_floor h2).trans (Nat.floor_natCast _).le

theorem sr2lve_peC_init {nT Bt D : ℕ} (A : Finset ι) (ch : ℕ → β) (wt : ℕ → ℕ → ℝ)
    (T : ι → β → β → ℝ) :
    sr2lvePeC nT Bt D A ch wt T [] = sr2lvePe nT Bt D A ch wt T [] := by
  have := sr2lve_init_le (nT := nT) (Bt := Bt) (D := D) A ch wt T
  unfold sr2lvePeC; omega

theorem sr2lve_peC_le {nT Bt D : ℕ} (A : Finset ι) (ch : ℕ → β) (wt : ℕ → ℕ → ℝ)
    (T : ι → β → β → ℝ) (pre : List ℕ) : sr2lvePeC nT Bt D A ch wt T pre ≤ D * A.card + 1 :=
  min_le_right _ _

theorem sr2lve_peC_step {nT Bt D : ℕ} (A : Finset ι) (ch : ℕ → β) (wt : ℕ → ℕ → ℝ)
    (T : ι → β → β → ℝ) (pre : List ℕ) (hlen : pre.length < nT * Bt)
    (hlt : ∀ x ∈ pre, x < 2) :
    ∃ d < 2, sr2lvePeC nT Bt D A ch wt T (pre ++ [d]) ≤ sr2lvePeC nT Bt D A ch wt T pre := by
  obtain ⟨d, hd, h⟩ := sr2lve_step (D := D) A ch wt T pre hlen hlt
  exact ⟨d, hd, by unfold sr2lvePeC; omega⟩

/-- A good frame for the capped estimator is good for the estimator. -/
theorem sr2lve_peC_good {nT Bt D : ℕ} (A : Finset ι) (ch : ℕ → β) (wt : ℕ → ℕ → ℝ)
    (T : ι → β → β → ℝ) {pre : List ℕ}
    (h : sr2lvePeC nT Bt D A ch wt T pre ≤ sr2lvePeC nT Bt D A ch wt T []) :
    sr2lvePe nT Bt D A ch wt T pre ≤ sr2lvePe nT Bt D A ch wt T [] := by
  have h0 := sr2lve_init_le (nT := nT) (Bt := Bt) (D := D) A ch wt T
  rw [sr2lve_peC_init] at h
  unfold sr2lvePeC at h
  omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: the dense visible frame family (`ModSr2LayVisKindFam`)

Definitions only (prefix `sr2lvkd`). The family `sr2lvkdFam S L W : ℚ → Sr2lcFamMap` of the dense
visible route (`sr2lvkd_data`, every word unprojected) and its menu `sr2lvkdMenu L W`.

**Menu** (`sr2lvkdMenu`): the W14 type grouping (`sr2itMenu`) of the block templates
`ty_j = sr2lvcFactor (W j) s_j w_j d_j 1` (dense `(l_j, u_j, c_j)` for an unprojected word) at
the base `M = Π_j den(l_j) den(u_j) den(c_j)` (so every `M·rate` is natural: exact floors), with
`B = 2K + nb` copies, `K = ⌈4 Σ_j price_j / σ⌉ + 1`. Independent of `η`.

**Instance** (`N`, `es`, `xs = es.map (srExchRate N)`, `λ_j = L.lam xs j`, `n = log₂ N`):
* **Sections** (`Sr2lvkdGeo`): block `j` has `mF_j = ⌊λ_j m_j n⌋` fixed targets and
  `fF_j = ⌊λ_j f_j n⌋` fixed sources, `mO_j = ⌊λ_j (R_j − m_j) n⌋` omitted targets and
  `fO_j = ⌊λ_j o_j n⌋` omitted sources; `nK = ⌊k n⌋` tag bits (`k = L.k xs`). Fixed slots of
  block `j` are `[offF_j, offF_j + wF_j)`, omitted slots `[offO_j, offO_j + wO_j)`.
* **Digits**: binary, `Bt = NF + NO` per tag (`ModSr2LayVisKindEst`), tag word `X < 2^Bt`.
  Each cell's forbidden
  subset is the subset of rank `(its bits) mod C(w_i, f_i)` (`sr2lvkdUnrank`, rank order of
  `sr2lvkdSubs`). Block `j`'s fixed section reads `X / 2^{offF_j}`, the omitted one
  `X / 2^{NF + offO_j}`. Geometry `G.par word` (`Sr2lvgPar`). The crossing count and `θ^σ` factor
  over cells, so the estimator's conditional means are products of per-cell means, each a
  polylog enumeration (RAM). The per-cell losses (rank non-uniformity ≤ 2 per word, hypergeometric
  vs entropy `poly(w_i)`) total `N^{O(nb log b / b)} = N^{o(1)}`, `b = log₂ n`.
* **Entry** (`sr2lvkdEnt`): the grouping of `n_j = ⌈λ_j Lr / M⌉` copies,
  `Lr = n (1 + η/σ) + (2 nb + 4)/σ` (`sr2lnk_group`).
* **Frame** `sr2lvgFrame (G.par word) ent t π`; **tuples** `sr2lvtTups` with the labelling
  `sr2lvlLab` and per-block crossings `sig = [σ_j(X_{λ₁}, X_{λ₂})]`; no tuples if
  `numR = 0` or `numJ = 0` (no edges).
* **Estimator** (`sr2lvePeC`, `D = 1`), **rational** (the RAM evaluates it with exact integer
  arithmetic): alternatives `α < L.na 0`, local factor
  `T α X₁ X₂ = Π_j θ(u_{jα}, n)^{σ_j(X₁, X₂)}` with `θ(u, n) = ⌈2^{−u}(n+1)²⌉/(n+1)² ≥ 2^{−u}`
  (`sr2lvkdTheta`), integer pair weight
  `wt λ₁ λ₂ = 2^{⌈(R+B−k)(n+1)⌉} + 2^{MF+MO}(⌊numR / 2^{MF+MO}⌋ + 1) 2^{⌈(B−k)(n+1)⌉} + mass(λ₁)`
  (`mass λ` = donor mass of tag `λ`; rates of `S.st xs`). Times `N^A` it bounds the pair's
  moment (`N^r ≤ 2^{⌈r(n+1)⌉}`, `N^{−u σ/n} ≤ 2^{−uσ} ≤ θ^σ`).
* **Tile**: `(R + η, A − X + η, B − G + η)` rounded up on the grid `η ℕ` (capped), index `si`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Subsets in rank order -/

/-- The `k`-subsets of `range n`: first those without `n − 1`, then those with it. -/
def sr2lvkdSubs : ℕ → ℕ → List (Finset ℕ)
  | 0, 0 => [∅]
  | 0, _ + 1 => []
  | _ + 1, 0 => [∅]
  | n + 1, k + 1 => sr2lvkdSubs n (k + 1) ++ (sr2lvkdSubs n k).map (insert n)

/-- The `k`-subset of `range n` of rank `r mod C(n, k)`. -/
def sr2lvkdUnrank (n k r : ℕ) : Finset ℕ := (sr2lvkdSubs n k).getD (r % n.choose k) ∅

/-- The offset of block `j` among blocks of widths `w`. -/
def sr2lvkdOff {nb : ℕ} (w : Fin nb → ℕ) (j : Fin nb) : ℕ := ∑ i ∈ univ.filter (· < j), w i

/-- A union of shifted per-block subsets. -/
def sr2lvkdU {nb : ℕ} (w : Fin nb → ℕ) (A : Fin nb → Finset ℕ) : Finset ℕ :=
  univ.biUnion fun j => (A j).image (· + sr2lvkdOff w j)

/-- Share `i` of `a` split into `c` near-equal parts: `⌊(i+1)a/c⌋ − ⌊ia/c⌋`. -/
def sr2lvkdPart (a c i : ℕ) : ℕ := (i + 1) * a / c - i * a / c

/-- Cell widths of a section with `m` targets and `f` sources cut into `c` cells. -/
def sr2lvkdCw (m f c : ℕ) (i : Fin c) : ℕ := sr2lvkdPart m c i + sr2lvkdPart f c i

/-- The forbidden subset of cell `i` (local slots): the `sr2lvkdPart f c i`-subset of rank
`Y / 2^{off_i} mod 2^{w_i}` (mod the binomial). -/
def sr2lvkdCell (m f c Y : ℕ) (i : Fin c) : Finset ℕ :=
  sr2lvkdUnrank (sr2lvkdCw m f c i) (sr2lvkdPart f c i)
    (Y / 2 ^ sr2lvkdOff (sr2lvkdCw m f c) i % 2 ^ sr2lvkdCw m f c i)

/-- **A cut section's forbidden set**: cell `i` occupies slots `[off_i, off_i + w_i)`. -/
def sr2lvkdCells (m f c Y : ℕ) : Finset ℕ :=
  sr2lvkdU (sr2lvkdCw m f c) (sr2lvkdCell m f c Y)

/-! ## 2. Section geometry -/

/-- Per-block section widths and tag bits of one instance. -/
structure Sr2lvkdGeo (nb : ℕ) where
  mF : Fin nb → ℕ
  fF : Fin nb → ℕ
  mO : Fin nb → ℕ
  fO : Fin nb → ℕ
  nK : ℕ
  /-- Every section is cut into `nc + 1` cells (constant-size subset digits: the estimator's
  conditional means factor over cells). -/
  nc : ℕ

namespace Sr2lvkdGeo

variable {nb : ℕ} (G : Sr2lvkdGeo nb)

def wF (j : Fin nb) : ℕ := G.mF j + G.fF j
def wO (j : Fin nb) : ℕ := G.mO j + G.fO j
def offF (j : Fin nb) : ℕ := ∑ i ∈ univ.filter (· < j), G.wF i
def offO (j : Fin nb) : ℕ := ∑ i ∈ univ.filter (· < j), G.wO i
def NF : ℕ := ∑ j, G.wF j
def NO : ℕ := ∑ j, G.wO j
def FF : ℕ := ∑ j, G.fF j
def FO : ℕ := ∑ j, G.fO j
/-- Bits per tag word. -/
def Bt : ℕ := G.NF + G.NO
/-- Number of tags. -/
def nT : ℕ := 2 ^ G.nK

/-- Block `j`'s fixed forbidden set (local slots) of tag word `X`. -/
def secF (X : ℕ) (j : Fin nb) : Finset ℕ :=
  sr2lvkdCells (G.mF j) (G.fF j) (G.nc + 1) (X / 2 ^ G.offF j)

/-- Block `j`'s omitted forbidden set (local slots) of tag word `X`. -/
def secO (X : ℕ) (j : Fin nb) : Finset ℕ :=
  sr2lvkdCells (G.mO j) (G.fO j) (G.nc + 1) (X / 2 ^ (G.NF + G.offO j))

/-- The fixed forbidden set (global slots). -/
def SF (X : ℕ) : Finset ℕ := univ.biUnion fun j => (G.secF X j).image (· + G.offF j)

/-- The omitted forbidden set (global slots). -/
def SO (X : ℕ) : Finset ℕ := univ.biUnion fun j => (G.secO X j).image (· + G.offO j)

/-- Crossing count of block `j` from tag word `X₁` (donor) to `X₂` (receiver). -/
def sigJ (X₁ X₂ : ℕ) (j : Fin nb) : ℕ :=
  (G.secF X₁ j \ G.secF X₂ j).card + (G.secO X₁ j \ G.secO X₂ j).card

/-- The per-block crossing counts. -/
def sig (X₁ X₂ : ℕ) : List ℕ := List.ofFn (G.sigJ X₁ X₂)

/-- Crossing count of cell `c` of block `j` (fixed plus omitted section); `Σ_c sigC = sigJ`
(`Sr2lvkdGeo.sigC_sum`, ModSr2LayVisKindFamGeo). -/
def sigC (X₁ X₂ : ℕ) (j : Fin nb) (c : Fin (G.nc + 1)) : ℕ :=
  (sr2lvkdCell (G.mF j) (G.fF j) (G.nc + 1) (X₁ / 2 ^ G.offF j) c \
      sr2lvkdCell (G.mF j) (G.fF j) (G.nc + 1) (X₂ / 2 ^ G.offF j) c).card +
    (sr2lvkdCell (G.mO j) (G.fO j) (G.nc + 1) (X₁ / 2 ^ (G.NF + G.offO j)) c \
      sr2lvkdCell (G.mO j) (G.fO j) (G.nc + 1) (X₂ / 2 ^ (G.NF + G.offO j)) c).card

/-- The bit geometry under the tag words `word`. -/
def par (word : ℕ → ℕ) : Sr2lvgPar :=
  ⟨G.nK, G.NF, G.FF, G.NO, G.FO, fun l => G.SF (word l), fun l => G.SO (word l)⟩

end Sr2lvkdGeo

/-! ## 3. The menu -/

/-- The product record of block `j`. -/
def sr2lvkdProd (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (j : Fin L.nb) : Sr2ProductRec :=
  (W j).prod (L.blk j).s (L.blk j).w (L.blk j).d

/-- The template of block `j` (one copy). -/
def sr2lvkdTy (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (j : Fin L.nb) : IncFactor :=
  sr2lvcFactor (W j) (L.blk j).s (L.blk j).w (L.blk j).d 1

/-- The base: a common denominator of all product axes. -/
def sr2lvkdM (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ :=
  ∏ j, ((sr2lvkdProd L W j).l.den * (sr2lvkdProd L W j).u.den * (sr2lvkdProd L W j).c.den)

/-- The grouping constant. -/
noncomputable def sr2lvkdK (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ :=
  ⌈4 * (∑ j, (sr2lvkdTy L W j).price) / (sr2LSlack : ℝ)⌉₊ + 1

/-- Copies bound `B = 2K + nb`. -/
noncomputable def sr2lvkdB (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ :=
  2 * sr2lvkdK L W + L.nb

/-- **The menu** of the dense visible route. -/
noncomputable def sr2lvkdMenu (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) :
    List (List IncFactor × ℕ) :=
  sr2itMenu (sr2lvkdTy L W) (sr2lvkdB L W) (sr2lvkdM L W)

/-! ## 4. One instance -/

/-- The parameters `xs`. -/
def sr2lvkdXs (N : ℕ) (es : List ℕ) : List ℚ := es.map (srExchRate N)

/-- The section geometry of an instance. -/
def sr2lvkdGeoOf (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (N : ℕ) (es : List ℕ) :
    Sr2lvkdGeo L.nb where
  mF j := ⌊L.lam (sr2lvkdXs N es) j * (W j).m * (Nat.log2 N : ℚ)⌋₊
  fF j := ⌊L.lam (sr2lvkdXs N es) j * (W j).f * (Nat.log2 N : ℚ)⌋₊
  mO j := ⌊L.lam (sr2lvkdXs N es) j * ((L.blk j).s.R - (W j).m) * (Nat.log2 N : ℚ)⌋₊
  fO j := ⌊L.lam (sr2lvkdXs N es) j * (W j).o * (Nat.log2 N : ℚ)⌋₊
  nK := ⌊L.k (sr2lvkdXs N es) * (Nat.log2 N : ℚ)⌋₊
  nc := Nat.log2 N / (Nat.log2 (Nat.log2 N) + 1)

/-- The total bit length `Lr = n (1 + η/σ) + (2 nb + 4)/σ` of the tensor power. -/
noncomputable def sr2lvkdLr (L : Sr2LaySpec) (η : ℚ) (N : ℕ) : ℝ :=
  ((Nat.log2 N : ℚ) * (1 + η / sr2LSlack) + (2 * L.nb + 4) / sr2LSlack : ℚ)

/-- Real copies per block type. -/
noncomputable def sr2lvkdNs (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : Fin L.nb → ℕ :=
  sr2lnkNs (fun j => ((L.lam (sr2lvkdXs N es) j : ℚ) : ℝ)) (sr2lvkdLr L η N) (sr2lvkdM L W)

/-- The repetitions `t`. -/
noncomputable def sr2lvkdT (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : ℕ :=
  sr2itRep (sr2lvkdK L W) (∑ j, sr2lvkdNs L W η N es j)

/-- The copies per mixed block. -/
noncomputable def sr2lvkdKs (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : Fin L.nb → ℕ :=
  fun j => sr2itCopies (sr2lvkdT L W η N es) (sr2lvkdNs L W η N es j)

/-- **The menu entry** of an instance. -/
noncomputable def sr2lvkdEnt (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : List IncFactor × ℕ :=
  (sr2itFactors (sr2lvkdTy L W) (sr2lvkdKs L W η N es), sr2lvkdM L W)

/-! ## 5. The estimator data -/


/-- The local factor of alternative `α` (rational, dyadic, per cell):
`Π_j Π_cells 2^{−⌊u_{jα} σ_{j,c}⌋}`. It is `≥ 2^{−u σ}` and `≤ 2^{−u σ} 2^{nb (nc + 1)}`
(`u ≥ 0`); `N` is unused (kept for the interface). -/
noncomputable def sr2lvkdTq (L : Sr2LaySpec) (G : Sr2lvkdGeo L.nb) (_N α X₁ X₂ : ℕ) : ℚ :=
  ∏ j, ∏ c : Fin (G.nc + 1), (2 : ℚ) ^ (-⌊(L.alt j 0 α).u * (G.sigC X₁ X₂ j c : ℚ)⌋)

/-- The local factor as a real. -/
noncomputable def sr2lvkdT0 (L : Sr2LaySpec) (G : Sr2lvkdGeo L.nb) (N α X₁ X₂ : ℕ) : ℝ :=
  (sr2lvkdTq L G N α X₁ X₂ : ℝ)

/-- The donor mass of tag `λ`. -/
def sr2lvkdMass {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (nK l : ℕ) : ℕ :=
  ∑ v : Fin numR, ∑ j : Fin numJ, if (π j).val % 2 ^ nK = l then (inst.L v j).card else 0

/-- `2^{⌈r (log₂ N + 1)⌉}`, an integer upper bound of `N^r` (`r ≥ 0`). -/
def sr2lvkdPw (N : ℕ) (r : ℚ) : ℕ := 2 ^ ⌈r * ((Nat.log2 N : ℚ) + 1)⌉₊

/-- The pair weight (an integer; the true weight divided by `N^A`): rows and padding of the
pair's tuples `(N^R + 2^{MF+MO}(⌊numR/2^{MF+MO}⌋ + 1)) N^{B−k}`, rounded up through `sr2lvkdPw`,
plus the donor tag's mass. -/
def sr2lvkdWq (S : Sr2NodeSpec) (L : Sr2LaySpec) (G : Sr2lvkdGeo L.nb) (N : ℕ)
    (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (l₁ _l₂ : ℕ) : ℕ :=
  sr2lvkdPw N ((S.st (sr2lvkdXs N es)).R + (S.st (sr2lvkdXs N es)).B - L.k (sr2lvkdXs N es)) +
    2 ^ (G.NF - G.FF + (G.NO - G.FO)) * (numR / 2 ^ (G.NF - G.FF + (G.NO - G.FO)) + 1) *
      sr2lvkdPw N ((S.st (sr2lvkdXs N es)).B - L.k (sr2lvkdXs N es)) +
    sr2lvkdMass inst π G.nK l₁

/-- The pair weight as a real. -/
noncomputable def sr2lvkdWt (S : Sr2NodeSpec) (L : Sr2LaySpec) (G : Sr2lvkdGeo L.nb) (N : ℕ)
    (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (l₁ l₂ : ℕ) : ℝ :=
  (sr2lvkdWq S L G N es inst π l₁ l₂ : ℝ)

/-! ## 6. Histogram tiles -/

/-- The grid step (`η`, or `1` if `η ≤ 0`). -/
def sr2lvkdStep (η : ℚ) : ℚ := if 0 < η then η else 1

/-- Grid cap. -/
def sr2lvkdCap (η : ℚ) : ℕ := ⌈5 / sr2lvkdStep η⌉₊

/-- Grid index of a rate (rounded up, capped). -/
def sr2lvkdIdx (η x : ℚ) : ℕ := min ⌈x / sr2lvkdStep η⌉₊ (sr2lvkdCap η)

/-- The grid value of an index. -/
def sr2lvkdVal (η : ℚ) (i : ℕ) : ℚ := ((i : ℚ) + 1) * sr2lvkdStep η


/-- The tile index of the rates `(r, i, c)`. -/
def sr2lvkdSi (η r i c : ℚ) : ℕ :=
  (sr2lvkdIdx η r * (sr2lvkdCap η + 1) + sr2lvkdIdx η i) * (sr2lvkdCap η + 1) + sr2lvkdIdx η c

/-- The tile of the rates `(r, i, c)`. -/
def sr2lvkdTile (η r i c : ℚ) : ℚ × ℚ × ℚ :=
  (sr2lvkdVal η (sr2lvkdIdx η r), sr2lvkdVal η (sr2lvkdIdx η i), sr2lvkdVal η (sr2lvkdIdx η c))

/-- The histogram rates of an instance: `(R + η, A − X + η, B − G + η)`. -/
def sr2lvkdHist (S : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ) : ℚ × ℚ × ℚ :=
  ((S.st (sr2lvkdXs N es)).R + η, (S.st (sr2lvkdXs N es)).A - (S.st (sr2lvkdXs N es)).X + η,
    (S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η)

/-! ## 7. The family -/

/-- **The dense visible family** on one instance. -/
noncomputable def sr2lvkdFamAt (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (η : ℚ) (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) : Sr2lcFam numR numJ w nP :=
  let G := sr2lvkdGeoOf L W N es
  let ent := sr2lvkdEnt L W η N es
  let t := sr2lvkdT L W η N es
  let A := range (L.na 0)
  let wt := sr2lvkdWt S L G N es inst π
  let T := sr2lvkdT0 L G N
  let H := sr2lvkdHist S η N es
  { nd := G.nT * G.Bt
    rad := 2
    nPv := nP
    hPv := le_rfl
    frame := fun φ => sr2lvgFrame (G.par (sr2lveWordN φ)) ent t (numR := numR) π
    tups := fun φ ξ => if h : 0 < numR ∧ 0 < numJ then
        sr2lvtTups inst π (sr2lvgFrame (G.par (sr2lveWordN φ)) ent t (numR := numR) π) rd ξ
          (sr2lvlLab (G.par (sr2lveWordN φ))
            (fun l₁ l₂ => G.sig (sr2lveWordN φ l₁) (sr2lveWordN φ l₂)) π ⟨0, h.1⟩ ⟨0, h.2⟩)
      else []
    etup := fun φ x => if h : 0 < numR ∧ 0 < numJ then
        (sr2lvlLab (G.par (sr2lveWordN φ))
          (fun l₁ l₂ => G.sig (sr2lveWordN φ l₁) (sr2lveWordN φ l₂)) π ⟨0, h.1⟩ ⟨0, h.2⟩).etup x
      else 0
    pe := sr2lvePeC G.nT G.Bt 1 A id wt T
    peB := sr2lvePeC G.nT G.Bt 1 A id wt T []
    si := sr2lvkdSi η H.1 H.2.1 H.2.2
    tile := sr2lvkdTile η H.1 H.2.1 H.2.2 }

/-- **The dense visible family map** `sr2lvkdFam S L W : ℚ → Sr2lcFamMap`. -/
noncomputable def sr2lvkdFam (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) :
    ℚ → Sr2lcFamMap :=
  fun η N es _ _ _ _ _ inst π rd => sr2lvkdFamAt S L W η N es inst π rd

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
# W16(d) nested kind: the moment of the nested labelling, pair by pair (`ModSr2LayNestedKindLinkPair`)

Prefix `sr2lnkpr`.

* `sr2lnkpr_theta_*`: `2^{−u} ≤ θ(u, n) ≤ 1` for `u ≥ 0` (`sr2lvkdTheta`).
* `sr2lnkpr_card_fiber`, `sr2lnkpr_regroup`: generic regrouping of a sum over list indices by a
  key of the entries.
-/

set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. The rational power base -/




/-! ## 2. Regrouping a sum over list indices -/

theorem sr2lnkpr_card_fiber {β : Type*} (T : List β) (d : β) (q : β → Prop) [DecidablePred q] :
    ((range T.length).filter fun τ => q (T.getD τ d)).card = T.countP (fun b => decide (q b)) := by
  induction T with
  | nil => simp
  | cons a T ih =>
    rw [card_filter, List.length_cons, sum_range_succ', List.countP_cons, ← ih, card_filter]
    simp

/-- **Regrouping**: a sum over the indices of `T` whose key satisfies `P` is a sum over keys
of the fiber sums. -/
theorem sr2lnkpr_regroup {β κ : Type*} [DecidableEq κ] (T : List β) (d : β) (pr : β → κ)
    (P : κ → Prop) [DecidablePred P] (G : ℕ → ℝ) (B : κ → ℝ)
    (hB : ∀ k ∈ T.map pr, P k →
      ∑ τ ∈ (range T.length).filter (fun τ => pr (T.getD τ d) = k), G τ ≤ B k) :
    ∑ τ ∈ (range T.length).filter (fun τ => P (pr (T.getD τ d))), G τ ≤
      ∑ k ∈ ((T.map pr).toFinset).filter P, B k := by
  have hmaps : ∀ τ ∈ (range T.length).filter (fun τ => P (pr (T.getD τ d))),
      pr (T.getD τ d) ∈ ((T.map pr).toFinset).filter P := by
    intro τ hτ
    rw [mem_filter, mem_range] at hτ
    rw [mem_filter, List.mem_toFinset]
    refine ⟨List.mem_map.2 ⟨T.getD τ d, ?_, rfl⟩, hτ.2⟩
    rw [List.getD_eq_getElem _ _ hτ.1]
    exact List.getElem_mem _
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun k hk => ?_
  rw [mem_filter, List.mem_toFinset] at hk
  refine le_of_eq_of_le ?_ (hB k hk.1 hk.2)
  rw [filter_filter]
  refine sum_congr (filter_congr fun τ _ => ?_) fun _ _ => rfl
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨h ▸ hk.2, h⟩

theorem sr2lnkpr_filter_decide {κ : Type*} (s : Finset κ) (P : κ → Prop) [DecidablePred P] :
    s.filter (fun m => decide (P m) = true) = s.filter P := by
  simp

/-- A sum over the distinct entries of a list with counted weights is the list sum. -/
theorem sr2lnkpr_toFinset_le {κ : Type*} [DecidableEq κ] (l : List κ) (P : κ → Prop)
    [DecidablePred P] (X : κ → ℝ) (Y : κ → ℝ) (hX : ∀ k ∈ l, P k → X k ≤ (l.countP fun a => decide (a = k)) * Y k) :
    ∑ k ∈ (l.toFinset).filter P, X k ≤ ((l.filter fun k => decide (P k)).map Y).sum := by
  rw [Finset.sum_list_map_count, List.toFinset_filter, sr2lnkpr_filter_decide]
  apply Finset.sum_le_sum
  intro k hk
  rw [mem_filter, List.mem_toFinset] at hk
  have hP : P k := by simpa using hk.2
  rw [List.count_filter (by simpa using hP), nsmul_eq_mul, List.count_eq_countP]
  have e : (List.countP (fun a => a == k) l) = l.countP (fun a => decide (a = k)) :=
    List.countP_congr (fun a _ => by simp)
  rw [e]; exact hX k hk.1 hP


/-! ## 3. The nested labelling: tuples regrouped by pairs -/

section Pairs

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)

/-- The pair `(b, λ, κ)` of a tuple `(b, λ, κ, z)`. -/
def sr2lnkprPr (e : Bool × ℕ × ℕ × ℕ) : Bool × ℕ × ℕ := (e.1, e.2.1, e.2.2.1)

/-- **The tuples of one pair** have distinct `z < 2^{|Q ∖ P|}`, so there are at most
`2^{|Q ∖ P|}` of them. -/
theorem sr2lnkpr_trips_fiber {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (k : Bool × ℕ × ℕ) :
    (sr2lnktTrips Γ t fp Y inst π F).countP (fun e => decide (sr2lnkprPr e = k)) ≤
      2 ^ (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card := by
  set T := sr2lnktTrips Γ t fp Y inst π F
  set l := T.filter (fun e => decide (sr2lnkprPr e = k))
  have hnd : l.Nodup := (sr2lnkt_trips_nodup Γ t fp Y inst π F).filter _
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnd, ← card_range
    (2 ^ (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card)]
  refine card_le_card_of_injOn (fun e => e.2.2.2) (fun e he => ?_) (fun e he e' he' h => ?_)
  · rw [coe_range, Set.mem_Iio]
    rw [List.coe_toFinset, Set.mem_setOf_eq, List.mem_filter] at he
    obtain ⟨he, hk⟩ := he
    obtain ⟨x, -, rfl⟩ := (sr2lnkt_trips_mem_iff Γ t fp Y inst π F).1 he
    have hk' : sr2lnkprPr (sr2lnktEdgeT Γ t fp Y π x) = k := of_decide_eq_true hk
    subst hk'
    exact sr2lvg_pack_lt _ _
  · have h1 : sr2lnkprPr e = k :=
      of_decide_eq_true (List.mem_filter.1 (List.mem_toFinset.1 (Finset.mem_coe.1 he))).2
    have h2 : sr2lnkprPr e' = k :=
      of_decide_eq_true (List.mem_filter.1 (List.mem_toFinset.1 (Finset.mem_coe.1 he'))).2
    obtain ⟨b, l, κ, z⟩ := e
    obtain ⟨b', l', κ', z'⟩ := e'
    simp only [sr2lnkprPr] at h1 h2 h
    rw [← h2] at h1
    simp only [Prod.mk.injEq] at h1
    rw [h1.1, h1.2.1, h1.2.2, h]

/-- The pair of every tuple of the instance frame is a listed pair. -/
theorem sr2lnkpr_trips_pr {numR numI numJ w nP nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) :
    (sr2lnktTrips Γ t fp Y inst π (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis)).map
      sr2lnkprPr ⊆ sr2lnktPairs Γ t Y := by
  intro k hk
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
  obtain ⟨x, hx, rfl⟩ := (sr2lnkt_trips_mem_iff Γ t fp Y inst π _).1 he
  obtain ⟨-, -, hne⟩ := sr2lnkt_edge Γ t fp inst π hx
  set a₁ := (π x.2.1).val
  set a := x.2.2.2.val
  show (sr2lnktB Γ Y (Γ.tag t a₁) (Γ.tag t a), Γ.tag t a₁, sr2lnktK Γ Y (Γ.tag t a₁) (Γ.tag t a)) ∈
    sr2lnktPairs Γ t Y
  unfold sr2lnktPairs sr2lnktK sr2lnktB
  by_cases hf : Y.fam (Γ.tag t a) = Y.fam (Γ.tag t a₁)
  · simp only [hf, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨_, sr2lnkt_tag_mem Γ t a₁, ?_⟩)
    refine List.mem_map.2 ⟨Γ.tag t a, ?_, rfl⟩
    simp [sr2lnkt_tag_mem Γ t a, hf, hne]
  · simp only [hf, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨_, sr2lnkt_tag_mem Γ t a₁, ?_⟩)
    refine List.mem_map.2 ⟨Y.fam (Γ.tag t a), ?_, rfl⟩
    simp only [List.mem_filter, List.mem_dedup, List.mem_map, bne_iff_ne, ne_eq]
    exact ⟨⟨_, sr2lnkt_tag_mem Γ t a, rfl⟩, hf⟩

/-- The donor mass of tag `λ`. -/
def sr2lnkprMass {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) (l : ℕ) : ℕ :=
  ∑ D ∈ (univ : Finset (Fin numR × Fin numJ)).filter (fun D => Γ.tag t (π D.2).val = l),
    (inst.L D.1 D.2).card

/-- Population of a pair. -/
def sr2lnkprPop (pIn pOut : ℕ) (k : Bool × ℕ × ℕ) : ℕ := if k.1 then pOut else pIn

/-- The per-pair bound before simplification:
`N^{A0+B0} Π θ^σ (2^{|Q∖P|}(N^{R0} 2^{−Σσ} + cR) + N^{−B0} mass(λ))`. -/
noncomputable def sr2lnkprPB (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (p : ℕ)
    (θ : Fin L.nb → ℝ) (σ : List ℕ) (zc cR m : ℕ) : ℝ :=
  (N : ℝ) ^ ((((sr2stChild S L N es [] p false).A + (sr2stChild S L N es [] p false).B : ℚ)) : ℝ) *
    (∏ j, θ j ^ σ.getD j 0) *
    ((2 : ℝ) ^ zc * ((N : ℝ) ^ (((sr2stChild S L N es [] p false).R : ℚ) : ℝ) *
        (2 : ℝ) ^ (-(σ.sum : ℝ)) + cR) +
      m * (N : ℝ) ^ (-(((sr2stChild S L N es [] p false).B : ℚ) : ℝ)))

theorem sr2lnkpr_PB_nonneg (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (p : ℕ)
    (θ : Fin L.nb → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (σ : List ℕ) (zc cR m : ℕ) :
    0 ≤ sr2lnkprPB S L N es p θ σ zc cR m := by
  unfold sr2lnkprPB
  have : 0 ≤ ∏ j, θ j ^ σ.getD j 0 := prod_nonneg fun j _ => pow_nonneg (hθ0 j) _
  positivity

theorem sr2lnkpr_list_sum_eq (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (G : ℕ → ℝ) :
    (((List.range n).filter fun τ => decide (P τ)).map G).sum =
      ∑ τ ∈ (range n).filter P, G τ := by
  rw [Finset.sum_filter, Finset.sum_range, ← List.sum_ofFn]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      List.ofFn_succ', List.sum_concat]
    by_cases h : P n <;> simp [h]

theorem sr2lnkpr_fib_alg (fib : Finset ℕ) (m : ℕ → ℝ) (E X cR Nb Pt M zc : ℝ) (hE : 0 ≤ E)
    (hNb : 0 ≤ Nb) (hPt : 0 ≤ Pt) (hX : 0 ≤ X + cR) (hcard : (fib.card : ℝ) ≤ zc)
    (hm : ∑ τ ∈ fib, m τ ≤ M) :
    ∑ τ ∈ fib, E * (X + cR + m τ * Nb) * Pt ≤ E * Pt * (zc * (X + cR) + M * Nb) := by
  calc ∑ τ ∈ fib, E * (X + cR + m τ * Nb) * Pt
      = ∑ τ ∈ fib, (E * (X + cR) * Pt + (E * Nb * Pt) * m τ) :=
        sum_congr rfl fun _ _ => by ring
    _ = (fib.card : ℝ) * (E * (X + cR) * Pt) + (E * Nb * Pt) * ∑ τ ∈ fib, m τ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    _ ≤ zc * (E * (X + cR) * Pt) + (E * Nb * Pt) * M := by
        have h2 : 0 ≤ E * Nb * Pt := by positivity
        have h3 : 0 ≤ E * (X + cR) * Pt := by positivity
        nlinarith
    _ = _ := by ring

/-- **The moment of the nested labelling, pair by pair.** -/
theorem sr2lnkpr_moment_pairs (S : Sr2NodeSpec) (L : Sr2LaySpec) {N : ℕ} (hN : 2 ≤ N)
    (es : List ℕ) {numR numI numJ w nP nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w)) (pIn pOut p α : ℕ)
    (θ : Fin L.nb → ℝ) (hu : ∀ j, 0 ≤ (L.alt j p α).u)
    (hθ : ∀ j, (2 : ℝ) ^ (-((L.alt j p α).u : ℝ)) ≤ θ j) :
    sr2lcMoment S L N es (sr2ltmTups inst π (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis)
        rd ξ (sr2lnktLab Γ t fp Y inst π (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis)
          pIn pOut nP) nP) p α ≤
      (((sr2lnktPairs Γ t Y).filter fun k => decide (sr2lnkprPop pIn pOut k = p)).map fun k =>
        sr2lnkprPB S L N es p θ (sr2lnktSig Γ t fp Y k.1 k.2.1 k.2.2)
          (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card
          (2 ^ (sr2lnktRS Γ t fp Y k.1 k.2.1 k.2.2).card * (numR / Γ.PV t + 1))
          (sr2lnkprMass Γ t inst π k.2.1)).sum := by
  have hθ0 : ∀ j, 0 ≤ θ j := fun j => le_trans (by positivity) (hθ j)
  refine (sr2lnkm_moment_le S L hN es inst π _ rd ξ _ nP p α θ hu hθ).trans ?_
  set F := sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis
  set T := sr2lnktTrips Γ t fp Y inst π F
  set lab := sr2lnktLab Γ t fp Y inst π F pIn pOut nP
  have hnT : lab.nT = T.length := rfl
  have hpop : ∀ τ, lab.pop τ = sr2lnkprPop pIn pOut (sr2lnkprPr (T.getD τ (false, 0, 0, 0))) :=
    fun τ => rfl
  rw [sr2lnkpr_list_sum_eq, hnT]
  simp only [hpop]
  refine (sr2lnkpr_regroup T (false, 0, 0, 0) sr2lnkprPr (fun k => sr2lnkprPop pIn pOut k = p) _
    (fun k => sr2lnkprPB S L N es p θ
      (sr2lnktSig Γ t fp Y k.1 k.2.1 k.2.2) (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card
      (2 ^ (sr2lnktRS Γ t fp Y k.1 k.2.1 k.2.2).card * (numR / Γ.PV t + 1))
      (sr2lnkprMass Γ t inst π k.2.1)) ?_).trans ?_
  · intro k hk hP
    set fib := (range T.length).filter
      (fun τ => sr2lnkprPr (T.getD τ (false, 0, 0, 0)) = k) with hfib
    have hcard : (fib.card : ℝ) ≤ 2 ^ (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card := by
      have h1 := sr2lnkpr_card_fiber T (false, 0, 0, 0) (fun e => sr2lnkprPr e = k)
      rw [hfib, h1]
      exact_mod_cast sr2lnkpr_trips_fiber Γ t fp Y inst π F k
    have hmass : ∑ τ ∈ fib, ((sr2ltmTup inst π F rd ξ lab nP τ).lMass : ℝ) ≤
        (sr2lnkprMass Γ t inst π k.2.1 : ℝ) := by
      have h := sr2lnkt_mass_pair Γ t fp Y inst π (nP := nP) F rd ξ pIn pOut k.1 k.2.1 k.2.2
      have he : fib = (range (sr2lnktTrips Γ t fp Y inst π F).length).filter (fun τ =>
          (sr2lnktTr Γ t fp Y inst π F τ).1 = k.1 ∧ (sr2lnktTr Γ t fp Y inst π F τ).2.1 = k.2.1 ∧
            (sr2lnktTr Γ t fp Y inst π F τ).2.2.1 = k.2.2) := by
        rw [hfib]
        refine filter_congr fun τ _ => ?_
        obtain ⟨b, l, κ⟩ := k
        simp only [sr2lnkprPr, sr2lnktTr, Prod.mk.injEq]; rfl
      rw [he]
      exact_mod_cast h
    have hterm : ∀ τ ∈ fib, sr2lnkmBd S L N es p θ (lab.sig τ) (lab.cR τ)
        (sr2ltmTup inst π F rd ξ lab nP τ).lMass =
        sr2lnkmBd S L N es p θ (sr2lnktSig Γ t fp Y k.1 k.2.1 k.2.2)
          (2 ^ (sr2lnktRS Γ t fp Y k.1 k.2.1 k.2.2).card * (numR / Γ.PV t + 1))
          (sr2ltmTup inst π F rd ξ lab nP τ).lMass := by
      intro τ hτ
      have h := (mem_filter.1 hτ).2
      rw [← h]; rfl
    rw [sum_congr rfl hterm]
    unfold sr2lnkmBd sr2lnkprPB
    have hE : 0 ≤ (N : ℝ) ^ ((((sr2stChild S L N es [] p false).A +
      (sr2stChild S L N es [] p false).B : ℚ)) : ℝ) := by positivity
    have hNb : 0 ≤ (N : ℝ) ^ (-(((sr2stChild S L N es [] p false).B : ℚ) : ℝ)) := by positivity
    have hPt : 0 ≤ ∏ j, θ j ^ (sr2lnktSig Γ t fp Y k.1 k.2.1 k.2.2).getD j 0 :=
      prod_nonneg fun j _ => pow_nonneg (hθ0 j) _
    have hm0 : (0 : ℝ) ≤ (sr2lnkprMass Γ t inst π k.2.1 : ℝ) := Nat.cast_nonneg _
    have hX : (0 : ℝ) ≤ (N : ℝ) ^ (((sr2stChild S L N es [] p false).R : ℚ) : ℝ) *
        (2 : ℝ) ^ (-((sr2lnktSig Γ t fp Y k.1 k.2.1 k.2.2).sum : ℝ)) +
        (((2 ^ (sr2lnktRS Γ t fp Y k.1 k.2.1 k.2.2).card * (numR / Γ.PV t + 1) : ℕ)) : ℝ) := by
      positivity
    exact sr2lnkpr_fib_alg fib _ _ _ _ _ _ _ _ hE hNb hPt hX hcard hmass
  · have hPB : ∀ k : Bool × ℕ × ℕ, 0 ≤ sr2lnkprPB S L N es p θ (sr2lnktSig Γ t fp Y k.1 k.2.1 k.2.2)
        (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card
        (2 ^ (sr2lnktRS Γ t fp Y k.1 k.2.1 k.2.2).card * (numR / Γ.PV t + 1))
        (sr2lnkprMass Γ t inst π k.2.1) := fun k => sr2lnkpr_PB_nonneg S L N es p θ hθ0 _ _ _ _
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _
      (t := (sr2lnktPairs Γ t Y).toFinset) ?_) fun k _ _ =>
      hPB k).trans ?_
    · intro k hk
      rw [List.mem_toFinset] at hk ⊢
      exact sr2lnkpr_trips_pr Γ t fp Y inst π hk
    · refine sr2lnkpr_toFinset_le _ _ _ _ fun k hk _ => ?_
      have hc : (1 : ℝ) ≤ ((sr2lnktPairs Γ t Y).countP fun a => decide (a = k) : ℕ) := by
        have : 0 < (sr2lnktPairs Γ t Y).countP fun a => decide (a = k) :=
          List.countP_pos_iff.2 ⟨k, hk, by simp⟩
        exact_mod_cast this
      nlinarith [hPB k]

end Pairs

/-! ## 4. The crossing product over blocks -/

theorem sr2lnkpr_lprod (n : ℕ) (f : ℕ → ℝ) : ((List.range n).map f).prod = ∏ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, prod_range_succ]; simp

theorem sr2lnkpr_prod_flatMap {α β : Type*} (g : α → List β) (f : β → ℝ) :
    ∀ l : List α, ((l.flatMap g).map f).prod = (l.map fun a => ((g a).map f).prod).prod
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.map_append, List.prod_append, sr2lnkpr_prod_flatMap g f l]
    simp

section Blocks

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent)

theorem sr2lnkpr_blocks_prod (t : ℕ) (f : ℕ × ℕ × ℕ → ℝ) :
    ((sr2lnkecBlocks Γ t).map f).prod =
      ∏ s ∈ range t, ∏ g ∈ range (sr2lnklG ent), ∏ c ∈ range (Γ.ks g), f (s, g, c) := by
  unfold sr2lnkecBlocks
  rw [sr2lnkpr_prod_flatMap, ← sr2lnkpr_lprod]
  congr 1; refine List.map_congr_left fun s _ => ?_
  rw [sr2lnkpr_prod_flatMap, ← sr2lnkpr_lprod]
  congr 1; refine List.map_congr_left fun g _ => ?_
  rw [List.map_map, ← sr2lnkpr_lprod]; rfl

/-- **The crossing product over blocks**: if every block's factor `F β` bounds `θ_g` to the
block's fixed plus omitted crossing of `A`, then `Π_j θ_j^{|A ∩ group j|} ≤ Π_β F β`. -/
theorem sr2lnkpr_prod_blocks {nb : ℕ} (hG : sr2lnklG ent = nb) {t : ℕ} (A : Finset ℕ)
    (hA : ∀ p ∈ A, (Γ.nktS p < t ∧ Γ.nktG p < sr2lnklG ent ∧ Γ.nktC p < Γ.ks (Γ.nktG p)) ∧
      (Γ.nktK p = 0 ∨ Γ.nktK p = 1))
    (θ : ℕ → ℝ) (h0 : ∀ g, 0 ≤ θ g) (F : ℕ × ℕ × ℕ → ℝ)
    (hF : ∀ s < t, ∀ g < sr2lnklG ent, ∀ c < Γ.ks g,
      θ g ^ ((sr2lnkbrPart Γ s g c 0 A).card + (sr2lnkbrPart Γ s g c 1 A).card) ≤ F (s, g, c)) :
    ∏ j : Fin nb, θ j ^ (((List.range (sr2lnklG ent)).map fun j =>
        (A.filter fun p => Γ.nktG p = j).card).getD j 0) ≤
      ((sr2lnkecBlocks Γ t).map F).prod := by
  subst hG
  rw [sr2lnkpr_blocks_prod, Fin.prod_univ_eq_prod_range (fun j =>
    θ j ^ (((List.range (sr2lnklG ent)).map fun j =>
        (A.filter fun p => Γ.nktG p = j).card).getD j 0)), prod_comm]
  refine prod_le_prod (fun j _ => pow_nonneg (h0 j) _) fun j hj => ?_
  have hj' := mem_range.1 hj
  rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map, List.getElem_range,
    sr2lnkbr_group_card Γ A hA j, ← prod_pow_eq_pow_sum]
  refine prod_le_prod (fun s _ => pow_nonneg (h0 j) _) fun s hs => ?_
  rw [← prod_pow_eq_pow_sum]
  refine prod_le_prod (fun c _ => pow_nonneg (h0 j) _) fun c hc => ?_
  exact hF s (mem_range.1 hs) j hj' c (mem_range.1 hc)

/-- **The dyadic local factor** `2^{−⌊u e⌋}` (an exact dyadic rational). -/
def sr2lnkprDy (u : ℚ) (e : ℕ) : ℚ := (2 : ℚ) ^ (-⌊u * e⌋)

theorem sr2lnkpr_dy_pos (u : ℚ) (e : ℕ) : 0 < sr2lnkprDy u e := by
  unfold sr2lnkprDy; positivity

/-- `(2^{−u})^k ≤ 2^{−⌊u e⌋}` for `e ≤ k`, `u ≥ 0`. -/
theorem sr2lnkpr_dy_ge {u : ℚ} (hu : 0 ≤ u) {e k : ℕ} (hek : e ≤ k) :
    ((2 : ℝ) ^ (-(u : ℝ))) ^ k ≤ ((sr2lnkprDy u e : ℚ) : ℝ) := by
  unfold sr2lnkprDy
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Rat.cast_zpow, Rat.cast_ofNat,
    ← Real.rpow_intCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hu' : (0 : ℝ) ≤ u := by exact_mod_cast hu
  have hk : (e : ℝ) ≤ k := by exact_mod_cast hek
  have hfl : ((⌊u * e⌋ : ℤ) : ℝ) ≤ (u : ℝ) * e := by
    have := Int.floor_le (u * (e : ℚ))
    have h' : (((⌊u * e⌋ : ℤ) : ℚ) : ℝ) ≤ ((u * (e : ℚ) : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at h'; exact h'
  push_cast
  nlinarith

end Blocks

/-! ## 5. The per-pair weight -/

theorem sr2lnkpr_lsum (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i :=
  by intros; rfl

section Weight

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)

/-- **`Σσ = |P ∖ Q|`.** -/
theorem sr2lnkpr_sig_sum (b : Bool) (l κ : ℕ) :
    (sr2lnktSig Γ t fp Y b l κ).sum = (Γ.nktTgt fp t l \ sr2lnktQ Γ t fp Y b κ).card := by
  unfold sr2lnktSig
  rw [sr2lnkpr_lsum, ← sr2lnkbr_card_groups Γ _ fun p hp =>
    (sr2lnkbr_tgt_pos Γ fp (mem_sdiff.1 hp).1).1.2.1]

theorem sr2lnkpr_zs_rs (b : Bool) (l κ : ℕ) :
    (sr2lnktZS Γ t fp Y b l κ).card + (sr2lnktRS Γ t fp Y b l κ).card =
      (sr2lnktQ Γ t fp Y b κ).card :=
  card_sdiff_add_card_inter _ _

theorem sr2lnkpr_zs_pc (b : Bool) (l κ : ℕ) :
    (sr2lnktZS Γ t fp Y b l κ).card + sr2lnkbrPc Γ t =
      (sr2lnktSig Γ t fp Y b l κ).sum + (sr2lnktQ Γ t fp Y b κ).card := by
  rw [sr2lnkpr_sig_sum, ← sr2lnkbr_tgt_card Γ fp t l]
  unfold sr2lnktZS
  rw [card_sdiff_add_card, card_sdiff_add_card, union_comm]

end Weight

/-- **The pair weight** with `q = |Q|`, `pc = |P|`, row factor `r` and donor mass `m`:
`N^{A0+B0} (N^{R0} 2^{q − pc} + 2^q r + m N^{−B0})`. -/
noncomputable def sr2lnkprW (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (p : ℕ)
    (q pc r m : ℕ) : ℝ :=
  (N : ℝ) ^ ((((sr2stChild S L N es [] p false).A + (sr2stChild S L N es [] p false).B : ℚ)) : ℝ) *
    ((N : ℝ) ^ (((sr2stChild S L N es [] p false).R : ℚ) : ℝ) * (2 : ℝ) ^ ((q : ℝ) - pc) +
      (2 : ℝ) ^ q * r + m * (N : ℝ) ^ (-(((sr2stChild S L N es [] p false).B : ℚ) : ℝ)))

theorem sr2lnkpr_PB_eq (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (p : ℕ)
    (θ : Fin L.nb → ℝ) (σ : List ℕ) (zc rs r m q pc : ℕ) (h1 : zc + rs = q)
    (h2 : zc + pc = σ.sum + q) :
    sr2lnkprPB S L N es p θ σ zc (2 ^ rs * r) m =
      sr2lnkprW S L N es p q pc r m * ∏ j, θ j ^ σ.getD j 0 := by
  unfold sr2lnkprPB sr2lnkprW
  have e1 : (2 : ℝ) ^ zc * (2 : ℝ) ^ (-(σ.sum : ℝ)) = (2 : ℝ) ^ ((q : ℝ) - pc) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    congr 1
    have := congrArg (fun x : ℕ => (x : ℝ)) h2
    simp only [Nat.cast_add] at this; linarith
  have e2 : (2 : ℝ) ^ zc * (((2 ^ rs * r : ℕ)) : ℝ) = (2 : ℝ) ^ q * r := by
    rw [← h1]; push_cast; ring
  calc _ = (N : ℝ) ^ ((((sr2stChild S L N es [] p false).A +
          (sr2stChild S L N es [] p false).B : ℚ)) : ℝ) * (∏ j, θ j ^ σ.getD j 0) *
        ((N : ℝ) ^ (((sr2stChild S L N es [] p false).R : ℚ) : ℝ) *
          ((2 : ℝ) ^ zc * (2 : ℝ) ^ (-(σ.sum : ℝ))) + (2 : ℝ) ^ zc * (((2 ^ rs * r : ℕ)) : ℝ) +
          m * (N : ℝ) ^ (-(((sr2stChild S L N es [] p false).B : ℚ) : ℝ))) := by ring
    _ = _ := by rw [e1, e2]; ring

theorem sr2lnkpr_W_mono (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (p : ℕ)
    {q q' : ℕ} (hq : q ≤ q') (pc r m : ℕ) :
    sr2lnkprW S L N es p q pc r m ≤ sr2lnkprW S L N es p q' pc r m := by
  unfold sr2lnkprW
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hq' : (q : ℝ) ≤ q' := by exact_mod_cast hq
  have a1 : (2 : ℝ) ^ ((q : ℝ) - pc) ≤ (2 : ℝ) ^ ((q' : ℝ) - pc) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have a2 : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ q' := pow_le_pow_right₀ (by norm_num) hq
  have a3 : (0 : ℝ) ≤ (N : ℝ) ^ (((sr2stChild S L N es [] p false).R : ℚ) : ℝ) := by positivity
  have a4 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left a1 a3, mul_le_mul_of_nonneg_right a2 a4]

/-! ## 6. The pairs of the instance family structure -/

section Inst

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent}

theorem sr2lnkpr_mem_pairs (t : ℕ) (Y : Sr2lnktFS Γ) {k : Bool × ℕ × ℕ}
    (hk : k ∈ sr2lnktPairs Γ t Y) :
    Γ.tag t k.2.1 = k.2.1 ∧
      (k.1 = false → Γ.tag t k.2.2 = k.2.2 ∧ Y.fam k.2.2 = Y.fam k.2.1 ∧ k.2.2 ≠ k.2.1) ∧
      (k.1 = true → (∃ a, k.2.2 = Y.fam (Γ.tag t a)) ∧ k.2.2 ≠ Y.fam k.2.1) := by
  have htag : ∀ x ∈ sr2lnktTags Γ t, Γ.tag t x = x := fun x hx => by
    simpa [sr2lnktTags] using (List.mem_filter.1 hx).2
  unfold sr2lnktPairs at hk
  rcases List.mem_append.1 hk with h | h
  · obtain ⟨l, hl, h⟩ := List.mem_flatMap.1 h
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 h
    obtain ⟨hl'1, hl'2⟩ := List.mem_filter.1 hl'
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hl'2
    exact ⟨htag l hl, fun _ => ⟨htag l' hl'1, hl'2.1, hl'2.2⟩, fun h => by simp at h⟩
  · obtain ⟨l, hl, h⟩ := List.mem_flatMap.1 h
    obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 h
    obtain ⟨hκ1, hκ2⟩ := List.mem_filter.1 hκ
    simp only [bne_iff_ne, ne_eq] at hκ2
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hκ1)
    exact ⟨htag l hl, fun h => by simp at h, fun _ => ⟨⟨l', by rw [htag l' hl']⟩, hκ2⟩⟩

variable (Y : Sr2lnkdSplit Γ) (t : ℕ)

/-- A reference digit permutation (the omitted part does not depend on it). -/
def sr2lnkprFp0 (Γ : Sr2lnklGeo ent) : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)) :=
  fun _ _ _ _ => 1

theorem sr2lnkpr_part1_Q (fp fp' : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    (b : Bool) (κ s g c : ℕ) :
    sr2lnkbrPart Γ s g c 1 (sr2lnktQ Γ t fp (sr2lnktYOf Y t fp) b κ) =
      sr2lnkbrPart Γ s g c 1 (sr2lnktQ Γ t fp' (sr2lnktYOf Y t fp') b κ) := by
  unfold sr2lnktQ
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact sr2lnkbr_part1_tgt Γ fp fp' t κ s g c
  · simp only [↓reduceIte]
    exact sr2lnkte_env_part1 Y t fp fp' s g c κ

/-- The omitted crossing of block `β` for pair `k` (independent of the digits). -/
def sr2lnkprO (k : Bool × ℕ × ℕ) (β : ℕ × ℕ × ℕ) : ℕ :=
  (sr2lnkbrPart Γ β.1 β.2.1 β.2.2 1 (Γ.nktTgt (sr2lnkprFp0 Γ) t k.2.1 \
    sr2lnktQ Γ t (sr2lnkprFp0 Γ) (sr2lnktYOf Y t (sr2lnkprFp0 Γ)) k.1 k.2.2)).card

theorem sr2lnkpr_O_eq (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    (k : Bool × ℕ × ℕ) (s g c : ℕ) :
    (sr2lnkbrPart Γ s g c 1 (Γ.nktTgt fp t k.2.1 \
      sr2lnktQ Γ t fp (sr2lnktYOf Y t fp) k.1 k.2.2)).card = sr2lnkprO Y t k (s, g, c) := by
  unfold sr2lnkprO
  rw [sr2lnkbr_part_sdiff, sr2lnkbr_part_sdiff, sr2lnkbr_part1_tgt Γ fp (sr2lnkprFp0 Γ),
    sr2lnkpr_part1_Q Y t fp (sr2lnkprFp0 Γ)]

/-- The receiver word of the cells of pair `k` (outside: individual `0` of the family). -/
def sr2lnkprX2 (k : Bool × ℕ × ℕ) : ℕ := if k.1 then sr2lnktMk Y t k.2.2 0 else k.2.2

/-- The fixed crossing of block `β` for pair `k`, from the four digits. -/
def sr2lnkprSc (k : Bool × ℕ × ℕ) (β : ℕ × ℕ × ℕ) (d : List ℕ) : ℕ :=
  if k.1 then sr2lnkecSigOut (Γ.fT β.2.1) (Y.bW β.2.1) (Y.fW β.2.1) d
  else sr2lnkecSigIn (Γ.fT β.2.1) (Y.bW β.2.1) (Y.fW β.2.1) d

/-- **The fixed part of an outside envelope** at a real block lies in the image of the cast of
`sr2lnEnv` at the `φ` digit of the reference tag `mkT κ 0`. -/
theorem sr2lnkpr_env_part0_sub (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) {rad : ℕ}
    (φ : Fin (Y.nd t) → Fin rad) {s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent)
    (hc : c < Γ.ks g) (a : ℕ) :
    sr2lnkbrPart Γ s g c 0 (sr2lnktQ Γ t (Y.fp t φ) (sr2lnktYOf Y t (Y.fp t φ)) true
      (Y.famIx t (Γ.tag t a))) ⊆
      ((sr2lnEnv (sr2lnkdPerm (Γ.fT g + Y.bW g + Y.fW g) (sr2lnkeDig φ
        (Y.φIx t s g c (sr2lnktMk Y t (Y.famIx t (Γ.tag t a)) 0))))).map
        (finCongr (by rw [Y.hS g, Nat.add_assoc] :
          Γ.fT g + Y.bW g + Y.fW g = Γ.fT g + Γ.fS g)).toEmbedding).image
        fun i => Γ.nktPos s g c 0 i.val := by
  have hok := sr2lnkt_yOf_ok (Z := Y) (t := t) hZ (Y.fp t φ)
  intro p hp
  have hp' : p ∈ sr2lnkbrPart Γ s g c 0 ((range (sr2lnktNI Y t)).biUnion fun i =>
      Γ.nktTgt (Y.fp t φ) t (sr2lnktMk Y t (Y.famIx t (Γ.tag t a)) i)) ∪
      sr2lnkbrPart Γ s g c 0 (sr2lnktEnvF Y t (Y.fp t φ) (Y.famIx t (Γ.tag t a))) := by
    unfold sr2lnkbrPart at hp ⊢
    rw [← filter_union]; exact hp
  rcases mem_union.1 hp' with h | h
  · rw [sr2lnkbr_part_biUnion] at h
    obtain ⟨i, hi, hpi⟩ := mem_biUnion.1 h
    have hi' := mem_range.1 hi
    rw [sr2lnkbr_part_tgtF Γ _ hs hg hc, sr2lnkbr_tf_fp] at hpi
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hpi
    refine mem_image.2 ⟨j, ?_, rfl⟩
    have h1 := hok.fam_mk a i hi'
    have h2 := hok.fam_mk a 0 (lt_of_le_of_lt (Nat.zero_le _) hi')
    have hφ : Y.φIx t s g c (sr2lnktMk Y t (Y.famIx t (Γ.tag t a)) i) =
        Y.φIx t s g c (sr2lnktMk Y t (Y.famIx t (Γ.tag t a)) 0) := by
      have h12 : Y.famIx t (sr2lnktMk Y t (Y.famIx t (Γ.tag t a)) i) =
          Y.famIx t (sr2lnktMk Y t (Y.famIx t (Γ.tag t a)) 0) := h1.trans h2.symm
      unfold Sr2lnkdSplit.φIx; rw [h12]
    rw [hφ] at hj
    exact map_subset_map.2 (sr2lnTgt_subset_env _ _) hj
  · rw [sr2lnkte_part0 Y t _ hs hg hc, sr2lnkte_tf_env] at h
    exact h

/-- **The cell crossing is at most the fixed crossing of the pair.** -/
theorem sr2lnkpr_cell_le (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) {rad : ℕ}
    (φ : Fin (Y.nd t) → Fin rad) {k : Bool × ℕ × ℕ}
    (hk : k ∈ sr2lnktPairs Γ t (sr2lnktYOf Y t (Y.fp t φ))) {s g c : ℕ} (hs : s < t)
    (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) :
    sr2lnkprSc Y k (s, g, c) ((sr2lnkecIx Y t (s, g, c) k.2.1 (sr2lnkprX2 Y t k)).map
        (sr2lnkeDig φ)) ≤
      (sr2lnkbrPart Γ s g c 0 (Γ.nktTgt (Y.fp t φ) t k.2.1 \
        sr2lnktQ Γ t (Y.fp t φ) (sr2lnktYOf Y t (Y.fp t φ)) k.1 k.2.2)).card := by
  obtain ⟨b, l, κ⟩ := k
  obtain ⟨-, -, hout⟩ := sr2lnkpr_mem_pairs t _ hk
  cases b
  · simp only [sr2lnkprSc, sr2lnkprX2, Bool.false_eq_true, ↓reduceIte, sr2lnktQ]
    exact (sr2lnkbr_fix_in Y φ hs hg hc l κ).symm.le
  · simp only [sr2lnkprSc, sr2lnkprX2, ↓reduceIte]
    obtain ⟨⟨a, rfl⟩, -⟩ := hout rfl
    refine le_trans (le_of_eq ?_) (sr2lnkbr_fix_card_ge Γ (Y.fp t φ) hs hg hc l _ _
      (sr2lnkpr_env_part0_sub Y t hZ φ hs hg hc a))
    rw [sr2lnkbr_tf_fp, ← Finset.map_sdiff, card_map]; rfl

theorem sr2lnkpr_W_nonneg (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (p : ℕ)
    (q pc r m : ℕ) : 0 ≤ sr2lnkprW S L N es p q pc r m := by
  unfold sr2lnkprW; positivity

/-- The exchange rate `u_g` of block `g` for moment `(p, α)` (`0` out of range). -/
def sr2lnkprU (L : Sr2LaySpec) (p α g : ℕ) : ℚ :=
  if h : g < L.nb then (L.alt ⟨g, h⟩ p α).u else 0

theorem sr2lnkpr_U_fin (L : Sr2LaySpec) (p α : ℕ) (j : Fin L.nb) :
    sr2lnkprU L p α j = (L.alt j p α).u := by
  simp [sr2lnkprU, j.isLt]

theorem sr2lnkpr_U_nonneg (L : Sr2LaySpec) {p α : ℕ} (hu : ∀ j, 0 ≤ (L.alt j p α).u) (g : ℕ) :
    0 ≤ sr2lnkprU L p α g := by
  unfold sr2lnkprU; split_ifs with h
  · exact hu _
  · exact le_rfl

/-- The dyadic cell factor of block `β` for pair `k` at digits `d`. -/
def sr2lnkprLoc (L : Sr2LaySpec) (p α : ℕ) (k : Bool × ℕ × ℕ) (β : ℕ × ℕ × ℕ) (d : List ℕ) :
    ℚ :=
  sr2lnkprDy (sr2lnkprU L p α β.2.1) (sr2lnkprSc Y k β d + sr2lnkprO Y t k β)

/-- **The moment of the nested family, as a sum over pairs of dyadic cell products.** For the
instance family structure `sr2lnktYOf Y t (Y.fp t φ)` and an upper bound `qB k ≥ |Q_k|`, the
moment `(p, α)` is at most `Σ_{pairs k of population p} W(qB k) · Π_β 2^{−⌊u_g(σcell_β + o_β)⌋}`. -/
theorem sr2lnkpr_moment_le (S : Sr2NodeSpec) (L : Sr2LaySpec) {N : ℕ} (hN : 2 ≤ N)
    (es : List ℕ) {numR numI numJ w nP nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w)) (pIn pOut p α : ℕ)
    (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) {rad : ℕ} (φ : Fin (Y.nd t) → Fin rad)
    (hG : sr2lnklG ent = L.nb) (hu : ∀ j, 0 ≤ (L.alt j p α).u)
    (qB : Bool × ℕ × ℕ → ℕ)
    (hqB : ∀ k ∈ sr2lnktPairs Γ t (sr2lnktYOf Y t (Y.fp t φ)),
      (sr2lnktQ Γ t (Y.fp t φ) (sr2lnktYOf Y t (Y.fp t φ)) k.1 k.2.2).card ≤ qB k) :
    sr2lcMoment S L N es (sr2ltmTups inst π (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π
        (Y.fp t φ)) Γ.phis) rd ξ (sr2lnktLab Γ t (Y.fp t φ) (sr2lnktYOf Y t (Y.fp t φ)) inst π
          (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π (Y.fp t φ)) Γ.phis) pIn pOut nP)
        nP) p α ≤
      (((sr2lnktPairs Γ t (sr2lnktYOf Y t (Y.fp t φ))).filter fun k =>
          decide (sr2lnkprPop pIn pOut k = p)).map fun k =>
        sr2lnkprW S L N es p (qB k) (sr2lnkbrPc Γ t) (numR / Γ.PV t + 1)
            (sr2lnkprMass Γ t inst π k.2.1) *
          ((sr2lnkecBlocks Γ t).map fun β => ((sr2lnkprLoc Y t L p α k β
            ((sr2lnkecIx Y t β k.2.1 (sr2lnkprX2 Y t k)).map (sr2lnkeDig φ)) : ℚ) : ℝ)).prod).sum := by
  set fp := Y.fp t φ
  set FS := sr2lnktYOf Y t fp
  have hU := sr2lnkpr_U_nonneg L hu
  refine (sr2lnkpr_moment_pairs Γ t fp FS S L hN es inst π rd ξ pIn pOut p α
    (fun j => (2 : ℝ) ^ (-((sr2lnkprU L p α j : ℚ) : ℝ))) hu
    (fun j => by rw [sr2lnkpr_U_fin])).trans (List.sum_le_sum fun k hk => ?_)
  have hk' := (List.mem_filter.1 hk).1
  rw [sr2lnkpr_PB_eq S L N es p _ _ _ _ _ _ _ _ (sr2lnkpr_zs_rs Γ t fp FS k.1 k.2.1 k.2.2)
    (sr2lnkpr_zs_pc Γ t fp FS k.1 k.2.1 k.2.2)]
  refine mul_le_mul (sr2lnkpr_W_mono S L N es p (hqB k hk') _ _ _) ?_
    (prod_nonneg fun j _ => pow_nonneg (by positivity) _) (sr2lnkpr_W_nonneg _ _ _ _ _ _ _ _ _)
  unfold sr2lnktSig
  refine sr2lnkpr_prod_blocks Γ hG _ (fun q hq => sr2lnkbr_tgt_pos Γ fp (mem_sdiff.1 hq).1)
    (fun g => (2 : ℝ) ^ (-((sr2lnkprU L p α g : ℚ) : ℝ))) (fun g => by positivity)
    _ fun s hs g hg c hc => ?_
  refine sr2lnkpr_dy_ge (hU g) ?_
  rw [← sr2lnkpr_O_eq Y t fp k s g c]
  exact Nat.add_le_add_right (sr2lnkpr_cell_le Y t hZ φ hk' hs hg hc) _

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
# W16(d) nested kind: the concrete nested tests and the moment link (`ModSr2LayNestedKindLinkEst`)

Prefix `sr2lnkes`.

* `sr2lnkesPw N x`: a rational upper bound of `N^x` (`2^{⌈x(ℓ+1)⌉}` for `x ≥ 0`,
  `2^{−⌊−xℓ⌋}` for `x < 0`, `ℓ = log₂ N`).
* `sr2lnkesQB`: a digit-independent upper bound of `|Q|` (inside: `|P|`; outside: per block
  `fT + bW` fixed positions plus the omitted part of the envelope).
* `sr2lnkesWt`: the rational pair weight `≥ sr2lnkprW` at `q = qB`.
-/

set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Rational powers -/

/-- A rational upper bound of `N^x`. -/
noncomputable def sr2lnkesPw (N : ℕ) (x : ℚ) : ℚ :=
  if 0 ≤ x then 2 ^ ⌈x * ((Nat.log2 N : ℚ) + 1)⌉₊ else ((2 : ℚ) ^ ⌊-x * Nat.log2 N⌋₊)⁻¹

theorem sr2lnkes_pw_nonneg (N : ℕ) (x : ℚ) : 0 ≤ sr2lnkesPw N x := by
  unfold sr2lnkesPw; split_ifs <;> positivity

theorem sr2lnkes_pw_ge {N : ℕ} (hN : 1 ≤ N) (x : ℚ) :
    (N : ℝ) ^ (x : ℝ) ≤ (sr2lnkesPw N x : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlo : ((2 : ℝ) ^ Nat.log2 N) ≤ N := by exact_mod_cast Nat.log2_self_le (by omega)
  have hhi : (N : ℝ) ≤ (2 : ℝ) ^ (Nat.log2 N + 1) := by
    have := Nat.lt_log2_self (n := N)
    exact_mod_cast this.le
  unfold sr2lnkesPw
  split_ifs with hx
  · have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
    calc (N : ℝ) ^ (x : ℝ) ≤ ((2 : ℝ) ^ (Nat.log2 N + 1)) ^ (x : ℝ) :=
          Real.rpow_le_rpow hN0.le hhi hx'
      _ = (2 : ℝ) ^ ((x : ℝ) * ((Nat.log2 N : ℝ) + 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; ring_nf
      _ ≤ (2 : ℝ) ^ ((⌈x * ((Nat.log2 N : ℚ) + 1)⌉₊ : ℕ) : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have := Nat.le_ceil (x * ((Nat.log2 N : ℚ) + 1))
          have h' : ((x * ((Nat.log2 N : ℚ) + 1) : ℚ) : ℝ) ≤
              ((⌈x * ((Nat.log2 N : ℚ) + 1)⌉₊ : ℚ) : ℝ) := by exact_mod_cast this
          push_cast at h'; exact h'
      _ = _ := by rw [Real.rpow_natCast]; push_cast; rfl
  · have hx' : (x : ℝ) < 0 := by exact_mod_cast not_le.1 hx
    have h2 : (0 : ℝ) < (2 : ℝ) ^ Nat.log2 N := by positivity
    calc (N : ℝ) ^ (x : ℝ) ≤ ((2 : ℝ) ^ Nat.log2 N) ^ (x : ℝ) :=
          Real.rpow_le_rpow_of_nonpos h2 hlo hx'.le
      _ = (2 : ℝ) ^ ((x : ℝ) * (Nat.log2 N : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
      _ ≤ (2 : ℝ) ^ (-((⌊-x * Nat.log2 N⌋₊ : ℕ) : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have := Nat.floor_le (a := -x * (Nat.log2 N : ℚ))
            (mul_nonneg (by linarith [not_le.1 hx]) (Nat.cast_nonneg _))
          have h' : ((⌊-x * (Nat.log2 N : ℚ)⌋₊ : ℚ) : ℝ) ≤ ((-x * (Nat.log2 N : ℚ) : ℚ) : ℝ) := by
            exact_mod_cast this
          push_cast at h'; linarith
      _ = _ := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]; push_cast; rfl

/-! ## 2. A digit-independent bound of `|Q|` -/

section QB

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) (t : ℕ)

/-- **Digit-independent upper bound of `|Q|`** for pair `k`. -/
def sr2lnkesQB (k : Bool × ℕ × ℕ) : ℕ :=
  if k.1 then ∑ j ∈ range (sr2lnklG ent), ∑ s ∈ range t, ∑ c ∈ range (Γ.ks j),
      (Γ.fT j + Y.bW j + (sr2lnkbrPart Γ s j c 1
        (sr2lnktQ Γ t (sr2lnkprFp0 Γ) (sr2lnktYOf Y t (sr2lnkprFp0 Γ)) true k.2.2)).card)
  else sr2lnkbrPc Γ t

/-- The fixed part of an envelope at a block has at most `fT + bW` positions. -/
theorem sr2lnkes_part0_env (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) {rad : ℕ}
    (φ : Fin (Y.nd t) → Fin rad) {s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent)
    (hc : c < Γ.ks g) {a : ℕ} :
    (sr2lnkbrPart Γ s g c 0 (sr2lnktQ Γ t (Y.fp t φ) (sr2lnktYOf Y t (Y.fp t φ)) true
      (Y.famIx t (Γ.tag t a)))).card ≤ Γ.fT g + Y.bW g := by
  have hh : Γ.fT g + Y.bW g + Y.fW g = Γ.fT g + Γ.fS g := by rw [Y.hS g, Nat.add_assoc]
  set E := (sr2lnEnv (sr2lnkdPerm (Γ.fT g + Y.bW g + Y.fW g) (sr2lnkeDig φ
    (Y.φIx t s g c (sr2lnktMk Y t (Y.famIx t (Γ.tag t a)) 0))))).map (finCongr hh).toEmbedding
  have hsub := sr2lnkpr_env_part0_sub Y t hZ φ hs hg hc a
  calc _ ≤ (E.image fun i => Γ.nktPos s g c 0 i.val).card := card_le_card hsub
    _ ≤ E.card := card_image_le
    _ = Γ.fT g + Y.bW g := by rw [card_map]; unfold sr2lnEnv; rw [card_map, sr2lnInd_card]

/-- **`|Q| ≤ qB`** at every digit vector, for every pair. -/
theorem sr2lnkes_Q_le (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) {rad : ℕ}
    (φ : Fin (Y.nd t) → Fin rad) {k : Bool × ℕ × ℕ}
    (hk : k ∈ sr2lnktPairs Γ t (sr2lnktYOf Y t (Y.fp t φ))) :
    (sr2lnktQ Γ t (Y.fp t φ) (sr2lnktYOf Y t (Y.fp t φ)) k.1 k.2.2).card ≤ sr2lnkesQB Y t k := by
  obtain ⟨b, l, κ⟩ := k
  obtain ⟨-, -, hout⟩ := sr2lnkpr_mem_pairs t _ hk
  cases b
  · simp only [sr2lnkesQB, sr2lnktQ, Bool.false_eq_true, ↓reduceIte]
    exact (sr2lnkbr_tgt_card Γ _ t κ).le
  · obtain ⟨⟨a, rfl⟩, -⟩ := hout rfl
    simp only [sr2lnkesQB, ↓reduceIte]
    change (sr2lnktQ Γ t (Y.fp t φ) (sr2lnktYOf Y t (Y.fp t φ)) true
      (Y.famIx t (Γ.tag t a))).card ≤ _
    set Q := sr2lnktQ Γ t (Y.fp t φ) (sr2lnktYOf Y t (Y.fp t φ)) true (Y.famIx t (Γ.tag t a))
    have hpos : ∀ p ∈ Q, (Γ.nktS p < t ∧ Γ.nktG p < sr2lnklG ent ∧ Γ.nktC p < Γ.ks (Γ.nktG p)) ∧
        (Γ.nktK p = 0 ∨ Γ.nktK p = 1) := by
      intro p hp
      simp only [Q, sr2lnktQ, ↓reduceIte, sr2lnktYOf, mem_union, mem_biUnion] at hp
      rcases hp with ⟨i, -, hpi⟩ | hp
      · exact sr2lnkbr_tgt_pos Γ _ hpi
      · exact sr2lnkte_pos Y t _ hp
    rw [sr2lnkbr_card_groups Γ Q fun p hp => (hpos p hp).1.2.1]
    refine sum_le_sum fun j hj => ?_
    rw [sr2lnkbr_group_card Γ Q hpos j]
    refine sum_le_sum fun s hs => sum_le_sum fun c hc => ?_
    rw [sr2lnkpr_part1_Q Y t (Y.fp t φ) (sr2lnkprFp0 Γ)]
    exact Nat.add_le_add_right (sr2lnkes_part0_env Y t hZ φ (mem_range.1 hs) (mem_range.1 hj)
      (mem_range.1 hc)) _

end QB

/-! ## 3. The rational pair weight -/

/-- **The rational pair weight**
`Pw(A0+B0+R0) 2^q / 2^pc + Pw(A0+B0) 2^q r + Pw(A0) m` (child rates at `σ = []`). -/
noncomputable def sr2lnkesWt (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (p : ℕ)
    (q pc r m : ℕ) : ℚ :=
  sr2lnkesPw N ((sr2stChild S L N es [] p false).A + (sr2stChild S L N es [] p false).B +
      (sr2stChild S L N es [] p false).R) * 2 ^ q / 2 ^ pc +
    sr2lnkesPw N ((sr2stChild S L N es [] p false).A + (sr2stChild S L N es [] p false).B) *
      2 ^ q * r +
    sr2lnkesPw N (sr2stChild S L N es [] p false).A * m

theorem sr2lnkes_wt_nonneg (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (p : ℕ)
    (q pc r m : ℕ) : 0 ≤ sr2lnkesWt S L N es p q pc r m := by
  unfold sr2lnkesWt
  have := sr2lnkes_pw_nonneg N
  have h1 := this ((sr2stChild S L N es [] p false).A + (sr2stChild S L N es [] p false).B +
      (sr2stChild S L N es [] p false).R)
  have h2 := this ((sr2stChild S L N es [] p false).A + (sr2stChild S L N es [] p false).B)
  have h3 := this (sr2stChild S L N es [] p false).A
  positivity

theorem sr2lnkes_W_le (S : Sr2NodeSpec) (L : Sr2LaySpec) {N : ℕ} (hN : 1 ≤ N) (es : List ℕ)
    (p : ℕ) (q pc r m : ℕ) :
    sr2lnkprW S L N es p q pc r m ≤ (sr2lnkesWt S L N es p q pc r m : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold sr2lnkprW sr2lnkesWt
  generalize (sr2stChild S L N es [] p false).A = A
  generalize (sr2stChild S L N es [] p false).B = B
  generalize (sr2stChild S L N es [] p false).R = R
  have e1 : (N : ℝ) ^ (((A + B : ℚ)) : ℝ) * ((N : ℝ) ^ ((R : ℚ) : ℝ) * (2 : ℝ) ^ ((q : ℝ) - pc)) =
      (N : ℝ) ^ (((A + B + R : ℚ)) : ℝ) * (2 : ℝ) ^ q / (2 : ℝ) ^ pc := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
    push_cast
    rw [Real.rpow_add hN0 ((A : ℝ) + B)]; ring
  have e3 : (N : ℝ) ^ (((A + B : ℚ)) : ℝ) * ((m : ℝ) * (N : ℝ) ^ (-((B : ℚ) : ℝ))) =
      (N : ℝ) ^ ((A : ℚ) : ℝ) * m := by
    rw [mul_left_comm, ← Real.rpow_add hN0]; push_cast; ring_nf
  have p1 := sr2lnkes_pw_ge hN (A + B + R)
  have p2 := sr2lnkes_pw_ge hN (A + B)
  have p3 := sr2lnkes_pw_ge hN A
  calc (N : ℝ) ^ (((A + B : ℚ)) : ℝ) * ((N : ℝ) ^ ((R : ℚ) : ℝ) * (2 : ℝ) ^ ((q : ℝ) - pc) +
        (2 : ℝ) ^ q * r + m * (N : ℝ) ^ (-((B : ℚ) : ℝ)))
      = (N : ℝ) ^ (((A + B + R : ℚ)) : ℝ) * ((2 : ℝ) ^ q / (2 : ℝ) ^ pc) +
          (N : ℝ) ^ (((A + B : ℚ)) : ℝ) * ((2 : ℝ) ^ q * r) + (N : ℝ) ^ ((A : ℚ) : ℝ) * m := by
        rw [mul_add, mul_add, e1, e3]; ring
    _ ≤ (sr2lnkesPw N (A + B + R) : ℝ) * ((2 : ℝ) ^ q / (2 : ℝ) ^ pc) +
          (sr2lnkesPw N (A + B) : ℝ) * ((2 : ℝ) ^ q * r) + (sr2lnkesPw N A : ℝ) * m := by
        gcongr
    _ = _ := by push_cast; ring

/-! ## 4. The nested tests and the moment link -/

section Tests

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) (t : ℕ)

/-- **The test of moment `(p, α)`**: one entry per pair `k` of population `p`, with the
rational weight at `q = qB k`, the donor tag `λ`, the receiver word, and the dyadic cells. -/
noncomputable def sr2lnkesTst (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (pIn pOut p α : ℕ) : List Sr2lnkecEntry :=
  ((sr2lnktPairs Γ t (sr2lnktYOf Y t (sr2lnkprFp0 Γ))).filter fun k =>
      decide (sr2lnkprPop pIn pOut k = p)).map fun k =>
    (sr2lnkesWt S L N es p (sr2lnkesQB Y t k) (sr2lnkbrPc Γ t) (numR / Γ.PV t + 1)
        (sr2lnkprMass Γ t inst π k.2.1),
      k.2.1, sr2lnkprX2 Y t k, sr2lnkprLoc Y t L p α k)

/-- The test stride: `K = Σ_{q < np} na q + 1`. -/
def sr2lnkesK (L : Sr2LaySpec) : ℕ := ∑ q ∈ range L.np, L.na q + 1

theorem sr2lnkes_na_lt (L : Sr2LaySpec) {p α : ℕ} (hp : p < L.np) (hα : α < L.na p) :
    α < sr2lnkesK L := by
  unfold sr2lnkesK
  have := single_le_sum (f := L.na) (fun _ _ => Nat.zero_le _) (mem_range.2 hp)
  omega

/-- **The nested estimator data**: test `p·K + α` is the test of moment `(p, α)`; `D = 1`. -/
noncomputable def sr2lnkesData (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (pIn pOut : ℕ) : Sr2lnkeData :=
  sr2lnkecData Y t (L.np * sr2lnkesK L) 1 fun i =>
    sr2lnkesTst Y t S L N es inst π pIn pOut (i / sr2lnkesK L) (i % sr2lnkesK L)

theorem sr2lnkes_data_ok (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (pIn pOut : ℕ) : (sr2lnkesData Y t S L N es inst π pIn pOut).OK := by
  refine sr2lnkec_ok Y t _ _ _ one_pos (fun i e he => ?_) (fun i e he β v => ?_)
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
    exact sr2lnkes_wt_nonneg _ _ _ _ _ _ _ _ _
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
    exact (sr2lnkpr_dy_pos _ _).le

theorem sr2lnkes_idx_lt (L : Sr2LaySpec) {p α : ℕ} (hp : p < L.np) (hα : α < L.na p) :
    p * sr2lnkesK L + α < L.np * sr2lnkesK L := by
  have h := sr2lnkes_na_lt L hp hα
  calc p * sr2lnkesK L + α < p * sr2lnkesK L + sr2lnkesK L := by omega
    _ = (p + 1) * sr2lnkesK L := by ring
    _ ≤ L.np * sr2lnkesK L := Nat.mul_le_mul_right _ hp

/-- **The moment link**: at every digit vector, the moment `(p, α)` of the nested labelling is
at most test `p·K + α` (`Cl = 1`). -/
theorem sr2lnkes_link (S : Sr2NodeSpec) (L : Sr2LaySpec) {N : ℕ} (hN : 2 ≤ N)
    (es : List ℕ) {numR numI numJ w nP nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w)) (pIn pOut : ℕ)
    (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) (hG : sr2lnklG ent = L.nb)
    {p α : ℕ} (hα : α < sr2lnkesK L) (hu : ∀ j, 0 ≤ (L.alt j p α).u) {rad : ℕ}
    (φ : Fin (Y.nd t) → Fin rad) :
    sr2lcMoment S L N es (sr2ltmTups inst π (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π
        (Y.fp t φ)) Γ.phis) rd ξ (sr2lnktLab Γ t (Y.fp t φ) (sr2lnktYOf Y t (Y.fp t φ)) inst π
          (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π (Y.fp t φ)) Γ.phis) pIn pOut nP)
        nP) p α ≤
      1 * (sr2lnkeTest ((sr2lnkesData Y t S L N es inst π pIn pOut).tst
        (p * sr2lnkesK L + α)) φ : ℝ) := by
  have hK : 0 < sr2lnkesK L := by unfold sr2lnkesK; omega
  have hdiv : (p * sr2lnkesK L + α) / sr2lnkesK L = p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hα, zero_add]
  have hmod : (p * sr2lnkesK L + α) % sr2lnkesK L = α := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hα]
  rw [one_mul]
  set MID : ℝ := (((sr2lnktPairs Γ t (sr2lnktYOf Y t (sr2lnkprFp0 Γ))).filter fun k =>
          decide (sr2lnkprPop pIn pOut k = p)).map fun k =>
        (sr2lnkesWt S L N es p (sr2lnkesQB Y t k) (sr2lnkbrPc Γ t) (numR / Γ.PV t + 1)
            (sr2lnkprMass Γ t inst π k.2.1) : ℝ) *
          ((sr2lnkecBlocks Γ t).map fun β => ((sr2lnkprLoc Y t L p α k β
            ((sr2lnkecIx Y t β k.2.1 (sr2lnkprX2 Y t k)).map (sr2lnkeDig φ)) : ℚ) : ℝ)).prod).sum
  have h1 := sr2lnkpr_moment_le Y t S L hN es inst π (nP := nP) rd ξ pIn pOut p α hZ φ hG hu
    (sr2lnkesQB Y t) fun k hk => sr2lnkes_Q_le Y t hZ φ hk
  have h2 : _ ≤ MID := List.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
      (sr2lnkes_W_le S L (by omega) es p _ _ _ _) (List.prod_nonneg fun x hx => by
        obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
        exact_mod_cast (sr2lnkpr_dy_pos _ _).le)
  refine h1.trans (h2.trans (le_of_eq ?_))
  simp only [MID, sr2lnkesData, sr2lnkecData, hdiv, hmod, sr2lnkesTst, sr2lnkeTest, List.map_map]
  push_cast
  simp only [Function.comp_def, sr2lnkecTerm, Sr2lnkeTerm.ev, Sr2lnkeCell.ev, List.map_map]
  push_cast
  simp only [List.map_map, Function.comp_def]

end Tests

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
# W16(d) nested kind: `Sr2lcFamOK` from three bundles (`ModSr2LayNestedKindDoneOK`)

Prefix `sr2lnkx`. Generic in the family `fam`, which must have the nested shape:
* tuples `sr2ltmTups inst (fam.pv π) (fam.frame φ) rd ξ (lab φ) nP` with `etup = (lab φ).etup`;
* estimator `pe = E.pe fam.nd fam.rad` and `peB = E.pe fam.nd fam.rad []`
  (ModSr2LayNestedKindEst).

`sr2lnkx_famOK` assembles `Sr2lcFamOK`. The estimator fields `pe_step`, `pe_init`, `pe_word`
and `pe_final` are proved here, from `sr2lnke_*`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable (S : Sr2NodeSpec) (L : Sr2LaySpec) (menu : List (List IncFactor × ℕ)) (N : ℕ)
  (es : List ℕ) (η : ℚ) (C0 : ℝ) (K0 : ℕ) {numR numI numJ w nP : ℕ}
  (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
  (fam : Sr2lcFam numR numJ w nP)

/-- **Dims, price and size bundle** (every digit vector). -/
structure Sr2lnkxDimsAt : Prop where
  frame : ∀ φ, Sr2lcFrameOK menu inst (fam.pv π) (fam.frame φ)
  price : ∀ φ, ((fam.frame φ).nOut : ℝ) * (2 : ℝ) ^ ((((fam.frame φ).ent.2 * (fam.frame φ).t : ℕ) : ℝ) *
      incMixPrice (fam.frame φ).ent.1) * (2 : ℝ) ^ w ≤
    sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + η)
  tlog : ∀ φ, (fam.frame φ).ent.2 * (fam.frame φ).t ≤ K0 * (Nat.log2 N + 1)
  tsz : ∀ φ, (fam.frame φ).t ≤ K0 * (Nat.log2 N + 1) ∧
    numR * numJ ≤ 2 ^ ((fam.frame φ).ent.2 * (fam.frame φ).t * K0)
  hist : numR ≤ srExpSizeExact N fam.tile.1 ∧ numI ≤ srExpSizeExact N fam.tile.2.1 ∧
    numJ ≤ srExpSizeExact N fam.tile.2.2 ∧
    (N : ℝ) ^ (matrixCurve (fam.tile.1 : ℝ) (fam.tile.2.1 : ℝ) (fam.tile.2.2 : ℝ)) * (2 : ℝ) ^ w ≤
      sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + η)
  isize : ∀ φ, ((fam.frame φ).nOut : ℝ) * (incSize (fam.frame φ).dims (fam.frame φ).t (2 * 2 ^ w) : ℝ) ≤
    sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + η)
  keycls : ∀ φ, ∀ (D : Fin numR × Fin fam.nPv),
    (((Finset.univ.filter fun P =>
        (fam.frame φ).bin P = (fam.frame φ).bin D ∧ (fam.frame φ).row P = (fam.frame φ).row D).card :
        ℕ) : ℝ) ≤
      sr2lcPow C0 K0 N (L.k (es.map (srExchRate N)) + sr2LSlack / 4 + η)
  work : ∀ φ, (sr2lcWork inst (fam.pv π) rd (fam.frame φ) (fam.tups φ sr2lcξ0).length : ℝ) ≤
      sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + η)
  sz : fam.nd ≤ N ^ K0 ∧ fam.rad ≤ N ^ K0 ∧ (∀ φ,
      ((fam.frame φ).nCls ≤ N ^ K0 ∧ (fam.frame φ).nOut ≤ N ^ K0 ∧
        (fam.frame φ).nCls ≤ numR * fam.nPv)) ∧ fam.nPv ≤ N ^ K0

/-- **Tuple bundle** (every digit vector), for the labelling `lab`. -/
structure Sr2lnkxTupAt (lab : (Fin fam.nd → Fin fam.rad) → Sr2ltmLab numR numJ fam.nPv) :
    Prop where
  lab_ok : ∀ φ, Sr2ltmLabOK inst (fam.pv π) (fam.frame φ) (lab φ)
  cand : ∀ φ, ∀ τ (hτ : τ < (fam.tups φ sr2lcξ0).length),
    (((fam.tups φ sr2lcξ0)[τ]).ti.capA * ((fam.tups φ sr2lcξ0)[τ]).lMass : ℝ) ≤
      sr2lcPow C0 K0 N (sr2LSlack / 4 + η) *
        sr2stOmega N (sr2stChild S L N es ((fam.tups φ sr2lcξ0)[τ]).sig
          ((fam.tups φ sr2lcξ0)[τ]).pop false) ((fam.tups φ sr2lcξ0)[τ])
  pop_lt : ∀ φ ξ, ∀ c ∈ fam.tups φ ξ, c.pop < L.np
  sig_len : ∀ φ ξ, ∀ c ∈ fam.tups φ ξ, c.sig.length = L.nb
  sig_le : ∀ φ ξ, ∀ c ∈ fam.tups φ ξ, ∀ σ ∈ c.sig, σ ≤ K0 * (Nat.log2 N + 1)
  child_R : ∀ φ ξ, ∀ c ∈ fam.tups φ ξ, 0 ≤ (sr2stChild S L N es c.sig c.pop false).R
  child_G : ∀ φ ξ, ∀ c ∈ fam.tups φ ξ,
    (sr2stChild S L N es c.sig c.pop false).G ≤ (sr2stChild S L N es c.sig c.pop false).B ∧
      (sr2stChild S L N es c.sig c.pop false).G ≤ (sr2stChild S L N es c.sig c.pop false).A
  sizes : ∀ φ ξ, ∀ c ∈ fam.tups φ ξ,
    let cs := sr2stChild S L N es c.sig c.pop false
    c.cI ≤ srExpSizeExact N (cs.A - cs.X + sr2LSlack / 4 + η) ∧
      c.cJ ≤ srExpSizeExact N (cs.B - cs.G + sr2LSlack / 4 + η) ∧
      c.ti.capA ≤ srExpSizeExact N (cs.A + sr2LSlack / 4 + η)

/-- **Estimator link** for the estimator data `E`: each moment `(p, α)` has a test index
`idx p α < nA` with `moment ≤ Cl · test` at every digit vector, and the allowance
`Cl (nA + 1/D) Z ≤ N^{F − gain + σ/4 + η}` (the fixed slack of `Sr2lcFamOK.pe_final`). -/
structure Sr2lnkxLinkAt (E : Sr2lnkeData) : Prop where
  link : ∃ (idx : ℕ → ℕ → ℕ) (Cl : ℝ), 0 ≤ Cl ∧ ∀ p < L.np, ∀ α < L.na p, idx p α < E.nA ∧
    (∀ φ : Fin fam.nd → Fin fam.rad,
      sr2lcMoment S L N es (fam.tups φ sr2lcξ0) p α ≤ Cl * (sr2lnkeTest (E.tst (idx p α)) φ : ℝ)) ∧
    Cl * (((E.nA : ℚ) + 1 / E.D) * E.Z fam.nd fam.rad (idx p α) : ℚ) ≤
      sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) -
        L.gain p α (es.map (srExchRate N)) + sr2LSlack / 4 + η)
  word : E.D * E.nA + 1 ≤ N ^ K0

/-- **Assembly of `Sr2lcFamOK`** for a family of the nested shape. -/
theorem sr2lnkx_famOK (E : Sr2lnkeData) (hE : E.OK) (hrad : 0 < fam.rad)
    (lab : (Fin fam.nd → Fin fam.rad) → Sr2ltmLab numR numJ fam.nPv)
    (htups : ∀ φ ξ, fam.tups φ ξ = sr2ltmTups inst (fam.pv π) (fam.frame φ) rd ξ (lab φ) nP)
    (hetup : ∀ φ, fam.etup φ = (lab φ).etup)
    (hpe : fam.pe = E.pe fam.nd fam.rad) (hpeB : fam.peB = E.pe fam.nd fam.rad [])
    (hmono : ∀ v < numR, rd.eOff v ≤ rd.eOff (v + 1))
    (HD : Sr2lnkxDimsAt S L menu N es η C0 K0 inst π rd fam)
    (HT : Sr2lnkxTupAt S L N es η C0 K0 inst π fam lab)
    (HL : Sr2lnkxLinkAt S L N es η C0 K0 fam E) :
    Sr2lcFamOK S L menu N es η C0 K0 inst π rd fam := by
  have hok := fun φ => sr2ltm_ok inst (fam.pv π) (fam.frame φ) rd (lab φ) (HT.lab_ok φ) hmono
    fam.hPv
  have hget : ∀ φ ξ τ (hτ : τ < (fam.tups φ ξ).length), (fam.tups φ ξ)[τ] =
      (sr2ltmTups inst (fam.pv π) (fam.frame φ) rd ξ (lab φ) nP)[τ]'(htups φ ξ ▸ hτ) :=
    fun φ ξ τ hτ => List.getElem_of_eq (htups φ ξ) hτ
  obtain ⟨idx, Cl, hCl, hlink⟩ := HL.link
  exact {
    rad_pos := hrad
    frame := fun φ _ => HD.frame φ
    price := fun φ _ => HD.price φ
    tlog := fun φ _ => HD.tlog φ
    tsz := fun φ _ => HD.tsz φ
    hist := HD.hist
    isize := fun φ _ => HD.isize φ
    keycls := fun φ _ => HD.keycls φ
    shape := fun φ _ ξ => by rw [htups, htups]; exact (hok φ).1 ξ
    exact_cnt := fun φ _ ξ v p h1 h2 a => by rw [htups]; exact (hok φ).2.1 ξ v p h1 h2 a
    exact_sum := fun φ _ ξ v p h1 h2 a => by rw [htups]; exact (hok φ).2.2.1 ξ v p h1 h2 a
    etup_lt := fun φ _ x hx => by rw [htups, hetup]; exact (hok φ).2.2.2.1 x hx
    inc := fun φ _ ξ τ hτ w' hw => by
      rw [hget, hetup]; exact (hok φ).2.2.2.2.1 ξ τ _ w' hw
    cand := fun φ _ τ hτ => by
      refine le_trans ?_ (HT.cand φ τ hτ)
      have h8 := (hok φ).2.2.2.2.2.2.2 τ (htups φ sr2lcξ0 ▸ hτ)
      rw [hget φ sr2lcξ0 τ hτ, hetup]
      exact_mod_cast h8
    work := fun φ _ => HD.work φ
    pop_lt := fun φ _ ξ => HT.pop_lt φ ξ
    sig_len := fun φ _ ξ => HT.sig_len φ ξ
    sig_le := fun φ _ ξ => HT.sig_le φ ξ
    child_R := fun φ _ ξ => HT.child_R φ ξ
    child_G := fun φ _ ξ => HT.child_G φ ξ
    pre_ne := fun φ _ ξ c hc => (hok φ).2.2.2.2.2.1 ξ c (htups φ ξ ▸ hc)
    sizes := fun φ _ ξ => HT.sizes φ ξ
    epre_lt := fun φ _ ξ c hc => (hok φ).2.2.2.2.2.2.1 ξ c (htups φ ξ ▸ hc)
    pe_step := fun pre hlen hlt => by
      rw [hpe]; exact sr2lnke_pe_step E hE hrad pre hlen hlt
    pe_init := by rw [hpe, hpeB]
    pe_word := fun pre => by
      rw [hpe]; exact (sr2lnke_pe_le E _ _ pre).trans HL.word
    sz := ⟨HD.sz.1, HD.sz.2.1, fun φ _ => HD.sz.2.2.1 φ, HD.sz.2.2.2⟩
    pe_final := fun φ hφ p hp α hα => by
      rw [hpe, hpeB] at hφ
      obtain ⟨hi, hmom, hZ⟩ := hlink p hp α hα
      have hfin := sr2lnke_pe_final E hE hrad φ hφ hi
      refine (hmom φ).trans (le_trans ?_ hZ)
      refine mul_le_mul_of_nonneg_left ?_ hCl
      exact_mod_cast hfin }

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
# W16(d) nested kind: the capacity facts at a concrete multiplier (`ModSr2LayNestedKindFamCaps`)

Prefix `sr2lnkc`. For every content multiplier `nc > 0`, the capacity multiplier
`n = sr2lnkcN L nc = nc + 2 Σ_g K_g` (with `K_g = sr2lnkbK (oT, oS, ch)` the W12 constant of
group `g` at content `nc`) satisfies `Sr2lnksCaps L n nc` (`sr2lnkc_caps`), from `Sr2LaySpecOK`
alone. So `hcap` never survives as a hypothesis of `sr2lnk_kind`.

A sparse template `g = j` is `.sparse (axes gt) mult` with gate `gt = (R − m + o, o + y, o)`;
its per-block dims are `(2^{b′ n_o}, 2^{b′(o+y)}, 2^{b′ o})` (`sr2lnklm_U_sparse`), and the
content is `(b n_o, b (o + y), b o)` at `b = sr2lnkBp L nc ≤ b′`. The ABU slack is
`(b′ − b)(o + y) ≥ n − nc ≥ 2K` since `MQ·o` is a positive natural number.
-/

namespace APSPResearch.Modular.SharedRows

open Finset


/-- A sparse group's template, gate and record. -/
theorem sr2lnkc_tmpl {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (n : ℕ) (j : Fin L.nb)
    (hd : sr2lnklmDense (sr2lnkTy L n) j = false) :
    ∃ pc row grouped gt, (L.blk j).lrec = .nested pc row grouped ∧
      (sr2lnProd (L.blk j).s row).isDense = false ∧ (sr2lnProd (L.blk j).s row).gate = some gt ∧
      ∀ m, sr2lnkTyOf (L.blk j) m = .sparse ((sr2lnProd (L.blk j).s row).axes gt) m := by
  obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
  have hd' : (match sr2lnkTy L n j with | .dense .. => true | .sparse .. => false) = false := by
    unfold sr2lnklmDense at hd; rw [dif_pos j.isLt] at hd; exact hd
  have hty : ∀ m, sr2lnkTyOf (L.blk j) m = sr2lnFactor (L.blk j).s row m := fun m => by
    simp only [sr2lnkTyOf, hr]
  rw [sr2lnkTy, hty] at hd'
  have hF : ∀ m, sr2lnFactor (L.blk j).s row m =
      match (sr2lnProd (L.blk j).s row).isDense, (sr2lnProd (L.blk j).s row).gate with
      | false, some g => .sparse ((sr2lnProd (L.blk j).s row).axes g) m
      | _, _ => .dense (sr2lnProd (L.blk j).s row).l (sr2lnProd (L.blk j).s row).u
          (sr2lnProd (L.blk j).s row).c m := fun m => rfl
  rw [hF] at hd'
  cases hdn : (sr2lnProd (L.blk j).s row).isDense <;>
    cases hgt : (sr2lnProd (L.blk j).s row).gate <;> simp only [hdn, hgt] at hd'
  · simp at hd'
  · rename_i gt
    exact ⟨pc, row, grouped, gt, hr, hdn, hgt, fun m => by rw [hty, hF]; simp only [hdn, hgt]⟩
  · simp at hd'
  · simp at hd'

/-- The gate of a nested record: `(R − m + o, o + y, o)` with `o ≠ 0`. -/
theorem sr2lnkc_gate {s : Sr2Lists} {row : Sr2HighAnchor} {gt : Sr2Gate}
    (hg : (sr2lnProd s row).gate = some gt) :
    gt.r = s.R - row.m + (row.chunks.1 + row.chunks.2.1) ∧
      gt.middle = row.chunks.1 + row.chunks.2.1 + row.chunks.2.2.1 + row.chunks.2.2.2 ∧
      gt.loss = row.chunks.1 + row.chunks.2.1 ∧ row.chunks.1 + row.chunks.2.1 ≠ 0 := by
  unfold sr2lnProd at hg
  simp only at hg
  split at hg
  · split_ifs at hg with h0
    obtain rfl := (Option.some.inj hg).symm
    exact ⟨rfl, rfl, rfl, h0⟩
  · simp at hg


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
# W16(d) nested kind: capacity multiplier with logarithmic padding (`ModSr2LayNestedKindDimsCaps`)

Prefix `sr2lnkp`. `sr2lnkcN L nc = nc + 2 Σ_g K_g` (ModSr2LayNestedKindFamCaps) pads linearly in
`nc` (`K_g = max 16 (b (n_o + o + y))`), so `n / nc` does not tend to `1` and the price, which is
paid at capacity length `b′(n)`, overshoots by a constant factor. The ordinal of the W12 record
only needs `log₂(2K)` bits of `ABU` slack, so

  `sr2lnkpN L nc = nc + Σ_g (log₂(2 K_g) + 1)`

suffices (`sr2lnkp_caps`), and `(n − nc)/nc = O(log nc / nc)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Ordinal bits of group `g`: `log₂(2 K_g) + 1`. -/
def sr2lnkpKl (L : Sr2LaySpec) (nc g : ℕ) : ℕ :=
  Nat.log 2 (2 * sr2lnkbK (sr2lnksOT L nc g) (sr2lnksOS L nc g) (sr2lnksCH L nc g)) + 1

/-- **The capacity multiplier** (logarithmic padding) for content multiplier `nc`. -/
def sr2lnkpN (L : Sr2LaySpec) (nc : ℕ) : ℕ := nc + ∑ g ∈ range L.nb, sr2lnkpKl L nc g

/-- **The capacity facts** at `n = sr2lnkpN L nc`. -/
theorem sr2lnkp_caps {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) : Sr2lnksCaps L (sr2lnkpN L nc) nc := by
  -- the per-group facts
  have key : ∀ g, sr2lnklmDense (sr2lnkTy L (sr2lnkpN L nc)) g = false →
      ∃ eA eB eC : ℕ, sr2lnklmU (sr2lnkTy L (sr2lnkpN L nc)) (sr2lnkM L) g = (2 ^ eA, 2 ^ eB, 2 ^ eC) ∧
        sr2lnksOT L nc g ≤ eA ∧ sr2lnksOS L nc g ≤ eC ∧
        sr2lnksOS L nc g + sr2lnksCH L nc g + sr2lnkpKl L nc g ≤ eB := by
    intro g hd
    have hg : g < L.nb := by
      by_contra h; simp [sr2lnklmDense, h] at hd
    set j : Fin L.nb := ⟨g, hg⟩
    set n := sr2lnkpN L nc
    obtain ⟨pc, row, grouped, gt, hr, hdn, hgt, hty⟩ := sr2lnkc_tmpl hk hL n j hd
    obtain ⟨er, em, ed, ho⟩ := sr2lnkc_gate hgt
    set p := sr2lnProd (L.blk j).s row
    have hb := hL.blk j
    obtain ⟨hm0, hf0, hoi0, hof0, hyi0, hyf0, _, _, _, hno0, _, _, _, _⟩ := sr2lnk_rates_ok hr hb
    -- exactness of the axes
    have hok : sr2FactorOK (sr2lnkTyOf (L.blk j) 1) := by
      simp only [sr2lnkTyOf, hr]
      exact sr2ln_menuFactor_ok hL (Or.inl ⟨j, pc, row, grouped, 1, hr, rfl⟩)
    have hval : (p.axes gt).Valid := by
      rw [hty] at hok; exact hok.1
    have hex : Sr2ibExact (p.axes gt) (sr2lnkM L) := by
      intro q hq
      apply sr2ib_mul_nat (sr2ibRates_nonneg hval q hq)
      apply sr2ibDen_dvd
      refine List.mem_flatMap.mpr ⟨sr2lnkTyOf (L.blk j) 1, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
      · rw [hty]; exact hq
    have hty' : sr2lnkTy L n ⟨g, hg⟩ = .sparse (p.axes gt) (sr2lnkMult L n j) := hty _
    obtain ⟨eA, eB, eC, hU, hA, hB, hC⟩ := sr2lnklm_U_sparse (sr2lnkTy L n) (sr2lnkM L)
      (sr2lnkBp L n) hg hty' hex (sr2lnkMult_spec hL.blk n j)
    -- the column rate
    have hC0 : 0 < sr2lnkCol L j := sr2lnkColOf_pos hr hb
    have hCc : sr2lnkCol L j = p.c := by
      simp only [sr2lnkCol, sr2lnkColOf, hr]; simp [p, hdn, hgt]
    have hax : sr2lnkCol L j * ((p.axes gt).r - (p.axes gt).d) = (L.blk j).s.R - row.m ∧
        sr2lnkCol L j * (p.axes gt).m =
          row.chunks.1 + row.chunks.2.1 + row.chunks.2.2.1 + row.chunks.2.2.2 ∧
        sr2lnkCol L j * (p.axes gt).d = row.chunks.1 + row.chunks.2.1 := by
      have hc0 : p.c ≠ 0 := by rw [← hCc]; exact hC0.ne'
      simp only [Sr2ProductRec.axes, hCc, er, em, ed]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
    -- content counts
    have hP : sr2lnksPos L nc g = sr2lnkPosRow L nc (L.blk j).s (L.blk j).w row := by
      simp [sr2lnksPos, hg, sr2lnkPosOf, j, hr]
    have mem : ∀ q ∈ [(L.blk j).s.R - row.m, row.chunks.1, row.chunks.2.1, row.chunks.2.2.1,
        row.chunks.2.2.2], q ∈ sr2lnkRatesOf (L.blk j) := by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      simp only [sr2lnkRatesOf, hr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rcases hq with h | h | h | h | h <;> subst h <;> simp
    have c := fun k q hq hq0 => sr2lnkP_cast L k j (q := q) (mem q hq) hq0
    have eOT : (sr2lnksOT L nc g : ℚ) = sr2lnkBp L nc * ((L.blk j).s.R - row.m) := by
      simp only [sr2lnksOT, hP, sr2lnkPosRow]; exact c nc _ (by simp) hno0
    have eOS : (sr2lnksOS L nc g : ℚ) = sr2lnkBp L nc * (row.chunks.1 + row.chunks.2.1) := by
      simp only [sr2lnksOS, hP, sr2lnkPosRow]; push_cast
      rw [c nc row.chunks.1 (by simp) hoi0, c nc row.chunks.2.1 (by simp) hof0]; ring
    have eCH : (sr2lnksCH L nc g : ℚ) = sr2lnkBp L nc * (row.chunks.2.2.1 + row.chunks.2.2.2) := by
      simp only [sr2lnksCH, hP, sr2lnkPosRow]; push_cast
      rw [c nc row.chunks.2.2.1 (by simp) hyi0, c nc row.chunks.2.2.2 (by simp) hyf0]; ring
    -- `MQ · o ≥ 1`
    have hMQo : (1 : ℚ) ≤ sr2lnkBp L 1 * (row.chunks.1 + row.chunks.2.1) := by
      have h1 := c 1 row.chunks.1 (by simp) hoi0
      have h2 := c 1 row.chunks.2.1 (by simp) hof0
      have hpos : 0 < row.chunks.1 + row.chunks.2.1 := lt_of_le_of_ne (by linarith) (Ne.symm ho)
      have hbp1 : (0 : ℚ) < sr2lnkBp L 1 := by
        unfold sr2lnkBp; exact_mod_cast Nat.mul_pos one_pos
          (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
      have hsum : (0 : ℚ) < ((sr2lnkP L 1 row.chunks.1 + sr2lnkP L 1 row.chunks.2.1 : ℕ) : ℚ) := by
        push_cast; rw [h1, h2]; nlinarith
      have : 1 ≤ sr2lnkP L 1 row.chunks.1 + sr2lnkP L 1 row.chunks.2.1 := by
        exact_mod_cast hsum
      have h3 : (1 : ℚ) ≤ ((sr2lnkP L 1 row.chunks.1 + sr2lnkP L 1 row.chunks.2.1 : ℕ) : ℚ) := by
        exact_mod_cast this
      push_cast at h3; rw [h1, h2] at h3; linarith
    have hbp : ∀ k, (sr2lnkBp L k : ℚ) = k * sr2lnkBp L 1 := fun k => by
      unfold sr2lnkBp; push_cast; ring
    have hn : (n : ℚ) = nc + ∑ g ∈ range L.nb, (sr2lnkpKl L nc g : ℚ) := by
      simp [n, sr2lnkpN]
    have hKg : (sr2lnkpKl L nc g : ℚ) ≤ ∑ g ∈ range L.nb, (sr2lnkpKl L nc g : ℚ) :=
      Finset.single_le_sum (f := fun g => (sr2lnkpKl L nc g : ℚ)) (fun _ _ => Nat.cast_nonneg _)
        (mem_range.mpr hg)
    have hb1 : (0 : ℚ) ≤ sr2lnkBp L 1 := Nat.cast_nonneg _
    have hT0 : (0 : ℚ) ≤ ∑ g ∈ range L.nb, (sr2lnkpKl L nc g : ℚ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hncn : (nc : ℚ) ≤ n := by rw [hn]; linarith
    have hy0 : (0 : ℚ) ≤ row.chunks.2.2.1 + row.chunks.2.2.2 := by linarith
    refine ⟨eA, eB, eC, hU, ?_, ?_, ?_⟩
    · have : (sr2lnksOT L nc g : ℚ) ≤ eA := by
        rw [eOT, hA, mul_assoc, hax.1, hbp, hbp n]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hncn hb1) hno0
      exact_mod_cast this
    · have : (sr2lnksOS L nc g : ℚ) ≤ eC := by
        rw [eOS, hC, mul_assoc, hax.2.2, hbp, hbp n]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hncn hb1) (by linarith)
      exact_mod_cast this
    · have : ((sr2lnksOS L nc g + sr2lnksCH L nc g + sr2lnkpKl L nc g : ℕ) : ℚ) ≤ eB := by
        push_cast
        rw [eOS, eCH, hB, mul_assoc, hax.2.1, hbp nc, hbp n, hn]
        set K := (sr2lnkpKl L nc g : ℚ)
        set T := ∑ g ∈ range L.nb, (sr2lnkpKl L nc g : ℚ)
        set o := row.chunks.1 + row.chunks.2.1
        set y1 := row.chunks.2.2.1
        set y2 := row.chunks.2.2.2
        set B1 := (sr2lnkBp L 1 : ℚ)
        have hmq : 1 ≤ B1 * (o + y1 + y2) := by
          have : B1 * o ≤ B1 * (o + y1 + y2) := mul_le_mul_of_nonneg_left (by linarith) hb1
          linarith
        have h := mul_le_mul_of_nonneg_left hmq hT0
        have e : (↑nc + T) * B1 * (row.chunks.1 + row.chunks.2.1 + y1 + y2) -
            (↑nc * B1 * o + ↑nc * B1 * (y1 + y2) + K) = T * (B1 * (o + y1 + y2)) - K := by
          simp only [o]; ring
        linarith
      exact_mod_cast this
  refine ⟨fun g hd => ?_, fun g hd => ?_, fun g hd => ?_⟩
  · obtain ⟨eA, eB, eC, hU, h1, -, -⟩ := key g hd
    rw [hU]; exact Nat.pow_le_pow_right (by norm_num) h1
  · obtain ⟨eA, eB, eC, hU, -, -, h3⟩ := key g hd
    rw [hU]
    set K := sr2lnkbK (sr2lnksOT L nc g) (sr2lnksOS L nc g) (sr2lnksCH L nc g)
    calc 2 ^ (sr2lnksOS L nc g + sr2lnksCH L nc g) * (2 * K)
        ≤ 2 ^ (sr2lnksOS L nc g + sr2lnksCH L nc g) * 2 ^ sr2lnkpKl L nc g :=
          Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by norm_num) _).le
      _ = 2 ^ (sr2lnksOS L nc g + sr2lnksCH L nc g + sr2lnkpKl L nc g) := (pow_add _ _ _).symm
      _ ≤ 2 ^ eB := Nat.pow_le_pow_right (by norm_num) h3
  · obtain ⟨eA, eB, eC, hU, -, h2, -⟩ := key g hd
    rw [hU]; exact Nat.pow_le_pow_right (by norm_num) h2

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(d) nested kind: the family map and the math half (`ModSr2LayNestedKindDoneFam`)

**The family** `sr2lnkFamOf hk hL nc om lab est T` at block multiplier `n = sr2lnkpN L nc`
with capacities `sr2lnkp_caps hk hL nc` (ModSr2LayNestedKindDimsCaps):
* digits `sr2lnkdNd`, radix `sr2lnkdRadOf`, pool box `sr2lnkdNPv … nP`, frame `sr2lnkdFrame`
  (ModSr2LayNestedKindFamDigit);
* tuples `sr2ltmTups inst (fam.pv π) (frame φ) rd ξ (lab … φ) nP`, `etup = (lab … φ).etup`
  (multi-receiver builder ModSr2LayTupMulti);
* estimator `pe = (est …).pe nd rad` and `peB = pe []` (the cell-factorized rational estimator
  ModSr2LayNestedKindEst);
* histogram tile `(T.tl η)[T.si …]`.

Parameters still to be fixed by their owners:
* `om` (omitted chunk permutations, finite search): estimator side;
* `est`: the nested test data (tag pairs × blocks, `θ^{σ_β}` cells);

**Math half.** `sr2lnkx_math` builds `Sr2lnkMath S L (sr2lnkpN L nc) (sr2lnkFamOf …)` from
`Sr2lnkxHyp` (the dims, tuple and link bundles of ModSr2LayNestedKindDoneOK, with common constants
per `η`). `sr2lnkx_kind` adds the RAM half.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Fam

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ)

/-- The omitted chunk permutations of the nested family (one per group and chunk). -/
abbrev Sr2lnkxOm (L : Sr2LaySpec) (nc : ℕ) :=
  (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g))

/-- A labelling map on the nested frames at `n = sr2lnkpN L nc`. -/
abbrev Sr2lnkxLabMap (L : Sr2LaySpec) (nc : ℕ) (hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc)
    (om : Sr2lnkxOm L nc) :=
  (η : ℚ) → (N : ℕ) → (es : List ℕ) → {numR numI numJ w nP : ℕ} →
    SrListInst numR numI numJ w → (Fin numJ → Fin nP) → Sr2lcRd numI w →
    (Fin (sr2lnkdNd L (sr2lnkpN L nc) nc hcap om η N es) →
      Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc hcap om η N es)) →
    Sr2ltmLab numR numJ (sr2lnkdNPv L (sr2lnkpN L nc) nc hcap om η N es nP)

/-- An estimator-data map. -/
abbrev Sr2lnkxEstMap :=
  (η : ℚ) → (N : ℕ) → (es : List ℕ) → {numR numI numJ w nP : ℕ} →
    SrListInst numR numI numJ w → (Fin numJ → Fin nP) → Sr2lcRd numI w → Sr2lnkeData

/-- Histogram tiles: a list per slack and an in-range index per instance shape. -/
structure Sr2lnkxTiles where
  tl : ℚ → List (ℚ × ℚ × ℚ)
  si : ℚ → ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ
  si_lt : ∀ η N es a b c, si η N es a b c < (tl η).length
  pos : ∀ η, ∀ s ∈ tl η, 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2

/-- **The nested family map.** -/
noncomputable def sr2lnkFamOf (om : Sr2lnkxOm L nc)
    (lab : Sr2lnkxLabMap L nc (sr2lnkp_caps hk hL nc) om) (est : Sr2lnkxEstMap)
    (T : Sr2lnkxTiles) : ℚ → Sr2lcFamMap :=
  fun η N es {numR numI numJ w nP} inst π rd =>
    { nd := sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es
      rad := sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es
      nPv := sr2lnkdNPv L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es nP
      hPv := le_max_left _ _
      frame := fun φ =>
        sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es (numR := numR) π φ
      tups := fun φ ξ => sr2ltmTups inst (fun j => Fin.castLE (le_max_left _ _) (π j))
        (sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es (numR := numR) π φ)
        rd ξ (lab η N es inst π rd φ) nP
      etup := fun φ => (lab η N es inst π rd φ).etup
      pe := (est η N es inst π rd).pe
        (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es)
        (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es)
      peB := (est η N es inst π rd).pe
        (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es)
        (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) []
      si := T.si η N es numR numI numJ
      tile := (T.tl η)[T.si η N es numR numI numJ]'(T.si_lt _ _ _ _ _ _) }

/-- **The open hypotheses** of the math half at slack multiplier `kη`: per `η > 0`, common
constants `N0, C0, K0` such that on every instance with the tally preconditions the dims, tuple
and link bundles hold and the estimator data is sound. -/
def Sr2lnkxHyp (om : Sr2lnkxOm L nc) (lab : Sr2lnkxLabMap L nc (sr2lnkp_caps hk hL nc) om)
    (est : Sr2lnkxEstMap) (T : Sr2lnkxTiles) (kη : ℕ) (ηmax : ℚ) : Prop :=
  ∀ η : ℚ, 0 < η → η ≤ ηmax → ∃ (N0 : ℕ) (C0 : ℝ) (K0 : ℕ), 1 ≤ N0 ∧ 0 ≤ C0 ∧
    ∀ (lim : Light.Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
      Sr2lnkxDimsAt S L (sr2lnkMenu L (sr2lnkpN L nc)) N es (kη * η) C0 K0 inst π
          (Sr2lcRd.ofCsr csr)
          (sr2lnkFamOf hk hL nc om lab est T η N es inst π (Sr2lcRd.ofCsr csr)) ∧
        Sr2lnkxTupAt S L N es (kη * η) C0 K0 inst π
          (sr2lnkFamOf hk hL nc om lab est T η N es inst π (Sr2lcRd.ofCsr csr))
          (lab η N es inst π (Sr2lcRd.ofCsr csr)) ∧
        Sr2lnkxLinkAt S L N es (kη * η) C0 K0
          (sr2lnkFamOf hk hL nc om lab est T η N es inst π (Sr2lcRd.ofCsr csr))
          (est η N es inst π (Sr2lcRd.ofCsr csr)) ∧
        (est η N es inst π (Sr2lcRd.ofCsr csr)).OK

/-- **The math half** from the open hypotheses. -/
noncomputable def sr2lnkx_math (om : Sr2lnkxOm L nc)
    (lab : Sr2lnkxLabMap L nc (sr2lnkp_caps hk hL nc) om) (est : Sr2lnkxEstMap)
    (T : Sr2lnkxTiles) (kη : ℕ) {ηmax : ℚ} (hηmax : 0 < ηmax)
    (H : Sr2lnkxHyp hk hL nc om lab est T kη ηmax) :
    Sr2lnkMath S L (sr2lnkpN L nc) (sr2lnkFamOf hk hL nc om lab est T) where
  kη := kη
  ηmax := ηmax
  ηmax_pos := hηmax
  tiles := T.tl
  tiles_pos := T.pos
  famOK := fun η hη hηm => by
    obtain ⟨N0, C0, K0, hN0, hC0, h⟩ := H η hη hηm
    refine ⟨N0, C0, K0, hN0, hC0, fun lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE
      hN hpre => ?_⟩
    obtain ⟨HD, HT, HL, hE⟩ := h lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre
    exact sr2lnkx_famOK S L _ N es _ C0 K0 inst π (Sr2lcRd.ofCsr csr) _ _ hE
      (sr2lnkdRad_pos _) (lab η N es inst π (Sr2lcRd.ofCsr csr)) (fun _ _ => rfl) (fun _ => rfl)
      rfl rfl csr.heOff_mono HD HT HL
  tile_at := fun η N es {numR numI numJ w nP} inst π rd => by
    simp only [sr2lnkFamOf, List.getElem?_eq_getElem (T.si_lt η N es numR numI numJ)]

/-- **Nested kind data** from the open hypotheses and the RAM half. -/
theorem sr2lnkx_kind {m : ℕ} (har : Sr2Arity S m) (om : Sr2lnkxOm L nc)
    (lab : Sr2lnkxLabMap L nc (sr2lnkp_caps hk hL nc) om) (est : Sr2lnkxEstMap)
    (T : Sr2lnkxTiles) (kη : ℕ) {ηmax : ℚ} (hηmax : 0 < ηmax)
    (H : Sr2lnkxHyp hk hL nc om lab est T kη ηmax)
    (R : Sr2lnkRam S L (sr2lnkpN L nc) (sr2lnkFamOf hk hL nc om lab est T) kη ηmax) :
    Sr2lnkKind S L :=
  sr2lnk_kind_of_parts har (sr2lnkx_math hk hL nc om lab est T kη hηmax H) R

end Fam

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
# W16(d) nested kind: the split condition `hZ` (`ModSr2LayNestedKindTupZ`)

Nested item 3 (tuples), part 7. Prefix `sr2lnkt`.

`sr2lnkt_split_hZ`: for the instance split `sr2lnkdSplitOf`, `hi g ≤ tg g ∧ yi g ≤ ch g`
(the hypothesis of `sr2lnkt_yOf_ok`). This comes from the anchor guards (`innerChunk`: `yi ≤ h`;
`outerChunk`: `h + yf ≤ k`) and floor superadditivity of the position counts.
-/

namespace APSPResearch.Modular.SharedRows

/-- Chunk guards of a nested block in rate form: `yi ≤ h`, `h + yf ≤ k`. -/
theorem sr2lnkt_chunk_rates {b : Sr2Block} {pc : ℚ} {row : Sr2HighAnchor} {grouped : Bool}
    (hr : b.lrec = .nested pc row grouped) (hb : Sr2BlockOK b) :
    0 ≤ row.chunks.2.2.1 ∧ row.chunks.2.2.1 ≤ row.h ∧ 0 ≤ row.chunks.2.2.2 ∧
      row.h + row.chunks.2.2.2 ≤ row.k ∧ 0 ≤ row.h := by
  obtain ⟨-, -, -, -, hyi, hyf, hh, hhk, -⟩ := sr2lnk_rates_ok hr hb
  obtain ⟨_, _, _, H⟩ := sr2ln_blk_ok hr hb
  refine ⟨hyi, ?_, hyf, ?_, hh⟩
  · rcases H.innerChunk with ⟨_, h2⟩ | ⟨_, _, _, h4⟩ <;> linarith
  · rcases H.outerChunk with ⟨_, h2⟩ | ⟨_, _, h3⟩ <;> linarith

/-- Superadditivity of the position counts. -/
theorem sr2lnkt_P_add (L : Sr2LaySpec) (n : ℕ) {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sr2lnkP L n a + sr2lnkP L n b ≤ sr2lnkP L n (a + b) := by
  unfold sr2lnkP
  apply Nat.le_floor
  push_cast
  rw [mul_add]
  exact add_le_add (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) ha))
    (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hb))

/-- **The split condition of the instance.** -/
theorem sr2lnkt_split_hZ {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (n nc : ℕ) (hcap : Sr2lnksCaps L n nc) (η : ℚ) (N : ℕ)
    (es : List ℕ) (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))
    (g : ℕ) :
    (sr2lnkdSplitOf L n nc hcap η N es om).hi g ≤ (sr2lnksGeo L n nc hcap η N es om).tg g ∧
      (sr2lnkdSplitOf L n nc hcap η N es om).yi g ≤ (sr2lnksGeo L n nc hcap η N es om).ch g := by
  show (sr2lnksPos L nc g).h - (sr2lnksPos L nc g).yi ≤
      (sr2lnksPos L nc g).k - (sr2lnksPos L nc g).yi - (sr2lnksPos L nc g).yf ∧
    (sr2lnksPos L nc g).yi ≤ (sr2lnksPos L nc g).yi + (sr2lnksPos L nc g).yf
  refine ⟨?_, Nat.le_add_right _ _⟩
  unfold sr2lnksPos
  split_ifs with hg
  · obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL ⟨g, hg⟩
    obtain ⟨hyi, hyih, hyf, hhk, hh⟩ := sr2lnkt_chunk_rates hr (hL.blk ⟨g, hg⟩)
    unfold sr2lnkPosOf
    simp only [hr, sr2lnkPosRow]
    have a1 := sr2lnkP_mono L nc hyih
    have a2 := sr2lnkt_P_add L nc hh hyf
    have a3 := sr2lnkP_mono L nc hhk
    omega
  · exact Nat.zero_le _

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(d) nested kind: the concrete labelling and estimator maps (`ModSr2LayNestedKindLinkInst`)

Prefix `sr2lnki`.

At `n = sr2lnkpN L nc`, `hcap = sr2lnkp_caps hk hL nc`, geometry `Γ = sr2lnksGeo`, split
`Y = sr2lnkdSplitOf`, power `t = sr2lnksT` and the pool box map `π' = castLE ∘ π`:
* `sr2lnkiLab`: the nested labelling `sr2lnktLab Γ t (Y.fp t φ) (sr2lnktYOf Y t (Y.fp t φ)) 0
  (np − 1) nP π'` (inside population `0`, outside `np − 1`);
* `sr2lnkiEst`: the nested tests `sr2lnkesData Y t S L N es inst π' 0 (np − 1)` (one dyadic test
  per moment, test `p·K + α`, `D = 1`, `nA = np·K`);
* **`sr2lnki_linkAt`**: `Sr2lnkxLinkAt` with `Cl = 1` and `idx p α = p·K + α`, from the
  normalizer bound `(nA + 1) Z_{pK+α} ≤ N^{F − gain + η}` and `np·K + 1 ≤ N^{K0}`.
-/

set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Finset

section Inst

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ)

/-- **The nested labelling map.** -/
noncomputable def sr2lnkiLab (om : Sr2lnkxOm L nc) :
    Sr2lnkxLabMap L nc (sr2lnkp_caps hk hL nc) om :=
  fun η N es {numR _numI numJ _w nP} inst π _rd φ =>
    sr2lnktLab (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om)
      (sr2lnksT L nc η N es)
      ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp
        (sr2lnksT L nc η N es) φ)
      (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om)
        (sr2lnksT L nc η N es)
        ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp
          (sr2lnksT L nc η N es) φ))
      inst (fun j => (Fin.castLE (le_max_left _ _) (π j) :
        Fin (sr2lnkdNPv L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es nP)))
      (sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es (numR := numR) π φ)
      0 (L.np - 1) nP

/-- **The nested estimator map.** -/
noncomputable def sr2lnkiEst (S : Sr2NodeSpec) (om : Sr2lnkxOm L nc) : Sr2lnkxEstMap :=
  fun η N es {_numR _numI numJ _w nP} inst π _rd =>
    sr2lnkesData (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om)
      (sr2lnksT L nc η N es) S L N es inst
      (fun j => (Fin.castLE (le_max_left _ _) (π j) :
        Fin (sr2lnkdNPv L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es nP)))
      0 (L.np - 1)

theorem sr2lnki_est_ok (S : Sr2NodeSpec) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (rd : Sr2lcRd numI w) : (sr2lnkiEst hk hL nc S om η N es inst π rd).OK :=
  sr2lnkes_data_ok _ _ _ _ _ _ _ _ _ _

/-- **The estimator link** of the nested family with the concrete labelling and tests, from
the normalizer bound of every moment's test and the word bound. -/
theorem sr2lnki_linkAt (om : Sr2lnkxOm L nc) (T : Sr2lnkxTiles) {η η' : ℚ} {N : ℕ}
    (hN : 2 ≤ N) {es : List ℕ} {C0 : ℝ} {K0 : ℕ} {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    (hu : ∀ p < L.np, ∀ α < L.na p, ∀ j, 0 ≤ (L.alt j p α).u)
    (hZb : ∀ p < L.np, ∀ α < L.na p,
      ((((sr2lnkiEst hk hL nc S om η N es inst π rd).nA : ℚ) +
          1 / (sr2lnkiEst hk hL nc S om η N es inst π rd).D) *
        (sr2lnkiEst hk hL nc S om η N es inst π rd).Z
          (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es)
          (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es)
          (p * sr2lnkesK L + α) : ℚ) ≤
        sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) -
          L.gain p α (es.map (srExchRate N)) + sr2LSlack / 4 + η'))
    (hword : L.np * sr2lnkesK L + 1 ≤ N ^ K0) :
    Sr2lnkxLinkAt S L N es η' C0 K0
      (sr2lnkFamOf hk hL nc om (sr2lnkiLab hk hL nc om) (sr2lnkiEst hk hL nc S om) T η N es
        inst π rd)
      (sr2lnkiEst hk hL nc S om η N es inst π rd) := by
  refine ⟨⟨fun p α => p * sr2lnkesK L + α, 1, zero_le_one, fun p hp α hα =>
    ⟨sr2lnkes_idx_lt L hp hα, fun φ => ?_, ?_⟩⟩, ?_⟩
  · exact sr2lnkes_link _ _ S L hN es inst _ rd sr2lcξ0 0 (L.np - 1)
      (sr2lnkt_split_hZ hk hL _ _ _ η N es om) (sr2lnks_G _ _ _ _ _ _)
      (sr2lnkes_na_lt L hp hα) (hu p hp α hα) φ
  · rw [one_mul]; exact hZb p hp α hα
  · show 1 * (L.np * sr2lnkesK L) + 1 ≤ N ^ K0
    rw [one_mul]; exact hword

end Inst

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
# W16(d) nested kind: the dims bounds of the instance frame (`ModSr2LayNestedKindDims`)

Prefix `sr2lnkq`.

**Template exponents** (`sr2lnkq_tmpl_exp`). At capacity length `b′ = sr2lnkBp L n`, one block of
template `j` (all its `mult_j` unit copies) has `BC = 2^{eBC}`, `AB = 2^{eAB}`, `AC = 2^{eAC}` with
* `eBC = b′ (A − X)` (sparse: `mult·M = b′c`; dense: column rate `1`, `BC = 2^{b′c}`);
* sparse: `eAB = b′ (w − G + k − y)` (`u − m_U`), `eAC = 0` (`l = r`);
* dense: `eAB = b′ u = b′ (w − G + o + k)`, `eAC = b′ l = b′ (R − m + o)`.
The content (at `b = sr2lnkBp L nc ≤ b′`) fits: row prefix (dense `n_o + o`) `≤ eAC`, middle prefix
(slot + tag minus chunks, dense also chunks + omitted sources) `≤ eAB`.

**The three bounds** (`sr2lnkq_hI`, `sr2lnkq_hRP`, `sr2lnkq_hMP`) and the frame field
`sr2lnkq_frame_ok`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Fields of a grouped entry -/

theorem sr2lnkq_mix_fields {H : ℕ} (ty : Fin H → IncFactor) (ks : Fin H → ℕ) (M : ℕ) :
    (incMixDims (sr2itFactors ty ks) M).BC = ∏ j, ((ty j).dims1 M).BC ^ (ks j * (ty j).mult) ∧
    (incMixDims (sr2itFactors ty ks) M).AB = ∏ j, ((ty j).dims1 M).AB ^ (ks j * (ty j).mult) ∧
    (incMixDims (sr2itFactors ty ks) M).AC = ∏ j, ((ty j).dims1 M).AC ^ (ks j * (ty j).mult) ∧
    (incMixDims (sr2itFactors ty ks) M).ACU = ∏ j, ((ty j).dims1 M).ACU ^ (ks j * (ty j).mult) ∧
    (incMixDims (sr2itFactors ty ks) M).ABU = ∏ j, ((ty j).dims1 M).ABU ^ (ks j * (ty j).mult) ∧
    (incMixDims (sr2itFactors ty ks) M).CU = ∏ j, ((ty j).dims1 M).CU ^ (ks j * (ty j).mult) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sr2ib_incMixDims_fields M (sr2itFactors ty ks)
  simp only [sr2itFactors, List.map_ofFn, List.prod_ofFn, Function.comp_def, sr2itScale_dims1,
    sr2itScale_mult] at h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- `∏ (2^e)^k = 2^{Σ k e}`. -/
theorem sr2lnkq_prod_pow {H : ℕ} (ks e : Fin H → ℕ) :
    ∏ j, (2 ^ e j) ^ ks j = 2 ^ ∑ j, ks j * e j := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun j _ => by rw [← pow_mul, Nat.mul_comm]

/-! ## 2. Template exponents -/

/-- A dense template: its factor and column rate. -/
theorem sr2lnkq_tmpl_dense {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (n : ℕ) (j : Fin L.nb)
    (hd : sr2lnklmDense (sr2lnkTy L n) j = true) :
    ∃ pc row grouped, (L.blk j).lrec = .nested pc row grouped ∧
      (∀ m, sr2lnkTyOf (L.blk j) m = .dense (sr2lnProd (L.blk j).s row).l
        (sr2lnProd (L.blk j).s row).u (sr2lnProd (L.blk j).s row).c m) ∧ sr2lnkCol L j = 1 := by
  obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
  have hd' : (match sr2lnkTy L n j with | .dense .. => true | .sparse .. => false) = true := by
    unfold sr2lnklmDense at hd; rw [dite_cond_eq_true (eq_true j.isLt)] at hd; exact hd
  have hty : ∀ m, sr2lnkTyOf (L.blk j) m = sr2lnFactor (L.blk j).s row m := fun m => by
    simp only [sr2lnkTyOf, hr]
  rw [sr2lnkTy, hty] at hd'
  have hF : ∀ m, sr2lnFactor (L.blk j).s row m =
      match (sr2lnProd (L.blk j).s row).isDense, (sr2lnProd (L.blk j).s row).gate with
      | false, some g => .sparse ((sr2lnProd (L.blk j).s row).axes g) m
      | _, _ => .dense (sr2lnProd (L.blk j).s row).l (sr2lnProd (L.blk j).s row).u
          (sr2lnProd (L.blk j).s row).c m := fun m => rfl
  rw [hF] at hd'
  refine ⟨pc, row, grouped, hr, ?_⟩
  cases hdn : (sr2lnProd (L.blk j).s row).isDense <;>
    cases hgt : (sr2lnProd (L.blk j).s row).gate <;> simp only [hdn, hgt] at hd'
  · exact ⟨fun m => by rw [hty, hF]; simp only [hdn, hgt],
      by simp only [sr2lnkCol, sr2lnkColOf, hr, hdn, hgt]⟩
  · simp at hd'
  · exact ⟨fun m => by rw [hty, hF]; simp only [hdn, hgt],
      by simp only [sr2lnkCol, sr2lnkColOf, hr, hdn, hgt]⟩
  · exact ⟨fun m => by rw [hty, hF]; simp only [hdn, hgt],
      by simp only [sr2lnkCol, sr2lnkColOf, hr, hdn, hgt]⟩

/-- **Template exponents** at capacity multiplier `n`. -/
theorem sr2lnkq_tmpl_exp {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (n : ℕ) (j : Fin L.nb) :
    ∃ eBC eAB eAC : ℕ,
      ((sr2lnkTy L n j).dims1 (sr2lnkM L)).BC ^ (sr2lnkTy L n j).mult = 2 ^ eBC ∧
      ((sr2lnkTy L n j).dims1 (sr2lnkM L)).AB ^ (sr2lnkTy L n j).mult = 2 ^ eAB ∧
      ((sr2lnkTy L n j).dims1 (sr2lnkM L)).AC ^ (sr2lnkTy L n j).mult = 2 ^ eAC ∧
      ∀ pc row grouped, (L.blk j).lrec = .nested pc row grouped →
        (eBC : ℚ) = sr2lnkBp L n * ((L.blk j).s.A - (L.blk j).s.X) ∧
        (sr2lnklmDense (sr2lnkTy L n) j = false →
          (eAB : ℚ) = sr2lnkBp L n * ((L.blk j).w - (L.blk j).s.G + row.k -
            (row.chunks.2.2.1 + row.chunks.2.2.2)) ∧ eAC = 0) ∧
        (sr2lnklmDense (sr2lnkTy L n) j = true →
          (eAB : ℚ) = sr2lnkBp L n * ((L.blk j).w - (L.blk j).s.G +
            (row.chunks.1 + row.chunks.2.1) + row.k) ∧
          (eAC : ℚ) = sr2lnkBp L n * ((L.blk j).s.R - row.m + (row.chunks.1 + row.chunks.2.1))) := by
  have hmult := sr2lnkMult_spec hL.blk n j
  cases hD : sr2lnklmDense (sr2lnkTy L n) j with
  | false =>
    obtain ⟨pc, row, grouped, gt, hr, hdn, hgt, hty⟩ := sr2lnkc_tmpl hk hL n j hD
    obtain ⟨er, em, ed, ho⟩ := sr2lnkc_gate hgt
    set p := sr2lnProd (L.blk j).s row
    have hb := hL.blk j
    obtain ⟨-, hw, -, H⟩ := sr2ln_blk_ok hr hb
    have hok : sr2FactorOK (sr2lnkTyOf (L.blk j) 1) := by
      simp only [sr2lnkTyOf, hr]
      exact sr2ln_menuFactor_ok hL (Or.inl ⟨j, pc, row, grouped, 1, hr, rfl⟩)
    have hval : (p.axes gt).Valid := by
      rw [hty] at hok; exact hok.1
    have hex : Sr2ibExact (p.axes gt) (sr2lnkM L) := by
      intro q hq
      apply sr2ib_mul_nat (sr2ibRates_nonneg hval q hq)
      apply sr2ibDen_dvd
      refine List.mem_flatMap.mpr ⟨sr2lnkTyOf (L.blk j) 1, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
      · rw [hty]; exact hq
    have e := hex
    simp only [Sr2ibExact, Sr2ibExactL, sr2ibRates, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at e
    obtain ⟨e1, e2, -, -, -⟩ := e
    have hty' : sr2lnkTy L n j = .sparse (p.axes gt) (sr2lnkMult L n j) := hty _
    have hC0 : 0 < sr2lnkCol L j := sr2lnkColOf_pos hr hb
    have hCc : sr2lnkCol L j = p.c := by
      simp only [sr2lnkCol, sr2lnkColOf, hr]; simp [p, hdn, hgt]
    have hc0 : p.c ≠ 0 := by rw [← hCc]; exact hC0.ne'
    refine ⟨sr2lnkM L * sr2lnkMult L n j,
      ⌊(sr2lnkM L : ℚ) * ((p.axes gt).w - (p.axes gt).m)⌋₊ * sr2lnkMult L n j,
      ⌊(sr2lnkM L : ℚ) * ((p.axes gt).l - (p.axes gt).r)⌋₊ * sr2lnkMult L n j, ?_, ?_, ?_, ?_⟩
    · rw [hty']; simp [IncFactor.dims1, ShareDims.ofAxes, IncFactor.mult, ← pow_mul]
    · rw [hty']; simp [IncFactor.dims1, ShareDims.ofAxes, IncFactor.mult, ← pow_mul]
    · rw [hty']; simp [IncFactor.dims1, ShareDims.ofAxes, IncFactor.mult, ← pow_mul]
    · intro pc' row' grouped' hr'
      rw [hr] at hr'
      obtain ⟨rfl, rfl, rfl⟩ := Sr2LayRec.nested.inj hr'
      have hlr : (p.axes gt).l - (p.axes gt).r = 0 := by
        simp only [Sr2ProductRec.axes, er]
        simp [p, sr2lnProd, Sr2ProductRec.l]; ring
      refine ⟨?_, fun _ => ⟨?_, ?_⟩, fun h => absurd h (by simp)⟩
      · push_cast
        rw [mul_comm, hmult, hCc]; simp [p, sr2lnProd, Sr2ProductRec.c]
      · push_cast
        rw [e1]
        have : ((sr2lnkM L : ℚ) * ((p.axes gt).w - (p.axes gt).m)) * (sr2lnkMult L n j : ℚ) =
            ((sr2lnkMult L n j : ℚ) * sr2lnkM L) * (((p.axes gt).w - (p.axes gt).m)) := by ring
        rw [this, hmult, hCc]
        simp only [Sr2ProductRec.axes, em]
        field_simp
        simp [p, sr2lnProd, Sr2ProductRec.u, hw]
        left; ring
      · rw [hlr]; simp
  | true =>
    obtain ⟨pc, row, grouped, hr, hty, hcol⟩ := sr2lnkq_tmpl_dense hk hL n j hD
    set p := sr2lnProd (L.blk j).s row
    have hb := hL.blk j
    obtain ⟨-, hw, -, H⟩ := sr2ln_blk_ok hr hb
    have hP := H.product
    have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
    have hu := hP.u_pos; have hul := hP.u_lt_l; have huc := hP.u_lt_c
    have hex : ∀ q ∈ ([p.c, p.u, p.l] : List ℚ),
        ((⌊(sr2lnkM L : ℚ) * q⌋₊ : ℕ) : ℚ) = (sr2lnkM L : ℚ) * q := by
      intro q hq
      have hq0 : 0 ≤ q := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> linarith
      apply sr2ib_mul_nat hq0
      apply sr2ibDen_dvd
      refine List.mem_flatMap.mpr ⟨sr2lnkTyOf (L.blk j) 1, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
      · rw [hty]; exact hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hex
    obtain ⟨ec, eu, el⟩ := hex
    have hty' : sr2lnkTy L n j = .dense p.l p.u p.c (sr2lnkMult L n j) := hty _
    rw [hcol, mul_one] at hmult
    refine ⟨⌊(sr2lnkM L : ℚ) * p.c⌋₊ * sr2lnkMult L n j,
      ⌊(sr2lnkM L : ℚ) * p.u⌋₊ * sr2lnkMult L n j,
      ⌊(sr2lnkM L : ℚ) * p.l⌋₊ * sr2lnkMult L n j, ?_, ?_, ?_, ?_⟩
    · rw [hty']; simp [IncFactor.dims1, IncFactor.mult, ← pow_mul]
    · rw [hty']; simp [IncFactor.dims1, IncFactor.mult, ← pow_mul]
    · rw [hty']; simp [IncFactor.dims1, IncFactor.mult, ← pow_mul]
    · intro pc' row' grouped' hr'
      rw [hr] at hr'
      obtain ⟨rfl, rfl, rfl⟩ := Sr2LayRec.nested.inj hr'
      have key : ∀ q : ℚ, ((⌊(sr2lnkM L : ℚ) * q⌋₊ : ℕ) : ℚ) = (sr2lnkM L : ℚ) * q →
          ((⌊(sr2lnkM L : ℚ) * q⌋₊ * sr2lnkMult L n j : ℕ) : ℚ) = sr2lnkBp L n * q := by
        intro q hq
        push_cast; rw [hq, ← hmult]; ring
      refine ⟨?_, fun h => absurd h (by simp), fun _ => ⟨?_, ?_⟩⟩
      · rw [key _ ec]; simp [p, sr2lnProd, Sr2ProductRec.c]
      · rw [key _ eu]; simp [p, sr2lnProd, Sr2ProductRec.u, hw]
      · rw [key _ el]; simp [p, sr2lnProd, Sr2ProductRec.l]; left; ring

/-! ## 3. Content counts -/

/-- **Content counts of a nested block** at content multiplier `nc` (rationals). -/
theorem sr2lnkq_content {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (nc : ℕ)
    (j : Fin L.nb) {pc : ℚ} {row : Sr2HighAnchor} {grouped : Bool}
    (hr : (L.blk j).lrec = .nested pc row grouped) :
    (sr2lnksSL L nc j : ℚ) = sr2lnkBp L nc * ((L.blk j).w - (L.blk j).s.G) ∧
      (sr2lnksTG L nc j : ℚ) = sr2lnkBp L nc * (row.k - (row.chunks.2.2.1 + row.chunks.2.2.2)) ∧
      (sr2lnksCH L nc j : ℚ) = sr2lnkBp L nc * (row.chunks.2.2.1 + row.chunks.2.2.2) ∧
      (sr2lnksOS L nc j : ℚ) = sr2lnkBp L nc * (row.chunks.1 + row.chunks.2.1) ∧
      (sr2lnksOT L nc j : ℚ) = sr2lnkBp L nc * ((L.blk j).s.R - row.m) ∧
      ((sr2lnksFT L nc j + sr2lnksFS L nc j + sr2lnksUS L nc j : ℕ) : ℚ) =
        sr2lnkBp L nc * sr2lnkOuterOf (L.blk j) := by
  have hb := hL.blk j
  obtain ⟨-, -, e3⟩ := sr2lnkPos_eqs nc hr hb
  obtain ⟨_, hw, _, H⟩ := sr2ln_blk_ok hr hb
  obtain ⟨_, _, hoi0, hof0, hyi, hyf, _, _, _, hno0, hG0, hGw, hk0, _⟩ := sr2lnk_rates_ok hr hb
  have hP : sr2lnksPos L nc j = sr2lnkPosOf L nc j := by simp [sr2lnksPos, j.isLt]
  have hPr : sr2lnkPosOf L nc j = sr2lnkPosRow L nc (L.blk j).s (L.blk j).w row := by
    simp only [sr2lnkPosOf, hr]
  have mem : ∀ q ∈ [row.chunks.1, row.chunks.2.1, row.chunks.2.2.1, row.chunks.2.2.2, row.k,
      (L.blk j).w, (L.blk j).s.G, (L.blk j).s.R - row.m], q ∈ sr2lnkRatesOf (L.blk j) := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    simp only [sr2lnkRatesOf, hr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases hq with h | h | h | h | h | h | h | h <;> subst h <;> simp
  have c := fun q hq hq0 => sr2lnkP_cast L nc j (q := q) (mem q hq) hq0
  have coi := c row.chunks.1 (by simp) hoi0
  have cof := c row.chunks.2.1 (by simp) hof0
  have cyi := c row.chunks.2.2.1 (by simp) hyi
  have cyf := c row.chunks.2.2.2 (by simp) hyf
  have ck := c row.k (by simp) hk0
  have cw := c (L.blk j).w (by simp) (by linarith)
  have cG := c (L.blk j).s.G (by simp) hG0
  have cno := c ((L.blk j).s.R - row.m) (by simp) hno0
  have hyk : row.chunks.2.2.1 + row.chunks.2.2.2 ≤ row.k := by
    have hic := H.innerChunk; have hoc := H.outerChunk
    rcases hic with ⟨-, h1⟩ | ⟨-, -, -, h1⟩ <;> rcases hoc with ⟨-, h2⟩ | ⟨-, -, h2⟩ <;> linarith
  have hbp : (0 : ℚ) ≤ sr2lnkBp L nc := Nat.cast_nonneg _
  have hyk' : sr2lnkP L nc row.chunks.2.2.1 + sr2lnkP L nc row.chunks.2.2.2 ≤
      sr2lnkP L nc row.k := by
    have : ((sr2lnkP L nc row.chunks.2.2.1 + sr2lnkP L nc row.chunks.2.2.2 : ℕ) : ℚ) ≤
        (sr2lnkP L nc row.k : ℕ) := by push_cast; rw [cyi, cyf, ck]; nlinarith
    exact_mod_cast this
  have hGw' : sr2lnkP L nc (L.blk j).s.G ≤ sr2lnkP L nc (L.blk j).w := sr2lnkP_mono L nc hGw.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [sr2lnksSL, hP, hPr, sr2lnkPosRow]
    rw [Nat.cast_sub hGw', cw, cG]; ring
  · simp only [sr2lnksTG, hP, hPr, sr2lnkPosRow]
    rw [Nat.sub_sub, Nat.cast_sub hyk']; push_cast; rw [ck, cyi, cyf]; ring
  · simp only [sr2lnksCH, hP, hPr, sr2lnkPosRow]; push_cast; rw [cyi, cyf]; ring
  · simp only [sr2lnksOS, hP, hPr, sr2lnkPosRow]; push_cast; rw [coi, cof]; ring
  · simp only [sr2lnksOT, hP, hPr, sr2lnkPosRow]; exact cno
  · simp only [sr2lnksFT, sr2lnksFS, sr2lnksUS, hP]
    rw [← e3]; push_cast; ring

/-! ## 4. The three dims bounds -/

section Bounds

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  {n nc : ℕ} (hcap : Sr2lnksCaps L n nc) (hn : nc ≤ n) {η : ℚ} {N : ℕ} {es : List ℕ}
  (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))
include hk hL hn

/-- The capacity multipliers in rationals. -/
theorem sr2lnkq_bp_le : (sr2lnkBp L nc : ℚ) ≤ sr2lnkBp L n := by
  exact_mod_cast Nat.mul_le_mul_right _ hn

/-- The dims of the instance entry as powers of two. -/
theorem sr2lnkq_ent_dims (eBC eAB eAC : Fin L.nb → ℕ)
    (hBC : ∀ j, ((sr2lnkTy L n j).dims1 (sr2lnkM L)).BC ^ (sr2lnkTy L n j).mult = 2 ^ eBC j)
    (hAB : ∀ j, ((sr2lnkTy L n j).dims1 (sr2lnkM L)).AB ^ (sr2lnkTy L n j).mult = 2 ^ eAB j)
    (hAC : ∀ j, ((sr2lnkTy L n j).dims1 (sr2lnkM L)).AC ^ (sr2lnkTy L n j).mult = 2 ^ eAC j) :
    (incMixDims (sr2lnksEnt L n nc η N es).1 (sr2lnksEnt L n nc η N es).2).BC =
        2 ^ ∑ j, sr2lnksKs L nc η N es j * eBC j ∧
      (incMixDims (sr2lnksEnt L n nc η N es).1 (sr2lnksEnt L n nc η N es).2).AB =
        2 ^ ∑ j, sr2lnksKs L nc η N es j * eAB j ∧
      (incMixDims (sr2lnksEnt L n nc η N es).1 (sr2lnksEnt L n nc η N es).2).AC =
        2 ^ ∑ j, sr2lnksKs L nc η N es j * eAC j := by
  obtain ⟨h1, h2, h3, -⟩ := sr2lnkq_mix_fields (sr2lnkTy L n) (sr2lnksKs L nc η N es) (sr2lnkM L)
  have e : ∀ (a : ℕ) (k m e : ℕ), a ^ m = 2 ^ e → a ^ (k * m) = (2 ^ e) ^ k := by
    intro a k m e h; rw [Nat.mul_comm, pow_mul, h]
  refine ⟨?_, ?_, ?_⟩
  · show (incMixDims (sr2itFactors (sr2lnkTy L n) (sr2lnksKs L nc η N es)) (sr2lnkM L)).BC = _
    rw [h1, ← sr2lnkq_prod_pow]; exact Finset.prod_congr rfl fun j _ => e _ _ _ _ (hBC j)
  · show (incMixDims (sr2itFactors (sr2lnkTy L n) (sr2lnksKs L nc η N es)) (sr2lnkM L)).AB = _
    rw [h2, ← sr2lnkq_prod_pow]; exact Finset.prod_congr rfl fun j _ => e _ _ _ _ (hAB j)
  · show (incMixDims (sr2itFactors (sr2lnkTy L n) (sr2lnksKs L nc η N es)) (sr2lnkM L)).AC = _
    rw [h3, ← sr2lnkq_prod_pow]; exact Finset.prod_congr rfl fun j _ => e _ _ _ _ (hAC j)

/-- The row-prefix capacity `PR t = 2^{t Σ_j ks_j (wR₀ + wR₁)}`. -/
theorem sr2lnkq_PR (t : ℕ) : (sr2lnksGeo L n nc hcap η N es om).PR t =
    2 ^ (t * ∑ j : Fin L.nb, sr2lnksKs L nc η N es j *
      ∑ q ∈ range 2, (sr2lnksGeo L n nc hcap η N es om).wR j q) := by
  unfold Sr2lnklGeo.PR Sr2lnklGeo.rR
  rw [sr2lnklm_bsR_prod _ _ _ _ _ _ (sr2lnksGeo L n nc hcap η N es om).ks_le, sr2lnks_G,
    sr2lnks_geo_ks, sr2lnks_sum_range]

/-- The middle-prefix capacity `PM t = 2^{t Σ_j ks_j Σ_{q<4} wM_q}`. -/
theorem sr2lnkq_PM (t : ℕ) : (sr2lnksGeo L n nc hcap η N es om).PM t =
    2 ^ (t * ∑ j : Fin L.nb, sr2lnksKs L nc η N es j *
      ∑ q ∈ range 4, (sr2lnksGeo L n nc hcap η N es om).wM j q) := by
  unfold Sr2lnklGeo.PM Sr2lnklGeo.rM
  rw [sr2lnklm_bsR_prod _ _ _ _ _ _ (sr2lnksGeo L n nc hcap η N es om).ks_le, sr2lnks_G,
    sr2lnks_geo_ks, sr2lnks_sum_range]

/-- Per template: the row prefix fits `eAC`, the middle prefix fits `eAB`. -/
theorem sr2lnkq_blk_fit (j : Fin L.nb) {eAB eAC : ℕ}
    (h : ∀ pc row grouped, (L.blk j).lrec = .nested pc row grouped →
      (sr2lnklmDense (sr2lnkTy L n) j = false →
          (eAB : ℚ) = sr2lnkBp L n * ((L.blk j).w - (L.blk j).s.G + row.k -
            (row.chunks.2.2.1 + row.chunks.2.2.2)) ∧ eAC = 0) ∧
        (sr2lnklmDense (sr2lnkTy L n) j = true →
          (eAB : ℚ) = sr2lnkBp L n * ((L.blk j).w - (L.blk j).s.G +
            (row.chunks.1 + row.chunks.2.1) + row.k) ∧
          (eAC : ℚ) = sr2lnkBp L n * ((L.blk j).s.R - row.m + (row.chunks.1 + row.chunks.2.1)))) :
    ∑ q ∈ range 2, (sr2lnksGeo L n nc hcap η N es om).wR j q ≤ eAC ∧
      ∑ q ∈ range 4, (sr2lnksGeo L n nc hcap η N es om).wM j q ≤ eAB := by
  obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
  obtain ⟨hs, hd⟩ := h pc row grouped hr
  obtain ⟨cSL, cTG, cCH, cOS, cOT, -⟩ := sr2lnkq_content hL nc j hr
  have hb := hL.blk j
  obtain ⟨_, _, hoi0, hof0, hyi, hyf, _, _, _, hno0, hG0, hGw, hk0, _⟩ := sr2lnk_rates_ok hr hb
  obtain ⟨-, -, -, H⟩ := sr2ln_blk_ok hr hb
  have hyk : row.chunks.2.2.1 + row.chunks.2.2.2 ≤ row.k := by
    have hic := H.innerChunk; have hoc := H.outerChunk
    rcases hic with ⟨-, h1⟩ | ⟨-, -, -, h1⟩ <;> rcases hoc with ⟨-, h2⟩ | ⟨-, -, h2⟩ <;> linarith
  have hbp := sr2lnkq_bp_le hk hL hn
  have hb0 : (0 : ℚ) ≤ sr2lnkBp L nc := Nat.cast_nonneg _
  have hle : ∀ x : ℚ, 0 ≤ x → (sr2lnkBp L nc : ℚ) * x ≤ sr2lnkBp L n * x :=
    fun x hx => mul_le_mul_of_nonneg_right hbp hx
  cases hD : sr2lnklmDense (sr2lnkTy L n) j with
  | false =>
    obtain ⟨eB, eC⟩ := hs hD
    simp [Finset.sum_range_succ, Sr2lnklGeo.wR, Sr2lnklGeo.wM, sr2lnksGeo, sr2lnklmGeo, hD, eC]
    have : ((sr2lnksSL L nc j + sr2lnksTG L nc j : ℕ) : ℚ) ≤ eAB := by
      push_cast; rw [cSL, cTG, eB]
      have := hle ((L.blk j).w - (L.blk j).s.G + row.k - (row.chunks.2.2.1 + row.chunks.2.2.2))
        (by linarith)
      linarith
    exact_mod_cast this
  | true =>
    obtain ⟨eB, eC⟩ := hd hD
    simp [Finset.sum_range_succ, Sr2lnklGeo.wR, Sr2lnklGeo.wM, sr2lnksGeo, sr2lnklmGeo, hD]
    constructor
    · have : ((sr2lnksOT L nc j + sr2lnksOS L nc j : ℕ) : ℚ) ≤ eAC := by
        push_cast; rw [cOT, cOS, eC]
        have := hle ((L.blk j).s.R - row.m + (row.chunks.1 + row.chunks.2.1)) (by linarith)
        linarith
      exact_mod_cast this
    · have : ((sr2lnksSL L nc j + sr2lnksTG L nc j + sr2lnksCH L nc j + sr2lnksOS L nc j : ℕ) :
          ℚ) ≤ eAB := by
        push_cast; rw [cSL, cTG, cCH, cOS, eB]
        have := hle ((L.blk j).w - (L.blk j).s.G + (row.chunks.1 + row.chunks.2.1) + row.k)
          (by linarith)
        linarith
      exact_mod_cast this

/-- **Row prefix fits `AC^t`** (any `t`). -/
theorem sr2lnkq_hRP (t : ℕ) :
    (sr2lnksGeo L n nc hcap η N es om).PR t ≤
      (incMixDims (sr2lnksEnt L n nc η N es).1 (sr2lnksEnt L n nc η N es).2).AC ^ t := by
  choose eBC eAB eAC hBC hAB hAC hrat using fun j => sr2lnkq_tmpl_exp hk hL n j
  rw [sr2lnkq_PR hk hL hcap hn om, (sr2lnkq_ent_dims hk hL hn (η := η) (N := N) (es := es) eBC eAB eAC hBC hAB
    hAC).2.2, ← pow_mul, Nat.mul_comm _ t]
  refine Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left t
    (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_))
  exact (sr2lnkq_blk_fit hk hL hcap hn om j fun pc row g hr => (hrat j pc row g hr).2).1

/-- **Middle prefix fits `AB^t`** once the slot word does not overflow (any `t`). -/
theorem sr2lnkq_hMP (t : ℕ) {numJ nP : ℕ}
    (hov : numJ / nP / (sr2lnksGeo L n nc hcap η N es om).PJ t = 0) :
    (sr2lnksGeo L n nc hcap η N es om).PM t *
        (numJ / nP / (sr2lnksGeo L n nc hcap η N es om).PJ t + 1) ≤
      (incMixDims (sr2lnksEnt L n nc η N es).1 (sr2lnksEnt L n nc η N es).2).AB ^ t := by
  choose eBC eAB eAC hBC hAB hAC hrat using fun j => sr2lnkq_tmpl_exp hk hL n j
  rw [hov, zero_add, mul_one, sr2lnkq_PM hk hL hcap hn om, (sr2lnkq_ent_dims hk hL hn (η := η) (N := N) (es := es)
    eBC eAB eAC hBC hAB hAC).2.1, ← pow_mul, Nat.mul_comm _ t]
  refine Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left t
    (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_))
  exact (sr2lnkq_blk_fit hk hL hcap hn om j fun pc row g hr => (hrat j pc row g hr).2).2

/-- The column rate `A_j − X_j ≥ σ` of a nested block. -/
theorem sr2lnkq_col_ge (j : Fin L.nb) : sr2LSlack ≤ (L.blk j).s.A - (L.blk j).s.X := by
  obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
  obtain ⟨-, -, -, H⟩ := sr2ln_blk_ok hr (hL.blk j)
  have h1 := H.product.u_pos; have h2 := H.product.u_lt_c
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have : (sr2lnProd (L.blk j).s row).c = (L.blk j).s.A - (L.blk j).s.X := by
    simp [sr2lnProd, Sr2ProductRec.c]
  linarith

/-- **Inner dimension fits `BC^t`**: `numI ≤ N^{A−X+η}` gives `numI < BC^t`. -/
theorem sr2lnkq_hI (hnc : 0 < nc) (hη : 0 ≤ η) (hdom : S.dom (sr2lnksXs N es))
    (hLr : (sr2lnkK L : ℝ) * sr2lnkBp L nc ≤ sr2lnksLr L η N) {numI : ℕ}
    (hI : numI ≤ srExpSizeExact N ((S.st (sr2lnksXs N es)).A - (S.st (sr2lnksXs N es)).X + η)) :
    numI ≤ (incMixDims (sr2lnksEnt L n nc η N es).1 (sr2lnksEnt L n nc η N es).2).BC ^
      sr2lnksT L nc η N es := by
  choose eBC eAB eAC hBC hAB hAC hrat using fun j => sr2lnkq_tmpl_exp hk hL n j
  rw [(sr2lnkq_ent_dims hk hL hn (η := η) (N := N) (es := es) eBC eAB eAC hBC hAB hAC).1,
    ← pow_mul, Nat.mul_comm]
  refine hI.trans (le_of_lt ?_)
  rw [hL.st _ hdom]
  have e : (L.st (sr2lnksXs N es)).A - (L.st (sr2lnksXs N es)).X =
      L.mix (sr2lnksXs N es) fun j => (L.blk j).s.A - (L.blk j).s.X :=
    sr2lnks_mix_sub L _ _ _
  rw [e]
  have hcol := sr2lnkq_col_ge hk hL hn
  refine sr2lnks_exp_lt (sr2lnksDel_pos hk hL)
    (sr2lnks_mix_ge hL hdom _ fun j => (sr2lnksDel_le_slack L).trans (hcol j)) hη ?_
  have hcov := (sr2lnks_group hL hnc hdom hLr).2.2
  have hbp := sr2lnkq_bp_le hk hL hn
  have heBC : ∀ j, (sr2lnkBp L nc : ℝ) * (((L.blk j).s.A - (L.blk j).s.X : ℚ) : ℝ) ≤ eBC j := by
    intro j
    obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
    have h1 := (hrat j pc row grouped hr).1
    have h2 : (sr2lnkBp L nc : ℚ) * ((L.blk j).s.A - (L.blk j).s.X) ≤ eBC j := by
      rw [h1]
      exact mul_le_mul_of_nonneg_right hbp (le_trans sr2LSlack_pos.le (hcol j))
    exact_mod_cast h2
  have hsum : sr2lnksLr L η N * ∑ j, ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) *
      (((L.blk j).s.A - (L.blk j).s.X : ℚ) : ℝ) ≤
      ((sr2lnksT L nc η N es * ∑ j, sr2lnksKs L nc η N es j * eBC j : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hc0 : (0 : ℝ) ≤ (((L.blk j).s.A - (L.blk j).s.X : ℚ) : ℝ) := by
      exact_mod_cast le_trans sr2LSlack_pos.le (hcol j)
    have h1 := mul_le_mul_of_nonneg_right (hcov j) hc0
    have h2 := mul_le_mul_of_nonneg_left (heBC j)
      (by positivity : (0 : ℝ) ≤ (sr2lnksT L nc η N es : ℝ) * sr2lnksKs L nc η N es j)
    push_cast at h1 h2 ⊢
    linarith
  refine le_trans (le_of_eq ?_) hsum
  unfold sr2lnksLr Sr2LaySpec.mix
  push_cast
  rfl

end Bounds

/-! ## 5. Large `N` and the frame field -/

/-- `K b ≤ Lr` once `N ≥ 2^{K b}` (`η ≥ 0`). -/
theorem sr2lnkq_Lr {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) {η : ℚ} (hη : 0 ≤ η) {N : ℕ}
    (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) :
    (sr2lnkK L : ℝ) * sr2lnkBp L nc ≤ sr2lnksLr L η N := by
  have hN0 : N ≠ 0 := by have := Nat.one_le_two_pow (n := sr2lnkK L * sr2lnkBp L nc); omega
  have h1 : sr2lnkK L * sr2lnkBp L nc ≤ Nat.log2 N := (Nat.le_log2 hN0).mpr hN
  have hδ := sr2lnksDel_pos hk hL
  have h2 : (1 : ℚ) ≤ 1 + η / sr2lnksDel L := by
    have : 0 ≤ η / sr2lnksDel L := div_nonneg hη hδ.le
    linarith
  have h3 : ((sr2lnkK L * sr2lnkBp L nc : ℕ) : ℚ) ≤ ((Nat.log2 N : ℚ) + 1) * (1 + η / sr2lnksDel L) := by
    have : ((sr2lnkK L * sr2lnkBp L nc : ℕ) : ℚ) ≤ (Nat.log2 N : ℚ) := by exact_mod_cast h1
    nlinarith [(Nat.cast_nonneg (Nat.log2 N) : (0 : ℚ) ≤ Nat.log2 N)]
  unfold sr2lnksLr
  have := (Rat.cast_le (K := ℝ)).mpr h3
  push_cast at this ⊢
  exact this

/-- **The frame field** of the nested family at an instance with the tally preconditions. -/
theorem sr2lnkq_frame_ok {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) {n nc : ℕ} (hcap : Sr2lnksCaps L n nc) (hn : nc ≤ n) (hnc : 0 < nc)
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
    (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {lim : Light.Limits} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE)
    (φ : Fin (sr2lnkdNd L n nc hcap om η N es) → Fin (sr2lnkdRadOf L n nc hcap om η N es)) :
    Sr2lcFrameOK (sr2lnkMenu L n) inst (fun j => Fin.castLE (le_max_left _ _) (π j))
      (sr2lnkdFrame L n nc hcap om η N es (numR := numR) π φ) := by
  have hdom : S.dom (sr2lnksXs N es) := hpre.dom
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  have hslot := sr2lnks_slots_lt hk hL hcap hnc hη hdom hLr om hpre.pool.2.2.2.2.2.2.2
  have hov := sr2lnklm_slot_ov hpre.pool.2.2.1 hslot
  refine sr2lnkd_frame_ok L n nc hcap om η N es π φ (sr2lnks_ent_mem hL hnc hdom hLr)
    (sr2lnkq_hI hk hL hn hnc hη hdom hLr hpre.size.2.1) (sr2lnkq_hRP hk hL hcap hn om _)
    (sr2lnkq_hMP hk hL hcap hn om _ hov) hpre.pool.2.1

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
# W16(d) nested kind: the tensor power is `Θ(log N)` (`ModSr2LayNestedKindTlog`)

Prefix `sr2lnkv`. With `t = sr2lnksT L nc η N es` (`= ⌊Σ_j n_j / K⌋`, `n_j = ⌈λ_j Lr / b⌉`),
`Lr = (log₂ N + 1)(1 + η/δ)`:
* `sr2lnkv_T_le`: `t ≤ nb (2 + η/δ)(log₂ N + 1)`, which gives `tlog` (`sr2lnkv_tlog`);
* `sr2lnkv_T_ge`: `log₂ N + 1 ≤ 2 K b t` (for `N ≥ 2^{K b}`), which gives the coefficient part
  of `tsz`: `numR · numJ ≤ 2^{M t K0}` (`sr2lnkv_tsz`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec}

/-- The `tlog` constant. -/
noncomputable def sr2lnkvKt (L : Sr2LaySpec) (η : ℚ) : ℕ :=
  sr2lnkM L * L.nb * ⌈2 + η / sr2lnksDel L⌉₊

/-- The `tsz` constant. -/
noncomputable def sr2lnkvKs (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  2 * sr2lnkK L * sr2lnkBp L nc * ⌈6 + 2 * η⌉₊

theorem sr2lnkv_lam (hL : Sr2LaySpecOK S L) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lnksXs N es)) :
    (∀ j, (0 : ℝ) ≤ ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ)) ∧
      ∑ j, ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) = 1 := by
  refine ⟨fun j => by exact_mod_cast hL.lam_nonneg _ hdom j, ?_⟩
  rw [← Rat.cast_sum, hL.lam_sum _ hdom, Rat.cast_one]

theorem sr2lnkv_Lr_ge (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) {η : ℚ} (hη : 0 ≤ η)
    (N : ℕ) : ((Nat.log2 N : ℝ) + 1) ≤ sr2lnksLr L η N ∧
      sr2lnksLr L η N = ((Nat.log2 N : ℝ) + 1) * (1 + (η / sr2lnksDel L : ℚ)) := by
  have hδ := sr2lnksDel_pos hk hL
  have h0 : (0 : ℚ) ≤ η / sr2lnksDel L := div_nonneg hη hδ.le
  have e : sr2lnksLr L η N = ((Nat.log2 N : ℝ) + 1) * (1 + (η / sr2lnksDel L : ℚ)) := by
    unfold sr2lnksLr; push_cast; ring
  refine ⟨?_, e⟩
  rw [e]
  have : (0 : ℝ) ≤ ((η / sr2lnksDel L : ℚ) : ℝ) := by exact_mod_cast h0
  have : (0 : ℝ) ≤ (Nat.log2 N : ℝ) + 1 := by positivity
  nlinarith

/-- **Upper bound on `t`.** -/
theorem sr2lnkv_T_le (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) (nc : ℕ) (hnc : 0 < nc)
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lnksXs N es)) :
    (sr2lnksT L nc η N es : ℝ) ≤ L.nb * (2 + (η / sr2lnksDel L : ℚ)) * ((Nat.log2 N : ℝ) + 1) := by
  obtain ⟨hlam0, hlamsum⟩ := sr2lnkv_lam hL hdom
  obtain ⟨hLr1, hLre⟩ := sr2lnkv_Lr_ge hk hL hη N
  have hbp : (1 : ℝ) ≤ sr2lnkBp L nc := by
    have : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
    exact_mod_cast this
  set Lr := sr2lnksLr L η N
  have hLr0 : 0 ≤ Lr := le_trans (by positivity) hLr1
  have hT : (sr2lnksT L nc η N es : ℝ) ≤ ((∑ j, sr2lnksNs L nc η N es j : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_le_self _ _
  have hns : ∀ j, (sr2lnksNs L nc η N es j : ℝ) ≤ Lr + 1 := fun j => by
    have hl1 : ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) ≤ 1 := by
      rw [← hlamsum]; exact Finset.single_le_sum (fun i _ => hlam0 i) (mem_univ j)
    have h1 := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (hlam0 j) hLr0) (by linarith : (0 : ℝ) ≤
      sr2lnkBp L nc))
    have h2 : ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) * Lr / sr2lnkBp L nc ≤ Lr := by
      rw [div_le_iff₀ (by linarith)]
      have h3 := mul_le_mul_of_nonneg_right hl1 hLr0
      have h4 := mul_le_mul_of_nonneg_left hbp hLr0
      nlinarith
    show (sr2lnkNs _ Lr (sr2lnkBp L nc) j : ℝ) ≤ Lr + 1
    unfold sr2lnkNs; linarith
  have hsum : ((∑ j, sr2lnksNs L nc η N es j : ℕ) : ℝ) ≤ L.nb * (Lr + 1) := by
    push_cast
    calc ∑ j, (sr2lnksNs L nc η N es j : ℝ) ≤ ∑ _j : Fin L.nb, (Lr + 1) :=
          Finset.sum_le_sum fun j _ => hns j
      _ = L.nb * (Lr + 1) := by simp; ring
  have hq : (0 : ℝ) ≤ ((η / sr2lnksDel L : ℚ) : ℝ) := by
    exact_mod_cast div_nonneg hη (sr2lnksDel_pos hk hL).le
  have hLN : Lr + 1 ≤ (2 + ((η / sr2lnksDel L : ℚ) : ℝ)) * ((Nat.log2 N : ℝ) + 1) := by
    rw [hLre]; have : (0 : ℝ) ≤ (Nat.log2 N : ℝ) := Nat.cast_nonneg _; nlinarith
  have hnb : (0 : ℝ) ≤ L.nb := Nat.cast_nonneg _
  calc (sr2lnksT L nc η N es : ℝ) ≤ L.nb * (Lr + 1) := hT.trans hsum
    _ ≤ L.nb * ((2 + ((η / sr2lnksDel L : ℚ) : ℝ)) * ((Nat.log2 N : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hLN hnb
    _ = _ := by ring

/-- **`tlog`**: `M · t ≤ Kt (log₂ N + 1)`. -/
theorem sr2lnkv_tlog (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) (nc : ℕ) (hnc : 0 < nc)
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lnksXs N es)) :
    sr2lnkM L * sr2lnksT L nc η N es ≤ sr2lnkvKt L η * (Nat.log2 N + 1) := by
  have h := sr2lnkv_T_le hk hL nc hnc hη hdom
  have hc : ((2 + η / sr2lnksDel L : ℚ) : ℝ) ≤ (⌈2 + η / sr2lnksDel L⌉₊ : ℝ) := by
    exact_mod_cast Nat.le_ceil _
  have hM : (0 : ℝ) ≤ sr2lnkM L := Nat.cast_nonneg _
  have hnb : (0 : ℝ) ≤ L.nb := Nat.cast_nonneg _
  have hlg : (0 : ℝ) ≤ (Nat.log2 N : ℝ) + 1 := by positivity
  have : ((sr2lnkM L * sr2lnksT L nc η N es : ℕ) : ℝ) ≤
      ((sr2lnkvKt L η * (Nat.log2 N + 1) : ℕ) : ℝ) := by
    unfold sr2lnkvKt
    push_cast at hc ⊢
    calc (sr2lnkM L : ℝ) * sr2lnksT L nc η N es
        ≤ sr2lnkM L * (L.nb * (2 + ((η : ℝ) / (sr2lnksDel L : ℝ))) * ((Nat.log2 N : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ hM; push_cast at h; exact h
      _ ≤ sr2lnkM L * (L.nb * (⌈2 + η / sr2lnksDel L⌉₊ : ℝ) * ((Nat.log2 N : ℝ) + 1)) := by
          gcongr
      _ = _ := by ring
  exact_mod_cast this

/-- **Lower bound on `t`**: `log₂ N + 1 ≤ 2 K b t` for `N ≥ 2^{K b}`. -/
theorem sr2lnkv_T_ge (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) (nc : ℕ) (hnc : 0 < nc)
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lnksXs N es))
    (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) :
    0 < sr2lnksT L nc η N es ∧
      ((Nat.log2 N : ℝ) + 1) ≤ 2 * sr2lnkK L * sr2lnkBp L nc * (sr2lnksT L nc η N es : ℝ) := by
  obtain ⟨hlam0, hlamsum⟩ := sr2lnkv_lam hL hdom
  have hbpN : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  obtain ⟨ht0, -, -, -⟩ := sr2lnk_group _ hlam0 hlamsum hbpN (sr2lnkK_pos L) hLr
    (fun _ => (0 : ℝ)) (fun _ => le_rfl)
  have ht0' : 0 < sr2lnksT L nc η N es := ht0
  refine ⟨ht0', ?_⟩
  obtain ⟨hLr1, -⟩ := sr2lnkv_Lr_ge hk hL hη N
  set Lr := sr2lnksLr L η N
  set T := ∑ j, sr2lnksNs L nc η N es j
  have hbp : (0 : ℝ) < sr2lnkBp L nc := by exact_mod_cast hbpN
  have hTge : Lr ≤ sr2lnkBp L nc * (T : ℝ) := by
    have : Lr / sr2lnkBp L nc ≤ (T : ℝ) := by
      push_cast [T]
      calc Lr / sr2lnkBp L nc = ∑ j, ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) * Lr / sr2lnkBp L nc := by
            rw [← Finset.sum_div, ← Finset.sum_mul, hlamsum, one_mul]
        _ ≤ ∑ j, (sr2lnksNs L nc η N es j : ℝ) := Finset.sum_le_sum fun j _ => Nat.le_ceil _
    rw [div_le_iff₀ hbp] at this; linarith
  have hK : 0 < sr2lnkK L := sr2lnkK_pos L
  have hTlt : T < (sr2lnksT L nc η N es + 1) * sr2lnkK L := by
    have e : sr2lnksT L nc η N es = T / sr2lnkK L := rfl
    rw [e]
    have h1 := Nat.div_add_mod T (sr2lnkK L)
    have h2 := Nat.mod_lt T hK
    calc T = sr2lnkK L * (T / sr2lnkK L) + T % sr2lnkK L := h1.symm
      _ < sr2lnkK L * (T / sr2lnkK L) + sr2lnkK L := by omega
      _ = (T / sr2lnkK L + 1) * sr2lnkK L := by ring
  have hT2 : (T : ℝ) ≤ 2 * sr2lnkK L * (sr2lnksT L nc η N es : ℝ) := by
    have h3 : (sr2lnksT L nc η N es + 1) * sr2lnkK L ≤ 2 * sr2lnkK L * sr2lnksT L nc η N es := by
      nlinarith
    have : T ≤ 2 * sr2lnkK L * sr2lnksT L nc η N es := (lt_of_lt_of_le hTlt h3).le
    exact_mod_cast this
  calc ((Nat.log2 N : ℝ) + 1) ≤ Lr := hLr1
    _ ≤ sr2lnkBp L nc * (T : ℝ) := hTge
    _ ≤ sr2lnkBp L nc * (2 * sr2lnkK L * (sr2lnksT L nc η N es : ℝ)) :=
        mul_le_mul_of_nonneg_left hT2 hbp.le
    _ = _ := by ring

/-- **`tsz`, the coefficient part**: `numR · numJ ≤ 2^{M t Ks}`. -/
theorem sr2lnkv_tsz (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    (hF : Sr2StepFBound S) (nc : ℕ) (hnc : 0 < nc) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {numR numI numJ w : ℕ}
    {inst : SrListInst numR numI numJ w} (hdom : S.dom (es.map (srExchRate N)))
    (hsz : Sr2SizeEta N (S.st (es.map (srExchRate N))) η inst) :
    numR * numJ ≤ 2 ^ (sr2lnkM L * sr2lnksT L nc η N es * sr2lnkvKs L nc η) := by
  obtain ⟨-, hTg⟩ := sr2lnkv_T_ge hk hL nc hnc hη hdom hN
  set xs := es.map (srExchRate N)
  set s := S.st xs
  obtain ⟨parent, tt, htt, hinv⟩ := hset xs hdom
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hFle := hF xs hdom
  simp only [sr2fsF] at hFle
  have := hinv.G_nonneg; have := hinv.G_lt; have := hinv.w_lt; have := hinv.A_gt
  have := hinv.B_gt; have := hinv.RG
  have hR0 : 0 ≤ s.R + η := by linarith
  have hB0 : 0 ≤ s.B - s.G + η := by linarith
  have hd1 := srDyadicExpExact_le_mul (Nat.log2 N) hR0
  have hd2 := srDyadicExpExact_le_mul (Nat.log2 N) hB0
  have hsum : ((s.R + η : ℚ) : ℝ) + ((s.B - s.G + η : ℚ) : ℝ) ≤ ((6 + 2 * η : ℚ) : ℝ) := by
    have : s.R + η + (s.B - s.G + η) ≤ 6 + 2 * η := by linarith
    exact_mod_cast this
  have hc : ((6 + 2 * η : ℚ) : ℝ) ≤ (⌈6 + 2 * η⌉₊ : ℝ) := by exact_mod_cast Nat.le_ceil _
  have hlg : (0 : ℝ) ≤ (Nat.log2 N : ℝ) := Nat.cast_nonneg _
  have he : ((srDyadicExpExact (Nat.log2 N) (s.R + η) +
      srDyadicExpExact (Nat.log2 N) (s.B - s.G + η) : ℕ) : ℝ) ≤
      ((sr2lnkM L * sr2lnksT L nc η N es * sr2lnkvKs L nc η : ℕ) : ℝ) := by
    have hM : (1 : ℝ) ≤ sr2lnkM L := by exact_mod_cast sr2lnkM_pos L
    have hc0 : (0 : ℝ) ≤ (⌈6 + 2 * η⌉₊ : ℝ) := Nat.cast_nonneg _
    have hX : (0 : ℝ) ≤ 2 * sr2lnkK L * sr2lnkBp L nc * (sr2lnksT L nc η N es : ℝ) := by
      positivity
    unfold sr2lnkvKs
    push_cast
    calc ((srDyadicExpExact (Nat.log2 N) (s.R + η) : ℕ) : ℝ) +
          ((srDyadicExpExact (Nat.log2 N) (s.B - s.G + η) : ℕ) : ℝ)
        ≤ (Nat.log2 N : ℝ) * (((s.R + η : ℚ) : ℝ) + ((s.B - s.G + η : ℚ) : ℝ)) := by
          rw [mul_add]; exact add_le_add hd1 hd2
      _ ≤ ((Nat.log2 N : ℝ) + 1) * (⌈6 + 2 * η⌉₊ : ℝ) := by
          have h0 : (0 : ℝ) ≤ ((s.R + η : ℚ) : ℝ) + ((s.B - s.G + η : ℚ) : ℝ) := by
            have : (0 : ℝ) ≤ ((s.R + η : ℚ) : ℝ) := by exact_mod_cast hR0
            have : (0 : ℝ) ≤ ((s.B - s.G + η : ℚ) : ℝ) := by exact_mod_cast hB0
            linarith
          calc (Nat.log2 N : ℝ) * (((s.R + η : ℚ) : ℝ) + ((s.B - s.G + η : ℚ) : ℝ))
              ≤ (Nat.log2 N : ℝ) * (⌈6 + 2 * η⌉₊ : ℝ) :=
                mul_le_mul_of_nonneg_left (hsum.trans hc) hlg
            _ ≤ _ := by nlinarith
      _ ≤ (2 * sr2lnkK L * sr2lnkBp L nc * (sr2lnksT L nc η N es : ℝ)) * (⌈6 + 2 * η⌉₊ : ℝ) :=
          mul_le_mul_of_nonneg_right hTg hc0
      _ ≤ (sr2lnkM L : ℝ) * sr2lnksT L nc η N es *
            (2 * sr2lnkK L * sr2lnkBp L nc * (⌈6 + 2 * η⌉₊ : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hM (mul_nonneg hX hc0)
          nlinarith
  have he' : srDyadicExpExact (Nat.log2 N) (s.R + η) +
      srDyadicExpExact (Nat.log2 N) (s.B - s.G + η) ≤
      sr2lnkM L * sr2lnksT L nc η N es * sr2lnkvKs L nc η := by exact_mod_cast he
  calc numR * numJ ≤ srExpSizeExact N (s.R + η) * srExpSizeExact N (s.B - s.G + η) :=
        Nat.mul_le_mul hsz.1 hsz.2.2.1
    _ = 2 ^ (srDyadicExpExact (Nat.log2 N) (s.R + η) +
          srDyadicExpExact (Nat.log2 N) (s.B - s.G + η)) := by
        unfold srExpSizeExact; rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) he'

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
# W16(d) nested kind: the `sz` field (`ModSr2LayNestedKindDims2Sz`)

Prefix `sr2lnkw`.

Every capacity of the instance geometry is a product of radices `2^{width}` over the `t·G·Kc`
block slots (`sr2lnklm_bsR_prod`), so it is at most `2^{t · C}` with the constant
`C = nb · (nb · B · Wc)` (`Wc` the sum of all content widths, `Kc = Σ ks ≤ nb · B`).
With `t ≤ Kt (log₂ N + 1)` (`sr2lnkv_tlog`) this is `≤ N^{2 Kt C}` (`sr2lnkw_two_pow_le`).
The radix is a constant (`sr2lnkwRad`).

`sr2lnkw_sz`: `nd, rad, nPv ≤ N^K`, and per frame `nCls, nOut ≤ N^K`, `nCls ≤ numR · nPv`,
with `K = sr2lnkwK L nc η`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Generic capacity bound -/

theorem sr2lnkw_bs_le (t G Kc nk : ℕ) (ks : ℕ → ℕ) (w : ℕ → ℕ → ℕ) (hks : ∀ g, ks g ≤ Kc)
    (X : ℕ) (hX : ∀ g < G, ∑ q ∈ range nk, w g q ≤ X) :
    (sr2lnklBs t G Kc nk (sr2lnklR ks w)).prod ≤ 2 ^ (t * (G * (Kc * X))) := by
  rw [sr2lnklm_bsR_prod t G Kc nk ks w hks]
  apply Nat.pow_le_pow_right two_pos
  apply Nat.mul_le_mul_left
  calc ∑ g ∈ range G, ks g * ∑ q ∈ range nk, w g q ≤ ∑ _g ∈ range G, Kc * X :=
        sum_le_sum fun g hg => Nat.mul_le_mul (hks g) (hX g (mem_range.mp hg))
    _ = G * (Kc * X) := by rw [sum_const, card_range, smul_eq_mul]

/-! ## 2. Width constants -/

/-- All content widths of group `g`. -/
def sr2lnkwW (L : Sr2LaySpec) (nc g : ℕ) : ℕ :=
  sr2lnksFT L nc g + sr2lnksFS L nc g + sr2lnksOT L nc g + sr2lnksOS L nc g +
    sr2lnksTG L nc g + sr2lnksCH L nc g + sr2lnksUS L nc g + sr2lnksSL L nc g

/-- Their sum over the groups. -/
def sr2lnkwWc (L : Sr2LaySpec) (nc : ℕ) : ℕ := ∑ g ∈ range L.nb, sr2lnkwW L nc g

theorem sr2lnkw_W_le (L : Sr2LaySpec) (nc : ℕ) {g : ℕ} (hg : g < L.nb) :
    sr2lnkwW L nc g ≤ sr2lnkwWc L nc :=
  single_le_sum (f := fun g => sr2lnkwW L nc g) (fun _ _ => Nat.zero_le _) (mem_range.mpr hg)

/-- The capacity exponent per repetition. -/
noncomputable def sr2lnkwC (L : Sr2LaySpec) (nc : ℕ) : ℕ :=
  L.nb * (L.nb * sr2lnkB L * sr2lnkwWc L nc)

/-- The (constant) radix of the digits. -/
def sr2lnkwRad (L : Sr2LaySpec) (nc : ℕ) : ℕ :=
  ∏ g ∈ range L.nb, (sr2lnksFT L nc g + (sr2lnksPos L nc g).b).factorial *
    (sr2lnksFT L nc g + sr2lnksFS L nc g).factorial

/-- **The `sz` exponent.** -/
noncomputable def sr2lnkwK (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  4 * sr2lnkvKt L η * sr2lnkwC L nc + 2 * sr2lnkvKt L η + 2 * L.nb * L.nb * sr2lnkB L + 2 +
    sr2lnkwRad L nc

/-! ## 3. The capacities of the instance geometry -/

section Caps

variable (L : Sr2LaySpec) (n nc : ℕ) (hcap : Sr2lnksCaps L n nc) (η : ℚ) (N : ℕ) (es : List ℕ)
  (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))

theorem sr2lnkw_Kc_le (hks : ∀ j, sr2lnksKs L nc η N es j ≤ sr2lnkB L) :
    (sr2lnksGeo L n nc hcap η N es om).Kc ≤ L.nb * sr2lnkB L := by
  show sr2lnksKc L nc η N es ≤ _
  unfold sr2lnksKc
  calc ∑ j, sr2lnksKs L nc η N es j ≤ ∑ _j : Fin L.nb, sr2lnkB L := sum_le_sum fun j _ => hks j
    _ = L.nb * sr2lnkB L := by simp

/-- A product of `sr2lnklR` radices with per-group width sums `≤ Wc` is `≤ 2^{t C}`. -/
theorem sr2lnkw_cap_le (hks : ∀ j, sr2lnksKs L nc η N es j ≤ sr2lnkB L) (t nk : ℕ)
    (w : ℕ → ℕ → ℕ)
    (hw : ∀ g < L.nb, ∑ q ∈ range nk, w g q ≤ sr2lnkwWc L nc) :
    (sr2lnklBs t (sr2lnklG (sr2lnksEnt L n nc η N es)) (sr2lnksGeo L n nc hcap η N es om).Kc nk
      (sr2lnklR (sr2lnksGeo L n nc hcap η N es om).ks w)).prod ≤ 2 ^ (t * sr2lnkwC L nc) := by
  refine (sr2lnkw_bs_le _ _ _ _ _ w (sr2lnksGeo L n nc hcap η N es om).ks_le _
    (fun g hg => hw g (by rwa [sr2lnks_G] at hg))).trans ?_
  apply Nat.pow_le_pow_right two_pos
  apply Nat.mul_le_mul_left
  rw [sr2lnks_G, sr2lnkwC]
  apply Nat.mul_le_mul_left
  have := sr2lnkw_Kc_le L n nc hcap η N es om hks
  exact Nat.mul_le_mul_right _ this

variable {L n nc hcap η N es om}

theorem sr2lnkw_PV_le (hks : ∀ j, sr2lnksKs L nc η N es j ≤ sr2lnkB L) (t : ℕ) :
    (sr2lnksGeo L n nc hcap η N es om).PV t ≤ 2 ^ (t * sr2lnkwC L nc) := by
  refine sr2lnkw_cap_le L n nc hcap η N es om hks t 2 _ fun g hg => ?_
  have := sr2lnkw_W_le L nc hg
  simp only [sum_range_succ, sum_range_zero, Sr2lnklGeo.wV, sr2lnkwW] at this ⊢
  simp only [zero_add, ↓reduceIte, one_ne_zero]
  show sr2lnksFT L nc g + sr2lnksOT L nc g ≤ _
  omega

theorem sr2lnkw_PA_le (hks : ∀ j, sr2lnksKs L nc η N es j ≤ sr2lnkB L) (t : ℕ) :
    (sr2lnksGeo L n nc hcap η N es om).PA t ≤ 2 ^ (t * sr2lnkwC L nc) := by
  refine sr2lnkw_cap_le L n nc hcap η N es om hks t 5 _ fun g hg => ?_
  have := sr2lnkw_W_le L nc hg
  simp only [sum_range_succ, sum_range_zero, Sr2lnklGeo.wA, sr2lnkwW] at this ⊢
  simp only [zero_add, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
    Nat.succ_ne_self]
  show sr2lnksTG L nc g + sr2lnksCH L nc g + sr2lnksFS L nc g + sr2lnksOS L nc g +
    sr2lnksUS L nc g ≤ _
  omega

theorem sr2lnkw_PO_le (hks : ∀ j, sr2lnksKs L nc η N es j ≤ sr2lnkB L) (t : ℕ) :
    (sr2lnksGeo L n nc hcap η N es om).PO t ≤ 2 ^ (t * sr2lnkwC L nc) := by
  refine sr2lnkw_cap_le L n nc hcap η N es om hks t 2 _ fun g hg => ?_
  have := sr2lnkw_W_le L nc hg
  simp only [sum_range_succ, sum_range_zero, Sr2lnklGeo.wO, sr2lnkwW] at this ⊢
  simp only [zero_add, ↓reduceIte, one_ne_zero]
  show sr2lnksFT L nc g + sr2lnksFS L nc g + sr2lnksUS L nc g ≤ _
  omega

theorem sr2lnkw_nTag_le (hks : ∀ j, sr2lnksKs L nc η N es j ≤ sr2lnkB L) (t : ℕ) :
    (sr2lnkdSplitOf L n nc hcap η N es om).nTag t ≤ 2 ^ (t * sr2lnkwC L nc) := by
  refine sr2lnkw_cap_le L n nc hcap η N es om hks t 2 _ fun g hg => ?_
  have := sr2lnkw_W_le L nc hg
  simp only [sum_range_succ, sum_range_zero, sr2lnkwW] at this ⊢
  simp only [zero_add, ↓reduceIte, one_ne_zero]
  show sr2lnksTG L nc g + sr2lnksCH L nc g ≤ _
  omega

theorem sr2lnkw_nFam_le (hks : ∀ j, sr2lnksKs L nc η N es j ≤ sr2lnkB L) (t : ℕ) :
    (sr2lnkdSplitOf L n nc hcap η N es om).nFam t ≤ 2 ^ (t * sr2lnkwC L nc) := by
  refine sr2lnkw_cap_le L n nc hcap η N es om hks t 2 _ fun g hg => ?_
  have := sr2lnkw_W_le L nc hg
  simp only [sum_range_succ, sum_range_zero, sr2lnkwW] at this ⊢
  simp only [zero_add, ↓reduceIte, one_ne_zero]
  show sr2lnksTG L nc g - _ + (sr2lnksCH L nc g - _) ≤ _
  omega

theorem sr2lnkw_rad_eq :
    sr2lnkdRadOf L n nc hcap om η N es = sr2lnkwRad L nc := by
  unfold sr2lnkdRadOf sr2lnkdRad
  rw [sr2lnks_G]
  rfl

end Caps

/-! ## 4. Powers of two at `t = O(log N)` -/

theorem sr2lnkw_two_log (N : ℕ) (hN : 2 ≤ N) : 2 ^ (Nat.log2 N + 1) ≤ N ^ 2 := by
  have h := Nat.log2_self_le (n := N) (by omega)
  rw [pow_succ, sq]
  exact Nat.mul_le_mul h (by omega)

/-- `2^{t x} ≤ N^{2 Kt x}` once `t ≤ Kt (log₂ N + 1)`. -/
theorem sr2lnkw_two_pow_le {t Kt N : ℕ} (hN : 2 ≤ N) (ht : t ≤ Kt * (Nat.log2 N + 1)) (x : ℕ) :
    2 ^ (t * x) ≤ N ^ (2 * Kt * x) := by
  calc 2 ^ (t * x) ≤ 2 ^ ((Nat.log2 N + 1) * (Kt * x)) :=
        Nat.pow_le_pow_right two_pos (by nlinarith)
    _ = (2 ^ (Nat.log2 N + 1)) ^ (Kt * x) := by rw [pow_mul]
    _ ≤ (N ^ 2) ^ (Kt * x) := Nat.pow_le_pow_left (sr2lnkw_two_log N hN) _
    _ = N ^ (2 * Kt * x) := by rw [← pow_mul]; ring_nf

theorem sr2lnkw_const_le {N : ℕ} (hN : 2 ≤ N) (c : ℕ) : c ≤ N ^ c :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hN c)

/-! ## 5. The `sz` field -/

theorem sr2lnkw_sz {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) {n nc : ℕ} (hcap : Sr2lnksCaps L n nc) (hnc : 0 < nc)
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
    (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {lim : Light.Limits} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE) :
    sr2lnkdNd L n nc hcap om η N es ≤ N ^ sr2lnkwK L nc η ∧
      sr2lnkdRadOf L n nc hcap om η N es ≤ N ^ sr2lnkwK L nc η ∧
      (∀ φ : Fin (sr2lnkdNd L n nc hcap om η N es) → Fin (sr2lnkdRadOf L n nc hcap om η N es),
        ((sr2lnkdFrame L n nc hcap om η N es (numR := numR) π φ).nCls ≤ N ^ sr2lnkwK L nc η ∧
          (sr2lnkdFrame L n nc hcap om η N es (numR := numR) π φ).nOut ≤ N ^ sr2lnkwK L nc η ∧
          (sr2lnkdFrame L n nc hcap om η N es (numR := numR) π φ).nCls ≤
            numR * sr2lnkdNPv L n nc hcap om η N es nP)) ∧
      sr2lnkdNPv L n nc hcap om η N es nP ≤ N ^ sr2lnkwK L nc η := by
  have hdom : S.dom (sr2lnksXs N es) := hpre.dom
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hN2 : 2 ≤ N := le_trans (by
    have : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos this) hN
  have hN1 : 1 ≤ N := by omega
  have hks := (sr2lnks_group hL hnc hdom hLr).2.1
  set Γ := sr2lnksGeo L n nc hcap η N es om with hΓ
  set t := sr2lnksT L nc η N es with ht
  set Kt := sr2lnkvKt L η
  set C := sr2lnkwC L nc
  set K := sr2lnkwK L nc η with hK
  have htl : t ≤ Kt * (Nat.log2 N + 1) := by
    have h := sr2lnkv_tlog hk hL nc hnc hη hdom
    have hM := sr2lnkM_pos L
    nlinarith
  have hE : 2 ^ (t * C) ≤ N ^ (2 * Kt * C) := sr2lnkw_two_pow_le hN2 htl C
  have hmono : ∀ a, a ≤ K → N ^ a ≤ N ^ K := fun a ha => Nat.pow_le_pow_right hN1 ha
  have hKdef : K = 4 * (Kt * C) + 2 * Kt + 2 * L.nb * L.nb * sr2lnkB L + 2 +
      sr2lnkwRad L nc := by rw [hK, sr2lnkwK]; ring
  have hRlt := sr2lnks_numR_lt hk hL hcap hnc hη hdom hLr om hpre.size.1
  have hPlt := sr2lnks_nP_lt hk hL hcap hnc hη hdom hLr om hpre.pool.2.2.2.2.2.1
  have hPv : sr2lnkdNPv L n nc hcap om η N es nP = Γ.PA t := max_eq_right hPlt.le
  have hPA : Γ.PA t ≤ N ^ (2 * Kt * C) := (sr2lnkw_PA_le hks t).trans hE
  have hPV : Γ.PV t ≤ N ^ (2 * Kt * C) := (sr2lnkw_PV_le hks t).trans hE
  have hPO : Γ.PO t ≤ N ^ (2 * Kt * C) := (sr2lnkw_PO_le hks t).trans hE
  refine ⟨?_, ?_, fun φ => ⟨?_, ?_, ?_⟩, ?_⟩
  · -- nd = t·G·Kc·(nTag + nFam)
    show (sr2lnkdSplitOf L n nc hcap η N es om).nBlk t *
      ((sr2lnkdSplitOf L n nc hcap η N es om).nTag t +
        (sr2lnkdSplitOf L n nc hcap η N es om).nFam t) ≤ _
    unfold Sr2lnkdSplit.nBlk
    rw [sr2lnks_G]
    have h1 : t ≤ N ^ (2 * Kt * 1) :=
      (Nat.lt_two_pow_self).le.trans (by simpa using sr2lnkw_two_pow_le hN2 htl 1)
    have h2 : L.nb * Γ.Kc * 2 ≤ N ^ (2 * L.nb * L.nb * sr2lnkB L) := by
      have hKc := sr2lnkw_Kc_le L n nc hcap η N es om hks
      refine le_trans ?_ (sr2lnkw_const_le hN2 _)
      calc L.nb * Γ.Kc * 2 ≤ L.nb * (L.nb * sr2lnkB L) * 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hKc)
        _ = 2 * L.nb * L.nb * sr2lnkB L := by ring
    have h3 : (sr2lnkdSplitOf L n nc hcap η N es om).nTag t +
        (sr2lnkdSplitOf L n nc hcap η N es om).nFam t ≤ 2 * N ^ (2 * Kt * C) := by
      have a := (sr2lnkw_nTag_le (hcap := hcap) (om := om) hks t).trans hE
      have b := (sr2lnkw_nFam_le (hcap := hcap) (om := om) hks t).trans hE
      omega
    calc t * L.nb * Γ.Kc * ((sr2lnkdSplitOf L n nc hcap η N es om).nTag t +
          (sr2lnkdSplitOf L n nc hcap η N es om).nFam t)
        ≤ t * L.nb * Γ.Kc * (2 * N ^ (2 * Kt * C)) := Nat.mul_le_mul_left _ h3
      _ = t * (L.nb * Γ.Kc * 2) * N ^ (2 * Kt * C) := by ring
      _ ≤ N ^ (2 * Kt * 1) * N ^ (2 * L.nb * L.nb * sr2lnkB L) * N ^ (2 * Kt * C) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
      _ = N ^ (2 * Kt + 2 * L.nb * L.nb * sr2lnkB L + 2 * Kt * C) := by
          rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ N ^ K := hmono _ (by rw [hKdef]; ring_nf; omega)
  · rw [sr2lnkw_rad_eq]
    exact (sr2lnkw_const_le hN2 _).trans (hmono _ (by rw [hKdef]; ring_nf; omega))
  · show Γ.PA t * numR ≤ _
    calc Γ.PA t * numR ≤ N ^ (2 * Kt * C) * N ^ (2 * Kt * C) :=
          Nat.mul_le_mul hPA (hRlt.le.trans hPV)
      _ = N ^ (4 * Kt * C) := by rw [← pow_add]; ring_nf
      _ ≤ N ^ K := hmono _ (by rw [hKdef]; ring_nf; omega)
  · have hnOut := sr2lnklm_nOut_le Γ t numR numJ nP _ (fun j => Fin.castLE (le_max_left _ _) (π j))
      ((sr2lnkdSplitOf L n nc hcap η N es om).fp t φ) hRlt.le hPv.le
    calc _ ≤ 4 * Γ.PO t := hnOut
      _ ≤ N ^ 2 * N ^ (2 * Kt * C) := Nat.mul_le_mul (by nlinarith) hPO
      _ = N ^ (2 + 2 * Kt * C) := by rw [← pow_add]
      _ ≤ N ^ K := hmono _ (by rw [hKdef]; ring_nf; omega)
  · show Γ.PA t * numR ≤ numR * sr2lnkdNPv L n nc hcap om η N es nP
    rw [hPv, Nat.mul_comm]
  · rw [hPv]; exact hPA.trans (hmono _ (by rw [hKdef]; ring_nf; omega))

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
# W16(d) nested kind: the `keycls` field (`ModSr2LayNestedKindDims2Key`)

Prefix `sr2lnkw`.

* `Sr2lnklGeo.sr2lnkw_key_inj`: two points with the same outer bin, row prefix and digits, and the
  same tag fields (tag minus chunks, chunks) are equal. The row is recovered from the overflow,
  the fixed word (inverted under the common tag permutation) and the omitted targets (dense: row
  prefix; sparse: the W12 digits at the common chunk).
* Hence a key class of the instance frame injects into the compact tag codes `tagIx`, and has at
  most `nTag t = 2^{t Σ_j ks_j b k_j}` points (`sr2lnkw_keycls_nTag`).
* The grouping (`sr2lnk_group` with `c_j = k_j`) and `sr2lnk_K_spec_key` (K covers `4Σk/σ`) give
  `b t Σ ks_j k_j ≤ Lr (L.k + σ/4) + const`, so the class has at most
  `C · N^{L.k + σ/4 + Kk η}` points (`sr2lnkw_keycls`), with `Kk = sr2lnkwKk L`.

The overshoot `σ/4` is unavoidable (grouping rounding); the core's keycls exponent is
`L.k + σ/4 + η` (main, 2026-12-22).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

namespace Sr2lnklGeo

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent)

/-- **Points of one key with the same tag fields are equal.** -/
theorem sr2lnkw_key_inj {t numR nPv : ℕ}
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (P Q : Fin numR × Fin nPv)
    (hout : Γ.outerN fp t numR P.1.val P.2.val = Γ.outerN fp t numR Q.1.val Q.2.val)
    (hrp : Γ.rpreN t P.1.val P.2.val = Γ.rpreN t Q.1.val Q.2.val)
    (hdig : ∀ s < t, ∀ g < sr2lnklG ent,
      Γ.gAcu t P.1.val P.2.val s g = Γ.gAcu t Q.1.val Q.2.val s g ∧
        Γ.gCu t P.1.val P.2.val s g = Γ.gCu t Q.1.val Q.2.val s g)
    (htf : ∀ s < t, ∀ g < sr2lnklG ent, ∀ c < Γ.ks g, ∀ q ≤ 1,
      Γ.af t P.2.val s g c q = Γ.af t Q.2.val s g c q) : P = Q := by
  have htag : Γ.tag t P.2.val = Γ.tag t Q.2.val := by
    unfold tag
    refine sr2lnkl_enc_congr fun s hs g hg c _ q hq h1 => ?_
    have hc := sr2lnklR_ne_one h1
    split_ifs with hq1
    · exact htf s hs g hg c hc q hq1
    · rfl
  have hr := sr2lnklR_pos Γ.ks Γ.wO
  obtain ⟨henc, hhi⟩ := sr2lnkl_split (sr2lnkl_enc_lt hr _) (sr2lnkl_enc_lt hr _) hout
  obtain ⟨hvov, -⟩ := sr2lnkl_split (Sr2lnklGeo.ov_lt P.1.isLt (Γ.PV t))
    (Sr2lnklGeo.ov_lt Q.1.isLt (Γ.PV t)) hhi
  have hv : P.1.val = Q.1.val := by
    refine sr2lnkl_eq (sr2lnklR_pos Γ.ks Γ.wV) hvov fun s hs g hg c hcK q hq h1 => ?_
    have hc := sr2lnklR_ne_one h1
    change Γ.vf t P.1.val s g c q = Γ.vf t Q.1.val s g c q
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · have b1 : Γ.fixW fp t P.1.val P.2.val s g c < Γ.rO g c 0 := by
        rw [Γ.rO0 hc]; exact sr2lnkb_pw_lt _ _ _
      have b2 : Γ.fixW fp t Q.1.val Q.2.val s g c < Γ.rO g c 0 := by
        rw [Γ.rO0 hc]; exact sr2lnkb_pw_lt _ _ _
      have e : Γ.fixW fp t P.1.val P.2.val s g c = Γ.fixW fp t Q.1.val Q.2.val s g c :=
        sr2lnkl_enc_inj_lt hr henc hs hg hcK (q := 0) (by norm_num) b1 b2
      unfold fixW at e
      rw [htag] at e
      have := sr2lnkb_pw_inj _ (sr2lnkb_cat_lt (Γ.fT_lt hs hg hc _) (Γ.fS_lt hs hg hc _))
        (sr2lnkb_cat_lt (Γ.fT_lt hs hg hc _) (Γ.fS_lt hs hg hc _)) e
      exact (sr2lvg_split (Γ.fT_lt hs hg hc _) (Γ.fT_lt hs hg hc _) this).1
    · cases hd : Γ.dense g
      · obtain ⟨h1, h2⟩ := hdig s hs g hg
        simp only [gAcu, gCu, hd, Bool.false_eq_true, ↓reduceIte] at h1 h2
        have e1 := sr2lnkb_copies_inj
          (fun cc _ => (sr2lnkb_acu_lt _ _ _ _ _ _ _).trans_le (Γ.capA g hd))
          (fun cc _ => (sr2lnkb_acu_lt _ _ _ _ _ _ _).trans_le (Γ.capA g hd)) h1 c hc
        have e2 := sr2lnkb_copies_inj
          (fun cc _ => (sr2lnkb_cu_lt _ _ _ _ _ _ _).trans_le (Γ.capC g hd))
          (fun cc _ => (sr2lnkb_cu_lt _ _ _ _ _ _ _).trans_le (Γ.capC g hd)) h2 c hc
        unfold bAcu at e1; unfold bCu at e2
        rw [htf s hs g hg c hc 1 le_rfl] at e1 e2
        exact (sr2lnkb_dec _ _ _ _ (Γ.oT_lt hs hg hc _) (Γ.oS_lt hs hg hc _) (Γ.oT_lt hs hg hc _)
          (Γ.oS_lt hs hg hc _) e1 e2).1
      · unfold rpreN at hrp
        have hR0 : Γ.rR g c 0 = 2 ^ Γ.oT g := by simp [rR, sr2lnklR, hc, wR, hd]
        have b1 : Γ.vf t P.1.val s g c 1 < Γ.rR g c 0 := by
          rw [hR0]; exact Γ.oT_lt hs hg hc _
        have b2 : Γ.vf t Q.1.val s g c 1 < Γ.rR g c 0 := by
          rw [hR0]; exact Γ.oT_lt hs hg hc _
        exact sr2lnkl_enc_inj_lt (sr2lnklR_pos Γ.ks Γ.wR) hrp hs hg hcK (q := 0) (by norm_num)
          b1 b2
  exact Γ.inj_ok fp P Q hout hrp hdig (by rw [htag, hv])

end Sr2lnklGeo

/-! ## 2. Key classes inject into the tag codes -/

/-- **A key class has at most `nTag t` points.** -/
theorem sr2lnkw_keycls_nTag {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (Y : Sr2lnkdSplit Γ)
    (t numR numJ nP nPv : ℕ) (π : Fin numJ → Fin nPv)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (D : Fin numR × Fin nPv) :
    ((Finset.univ.filter fun P =>
        (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis).bin P =
          (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis).bin D ∧
        (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis).row P =
          (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis).row D).card) ≤ Y.nTag t := by
  set A := Γ.addr t numR numJ nP nPv π fp
  obtain ⟨hA, -, hC⟩ := sr2lnkf_prods ent
  obtain ⟨-, -, -, pA, -, pC⟩ := sr2lnkf_mixDims_pos ent.2 ent.1
  have pA' : 0 < (sr2lnkfA ent).prod := hA ▸ pA
  have pC' : 0 < (sr2lnkfC ent).prod := hC ▸ pC
  have hrT : ∀ g c q, 0 < Y.rT g c q := sr2lnklR_pos _ _
  calc _ ≤ (range (Y.nTag t)).card := by
        refine Finset.card_le_card_of_injOn (fun P => Y.tagIx t P.2.val) ?_ ?_
        · intro P _
          simp only [coe_range, Set.mem_Iio]
          exact sr2lnkl_enc_lt hrT _
        · intro P hP Q hQ he
          simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hP hQ
          have hb' : A.binN P = A.binN Q := congrArg Fin.val (hP.1.trans hQ.1.symm)
          have hr' : A.rowN P = A.rowN Q := congrArg Fin.val (hP.2.trans hQ.2.symm)
          obtain ⟨ho, hda⟩ := sr2lnkf_enc_inj pA' (A.acu_ok P) (A.acu_ok Q) hb'
          obtain ⟨hrp, hdc⟩ := sr2lnkf_enc_inj pC' (A.cu_ok P) (A.cu_ok Q) hr'
          have he' : Y.tagIx t P.2.val = Y.tagIx t Q.2.val := he
          unfold Sr2lnkdSplit.tagIx at he'
          refine Γ.sr2lnkw_key_inj fp P Q ho hrp (fun s hs g hg => ⟨hda s hs g
            (by rw [sr2lnkf_lenA]; exact hg), hdc s hs g (by rw [sr2lnkf_lenC]; exact hg)⟩)
            fun s hs g hg c hc q hq => ?_
          have hcK := lt_of_lt_of_le hc (Γ.ks_le g)
          rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
          · have b : ∀ a, Γ.af t a s g c 0 < Y.rT g c 0 := fun a => by
              simp only [Sr2lnkdSplit.rT, sr2lnklR, hc, ↓reduceIte]; exact Γ.tg_lt hs hg hc a
            exact sr2lnkl_enc_inj_lt hrT he' hs hg hcK (q := 0) (by norm_num) (b _) (b _)
          · have b : ∀ a, Γ.af t a s g c 1 < Y.rT g c 1 := fun a => by
              simp only [Sr2lnkdSplit.rT, sr2lnklR, hc, ↓reduceIte, one_ne_zero]
              exact Γ.ch_lt hs hg hc a
            exact sr2lnkl_enc_inj_lt hrT he' hs hg hcK (q := 1) (by norm_num) (b _) (b _)
    _ = Y.nTag t := card_range _

/-! ## 3. The tag count -/

/-- Tag bits of a type: `tg + ch = b · k`. -/
theorem sr2lnkw_tag_cnt {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) (j : Fin L.nb) :
    ((sr2lnksTG L nc j + sr2lnksCH L nc j : ℕ) : ℚ) = sr2lnkBp L nc * sr2stBlockK (L.blk j) ∧
      0 ≤ sr2stBlockK (L.blk j) := by
  obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
  have hb := hL.blk j
  obtain ⟨_, _, _, H⟩ := sr2ln_blk_ok hr hb
  obtain ⟨_, _, _, _, hyi, hyf, _, _, _, _, _, _, hk0, _⟩ := sr2lnk_rates_ok hr hb
  have hP : sr2lnksPos L nc j = sr2lnkPosOf L nc j := by simp [sr2lnksPos, j.isLt]
  have hPr : sr2lnkPosOf L nc j = sr2lnkPosRow L nc (L.blk j).s (L.blk j).w row := by
    simp only [sr2lnkPosOf, hr]
  have hK : sr2stBlockK (L.blk j) = row.k := by simp only [sr2stBlockK, hr]
  have mem : ∀ q ∈ [row.chunks.2.2.1, row.chunks.2.2.2, row.k],
      q ∈ sr2lnkRatesOf (L.blk j) := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    simp only [sr2lnkRatesOf, hr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases hq with h | h | h <;> subst h <;> simp
  have c := fun q hq hq0 => sr2lnkP_cast L nc j (q := q) (mem q hq) hq0
  have hyk : row.chunks.2.2.1 + row.chunks.2.2.2 ≤ row.k := by
    have hic := H.innerChunk; have hoc := H.outerChunk
    rcases hic with ⟨-, h1⟩ | ⟨-, -, -, h1⟩ <;> rcases hoc with ⟨-, h2⟩ | ⟨-, -, h2⟩ <;> linarith
  have cyi := c row.chunks.2.2.1 (by simp) hyi
  have cyf := c row.chunks.2.2.2 (by simp) hyf
  have ck := c row.k (by simp) hk0
  have hbp : (0 : ℚ) ≤ sr2lnkBp L nc := Nat.cast_nonneg _
  have hyk' : sr2lnkP L nc row.chunks.2.2.1 + sr2lnkP L nc row.chunks.2.2.2 ≤
      sr2lnkP L nc row.k := by
    have : ((sr2lnkP L nc row.chunks.2.2.1 + sr2lnkP L nc row.chunks.2.2.2 : ℕ) : ℚ) ≤
        (sr2lnkP L nc row.k : ℕ) := by push_cast; rw [cyi, cyf, ck]; nlinarith
    exact_mod_cast this
  refine ⟨?_, by rw [hK]; exact hk0⟩
  have e : sr2lnksTG L nc j + sr2lnksCH L nc j = sr2lnkP L nc row.k := by
    simp only [sr2lnksTG, sr2lnksCH, hP, hPr, sr2lnkPosRow]; omega
  rw [e, ck, hK]

/-- `nTag t = 2^{t Σ_j ks_j (tg + ch)_j}`. -/
theorem sr2lnkw_nTag_eq (L : Sr2LaySpec) (n nc : ℕ) (hcap : Sr2lnksCaps L n nc) (η : ℚ) (N : ℕ)
    (es : List ℕ) (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))
    (t : ℕ) : (sr2lnkdSplitOf L n nc hcap η N es om).nTag t =
      2 ^ (t * ∑ j : Fin L.nb, sr2lnksKs L nc η N es j * (sr2lnksTG L nc j + sr2lnksCH L nc j)) := by
  unfold Sr2lnkdSplit.nTag Sr2lnkdSplit.rT
  rw [sr2lnklm_bsR_prod _ _ _ _ _ _ (sr2lnksGeo L n nc hcap η N es om).ks_le, sr2lnks_G,
    sr2lnks_geo_ks, sr2lnks_sum_range]
  congr 2

/-! ## 4. Powers -/

theorem sr2lnkw_pow_log {N : ℕ} (hN : 1 ≤ N) {z : ℝ} (hz : 0 ≤ z) :
    (2 : ℝ) ^ (((Nat.log2 N : ℝ) + 1) * z) ≤ 2 ^ z * (N : ℝ) ^ z := by
  have h1 : (2 : ℝ) ^ ((Nat.log2 N : ℝ) + 1) ≤ 2 * N := by
    rw [Real.rpow_add two_pos, Real.rpow_one, Real.rpow_natCast]
    have : (2 : ℝ) ^ (Nat.log2 N) ≤ N := by exact_mod_cast Nat.log2_self_le (by omega)
    linarith
  calc (2 : ℝ) ^ (((Nat.log2 N : ℝ) + 1) * z) = ((2 : ℝ) ^ ((Nat.log2 N : ℝ) + 1)) ^ z :=
        Real.rpow_mul (by norm_num) _ _
    _ ≤ (2 * N) ^ z := Real.rpow_le_rpow (by positivity) h1 hz
    _ = 2 ^ z * (N : ℝ) ^ z := Real.mul_rpow (by norm_num) (by positivity)

/-- `Σ_j |k_j|`. -/
noncomputable def sr2lnkwKs (L : Sr2LaySpec) : ℝ := ∑ j, |((sr2stBlockK (L.blk j) : ℚ) : ℝ)|

/-- **The keycls slack multiplier** `⌈(Σ|k| + 1)/δ⌉`. -/
noncomputable def sr2lnkwKk (L : Sr2LaySpec) : ℕ :=
  ⌈(sr2lnkwKs L + 1) / ((sr2lnksDel L : ℚ) : ℝ)⌉₊

/-- **The keycls constant.** -/
noncomputable def sr2lnkwCk (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℝ :=
  (2 : ℝ) ^ ((sr2lnkBp L nc : ℝ) * (1 + L.nb) * sr2lnkwKs L +
    (1 + (η : ℝ) / ((sr2lnksDel L : ℚ) : ℝ)) * (sr2lnkwKs L + 1))

theorem sr2lnkwCk_nonneg (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : 0 ≤ sr2lnkwCk L nc η := by
  unfold sr2lnkwCk; positivity

/-! ## 5. The `keycls` field -/

/-- **The tag count is small**: `nTag t ≤ C · N^{L.k + σ/4 + Kk η}`. -/
theorem sr2lnkw_nTag_bound {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) {n nc : ℕ} (hcap : Sr2lnksCaps L n nc) (hnc : 0 < nc)
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
    (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))
    (hdom : S.dom (es.map (srExchRate N))) :
    (((sr2lnkdSplitOf L n nc hcap η N es om).nTag (sr2lnksT L nc η N es) : ℕ) : ℝ) ≤
      sr2lcPow (sr2lnkwCk L nc η) 0 N
        (L.k (es.map (srExchRate N)) + sr2LSlack / 4 + sr2lnkwKk L * η) := by
  have hdom' : S.dom (sr2lnksXs N es) := hdom
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  set Y := sr2lnkdSplitOf L n nc hcap η N es om
  set t := sr2lnksT L nc η N es
  have h0 := (sr2lnkw_nTag_eq L n nc hcap η N es om t).le
  set E := t * ∑ j : Fin L.nb, sr2lnksKs L nc η N es j * (sr2lnksTG L nc j + sr2lnksCH L nc j)
    with hE
  -- 2. the exponent
  set cR : Fin L.nb → ℝ := fun j => ((sr2stBlockK (L.blk j) : ℚ) : ℝ) with hcR
  have hc0 : ∀ j, 0 ≤ cR j := fun j => by
    simp only [hcR]; exact_mod_cast (sr2lnkw_tag_cnt hk hL nc j).2
  set lam : Fin L.nb → ℝ := fun j => ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) with hlamd
  have hlam : ∀ j, 0 ≤ lam j := fun j => by
    simp only [hlamd]; exact_mod_cast hL.lam_nonneg _ hdom' j
  have hsum : ∑ j, lam j = 1 := by
    simp only [hlamd]; rw [← Rat.cast_sum, hL.lam_sum _ hdom', Rat.cast_one]
  obtain ⟨-, -, -, h4⟩ := sr2lnk_group lam hlam hsum hbp (sr2lnkK_pos L) hLr cR hc0
  set Lr := sr2lnksLr L η N with hLrd
  set Ks := sr2lnkwKs L with hKs
  have hKsc : ∑ j, cR j = Ks := by
    rw [hKs, sr2lnkwKs]; exact Finset.sum_congr rfl fun j _ => (abs_of_nonneg (hc0 j)).symm
  have hKs0 : 0 ≤ Ks := by rw [← hKsc]; exact Finset.sum_nonneg fun j _ => hc0 j
  set Lk : ℝ := ((L.k (es.map (srExchRate N)) : ℚ) : ℝ) with hLk
  have hLkm : ∑ j, lam j * cR j = Lk := by
    simp only [hlamd, hcR, hLk, Sr2LaySpec.k, Sr2LaySpec.mix, sr2lnksXs]; push_cast; rfl
  have hLk0 : 0 ≤ Lk := by
    rw [← hLkm]; exact Finset.sum_nonneg fun j _ => mul_nonneg (hlam j) (hc0 j)
  have hLkK : Lk ≤ Ks := by
    rw [← hLkm, ← hKsc]
    refine Finset.sum_le_sum fun j _ => ?_
    have hl1 : lam j ≤ 1 := by
      rw [← hsum]; exact Finset.single_le_sum (fun i _ => hlam i) (Finset.mem_univ j)
    nlinarith [hc0 j, hlam j]
  have hEr : (E : ℝ) = (sr2lnkBp L nc : ℝ) *
      ((t : ℝ) * ∑ j, ((sr2lnksKs L nc η N es j : ℕ) : ℝ) * cR j) := by
    rw [hE]; push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (sr2lnkw_tag_cnt hk hL nc j).1
    have h' : ((sr2lnksTG L nc j : ℝ) + (sr2lnksCH L nc j : ℝ)) =
        (sr2lnkBp L nc : ℝ) * cR j := by
      simp only [hcR]; exact_mod_cast this
    rw [h']; ring
  have hσ : (0 : ℝ) < (sr2LSlack : ℝ) := by sr2_slack
  have hσ1 : (sr2LSlack : ℝ) / 4 ≤ 1 := by sr2_slack
  have hK1 : (1 : ℝ) ≤ sr2lnkK L := by exact_mod_cast sr2lnkK_pos L
  have hKspec : Ks / (sr2lnkK L : ℝ) ≤ (sr2LSlack : ℝ) / 4 := by
    rw [hKs]; exact sr2lnk_K_spec_key L
  have hLr0 : 0 ≤ Lr := le_trans (by positivity) hLr
  have hmid : Lr / (sr2lnkK L : ℝ) * Ks ≤ Lr * ((sr2LSlack : ℝ) / 4) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hKspec hLr0
  have hlast : (sr2lnkBp L nc : ℝ) * (1 + L.nb / (sr2lnkK L : ℝ)) * Ks ≤
      (sr2lnkBp L nc : ℝ) * (1 + L.nb) * Ks := by
    have : (L.nb : ℝ) / (sr2lnkK L : ℝ) ≤ L.nb := div_le_self (Nat.cast_nonneg _) hK1
    have hb0 : (0 : ℝ) ≤ sr2lnkBp L nc := Nat.cast_nonneg _
    apply mul_le_mul_of_nonneg_right _ hKs0
    apply mul_le_mul_of_nonneg_left _ hb0
    linarith
  set y : ℝ := Lk + (sr2LSlack : ℝ) / 4 with hy
  set δ : ℝ := ((sr2lnksDel L : ℚ) : ℝ) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; exact_mod_cast sr2lnksDel_pos hk hL
  have hη0 : (0 : ℝ) ≤ η := by exact_mod_cast hη
  set z : ℝ := (1 + (η : ℝ) / δ) * y with hz
  have hy0 : 0 ≤ y := by rw [hy]; linarith
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  have hLrz : Lr * y = ((Nat.log2 N : ℝ) + 1) * z := by
    rw [hLrd, sr2lnksLr, hz, hδ]; push_cast; ring
  set c0 : ℝ := (sr2lnkBp L nc : ℝ) * (1 + L.nb) * Ks with hc0d
  have hEle : (E : ℝ) ≤ c0 + ((Nat.log2 N : ℝ) + 1) * z := by
    rw [hEr, ← hLrz]
    rw [hKsc, hLkm] at h4
    have h4' : (sr2lnkBp L nc : ℝ) * ((t : ℝ) * ∑ j, ((sr2lnksKs L nc η N es j : ℕ) : ℝ) * cR j) ≤
        Lr * Lk + Lr / (sr2lnkK L : ℝ) * Ks +
          (sr2lnkBp L nc : ℝ) * (1 + L.nb / (sr2lnkK L : ℝ)) * Ks := h4
    rw [hy]; nlinarith
  -- 3. the power
  have hyK : y ≤ Ks + 1 := by rw [hy]; linarith
  have hzK : z ≤ y + (sr2lnkwKk L : ℝ) * η := by
    have hKk : (Ks + 1) / δ ≤ (sr2lnkwKk L : ℝ) := by
      rw [sr2lnkwKk, ← hKs, ← hδ]; exact Nat.le_ceil _
    have : (η : ℝ) / δ * y ≤ (sr2lnkwKk L : ℝ) * η := by
      calc (η : ℝ) / δ * y = η * (y / δ) := by ring
        _ ≤ η * ((Ks + 1) / δ) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hyK hδ0.le) hη0
        _ ≤ η * (sr2lnkwKk L : ℝ) := mul_le_mul_of_nonneg_left hKk hη0
        _ = _ := by ring
    rw [hz]; nlinarith
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  calc ((Y.nTag t : ℕ) : ℝ) ≤ ((2 ^ E : ℕ) : ℝ) := by exact_mod_cast h0
    _ = (2 : ℝ) ^ (E : ℝ) := by push_cast; rw [Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ (c0 + ((Nat.log2 N : ℝ) + 1) * z) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hEle
    _ = 2 ^ c0 * 2 ^ (((Nat.log2 N : ℝ) + 1) * z) := Real.rpow_add two_pos _ _
    _ ≤ 2 ^ c0 * (2 ^ z * (N : ℝ) ^ z) :=
        mul_le_mul_of_nonneg_left (sr2lnkw_pow_log hN1 hz0) (by positivity)
    _ = 2 ^ (c0 + z) * (N : ℝ) ^ z := by rw [Real.rpow_add two_pos]; ring
    _ ≤ sr2lnkwCk L nc η * (N : ℝ) ^ (y + (sr2lnkwKk L : ℝ) * η) := by
        apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le hN1r hzK) (by positivity)
          (sr2lnkwCk_nonneg L nc η)
        rw [sr2lnkwCk]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [hc0d, ← hKs, ← hδ]
        have : z ≤ (1 + (η : ℝ) / δ) * (Ks + 1) := by
          rw [hz]; exact mul_le_mul_of_nonneg_left hyK (by positivity)
        linarith
    _ = sr2lcPow (sr2lnkwCk L nc η) 0 N
        (L.k (es.map (srExchRate N)) + sr2LSlack / 4 + sr2lnkwKk L * η) := by
        rw [sr2lcPow, pow_zero, mul_one, hy, hLk]; push_cast; ring_nf

/-- **Key classes are small**: at most `nTag t` points (`sr2lnkw_nTag_bound`). -/
theorem sr2lnkw_keycls (L : Sr2LaySpec) {n nc : ℕ} (hcap : Sr2lnksCaps L n nc) (η : ℚ) (N : ℕ)
    (es : List ℕ) (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (φ : Fin (sr2lnkdNd L n nc hcap om η N es) → Fin (sr2lnkdRadOf L n nc hcap om η N es))
    (D : Fin numR × Fin (sr2lnkdNPv L n nc hcap om η N es nP)) :
    (Finset.univ.filter fun P =>
        (sr2lnkdFrame L n nc hcap om η N es (numR := numR) π φ).bin P =
          (sr2lnkdFrame L n nc hcap om η N es (numR := numR) π φ).bin D ∧
        (sr2lnkdFrame L n nc hcap om η N es (numR := numR) π φ).row P =
          (sr2lnkdFrame L n nc hcap om η N es (numR := numR) π φ).row D).card ≤
      (sr2lnkdSplitOf L n nc hcap η N es om).nTag (sr2lnksT L nc η N es) :=
  sr2lnkw_keycls_nTag (sr2lnksGeo L n nc hcap η N es om) (sr2lnkdSplitOf L n nc hcap η N es om)
    (sr2lnksT L nc η N es) numR numJ nP _ (fun j => Fin.castLE (le_max_left _ _) (π j))
    ((sr2lnkdSplitOf L n nc hcap η N es om).fp (sr2lnksT L nc η N es) φ) D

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
# W16(d) nested kind: the price ledger for sparse **and dense** blocks
(`ModSr2LayNestedKindMathPrice`)

A nested block whose envelope product is dense (always when `o = 0`, since then the gate is
`none`) has per-unit cost `matrixCurve(l, u, c)` (`sr2lnkCostOf`, column rate `1`), and
`Sr2ProductOK.budget_dense_real` gives `B_* + w + matrixCurve + σ ≤ F − d` with
`B_* = p.b = sr2lnkOuterOf`.

* `sr2lnkmp_block_le`: for every nested block, sparse or dense,
  `cost + w + B_* ≤ F − d − δ` with the margin `δ = min σ ε` (`sr2lnkmpMargin`).
* `sr2lnkmp_mix`: mixed over `λ`: `Σ_j λ_j (cost_j + w_j + B_*j) ≤ F(S.st) − S.d − δ`.
-/

namespace APSPResearch.Modular.SharedRows

/-- The ledger margin of a nested block: `min σ ε`. -/
def sr2lnkmpMargin : ℚ := min sr2LSlack sr2Eps


/-- **Cost, order and outer bin fit the block budget**, sparse or dense. -/
theorem sr2lnkmp_block_le {b : Sr2Block} {pc : ℚ} {row : Sr2HighAnchor} {grouped : Bool}
    (hr : b.lrec = .nested pc row grouped) (hb : Sr2BlockOK b) :
    sr2lnkCostOf b + ((b.w + sr2lnkOuterOf b : ℚ) : ℝ) ≤
      ((sr2fsF b.s - b.d - sr2lnkmpMargin : ℚ) : ℝ) := by
  obtain ⟨-, hw, hdd, H⟩ := sr2ln_blk_ok hr hb
  have hP := H.product
  cases hd : (sr2lnProd b.s row).isDense with
  | false =>
    rcases hP.kind with ⟨hd', _⟩ | ⟨_, g, hg, -⟩
    · rw [hd] at hd'; exact absurd hd' (by decide)
    rw [sr2lnk_cost_sparse hr hb hd hg]
    have he := sr2lnk_budget_eq hr hb
    have hm : sr2lnkmpMargin ≤ sr2Eps := min_le_right _ _
    have h1 : (((sr2lnProd b.s row).alloc : ℚ) : ℝ) + ((b.w + sr2lnkOuterOf b : ℚ) : ℝ) =
        ((sr2fsF b.s - b.d - sr2Eps : ℚ) : ℝ) := by
      rw [← he]; push_cast; ring
    rw [h1]
    exact_mod_cast (by linarith : sr2fsF b.s - b.d - sr2Eps ≤ sr2fsF b.s - b.d - sr2lnkmpMargin)
  | true =>
    have hc : sr2lnkCostOf b = matrixCurve ((sr2lnProd b.s row).l : ℝ)
        ((sr2lnProd b.s row).u : ℝ) ((sr2lnProd b.s row).c : ℝ) := by
      simp only [sr2lnkCostOf, hr, hd]
    rw [hc]
    have hden := hP.budget_dense_real hd
    have hb' : (sr2lnProd b.s row).b = sr2lnkOuterOf b := by
      simp only [sr2lnkOuterOf, hr, Sr2ProductRec.b, sr2lnProd, hw]; ring
    have hw' : (sr2lnProd b.s row).w = b.w := by simp [sr2lnProd, hw]
    have hF : (sr2lnProd b.s row).F - (sr2lnProd b.s row).d = sr2fsF b.s - b.d := by
      simp [Sr2ProductRec.F, sr2lnProd, sr2fsF, hdd]
    rw [hb', hw', hF] at hden
    have hm : ((sr2lnkmpMargin : ℚ) : ℝ) ≤ ((sr2LSlack : ℚ) : ℝ) := by
      exact_mod_cast (min_le_left _ _ : sr2lnkmpMargin ≤ sr2LSlack)
    push_cast at hden hm ⊢
    linarith

/-- **The mixed ledger**, sparse and dense blocks: `Σ_j λ_j (cost_j + w_j + B_*j) ≤
F(S.st) − S.d − δ` at every served parameter of a nested spec. -/
theorem sr2lnkmp_mix {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) {xs : List ℚ} (hxs : S.dom xs) :
    ∑ j, ((L.lam xs j : ℚ) : ℝ) *
        (sr2lnkCostOf (L.blk j) + (((L.blk j).w + sr2lnkOuterOf (L.blk j) : ℚ) : ℝ)) ≤
      ((sr2fsF (S.st xs) - S.d xs - sr2lnkmpMargin : ℚ) : ℝ) := by
  have hj : ∀ j, sr2lnkCostOf (L.blk j) + (((L.blk j).w + sr2lnkOuterOf (L.blk j) : ℚ) : ℝ) ≤
      ((sr2fsF (L.blk j).s - (L.blk j).d - sr2lnkmpMargin : ℚ) : ℝ) := by
    intro j
    obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
    exact sr2lnkmp_block_le hr (hL.blk j)
  have hq : ∑ j, L.lam xs j * (sr2fsF (L.blk j).s - (L.blk j).d - sr2lnkmpMargin) ≤
      sr2fsF (S.st xs) - S.d xs - sr2lnkmpMargin := by
    have hlam := hL.lam_sum xs hxs
    have hd := hL.d xs hxs
    rw [hL.st xs hxs]
    simp only [Sr2LaySpec.mix] at hd
    have hF : sr2fsF (L.st xs) = ∑ j, L.lam xs j * sr2fsF (L.blk j).s := by
      simp only [sr2fsF, Sr2LaySpec.st, Sr2LaySpec.mix, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hsplit : ∑ j, L.lam xs j * (sr2fsF (L.blk j).s - (L.blk j).d - sr2lnkmpMargin) =
        ∑ j, L.lam xs j * sr2fsF (L.blk j).s - ∑ j, L.lam xs j * (L.blk j).d -
          (∑ j, L.lam xs j) * sr2lnkmpMargin := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, hF, hlam]
    linarith
  calc ∑ j, ((L.lam xs j : ℚ) : ℝ) *
        (sr2lnkCostOf (L.blk j) + (((L.blk j).w + sr2lnkOuterOf (L.blk j) : ℚ) : ℝ))
      ≤ ∑ j, ((L.lam xs j : ℚ) : ℝ) *
          ((sr2fsF (L.blk j).s - (L.blk j).d - sr2lnkmpMargin : ℚ) : ℝ) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hj j)
          (by exact_mod_cast hL.lam_nonneg xs hxs j)
    _ = ((∑ j, L.lam xs j * (sr2fsF (L.blk j).s - (L.blk j).d - sr2lnkmpMargin) : ℚ) : ℝ) := by
        push_cast; rfl
    _ ≤ _ := by exact_mod_cast hq

end APSPResearch.Modular.SharedRows

end
end

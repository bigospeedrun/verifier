module

public import Submission.M10
public import Submission.M110
public import Submission.M119
public import Submission.M127
public import Submission.M128
public import Submission.M129
public meta import Submission.M3
public import Submission.M35
public import Submission.M51
public import Submission.M54
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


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
# Nested kind RAM, edge writer: per-donor edges and tuple ranks (`ModSr2LayNestedKindRamEdMath`)

Prefix `sr2lnkrtEd`. Pure math for the nested `wEdges` consumer.

**Edges per donor.** For an enabled donor `(v', j)` (pool word `a₁ = π j`, bits
`f = nktBit fp t v' a₁`) and a tag word `λ'` (`tag λ' = λ'`), the decoded receiver is
`(nktRow λ' f (v'/PV), nktPool λ' f (a₁/PA))` (`sr2lnkrtEdRv`). It gives an edge iff
`λ' ≠ tag a₁` and both are in range (`sr2lnkrtEdAt`). `sr2lnkrtEdL` lists the donors' edges, by
`v'`, `j`, then `λ'` in `sr2lnktTags` order.
* **`sr2lnkrtEd_mem`**: `x ∈ sr2lnkrtEdL ↔ x ∈ sr2lcEdges` (the nested frame);
* **`sr2lnkrtEd_nodup`**.

**Tuple keys.** `sr2lnkrtEdKey B (b, λ, κ, z) = ((b·B + λ)·B + κ)·B + z`. With components `< B`
it is injective and `sr2lnktLe` is `≤` of keys (`sr2lnkrtEd_le_iff`). So:
* **`sr2lnkrtEd_trips_keys`**: `sr2lnktTrips.map key = (edge keys).sort (· ≤ ·)` (the distinct
  edge keys, increasing);
* **`sr2lnkrtEd_idx`**: `idxOf (tuple of x) = #{edge keys < key x}` (the rank).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section EdMath

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))

/-! ## 1. Edges per donor -/

/-- The receiver (row, pool) decoded from donor `(v₁, a₁)` at tag word `l`. -/
def sr2lnkrtEdRv (v₁ a₁ l : ℕ) : ℕ × ℕ :=
  (Γ.nktRow fp t l (Γ.nktBit fp t v₁ a₁) (v₁ / Γ.PV t),
    Γ.nktPool fp t l (Γ.nktBit fp t v₁ a₁) (a₁ / Γ.PA t))

variable {numR numI numJ w nP nPv : ℕ}

/-- The edge of donor `(v₁, j)` at tag word `l`, if any. -/
def sr2lnkrtEdAt (π : Fin numJ → Fin nPv) (v₁ : Fin numR) (j : Fin numJ) (l : ℕ) :
    Option (Sr2lcEdge numR numJ nPv) :=
  if h : Γ.tag t l = l ∧ l ≠ Γ.tag t (π j).val ∧
      (sr2lnkrtEdRv Γ t fp v₁.val (π j).val l).1 < numR ∧
      (sr2lnkrtEdRv Γ t fp v₁.val (π j).val l).2 < nPv then
    some (v₁, j, ⟨_, h.2.2.1⟩, ⟨_, h.2.2.2⟩)
  else none

/-- The edges of donor `(v₁, j)`, by tag word. -/
def sr2lnkrtEdDon (π : Fin numJ → Fin nPv) (v₁ : Fin numR) (j : Fin numJ) :
    List (Sr2lcEdge numR numJ nPv) :=
  (sr2lnktTags Γ t).filterMap (sr2lnkrtEdAt Γ t fp π v₁ j)

/-- **The edge list**: donors by row and name, receivers by tag word. -/
def sr2lnkrtEdL (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv) :
    List (Sr2lcEdge numR numJ nPv) :=
  (List.finRange numR).flatMap fun v₁ => (List.finRange numJ).flatMap fun j =>
    if (inst.L v₁ j).Nonempty then sr2lnkrtEdDon Γ t fp π v₁ j else []

theorem sr2lnkrtEd_tags_iff {l : ℕ} : l ∈ sr2lnktTags Γ t ↔ l < Γ.PA t ∧ Γ.tag t l = l := by
  simp [sr2lnktTags]

theorem sr2lnkrtEd_at_some {π : Fin numJ → Fin nPv} {v₁ : Fin numR} {j : Fin numJ} {l : ℕ}
    {x : Sr2lcEdge numR numJ nPv} (h : sr2lnkrtEdAt Γ t fp π v₁ j l = some x) :
    x.1 = v₁ ∧ x.2.1 = j ∧ Γ.tag t l = l ∧ l ≠ Γ.tag t (π j).val ∧
      x.2.2.1.val = (sr2lnkrtEdRv Γ t fp v₁.val (π j).val l).1 ∧
      x.2.2.2.val = (sr2lnkrtEdRv Γ t fp v₁.val (π j).val l).2 := by
  unfold sr2lnkrtEdAt at h
  split_ifs at h with hc
  cases h
  exact ⟨rfl, rfl, hc.1, hc.2.1, rfl, rfl⟩

theorem sr2lnkrtEd_mem_don {π : Fin numJ → Fin nPv} {v₁ : Fin numR} {j : Fin numJ}
    {x : Sr2lcEdge numR numJ nPv} :
    x ∈ sr2lnkrtEdDon Γ t fp π v₁ j ↔
      ∃ l, (l < Γ.PA t ∧ Γ.tag t l = l) ∧ sr2lnkrtEdAt Γ t fp π v₁ j l = some x := by
  simp only [sr2lnkrtEdDon, List.mem_filterMap, sr2lnkrtEd_tags_iff]

theorem sr2lnkrtEd_mem_L {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nPv}
    {x : Sr2lcEdge numR numJ nPv} :
    x ∈ sr2lnkrtEdL Γ t fp inst π ↔
      (inst.L x.1 x.2.1).Nonempty ∧ x ∈ sr2lnkrtEdDon Γ t fp π x.1 x.2.1 := by
  simp only [sr2lnkrtEdL, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨v₁, j, hx⟩
    split_ifs at hx with hL
    · obtain ⟨l, -, hl⟩ := (sr2lnkrtEd_mem_don Γ t fp).1 hx
      obtain ⟨e1, e2, -⟩ := sr2lnkrtEd_at_some Γ t fp hl
      subst e1; subst e2
      exact ⟨hL, hx⟩
    · simp at hx
  · rintro ⟨hL, hx⟩
    exact ⟨x.1, x.2.1, by rw [ite_cond_eq_true _ _ (eq_true hL)]; exact hx⟩

/-- **The listed edges are the edges** of the nested frame. -/
theorem sr2lnkrtEd_mem (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (x : Sr2lcEdge numR numJ nPv) :
    x ∈ sr2lnkrtEdL Γ t fp inst π ↔
      x ∈ sr2lcEdges inst π (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) := by
  rw [sr2lnkrtEd_mem_L, sr2lnkrtEd_mem_don]
  constructor
  · rintro ⟨hL, l, ⟨-, hl⟩, hx⟩
    obtain ⟨-, -, -, hne, hv, ha⟩ := sr2lnkrtEd_at_some Γ t fp hx
    obtain ⟨htag, hS⟩ := Γ.nkt_rec_same fp t x.1.val (π x.2.1).val l hl
    simp only [sr2lnkrtEdRv] at hv ha
    rw [← hv, ← ha] at hS
    rw [← ha] at htag
    obtain ⟨hb, hr⟩ := (sr2lnkt_key_iff Γ t fp (nP := nP) π (x.1, π x.2.1)
      (x.2.2.1, x.2.2.2)).2 hS
    simp only [sr2lcEdges, mem_filter, mem_univ, true_and]
    refine ⟨hL, fun h => hne ?_, hb, hr⟩
    have h2 := congrArg (fun P : Fin numR × Fin nPv => P.2.val) h
    simp only at h2
    rw [← htag, ← h2]
  · intro hx
    obtain ⟨hL, hS, hne⟩ := sr2lnkt_edge Γ t fp inst π hx
    obtain ⟨h1, h2⟩ := sr2lnkt_rec_of_same Γ t fp hS
    refine ⟨hL, Γ.tag t x.2.2.2.val, ⟨Γ.tag_lt t _, Γ.nkt_tag_tag t _⟩, ?_⟩
    unfold sr2lnkrtEdAt
    have hc : Γ.tag t (Γ.tag t x.2.2.2.val) = Γ.tag t x.2.2.2.val ∧
        Γ.tag t x.2.2.2.val ≠ Γ.tag t (π x.2.1).val ∧
        (sr2lnkrtEdRv Γ t fp x.1.val (π x.2.1).val (Γ.tag t x.2.2.2.val)).1 < numR ∧
        (sr2lnkrtEdRv Γ t fp x.1.val (π x.2.1).val (Γ.tag t x.2.2.2.val)).2 < nPv := by
      simp only [sr2lnkrtEdRv, h1, h2]
      exact ⟨Γ.nkt_tag_tag t _, hne, x.2.2.1.isLt, x.2.2.2.isLt⟩
    rw [dite_cond_eq_true (eq_true hc)]
    congr 1
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
    · exact h1
    · exact h2

/-- **No edge is listed twice.** -/
theorem sr2lnkrtEd_nodup (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv) :
    (sr2lnkrtEdL Γ t fp inst π).Nodup := by
  have hdon : ∀ (v₁ : Fin numR) (j : Fin numJ), (sr2lnkrtEdDon Γ t fp π v₁ j).Nodup := by
    intro v₁ j
    refine List.Nodup.filterMap ?_ ((List.nodup_range).filter _)
    intro l l' x hx hx'
    obtain ⟨-, -, hl, -, -, ha⟩ := sr2lnkrtEd_at_some Γ t fp hx
    obtain ⟨-, -, hl', -, -, ha'⟩ := sr2lnkrtEd_at_some Γ t fp hx'
    have e := (Γ.nkt_rec_same fp t v₁.val (π j).val l hl).1
    have e' := (Γ.nkt_rec_same fp t v₁.val (π j).val l' hl').1
    simp only [sr2lnkrtEdRv] at ha ha'
    rw [← ha] at e
    rw [← ha'] at e'
    rw [← e, ← e']
  have hfin : ∀ (v₁ : Fin numR) (j : Fin numJ), ∀ x ∈ (if (inst.L v₁ j).Nonempty then sr2lnkrtEdDon Γ t fp π v₁ j else []),
      x.1 = v₁ ∧ x.2.1 = j := by
    intro v₁ j x hx
    split_ifs at hx
    · obtain ⟨l, -, hl⟩ := (sr2lnkrtEd_mem_don Γ t fp).1 hx
      obtain ⟨e1, e2, -⟩ := sr2lnkrtEd_at_some Γ t fp hl
      exact ⟨e1, e2⟩
    · simp at hx
  unfold sr2lnkrtEdL
  rw [List.nodup_flatMap]
  refine ⟨fun v₁ _ => ?_, (List.nodup_finRange numR).imp fun {a b} hab => ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun j _ => ?_, (List.nodup_finRange numJ).imp fun {a b} hab => ?_⟩
    · split_ifs
      · exact hdon v₁ j
      · exact List.nodup_nil
    · rw [Function.onFun, List.disjoint_left]
      intro x hx hx'
      exact hab ((hfin v₁ a x hx).2.symm.trans (hfin v₁ b x hx').2)
  · rw [Function.onFun, List.disjoint_left]
    intro x hx hx'
    simp only [List.mem_flatMap, List.mem_finRange, true_and] at hx hx'
    obtain ⟨j, hj⟩ := hx
    obtain ⟨j', hj'⟩ := hx'
    exact hab ((hfin a j x hj).1.symm.trans (hfin b j' x hj').1)

/-! ## 2. Tuple keys -/

/-- The integer key of a tuple `(b, λ, κ, z)`. -/
def sr2lnkrtEdKey (B : ℕ) (e : Bool × ℕ × ℕ × ℕ) : ℕ :=
  (((if e.1 then 1 else 0) * B + e.2.1) * B + e.2.2.1) * B + e.2.2.2

/-- The components `λ, κ, z` of a tuple are below `B`. -/
def Sr2lnkrtEdBd (B : ℕ) (e : Bool × ℕ × ℕ × ℕ) : Prop := e.2.1 < B ∧ e.2.2.1 < B ∧ e.2.2.2 < B

theorem sr2lnkrtEd_mr_le {B x x' z z' : ℕ} (hz : z < B) (hz' : z' < B) :
    x * B + z ≤ x' * B + z' ↔ x < x' ∨ (x = x' ∧ z ≤ z') := by
  constructor
  · intro h
    rcases lt_trichotomy x x' with h1 | rfl | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have : (x' + 1) * B ≤ x * B := Nat.mul_le_mul_right _ h1
      nlinarith
  · rintro (h | ⟨rfl, h⟩)
    · have : (x + 1) * B ≤ x' * B := Nat.mul_le_mul_right _ h
      nlinarith
    · omega

theorem sr2lnkrtEd_mr_eq {B x x' z z' : ℕ} (hz : z < B) (hz' : z' < B) :
    x * B + z = x' * B + z' ↔ x = x' ∧ z = z' := by
  constructor
  · intro h
    have h1 := (sr2lnkrtEd_mr_le hz hz').1 h.le
    have h2 := (sr2lnkrtEd_mr_le hz' hz).1 h.ge
    omega
  · rintro ⟨rfl, rfl⟩; rfl

theorem sr2lnkrtEd_mr_lt {B x x' z z' : ℕ} (hz : z < B) (hz' : z' < B) :
    x * B + z < x' * B + z' ↔ x < x' ∨ (x = x' ∧ z < z') := by
  rw [lt_iff_le_and_ne, sr2lnkrtEd_mr_le hz hz', Ne, sr2lnkrtEd_mr_eq hz hz']
  omega


/-- **Keys order tuples like `sr2lnktLe`.** -/
theorem sr2lnkrtEd_le_iff {B : ℕ} {a b : Bool × ℕ × ℕ × ℕ} (ha : Sr2lnkrtEdBd B a)
    (hb : Sr2lnkrtEdBd B b) : sr2lnktLe a b = true ↔ sr2lnkrtEdKey B a ≤ sr2lnkrtEdKey B b := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  obtain ⟨ha2, ha3, ha4⟩ := ha
  obtain ⟨hb2, hb3, hb4⟩ := hb
  simp only at ha2 ha3 ha4 hb2 hb3 hb4
  unfold sr2lnkrtEdKey
  simp only
  rw [sr2lnkrtEd_mr_le ha4 hb4, sr2lnkrtEd_mr_lt ha3 hb3, sr2lnkrtEd_mr_eq ha3 hb3,
    sr2lnkrtEd_mr_lt ha2 hb2, sr2lnkrtEd_mr_eq ha2 hb2]
  unfold sr2lnktLe
  cases a1 <;> cases b1 <;> simp <;> split_ifs <;> simp_all

/-- **Keys are injective** on bounded tuples. -/
theorem sr2lnkrtEd_key_inj {B : ℕ} {a b : Bool × ℕ × ℕ × ℕ} (ha : Sr2lnkrtEdBd B a)
    (hb : Sr2lnkrtEdBd B b) (h : sr2lnkrtEdKey B a = sr2lnkrtEdKey B b) : a = b := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  obtain ⟨ha2, ha3, ha4⟩ := ha
  obtain ⟨hb2, hb3, hb4⟩ := hb
  simp only at ha2 ha3 ha4 hb2 hb3 hb4
  unfold sr2lnkrtEdKey at h
  simp only at h
  rw [sr2lnkrtEd_mr_eq ha4 hb4, sr2lnkrtEd_mr_eq ha3 hb3, sr2lnkrtEd_mr_eq ha2 hb2] at h
  obtain ⟨⟨⟨h1, rfl⟩, rfl⟩, rfl⟩ := h
  cases a1 <;> cases b1 <;> simp_all

theorem sr2lnkrtEd_le_trans (a b c : Bool × ℕ × ℕ × ℕ) :
    sr2lnktLe a b = true → sr2lnktLe b c = true → sr2lnktLe a c = true := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  obtain ⟨c1, c2, c3, c4⟩ := c
  unfold sr2lnktLe
  cases a1 <;> cases b1 <;> cases c1 <;> simp <;> split_ifs <;> (try simp_all) <;> omega

theorem sr2lnkrtEd_le_total (a b : Bool × ℕ × ℕ × ℕ) :
    (sr2lnktLe a b || sr2lnktLe b a) = true := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  unfold sr2lnktLe
  cases a1 <;> cases b1 <;> simp <;> split_ifs <;> (try simp_all) <;> omega

/-! ## 3. The sorted tuples and their ranks -/

section Trips

variable (Y : Sr2lnktFS Γ) (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)

/-- The keys of the edges' tuples. -/
def sr2lnkrtEdKs (B : ℕ) : Finset ℕ :=
  (sr2lcEdges inst π F).image fun y => sr2lnkrtEdKey B (sr2lnktEdgeT Γ t fp Y π y)

theorem sr2lnkrtEd_trips_pw :
    (sr2lnktTrips Γ t fp Y inst π F).Pairwise fun a b => sr2lnktLe a b = true :=
  List.Pairwise.sublist (List.dedup_sublist _)
    (List.pairwise_mergeSort sr2lnkrtEd_le_trans sr2lnkrtEd_le_total _)

variable {Γ t fp Y inst π F}

theorem sr2lnkrtEd_trips_bd {B : ℕ}
    (hB : ∀ y ∈ sr2lcEdges inst π F, Sr2lnkrtEdBd B (sr2lnktEdgeT Γ t fp Y π y)) :
    ∀ e ∈ sr2lnktTrips Γ t fp Y inst π F, Sr2lnkrtEdBd B e := by
  intro e he
  obtain ⟨y, hy, rfl⟩ := (sr2lnkt_trips_mem_iff Γ t fp Y inst π F).1 he
  exact hB y hy

/-- The tuple keys are strictly increasing. -/
theorem sr2lnkrtEd_keys_lt {B : ℕ}
    (hB : ∀ y ∈ sr2lcEdges inst π F, Sr2lnkrtEdBd B (sr2lnktEdgeT Γ t fp Y π y)) :
    ((sr2lnktTrips Γ t fp Y inst π F).map (sr2lnkrtEdKey B)).Pairwise (· < ·) := by
  have hbd := sr2lnkrtEd_trips_bd hB
  rw [List.pairwise_map]
  refine ((sr2lnkrtEd_trips_pw Γ t fp Y inst π F).and
    (sr2lnkt_trips_nodup Γ t fp Y inst π F)).imp_of_mem fun ha hb h => ?_
  have h1 := (sr2lnkrtEd_le_iff (hbd _ ha) (hbd _ hb)).1 h.1
  exact lt_of_le_of_ne h1 fun he => h.2 (sr2lnkrtEd_key_inj (hbd _ ha) (hbd _ hb) he)

theorem sr2lnkrtEd_keys_toFinset (B : ℕ) :
    ((sr2lnktTrips Γ t fp Y inst π F).map (sr2lnkrtEdKey B)).toFinset =
      sr2lnkrtEdKs Γ t fp Y inst π F B := by
  ext k
  simp only [List.mem_toFinset, List.mem_map, sr2lnkrtEdKs, Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨y, hy, rfl⟩ := (sr2lnkt_trips_mem_iff Γ t fp Y inst π F).1 he
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, sr2lnkt_trip_mem Γ t fp Y inst π F hy, rfl⟩

/-- **The tuple keys, in order**, are the sorted distinct edge keys. -/
theorem sr2lnkrtEd_trips_keys {B : ℕ}
    (hB : ∀ y ∈ sr2lcEdges inst π F, Sr2lnkrtEdBd B (sr2lnktEdgeT Γ t fp Y π y)) :
    (sr2lnktTrips Γ t fp Y inst π F).map (sr2lnkrtEdKey B) =
      (sr2lnkrtEdKs Γ t fp Y inst π F B).sort (· ≤ ·) := by
  have hlt := sr2lnkrtEd_keys_lt hB
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ h1 h2 => le_antisymm h1 h2)
    (hlt.imp le_of_lt) (Finset.pairwise_sort _ _) ?_
  refine List.perm_of_nodup_nodup_toFinset_eq (hlt.imp ne_of_lt) (Finset.sort_nodup _ _) ?_
  rw [Finset.sort_toFinset, sr2lnkrtEd_keys_toFinset]

/-- In a strictly increasing list, `#{entries < l[i]} = i`. -/
theorem sr2lnkrtEd_countP_lt {K : List ℕ} (hK : K.Pairwise (· < ·)) {i : ℕ} (hi : i < K.length)
    {c : ℕ} (hc : K[i] = c) : K.countP (fun k => decide (k < c)) = i := by
  have hK' := List.pairwise_iff_getElem.1 hK
  rw [← List.take_append_drop i K, List.countP_append]
  have h1 : (K.take i).countP (fun k => decide (k < c)) = i := by
    rw [List.countP_eq_length.2, List.length_take, min_eq_left hi.le]
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 ha
    simp only [decide_eq_true_eq, ← hc]
    exact hK' j i (by omega) hi (by omega)
  have h2 : (K.drop i).countP (fun k => decide (k < c)) = 0 := by
    rw [List.countP_eq_zero]
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.1 ha
    simp only [decide_eq_true_eq, not_lt, ← hc]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    · exact (hK' i (i + j) hi (by omega) (by omega)).le
  rw [h1, h2, Nat.add_zero]

/-- **The tuple index of an edge is the rank of its key** among the edge keys. -/
theorem sr2lnkrtEd_idx {B : ℕ}
    (hB : ∀ y ∈ sr2lcEdges inst π F, Sr2lnkrtEdBd B (sr2lnktEdgeT Γ t fp Y π y))
    {x : Sr2lcEdge numR numJ nPv} (hx : x ∈ sr2lcEdges inst π F) :
    (sr2lnktTrips Γ t fp Y inst π F).idxOf (sr2lnktEdgeT Γ t fp Y π x) =
      ((sr2lnkrtEdKs Γ t fp Y inst π F B).filter
        (· < sr2lnkrtEdKey B (sr2lnktEdgeT Γ t fp Y π x))).card := by
  set D := sr2lnktTrips Γ t fp Y inst π F with hD
  set e := sr2lnktEdgeT Γ t fp Y π x
  have he : e ∈ D := sr2lnkt_trip_mem Γ t fp Y inst π F hx
  have hi : D.idxOf e < D.length := List.idxOf_lt_length_iff.2 he
  have hDe : D[D.idxOf e] = e := List.getElem_idxOf hi
  have hlt := sr2lnkrtEd_keys_lt (Γ := Γ) (t := t) (fp := fp) (Y := Y) (inst := inst) (π := π)
    (F := F) hB
  rw [← hD] at hlt
  have hKi : (D.map (sr2lnkrtEdKey B))[D.idxOf e]'(by simpa using hi) = sr2lnkrtEdKey B e := by
    rw [List.getElem_map, hDe]
  rw [← sr2lnkrtEd_keys_toFinset (Γ := Γ) (t := t) (fp := fp) (Y := Y) (inst := inst) (π := π)
    (F := F) B, ← hD]
  have hf : (D.map (sr2lnkrtEdKey B)).toFinset.filter (· < sr2lnkrtEdKey B e) =
      ((D.map (sr2lnkrtEdKey B)).filter fun k => decide (k < sr2lnkrtEdKey B e)).toFinset := by
    ext k; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  rw [hf, List.toFinset_card_of_nodup ((hlt.imp ne_of_lt).filter _),
    ← List.countP_eq_length_filter]
  exact (sr2lnkrtEd_countP_lt hlt (i := D.idxOf e) (by simpa using hi) hKi).symm

end Trips

end EdMath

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
# Shared-rows 2.8532298: kind RAM library, receivers of a donor (`ModSr2LayKindRamLibRecv`)

Family-agnostic math for the edge writer of every frame built on a bit geometry `Sr2lvgPar`
(dense visible `sr2lvgFrame`, projected visible, …). Prefix `sr2lkrl`.

For a donor `(v', a₁)` of tag `λ₁` and a tag `λ₂`, the point of tag `λ₂` with the donor's bin
and row is unique: its pool is `recvPool λ₁ λ₂ v' a₁` (ModSr2LayVisKindLab) and its row is
`sr2lkrlRecvRow g λ₁ λ₂ v' a₁` (the donor's words read at `λ₂`'s target slots, then the donor's
unused targets). So the edges of a donor are found by one pass over `λ₂ < 2^nK`, `λ₂ ≠ λ₁`,
with a range check `row < numR`, `pool < nP` (`sr2lkrl_edge_iff`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lkrl_enc_ext {n : ℕ} {f g : ℕ → Bool} (h : ∀ i < n, f i = g i) :
    sr2lvgEnc n f = sr2lvgEnc n g := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [sr2lvg_enc_testBit, sr2lvg_enc_testBit]
  by_cases hi : i < n
  · rw [h i hi]
  · simp [hi]

namespace Sr2lvgPar

variable (g : Sr2lvgPar)

/-- The receiving row of donor `(v', a₁)` (tag `λ₁`) at tag `λ₂`. -/
def sr2lkrlRecvRow (l₁ l₂ v' a₁ : ℕ) : ℕ :=
  sr2lvgEnc (g.MF + g.MO) (fun i => if i < g.MF then
      g.fw l₁ v' a₁ (sr2lvgUnrank (range g.NF \ g.SF l₂) i)
    else g.ow l₁ v' a₁ (sr2lvgUnrank (range g.NO \ g.SO l₂) (i - g.MF))) +
    2 ^ (g.MF + g.MO) * g.unT v'

theorem sr2lkrl_card_cF (hOK : g.OK) (l : ℕ) : (range g.NF \ g.SF l).card = g.MF := by
  obtain ⟨hSF, hcF, -, -⟩ := hOK l
  rw [card_sdiff_of_subset hSF, card_range, hcF]; rfl

theorem sr2lkrl_card_cO (hOK : g.OK) (l : ℕ) : (range g.NO \ g.SO l).card = g.MO := by
  obtain ⟨-, -, hSO, hcO⟩ := hOK l
  rw [card_sdiff_of_subset hSO, card_range, hcO]; rfl

/-- **The receiving row decodes** from the donor (same words and unused targets). -/
theorem sr2lkrl_recvRow_eq (hOK : g.OK) {l₁ v' a₁ v a : ℕ}
    (hw : ∀ s < g.NF, g.fw l₁ v' a₁ s = g.fw (g.tag a) v a s)
    (ho : ∀ s < g.NO, g.ow l₁ v' a₁ s = g.ow (g.tag a) v a s) (hu : g.unT v' = g.unT v) :
    g.sr2lkrlRecvRow l₁ (g.tag a) v' a₁ = v := by
  set l₂ := g.tag a
  have hcF := g.sr2lkrl_card_cF hOK l₂
  have hcO := g.sr2lkrl_card_cO hOK l₂
  apply Nat.eq_of_testBit_eq
  intro i
  unfold sr2lkrlRecvRow
  rw [sr2lvl_testBit_split (sr2lvg_enc_lt _ _), sr2lvg_enc_testBit]
  by_cases h1 : i < g.MF
  · have hi : i < g.MF + g.MO := by omega
    simp only [hi, decide_true, Bool.true_and, ite_true, h1]
    obtain ⟨hs, hrk⟩ := sr2lvg_unrank_mem (S := range g.NF \ g.SF l₂) (r := i) (by omega)
    have hs' := mem_sdiff.1 hs
    rw [hw _ (mem_range.1 hs'.1)]
    simp only [fw, hs'.2, ite_false, hrk]
  by_cases h2 : i < g.MF + g.MO
  · simp only [h2, decide_true, Bool.true_and, ite_true, h1, ite_false]
    obtain ⟨hs, hrk⟩ := sr2lvg_unrank_mem (S := range g.NO \ g.SO l₂) (r := i - g.MF)
      (by omega)
    have hs' := mem_sdiff.1 hs
    rw [ho _ (mem_range.1 hs'.1)]
    simp only [ow, hs'.2, ite_false, hrk]
    rw [show g.MF + (i - g.MF) = i by omega]
  · simp only [h2, decide_false, Bool.false_and, ite_false]
    rw [hu]
    simp only [unT, Nat.testBit_div_two_pow]
    rw [show i - (g.MF + g.MO) + (g.MF + g.MO) = i by omega]

theorem sr2lkrl_tag_recvPool {l₁ l₂ v' a₁ : ℕ} (hl : l₂ < 2 ^ g.nK) :
    g.tag (g.recvPool l₁ l₂ v' a₁) = l₂ := by
  unfold tag recvPool
  rw [sr2lvl_mod_split hl]

/-- The receiver's fixed word is the donor's. -/
theorem sr2lkrl_recv_fw (hOK : g.OK) {l₁ l₂ v' a₁ : ℕ} (hl : l₂ < 2 ^ g.nK) {s : ℕ}
    (hs : s < g.NF) :
    g.fw l₂ (g.sr2lkrlRecvRow l₁ l₂ v' a₁) (g.recvPool l₁ l₂ v' a₁) s = g.fw l₁ v' a₁ s := by
  obtain ⟨hSF, hcF, -, -⟩ := hOK l₂
  have hcF' := g.sr2lkrl_card_cF hOK l₂
  by_cases hm : s ∈ g.SF l₂
  · have hr := sr2lvg_rank_lt hm
    rw [hcF] at hr
    simp only [fw, hm, ite_true, sbit, recvPool]
    rw [sr2lvl_testBit_split hl, if_neg (by omega), show g.nK + sr2lvgRank (g.SF l₂) s - g.nK =
      sr2lvgRank (g.SF l₂) s by omega, sr2lvl_testBit_split (sr2lvg_enc_lt _ _), if_pos hr,
      sr2lvg_enc_testBit]
    simp [hr, sr2lvg_unrank_rank hm]
  · have hmc : s ∈ range g.NF \ g.SF l₂ := mem_sdiff.2 ⟨mem_range.2 hs, hm⟩
    have hr := sr2lvg_rank_lt hmc
    rw [hcF'] at hr
    simp only [fw, hm, ite_false, sr2lkrlRecvRow]
    rw [sr2lvl_testBit_split (sr2lvg_enc_lt _ _), if_pos (by omega), sr2lvg_enc_testBit]
    simp [hr, show sr2lvgRank (range g.NF \ g.SF l₂) s < g.MF + g.MO by omega,
      sr2lvg_unrank_rank hmc, fw]

/-- The receiver's omitted word is the donor's. -/
theorem sr2lkrl_recv_ow (hOK : g.OK) {l₁ l₂ v' a₁ : ℕ} (hl : l₂ < 2 ^ g.nK) {s : ℕ}
    (hs : s < g.NO) :
    g.ow l₂ (g.sr2lkrlRecvRow l₁ l₂ v' a₁) (g.recvPool l₁ l₂ v' a₁) s = g.ow l₁ v' a₁ s := by
  obtain ⟨-, -, hSO, hcO⟩ := hOK l₂
  have hcO' := g.sr2lkrl_card_cO hOK l₂
  by_cases hm : s ∈ g.SO l₂
  · have hr := sr2lvg_rank_lt hm
    rw [hcO] at hr
    simp only [ow, hm, ite_true, sbit, recvPool]
    rw [sr2lvl_testBit_split hl, if_neg (by omega), show g.nK + (g.FF + sr2lvgRank (g.SO l₂) s)
      - g.nK = g.FF + sr2lvgRank (g.SO l₂) s by omega, sr2lvl_testBit_split (sr2lvg_enc_lt _ _),
      if_neg (by omega), show g.FF + sr2lvgRank (g.SO l₂) s - g.FF = sr2lvgRank (g.SO l₂) s by
      omega, sr2lvl_testBit_split (sr2lvg_enc_lt _ _), if_pos hr, sr2lvg_enc_testBit]
    simp [hr, sr2lvg_unrank_rank hm]
  · have hmc : s ∈ range g.NO \ g.SO l₂ := mem_sdiff.2 ⟨mem_range.2 hs, hm⟩
    have hr := sr2lvg_rank_lt hmc
    rw [hcO'] at hr
    simp only [ow, hm, ite_false, sr2lkrlRecvRow]
    rw [sr2lvl_testBit_split (sr2lvg_enc_lt _ _), if_pos (by omega), sr2lvg_enc_testBit]
    simp [show g.MF + sr2lvgRank (range g.NO \ g.SO l₂) s < g.MF + g.MO by omega,
      sr2lvg_unrank_rank hmc]

theorem sr2lkrl_recv_unS {l₁ l₂ v' a₁ : ℕ} (hl : l₂ < 2 ^ g.nK) :
    g.unS (g.recvPool l₁ l₂ v' a₁) = g.unS a₁ := by
  unfold unS recvPool
  rw [pow_add, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    sr2lvl_div_split hl, sr2lvl_div_split (sr2lvg_enc_lt _ _), sr2lvl_div_split (sr2lvg_enc_lt _ _)]
  rw [unS, pow_add, pow_add]

theorem sr2lkrl_recv_unT {l₁ l₂ v' a₁ : ℕ} :
    g.unT (g.sr2lkrlRecvRow l₁ l₂ v' a₁) = g.unT v' := by
  unfold unT sr2lkrlRecvRow
  rw [sr2lvl_div_split (sr2lvg_enc_lt _ _)]
  rfl

/-- The receiver has the donor's bin. -/
theorem sr2lkrl_recv_binN (hOK : g.OK) {l₂ v' a₁ : ℕ} (hl : l₂ < 2 ^ g.nK) :
    g.binN (g.sr2lkrlRecvRow (g.tag a₁) l₂ v' a₁) (g.recvPool (g.tag a₁) l₂ v' a₁) =
      g.binN v' a₁ := by
  unfold binN
  rw [g.sr2lkrl_tag_recvPool hl, g.sr2lkrl_recv_unS hl,
    sr2lkrl_enc_ext fun s hs => g.sr2lkrl_recv_fw hOK hl hs]

/-- The receiver has the donor's row. -/
theorem sr2lkrl_recv_rowN (hOK : g.OK) {l₂ v' a₁ : ℕ} (hl : l₂ < 2 ^ g.nK) :
    g.rowN (g.sr2lkrlRecvRow (g.tag a₁) l₂ v' a₁) (g.recvPool (g.tag a₁) l₂ v' a₁) =
      g.rowN v' a₁ := by
  unfold rowN
  rw [g.sr2lkrl_tag_recvPool hl, g.sr2lkrl_recv_unT,
    sr2lkrl_enc_ext fun s hs => g.sr2lkrl_recv_ow hOK hl hs]

/-- **Same key iff receiver of its tag**: a point `(v, a)` has the donor's bin and row iff it is
the donor's receiver at the tag of `a`. -/
theorem sr2lkrl_key_iff (hOK : g.OK) {v' a₁ v a : ℕ} :
    (g.binN v' a₁ = g.binN v a ∧ g.rowN v' a₁ = g.rowN v a) ↔
      (a = g.recvPool (g.tag a₁) (g.tag a) v' a₁ ∧
        v = g.sr2lkrlRecvRow (g.tag a₁) (g.tag a) v' a₁) := by
  constructor
  · rintro ⟨hb, hr⟩
    obtain ⟨hw, hu⟩ := g.bin_words hb
    obtain ⟨ho, hu'⟩ := g.row_words hr
    exact ⟨(g.recvPool_eq hOK hw ho hu).symm, (g.sr2lkrl_recvRow_eq hOK hw ho hu').symm⟩
  · rintro ⟨ha, hv⟩
    have hl := g.tag_lt a
    have e1 := g.sr2lkrl_recv_binN hOK (v' := v') (a₁ := a₁) hl
    have e2 := g.sr2lkrl_recv_rowN hOK (v' := v') (a₁ := a₁) hl
    rw [← ha, ← hv] at e1 e2
    exact ⟨e1.symm, e2.symm⟩

end Sr2lvgPar

/-- **Edges of the dense visible frame**, characterized by receivers: `x = (v', j, v, a)` is an
edge iff the donor is enabled, the tags differ, and `(v, a)` is the donor's receiver at the
tag of `a`. -/
theorem sr2lkrl_edge_iff {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (g : Sr2lvgPar) (hOK : g.OK) (ent : List IncFactor × ℕ) (t : ℕ)
    (x : Sr2lcEdge numR numJ nP) :
    x ∈ sr2lcEdges inst π (sr2lvgFrame g ent t (numR := numR) π) ↔
      (inst.L x.1 x.2.1).Nonempty ∧ g.tag (π x.2.1).val ≠ g.tag x.2.2.2.val ∧
        x.2.2.2.val = g.recvPool (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) x.1.val (π x.2.1).val ∧
        x.2.2.1.val = g.sr2lkrlRecvRow (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) x.1.val
          (π x.2.1).val := by
  simp only [sr2lcEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  have hb : ∀ P Q : Fin numR × Fin nP, (sr2lvgFrame g ent t (numR := numR) π).bin P =
      (sr2lvgFrame g ent t (numR := numR) π).bin Q ↔ g.binN P.1.val P.2.val = g.binN Q.1.val Q.2.val :=
    fun P Q => ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  have hr : ∀ P Q : Fin numR × Fin nP, (sr2lvgFrame g ent t (numR := numR) π).row P =
      (sr2lvgFrame g ent t (numR := numR) π).row Q ↔ g.rowN P.1.val P.2.val = g.rowN Q.1.val Q.2.val :=
    fun P Q => ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  rw [hb, hr]
  constructor
  · rintro ⟨hL, hne, h1, h2⟩
    obtain ⟨ha, hv⟩ := (g.sr2lkrl_key_iff hOK).1 ⟨h1, h2⟩
    refine ⟨hL, fun ht => hne ?_, ha, hv⟩
    obtain ⟨ha', hv'⟩ := g.point_eq hOK h1 h2 ht
    exact Prod.ext (Fin.ext hv') (Fin.ext ha')
  · rintro ⟨hL, ht, ha, hv⟩
    obtain ⟨h1, h2⟩ := (g.sr2lkrl_key_iff hOK).2 ⟨ha, hv⟩
    refine ⟨hL, fun he => ht ?_, h1, h2⟩
    have := congrArg (fun P : Fin numR × Fin nP => g.tag P.2.val) he
    exact this

/-! ## Sum forms (for the RAM loops, which accumulate powers of two) -/

/-- A bit word as a sum of powers of two. -/
theorem sr2lkrl_enc_sum : ∀ (n : ℕ) (f : ℕ → Bool),
    sr2lvgEnc n f = ∑ i ∈ range n, if f i then 2 ^ i else 0
  | 0, f => by simp [sr2lvgEnc]
  | n + 1, f => by
    rw [sr2lvgEnc, Nat.bit_val, sr2lkrl_enc_sum n, Finset.sum_range_succ']
    simp only [pow_zero, pow_succ, Finset.mul_sum]
    have : ∀ i ∈ range n, 2 * (if f (i + 1) then 2 ^ i else 0) =
        if f (i + 1) then 2 ^ i * 2 else 0 := fun i _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl this]
    cases f 0 <;> simp <;> ring

/-- A packed word as a sum over the set, at the ranks. -/
theorem sr2lkrl_pack_sum (S : Finset ℕ) (f : ℕ → Bool) :
    sr2lvgPack S f = ∑ s ∈ S, if f s then 2 ^ sr2lvgRank S s else 0 := by
  unfold sr2lvgPack
  rw [sr2lkrl_enc_sum]
  refine Finset.sum_nbij' (fun i => sr2lvgUnrank S i) (fun s => sr2lvgRank S s) ?_ ?_ ?_ ?_ ?_
  · intro i hi; exact (sr2lvg_unrank_mem (Finset.mem_range.1 hi)).1
  · intro s hs; exact Finset.mem_range.2 (sr2lvg_rank_lt hs)
  · intro i hi; exact (sr2lvg_unrank_mem (Finset.mem_range.1 hi)).2
  · intro s hs; exact sr2lvg_unrank_rank hs
  · intro i hi; rw [(sr2lvg_unrank_mem (Finset.mem_range.1 hi)).2]


/-- Splitting a bit word. -/
theorem sr2lkrl_enc_add (a b : ℕ) (f : ℕ → Bool) :
    sr2lvgEnc (a + b) f = sr2lvgEnc a f + 2 ^ a * sr2lvgEnc b (fun i => f (a + i)) := by
  rw [sr2lkrl_enc_sum, sr2lkrl_enc_sum, sr2lkrl_enc_sum, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [pow_add]

/-- A pack over a subset of `range n` as a sum over `range n`. -/
theorem sr2lkrl_pack_range {S : Finset ℕ} {n : ℕ} (hS : S ⊆ range n) (f : ℕ → Bool) :
    sr2lvgPack S f = ∑ s ∈ range n, if s ∈ S ∧ f s = true then 2 ^ sr2lvgRank S s else 0 := by
  rw [sr2lkrl_pack_sum, ← Finset.sum_filter_add_sum_filter_not (range n) (· ∈ S)]
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hS]
  have h2 : ∑ s ∈ (range n).filter (fun s => s ∉ S),
      (if s ∈ S ∧ f s = true then 2 ^ sr2lvgRank S s else 0) = 0 :=
    Finset.sum_eq_zero fun s hs => by simp [(Finset.mem_filter.1 hs).2]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp [hs]

namespace Sr2lvgPar

variable (g : Sr2lvgPar)

/-- **The receiving pool as the RAM accumulates it**: one pass over the fixed and omitted slots. -/
theorem sr2lkrl_recvPool_sum (hOK : g.OK) (l₁ l₂ v' a₁ : ℕ) :
    g.recvPool l₁ l₂ v' a₁ = l₂ + 2 ^ g.nK * ((∑ s ∈ range g.NF,
        if s ∈ g.SF l₂ ∧ g.fw l₁ v' a₁ s = true then 2 ^ sr2lvgRank (g.SF l₂) s else 0) +
      2 ^ g.FF * ((∑ s ∈ range g.NO,
        if s ∈ g.SO l₂ ∧ g.ow l₁ v' a₁ s = true then 2 ^ sr2lvgRank (g.SO l₂) s else 0) +
      2 ^ g.FO * g.unS a₁)) := by
  obtain ⟨hSF, hcF, hSO, hcO⟩ := hOK l₂
  unfold recvPool
  rw [← sr2lkrl_pack_range hSF, ← sr2lkrl_pack_range hSO, sr2lvgPack, sr2lvgPack, hcF, hcO]

/-- **The receiving row as the RAM accumulates it.** -/
theorem sr2lkrl_recvRow_sum (hOK : g.OK) (l₁ l₂ v' a₁ : ℕ) :
    g.sr2lkrlRecvRow l₁ l₂ v' a₁ = (∑ s ∈ range g.NF,
        if s ∈ range g.NF \ g.SF l₂ ∧ g.fw l₁ v' a₁ s = true then
          2 ^ sr2lvgRank (range g.NF \ g.SF l₂) s else 0) +
      2 ^ g.MF * ((∑ s ∈ range g.NO,
        if s ∈ range g.NO \ g.SO l₂ ∧ g.ow l₁ v' a₁ s = true then
          2 ^ sr2lvgRank (range g.NO \ g.SO l₂) s else 0) +
      2 ^ g.MO * g.unT v') := by
  have hcF := g.sr2lkrl_card_cF hOK l₂
  have hcO := g.sr2lkrl_card_cO hOK l₂
  unfold sr2lkrlRecvRow
  rw [← sr2lkrl_pack_range Finset.sdiff_subset, ← sr2lkrl_pack_range Finset.sdiff_subset,
    sr2lvgPack, sr2lvgPack, hcF, hcO, sr2lkrl_enc_add]
  have e1 : sr2lvgEnc g.MF (fun i => if i < g.MF then
      g.fw l₁ v' a₁ (sr2lvgUnrank (range g.NF \ g.SF l₂) i)
    else g.ow l₁ v' a₁ (sr2lvgUnrank (range g.NO \ g.SO l₂) (i - g.MF))) =
      sr2lvgEnc g.MF fun r => g.fw l₁ v' a₁ (sr2lvgUnrank (range g.NF \ g.SF l₂) r) :=
    sr2lkrl_enc_ext fun i hi => by simp [hi]
  have e2 : sr2lvgEnc g.MO (fun i => if g.MF + i < g.MF then
      g.fw l₁ v' a₁ (sr2lvgUnrank (range g.NF \ g.SF l₂) (g.MF + i))
    else g.ow l₁ v' a₁ (sr2lvgUnrank (range g.NO \ g.SO l₂) (g.MF + i - g.MF))) =
      sr2lvgEnc g.MO fun r => g.ow l₁ v' a₁ (sr2lvgUnrank (range g.NO \ g.SO l₂) r) :=
    sr2lkrl_enc_ext fun i hi => by simp
  rw [e1, e2, pow_add]
  ring

/-- **The crossing word of the receiver** as the RAM accumulates it from the donor's words. -/
theorem sr2lkrl_zOf_sum (hOK : g.OK) {l₂ v' a₁ : ℕ} (hl : l₂ < 2 ^ g.nK) :
    g.zOf (g.tag a₁) l₂ (g.sr2lkrlRecvRow (g.tag a₁) l₂ v' a₁) (g.recvPool (g.tag a₁) l₂ v' a₁) =
      (∑ s ∈ range g.NF, if s ∈ g.xF (g.tag a₁) l₂ ∧ g.fw (g.tag a₁) v' a₁ s = true then
          2 ^ sr2lvgRank (g.xF (g.tag a₁) l₂) s else 0) +
        2 ^ (g.xF (g.tag a₁) l₂).card * (∑ s ∈ range g.NO,
          if s ∈ g.xO (g.tag a₁) l₂ ∧ g.ow (g.tag a₁) v' a₁ s = true then
            2 ^ sr2lvgRank (g.xO (g.tag a₁) l₂) s else 0) := by
  obtain ⟨hSF, -, hSO, -⟩ := hOK (g.tag a₁)
  have hxF : g.xF (g.tag a₁) l₂ ⊆ range g.NF := fun s hs => hSF (Finset.mem_sdiff.1 hs).1
  have hxO : g.xO (g.tag a₁) l₂ ⊆ range g.NO := fun s hs => hSO (Finset.mem_sdiff.1 hs).1
  unfold zOf
  rw [sr2lvg_pack_ext (g := g.fw (g.tag a₁) v' a₁) fun s hs =>
      g.sr2lkrl_recv_fw hOK hl (Finset.mem_range.1 (hxF hs)),
    sr2lvg_pack_ext (g := g.ow (g.tag a₁) v' a₁) fun s hs =>
      g.sr2lkrl_recv_ow hOK hl (Finset.mem_range.1 (hxO hs)),
    sr2lkrl_pack_range hxF, sr2lkrl_pack_range hxO]

end Sr2lvgPar

/-! ## The edge list in RAM order -/

/-- The receivers of donor `(v', j)` in tag order (the inner loop of the edge writer). -/
def sr2lkrlRecvs {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (g : Sr2lvgPar) (v' : Fin numR)
    (j : Fin numJ) : List (Sr2lcEdge numR numJ nP) :=
  (List.range (2 ^ g.nK)).filterMap fun l₂ =>
    if l₂ = g.tag (π j).val ∨ 2 ^ g.nK ≤ l₂ then none else
      if h : g.sr2lkrlRecvRow (g.tag (π j).val) l₂ v'.val (π j).val < numR ∧
          g.recvPool (g.tag (π j).val) l₂ v'.val (π j).val < nP then
        some (v', j, ⟨_, h.1⟩, ⟨_, h.2⟩)
      else none

/-- **The edge list in RAM order**: donors `(v', j)` in lexicographic order, enabled donors only,
then their receivers in tag order. -/
def sr2lkrlEdgeList {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (g : Sr2lvgPar) : List (Sr2lcEdge numR numJ nP) :=
  (List.finRange numR).flatMap fun v' => (List.finRange numJ).flatMap fun j =>
    if (inst.L v' j).Nonempty then sr2lkrlRecvs π g v' j else []

theorem sr2lkrl_mem_recvs {numR numJ nP : ℕ} {π : Fin numJ → Fin nP} {g : Sr2lvgPar}
    {v' : Fin numR} {j : Fin numJ} {x : Sr2lcEdge numR numJ nP} :
    x ∈ sr2lkrlRecvs π g v' j ↔ x.1 = v' ∧ x.2.1 = j ∧ ∃ l₂ < 2 ^ g.nK, l₂ ≠ g.tag (π j).val ∧
      x.2.2.1.val = g.sr2lkrlRecvRow (g.tag (π j).val) l₂ v'.val (π j).val ∧
      x.2.2.2.val = g.recvPool (g.tag (π j).val) l₂ v'.val (π j).val := by
  unfold sr2lkrlRecvs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨l₂, hl, hx⟩
    split_ifs at hx with h1 h2
    cases hx
    exact ⟨rfl, rfl, l₂, List.mem_range.1 hl, fun h => h1 (Or.inl h), rfl, rfl⟩
  · rintro ⟨h1, h2, l₂, hl, hne, hv, ha⟩
    refine ⟨l₂, List.mem_range.2 hl, ?_⟩
    rw [if_neg (by omega), dif_pos ⟨hv ▸ x.2.2.1.2, ha ▸ x.2.2.2.2⟩]
    obtain ⟨x1, x2, x3, x4⟩ := x
    simp only at h1 h2 hv ha
    subst h1 h2
    exact congrArg some (Prod.ext rfl (Prod.ext rfl (Prod.ext (Fin.ext hv.symm)
      (Fin.ext ha.symm))))

theorem sr2lkrl_recvs_some {numR numJ nP : ℕ} {π : Fin numJ → Fin nP} {g : Sr2lvgPar}
    {v' : Fin numR} {j : Fin numJ} {l₂ : ℕ} {x : Sr2lcEdge numR numJ nP}
    (hx : (if l₂ = g.tag (π j).val ∨ 2 ^ g.nK ≤ l₂ then none else
      if h : g.sr2lkrlRecvRow (g.tag (π j).val) l₂ v'.val (π j).val < numR ∧
          g.recvPool (g.tag (π j).val) l₂ v'.val (π j).val < nP then
        some ((v', j, ⟨_, h.1⟩, ⟨_, h.2⟩) : Sr2lcEdge numR numJ nP)
      else none) = some x) :
    g.tag x.2.2.2.val = l₂ := by
  split_ifs at hx with h1 h2
  cases hx
  exact g.sr2lkrl_tag_recvPool (by omega)

/-- **The edge list is the edge set** of the dense visible frame, without repetitions. -/
theorem sr2lkrl_edgeList_ok {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (g : Sr2lvgPar) (hOK : g.OK) (ent : List IncFactor × ℕ) (t : ℕ) :
    (sr2lkrlEdgeList inst π g).Nodup ∧
      (sr2lkrlEdgeList inst π g).toFinset = sr2lcEdges inst π (sr2lvgFrame g ent t (numR := numR) π) := by
  constructor
  · unfold sr2lkrlEdgeList
    refine List.nodup_flatMap.2 ⟨fun v' _ => List.nodup_flatMap.2 ⟨fun j _ => ?_, ?_⟩, ?_⟩
    · split_ifs
      · unfold sr2lkrlRecvs
        refine List.nodup_range.filterMap fun l₂ l₂' x hx hx' => ?_
        rw [← sr2lkrl_recvs_some hx, ← sr2lkrl_recvs_some hx']
      · exact List.nodup_nil
    · refine (List.nodup_finRange numJ).pairwise_of_forall_ne fun j _ j' _ hjj => ?_
      intro x hx hx'
      simp only at hx hx'
      split_ifs at hx hx' <;> simp_all [sr2lkrl_mem_recvs]
    · refine (List.nodup_finRange numR).pairwise_of_forall_ne fun v' _ v'' _ hvv => ?_
      intro x hx hx'
      obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hx
      obtain ⟨j', -, hj'⟩ := List.mem_flatMap.1 hx'
      split_ifs at hj hj' <;> simp_all [sr2lkrl_mem_recvs]
  · ext x
    rw [List.mem_toFinset, sr2lkrl_edge_iff inst π g hOK ent t]
    unfold sr2lkrlEdgeList
    simp only [List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨v', j, hx⟩
      split_ifs at hx with hL
      · obtain ⟨rfl, rfl, l₂, hl, hne, hv, ha⟩ := sr2lkrl_mem_recvs.1 hx
        have ht : g.tag x.2.2.2.val = l₂ := by rw [ha]; exact g.sr2lkrl_tag_recvPool hl
        refine ⟨hL, fun h => hne (ht ▸ h.symm), ?_, ?_⟩ <;> rw [ht] <;> assumption
      · simp at hx
    · rintro ⟨hL, hne, ha, hv⟩
      refine ⟨x.1, x.2.1, ?_⟩
      rw [if_pos hL]
      exact sr2lkrl_mem_recvs.2 ⟨rfl, rfl, g.tag x.2.2.2.val, g.tag_lt _, fun h => hne h.symm,
        hv, ha⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: kind RAM library, a bit geometry in memory (`ModSr2LayKindRamLibPar`)

The agreed memory form (dense and projected visible RAMs) of a bit geometry `g : Sr2lvgPar`
with per-pair crossing counts `sigOf` (`nb` words per pair), at `PG`:
* `PG + 0 … 4 = nK, NF, FF, NO, FO`;
* `PG + 5 = SFT`, `PG + 6 = SOT`: 0/1 membership tables `SFT[l·NF + s] = [s ∈ SF l]`
  (`l < 2^nK`, `s < NF`), `SOT[l·NO + s] = [s ∈ SO l]`;
* `PG + 7 = RFT`, `PG + 8 = ROT`: ranks, `RFT[l·NF + s]` = the rank of `s` in `SF l` if
  `s ∈ SF l`, else in `range NF \ SF l` (`ROT` likewise);
* `PG + 9 = SIGT`: `SIGT[(l₁·2^nK + l₂)·nb + r] = (sigOf l₁ l₂)[r]`; `PG + 10 = nb`.

`Sr2lkrlParAt μ PG g sigOf nb` states this; `Sr2lkrlParLoc` adds that the tables lie in
`[PG, END)`.
-/

namespace APSPResearch.Modular.SharedRows

/-- The 0/1 membership word. -/
def sr2lkrlMem (S : Finset ℕ) (s : ℕ) : ℤ := if s ∈ S then 1 else 0

/-- The rank word: the rank in `S` if `s ∈ S`, else in `range n \ S`. -/
def sr2lkrlRk (S : Finset ℕ) (n s : ℕ) : ℤ :=
  if s ∈ S then (sr2lvgRank S s : ℤ) else (sr2lvgRank (Finset.range n \ S) s : ℤ)

/-- **A bit geometry in memory** at `PG` (see the module docstring). -/
def Sr2lkrlParAt (μ : ℕ → ℤ) (PG : ℕ) (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ) (nb : ℕ) :
    Prop :=
  ∃ SFT SOT RFT ROT SIGT : ℕ,
    μ PG = (g.nK : ℤ) ∧ μ (PG + 1) = (g.NF : ℤ) ∧ μ (PG + 2) = (g.FF : ℤ) ∧
    μ (PG + 3) = (g.NO : ℤ) ∧ μ (PG + 4) = (g.FO : ℤ) ∧ μ (PG + 5) = (SFT : ℤ) ∧
    μ (PG + 6) = (SOT : ℤ) ∧ μ (PG + 7) = (RFT : ℤ) ∧ μ (PG + 8) = (ROT : ℤ) ∧
    μ (PG + 9) = (SIGT : ℤ) ∧ μ (PG + 10) = (nb : ℤ) ∧
    (∀ l < 2 ^ g.nK, ∀ s < g.NF, μ (SFT + l * g.NF + s) = sr2lkrlMem (g.SF l) s ∧
      μ (RFT + l * g.NF + s) = sr2lkrlRk (g.SF l) g.NF s) ∧
    (∀ l < 2 ^ g.nK, ∀ s < g.NO, μ (SOT + l * g.NO + s) = sr2lkrlMem (g.SO l) s ∧
      μ (ROT + l * g.NO + s) = sr2lkrlRk (g.SO l) g.NO s) ∧
    (∀ l₁ < 2 ^ g.nK, ∀ l₂ < 2 ^ g.nK, (sigOf l₁ l₂).length = nb ∧
      ∀ r (hr : r < (sigOf l₁ l₂).length),
        μ (SIGT + (l₁ * 2 ^ g.nK + l₂) * nb + r) = ((sigOf l₁ l₂)[r] : ℤ))

/-- The geometry is stored inside `[PG, END)`. -/
def Sr2lkrlParLoc (μ : ℕ → ℤ) (PG END : ℕ) (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ)
    (nb : ℕ) : Prop :=
  ∀ μ'' : ℕ → ℤ, (∀ a, PG ≤ a → a < END → μ'' a = μ a) → Sr2lkrlParAt μ'' PG g sigOf nb

theorem Sr2lkrlParLoc.at {μ : ℕ → ℤ} {PG END : ℕ} {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ}
    {nb : ℕ} (h : Sr2lkrlParLoc μ PG END g sigOf nb) : Sr2lkrlParAt μ PG g sigOf nb :=
  h μ fun _ _ _ => rfl

/-- The stored geometry survives writes outside `[PG, END)`. -/
theorem Sr2lkrlParLoc.mono {μ μ' : ℕ → ℤ} {PG END : ℕ} {g : Sr2lvgPar}
    {sigOf : ℕ → ℕ → List ℕ} {nb : ℕ} (h : Sr2lkrlParLoc μ PG END g sigOf nb)
    (hk : ∀ a, PG ≤ a → a < END → μ' a = μ a) : Sr2lkrlParLoc μ' PG END g sigOf nb :=
  fun μ'' h'' => h μ'' fun a h1 h2 => by rw [h'' a h1 h2, hk a h1 h2]

/-- The donor's fixed word bit at slot `s`, as the RAM reads it from the tables and the bits of
`v'` and `a₁`: `s ∈ SF λ₁` reads source bit `RFT[λ₁][s]` of `a₁` (after the tag), otherwise
target bit `RFT[λ₁][s]` of `v'`. -/
theorem sr2lkrl_fw_tab (g : Sr2lvgPar) (l v a s : ℕ) :
    g.fw l v a s = if s ∈ g.SF l then a.testBit (g.nK + (sr2lkrlRk (g.SF l) g.NF s).toNat)
      else v.testBit (sr2lkrlRk (g.SF l) g.NF s).toNat := by
  unfold Sr2lvgPar.fw Sr2lvgPar.sbit sr2lkrlRk
  split_ifs <;> simp

/-- The donor's omitted word bit at slot `s` from the tables. -/
theorem sr2lkrl_ow_tab (g : Sr2lvgPar) (l v a s : ℕ) :
    g.ow l v a s = if s ∈ g.SO l then
        a.testBit (g.nK + (g.FF + (sr2lkrlRk (g.SO l) g.NO s).toNat))
      else v.testBit (g.MF + (sr2lkrlRk (g.SO l) g.NO s).toNat) := by
  unfold Sr2lvgPar.ow Sr2lvgPar.sbit sr2lkrlRk
  split_ifs <;> simp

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
# Shared-rows 2.8532298: kind RAM library, tuple indices of tag triples (`ModSr2LayKindRamLibTrips`)

The tuple index of an edge in the dense / projected visible labelling is
`g.trips.idxOf (λ₁, λ₂, z)` (`sr2lvlLab.etup`). The RAM computes it as an offset table entry plus
`z`: `sr2lkrl_trips_idxOf` gives `idxOf = sr2lkrlTripOff g λ₁ λ₂ + z` for a valid triple, with the
offset a prefix sum of the block lengths `2^{σ(λ₁,λ₂)}` (`0` on the diagonal) in `trips` order.
-/

namespace APSPResearch.Modular.SharedRows

open List

/-- **Index in a `flatMap` over `range`** of an element owned by block `i` only. -/
theorem sr2lkrl_idxOf_flatMap {α : Type*} [BEq α] [LawfulBEq α] (f : ℕ → List α) {n i : ℕ}
    (hi : i < n) {x : α} (hx : x ∈ f i) (hu : ∀ i' < n, i' ≠ i → x ∉ f i') :
    ((range n).flatMap f).idxOf x = ((range i).map fun i' => (f i').length).sum + (f i).idxOf x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = i + (m + 1) := ⟨n - i - 1, by omega⟩
  rw [range_add, flatMap_append, idxOf_append_of_notMem, length_flatMap, range_succ_eq_map,
    map_cons, flatMap_cons, Nat.add_zero, idxOf_append_of_mem hx]
  intro hm
  obtain ⟨i', hi', hx'⟩ := mem_flatMap.1 hm
  exact hu i' (by have := mem_range.1 hi'; omega) (by have := mem_range.1 hi'; omega) hx'

theorem sr2lkrl_idxOf_map_range {α : Type*} [BEq α] [LawfulBEq α] {h : ℕ → α}
    (hinj : Function.Injective h) {m z : ℕ} (hz : z < m) : ((range m).map h).idxOf (h z) = z := by
  have hnd : ((range m).map h).Nodup := (nodup_range).map hinj
  have hl : z < ((range m).map h).length := by simpa using hz
  have e : ((range m).map h)[z] = h z := by simp
  rw [← e]
  exact hnd.idxOf_getElem z hl

namespace Sr2lvgPar

variable (g : Sr2lvgPar)

/-- The block length of a tag pair in `trips`. -/
def sr2lkrlTripLen (l₁ l₂ : ℕ) : ℕ := if l₁ = l₂ then 0 else 2 ^ g.sigma l₁ l₂

/-- The offset of the block `(λ₁, λ₂)` in `trips`. -/
def sr2lkrlTripOff (l₁ l₂ : ℕ) : ℕ :=
  ((range l₁).map fun a => ((range (2 ^ g.nK)).map (g.sr2lkrlTripLen a)).sum).sum +
    ((range l₂).map (g.sr2lkrlTripLen l₁)).sum

/-- **The tuple index of a valid triple.** -/
theorem sr2lkrl_trips_idxOf {l₁ l₂ z : ℕ} (h₁ : l₁ < 2 ^ g.nK) (h₂ : l₂ < 2 ^ g.nK)
    (hne : l₁ ≠ l₂) (hz : z < 2 ^ g.sigma l₁ l₂) :
    g.trips.idxOf (l₁, l₂, z) = g.sr2lkrlTripOff l₁ l₂ + z := by
  set F2 : ℕ → ℕ → List (ℕ × ℕ × ℕ) := fun a b =>
    if a = b then [] else (range (2 ^ g.sigma a b)).map fun z => (a, b, z) with hF2
  have hlen2 : ∀ a b, (F2 a b).length = g.sr2lkrlTripLen a b := fun a b => by
    simp only [hF2, sr2lkrlTripLen]; split_ifs <;> simp
  have hmem2 : ∀ a b, (l₁, l₂, z) ∈ F2 a b → a = l₁ ∧ b = l₂ := fun a b h => by
    simp only [hF2] at h
    split_ifs at h
    · simp at h
    · obtain ⟨_, -, he⟩ := mem_map.1 h
      simp only [Prod.mk.injEq] at he
      exact ⟨he.1, he.2.1⟩
  have hin : (l₁, l₂, z) ∈ F2 l₁ l₂ := by
    simp only [hF2, if_neg hne]; exact mem_map.2 ⟨z, mem_range.2 hz, rfl⟩
  have htrips : g.trips = (range (2 ^ g.nK)).flatMap fun a => (range (2 ^ g.nK)).flatMap (F2 a) :=
    rfl
  rw [htrips, sr2lkrl_idxOf_flatMap _ h₁ (mem_flatMap.2 ⟨l₂, mem_range.2 h₂, hin⟩)
    (fun a _ ha hm => by
      obtain ⟨b, -, hb⟩ := mem_flatMap.1 hm
      exact ha (hmem2 a b hb).1),
    sr2lkrl_idxOf_flatMap _ h₂ hin (fun b _ hb hm => hb (hmem2 l₁ b hm).2)]
  have e3 : (F2 l₁ l₂).idxOf (l₁, l₂, z) = z := by
    simp only [hF2, if_neg hne]
    exact sr2lkrl_idxOf_map_range (h := fun z => (l₁, l₂, z))
      (fun x y hxy => by simpa using hxy) hz
  rw [e3, sr2lkrlTripOff]
  simp only [length_flatMap, hlen2, e3]
  rw [← add_assoc]

end Sr2lvgPar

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
# Shared-rows 2.8532298: kind RAM library, the bits of a word (`ModSr2LayKindRamLibEdgesBits`)

Prefix `sr2lkre`. Light has only `+ − ·`, so the edge writer reads the bits of a donor's row `v'`
and pool `a₁` from bit arrays. `sr2lkreBitsBody` (args `[x, W, POW, OUT]`, `POW[b] = 2^b` for
`b < W`, `x < 2^W`) writes `OUT[b] = [x.testBit b]` for `b < W`, from the top bit down
(`sr2lkreBits_meets`, time `sr2lkreBitsT W = 50 W + 10`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The 0/1 word of a bit. -/
def sr2lkreB (b : Bool) : ℤ := if b then 1 else 0

/-- Args `[x, W, POW, OUT]`; counter `4`, bit index `5`, the remainder `6`. -/
def sr2lkreBitsBody : Stmt :=
  .set 6 (v 0) ;;
  Stmt.for 4 (v 1)
    (.set 5 (v 1 -' v 4 -' k 1) ;;
     .ite (M (v 2 +' v 5) <' v 6 +' k 1)
       (.store (v 3 +' v 5) (k 1) ;; .set 6 (v 6 -' M (v 2 +' v 5)))
       (.store (v 3 +' v 5) (k 0))) ;;
  .set 0 (k 0)

/-- Time of `sr2lkreBitsBody`. -/
def sr2lkreBitsT (W : ℕ) : ℕ := 50 * W + 10

theorem sr2lkre_mod_succ (x b : ℕ) :
    x % 2 ^ (b + 1) = x % 2 ^ b + (if x.testBit b then 2 ^ b else 0) := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ b) with h | h <;> simp [h]

set_option maxHeartbeats 4000000 in
/-- **The bits of a word.** -/
theorem sr2lkreBits_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lkreBitsBody) {μ : ℕ → ℤ} {x W POW OUT : ℕ}
    (hx : x < 2 ^ W) (hpow : ∀ b < W, μ (POW + b) = ((2 ^ b : ℕ) : ℤ))
    (hdis : POW + W ≤ OUT ∨ OUT + W ≤ POW) (hsp : OUT + W ≤ lim.space)
    (hPsp : POW + W ≤ lim.space) (hw : ((2 ^ W : ℕ) : ℤ) + (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(x : ℤ), (W : ℤ), (POW : ℤ), (OUT : ℤ)] μ (sr2lkreBitsT W) fun r μ' =>
      r = 0 ∧ (∀ b < W, μ' (OUT + b) = sr2lkreB (x.testBit b)) ∧
        (∀ a, a < OUT ∨ OUT + W ≤ a → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lkreBitsBody sr2lkreBitsT
  have h2W : (1 : ℤ) ≤ ((2 ^ W : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have hxw : (x : ℤ) < ((2 ^ W : ℕ) : ℤ) := by exact_mod_cast hx
  have hpw : ∀ b ≤ W, ((2 ^ b : ℕ) : ℤ) ≤ ((2 ^ W : ℕ) : ℤ) := fun b hb => by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hb
  set L0 : List ℤ := [(x : ℤ), (W : ℤ), (POW : ℤ), (OUT : ℤ)] with hL0
  let I : ℕ → State → Prop := fun c σ => ∃ (z5 : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (L0 ++ [(c : ℤ), z5, ((x % 2 ^ (W - c) : ℕ) : ℤ)]), μ'⟩ ∧
      (∀ b < W, W - c ≤ b → μ' (OUT + b) = sr2lkreB (x.testBit b)) ∧
      (∀ a, a < OUT + (W - c) ∨ OUT + W ≤ a → μ' a = μ a)
  have hWw : (W : ℤ) ≤ lim.word := by
    have : W < 2 ^ W := Nat.lt_two_pow_self
    have : (W : ℤ) < ((2 ^ W : ℕ) : ℤ) := by exact_mod_cast this
    have : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
    omega
  have hsw0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  refine Ends.setToThen ((x : ℤ)) ?_ (by simp [frame, hL0])
    (by simp only [Expr.cost]; omega)
  refine Ends.next (W * 48 + 6)
    (Ends.forVar I W (fun _ => 40) ?start ?round ?done ?bound hWw (by simp [Expr.cost] <;> omega))
    (by simp only [Expr.cost]; omega)
  case start =>
    refine ⟨0, μ, ?_, fun b hb hb' => by omega, fun _ _ => rfl⟩
    simp only [State.mk.injEq, and_true, Nat.sub_zero, Nat.mod_eq_of_lt hx]
    rw [update_frame_setLocal]
    funext i
    simp only [hL0, setLocal, frame]
    rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp
  case bound =>
    rintro c σ hc - ⟨z5, μ', rfl, -⟩
    simp [hL0, frame]
  case done =>
    rintro σ - ⟨z5, μ', rfl, hb, hfr⟩
    refine Ends.setTo (0 : ℤ) ⟨rfl, fun b hb' => hb b hb' (by omega), fun a ha => hfr a
      (by omega)⟩ (by simp; omega) (by simp only [Expr.cost]; omega)
  case round =>
    rintro c σ hc - ⟨z5, μ', rfl, hbits, hfr⟩
    set b := W - c - 1 with hb
    have hWc : W - c = b + 1 := by omega
    have hpb := hpow b (by omega)
    have hpb' : μ' (POW + b) = ((2 ^ b : ℕ) : ℤ) := by
      rw [hfr _ (by omega)]; exact hpb
    have hrem := sr2lkre_mod_succ x b
    have hmlt : x % 2 ^ b < 2 ^ b := Nat.mod_lt _ (by positivity)
    have hb2 := hpw b (by omega)
    have hb2' := hpw (b + 1) (by omega)
    have hcur : ((x % 2 ^ (W - c) : ℕ) : ℤ) = ((x % 2 ^ b : ℕ) : ℤ) +
        (if x.testBit b then ((2 ^ b : ℕ) : ℤ) else 0) := by
      rw [hWc, hrem]; split_ifs <;> push_cast <;> ring
    have hmod_le : ((x % 2 ^ (W - c) : ℕ) : ℤ) ≤ ((2 ^ W : ℕ) : ℤ) := by
      have : x % 2 ^ (W - c) ≤ 2 ^ W := (Nat.mod_le _ _).trans hx.le
      exact_mod_cast this
    have hloc : ∀ i, (frame (L0 ++ [(c : ℤ), z5, ((x % 2 ^ (W - c) : ℕ) : ℤ)])) i =
        (L0 ++ [(c : ℤ), z5, ((x % 2 ^ (W - c) : ℕ) : ℤ)]).getD i 0 := fun _ => rfl
    have hbz : (b : ℤ) = (W : ℤ) - c - 1 := by omega
    have hPO : POW ≠ OUT := by omega
    have hPO2 : POW + b ≠ OUT + b := by omega
    have hPO3 : OUT + b ≠ POW + b := by omega
    have hWc1 : W - (c + 1) = b := by omega
    have hcl : (2 ^ b : ℕ) < (x % 2 ^ (W - c) : ℕ) + 1 ↔ x.testBit b = true := by
      rw [hWc, hrem]; split_ifs with h <;> simp [h] <;> omega
    generalize x % 2 ^ (W - c) = cu at hcur hmod_le hcl ⊢
    refine Ends.setToThen ((b : ℤ)) ?_ (by simp [frame, hL0, abs_le]; omega)
      (by simp only [Expr.cost]; omega)
    have hm0 : (0 : ℤ) ≤ ((x % 2 ^ b : ℕ) : ℤ) := Nat.cast_nonneg _
    have hsp' : OUT + b < lim.space := by omega
    refine Ends.iteLast (fun hc1 => ?_) (fun hc1 => ?_) (by light_side [frame, hL0, hpb'])
      (by simp only [Expr.cost, Cond.cost]; omega)
    · have hbit : x.testBit b = true := by
        simp [Cond.Holds, frame, hL0, hpb'] at hc1
        have : 2 ^ b ≤ cu := by exact_mod_cast hc1
        exact hcl.1 (by omega)
      rw [if_pos hbit] at hcur
      push_cast at hcur
      refine Ends.storeThen ?_ (by light_side [frame, hL0]) (by light_time)
      refine Ends.setLast ?_ (by
          simp [frame, hL0, Function.update_of_ne hPO2, hpb', abs_le, Limits.Addr]
          have h5 := hpb'
          push_cast at hb2 hmod_le h5
          omega) (by light_time)
      refine ⟨by simp [frame, hL0], (b : ℤ), Function.update μ' (OUT + b) 1, ?_, ?_, ?_⟩
      · have h5 := hpb'
        push_cast at h5
        have hm : ((OUT : ℤ) + (b : ℤ)).toNat = OUT + b := by omega
        simp only [State.mk.injEq]
        refine ⟨?_, by simp [frame, hL0, hm]⟩
        funext i
        rcases i with _ | _ | _ | _ | _ | _ | _ | i <;>
          simp [frame, hL0, setLocal, hWc1, Function.update_of_ne hPO2, h5]
        push_cast; omega
      · intro b' hb' hb''
        by_cases he : b' = b
        · subst he; simp [sr2lkreB, hbit]
        · rw [Function.update_of_ne (by omega)]; exact hbits b' hb' (by omega)
      · intro a ha
        rw [Function.update_of_ne (by omega)]; exact hfr a (by omega)
    · have hbit : x.testBit b = false := by
        simp [Cond.Holds, frame, hL0, hpb'] at hc1
        have : cu < 2 ^ b := by exact_mod_cast hc1
        cases h : x.testBit b
        · rfl
        · exact absurd (hcl.2 h) (by omega)
      rw [if_neg (by simp [hbit])] at hcur
      push_cast at hcur
      refine Ends.storeLast ?_ (by light_side [frame, hL0]) (by light_time)
      refine ⟨by simp [frame, hL0], (b : ℤ), Function.update μ' (OUT + b) 0, ?_, ?_, ?_⟩
      · have hm : ((OUT : ℤ) + (b : ℤ)).toNat = OUT + b := by omega
        simp only [State.mk.injEq]
        refine ⟨?_, by simp [frame, hL0, hm]⟩
        funext i
        rcases i with _ | _ | _ | _ | _ | _ | _ | i <;>
          simp [frame, hL0, setLocal, hWc1]
        push_cast; omega
      · intro b' hb' hb''
        by_cases he : b' = b
        · subst he; simp [sr2lkreB, hbit]
        · rw [Function.update_of_ne (by omega)]; exact hbits b' hb' (by omega)
      · intro a ha
        rw [Function.update_of_ne (by omega)]; exact hfr a (by omega)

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
# Shared-rows 2.8532298: kind RAM library, one slot pass of the receiver kernel
(`ModSr2LayKindRamLibEdgesPass`)

Prefix `sr2lkre`. The receiver of a donor at tag `λ₂` (ModSr2LayKindRamLibRecv) is accumulated
in one pass over the fixed slots `s < NF` and one over the omitted slots `s < NO`
(`sr2lkrl_recvPool_sum`, `sr2lkrl_recvRow_sum`, `sr2lkrl_zOf_sum`). `sr2lkrePassBody` is that
pass, branch-free (all tests are 0/1 words multiplied in):

args `[n, S1, S2, R1, R2, AB, VB, oA, oV, POW, OUT]`; for `s < n`:
* `m1 = S1[s]`, `m2 = S2[s]` (membership of `s` in the donor's / receiver's forbidden set),
* the donor's word bit `f s = m1 ? AB[oA + R1[s]] : VB[oV + R1[s]]`,
* `IN += m2·f·2^{R2[s]}`, `OUT' += (1 − m2)·f·2^{R2[s]}`, and for `x = m1 (1 − m2)`:
  `Z += x·f·2^{cnt}`, `cnt += x`.

It stores `IN, OUT', Z, cnt` at `OUT … OUT + 3` (`sr2lkrePass_meets`, time `sr2lkrePassT n`).
The sums are `sr2lkreSIn`, `sr2lkreSOut`, `sr2lkreSZ`, `sr2lkreCnt`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. The sums -/

section sums

variable (m1 m2 f : ℕ → Bool) (r2 : ℕ → ℕ)

/-- The crossing count below `j`. -/
def sr2lkreCnt (j : ℕ) : ℕ := ((range j).filter fun s => m1 s = true ∧ m2 s = false).card

/-- The receiver's in-set word. -/
def sr2lkreSIn (j : ℕ) : ℕ := ∑ s ∈ range j, if m2 s = true ∧ f s = true then 2 ^ r2 s else 0

/-- The receiver's out-of-set word. -/
def sr2lkreSOut (j : ℕ) : ℕ := ∑ s ∈ range j, if m2 s = false ∧ f s = true then 2 ^ r2 s else 0

/-- The crossing word. -/
def sr2lkreSZ (j : ℕ) : ℕ := ∑ s ∈ range j,
  if m1 s = true ∧ m2 s = false ∧ f s = true then 2 ^ sr2lkreCnt m1 m2 s else 0

theorem sr2lkreCnt_succ (j : ℕ) : sr2lkreCnt m1 m2 (j + 1) = sr2lkreCnt m1 m2 j +
    (if m1 j = true ∧ m2 j = false then 1 else 0) := by
  unfold sr2lkreCnt
  rw [Finset.range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (fun hm => by simp at hm)]
  · rfl

theorem sr2lkreCnt_le (j : ℕ) : sr2lkreCnt m1 m2 j ≤ j := by
  unfold sr2lkreCnt; exact (card_filter_le _ _).trans (by simp)

end sums

/-! ## 2. The procedure -/

/-- Args `[n, S1, S2, R1, R2, AB, VB, oA, oV, POW, OUT]`; counter `11`; `IN, OUT', Z, cnt` in
`12 … 15`; temporaries `16 … 19`. -/
def sr2lkrePassBody : Stmt :=
  .set 12 (k 0) ;; .set 13 (k 0) ;; .set 14 (k 0) ;; .set 15 (k 0) ;;
  Stmt.for 11 (v 0)
    (.set 16 (M (v 1 +' v 11)) ;;
     .set 17 (M (v 2 +' v 11)) ;;
     .set 19 (M (v 3 +' v 11)) ;;
     .set 18 (v 16 *' M (v 5 +' v 7 +' v 19) +' (k 1 -' v 16) *' M (v 6 +' v 8 +' v 19)) ;;
     .set 19 (M (v 9 +' M (v 4 +' v 11))) ;;
     .set 12 (v 12 +' v 17 *' v 18 *' v 19) ;;
     .set 13 (v 13 +' (k 1 -' v 17) *' v 18 *' v 19) ;;
     .set 16 (v 16 *' (k 1 -' v 17)) ;;
     .set 14 (v 14 +' v 16 *' v 18 *' M (v 9 +' v 15)) ;;
     .set 15 (v 15 +' v 16)) ;;
  .store (v 10) (v 12) ;; .store (v 10 +' k 1) (v 13) ;; .store (v 10 +' k 2) (v 14) ;;
  .store (v 10 +' k 3) (v 15) ;;
  .set 0 (k 0)

/-- Time of `sr2lkrePassBody`. -/
def sr2lkrePassT (n : ℕ) : ℕ := 120 * n + 60

/-- The inputs of one pass: tables, bit arrays, powers. `fa`/`fv` are the donor bits read from
`AB`/`VB`; the bit of slot `s` is `fa s` if `m1 s`, else `fv s`. -/
structure Sr2lkrePassIn (lim : Limits) (μ : ℕ → ℤ)
    (n S1 S2 R1 R2 AB VB oA oV POW OUT Wp : ℕ) (m1 m2 fa fv : ℕ → Bool) (r1 r2 : ℕ → ℕ) : Prop where
  s1 : ∀ s < n, μ (S1 + s) = sr2lkreB (m1 s)
  s2 : ∀ s < n, μ (S2 + s) = sr2lkreB (m2 s)
  rr1 : ∀ s < n, μ (R1 + s) = (r1 s : ℤ)
  rr2 : ∀ s < n, μ (R2 + s) = (r2 s : ℤ)
  ab : ∀ s < n, μ (AB + oA + r1 s) = sr2lkreB (fa s)
  vb : ∀ s < n, μ (VB + oV + r1 s) = sr2lkreB (fv s)
  pow : ∀ b < Wp, μ (POW + b) = ((2 ^ b : ℕ) : ℤ)
  r2lt : ∀ s < n, r2 s < Wp
  nle : n ≤ Wp
  sp1 : S1 + n ≤ lim.space
  sp2 : S2 + n ≤ lim.space
  spR1 : R1 + n ≤ lim.space
  spR2 : R2 + n ≤ lim.space
  spA : ∀ s < n, AB + oA + r1 s < lim.space
  spV : ∀ s < n, VB + oV + r1 s < lim.space
  spP : POW + Wp ≤ lim.space
  spO : OUT + 4 ≤ lim.space
  word : ((n + 1) * 2 ^ Wp : ℕ) + (lim.space : ℤ) ≤ lim.word

/-- The donor bit of slot `s`. -/
def sr2lkreF (m1 fa fv : ℕ → Bool) (s : ℕ) : Bool := if m1 s then fa s else fv s

private theorem sr2lkre_sum_le {j W : ℕ} (g : ℕ → ℕ) (h : ∀ s < j, g s ≤ 2 ^ W) :
    ∑ s ∈ range j, g s ≤ j * 2 ^ W :=
  (sum_le_sum fun s hs => h s (mem_range.1 hs)).trans
    (le_of_eq (by rw [sum_const, card_range, smul_eq_mul]))

private theorem sr2lkre_ite_le {c : Prop} [Decidable c] {x y : ℕ} (h : x ≤ y) :
    (if c then x else 0) ≤ y := by
  split_ifs
  · exact h
  · exact Nat.zero_le _

theorem sr2lkreSIn_le (m2 f : ℕ → Bool) (r2 : ℕ → ℕ) {Wp j : ℕ} (h : ∀ s < j, r2 s < Wp) :
    sr2lkreSIn m2 f r2 j ≤ j * 2 ^ Wp :=
  sr2lkre_sum_le _ fun s hs => sr2lkre_ite_le (Nat.pow_le_pow_right Nat.two_pos (h s hs).le)

theorem sr2lkreSOut_le (m2 f : ℕ → Bool) (r2 : ℕ → ℕ) {Wp j : ℕ} (h : ∀ s < j, r2 s < Wp) :
    sr2lkreSOut m2 f r2 j ≤ j * 2 ^ Wp :=
  sr2lkre_sum_le _ fun s hs => sr2lkre_ite_le (Nat.pow_le_pow_right Nat.two_pos (h s hs).le)

theorem sr2lkreSZ_le (m1 m2 f : ℕ → Bool) {Wp j : ℕ} (h : j ≤ Wp) :
    sr2lkreSZ m1 m2 f j ≤ j * 2 ^ Wp :=
  sr2lkre_sum_le _ fun s hs => sr2lkre_ite_le (Nat.pow_le_pow_right Nat.two_pos
    (Nat.le_trans (sr2lkreCnt_le m1 m2 s) (Nat.le_trans (Nat.le_of_lt hs) h)))

theorem sr2lkreSIn_succ (m2 f : ℕ → Bool) (r2 : ℕ → ℕ) (j : ℕ) :
    sr2lkreSIn m2 f r2 (j + 1) = sr2lkreSIn m2 f r2 j +
      (if m2 j = true ∧ f j = true then 2 ^ r2 j else 0) := by
  unfold sr2lkreSIn; rw [sum_range_succ]

theorem sr2lkreSOut_succ (m2 f : ℕ → Bool) (r2 : ℕ → ℕ) (j : ℕ) :
    sr2lkreSOut m2 f r2 (j + 1) = sr2lkreSOut m2 f r2 j +
      (if m2 j = false ∧ f j = true then 2 ^ r2 j else 0) := by
  unfold sr2lkreSOut; rw [sum_range_succ]

theorem sr2lkreSZ_succ (m1 m2 f : ℕ → Bool) (j : ℕ) :
    sr2lkreSZ m1 m2 f (j + 1) = sr2lkreSZ m1 m2 f j +
      (if m1 j = true ∧ m2 j = false ∧ f j = true then 2 ^ sr2lkreCnt m1 m2 j else 0) := by
  unfold sr2lkreSZ; rw [sum_range_succ]

theorem sr2lkre_toNat2 (a b : ℕ) : ((a : ℤ) + (b : ℤ)).toNat = a + b := Int.toNat_natCast (a + b)
theorem sr2lkre_toNat3 (a b c : ℕ) : ((a : ℤ) + (b : ℤ) + (c : ℤ)).toNat = a + b + c :=
  Int.toNat_natCast (a + b + c)

set_option hygiene false in
/-- One assignment of the pass body. -/
macro "sr2lkre_st" : tactic => `(tactic|
  (refine Ends.setThen ?_ ?_ ?_
   rotate_left
   · simp [frame, hL0, Function.update_apply, Limits.Addr, abs_le, sr2lkre_toNat2, sr2lkre_toNat3,
       e1, e2, e3, e4, e5, e6, e7, e8] <;> omega
   · light_time))

/-! ### Proof helpers for one round (proved once, generic over the bits) -/

private theorem sr2lkreB_bd (u : Bool) : 0 ≤ sr2lkreB u ∧ sr2lkreB u ≤ 1 := by cases u <;> decide

private theorem sr2lkre_m1 {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y ∧ y ≤ 1) : 0 ≤ x * y ∧ x * y ≤ x :=
  ⟨mul_nonneg hx hy.1, mul_le_of_le_one_right hx hy.2⟩

private theorem sr2lkre_m2 {x y : ℤ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y) : 0 ≤ x * y ∧ x * y ≤ y :=
  ⟨mul_nonneg hx.1 hy, mul_le_of_le_one_left hy hx.2⟩

private theorem sr2lkre_F (u1 uA uV : Bool) :
    sr2lkreB u1 * sr2lkreB uA + (1 - sr2lkreB u1) * sr2lkreB uV =
      sr2lkreB (if u1 then uA else uV) := by
  cases u1 <;> cases uA <;> cases uV <;> decide

private theorem sr2lkre_iteB {c : Prop} [Decidable c] {x : Bool} (h : c ↔ x = true) (p : ℕ) :
    (((if c then p else 0 : ℕ)) : ℤ) = sr2lkreB x * p := by
  cases x
  · rw [if_neg (fun hc => Bool.false_ne_true (h.1 hc))]; exact (zero_mul (p : ℤ)).symm
  · rw [if_pos (h.2 rfl)]; exact (one_mul (p : ℤ)).symm

private theorem sr2lkreB_and (u v : Bool) : sr2lkreB (u && v) = sr2lkreB u * sr2lkreB v := by
  cases u <;> cases v <;> decide

private theorem sr2lkreB_not (u : Bool) : sr2lkreB (!u) = 1 - sr2lkreB u := by
  cases u <;> decide

private theorem sr2lkre_iteIn (u v : Bool) (p : ℕ) :
    (((if u = true ∧ v = true then p else 0 : ℕ)) : ℤ) = sr2lkreB u * sr2lkreB v * p :=
  (sr2lkre_iteB (x := u && v) (Iff.of_eq (Bool.and_eq_true u v).symm) p).trans
    (congrArg (· * (p : ℤ)) (sr2lkreB_and u v))

private theorem sr2lkre_iteOut (u v : Bool) (p : ℕ) :
    (((if u = false ∧ v = true then p else 0 : ℕ)) : ℤ) = (1 - sr2lkreB u) * sr2lkreB v * p :=
  (sr2lkre_iteB (x := !u && v) (by cases u <;> cases v <;> decide) p).trans
    (congrArg (· * (p : ℤ)) ((sr2lkreB_and _ _).trans
      (congrArg (· * sr2lkreB v) (sr2lkreB_not u))))

private theorem sr2lkre_iteZ (u1 u2 v : Bool) (p : ℕ) :
    (((if u1 = true ∧ u2 = false ∧ v = true then p else 0 : ℕ)) : ℤ) =
      sr2lkreB u1 * (1 - sr2lkreB u2) * sr2lkreB v * p :=
  (sr2lkre_iteB (x := u1 && !u2 && v) (by
      simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc]) p).trans
    (congrArg (· * (p : ℤ)) ((sr2lkreB_and _ _).trans (congrArg (· * sr2lkreB v)
      ((sr2lkreB_and _ _).trans (congrArg (sr2lkreB u1 * ·) (sr2lkreB_not u2))))))

private theorem sr2lkre_iteC (u1 u2 : Bool) :
    (((if u1 = true ∧ u2 = false then 1 else 0 : ℕ)) : ℤ) = sr2lkreB u1 * (1 - sr2lkreB u2) := by
  cases u1 <;> cases u2 <;> decide

private theorem sr2lkre_wle {x B : ℕ} {s w : ℤ} (h : x ≤ B) (hw : (B : ℤ) + s ≤ w) (hs : 0 ≤ s) :
    (x : ℤ) ≤ w := by
  have : (x : ℤ) ≤ B := by exact_mod_cast h
  omega

private theorem sr2lkre_absN {x : ℕ} {w : ℤ} (h : (x : ℤ) ≤ w) : |(x : ℤ)| ≤ w := by
  rw [abs_of_nonneg (Int.natCast_nonneg x)]; exact h

private theorem sr2lkre_absI {x y w : ℤ} (h0 : 0 ≤ x) (h : x ≤ y) (hw : y ≤ w) : |x| ≤ w := by
  rw [abs_of_nonneg h0]; exact le_trans h hw

private theorem sr2lkre_castw {x y : ℕ} {w : ℤ} (h : x ≤ y) (hw : (y : ℤ) ≤ w) : (x : ℤ) ≤ w :=
  le_trans (Int.ofNat_le.2 h) hw

private theorem sr2lkre_gop {lim : Limits} {σ : State} {o : Op} {a c : Expr} {za zc z : ℤ}
    (ha : a.Gives lim σ za) (hc : c.Gives lim σ zc) (hz : o.eval za zc = z)
    (hw : |z| ≤ lim.word) : (Expr.op o a c).Gives lim σ z := by
  obtain ⟨hsa, hva⟩ := ha
  obtain ⟨hsc, hvc⟩ := hc
  refine ⟨⟨hsa, hsc, ?_⟩, ?_⟩ <;> simp only [Expr.val, hva, hvc, hz]
  exact hw

private theorem sr2lkre_gk {lim : Limits} {σ : State} {n : ℕ} (h : (n : ℤ) ≤ lim.word) :
    (Expr.const n).Gives lim σ n := ⟨h, rfl⟩

private theorem sr2lkre_leq {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 a b c q x11' a' b' c' q'
    w16 w17 w18 w19 : ℤ} (hj : x11 = x11') (ha : a = a') (hb : b = b') (hc : c = c') (hq : q = q') :
    [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, a, b, c, q, w16, w17, w18, w19] =
      [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11', a', b', c', q', w16, w17, w18, w19] := by
  subst hj ha hb hc hq; rfl

/-- **One round of the pass**, generic over the bits (`u1 = m1 j`, `u2 = m2 j`, `uF` the donor
bit) and the sums `a, b, c, q` before the round and `a', b', c', q'` after it. -/
private theorem sr2lkre_round {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {n S1 S2 R1 R2 AB VB oA oV POW OUT j a b c q a' b' c' q' r1 r2 : ℕ} {z16 z17 z18 z19 : ℤ}
    {u1 u2 uA uV uF : Bool}
    (e1 : μ (S1 + j) = sr2lkreB u1) (e2 : μ (S2 + j) = sr2lkreB u2)
    (e3 : μ (R1 + j) = (r1 : ℤ)) (e4 : μ (R2 + j) = (r2 : ℤ))
    (e5 : μ (AB + oA + r1) = sr2lkreB uA) (e6 : μ (VB + oV + r1) = sr2lkreB uV)
    (e7 : μ (POW + r2) = ((2 ^ r2 : ℕ) : ℤ)) (e8 : μ (POW + q) = ((2 ^ q : ℕ) : ℤ))
    (h1 : S1 + j < lim.space) (h2 : S2 + j < lim.space) (h3 : R1 + j < lim.space)
    (h4 : R2 + j < lim.space) (h5 : AB + oA + r1 < lim.space) (h6 : VB + oV + r1 < lim.space)
    (h7 : POW + r2 < lim.space) (h8 : POW + q < lim.space)
    (hw : (lim.space : ℤ) + 1 ≤ lim.word)
    (ha : (a : ℤ) + ((2 ^ r2 : ℕ) : ℤ) ≤ lim.word) (hb : (b : ℤ) + ((2 ^ r2 : ℕ) : ℤ) ≤ lim.word)
    (hc : (c : ℤ) + ((2 ^ q : ℕ) : ℤ) ≤ lim.word) (hq : (q : ℤ) + 1 ≤ lim.word)
    (hF : sr2lkreB u1 * sr2lkreB uA + (1 - sr2lkreB u1) * sr2lkreB uV = sr2lkreB uF)
    (ha' : (a' : ℤ) = a + sr2lkreB u2 * sr2lkreB uF * ((2 ^ r2 : ℕ) : ℤ))
    (hb' : (b' : ℤ) = b + (1 - sr2lkreB u2) * sr2lkreB uF * ((2 ^ r2 : ℕ) : ℤ))
    (hc' : (c' : ℤ) = c + sr2lkreB u1 * (1 - sr2lkreB u2) * sr2lkreB uF * ((2 ^ q : ℕ) : ℤ))
    (hq' : (q' : ℤ) = q + sr2lkreB u1 * (1 - sr2lkreB u2)) :
    Ends lim P d
      (.set 16 (M (v 1 +' v 11)) ;;
       .set 17 (M (v 2 +' v 11)) ;;
       .set 19 (M (v 3 +' v 11)) ;;
       .set 18 (v 16 *' M (v 5 +' v 7 +' v 19) +' (k 1 -' v 16) *' M (v 6 +' v 8 +' v 19)) ;;
       .set 19 (M (v 9 +' M (v 4 +' v 11))) ;;
       .set 12 (v 12 +' v 17 *' v 18 *' v 19) ;;
       .set 13 (v 13 +' (k 1 -' v 17) *' v 18 *' v 19) ;;
       .set 16 (v 16 *' (k 1 -' v 17)) ;;
       .set 14 (v 14 +' v 16 *' v 18 *' M (v 9 +' v 15)) ;;
       .set 15 (v 15 +' v 16))
      ⟨frame [(n : ℤ), (S1 : ℤ), (S2 : ℤ), (R1 : ℤ), (R2 : ℤ), (AB : ℤ), (VB : ℤ), (oA : ℤ),
        (oV : ℤ), (POW : ℤ), (OUT : ℤ), (j : ℤ), (a : ℤ), (b : ℤ), (c : ℤ), (q : ℤ),
        z16, z17, z18, z19], μ⟩ 100
      fun σ' => σ'.loc 11 = j ∧ ∃ w : ℤ × ℤ × ℤ × ℤ,
        { σ' with loc := Function.update σ'.loc 11 ((j : ℤ) + 1) } =
          ⟨frame [(n : ℤ), (S1 : ℤ), (S2 : ℤ), (R1 : ℤ), (R2 : ℤ), (AB : ℤ), (VB : ℤ), (oA : ℤ),
            (oV : ℤ), (POW : ℤ), (OUT : ℤ), ((j + 1 : ℕ) : ℤ), (a' : ℤ), (b' : ℤ), (c' : ℤ),
            (q' : ℤ), w.1, w.2.1, w.2.2.1, w.2.2.2], μ⟩ := by
  have b1 := sr2lkreB_bd u1
  have b2 := sr2lkreB_bd u2
  have bF := sr2lkreB_bd uF
  have hP2 : (0 : ℤ) ≤ ((2 ^ r2 : ℕ) : ℤ) := Int.natCast_nonneg _
  have hPC : (0 : ℤ) ≤ ((2 ^ q : ℕ) : ℤ) := Int.natCast_nonneg _
  have hsw : (lim.space : ℤ) ≤ lim.word := le_trans (Int.le_add_one le_rfl) hw
  have h1w : (1 : ℤ) ≤ lim.word := le_trans (Int.le_add_of_nonneg_left (Int.natCast_nonneg _)) hw
  have hP2w : ((2 ^ r2 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (Int.le_add_of_nonneg_left (Int.natCast_nonneg a)) ha
  have hPCw : ((2 ^ q : ℕ) : ℤ) ≤ lim.word :=
    le_trans (Int.le_add_of_nonneg_left (Int.natCast_nonneg c)) hc
  have n1 : 0 ≤ 1 - sr2lkreB u1 ∧ 1 - sr2lkreB u1 ≤ 1 := ⟨sub_nonneg.2 b1.2, sub_le_self 1 b1.1⟩
  have n2 : 0 ≤ 1 - sr2lkreB u2 ∧ 1 - sr2lkreB u2 ≤ 1 := ⟨sub_nonneg.2 b2.2, sub_le_self 1 b2.1⟩
  have p1 := sr2lkre_m1 b1.1 (sr2lkreB_bd uA)
  have p2 := sr2lkre_m1 n1.1 (sr2lkreB_bd uV)
  have p3 := sr2lkre_m1 b2.1 bF
  have p4 := sr2lkre_m2 (x := sr2lkreB u2 * sr2lkreB uF) ⟨p3.1, le_trans p3.2 b2.2⟩ hP2
  have p5 := sr2lkre_m1 n2.1 bF
  have p6 := sr2lkre_m2 (x := (1 - sr2lkreB u2) * sr2lkreB uF) ⟨p5.1, le_trans p5.2 n2.2⟩ hP2
  have p7 := sr2lkre_m1 (x := sr2lkreB u1) (y := 1 - sr2lkreB u2) b1.1 n2
  have p8 := sr2lkre_m1 (x := sr2lkreB u1 * (1 - sr2lkreB u2)) (y := sr2lkreB uF) p7.1 bF
  have p9 := sr2lkre_m2 (x := sr2lkreB u1 * (1 - sr2lkreB u2) * sr2lkreB uF)
    (y := ((2 ^ q : ℕ) : ℤ)) ⟨p8.1, le_trans p8.2 (le_trans p7.2 b1.2)⟩ hPC
  ram_light_begin
  ram_apply RamLib.Ends.listSet (sr2lkreB u1)
  on_goal 1 => exact (RamLib.gives_load (sr2lkre_gop (RamLib.gives_var (z := (S1 : ℤ)) rfl)
    (RamLib.gives_var (z := (j : ℤ)) rfl) (Nat.cast_add S1 j).symm
    (sr2lkre_absN (sr2lkre_castw h1.le hsw))) h1 e1)
  ram_apply RamLib.Ends.listSet (sr2lkreB u2)
  on_goal 1 => exact (RamLib.gives_load (sr2lkre_gop (RamLib.gives_var (z := (S2 : ℤ)) rfl)
    (RamLib.gives_var (z := (j : ℤ)) rfl) (Nat.cast_add S2 j).symm
    (sr2lkre_absN (sr2lkre_castw h2.le hsw))) h2 e2)
  ram_apply RamLib.Ends.listSet ((r1 : ℤ))
  on_goal 1 => exact (RamLib.gives_load (sr2lkre_gop (RamLib.gives_var (z := (R1 : ℤ)) rfl)
    (RamLib.gives_var (z := (j : ℤ)) rfl) (Nat.cast_add R1 j).symm
    (sr2lkre_absN (sr2lkre_castw h3.le hsw))) h3 e3)
  ram_apply RamLib.Ends.listSet (sr2lkreB uF)
  on_goal 1 => exact (sr2lkre_gop (z := sr2lkreB uF) (sr2lkre_gop (z := sr2lkreB u1 * sr2lkreB uA) (RamLib.gives_var (z := sr2lkreB u1) rfl)
      (RamLib.gives_load (sr2lkre_gop
        (sr2lkre_gop (RamLib.gives_var (z := (AB : ℤ)) rfl) (RamLib.gives_var (z := (oA : ℤ)) rfl)
          (Nat.cast_add AB oA).symm
          (sr2lkre_absN (sr2lkre_castw (Nat.le_trans (Nat.le_add_right _ r1) h5.le) hsw)))
        (RamLib.gives_var (z := (r1 : ℤ)) rfl) (Nat.cast_add (AB + oA) r1).symm
        (sr2lkre_absN (sr2lkre_castw h5.le hsw))) h5 e5)
      rfl (sr2lkre_absI p1.1 (le_trans p1.2 b1.2) h1w))
    (sr2lkre_gop (z := (1 - sr2lkreB u1) * sr2lkreB uV)
      (sr2lkre_gop (z := 1 - sr2lkreB u1) (sr2lkre_gk (n := 1) h1w) (RamLib.gives_var (z := sr2lkreB u1) rfl) rfl
        (sr2lkre_absI n1.1 n1.2 h1w))
      (RamLib.gives_load (sr2lkre_gop
        (sr2lkre_gop (RamLib.gives_var (z := (VB : ℤ)) rfl) (RamLib.gives_var (z := (oV : ℤ)) rfl)
          (Nat.cast_add VB oV).symm
          (sr2lkre_absN (sr2lkre_castw (Nat.le_trans (Nat.le_add_right _ r1) h6.le) hsw)))
        (RamLib.gives_var (z := (r1 : ℤ)) rfl) (Nat.cast_add (VB + oV) r1).symm
        (sr2lkre_absN (sr2lkre_castw h6.le hsw))) h6 e6)
      rfl (sr2lkre_absI p2.1 (le_trans p2.2 n1.2) h1w))
    hF (sr2lkre_absI bF.1 bF.2 h1w))
  ram_apply RamLib.Ends.listSet ((2 ^ r2 : ℕ) : ℤ)
  on_goal 1 => exact (RamLib.gives_load (sr2lkre_gop (RamLib.gives_var (z := (POW : ℤ)) rfl)
    (RamLib.gives_load (sr2lkre_gop (RamLib.gives_var (z := (R2 : ℤ)) rfl)
      (RamLib.gives_var (z := (j : ℤ)) rfl) (Nat.cast_add R2 j).symm
      (sr2lkre_absN (sr2lkre_castw h4.le hsw))) h4 e4)
    (Nat.cast_add POW r2).symm (sr2lkre_absN (sr2lkre_castw h7.le hsw))) h7 e7)
  ram_apply RamLib.Ends.listSet ((a : ℤ) + sr2lkreB u2 * sr2lkreB uF * ((2 ^ r2 : ℕ) : ℤ))
  on_goal 1 => exact (sr2lkre_gop (z := (a : ℤ) + sr2lkreB u2 * sr2lkreB uF * ((2 ^ r2 : ℕ) : ℤ)) (RamLib.gives_var (z := (a : ℤ)) rfl)
    (sr2lkre_gop (z := sr2lkreB u2 * sr2lkreB uF * ((2 ^ r2 : ℕ) : ℤ)) (sr2lkre_gop (z := sr2lkreB u2 * sr2lkreB uF) (RamLib.gives_var (z := sr2lkreB u2) rfl)
        (RamLib.gives_var (z := sr2lkreB uF) rfl) rfl (sr2lkre_absI p3.1 (le_trans p3.2 b2.2) h1w))
      (RamLib.gives_var (z := ((2 ^ r2 : ℕ) : ℤ)) rfl) rfl (sr2lkre_absI p4.1 p4.2 hP2w))
    rfl (sr2lkre_absI (add_nonneg (Int.natCast_nonneg a) p4.1) (add_le_add le_rfl p4.2) ha))
  ram_apply RamLib.Ends.listSet ((b : ℤ) + (1 - sr2lkreB u2) * sr2lkreB uF * ((2 ^ r2 : ℕ) : ℤ))
  on_goal 1 => exact (sr2lkre_gop (z := (b : ℤ) + (1 - sr2lkreB u2) * sr2lkreB uF * ((2 ^ r2 : ℕ) : ℤ)) (RamLib.gives_var (z := (b : ℤ)) rfl)
    (sr2lkre_gop (z := (1 - sr2lkreB u2) * sr2lkreB uF * ((2 ^ r2 : ℕ) : ℤ)) (sr2lkre_gop (z := (1 - sr2lkreB u2) * sr2lkreB uF)
        (sr2lkre_gop (z := 1 - sr2lkreB u2) (sr2lkre_gk (n := 1) h1w) (RamLib.gives_var (z := sr2lkreB u2) rfl) rfl
          (sr2lkre_absI n2.1 n2.2 h1w))
        (RamLib.gives_var (z := sr2lkreB uF) rfl) rfl (sr2lkre_absI p5.1 (le_trans p5.2 n2.2) h1w))
      (RamLib.gives_var (z := ((2 ^ r2 : ℕ) : ℤ)) rfl) rfl (sr2lkre_absI p6.1 p6.2 hP2w))
    rfl (sr2lkre_absI (add_nonneg (Int.natCast_nonneg b) p6.1) (add_le_add le_rfl p6.2) hb))
  ram_apply RamLib.Ends.listSet (sr2lkreB u1 * (1 - sr2lkreB u2))
  on_goal 1 => exact (sr2lkre_gop (z := sr2lkreB u1 * (1 - sr2lkreB u2)) (RamLib.gives_var (z := sr2lkreB u1) rfl)
    (sr2lkre_gop (z := 1 - sr2lkreB u2) (sr2lkre_gk (n := 1) h1w) (RamLib.gives_var (z := sr2lkreB u2) rfl) rfl
      (sr2lkre_absI n2.1 n2.2 h1w))
    rfl (sr2lkre_absI p7.1 (le_trans p7.2 b1.2) h1w))
  ram_apply RamLib.Ends.listSet
    ((c : ℤ) + sr2lkreB u1 * (1 - sr2lkreB u2) * sr2lkreB uF * ((2 ^ q : ℕ) : ℤ))
  on_goal 1 => exact (sr2lkre_gop (z := (c : ℤ) + sr2lkreB u1 * (1 - sr2lkreB u2) * sr2lkreB uF * ((2 ^ q : ℕ) : ℤ)) (RamLib.gives_var (z := (c : ℤ)) rfl)
    (sr2lkre_gop (z := sr2lkreB u1 * (1 - sr2lkreB u2) * sr2lkreB uF * ((2 ^ q : ℕ) : ℤ)) (sr2lkre_gop (z := sr2lkreB u1 * (1 - sr2lkreB u2) * sr2lkreB uF) (RamLib.gives_var (z := sr2lkreB u1 * (1 - sr2lkreB u2)) rfl)
        (RamLib.gives_var (z := sr2lkreB uF) rfl) rfl
        (sr2lkre_absI p8.1 (le_trans p8.2 (le_trans p7.2 b1.2)) h1w))
      (RamLib.gives_load (sr2lkre_gop (RamLib.gives_var (z := (POW : ℤ)) rfl)
        (RamLib.gives_var (z := (q : ℤ)) rfl) (Nat.cast_add POW q).symm
        (sr2lkre_absN (sr2lkre_castw h8.le hsw))) h8 e8)
      rfl (sr2lkre_absI p9.1 p9.2 hPCw))
    rfl (sr2lkre_absI (add_nonneg (Int.natCast_nonneg c) p9.1) (add_le_add le_rfl p9.2) hc))
  ram_apply RamLib.Ends.listSetLast ((q : ℤ) + sr2lkreB u1 * (1 - sr2lkreB u2))
  on_goal 1 => exact (sr2lkre_gop (z := (q : ℤ) + sr2lkreB u1 * (1 - sr2lkreB u2)) (RamLib.gives_var (z := (q : ℤ)) rfl)
    (RamLib.gives_var (z := sr2lkreB u1 * (1 - sr2lkreB u2)) rfl) rfl
    (sr2lkre_absI (add_nonneg (Int.natCast_nonneg q) p7.1)
      (add_le_add le_rfl (le_trans p7.2 b1.2)) hq))
  on_goal 1 => exact ⟨rfl, (sr2lkreB u1 * (1 - sr2lkreB u2), sr2lkreB u2, sr2lkreB uF,
    ((2 ^ r2 : ℕ) : ℤ)), (congrArg (fun l => (⟨l, μ⟩ : State)) (update_frame_setLocal _ _ _)).trans
    (congrArg (fun l => (⟨frame l, μ⟩ : State))
      (sr2lkre_leq (Nat.cast_succ j).symm ha'.symm hb'.symm hc'.symm hq'.symm))⟩
  decide

private theorem sr2lkre_bnd {x y j n W : ℕ} (hx : x ≤ j * 2 ^ W) (hy : y ≤ 2 ^ W) (hj : j < n) :
    x + y ≤ (n + 1) * 2 ^ W :=
  calc x + y ≤ j * 2 ^ W + 2 ^ W := Nat.add_le_add hx hy
    _ = (j + 1) * 2 ^ W := (Nat.succ_mul _ _).symm
    _ ≤ (n + 1) * 2 ^ W := Nat.mul_le_mul_right _ (by omega)

/-- The four stores and the return of the pass, generic over the values. -/
private theorem sr2lkre_done {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {n S1 S2 R1 R2 AB VB oA oV POW OUT j : ℕ} {A B C D z16 z17 z18 z19 : ℤ}
    (hsp : OUT + 4 ≤ lim.space) (hw : (lim.space : ℤ) + 1 ≤ lim.word) :
    Ends lim P d
      (.store (v 10) (v 12) ;; .store (v 10 +' k 1) (v 13) ;; .store (v 10 +' k 2) (v 14) ;;
        .store (v 10 +' k 3) (v 15) ;; .set 0 (k 0))
      ⟨frame [(n : ℤ), (S1 : ℤ), (S2 : ℤ), (R1 : ℤ), (R2 : ℤ), (AB : ℤ), (VB : ℤ), (oA : ℤ),
        (oV : ℤ), (POW : ℤ), (OUT : ℤ), (j : ℤ), A, B, C, D, z16, z17, z18, z19], μ⟩ 20
      fun σ' => σ'.loc 0 = 0 ∧ σ'.mem OUT = A ∧ σ'.mem (OUT + 1) = B ∧ σ'.mem (OUT + 2) = C ∧
        σ'.mem (OUT + 3) = D ∧ ∀ a, a < OUT ∨ OUT + 4 ≤ a → σ'.mem a = μ a := by
  have hsw : (lim.space : ℤ) ≤ lim.word := le_trans (Int.le_add_one le_rfl) hw
  have h1w : ((1 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (Int.le_add_of_nonneg_left (Int.natCast_nonneg _)) hw
  have h2w : ((2 : ℕ) : ℤ) ≤ lim.word := le_trans (Int.ofNat_le.2 (by decide)) (le_trans
    (Int.ofNat_le.2 (Nat.le_trans (Nat.le_add_left 4 OUT) hsp)) hsw)
  have h3w : ((3 : ℕ) : ℤ) ≤ lim.word := le_trans (Int.ofNat_le.2 (by decide)) (le_trans
    (Int.ofNat_le.2 (Nat.le_trans (Nat.le_add_left 4 OUT) hsp)) hsw)
  ram_light_begin
  ram_apply RamLib.Ends.listStore OUT A
  on_goal 1 => exact ⟨⟨trivial, rfl⟩, ⟨trivial, rfl⟩,
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hsp⟩
  ram_apply RamLib.Ends.listStore (OUT + 1) B
  on_goal 1 => exact ⟨sr2lkre_gop (RamLib.gives_var (z := (OUT : ℤ)) rfl) (sr2lkre_gk h1w)
      (Nat.cast_add OUT 1).symm (sr2lkre_absN (sr2lkre_castw
        (Nat.le_trans (Nat.add_le_add_left (by decide) OUT) hsp) hsw)),
    ⟨trivial, rfl⟩, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) OUT) hsp⟩
  ram_apply RamLib.Ends.listStore (OUT + 2) C
  on_goal 1 => exact ⟨sr2lkre_gop (RamLib.gives_var (z := (OUT : ℤ)) rfl) (sr2lkre_gk h2w)
      (Nat.cast_add OUT 2).symm (sr2lkre_absN (sr2lkre_castw
        (Nat.le_trans (Nat.add_le_add_left (by decide) OUT) hsp) hsw)),
    ⟨trivial, rfl⟩, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) OUT) hsp⟩
  ram_apply RamLib.Ends.listStore (OUT + 3) D
  on_goal 1 => exact ⟨sr2lkre_gop (RamLib.gives_var (z := (OUT : ℤ)) rfl) (sr2lkre_gk h3w)
      (Nat.cast_add OUT 3).symm (sr2lkre_absN (sr2lkre_castw
        (Nat.le_trans (Nat.add_le_add_left (by decide) OUT) hsp) hsw)),
    ⟨trivial, rfl⟩, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) OUT) hsp⟩
  ram_apply RamLib.Ends.listSetLast (0 : ℤ)
  on_goal 1 => exact sr2lkre_gk (n := 0) (le_trans (Int.natCast_nonneg _) hsw)
  on_goal 1 =>
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Function.update_of_ne (RamLib.base_ne_off (by decide)) _ _).trans
        ((Function.update_of_ne (RamLib.base_ne_off (by decide)) _ _).trans
        ((Function.update_of_ne (RamLib.base_ne_off (by decide)) _ _).trans
        (Function.update_self _ _ _)))
    · exact (Function.update_of_ne (RamLib.off_ne (by decide)) _ _).trans
        ((Function.update_of_ne (RamLib.off_ne (by decide)) _ _).trans
        (Function.update_self _ _ _))
    · exact (Function.update_of_ne (RamLib.off_ne (by decide)) _ _).trans
        (Function.update_self _ _ _)
    · exact Function.update_self _ _ _
    · intro a ha
      exact (Function.update_of_ne (RamLib.ne_off_of_out ha (by decide : 3 < 4)) _ _).trans
        ((Function.update_of_ne (RamLib.ne_off_of_out ha (by decide : 2 < 4)) _ _).trans
        ((Function.update_of_ne (RamLib.ne_off_of_out ha (by decide : 1 < 4)) _ _).trans
        (Function.update_of_ne (RamLib.ne_off_of_out (i := 0) ha (by decide)) _ _)))
  decide

/-- The loop invariant at the start of the pass. -/
private theorem sr2lkre_start {μ : ℕ → ℤ} {n S1 S2 R1 R2 AB VB oA oV POW OUT a b c q : ℕ}
    (ha : a = 0) (hb : b = 0) (hc : c = 0) (hq : q = 0) :
    ∃ z : ℤ × ℤ × ℤ × ℤ, ({ loc := Function.update (frame (setLocal (setLocal (setLocal
      (setLocal [(n : ℤ), (S1 : ℤ), (S2 : ℤ), (R1 : ℤ), (R2 : ℤ), (AB : ℤ), (VB : ℤ), (oA : ℤ),
        (oV : ℤ), (POW : ℤ), (OUT : ℤ)] 12 0) 13 0) 14 0) 15 0)) 11 0, mem := μ } : State) =
      ⟨frame [(n : ℤ), (S1 : ℤ), (S2 : ℤ), (R1 : ℤ), (R2 : ℤ), (AB : ℤ), (VB : ℤ), (oA : ℤ),
        (oV : ℤ), (POW : ℤ), (OUT : ℤ), ((0 : ℕ) : ℤ), (a : ℤ), (b : ℤ), (c : ℤ),
        (q : ℤ), z.1, z.2.1, z.2.2.1, z.2.2.2], μ⟩ := by
  subst ha hb hc hq
  exact ⟨(0, 0, 0, 0), congrArg (fun l => (⟨l, μ⟩ : State))
    ((update_frame_setLocal _ 11 0).trans (frame_append_zeros _ 4).symm)⟩

/-- **One slot pass.** -/
theorem sr2lkrePass_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lkrePassBody) {μ : ℕ → ℤ}
    {n S1 S2 R1 R2 AB VB oA oV POW OUT Wp : ℕ} {m1 m2 fa fv : ℕ → Bool} {r1 r2 : ℕ → ℕ}
    (H : Sr2lkrePassIn lim μ n S1 S2 R1 R2 AB VB oA oV POW OUT Wp m1 m2 fa fv r1 r2) :
    Meets lim P p d [(n : ℤ), (S1 : ℤ), (S2 : ℤ), (R1 : ℤ), (R2 : ℤ), (AB : ℤ), (VB : ℤ),
        (oA : ℤ), (oV : ℤ), (POW : ℤ), (OUT : ℤ)] μ (sr2lkrePassT n) fun r μ' =>
      r = 0 ∧
      μ' OUT = (sr2lkreSIn m2 (sr2lkreF m1 fa fv) r2 n : ℤ) ∧
      μ' (OUT + 1) = (sr2lkreSOut m2 (sr2lkreF m1 fa fv) r2 n : ℤ) ∧
      μ' (OUT + 2) = (sr2lkreSZ m1 m2 (sr2lkreF m1 fa fv) n : ℤ) ∧
      μ' (OUT + 3) = (sr2lkreCnt m1 m2 n : ℤ) ∧
      ∀ a, a < OUT ∨ OUT + 4 ≤ a → μ' a = μ a := by
  refine Meets.of_body hp ?_
  obtain ⟨hs1, hs2, hr1, hr2, hab, hvb, hpow, hr2lt, hnle, hsp1, hsp2, hspR1, hspR2, hspA, hspV,
    hspP, hspO, hword⟩ := H
  set f := sr2lkreF m1 fa fv with hf
  have hs0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hn1 : n + 1 ≤ (n + 1) * 2 ^ Wp := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos Wp)
  have hw1 : (lim.space : ℤ) + 1 ≤ lim.word := le_trans (by
    rw [Int.add_comm]; exact Int.add_le_add_right (Int.ofNat_le.2 (Nat.le_trans
      (Nat.succ_le_succ (Nat.zero_le n)) hn1)) _) hword
  have hnw : (n : ℤ) ≤ lim.word := sr2lkre_wle (Nat.le_trans (Nat.le_succ n) hn1) hword hs0
  have h0w : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg n) hnw
  let st : ℕ → ℤ × ℤ × ℤ × ℤ → State := fun j z =>
    ⟨frame [(n : ℤ), (S1 : ℤ), (S2 : ℤ), (R1 : ℤ), (R2 : ℤ), (AB : ℤ), (VB : ℤ),
      (oA : ℤ), (oV : ℤ), (POW : ℤ), (OUT : ℤ), (j : ℤ), (sr2lkreSIn m2 f r2 j : ℤ),
      (sr2lkreSOut m2 f r2 j : ℤ), (sr2lkreSZ m1 m2 f j : ℤ), (sr2lkreCnt m1 m2 j : ℤ),
      z.1, z.2.1, z.2.2.1, z.2.2.2], μ⟩
  let I : ℕ → State → Prop := fun j σ => ∃ z, σ = st j z
  ram_light_begin
  ram_apply RamLib.Ends.listSet (0 : ℤ)
  on_goal 1 => exact sr2lkre_gk (n := 0) h0w
  ram_apply RamLib.Ends.listSet (0 : ℤ)
  on_goal 1 => exact sr2lkre_gk (n := 0) h0w
  ram_apply RamLib.Ends.listSet (0 : ℤ)
  on_goal 1 => exact sr2lkre_gk (n := 0) h0w
  ram_apply RamLib.Ends.listSet (0 : ℤ)
  on_goal 1 => exact sr2lkre_gk (n := 0) h0w
  ram_apply RamLib.Ends.listPiece (T₁ := n * 108 + 6) (R := fun σ => σ.loc 11 = n ∧ I n σ)
  on_goal 1 =>
    refine Ends.forVar I n (fun _ => 100) ?_ ?_ (fun σ h1 h2 => ⟨h1, h2⟩) ?_ hnw ?_
    · refine sr2lkre_start ?_ ?_ ?_ rfl
      · exact sum_range_zero _
      · exact sum_range_zero _
      · exact sum_range_zero _
    · rintro j σ hj - ⟨z, rfl⟩
      have hrl := hr2lt j hj
      have hcj := sr2lkreCnt_le m1 m2 j
      have hcW : sr2lkreCnt m1 m2 j < Wp := Nat.lt_of_le_of_lt hcj (Nat.lt_of_lt_of_le hj hnle)
      have hpr : 2 ^ r2 j ≤ 2 ^ Wp := Nat.pow_le_pow_right (by norm_num) hrl.le
      have hpc : 2 ^ sr2lkreCnt m1 m2 j ≤ 2 ^ Wp := Nat.pow_le_pow_right (by norm_num) hcW.le
      have hr2j : ∀ s < j, r2 s < Wp := fun s hs => hr2lt s (Nat.lt_trans hs hj)
      exact sr2lkre_round (uF := f j) (hs1 j hj) (hs2 j hj) (hr1 j hj) (hr2 j hj) (hab j hj)
        (hvb j hj) (hpow (r2 j) hrl) (hpow (sr2lkreCnt m1 m2 j) hcW)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hsp1)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hsp2)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hspR1)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hspR2) (hspA j hj) (hspV j hj)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrl _) hspP)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hcW _) hspP) hw1
        (sr2lkre_wle (sr2lkre_bnd (sr2lkreSIn_le m2 f r2 hr2j) hpr hj) hword hs0)
        (sr2lkre_wle (sr2lkre_bnd (sr2lkreSOut_le m2 f r2 hr2j) hpr hj) hword hs0)
        (sr2lkre_wle (sr2lkre_bnd (sr2lkreSZ_le m1 m2 f (Wp := Wp)
          (Nat.le_trans (Nat.le_of_lt hj) hnle)) hpc hj) hword hs0)
        (sr2lkre_wle (Nat.le_trans (Nat.succ_le_succ (Nat.le_trans hcj (Nat.le_of_lt hj))) hn1)
          hword hs0)
        (sr2lkre_F (m1 j) (fa j) (fv j))
        ((congrArg Nat.cast (sr2lkreSIn_succ m2 f r2 j)).trans
          ((Nat.cast_add _ _).trans (congrArg (HAdd.hAdd _) (sr2lkre_iteIn _ _ _))))
        ((congrArg Nat.cast (sr2lkreSOut_succ m2 f r2 j)).trans
          ((Nat.cast_add _ _).trans (congrArg (HAdd.hAdd _) (sr2lkre_iteOut _ _ _))))
        ((congrArg Nat.cast (sr2lkreSZ_succ m1 m2 f j)).trans
          ((Nat.cast_add _ _).trans (congrArg (HAdd.hAdd _) (sr2lkre_iteZ _ _ _ _))))
        ((congrArg Nat.cast (sr2lkreCnt_succ m1 m2 j)).trans
          ((Nat.cast_add _ _).trans (congrArg (HAdd.hAdd _) (sr2lkre_iteC _ _))))
    · rintro j σ - - ⟨z, rfl⟩
      exact ⟨trivial, rfl⟩
    · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
      omega
  on_goal 1 =>
    rintro σ' ⟨-, z, rfl⟩
    exact sr2lkre_done hspO hw1
  ram_time [sr2lkrePassT]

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
# Shared-rows 2.8532298: kind RAM library, the receiver kernel in pass form
(`ModSr2LayKindRamLibEdgesMath`)

Prefix `sr2lkre`. Pure math linking the slot passes `sr2lkrePassBody`
(ModSr2LayKindRamLibEdgesPass) to the receivers of ModSr2LayKindRamLibRecv. For a donor
`(v', a₁)` of tag `λ₁ = tag a₁` and a receiver tag `λ₂`, the fixed pass runs on
`(m1, m2) = (· ∈ SF λ₁, · ∈ SF λ₂)` with ranks `RFT`, bits `a₁[nK + r]` / `v'[r]`; the omitted
pass on `SO` with ranks `ROT`, bits `a₁[nK + FF + r]` / `v'[MF + r]`. Then
(`sr2lkre_recvPool_pass`, `sr2lkre_recvRow_pass`, `sr2lkre_zOf_pass`):
* `recvPool = λ₂ + 2^nK·IN_F + 2^{nK+FF}·IN_O + (a₁ − a₁ mod 2^{nK+FF+FO})`;
* `recvRow = OUT_F + 2^MF·OUT_O + (v' − v' mod 2^{MF+MO})`;
* `zOf = Z_F + 2^{cnt_F}·Z_O`;
and the edge's tuple index is `sr2lkrlTripOff λ₁ λ₂ + zOf` (`sr2lkre_etup`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Membership as a Bool. -/
def sr2lkreM (S : Finset ℕ) (s : ℕ) : Bool := decide (s ∈ S)

/-- The rank word of `ModSr2LayKindRamLibPar` as a natural number. -/
def sr2lkreR (S : Finset ℕ) (n s : ℕ) : ℕ := (sr2lkrlRk S n s).toNat

theorem sr2lkreR_of_mem {S : Finset ℕ} {n s : ℕ} (h : s ∈ S) : sr2lkreR S n s = sr2lvgRank S s := by
  simp [sr2lkreR, sr2lkrlRk, h]

theorem sr2lkreR_of_not {S : Finset ℕ} {n s : ℕ} (h : s ∉ S) :
    sr2lkreR S n s = sr2lvgRank (range n \ S) s := by
  simp [sr2lkreR, sr2lkrlRk, h]

/-- The crossing count is the rank in the difference. -/
theorem sr2lkreCnt_eq (A B : Finset ℕ) (s : ℕ) :
    sr2lkreCnt (sr2lkreM A) (sr2lkreM B) s = sr2lvgRank (A \ B) s := by
  unfold sr2lkreCnt sr2lvgRank
  congr 1
  ext x
  simp [sr2lkreM, and_comm, and_assoc]

theorem sr2lkreCnt_full {A B : Finset ℕ} {n : ℕ} (hA : A ⊆ range n) :
    sr2lkreCnt (sr2lkreM A) (sr2lkreM B) n = (A \ B).card := by
  rw [sr2lkreCnt_eq]
  unfold sr2lvgRank
  congr 1
  ext x
  simp only [mem_filter, mem_sdiff, and_iff_left_iff_imp]
  intro h
  exact mem_range.1 (hA h.1)

section pass

variable (f : ℕ → Bool)

theorem sr2lkreSIn_eq (B : Finset ℕ) (n : ℕ) :
    sr2lkreSIn (sr2lkreM B) f (sr2lkreR B n) n =
      ∑ s ∈ range n, if s ∈ B ∧ f s = true then 2 ^ sr2lvgRank B s else 0 := by
  unfold sr2lkreSIn
  refine sum_congr rfl fun s _ => ?_
  by_cases h : s ∈ B
  · simp [sr2lkreM, h, sr2lkreR_of_mem h]
  · simp [sr2lkreM, h]

theorem sr2lkreSOut_eq (B : Finset ℕ) (n : ℕ) :
    sr2lkreSOut (sr2lkreM B) f (sr2lkreR B n) n =
      ∑ s ∈ range n, if s ∈ range n \ B ∧ f s = true then
        2 ^ sr2lvgRank (range n \ B) s else 0 := by
  unfold sr2lkreSOut
  refine sum_congr rfl fun s hs => ?_
  by_cases h : s ∈ B
  · simp [sr2lkreM, h]
  · simp [sr2lkreM, h, sr2lkreR_of_not h, mem_range.1 hs]

theorem sr2lkreSZ_eq (A B : Finset ℕ) (n : ℕ) :
    sr2lkreSZ (sr2lkreM A) (sr2lkreM B) f n =
      ∑ s ∈ range n, if s ∈ A \ B ∧ f s = true then 2 ^ sr2lvgRank (A \ B) s else 0 := by
  unfold sr2lkreSZ
  refine sum_congr rfl fun s _ => ?_
  rw [sr2lkreCnt_eq]
  by_cases hA : s ∈ A <;> by_cases hB : s ∈ B <;> simp [sr2lkreM, hA, hB]

end pass

namespace Sr2lvgPar

variable (g : Sr2lvgPar)

/-- Fixed-pass donor bits from `AB` (`oA = nK`). -/
def sr2lkreFaF (l₁ a₁ : ℕ) (s : ℕ) : Bool := a₁.testBit (g.nK + sr2lkreR (g.SF l₁) g.NF s)
/-- Fixed-pass donor bits from `VB` (`oV = 0`). -/
def sr2lkreFvF (l₁ v' : ℕ) (s : ℕ) : Bool := v'.testBit (0 + sr2lkreR (g.SF l₁) g.NF s)
/-- Omitted-pass donor bits from `AB` (`oA = nK + FF`). -/
def sr2lkreFaO (l₁ a₁ : ℕ) (s : ℕ) : Bool :=
  a₁.testBit (g.nK + g.FF + sr2lkreR (g.SO l₁) g.NO s)
/-- Omitted-pass donor bits from `VB` (`oV = MF`). -/
def sr2lkreFvO (l₁ v' : ℕ) (s : ℕ) : Bool := v'.testBit (g.MF + sr2lkreR (g.SO l₁) g.NO s)

theorem sr2lkre_fF (l₁ v' a₁ s : ℕ) :
    sr2lkreF (sr2lkreM (g.SF l₁)) (g.sr2lkreFaF l₁ a₁) (g.sr2lkreFvF l₁ v') s = g.fw l₁ v' a₁ s := by
  rw [sr2lkrl_fw_tab]
  by_cases h : s ∈ g.SF l₁ <;> simp [sr2lkreF, sr2lkreM, sr2lkreFaF, sr2lkreFvF, sr2lkreR, h]

theorem sr2lkre_fO (l₁ v' a₁ s : ℕ) :
    sr2lkreF (sr2lkreM (g.SO l₁)) (g.sr2lkreFaO l₁ a₁) (g.sr2lkreFvO l₁ v') s = g.ow l₁ v' a₁ s := by
  rw [sr2lkrl_ow_tab]
  by_cases h : s ∈ g.SO l₁ <;>
    simp [sr2lkreF, sr2lkreM, sr2lkreFaO, sr2lkreFvO, sr2lkreR, h, Nat.add_assoc]

/-- The fixed pass's donor bit function. -/
abbrev sr2lkreFF (l₁ v' a₁ : ℕ) : ℕ → Bool :=
  sr2lkreF (sr2lkreM (g.SF l₁)) (g.sr2lkreFaF l₁ a₁) (g.sr2lkreFvF l₁ v')

/-- The omitted pass's donor bit function. -/
abbrev sr2lkreFO (l₁ v' a₁ : ℕ) : ℕ → Bool :=
  sr2lkreF (sr2lkreM (g.SO l₁)) (g.sr2lkreFaO l₁ a₁) (g.sr2lkreFvO l₁ v')

theorem sr2lkre_FF_eq (l₁ v' a₁ : ℕ) : g.sr2lkreFF l₁ v' a₁ = g.fw l₁ v' a₁ :=
  funext (g.sr2lkre_fF l₁ v' a₁)

theorem sr2lkre_FO_eq (l₁ v' a₁ : ℕ) : g.sr2lkreFO l₁ v' a₁ = g.ow l₁ v' a₁ :=
  funext (g.sr2lkre_fO l₁ v' a₁)

/-- **The receiving pool from the two passes.** -/
theorem sr2lkre_recvPool_pass (hOK : g.OK) (l₁ l₂ v' a₁ : ℕ) :
    g.recvPool l₁ l₂ v' a₁ = l₂ +
      2 ^ g.nK * sr2lkreSIn (sr2lkreM (g.SF l₂)) (g.sr2lkreFF l₁ v' a₁)
        (sr2lkreR (g.SF l₂) g.NF) g.NF +
      2 ^ (g.nK + g.FF) * sr2lkreSIn (sr2lkreM (g.SO l₂)) (g.sr2lkreFO l₁ v' a₁)
        (sr2lkreR (g.SO l₂) g.NO) g.NO +
      (a₁ - a₁ % 2 ^ (g.nK + g.FF + g.FO)) := by
  rw [sr2lkreSIn_eq, sr2lkreSIn_eq, sr2lkre_FF_eq, sr2lkre_FO_eq, g.sr2lkrl_recvPool_sum hOK]
  have hd : a₁ - a₁ % 2 ^ (g.nK + g.FF + g.FO) = 2 ^ (g.nK + g.FF + g.FO) * g.unS a₁ := by
    have := Nat.div_add_mod a₁ (2 ^ (g.nK + g.FF + g.FO))
    unfold unS; omega
  rw [hd, pow_add, pow_add]
  ring

/-- **The receiving row from the two passes.** -/
theorem sr2lkre_recvRow_pass (hOK : g.OK) (l₁ l₂ v' a₁ : ℕ) :
    g.sr2lkrlRecvRow l₁ l₂ v' a₁ =
      sr2lkreSOut (sr2lkreM (g.SF l₂)) (g.sr2lkreFF l₁ v' a₁) (sr2lkreR (g.SF l₂) g.NF) g.NF +
      2 ^ g.MF * sr2lkreSOut (sr2lkreM (g.SO l₂)) (g.sr2lkreFO l₁ v' a₁)
        (sr2lkreR (g.SO l₂) g.NO) g.NO +
      (v' - v' % 2 ^ (g.MF + g.MO)) := by
  rw [sr2lkreSOut_eq, sr2lkreSOut_eq, sr2lkre_FF_eq, sr2lkre_FO_eq, g.sr2lkrl_recvRow_sum hOK]
  have hd : v' - v' % 2 ^ (g.MF + g.MO) = 2 ^ (g.MF + g.MO) * g.unT v' := by
    have := Nat.div_add_mod v' (2 ^ (g.MF + g.MO))
    unfold unT; omega
  rw [hd, pow_add]
  ring

/-- **The crossing word from the two passes.** -/
theorem sr2lkre_zOf_pass (hOK : g.OK) {l₂ v' a₁ : ℕ} (hl : l₂ < 2 ^ g.nK) :
    g.zOf (g.tag a₁) l₂ (g.sr2lkrlRecvRow (g.tag a₁) l₂ v' a₁) (g.recvPool (g.tag a₁) l₂ v' a₁) =
      sr2lkreSZ (sr2lkreM (g.SF (g.tag a₁))) (sr2lkreM (g.SF l₂)) (g.sr2lkreFF (g.tag a₁) v' a₁)
          g.NF +
        2 ^ sr2lkreCnt (sr2lkreM (g.SF (g.tag a₁))) (sr2lkreM (g.SF l₂)) g.NF *
          sr2lkreSZ (sr2lkreM (g.SO (g.tag a₁))) (sr2lkreM (g.SO l₂))
            (g.sr2lkreFO (g.tag a₁) v' a₁) g.NO := by
  obtain ⟨hSF, -, -, -⟩ := hOK (g.tag a₁)
  rw [g.sr2lkrl_zOf_sum hOK hl, sr2lkreSZ_eq, sr2lkreSZ_eq, sr2lkreCnt_full hSF, sr2lkre_FF_eq,
    sr2lkre_FO_eq]
  rfl

end Sr2lvgPar

/-- **The tuple index of an edge** of the dense visible labelling: the trip offset plus the
crossing word. -/
theorem sr2lkre_etup (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ) {numR numJ nP : ℕ}
    (π : Fin numJ → Fin nP) (v₀ : Fin numR) (j₀ : Fin numJ) (x : Sr2lcEdge numR numJ nP)
    (hne : g.tag (π x.2.1).val ≠ g.tag x.2.2.2.val) :
    (sr2lvlLab g sigOf π v₀ j₀).etup x = g.sr2lkrlTripOff (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) +
      g.zOf (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) x.2.2.1.val x.2.2.2.val :=
  g.sr2lkrl_trips_idxOf (g.tag_lt _) (g.tag_lt _) hne (g.zOf_lt _ _ _ _)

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
# Shared-rows 2.8532298: kind RAM library, the low part of a word from its bits
(`ModSr2LayKindRamLibEdgesLow`)

Prefix `sr2lkre`. `sr2lkreLowBody` (args `[B, K, POW]`): from a bit array `B[b] = [x.testBit b]`
(`b < K`) and powers `POW[b] = 2^b`, returns `x mod 2^K = Σ_{b<K} B[b]·2^b`
(`sr2lkreLow_meets`, time `sr2lkreLowT K`). The edge writer gets the tag `a₁ mod 2^nK` and the
high parts `a₁ − a₁ mod 2^{nK+FF+FO}`, `v' − v' mod 2^{MF+MO}` this way.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Args `[B, K, POW]`; counter `3`, sum `4`. -/
def sr2lkreLowBody : Stmt :=
  .set 4 (k 0) ;;
  Stmt.for 3 (v 1) (.set 4 (v 4 +' M (v 0 +' v 3) *' M (v 2 +' v 3))) ;;
  .set 0 (v 4)

/-- Time of `sr2lkreLowBody`. -/
def sr2lkreLowT (K : ℕ) : ℕ := 30 * K + 20

theorem sr2lkreLow_toNat (a b : ℕ) : ((a : ℤ) + (b : ℤ)).toNat = a + b := by omega

set_option maxHeartbeats 4000000 in
/-- **The low part of a word.** -/
theorem sr2lkreLow_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lkreLowBody) {μ : ℕ → ℤ} {x B K POW : ℕ}
    (hB : ∀ b < K, μ (B + b) = sr2lkreB (x.testBit b))
    (hpow : ∀ b < K, μ (POW + b) = ((2 ^ b : ℕ) : ℤ))
    (hsB : B + K ≤ lim.space) (hsP : POW + K ≤ lim.space)
    (hw : ((2 ^ K : ℕ) : ℤ) + (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(B : ℤ), (K : ℤ), (POW : ℤ)] μ (sr2lkreLowT K) fun r μ' =>
      r = ((x % 2 ^ K : ℕ) : ℤ) ∧ μ' = μ := by
  refine Meets.of_body hp ?_
  unfold sr2lkreLowBody sr2lkreLowT
  have h2K : (1 : ℤ) ≤ ((2 ^ K : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have hsw0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hKw : (K : ℤ) ≤ lim.word := by
    have : K < 2 ^ K := Nat.lt_two_pow_self
    have : (K : ℤ) < ((2 ^ K : ℕ) : ℤ) := by exact_mod_cast this
    omega
  set L0 : List ℤ := [(B : ℤ), (K : ℤ), (POW : ℤ)] with hL0
  let I : ℕ → State → Prop := fun c σ =>
    σ = ⟨frame (L0 ++ [(c : ℤ), ((x % 2 ^ c : ℕ) : ℤ)]), μ⟩
  refine Ends.setToThen (0 : ℤ) ?_ (by simp <;> omega) (by light_time)
  refine Ends.next (K * 22 + 6)
    (Ends.forVar I K (fun _ => 14) ?start ?round ?done ?bound hKw
      (by simp [Expr.cost] <;> omega)) (by simp only [Expr.cost]; omega)
  case start =>
    show _ = _
    simp only [State.mk.injEq, and_true]
    rw [update_frame_setLocal]
    funext i
    simp only [hL0, setLocal, frame]
    rcases i with _ | _ | _ | _ | _ | i <;> simp
  case bound =>
    rintro c σ hc - rfl
    simp [hL0, frame]
  case done =>
    rintro σ - rfl
    have h1 : x % 2 ^ K < 2 ^ K := Nat.mod_lt _ (by positivity)
    have h2 : ((x % 2 ^ K : ℕ) : ℤ) < ((2 ^ K : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast at h2 hw
    exact Ends.setTo (((x % 2 ^ K : ℕ) : ℤ)) ⟨by simp [frame, hL0], rfl⟩ (by
      simp [frame, hL0, abs_le] <;> omega) (by light_time)
  case round =>
    rintro c σ hc - rfl
    have e1 := hB c hc
    have e2 := hpow c hc
    have hrem := sr2lkre_mod_succ x c
    have hlt : x % 2 ^ (c + 1) < 2 ^ (c + 1) := Nat.mod_lt _ (by positivity)
    have hpc : 2 ^ (c + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hc
    have hval : ((x % 2 ^ c : ℕ) : ℤ) + sr2lkreB (x.testBit c) * ((2 ^ c : ℕ) : ℤ) =
        ((x % 2 ^ (c + 1) : ℕ) : ℤ) := by
      rw [hrem]; unfold sr2lkreB; split_ifs <;> push_cast <;> ring
    have hb : ((x % 2 ^ (c + 1) : ℕ) : ℤ) ≤ ((2 ^ K : ℕ) : ℤ) := by exact_mod_cast (hlt.trans_le hpc).le
    have hbc : ((2 ^ c : ℕ) : ℤ) ≤ ((2 ^ K : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hc.le
    have hm : (0 : ℤ) ≤ ((x % 2 ^ c : ℕ) : ℤ) := Nat.cast_nonneg _
    have hp0 : (0 : ℤ) ≤ ((2 ^ c : ℕ) : ℤ) := Nat.cast_nonneg _
    have hB01 : sr2lkreB (x.testBit c) = 0 ∨ sr2lkreB (x.testBit c) = 1 := by
      unfold sr2lkreB; split_ifs <;> simp
    refine Ends.setTo (((x % 2 ^ (c + 1) : ℕ) : ℤ)) ?_ ?_ (by light_time)
    · refine ⟨by simp [frame, hL0], ?_⟩
      show _ = _
      simp only [State.mk.injEq, and_true]
      rw [update_frame_setLocal]
      simp [hL0]
    · have hc' : (c : ℤ) < K := by exact_mod_cast hc
      have hval' := hval
      push_cast at hval' hb hbc hw
      cases hx : x.testBit c <;> simp [hx, sr2lkreB] at e1 hval' <;>
        simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, hL0, Limits.Addr, abs_le,
          sr2lkreLow_toNat, e1, e2] <;> push_cast <;> omega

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
# Shared-rows 2.8532298: kind RAM library, the call loop (`ModSr2LayKindRamLibEdgesLoop`)

Prefix `sr2lkre`. Most loops of the edge writer have one shape: a counter `ci` runs below the
value of the local `hiI`, and the body is one call whose result goes back into an accumulator
local `ai`; at the end the accumulator is returned:

    for ci < hiI: ai := q(args) ;  return ai

`sr2lkreLoop_meets`: if every round meets an invariant `Inv c acc μ` (counter, accumulator,
memory), the procedure ends with `Inv n`. The arguments are evaluated in the locals
`update (update (frame vals) ci c) ai acc` (`sr2lkreLoopL`).
Also two primitive loops: `sr2lkreCntBody` (a crossing count of two 0/1 rows) and
`sr2lkreCopyBody` (copy `n` words).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The call loop. -/
def sr2lkreLoop (ci hiI ai q : ℕ) (args : List Expr) : Stmt :=
  Stmt.for ci (v hiI) (.call q args ai) ;; .set 0 (v ai)

/-- The locals of the call loop in round `c` with accumulator `acc`. -/
def sr2lkreLoopL (vals : List ℤ) (ci ai : ℕ) (c : ℕ) (acc : ℤ) : ℕ → ℤ :=
  Function.update (Function.update (frame vals) ci (c : ℤ)) ai acc

set_option maxHeartbeats 1000000 in
/-- **The call loop meets its invariant.** -/
theorem sr2lkreLoop_meets {lim : Limits} {P : Program} {p d q ci hiI ai : ℕ} {args : List Expr}
    (hp : P[p]? = some (sr2lkreLoop ci hiI ai q args)) {vals : List ℤ} {μ : ℕ → ℤ} {n : ℕ}
    (hca : ci ≠ ai) (hhc : hiI ≠ ci) (hha : hiI ≠ ai) (hn : frame vals hiI = n)
    (Inv : ℕ → ℤ → (ℕ → ℤ) → Prop) (A : ℕ → ℤ → List ℤ) (b : ℕ → ℕ)
    (hA : ∀ c acc μ', c < n → Inv c acc μ' →
      (∀ e ∈ args, e.Safe lim ⟨sr2lkreLoopL vals ci ai c acc, μ'⟩) ∧
        args.map (·.val ⟨sr2lkreLoopL vals ci ai c acc, μ'⟩) = A c acc)
    (h0 : Inv 0 (frame vals ai) μ)
    (hstep : ∀ c < n, ∀ acc μ', Inv c acc μ' →
      Meets lim P q (d + 1) (A c acc) μ' (b c) fun r μ'' => Inv (c + 1) r μ'')
    (hd : d < lim.depth) (hnw : (n : ℤ) ≤ lim.word) {T : ℕ}
    (hT : ∑ c ∈ Finset.range n, ((args.map Expr.cost).sum + b c + 10) + 8 ≤ T) :
    Meets lim P p d vals μ T fun r μ' => Inv n r μ' := by
  refine Meets.of_body hp ?_
  unfold sr2lkreLoop
  let I : ℕ → State → Prop := fun c σ => ∃ acc, σ.loc = sr2lkreLoopL vals ci ai c acc ∧
    Inv c acc σ.mem
  refine Ends.next (∑ c ∈ Finset.range n, ((args.map Expr.cost).sum + b c + 10) + 6)
    (Ends.forVar I n (fun c => (args.map Expr.cost).sum + 2 + b c) ?start ?round ?done ?bound hnw
      (by
        simp only [Expr.cost]
        rw [Finset.sum_congr rfl (fun j _ => show 1 + ((args.map Expr.cost).sum + 2 + b j) + 7 =
          (args.map Expr.cost).sum + b j + 10 by omega)])) (by omega)
  case start =>
    refine ⟨frame vals ai, ?_, h0⟩
    have e : Function.update (frame vals) ci ((0 : ℕ) : ℤ) ai = frame vals ai :=
      Function.update_of_ne (Ne.symm hca) _ _
    simp only [sr2lkreLoopL]
    rw [← e, Function.update_eq_self]
    simp
  case bound =>
    rintro c σ - - ⟨acc, hl, -⟩
    refine ⟨trivial, ?_⟩
    simp only [Expr.val, hl, sr2lkreLoopL, Function.update_apply, if_neg hha, if_neg hhc, hn]
  case done =>
    rintro σ - ⟨acc, hl, hI⟩
    obtain ⟨loc, μ'⟩ := σ
    simp only at hl hI
    subst hl
    refine Ends.setLast ?_ trivial (by simp only [Expr.cost]; omega)
    simp only [Expr.val, sr2lkreLoopL, Function.update_apply, if_true]
    exact hI
  case round =>
    rintro c σ hc - ⟨acc, hl, hI⟩
    obtain ⟨loc, μ'⟩ := σ
    simp only at hl hI
    subst hl
    obtain ⟨hs, hv⟩ := hA c acc μ' hc hI
    refine Ends.callLast (hstep c hc acc μ' hI) (fun r μ'' hR => ⟨?_, r, ?_, hR⟩) ⟨hs, hv⟩ hd
      (by omega)
    · simp [sr2lkreLoopL, Function.update_apply, hca]
    · simp only [sr2lkreLoopL]
      funext x
      simp only [Function.update_apply]
      split_ifs <;> first | rfl | (exfalso; omega) | (subst_vars; simp_all)

/-! ## A crossing count -/

/-- Args `[n, S1, S2]`; counter `3`, sum `4`. Returns `Σ_{s<n} S1[s]·(1 − S2[s])`. -/
def sr2lkreCntBody : Stmt :=
  .set 4 (k 0) ;;
  Stmt.for 3 (v 0) (.set 4 (v 4 +' M (v 1 +' v 3) *' (k 1 -' M (v 2 +' v 3)))) ;;
  .set 0 (v 4)

/-- Time of `sr2lkreCntBody`. -/
def sr2lkreCntT (n : ℕ) : ℕ := 30 * n + 20

set_option maxHeartbeats 4000000 in
/-- **The crossing count** of two 0/1 rows. -/
theorem sr2lkreCnt_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lkreCntBody) {μ : ℕ → ℤ} {n S1 S2 : ℕ} {m1 m2 : ℕ → Bool}
    (h1 : ∀ s < n, μ (S1 + s) = sr2lkreB (m1 s)) (h2 : ∀ s < n, μ (S2 + s) = sr2lkreB (m2 s))
    (hs1 : S1 + n ≤ lim.space) (hs2 : S2 + n ≤ lim.space)
    (hw : (n : ℤ) + 1 + (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(n : ℤ), (S1 : ℤ), (S2 : ℤ)] μ (sr2lkreCntT n) fun r μ' =>
      r = (sr2lkreCnt m1 m2 n : ℤ) ∧ μ' = μ := by
  refine Meets.of_body hp ?_
  unfold sr2lkreCntBody sr2lkreCntT
  have hsw0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  set L0 : List ℤ := [(n : ℤ), (S1 : ℤ), (S2 : ℤ)] with hL0
  let I : ℕ → State → Prop := fun c σ =>
    σ = ⟨frame (L0 ++ [(c : ℤ), (sr2lkreCnt m1 m2 c : ℤ)]), μ⟩
  refine Ends.setToThen (0 : ℤ) ?_ (by simp <;> omega) (by light_time)
  refine Ends.next (n * 22 + 6)
    (Ends.forVar I n (fun _ => 14) ?start ?round ?done ?bound (by omega)
      (by simp [Expr.cost] <;> omega)) (by simp only [Expr.cost]; omega)
  case start =>
    show _ = _
    simp only [State.mk.injEq, and_true]
    rw [update_frame_setLocal]
    funext i
    simp only [hL0, setLocal, frame]
    rcases i with _ | _ | _ | _ | _ | i <;> simp [sr2lkreCnt]
  case bound =>
    rintro c σ hc - rfl
    simp [hL0, frame]
  case done =>
    rintro σ - rfl
    have h1 := sr2lkreCnt_le m1 m2 n
    have h1' : (sr2lkreCnt m1 m2 n : ℤ) ≤ n := by exact_mod_cast h1
    exact Ends.setTo ((sr2lkreCnt m1 m2 n : ℤ)) ⟨by simp [frame, hL0], rfl⟩ (by
      simp [frame, hL0, abs_le] <;> omega) (by light_time)
  case round =>
    rintro c σ hc - rfl
    have e1 := h1 c hc
    have e2 := h2 c hc
    have hcs := sr2lkreCnt_succ m1 m2 c
    have hle := sr2lkreCnt_le m1 m2 c
    have hle' : (sr2lkreCnt m1 m2 c : ℤ) ≤ c := by exact_mod_cast hle
    have hc' : (c : ℤ) < n := by exact_mod_cast hc
    refine Ends.setTo ((sr2lkreCnt m1 m2 (c + 1) : ℤ)) ?_ ?_ (by light_time)
    · refine ⟨by simp [frame, hL0], ?_⟩
      show _ = _
      simp only [State.mk.injEq, and_true]
      rw [update_frame_setLocal]
      simp [hL0]
    · rw [hcs]
      cases hm1 : m1 c <;> cases hm2 : m2 c <;> simp [hm1, hm2, sr2lkreB] at e1 e2 <;>
        simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, hL0, Limits.Addr, abs_le,
          sr2lkreLow_toNat, e1, e2, hm1, hm2] <;> omega

/-! ## Copying words -/

/-- Args `[n, SRC, DST]`; counter `3`. `DST[r] := SRC[r]` for `r < n`. Returns 0. -/
def sr2lkreCopyBody : Stmt :=
  Stmt.for 3 (v 0) (.store (v 2 +' v 3) (M (v 1 +' v 3))) ;;
  .set 0 (k 0)

/-- Time of `sr2lkreCopyBody`. -/
def sr2lkreCopyT (n : ℕ) : ℕ := 20 * n + 10

set_option maxHeartbeats 4000000 in
/-- **Copying words** (the regions are disjoint). -/
theorem sr2lkreCopy_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lkreCopyBody) {μ : ℕ → ℤ} {n SRC DST : ℕ}
    (hdis : SRC + n ≤ DST ∨ DST + n ≤ SRC) (hs1 : SRC + n ≤ lim.space)
    (hs2 : DST + n ≤ lim.space) (hw : (lim.space : ℤ) + 1 ≤ lim.word) :
    Meets lim P p d [(n : ℤ), (SRC : ℤ), (DST : ℤ)] μ (sr2lkreCopyT n) fun r μ' =>
      r = 0 ∧ (∀ r < n, μ' (DST + r) = μ (SRC + r)) ∧
        (∀ a, a < DST ∨ DST + n ≤ a → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lkreCopyBody sr2lkreCopyT
  have hsw0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  set L0 : List ℤ := [(n : ℤ), (SRC : ℤ), (DST : ℤ)] with hL0
  let I : ℕ → State → Prop := fun c σ => ∃ μ' : ℕ → ℤ,
    σ = ⟨frame (L0 ++ [(c : ℤ)]), μ'⟩ ∧ (∀ r < c, μ' (DST + r) = μ (SRC + r)) ∧
      (∀ a, a < DST ∨ DST + c ≤ a → μ' a = μ a)
  refine Ends.next (n * 16 + 6)
    (Ends.forVar I n (fun _ => 8) ?start ?round ?done ?bound (by omega)
      (by simp [Expr.cost] <;> omega)) (by omega)
  case start =>
    refine ⟨μ, ?_, fun r hr => by omega, fun _ _ => rfl⟩
    simp only [State.mk.injEq, and_true]
    funext i
    simp only [hL0, frame]
    rcases i with _ | _ | _ | _ | i <;> simp
  case bound =>
    rintro c σ hc - ⟨μ', rfl, -⟩
    simp [hL0, frame]
  case done =>
    rintro σ - ⟨μ', rfl, hc, hk⟩
    exact Ends.setLast ⟨rfl, hc, hk⟩ (by simp; omega) (by simp only [Expr.cost]; omega)
  case round =>
    rintro c σ hc - ⟨μ', rfl, hcp, hk⟩
    have hsrc : μ' (SRC + c) = μ (SRC + c) := hk _ (by omega)
    refine Ends.storeLast ?_ (by
      simp [frame, hL0, Limits.Addr, abs_le, hsrc]; omega) (by simp only [Expr.cost]; omega)
    have ha1 : ((DST : ℤ) + (c : ℤ)).toNat = DST + c := by omega
    have ha2 : ((SRC : ℤ) + (c : ℤ)).toNat = SRC + c := by omega
    refine ⟨by simp [frame, hL0], Function.update μ' (DST + c) (μ (SRC + c)), ?_, ?_, ?_⟩
    · simp only [State.mk.injEq, and_true]
      refine ⟨?_, ?_⟩
      · funext i
        simp only [hL0, frame]
        rcases i with _ | _ | _ | _ | i <;> simp
      · simp [frame, hL0, ha1, ha2, hsrc]
    · intro r hr
      by_cases he : r = c
      · subst he; simp
      · rw [Function.update_of_ne (by omega)]; exact hcp r (by omega)
    · intro a ha
      rw [Function.update_of_ne (by omega)]; exact hk a (by omega)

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
# Nested kind RAM, edge writer: the phase A loops (`ModSr2LayNestedKindRamEdPl`)

Prefix `sr2lnkrtEdPl`. Generic in the per-donor preparation and the per-receiver step. Phase A
of the nested `wEdges` writer has four nested loops, all with the context pointer `C` and the
receiver count `nX` (the number of tag indices) as arguments:

* `sr2lnkrtEdPlRBody iJ`, args `[numR, cnt, numJ, C, nX]`: loop over rows `v < numR`;
* `sr2lnkrtEdPlJBody iD`, args `[numJ, cnt, v, C, nX]`: loop over names `j < numJ`;
* `sr2lnkrtEdPlDBody iPrep iX`, args `[cnt, v, j, C, nX]`: one donor. `iPrep [v, j, C]` returns
  `1` if the donor is enabled (and leaves the donor data), else `0`; if enabled, the receiver loop;
* `sr2lnkrtEdPlXBody iRecv`, args `[nX, cnt, v, j, C]`: loop over receivers `x < nX`. The
  receiver `iRecv [x, cnt, v, j, C]` writes at most one record, at slot `cnt`, and returns the
  new count.

The record written at slot `c` is described by an abstract `Rec μ c y` that only reads the zone
`Z c` (`Sr2lnkrtEdPlZ`). The preparation may write `Wd`, the receivers `Wr ⊆ Wd` plus their zone.
The output list is `sr2lnkrtEdPlR en rf nX numJ numR` (by `v`, then `j`, then `x`), and
**`sr2lnkrtEdPlR_meets`** gives the records `Recs μ' 0 list`, the count, and the frame: memory
outside `Wd` and outside every zone is unchanged.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Pl

variable {E : Type}

/-! ## 1. The lists and the record invariant -/

/-- The records of donor `(v, j)` with receiver index below `n`. -/
def sr2lnkrtEdPlX (rf : ℕ → ℕ → ℕ → Option E) (v j n : ℕ) : List E :=
  (List.range n).filterMap (rf v j)

/-- The records of donor `(v, j)` (empty if it is not enabled). -/
def sr2lnkrtEdPlD (en : ℕ → ℕ → Bool) (rf : ℕ → ℕ → ℕ → Option E) (nX v j : ℕ) : List E :=
  if en v j then sr2lnkrtEdPlX rf v j nX else []

/-- The records of row `v`, names below `n`. -/
def sr2lnkrtEdPlJ (en : ℕ → ℕ → Bool) (rf : ℕ → ℕ → ℕ → Option E) (nX v n : ℕ) : List E :=
  (List.range n).flatMap (sr2lnkrtEdPlD en rf nX v)

/-- **The records of phase A**: rows below `n`. -/
def sr2lnkrtEdPlR (en : ℕ → ℕ → Bool) (rf : ℕ → ℕ → ℕ → Option E) (nX numJ n : ℕ) : List E :=
  (List.range n).flatMap fun v => sr2lnkrtEdPlJ en rf nX v numJ

theorem sr2lnkrtEdPlX_succ (rf : ℕ → ℕ → ℕ → Option E) (v j n : ℕ) :
    sr2lnkrtEdPlX rf v j (n + 1) = sr2lnkrtEdPlX rf v j n ++ (rf v j n).toList := by
  unfold sr2lnkrtEdPlX
  rw [List.range_succ, List.filterMap_append]
  cases h : rf v j n <;> simp [h]

theorem sr2lnkrtEdPlJ_succ (en : ℕ → ℕ → Bool) (rf : ℕ → ℕ → ℕ → Option E) (nX v n : ℕ) :
    sr2lnkrtEdPlJ en rf nX v (n + 1) = sr2lnkrtEdPlJ en rf nX v n ++ sr2lnkrtEdPlD en rf nX v n := by
  unfold sr2lnkrtEdPlJ
  rw [List.range_succ, List.flatMap_append]
  simp

theorem sr2lnkrtEdPlR_succ (en : ℕ → ℕ → Bool) (rf : ℕ → ℕ → ℕ → Option E) (nX numJ n : ℕ) :
    sr2lnkrtEdPlR en rf nX numJ (n + 1) =
      sr2lnkrtEdPlR en rf nX numJ n ++ sr2lnkrtEdPlJ en rf nX n numJ := by
  unfold sr2lnkrtEdPlR
  rw [List.range_succ, List.flatMap_append]
  simp

theorem sr2lnkrtEdPlX_len_mono (rf : ℕ → ℕ → ℕ → Option E) (v j : ℕ) {m n : ℕ} (h : m ≤ n) :
    (sr2lnkrtEdPlX rf v j m).length ≤ (sr2lnkrtEdPlX rf v j n).length := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [sr2lnkrtEdPlX_succ, List.length_append]; omega

theorem sr2lnkrtEdPlJ_len_mono (en : ℕ → ℕ → Bool) (rf : ℕ → ℕ → ℕ → Option E) (nX v : ℕ)
    {m n : ℕ} (h : m ≤ n) :
    (sr2lnkrtEdPlJ en rf nX v m).length ≤ (sr2lnkrtEdPlJ en rf nX v n).length := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [sr2lnkrtEdPlJ_succ, List.length_append]; omega

theorem sr2lnkrtEdPlR_len_mono (en : ℕ → ℕ → Bool) (rf : ℕ → ℕ → ℕ → Option E) (nX numJ : ℕ)
    {m n : ℕ} (h : m ≤ n) :
    (sr2lnkrtEdPlR en rf nX numJ m).length ≤ (sr2lnkrtEdPlR en rf nX numJ n).length := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [sr2lnkrtEdPlR_succ, List.length_append]; omega

/-- The records of a list `l` at slots `c, c + 1, …`. -/
def sr2lnkrtEdPlRecs (Rec : (ℕ → ℤ) → ℕ → E → Prop) (μ : ℕ → ℤ) (c : ℕ) (l : List E) : Prop :=
  ∀ q (hq : q < l.length), Rec μ (c + q) l[q]

/-- Address `a` lies in no zone at or above slot `c`. -/
def sr2lnkrtEdPlFr (Z : ℕ → ℕ → Prop) (c a : ℕ) : Prop := ∀ c', Z c' a → c' < c

/-- The zone facts: a record reads only its zone, zones are pairwise disjoint and outside the
writable scratch `Wd`, and the receiver scratch `Wr` is part of `Wd`. -/
structure Sr2lnkrtEdPlZ (Rec : (ℕ → ℤ) → ℕ → E → Prop) (Z : ℕ → ℕ → Prop)
    (Wr Wd : ℕ → Prop) : Prop where
  rc : ∀ μ μ' c y, Rec μ c y → (∀ a, Z c a → μ' a = μ a) → Rec μ' c y
  zw : ∀ c a, Z c a → ¬ Wd a
  wrd : ∀ a, Wr a → Wd a
  dj : ∀ c c' a, Z c a → Z c' a → c = c'

theorem sr2lnkrtEdPlRecs_nil (Rec : (ℕ → ℤ) → ℕ → E → Prop) (μ : ℕ → ℤ) (c : ℕ) :
    sr2lnkrtEdPlRecs Rec μ c [] := fun q hq => by simp at hq

theorem sr2lnkrtEdPlRecs_append {Rec : (ℕ → ℤ) → ℕ → E → Prop} {μ : ℕ → ℤ} {c : ℕ}
    {l l' : List E} (h1 : sr2lnkrtEdPlRecs Rec μ c l)
    (h2 : sr2lnkrtEdPlRecs Rec μ (c + l.length) l') : sr2lnkrtEdPlRecs Rec μ c (l ++ l') := by
  intro q hq
  rw [List.length_append] at hq
  by_cases hq' : q < l.length
  · rw [List.getElem_append_left hq']; exact h1 q hq'
  · rw [List.getElem_append_right (by omega)]
    have := h2 (q - l.length) (by omega)
    rwa [show c + l.length + (q - l.length) = c + q by omega] at this

theorem sr2lnkrtEdPlRecs_opt {Rec : (ℕ → ℤ) → ℕ → E → Prop} {μ : ℕ → ℤ} {c : ℕ}
    {o : Option E} (h : ∀ y, o = some y → Rec μ c y) : sr2lnkrtEdPlRecs Rec μ c o.toList := by
  intro q hq
  cases o with
  | none => simp at hq
  | some y =>
    simp only [Option.toList_some, List.length_singleton] at hq
    obtain rfl : q = 0 := by omega
    simpa using h y rfl

/-- The records below slot `c'` survive a step that writes only `Wr` and zone `c'`. -/
theorem sr2lnkrtEdPlRecs_keep {Rec : (ℕ → ℤ) → ℕ → E → Prop} {Z : ℕ → ℕ → Prop}
    {Wr Wd : ℕ → Prop} (HZ : Sr2lnkrtEdPlZ Rec Z Wr Wd) {μ μ' : ℕ → ℤ} {c c' : ℕ} {l : List E}
    (h : sr2lnkrtEdPlRecs Rec μ c l) (hc : c + l.length ≤ c')
    (hk : ∀ a, ¬ Wr a → ¬ Z c' a → μ' a = μ a) : sr2lnkrtEdPlRecs Rec μ' c l := fun q hq =>
  HZ.rc μ μ' _ _ (h q hq) fun a ha =>
    hk a (fun hw => HZ.zw _ a ha (HZ.wrd a hw)) fun hz => by
      have := HZ.dj _ _ a ha hz; omega

/-- The records below slot `c` survive a step that writes only `Wd` and zones `≥ c`. -/
theorem sr2lnkrtEdPlRecs_keepFr {Rec : (ℕ → ℤ) → ℕ → E → Prop} {Z : ℕ → ℕ → Prop}
    {Wr Wd : ℕ → Prop} (HZ : Sr2lnkrtEdPlZ Rec Z Wr Wd) {μ μ' : ℕ → ℤ} {c0 c : ℕ} {l : List E}
    (h : sr2lnkrtEdPlRecs Rec μ c0 l) (hc : c0 + l.length ≤ c)
    (hk : ∀ a, ¬ Wd a → sr2lnkrtEdPlFr Z c a → μ' a = μ a) : sr2lnkrtEdPlRecs Rec μ' c0 l :=
  fun q hq => HZ.rc μ μ' _ _ (h q hq) fun a ha =>
    hk a (HZ.zw _ a ha) fun c' hz => by
      have := HZ.dj _ _ a ha hz; omega

/-! ## 2. The receiver loop -/

/-- Args `[nX, cnt, v, j, C]`; counter `5`, accumulator `1`. -/
def sr2lnkrtEdPlXBody (iRecv : ℕ) : Stmt := sr2lkreLoop 5 0 1 iRecv [v 5, v 1, v 2, v 3, v 4]

/-- Time of the receiver loop. -/
def sr2lnkrtEdPlXT (nX Tr : ℕ) : ℕ := nX * (Tr + 20) + 10

set_option maxHeartbeats 4000000 in
/-- **The receiver loop.** -/
theorem sr2lnkrtEdPlX_meets {lim : Limits} {P : Program} {p d iRecv : ℕ}
    (hp : P[p]? = some (sr2lnkrtEdPlXBody iRecv))
    {Rec : (ℕ → ℤ) → ℕ → E → Prop} {Z : ℕ → ℕ → Prop} {Wr Wd : ℕ → Prop}
    (HZ : Sr2lnkrtEdPlZ Rec Z Wr Wd) (rf : ℕ → ℕ → ℕ → Option E) (v j nX C cnt cap Tr : ℕ)
    (RdD : (ℕ → ℤ) → Prop) {μ : ℕ → ℤ} (h0 : RdD μ)
    (hRd : ∀ μ' μ'' : ℕ → ℤ, RdD μ' → (∀ a, ¬ Wr a → (∀ c, ¬ Z c a) → μ'' a = μ' a) → RdD μ'')
    (hcap : cnt + (sr2lnkrtEdPlX rf v j nX).length ≤ cap)
    (hR : ∀ x < nX, ∀ (c : ℕ) (μ' : ℕ → ℤ), RdD μ' → c + (rf v j x).toList.length ≤ cap →
      Meets lim P iRecv (d + 1) [(x : ℤ), (c : ℤ), (v : ℤ), (j : ℤ), (C : ℤ)] μ' Tr
        fun r μ'' => r = ((c + (rf v j x).toList.length : ℕ) : ℤ) ∧
          (∀ y, rf v j x = some y → Rec μ'' c y) ∧ ∀ a, ¬ Wr a → ¬ Z c a → μ'' a = μ' a)
    (hnw : (nX : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim P p d [(nX : ℤ), (cnt : ℤ), (v : ℤ), (j : ℤ), (C : ℤ)] μ (sr2lnkrtEdPlXT nX Tr)
      fun r μ' => r = ((cnt + (sr2lnkrtEdPlX rf v j nX).length : ℕ) : ℤ) ∧
        sr2lnkrtEdPlRecs Rec μ' cnt (sr2lnkrtEdPlX rf v j nX) ∧
        ∀ a, ¬ Wr a → sr2lnkrtEdPlFr Z cnt a → μ' a = μ a := by
  have hle : ∀ m ≤ nX, (sr2lnkrtEdPlX rf v j m).length ≤ (sr2lnkrtEdPlX rf v j nX).length :=
    fun m h => sr2lnkrtEdPlX_len_mono rf v j h
  refine sr2lkreLoop_meets hp (by omega) (by omega) (by omega) (n := nX) (by simp [frame])
    (fun x acc μ' => acc = ((cnt + (sr2lnkrtEdPlX rf v j x).length : ℕ) : ℤ) ∧
      sr2lnkrtEdPlRecs Rec μ' cnt (sr2lnkrtEdPlX rf v j x) ∧
      ∀ a, ¬ Wr a → sr2lnkrtEdPlFr Z cnt a → μ' a = μ a)
    (fun x acc => [(x : ℤ), acc, (v : ℤ), (j : ℤ), (C : ℤ)]) (fun _ => Tr) ?_
    ⟨by simp [frame, sr2lnkrtEdPlX], sr2lnkrtEdPlRecs_nil _ _ _, fun _ _ _ => rfl⟩ ?_ hd hnw ?_
  · intro x acc μ' _ _
    refine ⟨fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> trivial
    · simp [sr2lkreLoopL, frame]
  · rintro x hx acc μ' ⟨rfl, hI2, hI3⟩
    have hs := sr2lnkrtEdPlX_succ rf v j x
    have hl1 := hle (x + 1) (by omega)
    rw [hs, List.length_append] at hl1
    have hD : RdD μ' := hRd μ μ' h0 fun a hw hz => hI3 a hw fun c' hc' => (hz c' hc').elim
    refine (hR x hx _ μ' hD (by omega)).mono le_rfl ?_
    rintro r μ'' ⟨hr, hy, hk⟩
    refine ⟨?_, ?_, fun a hw hf => ?_⟩
    · rw [hr, hs, List.length_append, Nat.add_assoc]
    · rw [hs]
      exact sr2lnkrtEdPlRecs_append (sr2lnkrtEdPlRecs_keep HZ hI2 le_rfl hk)
        (sr2lnkrtEdPlRecs_opt hy)
    · rw [hk a hw fun hz => by have := hf _ hz; omega, hI3 a hw hf]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost,
      Finset.sum_const, Finset.card_range, smul_eq_mul, sr2lnkrtEdPlXT]
    nlinarith

/-! ## 3. One donor -/

/-- Args `[cnt, v, j, C, nX]`; local `5` (the enabled flag). -/
def sr2lnkrtEdPlDBody (iPrep iX : ℕ) : Stmt :=
  .call iPrep [v 1, v 2, v 3] 5 ;;
  .ite (k 0 <' v 5) (.call iX [v 4, v 0, v 1, v 2, v 3] 0) (.set 0 (v 0))

/-- Time of one donor. -/
def sr2lnkrtEdPlDT (nX Tp Tr : ℕ) : ℕ := Tp + sr2lnkrtEdPlXT nX Tr + 30

set_option maxHeartbeats 4000000 in
/-- **One donor.** -/
theorem sr2lnkrtEdPlD_meets {lim : Limits} {P : Program} {p d iPrep iX iRecv : ℕ}
    (hp : P[p]? = some (sr2lnkrtEdPlDBody iPrep iX))
    (hx : P[iX]? = some (sr2lnkrtEdPlXBody iRecv))
    {Rec : (ℕ → ℤ) → ℕ → E → Prop} {Z : ℕ → ℕ → Prop} {Wr Wd : ℕ → Prop}
    (HZ : Sr2lnkrtEdPlZ Rec Z Wr Wd) (en : ℕ → ℕ → Bool) (rf : ℕ → ℕ → ℕ → Option E)
    (v j nX C cnt cap Tp Tr : ℕ) (RdD : (ℕ → ℤ) → Prop) {μ : ℕ → ℤ}
    (hP : Meets lim P iPrep (d + 1) [(v : ℤ), (j : ℤ), (C : ℤ)] μ Tp fun r μ' =>
      r = (if en v j then 1 else 0) ∧ (en v j = true → RdD μ') ∧ ∀ a, ¬ Wd a → μ' a = μ a)
    (hRd : ∀ μ' μ'' : ℕ → ℤ, RdD μ' → (∀ a, ¬ Wr a → (∀ c, ¬ Z c a) → μ'' a = μ' a) → RdD μ'')
    (hcap : cnt + (sr2lnkrtEdPlD en rf nX v j).length ≤ cap)
    (hR : en v j = true → ∀ x < nX, ∀ (c : ℕ) (μ' : ℕ → ℤ), RdD μ' →
      c + (rf v j x).toList.length ≤ cap →
      Meets lim P iRecv (d + 2) [(x : ℤ), (c : ℤ), (v : ℤ), (j : ℤ), (C : ℤ)] μ' Tr
        fun r μ'' => r = ((c + (rf v j x).toList.length : ℕ) : ℤ) ∧
          (∀ y, rf v j x = some y → Rec μ'' c y) ∧ ∀ a, ¬ Wr a → ¬ Z c a → μ'' a = μ' a)
    (hnw : (nX : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P p d [(cnt : ℤ), (v : ℤ), (j : ℤ), (C : ℤ), (nX : ℤ)] μ (sr2lnkrtEdPlDT nX Tp Tr)
      fun r μ' => r = ((cnt + (sr2lnkrtEdPlD en rf nX v j).length : ℕ) : ℤ) ∧
        sr2lnkrtEdPlRecs Rec μ' cnt (sr2lnkrtEdPlD en rf nX v j) ∧
        ∀ a, ¬ Wd a → sr2lnkrtEdPlFr Z cnt a → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lnkrtEdPlDBody sr2lnkrtEdPlDT
  refine Ends.callToThen hP (fun r μ1 ⟨hr, hD1, hk1⟩ => ?_) (by simp [frame]) (by omega)
    (by light_time)
  subst hr
  have hw0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hnw
  refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by simp [frame] <;> omega) (by light_time)
  · have hen : en v j = true := by
      by_contra hn
      simp [frame, Cond.Holds, hn] at hc
    have hDl : sr2lnkrtEdPlD en rf nX v j = sr2lnkrtEdPlX rf v j nX := by
      simp [sr2lnkrtEdPlD, hen]
    rw [hDl] at hcap ⊢
    refine Ends.callTo (sr2lnkrtEdPlX_meets hx HZ rf v j nX C cnt cap Tr RdD (hD1 hen) hRd hcap
      (hR hen) hnw (by omega)) (fun r μ' ⟨h1, h2, h3⟩ => ⟨by simp [frame, h1], h2,
        fun a hw hf => by dsimp only; rw [h3 a (fun h => hw (HZ.wrd a h)) hf, hk1 a hw]⟩)
      (by simp [frame]) (by omega) (by light_time)
  · have hen : en v j = false := by
      by_contra hn
      simp only [Bool.not_eq_false] at hn
      simp [frame, Cond.Holds, hn] at hc
    have hDl : sr2lnkrtEdPlD en rf nX v j = [] := by simp [sr2lnkrtEdPlD, hen]
    rw [hDl]
    refine Ends.setTo (cnt : ℤ) ⟨by simp [frame], sr2lnkrtEdPlRecs_nil _ _ _,
      fun a hw _ => hk1 a hw⟩ (by simp [frame]) (by light_time)

/-! ## 4. The name loop and the row loop -/

/-- Args `[numJ, cnt, v, C, nX]`; counter `5` (the name `j`), accumulator `1`. -/
def sr2lnkrtEdPlJBody (iD : ℕ) : Stmt := sr2lkreLoop 5 0 1 iD [v 1, v 2, v 5, v 3, v 4]

/-- Time of the name loop. -/
def sr2lnkrtEdPlJT (numJ nX Tp Tr : ℕ) : ℕ := numJ * (sr2lnkrtEdPlDT nX Tp Tr + 20) + 10

/-- The hypotheses on the preparation and the receivers, for every donor. -/
structure Sr2lnkrtEdPlH (lim : Limits) (P : Program) (iPrep iRecv dP dR : ℕ)
    (Rec : (ℕ → ℤ) → ℕ → E → Prop) (Z : ℕ → ℕ → Prop) (Wr Wd : ℕ → Prop)
    (en : ℕ → ℕ → Bool) (rf : ℕ → ℕ → ℕ → Option E) (numR numJ nX C cap Tp Tr : ℕ)
    (RdG : (ℕ → ℤ) → Prop) (RdD : ℕ → ℕ → (ℕ → ℤ) → Prop) : Prop where
  prep : ∀ v < numR, ∀ j < numJ, ∀ μ : ℕ → ℤ, RdG μ →
    Meets lim P iPrep dP [(v : ℤ), (j : ℤ), (C : ℤ)] μ Tp fun r μ' =>
      r = (if en v j then 1 else 0) ∧ (en v j = true → RdD v j μ') ∧ ∀ a, ¬ Wd a → μ' a = μ a
  recv : ∀ v < numR, ∀ j < numJ, en v j = true → ∀ x < nX, ∀ (c : ℕ) (μ' : ℕ → ℤ),
    RdD v j μ' → c + (rf v j x).toList.length ≤ cap →
      Meets lim P iRecv dR [(x : ℤ), (c : ℤ), (v : ℤ), (j : ℤ), (C : ℤ)] μ' Tr
        fun r μ'' => r = ((c + (rf v j x).toList.length : ℕ) : ℤ) ∧
          (∀ y, rf v j x = some y → Rec μ'' c y) ∧ ∀ a, ¬ Wr a → ¬ Z c a → μ'' a = μ' a
  rdD : ∀ v j (μ' μ'' : ℕ → ℤ), RdD v j μ' →
    (∀ a, ¬ Wr a → (∀ c, ¬ Z c a) → μ'' a = μ' a) → RdD v j μ''
  rdG : ∀ μ' μ'' : ℕ → ℤ, RdG μ' → (∀ a, ¬ Wd a → (∀ c, ¬ Z c a) → μ'' a = μ' a) → RdG μ''

set_option maxHeartbeats 4000000 in
/-- **The name loop.** -/
theorem sr2lnkrtEdPlJ_meets {lim : Limits} {P : Program} {p d iD iPrep iX iRecv : ℕ}
    (hp : P[p]? = some (sr2lnkrtEdPlJBody iD))
    (hdn : P[iD]? = some (sr2lnkrtEdPlDBody iPrep iX))
    (hx : P[iX]? = some (sr2lnkrtEdPlXBody iRecv))
    {Rec : (ℕ → ℤ) → ℕ → E → Prop} {Z : ℕ → ℕ → Prop} {Wr Wd : ℕ → Prop}
    (HZ : Sr2lnkrtEdPlZ Rec Z Wr Wd) {en : ℕ → ℕ → Bool} {rf : ℕ → ℕ → ℕ → Option E}
    {numR numJ nX C cap Tp Tr : ℕ} {RdG : (ℕ → ℤ) → Prop} {RdD : ℕ → ℕ → (ℕ → ℤ) → Prop}
    (H : Sr2lnkrtEdPlH lim P iPrep iRecv (d + 2) (d + 3) Rec Z Wr Wd en rf numR numJ nX C cap
      Tp Tr RdG RdD)
    (v cnt : ℕ) (hv : v < numR) {μ : ℕ → ℤ} (h0 : RdG μ)
    (hcap : cnt + (sr2lnkrtEdPlJ en rf nX v numJ).length ≤ cap)
    (hnw : (nX : ℤ) ≤ lim.word) (hjw : (numJ : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth) :
    Meets lim P p d [(numJ : ℤ), (cnt : ℤ), (v : ℤ), (C : ℤ), (nX : ℤ)] μ
      (sr2lnkrtEdPlJT numJ nX Tp Tr)
      fun r μ' => r = ((cnt + (sr2lnkrtEdPlJ en rf nX v numJ).length : ℕ) : ℤ) ∧
        sr2lnkrtEdPlRecs Rec μ' cnt (sr2lnkrtEdPlJ en rf nX v numJ) ∧
        ∀ a, ¬ Wd a → sr2lnkrtEdPlFr Z cnt a → μ' a = μ a := by
  have hle : ∀ m ≤ numJ,
      (sr2lnkrtEdPlJ en rf nX v m).length ≤ (sr2lnkrtEdPlJ en rf nX v numJ).length :=
    fun m h => sr2lnkrtEdPlJ_len_mono en rf nX v h
  refine sr2lkreLoop_meets hp (by omega) (by omega) (by omega) (n := numJ) (by simp [frame])
    (fun j acc μ' => acc = ((cnt + (sr2lnkrtEdPlJ en rf nX v j).length : ℕ) : ℤ) ∧
      sr2lnkrtEdPlRecs Rec μ' cnt (sr2lnkrtEdPlJ en rf nX v j) ∧
      ∀ a, ¬ Wd a → sr2lnkrtEdPlFr Z cnt a → μ' a = μ a)
    (fun j acc => [acc, (v : ℤ), (j : ℤ), (C : ℤ), (nX : ℤ)])
    (fun _ => sr2lnkrtEdPlDT nX Tp Tr) ?_
    ⟨by simp [frame, sr2lnkrtEdPlJ], sr2lnkrtEdPlRecs_nil _ _ _, fun _ _ _ => rfl⟩ ?_ (by omega)
    hjw ?_
  · intro j acc μ' _ _
    refine ⟨fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> trivial
    · simp [sr2lkreLoopL, frame]
  · rintro j hj acc μ' ⟨rfl, hI2, hI3⟩
    have hs := sr2lnkrtEdPlJ_succ en rf nX v j
    have hl1 := hle (j + 1) (by omega)
    rw [hs, List.length_append] at hl1
    have hG : RdG μ' := H.rdG μ μ' h0 fun a hw hz => hI3 a hw fun c' hc' => (hz c' hc').elim
    refine (sr2lnkrtEdPlD_meets hdn hx HZ en rf v j nX C _ cap Tp Tr (RdD v j)
      (H.prep v hv j hj μ' hG) (H.rdD v j) (by omega)
      (fun he x hx c μ'' hD hc => H.recv v hv j hj he x hx c μ'' hD hc) hnw
      (by omega)).mono le_rfl ?_
    rintro r μ'' ⟨hr, hy, hk⟩
    refine ⟨?_, ?_, fun a hw hf => ?_⟩
    · rw [hr, hs, List.length_append, Nat.add_assoc]
    · rw [hs]
      exact sr2lnkrtEdPlRecs_append (sr2lnkrtEdPlRecs_keepFr HZ hI2 le_rfl hk) hy
    · rw [hk a hw fun c' hz => by have := hf _ hz; omega, hI3 a hw hf]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost,
      Finset.sum_const, Finset.card_range, smul_eq_mul, sr2lnkrtEdPlJT]
    nlinarith

/-- Args `[numR, cnt, numJ, C, nX]`; counter `5` (the row `v`), accumulator `1`. -/
def sr2lnkrtEdPlRBody (iJ : ℕ) : Stmt := sr2lkreLoop 5 0 1 iJ [v 2, v 1, v 5, v 3, v 4]

/-- **Time of phase A** (the row loop). -/
def sr2lnkrtEdPlRT (numR numJ nX Tp Tr : ℕ) : ℕ :=
  numR * (sr2lnkrtEdPlJT numJ nX Tp Tr + 20) + 10

set_option maxHeartbeats 4000000 in
/-- **The row loop: phase A.** -/
theorem sr2lnkrtEdPlR_meets {lim : Limits} {P : Program} {p d iJ iD iPrep iX iRecv : ℕ}
    (hp : P[p]? = some (sr2lnkrtEdPlRBody iJ))
    (hj : P[iJ]? = some (sr2lnkrtEdPlJBody iD))
    (hdn : P[iD]? = some (sr2lnkrtEdPlDBody iPrep iX))
    (hx : P[iX]? = some (sr2lnkrtEdPlXBody iRecv))
    {Rec : (ℕ → ℤ) → ℕ → E → Prop} {Z : ℕ → ℕ → Prop} {Wr Wd : ℕ → Prop}
    (HZ : Sr2lnkrtEdPlZ Rec Z Wr Wd) {en : ℕ → ℕ → Bool} {rf : ℕ → ℕ → ℕ → Option E}
    {numR numJ nX C cap Tp Tr : ℕ} {RdG : (ℕ → ℤ) → Prop} {RdD : ℕ → ℕ → (ℕ → ℤ) → Prop}
    (H : Sr2lnkrtEdPlH lim P iPrep iRecv (d + 3) (d + 4) Rec Z Wr Wd en rf numR numJ nX C cap
      Tp Tr RdG RdD)
    (cnt : ℕ) {μ : ℕ → ℤ} (h0 : RdG μ)
    (hcap : cnt + (sr2lnkrtEdPlR en rf nX numJ numR).length ≤ cap)
    (hnw : (nX : ℤ) ≤ lim.word) (hjw : (numJ : ℤ) ≤ lim.word) (hrw : (numR : ℤ) ≤ lim.word)
    (hd : d + 4 < lim.depth) :
    Meets lim P p d [(numR : ℤ), (cnt : ℤ), (numJ : ℤ), (C : ℤ), (nX : ℤ)] μ
      (sr2lnkrtEdPlRT numR numJ nX Tp Tr)
      fun r μ' => r = ((cnt + (sr2lnkrtEdPlR en rf nX numJ numR).length : ℕ) : ℤ) ∧
        sr2lnkrtEdPlRecs Rec μ' cnt (sr2lnkrtEdPlR en rf nX numJ numR) ∧
        ∀ a, ¬ Wd a → sr2lnkrtEdPlFr Z cnt a → μ' a = μ a := by
  have hle : ∀ m ≤ numR,
      (sr2lnkrtEdPlR en rf nX numJ m).length ≤ (sr2lnkrtEdPlR en rf nX numJ numR).length :=
    fun m h => sr2lnkrtEdPlR_len_mono en rf nX numJ h
  refine sr2lkreLoop_meets hp (by omega) (by omega) (by omega) (n := numR) (by simp [frame])
    (fun v acc μ' => acc = ((cnt + (sr2lnkrtEdPlR en rf nX numJ v).length : ℕ) : ℤ) ∧
      sr2lnkrtEdPlRecs Rec μ' cnt (sr2lnkrtEdPlR en rf nX numJ v) ∧
      ∀ a, ¬ Wd a → sr2lnkrtEdPlFr Z cnt a → μ' a = μ a)
    (fun v acc => [(numJ : ℤ), acc, (v : ℤ), (C : ℤ), (nX : ℤ)])
    (fun _ => sr2lnkrtEdPlJT numJ nX Tp Tr) ?_
    ⟨by simp [frame, sr2lnkrtEdPlR], sr2lnkrtEdPlRecs_nil _ _ _, fun _ _ _ => rfl⟩ ?_ (by omega)
    hrw ?_
  · intro v acc μ' _ _
    refine ⟨fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> trivial
    · simp [sr2lkreLoopL, frame]
  · rintro v hv acc μ' ⟨rfl, hI2, hI3⟩
    have hs := sr2lnkrtEdPlR_succ en rf nX numJ v
    have hl1 := hle (v + 1) (by omega)
    rw [hs, List.length_append] at hl1
    have hG : RdG μ' := H.rdG μ μ' h0 fun a hw hz => hI3 a hw fun c' hc' => (hz c' hc').elim
    refine (sr2lnkrtEdPlJ_meets hj hdn hx HZ H v _ hv hG (by omega) hnw hjw
      (by omega)).mono le_rfl ?_
    rintro r μ'' ⟨hr, hy, hk⟩
    refine ⟨?_, ?_, fun a hw hf => ?_⟩
    · rw [hr, hs, List.length_append, Nat.add_assoc]
    · rw [hs]
      exact sr2lnkrtEdPlRecs_append (sr2lnkrtEdPlRecs_keepFr HZ hI2 le_rfl hk) hy
    · rw [hk a hw fun c' hz => by have := hf _ hz; omega, hI3 a hw hf]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost,
      Finset.sum_const, Finset.card_range, smul_eq_mul, sr2lnkrtEdPlRT]
    nlinarith

end Pl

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
# Kind RAM pe engine, generic fraction layer (`ModSr2LayNestedKindRamEf`)

Prefix `sr2lnkre`.
An estimator `min ⌊D Σ_{i<n} x_i⌋ cap` whose summands are exact fractions `x_i = a_i / b_i`
(`a_i, b_i ∈ ℕ`, `b_i ≥ 1`):

* `sr2lnkreF f j` folds the pairs `f 0, …, f (j−1)` into `(P, Q)` with
  `(P, Q) + (a, b) = (P b + a Q, Q b)`. `sr2lnkre_F_spec` gives `P/Q = Σ a_i/b_i` and `Q ≥ 1`.
  `sr2lnkre_F_le` gives `Q ≤ V^j` and `P ≤ j V^j` when `a_i, b_i ≤ V`.
* `sr2lnkreVal D cap f n = if D P < cap Q then D P / Q else cap`, and **`sr2lnkre_val_eq`**
  shows it equals `min ⌊D Σ a_i/b_i⌋₊ cap`.
* `sr2lnkrePair A C` = `(A, C)`, or `(0, 1)` when `C = 0`: the ratio `(A/c)/(C/c)` of two means
  over a common denominator `c` (`sr2lnkre_pair`).
* **`sr2lnkre_pe_eq`**: `Sr2lnkeData.pe = sr2lnkreVal D (D nA + 1) f nA` when every test ratio
  `testCm_i / Z_i` is `(f i).1 / (f i).2`.
* RAM: **`sr2lnkre_meets`**. The procedure `sr2lnkreBody iDiv` takes args `[n, X, D, cap]` with
  `a_i` at `X + 2i` and `b_i` at `X + 2i + 1`. It returns `sr2lnkreVal D cap f n`, leaves the
  memory unchanged, and takes at most `sr2lnkreT n cap` steps. Word:
  `(D + cap + 1)(n + 1)(V + 1)^{n+1} + space + 1 ≤ word`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Exact fraction sums -/

/-- One addition of a fraction. -/
def sr2lnkreStep (s x : ℕ × ℕ) : ℕ × ℕ := (s.1 * x.2 + x.1 * s.2, s.2 * x.2)

/-- The accumulated fraction of the first `j` pairs. -/
def sr2lnkreF (f : ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | j + 1 => sr2lnkreStep (sr2lnkreF f j) (f j)

theorem sr2lnkre_F_spec (f : ℕ → ℕ × ℕ) (hb : ∀ i, 0 < (f i).2) :
    ∀ j, 0 < (sr2lnkreF f j).2 ∧
      ((sr2lnkreF f j).1 : ℚ) / (sr2lnkreF f j).2 = ∑ i ∈ range j, ((f i).1 : ℚ) / (f i).2
  | 0 => by simp [sr2lnkreF]
  | j + 1 => by
    obtain ⟨h0, h1⟩ := sr2lnkre_F_spec f hb j
    have hb' := hb j
    refine ⟨by simp only [sr2lnkreF, sr2lnkreStep]; positivity, ?_⟩
    rw [sum_range_succ, ← h1]
    simp only [sr2lnkreF, sr2lnkreStep]
    have h0' : (0 : ℚ) < (sr2lnkreF f j).2 := by exact_mod_cast h0
    have hb'' : (0 : ℚ) < (f j).2 := by exact_mod_cast hb'
    push_cast
    field_simp


/-- **The capped estimator value** of the first `n` pairs. -/
def sr2lnkreVal (D cap : ℕ) (f : ℕ → ℕ × ℕ) (n : ℕ) : ℕ :=
  if D * (sr2lnkreF f n).1 < cap * (sr2lnkreF f n).2 then D * (sr2lnkreF f n).1 / (sr2lnkreF f n).2
  else cap

theorem sr2lnkre_val_eq (D cap : ℕ) (f : ℕ → ℕ × ℕ) (hb : ∀ i, 0 < (f i).2) (n : ℕ) :
    sr2lnkreVal D cap f n = min ⌊(D : ℚ) * ∑ i ∈ range n, ((f i).1 : ℚ) / (f i).2⌋₊ cap := by
  obtain ⟨h0, h1⟩ := sr2lnkre_F_spec f hb n
  rw [← h1]
  set P := (sr2lnkreF f n).1
  set Q := (sr2lnkreF f n).2
  have e : (D : ℚ) * (P / Q) = ((D * P : ℕ) : ℚ) / (Q : ℕ) := by push_cast; ring
  rw [e, Nat.floor_div_eq_div]
  unfold sr2lnkreVal
  split_ifs with h
  · have : D * P / Q < cap := (Nat.div_lt_iff_lt_mul h0).2 (by linarith [Nat.mul_comm cap Q])
    exact (min_eq_left this.le).symm
  · have : cap ≤ D * P / Q := (Nat.le_div_iff_mul_le h0).2 (by have := not_lt.1 h; linarith)
    exact (min_eq_right this).symm

/-- The ratio of two means over a common denominator, as a pair. -/
def sr2lnkrePair (A C : ℕ) : ℕ × ℕ := if C = 0 then (0, 1) else (A, C)

theorem sr2lnkre_pair_pos (A C : ℕ) : 0 < (sr2lnkrePair A C).2 := by
  unfold sr2lnkrePair; split_ifs <;> simp; omega

theorem sr2lnkre_pair {A C c : ℕ} (hc : 0 < c) :
    ((A : ℚ) / c) / ((C : ℚ) / c) = ((sr2lnkrePair A C).1 : ℚ) / (sr2lnkrePair A C).2 := by
  unfold sr2lnkrePair
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  split_ifs with h
  · subst h; simp
  · have : (C : ℚ) ≠ 0 := by exact_mod_cast h
    field_simp

/-- **The estimator of estimator data**, as a capped fraction sum. -/
theorem sr2lnkre_pe_eq (E : Sr2lnkeData) (nd rad : ℕ) (pre : List ℕ) (f : ℕ → ℕ × ℕ)
    (hb : ∀ i, 0 < (f i).2)
    (hv : ∀ i < E.nA, sr2lnkeTestCm (E.tst i) nd rad pre / E.Z nd rad i = ((f i).1 : ℚ) / (f i).2) :
    E.pe nd rad pre = sr2lnkreVal E.D (E.D * E.nA + 1) f E.nA := by
  rw [sr2lnkre_val_eq _ _ f hb]
  unfold Sr2lnkeData.pe Sr2lnkeData.potCm
  rw [sum_congr rfl fun i hi => hv i (mem_range.1 hi)]

/-! ## 2. The RAM procedure -/




/-- The word requirement. -/
def sr2lnkreW (n D cap V : ℕ) : ℕ := (D + cap + 1) * (n + 1) * (V + 1) ^ (n + 1)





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
# Shared-rows 2.8532298: kind RAM library, the tuple writer's donor records
(`ModSr2LayKindRamLibTupsRec`)

Prefix `sr2lkrt`. The generic tuple writer (see ModSr2LayKindRamLibTups) turns every
(edge, donor key) pair into one 8-word record `[τ, ρ, j', key, v', j, l, a]`, sorts the records,
and reads the child `L` lists and donor preimages off the sorted records.

* `sr2lkrtNorm W x`: `x` reduced into `[0, W)` by one correction (`−W ≤ x < 2W`);
  `sr2lkrt_key_val`: `(l − a + b : ZMod 2^w).val = sr2lkrtNorm (2^w) (l.val − a.val + b.val)`.
* `sr2lkrtEdgeBody` (args `[REC, lo, hi, LVAL, PH, cD, cP, W2, τ, ρ, j', v', j, a]`): for
  `c < hi − lo` writes `sr2lkrtRec … (LVAL[lo + c])` at `REC + 8c`, where the key is
  `sr2lkrtNorm W2 (l − PH[cD] + PH[cP])` (`sr2lkrtEdge_meets`, time `sr2lkrtEdgeT (hi − lo)`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The phase-shifted key -/

/-- One correction into `[0, W)`. -/
def sr2lkrtNorm (W x : ℤ) : ℤ := if x < 0 then x + W else if x < W then x else x - W

theorem sr2lkrt_norm_emod {W x : ℤ} (h1 : -W ≤ x) (h2 : x < 2 * W) :
    sr2lkrtNorm W x = x % W := by
  unfold sr2lkrtNorm
  split_ifs with ha hb
  · have e : (x + W + (-1) * W) % W = (x + W) % W := Int.add_mul_emod_self_right _ _ _
    rw [show x + W + (-1) * W = x by ring,
      Int.emod_eq_of_lt (a := x + W) (b := W) (by omega) (by omega)] at e
    omega
  · exact (Int.emod_eq_of_lt (a := x) (b := W) (by omega) hb).symm
  · have e : (x - W + 1 * W) % W = (x - W) % W := Int.add_mul_emod_self_right _ _ _
    rw [show x - W + 1 * W = x by ring,
      Int.emod_eq_of_lt (a := x - W) (b := W) (by omega) (by omega)] at e
    omega

theorem sr2lkrt_norm_range {W x : ℤ} (h1 : -W ≤ x) (h2 : x < 2 * W) (hW : 0 < W) :
    0 ≤ sr2lkrtNorm W x ∧ sr2lkrtNorm W x < W := by
  rw [sr2lkrt_norm_emod h1 h2]
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hW⟩

/-- **The shifted key** `l − a + b` in `ZMod 2^w`, by one correction. -/
theorem sr2lkrt_key_val {w : ℕ} (l a b : ZMod (2 ^ w)) :
    (((l - a + b).val : ℕ) : ℤ) =
      sr2lkrtNorm ((2 ^ w : ℕ) : ℤ) ((l.val : ℤ) - (a.val : ℤ) + (b.val : ℤ)) := by
  have hl : (l.val : ℤ) < ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast ZMod.val_lt l
  have ha : (a.val : ℤ) < ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast ZMod.val_lt a
  have hb : (b.val : ℤ) < ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast ZMod.val_lt b
  have h0 : (0 : ℤ) ≤ (l.val : ℤ) ∧ (0 : ℤ) ≤ (a.val : ℤ) ∧ (0 : ℤ) ≤ (b.val : ℤ) :=
    ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _⟩
  rw [sr2lkrt_norm_emod (by omega) (by omega)]
  have hc : (l - a + b : ZMod (2 ^ w)) =
      (((l.val : ℤ) - (a.val : ℤ) + (b.val : ℤ) : ℤ) : ZMod (2 ^ w)) := by
    push_cast
    simp
  rw [hc, ZMod.val_intCast]

/-! ## 2. The records of one edge -/

/-- The record `[τ, ρ, j', key, v', j, l, a]`. -/
def sr2lkrtRec (τ ρ j' key v' j l a : ℤ) : List ℤ := [τ, ρ, j', key, v', j, l, a]

/-- Args `[REC, lo, hi, LVAL, PH, cD, cP, W2, τ, ρ, j', v', j, a]`; locals `14` the phase
difference, `15` the counter, `16` the key `l`, `17` the shifted key, `18` the record address. -/
def sr2lkrtEdgeBody : Stmt :=
  .set 14 (M (v 4 +' v 6) -' M (v 4 +' v 5)) ;;
  Stmt.for 15 (v 2 -' v 1)
    (.set 16 (M (v 3 +' v 1 +' v 15)) ;;
     .set 17 (v 16 +' v 14) ;;
     .ite (v 17 <' k 0) (.set 17 (v 17 +' v 7))
       (.ite (v 17 <' v 7) .skip (.set 17 (v 17 -' v 7))) ;;
     .set 18 (v 0 +' k 8 *' v 15) ;;
     .store (v 18 +' k 0) (v 8) ;; .store (v 18 +' k 1) (v 9) ;; .store (v 18 +' k 2) (v 10) ;;
     .store (v 18 +' k 3) (v 17) ;; .store (v 18 +' k 4) (v 11) ;;
     .store (v 18 +' k 5) (v 12) ;; .store (v 18 +' k 6) (v 16) ;;
     .store (v 18 +' k 7) (v 13)) ;;
  .set 0 (k 0)

/-- Time of `sr2lkrtEdgeBody` for `n = hi − lo` records. -/
def sr2lkrtEdgeT (n : ℕ) : ℕ := 120 * n + 40

/-- The normalization step: `x := norm W x` (local `17`, `W` in local `7`). -/
theorem sr2lkrt_norm_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} {W x : ℤ}
    (h7 : loc 7 = W) (h17 : loc 17 = x) (hW : 0 < W) (h1 : -W ≤ x) (h2 : x < 2 * W)
    (hww : 2 * W ≤ lim.word) :
    Ends lim P d (.ite (v 17 <' k 0) (.set 17 (v 17 +' v 7))
        (.ite (v 17 <' v 7) .skip (.set 17 (v 17 -' v 7)))) ⟨loc, μ⟩ 12
      fun σ' => σ' = ⟨Function.update loc 17 (sr2lkrtNorm W x), μ⟩ := by
  have hx : |x| ≤ lim.word := by rw [abs_le]; constructor <;> omega
  refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) ?_ (by simp [Expr.cost, Cond.cost])
  · have hc' : x < 0 := by simpa [Cond.Holds, h17] using hc
    refine Ends.setLast ?_ ?_ (by simp [Expr.cost, Cond.cost])
    · simp [Expr.val, Op.eval, h17, h7, sr2lkrtNorm, hc']
    · simp [Expr.Safe, Expr.val, Op.eval, h17, h7, abs_le]; omega
  · have hc' : ¬ x < 0 := by simpa [Cond.Holds, h17] using hc
    refine Ends.iteLast (fun hc2 => ?_) (fun hc2 => ?_) ?_ (by simp [Expr.cost, Cond.cost])
    · have hc2' : x < W := by simpa [Cond.Holds, h17, h7] using hc2
      refine Ends.skip ?_
      have : sr2lkrtNorm W x = x := by simp [sr2lkrtNorm, hc', hc2']
      rw [this, ← h17, Function.update_eq_self]
    · have hc2' : ¬ x < W := by simpa [Cond.Holds, h17, h7] using hc2
      refine Ends.setLast ?_ ?_ (by simp [Expr.cost, Cond.cost])
      · simp [Expr.val, Op.eval, h17, h7, sr2lkrtNorm, hc', hc2']
      · simp [Expr.Safe, Expr.val, Op.eval, h17, h7, abs_le]; omega
    · simp [Cond.Safe, Expr.Safe, h17, h7, abs_le] <;> omega
  · simp [Cond.Safe, Expr.Safe, h17, abs_le] <;> omega

/-- Memory after writing the words `r` at `B …`. -/
def sr2lkrtUpd (μ : ℕ → ℤ) (B : ℕ) (r : List ℤ) : ℕ → ℤ :=
  fun x => if B ≤ x ∧ x < B + r.length then r.getD (x - B) 0 else μ x


/-- One store `M[loc 18 + i] := loc x`, followed by the rest. -/
theorem sr2lkrt_st1 {lim : Limits} {P : Program} {d : ℕ} {loc m : ℕ → ℤ} {B T : ℕ} {s : Stmt}
    {Q : State → Prop} (i x : ℕ) (hB : loc 18 = B) (hsp : B + i < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hx : |loc x| ≤ lim.word)
    (h : Ends lim P d s ⟨loc, Function.update m (B + i) (loc x)⟩ (T - 6) Q) (hT : 6 ≤ T) :
    Ends lim P d (.store (v 18 +' k i) (v x) ;; s) ⟨loc, m⟩ T Q := by
  have hB0 : (0 : ℤ) ≤ B := Nat.cast_nonneg _
  have hBs : (B : ℤ) + i < lim.space := by exact_mod_cast hsp
  have hi0 : (0 : ℤ) ≤ i := Nat.cast_nonneg _
  refine Ends.storeThen ?_ ⟨?_, ?_, ?_⟩ (by simp [Expr.cost]; omega)
  · have : (v 18 +' k i).val ⟨loc, m⟩ = ((B + i : ℕ) : ℤ) := by simp [Expr.val, Op.eval, hB]
    rw [this, Int.toNat_natCast]
    exact h.mono (by simp [Expr.cost]; omega) fun _ h => h
  · simp [Expr.Safe, Expr.val, Op.eval, hB, abs_le] <;> omega
  · simpa [Expr.Safe] using hx
  · simp only [Limits.Addr, Expr.val, Op.eval, hB]; constructor <;> push_cast <;> omega

/-- The last store `M[loc 18 + i] := loc x`. -/
theorem sr2lkrt_st1Last {lim : Limits} {P : Program} {d : ℕ} {loc m : ℕ → ℤ} {B T : ℕ}
    {Q : State → Prop} (i x : ℕ) (hB : loc 18 = B) (hsp : B + i < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hx : |loc x| ≤ lim.word)
    (h : Q ⟨loc, Function.update m (B + i) (loc x)⟩) (hT : 6 ≤ T) :
    Ends lim P d (.store (v 18 +' k i) (v x)) ⟨loc, m⟩ T Q := by
  have hB0 : (0 : ℤ) ≤ B := Nat.cast_nonneg _
  have hBs : (B : ℤ) + i < lim.space := by exact_mod_cast hsp
  have hi0 : (0 : ℤ) ≤ i := Nat.cast_nonneg _
  refine Ends.storeLast ?_ ⟨?_, ?_, ?_⟩ (by simp [Expr.cost]; omega)
  · have : (v 18 +' k i).val ⟨loc, m⟩ = ((B + i : ℕ) : ℤ) := by simp [Expr.val, Op.eval, hB]
    rw [this, Int.toNat_natCast]
    exact h
  · simp [Expr.Safe, Expr.val, Op.eval, hB, abs_le] <;> omega
  · simpa [Expr.Safe] using hx
  · simp only [Limits.Addr, Expr.val, Op.eval, hB]; constructor <;> push_cast <;> omega

set_option maxHeartbeats 2000000 in
/-- The eight stores of a record at `B = loc 18`. -/
theorem sr2lkrt_store8_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} {B : ℕ}
    (hB : loc 18 = B) (hsp : B + 8 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hv : ∀ i ∈ [8, 9, 10, 17, 11, 12, 16, 13], |loc i| ≤ lim.word) :
    Ends lim P d (.store (v 18 +' k 0) (v 8) ;; .store (v 18 +' k 1) (v 9) ;;
        .store (v 18 +' k 2) (v 10) ;; .store (v 18 +' k 3) (v 17) ;;
        .store (v 18 +' k 4) (v 11) ;; .store (v 18 +' k 5) (v 12) ;;
        .store (v 18 +' k 6) (v 16) ;; .store (v 18 +' k 7) (v 13)) ⟨loc, μ⟩ 60
      fun σ' => σ' = ⟨loc, sr2lkrtUpd μ B
        [loc 8, loc 9, loc 10, loc 17, loc 11, loc 12, loc 16, loc 13]⟩ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hv
  obtain ⟨h8, h9, h10, h17, h11, h12, h16, h13⟩ := hv
  refine sr2lkrt_st1 0 8 hB (by omega) hsw h8 ?_ (by omega)
  refine sr2lkrt_st1 1 9 hB (by omega) hsw h9 ?_ (by omega)
  refine sr2lkrt_st1 2 10 hB (by omega) hsw h10 ?_ (by omega)
  refine sr2lkrt_st1 3 17 hB (by omega) hsw h17 ?_ (by omega)
  refine sr2lkrt_st1 4 11 hB (by omega) hsw h11 ?_ (by omega)
  refine sr2lkrt_st1 5 12 hB (by omega) hsw h12 ?_ (by omega)
  refine sr2lkrt_st1 6 16 hB (by omega) hsw h16 ?_ (by omega)
  refine sr2lkrt_st1Last 7 13 hB (by omega) hsw h13 ?_ (by omega)
  simp only [State.mk.injEq, true_and]
  funext x
  by_cases hx : B ≤ x ∧ x < B + 8
  · obtain ⟨i, rfl⟩ : ∃ i, x = B + i := ⟨x - B, by omega⟩
    have hi : i < 8 := by omega
    interval_cases i <;> simp [sr2lkrtUpd, Function.update_apply]
  · have hx' : ¬ (B ≤ x ∧ x < B + 8) := hx
    simp only [sr2lkrtUpd, List.length_cons, List.length_nil, Function.update_apply,
      show x ≠ B + 0 by omega, show x ≠ B + 1 by omega, show x ≠ B + 2 by omega,
      show x ≠ B + 3 by omega, show x ≠ B + 4 by omega, show x ≠ B + 5 by omega,
      show x ≠ B + 6 by omega, show x ≠ B + 7 by omega, if_false]
    rw [if_neg (by simpa using hx')]

/-- The arguments of `sr2lkrtEdgeBody`. -/
def sr2lkrtEdgeArgs (REC lo hi LVAL PH cD cP : ℕ) (W τ ρ j' v' j a : ℤ) : List ℤ :=
  [(REC : ℤ), (lo : ℤ), (hi : ℤ), (LVAL : ℤ), (PH : ℤ), (cD : ℤ), (cP : ℤ), W, τ, ρ, j', v', j, a]

set_option maxHeartbeats 8000000 in
/-- **The records of one edge**: record `c < hi − lo` at `REC + 8c` is
`[τ, ρ, j', norm (l_c − pD + pP), v', j, l_c, a]` with `l_c = LVAL[lo + c]`. -/
theorem sr2lkrtEdge_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lkrtEdgeBody) {μ : ℕ → ℤ} {REC lo hi LVAL PH cD cP : ℕ}
    {W τ ρ j' v' j a pD pP : ℤ} {lv : ℕ → ℤ}
    (hW : 0 < W) (h2W : 2 * W ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hlo : lo ≤ hi) (hLV : LVAL + hi ≤ REC) (hRs : REC + 8 * (hi - lo) ≤ lim.space)
    (hlv : ∀ c < hi - lo, μ (LVAL + lo + c) = lv c ∧ 0 ≤ lv c ∧ lv c < W)
    (hPD : μ (PH + cD) = pD) (hPP : μ (PH + cP) = pP) (hpd : 0 ≤ pD ∧ pD < W)
    (hpp : 0 ≤ pP ∧ pP < W) (hPHs : PH + cD < lim.space ∧ PH + cP < lim.space)
    (hpay : ∀ x ∈ [τ, ρ, j', v', j, a], |x| ≤ lim.word) :
    Meets lim P p d (sr2lkrtEdgeArgs REC lo hi LVAL PH cD cP W τ ρ j' v' j a) μ
      (sr2lkrtEdgeT (hi - lo)) fun r μ' => r = 0 ∧
        (∀ c < hi - lo, ∀ f < 8, μ' (REC + 8 * c + f) =
          (sr2lkrtRec τ ρ j' (sr2lkrtNorm W (lv c - pD + pP)) v' j (lv c) a).getD f 0) ∧
        (∀ x, x < REC ∨ REC + 8 * (hi - lo) ≤ x → μ' x = μ x) := by
  refine Meets.of_body hp ?_
  unfold sr2lkrtEdgeBody sr2lkrtEdgeT
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hpay
  obtain ⟨hτ, hρ, hj', hv', hj, ha⟩ := hpay
  set n := hi - lo with hn
  set A := sr2lkrtEdgeArgs REC lo hi LVAL PH cD cP W τ ρ j' v' j a ++ [pP - pD] with hA
  set R : ℕ → List ℤ := fun c =>
    sr2lkrtRec τ ρ j' (sr2lkrtNorm W (lv c - pD + pP)) v' j (lv c) a with hR
  have hs0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hRECs : (REC : ℤ) + 8 * (n : ℤ) ≤ lim.space := by exact_mod_cast hRs
  have hhiR : (hi : ℤ) ≤ REC := by exact_mod_cast (show hi ≤ REC by omega)
  have hnz : ((hi : ℤ) - (lo : ℤ)) = (n : ℤ) := by omega
  let I : ℕ → State → Prop := fun c σ => ∃ (loc μc : ℕ → ℤ), σ = ⟨loc, μc⟩ ∧
    (∀ i < 15, loc i = A.getD i 0) ∧
    (∀ c' < c, ∀ f < 8, μc (REC + 8 * c' + f) = (R c').getD f 0) ∧
    (∀ x, x < REC ∨ REC + 8 * c ≤ x → μc x = μ x)
  have hF : ∀ i < 14, (frame (sr2lkrtEdgeArgs REC lo hi LVAL PH cD cP W τ ρ j' v' j a)) i =
      A.getD i 0 := by
    intro i hi
    simp only [frame, hA, sr2lkrtEdgeArgs]
    interval_cases i <;> rfl
  refine Ends.setThen ?_ ?_ (by simp [Expr.cost])
  swap
  · simp [Expr.Safe, Expr.val, Op.eval, frame, sr2lkrtEdgeArgs, hPD, hPP, Limits.Addr, abs_le]
    refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ⟨⟨by omega, by omega⟩, by omega⟩, by omega,
      by omega⟩
  have hdl : (M (v 4 +' v 6) -' M (v 4 +' v 5)).val
      ⟨frame (sr2lkrtEdgeArgs REC lo hi LVAL PH cD cP W τ ρ j' v' j a), μ⟩ = pP - pD := by
    simp [Expr.val, Op.eval, frame, sr2lkrtEdgeArgs, hPD, hPP]
  rw [hdl]
  refine Ends.next (110 * n + 20)
    (Ends.forVar I n (fun _ => 100) ?start ?round ?done ?bound
      (by omega) (by simp [Expr.cost, Finset.sum_const]; omega)) (by simp [Expr.cost]; omega)
  case start =>
    refine ⟨_, μ, rfl, fun i hi => ?_, fun c' hc' => absurd hc' (by omega), fun _ _ => rfl⟩
    simp only [Function.update_apply]
    rw [if_neg (by omega)]
    by_cases h14 : i = 14
    · subst h14; simp [hA, sr2lkrtEdgeArgs]
    · rw [if_neg h14]; exact hF i (by omega)
  case bound =>
    rintro c σ hc - ⟨loc, μc, rfl, hl, -⟩
    have h1 := hl 1 (by norm_num)
    have h2 := hl 2 (by norm_num)
    simp only [hA, sr2lkrtEdgeArgs] at h1 h2
    refine ⟨⟨trivial, ?_, ?_⟩, ?_⟩
    · simp [Expr.Safe, h1, h2, abs_le] <;> omega
    · simp [Expr.Safe, h1, h2, abs_le] <;> omega
    · simp [Expr.val, Op.eval, h1, h2] <;> omega
  case done =>
    rintro σ - ⟨loc, μc, rfl, hl, hrec, hfr⟩
    refine Ends.setLast ⟨rfl, hrec, hfr⟩ (by simp [Expr.Safe]; omega) (by simp [Expr.cost]; omega)
  case round =>
    rintro c σ hc hc15 ⟨loc, μc, rfl, hl, hrec, hfr⟩
    replace hc15 : loc 15 = c := hc15
    have hlc := hlv c (by omega)
    have g : ∀ i, i < 15 → loc i = A.getD i 0 := hl
    have l0 := g 0 (by norm_num); have l1 := g 1 (by norm_num); have l3 := g 3 (by norm_num)
    have l7 := g 7 (by norm_num); have l8 := g 8 (by norm_num); have l9 := g 9 (by norm_num)
    have l10 := g 10 (by norm_num); have l11 := g 11 (by norm_num)
    have l12 := g 12 (by norm_num); have l13 := g 13 (by norm_num)
    have l14 := g 14 (by norm_num)
    simp only [hA, sr2lkrtEdgeArgs, List.getD_eq_getElem?_getD, List.getElem?_append_left,
      List.length_cons, List.length_nil] at l0 l1 l3 l7 l8 l9 l10 l11 l12 l13 l14
    simp at l0 l1 l3 l7 l8 l9 l10 l11 l12 l13 l14
    have hc' : (c : ℤ) < n := by exact_mod_cast hc
    have haddr : μc (LVAL + lo + c) = lv c := by
      rw [hfr _ (Or.inl (by omega))]; exact hlc.1
    -- l := LVAL[lo + c]
    refine Ends.setThen ?_ ?_ (by simp [Expr.cost])
    swap
    · simp [Expr.Safe, Expr.val, Op.eval, l3, l1, hc15, Limits.Addr, abs_le]
      refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega, by omega⟩
    have e16 : (M (v 3 +' v 1 +' v 15)).val ⟨loc, μc⟩ = lv c := by
      simp only [Expr.val, Op.eval, l3, l1, hc15]
      rw [show ((LVAL : ℤ) + (lo : ℤ) + (c : ℤ)).toNat = LVAL + lo + c by omega, haddr]
    rw [e16]
    -- x := l + dlt
    refine Ends.setThen ?_ ?_ (by simp [Expr.cost])
    swap
    · simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, l14, abs_le]; omega
    have e17 : (v 16 +' v 14).val ⟨Function.update loc 16 (lv c), μc⟩ = lv c - pD + pP := by
      simp [Expr.val, Op.eval, Function.update_apply, l14]; ring
    rw [e17]
    refine Ends.pieceThen (sr2lkrt_norm_ends (W := W) (x := lv c - pD + pP)
      (by simp [Function.update_apply, l7]) (by simp) hW (by omega) (by omega) h2W)
      (fun σ' hσ' => ?_) (by simp [Expr.cost])
    subst hσ'
    set kc := sr2lkrtNorm W (lv c - pD + pP) with hkc
    have hkr := sr2lkrt_norm_range (W := W) (x := lv c - pD + pP) (by omega) (by omega) hW
    refine Ends.setThen ?_ ?_ (by simp [Expr.cost])
    swap
    · simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, l0, hc15, abs_le]
      omega
    have e18 : (v 0 +' k 8 *' v 15).val ⟨Function.update (Function.update (Function.update loc
        16 (lv c)) 17 (lv c - pD + pP)) 17 kc, μc⟩ = ((REC + 8 * c : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, Function.update_apply, l0, hc15]
    rw [e18]
    refine (sr2lkrt_store8_ends (B := REC + 8 * c) (by simp) (by omega) hsw ?_).mono
      (by simp [Expr.cost]) fun σ' hσ' => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      simp only [Function.update_apply, l8, l9, l10, l11, l12, l13]
      simp [abs_le] at *
      omega
    subst hσ'
    refine ⟨by simp [hc15], _, _, rfl, fun i hi => ?_, fun c' hc' f hf => ?_, fun x hx => ?_⟩
    · simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
      exact hl i hi
    · simp only [sr2lkrtUpd, List.length_cons, List.length_nil]
      by_cases hcc : c' = c
      · subst hcc
        rw [if_pos (by omega)]
        rw [show REC + 8 * c' + f - (REC + 8 * c') = f by omega]
        interval_cases f <;> simp [Function.update_apply, l8, l9, l10, l11, l12, l13, hR,
          sr2lkrtRec, hkc]
      · rw [if_neg (by omega)]
        exact hrec c' (by omega) f hf
    · simp only [sr2lkrtUpd, List.length_cons, List.length_nil]
      rw [if_neg (by omega)]
      exact hfr x (by omega)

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
# Shared-rows 2.8532298: kind RAM library, the donor records of all edges
(`ModSr2LayKindRamLibTupsRecs`)

Prefix `sr2lkrt`. `sr2lkrtRecsBody iE` (args `[nE, EDG, LOFF, LVAL, numJ, PH, W, REC]`): for every
edge `q < nE` of the labelled edge table (9 words `(v', j, v, a, τ, ρ, j', cD, cP)` at
`EDG + 9q`), the donor slice `[lo, hi) = [L_OFF[v'·numJ + j], L_OFF[v'·numJ + j + 1])` is turned
into records by `sr2lkrtEdgeBody` (procedure `iE`) at `REC + 8·(S q + c)`, `S q` the number of
records of the edges before `q`. Returns `S nE` (`sr2lkrtRecs_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Args `[nE, EDG, LOFF, LVAL, numJ, PH, W, REC]`; locals `8 q, 9 cnt, 10 base, 11 v', 12 j,
13 lo, 14 hi, 15` (ignored). -/
def sr2lkrtRecsBody (iE : ℕ) : Stmt :=
  .set 9 (k 0) ;;
  Stmt.for 8 (v 0)
    (.set 10 (v 1 +' k 9 *' v 8) ;;
     .set 11 (M (v 10)) ;; .set 12 (M (v 10 +' k 1)) ;;
     .set 13 (M (v 2 +' v 11 *' v 4 +' v 12)) ;;
     .set 14 (M (v 2 +' v 11 *' v 4 +' v 12 +' k 1)) ;;
     .call iE [v 7 +' k 8 *' v 9, v 13, v 14, v 3, v 5, M (v 10 +' k 7), M (v 10 +' k 8), v 6,
       M (v 10 +' k 4), M (v 10 +' k 5), M (v 10 +' k 6), v 11, v 12, M (v 10 +' k 3)] 15 ;;
     .set 9 (v 9 +' v 14 -' v 13)) ;;
  .set 0 (v 9)

/-- Records before edge `q`. -/
def sr2lkrtS (n : ℕ → ℕ) (q : ℕ) : ℕ := ∑ q' ∈ Finset.range q, n q'

theorem sr2lkrtS_succ (n : ℕ → ℕ) (q : ℕ) : sr2lkrtS n (q + 1) = sr2lkrtS n q + n q :=
  Finset.sum_range_succ _ _

theorem sr2lkrtS_mono (n : ℕ → ℕ) {q q' : ℕ} (h : q ≤ q') : sr2lkrtS n q ≤ sr2lkrtS n q' :=
  Finset.sum_le_sum_of_subset (by intro x hx; simp at hx ⊢; omega)

/-- Time of `sr2lkrtRecsBody`. -/
def sr2lkrtRecsT (nE tot : ℕ) : ℕ := 450 * nE + 120 * tot + 20

/-- The record `c` of edge `q`. -/
def sr2lkrtRecOf (ed : ℕ → ℕ → ℕ) (lo : ℕ → ℕ) (lv ph : ℕ → ℤ) (W : ℤ) (q c : ℕ) : List ℤ :=
  sr2lkrtRec (ed q 4) (ed q 5) (ed q 6)
    (sr2lkrtNorm W (lv (lo q + c) - ph (ed q 7) + ph (ed q 8))) (ed q 0) (ed q 1)
    (lv (lo q + c)) (ed q 3)

/-- The slot address `L_OFF + v'·numJ + j` (and `+ 1`) from locals `2, 4, 11, 12`. -/
theorem sr2lkrt_lofs {lim : Limits} {σ : State} {L a b nJ : ℕ} (h2 : σ.loc 2 = L)
    (h4 : σ.loc 4 = nJ) (h11 : σ.loc 11 = a) (h12 : σ.loc 12 = b)
    (hs : L + a * nJ + b + 1 < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    (M (v 2 +' v 11 *' v 4 +' v 12)).Safe lim σ ∧
      (v 2 +' v 11 *' v 4 +' v 12).val σ = ((L + a * nJ + b : ℕ) : ℤ) ∧
      (M (v 2 +' v 11 *' v 4 +' v 12 +' k 1)).Safe lim σ ∧
      (v 2 +' v 11 *' v 4 +' v 12 +' k 1).val σ = ((L + a * nJ + b + 1 : ℕ) : ℤ) := by
  generalize hm : a * nJ = m at hs
  have hm' : (a : ℤ) * (nJ : ℤ) = (m : ℤ) := by rw [← hm]; push_cast; ring
  have hs' : (L : ℤ) + m + b + 1 < lim.space := by exact_mod_cast hs
  have h0 : (0 : ℤ) ≤ L ∧ (0 : ℤ) ≤ m ∧ (0 : ℤ) ≤ b ∧ (0 : ℤ) ≤ a ∧ (0 : ℤ) ≤ nJ :=
    ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _,
      Nat.cast_nonneg _⟩
  have e1 : (v 2 +' v 11 *' v 4 +' v 12).val σ = (L : ℤ) + m + b := by
    simp only [Expr.val, Op.eval, h2, h4, h11, h12, hm']
  have e2 : (v 2 +' v 11 *' v 4 +' v 12 +' k 1).val σ = (L : ℤ) + m + b + 1 := by
    simp only [Expr.val, Op.eval, h2, h4, h11, h12, hm']; push_cast; ring
  have sf : (v 2 +' v 11 *' v 4 +' v 12).Safe lim σ := by
    refine ⟨⟨trivial, ⟨trivial, trivial, ?_⟩, ?_⟩, trivial, ?_⟩
    · simp only [Expr.val, Op.eval, h4, h11, hm', abs_le]; constructor <;> omega
    · simp only [Expr.val, Op.eval, h2, h4, h11, hm', abs_le]; constructor <;> omega
    · show |Expr.val σ (v 2 +' v 11 *' v 4 +' v 12)| ≤ lim.word
      rw [e1, abs_le]; constructor <;> omega
  refine ⟨⟨sf, ?_⟩, by rw [e1]; push_cast; ring, ⟨⟨sf, ?_, ?_⟩, ?_⟩, by rw [e2]; push_cast; ring⟩
  · rw [e1]; constructor <;> omega
  · simp [Expr.Safe, abs_le]; omega
  · show |Expr.val σ (v 2 +' v 11 *' v 4 +' v 12 +' k 1)| ≤ lim.word
    rw [e2, abs_le]; constructor <;> omega
  · rw [e2]; constructor <;> omega

set_option maxHeartbeats 16000000 in
/-- **The donor records of all edges.** -/
theorem sr2lkrtRecs_meets {lim : Limits} {P : Program} {p iE d : ℕ}
    (hp : P[p]? = some (sr2lkrtRecsBody iE)) (hE : P[iE]? = some sr2lkrtEdgeBody)
    (hd : d + 1 < lim.depth) {μ : ℕ → ℤ} {nE EDG LOFF LVAL numJ PH REC : ℕ} {W : ℤ}
    (ed : ℕ → ℕ → ℕ) (lo hi : ℕ → ℕ) (lv ph : ℕ → ℤ)
    (hW : 0 < W) (h2W : 2 * W ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hEDG : EDG + 9 * nE ≤ REC)
    (hed : ∀ q < nE, ∀ f < 9, μ (EDG + 9 * q + f) = (ed q f : ℤ) ∧ (ed q f : ℤ) ≤ lim.word)
    (hL : ∀ q < nE, μ (LOFF + ed q 0 * numJ + ed q 1) = (lo q : ℤ) ∧
      μ (LOFF + ed q 0 * numJ + ed q 1 + 1) = (hi q : ℤ) ∧ lo q ≤ hi q ∧
      LOFF + ed q 0 * numJ + ed q 1 + 1 < REC ∧ LVAL + hi q ≤ REC)
    (hlv : ∀ q < nE, ∀ c < hi q - lo q,
      μ (LVAL + lo q + c) = lv (lo q + c) ∧ 0 ≤ lv (lo q + c) ∧ lv (lo q + c) < W)
    (hph : ∀ q < nE, ∀ f ∈ [7, 8], μ (PH + ed q f) = ph (ed q f) ∧ 0 ≤ ph (ed q f) ∧
      ph (ed q f) < W ∧ PH + ed q f < REC)
    (hRs : REC + 8 * sr2lkrtS (fun q => hi q - lo q) nE ≤ lim.space) :
    Meets lim P p d [(nE : ℤ), (EDG : ℤ), (LOFF : ℤ), (LVAL : ℤ), (numJ : ℤ), (PH : ℤ), W,
        (REC : ℤ)] μ (sr2lkrtRecsT nE (sr2lkrtS (fun q => hi q - lo q) nE)) fun r μ' =>
      r = (sr2lkrtS (fun q => hi q - lo q) nE : ℤ) ∧
      (∀ q < nE, ∀ c < hi q - lo q, ∀ f < 8,
        μ' (REC + 8 * (sr2lkrtS (fun q => hi q - lo q) q + c) + f) =
          (sr2lkrtRecOf ed lo lv ph W q c).getD f 0) ∧
      (∀ x, x < REC ∨ REC + 8 * sr2lkrtS (fun q => hi q - lo q) nE ≤ x → μ' x = μ x) := by
  refine Meets.of_body hp ?_
  unfold sr2lkrtRecsBody sr2lkrtRecsT
  set n : ℕ → ℕ := fun q => hi q - lo q with hn
  set A : List ℤ := [(nE : ℤ), (EDG : ℤ), (LOFF : ℤ), (LVAL : ℤ), (numJ : ℤ), (PH : ℤ), W,
    (REC : ℤ)] with hA
  have hs0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hRECs : (REC : ℤ) ≤ lim.space := by
    have : REC ≤ lim.space := by omega
    exact_mod_cast this
  have hSle : ∀ q ≤ nE, sr2lkrtS n q ≤ sr2lkrtS n nE := fun q hq => sr2lkrtS_mono n hq
  let I : ℕ → State → Prop := fun q σ => ∃ (loc μc : ℕ → ℤ), σ = ⟨loc, μc⟩ ∧
    (∀ i < 8, loc i = A.getD i 0) ∧ loc 9 = (sr2lkrtS n q : ℤ) ∧
    (∀ q' < q, ∀ c < n q', ∀ f < 8, μc (REC + 8 * (sr2lkrtS n q' + c) + f) =
      (sr2lkrtRecOf ed lo lv ph W q' c).getD f 0) ∧
    (∀ x, x < REC ∨ REC + 8 * sr2lkrtS n q ≤ x → μc x = μ x)
  refine Ends.setThen ?_ (by simp [Expr.Safe]; omega) (by simp [Expr.cost] <;> omega)
  refine Ends.next (430 * nE + 120 * sr2lkrtS n nE + 14)
    (Ends.forVar I nE (fun q => 400 + 120 * n q) ?start ?round ?done ?bound
      (by omega) (by simp only [Expr.cost, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, smul_eq_mul, sr2lkrtS, ← Finset.mul_sum]; omega))
    (by simp [Expr.cost]; omega)
  case start =>
    refine ⟨_, μ, rfl, fun i hi => ?_, by simp [sr2lkrtS], fun q' hq' => absurd hq' (by omega),
      fun _ _ => rfl⟩
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega)]
    simp only [frame, hA]
  case bound =>
    rintro q σ hq - ⟨loc, μc, rfl, hl, -⟩
    have h0 := hl 0 (by norm_num)
    simp only [hA] at h0
    refine ⟨?_, ?_⟩
    · simp [Expr.Safe, h0, abs_le] <;> omega
    · simp [Expr.val, h0]
  case done =>
    rintro σ - ⟨loc, μc, rfl, hl, h9, hrec, hfr⟩
    refine Ends.setLast ⟨by simp [Expr.val, h9], hrec, hfr⟩ (by
      simp [Expr.Safe, h9, abs_le] <;> omega) (by simp [Expr.cost] <;> omega)
  case round =>
    rintro q σ hq hq8 ⟨loc, μc, rfl, hl, h9, hrec, hfr⟩
    replace hq8 : loc 8 = q := hq8
    have hnq : n q = hi q - lo q := rfl
    have l1 := hl 1 (by norm_num); have l2 := hl 2 (by norm_num); have l3 := hl 3 (by norm_num)
    have l4 := hl 4 (by norm_num); have l5 := hl 5 (by norm_num); have l6 := hl 6 (by norm_num)
    have l7 := hl 7 (by norm_num)
    simp only [hA, List.getD_eq_getElem?_getD] at l1 l2 l3 l4 l5 l6 l7
    simp at l1 l2 l3 l4 l5 l6 l7
    have hSq := hSle (q + 1) (by omega)
    rw [sr2lkrtS_succ] at hSq
    obtain ⟨hlo, hhi, hlh, hLa, hLV⟩ := hL q hq
    have ge : ∀ f < 9, μc (EDG + 9 * q + f) = (ed q f : ℤ) ∧ (ed q f : ℤ) ≤ lim.word := by
      intro f hf
      rw [hfr _ (Or.inl (by omega))]
      exact hed q hq f hf
    have hEq : (EDG : ℤ) + 9 * q + 9 ≤ REC := by
      have : EDG + 9 * q + 9 ≤ REC := by omega
      exact_mod_cast this
    have hq' : (q : ℤ) < nE := by exact_mod_cast hq
    -- base := EDG + 9q
    refine Ends.setThen ?_ ?_ (by simp [Expr.cost] <;> omega)
    swap
    · simp [Expr.Safe, Expr.val, Op.eval, l1, hq8, abs_le]; omega
    have eb : (v 1 +' k 9 *' v 8).val ⟨loc, μc⟩ = ((EDG + 9 * q : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, l1, hq8]
    rw [eb]
    set lc1 := Function.update loc 10 ((EDG + 9 * q : ℕ) : ℤ) with hlc1
    have m10 : lc1 10 = ((EDG + 9 * q : ℕ) : ℤ) := by simp [hlc1]
    have rd : ∀ f < 9, ∀ lc : ℕ → ℤ, lc 10 = ((EDG + 9 * q : ℕ) : ℤ) →
        (M (v 10 +' k f)).val ⟨lc, μc⟩ = (ed q f : ℤ) ∧ (M (v 10 +' k f)).Safe lim ⟨lc, μc⟩ := by
      intro f hf lc h10
      have hfz : (f : ℤ) < 9 := by exact_mod_cast hf
      have hv : (v 10 +' k f).val ⟨lc, μc⟩ = ((EDG + 9 * q + f : ℕ) : ℤ) := by
        simp [Expr.val, Op.eval, h10]
      refine ⟨?_, ?_⟩
      · simp only [Expr.val, Op.eval, h10]
        rw [show (((EDG + 9 * q : ℕ) : ℤ) + (f : ℤ)).toNat = EDG + 9 * q + f by omega]
        exact (ge f hf).1
      refine ⟨⟨trivial, ?_, ?_⟩, ?_⟩
      · simp [Expr.Safe, abs_le]; omega
      · simp [Expr.Safe, Expr.val, h10, abs_le]; push_cast; omega
      · rw [hv]; simp only [Limits.Addr]; push_cast; constructor <;> omega
    have rd0 : (M (v 10)).val ⟨lc1, μc⟩ = (ed q 0 : ℤ) ∧ (M (v 10)).Safe lim ⟨lc1, μc⟩ := by
      have hv : (v 10).val ⟨lc1, μc⟩ = ((EDG + 9 * q + 0 : ℕ) : ℤ) := by simp [Expr.val, m10]
      refine ⟨?_, trivial, ?_⟩
      · simp only [Expr.val, m10]
        rw [show (((EDG + 9 * q : ℕ) : ℤ)).toNat = EDG + 9 * q + 0 by omega]
        exact (ge 0 (by omega)).1
      rw [hv]; simp only [Limits.Addr]; push_cast; constructor <;> omega
    refine Ends.setThen ?_ rd0.2 (by simp [Expr.cost] <;> omega)
    rw [rd0.1]
    set lc2 := Function.update lc1 11 (ed q 0 : ℤ) with hlc2
    have r1 := rd 1 (by norm_num) lc2 (by simp [hlc2, m10])
    refine Ends.setThen ?_ r1.2 (by simp [Expr.cost] <;> omega)
    rw [r1.1]
    set lc3 := Function.update lc2 12 (ed q 1 : ℤ) with hlc3
    have g3 : ∀ i, i < 8 → lc3 i = loc i := by
      intro i hi; simp only [hlc3, hlc2, hlc1, Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have e11 : lc3 11 = (ed q 0 : ℤ) := by simp [hlc3, hlc2]
    have e12 : lc3 12 = (ed q 1 : ℤ) := by simp [hlc3]
    have ed0 := (ge 0 (by omega)).2
    have ed1 := (ge 1 (by omega)).2
    have hLaz : ((LOFF + ed q 0 * numJ + ed q 1 : ℕ) : ℤ) + 1 < lim.space := by
      have : LOFF + ed q 0 * numJ + ed q 1 + 1 < lim.space := by omega
      exact_mod_cast this
    have hLm : μc (LOFF + ed q 0 * numJ + ed q 1) = lo q := by
      rw [hfr _ (Or.inl (by omega))]; exact hlo
    have hLm1 : μc (LOFF + ed q 0 * numJ + ed q 1 + 1) = hi q := by
      rw [hfr _ (Or.inl (by omega))]; exact hhi
    have hmulw : ((ed q 0 * numJ : ℕ) : ℤ) ≤ lim.word := by
      have : ed q 0 * numJ ≤ LOFF + ed q 0 * numJ + ed q 1 := by omega
      have : ((ed q 0 * numJ : ℕ) : ℤ) ≤ lim.space := by
        have : ed q 0 * numJ ≤ lim.space := by omega
        exact_mod_cast this
      omega
    have LS3 := sr2lkrt_lofs (lim := lim) (σ := ⟨lc3, μc⟩) (L := LOFF) (a := ed q 0)
      (b := ed q 1) (nJ := numJ) (by simp [g3 2 (by norm_num), l2])
      (by simp [g3 4 (by norm_num), l4]) e11 e12 (by omega) hsw
    refine Ends.setThen ?_ LS3.1 (by simp [Expr.cost] <;> omega)
    have v13 : (M (v 2 +' v 11 *' v 4 +' v 12)).val ⟨lc3, μc⟩ = lo q := by
      show μc ((v 2 +' v 11 *' v 4 +' v 12).val ⟨lc3, μc⟩).toNat = _
      rw [LS3.2.1, Int.toNat_natCast, hLm]
    rw [v13]
    set lc4 := Function.update lc3 13 (lo q : ℤ) with hlc4
    have g4 : ∀ i, i < 8 → lc4 i = loc i := fun i hi => by
      simp only [hlc4, Function.update_apply]; rw [if_neg (by omega)]; exact g3 i hi
    have LS4 := sr2lkrt_lofs (lim := lim) (σ := ⟨lc4, μc⟩) (L := LOFF) (a := ed q 0)
      (b := ed q 1) (nJ := numJ) (by simp [g4 2 (by norm_num), l2])
      (by simp [g4 4 (by norm_num), l4]) (by simp [hlc4, e11]) (by simp [hlc4, e12])
      (by omega) hsw
    refine Ends.setThen ?_ LS4.2.2.1 (by simp [Expr.cost] <;> omega)
    have v14 : (M (v 2 +' v 11 *' v 4 +' v 12 +' k 1)).val ⟨lc4, μc⟩ = hi q := by
      show μc ((v 2 +' v 11 *' v 4 +' v 12 +' k 1).val ⟨lc4, μc⟩).toNat = _
      rw [LS4.2.2.2, Int.toNat_natCast, hLm1]
    rw [v14]
    set lc5 := Function.update lc4 14 (hi q : ℤ) with hlc5
    have g5 : ∀ i, i < 8 → lc5 i = loc i := fun i hi => by
      simp only [hlc5, Function.update_apply]; rw [if_neg (by omega)]; exact g4 i hi
    have f9 : lc5 9 = (sr2lkrtS n q : ℤ) := by
      simp [hlc5, hlc4, hlc3, hlc2, hlc1, h9]
    have f10 : lc5 10 = ((EDG + 9 * q : ℕ) : ℤ) := by simp [hlc5, hlc4, hlc3, hlc2, hlc1]
    have f11 : lc5 11 = (ed q 0 : ℤ) := by simp [hlc5, hlc4, e11]
    have f12 : lc5 12 = (ed q 1 : ℤ) := by simp [hlc5, hlc4, e12]
    have f13 : lc5 13 = (lo q : ℤ) := by simp [hlc5, hlc4]
    have f14 : lc5 14 = (hi q : ℤ) := by simp [hlc5]
    have r3 := rd 3 (by norm_num) lc5 f10
    have r4 := rd 4 (by norm_num) lc5 f10
    have r5 := rd 5 (by norm_num) lc5 f10
    have r6 := rd 6 (by norm_num) lc5 f10
    have r7 := rd 7 (by norm_num) lc5 f10
    have r8 := rd 8 (by norm_num) lc5 f10
    have hp7 := hph q hq 7 (by simp)
    have hp8 := hph q hq 8 (by simp)
    have hSz : ((REC + 8 * sr2lkrtS n q : ℕ) : ℤ) ≤ lim.space := by
      have : REC + 8 * sr2lkrtS n q ≤ lim.space := by omega
      exact_mod_cast this
    have hcall := sr2lkrtEdge_meets (lim := lim) (P := P) (p := iE) (d := d + 1) hE (μ := μc)
      (REC := REC + 8 * sr2lkrtS n q) (lo := lo q) (hi := hi q) (LVAL := LVAL) (PH := PH)
      (cD := ed q 7) (cP := ed q 8) (W := W) (τ := ed q 4) (ρ := ed q 5) (j' := ed q 6)
      (v' := ed q 0) (j := ed q 1) (a := ed q 3) (pD := ph (ed q 7)) (pP := ph (ed q 8))
      (lv := fun c => lv (lo q + c)) hW h2W hsw hlh (by omega) (by omega)
      (fun c hc => by
        rw [hfr _ (Or.inl (by omega))]; exact hlv q hq c hc)
      (by rw [hfr _ (Or.inl (by omega))]; exact hp7.1)
      (by rw [hfr _ (Or.inl (by omega))]; exact hp8.1) ⟨hp7.2.1, hp7.2.2.1⟩
      ⟨hp8.2.1, hp8.2.2.1⟩ ⟨by omega, by omega⟩ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_of_nonneg (Nat.cast_nonneg _)] <;>
          [exact (ge 4 (by omega)).2; exact (ge 5 (by omega)).2; exact (ge 6 (by omega)).2;
           exact ed0; exact ed1; exact (ge 3 (by omega)).2])
    refine Ends.callThen hcall (fun r μ' hR => ?_) ⟨?_, ?_⟩ (by omega) ?_
    rotate_left
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      have hS8 : (8 : ℤ) * (sr2lkrtS n q : ℤ) ≤ lim.space := by push_cast at hSz; omega
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl
      · push_cast at hSz
        simp [Expr.Safe, Expr.val, Op.eval, f9, g5 7 (by norm_num), l7, abs_le]
        refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      all_goals first
        | trivial
        | exact r7.2 | exact r8.2 | exact r4.2 | exact r5.2 | exact r6.2 | exact r3.2
    · simp only [List.map_cons, List.map_nil]
      rw [r3.1, r4.1, r5.1, r6.1, r7.1, r8.1]
      simp only [sr2lkrtEdgeArgs, Expr.val, Op.eval, g5 3 (by
        norm_num), g5 5 (by norm_num), g5 6 (by norm_num), g5 7 (by norm_num), l3, l5, l6, l7,
        f9, f11, f12, f13, f14]
      push_cast; ring_nf
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost,
        sr2lkrtEdgeT]
      omega
    obtain ⟨-, hrec', hfr'⟩ := hR
    refine Ends.setLast ?_ ?_ (by simp [Expr.cost, sr2lkrtEdgeT]; omega)
    · refine ⟨by simp [hlc5, hlc4, hlc3, hlc2, hlc1, hq8], _, _, rfl, fun i hi => ?_, ?_, fun q' hq' c hc f hf => ?_, fun x hx => ?_⟩
      · simp only [Function.update_apply]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [g5 i hi]; exact hl i hi
      · simp [Function.update_apply, Expr.val, Op.eval, f9, f13, f14, sr2lkrtS_succ, hn]
        push_cast [hlh]; ring
      · by_cases hqq : q' = q
        · subst hqq
          dsimp only
          have := hrec' c hc f hf
          rw [show REC + 8 * (sr2lkrtS n q' + c) + f = REC + 8 * sr2lkrtS n q' + 8 * c + f by
            ring]
          exact this
        · have hq'' : q' < q := by omega
          have hSq' : sr2lkrtS n q' + c + 1 ≤ sr2lkrtS n q := by
            have := sr2lkrtS_mono n (show q' + 1 ≤ q by omega)
            rw [sr2lkrtS_succ] at this; omega
          dsimp only
          rw [hfr' _ (Or.inl (by omega))]
          exact hrec q' hq'' c hc f hf
      · rw [sr2lkrtS_succ] at hx
        dsimp only
        rw [hfr' _ (by omega)]
        exact hfr x (by omega)
    · simp [Expr.Safe, Function.update_apply, f9, f13, f14, abs_le]
      constructor <;> push_cast <;> omega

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
# Shared-rows 2.8532298: kind RAM library, the record list and its sort
(`ModSr2LayKindRamLibTupsSort`)

Prefix `sr2lkrt`. The records written by `sr2lkrtRecsBody` form the list `sr2lkrtRecList`
(`sr2lkrt_recs_seg`); the proved merge sort `h2q3sSortBody`
sorts it in place (`sr2lkrtSort_meets`, a `Meets` with the live set `Set.univ`), and the sorted
records have nondecreasing `(slot, key)` (`sr2lkrt_sorted_mono`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The record list -/

/-- The records of all edges, in the order of `sr2lkrtRecsBody`. -/
def sr2lkrtRecList (nE : ℕ) (ed : ℕ → ℕ → ℕ) (lo hi : ℕ → ℕ) (lv ph : ℕ → ℤ) (W : ℤ) :
    List (List ℤ) :=
  (List.range nE).flatMap fun q => (List.range (hi q - lo q)).map (sr2lkrtRecOf ed lo lv ph W q)

theorem sr2lkrt_seg_append {μ : ℕ → ℤ} {a : ℕ} {l₁ l₂ : List ℤ} (h₁ : Seg μ a l₁)
    (h₂ : Seg μ (a + l₁.length) l₂) : Seg μ a (l₁ ++ l₂) := by
  intro i hi
  by_cases hlt : i < l₁.length
  · rw [List.getElem_append_left hlt]; exact h₁ i hlt
  · rw [List.getElem_append_right (by omega)]
    have := h₂ (i - l₁.length) (by simp at hi; omega)
    rw [show a + l₁.length + (i - l₁.length) = a + i by omega] at this
    exact this

/-- Rows of width 8 written row by row. -/
theorem sr2lkrt_seg_rows {μ : ℕ → ℤ} {a : ℕ} (F : ℕ → List ℤ) (hF : ∀ c, (F c).length = 8)
    (n : ℕ) (h : ∀ c < n, ∀ f < 8, μ (a + 8 * c + f) = (F c).getD f 0) :
    Seg μ a ((List.range n).map F).flatten := by
  induction n with
  | zero => intro i hi; simp at hi
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append]
    refine sr2lkrt_seg_append (ih fun c hc f hf => h c (by omega) f hf) ?_
    have hlen : (((List.range n).map F).flatten).length = 8 * n := by
      rw [List.length_flatten]
      simp only [List.map_map, Function.comp_def, hF, List.map_const', List.length_range,
        List.sum_replicate, smul_eq_mul]
      ring
    rw [hlen]
    intro i hi
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, hF] at hi ⊢
    have := h n (by omega) i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hF]; exact hi)] at this
    exact this


theorem sr2lkrt_recList_len (nE : ℕ) (ed : ℕ → ℕ → ℕ) (lo hi : ℕ → ℕ) (lv ph : ℕ → ℤ) (W : ℤ) :
    (sr2lkrtRecList nE ed lo hi lv ph W).length = sr2lkrtS (fun q => hi q - lo q) nE := by
  induction nE with
  | zero => simp [sr2lkrtRecList, sr2lkrtS]
  | succ n ih =>
    simp only [sr2lkrtRecList, List.range_succ, List.flatMap_append, List.length_append] at ih ⊢
    rw [ih, sr2lkrtS_succ]
    simp

/-- **The records as one segment.** -/
theorem sr2lkrt_recs_seg {μ : ℕ → ℤ} {REC nE : ℕ} {ed : ℕ → ℕ → ℕ} {lo hi : ℕ → ℕ}
    {lv ph : ℕ → ℤ} {W : ℤ}
    (h : ∀ q < nE, ∀ c < hi q - lo q, ∀ f < 8,
      μ (REC + 8 * (sr2lkrtS (fun q => hi q - lo q) q + c) + f) =
        (sr2lkrtRecOf ed lo lv ph W q c).getD f 0) :
    Seg μ REC (sr2lkrtRecList nE ed lo hi lv ph W).flatten := by
  induction nE with
  | zero => intro i hi; simp [sr2lkrtRecList] at hi
  | succ n ih =>
    have e : sr2lkrtRecList (n + 1) ed lo hi lv ph W = sr2lkrtRecList n ed lo hi lv ph W ++
        (List.range (hi n - lo n)).map (sr2lkrtRecOf ed lo lv ph W n) := by
      simp [sr2lkrtRecList, List.range_succ, List.flatMap_append]
    rw [e, List.flatten_append]
    refine sr2lkrt_seg_append (ih fun q hq c hc f hf => h q (by omega) c hc f hf) ?_
    have hlen : (sr2lkrtRecList n ed lo hi lv ph W).flatten.length =
        8 * sr2lkrtS (fun q => hi q - lo q) n := by
      rw [List.length_flatten, ← sr2lkrt_recList_len n ed lo hi lv ph W]
      have : ∀ L : List (List ℤ), (∀ r ∈ L, r.length = 8) → (L.map List.length).sum = 8 * L.length := by
        intro L hL
        induction L with
        | nil => simp
        | cons r L ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          rw [hL r (by simp), ih fun r' hr' => hL r' (by simp [hr'])]; ring
      refine this _ fun r hr => ?_
      simp only [sr2lkrtRecList, List.mem_flatMap, List.mem_map] at hr
      obtain ⟨q, -, c, -, rfl⟩ := hr
      rfl
    rw [hlen]
    refine sr2lkrt_seg_rows _ (fun c => rfl) _ fun c hc f hf => ?_
    rw [show REC + 8 * sr2lkrtS (fun q => hi q - lo q) n + 8 * c + f =
      REC + 8 * (sr2lkrtS (fun q => hi q - lo q) n + c) + f by ring]
    exact h n (by omega) c hc f hf

/-! ## 2. The sort -/

set_option maxHeartbeats 1000000 in
/-- **The merge sort as a `Meets`** (width 8). -/
theorem sr2lkrtSort_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some APSPResearch.Frontier.h2q3sSortBody) (hS : Std lim) {m a ws : ℕ}
    {rows : List (List ℤ)} {μ : ℕ → ℤ} (hlen : rows.length = m)
    (hrl : ∀ r ∈ rows, r.length = 8) (hseg : Seg μ a rows.flatten) (hab : a + m * 8 ≤ ws)
    (hsp : ws + m * 8 ≤ lim.space) (hmw : ((m * 8 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(m : ℤ), (8 : ℤ), (a : ℤ), (ws : ℤ)] μ
      (500 * ((m + 1) * (Nat.log 2 m + 1) * (8 + 1))) fun _ μ' =>
        (∀ y, (y < a ∨ a + m * 8 ≤ y) → (y < ws ∨ ws + m * 8 ≤ y) → μ' y = μ y) ∧
        Seg μ' a (APSPResearch.Frontier.h2Q3NSorted rows).flatten := by
  have h := APSPResearch.Frontier.h2q3s_sort_body (P := P) (d := d) (r0 := Set.univ) hS
    (by norm_num) hlen hrl hseg (fun _ _ _ => Set.mem_univ _) hab hsp hmw
  obtain ⟨σ', c, r', he, hc, hsame, -, -, hsg⟩ := h
  refine ⟨_, hp, σ', c, he.exec, hc, fun y h1 h2 => hsame y ⟨h1, h2⟩, hsg⟩

/-! ## 3. Sorted records -/

/-- The sort key `slot·W + key` of a record (words 0 and 3). -/
def sr2lkrtZ (W : ℤ) (r : List ℤ) : ℤ := r.getD 0 0 * W + r.getD 3 0

theorem sr2lkrt_lex_cons {a b : ℤ} {l l' : List ℤ} (h : List.Lex (· < ·) (a :: l) (b :: l')) :
    a < b ∨ (a = b ∧ List.Lex (· < ·) l l') := by
  cases h with
  | cons h => exact Or.inr ⟨rfl, h⟩
  | rel h => exact Or.inl h

theorem sr2lkrt_z_mono_of_le {W s s' k k' : ℤ} {t t' : List ℤ} (hk : 0 ≤ k ∧ k < W)
    (hk' : 0 ≤ k' ∧ k' < W) (h : [s, 0, 0, k] ++ t ≤ [s', 0, 0, k'] ++ t') :
    sr2lkrtZ W ([s, 0, 0, k] ++ t) ≤ sr2lkrtZ W ([s', 0, 0, k'] ++ t') := by
  simp only [sr2lkrtZ, List.cons_append, List.nil_append, List.getD_cons_zero,
    List.getD_cons_succ]
  simp only [List.cons_append, List.nil_append] at h
  rcases h.lt_or_eq with h | h
  · change List.Lex (· < ·) _ _ at h
    rcases sr2lkrt_lex_cons h with h1 | ⟨rfl, h1⟩
    · nlinarith
    rcases sr2lkrt_lex_cons h1 with h2 | ⟨_, h2⟩
    · exact absurd h2 (lt_irrefl _)
    rcases sr2lkrt_lex_cons h2 with h3 | ⟨_, h3⟩
    · exact absurd h3 (lt_irrefl _)
    rcases sr2lkrt_lex_cons h3 with h4 | ⟨h4, _⟩
    · linarith
    · rw [h4]
  · simp only [List.cons.injEq] at h
    obtain ⟨rfl, -, -, rfl, -⟩ := h
    exact le_rfl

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
# Nested kind RAM, edge writer: the phase A records (`ModSr2LayNestedKindRamEdRw`)

Prefix `sr2lnkrtEdRw`. The record of slot `c < cap` is three rows (`Sr2lnkrtEdRwRec`):
* the 8-word sort row `rowR (y, c)` at `REC + 8c` (word 1 is the side index `c`);
* the side row `rowS y` (`w` words: pop, sig…) at `SIDE + c·w`;
* the extra row `rowX y` (4 words: erow, ename, eg, cls) at `EX + 4c`.
The zone of slot `c` is these three ranges (`sr2lnkrtEdRwZ`). With `REC + 8cap ≤ SIDE` and
`SIDE + cap·w ≤ EX` the zones are disjoint, so **`sr2lnkrtEdRw_Z`** gives the zone bundle
`Sr2lnkrtEdPlZ` of the phase A loops for any scratch `Wr ⊆ Wd` outside the three tables.
**`sr2lnkrtEdRw_seg`** / **`sr2lnkrtEdRw_side`** turn the records of a list `L` at slots
`0, 1, …` into the tail inputs: `Seg μ REC ((L.zipIdx).map rowR).flatten` and the side rows of
`(y, i) ∈ L.zipIdx` at `SIDE + i·w`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Rw

variable {E : Type}

/-- **The record of slot `c`.** -/
def Sr2lnkrtEdRwRec (REC SIDE EX w cap : ℕ) (rowR : E × ℕ → List ℤ) (rowS rowX : E → List ℤ)
    (μ : ℕ → ℤ) (c : ℕ) (y : E) : Prop :=
  c < cap ∧ (∀ f < 8, μ (REC + 8 * c + f) = (rowR (y, c)).getD f 0) ∧
    (∀ r < w, μ (SIDE + c * w + r) = (rowS y).getD r 0) ∧
    (∀ r < 4, μ (EX + 4 * c + r) = (rowX y).getD r 0)

/-- The zone of slot `c`. -/
def sr2lnkrtEdRwZ (REC SIDE EX w cap : ℕ) (c a : ℕ) : Prop :=
  c < cap ∧ ((REC + 8 * c ≤ a ∧ a < REC + 8 * c + 8) ∨ (SIDE + c * w ≤ a ∧ a < SIDE + c * w + w) ∨
    (EX + 4 * c ≤ a ∧ a < EX + 4 * c + 4))

/-- The three tables. -/
def sr2lnkrtEdRwT (REC SIDE EX w cap : ℕ) (a : ℕ) : Prop :=
  (REC ≤ a ∧ a < REC + 8 * cap) ∨ (SIDE ≤ a ∧ a < SIDE + cap * w) ∨ (EX ≤ a ∧ a < EX + 4 * cap)

theorem sr2lnkrtEdRw_ZT {REC SIDE EX w cap c a : ℕ} (h : sr2lnkrtEdRwZ REC SIDE EX w cap c a) :
    sr2lnkrtEdRwT REC SIDE EX w cap a := by
  obtain ⟨hc, h | h | h⟩ := h
  · exact Or.inl ⟨by omega, by omega⟩
  · have : c * w + w ≤ cap * w := by nlinarith
    exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- **The zone bundle of the phase A records.** -/
theorem sr2lnkrtEdRw_Z {REC SIDE EX w cap : ℕ} (rowR : E × ℕ → List ℤ) (rowS rowX : E → List ℤ)
    {Wr Wd : ℕ → Prop} (hRS : REC + 8 * cap ≤ SIDE) (hSX : SIDE + cap * w ≤ EX)
    (hWd : ∀ a, Wd a → ¬ sr2lnkrtEdRwT REC SIDE EX w cap a) (hWr : ∀ a, Wr a → Wd a) :
    Sr2lnkrtEdPlZ (Sr2lnkrtEdRwRec REC SIDE EX w cap rowR rowS rowX)
      (sr2lnkrtEdRwZ REC SIDE EX w cap) Wr Wd where
  rc := by
    rintro μ μ' c y ⟨hc, h1, h2, h3⟩ hk
    refine ⟨hc, fun f hf => ?_, fun r hr => ?_, fun r hr => ?_⟩
    · rw [hk _ ⟨hc, Or.inl ⟨by omega, by omega⟩⟩]; exact h1 f hf
    · rw [hk _ ⟨hc, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩]; exact h2 r hr
    · rw [hk _ ⟨hc, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩]; exact h3 r hr
  zw := fun c a hz hw => hWd a hw (sr2lnkrtEdRw_ZT hz)
  wrd := hWr
  dj := by
    rintro c c' a ⟨hc, h⟩ ⟨hc', h'⟩
    have k1 : c * w + w ≤ cap * w := by nlinarith
    have k2 : c' * w + w ≤ cap * w := by nlinarith
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have k3 : c * w + w ≤ c' * w := by nlinarith
      rcases h with h | h | h <;> rcases h' with h' | h' | h' <;> omega
    · have k3 : c' * w + w ≤ c * w := by nlinarith
      rcases h with h | h | h <;> rcases h' with h' | h' | h' <;> omega

/-- One row of length `n` in memory. -/
theorem sr2lnkrtEdRw_seg1 {μ : ℕ → ℤ} {a : ℕ} {r : List ℤ}
    (h : ∀ f < r.length, μ (a + f) = r.getD f 0) : Seg μ a r := fun i hi => by
  rw [h i hi, List.getD_eq_getElem _ _ hi]

theorem sr2lnkrtEdRw_seg_gen {μ : ℕ → ℤ} {REC : ℕ} {rowR : E × ℕ → List ℤ}
    (hlen : ∀ p, (rowR p).length = 8) :
    ∀ (L : List E) (c0 : ℕ), (∀ q (hq : q < L.length), ∀ f < 8,
      μ (REC + 8 * (c0 + q) + f) = (rowR (L[q], c0 + q)).getD f 0) →
      Seg μ (REC + 8 * c0) ((L.zipIdx c0).map rowR).flatten
  | [], _, _ => by intro i hi; simp at hi
  | y :: L, c0, h => by
    rw [List.zipIdx_cons, List.map_cons, List.flatten_cons]
    refine sr2lkrt_seg_append (sr2lnkrtEdRw_seg1 fun f hf => ?_) ?_
    · rw [hlen] at hf
      have := h 0 (by simp) f hf
      simpa using this
    · rw [hlen, show REC + 8 * c0 + 8 = REC + 8 * (c0 + 1) by ring]
      refine sr2lnkrtEdRw_seg_gen hlen L (c0 + 1) fun q hq f hf => ?_
      have := h (q + 1) (by simp only [List.length_cons]; omega) f hf
      rw [show c0 + (q + 1) = c0 + 1 + q by ring] at this
      simpa using this

/-- **The sort rows of the records form one segment.** -/
theorem sr2lnkrtEdRw_seg {REC SIDE EX w cap : ℕ} {rowR : E × ℕ → List ℤ}
    {rowS rowX : E → List ℤ} (hlen : ∀ p, (rowR p).length = 8) {μ : ℕ → ℤ} {L : List E}
    (h : sr2lnkrtEdPlRecs (Sr2lnkrtEdRwRec REC SIDE EX w cap rowR rowS rowX) μ 0 L) :
    Seg μ REC ((L.zipIdx).map rowR).flatten := by
  have := sr2lnkrtEdRw_seg_gen (μ := μ) (REC := REC) hlen L 0 fun q hq f hf => by
    have h1 := (h q hq).2.1 f hf
    rw [Nat.zero_add] at h1 ⊢
    exact h1
  simpa using this

/-- **The side rows of the records.** -/
theorem sr2lnkrtEdRw_side {REC SIDE EX w cap : ℕ} {rowR : E × ℕ → List ℤ}
    {rowS rowX : E → List ℤ} {μ : ℕ → ℤ} {L : List E}
    (h : sr2lnkrtEdPlRecs (Sr2lnkrtEdRwRec REC SIDE EX w cap rowR rowS rowX) μ 0 L) :
    ∀ p ∈ L.zipIdx, p.2 < cap ∧ (∀ r < w, μ (SIDE + p.2 * w + r) = (rowS p.1).getD r 0) ∧
      ∀ r < 4, μ (EX + 4 * p.2 + r) = (rowX p.1).getD r 0 := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  rw [List.length_zipIdx] at hi
  have := h i hi
  rw [Nat.zero_add] at this
  simp only [List.getElem_zipIdx, Nat.zero_add]
  exact ⟨this.1, this.2.2.1, this.2.2.2⟩

theorem sr2lnkrtEdRw_fst (L : List E) : (L.zipIdx).map Prod.fst = L := by
  simp [List.zipIdx]

end Rw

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
# Nested kind RAM, edge writer: the receiver and prep shells (`ModSr2LayNestedKindRamEdRv`)

Prefix `sr2lnkrtEdRv`. Generic in three value procedures (in practice expression procedures,
`sr2lnkrexBody`, ModSr2LayNestedKindRamPeEx): a flag `iFlag`, an address `iA` and a value `iV`.
They read memory only and may clobber a scratch block `Bk` (in practice `[PB, PB + D)`); `PB` is cell `C` of
the context record, the record word count `nW` is cell `C + 1`.

* `sr2lnkrtEdRvSBody iA iV`, args `[r, acc, x, cnt, v, j, C]`: one record word,
  `mem[A r] := V r` (`A`, `V` called with `[r, x, cnt, v, j, C, PB]`); returns `acc`.
* `sr2lnkrtEdRvFBody iS` = `sr2lkreLoop` over `r < nW`, args `[nW, acc, x, cnt, v, j, C]`.
* **`sr2lnkrtEdRvBody iFlag iF`**, args `[x, cnt, v, j, C]`: the receiver of phase A
  (ModSr2LayNestedKindRamEdPl). `iFlag [0, x, cnt, v, j, C, PB]` returns `1` iff there is an
  edge; then the fill writes the `12 + w` record words at the addresses
  `sr2lnkrtEdRvA REC SIDE EX w cnt r` (the sort row, the side row, the extra row of slot `cnt`),
  and the receiver returns `cnt + 1`; else `cnt`.
  **`sr2lnkrtEdRv_meets`** gives exactly the `recv` field of `Sr2lnkrtEdPlH` (with
  `Wr = Bk` and `Rec = Sr2lnkrtEdRwRec …`).
* **`sr2lnkrtEdRvP_meets`**: the prep `sr2lnkrtEdRvPBody iE`, args `[v, j, C]`, returns the
  value of `iE [v, j, C, PB]` (the enabled flag); this is the `prep` field.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Rv

variable {E : Type} {Bk : ℕ → Prop}

/-! ## 1. Record addresses and values -/

/-- Address of record word `r` of slot `c`: sort row `r < 8`, side row `r < 8 + w`, extra row. -/
def sr2lnkrtEdRvA (REC SIDE EX w c r : ℕ) : ℕ :=
  if r < 8 then REC + 8 * c + r else if r < 8 + w then SIDE + c * w + (r - 8)
  else EX + 4 * c + (r - 8 - w)

/-- Value of record word `r` of slot `c` for the edge `y`. -/
def sr2lnkrtEdRvV (rowR : E × ℕ → List ℤ) (rowS rowX : E → List ℤ) (w c : ℕ) (y : E) (r : ℕ) :
    ℤ :=
  if r < 8 then (rowR (y, c)).getD r 0 else if r < 8 + w then (rowS y).getD (r - 8) 0
  else (rowX y).getD (r - 8 - w) 0

theorem sr2lnkrtEdRv_A_zone {REC SIDE EX w cap c r : ℕ} (hc : c < cap) (hr : r < 12 + w) :
    sr2lnkrtEdRwZ REC SIDE EX w cap c (sr2lnkrtEdRvA REC SIDE EX w c r) := by
  refine ⟨hc, ?_⟩
  unfold sr2lnkrtEdRvA
  split_ifs with h1 h2
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

theorem sr2lnkrtEdRv_A_lt {REC SIDE EX w cap c r : ℕ} (hc : c < cap) (hr : r < 12 + w)
    (hRS : REC + 8 * cap ≤ SIDE) (hSX : SIDE + cap * w ≤ EX) :
    sr2lnkrtEdRvA REC SIDE EX w c r < EX + 4 * cap := by
  have hcw : c * w + w ≤ cap * w := by nlinarith
  unfold sr2lnkrtEdRvA
  split_ifs <;> omega

theorem sr2lnkrtEdRv_A_inj {REC SIDE EX w cap c r r' : ℕ} (hc : c < cap) (hr : r < 12 + w)
    (hr' : r' < 12 + w) (hRS : REC + 8 * cap ≤ SIDE) (hSX : SIDE + cap * w ≤ EX)
    (h : sr2lnkrtEdRvA REC SIDE EX w c r = sr2lnkrtEdRvA REC SIDE EX w c r') : r = r' := by
  have hcw : c * w + w ≤ cap * w := by nlinarith
  unfold sr2lnkrtEdRvA at h
  split_ifs at h <;> omega

/-- **The record from its words.** -/
theorem sr2lnkrtEdRv_rec {REC SIDE EX w cap c : ℕ} {rowR : E × ℕ → List ℤ}
    {rowS rowX : E → List ℤ} {y : E} {μ : ℕ → ℤ} (hc : c < cap)
    (h : ∀ r < 12 + w, μ (sr2lnkrtEdRvA REC SIDE EX w c r) =
      sr2lnkrtEdRvV rowR rowS rowX w c y r) :
    Sr2lnkrtEdRwRec REC SIDE EX w cap rowR rowS rowX μ c y := by
  refine ⟨hc, fun f hf => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · have := h f (by omega)
    simp only [sr2lnkrtEdRvA, sr2lnkrtEdRvV, if_pos hf] at this
    exact this
  · have := h (8 + r) (by omega)
    simp only [sr2lnkrtEdRvA, sr2lnkrtEdRvV, if_neg (show ¬ 8 + r < 8 by omega),
      if_pos (show 8 + r < 8 + w by omega), show 8 + r - 8 = r by omega] at this
    exact this
  · have := h (8 + w + r) (by omega)
    simp only [sr2lnkrtEdRvA, sr2lnkrtEdRvV, if_neg (show ¬ 8 + w + r < 8 by omega),
      if_neg (show ¬ 8 + w + r < 8 + w by omega), show 8 + w + r - 8 - w = r by omega] at this
    exact this

/-! ## 2. One record word -/

/-- Args `[r, acc, x, cnt, v, j, C]`; locals `7` (address), `8` (value). Returns `acc`. -/
def sr2lnkrtEdRvSBody (iA iV : ℕ) : Stmt :=
  .call iA [v 0, v 2, v 3, v 4, v 5, v 6, M (v 6)] 7 ;;
  .call iV [v 0, v 2, v 3, v 4, v 5, v 6, M (v 6)] 8 ;;
  .store (v 7) (v 8) ;;
  .set 0 (v 1)

set_option maxHeartbeats 4000000 in
/-- **One record word.** -/
theorem sr2lnkrtEdRvS_meets {lim : Limits} {P : Program} {p d iA iV : ℕ}
    (hp : P[p]? = some (sr2lnkrtEdRvSBody iA iV)) (Rd : (ℕ → ℤ) → Prop)
    {r x c vv j C PB a0 TA TV : ℕ} {acc z : ℤ} {μ : ℕ → ℤ} (h0 : Rd μ)
    (hC : μ C = PB) (hCPB : ¬ Bk C) (hCs : C < lim.space)
    (hA : ∀ μ', Rd μ' → Meets lim P iA (d + 1)
      [(r : ℤ), (x : ℤ), (c : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ), (PB : ℤ)] μ' TA
      fun res μ'' => res = (a0 : ℤ) ∧ ∀ a, ¬ Bk a → μ'' a = μ' a)
    (hV : ∀ μ', Rd μ' → Meets lim P iV (d + 1)
      [(r : ℤ), (x : ℤ), (c : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ), (PB : ℤ)] μ' TV
      fun res μ'' => res = z ∧ ∀ a, ¬ Bk a → μ'' a = μ' a)
    (hRd : ∀ μ' μ'', Rd μ' → (∀ a, ¬ Bk a → μ'' a = μ' a) → Rd μ'')
    (ha0 : ¬ Bk a0) (ha0s : a0 < lim.space) (hd : d < lim.depth) :
    Meets lim P p d [(r : ℤ), acc, (x : ℤ), (c : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ)] μ
      (TA + TV + 40)
      fun res μ' => res = acc ∧ μ' a0 = z ∧ ∀ a, ¬ Bk a → a ≠ a0 → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lnkrtEdRvSBody
  have hCs : (C : ℤ) < lim.space := by exact_mod_cast (show C < lim.space by omega)
  refine Ends.callToThen (hA μ h0) (fun r1 μ1 ⟨e1, k1⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [frame, Expr.Safe, Limits.Addr] <;> omega,
      by simp [frame, hC]⟩ (by omega) (by light_time)
  subst e1
  have hC1 : μ1 C = PB := by rw [k1 C hCPB, hC]
  refine Ends.callToThen (hV μ1 (hRd μ μ1 h0 k1)) (fun r2 μ2 ⟨e2, k2⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [frame, Expr.Safe, Limits.Addr] <;> omega,
      by simp [frame, hC1]⟩ (by omega) (by light_time)
  refine Ends.storeToThen a0 r2 ?_ ⟨by simp [frame], by simp [frame], by omega⟩ (by light_time)
  refine Ends.setTo acc ⟨by simp [frame], by simp [e2], fun a ha hne => ?_⟩ (by simp [frame])
    (by light_time)
  dsimp only
  rw [Function.update_of_ne hne, k2 a ha, k1 a ha]

/-! ## 3. The fill loop -/

/-- Args `[nW, acc, x, cnt, v, j, C]`; counter `7`, accumulator `1`. -/
def sr2lnkrtEdRvFBody (iS : ℕ) : Stmt := sr2lkreLoop 7 0 1 iS [v 7, v 1, v 2, v 3, v 4, v 5, v 6]

/-- Time of the fill loop. -/
def sr2lnkrtEdRvFT (nW TA TV : ℕ) : ℕ := nW * (TA + TV + 60) + 10

set_option maxHeartbeats 4000000 in
/-- **The fill loop**: `mem[A r] := V r` for `r < nW`. -/
theorem sr2lnkrtEdRvF_meets {lim : Limits} {P : Program} {p d iS iA iV : ℕ}
    (hp : P[p]? = some (sr2lnkrtEdRvFBody iS)) (hs : P[iS]? = some (sr2lnkrtEdRvSBody iA iV))
    (Rd : (ℕ → ℤ) → Prop) (Zc : ℕ → Prop) (A : ℕ → ℕ) (V : ℕ → ℤ)
    {nW x c vv j C PB TA TV : ℕ} {acc : ℤ} {μ : ℕ → ℤ} (h0 : Rd μ)
    (hRd : ∀ μ' μ'', Rd μ' → (∀ a, ¬ Bk a → ¬ Zc a → μ'' a = μ' a) → Rd μ'')
    (hRC : ∀ μ', Rd μ' → μ' C = PB) (hCPB : ¬ Bk C) (hCs : C < lim.space)
    (hA : ∀ r < nW, ∀ μ', Rd μ' → Meets lim P iA (d + 2)
      [(r : ℤ), (x : ℤ), (c : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ), (PB : ℤ)] μ' TA
      fun res μ'' => res = (A r : ℤ) ∧ ∀ a, ¬ Bk a → μ'' a = μ' a)
    (hV : ∀ r < nW, ∀ μ', Rd μ' → Meets lim P iV (d + 2)
      [(r : ℤ), (x : ℤ), (c : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ), (PB : ℤ)] μ' TV
      fun res μ'' => res = V r ∧ ∀ a, ¬ Bk a → μ'' a = μ' a)
    (hAz : ∀ r < nW, Zc (A r)) (hAlt : ∀ r < nW, ¬ Bk (A r)) (hAs : ∀ r < nW, A r < lim.space)
    (hAi : ∀ r < nW, ∀ r' < nW, A r = A r' → r = r')
    (hnw : (nW : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P p d [(nW : ℤ), acc, (x : ℤ), (c : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ)] μ
      (sr2lnkrtEdRvFT nW TA TV)
      fun res μ' => res = acc ∧ Rd μ' ∧ (∀ r < nW, μ' (A r) = V r) ∧
        ∀ a, ¬ Bk a → ¬ Zc a → μ' a = μ a := by
  suffices H : Meets lim P p d [(nW : ℤ), acc, (x : ℤ), (c : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ)] μ
      (sr2lnkrtEdRvFT nW TA TV) fun r μ' => r = acc ∧ Rd μ' ∧ (∀ r' < nW, μ' (A r') = V r') ∧
        (∀ a, ¬ Bk a → (∀ r' < nW, a ≠ A r') → μ' a = μ a) ∧ ∀ a, ¬ Bk a → ¬ Zc a → μ' a = μ a from
    H.mono le_rfl fun r μ' ⟨h1, h2, h3, _, h5⟩ => ⟨h1, h2, h3, h5⟩
  refine sr2lkreLoop_meets (vals := [(nW : ℤ), acc, (x : ℤ), (c : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ)])
    hp (by omega) (by omega) (by omega) (n := nW) (by simp [frame])
    (fun r ac μ' => ac = acc ∧ Rd μ' ∧ (∀ r' < r, μ' (A r') = V r') ∧
      (∀ a, ¬ Bk a → (∀ r' < r, a ≠ A r') → μ' a = μ a) ∧ ∀ a, ¬ Bk a → ¬ Zc a → μ' a = μ a)
    (fun r ac => [(r : ℤ), ac, (x : ℤ), (c : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ)])
    (fun _ => TA + TV + 40) ?_
    ⟨by simp [frame], h0, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl,
      fun _ _ _ => rfl⟩ ?_ (by omega) hnw ?_
  · intro r ac μ' _ _
    refine ⟨fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
    · simp [sr2lkreLoopL, frame]
  · rintro r hr ac μ' ⟨rfl, hR', hW, hK, hF⟩
    refine (sr2lnkrtEdRvS_meets hs (fun μ'' => Rd μ'' ∧ ∀ a, ¬ Bk a → ¬ Zc a → μ'' a = μ' a)
      ⟨hR', fun _ _ _ => rfl⟩ (hRC μ' hR') hCPB hCs
      (fun μ'' h => hA r hr μ'' h.1) (fun μ'' h => hV r hr μ'' h.1)
      (fun μ1 μ2 ⟨h1, h1'⟩ hk => ⟨hRd μ1 μ2 h1 fun a ha _ => hk a ha,
        fun a ha hz => by rw [hk a ha, h1' a ha hz]⟩)
      (hAlt r hr) (hAs r hr) (by omega)).mono le_rfl ?_
    rintro res μ'' ⟨e1, e2, e3⟩
    refine ⟨e1, hRd μ' μ'' hR' fun a ha hz => e3 a ha fun h => hz (h ▸ hAz r hr), ?_, ?_, ?_⟩
    · intro r' hr'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with h | rfl
      · rw [e3 _ (hAlt r' (by omega)) fun h' => by have := hAi r' (by omega) r hr h'; omega]
        exact hW r' h
      · exact e2
    · intro a ha hne
      rw [e3 a ha (hne r (by omega)), hK a ha fun r' hr' => hne r' (by omega)]
    · intro a ha hz
      rw [e3 a ha fun h => hz (h ▸ hAz r hr), hF a ha hz]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost,
      Finset.sum_const, Finset.card_range, smul_eq_mul, sr2lnkrtEdRvFT]
    nlinarith

/-! ## 4. The receiver -/

/-- Args `[x, cnt, v, j, C]`; locals `5` (flag), `6` (ignored). -/
def sr2lnkrtEdRvBody (iFlag iF : ℕ) : Stmt :=
  .call iFlag [k 0, v 0, v 1, v 2, v 3, v 4, M (v 4)] 5 ;;
  .ite (k 0 <' v 5)
    (.call iF [M (v 4 +' k 1), k 0, v 0, v 1, v 2, v 3, v 4] 6 ;; .set 0 (v 1 +' k 1))
    (.set 0 (v 1))

/-- Time of the receiver. -/
def sr2lnkrtEdRvT (nW TF TA TV : ℕ) : ℕ := TF + sr2lnkrtEdRvFT nW TA TV + 40

set_option maxHeartbeats 4000000 in
/-- **The receiver** (the `recv` field of `Sr2lnkrtEdPlH`). -/
theorem sr2lnkrtEdRv_meets {lim : Limits} {P : Program} {p d iFlag iF iS iA iV : ℕ}
    (hp : P[p]? = some (sr2lnkrtEdRvBody iFlag iF)) (hf : P[iF]? = some (sr2lnkrtEdRvFBody iS))
    (hs : P[iS]? = some (sr2lnkrtEdRvSBody iA iV))
    {Z : ℕ → ℕ → Prop} (RdD : (ℕ → ℤ) → Prop)
    (rowR : E × ℕ → List ℤ) (rowS rowX : E → List ℤ) (o : Option E)
    {REC SIDE EX w cap x c vv j C PB TF TA TV : ℕ} {μ : ℕ → ℤ} (h0 : RdD μ)
    (hRd : ∀ μ' μ'', RdD μ' → (∀ a, ¬ Bk a → (∀ c, ¬ Z c a) → μ'' a = μ' a) → RdD μ'')
    (hZ : ∀ a, sr2lnkrtEdRwZ REC SIDE EX w cap c a → Z c a)
    (hRC : ∀ μ', RdD μ' → μ' C = PB ∧ μ' (C + 1) = ((12 + w : ℕ) : ℤ))
    (hFl : ∀ μ', RdD μ' → Meets lim P iFlag (d + 1)
      [((0 : ℕ) : ℤ), (x : ℤ), (c : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ), (PB : ℤ)] μ' TF
      fun res μ'' => res = (if o.isSome then 1 else 0) ∧ ∀ a, ¬ Bk a → μ'' a = μ' a)
    (hA : ∀ r < 12 + w, ∀ μ', RdD μ' → Meets lim P iA (d + 3)
      [(r : ℤ), (x : ℤ), (c : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ), (PB : ℤ)] μ' TA
      fun res μ'' => res = (sr2lnkrtEdRvA REC SIDE EX w c r : ℤ) ∧ ∀ a, ¬ Bk a → μ'' a = μ' a)
    (hV : ∀ y, o = some y → ∀ r < 12 + w, ∀ μ', RdD μ' → Meets lim P iV (d + 3)
      [(r : ℤ), (x : ℤ), (c : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ), (PB : ℤ)] μ' TV
      fun res μ'' => res = sr2lnkrtEdRvV rowR rowS rowX w c y r ∧ ∀ a, ¬ Bk a → μ'' a = μ' a)
    (hcap : c + o.toList.length ≤ cap)
    (hRS : REC + 8 * cap ≤ SIDE) (hSX : SIDE + cap * w ≤ EX) (hXs : EX + 4 * cap ≤ lim.space)
    (hBZ : ∀ a, Bk a → ¬ sr2lnkrtEdRwZ REC SIDE EX w cap c a) (hBC : ¬ Bk C ∧ ¬ Bk (C + 1))
    (hCR : C + 2 ≤ REC) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hcw : (cap : ℤ) ≤ lim.word)
    (hnw : ((12 + w : ℕ) : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth) :
    Meets lim P p d [(x : ℤ), (c : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ)] μ (sr2lnkrtEdRvT (12 + w) TF TA TV)
      fun r μ'' => r = ((c + o.toList.length : ℕ) : ℤ) ∧
        (∀ y, o = some y → Sr2lnkrtEdRwRec REC SIDE EX w cap rowR rowS rowX μ'' c y) ∧
        ∀ a, ¬ Bk a → ¬ Z c a → μ'' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lnkrtEdRvBody sr2lnkrtEdRvT
  obtain ⟨hC, hC1⟩ := hRC μ h0
  have hCs : (C : ℤ) + 1 < lim.space := by exact_mod_cast (show C + 1 < lim.space by omega)
  have hC0 : (0 : ℤ) ≤ C := Int.natCast_nonneg _
  have hw0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hcw
  refine Ends.callToThen (hFl μ h0) (fun r1 μ1 ⟨e1, k1⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [frame, Expr.Safe, Limits.Addr, hw0] <;> omega,
      by simp [frame, hC]⟩ (by omega) (by light_time)
  subst e1
  have hR1 : RdD μ1 := hRd μ μ1 h0 fun a ha _ => k1 a ha
  refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by simp [frame, Cond.Safe, hw0]) (by light_time)
  · obtain ⟨y, rfl⟩ : ∃ y, o = some y := by
      cases o with
      | none => simp [frame, Cond.Holds] at hc
      | some y => exact ⟨y, rfl⟩
    simp only [Option.toList_some, List.length_singleton] at hcap ⊢
    have hc' : c < cap := by omega
    obtain ⟨hC', hC1'⟩ := hRC μ1 hR1
    have hF := sr2lnkrtEdRvF_meets (d := d + 1) hf hs RdD (sr2lnkrtEdRwZ REC SIDE EX w cap c)
      (sr2lnkrtEdRvA REC SIDE EX w c) (sr2lnkrtEdRvV rowR rowS rowX w c y) (x := x) (c := c)
      (vv := vv) (j := j) (acc := 0) hR1
      (fun μ' μ'' h hk => hRd μ' μ'' h fun a ha hz => hk a ha fun h' => hz c (hZ a h'))
      (fun μ' h => (hRC μ' h).1) hBC.1 (by omega) (fun r hr μ' h => hA r hr μ' h)
      (fun r hr μ' h => hV y rfl r hr μ' h) (fun r hr => sr2lnkrtEdRv_A_zone hc' hr)
      (fun r hr h => hBZ _ h (sr2lnkrtEdRv_A_zone hc' hr))
      (fun r hr => by have := sr2lnkrtEdRv_A_lt (REC := REC) hc' hr hRS hSX; omega)
      (fun r hr r' hr' h => sr2lnkrtEdRv_A_inj hc' hr hr' hRS hSX h) hnw (by omega)
    refine Ends.callToThen hF (fun r2 μ2 ⟨_, _, hW, hK⟩ => ?_)
      ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [frame, Expr.Safe, Limits.Addr, abs_le] <;> omega,
        by simp [frame, hC1']⟩ (by omega) (by light_time)
    refine Ends.setTo ((c + 1 : ℕ) : ℤ) ⟨by simp [frame], fun y' hy' => ?_, fun a ha hz => ?_⟩
      (by simp [frame, abs_le]; constructor <;> omega) (by light_time)
    · cases hy'
      exact sr2lnkrtEdRv_rec hc' hW
    · dsimp only
      rw [hK a ha fun h => hz (hZ a h), k1 a ha]
  · have ho : o = none := by
      cases o with
      | none => rfl
      | some y => simp [frame, Cond.Holds] at hc
    subst ho
    refine Ends.setTo (c : ℤ) ⟨by simp [frame], fun y hy => by simp at hy,
      fun a ha _ => k1 a ha⟩ (by simp [frame]) (by light_time)

/-! ## 5. The prep -/



/-! ## 6. The staging prep -/

/-- Args `[v, j, C]`; locals `3` (enabled flag), `4` (ignored). If enabled, the fill loop
writes the `nWD = μ (C + 17)` donor words (address `iA`, value `iV`, called with
`[r, 0, 0, v, j, C, PB]`). Returns the flag. -/
def sr2lnkrtEdRvQBody (iE iF : ℕ) : Stmt :=
  .call iE [v 0, v 1, v 2, M (v 2)] 3 ;;
  .ite (k 0 <' v 3) (.call iF [M (v 2 +' k 17), k 0, k 0, k 0, v 0, v 1, v 2] 4) .skip ;;
  .set 0 (v 3)

/-- Time of the staging prep. -/
def sr2lnkrtEdRvQT (nWD TE TA TV : ℕ) : ℕ := TE + sr2lnkrtEdRvFT nWD TA TV + 60

set_option maxHeartbeats 4000000 in
/-- **The staging prep** (the `prep` field of `Sr2lnkrtEdPlH`, with `Wd = Bk ∪ Zd`). -/
theorem sr2lnkrtEdRvQ_meets {lim : Limits} {P : Program} {p d iE iF iS iA iV : ℕ}
    (hp : P[p]? = some (sr2lnkrtEdRvQBody iE iF)) (hf : P[iF]? = some (sr2lnkrtEdRvFBody iS))
    (hs : P[iS]? = some (sr2lnkrtEdRvSBody iA iV))
    (Rd : (ℕ → ℤ) → Prop) (Zd : ℕ → Prop) (A : ℕ → ℕ) (V : ℕ → ℤ) {en : Bool}
    {nWD vv j C PB TE TA TV : ℕ} {μ : ℕ → ℤ} (h0 : Rd μ)
    (hRd : ∀ μ' μ'', Rd μ' → (∀ a, ¬ Bk a → ¬ Zd a → μ'' a = μ' a) → Rd μ'')
    (hRC : ∀ μ', Rd μ' → μ' C = PB ∧ μ' (C + 17) = (nWD : ℤ))
    (hE : ∀ μ', Rd μ' → Meets lim P iE (d + 1) [(vv : ℤ), (j : ℤ), (C : ℤ), (PB : ℤ)] μ' TE
      fun res μ'' => res = (if en then 1 else 0) ∧ ∀ a, ¬ Bk a → μ'' a = μ' a)
    (hA : en = true → ∀ r < nWD, ∀ μ', Rd μ' → Meets lim P iA (d + 3)
      [(r : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ), (PB : ℤ)] μ' TA
      fun res μ'' => res = (A r : ℤ) ∧ ∀ a, ¬ Bk a → μ'' a = μ' a)
    (hV : en = true → ∀ r < nWD, ∀ μ', Rd μ' → Meets lim P iV (d + 3)
      [(r : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ), (PB : ℤ)] μ' TV
      fun res μ'' => res = V r ∧ ∀ a, ¬ Bk a → μ'' a = μ' a)
    (hAz : ∀ r < nWD, Zd (A r)) (hAlt : ∀ r < nWD, ¬ Bk (A r))
    (hAs : ∀ r < nWD, A r < lim.space) (hAi : ∀ r < nWD, ∀ r' < nWD, A r = A r' → r = r')
    (hBC : ¬ Bk C ∧ ¬ Bk (C + 17)) (hCs : C + 17 < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hnw : (nWD : ℤ) ≤ lim.word)
    (hd : d + 3 < lim.depth) :
    Meets lim P p d [(vv : ℤ), (j : ℤ), (C : ℤ)] μ (sr2lnkrtEdRvQT nWD TE TA TV)
      fun r μ' => r = (if en then 1 else 0) ∧ (en = true → ∀ r < nWD, μ' (A r) = V r) ∧
        ∀ a, ¬ Bk a → ¬ Zd a → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lnkrtEdRvQBody sr2lnkrtEdRvQT
  obtain ⟨hC, hC17⟩ := hRC μ h0
  have hCs' : (C : ℤ) + 17 < lim.space := by exact_mod_cast hCs
  have hC0 : (0 : ℤ) ≤ C := Int.natCast_nonneg _
  have hw0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hnw
  refine Ends.callToThen (hE μ h0) (fun r1 μ1 ⟨e1, k1⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [frame, Expr.Safe, Limits.Addr] <;> omega,
      by simp [frame, hC]⟩ (by omega) (by light_time)
  subst e1
  have hR1 : Rd μ1 := hRd μ μ1 h0 fun a ha _ => k1 a ha
  obtain ⟨hC', hC17'⟩ := hRC μ1 hR1
  refine Ends.iteThen (fun hc => ?_) (fun hc => ?_) (by simp [frame, Cond.Safe, hw0])
    (by light_time)
  · have hen : en = true := by
      cases en
      · simp [frame, Cond.Holds] at hc
      · rfl
    have hF := sr2lnkrtEdRvF_meets (d := d + 1) hf hs Rd Zd A V (x := 0) (c := 0) (vv := vv)
      (j := j) (acc := 0) hR1 hRd (fun μ' h => (hRC μ' h).1) hBC.1 (by omega)
      (fun r hr μ' h => hA hen r hr μ' h) (fun r hr μ' h => hV hen r hr μ' h) hAz hAlt hAs hAi
      hnw (by omega)
    refine Ends.callToThen hF (fun r2 μ2 ⟨_, _, hW, hK⟩ => ?_)
      ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [frame, Expr.Safe, Limits.Addr, abs_le, hw0] <;> omega,
        by simp [frame]
           rw [show ((C : ℤ) + 17).toNat = C + 17 by omega]
           exact hC17'⟩ (by omega) (by light_time)
    refine Ends.setTo (if en then 1 else 0) ⟨by simp [frame], fun _ => hW,
      fun a ha hz => ?_⟩ (by simp [frame]) (by light_time)
    dsimp only
    rw [hK a ha hz, k1 a ha]
  · have hen : en = false := by
      cases en
      · rfl
      · simp [frame, Cond.Holds] at hc
    refine Ends.skipThen (Ends.setTo (if en then 1 else 0) ⟨by simp [frame], fun h => by
      rw [hen] at h; exact absurd h (by simp), fun a ha _ => k1 a ha⟩ (by simp [frame])
      (by light_time))

end Rv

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
# W16(a) affine kind, item 1: the menu constants (`ModSr2LayAffineKindMenu`)

The menu of an affine spec `L` is `sr2laMenu L mult B M` (ModSr2LayAffineMenu), the W14
type-grouping menu over the block gate templates `sr2laTy L mult j`. This file fixes its
constants. **They depend only on `L` and the ledger slack, never on `η`.**

* `sr2lakCol L j`: the column rate `C_j` of a template: `c = A − X` for a sparse gate (its axes
  are normalized by `c`) and `1` for a dense shape (unnormalized axes).
* `sr2lakQ L`: a common denominator of every rate of every block (state, order, saving, the
  affine labels `k y t z x_f a′ b′ ρ f`, the section rates, the site masses, the product axes
  and the column rate). For `n ≥ 1` the block length `b′ = n · M · Q` makes every `b′ · rate` a
  natural number (`sr2lak_bp_rate_nat`).
* `sr2lakM L`: the base `M`, a common denominator of the normalized template lengths
  (`sr2ibMenuDen`), so all template floors are exact.
* `sr2lakMult L n j = b′ C_j / M` (W13 `sr2ibMult`), exact: `mult_j · M = b′ · C_j`
  (`sr2lakMult_spec`).
* `sr2lakW L n`, `sr2lakH L n`: width and seed (refined type) bounds at block length `b′`.
* `sr2lakK L n`: the grouping constant, chosen after `b′`: `> 4 (H + 1) Σ_j |c_j| / sr2LSlack` for
  the per-unit costs `c_j = C_j · P_j` (`sr2lak_K_spec`).
* `sr2lakB L n = 2K + nb` bounds every copy count.

Results: `sr2lakMenu_factor` (every factor is an `Sr2laMenuFactor`), `sr2lakMenu_mem` (every
refined grouping with `≤ nb · H` groups and copy counts `≤ B` is an entry), `sr2lakCol_pos`, `sr2lakMult_spec`.
The block multiplier `n` is still free: the frame family fixes it from the slack (ordinal bits,
W13 `sr2ib_capacity_nat`, and the per-block `O(1)` losses of the prime-17 site counts).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Column rates and the rate list -/

/-- Column rate of a block template: `c` (sparse gate) or `1` (dense or non-affine). -/
def sr2lakColOf (b : Sr2Block) : ℚ :=
  match b.lrec with
  | .affine a pw => if (sr2laProd b.s b.w b.d a pw).isDense then 1 else
      (sr2laProd b.s b.w b.d a pw).c
  | _ => 1

/-- All rates of an affine block whose multiples by the block length must be natural numbers. -/
def sr2lakAffRates (s : Sr2Lists) (w d : ℚ) (a : Sr2Affine) (pw : ℚ × ℚ) : List ℚ :=
  [a.k, a.y, a.t, a.z, a.xf, a.vy, a.vt, a.rho, a.k - a.y - a.t - a.z,
    (sr2LEvalF a pw.1).target, (sr2LEvalF a pw.1).source, (sr2LEvalF a pw.1).free,
    (sr2LEvalF a pw.1).mass,
    (sr2LEvalO a pw.1 pw.2).target, (sr2LEvalO a pw.1 pw.2).source,
    (sr2LEvalO a pw.1 pw.2).free, (sr2LEvalO a pw.1 pw.2).mass,
    (sr2laProd s w d a pw).l, (sr2laProd s w d a pw).u, (sr2laProd s w d a pw).c,
    (sr2laProd s w d a pw).b] ++ a.F.sites.map Prod.snd ++ a.O.sites.map Prod.snd

/-- All rates of a block. -/
def sr2lakRatesOf (b : Sr2Block) : List ℚ :=
  [sr2lakColOf b, b.s.R, b.s.A, b.s.B, b.s.X, b.s.G, b.w, b.d, b.parent] ++
    match b.lrec with
    | .affine a pw => sr2lakAffRates b.s b.w b.d a pw
    | _ => []

/-- The templates at multiplicity `1`. -/
def sr2lakTplRates (L : Sr2LaySpec) : List IncFactor :=
  (List.finRange L.nb).map fun j => sr2laTyOf (L.blk j) 1

/-- **The base `M`**: a common denominator of all normalized template lengths. -/
def sr2lakM (L : Sr2LaySpec) : ℕ := sr2ibMenuDen (sr2lakTplRates L)

/-- **The rate denominator `Q`** of all blocks. -/
def sr2lakQ (L : Sr2LaySpec) : ℕ :=
  sr2ibDen ((List.finRange L.nb).flatMap fun j => sr2lakRatesOf (L.blk j))

theorem sr2lakM_pos (L : Sr2LaySpec) : 0 < sr2lakM L := sr2ibMenuDen_pos _

theorem sr2lakQ_pos (L : Sr2LaySpec) : 0 < sr2lakQ L := sr2ibDen_pos _

/-- **The block length** `b′ = n · M · Q`. -/
def sr2lakBp (L : Sr2LaySpec) (n : ℕ) : ℕ := n * (sr2lakM L * sr2lakQ L)

theorem sr2lakBp_pos (L : Sr2LaySpec) {n : ℕ} (hn : 0 < n) : 0 < sr2lakBp L n :=
  Nat.mul_pos hn (Nat.mul_pos (sr2lakM_pos L) (sr2lakQ_pos L))

/-- Column rate of type `j`. -/
def sr2lakCol (L : Sr2LaySpec) (j : Fin L.nb) : ℚ := sr2lakColOf (L.blk j)

/-- **Copy count of type `j`** at block length `b′`: `b′ C_j / M`. -/
def sr2lakMult (L : Sr2LaySpec) (n : ℕ) (j : Fin L.nb) : ℕ :=
  sr2ibMult (sr2lakBp L n) (sr2lakM L) (sr2lakCol L j)

/-! ## 2. Exactness of the constants -/

theorem sr2lak_rate_den_dvd (L : Sr2LaySpec) (j : Fin L.nb) {q : ℚ}
    (hq : q ∈ sr2lakRatesOf (L.blk j)) : q.den ∣ sr2lakQ L := by
  apply sr2ibDen_dvd
  exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hq⟩

theorem sr2lakCol_mem (L : Sr2LaySpec) (j : Fin L.nb) :
    sr2lakCol L j ∈ sr2lakRatesOf (L.blk j) := by
  simp [sr2lakRatesOf, sr2lakCol]

/-- An affine rate of block `j` is in its rate list. -/
theorem sr2lak_affRate_mem {L : Sr2LaySpec} {j : Fin L.nb} {a : Sr2Affine} {pw : ℚ × ℚ}
    (h : (L.blk j).lrec = .affine a pw) {q : ℚ}
    (hq : q ∈ sr2lakAffRates (L.blk j).s (L.blk j).w (L.blk j).d a pw) :
    q ∈ sr2lakRatesOf (L.blk j) := by
  unfold sr2lakRatesOf; rw [h]
  exact List.mem_append_right _ hq

/-- **Every rate of a block times the block length is a natural number.** -/
theorem sr2lak_bp_rate_nat (L : Sr2LaySpec) (n : ℕ) (j : Fin L.nb) {q : ℚ}
    (hq : q ∈ sr2lakRatesOf (L.blk j)) (hq0 : 0 ≤ q) :
    ((⌊(sr2lakBp L n : ℚ) * q⌋₊ : ℕ) : ℚ) = (sr2lakBp L n : ℚ) * q := by
  apply sr2ib_mul_nat hq0
  exact (sr2lak_rate_den_dvd L j hq).trans ⟨n * sr2lakM L, by unfold sr2lakBp; ring⟩

/-- The column rate of an affine block is positive (its product passes the ledger). -/
theorem sr2lakColOf_pos {b : Sr2Block} (hb : Sr2BlockOK b) : 0 < sr2lakColOf b := by
  unfold sr2lakColOf
  split
  · next a pw hr =>
    have hP := (sr2la_affOK_of_blockOK hb hr).prod
    have := hP.u_pos; have := hP.u_lt_c; have := sr2LSlack_pos
    split
    · exact one_pos
    · linarith
  · exact one_pos

theorem sr2lakCol_pos {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (j : Fin L.nb) : 0 < sr2lakCol L j :=
  sr2lakColOf_pos (hL.blk j)

/-- **Copy counts are exact**: `mult_j · M = b′ · C_j`. -/
theorem sr2lakMult_spec {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (n : ℕ)
    (j : Fin L.nb) :
    ((sr2lakMult L n j : ℕ) : ℚ) * sr2lakM L = (sr2lakBp L n : ℚ) * sr2lakCol L j := by
  apply sr2ibMult_spec (sr2lakM_pos L) (sr2lakCol_pos hL j).le
    (sr2lak_rate_den_dvd L j (sr2lakCol_mem L j))
  exact Dvd.intro_left n rfl

/-! ## 3. The grouping constant -/

/-- Per-unit cost of a template: `C_j · P_j` (sparse: column rate times normalized price;
dense: the matrix curve). -/
noncomputable def sr2lakCostOf (b : Sr2Block) : ℝ :=
  match b.lrec with
  | .affine a pw =>
      if (sr2laProd b.s b.w b.d a pw).isDense then
        matrixCurve (sr2laProd b.s b.w b.d a pw).l (sr2laProd b.s b.w b.d a pw).u
          (sr2laProd b.s b.w b.d a pw).c
      else ((sr2laProd b.s b.w b.d a pw).c : ℝ) *
        (((sr2laProd b.s b.w b.d a pw).axes (sr2laGate a pw)).price : ℝ)
  | _ => matrixCurve 1 1 1

/-- Per-unit cost of type `j`. -/
noncomputable def sr2lakCost (L : Sr2LaySpec) (j : Fin L.nb) : ℝ := sr2lakCostOf (L.blk j)

/-- **Width bound** `W = b′ · (1 + ⌈Σ_j Σ_rates |r|⌉)`: bounds every per-block site count and label
width (`nO ≤ W`, `ap + tp ≤ W`) of the affine layout at block length `b′`. -/
noncomputable def sr2lakW (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  sr2lakBp L n * (1 + ⌈∑ j : Fin L.nb, ((sr2lakRatesOf (L.blk j)).map fun r => |r|).sum⌉₊)

/-- **Seed bound** `H = (W! · 272^W)^(2^W)`: bounds the refined types (omitted frame tables) of
each base type. -/
noncomputable def sr2lakH (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  (Nat.factorial (sr2lakW L n) * 272 ^ sr2lakW L n) ^ 2 ^ sr2lakW L n

/-- **The grouping constant** `K`, chosen after the block length: `K > 4 (H + 1) Σ_j |c_j| / σ`. -/
noncomputable def sr2lakK (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  ⌈4 * (sr2lakH L n + 1) * (∑ j, |sr2lakCost L j|) / (sr2LSlack : ℝ)⌉₊ + 1

theorem sr2lakK_pos (L : Sr2LaySpec) (n : ℕ) : 0 < sr2lakK L n := Nat.succ_pos _

/-- **The refined grouping overhead per unit is at most a quarter of the slack**: the base
rounding (`Σ|c|/K`) plus at most `H` extra copies per base type (`H Σ|c|/K`). -/
theorem sr2lak_K_spec (L : Sr2LaySpec) (n : ℕ) :
    ((sr2lakH L n : ℝ) + 1) * (∑ j, |sr2lakCost L j|) / (sr2lakK L n : ℝ) ≤ (sr2LSlack : ℝ) / 4 := by
  have hσ : (0 : ℝ) < (sr2LSlack : ℝ) := by exact_mod_cast sr2LSlack_pos
  have hK : (0 : ℝ) < (sr2lakK L n : ℝ) := by exact_mod_cast sr2lakK_pos L n
  set s := ∑ j, |sr2lakCost L j|
  have hs : 0 ≤ s := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hH : (0 : ℝ) ≤ (sr2lakH L n : ℝ) + 1 := by positivity
  have h1 : 4 * ((sr2lakH L n : ℝ) + 1) * s / (sr2LSlack : ℝ) ≤ (sr2lakK L n : ℝ) := by
    unfold sr2lakK; push_cast
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  rw [div_le_iff₀ hK]
  rw [div_le_iff₀ hσ] at h1
  nlinarith

/-- **The copy bound** `B = 2K + nb` (every refined group has at most as many copies as its base
type). -/
noncomputable def sr2lakB (L : Sr2LaySpec) (n : ℕ) : ℕ := 2 * sr2lakK L n + L.nb

/-! ## 4. The refined menu -/

/-- All lists of length `≤ g` over `xs`. -/
def sr2lakLists {α : Type*} (xs : List α) : ℕ → List (List α)
  | 0 => [[]]
  | g + 1 => [] :: xs.flatMap fun x => (sr2lakLists xs g).map (x :: ·)

theorem sr2lakLists_mem {α : Type*} {xs : List α} :
    ∀ {g : ℕ} {l : List α}, l.length ≤ g → (∀ x ∈ l, x ∈ xs) → l ∈ sr2lakLists xs g
  | 0, l, hl, _ => by
      rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)]; simp [sr2lakLists]
  | g + 1, [], _, _ => by simp [sr2lakLists]
  | g + 1, x :: l, hl, hx => by
      simp only [sr2lakLists, List.mem_cons, List.mem_flatMap, List.mem_map]
      right
      exact ⟨x, hx x (by simp), l,
        sr2lakLists_mem (by simp at hl; omega) fun y hy => hx y (by simp [hy]), rfl⟩

/-- A refined group factor: base type `p.1` with `p.2` copies. -/
def sr2lakRFac (L : Sr2LaySpec) (n : ℕ) (p : Fin L.nb × ℕ) : IncFactor :=
  sr2itScale p.2 (sr2laTy L (sr2lakMult L n) p.1)

/-- **The refined menu** with at most `G` groups of at most `B` copies: one factor per refined
group (base template scaled by the copy count). -/
def sr2lakRMenu (L : Sr2LaySpec) (n G B : ℕ) : List (List IncFactor × ℕ) :=
  (sr2lakLists ((List.finRange L.nb).flatMap fun j => (List.range (B + 1)).map fun k => (j, k)) G).map
    fun l => (l.map (sr2lakRFac L n), sr2lakM L)

/-- **The affine menu** at block multiplier `n`: refined groupings with at most `nb · H` groups
(distinct refined types) of at most `B` copies each. -/
noncomputable def sr2lakMenu (L : Sr2LaySpec) (n : ℕ) : List (List IncFactor × ℕ) :=
  sr2lakRMenu L n (L.nb * sr2lakH L n) (sr2lakB L n)

/-- **Every factor of the affine menu is an affine menu factor.** -/
theorem sr2lakMenu_factor (L : Sr2LaySpec) (n : ℕ) :
    ∀ s ∈ sr2lakMenu L n, ∀ f ∈ s.1, Sr2laMenuFactor L f := by
  intro s hs f hf
  simp only [sr2lakMenu, sr2lakRMenu, List.mem_map] at hs
  obtain ⟨l, -, rfl⟩ := hs
  simp only [List.mem_map] at hf
  obtain ⟨p, -, rfl⟩ := hf
  have h := sr2laMenu_factor L (sr2lakMult L n) p.2 (sr2lakM L)
    (sr2itFactors (sr2laTy L (sr2lakMult L n)) fun _ => p.2, sr2lakM L)
    (sr2itMenu_mem _ _ fun _ => le_rfl)
  exact h _ (by simp [sr2itFactors, List.mem_ofFn]; exact ⟨p.1, rfl⟩)

/-- **Every refined grouping with at most `nb · H` groups of at most `B` copies is an entry.** -/
theorem sr2lakMenu_mem (L : Sr2LaySpec) (n : ℕ) {l : List (Fin L.nb × ℕ)}
    (hl : l.length ≤ L.nb * sr2lakH L n) (hk : ∀ p ∈ l, p.2 ≤ sr2lakB L n) :
    (l.map (sr2lakRFac L n), sr2lakM L) ∈ sr2lakMenu L n := by
  unfold sr2lakMenu sr2lakRMenu
  refine List.mem_map.2 ⟨l, sr2lakLists_mem hl fun p hp => ?_, rfl⟩
  simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, List.mem_range, true_and]
  exact ⟨p.1, p.2, Nat.lt_succ_of_le (hk p hp), rfl⟩

/-- The template at multiplicity `m` is the multiplicity-one template scaled by `m`. -/
theorem sr2lakTyOf_eq_scale (b : Sr2Block) (m : ℕ) :
    sr2laTyOf b m = sr2itScale m (sr2laTyOf b 1) := by
  unfold sr2laTyOf
  split
  · rw [sr2laFactor_scale, mul_one]
  · simp [sr2itScale]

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
# W16(a) affine kind, item 2 (price ledger identity) (`ModSr2LayAffineKindPrice`)

The per-unit cost of a sparse affine template is the product's allowance
(`sr2lak_cost_sparse`: `c · (alloc / c) = alloc`), and with the bin rate
`B_* = B − w − k + z + t + m − o` (`Sr2ProductRec.b`: fixed-word representatives plus unused
sources) the product's allowance, the cyclic length and the bins add up to the block's budget
minus the ledger margin (`sr2lak_budget_eq`):

`alloc + w + B_* = F − d − sr2Eps`.

A sparse frame puts `r − d_U` of the bin rate in the inner (`ACU`) bin, so its outer bins have
rate `B_* − (r − d_U) ≤ B_*`; a dense frame has `ACU = 1` and outer rate `B_*`. Mixing with `λ`
(`Sr2LaySpecOK.st/w/d`, `F` linear) gives the frame's `price` exponent (`sr2lak_budget_mix`).
-/

namespace APSPResearch.Modular.SharedRows

/-- The bin rate `B_*` of an affine block (`0` otherwise). -/
def sr2lakBinOf (b : Sr2Block) : ℚ :=
  match b.lrec with
  | .affine a pw => (sr2laProd b.s b.w b.d a pw).b
  | _ => 0

/-- The allowance of an affine block (`0` otherwise). -/
def sr2lakAllocOf (b : Sr2Block) : ℚ :=
  match b.lrec with
  | .affine a pw => (sr2laProd b.s b.w b.d a pw).alloc
  | _ => 0

/-- The per-unit cost of a sparse affine template is the allowance. -/
theorem sr2lak_cost_sparse {b : Sr2Block} {a : Sr2Affine} {pw : ℚ × ℚ}
    (hr : b.lrec = .affine a pw) (hb : Sr2BlockOK b)
    (hd : (sr2laProd b.s b.w b.d a pw).isDense = false) :
    sr2lakCostOf b = ((sr2lakAllocOf b : ℚ) : ℝ) := by
  have hP := (sr2la_affOK_of_blockOK hb hr).prod
  have := hP.u_pos; have := hP.u_lt_c; have := sr2LSlack_pos
  have hc : (sr2laProd b.s b.w b.d a pw).c ≠ 0 := by linarith
  simp only [sr2lakCostOf, sr2lakAllocOf, hr, hd, Sr2ProductRec.axes]
  simp only [Bool.false_eq_true, ↓reduceIte]
  push_cast
  field_simp

/-- **The block budget identity**: `alloc + w + B_* = F − d − sr2Eps`. -/
theorem sr2lak_budget_eq {b : Sr2Block} {a : Sr2Affine} {pw : ℚ × ℚ}
    (hr : b.lrec = .affine a pw) (hb : Sr2BlockOK b) :
    sr2lakAllocOf b + b.w + sr2lakBinOf b = sr2fsF b.s - b.d - sr2Eps := by
  have hP := (sr2la_affOK_of_blockOK hb hr).prod
  have hid := hP.ident
  simp only [sr2lakAllocOf, sr2lakBinOf, hr, Sr2ProductRec.alloc, Sr2ProductRec.bound]
  simp only [sr2laProd] at hid ⊢
  simp only [sr2fsF]
  linarith



/-! ## Template prices -/

/-- **Template price**: `M · price(ty_j) = b′ · c_j` (exact copy counts, `sr2lakMult_spec`). -/
theorem sr2lak_ty_price {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (n : ℕ)
    (j : Fin L.nb) :
    (sr2lakM L : ℝ) * (sr2laTy L (sr2lakMult L n) j).price =
      (sr2lakBp L n : ℝ) * sr2lakCost L j := by
  have hm := sr2lakMult_spec hL n j
  have hm' : ((sr2lakMult L n j : ℕ) : ℝ) * (sr2lakM L : ℝ) =
      (sr2lakBp L n : ℝ) * ((sr2lakCol L j : ℚ) : ℝ) := by exact_mod_cast hm
  simp only [sr2lakCol, sr2lakColOf] at hm'
  simp only [sr2laTy, sr2laTyOf, sr2lakCost, sr2lakCostOf]
  cases hr : (L.blk j).lrec
  case affine a pw =>
    rw [hr] at hm'
    simp only [sr2laFactor]
    split_ifs with hd
    · simp only [hd, ↓reduceIte, Rat.cast_one, mul_one] at hm'
      simp only [IncFactor.price]
      rw [← mul_assoc, mul_comm (sr2lakM L : ℝ), hm']
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hm'
      simp only [IncFactor.price]
      rw [← mul_assoc, mul_comm (sr2lakM L : ℝ), hm']; ring
  all_goals
    rw [hr] at hm'
    simp only [Rat.cast_one, mul_one] at hm'
    simp only [IncFactor.price, Rat.cast_one]
    rw [← mul_assoc, mul_comm (sr2lakM L : ℝ), hm']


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
# W16(a) affine kind data (`ModSr2LayAffineKind`)

`hist` (Sr2lcFamOK) wants the setup's histogram cost term. Pool box (13:2x): affine is single
receiver, so take `nPv := nP`, `hPv := le_rfl` (`fam.pv π j = π j` by `Fin.castLE_rfl`). Preimage
labels: use label `0` everywhere. Cross cap (StepDefs `sr2stCrossCap`, for `child_G`):
`(sr2LEvalF a pw.1).source + (sr2LEvalO a pw.1 pw.2).source`.

1.
   This gives `price`, `isize`, `tlog`, `tsz` and the menu membership of
   the grouping (`sr2lakMenu_mem`). Fix the block multiplier `n` from the slack: W13
   `sr2ib_capacity_nat` for the ordinal bits, plus the `O(1)`-per-block loss of the
   prime-17 site counts (`log₂(17/(1+16·2^{-16}))` per site mass, `srShift17_avg_fix_frac`).
2. **Frames** (the core definition, `sr2lakFam S L n η : Sr2lcFamMap`). Points `(v, a)`: `v`'s
   bits are targets and `a`'s are sources, laid out in `t` repetitions of the grouped blocks
   (`b′` bits per unit rate). Per block, the visible labels are `y` source bits (from the pool)
   and `t` target bits (from the row). Two prime-17 sections:
   * F (fixed): `m = F.target` target and `F.source` source positions on sites of 17. The
     digits are the site order and the affine orientation at each site, plus the columns of
     `E` (hidden shift `E x`).
   * O (omitted): `n_o = O.target`, `o = O.source`. The site shifts are a local linear map of
     `(a_proj, t_proj, J(x,a), P(x, z₀, a, t_full))` (widths `a′ = vy, b′ = vt, x_f, ρ`), with
     the mixed projection `J(x,a) = x ++ (a_spare + T x)` when `x_f > f`. The digits are the
     columns of `P` and `T`.
   * bin = least representative of the fixed word under the `x`-action (`nOut`: the outer
     part, `ACU`: the `r − d_U` part); row = least representative of the omitted word under the
     pure `z₀`-action, then a rank inside the tuple of local pure orbits (`≤ N^{ρ − z}`);
     mid = encoded `(a, x)` (projected source and mixed words completed to an invertible
     encoding), the omitted source bits, the slot, and the W12 neighbour ordinal (`Sr2IncRec`,
     `sr2if_balanced_exists`). Use one phase class per point (`sr2lakCls`).
   * Φ: per group `sr2itPhi` of the W12 `phiList`.
3.
   Supply a labelling `Sr2lvtLab numR numJ nP` (`nT`, and
   `pop sig cR cJ` per tuple; `etup erow ename` per edge; decoders `vOf τ ρ : Fin numR` and
   `jOf τ j′ : Fin numJ`) with `Sr2lvtLabOK inst π F lab`. Set `tups φ ξ := sr2lvtTups inst π F rd
   ξ lab` and `etup φ := lab.etup`. Then `sr2lvt_fCnt`/`sr2lvt_fSum` give exact_cnt/exact_sum,
   `sr2lvt_redI` gives inc (as an equality), and `sr2lvt_pre_ne`, `sr2lvt_epre_lt`, `sr2lvt_len`
   (for etup_lt) and `sr2lvt_shape` give the rest. The child `cI = numI`, and the child `capA`
   is `sr2lvtCapA rd numR`. `lMass` becomes the preimage mass `Σ_{edges of τ} |L(donor)|`
   (main-approved), so `cand ≤ N^{A+η} · lMass` directly.
   * Affine labels: a single receiver per edge. The tuple is (population, donor visible
     labels, receiver visible labels, hidden differences `Δx, Δz₀`). It is *pure* (`p = 1`)
     when the source labels agree and `Δx = 0`, else *main* (`p = 0`).
   * The child row `ρ` is the common target positions. The child name `j′` is the donor's free
     sources plus the slot. `sig` = per-block crossing `|gS_j \ S_i|` in bits.
   * The kind-specific fields left over are `sizes`, `child_R`, `child_G` (crossing ≤ section
     source size ≤ `F.source + O.source`, and `binFit`), `cand` (immediate with preimage lMass)
     and `keycls` (`N^{y+t+f+z} = N^k` points per key).
4.
   The pieces:
   * `ModSr2LayCondMean` (`sr2lceInt_*`) gives pe_step/pe_final.
   * W17 gives `pe_init`: `sr2Mom_derand_exists` takes the means as hypotheses (`hE_raw`,
     `hE_X`, `hE_K`); `srPrime17_six_class_expect_bound` (ModSrPrime17Action) and
     `Sr2laAffOK.mom_le/mom_ints` bound them. Handle mixtures blockwise.
   * Wrap the potential in `sr2lakPeCap` for `pe_word`.
5. **RAM** (`ModSr2LayAffineKindRamStubs`, not yet written; it needs item 2's definition):
   `dims` (nd, rad, si), `pe` (closed-form local conditional means, constant enumeration per
   column), `wFrame`, `wEdges`, `wTups`, and `cost`. Reuse ModSrPrime17SrcRam*,
   ModSrDerandInputRam*, `sr2MomExpandBody`, and W12 `srDerandPrefixBal_ends_exact`.

Pitfalls: `sr2lakK`/`sr2lakB`/`sr2lakMenu` are noncomputable (a real ceiling, `sr2itMenu`).
Do not
import ModSr2LayAffine here; use `sr2lakMenu_factor` and certify at the use site.
-/

namespace APSPResearch.Modular.SharedRows

/-! ## 1. One phase class per point -/

/-- The phase class of a point: `v · nP + a`. -/
def sr2lakCls (numR nP : ℕ) (P : Fin numR × Fin nP) : Fin (numR * nP) :=
  ⟨P.1.val * nP + P.2.val, by
    have h1 := P.1.isLt; have h2 := P.2.isLt
    calc P.1.val * nP + P.2.val < P.1.val * nP + nP := by omega
      _ = (P.1.val + 1) * nP := by ring
      _ ≤ numR * nP := Nat.mul_le_mul_right _ h1⟩

theorem sr2lakCls_inj (numR nP : ℕ) : Function.Injective (sr2lakCls numR nP) := by
  rintro ⟨v, a⟩ ⟨v', a'⟩ h
  simp only [sr2lakCls, Fin.mk.injEq] at h
  have ha := a.isLt; have ha' := a'.isLt
  have hv : v.val = v'.val := by
    have h1 : (v.val * nP + a.val) / nP = v.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha, add_zero]
    have h2 : (v'.val * nP + a'.val) / nP = v'.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha', add_zero]
    rw [← h1, ← h2, h]
  have : a.val = a'.val := by rw [hv] at h; omega
  exact Prod.ext (Fin.ext hv) (Fin.ext this)


/-! ## 2. Capping the estimator -/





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
# W16(a) affine kind, item 2 (generic part): affine sparse frames from local names and keys
(`ModSr2LayAffineKindFamFrame`)

An affine frame at entry `ent = (fs, M)` and power `t` is a mixed frame (`sr2lnkfFrame`,
ModSr2LayNestedKindFamFrame) whose group tables are Kronecker powers of one **constant W12
record per group** (`Sr2lakLoc`: `R g : Sr2IncRec`, `kk g` block copies in the group, per-block
middle radix `abu g ≥ nKey · E`):

`Φ = sr2itPhi us (g ↦ sr2itPowTab (A_g, abu_g, B_g) (kk g) (R g).phi)`.

The point and donor data (`Sr2lakPts`) are:
* per point `P`: outer bin `outer P`, row prefix `rpre P`, and per repetition `s`, group `g`
  and copy `c` a **local name** `y P s g c < A_g B_g` (the local representative of the omitted
  block word);
* per donor `(v, j)`: middle prefix `mpre v j` and per `(s, g, c)` a **local key**
  `key v j s g c < nKey_g` (the projected middle of the block: omitted sources, `a_proj`, `J`).

The digits are the W12 address (`sr2lakfAcu/Cu/Abu`): prefix `preF y / B`, suffix `preF y % B`
of the balanced permutation, and enlarged middle `mid key (ordOf key acu cu)`. Phase classes are
one per point (`sr2lakCls`). Every digit is clamped into its range, so the frame is a total
function of the data.

`sr2lakf_ok`: the frame is sound (`Sr2lcFrameOK`) when the entry is on the menu, the sizes fit
(`numI ≤ BC^t`, `nRP ≤ AC^t`, `nMP ≤ AB^t`), the local records are valid and match the groups
(`Sr2lakLocOK`), every enabled donor's own local name is incident to its key
(`y ∈ (R g).names key`), and outer bin, middle prefix and keys determine the name.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Local tables -/

/-- **Constant local tables of an entry**: per group `g` a W12 record, the number of block
copies in the group, and the per-block middle radix. -/
structure Sr2lakLoc where
  R : ℕ → Sr2IncRec
  kk : ℕ → ℕ
  abu : ℕ → ℕ

namespace Sr2lakLoc

variable (loc : Sr2lakLoc)

/-- Per-block dims `(A, abu, B)` of group `g`. -/
def ub (g : ℕ) : ℕ × ℕ × ℕ := ((loc.R g).A, loc.abu g, (loc.R g).B)

/-- The group tables. -/
def tabs (g : ℕ) : ℕ → ℕ → ℕ → ℤ := sr2itPowTab (loc.ub g) (loc.kk g) (loc.R g).phi

end Sr2lakLoc

/-- **Validity of the local tables** for an entry: valid records with positive prefix/suffix
counts, middles fitting the block radix, and group dimensions equal to `kk g` block copies. -/
def Sr2lakLocOK (ent : List IncFactor × ℕ) (loc : Sr2lakLoc) : Prop :=
  ∀ g < (sr2lnkfUs ent).length, (loc.R g).Valid ∧ 0 < (loc.R g).A ∧ 0 < (loc.R g).B ∧
    0 < loc.abu g ∧ 0 < (loc.R g).E ∧ (loc.R g).nKey * (loc.R g).E ≤ loc.abu g ∧
    (sr2lnkfA ent).getD g 1 = (loc.R g).A ^ loc.kk g ∧
    (sr2lnkfB ent).getD g 1 = loc.abu g ^ loc.kk g ∧
    (sr2lnkfC ent).getD g 1 = (loc.R g).B ^ loc.kk g

/-! ## 2. Positivity of the group sizes -/

theorem sr2lakf_us_pos (ent : List IncFactor × ℕ) :
    ∀ u ∈ sr2lnkfUs ent, 0 < u.1 ∧ 0 < u.2.1 ∧ 0 < u.2.2 := by
  intro u hu
  simp only [sr2lnkfUs, incMixUs, List.mem_map] at hu
  obtain ⟨f, -, rfl⟩ := hu
  obtain ⟨-, -, -, h4, h5, h6⟩ := sr2lnkf_dims1_pos ent.2 f
  simp only [incDimsPow]
  exact ⟨pow_pos h4 _, pow_pos h5 _, pow_pos h6 _⟩

theorem sr2lakf_getD_pos {l : List ℕ} (h : ∀ x ∈ l, 0 < x) (g : ℕ) : 0 < l.getD g 1 := by
  by_cases hg : g < l.length
  · rw [List.getD_eq_getElem _ _ hg]; exact h _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]; exact one_pos

theorem sr2lakf_A_pos (ent : List IncFactor × ℕ) (g : ℕ) : 0 < (sr2lnkfA ent).getD g 1 :=
  sr2lakf_getD_pos (fun x hx => by
    simp only [sr2lnkfA, List.mem_map] at hx
    obtain ⟨u, hu, rfl⟩ := hx; exact (sr2lakf_us_pos ent u hu).1) g

theorem sr2lakf_B_pos (ent : List IncFactor × ℕ) (g : ℕ) : 0 < (sr2lnkfB ent).getD g 1 :=
  sr2lakf_getD_pos (fun x hx => by
    simp only [sr2lnkfB, List.mem_map] at hx
    obtain ⟨u, hu, rfl⟩ := hx; exact (sr2lakf_us_pos ent u hu).2.1) g

theorem sr2lakf_C_pos (ent : List IncFactor × ℕ) (g : ℕ) : 0 < (sr2lnkfC ent).getD g 1 :=
  sr2lakf_getD_pos (fun x hx => by
    simp only [sr2lnkfC, List.mem_map] at hx
    obtain ⟨u, hu, rfl⟩ := hx; exact (sr2lakf_us_pos ent u hu).2.2) g

/-! ## 3. Points, donors and their W12 digits -/

/-- **Point and donor data of an affine frame.** -/
structure Sr2lakPts (numR numJ nP : ℕ) where
  nOut : ℕ
  nRP : ℕ
  nMP : ℕ
  outer : Fin numR × Fin nP → ℕ
  rpre : Fin numR × Fin nP → ℕ
  mpre : Fin numR → Fin numJ → ℕ
  /-- Local name of point `P` at repetition `s`, group `g`, copy `c`. -/
  y : Fin numR × Fin nP → ℕ → ℕ → ℕ → ℕ
  /-- Local key of donor `(v, j)` at `(s, g, c)`. -/
  key : Fin numR → Fin numJ → ℕ → ℕ → ℕ → ℕ
  outer_lt : ∀ P, outer P < nOut
  rpre_lt : ∀ P, rpre P < nRP
  mpre_lt : ∀ v j, mpre v j < nMP

section Digits

variable (loc : Sr2lakLoc) {numR numJ nP : ℕ} (D : Sr2lakPts numR numJ nP)
  (π : Fin numJ → Fin nP)

/-- Local prefix of a point at `(s, g, c)`. -/
def sr2lakfAcuC (P : Fin numR × Fin nP) (s g c : ℕ) : ℕ :=
  (loc.R g).preF (D.y P s g c) / (loc.R g).B % (loc.R g).A

/-- Local suffix of a point at `(s, g, c)`. -/
def sr2lakfCuC (P : Fin numR × Fin nP) (s g c : ℕ) : ℕ :=
  (loc.R g).preF (D.y P s g c) % (loc.R g).B

/-- The neighbour ordinal of a donor at `(s, g, c)` (clamped below `E`). -/
def sr2lakfOrdC (v : Fin numR) (j : Fin numJ) (s g c : ℕ) : ℕ :=
  if (loc.R g).ordOf (D.key v j s g c) (sr2lakfAcuC loc D (v, π j) s g c)
      (sr2lakfCuC loc D (v, π j) s g c) < (loc.R g).E then
    (loc.R g).ordOf (D.key v j s g c) (sr2lakfAcuC loc D (v, π j) s g c)
      (sr2lakfCuC loc D (v, π j) s g c)
  else 0

/-- Enlarged local middle of a donor at `(s, g, c)`. -/
def sr2lakfAbuC (v : Fin numR) (j : Fin numJ) (s g c : ℕ) : ℕ :=
  (loc.R g).mid (D.key v j s g c) (sr2lakfOrdC loc D π v j s g c) % loc.abu g

/-- Group digits: the `kk g` copies encoded, clamped into the group size. -/
def sr2lakfAcu (ent : List IncFactor × ℕ) (P : Fin numR × Fin nP) (s g : ℕ) : ℕ :=
  sr2itEncD (loc.R g).A (sr2lakfAcuC loc D P s g) (loc.kk g) % (sr2lnkfA ent).getD g 1

def sr2lakfCu (ent : List IncFactor × ℕ) (P : Fin numR × Fin nP) (s g : ℕ) : ℕ :=
  sr2itEncD (loc.R g).B (sr2lakfCuC loc D P s g) (loc.kk g) % (sr2lnkfC ent).getD g 1

def sr2lakfAbu (ent : List IncFactor × ℕ) (v : Fin numR) (j : Fin numJ) (s g : ℕ) : ℕ :=
  sr2itEncD (loc.abu g) (sr2lakfAbuC loc D π v j s g) (loc.kk g) % (sr2lnkfB ent).getD g 1

end Digits

/-- The address data of the affine frame. -/
def sr2lakfAddr (ent : List IncFactor × ℕ) (t : ℕ) (loc : Sr2lakLoc) {numR numJ nP : ℕ}
    (D : Sr2lakPts numR numJ nP) (π : Fin numJ → Fin nP) : Sr2lnkfAddr ent t numR numJ nP where
  nOut := D.nOut
  nRP := D.nRP
  nMP := D.nMP
  outer := D.outer
  rpre := D.rpre
  mpre := D.mpre
  acu P s g := sr2lakfAcu loc D ent P s g
  cu P s g := sr2lakfCu loc D ent P s g
  abu v j s g := sr2lakfAbu loc D π ent v j s g
  nCls := numR * nP
  cls := sr2lakCls numR nP
  outer_lt := D.outer_lt
  rpre_lt := D.rpre_lt
  mpre_lt := D.mpre_lt
  acu_ok _ _ _ g _ := Nat.mod_lt _ (sr2lakf_A_pos ent g)
  cu_ok _ _ _ g _ := Nat.mod_lt _ (sr2lakf_C_pos ent g)
  abu_ok _ _ _ _ g _ := Nat.mod_lt _ (sr2lakf_B_pos ent g)

/-- **The affine frame** of an entry, power, local tables and point data. -/
def sr2lakfFrame (ent : List IncFactor × ℕ) (t : ℕ) (loc : Sr2lakLoc) {numR numJ nP : ℕ}
    (D : Sr2lakPts numR numJ nP) (π : Fin numJ → Fin nP) : Sr2lcFrame numR numJ nP :=
  sr2lnkfFrame (sr2lakfAddr ent t loc D π) loc.tabs


/-! ## 4. Soundness -/

/-- **Geometric hypotheses** of an affine frame on an instance: every enabled donor's own local
name is a valid name incident to its key, and outer bin, middle prefix and keys determine the
name. -/
structure Sr2lakPtsOK {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (ent : List IncFactor × ℕ) (t : ℕ) (loc : Sr2lakLoc)
    (D : Sr2lakPts numR numJ nP) : Prop where
  inc : ∀ (v : Fin numR) (j : Fin numJ), (inst.L v j).Nonempty →
    ∀ s < t, ∀ g < (sr2lnkfUs ent).length, ∀ c < loc.kk g,
      D.y (v, π j) s g c < (loc.R g).A * (loc.R g).B ∧ D.key v j s g c < (loc.R g).nKey ∧
        D.y (v, π j) s g c ∈ (loc.R g).names (D.key v j s g c)
  dec : ∀ (v₁ v₂ : Fin numR) (j₁ j₂ : Fin numJ), (inst.L v₁ j₁).Nonempty →
    (inst.L v₂ j₂).Nonempty → D.outer (v₁, π j₁) = D.outer (v₂, π j₂) →
    D.mpre v₁ j₁ = D.mpre v₂ j₂ →
    (∀ s < t, ∀ g < (sr2lnkfUs ent).length, ∀ c < loc.kk g,
      D.key v₁ j₁ s g c = D.key v₂ j₂ s g c) → j₁ = j₂

section Sound

variable {ent : List IncFactor × ℕ} {t : ℕ} {loc : Sr2lakLoc} {numR numJ nP : ℕ}
  {D : Sr2lakPts numR numJ nP} {π : Fin numJ → Fin nP}

/-- At an incident name, the local digits are the W12 address. -/
theorem sr2lakf_local {R : Sr2IncRec} (hV : R.Valid) (hB : 0 < R.B)
    {y key : ℕ} (hy : y < R.A * R.B) (hk : key < R.nKey) (hin : y ∈ R.names key) :
    R.preF y / R.B % R.A = R.preF y / R.B ∧ R.preF y / R.B < R.A ∧
      R.Inc key (R.preF y / R.B) (R.preF y % R.B) ∧
      R.ordOf key (R.preF y / R.B) (R.preF y % R.B) < R.E := by
  have hp := hV.pre_lt y hy
  have hlt : R.preF y / R.B < R.A := by
    rw [Nat.div_lt_iff_lt_mul hB]; exact hp
  have hinc : R.Inc key (R.preF y / R.B) (R.preF y % R.B) :=
    ⟨y, hin, by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm⟩
  exact ⟨Nat.mod_eq_of_lt hlt, hlt, hinc, Sr2IncRec.ordOf_lt hV hk hlt (Nat.mod_lt _ hB) hinc⟩

/-- The `abu` digits of a donor whose keys are in range determine its keys. -/
theorem sr2lakf_key_of_abu (hloc : Sr2lakLocOK ent loc) {g : ℕ}
    (hg : g < (sr2lnkfUs ent).length) {v₁ v₂ : Fin numR} {j₁ j₂ : Fin numJ} {s : ℕ}
    (hk₁ : ∀ c < loc.kk g, D.key v₁ j₁ s g c < (loc.R g).nKey)
    (hk₂ : ∀ c < loc.kk g, D.key v₂ j₂ s g c < (loc.R g).nKey)
    (h : sr2lakfAbu loc D π ent v₁ j₁ s g = sr2lakfAbu loc D π ent v₂ j₂ s g) :
    ∀ c < loc.kk g, D.key v₁ j₁ s g c = D.key v₂ j₂ s g c := by
  obtain ⟨-, -, -, hab, hE0, hKE, -, hBg, -⟩ := hloc g hg
  have hE : ∀ (v : Fin numR) (j : Fin numJ) c, sr2lakfOrdC loc D π v j s g c < (loc.R g).E := by
    intro v j c
    unfold sr2lakfOrdC
    split_ifs with h1
    · exact h1
    · exact hE0
  have hmid : ∀ (v : Fin numR) (j : Fin numJ), (∀ c < loc.kk g, D.key v j s g c < (loc.R g).nKey) →
      ∀ c < loc.kk g,
        sr2lakfAbuC loc D π v j s g c =
          (loc.R g).mid (D.key v j s g c) (sr2lakfOrdC loc D π v j s g c) ∧
        sr2lakfAbuC loc D π v j s g c < loc.abu g := by
    intro v j hk c hc
    have hlt : (loc.R g).mid (D.key v j s g c) (sr2lakfOrdC loc D π v j s g c) < loc.abu g :=
      lt_of_lt_of_le (Sr2IncRec.mid_lt (hk c hc) (hE v j c)) hKE
    exact ⟨Nat.mod_eq_of_lt hlt, by unfold sr2lakfAbuC; rw [Nat.mod_eq_of_lt hlt]; exact hlt⟩
  intro c hc
  have hd₁ := hmid v₁ j₁ hk₁
  have hd₂ := hmid v₂ j₂ hk₂
  have hlt₁ : ∀ c < loc.kk g, sr2lakfAbuC loc D π v₁ j₁ s g c < loc.abu g :=
    fun c hc => (hd₁ c hc).2
  have hlt₂ : ∀ c < loc.kk g, sr2lakfAbuC loc D π v₂ j₂ s g c < loc.abu g :=
    fun c hc => (hd₂ c hc).2
  have e₁ := sr2itEncD_lt hlt₁
  have e₂ := sr2itEncD_lt hlt₂
  unfold sr2lakfAbu at h
  rw [hBg, Nat.mod_eq_of_lt e₁, Nat.mod_eq_of_lt e₂] at h
  have hdig : incDigit (loc.abu g) _ c = incDigit (loc.abu g) _ c := congrArg (incDigit (loc.abu g) · c) h
  rw [sr2itEncD_digit hab hlt₁ c hc, sr2itEncD_digit hab hlt₂ c hc, (hd₁ c hc).1,
    (hd₂ c hc).1] at hdig
  unfold Sr2IncRec.mid at hdig
  have := congrArg (· / (loc.R g).E) hdig
  rwa [sr2if_mid_div (hE v₁ j₁ c), sr2if_mid_div (hE v₂ j₂ c)] at this

/-- The group tables are `0/1`. -/
theorem sr2lakf_tabs_bin (loc : Sr2lakLoc) (g a b c : ℕ) :
    loc.tabs g a b c = 0 ∨ loc.tabs g a b c = 1 :=
  sr2itPowTab_bin _ _ (fun a b c => by unfold Sr2IncRec.phi; split_ifs <;> simp) a b c

/-- **`phi_on` blockwise**: at an enabled donor the group table is `1`. -/
theorem sr2lakf_tabs_on {numI w : ℕ} {inst : SrListInst numR numI numJ w}
    (hloc : Sr2lakLocOK ent loc) (hD : Sr2lakPtsOK inst π ent t loc D)
    (v : Fin numR) (j : Fin numJ) (hne : (inst.L v j).Nonempty) (s : ℕ) (hs : s < t) (g : ℕ)
    (hg : g < (sr2lnkfUs ent).length) :
    loc.tabs g (sr2lakfAcu loc D ent (v, π j) s g) (sr2lakfAbu loc D π ent v j s g)
      (sr2lakfCu loc D ent (v, π j) s g) = 1 := by
  obtain ⟨hV, hA, hB, hab, hE0, hKE, hAg, hBg, hCg⟩ := hloc g hg
  set R := loc.R g with hR
  have hacuC : ∀ c < loc.kk g, sr2lakfAcuC loc D (v, π j) s g c < R.A :=
    fun c _ => Nat.mod_lt _ hA
  have hcuC : ∀ c < loc.kk g, sr2lakfCuC loc D (v, π j) s g c < R.B :=
    fun c _ => Nat.mod_lt _ hB
  have habuC : ∀ c < loc.kk g, sr2lakfAbuC loc D π v j s g c < loc.abu g :=
    fun c _ => Nat.mod_lt _ hab
  unfold Sr2lakLoc.tabs sr2itPowTab
  refine Finset.prod_eq_one fun c hc => ?_
  have hc' : c < loc.kk g := Finset.mem_range.mp hc
  have e1 : incDigit (loc.ub g).1 (sr2lakfAcu loc D ent (v, π j) s g) c =
      sr2lakfAcuC loc D (v, π j) s g c := by
    unfold sr2lakfAcu
    rw [hAg, Nat.mod_eq_of_lt (sr2itEncD_lt hacuC)]
    exact sr2itEncD_digit hA hacuC c hc'
  have e2 : incDigit (loc.ub g).2.1 (sr2lakfAbu loc D π ent v j s g) c =
      sr2lakfAbuC loc D π v j s g c := by
    unfold sr2lakfAbu
    rw [hBg, Nat.mod_eq_of_lt (sr2itEncD_lt habuC)]
    exact sr2itEncD_digit hab habuC c hc'
  have e3 : incDigit (loc.ub g).2.2 (sr2lakfCu loc D ent (v, π j) s g) c =
      sr2lakfCuC loc D (v, π j) s g c := by
    unfold sr2lakfCu
    rw [hCg, Nat.mod_eq_of_lt (sr2itEncD_lt hcuC)]
    exact sr2itEncD_digit hB hcuC c hc'
  rw [e1, e2, e3]
  obtain ⟨hy, hk, hin⟩ := hD.inc v j hne s hs g hg c hc'
  obtain ⟨hm, hlt, hinc, hord⟩ := sr2lakf_local hV hB hy hk hin
  have hA' : sr2lakfAcuC loc D (v, π j) s g c = R.preF (D.y (v, π j) s g c) / R.B := hm
  have hO : sr2lakfOrdC loc D π v j s g c =
      R.ordOf (D.key v j s g c) (R.preF (D.y (v, π j) s g c) / R.B)
        (R.preF (D.y (v, π j) s g c) % R.B) := by
    unfold sr2lakfOrdC sr2lakfCuC; rw [hA']; exact ite_eq_left_iff.mpr fun h => absurd hord h
  have hmid : R.mid (D.key v j s g c) (sr2lakfOrdC loc D π v j s g c) < loc.abu g := by
    rw [hO]; exact lt_of_lt_of_le (Sr2IncRec.mid_lt hk hord) hKE
  have hAb : sr2lakfAbuC loc D π v j s g c = R.mid (D.key v j s g c)
      (R.ordOf (D.key v j s g c) (R.preF (D.y (v, π j) s g c) / R.B)
        (R.preF (D.y (v, π j) s g c) % R.B)) := by
    unfold sr2lakfAbuC; rw [← hR, Nat.mod_eq_of_lt hmid, hO]
  rw [hA', hAb]
  exact Sr2IncRec.phi_at_ordOf hV hk hlt (Nat.mod_lt _ hB) hinc

end Sound

/-- **Global uniqueness of the suffix** (local functionality of the whole block table): for every
`acu < ACU`, `abu < ABU`, at most one `cu < CU` has a nonzero entry of `Φ`. -/
theorem sr2lakf_locFun (ent : List IncFactor × ℕ) (t : ℕ) (loc : Sr2lakLoc) {numR numJ nP : ℕ}
    (D : Sr2lakPts numR numJ nP) (π : Fin numJ → Fin nP) (hloc : Sr2lakLocOK ent loc) :
    Sr2lnkLocFun (sr2lakfFrame ent t loc D π).dims (sr2lakfFrame ent t loc D π).Φ := by
  obtain ⟨hA, hB, hC⟩ := sr2lnkf_prods ent
  have hdims : (sr2lakfFrame ent t loc D π).dims = incMixDims ent.1 ent.2 := rfl
  rw [hdims]
  refine sr2lnk_locFun_split (sr2lnkfUs ent) loc.tabs _ hA.symm hB.symm hC.symm fun g hg => ?_
  obtain ⟨-, -, hBp, -, -, -, -, -, hCg⟩ := hloc g hg
  have : ((sr2lnkfUs ent).map (·.2.2)).getD g 1 = (loc.R g).B ^ loc.kk g := hCg
  rw [this]
  exact sr2lsf_powTab_grpFun (loc.ub g) (loc.kk g) hBp (sr2lnk_incRec_grpFun (loc.R g) _)

/-- **Soundness of the affine frame.** -/
theorem sr2lakf_ok {numR numI numJ w nP : ℕ} {menu : List (List IncFactor × ℕ)}
    {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {ent : List IncFactor × ℕ}
    {t : ℕ} {loc : Sr2lakLoc} {D : Sr2lakPts numR numJ nP}
    (hent : ent ∈ menu) (hI : numI ≤ (incMixDims ent.1 ent.2).BC ^ t)
    (hRP : D.nRP ≤ (incMixDims ent.1 ent.2).AC ^ t) (hMP : D.nMP ≤ (incMixDims ent.1 ent.2).AB ^ t)
    (hloc : Sr2lakLocOK ent loc) (hD : Sr2lakPtsOK inst π ent t loc D) :
    Sr2lcFrameOK menu inst π (sr2lakfFrame ent t loc D π) := by
  refine sr2lnkf_ok (sr2lakfAddr ent t loc D π) loc.tabs hent hI hRP hMP
    (sr2lakf_tabs_bin loc) ?_ ?_ ?_ ?_
  · intro g hg
    obtain ⟨-, -, hB, -, -, -, -, -, hCg⟩ := hloc g hg
    rw [hCg]
    exact sr2lsf_powTab_grpFun (loc.ub g) (loc.kk g) hB (sr2lnk_incRec_grpFun (loc.R g) _)
  · intro v j hne s hs g hg
    exact sr2lakf_tabs_on hloc hD v j hne s hs g hg
  · intro v₁ v₂ j₁ j₂ h₁ h₂ ho hm habu
    refine hD.dec v₁ v₂ j₁ j₂ h₁ h₂ ho hm fun s hs g hg => ?_
    exact sr2lakf_key_of_abu hloc hg (fun c hc => (hD.inc v₁ j₁ h₁ s hs g hg c hc).2.1)
      (fun c hc => (hD.inc v₂ j₂ h₂ s hs g hg c hc).2.1) (habu s hs g hg)
  · intro P Q _ _ _ hc
    exact sr2lakCls_inj numR nP hc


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
# W16(a) affine kind, item 2/3: the affine frame family (`ModSr2LayAffineKindFam`)

Two layers (main's design, hub request):

* **Node-free layer** (no `Sr2NodeSpec`/`Sr2LaySpec`). `Sr2lakDat numR numJ nP` is the data of one
  affine frame: entry, power, constant local W12 tables (`Sr2lakLoc`), point/donor data
  (`Sr2lakPts`) and an edge labelling (`Sr2lvtLab`, single receiver: label `0`, `nPv = nP`).
  `Sr2lakFD numR numJ w nP` adds the digit space `Fin nd → Fin rad`, the estimator `pe, peB`
  and the histogram tile. `sr2lakFamOf fd inst π rd : Sr2lcFam` is the family:
  `frame φ = sr2lakfFrame …`, `tups φ ξ = sr2lvtTups inst π (frame φ) rd ξ lab`,
  `etup φ = lab.etup`.
  - `sr2lakFamOf_frameOK`: frame soundness at a digit vector (from `sr2lakf_ok`).
  - `sr2lakFamOf_tupOK`: the tuple fields (`exact_cnt`, `exact_sum`, `inc`, `etup_lt`, `pre_ne`,
    `epre_lt`) from `Sr2lvtLabOK`/`Sr2lvtRpOK` (`sr2lvt_*`).
* **Node layer.** `Sr2lakGeoMap` gives a node-free family datum for every
  `(η, N, es, inst, π, rd)`, and `sr2lakFam geo : ℚ → Sr2lcFamMap` is the node's family map.

**Remaining, in order:**
1.
   For an instance and digits it must give:
   * `ent, t` from the grouping (`sr2lnk_group` with `c_j = sr2lakCost L j`, `Lr ≈ (1+O(η)) log₂ N`).
   * `loc`: one constant W12 record per type (`sr2if_balanced_exists` on the instance-independent
     local incidence key ↦ local names; `kk g = k_j`; `abu g = ABU` of one block). Choose it by
     finite search (`sr2lsf_exists_tests_le`), conditioning on good local maps.
   * `pts`. The local name `y` is the local pure-orbit representative of the block's omitted word.
     The key is (omitted sources, a_proj, J(x,a)). `outer` is (unused sources, canonA of the
     global fixed word). `rpre` is (unused targets, rank in the tuple of local pure orbits).
     `mpre` is (slot, encoded (a, x̂), remaining omitted sources).
   * `lab` (single receiver, label 0). τ = (pop, donor and receiver visible labels, Δx, Δz₀),
     and it **must be pair-level**: `etup x` depends only on (x.1, π x.2.1, x.2.2) (hub
     requirement). The child row is the common target positions; `ename` is donor free sources
     plus slot. `vOf, jOf` decode them.
2. Then the hypotheses of `sr2lakFamOf_frameOK` (`hI, hRP, hMP` = sizes; `Sr2lakLocOK`;
   `Sr2lakPtsOK.inc` = the donor's own local name is incident to its key; `.dec` = invert `E x̂`
   and the fixed frame), and of `sr2lakFamOf_tupOK` (`Sr2lvtLabOK`, `Sr2lvtRpOK`).
3. The remaining `Sr2lcFamOK` fields: price/isize/tlog/tsz/hist/work (sizes), keycls, cand
   (preimage `lMass`), shape (lMass is phase-independent, not covered by `sr2lvt_shape`),
   pop_lt/sig_len/sig_le, child_R/child_G (`cross` of Sr2LaySpecOK), sizes, sz.
4. The RAM half `Sr2lakRam S L n geo kη` at the concrete `geo`.

Pitfall: `sr2lakFamOf` takes `nPv = nP`, so `fam.pv π = π` and `fam.box a = a` hold by `rfl`
(`sr2lakFamOf_pv`, `sr2lakFamOf_box`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Node-free layer -/

/-- **One affine frame's data**: entry, power, local tables, points and edge labelling. -/
structure Sr2lakDat (numR numJ nP : ℕ) where
  ent : List IncFactor × ℕ
  t : ℕ
  loc : Sr2lakLoc
  pts : Sr2lakPts numR numJ nP
  lab : Sr2lvtLab numR numJ nP

/-- The frame of a datum. -/
def Sr2lakDat.frame {numR numJ nP : ℕ} (d : Sr2lakDat numR numJ nP) (π : Fin numJ → Fin nP) :
    Sr2lcFrame numR numJ nP :=
  sr2lakfFrame d.ent d.t d.loc d.pts π

/-- **Node-free family datum**: digits, a frame datum per digit vector, estimator, tile. -/
structure Sr2lakFD (numR numJ w nP : ℕ) where
  nd : ℕ
  rad : ℕ
  dat : (Fin nd → Fin rad) → Sr2lakDat numR numJ nP
  pe : List ℕ → ℕ
  peB : ℕ
  si : ℕ
  tile : ℚ × ℚ × ℚ

/-- **The affine frame family** of a node-free datum on an instance. -/
def sr2lakFamOf {numR numI numJ w nP : ℕ} (fd : Sr2lakFD numR numJ w nP)
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) :
    Sr2lcFam numR numJ w nP where
  nd := fd.nd
  rad := fd.rad
  nPv := nP
  hPv := le_rfl
  frame φ := (fd.dat φ).frame π
  tups φ ξ := sr2lvtTups inst π ((fd.dat φ).frame π) rd ξ (fd.dat φ).lab
  etup φ := (fd.dat φ).lab.etup
  pe := fd.pe
  peB := fd.peB
  si := fd.si
  tile := fd.tile

section NodeFree

variable {numR numI numJ w nP : ℕ} (fd : Sr2lakFD numR numJ w nP)
  (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)

/-- Single receiver: the pool box is the pool range. -/
theorem sr2lakFamOf_pv : (sr2lakFamOf fd inst π rd).pv π = π := rfl


/-- **Frame soundness** at a digit vector. -/
theorem sr2lakFamOf_frameOK {menu : List (List IncFactor × ℕ)} (φ : Fin fd.nd → Fin fd.rad)
    (hent : (fd.dat φ).ent ∈ menu)
    (hI : numI ≤ (incMixDims (fd.dat φ).ent.1 (fd.dat φ).ent.2).BC ^ (fd.dat φ).t)
    (hRP : (fd.dat φ).pts.nRP ≤ (incMixDims (fd.dat φ).ent.1 (fd.dat φ).ent.2).AC ^ (fd.dat φ).t)
    (hMP : (fd.dat φ).pts.nMP ≤ (incMixDims (fd.dat φ).ent.1 (fd.dat φ).ent.2).AB ^ (fd.dat φ).t)
    (hloc : Sr2lakLocOK (fd.dat φ).ent (fd.dat φ).loc)
    (hD : Sr2lakPtsOK inst π (fd.dat φ).ent (fd.dat φ).t (fd.dat φ).loc (fd.dat φ).pts) :
    Sr2lcFrameOK menu inst ((sr2lakFamOf fd inst π rd).pv π)
      ((sr2lakFamOf fd inst π rd).frame φ) :=
  sr2lakf_ok hent hI hRP hMP hloc hD

/-- **The tuple fields** of `Sr2lcFamOK` at a digit vector whose labelling is exact. -/
theorem sr2lakFamOf_tupOK (φ : Fin fd.nd → Fin fd.rad)
    (hlab : Sr2lvtLabOK inst π ((fd.dat φ).frame π) (fd.dat φ).lab)
    (hrp : Sr2lvtRpOK inst π ((fd.dat φ).frame π) (fd.dat φ).lab)
    (hmono : ∀ v < numR, rd.eOff v ≤ rd.eOff (v + 1)) :
    let fam := sr2lakFamOf fd inst π rd
    (∀ ξ (v : Fin numR) (p : ℕ), rd.eOff v.val ≤ p → p < rd.eOff (v.val + 1) →
      ∀ a : Fin nP, sr2stFCnt (fam.tups φ ξ) p a =
        (sr2lcFor inst (fam.pv π) (fam.frame φ) ξ v (rd.eI p) (rd.eD p) (fam.box a)).card) ∧
    (∀ ξ (v : Fin numR) (p : ℕ), rd.eOff v.val ≤ p → p < rd.eOff (v.val + 1) →
      ∀ a : Fin nP, sr2stFSum (fam.tups φ ξ) p a =
        ∑ q ∈ sr2lcFor inst (fam.pv π) (fam.frame φ) ξ v (rd.eI p) (rd.eD p) (fam.box a),
          q.2.1.val) ∧
    (∀ x ∈ sr2lcEdges inst (fam.pv π) (fam.frame φ), fam.etup φ x < (fam.tups φ sr2lcξ0).length) ∧
    (∀ ξ τ (hτ : τ < (fam.tups φ ξ).length) (w' : ℕ) (hw : w' ≤ w),
      ((fam.tups φ ξ)[τ]).redI w' hw ≤
        sr2lcInc inst (fam.pv π) (fam.frame φ) rd ξ (fam.etup φ) τ w' hw) ∧
    (∀ ξ, ∀ c ∈ fam.tups φ ξ,
      (∀ ρ i' e, e ∈ c.ti.E ρ i' → (c.ePre ρ i' e).Nonempty) ∧
        (∀ ρ j' l, l ∈ c.ti.L ρ j' → (c.lPre ρ j' l).Nonempty)) ∧
    (∀ ξ, ∀ c ∈ fam.tups φ ξ, ∀ ρ i' e, ∀ q ∈ c.ePre ρ i' e, q.1 < rd.eOff numR) := by
  intro fam
  refine ⟨fun ξ v p h1 h2 a =>
      sr2lvt_fCnt inst π _ rd ξ _ hlab hrp hmono v p h1 h2 a,
    fun ξ v p h1 h2 a => sr2lvt_fSum inst π _ rd ξ _ hlab hrp hmono v p h1 h2 a,
    fun x hx => ?_, fun ξ τ hτ w' hw => ?_, fun ξ c hc => ?_, fun ξ c hc => ?_⟩
  · show (fd.dat φ).lab.etup x < (sr2lvtTups inst π ((fd.dat φ).frame π) rd sr2lcξ0 _).length
    rw [sr2lvt_len]
    exact (hlab x hx).1
  · have e := sr2lvt_get inst π ((fd.dat φ).frame π) rd ξ (fd.dat φ).lab τ hτ
    have := (sr2lvt_redI inst π _ rd ξ _ hlab hrp τ w' hw).le
    rw [← e] at this
    exact this
  · obtain ⟨τ, -, rfl⟩ := sr2lvt_mem inst π _ rd ξ _ hc
    exact sr2lvt_pre_ne inst π _ rd ξ _ hlab τ
  · obtain ⟨τ, -, rfl⟩ := sr2lvt_mem inst π _ rd ξ _ hc
    exact sr2lvt_epre_lt inst π _ rd ξ _ hmono τ

/-- Populations, crossing counts and child sizes of the tuples are the labelling's. -/
theorem sr2lakFamOf_tup_mem (φ : Fin fd.nd → Fin fd.rad) (ξ : ℕ → ZMod (2 ^ w))
    {c : Sr2Tup numR numJ w nP} (hc : c ∈ (sr2lakFamOf fd inst π rd).tups φ ξ) :
    ∃ τ < (fd.dat φ).lab.nT, c.pop = (fd.dat φ).lab.pop τ ∧ c.sig = (fd.dat φ).lab.sig τ ∧
      c.cR = (fd.dat φ).lab.cR τ ∧ c.cI = numI ∧ c.cJ = (fd.dat φ).lab.cJ τ ∧
      c.ti.capA = sr2lvtCapA rd numR := by
  obtain ⟨τ, hτ, rfl⟩ := sr2lvt_mem inst π _ rd ξ _ hc
  exact ⟨τ, hτ, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Pair-level labelling** (hub requirement): the tuple of an edge depends only on the donor
point and the receiving point, not on the name beyond its pool. -/
def Sr2lakEtupPair {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (lab : Sr2lvtLab numR numJ nP) :
    Prop :=
  ∀ x y : Sr2lcEdge numR numJ nP, x.1 = y.1 → π x.2.1 = π y.2.1 → x.2.2 = y.2.2 →
    lab.etup x = lab.etup y

end NodeFree

/-! ## 2. Node layer -/

/-- **Degenerate data** (no rows or no names, so no labelling exists): a digit space, per digit
vector an entry, local tables and points (power `t` fixed), the estimator `pe, peB` and the
histogram tile. The geometry map uses the same digits, frames and estimator as the positive
family (GoodX refactor), so the core's frame selection applies unchanged. -/
structure Sr2lakDeg (numR numJ nP : ℕ) where
  nd : ℕ
  rad : ℕ
  ent : (Fin nd → Fin rad) → List IncFactor × ℕ
  t : ℕ
  loc : (Fin nd → Fin rad) → Sr2lakLoc
  pts : (Fin nd → Fin rad) → Sr2lakPts numR numJ nP
  pe : List ℕ → ℕ
  peB : ℕ
  si : ℕ
  tile : ℚ × ℚ × ℚ

/-- **The degenerate family** (`numR = 0` or `numJ = 0`): the datum's frame at every digit vector,
its estimator, no tuples. -/
def sr2lakDegFam {numR numJ w nP : ℕ} (d : Sr2lakDeg numR numJ nP) (π : Fin numJ → Fin nP) :
    Sr2lcFam numR numJ w nP where
  nd := d.nd
  rad := d.rad
  nPv := nP
  hPv := le_rfl
  frame φ := sr2lakfFrame (d.ent φ) d.t (d.loc φ) (d.pts φ) π
  tups _ _ := []
  etup _ _ := 0
  pe := d.pe
  peB := d.peB
  si := d.si
  tile := d.tile

/-- **A geometry map**: a node-free family datum for every slack, base, parameters, instance,
pool map and read layout with at least one row and one name (`Sr2lvtLab` needs default rows and
names), and a degenerate datum otherwise (same digits and estimator, no labelling). -/
structure Sr2lakGeoMap where
  fd : ℚ → (N : ℕ) → List ℕ → {numR numI numJ w nP : ℕ} → SrListInst numR numI numJ w →
    (Fin numJ → Fin nP) → Sr2lcRd numI w → 0 < numR → 0 < numJ → Sr2lakFD numR numJ w nP
  deg : ℚ → (N : ℕ) → List ℕ → {numR numI numJ w nP : ℕ} → SrListInst numR numI numJ w →
    (Fin numJ → Fin nP) → Sr2lcRd numI w → Sr2lakDeg numR numJ nP

/-- **The affine family map** of a geometry map. -/
def sr2lakFam (geo : Sr2lakGeoMap) : ℚ → Sr2lcFamMap :=
  fun η N es numR _ numJ _ _ inst π rd =>
    if h : 0 < numR ∧ 0 < numJ then sr2lakFamOf (geo.fd η N es inst π rd h.1 h.2) inst π rd
    else sr2lakDegFam (geo.deg η N es inst π rd) π

theorem sr2lakFam_pos (geo : Sr2lakGeoMap) (η : ℚ) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (rd : Sr2lcRd numI w) (hR : 0 < numR) (hJ : 0 < numJ) :
    sr2lakFam geo η N es inst π rd = sr2lakFamOf (geo.fd η N es inst π rd hR hJ) inst π rd := by
  simp [sr2lakFam, hR, hJ]

theorem sr2lakFam_deg (geo : Sr2lakGeoMap) (η : ℚ) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (rd : Sr2lcRd numI w) (h : ¬ (0 < numR ∧ 0 < numJ)) :
    sr2lakFam geo η N es inst π rd = sr2lakDegFam (geo.deg η N es inst π rd) π := by
  simp only [sr2lakFam, h, dite_false]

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
# W16(a) affine kind, item 1: the concrete prime-17 geometry (`ModSr2LayAffineKindGeo`)

Everything here is an explicit function of the **layout data** `Sr2lakLay` (block types, copies,
repetitions, hidden digit counts), the instance sizes and the digit vector. Nothing depends on the
`Sr2NodeSpec`, so the hub root uses the same construction (`srCert2Primary.aff`, one block type).

## Words of a point (field-major mixed radix)

A point `P = (v, a)`: the target word `v` and the pool word `a`, least significant field first:
* pool `a`: unused sources `US` bits | omitted sources `OS` bits | fixed sources `FS` bits |
  source label (`ap` bits of every block | `sp` base-17 spare digits of every block | `rl` bits
  of every block) | overflow.
* row `v`: unused targets `UT` | omitted targets `OT` | fixed targets `FT` | target label (`tp`
  bits | `rt` bits) | overflow.
Inside a section, block `β` owns a contiguous range (offsets are prefix sums in block order), and
inside a block, slot `p` owns `|mask_p|` source and `17 − |mask_p|` target bits.

## Physical and common site words

The physical word of slot `p` puts the slot's source bits at the mask positions (increasing
order) and its target bits elsewhere. A **frame** maps common site `q` to physical slot `π q`
with orientation `g_q`: `common q = g_q · phys (π q)` (`srAff17ActWord`). Fixed frames are indexed
by the full source label; omitted frames by the block's local key `(a_proj, t_proj)`.
The omitted common word subtracts the visible offset `L_β(a_proj, t_proj, J(0,a), P_β(0,0,a,t))`
(`L_β` the constant local linear table of the block type, `P_β` the random pure matrix).

## Action and canonical keys

`X = F₁₇^{dX}` (hidden `x`), `K = F₁₇^{dZ}` (hidden `z₀`). The action is `srPrime17Action PF PFO PO`
with `PF = E` (random), `PFO x = L(0, 0, J(x,0), P(x,0,0,0))`, `PO k = L(0,0,0,P(0,k,0,0))`, where
`J(x,a)` is the block's chunk of the mixed word `M(x,a) = x ++ (b + T x)` (`b` the spare source
digits, `T` random). Orders on words and group elements are explicit codes
(`finFunctionFinEquiv`), so the least representatives/transporters (`canonA/X/B/K`) are
computable by enumeration.

## Digits (`Sr2lakDig`)

One flat digit vector, radix `sr2lagRad lay` (`272 · nmax!`, divisible by every range). Families,
in order: `E` entries (`mF × dX`), `P` entries (per block `ρ_β × dIn`), `T` entries (`SP × dX`),
fixed frames (per full source label and block: one permutation digit and one orientation digit per
site), omitted frames (per block and local key: likewise). A choice of range `r` reads
`digit % r`; a permutation of `n` slots reads entry `digit % n!` of
`List.permutations (List.range n)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 0. Explicit orders -/

/-- A site word as a number `< 2^17`. -/
def sr2lagE17 : SrWord17 ≃ Fin (2 ^ 17) :=
  (Equiv.arrowCongr (Equiv.refl (Fin 17)) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- The code of a word of `m` sites. -/
def sr2lagCodeS (m : ℕ) (w : SrSites17 m) : ℕ :=
  (finFunctionFinEquiv (fun s : Fin m => sr2lagE17 (w s))).val

theorem sr2lagCodeS_inj (m : ℕ) : Function.Injective (sr2lagCodeS m) := by
  intro w₁ w₂ h
  have h1 := finFunctionFinEquiv.injective (Fin.ext h)
  funext s
  exact sr2lagE17.injective (congrFun h1 s)

/-- The code of a vector over `F₁₇`. -/
def sr2lagCodeV (d : ℕ) (x : Fin d → ZMod 17) : ℕ :=
  (finFunctionFinEquiv (x : Fin d → Fin 17)).val

theorem sr2lagCodeV_inj (d : ℕ) : Function.Injective (sr2lagCodeV d) := by
  intro x₁ x₂ h
  exact finFunctionFinEquiv.injective (Fin.ext h)

/-- The order on site words: by code. -/
@[instance_reducible]
def sr2lagOrdS (m : ℕ) : LinearOrder (SrSites17 m) :=
  LinearOrder.lift' (sr2lagCodeS m) (sr2lagCodeS_inj m)

/-- The order on `F₁₇` vectors: by code. -/
@[instance_reducible]
def sr2lagOrdV (d : ℕ) : LinearOrder (Fin d → ZMod 17) :=
  LinearOrder.lift' (sr2lagCodeV d) (sr2lagCodeV_inj d)

/-! ## 1. Block types and the layout -/

/-- **The local record of a refined type**: the W12 record `R` with middle radix `abu`, and one
incident pair `(y0, key0)` used by dummy copies. -/
structure Sr2lakRec where
  R : Sr2IncRec
  abu : ℕ
  y0 : ℕ
  key0 : ℕ

instance : Inhabited Sr2lakRec := ⟨⟨⟨1, 1, 1, 1, [], [], [], []⟩, 1, 0, 0⟩⟩

/-- **One affine base block type**: label widths, slot masks, unused widths, local chunk widths,
and the admissible local seeds (its refined types). -/
structure Sr2lakTy where
  /-- projected source-label bits `a_proj` -/
  ap : ℕ
  /-- spare source-label digits (base 17), fed to the mixed word -/
  sp : ℕ
  /-- remaining source-label bits -/
  rl : ℕ
  /-- projected target-label bits `t_proj` -/
  tp : ℕ
  /-- remaining target-label bits -/
  rt : ℕ
  /-- fixed slot masks (17-bit, source positions) -/
  fM : List ℕ
  /-- omitted slot masks -/
  oM : List ℕ
  uS : ℕ
  uT : ℕ
  /-- digits of the mixed word `J` owned by the block -/
  nJ : ℕ
  /-- local pure input digits `ρ_β` -/
  rho : ℕ
  /-- the constant local linear table (site `q` × input `c`, inputs `(ap, tp, nJ, rho)`) -/
  Lt : ℕ → ℕ → ZMod 17
  /-- dense base type: trivial local names and keys, the whole pure orbit goes to the row prefix -/
  dense : Bool
  /-- the base incidence factor (its multiplicity is replaced by the copy count of a group) -/
  fac : IncFactor
  /-- the local record of each refined type, by its seed code (`sr2lagSeedCode`) -/
  recs : ℕ → Sr2lakRec

namespace Sr2lakTy

variable (τ : Sr2lakTy)

/-- Source bits of a mask. -/
def pop (r : ℕ) : ℕ := (srMaskSet17 r).card

/-- Fixed and omitted slot counts. -/
def nF : ℕ := τ.fM.length
def nO : ℕ := τ.oM.length

/-- Source/target bits of the fixed and omitted sections of one block. -/
def fS : ℕ := (τ.fM.map pop).sum
def fT : ℕ := 17 * τ.nF - τ.fS
def oS : ℕ := (τ.oM.map pop).sum
def oT : ℕ := 17 * τ.nO - τ.oS

/-- Local key space `(omitted sources, a_proj, J)`. -/
def nKey : ℕ := 2 ^ τ.oS * 2 ^ τ.ap * 17 ^ τ.nJ

/-- Local table input width. -/
def nIn : ℕ := τ.ap + τ.tp + τ.nJ + τ.rho

end Sr2lakTy

/-- **The base layout**: `nTy` base types, `nB` blocks with their base types (block order),
`t` repetitions of the refined grouping, and the hidden digit counts. -/
structure Sr2lakLay where
  nTy : ℕ
  tys : ℕ → Sr2lakTy
  nB : ℕ
  blkTy : ℕ → ℕ
  t : ℕ
  dX : ℕ
  dZ : ℕ

namespace Sr2lakLay

variable (lay : Sr2lakLay)

/-- The base type of block `β`. -/
def ty (β : ℕ) : Sr2lakTy := lay.tys (lay.blkTy β)

/-- Prefix sum of a per-block width. -/
def off (f : Sr2lakTy → ℕ) (β : ℕ) : ℕ := ∑ i ∈ range β, f (lay.ty i)

/-- Total of a per-block width. -/
def tot (f : Sr2lakTy → ℕ) : ℕ := lay.off f lay.nB

/-! Section totals. -/
def US : ℕ := lay.tot (·.uS)
def OS : ℕ := lay.tot (·.oS)
def FS : ℕ := lay.tot (·.fS)
def AP : ℕ := lay.tot (·.ap)
def SP : ℕ := lay.tot (·.sp)
def RL : ℕ := lay.tot (·.rl)
def UT : ℕ := lay.tot (·.uT)
def OT : ℕ := lay.tot (·.oT)
def FT : ℕ := lay.tot (·.fT)
def TP : ℕ := lay.tot (·.tp)
def RT : ℕ := lay.tot (·.rt)
/-- Fixed and omitted site totals. -/
def mF : ℕ := lay.tot (·.nF)
def mO : ℕ := lay.tot (·.nO)
/-- Total local pure digits. -/
def RHO : ℕ := lay.tot (·.rho)
/-- Mixed word length `dX + SP` and the digits covered by the blocks' `J` chunks. -/
def JT : ℕ := lay.tot (·.nJ)

/-- Source label range: `2^AP · 17^SP · 2^RL`. -/
def labS : ℕ := 2 ^ lay.AP * 17 ^ lay.SP * 2 ^ lay.RL
/-- Target label range. -/
def labT : ℕ := 2 ^ lay.TP * 2 ^ lay.RT
/-- Field range of the pool word (below the overflow). -/
def srcW : ℕ := 2 ^ lay.US * 2 ^ lay.OS * 2 ^ lay.FS * lay.labS
/-- Field range of the row word. -/
def tgtW : ℕ := 2 ^ lay.UT * 2 ^ lay.OT * 2 ^ lay.FT * lay.labT

/-- The global fixed sites `(β, q)` and omitted sites, block-major. -/
def fSites : List (ℕ × ℕ) := (List.range lay.nB).flatMap fun β =>
  (List.range (lay.ty β).nF).map fun q => (β, q)
def oSites : List (ℕ × ℕ) := (List.range lay.nB).flatMap fun β =>
  (List.range (lay.ty β).nO).map fun q => (β, q)

/-- Input width of the pure matrices: `x`, `z₀`, source label coordinates, target label
coordinates. -/
def dIn : ℕ := lay.dX + lay.dZ + (lay.AP + lay.SP + lay.RL) + (lay.TP + lay.RT)

/-- Largest slot count of a block. -/
def nmax : ℕ := ((List.range lay.nB).map fun β => max (lay.ty β).nF (lay.ty β).nO).foldr max 0

end Sr2lakLay

/-! ## 2. Fields of a point -/

section Fields

variable (lay : Sr2lakLay)

/-- Bit `i` of the field of width `w` at offset `o` (in bits) of a number. -/
def sr2lagBit (x o i : ℕ) : Bool := (x / 2 ^ o).testBit i

/-- Pool fields: unused sources (bits `[0, US)`), omitted sources, fixed sources. -/
def sr2lagUS (a : ℕ) : ℕ := a % 2 ^ lay.US
def sr2lagOSb (a i : ℕ) : Bool := sr2lagBit a lay.US i
def sr2lagFSb (a i : ℕ) : Bool := sr2lagBit a (lay.US + lay.OS) i
/-- The source label `< labS`. -/
def sr2lagLabS (a : ℕ) : ℕ := a / (2 ^ lay.US * 2 ^ lay.OS * 2 ^ lay.FS) % lay.labS
/-- Pool overflow. -/
def sr2lagOvS (a : ℕ) : ℕ := a / lay.srcW

/-- Source label parts: `rl` bits (low), spare digits, `ap` bits (high). -/
def sr2lagRLb (ls i : ℕ) : Bool := (ls % 2 ^ lay.RL).testBit i
def sr2lagSPd (ls d : ℕ) : ZMod 17 := ((ls / 2 ^ lay.RL % 17 ^ lay.SP) / 17 ^ d % 17 : ℕ)
def sr2lagAPb (ls i : ℕ) : Bool := (ls / (2 ^ lay.RL * 17 ^ lay.SP)).testBit i

/-- Row fields. -/
def sr2lagUT (v : ℕ) : ℕ := v % 2 ^ lay.UT
def sr2lagOTb (v i : ℕ) : Bool := sr2lagBit v lay.UT i
def sr2lagFTb (v i : ℕ) : Bool := sr2lagBit v (lay.UT + lay.OT) i
def sr2lagLabT (v : ℕ) : ℕ := v / (2 ^ lay.UT * 2 ^ lay.OT * 2 ^ lay.FT) % lay.labT
def sr2lagOvT (v : ℕ) : ℕ := v / lay.tgtW
/-- Target label parts: `rt` bits (low), `tp` bits (high). -/
def sr2lagRTb (lt i : ℕ) : Bool := (lt % 2 ^ lay.RT).testBit i
def sr2lagTPb (lt i : ℕ) : Bool := (lt / 2 ^ lay.RT).testBit i

/-- Rank of position `i` among the source positions of a mask. -/
def sr2lagSRank (r i : ℕ) : ℕ := ((range i).filter fun i' => r.testBit i').card

/-- **Physical slot word** of a section: source bits `sb` and target bits `tb` of the block
section, slot offsets `so, to` (bits before the slot in the block section). -/
def sr2lagPhys (r : ℕ) (sb tb : ℕ → Bool) (so tO : ℕ) : SrWord17 := fun i =>
  if r.testBit i.val then sb (so + sr2lagSRank r i.val) else tb (tO + (i.val - sr2lagSRank r i.val))

/-- Source bits before slot `p` in a mask list, and target bits. -/
def sr2lagSlotS (ms : List ℕ) (p : ℕ) : ℕ := ((ms.take p).map Sr2lakTy.pop).sum
def sr2lagSlotT (ms : List ℕ) (p : ℕ) : ℕ := 17 * min p ms.length - sr2lagSlotS ms p

/-- Physical fixed word of point `(v, a)` at block `β`, slot `p`. -/
def sr2lagPhysF (v a β p : ℕ) : SrWord17 :=
  sr2lagPhys ((lay.ty β).fM.getD p 0) (sr2lagFSb lay a) (sr2lagFTb lay v)
    (lay.off (·.fS) β + sr2lagSlotS (lay.ty β).fM p) (lay.off (·.fT) β + sr2lagSlotT (lay.ty β).fM p)

/-- Physical omitted word. -/
def sr2lagPhysO (v a β p : ℕ) : SrWord17 :=
  sr2lagPhys ((lay.ty β).oM.getD p 0) (sr2lagOSb lay a) (sr2lagOTb lay v)
    (lay.off (·.oS) β + sr2lagSlotS (lay.ty β).oM p) (lay.off (·.oT) β + sr2lagSlotT (lay.ty β).oM p)

/-- Block `β`'s `a_proj` bits and `t_proj` bits as numbers (the local frame key). -/
def sr2lagAPblk (ls β : ℕ) : ℕ :=
  ∑ i ∈ range (lay.ty β).ap, if sr2lagAPb lay ls (lay.off (·.ap) β + i) then 2 ^ i else 0
def sr2lagTPblk (lt β : ℕ) : ℕ :=
  ∑ i ∈ range (lay.ty β).tp, if sr2lagTPb lay lt (lay.off (·.tp) β + i) then 2 ^ i else 0
/-- Block `β`'s omitted source bits as a number. -/
def sr2lagOSblk (a β : ℕ) : ℕ :=
  ∑ i ∈ range (lay.ty β).oS, if sr2lagOSb lay a (lay.off (·.oS) β + i) then 2 ^ i else 0

/-- Label coordinates over `F₁₇` (input of the pure matrices): source `ap` bits, spare digits,
`rl` bits, then target `tp` bits and `rt` bits. -/
def sr2lagLabCoord (ls lt c : ℕ) : ZMod 17 :=
  if c < lay.AP then (if sr2lagAPb lay ls c then 1 else 0)
  else if c < lay.AP + lay.SP then sr2lagSPd lay ls (c - lay.AP)
  else if c < lay.AP + lay.SP + lay.RL then (if sr2lagRLb lay ls (c - lay.AP - lay.SP) then 1 else 0)
  else if c < lay.AP + lay.SP + lay.RL + lay.TP then
    (if sr2lagTPb lay lt (c - lay.AP - lay.SP - lay.RL) then 1 else 0)
  else (if sr2lagRTb lay lt (c - lay.AP - lay.SP - lay.RL - lay.TP) then 1 else 0)

end Fields

/-! ## 3. Digits -/

section Digits

variable (lay : Sr2lakLay)

/-- The radix: divisible by `17`, `272` and every slot permutation count. -/
def sr2lagRad : ℕ := 272 * Nat.factorial lay.nmax

/-- Per-block width of a frame: one permutation digit and one orientation per slot. -/
def sr2lagFW (β : ℕ) : ℕ := 1 + (lay.ty β).nF
/-- Digit family offsets: `E`, `P`, `T`, fixed frames, omitted frames, end. -/
def sr2lagOffP : ℕ := lay.mF * lay.dX
def sr2lagOffT : ℕ := sr2lagOffP lay + lay.off (·.rho) lay.nB * lay.dIn
def sr2lagOffFF : ℕ := sr2lagOffT lay + lay.SP * lay.dX
/-- Fixed frame width per source label. -/
def sr2lagFFW : ℕ := ∑ β ∈ range lay.nB, sr2lagFW lay β
/-- Omitted frame digits: per block `β` and local key `κ < 2^(ap+tp)`, one permutation digit and
`nO` orientation digits. -/
def sr2lagOW (β : ℕ) : ℕ := 1 + (lay.ty β).nO
def sr2lagOffOF : ℕ := sr2lagOffFF lay + lay.labS * sr2lagFFW lay
def sr2lagOFoff (β : ℕ) : ℕ := ∑ i ∈ range β, 2 ^ ((lay.ty i).ap + (lay.ty i).tp) * sr2lagOW lay i
def sr2lagND : ℕ := sr2lagOffOF lay + sr2lagOFoff lay lay.nB

/-- A digit vector. -/
abbrev Sr2lakDig (lay : Sr2lakLay) := Fin (sr2lagND lay) → Fin (sr2lagRad lay)

variable {lay}

/-- Digit `i` as a number (`0` out of range). -/
def sr2lagD (φ : Sr2lakDig lay) (i : ℕ) : ℕ := if h : i < sr2lagND lay then (φ ⟨i, h⟩).val else 0

/-- A field element from digit `i`. -/
def sr2lagF17 (φ : Sr2lakDig lay) (i : ℕ) : ZMod 17 := (sr2lagD φ i % 17 : ℕ)

theorem sr2lag_unit_cop (d : ℕ) : Nat.Coprime (d % 16 + 1) 17 := by
  have h1 : d % 16 + 1 < 17 := by omega
  have h2 : 0 < d % 16 + 1 := by omega
  exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2
    fun h => absurd (Nat.le_of_dvd h2 h) (by omega))

/-- An orientation from a number: `(d % 16 + 1, d / 16 % 17)`. -/
def sr2lagAff (d : ℕ) : SrAff17 := (ZMod.unitOfCoprime (d % 16 + 1) (sr2lag_unit_cop d), (d / 16 % 17 : ℕ))

/-- A permutation of `n` slots from a number. -/
def sr2lagPerm (n d : ℕ) (q : ℕ) : ℕ :=
  ((List.permutations (List.range n)).getD (d % Nat.factorial n) (List.range n)).getD q q

/-- Matrix entries. -/
def sr2lagE (φ : Sr2lakDig lay) (s i : ℕ) : ZMod 17 := sr2lagF17 φ (s * lay.dX + i)
def sr2lagP (φ : Sr2lakDig lay) (β r c : ℕ) : ZMod 17 :=
  sr2lagF17 φ (sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn + c)
def sr2lagT (φ : Sr2lakDig lay) (d i : ℕ) : ZMod 17 := sr2lagF17 φ (sr2lagOffT lay + d * lay.dX + i)

/-- Fixed frame of source label `ls` at block `β`: common site `q` ↦ slot, orientation. -/
def sr2lagFFix (lay : Sr2lakLay) (ls β : ℕ) : ℕ :=
  sr2lagOffFF lay + ls * sr2lagFFW lay + ∑ i ∈ range β, sr2lagFW lay i
def sr2lagFSlot (φ : Sr2lakDig lay) (ls β q : ℕ) : ℕ :=
  sr2lagPerm (lay.ty β).nF (sr2lagD φ (sr2lagFFix lay ls β)) q
def sr2lagFOri (φ : Sr2lakDig lay) (ls β q : ℕ) : SrAff17 :=
  sr2lagAff (sr2lagD φ (sr2lagFFix lay ls β + 1 + q))

/-- Omitted frame of local key `κ` at block `β`. -/
def sr2lagOFix (lay : Sr2lakLay) (β κ : ℕ) : ℕ :=
  sr2lagOffOF lay + sr2lagOFoff lay β + κ * sr2lagOW lay β
def sr2lagOSlot (φ : Sr2lakDig lay) (β κ q : ℕ) : ℕ :=
  sr2lagPerm (lay.ty β).nO (sr2lagD φ (sr2lagOFix lay β κ)) q
def sr2lagOOri (φ : Sr2lakDig lay) (β κ q : ℕ) : SrAff17 :=
  sr2lagAff (sr2lagD φ (sr2lagOFix lay β κ + 1 + q))

/-- Code width of one local key's omitted frame: `nO! · 272^nO`. -/
def sr2lagSeedW (τ : Sr2lakTy) : ℕ := Nat.factorial τ.nO * 272 ^ τ.nO

/-- Number of seeds (refined types) of a base type: `(nO! · 272^nO)^(2^(ap+tp))`. -/
def sr2lagNSeed (τ : Sr2lakTy) : ℕ := sr2lagSeedW τ ^ 2 ^ (τ.ap + τ.tp)

/-- Code of the omitted frame of local key `κ` at block `β`, `< sr2lagSeedW`. -/
def sr2lagKCode (φ : Sr2lakDig lay) (β κ : ℕ) : ℕ :=
  sr2lagD φ (sr2lagOFix lay β κ) % Nat.factorial (lay.ty β).nO +
    Nat.factorial (lay.ty β).nO * ∑ q ∈ range (lay.ty β).nO,
      272 ^ q * (sr2lagD φ (sr2lagOFix lay β κ + 1 + q) % 272)

/-- **The seed code of block `β`**: its whole omitted frame table, mixed radix over local keys.
The refined type of `β` is `(blkTy β, seed code)`. -/
def sr2lagSeedCode (φ : Sr2lakDig lay) (β : ℕ) : ℕ :=
  ∑ κ ∈ range (2 ^ ((lay.ty β).ap + (lay.ty β).tp)), sr2lagSeedW (lay.ty β) ^ κ * sr2lagKCode φ β κ

end Digits

/-! ## 4. Linear maps and the action -/

section Action

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- The mixed word `M(x, b) = x ++ (b + T x)` at coordinate `m < dX + SP`. -/
def sr2lagM (x : Fin lay.dX → ZMod 17) (b : ℕ → ZMod 17) (m : ℕ) : ZMod 17 :=
  if h : m < lay.dX then x ⟨m, h⟩
  else b (m - lay.dX) + ∑ i : Fin lay.dX, sr2lagT φ (m - lay.dX) i * x i

/-- Block `β`'s chunk of the mixed word. -/
def sr2lagJ (x : Fin lay.dX → ZMod 17) (b : ℕ → ZMod 17) (β c : ℕ) : ZMod 17 :=
  sr2lagM φ x b (lay.off (·.nJ) β + c)

/-- Pure output of block `β` at input `(x, z, ls, lt)` (label coordinates `lc`). -/
def sr2lagPout (x : Fin lay.dX → ZMod 17) (z : Fin lay.dZ → ZMod 17) (lc : ℕ → ZMod 17)
    (β r : ℕ) : ZMod 17 :=
  (∑ i : Fin lay.dX, sr2lagP φ β r i * x i) +
    (∑ i : Fin lay.dZ, sr2lagP φ β r (lay.dX + i) * z i) +
    ∑ c ∈ range (lay.AP + lay.SP + lay.RL + (lay.TP + lay.RT)),
      sr2lagP φ β r (lay.dX + lay.dZ + c) * lc c

/-- The local table at block `β`, omitted site `q`, on a local input `inp`. -/
def sr2lagLoc (β q : ℕ) (inp : ℕ → ZMod 17) : ZMod 17 :=
  ∑ c ∈ range (lay.ty β).nIn, (lay.ty β).Lt q c * inp c

/-- Local input `(ap bits, tp bits, J, pure)`. -/
def sr2lagInp (β : ℕ) (apb tpb : ℕ → ZMod 17) (J pr : ℕ → ZMod 17) (c : ℕ) : ZMod 17 :=
  if c < (lay.ty β).ap then apb c else if c < (lay.ty β).ap + (lay.ty β).tp then tpb (c - (lay.ty β).ap)
  else if c < (lay.ty β).ap + (lay.ty β).tp + (lay.ty β).nJ then J (c - (lay.ty β).ap - (lay.ty β).tp)
  else pr (c - (lay.ty β).ap - (lay.ty β).tp - (lay.ty β).nJ)

/-- Global site `s` ↦ `(β, q)`. -/
def sr2lagFS (s : ℕ) : ℕ × ℕ := lay.fSites.getD s (0, 0)
def sr2lagOS (s : ℕ) : ℕ × ℕ := lay.oSites.getD s (0, 0)

/-- Hidden omitted shift at `(β, q)` of `(x, k)`. -/
def sr2lagOH (x : Fin lay.dX → ZMod 17) (k : Fin lay.dZ → ZMod 17) (β q : ℕ) : ZMod 17 :=
  sr2lagLoc (lay := lay) β q (sr2lagInp (lay := lay) β (fun _ => 0) (fun _ => 0)
    (sr2lagJ φ x (fun _ => 0) β) (sr2lagPout φ x k (fun _ => 0) β))

/-- `PF = E`. -/
def sr2lagPF : (Fin lay.dX → ZMod 17) →+ (Fin lay.mF → ZMod 17) where
  toFun x s := ∑ i : Fin lay.dX, sr2lagE φ s i * x i
  map_zero' := by funext s; simp
  map_add' x y := by funext s; simp [mul_add, Finset.sum_add_distrib]

theorem sr2lag_loc_add (β q : ℕ) (f g : ℕ → ZMod 17) :
    sr2lagLoc (lay := lay) β q (fun c => f c + g c) =
      sr2lagLoc (lay := lay) β q f + sr2lagLoc (lay := lay) β q g := by
  simp [sr2lagLoc, mul_add, Finset.sum_add_distrib]

theorem sr2lag_inp_add (β : ℕ) (a₁ a₂ b₁ b₂ J₁ J₂ p₁ p₂ : ℕ → ZMod 17) (c : ℕ) :
    sr2lagInp (lay := lay) β (fun i => a₁ i + a₂ i) (fun i => b₁ i + b₂ i)
        (fun i => J₁ i + J₂ i) (fun i => p₁ i + p₂ i) c =
      sr2lagInp (lay := lay) β a₁ b₁ J₁ p₁ c + sr2lagInp (lay := lay) β a₂ b₂ J₂ p₂ c := by
  unfold sr2lagInp; split_ifs <;> rfl

theorem sr2lag_M_add (x₁ x₂ : Fin lay.dX → ZMod 17) (m : ℕ) :
    sr2lagM φ (x₁ + x₂) (fun _ => 0) m = sr2lagM φ x₁ (fun _ => 0) m + sr2lagM φ x₂ (fun _ => 0) m := by
  unfold sr2lagM; split_ifs <;> simp [mul_add, Finset.sum_add_distrib]

theorem sr2lag_Pout_add (x₁ x₂ : Fin lay.dX → ZMod 17) (z₁ z₂ : Fin lay.dZ → ZMod 17) (β r : ℕ) :
    sr2lagPout φ (x₁ + x₂) (z₁ + z₂) (fun _ => 0) β r =
      sr2lagPout φ x₁ z₁ (fun _ => 0) β r + sr2lagPout φ x₂ z₂ (fun _ => 0) β r := by
  simp only [sr2lagPout, Pi.add_apply, mul_add, Finset.sum_add_distrib, mul_zero,
    Finset.sum_const_zero, add_zero]
  ring

theorem sr2lag_OH_add (x₁ x₂ : Fin lay.dX → ZMod 17) (k₁ k₂ : Fin lay.dZ → ZMod 17) (β q : ℕ) :
    sr2lagOH φ (x₁ + x₂) (k₁ + k₂) β q = sr2lagOH φ x₁ k₁ β q + sr2lagOH φ x₂ k₂ β q := by
  unfold sr2lagOH
  rw [← sr2lag_loc_add]
  congr 1; funext c
  rw [← sr2lag_inp_add]
  have hJ : sr2lagJ φ (x₁ + x₂) (fun _ => 0) β =
      fun i => sr2lagJ φ x₁ (fun _ => 0) β i + sr2lagJ φ x₂ (fun _ => 0) β i := by
    funext i; unfold sr2lagJ; exact sr2lag_M_add φ x₁ x₂ _
  have hP : sr2lagPout φ (x₁ + x₂) (k₁ + k₂) (fun _ => 0) β =
      fun i => sr2lagPout φ x₁ k₁ (fun _ => 0) β i + sr2lagPout φ x₂ k₂ (fun _ => 0) β i := by
    funext i; exact sr2lag_Pout_add φ x₁ x₂ k₁ k₂ β i
  rw [hJ, hP]
  simp only [add_zero]

theorem sr2lag_OH_zero (β q : ℕ) : sr2lagOH φ 0 0 β q = 0 := by
  have h := sr2lag_OH_add φ 0 0 0 0 β q
  simp only [add_zero] at h
  exact left_eq_add.mp h |>.symm ▸ rfl

/-- `PFO x = L(0, 0, J(x,0), P(x,0,0,0))`. -/
def sr2lagPFO : (Fin lay.dX → ZMod 17) →+ (Fin lay.mO → ZMod 17) where
  toFun x s := sr2lagOH φ x 0 (sr2lagOS (lay := lay) s).1 (sr2lagOS (lay := lay) s).2
  map_zero' := by funext s; exact sr2lag_OH_zero φ _ _
  map_add' x y := by
    funext s
    have := sr2lag_OH_add φ x y 0 0 (sr2lagOS (lay := lay) s).1 (sr2lagOS (lay := lay) s).2
    simpa using this

/-- `PO k = L(0, 0, 0, P(0,k,0,0))`. -/
def sr2lagPO : (Fin lay.dZ → ZMod 17) →+ (Fin lay.mO → ZMod 17) where
  toFun k s := sr2lagOH φ 0 k (sr2lagOS (lay := lay) s).1 (sr2lagOS (lay := lay) s).2
  map_zero' := by funext s; exact sr2lag_OH_zero φ _ _
  map_add' x y := by
    funext s
    have := sr2lag_OH_add φ 0 0 x y (sr2lagOS (lay := lay) s).1 (sr2lagOS (lay := lay) s).2
    simpa using this

/-- **The action** at a digit vector. -/
def sr2lagAct : TransporterAction (Fin lay.dX → ZMod 17) (Fin lay.dZ → ZMod 17)
    (SrSites17 lay.mF) (SrSites17 lay.mO) :=
  srPrime17Action (sr2lagPF φ) (sr2lagPFO φ) (sr2lagPO φ)

end Action

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind, item 1: points, canonical keys and the frame data
(`ModSr2LayAffineKindGeoPts`)

At a digit vector `φ` of a layout `lay`:
* `sr2lagU φ v a`, `sr2lagV φ v a`: the common fixed and omitted words of the point `(v, a)`
  (frames undone; omitted visible offset subtracted);
* `sr2lagPt φ v a : PhysPoint`: invariant coordinates `((unused sources, pool overflow), (unused
  targets, row overflow))`, label `(source label, target label)`, and the two words;
* canonical data (`sr2lagCA/CX/CB/CK`, explicit orders): fixed representative and transporter,
  pure representative and transporter (ModSrCoreMath `canonA/X/B/K` of `sr2lagAct φ`);
* local names: the block's local pure representative of `canonB` (local group: the pure part
  of the block's local table), indexed among all local representatives of the block;
* `sr2lagPts`: the `Sr2lakPts` of the frame. Outer bin = (invariant source, rank of `canonA`);
  row prefix = (invariant target, rank of `canonB` among pure representatives with the same local
  names); middle prefix = (slot, `rl` label bits, mixed-word digits not in any `J` chunk);
  key of block `β` = (omitted source bits, `a_proj` bits, `J(x, a)` chunk) with `x` the donor's
  canonical fixed transporter. All are clamped into their ranges.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Point

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- **Common fixed word** of the point `(v, a)`: site `(β, q)` reads slot `π q` of the frame of the
point's source label, oriented by `g_q`. -/
def sr2lagU (v a : ℕ) : SrSites17 lay.mF := fun s =>
  srAff17ActWord (sr2lagFOri φ (sr2lagLabS lay a) (sr2lagFS (lay := lay) s.val).1
      (sr2lagFS (lay := lay) s.val).2)
    (sr2lagPhysF lay v a (sr2lagFS (lay := lay) s.val).1
      (sr2lagFSlot φ (sr2lagLabS lay a) (sr2lagFS (lay := lay) s.val).1
        (sr2lagFS (lay := lay) s.val).2))

/-- Local frame key `(a_proj, t_proj)` of block `β`. -/
def sr2lagKap (ls lt β : ℕ) : ℕ := sr2lagAPblk lay ls β * 2 ^ (lay.ty β).tp + sr2lagTPblk lay lt β

/-- Visible omitted offset `L_β(a_proj, t_proj, J(0, a), P_β(0, 0, a, t))` at site `(β, q)`. -/
def sr2lagVis (ls lt β q : ℕ) : ZMod 17 :=
  sr2lagLoc (lay := lay) β q (sr2lagInp (lay := lay) β
    (fun c => if sr2lagAPb lay ls (lay.off (·.ap) β + c) then 1 else 0)
    (fun c => if sr2lagTPb lay lt (lay.off (·.tp) β + c) then 1 else 0)
    (sr2lagJ φ 0 (sr2lagSPd lay ls) β) (sr2lagPout φ 0 0 (sr2lagLabCoord lay ls lt) β))

/-- **Common omitted word** of the point `(v, a)`. -/
def sr2lagV (v a : ℕ) : SrSites17 lay.mO := fun s =>
  srShift17ActWord (-(sr2lagVis φ (sr2lagLabS lay a) (sr2lagLabT lay v)
      (sr2lagOS (lay := lay) s.val).1 (sr2lagOS (lay := lay) s.val).2))
    (srAff17ActWord (sr2lagOOri φ (sr2lagOS (lay := lay) s.val).1
        (sr2lagKap (lay := lay) (sr2lagLabS lay a) (sr2lagLabT lay v) (sr2lagOS (lay := lay) s.val).1)
        (sr2lagOS (lay := lay) s.val).2)
      (sr2lagPhysO lay v a (sr2lagOS (lay := lay) s.val).1
        (sr2lagOSlot φ (sr2lagOS (lay := lay) s.val).1
          (sr2lagKap (lay := lay) (sr2lagLabS lay a) (sr2lagLabT lay v) (sr2lagOS (lay := lay) s.val).1)
          (sr2lagOS (lay := lay) s.val).2)))

/-- Physical points of the layout. -/
abbrev Sr2lagPt (lay : Sr2lakLay) :=
  PhysPoint ((ℕ × ℕ) × (ℕ × ℕ)) (ℕ × ℕ) (SrSites17 lay.mF) (SrSites17 lay.mO)


end Point

/-! ## Canonical keys -/

section Canon

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- Canonical fixed representative. -/
def sr2lagCA (u : SrSites17 lay.mF) : SrSites17 lay.mF :=
  letI := sr2lagOrdS lay.mF; letI := sr2lagOrdS lay.mO
  letI := sr2lagOrdV lay.dX; letI := sr2lagOrdV lay.dZ
  canonA (sr2lagAct φ) u

/-- Canonical fixed transporter. -/
def sr2lagCX (u : SrSites17 lay.mF) : Fin lay.dX → ZMod 17 :=
  letI := sr2lagOrdS lay.mF; letI := sr2lagOrdS lay.mO
  letI := sr2lagOrdV lay.dX; letI := sr2lagOrdV lay.dZ
  canonX (sr2lagAct φ) u

/-- Canonical pure representative. -/
def sr2lagCB (u : SrSites17 lay.mF) (v : SrSites17 lay.mO) : SrSites17 lay.mO :=
  letI := sr2lagOrdS lay.mF; letI := sr2lagOrdS lay.mO
  letI := sr2lagOrdV lay.dX; letI := sr2lagOrdV lay.dZ
  canonB (sr2lagAct φ) u v

/-- Canonical pure transporter. -/
def sr2lagCK (u : SrSites17 lay.mF) (v : SrSites17 lay.mO) : Fin lay.dZ → ZMod 17 :=
  letI := sr2lagOrdS lay.mF; letI := sr2lagOrdS lay.mO
  letI := sr2lagOrdV lay.dX; letI := sr2lagOrdV lay.dZ
  canonK (sr2lagAct φ) u v

/-- Pure representative of an (already `x`-undone) omitted word. -/
def sr2lagPRep (w : SrSites17 lay.mO) : SrSites17 lay.mO :=
  letI := sr2lagOrdS lay.mO
  (univ.image fun k : Fin lay.dZ → ZMod 17 => (sr2lagAct φ).O 0 k w).min'
    ⟨_, mem_image_of_mem _ (mem_univ 0)⟩

/-- All fixed representatives, and all pure representatives. -/
def sr2lagRepsX : Finset (SrSites17 lay.mF) := univ.image (sr2lagCA φ)
def sr2lagRepsK : Finset (SrSites17 lay.mO) := univ.image (sr2lagPRep φ)

/-- Rank of the fixed representative of `u`. -/
def sr2lagRankA (u : SrSites17 lay.mF) : ℕ :=
  ((sr2lagRepsX φ).filter fun a => sr2lagCodeS _ a < sr2lagCodeS _ (sr2lagCA φ u)).card

/-! ### Local names -/

/-- Block `β`'s part of an omitted word. -/
def sr2lagBlkW (w : SrSites17 lay.mO) (β : ℕ) : SrSites17 (lay.ty β).nO := fun q =>
  if h : lay.off (·.nO) β + q.val < lay.mO then w ⟨_, h⟩ else fun _ => false

/-- The local pure action of block `β` (pure part of the local table). -/
def sr2lagLAct (β : ℕ) (p : Fin (lay.ty β).rho → ZMod 17) (w : SrSites17 (lay.ty β).nO) :
    SrSites17 (lay.ty β).nO := fun q =>
  srShift17ActWord (sr2lagLoc (lay := lay) β q.val (sr2lagInp (lay := lay) β (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun c => if h : c < (lay.ty β).rho then p ⟨c, h⟩ else 0))) (w q)

/-- Local pure representative. -/
def sr2lagLRep (β : ℕ) (w : SrSites17 (lay.ty β).nO) : SrSites17 (lay.ty β).nO :=
  letI := sr2lagOrdS (lay.ty β).nO
  (univ.image fun p => sr2lagLAct (lay := lay) β p w).min' ⟨_, mem_image_of_mem _ (mem_univ 0)⟩

/-- Local name index of a local word: rank of its local representative. -/
def sr2lagLName (β : ℕ) (w : SrSites17 (lay.ty β).nO) : ℕ :=
  ((univ.image (sr2lagLRep (lay := lay) β)).filter fun r =>
    sr2lagCodeS _ r < sr2lagCodeS _ (sr2lagLRep (lay := lay) β w)).card

/-- Local names of a pure representative, as a list over blocks (`0` at dense blocks). -/
def sr2lagNames (b : SrSites17 lay.mO) : List ℕ :=
  (List.range lay.nB).map fun β =>
    if (lay.ty β).dense then 0 else sr2lagLName (lay := lay) β (sr2lagBlkW b β)

/-- **Global rank** of a pure representative among those with the same local names. -/
def sr2lagRankB (b : SrSites17 lay.mO) : ℕ :=
  ((sr2lagRepsK φ).filter fun b' =>
    sr2lagNames b' = sr2lagNames b ∧ sr2lagCodeS _ b' < sr2lagCodeS _ b).card

/-! ### Keys and middle prefix -/

/-- `F₁₇` digits as a number. -/
def sr2lagEnc17 (n : ℕ) (f : ℕ → ZMod 17) : ℕ := ∑ c ∈ range n, (f c).val * 17 ^ c

/-- The local key of a donor point at block `β`: `(omitted sources, a_proj, J(x, a))`. -/
def sr2lagKeyB (v a β : ℕ) : ℕ :=
  (sr2lagOSblk lay a β * 2 ^ (lay.ty β).ap + sr2lagAPblk lay (sr2lagLabS lay a) β) *
      17 ^ (lay.ty β).nJ +
    sr2lagEnc17 (lay.ty β).nJ (sr2lagJ φ (sr2lagCX φ (sr2lagU φ v a)) (sr2lagSPd lay (sr2lagLabS lay a)) β)

/-- Mixed-word digits outside every `J` chunk. -/
def sr2lagNU : ℕ := lay.dX + lay.SP - lay.JT

/-- Key radix of block `β`: `2^oS · 2^ap · 17^nJ`. -/
def sr2lagKW (β : ℕ) : ℕ := 2 ^ (lay.ty β).oS * 2 ^ (lay.ty β).ap * 17 ^ (lay.ty β).nJ

variable (lay) in
/-- Radix of the dense keys: `Π_dense 2^oS · 2^ap · 17^nJ`. -/
def sr2lagDKW : ℕ := ∏ β ∈ range lay.nB, if (lay.ty β).dense then sr2lagKW (lay := lay) β else 1

/-- The dense blocks' keys (forced to `0` in the frame), mixed radix over blocks. -/
def sr2lagDKey (v a : ℕ) : ℕ :=
  ∑ β ∈ range lay.nB, (∏ i ∈ range β, if (lay.ty i).dense then sr2lagKW (lay := lay) i else 1) *
    (if (lay.ty β).dense then sr2lagKeyB φ v a β else 0)

/-- Middle-prefix payload of a donor point: `rl` bits, the uncovered mixed digits, and the dense
blocks' keys. -/
def sr2lagMid (v a : ℕ) : ℕ :=
  ((sr2lagLabS lay a % 2 ^ lay.RL) * 17 ^ sr2lagNU (lay := lay) +
    sr2lagEnc17 (sr2lagNU (lay := lay))
      (fun m => sr2lagM φ (sr2lagCX φ (sr2lagU φ v a)) (sr2lagSPd lay (sr2lagLabS lay a))
        (lay.JT + m))) * sr2lagDKW lay + sr2lagDKey φ v a

end Canon

/-! ## The frame data -/

section Frame

variable (lay : Sr2lakLay) {numR numJ nP : ℕ} (φ : Sr2lakDig lay) (π : Fin numJ → Fin nP)

/-- Number of invariant source values and of slots. -/
def sr2lagNInvS (nP : ℕ) : ℕ := 2 ^ lay.US * (nP / lay.srcW + 1)
def sr2lagNInvT (numR : ℕ) : ℕ := 2 ^ lay.UT * (numR / lay.tgtW + 1)

/-! ### Refined groups -/

variable {lay} in
/-- The refined type `(base type, seed code)` of block `β`. -/
def sr2lagRef (β : ℕ) : ℕ × ℕ := (lay.blkTy β, sr2lagSeedCode φ β)

variable {lay} in
/-- **The refined groups present at `φ`**: distinct refined types of the blocks, lexicographic. -/
def sr2lagGrp : List (ℕ × ℕ) :=
  (((List.range lay.nB).map (sr2lagRef φ)).dedup).mergeSort
    fun r r' => decide (r.1 < r'.1 ∨ (r.1 = r'.1 ∧ r.2 ≤ r'.2))

variable {lay} in
/-- Refined type of group `g`. -/
def sr2lagGTy (g : ℕ) : ℕ × ℕ := (sr2lagGrp φ).getD g (0, 0)

variable {lay} in
/-- The blocks of group `g`, in block order. -/
def sr2lagGBlks (g : ℕ) : List ℕ := (List.range lay.nB).filter fun β => sr2lagRef φ β = sr2lagGTy φ g

variable {lay} in
/-- Copies of group `g`: `⌈n_g / t⌉`. -/
def sr2lagKK (g : ℕ) : ℕ := sr2itCopies lay.t (sr2lagGBlks φ g).length

variable {lay} in
/-- The local record of group `g`. -/
def sr2lagGRec (g : ℕ) : Sr2lakRec := (lay.tys (sr2lagGTy φ g).1).recs (sr2lagGTy φ g).2

variable {lay} in
/-- The block at slot `(s, g, c)`: the `(c·t + s)`-th block of group `g` (`none`: a dummy copy). -/
def sr2lagSlotBlk (s g c : ℕ) : Option ℕ := (sr2lagGBlks φ g)[c * lay.t + s]?

/-- **The local tables** at `φ`: one record per refined group. -/
def sr2lagLoc' : Sr2lakLoc where
  R g := (sr2lagGRec φ g).R
  kk := sr2lagKK φ
  abu g := (sr2lagGRec φ g).abu

/-- Number of local pure orbits of block `β`. -/
def sr2lagNOrb (β : ℕ) : ℕ := (univ.image (sr2lagLRep (lay := lay) β)).card

/-- Row-rank radix: `17^(RHO − dZ)` times the local orbit counts of the dense blocks bounds the pure
reps sharing their (sparse) local names at good `φ`. -/
def sr2lagRKr : ℕ :=
  17 ^ (lay.RHO - lay.dZ) * ∏ β ∈ range lay.nB, if (lay.ty β).dense then sr2lagNOrb lay β else 1

/-- **The point and donor data** of the affine frame at `φ`. -/
def sr2lagPts : Sr2lakPts numR numJ nP where
  nOut := max 1 (sr2lagNInvS lay nP * (sr2lagRepsX φ).card)
  nRP := max 1 (sr2lagNInvT lay numR * sr2lagRKr lay)
  nMP := max 1 ((numJ / nP + 1) * (2 ^ lay.RL * 17 ^ sr2lagNU (lay := lay) * sr2lagDKW lay))
  outer P := ((sr2lagUS lay P.2.val * (nP / lay.srcW + 1) + sr2lagOvS lay P.2.val) *
      (sr2lagRepsX φ).card + sr2lagRankA φ (sr2lagU φ P.1.val P.2.val)) %
    max 1 (sr2lagNInvS lay nP * (sr2lagRepsX φ).card)
  rpre P := ((sr2lagUT lay P.1.val * (numR / lay.tgtW + 1) + sr2lagOvT lay P.1.val) *
      sr2lagRKr lay +
      sr2lagRankB φ (sr2lagCB φ (sr2lagU φ P.1.val P.2.val) (sr2lagV φ P.1.val P.2.val))) %
    max 1 (sr2lagNInvT lay numR * sr2lagRKr lay)
  mpre v j := ((j.val / nP) * (2 ^ lay.RL * 17 ^ sr2lagNU (lay := lay) * sr2lagDKW lay) +
      sr2lagMid φ v.val (π j).val) %
    max 1 ((numJ / nP + 1) * (2 ^ lay.RL * 17 ^ sr2lagNU (lay := lay) * sr2lagDKW lay))
  y P s g c := match sr2lagSlotBlk φ s g c with
    | some β => if (lay.ty β).dense then 0 else sr2lagLName (lay := lay) β
        (sr2lagBlkW (sr2lagCB φ (sr2lagU φ P.1.val P.2.val) (sr2lagV φ P.1.val P.2.val)) β)
    | none => (sr2lagGRec φ g).y0
  key v j s g c := match sr2lagSlotBlk φ s g c with
    | some β => if (lay.ty β).dense then 0 else sr2lagKeyB φ v.val (π j).val β
    | none => (sr2lagGRec φ g).key0
  outer_lt _ := Nat.mod_lt _ (lt_max_of_lt_left one_pos)
  rpre_lt _ := Nat.mod_lt _ (lt_max_of_lt_left one_pos)
  mpre_lt _ _ := Nat.mod_lt _ (lt_max_of_lt_left one_pos)

end Frame

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind, item 1: the labelling (`ModSr2LayAffineKindGeoLab`)

A **base tuple** `τb = (lsD, ltD, lsR, ltR, Δx, Δk)` (donor and receiver labels, hidden
differences; the own description `lsD = lsR, ltD = ltR, Δx = 0, Δk = 0` excluded) fixes a
permutation of physical positions, the **relative map** (`sr2lagSrcF`, `sr2lagSrcO`): the receiver's
physical position `(β, p, i)` reads the donor's position `(β, p', i')` (common site `q` of the
receiver's frame, shift by `E Δx` resp. `L(0,0,J(Δx,0),P(Δx,Δk,0,0))`, visible offsets of both
labels, donor's frame). This is `tupleMap` of ModSrCoreMath in physical coordinates.

The receiver's target bits at positions read from donor *sources* are the **crossing** bits
(`sr2lagCrF`, `sr2lagCrO`, `σ(τb)` of them); a tuple is `τ = (τb, z)` with `z < 2^{σ(τb)}` the
crossing values. Tuples are listed exactly (`sr2lagTups`: valid base codes in increasing order,
then `z`), so there are no dead tuples.

Per edge `x = (v', j, v, a)` (donor point `D = (v', π j)`, receiver `R = (v, a)`):
* `etup x` = index of `(code τb(D, R), z)` with `Δx = CX(R) − CX(D)`, `Δk = CK(R) − CK(D)`: a
  function of `(D, R)` only (**pair-level**, hub requirement);
* `erow x` = (receiver's invariant target, common target bits), `ename x` = (slot, donor's invariant
  source, donor's non-crossing source bits);
* `vOf, jOf` reassemble the receiver row and the donor name; `rp` is the receiving pool.
* `pop τ = 1` (pure) iff `lsD = lsR` and `Δx = 0`, else `0` (main); `sig τ` = crossing bits per group.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Lab

variable (lay : Sr2lakLay)

/-! ## 1. Physical positions -/

/-- The physical positions of a section (`fixed = true`) of a given kind (`src`), in bit order. -/
def sr2lagPos (fixed src : Bool) : List (ℕ × ℕ × ℕ) :=
  (List.range lay.nB).flatMap fun β =>
    (List.range (if fixed then (lay.ty β).nF else (lay.ty β).nO)).flatMap fun p =>
      ((List.range 17).filter fun i =>
        ((if fixed then (lay.ty β).fM else (lay.ty β).oM).getD p 0).testBit i == src).map
        fun i => (β, p, i)

/-- Bits of a function as a number. -/
def sr2lagBits (n : ℕ) (f : ℕ → Bool) : ℕ := ∑ k ∈ range n, if f k then 2 ^ k else 0

/-- Assemble a row word from its fields. -/
def sr2lagAsmT (ovT lt ft ot ut : ℕ) : ℕ :=
  (((ovT * lay.labT + lt) * 2 ^ lay.FT + ft) * 2 ^ lay.OT + ot) * 2 ^ lay.UT + ut

/-- Assemble a pool word from its fields. -/
def sr2lagAsmS (ovS ls fs os us : ℕ) : ℕ :=
  (((ovS * lay.labS + ls) * 2 ^ lay.FS + fs) * 2 ^ lay.OS + os) * 2 ^ lay.US + us

/-! ## 2. Base tuples -/

/-- A base tuple. -/
structure Sr2lagTb where
  lsD : ℕ
  ltD : ℕ
  lsR : ℕ
  ltR : ℕ
  dx : ℕ
  dk : ℕ

/-- Number of base-tuple codes. -/
def sr2lagNTb : ℕ := lay.labS * lay.labT * lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ

/-- Code of a base tuple. -/
def sr2lagTbCode (τ : Sr2lagTb) : ℕ :=
  ((((τ.lsD * lay.labT + τ.ltD) * lay.labS + τ.lsR) * lay.labT + τ.ltR) * 17 ^ lay.dX + τ.dx) *
    17 ^ lay.dZ + τ.dk

/-- Decoding a base-tuple code. -/
def sr2lagTbOf (c : ℕ) : Sr2lagTb where
  dk := c % 17 ^ lay.dZ
  dx := c / 17 ^ lay.dZ % 17 ^ lay.dX
  ltR := c / 17 ^ lay.dZ / 17 ^ lay.dX % lay.labT
  lsR := c / 17 ^ lay.dZ / 17 ^ lay.dX / lay.labT % lay.labS
  ltD := c / 17 ^ lay.dZ / 17 ^ lay.dX / lay.labT / lay.labS % lay.labT
  lsD := c / 17 ^ lay.dZ / 17 ^ lay.dX / lay.labT / lay.labS / lay.labT

/-- An `F₁₇` vector from its code. -/
def sr2lagVec (d c : ℕ) : Fin d → ZMod 17 := fun i => (c / 17 ^ i.val % 17 : ℕ)

/-- The own description is excluded. -/
def sr2lagTbOK (τ : Sr2lagTb) : Bool :=
  !(τ.lsD == τ.lsR && τ.ltD == τ.ltR && τ.dx == 0 && τ.dk == 0)

variable {lay} (φ : Sr2lakDig lay)

/-! ## 3. The relative map -/

/-- Inverse of the slot permutation. -/
def sr2lagPermInv (n d p : ℕ) : ℕ :=
  ((List.permutations (List.range n)).getD (d % Nat.factorial n) (List.range n)).idxOf p

/-- Inverse of an orientation. -/
def sr2lagAffInv (g : SrAff17) (c : ZMod 17) : ZMod 17 := ((g.1⁻¹ : (ZMod 17)ˣ) : ZMod 17) * (c - g.2)

/-- **Fixed relative map**: receiver position `(β, p, i)` ↦ donor position. -/
def sr2lagSrcF (τ : Sr2lagTb) (P : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let β := P.1
  let q := sr2lagPermInv (lay.ty β).nF (sr2lagD φ (sr2lagFFix lay τ.lsR β)) P.2.1
  let c := srAff17Apply (sr2lagFOri φ τ.lsR β q) (P.2.2 : ZMod 17) -
    ∑ i : Fin lay.dX, sr2lagE φ (lay.off (·.nF) β + q) i * sr2lagVec lay.dX τ.dx i
  (β, sr2lagFSlot φ τ.lsD β q, (sr2lagAffInv (sr2lagFOri φ τ.lsD β q) c).val)

/-- **Omitted relative map**. -/
def sr2lagSrcO (τ : Sr2lagTb) (P : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let β := P.1
  let κR := sr2lagKap (lay := lay) τ.lsR τ.ltR β
  let κD := sr2lagKap (lay := lay) τ.lsD τ.ltD β
  let q := sr2lagPermInv (lay.ty β).nO (sr2lagD φ (sr2lagOFix lay β κR)) P.2.1
  let c := srAff17Apply (sr2lagOOri φ β κR q) (P.2.2 : ZMod 17) - sr2lagVis φ τ.lsR τ.ltR β q -
    sr2lagOH φ (sr2lagVec lay.dX τ.dx) (sr2lagVec lay.dZ τ.dk) β q
  (β, sr2lagOSlot φ β κD q,
    (sr2lagAffInv (sr2lagOOri φ β κD q) (c + sr2lagVis φ τ.lsD τ.ltD β q)).val)

/-- Is the donor position a source position? -/
def sr2lagIsSrcF (P : ℕ × ℕ × ℕ) : Bool := ((lay.ty P.1).fM.getD P.2.1 0).testBit P.2.2
def sr2lagIsSrcO (P : ℕ × ℕ × ℕ) : Bool := ((lay.ty P.1).oM.getD P.2.1 0).testBit P.2.2

/-- Crossing receiver target bits (indices into the fixed/omitted target sections). -/
def sr2lagCrF (τ : Sr2lagTb) : List ℕ := (List.range lay.FT).filter fun k =>
  sr2lagIsSrcF (lay := lay) (sr2lagSrcF φ τ ((sr2lagPos lay true false).getD k (0, 0, 0)))
def sr2lagCrO (τ : Sr2lagTb) : List ℕ := (List.range lay.OT).filter fun k =>
  sr2lagIsSrcO (lay := lay) (sr2lagSrcO φ τ ((sr2lagPos lay false false).getD k (0, 0, 0)))
/-- Common receiver target bits. -/
def sr2lagCmF (τ : Sr2lagTb) : List ℕ := (List.range lay.FT).filter (· ∉ sr2lagCrF φ τ)
def sr2lagCmO (τ : Sr2lagTb) : List ℕ := (List.range lay.OT).filter (· ∉ sr2lagCrO φ τ)

/-- The donor source bits read by the crossing positions. -/
def sr2lagDCrF (τ : Sr2lagTb) : List ℕ := (sr2lagCrF φ τ).map fun k =>
  (sr2lagPos lay true true).idxOf (sr2lagSrcF φ τ ((sr2lagPos lay true false).getD k (0, 0, 0)))
def sr2lagDCrO (τ : Sr2lagTb) : List ℕ := (sr2lagCrO φ τ).map fun k =>
  (sr2lagPos lay false true).idxOf (sr2lagSrcO φ τ ((sr2lagPos lay false false).getD k (0, 0, 0)))
/-- The donor's non-crossing source bits. -/
def sr2lagNcF (τ : Sr2lagTb) : List ℕ := (List.range lay.FS).filter (· ∉ sr2lagDCrF φ τ)
def sr2lagNcO (τ : Sr2lagTb) : List ℕ := (List.range lay.OS).filter (· ∉ sr2lagDCrO φ τ)

/-- **Crossing count** `σ(τb)`, and per base type. -/
def sr2lagSig (τ : Sr2lagTb) : ℕ := (sr2lagCrF φ τ).length + (sr2lagCrO φ τ).length
def sr2lagSigG (τ : Sr2lagTb) (g : ℕ) : ℕ :=
  ((sr2lagCrF φ τ).filter fun k =>
      lay.blkTy ((sr2lagPos lay true false).getD k (0, 0, 0)).1 = g).length +
    ((sr2lagCrO φ τ).filter fun k =>
      lay.blkTy ((sr2lagPos lay false false).getD k (0, 0, 0)).1 = g).length

/-! ## 4. The tuple list -/

/-- **The tuples**: `(base code, z)` for valid base codes, `z < 2^{σ}`. -/
def sr2lagTups : List (ℕ × ℕ) :=
  (List.range (sr2lagNTb lay)).flatMap fun c =>
    if sr2lagTbOK (sr2lagTbOf lay c) then
      (List.range (2 ^ sr2lagSig φ (sr2lagTbOf lay c))).map fun z => (c, z)
    else []

/-- The base tuple of tuple `τ`. -/
def sr2lagTbAt (τ : ℕ) : Sr2lagTb := sr2lagTbOf lay ((sr2lagTups φ).getD τ (0, 0)).1
/-- The crossing values of tuple `τ`. -/
def sr2lagZAt (τ : ℕ) : ℕ := ((sr2lagTups φ).getD τ (0, 0)).2

/-! ## 5. Points of an edge -/

variable {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)

/-- Base tuple of an ordered pair of points `D = (v', a')`, `R = (v, a)`. -/
def sr2lagTbOfPair (v' a' v a : ℕ) : Sr2lagTb where
  lsD := sr2lagLabS lay a'
  ltD := sr2lagLabT lay v'
  lsR := sr2lagLabS lay a
  ltR := sr2lagLabT lay v
  dx := sr2lagCodeV lay.dX (sr2lagCX φ (sr2lagU φ v a) - sr2lagCX φ (sr2lagU φ v' a'))
  dk := sr2lagCodeV lay.dZ (sr2lagCK φ (sr2lagU φ v a) (sr2lagV φ v a) -
    sr2lagCK φ (sr2lagU φ v' a') (sr2lagV φ v' a'))

/-- Crossing values of a receiver row `v` at a base tuple. -/
def sr2lagZOf (τ : Sr2lagTb) (v : ℕ) : ℕ :=
  sr2lagBits ((sr2lagCrF φ τ).length + (sr2lagCrO φ τ).length) fun m =>
    if m < (sr2lagCrF φ τ).length then sr2lagFTb lay v ((sr2lagCrF φ τ).getD m 0)
    else sr2lagOTb lay v ((sr2lagCrO φ τ).getD (m - (sr2lagCrF φ τ).length) 0)

/-- Common values of a receiver row. -/
def sr2lagComOf (τ : Sr2lagTb) (v : ℕ) : ℕ :=
  sr2lagBits ((sr2lagCmF φ τ).length + (sr2lagCmO φ τ).length) fun m =>
    if m < (sr2lagCmF φ τ).length then sr2lagFTb lay v ((sr2lagCmF φ τ).getD m 0)
    else sr2lagOTb lay v ((sr2lagCmO φ τ).getD (m - (sr2lagCmF φ τ).length) 0)

/-- Non-crossing source values of a donor pool. -/
def sr2lagNcOf (τ : Sr2lagTb) (a' : ℕ) : ℕ :=
  sr2lagBits ((sr2lagNcF φ τ).length + (sr2lagNcO φ τ).length) fun m =>
    if m < (sr2lagNcF φ τ).length then sr2lagFSb lay a' ((sr2lagNcF φ τ).getD m 0)
    else sr2lagOSb lay a' ((sr2lagNcO φ τ).getD (m - (sr2lagNcF φ τ).length) 0)

/-- Ranges of the invariant coordinates. -/
def sr2lagNOvT (lay : Sr2lakLay) (numR : ℕ) : ℕ := numR / lay.tgtW + 1
def sr2lagNOvS (lay : Sr2lakLay) (nP : ℕ) : ℕ := nP / lay.srcW + 1

/-- **The receiver row** from a base tuple, crossing values `z`, and `(invariant, common)`. -/
def sr2lagRowOf (τ : Sr2lagTb) (z ut ovT com : ℕ) : ℕ :=
  let nCF := (sr2lagCrF φ τ).length
  let nMF := (sr2lagCmF φ τ).length
  let ftBit : ℕ → Bool := fun k =>
    if k ∈ sr2lagCrF φ τ then z.testBit ((sr2lagCrF φ τ).idxOf k)
    else com.testBit ((sr2lagCmF φ τ).idxOf k)
  let otBit : ℕ → Bool := fun k =>
    if k ∈ sr2lagCrO φ τ then z.testBit (nCF + (sr2lagCrO φ τ).idxOf k)
    else com.testBit (nMF + (sr2lagCmO φ τ).idxOf k)
  sr2lagAsmT lay ovT τ.ltR (sr2lagBits lay.FT ftBit) (sr2lagBits lay.OT otBit) ut

/-- **The donor pool** from a base tuple, crossing values `z`, invariant source and
non-crossing values. -/
def sr2lagPoolOf (τ : Sr2lagTb) (z us ovS nc : ℕ) : ℕ :=
  let nCF := (sr2lagDCrF φ τ).length
  let nNF := (sr2lagNcF φ τ).length
  let fsBit : ℕ → Bool := fun k =>
    if k ∈ sr2lagDCrF φ τ then z.testBit ((sr2lagDCrF φ τ).idxOf k)
    else nc.testBit ((sr2lagNcF φ τ).idxOf k)
  let osBit : ℕ → Bool := fun k =>
    if k ∈ sr2lagDCrO φ τ then z.testBit (nCF + (sr2lagDCrO φ τ).idxOf k)
    else nc.testBit (nNF + (sr2lagNcO φ τ).idxOf k)
  sr2lagAsmS lay ovS τ.lsD (sr2lagBits lay.FS fsBit) (sr2lagBits lay.OS osBit) us

/-- **The receiving pool** of a donor `(v', a')` at a base tuple. -/
def sr2lagRecvPool (τ : Sr2lagTb) (v' a' : ℕ) : ℕ :=
  sr2lagAsmS lay (sr2lagOvS lay a') τ.lsR
    (sr2lagBits lay.FS fun k =>
      let P := sr2lagSrcF φ τ ((sr2lagPos lay true true).getD k (0, 0, 0))
      sr2lagPhysF lay v' a' P.1 P.2.1 (P.2.2 : ZMod 17))
    (sr2lagBits lay.OS fun k =>
      let P := sr2lagSrcO φ τ ((sr2lagPos lay false true).getD k (0, 0, 0))
      sr2lagPhysO lay v' a' P.1 P.2.1 (P.2.2 : ZMod 17))
    (sr2lagUS lay a')

variable (v₀ : Fin numR) (j₀ : Fin numJ)

/-- **The labelling** of the affine frame at `φ` (defaults `v₀, j₀` for junk labels). -/
def sr2lagLab : Sr2lvtLab numR numJ nP where
  nT := (sr2lagTups φ).length
  pop τ := if (sr2lagTbAt φ τ).lsD = (sr2lagTbAt φ τ).lsR ∧ (sr2lagTbAt φ τ).dx = 0 then 1 else 0
  sig τ := (List.range lay.nTy).map (sr2lagSigG φ (sr2lagTbAt φ τ))
  cR τ := 2 ^ lay.UT * sr2lagNOvT lay numR *
    2 ^ ((sr2lagCmF φ (sr2lagTbAt φ τ)).length + (sr2lagCmO φ (sr2lagTbAt φ τ)).length)
  cJ τ := (numJ / nP + 1) * (2 ^ lay.US * sr2lagNOvS lay nP) *
    2 ^ ((sr2lagNcF φ (sr2lagTbAt φ τ)).length + (sr2lagNcO φ (sr2lagTbAt φ τ)).length)
  etup x :=
    let τb := sr2lagTbOfPair φ x.1.val (π x.2.1).val x.2.2.1.val x.2.2.2.val
    (sr2lagTups φ).idxOf (sr2lagTbCode lay τb, sr2lagZOf φ τb x.2.2.1.val)
  erow x :=
    let τb := sr2lagTbOfPair φ x.1.val (π x.2.1).val x.2.2.1.val x.2.2.2.val
    ((sr2lagUT lay x.2.2.1.val * sr2lagNOvT lay numR + sr2lagOvT lay x.2.2.1.val) *
      2 ^ ((sr2lagCmF φ τb).length + (sr2lagCmO φ τb).length)) + sr2lagComOf φ τb x.2.2.1.val
  ename x :=
    let τb := sr2lagTbOfPair φ x.1.val (π x.2.1).val x.2.2.1.val x.2.2.2.val
    ((x.2.1.val / nP * (2 ^ lay.US * sr2lagNOvS lay nP) +
        (sr2lagUS lay (π x.2.1).val * sr2lagNOvS lay nP + sr2lagOvS lay (π x.2.1).val)) *
      2 ^ ((sr2lagNcF φ τb).length + (sr2lagNcO φ τb).length)) + sr2lagNcOf φ τb (π x.2.1).val
  vOf τ ρ :=
    let τb := sr2lagTbAt φ τ
    let nC := (sr2lagCmF φ τb).length + (sr2lagCmO φ τb).length
    let inv := ρ / 2 ^ nC
    let v := sr2lagRowOf φ τb (sr2lagZAt φ τ) (inv / sr2lagNOvT lay numR)
      (inv % sr2lagNOvT lay numR) (ρ % 2 ^ nC)
    if h : v < numR then ⟨v, h⟩ else v₀
  jOf τ j' :=
    let τb := sr2lagTbAt φ τ
    let nN := (sr2lagNcF φ τb).length + (sr2lagNcO φ τb).length
    let hi := j' / 2 ^ nN
    let inv := hi % (2 ^ lay.US * sr2lagNOvS lay nP)
    let slot := hi / (2 ^ lay.US * sr2lagNOvS lay nP)
    let a' := sr2lagPoolOf φ τb (sr2lagZAt φ τ) (inv / sr2lagNOvS lay nP)
      (inv % sr2lagNOvS lay nP) (j' % 2 ^ nN)
    ((List.finRange numJ).find? fun j => (π j).val = a' ∧ j.val / nP = slot).getD j₀
  rp τ D :=
    let a := sr2lagRecvPool φ (sr2lagTbAt φ τ) D.1.val (π D.2).val
    if h : a < nP then some ⟨a, h⟩ else none

end Lab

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
# W16(a) affine kind, item 1: the family datum and the geometry map (`ModSr2LayAffineKindGeoMap`)

* `sr2lagDat lay ent t φ π v₀ j₀ : Sr2lakDat`: the frame datum at a digit vector (entry and power
  given, local tables `sr2lagLoc' lay`, points `sr2lagPts`, labelling `sr2lagLab`).
* The estimator: a list of **rational tests with rational allowances** `(T_i, θ_i)`
  (`Sr2lagTests`); `pe := sr2lceInt Dn (Σ_i T_i / θ_i)` (`sr2lagPe`), `peB := pe []`. The list is
  open: the moment successor supplies the class moments, fixed fractions and rank/balance tests,
  and the hub root may append its own (BinScale sizes, per-tuple incidence counts).
  `sr2lagPe_final` (from `sr2lakr_pot_final`) bounds each test at a good digit vector.
* `sr2lagFD`: the node-free family datum (used by the hub root directly, with its own layout).
* `Sr2lagRecipe` / `sr2lagGeoMap`: the node's geometry map from a recipe (layout, entry, power,
  estimator per `(η, N, es)`), with degenerate data from the same recipe (same digits, frames and
  estimator; no labelling).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Rational estimator tests on the digit vectors of a layout. -/
abbrev Sr2lagTests (lay : Sr2lakLay) := List ((Sr2lakDig lay → ℚ) × ℚ)

/-- The rational potential `Σ_i T_i φ / θ_i`. -/
def sr2lagPot {lay : Sr2lakLay} (T : Sr2lagTests lay) (φ : Sr2lakDig lay) : ℚ :=
  (T.map fun x => x.1 φ / x.2).sum

/-- **The estimator** `⌊Dn · conditional mean of the potential⌋`. -/
noncomputable def sr2lagPe {lay : Sr2lakLay} (Dn : ℕ) (T : Sr2lagTests lay) : List ℕ → ℕ :=
  sr2lceInt Dn fun φ => ((sr2lagPot T φ : ℚ) : ℝ)

/-- The estimator in rational arithmetic (what the RAM computes). -/
theorem sr2lagPe_eq {lay : Sr2lakLay} (Dn : ℕ) (T : Sr2lagTests lay) (pre : List ℕ) :
    sr2lagPe Dn T pre = ⌊(Dn : ℚ) * sr2lakrMeanQ (sr2lagPot T) pre⌋₊ :=
  sr2lakr_int_eq Dn (sr2lagPot T) pre

theorem sr2lagPot_cast {lay : Sr2lakLay} (T : Sr2lagTests lay) (φ : Sr2lakDig lay) :
    ((sr2lagPot T φ : ℚ) : ℝ) =
      sr2lkmPot (fun i : Fin T.length => fun φ => ((T.get i).1 φ : ℝ))
        (fun i => ((T.get i).2 : ℝ)) φ := by
  unfold sr2lagPot sr2lkmPot
  rw [← List.sum_ofFn]
  push_cast
  congr 1
  apply List.ext_get
  · simp
  · intro n h1 h2
    simp

/-- **Final estimator bound**: tests `T_i ≥ 0` with allowances `θ_i ≥ b_i > 0` and means
`≤ b_i μ_i` (`μ_i ≥ 0`); at a digit vector with `pe ≤ peB`, `T_i ≤ θ_i (Σ μ + 1/Dn)`. -/
theorem sr2lagPe_final {lay : Sr2lakLay} {Dn : ℕ} (hD : 0 < Dn) (T : Sr2lagTests lay)
    (hT : ∀ i : Fin T.length, ∀ φ, 0 ≤ (T.get i).1 φ) (b : Fin T.length → ℝ)
    (hb : ∀ i, 0 < b i) (hθ : ∀ i, b i ≤ (T.get i).2) (μ : Fin T.length → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hmean : ∀ i, (∑ φ, (((T.get i).1 φ : ℚ) : ℝ)) / (Fintype.card (Sr2lakDig lay) : ℝ) ≤
      b i * μ i)
    (φ : Sr2lakDig lay) (h : sr2lagPe Dn T (sr2lcDigits φ) ≤ sr2lagPe Dn T []) :
    ∀ i, (((T.get i).1 φ : ℚ) : ℝ) ≤ ((T.get i).2 : ℝ) * ((∑ j, μ j) + 1 / Dn) := by
  have hf : (fun φ => ((sr2lagPot T φ : ℚ) : ℝ)) =
      sr2lkmPot (fun i : Fin T.length => fun φ => ((T.get i).1 φ : ℝ))
        (fun i => ((T.get i).2 : ℝ)) := funext fun φ => sr2lagPot_cast T φ
  unfold sr2lagPe at h
  rw [hf] at h
  exact sr2lkm_pot_final hD _ _ (fun i φ => by exact_mod_cast hT i φ)
    (fun i => lt_of_lt_of_le (hb i) (hθ i)) μ
    (fun i => le_trans (hmean i) (mul_le_mul_of_nonneg_right (hθ i) (hμ i))) φ h

section FD

/-- **The menu entry at `φ`**: one factor per refined group (base factor scaled by its copy count,
`sr2itScale`), at block parameter `M`. -/
def sr2lagEnt (lay : Sr2lakLay) (M : ℕ) (φ : Sr2lakDig lay) : List IncFactor × ℕ :=
  ((List.range (sr2lagGrp φ).length).map fun g =>
    sr2itScale (sr2lagKK φ g) (lay.tys (sr2lagGTy φ g).1).fac, M)

/-- The zero digit vector. -/
def sr2lagZero (lay : Sr2lakLay) : Sr2lakDig lay :=
  fun _ => ⟨0, Nat.mul_pos (by norm_num) (Nat.factorial_pos _)⟩

theorem sr2lag_one_lt_rad (lay : Sr2lakLay) : 1 < sr2lagRad lay :=
  lt_of_lt_of_le (by norm_num) (Nat.le_mul_of_pos_right 272 (Nat.factorial_pos _))


variable (lay : Sr2lakLay) (M : ℕ) {numR numJ w nP : ℕ}
  (π : Fin numJ → Fin nP) (v₀ : Fin numR) (j₀ : Fin numJ)

/-- **The frame datum** at a digit vector. -/
def sr2lagDat (φ : Sr2lakDig lay) : Sr2lakDat numR numJ nP where
  ent := sr2lagEnt lay M φ
  t := lay.t
  loc := sr2lagLoc' lay φ
  pts := sr2lagPts lay φ π
  lab := sr2lagLab φ π v₀ j₀

/-- **The node-free family datum** of a layout (estimator tests `T`, scale `Dn`). -/
noncomputable def sr2lagFD (Dn : ℕ) (T : Sr2lagTests lay) (si : ℕ) (tile : ℚ × ℚ × ℚ) :
    Sr2lakFD numR numJ w nP where
  nd := sr2lagND lay
  rad := sr2lagRad lay
  dat := sr2lagDat lay M π v₀ j₀
  pe := sr2lagPe Dn T
  peB := sr2lagPe Dn T []
  si := si
  tile := tile

/-- **The degenerate datum** (`numR = 0` or `numJ = 0`): the same digits, frames (`sr2lagDat`'s
frame at `φ`) and estimator as `sr2lagFD`, without a labelling. -/
noncomputable def sr2lagDeg (Dn : ℕ) (T : Sr2lagTests lay) (si : ℕ) (tile : ℚ × ℚ × ℚ) :
    Sr2lakDeg numR numJ nP where
  nd := sr2lagND lay
  rad := sr2lagRad lay
  ent φ := sr2lagEnt lay M φ
  t := lay.t
  loc φ := sr2lagLoc' lay φ
  pts φ := sr2lagPts lay φ π
  pe := sr2lagPe Dn T
  peB := sr2lagPe Dn T []
  si := si
  tile := tile

end FD

/-- **A geometry recipe**: per `(η, N, es)` a layout, block parameter `M`, estimator scale and
tile; per instance the estimator tests. -/
structure Sr2lagRecipe where
  lay : ℚ → ℕ → List ℕ → Sr2lakLay
  M : ℚ → ℕ → List ℕ → ℕ
  Dn : ℚ → ℕ → List ℕ → ℕ
  tests : (η : ℚ) → (N : ℕ) → (es : List ℕ) → {numR numI numJ w nP : ℕ} →
    SrListInst numR numI numJ w → (Fin numJ → Fin nP) → Sr2lcRd numI w →
    Sr2lagTests (lay η N es)
  si : ℚ → ℕ → List ℕ → ℕ
  tile : ℚ → ℕ → List ℕ → ℚ × ℚ × ℚ

/-- **The geometry map** of a recipe. -/
noncomputable def sr2lagGeoMap (rc : Sr2lagRecipe) : Sr2lakGeoMap where
  fd η N es _ _ _ _ _ inst π rd hR hJ :=
    sr2lagFD (rc.lay η N es) (rc.M η N es) π ⟨0, hR⟩ ⟨0, hJ⟩ (rc.Dn η N es)
      (rc.tests η N es inst π rd) (rc.si η N es) (rc.tile η N es)
  deg η N es _ _ _ _ _ inst π rd := sr2lagDeg (rc.lay η N es) (rc.M η N es) π (rc.Dn η N es)
    (rc.tests η N es inst π rd) (rc.si η N es) (rc.tile η N es)

/-! ## Labelling facts that hold by construction -/

section LabFacts

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
  (v₀ : Fin numR) (j₀ : Fin numJ)

/-- **Pair-level labelling** (hub requirement). -/
theorem sr2lag_etupPair : Sr2lakEtupPair π (sr2lagLab φ π v₀ j₀) := by
  intro x y h1 h2 h3
  simp only [sr2lagLab, h1, h2, h3]

/-- Populations are `0` (main) or `1` (pure). -/
theorem sr2lag_pop_lt (τ : ℕ) : (sr2lagLab φ π v₀ j₀).pop τ < 2 := by
  simp only [sr2lagLab]; split_ifs <;> omega

/-- One crossing count per group. -/
theorem sr2lag_sig_len (τ : ℕ) : ((sr2lagLab φ π v₀ j₀).sig τ).length = lay.nTy := by
  simp [sr2lagLab]

end LabFacts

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
# W16(a) affine kind, labelling piece B: bit and enumeration bookkeeping
(`ModSr2LayAffineKindLabBits`)

* `sr2lagBits`: bounds, test bits, `Bits n (testBit x) = x % 2^n`, congruence.
* Field decomposition: every pool word is `sr2lagAsmS` of its fields, every row word
  `sr2lagAsmT` of its fields.
* Slot permutations: `sr2lagPerm (sr2lagPermInv p) = p`, ranges.
* Base-17 vector codes: `sr2lagVec d (sr2lagCodeV d x) = x`, `sr2lagCodeV d 0 = 0`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. `sr2lagBits` -/

theorem sr2lalb_bits_succ (n : ℕ) (f : ℕ → Bool) :
    sr2lagBits (n + 1) f = sr2lagBits n f + (if f n then 2 ^ n else 0) := by
  unfold sr2lagBits; rw [Finset.sum_range_succ]

theorem sr2lalb_bits_lt (n : ℕ) (f : ℕ → Bool) : sr2lagBits n f < 2 ^ n := by
  induction n with
  | zero => simp [sr2lagBits]
  | succ n ih =>
    rw [sr2lalb_bits_succ, pow_succ]
    split_ifs <;> omega

theorem sr2lalb_bits_congr {n : ℕ} {f g : ℕ → Bool} (h : ∀ k < n, f k = g k) :
    sr2lagBits n f = sr2lagBits n g := by
  unfold sr2lagBits
  exact Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.mp hk)]

theorem sr2lalb_bits_testBit (n : ℕ) (f : ℕ → Bool) {m : ℕ} (hm : m < n) :
    (sr2lagBits n f).testBit m = f m := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sr2lalb_bits_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | h
    · rw [← ih h]
      split_ifs
      · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt h]
      · rw [Nat.add_zero]
    · subst h
      have hlt := sr2lalb_bits_lt m f
      have h0 : (sr2lagBits m f).testBit m = false := Nat.testBit_lt_two_pow hlt
      split_ifs with hf
      · rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, h0, hf]; rfl
      · rw [Nat.add_zero, h0]; simpa using hf

theorem sr2lalb_bits_eq_mod (n x : ℕ) : sr2lagBits n (fun k => x.testBit k) = x % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro m
  rcases lt_or_ge m n with h | h
  · rw [sr2lalb_bits_testBit n _ h, Nat.testBit_mod_two_pow]; simp [h]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (sr2lalb_bits_lt n _)
      (Nat.pow_le_pow_right (by norm_num) h)), Nat.testBit_mod_two_pow]
    simp [show ¬ m < n by omega]

/-! ## 2. Field decomposition -/

section Fields

variable (lay : Sr2lakLay)

theorem sr2lalb_asm5 (x A B C D : ℕ) :
    (((x / (A * B * C * D) * D + x / (A * B * C) % D) * C + x / (A * B) % C) * B +
        x / A % B) * A + x % A = x := by
  have e1 : x / (A * B * C * D) * D + x / (A * B * C) % D = x / (A * B * C) := by
    rw [← Nat.div_div_eq_div_mul x (A * B * C) D, Nat.mul_comm, Nat.div_add_mod]
  have e2 : x / (A * B * C) * C + x / (A * B) % C = x / (A * B) := by
    rw [← Nat.div_div_eq_div_mul x (A * B) C, Nat.mul_comm, Nat.div_add_mod]
  have e3 : x / (A * B) * B + x / A % B = x / A := by
    rw [← Nat.div_div_eq_div_mul x A B, Nat.mul_comm, Nat.div_add_mod]
  rw [e1, e2, e3, Nat.mul_comm, Nat.div_add_mod]

theorem sr2lalb_labS_pos : 0 < lay.labS := by unfold Sr2lakLay.labS; positivity
theorem sr2lalb_labT_pos : 0 < lay.labT := by unfold Sr2lakLay.labT; positivity

/-- **Every pool word is the assembly of its fields.** -/
theorem sr2lalb_asmS (a : ℕ) :
    sr2lagAsmS lay (sr2lagOvS lay a) (sr2lagLabS lay a)
      (sr2lagBits lay.FS (sr2lagFSb lay a)) (sr2lagBits lay.OS (sr2lagOSb lay a))
      (sr2lagUS lay a) = a := by
  have hF : sr2lagBits lay.FS (sr2lagFSb lay a) = a / (2 ^ lay.US * 2 ^ lay.OS) % 2 ^ lay.FS := by
    unfold sr2lagFSb sr2lagBit
    rw [sr2lalb_bits_eq_mod, pow_add]
  have hO : sr2lagBits lay.OS (sr2lagOSb lay a) = a / 2 ^ lay.US % 2 ^ lay.OS := by
    unfold sr2lagOSb sr2lagBit
    rw [sr2lalb_bits_eq_mod]
  unfold sr2lagAsmS sr2lagOvS sr2lagLabS sr2lagUS Sr2lakLay.srcW
  rw [hF, hO]
  exact sr2lalb_asm5 a _ _ _ _

/-- **Every row word is the assembly of its fields.** -/
theorem sr2lalb_asmT (v : ℕ) :
    sr2lagAsmT lay (sr2lagOvT lay v) (sr2lagLabT lay v)
      (sr2lagBits lay.FT (sr2lagFTb lay v)) (sr2lagBits lay.OT (sr2lagOTb lay v))
      (sr2lagUT lay v) = v := by
  have hF : sr2lagBits lay.FT (sr2lagFTb lay v) = v / (2 ^ lay.UT * 2 ^ lay.OT) % 2 ^ lay.FT := by
    unfold sr2lagFTb sr2lagBit
    rw [sr2lalb_bits_eq_mod, pow_add]
  have hO : sr2lagBits lay.OT (sr2lagOTb lay v) = v / 2 ^ lay.UT % 2 ^ lay.OT := by
    unfold sr2lagOTb sr2lagBit
    rw [sr2lalb_bits_eq_mod]
  unfold sr2lagAsmT sr2lagOvT sr2lagLabT sr2lagUT Sr2lakLay.tgtW
  rw [hF, hO]
  exact sr2lalb_asm5 v _ _ _ _

/-- Assembly depends only on the bits below the field widths. -/
theorem sr2lalb_asmS_congr {ov ls us : ℕ} {f f' g g' : ℕ → Bool}
    (hf : ∀ k < lay.FS, f k = f' k) (hg : ∀ k < lay.OS, g k = g' k) :
    sr2lagAsmS lay ov ls (sr2lagBits lay.FS f) (sr2lagBits lay.OS g) us =
      sr2lagAsmS lay ov ls (sr2lagBits lay.FS f') (sr2lagBits lay.OS g') us := by
  rw [sr2lalb_bits_congr hf, sr2lalb_bits_congr hg]

theorem sr2lalb_asmT_congr {ov lt ut : ℕ} {f f' g g' : ℕ → Bool}
    (hf : ∀ k < lay.FT, f k = f' k) (hg : ∀ k < lay.OT, g k = g' k) :
    sr2lagAsmT lay ov lt (sr2lagBits lay.FT f) (sr2lagBits lay.OT g) ut =
      sr2lagAsmT lay ov lt (sr2lagBits lay.FT f') (sr2lagBits lay.OT g') ut := by
  rw [sr2lalb_bits_congr hf, sr2lalb_bits_congr hg]

theorem sr2lalb_US_lt (a : ℕ) : sr2lagUS lay a < 2 ^ lay.US := Nat.mod_lt _ (by positivity)
theorem sr2lalb_UT_lt (v : ℕ) : sr2lagUT lay v < 2 ^ lay.UT := Nat.mod_lt _ (by positivity)

theorem sr2lalb_OvS_lt {nP a : ℕ} (ha : a < nP) : sr2lagOvS lay a < sr2lagNOvS lay nP := by
  unfold sr2lagOvS sr2lagNOvS
  exact Nat.lt_succ_of_le (Nat.div_le_div_right ha.le)

theorem sr2lalb_OvT_lt {numR v : ℕ} (hv : v < numR) : sr2lagOvT lay v < sr2lagNOvT lay numR := by
  unfold sr2lagOvT sr2lagNOvT
  exact Nat.lt_succ_of_le (Nat.div_le_div_right hv.le)

end Fields

/-! ## 3. Slot permutations -/

theorem sr2lalb_permList_mem (n d : ℕ) :
    (List.permutations (List.range n)).getD (d % Nat.factorial n) (List.range n) ∈
      List.permutations (List.range n) := by
  have hlen : (List.permutations (List.range n)).length = Nat.factorial n := by
    rw [List.length_permutations, List.length_range]
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact Nat.mod_lt _ (Nat.factorial_pos n))]
  exact List.getElem_mem _

theorem sr2lalb_permList_perm (n d : ℕ) :
    ((List.permutations (List.range n)).getD (d % Nat.factorial n) (List.range n)).Perm
      (List.range n) :=
  List.mem_permutations.mp (sr2lalb_permList_mem n d)

theorem sr2lalb_permList_len (n d : ℕ) :
    ((List.permutations (List.range n)).getD (d % Nat.factorial n) (List.range n)).length = n := by
  rw [(sr2lalb_permList_perm n d).length_eq, List.length_range]

theorem sr2lalb_permList_mem_iff (n d p : ℕ) :
    p ∈ (List.permutations (List.range n)).getD (d % Nat.factorial n) (List.range n) ↔ p < n := by
  rw [(sr2lalb_permList_perm n d).mem_iff, List.mem_range]

theorem sr2lalb_permInv_lt {n d p : ℕ} (hp : p < n) : sr2lagPermInv n d p < n := by
  have h := List.idxOf_lt_length_iff.mpr ((sr2lalb_permList_mem_iff n d p).mpr hp)
  rw [sr2lalb_permList_len] at h
  exact h

theorem sr2lalb_perm_permInv {n d p : ℕ} (hp : p < n) :
    sr2lagPerm n d (sr2lagPermInv n d p) = p := by
  have hlt := sr2lalb_permInv_lt (d := d) hp
  unfold sr2lagPerm
  unfold sr2lagPermInv at hlt ⊢
  rw [List.getD_eq_getElem _ _ (by rw [sr2lalb_permList_len]; exact hlt)]
  exact List.getElem_idxOf _

theorem sr2lalb_perm_lt {n d q : ℕ} (hq : q < n) : sr2lagPerm n d q < n := by
  unfold sr2lagPerm
  rw [List.getD_eq_getElem _ _ (by rw [sr2lalb_permList_len]; exact hq)]
  exact (sr2lalb_permList_mem_iff n d _).mp (List.getElem_mem _)

/-! ## 4. Vector codes -/

theorem sr2lalb_vec_codeV (d : ℕ) (x : Fin d → ZMod 17) :
    sr2lagVec d (sr2lagCodeV d x) = x := by
  funext i
  unfold sr2lagVec sr2lagCodeV
  set y : Fin d → Fin 17 := x with hy
  have h := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv y) i
  simp only [Equiv.symm_apply_apply] at h
  have h2 : (finFunctionFinEquiv y).val / 17 ^ i.val % 17 = (x i).val := h.symm
  rw [h2]
  exact ZMod.natCast_zmod_val (x i)


theorem sr2lalb_codeV_lt (d : ℕ) (x : Fin d → ZMod 17) : sr2lagCodeV d x < 17 ^ d :=
  (finFunctionFinEquiv (x : Fin d → Fin 17)).isLt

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
# W16(a) affine kind, labelling piece B: the physical position lists (`ModSr2LayAffineKindLabPos`)

`sr2lagPos lay fixed src` enumerates the physical positions `(β, p, i)` of one section
(fixed/omitted) and kind (source/target) in bit order. Here:
* `sr2lalp_flat`: a generic statement about where an index of a flattened list lands;
* `sr2lalp_pos_get`: entry `k` of a position list is a valid position whose field index is `k`;
* `sr2lalp_physF_src` etc.: the physical bit at entry `k` is field bit `k` of the point.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Flattened lists -/

theorem sr2lalp_flat_len {α : Type*} (g : ℕ → List α) (N : ℕ) :
    ((List.range N).flatMap g).length = ∑ i ∈ range N, (g i).length :=
  RamLib.length_flatMap_range_off g N

theorem sr2lalp_flat {α : Type*} (g : ℕ → List α) (d : α) (N : ℕ) {k : ℕ}
    (hk : k < ((List.range N).flatMap g).length) :
    ∃ β < N, ∃ r < (g β).length, k = (∑ i ∈ range β, (g i).length) + r ∧
      ((List.range N).flatMap g).getD k d = (g β).getD r d :=
  by
    obtain ⟨β, hβ, r, hr, rfl⟩ := RamLib.flatMap_range_locate g hk
    exact ⟨β, hβ, r, hr, rfl, RamLib.getD_flatMap_range_off g hβ hr d⟩

/-! ## 2. Filtered ranges -/

theorem sr2lalp_filter_rank (P : ℕ → Bool) (n : ℕ) {r : ℕ}
    (hr : r < ((List.range n).filter P).length) :
    ((List.range n).filter P).getD r 0 < n ∧ P (((List.range n).filter P).getD r 0) = true ∧
      ((List.range (((List.range n).filter P).getD r 0)).filter P).length = r := by
  induction n with
  | zero => simp at hr
  | succ n ih =>
    have e : (List.range (n + 1)).filter P = (List.range n).filter P ++ [n].filter P := by
      rw [List.range_succ, List.filter_append]
    rw [e] at hr ⊢
    by_cases h : r < ((List.range n).filter P).length
    · rw [List.getD_append _ _ _ _ h]
      obtain ⟨h1, h2, h3⟩ := ih h
      exact ⟨by omega, h2, h3⟩
    · rw [List.length_append] at hr
      by_cases hP : P n = true
      · have e2 : [n].filter P = [n] := by simp [hP]
        rw [e2] at hr ⊢
        simp only [List.length_singleton] at hr
        rw [List.getD_append_right _ _ _ _ (by omega)]
        have : r - ((List.range n).filter P).length = 0 := by omega
        rw [this]
        simp only [List.getD_cons_zero]
        exact ⟨by omega, hP, by omega⟩
      · have e2 : [n].filter P = [] := by simp [hP]
        rw [e2] at hr; simp at hr; omega

/-- The slot list of a mask: positions `i < 17` of the given kind. -/
def sr2lalpS (src : Bool) (m : ℕ) : List ℕ := (List.range 17).filter fun i => m.testBit i == src

/-- Rank of a position among the positions of its kind below it. -/
def sr2lalpRk (src : Bool) (m i : ℕ) : ℕ := ((List.range i).filter fun i' => m.testBit i' == src).length

theorem sr2lalp_srank (r i : ℕ) : sr2lagSRank r i = sr2lalpRk true r i := by
  unfold sr2lagSRank sr2lalpRk
  rw [Finset.card_def, Finset.filter_val, Finset.range_val]
  simp [Multiset.range, Multiset.filter_coe]

theorem sr2lalp_rk_false (r i : ℕ) : sr2lalpRk false r i = i - sr2lalpRk true r i := by
  unfold sr2lalpRk
  have := List.length_eq_length_filter_add (l := List.range i) (fun i' => r.testBit i' == true)
  rw [List.length_range] at this
  have e : (List.filter (fun i' => !(r.testBit i' == true)) (List.range i)) =
      List.filter (fun i' => r.testBit i' == false) (List.range i) := by
    congr 1; funext i'; cases r.testBit i' <;> rfl
  rw [e] at this
  omega

theorem sr2lalp_pop (m : ℕ) : Sr2lakTy.pop m = (sr2lalpS true m).length := by
  have h1 : Sr2lakTy.pop m = sr2lagSRank m 17 := by
    unfold Sr2lakTy.pop srMaskSet17 sr2lagSRank
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨ZMod.val_lt j, hj⟩
    · intro a _ b _ h; exact ZMod.val_injective _ h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      refine ⟨(x : ZMod 17), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx.1]; exact hx.2
      · show ((x : ZMod 17)).val = x
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx.1]
  rw [h1, sr2lalp_srank]; rfl

theorem sr2lalp_lenS_false (m : ℕ) : (sr2lalpS false m).length = 17 - Sr2lakTy.pop m := by
  rw [sr2lalp_pop]
  have := sr2lalp_rk_false m 17
  unfold sr2lalpRk at this
  unfold sr2lalpS
  exact this

theorem sr2lalp_pop_le (m : ℕ) : Sr2lakTy.pop m ≤ 17 := by
  rw [sr2lalp_pop]
  unfold sr2lalpS
  exact (List.length_filter_le _ _).trans (by simp)

/-! ## 3. Generic position lists -/

/-- The positions of a section with masks `ms β` per block, of kind `src`. -/
def sr2lalpGen (N : ℕ) (ms : ℕ → List ℕ) (src : Bool) : List (ℕ × ℕ × ℕ) :=
  (List.range N).flatMap fun β => (List.range (ms β).length).flatMap fun p =>
    (sr2lalpS src ((ms β).getD p 0)).map fun i => (β, p, i)

theorem sr2lalp_sum_take (l : List ℕ) (f : ℕ → ℕ) {p : ℕ} (hp : p ≤ l.length) :
    ((l.take p).map f).sum = ∑ i ∈ range p, f (l.getD i 0) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.take_add_one, List.map_append, List.sum_append, ih (by omega), Finset.sum_range_succ,
      List.getElem?_eq_getElem (show p < l.length by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show p < l.length by omega)]

theorem sr2lalp_slotS (l : List ℕ) {p : ℕ} (hp : p ≤ l.length) :
    sr2lagSlotS l p = ∑ i ∈ range p, (sr2lalpS true (l.getD i 0)).length := by
  unfold sr2lagSlotS
  rw [sr2lalp_sum_take l _ hp]
  exact Finset.sum_congr rfl fun i _ => sr2lalp_pop _

theorem sr2lalp_slotT (l : List ℕ) {p : ℕ} (hp : p ≤ l.length) :
    sr2lagSlotT l p = ∑ i ∈ range p, (sr2lalpS false (l.getD i 0)).length := by
  unfold sr2lagSlotT
  rw [min_eq_left hp]
  have e : ∑ i ∈ range p, (sr2lalpS false (l.getD i 0)).length =
      ∑ i ∈ range p, (17 - Sr2lakTy.pop (l.getD i 0)) :=
    Finset.sum_congr rfl fun i _ => sr2lalp_lenS_false _
  rw [e, Finset.sum_tsub_distrib _ (fun i _ => sr2lalp_pop_le _)]
  unfold sr2lagSlotS
  rw [sr2lalp_sum_take l _ hp]
  simp [Nat.mul_comm]

theorem sr2lalp_gen_len (N : ℕ) (ms : ℕ → List ℕ) (src : Bool) :
    (sr2lalpGen N ms src).length = ∑ β ∈ range N,
      ∑ p ∈ range (ms β).length, (sr2lalpS src ((ms β).getD p 0)).length := by
  unfold sr2lalpGen
  rw [sr2lalp_flat_len]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [sr2lalp_flat_len]
  simp

theorem sr2lalp_gen_mem (N : ℕ) (ms : ℕ → List ℕ) (src : Bool) (β p i : ℕ) :
    (β, p, i) ∈ sr2lalpGen N ms src ↔
      β < N ∧ p < (ms β).length ∧ i < 17 ∧ (((ms β).getD p 0).testBit i == src) = true := by
  unfold sr2lalpGen sr2lalpS
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨β', hβ, p', hp, i', ⟨hi, hb⟩, rfl, rfl, rfl⟩
    exact ⟨hβ, hp, hi, hb⟩
  · rintro ⟨hβ, hp, hi, hb⟩
    exact ⟨β, hβ, p, hp, i, ⟨hi, hb⟩, rfl, rfl, rfl⟩

/-- **Entry `k` of a position list**: a valid position whose section index is `k`. -/
theorem sr2lalp_gen_get (N : ℕ) (ms : ℕ → List ℕ) (src : Bool) {k : ℕ}
    (hk : k < (sr2lalpGen N ms src).length) :
    ∃ β < N, ∃ p < (ms β).length, ∃ i < 17, (((ms β).getD p 0).testBit i == src) = true ∧
      (sr2lalpGen N ms src).getD k (0, 0, 0) = (β, p, i) ∧
      k = (∑ β' ∈ range β, ∑ p' ∈ range (ms β').length,
          (sr2lalpS src ((ms β').getD p' 0)).length) +
        (∑ p' ∈ range p, (sr2lalpS src ((ms β).getD p' 0)).length) +
        sr2lalpRk src ((ms β).getD p 0) i := by
  unfold sr2lalpGen at hk ⊢
  obtain ⟨β, hβ, r, hr, hk1, hget1⟩ := sr2lalp_flat _ (0, 0, 0) N hk
  obtain ⟨p, hp, r', hr', hk2, hget2⟩ := sr2lalp_flat _ (0, 0, 0) _ hr
  rw [List.length_map] at hr'
  obtain ⟨hi, hb, hrk⟩ := sr2lalp_filter_rank _ 17 hr'
  refine ⟨β, hβ, p, by simpa using hp, _, hi, hb, ?_, ?_⟩
  · rw [hget1, hget2, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hr'),
      List.getElem_map]
    congr
    unfold sr2lalpS at hr' ⊢
    rw [List.getD_eq_getElem _ _ hr']
  · rw [hk1, hk2]
    have e1 : ∀ β' ∈ range β, ((List.range (ms β').length).flatMap fun p =>
        (sr2lalpS src ((ms β').getD p 0)).map fun i => (β', p, i)).length =
          ∑ p' ∈ range (ms β').length, (sr2lalpS src ((ms β').getD p' 0)).length := by
      intro β' _
      rw [sr2lalp_flat_len]; simp
    have e2 : ∀ p' ∈ range p, ((sr2lalpS src ((ms β).getD p' 0)).map fun i => (β, p', i)).length =
        (sr2lalpS src ((ms β).getD p' 0)).length := fun _ _ => List.length_map _
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    unfold sr2lalpRk sr2lalpS at *
    rw [hrk]
    omega

/-! ## 4. Physical bits at the listed positions -/

theorem sr2lalp_val17 {i : ℕ} (hi : i < 17) : ((i : ZMod 17)).val = i := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi]

theorem sr2lalp_phys_nat (r : ℕ) (sb tb : ℕ → Bool) (so tO : ℕ) {i : ℕ} (hi : i < 17) :
    sr2lagPhys r sb tb so tO (i : ZMod 17) =
      if r.testBit i then sb (so + sr2lagSRank r i) else tb (tO + (i - sr2lagSRank r i)) := by
  unfold sr2lagPhys
  rw [sr2lalp_val17 hi]

theorem sr2lalp_slotS_len (l : List ℕ) : sr2lagSlotS l l.length = (l.map Sr2lakTy.pop).sum := by
  unfold sr2lagSlotS; rw [List.take_length]

theorem sr2lalp_slotT_len (l : List ℕ) :
    sr2lagSlotT l l.length = 17 * l.length - (l.map Sr2lakTy.pop).sum := by
  unfold sr2lagSlotT; rw [min_self, sr2lalp_slotS_len]

/-- **Source positions**: entry `k` is a valid source position whose physical bit is source
bit `k`. -/
theorem sr2lalp_gen_src (N : ℕ) (ms : ℕ → List ℕ) (sb tb : ℕ → Bool) (offS offT : ℕ → ℕ)
    (hS : ∀ β, offS β = ∑ β' ∈ range β, ((ms β').map Sr2lakTy.pop).sum) {k : ℕ}
    (hk : k < (sr2lalpGen N ms true).length) :
    ((sr2lalpGen N ms true).getD k (0, 0, 0)).1 < N ∧
      ((sr2lalpGen N ms true).getD k (0, 0, 0)).2.1 <
        (ms ((sr2lalpGen N ms true).getD k (0, 0, 0)).1).length ∧
      ((sr2lalpGen N ms true).getD k (0, 0, 0)).2.2 < 17 ∧
      ((ms ((sr2lalpGen N ms true).getD k (0, 0, 0)).1).getD
        ((sr2lalpGen N ms true).getD k (0, 0, 0)).2.1 0).testBit
          ((sr2lalpGen N ms true).getD k (0, 0, 0)).2.2 = true ∧
      sr2lagPhys ((ms ((sr2lalpGen N ms true).getD k (0, 0, 0)).1).getD
          ((sr2lalpGen N ms true).getD k (0, 0, 0)).2.1 0) sb tb
        (offS ((sr2lalpGen N ms true).getD k (0, 0, 0)).1 +
          sr2lagSlotS (ms ((sr2lalpGen N ms true).getD k (0, 0, 0)).1)
            ((sr2lalpGen N ms true).getD k (0, 0, 0)).2.1)
        (offT ((sr2lalpGen N ms true).getD k (0, 0, 0)).1 +
          sr2lagSlotT (ms ((sr2lalpGen N ms true).getD k (0, 0, 0)).1)
            ((sr2lalpGen N ms true).getD k (0, 0, 0)).2.1)
        (((sr2lalpGen N ms true).getD k (0, 0, 0)).2.2 : ZMod 17) = sb k := by
  obtain ⟨β, hβ, p, hp, i, hi, hb, hget, hk'⟩ := sr2lalp_gen_get N ms true hk
  rw [hget]
  have hb' : ((ms β).getD p 0).testBit i = true := by simpa using hb
  refine ⟨hβ, hp, hi, hb', ?_⟩
  have e : ∑ β' ∈ range β, ((ms β').map Sr2lakTy.pop).sum = ∑ β' ∈ range β,
      ∑ p' ∈ range (ms β').length, (sr2lalpS true ((ms β').getD p' 0)).length :=
    Finset.sum_congr rfl fun β' _ => by rw [← sr2lalp_slotS_len, sr2lalp_slotS _ le_rfl]
  rw [sr2lalp_phys_nat _ _ _ _ _ hi, ite_eq_left_iff.mpr (fun h => absurd hb' h), hk', hS β, e, sr2lalp_slotS _ hp.le,
    sr2lalp_srank]

/-- **Target positions**: entry `k` is a valid target position whose physical bit is target
bit `k`. -/
theorem sr2lalp_gen_tgt (N : ℕ) (ms : ℕ → List ℕ) (sb tb : ℕ → Bool) (offS offT : ℕ → ℕ)
    (hT : ∀ β, offT β = ∑ β' ∈ range β, (17 * (ms β').length - ((ms β').map Sr2lakTy.pop).sum))
    {k : ℕ} (hk : k < (sr2lalpGen N ms false).length) :
    ((sr2lalpGen N ms false).getD k (0, 0, 0)).1 < N ∧
      ((sr2lalpGen N ms false).getD k (0, 0, 0)).2.1 <
        (ms ((sr2lalpGen N ms false).getD k (0, 0, 0)).1).length ∧
      ((sr2lalpGen N ms false).getD k (0, 0, 0)).2.2 < 17 ∧
      ((ms ((sr2lalpGen N ms false).getD k (0, 0, 0)).1).getD
        ((sr2lalpGen N ms false).getD k (0, 0, 0)).2.1 0).testBit
          ((sr2lalpGen N ms false).getD k (0, 0, 0)).2.2 = false ∧
      sr2lagPhys ((ms ((sr2lalpGen N ms false).getD k (0, 0, 0)).1).getD
          ((sr2lalpGen N ms false).getD k (0, 0, 0)).2.1 0) sb tb
        (offS ((sr2lalpGen N ms false).getD k (0, 0, 0)).1 +
          sr2lagSlotS (ms ((sr2lalpGen N ms false).getD k (0, 0, 0)).1)
            ((sr2lalpGen N ms false).getD k (0, 0, 0)).2.1)
        (offT ((sr2lalpGen N ms false).getD k (0, 0, 0)).1 +
          sr2lagSlotT (ms ((sr2lalpGen N ms false).getD k (0, 0, 0)).1)
            ((sr2lalpGen N ms false).getD k (0, 0, 0)).2.1)
        (((sr2lalpGen N ms false).getD k (0, 0, 0)).2.2 : ZMod 17) = tb k := by
  obtain ⟨β, hβ, p, hp, i, hi, hb, hget, hk'⟩ := sr2lalp_gen_get N ms false hk
  rw [hget]
  have hb' : ((ms β).getD p 0).testBit i = false := by simpa using hb
  refine ⟨hβ, hp, hi, hb', ?_⟩
  have e : ∑ β' ∈ range β, (17 * (ms β').length - ((ms β').map Sr2lakTy.pop).sum) =
      ∑ β' ∈ range β,
        ∑ p' ∈ range (ms β').length, (sr2lalpS false ((ms β').getD p' 0)).length :=
    Finset.sum_congr rfl fun β' _ => by rw [← sr2lalp_slotT_len, sr2lalp_slotT _ le_rfl]
  rw [sr2lalp_phys_nat _ _ _ _ _ hi, if_neg (by rw [hb']; decide), hk', hT β, e,
    sr2lalp_slotT _ hp.le, sr2lalp_srank, ← sr2lalp_rk_false]

theorem sr2lalp_gen_len_src (N : ℕ) (ms : ℕ → List ℕ) :
    (sr2lalpGen N ms true).length = ∑ β ∈ range N, ((ms β).map Sr2lakTy.pop).sum := by
  rw [sr2lalp_gen_len]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← sr2lalp_slotS_len, sr2lalp_slotS _ le_rfl]

theorem sr2lalp_gen_len_tgt (N : ℕ) (ms : ℕ → List ℕ) :
    (sr2lalpGen N ms false).length =
      ∑ β ∈ range N, (17 * (ms β).length - ((ms β).map Sr2lakTy.pop).sum) := by
  rw [sr2lalp_gen_len]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← sr2lalp_slotT_len, sr2lalp_slotT _ le_rfl]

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
# W16(a) affine kind, labelling piece B: the relative map is `tupleMap` in physical coordinates
(`ModSr2LayAffineKindLabRel`)

* `sr2lalr_fSite`, `sr2lalr_oSite`: the global site `off β + q` is `(β, q)`.
* `sr2lalr_F_CX`, `sr2lalr_O_CB`: the canonical transporters rebuild the words, so equal
  canonical representatives give `U_R = F Δx U_D`, `V_R = O Δx Δk V_D` (`sr2lalr_tupleMap`).
* `sr2lalr_relF`, `sr2lalr_relO`: then the receiver's physical bit at `(β, p, i)` is the donor's
  physical bit at `sr2lagSrcF/SrcO τb (β, p, i)` (frames are permutations, orientations
  invertible).
* `sr2lalr_srcF_own`, `sr2lalr_srcO_own`: for the own description the relative map is the
  identity on valid positions; `sr2lalr_srcF_valid`, `sr2lalr_srcO_valid`: it keeps positions
  valid.
-/

set_option linter.style.haveILetI false

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Sites -/

theorem sr2lalr_flat_at {α : Type*} (g : ℕ → List α) (d : α) {N β r : ℕ} (hβ : β < N)
    (hr : r < (g β).length) :
    ((List.range N).flatMap g).getD ((∑ i ∈ range β, (g i).length) + r) d = (g β).getD r d :=
  RamLib.getD_flatMap_range_off g hβ hr d

theorem sr2lalr_off_lt (lay : Sr2lakLay) (f : Sr2lakTy → ℕ) {β q : ℕ} (hβ : β < lay.nB)
    (hq : q < f (lay.ty β)) : lay.off f β + q < lay.tot f := by
  unfold Sr2lakLay.tot Sr2lakLay.off
  have hle : (∑ i ∈ range (β + 1), f (lay.ty i)) ≤ ∑ i ∈ range lay.nB, f (lay.ty i) :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
  rw [Finset.sum_range_succ] at hle
  omega

theorem sr2lalr_fSite (lay : Sr2lakLay) {β q : ℕ} (hβ : β < lay.nB) (hq : q < (lay.ty β).nF) :
    sr2lagFS (lay := lay) (lay.off (·.nF) β + q) = (β, q) := by
  unfold sr2lagFS Sr2lakLay.fSites Sr2lakLay.off
  have := sr2lalr_flat_at (fun β => (List.range (lay.ty β).nF).map fun q => (β, q)) (0, 0) hβ
    (r := q) (by simpa using hq)
  simp only [List.length_map, List.length_range] at this
  rw [this, List.getD_eq_getElem _ _ (by simpa using hq)]
  simp

theorem sr2lalr_oSite (lay : Sr2lakLay) {β q : ℕ} (hβ : β < lay.nB) (hq : q < (lay.ty β).nO) :
    sr2lagOS (lay := lay) (lay.off (·.nO) β + q) = (β, q) := by
  unfold sr2lagOS Sr2lakLay.oSites Sr2lakLay.off
  have := sr2lalr_flat_at (fun β => (List.range (lay.ty β).nO).map fun q => (β, q)) (0, 0) hβ
    (r := q) (by simpa using hq)
  simp only [List.length_map, List.length_range] at this
  rw [this, List.getD_eq_getElem _ _ (by simpa using hq)]
  simp

/-! ## 2. Canonical transporters rebuild the words -/

section Canon

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2lalr_F_CX (u : SrSites17 lay.mF) :
    (sr2lagAct φ).F (sr2lagCX φ u) (sr2lagCA φ u) = u := by
  letI := sr2lagOrdS lay.mF; letI := sr2lagOrdS lay.mO
  letI := sr2lagOrdV lay.dX; letI := sr2lagOrdV lay.dZ
  exact F_canonX_canonA (sr2lagAct φ) u

theorem sr2lalr_O_CB (u : SrSites17 lay.mF) (v : SrSites17 lay.mO) :
    (sr2lagAct φ).O (sr2lagCX φ u) (sr2lagCK φ u v) (sr2lagCB φ u v) = v := by
  letI := sr2lagOrdS lay.mF; letI := sr2lagOrdS lay.mO
  letI := sr2lagOrdV lay.dX; letI := sr2lagOrdV lay.dZ
  exact O_canonX_canonK_canonB (sr2lagAct φ) u v

/-- **Equal canonical representatives give the tuple map** (`tupleMap` of the canonical tuple). -/
theorem sr2lalr_tupleMap {u₁ u₂ : SrSites17 lay.mF} {v₁ v₂ : SrSites17 lay.mO}
    (ha : sr2lagCA φ u₁ = sr2lagCA φ u₂) (hb : sr2lagCB φ u₁ v₁ = sr2lagCB φ u₂ v₂) :
    u₂ = (sr2lagAct φ).F (sr2lagCX φ u₂ - sr2lagCX φ u₁) u₁ ∧
      v₂ = (sr2lagAct φ).O (sr2lagCX φ u₂ - sr2lagCX φ u₁)
        (sr2lagCK φ u₂ v₂ - sr2lagCK φ u₁ v₁) v₁ := by
  constructor
  · calc u₂ = (sr2lagAct φ).F (sr2lagCX φ u₂) (sr2lagCA φ u₂) := (sr2lalr_F_CX φ u₂).symm
      _ = (sr2lagAct φ).F (sr2lagCX φ u₂ - sr2lagCX φ u₁ + sr2lagCX φ u₁) (sr2lagCA φ u₁) := by
          rw [sub_add_cancel, ha]
      _ = _ := by rw [(sr2lagAct φ).F_add, sr2lalr_F_CX]
  · calc v₂ = (sr2lagAct φ).O (sr2lagCX φ u₂) (sr2lagCK φ u₂ v₂) (sr2lagCB φ u₂ v₂) :=
          (sr2lalr_O_CB φ u₂ v₂).symm
      _ = (sr2lagAct φ).O (sr2lagCX φ u₂ - sr2lagCX φ u₁ + sr2lagCX φ u₁)
            (sr2lagCK φ u₂ v₂ - sr2lagCK φ u₁ v₁ + sr2lagCK φ u₁ v₁) (sr2lagCB φ u₁ v₁) := by
          rw [sub_add_cancel, sub_add_cancel, hb]
      _ = _ := by rw [(sr2lagAct φ).O_add, sr2lalr_O_CB]

end Canon

/-! ## 3. Physical form of the tuple map -/

section Rel

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2lalr_affInv_apply (g : SrAff17) (j : ZMod 17) :
    sr2lagAffInv g (srAff17Apply g j) = j := by
  unfold sr2lagAffInv srAff17Apply
  rw [add_sub_cancel_right, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

theorem sr2lalr_actWord (g : SrAff17) (w : SrWord17) (c : ZMod 17) :
    srAff17ActWord g w c = w (sr2lagAffInv g c) := rfl

/-- **Fixed sections.** If `U_R = F x U_D`, the receiver's physical fixed bit at `(β, p, i)` is
the donor's at `SrcF τb (β, p, i)`. -/
theorem sr2lalr_relF {v a v' a' : ℕ} {x : Fin lay.dX → ZMod 17} (τ : Sr2lagTb)
    (hu : sr2lagU φ v a = (sr2lagAct φ).F x (sr2lagU φ v' a'))
    (hlsD : τ.lsD = sr2lagLabS lay a') (hlsR : τ.lsR = sr2lagLabS lay a)
    (hx : sr2lagVec lay.dX τ.dx = x)
    {β p i : ℕ} (hβ : β < lay.nB) (hp : p < (lay.ty β).nF) :
    sr2lagPhysF lay v a β p (i : ZMod 17) =
      sr2lagPhysF lay v' a' (sr2lagSrcF φ τ (β, p, i)).1 (sr2lagSrcF φ τ (β, p, i)).2.1
        ((sr2lagSrcF φ τ (β, p, i)).2.2 : ZMod 17) := by
  set q := sr2lagPermInv (lay.ty β).nF (sr2lagD φ (sr2lagFFix lay τ.lsR β)) p with hqdef
  have hq : q < (lay.ty β).nF := sr2lalb_permInv_lt hp
  have hpq : sr2lagFSlot φ τ.lsR β q = p := sr2lalb_perm_permInv hp
  have hs : lay.off (·.nF) β + q < lay.mF := sr2lalr_off_lt lay (·.nF) hβ hq
  have hsite := sr2lalr_fSite lay hβ hq
  have h := congrFun (congrFun hu ⟨_, hs⟩) (srAff17Apply (sr2lagFOri φ τ.lsR β q) (i : ZMod 17))
  simp only [sr2lagU, sr2lagAct, srPrime17Action, sr2lagPF, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, srShift17ActWord] at h
  rw [hsite, ← hlsR, hpq, srAff17ActWord_apply, ← hlsD] at h
  simp only at h
  rw [h, sr2lalr_actWord]
  simp only [sr2lagSrcF, ← hqdef, hx, ZMod.natCast_zmod_val]

/-- **Omitted sections.** If `V_R = O x k V_D`, the receiver's physical omitted bit at
`(β, p, i)` is the donor's at `SrcO τb (β, p, i)`. -/
theorem sr2lalr_relO {v a v' a' : ℕ} {x : Fin lay.dX → ZMod 17} {k : Fin lay.dZ → ZMod 17}
    (τ : Sr2lagTb)
    (hv : sr2lagV φ v a = (sr2lagAct φ).O x k (sr2lagV φ v' a'))
    (hlsD : τ.lsD = sr2lagLabS lay a') (hltD : τ.ltD = sr2lagLabT lay v')
    (hlsR : τ.lsR = sr2lagLabS lay a) (hltR : τ.ltR = sr2lagLabT lay v)
    (hx : sr2lagVec lay.dX τ.dx = x) (hk : sr2lagVec lay.dZ τ.dk = k)
    {β p i : ℕ} (hβ : β < lay.nB) (hp : p < (lay.ty β).nO) :
    sr2lagPhysO lay v a β p (i : ZMod 17) =
      sr2lagPhysO lay v' a' (sr2lagSrcO φ τ (β, p, i)).1 (sr2lagSrcO φ τ (β, p, i)).2.1
        ((sr2lagSrcO φ τ (β, p, i)).2.2 : ZMod 17) := by
  set κR := sr2lagKap (lay := lay) τ.lsR τ.ltR β with hκR
  set q := sr2lagPermInv (lay.ty β).nO (sr2lagD φ (sr2lagOFix lay β κR)) p with hqdef
  have hq : q < (lay.ty β).nO := sr2lalb_permInv_lt hp
  have hpq : sr2lagOSlot φ β κR q = p := sr2lalb_perm_permInv hp
  have hs : lay.off (·.nO) β + q < lay.mO := sr2lalr_off_lt lay (·.nO) hβ hq
  have hsite := sr2lalr_oSite lay hβ hq
  have h := congrFun (congrFun hv ⟨_, hs⟩)
    (srAff17Apply (sr2lagOOri φ β κR q) (i : ZMod 17) - sr2lagVis φ τ.lsR τ.ltR β q)
  simp only [sr2lagV, sr2lagAct, srPrime17Action, sr2lagPFO, sr2lagPO, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, srShift17ActWord] at h
  rw [hsite, ← hlsR, ← hltR, ← hκR, sub_neg_eq_add, sub_add_cancel, hpq, srAff17ActWord_apply,
    ← hlsD, ← hltD] at h
  simp only at h
  rw [h, sr2lalr_actWord]
  have hOH : sr2lagOH φ x 0 β q + sr2lagOH φ 0 k β q = sr2lagOH φ x k β q := by
    rw [← sr2lag_OH_add]; simp
  simp only [sr2lagSrcO, ← hκR, ← hqdef, hx, hk, ZMod.natCast_zmod_val]
  rw [← hOH]
  congr 2
  ring

/-! ## 4. Validity and the own description -/

theorem sr2lalr_srcF_valid (τ : Sr2lagTb) {β p i : ℕ} (hp : p < (lay.ty β).nF) :
    (sr2lagSrcF φ τ (β, p, i)).1 = β ∧
      (sr2lagSrcF φ τ (β, p, i)).2.1 < (lay.ty β).nF ∧ (sr2lagSrcF φ τ (β, p, i)).2.2 < 17 :=
  ⟨rfl, sr2lalb_perm_lt (sr2lalb_permInv_lt hp), by simp only [sr2lagSrcF]; exact ZMod.val_lt _⟩

theorem sr2lalr_srcO_valid (τ : Sr2lagTb) {β p i : ℕ} (hp : p < (lay.ty β).nO) :
    (sr2lagSrcO φ τ (β, p, i)).1 = β ∧
      (sr2lagSrcO φ τ (β, p, i)).2.1 < (lay.ty β).nO ∧ (sr2lagSrcO φ τ (β, p, i)).2.2 < 17 :=
  ⟨rfl, sr2lalb_perm_lt (sr2lalb_permInv_lt hp), by simp only [sr2lagSrcO]; exact ZMod.val_lt _⟩

theorem sr2lalr_vec_zero (d : ℕ) : sr2lagVec d 0 = 0 := by
  funext i; simp [sr2lagVec]

theorem sr2lalr_srcF_own (τ : Sr2lagTb) (hls : τ.lsD = τ.lsR) (hdx : τ.dx = 0) {β p i : ℕ}
    (hp : p < (lay.ty β).nF) (hi : i < 17) : sr2lagSrcF φ τ (β, p, i) = (β, p, i) := by
  have hpq := sr2lalb_perm_permInv (d := sr2lagD φ (sr2lagFFix lay τ.lsR β)) hp
  simp only [sr2lagSrcF, hdx, sr2lalr_vec_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    sub_zero, hls]
  unfold sr2lagFSlot
  rw [hpq, sr2lalr_affInv_apply, sr2lalp_val17 hi]

theorem sr2lalr_srcO_own (τ : Sr2lagTb) (hls : τ.lsD = τ.lsR) (hlt : τ.ltD = τ.ltR)
    (hdx : τ.dx = 0) (hdk : τ.dk = 0) {β p i : ℕ}
    (hp : p < (lay.ty β).nO) (hi : i < 17) : sr2lagSrcO φ τ (β, p, i) = (β, p, i) := by
  have hpq := sr2lalb_perm_permInv
    (d := sr2lagD φ (sr2lagOFix lay β (sr2lagKap (lay := lay) τ.lsR τ.ltR β))) hp
  simp only [sr2lagSrcO, hdx, hdk, sr2lalr_vec_zero, sr2lag_OH_zero, sub_zero, hls, hlt,
    sub_add_cancel]
  unfold sr2lagOSlot
  rw [hpq, sr2lalr_affInv_apply, sr2lalp_val17 hi]

end Rel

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
# W16(a) affine kind, labelling piece B: equal bin and row give equal canonical keys
(`ModSr2LayAffineKindLabKey`)

* Generic (any affine point data): equal bins give equal outer bins and equal local names at
  every `(s, g, c)`; equal rows give equal row prefixes (`sr2lalk_bin`, `sr2lalk_row`). Local
  names are recovered from the `(acu, cu)` digits through the prefix permutation `preF`, which
  is injective on `[0, A·B)` (`Sr2IncRec.Valid`).
* At `sr2lagPts`: equal outer bins give equal invariant sources and equal `canonA` (rank in
  `RepsX`); equal row prefixes and local names give equal invariant targets and equal `canonB`
  (rank among the pure representatives with the same names) (`sr2lalk_key`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Generic: local names from the digits -/

section Generic

variable {ent : List IncFactor × ℕ} {t : ℕ} {loc : Sr2lakLoc} {numR numJ nP : ℕ}
  {D : Sr2lakPts numR numJ nP} {π : Fin numJ → Fin nP}

theorem sr2lalk_prodA_pos (ent : List IncFactor × ℕ) : 0 < (sr2lnkfA ent).prod := by
  rw [(sr2lnkf_prods ent).1]; exact (sr2lnkf_mixDims_pos ent.2 ent.1).2.2.2.1

theorem sr2lalk_prodC_pos (ent : List IncFactor × ℕ) : 0 < (sr2lnkfC ent).prod := by
  rw [(sr2lnkf_prods ent).2.2]; exact (sr2lnkf_mixDims_pos ent.2 ent.1).2.2.2.2.2

/-- Equal encoded copies give equal copy digits. -/
theorem sr2lalk_encD_eq {A m k : ℕ} (hA : 0 < A) {f g : ℕ → ℕ} (hf : ∀ c < k, f c < A)
    (hg : ∀ c < k, g c < A) (hm : m = A ^ k)
    (h : sr2itEncD A f k % m = sr2itEncD A g k % m) : ∀ c < k, f c = g c := by
  subst hm
  rw [Nat.mod_eq_of_lt (sr2itEncD_lt hf), Nat.mod_eq_of_lt (sr2itEncD_lt hg)] at h
  intro c hc
  rw [← sr2itEncD_digit hA hf c hc, ← sr2itEncD_digit hA hg c hc, h]

/-- Prefix and suffix digits determine a valid name. -/
theorem sr2lalk_name_eq {R : Sr2IncRec} (hV : R.Valid) (hB : 0 < R.B) {y y' : ℕ}
    (hy : y < R.A * R.B) (hy' : y' < R.A * R.B)
    (hA : R.preF y / R.B % R.A = R.preF y' / R.B % R.A) (hC : R.preF y % R.B = R.preF y' % R.B) :
    y = y' := by
  have h1 := hV.pre_lt y hy
  have h2 := hV.pre_lt y' hy'
  have e1 : R.preF y / R.B < R.A := by rw [Nat.div_lt_iff_lt_mul hB]; exact h1
  have e2 : R.preF y' / R.B < R.A := by rw [Nat.div_lt_iff_lt_mul hB]; exact h2
  rw [Nat.mod_eq_of_lt e1, Nat.mod_eq_of_lt e2] at hA
  have hp : R.preF y = R.preF y' := by
    rw [← Nat.div_add_mod (R.preF y) R.B, ← Nat.div_add_mod (R.preF y') R.B, hA, hC]
  rw [← hV.inv_pre y hy, ← hV.inv_pre y' hy', hp]

/-- **Equal bins and rows**: equal outer bins, equal row prefixes and equal local names. -/
theorem sr2lalk_binrow (hloc : Sr2lakLocOK ent loc)
    (hy : ∀ P, ∀ s < t, ∀ g < (sr2lnkfUs ent).length, ∀ c < loc.kk g,
      D.y P s g c < (loc.R g).A * (loc.R g).B)
    {P Q : Fin numR × Fin nP}
    (hbin : (sr2lakfFrame ent t loc D π).bin P = (sr2lakfFrame ent t loc D π).bin Q)
    (hrow : (sr2lakfFrame ent t loc D π).row P = (sr2lakfFrame ent t loc D π).row Q) :
    D.outer P = D.outer Q ∧ D.rpre P = D.rpre Q ∧
      ∀ s < t, ∀ g < (sr2lnkfUs ent).length, ∀ c < loc.kk g, D.y P s g c = D.y Q s g c := by
  have hb : (sr2lakfAddr ent t loc D π).binN P = (sr2lakfAddr ent t loc D π).binN Q :=
    congrArg Fin.val hbin
  have hr : (sr2lakfAddr ent t loc D π).rowN P = (sr2lakfAddr ent t loc D π).rowN Q :=
    congrArg Fin.val hrow
  obtain ⟨ho, hd⟩ := sr2lnkf_enc_inj (sr2lalk_prodA_pos ent)
    ((sr2lakfAddr ent t loc D π).acu_ok P) ((sr2lakfAddr ent t loc D π).acu_ok Q) hb
  obtain ⟨hp, hd'⟩ := sr2lnkf_enc_inj (sr2lalk_prodC_pos ent)
    ((sr2lakfAddr ent t loc D π).cu_ok P) ((sr2lakfAddr ent t loc D π).cu_ok Q) hr
  refine ⟨ho, hp, fun s hs g hg c hc => ?_⟩
  obtain ⟨hV, hA, hB, -, -, -, hAg, -, hCg⟩ := hloc g hg
  have hcA := sr2lalk_encD_eq hA (fun c _ => Nat.mod_lt _ hA) (fun c _ => Nat.mod_lt _ hA)
    hAg (hd s hs g (by rw [sr2lnkf_lenA]; exact hg)) c hc
  have hcC := sr2lalk_encD_eq hB (fun c _ => Nat.mod_lt _ hB) (fun c _ => Nat.mod_lt _ hB)
    hCg (hd' s hs g (by rw [sr2lnkf_lenC]; exact hg)) c hc
  exact sr2lalk_name_eq hV hB (hy P s hs g hg c hc) (hy Q s hs g hg c hc) hcA hcC

end Generic

/-! ## 2. Ranks and mixed radix -/

theorem sr2lalk_rank_lt {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ) {a : α}
    (ha : a ∈ S) : (S.filter fun x => f x < f a).card < S.card := by
  refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => ?_⟩
  have := h ha
  simp at this

theorem sr2lalk_rank_inj {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) {a b : α} (ha : a ∈ S) (hb : b ∈ S)
    (h : (S.filter fun x => f x < f a).card = (S.filter fun x => f x < f b).card) : a = b := by
  by_contra hne
  have hne' : f a ≠ f b := fun e => hne (hf a ha b hb e)
  have key : ∀ a b, a ∈ S → b ∈ S → f a < f b →
      (S.filter fun x => f x < f a).card < (S.filter fun x => f x < f b).card := by
    intro a b ha hb hlt
    refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, lt_trans hx.2 hlt⟩
    · have := hsub (Finset.mem_filter.mpr ⟨ha, hlt⟩)
      simp at this
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · have := key a b ha hb hlt; omega
  · have := key b a hb ha hlt; omega

theorem sr2lalk_mix3 {N R u₁ o₁ k₁ u₂ o₂ k₂ : ℕ} (ho₁ : o₁ < N) (hk₁ : k₁ < R) (ho₂ : o₂ < N)
    (hk₂ : k₂ < R) (h : (u₁ * N + o₁) * R + k₁ = (u₂ * N + o₂) * R + k₂) :
    u₁ = u₂ ∧ o₁ = o₂ ∧ k₁ = k₂ := by
  have hR : 0 < R := by omega
  have hN : 0 < N := by omega
  have e1 : ∀ u o k, o < N → k < R → ((u * N + o) * R + k) % R = k := fun u o k _ hk => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  have e2 : ∀ u o k, o < N → k < R → ((u * N + o) * R + k) / R = u * N + o := fun u o k _ hk => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hk, zero_add]
  have hk := e1 u₁ o₁ k₁ ho₁ hk₁; rw [h, e1 u₂ o₂ k₂ ho₂ hk₂] at hk
  have hq := e2 u₁ o₁ k₁ ho₁ hk₁; rw [h, e2 u₂ o₂ k₂ ho₂ hk₂] at hq
  have ho : o₂ = o₁ := by
    have := congrArg (· % N) hq
    simp only [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt ho₁, Nat.mod_eq_of_lt ho₂] at this
    exact this
  subst ho
  have hu : u₂ * N = u₁ * N := by omega
  exact ⟨(Nat.eq_of_mul_eq_mul_right hN hu).symm, rfl, hk.symm⟩

theorem sr2lalk_mix3_mod {U N R u₁ o₁ k₁ u₂ o₂ k₂ : ℕ} (hu₁ : u₁ < U) (ho₁ : o₁ < N)
    (hk₁ : k₁ < R) (hu₂ : u₂ < U) (ho₂ : o₂ < N) (hk₂ : k₂ < R)
    (h : ((u₁ * N + o₁) * R + k₁) % max 1 (U * N * R) =
      ((u₂ * N + o₂) * R + k₂) % max 1 (U * N * R)) :
    u₁ = u₂ ∧ o₁ = o₂ ∧ k₁ = k₂ := by
  have hlt : ∀ u o k, u < U → o < N → k < R → (u * N + o) * R + k < max 1 (U * N * R) := by
    intro u o k hu ho hk
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    calc (u * N + o) * R + k < (u * N + o) * R + R := by omega
      _ = (u * N + o + 1) * R := by ring
      _ ≤ (u * N + N) * R := Nat.mul_le_mul_right _ (by omega)
      _ = (u + 1) * N * R := by ring
      _ ≤ U * N * R := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)
  rw [Nat.mod_eq_of_lt (hlt _ _ _ hu₁ ho₁ hk₁), Nat.mod_eq_of_lt (hlt _ _ _ hu₂ ho₂ hk₂)] at h
  exact sr2lalk_mix3 ho₁ hk₁ ho₂ hk₂ h

/-! ## 3. At the affine point data -/

section Pts

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)

theorem sr2lalk_CA_mem (u : SrSites17 lay.mF) : sr2lagCA φ u ∈ sr2lagRepsX φ :=
  Finset.mem_image_of_mem _ (Finset.mem_univ u)

theorem sr2lalk_CB_mem (u : SrSites17 lay.mF) (v : SrSites17 lay.mO) :
    sr2lagCB φ u v ∈ sr2lagRepsK φ :=
  Finset.mem_image.mpr ⟨(sr2lagAct φ).O (-(sr2lagCX φ u)) 0 v, Finset.mem_univ _, rfl⟩

/-- Equal local names at every slot give equal name lists. -/
theorem sr2lalk_names {t G : ℕ}
    (hcov : ∀ β < lay.nB, ∃ s < t, ∃ g < G, ∃ c < sr2lagKK φ g, sr2lagSlotBlk φ s g c = some β)
    {P Q : Fin numR × Fin nP}
    (hy : ∀ s < t, ∀ g < G, ∀ c < sr2lagKK φ g,
      (sr2lagPts lay φ π).y P s g c = (sr2lagPts lay φ π).y Q s g c) :
    sr2lagNames (sr2lagCB φ (sr2lagU φ P.1.val P.2.val) (sr2lagV φ P.1.val P.2.val)) =
      sr2lagNames (sr2lagCB φ (sr2lagU φ Q.1.val Q.2.val) (sr2lagV φ Q.1.val Q.2.val)) := by
  unfold sr2lagNames
  refine List.map_congr_left fun β hβ => ?_
  obtain ⟨s, hs, g, hg, c, hc, hsl⟩ := hcov β (List.mem_range.mp hβ)
  have := hy s hs g hg c hc
  simp only [sr2lagPts, hsl] at this
  exact this

/-- **Equal outer bins, row prefixes and names give equal canonical keys.** -/
theorem sr2lalk_key
    (hrk : ∀ P : Fin numR × Fin nP,
      sr2lagRankB φ (sr2lagCB φ (sr2lagU φ P.1.val P.2.val) (sr2lagV φ P.1.val P.2.val)) <
        sr2lagRKr lay)
    {P Q : Fin numR × Fin nP}
    (hout : (sr2lagPts lay φ π).outer P = (sr2lagPts lay φ π).outer Q)
    (hrp : (sr2lagPts lay φ π).rpre P = (sr2lagPts lay φ π).rpre Q)
    (hnm : sr2lagNames (sr2lagCB φ (sr2lagU φ P.1.val P.2.val) (sr2lagV φ P.1.val P.2.val)) =
      sr2lagNames (sr2lagCB φ (sr2lagU φ Q.1.val Q.2.val) (sr2lagV φ Q.1.val Q.2.val))) :
    sr2lagUS lay P.2.val = sr2lagUS lay Q.2.val ∧ sr2lagOvS lay P.2.val = sr2lagOvS lay Q.2.val ∧
      sr2lagUT lay P.1.val = sr2lagUT lay Q.1.val ∧ sr2lagOvT lay P.1.val = sr2lagOvT lay Q.1.val ∧
      sr2lagCA φ (sr2lagU φ P.1.val P.2.val) = sr2lagCA φ (sr2lagU φ Q.1.val Q.2.val) ∧
      sr2lagCB φ (sr2lagU φ P.1.val P.2.val) (sr2lagV φ P.1.val P.2.val) =
        sr2lagCB φ (sr2lagU φ Q.1.val Q.2.val) (sr2lagV φ Q.1.val Q.2.val) := by
  simp only [sr2lagPts, sr2lagNInvS, sr2lagNInvT] at hout hrp
  obtain ⟨h1, h2, h3⟩ := sr2lalk_mix3_mod (sr2lalb_US_lt lay _) (sr2lalb_OvS_lt lay P.2.isLt)
    (sr2lalk_rank_lt _ _ (sr2lalk_CA_mem φ _)) (sr2lalb_US_lt lay _)
    (sr2lalb_OvS_lt lay Q.2.isLt) (sr2lalk_rank_lt _ _ (sr2lalk_CA_mem φ _)) hout
  obtain ⟨h4, h5, h6⟩ := sr2lalk_mix3_mod (sr2lalb_UT_lt lay _) (sr2lalb_OvT_lt lay P.1.isLt)
    (hrk P) (sr2lalb_UT_lt lay _) (sr2lalb_OvT_lt lay Q.1.isLt) (hrk Q) hrp
  refine ⟨h1, h2, h4, h5, ?_, ?_⟩
  · exact sr2lalk_rank_inj _ _ (fun x _ y _ e => sr2lagCodeS_inj _ e) (sr2lalk_CA_mem φ _)
      (sr2lalk_CA_mem φ _) h3
  · unfold sr2lagRankB at h6
    rw [← Finset.filter_filter, ← Finset.filter_filter, ← hnm] at h6
    refine sr2lalk_rank_inj _ _ (fun x _ y _ e => sr2lagCodeS_inj _ e) ?_ ?_ h6
    · exact Finset.mem_filter.mpr ⟨sr2lalk_CB_mem φ _ _, rfl⟩
    · exact Finset.mem_filter.mpr ⟨sr2lalk_CB_mem φ _ _, hnm.symm⟩

end Pts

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
# W16(a) affine kind, labelling piece B: field positions, base-tuple codes, the tuple list
(`ModSr2LayAffineKindLabTb`)

* `sr2lal_posFS/FT/OS/OT`: entry `k` of a field's position list is a valid position whose
  physical bit is field bit `k`.
* `sr2lal_pool_eq`, `sr2lal_row_eq`: two pool (row) words with equal invariant fields and label,
  and equal physical bits at every source (target) position, are equal.
* `sr2lal_tbOf_code`, `sr2lal_tbCode_lt`: base-tuple codes decode.
* `sr2lal_tups_get`: a member's index in `sr2lagTups` reads it back.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Field positions -/

section Pos

variable (lay : Sr2lakLay)

theorem sr2lal_posF_gen (src : Bool) :
    sr2lagPos lay true src = sr2lalpGen lay.nB (fun β => (lay.ty β).fM) src := rfl

theorem sr2lal_posO_gen (src : Bool) :
    sr2lagPos lay false src = sr2lalpGen lay.nB (fun β => (lay.ty β).oM) src := rfl

theorem sr2lal_lenFS : (sr2lagPos lay true true).length = lay.FS := by
  rw [sr2lal_posF_gen, sr2lalp_gen_len_src]; rfl

theorem sr2lal_lenFT : (sr2lagPos lay true false).length = lay.FT := by
  rw [sr2lal_posF_gen, sr2lalp_gen_len_tgt]; rfl

theorem sr2lal_lenOS : (sr2lagPos lay false true).length = lay.OS := by
  rw [sr2lal_posO_gen, sr2lalp_gen_len_src]; rfl

theorem sr2lal_lenOT : (sr2lagPos lay false false).length = lay.OT := by
  rw [sr2lal_posO_gen, sr2lalp_gen_len_tgt]; rfl

/-- Validity of a fixed / omitted position. -/
def Sr2lalVF (P : ℕ × ℕ × ℕ) : Prop := P.1 < lay.nB ∧ P.2.1 < (lay.ty P.1).nF ∧ P.2.2 < 17
def Sr2lalVO (P : ℕ × ℕ × ℕ) : Prop := P.1 < lay.nB ∧ P.2.1 < (lay.ty P.1).nO ∧ P.2.2 < 17

theorem sr2lal_posFS (v a : ℕ) {k : ℕ} (hk : k < lay.FS) :
    Sr2lalVF lay ((sr2lagPos lay true true).getD k (0, 0, 0)) ∧
      sr2lagIsSrcF (lay := lay) ((sr2lagPos lay true true).getD k (0, 0, 0)) = true ∧
      sr2lagPhysF lay v a ((sr2lagPos lay true true).getD k (0, 0, 0)).1
        ((sr2lagPos lay true true).getD k (0, 0, 0)).2.1
        (((sr2lagPos lay true true).getD k (0, 0, 0)).2.2 : ZMod 17) = sr2lagFSb lay a k := by
  rw [← sr2lal_lenFS, sr2lal_posF_gen] at hk
  rw [sr2lal_posF_gen]
  obtain ⟨h1, h2, h3, h4, h5⟩ := sr2lalp_gen_src lay.nB (fun β => (lay.ty β).fM)
    (sr2lagFSb lay a) (sr2lagFTb lay v) (lay.off (·.fS)) (lay.off (·.fT)) (fun _ => rfl) hk
  exact ⟨⟨h1, h2, h3⟩, h4, h5⟩

theorem sr2lal_posFT (v a : ℕ) {k : ℕ} (hk : k < lay.FT) :
    Sr2lalVF lay ((sr2lagPos lay true false).getD k (0, 0, 0)) ∧
      sr2lagIsSrcF (lay := lay) ((sr2lagPos lay true false).getD k (0, 0, 0)) = false ∧
      sr2lagPhysF lay v a ((sr2lagPos lay true false).getD k (0, 0, 0)).1
        ((sr2lagPos lay true false).getD k (0, 0, 0)).2.1
        (((sr2lagPos lay true false).getD k (0, 0, 0)).2.2 : ZMod 17) = sr2lagFTb lay v k := by
  rw [← sr2lal_lenFT, sr2lal_posF_gen] at hk
  rw [sr2lal_posF_gen]
  obtain ⟨h1, h2, h3, h4, h5⟩ := sr2lalp_gen_tgt lay.nB (fun β => (lay.ty β).fM)
    (sr2lagFSb lay a) (sr2lagFTb lay v) (lay.off (·.fS)) (lay.off (·.fT)) (fun _ => rfl) hk
  exact ⟨⟨h1, h2, h3⟩, h4, h5⟩

theorem sr2lal_posOS (v a : ℕ) {k : ℕ} (hk : k < lay.OS) :
    Sr2lalVO lay ((sr2lagPos lay false true).getD k (0, 0, 0)) ∧
      sr2lagIsSrcO (lay := lay) ((sr2lagPos lay false true).getD k (0, 0, 0)) = true ∧
      sr2lagPhysO lay v a ((sr2lagPos lay false true).getD k (0, 0, 0)).1
        ((sr2lagPos lay false true).getD k (0, 0, 0)).2.1
        (((sr2lagPos lay false true).getD k (0, 0, 0)).2.2 : ZMod 17) = sr2lagOSb lay a k := by
  rw [← sr2lal_lenOS, sr2lal_posO_gen] at hk
  rw [sr2lal_posO_gen]
  obtain ⟨h1, h2, h3, h4, h5⟩ := sr2lalp_gen_src lay.nB (fun β => (lay.ty β).oM)
    (sr2lagOSb lay a) (sr2lagOTb lay v) (lay.off (·.oS)) (lay.off (·.oT)) (fun _ => rfl) hk
  exact ⟨⟨h1, h2, h3⟩, h4, h5⟩

theorem sr2lal_posOT (v a : ℕ) {k : ℕ} (hk : k < lay.OT) :
    Sr2lalVO lay ((sr2lagPos lay false false).getD k (0, 0, 0)) ∧
      sr2lagIsSrcO (lay := lay) ((sr2lagPos lay false false).getD k (0, 0, 0)) = false ∧
      sr2lagPhysO lay v a ((sr2lagPos lay false false).getD k (0, 0, 0)).1
        ((sr2lagPos lay false false).getD k (0, 0, 0)).2.1
        (((sr2lagPos lay false false).getD k (0, 0, 0)).2.2 : ZMod 17) = sr2lagOTb lay v k := by
  rw [← sr2lal_lenOT, sr2lal_posO_gen] at hk
  rw [sr2lal_posO_gen]
  obtain ⟨h1, h2, h3, h4, h5⟩ := sr2lalp_gen_tgt lay.nB (fun β => (lay.ty β).oM)
    (sr2lagOSb lay a) (sr2lagOTb lay v) (lay.off (·.oS)) (lay.off (·.oT)) (fun _ => rfl) hk
  exact ⟨⟨h1, h2, h3⟩, h4, h5⟩

/-- A valid source position is listed. -/
theorem sr2lal_memFS {P : ℕ × ℕ × ℕ} (hP : Sr2lalVF lay P) (hs : sr2lagIsSrcF (lay := lay) P = true) :
    P ∈ sr2lagPos lay true true := by
  obtain ⟨β, p, i⟩ := P
  rw [sr2lal_posF_gen, sr2lalp_gen_mem]
  exact ⟨hP.1, hP.2.1, hP.2.2, by simpa [sr2lagIsSrcF] using hs⟩

theorem sr2lal_memOS {P : ℕ × ℕ × ℕ} (hP : Sr2lalVO lay P) (hs : sr2lagIsSrcO (lay := lay) P = true) :
    P ∈ sr2lagPos lay false true := by
  obtain ⟨β, p, i⟩ := P
  rw [sr2lal_posO_gen, sr2lalp_gen_mem]
  exact ⟨hP.1, hP.2.1, hP.2.2, by simpa [sr2lagIsSrcO] using hs⟩

/-- The listed entry at a member's index is the member. -/
theorem sr2lal_getD_idxOf {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {x : α} (d : α)
    (h : x ∈ l) : l.getD (l.idxOf x) d = x ∧ l.idxOf x < l.length := by
  have hl := List.idxOf_lt_length_iff.mpr h
  rw [List.getD_eq_getElem _ _ hl]
  exact ⟨List.getElem_idxOf hl, hl⟩

/-- **Pool words are determined by their invariant fields, label and physical source bits.** -/
theorem sr2lal_pool_eq {v a v' a' : ℕ} (hus : sr2lagUS lay a = sr2lagUS lay a')
    (hov : sr2lagOvS lay a = sr2lagOvS lay a') (hls : sr2lagLabS lay a = sr2lagLabS lay a')
    (hF : ∀ β < lay.nB, ∀ p < (lay.ty β).nF, ∀ i < 17,
      ((lay.ty β).fM.getD p 0).testBit i = true →
        sr2lagPhysF lay v a β p (i : ZMod 17) = sr2lagPhysF lay v' a' β p (i : ZMod 17))
    (hO : ∀ β < lay.nB, ∀ p < (lay.ty β).nO, ∀ i < 17,
      ((lay.ty β).oM.getD p 0).testBit i = true →
        sr2lagPhysO lay v a β p (i : ZMod 17) = sr2lagPhysO lay v' a' β p (i : ZMod 17)) :
    a = a' := by
  rw [← sr2lalb_asmS lay a, ← sr2lalb_asmS lay a', hus, hov, hls]
  refine sr2lalb_asmS_congr lay (fun k hk => ?_) (fun k hk => ?_)
  · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := sr2lal_posFS lay v a hk
    obtain ⟨-, -, h5'⟩ := sr2lal_posFS lay v' a' hk
    rw [← h5, ← h5']
    exact hF _ h1 _ h2 _ h3 h4
  · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := sr2lal_posOS lay v a hk
    obtain ⟨-, -, h5'⟩ := sr2lal_posOS lay v' a' hk
    rw [← h5, ← h5']
    exact hO _ h1 _ h2 _ h3 h4

/-- **Row words are determined by their invariant fields, label and physical target bits.** -/
theorem sr2lal_row_eq {v a v' a' : ℕ} (hut : sr2lagUT lay v = sr2lagUT lay v')
    (hov : sr2lagOvT lay v = sr2lagOvT lay v') (hlt : sr2lagLabT lay v = sr2lagLabT lay v')
    (hF : ∀ β < lay.nB, ∀ p < (lay.ty β).nF, ∀ i < 17,
      ((lay.ty β).fM.getD p 0).testBit i = false →
        sr2lagPhysF lay v a β p (i : ZMod 17) = sr2lagPhysF lay v' a' β p (i : ZMod 17))
    (hO : ∀ β < lay.nB, ∀ p < (lay.ty β).nO, ∀ i < 17,
      ((lay.ty β).oM.getD p 0).testBit i = false →
        sr2lagPhysO lay v a β p (i : ZMod 17) = sr2lagPhysO lay v' a' β p (i : ZMod 17)) :
    v = v' := by
  rw [← sr2lalb_asmT lay v, ← sr2lalb_asmT lay v', hut, hov, hlt]
  refine sr2lalb_asmT_congr lay (fun k hk => ?_) (fun k hk => ?_)
  · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := sr2lal_posFT lay v a hk
    obtain ⟨-, -, h5'⟩ := sr2lal_posFT lay v' a' hk
    rw [← h5, ← h5']
    exact hF _ h1 _ h2 _ h3 h4
  · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := sr2lal_posOT lay v a hk
    obtain ⟨-, -, h5'⟩ := sr2lal_posOT lay v' a' hk
    rw [← h5, ← h5']
    exact hO _ h1 _ h2 _ h3 h4

end Pos

/-! ## 2. Base-tuple codes and the tuple list -/

section Codes

variable (lay : Sr2lakLay)

theorem sr2lal_divmod {x y M : ℕ} (hy : y < M) : (x * M + y) / M = x ∧ (x * M + y) % M = y := by
  have hM : 0 < M := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hy, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]

theorem sr2lal_tbOf_code (τ : Sr2lagTb) (h1 : τ.ltD < lay.labT) (h2 : τ.lsR < lay.labS)
    (h3 : τ.ltR < lay.labT) (h4 : τ.dx < 17 ^ lay.dX) (h5 : τ.dk < 17 ^ lay.dZ) :
    sr2lagTbOf lay (sr2lagTbCode lay τ) = τ := by
  obtain ⟨lsD, ltD, lsR, ltR, dx, dk⟩ := τ
  simp only at h1 h2 h3 h4 h5
  unfold sr2lagTbOf sr2lagTbCode
  simp only [(sr2lal_divmod h5).1, (sr2lal_divmod h5).2, (sr2lal_divmod h4).1,
    (sr2lal_divmod h4).2, (sr2lal_divmod h3).1, (sr2lal_divmod h3).2, (sr2lal_divmod h2).1,
    (sr2lal_divmod h2).2, (sr2lal_divmod h1).1, (sr2lal_divmod h1).2]

theorem sr2lal_tbCode_lt (τ : Sr2lagTb) (h0 : τ.lsD < lay.labS) (h1 : τ.ltD < lay.labT)
    (h2 : τ.lsR < lay.labS) (h3 : τ.ltR < lay.labT) (h4 : τ.dx < 17 ^ lay.dX)
    (h5 : τ.dk < 17 ^ lay.dZ) : sr2lagTbCode lay τ < sr2lagNTb lay := by
  unfold sr2lagTbCode sr2lagNTb
  exact sr2lnkf_mul_add_lt (sr2lnkf_mul_add_lt (sr2lnkf_mul_add_lt (sr2lnkf_mul_add_lt
    (sr2lnkf_mul_add_lt h0 h1) h2) h3) h4) h5

variable {lay} (φ : Sr2lakDig lay)

theorem sr2lal_mem_tups {c z : ℕ} (hc : c < sr2lagNTb lay) (hok : sr2lagTbOK (sr2lagTbOf lay c) = true)
    (hz : z < 2 ^ sr2lagSig φ (sr2lagTbOf lay c)) : (c, z) ∈ sr2lagTups φ := by
  unfold sr2lagTups
  simp only [List.mem_flatMap, List.mem_range]
  refine ⟨c, hc, ?_⟩
  rw [if_pos hok]
  simp [hz]

/-- **Reading a tuple back**: at a member's index, the base tuple and crossing values. -/
theorem sr2lal_tups_get {c z : ℕ} (hmem : (c, z) ∈ sr2lagTups φ) :
    (sr2lagTups φ).idxOf (c, z) < (sr2lagTups φ).length ∧
      sr2lagTbAt φ ((sr2lagTups φ).idxOf (c, z)) = sr2lagTbOf lay c ∧
      sr2lagZAt φ ((sr2lagTups φ).idxOf (c, z)) = z := by
  obtain ⟨h1, h2⟩ := sr2lal_getD_idxOf (0, 0) hmem
  refine ⟨h2, ?_, ?_⟩
  · unfold sr2lagTbAt; rw [h1]
  · unfold sr2lagZAt; rw [h1]

end Codes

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
# W16(d) nested kind RAM: the time of the param procedure (`ModSr2LayNestedKindRamPt`)

Prefix `sr2lnkrz`.
* `sr2lnkrz_tail_T`, `sr2lnkrz_T`: the machine `sr2lnkrmL` runs in
  `≤ 250 nb + 60 nb B + 510 + 90 E` steps (`E = sr2lnkroE nb B wm`) under `Sr2lnkroH`.
* `sr2lnkrz_val_le`: a linear form with `p, q ≥ 0` evaluated at a table of ratios in `[-1, 1]`
  is `≤ A_s (n + 1)` (`A_s = sr2lnkrzA s`), so `sr2lnkrz_linT_le`: the head time is linear in `n`.
* **`sr2lnkrz_T_le`**: the time `sr2lnkrqT` of the nested param procedure is at most
  `A (log₂ N + Σ es + 2)^(KL + 1)` with `A` independent of `N, es`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. The machine -/

set_option maxHeartbeats 2000000 in
/-- **Time of the tail.** -/
theorem sr2lnkrz_tail_T (nb rad cap : ℕ) (g : ℕ → ℤ) {T a4 a5 a6 : ℤ} {E : ℕ}
    (e2 : g (sr2lnkrmM nb + 2) = T) (e4 : g (sr2lnkrmM nb + 4) = a4)
    (e5 : g (sr2lnkrmM nb + 5) = a5) (e6 : g (sr2lnkrmM nb + 6) = a6)
    (h4 : T * a4 ≤ E) (h5 : T * a5 ≤ E) (h6 : T * a6 ≤ E) :
    sr2lkriTL 0 (sr2lnkrmTail nb (sr2lnkrmM nb) rad cap) g ≤ 440 + 90 * E := by
  have x4 : (T * a4).toNat ≤ E := by omega
  have x5 : (T * a5).toNat ≤ E := by omega
  have x6 : (T * a6).toNat ≤ E := by omega
  unfold sr2lnkrmTail
  simp only [sr2lkriTL]
  unfold sr2lkriG
  simp only [Nat.zero_add, Sr2lkriIns.T]
  sr2lnkro_ev
  simp only [e2, e4, e5, e6]
  omega

set_option maxHeartbeats 2000000 in
/-- **Time of the param machine.** -/
theorem sr2lnkrz_T {nb K rad cap B wm : ℕ} {wTC wFB wPA : ℕ → ℕ} {g0 : ℕ → ℤ}
    (H : Sr2lnkroH nb K B wm wTC wFB wPA g0) :
    sr2lkriTL 0 (sr2lnkrmL nb K rad cap wTC wFB wPA) g0 ≤
      250 * nb + 60 * (nb * B) + 510 + 90 * sr2lnkroE nb B wm := by
  have hT := H.T
  have hO := sr2lnkrv_hd nb K wTC wFB wPA g0 H.z
  have hz := H.z
  set M := sr2lnkrmM nb with hM
  have hMb : M = 7 + nb := rfl
  simp only [Sr2lnkrvZ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hz
  obtain ⟨z0, -, -, -, -⟩ := hz
  simp only [Nat.add_zero] at z0
  rw [sr2lnkrv_L_eq, sr2lkriTL_append]
  -- the tail
  have htail : sr2lkriTL 0 (sr2lnkrmTail nb (sr2lnkrmM nb) rad cap)
      (sr2lkriRun 0 (sr2lnkrvHd nb K wTC wFB wPA) g0) ≤ 440 + 90 * sr2lnkroE nb B wm := by
    obtain ⟨e2, -, e4, e5, e6, -, -, -⟩ := hO
    have w4 := H.W (w := wTC) fun j hj => (H.w j hj).1
    have w5 := H.W (w := wFB) fun j hj => (H.w j hj).2.1
    have w6 := H.W (w := wPA) fun j hj => (H.w j hj).2.2
    refine sr2lnkrz_tail_T nb rad cap _ e2 e4 e5 e6 ?_ ?_ ?_ <;> unfold sr2lnkroE <;> push_cast
    · linarith [w4.2.2.2]
    · linarith [w5.2.2.2]
    · linarith [w6.2.2.2]
  -- the head
  have hhead : sr2lkriTL 0 (sr2lnkrvHd nb K wTC wFB wPA) g0 ≤ 250 * nb + 60 * (nb * B) + 70 := by
    unfold sr2lnkrvHd
    simp only [sr2lkriTL_append, sr2lnkrm_dot_T, sr2lkriRun_append, ← hM]
    set g1 := sr2lkriRun 0 (sr2lnkrmDot M (M + 7) 4 (fun _ => 1) nb) g0 with hg1
    have g1M : g1 M = sr2lnkrvT nb g0 := by
      rw [hg1, sr2lnkrm_dot_run _ (by omega) nb (fun j hj => ⟨by omega, by omega⟩), z0]
      simp [sr2lnkrvT]
    have g1k : ∀ x, x ≠ M → x ≠ M + 7 → g1 x = g0 x := fun x h1 h2 =>
      sr2lnkrm_dot_keep h1 h2 g0
    set g2 := sr2lkriRun 0 [.cst (M + 1) K, .div (M + 2) M (M + 1)] g1 with hg2
    have g2k : ∀ x, x ≠ M + 1 → x ≠ M + 2 → g2 x = g1 x := fun x h1 h2 => by
      rw [hg2]; sr2lnkrv_ev
    have hdiv : sr2lkriTL 0 [.cst (M + 1) K, .div (M + 2) M (M + 1)] g1 ≤ 70 + 30 * (nb * B) := by
      simp only [sr2lkriTL]
      unfold sr2lkriG
      simp only [Nat.zero_add, Sr2lkriIns.T, srDivNatSteps]
      sr2lnkro_ev
      rw [g1M]
      have h1 : (sr2lnkrvT nb g0).toNat ≤ nb * B := by
        have := hT.2; omega
      have h2 := Nat.div_le_self (sr2lnkrvT nb g0).toNat (((K : ℕ) : ℤ)).toNat
      omega
    have hcd := sr2lnkrm_cd_T (O := M + 32) (A := 4) (b := M + 2) (fun j => by omega) nb
      (by omega) g2
    have hcd' : sr2lkriTL 0 (sr2lnkrmCd (M + 32) 4 (M + 2) nb) g2 ≤ nb * (75 + 30 * B) := by
      rw [hcd]
      calc ∑ j ∈ range nb, (40 + srDivNatSteps ((g2 (4 + j)).toNat + (g2 (M + 2)).toNat - 1)
            (g2 (M + 2)).toNat) ≤ ∑ _j ∈ range nb, (75 + 30 * B) := by
            refine sum_le_sum fun j hj => ?_
            have hj := mem_range.1 hj
            rw [g2k _ (by omega) (by omega), g1k _ (by omega) (by omega)]
            have hb := H.ns j hj
            have e1 : (g0 (4 + j)).toNat ≤ B := by omega
            have e2 := sr2lnkro_cd_le (g0 (4 + j)).toNat (g2 (M + 2)).toNat
            unfold srDivNatSteps
            omega
        _ = nb * (75 + 30 * B) := by simp
    have : nb * (75 + 30 * B) = 75 * nb + 30 * (nb * B) := by ring
    omega
  omega

/-! ## 2. The linear forms -/

/-- `Σ |c_r|`. -/
def sr2lnkrzSa : List ℚ → ℚ
  | [] => 0
  | c :: t => |c| + sr2lnkrzSa t

theorem sr2lnkrzSa_nonneg : ∀ c : List ℚ, 0 ≤ sr2lnkrzSa c
  | [] => le_rfl
  | c :: t => by
    have := sr2lnkrzSa_nonneg t
    simp only [sr2lnkrzSa]; positivity

theorem sr2lnkrz_qsum_abs (lf : ℕ → ℤ × ℤ) :
    ∀ (c : List ℚ) (i : ℕ), (∀ r, |((lf r).1 : ℚ) / (lf r).2| ≤ 1) →
      |sr2lvkdrQSum lf i c| ≤ sr2lnkrzSa c
  | [], i, _ => by simp [sr2lvkdrQSum, sr2lnkrzSa]
  | c :: t, i, h => by
    simp only [sr2lvkdrQSum, sr2lnkrzSa]
    have ih := sr2lnkrz_qsum_abs lf t (i + 1) h
    have e : c * (lf i).1 / (lf i).2 = c * (((lf i).1 : ℚ) / (lf i).2) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (h i)

/-- The slope of the bound on a linear form. -/
noncomputable def sr2lnkrzA (s : Sr2lvkdrLS) : ℕ := ⌈sr2lnkrzSa s.c * (s.p + s.q)⌉₊ + 1

theorem sr2lnkrz_val_le (s : Sr2lvkdrLS) (hp : 0 ≤ s.p) (hq : 0 ≤ s.q) (lf : ℕ → ℤ × ℤ)
    (hde : ∀ r, 0 < (lf r).2) (h1 : ∀ r, |((lf r).1 : ℚ) / (lf r).2| ≤ 1) (n : ℕ) :
    s.val lf n ≤ sr2lnkrzA s * (n + 1) := by
  rw [s.val_eq hp hq lf (fun r _ => hde r) n]
  set Q := sr2lvkdrQSum lf 0 s.c
  have hQ : Q ≤ sr2lnkrzSa s.c := (le_abs_self _).trans (sr2lnkrz_qsum_abs lf s.c 0 h1)
  have hSa := sr2lnkrzSa_nonneg s.c
  have hn : (0 : ℚ) ≤ n := by positivity
  have hx : Q * (s.p * n + s.q) ≤ sr2lnkrzSa s.c * (s.p + s.q) * (n + 1) := by
    have h0 : 0 ≤ s.p * n + s.q := by positivity
    calc Q * (s.p * n + s.q) ≤ sr2lnkrzSa s.c * (s.p * n + s.q) :=
          mul_le_mul_of_nonneg_right hQ h0
      _ ≤ sr2lnkrzSa s.c * (s.p + s.q) * (n + 1) := by
          have : s.p * n + s.q ≤ (s.p + s.q) * (n + 1) := by nlinarith
          nlinarith
  have hA : sr2lnkrzSa s.c * (s.p + s.q) * (n + 1) + 1 ≤ ((sr2lnkrzA s * (n + 1) : ℕ) : ℚ) := by
    unfold sr2lnkrzA
    push_cast
    have hc := Nat.le_ceil (sr2lnkrzSa s.c * (s.p + s.q))
    nlinarith
  have hpos : (0 : ℚ) ≤ sr2lnkrzSa s.c * (s.p + s.q) * (n + 1) := by positivity
  split_ifs
  · refine Nat.ceil_le.2 ?_
    linarith
  · have : (⌊Q * (s.p * n + s.q)⌋₊ : ℚ) ≤ ((sr2lnkrzA s * (n + 1) : ℕ) : ℚ) := by
      rcases le_or_gt 0 (Q * (s.p * n + s.q)) with h | h
      · exact (Nat.floor_le h).trans (by linarith)
      · rw [Nat.floor_of_nonpos h.le]; positivity
    exact_mod_cast this

/-- The time constant of a list of linear forms. -/
noncomputable def sr2lnkrzAL (ss : List Sr2lvkdrLS) : ℕ :=
  (ss.map fun s => 40 * s.c.length + 30 * sr2lnkrzA s + 150).sum

theorem sr2lnkrz_linT_le (lf : ℕ → ℤ × ℤ) (hde : ∀ r, 0 < (lf r).2)
    (h1 : ∀ r, |((lf r).1 : ℚ) / (lf r).2| ≤ 1) (n : ℕ) :
    ∀ ss : List Sr2lvkdrLS, (∀ s ∈ ss, 0 ≤ s.p ∧ 0 ≤ s.q) →
      sr2lvkdrLinT lf n ss ≤ sr2lnkrzAL ss * (n + 1)
  | [], _ => by simp [sr2lvkdrLinT, sr2lnkrzAL]
  | s :: t, h => by
    have ih := sr2lnkrz_linT_le lf hde h1 n t (fun s hs => h s (by simp [hs]))
    have hs := sr2lnkrz_val_le s (h s (by simp)).1 (h s (by simp)).2 lf hde h1 n
    simp only [sr2lvkdrLinT, sr2lnkrzAL, List.map_cons, List.sum_cons] at ih ⊢
    have : (40 * s.c.length + 30 * sr2lnkrzA s + 150 +
        (t.map fun s => 40 * s.c.length + 30 * sr2lnkrzA s + 150).sum) * (n + 1) =
        (40 * s.c.length + 150) * (n + 1) + 30 * (sr2lnkrzA s * (n + 1)) +
          (t.map fun s => 40 * s.c.length + 30 * sr2lnkrzA s + 150).sum * (n + 1) := by ring
    rw [this]
    have : 40 * s.c.length + 150 ≤ (40 * s.c.length + 150) * (n + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- The canonical λ table has ratios in `[0, 1]` (under `S.dom`). -/
theorem sr2lnkrz_lf0 {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {N : ℕ}
    {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) :
    (∀ r, 0 < (sr2lvkdqLf0 L N es r).2) ∧
      ∀ r, |((sr2lvkdqLf0 L N es r).1 : ℚ) / (sr2lvkdqLf0 L N es r).2| ≤ 1 := by
  refine ⟨fun r => ?_, fun r => ?_⟩
  · unfold sr2lvkdqLf0
    split_ifs
    · dsimp only; exact_mod_cast Rat.den_pos _
    · norm_num
  · unfold sr2lvkdqLf0
    split_ifs with h
    · simp only [Int.cast_natCast, Rat.num_div_den, sr2lvkdXs]
      obtain ⟨l0, l1⟩ := sr2lnkrx_lam_le hL hdom ⟨r, h⟩
      rw [abs_of_nonneg l0]; exact l1
    · norm_num

/-! ## 3. The param procedure -/

/-- The time constant of the nested param procedure. -/
noncomputable def sr2lnkrzC (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (nX : ℕ) (ssX : List Sr2lvkdrLS)
    (m CL : ℕ) : ℕ :=
  CL + 100 + sr2lnkrzAL (sr2lnkrbSs L nc η ssX) + m + 10 * sr2lnkrmNp L.nb nX +
    250 * L.nb + 60 * (L.nb * sr2lnkrxBc L η) +
    90 * (L.nb * ((L.nb + 1) * sr2lnkrxBc L η) * sr2lnkrxWm L nc) + 600

set_option maxHeartbeats 1000000 in
/-- **The time of the nested param procedure** is polylogarithmic. -/
theorem sr2lnkrz_T_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) {η : ℚ} (hη : 0 ≤ η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
    (hX : Sr2lnkrbXOk L.nb nX ssX) (m CL KL : ℕ) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    sr2lnkrqT L (sr2lnkrmNp L.nb nX) (sr2lnkrbSs L nc η ssX) (sr2lnkrbL L nc η) m CL KL N es ≤
      sr2lnkrzC L nc η nX ssX m CL * (Nat.log2 N + es.sum + 2) ^ (KL + 1) := by
  have hs := sr2lnkrb_shape hk hL nc hη hX
  obtain ⟨hde, h1⟩ := sr2lnkrz_lf0 hL hdom
  have hlin := sr2lnkrz_linT_le (sr2lvkdqLf0 L N es) hde h1 (Nat.log2 N) (sr2lnkrbSs L nc η ssX)
    (fun s h => ⟨hs.p s h, hs.q s h⟩)
  have hmach := sr2lnkrz_T (rad := sr2lnkrbRad L nc) (cap := sr2lnkhCap η)
    (sr2lnkrx_H hk hL nc hη hX hdom)
  unfold sr2lnkrbL
  unfold sr2lnkrqT sr2lnkrzC
  set u := Nat.log2 N + es.sum + 2 with hu
  set n := Nat.log2 N
  set Bc := sr2lnkrxBc L η
  set wm := sr2lnkrxWm L nc
  set nb := L.nb
  have hu2 : 2 ≤ u := by omega
  have hnu : n + 1 ≤ u := by omega
  have hpow : u ≤ u ^ (KL + 1) := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ (KL + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow1 : u ^ KL ≤ u ^ (KL + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1u : 1 ≤ u ^ (KL + 1) := Nat.one_le_pow _ _ (by omega)
  have hB : sr2lnkrxB Bc N = Bc * (n + 1) := rfl
  have hE : sr2lnkroE nb (sr2lnkrxB Bc N) wm = (nb * ((nb + 1) * Bc) * wm) * (n + 1) := by
    unfold sr2lnkroE; rw [hB]; ring
  rw [hE, hB] at hmach
  have hlog : srLog2Steps N ≤ 65 * (n + 1) := by unfold srLog2Steps; omega
  set A1 := sr2lnkrzAL (sr2lnkrbSs L nc η ssX)
  set A2 := nb * ((nb + 1) * Bc) * wm
  have e1 : A1 * (n + 1) ≤ A1 * u ^ (KL + 1) := Nat.mul_le_mul_left _ (hnu.trans hpow)
  have e2 : A2 * (n + 1) ≤ A2 * u ^ (KL + 1) := Nat.mul_le_mul_left _ (hnu.trans hpow)
  have e3 : nb * (Bc * (n + 1)) ≤ (nb * Bc) * u ^ (KL + 1) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_left _ (hnu.trans hpow)
  have e4 : 65 * (n + 1) ≤ 65 * u ^ (KL + 1) := Nat.mul_le_mul_left _ (hnu.trans hpow)
  have e5 : CL * u ^ KL ≤ CL * u ^ (KL + 1) := Nat.mul_le_mul_left _ hpow1
  have e6 : ∀ c : ℕ, c ≤ c * u ^ (KL + 1) := fun c => Nat.le_mul_of_pos_right _ h1u
  have e7 := e6 m; have e8 := e6 (10 * sr2lnkrmNp nb nX); have e9 := e6 (250 * nb)
  have e10 := e6 600
  linarith

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Dense visible kind RAM: tag bits from the digits (`ModSr2LayVisKindDenseRamBits`)

Prefix `sr2lvkdbt`. The digits `sr2lcDigits φ` stored at `FR` hold bit `q` of the tag word
`sr2lveWordN φ l` at `FR + l·Bt + q` (`sr2lvkdbt_bits`).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lvkdbt_word {nT Bt : ℕ} (φ : Fin (nT * Bt) → Fin 2) {l q : ℕ} (hl : l < nT)
    (hq : q < Bt) :
    sr2lveWordN φ l / 2 ^ q % 2 = (φ (finProdFinEquiv ((⟨l, hl⟩ : Fin nT), (⟨q, hq⟩ : Fin Bt)))).val := by
  unfold sr2lveWordN sr2lveWord
  rw [dif_pos hl]
  have e := congrArg (fun f => (f ⟨q, hq⟩ : Fin 2).val)
    (finFunctionFinEquiv.symm_apply_apply fun q' : Fin Bt => φ (finProdFinEquiv ((⟨l, hl⟩ : Fin nT), q')))
  exact e

theorem sr2lvkdbt_bits {nT Bt : ℕ} (φ : Fin (nT * Bt) → Fin 2) {μ : ℕ → ℤ} {FR : ℕ}
    (hD : Sr2lcDigitsAt μ FR (sr2lcDigits φ)) :
    ∀ l < nT, ∀ q < Bt, μ (FR + l * Bt + q) = ((sr2lveWordN φ l / 2 ^ q % 2 : ℕ) : ℤ) := by
  intro l hl q hq
  have hs : l * Bt + q < nT * Bt := by
    have := Nat.mul_le_mul_right Bt (show l + 1 ≤ nT by omega); rw [Nat.add_mul] at this; omega
  have h := hD (l * Bt + q) (by simp [sr2lcDigits]; exact hs)
  rw [add_assoc, h, sr2lvkdbt_word φ hl hq]
  simp only [sr2lcDigits, List.getElem_ofFn]
  congr 2
  ext
  simp [finProdFinEquiv]
  ring

end APSPResearch.Modular.SharedRows

end
end

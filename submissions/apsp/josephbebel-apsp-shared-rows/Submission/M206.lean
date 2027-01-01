module

public import Submission.M204
public import Submission.M205
public meta import Submission.M3
public import Submission.M62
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
# W21 cap final (part 1): the tree walk and the sector cover (ModSr2CapFinalWalk)

* `sr2CF_zpt_child`: a point of the cone `C` lies in `C.child i j` (if `u j ≤ u i`).
* `sr2CF_consumeAll_cover`: every pending sector is left over or lies in a consumed group.
* `sr2CF_walk`: along `walkP gs P`, every point `z = C.zpt u` (`u ≥ 0`) reaches an `ord` leaf
  (`Sr2CFOrd`) or, for every pending sector `k` of either side, a node cone `C'` containing `z`
  with a box and a group `it` satisfying `P box side it`, `it.a ≤ k < it.b` (`Sr2CFHit`).
* `sr2CF_tree_walk`: the same from `CapTreeCert` at any `z ≥ 0`, for all sectors `k < n`.
* `Sr2CFInHull st side a b ℓ`: `ℓ` lies in the hull of the real region of sectors `[a, b]`
  (dual form); `sr2CF_inHull_iv` turns it into IvBBase's `sr2IvHull (sr2IvRegion …)`.
* `sr2CF_sector_cover`: every point of the standard simplex lies in the hull of one sector
  `[k, k+1]` on one side; `sr2CF_hull_mono`: that hull lies in the hull of any group `[a, b)`
  with `a ≤ k < b`.
* `sr2CF_cover` (**the result of the walk**): at every `z ≥ 0` of a certified tree, `z` is
  ordinary, or every simplex point `ℓ` lies in `sr2IvHull (sr2IvRegion cuts (1 − 2·side) a b)` of a
  certified group `⟨a, b, u, ()⟩` of `side` at a node cone `C ∋ z` with `boxAt gs C = some box`.
-/

namespace APSPResearch
namespace Modular

open Sr2Cap

section Sr2CFWalk

/-! ## Cones -/

theorem sr2CF_zpt_child (C : Cone3) (i j : ℕ) (hi : i < 3) (hj : j < 3) (hij : i ≠ j)
    (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k) (hle : u j ≤ u i) :
    ∃ u' : ℕ → ℝ, (∀ k, 0 ≤ u' k) ∧ ∀ k, (C.child i j).zpt u' k = C.zpt u k := by
  refine ⟨fun v => if v = j then u j else if v = i then (u i - u j) / 2 else u v / 2, ?_, ?_⟩
  · intro k
    dsimp only
    split_ifs
    · exact hu _
    · linarith
    · linarith [hu k]
  · intro k
    rcases k with _ | _ | k <;>
    interval_cases i <;> interval_cases j <;>
      first
      | exact absurd rfl hij
      | (simp [Cone3.zpt, Ck.zr, Cone3.toCk, Cone3.child, Cone3.vert, Vx.get, Vx.add, Vx.dbl]
         ring)

theorem sr2CF_zpt_root (u : ℕ → ℝ) :
    Cone3.root.zpt u 0 = u 0 ∧ Cone3.root.zpt u 1 = u 1 ∧ Cone3.root.zpt u 2 = u 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Cone3.zpt, Ck.zr, Cone3.toCk, Cone3.root, Cone3.vert, Vx.get]

/-! ## Sector consumption -/

theorem sr2CF_consume_cover (todo : List ℕ) (a b u : ℕ) (t : List ℕ)
    (h : consume todo a b u = some t) : ∀ k ∈ todo, k ∈ t ∨ (a ≤ k ∧ k < b) := by
  intro k hk
  unfold consume at h
  split_ifs at h
  cases h
  by_cases hab : a ≤ k ∧ k < b
  · exact Or.inr hab
  · left
    refine List.mem_filter.mpr ⟨hk, ?_⟩
    have : ¬(a ≤ k ∧ k < b) := hab
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_contra hc
    simp only [not_or, not_not] at hc
    exact hab hc

theorem sr2CF_consumeAll_cover {α : Type} :
    ∀ (s : List (Item α)) (todo t : List ℕ), consumeAll todo s = some t →
      ∀ k ∈ todo, k ∈ t ∨ ∃ it ∈ s, it.a ≤ k ∧ k < it.b := by
  intro s
  induction s with
  | nil =>
    intro todo t h k hk
    simp only [consumeAll, Option.some.injEq] at h
    subst h; exact Or.inl hk
  | cons it rest ih =>
    intro todo t h k hk
    simp only [consumeAll] at h
    cases hc : consume todo it.a it.b it.u with
    | none => rw [hc] at h; cases h
    | some t' =>
      rw [hc] at h
      have h' : consumeAll t' rest = some t := h
      rcases sr2CF_consume_cover todo it.a it.b it.u t' hc k hk with hk' | hk'
      · rcases ih t' t h' k hk' with h2 | ⟨it2, hit2, h2⟩
        · exact Or.inl h2
        · exact Or.inr ⟨it2, List.mem_cons_of_mem _ hit2, h2⟩
      · exact Or.inr ⟨it, List.mem_cons_self .., hk'⟩

/-! ## The walk -/

/-- `z` lies in an `ord` cone of the tree. -/
def Sr2CFOrd (gs : List (ℕ × List FT)) (z₀ z₁ z₂ : ℝ) : Prop :=
  ∃ (C : Cone3) (u : ℕ → ℝ), (∀ i, 0 ≤ u i) ∧ C.zpt u 0 = z₀ ∧ C.zpt u 1 = z₁ ∧
    C.zpt u 2 = z₂ ∧ ordinaryAt gs C = true

/-- Sector `k` of `side` is handled at `z` by a group `it` with `P box side it` at a node cone
containing `z`. -/
def Sr2CFHit (gs : List (ℕ × List FT)) (P : Box → ℕ → Item Unit → Prop) (z₀ z₁ z₂ : ℝ)
    (side k : ℕ) : Prop :=
  ∃ (C : Cone3) (u : ℕ → ℝ) (box : Box) (it : Item Unit), (∀ i, 0 ≤ u i) ∧ C.zpt u 0 = z₀ ∧
    C.zpt u 1 = z₁ ∧ C.zpt u 2 = z₂ ∧ boxAt gs C = some box ∧ P box side it ∧ it.a ≤ k ∧
    k < it.b

/-- **The tree walk** (Python `verify.walk` read at one point): every point of the cone reaches
an `ord` leaf, or every pending sector on both sides is handled by a group at a node containing
the point. -/
theorem sr2CF_walk (gs : List (ℕ × List FT)) (P : Box → ℕ → Item Unit → Prop) :
    ∀ (t : Node Unit) (C : Cone3) (p0 p1 : List ℕ) (depth : ℕ), walkP gs P C t (p0, p1) depth →
      ∀ u : ℕ → ℝ, (∀ i, 0 ≤ u i) →
        Sr2CFOrd gs (C.zpt u 0) (C.zpt u 1) (C.zpt u 2) ∨
        ((∀ k ∈ p0, Sr2CFHit gs P (C.zpt u 0) (C.zpt u 1) (C.zpt u 2) 0 k) ∧
          (∀ k ∈ p1, Sr2CFHit gs P (C.zpt u 0) (C.zpt u 1) (C.zpt u 2) 1 k)) := by
  intro t
  induction t with
  | ord =>
    intro C p0 p1 depth h u hu
    simp only [walkP] at h
    exact Or.inl ⟨C, u, hu, rfl, rfl, rfl, h.2⟩
  | leaf s0 s1 =>
    intro C p0 p1 depth h u hu
    simp only [walkP] at h
    obtain ⟨-, t0, t1, h0, h1, hbox, rfl, rfl⟩ := h
    right
    constructor
    · intro k hk
      rcases sr2CF_consumeAll_cover s0 p0 [] h0 k hk with hk' | ⟨it, hit, hk2⟩
      · simp at hk'
      · obtain ⟨box, hb, hP0, -⟩ := hbox (Or.inl (List.ne_nil_of_mem hit))
        exact ⟨C, u, box, it, hu, rfl, rfl, rfl, hb, hP0 it hit, hk2⟩
    · intro k hk
      rcases sr2CF_consumeAll_cover s1 p1 [] h1 k hk with hk' | ⟨it, hit, hk2⟩
      · simp at hk'
      · obtain ⟨box, hb, -, hP1⟩ := hbox (Or.inr (List.ne_nil_of_mem hit))
        exact ⟨C, u, box, it, hu, rfl, rfl, rfl, hb, hP1 it hit, hk2⟩
  | split s0 s1 i j l r ihl ihr =>
    intro C p0 p1 depth h u hu
    simp only [walkP] at h
    obtain ⟨-, t0, t1, h0, h1, hbox, -, hi, hj, hij, hl, hr⟩ := h
    have hrec : Sr2CFOrd gs (C.zpt u 0) (C.zpt u 1) (C.zpt u 2) ∨
        ((∀ k ∈ t0, Sr2CFHit gs P (C.zpt u 0) (C.zpt u 1) (C.zpt u 2) 0 k) ∧
          (∀ k ∈ t1, Sr2CFHit gs P (C.zpt u 0) (C.zpt u 1) (C.zpt u 2) 1 k)) := by
      rcases le_total (u j) (u i) with hle | hle
      · obtain ⟨u', hu', hz⟩ := sr2CF_zpt_child C i j hi hj hij u hu hle
        have := ihl _ t0 t1 _ hl u' hu'
        simpa only [hz] using this
      · obtain ⟨u', hu', hz⟩ := sr2CF_zpt_child C j i hj hi (Ne.symm hij) u hu hle
        have := ihr _ t0 t1 _ hr u' hu'
        simpa only [hz] using this
    rcases hrec with hord | ⟨hr0, hr1⟩
    · exact Or.inl hord
    right
    constructor
    · intro k hk
      rcases sr2CF_consumeAll_cover s0 p0 t0 h0 k hk with hk' | ⟨it, hit, hk2⟩
      · exact hr0 k hk'
      · obtain ⟨box, hb, hP0, -⟩ := hbox (Or.inl (List.ne_nil_of_mem hit))
        exact ⟨C, u, box, it, hu, rfl, rfl, rfl, hb, hP0 it hit, hk2⟩
    · intro k hk
      rcases sr2CF_consumeAll_cover s1 p1 t1 h1 k hk with hk' | ⟨it, hit, hk2⟩
      · exact hr1 k hk'
      · obtain ⟨box, hb, -, hP1⟩ := hbox (Or.inr (List.ne_nil_of_mem hit))
        exact ⟨C, u, box, it, hu, rfl, rfl, rfl, hb, hP1 it hit, hk2⟩

/-- **The walk of a certified tree** at a point `z ≥ 0`: `z` is ordinary, or every sector
`k < n` (`n = cuts.length − 1`) of both sides is handled by a certified group. -/
theorem sr2CF_tree_walk {ax : Axes} {st : Settings} {s0 s1 s2 : ℤ} {gs : List (ℕ × List FT)}
    {skel : Node Unit} (hcert : CapTreeCert ax st s0 s1 s2 gs skel) (z₀ z₁ z₂ : ℝ)
    (h0 : 0 ≤ z₀) (h1 : 0 ≤ z₁) (h2 : 0 ≤ z₂) :
    Sr2CFOrd gs z₀ z₁ z₂ ∨ ∀ side < 2, ∀ k < st.cuts.length - 1,
      Sr2CFHit gs (GroupCertified st) z₀ z₁ z₂ side k := by
  obtain ⟨-, -, -, -, hw⟩ := hcert
  set u : ℕ → ℝ := fun i => if i = 0 then z₀ else if i = 1 then z₁ else z₂ with hudef
  have hu : ∀ i, 0 ≤ u i := by
    intro i; simp only [hudef]; split_ifs <;> assumption
  obtain ⟨e0, e1, e2⟩ := sr2CF_zpt_root u
  have hu0 : u 0 = z₀ := by simp [hudef]
  have hu1 : u 1 = z₁ := by simp [hudef]
  have hu2 : u 2 = z₂ := by simp [hudef]
  rcases sr2CF_walk gs _ skel Cone3.root _ _ 0 hw u hu with hord | ⟨hA, hB⟩
  · left; rwa [e0, e1, e2, hu0, hu1, hu2] at hord
  · right
    intro side hside k hk
    have hkm : k ∈ List.range (st.cuts.length - 1) := List.mem_range.mpr hk
    interval_cases side
    · have := hA k hkm; rwa [e0, e1, e2, hu0, hu1, hu2] at this
    · have := hB k hkm; rwa [e0, e1, e2, hu0, hu1, hu2] at this

/-- `n = cuts.length − 1` as a real number. -/
noncomputable def sr2CF_n (st : Settings) : ℝ := (st.cuts.length : ℝ) - 1

/-- The real cut vertex `j`: ratio `t_j = j/n`, first coordinate `cut_j/1000`. -/
noncomputable def sr2CF_vx (st : Settings) (j : ℕ) : Fin 3 → ℝ :=
  sr2V ((j : ℝ) / sr2CF_n st) ((st.cuts.getD j 0 : ℝ) / 1000)

/-- The real edge vertex `j` (first coordinate zero). -/
noncomputable def sr2CF_edge (st : Settings) (j : ℕ) : Fin 3 → ℝ :=
  sr2V ((j : ℝ) / sr2CF_n st) 0

/-- **`ℓ` lies in the hull of the sector region `[a, b]` of `side`** (W20 `region cuts sign a b`,
`sign = 1 − 2·side`: the cut vertices `a..b`, then the two edge points for `side = 0` or the axis
point `e₀` for `side = 1`), in dual form. -/
def Sr2CFInHull (st : Settings) (side a b : ℕ) (ℓ : Fin 3 → ℝ) : Prop :=
  ∀ (w : Fin 3 → ℝ) (c : ℝ), (∀ j, a ≤ j → j ≤ b → sr2Dot w (sr2CF_vx st j) ≤ c) →
    (if side = 0 then sr2Dot w (sr2CF_edge st a) ≤ c ∧ sr2Dot w (sr2CF_edge st b) ≤ c
      else sr2Dot w ![1, 0, 0] ≤ c) →
    sr2Dot w ℓ ≤ c

/-- The bridge to IvBBase's hull of `sr2IvRegion` (the form `sr2IvB_region` encloses). -/
theorem sr2CF_inHull_iv (st : Settings) {side a b : ℕ} (hside : side < 2) {ℓ : Fin 3 → ℝ}
    (h : Sr2CFInHull st side a b ℓ) :
    sr2IvHull (sr2IvRegion st.cuts (1 - 2 * (side : ℤ)) a b) ℓ := by
  intro w c hv
  apply h w c
  · intro j hj1 hj2
    apply hv
    unfold sr2IvRegion
    refine List.mem_append_left _ (List.mem_map.mpr ⟨j - a, List.mem_range.mpr (by omega), ?_⟩)
    rw [Nat.add_sub_cancel' hj1]; rfl
  · interval_cases side
    · simp only [if_true]
      have hs : (1 - 2 * ((0 : ℕ) : ℤ)) = 1 := by norm_num
      refine ⟨hv _ ?_, hv _ ?_⟩ <;> unfold sr2IvRegion <;> rw [hs, if_pos rfl] <;>
        simp [sr2CF_edge, sr2CF_n]
    · simp only [one_ne_zero, if_false]
      have hs : (1 - 2 * ((1 : ℕ) : ℤ)) ≠ 1 := by norm_num
      apply hv
      unfold sr2IvRegion
      rw [if_neg hs]
      simp

/-- The cut checks of `CapTreeCert` in real form. -/
theorem sr2CF_cuts_real {st : Settings}
    (h : (decide (2 ≤ st.cuts.length) &&
      st.cuts.all (fun x => decide (0 < x) && decide (x < 1000))) = true) :
    2 ≤ st.cuts.length ∧ ∀ j < st.cuts.length,
      0 < (st.cuts.getD j 0 : ℝ) / 1000 ∧ (st.cuts.getD j 0 : ℝ) / 1000 < 1 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, fun j hj => ?_⟩
  have hm : st.cuts.getD j 0 ∈ st.cuts := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
  have := h.2 _ hm
  have h0 : (0 : ℝ) < (st.cuts.getD j 0 : ℝ) := by exact_mod_cast this.1
  have h1 : (st.cuts.getD j 0 : ℝ) < 1000 := by exact_mod_cast this.2
  constructor
  · positivity
  · rw [div_lt_one (by norm_num)]; exact h1

/-- `sr2V t 0` is affine in `t`. -/
private theorem sr2CF_dot_edge (w : Fin 3 → ℝ) (t : ℝ) :
    sr2Dot w (sr2V t 0) = w 2 + (w 1 - w 2) * t := by
  simp [sr2Dot, sr2V]; ring

/-- **Hull monotonicity**: the hull of sector `[k, k+1]` lies in the hull of `[a, b]` when
`a ≤ k < b`. -/
theorem sr2CF_hull_mono (st : Settings) (hn : 0 < sr2CF_n st) {side a b k : ℕ} (hak : a ≤ k)
    (hkb : k < b) {ℓ : Fin 3 → ℝ} (h : Sr2CFInHull st side k (k + 1) ℓ) :
    Sr2CFInHull st side a b ℓ := by
  intro w c hv hend
  apply h w c (fun j hj1 hj2 => hv j (le_trans hak hj1) (le_trans hj2 hkb))
  split_ifs with hs
  · rw [if_pos hs] at hend
    obtain ⟨ha, hb⟩ := hend
    simp only [sr2CF_edge, sr2CF_dot_edge] at ha hb ⊢
    -- an affine function bounded at `t_a ≤ t_b` is bounded on `[t_a, t_b]`
    have key : ∀ t : ℝ, (a : ℝ) / sr2CF_n st ≤ t → t ≤ (b : ℝ) / sr2CF_n st →
        w 2 + (w 1 - w 2) * t ≤ c := by
      intro t ht1 ht2
      rcases le_total 0 (w 1 - w 2) with hd | hd
      · nlinarith
      · nlinarith
    have hk1 : (a : ℝ) / sr2CF_n st ≤ (k : ℝ) / sr2CF_n st :=
      div_le_div_of_nonneg_right (by exact_mod_cast hak) hn.le
    have hk2 : (k : ℝ) / sr2CF_n st ≤ (b : ℝ) / sr2CF_n st :=
      div_le_div_of_nonneg_right (by exact_mod_cast hkb.le) hn.le
    have hk3 : (a : ℝ) / sr2CF_n st ≤ ((k + 1 : ℕ) : ℝ) / sr2CF_n st :=
      div_le_div_of_nonneg_right (by exact_mod_cast (by omega : a ≤ k + 1)) hn.le
    have hk4 : ((k + 1 : ℕ) : ℝ) / sr2CF_n st ≤ (b : ℝ) / sr2CF_n st :=
      div_le_div_of_nonneg_right (by exact_mod_cast hkb) hn.le
    exact ⟨key _ hk1 hk2, key _ hk3 hk4⟩
  · rwa [if_neg hs] at hend

/-- `sr2V t p` with the ratio `t` of the last two coordinates of a simplex point. -/
private theorem sr2CF_simplex_V (ℓ : Fin 3 → ℝ) (h0 : ∀ i, 0 ≤ ℓ i) (h1 : ℓ 0 + ℓ 1 + ℓ 2 = 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ℓ = sr2V t (ℓ 0) := by
  by_cases hs : ℓ 1 + ℓ 2 = 0
  · have e1 : ℓ 1 = 0 := by linarith [h0 1, h0 2]
    have e2 : ℓ 2 = 0 := by linarith [h0 1, h0 2]
    have e0 : ℓ 0 = 1 := by linarith
    refine ⟨0, le_rfl, zero_le_one, ?_⟩
    funext i; fin_cases i <;> simp [sr2V, e0, e1, e2]
  · have hpos : 0 < ℓ 1 + ℓ 2 := lt_of_le_of_ne (by linarith [h0 1, h0 2]) (Ne.symm hs)
    refine ⟨ℓ 1 / (ℓ 1 + ℓ 2), div_nonneg (h0 1) hpos.le,
      (div_le_one hpos).mpr (by linarith [h0 2]), ?_⟩
    have e : 1 - ℓ 0 = ℓ 1 + ℓ 2 := by linarith
    funext i; fin_cases i <;> simp [sr2V, e] <;> field_simp <;> ring

theorem sr2CF_sector_cover (st : Settings) (hlen : 2 ≤ st.cuts.length)
    (hcut : ∀ j < st.cuts.length, 0 < (st.cuts.getD j 0 : ℝ) / 1000 ∧
      (st.cuts.getD j 0 : ℝ) / 1000 < 1)
    (ℓ : Fin 3 → ℝ) (h0 : ∀ i, 0 ≤ ℓ i) (h1 : ℓ 0 + ℓ 1 + ℓ 2 = 1) :
    ∃ k < st.cuts.length - 1, Sr2CFInHull st 0 k (k + 1) ℓ ∨ Sr2CFInHull st 1 k (k + 1) ℓ := by
  obtain ⟨t, ht0, ht1, hℓ⟩ := sr2CF_simplex_V ℓ h0 h1
  set N := st.cuts.length - 1 with hN
  have hN1 : 1 ≤ N := by omega
  have hnR : sr2CF_n st = (N : ℝ) := by
    simp only [sr2CF_n, hN]; rw [Nat.cast_sub (by omega)]; simp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set k := min (⌊t * N⌋₊) (N - 1) with hk
  have hkN : k < N := by omega
  have hk1 : (k : ℝ) / N ≤ t := by
    rw [div_le_iff₀ hNpos]
    have : (k : ℝ) ≤ ⌊t * N⌋₊ := by exact_mod_cast min_le_left _ _
    exact this.trans (Nat.floor_le (by positivity))
  have hk2 : t ≤ ((k + 1 : ℕ) : ℝ) / N := by
    rw [le_div_iff₀ hNpos]
    rcases le_total (⌊t * N⌋₊) (N - 1) with hm | hm
    · have hk' : k = ⌊t * N⌋₊ := min_eq_left hm
      rw [hk']; push_cast
      exact (Nat.lt_floor_add_one _).le
    · have hk' : k = N - 1 := min_eq_right hm
      rw [hk', Nat.sub_add_cancel hN1]
      nlinarith
  have hjk : (k : ℝ) / N < ((k + 1 : ℕ) : ℝ) / N :=
    div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k) hNpos
  have hc0 := hcut k (by omega)
  have hc1 := hcut (k + 1) (by omega)
  have hl0 : 0 ≤ ℓ 0 := h0 0
  have hl1 : ℓ 0 ≤ 1 := by linarith [h0 1, h0 2]
  refine ⟨k, hkN, ?_⟩
  rcases sr2Sector_cover hjk hc0.1.le hc0.2 hc1.1.le hc1.2 hk1 hk2 hl0 hl1 with hA | hB
  · left
    intro w c hv hend
    simp only [if_true] at hend
    rw [hℓ]
    have e1 := hv k le_rfl (by omega)
    have e2 := hv (k + 1) (by omega) le_rfl
    simp only [sr2CF_vx, sr2CF_edge, hnR] at e1 e2 hend
    exact hA w c e1 e2 hend.1 hend.2
  · right
    intro w c hv hend
    simp only [one_ne_zero, if_false] at hend
    rw [hℓ]
    have e1 := hv k le_rfl (by omega)
    have e2 := hv (k + 1) (by omega) le_rfl
    simp only [sr2CF_vx, hnR] at e1 e2
    exact hB w c e1 e2 hend

/-- One certified group at a node cone containing `z`, whose hull contains `ℓ`. -/
def Sr2CFGroupAt (gs : List (ℕ × List FT)) (st : Settings) (z₀ z₁ z₂ : ℝ) (ℓ : Fin 3 → ℝ) :
    Prop :=
  ∃ (C : Cone3) (u : ℕ → ℝ) (box : Box) (side : ℕ) (it : Item Unit), (∀ i, 0 ≤ u i) ∧
    C.zpt u 0 = z₀ ∧ C.zpt u 1 = z₁ ∧ C.zpt u 2 = z₂ ∧ boxAt gs C = some box ∧
    GroupCertified st box side it ∧ side < 2 ∧
    sr2IvHull (sr2IvRegion st.cuts (1 - 2 * (side : ℤ)) it.a it.b) ℓ

/-- **Cover of the simplex at one point** of a certified tree (items 3 of the cap work): `z` is
ordinary, or every simplex point `ℓ` lies in the hull of a certified group at a node cone
containing `z`. -/
theorem sr2CF_cover {ax : Axes} {st : Settings} {s0 s1 s2 : ℤ} {gs : List (ℕ × List FT)}
    {skel : Node Unit} (hcert : CapTreeCert ax st s0 s1 s2 gs skel) (z₀ z₁ z₂ : ℝ)
    (h0 : 0 ≤ z₀) (h1 : 0 ≤ z₁) (h2 : 0 ≤ z₂) :
    Sr2CFOrd gs z₀ z₁ z₂ ∨
    ∀ ℓ : Fin 3 → ℝ, (∀ i, 0 ≤ ℓ i) → ℓ 0 + ℓ 1 + ℓ 2 = 1 → Sr2CFGroupAt gs st z₀ z₁ z₂ ℓ := by
  have hcuts := sr2CF_cuts_real hcert.2.2.2.1
  rcases sr2CF_tree_walk hcert z₀ z₁ z₂ h0 h1 h2 with hord | hhit
  · exact Or.inl hord
  right
  intro ℓ hℓ0 hℓ1
  have hn : 0 < sr2CF_n st := by
    have : (2 : ℝ) ≤ st.cuts.length := by exact_mod_cast hcuts.1
    simp only [sr2CF_n]; linarith
  obtain ⟨k, hk, hk'⟩ := sr2CF_sector_cover st hcuts.1 hcuts.2 ℓ hℓ0 hℓ1
  rcases hk' with hA | hB
  · obtain ⟨C, u, box, it, hu, e0, e1, e2, hb, hP, ha, hb'⟩ := hhit 0 (by norm_num) k hk
    exact ⟨C, u, box, 0, it, hu, e0, e1, e2, hb, hP, by norm_num,
      sr2CF_inHull_iv st (by norm_num) (sr2CF_hull_mono st hn ha hb' hA)⟩
  · obtain ⟨C, u, box, it, hu, e0, e1, e2, hb, hP, ha, hb'⟩ := hhit 1 (by norm_num) k hk
    exact ⟨C, u, box, 1, it, hu, e0, e1, e2, hb, hP, by norm_num,
      sr2CF_inHull_iv st (by norm_num) (sr2CF_hull_mono st hn ha hb' hB)⟩

end Sr2CFWalk

end Modular
end APSPResearch

end
end

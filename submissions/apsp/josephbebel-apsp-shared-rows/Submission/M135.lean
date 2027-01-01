module

public import Submission.M127
public import Submission.M128
public import Submission.M129
public import Submission.M131
public import Submission.M132
public import Submission.M133
public import Submission.M134
public import Submission.M50
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# W16(d) nested kind RAM: the explicit test value (`ModSr2LayNestedKindRamPeA`)

Prefix `sr2lnkrea`. **`sr2lnkrea_A_eq`** rewrites the scaled test value `sr2lnkrctA` (Ct) into the
form the RAM computes:

`A = [p = pIn] Σ_{κ<nFam} Σ_{j<nI} Σ_{j'≠j} WN(p, Pc, Pc, r, mass(mk κ j)) Π_β Ei(κ, j, j', β)
   + [p = pOut] Σ_{κ} Σ_{j} Σ_{κ'≠κ} WN(p, QBF κ', Pc, r, mass(mk κ j)) Π_β Eo(κ, j, κ', β)`

where `Ei`/`Eo` read the cell table `T` (Tb) at a key built from

* `Tix κ j = tagIx (mk κ j)` (the compact tag code),
* `Af κ j β = af (mk κ j) s g c 1` (the chunk field),
* `F κ' β = Fld_rF κ' s g c 1` (the family chunk field),
* the descriptors `D` of the prefix at `bIx·nTag + Tix` and `nBlk·nTag + bIx·nFam + κ`,
* the constant tables `Oin` (Co), `Oout` and `Qt` (PeO).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section A

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) (t : ℕ)

/-- The compact tag code of `mk κ j`. -/
def sr2lnkreaTix (κ j : ℕ) : ℕ := Y.tagIx t (sr2lnktMk Y t κ j)

/-- The chunk field of `mk κ j` at block `β`. -/
def sr2lnkreaAf (κ j : ℕ) (β : ℕ × ℕ × ℕ) : ℕ := Γ.af t (sr2lnktMk Y t κ j) β.1 β.2.1 β.2.2 1

/-- The outside `QB` table. -/
def sr2lnkreaQBF (κ : ℕ) : ℕ :=
  ∑ j ∈ range (sr2lnklG ent), ∑ s ∈ range t, ∑ c ∈ range (Γ.ks j),
    (Γ.fT j + Y.bW j + sr2lnkreoQt Y j (sr2lnkreoF Y t κ s j c))

/-- The `ι` digit of tag code `x` at block `β`. -/
def sr2lnkreaI (x : ℕ) (β : ℕ × ℕ × ℕ) : ℕ := Y.bIx β.1 β.2.1 β.2.2 * Y.nTag t + x

/-- The `φ` digit of family `κ` at block `β`. -/
def sr2lnkreaP (κ : ℕ) (β : ℕ × ℕ × ℕ) : ℕ :=
  Y.nBlk t * Y.nTag t + Y.bIx β.1 β.2.1 β.2.2 * Y.nFam t + κ

/-- The inside cell entry. -/
def sr2lnkreaEi (T : List ℕ) (np K OB rad p α : ℕ) (pre : List ℕ) (κ j j' : ℕ)
    (β : ℕ × ℕ × ℕ) : ℕ :=
  T.getD (sr2lnkrtbKey np K (sr2lnklG ent) OB rad p α β.2.1 0
    (sr2lnkrcoOin (Γ := Γ) β.2.1 (sr2lnkreaAf Y t κ j β) (sr2lnkreaAf Y t κ j' β))
    (sr2lnkrcmD rad pre (sr2lnkreaI Y t (sr2lnkreaTix Y t κ j) β))
    (sr2lnkrcmD rad pre (sr2lnkreaI Y t (sr2lnkreaTix Y t κ j') β))
    (sr2lnkrcmD rad pre (sr2lnkreaP Y t κ β)) (sr2lnkrcmD rad pre (sr2lnkreaP Y t κ β))
    (decide (sr2lnkreaTix Y t κ j = sr2lnkreaTix Y t κ j')) true) 0

/-- The outside cell entry. -/
def sr2lnkreaEo (T : List ℕ) (np K OB rad p α : ℕ) (pre : List ℕ) (κ j κ' : ℕ)
    (β : ℕ × ℕ × ℕ) : ℕ :=
  T.getD (sr2lnkrtbKey np K (sr2lnklG ent) OB rad p α β.2.1 1
    (sr2lnkreoOout Y β.2.1 (sr2lnkreaAf Y t κ j β) (sr2lnkreoF Y t κ' β.1 β.2.1 β.2.2))
    (sr2lnkrcmD rad pre (sr2lnkreaI Y t (sr2lnkreaTix Y t κ j) β))
    (sr2lnkrcmD rad pre (sr2lnkreaI Y t (sr2lnkreaTix Y t κ' 0) β))
    (sr2lnkrcmD rad pre (sr2lnkreaP Y t κ β)) (sr2lnkrcmD rad pre (sr2lnkreaP Y t κ' β))
    (decide (sr2lnkreaTix Y t κ j = sr2lnkreaTix Y t κ' 0)) false) 0

/-- **The explicit test value.** -/
noncomputable def sr2lnkreaA (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (T : List ℕ) (np K OB pIn pOut rad p α : ℕ) (pre : List ℕ) : ℕ :=
  (if pIn = p then
    ∑ κ ∈ range (Y.nFam t), ∑ j ∈ range (sr2lnktNI Y t),
      ∑ j' ∈ (range (sr2lnktNI Y t)).filter (· ≠ j),
        sr2lnkrctWN S L N es p (sr2lnkbrPc Γ t) (sr2lnkbrPc Γ t) (numR / Γ.PV t + 1)
            (sr2lnkprMass Γ t inst π (sr2lnktMk Y t κ j)) *
          ((sr2lnkecBlocks Γ t).map (sr2lnkreaEi Y t T np K OB rad p α pre κ j j')).prod
  else 0) +
  (if pOut = p then
    ∑ κ ∈ range (Y.nFam t), ∑ j ∈ range (sr2lnktNI Y t),
      ∑ κ' ∈ (range (Y.nFam t)).filter (· ≠ κ),
        sr2lnkrctWN S L N es p (sr2lnkreaQBF Y t κ') (sr2lnkbrPc Γ t) (numR / Γ.PV t + 1)
            (sr2lnkprMass Γ t inst π (sr2lnktMk Y t κ j)) *
          ((sr2lnkecBlocks Γ t).map (sr2lnkreaEo Y t T np K OB rad p α pre κ j κ')).prod
  else 0)

variable {Y t}

/-- Filtering the pairs by population. -/
theorem sr2lnkrea_pop {M : Type*} [AddCommMonoid M] (pIn pOut p : ℕ) (F : Bool × ℕ × ℕ → M)
    (xs ys : List (Bool × ℕ × ℕ)) (hx : ∀ k ∈ xs, k.1 = false) (hy : ∀ k ∈ ys, k.1 = true) :
    (((xs ++ ys).filter fun k => decide (sr2lnkprPop pIn pOut k = p)).map F).sum =
      (if pIn = p then (xs.map F).sum else 0) + (if pOut = p then (ys.map F).sum else 0) := by
  rw [List.filter_append, List.map_append, List.sum_append]
  congr 1
  · split_ifs with h
    · rw [List.filter_eq_self.2 fun k hk => by simp [sr2lnkprPop, hx k hk, h]]
    · rw [List.filter_eq_nil_iff.2 fun k hk => by simp [sr2lnkprPop, hx k hk, h]]; rfl
  · split_ifs with h
    · rw [List.filter_eq_self.2 fun k hk => by simp [sr2lnkprPop, hy k hk, h]]
    · rw [List.filter_eq_nil_iff.2 fun k hk => by simp [sr2lnkprPop, hy k hk, h]]; rfl

end A


section Terms

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ} {t : ℕ}
  (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)

/-- **An inside term.** -/
theorem sr2lnkrea_term_in (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) {np K OB rad E p α : ℕ}
    {pre : List ℕ} (hv : ∀ x ∈ pre, x < rad) (hp : p < np) (hα : α < K)
    (hOB : ∀ g < sr2lnklG ent, Γ.oT g ≤ OB) {κ : ℕ} (hκ : κ < Y.nFam t) (j j' : ℕ) :
    sr2lnkrctWk Y t S L N es inst π p (false, sr2lnktMk Y t κ j, sr2lnktMk Y t κ j') *
        ((sr2lnkecBlocks Γ t).map
          (sr2lnkrctEnt Y t L rad E p α (false, sr2lnktMk Y t κ j, sr2lnktMk Y t κ j') pre)).prod =
      sr2lnkrctWN S L N es p (sr2lnkbrPc Γ t) (sr2lnkbrPc Γ t) (numR / Γ.PV t + 1)
          (sr2lnkprMass Γ t inst π (sr2lnktMk Y t κ j)) *
        ((sr2lnkecBlocks Γ t).map (sr2lnkreaEi Y t (sr2lnkrtbList Y L np K (sr2lnklG ent) OB rad E)
          np K OB rad p α pre κ j j')).prod := by
  unfold sr2lnkrctWk
  rw [sr2lnkreo_QB_in]
  congr 2
  refine List.map_congr_left fun β hβ => ?_
  obtain ⟨s, g, c⟩ := β
  obtain ⟨hs, hg, hc⟩ := (sr2lnkec_mem_blocks Γ).1 hβ
  have hO := (sr2lnkrco_O_le Y t hs hg hc (false, sr2lnktMk Y t κ j, sr2lnktMk Y t κ j')).trans
    (hOB g hg)
  obtain ⟨h, he⟩ := sr2lnkrtb_ent Y t L (E := E) hv (false, sr2lnktMk Y t κ j, sr2lnktMk Y t κ j')
    (s, g, c) hp hα hg hO
  rw [← he]
  simp only [sr2lnkreaEi, sr2lnkreaI, sr2lnkreaP, sr2lnkreaTix, sr2lnkreaAf, sr2lnkprX2,
    Bool.false_eq_true, ↓reduceIte, Sr2lnkdSplit.ιIx, Sr2lnkdSplit.φIx,
    sr2lnkretg_fam_mk hZ hκ, sr2lnkrco_O_in_tab Y t hs hg hc] at h ⊢
  simp only [decide_true, Bool.false_eq_true, ↓reduceIte, Nat.add_left_cancel_iff] at h ⊢
  exact (List.getD_eq_getElem _ _ h).symm

/-- **An outside term.** -/
theorem sr2lnkrea_term_out (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) {np K OB rad E p α : ℕ}
    {pre : List ℕ} (hv : ∀ x ∈ pre, x < rad) (hp : p < np) (hα : α < K)
    (hOB : ∀ g < sr2lnklG ent, Γ.oT g ≤ OB) {κ κ' : ℕ} (hκ : κ < Y.nFam t)
    (hκ' : κ' < Y.nFam t) (hne : κ' ≠ κ) (j : ℕ) :
    sr2lnkrctWk Y t S L N es inst π p (true, sr2lnktMk Y t κ j, κ') *
        ((sr2lnkecBlocks Γ t).map
          (sr2lnkrctEnt Y t L rad E p α (true, sr2lnktMk Y t κ j, κ') pre)).prod =
      sr2lnkrctWN S L N es p (sr2lnkreaQBF Y t κ') (sr2lnkbrPc Γ t) (numR / Γ.PV t + 1)
          (sr2lnkprMass Γ t inst π (sr2lnktMk Y t κ j)) *
        ((sr2lnkecBlocks Γ t).map (sr2lnkreaEo Y t (sr2lnkrtbList Y L np K (sr2lnklG ent) OB rad E)
          np K OB rad p α pre κ j κ')).prod := by
  unfold sr2lnkrctWk
  rw [sr2lnkreo_QB_out Y t hZ]
  congr 2
  refine List.map_congr_left fun β hβ => ?_
  obtain ⟨s, g, c⟩ := β
  obtain ⟨hs, hg, hc⟩ := (sr2lnkec_mem_blocks Γ).1 hβ
  have hO := (sr2lnkrco_O_le Y t hs hg hc (true, sr2lnktMk Y t κ j, κ')).trans (hOB g hg)
  obtain ⟨h, he⟩ := sr2lnkrtb_ent Y t L (E := E) hv (true, sr2lnktMk Y t κ j, κ')
    (s, g, c) hp hα hg hO
  rw [← he]
  have hne' : ¬ (κ = κ') := fun h => hne h.symm
  simp only [sr2lnkreaEo, sr2lnkreaI, sr2lnkreaP, sr2lnkreaTix, sr2lnkreaAf, sr2lnkprX2,
    ↓reduceIte, Sr2lnkdSplit.ιIx, Sr2lnkdSplit.φIx,
    sr2lnkretg_fam_mk hZ hκ, sr2lnkretg_fam_mk hZ hκ', sr2lnkreo_O_out Y t hZ hs hg hc] at h ⊢
  simp only [Nat.add_left_cancel_iff, hne', decide_false] at h ⊢
  exact (List.getD_eq_getElem _ _ h).symm

/-- **The explicit test value.** -/
theorem sr2lnkrea_A_eq (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) {np K OB rad E p α : ℕ}
    (pIn pOut : ℕ) {pre : List ℕ} (hv : ∀ x ∈ pre, x < rad) (hp : p < np) (hα : α < K)
    (hOB : ∀ g < sr2lnklG ent, Γ.oT g ≤ OB) :
    sr2lnkrctA Y t S L N es inst π pIn pOut rad E p α pre =
      sr2lnkreaA Y t S L N es inst π (sr2lnkrtbList Y L np K (sr2lnklG ent) OB rad E) np K OB
        pIn pOut rad p α pre := by
  unfold sr2lnkrctA sr2lnktPairs
  rw [sr2lnkrea_pop]
  rotate_left
  · intro k hk
    simp only [List.mem_flatMap, List.mem_map] at hk
    obtain ⟨_, _, _, _, rfl⟩ := hk; rfl
  · intro k hk
    simp only [List.mem_flatMap, List.mem_map] at hk
    obtain ⟨_, _, _, _, rfl⟩ := hk; rfl
  unfold sr2lnkreaA
  congr 1
  · split_ifs
    · simp only [sr2lnktYOf]
      rw [sr2lnkretg_inside Y t hZ]
      refine sum_congr rfl fun κ hκ => sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
      exact sr2lnkrea_term_in S L N es inst π hZ hv hp hα hOB (mem_range.1 hκ) j j'
    · rfl
  · split_ifs
    · simp only [sr2lnktYOf]
      rw [sr2lnkretg_outside Y t hZ]
      refine sum_congr rfl fun κ hκ => sum_congr rfl fun j _ => sum_congr rfl fun κ' hκ' => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hκ'
      exact sr2lnkrea_term_out S L N es inst π hZ hv hp hα hOB (mem_range.1 hκ) (mem_range.1 h1)
        h2 j
    · rfl

end Terms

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
# W16(d) nested kind RAM: family fields and pool tag codes as expressions (`ModSr2LayNestedKindRamPeFk`)

Prefix `sr2lnkrefk`.

* `sr2lnkrefk_F_eq`: the family chunk field `F κ β = sr2lnkreoF Y t κ s g c` is the rF digit of `κ`
  at the flat index of `(s, g, c, 1)`; rule **`Sr2lnkrexG.fk`** (a `rDigL` over the rF family).
* **`sr2lnkrefk_tagIx`** (math): the compact tag code of any word `a` re-encodes its rA digits
  (`nk = 5`) at positions `i / 2 · 5 + i % 2`:
  `tagIx a = sr2itEncS bsT (i ↦ dig bsA a (i/2·5 + i%2) % bsT[i])`.
* `sr2lnkrefk_tagIx_tag`, **`sr2lnkrefk_tag_iff`**: `tag a = mk κ j ↔ tagIx a = Tix κ j`
  (the test of the mass).
* **`Sr2lnkrexG.ptx`**: the expression `sr2lnkrefkE FT FA Λ ℓ lx` computes `tagIx x` for the
  value `x` at level `lx` (an `rEnc` over rT of `rDigL`s over the rA family `FA`, bundle
  `Sr2lnkrefkH`). One word bound `16 · sr2lnkrefkM … ≤ W`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-! ## 1. Math -/

section Math

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) (t : ℕ)

/-- The radix list of pool words (`rA`, five fields). -/
abbrev sr2lnkrefkBA : List ℕ := sr2lnklBs t (sr2lnklG ent) Γ.Kc 5 Γ.rA

/-- The family chunk field is an rF digit. -/
theorem sr2lnkrefk_F_eq (κ s g c : ℕ) :
    sr2lnkreoF Y t κ s g c =
      incSplitDigit (sr2lnkretxBF Y t) κ (sr2lnklIx (sr2lnklG ent) Γ.Kc 2 s g c 1) := rfl

theorem sr2lnkrefk_ix5 (G Kc i : ℕ) :
    sr2lnklIx G Kc 5 (i / 2 / Kc / G) (i / 2 / Kc % G) (i / 2 % Kc) (i % 2) =
      i / 2 * 5 + i % 2 := by
  unfold sr2lnklIx
  rw [Nat.div_add_mod' (i / 2 / Kc) G, Nat.div_add_mod' (i / 2) Kc]

/-- The rA radix at the field position of `i` is the rT radix at `i`. -/
theorem sr2lnkrefk_bsA_eq (t : ℕ) {i : ℕ} (hi : i < t * sr2lnklG ent * Γ.Kc * 2) :
    (sr2lnkrefkBA (Γ := Γ) t).getD (i / 2 * 5 + i % 2) 1 = (sr2lnkretxBT Y t).getD i 1 := by
  have h5 : i / 2 * 5 + i % 2 < t * sr2lnklG ent * Γ.Kc * 5 := by omega
  unfold sr2lnkrefkBA sr2lnkretxBT
  rw [sr2lnkl_bs_getD_pos _ h5, sr2lnkl_bs_getD_pos _ hi]
  have e1 : (i / 2 * 5 + i % 2) / 5 = i / 2 := by omega
  have e2 : (i / 2 * 5 + i % 2) % 5 = i % 2 := by omega
  rw [e1, e2]
  unfold Sr2lnkdSplit.rT Sr2lnklGeo.rA sr2lnklR Sr2lnklGeo.wA
  rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with h | h <;> simp [h]

/-- **The compact tag code of a word**, from its rA digits. -/
theorem sr2lnkrefk_tagIx (a : ℕ) :
    Y.tagIx t a = sr2itEncS (sr2lnkretxBT Y t) fun i =>
      incSplitDigit (sr2lnkrefkBA (Γ := Γ) t) a (i / 2 * 5 + i % 2) %
        (sr2lnkretxBT Y t).getD i 1 := by
  unfold Sr2lnkdSplit.tagIx sr2lnklEnc
  refine sr2itEncS_congr _ fun i hi => ?_
  rw [sr2lnkl_bs_len] at hi
  rw [sr2lnkl_bs_getD_pos _ hi]
  unfold Sr2lnklGeo.af sr2lnklFld
  beta_reduce
  rw [sr2lnkrefk_ix5]

/-- `tagIx` only reads the tag fields. -/
theorem sr2lnkrefk_tagIx_tag (a : ℕ) : Y.tagIx t (Γ.tag t a) = Y.tagIx t a := by
  have hrA : ∀ g c q, 0 < Γ.rA g c q := sr2lnklR_pos _ _
  unfold Sr2lnkdSplit.tagIx sr2lnklEnc
  refine sr2itEncS_congr _ fun i hi => ?_
  rw [sr2lnkl_bs_len] at hi
  obtain ⟨hs, hg, hc, hq, -⟩ := sr2lnkl_ix_surj hi
  congr 1
  unfold Sr2lnklGeo.af
  unfold Sr2lnklGeo.tag
  beta_reduce
  rw [sr2lnkl_enc_fld hrA _ hs hg hc (by omega), if_pos (by omega)]
  exact Nat.mod_eq_of_lt (sr2lnkl_fld_lt hrA hs hg hc (by omega) a)

/-- **The mass test**: a word has tag `mk κ j` iff its compact code is `Tix κ j`. -/
theorem sr2lnkrefk_tag_iff (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) (a κ j : ℕ) :
    Γ.tag t a = sr2lnktMk Y t κ j ↔ Y.tagIx t a = sr2lnkreaTix Y t κ j := by
  unfold sr2lnkreaTix
  constructor
  · intro h; rw [← sr2lnkrefk_tagIx_tag Y t a, h]
  · intro h
    refine sr2lnkzt_tagIx_inj Y t (Γ.nkt_tag_tag t a) (sr2lnkretg_tag_mk hZ κ j) ?_
    rw [sr2lnkrefk_tagIx_tag]; exact h

end Math

/-! ## 2. The rA family -/

/-- The rA radix family bundle (`nk = 5`, widths `Γ.wA`). -/
structure Sr2lnkrefkH {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (FA : Sr2lnkrexrF)
    (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) (wm : ℕ) : Prop where
  G : Λ.G = sr2lnklG ent
  nA : FA.nk = 5
  wA : ∀ g < Λ.G, ∀ q < 5, FA.w g q = Γ.wA g q
  ks : ∀ g < Λ.G, ks g = Γ.ks g
  mA : ∀ y ∈ FA.wl, y ≤ wm

theorem Sr2lnkrefkH.bsA {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {FA : Sr2lnkrexrF}
    {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ} (H : Sr2lnkrefkH Γ FA Λ ks wm) (t : ℕ) :
    FA.bs Λ t Γ.Kc ks = sr2lnkrefkBA (Γ := Γ) t := by
  rw [sr2lnkretx_fam_bs (w := Γ.wA) H.ks
    (fun g hg q hq => H.wA g hg q (by rw [← H.nA]; exact hq)), H.G, H.nA]
  rfl

/-! ## 3. The expressions -/

/-- The rA position `i / 2 · 5 + i % 2` of the rT position `i` (level `ℓ`, length `ℓ + 2`). -/
def sr2lnkrefkIx5 (ℓ : ℕ) : Sr2lnkrexE :=
  add (mul (Sr2lnkrexE.div (v ℓ) (c 2)) (c 5)) (sr2lnkrexmMd (ℓ + 2) (v ℓ) (c 2))

/-- The field value of the pool tag code: the rA digit of `x` (level `lx`) at the rA position
of the index at level `ℓ` (length `ℓ + 1`). -/
def sr2lnkrefkV (FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ℓ lx : ℕ) : Sr2lnkrexE :=
  sr2lnkrexrDigL FA Λ (ℓ + 1) (v lx) (sr2lnkrefkIx5 ℓ)

/-- **The tag code of the word at level `lx`** (environment length `ℓ`). -/
def sr2lnkrefkE (FT FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ℓ lx : ℕ) : Sr2lnkrexE :=
  sr2lnkrexeEnc FT Λ ℓ (sr2lnkrefkV FA Λ ℓ lx)

/-- The word bound of the pool tag code (`nB = t G Kc`, `X` bounds the word). -/
def sr2lnkrefkM (nB Kc G t lT lA wm PT PA X : ℕ) : ℕ :=
  sr2lnkrexrB (nB * 5) Kc G 5 (lT + lA) wm + nB * 5 + nB + t * G + t + PT + PA + X + 40

/-- The time of the pool tag code. -/
def sr2lnkrefkT (nB lT lA wm PA X : ℕ) : ℕ :=
  sr2lnkren0TE (nB * 2) lT wm (415 + 60 * (nB * 2) + sr2lnkrexeTDL X PA (nB * 5) lA wm)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem ix5 {env : List ℕ} {ℓ i : ℕ} (hℓ : env.length = ℓ + 2) (vi : env.getD ℓ 0 = i)
    (hW : ((5 * i + 40 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrefkIx5 ℓ) env (i / 2 * 5 + i % 2) (400 + 60 * i) := by
  have hWn : ∀ a : ℕ, a ≤ 5 * i + 40 → (a : ℤ) ≤ W := fun a ha =>
    le_trans (by exact_mod_cast ha) hW
  have gi : Sr2lnkrexG W S PB D ν (.v ℓ) env i 15 := vat (by omega) vi (hWn i (by omega))
  have g2 : Sr2lnkrexG W S PB D ν (.c 2) env 2 10 := c (hWn 2 (by omega))
  have g5 : Sr2lnkrexG W S PB D ν (.c 5) env 5 10 := c (hWn 5 (by omega))
  have g2' : Sr2lnkrexG W S PB D ν (.c 2) (env ++ [i]) 2 10 := c (hWn 2 (by omega))
  have hd := div gi g2 (by norm_num) (hWn _ (by omega))
  have hm := mul hd g5 (hWn _ (by have := Nat.div_le_self i 2; omega))
  have hmd := md hℓ gi g2' (by norm_num) (hWn _ (by omega))
  have ha := add hm hmd (hWn _ (by have := Nat.div_le_self i 2; omega))
  refine ha.mono ?_
  have d1 := sr2lnkrexr_divs i 2
  omega

/-- **The family chunk field** `F κ β` (index expression `ie` evaluated after `κ`). -/
theorem fk {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
    (HF : Sr2lnkretxH Y FT FF FI Λ ks wm) {env : List ℕ}
    {P t : ℕ} (H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks) {ℓ lκ : ℕ}
    (hℓ : env.length = ℓ) {κ X i ti : ℕ} {ie : Sr2lnkrexE} (hκ : lκ < ℓ)
    (vκ : env.getD lκ 0 = κ) (hie : Sr2lnkrexG W S PB D ν ie (env ++ [κ]) i ti)
    (hi : i < t * Λ.G * Γ.Kc * 2) (hκX : κ ≤ X)
    (hW : ((16 * sr2lnkretxM (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G t FT.wl.length FF.wl.length
      FI.wl.length wm (sr2lnkretxBT Y t).prod (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X :
        ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrexrDigL FF Λ ℓ (.v lκ) ie) env
      (incSplitDigit (sr2lnkretxBF Y t) κ i)
      (15 + ti + sr2lnkrexeTDL X (sr2lnkretxBF Y t).prod (t * Λ.G * Γ.Kc * 2) FF.wl.length
        wm) := by
  have eF := HF.bsF t
  obtain ⟨nkF, wlF⟩ := FF
  obtain rfl : nkF = 2 := HF.nF
  dsimp only at hW eF ⊢
  have hWn : ∀ a : ℕ, a ≤ 16 * sr2lnkretxM (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G t FT.wl.length
      wlF.length FI.wl.length wm (sr2lnkretxBT Y t).prod (sr2lnkretxBF Y t).prod
        (sr2lnkretxBI Y t).prod X → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hW
  have hPF : (sr2lnkretxBF Y t).prod ≤
      ((sr2lnkretxBF Y t).prod + 1) * ((sr2lnkretxBI Y t).prod + 1) :=
    le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have gκ : Sr2lnkrexG W S PB D ν (.v lκ) env κ 15 :=
    vat (by omega) vκ (hWn κ (by unfold sr2lnkretxM; omega))
  have d := rDigL (F := ⟨2, wlF⟩) (X := X) H hℓ gκ hie hκX hi HF.mF (hWn _ (by
    dsimp only; rw [eF]; unfold sr2lnkretxM sr2lnkrexrB; omega))
  dsimp only at d
  rw [eF] at d
  exact d

set_option maxHeartbeats 4000000 in
/-- **The tag code of a word** at level `lx`. -/
theorem ptx {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
    {FT FF FI FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
    (HF : Sr2lnkretxH Y FT FF FI Λ ks wm) (HA : Sr2lnkrefkH Γ FA Λ ks wm) {env : List ℕ}
    {P t : ℕ} (H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks) {ℓ lx : ℕ}
    (hℓ : env.length = ℓ) {x X : ℕ} (hx : lx < ℓ) (vx : env.getD lx 0 = x) (hxX : x ≤ X)
    (hW : ((16 * sr2lnkrefkM (t * Λ.G * Γ.Kc) Γ.Kc Λ.G t FT.wl.length FA.wl.length wm
      (sr2lnkretxBT Y t).prod (sr2lnkrefkBA (Γ := Γ) t).prod X : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrefkE FT FA Λ ℓ lx) env (Y.tagIx t x)
      (sr2lnkrefkT (t * Λ.G * Γ.Kc) FT.wl.length FA.wl.length wm
        (sr2lnkrefkBA (Γ := Γ) t).prod X) := by
  subst hℓ
  have eT := HF.bsT t
  have eA := HA.bsA t
  obtain ⟨nkT, wlT⟩ := FT
  obtain ⟨nkA, wlA⟩ := FA
  obtain rfl : nkT = 2 := HF.nT
  obtain rfl : nkA = 5 := HA.nA
  dsimp only at hW eT eA ⊢
  have hWn : ∀ a : ℕ, a ≤ 16 * sr2lnkrefkM (t * Λ.G * Γ.Kc) Γ.Kc Λ.G t wlT.length wlA.length wm
      (sr2lnkretxBT Y t).prod (sr2lnkrefkBA (Γ := Γ) t).prod X → (a : ℤ) ≤ W :=
    fun a ha => le_trans (by exact_mod_cast ha) hW
  have oneA := sr2lnkrexe_bs_one (F := ⟨5, wlA⟩) (Λ := Λ) t Γ.Kc ks
  rw [eA] at oneA
  have hv : ∀ i < t * Λ.G * Γ.Kc * 2,
      Sr2lnkrexG W S PB D ν (sr2lnkrefkV ⟨5, wlA⟩ Λ env.length lx) (env ++ [i])
        (incSplitDigit (sr2lnkrefkBA (Γ := Γ) t) x (i / 2 * 5 + i % 2))
        (415 + 60 * (t * Λ.G * Γ.Kc * 2) +
          sr2lnkrexeTDL X (sr2lnkrefkBA (Γ := Γ) t).prod (t * Λ.G * Γ.Kc * 5) wlA.length wm) := by
    intro i hi
    have Hi := H.app [i]
    have gx : Sr2lnkrexG W S PB D ν (.v lx) (env ++ [i]) x 15 :=
      vat (by simp; omega) (by rw [sr2lnkrexm_getD_left _ hx, vx])
        (hWn x (by unfold sr2lnkrefkM; omega))
    have g5 := ix5 (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (ℓ := env.length)
      (env := env ++ [i] ++ [x]) (i := i) (by simp)
      (by rw [sr2lnkrexm_getD_left _ (by simp), sr2lnkrexr_getD_last _ _ _ rfl])
      (hWn _ (by unfold sr2lnkrefkM; omega))
    have h5 : i / 2 * 5 + i % 2 < t * Λ.G * Γ.Kc * 5 := by omega
    have d := rDigL (F := ⟨5, wlA⟩) (X := X) (ℓ := env.length + 1) Hi (by simp) gx g5 hxX h5 HA.mA (hWn _ (by
      dsimp only; rw [eA]; unfold sr2lnkrefkM sr2lnkrexrB; omega))
    dsimp only at d
    rw [eA] at d
    refine d.mono ?_
    omega
  have hvV : ∀ i < t * Λ.G * Γ.Kc * 2,
      incSplitDigit (sr2lnkrefkBA (Γ := Γ) t) x (i / 2 * 5 + i % 2) ≤
        (sr2lnkrefkBA (Γ := Γ) t).prod := fun i _ => sr2lnkretx_dig_le oneA x _
  have hlt : ∀ i < t * Λ.G * Γ.Kc * 2,
      incSplitDigit (sr2lnkrefkBA (Γ := Γ) t) x (i / 2 * 5 + i % 2) <
        (sr2lnkretxBT Y t).getD i 1 := fun i hi => by
    have hi' : i < t * sr2lnklG ent * Γ.Kc * 2 := by rw [← HF.G]; exact hi
    rw [← sr2lnkrefk_bsA_eq Y t hi']
    exact sr2lnkretx_dig_lt oneA x _
  have hE := rEnc0 (F := ⟨2, wlT⟩) (Λ := Λ) H rfl hv hvV (by dsimp only; rw [eT]; exact hlt)
    HF.mT (hWn _ (by
    dsimp only; rw [eT]; unfold sr2lnkrefkM sr2lnkrexrB; omega))
  dsimp only at hE
  rw [eT] at hE
  rw [sr2lnkrefk_tagIx Y t x]
  exact hE

end Sr2lnkrexG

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
# Nested kind RAM, wEdges package: the program constants (`ModSr2LayNestedKindRamEdDn1b`)

Prefix `sr2lnkre`. Part Dn1 (constants). The expressions of the receiver read the radix families, the
widths and the TE tables as *program constants*, functions of `(L, nc, om)` only (no `η, N, es`):
* `sr2lnkreFV FA FT FF`: the radix families (`nk = 2, 5, 2, 2`) with width tables `wl[g nk + q]`
  (V: `fT, oT`; A: `tg, ch, fS, oS, us`; T: `tg, ch`; F: `tg - hi, ch - yi`);
* `sr2lnkreHY`: shift table `HY[2g + q] = hi g / yi g`; `sr2lnkreWF`, `sr2lnkreWO`: `fT g`, `oT g`;
* `sr2lnkreΛ`: radix layout (`G = L.nb`, `kOff = mo + 32`, levels `7, 8, 9`), `mo = sr2lnkrmM L.nb`;
* `sr2lnkreWm`: a bound of every width;
* the relations to the geometry `Γ = sr2lnksGeo …` of every instance: `_FV_w`, `_FA_w`, `_FT_w`, `_FF_w`,
  `_WF`, `_WO`, `_HY` (they hold for all `η N es`).
-/

namespace APSPResearch.Modular.SharedRows

section Consts

variable (L : Sr2LaySpec) (nc : ℕ)

/-- `hi g = h − yi`. -/
def sr2lnkreHi (g : ℕ) : ℕ := (sr2lnksPos L nc g).h - (sr2lnksPos L nc g).yi
/-- `yi g`. -/
def sr2lnkreYi (g : ℕ) : ℕ := (sr2lnksPos L nc g).yi

/-- The V family (`nk = 2`): `fT, oT`. -/
def sr2lnkreFV : Sr2lnkrexrF where
  nk := 2
  wl := (List.range (2 * L.nb)).map fun i => if i % 2 = 0 then sr2lnksFT L nc (i / 2) else sr2lnksOT L nc (i / 2)

/-- The A family (`nk = 5`): `tg, ch, fS, oS, us`. -/
def sr2lnkreFA : Sr2lnkrexrF where
  nk := 5
  wl := (List.range (5 * L.nb)).map fun i =>
    if i % 5 = 0 then sr2lnksTG L nc (i / 5) else if i % 5 = 1 then sr2lnksCH L nc (i / 5)
    else if i % 5 = 2 then sr2lnksFS L nc (i / 5) else if i % 5 = 3 then sr2lnksOS L nc (i / 5)
    else sr2lnksUS L nc (i / 5)

/-- The tag family `rT` (`nk = 2`): `tg, ch`. -/
def sr2lnkreFT : Sr2lnkrexrF where
  nk := 2
  wl := (List.range (2 * L.nb)).map fun i => if i % 2 = 0 then sr2lnksTG L nc (i / 2) else sr2lnksCH L nc (i / 2)

/-- The family code `rF` (`nk = 2`): `tg − hi, ch − yi`. -/
def sr2lnkreFF : Sr2lnkrexrF where
  nk := 2
  wl := (List.range (2 * L.nb)).map fun i =>
    if i % 2 = 0 then sr2lnksTG L nc (i / 2) - sr2lnkreHi L nc (i / 2)
    else sr2lnksCH L nc (i / 2) - sr2lnkreYi L nc (i / 2)

/-- The shift table `HY[2 g + q]`. -/
def sr2lnkreHY : List ℕ :=
  (List.range (2 * L.nb)).map fun i => if i % 2 = 0 then sr2lnkreHi L nc (i / 2) else sr2lnkreYi L nc (i / 2)

/-- The fixed widths `fT g`. -/
def sr2lnkreWF : List ℕ := (List.range L.nb).map (sr2lnksFT L nc)
/-- The omitted widths `oT g`. -/
def sr2lnkreWO : List ℕ := (List.range L.nb).map (sr2lnksOT L nc)

/-- The radix layout. -/
def sr2lnkreΛ : Sr2lnkrexrL where
  G := L.nb
  kOff := sr2lnkrmM L.nb + 32
  lP := 7
  lt := 8
  lK := 9

/-- A bound of every width. -/
def sr2lnkreWm : ℕ :=
  ∑ g ∈ Finset.range L.nb, (sr2lnksFT L nc g + sr2lnksFS L nc g + sr2lnksOT L nc g + sr2lnksOS L nc g +
    sr2lnksTG L nc g + sr2lnksCH L nc g + sr2lnksUS L nc g + sr2lnkreHi L nc g + sr2lnkreYi L nc g)

theorem sr2lnkreΛ_G : (sr2lnkreΛ L).G = L.nb := rfl

theorem sr2lnkre_w_le {g : ℕ} (hg : g < L.nb) {x : ℕ}
    (hx : x = sr2lnksFT L nc g ∨ x = sr2lnksFS L nc g ∨ x = sr2lnksOT L nc g ∨
      x = sr2lnksOS L nc g ∨ x = sr2lnksTG L nc g ∨ x = sr2lnksCH L nc g ∨ x = sr2lnksUS L nc g) :
    x ≤ sr2lnkreWm L nc := by
  have h := Finset.single_le_sum (f := fun g => sr2lnksFT L nc g + sr2lnksFS L nc g +
    sr2lnksOT L nc g + sr2lnksOS L nc g + sr2lnksTG L nc g + sr2lnksCH L nc g + sr2lnksUS L nc g +
    sr2lnkreHi L nc g + sr2lnkreYi L nc g)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hg)
  unfold sr2lnkreWm
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem sr2lnkre_hy_le {g : ℕ} (hg : g < L.nb) :
    sr2lnkreHi L nc g ≤ sr2lnkreWm L nc ∧ sr2lnkreYi L nc g ≤ sr2lnkreWm L nc := by
  have h := Finset.single_le_sum (f := fun g => sr2lnksFT L nc g + sr2lnksFS L nc g +
    sr2lnksOT L nc g + sr2lnksOS L nc g + sr2lnksTG L nc g + sr2lnksCH L nc g + sr2lnksUS L nc g +
    sr2lnkreHi L nc g + sr2lnkreYi L nc g)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hg)
  unfold sr2lnkreWm
  constructor <;> omega

/-- Reading a mapped range. -/
theorem sr2lnkre_getD_map {n i : ℕ} (hi : i < n) (f : ℕ → ℕ) :
    ((List.range n).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem sr2lnkre_idx2 {g q : ℕ} (hq : q < 2) : (g * 2 + q) % 2 = q ∧ (g * 2 + q) / 2 = g := by
  omega

theorem sr2lnkre_idx5 {g q : ℕ} (hq : q < 5) : (g * 5 + q) % 5 = q ∧ (g * 5 + q) / 5 = g := by
  omega

theorem sr2lnkreFV_w {g q : ℕ} (hg : g < L.nb) (hq : q < 2) :
    (sr2lnkreFV L nc).w g q = if q = 0 then sr2lnksFT L nc g else sr2lnksOT L nc g := by
  unfold Sr2lnkrexrF.w sr2lnkreFV
  dsimp only
  rw [sr2lnkre_getD_map (by omega)]
  obtain ⟨h1, h2⟩ := sr2lnkre_idx2 (g := g) hq
  simp only [h1, h2]

theorem sr2lnkreFT_w {g q : ℕ} (hg : g < L.nb) (hq : q < 2) :
    (sr2lnkreFT L nc).w g q = if q = 0 then sr2lnksTG L nc g else sr2lnksCH L nc g := by
  unfold Sr2lnkrexrF.w sr2lnkreFT
  dsimp only
  rw [sr2lnkre_getD_map (by omega)]
  obtain ⟨h1, h2⟩ := sr2lnkre_idx2 (g := g) hq
  simp only [h1, h2]

theorem sr2lnkreFF_w {g q : ℕ} (hg : g < L.nb) (hq : q < 2) :
    (sr2lnkreFF L nc).w g q =
      if q = 0 then sr2lnksTG L nc g - sr2lnkreHi L nc g else sr2lnksCH L nc g - sr2lnkreYi L nc g := by
  unfold Sr2lnkrexrF.w sr2lnkreFF
  dsimp only
  rw [sr2lnkre_getD_map (by omega)]
  obtain ⟨h1, h2⟩ := sr2lnkre_idx2 (g := g) hq
  simp only [h1, h2]

theorem sr2lnkreFA_w {g q : ℕ} (hg : g < L.nb) (hq : q < 5) :
    (sr2lnkreFA L nc).w g q =
      if q = 0 then sr2lnksTG L nc g else if q = 1 then sr2lnksCH L nc g
      else if q = 2 then sr2lnksFS L nc g else if q = 3 then sr2lnksOS L nc g
      else sr2lnksUS L nc g := by
  unfold Sr2lnkrexrF.w sr2lnkreFA
  dsimp only
  rw [sr2lnkre_getD_map (by omega)]
  obtain ⟨h1, h2⟩ := sr2lnkre_idx5 (g := g) hq
  simp only [h1, h2]

theorem sr2lnkreWF_get {g : ℕ} (hg : g < L.nb) : (sr2lnkreWF L nc).getD g 0 = sr2lnksFT L nc g := by
  unfold sr2lnkreWF; exact sr2lnkre_getD_map hg _

theorem sr2lnkreWO_get {g : ℕ} (hg : g < L.nb) : (sr2lnkreWO L nc).getD g 0 = sr2lnksOT L nc g := by
  unfold sr2lnkreWO; exact sr2lnkre_getD_map hg _

theorem sr2lnkreHY_get {g q : ℕ} (hg : g < L.nb) (hq : q < 2) :
    (sr2lnkreHY L nc).getD (g * 2 + q) 0 =
      if q = 0 then sr2lnkreHi L nc g else sr2lnkreYi L nc g := by
  unfold sr2lnkreHY
  rw [sr2lnkre_getD_map (by omega)]
  obtain ⟨h1, h2⟩ := sr2lnkre_idx2 (g := g) hq
  simp only [h1, h2]

end Consts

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
# Nested kind RAM, wTups front end: fills with the full frame (`ModSr2LayNestedKindRamTuXz`)

Prefix `sr2lnkrtTuXz`. Generic.

The fills of ModSr2LayNestedKindRamTuXf/Xp keep only the memory below the expression block `PB`.
The radix rules of the nested expressions (`Sr2lnkrexrH.kB`) read a param block **above** the
block (`PB + D ≤ P`). Here the same loop `sr2lake3FillBody q` keeps every cell outside the block
`[PB, PB + D)` and the table (frame predicate `sr2lnkrtTuXzO PB D`):

* **`sr2lnkrtTuXz_loop`**: the call-fill loop with an arbitrary kept-cell predicate `O`;
* **`sr2lnkrtTuXz_meets`**: the expression fill (`sr2lnkrexBody 3 1 …`, env `[H, PB, i]`);
* **`sr2lnkrtTuXz_xp`**: the prefix-sum fill (`sr2lnkrtTuXpE`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The cells outside the expression block `[PB, PB + D)`. -/
def sr2lnkrtTuXzO (PB D : ℕ) (x : ℕ) : Prop := x < PB ∨ PB + D ≤ x

set_option maxHeartbeats 1000000 in
/-- **The call-fill loop with a kept-cell predicate `O`.** -/
theorem sr2lnkrtTuXz_loop {lim : Limits} {P : Program} {p d q : ℕ} (O : ℕ → Prop)
    (hp : P[p]? = some (sr2lake3FillBody q)) {μ : ℕ → ℤ} {A n H PB tq : ℕ} (val : ℕ → ℤ)
    (hAO : ∀ i < n, O (A + i)) (hAS : A + n ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hq : ∀ i < n, ∀ μc : ℕ → ℤ, (∀ i' < i, μc (A + i') = val i') →
      (∀ x, O x → (x < A ∨ A + i ≤ x) → μc x = μ x) →
      Meets lim P q (d + 1) [(H : ℤ), (PB : ℤ), (i : ℤ)] μc tq
        fun r μ'' => r = val i ∧ ∀ x, O x → μ'' x = μc x) :
    Meets lim P p d [(A : ℤ), (n : ℤ), (H : ℤ), (PB : ℤ)] μ (sr2lake3FillT n tq) fun r μ' =>
      r = 0 ∧ (∀ i < n, μ' (A + i) = val i) ∧
        ∀ x, O x → (x < A ∨ A + n ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  set L : List ℤ := [(A : ℤ), (n : ℤ), (H : ℤ), (PB : ℤ)] with hL
  let I : ℕ → State → Prop := fun i σ => (∀ t < 4, σ.loc t = L.getD t 0) ∧
    (∀ i' < i, σ.mem (A + i') = val i') ∧ (∀ x, O x → (x < A ∨ A + i ≤ x) → σ.mem x = μ x)
  refine Ends.next (n * (tq + 29) + 6)
    (Ends.forVar I n (fun _ => tq + 21) ?start ?round ?done ?bound hnw ?time) (by
      unfold sr2lake3FillT; nlinarith)
  case time =>
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    nlinarith
  case start =>
    refine ⟨fun t ht => ?_, fun i' hi' => absurd hi' (by omega), fun x _ _ => rfl⟩
    simp only [Function.update_apply]
    rw [if_neg (by omega)]; rfl
  case bound =>
    rintro j σ - - ⟨hl, -, -⟩
    have h1 := hl 1 (by norm_num)
    exact ⟨trivial, by simpa [Expr.val, hL] using h1⟩
  case done =>
    rintro σ - ⟨-, hw, hfr⟩
    obtain ⟨loc, μc⟩ := σ
    exact Ends.setLast ⟨by simp [Expr.val], hw, hfr⟩ (by simp [Expr.Safe]; omega)
      (by unfold sr2lake3FillT; simp [Expr.cost]; have : n * (tq + 30) = n * (tq + 29) + n := by ring
          omega)
  case round =>
    rintro j σ hj h4 ⟨hl, hw, hfr⟩
    obtain ⟨loc, μc⟩ := σ
    simp only at h4 hl hw hfr
    have h0 : loc 0 = A := by simpa [hL] using hl 0 (by norm_num)
    have h2 : loc 2 = H := by simpa [hL] using hl 2 (by norm_num)
    have h3 : loc 3 = PB := by simpa [hL] using hl 3 (by norm_num)
    refine Ends.callThen (hq j hj μc hw hfr) (fun r μ'' ⟨hr, hkeep⟩ => ?_)
      ⟨by simp, by simp [Expr.val, h2, h3, h4]⟩ hd (by simp [Expr.cost]; omega)
    subst hr
    have hAj : A + j < lim.space := by omega
    refine Ends.storeLast ?_ ⟨⟨trivial, trivial, ?_⟩, trivial, ?_⟩ (by simp [Expr.cost]; omega)
    · have ea : ((v 0 +' v 4).val ⟨Function.update loc 5 (val j), μ''⟩).toNat = A + j := by
        simp only [Expr.val, Op.eval, Function.update_apply]
        simp [h0, h4]
      have ee : (v 5).val ⟨Function.update loc 5 (val j), μ''⟩ = val j := by simp [Expr.val]
      rw [ea, ee]
      refine ⟨by simp [Function.update_apply, h4], fun t ht => ?_, fun i' hi' => ?_,
        fun x hx hx' => ?_⟩
      · simp only [Function.update_apply]
        rw [if_neg (by omega), if_neg (by omega)]; exact hl t ht
      · simp only [Function.update_apply]
        by_cases h : i' = j
        · subst h; simp
        · rw [if_neg (by omega), hkeep _ (hAO i' (by omega))]; exact hw i' (by omega)
      · simp only [Function.update_apply]
        rw [if_neg (by omega), hkeep x hx]; exact hfr x hx (by omega)
    · simp only [Expr.val, Op.eval, Function.update_apply, abs_le]
      simp [h0, h4]; constructor <;> push_cast <;> omega
    · simp only [Limits.Addr, Expr.val, Op.eval, Function.update_apply]
      simp [h0, h4]; constructor <;> push_cast <;> omega

set_option maxHeartbeats 1000000 in
/-- **The expression fill with the full frame.** The table `[A, A + n)` lies outside the block;
the expression may read any cell outside the block. -/
theorem sr2lnkrtTuXz_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog D : ℕ}
    {e : Sr2lnkrexE} (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog e))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A n H PB tq : ℕ} (val : ℕ → ℕ)
    (hAO : A + n ≤ PB ∨ PB + D ≤ A) (hAS : A + n ≤ lim.space) (hD : 3 + sr2lnkrexDep e ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hG : ∀ i < n, ∀ ν : ℕ → ℤ, (∀ i' < i, ν (A + i') = val i') →
      (∀ x, sr2lnkrtTuXzO PB D x → (x < A ∨ A + i ≤ x) → ν x = μ x) →
      Sr2lnkrexG lim.word lim.space PB D ν e [H, PB, i] (val i) tq) :
    Meets lim P p d [(A : ℤ), (n : ℤ), (H : ℤ), (PB : ℤ)] μ (sr2lnkrtTuXfT n tq) fun r μ' =>
      r = 0 ∧ (∀ i < n, μ' (A + i) = val i) ∧
        ∀ x, sr2lnkrtTuXzO PB D x → (x < A ∨ A + n ≤ x) → μ' x = μ x := by
  have hfill := sr2lnkrtTuXz_loop (lim := lim) (P := P) (p := p) (d := d) (q := q) (μ := μ)
    (A := A) (n := n) (H := H) (PB := PB) (tq := 10 * 3 + tq + 10) (sr2lnkrtTuXzO PB D) hp
    (fun i => (val i : ℤ)) (fun i hi => by unfold sr2lnkrtTuXzO; omega) hAS hsw
    (by omega) ?_
  · exact hfill.mono le_rfl fun r μ' ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩
  intro i hi μc hw hfr
  set args : List ℤ := [(H : ℤ), (PB : ℤ), (i : ℤ)] with hargs
  have hin : ∀ x, sr2lnkrtTuXzO PB D x → sr2lnkrtEdIn PB args μc x = μc x := by
    intro x hx
    have hl : args.length = 3 := by simp [hargs]
    apply sr2lnkrtEd_in_out
    unfold sr2lnkrtTuXzO at hx
    omega
  have hGi := hG i hi (sr2lnkrtEdIn PB args μc)
    (fun i' hi' => by
      rw [hin _ (by unfold sr2lnkrtTuXzO; omega)]; exact hw i' hi')
    (fun x hx hx' => by rw [hin x hx]; exact hfr x hx hx')
  have henv : args.map Int.toNat = [H, PB, i] := by simp [hargs]
  have hcall := sr2lnkrtEdRx_meetsZ (lim := lim) (P := P) (dp := d + 1) (p := q) (na := 3)
    (pb := 1) (PB := PB) (D := D) (e := e) (args := args) (μ := μc) hq hdiv hpow hlog
    (by simp [hargs]) (by norm_num) (by simp [hargs]) hD hsp hsw hd
    (by
      intro a ha
      simp only [hargs, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> positivity)
    (by rw [henv]; exact hGi.2.1)
  rw [henv, hGi.1] at hcall
  exact hcall.mono (by have := hGi.2.2; omega) fun r μ'' ⟨h1, h2⟩ => ⟨h1, fun x hx => h2 x hx⟩

/-- **The prefix-sum fill with the full frame**: `A[i] = Σ_{j<i} x j · y j` for `i < n`. -/
theorem sr2lnkrtTuXz_xp {lim : Limits} {P : Program} {p d q iDiv iPow iLog D : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuXpE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A n H X Y PB : ℕ} {x y : ℕ → ℕ}
    (hAP : A + n ≤ PB) (hD : 3 + sr2lnkrexDep sr2lnkrtTuXpE ≤ D) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hH : H + 2 < PB) (hHA : H + 2 < A ∨ A + n ≤ H)
    (hhd : μ H = A ∧ μ (H + 1) = X ∧ μ (H + 2) = Y)
    (hX : X + n ≤ A ∨ A + n ≤ X) (hY : Y + n ≤ A ∨ A + n ≤ Y) (hXP : X + n ≤ PB)
    (hYP : Y + n ≤ PB)
    (hx : ∀ j, j + 1 < n → μ (X + j) = x j ∧ (x j : ℤ) ≤ lim.word)
    (hy : ∀ j, j + 1 < n → μ (Y + j) = y j ∧ (y j : ℤ) ≤ lim.word)
    (hb : (sr2lnkrtTuXpV x y n : ℤ) ≤ lim.word) :
    Meets lim P p d [(A : ℤ), (n : ℤ), (H : ℤ), (PB : ℤ)] μ (sr2lnkrtTuXfT n 500) fun r μ' =>
      r = 0 ∧ (∀ i < n, μ' (A + i) = sr2lnkrtTuXpV x y i) ∧
        ∀ x', sr2lnkrtTuXzO PB D x' → (x' < A ∨ A + n ≤ x') → μ' x' = μ x' := by
  have hPW : (PB : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show PB ≤ lim.space by omega)) hsw
  have o : ∀ z, z < PB → sr2lnkrtTuXzO PB D z := fun z hz => Or.inl hz
  refine sr2lnkrtTuXz_meets hp hq hdiv hpow hlog (sr2lnkrtTuXpV x y) (Or.inl hAP) (by omega) hD
    hsp hsw hd ?_
  intro i hi ν hw hfr
  have hb' : ∀ i ≤ n, (sr2lnkrtTuXpV x y i : ℤ) ≤ lim.word := fun i hi =>
    le_trans (by exact_mod_cast sr2lnkrtTuXp_mono x y hi) hb
  refine sr2lnkrtTuXp_G (A := A) (X := X) (Y := Y) (by omega) hPW hH
    (le_trans (by exact_mod_cast (show i ≤ PB by omega)) hPW) ?_ ?_ ?_ ?_
  · refine ⟨?_, ?_, ?_⟩
    · rw [hfr H (o _ (by omega)) (by omega)]; exact hhd.1
    · rw [hfr (H + 1) (o _ (by omega)) (by omega)]; exact hhd.2.1
    · rw [hfr (H + 2) (o _ (by omega)) (by omega)]; exact hhd.2.2
  · intro _; omega
  · intro hi0
    refine ⟨hw (i - 1) (by omega), ?_, ?_⟩
    · rw [hfr (X + (i - 1)) (o _ (by omega)) (by omega)]; exact (hx (i - 1) (by omega)).1
    · rw [hfr (Y + (i - 1)) (o _ (by omega)) (by omega)]; exact (hy (i - 1) (by omega)).1
  · intro hi0
    exact ⟨(hx (i - 1) (by omega)).2, (hy (i - 1) (by omega)).2, hb' i hi.le⟩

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
# Nested kind RAM, wTups front end: layout-agnostic stages (`ModSr2LayNestedKindRamTuK`)

Prefix `sr2lnkrtTuK`. Generic.

A **stage** is the affine stage body `sr2lake3sStBody fp K` (ModSr2LayAffineKindRamTuTopSt:
store the header `hv` at `H`, then call the fill `fp`), where `fp` is the call-fill
`sr2lake3FillBody q` of an expression procedure `q = sr2lnkrexBody 3 1 iDiv iPow iLog e`.

**`sr2lnkrtTuK_meets`**: from an expression rule for every round (memory `ν` holding the header,
the earlier table entries, and agreeing with the start memory on the other kept cells), the
stage writes `A[i] = val i` (`i < n`), keeps the header, and keeps every cell of
`sr2lnkrtTuXzO PB D` outside the header and the table.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The time of a stage with header length `K`, table length `n`, round time `tq`. -/
def sr2lnkrtTuKT (K n tq : ℕ) : ℕ := sr2lnkrtTuXfT n tq + 10 * K + 20

/-- The post of a stage. -/
def sr2lnkrtTuKPost (PB D A n H : ℕ) (hv : List ℕ) (val : ℕ → ℕ) (μ : ℕ → ℤ) (r : ℤ)
    (μ' : ℕ → ℤ) : Prop :=
  r = 0 ∧ (∀ i < n, μ' (A + i) = val i) ∧ (∀ s < hv.length, μ' (H + s) = (hv.getD s 0 : ℤ)) ∧
    ∀ x, sr2lnkrtTuXzO PB D x → (x < H ∨ H + hv.length ≤ x) → (x < A ∨ A + n ≤ x) → μ' x = μ x

/-- The round memory hypothesis of a stage. -/
def sr2lnkrtTuKNu (PB D A H : ℕ) (hv : List ℕ) (val : ℕ → ℕ) (μ : ℕ → ℤ) (i : ℕ)
    (ν : ℕ → ℤ) : Prop :=
  (∀ s < hv.length, ν (H + s) = (hv.getD s 0 : ℤ)) ∧ (∀ i' < i, ν (A + i') = val i') ∧
    ∀ x, sr2lnkrtTuXzO PB D x → (x < H ∨ H + hv.length ≤ x) → (x < A ∨ A + i ≤ x) → ν x = μ x

/-- A cell below `PB`, outside the header and outside the table, keeps its value. -/
theorem sr2lnkrtTuKNu.keep {PB D A H : ℕ} {hv : List ℕ} {val : ℕ → ℕ} {μ : ℕ → ℤ} {i : ℕ}
    {ν : ℕ → ℤ} (h : sr2lnkrtTuKNu PB D A H hv val μ i ν) {x : ℕ} (hx : x < PB)
    (hH : x < H ∨ H + hv.length ≤ x) (hA : x < A ∨ A + i ≤ x) : ν x = μ x :=
  h.2.2 x (Or.inl hx) hH hA

/-- The header word `s` of a stage. -/
theorem sr2lnkrtTuKNu.hd {PB D A H : ℕ} {hv : List ℕ} {val : ℕ → ℕ} {μ : ℕ → ℤ} {i : ℕ}
    {ν : ℕ → ℤ} (h : sr2lnkrtTuKNu PB D A H hv val μ i ν) {s : ℕ} (hs : s < hv.length) :
    ν (H + s) = (hv.getD s 0 : ℤ) :=
  h.1 s hs

set_option maxHeartbeats 1000000 in
/-- **A stage.** -/
theorem sr2lnkrtTuK_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {e : Sr2lnkrexE} {hv : List ℕ} (hp : P[p]? = some (sr2lake3sStBody fp hv.length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog e))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A n H PB tq : ℕ} (val : ℕ → ℕ)
    (hAO : A + n ≤ PB ∨ PB + D ≤ A) (hAS : A + n ≤ lim.space) (hD : 3 + sr2lnkrexDep e ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hHP : H + hv.length ≤ PB) (hHA : H + hv.length ≤ A ∨ A + n ≤ H)
    (hG : ∀ i < n, ∀ ν : ℕ → ℤ, sr2lnkrtTuKNu PB D A H hv val μ i ν →
      Sr2lnkrexG lim.word lim.space PB D ν e [H, PB, i] (val i) tq) :
    Meets lim P p d (sr2lake3sStArgs A n H PB hv) μ (sr2lnkrtTuKT hv.length n tq)
      (sr2lnkrtTuKPost PB D A n H hv val μ) := by
  refine sr2lake3s_st_meets hp (fun μ1 h1 h2 => ?_) (by omega) hsw (by omega)
  refine (sr2lnkrtTuXz_meets (d := d + 1) hfp hq hdiv hpow hlog (μ := μ1) (A := A) (n := n)
    (H := H) (PB := PB) (tq := tq) val hAO hAS hD hsp hsw (by omega) ?_).mono le_rfl ?_
  · intro i hi ν hw hfr
    refine hG i hi ν ⟨fun s hs => ?_, hw, fun x hx hxH hxA => ?_⟩
    · rw [hfr (H + s) (Or.inl (by omega)) (by omega)]; exact h1 s hs
    · rw [hfr x hx hxA]; exact h2 x hxH
  · rintro r μ' ⟨hr, hA, hk⟩
    refine ⟨hr, hA, fun s hs => ?_, fun x hx hxH hxA => ?_⟩
    · rw [hk (H + s) (Or.inl (by omega)) (by omega)]; exact h1 s hs
    · rw [hk x hx hxA]; exact h2 x hxH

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
# Nested kind RAM, wTups: a stage whose expression reads the header (`ModSr2LayNestedKindRamTuKPm`)

Prefix `sr2lnkrtTuKPm`. Generic. **`sr2lnkrtTuKPm_meets`**: `sr2lnkrtTuK_meets` for the expression
`sr2lnkrtTuKPhE 0 hv.length b` (push the whole header as levels `3 …`), so a table instance only
supplies the *body* rule at the environment `[H, PB, i] ++ hv`, valid for every round memory `ν`
satisfying `sr2lnkrtTuKNu` (header, earlier entries, kept cells).
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 1000000 in
/-- **A header-reading stage.** -/
theorem sr2lnkrtTuKPm_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {b : Sr2lnkrexE} {hv : List ℕ}
    (hp : P[p]? = some (sr2lake3sStBody fp hv.length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuKPhE 0 hv.length b)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A n H PB tq : ℕ} (val : ℕ → ℕ)
    (hAO : A + n ≤ PB ∨ PB + D ≤ A) (hAS : A + n ≤ lim.space)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuKPhE 0 hv.length b) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hHP : H + hv.length ≤ PB) (hHA : H + hv.length ≤ A ∨ A + n ≤ H)
    (hvW : ∀ s < hv.length, ((hv.getD s 0 : ℕ) : ℤ) ≤ lim.word)
    (hG : ∀ i < n, ∀ ν : ℕ → ℤ, sr2lnkrtTuKNu PB D A H hv val μ i ν →
      Sr2lnkrexG lim.word lim.space PB D ν b ([H, PB, i] ++ hv) (val i) tq) :
    Meets lim P p d (sr2lake3sStArgs A n H PB hv) μ
      (sr2lnkrtTuKT hv.length n (tq + 80 * hv.length))
      (sr2lnkrtTuKPost PB D A n H hv val μ) := by
  refine sr2lnkrtTuK_meets hp hfp hq hdiv hpow hlog val hAO hAS hD hsp hsw hd hHP hHA ?_
  intro i hi ν hν
  refine Sr2lnkrexG.sr2lnkrtTuKPh (H := H) hv 0 (env := [H, PB, i]) (by simp) (by simp)
    (fun s hs => ⟨?_, by omega, by omega, ?_, hvW s hs⟩) (hG i hi ν hν)
  · simpa using hν.hd hs
  · have : ((H + 0 + s : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : H + 0 + s ≤ lim.space)
    exact this.trans hsw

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
# Nested kind RAM, wTups front end: packs and counts over positions (`ModSr2LayNestedKindRamTuNxP`)

Prefix `sr2lnkrtTuNx`. Generic.

Position builders `eSel eF : ℕ → ℕ → Sr2lnkrexE` (environment length `ℓ'`, position level `lp`).
Both loops bind two cells and then the position `p` at level `ℓ + 2` (`ℓ = env.length`), so the
hypotheses are stated at `env ++ [x, y, p]` for all `x y`.
* `sr2lnkrtTuNxPk ℓ lm eSel eF`: the descending Horner fold over `p < m` (`m` at level `lm`):
  `acc ↦ sel p ? 2 acc + f p : acc`. **`Sr2lnkrexG.sr2lnkrtTuNx_pk`**: value
  `sr2lvgPack ((range m).filter sel) f`.
* `sr2lnkrtTuNxCt ℓ lm eSel`: the sum of the selectors. **`Sr2lnkrexG.sr2lnkrtTuNx_ct`**: value
  `((range m).filter sel).card`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-! ## 0. Packs as sums (as in ModSr2LayNestedKindRamEdXP) -/

theorem sr2lnkrtTuNx_enc_sum : ∀ (n : ℕ) (h : ℕ → Bool),
    sr2lvgEnc n h = ∑ r ∈ range n, (if h r then 1 else 0) * 2 ^ r
  | 0, h => by simp [sr2lvgEnc]
  | n + 1, h => by
    rw [sr2lvgEnc, sr2lnkrtTuNx_enc_sum n, sum_range_succ', Nat.bit_val]
    cases h 0 <;> simp [pow_succ, ← mul_assoc, mul_sum, mul_comm]

theorem sr2lnkrtTuNx_rank_unrank {S : Finset ℕ} {r : ℕ} (hr : r < S.card) :
    sr2lvgRank S (sr2lvgUnrank S r) = r := by
  obtain ⟨s, hs, rfl⟩ := sr2lvg_rank_surj hr
  rw [sr2lvg_unrank_rank hs]

/-- **A pack is a sum over its set.** -/
theorem sr2lnkrtTuNx_pack_sum (S : Finset ℕ) (f : ℕ → Bool) :
    sr2lvgPack S f = ∑ p ∈ S, (if f p then 1 else 0) * 2 ^ sr2lvgRank S p := by
  unfold sr2lvgPack
  rw [sr2lnkrtTuNx_enc_sum]
  symm
  refine Finset.sum_nbij' (sr2lvgRank S) (sr2lvgUnrank S) (fun a ha => ?_) (fun a ha => ?_)
    (fun a ha => sr2lvg_unrank_rank ha) (fun a ha => ?_) (fun a ha => ?_)
  · exact mem_range.2 (sr2lvg_rank_lt ha)
  · exact (sr2lvg_unrank_mem (mem_range.1 ha)).1
  · exact sr2lnkrtTuNx_rank_unrank (mem_range.1 ha)
  · rw [sr2lvg_unrank_rank ha]

theorem sr2lnkrtTuNx_rank_filter (m : ℕ) (sel : ℕ → Bool) {p : ℕ} (hp : p < m) :
    sr2lvgRank ((range m).filter fun q => sel q) p = ((range p).filter fun q => sel q).card := by
  unfold sr2lvgRank; congr 1; ext q; simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
  · rintro ⟨h', h⟩; exact ⟨⟨by omega, h⟩, h'⟩

/-- **The pack of a decided subset of `range m`.** -/
theorem sr2lnkrtTuNx_pack_range {S : Finset ℕ} {m : ℕ} {sel : ℕ → Bool}
    (hS : ∀ p, p ∈ S ↔ p < m ∧ sel p = true) (f : ℕ → Bool) :
    sr2lvgPack S f = ∑ p ∈ range m,
      if sel p then (if f p then 1 else 0) * 2 ^ ((range p).filter fun q => sel q).card else 0 := by
  have e : S = (range m).filter fun q => sel q := by
    ext p; rw [hS p, mem_filter, mem_range]
  subst e
  rw [sr2lnkrtTuNx_pack_sum, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  split_ifs <;> simp [sr2lnkrtTuNx_rank_filter m sel (mem_range.1 hp)]

/-! ## 1. The Horner value -/

/-- Horner over the top `n` positions of `range m`, from the top down. -/
def sr2lnkrtTuNxHv (m : ℕ) (s f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if s (m - 1 - n) then 2 * sr2lnkrtTuNxHv m s f n + (if f (m - 1 - n) then 1 else 0)
      else sr2lnkrtTuNxHv m s f n

theorem sr2lnkrtTuNx_hv_mono (m : ℕ) (s f : ℕ → Bool) (n : ℕ) :
    sr2lnkrtTuNxHv m s f n ≤ sr2lnkrtTuNxHv m s f (n + 1) := by
  simp only [sr2lnkrtTuNxHv]; split_ifs <;> omega

theorem sr2lnkrtTuNx_hv_le (m : ℕ) (s f : ℕ → Bool) {n n' : ℕ} (h : n ≤ n') :
    sr2lnkrtTuNxHv m s f n ≤ sr2lnkrtTuNxHv m s f n' := by
  induction n' with
  | zero => rw [Nat.le_zero.1 h]
  | succ n' ih =>
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact (ih (by omega)).trans (sr2lnkrtTuNx_hv_mono m s f n')
    · rw [h]

/-- The term of position `p` with ranks counted from `lo`. -/
def sr2lnkrtTuNxTm (s f : ℕ → Bool) (lo p : ℕ) : ℕ :=
  if s p then (if f p then 1 else 0) * 2 ^ (∑ q ∈ Ico lo p, if s q then 1 else 0) else 0

theorem sr2lnkrtTuNx_tm_succ (s f : ℕ → Bool) {lo p : ℕ} (h : lo < p) :
    sr2lnkrtTuNxTm s f lo p = 2 ^ (if s lo then 1 else 0) * sr2lnkrtTuNxTm s f (lo + 1) p := by
  unfold sr2lnkrtTuNxTm
  rw [sum_eq_sum_Ico_succ_bot h, pow_add]
  split_ifs <;> ring

theorem sr2lnkrtTuNx_hv_sum (m : ℕ) (s f : ℕ → Bool) :
    ∀ n ≤ m, sr2lnkrtTuNxHv m s f n = ∑ p ∈ Ico (m - n) m, sr2lnkrtTuNxTm s f (m - n) p
  | 0, _ => by simp [sr2lnkrtTuNxHv]
  | n + 1, hn => by
    have ih := sr2lnkrtTuNx_hv_sum m s f n (by omega)
    have e1 : m - (n + 1) = m - 1 - n := by omega
    have e2 : m - n = m - 1 - n + 1 := by omega
    rw [e1, sum_eq_sum_Ico_succ_bot (by omega : m - 1 - n < m)]
    have hrest : ∑ p ∈ Ico (m - 1 - n + 1) m, sr2lnkrtTuNxTm s f (m - 1 - n) p =
        2 ^ (if s (m - 1 - n) then 1 else 0) * sr2lnkrtTuNxHv m s f n := by
      rw [ih, e2, mul_sum]
      exact sum_congr rfl fun p hp => sr2lnkrtTuNx_tm_succ s f (by simp at hp; omega)
    rw [hrest]
    simp only [sr2lnkrtTuNxHv, sr2lnkrtTuNxTm, Ico_self, sum_empty, pow_zero, mul_one]
    split_ifs <;> ring

/-- **The Horner value is the pack.** -/
theorem sr2lnkrtTuNx_hv_pack (m : ℕ) (s f : ℕ → Bool) :
    sr2lnkrtTuNxHv m s f m = sr2lvgPack ((range m).filter fun p => s p) f := by
  rw [sr2lnkrtTuNx_pack_range (m := m) (sel := s) (fun p => by simp) f,
    sr2lnkrtTuNx_hv_sum m s f m le_rfl, Nat.sub_self, ← range_eq_Ico]
  refine sum_congr rfl fun p _ => ?_
  unfold sr2lnkrtTuNxTm
  rw [← range_eq_Ico, ← card_filter]

/-! ## 2. The expressions -/

/-- **The pack fold**: positions `p = m − 1 − j` (`m` at level `lm`, environment length `ℓ`). -/
def sr2lnkrtTuNxPk (ℓ lm : ℕ) (eSel eF : ℕ → ℕ → Sr2lnkrexE) : Sr2lnkrexE :=
  red .fold (v lm) (c 0)
    (lett (sub (sub (v lm) (c 1)) (v ℓ))
      (eq (eSel (ℓ + 3) (ℓ + 2)) (c 0) (v (ℓ + 1))
        (add (add (v (ℓ + 1)) (v (ℓ + 1))) (eF (ℓ + 3) (ℓ + 2)))))

/-- **The count**: `Σ_{p < m} sel p`, `p` bound at level `ℓ + 2`. -/
def sr2lnkrtTuNxCt (ℓ lm : ℕ) (eSel : ℕ → ℕ → Sr2lnkrexE) : Sr2lnkrexE :=
  red .sum (v lm) (c 0) (lett (c 0) (lett (v ℓ) (eSel (ℓ + 3) (ℓ + 2))))

/-- Time of the pack fold. -/
def sr2lnkrtTuNxPkT (m tS tF : ℕ) : ℕ := 60 + m * (tS + tF + 260)

/-- Time of the count. -/
def sr2lnkrtTuNxCtT (m tS : ℕ) : ℕ := 60 + m * (tS + 120)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

set_option maxHeartbeats 1000000 in
/-- **The pack rule.** -/
theorem sr2lnkrtTuNx_pk {ℓ lm m tS tF : ℕ} {eSel eF : ℕ → ℕ → Sr2lnkrexE} (s f : ℕ → Bool)
    (hℓ : env.length = ℓ) (hlm : lm < ℓ) (vm : env.getD lm 0 = m) (hmW : (m : ℤ) + 1 ≤ W)
    (hS : ∀ p < m, ∀ x y : ℕ, Sr2lnkrexG W S PB D ν (eSel (ℓ + 3) (ℓ + 2)) (env ++ [x, y, p])
      (if s p then 1 else 0) tS)
    (hF : ∀ p < m, s p = true → ∀ x y : ℕ, Sr2lnkrexG W S PB D ν (eF (ℓ + 3) (ℓ + 2))
      (env ++ [x, y, p]) (if f p then 1 else 0) tF)
    (hW : 2 * (sr2lvgPack ((range m).filter fun p => s p) f : ℤ) + 2 ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuNxPk ℓ lm eSel eF) env
      (sr2lvgPack ((range m).filter fun p => s p) f) (sr2lnkrtTuNxPkT m tS tF) := by
  rw [← sr2lnkrtTuNx_hv_pack m s f] at hW ⊢
  have hW0 : (0 : ℤ) ≤ W := by omega
  have hHv : ∀ j ≤ m, (sr2lnkrtTuNxHv m s f j : ℤ) ≤ sr2lnkrtTuNxHv m s f m := fun j hj => by
    exact_mod_cast sr2lnkrtTuNx_hv_le m s f hj
  have gm := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (by omega : lm < env.length) vm
    (by omega)
  refine (red (k := Sr2lnkrexK.fold) (tb := tS + tF + 201) (sr2lnkrtTuNxHv m s f) (c (n := 0) (by simpa using hW0)) gm hmW rfl
    fun j hj => ⟨sr2lnkrtTuNxHv m s f (j + 1), ?_, rfl, by have := hHv (j + 1) hj; omega⟩).mono ?_
  · show Sr2lnkrexG W S PB D ν _ (env ++ [j, sr2lnkrtTuNxHv m s f j]) _ _
    set a := sr2lnkrtTuNxHv m s f j with ha
    have haW : (2 * a : ℤ) + 2 ≤ W := by have := hHv j hj.le; omega
    have e0 : (env ++ [j, a]).getD lm 0 = m := by
      rw [sr2lnkrexm_getD_left _ (by omega)]; exact vm
    have e1 : (env ++ [j, a]).getD ℓ 0 = j := by
      rw [← hℓ, ← Nat.add_zero env.length, sr2lnkrexm_getD_app]; rfl
    have gm' := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [j, a])
      (k := lm) (y := m) (by simp; omega) e0 (by omega)
    have gj := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [j, a])
      (k := ℓ) (y := j) (by simp; omega) e1 (by omega)
    have gp := sub (sub gm' (c (n := 1) (by omega))) gj
    refine mono (lett (tb := tS + 10 + 12 + max 15 (15 + 15 + 20 + tF + 20)) gp ?_) ?_
    rotate_left
    · simp only [max_def]; split_ifs <;> omega
    have e3 : env ++ [j, a] ++ [m - 1 - j] = env ++ [j, a, m - 1 - j] := by simp
    rw [e3]
    have hpm : m - 1 - j < m := by omega
    have ga := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [j, a, m - 1 - j])
      (k := ℓ + 1) (y := a) (by simp; omega) (by rw [← hℓ, sr2lnkrexm_getD_app]; rfl) (by omega)
    have gS := hS _ hpm j a
    have hnext : sr2lnkrtTuNxHv m s f (j + 1) = if (if s (m - 1 - j) then 1 else 0) = 0 then a
        else a + a + (if f (m - 1 - j) then 1 else 0) := by
      simp only [sr2lnkrtTuNxHv, ha]; split_ifs <;> simp_all <;> omega
    rw [hnext]
    refine eq gS (c (n := 0) (by omega)) (fun _ => ga) fun hne => ?_
    have hsp : s (m - 1 - j) = true := by by_contra h; simp [h] at hne
    have gF := hF _ hpm hsp j a
    refine add (add ga ga (by push_cast; omega)) gF ?_
    split_ifs <;> push_cast <;> omega
  · unfold sr2lnkrtTuNxPkT
    have : m * (tS + tF + 201 + 50) ≤ m * (tS + tF + 260) := Nat.mul_le_mul_left _ (by omega)
    omega

set_option maxHeartbeats 1000000 in
/-- **The count rule.** -/
theorem sr2lnkrtTuNx_ct {ℓ lm m tS : ℕ} {eSel : ℕ → ℕ → Sr2lnkrexE} (s : ℕ → Bool)
    (hℓ : env.length = ℓ) (hlm : lm < ℓ) (vm : env.getD lm 0 = m) (hmW : (m : ℤ) + 1 ≤ W)
    (hS : ∀ p < m, ∀ x y : ℕ, Sr2lnkrexG W S PB D ν (eSel (ℓ + 3) (ℓ + 2)) (env ++ [x, y, p])
      (if s p then 1 else 0) tS) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuNxCt ℓ lm eSel) env
      ((range m).filter fun p => s p).card (sr2lnkrtTuNxCtT m tS) := by
  have hW0 : (0 : ℤ) ≤ W := by omega
  have gm := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (by omega : lm < env.length) vm
    (by omega)
  have hcard : ((range m).filter fun p => s p).card = ∑ p ∈ range m, if s p then 1 else 0 :=
    card_filter _ _
  have hle : ((range m).filter fun p => s p).card ≤ m := by
    simpa using card_filter_le (range m) fun p => s p
  rw [hcard] at hle ⊢
  refine (sum (tb := 10 + (15 + tS + 15) + 15) (fun p => if s p then 1 else 0) gm hmW (fun p hp => ?_) (by omega)).mono ?_
  · have e1 : env ++ [p] ++ [0] ++ [p] = env ++ [p, 0, p] := by simp
    have e2 : (env ++ [p] ++ [0]).getD ℓ 0 = p := by
      rw [List.append_assoc, ← hℓ, ← Nat.add_zero env.length, sr2lnkrexm_getD_app]; rfl
    have gp := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [p] ++ [0])
      (k := ℓ) (y := p) (by simp; omega) e2 (by omega)
    refine lett (c (n := 0) (by simpa using hW0)) (lett gp ?_)
    rw [e1]; exact hS p hp p 0
  · unfold sr2lnkrtTuNxCtT
    have : m * (10 + (15 + tS + 15) + 15 + 50) ≤ m * (tS + 120) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

end Sr2lnkrexG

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
# Nested kind RAM, wTups front end: the per-edge row and name words (`ModSr2LayNestedKindRamTuNxE`)

Prefix `sr2lnkrtTuNx`. Generic (the nested sets enter through
position builders, ModSr2LayNestedKindRamTuNxP).

* `Sr2lnkrtTuNxB eS env m val t`: the builder `eS` has value `val p` at every position `p < m`,
  at every extension `env ++ xs ++ [p]` (position at level `env.length + xs.length`). Stable
  under extension (`Sr2lnkrtTuNxB.sr2lnkrtTuNx_app`).
* `sr2lnkrtTuNxErE`: `pack(S, f) + 2^|S| · (v' / PV)` (`S = RS`: the child row word `erow`).
  **`Sr2lnkrexG.sr2lnkrtTuNx_er`**, value `sr2lnkrtTuNxErV`.
* `sr2lnkrtTuNxEnE`: `j / nP + SL · (a₁ / PA + AO · pack(S, f))` with `SL = numJ / nP + 1`,
  `AO = nPv / PA + 1` (`S = NS`: the child name word `ename`). **`Sr2lnkrexG.sr2lnkrtTuNx_en`**,
  value `sr2lnkrtTuNxEnV`.
* `sr2lnkrtTuNxClE`: `λ + PA · v'` (the donor class). **`Sr2lnkrexG.sr2lnkrtTuNx_cl`**.
All divisions by non-constant codes are long divisions (`sr2lnkrexmLdiv`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- **A position builder** with values `val p` (`p < m`) at every extension of `env`. -/
def Sr2lnkrtTuNxB (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ) (eS : ℕ → ℕ → Sr2lnkrexE) (env : List ℕ)
    (m : ℕ) (val : ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ xs : List ℕ, ∀ p < m, Sr2lnkrexG W S PB D ν (eS (env.length + xs.length + 1)
    (env.length + xs.length)) (env ++ xs ++ [p]) (val p) t

namespace Sr2lnkrtTuNxB

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {eS : ℕ → ℕ → Sr2lnkrexE} {env : List ℕ}
  {m : ℕ} {val : ℕ → ℕ} {t : ℕ}

theorem sr2lnkrtTuNx_app (h : Sr2lnkrtTuNxB W S PB D ν eS env m val t) (ys : List ℕ) :
    Sr2lnkrtTuNxB W S PB D ν eS (env ++ ys) m val t := fun xs p hp => by
  have := h (ys ++ xs) p hp
  simp only [List.length_append, List.append_assoc] at this ⊢
  have e1 : env.length + ys.length + xs.length = env.length + (ys.length + xs.length) := by omega
  rw [e1]; exact this

/-- The shape used by the loops of ModSr2LayNestedKindRamTuNxP. -/
theorem two (h : Sr2lnkrtTuNxB W S PB D ν eS env m val t) {ℓ : ℕ} (hℓ : env.length = ℓ) :
    ∀ p < m, ∀ x y : ℕ, Sr2lnkrexG W S PB D ν (eS (ℓ + 3) (ℓ + 2)) (env ++ [x, y, p]) (val p) t :=
  fun p hp x y => by
  have := h [x, y] p hp
  simp only [List.length_cons, List.length_nil, List.append_assoc, List.cons_append,
    List.nil_append] at this
  rw [← hℓ]; exact this

end Sr2lnkrtTuNxB

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- A variable of the base environment, read in an extension. -/
theorem sr2lnkrtTuNx_vl {env : List ℕ} {k y : ℕ} (hk : k < env.length) (hy : env.getD k 0 = y)
    (hW : (y : ℤ) ≤ W) (xs : List ℕ) : Sr2lnkrexG W S PB D ν (.v k) (env ++ xs) y 15 :=
  vat (by simp; omega) (by rw [sr2lnkrexm_getD_left _ hk, hy]) hW

/-- A bound variable `xs[i]` at level `env.length + i`. -/
theorem sr2lnkrtTuNx_vb {env : List ℕ} (xs : List ℕ) {i k y : ℕ} (hk : k = env.length + i)
    (hi : i < xs.length) (hy : xs.getD i 0 = y) (hW : (y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.v k) (env ++ xs) y 15 :=
  vat (by simp; omega) (by rw [hk, sr2lnkrexm_getD_app, hy]) hW

end Sr2lnkrexG

/-! ## 1. The row word -/

/-- **The row word** `pack(S, f) + 2^|S| · (v' / PV)` (`m`, `v'`, `PV` at levels `lm`, `lv`,
`lPV`; environment length `ℓ`). -/
def sr2lnkrtTuNxErE (ℓ lm lv lPV : ℕ) (eS eF : ℕ → ℕ → Sr2lnkrexE) : Sr2lnkrexE :=
  lett (sr2lnkrtTuNxPk ℓ lm eS eF)
    (lett (sr2lnkrtTuNxCt (ℓ + 1) lm eS)
      (add (v ℓ) (mul (pow2 (v (ℓ + 1))) (sr2lnkrexmLdiv (ℓ + 2) (v lv) (v lPV)))))

/-- Its value. -/
def sr2lnkrtTuNxErV (m : ℕ) (s f : ℕ → Bool) (vv PV : ℕ) : ℕ :=
  sr2lvgPack ((range m).filter fun p => s p) f +
    2 ^ ((range m).filter fun p => s p).card * (vv / PV)

/-- Word bound (`Cb` bounds `|S|`, `X` bounds `v'`, `Y` bounds `PV`). -/
def sr2lnkrtTuNxErB (m Cb X Y : ℕ) : ℕ := 16 * (X + Y + 2) + 2 * 2 ^ Cb * (X + 1) + Cb + m + 4

/-- Time. -/
def sr2lnkrtTuNxErT (m tS tF Cb X Y : ℕ) : ℕ :=
  sr2lnkrtTuNxPkT m tS tF + sr2lnkrtTuNxCtT m tS + sr2lnkrexmLdT X Y + 30 * Cb + 300

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 2000000 in
/-- **The row word rule.** -/
theorem sr2lnkrtTuNx_er {env : List ℕ} {ℓ lm lv lPV m vv PV tS tF Cb X Y : ℕ}
    {eS eF : ℕ → ℕ → Sr2lnkrexE} (s f : ℕ → Bool)
    (hℓ : env.length = ℓ) (hlm : lm < ℓ) (hlv : lv < ℓ) (hlP : lPV < ℓ)
    (vm : env.getD lm 0 = m) (vv' : env.getD lv 0 = vv) (vP : env.getD lPV 0 = PV)
    (hS : Sr2lnkrtTuNxB W S PB D ν eS env m (fun p => if s p then 1 else 0) tS)
    (hF : Sr2lnkrtTuNxB W S PB D ν eF env m (fun p => if f p then 1 else 0) tF)
    (hCb : ((range m).filter fun p => s p).card ≤ Cb) (hX : vv ≤ X) (hP1 : 1 ≤ PV) (hY : PV ≤ Y)
    (hW : (sr2lnkrtTuNxErB m Cb X Y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuNxErE ℓ lm lv lPV eS eF) env
      (sr2lnkrtTuNxErV m s f vv PV) (sr2lnkrtTuNxErT m tS tF Cb X Y) := by
  set K := 2 ^ Cb with hK
  set pk := sr2lvgPack ((range m).filter fun p => s p) f with hpk
  set ct := ((range m).filter fun p => s p).card with hct
  have hK1 : 1 ≤ K := Nat.one_le_two_pow
  have hpkK : pk < K := lt_of_lt_of_le (sr2lvg_pack_lt _ f)
    (Nat.pow_le_pow_right (by norm_num) hCb)
  have h2c : 2 ^ ct ≤ K := Nat.pow_le_pow_right (by norm_num) hCb
  have hq : vv / PV ≤ X := (Nat.div_le_self _ _).trans hX
  have hKX : 2 ^ ct * (vv / PV) ≤ K * X := Nat.mul_le_mul h2c hq
  have hKX1 : K * X + K = K * (X + 1) := by ring
  have hWn : ∀ y : ℕ, y ≤ sr2lnkrtTuNxErB m Cb X Y → (y : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast hy) hW
  unfold sr2lnkrtTuNxErB at hWn
  have hy2 : 2 * 2 ^ Cb * (X + 1) = 2 * (K * X) + 2 * K := by rw [hK]; ring
  rw [hy2] at hWn
  have hm1 : (m : ℤ) + 1 ≤ W := by have := hWn (m + 1) (by omega); push_cast at this; exact this
  have hpk2 : 2 * (pk : ℤ) + 2 ≤ W := by
    have := hWn (2 * pk + 2) (by nlinarith); push_cast at this; exact this
  have g1 := sr2lnkrtTuNx_pk (W := W) (S := S) (PB := PB) (D := D) (ν := ν) s f hℓ hlm vm
    hm1 (hS.two hℓ) (fun p hp _ => hF.two hℓ p hp) hpk2
  have l1 : (env ++ [pk]).length = ℓ + 1 := by simp [hℓ]
  have g2 := sr2lnkrtTuNx_ct (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [pk]) (ℓ := ℓ + 1)
    s l1 (show lm < ℓ + 1 by omega) (by rw [sr2lnkrexm_getD_left _ (by omega)]; exact vm)
    hm1 ((hS.sr2lnkrtTuNx_app [pk]).two l1)
  have l2 : (env ++ [pk] ++ [ct]).length = ℓ + 2 := by simp [hℓ]
  have gp : Sr2lnkrexG W S PB D ν (.v ℓ) (env ++ [pk] ++ [ct]) pk 15 := by
    have := sr2lnkrtTuNx_vb (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) [pk, ct]
      (i := 0) (k := ℓ) (y := pk) (by omega) (by simp) rfl (hWn pk (by nlinarith))
    simpa using this
  have gc : Sr2lnkrexG W S PB D ν (.v (ℓ + 1)) (env ++ [pk] ++ [ct]) ct 15 := by
    have := sr2lnkrtTuNx_vb (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) [pk, ct]
      (i := 1) (k := ℓ + 1) (y := ct) (by omega) (by simp) rfl (hWn ct (by omega))
    simpa using this
  have gv := sr2lnkrtTuNx_vl (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (by omega) vv'
    (hWn vv (by omega)) [pk, ct]
  have gP := sr2lnkrtTuNx_vl (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (by omega) vP
    (hWn PV (by omega)) [pk, ct, vv]
  have e2 : env ++ [pk] ++ [ct] = env ++ [pk, ct] := by simp
  rw [e2] at gp gc
  have gd := ldiv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [pk, ct])
    (ℓ := ℓ + 2) (by simp [hℓ]) gv (by simpa using gP) hP1 (hWn _ (by omega))
  have gw := pow2 gc (hWn _ (by omega))
  have gm := mul gw gd (hWn _ (by omega))
  have gin := add gp gm (hWn _ (by omega))
  rw [← e2] at gin
  refine (lett g1 (lett g2 gin)).mono ?_
  unfold sr2lnkrtTuNxErT
  have := sr2lnkrexm_ldT_mono hX hY
  omega

end Sr2lnkrexG

/-! ## 2. The name word -/

/-- **The name word** `j / nP + SL · (a₁ / PA + AO · pack(S, f))`, `SL = numJ / nP + 1`,
`AO = nPv / PA + 1` (levels `lm, lj, lnP, lnJ, la, lPA, lnPv`; environment length `ℓ`). -/
def sr2lnkrtTuNxEnE (ℓ lm lj lnP lnJ la lPA lnPv : ℕ) (eS eF : ℕ → ℕ → Sr2lnkrexE) :
    Sr2lnkrexE :=
  lett (sr2lnkrtTuNxPk ℓ lm eS eF)
    (add (sr2lnkrexmLdiv (ℓ + 1) (v lj) (v lnP))
      (mul (add (sr2lnkrexmLdiv (ℓ + 1) (v lnJ) (v lnP)) (c 1))
        (add (sr2lnkrexmLdiv (ℓ + 1) (v la) (v lPA))
          (mul (add (sr2lnkrexmLdiv (ℓ + 1) (v lnPv) (v lPA)) (c 1)) (v ℓ)))))

/-- Its value. -/
def sr2lnkrtTuNxEnV (m : ℕ) (s f : ℕ → Bool) (j nP numJ a PA nPv : ℕ) : ℕ :=
  j / nP + (numJ / nP + 1) * (a / PA + (nPv / PA + 1) *
    sr2lvgPack ((range m).filter fun p => s p) f)

/-- Word bound (`Cb` bounds `|S|`, `X` bounds `j, numJ, a, nPv`, `Y` bounds `nP, PA`). -/
def sr2lnkrtTuNxEnB (m Cb X Y : ℕ) : ℕ :=
  16 * (X + Y + 2) + (X + 1) * ((X + 1) * 2 ^ Cb + X) + X + 2 * 2 ^ Cb + m + 4

/-- Time. -/
def sr2lnkrtTuNxEnT (m tS tF X Y : ℕ) : ℕ :=
  sr2lnkrtTuNxPkT m tS tF + 4 * sr2lnkrexmLdT X Y + 400

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- A long division of two base variables, read after one binder. -/
theorem sr2lnkrtTuNx_dv {env : List ℕ} {ℓ la lb x y X Y z : ℕ} (hℓ : env.length = ℓ)
    (hla : la < ℓ) (hlb : lb < ℓ) (va : env.getD la 0 = x) (vb : env.getD lb 0 = y)
    (hx : x ≤ X) (hy1 : 1 ≤ y) (hy : y ≤ Y) (hW : ((16 * (X + Y + 2) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrexmLdiv (ℓ + 1) (.v la) (.v lb)) (env ++ [z]) (x / y)
      (sr2lnkrexmLdT X Y + 30) := by
  have hWn : ∀ n : ℕ, n ≤ 16 * (X + Y + 2) → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast hn) hW
  have ga := sr2lnkrtTuNx_vl (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (by omega) va
    (hWn x (by omega)) [z]
  have gb := sr2lnkrtTuNx_vl (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (by omega) vb
    (hWn y (by omega)) [z, x]
  have e : env ++ [z] ++ [x] = env ++ [z, x] := by simp
  rw [← e] at gb
  have := ldiv (ℓ := ℓ + 1) (by simp [hℓ]) ga gb hy1 (hWn _ (by omega))
  refine this.mono ?_
  have := sr2lnkrexm_ldT_mono hx hy
  omega

set_option maxHeartbeats 2000000 in
/-- **The name word rule.** -/
theorem sr2lnkrtTuNx_en {env : List ℕ} {ℓ lm lj lnP lnJ la lPA lnPv m j nP numJ a PA nPv tS tF
    Cb X Y : ℕ} {eS eF : ℕ → ℕ → Sr2lnkrexE} (s f : ℕ → Bool)
    (hℓ : env.length = ℓ) (hlm : lm < ℓ) (hlj : lj < ℓ) (hlnP : lnP < ℓ) (hlnJ : lnJ < ℓ)
    (hla : la < ℓ) (hlPA : lPA < ℓ) (hlnPv : lnPv < ℓ)
    (vm : env.getD lm 0 = m) (vj : env.getD lj 0 = j) (vnP : env.getD lnP 0 = nP)
    (vnJ : env.getD lnJ 0 = numJ) (va : env.getD la 0 = a) (vPA : env.getD lPA 0 = PA)
    (vnPv : env.getD lnPv 0 = nPv)
    (hS : Sr2lnkrtTuNxB W S PB D ν eS env m (fun p => if s p then 1 else 0) tS)
    (hF : Sr2lnkrtTuNxB W S PB D ν eF env m (fun p => if f p then 1 else 0) tF)
    (hCb : ((range m).filter fun p => s p).card ≤ Cb) (hj : j ≤ X) (hJ : numJ ≤ X) (ha : a ≤ X)
    (hPv : nPv ≤ X) (hnP1 : 1 ≤ nP) (hnP : nP ≤ Y) (hPA1 : 1 ≤ PA) (hPA : PA ≤ Y)
    (hW : (sr2lnkrtTuNxEnB m Cb X Y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuNxEnE ℓ lm lj lnP lnJ la lPA lnPv eS eF) env
      (sr2lnkrtTuNxEnV m s f j nP numJ a PA nPv) (sr2lnkrtTuNxEnT m tS tF X Y) := by
  set pk := sr2lvgPack ((range m).filter fun p => s p) f with hpk
  have hpkK : pk < 2 ^ Cb := lt_of_lt_of_le (sr2lvg_pack_lt _ f)
    (Nat.pow_le_pow_right (by norm_num) hCb)
  have hWn : ∀ y : ℕ, y ≤ sr2lnkrtTuNxEnB m Cb X Y → (y : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast hy) hW
  have hB16 : ((16 * (X + Y + 2) : ℕ) : ℤ) ≤ W := hWn _ (by unfold sr2lnkrtTuNxEnB; omega)
  have q1 : j / nP ≤ X := (Nat.div_le_self _ _).trans hj
  have q2 : numJ / nP ≤ X := (Nat.div_le_self _ _).trans hJ
  have q3 : a / PA ≤ X := (Nat.div_le_self _ _).trans ha
  have q4 : nPv / PA ≤ X := (Nat.div_le_self _ _).trans hPv
  have m1 : (nPv / PA + 1) * pk ≤ (X + 1) * 2 ^ Cb := Nat.mul_le_mul (by omega) hpkK.le
  have m2 : (numJ / nP + 1) * (a / PA + (nPv / PA + 1) * pk) ≤ (X + 1) * ((X + 1) * 2 ^ Cb + X) :=
    Nat.mul_le_mul (by omega) (by omega)
  have m0 : (X + 1) * 2 ^ Cb ≤ (X + 1) * ((X + 1) * 2 ^ Cb + X) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have hm1 : (m : ℤ) + 1 ≤ W := by
    have := hWn (m + 1) (by unfold sr2lnkrtTuNxEnB; omega); push_cast at this; exact this
  have hpk2 : 2 * (pk : ℤ) + 2 ≤ W := by
    have := hWn (2 * pk + 2) (by unfold sr2lnkrtTuNxEnB; omega); push_cast at this; exact this
  have g1 := sr2lnkrtTuNx_pk (W := W) (S := S) (PB := PB) (D := D) (ν := ν) s f hℓ hlm vm
    hm1 (hS.two hℓ) (fun p hp _ => hF.two hℓ p hp) hpk2
  have d1 := sr2lnkrtTuNx_dv (S := S) (PB := PB) (D := D) (ν := ν) (z := pk) hℓ hlj hlnP vj vnP
    hj hnP1 hnP hB16
  have d2 := sr2lnkrtTuNx_dv (S := S) (PB := PB) (D := D) (ν := ν) (z := pk) hℓ hlnJ hlnP vnJ
    vnP hJ hnP1 hnP hB16
  have d3 := sr2lnkrtTuNx_dv (S := S) (PB := PB) (D := D) (ν := ν) (z := pk) hℓ hla hlPA va vPA
    ha hPA1 hPA hB16
  have d4 := sr2lnkrtTuNx_dv (S := S) (PB := PB) (D := D) (ν := ν) (z := pk) hℓ hlnPv hlPA vnPv
    vPA hPv hPA1 hPA hB16
  have gk := sr2lnkrtTuNx_vb (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) [pk]
    (i := 0) (k := ℓ) (y := pk) (by omega) (by simp) rfl
    (hWn pk (by unfold sr2lnkrtTuNxEnB; omega))
  have c1 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [pk]) (n := 1)
    (hWn 1 (by unfold sr2lnkrtTuNxEnB; omega))
  have ga := add d4 c1 (hWn _ (by unfold sr2lnkrtTuNxEnB; omega))
  have gb := mul ga gk (hWn _ (by unfold sr2lnkrtTuNxEnB; omega))
  have gc := add d3 gb (hWn _ (by unfold sr2lnkrtTuNxEnB; omega))
  have gd := add d2 c1 (hWn _ (by unfold sr2lnkrtTuNxEnB; omega))
  have ge := mul gd gc (hWn _ (by unfold sr2lnkrtTuNxEnB; omega))
  have gf := add d1 ge (hWn _ (by unfold sr2lnkrtTuNxEnB; omega))
  refine (lett g1 gf).mono ?_
  unfold sr2lnkrtTuNxEnT
  omega

end Sr2lnkrexG

/-! ## 3. The donor class -/


namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}


end Sr2lnkrexG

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
# Nested kind RAM, wTups front end: the fixed-word mask words (`ModSr2LayNestedKindRamTuNxMw`)

Prefix `sr2lnkrtTuNx`. Generic.
Mask words for the `k = 0` branch of `sr2lnkrtTuNxMk` (levels of the decoded environment:
`FR, nT, nF, nB, x, κ, β, g`; the width table `WM` gives the mask width per group):
* `sr2lnkrtTuNxT0E`: `TE(6g+1, dφ(κ), TE(6g, dι(x), 2^{WM g} − 1))` (targets of `λ`, with
  `x = tagIx λ`, `κ = famIx λ`, `WM = fT`); **`Sr2lnkrexG.sr2lnkrtTuNx_t0`**;
* `sr2lnkrtEdDtT1` form `sr2lnkrtTuNxE0E`: `TE(6g+1, dφ(κ), 2^{WM g} − 1)` (the envelope of family
  `κ`, `WM = fT + bW`); **`Sr2lnkrexG.sr2lnkrtTuNx_e0`**.
* `sr2lnkrtTuNxT1E Tab Meta WM ℓ lg eD`: `TE(6g+4, eD, 2^{WM g} − 1)` (omitted words, `k = 1`;
  `eD` the digit: `DigL_FT(x, 2β+1)` for targets, `DigL_FF(κ, 2β+1) · 2^{yi g}` for envelopes);
  **`Sr2lnkrexG.sr2lnkrtTuNx_t1`**.
Frame digits: `dι(x) = ν (FR + (β nT + x))`, `dφ(κ) = ν (FR + (nB nT + (β nF + κ)))`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The mask `2^{WM g} − 1`. -/
def sr2lnkrtTuNxMsE (WM : List ℕ) (lg : ℕ) : Sr2lnkrexE := sub (pow2 (tab WM (v lg))) (c 1)

/-- The `ι` digit address offset `β nT + x`. -/
def sr2lnkrtTuNxDiE (lnT lx lβ : ℕ) : Sr2lnkrexE := add (mul (v lβ) (v lnT)) (v lx)

/-- The `φ` digit address offset `nB nT + (β nF + κ)`. -/
def sr2lnkrtTuNxDpE (lnT lnF lnB lκ lβ : ℕ) : Sr2lnkrexE :=
  add (mul (v lnB) (v lnT)) (add (mul (v lβ) (v lnF)) (v lκ))

/-- **The target word** (fixed word). -/
def sr2lnkrtTuNxT0E (Tab Meta WM : List ℕ) (ℓ lFR lnT lnF lnB lx lκ lβ lg : ℕ) : Sr2lnkrexE :=
  sr2lnkrtEdDtT2 Tab Meta ℓ (sr2lnkrtTuNxMsE WM lg) (add (mul (c 6) (v lg)) (c 0))
    (ld (add (v lFR) (sr2lnkrtTuNxDiE lnT lx lβ))) (add (mul (c 6) (v lg)) (c 1))
    (ld (add (v lFR) (sr2lnkrtTuNxDpE lnT lnF lnB lκ lβ)))

/-- **The envelope word** (fixed word). -/
def sr2lnkrtTuNxE0E (Tab Meta WM : List ℕ) (ℓ lFR lnT lnF lnB lκ lβ lg : ℕ) : Sr2lnkrexE :=
  sr2lnkrtEdDtT1 Tab Meta ℓ (sr2lnkrtTuNxMsE WM lg) (add (mul (c 6) (v lg)) (c 1))
    (ld (add (v lFR) (sr2lnkrtTuNxDpE lnT lnF lnB lκ lβ)))

/-- **The omitted-word mask word** `TE(6g+4, eD, 2^{WM g} − 1)` (environment length `ℓ`). -/
def sr2lnkrtTuNxT1E (Tab Meta WM : List ℕ) (ℓ lg : ℕ) (eD : Sr2lnkrexE) : Sr2lnkrexE :=
  lett (sr2lnkrtTuNxMsE WM lg) (lett (add (mul (c 6) (v lg)) (c 4))
    (lett eD (sr2lnkrtEdXTE Tab Meta (ℓ + 3) (ℓ + 1) (ℓ + 2) ℓ)))

/-- The frame data: digits `dg` at `FR` (`nB (nT + nF)` cells), read-safe and below `S`. -/
structure Sr2lnkrtTuNxFr (S PB D : ℕ) (ν : ℕ → ℤ) (FR nT nF nB : ℕ) (dg : ℕ → ℕ) (Dm : ℕ) :
    Prop where
  hFR : FR + nB * (nT + nF) ≤ PB ∨ PB + D ≤ FR
  hFS : FR + nB * (nT + nF) ≤ S
  hdg : ∀ i < nB * (nT + nF), ν (FR + i) = dg i
  dgD : ∀ i < nB * (nT + nF), dg i ≤ Dm

theorem sr2lnkrtTuNx_di_lt {nT nF nB x β : ℕ} (hx : x < nT) (hβ : β < nB) :
    β * nT + x < nB * (nT + nF) := by
  have : (β + 1) * nT ≤ nB * nT := Nat.mul_le_mul_right _ hβ
  have : nB * nT ≤ nB * (nT + nF) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at *; omega

theorem sr2lnkrtTuNx_dp_lt {nT nF nB κ β : ℕ} (hκ : κ < nF) (hβ : β < nB) :
    nB * nT + (β * nF + κ) < nB * (nT + nF) := by
  have : (β + 1) * nF ≤ nB * nF := Nat.mul_le_mul_right _ hβ
  rw [Nat.mul_add]; rw [Nat.add_mul, Nat.one_mul] at this; omega

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- A frame digit read in every extension. -/
theorem sr2lnkrtTuNx_frd {env : List ℕ} {FR nT nF nB Dm M lFR i ti : ℕ} {dg : ℕ → ℕ}
    {eI : Sr2lnkrexE} (F : Sr2lnkrtTuNxFr S PB D ν FR nT nF nB dg Dm)
    (vFR : lFR < env.length ∧ env.getD lFR 0 = FR)
    (gI : ∀ xs, Sr2lnkrexG W S PB D ν eI (env ++ xs) i ti) (hi : i < nB * (nT + nF))
    (hMW : (M : ℤ) ≤ W) (hM : FR + nB * (nT + nF) + Dm ≤ M) :
    ∀ xs, Sr2lnkrexG W S PB D ν (.ld (.add (.v lFR) eI)) (env ++ xs) (dg i) (ti + 50) := by
  intro xs
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have gF := sr2lnkrtTuNx_vl (S := S) (PB := PB) (D := D) (ν := ν) vFR.1 vFR.2
    (hWn FR (by omega)) xs
  have hd := F.dgD i hi
  have hS := F.hFS
  refine (ldv (add gF (gI xs) (hWn _ (by omega))) (by omega)
    (by rcases F.hFR with h | h <;> [left; right] <;> omega) (F.hdg i hi)
    (hWn _ (by omega))).mono (by omega)

/-- The mask. -/
theorem sr2lnkrtTuNx_ms {env : List ℕ} {WM : List ℕ} {lg g wm M : ℕ}
    (vg : lg < env.length ∧ env.getD lg 0 = g) (hwm : ∀ y ∈ WM, y ≤ wm) (hMW : (M : ℤ) ≤ W)
    (hM : 2 ^ wm + wm + WM.length + g + 2 ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuNxMsE WM lg) env (2 ^ WM.getD g 0 - 1)
      (15 * WM.length + 30 * wm + 200) := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have hy : WM.getD g 0 ≤ wm := by
    rcases lt_or_ge g WM.length with h | h
    · rw [List.getD_eq_getElem _ _ h]; exact hwm _ (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ h]; exact Nat.zero_le _
  have h2 : 2 ^ WM.getD g 0 ≤ 2 ^ wm := Nat.pow_le_pow_right (by norm_num) hy
  have h2w : 1 ≤ 2 ^ wm := Nat.one_le_two_pow
  have h2g : 1 ≤ 2 ^ WM.getD g 0 := Nat.one_le_two_pow
  have gt := tab (S := S) (PB := PB) (D := D) (ν := ν) (l := WM) (vat vg.1 vg.2 (hWn g (by omega)))
    (fun y hy' => hWn y (by have := hwm y hy'; omega)) (hWn _ (by omega))
  have gp := pow2 gt (hWn _ (by omega))
  refine (sub gp (c (n := 1) (hWn 1 (by omega)))).mono ?_
  omega

/-- The two digit offsets, in every extension. -/
theorem sr2lnkrtTuNx_dip {env : List ℕ} {lnT lnF lnB lx lκ lβ nT nF nB x κ β M : ℕ}
    (vnT : lnT < env.length ∧ env.getD lnT 0 = nT) (vnF : lnF < env.length ∧ env.getD lnF 0 = nF)
    (vnB : lnB < env.length ∧ env.getD lnB 0 = nB) (vx : lx < env.length ∧ env.getD lx 0 = x)
    (vκ : lκ < env.length ∧ env.getD lκ 0 = κ) (vβ : lβ < env.length ∧ env.getD lβ 0 = β)
    (hx : x < nT) (hκ : κ < nF) (hβ : β < nB) (hMW : (M : ℤ) ≤ W)
    (hM : nB * (nT + nF) + nT + nF + nB ≤ M) :
    (∀ xs, Sr2lnkrexG W S PB D ν (sr2lnkrtTuNxDiE lnT lx lβ) (env ++ xs) (β * nT + x) 85) ∧
    (∀ xs, Sr2lnkrexG W S PB D ν (sr2lnkrtTuNxDpE lnT lnF lnB lκ lβ) (env ++ xs)
      (nB * nT + (β * nF + κ)) 155) := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have h1 := sr2lnkrtTuNx_di_lt (nF := nF) hx hβ
  have h2 := sr2lnkrtTuNx_dp_lt (nT := nT) hκ hβ
  have V := fun {k y : ℕ} (h : k < env.length ∧ env.getD k 0 = y) (hy : y ≤ M) (xs : List ℕ) =>
    sr2lnkrtTuNx_vl (W := W) (S := S) (PB := PB) (D := D) (ν := ν) h.1 h.2 (hWn y hy) xs
  refine ⟨fun xs => ?_, fun xs => ?_⟩
  · exact (add (mul (V vβ (by omega) xs) (V vnT (by omega) xs) (hWn _ (by omega)))
      (V vx (by omega) xs) (hWn _ (by omega))).mono (by omega)
  · have g1 := mul (V vnB (by omega) xs) (V vnT (by omega) xs) (hWn _ (by omega))
    have g2 := mul (V vβ (by omega) xs) (V vnF (by omega) xs) (hWn _ (by omega))
    exact (add g1 (add g2 (V vκ (by omega) xs) (hWn _ (by omega))) (hWn _ (by omega))).mono
      (by omega)

/-- The time of a mask word. -/
def sr2lnkrtTuNxT0T (lW wm TT : ℕ) : ℕ := 15 * lW + 30 * wm + 2 * TT + 1000

theorem sr2lnkrtTuNx_ms_le {WM : List ℕ} {g wm Wm : ℕ} (hwm : ∀ y ∈ WM, y ≤ wm)
    (hWm : 2 ^ wm ≤ Wm) : 2 ^ WM.getD g 0 - 1 ≤ Wm := by
  have hy : WM.getD g 0 ≤ wm := by
    rcases lt_or_ge g WM.length with h | h
    · rw [List.getD_eq_getElem _ _ h]; exact hwm _ (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ h]; exact Nat.zero_le _
  exact le_trans (Nat.sub_le _ _) ((Nat.pow_le_pow_right (by norm_num) hy).trans hWm)

theorem sr2lnkrtTuNx_j6 {env : List ℕ} {lg g M : ℕ} (vg : lg < env.length ∧ env.getD lg 0 = g)
    (hMW : (M : ℤ) ≤ W) (hM : 6 * g + 12 ≤ M) (o : ℕ) (ho : o ≤ 5) :
    ∀ xs, Sr2lnkrexG W S PB D ν (.add (.mul (.c 6) (.v lg)) (.c o)) (env ++ xs) (6 * g + o) 75 := by
  intro xs
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have V := sr2lnkrtTuNx_vl (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vg.1 vg.2
    (hWn g (by omega)) xs
  exact (add (mul (c (n := 6) (hWn 6 (by omega))) V (hWn _ (by omega)))
    (c (n := o) (hWn o (by omega))) (hWn _ (by omega))).mono (by omega)

set_option maxHeartbeats 4000000 in
/-- **The target word.** -/
theorem sr2lnkrtTuNx_t0 {Tab Meta WM : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W) {FR nT nF nB : ℕ}
    {dg : ℕ → ℕ} (F : Sr2lnkrtTuNxFr S PB D ν FR nT nF nB dg Dm) {env : List ℕ}
    {ℓ lFR lnT lnF lnB lx lκ lβ lg x κ β g wm : ℕ} (hℓ : env.length = ℓ)
    (vFR : lFR < ℓ ∧ env.getD lFR 0 = FR) (vnT : lnT < ℓ ∧ env.getD lnT 0 = nT)
    (vnF : lnF < ℓ ∧ env.getD lnF 0 = nF) (vnB : lnB < ℓ ∧ env.getD lnB 0 = nB)
    (vx : lx < ℓ ∧ env.getD lx 0 = x) (vκ : lκ < ℓ ∧ env.getD lκ 0 = κ)
    (vβ : lβ < ℓ ∧ env.getD lβ 0 = β) (vg : lg < ℓ ∧ env.getD lg 0 = g)
    (hx : x < nT) (hκ : κ < nF) (hβ : β < nB) (hJ : 6 * g + 1 < J)
    (hwm : ∀ y ∈ WM, y ≤ wm) (hWm : 2 ^ wm ≤ Wm)
    (hM : 2 ^ wm + wm + WM.length + 6 * g + 12 + FR + nB * (nT + nF) + Dm + nT + nF + nB ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuNxT0E Tab Meta WM ℓ lFR lnT lnF lnB lx lκ lβ lg) env
      (sr2lnkrtEdXTEv Tab Meta (6 * g + 1) (dg (nB * nT + (β * nF + κ)))
        (sr2lnkrtEdXTEv Tab Meta (6 * g) (dg (β * nT + x)) (2 ^ WM.getD g 0 - 1)))
      (sr2lnkrtTuNxT0T WM.length wm (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)) := by
  subst hℓ
  have h2w : 1 ≤ 2 ^ wm := Nat.one_le_two_pow
  obtain ⟨gI, gP⟩ := sr2lnkrtTuNx_dip (S := S) (PB := PB) (D := D) (ν := ν) vnT vnF vnB vx vκ vβ
    hx hκ hβ hMW (by omega)
  have h1 := sr2lnkrtTuNx_di_lt (nF := nF) hx hβ
  have h2 := sr2lnkrtTuNx_dp_lt (nT := nT) hκ hβ
  have dI := sr2lnkrtTuNx_frd F ⟨vFR.1, vFR.2⟩ gI h1 hMW (by omega)
  have dP := sr2lnkrtTuNx_frd F ⟨vFR.1, vFR.2⟩ gP h2 hMW (by omega)
  have gM := sr2lnkrtTuNx_ms (S := S) (PB := PB) (D := D) (ν := ν) ⟨vg.1, vg.2⟩ hwm hMW
    (by omega)
  have gJ0 := sr2lnkrtTuNx_j6 (S := S) (PB := PB) (D := D) (ν := ν) ⟨vg.1, vg.2⟩ hMW (by omega) 0
    (by omega)
  have gJ1 := sr2lnkrtTuNx_j6 (S := S) (PB := PB) (D := D) (ν := ν) ⟨vg.1, vg.2⟩ hMW (by omega) 1
    (by omega)
  have hw := sr2lnkrtTuNx_ms_le (g := g) hwm hWm
  have := sr2lnkrtEdDt_t2 HT hMW rfl gM gJ0 dI gJ1 dP (by omega) (F.dgD _ h1) hJ (F.dgD _ h2) hw
  refine this.mono ?_
  unfold sr2lnkrtTuNxT0T
  omega

/-- The time of an envelope word. -/
def sr2lnkrtTuNxE0T (lW wm TT : ℕ) : ℕ := 15 * lW + 30 * wm + TT + 1000

set_option maxHeartbeats 4000000 in
/-- **The envelope word.** -/
theorem sr2lnkrtTuNx_e0 {Tab Meta WM : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W) {FR nT nF nB : ℕ}
    {dg : ℕ → ℕ} (F : Sr2lnkrtTuNxFr S PB D ν FR nT nF nB dg Dm) {env : List ℕ}
    {ℓ lFR lnT lnF lnB lκ lβ lg κ β g wm : ℕ} (hℓ : env.length = ℓ)
    (vFR : lFR < ℓ ∧ env.getD lFR 0 = FR) (vnT : lnT < ℓ ∧ env.getD lnT 0 = nT)
    (vnF : lnF < ℓ ∧ env.getD lnF 0 = nF) (vnB : lnB < ℓ ∧ env.getD lnB 0 = nB)
    (vκ : lκ < ℓ ∧ env.getD lκ 0 = κ) (vβ : lβ < ℓ ∧ env.getD lβ 0 = β)
    (vg : lg < ℓ ∧ env.getD lg 0 = g) (hκ : κ < nF) (hβ : β < nB)
    (hJ : 6 * g + 1 < J) (hwm : ∀ y ∈ WM, y ≤ wm) (hWm : 2 ^ wm ≤ Wm)
    (hM : 2 ^ wm + wm + WM.length + 6 * g + 12 + FR + nB * (nT + nF) + Dm + nT + nF + nB ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuNxE0E Tab Meta WM ℓ lFR lnT lnF lnB lκ lβ lg) env
      (sr2lnkrtEdXTEv Tab Meta (6 * g + 1) (dg (nB * nT + (β * nF + κ))) (2 ^ WM.getD g 0 - 1))
      (sr2lnkrtTuNxE0T WM.length wm (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)) := by
  subst hℓ
  have h2w : 1 ≤ 2 ^ wm := Nat.one_le_two_pow
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have h2 := sr2lnkrtTuNx_dp_lt (nT := nT) hκ hβ
  have V := fun {k y : ℕ} (h : k < env.length ∧ env.getD k 0 = y) (hy : y ≤ M) (xs : List ℕ) =>
    sr2lnkrtTuNx_vl (W := W) (S := S) (PB := PB) (D := D) (ν := ν) h.1 h.2 (hWn y hy) xs
  have gP : ∀ xs, Sr2lnkrexG W S PB D ν (sr2lnkrtTuNxDpE lnT lnF lnB lκ lβ) (env ++ xs)
      (nB * nT + (β * nF + κ)) 155 := fun xs => by
    have : nB * nT ≤ nB * (nT + nF) := Nat.mul_le_mul_left _ (by omega)
    have : β * nF ≤ nB * (nT + nF) := by
      have := Nat.mul_le_mul_right nF hβ.le
      have : nB * nF ≤ nB * (nT + nF) := Nat.mul_le_mul_left _ (by omega)
      omega
    have g1 := mul (V vnB (by omega) xs) (V vnT (by omega) xs) (hWn _ (by omega))
    have g2 := mul (V vβ (by omega) xs) (V vnF (by omega) xs) (hWn _ (by omega))
    exact (add g1 (add g2 (V vκ (by omega) xs) (hWn _ (by omega))) (hWn _ (by omega))).mono
      (by omega)
  have dP := sr2lnkrtTuNx_frd F ⟨vFR.1, vFR.2⟩ gP h2 hMW (by omega)
  have gM := sr2lnkrtTuNx_ms (S := S) (PB := PB) (D := D) (ν := ν) ⟨vg.1, vg.2⟩ hwm hMW
    (by omega)
  have gJ1 := sr2lnkrtTuNx_j6 (S := S) (PB := PB) (D := D) (ν := ν) ⟨vg.1, vg.2⟩ hMW (by omega) 1
    (by omega)
  have hw := sr2lnkrtTuNx_ms_le (g := g) hwm hWm
  have := sr2lnkrtEdDt_t1 HT hMW rfl gM gJ1 dP hJ (F.dgD _ h2) hw
  refine this.mono ?_
  unfold sr2lnkrtTuNxE0T
  omega

/-- The time of an omitted-word mask word (`tD` the digit time). -/
def sr2lnkrtTuNxT1T (lW wm TT tD : ℕ) : ℕ := 15 * lW + 30 * wm + TT + tD + 500

set_option maxHeartbeats 4000000 in
/-- **The omitted-word mask word** `TE(6g+4, d, 2^{WM g} − 1)`; the digit expression `eD` is
judged at `env ++ [2^{WM g} − 1, 6g+4]` (e.g. `sr2lnkrexrDigL FT Λ (ℓ+2) (v lx) (2β+1)` for
targets, rule `Sr2lnkrexG.rDigL`). -/
theorem sr2lnkrtTuNx_t1 {Tab Meta WM : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W) {env : List ℕ}
    {ℓ lg g wm d tD : ℕ} {eD : Sr2lnkrexE} (hℓ : env.length = ℓ)
    (vg : lg < ℓ ∧ env.getD lg 0 = g) (hJ : 6 * g + 4 < J)
    (hwm : ∀ y ∈ WM, y ≤ wm) (hWm : 2 ^ wm ≤ Wm)
    (gD : Sr2lnkrexG W S PB D ν eD (env ++ [2 ^ WM.getD g 0 - 1, 6 * g + 4]) d tD) (hd : d ≤ Dm)
    (hM : 2 ^ wm + wm + WM.length + 6 * g + 12 ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuNxT1E Tab Meta WM ℓ lg eD) env
      (sr2lnkrtEdXTEv Tab Meta (6 * g + 4) d (2 ^ WM.getD g 0 - 1))
      (sr2lnkrtTuNxT1T WM.length wm (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) tD) := by
  subst hℓ
  have h2w : 1 ≤ 2 ^ wm := Nat.one_le_two_pow
  have gM := sr2lnkrtTuNx_ms (S := S) (PB := PB) (D := D) (ν := ν) ⟨vg.1, vg.2⟩ hwm hMW
    (by omega)
  have gJ := sr2lnkrtTuNx_j6 (S := S) (PB := PB) (D := D) (ν := ν) ⟨vg.1, vg.2⟩ hMW (by omega) 4
    (by omega) [2 ^ WM.getD g 0 - 1]
  have hw := sr2lnkrtTuNx_ms_le (g := g) hwm hWm
  set e3 := env ++ [2 ^ WM.getD g 0 - 1, 6 * g + 4, d] with he3
  have gT := sr2lnkrtEdX_teB (S := S) (PB := PB) (D := D) (ν := ν) (env := e3) HT hMW
    (ℓ := env.length + 3) (lj := env.length + 1) (ld := env.length + 2) (lw := env.length)
    (by simp [he3]) (by omega) (by omega) (by omega)
    (by rw [he3]; simpa using sr2lnkrexm_getD_app env [2 ^ WM.getD g 0 - 1, 6 * g + 4, d] 1)
    (by rw [he3]; simpa using sr2lnkrexm_getD_app env [2 ^ WM.getD g 0 - 1, 6 * g + 4, d] 2)
    (by rw [he3]; simpa using sr2lnkrexm_getD_app env [2 ^ WM.getD g 0 - 1, 6 * g + 4, d] 0)
    hJ hd hw
  rw [he3, show env ++ [2 ^ WM.getD g 0 - 1, 6 * g + 4, d] =
    env ++ [2 ^ WM.getD g 0 - 1] ++ [6 * g + 4] ++ [d] by simp] at gT
  rw [show env ++ [2 ^ WM.getD g 0 - 1, 6 * g + 4] =
    env ++ [2 ^ WM.getD g 0 - 1] ++ [6 * g + 4] by simp] at gD
  refine (lett gM (lett gJ (lett gD gT))).mono ?_
  unfold sr2lnkrtTuNxT1T
  omega

end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, edge writer: the receiver row as an expression (`ModSr2LayNestedKindRamEdXR`)

Prefix `sr2lnkrtEdX`. Item E7 (row half), generic.

**Staged block data** `Sr2lnkrtEdXBk` (reusable, e.g. by wTups with its own `DW`): block words
`ν (DW + 3β + k) = wd β k` (`β < nB`, `k < 3`) and frame digits `ν (FR + i) = dg i`
(`i < nB (nT + nF)`), both above the expression block and below `S`.

* `sr2lnkrtEdXdF`, `sr2lnkrtEdXdO`: the pure per-block decode values (E6) on staged data.
* `sr2lnkrtEdXRV i`: the row field at flat index `i` (`q = i % 2`, block `i / 2`):
  `DecF` for `q = 0`, `DecO` for `q = 1`. **`Sr2lnkrexG.sr2lnkrtEdX_fR`** (the field expression).
* `sr2lnkrtEdXR`: `Enc_{FV}(fields) + PV · vov` (levels `PV`, `vov`).
  **`Sr2lnkrexG.sr2lnkrtEdX_R`**: value `sr2itEncS (FV.bs …) (i ↦ RV i % bs[i]) + PV · vov`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- **Staged block data** at `DW` (words) and `FR` (digits). -/
structure Sr2lnkrtEdXBk (S PB D : ℕ) (ν : ℕ → ℤ) (FR DW nT nF nB : ℕ) (wd : ℕ → ℕ → ℕ)
    (dg : ℕ → ℕ) (Wm Dm : ℕ) : Prop where
  hFR : FR + nB * (nT + nF) ≤ PB ∨ PB + D ≤ FR
  hDW : DW + 3 * nB ≤ PB ∨ PB + D ≤ DW
  FRS : FR + nB * (nT + nF) ≤ S
  DWS : DW + 3 * nB ≤ S
  hwd : ∀ β < nB, ∀ k < 3, ν (DW + 3 * β + k) = wd β k
  hdg : ∀ i < nB * (nT + nF), ν (FR + i) = dg i
  wdW : ∀ β < nB, ∀ k < 3, wd β k ≤ Wm
  dgD : ∀ i < nB * (nT + nF), dg i ≤ Dm

/-- `DecF` of block `β` on staged data (group `β / Kc % G`). -/
def sr2lnkrtEdXdF (Tab Meta : List ℕ) (G Kc nT nF nB x κ : ℕ) (wd : ℕ → ℕ → ℕ) (dg : ℕ → ℕ)
    (β : ℕ) : ℕ :=
  sr2lnkrtEdXTEv Tab Meta (6 * (β / Kc % G) + 2) (dg (β * nT + x))
    (sr2lnkrtEdXTEv Tab Meta (6 * (β / Kc % G) + 3) (dg (nB * nT + (β * nF + κ))) (wd β 0))

/-- `DecO` of block `β` on staged data (`bsT` the tag radices). -/
def sr2lnkrtEdXdO (Tab Meta bsT : List ℕ) (G Kc x : ℕ) (wd : ℕ → ℕ → ℕ) (β : ℕ) : ℕ :=
  sr2lnkrtEdXTEv Tab Meta (6 * (β / Kc % G) + 5) (incSplitDigit bsT x (2 * β + 1)) (wd β 1)

/-- The row field at flat index `i`. -/
def sr2lnkrtEdXRV (Tab Meta bsT : List ℕ) (G Kc nT nF nB x κ : ℕ) (wd : ℕ → ℕ → ℕ)
    (dg : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i % 2 = 0 then sr2lnkrtEdXdF Tab Meta G Kc nT nF nB x κ wd dg (i / 2)
  else sr2lnkrtEdXdO Tab Meta bsT G Kc x wd (i / 2)

/-- The row field expression (index at level `ℓ`, environment length `ℓ + 1`). -/
def sr2lnkrtEdXRF (Tab Meta : List ℕ) (FT : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (ℓ lFR lDW lnT lnF lnB lx lκ : ℕ) : Sr2lnkrexE :=
  lett (.div (v ℓ) (c 2))
  (lett (sr2lnkrexmMd (ℓ + 2) (.div (v (ℓ + 1)) (v Λ.lK)) (c Λ.G))
  (.eq (sr2lnkrexmMd (ℓ + 3) (v ℓ) (c 2)) (c 0)
    (sr2lnkrtEdXDF Tab Meta (ℓ + 3) lFR lDW lnT lnF lnB lx lκ (ℓ + 1) (ℓ + 2))
    (sr2lnkrtEdXDO Tab Meta FT Λ (ℓ + 3) lDW lx (ℓ + 1) (ℓ + 2))))


/-- The time of a row field. -/
def sr2lnkrtEdXRFT (n TT TD : ℕ) : ℕ :=
  1000 + 120 * n + sr2lnkrtEdXDFT TT + sr2lnkrtEdXDOT TT TD

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}


end Sr2lnkrexG

/-- The time of the row. -/
def sr2lnkrtEdXRT (n lenV wmV Wm tv : ℕ) : ℕ := sr2lnkrexeTE n lenV wmV Wm tv + 100

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}


end Sr2lnkrexG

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
# Nested kind RAM, edge writer: donor scalars as expressions (`ModSr2LayNestedKindRamEdSt`)

Prefix `sr2lnkrtEdSt`.
* `sr2lnkrtEdStTgE`: the tag code `Γ.tag t a` (**`Sr2lnkrexG.sr2lnkrtEdSt_tg`**);
* `sr2lnkrtEdStTxE`: the compact tag index `Z.tagIx t a` (**`Sr2lnkrexG.sr2lnkrtEdSt_tx`**);
* `sr2lnkrtEdStFxE`: the compact family index `Z.famIx t a` (**`Sr2lnkrexG.sr2lnkrtEdSt_fx`**).
The pure bridges `sr2lnkrtEdSt_tg_eq`, `_tx_eq`, `_fx_eq` give the flat forms.
(`tagIx (tag a) = tagIx a` and `famIx (tag a) = famIx a`: the codes read fields `q ≤ 1` only.)
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-! ## 1. Pure bridges -/

theorem sr2lnkrtEdSt_ix {t G Kc nk j : ℕ} (hj : j < t * G * Kc * nk) (m : ℕ) :
    sr2lnklIx G Kc m (j / nk / Kc / G) (j / nk / Kc % G) (j / nk % Kc) (j % nk) =
      j / nk * m + j % nk := by
  obtain ⟨-, -, -, -, h⟩ := sr2lnkl_ix_surj hj
  have hnk : 0 < nk := Nat.pos_of_ne_zero fun h => by simp [h] at hj
  unfold sr2lnklIx at h ⊢
  set X := (j / nk / Kc / G * G + j / nk / Kc % G) * Kc + j / nk % Kc
  have hX : X = j / nk := by
    have := Nat.div_add_mod j nk
    have e : X * nk + j % nk = nk * (j / nk) + j % nk := by rw [h, this]
    have := Nat.add_right_cancel e
    rw [mul_comm] at this
    exact Nat.eq_of_mul_eq_mul_left hnk this
  rw [hX]

section Geo

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)

/-- The pool radix list. -/
abbrev sr2lnkrtEdStBA : List ℕ := sr2lnklBs t (sr2lnklG ent) Γ.Kc 5 Γ.rA

theorem sr2lnkrtEdSt_tg_eq (a : ℕ) :
    Γ.tag t a = sr2itEncS (sr2lnkrtEdStBA (Γ := Γ) t) fun i =>
      (if i % 5 < 2 then incSplitDigit (sr2lnkrtEdStBA (Γ := Γ) t) a i else 0) %
        (sr2lnkrtEdStBA (Γ := Γ) t).getD i 1 := by
  unfold Sr2lnklGeo.tag sr2lnklEnc
  refine sr2itEncS_congr _ fun j hj => ?_
  rw [sr2lnkl_bs_len] at hj
  rw [sr2lnkl_bs_getD_pos _ hj]
  unfold Sr2lnklGeo.af sr2lnklFld
  beta_reduce
  rw [sr2lnkrtEdSt_ix hj 5, Nat.div_add_mod' j 5]
  by_cases h : j % 5 < 2
  · rw [if_pos (by omega : j % 5 ≤ 1), if_pos h]
  · rw [if_neg (by omega : ¬ j % 5 ≤ 1), if_neg h]

theorem sr2lnkrtEdSt_af (a : ℕ) {j : ℕ} (hj : j < t * sr2lnklG ent * Γ.Kc * 2) {q : ℕ}
    (hq : q = j % 2) :
    Γ.af t a (j / 2 / Γ.Kc / sr2lnklG ent) (j / 2 / Γ.Kc % sr2lnklG ent) (j / 2 % Γ.Kc) q =
      incSplitDigit (sr2lnkrtEdStBA (Γ := Γ) t) a (j / 2 * 5 + j % 2) := by
  subst hq
  unfold Sr2lnklGeo.af sr2lnklFld
  rw [sr2lnkrtEdSt_ix hj 5]

theorem sr2lnkrtEdSt_tx_eq (a : ℕ) :
    Z.tagIx t a = sr2itEncS (sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Z.rT) fun i =>
      incSplitDigit (sr2lnkrtEdStBA (Γ := Γ) t) a (i / 2 * 5 + i % 2) %
        (sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Z.rT).getD i 1 := by
  unfold Sr2lnkdSplit.tagIx sr2lnklEnc
  refine sr2itEncS_congr _ fun j hj => ?_
  rw [sr2lnkl_bs_len] at hj
  rw [sr2lnkl_bs_getD_pos _ hj]
  beta_reduce
  rw [sr2lnkrtEdSt_af t a hj rfl]

theorem sr2lnkrtEdSt_fx_eq (a : ℕ) :
    Z.famIx t a = sr2itEncS (sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Z.rF) fun i =>
      incSplitDigit (sr2lnkrtEdStBA (Γ := Γ) t) a (i / 2 * 5 + i % 2) /
          2 ^ (if i % 2 = 0 then Z.hi (i / 2 / Γ.Kc % sr2lnklG ent)
            else Z.yi (i / 2 / Γ.Kc % sr2lnklG ent)) %
        (sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Z.rF).getD i 1 := by
  unfold Sr2lnkdSplit.famIx sr2lnklEnc
  refine sr2itEncS_congr _ fun j hj => ?_
  rw [sr2lnkl_bs_len] at hj
  rw [sr2lnkl_bs_getD_pos _ hj]
  beta_reduce
  by_cases h : j % 2 = 0
  · rw [if_pos h, if_pos h, sr2lnkrtEdSt_af t a hj h.symm]
  · rw [if_neg h, if_neg h, sr2lnkrtEdSt_af t a hj (by omega)]

end Geo

/-! ## 2. The expressions -/

/-- `i ↦ (i / 2)·5 + i % 2` (`i` at level `l`, environment length `ℓ`). -/
def sr2lnkrtEdStI25 (ℓ l : ℕ) : Sr2lnkrexE :=
  add (mul (Sr2lnkrexE.div (v l) (c 2)) (c 5)) (sr2lnkrexmMd ℓ (v l) (c 2))

/-- **The tag index of `a`** (level `la`, environment length `ℓ`). -/
def sr2lnkrtEdStTxE (FT FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ℓ la : ℕ) : Sr2lnkrexE :=
  sr2lnkrexeEnc FT Λ ℓ (sr2lnkrexrDigL FA Λ (ℓ + 1) (v la) (sr2lnkrtEdStI25 (ℓ + 2) ℓ))

/-- The word bound of the donor scalars. -/
def sr2lnkrtEdStM (nA nT Kc G t lA lT wm PA PT X : ℕ) : ℕ :=
  sr2lnkrexrB nA Kc G 5 lA wm + sr2lnkrexrB nT Kc G 2 lT wm + nA + nT + t * G * Kc + t * G + t +
    PA + PT + X + 8

/-- A digit of a family radix list is below `2 ^ wm` (widths `≤ wm`). -/
theorem sr2lnkrtEdSt_dig_wm {F : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {wm : ℕ}
    (hw : ∀ y ∈ F.wl, y ≤ wm) (t Kc : ℕ) (ks : ℕ → ℕ) (x i : ℕ) :
    incSplitDigit (F.bs Λ t Kc ks) x i ≤ 2 ^ wm := by
  have hbs : ∀ y ∈ F.bs Λ t Kc ks, y ≤ 2 ^ wm := by
    intro y hy
    unfold Sr2lnkrexrF.bs sr2lnklBs at hy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
    unfold sr2lnklR
    split_ifs
    · refine Nat.pow_le_pow_right (by norm_num) ?_
      unfold Sr2lnkrexrF.w
      generalize ((j : ℕ) / F.nk / Kc % Λ.G * F.nk + (j : ℕ) % F.nk) = k
      by_cases hk : k < F.wl.length
      · rw [List.getD_eq_getElem _ _ hk]; exact hw _ (List.getElem_mem hk)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
    · exact Nat.one_le_two_pow
  have hl : (F.bs Λ t Kc ks).getD i 1 ≤ 2 ^ wm := by
    by_cases hi : i < (F.bs Λ t Kc ks).length
    · rw [List.getD_eq_getElem _ _ hi]; exact hbs _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.one_le_two_pow
  have h1 : 1 ≤ (F.bs Λ t Kc ks).getD i 1 := Sr2lnkrexG.sr2lnkrexr_bs_pos t Kc ks i
  have := Nat.mod_lt (x / ((F.bs Λ t Kc ks).drop (i + 1)).prod) h1
  unfold incSplitDigit; omega

/-- The time of the tag index. -/
def sr2lnkrtEdStTxT (nT nA lA lT wm X PA : ℕ) : ℕ :=
  sr2lnkrexeTE nT lT wm (2 ^ wm) (415 + 30 * nT + sr2lnkrexeTDL X PA nA lA wm)

/-- `i ↦ i / 2 / Kc % G` (`i` at level `l`, `Kc` at `Λ.lK`, environment length `ℓ`). -/
def sr2lnkrtEdStGE (Λ : Sr2lnkrexrL) (ℓ l : ℕ) : Sr2lnkrexE :=
  sr2lnkrexmMd ℓ (Sr2lnkrexE.div (Sr2lnkrexE.div (v l) (c 2)) (v Λ.lK)) (c Λ.G)

/-- The shift table entry `HY[(i / 2 / Kc % G)·2 + i % 2]`. -/
def sr2lnkrtEdStHE (HY : List ℕ) (Λ : Sr2lnkrexrL) (ℓ l : ℕ) : Sr2lnkrexE :=
  tab HY (add (mul (sr2lnkrtEdStGE Λ ℓ l) (c 2)) (sr2lnkrexmMd ℓ (v l) (c 2)))

/-- The family field of flat index `i` (level `ℓ`, environment length `ℓ + 1`). -/
def sr2lnkrtEdStFvE (FA : Sr2lnkrexrF) (HY : List ℕ) (Λ : Sr2lnkrexrL) (ℓ la : ℕ) :
    Sr2lnkrexE :=
  sr2lnkrexmLdiv (ℓ + 1) (sr2lnkrexrDigL FA Λ (ℓ + 1) (v la) (sr2lnkrtEdStI25 (ℓ + 2) ℓ))
    (pow2 (sr2lnkrtEdStHE HY Λ (ℓ + 2) ℓ))

/-- **The family index of `a`** (level `la`, environment length `ℓ`; `HY[g·2 + q]` the shifts
`hi g`, `yi g`). -/
def sr2lnkrtEdStFxE (FT FA : Sr2lnkrexrF) (HY : List ℕ) (Λ : Sr2lnkrexrL) (ℓ la : ℕ) :
    Sr2lnkrexE :=
  sr2lnkrexeEnc FT Λ ℓ (sr2lnkrtEdStFvE FA HY Λ ℓ la)

/-- The per-field time of the family index. -/
def sr2lnkrtEdStFvT (nT X PA nA lA wm lH : ℕ) : ℕ :=
  3000 + 200 * nT + 30 * wm + 15 * lH + sr2lnkrexeTDL X PA nA lA wm + sr2lnkrexmLdT PA (2 ^ wm)

/-- The time of the family index. -/
def sr2lnkrtEdStFxT (nT nA lA lT wm X PA lH : ℕ) : ℕ :=
  sr2lnkrexeTE nT lT wm (2 ^ wm) (sr2lnkrtEdStFvT nT X PA nA lA wm lH)

/-- **The tag code of `a`** (level `la`, environment length `ℓ`): fields `q ≤ 1` kept. -/
def sr2lnkrtEdStTgE (FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ℓ la : ℕ) : Sr2lnkrexE :=
  sr2lnkrexeEnc FA Λ ℓ (Sr2lnkrexE.lt (sr2lnkrexmMd (ℓ + 1) (v ℓ) (c 5)) (c 2)
    (sr2lnkrexrDigL FA Λ (ℓ + 1) (v la) (v ℓ)) (c 0))

/-- The time of the tag code. -/
def sr2lnkrtEdStTgT (nA lA wm X PA : ℕ) : ℕ :=
  sr2lnkrexeTE nA lA wm (2 ^ wm) (1000 + 30 * nA + sr2lnkrexeTDL X PA nA lA wm)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lnkrtEdSt_i25 {env : List ℕ} {ℓ l i : ℕ} (hℓ : env.length = ℓ) (hl : l < ℓ)
    (vi : env.getD l 0 = i) (hW : ((5 * i + 8 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdStI25 ℓ l) env (i / 2 * 5 + i % 2) (400 + 30 * i) := by
  have hWn : ∀ a : ℕ, a ≤ 5 * i + 8 → (a : ℤ) ≤ W := fun a ha =>
    le_trans (by exact_mod_cast ha) hW
  have g1 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (hℓ ▸ hl) vi (hWn i (by omega))
  have g2 : Sr2lnkrexG W S PB D ν (.c 2) env 2 10 := c (hWn 2 (by omega))
  have g2' : Sr2lnkrexG W S PB D ν (.c 2) (env ++ [i]) 2 10 := c (hWn 2 (by omega))
  have g5 : Sr2lnkrexG W S PB D ν (.c 5) env 5 10 := c (hWn 5 (by omega))
  have gd := div g1 g2 (by norm_num) (hWn _ (by omega))
  have gm := mul gd g5 (hWn _ (by omega))
  have gr := md hℓ g1 g2' (by norm_num) (hWn _ (by omega))
  have ga := add gm gr (hWn _ (by omega))
  exact ga.mono (by unfold srDivNatSteps; omega)

set_option maxHeartbeats 4000000 in
/-- **The tag index of `a`**, flat form (see `sr2lnkrtEdSt_tx_eq`). -/
theorem sr2lnkrtEdSt_tx {FT FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} (hT : FT.nk = 2) (hA : FA.nk = 5)
    {env : List ℕ} {P t Kc : ℕ} {ks : ℕ → ℕ} (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks)
    {ℓ la a X wm : ℕ} (hℓ : env.length = ℓ) (hla : la < ℓ) (va : env.getD la 0 = a)
    (haX : a ≤ X) (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm)
    (hW : ((16 * sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t FA.wl.length
      FT.wl.length wm (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod X : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdStTxE FT FA Λ ℓ la) env
      (sr2itEncS (FT.bs Λ t Kc ks) fun i =>
        incSplitDigit (FA.bs Λ t Kc ks) a (i / 2 * 5 + i % 2) % (FT.bs Λ t Kc ks).getD i 1)
      (sr2lnkrtEdStTxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FT.wl.length wm X
        (FA.bs Λ t Kc ks).prod) := by
  obtain ⟨nkT, wlT⟩ := FT
  obtain ⟨nkA, wlA⟩ := FA
  obtain rfl : nkT = 2 := hT
  obtain rfl : nkA = 5 := hA
  dsimp only at hW hwA hwT ⊢
  have hWn : ∀ y : ℕ, y ≤ 16 * sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t
      wlA.length wlT.length wm (Sr2lnkrexrF.bs ⟨5, wlA⟩ Λ t Kc ks).prod
      (Sr2lnkrexrF.bs ⟨2, wlT⟩ Λ t Kc ks).prod X →
      (y : ℤ) ≤ W := fun y hy => le_trans (by exact_mod_cast hy) hW
  have oneA := sr2lnkrexe_bs_one (F := ⟨5, wlA⟩) (Λ := Λ) t Kc ks
  have hv : ∀ i < t * Λ.G * Kc * 2,
      Sr2lnkrexG W S PB D ν
        (sr2lnkrexrDigL ⟨5, wlA⟩ Λ (ℓ + 1) (.v la) (sr2lnkrtEdStI25 (ℓ + 2) ℓ))
        (env ++ [i]) (incSplitDigit (Sr2lnkrexrF.bs ⟨5, wlA⟩ Λ t Kc ks) a (i / 2 * 5 + i % 2))
        (415 + 30 * (t * Λ.G * Kc * 2) + sr2lnkrexeTDL X (Sr2lnkrexrF.bs ⟨5, wlA⟩ Λ t Kc ks).prod
          (t * Λ.G * Kc * 5) wlA.length wm) := fun i hi => by
    have l1 : (env ++ [i]).length = ℓ + 1 := by simp [hℓ]
    have gx := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [i]) (k := la)
      (by omega) (by rw [sr2lnkrexm_getD_left _ (by omega), va])
      (hWn a (by unfold sr2lnkrtEdStM; omega))
    have gi := sr2lnkrtEdSt_i25 (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := env ++ [i] ++ [a]) (ℓ := ℓ + 2) (l := ℓ) (i := i) (by simp [hℓ]) (by omega)
      (by rw [sr2lnkrexm_getD_left _ (by simp; omega)]; exact sr2lnkrexr_getD_last _ _ _ hℓ.symm)
      (hWn _ (by unfold sr2lnkrtEdStM; omega))
    have hd := rDigL (F := ⟨5, wlA⟩) (X := X) (H.app [i]) l1 gx gi haX (by dsimp only; omega)
      hwA (hWn _ (by dsimp only; unfold sr2lnkrtEdStM; omega))
    dsimp only at hd
    exact hd.mono (by omega)
  have hvV : ∀ i < t * Λ.G * Kc * 2,
      incSplitDigit (Sr2lnkrexrF.bs ⟨5, wlA⟩ Λ t Kc ks) a (i / 2 * 5 + i % 2) ≤
        2 ^ wm :=
    fun i _ => sr2lnkrtEdSt_dig_wm (F := ⟨5, wlA⟩) hwA t Kc ks a _
  have hE := rEnc (F := ⟨2, wlT⟩) (Λ := Λ) H hℓ hv hvV hwT (hWn _ (by
    dsimp only; unfold sr2lnkrtEdStM sr2lnkrexrB; omega))
  exact hE

theorem sr2lnkrtEdSt_ge {Λ : Sr2lnkrexrL} {env : List ℕ} {ℓ l i Kc : ℕ} (hℓ : env.length = ℓ)
    (hl : l < ℓ) (vi : env.getD l 0 = i) (hK : Λ.lK < ℓ) (vK : env.getD Λ.lK 0 = Kc)
    (hK0 : 1 ≤ Kc) (hG : 1 ≤ Λ.G) (hW : ((i + Kc + Λ.G + 8 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdStGE Λ ℓ l) env (i / 2 / Kc % Λ.G) (1000 + 90 * i) := by
  have hWn : ∀ a : ℕ, a ≤ i + Kc + Λ.G + 8 → (a : ℤ) ≤ W := fun a ha =>
    le_trans (by exact_mod_cast ha) hW
  have h1 : i / 2 ≤ i := Nat.div_le_self _ _
  have h2 : i / 2 / Kc ≤ i / 2 := Nat.div_le_self _ _
  have h3 : i / 2 / Kc / Λ.G ≤ i / 2 / Kc := Nat.div_le_self _ _
  have g1 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (hℓ ▸ hl) vi (hWn i (by omega))
  have g2 : Sr2lnkrexG W S PB D ν (.c 2) env 2 10 := c (hWn 2 (by omega))
  have gK := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (hℓ ▸ hK) vK (hWn Kc (by omega))
  have gd := div g1 g2 (by norm_num) (hWn _ (by omega))
  have gd2 := div gd gK hK0 (hWn _ (by omega))
  have gG : Sr2lnkrexG W S PB D ν (.c Λ.G) (env ++ [i / 2 / Kc]) Λ.G 10 :=
    c (hWn _ (by omega))
  have gm := md hℓ gd2 gG hG (hWn _ (by omega))
  exact gm.mono (by unfold srDivNatSteps; omega)

theorem sr2lnkrtEdSt_he {Λ : Sr2lnkrexrL} {HY : List ℕ} {env : List ℕ} {ℓ l i Kc : ℕ}
    (hℓ : env.length = ℓ) (hl : l < ℓ) (vi : env.getD l 0 = i) (hK : Λ.lK < ℓ)
    (vK : env.getD Λ.lK 0 = Kc) (hK0 : 1 ≤ Kc) (hG : 1 ≤ Λ.G)
    (hY : ∀ y ∈ HY, (y : ℤ) ≤ W) (hYl : (HY.length : ℤ) ≤ W)
    (hW : ((5 * i + Kc + 2 * Λ.G + 8 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdStHE HY Λ ℓ l) env
      (HY.getD (i / 2 / Kc % Λ.G * 2 + i % 2) 0) (1700 + 120 * i + 15 * HY.length) := by
  have hWn : ∀ a : ℕ, a ≤ 5 * i + Kc + 2 * Λ.G + 8 → (a : ℤ) ≤ W := fun a ha =>
    le_trans (by exact_mod_cast ha) hW
  have hg : i / 2 / Kc % Λ.G < Λ.G := Nat.mod_lt _ (by omega)
  have g0 := sr2lnkrtEdSt_ge (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hℓ hl vi hK vK hK0 hG
    (hWn _ (by omega))
  have g2 : Sr2lnkrexG W S PB D ν (.c 2) env 2 10 := c (hWn 2 (by omega))
  have g2' : Sr2lnkrexG W S PB D ν (.c 2) (env ++ [i]) 2 10 := c (hWn 2 (by omega))
  have g1 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (hℓ ▸ hl) vi (hWn i (by omega))
  have gm := mul g0 g2 (hWn _ (by omega))
  have gr := md hℓ g1 g2' (by norm_num) (hWn _ (by omega))
  have ga := add gm gr (hWn _ (by have := Nat.mod_lt i (show 0 < 2 by norm_num); omega))
  have gt := tab ga hY hYl
  exact gt.mono (by unfold srDivNatSteps; omega)

theorem sr2lnkrtEdSt_getD_le {l : List ℕ} {m : ℕ} (h : ∀ y ∈ l, y ≤ m) (k : ℕ) :
    l.getD k 0 ≤ m := by
  by_cases hk : k < l.length
  · rw [List.getD_eq_getElem _ _ hk]; exact h _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

set_option maxHeartbeats 4000000 in
/-- **The family index of `a`**, flat form (see `sr2lnkrtEdSt_fx_eq`). -/
theorem sr2lnkrtEdSt_fx {FT FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {HY : List ℕ} (hT : FT.nk = 2)
    (hA : FA.nk = 5) {env : List ℕ} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks)
    {ℓ la a X wm : ℕ} (hℓ : env.length = ℓ) (hla : la < ℓ) (va : env.getD la 0 = a)
    (haX : a ≤ X) (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm)
    (hwY : ∀ y ∈ HY, y ≤ wm)
    (hW : ((16 * (sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t FA.wl.length
      FT.wl.length wm (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod X + HY.length) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdStFxE FT FA HY Λ ℓ la) env
      (sr2itEncS (FT.bs Λ t Kc ks) fun i =>
        incSplitDigit (FA.bs Λ t Kc ks) a (i / 2 * 5 + i % 2) /
          2 ^ HY.getD (i / 2 / Kc % Λ.G * 2 + i % 2) 0 % (FT.bs Λ t Kc ks).getD i 1)
      (sr2lnkrtEdStFxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FT.wl.length wm X
        (FA.bs Λ t Kc ks).prod HY.length) := by
  obtain ⟨nkT, wlT⟩ := FT
  obtain ⟨nkA, wlA⟩ := FA
  obtain rfl : nkT = 2 := hT
  obtain rfl : nkA = 5 := hA
  dsimp only at hW hwA hwT ⊢
  have hWn : ∀ y : ℕ, y ≤ 16 * (sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t
      wlA.length wlT.length wm (Sr2lnkrexrF.bs ⟨5, wlA⟩ Λ t Kc ks).prod
      (Sr2lnkrexrF.bs ⟨2, wlT⟩ Λ t Kc ks).prod X + HY.length) →
      (y : ℤ) ≤ W := fun y hy => le_trans (by exact_mod_cast hy) hW
  have oneA := sr2lnkrexe_bs_one (F := ⟨5, wlA⟩) (Λ := Λ) t Kc ks
  have hp1 : 1 ≤ 2 ^ wm := Nat.one_le_two_pow
  have hK0 : 1 ≤ Kc := H.Kc0
  have hv : ∀ i < t * Λ.G * Kc * 2,
      Sr2lnkrexG W S PB D ν (sr2lnkrtEdStFvE ⟨5, wlA⟩ HY Λ ℓ la)
        (env ++ [i]) (incSplitDigit (Sr2lnkrexrF.bs ⟨5, wlA⟩ Λ t Kc ks) a (i / 2 * 5 + i % 2) /
          2 ^ HY.getD (i / 2 / Kc % Λ.G * 2 + i % 2) 0)
        (sr2lnkrtEdStFvT (t * Λ.G * Kc * 2) X (Sr2lnkrexrF.bs ⟨5, wlA⟩ Λ t Kc ks).prod
          (t * Λ.G * Kc * 5) wlA.length wm HY.length) := fun i hi => by
    have hG : 1 ≤ Λ.G := Nat.pos_of_ne_zero fun h => by simp [h] at hi
    have l1 : (env ++ [i]).length = ℓ + 1 := by simp [hℓ]
    have gx := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [i]) (k := la)
      (by omega) (by rw [sr2lnkrexm_getD_left _ (by omega), va])
      (hWn a (by unfold sr2lnkrtEdStM; omega))
    have gi := sr2lnkrtEdSt_i25 (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := env ++ [i] ++ [a]) (ℓ := ℓ + 2) (l := ℓ) (i := i) (by simp [hℓ]) (by omega)
      (by rw [sr2lnkrexm_getD_left _ (by simp; omega)]; exact sr2lnkrexr_getD_last _ _ _ hℓ.symm)
      (hWn _ (by unfold sr2lnkrtEdStM; omega))
    have hd := rDigL (F := ⟨5, wlA⟩) (X := X) (H.app [i]) l1 gx gi haX (by dsimp only; omega)
      hwA (hWn _ (by dsimp only; unfold sr2lnkrtEdStM; omega))
    dsimp only at hd
    set d := incSplitDigit (Sr2lnkrexrF.bs ⟨5, wlA⟩ Λ t Kc ks) a (i / 2 * 5 + i % 2) with hdd
    have hdle : d ≤ (Sr2lnkrexrF.bs ⟨5, wlA⟩ Λ t Kc ks).prod := sr2lnkretx_dig_le oneA a _
    have HH := (H.app [i]).app [d]
    have hwlt : wm < 2 ^ wm := Nat.lt_two_pow_self
    have he := sr2lnkrtEdSt_he (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (Λ := Λ) (HY := HY)
      (env := env ++ [i] ++ [d]) (ℓ := ℓ + 2) (l := ℓ) (i := i) (Kc := Kc) (by simp [hℓ])
      (by omega)
      (by rw [sr2lnkrexm_getD_left _ (by simp; omega)]; exact sr2lnkrexr_getD_last _ _ _ hℓ.symm)
      (by have := H.lK; omega) HH.vK hK0 hG
      (fun y hy => hWn y (by have := hwY y hy; unfold sr2lnkrtEdStM sr2lnkrexrB; omega))
      (hWn _ (by omega)) (hWn _ (by unfold sr2lnkrtEdStM sr2lnkrexrB; omega))
    set e := HY.getD (i / 2 / Kc % Λ.G * 2 + i % 2) 0 with hee
    have hew : e ≤ wm := sr2lnkrtEdSt_getD_le hwY _
    have h2e : 2 ^ e ≤ 2 ^ wm := Nat.pow_le_pow_right (by norm_num) hew
    have gp := pow2 he (hWn _ (by unfold sr2lnkrtEdStM sr2lnkrexrB; omega))
    have gq := ldiv l1 hd gp Nat.one_le_two_pow (hWn _ (by
      unfold sr2lnkrtEdStM sr2lnkrexrB; omega))
    have m1 := sr2lnkrexm_ldT_mono hdle h2e
    exact gq.mono (by unfold sr2lnkrtEdStFvT; omega)
  have hvV : ∀ i < t * Λ.G * Kc * 2,
      incSplitDigit (Sr2lnkrexrF.bs ⟨5, wlA⟩ Λ t Kc ks) a (i / 2 * 5 + i % 2) /
          2 ^ HY.getD (i / 2 / Kc % Λ.G * 2 + i % 2) 0 ≤
        2 ^ wm :=
    fun i _ => le_trans (Nat.div_le_self _ _) (sr2lnkrtEdSt_dig_wm (F := ⟨5, wlA⟩) hwA t Kc ks a _)
  exact rEnc (F := ⟨2, wlT⟩) (Λ := Λ) H hℓ hv hvV hwT (hWn _ (by
    dsimp only; unfold sr2lnkrtEdStM sr2lnkrexrB; omega))

set_option maxHeartbeats 4000000 in
/-- **The tag code of `a`**, flat form (see `sr2lnkrtEdSt_tg_eq`). -/
theorem sr2lnkrtEdSt_tg {FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} (hA : FA.nk = 5)
    {env : List ℕ} {P t Kc : ℕ} {ks : ℕ → ℕ} (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks)
    {ℓ la a X wm : ℕ} (hℓ : env.length = ℓ) (hla : la < ℓ) (va : env.getD la 0 = a)
    (haX : a ≤ X) (hwA : ∀ y ∈ FA.wl, y ≤ wm)
    (hW : ((16 * sr2lnkrtEdStM (t * Λ.G * Kc * 5) 0 Kc Λ.G t FA.wl.length 0 wm
      (FA.bs Λ t Kc ks).prod 0 X : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdStTgE FA Λ ℓ la) env
      (sr2itEncS (FA.bs Λ t Kc ks) fun i =>
        (if i % 5 < 2 then incSplitDigit (FA.bs Λ t Kc ks) a i else 0) %
          (FA.bs Λ t Kc ks).getD i 1)
      (sr2lnkrtEdStTgT (t * Λ.G * Kc * 5) FA.wl.length wm X (FA.bs Λ t Kc ks).prod) := by
  obtain ⟨nkA, wlA⟩ := FA
  obtain rfl : nkA = 5 := hA
  dsimp only at hW hwA ⊢
  have hWn : ∀ y : ℕ, y ≤ 16 * sr2lnkrtEdStM (t * Λ.G * Kc * 5) 0 Kc Λ.G t wlA.length 0 wm
      (Sr2lnkrexrF.bs ⟨5, wlA⟩ Λ t Kc ks).prod 0 X → (y : ℤ) ≤ W :=
    fun y hy => le_trans (by exact_mod_cast hy) hW
  have oneA := sr2lnkrexe_bs_one (F := ⟨5, wlA⟩) (Λ := Λ) t Kc ks
  have hv : ∀ i < t * Λ.G * Kc * 5,
      Sr2lnkrexG W S PB D ν (Sr2lnkrexE.lt (sr2lnkrexmMd (ℓ + 1) (.v ℓ) (.c 5)) (.c 2)
          (sr2lnkrexrDigL ⟨5, wlA⟩ Λ (ℓ + 1) (.v la) (.v ℓ)) (.c 0))
        (env ++ [i]) (if i % 5 < 2 then incSplitDigit (Sr2lnkrexrF.bs ⟨5, wlA⟩ Λ t Kc ks) a i else 0)
        (1000 + 30 * (t * Λ.G * Kc * 5) + sr2lnkrexeTDL X (Sr2lnkrexrF.bs ⟨5, wlA⟩ Λ t Kc ks).prod
          (t * Λ.G * Kc * 5) wlA.length wm) := fun i hi => by
    have l1 : (env ++ [i]).length = ℓ + 1 := by simp [hℓ]
    have gi := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [i]) (k := ℓ)
      (by omega) (sr2lnkrexr_getD_last _ _ _ hℓ.symm) (hWn i (by unfold sr2lnkrtEdStM; omega))
    have g5 : Sr2lnkrexG W S PB D ν (.c 5) (env ++ [i] ++ [i]) 5 10 :=
      c (hWn 5 (by unfold sr2lnkrtEdStM; omega))
    have g2 : Sr2lnkrexG W S PB D ν (.c 2) (env ++ [i]) 2 10 :=
      c (hWn 2 (by unfold sr2lnkrtEdStM; omega))
    have g0 : Sr2lnkrexG W S PB D ν (.c 0) (env ++ [i]) 0 10 := c (hWn 0 (by omega))
    have gm := md l1 gi g5 (by norm_num) (hWn _ (by unfold sr2lnkrtEdStM; omega))
    have gx := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [i]) (k := la)
      (by omega) (by rw [sr2lnkrexm_getD_left _ (by omega), va])
      (hWn a (by unfold sr2lnkrtEdStM; omega))
    have gi2 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [i] ++ [a])
      (k := ℓ) (by simp; omega)
      (by rw [sr2lnkrexm_getD_left _ (by simp; omega)]; exact sr2lnkrexr_getD_last _ _ _ hℓ.symm)
      (hWn i (by unfold sr2lnkrtEdStM; omega))
    have hd := rDigL (F := ⟨5, wlA⟩) (X := X) (H.app [i]) l1 gx gi2 haX (by dsimp only; omega)
      hwA (hWn _ (by dsimp only; unfold sr2lnkrtEdStM; omega))
    dsimp only at hd
    have gl := lt gm g2 (fun _ => hd) (fun _ => g0)
    exact gl.mono (by unfold srDivNatSteps; have := Nat.div_le_self i 5; omega)
  have hvV : ∀ i < t * Λ.G * Kc * 5,
      (if i % 5 < 2 then incSplitDigit (Sr2lnkrexrF.bs ⟨5, wlA⟩ Λ t Kc ks) a i else 0) ≤
        2 ^ wm := fun i _ => by
    split_ifs
    · exact sr2lnkrtEdSt_dig_wm (F := ⟨5, wlA⟩) hwA t Kc ks a _
    · exact Nat.zero_le _
  exact rEnc (F := ⟨5, wlA⟩) (Λ := Λ) H hℓ hv hvV hwA (hWn _ (by
    dsimp only; unfold sr2lnkrtEdStM sr2lnkrexrB; omega))

end Sr2lnkrexG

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
# Nested kind RAM, edge writer: position decode for the masks (`ModSr2LayNestedKindRamEdXM`)

Prefix `sr2lnkrtEdX`. A position `p = (β·3 + k)·Wn + i` with `β = (s·G + g)·Kc + c`
(`nktPos`) is decoded by six `lett`s:
`i = p % Wn, b = p / Wn, k = b % 3, β = b / 3, c = β % Kc, g = β / Kc % G`,
at levels `ℓ+1 … ℓ+6` (the position at level `ℓ`). **`Sr2lnkrexG.sr2lnkrtEdX_pd`**: a body judged
on the decoded environment gives the whole.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- The position decode prelude around `body` (position at level `ℓ`, `Kc` at level `lK`). -/
def sr2lnkrtEdXPD (Wn G ℓ lK : ℕ) (body : Sr2lnkrexE) : Sr2lnkrexE :=
  lett (sr2lnkrexmMd (ℓ + 1) (v ℓ) (c Wn))
  (lett (.div (v ℓ) (c Wn))
  (lett (sr2lnkrexmMd (ℓ + 3) (v (ℓ + 2)) (c 3))
  (lett (.div (v (ℓ + 2)) (c 3))
  (lett (sr2lnkrexmMd (ℓ + 5) (v (ℓ + 4)) (v lK))
  (lett (sr2lnkrexmMd (ℓ + 6) (.div (v (ℓ + 4)) (v lK)) (c G)) body)))))

/-- The decoded environment. -/
def sr2lnkrtEdXPDE (Wn G Kc p : ℕ) : List ℕ :=
  [p % Wn, p / Wn, p / Wn % 3, p / Wn / 3, p / Wn / 3 % Kc, p / Wn / 3 / Kc % G]

/-- The prelude time. -/
def sr2lnkrtEdXPDT (p : ℕ) : ℕ := 3000 + 300 * p

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

set_option maxHeartbeats 4000000 in
/-- **The position decode.** -/
theorem sr2lnkrtEdX_pd {M Wn G Kc ℓ lK p : ℕ} {body : Sr2lnkrexE} {val tb : ℕ}
    (hMW : (M : ℤ) ≤ W) (hℓ : env.length = ℓ + 1) (vp : env.getD ℓ 0 = p)
    (vK : lK < ℓ ∧ env.getD lK 0 = Kc) (hK : 1 ≤ Kc) (hG : 1 ≤ G) (hWn : 1 ≤ Wn)
    (hV : p + Wn + Kc + G + 4 ≤ M)
    (hB : Sr2lnkrexG W S PB D ν body (env ++ sr2lnkrtEdXPDE Wn G Kc p) val tb) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdXPD Wn G ℓ lK body) env val (tb + sr2lnkrtEdXPDT p) := by
  have hWn' : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  set i := p % Wn
  set b := p / Wn
  set k := b % 3
  set β := b / 3
  set cc := β % Kc
  set g := β / Kc % G
  have hb : b ≤ p := Nat.div_le_self _ _
  have hβ : β ≤ b := Nat.div_le_self _ _
  have hq : β / Kc ≤ β := Nat.div_le_self _ _
  have hi : i < Wn := Nat.mod_lt _ (by omega)
  have hk : k < 3 := Nat.mod_lt _ (by omega)
  have hc : cc < Kc := Nat.mod_lt _ (by omega)
  have hg : g < G := Nat.mod_lt _ (by omega)
  -- environments
  have gl : ∀ (e : List ℕ) (y : ℕ) {k' z : ℕ}, k' < e.length → e.getD k' 0 = z →
      k' < (e ++ [y]).length ∧ (e ++ [y]).getD k' 0 = z := fun e y _ _ h1 h2 =>
    sr2lnkrtEdX_gl [y] h1 h2
  have gp : ℓ < env.length ∧ env.getD ℓ 0 = p := ⟨by omega, vp⟩
  -- level ℓ+1: i
  have t1 := md (ℓ := ℓ + 1) hℓ (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW gp
    (by omega)) (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [p])
      (n := Wn) hMW (by omega)) hWn (hWn' (p + Wn + 1) (by omega))
  set e1 := env ++ [i]
  have l1 : e1.length = ℓ + 2 := by simp [e1, hℓ]
  have gp1 := gl env i gp.1 gp.2
  -- level ℓ+2: b
  have t2 : Sr2lnkrexG W S PB D ν (.div (.v ℓ) (.c Wn)) e1 b (50 + srDivNatSteps p Wn) :=
    (Sr2lnkrexG.div (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW gp1 (by omega))
      (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := Wn) hMW (by omega)) hWn
      (hWn' (p + Wn + 1) (by omega))).mono (by omega)
  set e2 := e1 ++ [b]
  have l2 : e2.length = ℓ + 3 := by simp [e2, l1]
  have gb2 : ℓ + 2 < e2.length ∧ e2.getD (ℓ + 2) 0 = b := by
    have h := sr2lnkrtEdX_glast e1 b; rw [l1] at h; exact ⟨by omega, h.2⟩
  -- level ℓ+3: k
  have t3 := md (ℓ := ℓ + 3) l2 (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW gb2
    (by omega)) (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := e2 ++ [b])
      (n := 3) hMW (by omega)) (by norm_num) (hWn' (b + 3 + 1) (by omega))
  set e3 := e2 ++ [k]
  have l3 : e3.length = ℓ + 4 := by simp [e3, l2]
  have gb3 := gl e2 k gb2.1 gb2.2
  -- level ℓ+4: β
  have t4 : Sr2lnkrexG W S PB D ν (.div (.v (ℓ + 2)) (.c 3)) e3 β (50 + srDivNatSteps b 3) :=
    (Sr2lnkrexG.div (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW gb3 (by omega))
      (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 3) hMW (by omega))
      (by norm_num) (hWn' (b + 3 + 1) (by omega))).mono (by omega)
  set e4 := e3 ++ [β]
  have l4 : e4.length = ℓ + 5 := by simp [e4, l3]
  have gβ4 : ℓ + 4 < e4.length ∧ e4.getD (ℓ + 4) 0 = β := by
    have h := sr2lnkrtEdX_glast e3 β; rw [l3] at h; exact ⟨by omega, h.2⟩
  have gK4 : lK < e4.length ∧ e4.getD lK 0 = Kc := by
    have h1 := gl env i (by omega) vK.2
    have h2 := gl e1 b h1.1 h1.2
    have h3 := gl e2 k h2.1 h2.2
    exact gl e3 β h3.1 h3.2
  -- level ℓ+5: c
  have t5 := md (ℓ := ℓ + 5) l4 (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW gβ4
    (by omega)) (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) (env := e4 ++ [β]) hMW
      (gl e4 β gK4.1 gK4.2) (by omega)) hK (hWn' (β + Kc + 1) (by omega))
  set e5 := e4 ++ [cc]
  have l5 : e5.length = ℓ + 6 := by simp [e5, l4]
  have gβ5 := gl e4 cc gβ4.1 gβ4.2
  have gK5 := gl e4 cc gK4.1 gK4.2
  -- level ℓ+6: g
  have tq : Sr2lnkrexG W S PB D ν (.div (.v (ℓ + 4)) (.v lK)) e5 (β / Kc)
      (55 + srDivNatSteps β Kc) :=
    (Sr2lnkrexG.div (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW gβ5 (by omega))
      (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW gK5 (by omega)) hK
      (hWn' (β + Kc + 1) (by omega))).mono (by omega)
  have t6 := md (ℓ := ℓ + 6) l5 tq (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν)
    (env := e5 ++ [β / Kc]) (n := G) hMW (by omega)) hG (hWn' (β / Kc + G + 1) (by omega))
  have hE : e5 ++ [g] = env ++ sr2lnkrtEdXPDE Wn G Kc p := by
    simp [e5, e4, e3, e2, e1, sr2lnkrtEdXPDE, i, b, k, β, cc, g]
  rw [← hE] at hB
  have all := lett t1 (lett t2 (lett t3 (lett t4 (lett t5 (lett t6 hB)))))
  refine all.mono ?_
  have d1 := sr2lnkrexr_divs p Wn
  have d2 := sr2lnkrexr_divs b 3
  have d3 := sr2lnkrexr_divs β Kc
  have d4 := sr2lnkrexr_divs (β / Kc) G
  unfold sr2lnkrtEdXPDT
  omega

/-- The block's `ks g` read, judged at a decoded environment. -/
theorem sr2lnkrtEdX_ksrd {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {M lg g : ℕ} (hMW : (M : ℤ) ≤ W)
    (vg : lg < env.length ∧ env.getD lg 0 = g) (hg : g < Λ.G) (hKM : Kc ≤ M) :
    Sr2lnkrexG W S PB D ν (.ld (.add (.v Λ.lP) (.add (.c Λ.kOff) (.v lg)))) env (ks g) 200 := by
  have hSW := H.SW
  have hPS : P + Λ.kOff + Λ.G ≤ S := H.kS
  have hWS : ∀ a : ℕ, a ≤ S → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hSW
  have vP := vat (S := S) (PB := PB) (D := D) (ν := ν) H.lP H.vP (hWS P (by omega))
  have vgg := vat (S := S) (PB := PB) (D := D) (ν := ν) vg.1 vg.2 (hWS g (by omega))
  have addr := add vP (add (Sr2lnkrexG.c (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (hWS Λ.kOff (by omega))) vgg (hWS _ (by omega)))
    (hWS _ (by omega))
  exact (ldv addr (by omega) (Or.inr (by have := H.kB; omega)) (H.hks g hg)
    (le_trans (by exact_mod_cast (H.ksle g hg).trans hKM) hMW)).mono (by omega)

end Sr2lnkrexG

/-! ## The real-position mask -/





namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}


end Sr2lnkrexG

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
# Nested kind RAM, wTups front end: the target and envelope masks (`ModSr2LayNestedKindRamTuNxM`)

Prefix `sr2lnkrtTuNx`. Generic half (values in `TEv` form;
the bridges to `nktIsT` / `sr2lnktIsE` are in ModSr2LayNestedKindRamTuNxMb).

A mask at position `p` (level `lp`) runs the EdX position decode `sr2lnkrtEdXPD` (levels
`lp+1 … lp+6` = `i, b, k, β, c, g`) and then the body `sr2lnkrtTuNxMkB Λ lp e0 e1`:
`c < ks g ? (k = 0 ? bit_i(e0) : k = 1 ? bit_i(e1) : 0) : 0`, with the mask words
`e0` (fixed word) and `e1` (omitted word) judged at the decoded environment.
**`Sr2lnkrexG.sr2lnkrtTuNx_mk`** (value `sr2lnkrtTuNxMkV`).

Mask words (levels at the decoded environment):
* targets of `λ` (`x = tagIx λ`, `κ = famIx λ`, `a` a pool word with `tag a = λ`):
  `sr2lnkrtTuNxT0E` = `TE(6g+1, dφ(κ), TE(6g+0, dι(x), 2^{fT g} − 1))`,
  `sr2lnkrtTuNxT1E` = `TE(6g+4, af(a, 5β+1), 2^{oT g} − 1)`;
* the full envelope of family `κ'`:
  `sr2lnkrtTuNxE0E` = `TE(6g+1, dφ(κ'), 2^{fT g + bW g} − 1)`,
  `sr2lnkrtTuNxE1E` = `TE(6g+4, rF-digit(κ', 2β+1) · 2^{yi g}, 2^{oT g + oi g} − 1)`.
Rules **`Sr2lnkrexG.sr2lnkrtTuNx_t0`**, `_t1`, `_e0`, `_e1`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-! ## 1. The mask body -/

/-- The mask body (decoded environment of length `lp + 7`). -/
def sr2lnkrtTuNxMkB (Λ : Sr2lnkrexrL) (lp : ℕ) (e0 e1 : Sr2lnkrexE) : Sr2lnkrexE :=
  .lt (v (lp + 5)) (ld (add (v Λ.lP) (add (c Λ.kOff) (v (lp + 6)))))
    (.eq (v (lp + 3)) (c 0) (lett e0 (sr2lnkrtEdXBt (lp + 8) (lp + 7) (lp + 1)))
      (.eq (v (lp + 3)) (c 1) (lett e1 (sr2lnkrtEdXBt (lp + 8) (lp + 7) (lp + 1))) (c 0)))
    (c 0)

/-- **The mask** at position level `lp` (environment length `lp + 1`). -/
def sr2lnkrtTuNxMk (Λ : Sr2lnkrexrL) (Wn lp : ℕ) (e0 e1 : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lnkrtEdXPD Wn Λ.G lp Λ.lK (sr2lnkrtTuNxMkB Λ lp e0 e1)

/-- Its value. -/
def sr2lnkrtTuNxMkV (ks : ℕ → ℕ) (Wn G Kc p w0 w1 : ℕ) : ℕ :=
  if p / Wn / 3 % Kc < ks (p / Wn / 3 / Kc % G) then
    (if p / Wn % 3 = 0 then w0 / 2 ^ (p % Wn) % 2
      else if p / Wn % 3 = 1 then w1 / 2 ^ (p % Wn) % 2 else 0)
  else 0

/-- Its time. -/
def sr2lnkrtTuNxMkT (t0 t1 Wm Wn m : ℕ) : ℕ :=
  t0 + t1 + 2 * (500 + 30 * Wn + sr2lnkrexmLdT Wm (2 ^ Wn) + sr2lnkrexmLdT Wm 2) + 600 +
    sr2lnkrtEdXPDT m

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

set_option maxHeartbeats 4000000 in
/-- **The mask rule.** -/
theorem sr2lnkrtTuNx_mk {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {M Wn lp p m Wm w0 w1 t0 t1 : ℕ}
    {e0 e1 : Sr2lnkrexE} (hMW : (M : ℤ) ≤ W) (hℓ : env.length = lp + 1)
    (vp : env.getD lp 0 = p) (hpm : p ≤ m) (hlK : Λ.lK < lp) (hG : 1 ≤ Λ.G) (hWn : 1 ≤ Wn)
    (hV : p + Wn + Kc + 3 * Λ.G + 16 * (Wm + 2 ^ Wn + 4) + Wn + 8 ≤ M)
    (g0 : Sr2lnkrexG W S PB D ν e0 (env ++ sr2lnkrtEdXPDE Wn Λ.G Kc p) w0 t0)
    (g1 : Sr2lnkrexG W S PB D ν e1 (env ++ sr2lnkrtEdXPDE Wn Λ.G Kc p) w1 t1)
    (hw0 : w0 ≤ Wm) (hw1 : w1 ≤ Wm) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuNxMk Λ Wn lp e0 e1) env
      (sr2lnkrtTuNxMkV ks Wn Λ.G Kc p w0 w1) (sr2lnkrtTuNxMkT t0 t1 Wm Wn m) := by
  have hK := H.Kc0
  have hWn' : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  set e := env ++ sr2lnkrtEdXPDE Wn Λ.G Kc p with he
  have le : e.length = lp + 7 := by simp [e, sr2lnkrtEdXPDE, hℓ]
  have gat : ∀ j : Fin 6, e.getD (lp + 1 + j) 0 = (sr2lnkrtEdXPDE Wn Λ.G Kc p).getD j 0 := by
    intro j
    rw [he, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    rw [List.getD_eq_getElem?_getD]; congr 2; omega
  have g1' : e.getD (lp + 1) 0 = p % Wn := gat 0
  have g3 : e.getD (lp + 3) 0 = p / Wn % 3 := gat 2
  have g5 : e.getD (lp + 5) 0 = p / Wn / 3 % Kc := gat 4
  have g6 : e.getD (lp + 6) 0 = p / Wn / 3 / Kc % Λ.G := gat 5
  have hb : p / Wn ≤ p := Nat.div_le_self _ _
  have hk : p / Wn % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hc : p / Wn / 3 % Kc < Kc := Nat.mod_lt _ (by omega)
  have hgG : p / Wn / 3 / Kc % Λ.G < Λ.G := Nat.mod_lt _ (by omega)
  have hi : p % Wn < Wn := Nat.mod_lt _ (by omega)
  have hiW : 2 ^ (p % Wn) ≤ 2 ^ Wn := Nat.pow_le_pow_right (by norm_num) hi.le
  have He := H.app (sr2lnkrtEdXPDE Wn Λ.G Kc p)
  have tks := sr2lnkrtEdX_ksrd He hMW ⟨by simp [sr2lnkrtEdXPDE, hℓ], g6⟩ hgG (by omega)
  have tc := vat (S := S) (PB := PB) (D := D) (ν := ν) (by omega : lp + 5 < e.length) g5
    (hWn' _ (by omega))
  have tk := vat (S := S) (PB := PB) (D := D) (ν := ν) (by omega : lp + 3 < e.length) g3
    (hWn' _ (by omega))
  have c0 := Sr2lnkrexG.c (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (n := 0)
    (hWn' 0 (by omega))
  have c1 := Sr2lnkrexG.c (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (n := 1)
    (hWn' 1 (by omega))
  -- the bit of a word `w` judged at `e`
  have hbit : ∀ {ew : Sr2lnkrexE} {w tw : ℕ}, Sr2lnkrexG W S PB D ν ew e w tw → w ≤ Wm →
      Sr2lnkrexG W S PB D ν (.lett ew (sr2lnkrtEdXBt (lp + 8) (lp + 7) (lp + 1))) e
        (w / 2 ^ (p % Wn) % 2)
        (tw + (500 + 30 * Wn + sr2lnkrexmLdT Wm (2 ^ Wn) + sr2lnkrexmLdT Wm 2) + 15) := by
    intro ew w tw gw hwm
    have hb := sr2lnkrtEdX_bt (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := e ++ [w]) (ℓ := lp + 8) (lw := lp + 7) (li := lp + 1) (w := w) (i := p % Wn)
      (M := M) (by simp [le]) (by omega) (by omega)
      (by rw [← le, ← Nat.add_zero e.length, sr2lnkrexm_getD_app]; rfl)
      (by rw [sr2lnkrexm_getD_left _ (by omega)]; exact g1') hMW (by omega)
    refine (lett gw hb).mono ?_
    unfold sr2lnkrtEdXBtT
    have := sr2lnkrexm_ldT_mono hwm hiW
    have := sr2lnkrexm_ldT_mono hwm (le_refl 2)
    omega
  have b0 := hbit g0 hw0
  have b1 := hbit g1 hw1
  have body := Sr2lnkrexG.lt tc tks
    (fun _ => Sr2lnkrexG.eq tk c0 (fun _ => b0)
      (fun _ => Sr2lnkrexG.eq tk c1 (fun _ => b1) (fun _ => c0)))
    (fun _ => c0)
  have all := sr2lnkrtEdX_pd (S := S) (PB := PB) (D := D) (ν := ν) hMW hℓ vp
    ⟨hlK, H.vK⟩ hK hG hWn (by omega) body
  refine all.mono ?_
  unfold sr2lnkrtTuNxMkT sr2lnkrtEdXPDT
  simp only [max_def]
  split_ifs <;> omega

end Sr2lnkrexG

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
# Nested kind RAM, wTups front end: the mask builder form (`ModSr2LayNestedKindRamTuNxMr`)

Prefix `sr2lnkrtTuNx`. Generic.
**`Sr2lnkrexG.sr2lnkrtTuNx_mkB`**: the mask `sr2lnkrtTuNxMk` in the builder form
`Sr2lnkrtTuNxB` (every extension `env ++ xs ++ [p]`, `p < m`), from the two mask-word rules at the
decoded environment `env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn G Kc p`. The word expressions
`e0 e1 : ℕ → Sr2lnkrexE` may depend on the position level `lp = env.length + xs.length`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The mask as a position builder.** -/
theorem sr2lnkrtTuNx_mkB {Λ : Sr2lnkrexrL} {env : List ℕ} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {M Wn m Wm t0 t1 : ℕ}
    {e0 e1 : ℕ → Sr2lnkrexE} {w0 w1 : ℕ → ℕ} (hMW : (M : ℤ) ≤ W)
    (hlK : Λ.lK < env.length) (hG : 1 ≤ Λ.G) (hWn : 1 ≤ Wn) (hmM : m ≤ M)
    (hV : m + Wn + Kc + 3 * Λ.G + 16 * (Wm + 2 ^ Wn + 4) + Wn + 8 ≤ M)
    (g0 : ∀ xs : List ℕ, ∀ p < m, Sr2lnkrexG W S PB D ν (e0 (env.length + xs.length))
      (env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn Λ.G Kc p) (w0 p) t0)
    (g1 : ∀ xs : List ℕ, ∀ p < m, Sr2lnkrexG W S PB D ν (e1 (env.length + xs.length))
      (env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn Λ.G Kc p) (w1 p) t1)
    (hw0 : ∀ p < m, w0 p ≤ Wm) (hw1 : ∀ p < m, w1 p ≤ Wm) :
    Sr2lnkrtTuNxB W S PB D ν
      (fun _ lp => sr2lnkrtTuNxMk Λ Wn lp (e0 (lp)) (e1 lp)) env m
      (fun p => sr2lnkrtTuNxMkV ks Wn Λ.G Kc p (w0 p) (w1 p))
      (sr2lnkrtTuNxMkT t0 t1 Wm Wn m) := by
  intro xs p hp
  have Hx := H.app (xs ++ [p])
  rw [← List.append_assoc] at Hx
  have vp : (env ++ xs ++ [p]).getD (env ++ xs).length 0 = p := by
    have := sr2lnkrexm_getD_app (env ++ xs) [p] 0
    simpa using this
  have := sr2lnkrtTuNx_mk (m := m) (Wm := Wm) (w0 := w0 p) (w1 := w1 p) (t0 := t0) (t1 := t1)
    (e0 := e0 (env.length + xs.length)) (e1 := e1 (env.length + xs.length)) Hx hMW (by simp <;> omega)
    vp (by omega) (by simp <;> omega) hG hWn (by omega) (g0 xs p hp) (g1 xs p hp) (hw0 p hp)
    (hw1 p hp)
  simpa using this

end Sr2lnkrexG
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
# Nested kind RAM, wTups front end: the mask words at the decoded environment (`ModSr2LayNestedKindRamTuNxWd`)

Prefix `sr2lnkrtTuNx`. Generic.
`E = env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn G Kc p`, `lp = env.length + xs.length`:
the decoded levels `lp + 1 … lp + 6` hold `i, b, k, β, c, g`, and the levels below
`env.length` are those of `env`.
* `sr2lnkrtTuNxWd_dec`, `_pre`: level lookups in `E`.
* **`Sr2lnkrexG.sr2lnkrtTuNxWd_t0`**: the target fixed word at `E` (`β` at `lp + 4`, `g` at `lp + 6`).
* **`Sr2lnkrexG.sr2lnkrtTuNxWd_e0`**: the envelope fixed word at `E`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

theorem sr2lnkrtTuNxWd_len (env xs : List ℕ) (p Wn G Kc : ℕ) :
    (env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn G Kc p).length = env.length + xs.length + 7 := by
  simp [sr2lnkrtEdXPDE]; omega

theorem sr2lnkrtTuNxWd_dec (env xs : List ℕ) (p Wn G Kc : ℕ) (j : ℕ) :
    (env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn G Kc p).getD (env.length + xs.length + 1 + j) 0 =
      (sr2lnkrtEdXPDE Wn G Kc p).getD j 0 := by
  have := sr2lnkrexm_getD_app (env ++ xs ++ [p]) (sr2lnkrtEdXPDE Wn G Kc p) j
  simpa [Nat.add_assoc] using this

theorem sr2lnkrtTuNxWd_pre (env xs : List ℕ) (p Wn G Kc : ℕ) {l : ℕ} (hl : l < env.length) :
    (env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn G Kc p).getD l 0 = env.getD l 0 := by
  rw [sr2lnkrexm_getD_left _ (by simp; omega), sr2lnkrexm_getD_left _ (by simp; omega),
    sr2lnkrexm_getD_left _ hl]

theorem sr2lnkrtTuNxWd_beta (env xs : List ℕ) (p Wn G Kc : ℕ) :
    (env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn G Kc p).getD (env.length + xs.length + 4) 0 =
      p / Wn / 3 := by
  have := sr2lnkrtTuNxWd_dec env xs p Wn G Kc 3
  simpa [sr2lnkrtEdXPDE] using this

theorem sr2lnkrtTuNxWd_g (env xs : List ℕ) (p Wn G Kc : ℕ) :
    (env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn G Kc p).getD (env.length + xs.length + 6) 0 =
      p / Wn / 3 / Kc % G := by
  have := sr2lnkrtTuNxWd_dec env xs p Wn G Kc 5
  simpa [sr2lnkrtEdXPDE] using this

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}



set_option maxHeartbeats 4000000 in
/-- **The target digit `DigL_FT(x, 2β + 1)` at the decoded environment** (judged at
`E ++ [a, b]`, the shape needed by `sr2lnkrtTuNx_t1`). -/
theorem sr2lnkrtTuNxWd_dig {FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {env xs : List ℕ} {P t Kc : ℕ}
    {ks : ℕ → ℕ} (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {p Wn lx x a b nB M X wm : ℕ}
    (hMW : (M : ℤ) ≤ W) (hnk : FT.nk = 2) (hnB : nB = t * Λ.G * Kc) (hβ : p / Wn / 3 < nB)
    (vx : lx < env.length ∧ env.getD lx 0 = x) (hxX : x ≤ X) (hxM : x ≤ M) (hbM : 2 * nB + 1 ≤ M)
    (hMc : 2 ≤ M) (hwl : ∀ y ∈ FT.wl, y ≤ wm)
    (hWD : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * FT.nk) Kc Λ.G FT.nk FT.wl.length wm +
      t * Λ.G * Kc * FT.nk + t * Λ.G * Kc + t * Λ.G + t + (FT.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ)
        ≤ W) :
    Sr2lnkrexG W S PB D ν
      (sr2lnkrexrDigL FT Λ (env.length + xs.length + 9) (.v lx)
        (.add (.mul (.c 2) (.v (env.length + xs.length + 4))) (.c 1)))
      (env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn Λ.G Kc p ++ [a, b])
      (incSplitDigit (FT.bs Λ t Kc ks) x (2 * (p / Wn / 3) + 1))
      (15 + 80 + sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk) FT.wl.length wm) := by
  have hKm := H.Kc0
  have hWn : ∀ q : ℕ, q ≤ M → (q : ℤ) ≤ W := fun q hq => le_trans (by exact_mod_cast hq) hMW
  set E2 := env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn Λ.G Kc p ++ [a, b] with hE2
  have l2 : E2.length = env.length + xs.length + 9 := by
    have := sr2lnkrtTuNxWd_len env xs p Wn Λ.G Kc
    simp only [hE2, List.length_append, List.length_cons, List.length_nil] at this ⊢; omega
  have H2 : Sr2lnkrexrH Λ W S PB D ν E2 P t Kc ks := by
    have := H.app (xs ++ [p] ++ sr2lnkrtEdXPDE Wn Λ.G Kc p ++ [a, b])
    simpa [hE2, List.append_assoc] using this
  have vβ : env.length + xs.length + 4 < E2.length ∧
      E2.getD (env.length + xs.length + 4) 0 = p / Wn / 3 := by
    refine ⟨by omega, ?_⟩
    rw [hE2, sr2lnkrexm_getD_left _ (by simp [sr2lnkrtEdXPDE]; omega)]
    exact sr2lnkrtTuNxWd_beta env xs p Wn Λ.G Kc
  have vx2 : lx < E2.length ∧ E2.getD lx 0 = x := by
    refine ⟨by omega, ?_⟩
    rw [hE2, sr2lnkrexm_getD_left _ (by simp [sr2lnkrtEdXPDE]; omega),
      sr2lnkrtTuNxWd_pre env xs p Wn Λ.G Kc vx.1, vx.2]
  have vβ' := sr2lnkrtEdX_gl [x] vβ.1 vβ.2
  have gix : Sr2lnkrexG W S PB D ν (.add (.mul (.c 2) (.v (env.length + xs.length + 4))) (.c 1))
      (E2 ++ [x]) (2 * (p / Wn / 3) + 1) 80 :=
    (add (mul (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 2) hMW hMc)
      (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vβ' (by omega))
      (hWn (2 * (p / Wn / 3)) (by omega)))
      (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 1) hMW (by omega))
      (hWn (2 * (p / Wn / 3) + 1) (by omega))).mono (by omega)
  have hin : 2 * (p / Wn / 3) + 1 < t * Λ.G * Kc * FT.nk := by
    rw [hnk, ← hnB]; omega
  exact (rDigL H2 l2 (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vx2 hxM) gix
    hxX hin hwl hWD).mono (by omega)


end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups front end: the target mask builder (`ModSr2LayNestedKindRamTuNxTb`)

Prefix `sr2lnkrtTuNx`. Generic.
`sr2lnkrtTuNxTB`: the mask of the targets of tag `λ` (`x = tagIx λ`, `κ = famIx λ` at levels
`lx`, `lκ`) as a position builder. **`sr2lnkrtTuNx_tB`**: values
`sr2lnkrtTuNxMkV ks Wn G Kc p (w0 p) (w1 p)`, with the words `w0`, `w1` of the decoded
`(β, g) = (p / Wn / 3, p / Wn / 3 / Kc % G)` (fixed word through `dφ`, `dι`; omitted word through
the digit `incSplitDigit (FT.bs …) x (2β + 1)`); the bridge to `nktIsT` is
`sr2lnkrtTuNxMb_isT` (ModSr2LayNestedKindRamTuNxMb).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- The target-mask builder. -/
def sr2lnkrtTuNxTB (Tab Meta WM0 WM1 : List ℕ) (FT : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (Wn lFR lnT lnF lnB lx lκ : ℕ) : ℕ → ℕ → Sr2lnkrexE := fun _ lp =>
  sr2lnkrtTuNxMk Λ Wn lp
    (sr2lnkrtTuNxT0E Tab Meta WM0 (lp + 7) lFR lnT lnF lnB lx lκ (lp + 4) (lp + 6))
    (sr2lnkrtTuNxT1E Tab Meta WM1 (lp + 7) (lp + 6)
      (sr2lnkrexrDigL FT Λ (lp + 9) (.v lx) (.add (.mul (.c 2) (.v (lp + 4))) (.c 1))))

/-- The fixed word of the targets at position `p`. -/
def sr2lnkrtTuNxTW0 (Tab Meta WM0 : List ℕ) (Wn G Kc nT nF nB x κ : ℕ) (dg : ℕ → ℕ) (p : ℕ) : ℕ :=
  sr2lnkrtEdXTEv Tab Meta (6 * (p / Wn / 3 / Kc % G) + 1) (dg (nB * nT + (p / Wn / 3 * nF + κ)))
    (sr2lnkrtEdXTEv Tab Meta (6 * (p / Wn / 3 / Kc % G)) (dg (p / Wn / 3 * nT + x))
      (2 ^ WM0.getD (p / Wn / 3 / Kc % G) 0 - 1))

/-- The omitted word of the targets at position `p`. -/
def sr2lnkrtTuNxTW1 (Tab Meta WM1 : List ℕ) (FT : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (t Kc : ℕ)
    (ks : ℕ → ℕ) (Wn x : ℕ) (p : ℕ) : ℕ :=
  sr2lnkrtEdXTEv Tab Meta (6 * (p / Wn / 3 / Kc % Λ.G) + 4)
    (incSplitDigit (FT.bs Λ t Kc ks) x (2 * (p / Wn / 3) + 1))
    (2 ^ WM1.getD (p / Wn / 3 / Kc % Λ.G) 0 - 1)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}


end Sr2lnkrexG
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
# Nested kind RAM, wTups front end: the envelope mask builder (`ModSr2LayNestedKindRamTuNxEb`)

Prefix `sr2lnkrtTuNx`. Generic.
`sr2lnkrtTuNxEB`: the mask of the envelope of family `κ` (level `lκ`) as a position builder.
Fixed word `TE(6g+1, dφ(κ), 2^{WM0 g} − 1)`; omitted word
`TE(6g+4, DigL_FF(κ, 2β+1) · 2^{yi g}, 2^{WM1 g} − 1)`, with `yi g = HY[2g+1]`.
**`sr2lnkrtTuNx_eB`**: values `sr2lnkrtTuNxMkV ks Wn G Kc p (EW0 p) (EW1 p)`; compose with
`sr2lnkrtTuNxMb_isE`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- The omitted-word digit expression of the envelope (judged at the decoded environment plus
two pushed words): `DigL_FF(κ, 2β+1) · 2^{HY[2g+1]}`. -/
def sr2lnkrtTuNxEdE (FF : Sr2lnkrexrF) (HY : List ℕ) (Λ : Sr2lnkrexrL) (lp lκ : ℕ) :
    Sr2lnkrexE :=
  .mul (sr2lnkrexrDigL FF Λ (lp + 9) (.v lκ) (.add (.mul (.c 2) (.v (lp + 4))) (.c 1)))
    (.pow2 (.tab HY (.add (.mul (.v (lp + 6)) (.c 2)) (.c 1))))

/-- The envelope mask builder. -/
def sr2lnkrtTuNxEB (Tab Meta WM0 WM1 HY : List ℕ) (FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (Wn lFR lnT lnF lnB lκ : ℕ) : ℕ → ℕ → Sr2lnkrexE := fun _ lp =>
  sr2lnkrtTuNxMk Λ Wn lp
    (sr2lnkrtTuNxE0E Tab Meta WM0 (lp + 7) lFR lnT lnF lnB lκ (lp + 4) (lp + 6))
    (sr2lnkrtTuNxT1E Tab Meta WM1 (lp + 7) (lp + 6) (sr2lnkrtTuNxEdE FF HY Λ lp lκ))

/-- The fixed word of the envelope at position `p`. -/
def sr2lnkrtTuNxEW0 (Tab Meta WM0 : List ℕ) (Wn G Kc nT nF nB κ : ℕ) (dg : ℕ → ℕ) (p : ℕ) : ℕ :=
  sr2lnkrtEdXTEv Tab Meta (6 * (p / Wn / 3 / Kc % G) + 1)
    (dg (nB * nT + (p / Wn / 3 * nF + κ))) (2 ^ WM0.getD (p / Wn / 3 / Kc % G) 0 - 1)

/-- The omitted word of the envelope at position `p`. -/
def sr2lnkrtTuNxEW1 (Tab Meta WM1 HY : List ℕ) (FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (t Kc : ℕ)
    (ks : ℕ → ℕ) (Wn κ : ℕ) (p : ℕ) : ℕ :=
  sr2lnkrtEdXTEv Tab Meta (6 * (p / Wn / 3 / Kc % Λ.G) + 4)
    (incSplitDigit (FF.bs Λ t Kc ks) κ (2 * (p / Wn / 3) + 1) *
      2 ^ HY.getD (p / Wn / 3 / Kc % Λ.G * 2 + 1) 0)
    (2 ^ WM1.getD (p / Wn / 3 / Kc % Λ.G) 0 - 1)

theorem sr2lnkrtTuNxEb_getD_le {l : List ℕ} {m : ℕ} (h : ∀ y ∈ l, y ≤ m) (k : ℕ) :
    l.getD k 0 ≤ m := by
  by_cases hk : k < l.length
  · rw [List.getD_eq_getElem _ _ hk]; exact h _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The envelope digit expression at the decoded environment** (judged at `E ++ [a, b]`). -/
theorem sr2lnkrtTuNxEb_dig {FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {HY : List ℕ} {env xs : List ℕ}
    {P t Kc : ℕ} {ks : ℕ → ℕ} (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks)
    {p Wn lκ κ a b nB M X wm wy Dm : ℕ}
    (hMW : (M : ℤ) ≤ W) (hnk : FF.nk = 2) (hnB : nB = t * Λ.G * Kc) (hβ : p / Wn / 3 < nB)
    (hG : 1 ≤ Λ.G)
    (vκ : lκ < env.length ∧ env.getD lκ 0 = κ) (hκX : κ ≤ X) (hκM : κ ≤ M)
    (hbM : 2 * nB + 1 ≤ M) (hMc : 2 ≤ M) (hwl : ∀ y ∈ FF.wl, y ≤ wm)
    (hWD : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * FF.nk) Kc Λ.G FF.nk FF.wl.length wm +
      t * Λ.G * Kc * FF.nk + t * Λ.G * Kc + t * Λ.G + t + (FF.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ)
        ≤ W)
    (hwY : ∀ y ∈ HY, y ≤ wy) (hY2 : 2 ^ wy + wy + 1 ≤ M) (hYl : HY.length ≤ M)
    (hgM : 2 * Λ.G + 2 ≤ M) (hDm : Dm ≤ M)
    (hdD : ∀ j g, incSplitDigit (FF.bs Λ t Kc ks) κ j * 2 ^ HY.getD (g * 2 + 1) 0 ≤ Dm) :
    Sr2lnkrexG W S PB D ν
      (sr2lnkrtTuNxEdE FF HY Λ (env.length + xs.length) lκ)
      (env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn Λ.G Kc p ++ [a, b])
      (incSplitDigit (FF.bs Λ t Kc ks) κ (2 * (p / Wn / 3) + 1) *
        2 ^ HY.getD (p / Wn / 3 / Kc % Λ.G * 2 + 1) 0)
      (15 + 80 + sr2lnkrexeTDL X (FF.bs Λ t Kc ks).prod (t * Λ.G * Kc * FF.nk) FF.wl.length wm
        + 15 * HY.length + 30 * wy + 600) := by
  have hKm := H.Kc0
  have hWn : ∀ q : ℕ, q ≤ M → (q : ℤ) ≤ W := fun q hq => le_trans (by exact_mod_cast hq) hMW
  set E2 := env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn Λ.G Kc p ++ [a, b] with hE2
  have l2 : E2.length = env.length + xs.length + 9 := by
    have := sr2lnkrtTuNxWd_len env xs p Wn Λ.G Kc
    simp only [hE2, List.length_append, List.length_cons, List.length_nil] at this ⊢; omega
  have H2 : Sr2lnkrexrH Λ W S PB D ν E2 P t Kc ks := by
    have := H.app (xs ++ [p] ++ sr2lnkrtEdXPDE Wn Λ.G Kc p ++ [a, b])
    simpa [hE2, List.append_assoc] using this
  have vβ : env.length + xs.length + 4 < E2.length ∧
      E2.getD (env.length + xs.length + 4) 0 = p / Wn / 3 := by
    refine ⟨by omega, ?_⟩
    rw [hE2, sr2lnkrexm_getD_left _ (by simp [sr2lnkrtEdXPDE]; omega)]
    exact sr2lnkrtTuNxWd_beta env xs p Wn Λ.G Kc
  have vg : env.length + xs.length + 6 < E2.length ∧
      E2.getD (env.length + xs.length + 6) 0 = p / Wn / 3 / Kc % Λ.G := by
    refine ⟨by omega, ?_⟩
    rw [hE2, sr2lnkrexm_getD_left _ (by simp [sr2lnkrtEdXPDE]; omega)]
    exact sr2lnkrtTuNxWd_g env xs p Wn Λ.G Kc
  have vκ2 : lκ < E2.length ∧ E2.getD lκ 0 = κ := by
    refine ⟨by omega, ?_⟩
    rw [hE2, sr2lnkrexm_getD_left _ (by simp [sr2lnkrtEdXPDE]; omega),
      sr2lnkrtTuNxWd_pre env xs p Wn Λ.G Kc vκ.1, vκ.2]
  have hgG : p / Wn / 3 / Kc % Λ.G < Λ.G := Nat.mod_lt _ hG
  have gD := sr2lnkrtTuNxWd_dig (FT := FF) (S := S) (PB := PB) (D := D) (ν := ν) (xs := xs)
    (lx := lκ) (x := κ) (a := a) (b := b) H hMW hnk hnB hβ vκ hκX hκM hbM hMc hwl hWD
  have hwyM : wy ≤ M := by have := Nat.one_le_two_pow (n := wy); omega
  have gg := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vg.1 vg.2 (hWn _ (by omega))
  have g2 : Sr2lnkrexG W S PB D ν (.c 2) E2 2 10 := c (hWn 2 (by omega))
  have g1 : Sr2lnkrexG W S PB D ν (.c 1) E2 1 10 := c (hWn 1 (by omega))
  have gm := mul gg g2 (hWn _ (by omega))
  have ga := add gm g1 (hWn _ (by omega))
  have gt := tab (l := HY) ga (fun y hy => hWn y (by have := hwY y hy; have := hwyM; omega))
    (hWn _ hYl)
  have hyw := sr2lnkrtTuNxEb_getD_le hwY (p / Wn / 3 / Kc % Λ.G * 2 + 1)
  have h2y : 2 ^ HY.getD (p / Wn / 3 / Kc % Λ.G * 2 + 1) 0 ≤ 2 ^ wy :=
    Nat.pow_le_pow_right (by norm_num) hyw
  have gp := pow2 gt (hWn _ (by omega))
  have gx := mul gD gp (hWn _ (le_trans (hdD _ _) hDm))
  refine gx.mono ?_
  omega




end Sr2lnkrexG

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
# Nested kind RAM, wTups front end: the three-word mask (`ModSr2LayNestedKindRamTuNxM3`)

Prefix `sr2lnkrtTuNx`. Generic.
Like `sr2lnkrtTuNxMk` but with a third word for `k = 2` (needed by the real mask `nktReal`).
**`Sr2lnkrexG.sr2lnkrtTuNx_mk3`**, value `sr2lnkrtTuNxMkV3`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- The three-word mask body. -/
def sr2lnkrtTuNxMkB3 (Λ : Sr2lnkrexrL) (lp : ℕ) (e0 e1 e2 : Sr2lnkrexE) : Sr2lnkrexE :=
  .lt (v (lp + 5)) (ld (add (v Λ.lP) (add (c Λ.kOff) (v (lp + 6)))))
    (.eq (v (lp + 3)) (c 0) (lett e0 (sr2lnkrtEdXBt (lp + 8) (lp + 7) (lp + 1)))
      (.eq (v (lp + 3)) (c 1) (lett e1 (sr2lnkrtEdXBt (lp + 8) (lp + 7) (lp + 1)))
        (.eq (v (lp + 3)) (c 2) (lett e2 (sr2lnkrtEdXBt (lp + 8) (lp + 7) (lp + 1))) (c 0))))
    (c 0)

/-- The three-word mask at position level `lp`. -/
def sr2lnkrtTuNxMk3 (Λ : Sr2lnkrexrL) (Wn lp : ℕ) (e0 e1 e2 : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lnkrtEdXPD Wn Λ.G lp Λ.lK (sr2lnkrtTuNxMkB3 Λ lp e0 e1 e2)

/-- Its value. -/
def sr2lnkrtTuNxMkV3 (ks : ℕ → ℕ) (Wn G Kc p w0 w1 w2 : ℕ) : ℕ :=
  if p / Wn / 3 % Kc < ks (p / Wn / 3 / Kc % G) then
    (if p / Wn % 3 = 0 then w0 / 2 ^ (p % Wn) % 2
      else if p / Wn % 3 = 1 then w1 / 2 ^ (p % Wn) % 2
      else if p / Wn % 3 = 2 then w2 / 2 ^ (p % Wn) % 2 else 0)
  else 0

/-- Its time. -/
def sr2lnkrtTuNxMkT3 (t0 t1 t2 Wm Wn m : ℕ) : ℕ :=
  t0 + t1 + t2 + 3 * (500 + 30 * Wn + sr2lnkrexmLdT Wm (2 ^ Wn) + sr2lnkrexmLdT Wm 2) + 900 +
    sr2lnkrtEdXPDT m

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

set_option maxHeartbeats 4000000 in
/-- **The three-word mask rule.** -/
theorem sr2lnkrtTuNx_mk3 {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {M Wn lp p m Wm w0 w1 w2 t0 t1 t2 : ℕ}
    {e0 e1 e2 : Sr2lnkrexE} (hMW : (M : ℤ) ≤ W) (hℓ : env.length = lp + 1)
    (vp : env.getD lp 0 = p) (hpm : p ≤ m) (hlK : Λ.lK < lp) (hG : 1 ≤ Λ.G) (hWn : 1 ≤ Wn)
    (hV : p + Wn + Kc + 3 * Λ.G + 16 * (Wm + 2 ^ Wn + 4) + Wn + 8 ≤ M)
    (g0 : Sr2lnkrexG W S PB D ν e0 (env ++ sr2lnkrtEdXPDE Wn Λ.G Kc p) w0 t0)
    (g1 : Sr2lnkrexG W S PB D ν e1 (env ++ sr2lnkrtEdXPDE Wn Λ.G Kc p) w1 t1)
    (g2 : Sr2lnkrexG W S PB D ν e2 (env ++ sr2lnkrtEdXPDE Wn Λ.G Kc p) w2 t2)
    (hw0 : w0 ≤ Wm) (hw1 : w1 ≤ Wm) (hw2 : w2 ≤ Wm) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuNxMk3 Λ Wn lp e0 e1 e2) env
      (sr2lnkrtTuNxMkV3 ks Wn Λ.G Kc p w0 w1 w2) (sr2lnkrtTuNxMkT3 t0 t1 t2 Wm Wn m) := by
  have hK := H.Kc0
  have hWn' : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  set e := env ++ sr2lnkrtEdXPDE Wn Λ.G Kc p with he
  have le : e.length = lp + 7 := by simp [e, sr2lnkrtEdXPDE, hℓ]
  have gat : ∀ j : Fin 6, e.getD (lp + 1 + j) 0 = (sr2lnkrtEdXPDE Wn Λ.G Kc p).getD j 0 := by
    intro j
    rw [he, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    rw [List.getD_eq_getElem?_getD]; congr 2; omega
  have g1' : e.getD (lp + 1) 0 = p % Wn := gat 0
  have g3 : e.getD (lp + 3) 0 = p / Wn % 3 := gat 2
  have g5 : e.getD (lp + 5) 0 = p / Wn / 3 % Kc := gat 4
  have g6 : e.getD (lp + 6) 0 = p / Wn / 3 / Kc % Λ.G := gat 5
  have hb : p / Wn ≤ p := Nat.div_le_self _ _
  have hk : p / Wn % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hc : p / Wn / 3 % Kc < Kc := Nat.mod_lt _ (by omega)
  have hgG : p / Wn / 3 / Kc % Λ.G < Λ.G := Nat.mod_lt _ (by omega)
  have hi : p % Wn < Wn := Nat.mod_lt _ (by omega)
  have hiW : 2 ^ (p % Wn) ≤ 2 ^ Wn := Nat.pow_le_pow_right (by norm_num) hi.le
  have He := H.app (sr2lnkrtEdXPDE Wn Λ.G Kc p)
  have tks := sr2lnkrtEdX_ksrd He hMW ⟨by simp [sr2lnkrtEdXPDE, hℓ], g6⟩ hgG (by omega)
  have tc := vat (S := S) (PB := PB) (D := D) (ν := ν) (by omega : lp + 5 < e.length) g5
    (hWn' _ (by omega))
  have tk := vat (S := S) (PB := PB) (D := D) (ν := ν) (by omega : lp + 3 < e.length) g3
    (hWn' _ (by omega))
  have c0 := Sr2lnkrexG.c (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (n := 0)
    (hWn' 0 (by omega))
  have c1 := Sr2lnkrexG.c (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (n := 1)
    (hWn' 1 (by omega))
  -- the bit of a word `w` judged at `e`
  have hbit : ∀ {ew : Sr2lnkrexE} {w tw : ℕ}, Sr2lnkrexG W S PB D ν ew e w tw → w ≤ Wm →
      Sr2lnkrexG W S PB D ν (.lett ew (sr2lnkrtEdXBt (lp + 8) (lp + 7) (lp + 1))) e
        (w / 2 ^ (p % Wn) % 2)
        (tw + (500 + 30 * Wn + sr2lnkrexmLdT Wm (2 ^ Wn) + sr2lnkrexmLdT Wm 2) + 15) := by
    intro ew w tw gw hwm
    have hb := sr2lnkrtEdX_bt (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := e ++ [w]) (ℓ := lp + 8) (lw := lp + 7) (li := lp + 1) (w := w) (i := p % Wn)
      (M := M) (by simp [le]) (by omega) (by omega)
      (by rw [← le, ← Nat.add_zero e.length, sr2lnkrexm_getD_app]; rfl)
      (by rw [sr2lnkrexm_getD_left _ (by omega)]; exact g1') hMW (by omega)
    refine (lett gw hb).mono ?_
    unfold sr2lnkrtEdXBtT
    have := sr2lnkrexm_ldT_mono hwm hiW
    have := sr2lnkrexm_ldT_mono hwm (le_refl 2)
    omega
  have b0 := hbit g0 hw0
  have b1 := hbit g1 hw1
  have b2 := hbit g2 hw2
  have c2 := Sr2lnkrexG.c (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (n := 2)
    (hWn' 2 (by omega))
  have body := Sr2lnkrexG.lt tc tks
    (fun _ => Sr2lnkrexG.eq tk c0 (fun _ => b0)
      (fun _ => Sr2lnkrexG.eq tk c1 (fun _ => b1)
        (fun _ => Sr2lnkrexG.eq tk c2 (fun _ => b2) (fun _ => c0))))
    (fun _ => c0)
  have all := sr2lnkrtEdX_pd (S := S) (PB := PB) (D := D) (ν := ν) hMW hℓ vp
    ⟨hlK, H.vK⟩ hK hG hWn (by omega) body
  refine all.mono ?_
  unfold sr2lnkrtTuNxMkT3 sr2lnkrtEdXPDT
  simp only [max_def]
  split_ifs <;> omega

end Sr2lnkrexG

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
# Nested kind RAM, edge writer: target / envelope membership as mask-word bits (`ModSr2LayNestedKindRamEdXMb`)

Prefix `sr2lnkrtEdX`. Pure; item E0 (mask part). A permutation word of the all-ones mask
`2^m − 1` has bit `i` iff the preimage of `i` is `< m` (`sr2lnkrtEdX_pw_ones`). Hence
* **`sr2lnkrtEdX_isT_k0`**: on a fixed word (`k = 0`), `nktIsT` is bit `i` of
  `TE g 1 (dφ) (TE g 0 (dι) (2^{fT} − 1))`;
* **`sr2lnkrtEdX_isT_k1`**: on an omitted word (`k = 1`), it is bit `i` of
  `TE g 4 (af λ 1) (2^{oT} − 1)`; **`sr2lnkrtEdX_isT_k2`**: false for `k ≥ 2`;
* **`sr2lnkrtEdX_isE_k0`**: the full envelope on a fixed word is bit `i` of
  `TE g 1 (dφ(mk κ 0)) (2^{fT + bW} − 1)` (the `ι` part fixes the low `fT + bW` bits,
  `sr2lnkrtEdX_TE0_fix`); **`sr2lnkrtEdX_isE_k1`**: on an omitted word, bit `i` of
  `TE g 4 (af (mk κ 0) 1) (2^{oT + oi} − 1)`; **`sr2lnkrtEdX_isE_k2`**: false for `k ≥ 2`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lnkrtEdX_pw_ones {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : ℕ) {i : ℕ} (hi : i < n) :
    (sr2lnkbPw n σ (2 ^ m - 1)).testBit i = decide ((σ.symm ⟨i, hi⟩).val < m) := by
  rw [sr2lnkb_pw_testBit _ _ _ hi, Nat.testBit_two_pow_sub_one]

theorem sr2lnkrtEdX_pw_hi {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : ℕ) {i : ℕ} (hi : n ≤ i) :
    (sr2lnkbPw n σ x).testBit i = false :=
  Nat.testBit_eq_false_of_lt
    (lt_of_lt_of_le (sr2lnkb_pw_lt n σ x) (Nat.pow_le_pow_right (by norm_num) hi))

theorem sr2lnkrtEdX_ext_lt {p q : ℕ} (ι : Equiv.Perm (Fin p)) (j : Fin (p + q)) :
    ((sr2lnkdExt (q := q) ι) j).val < p ↔ j.val < p := by
  unfold sr2lnkdExt
  rw [Equiv.permCongr_apply]
  obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective j
  rw [Equiv.symm_apply_apply]
  rcases k with a | b
  · simp
  · simp

/-- A permutation that maps `[0, m)` to itself fixes the mask `2^m − 1`. -/
theorem sr2lnkrtEdX_pw_fix {n m : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ j : Fin n, (σ j).val < m ↔ j.val < m) (hm : m ≤ n) :
    sr2lnkbPw n σ (2 ^ m - 1) = 2 ^ m - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · rw [sr2lnkrtEdX_pw_ones σ m hi, Nat.testBit_two_pow_sub_one]
    have h := hσ (σ.symm ⟨i, hi⟩)
    rw [Equiv.apply_symm_apply] at h
    exact decide_eq_decide.2 h.symm
  · rw [sr2lnkrtEdX_pw_hi σ _ (by omega), Nat.testBit_two_pow_sub_one]
    simp only [Bool.false_eq, decide_eq_false_iff_not, not_lt]
    omega

/-- **The `ι` table fixes the low `fT + b` bits.** -/
theorem sr2lnkrtEdX_TE0_fix (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (g r : ℕ) :
    sr2lnkrfTE L nc om g 0 r (2 ^ (sr2lnksFT L nc g + (sr2lnksPos L nc g).b) - 1) =
      2 ^ (sr2lnksFT L nc g + (sr2lnksPos L nc g).b) - 1 := by
  simp only [sr2lnkrfTE, if_true]
  refine sr2lnkrtEdX_pw_fix _ (fun j => ?_) (by rw [← sr2lnkrf_hS]; omega)
  unfold sr2lnkrfPI sr2lnkdCast
  rw [Equiv.permCongr_apply, finCongr_apply, Fin.coe_cast, sr2lnkrtEdX_ext_lt]
  simp

section Geo

variable {L : Sr2LaySpec} {n nc : ℕ} {hcap : Sr2lnksCaps L n nc} {om : Sr2lnkxOm L nc} {η : ℚ}
  {N : ℕ} {es : List ℕ}

local notation "Γ" => sr2lnksGeo L n nc hcap η N es om
local notation "Z" => sr2lnkdSplitOf L n nc hcap η N es om

/-- **The forward fixed-word permutation by two table lookups.** -/
theorem sr2lnkrtEdX_fp_tab (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad) (s g c x w : ℕ) :
    sr2lnkbPw _ ((Z).fp t φ s g c x) w =
      sr2lnkrfTE L nc om g 1 (Sr2lnkdSplit.dig φ ((Z).φIx t s g c x) % sr2lnkrfTR L nc g 1)
        (sr2lnkrfTE L nc om g 0 (Sr2lnkdSplit.dig φ ((Z).ιIx t s g c x) % sr2lnkrfTR L nc g 0)
          w) := by
  have e0 : sr2lnkrfTR L nc g 0 = (sr2lnksFT L nc g + (sr2lnksPos L nc g).b).factorial := by
    simp [sr2lnkrfTR]
  have e1 : sr2lnkrfTR L nc g 1 = (sr2lnksFT L nc g + sr2lnksFS L nc g).factorial := by
    simp [sr2lnkrfTR]
  rw [e0, e1]
  simp only [sr2lnkrfTE, if_true, one_ne_zero, if_false, sr2lnkrf_PP_mod, sr2lnkrf_PI_mod]
  rw [← sr2lnkrf_pw_mul, ← sr2lnkrf_fp_eq]
  rfl

/-- **Targets on a fixed word.** -/
theorem sr2lnkrtEdX_isT_k0 (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad) (lam p : ℕ)
    (hk : (Γ).nktK p = 0) :
    (Γ).nktIsT ((Z).fp t φ) t lam p = ((Γ).nktRB t p &&
      (sr2lnkrfTE L nc om ((Γ).nktG p) 1 (Sr2lnkdSplit.dig φ
          ((Z).φIx t ((Γ).nktS p) ((Γ).nktG p) ((Γ).nktC p) lam) % sr2lnkrfTR L nc ((Γ).nktG p) 1)
        (sr2lnkrfTE L nc om ((Γ).nktG p) 0 (Sr2lnkdSplit.dig φ
          ((Z).ιIx t ((Γ).nktS p) ((Γ).nktG p) ((Γ).nktC p) lam) % sr2lnkrfTR L nc ((Γ).nktG p) 0)
          (2 ^ (Γ).fT ((Γ).nktG p) - 1))).testBit ((Γ).nktI p)) := by
  unfold Sr2lnklGeo.nktIsT
  rw [if_pos hk, ← sr2lnkrtEdX_fp_tab]
  split_ifs with hI
  · rw [sr2lnkrtEdX_pw_ones _ _ hI]
  · rw [sr2lnkrtEdX_pw_hi _ _ (by omega)]

/-- **The full envelope on a fixed word.** -/
theorem sr2lnkrtEdX_isE_k0 (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad) (κ p : ℕ)
    (hk : (Γ).nktK p = 0) :
    sr2lnktIsE (Z) t ((Z).fp t φ) κ p = ((Γ).nktRB t p &&
      (sr2lnkrfTE L nc om ((Γ).nktG p) 1 (Sr2lnkdSplit.dig φ
          ((Z).φIx t ((Γ).nktS p) ((Γ).nktG p) ((Γ).nktC p) (sr2lnktMk (Z) t κ 0)) %
            sr2lnkrfTR L nc ((Γ).nktG p) 1)
        (2 ^ ((Γ).fT ((Γ).nktG p) + (Z).bW ((Γ).nktG p)) - 1)).testBit ((Γ).nktI p)) := by
  have h0 : ∀ r, sr2lnkrfTE L nc om ((Γ).nktG p) 0 r
      (2 ^ ((Γ).fT ((Γ).nktG p) + (Z).bW ((Γ).nktG p)) - 1) =
      2 ^ ((Γ).fT ((Γ).nktG p) + (Z).bW ((Γ).nktG p)) - 1 :=
    fun r => sr2lnkrtEdX_TE0_fix L nc om _ r
  unfold sr2lnktIsE
  rw [if_pos hk, ← h0 (Sr2lnkdSplit.dig φ
    ((Z).ιIx t ((Γ).nktS p) ((Γ).nktG p) ((Γ).nktC p) (sr2lnktMk (Z) t κ 0)) %
      sr2lnkrfTR L nc ((Γ).nktG p) 0), ← sr2lnkrtEdX_fp_tab]
  split_ifs with hI
  · rw [sr2lnkrtEdX_pw_ones _ _ hI]
  · rw [sr2lnkrtEdX_pw_hi _ _ (by omega)]

theorem sr2lnkrtEdX_isT_k2 (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin ((Γ).fT g + (Γ).fS g)))
    (t lam p : ℕ) (hk : 2 ≤ (Γ).nktK p) : (Γ).nktIsT fp t lam p = false := by
  unfold Sr2lnklGeo.nktIsT
  rw [if_neg (by omega), if_neg (by omega)]
  simp

theorem sr2lnkrtEdX_isE_k2 (t : ℕ) (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin ((Γ).fT g + (Γ).fS g)))
    (κ p : ℕ) (hk : 2 ≤ (Γ).nktK p) : sr2lnktIsE (Z) t fp κ p = false := by
  unfold sr2lnktIsE
  rw [if_neg (by omega), if_neg (by omega)]
  simp

end Geo

section GeoN

variable {L : Sr2LaySpec} {nc : ℕ} {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc} {om : Sr2lnkxOm L nc}
  {η : ℚ} {N : ℕ} {es : List ℕ}

local notation "Γ" => sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om
local notation "Z" => sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om

/-- **Targets on an omitted word.** -/
theorem sr2lnkrtEdX_isT_k1 (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin ((Γ).fT g + (Γ).fS g)))
    (t lam p : ℕ) (hk : (Γ).nktK p = 1) :
    (Γ).nktIsT fp t lam p = ((Γ).nktRB t p &&
      (sr2lnkrfTE L nc om ((Γ).nktG p) 4
          ((Γ).af t lam ((Γ).nktS p) ((Γ).nktG p) ((Γ).nktC p) 1)
        (2 ^ (Γ).oT ((Γ).nktG p) - 1)).testBit ((Γ).nktI p)) := by
  unfold Sr2lnklGeo.nktIsT
  rw [if_neg (by omega), if_pos hk, ← (sr2lnkrf_po_tab t lam _ _ _ _).1]
  split_ifs with hI
  · rw [sr2lnkrtEdX_pw_ones _ _ hI]
  · rw [sr2lnkrtEdX_pw_hi _ _ (by omega)]

/-- **The full envelope on an omitted word.** -/
theorem sr2lnkrtEdX_isE_k1 (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin ((Γ).fT g + (Γ).fS g))) (κ p : ℕ)
    (hk : (Γ).nktK p = 1) :
    sr2lnktIsE (Z) t fp κ p = ((Γ).nktRB t p &&
      (sr2lnkrfTE L nc om ((Γ).nktG p) 4
          ((Γ).af t (sr2lnktMk (Z) t κ 0) ((Γ).nktS p) ((Γ).nktG p) ((Γ).nktC p) 1)
        (2 ^ ((Γ).oT ((Γ).nktG p) + (Z).oi ((Γ).nktG p)) - 1)).testBit ((Γ).nktI p)) := by
  unfold sr2lnktIsE
  rw [if_neg (by omega), if_pos hk, ← (sr2lnkrf_po_tab t _ _ _ _ _).1]
  split_ifs with hI
  · rw [sr2lnkrtEdX_pw_ones _ _ hI]
  · rw [sr2lnkrtEdX_pw_hi _ _ (by omega)]

end GeoN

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
# Nested kind RAM, wTups front end: mask bridges (`ModSr2LayNestedKindRamTuNxMb`)

Prefix `sr2lnkrtTuNxMb`.
* `sr2lnkrtTuNxMb_rb`: on `p < nktNPos t`, the real-block test is `c < ks g`.
* **`sr2lnkrtTuNxMb_isT`**: the mask value `sr2lnkrtTuNxMkV` with the target words is `nktIsT`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Rb

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent)

theorem sr2lnkrtTuNxMb_pos {t p : ℕ} (hp : p < Γ.nktNPos t) :
    0 < Γ.nktW ∧ 0 < Γ.Kc ∧ 0 < sr2lnklG ent := by
  unfold Sr2lnklGeo.nktNPos at hp
  refine ⟨?_, ?_, ?_⟩ <;> (apply Nat.pos_of_ne_zero; intro h; rw [h] at hp; simp at hp)

theorem sr2lnkrtTuNxMb_S {t p : ℕ} (hp : p < Γ.nktNPos t) : Γ.nktS p < t := by
  obtain ⟨hW, hK, hG⟩ := sr2lnkrtTuNxMb_pos Γ hp
  unfold Sr2lnklGeo.nktS
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
    Nat.div_lt_iff_lt_mul (by positivity)]
  unfold Sr2lnklGeo.nktNPos at hp
  calc p < _ := hp
    _ = _ := by ring

theorem sr2lnkrtTuNxMb_G {t p : ℕ} (hp : p < Γ.nktNPos t) : Γ.nktG p < sr2lnklG ent :=
  Nat.mod_lt _ (sr2lnkrtTuNxMb_pos Γ hp).2.2

/-- **On a position, the real-block test is `c < ks g`.** -/
theorem sr2lnkrtTuNxMb_rb {t p : ℕ} (hp : p < Γ.nktNPos t) :
    Γ.nktRB t p = decide (Γ.nktC p < Γ.ks (Γ.nktG p)) := by
  unfold Sr2lnklGeo.nktRB
  simp only [sr2lnkrtTuNxMb_S Γ hp, sr2lnkrtTuNxMb_G Γ hp, true_and, and_true]

end Rb

section GeoN

variable {L : Sr2LaySpec} {nc : ℕ} {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc} {om : Sr2lnkxOm L nc}
  {η : ℚ} {N : ℕ} {es : List ℕ}

local notation "Γ" => sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om
local notation "Z" => sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om

theorem sr2lnkrtTuNxMb_fT (g : ℕ) : (Γ).fT g = sr2lnksFT L nc g := rfl

theorem sr2lnkrtTuNxMb_two_lt (g : ℕ) :
    2 ^ (Γ).fT g - 1 < 2 ^ sr2lnkrfTW L nc g 0 := by
  have : (Γ).fT g ≤ sr2lnkrfTW L nc g 0 := by
    unfold sr2lnkrfTW; simp only [show (0:ℕ) < 4 by norm_num, if_true]
    rw [sr2lnkrtTuNxMb_fT]; omega
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) this
  have := Nat.one_le_two_pow (n := (Γ).fT g)
  omega

theorem sr2lnkrtTuNxMb_t0 {g : ℕ} (hg : g < L.nb) (d1 d0 : ℕ) :
    sr2lnkrtEdXTEv (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (6 * g + 1) d1
      (sr2lnkrtEdXTEv (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (6 * g) d0 (2 ^ (Γ).fT g - 1)) =
    sr2lnkrfTE L nc om g 1 (d1 % sr2lnkrfTR L nc g 1)
      (sr2lnkrfTE L nc om g 0 (d0 % sr2lnkrfTR L nc g 0) (2 ^ (Γ).fT g - 1)) := by
  have h0 := sr2lnkrtEdX_te_eq (L := L) (nc := nc) (om := om) hg
    (by norm_num : 0 < 6) d0 (sr2lnkrtTuNxMb_two_lt (L := L) (hcap := hcap) (η := η) (N := N)
      (es := es) (om := om) g)
  rw [show 6 * g + 0 = 6 * g by omega] at h0
  rw [h0]
  have h1 := sr2lnkrtEdX_te_eq (L := L) (nc := nc) (om := om) hg
    (by norm_num : 1 < 6) d1 (by
      have := sr2lnkrf_TE_lt L nc om g 0 (d0 % sr2lnkrfTR L nc g 0) (2 ^ (Γ).fT g - 1)
      have e : sr2lnkrfTW L nc g 0 = sr2lnkrfTW L nc g 1 := by simp [sr2lnkrfTW]
      rwa [e] at this)
  rw [h1]

theorem sr2lnkrtTuNxMb_t1 {g t lam s c : ℕ} (hs : s < t) (hg : g < L.nb)
    (hc : c < (Γ).ks g) :
    sr2lnkrtEdXTEv (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (6 * g + 4)
      ((Γ).af t lam s g c 1) (2 ^ (Γ).oT g - 1) =
    sr2lnkrfTE L nc om g 4 ((Γ).af t lam s g c 1) (2 ^ (Γ).oT g - 1) := by
  have hG : g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) := by rw [sr2lnks_G]; exact hg
  have ha := (Γ).af_lt hs hG hc (by norm_num : 1 < 5) lam
  have hR : sr2lnkrfTR L nc g 4 = 2 ^ (Γ).wA g 1 := by
    simp [sr2lnkrfTR, Sr2lnklGeo.wA]; rfl
  have hw : 2 ^ (Γ).oT g - 1 < 2 ^ sr2lnkrfTW L nc g 4 := by
    have : (Γ).oT g ≤ sr2lnkrfTW L nc g 4 := by
      unfold sr2lnkrfTW; simp only [show ¬ (4:ℕ) < 4 by norm_num, ite_false]
      show sr2lnksOT L nc g ≤ _; omega
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) this
    have := Nat.one_le_two_pow (n := (Γ).oT g)
    omega
  rw [sr2lnkrtEdX_te_eq (L := L) (nc := nc) (om := om) hg (by norm_num : 4 < 6) _ hw, hR,
    Nat.mod_eq_of_lt ha]

set_option maxHeartbeats 1000000 in
/-- **The target mask value is `nktIsT`.** -/
theorem sr2lnkrtTuNxMb_isT (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad) (lam p w0 w1 : ℕ)
    (hp : p < (Γ).nktNPos t)
    (h0 : (Γ).nktK p = 0 → w0 =
      sr2lnkrtEdXTEv (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (6 * (Γ).nktG p + 1)
        (Sr2lnkdSplit.dig φ ((Z).φIx t ((Γ).nktS p) ((Γ).nktG p) ((Γ).nktC p) lam))
        (sr2lnkrtEdXTEv (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (6 * (Γ).nktG p)
          (Sr2lnkdSplit.dig φ ((Z).ιIx t ((Γ).nktS p) ((Γ).nktG p) ((Γ).nktC p) lam))
          (2 ^ (Γ).fT ((Γ).nktG p) - 1)))
    (h1 : (Γ).nktK p = 1 → w1 =
      sr2lnkrtEdXTEv (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (6 * (Γ).nktG p + 4)
        ((Γ).af t lam ((Γ).nktS p) ((Γ).nktG p) ((Γ).nktC p) 1) (2 ^ (Γ).oT ((Γ).nktG p) - 1)) :
    sr2lnkrtTuNxMkV (Γ).ks (Γ).nktW (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
      (Γ).Kc p w0 w1 = if (Γ).nktIsT ((Z).fp t φ) t lam p then 1 else 0 := by
  have hgG := sr2lnkrtTuNxMb_G (Γ) hp
  have hgL : (Γ).nktG p < L.nb := by rwa [sr2lnks_G] at hgG
  have hS := sr2lnkrtTuNxMb_S (Γ) hp
  have hrb := sr2lnkrtTuNxMb_rb (Γ) hp
  have hI : (Γ).nktI p = p % (Γ).nktW := rfl
  have hK : (Γ).nktK p = p / (Γ).nktW % 3 := rfl
  have hC : (Γ).nktC p = p / (Γ).nktW / 3 % (Γ).Kc := rfl
  have hG : (Γ).nktG p = p / (Γ).nktW / 3 / (Γ).Kc % sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) := rfl
  unfold sr2lnkrtTuNxMkV
  rw [← hK, ← hC, ← hG, ← hI]
  by_cases hc : (Γ).nktC p < (Γ).ks ((Γ).nktG p)
  · rw [if_pos hc]
    have hrb' : (Γ).nktRB t p = true := by rw [hrb]; simpa using hc
    rcases Nat.lt_or_ge ((Γ).nktK p) 2 with hk | hk
    · rcases Nat.lt_or_ge ((Γ).nktK p) 1 with hk0 | hk1
      · have hk0' : (Γ).nktK p = 0 := by omega
        rw [if_pos hk0', h0 hk0', sr2lnkrtTuNxMb_t0 hgL, sr2lnkrtEdX_bt_eq,
          sr2lnkrtEdX_isT_k0 t φ lam p hk0', hrb']
        simp
      · have hk1' : (Γ).nktK p = 1 := by omega
        rw [if_neg (by omega), if_pos hk1', h1 hk1', sr2lnkrtTuNxMb_t1 hS hgL hc,
          sr2lnkrtEdX_bt_eq, sr2lnkrtEdX_isT_k1 _ t lam p hk1', hrb']
        simp
    · rw [if_neg (by omega), if_neg (by omega), sr2lnkrtEdX_isT_k2 _ t lam p hk]
      simp
  · rw [if_neg hc]
    have : (Γ).nktRB t p = false := by rw [hrb]; simpa using hc
    unfold Sr2lnklGeo.nktIsT
    rw [this]; simp

theorem sr2lnkrtTuNxMb_e0 {g : ℕ} (hg : g < L.nb) (hb : (Z).bW g ≤ (Γ).fS g) (d : ℕ) :
    sr2lnkrtEdXTEv (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (6 * g + 1) d
      (2 ^ ((Γ).fT g + (Z).bW g) - 1) =
    sr2lnkrfTE L nc om g 1 (d % sr2lnkrfTR L nc g 1) (2 ^ ((Γ).fT g + (Z).bW g) - 1) := by
  have hw : 2 ^ ((Γ).fT g + (Z).bW g) - 1 < 2 ^ sr2lnkrfTW L nc g 1 := by
    have : (Γ).fT g + (Z).bW g ≤ sr2lnkrfTW L nc g 1 := by
      unfold sr2lnkrfTW; simp only [show (1:ℕ) < 4 by norm_num, ite_true]
      have : (Γ).fS g = sr2lnksFS L nc g := rfl
      have h2 : (Γ).fT g = sr2lnksFT L nc g := rfl
      omega
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) this
    have := Nat.one_le_two_pow (n := (Γ).fT g + (Z).bW g)
    omega
  exact sr2lnkrtEdX_te_eq (L := L) (nc := nc) (om := om) hg (by norm_num : 1 < 6) d hw

theorem sr2lnkrtTuNxMb_e1 {g t x s c : ℕ} (hs : s < t) (hg : g < L.nb) (hc : c < (Γ).ks g)
    (ho : (Z).oi g ≤ (Γ).oS g) :
    sr2lnkrtEdXTEv (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (6 * g + 4)
      ((Γ).af t x s g c 1) (2 ^ ((Γ).oT g + (Z).oi g) - 1) =
    sr2lnkrfTE L nc om g 4 ((Γ).af t x s g c 1) (2 ^ ((Γ).oT g + (Z).oi g) - 1) := by
  have hG : g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) := by rw [sr2lnks_G]; exact hg
  have ha := (Γ).af_lt hs hG hc (by norm_num : 1 < 5) x
  have hR : sr2lnkrfTR L nc g 4 = 2 ^ (Γ).wA g 1 := by
    simp [sr2lnkrfTR, Sr2lnklGeo.wA]; rfl
  have hw : 2 ^ ((Γ).oT g + (Z).oi g) - 1 < 2 ^ sr2lnkrfTW L nc g 4 := by
    have : (Γ).oT g + (Z).oi g ≤ sr2lnkrfTW L nc g 4 := by
      unfold sr2lnkrfTW; simp only [show ¬ (4:ℕ) < 4 by norm_num, ite_false]
      have h1 : (Γ).oS g = sr2lnksOS L nc g := rfl
      have h2 : (Γ).oT g = sr2lnksOT L nc g := rfl
      omega
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) this
    have := Nat.one_le_two_pow (n := (Γ).oT g + (Z).oi g)
    omega
  rw [sr2lnkrtEdX_te_eq (L := L) (nc := nc) (om := om) hg (by norm_num : 4 < 6) _ hw, hR,
    Nat.mod_eq_of_lt ha]


end GeoN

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
# Nested kind RAM, wTups front end: the real-position mask builder (`ModSr2LayNestedKindRamTuNxRl`)

Prefix `sr2lnkrtTuNx`. Generic + bridge.
* `sr2lnkrtTuNx_mkB3`: `sr2lnkrtTuNxMk3` as a position builder (from three word rules).
* `sr2lnkrtTuNxRlB`: the real mask, words `2^{WMk g} − 1` (`sr2lnkrtTuNxMsE`), `WMk[g] = nktWd g k`.
* **`sr2lnkrtTuNx_rlB`**: values `sr2lnkrtTuNxMkV3 ks Wn G Kc p (2^{WM0 g}-1) (2^{WM1 g}-1) (2^{WM2 g}-1)`.
* **`sr2lnkrtTuNxRl_real`**: that value is `[p ∈ nktReal t]` on `p < nktNPos t`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE Finset

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The three-word mask as a position builder.** -/
theorem sr2lnkrtTuNx_mkB3 {Λ : Sr2lnkrexrL} {env : List ℕ} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {M Wn m Wm t0 t1 t2 : ℕ}
    {e0 e1 e2 : ℕ → Sr2lnkrexE} {w0 w1 w2 : ℕ → ℕ} (hMW : (M : ℤ) ≤ W)
    (hlK : Λ.lK < env.length) (hG : 1 ≤ Λ.G) (hWn : 1 ≤ Wn) (hmM : m ≤ M)
    (hV : m + Wn + Kc + 3 * Λ.G + 16 * (Wm + 2 ^ Wn + 4) + Wn + 8 ≤ M)
    (g0 : ∀ xs : List ℕ, ∀ p < m, Sr2lnkrexG W S PB D ν (e0 (env.length + xs.length))
      (env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn Λ.G Kc p) (w0 p) t0)
    (g1 : ∀ xs : List ℕ, ∀ p < m, Sr2lnkrexG W S PB D ν (e1 (env.length + xs.length))
      (env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn Λ.G Kc p) (w1 p) t1)
    (g2 : ∀ xs : List ℕ, ∀ p < m, Sr2lnkrexG W S PB D ν (e2 (env.length + xs.length))
      (env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn Λ.G Kc p) (w2 p) t2)
    (hw0 : ∀ p < m, w0 p ≤ Wm) (hw1 : ∀ p < m, w1 p ≤ Wm) (hw2 : ∀ p < m, w2 p ≤ Wm) :
    Sr2lnkrtTuNxB W S PB D ν
      (fun _ lp => sr2lnkrtTuNxMk3 Λ Wn lp (e0 (lp)) (e1 lp) (e2 lp)) env m
      (fun p => sr2lnkrtTuNxMkV3 ks Wn Λ.G Kc p (w0 p) (w1 p) (w2 p))
      (sr2lnkrtTuNxMkT3 t0 t1 t2 Wm Wn m) := by
  intro xs p hp
  have Hx := H.app (xs ++ [p])
  rw [← List.append_assoc] at Hx
  have vp : (env ++ xs ++ [p]).getD (env ++ xs).length 0 = p := by
    have := sr2lnkrexm_getD_app (env ++ xs) [p] 0
    simpa using this
  have := sr2lnkrtTuNx_mk3 (m := m) (Wm := Wm) (w0 := w0 p) (w1 := w1 p) (w2 := w2 p)
    (t0 := t0) (t1 := t1) (t2 := t2) (e0 := e0 (env.length + xs.length))
    (e1 := e1 (env.length + xs.length)) (e2 := e2 (env.length + xs.length)) Hx hMW
    (by simp <;> omega) vp (by omega) (by simp <;> omega) hG hWn (by omega) (g0 xs p hp)
    (g1 xs p hp) (g2 xs p hp) (hw0 p hp) (hw1 p hp) (hw2 p hp)
  simpa using this

end Sr2lnkrexG

/-- The real-position mask builder. -/
def sr2lnkrtTuNxRlB (WM0 WM1 WM2 : List ℕ) (Λ : Sr2lnkrexrL) (Wn : ℕ) :
    ℕ → ℕ → Sr2lnkrexE := fun _ lp =>
  sr2lnkrtTuNxMk3 Λ Wn lp (sr2lnkrtTuNxMsE WM0 (lp + 6)) (sr2lnkrtTuNxMsE WM1 (lp + 6))
    (sr2lnkrtTuNxMsE WM2 (lp + 6))

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The real mask builder.** -/
theorem sr2lnkrtTuNx_rlB {WM0 WM1 WM2 : List ℕ} {Λ : Sr2lnkrexrL} {env : List ℕ} {P t Kc : ℕ}
    {ks : ℕ → ℕ} (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {M Wn m Wm w0 w1 w2 : ℕ}
    (hMW : (M : ℤ) ≤ W) (hlK : Λ.lK < env.length) (hG : 1 ≤ Λ.G) (hWn : 1 ≤ Wn)
    (hmM : m ≤ M)
    (hV : m + Wn + Kc + 3 * Λ.G + 16 * (Wm + 2 ^ Wn + 4) + Wn + 8 ≤ M)
    (hwm0 : ∀ y ∈ WM0, y ≤ w0) (hwm1 : ∀ y ∈ WM1, y ≤ w1) (hwm2 : ∀ y ∈ WM2, y ≤ w2)
    (h0 : 2 ^ w0 ≤ Wm) (h1 : 2 ^ w1 ≤ Wm) (h2 : 2 ^ w2 ≤ Wm)
    (hM0 : 2 ^ w0 + w0 + WM0.length + Λ.G + 2 ≤ M) (hM1 : 2 ^ w1 + w1 + WM1.length + Λ.G + 2 ≤ M)
    (hM2 : 2 ^ w2 + w2 + WM2.length + Λ.G + 2 ≤ M) :
    Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtTuNxRlB WM0 WM1 WM2 Λ Wn) env m
      (fun p => sr2lnkrtTuNxMkV3 ks Wn Λ.G Kc p
        (2 ^ WM0.getD (p / Wn / 3 / Kc % Λ.G) 0 - 1) (2 ^ WM1.getD (p / Wn / 3 / Kc % Λ.G) 0 - 1)
        (2 ^ WM2.getD (p / Wn / 3 / Kc % Λ.G) 0 - 1))
      (sr2lnkrtTuNxMkT3 (15 * WM0.length + 30 * w0 + 200) (15 * WM1.length + 30 * w1 + 200)
        (15 * WM2.length + 30 * w2 + 200) Wm Wn m) := by
  have key : ∀ (xs : List ℕ) (p : ℕ), (env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn Λ.G Kc p).length =
      env.length + xs.length + 7 ∧ (env.length + xs.length + 6 < env.length + xs.length + 7 ∧
      (env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn Λ.G Kc p).getD (env.length + xs.length + 6) 0 =
        p / Wn / 3 / Kc % Λ.G) := fun xs p =>
    ⟨sr2lnkrtTuNxWd_len env xs p Wn Λ.G Kc, by omega, sr2lnkrtTuNxWd_g env xs p Wn Λ.G Kc⟩
  have hgG : ∀ p, p / Wn / 3 / Kc % Λ.G < Λ.G := fun p => Nat.mod_lt _ (by omega)
  have hl : ∀ (xs : List ℕ) (p : ℕ), env.length + xs.length + 6 <
      (env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn Λ.G Kc p).length := fun xs p => by
    rw [(key xs p).1]; omega
  have mk : ∀ (WM : List ℕ) (w : ℕ), (∀ y ∈ WM, y ≤ w) → 2 ^ w ≤ Wm →
      2 ^ w + w + WM.length + Λ.G + 2 ≤ M →
      ∀ (xs : List ℕ), ∀ p < m, Sr2lnkrexG W S PB D ν (sr2lnkrtTuNxMsE WM (env.length + xs.length + 6))
        (env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn Λ.G Kc p) (2 ^ WM.getD (p / Wn / 3 / Kc % Λ.G) 0 - 1)
        (15 * WM.length + 30 * w + 200) := fun WM w hw hW hM xs p _ => by
    refine sr2lnkrtTuNx_ms (S := S) (PB := PB) (D := D) (ν := ν) ⟨hl xs p, (key xs p).2.2⟩ hw hMW ?_
    have := (hgG p).le
    omega
  exact sr2lnkrtTuNx_mkB3 H hMW hlK hG hWn hmM hV (mk WM0 w0 hwm0 h0 hM0) (mk WM1 w1 hwm1 h1 hM1)
    (mk WM2 w2 hwm2 h2 hM2) (fun p _ => sr2lnkrtTuNx_ms_le hwm0 h0)
    (fun p _ => sr2lnkrtTuNx_ms_le hwm1 h1) (fun p _ => sr2lnkrtTuNx_ms_le hwm2 h2)

end Sr2lnkrexG


theorem sr2lnkrtTuNxRl_bit (a i : ℕ) : (2 ^ a - 1) / 2 ^ i % 2 = if i < a then 1 else 0 := by
  rw [sr2lnkrtEdX_bt_eq, Nat.testBit_two_pow_sub_one]
  by_cases h : i < a <;> simp [h]

section Br

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent)

/-- **The real mask value is `[p ∈ nktReal]`** (on positions), for width lists
`WMk[g] = nktWd g k`. -/
theorem sr2lnkrtTuNxRl_real (t : ℕ) {WM0 WM1 WM2 : List ℕ} {p : ℕ} (hp : p < Γ.nktNPos t)
    (h0 : ∀ g < sr2lnklG ent, WM0.getD g 0 = Γ.nktWd g 0)
    (h1 : ∀ g < sr2lnklG ent, WM1.getD g 0 = Γ.nktWd g 1)
    (h2 : ∀ g < sr2lnklG ent, WM2.getD g 0 = Γ.nktWd g 2) :
    sr2lnkrtTuNxMkV3 Γ.ks Γ.nktW (sr2lnklG ent) Γ.Kc p
      (2 ^ WM0.getD (p / Γ.nktW / 3 / Γ.Kc % sr2lnklG ent) 0 - 1)
      (2 ^ WM1.getD (p / Γ.nktW / 3 / Γ.Kc % sr2lnklG ent) 0 - 1)
      (2 ^ WM2.getD (p / Γ.nktW / 3 / Γ.Kc % sr2lnklG ent) 0 - 1) =
    if p ∈ Γ.nktReal t then 1 else 0 := by
  have hgG := sr2lnkrtTuNxMb_G Γ hp
  have hrb := sr2lnkrtTuNxMb_rb Γ hp
  have hK : Γ.nktK p = p / Γ.nktW % 3 := rfl
  have hC : Γ.nktC p = p / Γ.nktW / 3 % Γ.Kc := rfl
  have hG : Γ.nktG p = p / Γ.nktW / 3 / Γ.Kc % sr2lnklG ent := rfl
  have hI : Γ.nktI p = p % Γ.nktW := rfl
  have hk3 : p / Γ.nktW % 3 < 3 := Nat.mod_lt _ (by norm_num)
  unfold sr2lnkrtTuNxMkV3
  rw [← hK, ← hC, ← hG, ← hI]
  rw [h0 _ hgG, h1 _ hgG, h2 _ hgG]
  have hmem : p ∈ Γ.nktReal t ↔ Γ.nktRB t p = true ∧ Γ.nktI p < Γ.nktWd (Γ.nktG p) (Γ.nktK p) := by
    unfold Sr2lnklGeo.nktReal
    rw [mem_filter, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
  by_cases hc : Γ.nktC p < Γ.ks (Γ.nktG p)
  · rw [if_pos hc]
    have hrb' : Γ.nktRB t p = true := by rw [hrb]; simpa using hc
    have : p ∈ Γ.nktReal t ↔ Γ.nktI p < Γ.nktWd (Γ.nktG p) (Γ.nktK p) := by
      rw [hmem]; simp [hrb']
    by_cases hk0 : Γ.nktK p = 0
    · rw [if_pos hk0, sr2lnkrtTuNxRl_bit]
      by_cases hi : Γ.nktI p < Γ.nktWd (Γ.nktG p) 0
      · rw [if_pos hi, if_pos (this.2 (by rw [hk0]; exact hi))]
      · rw [if_neg hi, if_neg (fun h => hi (by have := this.1 h; rwa [hk0] at this))]
    · by_cases hk1 : Γ.nktK p = 1
      · rw [if_neg hk0, if_pos hk1, sr2lnkrtTuNxRl_bit]
        by_cases hi : Γ.nktI p < Γ.nktWd (Γ.nktG p) 1
        · rw [if_pos hi, if_pos (this.2 (by rw [hk1]; exact hi))]
        · rw [if_neg hi, if_neg (fun h => hi (by have := this.1 h; rwa [hk1] at this))]
      · have hk2 : Γ.nktK p = 2 := by omega
        rw [if_neg hk0, if_neg hk1, if_pos hk2, sr2lnkrtTuNxRl_bit]
        by_cases hi : Γ.nktI p < Γ.nktWd (Γ.nktG p) 2
        · rw [if_pos hi, if_pos (this.2 (by rw [hk2]; exact hi))]
        · rw [if_neg hi, if_neg (fun h => hi (by have := this.1 h; rwa [hk2] at this))]
  · rw [if_neg hc, if_neg]
    rw [hmem]
    have : Γ.nktRB t p = false := by rw [hrb]; simpa using hc
    simp [this]

end Br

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
# Nested kind RAM, wTups front end: the set builders and the per-edge bridges (`ModSr2LayNestedKindRamTuNxS`)

Prefix `sr2lnkrtTuNx`.

**Builders** (ModSr2LayNestedKindRamTuNxE `Sr2lnkrtTuNxB`) from 0/1 builders of `P`, `Q`, `R`
(the EdX masks `[p ∈ nktTgt λ]`, `[p ∈ envF κ]`, `[p ∈ nktReal]`):
* `sr2lnkrtTuNxQB lb eT eE`: `Q = b ? E : T` (`b` at level `lb`; **`Sr2lnkrtTuNxB.sr2lnkrtTuNx_q`**);
* `sr2lnkrtTuNxAnd eA eB`: `A ∧ B` (**`Sr2lnkrtTuNxB.and`**, for `RS = Q ∩ P`);
* `sr2lnkrtTuNxNs eR eP eQ`: `R ∧ ¬P ∧ ¬Q` (**`Sr2lnkrtTuNxB.ns`**, for `NS`).

**Bridges** (pure, any `Γ t fp Y`): `sr2lnkrtTuNx_pk_congr`; **`sr2lnkrtTuNx_erow_eq`**,
**`sr2lnkrtTuNx_ename_eq`** (the values of ModSr2LayNestedKindRamTuNxE are `lab.erow x`,
`lab.ename x` of `sr2lnktLab`), **`sr2lnkrtTuNx_cls_eq`** (the donor class of the frame
`sr2lnkfFrame (Γ.addr …)`), and the set descriptions `sr2lnkrtTuNx_rs_mem`, `_ns_mem`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-! ## 1. Builders -/

/-- `Q = b ? E : T` (`b ∈ {0, 1}` at level `lb`). -/
def sr2lnkrtTuNxQB (lb : ℕ) (eT eE : ℕ → ℕ → Sr2lnkrexE) : ℕ → ℕ → Sr2lnkrexE :=
  fun ℓ' lp => eq (v lb) (c 0) (eT ℓ' lp) (eE ℓ' lp)

/-- `A ∧ B`. -/
def sr2lnkrtTuNxAnd (eA eB : ℕ → ℕ → Sr2lnkrexE) : ℕ → ℕ → Sr2lnkrexE :=
  fun ℓ' lp => mul (eA ℓ' lp) (eB ℓ' lp)

/-- `R ∧ ¬P ∧ ¬Q`. -/
def sr2lnkrtTuNxNs (eR eP eQ : ℕ → ℕ → Sr2lnkrexE) : ℕ → ℕ → Sr2lnkrexE :=
  fun ℓ' lp => mul (eR ℓ' lp) (mul (sub (c 1) (eP ℓ' lp)) (sub (c 1) (eQ ℓ' lp)))

theorem sr2lnkrtTuNx_ite01 (b : Bool) : (if b then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega

namespace Sr2lnkrtTuNxB

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {m : ℕ}

theorem sr2lnkrtTuNx_q {lb : ℕ} {b : Bool} {eT eE : ℕ → ℕ → Sr2lnkrexE} {T E : ℕ → Bool} {tT tE : ℕ}
    (hlb : lb < env.length) (vb : env.getD lb 0 = if b then 1 else 0) (hW1 : (1 : ℤ) ≤ W)
    (hT : Sr2lnkrtTuNxB W S PB D ν eT env m (fun p => if T p then 1 else 0) tT)
    (hE : Sr2lnkrtTuNxB W S PB D ν eE env m (fun p => if E p then 1 else 0) tE) :
    Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtTuNxQB lb eT eE) env m
      (fun p => if (if b then E p else T p) then 1 else 0) (40 + tT + tE) := by
  intro xs p hp
  have hb1 : ((if b then 1 else 0 : ℕ) : ℤ) ≤ W := by
    have := sr2lnkrtTuNx_ite01 b
    exact le_trans (by exact_mod_cast this) hW1
  have gb := Sr2lnkrexG.sr2lnkrtTuNx_vl (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hlb vb
    hb1 (xs ++ [p])
  rw [← List.append_assoc] at gb
  have := Sr2lnkrexG.eq gb (Sr2lnkrexG.c (n := 0) (by omega)) (fun _ => hT xs p hp)
    fun _ => hE xs p hp
  have hv : (if (if b then 1 else 0 : ℕ) = 0 then (if T p then 1 else 0) else
      (if E p then 1 else 0)) = (if (if b then E p else T p) then 1 else 0 : ℕ) := by
    cases b <;> simp
  rw [hv] at this
  exact this.mono (by have := le_max_left tT tE; have := le_max_right tT tE; omega)

theorem and {eA eB : ℕ → ℕ → Sr2lnkrexE} {A B : ℕ → Bool} {tA tB : ℕ}
    (hW1 : (1 : ℤ) ≤ W)
    (hA : Sr2lnkrtTuNxB W S PB D ν eA env m (fun p => if A p then 1 else 0) tA)
    (hB : Sr2lnkrtTuNxB W S PB D ν eB env m (fun p => if B p then 1 else 0) tB) :
    Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtTuNxAnd eA eB) env m
      (fun p => if (A p && B p) then 1 else 0) (tA + tB + 20) := by
  intro xs p hp
  have hv : (if A p then 1 else 0) * (if B p then 1 else 0) = (if (A p && B p) then 1 else 0 : ℕ) := by
    cases A p <;> cases B p <;> rfl
  have hle : (if A p then 1 else 0) * (if B p then 1 else 0) ≤ (1 : ℕ) := by
    rw [hv]; exact sr2lnkrtTuNx_ite01 _
  have := Sr2lnkrexG.mul (hA xs p hp) (hB xs p hp) (le_trans (by exact_mod_cast hle) hW1)
  rw [hv] at this
  exact this

theorem ns {eR eP eQ : ℕ → ℕ → Sr2lnkrexE} {R P Q : ℕ → Bool} {tR tP tQ : ℕ}
    (hW1 : (1 : ℤ) ≤ W)
    (hR : Sr2lnkrtTuNxB W S PB D ν eR env m (fun p => if R p then 1 else 0) tR)
    (hP : Sr2lnkrtTuNxB W S PB D ν eP env m (fun p => if P p then 1 else 0) tP)
    (hQ : Sr2lnkrtTuNxB W S PB D ν eQ env m (fun p => if Q p then 1 else 0) tQ) :
    Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtTuNxNs eR eP eQ) env m
      (fun p => if (R p && !P p && !Q p) then 1 else 0) (tR + tP + tQ + 120) := by
  intro xs p hp
  have g1 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ xs ++ [p]) (n := 1) (by simpa using hW1)
  have gP := Sr2lnkrexG.sub g1 (hP xs p hp)
  have gQ := Sr2lnkrexG.sub g1 (hQ xs p hp)
  have h2 : (1 - (if P p then 1 else 0)) * (1 - (if Q p then 1 else 0)) ≤ (1 : ℕ) := by
    cases P p <;> cases Q p <;> decide
  have gm := Sr2lnkrexG.mul gP gQ (le_trans (by exact_mod_cast h2) hW1)
  have hv : (if R p then 1 else 0) * ((1 - (if P p then 1 else 0)) * (1 - (if Q p then 1 else 0)))
      = (if (R p && !P p && !Q p) then 1 else 0 : ℕ) := by
    cases R p <;> cases P p <;> cases Q p <;> rfl
  have h3 : (if R p then 1 else 0) * ((1 - (if P p then 1 else 0)) * (1 - (if Q p then 1 else 0)))
      ≤ (1 : ℕ) := by rw [hv]; exact sr2lnkrtTuNx_ite01 _
  have := Sr2lnkrexG.mul (hR xs p hp) gm (le_trans (by exact_mod_cast h3) hW1)
  rw [hv] at this
  exact this.mono (by omega)

end Sr2lnkrtTuNxB

/-! ## 2. Pure bridges -/

/-- **Pack and count of a decided set**, with the bits agreeing on the set. -/
theorem sr2lnkrtTuNx_pk_congr {S : Finset ℕ} {m : ℕ} {s : ℕ → Bool}
    (hS : ∀ p, p ∈ S ↔ p < m ∧ s p = true) {f f' : ℕ → Bool} (hf : ∀ p ∈ S, f' p = f p) :
    sr2lvgPack ((range m).filter fun p => s p) f' = sr2lvgPack S f ∧
      ((range m).filter fun p => s p).card = S.card := by
  have e : S = (range m).filter fun p => s p := by ext p; rw [hS p, mem_filter, mem_range]
  subst e
  refine ⟨?_, rfl⟩
  rw [sr2lnkrtTuNx_pack_sum, sr2lnkrtTuNx_pack_sum]
  exact sum_congr rfl fun p hp => by rw [hf p hp]

section Lab

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
  (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (pIn pOut nP : ℕ)



/-- **The donor class** of the nested frame. -/
theorem sr2lnkrtTuNx_cls_eq {numR numJ nP nPv : ℕ} (π : Fin numJ → Fin nPv)
    (φs : ℕ → ℕ → ℕ → ℕ → ℤ) (x : Sr2lcEdge numR numJ nPv) :
    ((sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) φs).cls (x.1, π x.2.1)).val =
      Γ.tag t (π x.2.1).val + Γ.PA t * x.1.val := rfl

/-- `RS` as a decided subset of the positions. -/
theorem sr2lnkrtTuNx_rs_mem {b : Bool} {l κ : ℕ} {T E Pm : ℕ → Bool}
    (hP : ∀ p, p ∈ Γ.nktTgt fp t l ↔ p < Γ.nktNPos t ∧ Pm p = true)
    (hQ : ∀ p, p ∈ sr2lnktQ Γ t fp Y b κ ↔ p < Γ.nktNPos t ∧ (if b then E p else T p) = true) (p : ℕ) :
    p ∈ sr2lnktRS Γ t fp Y b l κ ↔
      p < Γ.nktNPos t ∧ ((if b then E p else T p) && Pm p) = true := by
  unfold sr2lnktRS
  rw [mem_inter, hP, hQ, Bool.and_eq_true]
  tauto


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
# Nested kind RAM, wTups front end: the RS / ZS / NS selectors (`ModSr2LayNestedKindRamTuNxSl`)

Prefix `sr2lnkrtTuNxSl`.
* Builders: `sr2lnkrtTuNxSl_rsB` (`RS = Q ∩ P`: `And (QB lb TB EB) PB`), `sr2lnkrtTuNxSl_nsB`
  (`NS = R ∧ ¬P ∧ ¬Q`: `Ns RB PB (QB lb TB EB)`), values `if b then E p else T p` etc.
* Membership suppliers for `sr2lnkrtTuNx_rs_mem` / `_ns_mem` (ModSr2LayNestedKindRamTuNxS):
  `sr2lnkrtTuNxSl_tgt_mem` (`hP`), `sr2lnkrtTuNxSl_q_mem` (`hQ`, from `Y.env κ = EnvF κ`),
  `sr2lnkrtTuNxSl_real_mem` (`hR`).
ZS = `Q \\ P` is `Q ∧ ¬P`; its builder is `sr2lnkrtTuNxSl_zsB` (value `Q p && !P p`), the donor bits
being those of `ZS` (`sr2lnkrtTuNxDbE`, ModSr2LayNestedKindRamTuNxDb).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- `ZS = Q ∖ P`: `Q ∧ ¬P`. -/
def sr2lnkrtTuNxSlZs (eQ eP : ℕ → ℕ → Sr2lnkrexE) : ℕ → ℕ → Sr2lnkrexE :=
  fun ℓ' lp => Sr2lnkrexE.mul (eQ ℓ' lp) (Sr2lnkrexE.sub (Sr2lnkrexE.c 1) (eP ℓ' lp))

namespace Sr2lnkrtTuNxB

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {m : ℕ}

theorem sr2lnkrtTuNxSl_rsB {lb : ℕ} {b : Bool} {eT eE eP : ℕ → ℕ → Sr2lnkrexE}
    {T E Pm : ℕ → Bool} {tT tE tP : ℕ}
    (hlb : lb < env.length) (vb : env.getD lb 0 = if b then 1 else 0) (hW1 : (1 : ℤ) ≤ W)
    (hT : Sr2lnkrtTuNxB W S PB D ν eT env m (fun p => if T p then 1 else 0) tT)
    (hE : Sr2lnkrtTuNxB W S PB D ν eE env m (fun p => if E p then 1 else 0) tE)
    (hP : Sr2lnkrtTuNxB W S PB D ν eP env m (fun p => if Pm p then 1 else 0) tP) :
    Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtTuNxAnd (sr2lnkrtTuNxQB lb eT eE) eP) env m
      (fun p => if ((if b then E p else T p) && Pm p) then 1 else 0) (40 + tT + tE + tP + 20) :=
  Sr2lnkrtTuNxB.and hW1 (Sr2lnkrtTuNxB.sr2lnkrtTuNx_q hlb vb hW1 hT hE) hP

theorem sr2lnkrtTuNxSl_nsB {lb : ℕ} {b : Bool} {eT eE eP eR : ℕ → ℕ → Sr2lnkrexE}
    {T E Pm Rm : ℕ → Bool} {tT tE tP tR : ℕ}
    (hlb : lb < env.length) (vb : env.getD lb 0 = if b then 1 else 0) (hW1 : (1 : ℤ) ≤ W)
    (hT : Sr2lnkrtTuNxB W S PB D ν eT env m (fun p => if T p then 1 else 0) tT)
    (hE : Sr2lnkrtTuNxB W S PB D ν eE env m (fun p => if E p then 1 else 0) tE)
    (hP : Sr2lnkrtTuNxB W S PB D ν eP env m (fun p => if Pm p then 1 else 0) tP)
    (hR : Sr2lnkrtTuNxB W S PB D ν eR env m (fun p => if Rm p then 1 else 0) tR) :
    Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtTuNxNs eR eP (sr2lnkrtTuNxQB lb eT eE)) env m
      (fun p => if (Rm p && !Pm p && !(if b then E p else T p)) then 1 else 0)
      (tR + tP + (40 + tT + tE) + 120) :=
  Sr2lnkrtTuNxB.ns hW1 hR hP (Sr2lnkrtTuNxB.sr2lnkrtTuNx_q hlb vb hW1 hT hE)

theorem sr2lnkrtTuNxSl_zsB {lb : ℕ} {b : Bool} {eT eE eP : ℕ → ℕ → Sr2lnkrexE}
    {T E Pm : ℕ → Bool} {tT tE tP : ℕ}
    (hlb : lb < env.length) (vb : env.getD lb 0 = if b then 1 else 0) (hW1 : (1 : ℤ) ≤ W)
    (hT : Sr2lnkrtTuNxB W S PB D ν eT env m (fun p => if T p then 1 else 0) tT)
    (hE : Sr2lnkrtTuNxB W S PB D ν eE env m (fun p => if E p then 1 else 0) tE)
    (hP : Sr2lnkrtTuNxB W S PB D ν eP env m (fun p => if Pm p then 1 else 0) tP) :
    Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtTuNxSlZs (sr2lnkrtTuNxQB lb eT eE) eP) env m
      (fun p => if ((if b then E p else T p) && !Pm p) then 1 else 0)
      (40 + tT + tE + (tP + 27 + 10) + 20 + 10) := by
  have hq := Sr2lnkrtTuNxB.sr2lnkrtTuNx_q hlb vb hW1 hT hE
  intro xs p hp
  have g1 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ xs ++ [p]) (n := 1) (by simpa using hW1)
  have gP := Sr2lnkrexG.sub g1 (hP xs p hp)
  have hv : (if (if b then E p else T p) then 1 else 0) * (1 - (if Pm p then 1 else 0)) =
      (if ((if b then E p else T p) && !Pm p) then 1 else 0 : ℕ) := by
    cases (if b then E p else T p) <;> cases Pm p <;> rfl
  have h3 : (if (if b then E p else T p) then 1 else 0) * (1 - (if Pm p then 1 else 0)) ≤ (1 : ℕ) := by
    rw [hv]; exact sr2lnkrtTuNx_ite01 _
  have := Sr2lnkrexG.mul (hq xs p hp) gP (le_trans (by exact_mod_cast h3) hW1)
  rw [hv] at this
  exact this.mono (by omega)

end Sr2lnkrtTuNxB

section Mem

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))

theorem sr2lnkrtTuNxSl_tgt_mem (lam p : ℕ) :
    p ∈ Γ.nktTgt fp t lam ↔ p < Γ.nktNPos t ∧ Γ.nktIsT fp t lam p = true := by
  unfold Sr2lnklGeo.nktTgt; rw [mem_filter, mem_range]

theorem sr2lnkrtTuNxSl_envF_mem (κ p : ℕ) :
    p ∈ sr2lnktEnvF Z t fp κ ↔ p < Γ.nktNPos t ∧ sr2lnktIsE Z t fp κ p = true := by
  unfold sr2lnktEnvF; rw [mem_filter, mem_range]



end Mem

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
# Nested kind RAM, wTups front end: the donor bit builder (`ModSr2LayNestedKindRamTuNxB`)

Prefix `sr2lnkrtTuNx`.
`sr2lnkrtTuNxDbE lDW Wn ℓ lp` (environment length `ℓ`, position `p` at level `lp`, the staged
donor words at the address at level `lDW`): `bit_{p % Wn} ν (DW + p / Wn)`.
**`Sr2lnkrexG.sr2lnkrtTuNx_db`** in the builder form `Sr2lnkrtTuNxB` (value
`sr2lnkrtTuNxDbV Wn wd p = wd (p / Wn) / 2^(p % Wn) % 2`, uniform time `sr2lnkrtTuNxDbT`).
**`sr2lnkrtTuNx_db_eq`**: with the staged words `wd (3β + k) = nktRd (nktBit fp t v a) s g c k`
(`β = (s G + g) Kc + c`), the value at a position `p < nktNPos t` is `[nktBit fp t v a p]`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- **The donor bit** at position level `lp`. -/
def sr2lnkrtTuNxDbE (lDW Wn ℓ lp : ℕ) : Sr2lnkrexE :=
  lett (ld (add (v lDW) (.div (v lp) (c Wn))))
    (lett (sr2lnkrexmMd (ℓ + 1) (v lp) (c Wn)) (sr2lnkrtEdXBt (ℓ + 2) ℓ (ℓ + 1)))

/-- Its value. -/
def sr2lnkrtTuNxDbV (Wn : ℕ) (wd : ℕ → ℕ) (p : ℕ) : ℕ := wd (p / Wn) / 2 ^ (p % Wn) % 2

/-- Its time. -/
def sr2lnkrtTuNxDbT (Wn N Wm : ℕ) : ℕ :=
  2 * (30 * N + 35) + 30 * Wn + sr2lnkrexmLdT Wm (2 ^ Wn) + sr2lnkrexmLdT Wm 2 + 1000

/-- Its time with the QUOTIENT bound `Q` (`p / Wn ≤ Q` for `p ≤ N`) instead of the position bound:
`sr2lnkrtTuNxDbT Wn N Wm = sr2lnkrtTuNxDbT2 Wn N Wm` (`rfl`). QT audit: use `Q = N / Wn`. -/
def sr2lnkrtTuNxDbT2 (Wn Q Wm : ℕ) : ℕ :=
  2 * (30 * Q + 35) + 30 * Wn + sr2lnkrexmLdT Wm (2 ^ Wn) + sr2lnkrexmLdT Wm 2 + 1000


namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The donor bit builder** (quotient-bound form: time `sr2lnkrtTuNxDbT2 Wn Q Wm`, `Q ≥ N / Wn`). -/
theorem sr2lnkrtTuNx_db2 {env : List ℕ} {lDW DW Wn N Q nW Wm M : ℕ} {wd : ℕ → ℕ} (hQ : N / Wn ≤ Q)
    (hl : lDW < env.length) (vDW : env.getD lDW 0 = DW) (hW1 : 1 ≤ Wn) (hN : N ≤ nW * Wn)
    (hwd : ∀ j < nW, ν (DW + j) = wd j) (hwm : ∀ j < nW, wd j ≤ Wm)
    (hDW : DW + nW ≤ PB ∨ PB + D ≤ DW) (hDS : DW + nW ≤ S) (hSW : (S : ℤ) ≤ W)
    (hMW : (M : ℤ) ≤ W) (hM : 16 * (Wm + 2 ^ Wn + 4) + Wn + N + DW + nW + 2 ≤ M) :
    Sr2lnkrtTuNxB W S PB D ν (fun ℓ lp => sr2lnkrtTuNxDbE lDW Wn ℓ lp) env N
      (sr2lnkrtTuNxDbV Wn wd) (sr2lnkrtTuNxDbT2 Wn Q Wm) := by
  intro xs p hp
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  set L := env.length + xs.length with hL
  set e := env ++ xs ++ [p] with he
  have el : e.length = L + 1 := by simp [he, hL]; omega
  have vp : L < e.length ∧ e.getD L 0 = p := by
    refine ⟨by omega, ?_⟩
    have := sr2lnkrexm_getD_app (env ++ xs) [p] 0
    simp only [List.length_append, Nat.add_zero] at this; rw [he, hL, this]; rfl
  have vD : lDW < e.length ∧ e.getD lDW 0 = DW := by
    refine ⟨by omega, ?_⟩
    rw [he, List.append_assoc, sr2lnkrexm_getD_left _ hl, vDW]
  have hq : p / Wn < nW := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  have hpi : p % Wn < Wn := Nat.mod_lt _ (by omega)
  have hqp : p / Wn ≤ p := Nat.div_le_self _ _
  have ds : srDivNatSteps p Wn ≤ 30 * Q + 35 := by
    unfold srDivNatSteps
    have := Nat.div_le_div_right (c := Wn) hp.le
    omega
  have h2W : 1 ≤ 2 ^ Wn := Nat.one_le_two_pow
  -- the word
  have gq := div (vat vp.1 vp.2 (hWn p (by omega)))
    (c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (n := Wn) (hWn Wn (by omega)))
    (by omega) (hWn _ (by omega))
  have gi0 := fun (e1 : List ℕ) (he1l : e1.length = L + 2) (hp1 : L < e1.length ∧ e1.getD L 0 = p) =>
    md (W := W) (S := S) (PB := PB) (D := D) (ν := ν) he1l
      (vat (env := e1) hp1.1 hp1.2 (hWn p (by omega)))
      (c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e1 ++ [p]) (n := Wn)
        (hWn Wn (by omega))) (by omega) (hWn _ (by omega))
  unfold sr2lnkrtTuNxDbV
  generalize hq0 : p / Wn = q0 at hq hqp gq ds ⊢
  generalize hi0 : p % Wn = i0 at hpi gi0 ⊢
  have gA := add (vat vD.1 vD.2 (hWn DW (by omega))) gq (hWn _ (by omega))
  have hwq := hwm _ hq
  have hS1 : DW + q0 < S := by omega
  have hO1 : DW + q0 < PB ∨ PB + D ≤ DW + q0 := by
    rcases hDW with h | h
    · left; omega
    · right; omega
  have gw := ldv gA hS1 hO1 (hwd _ hq) (hWn _ (by omega))
  -- the bit index
  set e1 := e ++ [wd q0] with he1
  have e1l : e1.length = L + 2 := by simp [he1, el]
  have gi := gi0 e1 e1l ⟨by omega, by rw [he1, sr2lnkrexm_getD_left _ vp.1, vp.2]⟩
  have h2 : 2 ^ i0 ≤ 2 ^ Wn := Nat.pow_le_pow_right (by norm_num) hpi.le
  have gb := sr2lnkrtEdX_bt (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := e1 ++ [i0]) (ℓ := L + 3) (lw := L + 1) (li := L + 2) (w := wd q0)
    (i := i0) (M := M) (by simp [e1l]) (by omega) (by omega)
    (by rw [sr2lnkrexm_getD_left _ (by omega), he1, ← el]
        simpa using sr2lnkrexm_getD_app e [wd q0] 0)
    (by rw [← e1l]; simpa using sr2lnkrexm_getD_app e1 [i0] 0) hMW (by omega)
  have all := lett gw (lett gi gb)
  refine all.mono ?_
  unfold sr2lnkrtTuNxDbT2 sr2lnkrtEdXBtT
  have := sr2lnkrexm_ldT_mono hwq h2
  have := sr2lnkrexm_ldT_mono hwq (le_refl 2)
  omega

/-- **The donor bit builder** (original form, `Q = N`). -/
theorem sr2lnkrtTuNx_db {env : List ℕ} {lDW DW Wn N nW Wm M : ℕ} {wd : ℕ → ℕ}
    (hl : lDW < env.length) (vDW : env.getD lDW 0 = DW) (hW1 : 1 ≤ Wn) (hN : N ≤ nW * Wn)
    (hwd : ∀ j < nW, ν (DW + j) = wd j) (hwm : ∀ j < nW, wd j ≤ Wm)
    (hDW : DW + nW ≤ PB ∨ PB + D ≤ DW) (hDS : DW + nW ≤ S) (hSW : (S : ℤ) ≤ W)
    (hMW : (M : ℤ) ≤ W) (hM : 16 * (Wm + 2 ^ Wn + 4) + Wn + N + DW + nW + 2 ≤ M) :
    Sr2lnkrtTuNxB W S PB D ν (fun ℓ lp => sr2lnkrtTuNxDbE lDW Wn ℓ lp) env N
      (sr2lnkrtTuNxDbV Wn wd) (sr2lnkrtTuNxDbT Wn N Wm) :=
  sr2lnkrtTuNx_db2 (Q := N) (Nat.div_le_self _ _) hl vDW hW1 hN hwd hwm hDW hDS hSW hMW hM

end Sr2lnkrexG

/-! ## Bridge -/

section Geo

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent)

/-- **The donor bit on the instance.** -/
theorem sr2lnkrtTuNx_db_eq (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {t v a : ℕ} {wd : ℕ → ℕ}
    (hwd : ∀ β < t * sr2lnklG ent * Γ.Kc, ∀ k < 3, wd (3 * β + k) =
      Γ.nktRd (Γ.nktBit fp t v a) (β / Γ.Kc / sr2lnklG ent) (β / Γ.Kc % sr2lnklG ent)
        (β % Γ.Kc) k)
    {p : ℕ} (hp : p < Γ.nktNPos t) :
    sr2lnkrtTuNxDbV Γ.nktW wd p = if Γ.nktBit fp t v a p then 1 else 0 := by
  unfold sr2lnkrtTuNxDbV Sr2lnklGeo.nktNPos at *
  have hW0 : 0 < Γ.nktW := Nat.succ_pos _
  have hG0 : 0 < sr2lnklG ent := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  have hK0 : 0 < Γ.Kc := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  set β := p / Γ.nktW / 3 with hβ
  set k := p / Γ.nktW % 3 with hk
  have hpw : p / Γ.nktW = 3 * β + k := by rw [hβ, hk]; omega
  have hβl : β < t * sr2lnklG ent * Γ.Kc := by
    rw [hβ, Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc p < t * sr2lnklG ent * Γ.Kc * 3 * Γ.nktW := hp
      _ = t * sr2lnklG ent * Γ.Kc * (Γ.nktW * 3) := by ring
  have hkl : k < 3 := Nat.mod_lt _ (by norm_num)
  have hs : β / Γ.Kc / sr2lnklG ent < t := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc β < t * sr2lnklG ent * Γ.Kc := hβl
      _ = t * (Γ.Kc * sr2lnklG ent) := by ring
  have hpos : p = Γ.nktPos (β / Γ.Kc / sr2lnklG ent) (β / Γ.Kc % sr2lnklG ent) (β % Γ.Kc) k
      (p % Γ.nktW) := by
    unfold Sr2lnklGeo.nktPos
    have e1 : (β / Γ.Kc / sr2lnklG ent * sr2lnklG ent + β / Γ.Kc % sr2lnklG ent) = β / Γ.Kc :=
      Nat.div_add_mod' _ _
    have e2 : β / Γ.Kc * Γ.Kc + β % Γ.Kc = β := Nat.div_add_mod' _ _
    rw [e1, e2, show β * 3 + k = p / Γ.nktW by omega, Nat.div_add_mod']
  rw [hpw, hwd β hβl k hkl]
  conv_rhs => rw [hpos]
  rw [sr2lnkrtEdX_bt_eq, Γ.sr2lnkrtEdNb_bit fp hs (Nat.mod_lt _ hG0) (Nat.mod_lt _ hK0) hkl
    (Nat.mod_lt _ hW0)]

end Geo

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
# Nested kind RAM, wTups front end: the rebuilt donor word (`ModSr2LayNestedKindRamTuNxW`)

Prefix `sr2lnkrtTuNx`. Generic half (bridge in TuNxWb).

The WB staging word `r = 3β + k` of a tuple at child row `ρ` (levels `lr`, `lρ`; environment
length `ℓ`): `Σ_{i < Wn} 2^i · F(r·Wn + i)` with
`F(p) = RS(p) ? bit_{rank_RS(p)}(ρ) : ZS(p) ? db(p) : 0`, where `RS`, `ZS` are membership
builders and `db` the donor bit (all position builders in the `Sr2lnkrtTuNxB` form, position
last), and `rank_RS(p) = |{p' < p : RS p'}|` (the count loop `sr2lnkrtTuNxCt`).
**`Sr2lnkrexG.sr2lnkrtTuNx_wb`**: value `sr2lnkrtTuNxWbV`, time `sr2lnkrtTuNxWbT` (uniform).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The bit at position `p` (environment length `ℓ + 2`, `p` at level `ℓ + 1`). -/
def sr2lnkrtTuNxWbF (ℓ lρ : ℕ) (eRS eZS eDb : ℕ → ℕ → Sr2lnkrexE) : Sr2lnkrexE :=
  .eq (eRS (ℓ + 2) (ℓ + 1)) (c 0)
    (.eq (eZS (ℓ + 2) (ℓ + 1)) (c 0) (c 0) (eDb (ℓ + 2) (ℓ + 1)))
    (lett (sr2lnkrtTuNxCt (ℓ + 2) (ℓ + 1) eRS) (sr2lnkrtEdXBt (ℓ + 3) lρ (ℓ + 2)))

/-- **The rebuilt donor word.** -/
def sr2lnkrtTuNxWbE (ℓ lr lρ Wn : ℕ) (eRS eZS eDb : ℕ → ℕ → Sr2lnkrexE) : Sr2lnkrexE :=
  red .sum (c Wn) (c 0)
    (lett (add (mul (v lr) (c Wn)) (v ℓ))
      (mul (pow2 (v ℓ)) (sr2lnkrtTuNxWbF ℓ lρ eRS eZS eDb)))

/-- The bit value. -/
def sr2lnkrtTuNxWbB (ρ : ℕ) (sR sZ : ℕ → Bool) (db : ℕ → ℕ) (p : ℕ) : ℕ :=
  if sR p then ρ / 2 ^ ((range p).filter fun q => sR q).card % 2
  else if sZ p then db p else 0

/-- **Its value.** -/
def sr2lnkrtTuNxWbV (Wn r ρ : ℕ) (sR sZ : ℕ → Bool) (db : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range Wn, 2 ^ i * sr2lnkrtTuNxWbB ρ sR sZ db (r * Wn + i)

/-- The time of one bit. -/
def sr2lnkrtTuNxWbFT (N tR tZ tD Cb R : ℕ) : ℕ :=
  2 * tR + tZ + tD + sr2lnkrtTuNxCtT N tR + 500 + 30 * Cb + sr2lnkrexmLdT R (2 ^ Cb) +
    sr2lnkrexmLdT R 2 + 100

/-- **Its time.** -/
def sr2lnkrtTuNxWbT (Wn N tR tZ tD Cb R : ℕ) : ℕ :=
  100 + Wn * (sr2lnkrtTuNxWbFT N tR tZ tD Cb R + 30 * Wn + 400)

theorem sr2lnkrtTuNx_wbB_le (ρ : ℕ) (sR sZ : ℕ → Bool) {db : ℕ → ℕ} (hdb : ∀ p, db p ≤ 1)
    (p : ℕ) : sr2lnkrtTuNxWbB ρ sR sZ db p ≤ 1 := by
  unfold sr2lnkrtTuNxWbB
  split_ifs
  · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
  · exact hdb p
  · exact Nat.zero_le _

theorem sr2lnkrtTuNx_wbV_lt (Wn r ρ : ℕ) (sR sZ : ℕ → Bool) {db : ℕ → ℕ}
    (hdb : ∀ p, db p ≤ 1) : sr2lnkrtTuNxWbV Wn r ρ sR sZ db < 2 ^ Wn := by
  unfold sr2lnkrtTuNxWbV
  calc ∑ i ∈ range Wn, 2 ^ i * sr2lnkrtTuNxWbB ρ sR sZ db (r * Wn + i)
      ≤ ∑ i ∈ range Wn, 2 ^ i :=
        sum_le_sum fun i _ => by
          have := sr2lnkrtTuNx_wbB_le ρ sR sZ hdb (r * Wn + i)
          calc 2 ^ i * _ ≤ 2 ^ i * 1 := Nat.mul_le_mul_left _ this
            _ = 2 ^ i := by ring
    _ < 2 ^ Wn := by
        have := Nat.geomSum_eq (le_refl 2) Wn
        simp only [show 2 - 1 = 1 from rfl, Nat.div_one] at this
        rw [this]; have := Nat.one_le_two_pow (n := Wn); omega

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **One bit** (at `env ++ [i, p]`). -/
theorem sr2lnkrtTuNx_wbf {env : List ℕ} {ℓ lρ N ρ Cb R M i p tR tZ tD : ℕ}
    {eRS eZS eDb : ℕ → ℕ → Sr2lnkrexE} {sR sZ : ℕ → Bool} {db : ℕ → ℕ}
    (hℓ : env.length = ℓ) (hlρ : lρ < ℓ) (vρ : env.getD lρ 0 = ρ)
    (hR : Sr2lnkrtTuNxB W S PB D ν eRS env N (fun p => if sR p then 1 else 0) tR)
    (hZ : Sr2lnkrtTuNxB W S PB D ν eZS env N (fun p => if sZ p then 1 else 0) tZ)
    (hD : Sr2lnkrtTuNxB W S PB D ν eDb env N db tD)
    (hp : p < N) (hCb : ((range N).filter fun q => sR q).card ≤ Cb) (hρ : ρ ≤ R)
    (hMW : (M : ℤ) ≤ W) (hM : 16 * (R + 2 ^ Cb + 4) + Cb + N + 2 ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuNxWbF ℓ lρ eRS eZS eDb) (env ++ [i, p])
      (sr2lnkrtTuNxWbB ρ sR sZ db p) (sr2lnkrtTuNxWbFT N tR tZ tD Cb R) := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have e2 : (env ++ [i, p]).length = ℓ + 2 := by simp [hℓ]
  have gR := (hR [i] p hp)
  have gZ := (hZ [i] p hp)
  have gD := (hD [i] p hp)
  simp only [hℓ, List.length_singleton, List.append_assoc, List.cons_append,
    List.nil_append] at gR gZ gD
  have c0 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [i, p]) (n := 0)
    (hWn 0 (by omega))
  -- the rank and the bit
  set rk := ((range p).filter fun q => sR q).card with hrk
  have hrkC : rk ≤ Cb := by
    refine le_trans (card_le_card fun q hq => ?_) hCb
    simp only [mem_filter, mem_range] at hq ⊢; exact ⟨by omega, hq.2⟩
  have hpW : (p : ℤ) + 1 ≤ W := by have := hWn (p + 1) (by omega); push_cast at this; exact this
  have gC := sr2lnkrtTuNx_ct (W := W) (S := S) (PB := PB) (D := D) (ν := ν) sR e2
    (lm := ℓ + 1) (by omega) (by rw [← hℓ]; simpa using sr2lnkrexm_getD_app env [i, p] 1) hpW
    (fun q hq x y => (hR.sr2lnkrtTuNx_app [i, p]).two e2 q (by omega) x y)
  have h2 : 2 ^ rk ≤ 2 ^ Cb := Nat.pow_le_pow_right (by norm_num) hrkC
  have gB := sr2lnkrtEdX_bt (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ [i, p] ++ [rk]) (ℓ := ℓ + 3) (lw := lρ) (li := ℓ + 2) (w := ρ) (i := rk)
    (M := M) (by simp [hℓ]) (by omega) (by omega)
    (by rw [List.append_assoc, sr2lnkrexm_getD_left _ (by omega), vρ])
    (by rw [← e2]; simpa using sr2lnkrexm_getD_app (env ++ [i, p]) [rk] 0) hMW (by omega)
  have gL := lett gC gB
  have inner := eq gZ c0 (fun _ => c0) (fun _ => gD)
  have outer := eq gR c0 (fun _ => inner) (fun _ => gL)
  have hv : (if (if sR p then 1 else 0) = 0 then (if (if sZ p then 1 else 0) = 0 then 0 else db p)
      else ρ / 2 ^ rk % 2) = sr2lnkrtTuNxWbB ρ sR sZ db p := by
    unfold sr2lnkrtTuNxWbB; cases sR p <;> cases sZ p <;> simp [hrk]
  rw [hv] at outer
  refine outer.mono ?_
  unfold sr2lnkrtTuNxWbFT sr2lnkrtEdXBtT
  simp only [max_def]
  have := sr2lnkrexm_ldT_mono hρ h2
  have := sr2lnkrexm_ldT_mono hρ (le_refl 2)
  have : sr2lnkrtTuNxCtT p tR ≤ sr2lnkrtTuNxCtT N tR := by
    unfold sr2lnkrtTuNxCtT; have := Nat.mul_le_mul_right (tR + 120) hp.le; omega
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
/-- **The rebuilt donor word.** -/
theorem sr2lnkrtTuNx_wb {env : List ℕ} {ℓ lr lρ Wn N r ρ Cb R M tR tZ tD : ℕ}
    {eRS eZS eDb : ℕ → ℕ → Sr2lnkrexE} {sR sZ : ℕ → Bool} {db : ℕ → ℕ}
    (hℓ : env.length = ℓ) (hlr : lr < ℓ) (vr : env.getD lr 0 = r) (hlρ : lρ < ℓ)
    (vρ : env.getD lρ 0 = ρ)
    (hR : Sr2lnkrtTuNxB W S PB D ν eRS env N (fun p => if sR p then 1 else 0) tR)
    (hZ : Sr2lnkrtTuNxB W S PB D ν eZS env N (fun p => if sZ p then 1 else 0) tZ)
    (hD : Sr2lnkrtTuNxB W S PB D ν eDb env N db tD) (hdb : ∀ p, db p ≤ 1)
    (hW1 : 1 ≤ Wn) (hN : (r + 1) * Wn ≤ N) (hCb : ((range N).filter fun q => sR q).card ≤ Cb)
    (hρ : ρ ≤ R) (hMW : (M : ℤ) ≤ W)
    (hM : 16 * (R + 2 ^ Cb + 4) + Cb + N + 2 ^ Wn + Wn + 2 ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuNxWbE ℓ lr lρ Wn eRS eZS eDb) env
      (sr2lnkrtTuNxWbV Wn r ρ sR sZ db) (sr2lnkrtTuNxWbT Wn N tR tZ tD Cb R) := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have hrN : r * Wn + Wn ≤ N := by rw [Nat.add_mul, Nat.one_mul] at hN; exact hN
  have hiW : ∀ i < Wn, 2 ^ i ≤ 2 ^ Wn := fun i hi => Nat.pow_le_pow_right (by norm_num) hi.le
  have hrle : r ≤ r * Wn := Nat.le_mul_of_pos_right _ hW1
  have h2C : 1 ≤ 2 ^ Cb := Nat.one_le_two_pow
  have h2W : 1 ≤ 2 ^ Wn := Nat.one_le_two_pow
  generalize hRW : r * Wn = rW at hrN hrle ⊢
  have gs := sum (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (m := Wn)
    (b := Sr2lnkrexE.lett (.add (.mul (.v lr) (.c Wn)) (.v ℓ))
      (.mul (.pow2 (.v ℓ)) (sr2lnkrtTuNxWbF ℓ lρ eRS eZS eDb)))
    (fun i => 2 ^ i * sr2lnkrtTuNxWbB ρ sR sZ db (rW + i))
    (c (n := Wn) (hWn Wn (by omega)))
    (by have := hWn (Wn + 1) (by omega); push_cast at this; exact this)
    (tb := sr2lnkrtTuNxWbFT N tR tZ tD Cb R + 30 * Wn + 300) (fun i hi => by
      have e1 : (env ++ [i]).length = ℓ + 1 := by simp [hℓ]
      have gr := sr2lnkrtTuNx_vl (S := S) (PB := PB) (D := D) (ν := ν) (by omega) vr
        (hWn r (by omega)) [i]
      have gi := sr2lnkrtTuNx_vb (S := S) (PB := PB) (D := D) (ν := ν) (env := env) [i]
        (i := 0) (k := ℓ) (y := i) (by omega) (by simp) rfl (hWn i (by omega))
      have gm := mul gr (c (n := Wn) (hWn Wn (by omega))) (hWn _ (by rw [hRW]; omega))
      rw [hRW] at gm
      have gp := add gm gi (hWn _ (by omega))
      have gF := sr2lnkrtTuNx_wbf (i := i) (p := rW + i) hℓ hlρ vρ hR hZ hD (by omega) hCb hρ
        hMW (by omega)
      have gi' := sr2lnkrtTuNx_vb (S := S) (PB := PB) (D := D) (ν := ν) (env := env) [i, rW + i]
        (i := 0) (k := ℓ) (y := i) (by omega) (by simp) rfl (hWn i (by omega))
      have gw := pow2 gi' (hWn _ (by have := hiW i hi; omega))
      have hb1 := sr2lnkrtTuNx_wbB_le ρ sR sZ hdb (rW + i)
      have gt := mul gw gF (hWn _ (by
        have := Nat.mul_le_mul (hiW i hi) hb1; omega))
      rw [show env ++ [i, rW + i] = env ++ [i] ++ [rW + i] by simp] at gt
      exact (lett gp gt).mono (by have := hi; omega))
    (hWn _ (by
      have := sr2lnkrtTuNx_wbV_lt Wn r ρ sR sZ hdb; unfold sr2lnkrtTuNxWbV at this
      rw [hRW] at this; omega))
  unfold sr2lnkrtTuNxWbV; rw [hRW]
  refine gs.mono ?_
  unfold sr2lnkrtTuNxWbT
  have := Nat.mul_le_mul_left Wn (show sr2lnkrtTuNxWbFT N tR tZ tD Cb R + 30 * Wn + 300 + 50 ≤
    sr2lnkrtTuNxWbFT N tR tZ tD Cb R + 30 * Wn + 400 by omega)
  omega

end Sr2lnkrexG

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
# Nested kind RAM, wTups front end: the rebuilt donor word, bridge (`ModSr2LayNestedKindRamTuNxWb`)

Prefix `sr2lnkrtTuNx`. Pure.
* `sr2lnkrtTuNx_wbB_F`: the bit value `sr2lnkrtTuNxWbB ρ sR sZ db p` is `[sr2lnktF … z ρ 0 p]`
  when `sR`, `sZ` decide `RS`, `ZS`, `z = pack(ZS, f)` and `db = [f]` on `ZS`.
* **`sr2lnkrtTuNx_wb_eq`**: with `r = 3β + k`, `β = (s G + g) Kc + c` (`g < G`, `c < Kc`,
  `k < 3`), `Wn = nktW` and `Q ⊆ real`, the word `sr2lnkrtTuNxWbV Wn r ρ sR sZ db` is
  `Γ.nktRd (sr2lnktF Γ t fp Y b l κ z ρ 0) s g c k`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Lab

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)

theorem sr2lnkrtTuNx_rank_eq {RS : Finset ℕ} {sR : ℕ → Bool} (hR : ∀ p, sR p = true ↔ p ∈ RS)
    (p : ℕ) : ((range p).filter fun q => sR q).card = sr2lvgRank RS p := by
  unfold sr2lvgRank; congr 1; ext q; simp only [mem_filter, mem_range, hR]; tauto

/-- **The bit value is the rebuilt donor bit.** -/
theorem sr2lnkrtTuNx_wbB_F {b : Bool} {l κ ρ : ℕ} {sR sZ : ℕ → Bool} {db : ℕ → ℕ}
    (f : ℕ → Bool) (hR : ∀ p, sR p = true ↔ p ∈ sr2lnktRS Γ t fp Y b l κ)
    (hZ : ∀ p, sZ p = true ↔ p ∈ sr2lnktZS Γ t fp Y b l κ)
    (hdb : ∀ p ∈ sr2lnktZS Γ t fp Y b l κ, db p = if f p then 1 else 0) (p : ℕ) :
    sr2lnkrtTuNxWbB ρ sR sZ db p =
      if sr2lnktF Γ t fp Y b l κ (sr2lvgPack (sr2lnktZS Γ t fp Y b l κ) f) ρ 0 p then 1 else 0 := by
  unfold sr2lnkrtTuNxWbB sr2lnktF
  by_cases h1 : p ∈ sr2lnktRS Γ t fp Y b l κ
  · rw [if_pos ((hR p).2 h1), if_pos h1, sr2lnkrtTuNx_rank_eq hR, sr2lnkrtEdX_bt_eq]
  · have h1' : sR p = false := by
      rcases h : sR p; rfl; exact absurd ((hR p).1 h) h1
    rw [h1', if_neg h1]
    by_cases h2 : p ∈ sr2lnktZS Γ t fp Y b l κ
    · rw [if_pos ((hZ p).2 h2), if_pos h2, sr2lvg_pack_testBit f h2, hdb p h2]
      simp
    · have h2' : sZ p = false := by
        rcases h : sZ p; rfl; exact absurd ((hZ p).1 h) h2
      rw [h2', if_neg h2]
      split_ifs <;> simp_all

theorem sr2lnkrtTuNx_F_real {b : Bool} {l κ z ρ p : ℕ}
    (hQ : sr2lnktQ Γ t fp Y b κ ⊆ Γ.nktReal t)
    (h : sr2lnktF Γ t fp Y b l κ z ρ 0 p = true) : p ∈ Γ.nktReal t := by
  unfold sr2lnktF at h
  split_ifs at h with h1 h2 h3
  · exact hQ (mem_inter.1 h1).1
  · exact hQ (mem_sdiff.1 h2).1
  · simp at h

/-- **The rebuilt donor word on the instance.** -/
theorem sr2lnkrtTuNx_wb_eq {b : Bool} {l κ ρ Wn r s g c k : ℕ} {sR sZ : ℕ → Bool}
    {db : ℕ → ℕ} (f : ℕ → Bool) (hR : ∀ p, sR p = true ↔ p ∈ sr2lnktRS Γ t fp Y b l κ)
    (hZ : ∀ p, sZ p = true ↔ p ∈ sr2lnktZS Γ t fp Y b l κ)
    (hdb : ∀ p ∈ sr2lnktZS Γ t fp Y b l κ, db p = if f p then 1 else 0)
    (hQ : sr2lnktQ Γ t fp Y b κ ⊆ Γ.nktReal t) (hg : g < sr2lnklG ent) (hc : c < Γ.Kc)
    (hk : k < 3) (hr : r = ((s * sr2lnklG ent + g) * Γ.Kc + c) * 3 + k) (hWn : Wn = Γ.nktW) :
    sr2lnkrtTuNxWbV Wn r ρ sR sZ db =
      Γ.nktRd (sr2lnktF Γ t fp Y b l κ (sr2lvgPack (sr2lnktZS Γ t fp Y b l κ) f) ρ 0) s g c k := by
  set F := sr2lnktF Γ t fp Y b l κ (sr2lvgPack (sr2lnktZS Γ t fp Y b l κ) f) ρ 0 with hFd
  have hpos : ∀ i, r * Wn + i = Γ.nktPos s g c k i := fun i => by
    rw [hr, hWn]; rfl
  have hWd : Γ.nktWd g k ≤ Wn := hWn ▸ (Γ.nkt_wd_lt hg k).le
  unfold sr2lnkrtTuNxWbV Sr2lnklGeo.nktRd
  rw [sr2lnkrtTuNx_enc_sum]
  rw [← Finset.sum_range_add_sum_Ico _ hWd]
  have hz : ∑ i ∈ Ico (Γ.nktWd g k) Wn, 2 ^ i * sr2lnkrtTuNxWbB ρ sR sZ db (r * Wn + i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [mem_Ico] at hi
    rw [sr2lnkrtTuNx_wbB_F Γ t fp Y f hR hZ hdb, ← hFd, hpos]
    have : F (Γ.nktPos s g c k i) = false := by
      rcases h : F (Γ.nktPos s g c k i); rfl
      have hm := sr2lnkrtTuNx_F_real Γ t fp Y hQ h
      simp only [Sr2lnklGeo.nktReal, mem_filter] at hm
      obtain ⟨d1, d2, -, d4, -⟩ := Γ.nkt_pos_dec (s := s) hg hc hk (hWn ▸ hi.2)
      rw [d1, d2, d4] at hm
      omega
    rw [this]; simp
  rw [hz, Nat.add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [sr2lnkrtTuNx_wbB_F Γ t fp Y f hR hZ hdb, ← hFd, hpos, mul_comm]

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
# Nested kind RAM, wTups: the name-staged donor word (`ModSr2LayNestedKindRamTuDpW`)

Prefix `sr2lnkrtTuDp`. Pure. The DP decode (`sr2lnktDP`) reads the pool of the donor bits
`sr2lnktF … z 0 nm` (child row `0`, name bits `nm`). The staged words for it are the WB word
builder `sr2lnkrtTuNxWbE` with the *NS* selector in the row slot and `ρ := nm`:
* **`sr2lnkrtTuDp_wbB_F`**: the bit value `sr2lnkrtTuNxWbB nm sN sZ db p` is `[sr2lnktF … z 0 nm p]`
  when `sN`, `sZ` decide `NS`, `ZS`, `z = pack(ZS, f)` and `db = [f]` on `ZS`;
* **`sr2lnkrtTuDp_wb_eq`**: the word `sr2lnkrtTuNxWbV Wn r nm sN sZ db` is
  `nktRd (sr2lnktF … z 0 nm) s g c k` (`r = 3β + k`, `Wn = nktW`, `Q ⊆ real`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Lab

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)

/-- **The bit value is the name-rebuilt donor bit.** -/
theorem sr2lnkrtTuDp_wbB_F {b : Bool} {l κ nm : ℕ} {sN sZ : ℕ → Bool} {db : ℕ → ℕ}
    (f : ℕ → Bool) (hN : ∀ p, sN p = true ↔ p ∈ sr2lnktNS Γ t fp Y b l κ)
    (hZ : ∀ p, sZ p = true ↔ p ∈ sr2lnktZS Γ t fp Y b l κ)
    (hdb : ∀ p ∈ sr2lnktZS Γ t fp Y b l κ, db p = if f p then 1 else 0) (p : ℕ) :
    sr2lnkrtTuNxWbB nm sN sZ db p =
      if sr2lnktF Γ t fp Y b l κ (sr2lvgPack (sr2lnktZS Γ t fp Y b l κ) f) 0 nm p then 1 else 0 := by
  unfold sr2lnkrtTuNxWbB sr2lnktF
  by_cases h1 : p ∈ sr2lnktRS Γ t fp Y b l κ
  · have hn : p ∉ sr2lnktNS Γ t fp Y b l κ := by
      simp only [sr2lnktRS, sr2lnktNS, mem_inter, mem_sdiff] at h1 ⊢; tauto
    have hz : p ∉ sr2lnktZS Γ t fp Y b l κ := by
      simp only [sr2lnktRS, sr2lnktZS, mem_inter, mem_sdiff] at h1 ⊢; tauto
    have hn' : sN p = false := by
      rcases h : sN p; rfl; exact absurd ((hN p).1 h) hn
    have hz' : sZ p = false := by
      rcases h : sZ p; rfl; exact absurd ((hZ p).1 h) hz
    rw [hn', hz', if_pos h1]; simp
  · rw [if_neg h1]
    by_cases h2 : p ∈ sr2lnktZS Γ t fp Y b l κ
    · have hn : p ∉ sr2lnktNS Γ t fp Y b l κ := by
        simp only [sr2lnktZS, sr2lnktNS, mem_sdiff] at h2 ⊢; tauto
      have hn' : sN p = false := by
        rcases h : sN p; rfl; exact absurd ((hN p).1 h) hn
      rw [hn', if_pos ((hZ p).2 h2), if_pos h2, sr2lvg_pack_testBit f h2, hdb p h2]
      simp
    · rw [if_neg h2]
      by_cases h3 : p ∈ sr2lnktNS Γ t fp Y b l κ
      · rw [if_pos ((hN p).2 h3), if_pos h3, sr2lnkrtTuNx_rank_eq hN, sr2lnkrtEdX_bt_eq]
      · have hn' : sN p = false := by
          rcases h : sN p; rfl; exact absurd ((hN p).1 h) h3
        have hz' : sZ p = false := by
          rcases h : sZ p; rfl; exact absurd ((hZ p).1 h) h2
        rw [hn', hz', if_neg h3]; simp

/-- **The name-staged word on the instance.** -/
theorem sr2lnkrtTuDp_wb_eq {b : Bool} {l κ nm Wn r s g c k : ℕ} {sN sZ : ℕ → Bool}
    {db : ℕ → ℕ} (f : ℕ → Bool) (hN : ∀ p, sN p = true ↔ p ∈ sr2lnktNS Γ t fp Y b l κ)
    (hZ : ∀ p, sZ p = true ↔ p ∈ sr2lnktZS Γ t fp Y b l κ)
    (hdb : ∀ p ∈ sr2lnktZS Γ t fp Y b l κ, db p = if f p then 1 else 0)
    (hQ : sr2lnktQ Γ t fp Y b κ ⊆ Γ.nktReal t)
    (hNR : sr2lnktNS Γ t fp Y b l κ ⊆ Γ.nktReal t) (hg : g < sr2lnklG ent) (hc : c < Γ.Kc)
    (hk : k < 3) (hr : r = ((s * sr2lnklG ent + g) * Γ.Kc + c) * 3 + k) (hWn : Wn = Γ.nktW) :
    sr2lnkrtTuNxWbV Wn r nm sN sZ db =
      Γ.nktRd (sr2lnktF Γ t fp Y b l κ (sr2lvgPack (sr2lnktZS Γ t fp Y b l κ) f) 0 nm) s g c k := by
  set F := sr2lnktF Γ t fp Y b l κ (sr2lvgPack (sr2lnktZS Γ t fp Y b l κ) f) 0 nm with hFd
  have hpos : ∀ i, r * Wn + i = Γ.nktPos s g c k i := fun i => by
    rw [hr, hWn]; rfl
  have hWd : Γ.nktWd g k ≤ Wn := hWn ▸ (Γ.nkt_wd_lt hg k).le
  unfold sr2lnkrtTuNxWbV Sr2lnklGeo.nktRd
  rw [sr2lnkrtTuNx_enc_sum]
  rw [← Finset.sum_range_add_sum_Ico _ hWd]
  have hz : ∑ i ∈ Ico (Γ.nktWd g k) Wn, 2 ^ i * sr2lnkrtTuNxWbB nm sN sZ db (r * Wn + i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [mem_Ico] at hi
    rw [sr2lnkrtTuDp_wbB_F Γ t fp Y f hN hZ hdb, ← hFd, hpos]
    have : F (Γ.nktPos s g c k i) = false := by
      rcases h : F (Γ.nktPos s g c k i); rfl
      have hm : Γ.nktPos s g c k i ∈ Γ.nktReal t := by
        rw [hFd] at h; unfold sr2lnktF at h
        split_ifs at h with h1 h2 h3
        · exact hQ (mem_inter.1 h1).1
        · exact hQ (mem_sdiff.1 h2).1
        · exact hNR h3
      simp only [Sr2lnklGeo.nktReal, mem_filter] at hm
      obtain ⟨d1, d2, -, d4, -⟩ := Γ.nkt_pos_dec (s := s) hg hc hk (hWn ▸ hi.2)
      rw [d1, d2, d4] at hm
      omega
    rw [this]; simp
  rw [hz, Nat.add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [sr2lnkrtTuDp_wbB_F Γ t fp Y f hN hZ hdb, ← hFd, hpos, mul_comm]

end Lab

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, edge writer: the receiver pool as an expression (`ModSr2LayNestedKindRamEdXA`)

Prefix `sr2lnkrtEdX`. Item E7 (pool half), generic. Field `q = i % 5` of block `β = i / 5`
(group `g = β / Kc % G`):
`q < 2`: the `rT` digit `2β + q` of `x`; `q = 2`: `DecF / 2^{fT g}`; `q = 3`: `DecO / 2^{oT g}`;
`q = 4`: the staged word `wd β 2`. `FTl`, `OTl` are constant width tables (`fT g`, `oT g`).
* `sr2lnkrtEdXAV`, `sr2lnkrtEdXAF`: value and field expression (**`Sr2lnkrexG.sr2lnkrtEdX_fA`**);
* `sr2lnkrtEdXA`: `Enc_{FA}(fields) + PA · aov` (**`Sr2lnkrexG.sr2lnkrtEdX_A`**).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- The pool field at flat index `i`. -/
def sr2lnkrtEdXAV (Tab Meta bsT FTl OTl : List ℕ) (G Kc nT nF nB x κ : ℕ) (wd : ℕ → ℕ → ℕ)
    (dg : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i % 5 < 2 then incSplitDigit bsT x (2 * (i / 5) + i % 5)
  else if i % 5 = 2 then sr2lnkrtEdXdF Tab Meta G Kc nT nF nB x κ wd dg (i / 5) /
    2 ^ FTl.getD (i / 5 / Kc % G) 0
  else if i % 5 = 3 then sr2lnkrtEdXdO Tab Meta bsT G Kc x wd (i / 5) /
    2 ^ OTl.getD (i / 5 / Kc % G) 0
  else wd (i / 5) 2

/-- The pool field expression (index at level `ℓ`, environment length `ℓ + 1`). -/
def sr2lnkrtEdXAF (Tab Meta : List ℕ) (FT : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (FTl OTl : List ℕ)
    (ℓ lFR lDW lnT lnF lnB lx lκ : ℕ) : Sr2lnkrexE :=
  lett (.div (v ℓ) (c 5))
  (lett (sr2lnkrexmMd (ℓ + 2) (.div (v (ℓ + 1)) (v Λ.lK)) (c Λ.G))
  (lett (sr2lnkrexmMd (ℓ + 3) (v ℓ) (c 5))
  (.lt (v (ℓ + 3)) (c 2)
    (sr2lnkrexrDigL FT Λ (ℓ + 4) (v lx) (add (mul (c 2) (v (ℓ + 1))) (v (ℓ + 3))))
    (.eq (v (ℓ + 3)) (c 2)
      (sr2lnkrexmLdiv (ℓ + 4) (sr2lnkrtEdXDF Tab Meta (ℓ + 4) lFR lDW lnT lnF lnB lx lκ (ℓ + 1) (ℓ + 2))
        (pow2 (tab FTl (v (ℓ + 2)))))
      (.eq (v (ℓ + 3)) (c 3)
        (sr2lnkrexmLdiv (ℓ + 4) (sr2lnkrtEdXDO Tab Meta FT Λ (ℓ + 4) lDW lx (ℓ + 1) (ℓ + 2))
          (pow2 (tab OTl (v (ℓ + 2)))))
        (ld (add (add (v lDW) (mul (c 3) (v (ℓ + 1)))) (c 2))))))))


/-- The time of a pool field. -/
def sr2lnkrtEdXAFT (n TT TD lW wf Wm : ℕ) : ℕ :=
  2000 + 150 * n + sr2lnkrtEdXDFT TT + sr2lnkrtEdXDOT TT TD + TD + 15 * lW + 30 * wf +
    sr2lnkrexmLdT Wm (2 ^ wf)

/-- The time of the pool. -/
def sr2lnkrtEdXAT (n lenA wmA Wm tv : ℕ) : ℕ := sr2lnkrexeTE n lenA wmA Wm tv + 100

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}



end Sr2lnkrexG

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
# Nested kind RAM, wEdges package: the families against the geometry (`ModSr2LayNestedKindRamEdDn1c`)

Prefix `sr2lnkre`. Part Dn1. For every instance `(η, N, es)`: the program families
`sr2lnkreFV / FA / FT / FF` have the widths of the geometry (`Γ.wV`, `Γ.wA`, the `rT` and `rF` widths of
the split `Z`), every width is `≤ sr2lnkreWm`, and the radix lists are `sr2lnklBs … Γ.rV / Γ.rA / Z.rT / Z.rF`.
-/

namespace APSPResearch.Modular.SharedRows

section Fam

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lnkre_mem_map {n : ℕ} {f : ℕ → ℕ} {y : ℕ} (h : y ∈ (List.range n).map f) :
    ∃ i < n, f i = y := by
  obtain ⟨i, hi, e⟩ := List.mem_map.1 h
  exact ⟨i, List.mem_range.1 hi, e⟩

theorem sr2lnkreFV_le {y : ℕ} (h : y ∈ (sr2lnkreFV L nc).wl) : y ≤ sr2lnkreWm L nc := by
  obtain ⟨i, hi, rfl⟩ := sr2lnkre_mem_map h
  have hg : i / 2 < L.nb := by omega
  split_ifs
  · exact sr2lnkre_w_le L nc hg (Or.inl rfl)
  · exact sr2lnkre_w_le L nc hg (Or.inr (Or.inr (Or.inl rfl)))

theorem sr2lnkreFT_le {y : ℕ} (h : y ∈ (sr2lnkreFT L nc).wl) : y ≤ sr2lnkreWm L nc := by
  obtain ⟨i, hi, rfl⟩ := sr2lnkre_mem_map h
  have hg : i / 2 < L.nb := by omega
  split_ifs
  · exact sr2lnkre_w_le L nc hg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact sr2lnkre_w_le L nc hg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))

theorem sr2lnkreFF_le {y : ℕ} (h : y ∈ (sr2lnkreFF L nc).wl) : y ≤ sr2lnkreWm L nc := by
  obtain ⟨i, hi, rfl⟩ := sr2lnkre_mem_map h
  have hg : i / 2 < L.nb := by omega
  split_ifs
  · exact le_trans (Nat.sub_le _ _)
      (sr2lnkre_w_le L nc hg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact le_trans (Nat.sub_le _ _)
      (sr2lnkre_w_le L nc hg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))

theorem sr2lnkreFA_le {y : ℕ} (h : y ∈ (sr2lnkreFA L nc).wl) : y ≤ sr2lnkreWm L nc := by
  obtain ⟨i, hi, rfl⟩ := sr2lnkre_mem_map h
  have hg : i / 5 < L.nb := by omega
  split_ifs
  · exact sr2lnkre_w_le L nc hg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact sr2lnkre_w_le L nc hg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact sr2lnkre_w_le L nc hg (Or.inr (Or.inl rfl))
  · exact sr2lnkre_w_le L nc hg (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact sr2lnkre_w_le L nc hg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

theorem sr2lnkreWF_le {y : ℕ} (h : y ∈ sr2lnkreWF L nc) : y ≤ sr2lnkreWm L nc := by
  obtain ⟨i, hi, rfl⟩ := sr2lnkre_mem_map h
  exact sr2lnkre_w_le L nc hi (Or.inl rfl)

theorem sr2lnkreWO_le {y : ℕ} (h : y ∈ sr2lnkreWO L nc) : y ≤ sr2lnkreWm L nc := by
  obtain ⟨i, hi, rfl⟩ := sr2lnkre_mem_map h
  exact sr2lnkre_w_le L nc hi (Or.inr (Or.inr (Or.inl rfl)))

theorem sr2lnkreHY_le {y : ℕ} (h : y ∈ sr2lnkreHY L nc) : y ≤ sr2lnkreWm L nc := by
  obtain ⟨i, hi, rfl⟩ := sr2lnkre_mem_map h
  have hg : i / 2 < L.nb := by omega
  have hh := fun g (hg : g < L.nb) => sr2lnkre_hy_le L nc hg
  split_ifs
  · exact (hh _ hg).1
  · exact (hh _ hg).2

/-! ## The instance relations -/

theorem sr2lnkre_G :
    (sr2lnkreΛ L).G = sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) :=
  (sr2lnks_G (L := L) (n := sr2lnkpN L nc) (nc := nc) (η := η) (N := N) (es := es)).symm


theorem sr2lnkre_FV_w :
    ∀ g < (sr2lnkreΛ L).G, ∀ q < (sr2lnkreFV L nc).nk,
      (sr2lnkreFV L nc).w g q = (sr2lnkreΓ hk hL nc om η N es).wV g q := by
  intro g hg q hq
  have hq' : q < 2 := hq
  rw [sr2lnkreFV_w L nc hg hq']
  unfold Sr2lnklGeo.wV
  split_ifs <;> rfl

theorem sr2lnkre_FA_H :
    Sr2lnkrefkH (sr2lnkreΓ hk hL nc om η N es) (sr2lnkreFA L nc) (sr2lnkreΛ L)
      (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkreWm L nc) where
  G := sr2lnkre_G nc η N es
  nA := rfl
  wA := by
    intro g hg q hq
    rw [sr2lnkreFA_w L nc hg hq]
    unfold Sr2lnklGeo.wA
    split_ifs <;> rfl
  ks := fun _ _ => rfl
  mA := fun _ hy => sr2lnkreFA_le nc hy

end Fam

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
# Nested kind RAM, edge writer: the staging prefix and address (`ModSr2LayNestedKindRamEdSg`)

Prefix `sr2lnkrtEdSg`. Item 2 of the Ed plan (staging), generic half.

* `sr2lnkrtEdSgPre mo b`: at the call environment `[r, x, cnt, v, j, C, PB]` (context record
  address `C` at level 5), push `P = ν(C+6)`, `t = ν(P+mo+2)`, `Kc = ν(P+mo+3)`, `FR = ν(C+7)`,
  `nT = ν(P+mo+9)`, `nF = ν(P+mo+11)`, `nB = ν(P+mo+14)` (levels 7 … 13) and run `b`
  (**`Sr2lnkrexG.sr2lnkrtEdSg_pre`**). The param offsets are those of `Sr2lnkrfPBVals`
  (`mo = sr2lnkrmM L.nb`). Reusable by every expression procedure called with these args.
* `sr2lnkrtEdSgAE`: the staging address `r < nWD − 8 ? DW + r : DL + (r − (nWD − 8))`
  (`DW, DL, nWD` = context cells 14, 15, 17; **`Sr2lnkrexG.sr2lnkrtEdSg_A`**).
* `sr2lnkrtEdSgPV F Λ ℓ`: the product of the radix list of `F` (**`Sr2lnkrexG.sr2lnkrtEdSg_pv`**).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- Cell `k` of the record whose address is at level `l`. -/
abbrev sr2lnkrtEdSgRd (l k : ℕ) : Sr2lnkrexE := .ld (.add (.v l) (.c k))

/-- **The prefix**: push `P, t, Kc, FR, nT, nF, nB` (levels `7 … 13`), then `b`. -/
def sr2lnkrtEdSgPre (mo : ℕ) (b : Sr2lnkrexE) : Sr2lnkrexE :=
  lett (sr2lnkrtEdSgRd 5 6) (lett (sr2lnkrtEdSgRd 7 (mo + 2)) (lett (sr2lnkrtEdSgRd 7 (mo + 3))
    (lett (sr2lnkrtEdSgRd 5 7) (lett (sr2lnkrtEdSgRd 7 (mo + 9))
      (lett (sr2lnkrtEdSgRd 7 (mo + 11)) (lett (sr2lnkrtEdSgRd 7 (mo + 14)) b))))))

/-- The facts the prefix reads. -/
structure Sr2lnkrtEdSgPH (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ) (mo C P t Kc FR nT nF nB M : ℕ) :
    Prop where
  SW : (S : ℤ) ≤ W
  MW : (M : ℤ) ≤ W
  C6 : ν (C + 6) = P
  C7 : ν (C + 7) = FR
  Pt : ν (P + (mo + 2)) = t
  PK : ν (P + (mo + 3)) = Kc
  PT : ν (P + (mo + 9)) = nT
  PF : ν (P + (mo + 11)) = nF
  PN : ν (P + (mo + 14)) = nB
  CS : C + 7 < S
  PS : P + (mo + 14) < S
  Cout : ∀ k < 8, C + k < PB ∨ PB + D ≤ C + k
  Pout : PB + D ≤ P
  /-- The frame digits' address is a cell address. -/
  FRS : FR ≤ S
  /-- Only the non-address values are bounded by `M` (the addresses `P`, `FR` are `≤ S`). -/
  bd : t + Kc + nT + nF + nB ≤ M

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 2000000 in
/-- **The prefix.** -/
theorem sr2lnkrtEdSg_pre {mo C P t Kc FR nT nF nB M : ℕ}
    (H : Sr2lnkrtEdSgPH W S PB D ν mo C P t Kc FR nT nF nB M) {env : List ℕ}
    (hl : env.length = 7) (hC : env.getD 5 0 = C) {b : Sr2lnkrexE} {y tb : ℕ}
    (hb : Sr2lnkrexG W S PB D ν b (env ++ [P, t, Kc, FR, nT, nF, nB]) y tb) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgPre mo b) env y (tb + 600) := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) H.MW
  have hPo : ∀ k, P + k < PB ∨ PB + D ≤ P + k := fun k => Or.inr (by have := H.Pout; omega)
  have bd := H.bd
  have l5 : ∀ xs : List ℕ, 5 < (env ++ xs).length ∧ (env ++ xs).getD 5 0 = C := fun xs =>
    ⟨by simp [hl]; omega, by rw [sr2lnkrexm_getD_left _ (by omega), hC]⟩
  have l7 : ∀ xs : List ℕ, 7 < (env ++ [P] ++ xs).length ∧ (env ++ [P] ++ xs).getD 7 0 = P :=
    fun xs => ⟨by simp [hl], by
      rw [sr2lnkrexm_getD_left _ (by simp [hl]), sr2lnkrexr_getD_last _ _ _ hl.symm]⟩
  have hWs : ∀ a : ℕ, a ≤ S → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) H.SW
  have r1 := sr2lnkrtEdRx_cx (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (k := 6)
    (by omega) hC (by have := H.CS; omega) (H.Cout 6 (by omega)) H.C6
    (hWs _ (by have := H.PS; omega)) H.SW
  have r2 := sr2lnkrtEdRx_cx (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := mo + 2)
    (l7 []).1 (l7 []).2 (by have := H.PS; omega) (hPo _) H.Pt (hWn _ (by omega)) H.SW
  have r3 := sr2lnkrtEdRx_cx (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := mo + 3)
    (l7 [t]).1 (l7 [t]).2 (by have := H.PS; omega) (hPo _) H.PK (hWn _ (by omega)) H.SW
  have r4 := sr2lnkrtEdRx_cx (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 7)
    (l5 [P, t, Kc]).1 (l5 [P, t, Kc]).2 (by have := H.CS; omega) (H.Cout 7 (by omega)) H.C7
    (hWs _ H.FRS) H.SW
  have r5 := sr2lnkrtEdRx_cx (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := mo + 9)
    (l7 [t, Kc, FR]).1 (l7 [t, Kc, FR]).2 (by have := H.PS; omega) (hPo _) H.PT
    (hWn _ (by omega)) H.SW
  have r6 := sr2lnkrtEdRx_cx (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := mo + 11)
    (l7 [t, Kc, FR, nT]).1 (l7 [t, Kc, FR, nT]).2 (by have := H.PS; omega) (hPo _) H.PF
    (hWn _ (by omega)) H.SW
  have r7 := sr2lnkrtEdRx_cx (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := mo + 14)
    (l7 [t, Kc, FR, nT, nF]).1 (l7 [t, Kc, FR, nT, nF]).2 (by have := H.PS; omega) (hPo _) H.PN
    (hWn _ (by omega)) H.SW
  have hb' : Sr2lnkrexG W S PB D ν b
      (env ++ [P] ++ [t] ++ [Kc] ++ [FR] ++ [nT] ++ [nF] ++ [nB]) y tb := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hb
  have r2' : Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgRd 7 (mo + 2)) (env ++ [P]) t 60 := by
    simpa only [List.append_nil] using r2
  have r4' : Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgRd 5 7) (env ++ [P] ++ [t] ++ [Kc]) FR 60 := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using r4
  have r5' : Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgRd 7 (mo + 9))
      (env ++ [P] ++ [t] ++ [Kc] ++ [FR]) nT 60 := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using r5
  have r6' : Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgRd 7 (mo + 11))
      (env ++ [P] ++ [t] ++ [Kc] ++ [FR] ++ [nT]) nF 60 := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using r6
  have r7' : Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgRd 7 (mo + 14))
      (env ++ [P] ++ [t] ++ [Kc] ++ [FR] ++ [nT] ++ [nF]) nB 60 := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using r7
  exact (lett r1 (lett r2' (lett r3 (lett r4' (lett r5' (lett r6' (lett r7' hb'))))))).mono
    (by omega)

end Sr2lnkrexG

/-- **The staging address** (args `[r, x, cnt, v, j, C, PB]`). -/
def sr2lnkrtEdSgAE : Sr2lnkrexE :=
  .lt (.v 0) (.sub (sr2lnkrtEdSgRd 5 17) (.c 8)) (.add (sr2lnkrtEdSgRd 5 14) (.v 0))
    (.add (sr2lnkrtEdSgRd 5 15) (.sub (.v 0) (.sub (sr2lnkrtEdSgRd 5 17) (.c 8))))

/-- The staging address value. -/
def sr2lnkrtEdSgA (DW DL nWD r : ℕ) : ℕ := if r < nWD - 8 then DW + r else DL + (r - (nWD - 8))

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 2000000 in
/-- **The staging address.** -/
theorem sr2lnkrtEdSg_A {env : List ℕ} {r C DW DL nWD : ℕ} (hl : 5 < env.length)
    (h0 : env.getD 0 0 = r) (hC : env.getD 5 0 = C) (hr : r < nWD)
    (hCS : C + 17 < S) (hSW : (S : ℤ) ≤ W) (hout : ∀ k < 18, C + k < PB ∨ PB + D ≤ C + k)
    (h14 : ν (C + 14) = DW) (h15 : ν (C + 15) = DL) (h17 : ν (C + 17) = nWD)
    (hDW : DW + nWD ≤ S) (hDL : DL + 8 ≤ S) :
    Sr2lnkrexG W S PB D ν sr2lnkrtEdSgAE env (sr2lnkrtEdSgA DW DL nWD r) 500 := by
  have hW : ∀ n : ℕ, n ≤ S → (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hSW
  have c14 := sr2lnkrtEdRx_cx (W := W) (D := D) (ν := ν) (k := 14) hl hC (by omega)
    (hout 14 (by omega)) h14 (hW _ (by omega)) hSW
  have c15 := sr2lnkrtEdRx_cx (W := W) (D := D) (ν := ν) (k := 15) hl hC (by omega)
    (hout 15 (by omega)) h15 (hW _ (by omega)) hSW
  have c17 := sr2lnkrtEdRx_cx (W := W) (D := D) (ν := ν) (k := 17) hl hC (by omega)
    (hout 17 (by omega)) h17 (hW _ (by omega)) hSW
  have vr := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 0) (by omega) h0
    (hW r (by omega))
  have k8 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := 8)
    (hW 8 (by omega))
  have m8 := sub c17 k8
  have h := lt vr m8 (fun _ => add c14 vr (hW _ (by omega)))
    (fun hn => add c15 (sub vr m8) (hW _ (by omega)))
  exact ⟨h.1, h.2.1, le_trans h.2.2 (by omega)⟩

end Sr2lnkrexG

/-- **The product of a radix list** (environment length `ℓ`). -/
def sr2lnkrtEdSgPV (F : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ℓ : ℕ) : Sr2lnkrexE :=
  .red .prod (Λ.nE F.nk) (.c 1) (sr2lnkrexrR F Λ (ℓ + 1) (.v ℓ))

/-- The time of the product. -/
def sr2lnkrtEdSgPVT (n len wm : ℕ) : ℕ := 200 + n * (sr2lnkrexrTR n len wm + 100)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 2000000 in
/-- **The product of a radix list.** -/
theorem sr2lnkrtEdSg_pv {F : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {env : List ℕ} {P t Kc : ℕ}
    {ks : ℕ → ℕ} (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {ℓ wm : ℕ}
    (hℓ : env.length = ℓ) (hwl : ∀ x ∈ F.wl, x ≤ wm)
    (hW : ((sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm +
      t * Λ.G * Kc * F.nk + t * Λ.G * Kc + t * Λ.G + t + (F.bs Λ t Kc ks).prod : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgPV F Λ ℓ) env (F.bs Λ t Kc ks).prod
      (sr2lnkrtEdSgPVT (t * Λ.G * Kc * F.nk) F.wl.length wm) := by
  have hWn : ∀ a : ℕ, a ≤ sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm +
      t * Λ.G * Kc * F.nk + t * Λ.G * Kc +
      t * Λ.G + t + (F.bs Λ t Kc ks).prod → (a : ℤ) ≤ W :=
    fun a ha => le_trans (by exact_mod_cast ha) hW
  have hB : t * Λ.G * Kc * F.nk + Kc + Λ.G + F.nk + 8 ≤
      sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm := by
    unfold sr2lnkrexrB
    generalize 2 ^ wm = p
    omega
  have hlen := sr2lnkrexr_bs_len (F := F) (Λ := Λ) t Kc ks
  have gn := nE H F.nk (hWn _ (by omega))
  have hp := prod (fun j => (F.bs Λ t Kc ks).getD j 1) gn (by
      have := hWn (t * Λ.G * Kc * F.nk + 1) (by omega); push_cast at this; exact this)
    (fun j hj => by
      have hv : Sr2lnkrexG W S PB D ν (.v ℓ) (env ++ [j]) j 15 :=
        vat (by simp [hℓ]) (sr2lnkrexr_getD_last _ _ _ hℓ.symm) (hWn j (by omega))
      exact (rR (ℓ := ℓ + 1) (H.app [j]) (by simp [hℓ]) hv hj hwl (hWn _ (by omega))))
    (fun j hj => hWn _ (by
      have h1 := sr2lnkrexr_partial_le (F := F) (Λ := Λ) t Kc ks 0 0 (Nat.zero_le _)
      have : ∏ i ∈ range j, (F.bs Λ t Kc ks).getD i 1 ≤ (F.bs Λ t Kc ks).prod := by
        have h2 := sr2lnkrexr_partial_le (F := F) (Λ := Λ) t Kc ks 0 (j - 1)
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0; simp only [range_zero, prod_empty]
          exact List.prod_pos fun a ha => by
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
            have := sr2lnkrexr_bs_pos (F := F) (Λ := Λ) t Kc ks k
            rwa [List.getD_eq_getElem _ _ hk] at this
        · rw [sr2lnkrexr_prod_eq (F.bs Λ t Kc ks)]
          exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_subset_range.2 (by omega))
            fun k _ _ => sr2lnkrexr_bs_pos t Kc ks _
      omega))
  rw [← hlen, ← sr2lnkrexr_prod_eq] at hp
  refine hp.mono ?_
  unfold sr2lnkrtEdSgPVT
  have : (t * Λ.G * Kc * F.nk) * (15 + sr2lnkrexrTR (t * Λ.G * Kc * F.nk) F.wl.length wm + 50) ≤
      (t * Λ.G * Kc * F.nk) * (sr2lnkrexrTR (t * Λ.G * Kc * F.nk) F.wl.length wm + 100) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [hlen]; omega

end Sr2lnkrexG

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
# Nested kind RAM, edge writer: the staging value expression (`ModSr2LayNestedKindRamEdSv`)

Prefix `sr2lnkrtEdSv`. Item 2 of the Ed plan, value half. Called with `[r, 0, 0, v, j, C, PB]`:
after the prefix `sr2lnkrtEdSgPre` (levels `7 … 13` = `P, t, Kc, FR, nT, nF, nB`) it pushes
`a = ν (POOL + j)` (`POOL = ν (C + 8)`, level 14), `tx` (15), `fx` (16), `3 nB` (17), then
* `r < 3 nB`: the donor word `sr2lnkrtEdW5E` at `β = r / 3`, `k = r % 3`;
* otherwise the scalar `i = r − 3 nB`: `[a, tag a, tx, fx, v / PV, a / PA, PV, PA][i]`
  (`PA = ν (P + 3)`).
**`Sr2lnkrexG.sr2lnkrtEdSv`**: value `sr2lnkrtEdSvV …` (flat forms).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The scalar part (`i = r − 3 nB`, environment length `19`). -/
def sr2lnkrtEdSvSE (FV FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) : Sr2lnkrexE :=
  .eq (.v 18) (.c 0) (.v 14)
  (.eq (.v 18) (.c 1) (sr2lnkrtEdStTgE FA Λ 19 14)
  (.eq (.v 18) (.c 2) (.v 15)
  (.eq (.v 18) (.c 3) (.v 16)
  (.eq (.v 18) (.c 4) (sr2lnkrexmLdiv 19 (.v 3) (sr2lnkrtEdSgPV FV Λ 20))
  (.eq (.v 18) (.c 5) (sr2lnkrexmLdiv 19 (.v 14) (sr2lnkrtEdSgRd 7 3))
  (.eq (.v 18) (.c 6) (sr2lnkrtEdSgPV FV Λ 19) (sr2lnkrtEdSgRd 7 3)))))))

/-- **The staging value expression.** -/
def sr2lnkrtEdSvE (Tab Meta WF WO HY : List ℕ) (FV FA FT FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (mo : ℕ) : Sr2lnkrexE :=
  sr2lnkrtEdSgPre mo
    (.lett (.ld (.add (sr2lnkrtEdSgRd 5 8) (.v 4)))
    (.lett (sr2lnkrtEdStTxE FT FA Λ 15 14)
    (.lett (sr2lnkrtEdStFxE FF FA HY Λ 16 14)
    (.lett (.mul (.c 3) (.v 13))
    (.lt (.v 0) (.v 17)
      (.lett (.div (.v 0) (.c 3)) (.lett (sr2lnkrexmMd 19 (.v 0) (.c 3))
        (sr2lnkrtEdW5E Tab Meta WF WO FV FA Λ 20 10 11 12 13 3 14 15 16 18 19)))
      (.lett (.sub (.v 0) (.v 17)) (sr2lnkrtEdSvSE FV FA Λ)))))))

/-- The scalar values. -/
def sr2lnkrtEdSvS (a tg tx fx vv PV PA i : ℕ) : ℕ :=
  if i = 0 then a else if i = 1 then tg else if i = 2 then tx else if i = 3 then fx
  else if i = 4 then vv / PV else if i = 5 then a / PA else if i = 6 then PV else PA

/-- The flat tag code. -/
abbrev sr2lnkrtEdSvTg (FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (t Kc : ℕ) (ks : ℕ → ℕ) (a : ℕ) : ℕ :=
  sr2itEncS (FA.bs Λ t Kc ks) fun i =>
    (if i % 5 < 2 then incSplitDigit (FA.bs Λ t Kc ks) a i else 0) % (FA.bs Λ t Kc ks).getD i 1

/-- The flat tag index. -/
abbrev sr2lnkrtEdSvTx (FT FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (t Kc : ℕ) (ks : ℕ → ℕ) (a : ℕ) :
    ℕ :=
  sr2itEncS (FT.bs Λ t Kc ks) fun i =>
    incSplitDigit (FA.bs Λ t Kc ks) a (i / 2 * 5 + i % 2) % (FT.bs Λ t Kc ks).getD i 1

/-- The flat family index. -/
abbrev sr2lnkrtEdSvFx (FT FA : Sr2lnkrexrF) (HY : List ℕ) (Λ : Sr2lnkrexrL) (t Kc : ℕ)
    (ks : ℕ → ℕ) (a : ℕ) : ℕ :=
  sr2itEncS (FT.bs Λ t Kc ks) fun i =>
    incSplitDigit (FA.bs Λ t Kc ks) a (i / 2 * 5 + i % 2) /
      2 ^ HY.getD (i / 2 / Kc % Λ.G * 2 + i % 2) 0 % (FT.bs Λ t Kc ks).getD i 1

/-- **The staging value.** -/
def sr2lnkrtEdSvV (Tab Meta WF WO HY : List ℕ) (FV FA FT FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (t Kc : ℕ) (ks dg : ℕ → ℕ) (nT nF nB vv a PA r : ℕ) : ℕ :=
  if r < 3 * nB then
    sr2lnkrtEdW5V Tab Meta WF WO (FV.bs Λ t Kc ks) (FA.bs Λ t Kc ks) Λ.G Kc FV.nk FA.nk ks dg
      nT nF nB vv a (sr2lnkrtEdSvTx FT FA Λ t Kc ks a) (sr2lnkrtEdSvFx FF FA HY Λ t Kc ks a)
      (r / 3) (r % 3)
  else sr2lnkrtEdSvS a (sr2lnkrtEdSvTg FA Λ t Kc ks a) (sr2lnkrtEdSvTx FT FA Λ t Kc ks a)
    (sr2lnkrtEdSvFx FF FA HY Λ t Kc ks a) vv (FV.bs Λ t Kc ks).prod PA (r - 3 * nB)

/-- **The facts of one staging call.** -/
structure Sr2lnkrtEdSvH (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ) (Tab Meta WF WO HY : List ℕ)
    (FV FA FT FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (mo C P t Kc FR nT nF nB POOL : ℕ)
    (ks dg : ℕ → ℕ) (X wm M Dm Wm Rm PA : ℕ) : Prop where
  pre : Sr2lnkrtEdSgPH W S PB D ν mo C P t Kc FR nT nF nB M
  B : Sr2lnkrtEdW5B W Tab Meta WF WO FV FA Λ t Kc ks X wm M Dm Wm Rm
  lP : Λ.lP = 7
  lt : Λ.lt = 8
  lK : Λ.lK = 9
  hks : ∀ g < Λ.G, ν (P + (Λ.kOff + g)) = ks g
  kS : P + Λ.kOff + Λ.G ≤ S
  Kc0 : 0 < Kc
  ksle : ∀ g < Λ.G, ks g ≤ Kc
  SM : S ≤ M
  C8 : ν (C + 8) = POOL
  Cout : ∀ k < 18, C + k < PB ∨ PB + D ≤ C + k
  CS : C + 17 < S
  POOLS : POOL + 1 ≤ S
  hPA : ν (P + 3) = PA
  PA1 : 1 ≤ PA
  hnB : nB = t * Λ.G * Kc
  hFR : FR + nB * (nT + nF) ≤ PB ∨ PB + D ≤ FR
  hFS : FR + nB * (nT + nF) ≤ S
  hdg : ∀ i < nB * (nT + nF), ν (FR + i) = (dg i : ℤ)
  hdD : ∀ i < nB * (nT + nF), dg i ≤ Dm
  hb : nT + nF + 2 * nB ≤ M
  hb3 : 3 * nB + 8 ≤ M
  nkT : FT.nk = 2
  wT : ∀ y ∈ FT.wl, y ≤ wm
  wY : ∀ y ∈ HY, y ≤ wm
  WTx : ((16 * (sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t FA.wl.length
    FT.wl.length wm (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod X + HY.length) : ℕ) : ℤ) ≤ W
  WTg : ((16 * sr2lnkrtEdStM (t * Λ.G * Kc * 5) 0 Kc Λ.G t FA.wl.length 0 wm
      (FA.bs Λ t Kc ks).prod 0 X : ℕ) : ℤ) ≤ W
  WPV : ((sr2lnkrexrB (t * Λ.G * Kc * FV.nk) Kc Λ.G FV.nk FV.wl.length wm +
      t * Λ.G * Kc * FV.nk + t * Λ.G * Kc + t * Λ.G + t + (FV.bs Λ t Kc ks).prod : ℕ) : ℤ) ≤ W
  WLd : ((16 * (X + (FV.bs Λ t Kc ks).prod + PA + 2) : ℕ) : ℤ) ≤ W
  PAM : PA ≤ M
  XM : X ≤ M
  txT : ∀ a ≤ X, sr2lnkrtEdSvTx FT FA Λ t Kc ks a < nT
  fxF : ∀ a ≤ X, sr2lnkrtEdSvFx FF FA HY Λ t Kc ks a < nF
  nkF : FF.nk = 2
  wFF : ∀ y ∈ FF.wl, y ≤ wm
  WFx : ((16 * (sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t FA.wl.length
    FF.wl.length wm (FA.bs Λ t Kc ks).prod (FF.bs Λ t Kc ks).prod X + HY.length) : ℕ) : ℤ) ≤ W

/-- The time of the staging value. -/
def sr2lnkrtEdSvTI (TW TTx TFx TTg TPV TL1 TL2 r : ℕ) : ℕ :=
  TW + TTx + TFx + TTg + 2 * TPV + TL1 + TL2 + 2400 + 100 * r

/-- The time of the staging value. -/
def sr2lnkrtEdSvT (TW TTx TFx TTg TPV TL1 TL2 r : ℕ) : ℕ :=
  sr2lnkrtEdSvTI TW TTx TFx TTg TPV TL1 TL2 r + 600

theorem sr2lnkrtEdW5T_mono (TV TA lF lO wm TT : ℕ) {β β' : ℕ} (h : β ≤ β') :
    sr2lnkrtEdW5T TV TA lF lO wm TT β ≤ sr2lnkrtEdW5T TV TA lF lO wm TT β' := by
  unfold sr2lnkrtEdW5T; omega

theorem sr2lnkrtEdSv_gd {env0 : List ℕ} (xs : List ℕ) (hl : env0.length = 7) (k : ℕ) :
    (env0 ++ xs).getD (7 + k) 0 = xs.getD k 0 := by
  rw [← hl]; exact sr2lnkrexm_getD_app _ _ _

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lnkrtEdSv_eqU {env : List ℕ} {a b p q : Sr2lnkrexE} {x y ta tb vp vq T : ℕ}
    (ha : Sr2lnkrexG W S PB D ν a env x ta) (hb : Sr2lnkrexG W S PB D ν b env y tb)
    (hp : x = y → Sr2lnkrexG W S PB D ν p env vp T)
    (hq : ¬ x = y → Sr2lnkrexG W S PB D ν q env vq T) :
    Sr2lnkrexG W S PB D ν (.eq a b p q) env (if x = y then vp else vq) (ta + tb + 12 + T) := by
  have := eq ha hb hp hq; rwa [max_self] at this

set_option maxHeartbeats 16000000 in
/-- **The staging value.** -/
theorem sr2lnkrtEdSv {Tab Meta WF WO HY : List ℕ} {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL}
    {mo C P t Kc FR nT nF nB POOL : ℕ} {ks dg : ℕ → ℕ} {X wm M Dm Wm Rm PA : ℕ}
    (H : Sr2lnkrtEdSvH W S PB D ν Tab Meta WF WO HY FV FA FT FF Λ mo C P t Kc FR nT nF nB POOL ks dg
      X wm M Dm Wm Rm PA)
    {env : List ℕ} {r vv j a : ℕ} (hl : env.length = 7) (h0 : env.getD 0 0 = r)
    (h3 : env.getD 3 0 = vv) (h4 : env.getD 4 0 = j) (h5 : env.getD 5 0 = C)
    (hr : r < 3 * nB + 8) (hvX : vv ≤ X) (haX : a ≤ X) (hPj : POOL + j < S)
    (hPo : POOL + j < PB ∨ PB + D ≤ POOL + j) (ha : ν (POOL + j) = a) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdSvE Tab Meta WF WO HY FV FA FT FF Λ mo) env
      (sr2lnkrtEdSvV Tab Meta WF WO HY FV FA FT FF Λ t Kc ks dg nT nF nB vv a PA r)
      (sr2lnkrtEdSvT
        (sr2lnkrtEdW5T (sr2lnkrtEdW5TF FV Λ t Kc ks X wm) (sr2lnkrtEdW5TF FA Λ t Kc ks X wm)
          WF.length WO.length wm (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) nB)
        (sr2lnkrtEdStTxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FT.wl.length wm X
          (FA.bs Λ t Kc ks).prod)
        (sr2lnkrtEdStFxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FF.wl.length wm X
          (FA.bs Λ t Kc ks).prod HY.length)
        (sr2lnkrtEdStTgT (t * Λ.G * Kc * 5) FA.wl.length wm X (FA.bs Λ t Kc ks).prod)
        (sr2lnkrtEdSgPVT (t * Λ.G * Kc * FV.nk) FV.wl.length wm)
        (sr2lnkrexmLdT X (FV.bs Λ t Kc ks).prod) (sr2lnkrexmLdT X PA) r) := by
  have pre := H.pre
  have hWn : ∀ x : ℕ, x ≤ M → (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) pre.MW
  have bd := pre.bd
  have hSM := H.SM
  have hSW := pre.SW
  have hXM := H.XM
  unfold sr2lnkrtEdSvT
  refine sr2lnkrtEdSg_pre pre hl h5 ?_
  -- the environment after the prefix
  set e7 := env ++ [P, t, Kc, FR, nT, nF, nB] with he7
  have L : ∀ (xs : List ℕ) {k y : ℕ}, k < 7 → env.getD k 0 = y →
      k < (env ++ xs).length ∧ (env ++ xs).getD k 0 = y := fun xs k y hk hy =>
    ⟨by simp [hl]; omega, by rw [sr2lnkrexm_getD_left _ (by omega), hy]⟩
  have R : ∀ (xs : List ℕ) (k : ℕ) {y : ℕ}, k < xs.length → xs.getD k 0 = y →
      7 + k < (env ++ xs).length ∧ (env ++ xs).getD (7 + k) 0 = y := fun xs k y hk hy =>
    ⟨by simp [hl]; omega, by rw [sr2lnkrtEdSv_gd xs hl, hy]⟩
  have RH : ∀ xs : List ℕ, Sr2lnkrexrH Λ W S PB D ν (e7 ++ xs) P t Kc ks := fun xs =>
    { lP := by rw [H.lP]; simp only [he7, List.length_append, hl, List.length_cons, List.length_nil]; omega
      lt := by rw [H.lt]; simp only [he7, List.length_append, hl, List.length_cons, List.length_nil]; omega
      lK := by rw [H.lK]; simp only [he7, List.length_append, hl, List.length_cons, List.length_nil]; omega
      vP := by rw [H.lP, he7, List.append_assoc]; exact (R _ 0 (by simp) rfl).2
      vt := by rw [H.lt, he7, List.append_assoc]; exact (R _ 1 (by simp) rfl).2
      vK := by rw [H.lK, he7, List.append_assoc]; exact (R _ 2 (by simp) rfl).2
      hks := H.hks
      kS := H.kS
      kB := pre.Pout
      Kc0 := H.Kc0
      ksle := H.ksle
      SW := hSW }
  -- level facts at the extensions of `e7`
  have E : ∀ (xs : List ℕ) {k y : ℕ}, k < e7.length → e7.getD k 0 = y →
      k < (e7 ++ xs).length ∧ (e7 ++ xs).getD k 0 = y := fun xs k y h1 h2 =>
    sr2lnkrtEdX_gl xs h1 h2
  have he7l : e7.length = 14 := by simp [he7, hl]
  have g7 : ∀ k (hk : k < 7) {y : ℕ}, [P, t, Kc, FR, nT, nF, nB].getD k 0 = y →
      7 + k < e7.length ∧ e7.getD (7 + k) 0 = y := fun k hk y hy => R _ k (by simp; omega) hy
  have v0 : 0 < e7.length ∧ e7.getD 0 0 = r := L _ (by omega) h0
  have v3 : 3 < e7.length ∧ e7.getD 3 0 = vv := L _ (by omega) h3
  have v4 : 4 < e7.length ∧ e7.getD 4 0 = j := L _ (by omega) h4
  have v5 : 5 < e7.length ∧ e7.getD 5 0 = C := L _ (by omega) h5
  have vFR : 10 < e7.length ∧ e7.getD 10 0 = FR := g7 3 (by omega) rfl
  have vnT : 11 < e7.length ∧ e7.getD 11 0 = nT := g7 4 (by omega) rfl
  have vnF : 12 < e7.length ∧ e7.getD 12 0 = nF := g7 5 (by omega) rfl
  have vnB : 13 < e7.length ∧ e7.getD 13 0 = nB := g7 6 (by omega) rfl
  have vP : 7 < e7.length ∧ e7.getD 7 0 = P := g7 0 (by omega) rfl
  have Vv := fun {e : List ℕ} {k y : ℕ} (h : k < e.length ∧ e.getD k 0 = y) (hy : y ≤ M) =>
    sr2lnkrtEdW5_vl (S := S) (PB := PB) (D := D) (ν := ν) pre.MW h hy
  -- `a`
  have gPOOL := sr2lnkrtEdRx_cx (W := W) (D := D) (ν := ν) (env := e7) (k := 8) v5.1 v5.2
    (by have := H.CS; omega) (H.Cout 8 (by omega)) H.C8 (hWn _ (by have := H.POOLS; omega)) hSW
  have gA := ldv (add gPOOL (Vv v4 (by omega)) (hWn _ (by omega))) hPj hPo ha (hWn a (by omega))
  have up : ∀ {e : List ℕ} (xs : List ℕ) {k y : ℕ}, k < e.length ∧ e.getD k 0 = y →
      k < (e ++ xs).length ∧ (e ++ xs).getD k 0 = y := fun xs _ _ h => sr2lnkrtEdX_gl xs h.1 h.2
  have last : ∀ (e : List ℕ) (x : ℕ) {n : ℕ}, e.length = n →
      n < (e ++ [x]).length ∧ (e ++ [x]).getD n 0 = x :=
    fun e x n h => ⟨by simp [h], sr2lnkrexr_getD_last _ _ _ h.symm⟩
  set tx := sr2lnkrtEdSvTx FT FA Λ t Kc ks a with htx
  set fx := sr2lnkrtEdSvFx FF FA HY Λ t Kc ks a with hfx
  have htxT := H.txT a haX
  have hfxF := H.fxF a haX
  have hb := H.hb
  have hb3 := H.hb3
  have hGM := H.B.GM
  have va8 := last e7 a he7l
  have WTx' : ((16 * sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t FA.wl.length
      FT.wl.length wm (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod X : ℕ) : ℤ) ≤ W :=
    le_trans (by exact_mod_cast (Nat.mul_le_mul_left 16 (Nat.le_add_right _ HY.length))) H.WTx
  have gTx := sr2lnkrtEdSt_tx (ℓ := 15) H.nkT H.B.nkA (RH [a]) (by simp [he7l]) (by omega) va8.2 haX H.B.wA
    H.wT WTx'
  have he9l : (e7 ++ [a] ++ [tx]).length = 16 := by simp [he7l]
  have gFx := sr2lnkrtEdSt_fx H.nkF H.B.nkA ((RH [a]).app [tx]) he9l (by omega)
    (up [tx] va8).2 haX H.B.wA H.wFF H.wY H.WFx
  set e10 := e7 ++ [a] ++ [tx] ++ [fx] with he10
  have he10l : e10.length = 17 := by simp [he10, he7l]
  have U10 : ∀ {k y : ℕ}, k < e7.length ∧ e7.getD k 0 = y → k < e10.length ∧ e10.getD k 0 = y :=
    fun h => up [fx] (up [tx] (up [a] h))
  have g3 := mul (c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e10) (n := 3)
    (hWn 3 (by omega))) (Vv (U10 vnB) (by omega)) (hWn _ (by omega))
  set e11 := e10 ++ [3 * nB] with he11
  have he11l : e11.length = 18 := by simp [he11, he10l]
  have U11 : ∀ {k y : ℕ}, k < e7.length ∧ e7.getD k 0 = y → k < e11.length ∧ e11.getD k 0 = y :=
    fun h => up [3 * nB] (U10 h)
  have v14 : 14 < e11.length ∧ e11.getD 14 0 = a := up [3 * nB] (up [fx] (up [tx] va8))
  have v15 : 15 < e11.length ∧ e11.getD 15 0 = tx := up [3 * nB] (up [fx] (last _ tx (by simp [he7l])))
  have v16 : 16 < e11.length ∧ e11.getD 16 0 = fx := up [3 * nB] (last _ fx (by simp [he7l]))
  have v17 : 17 < e11.length ∧ e11.getD 17 0 = 3 * nB := last _ _ he10l
  have RH11 : Sr2lnkrexrH Λ W S PB D ν e11 P t Kc ks := (((RH [a]).app [tx]).app [fx]).app [3 * nB]
  have ds := sr2lnkrexr_divs r 3
  have hq3 : r / 3 ≤ r := Nat.div_le_self _ _
  -- the word branch
  have hword : r < 3 * nB → Sr2lnkrexG W S PB D ν
      (.lett (.div (.v 0) (.c 3)) (.lett (sr2lnkrexmMd 19 (.v 0) (.c 3))
        (sr2lnkrtEdW5E Tab Meta WF WO FV FA Λ 20 10 11 12 13 3 14 15 16 18 19))) e11
      (sr2lnkrtEdW5V Tab Meta WF WO (FV.bs Λ t Kc ks) (FA.bs Λ t Kc ks) Λ.G Kc FV.nk FA.nk ks dg
        nT nF nB vv a tx fx (r / 3) (r % 3))
      (sr2lnkrtEdW5T (sr2lnkrtEdW5TF FV Λ t Kc ks X wm) (sr2lnkrtEdW5TF FA Λ t Kc ks X wm)
          WF.length WO.length wm (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) nB + 100 * r +
        400) := by
    intro hlt
    have gβ := div (Vv (U11 v0) (by omega)) (c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := e11) (n := 3) (hWn 3 (by omega))) (by norm_num) (hWn _ (by omega))
    set e12 := e11 ++ [r / 3] with he12
    have he12l : e12.length = 19 := by simp [he12, he11l]
    have gk := md he12l (Vv (up [r / 3] (U11 v0)) (by omega))
      (c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e12 ++ [r]) (n := 3)
        (hWn 3 (by omega))) (by norm_num) (hWn _ (by omega))
    set e13 := e12 ++ [r % 3] with he13
    have he13l : e13.length = 20 := by simp [he13, he12l]
    have U13 : ∀ {k y : ℕ}, k < e11.length ∧ e11.getD k 0 = y →
        k < 20 ∧ e13.getD k 0 = y := fun h =>
      ⟨by have := (up [r % 3] (up [r / 3] h)).1; rw [he13l] at this; exact this,
        (up [r % 3] (up [r / 3] h)).2⟩
    have hβ : r / 3 < nB := by omega
    have g5 := sr2lnkrtEdW5 (lFR := 10) (lnT := 11) (lnF := 12) (lnB := 13) (lv := 3) (la := 14)
      (ltx := 15) (lfx := 16) (lβ := 18) (lk := 19) (β := r / 3) (k := r % 3)
      H.B ((RH11.app [r / 3]).app [r % 3]) hSM he13l
      (U13 (U11 vFR)) (U13 (U11 vnT)) (U13 (U11 vnF)) (U13 (U11 vnB)) (U13 (U11 v3)) (U13 v14)
      (U13 v15) (U13 v16)
      ⟨by omega, (up [r % 3] (last e11 (r / 3) he11l)).2⟩ ⟨by omega, (last e12 (r % 3) he12l).2⟩ H.hnB hβ
      (Nat.mod_lt _ (by norm_num)) htxT hfxF hvX haX H.hFR H.hFS H.hdg H.hdD hb
    have := sr2lnkrtEdW5T_mono (sr2lnkrtEdW5TF FV Λ t Kc ks X wm) (sr2lnkrtEdW5TF FA Λ t Kc ks X wm)
      WF.length WO.length wm (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) hβ.le
    refine (lett gβ (lett gk g5)).mono ?_
    omega
  -- the scalar branch
  have hpv : 1 ≤ (FV.bs Λ t Kc ks).prod :=
    List.prod_pos (fun x hx => sr2lnkrexe_bs_one (F := FV) (Λ := Λ) t Kc ks x hx)
  have hPS := pre.PS
  have hPout := pre.Pout
  have hPAM := H.PAM
  have hWLd := H.WLd
  set TS := sr2lnkrtEdStTgT (t * Λ.G * Kc * 5) FA.wl.length wm X (FA.bs Λ t Kc ks).prod +
    sr2lnkrtEdSgPVT (t * Λ.G * Kc * FV.nk) FV.wl.length wm + sr2lnkrexmLdT X (FV.bs Λ t Kc ks).prod +
    sr2lnkrexmLdT X PA + 300 with hTS
  have hscal : ¬ r < 3 * nB → Sr2lnkrexG W S PB D ν
      (.lett (.sub (.v 0) (.v 17)) (sr2lnkrtEdSvSE FV FA Λ)) e11
      (sr2lnkrtEdSvS a (sr2lnkrtEdSvTg FA Λ t Kc ks a) tx fx vv (FV.bs Λ t Kc ks).prod PA
        (r - 3 * nB)) (TS + 400) := by
    intro hge
    have gi := sub (Vv (U11 v0) (by omega)) (Vv v17 (by omega))
    set i := r - 3 * nB with hi
    set e12 := e11 ++ [i] with he12
    have he12l : e12.length = 19 := by simp [he12, he11l]
    have U : ∀ {k y : ℕ}, k < e11.length ∧ e11.getD k 0 = y → k < e12.length ∧ e12.getD k 0 = y :=
      fun h => up [i] h
    have RH12 : Sr2lnkrexrH Λ W S PB D ν e12 P t Kc ks := RH11.app [i]
    have vi := Vv (last e11 i he11l) (show i ≤ M by omega)
    have C' := fun (n : ℕ) (hn : n ≤ 8) => c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := e12) (n := n) (hWn n (by omega))
    have b0 := (Vv (U v14) (by omega)).mono (show 15 ≤ TS by omega)
    have b1 := (sr2lnkrtEdSt_tg H.B.nkA RH12 he12l (by omega) (U v14).2 haX H.B.wA H.WTg).mono
      (show _ ≤ TS by omega)
    have b2 := (Vv (U v15) (by omega)).mono (show 15 ≤ TS by omega)
    have b3 := (Vv (U v16) (by omega)).mono (show 15 ≤ TS by omega)
    have b4 := ldiv he12l (Vv (U (U11 v3)) (by omega))
      (sr2lnkrtEdSg_pv (ℓ := 20) (RH12.app [vv]) (by simp [he12l]) H.B.wV H.WPV) hpv
      (le_trans (by exact_mod_cast (show 16 * (vv + (FV.bs Λ t Kc ks).prod + 2) ≤
        16 * (X + (FV.bs Λ t Kc ks).prod + PA + 2) by omega)) hWLd)
    have m4 := sr2lnkrexm_ldT_mono (x := vv) (y := (FV.bs Λ t Kc ks).prod) hvX le_rfl
    have r7 : ∀ xs : List ℕ, Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgRd 7 3) (e12 ++ xs) PA 60 :=
      fun xs => sr2lnkrtEdRx_cx (W := W) (D := D) (ν := ν) (k := 3) (up xs (U (U11 vP))).1
        (up xs (U (U11 vP))).2 (by omega) (Or.inr (by omega)) H.hPA (hWn _ hPAM) hSW
    have b5 := ldiv he12l (Vv (U v14) (by omega)) (r7 [a]) H.PA1
      (le_trans (by exact_mod_cast (show 16 * (a + PA + 2) ≤
        16 * (X + (FV.bs Λ t Kc ks).prod + PA + 2) by omega)) hWLd)
    have m5 := sr2lnkrexm_ldT_mono (x := a) (y := PA) haX le_rfl
    have hb5 : 15 + 60 + sr2lnkrexmLdT a PA ≤ TS + 37 := by rw [hTS]; omega
    have b6 := sr2lnkrtEdSg_pv RH12 he12l H.B.wV H.WPV
    have b7 := r7 []
    rw [List.append_nil] at b7
    have l7 := sr2lnkrtEdSv_eqU vi (C' 6 (by omega)) (fun _ => b6.mono (show _ ≤ TS by omega))
      (fun _ => b7.mono (show _ ≤ TS by omega))
    have l6 := sr2lnkrtEdSv_eqU vi (C' 5 (by omega))
      (fun _ => b5.mono hb5) (fun _ => l7.mono (show 15 + 10 + 12 + TS ≤ TS + 37 by omega))
    have l5 := sr2lnkrtEdSv_eqU vi (C' 4 (by omega))
      (fun _ => b4.mono (show _ ≤ 15 + 10 + 12 + (TS + 37) by omega)) (fun _ => l6)
    have l4 := sr2lnkrtEdSv_eqU vi (C' 3 (by omega))
      (fun _ => b3.mono (show _ ≤ 15 + 10 + 12 + (15 + 10 + 12 + (TS + 37)) by omega)) (fun _ => l5)
    have l3 := sr2lnkrtEdSv_eqU vi (C' 2 (by omega))
      (fun _ => b2.mono (by omega)) (fun _ => l4)
    have l2 := sr2lnkrtEdSv_eqU vi (C' 1 (by omega))
      (fun _ => b1.mono (by omega)) (fun _ => l3)
    have l1 := sr2lnkrtEdSv_eqU vi (C' 0 (by omega))
      (fun _ => b0.mono (by omega)) (fun _ => l2)
    exact (lett gi l1).mono (by omega)
  have hlt := lt (Vv (U11 v0) (by omega)) (Vv v17 (by omega))
    (fun h => (hword h).mono (show _ ≤ sr2lnkrtEdW5T (sr2lnkrtEdW5TF FV Λ t Kc ks X wm)
        (sr2lnkrtEdW5TF FA Λ t Kc ks X wm) WF.length WO.length wm
        (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) nB + TS + 100 * r + 400 by omega))
    (fun h => (hscal h).mono (show _ ≤ sr2lnkrtEdW5T (sr2lnkrtEdW5TF FV Λ t Kc ks X wm)
        (sr2lnkrtEdW5TF FA Λ t Kc ks X wm) WF.length WO.length wm
        (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) nB + TS + 100 * r + 400 by omega))
  rw [max_self] at hlt
  have hall := lett gA (lett gTx (lett gFx (lett g3 hlt)))
  refine hall.mono ?_
  simp only [hTS, sr2lnkrtEdSvTI]
  omega

end Sr2lnkrexG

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
# Nested kind RAM, edge writer: the staging procedures (`ModSr2LayNestedKindRamEdSw`)

Prefix `sr2lnkrtEdSw`. The address and value procedures of the staging fill loop
(`sr2lnkrtEdRvQ_meets`, called with `[r, 0, 0, v, j, C, PB]`):
* `Sr2lnkrtEdSgPH.congr`, `Sr2lnkrtEdSvH.congr`: the staging facts only read cells outside the
  block `[PB, PB + D)`;
* **`sr2lnkrtEdSw_A_meets`**: `sr2lnkrexBody 7 6 … sr2lnkrtEdSgAE` returns `sr2lnkrtEdSgA DW DL nWD r`;
* **`sr2lnkrtEdSw_V_meets`**: `sr2lnkrexBody 7 6 … (sr2lnkrtEdSvE …)` returns `sr2lnkrtEdSvV …`.
Both keep every cell outside the block.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem Sr2lnkrtEdSgPH.congrZ {W : ℤ} {S PB D : ℕ} {ν ν' : ℕ → ℤ}
    {mo C P t Kc FR nT nF nB M : ℕ} (H : Sr2lnkrtEdSgPH W S PB D ν mo C P t Kc FR nT nF nB M)
    (Z : ℕ → Prop) (hν : ∀ a, (a < PB ∨ PB + D ≤ a) → ¬ Z a → ν' a = ν a)
    (hZC : ∀ k < 18, ¬ Z (C + k)) (hZP : ∀ i < mo + 15, ¬ Z (P + i)) :
    Sr2lnkrtEdSgPH W S PB D ν' mo C P t Kc FR nT nF nB M where
  SW := H.SW
  FRS := H.FRS
  MW := H.MW
  C6 := by rw [hν _ (H.Cout 6 (by omega)) (hZC 6 (by omega)), H.C6]
  C7 := by rw [hν _ (H.Cout 7 (by omega)) (hZC 7 (by omega)), H.C7]
  Pt := by rw [hν _ (Or.inr (by have := H.Pout; omega)) (hZP _ (by omega)), H.Pt]
  PK := by rw [hν _ (Or.inr (by have := H.Pout; omega)) (hZP _ (by omega)), H.PK]
  PT := by rw [hν _ (Or.inr (by have := H.Pout; omega)) (hZP _ (by omega)), H.PT]
  PF := by rw [hν _ (Or.inr (by have := H.Pout; omega)) (hZP _ (by omega)), H.PF]
  PN := by rw [hν _ (Or.inr (by have := H.Pout; omega)) (hZP _ (by omega)), H.PN]
  CS := H.CS
  PS := H.PS
  Cout := H.Cout
  Pout := H.Pout
  bd := H.bd

/-- **The staging facts survive** every change outside the block and outside `Z`, if `Z` avoids
the context record, the param block cells and the frame digits. -/
theorem Sr2lnkrtEdSvH.congrZ {W : ℤ} {S PB D : ℕ} {ν ν' : ℕ → ℤ} {Tab Meta WF WO HY : List ℕ}
    {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {mo C P t Kc FR nT nF nB POOL : ℕ}
    {ks dg : ℕ → ℕ} {X wm M Dm Wm Rm PA : ℕ}
    (H : Sr2lnkrtEdSvH W S PB D ν Tab Meta WF WO HY FV FA FT FF Λ mo C P t Kc FR nT nF nB POOL ks
      dg X wm M Dm Wm Rm PA)
    (Z : ℕ → Prop) (hν : ∀ a, (a < PB ∨ PB + D ≤ a) → ¬ Z a → ν' a = ν a)
    (hZC : ∀ k < 18, ¬ Z (C + k)) (hZP : ∀ i < Λ.kOff + Λ.G + mo + 15, ¬ Z (P + i))
    (hZF : ∀ i < nB * (nT + nF), ¬ Z (FR + i)) :
    Sr2lnkrtEdSvH W S PB D ν' Tab Meta WF WO HY FV FA FT FF Λ mo C P t Kc FR nT nF nB POOL ks
      dg X wm M Dm Wm Rm PA where
  pre := H.pre.congrZ Z hν hZC fun i hi => hZP i (by omega)
  B := H.B
  lP := H.lP
  lt := H.lt
  lK := H.lK
  hks := fun g hg => by
    rw [hν _ (Or.inr (by have := H.pre.Pout; omega)) (hZP _ (by omega)), H.hks g hg]
  kS := H.kS
  Kc0 := H.Kc0
  ksle := H.ksle
  SM := H.SM
  C8 := by rw [hν _ (H.Cout 8 (by omega)) (hZC 8 (by omega)), H.C8]
  Cout := H.Cout
  CS := H.CS
  POOLS := H.POOLS
  hPA := by rw [hν _ (Or.inr (by have := H.pre.Pout; omega)) (hZP _ (by omega)), H.hPA]
  PA1 := H.PA1
  hnB := H.hnB
  hFR := H.hFR
  hFS := H.hFS
  hdg := fun i hi => by
    rw [hν _ (H.hFR.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (hZF i hi), H.hdg i hi]
  hdD := H.hdD
  hb := H.hb
  hb3 := H.hb3
  nkT := H.nkT
  wT := H.wT
  wY := H.wY
  WTx := H.WTx
  WTg := H.WTg
  WPV := H.WPV
  WLd := H.WLd
  PAM := H.PAM
  XM := H.XM
  txT := H.txT
  fxF := H.fxF
  nkF := H.nkF
  wFF := H.wFF
  WFx := H.WFx

theorem Sr2lnkrtEdSvH.congr {W : ℤ} {S PB D : ℕ} {ν ν' : ℕ → ℤ} {Tab Meta WF WO HY : List ℕ}
    {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {mo C P t Kc FR nT nF nB POOL : ℕ}
    {ks dg : ℕ → ℕ} {X wm M Dm Wm Rm PA : ℕ}
    (H : Sr2lnkrtEdSvH W S PB D ν Tab Meta WF WO HY FV FA FT FF Λ mo C P t Kc FR nT nF nB POOL ks
      dg X wm M Dm Wm Rm PA)
    (hν : ∀ a, (a < PB ∨ PB + D ≤ a) → ν' a = ν a) :
    Sr2lnkrtEdSvH W S PB D ν' Tab Meta WF WO HY FV FA FT FF Λ mo C P t Kc FR nT nF nB POOL ks
      dg X wm M Dm Wm Rm PA :=
  H.congrZ (fun _ => False) (fun a ha _ => hν a ha) (fun _ _ h => h) (fun _ _ h => h)
    (fun _ _ h => h)

theorem sr2lnkrtEdSw_in {PB D : ℕ} {args : List ℕ} {μ : ℕ → ℤ} (hD : args.length ≤ D) :
    ∀ a, (a < PB ∨ PB + D ≤ a) → sr2lnkrtEdIn PB (args.map fun a : ℕ => (a : ℤ)) μ a = μ a :=
  fun a ha => sr2lnkrtEd_in_out (by simp only [List.length_map]; omega)

set_option maxHeartbeats 2000000 in
/-- **The staging address procedure.** -/
theorem sr2lnkrtEdSw_A_meets {lim : Limits} {P : Program} {dp p iDiv iPow iLog PB D : ℕ}
    (hp : P[p]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog sr2lnkrtEdSgAE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {r x c vv j C DW DL nWD : ℕ} {μ : ℕ → ℤ}
    (hD : 7 + sr2lnkrexDep sr2lnkrtEdSgAE ≤ D) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : dp < lim.depth) (hr : r < nWD)
    (hCS : C + 17 < lim.space) (hout : ∀ k < 18, C + k < PB ∨ PB + D ≤ C + k)
    (h14 : μ (C + 14) = DW) (h15 : μ (C + 15) = DL) (h17 : μ (C + 17) = nWD)
    (hDW : DW + nWD ≤ lim.space) (hDL : DL + 8 ≤ lim.space) :
    Meets lim P p dp [(r : ℤ), (x : ℤ), (c : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ), (PB : ℤ)] μ 580
      fun res μ' => res = (sr2lnkrtEdSgA DW DL nWD r : ℤ) ∧
        ∀ a, ¬ (PB ≤ a ∧ a < PB + D) → μ' a = μ a := by
  have hi := sr2lnkrtEdSw_in (PB := PB) (D := D) (args := [r, x, c, vv, j, C, PB]) (μ := μ)
    (by have := sr2lnkrex_dep_pos sr2lnkrtEdSgAE; simp; omega)
  have hG := Sr2lnkrexG.sr2lnkrtEdSg_A (W := lim.word) (S := lim.space) (PB := PB) (D := D)
    (ν := sr2lnkrtEdIn PB ([r, x, c, vv, j, C, PB].map fun a : ℕ => (a : ℤ)) μ)
    (env := [r, x, c, vv, j, C, PB]) (C := C) (by simp) rfl rfl hr hCS hsw hout
    (by rw [hi _ (hout 14 (by omega)), h14]) (by rw [hi _ (hout 15 (by omega)), h15])
    (by rw [hi _ (hout 17 (by omega)), h17]) hDW hDL
  have hm := sr2lnkrtEdRx_meets hp hdiv hpow hlog (args := [r, x, c, vv, j, C, PB]) (μ := μ) rfl
    (by norm_num) rfl hD hsp hsw hd hG
  simp only [List.map_cons, List.map_nil] at hm
  exact hm.mono (by norm_num) fun res μ' ⟨h1, h2⟩ =>
    ⟨h1, fun a ha => h2 a (by show a < PB ∨ PB + D ≤ a; omega)⟩

set_option maxHeartbeats 2000000 in
/-- **The staging value procedure.** -/
theorem sr2lnkrtEdSw_V_meets {lim : Limits} {P : Program} {dp p iDiv iPow iLog PB D : ℕ}
    {Tab Meta WF WO HY : List ℕ} {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL}
    {mo C Pp t Kc FR nT nF nB POOL : ℕ} {ks dg : ℕ → ℕ} {X wm M Dm Wm Rm PA : ℕ}
    (hp : P[p]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog
      (sr2lnkrtEdSvE Tab Meta WF WO HY FV FA FT FF Λ mo)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {r x c vv j a : ℕ} {μ : ℕ → ℤ}
    (H : Sr2lnkrtEdSvH lim.word lim.space PB D μ Tab Meta WF WO HY FV FA FT FF Λ mo C Pp t Kc FR nT
      nF nB POOL ks dg X wm M Dm Wm Rm PA)
    (hD : 7 + sr2lnkrexDep (sr2lnkrtEdSvE Tab Meta WF WO HY FV FA FT FF Λ mo) ≤ D)
    (hsp : PB + D ≤ lim.space) (hd : dp < lim.depth)
    (hr : r < 3 * nB + 8) (hvX : vv ≤ X) (haX : a ≤ X) (hPj : POOL + j < lim.space)
    (hPo : POOL + j < PB ∨ PB + D ≤ POOL + j) (ha : μ (POOL + j) = a) :
    Meets lim P p dp [(r : ℤ), (x : ℤ), (c : ℤ), (vv : ℤ), (j : ℤ), (C : ℤ), (PB : ℤ)] μ
      (sr2lnkrtEdSvT
        (sr2lnkrtEdW5T (sr2lnkrtEdW5TF FV Λ t Kc ks X wm) (sr2lnkrtEdW5TF FA Λ t Kc ks X wm)
          WF.length WO.length wm (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) nB)
        (sr2lnkrtEdStTxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FT.wl.length wm X
          (FA.bs Λ t Kc ks).prod)
        (sr2lnkrtEdStFxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FF.wl.length wm X
          (FA.bs Λ t Kc ks).prod HY.length)
        (sr2lnkrtEdStTgT (t * Λ.G * Kc * 5) FA.wl.length wm X (FA.bs Λ t Kc ks).prod)
        (sr2lnkrtEdSgPVT (t * Λ.G * Kc * FV.nk) FV.wl.length wm)
        (sr2lnkrexmLdT X (FV.bs Λ t Kc ks).prod) (sr2lnkrexmLdT X PA) r + 80)
      fun res μ' => res = (sr2lnkrtEdSvV Tab Meta WF WO HY FV FA FT FF Λ t Kc ks dg nT nF nB vv a
          PA r : ℤ) ∧ ∀ a, ¬ (PB ≤ a ∧ a < PB + D) → μ' a = μ a := by
  have hi := sr2lnkrtEdSw_in (PB := PB) (D := D) (args := [r, x, c, vv, j, C, PB]) (μ := μ)
    (by have := sr2lnkrex_dep_pos (sr2lnkrtEdSvE Tab Meta WF WO HY FV FA FT FF Λ mo); simp; omega)
  have hG := Sr2lnkrexG.sr2lnkrtEdSv (H.congr hi) (env := [r, x, c, vv, j, C, PB]) (r := r)
    (vv := vv) (j := j) (by simp)
    rfl rfl rfl rfl hr hvX haX hPj hPo (by rw [hi _ hPo, ha])
  have hm := sr2lnkrtEdRx_meets hp hdiv hpow hlog (args := [r, x, c, vv, j, C, PB]) (μ := μ) rfl
    (by norm_num) rfl hD hsp H.pre.SW hd hG
  simp only [List.map_cons, List.map_nil] at hm
  exact hm.mono (by omega) fun res μ' ⟨h1, h2⟩ =>
    ⟨h1, fun a ha => h2 a (by show a < PB ∨ PB + D ≤ a; omega)⟩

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
# Nested kind RAM: the param-block bridge (`ModSr2LayNestedKindRamFrPb`)

Prefix `sr2lnkrf`. The cells of the nested param block `sr2lnkrqPar … (sr2lnkrbL …) N es`
(layout of ModSr2LayNestedKindRamPm, `M = 7 + nb`) as family quantities, for `0 < η` and
`S.dom`:

    0 nd = sr2lnkdNd        1 rad = sr2lnkdRadOf        3 PA = Γ.PA t
    M+2 t = sr2lnksT        M+3 Kc = Γ.Kc               M+9 nTag = Z.nTag t
    M+11 nFam = Z.nFam t    M+14 nBlk = Z.nBlk t        M+32+j ks_j = sr2lnksKs j

with `Γ = sr2lnksGeo …`, `Z = sr2lnkdSplitOf …`, `t = sr2lnksT …`, at `n = sr2lnkpN L nc` and the
caps `sr2lnkp_caps hk hL nc`. Main result `sr2lnkrfPB_vals` (in `getD` form, for any `om`), plus
`sr2lnkrf_seg_get` (read a cell of a `Seg`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The param block of the nested kind at `(N, es)`. -/
noncomputable abbrev sr2lnkrfPar (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (nX : ℕ)
    (ssX : List Sr2lvkdrLS) (N : ℕ) (es : List ℕ) : List ℤ :=
  sr2lnkrqPar L (sr2lnkrmNp L.nb nX) (sr2lnkrbSs L nc η ssX) (sr2lnkrbL L nc η) N es

theorem sr2lnkrfPar_length (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (nX : ℕ) (ssX : List Sr2lvkdrLS)
    (N : ℕ) (es : List ℕ) : (sr2lnkrfPar L nc η nX ssX N es).length = sr2lnkrmNp L.nb nX :=
  sr2lnkrqPar_length _ _ _ _ _ _

theorem sr2lnkrf_par_getD (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (nX : ℕ) (ssX : List Sr2lvkdrLS)
    (N : ℕ) (es : List ℕ) {i : ℕ} (hi : i < sr2lnkrmNp L.nb nX) :
    (sr2lnkrfPar L nc η nX ssX N es).getD i 0 =
      sr2lkriRun 0 (sr2lnkrbL L nc η) (sr2lnkrqG0 L (sr2lnkrbSs L nc η ssX) N es) i := by
  have hl := sr2lnkrfPar_length L nc η nX ssX N es
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact sr2lnkrg_par_get L nc η nX ssX N es i (by rw [sr2lnkrqPar_length]; exact hi)

/-- Reading a cell of a segment. -/
theorem sr2lnkrf_seg_get {μ : ℕ → ℤ} {PB : ℕ} {l : List ℤ} (h : Seg μ PB l) {i : ℕ}
    (hi : i < l.length) : μ (PB + i) = l.getD i 0 := by
  rw [h i hi, List.getD_eq_getElem _ _ hi]

/-- **The family values of the nested param block.** -/
structure Sr2lnkrfPBVals (L : Sr2LaySpec) (n nc : ℕ) (hcap : Sr2lnksCaps L n nc)
    (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ) (l : List ℤ) : Prop where
  nd : l.getD 0 0 = (sr2lnkdNd L n nc hcap om η N es : ℤ)
  rad : l.getD 1 0 = (sr2lnkdRadOf L n nc hcap om η N es : ℤ)
  pa : l.getD 3 0 = ((sr2lnksGeo L n nc hcap η N es om).PA (sr2lnksT L nc η N es) : ℤ)
  t : l.getD (sr2lnkrmM L.nb + 2) 0 = (sr2lnksT L nc η N es : ℤ)
  kc : l.getD (sr2lnkrmM L.nb + 3) 0 = ((sr2lnksGeo L n nc hcap η N es om).Kc : ℤ)
  ntag : l.getD (sr2lnkrmM L.nb + 9) 0 =
    ((sr2lnkdSplitOf L n nc hcap η N es om).nTag (sr2lnksT L nc η N es) : ℤ)
  nfam : l.getD (sr2lnkrmM L.nb + 11) 0 =
    ((sr2lnkdSplitOf L n nc hcap η N es om).nFam (sr2lnksT L nc η N es) : ℤ)
  nblk : l.getD (sr2lnkrmM L.nb + 14) 0 =
    ((sr2lnkdSplitOf L n nc hcap η N es om).nBlk (sr2lnksT L nc η N es) : ℤ)
  ks : ∀ j : Fin L.nb, l.getD (sr2lnkrmM L.nb + 32 + j) 0 = (sr2lnksKs L nc η N es j : ℤ)

set_option maxHeartbeats 2000000 in
/-- **The param-block bridge.** -/
theorem sr2lnkrfPB_vals {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η) {nX : ℕ}
    {ssX : List Sr2lvkdrLS} (hX : Sr2lnkrbXOk L.nb nX ssX) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    Sr2lnkrfPBVals L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es
      (sr2lnkrfPar L nc η nX ssX N es) := by
  have hnp : ∀ i, i < sr2lnkrmM L.nb + 32 + L.nb → i < sr2lnkrmNp L.nb nX := fun i hi => by
    unfold sr2lnkrmNp sr2lnkrmX; unfold sr2lnkrmM at hi; omega
  obtain ⟨v0, v1, -, v3⟩ := sr2lnkrb_vals hk hL nc om hη hX hdom 0 0 0
  obtain ⟨hz, hN, -⟩ := sr2lnkrb_g0 hk hL nc hη.le hX N es
  set G0 := sr2lnkrqG0 L (sr2lnkrbSs L nc η ssX) N es with hG0
  have O := sr2lnkrv_out L.nb (sr2lnkK L) (sr2lnkrbRad L nc) (sr2lnkhCap η) (sr2lnkrbWTC L nc)
    (sr2lnkrpFB L nc) (sr2lnkrbWPA L nc) G0 hz
  have hT : sr2lnkrvT L.nb G0 = ((∑ j : Fin L.nb, sr2lnksNs L nc η N es j : ℕ) : ℤ) := by
    unfold sr2lnkrvT
    rw [sr2lnkrb_sum_fin L.nb (fun j => G0 (4 + j))]
    push_cast
    exact sum_congr rfl fun j _ => hN j
  have ht : sr2lnkrvt L.nb (sr2lnkK L) G0 = sr2lnksT L nc η N es := by
    unfold sr2lnkrvt
    rw [hT, Int.toNat_natCast, sr2lnkrp_t_eq]
  have hks : ∀ j : Fin L.nb, sr2lnkrvKs L.nb (sr2lnkK L) G0 j = (sr2lnksKs L nc η N es j : ℤ) := by
    intro j
    unfold sr2lnkrvKs sr2lnkrmCv
    rw [hN j, ht, Int.toNat_natCast, Int.toNat_natCast, sr2lnkrp_ks_eq]
  have hW : ∀ w : ℕ → ℕ, sr2lnkrvW L.nb (sr2lnkK L) G0 w =
      ((∑ j : Fin L.nb, sr2lnksKs L nc η N es j * w j : ℕ) : ℤ) := by
    intro w
    unfold sr2lnkrvW
    rw [sr2lnkrb_sum_fin L.nb (fun j => sr2lnkrvKs L.nb (sr2lnkK L) G0 j * (w j : ℤ))]
    push_cast
    exact sum_congr rfl fun j _ => by rw [hks j]
  have hpw : ∀ w : ℕ → ℕ, (((sr2lnkrvt L.nb (sr2lnkK L) G0 : ℕ) : ℤ) *
      sr2lnkrvW L.nb (sr2lnkK L) G0 w).toNat =
      sr2lnksT L nc η N es * ∑ j : Fin L.nb, sr2lnksKs L nc η N es j * w j := by
    intro w
    rw [hW, ht, ← Nat.cast_mul, Int.toNat_natCast]
  have hKc : ((sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).Kc : ℤ) =
      sr2lnkrvW L.nb (sr2lnkK L) G0 (fun _ => 1) := by
    rw [hW]; simp only [mul_one]; rfl
  have g : ∀ i, i < sr2lnkrmM L.nb + 32 + L.nb →
      (sr2lnkrfPar L nc η nX ssX N es).getD i 0 =
        sr2lkriRun 0 (sr2lnkrbL L nc η) G0 i := fun i hi =>
    sr2lnkrf_par_getD L nc η nX ssX N es (hnp i hi)
  have hM : ∀ r, r < 32 → sr2lnkrmM L.nb + r < sr2lnkrmM L.nb + 32 + L.nb := fun r hr => by
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g 0 (by unfold sr2lnkrmM; omega)]; exact v0
  · rw [g 1 (by unfold sr2lnkrmM; omega)]; exact v1
  · rw [g 3 (by unfold sr2lnkrmM; omega)]; exact v3
  · rw [g _ (hM 2 (by norm_num))]; unfold sr2lnkrbL; rw [O.t, ht]
  · rw [g _ (hM 3 (by norm_num))]; unfold sr2lnkrbL; rw [O.kc, hKc]
  · rw [g _ (hM 9 (by norm_num))]; unfold sr2lnkrbL
    rw [O.ntag, hpw, sr2lnkw_nTag_eq]
    unfold sr2lnkrbWTC
    rfl
  · rw [g _ (hM 11 (by norm_num))]; unfold sr2lnkrbL
    rw [O.nfam, hpw, sr2lnkrp_nFam_eq]
  · rw [g _ (hM 14 (by norm_num))]; unfold sr2lnkrbL
    rw [O.nblk, ht, ← hKc]
    unfold Sr2lnkdSplit.nBlk
    rw [sr2lnks_G]
    push_cast; ring
  · intro j
    rw [g _ (by have := j.isLt; omega)]; unfold sr2lnkrbL
    rw [O.ks j j.isLt, hks j]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wEdges package: the bundles from the param block (`ModSr2LayNestedKindRamEdDn2`)

Prefix `sr2lnkre`. Part Dn2. The facts the staging prefix reads from memory (`Sr2lnkrtEdSgPH`) from
the param block `Seg ν P (sr2lnkrfPar …)` (via `sr2lnkrfPB_vals`) and the context cells `C + 6 = P`,
`C + 7 = FR`. The values: `t = sr2lnksT`, `Kc = Γ.Kc`, `nT = Z.nTag t`, `nF = Z.nFam t`, `nB = Z.nBlk t`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Pb

variable {Sp : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK Sp L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
  (hX : Sr2lnkrbXOk L.nb nX ssX) {N : ℕ} {es : List ℕ} (hdom : Sp.dom (es.map (srExchRate N)))

include hη hX hdom

/-- **The staging prefix facts** from the param block. -/
theorem sr2lnkre_SgPH {W : ℤ} {S PB D C P FR M : ℕ} {ν : ℕ → ℤ}
    (hseg : Seg ν P (sr2lnkrfPar L nc η nX ssX N es))
    (SW : (S : ℤ) ≤ W) (MW : (M : ℤ) ≤ W)
    (C6 : ν (C + 6) = P) (C7 : ν (C + 7) = FR)
    (CS : C + 7 < S) (PS : P + (sr2lnkrmM L.nb + 14) < S)
    (Cout : ∀ k < 8, C + k < PB ∨ PB + D ≤ C + k) (Pout : PB + D ≤ P) (FRS : FR ≤ S)
    (bd : sr2lnksT L nc η N es + (sr2lnkreΓ hk hL nc om η N es).Kc +
        (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) +
        (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es) +
        (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) ≤ M) :
    Sr2lnkrtEdSgPH W S PB D ν (sr2lnkrmM L.nb) C P (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc FR
      ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es))
      ((sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es))
      ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) M where
  SW := SW
  MW := MW
  C6 := C6
  C7 := C7
  Pt := by
    have h := (sr2lnkrfPB_vals hk hL nc om hη hX hdom).t
    have hl : sr2lnkrmM L.nb + 2 < (sr2lnkrfPar L nc η nX ssX N es).length := by
      rw [sr2lnkrfPar_length]; unfold sr2lnkrmNp sr2lnkrmX sr2lnkrmM; omega
    rw [sr2lnkrf_seg_get hseg hl, h]
  PK := by
    have h := (sr2lnkrfPB_vals hk hL nc om hη hX hdom).kc
    have hl : sr2lnkrmM L.nb + 3 < (sr2lnkrfPar L nc η nX ssX N es).length := by
      rw [sr2lnkrfPar_length]; unfold sr2lnkrmNp sr2lnkrmX sr2lnkrmM; omega
    rw [sr2lnkrf_seg_get hseg hl, h]
  PT := by
    have h := (sr2lnkrfPB_vals hk hL nc om hη hX hdom).ntag
    have hl : sr2lnkrmM L.nb + 9 < (sr2lnkrfPar L nc η nX ssX N es).length := by
      rw [sr2lnkrfPar_length]; unfold sr2lnkrmNp sr2lnkrmX sr2lnkrmM; omega
    rw [sr2lnkrf_seg_get hseg hl, h]
  PF := by
    have h := (sr2lnkrfPB_vals hk hL nc om hη hX hdom).nfam
    have hl : sr2lnkrmM L.nb + 11 < (sr2lnkrfPar L nc η nX ssX N es).length := by
      rw [sr2lnkrfPar_length]; unfold sr2lnkrmNp sr2lnkrmX sr2lnkrmM; omega
    rw [sr2lnkrf_seg_get hseg hl, h]
  PN := by
    have h := (sr2lnkrfPB_vals hk hL nc om hη hX hdom).nblk
    have hl : sr2lnkrmM L.nb + 14 < (sr2lnkrfPar L nc η nX ssX N es).length := by
      rw [sr2lnkrfPar_length]; unfold sr2lnkrmNp sr2lnkrmX sr2lnkrmM; omega
    rw [sr2lnkrf_seg_get hseg hl, h]
  CS := CS
  PS := PS
  Cout := Cout
  Pout := Pout
  FRS := FRS
  bd := bd

end Pb

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wEdges package: the table bounds (`ModSr2LayNestedKindRamEdDn2b`)

Prefix `sr2lnkre`. Part Dn2 (tables). `Sr2lnkrtEdXTB` for `Tab = sr2lnkrfTab`, `Meta = sr2lnkrfMeta`
with the constants `Wm = Tab.sum`, `Rm = Σ_j TR_j` (functions of `(L, nc, om)`); the only hypothesis is
the single numeric inequality `sr2lnkreTbK ≤ M`.
-/

namespace APSPResearch.Modular.SharedRows

section Tb

variable (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc)

/-- The table word bound. -/
def sr2lnkreTbW : ℕ := (sr2lnkrfTab L nc om).sum

/-- The row bound. -/
def sr2lnkreTbR : ℕ := ∑ j ∈ Finset.range (6 * L.nb), sr2lnkrfTR L nc (j / 6) (j % 6)

/-- The requirement on `M`. -/
def sr2lnkreTbK (Dm : ℕ) : ℕ :=
  (sr2lnkrfTab L nc om).length + (sr2lnkrfMeta L nc).length + (sr2lnkrfMeta L nc).sum +
    ∑ j ∈ Finset.range (6 * L.nb), (16 * (Dm + sr2lnkrfTR L nc (j / 6) (j % 6) + 2) + 3 * j + 2 +
      sr2lnkrfTOff L nc (j / 6) (j % 6) +
      sr2lnkrfTR L nc (j / 6) (j % 6) * 2 ^ sr2lnkrfTW L nc (j / 6) (j % 6) + sr2lnkreTbW L nc om)


end Tb


section W5

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lnkreWF_length : (sr2lnkreWF L nc).length = L.nb := by
  unfold sr2lnkreWF; simp

theorem sr2lnkreWO_length : (sr2lnkreWO L nc).length = L.nb := by
  unfold sr2lnkreWO; simp


end W5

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
# Nested kind RAM, wEdges package: tag and family radix lists (`ModSr2LayNestedKindRamEdDn2c`)

Prefix `sr2lnkre`. Part Dn2 (radices). `FT.bs`, `FF.bs` of the program constants are the radix lists
of `nTag`, `nFam`; consequences `txT`, `fxF` of the staging bundle.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Rad

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lnkre_FT_bs (t : ℕ) :
    (sr2lnkreFT L nc).bs (sr2lnkreΛ L) t (sr2lnkreΓ hk hL nc om η N es).Kc
      (sr2lnkreΓ hk hL nc om η N es).ks =
    sr2lnklBs t (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
      (sr2lnkreΓ hk hL nc om η N es).Kc 2 (sr2lnkreZ hk hL nc om η N es).rT := by
  rw [sr2lnkretx_fam_bs (w := fun g q => if q = 0 then (sr2lnkreΓ hk hL nc om η N es).tg g
      else (sr2lnkreΓ hk hL nc om η N es).ch g) (fun _ _ => rfl)
    (fun g hg q hq => by
      have hq' : q < 2 := hq
      rw [sr2lnkreFT_w L nc hg hq']
      split_ifs <;> rfl)]
  rw [sr2lnkre_G nc η N es]
  rfl


theorem sr2lnkre_FF_bs (t : ℕ) :
    (sr2lnkreFF L nc).bs (sr2lnkreΛ L) t (sr2lnkreΓ hk hL nc om η N es).Kc
      (sr2lnkreΓ hk hL nc om η N es).ks =
    sr2lnklBs t (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
      (sr2lnkreΓ hk hL nc om η N es).Kc 2 (sr2lnkreZ hk hL nc om η N es).rF := by
  rw [sr2lnkretx_fam_bs (w := fun g q => if q = 0 then (sr2lnkreΓ hk hL nc om η N es).tg g -
      (sr2lnkreZ hk hL nc om η N es).hi g
      else (sr2lnkreΓ hk hL nc om η N es).ch g - (sr2lnkreZ hk hL nc om η N es).yi g)
    (fun _ _ => rfl)
    (fun g hg q hq => by
      have hq' : q < 2 := hq
      rw [sr2lnkreFF_w L nc hg hq']
      split_ifs <;> rfl)]
  rw [sr2lnkre_G nc η N es]
  rfl

theorem sr2lnkre_nTag_prod (t : ℕ) :
    (sr2lnkreZ hk hL nc om η N es).nTag t =
      ((sr2lnkreFT L nc).bs (sr2lnkreΛ L) t (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod := by
  rw [sr2lnkre_FT_bs hk hL nc om η N es]; rfl

theorem sr2lnkre_nFam_prod (t : ℕ) :
    (sr2lnkreZ hk hL nc om η N es).nFam t =
      ((sr2lnkreFF L nc).bs (sr2lnkreΛ L) t (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod := by
  rw [sr2lnkre_FF_bs hk hL nc om η N es]; rfl

theorem sr2lnkre_txT (t a : ℕ) :
    sr2lnkrtEdSvTx (sr2lnkreFT L nc) (sr2lnkreFA L nc) (sr2lnkreΛ L) t
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks a <
      (sr2lnkreZ hk hL nc om η N es).nTag t := by
  rw [sr2lnkre_nTag_prod hk hL nc om η N es]
  refine sr2itEncS_lt _ _ fun j hj => Nat.mod_lt _ ?_
  have := Sr2lnkrexG.sr2lnkrexr_bs_pos (F := sr2lnkreFT L nc) (Λ := sr2lnkreΛ L) t (sr2lnkreΓ hk hL nc om η N es).Kc
    (sr2lnkreΓ hk hL nc om η N es).ks j
  omega

theorem sr2lnkre_fxF (t a : ℕ) :
    sr2lnkrtEdSvFx (sr2lnkreFF L nc) (sr2lnkreFA L nc) (sr2lnkreHY L nc) (sr2lnkreΛ L) t
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks a <
      (sr2lnkreZ hk hL nc om η N es).nFam t := by
  rw [sr2lnkre_nFam_prod hk hL nc om η N es]
  refine sr2itEncS_lt _ _ fun j hj => Nat.mod_lt _ ?_
  have := Sr2lnkrexG.sr2lnkrexr_bs_pos (F := sr2lnkreFF L nc) (Λ := sr2lnkreΛ L) t (sr2lnkreΓ hk hL nc om η N es).Kc
    (sr2lnkreΓ hk hL nc om η N es).ks j
  omega

end Rad

section SvH

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
  (hX : Sr2lnkrbXOk L.nb nX ssX) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))

include hη hX hdom


end SvH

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
# Nested kind RAM, wEdges package: the staged block data (`ModSr2LayNestedKindRamEdDn2d`)

Prefix `sr2lnkre`. Part Dn2 (staged data). `sr2lnkre_XBk`: `Sr2lnkrtEdXBk` for the staged memory at
`DW` with `wd = sr2lnkrtEdW5V`, from the staging postcondition (`hwd`, the staged words) and the
frame digits.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkre_digit_le_prod {bs : List ℕ} (hp : ∀ i, 1 ≤ bs.getD i 1) (x j : ℕ) :
    incSplitDigit bs x j ≤ bs.prod := by
  unfold incSplitDigit
  have h1 := hp j
  have hlt : x / (bs.drop (j + 1)).prod % bs.getD j 1 < bs.getD j 1 := Nat.mod_lt _ (by omega)
  have hpos : 0 < bs.prod := List.prod_pos (fun y hy => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have := hp i
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this)
  have : bs.getD j 1 ≤ bs.prod := by
    by_cases hj : j < bs.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact Nat.le_of_dvd hpos (List.dvd_prod (List.getElem_mem hj))
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      exact hpos
  omega

theorem sr2lnkre_W5V_le {W : ℤ} {Tab Meta WF WO : List ℕ} {FV FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL}
    {t Kc : ℕ} {ks : ℕ → ℕ} {X wm M Dm Wm Rm : ℕ}
    (B : Sr2lnkrtEdW5B W Tab Meta WF WO FV FA Λ t Kc ks X wm M Dm Wm Rm)
    (dg : ℕ → ℕ) (nT nF nB vv a tx fx β k : ℕ) :
    sr2lnkrtEdW5V Tab Meta WF WO (FV.bs Λ t Kc ks) (FA.bs Λ t Kc ks) Λ.G Kc FV.nk FA.nk ks dg
      nT nF nB vv a tx fx β k ≤ Wm := by
  have hT := sr2lnkrtEdX_tev_le B.TB
  have hA : ∀ s g c q, sr2lnkrtEdW5Fd (FA.bs Λ t Kc ks) Λ.G Kc FA.nk a s g c q ≤ Wm := fun s g c q =>
    (sr2lnkre_digit_le_prod (fun i => Sr2lnkrexG.sr2lnkrexr_bs_pos (F := FA) (Λ := Λ) t Kc ks i) _ _).trans
      (by have := B.cwW; have := Nat.le_mul_of_pos_left ((FA.bs Λ t Kc ks).prod) (Nat.two_pow_pos wm); omega)
  unfold sr2lnkrtEdW5V sr2lnkrtEdW5Wd
  split_ifs <;> first | exact Nat.zero_le _ | exact hT _ _ _ | exact hA _ _ _ _

/-- **The staged block data** from the staging postcondition. -/
theorem sr2lnkre_XBk {W : ℤ} {Tab Meta WF WO : List ℕ} {FV FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL}
    {t Kc : ℕ} {ks : ℕ → ℕ} {X wm M Dm Wm Rm : ℕ}
    (B : Sr2lnkrtEdW5B W Tab Meta WF WO FV FA Λ t Kc ks X wm M Dm Wm Rm)
    {S PB D FR DW nT nF nB : ℕ} {ν : ℕ → ℤ} {dg : ℕ → ℕ} {vv a tx fx : ℕ}
    (hFR : FR + nB * (nT + nF) ≤ PB ∨ PB + D ≤ FR) (hDW : DW + 3 * nB ≤ PB ∨ PB + D ≤ DW)
    (FRS : FR + nB * (nT + nF) ≤ S) (DWS : DW + 3 * nB ≤ S)
    (hwd : ∀ β < nB, ∀ k < 3, ν (DW + 3 * β + k) =
      (sr2lnkrtEdW5V Tab Meta WF WO (FV.bs Λ t Kc ks) (FA.bs Λ t Kc ks) Λ.G Kc FV.nk FA.nk ks dg
        nT nF nB vv a tx fx β k : ℕ))
    (hdg : ∀ i < nB * (nT + nF), ν (FR + i) = (dg i : ℤ)) (hdD : ∀ i < nB * (nT + nF), dg i ≤ Dm) :
    Sr2lnkrtEdXBk S PB D ν FR DW nT nF nB
      (fun β k => sr2lnkrtEdW5V Tab Meta WF WO (FV.bs Λ t Kc ks) (FA.bs Λ t Kc ks) Λ.G Kc FV.nk
        FA.nk ks dg nT nF nB vv a tx fx β k) dg Wm Dm :=
  ⟨hFR, hDW, FRS, DWS, hwd, hdg, fun β _ k _ => sr2lnkre_W5V_le B dg nT nF nB vv a tx fx β k, hdD⟩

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
# Nested kind RAM, wEdges package: positivity (`ModSr2LayNestedKindRamEdDn2e`)

Prefix `sr2lnkre`. `0 < Kc` once `2^(K Bp) ≤ N`; `1 ≤ PA`; `1 ≤ nF`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Pos

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (hnc : 0 < nc) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 ≤ η) {N : ℕ}
  (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))

include hN hdom hnc hη

theorem sr2lnkre_Kc_pos : 0 < (sr2lnkreΓ hk hL nc om η N es).Kc := by
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  obtain ⟨ht, hks, hcov⟩ := sr2lnks_group hL hnc hdom hLr
  have hLp : (0 : ℝ) < sr2lnksLr L η N := by
    refine lt_of_lt_of_le ?_ hLr
    have h1 : 0 < sr2lnkK L := sr2lnkK_pos L
    have h2 : 0 < sr2lnkBp L nc :=
      Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
    positivity
  by_contra hc
  have hKc : (sr2lnkreΓ hk hL nc om η N es).Kc = 0 := by omega
  have hz : ∀ j, sr2lnksKs L nc η N es j = 0 := by
    intro j
    have : sr2lnksKc L nc η N es = 0 := hKc
    unfold sr2lnksKc at this
    exact (Finset.sum_eq_zero_iff.mp this) j (mem_univ _)
  have hl0 : ∀ j, ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) = 0 := by
    intro j
    have := hcov j
    rw [hz j] at this
    simp at this
    have hn : (0 : ℝ) ≤ ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) := by
      exact_mod_cast hL.lam_nonneg _ hdom j
    rcases mul_eq_zero.mp (le_antisymm this (mul_nonneg hn hLp.le)) with h | h
    · exact h
    · exact absurd h hLp.ne'
  have hsum : ∑ j, ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) = 1 := by
    rw [← Rat.cast_sum]; exact_mod_cast hL.lam_sum _ hdom
  simp [hl0] at hsum

end Pos

section PosB

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lnkre_PA_pos (t : ℕ) : 1 ≤ (sr2lnkreΓ hk hL nc om η N es).PA t :=
  Sr2lnklGeo.PA_pos _ t

theorem sr2lnkre_nF_pos (t : ℕ) : 1 ≤ (sr2lnkreZ hk hL nc om η N es).nFam t := by
  rw [sr2lnkre_nFam_prod hk hL nc om η N es]
  show 0 < _
  refine List.prod_pos (fun y hy => ?_)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  have := Sr2lnkrexG.sr2lnkrexr_bs_pos (F := sr2lnkreFF L nc) (Λ := sr2lnkreΛ L) t
    (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks i
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this

end PosB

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
# Nested kind RAM, edge writer: the receiver's position builders (`ModSr2LayNestedKindRamEdRv2B`)

Prefix `sr2lnkrtEdRv2`. Position builders (`Sr2lnkrtTuNxB`, ModSr2LayNestedKindRamTuNxE) for the
tuple bits `z` and the crossing counts `sig`:
* `sr2lnkrtEdRv2Df eA eB`: `A ∧ ¬B` (**`Sr2lnkrtTuNxB.sr2lnkrtEdRv2_df`**; `ZS = Q ∖ P`);
* `sr2lnkrtEdRv2Ge Wn G lK lg`: `[p / Wn / 3 / Kc % G = g]` (`Kc`, `g` at levels `lK`, `lg`;
  the divisions are of the position, which is small) (**`.sr2lnkrtEdRv2_ge`**);
* `sr2lnkrtEdRv2Sg eP eQ Wn G lK lg`: `P ∧ ¬Q ∧ [nktG p = g]` (**`.sr2lnkrtEdRv2_sg`**).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- `A ∧ ¬B`. -/
def sr2lnkrtEdRv2Df (eA eB : ℕ → ℕ → Sr2lnkrexE) : ℕ → ℕ → Sr2lnkrexE :=
  fun ℓ' lp => mul (eA ℓ' lp) (sub (c 1) (eB ℓ' lp))

/-- `[p / Wn / 3 / Kc % G = g]`. -/
def sr2lnkrtEdRv2Ge (Wn G lK lg : ℕ) : ℕ → ℕ → Sr2lnkrexE :=
  fun ℓ' lp => eq (sr2lnkrexmMd ℓ' (Sr2lnkrexE.div (Sr2lnkrexE.div (Sr2lnkrexE.div (v lp) (c Wn))
    (c 3)) (v lK)) (c G)) (v lg) (c 1) (c 0)

/-- `P ∧ ¬Q ∧ [nktG p = g]`. -/
def sr2lnkrtEdRv2Sg (eP eQ : ℕ → ℕ → Sr2lnkrexE) (Wn G lK lg : ℕ) : ℕ → ℕ → Sr2lnkrexE :=
  fun ℓ' lp => mul (sr2lnkrtEdRv2Df eP eQ ℓ' lp) (sr2lnkrtEdRv2Ge Wn G lK lg ℓ' lp)

/-- Time of the group test. -/
def sr2lnkrtEdRv2GeT (m : ℕ) : ℕ := 1000 + 200 * m

namespace Sr2lnkrtTuNxB

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {m : ℕ}

theorem sr2lnkrtEdRv2_df {eA eB : ℕ → ℕ → Sr2lnkrexE} {A B : ℕ → Bool} {tA tB : ℕ}
    (hW1 : (1 : ℤ) ≤ W)
    (hA : Sr2lnkrtTuNxB W S PB D ν eA env m (fun p => if A p then 1 else 0) tA)
    (hB : Sr2lnkrtTuNxB W S PB D ν eB env m (fun p => if B p then 1 else 0) tB) :
    Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtEdRv2Df eA eB) env m
      (fun p => if (A p && !B p) then 1 else 0) (tA + tB + 60) := by
  intro xs p hp
  have g1 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ xs ++ [p]) (n := 1) (by simpa using hW1)
  have gB := Sr2lnkrexG.sub g1 (hB xs p hp)
  have hv : (if A p then 1 else 0) * (1 - (if B p then 1 else 0)) =
      (if (A p && !B p) then 1 else 0 : ℕ) := by
    cases A p <;> cases B p <;> rfl
  have hle : (if A p then 1 else 0) * (1 - (if B p then 1 else 0)) ≤ (1 : ℕ) := by
    rw [hv]; exact sr2lnkrtTuNx_ite01 _
  have := Sr2lnkrexG.mul (hA xs p hp) gB (le_trans (by exact_mod_cast hle) hW1)
  rw [hv] at this
  exact this.mono (by omega)

set_option maxHeartbeats 2000000 in
theorem sr2lnkrtEdRv2_ge {Wn G lK lg Kc g M : ℕ} (hMW : (M : ℤ) ≤ W)
    (vK : lK < env.length ∧ env.getD lK 0 = Kc) (vg : lg < env.length ∧ env.getD lg 0 = g)
    (hWn : 1 ≤ Wn) (hK : 1 ≤ Kc) (hG : 1 ≤ G) (hM : m + Wn + Kc + G + g + 8 ≤ M) :
    Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtEdRv2Ge Wn G lK lg) env m
      (fun p => if p / Wn / 3 / Kc % G = g then 1 else 0) (sr2lnkrtEdRv2GeT m) := by
  intro xs p hp
  have hWn' : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  set e := env ++ xs ++ [p] with he
  have hel : e.length = env.length + xs.length + 1 := by simp [he]; omega
  have gp : Sr2lnkrexG W S PB D ν (.v (env.length + xs.length)) e p 15 :=
    Sr2lnkrexG.vat (by omega) (by rw [he, show env.length + xs.length = (env ++ xs).length by simp,
      ← Nat.add_zero (env ++ xs).length, sr2lnkrexm_getD_app]; rfl) (hWn' p (by omega))
  have lift : ∀ {k y : ℕ}, k < env.length ∧ env.getD k 0 = y → k < e.length ∧ e.getD k 0 = y :=
    fun h => ⟨by omega, by rw [he, List.append_assoc, sr2lnkrexm_getD_left _ h.1, h.2]⟩
  have gK := Sr2lnkrexG.sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (lift vK) (by omega)
  have gg := Sr2lnkrexG.sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW (lift vg) (by omega)
  have cW := Sr2lnkrexG.sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (n := Wn) hMW
    (by omega)
  have c3 := Sr2lnkrexG.sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (n := 3) hMW
    (by omega)
  have cG := Sr2lnkrexG.sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := e ++ [p / Wn / 3 / Kc])
    (n := G) hMW (by omega)
  have c0 := Sr2lnkrexG.sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (n := 0) hMW
    (by omega)
  have c1 := Sr2lnkrexG.sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (n := 1) hMW
    (by omega)
  have h1 : p / Wn ≤ p := Nat.div_le_self _ _
  have h2 : p / Wn / 3 ≤ p / Wn := Nat.div_le_self _ _
  have h3 : p / Wn / 3 / Kc ≤ p / Wn / 3 := Nat.div_le_self _ _
  have d1 := Sr2lnkrexG.div gp cW hWn (hWn' _ (by omega))
  have d2 := Sr2lnkrexG.div d1 c3 (by norm_num) (hWn' _ (by omega))
  have d3 := Sr2lnkrexG.div d2 gK hK (hWn' _ (by omega))
  have gm := Sr2lnkrexG.md hel d3 cG hG (hWn' _ (by omega))
  have := Sr2lnkrexG.eq gm gg (fun _ => c1) (fun _ => c0)
  refine this.mono ?_
  have s1 := Sr2lnkrexG.sr2lnkrexr_divs p Wn
  have s2 := Sr2lnkrexG.sr2lnkrexr_divs (p / Wn) 3
  have s3 := Sr2lnkrexG.sr2lnkrexr_divs (p / Wn / 3) Kc
  have s4 := Sr2lnkrexG.sr2lnkrexr_divs (p / Wn / 3 / Kc) G
  unfold sr2lnkrtEdRv2GeT
  simp only [max_self]
  omega

theorem sr2lnkrtEdRv2_sg {eP eQ : ℕ → ℕ → Sr2lnkrexE} {P Q : ℕ → Bool} {tP tQ : ℕ}
    {Wn G lK lg Kc g M : ℕ} (hMW : (M : ℤ) ≤ W) (hW1 : (1 : ℤ) ≤ W)
    (hP : Sr2lnkrtTuNxB W S PB D ν eP env m (fun p => if P p then 1 else 0) tP)
    (hQ : Sr2lnkrtTuNxB W S PB D ν eQ env m (fun p => if Q p then 1 else 0) tQ)
    (vK : lK < env.length ∧ env.getD lK 0 = Kc) (vg : lg < env.length ∧ env.getD lg 0 = g)
    (hWn : 1 ≤ Wn) (hK : 1 ≤ Kc) (hG : 1 ≤ G) (hM : m + Wn + Kc + G + g + 8 ≤ M) :
    Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtEdRv2Sg eP eQ Wn G lK lg) env m
      (fun p => if (P p && !Q p && decide (p / Wn / 3 / Kc % G = g)) then 1 else 0)
      (tP + tQ + 60 + sr2lnkrtEdRv2GeT m + 20) := by
  intro xs p hp
  have a := sr2lnkrtEdRv2_df hW1 hP hQ xs p hp
  have b := sr2lnkrtEdRv2_ge (S := S) (PB := PB) (D := D) (ν := ν) (m := m) hMW vK vg hWn hK hG
    hM xs p hp
  have hv : (if (P p && !Q p) then 1 else 0) * (if p / Wn / 3 / Kc % G = g then 1 else 0) =
      (if (P p && !Q p && decide (p / Wn / 3 / Kc % G = g)) then 1 else 0 : ℕ) := by
    by_cases h : p / Wn / 3 / Kc % G = g <;> cases P p <;> cases Q p <;> simp [h]
  have hle : (if (P p && !Q p) then 1 else 0) * (if p / Wn / 3 / Kc % G = g then 1 else 0)
      ≤ (1 : ℕ) := by rw [hv]; exact sr2lnkrtTuNx_ite01 _
  have := Sr2lnkrexG.mul a b (le_trans (by exact_mod_cast hle) hW1)
  rw [hv] at this
  exact this

end Sr2lnkrtTuNxB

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
# Nested kind RAM, edge writer: the flag, the tuple head and the key (`ModSr2LayNestedKindRamEdXK`)

Prefix `sr2lnkrtEdX`.  All inputs are levels.
* `sr2lnkrtEdXFl ll' ll lR lnR lA lnP`: `[λ' ≠ λ ∧ R < numR ∧ A < nPv]`
  (**`Sr2lnkrexG.sr2lnkrtEdX_fl`**); **`sr2lnkrtEdX_fl_eq`**: it is
  `[(sr2lnkrtEdEnRf Γ t fp lam π v j x).isSome]` when `λ' = lam x`, `λ = tag (π j)`, `tag λ' = λ'`
  and `(R, A) = sr2lnkrtEdRv Γ t fp v (π j) λ'`.
* `sr2lnkrtEdXBb lκ' lκ`: `b = [κ' ≠ κ]`; `sr2lnkrtEdXKs ll' lκ' lκ`: `κ = b ? κ' : λ'`
  (**`_bb`**, **`_ks`**; bridges **`sr2lnkrtEdX_bb_eq`**, **`sr2lnkrtEdX_ks_eq`** to `sr2lnktB`,
  `sr2lnktK` at `Y = sr2lnktYOf Z t fp`).
* `sr2lnkrtEdXKy lb lB ll lk lz`: `((b B + λ) B + κ) B + z` (**`_ky`**; **`sr2lnkrtEdX_ky_eq`** to
  `sr2lnkrtEdKey`).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- The receiver flag. -/
def sr2lnkrtEdXFl (ll' ll lR lnR lA lnP : ℕ) : Sr2lnkrexE :=
  .eq (v ll') (v ll) (c 0) (.lt (v lR) (v lnR) (.lt (v lA) (v lnP) (c 1) (c 0)) (c 0))

/-- The flag value. -/
def sr2lnkrtEdXFlv (l' l R nR A nP : ℕ) : ℕ :=
  if l' = l then 0 else if R < nR then (if A < nP then 1 else 0) else 0

/-- The population flag `b = [κ' ≠ κ]`. -/
def sr2lnkrtEdXBb (lκ' lκ : ℕ) : Sr2lnkrexE := .eq (v lκ') (v lκ) (c 0) (c 1)

/-- The tuple class `κ = b ? κ' : λ'`. -/
def sr2lnkrtEdXKs (ll' lκ' lκ : ℕ) : Sr2lnkrexE := .eq (v lκ') (v lκ) (v ll') (v lκ')

/-- The key `((b B + λ) B + κ) B + z`. -/
def sr2lnkrtEdXKy (lb lB ll lk lz : ℕ) : Sr2lnkrexE :=
  add (mul (add (mul (add (mul (v lb) (v lB)) (v ll)) (v lB)) (v lk)) (v lB)) (v lz)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

/-- **The flag.** -/
theorem sr2lnkrtEdX_fl {M : ℕ} (hMW : (M : ℤ) ≤ W) {ll' ll lR lnR lA lnP l' l R nR A nP : ℕ}
    (v1 : ll' < env.length ∧ env.getD ll' 0 = l') (v2 : ll < env.length ∧ env.getD ll 0 = l)
    (v3 : lR < env.length ∧ env.getD lR 0 = R) (v4 : lnR < env.length ∧ env.getD lnR 0 = nR)
    (v5 : lA < env.length ∧ env.getD lA 0 = A) (v6 : lnP < env.length ∧ env.getD lnP 0 = nP)
    (hM : l' + l + R + nR + A + nP + 1 ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdXFl ll' ll lR lnR lA lnP) env
      (sr2lnkrtEdXFlv l' l R nR A nP) 200 := by
  have g1 := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW v1 (by omega)
  have g2 := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW v2 (by omega)
  have g3 := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW v3 (by omega)
  have g4 := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW v4 (by omega)
  have g5 := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW v5 (by omega)
  have g6 := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW v6 (by omega)
  have c0 := sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := 0) hMW (by omega)
  have c1 := sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := 1) hMW (by omega)
  have h := Sr2lnkrexG.eq g1 g2 (fun _ => c0) (fun _ => Sr2lnkrexG.lt g3 g4
    (fun _ => Sr2lnkrexG.lt g5 g6 (fun _ => c1) (fun _ => c0)) (fun _ => c0))
  exact ⟨h.1, h.2.1, h.2.2.trans (by simp only [max_self]; omega)⟩

/-- **`b`.** -/
theorem sr2lnkrtEdX_bb {M : ℕ} (hMW : (M : ℤ) ≤ W) {lκ' lκ κ' κ : ℕ}
    (v1 : lκ' < env.length ∧ env.getD lκ' 0 = κ') (v2 : lκ < env.length ∧ env.getD lκ 0 = κ)
    (hM : κ' + κ + 1 ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdXBb lκ' lκ) env (if κ' = κ then 0 else 1) 100 := by
  have g1 := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW v1 (by omega)
  have g2 := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW v2 (by omega)
  have c0 := sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := 0) hMW (by omega)
  have c1 := sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := 1) hMW (by omega)
  exact (Sr2lnkrexG.eq g1 g2 (fun _ => c0) (fun _ => c1)).mono (by simp only [max_self]; omega)

/-- **`κ`.** -/
theorem sr2lnkrtEdX_ks {M : ℕ} (hMW : (M : ℤ) ≤ W) {ll' lκ' lκ l' κ' κ : ℕ}
    (v0 : ll' < env.length ∧ env.getD ll' 0 = l')
    (v1 : lκ' < env.length ∧ env.getD lκ' 0 = κ') (v2 : lκ < env.length ∧ env.getD lκ 0 = κ)
    (hM : l' + κ' + κ ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdXKs ll' lκ' lκ) env (if κ' = κ then l' else κ') 100 := by
  have g0 := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW v0 (by omega)
  have g1 := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW v1 (by omega)
  have g2 := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW v2 (by omega)
  exact (Sr2lnkrexG.eq g1 g2 (fun _ => g0) (fun _ => g1)).mono (by simp only [max_self]; omega)

/-- **The key.** -/
theorem sr2lnkrtEdX_ky {M : ℕ} (hMW : (M : ℤ) ≤ W) {lb lB ll lk lz b B l k z : ℕ}
    (v1 : lb < env.length ∧ env.getD lb 0 = b) (v2 : lB < env.length ∧ env.getD lB 0 = B)
    (v3 : ll < env.length ∧ env.getD ll 0 = l) (v4 : lk < env.length ∧ env.getD lk 0 = k)
    (v5 : lz < env.length ∧ env.getD lz 0 = z) (hB : 1 ≤ B)
    (hM : ((b * B + l) * B + k) * B + z + B ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdXKy lb lB ll lk lz) env (((b * B + l) * B + k) * B + z) 300 := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have e1 : b * B + l ≤ (b * B + l) * B := Nat.le_mul_of_pos_right _ hB
  have e2 : (b * B + l) * B + k ≤ ((b * B + l) * B + k) * B := Nat.le_mul_of_pos_right _ hB
  have e0 : b ≤ b * B := Nat.le_mul_of_pos_right _ hB
  have hBM : B ≤ M := by omega
  have gb := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW v1 (by omega)
  have gB := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW v2 hBM
  have gl := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW v3 (by omega)
  have gk := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW v4 (by omega)
  have gz := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW v5 (by omega)
  have a1 := add (mul gb gB (hWn (b * B) (by omega))) gl (hWn (b * B + l) (by omega))
  have a2 := add (mul a1 gB (hWn _ (by omega))) gk (hWn ((b * B + l) * B + k) (by omega))
  exact (add (mul a2 gB (hWn _ (by omega))) gz (hWn _ (by omega))).mono (by omega)

end Sr2lnkrexG

/-! ## Bridges -/

theorem sr2lnkrtEdX_ky_eq (B : ℕ) (e : Bool × ℕ × ℕ × ℕ) :
    sr2lnkrtEdKey B e = (((if e.1 then 1 else 0) * B + e.2.1) * B + e.2.2.1) * B + e.2.2.2 := rfl

section Br

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))

theorem sr2lnkrtEdX_bb_eq (l l' : ℕ) :
    (if Z.famIx t l' = Z.famIx t l then 0 else 1) =
      if sr2lnktB Γ (sr2lnktYOf Z t fp) l l' then 1 else 0 := by
  unfold sr2lnktB; simp only [sr2lnktYOf]; split_ifs <;> simp_all

theorem sr2lnkrtEdX_ks_eq (l l' : ℕ) :
    (if Z.famIx t l' = Z.famIx t l then l' else Z.famIx t l') =
      sr2lnktK Γ (sr2lnktYOf Z t fp) l l' := by
  unfold sr2lnktK sr2lnktB; simp only [sr2lnktYOf]; split_ifs <;> simp_all

/-- **The flag is the receiver step.** -/
theorem sr2lnkrtEdX_fl_eq {numR numJ nPv : ℕ} (lam : ℕ → ℕ) (π : Fin numJ → Fin nPv)
    {v j x : ℕ} (hv : v < numR) (hj : j < numJ) (htag : Γ.tag t (lam x) = lam x) :
    sr2lnkrtEdXFlv (lam x) (Γ.tag t (π ⟨j, hj⟩).val)
        (sr2lnkrtEdRv Γ t fp v (π ⟨j, hj⟩).val (lam x)).1 numR
        (sr2lnkrtEdRv Γ t fp v (π ⟨j, hj⟩).val (lam x)).2 nPv =
      if (sr2lnkrtEdEnRf Γ t fp (numR := numR) lam π v j x).isSome then 1 else 0 := by
  unfold sr2lnkrtEdEnRf sr2lnkrtEdAt sr2lnkrtEdXFlv
  rw [dif_pos ⟨hv, hj⟩]
  by_cases h1 : lam x = Γ.tag t (π ⟨j, hj⟩).val
  · rw [if_pos h1, dif_neg (fun h => h.2.1 h1)]; rfl
  · rw [if_neg h1]
    by_cases h2 : (sr2lnkrtEdRv Γ t fp v (π ⟨j, hj⟩).val (lam x)).1 < numR
    · by_cases h3 : (sr2lnkrtEdRv Γ t fp v (π ⟨j, hj⟩).val (lam x)).2 < nPv
      · rw [if_pos h2, if_pos h3, dif_pos ⟨htag, h1, h2, h3⟩]; rfl
      · rw [if_pos h2, if_neg h3, dif_neg (fun h => h3 h.2.2.2)]; rfl
    · rw [if_neg h2, dif_neg (fun h => h2 h.2.2.1)]; rfl

end Br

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
# Nested kind RAM, edge writer: the receiver prelude (`ModSr2LayNestedKindRamEdRv2P`)

Prefix `sr2lnkrtEdRv2`. The receiver expressions (flag and record words) are called with
`[r, x, cnt, v, j, C, PB]`. After the staging prefix `sr2lnkrtEdSgPre` (levels `7 … 13` =
`P, t, Kc, FR, nT, nF, nB`) the prelude `sr2lnkrtEdRv2Pre` pushes (levels `14 … 24`)
`DW = ν(C+14)`, `DL = ν(C+15)`, `λ' = ν(TT + 2x)`, `κ' = ν(TT + 2x + 1)` (`TT = ν(C+16)`),
`λ = ν(DL+1)`, `κ = ν(DL+3)`, `b = [κ' ≠ κ]`, `PV = ν(DL+6)`, `vov = ν(DL+4)`, `PA = ν(DL+7)`,
`aov = ν(DL+5)` and runs the body (**`Sr2lnkrexG.sr2lnkrtEdRv2_pre`**).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- The tag table read `ν (TT + 2x + k)` (`TT` = context cell `16`, `x` at level `1`). -/
def sr2lnkrtEdRv2TtE (k : ℕ) : Sr2lnkrexE :=
  .ld (.add (.add (sr2lnkrtEdSgRd 5 16) (.mul (.c 2) (.v 1))) (.c k))

/-- The donor scalar read `ν (DL + k)` (`DL` = context cell `15`). -/
def sr2lnkrtEdRv2DlE (k : ℕ) : Sr2lnkrexE :=
  .ld (.add (sr2lnkrtEdSgRd 5 15) (.c k))

/-- **The receiver prelude** (levels `14 … 24`), then `b`. Level `15` holds the donor tag index
`dl 2`. -/
def sr2lnkrtEdRv2Pre (mo : ℕ) (b : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lnkrtEdSgPre mo
    (lett (sr2lnkrtEdSgRd 5 14) (lett (sr2lnkrtEdRv2DlE 2)
    (lett (sr2lnkrtEdRv2TtE 0) (lett (sr2lnkrtEdRv2TtE 1)
    (lett (sr2lnkrtEdRv2DlE 1) (lett (sr2lnkrtEdRv2DlE 3)
    (lett (sr2lnkrtEdXBb 17 19)
    (lett (sr2lnkrtEdRv2DlE 6) (lett (sr2lnkrtEdRv2DlE 4)
    (lett (sr2lnkrtEdRv2DlE 7) (lett (sr2lnkrtEdRv2DlE 5) b)))))))))))

/-- The prelude values (levels `14 … 24`; level `15` is the donor tag index `dl 2`). -/
def sr2lnkrtEdRv2PL (DW _DL l' k' : ℕ) (dl : ℕ → ℕ) : List ℕ :=
  [DW, dl 2, l', k', dl 1, dl 3, if k' = dl 3 then 0 else 1, dl 6, dl 4, dl 7, dl 5]

/-- **The facts the prelude reads.** -/
structure Sr2lnkrtEdRv2PH (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ) (C x DW DL TT l' k' : ℕ)
    (dl : ℕ → ℕ) (M : ℕ) : Prop where
  SW : (S : ℤ) ≤ W
  MW : (M : ℤ) ≤ W
  SM : S ≤ M
  C14 : ν (C + 14) = DW
  C15 : ν (C + 15) = DL
  C16 : ν (C + 16) = TT
  CS : C + 18 < S
  Cout : ∀ k < 19, C + k < PB ∨ PB + D ≤ C + k
  T0 : ν (TT + 2 * x + 0) = l'
  T1 : ν (TT + 2 * x + 1) = k'
  TS : TT + 2 * x + 1 < S
  Tout : ∀ k < 2, TT + 2 * x + k < PB ∨ PB + D ≤ TT + 2 * x + k
  hdl : ∀ i < 8, ν (DL + i) = dl i
  DLS : DL + 8 ≤ S
  DLout : ∀ i < 8, DL + i < PB ∨ PB + D ≤ DL + i
  lM : l' ≤ M
  kM : k' + dl 3 + 1 ≤ M
  dlM : ∀ i < 8, dl i ≤ M
  DWM : DW ≤ M

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- The tag table read. -/
theorem sr2lnkrtEdRv2_tt {env : List ℕ} {C x TT y k : ℕ} (hl : 5 < env.length)
    (h1 : env.getD 1 0 = x) (h5 : env.getD 5 0 = C) (hC : ν (C + 16) = TT) (hCS : C + 16 < S)
    (hCo : C + 16 < PB ∨ PB + D ≤ C + 16) (hT : TT + 2 * x + k < S)
    (hTo : TT + 2 * x + k < PB ∨ PB + D ≤ TT + 2 * x + k) (hy : ν (TT + 2 * x + k) = y)
    (hyW : (y : ℤ) ≤ W) (hSW : (S : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdRv2TtE k) env y 200 := by
  have hW : ∀ n : ℕ, n ≤ S → (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hSW
  have g16 := sr2lnkrtEdRx_cx (W := W) (D := D) (ν := ν) (k := 16) hl h5 hCS hCo hC
    (hW _ (by omega)) hSW
  have gx := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 1) (by omega) h1
    (hW x (by omega))
  have g2 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := 2)
    (hW 2 (by omega))
  have gk := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := k)
    (hW k (by omega))
  have ga := add (add g16 (mul g2 gx (hW _ (by omega))) (hW _ (by omega))) gk (hW _ (by omega))
  exact (ldv ga hT hTo hy hyW).mono (by omega)

set_option maxHeartbeats 8000000 in
/-- **The receiver prelude.** -/
theorem sr2lnkrtEdRv2_pre {mo C P t Kc FR nT nF nB M x DW DL TT l' k' : ℕ} {dl : ℕ → ℕ}
    (H0 : Sr2lnkrtEdSgPH W S PB D ν mo C P t Kc FR nT nF nB M)
    (H : Sr2lnkrtEdRv2PH W S PB D ν C x DW DL TT l' k' dl M) {env : List ℕ}
    (hl : env.length = 7) (h1 : env.getD 1 0 = x) (h5 : env.getD 5 0 = C) {b : Sr2lnkrexE}
    {y tb : ℕ}
    (hb : Sr2lnkrexG W S PB D ν b
      (env ++ ([P, t, Kc, FR, nT, nF, nB] ++ sr2lnkrtEdRv2PL DW DL l' k' dl)) y tb) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdRv2Pre mo b) env y (tb + 2400) := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) H.MW
  have hSM := H.SM
  have hCS := H.CS
  have hDLS := H.DLS
  have hTS := H.TS
  have hkM := H.kM
  -- environments `env ++ xs` with the prefix values at levels `7, 8, …`
  have gd : ∀ (xs : List ℕ) (k : ℕ), (env ++ xs).getD (7 + k) 0 = xs.getD k 0 :=
    fun xs k => by rw [← hl]; exact sr2lnkrexm_getD_app _ _ _
  have gl : ∀ (xs : List ℕ) {k : ℕ}, k < 7 → (env ++ xs).getD k 0 = env.getD k 0 :=
    fun xs k hk => sr2lnkrexm_getD_left _ (by omega)
  have ln : ∀ xs : List ℕ, (env ++ xs).length = 7 + xs.length := fun xs => by simp [hl]
  set L7 : List ℕ := [P, t, Kc, FR, nT, nF, nB] with hL7
  -- `DW`, `DL` (context reads at level 5)
  have rC : ∀ (xs : List ℕ) (k y : ℕ), k < 19 → ν (C + k) = y → y ≤ M →
      Sr2lnkrexG W S PB D ν (sr2lnkrtEdSgRd 5 k) (env ++ xs) y 60 := fun xs k y hk hy hyM =>
    sr2lnkrtEdRx_cx (W := W) (D := D) (ν := ν) (by rw [ln]; omega) (by rw [gl xs (by omega), h5])
      (by omega) (H.Cout k hk) hy (hWn y hyM) H.SW
  -- reads `ν (DL + i)`, `DL = ν (C + 15)`
  have rD : ∀ (xs : List ℕ) (i : ℕ), i < 8 →
      Sr2lnkrexG W S PB D ν (sr2lnkrtEdRv2DlE i) (env ++ xs) (dl i) 110 :=
    fun xs i hi => by
      have g15 := rC xs 15 DL (by omega) H.C15 (by omega)
      have ci := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ xs) (n := i)
        (hWn i (by have := H.dlM i hi; omega))
      have ga := add g15 ci (hWn _ (by omega))
      exact (ldv ga (by have := H.DLS; omega) (H.DLout i hi) (H.hdl i hi)
        (hWn _ (H.dlM i hi))).mono (by omega)
  have hb' := hb
  simp only [sr2lnkrtEdRv2PL, List.cons_append, List.nil_append] at hb'
  -- assemble from the inside out
  have s11 := lett (rD (L7 ++ [DW, dl 2, l', k', dl 1, dl 3, if k' = dl 3 then 0 else 1, dl 6,
      dl 4, dl 7]) 5 (by omega))
    (b := b) (y := y) (tb := tb) (by simpa [hL7] using hb')
  have s10 := lett (rD (L7 ++ [DW, dl 2, l', k', dl 1, dl 3, if k' = dl 3 then 0 else 1, dl 6,
      dl 4]) 7 (by omega)) (by simpa [hL7] using s11)
  have s9 := lett (rD (L7 ++ [DW, dl 2, l', k', dl 1, dl 3, if k' = dl 3 then 0 else 1, dl 6])
      4 (by omega)) (by simpa [hL7] using s10)
  have s8 := lett (rD (L7 ++ [DW, dl 2, l', k', dl 1, dl 3, if k' = dl 3 then 0 else 1])
      6 (by omega)) (by simpa [hL7] using s9)
  -- `b = [κ' ≠ κ]`
  have gb : Sr2lnkrexG W S PB D ν (sr2lnkrtEdXBb 17 19) (env ++ (L7 ++ [DW, dl 2, l', k', dl 1, dl 3]))
      (if k' = dl 3 then 0 else 1) 100 :=
    sr2lnkrtEdX_bb H.MW ⟨by rw [ln]; simp [hL7], by rw [show 17 = 7 + 10 from rfl, gd]; rfl⟩
      ⟨by rw [ln]; simp [hL7], by rw [show 19 = 7 + 12 from rfl, gd]; rfl⟩ hkM
  have s7 := lett gb (by simpa [hL7] using s8)
  have s6 := lett (rD (L7 ++ [DW, dl 2, l', k', dl 1]) 3 (by omega))
    (by simpa [hL7] using s7)
  have s5 := lett (rD (L7 ++ [DW, dl 2, l', k']) 1 (by omega))
    (by simpa [hL7] using s6)
  -- `λ'`, `κ'`
  have rT : ∀ (xs : List ℕ) (k y : ℕ), k < 2 → ν (TT + 2 * x + k) = y → y ≤ M →
      Sr2lnkrexG W S PB D ν (sr2lnkrtEdRv2TtE k) (env ++ xs) y 200 := fun xs k y hk hy hyM =>
    sr2lnkrtEdRv2_tt (by rw [ln]; omega) (by rw [gl xs (by omega), h1])
      (by rw [gl xs (by omega), h5]) H.C16 (by omega) (H.Cout 16 (by omega)) (by omega)
      (H.Tout k hk) hy (hWn y hyM) H.SW
  have s4 := lett (rT (L7 ++ [DW, dl 2, l']) 1 k' (by omega) H.T1 (by omega))
    (by simpa [hL7] using s5)
  have s3 := lett (rT (L7 ++ [DW, dl 2]) 0 l' (by omega) H.T0 H.lM) (by simpa [hL7] using s4)
  have hDWM : DW ≤ M := H.DWM
  have s2 := lett (rD (L7 ++ [DW]) 2 (by omega)) (by simpa [hL7] using s3)
  have s1 := lett (rC L7 14 DW (by omega) H.C14 hDWM) (by simpa [hL7] using s2)
  rw [hL7] at s1
  exact (sr2lnkrtEdSg_pre H0 hl h5 s1).mono (by omega)

end Sr2lnkrexG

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
# Nested kind RAM, edge writer: the receiver's key, pop and sig words (`ModSr2LayNestedKindRamEdRv2K`)

Prefix `sr2lnkrtEdRv2`. Generic: judged at an environment `e` of length `25` (the prelude
environment of ModSr2LayNestedKindRamEdRv2P: `2 cnt, 3 v, 4 j, 5 C, 9 Kc, 13 nB, 16 λ',
17 κ', 18 λ, 19 κ, 20 b`), with position builders (`Sr2lnkrtTuNxB`) for the tuple bit set
`ZS` (`eZ`), the donor bits (`eF`), and the sets `P` (`eP`), `Q` (`eQ`), over `m = 3 nB Wn`
positions.
* `sr2lnkrtEdRv2KyE`: `κ = [κ' = κ] ? λ' : κ'`, `B = ν(C+13)`, `m`, `z = pack(ZS, f)`, key
  `((b B + λ) B + κ) B + z` (**`Sr2lnkrexG.sr2lnkrtEdRv2_ky`**);
* `sr2lnkrtEdRv2PpE`: `pop = b ? ν(C+18) : 0` (**`.sr2lnkrtEdRv2_pp`**);
* `sr2lnkrtEdRv2SgE`: `sig[r − 9] = |{p < m : P p ∧ ¬Q p ∧ nktG p = r − 9}|`
  (**`.sr2lnkrtEdRv2_sgw`**).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The position count `3 nB Wn` (`nB` at level `13`). -/
def sr2lnkrtEdRv2Np (Wn : ℕ) : Sr2lnkrexE := mul (mul (c 3) (v 13)) (c Wn)

/-- **The key word** (levels `25 κ, 26 B, 27 m, 28 z`). -/
def sr2lnkrtEdRv2KyE (Wn : ℕ) (eZ eF : ℕ → ℕ → Sr2lnkrexE) : Sr2lnkrexE :=
  lett (sr2lnkrtEdXKs 16 17 19) (lett (sr2lnkrtEdSgRd 5 13) (lett (sr2lnkrtEdRv2Np Wn)
    (lett (sr2lnkrtTuNxPk 28 27 eZ eF) (sr2lnkrtEdXKy 20 26 18 25 28))))

/-- **The pop word.** -/
def sr2lnkrtEdRv2PpE : Sr2lnkrexE := .eq (v 20) (c 0) (c 0) (sr2lnkrtEdSgRd 5 18)

/-- **The sig word** (levels `25 g = r − 9, 26 m`). -/
def sr2lnkrtEdRv2SgE (Wn G : ℕ) (eP eQ : ℕ → ℕ → Sr2lnkrexE) : Sr2lnkrexE :=
  lett (sub (v 0) (c 9)) (lett (sr2lnkrtEdRv2Np Wn)
    (sr2lnkrtTuNxCt 27 26 (sr2lnkrtEdRv2Sg eP eQ Wn G 9 25)))

/-- The key value. -/
def sr2lnkrtEdRv2KyV (bb B l l' k' k z : ℕ) : ℕ :=
  ((bb * B + l) * B + (if k' = k then l' else k')) * B + z

/-- The time of the key word. -/
def sr2lnkrtEdRv2KyT (m tZ tF : ℕ) : ℕ := sr2lnkrtTuNxPkT m tZ tF + 1000

/-- The time of the sig word. -/
def sr2lnkrtEdRv2SgT (m tP tQ : ℕ) : ℕ :=
  sr2lnkrtTuNxCtT m (tP + tQ + 60 + sr2lnkrtEdRv2GeT m + 20) + 300

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}


theorem sr2lnkrtEdRv2_np {e : List ℕ} {M Wn nB : ℕ} (hMW : (M : ℤ) ≤ W)
    (v13 : 13 < e.length ∧ e.getD 13 0 = nB) (hM : 3 + 3 * nB + Wn + 3 * nB * Wn ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdRv2Np Wn) e (3 * nB * Wn) 100 := by
  have hWn' : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have g3 := sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (n := 3) hMW
    (by omega)
  have gW := sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (n := Wn) hMW
    (by omega)
  have gn := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW v13 (by omega)
  exact (mul (mul g3 gn (hWn' _ (by omega))) gW (hWn' _ (by omega))).mono (by omega)

set_option maxHeartbeats 8000000 in
/-- **The key word.** -/
theorem sr2lnkrtEdRv2_ky {e : List ℕ} {M Wn C nB l' k' l k bb B tZ tF : ℕ}
    {eZ eF : ℕ → ℕ → Sr2lnkrexE} {Zs f : ℕ → Bool}
    (hMW : (M : ℤ) ≤ W) (hSW : (S : ℤ) ≤ W) (hl : e.length = 25)
    (v5 : e.getD 5 0 = C) (v13 : e.getD 13 0 = nB) (v16 : e.getD 16 0 = l')
    (v17 : e.getD 17 0 = k') (v18 : e.getD 18 0 = l) (v19 : e.getD 19 0 = k)
    (v20 : e.getD 20 0 = bb)
    (hBv : ν (C + 13) = B) (hCS : C + 13 < S) (hCo : C + 13 < PB ∨ PB + D ≤ C + 13)
    (hZ : Sr2lnkrtTuNxB W S PB D ν eZ e (3 * nB * Wn) (fun p => if Zs p then 1 else 0) tZ)
    (hF : Sr2lnkrtTuNxB W S PB D ν eF e (3 * nB * Wn) (fun p => if f p then 1 else 0) tF)
    (hB1 : 1 ≤ B)
    (hM : sr2lnkrtEdRv2KyV bb B l l' k' k
        (sr2lvgPack ((range (3 * nB * Wn)).filter fun p => Zs p) f) + B + l' + k' + k +
      3 * nB + Wn + 3 * nB * Wn +
      2 * sr2lvgPack ((range (3 * nB * Wn)).filter fun p => Zs p) f + 4 ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdRv2KyE Wn eZ eF) e
      (sr2lnkrtEdRv2KyV bb B l l' k' k
        (sr2lvgPack ((range (3 * nB * Wn)).filter fun p => Zs p) f))
      (sr2lnkrtEdRv2KyT (3 * nB * Wn) tZ tF) := by
  have hWn' : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  set m := 3 * nB * Wn with hm
  set z := sr2lvgPack ((range m).filter fun p => Zs p) f with hz
  set kk := if k' = k then l' else k' with hkk
  have hkkM : kk ≤ l' + k' := by rw [hkk]; split_ifs <;> omega
  have L : ∀ (xs : List ℕ) {i y : ℕ}, i < 25 → e.getD i 0 = y →
      i < (e ++ xs).length ∧ (e ++ xs).getD i 0 = y := fun xs i y hi hy =>
    sr2lnkrtEdX_gl xs (by omega) hy
  have R : ∀ (xs : List ℕ) (i : ℕ) {y : ℕ}, i < xs.length → xs.getD i 0 = y →
      25 + i < (e ++ xs).length ∧ (e ++ xs).getD (25 + i) 0 = y := fun xs i y hi hy =>
    ⟨by simp [hl]; omega, by rw [← hl, sr2lnkrexm_getD_app, hy]⟩
  have L0 : ∀ {i y : ℕ}, i < 25 → e.getD i 0 = y → i < e.length ∧ e.getD i 0 = y :=
    fun hi hy => ⟨by omega, hy⟩
  -- the key
  have hky : ((bb * B + l) * B + kk) * B + z + B ≤ M := by
    have := hM; unfold sr2lnkrtEdRv2KyV at this; rw [← hkk] at this; omega
  have gk := sr2lnkrtEdX_ky (S := S) (PB := PB) (D := D) (ν := ν) (env := e ++ [kk, B, m, z])
    (lb := 20) (lB := 26) (ll := 18) (lk := 25) (lz := 28) hMW (L _ (by omega) v20)
    (R _ 1 (by simp) rfl) (L _ (by omega) v18) (R _ 0 (by simp) rfl) (R _ 3 (by simp) rfl) hB1
    hky
  -- `z`
  have hZ' := (hZ.sr2lnkrtTuNx_app [kk, B, m]).two (ℓ := 28) (by simp [hl])
  have hF' := (hF.sr2lnkrtTuNx_app [kk, B, m]).two (ℓ := 28) (by simp [hl])
  have gz := sr2lnkrtTuNx_pk (S := S) (PB := PB) (D := D) (ν := ν) (env := e ++ [kk, B, m])
    (ℓ := 28) (lm := 27) (m := m) Zs f (by simp [hl]) (by omega) (R _ 2 (by simp) rfl).2
    (by have := hWn' (m + 1) (by omega); push_cast at this; exact this)
    (fun p hp x y => hZ' p hp x y) (fun p hp _ x y => hF' p hp x y)
    (by have := hWn' (2 * z + 2) (by omega); push_cast at this; exact this)
  have s4 := lett gz (by simpa only [List.append_assoc, List.cons_append, List.nil_append]
    using gk)
  -- `m`
  have gm := sr2lnkrtEdRv2_np (S := S) (PB := PB) (D := D) (ν := ν) (Wn := Wn) hMW
    (L [kk, B] (by omega) v13) (by omega)
  have s3 := lett gm (by simpa only [List.append_assoc, List.cons_append, List.nil_append]
    using s4)
  -- `B`
  have gB := sr2lnkrtEdRx_cx (W := W) (D := D) (ν := ν) (env := e ++ [kk]) (k := 13)
    (L [kk] (by omega) v5).1 (L [kk] (by omega) v5).2 hCS hCo hBv (hWn' B (by omega)) hSW
  have s2 := lett gB (by simpa only [List.append_assoc, List.cons_append, List.nil_append]
    using s3)
  -- `κ`
  have gs := sr2lnkrtEdX_ks (S := S) (PB := PB) (D := D) (ν := ν) (env := e) hMW
    (L0 (i := 16) (by omega) v16) (L0 (i := 17) (by omega) v17) (L0 (i := 19) (by omega) v19)
    (by omega)
  rw [← hkk] at gs
  have s1 := lett gs s2
  refine s1.mono ?_
  unfold sr2lnkrtEdRv2KyT
  omega

/-- **The pop word.** -/
theorem sr2lnkrtEdRv2_pp {e : List ℕ} {M C bb pO : ℕ} (hMW : (M : ℤ) ≤ W) (hSW : (S : ℤ) ≤ W)
    (hl : 20 < e.length) (v5 : e.getD 5 0 = C) (v20 : e.getD 20 0 = bb) (hb : bb ≤ 1)
    (hpO : ν (C + 18) = pO) (hCS : C + 18 < S) (hCo : C + 18 < PB ∨ PB + D ≤ C + 18)
    (hM : pO + 1 ≤ M) :
    Sr2lnkrexG W S PB D ν sr2lnkrtEdRv2PpE e (if bb = 0 then 0 else pO) 200 := by
  have hWn' : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have gb := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW ⟨hl, v20⟩ (by omega)
  have c0 := sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (n := 0) hMW
    (by omega)
  have gp := sr2lnkrtEdRx_cx (W := W) (D := D) (ν := ν) (env := e) (k := 18) (by omega) v5 hCS
    hCo hpO (hWn' pO (by omega)) hSW
  exact (eq gb c0 (fun _ => c0) (fun _ => gp)).mono (by omega)

set_option maxHeartbeats 8000000 in
/-- **The sig word** (`r = 9 + g`). -/
theorem sr2lnkrtEdRv2_sgw {e : List ℕ} {M Wn G nB Kc r tP tQ : ℕ}
    {eP eQ : ℕ → ℕ → Sr2lnkrexE} {Pm Qm : ℕ → Bool}
    (hMW : (M : ℤ) ≤ W) (hW1 : (1 : ℤ) ≤ W) (hl : e.length = 25)
    (v0 : e.getD 0 0 = r) (v9 : e.getD 9 0 = Kc) (v13 : e.getD 13 0 = nB)
    (hP : Sr2lnkrtTuNxB W S PB D ν eP e (3 * nB * Wn) (fun p => if Pm p then 1 else 0) tP)
    (hQ : Sr2lnkrtTuNxB W S PB D ν eQ e (3 * nB * Wn) (fun p => if Qm p then 1 else 0) tQ)
    (hr : 9 ≤ r) (hWn : 1 ≤ Wn) (hK : 1 ≤ Kc) (hG : 1 ≤ G)
    (hM : r + 3 * nB + Wn + 3 * nB * Wn + Kc + G + 12 ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdRv2SgE Wn G eP eQ) e
      ((range (3 * nB * Wn)).filter fun p =>
        (Pm p && !Qm p && decide (p / Wn / 3 / Kc % G = r - 9))).card
      (sr2lnkrtEdRv2SgT (3 * nB * Wn) tP tQ) := by
  have hWn' : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  set m := 3 * nB * Wn with hm
  have L : ∀ (xs : List ℕ) {i y : ℕ}, i < 25 → e.getD i 0 = y →
      i < (e ++ xs).length ∧ (e ++ xs).getD i 0 = y := fun xs i y hi hy =>
    sr2lnkrtEdX_gl xs (by omega) hy
  have R : ∀ (xs : List ℕ) (i : ℕ) {y : ℕ}, i < xs.length → xs.getD i 0 = y →
      25 + i < (e ++ xs).length ∧ (e ++ xs).getD (25 + i) 0 = y := fun xs i y hi hy =>
    ⟨by simp [hl]; omega, by rw [← hl, sr2lnkrexm_getD_app, hy]⟩
  have L0 : ∀ {i y : ℕ}, i < 25 → e.getD i 0 = y → i < e.length ∧ e.getD i 0 = y :=
    fun hi hy => ⟨by omega, hy⟩
  have hS := Sr2lnkrtTuNxB.sr2lnkrtEdRv2_sg (Wn := Wn) (G := G) (lK := 9) (lg := 25) (M := M)
    hMW hW1 (hP.sr2lnkrtTuNx_app [r - 9, m]) (hQ.sr2lnkrtTuNx_app [r - 9, m])
    (L _ (by omega) v9) (R _ 0 (by simp) rfl) hWn hK hG (by simp only [List.getD_cons_zero]; omega)
  have gc := sr2lnkrtTuNx_ct (S := S) (PB := PB) (D := D) (ν := ν) (env := e ++ [r - 9, m])
    (ℓ := 27) (lm := 26) (m := m)
    (fun p => (Pm p && !Qm p && decide (p / Wn / 3 / Kc % G = r - 9))) (by simp [hl])
    (by omega) (R _ 1 (by simp) rfl).2
    (by have := hWn' (m + 1) (by omega); push_cast at this; exact this)
    (hS.two (by simp [hl]))
  have gm := sr2lnkrtEdRv2_np (S := S) (PB := PB) (D := D) (ν := ν) (Wn := Wn) hMW
    (L [r - 9] (by omega) v13) (by omega)
  have s2 := lett gm (by simpa only [List.append_assoc, List.cons_append, List.nil_append]
    using gc)
  have g0 := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW
    (L0 (i := 0) (by omega) v0) (show r ≤ M by omega)
  have c9 := sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (n := 9) hMW
    (by omega)
  have s1 := lett (sub g0 c9) s2
  refine s1.mono ?_
  unfold sr2lnkrtEdRv2SgT
  omega

end Sr2lnkrexG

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
# Nested kind RAM, edge writer: the row bridge (`ModSr2LayNestedKindRamEdXRb`)

Prefix `sr2lnkrtEdX`. Item E7 (row), pure half. On staged data `wd (bIx s g c) k = nktRd f s g c k`,
`dg = dig φ`, at the tag index `x = tagIx lam` and family index `κ = famIx lam`:
* `sr2lnkrtEdX_tagfld`: the `rT` field of `tagIx a` is `af a … q` (`q < 2`, real blocks);
* **`sr2lnkrtEdX_dF_eq`** / **`sr2lnkrtEdX_dO_eq`**: the staged decode values are `nktDecF` /
  `nktDecO`;
* **`sr2lnkrtEdX_R_eq`**: the value of `sr2lnkrtEdX_R` is `nktRow (Z.fp t φ) t lam f vo`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Fld

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ)

/-- The `rT` fields of a tag index are the tag fields. -/
theorem sr2lnkrtEdX_tagfld {t s g c q : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g)
    (hq : q < 2) (a : ℕ) :
    sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 Z.rT (Z.tagIx t a) s g c q = Γ.af t a s g c q := by
  have hr : ∀ g c q, 0 < Z.rT g c q := sr2lnklR_pos _ _
  unfold Sr2lnkdSplit.tagIx
  rw [sr2lnkl_enc_fld hr _ hs hg (lt_of_lt_of_le hc (Γ.ks_le g)) hq]
  have hb := Γ.af_lt hs hg hc (by omega : q < 5) a
  apply Nat.mod_eq_of_lt
  unfold Sr2lnkdSplit.rT
  rw [sr2lnklR_of_lt _ _ hc]
  rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
  · simpa [Sr2lnklGeo.wA] using hb
  · simpa [Sr2lnklGeo.wA] using hb

theorem sr2lnkrtEdX_bIx_g {s g c : ℕ} (hg : g < sr2lnklG ent) (hc : c < Γ.Kc) :
    Z.bIx s g c / Γ.Kc % sr2lnklG ent = g := by
  unfold Sr2lnkdSplit.bIx
  obtain ⟨h1, -⟩ := sr2lnkl_divmod (x := s * sr2lnklG ent + g) hc
  rw [h1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg]

end Fld

section Geo

variable {L : Sr2LaySpec} {nc : ℕ} {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc} {om : Sr2lnkxOm L nc}
  {η : ℚ} {N : ℕ} {es : List ℕ}

local notation "Γ" => sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om
local notation "Z" => sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om

/-- **The staged `DecF` is `nktDecF`.** -/
theorem sr2lnkrtEdX_dF_eq (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad) (lam : ℕ)
    (f : ℕ → Bool) {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ}
    (hwd : ∀ s < t, ∀ g < L.nb, ∀ c < (Γ).Kc, ∀ k < 3, wd ((Z).bIx s g c) k = (Γ).nktRd f s g c k)
    (hdg : ∀ i, dg i = Sr2lnkdSplit.dig φ i) {s g c : ℕ} (hs : s < t) (hg : g < L.nb)
    (hc : c < (Γ).Kc) :
    sr2lnkrtEdXdF (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) L.nb (Γ).Kc ((Z).nTag t) ((Z).nFam t)
        ((Z).nBlk t) ((Z).tagIx t lam) ((Z).famIx t lam) wd dg ((Z).bIx s g c) =
      (Γ).nktDecF ((Z).fp t φ) lam f s g c := by
  have hG := sr2lnks_G (L := L) (n := sr2lnkpN L nc) (nc := nc) (η := η) (N := N) (es := es)
  have e1 := sr2lnkrtEdX_bIx_g (Z) (s := s) (hG ▸ hg) hc
  rw [hG] at e1
  unfold sr2lnkrtEdXdF
  rw [e1, hdg, hdg, hwd s hs g hg c hc 0 (by norm_num), ← sr2lnkrtEdX_ιIx, ← sr2lnkrtEdX_φIx]
  exact sr2lnkrtEdX_decF_eq t φ hg lam f

/-- **The staged `DecO` is `nktDecO`** (real blocks). -/
theorem sr2lnkrtEdX_dO_eq (t : ℕ) (lam : ℕ) (f : ℕ → Bool) {wd : ℕ → ℕ → ℕ}
    (hwd : ∀ s < t, ∀ g < L.nb, ∀ c < (Γ).Kc, ∀ k < 3, wd ((Z).bIx s g c) k = (Γ).nktRd f s g c k)
    {s g c : ℕ} (hs : s < t) (hg : g < L.nb) (hc : c < (Γ).ks g) :
    sr2lnkrtEdXdO (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkretxBT (Z) t) L.nb (Γ).Kc
        ((Z).tagIx t lam) wd ((Z).bIx s g c) =
      (Γ).nktDecO t lam f s g c := by
  have hG := sr2lnks_G (L := L) (n := sr2lnkpN L nc) (nc := nc) (η := η) (N := N) (es := es)
  have hcK := lt_of_lt_of_le hc ((Γ).ks_le g)
  have e1 := sr2lnkrtEdX_bIx_g (Z) (s := s) (hG ▸ hg) hcK
  rw [hG] at e1
  unfold sr2lnkrtEdXdO
  rw [e1, sr2lnkrtEdX_digT, sr2lnkrtEdX_tagfld (Z) hs (hG ▸ hg) hc (by norm_num),
    hwd s hs g hg c hcK 1 (by norm_num)]
  exact sr2lnkrtEdX_decO_eq t hs hg hc lam f

/-- **The receiver row.** -/
theorem sr2lnkrtEdX_R_eq (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad)
    {FV FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} (hΛ : Λ.G = L.nb)
    (hks : ∀ g < Λ.G, ks g = (Γ).ks g) (hFV : FV.nk = 2)
    (hwV : ∀ g < Λ.G, ∀ q < 2, FV.w g q = (Γ).wV g q)
    (hbsT : FT.bs Λ t (Γ).Kc ks = sr2lnkretxBT (Z) t) (lam : ℕ) (f : ℕ → Bool)
    {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ}
    (hwd : ∀ s < t, ∀ g < L.nb, ∀ c < (Γ).Kc, ∀ k < 3, wd ((Z).bIx s g c) k = (Γ).nktRd f s g c k)
    (hdg : ∀ i, dg i = Sr2lnkdSplit.dig φ i) (vo : ℕ) :
    sr2itEncS (FV.bs Λ t (Γ).Kc ks) (fun i => sr2lnkrtEdXRV (sr2lnkrfTab L nc om)
        (sr2lnkrfMeta L nc) (FT.bs Λ t (Γ).Kc ks) Λ.G (Γ).Kc ((Z).nTag t) ((Z).nFam t)
        ((Z).nBlk t) ((Z).tagIx t lam) ((Z).famIx t lam) wd dg i %
          (FV.bs Λ t (Γ).Kc ks).getD i 1) + (Γ).PV t * vo =
      (Γ).nktRow ((Z).fp t φ) t lam f vo := by
  have hG := sr2lnks_G (L := L) (n := sr2lnkpN L nc) (nc := nc) (η := η) (N := N) (es := es)
  have ebs : FV.bs Λ t (Γ).Kc ks = sr2lnklBs t (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
      (Γ).Kc 2 (Γ).rV := by
    rw [sr2lnkretx_fam_bs hks (fun g hg q hq => hwV g hg q (hFV ▸ hq)), hFV, hΛ, ← hG]; rfl
  rw [hbsT, hΛ]
  unfold Sr2lnklGeo.nktRow
  congr 1
  rw [ebs]
  unfold sr2lnklEnc
  refine sr2itEncS_congr _ fun j hj => ?_
  rw [sr2lnkl_bs_len] at hj
  obtain ⟨hs, hg, hc, hq, he⟩ := sr2lnkl_ix_surj hj
  rw [sr2lnkl_bs_getD_pos _ hj]
  generalize hS : j / 2 / (Γ).Kc / sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) = s at hs he ⊢
  generalize hgg : j / 2 / (Γ).Kc % sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) = g at hg he ⊢
  generalize hC : j / 2 % (Γ).Kc = c at hc he ⊢
  generalize hQ : j % 2 = q at hq he ⊢
  have hβ : j / 2 = (Z).bIx s g c := by
    unfold sr2lnklIx at he; unfold Sr2lnkdSplit.bIx; omega
  have hg' : g < L.nb := hG ▸ hg
  unfold sr2lnkrtEdXRV
  rw [hβ, hQ]
  by_cases hck : c < (Γ).ks g
  · have er : (Γ).rV g c q = 2 ^ (Γ).wV g q := by
      unfold Sr2lnklGeo.rV; rw [sr2lnklR_of_lt _ _ hck]
    rw [er]
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · rw [if_pos rfl, sr2lnkrtEdX_dF_eq t φ lam f hwd hdg hs hg' hc]
      simp only [Sr2lnklGeo.nktRowV, Sr2lnklGeo.wV, if_true, Nat.mod_mod]
    · rw [if_neg (by norm_num), sr2lnkrtEdX_dO_eq t lam f hwd hs hg' hck]
      simp only [Sr2lnklGeo.nktRowV, Sr2lnklGeo.wV, one_ne_zero, if_false, Nat.mod_mod]
  · have er : (Γ).rV g c q = 1 := by
      unfold Sr2lnklGeo.rV sr2lnklR; rw [if_neg hck]
    rw [er, Nat.mod_one, Nat.mod_one]

end Geo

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
# Encodings with long-division digits (`ModSr2LayNestedKindRamPeExEL`)

Prefix `sr2lnkrexe`. Same as `rEnc` of `PeExE` but the digit `val i % radix` uses `sr2lnkrexmLmd`
(binary long division), so the time is `sr2lnkrexeTEL n len wm V tv = 200 + n*(tv + TR + TS + LdT V (2^wm) + 450)`:
logarithmic in `V`, not `30 * V`. Word bounds: as `rEnc` (`B + .. + prod + V <= W`) plus `16 * (V + 2^wm + 2) <= W`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

variable (F : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)

/-- **The encoding** (long division digit). -/
def sr2lnkrexeEncL (ℓ : ℕ) (ve : Sr2lnkrexE) : Sr2lnkrexE :=
  red .sum (Λ.nE F.nk) (c 0)
    (mul (sr2lnkrexmLmd (ℓ + 1) ve (sr2lnkrexrR F Λ (ℓ + 2) (v ℓ))) (sr2lnkrexrSuf F Λ (ℓ + 1) ℓ))

variable {F Λ}

/-- The time of an encoding (long division). -/
def sr2lnkrexeTEL (n len wm V tv : ℕ) : ℕ :=
  200 + n * (tv + sr2lnkrexrTR n len wm + Sr2lnkrexG.sr2lnkrexrTS n len wm + sr2lnkrexmLdT V (2 ^ wm) + 450)

namespace Sr2lnkrexG

set_option maxHeartbeats 4000000 in
/-- **An encoding (long division).** -/
theorem rEncL {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) (hℓ : env.length = ℓ) {ve : Sr2lnkrexE}
    {val : ℕ → ℕ} {tv V : ℕ}
    (hv : ∀ i < t * Λ.G * Kc * F.nk, Sr2lnkrexG W S PB D ν ve (env ++ [i]) (val i) tv)
    (hvV : ∀ i < t * Λ.G * Kc * F.nk, val i ≤ V) {wm : ℕ} (hwl : ∀ y ∈ F.wl, y ≤ wm)
    (hW : ((sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm +
      t * Λ.G * Kc * F.nk + t * Λ.G * Kc + t * Λ.G + t + (F.bs Λ t Kc ks).prod + V : ℕ) : ℤ)
        ≤ W)
    (hW16 : ((16 * (V + 2 ^ wm + 2) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrexeEncL F Λ ℓ ve) env
      (sr2itEncS (F.bs Λ t Kc ks) fun i => val i % (F.bs Λ t Kc ks).getD i 1)
      (sr2lnkrexeTEL (t * Λ.G * Kc * F.nk) F.wl.length wm V tv) := by
  subst hℓ
  have hWn : ∀ a : ℕ, a ≤ sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm +
      t * Λ.G * Kc * F.nk + t * Λ.G * Kc + t * Λ.G + t + (F.bs Λ t Kc ks).prod + V →
      (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hW
  have hB : t * Λ.G * Kc * F.nk + Kc + Λ.G + F.nk + 2 ^ wm + 1 ≤
      sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm := by
    unfold sr2lnkrexrB; generalize 2 ^ wm = p; omega
  have hp1 : 1 ≤ 2 ^ wm := Nat.one_le_two_pow
  have hlen := sr2lnkrexr_bs_len (F := F) (Λ := Λ) t Kc ks
  have hone := sr2lnkrexe_bs_one (F := F) (Λ := Λ) t Kc ks
  have hnE := nE H F.nk (hWn _ (by omega))
  rw [sr2lnkrexe_encS_sum, hlen]
  have hsum_le : ∑ i ∈ range (t * Λ.G * Kc * F.nk),
      val i % (F.bs Λ t Kc ks).getD i 1 * ((F.bs Λ t Kc ks).drop (i + 1)).prod ≤
        (F.bs Λ t Kc ks).prod := by
    have := sr2itEncS_lt (F.bs Λ t Kc ks) (fun i => val i % (F.bs Λ t Kc ks).getD i 1)
      fun j _ => Nat.mod_lt _ (sr2lnkrexr_bs_pos t Kc ks j)
    rw [sr2lnkrexe_encS_sum, hlen] at this
    omega
  refine (sum (tb := tv + sr2lnkrexrTR (t * Λ.G * Kc * F.nk) F.wl.length wm +
      sr2lnkrexrTS (t * Λ.G * Kc * F.nk) F.wl.length wm + sr2lnkrexmLdT V (2 ^ wm) + 400) _ hnE
    (by have := hWn (t * Λ.G * Kc * F.nk) (by omega); omega) (fun i hi => ?_)
    (hWn _ (by omega))).mono ?_
  · have Hi := H.app [i]
    have l1 : (env ++ [i]).length = env.length + 1 := by simp
    have hvi : Sr2lnkrexG W S PB D ν (.v env.length) ((env ++ [i]) ++ [val i]) i 15 :=
      vat (by simp) (by rw [sr2lnkrexm_getD_left _ (by simp),
        sr2lnkrexr_getD_last _ _ _ rfl]) (hWn i (by omega))
    have hr := rR (ℓ := env.length + 2) (Hi.app _) (by simp) hvi hi hwl (hWn _ (by omega))
    have hrle : (F.bs Λ t Kc ks).getD i 1 ≤ 2 ^ wm := by
      unfold Sr2lnkrexrF.bs
      rw [sr2lnkl_bs_getD_pos _ hi]
      unfold sr2lnklR
      split_ifs
      · refine Nat.pow_le_pow_right (by norm_num) ?_
        unfold Sr2lnkrexrF.w
        rw [List.getD_eq_getElem?_getD]
        generalize (i / F.nk / Kc % Λ.G) * F.nk + i % F.nk = idx
        cases h : F.wl[idx]? with
        | none => simp
        | some y => simpa using hwl y (List.mem_of_getElem? h)
      · exact Nat.one_le_two_pow
    have hvle := hvV i hi
    have hm := lmd (ℓ := env.length + 1) l1 (hv i hi) hr (sr2lnkrexr_bs_pos t Kc ks i)
      (le_trans (by exact_mod_cast (show 16 * (val i + (F.bs Λ t Kc ks).getD i 1 + 2) ≤
        16 * (V + 2 ^ wm + 2) by omega)) hW16)
    have hld := sr2lnkrexm_ldT_mono hvle hrle
    have hs := rSuf (ℓ := env.length + 1) Hi l1 (li := env.length) (by omega)
      (sr2lnkrexr_getD_last _ _ _ rfl) hi hwl (hWn _ (by omega))
    have hmod : val i % (F.bs Λ t Kc ks).getD i 1 < (F.bs Λ t Kc ks).getD i 1 :=
      Nat.mod_lt _ (sr2lnkrexr_bs_pos t Kc ks i)
    have hterm := sr2lnkrexe_term_le _ i _ (by omega) hmod hone
    have hd := Sr2lnkrexG.sr2lnkrexr_divs (val i) ((F.bs Λ t Kc ks).getD i 1)
    exact (mul hm hs (hWn _ (by omega))).mono (by omega)
  · unfold sr2lnkrexeTEL
    have := Nat.mul_le_mul_left (t * Λ.G * Kc * F.nk)
      (show tv + sr2lnkrexrTR (t * Λ.G * Kc * F.nk) F.wl.length wm +
          sr2lnkrexrTS (t * Λ.G * Kc * F.nk) F.wl.length wm + sr2lnkrexmLdT V (2 ^ wm) + 400 + 50 ≤
        tv + sr2lnkrexrTR (t * Λ.G * Kc * F.nk) F.wl.length wm +
          sr2lnkrexrTS (t * Λ.G * Kc * F.nk) F.wl.length wm + sr2lnkrexmLdT V (2 ^ wm) + 450 by omega)
    omega

end Sr2lnkrexG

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
# Nested kind RAM, edge writer: the receiver's record word dispatch (`ModSr2LayNestedKindRamEdRv2W`)

Prefix `sr2lnkrtEdRv2`. Generic. At the prelude environment (length `25`, `r` at level `0`):
`sr2lnkrtEdRv2Bd G eK eR eA eS eX` is word `r` of the record: `r < 8`: `[key, cnt, 0, 0, v, j,
R, A][r]`; `r = 8`: `pop` (`sr2lnkrtEdRv2PpE`); `9 ≤ r < 9 + G`: `eS` (the sig word);
otherwise `eX` (the EX row). **`Sr2lnkrexG.sr2lnkrtEdRv2_bd`**: value `sr2lnkrtEdRv2V …`, with
a uniform time.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The sort row words `r < 8`. -/
def sr2lnkrtEdRv2Rw (eK eR eA : Sr2lnkrexE) : Sr2lnkrexE :=
  .eq (v 0) (c 0) eK (.eq (v 0) (c 1) (v 2) (.eq (v 0) (c 2) (c 0) (.eq (v 0) (c 3) (c 0)
    (.eq (v 0) (c 4) (v 3) (.eq (v 0) (c 5) (v 4) (.eq (v 0) (c 6) eR eA))))))

/-- **The word dispatch.** -/
def sr2lnkrtEdRv2Bd (G : ℕ) (eK eR eA eS eX : Sr2lnkrexE) : Sr2lnkrexE :=
  .lt (v 0) (c 8) (sr2lnkrtEdRv2Rw eK eR eA)
    (.eq (v 0) (c 8) sr2lnkrtEdRv2PpE (.lt (v 0) (c (9 + G)) eS eX))

/-- **The word value.** -/
def sr2lnkrtEdRv2V (G r cc vv j key R A pop : ℕ) (sig : ℕ → ℕ) (X : ℕ → ℕ) : ℕ :=
  if r < 8 then [key, cc, 0, 0, vv, j, R, A].getD r 0 else if r = 8 then pop
  else if r < 9 + G then sig (r - 9) else X r

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

theorem sr2lnkrtEdRv2_eqU {a b p q : Sr2lnkrexE} {x y ta tb vp vq T t' : ℕ}
    (ha : Sr2lnkrexG W S PB D ν a env x ta) (hb : Sr2lnkrexG W S PB D ν b env y tb)
    (hp : x = y → Sr2lnkrexG W S PB D ν p env vp T)
    (hq : ¬ x = y → Sr2lnkrexG W S PB D ν q env vq T)
    (ht : ta + tb + 12 + T ≤ t' := by omega) :
    Sr2lnkrexG W S PB D ν (.eq a b p q) env (if x = y then vp else vq) t' := by
  have := eq ha hb hp hq; rw [max_self] at this; exact this.mono ht

theorem sr2lnkrtEdRv2_ltU {a b p q : Sr2lnkrexE} {x y ta tb vp vq T t' : ℕ}
    (ha : Sr2lnkrexG W S PB D ν a env x ta) (hb : Sr2lnkrexG W S PB D ν b env y tb)
    (hp : x < y → Sr2lnkrexG W S PB D ν p env vp T)
    (hq : ¬ x < y → Sr2lnkrexG W S PB D ν q env vq T)
    (ht : ta + tb + 12 + T ≤ t' := by omega) :
    Sr2lnkrexG W S PB D ν (.lt a b p q) env (if x < y then vp else vq) t' := by
  have := lt ha hb hp hq; rw [max_self] at this; exact this.mono ht

set_option maxHeartbeats 8000000 in
/-- **The word dispatch.** -/
theorem sr2lnkrtEdRv2_bd {M G r cc vv j key R A pop T : ℕ} {sig X : ℕ → ℕ}
    {eK eR eA eS eX : Sr2lnkrexE} (hMW : (M : ℤ) ≤ W)
    (hl : 4 < env.length) (v0 : env.getD 0 0 = r) (v2 : env.getD 2 0 = cc)
    (v3 : env.getD 3 0 = vv) (v4 : env.getD 4 0 = j)
    (hM : r + cc + vv + j + G + 10 ≤ M)
    (hK : r = 0 → Sr2lnkrexG W S PB D ν eK env key T)
    (hR : r = 6 → Sr2lnkrexG W S PB D ν eR env R T)
    (hA : r = 7 → Sr2lnkrexG W S PB D ν eA env A T)
    (hP : r = 8 → Sr2lnkrexG W S PB D ν sr2lnkrtEdRv2PpE env pop T)
    (hS : 9 ≤ r → r < 9 + G → Sr2lnkrexG W S PB D ν eS env (sig (r - 9)) T)
    (hX : 9 + G ≤ r → Sr2lnkrexG W S PB D ν eX env (X r) T) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdRv2Bd G eK eR eA eS eX) env
      (sr2lnkrtEdRv2V G r cc vv j key R A pop sig X) (T + 300) := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have gr := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW ⟨by omega, v0⟩
    (show r ≤ M by omega)
  have C := fun (n : ℕ) (hn : n ≤ 9 + G) => sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env) (n := n) hMW (show n ≤ M by omega)
  have Vv := fun (k y : ℕ) (hk : k ≤ 4) (hy : env.getD k 0 = y) (hyM : y ≤ M) =>
    (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW ⟨by omega, hy⟩ hyM)
  have hT : 20 ≤ T ∨ True := Or.inr trivial
  -- the sort row
  have e6 : r < 8 → 5 < r → Sr2lnkrexG W S PB D ν (.eq (.v 0) (.c 6) eR eA) env
      (if r = 6 then R else A) (25 + T + 12) := fun h8 h5 =>
    sr2lnkrtEdRv2_eqU gr (C 6 (by omega)) (fun h => hR h) (fun h => hA (by omega))
  have e5 : r < 8 → 4 < r → Sr2lnkrexG W S PB D ν (.eq (.v 0) (.c 5) (.v 4) (.eq (.v 0) (.c 6) eR eA))
      env (if r = 5 then j else if r = 6 then R else A) (25 + (25 + T + 12) + 12) := fun h8 h4 =>
    sr2lnkrtEdRv2_eqU gr (C 5 (by omega)) (fun _ => (Vv 4 j (by omega) v4 (by omega)).mono
      (by omega)) (fun h => e6 h8 (by omega))
  have e4 : r < 8 → 3 < r → Sr2lnkrexG W S PB D ν (.eq (.v 0) (.c 4) (.v 3)
      (.eq (.v 0) (.c 5) (.v 4) (.eq (.v 0) (.c 6) eR eA))) env
      (if r = 4 then vv else if r = 5 then j else if r = 6 then R else A)
      (25 + (25 + (25 + T + 12) + 12) + 12) := fun h8 h3 =>
    sr2lnkrtEdRv2_eqU gr (C 4 (by omega)) (fun _ => (Vv 3 vv (by omega) v3 (by omega)).mono
      (by omega)) (fun h => e5 h8 (by omega))
  have e3 : r < 8 → 2 < r → Sr2lnkrexG W S PB D ν (.eq (.v 0) (.c 3) (.c 0) (.eq (.v 0) (.c 4) (.v 3)
      (.eq (.v 0) (.c 5) (.v 4) (.eq (.v 0) (.c 6) eR eA)))) env
      (if r = 3 then 0 else if r = 4 then vv else if r = 5 then j else if r = 6 then R else A)
      (25 + (25 + (25 + (25 + T + 12) + 12) + 12) + 12) := fun h8 h2 =>
    sr2lnkrtEdRv2_eqU gr (C 3 (by omega)) (fun _ => (C 0 (by omega)).mono (by omega))
      (fun h => e4 h8 (by omega))
  have e2 : r < 8 → 1 < r → Sr2lnkrexG W S PB D ν (.eq (.v 0) (.c 2) (.c 0) (.eq (.v 0) (.c 3) (.c 0)
      (.eq (.v 0) (.c 4) (.v 3) (.eq (.v 0) (.c 5) (.v 4) (.eq (.v 0) (.c 6) eR eA))))) env
      (if r = 2 then 0 else if r = 3 then 0 else if r = 4 then vv else if r = 5 then j
        else if r = 6 then R else A)
      (25 + (25 + (25 + (25 + (25 + T + 12) + 12) + 12) + 12) + 12) := fun h8 h1 =>
    sr2lnkrtEdRv2_eqU gr (C 2 (by omega)) (fun _ => (C 0 (by omega)).mono (by omega))
      (fun h => e3 h8 (by omega))
  have e1 : r < 8 → 0 < r → Sr2lnkrexG W S PB D ν (.eq (.v 0) (.c 1) (.v 2) (.eq (.v 0) (.c 2) (.c 0)
      (.eq (.v 0) (.c 3) (.c 0) (.eq (.v 0) (.c 4) (.v 3) (.eq (.v 0) (.c 5) (.v 4)
        (.eq (.v 0) (.c 6) eR eA)))))) env
      (if r = 1 then cc else if r = 2 then 0 else if r = 3 then 0 else if r = 4 then vv
        else if r = 5 then j else if r = 6 then R else A)
      (25 + (25 + (25 + (25 + (25 + (25 + T + 12) + 12) + 12) + 12) + 12) + 12) := fun h8 h0 =>
    sr2lnkrtEdRv2_eqU gr (C 1 (by omega)) (fun _ => (Vv 2 cc (by omega) v2 (by omega)).mono
      (by omega)) (fun h => e2 h8 (by omega))
  have e0 : r < 8 → Sr2lnkrexG W S PB D ν (sr2lnkrtEdRv2Rw eK eR eA) env
      (if r = 0 then key else if r = 1 then cc else if r = 2 then 0 else if r = 3 then 0
        else if r = 4 then vv else if r = 5 then j else if r = 6 then R else A)
      (25 + (25 + (25 + (25 + (25 + (25 + (25 + T + 12) + 12) + 12) + 12) + 12) + 12) + 12) :=
    fun h8 => sr2lnkrtEdRv2_eqU gr (C 0 (by omega)) (fun h => (hK h).mono (by omega))
      (fun h => e1 h8 (by omega))
  -- the rest
  have f1 : ¬ r < 8 → ¬ r = 8 → Sr2lnkrexG W S PB D ν (.lt (.v 0) (.c (9 + G)) eS eX) env
      (if r < 9 + G then sig (r - 9) else X r) (25 + T + 12) := fun h8 h8' =>
    sr2lnkrtEdRv2_ltU gr (C (9 + G) le_rfl) (fun h => hS (by omega) h) (fun h => hX (by omega))
  have f0 : ¬ r < 8 → Sr2lnkrexG W S PB D ν
      (.eq (.v 0) (.c 8) sr2lnkrtEdRv2PpE (.lt (.v 0) (.c (9 + G)) eS eX)) env
      (if r = 8 then pop else if r < 9 + G then sig (r - 9) else X r) (25 + (25 + T + 12) + 12) :=
    fun h8 => sr2lnkrtEdRv2_eqU gr (C 8 (by omega)) (fun h => (hP h).mono (by omega))
      (fun h => f1 h8 h)
  have all := sr2lnkrtEdRv2_ltU (T := T + 259) (t' := T + 300) gr (C 8 (by omega))
    (fun h => (e0 h).mono (by omega)) (fun h => (f0 h).mono (by omega))
  have hv : (if r < 8 then (if r = 0 then key else if r = 1 then cc else if r = 2 then 0
      else if r = 3 then 0 else if r = 4 then vv else if r = 5 then j else if r = 6 then R
      else A) else (if r = 8 then pop else if r < 9 + G then sig (r - 9) else X r)) =
      sr2lnkrtEdRv2V G r cc vv j key R A pop sig X := by
    unfold sr2lnkrtEdRv2V
    by_cases h8 : r < 8
    · rw [if_pos h8, if_pos h8]; interval_cases r <;> rfl
    · rw [if_neg h8, if_neg h8]
  rw [hv] at all
  exact all.mono (by omega)

end Sr2lnkrexG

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
# Copies of the mask builder lemmas with the table-section hypothesis `6 G ≤ J` (`ModSr2LayNestedKindRamEdDn17XT`)

Prefix `sr2lnkre`. Agent EA. The originals need `6 G + 4 ≤ J` (resp. `6 G + 1 ≤ J`), but the instance table has exactly
`J = 6 nb = 6 G` sections (`sr2lnkre_XTB`), so `6 G + 4 ≤ J` is false there; only sections `6 g + κ`, `g < G`, are looked up.
Same proofs, names with suffix `w`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The target fixed word at the decoded environment.** -/
theorem sr2lnkrtTuNxWd_t0w {Tab Meta WM : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W) {FR nT nF nB : ℕ}
    {dg : ℕ → ℕ} (F : Sr2lnkrtTuNxFr S PB D ν FR nT nF nB dg Dm) {env xs : List ℕ}
    {p Wn G Kc lFR lnT lnF lnB lx lκ x κ wm : ℕ} (hG : 1 ≤ G)
    (vFR : lFR < env.length ∧ env.getD lFR 0 = FR) (vnT : lnT < env.length ∧ env.getD lnT 0 = nT)
    (vnF : lnF < env.length ∧ env.getD lnF 0 = nF) (vnB : lnB < env.length ∧ env.getD lnB 0 = nB)
    (vx : lx < env.length ∧ env.getD lx 0 = x) (vκ : lκ < env.length ∧ env.getD lκ 0 = κ)
    (hx : x < nT) (hκ : κ < nF) (hβ : p / Wn / 3 < nB) (hJ : 6 * G ≤ J)
    (hwm : ∀ y ∈ WM, y ≤ wm) (hWm : 2 ^ wm ≤ Wm)
    (hM : 2 ^ wm + wm + WM.length + 6 * G + 12 + FR + nB * (nT + nF) + Dm + nT + nF + nB ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuNxT0E Tab Meta WM (env.length + xs.length + 7) lFR lnT lnF
      lnB lx lκ (env.length + xs.length + 4) (env.length + xs.length + 6))
      (env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn G Kc p)
      (sr2lnkrtEdXTEv Tab Meta (6 * (p / Wn / 3 / Kc % G) + 1)
        (dg (nB * nT + (p / Wn / 3 * nF + κ)))
        (sr2lnkrtEdXTEv Tab Meta (6 * (p / Wn / 3 / Kc % G)) (dg (p / Wn / 3 * nT + x))
          (2 ^ WM.getD (p / Wn / 3 / Kc % G) 0 - 1)))
      (sr2lnkrtTuNxT0T WM.length wm (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)) := by
  have hgG : p / Wn / 3 / Kc % G < G := Nat.mod_lt _ hG
  have P := fun {l : ℕ} (hl : l < env.length) => sr2lnkrtTuNxWd_pre env xs p Wn G Kc hl
  have len := sr2lnkrtTuNxWd_len env xs p Wn G Kc
  refine sr2lnkrtTuNx_t0 HT hMW F (env := env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn G Kc p)
    (ℓ := env.length + xs.length + 7) len ⟨by omega, by rw [P vFR.1, vFR.2]⟩
    ⟨by omega, by rw [P vnT.1, vnT.2]⟩ ⟨by omega, by rw [P vnF.1, vnF.2]⟩
    ⟨by omega, by rw [P vnB.1, vnB.2]⟩ ⟨by omega, by rw [P vx.1, vx.2]⟩
    ⟨by omega, by rw [P vκ.1, vκ.2]⟩ ⟨by omega, sr2lnkrtTuNxWd_beta env xs p Wn G Kc⟩
    ⟨by omega, sr2lnkrtTuNxWd_g env xs p Wn G Kc⟩ hx hκ hβ (by omega) hwm hWm
    (by omega)

set_option maxHeartbeats 4000000 in
/-- **The envelope fixed word at the decoded environment.** -/
theorem sr2lnkrtTuNxWd_e0w {Tab Meta WM : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W) {FR nT nF nB : ℕ}
    {dg : ℕ → ℕ} (F : Sr2lnkrtTuNxFr S PB D ν FR nT nF nB dg Dm) {env xs : List ℕ}
    {p Wn G Kc lFR lnT lnF lnB lκ κ wm : ℕ} (hG : 1 ≤ G)
    (vFR : lFR < env.length ∧ env.getD lFR 0 = FR) (vnT : lnT < env.length ∧ env.getD lnT 0 = nT)
    (vnF : lnF < env.length ∧ env.getD lnF 0 = nF) (vnB : lnB < env.length ∧ env.getD lnB 0 = nB)
    (vκ : lκ < env.length ∧ env.getD lκ 0 = κ)
    (hκ : κ < nF) (hβ : p / Wn / 3 < nB) (hJ : 6 * G ≤ J)
    (hwm : ∀ y ∈ WM, y ≤ wm) (hWm : 2 ^ wm ≤ Wm)
    (hM : 2 ^ wm + wm + WM.length + 6 * G + 12 + FR + nB * (nT + nF) + Dm + nT + nF + nB ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuNxE0E Tab Meta WM (env.length + xs.length + 7) lFR lnT lnF
      lnB lκ (env.length + xs.length + 4) (env.length + xs.length + 6))
      (env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn G Kc p)
      (sr2lnkrtEdXTEv Tab Meta (6 * (p / Wn / 3 / Kc % G) + 1)
        (dg (nB * nT + (p / Wn / 3 * nF + κ))) (2 ^ WM.getD (p / Wn / 3 / Kc % G) 0 - 1))
      (sr2lnkrtTuNxE0T WM.length wm (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)) := by
  have hgG : p / Wn / 3 / Kc % G < G := Nat.mod_lt _ hG
  have P := fun {l : ℕ} (hl : l < env.length) => sr2lnkrtTuNxWd_pre env xs p Wn G Kc hl
  have len := sr2lnkrtTuNxWd_len env xs p Wn G Kc
  refine sr2lnkrtTuNx_e0 HT hMW F (env := env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn G Kc p)
    (ℓ := env.length + xs.length + 7) len ⟨by omega, by rw [P vFR.1, vFR.2]⟩
    ⟨by omega, by rw [P vnT.1, vnT.2]⟩ ⟨by omega, by rw [P vnF.1, vnF.2]⟩
    ⟨by omega, by rw [P vnB.1, vnB.2]⟩ ⟨by omega, by rw [P vκ.1, vκ.2]⟩
    ⟨by omega, sr2lnkrtTuNxWd_beta env xs p Wn G Kc⟩
    ⟨by omega, sr2lnkrtTuNxWd_g env xs p Wn G Kc⟩ hκ hβ (by omega) hwm hWm (by omega)

set_option maxHeartbeats 4000000 in
/-- **The target omitted-word mask word at the decoded environment** (digit `DigL_FT(x, 2β+1)`). -/
theorem sr2lnkrtTuNxWd_t1w {Tab Meta WM : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W)
    {FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {env xs : List ℕ} {P t Kc : ℕ}
    {ks : ℕ → ℕ} (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {p Wn lx x nB X wm wm' : ℕ}
    (hnk : FT.nk = 2) (hnB : nB = t * Λ.G * Kc) (hβ : p / Wn / 3 < nB)
    (vx : lx < env.length ∧ env.getD lx 0 = x) (hxX : x ≤ X) (hxM : x ≤ M) (hbM : 2 * nB + 1 ≤ M)
    (hwl : ∀ y ∈ FT.wl, y ≤ wm)
    (hWD : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * FT.nk) Kc Λ.G FT.nk FT.wl.length wm +
      t * Λ.G * Kc * FT.nk + t * Λ.G * Kc + t * Λ.G + t + (FT.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ)
        ≤ W)
    (hJ : 6 * Λ.G ≤ J) (hG : 1 ≤ Λ.G) (hwm : ∀ y ∈ WM, y ≤ wm') (hWm : 2 ^ wm' ≤ Wm)
    (hdD : ∀ j, incSplitDigit (FT.bs Λ t Kc ks) x j ≤ Dm)
    (hM : 2 ^ wm' + wm' + WM.length + 6 * Λ.G + 12 ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuNxT1E Tab Meta WM (env.length + xs.length + 7)
      (env.length + xs.length + 6)
      (sr2lnkrexrDigL FT Λ (env.length + xs.length + 9) (.v lx)
        (.add (.mul (.c 2) (.v (env.length + xs.length + 4))) (.c 1))))
      (env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn Λ.G Kc p)
      (sr2lnkrtEdXTEv Tab Meta (6 * (p / Wn / 3 / Kc % Λ.G) + 4)
        (incSplitDigit (FT.bs Λ t Kc ks) x (2 * (p / Wn / 3) + 1))
        (2 ^ WM.getD (p / Wn / 3 / Kc % Λ.G) 0 - 1))
      (sr2lnkrtTuNxT1T WM.length wm' (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
        (15 + 80 + sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk) FT.wl.length wm)) := by
  have hgG : p / Wn / 3 / Kc % Λ.G < Λ.G := Nat.mod_lt _ hG
  have len := sr2lnkrtTuNxWd_len env xs p Wn Λ.G Kc
  have hM2 : 2 ≤ M := by
    have : 12 ≤ 2 ^ wm' + wm' + WM.length + 6 * Λ.G + 12 := Nat.le_add_left _ _
    exact le_trans (by omega) (this.trans hM)
  have hM6 : 2 ^ wm' + wm' + WM.length + 6 * (p / Wn / 3 / Kc % Λ.G) + 12 ≤ M := by
    have : 6 * (p / Wn / 3 / Kc % Λ.G) ≤ 6 * Λ.G := Nat.mul_le_mul_left _ hgG.le
    omega
  have gD := sr2lnkrtTuNxWd_dig (S := S) (PB := PB) (D := D) (ν := ν) (xs := xs) (a := 2 ^ WM.getD (p / Wn / 3 / Kc % Λ.G) 0 - 1)
    (b := 6 * (p / Wn / 3 / Kc % Λ.G) + 4) H hMW hnk hnB hβ vx hxX hxM hbM hM2 hwl hWD
  rw [show env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn Λ.G Kc p ++
    [2 ^ WM.getD (p / Wn / 3 / Kc % Λ.G) 0 - 1, 6 * (p / Wn / 3 / Kc % Λ.G) + 4] =
    (env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn Λ.G Kc p) ++
    [2 ^ WM.getD (p / Wn / 3 / Kc % Λ.G) 0 - 1, 6 * (p / Wn / 3 / Kc % Λ.G) + 4] from rfl] at gD
  exact sr2lnkrtTuNx_t1 HT hMW (env := env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn Λ.G Kc p)
    (ℓ := env.length + xs.length + 7) len
    ⟨by omega, sr2lnkrtTuNxWd_g env xs p Wn Λ.G Kc⟩ (by omega) hwm hWm gD (hdD _) hM6

set_option maxHeartbeats 4000000 in
/-- **The envelope omitted word at the decoded environment.** -/
theorem sr2lnkrtTuNxEb_e1w {Tab Meta WM : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W)
    {FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {HY : List ℕ} {env xs : List ℕ} {P t Kc : ℕ}
    {ks : ℕ → ℕ} (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks)
    {p Wn lκ κ nB X wm wm' wy : ℕ}
    (hnk : FF.nk = 2) (hnB : nB = t * Λ.G * Kc) (hβ : p / Wn / 3 < nB)
    (vκ : lκ < env.length ∧ env.getD lκ 0 = κ) (hκX : κ ≤ X) (hκM : κ ≤ M)
    (hbM : 2 * nB + 1 ≤ M) (hwl : ∀ y ∈ FF.wl, y ≤ wm)
    (hWD : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * FF.nk) Kc Λ.G FF.nk FF.wl.length wm +
      t * Λ.G * Kc * FF.nk + t * Λ.G * Kc + t * Λ.G + t + (FF.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ)
        ≤ W)
    (hJ : 6 * Λ.G ≤ J) (hG : 1 ≤ Λ.G) (hwm : ∀ y ∈ WM, y ≤ wm') (hWm : 2 ^ wm' ≤ Wm)
    (hwY : ∀ y ∈ HY, y ≤ wy) (hY2 : 2 ^ wy + wy + 1 ≤ M) (hYl : HY.length ≤ M)
    (hgM : 2 * Λ.G + 2 ≤ M)
    (hdD : ∀ j g, incSplitDigit (FF.bs Λ t Kc ks) κ j * 2 ^ HY.getD (g * 2 + 1) 0 ≤ Dm)
    (hDm : Dm ≤ M)
    (hM : 2 ^ wm' + wm' + WM.length + 6 * Λ.G + 12 ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuNxT1E Tab Meta WM (env.length + xs.length + 7)
      (env.length + xs.length + 6) (sr2lnkrtTuNxEdE FF HY Λ (env.length + xs.length) lκ))
      (env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn Λ.G Kc p)
      (sr2lnkrtEdXTEv Tab Meta (6 * (p / Wn / 3 / Kc % Λ.G) + 4)
        (incSplitDigit (FF.bs Λ t Kc ks) κ (2 * (p / Wn / 3) + 1) *
          2 ^ HY.getD (p / Wn / 3 / Kc % Λ.G * 2 + 1) 0)
        (2 ^ WM.getD (p / Wn / 3 / Kc % Λ.G) 0 - 1))
      (sr2lnkrtTuNxT1T WM.length wm' (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
        (15 + 80 + sr2lnkrexeTDL X (FF.bs Λ t Kc ks).prod (t * Λ.G * Kc * FF.nk) FF.wl.length wm
          + 15 * HY.length + 30 * wy + 600)) := by
  have hgG : p / Wn / 3 / Kc % Λ.G < Λ.G := Nat.mod_lt _ hG
  have len := sr2lnkrtTuNxWd_len env xs p Wn Λ.G Kc
  have hM2 : 2 ≤ M := by
    have : 12 ≤ 2 ^ wm' + wm' + WM.length + 6 * Λ.G + 12 := Nat.le_add_left _ _
    exact le_trans (by omega) (this.trans hM)
  have hM6 : 2 ^ wm' + wm' + WM.length + 6 * (p / Wn / 3 / Kc % Λ.G) + 12 ≤ M := by
    have : 6 * (p / Wn / 3 / Kc % Λ.G) ≤ 6 * Λ.G := Nat.mul_le_mul_left _ hgG.le
    omega
  have gD := sr2lnkrtTuNxEb_dig (S := S) (PB := PB) (D := D) (ν := ν) (xs := xs)
    (a := 2 ^ WM.getD (p / Wn / 3 / Kc % Λ.G) 0 - 1) (b := 6 * (p / Wn / 3 / Kc % Λ.G) + 4)
    (wy := wy) (Dm := Dm) H hMW hnk hnB hβ hG vκ hκX hκM hbM hM2 hwl hWD hwY hY2 hYl hgM hDm hdD
  rw [show env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn Λ.G Kc p ++
    [2 ^ WM.getD (p / Wn / 3 / Kc % Λ.G) 0 - 1, 6 * (p / Wn / 3 / Kc % Λ.G) + 4] =
    (env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn Λ.G Kc p) ++
    [2 ^ WM.getD (p / Wn / 3 / Kc % Λ.G) 0 - 1, 6 * (p / Wn / 3 / Kc % Λ.G) + 4] from rfl] at gD
  exact sr2lnkrtTuNx_t1 HT hMW (env := env ++ xs ++ [p] ++ sr2lnkrtEdXPDE Wn Λ.G Kc p)
    (ℓ := env.length + xs.length + 7) len
    ⟨by omega, sr2lnkrtTuNxWd_g env xs p Wn Λ.G Kc⟩ (by omega) hwm hWm gD (hdD _ _) hM6


set_option maxHeartbeats 8000000 in
/-- **The envelope mask builder.** -/
theorem sr2lnkrtTuNx_eBw {Tab Meta WM0 WM1 HY : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W)
    {FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {env : List ℕ} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {FR nT nF nB : ℕ} {dg : ℕ → ℕ}
    (F : Sr2lnkrtTuNxFr S PB D ν FR nT nF nB dg Dm)
    {Wn m lFR lnT lnF lnB lκ κ X wm wm0 wm1 wy : ℕ}
    (hG : 1 ≤ Λ.G) (hWn : 1 ≤ Wn) (hnk : FF.nk = 2) (hnB : nB = t * Λ.G * Kc)
    (hm : m ≤ nB * (3 * Wn)) (hlK : Λ.lK < env.length)
    (vFR : lFR < env.length ∧ env.getD lFR 0 = FR) (vnT : lnT < env.length ∧ env.getD lnT 0 = nT)
    (vnF : lnF < env.length ∧ env.getD lnF 0 = nF) (vnB : lnB < env.length ∧ env.getD lnB 0 = nB)
    (vκ : lκ < env.length ∧ env.getD lκ 0 = κ)
    (hκ : κ < nF) (hκX : κ ≤ X) (hκM : κ ≤ M) (hJ : 6 * Λ.G ≤ J)
    (hwl : ∀ y ∈ FF.wl, y ≤ wm)
    (hWD : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * FF.nk) Kc Λ.G FF.nk FF.wl.length wm +
      t * Λ.G * Kc * FF.nk + t * Λ.G * Kc + t * Λ.G + t + (FF.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ)
        ≤ W)
    (hwm0 : ∀ y ∈ WM0, y ≤ wm0) (hwm1 : ∀ y ∈ WM1, y ≤ wm1) (hWm0 : 2 ^ wm0 ≤ Wm)
    (hWm1 : 2 ^ wm1 ≤ Wm)
    (hwY : ∀ y ∈ HY, y ≤ wy) (hY2 : 2 ^ wy + wy + 1 ≤ M) (hYl : HY.length ≤ M)
    (hgM : 2 * Λ.G + 2 ≤ M)
    (hdD : ∀ j g, incSplitDigit (FF.bs Λ t Kc ks) κ j * 2 ^ HY.getD (g * 2 + 1) 0 ≤ Dm)
    (hDm : Dm ≤ M)
    (hM0 : 2 ^ wm0 + wm0 + WM0.length + 6 * Λ.G + 12 + FR + nB * (nT + nF) + Dm + nT + nF + nB ≤ M)
    (hM1 : 2 ^ wm1 + wm1 + WM1.length + 6 * Λ.G + 12 + 2 * nB + 1 ≤ M)
    (hV : m + Wn + Kc + 3 * Λ.G + 16 * (Wm + 2 ^ Wn + 4) + Wn + 8 ≤ M) (hmM : m ≤ M) :
    Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtTuNxEB Tab Meta WM0 WM1 HY FF Λ Wn lFR lnT lnF lnB lκ)
      env m
      (fun p => sr2lnkrtTuNxMkV ks Wn Λ.G Kc p
        (sr2lnkrtTuNxEW0 Tab Meta WM0 Wn Λ.G Kc nT nF nB κ dg p)
        (sr2lnkrtTuNxEW1 Tab Meta WM1 HY FF Λ t Kc ks Wn κ p))
      (sr2lnkrtTuNxMkT (sr2lnkrtTuNxE0T WM0.length wm0
          (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm))
        (sr2lnkrtTuNxT1T WM1.length wm1 (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
          (15 + 80 + sr2lnkrexeTDL X (FF.bs Λ t Kc ks).prod (t * Λ.G * Kc * FF.nk)
            FF.wl.length wm + 15 * HY.length + 30 * wy + 600)) Wm Wn m) := by
  have hβ : ∀ p < m, p / Wn / 3 < nB := fun p hp => by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by omega)]
    calc p < m := hp
      _ ≤ nB * (3 * Wn) := hm
      _ = nB * (Wn * 3) := by ring
  have hbM : 2 * nB + 1 ≤ M := by
    have := Nat.le_add_left (2 * nB + 1) (2 ^ wm1 + wm1 + WM1.length + 6 * Λ.G + 12)
    omega
  have hM1' : 2 ^ wm1 + wm1 + WM1.length + 6 * Λ.G + 12 ≤ M := by
    have := Nat.le_add_right (2 ^ wm1 + wm1 + WM1.length + 6 * Λ.G + 12) (2 * nB + 1)
    omega
  refine sr2lnkrtTuNx_mkB H hMW hlK hG hWn hmM hV (fun xs p hp => ?_) (fun xs p hp => ?_)
    (fun p hp => sr2lnkrtEdX_tev_le HT _ _ _) (fun p hp => ?_)
  · exact sr2lnkrtTuNxWd_e0w HT hMW F hG vFR vnT vnF vnB vκ hκ (hβ p hp) (by omega) hwm0
      hWm0 hM0
  · exact sr2lnkrtTuNxEb_e1w HT hMW H hnk hnB (hβ p hp) vκ hκX hκM hbM hwl hWD hJ hG hwm1
      hWm1 hwY hY2 hYl hgM hdD hDm hM1'
  · exact (sr2lnkrtEdX_tev_le HT _ _ _)

set_option maxHeartbeats 8000000 in
/-- **The target mask builder.** -/
theorem sr2lnkrtTuNx_tBw {Tab Meta WM0 WM1 : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W)
    {FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {env : List ℕ} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {FR nT nF nB : ℕ} {dg : ℕ → ℕ}
    (F : Sr2lnkrtTuNxFr S PB D ν FR nT nF nB dg Dm)
    {Wn m lFR lnT lnF lnB lx lκ x κ X wm wm0 wm1 : ℕ}
    (hG : 1 ≤ Λ.G) (hWn : 1 ≤ Wn) (hnk : FT.nk = 2) (hnB : nB = t * Λ.G * Kc)
    (hm : m ≤ nB * (3 * Wn)) (hlK : Λ.lK < env.length)
    (vFR : lFR < env.length ∧ env.getD lFR 0 = FR) (vnT : lnT < env.length ∧ env.getD lnT 0 = nT)
    (vnF : lnF < env.length ∧ env.getD lnF 0 = nF) (vnB : lnB < env.length ∧ env.getD lnB 0 = nB)
    (vx : lx < env.length ∧ env.getD lx 0 = x) (vκ : lκ < env.length ∧ env.getD lκ 0 = κ)
    (hx : x < nT) (hκ : κ < nF) (hxX : x ≤ X) (hxM : x ≤ M) (hJ : 6 * Λ.G ≤ J)
    (hwl : ∀ y ∈ FT.wl, y ≤ wm)
    (hWD : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * FT.nk) Kc Λ.G FT.nk FT.wl.length wm +
      t * Λ.G * Kc * FT.nk + t * Λ.G * Kc + t * Λ.G + t + (FT.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ)
        ≤ W)
    (hwm0 : ∀ y ∈ WM0, y ≤ wm0) (hwm1 : ∀ y ∈ WM1, y ≤ wm1) (hWm0 : 2 ^ wm0 ≤ Wm)
    (hWm1 : 2 ^ wm1 ≤ Wm)
    (hdD : ∀ j, incSplitDigit (FT.bs Λ t Kc ks) x j ≤ Dm)
    (hM0 : 2 ^ wm0 + wm0 + WM0.length + 6 * Λ.G + 12 + FR + nB * (nT + nF) + Dm + nT + nF + nB ≤ M)
    (hM1 : 2 ^ wm1 + wm1 + WM1.length + 6 * Λ.G + 12 + 2 * nB + 1 ≤ M)
    (hV : m + Wn + Kc + 3 * Λ.G + 16 * (Wm + 2 ^ Wn + 4) + Wn + 8 ≤ M) (hmM : m ≤ M) :
    Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtTuNxTB Tab Meta WM0 WM1 FT Λ Wn lFR lnT lnF lnB lx lκ) env m
      (fun p => sr2lnkrtTuNxMkV ks Wn Λ.G Kc p
        (sr2lnkrtTuNxTW0 Tab Meta WM0 Wn Λ.G Kc nT nF nB x κ dg p)
        (sr2lnkrtTuNxTW1 Tab Meta WM1 FT Λ t Kc ks Wn x p))
      (sr2lnkrtTuNxMkT (sr2lnkrtTuNxT0T WM0.length wm0
          (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm))
        (sr2lnkrtTuNxT1T WM1.length wm1 (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
          (15 + 80 + sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk)
            FT.wl.length wm)) Wm Wn m) := by
  have hβ : ∀ p < m, p / Wn / 3 < nB := fun p hp => by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by omega)]
    calc p < m := hp
      _ ≤ nB * (3 * Wn) := hm
      _ = nB * (Wn * 3) := by ring
  have hbM : 2 * nB + 1 ≤ M := by
    have := Nat.le_add_left (2 * nB + 1) (2 ^ wm1 + wm1 + WM1.length + 6 * Λ.G + 12)
    omega
  have hM1' : 2 ^ wm1 + wm1 + WM1.length + 6 * Λ.G + 12 ≤ M := by
    have := Nat.le_add_right (2 ^ wm1 + wm1 + WM1.length + 6 * Λ.G + 12) (2 * nB + 1)
    omega
  refine sr2lnkrtTuNx_mkB H hMW hlK hG hWn hmM hV (fun xs p hp => ?_) (fun xs p hp => ?_)
    (fun p hp => sr2lnkrtEdX_tev_le HT _ _ _) (fun p hp => sr2lnkrtEdX_tev_le HT _ _ _)
  · exact sr2lnkrtTuNxWd_t0w HT hMW F hG vFR vnT vnF vnB vx vκ hx hκ (hβ p hp) (by omega) hwm0
      hWm0 hM0
  · exact sr2lnkrtTuNxWd_t1w HT hMW H hnk hnB (hβ p hp) vx hxX hxM hbM hwl hWD hJ hG hwm1
      hWm1 hdD hM1'


end Sr2lnkrexG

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
# Nested kind RAM, edge writer: the staged cells (`ModSr2LayNestedKindRamEdSb`)

Prefix `sr2lnkrtEdSb`. From the staging fill (`sr2lnkrtEdRvQ_meets` with address `sr2lnkrtEdSgA`
and value `sr2lnkrtEdSvV`, `nWD = 3·nB + 8`): **`sr2lnkrtEdSb_wd`**: the donor table
`μ (DW + 3β + k) = sr2lnkrtEdW5V … β k`; **`sr2lnkrtEdSb_dl`**: the scalars
`μ (DL + i) = sr2lnkrtEdSvS … i` (`i < 8`).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkrtEdSb_wd {Tab Meta WF WO HY : List ℕ} {FV FA FT FF : Sr2lnkrexrF}
    {Λ : Sr2lnkrexrL} {t Kc : ℕ} {ks dg : ℕ → ℕ} {nT nF nB vv a PA DW DL : ℕ} {μ : ℕ → ℤ}
    (h : ∀ r < 3 * nB + 8, μ (sr2lnkrtEdSgA DW DL (3 * nB + 8) r) =
      (sr2lnkrtEdSvV Tab Meta WF WO HY FV FA FT FF Λ t Kc ks dg nT nF nB vv a PA r : ℤ)) :
    ∀ β < nB, ∀ k < 3, μ (DW + 3 * β + k) =
      (sr2lnkrtEdW5V Tab Meta WF WO (FV.bs Λ t Kc ks) (FA.bs Λ t Kc ks) Λ.G Kc FV.nk FA.nk ks dg
        nT nF nB vv a (sr2lnkrtEdSvTx FT FA Λ t Kc ks a) (sr2lnkrtEdSvFx FF FA HY Λ t Kc ks a)
        β k : ℤ) := by
  intro β hβ k hk
  have e := h (3 * β + k) (by omega)
  unfold sr2lnkrtEdSgA sr2lnkrtEdSvV at e
  rw [if_pos (by omega), if_pos (by omega), show (3 * β + k) / 3 = β by omega,
    show (3 * β + k) % 3 = k by omega, ← Nat.add_assoc] at e
  exact e

theorem sr2lnkrtEdSb_dl {Tab Meta WF WO HY : List ℕ} {FV FA FT FF : Sr2lnkrexrF}
    {Λ : Sr2lnkrexrL} {t Kc : ℕ} {ks dg : ℕ → ℕ} {nT nF nB vv a PA DW DL : ℕ} {μ : ℕ → ℤ}
    (h : ∀ r < 3 * nB + 8, μ (sr2lnkrtEdSgA DW DL (3 * nB + 8) r) =
      (sr2lnkrtEdSvV Tab Meta WF WO HY FV FA FT FF Λ t Kc ks dg nT nF nB vv a PA r : ℤ)) :
    ∀ i < 8, μ (DL + i) = (sr2lnkrtEdSvS a (sr2lnkrtEdSvTg FA Λ t Kc ks a)
      (sr2lnkrtEdSvTx FT FA Λ t Kc ks a) (sr2lnkrtEdSvFx FF FA HY Λ t Kc ks a) vv
      (FV.bs Λ t Kc ks).prod PA i : ℤ) := by
  intro i hi
  have e := h (3 * nB + i) (by omega)
  unfold sr2lnkrtEdSgA sr2lnkrtEdSvV at e
  rw [if_neg (by omega), if_neg (by omega), show 3 * nB + i - (3 * nB + 8 - 8) = i by omega,
    show 3 * nB + i - 3 * nB = i by omega] at e
  exact e

/-- The staging addresses are injective and avoid nothing outside `[DW, DW + 3nB) ∪ [DL, DL + 8)`. -/
theorem sr2lnkrtEdSb_A_zone {DW DL nB r : ℕ} (hr : r < 3 * nB + 8) :
    (DW ≤ sr2lnkrtEdSgA DW DL (3 * nB + 8) r ∧ sr2lnkrtEdSgA DW DL (3 * nB + 8) r < DW + 3 * nB) ∨
      (DL ≤ sr2lnkrtEdSgA DW DL (3 * nB + 8) r ∧ sr2lnkrtEdSgA DW DL (3 * nB + 8) r < DL + 8) := by
  unfold sr2lnkrtEdSgA
  split_ifs <;> omega

theorem sr2lnkrtEdSb_A_inj {DW DL nB r r' : ℕ} (hd : DW + 3 * nB ≤ DL ∨ DL + 8 ≤ DW)
    (hr : r < 3 * nB + 8) (hr' : r' < 3 * nB + 8)
    (h : sr2lnkrtEdSgA DW DL (3 * nB + 8) r = sr2lnkrtEdSgA DW DL (3 * nB + 8) r') : r = r' := by
  unfold sr2lnkrtEdSgA at h
  split_ifs at h <;> omega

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
# Nested kind RAM, edge writer: the donor flag (`ModSr2LayNestedKindRamEdEf`)

Prefix `sr2lnkrtEdEf`. Item E11 of the Ed plan. The flag expression `sr2lnkrtEdEfE`, called with
`[v, j, C, PB]` (context cells `9 = L_OFF`, `10 = numJ`), is
`[ν (L_OFF + v·numJ + j) < ν (L_OFF + v·numJ + j + 1)]` (**`Sr2lnkrexG.sr2lnkrtEdEf`**);
**`sr2lnkrtEdEf_meets`**: as a procedure `sr2lnkrexBody 4 3 …` it returns
`if sr2lnkrtEdEnEn inst v j then 1 else 0` (the CSR row of `(v, j)` is nonempty) and keeps every
cell outside its block `[PB, PB + D)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexE

/-- **The donor flag** (args `[v, j, C, PB]`). -/
def sr2lnkrtEdEfE : Sr2lnkrexE :=
  lett (ld (add (v 2) (c 9))) (lett (ld (add (v 2) (c 10)))
    (lett (add (v 4) (add (mul (v 0) (v 5)) (v 1)))
      (.lt (ld (v 6)) (ld (add (v 6) (c 1))) (c 1) (c 0))))

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 2000000 in
/-- **The donor flag** as a judgement. -/
theorem sr2lnkrtEdEf {vv j C PB' LO nJ x y : ℕ} (hSW : (S : ℤ) ≤ W)
    (hCS : C + 10 < S) (hCo : ∀ k < 11, C + k < PB ∨ PB + D ≤ C + k)
    (h9 : ν (C + 9) = LO) (h10 : ν (C + 10) = nJ)
    (hAS : LO + (vv * nJ + j) + 1 < S)
    (hAo : ∀ k < 2, LO + (vv * nJ + j) + k < PB ∨ PB + D ≤ LO + (vv * nJ + j) + k)
    (hx : ν (LO + (vv * nJ + j)) = x) (hy : ν (LO + (vv * nJ + j) + 1) = y)
    (hxS : x ≤ S) (hyS : y ≤ S) (hvS : vv + j + nJ ≤ S) :
    Sr2lnkrexG W S PB D ν sr2lnkrtEdEfE [vv, j, C, PB'] (if x < y then 1 else 0) 500 := by
  have hW : ∀ n : ℕ, n ≤ S → (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hSW
  have hl2 : 2 < [vv, j, C, PB'].length := by simp
  have r9 := sr2lnkrtEdRx_cx (W := W) (D := D) (ν := ν) (Cv := C) (k := 9) hl2 rfl (by omega)
    (hCo 9 (by omega)) h9 (hW _ (by omega)) hSW
  have r10 := sr2lnkrtEdRx_cx (W := W) (D := D) (ν := ν) (env := [vv, j, C, PB'] ++ [LO]) (Cv := C) (k := 10) (lC := 2)
    (by simp) (by rw [sr2lnkrexm_getD_left _ hl2]; rfl) (by omega) (hCo 10 (by omega)) h10
    (hW _ (by omega)) hSW
  set e2 := [vv, j, C, PB'] ++ [LO] ++ [nJ] with he2
  have V := fun (k y : ℕ) (hk : k < e2.length) (hy : e2.getD k 0 = y) (hyS : y ≤ S) =>
    vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e2) hk hy (hW y hyS)
  have hm : vv * nJ ≤ LO + (vv * nJ + j) := by omega
  have ga := add (V 4 LO (by simp [he2]) rfl (by omega))
    (add (mul (V 0 vv (by simp [he2]) rfl (by omega)) (V 5 nJ (by simp [he2]) rfl (by omega))
      (hW _ (by omega))) (V 1 j (by simp [he2]) rfl (by omega)) (hW _ (by omega)))
    (hW _ (by omega))
  set e3 := e2 ++ [LO + (vv * nJ + j)] with he3
  have gA := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e3) (k := 6)
    (by simp [he3, he2]) (y := LO + (vv * nJ + j)) (by simp [he3, he2]) (hW _ (by omega))
  have l1 := ldv gA (by omega) (hAo 0 (by omega)) hx (hW _ hxS)
  have l2 := ldv (add gA (c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e3) (n := 1)
    (hW 1 (by omega))) (hW _ (by omega))) hAS (hAo 1 (by omega)) hy (hW _ hyS)
  have h := lt l1 l2 (fun _ => c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e3) (n := 1)
    (hW 1 (by omega))) (fun _ => c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e3)
    (n := 0) (hW 0 (by omega)))
  have hall := lett r9 (lett r10 (lett ga h))
  exact hall.mono (by omega)

end Sr2lnkrexG

set_option maxHeartbeats 2000000 in
/-- **The donor flag procedure.** -/
theorem sr2lnkrtEdEf_meets {lim : Limits} {P : Program} {dp p iDiv iPow iLog PB D : ℕ}
    (hp : P[p]? = some (sr2lnkrexBody 4 3 iDiv iPow iLog sr2lnkrtEdEfE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {numR numI numJ w : ℕ}
    {inst : SrListInst numR numI numJ w} {vv j C LO x y : ℕ} {μ : ℕ → ℤ}
    (hD : 4 + sr2lnkrexDep sr2lnkrtEdEfE ≤ D) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : dp < lim.depth) (hv : vv < numR) (hj : j < numJ)
    (hCS : C + 10 < lim.space) (hCo : ∀ k < 11, C + k < PB ∨ PB + D ≤ C + k)
    (h9 : μ (C + 9) = LO) (h10 : μ (C + 10) = numJ)
    (hAS : LO + (vv * numJ + j) + 1 < PB)
    (hx : μ (LO + (vv * numJ + j)) = x) (hy : μ (LO + (vv * numJ + j) + 1) = y)
    (hxS : x ≤ lim.space) (hyS : y ≤ lim.space) (hvS : vv + j + numJ ≤ lim.space)
    (hne : (inst.L ⟨vv, hv⟩ ⟨j, hj⟩).Nonempty ↔ x < y) :
    Meets lim P p dp [(vv : ℤ), (j : ℤ), (C : ℤ), (PB : ℤ)] μ 550
      fun res μ' => res = (if sr2lnkrtEdEnEn inst vv j then 1 else 0) ∧
        ∀ a, ¬ (PB ≤ a ∧ a < PB + D) → μ' a = μ a := by
  have hout : ∀ a, a < PB ∨ PB + D ≤ a →
      sr2lnkrtEdIn PB ([vv, j, C, PB].map fun a : ℕ => (a : ℤ)) μ a = μ a := fun a ha =>
    sr2lnkrtEd_in_out (by
      simp only [List.length_map, List.length_cons, List.length_nil]
      have := sr2lnkrex_dep_pos sr2lnkrtEdEfE; omega)
  have hG := Sr2lnkrexG.sr2lnkrtEdEf (W := lim.word) (S := lim.space) (PB := PB) (D := D)
    (ν := sr2lnkrtEdIn PB ([vv, j, C, PB].map fun a : ℕ => (a : ℤ)) μ) (PB' := PB) hsw hCS hCo
    (by rw [hout _ (hCo 9 (by omega)), h9]) (by rw [hout _ (hCo 10 (by omega)), h10])
    (by omega) (fun k hk => Or.inl (by omega)) (by rw [hout _ (Or.inl (by omega)), hx])
    (by rw [hout _ (Or.inl (by omega)), hy]) hxS hyS hvS
  have hm := sr2lnkrtEdRx_meets hp hdiv hpow hlog (args := [vv, j, C, PB]) (μ := μ) rfl
    (by norm_num) rfl hD hsp hsw hd hG
  simp only [List.map_cons, List.map_nil] at hm
  refine hm.mono (by norm_num) fun res μ' ⟨h1, h2⟩ => ⟨?_, fun a ha => h2 a (by show a < PB ∨ PB + D ≤ a; omega)⟩
  rw [h1]
  unfold sr2lnkrtEdEnEn
  rw [dif_pos (show vv < numR ∧ j < numJ from ⟨hv, hj⟩)]
  by_cases hxy : x < y
  · simp [hxy, hne.2 hxy]
  · have : ¬ (inst.L ⟨vv, hv⟩ ⟨j, hj⟩).Nonempty := fun h => hxy (hne.1 h)
    simp [hxy, this]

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
# Nested kind RAM, edge writer: the prep of phase A (`ModSr2LayNestedKindRamEdPq`)

Prefix `sr2lnkrtEdPq`. **`sr2lnkrtEdPq_prep`**: the `prep` field of `Sr2lnkrtEdPlH`.
The prep is `sr2lnkrtEdRvQBody iE iF`, with the flag `sr2lnkrtEdEfE` and a staging fill of
`nWD = 3nB + 8` words (address `sr2lnkrtEdSgAE`, value `sr2lnkrtEdSvE`). Its invariants:
* `RdG μ'`: `μ'` agrees with the initial memory `μ0` on the read set `Rs` (the context
  record, the param block, the frame digits, the pool, the CSR offsets, the tag table, …);
* `RdD v j μ'`: `RdG μ'`, and the staging zone holds the staged words of `(v, j)`
  (`sr2lnkrtEdSvV … v (pool j) PA r` at `sr2lnkrtEdSgA DW DL nWD r`).
The prep writes only the block `Bk = [PB, PB + D)` and the staging zone `Zd`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The staging zone. -/
def sr2lnkrtEdPqZd (DW DL nB : ℕ) (a : ℕ) : Prop :=
  (DW ≤ a ∧ a < DW + 3 * nB) ∨ (DL ≤ a ∧ a < DL + 8)

/-- The global invariant: agreement with `μ0` on the read set. -/
def sr2lnkrtEdPqG (Rs : ℕ → Prop) (μ0 μ : ℕ → ℤ) : Prop := ∀ a, Rs a → μ a = μ0 a

/-- The donor invariant: the global one, and the staged words of `(v, j)`. -/
def sr2lnkrtEdPqD (Rs : ℕ → Prop) (μ0 : ℕ → ℤ) (DW DL nB : ℕ) (V : ℕ → ℕ → ℕ → ℕ)
    (v j : ℕ) (μ : ℕ → ℤ) : Prop :=
  sr2lnkrtEdPqG Rs μ0 μ ∧ ∀ r < 3 * nB + 8, μ (sr2lnkrtEdSgA DW DL (3 * nB + 8) r) = V v j r

set_option maxHeartbeats 8000000 in
/-- **The prep of phase A.** -/
theorem sr2lnkrtEdPq_prep {lim : Limits} {P : Program} {d iPrep iE iF iS iA iV iDiv iPow iLog : ℕ}
    (hp : P[iPrep]? = some (sr2lnkrtEdRvQBody iE iF))
    (hf : P[iF]? = some (sr2lnkrtEdRvFBody iS)) (hs : P[iS]? = some (sr2lnkrtEdRvSBody iA iV))
    {Tab Meta WF WO HY : List ℕ} {FV FA FT FF : Sr2lnkrexrF} {Λ : Sr2lnkrexrL}
    {mo C Pp t Kc FR nT nF nB POOL : ℕ} {ks dg : ℕ → ℕ} {X wm M Dm Wm Rm PA : ℕ}
    (hE : P[iE]? = some (sr2lnkrexBody 4 3 iDiv iPow iLog sr2lnkrtEdEfE))
    (hA : P[iA]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog sr2lnkrtEdSgAE))
    (hV : P[iV]? = some (sr2lnkrexBody 7 6 iDiv iPow iLog
      (sr2lnkrtEdSvE Tab Meta WF WO HY FV FA FT FF Λ mo)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {PB D DW DL LO : ℕ} {μ0 : ℕ → ℤ} {Rs : ℕ → Prop} {pool lo : ℕ → ℕ}
    (H : Sr2lnkrtEdSvH lim.word lim.space PB D μ0 Tab Meta WF WO HY FV FA FT FF Λ mo C Pp t Kc FR
      nT nF nB POOL ks dg X wm M Dm Wm Rm PA)
    (hDE : 4 + sr2lnkrexDep sr2lnkrtEdEfE ≤ D) (hDA : 7 + sr2lnkrexDep sr2lnkrtEdSgAE ≤ D)
    (hDV : 7 + sr2lnkrexDep (sr2lnkrtEdSvE Tab Meta WF WO HY FV FA FT FF Λ mo) ≤ D)
    (hsp : PB + D ≤ lim.space) (hd : d + 7 < lim.depth)
    -- the context record
    (hC0 : μ0 C = PB) (h9 : μ0 (C + 9) = LO) (h10 : μ0 (C + 10) = numJ)
    (h14 : μ0 (C + 14) = DW) (h15 : μ0 (C + 15) = DL) (h17 : μ0 (C + 17) = 3 * nB + 8)
    -- the staging zone
    (hDW : DW + (3 * nB + 8) ≤ lim.space) (hDL : DL + 8 ≤ lim.space)
    (hDd : DW + 3 * nB ≤ DL ∨ DL + 8 ≤ DW)
    (hZB : ∀ a, sr2lnkrtEdPqZd DW DL nB a → ¬ (PB ≤ a ∧ a < PB + D))
    -- the CSR offsets and the pool
    (hlo : ∀ idx ≤ numR * numJ, μ0 (LO + idx) = lo idx) (hloS : ∀ idx ≤ numR * numJ, lo idx ≤ lim.space)
    (hLOB : LO + numR * numJ < PB)
    (hne : ∀ v (hv : v < numR) j (hj : j < numJ),
      (inst.L ⟨v, hv⟩ ⟨j, hj⟩).Nonempty ↔ lo (v * numJ + j) < lo (v * numJ + j + 1))
    (hpool : ∀ j < numJ, μ0 (POOL + j) = pool j) (hpX : ∀ j < numJ, pool j ≤ X)
    (hPj : POOL + numJ ≤ lim.space) (hPo : ∀ j < numJ, POOL + j < PB ∨ PB + D ≤ POOL + j)
    (hRX : numR ≤ X + 1) (hRS : numR + numJ + numJ ≤ lim.space)
    -- the read set
    (hRsC : ∀ k < 18, Rs (C + k)) (hRsP : ∀ i < Λ.kOff + Λ.G + mo + 15, Rs (Pp + i))
    (hRsF : ∀ i < nB * (nT + nF), Rs (FR + i)) (hRsL : ∀ idx ≤ numR * numJ, Rs (LO + idx))
    (hRsO : ∀ j < numJ, Rs (POOL + j))
    (hRsB : ∀ a, Rs a → ¬ (PB ≤ a ∧ a < PB + D))
    (hRsZ : ∀ a, Rs a → ¬ sr2lnkrtEdPqZd DW DL nB a) :
    ∀ v < numR, ∀ j < numJ, ∀ μ : ℕ → ℤ, sr2lnkrtEdPqG Rs μ0 μ →
      Meets lim P iPrep (d + 3) [(v : ℤ), (j : ℤ), (C : ℤ)] μ
        (sr2lnkrtEdRvQT (3 * nB + 8) 550 580
          (sr2lnkrtEdSvT
            (sr2lnkrtEdW5T (sr2lnkrtEdW5TF FV Λ t Kc ks X wm) (sr2lnkrtEdW5TF FA Λ t Kc ks X wm)
              WF.length WO.length wm (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) nB)
            (sr2lnkrtEdStTxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FT.wl.length wm X
              (FA.bs Λ t Kc ks).prod)
            (sr2lnkrtEdStFxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FF.wl.length wm X
              (FA.bs Λ t Kc ks).prod HY.length)
            (sr2lnkrtEdStTgT (t * Λ.G * Kc * 5) FA.wl.length wm X (FA.bs Λ t Kc ks).prod)
            (sr2lnkrtEdSgPVT (t * Λ.G * Kc * FV.nk) FV.wl.length wm)
            (sr2lnkrexmLdT X (FV.bs Λ t Kc ks).prod) (sr2lnkrexmLdT X PA) (3 * nB + 8) + 80))
        fun r μ' => r = (if sr2lnkrtEdEnEn inst v j then 1 else 0) ∧
          (sr2lnkrtEdEnEn inst v j = true →
            sr2lnkrtEdPqD Rs μ0 DW DL nB
              (fun v j r => sr2lnkrtEdSvV Tab Meta WF WO HY FV FA FT FF Λ t Kc ks dg nT nF nB v
                (pool j) PA r) v j μ') ∧
          ∀ a, ¬ ((PB ≤ a ∧ a < PB + D) ∨ sr2lnkrtEdPqZd DW DL nB a) → μ' a = μ a := by
  intro vv hv j hj μ hG
  have hsw := H.pre.SW
  have hCo := H.Cout
  have hCS := H.CS
  set Bk : ℕ → Prop := fun a => PB ≤ a ∧ a < PB + D with hBk
  set Zd := sr2lnkrtEdPqZd DW DL nB with hZd
  -- the reads at a memory agreeing with `μ0` on `Rs`
  have rd : ∀ μ' : ℕ → ℤ, sr2lnkrtEdPqG Rs μ0 μ' → ∀ a, Rs a → μ' a = μ0 a := fun μ' h => h
  set Rd : (ℕ → ℤ) → Prop := fun μ' => sr2lnkrtEdPqG Rs μ0 μ' with hRd
  have hidx : vv * numJ + j + 1 ≤ numR * numJ := by
    have := Nat.mul_le_mul_right numJ (show vv + 1 ≤ numR by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hm := sr2lnkrtEdRvQ_meets (Bk := Bk) (d := d + 3) hp hf hs Rd Zd
    (sr2lnkrtEdSgA DW DL (3 * nB + 8))
    (fun r => (sr2lnkrtEdSvV Tab Meta WF WO HY FV FA FT FF Λ t Kc ks dg nT nF nB vv (pool j) PA r
      : ℤ)) (en := sr2lnkrtEdEnEn inst vv j) (nWD := 3 * nB + 8) (vv := vv) (j := j) (C := C)
    (PB := PB) (TE := 550) (TA := 580) (TV := sr2lnkrtEdSvT
            (sr2lnkrtEdW5T (sr2lnkrtEdW5TF FV Λ t Kc ks X wm) (sr2lnkrtEdW5TF FA Λ t Kc ks X wm)
              WF.length WO.length wm (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) nB)
            (sr2lnkrtEdStTxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FT.wl.length wm X
              (FA.bs Λ t Kc ks).prod)
            (sr2lnkrtEdStFxT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FF.wl.length wm X
              (FA.bs Λ t Kc ks).prod HY.length)
            (sr2lnkrtEdStTgT (t * Λ.G * Kc * 5) FA.wl.length wm X (FA.bs Λ t Kc ks).prod)
            (sr2lnkrtEdSgPVT (t * Λ.G * Kc * FV.nk) FV.wl.length wm)
            (sr2lnkrexmLdT X (FV.bs Λ t Kc ks).prod) (sr2lnkrexmLdT X PA) (3 * nB + 8) + 80) hG
    (fun μ1 μ2 h1 h12 a ha => by rw [h12 a (hRsB a ha) (hRsZ a ha), h1 a ha])
    (fun μ' h => ⟨by rw [h C (by simpa using hRsC 0 (by omega)), hC0],
      by rw [h _ (hRsC 17 (by omega)), h17]; push_cast; ring⟩)
    (fun μ' h => by
      have e := sr2lnkrtEdEf_meets (dp := d + 4) (inst := inst) (vv := vv) (j := j) (C := C)
        (LO := LO) (x := lo (vv * numJ + j)) (y := lo (vv * numJ + j + 1)) (μ := μ') hE hdiv
        hpow hlog hDE hsp hsw (by omega) hv hj (by omega) (fun k hk => hCo k (by omega))
        (by rw [h _ (hRsC 9 (by omega)), h9]) (by rw [h _ (hRsC 10 (by omega)), h10])
        (by omega) (by rw [h _ (hRsL _ (by omega)), hlo _ (by omega)])
        (by rw [show LO + (vv * numJ + j) + 1 = LO + (vv * numJ + j + 1) by omega,
          h _ (hRsL _ hidx), hlo _ hidx])
        (hloS _ (by omega)) (hloS _ hidx) (by omega) (hne vv hv j hj)
      exact e.mono le_rfl fun res μ'' ⟨e1, e2⟩ => ⟨e1, fun a ha => e2 a ha⟩)
    (fun _ r hr μ' h => sr2lnkrtEdSw_A_meets (dp := d + 3 + 3) hA hdiv hpow hlog hDA hsp hsw (by omega) hr hCS hCo
      (by rw [h _ (hRsC 14 (by omega)), h14]) (by rw [h _ (hRsC 15 (by omega)), h15])
      (by rw [h _ (hRsC 17 (by omega)), h17]; push_cast; ring) (by omega) hDL)
    (fun _ r hr μ' h => (sr2lnkrtEdSw_V_meets (dp := d + 3 + 3) (vv := vv) (j := j) (a := pool j) (x := 0) (c := 0)
      hV hdiv hpow hlog
      (H.congrZ (fun a => ¬ Rs a) (fun a _ hz => h a (not_not.1 hz))
        (fun k hk hz => hz (hRsC k hk)) (fun i hi hz => hz (hRsP i hi))
        (fun i hi hz => hz (hRsF i hi)))
      hDV hsp (by omega) hr (by omega) (hpX j hj) (by omega) (hPo j hj)
      (by rw [h _ (hRsO j hj), hpool j hj])).mono
      (by unfold sr2lnkrtEdSvT sr2lnkrtEdSvTI; omega) fun _ _ hh => hh)
    (fun r hr => sr2lnkrtEdSb_A_zone hr) (fun r hr => hZB _ (sr2lnkrtEdSb_A_zone hr))
    (fun r hr => by
      rcases sr2lnkrtEdSb_A_zone (DW := DW) (DL := DL) hr with h | h <;> omega)
    (fun r hr r' hr' h => sr2lnkrtEdSb_A_inj hDd hr hr' h)
    ⟨hRsB _ (by simpa using hRsC 0 (by omega)), hRsB _ (hRsC 17 (by omega))⟩ hCS hsw
    (by have := hDW; push_cast; omega) (by omega)
  refine hm.mono (by unfold sr2lnkrtEdRvQT; omega) fun r μ' ⟨e1, e2, e3⟩ => ⟨e1, fun hen =>
    ⟨fun a ha => by rw [e3 a (hRsB a ha) (hRsZ a ha), hG a ha], e2 hen⟩,
    fun a ha => e3 a (fun h => ha (Or.inl h)) (fun h => ha (Or.inr h))⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, edge writer: the read invariants of phase A (`ModSr2LayNestedKindRamEdPg`)

Prefix `sr2lnkrtEdPg`. The `rdG` and `rdD` fields of `Sr2lnkrtEdPlH` for the invariants
`sr2lnkrtEdPqG` / `sr2lnkrtEdPqD` of `sr2lnkrtEdPq_prep`: **`sr2lnkrtEdPg_rdG`**,
**`sr2lnkrtEdPg_rdD`** (the read set and the staging zone avoid the block and every record zone).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkrtEdPg_rdG {Rs Bk Zd : ℕ → Prop} {Z : ℕ → ℕ → Prop} {μ0 : ℕ → ℤ}
    (hRsB : ∀ a, Rs a → ¬ Bk a) (hRsZ : ∀ a, Rs a → ¬ Zd a) (hRsR : ∀ a, Rs a → ∀ c, ¬ Z c a) :
    ∀ μ' μ'' : ℕ → ℤ, sr2lnkrtEdPqG Rs μ0 μ' →
      (∀ a, ¬ (Bk a ∨ Zd a) → (∀ c, ¬ Z c a) → μ'' a = μ' a) → sr2lnkrtEdPqG Rs μ0 μ'' :=
  fun μ' μ'' h1 h12 a ha => by
    rw [h12 a (fun h => h.elim (hRsB a ha) (hRsZ a ha)) (hRsR a ha), h1 a ha]

theorem sr2lnkrtEdPg_rdD {Rs Bk : ℕ → Prop} {Z : ℕ → ℕ → Prop} {μ0 : ℕ → ℤ} {DW DL nB : ℕ}
    {V : ℕ → ℕ → ℕ → ℕ}
    (hRsB : ∀ a, Rs a → ¬ Bk a) (hRsR : ∀ a, Rs a → ∀ c, ¬ Z c a)
    (hZB : ∀ a, sr2lnkrtEdPqZd DW DL nB a → ¬ Bk a)
    (hZR : ∀ a, sr2lnkrtEdPqZd DW DL nB a → ∀ c, ¬ Z c a) :
    ∀ v j (μ' μ'' : ℕ → ℤ), sr2lnkrtEdPqD Rs μ0 DW DL nB V v j μ' →
      (∀ a, ¬ Bk a → (∀ c, ¬ Z c a) → μ'' a = μ' a) → sr2lnkrtEdPqD Rs μ0 DW DL nB V v j μ'' :=
  fun v j μ' μ'' ⟨h1, h2⟩ h12 => by
    refine ⟨fun a ha => by rw [h12 a (hRsB a ha) (hRsR a ha), h1 a ha], fun r hr => ?_⟩
    have hz := sr2lnkrtEdSb_A_zone (DW := DW) (DL := DL) hr
    rw [h12 _ (hZB _ hz) (hZR _ hz), h2 r hr]

end APSPResearch.Modular.SharedRows

end
end

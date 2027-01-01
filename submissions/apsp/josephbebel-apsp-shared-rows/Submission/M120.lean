module

public import Submission.M109
public import Submission.M110
public meta import Submission.M3
public import Submission.M51
public import Submission.M71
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
# W8 math: the mask adapter with an `h`-scaled table (`ModSr2MaskAdaptMath`)

Given a list instance `inst` at order `q = 2^w` and a Boolean mask on its table, take the dyadic
order `q' = h q` with `h = 2^s`, `s ≥ 1`. Send every key `e, l` to `h e, h l`, and store `h T i j`
at enabled table cells and `1` at disabled ones. Every sum of two scaled keys is divisible by `h`,
so no disabled cell can be hit (`1` is odd, `h q` is even), and at enabled cells
`h e + h l ≡ h T (mod h q)` iff `e + l ≡ T (mod q)`. Division by `h` recovers the original
residues. This also holds at `q = 1` (`w = 0`).

Main results:
* `sr2maInst` — the adapted instance at order `w + s` (caps unchanged).
* `sr2ma_mem_iff`, `sr2ma_sols_eq_map` — its solutions are exactly the scaled masked solutions.
* `sr2ma_card_eq` — the solution count `I` is preserved; `sr2ma_read_card_eq` — per read.
* `sr2ma_reduced_eq` — the reduced count at every order `w' + s` equals the masked reduced
  count at `w'`.
* `sr2ma_list_down` — a duplicate-free list of the adapted solutions, divided by `h`, is a
  duplicate-free list of the masked solutions.
* Root: `sr2maRootEyMask`, `sr2ma_root_masked_eq`, `sr2ma_root_card_le` (`I ≤ n² K`, so the
  five-word output fits in `5 n² K` cells).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators

/-! ## 1. Scaling residues by `h = 2^s` -/

/-- Multiply by `2^s`: `ZMod (2^w) → ZMod (2^(w+s))`, `d ↦ 2^s · d.val`. -/
def sr2maUp (s : ℕ) {w : ℕ} (d : ZMod (2 ^ w)) : ZMod (2 ^ (w + s)) :=
  ((2 ^ s * d.val : ℕ) : ZMod (2 ^ (w + s)))

/-- Divide by `2^s`: `ZMod (2^(w+s)) → ZMod (2^w)`, `d ↦ ⌊d.val / 2^s⌋`. -/
def sr2maDown (s : ℕ) {w : ℕ} (d : ZMod (2 ^ (w + s))) : ZMod (2 ^ w) :=
  ((d.val / 2 ^ s : ℕ) : ZMod (2 ^ w))

lemma sr2ma_natCast_eq_iff {m a b : ℕ} :
    ((a : ZMod (2 ^ m)) = (b : ZMod (2 ^ m))) ↔ a % 2 ^ m = b % 2 ^ m :=
  ZMod.natCast_eq_natCast_iff' a b (2 ^ m)

lemma sr2maUp_val (s : ℕ) {w : ℕ} (d : ZMod (2 ^ w)) : (sr2maUp s d).val = 2 ^ s * d.val := by
  unfold sr2maUp
  have hd : d.val < 2 ^ w := ZMod.val_lt d
  have hlt : 2 ^ s * d.val < 2 ^ (w + s) := by
    rw [pow_add, mul_comm (2 ^ w)]
    exact Nat.mul_lt_mul_of_pos_left hd (by positivity)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

lemma sr2maDown_val (s : ℕ) {w : ℕ} (d : ZMod (2 ^ (w + s))) :
    (sr2maDown s d).val = d.val / 2 ^ s := by
  unfold sr2maDown
  have hd : d.val < 2 ^ (w + s) := ZMod.val_lt d
  have hlt : d.val / 2 ^ s < 2 ^ w := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact hd
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

@[simp]
lemma sr2maDown_up (s : ℕ) {w : ℕ} (d : ZMod (2 ^ w)) : sr2maDown s (sr2maUp s d) = d := by
  apply ZMod.val_injective
  rw [sr2maDown_val, sr2maUp_val, Nat.mul_div_cancel_left _ (by positivity)]

lemma sr2maUp_injective (s : ℕ) {w : ℕ} : Function.Injective (@sr2maUp s w) :=
  Function.LeftInverse.injective (sr2maDown_up s)


/-- Scaled sums: `h a + h b = h c` at order `h q` iff `a + b = c` at order `q`. -/
lemma sr2maUp_add_eq_iff (s : ℕ) {w : ℕ} (a b c : ZMod (2 ^ w)) :
    sr2maUp s a + sr2maUp s b = sr2maUp s c ↔ a + b = c := by
  unfold sr2maUp
  rw [← Nat.cast_add, sr2ma_natCast_eq_iff, ← mul_add, pow_add, mul_comm (2 ^ w) (2 ^ s),
    Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
  constructor
  · intro h
    have h' : (a.val + b.val) % 2 ^ w = c.val % 2 ^ w := Nat.eq_of_mul_eq_mul_left (by positivity) h
    have := (sr2ma_natCast_eq_iff (m := w)).mpr h'
    simpa [Nat.cast_add, ZMod.natCast_zmod_val] using this
  · intro h
    have h' : ((a.val + b.val : ℕ) : ZMod (2 ^ w)) = ((c.val : ℕ) : ZMod (2 ^ w)) := by
      simpa [Nat.cast_add, ZMod.natCast_zmod_val] using h
    rw [(sr2ma_natCast_eq_iff (m := w)).mp h']

/-- A sum of two scaled residues never equals `1` (for `s ≥ 1`): it is even, `h q` is even. -/
lemma sr2maUp_add_ne_one {s : ℕ} (hs : 1 ≤ s) {w : ℕ} (a b : ZMod (2 ^ w)) :
    sr2maUp s a + sr2maUp s b ≠ 1 := by
  intro h
  unfold sr2maUp at h
  rw [← Nat.cast_add, ← Nat.cast_one, sr2ma_natCast_eq_iff] at h
  have h2 : 2 ∣ 2 ^ (w + s) := dvd_pow_self 2 (by omega)
  have hl := congrArg (· % 2) h
  simp only [Nat.mod_mod_of_dvd _ h2] at hl
  have hev : (2 ^ s * a.val + 2 ^ s * b.val) % 2 = 0 := by
    rw [← mul_add]
    exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _)
  omega

/-! ## 2. The adapted instance -/

variable {numR numI numJ w : ℕ}

/-- The scaling embedding `ZMod (2^w) ↪ ZMod (2^(w+s))`. -/
def sr2maEmb (s : ℕ) (w : ℕ) : ZMod (2 ^ w) ↪ ZMod (2 ^ (w + s)) :=
  ⟨sr2maUp s, sr2maUp_injective s⟩

/-- **The mask adapter** at order `h q = 2^(w+s)`: keys scaled by `h`, table `h T` at enabled
cells and `1` at disabled cells. Row caps are unchanged. -/
def sr2maInst (inst : SrListInst numR numI numJ w) (mask : Fin numI → Fin numJ → Bool) (s : ℕ) :
    SrListInst numR numI numJ (w + s) where
  T := fun i j => if mask i j then sr2maUp s (inst.T i j) else 1
  E := fun v i => (inst.E v i).map (sr2maEmb s w)
  L := fun v j => (inst.L v j).map (sr2maEmb s w)
  capA := inst.capA
  capB := inst.capB
  hcapA := fun v => by simpa only [Finset.card_map] using inst.hcapA v
  hcapB := fun v => by simpa only [Finset.card_map] using inst.hcapB v

lemma sr2ma_mem_E (inst : SrListInst numR numI numJ w) (mask : Fin numI → Fin numJ → Bool) (s : ℕ)
    (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ (w + s))) :
    d ∈ (sr2maInst inst mask s).E v i ↔ ∃ d₀ ∈ inst.E v i, sr2maUp s d₀ = d := by
  simp [sr2maInst, sr2maEmb]

lemma sr2ma_mem_L (inst : SrListInst numR numI numJ w) (mask : Fin numI → Fin numJ → Bool) (s : ℕ)
    (v : Fin numR) (j : Fin numJ) (l : ZMod (2 ^ (w + s))) :
    l ∈ (sr2maInst inst mask s).L v j ↔ ∃ l₀ ∈ inst.L v j, sr2maUp s l₀ = l := by
  simp [sr2maInst, sr2maEmb]

/-- Scale a solution's two residues. -/
def sr2maSolUp (s : ℕ) (t : SrSol numR numI numJ w) : SrSol numR numI numJ (w + s) :=
  ⟨t.v, t.i, sr2maUp s t.d, t.j, sr2maUp s t.l⟩

/-- Divide a solution's two residues by `h` (the emitted residues of the adapted solver). -/
def sr2maSolDown (s : ℕ) (u : SrSol numR numI numJ (w + s)) : SrSol numR numI numJ w :=
  ⟨u.v, u.i, sr2maDown s u.d, u.j, sr2maDown s u.l⟩

@[simp]
lemma sr2maSolDown_up (s : ℕ) (t : SrSol numR numI numJ w) : sr2maSolDown s (sr2maSolUp s t) = t := by
  cases t; simp [sr2maSolDown, sr2maSolUp]

lemma sr2maSolUp_injective (s : ℕ) : Function.Injective (@sr2maSolUp numR numI numJ w s) :=
  Function.LeftInverse.injective (sr2maSolDown_up s)

/-- **Exactness of the adapter**: `u` solves the adapted instance iff it is the scaled image of
a masked solution of `inst`. -/
theorem sr2ma_mem_iff {s : ℕ} (hs : 1 ≤ s) (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) (u : SrSol numR numI numJ (w + s)) :
    u ∈ srListSols (sr2maInst inst mask s) ↔
      ∃ t ∈ srListSolsMasked inst mask, sr2maSolUp s t = u := by
  obtain ⟨uv, ui, ud, uj, ul⟩ := u
  rw [mem_srListSols, sr2ma_mem_E, sr2ma_mem_L]
  constructor
  · rintro ⟨⟨d₀, hd₀, rfl⟩, ⟨l₀, hl₀, rfl⟩, hsum⟩
    have hT : (sr2maInst inst mask s).T ui uj =
        if mask ui uj then sr2maUp s (inst.T ui uj) else 1 := rfl
    by_cases hm : mask ui uj = true
    · rw [hT, if_pos hm, sr2maUp_add_eq_iff] at hsum
      refine ⟨⟨uv, ui, d₀, uj, l₀⟩, ?_, rfl⟩
      exact (mem_srListSolsMasked inst mask _).mpr ⟨hm, hd₀, hl₀, hsum⟩
    · rw [hT, if_neg hm] at hsum
      exact absurd hsum (sr2maUp_add_ne_one hs _ _)
  · rintro ⟨⟨tv, ti, td, tj, tl⟩, ht, hteq⟩
    simp only [sr2maSolUp, SrSol.mk.injEq] at hteq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hteq
    obtain ⟨hm, hd, hl, hsum⟩ := (mem_srListSolsMasked inst mask _).mp ht
    refine ⟨⟨td, hd, rfl⟩, ⟨tl, hl, rfl⟩, ?_⟩
    show sr2maUp s td + sr2maUp s tl =
      (if mask ti tj then sr2maUp s (inst.T ti tj) else 1)
    rw [if_pos hm, sr2maUp_add_eq_iff]; exact hsum

/-- The adapted solution set is the scaled image of the masked solution set. -/
theorem sr2ma_sols_eq_map {s : ℕ} (hs : 1 ≤ s) (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) :
    srListSols (sr2maInst inst mask s) =
      (srListSolsMasked inst mask).map ⟨sr2maSolUp s, sr2maSolUp_injective s⟩ := by
  ext u
  rw [sr2ma_mem_iff hs, Finset.mem_map]
  rfl

/-- **The solution count `I` is preserved.** -/
theorem sr2ma_card_eq {s : ℕ} (hs : 1 ≤ s) (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) :
    (srListSols (sr2maInst inst mask s)).card = (srListSolsMasked inst mask).card := by
  rw [sr2ma_sols_eq_map hs, Finset.card_map]

/-- Dividing an adapted solution by `h` gives a masked solution, and scaling it back is the
identity. -/
theorem sr2ma_down_mem {s : ℕ} (hs : 1 ≤ s) (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) {u : SrSol numR numI numJ (w + s)}
    (hu : u ∈ srListSols (sr2maInst inst mask s)) :
    sr2maSolDown s u ∈ srListSolsMasked inst mask ∧ sr2maSolUp s (sr2maSolDown s u) = u := by
  obtain ⟨t, ht, rfl⟩ := (sr2ma_mem_iff hs inst mask u).mp hu
  rw [sr2maSolDown_up]; exact ⟨ht, rfl⟩


/-- A duplicate-free list of the adapted solutions, divided by `h`, is a duplicate-free list of
the masked solutions of the same length. -/
theorem sr2ma_list_down {s : ℕ} (hs : 1 ≤ s) (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) {L : List (SrSol numR numI numJ (w + s))}
    (hnd : L.Nodup) (hcov : ∀ u, u ∈ L ↔ u ∈ srListSols (sr2maInst inst mask s)) :
    (L.map (sr2maSolDown s)).Nodup ∧
      (∀ t, t ∈ L.map (sr2maSolDown s) ↔ t ∈ srListSolsMasked inst mask) ∧
      (L.map (sr2maSolDown s)).length = L.length := by
  refine ⟨?_, ?_, List.length_map _⟩
  · refine hnd.map_on fun a ha b hb hab => ?_
    rw [← (sr2ma_down_mem hs inst mask ((hcov a).mp ha)).2,
      ← (sr2ma_down_mem hs inst mask ((hcov b).mp hb)).2, hab]
  · intro t
    rw [List.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact (sr2ma_down_mem hs inst mask ((hcov u).mp hu)).1
    · intro ht
      refine ⟨sr2maSolUp s t, (hcov _).mpr ((sr2ma_mem_iff hs inst mask _).mpr ⟨t, ht, rfl⟩), ?_⟩
      exact sr2maSolDown_up s t

/-! ## 3. Reduced orders -/





/-! ## 4. The root instance and the five-word output cap -/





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
# W8 RAM: the native mask adapter (`ModSr2MaskAdapt`)

Light-RAM realization of `sr2maInst` (`ModSr2MaskAdaptMath`). Given a valid `SrListCsr inst μ`
at order `2^w`, a mask in memory (cell `MASK + i·mI + j·mJ`, enabled iff it holds `1`), and
`h = 2^s` with `s ≥ 1`, `sr2maEncodeBody` rewrites the CSR **in place** into a valid
`SrListCsr (sr2maInst inst mask s) μ'` at order `2^(w+s)`:

1. table: `T[i,j] := h·T[i,j]` at enabled cells, `1` at disabled ones (the mask is read from the
   original memory before any counting);
2. `E_D[p] := h·E_D[p]` for `p < eOff numR`;
3. `L_VAL[p] := h·L_VAL[p]` for `p < lOff (numR·numJ)`.

Offsets and `E_I` are untouched. Time `O(numI·numJ + eTot + lTot)`.

At the root use `MASK = ey`, `mI = 1`, `mJ = n` (`sr2maMemMask_root`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Helpers -/

lemma sr2ma_gv_mul {lim : Limits} {σ : State} {e1 e2 : Expr} {a b : ℤ}
    (h1 : SrGives lim σ e1 a) (h2 : SrGives lim σ e2 b) (hb : |a * b| ≤ lim.word) :
    SrGives lim σ (e1 *' e2) (a * b) :=
  ⟨⟨h1.1, h2.1, by simp only [Op.eval, h1.2, h2.2]; exact hb⟩,
   by simp [Expr.val, Op.eval, h1.2, h2.2]⟩

/-- Memory after scaling the first `c` cells of `[B, B + c)` by `h`. -/
def sr2maScaled (μ : ℕ → ℤ) (h : ℤ) (B c : ℕ) : ℕ → ℤ :=
  fun a => if B ≤ a ∧ a < B + c then h * μ a else μ a

lemma sr2maScaled_zero (μ : ℕ → ℤ) (h : ℤ) (B : ℕ) : sr2maScaled μ h B 0 = μ := by
  funext a; simp only [sr2maScaled]; split_ifs with ha <;> [omega; rfl]

lemma sr2maScaled_succ (μ : ℕ → ℤ) (h : ℤ) (B c : ℕ) :
    Function.update (sr2maScaled μ h B c) (B + c) (h * μ (B + c)) = sr2maScaled μ h B (c + 1) := by
  funext a
  by_cases ha : a = B + c
  · subst ha; simp [sr2maScaled]
  · rw [Function.update_of_ne ha]; simp only [sr2maScaled]
    split_ifs with h1 h2 h2 <;> first | rfl | omega

/-! ## 2. Scaling a buffer in place -/

/-- Scale `[B, B + L)` in place by `h` (local `3`); locals `rb = B`, `rl = L`, counter `rc`. -/
def sr2maScaleStmt (rb rl rc : ℕ) : Stmt :=
  .set rc (k 0) ;;
  .while (v rc <' v rl)
    (.store (v rb +' v rc) (v 3 *' M (v rb +' v rc)) ;;
     .set rc (v rc +' k 1))

lemma sr2maScale_ends {lim : Limits} {P : Program} {d rb rl rc B L h : ℕ} {loc μ : ℕ → ℤ}
    (hrb : rb ≠ rc) (hrl : rl ≠ rc) (h3 : rc ≠ 3)
    (hB : loc rb = (B : ℤ)) (hL : loc rl = (L : ℤ)) (hh : loc 3 = (h : ℤ))
    (hval : ∀ p < L, 0 ≤ μ (B + p) ∧ (h : ℤ) * μ (B + p) ≤ lim.word)
    (hsp : B + L ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word) :
    Ends lim P d (sr2maScaleStmt rb rl rc) ⟨loc, μ⟩ (20 * L + 10) fun σ =>
      σ.loc = Function.update loc rc (L : ℤ) ∧ σ.mem = sr2maScaled μ h B L := by
  unfold sr2maScaleStmt
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let I (j : ℕ) (σ : State) : Prop :=
    j ≤ L ∧ σ.loc = Function.update loc rc (j : ℤ) ∧ σ.mem = sr2maScaled μ h B j
  refine Ends.whileConst I L 14 ⟨Nat.zero_le _, by simp, (sr2maScaled_zero μ h B).symm⟩
    ?_ ?_ (by simp only [Cond.cost, Expr.cost]; omega)
  · intro j ⟨locj, μj⟩ hj ⟨_, hlocj, hμj⟩
    dsimp only at hlocj hμj
    subst hlocj hμj
    have hc : Function.update loc rc (j : ℤ) rc = (j : ℤ) := by simp
    have hb : Function.update loc rc (j : ℤ) rb = (B : ℤ) := by
      rw [Function.update_of_ne hrb]; exact hB
    have hl : Function.update loc rc (j : ℤ) rl = (L : ℤ) := by
      rw [Function.update_of_ne hrl]; exact hL
    have h3' : Function.update loc rc (j : ℤ) 3 = (h : ℤ) := by
      rw [Function.update_of_ne (Ne.symm h3)]; exact hh
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hc, hl]; omega, ?_⟩
    have haddr : SrGives lim ⟨Function.update loc rc (j : ℤ), sr2maScaled μ h B j⟩
        (v rb +' v rc) ((B + j : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var hb) (sr_gv_var hc) (by omega)
    have hcell : sr2maScaled μ h B j (B + j) = μ (B + j) := by
      simp only [sr2maScaled]; split_ifs with h' <;> [omega; rfl]
    have hv := hval j hj
    have hval' : SrGives lim ⟨Function.update loc rc (j : ℤ), sr2maScaled μ h B j⟩
        (v 3 *' M (v rb +' v rc)) ((h : ℤ) * μ (B + j)) :=
      sr2ma_gv_mul (sr_gv_var h3') (sr_gv_load haddr (by omega) hcell)
        (by rw [abs_of_nonneg (mul_nonneg (by positivity) hv.1)]; exact hv.2)
    refine sr_storeThen (B + j) ((h : ℤ) * μ (B + j)) ?_ ⟨haddr, hval', by omega⟩ (by light_time)
    refine sr_set ((j + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var hc) (sr_gv_const (c := 1) hw1) (by omega)) (by light_time)
    refine ⟨by omega, by simp, ?_⟩
    exact sr2maScaled_succ μ h B j
  · intro ⟨locf, μf⟩ ⟨_, hlocf, hμf⟩
    dsimp only at hlocf hμf
    subst hlocf
    have hc : Function.update loc rc (L : ℤ) rc = (L : ℤ) := by simp
    have hl : Function.update loc rc (L : ℤ) rl = (L : ℤ) := by
      rw [Function.update_of_ne hrl]; exact hL
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hc, hl]; omega, rfl, hμf⟩

/-! ## 3. The table, in place -/

/-- New value of table cell `c = i·numJ + j`: `h·T` if the mask cell holds `1`, else `1`. -/
def sr2maTabNew (μ : ℕ → ℤ) (h : ℤ) (TT MASK mI mJ numJ c : ℕ) : ℤ :=
  if μ (MASK + c / numJ * mI + c % numJ * mJ) = 1 then h * μ (TT + c) else 1

/-- Memory after rewriting the first `c` table cells. -/
def sr2maTabMem (μ : ℕ → ℤ) (h : ℤ) (TT MASK mI mJ numJ c : ℕ) : ℕ → ℤ :=
  fun a => if TT ≤ a ∧ a < TT + c then sr2maTabNew μ h TT MASK mI mJ numJ (a - TT) else μ a

lemma sr2maTabMem_zero (μ : ℕ → ℤ) (h : ℤ) (TT MASK mI mJ numJ : ℕ) :
    sr2maTabMem μ h TT MASK mI mJ numJ 0 = μ := by
  funext a; simp only [sr2maTabMem]; split_ifs with ha <;> [omega; rfl]

lemma sr2maTabMem_succ (μ : ℕ → ℤ) (h : ℤ) (TT MASK mI mJ numJ c : ℕ) :
    Function.update (sr2maTabMem μ h TT MASK mI mJ numJ c) (TT + c)
        (sr2maTabNew μ h TT MASK mI mJ numJ c) = sr2maTabMem μ h TT MASK mI mJ numJ (c + 1) := by
  funext a
  by_cases ha : a = TT + c
  · subst ha; simp [sr2maTabMem]
  · rw [Function.update_of_ne ha]; simp only [sr2maTabMem]
    split_ifs with h1 h2 h2 <;> first | rfl | omega

/-- Rewrite the `numI × numJ` table at `TT` (local `4`) in place.
Locals: `1: numI`, `2: numJ`, `3: h`, `4: TT`, `5: MASK`, `6: mI`, `7: mJ`; scratch `12: i`, `13: j`. -/
def sr2maTableStmt : Stmt :=
  .set 12 (k 0) ;;
  .while (v 12 <' v 1)
    (.set 13 (k 0) ;;
     .while (v 13 <' v 2)
       (.ite (M (v 5 +' v 12 *' v 6 +' v 13 *' v 7) =' k 1)
          (.store (v 4 +' v 12 *' v 2 +' v 13) (v 3 *' M (v 4 +' v 12 *' v 2 +' v 13)))
          (.store (v 4 +' v 12 *' v 2 +' v 13) (k 1)) ;;
        .set 13 (v 13 +' k 1)) ;;
     .set 12 (v 12 +' k 1))

lemma sr2ma_cell_lt {numI numJ i j : ℕ} (hi : i < numI) (hj : j < numJ) :
    i * numJ + j < numI * numJ := by
  have : (i + 1) * numJ ≤ numI * numJ := Nat.mul_le_mul_right numJ hi
  rw [Nat.succ_mul] at this; omega

lemma sr2ma_cell_div {numJ i j : ℕ} (hj : j < numJ) : (i * numJ + j) / numJ = i := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]

lemma sr2ma_cell_mod {numJ i j : ℕ} (hj : j < numJ) : (i * numJ + j) % numJ = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

def sr2maTableSteps (numI numJ : ℕ) : ℕ := 40 * numI * numJ + 15 * numI + 10

set_option maxHeartbeats 1000000 in
lemma sr2maTable_ends {lim : Limits} {P : Program} {d numI numJ h TT MASK mI mJ : ℕ}
    {loc μ : ℕ → ℤ}
    (h1 : loc 1 = (numI : ℤ)) (h2 : loc 2 = (numJ : ℤ)) (h3 : loc 3 = (h : ℤ))
    (h4 : loc 4 = (TT : ℤ)) (h5 : loc 5 = (MASK : ℤ)) (h6 : loc 6 = (mI : ℤ))
    (h7 : loc 7 = (mJ : ℤ))
    (hTsp : TT + numI * numJ ≤ lim.space)
    (hMsp : ∀ i < numI, ∀ j < numJ, MASK + i * mI + j * mJ < lim.space)
    (hMout : ∀ i < numI, ∀ j < numJ,
      MASK + i * mI + j * mJ < TT ∨ TT + numI * numJ ≤ MASK + i * mI + j * mJ)
    (hTv : ∀ c < numI * numJ, 0 ≤ μ (TT + c) ∧ (h : ℤ) * μ (TT + c) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word) (hnI : (numI : ℤ) ≤ lim.word) :
    Ends lim P d sr2maTableStmt ⟨loc, μ⟩ (sr2maTableSteps numI numJ) fun σ =>
      (∀ r < 12, σ.loc r = loc r) ∧
      σ.mem = sr2maTabMem μ (h : ℤ) TT MASK mI mJ numJ (numI * numJ) := by
  unfold sr2maTableStmt sr2maTableSteps
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let I (i : ℕ) (σ : State) : Prop :=
    i ≤ numI ∧ (∀ r < 12, σ.loc r = loc r) ∧ σ.loc 12 = (i : ℤ) ∧
    σ.mem = sr2maTabMem μ (h : ℤ) TT MASK mI mJ numJ (i * numJ)
  refine Ends.whileConst I numI (39 * numJ + 10)
    ⟨Nat.zero_le _, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 12)], by simp,
      by simp [sr2maTabMem_zero]⟩ ?_ ?_ ?_
  · intro i ⟨loci, μi⟩ hi ⟨_, hloci, h12i, hμi⟩
    dsimp only at hloci h12i hμi
    have h1i : loci 1 = (numI : ℤ) := by rw [hloci 1 (by omega), h1]
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h12i, h1i]; omega, ?_⟩
    refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
    let J (j : ℕ) (σ : State) : Prop :=
      j ≤ numJ ∧ (∀ r < 12, σ.loc r = loc r) ∧ σ.loc 12 = (i : ℤ) ∧ σ.loc 13 = (j : ℤ) ∧
      σ.mem = sr2maTabMem μ (h : ℤ) TT MASK mI mJ numJ (i * numJ + j)
    refine sr_next (numJ * (3 + 1 + 35) + (3 + 1))
      (Ends.whileConst (Q := J numJ) J numJ 35
        ⟨Nat.zero_le _, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 13), hloci r hr],
          by simp [h12i], by simp, by simp [hμi]⟩ ?_ ?_ le_rfl)
      (by light_time) fun ⟨locf, μf⟩ ⟨_, hlocf, h12f, _, hμf⟩ => ?_
    · intro j ⟨locj, μj⟩ hj ⟨_, hlocj, h12j, h13j, hμj⟩
      dsimp only at hlocj h12j h13j hμj
      have h2j : locj 2 = (numJ : ℤ) := by rw [hlocj 2 (by omega), h2]
      have h3j : locj 3 = (h : ℤ) := by rw [hlocj 3 (by omega), h3]
      have h4j : locj 4 = (TT : ℤ) := by rw [hlocj 4 (by omega), h4]
      have h5j : locj 5 = (MASK : ℤ) := by rw [hlocj 5 (by omega), h5]
      have h6j : locj 6 = (mI : ℤ) := by rw [hlocj 6 (by omega), h6]
      have h7j : locj 7 = (mJ : ℤ) := by rw [hlocj 7 (by omega), h7]
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h13j, h2j]; omega, ?_⟩
      have hc := sr2ma_cell_lt hi hj
      have hmsp := hMsp i hi j hj
      have hmout := hMout i hi j hj
      have hmI : i * mI ≤ MASK + i * mI + j * mJ := by omega
      have hmJ : j * mJ ≤ MASK + i * mI + j * mJ := by omega
      have hiJ : i * numJ ≤ i * numJ + j := by omega
      set c := i * numJ + j with hcdef
      have hmaddr : SrGives lim ⟨locj, μj⟩ (v 5 +' v 12 *' v 6 +' v 13 *' v 7)
          ((MASK + i * mI + j * mJ : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_addN (sr_gv_var h5j) (sr_gv_mulN (sr_gv_var h12j) (sr_gv_var h6j)
          (by omega)) (by omega)) (sr_gv_mulN (sr_gv_var h13j) (sr_gv_var h7j) (by omega))
          (by omega)
      have hmval : μj (MASK + i * mI + j * mJ) = μ (MASK + i * mI + j * mJ) := by
        rw [hμj]; simp only [sr2maTabMem]; split_ifs with h' <;> [omega; rfl]
      have hmgv := sr_gv_load hmaddr hmsp hmval
      have htaddr : SrGives lim ⟨locj, μj⟩ (v 4 +' v 12 *' v 2 +' v 13) ((TT + c : ℕ) : ℤ) := by
        have := sr_gv_addN (sr_gv_addN (sr_gv_var h4j) (sr_gv_mulN (sr_gv_var h12j) (sr_gv_var h2j)
          (by omega)) (by omega)) (sr_gv_var h13j) (σ := ⟨locj, μj⟩) (lim := lim) (by omega)
        rwa [Nat.add_assoc] at this
      have htval : μj (TT + c) = μ (TT + c) := by
        rw [hμj]; simp only [sr2maTabMem]; split_ifs with h' <;> [omega; rfl]
      have hnew : sr2maTabNew μ (h : ℤ) TT MASK mI mJ numJ c =
          if μ (MASK + i * mI + j * mJ) = 1 then (h : ℤ) * μ (TT + c) else 1 := by
        simp only [sr2maTabNew, hcdef, sr2ma_cell_div hj, sr2ma_cell_mod hj]
      have hite : Ends lim P d
          (.ite (M (v 5 +' v 12 *' v 6 +' v 13 *' v 7) =' k 1)
            (.store (v 4 +' v 12 *' v 2 +' v 13) (v 3 *' M (v 4 +' v 12 *' v 2 +' v 13)))
            (.store (v 4 +' v 12 *' v 2 +' v 13) (k 1)))
          ⟨locj, μj⟩ 31 fun σ' => σ' = ⟨locj, Function.update μj (TT + c)
            (sr2maTabNew μ (h : ℤ) TT MASK mI mJ numJ c)⟩ := by
        refine Ends.ite 18 ⟨hmgv.1, by simp [Expr.Safe]; omega⟩ (fun hy => ?_) (fun hn => ?_)
          (by simp only [Cond.cost, Expr.cost]; omega)
        · have hy' : μ (MASK + i * mI + j * mJ) = 1 := by
            rw [Cond.Holds, hmgv.2] at hy; simpa [Expr.val] using hy
          have hv := hTv c hc
          refine sr_store (TT + c) ((h : ℤ) * μ (TT + c)) ?_ ⟨htaddr,
            sr2ma_gv_mul (sr_gv_var h3j) (sr_gv_load htaddr (by omega) htval)
              (by rw [abs_of_nonneg (mul_nonneg (by positivity) hv.1)]; exact hv.2), by omega⟩
            (by light_time)
          rw [hnew, if_pos hy']
        · have hn' : μ (MASK + i * mI + j * mJ) ≠ 1 := by
            rw [Cond.Holds, hmgv.2] at hn; simpa [Expr.val] using hn
          refine sr_store (TT + c) (1 : ℤ) ?_ ⟨htaddr, sr_gv_const (c := 1) hw1, by omega⟩
            (by light_time)
          rw [hnew, if_neg hn']
      refine sr_next 31 hite (by omega) fun σ' hσ' => ?_
      subst hσ'
      refine sr_set ((j + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var h13j) (sr_gv_const (c := 1) hw1) (by omega)) (by light_time)
      refine ⟨by omega, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 13), hlocj r hr],
        by simp [h12j], by simp, ?_⟩
      dsimp only
      rw [hμj, sr2maTabMem_succ, hcdef, Nat.add_assoc]
    · intro ⟨locf, μf⟩ hJ
      have ⟨_, hlocf, _, h13f, _⟩ := hJ
      dsimp only at hlocf h13f
      have h2f : locf 2 = (numJ : ℤ) := by rw [hlocf 2 (by omega), h2]
      exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h13f, h2f]; omega, hJ⟩
    · dsimp only at hlocf h12f hμf
      refine sr_set ((i + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var h12f) (sr_gv_const (c := 1) hw1) (by omega)) (by light_time)
      refine ⟨by omega, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 12), hlocf r hr],
        by simp, ?_⟩
      dsimp only
      rw [hμf, Nat.succ_mul]
  · intro ⟨locf, μf⟩ hI
    have ⟨_, hlocf, h12f, hμf⟩ := hI
    dsimp only at hlocf h12f hμf
    have h1f : locf 1 = (numI : ℤ) := by rw [hlocf 1 (by omega), h1]
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h12f, h1f]; omega, hlocf, hμf⟩
  · simp only [Cond.cost, Expr.cost]
    have : numI * (1 + 1 + 1 + 1 + (39 * numJ + 10)) = 39 * (numI * numJ) + 14 * numI := by ring
    have h40 : 40 * numI * numJ = 40 * (numI * numJ) := by ring
    omega

/-! ## 4. The in-place CSR adapter -/

/-- The mask in memory: cell `(i, j)` is enabled iff `μ (MASK + i·mI + j·mJ) = 1`. -/
def sr2maMemMask (μ : ℕ → ℤ) (MASK mI mJ : ℕ) {numI numJ : ℕ} : Fin numI → Fin numJ → Bool :=
  fun i j => decide (μ (MASK + i.val * mI + j.val * mJ) = 1)


/-- Disjointness of `[a, a + la)` and `[b, b + lb)`. -/
def sr2maDisj (a la b lb : ℕ) : Prop := a + la ≤ b ∨ b + lb ≤ a

/-- Layout of an in-place adaptation: bounds and disjointness of the three rewritten regions
(table, `E_D`, `L_VAL`) from each other, from the three read-only regions (`E_OFF`, `E_I`,
`L_OFF`), and of the mask cells from the table. -/
structure Sr2maLay {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (MASK mI mJ space : ℕ) : Prop where
  spT : csr.T_TAB + numI * numJ ≤ space
  spEO : csr.E_OFF + numR + 1 ≤ space
  spED : csr.E_D + csr.eOff numR ≤ space
  spLO : csr.L_OFF + numR * numJ + 1 ≤ space
  spLV : csr.L_VAL + csr.lOff (numR * numJ) ≤ space
  spM : ∀ i < numI, ∀ j < numJ, MASK + i * mI + j * mJ < space
  mOut : ∀ i < numI, ∀ j < numJ,
    MASK + i * mI + j * mJ < csr.T_TAB ∨ csr.T_TAB + numI * numJ ≤ MASK + i * mI + j * mJ
  dTE : sr2maDisj csr.T_TAB (numI * numJ) csr.E_D (csr.eOff numR)
  dTL : sr2maDisj csr.T_TAB (numI * numJ) csr.L_VAL (csr.lOff (numR * numJ))
  dEL : sr2maDisj csr.E_D (csr.eOff numR) csr.L_VAL (csr.lOff (numR * numJ))
  dTEO : sr2maDisj csr.T_TAB (numI * numJ) csr.E_OFF (numR + 1)
  dTEI : sr2maDisj csr.T_TAB (numI * numJ) csr.E_I (csr.eOff numR)
  dTLO : sr2maDisj csr.T_TAB (numI * numJ) csr.L_OFF (numR * numJ + 1)
  dEEO : sr2maDisj csr.E_D (csr.eOff numR) csr.E_OFF (numR + 1)
  dEEI : sr2maDisj csr.E_D (csr.eOff numR) csr.E_I (csr.eOff numR)
  dELO : sr2maDisj csr.E_D (csr.eOff numR) csr.L_OFF (numR * numJ + 1)
  dLEO : sr2maDisj csr.L_VAL (csr.lOff (numR * numJ)) csr.E_OFF (numR + 1)
  dLEI : sr2maDisj csr.L_VAL (csr.lOff (numR * numJ)) csr.E_I (csr.eOff numR)
  dLLO : sr2maDisj csr.L_VAL (csr.lOff (numR * numJ)) csr.L_OFF (numR * numJ + 1)

/-- **The native mask adapter** (in place). Arguments
`[numR, numI, numJ, h, T_TAB, MASK, mI, mJ, E_OFF, E_D, L_OFF, L_VAL]`; returns `0`. -/
def sr2maEncodeBody : Stmt :=
  sr2maTableStmt ;;
  .set 14 (M (v 8 +' v 0)) ;;
  sr2maScaleStmt 9 14 15 ;;
  .set 14 (M (v 10 +' v 0 *' v 2)) ;;
  sr2maScaleStmt 11 14 15 ;;
  .set 0 (k 0)

/-- Time of `sr2maEncodeBody`: `O(numI·numJ + numI + eTot + lTot)`. -/
def sr2maEncodeSteps (numI numJ eTot lTot : ℕ) : ℕ :=
  sr2maTableSteps numI numJ + 20 * eTot + 20 * lTot + 40

lemma sr2ma_lOff_mono {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ numR * numJ) :
    csr.lOff a ≤ csr.lOff b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (by omega) (by omega)) (csr.hlOff_mono b (by omega))

lemma sr2ma_slot_le {numR numJ : ℕ} {v j : ℕ} (hv : v < numR) (hj : j < numJ) :
    v * numJ + j + 1 ≤ numR * numJ := by
  have : (v + 1) * numJ ≤ numR * numJ := Nat.mul_le_mul_right numJ hv
  rw [Nat.succ_mul] at this; omega

lemma sr2ma_one_val {m : ℕ} (hm : 1 ≤ m) : ((1 : ZMod (2 ^ m)).val : ℤ) = 1 := by
  have h2 : 1 < 2 ^ m := Nat.one_lt_two_pow (by omega)
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h2]; rfl

/-- Pure part of the adapter: memory that agrees with `μ` outside the three rewritten regions and
holds the adapted values inside them carries a valid CSR of the adapted instance. -/
lemma sr2ma_build_csr {numR numI numJ w s MASK mI mJ space : ℕ}
    {inst : SrListInst numR numI numJ w} {μ μ3 : ℕ → ℤ} (csr : SrListCsr inst μ) (hs : 1 ≤ s)
    (hlay : Sr2maLay csr MASK mI mJ space)
    (hLv : ∀ p < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (hout : ∀ a, (a < csr.T_TAB ∨ csr.T_TAB + numI * numJ ≤ a) →
        (a < csr.E_D ∨ csr.E_D + csr.eOff numR ≤ a) →
        (a < csr.L_VAL ∨ csr.L_VAL + csr.lOff (numR * numJ) ≤ a) → μ3 a = μ a)
    (hTc : ∀ (i : Fin numI) (j : Fin numJ), μ3 (csr.T_TAB + i.val * numJ + j.val) =
        if μ (MASK + i.val * mI + j.val * mJ) = 1 then
          ((2 ^ s : ℕ) : ℤ) * μ (csr.T_TAB + i.val * numJ + j.val) else 1)
    (hEc : ∀ p < csr.eOff numR, μ3 (csr.E_D + p) = ((2 ^ s : ℕ) : ℤ) * μ (csr.E_D + p))
    (hLc : ∀ p < csr.lOff (numR * numJ), μ3 (csr.L_VAL + p) = ((2 ^ s : ℕ) : ℤ) * μ (csr.L_VAL + p)) :
    ∃ csr' : SrListCsr (sr2maInst inst (sr2maMemMask μ MASK mI mJ) s) μ3,
      csr'.T_TAB = csr.T_TAB ∧ csr'.E_OFF = csr.E_OFF ∧ csr'.E_I = csr.E_I ∧
      csr'.E_D = csr.E_D ∧ csr'.L_OFF = csr.L_OFF ∧ csr'.L_VAL = csr.L_VAL ∧
      csr'.eOff = csr.eOff ∧ csr'.lOff = csr.lOff := by
  have dTEO := hlay.dTEO; have dEEO := hlay.dEEO; have dLEO := hlay.dLEO
  have dTEI := hlay.dTEI; have dEEI := hlay.dEEI; have dLEI := hlay.dLEI
  have dTLO := hlay.dTLO; have dELO := hlay.dELO; have dLLO := hlay.dLLO
  unfold sr2maDisj at dTEO dEEO dLEO dTEI dEEI dLEI dTLO dELO dLLO
  have hLtot : ∀ (v : Fin numR) (j : Fin numJ) (p : ℕ),
      p < csr.lOff (v.val * numJ + j.val + 1) → p < csr.lOff (numR * numJ) := fun v j p hp =>
    lt_of_lt_of_le hp (sr2ma_lOff_mono csr (sr2ma_slot_le v.isLt j.isLt) le_rfl)
  have hEtot : ∀ (v : Fin numR) (p : ℕ), p < csr.eOff (v.val + 1) → p < csr.eOff numR := by
    intro v p hp
    have hmono : ∀ a b, a ≤ b → b ≤ numR → csr.eOff a ≤ csr.eOff b := by
      intro a b hab hb
      induction b with
      | zero => have : a = 0 := by omega
                subst this; exact le_rfl
      | succ b ih =>
        rcases Nat.eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · exact le_trans (ih (by omega) (by omega)) (csr.heOff_mono b (by omega))
    exact lt_of_lt_of_le hp (hmono _ _ (by have := v.isLt; omega) le_rfl)
  refine ⟨{ T_TAB := csr.T_TAB, E_OFF := csr.E_OFF, E_I := csr.E_I, E_D := csr.E_D,
            L_OFF := csr.L_OFF, L_VAL := csr.L_VAL, eOff := csr.eOff, eI := csr.eI,
            eD := fun p => sr2maUp s (csr.eD p), lOff := csr.lOff,
            hT := ?_, heOff_zero := csr.heOff_zero, heOff_mono := csr.heOff_mono,
            heOff_mem := ?_, he_mem := ?_, he_sound := ?_, he_nodup := ?_,
            he_complete := ?_, hlOff_zero := csr.hlOff_zero, hlOff_mono := csr.hlOff_mono,
            hlOff_mem := ?_, hl_len := ?_, hl_sorted := ?_, hl_mem_iff := ?_ },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro i j
    rw [hTc, csr.hT i j]
    show _ = (((if sr2maMemMask μ MASK mI mJ i j then sr2maUp s (inst.T i j) else 1 :
      ZMod (2 ^ (w + s)))).val : ℤ)
    by_cases hm : μ (MASK + i.val * mI + j.val * mJ) = 1
    · have hm' : sr2maMemMask μ MASK mI mJ i j = true := by simp [sr2maMemMask, hm]
      rw [if_pos hm, if_pos hm', sr2maUp_val]; push_cast; ring
    · have hm' : sr2maMemMask μ MASK mI mJ i j = false := by simp [sr2maMemMask, hm]
      rw [if_neg hm, hm']; simp only [Bool.false_eq_true, ↓reduceIte]
      exact (sr2ma_one_val (by omega)).symm
  · intro v hv
    rw [hout _ (by omega) (by omega) (by omega)]; exact csr.heOff_mem v hv
  · intro p hp
    refine ⟨?_, ?_⟩
    · rw [hout _ (by omega) (by omega) (by omega)]; exact (csr.he_mem p hp).1
    · rw [hEc p hp, (csr.he_mem p hp).2, sr2maUp_val]; push_cast; ring
  · intro v p h1 h2
    show sr2maUp s (csr.eD p) ∈ (inst.E v (csr.eI p)).map (sr2maEmb s w)
    exact Finset.mem_map_of_mem (sr2maEmb s w) (csr.he_sound v p h1 h2)
  · intro v p₁ p₂ h1 h2 h3 h4 hI hD
    exact csr.he_nodup v p₁ p₂ h1 h2 h3 h4 hI (sr2maUp_injective s hD)
  · intro v i d hd
    obtain ⟨d₀, hd₀, rfl⟩ := (sr2ma_mem_E inst _ s v i d).mp hd
    obtain ⟨p, h1, h2, h3, h4⟩ := csr.he_complete v i d₀ hd₀
    exact ⟨p, h1, h2, h3, by simp only [h4]⟩
  · intro idx hidx
    rw [hout _ (by omega) (by omega) (by omega)]; exact csr.hlOff_mem idx hidx
  · intro v j
    exact le_trans (csr.hl_len v j) (Nat.pow_le_pow_right (by norm_num) (by omega))
  · intro v j p₁ p₂ h1 h12 h2
    have hp2 := hLtot v j p₂ h2
    rw [hLc p₁ (by omega), hLc p₂ hp2]
    exact mul_lt_mul_of_pos_left (csr.hl_sorted v j p₁ p₂ h1 h12 h2) (by positivity)
  · intro v j l
    rw [sr2ma_mem_L]
    constructor
    · rintro ⟨l₀, hl₀, rfl⟩
      obtain ⟨p, h1, h2, hm⟩ := (csr.hl_mem_iff v j l₀).mp hl₀
      refine ⟨p, h1, h2, ?_⟩
      rw [hLc p (hLtot v j p h2), hm, sr2maUp_val]; push_cast; ring
    · rintro ⟨p, h1, h2, hm⟩
      have hp := hLtot v j p h2
      obtain ⟨hnn, hlt⟩ := hLv p hp
      have hlt' : (μ (csr.L_VAL + p)).toNat < 2 ^ w := by omega
      have hl0v : (((μ (csr.L_VAL + p)).toNat : ZMod (2 ^ w)).val : ℤ) = μ (csr.L_VAL + p) := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt', Int.toNat_of_nonneg hnn]
      refine ⟨((μ (csr.L_VAL + p)).toNat : ZMod (2 ^ w)),
        (csr.hl_mem_iff v j _).mpr ⟨p, h1, h2, hl0v.symm⟩, ZMod.val_injective _ ?_⟩
      rw [hLc p hp] at hm
      have : ((sr2maUp s ((μ (csr.L_VAL + p)).toNat : ZMod (2 ^ w))).val : ℤ) = (l.val : ℤ) := by
        rw [sr2maUp_val, ← hm]; push_cast; rw [hl0v]
      exact_mod_cast this

lemma sr2maTabMem_out {μ : ℕ → ℤ} {h : ℤ} {TT MASK mI mJ numJ c a : ℕ} (ha : a < TT ∨ TT + c ≤ a) :
    sr2maTabMem μ h TT MASK mI mJ numJ c a = μ a := by
  simp only [sr2maTabMem]; split_ifs with h' <;> [omega; rfl]

lemma sr2maTabMem_cell {μ : ℕ → ℤ} {h : ℤ} {TT MASK mI mJ numI numJ i j : ℕ}
    (hi : i < numI) (hj : j < numJ) :
    sr2maTabMem μ h TT MASK mI mJ numJ (numI * numJ) (TT + i * numJ + j) =
      if μ (MASK + i * mI + j * mJ) = 1 then h * μ (TT + i * numJ + j) else 1 := by
  have hc := sr2ma_cell_lt hi hj
  simp only [sr2maTabMem, sr2maTabNew]
  rw [if_pos (by omega), show TT + i * numJ + j - TT = i * numJ + j by omega,
    sr2ma_cell_div hj, sr2ma_cell_mod hj]
  simp only [Nat.add_assoc]

lemma sr2maScaled_out {μ : ℕ → ℤ} {h : ℤ} {B c a : ℕ} (ha : a < B ∨ B + c ≤ a) :
    sr2maScaled μ h B c a = μ a := by
  simp only [sr2maScaled]; split_ifs with h' <;> [omega; rfl]

lemma sr2maScaled_in {μ : ℕ → ℤ} {h : ℤ} {B c p : ℕ} (hp : p < c) :
    sr2maScaled μ h B c (B + p) = h * μ (B + p) := by
  simp only [sr2maScaled]; rw [if_pos (by omega)]

lemma sr2ma_csr_T_at {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {c : ℕ} (hc : c < numI * numJ) :
    0 ≤ μ (csr.T_TAB + c) ∧ μ (csr.T_TAB + c) < ((2 ^ w : ℕ) : ℤ) := by
  have hJ : 0 < numJ := by
    rcases Nat.eq_zero_or_pos numJ with h | h
    · rw [h, Nat.mul_zero] at hc; omega
    · exact h
  have hi : c / numJ < numI := by rw [Nat.div_lt_iff_lt_mul hJ]; exact hc
  have hj : c % numJ < numJ := Nat.mod_lt _ hJ
  have h := csr.hT ⟨c / numJ, hi⟩ ⟨c % numJ, hj⟩
  simp only at h
  rw [Nat.add_assoc, Nat.div_add_mod'] at h
  rw [h]
  have := ZMod.val_lt (inst.T ⟨c / numJ, hi⟩ ⟨c % numJ, hj⟩)
  constructor
  · positivity
  · exact_mod_cast this

lemma sr2ma_scale_word {lim : Limits} {w s : ℕ} {m : ℤ} (hm0 : 0 ≤ m) (h1 : m < ((2 ^ w : ℕ) : ℤ))
    (hwq : ((2 ^ (w + s) : ℕ) : ℤ) ≤ lim.word) : ((2 ^ s : ℕ) : ℤ) * m ≤ lim.word := by
  have h2s : ((2 ^ (w + s) : ℕ) : ℤ) = ((2 ^ s : ℕ) : ℤ) * ((2 ^ w : ℕ) : ℤ) := by
    push_cast; rw [pow_add, mul_comm]
  have hpos : (0 : ℤ) ≤ ((2 ^ s : ℕ) : ℤ) := by positivity
  nlinarith [hm0]

set_option maxHeartbeats 4000000 in
/-- **Native mask adapter.** `sr2maEncodeBody` turns a valid CSR of `inst` at order `2^w`, in
place, into a valid CSR of the adapted instance `sr2maInst inst mask s` at order `2^(w+s)`,
where `mask` is read from the original memory. Only the table, `E_D[0, eTot)` and
`L_VAL[0, lTot)` change. -/
theorem sr2maEncode_meets {lim : Limits} {P : Program} {p dd numR numI numJ w s MASK mI mJ : ℕ}
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (hp : P[p]? = some sr2maEncodeBody) (hs : 1 ≤ s)
    (hlay : Sr2maLay csr MASK mI mJ lim.space)
    (hLv : ∀ p < csr.lOff (numR * numJ),
      0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hwq : ((2 ^ (w + s) : ℕ) : ℤ) ≤ lim.word)
    (hnI : (numI : ℤ) ≤ lim.word) :
    Meets lim P p dd [(numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ s : ℕ) : ℤ), (csr.T_TAB : ℤ),
        (MASK : ℤ), (mI : ℤ), (mJ : ℤ), (csr.E_OFF : ℤ), (csr.E_D : ℤ), (csr.L_OFF : ℤ),
        (csr.L_VAL : ℤ)] μ
      (sr2maEncodeSteps numI numJ (csr.eOff numR) (csr.lOff (numR * numJ))) fun r μ' =>
      r = 0 ∧
      (∃ csr' : SrListCsr (sr2maInst inst (sr2maMemMask μ MASK mI mJ) s) μ',
        csr'.T_TAB = csr.T_TAB ∧ csr'.E_OFF = csr.E_OFF ∧ csr'.E_I = csr.E_I ∧
        csr'.E_D = csr.E_D ∧ csr'.L_OFF = csr.L_OFF ∧ csr'.L_VAL = csr.L_VAL ∧
        csr'.eOff = csr.eOff ∧ csr'.lOff = csr.lOff) ∧
      (∀ a, (a < csr.T_TAB ∨ csr.T_TAB + numI * numJ ≤ a) →
        (a < csr.E_D ∨ csr.E_D + csr.eOff numR ≤ a) →
        (a < csr.L_VAL ∨ csr.L_VAL + csr.lOff (numR * numJ) ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2maEncodeBody sr2maEncodeSteps
  have hw1 : (1 : ℤ) ≤ lim.word := by
    have : 1 ≤ 2 ^ (w + s) := Nat.one_le_two_pow; omega
  have hlay' := hlay
  obtain ⟨spT, spEO, spED, spLO, spLV, spM, mOut, dTE, dTL, dEL, dTEO, dTEI, dTLO, dEEO, dEEI,
    dELO, dLEO, dLEI, dLLO⟩ := hlay'
  unfold sr2maDisj at dTE dTL dEL dTEO dTEI dTLO dEEO dEEI dELO dLEO dLEI dLLO
  set eTot := csr.eOff numR with heTot
  set lTot := csr.lOff (numR * numJ) with hlTot
  set hh : ℕ := 2 ^ s with hhh
  set loc0 := frame [(numR : ℤ), (numI : ℤ), (numJ : ℤ), (hh : ℤ), (csr.T_TAB : ℤ),
        (MASK : ℤ), (mI : ℤ), (mJ : ℤ), (csr.E_OFF : ℤ), (csr.E_D : ℤ), (csr.L_OFF : ℤ),
        (csr.L_VAL : ℤ)] with hloc0
  have h0 : loc0 0 = (numR : ℤ) := by simp [loc0, frame]
  have h1 : loc0 1 = (numI : ℤ) := by simp [loc0, frame]
  have h2 : loc0 2 = (numJ : ℤ) := by simp [loc0, frame]
  have h3 : loc0 3 = (hh : ℤ) := by simp [loc0, frame]
  have h4 : loc0 4 = (csr.T_TAB : ℤ) := by simp [loc0, frame]
  have h5 : loc0 5 = (MASK : ℤ) := by simp [loc0, frame]
  have h6 : loc0 6 = (mI : ℤ) := by simp [loc0, frame]
  have h7 : loc0 7 = (mJ : ℤ) := by simp [loc0, frame]
  have h8 : loc0 8 = (csr.E_OFF : ℤ) := by simp [loc0, frame]
  have h9 : loc0 9 = (csr.E_D : ℤ) := by simp [loc0, frame]
  have h10 : loc0 10 = (csr.L_OFF : ℤ) := by simp [loc0, frame]
  have h11 : loc0 11 = (csr.L_VAL : ℤ) := by simp [loc0, frame]
  have hTv : ∀ c < numI * numJ, 0 ≤ μ (csr.T_TAB + c) ∧ (hh : ℤ) * μ (csr.T_TAB + c) ≤ lim.word :=
    fun c hc => ⟨(sr2ma_csr_T_at csr hc).1,
      sr2ma_scale_word (sr2ma_csr_T_at csr hc).1 (sr2ma_csr_T_at csr hc).2 hwq⟩
  refine sr_next (sr2maTableSteps numI numJ)
    (sr2maTable_ends h1 h2 h3 h4 h5 h6 h7 spT spM mOut hTv hsw hw1 hnI) (by omega)
    fun ⟨loc1, μ1⟩ ⟨hloc1, hμ1⟩ => ?_
  dsimp only at hloc1 hμ1
  have hμ1o : ∀ a, (a < csr.T_TAB ∨ csr.T_TAB + numI * numJ ≤ a) → μ1 a = μ a := fun a ha => by
    rw [hμ1]; exact sr2maTabMem_out ha
  -- eTot
  have hEO1 : μ1 (csr.E_OFF + numR) = ((eTot : ℕ) : ℤ) := by
    rw [hμ1o _ (by omega)]; exact csr.heOff_mem numR le_rfl
  have hl1 : ∀ r < 12, loc1 r = loc0 r := hloc1
  refine sr_setThen ((eTot : ℕ) : ℤ) ?_
    (sr_gv_load (sr_gv_addN (sr_gv_var (by rw [hl1 8 (by omega), h8]))
      (sr_gv_var (by rw [hl1 0 (by omega), h0])) (by omega)) (by omega) hEO1) (by light_time)
  have hval1 : ∀ p < eTot, 0 ≤ μ1 (csr.E_D + p) ∧ (hh : ℤ) * μ1 (csr.E_D + p) ≤ lim.word := by
    intro p hp
    rw [hμ1o _ (by omega), (csr.he_mem p hp).2]
    have := ZMod.val_lt (csr.eD p)
    exact ⟨by positivity, sr2ma_scale_word (by positivity) (by exact_mod_cast this) hwq⟩
  refine sr_next (20 * eTot + 10)
    (sr2maScale_ends (rb := 9) (rl := 14) (rc := 15) (by norm_num) (by norm_num) (by norm_num)
      (by rw [Function.update_of_ne (by norm_num), hl1 9 (by omega), h9]) (by simp)
      (by rw [Function.update_of_ne (by norm_num), hl1 3 (by omega), h3]) hval1 spED hsw hw1)
    (by light_time) fun ⟨loc2, μ2⟩ ⟨hloc2, hμ2⟩ => ?_
  dsimp only at hloc2 hμ2
  have hl2 : ∀ r < 12, loc2 r = loc0 r := fun r hr => by
    rw [hloc2, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hl1 r hr]
  have hμ2o : ∀ a, (a < csr.T_TAB ∨ csr.T_TAB + numI * numJ ≤ a) →
      (a < csr.E_D ∨ csr.E_D + eTot ≤ a) → μ2 a = μ a := fun a ha hb => by
    rw [hμ2, sr2maScaled_out hb, hμ1o a ha]
  -- lTot
  have hLO2 : μ2 (csr.L_OFF + numR * numJ) = ((lTot : ℕ) : ℤ) := by
    rw [hμ2o _ (by omega) (by omega)]; exact csr.hlOff_mem _ le_rfl
  refine sr_setThen ((lTot : ℕ) : ℤ) ?_
    (sr_gv_load (sr_gv_addN (sr_gv_var (by rw [hl2 10 (by omega), h10]))
      (sr_gv_mulN (sr_gv_var (by rw [hl2 0 (by omega), h0]))
        (sr_gv_var (by rw [hl2 2 (by omega), h2])) (by push_cast; nlinarith))
      (by omega)) (by omega) hLO2) (by light_time)
  have hval2 : ∀ p < lTot, 0 ≤ μ2 (csr.L_VAL + p) ∧ (hh : ℤ) * μ2 (csr.L_VAL + p) ≤ lim.word := by
    intro p hp
    rw [hμ2o _ (by omega) (by omega)]
    exact ⟨(hLv p hp).1, sr2ma_scale_word (hLv p hp).1 (hLv p hp).2 hwq⟩
  refine sr_next (20 * lTot + 10)
    (sr2maScale_ends (rb := 11) (rl := 14) (rc := 15) (by norm_num) (by norm_num) (by norm_num)
      (by rw [Function.update_of_ne (by norm_num), hl2 11 (by omega), h11]) (by simp)
      (by rw [Function.update_of_ne (by norm_num), hl2 3 (by omega), h3]) hval2 spLV hsw hw1)
    (by light_time) fun ⟨loc3, μ3⟩ ⟨_, hμ3⟩ => ?_
  dsimp only at hμ3
  refine Ends.setLast ?_ (by simp [Expr.Safe]; omega) (by light_time)
  have hout : ∀ a, (a < csr.T_TAB ∨ csr.T_TAB + numI * numJ ≤ a) →
      (a < csr.E_D ∨ csr.E_D + eTot ≤ a) → (a < csr.L_VAL ∨ csr.L_VAL + lTot ≤ a) →
      μ3 a = μ a := fun a ha hb hc => by
    rw [hμ3, sr2maScaled_out hc, hμ2o a ha hb]
  refine ⟨by simp [Expr.val], sr2ma_build_csr csr hs hlay hLv hout ?_ ?_ ?_, hout⟩
  · intro i j
    have hc := sr2ma_cell_lt i.isLt j.isLt
    dsimp only
    try rw [hμ3]
    rw [sr2maScaled_out (by omega), hμ2, sr2maScaled_out (by omega), hμ1,
      sr2maTabMem_cell i.isLt j.isLt]
  · intro p hp
    dsimp only
    try rw [hμ3]
    rw [sr2maScaled_out (by omega), hμ2, sr2maScaled_in hp, hμ1o _ (by omega)]
  · intro p hp
    dsimp only
    try rw [hμ3]
    rw [sr2maScaled_in hp, hμ2o _ (by omega) (by omega)]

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
# W8 RAM: dividing the emitted residues by `h` (`ModSr2MaskAdaptOut`)

The adapted solver (`ModSr2MaskAdapt`) emits five-word records `(v, i, h·d, j, h·l)` at order
`h q`. `sr2maDownBody` divides words 2 and 4 of every record by `h = 2^s` **in place**, with no
division instruction: it first writes a halving table `DIV[h·m] := m` for `m < q` (`O(q)` steps,
cells `[DIV, DIV + h q)`), then replaces each scaled word `x` by `DIV[x]` (`O(1)` per record).

Result: `Seg μ' SOLS ((L.map (sr2maSolDown s)).flatMap srSolWords)`, so with
`sr2ma_list_down`/`sr2ma_root_list_down` the output is an exact duplicate-free list of the masked
solutions at order `q` (at the root, of `srFilteredRootSols x w`, the input of the existing
decoder `srDecodeSolsToListTaskBody`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Divisibility of adapted solutions -/

lemma sr2ma_sol_dvd {numR numI numJ w s : ℕ} (hs : 1 ≤ s) {inst : SrListInst numR numI numJ w}
    {mask : Fin numI → Fin numJ → Bool} {u : SrSol numR numI numJ (w + s)}
    (hu : u ∈ srListSols (sr2maInst inst mask s)) : 2 ^ s ∣ u.d.val ∧ 2 ^ s ∣ u.l.val := by
  obtain ⟨t, -, rfl⟩ := (sr2ma_mem_iff hs inst mask u).mp hu
  simp only [sr2maSolUp, sr2maUp_val]
  exact ⟨Dvd.intro _ rfl, Dvd.intro _ rfl⟩

/-! ## 2. Record helpers (copies of private lemmas of `ModSrDirectDictBase`) -/

lemma sr2maOut_pointwise_to_seg {numR numI numJ w : ℕ} {μ : ℕ → ℤ} {base : ℕ}
    {L : List (SrSol numR numI numJ w)}
    (hpt : ∀ t (ht : t < L.length),
      let s := L[t]'ht
      μ (base + 5 * t) = (s.v.val : ℤ) ∧ μ (base + 5 * t + 1) = (s.i.val : ℤ) ∧
      μ (base + 5 * t + 2) = (s.d.val : ℤ) ∧ μ (base + 5 * t + 3) = (s.j.val : ℤ) ∧
      μ (base + 5 * t + 4) = (s.l.val : ℤ)) :
    Seg μ base (L.flatMap srSolWords) := by
  intro idx hidx
  have hlen : (L.flatMap srSolWords).length = 5 * L.length := srSolWords_flatMap_length L
  have hget : ∀ (M : List (SrSol numR numI numJ w)) (i : ℕ) (hi : i < (M.flatMap srSolWords).length),
      (M.flatMap srSolWords)[i]'hi =
        (srSolWords (M[i / 5]'(by rw [srSolWords_flatMap_length] at hi; omega)))[i % 5]'(by
          rw [srSolWords_length]; exact Nat.mod_lt _ (by omega)) := by
    intro M; induction M with
    | nil => intro i hi; simp at hi
    | cons s rest ih =>
      intro i hi
      simp only [List.flatMap_cons]
      by_cases hi5 : i < 5
      · rw [List.getElem_append_left (by rw [srSolWords_length]; exact hi5)]
        have hdiv : i / 5 = 0 := by omega
        have hmod : i % 5 = i := Nat.mod_eq_of_lt hi5
        simp [hdiv, hmod]
      · rw [List.getElem_append_right (by rw [srSolWords_length]; omega)]
        have hdiv : i / 5 = (i - 5) / 5 + 1 := by omega
        have hmod : i % 5 = (i - 5) % 5 := by omega
        simp only [srSolWords_length, hdiv, hmod, List.getElem_cons_succ]
        exact ih (i - 5) (by rw [srSolWords_flatMap_length] at hi ⊢; simp at hi; omega)
  rw [hget L idx hidx]
  have ht : idx / 5 < L.length := by omega
  have hp := hpt (idx / 5) ht
  have hmod : idx % 5 = 0 ∨ idx % 5 = 1 ∨ idx % 5 = 2 ∨ idx % 5 = 3 ∨ idx % 5 = 4 := by omega
  rcases hmod with h | h | h | h | h
  · rw [show base + idx = base + 5 * (idx / 5) by omega]; simp [h, srSolWords, hp.1]
  · rw [show base + idx = base + 5 * (idx / 5) + 1 by omega]; simp [h, srSolWords, hp.2.1]
  · rw [show base + idx = base + 5 * (idx / 5) + 2 by omega]; simp [h, srSolWords, hp.2.2.1]
  · rw [show base + idx = base + 5 * (idx / 5) + 3 by omega]; simp [h, srSolWords, hp.2.2.2.1]
  · rw [show base + idx = base + 5 * (idx / 5) + 4 by omega]; simp [h, srSolWords, hp.2.2.2.2]

lemma sr2maOut_seg_to_pointwise {numR numI numJ w : ℕ} {μ : ℕ → ℤ} {base : ℕ}
    {L : List (SrSol numR numI numJ w)} (hseg : Seg μ base (L.flatMap srSolWords)) :
    ∀ t (ht : t < L.length),
      let s := L[t]'ht
      μ (base + 5 * t) = (s.v.val : ℤ) ∧ μ (base + 5 * t + 1) = (s.i.val : ℤ) ∧
      μ (base + 5 * t + 2) = (s.d.val : ℤ) ∧ μ (base + 5 * t + 3) = (s.j.val : ℤ) ∧
      μ (base + 5 * t + 4) = (s.l.val : ℤ) := by
  have hget : ∀ (M : List (SrSol numR numI numJ w)) (t r : ℕ) (ht : t < M.length) (hr : r < 5),
      (M.flatMap srSolWords)[5 * t + r]'(by rw [srSolWords_flatMap_length]; omega) =
        (srSolWords (M[t]'ht))[r]'(by rw [srSolWords_length]; exact hr) := by
    intro M; induction M with
    | nil => intro t _ ht; simp at ht
    | cons s rest ih =>
      intro t r ht hr
      cases t with
      | zero =>
        simp only [Nat.mul_zero, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [srSolWords_length]; exact hr)]
      | succ t' =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [srSolWords_length]; omega)]
        simp only [srSolWords_length, show 5 * (t' + 1) + r - 5 = 5 * t' + r by omega]
        exact ih t' r (by simpa using ht) hr
  intro t ht
  have hlen := srSolWords_flatMap_length L
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := hseg (5 * t + 0) (by omega); rw [hget L t 0 ht (by omega)] at this; simpa [srSolWords] using this
  · have := hseg (5 * t + 1) (by omega); rw [hget L t 1 ht (by omega)] at this; simpa [srSolWords, add_assoc] using this
  · have := hseg (5 * t + 2) (by omega); rw [hget L t 2 ht (by omega)] at this; simpa [srSolWords, add_assoc] using this
  · have := hseg (5 * t + 3) (by omega); rw [hget L t 3 ht (by omega)] at this; simpa [srSolWords, add_assoc] using this
  · have := hseg (5 * t + 4) (by omega); rw [hget L t 4 ht (by omega)] at this; simpa [srSolWords, add_assoc] using this

/-! ## 3. Memory shapes -/

/-- After writing the halving table for `m < c`: `DIV[h·m] = m`. -/
def sr2maDivMem (μ : ℕ → ℤ) (DIV h c : ℕ) : ℕ → ℤ :=
  fun a => if DIV ≤ a ∧ (a - DIV) % h = 0 ∧ (a - DIV) / h < c then (((a - DIV) / h : ℕ) : ℤ) else μ a

lemma sr2maDivMem_zero (μ : ℕ → ℤ) (DIV h : ℕ) : sr2maDivMem μ DIV h 0 = μ := by
  funext a; simp only [sr2maDivMem]; split_ifs with ha
  · exact absurd ha.2.2 (Nat.not_lt_zero _)
  · rfl

lemma sr2maDivMem_succ (μ : ℕ → ℤ) (DIV h c : ℕ) (hh : 0 < h) :
    Function.update (sr2maDivMem μ DIV h c) (DIV + h * c) (c : ℤ) = sr2maDivMem μ DIV h (c + 1) := by
  funext a
  by_cases ha : a = DIV + h * c
  · subst ha
    have h1 : (DIV + h * c - DIV) % h = 0 := by simp
    have h2 : (DIV + h * c - DIV) / h = c := by simp [Nat.mul_div_cancel_left _ hh]
    simp only [Function.update_self, sr2maDivMem, h1, h2]; simp
  · rw [Function.update_of_ne ha]; simp only [sr2maDivMem]
    by_cases hD : DIV ≤ a
    · by_cases hm : (a - DIV) % h = 0
      · have hq : a - DIV = h * ((a - DIV) / h) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)).symm
        have hne : (a - DIV) / h ≠ c := by
          intro he; apply ha; rw [he] at hq; omega
        split_ifs <;> first | rfl | omega
      · split_ifs <;> first | rfl | omega
    · split_ifs <;> first | rfl | omega

lemma sr2maDivMem_out {μ : ℕ → ℤ} {DIV h c a : ℕ} (hh : 0 < h) (ha : a < DIV ∨ DIV + h * c ≤ a) :
    sr2maDivMem μ DIV h c a = μ a := by
  simp only [sr2maDivMem]
  split_ifs with h1
  · exfalso
    rcases ha with ha | ha
    · omega
    · have := (Nat.div_lt_iff_lt_mul hh).mp h1.2.2; rw [mul_comm] at this; omega
  · rfl

lemma sr2maDivMem_at {μ : ℕ → ℤ} {DIV h c x : ℕ} (hh : 0 < h) (hdvd : h ∣ x) (hx : x < h * c) :
    sr2maDivMem μ DIV h c (DIV + x) = ((x / h : ℕ) : ℤ) := by
  simp only [sr2maDivMem, Nat.add_sub_cancel_left]
  rw [if_pos ⟨by omega, Nat.mod_eq_zero_of_dvd hdvd, (Nat.div_lt_iff_lt_mul hh).mpr (by rw [mul_comm]; exact hx)⟩]

/-- After dividing words `2, 4` of the first `k` records by `h`. -/
def sr2maRecMem (μ : ℕ → ℤ) (SOLS : ℕ) (h : ℤ) (k : ℕ) : ℕ → ℤ :=
  fun a => if SOLS ≤ a ∧ a < SOLS + 5 * k ∧ ((a - SOLS) % 5 = 2 ∨ (a - SOLS) % 5 = 4)
    then μ a / h else μ a

lemma sr2maRecMem_zero (μ : ℕ → ℤ) (SOLS : ℕ) (h : ℤ) : sr2maRecMem μ SOLS h 0 = μ := by
  funext a; simp only [sr2maRecMem]; split_ifs with ha <;> [omega; rfl]

lemma sr2maRecMem_succ (μ : ℕ → ℤ) (SOLS : ℕ) (h : ℤ) (k : ℕ) :
    Function.update (Function.update (sr2maRecMem μ SOLS h k) (SOLS + 5 * k + 2)
        (μ (SOLS + 5 * k + 2) / h)) (SOLS + 5 * k + 4) (μ (SOLS + 5 * k + 4) / h) =
      sr2maRecMem μ SOLS h (k + 1) := by
  funext a
  by_cases h4 : a = SOLS + 5 * k + 4
  · subst h4; simp only [Function.update_self, sr2maRecMem]
    rw [if_pos (by omega)]
  · rw [Function.update_of_ne h4]
    by_cases h2 : a = SOLS + 5 * k + 2
    · subst h2; simp only [Function.update_self, sr2maRecMem]
      rw [if_pos (by omega)]
    · rw [Function.update_of_ne h2]; simp only [sr2maRecMem]
      split_ifs with h5 h6 h6 <;> first | rfl | omega

lemma sr2maRecMem_out {μ : ℕ → ℤ} {SOLS : ℕ} {h : ℤ} {k a : ℕ}
    (ha : a < SOLS ∨ SOLS + 5 * k ≤ a) : sr2maRecMem μ SOLS h k a = μ a := by
  simp only [sr2maRecMem]; split_ifs with h' <;> [omega; rfl]

/-! ## 4. The output pass -/

/-- **Divide the emitted residues by `h`**, in place. Arguments `[SOLS, nSols, h, q, DIV]`;
returns `nSols`. Locals: scratch `5: h·m`, `6: m`, `7: t`, `8: record base`. -/
def sr2maDownBody : Stmt :=
  .set 5 (k 0) ;;
  .set 6 (k 0) ;;
  .while (v 6 <' v 3)
    (.store (v 4 +' v 5) (v 6) ;;
     .set 5 (v 5 +' v 2) ;;
     .set 6 (v 6 +' k 1)) ;;
  .set 7 (k 0) ;;
  .while (v 7 <' v 1)
    (.set 8 (v 0 +' k 5 *' v 7) ;;
     .store (v 8 +' k 2) (M (v 4 +' M (v 8 +' k 2))) ;;
     .store (v 8 +' k 4) (M (v 4 +' M (v 8 +' k 4))) ;;
     .set 7 (v 7 +' k 1)) ;;
  .set 0 (v 1)

/-- Time of `sr2maDownBody`: `O(q + nSols)`. -/
def sr2maDownSteps (q nSols : ℕ) : ℕ := 20 * q + 40 * nSols + 20

set_option maxHeartbeats 4000000 in
/-- **Output pass of the adapter.** Records of the adapted instance (residues divisible by `h`)
become the records of the original instance (residues divided by `h`). Only the record words
and the table `[DIV, DIV + h q)` change. -/
theorem sr2maDown_meets {lim : Limits} {P : Program} {p dd numR numI numJ w s SOLS DIV : ℕ}
    {μ : ℕ → ℤ} {L : List (SrSol numR numI numJ (w + s))}
    (hp : P[p]? = some sr2maDownBody)
    (hseg : Seg μ SOLS (L.flatMap srSolWords))
    (hdvd : ∀ u ∈ L, 2 ^ s ∣ u.d.val ∧ 2 ^ s ∣ u.l.val)
    (hspS : SOLS + 5 * L.length ≤ lim.space) (hspD : DIV + 2 ^ (w + s) ≤ lim.space)
    (hdisj : SOLS + 5 * L.length ≤ DIV ∨ DIV + 2 ^ (w + s) ≤ SOLS)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (5 : ℤ) ≤ lim.word) :
    Meets lim P p dd [(SOLS : ℤ), (L.length : ℤ), ((2 ^ s : ℕ) : ℤ), ((2 ^ w : ℕ) : ℤ), (DIV : ℤ)] μ
      (sr2maDownSteps (2 ^ w) L.length) fun r μ' =>
      r = (L.length : ℤ) ∧ Seg μ' SOLS ((L.map (sr2maSolDown s)).flatMap srSolWords) ∧
      ∀ a, (a < SOLS ∨ SOLS + 5 * L.length ≤ a) → (a < DIV ∨ DIV + 2 ^ (w + s) ≤ a) →
        μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2maDownBody sr2maDownSteps
  set H : ℕ := 2 ^ s with hH
  set Q : ℕ := 2 ^ w with hQ
  set n := L.length with hn
  have hHQ : 2 ^ (w + s) = H * Q := by rw [hH, hQ, pow_add, mul_comm]
  rw [hHQ] at hspD hdisj ⊢
  have hHpos : 0 < H := by positivity
  have hQpos : 0 < Q := by positivity
  have hHle : H ≤ H * Q := Nat.le_mul_of_pos_right H hQpos
  have hQle : Q ≤ H * Q := Nat.le_mul_of_pos_left Q hHpos
  set loc0 := frame [(SOLS : ℤ), (n : ℤ), (H : ℤ), (Q : ℤ), (DIV : ℤ)] with hloc0
  have h0 : loc0 0 = (SOLS : ℤ) := by simp [loc0, frame]
  have h1 : loc0 1 = (n : ℤ) := by simp [loc0, frame]
  have h2 : loc0 2 = (H : ℤ) := by simp [loc0, frame]
  have h3 : loc0 3 = (Q : ℤ) := by simp [loc0, frame]
  have h4 : loc0 4 = (DIV : ℤ) := by simp [loc0, frame]
  have hpt := sr2maOut_seg_to_pointwise hseg
  -- phase 1: the halving table
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let I (c : ℕ) (σ : State) : Prop :=
    c ≤ Q ∧ (∀ r < 5, σ.loc r = loc0 r) ∧ σ.loc 5 = ((H * c : ℕ) : ℤ) ∧ σ.loc 6 = (c : ℤ) ∧
      σ.mem = sr2maDivMem μ DIV H c
  refine sr_next (Q * (3 + 1 + 13) + (3 + 1))
    (Ends.whileConst (Q := I Q) I Q 13
      ⟨Nat.zero_le _, fun r hr => by
          simp [Function.update_of_ne (by omega : r ≠ 6), Function.update_of_ne (by omega : r ≠ 5)],
        by simp, by simp, (sr2maDivMem_zero μ DIV H).symm⟩ ?_ ?_ le_rfl)
    (by light_time) fun ⟨locA, μA⟩ ⟨_, hlocA, _, _, hμA⟩ => ?_
  · intro c ⟨locc, μc⟩ hc ⟨_, hlocc, h5c, h6c, hμc⟩
    dsimp only at hlocc h5c h6c hμc
    have h2c : locc 2 = (H : ℤ) := by rw [hlocc 2 (by omega), h2]
    have h3c : locc 3 = (Q : ℤ) := by rw [hlocc 3 (by omega), h3]
    have h4c : locc 4 = (DIV : ℤ) := by rw [hlocc 4 (by omega), h4]
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h6c, h3c]; omega, ?_⟩
    have hHc : H * (c + 1) ≤ H * Q := Nat.mul_le_mul_left H hc
    rw [Nat.mul_succ] at hHc
    refine sr_storeThen (DIV + H * c) (c : ℤ) ?_
      ⟨sr_gv_addN (sr_gv_var h4c) (sr_gv_var h5c) (by omega), sr_gv_var h6c, by omega⟩
      (by light_time)
    refine sr_setThen ((H * (c + 1) : ℕ) : ℤ) ?_
      (by rw [Nat.mul_succ]; exact sr_gv_addN (sr_gv_var h5c) (sr_gv_var h2c) (by omega))
      (by light_time)
    refine sr_set ((c + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var (by simp [h6c])) (sr_gv_const (c := 1) (by omega)) (by omega))
      (by light_time)
    refine ⟨by omega, fun r hr => by
        simp [Function.update_of_ne (by omega : r ≠ 6), Function.update_of_ne (by omega : r ≠ 5),
          hlocc r hr], by simp, by simp, ?_⟩
    dsimp only
    rw [hμc, sr2maDivMem_succ μ DIV H c hHpos]
  · intro ⟨locf, μf⟩ hI
    have ⟨_, hlocf, _, h6f, _⟩ := hI
    dsimp only at hlocf h6f
    have h3f : locf 3 = (Q : ℤ) := by rw [hlocf 3 (by omega), h3]
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h6f, h3f]; omega, hI⟩
  -- phase 2: the records
  dsimp only at hlocA hμA
  set μ0 := sr2maDivMem μ DIV H Q with hμ0
  have hμ0o : ∀ a, (a < DIV ∨ DIV + H * Q ≤ a) → μ0 a = μ a := fun a ha =>
    sr2maDivMem_out hHpos ha
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let J (t : ℕ) (σ : State) : Prop :=
    t ≤ n ∧ (∀ r < 5, σ.loc r = loc0 r) ∧ σ.loc 7 = (t : ℤ) ∧
      σ.mem = sr2maRecMem μ0 SOLS (H : ℤ) t
  refine sr_next (n * (3 + 1 + 32) + (3 + 1))
    (Ends.whileConst (Q := J n) J n 32
      ⟨Nat.zero_le _, fun r hr => by
          simp [Function.update_of_ne (by omega : r ≠ 7), hlocA r hr], by simp,
        by rw [hμA, sr2maRecMem_zero]⟩ ?_ ?_ le_rfl)
    (by light_time) fun ⟨locB, μB⟩ ⟨_, hlocB, _, hμB⟩ => ?_
  · intro t ⟨loct, μt⟩ ht ⟨_, hloct, h7t, hμt⟩
    dsimp only at hloct h7t hμt
    have h0t : loct 0 = (SOLS : ℤ) := by rw [hloct 0 (by omega), h0]
    have h1t : loct 1 = (n : ℤ) := by rw [hloct 1 (by omega), h1]
    have h4t : loct 4 = (DIV : ℤ) := by rw [hloct 4 (by omega), h4]
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h7t, h1t]; omega, ?_⟩
    have hrec := hpt t ht
    set u := L[t]'ht with hu
    have hud := (hdvd u (List.getElem_mem ht)).1
    have hul := (hdvd u (List.getElem_mem ht)).2
    have hdlt : u.d.val < H * Q := by rw [← hHQ]; exact ZMod.val_lt u.d
    have hllt : u.l.val < H * Q := by rw [← hHQ]; exact ZMod.val_lt u.l
    have h5t : 5 * t + 5 ≤ 5 * n := by omega
    refine sr_setThen ((SOLS + 5 * t : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var h0t) (sr_gv_mulN (sr_gv_const (c := 5) hw1) (sr_gv_var h7t)
        (by omega)) (by omega)) (by light_time)
    set l1 := Function.update loct 8 ((SOLS + 5 * t : ℕ) : ℤ)
    have h8 : l1 8 = ((SOLS + 5 * t : ℕ) : ℤ) := by simp [l1]
    have h4' : l1 4 = (DIV : ℤ) := by simp [l1, h4t]
    -- word 2
    have ha2 : SrGives lim ⟨l1, μt⟩ (v 8 +' k 2) ((SOLS + 5 * t + 2 : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var h8) (sr_gv_const (c := 2) (by omega)) (by omega)
    have hm2 : μt (SOLS + 5 * t + 2) = (u.d.val : ℤ) := by
      rw [hμt, sr2maRecMem_out (by omega), hμ0o _ (by omega)]; exact hrec.2.2.1
    have hv2 : SrGives lim ⟨l1, μt⟩ (M (v 8 +' k 2)) ((u.d.val : ℕ) : ℤ) :=
      sr_gv_load ha2 (by omega) hm2
    have htab2 : μt (DIV + u.d.val) = ((u.d.val / H : ℕ) : ℤ) := by
      rw [hμt, sr2maRecMem_out (by omega)]; exact sr2maDivMem_at hHpos hud hdlt
    have hq2 : ((u.d.val / H : ℕ) : ℤ) = μ0 (SOLS + 5 * t + 2) / (H : ℤ) := by
      rw [hμ0o _ (by omega), hrec.2.2.1, Int.natCast_div]
    refine sr_storeThen (SOLS + 5 * t + 2) ((u.d.val / H : ℕ) : ℤ) ?_
      ⟨ha2, sr_gv_load (sr_gv_addN (sr_gv_var h4') hv2 (by omega)) (by omega) htab2, by omega⟩
      (by light_time)
    -- word 4
    set μ1 := Function.update μt (SOLS + 5 * t + 2) ((u.d.val / H : ℕ) : ℤ)
    have ha4 : SrGives lim ⟨l1, μ1⟩ (v 8 +' k 4) ((SOLS + 5 * t + 4 : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var h8) (sr_gv_const (c := 4) (by omega)) (by omega)
    have hm4 : μ1 (SOLS + 5 * t + 4) = (u.l.val : ℤ) := by
      rw [show μ1 (SOLS + 5 * t + 4) = μt (SOLS + 5 * t + 4) from
        Function.update_of_ne (by omega) _ _, hμt, sr2maRecMem_out (by omega), hμ0o _ (by omega)]
      exact hrec.2.2.2.2
    have hv4 : SrGives lim ⟨l1, μ1⟩ (M (v 8 +' k 4)) ((u.l.val : ℕ) : ℤ) :=
      sr_gv_load ha4 (by omega) hm4
    have htab4 : μ1 (DIV + u.l.val) = ((u.l.val / H : ℕ) : ℤ) := by
      rw [show μ1 (DIV + u.l.val) = μt (DIV + u.l.val) from
        Function.update_of_ne (by omega) _ _, hμt, sr2maRecMem_out (by omega)]
      exact sr2maDivMem_at hHpos hul hllt
    have hq4 : ((u.l.val / H : ℕ) : ℤ) = μ0 (SOLS + 5 * t + 4) / (H : ℤ) := by
      rw [hμ0o _ (by omega), hrec.2.2.2.2, Int.natCast_div]
    refine sr_storeThen (SOLS + 5 * t + 4) ((u.l.val / H : ℕ) : ℤ) ?_
      ⟨ha4, sr_gv_load (sr_gv_addN (sr_gv_var h4') hv4 (by omega)) (by omega) htab4, by omega⟩
      (by light_time)
    refine sr_set ((t + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var (by simp [l1, h7t])) (sr_gv_const (c := 1) (by omega)) (by omega))
      (by light_time)
    refine ⟨by omega, fun r hr => by
        simp [l1, Function.update_of_ne (by omega : r ≠ 7), Function.update_of_ne (by omega : r ≠ 8),
          hloct r hr], by simp, ?_⟩
    dsimp only [μ1]
    rw [hμt, hq2, hq4, sr2maRecMem_succ]
  · intro ⟨locf, μf⟩ hJ
    have ⟨_, hlocf, h7f, _⟩ := hJ
    dsimp only at hlocf h7f
    have h1f : locf 1 = (n : ℤ) := by rw [hlocf 1 (by omega), h1]
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h7f, h1f]; omega, hJ⟩
  -- result
  dsimp only at hlocB hμB
  have h1B : locB 1 = (n : ℤ) := by rw [hlocB 1 (by omega), h1]
  refine Ends.setLast ?_ (by simp [Expr.Safe]) (by light_time)
  refine ⟨by simp [Expr.val, h1B], ?_, fun a ha hb => ?_⟩
  · refine sr2maOut_pointwise_to_seg fun t ht => ?_
    have ht' : t < n := by simpa using ht
    have hrec := hpt t ht'
    have hoff : ∀ r < 5, r ≠ 2 → r ≠ 4 → μB (SOLS + 5 * t + r) = μ (SOLS + 5 * t + r) := by
      intro r hr h2 h4
      rw [hμB]; simp only [sr2maRecMem]
      rw [if_neg (by omega), hμ0o _ (by omega)]
    have hdiv : ∀ r, r = 2 ∨ r = 4 → μB (SOLS + 5 * t + r) = μ (SOLS + 5 * t + r) / (H : ℤ) := by
      intro r hr
      rw [hμB]; simp only [sr2maRecMem]
      rw [if_pos (by omega), hμ0o _ (by omega)]
    simp only [List.getElem_map, sr2maSolDown]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := hoff 0 (by omega) (by omega) (by omega); simp only [Nat.add_zero] at this
      rw [this]; exact hrec.1
    · rw [hoff 1 (by omega) (by omega) (by omega)]; exact hrec.2.1
    · rw [hdiv 2 (by omega), hrec.2.2.1, sr2maDown_val, ← Int.natCast_div]
    · rw [hoff 3 (by omega) (by omega) (by omega)]; exact hrec.2.2.2.1
    · rw [hdiv 4 (by omega), hrec.2.2.2.2, sr2maDown_val, ← Int.natCast_div]
  · dsimp only
    rw [hμB, sr2maRecMem_out ha, hμ0o a hb]

/-! ## 5. Needs, and the mask layouts of the callers -/


/-- Need of `sr2maDownBody`: the halving table `[fr, fr + h q)`. -/
def sr2maDownNeed (w s : ℕ) : Need := ⟨2 ^ (w + s) + 5, 2 ^ (w + s), 0⟩


/-- `sr2maDown_meets` with the halving table at the free pointer, under its need. -/
theorem sr2maDown_meets_need {lim : Limits} {P : Program} {p dd fr numR numI numJ w s SOLS : ℕ}
    {μ : ℕ → ℤ} {L : List (SrSol numR numI numJ (w + s))}
    (hp : P[p]? = some sr2maDownBody)
    (hseg : Seg μ SOLS (L.flatMap srSolWords))
    (hdvd : ∀ u ∈ L, 2 ^ s ∣ u.d.val ∧ 2 ^ s ∣ u.l.val)
    (hbelow : SOLS + 5 * L.length ≤ fr) (hok : (sr2maDownNeed w s).Ok lim fr dd) :
    Meets lim P p dd [(SOLS : ℤ), (L.length : ℤ), ((2 ^ s : ℕ) : ℤ), ((2 ^ w : ℕ) : ℤ), (fr : ℤ)] μ
      (sr2maDownSteps (2 ^ w) L.length) fun r μ' =>
      r = (L.length : ℤ) ∧ Seg μ' SOLS ((L.map (sr2maSolDown s)).flatMap srSolWords) ∧
      ∀ a, (a < SOLS ∨ SOLS + 5 * L.length ≤ a) → (a < fr ∨ fr + 2 ^ (w + s) ≤ a) →
        μ' a = μ a := by
  have hw := hok.word
  have hc := hok.cells
  simp only [sr2maDownNeed] at hw hc
  exact sr2maDown_meets hp hseg hdvd
    (by have := Nat.le_add_right fr (2 ^ (w + s)); omega) hc (Or.inl hbelow) hok.space
    (by push_cast at hw; have : (0 : ℤ) ≤ 2 ^ (w + s) := by positivity
        omega)

/-- Child calls (`SrChildSolves2`) lay the mask out row-major: `mI = numJ`, `mJ = 1`. -/
lemma sr2maMemMask_child {numI numJ EY_MASK : ℕ} {μ : ℕ → ℤ}
    {eyMask : Fin numI → Fin numJ → Bool}
    (hm : ∀ (i : Fin numI) (j : Fin numJ),
      μ (EY_MASK + i.val * numJ + j.val) = if eyMask i j then 1 else 0) :
    (sr2maMemMask μ EY_MASK numJ 1 : Fin numI → Fin numJ → Bool) = eyMask := by
  funext i j
  simp only [sr2maMemMask, Nat.mul_one, hm i j]
  cases eyMask i j <;> simp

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
# W8 at the root (`ModSr2MaskAdaptRoot`)

* `sr2ma_rootLOff_hit`, `sr2maEncodeRootCsr_ends`: the root CSR encoder of `ModSrRootCodec`
  (same program `srEncodeRootCsrBody`, same proof) with a stronger conclusion: it also exposes
  `eOff = rootEOff x`, `lOff = rootLOff x` and that every `L_VAL` cell in range holds a residue
  in `[0, 2^w)` (the hypothesis `hLv` of `sr2maEncode_meets`).
* `sr2maLay_root`: the root buffer layout of `SrFastRootSolverRate` (`T_TAB = fr + 64`, …) with
  the mask `EY` (`MASK = ey`, `mI = 1`, `mJ = n`) satisfies `Sr2maLay`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Every position `p < rootLOff x N` is the `L_VAL` slot of some enabled cell `idx < N`. -/
lemma sr2ma_rootLOff_hit (x : ListInst) {N p : ℕ} (hp : p < rootLOff x N) :
    ∃ idx < N, mget x.EX x.n (idx / x.n) (idx % x.n) = 1 ∧ rootLOff x idx = p := by
  induction N with
  | zero => rw [rootLOff_zero] at hp; omega
  | succ N ih =>
    rw [rootLOff_succ] at hp
    by_cases hlt : p < rootLOff x N
    · obtain ⟨idx, h1, h2, h3⟩ := ih hlt
      exact ⟨idx, by omega, h2, h3⟩
    · by_cases hEX : mget x.EX x.n (N / x.n) (N % x.n) = 1
      · exact ⟨N, by omega, hEX, by rw [if_pos hEX] at hp; omega⟩
      · rw [if_neg hEX] at hp; omega

theorem sr2maEncodeRootCsr_ends {lim : Limits} {P : Program} {d w : ℕ}
    {x : ListInst} {loc μ : ℕ → ℤ} {fr T_TAB E_OFF E_I E_D L_OFF L_VAL : ℕ}
    (hpre : x.Pre μ fr) (hq : x.q = 2 ^ w)
    (hlay : SrRootCsrLayout x T_TAB E_OFF E_I E_D L_OFF L_VAL lim.space)
    (h0 : loc 0 = (x.n : ℤ)) (h1 : loc 1 = ((2 ^ w : ℕ) : ℤ))
    (h2 : loc 2 = (x.x : ℤ)) (h3 : loc 3 = (x.y : ℤ)) (h4 : loc 4 = (x.z : ℤ))
    (h5 : loc 5 = (x.ex : ℤ)) (h6 : loc 6 = (x.ey : ℤ)) (h7 : loc 7 = (x.rq : ℤ))
    (h8 : loc 8 = (T_TAB : ℤ)) (h9 : loc 9 = (E_OFF : ℤ)) (h10 : loc 10 = (E_I : ℤ))
    (h11 : loc 11 = (E_D : ℤ)) (h12 : loc 12 = (L_OFF : ℤ)) (h13 : loc 13 = (L_VAL : ℤ))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hwq : ((2 ^ w : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d srEncodeRootCsrBody ⟨loc, μ⟩ (srEncodeRootCsrSteps x.n) fun σ =>
      (∀ r < 14, σ.loc r = loc r) ∧
      (∀ a, (a < T_TAB ∨ T_TAB + x.n * x.n ≤ a) →
            (a < E_OFF ∨ E_OFF + x.n + 1 ≤ a) →
            (a < E_I ∨ E_I + x.n * x.n ≤ a) →
            (a < E_D ∨ E_D + x.n * x.n ≤ a) →
            (a < L_OFF ∨ L_OFF + x.n * x.n + 1 ≤ a) →
            (a < L_VAL ∨ L_VAL + x.n * x.n ≤ a) → σ.mem a = μ a) ∧
      (∀ p < rootLOff x (x.n * x.n),
        0 ≤ σ.mem (L_VAL + p) ∧ σ.mem (L_VAL + p) < ((2 ^ w : ℕ) : ℤ)) ∧
      ∃ csr : SrListCsr (rootInstOfListInst x w) σ.mem,
        csr.T_TAB = T_TAB ∧ csr.E_OFF = E_OFF ∧ csr.E_I = E_I ∧
        csr.E_D = E_D ∧ csr.L_OFF = L_OFF ∧ csr.L_VAL = L_VAL ∧
        csr.eOff = rootEOff x ∧ csr.lOff = rootLOff x := by
  have hdX := hlay.disjIn x.x (by simp); have hdY := hlay.disjIn x.y (by simp)
  have hdZ := hlay.disjIn x.z (by simp); have hdEX := hlay.disjIn x.ex (by simp)
  have hdEY := hlay.disjIn x.ey (by simp); have hdRQ := hlay.disjIn x.rq (by simp)
  unfold srEncodeRootCsrBody srEncodeRootCsrSteps
  have hmul1 : 50 * x.n * x.n + 20 * x.n + 20 ≤ 190 * x.n * x.n + 80 * x.n + 100 := by nlinarith
  refine sr_next (50 * x.n * x.n + 20 * x.n + 20)
    (srEncodeT_ends hpre hq h0 h3 h6 h8 hlay.spOut.1 ⟨hlay.spIn.2.1, hlay.spIn.2.2.2.2.1⟩
      ⟨hdY.1, hdEY.1⟩ hsw hwq)
    hmul1 fun ⟨loc1, μ1⟩ ⟨hloc1, hpres1, hT1⟩ => ?_
  dsimp only at hloc1 hpres1 hT1
  have hpre1 : x.Pre μ1 fr :=
    { hpre with
      segX := fun idx hidx => by rw [hpre.lenX] at hidx; rw [hpres1 _ (by rcases hdX.1 with h | h <;> omega)]; exact hpre.segX idx (by rwa [hpre.lenX])
      segY := fun idx hidx => by rw [hpre.lenY] at hidx; rw [hpres1 _ (by rcases hdY.1 with h | h <;> omega)]; exact hpre.segY idx (by rwa [hpre.lenY])
      segZ := fun idx hidx => by rw [hpre.lenZ] at hidx; rw [hpres1 _ (by rcases hdZ.1 with h | h <;> omega)]; exact hpre.segZ idx (by rwa [hpre.lenZ])
      segEX := fun idx hidx => by rw [hpre.lenEX] at hidx; rw [hpres1 _ (by rcases hdEX.1 with h | h <;> omega)]; exact hpre.segEX idx (by rwa [hpre.lenEX])
      segEY := fun idx hidx => by rw [hpre.lenEY] at hidx; rw [hpres1 _ (by rcases hdEY.1 with h | h <;> omega)]; exact hpre.segEY idx (by rwa [hpre.lenEY])
      segRQ := fun idx hidx => by rw [hpre.lenRQ] at hidx; rw [hpres1 _ (by rcases hdRQ.1 with h | h <;> omega)]; exact hpre.segRQ idx (by rwa [hpre.lenRQ]) }
  have hmul2 : 55 * x.n * x.n + 25 * x.n + 30 ≤
      190 * x.n * x.n + 80 * x.n + 100 - (50 * x.n * x.n + 20 * x.n + 20) := by
    have : 50 * x.n * x.n + 20 * x.n + 20 + (55 * x.n * x.n + 25 * x.n + 30) ≤ 190 * x.n * x.n + 80 * x.n + 100 := by nlinarith
    omega
  refine sr_next (55 * x.n * x.n + 25 * x.n + 30)
    (srEncodeE_ends hpre1 hq (by rw [hloc1 0 (by omega), h0]) (by rw [hloc1 4 (by omega), h4])
      (by rw [hloc1 7 (by omega), h7]) (by rw [hloc1 9 (by omega), h9])
      (by rw [hloc1 10 (by omega), h10]) (by rw [hloc1 11 (by omega), h11])
      ⟨hlay.spOut.2.1, hlay.spOut.2.2.1, hlay.spOut.2.2.2.1⟩ ⟨hlay.spIn.2.2.1, hlay.spIn.2.2.2.2.2⟩
      ⟨hlay.disjOut.2.2.2.2.2.1, hlay.disjOut.2.2.2.2.2.2.1, hlay.disjOut.2.2.2.2.2.2.2.2.2.1⟩
      ⟨hdZ.2.1, hdZ.2.2.1, hdZ.2.2.2.1, hdRQ.2.1, hdRQ.2.2.1, hdRQ.2.2.2.1⟩ hsw hwq)
    hmul2 fun ⟨loc2, μ2⟩ ⟨hloc2, hpres2, heOff2, eI, eD, heMem2, heSnd2, heStr2, heCmp2⟩ => ?_
  dsimp only at hloc2 hpres2 heOff2 heMem2 heSnd2 heStr2 heCmp2
  have hpre2 : x.Pre μ2 fr :=
    { hpre1 with
      segX := fun idx hidx => by rw [hpre1.lenX] at hidx; rw [hpres2 _ (by rcases hdX.2.1 with h | h <;> omega) (by rcases hdX.2.2.1 with h | h <;> omega) (by rcases hdX.2.2.2.1 with h | h <;> omega)]; exact hpre1.segX idx (by rwa [hpre1.lenX])
      segY := fun idx hidx => by rw [hpre1.lenY] at hidx; rw [hpres2 _ (by rcases hdY.2.1 with h | h <;> omega) (by rcases hdY.2.2.1 with h | h <;> omega) (by rcases hdY.2.2.2.1 with h | h <;> omega)]; exact hpre1.segY idx (by rwa [hpre1.lenY])
      segZ := fun idx hidx => by rw [hpre1.lenZ] at hidx; rw [hpres2 _ (by rcases hdZ.2.1 with h | h <;> omega) (by rcases hdZ.2.2.1 with h | h <;> omega) (by rcases hdZ.2.2.2.1 with h | h <;> omega)]; exact hpre1.segZ idx (by rwa [hpre1.lenZ])
      segEX := fun idx hidx => by rw [hpre1.lenEX] at hidx; rw [hpres2 _ (by rcases hdEX.2.1 with h | h <;> omega) (by rcases hdEX.2.2.1 with h | h <;> omega) (by rcases hdEX.2.2.2.1 with h | h <;> omega)]; exact hpre1.segEX idx (by rwa [hpre1.lenEX])
      segEY := fun idx hidx => by rw [hpre1.lenEY] at hidx; rw [hpres2 _ (by rcases hdEY.2.1 with h | h <;> omega) (by rcases hdEY.2.2.1 with h | h <;> omega) (by rcases hdEY.2.2.2.1 with h | h <;> omega)]; exact hpre1.segEY idx (by rwa [hpre1.lenEY])
      segRQ := fun idx hidx => by rw [hpre1.lenRQ] at hidx; rw [hpres2 _ (by rcases hdRQ.2.1 with h | h <;> omega) (by rcases hdRQ.2.2.1 with h | h <;> omega) (by rcases hdRQ.2.2.2.1 with h | h <;> omega)]; exact hpre1.segRQ idx (by rwa [hpre1.lenRQ]) }
  have hmul3 : 75 * x.n * x.n + 25 * x.n + 30 ≤
      190 * x.n * x.n + 80 * x.n + 100 - (50 * x.n * x.n + 20 * x.n + 20) - (55 * x.n * x.n + 25 * x.n + 30) := by
    have : 50 * x.n * x.n + 20 * x.n + 20 + (55 * x.n * x.n + 25 * x.n + 30) + (75 * x.n * x.n + 25 * x.n + 30) ≤ 190 * x.n * x.n + 80 * x.n + 100 := by nlinarith
    omega
  refine (srEncodeL_ends hpre2 hq (by rw [hloc2 0 (by omega), hloc1 0 (by omega), h0])
      (by rw [hloc2 1 (by omega), hloc1 1 (by omega), h1])
      (by rw [hloc2 2 (by omega), hloc1 2 (by omega), h2])
      (by rw [hloc2 5 (by omega), hloc1 5 (by omega), h5])
      (by rw [hloc2 12 (by omega), hloc1 12 (by omega), h12])
      (by rw [hloc2 13 (by omega), hloc1 13 (by omega), h13])
      ⟨hlay.spOut.2.2.2.2.1, hlay.spOut.2.2.2.2.2⟩
      ⟨hlay.spIn.1, hlay.spIn.2.2.2.1⟩
      hlay.disjOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      ⟨hdX.2.2.2.2.1, hdX.2.2.2.2.2, hdEX.2.2.2.2.1, hdEX.2.2.2.2.2⟩ hsw hwq).mono hmul3 ?_
  intro ⟨loc3, μ3⟩ ⟨hloc3, hpres3, hlOff3, hlVal3⟩
  dsimp only at hloc3 hpres3 hlOff3 hlVal3 ⊢
  have heTot_le : rootEOff x x.n ≤ x.n * x.n := rootEOff_le x x.n
  refine ⟨fun r hr => by rw [hloc3 r hr, hloc2 r hr, hloc1 r hr],
    fun a hT hEO hEI hED hLO hLV => by rw [hpres3 a hLO hLV, hpres2 a hEO hEI hED, hpres1 a hT],
    fun p hp => by
      obtain ⟨idx, hidx, hEXi, hpi⟩ := sr2ma_rootLOff_hit x hp
      have hn : 0 < x.n := by
        rcases Nat.eq_zero_or_pos x.n with h | h
        · rw [h, Nat.mul_zero] at hidx; omega
        · exact h
      have hr : idx / x.n < x.n := by rw [Nat.div_lt_iff_lt_mul hn]; exact hidx
      have hc : idx % x.n < x.n := Nat.mod_lt _ hn
      have hv := hlVal3 ⟨idx / x.n, hr⟩ ⟨idx % x.n, hc⟩ hEXi
      simp only [Nat.div_add_mod'] at hv
      rw [← hpi, hv]
      exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩,
    ⟨{ T_TAB := T_TAB, E_OFF := E_OFF, E_I := E_I, E_D := E_D, L_OFF := L_OFF, L_VAL := L_VAL,
       eOff := rootEOff x, eI := eI, eD := eD, lOff := rootLOff x,
       hT := fun i j => by
         have hij : i.val * x.n + j.val < x.n * x.n := by
           have : (i.val + 1) * x.n ≤ x.n * x.n := Nat.mul_le_mul_right x.n i.isLt
           have := j.isLt; linarith
         rw [hpres3 _ (by rcases hlay.disjOut.2.2.2.1 with h | h <;> omega)
               (by rcases hlay.disjOut.2.2.2.2.1 with h | h <;> omega),
             hpres2 _ (by rcases hlay.disjOut.1 with h | h <;> omega)
               (by rcases hlay.disjOut.2.1 with h | h <;> omega)
               (by rcases hlay.disjOut.2.2.1 with h | h <;> omega)]
         exact hT1 i j,
       heOff_zero := rootEOff_zero x,
       heOff_mono := fun row _ => by rw [rootEOff_succ]; exact Nat.le_add_right _ _,
       heOff_mem := fun row hv => by
         rw [hpres3 _ (by rcases hlay.disjOut.2.2.2.2.2.2.2.1 with h | h <;> omega)
               (by rcases hlay.disjOut.2.2.2.2.2.2.2.2.1 with h | h <;> omega)]
         exact heOff2 row hv,
       he_mem := fun p hp => by
         refine ⟨?_, ?_⟩
         · rw [hpres3 _ (by rcases hlay.disjOut.2.2.2.2.2.2.2.2.2.2.1 with h | h <;> omega)
                 (by rcases hlay.disjOut.2.2.2.2.2.2.2.2.2.2.2.1 with h | h <;> omega)]
           exact (heMem2 p hp).1
         · rw [hpres3 _ (by rcases hlay.disjOut.2.2.2.2.2.2.2.2.2.2.2.2.1 with h | h <;> omega)
                 (by rcases hlay.disjOut.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with h | h <;> omega)]
           exact (heMem2 p hp).2,
       he_sound := heSnd2,
       he_nodup := fun row p₁ p₂ h1 h2 h3 h4 hI _ => by
         by_contra hne
         rcases lt_or_gt_of_ne hne with hlt | hgt
         · have := heStr2 row p₁ p₂ h1 hlt h4; rw [hI] at this; omega
         · have := heStr2 row p₂ p₁ h3 hgt h2; rw [hI] at this; omega,
       he_complete := heCmp2,
       hlOff_zero := rootLOff_zero x,
       hlOff_mono := fun idx _ => by rw [rootLOff_succ]; exact Nat.le_add_right _ _,
       hlOff_mem := hlOff3,
       hl_len := fun row j => by
         rw [rootLOff_succ_vj x j.isLt]
         have hpow : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by norm_num)
         split_ifs <;> omega,
       hl_sorted := fun row j p₁ p₂ h1 h12 h2 => by
         rw [rootLOff_succ_vj x j.isLt] at h2
         split_ifs at h2 <;> omega,
       hl_mem_iff := fun row j l => by
         simp only [rootInstOfListInst, SrListInst.ofRoot, rootLOff_succ_vj x j.isLt]
         by_cases hEX : mget x.EX x.n row.val j.val = 1
         · simp only [hEX, decide_true, ↓reduceIte, Finset.mem_singleton]
           constructor
           · intro hl; subst hl
             refine ⟨rootLOff x (row.val * x.n + j.val), le_rfl, by omega, hlVal3 row j hEX⟩
           · rintro ⟨p, hp1, hp2, hmem⟩
             have hpeq : p = rootLOff x (row.val * x.n + j.val) := by omega
             subst hpeq
             rw [hlVal3 row j hEX] at hmem
             have hval_eq : l.val = (-((mget x.X x.n row.val j.val).toNat : ZMod (2 ^ w))).val := by omega
             exact ZMod.val_injective (2 ^ w) hval_eq
         · simp only [hEX, decide_false, Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty,
             add_zero, false_iff, not_exists]
           intro p ⟨hp1, hp2, _⟩; omega },
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩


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
# Root pipeline for the 2.8532298 route (`ModSr2RootPipeline`)

`sr2rpRootPipeline_ends`: a copy of `srRootPipeline_ends` (`ModSrRootPipeline`) whose solver
hypothesis also receives the CSR value-range clause `hLR` (every `L_VAL` cell below
`lOff (n * n)` is a residue in `[0, 2^w)`), obtained from `sr2maEncodeRootCsr_ends`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 1200000 in
/-- **Exact Light-RAM Verification of `srRootPipelineBody`**:
composes `srPlanParamsBody` → `srEncodeRootCsrBody` → `iSolve` → `srDecodeSolsToListTaskBody`,
discharging `listTask.Post x μ fr (σ.loc 0) σ.mem` in `srRootPipelineSteps x.n x.q x.K solveSteps`
steps (`O(log q + n^2 + solveSteps + n^2 K)`). -/
theorem sr2rpRootPipeline_ends {lim : Limits} {P : Program}
    {dp M iLog2 iLog4 iDiv iPow2S iPlan iEnc iSolve iDec solveSteps : ℕ}
    {x : ListInst} {μ : ℕ → ℤ} {fr : ℕ}
    (hLog2 : P[iLog2]? = some srLog2Body)
    (hLog4 : P[iLog4]? = some srLog4Plus1Body)
    (hDiv : P[iDiv]? = some srDivNatBody)
    (hPow2S : P[iPow2S]? = some srPow2ScalarBody)
    (hPlan : P[iPlan]? = some (srPlanParamsBody iLog2 iLog4 iDiv iPow2S))
    (hEnc : P[iEnc]? = some srEncodeRootCsrBody)
    (hDec : P[iDec]? = some srDecodeSolsToListTaskBody)
    (hpre : x.Pre μ fr) (hM : 1 ≤ M)
    (hdp : dp + 3 ≤ lim.depth)
    (hsp : fr + srRootPipelineBaseCells x.n x.q x.K ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hwM : ((srQScale * M + 3 * srQScale * (Nat.log2 x.n + 1) +
        4 * (x.n * x.n * x.K + 1) + 2 ^ (3 * Nat.log2 x.n) + 2 * x.q + 64 : ℕ) : ℤ) ≤ lim.word)
    (hSolve : ∀ (w : ℕ), x.q = 2 ^ w →
      let nn := x.n * x.n
      let PARAM_OUT := fr
      let T_TAB := PARAM_OUT + 64
      let E_OFF := T_TAB + nn
      let E_I := E_OFF + x.n + 1
      let E_D := E_I + nn
      let L_OFF := E_D + nn
      let L_VAL := L_OFF + nn + 1
      let POW2 := L_VAL + nn * x.q + 2 * x.q
      let SOLS_OUT := POW2 + (w + 1)
      let SCRATCH := SOLS_OUT + 5 * nn * x.K + 1
      ∀ μ1,
        (∀ a < fr, μ1 a = μ a) →
        (∃ csr : SrListCsr (rootInstOfListInst x w) μ1,
          csr.T_TAB = T_TAB ∧ csr.E_OFF = E_OFF ∧ csr.E_I = E_I ∧
          csr.E_D = E_D ∧ csr.L_OFF = L_OFF ∧ csr.L_VAL = L_VAL ∧
          (∀ p < csr.lOff (x.n * x.n),
            0 ≤ μ1 (csr.L_VAL + p) ∧ μ1 (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))) →
        (let pr := srComputeParams x.n x.q x.K M
         μ1 (PARAM_OUT + 0) = (pr.logN : ℤ) ∧
         μ1 (PARAM_OUT + 1) = (pr.logSubN : ℤ) ∧
         μ1 (PARAM_OUT + 2) = (pr.subN : ℤ) ∧
         μ1 (PARAM_OUT + 3) = (pr.nRounds : ℤ)) →
        SrRootSolverSpec lim P dp iSolve x w fr PARAM_OUT T_TAB E_OFF E_I E_D L_OFF L_VAL
          POW2 SOLS_OUT SCRATCH solveSteps μ1) :
    Ends lim P dp (srRootPipelineBody M iPlan iEnc iSolve iDec)
      ⟨frame (listTask.args x ++ [(fr : ℤ)]), μ⟩
      (srRootPipelineSteps x.n x.q x.K solveSteps)
      fun σ => listTask.Post x μ fr (σ.loc 0) σ.mem := by
  obtain ⟨w, hq⟩ := hpre.q_pow
  have hq_pos : 1 ≤ x.q := by rw [hq]; exact Nat.one_le_pow w 2 (by norm_num)
  have hw_log : Nat.log2 x.q = w := by rw [hq]; exact sr_log2_two_pow w
  have hw_lt_q : w < x.q := by rw [hq]; exact Nat.lt_two_pow_self
  have hw_base : ((2 * x.q + 64 : ℕ) : ℤ) ≤ lim.word := by
    have : 2 * x.q + 64 ≤ srQScale * M + 3 * srQScale * (Nat.log2 x.n + 1) +
      4 * (x.n * x.n * x.K + 1) + 2 ^ (3 * Nat.log2 x.n) + 2 * x.q + 64 := Nat.le_add_left _ _
    exact le_trans (by exact_mod_cast this) hwM
  have hw2w : ((2 ^ w : ℕ) : ℤ) ≤ lim.word := by rw [← hq]; omega
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  have hw5 : (5 : ℤ) ≤ lim.word := by omega
  have hwM_w : (M : ℤ) ≤ lim.word := by
    have h1 : M ≤ srQScale * M := Nat.le_mul_of_pos_left M srQScale_pos
    have h2 : srQScale * M ≤ srQScale * M + 3 * srQScale * (Nat.log2 x.n + 1) +
      4 * (x.n * x.n * x.K + 1) + 2 ^ (3 * Nat.log2 x.n) + 2 * x.q + 64 := by
      simp only [Nat.add_assoc]; exact Nat.le_add_right _ _
    exact le_trans (by exact_mod_cast (le_trans h1 h2)) hwM
  have hn1 : 1 ≤ x.n := hpre.n_pos
  set nn := x.n * x.n
  have hnn_le_nnq : nn ≤ nn * x.q := Nat.le_mul_of_pos_right nn hq_pos
  set PARAM_OUT := fr
  set T_TAB := PARAM_OUT + 64
  set E_OFF := T_TAB + nn
  set E_I := E_OFF + x.n + 1
  set E_D := E_I + nn
  set L_OFF := E_D + nn
  set L_VAL := L_OFF + nn + 1
  set POW2 := L_VAL + nn * x.q + 2 * x.q
  set SOLS_OUT := POW2 + (w + 1)
  set OUT_LEN_CELL := SOLS_OUT + 5 * nn * x.K
  set SCRATCH := OUT_LEN_CELL + 1
  have hscr_sp : SCRATCH ≤ lim.space := by
    dsimp only [SCRATCH, OUT_LEN_CELL, SOLS_OUT, POW2, L_VAL, L_OFF, E_D, E_I, E_OFF, T_TAB, PARAM_OUT, nn]
    unfold srRootPipelineBaseCells at hsp
    have h1 : 5 * (x.n * x.n) * x.K = 5 * x.n * x.n * x.K := by ring
    have h2 : 4 * x.n * x.n = 4 * (x.n * x.n) := by ring
    have h3 : x.n * x.n * x.q = (x.n * x.n) * x.q := by ring
    omega
  have hw_sp : ∀ a : ℕ, a ≤ lim.space → (a : ℤ) ≤ lim.word := fun a ha => by omega
  unfold srRootPipelineBody srRootPipelineSteps
  rw [hw_log]
  set loc0 := frame (listTask.args x ++ [(fr : ℤ)])
  have hl0 : loc0 0 = (x.n : ℤ) := by simp [loc0, listTask, frame]
  have hl1 : loc0 1 = (x.q : ℤ) := by simp [loc0, listTask, frame]
  have hl2 : loc0 2 = (x.K : ℤ) := by simp [loc0, listTask, frame]
  have hl3 : loc0 3 = (x.x : ℤ) := by simp [loc0, listTask, frame]
  have hl4 : loc0 4 = (x.y : ℤ) := by simp [loc0, listTask, frame]
  have hl5 : loc0 5 = (x.z : ℤ) := by simp [loc0, listTask, frame]
  have hl6 : loc0 6 = (x.ex : ℤ) := by simp [loc0, listTask, frame]
  have hl7 : loc0 7 = (x.ey : ℤ) := by simp [loc0, listTask, frame]
  have hl8 : loc0 8 = (x.rq : ℤ) := by simp [loc0, listTask, frame]
  have hl9 : loc0 9 = (x.out : ℤ) := by simp [loc0, listTask, frame]
  have hl11 : loc0 11 = (fr : ℤ) := by simp [loc0, listTask, frame]
  -- 1. Compute w + 1 in v 12
  refine sr_next (25 * w + 25)
    (srLog2Pow2_ends (loc := loc0) (μ := μ) (w := w) (by rw [hl1, hq]) hw2w)
    (by omega) fun ⟨loc1, μ0⟩ ⟨hμ0, hloc1, h12_0⟩ => ?_
  dsimp only at hμ0 hloc1 h12_0; subst μ0
  -- 2. Compute arena addresses in v 13 .. v 24
  have h13_gv : SrGives lim ⟨loc1, μ⟩ (v 0 *' v 0) (nn : ℤ) :=
    sr_gv_mulN (sr_gv_var ((hloc1 0 (by omega)).trans hl0))
      (sr_gv_var ((hloc1 0 (by omega)).trans hl0)) (hw_sp _ (by omega))
  refine sr_setThen (nn : ℤ) ?_ h13_gv (by light_time)
  set loc2 := Function.update loc1 13 (nn : ℤ)
  refine sr_setThen (PARAM_OUT : ℤ) ?_ (sr_gv_var (by simp [loc2, hloc1 11 (by omega), hl11, PARAM_OUT])) (by light_time)
  set loc3 := Function.update loc2 14 (PARAM_OUT : ℤ)
  refine sr_setThen (T_TAB : ℤ) ?_
    (sr_gv_addN (sr_gv_var (by simp [loc3])) (sr_gv_const (c := 64) (by omega)) (hw_sp _ (by omega))) (by light_time)
  set loc4 := Function.update loc3 15 (T_TAB : ℤ)
  refine sr_setThen (E_OFF : ℤ) ?_
    (sr_gv_addN (sr_gv_var (by simp [loc4])) (sr_gv_var (by simp [loc4, loc3, loc2])) (hw_sp _ (by omega))) (by light_time)
  set loc5 := Function.update loc4 16 (E_OFF : ℤ)
  refine sr_setThen (E_I : ℤ) ?_
    (sr_gv_addN (sr_gv_addN (sr_gv_var (by simp [loc5]))
      (sr_gv_var (by simp [loc5, loc4, loc3, loc2, hloc1 0 (by omega), hl0])) (hw_sp _ (by omega)))
      (sr_gv_const (c := 1) hw1) (hw_sp _ (by omega))) (by light_time)
  set loc6 := Function.update loc5 17 (E_I : ℤ)
  refine sr_setThen (E_D : ℤ) ?_
    (sr_gv_addN (sr_gv_var (by simp [loc6])) (sr_gv_var (by simp [loc6, loc5, loc4, loc3, loc2])) (hw_sp _ (by omega))) (by light_time)
  set loc7 := Function.update loc6 18 (E_D : ℤ)
  refine sr_setThen (L_OFF : ℤ) ?_
    (sr_gv_addN (sr_gv_var (by simp [loc7])) (sr_gv_var (by simp [loc7, loc6, loc5, loc4, loc3, loc2])) (hw_sp _ (by omega))) (by light_time)
  set loc8 := Function.update loc7 19 (L_OFF : ℤ)
  refine sr_setThen (L_VAL : ℤ) ?_
    (sr_gv_addN (sr_gv_addN (sr_gv_var (by simp [loc8]))
      (sr_gv_var (by simp [loc8, loc7, loc6, loc5, loc4, loc3, loc2])) (hw_sp _ (by omega)))
      (sr_gv_const (c := 1) hw1) (hw_sp _ (by omega))) (by light_time)
  set loc9 := Function.update loc8 20 (L_VAL : ℤ)
  have hpow2_gv : SrGives lim ⟨loc9, μ⟩ (v 20 +' v 13 *' v 1 +' v 1 +' v 1) (POW2 : ℤ) := by
    have hm := sr_gv_mulN (lim := lim) (σ := ⟨loc9, μ⟩)
      (sr_gv_var (i := 13) (w := (nn : ℤ)) (by simp [loc9, loc8, loc7, loc6, loc5, loc4, loc3, loc2]))
      (sr_gv_var (i := 1) (w := (x.q : ℤ)) (by simp [loc9, loc8, loc7, loc6, loc5, loc4, loc3, loc2, hloc1 1 (by omega), hl1]))
      (hw_sp _ (by omega))
    have ha1 := sr_gv_addN (sr_gv_var (i := 20) (w := (L_VAL : ℤ)) (by simp [loc9])) hm (hw_sp _ (by omega))
    have ha2 := sr_gv_addN ha1
      (sr_gv_var (i := 1) (w := (x.q : ℤ)) (by simp [loc9, loc8, loc7, loc6, loc5, loc4, loc3, loc2, hloc1 1 (by omega), hl1]))
      (hw_sp _ (by omega))
    have ha3 := sr_gv_addN ha2
      (sr_gv_var (i := 1) (w := (x.q : ℤ)) (by simp [loc9, loc8, loc7, loc6, loc5, loc4, loc3, loc2, hloc1 1 (by omega), hl1]))
      (hw_sp _ (by omega))
    simpa [POW2, Nat.add_assoc, Nat.two_mul] using ha3
  refine sr_setThen (POW2 : ℤ) ?_ hpow2_gv (by light_time)
  set loc10 := Function.update loc9 21 (POW2 : ℤ)
  refine sr_setThen (SOLS_OUT : ℤ) ?_
    (sr_gv_addN (sr_gv_var (i := 21) (w := (POW2 : ℤ)) (by simp [loc10]))
      (sr_gv_var (i := 12) (w := ((w + 1 : ℕ) : ℤ)) (by simp [loc10, loc9, loc8, loc7, loc6, loc5, loc4, loc3, loc2, h12_0]))
      (hw_sp _ (by omega))) (by light_time)
  set loc11 := Function.update loc10 22 (SOLS_OUT : ℤ)
  have hout_gv : SrGives lim ⟨loc11, μ⟩ (v 22 +' k 5 *' v 13 *' v 2) (OUT_LEN_CELL : ℤ) := by
    have hm1 := sr_gv_mulN (lim := lim) (σ := ⟨loc11, μ⟩) (sr_gv_const (c := 5) hw5)
      (sr_gv_var (i := 13) (w := (nn : ℤ)) (by simp [loc11, loc10, loc9, loc8, loc7, loc6, loc5, loc4, loc3, loc2]))
      (hw_sp _ (by omega))
    have hm2 := sr_gv_mulN hm1
      (sr_gv_var (i := 2) (w := (x.K : ℤ)) (by simp [loc11, loc10, loc9, loc8, loc7, loc6, loc5, loc4, loc3, loc2, hloc1 2 (by omega), hl2]))
      (hw_sp _ (by omega))
    exact sr_gv_addN (sr_gv_var (i := 22) (w := (SOLS_OUT : ℤ)) (by simp [loc11])) hm2 (hw_sp _ (by omega))
  refine sr_setThen (OUT_LEN_CELL : ℤ) ?_ hout_gv (by light_time)
  set loc12 := Function.update loc11 23 (OUT_LEN_CELL : ℤ)
  refine sr_setThen (SCRATCH : ℤ) ?_
    (sr_gv_addN (sr_gv_var (by simp [loc12])) (sr_gv_const (c := 1) hw1) (hw_sp _ (by omega))) (by light_time)
  set loc13 := Function.update loc12 24 (SCRATCH : ℤ)
  -- 3. Call iPlan (srPlanParamsBody)
  have hPlan_meets : Meets lim P iPlan (dp + 1)
      [(x.n : ℤ), x.q, x.K, M, PARAM_OUT] μ (srPlanParamsSteps x.n x.K) fun _ μp =>
        let pr := srComputeParams x.n x.q x.K M
        μp (PARAM_OUT + 0) = (pr.logN : ℤ) ∧
        μp (PARAM_OUT + 1) = (pr.logSubN : ℤ) ∧
        μp (PARAM_OUT + 2) = (pr.subN : ℤ) ∧
        μp (PARAM_OUT + 3) = (pr.nRounds : ℤ) ∧
        (∀ a, a < PARAM_OUT ∨ PARAM_OUT + 12 ≤ a → μp a = μ a) := by
    refine Meets.of_body hPlan ?_
    have hwPlan : ((srQScale * M + 3 * srQScale * (Nat.log2 x.n + 1) +
        4 * (x.n * x.n * x.K + 1) + 2 ^ (3 * Nat.log2 x.n) + 64 : ℕ) : ℤ) ≤ lim.word := by
      have hle : srQScale * M + 3 * srQScale * (Nat.log2 x.n + 1) +
          4 * (x.n * x.n * x.K + 1) + 2 ^ (3 * Nat.log2 x.n) + 64 ≤
          srQScale * M + 3 * srQScale * (Nat.log2 x.n + 1) +
          4 * (nn * x.K + 1) + 2 ^ (3 * Nat.log2 x.n) + 2 * x.q + 64 := by
        dsimp only [nn]; omega
      exact le_trans (by exact_mod_cast hle) hwM
    refine (srPlanParams_ends hLog2 hLog4 hDiv hPow2S hn1 hM (by omega) (by omega) hsw hwPlan).mono le_rfl ?_
    intro σ ⟨_, h0, h1, h2, h3, _, _, _, _, _, _, _, _, hpres⟩
    exact ⟨h0, h1, h2, h3, hpres⟩
  refine Ends.callThen hPlan_meets ?_
    (by simp [loc13, loc12, loc11, loc10, loc9, loc8, loc7, loc6, loc5, loc4, loc3, loc2,
      Expr.Safe, Expr.val, hloc1 0 (by omega), hloc1 1 (by omega), hloc1 2 (by omega),
      hl0, hl1, hl2]; omega) (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  rintro rPlan μp ⟨hp0, hp1, hp2, hp3, hpresP⟩
  set loc14 := Function.update loc13 25 rPlan
  -- 4. Call iEnc (srEncodeRootCsrBody)
  have hpreP : x.Pre μp fr :=
    { hpre with
      segX := fun idx hidx => by rw [hpre.lenX] at hidx; rw [hpresP _ (Or.inl (by have := hpre.belowX; have := hpre.belowOut; omega))]; exact hpre.segX idx (by rwa [hpre.lenX])
      segY := fun idx hidx => by rw [hpre.lenY] at hidx; rw [hpresP _ (Or.inl (by have := hpre.belowY; have := hpre.belowOut; omega))]; exact hpre.segY idx (by rwa [hpre.lenY])
      segZ := fun idx hidx => by rw [hpre.lenZ] at hidx; rw [hpresP _ (Or.inl (by have := hpre.belowZ; have := hpre.belowOut; omega))]; exact hpre.segZ idx (by rwa [hpre.lenZ])
      segEX := fun idx hidx => by rw [hpre.lenEX] at hidx; rw [hpresP _ (Or.inl (by have := hpre.belowEX; have := hpre.belowOut; omega))]; exact hpre.segEX idx (by rwa [hpre.lenEX])
      segEY := fun idx hidx => by rw [hpre.lenEY] at hidx; rw [hpresP _ (Or.inl (by have := hpre.belowEY; have := hpre.belowOut; omega))]; exact hpre.segEY idx (by rwa [hpre.lenEY])
      segRQ := fun idx hidx => by rw [hpre.lenRQ] at hidx; rw [hpresP _ (Or.inl (by have := hpre.belowRQ; have := hpre.belowOut; omega))]; exact hpre.segRQ idx (by rwa [hpre.lenRQ]) }
  have hlay : SrRootCsrLayout x T_TAB E_OFF E_I E_D L_OFF L_VAL lim.space :=
    { spOut := ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      spIn := ⟨by have := hpre.belowX; have := hpre.belowOut; omega,
               by have := hpre.belowY; have := hpre.belowOut; omega,
               by have := hpre.belowZ; have := hpre.belowOut; omega,
               by have := hpre.belowEX; have := hpre.belowOut; omega,
               by have := hpre.belowEY; have := hpre.belowOut; omega,
               by have := hpre.belowRQ; have := hpre.belowOut; omega⟩
      disjOut := ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
        Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
        Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
        Or.inl (by omega)⟩
      disjIn := fun inB hinB => by
        have hlt : inB + x.n * x.n ≤ fr := by
          have hb := hpre.belowOut
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hinB
          rcases hinB with rfl | rfl | rfl | rfl | rfl | rfl
          · have := hpre.belowX; omega
          · have := hpre.belowY; omega
          · have := hpre.belowZ; omega
          · have := hpre.belowEX; omega
          · have := hpre.belowEY; omega
          · have := hpre.belowRQ; omega
        exact ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
          Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩ }
  have hEnc_meets : Meets lim P iEnc (dp + 1)
      [(x.n : ℤ), x.q, x.x, x.y, x.z, x.ex, x.ey, x.rq, T_TAB, E_OFF, E_I, E_D, L_OFF, L_VAL]
      μp (srEncodeRootCsrSteps x.n) fun _ μ1 =>
        (∀ a < T_TAB, μ1 a = μp a) ∧
        ∃ csr : SrListCsr (rootInstOfListInst x w) μ1,
          csr.T_TAB = T_TAB ∧ csr.E_OFF = E_OFF ∧ csr.E_I = E_I ∧
          csr.E_D = E_D ∧ csr.L_OFF = L_OFF ∧ csr.L_VAL = L_VAL ∧
          (∀ p < csr.lOff (x.n * x.n),
            0 ≤ μ1 (csr.L_VAL + p) ∧ μ1 (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ)) := by
    refine Meets.of_body hEnc ?_
    refine (sr2maEncodeRootCsr_ends (P := P) (d := dp + 1) (w := w) hpreP hq hlay
      (by simp [frame]) (by simp [frame, hq]) (by simp [frame]) (by simp [frame])
      (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame])
      (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame])
      (by simp [frame]) (by simp [frame]) hsw hw2w).mono le_rfl ?_
    intro σ ⟨_, hpres, hLRσ, csr, hT, hEO, hEI, hED, hLO, hLV, _, hlOff⟩
    refine ⟨fun a ha => hpres a (Or.inl ha) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)), csr, hT, hEO, hEI, hED, hLO, hLV, ?_⟩
    intro p hp
    rw [hlOff] at hp
    rw [hLV]
    exact hLRσ p hp
  refine Ends.callThen hEnc_meets ?_
    (by simp [loc14, loc13, loc12, loc11, loc10, loc9, loc8, loc7, loc6, loc5, loc4, loc3, loc2,
      Expr.Safe, Expr.val, hloc1 0 (by omega), hloc1 1 (by omega), hloc1 3 (by omega),
      hloc1 4 (by omega), hloc1 5 (by omega), hloc1 6 (by omega), hloc1 7 (by omega),
      hloc1 8 (by omega), hl0, hl1, hl3, hl4, hl5, hl6, hl7, hl8]) (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  rintro rEnc μ1 ⟨hpres1, hcsr1⟩
  set loc15 := Function.update loc14 26 rEnc
  -- 5. Call iSolve (fast root CSR solver)
  have hpres_lt_fr : ∀ a < fr, μ1 a = μ a := fun a ha =>
    (hpres1 a (by omega)).trans (hpresP a (Or.inl ha))
  have hparam1 :
      let pr := srComputeParams x.n x.q x.K M
      μ1 (PARAM_OUT + 0) = (pr.logN : ℤ) ∧
      μ1 (PARAM_OUT + 1) = (pr.logSubN : ℤ) ∧
      μ1 (PARAM_OUT + 2) = (pr.subN : ℤ) ∧
      μ1 (PARAM_OUT + 3) = (pr.nRounds : ℤ) :=
    ⟨(hpres1 _ (by omega)).trans hp0, (hpres1 _ (by omega)).trans hp1,
     (hpres1 _ (by omega)).trans hp2, (hpres1 _ (by omega)).trans hp3⟩
  have hSolve_meets := hSolve w hq μ1 hpres_lt_fr hcsr1 hparam1
  refine Ends.callThen hSolve_meets ?_
    (by simp [loc15, loc14, loc13, loc12, loc11, loc10, loc9, loc8, loc7, loc6, loc5, loc4, loc3, loc2,
      Expr.Safe, Expr.val, hloc1 0 (by omega), hloc1 1 (by omega), hloc1 2 (by omega), hloc1 7 (by omega),
      hl0, hl1, hl2, hl7, h12_0, SCRATCH, OUT_LEN_CELL, SOLS_OUT, POW2, L_VAL, L_OFF, E_D, E_I, E_OFF, T_TAB, PARAM_OUT]) (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  rintro rSolve μ2 ⟨outList, hnd, hcov, hrSolve, hsegSols, hpres2⟩
  set loc16 := Function.update loc15 27 rSolve
  -- 6. Call iDec (srDecodeSolsToListTaskBody)
  have hpre2 : x.Pre μ2 fr :=
    { hpre with
      segX := fun idx hidx => by rw [hpre.lenX] at hidx; rw [hpres2 _ (by have := hpre.belowX; have := hpre.belowOut; omega), hpres_lt_fr _ (by have := hpre.belowX; have := hpre.belowOut; omega)]; exact hpre.segX idx (by rwa [hpre.lenX])
      segY := fun idx hidx => by rw [hpre.lenY] at hidx; rw [hpres2 _ (by have := hpre.belowY; have := hpre.belowOut; omega), hpres_lt_fr _ (by have := hpre.belowY; have := hpre.belowOut; omega)]; exact hpre.segY idx (by rwa [hpre.lenY])
      segZ := fun idx hidx => by rw [hpre.lenZ] at hidx; rw [hpres2 _ (by have := hpre.belowZ; have := hpre.belowOut; omega), hpres_lt_fr _ (by have := hpre.belowZ; have := hpre.belowOut; omega)]; exact hpre.segZ idx (by rwa [hpre.lenZ])
      segEX := fun idx hidx => by rw [hpre.lenEX] at hidx; rw [hpres2 _ (by have := hpre.belowEX; have := hpre.belowOut; omega), hpres_lt_fr _ (by have := hpre.belowEX; have := hpre.belowOut; omega)]; exact hpre.segEX idx (by rwa [hpre.lenEX])
      segEY := fun idx hidx => by rw [hpre.lenEY] at hidx; rw [hpres2 _ (by have := hpre.belowEY; have := hpre.belowOut; omega), hpres_lt_fr _ (by have := hpre.belowEY; have := hpre.belowOut; omega)]; exact hpre.segEY idx (by rwa [hpre.lenEY])
      segRQ := fun idx hidx => by rw [hpre.lenRQ] at hidx; rw [hpres2 _ (by have := hpre.belowRQ; have := hpre.belowOut; omega), hpres_lt_fr _ (by have := hpre.belowRQ; have := hpre.belowOut; omega)]; exact hpre.segRQ idx (by rwa [hpre.lenRQ]) }
  have houtLen_eq : outList.length = (listSols x).card :=
    sr_filteredRootSols_length_eq_card hpre hq hnd hcov
  have houtLen_le : outList.length ≤ x.n * x.n * x.K := by
    rw [houtLen_eq]; exact sr_card_listSols_le_n2K hpre
  have hndD : (srDecodeTriples x outList).Nodup :=
    srDecodeTriples_nodup hnd fun s hs => (Finset.mem_filter.mp ((hcov s).mp hs)).1
  have hdec_iff : ∀ t, t ∈ srDecodeTriples x outList ↔ t ∈ listSols x :=
    srDecodeTriples_mem_iff_of_filtered hpre hq hcov
  have hdecLen_eq : (srDecodeTriples x outList).length = (listSols x).card := by
    have hfin : (srDecodeTriples x outList).toFinset = listSols x := by
      ext t; rw [List.mem_toFinset]; exact hdec_iff t
    rw [← hfin, List.toFinset_card_of_nodup hndD]
  have hroom_div : (srDecodeTriples x outList).length ≤ x.outLen / 3 := by
    have := hpre.room; omega
  have h3max_le : 3 * (x.outLen / 3) ≤ x.outLen := by omega
  have hbelowOut := hpre.belowOut
  have h5le : 5 * outList.length ≤ 5 * nn * x.K := by
    have : 5 * nn * x.K = 5 * (x.n * x.n * x.K) := by dsimp only [nn]; ring
    omega
  have hDec_meets : Meets lim P iDec (dp + 1)
      [(x.n : ℤ), x.ex, x.ey, x.rq, SOLS_OUT, (outList.length : ℤ), x.out, OUT_LEN_CELL]
      μ2 (srDecodeSolsToListTaskSteps (x.n * x.n * x.K)) fun r μ3 =>
        r = ((srDecodeTriples x outList).length : ℤ) ∧
        Seg μ3 x.out (encTriples (srDecodeTriples x outList)) ∧
        (∀ a, (a < x.out ∨ x.out + x.outLen ≤ a) → a ≠ OUT_LEN_CELL → μ3 a = μ2 a) := by
    refine Meets.of_body hDec ?_
    have hD := srDecodeSolsToListTask_ends (P := P) (d := dp + 1) (w := w)
      (loc := frame [(x.n : ℤ), x.ex, x.ey, x.rq, SOLS_OUT, (outList.length : ℤ), x.out, OUT_LEN_CELL])
      (solsIn := SOLS_OUT) (outAddr := x.out) (outLenAddr := OUT_LEN_CELL) (maxOut := x.outLen / 3)
      hpre2 (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame])
      (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame])
      hsegSols hroom_div
      ⟨by have := hpre.belowEX; omega, by have := hpre.belowEY; omega,
       by have := hpre.belowRQ; omega, by omega⟩
      ⟨by omega, by omega⟩ (by omega)
      ⟨by have := hpre.belowEX; omega, by have := hpre.belowEY; omega,
       by have := hpre.belowRQ; omega, by omega⟩
      hsw hw5
    have hstep_le : srDecodeSolsToListTaskSteps outList.length ≤
        srDecodeSolsToListTaskSteps (x.n * x.n * x.K) := by
      unfold srDecodeSolsToListTaskSteps; omega
    refine hD.mono hstep_le ?_
    intro σ ⟨h0, _, hseg, hpres⟩
    exact ⟨h0, hseg, fun a ha hne => hpres a (by omega) hne⟩
  refine Ends.callLast hDec_meets ?_
    (by simp [loc16, loc15, loc14, loc13, loc12, loc11, loc10, loc9, loc8, loc7, loc6, loc5, loc4, loc3, loc2,
      Expr.Safe, Expr.val, hloc1 0 (by omega), hloc1 6 (by omega), hloc1 7 (by omega),
      hloc1 8 (by omega), hloc1 9 (by omega), hl0, hl6, hl7, hl8, hl9, hrSolve]) (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  rintro rDec μ3 ⟨hrDec, hseg3, hpres3⟩
  have hpost : listTask.Post x μ fr ((srDecodeTriples x outList).length : ℤ) μ3 := by
    refine ⟨srDecodeTriples x outList, hndD, hdec_iff, rfl, hseg3, ?_⟩
    intro a ⟨ha_lt, ha_out⟩
    rw [hpres3 a ha_out (by omega), hpres2 a ha_lt, hpres_lt_fr a ha_lt]
  simpa [hrDec] using hpost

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
* Task (b), the per-cell lift driver.
  - `sr2plLift_meets` (Drv) is the abstract Light theorem over `Sr2plData`.
  - `sr2plLift_sem` (this file) is the instance theorem. It takes a merged list `Lm`, the
    full-order child CSR `csr`, the E cells (`ECELL`/`eco`, `E_D`) and `MOD_TAB`. It returns
    `Lf` (nodup, `y ∈ Lf ↔ y ∈ srListSolsMasked ch mask`, `r = |Lf|`, records at `OUT`), and it
    leaves cells `< KEY` unchanged.
  - Its cost is `400·(|Lm| + R·J + 2^wRed + eTot + reducedSolCountMasked ch mask hw + 1)`.
  - The driver is procedure `sr2plLiftBody iCsr`, where `iCsr` holds `akkBuildCsrBody`.
  - Its 20 args are `Sr2plData.args`: MSOL nM J I RJ T_OUT L_OFF L_VAL ECELL E_D MOD Q Rb KEY OFF
    CUR VAL HEAD NEXT OUT.
  - Scratch is KEY..OUT+5nM, laid out as in `Sr2plChildIn.lay`.

1. Build `Sr2plChildIn` from the extractor post (`srExtractRootTransposedCsr_ends`).
   - Child csr: E cells = `E_CELL_OFF`/`E_D`, with per-cell nodup and a membership iff
     (hEcell; the cell index is v*J+i).
   - `hED` value range: take it from the csr `he_mem`, or from the reduce-copy input.
   - `hL1` (slice length = card ≤ 1): card ≤ len is `sr2hpr_card_le_len`, len ≤ 1 is
     `sr2hpr_L_short` (ModSr2HubPieceRedBridge, needs the root E card ≤ 1). For len ≤ card, an
     entry in range is a value `< 2^w` (L_short), so by `hl_mem_iff` it is in L.
   - `hmod`: from the MOD_TAB fill. `hLm`/`hnd`/`hseg`: from `sr2maDown_meets` and `sr2ma_list_down`.
2. Mode 0 chain:
   - extract → reduce-copy `sr2hpr_meets` (ModSr2HubPieceRed; input from `sr2hpr_in_of_extract`,
     nR=R_rect nI=J_rect nJ=I_slab w'=pc.wRed MOD=pc.MOD_TAB; it reuses L_OFF)
   - → `sr2maEncodeBody` → child at wRed+s → `sr2maDownBody` → `sr2plLift_sem` → accumulate
     (`sr2hpAcc_ends`, five-word records; `sr2hp_acc_eq_val` in ModSr2HubPieceSem gives the slot values).
   - Mode 1: extract → direct masked dictionary → accumulate.
3. Unpack the descriptor (Sr2HubPiece.descWords 0..35), then the frame (writes only ACC_* and
   cells ≥ SCR), then the steps ≤ (L.pieces pc).steps stepsC.

Lean pitfalls seen here:
* After `Ends.callThen`, later budgets contain `(List.map Expr.cost [...]).sum`. Simp them with
  `List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost`.
* `Lm[t]` with `t : Fin _` and `Lm[↑t]` are different omega atoms. Index by ℕ with an `ht` proof.
* `omega` cannot use a ℕ product cast to ℤ. Use `le_trans (by exact_mod_cast h) hw`.
* Before `rw`, use `show μ6 a = μ a` on `{loc, mem}.mem a` goals.

# R5 piece library: what the lift driver computes (`ModSr2HubPieceLiftSem`)

Part of `sr2hb_pieceLib` (`ModSr2HubStubs`), task (b).

1. `Sr2plData.steps_le`: the driver's steps are `≤ 400·(nM + RJ + Rb + eTot + Σ_t |chain t| + 1)`.
2. The instance: merged reduced solutions `Lm` of `ch.reduce hw` (masked), the full-order child
   `ch` (`SrListCsr`), its `E` cells (`ECELL`, `E_D`, from the extractor) and `MOD_TAB`.
   `sr2plD` builds the driver data; `sr2plLiftSol` is the lift `(v, i, d', j, l') ↦
   (v, i, T(i, j) − e₀, j, e₀)` with `e₀` the unique element of `L(v, j)`.
3. `sr2plLift_sem`: the driver returns a duplicate-free list of exactly the masked full solutions
   of `ch`, in at most `400·(|Lm| + R·J + 2^wRed + eTot + Iw + 1)` steps, where
   `Iw = reducedSolCountMasked ch mask hw` (each step along a chain is an unmerged tuple).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The step bound -/

lemma sr2pl_sum_range_list (n : ℕ) (g : ℕ → ℕ) :
    ∑ c ∈ Finset.range n, g c = ((List.range n).map g).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

lemma sr2pl_sum_flatMap (l : List ℕ) (g : ℕ → List ℕ) :
    (l.flatMap g).sum = (l.map fun c => (g c).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

lemma Sr2plData.sum_bkt (D : Sr2plData) (hkey : ∀ t < D.nM, D.keyF t < D.RJ) (f : ℕ → ℕ) :
    ∑ c ∈ Finset.range D.RJ, ((D.bkt c).map f).sum = ∑ t ∈ Finset.range D.nM, f t := by
  rw [sr2pl_sum_range_list, sr2pl_sum_range_list]
  have hp := ((akkCsr_flatMap_perm D.keyF D.nM D.RJ hkey).map f).sum_eq
  rw [← hp, List.map_flatMap, sr2pl_sum_flatMap]
  rfl

lemma sr2pl_telescope (f : ℕ → ℕ) (n : ℕ) (hm : ∀ c < n, f c ≤ f (c + 1)) :
    ∑ c ∈ Finset.range n, (f (c + 1) - f c) + f 0 = f n ∧ f 0 ≤ f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih fun c hc => hm c (by omega)
    have := hm n (by omega)
    rw [Finset.sum_range_succ]; constructor <;> omega

lemma Sr2plData.steps_le (D : Sr2plData) (hkey : ∀ t < D.nM, D.keyF t < D.RJ)
    (hmono : ∀ c < D.RJ, D.cellOff c ≤ D.cellOff (c + 1)) (htot : D.cellOff D.RJ ≤ D.eTot) :
    D.steps ≤ 400 * (D.nM + D.RJ + D.Rb + D.eTot +
      (∑ t ∈ Finset.range D.nM, (D.chain t).length) + 1) := by
  have hcc : ∀ c, D.cellCost c + 4 = 80 * (D.cellOff (c + 1) - D.cellOff c) +
      ((D.bkt c).map fun t => 30 * (D.chain t).length + 260).sum + 64 := fun c => by
    unfold Sr2plData.cellCost; ring
  have hs : ∑ c ∈ Finset.range D.RJ, (D.cellCost c + 4) =
      80 * ∑ c ∈ Finset.range D.RJ, (D.cellOff (c + 1) - D.cellOff c) +
      ∑ t ∈ Finset.range D.nM, (30 * (D.chain t).length + 260) + 64 * D.RJ := by
    simp only [hcc, Finset.sum_add_distrib, ← Finset.mul_sum, D.sum_bkt hkey]
    simp [mul_comm]
  have ht := sr2pl_telescope D.cellOff D.RJ hmono
  have h2 : ∑ t ∈ Finset.range D.nM, (30 * (D.chain t).length + 260) =
      30 * ∑ t ∈ Finset.range D.nM, (D.chain t).length + 260 * D.nM := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
  unfold Sr2plData.steps
  rw [hs, h2]
  omega

/-! ## 2. The instance -/

section Inst

variable {R J I w wRed : ℕ}

/-- The receiver value `e₀` of `L(v, j)` (an element; the only one when `card ≤ 1`). -/
noncomputable def sr2plE0 (ch : SrListInst R J I w) (s : SrSol R J I wRed) : ZMod (2 ^ w) :=
  if h : (ch.L s.v s.j).Nonempty then h.choose else 0

/-- The lift of a merged reduced solution. -/
noncomputable def sr2plLiftSol (ch : SrListInst R J I w) (s : SrSol R J I wRed) : SrSol R J I w :=
  ⟨s.v, s.i, ch.T s.i s.j - sr2plE0 ch s, s.j, sr2plE0 ch s⟩

/-- A field of the `t`-th merged record (`0` out of range). -/
def sr2plAt (Lm : List (SrSol R J I wRed)) (f : SrSol R J I wRed → ℕ) (t : ℕ) : ℕ :=
  (Lm[t]?.map f).getD 0

lemma sr2plAt_of_lt {Lm : List (SrSol R J I wRed)} {f : SrSol R J I wRed → ℕ} {t : ℕ}
    (h : t < Lm.length) : sr2plAt Lm f t = f Lm[t] := by
  simp [sr2plAt, List.getElem?_eq_getElem h]

/-- The driver data of the instance. -/
noncomputable def sr2plD (ch : SrListInst R J I w) {μc : ℕ → ℤ} (csr : SrListCsr ch μc)
    (Lm : List (SrSol R J I wRed)) (eco : ℕ → ℕ) (μ : ℕ → ℤ)
    (MSOL ECELL E_D MOD eTot KEY OFF CUR VAL HEAD NEXT OUT : ℕ) : Sr2plData where
  nM := Lm.length
  J := J
  I := I
  RJ := R * J
  Q := 2 ^ w
  Rb := 2 ^ wRed
  eTot := eTot
  MSOL := MSOL
  T_OUT := csr.T_TAB
  L_OFF := csr.L_OFF
  L_VAL := csr.L_VAL
  ECELL := ECELL
  E_D := E_D
  MOD := MOD
  KEY := KEY
  OFF := OFF
  CUR := CUR
  VAL := VAL
  HEAD := HEAD
  NEXT := NEXT
  OUT := OUT
  recV := sr2plAt Lm fun s => s.v.val
  recJ := sr2plAt Lm fun s => s.i.val
  recD := sr2plAt Lm fun s => s.d.val
  recI := sr2plAt Lm fun s => s.j.val
  tv := sr2plAt Lm fun s => (ch.T s.i s.j).val
  lsF := sr2plAt Lm fun s => csr.lOff (s.v.val * I + s.j.val)
  leF := sr2plAt Lm fun s => csr.lOff (s.v.val * I + s.j.val + 1)
  evF := sr2plAt Lm fun s => (sr2plE0 ch s).val
  cellOff := eco
  val := fun p => (μ (E_D + p)).toNat

/-- Memory facts of the instance (`csr` is the full-order child CSR in `μ`). -/
structure Sr2plChildIn (lim : Limits) (ch : SrListInst R J I w) (mask : Fin J → Fin I → Bool)
    (hw : wRed ≤ w) (μ : ℕ → ℤ) (csr : SrListCsr ch μ) (Lm : List (SrSol R J I wRed))
    (eco : ℕ → ℕ) (MSOL ECELL E_D MOD eTot KEY OFF CUR VAL HEAD NEXT OUT : ℕ) : Prop where
  hnd : Lm.Nodup
  hLm : ∀ s, s ∈ Lm ↔ s ∈ srListSolsMasked (ch.reduce hw) mask
  hseg : Seg μ MSOL (Lm.flatMap srSolWords)
  hL1 : ∀ (v : Fin R) (j : Fin I),
    csr.lOff (v.val * I + j.val + 1) - csr.lOff (v.val * I + j.val) = (ch.L v j).card ∧
      (ch.L v j).card ≤ 1
  heco : ∀ c ≤ R * J, μ (ECELL + c) = eco c
  hecoMono : ∀ c < R * J, eco c ≤ eco (c + 1)
  hecoTot : eco (R * J) ≤ eTot
  hED : ∀ p < eTot, 0 ≤ μ (E_D + p) ∧ μ (E_D + p) < ((2 ^ w : ℕ) : ℤ)
  hEcell : ∀ (v : Fin R) (i : Fin J),
    (∀ p₁ p₂, eco (v.val * J + i.val) ≤ p₁ → p₁ < eco (v.val * J + i.val + 1) →
      eco (v.val * J + i.val) ≤ p₂ → p₂ < eco (v.val * J + i.val + 1) →
      μ (E_D + p₁) = μ (E_D + p₂) → p₁ = p₂) ∧
    (∀ x : ZMod (2 ^ w), x ∈ ch.E v i ↔
      ∃ p, eco (v.val * J + i.val) ≤ p ∧ p < eco (v.val * J + i.val + 1) ∧ μ (E_D + p) = x.val)
  hmod : ∀ x < 2 ^ w, μ (MOD + x) = ((x % 2 ^ wRed : ℕ) : ℤ)
  lay : MSOL + 5 * Lm.length ≤ KEY ∧ ECELL + R * J + 1 ≤ KEY ∧ E_D + eTot ≤ KEY ∧
    MOD + 2 ^ w ≤ KEY ∧ csr.T_TAB + J * I ≤ KEY ∧ csr.L_OFF + R * I + 1 ≤ KEY ∧
    csr.L_VAL + csr.lOff (R * I) ≤ KEY ∧ KEY + Lm.length ≤ OFF ∧ OFF + R * J + 1 ≤ CUR ∧
    CUR + R * J ≤ VAL ∧ VAL + Lm.length ≤ HEAD ∧ HEAD + 2 ^ wRed ≤ NEXT ∧ NEXT + eTot ≤ OUT ∧
    OUT + 5 * Lm.length ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hQw : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word

/-- `sr2plX` is subtraction in `ZMod (2^w)`. -/
lemma sr2plX_eq (a b : ZMod (2 ^ w)) : sr2plX a.val b.val (2 ^ w) = (a - b).val := by
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have hx : sr2plX a.val b.val (2 ^ w) < 2 ^ w := sr2plX_lt ha hb
  have key : ((sr2plX a.val b.val (2 ^ w) : ℕ) : ZMod (2 ^ w)) = a - b := by
    unfold sr2plX
    split_ifs with h
    · rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    · rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← key, ZMod.val_natCast, Nat.mod_eq_of_lt hx]

/-- A merged solution: `L(v, j) ∋ e₀`, `l' = e₀ mod 2^wRed`, `d' = (T − e₀) mod 2^wRed`. -/
lemma sr2pl_merged_e0 {ch : SrListInst R J I w} {mask : Fin J → Fin I → Bool} {hw : wRed ≤ w}
    {s : SrSol R J I wRed} (hs : s ∈ srListSolsMasked (ch.reduce hw) mask)
    (hL1 : (ch.L s.v s.j).card ≤ 1) :
    sr2plE0 ch s ∈ ch.L s.v s.j ∧ reduceMod hw (sr2plE0 ch s) = s.l ∧
      reduceMod hw (ch.T s.i s.j - sr2plE0 ch s) = s.d ∧ mask s.i s.j = true := by
  rw [mem_srListSolsMasked] at hs
  obtain ⟨hm, -, hl, hsum⟩ := hs
  change s.l ∈ (ch.L s.v s.j).image (reduceMod hw) at hl
  change s.d + s.l = reduceMod hw (ch.T s.i s.j) at hsum
  obtain ⟨l, hlL, hlr⟩ := Finset.mem_image.mp hl
  have hne : (ch.L s.v s.j).Nonempty := ⟨l, hlL⟩
  have he0 : sr2plE0 ch s ∈ ch.L s.v s.j := by
    unfold sr2plE0; rw [dif_pos hne]; exact hne.choose_spec
  have hel : sr2plE0 ch s = l := Finset.card_le_one.mp hL1 _ he0 _ hlL
  refine ⟨he0, by rw [hel, hlr], ?_, hm⟩
  rw [map_sub, ← hsum, hel, hlr]; ring

end Inst

lemma sr2pl_idx_lt {a b R J : ℕ} (ha : a < R) (hb : b < J) : a * J + b < R * J := by
  have : (a + 1) * J ≤ R * J := Nat.mul_le_mul_right _ ha
  rw [Nat.succ_mul] at this; omega

lemma sr2pl_lOff_le {R J I w : ℕ} {ch : SrListInst R J I w} {μ : ℕ → ℤ} (csr : SrListCsr ch μ)
    {a : ℕ} (ha : a ≤ R * I) : csr.lOff a ≤ csr.lOff (R * I) := by
  suffices h : ∀ k, a + k ≤ R * I → csr.lOff a ≤ csr.lOff (a + k) by
    have := h (R * I - a) (by omega); rwa [Nat.add_sub_cancel' ha] at this
  intro k
  induction k with
  | zero => intro _; exact le_rfl
  | succ k ih => intro hk; exact (ih (by omega)).trans (csr.hlOff_mono _ (by omega))

lemma sr2pl_filterMap_nodup {α β : Type*} {f : α → Option β} :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ a' ∈ l, ∀ b, f a = some b → f a' = some b → a = a') →
      (l.filterMap f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    have ih := sr2pl_filterMap_nodup hnd.2 fun x hx y hy b h1 h2 =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) b h1 h2
    rw [List.filterMap_cons]
    rcases hfa : f a with _ | b
    · exact ih
    · refine List.nodup_cons.2 ⟨fun hb => ?_, ih⟩
      obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.1 hb
      exact hnd.1 (hinj a (List.mem_cons_self ..) a' (List.mem_cons_of_mem _ ha') b hfa hfa' ▸ ha')

section Inst2

variable {R J I w wRed : ℕ} {lim : Limits} {ch : SrListInst R J I w}
  {mask : Fin J → Fin I → Bool} {hw : wRed ≤ w} {μ : ℕ → ℤ} {csr : SrListCsr ch μ}
  {Lm : List (SrSol R J I wRed)} {eco : ℕ → ℕ}
  {MSOL ECELL E_D MOD eTot KEY OFF CUR VAL HEAD NEXT OUT : ℕ}


end Inst2

lemma sr2pl_filterMap_aux {α β : Type*} (Lm : List α) (g : α → β) (W : ℕ → List ℤ)
    (SW : β → List ℤ) (hW : ∀ t (ht : t < Lm.length), W t = SW (g Lm[t])) :
    ∀ l : List ℕ, (∀ t ∈ l, t < Lm.length) →
      (l.filterMap fun t => Lm[t]?.map g).length = l.length ∧
      l.flatMap W = (l.filterMap fun t => Lm[t]?.map g).flatMap SW
  | [], _ => by simp
  | t :: l, hl => by
    have ht := hl t (List.mem_cons_self ..)
    obtain ⟨h1, h2⟩ := sr2pl_filterMap_aux Lm g W SW hW l fun u hu => hl u (List.mem_cons_of_mem _ hu)
    rw [List.filterMap_cons, List.getElem?_eq_getElem ht, Option.map_some]
    simp only [List.length_cons, h1, List.flatMap_cons, h2, hW t ht, true_and]

/-! ## 3. Semantics of the emitted list -/

section Sem

variable {R J I w wRed : ℕ} {lim : Limits} {ch : SrListInst R J I w}
  {mask : Fin J → Fin I → Bool} {hw : wRed ≤ w} {μ : ℕ → ℤ} {csr : SrListCsr ch μ}
  {Lm : List (SrSol R J I wRed)} {eco : ℕ → ℕ}
  {MSOL ECELL E_D MOD eTot KEY OFF CUR VAL HEAD NEXT OUT : ℕ} {D : Sr2plData}

lemma sr2pl_words_eq
    (hD : D = sr2plD ch csr Lm eco μ MSOL ECELL E_D MOD eTot KEY OFF CUR VAL HEAD NEXT OUT)
    {t : ℕ} (ht : t < Lm.length) : D.words t = srSolWords (sr2plLiftSol ch Lm[t]) := by
  subst hD
  simp only [Sr2plData.words, sr2plD, sr2plAt_of_lt ht, sr2plX_eq, srSolWords, sr2plLiftSol]



lemma Sr2plData.outL_nodup (D : Sr2plData) (c : ℕ) : (D.outL c).Nodup := by
  unfold Sr2plData.outL
  refine List.nodup_flatMap.2 ⟨fun c _ => (akkCsr_bucket_nodup _ _ _).filter _, ?_⟩
  refine (List.nodup_range).imp fun {a b} hab => ?_
  intro t ha hb
  simp only [Sr2plData.emB, Sr2plData.bkt, List.mem_filter, akkCsr_bucket_mem_iff] at ha hb
  exact hab (ha.1.2.symm.trans hb.1.2)

/-- The emitted full solutions. -/
noncomputable def sr2plOut (ch : SrListInst R J I w) (Lm : List (SrSol R J I wRed))
    (D : Sr2plData) : List (SrSol R J I w) :=
  (D.outL D.RJ).filterMap fun t => Lm[t]?.map (sr2plLiftSol ch)


lemma sr2hpChain_nodup (key : ℕ → ℕ) (lo t r : ℕ) : (sr2hpChain key lo t r).Nodup := by
  unfold sr2hpChain
  exact List.nodup_reverse.2 (((List.nodup_range).filter _).map fun a b h => Nat.add_left_cancel h)



end Sem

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
# Hub2 piece callee: chain walk returning the matched position (`ModSr2Hub2CallFind`)

Part of `sr2hb2_pieceLib` (`ModSr2Hub2Stubs`). The old walk `sr2hpFindStmt`
(`ModSr2HubPieceChain`) **does not stop at the first match**: it always walks the whole chain to
`−1` and only sets a flag. `sr2hcFindStmt` is the same walk that also records, in local `rq`, the
last chain node whose value equals the target (`sr2hcLast`; inside one cell the full keys are
distinct, so this is the unique match). `sr2hcStepStmt` is the lift step `sr2plStepStmt` with this
walk, emitting the **position record** `(r', j', q, i', e₀)`: word `2` is the `E` position `q` of
the matched key instead of the key itself (the key is `E_D[q]`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The last node of `l` whose value is `x` (`0` if none). -/
def sr2hcLast (l : List ℕ) (cv : ℕ → ℤ) (x : ℤ) : ℕ :=
  l.foldl (fun a p => if cv p = x then p else a) 0

lemma sr2hcLast_gen (cv : ℕ → ℤ) (x : ℤ) (l' : List ℕ) :
    ∀ (l : List ℕ) (a : ℕ), (∀ p ∈ l, p ∈ l') → ((a ∈ l' ∧ cv a = x) ∨ x ∈ l.map cv) →
      l.foldl (fun a p => if cv p = x then p else a) a ∈ l' ∧
        cv (l.foldl (fun a p => if cv p = x then p else a) a) = x
  | [], a, _, h => by simpa using h
  | b :: l, a, hsub, h => by
    simp only [List.foldl_cons]
    have hsub' : ∀ p ∈ l, p ∈ l' := fun p hp => hsub p (List.mem_cons_of_mem _ hp)
    by_cases hb : cv b = x
    · rw [if_pos hb]
      exact sr2hcLast_gen cv x l' l b hsub' (Or.inl ⟨hsub b List.mem_cons_self, hb⟩)
    · rw [if_neg hb]
      refine sr2hcLast_gen cv x l' l a hsub' ?_
      rcases h with h | h
      · exact Or.inl h
      · simp only [List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact absurd h.symm hb
        · exact Or.inr h

lemma sr2hcLast_mem {l : List ℕ} {cv : ℕ → ℤ} {x : ℤ} (h : x ∈ l.map cv) :
    sr2hcLast l cv x ∈ l ∧ cv (sr2hcLast l cv x) = x :=
  sr2hcLast_gen cv x l l 0 (fun _ h => h) (Or.inr h)

/-- The chain walk of `sr2hpFindStmt`, also recording the last matching node in `rq`. -/
def sr2hcFindStmt (rH rX rD rr rx rt rf rq : ℕ) : Stmt :=
  .set rt (M (v rH +' v rr)) ;;
  .set rf (k 0) ;;
  .set rq (k 0) ;;
  .while (k 0 <' v rt +' k 1)
    (.ite (M (v rD +' v rt) =' v rx) (.set rf (k 1) ;; .set rq (v rt)) .skip ;;
     .set rt (M (v rX +' v rt)))

set_option maxHeartbeats 800000 in
lemma sr2hcFind_ends {lim : Limits} {P : Program} {d rH rX rD rr rx rt rf rq : ℕ}
    {HEAD NEXT CELL_D r : ℕ} {x : ℤ} {l : List ℕ} {cv : ℕ → ℤ} {loc μ : ℕ → ℤ}
    (hloc : rt ≠ rf ∧ rt ∉ [rH, rX, rD, rr, rx] ∧ rf ∉ [rH, rX, rD, rr, rx])
    (hq : rq ≠ rt ∧ rq ≠ rf ∧ rq ∉ [rH, rX, rD, rr, rx])
    (hH : loc rH = (HEAD : ℤ)) (hX : loc rX = (NEXT : ℤ)) (hD : loc rD = (CELL_D : ℤ))
    (hr : loc rr = (r : ℤ)) (hx : loc rx = x)
    (hwalk : sr2hpWalk μ NEXT (μ (HEAD + r)) l)
    (hcv : ∀ q ∈ l, μ (CELL_D + q) = cv q)
    (hsp : HEAD + r < lim.space ∧ ∀ q ∈ l, NEXT + q < lim.space ∧ CELL_D + q < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word) :
    Ends lim P d (sr2hcFindStmt rH rX rD rr rx rt rf rq) ⟨loc, μ⟩ (30 * l.length + 40) fun σ =>
      σ.mem = μ ∧ σ.loc rf = (if x ∈ l.map cv then 1 else 0) ∧
      σ.loc rq = (sr2hcLast l cv x : ℤ) ∧
      (∀ i, i ≠ rt → i ≠ rf → i ≠ rq → σ.loc i = loc i) := by
  classical
  obtain ⟨htf, htn, hfn⟩ := hloc
  obtain ⟨hqt, hqf, hqn⟩ := hq
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at htn hfn hqn
  unfold sr2hcFindStmt
  have gaH : SrGives lim ⟨loc, μ⟩ (v rH +' v rr) ((HEAD + r : ℕ) : ℤ) :=
    sr_gv_addN (sr_gv_var hH) (sr_gv_var hr) (by omega)
  refine sr_setThen (μ (HEAD + r)) ?_ (sr_gv_load gaH hsp.1 rfl) (by light_time)
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let I (i : ℕ) (σ : State) : Prop :=
    i ≤ l.length ∧ σ.mem = μ ∧ sr2hpWalk μ NEXT (σ.loc rt) (l.drop i) ∧
      σ.loc rf = (if x ∈ (l.take i).map cv then 1 else 0) ∧
      σ.loc rq = (((l.take i).foldl (fun a p => if cv p = x then p else a) 0 : ℕ) : ℤ) ∧
      (∀ j, j ≠ rt → j ≠ rf → j ≠ rq → σ.loc j = loc j)
  have hmono : ∀ T₁ T₂, T₁ ≤ T₂ → ∀ σ, Ends lim P d (.while (k 0 <' v rt +' k 1)
      (.ite (M (v rD +' v rt) =' v rx) (.set rf (k 1) ;; .set rq (v rt)) .skip ;; .set rt (M (v rX +' v rt))))
      σ T₁ (fun σ => σ.mem = μ ∧ σ.loc rf = (if x ∈ l.map cv then 1 else 0) ∧
        σ.loc rq = (sr2hcLast l cv x : ℤ) ∧
        (∀ i, i ≠ rt → i ≠ rf → i ≠ rq → σ.loc i = loc i)) → Ends lim P d (.while (k 0 <' v rt +' k 1)
      (.ite (M (v rD +' v rt) =' v rx) (.set rf (k 1) ;; .set rq (v rt)) .skip ;; .set rt (M (v rX +' v rt))))
      σ T₂ (fun σ => σ.mem = μ ∧ σ.loc rf = (if x ∈ l.map cv then 1 else 0) ∧
        σ.loc rq = (sr2hcLast l cv x : ℤ) ∧
        (∀ i, i ≠ rt → i ≠ rf → i ≠ rq → σ.loc i = loc i)) := fun _ _ h _ e => e.mono h fun _ h => h
  have hfold : ∀ i (hi : i < l.length), (l.take (i + 1)).foldl (fun a p => if cv p = x then p else a) 0 =
      if cv l[i] = x then l[i] else (l.take i).foldl (fun a p => if cv p = x then p else a) 0 := by
    intro i hi
    rw [List.take_succ_eq_append_getElem hi, List.foldl_append]; rfl
  refine hmono _ _ ?_ _ (Ends.whileConst I l.length 24 ⟨Nat.zero_le _, rfl, ?_, ?_, ?_, ?_⟩ ?_ ?_ le_rfl)
  · simp only [Cond.cost, Expr.cost]; omega
  · simpa [Function.update_of_ne htf, Function.update_of_ne (Ne.symm hqt)] using hwalk
  · simp [Function.update_of_ne (Ne.symm hqf)]
  · simp
  · intro j h1 h2 h3
    simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
  · intro i ⟨loci, μi⟩ hi ⟨_, hμi, hwi, hfi, hqi, hoth⟩
    dsimp only at hμi hwi hfi hqi hoth
    subst μi
    obtain ⟨hti, hwnext⟩ := sr2hpWalk_drop hi hwi
    have hq := List.getElem_mem hi
    obtain ⟨hspN, hspD⟩ := hsp.2 _ hq
    refine ⟨⟨by simp [Expr.Safe]; omega, ⟨trivial, by simp [Expr.Safe]; omega, ?_⟩⟩, ?_, ?_⟩
    · simp only [Op.eval, Expr.val, hti]; rw [abs_le]; constructor <;> omega
    · simp only [Cond.Holds, Expr.val, Op.eval, hti]; omega
    have gD : loci rD = (CELL_D : ℤ) :=
      (hoth rD (Ne.symm htn.2.2.1) (Ne.symm hfn.2.2.1) (Ne.symm hqn.2.2.1)).trans hD
    have gX : loci rX = (NEXT : ℤ) :=
      (hoth rX (Ne.symm htn.2.1) (Ne.symm hfn.2.1) (Ne.symm hqn.2.1)).trans hX
    have gx : loci rx = x :=
      (hoth rx (Ne.symm htn.2.2.2.2) (Ne.symm hfn.2.2.2.2) (Ne.symm hqn.2.2.2.2)).trans hx
    have gaD : SrGives lim ⟨loci, μ⟩ (v rD +' v rt) ((CELL_D + l[i] : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var gD) (sr_gv_var hti) (by omega)
    have hcond_safe : (M (v rD +' v rt) =' v rx).Safe lim ⟨loci, μ⟩ :=
      ⟨(sr_gv_load gaD hspD rfl).1, trivial⟩
    have htake : (l.take (i + 1)).map cv = (l.take i).map cv ++ [cv l[i]] := by
      rw [List.take_succ_eq_append_getElem hi, List.map_append]; rfl
    have hfi' := hfold i hi
    refine sr_next 15 (Ends.ite (Q := fun σ => σ.mem = μ ∧ σ.loc rt = loci rt ∧
        σ.loc rf = (if x ∈ (l.take (i + 1)).map cv then 1 else 0) ∧
        σ.loc rq = (((l.take (i + 1)).foldl (fun a p => if cv p = x then p else a) 0 : ℕ) : ℤ) ∧
        ∀ j, j ≠ rt → j ≠ rf → j ≠ rq → σ.loc j = loc j) 6 hcond_safe ?_ ?_ ?_) (by omega) ?_
    · intro hc
      simp only [Cond.Holds, Expr.val, hti, gx, gaD.2] at hc
      have hcx : cv l[i] = x := by rw [← hcv _ hq, hc.symm]; simp [Expr.val, gD, hti]
      refine sr_setThen 1 ?_ (sr_gv_const (c := 1) hw1) (by light_time)
      have hti' : Function.update loci rf 1 rt = (l[i] : ℤ) := by
        rw [Function.update_of_ne htf]; exact hti
      refine sr_set (l[i] : ℤ) ⟨rfl, ?_, ?_, ?_, ?_⟩ (sr_gv_var hti') (by light_time)
      · simp [Function.update_of_ne (Ne.symm hqt), Function.update_of_ne htf]
      · simp only [Function.update_of_ne (Ne.symm hqf), Function.update_self, htake,
          List.mem_append, List.mem_singleton]
        rw [if_pos (Or.inr hcx.symm)]
      · simp only [Function.update_self]; rw [hfi', if_pos hcx]
      · intro j h1 h2 h3
        simp only [Function.update_of_ne h3, Function.update_of_ne h2]; exact hoth j h1 h2 h3
    · intro hc
      simp only [Cond.Holds, Expr.val, hti, gx] at hc
      have hne : x ≠ cv l[i] := by
        rw [← hcv _ hq]; intro h; apply hc; simp [Expr.val, gD, hti, ← h]
      refine Ends.skip ⟨rfl, rfl, ?_, ?_, hoth⟩
      · show loci rf = _
        rw [hfi, htake]
        simp only [List.mem_append, List.mem_singleton, hne, or_false]
      · show loci rq = _
        rw [hqi, hfi', if_neg (Ne.symm hne)]
    · simp only [Cond.cost, Expr.cost]; omega
    · rintro ⟨locj, μj⟩ ⟨hμj, htj, hfj, hqj, hothj⟩
      dsimp only at hμj htj hfj hqj hothj
      subst μj
      have gX' : locj rX = (NEXT : ℤ) :=
        (hothj rX (Ne.symm htn.2.1) (Ne.symm hfn.2.1) (Ne.symm hqn.2.1)).trans hX
      have gaX : SrGives lim ⟨locj, μ⟩ (v rX +' v rt) ((NEXT + l[i] : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var gX') (sr_gv_var (htj.trans hti)) (by omega)
      refine sr_set (μ (NEXT + l[i])) ⟨by omega, rfl, by simpa using hwnext, ?_, ?_, ?_⟩
        (sr_gv_load gaX hspN rfl) (by light_time)
      · simp only [Function.update_of_ne (Ne.symm htf)]; exact hfj
      · simp only [Function.update_of_ne hqt]; exact hqj
      · intro j h1 h2 h3; simp only [Function.update_of_ne h1]; exact hothj j h1 h2 h3
  · intro ⟨locf, μf⟩ ⟨_, hμf, hwf, hff, hqf', hothf⟩
    dsimp only at hμf hwf hff hqf' hothf
    rw [List.drop_length] at hwf
    have ht : locf rt = -1 := hwf
    refine ⟨⟨by simp [Expr.Safe]; omega, ⟨trivial, by simp [Expr.Safe]; omega, ?_⟩⟩, ?_, hμf, ?_, ?_, hothf⟩
    · simp [Op.eval, Expr.val, ht]; omega
    · simp [Cond.Holds, Expr.val, Op.eval, ht]
    · show locf rf = _; rw [hff, List.take_length]
    · show locf rq = _; rw [hqf', List.take_length]; rfl

/-! ## The lift step with position records -/

/-- Store `(r', j', q, i', e₀)` (locals `30, 31, 41, 33, 36`) at `OUT + 5·cnt`, then `cnt += 1`. -/
def sr2hcEmitStmt : Stmt :=
  .set 40 (v 19 +' k 5 *' v 21) ;;
  .store (v 40) (v 30) ;;
  .store (v 40 +' k 1) (v 31) ;;
  .store (v 40 +' k 2) (v 41) ;;
  .store (v 40 +' k 3) (v 33) ;;
  .store (v 40 +' k 4) (v 36) ;;
  .set 21 (v 21 +' k 1)

set_option maxHeartbeats 800000 in
lemma sr2hcEmit_ends {lim : Limits} {P : Program} {d OUT cnt : ℕ} {loc μ : ℕ → ℤ}
    (h19 : loc 19 = (OUT : ℤ)) (h21 : loc 21 = (cnt : ℤ))
    (hsp : OUT + 5 * cnt + 5 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Ends lim P d sr2hcEmitStmt ⟨loc, μ⟩ 40 fun σ =>
      σ.loc 21 = ((cnt + 1 : ℕ) : ℤ) ∧ (∀ i, i ≠ 21 → i ≠ 40 → σ.loc i = loc i) ∧
      (∀ a, (a < OUT + 5 * cnt ∨ OUT + 5 * cnt + 5 ≤ a) → σ.mem a = μ a) ∧
      Seg σ.mem (OUT + 5 * cnt) [loc 30, loc 31, loc 41, loc 33, loc 36] := by
  unfold sr2hcEmitStmt
  have hw5 : (5 : ℤ) ≤ lim.word := by omega
  have g5 : SrGives lim ⟨loc, μ⟩ (k 5 *' v 21) ((5 * cnt : ℕ) : ℤ) :=
    sr_gv_mulN (sr_gv_const (c := 5) hw5) (sr_gv_var h21) (by omega)
  refine sr_setThen ((OUT + 5 * cnt : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var h19) g5 (by omega))
    (by light_time)
  set B := OUT + 5 * cnt with hB
  set l1 := Function.update loc 40 ((B : ℕ) : ℤ) with hl1
  have g40 : l1 40 = ((B : ℕ) : ℤ) := by simp [hl1]
  have gB : ∀ (j : ℕ) (μ' : ℕ → ℤ), j ≤ 4 → (j : ℤ) ≤ lim.word →
      SrGives lim ⟨l1, μ'⟩ (v 40 +' k j) ((B + j : ℕ) : ℤ) := fun j μ' hj hjw =>
    sr_gv_addN (sr_gv_var g40) (sr_gv_const hjw) (by omega)
  have gB0 : ∀ μ' : ℕ → ℤ, SrGives lim ⟨l1, μ'⟩ (v 40) ((B : ℕ) : ℤ) := fun _ => sr_gv_var g40
  refine sr_storeThen B (l1 30) ?_ ⟨gB0 μ, sr_gv_var rfl, by omega⟩ (by light_time)
  refine sr_storeThen (B + 1) (l1 31) ?_ ⟨gB 1 _ (by omega) (by omega), sr_gv_var rfl, by omega⟩
    (by light_time)
  refine sr_storeThen (B + 2) (l1 41) ?_ ⟨gB 2 _ (by omega) (by omega), sr_gv_var rfl, by omega⟩
    (by light_time)
  refine sr_storeThen (B + 3) (l1 33) ?_ ⟨gB 3 _ (by omega) (by omega), sr_gv_var rfl, by omega⟩
    (by light_time)
  refine sr_storeThen (B + 4) (l1 36) ?_ ⟨gB 4 _ (by omega) (by omega), sr_gv_var rfl, by omega⟩
    (by light_time)
  have g21 : l1 21 = (cnt : ℤ) := by simp [hl1, h21]
  refine sr_set ((cnt + 1 : ℕ) : ℤ) ?_
    (sr_gv_addN (sr_gv_var g21) (sr_gv_const (c := 1) (by omega)) (by omega)) (by light_time)
  have e30 : l1 30 = loc 30 := by simp [hl1]
  have e31 : l1 31 = loc 31 := by simp [hl1]
  have e33 : l1 33 = loc 33 := by simp [hl1]
  have e36 : l1 36 = loc 36 := by simp [hl1]
  have e41 : l1 41 = loc 41 := by simp [hl1]
  refine ⟨by simp, fun i h1 h2 => ?_, fun a ha => ?_, ?_⟩
  · simp [Function.update_of_ne h1, hl1, Function.update_of_ne h2]
  · dsimp only
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    dsimp only
    interval_cases i
    · simp [e30]
    · simp [e31]
    · simp [e41]
    · simp [e33]
    · simp [e36]

/-- One lift step (`sr2plStepStmt` emitting the position record). -/
def sr2hcStepStmt : Stmt :=
  .set 28 (M (v 16 +' v 24)) ;;
  .set 29 (v 0 +' k 5 *' v 28) ;;
  .set 30 (M (v 29)) ;;
  .set 31 (M (v 29 +' k 1)) ;;
  .set 32 (M (v 29 +' k 2)) ;;
  .set 33 (M (v 29 +' k 3)) ;;
  .set 34 (M (v 5 +' v 31 *' v 3 +' v 33)) ;;
  .set 35 (M (v 6 +' v 30 *' v 3 +' v 33)) ;;
  .ite (v 35 <' M (v 6 +' v 30 *' v 3 +' v 33 +' k 1))
    (.set 36 (M (v 7 +' v 35)) ;;
     .ite (v 34 <' v 36) (.set 37 (v 34 +' v 11 -' v 36)) (.set 37 (v 34 -' v 36)) ;;
     sr2hcFindStmt 17 18 9 32 37 38 39 41 ;;
     .ite (v 39 =' k 1) sr2hcEmitStmt .skip)
    .skip

set_option maxHeartbeats 1600000 in
lemma sr2hcStep_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ}
    {MSOL I T_OUT L_OFF L_VAL E_D Q VAL HEAD NEXT OUT m cnt t rv rj rd ri Tv ls le ev : ℕ}
    {l : List ℕ} {cv : ℕ → ℤ}
    (h0 : loc 0 = MSOL) (h3 : loc 3 = I) (h5 : loc 5 = T_OUT) (h6 : loc 6 = L_OFF)
    (h7 : loc 7 = L_VAL) (h9 : loc 9 = E_D) (h11 : loc 11 = Q) (h16 : loc 16 = VAL)
    (h17 : loc 17 = HEAD) (h18 : loc 18 = NEXT) (h19 : loc 19 = OUT) (h21 : loc 21 = cnt)
    (h24 : loc 24 = m)
    (hVAL : μ (VAL + m) = t)
    (hrec : μ (MSOL + 5 * t) = rv ∧ μ (MSOL + 5 * t + 1) = rj ∧ μ (MSOL + 5 * t + 2) = rd ∧
      μ (MSOL + 5 * t + 3) = ri)
    (hT : μ (T_OUT + rj * I + ri) = Tv) (hls : μ (L_OFF + rv * I + ri) = ls)
    (hle : μ (L_OFF + rv * I + ri + 1) = le)
    (hev : ls < le → μ (L_VAL + ls) = ev ∧ L_VAL + ls < lim.space)
    (hTQ : Tv < Q) (heQ : ev < Q)
    (hwalk : sr2hpWalk μ NEXT (μ (HEAD + rd)) l) (hcv : ∀ q ∈ l, μ (E_D + q) = cv q)
    (hsp : VAL + m < lim.space ∧ MSOL + 5 * t + 3 < lim.space ∧ T_OUT + rj * I + ri < lim.space ∧
      L_OFF + rv * I + ri + 1 < lim.space ∧ HEAD + rd < lim.space ∧
      (∀ q ∈ l, NEXT + q < lim.space ∧ E_D + q < lim.space) ∧ OUT + 5 * cnt + 5 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hQw : ((2 * Q : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d sr2hcStepStmt ⟨loc, μ⟩ (30 * l.length + 250) fun σ =>
      σ.loc 21 = ((cnt + if sr2plEm ls le Tv ev Q l cv then 1 else 0 : ℕ) : ℤ) ∧
      (∀ i < 28, i ≠ 21 → σ.loc i = loc i) ∧
      (∀ a, (a < OUT + 5 * cnt ∨ OUT + 5 * cnt + 5 ≤ a) → σ.mem a = μ a) ∧
      (sr2plEm ls le Tv ev Q l cv →
        Seg σ.mem (OUT + 5 * cnt) [(rv : ℤ), rj, ((sr2hcLast l cv ((sr2plX Tv ev Q : ℕ) : ℤ) : ℕ) : ℤ), ri, ev]) := by
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := hsp
  obtain ⟨r0, r1, r2, r3⟩ := hrec
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  have hw5 : (5 : ℤ) ≤ lim.word := by omega
  unfold sr2hcStepStmt
  -- t := VAL[m]
  refine sr_setThen (t : ℤ) ?_
    (sr_gv_load (sr_gv_addN (sr_gv_var h16) (sr_gv_var h24) (by omega)) hs1 hVAL) (by light_time)
  set l1 := Function.update loc 28 (t : ℤ) with hl1
  have g0 : l1 0 = MSOL := by simp [hl1, h0]
  have g28 : l1 28 = t := by simp [hl1]
  refine sr_setThen ((MSOL + 5 * t : ℕ) : ℤ) ?_
    (sr_gv_addN (sr_gv_var g0) (sr_gv_mulN (sr_gv_const (c := 5) hw5) (sr_gv_var g28) (by omega))
      (by omega)) (by light_time)
  set l2 := Function.update l1 29 ((MSOL + 5 * t : ℕ) : ℤ) with hl2
  have g29 : l2 29 = ((MSOL + 5 * t : ℕ) : ℤ) := by simp [hl2]
  have gw : ∀ j : ℕ, j ≤ 3 → ∀ loc' : ℕ → ℤ, loc' 29 = ((MSOL + 5 * t : ℕ) : ℤ) →
      SrGives lim ⟨loc', μ⟩ (v 29 +' k j) ((MSOL + 5 * t + j : ℕ) : ℤ) := fun j hj loc' h =>
    sr_gv_addN (sr_gv_var h) (sr_gv_const (by omega)) (by omega)
  refine sr_setThen (rv : ℤ) ?_ (sr_gv_load (sr_gv_var g29) (by omega) r0) (by light_time)
  set l3 := Function.update l2 30 (rv : ℤ) with hl3
  refine sr_setThen (rj : ℤ) ?_ (sr_gv_load (gw 1 (by omega) l3 (by simp [hl3, g29])) (by omega) r1)
    (by light_time)
  set l4 := Function.update l3 31 (rj : ℤ) with hl4
  refine sr_setThen (rd : ℤ) ?_ (sr_gv_load (gw 2 (by omega) l4 (by simp [hl4, hl3, g29])) (by omega) r2)
    (by light_time)
  set l5 := Function.update l4 32 (rd : ℤ) with hl5
  refine sr_setThen (ri : ℤ) ?_
    (sr_gv_load (gw 3 (by omega) l5 (by simp [hl5, hl4, hl3, g29])) (by omega) r3) (by light_time)
  set l6 := Function.update l5 33 (ri : ℤ) with hl6
  have f3 : l6 3 = I := by simp [hl6, hl5, hl4, hl3, hl2, hl1, h3]
  have f5 : l6 5 = T_OUT := by simp [hl6, hl5, hl4, hl3, hl2, hl1, h5]
  have f6 : l6 6 = L_OFF := by simp [hl6, hl5, hl4, hl3, hl2, hl1, h6]
  have f30 : l6 30 = rv := by simp [hl6, hl5, hl4, hl3]
  have f31 : l6 31 = rj := by simp [hl6, hl5, hl4]
  have f33 : l6 33 = ri := by simp [hl6]
  have gTa : SrGives lim ⟨l6, μ⟩ (v 5 +' v 31 *' v 3 +' v 33) ((T_OUT + rj * I + ri : ℕ) : ℤ) :=
    sr_gv_addN (sr_gv_addN (sr_gv_var f5) (sr_gv_mulN (sr_gv_var f31) (sr_gv_var f3) (by omega))
      (by omega)) (sr_gv_var f33) (by omega)
  refine sr_setThen (Tv : ℤ) ?_ (sr_gv_load gTa hs3 hT) (by light_time)
  set l7 := Function.update l6 34 (Tv : ℤ) with hl7
  have gLa : ∀ loc' : ℕ → ℤ, loc' 6 = L_OFF → loc' 30 = rv → loc' 3 = I → loc' 33 = ri →
      SrGives lim ⟨loc', μ⟩ (v 6 +' v 30 *' v 3 +' v 33) ((L_OFF + rv * I + ri : ℕ) : ℤ) :=
    fun loc' a b c e => sr_gv_addN (sr_gv_addN (sr_gv_var a)
      (sr_gv_mulN (sr_gv_var b) (sr_gv_var c) (by omega)) (by omega)) (sr_gv_var e) (by omega)
  have f7 : ∀ i, i ≠ 34 → l7 i = l6 i := fun i hi => by simp [hl7, Function.update_of_ne hi]
  refine sr_setThen (ls : ℤ) ?_
    (sr_gv_load (gLa l7 ((f7 6 (by decide)).trans f6) ((f7 30 (by decide)).trans f30)
      ((f7 3 (by decide)).trans f3) ((f7 33 (by decide)).trans f33)) (by omega) hls) (by light_time)
  set l8 := Function.update l7 35 (ls : ℤ) with hl8
  have f8 : ∀ i, i ≠ 35 → i ≠ 34 → l8 i = l6 i := fun i h1 h2 => by
    simp [hl8, Function.update_of_ne h1, f7 i h2]
  have gLe : SrGives lim ⟨l8, μ⟩ (v 6 +' v 30 *' v 3 +' v 33 +' k 1)
      ((L_OFF + rv * I + ri + 1 : ℕ) : ℤ) :=
    sr_gv_addN (gLa l8 ((f8 6 (by decide) (by decide)).trans f6) ((f8 30 (by decide) (by decide)).trans f30)
      ((f8 3 (by decide) (by decide)).trans f3) ((f8 33 (by decide) (by decide)).trans f33))
      (sr_gv_const (c := 1) hw1) (by omega)
  have gle : SrGives lim ⟨l8, μ⟩ (M (v 6 +' v 30 *' v 3 +' v 33 +' k 1)) (le : ℤ) :=
    sr_gv_load gLe hs4 hle
  have g35 : l8 35 = ls := by simp [hl8]
  -- the post when nothing is emitted
  have hpost_none : ¬ sr2plEm ls le Tv ev Q l cv → ∀ loc' : ℕ → ℤ,
      (∀ i < 28, loc' i = loc i) →
      (fun σ : State => σ.loc 21 = ((cnt + if sr2plEm ls le Tv ev Q l cv then 1 else 0 : ℕ) : ℤ) ∧
        (∀ i < 28, i ≠ 21 → σ.loc i = loc i) ∧
        (∀ a, (a < OUT + 5 * cnt ∨ OUT + 5 * cnt + 5 ≤ a) → σ.mem a = μ a) ∧
        (sr2plEm ls le Tv ev Q l cv →
          Seg σ.mem (OUT + 5 * cnt) [(rv : ℤ), rj, ((sr2hcLast l cv ((sr2plX Tv ev Q : ℕ) : ℤ) : ℕ) : ℤ), ri, ev])) ⟨loc', μ⟩ := by
    intro hne loc' hlc
    refine ⟨?_, fun i hi _ => hlc i hi, fun _ _ => rfl, fun h => absurd h hne⟩
    rw [if_neg hne, Nat.add_zero]; exact (hlc 21 (by decide)).trans h21
  have l8_lt : ∀ i < 28, l8 i = loc i := fun i hi => by
    simp [hl8, hl7, hl6, hl5, hl4, hl3, hl2, hl1, Function.update_of_ne (show i ≠ 35 by omega),
      Function.update_of_ne (show i ≠ 34 by omega), Function.update_of_ne (show i ≠ 33 by omega),
      Function.update_of_ne (show i ≠ 32 by omega), Function.update_of_ne (show i ≠ 31 by omega),
      Function.update_of_ne (show i ≠ 30 by omega), Function.update_of_ne (show i ≠ 29 by omega),
      Function.update_of_ne (show i ≠ 28 by omega)]
  refine Ends.ite (30 * l.length + 120) ⟨trivial, gle.1⟩ ?_ ?_ (by simp only [Cond.cost, Expr.cost]; omega)
  swap
  · intro hc
    change ¬ (v 35).val ⟨l8, μ⟩ < (M (v 6 +' v 30 *' v 3 +' v 33 +' k 1)).val ⟨l8, μ⟩ at hc
    rw [gle.2] at hc
    change ¬ l8 35 < _ at hc
    rw [g35] at hc
    refine Ends.skip (hpost_none (fun h => hc (by exact_mod_cast h.1)) l8 l8_lt)
  intro hc
  change (v 35).val ⟨l8, μ⟩ < (M (v 6 +' v 30 *' v 3 +' v 33 +' k 1)).val ⟨l8, μ⟩ at hc
  rw [gle.2] at hc
  change l8 35 < _ at hc
  rw [g35] at hc
  have hlt : ls < le := by exact_mod_cast hc
  obtain ⟨hevm, hsev⟩ := hev hlt
  have f7' : l8 7 = L_VAL := (f8 7 (by decide) (by decide)).trans
    (by simp [hl6, hl5, hl4, hl3, hl2, hl1, h7])
  refine sr_setThen (ev : ℤ) ?_
    (sr_gv_load (sr_gv_addN (sr_gv_var f7') (sr_gv_var g35) (by omega)) hsev hevm) (by light_time)
  set l9 := Function.update l8 36 (ev : ℤ) with hl9
  have f9 : ∀ i, i ≠ 36 → l9 i = l8 i := fun i hi => by simp [hl9, Function.update_of_ne hi]
  have g34 : l9 34 = Tv := by rw [f9 34 (by decide)]; simp [hl8, hl7]
  have g36 : l9 36 = ev := by simp [hl9]
  have l9_lt : ∀ i < 28, l9 i = loc i := fun i hi => by rw [f9 i (by omega)]; exact l8_lt i hi
  have g11 : l9 11 = Q := (l9_lt 11 (by decide)).trans h11
  set x := sr2plX Tv ev Q with hx
  have hxQ : x < Q := sr2plX_lt hTQ heQ
  refine sr_next 10 (Q1 := fun σ => σ.mem = μ ∧ σ.loc = Function.update l9 37 (x : ℤ)) ?_ (by simp only [Expr.cost]; omega) ?_
  · refine Ends.ite 6 ⟨trivial, trivial⟩ ?_ ?_ (by simp only [Cond.cost, Expr.cost]; omega)
    · intro hc
      change l9 34 < l9 36 at hc
      rw [g34, g36] at hc
      have hlt' : Tv < ev := by exact_mod_cast hc
      have hxv : x = Tv + Q - ev := by rw [hx, sr2plX, if_pos hlt']
      refine sr_set ((Tv + Q - ev : ℕ) : ℤ) ⟨rfl, by rw [hxv]⟩
        (sr_gv_subN (sr_gv_addN (sr_gv_var g34) (sr_gv_var g11) (by omega)) (sr_gv_var g36)
          (by omega) (by omega)) (by light_time)
    · intro hc
      change ¬ l9 34 < l9 36 at hc
      rw [g34, g36] at hc
      have hlt' : ¬ Tv < ev := by exact_mod_cast hc
      have hxv : x = Tv - ev := by rw [hx, sr2plX, if_neg hlt']
      refine sr_set ((Tv - ev : ℕ) : ℤ) ⟨rfl, by rw [hxv]⟩
        (sr_gv_subN (sr_gv_var g34) (sr_gv_var g36) (by omega) (by omega)) (by light_time)
  rintro ⟨l10, μ10⟩ ⟨hμ10, hl10⟩
  dsimp only at hμ10 hl10
  subst hμ10 hl10
  have f10 : ∀ i, i ≠ 37 → Function.update l9 37 (x : ℤ) i = l9 i := fun i hi => by
    simp [Function.update_of_ne hi]
  have e17 : Function.update l9 37 (x : ℤ) 17 = HEAD := (f10 17 (by decide)).trans ((l9_lt 17 (by decide)).trans h17)
  have e18 : Function.update l9 37 (x : ℤ) 18 = NEXT := (f10 18 (by decide)).trans ((l9_lt 18 (by decide)).trans h18)
  have e9 : Function.update l9 37 (x : ℤ) 9 = E_D := (f10 9 (by decide)).trans ((l9_lt 9 (by decide)).trans h9)
  have e32 : Function.update l9 37 (x : ℤ) 32 = rd := by
    rw [f10 32 (by decide), f9 32 (by decide), f8 32 (by decide) (by decide)]; simp [hl6, hl5]
  have e37 : Function.update l9 37 (x : ℤ) 37 = x := by simp
  refine sr_next (30 * l.length + 40)
    (sr2hcFind_ends (rH := 17) (rX := 18) (rD := 9) (rr := 32) (rx := 37) (rt := 38) (rf := 39)
      (rq := 41) (by decide) (by decide) e17 e18 e9 e32 e37 hwalk hcv ⟨hs5, hs6⟩ hsw hw1) (by simp only [Expr.cost]; omega) ?_
  rintro ⟨l11, μ11⟩ ⟨hμ11, hf11, hq11, ho11⟩
  dsimp only at hμ11 hf11 hq11 ho11
  subst hμ11
  have l11_lt : ∀ i < 28, l11 i = loc i := fun i hi => by
    rw [ho11 i (by omega) (by omega) (by omega), f10 i (by omega)]; exact l9_lt i hi
  refine Ends.ite 40 ⟨trivial, sr_gv_const (c := 1) hw1 |>.1⟩ ?_ ?_
    (by simp only [Cond.cost, Expr.cost]; omega)
  · intro hc
    change l11 39 = ((1 : ℕ) : ℤ) at hc
    rw [hf11] at hc
    have hmem : ((x : ℕ) : ℤ) ∈ l.map cv := by
      by_contra hn; rw [if_neg hn] at hc; norm_num at hc
    have hem : sr2plEm ls le Tv ev Q l cv := ⟨hlt, hmem⟩
    refine (sr2hcEmit_ends (OUT := OUT) (cnt := cnt) ((l11_lt 19 (by decide)).trans h19)
      ((l11_lt 21 (by decide)).trans h21) hs7 hsw).mono le_rfl ?_
    rintro ⟨l12, μ12⟩ ⟨h21', ho12, hm12, hseg⟩
    dsimp only at h21' ho12 hm12 hseg
    refine ⟨by show l12 21 = _; rw [h21', if_pos hem], fun i hi hi21 => ?_, hm12, fun _ => ?_⟩
    · show l12 i = _; rw [ho12 i hi21 (by omega)]; exact l11_lt i hi
    · have a30 : l11 30 = rv := by
        rw [ho11 30 (by decide) (by decide) (by decide), f10 30 (by decide), f9 30 (by decide),
          f8 30 (by decide) (by decide)]; exact f30
      have a31 : l11 31 = rj := by
        rw [ho11 31 (by decide) (by decide) (by decide), f10 31 (by decide), f9 31 (by decide),
          f8 31 (by decide) (by decide)]; exact f31
      have a33 : l11 33 = ri := by
        rw [ho11 33 (by decide) (by decide) (by decide), f10 33 (by decide), f9 33 (by decide),
          f8 33 (by decide) (by decide)]; exact f33
      have a36 : l11 36 = ev := by
        rw [ho11 36 (by decide) (by decide) (by decide), f10 36 (by decide)]; exact g36
      rw [a30, a31, a33, a36, hq11] at hseg
      exact hseg
  · intro hc
    change ¬ l11 39 = ((1 : ℕ) : ℤ) at hc
    rw [hf11] at hc
    have hnem : ¬ sr2plEm ls le Tv ev Q l cv := by
      rintro ⟨-, hm⟩; rw [if_pos hm] at hc; exact hc rfl
    exact Ends.skip (hpost_none hnem l11 l11_lt)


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
# Hub2 piece callee: the lift driver with position records (`ModSr2Hub2CallLift`)

Part of `sr2hb2_pieceLib`. A copy of the lift driver (`ModSr2HubPieceLift{Cell,Loop,Drv}`) whose
step is `sr2hcStepStmt`: the emitted record of a lifted merged solution `t` is
`Sr2plData.hcWords t = (r', j', q, i', e₀)`, where `q` is the last node of the walked chain with
the full key (`sr2hcLast`). The data (`Sr2plData`, `Sr2plIn`, `Sr2plIn0`, `outL`, `cellCost`,
`steps`, `args`) and the step budget are the old ones.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The position record emitted for the merged record `t`. -/
def Sr2plData.hcWords (D : Sr2plData) (t : ℕ) : List ℤ :=
  [(D.recV t : ℤ), D.recJ t,
    ((sr2hcLast (D.chain t) (fun q => (D.val q : ℤ)) ((sr2plX (D.tv t) (D.evF t) D.Q : ℕ) : ℤ) : ℕ) : ℤ),
    D.recI t, D.evF t]

lemma sr2hc_flatMap_words_length (D : Sr2plData) (l : List ℕ) :
    (l.flatMap D.hcWords).length = 5 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih, Sr2plData.hcWords]; ring

/-- Run the lift step on the bucket entries `m ∈ [OFF[c], OFF[c + 1])`. -/
def sr2hcBktStmt : Stmt :=
  .set 24 (M (v 14 +' v 20)) ;;
  .set 25 (M (v 14 +' v 20 +' k 1)) ;;
  .while (v 24 <' v 25) (sr2hcStepStmt ;; .set 24 (v 24 +' k 1))

set_option maxHeartbeats 3200000 in
lemma sr2hcBkt_ends {lim : Limits} {P : Program} {d : ℕ} {D : Sr2plData} {loc μ μ0 : ℕ → ℤ}
    {c cnt0 : ℕ}
    (hin : Sr2plIn lim D μ0) (hlo : D.LocOK loc) (h20 : loc 20 = c) (h21 : loc 21 = cnt0)
    (hc : c < D.RJ) (hμ : ∀ a < D.HEAD, μ a = μ0 a)
    (hwalk : ∀ r < D.Rb, sr2hpWalk μ D.NEXT (μ (D.HEAD + r))
      (sr2hpChain D.keyE (D.cellOff c) (D.cellOff (c + 1) - D.cellOff c) r))
    (hcnt : cnt0 ≤ D.off c) :
    Ends lim P d sr2hcBktStmt ⟨loc, μ⟩
      (((D.bkt c).map fun t => 30 * (D.chain t).length + 260).sum + 20) fun σ =>
      σ.loc 21 = ((cnt0 + (D.emB c).length : ℕ) : ℤ) ∧
      (∀ i < 28, i ≠ 21 → i ≠ 24 → i ≠ 25 → σ.loc i = loc i) ∧
      (∀ a, a < D.OUT + 5 * cnt0 → σ.mem a = μ a) ∧
      Seg σ.mem (D.OUT + 5 * cnt0) ((D.emB c).flatMap D.hcWords) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19⟩ := hlo
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := hin.lay
  have hsw := hin.hsw
  have hw1 : (1 : ℤ) ≤ lim.word := by have := hin.hQw; have := hin.hRb; omega
  set n := (D.bkt c).length with hn
  have hsucc := Sr2plIn.off_succ D c
  have hle := hin.off_le (c := c + 1) (by omega)
  have hcRJ := hin.cellOff_mono (a := c + 1) (b := D.RJ) (by omega) le_rfl
  have hct := hin.hcellTot
  unfold sr2hcBktStmt
  refine sr_setThen (D.off c : ℤ) ?_ (sr_gv_load (sr_gv_addN (sr_gv_var a14) (sr_gv_var h20)
    (by omega)) (by omega) (by show μ _ = _; rw [hμ _ (by omega)]; exact hin.hoff c (by omega)))
    (by light_time)
  have b14 : Function.update loc 24 ((D.off c : ℕ) : ℤ) 14 = (D.OFF : ℤ) := by simp [a14]
  have b20 : Function.update loc 24 ((D.off c : ℕ) : ℤ) 20 = (c : ℤ) := by simp [h20]
  refine sr_setThen (D.off (c + 1) : ℤ) ?_ (sr_gv_load (sr_gv_addN (sr_gv_addN
    (sr_gv_var b14) (sr_gv_var b20) (by omega))
    (sr_gv_const (c := 1) hw1) (by omega)) (by omega)
    (by show μ _ = _; rw [hμ _ (by omega)]; exact hin.hoff (c + 1) (by omega))) (by light_time)
  set F : ℕ → List ℕ := fun k => ((D.bkt c).take k).filter fun t => decide (D.em t) with hF
  have hFlen : ∀ k, (F k).length ≤ k := fun k =>
    (List.length_filter_le _ _).trans (by simp)
  let Inv (k : ℕ) (σ : State) : Prop :=
    k ≤ n ∧ σ.loc 24 = ((D.off c + k : ℕ) : ℤ) ∧ σ.loc 25 = ((D.off (c + 1) : ℕ) : ℤ) ∧
      σ.loc 21 = ((cnt0 + (F k).length : ℕ) : ℤ) ∧
      (∀ i < 28, i ≠ 21 → i ≠ 24 → i ≠ 25 → σ.loc i = loc i) ∧
      (∀ a, a < D.OUT + 5 * cnt0 → σ.mem a = μ a) ∧
      Seg σ.mem (D.OUT + 5 * cnt0) ((F k).flatMap D.hcWords)
  have hb : ∀ j σ, j < n → Inv j σ → (v 24 <' v 25).Safe lim σ ∧ (v 24 <' v 25).Holds σ ∧
      Ends lim P d (sr2hcStepStmt ;; .set 24 (v 24 +' k 1)) σ
        (30 * (D.chain ((D.bkt c).getD j 0)).length + 256) (Inv (j + 1)) := by
    rintro j ⟨lk, μk⟩ hk ⟨_, g24, g25, g21, goth, gmem, gseg⟩
    dsimp only at g24 g25 g21 goth gmem gseg
    refine ⟨⟨trivial, trivial⟩, by change lk 24 < lk 25; rw [g24, g25]; push_cast; omega, ?_⟩
    have hkb : j < (D.bkt c).length := hk
    set t := (D.bkt c).getD j 0 with ht
    have htg : t = (D.bkt c)[j] := by rw [ht, List.getD_eq_getElem]
    obtain ⟨htn, hkt⟩ := Sr2plData.bkt_mem (htg ▸ List.getElem_mem hkb)
    have hμk : ∀ a < D.HEAD, μk a = μ0 a := fun a ha => by
      rw [gmem a (by omega)]; exact hμ a ha
    have hch : D.chain t = sr2hpChain D.keyE (D.cellOff c) (D.cellOff (c + 1) - D.cellOff c)
        (D.recD t) := by unfold Sr2plData.chain; rw [hkt]
    have hmemc : ∀ q ∈ D.chain t, D.cellOff c ≤ q ∧ q < D.cellOff (c + 1) := fun q hq => by
      rw [hch, sr2hpChain_mem] at hq
      have := hin.cellOff_mono (a := c) (b := c + 1) (by omega) (by omega); omega
    have hrd := hin.hrd t htn
    have hwk : sr2hpWalk μk D.NEXT (μk (D.HEAD + D.recD t)) (D.chain t) := by
      rw [gmem (D.HEAD + D.recD t) (by omega), hch]
      refine sr2hpWalk_congr (fun q hq => ?_) (hwalk _ hrd)
      rw [← hch] at hq; have := hmemc q hq; exact gmem _ (by omega)
    have gl : ∀ i < 20, lk i = loc i := fun i hi => goth i (by omega) (by omega) (by omega) (by omega)
    obtain ⟨r0, r1, r2, r3⟩ := hin.hrec t htn
    obtain ⟨tT, tTQ, tTH⟩ := hin.hT t htn
    obtain ⟨tls, tle, tLH, tev, tevf⟩ := hin.hL t htn
    have hcntk : cnt0 + (F j).length + 1 ≤ D.nM := by have := hFlen j; omega
    refine sr_next (30 * (D.chain t).length + 250)
      (sr2hcStep_ends (MSOL := D.MSOL) (I := D.I) (T_OUT := D.T_OUT) (L_OFF := D.L_OFF)
        (L_VAL := D.L_VAL) (E_D := D.E_D) (Q := D.Q) (VAL := D.VAL) (HEAD := D.HEAD)
        (NEXT := D.NEXT) (OUT := D.OUT) (cnt := cnt0 + (F j).length) (t := t)
        (rv := D.recV t) (rj := D.recJ t) (rd := D.recD t) (ri := D.recI t) (Tv := D.tv t)
        (ls := D.lsF t) (le := D.leF t) (ev := D.evF t) (l := D.chain t)
        (cv := fun q => (D.val q : ℤ))
        ((gl 0 (by decide)).trans a0) ((gl 3 (by decide)).trans a3) ((gl 5 (by decide)).trans a5)
        ((gl 6 (by decide)).trans a6) ((gl 7 (by decide)).trans a7) ((gl 9 (by decide)).trans a9)
        ((gl 11 (by decide)).trans a11) ((gl 16 (by decide)).trans a16)
        ((gl 17 (by decide)).trans a17) ((gl 18 (by decide)).trans a18)
        ((gl 19 (by decide)).trans a19) g21 g24
        (by rw [hμk _ (by omega)]; exact hin.hvalt c hc j hkb)
        ⟨by rw [hμk _ (by omega)]; exact r0, by rw [hμk _ (by omega)]; exact r1,
          by rw [hμk _ (by omega)]; exact r2, by rw [hμk _ (by omega)]; exact r3⟩
        (by rw [hμk _ tTH]; exact tT) (by rw [hμk _ (by omega)]; exact tls)
        (by rw [hμk _ tLH]; exact tle)
        (fun hl => ⟨by rw [hμk _ (tevf hl).2]; exact (tevf hl).1, by omega⟩) tTQ tev hwk
        (fun q hq => by
          have := hmemc q hq
          rw [hμk _ (by omega)]; exact (hin.hval q (by omega)).1)
        ⟨by omega, by omega, by omega, by omega, by omega,
          fun q hq => by have := hmemc q hq; constructor <;> omega, by omega⟩
        hsw hin.hQw) (by omega) ?_
    rintro ⟨l', μ'⟩ ⟨h21', hoth', hmem', hseg'⟩
    dsimp only at h21' hoth' hmem' hseg'
    have g24' : l' 24 = ((D.off c + j : ℕ) : ℤ) := (hoth' 24 (by decide) (by decide)).trans g24
    refine sr_set ((D.off c + j + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var g24') (sr_gv_const (c := 1) hw1) (by omega)) (by light_time)
    have hF1 : F (j + 1) = F j ++ (if D.em t then [t] else []) := by
      simp only [hF]
      rw [List.take_succ_eq_append_getElem hkb, List.filter_append, ← htg]
      by_cases he : D.em t <;> simp [he]
    refine ⟨by omega, by rw [show D.off c + j + 1 = D.off c + (j + 1) by ring]; simp,
      by simp [(hoth' 25 (by decide) (by decide)).trans g25], ?_, fun i hi h1 h2 h3 => ?_, fun a ha => ?_, ?_⟩
    · show Function.update l' 24 ((D.off c + j + 1 : ℕ) : ℤ) 21 = _
      rw [Function.update_of_ne (by decide), h21', hF1]
      by_cases he : D.em t
      · have : sr2plEm (D.lsF t) (D.leF t) (D.tv t) (D.evF t) D.Q (D.chain t)
            (fun q => (D.val q : ℤ)) := he
        simp [he, this]; ring
      · have : ¬ sr2plEm (D.lsF t) (D.leF t) (D.tv t) (D.evF t) D.Q (D.chain t)
            (fun q => (D.val q : ℤ)) := he
        simp [he, this]
    · show Function.update l' 24 ((D.off c + j + 1 : ℕ) : ℤ) i = _
      rw [Function.update_of_ne h2, hoth' i hi h1]; exact goth i hi h1 h2 h3
    · dsimp only; rw [hmem' a (Or.inl (by omega))]; exact gmem a ha
    · dsimp only
      rw [hF1]
      by_cases he : D.em t
      · rw [if_pos he, List.flatMap_append, seg_append]
        refine ⟨gseg.congr fun i hi => ?_, ?_⟩
        · rw [sr2hc_flatMap_words_length] at hi
          exact hmem' _ (Or.inl (by omega))
        · rw [sr2hc_flatMap_words_length]
          have := hseg' he
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          rw [show D.OUT + 5 * cnt0 + 5 * (F j).length = D.OUT + 5 * (cnt0 + (F j).length) by ring]
          exact this
      · rw [if_neg he, List.append_nil]
        refine gseg.congr fun i hi => ?_
        rw [sr2hc_flatMap_words_length] at hi
        exact hmem' _ (Or.inl (by omega))
  refine (Ends.while (Q := fun σ => Inv n σ) Inv n
      (fun k => 30 * (D.chain ((D.bkt c).getD k 0)).length + 256)
      ⟨Nat.zero_le _, by simp, by simp, by simp [h21, hF],
        fun i hi h1 h2 h3 => by simp [Function.update_of_ne h2, Function.update_of_ne h3],
        fun _ _ => rfl, by simp [hF]⟩ hb ?_).mono ?_ ?_
  · rintro ⟨lf, μf⟩ hI
    have hI' := hI
    obtain ⟨_, g24, g25, _⟩ := hI'
    change lf 24 = _ at g24
    change lf 25 = _ at g25
    refine ⟨⟨trivial, trivial⟩, ?_, hI⟩
    change ¬ lf 24 < lf 25; rw [g24, g25]; push_cast; omega
  · have hsum := sr2pl_sum_range_getD (D.bkt c) fun t => 30 * (D.chain t).length + 260
    have hsum2 : ∑ k ∈ Finset.range n, (Cond.cost (v 24 <' v 25) + 1 +
        (30 * (D.chain ((D.bkt c).getD k 0)).length + 256)) =
        ∑ k ∈ Finset.range n, (30 * (D.chain ((D.bkt c).getD k 0)).length + 260) := by
      refine Finset.sum_congr rfl fun k _ => ?_; simp only [Cond.cost, Expr.cost]; ring
    simp only [Expr.cost]
    rw [hsum2, hsum]; simp only [Cond.cost, Expr.cost]; omega
  · rintro ⟨lf, μf⟩ ⟨_, _, _, g21, goth, gmem, gseg⟩
    have hFn : F n = D.emB c := by simp [hF, n, Sr2plData.emB]
    rw [hFn] at g21 gseg
    exact ⟨g21, fun i hi h1 h2 h3 => goth i hi h1 h2 h3, gmem, gseg⟩


/-- One cell. -/
def sr2hcCellStmt : Stmt :=
  .set 22 (M (v 8 +' v 20)) ;;
  .set 23 (M (v 8 +' v 20 +' k 1)) ;;
  sr2hpInsStmt 17 18 9 10 22 23 26 27 ;;
  sr2hcBktStmt ;;
  sr2hpClrStmt 17 9 10 22 23 26 ;;
  .set 20 (v 20 +' k 1)

set_option maxHeartbeats 3200000 in
lemma sr2hcCell_ends {lim : Limits} {P : Program} {d : ℕ} {D : Sr2plData} {loc μ μ0 : ℕ → ℤ}
    {c cnt0 : ℕ}
    (hin : Sr2plIn lim D μ0) (hlo : D.LocOK loc) (h20 : loc 20 = c) (h21 : loc 21 = cnt0)
    (hc : c < D.RJ) (hμ : ∀ a < D.HEAD, μ a = μ0 a) (hheads : ∀ r < D.Rb, μ (D.HEAD + r) = -1)
    (hcnt : cnt0 ≤ D.off c) :
    Ends lim P d sr2hcCellStmt ⟨loc, μ⟩ (D.cellCost c) fun σ =>
      σ.loc 20 = ((c + 1 : ℕ) : ℤ) ∧ σ.loc 21 = ((cnt0 + (D.emB c).length : ℕ) : ℤ) ∧
      (∀ i < 20, σ.loc i = loc i) ∧ (∀ a < D.HEAD, σ.mem a = μ a) ∧
      (∀ r < D.Rb, σ.mem (D.HEAD + r) = -1) ∧
      (∀ a, D.OUT ≤ a → a < D.OUT + 5 * cnt0 → σ.mem a = μ a) ∧
      Seg σ.mem (D.OUT + 5 * cnt0) ((D.emB c).flatMap D.hcWords) := by
  have hlo' := hlo
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19⟩ := hlo'
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := hin.lay
  have hsw := hin.hsw
  have hw1 : (1 : ℤ) ≤ lim.word := by have := hin.hQw; have := hin.hRb; omega
  have hcRJ := hin.cellOff_mono (a := c + 1) (b := D.RJ) (by omega) le_rfl
  have hc01 := hin.cellOff_mono (a := c) (b := c + 1) (by omega) (by omega)
  have hct := hin.hcellTot
  set lo := D.cellOff c with hlodef
  set hi := D.cellOff (c + 1) with hhidef
  unfold sr2hcCellStmt
  refine sr_setThen (lo : ℤ) ?_ (sr_gv_load (sr_gv_addN (sr_gv_var a8) (sr_gv_var h20)
    (by omega)) (by omega) (by show μ _ = _; rw [hμ _ (by omega)]; exact hin.hcell c (by omega)))
    (by simp only [Sr2plData.cellCost, Expr.cost]; omega)
  have b8 : Function.update loc 22 (lo : ℤ) 8 = (D.ECELL : ℤ) := by simp [a8]
  have b20 : Function.update loc 22 (lo : ℤ) 20 = (c : ℤ) := by simp [h20]
  refine sr_setThen (hi : ℤ) ?_ (sr_gv_load (sr_gv_addN (sr_gv_addN
    (sr_gv_var b8) (sr_gv_var b20) (by omega)) (sr_gv_const (c := 1) hw1) (by omega)) (by omega)
    (by show μ _ = _; rw [hμ _ (by omega)]; exact hin.hcell (c + 1) (by omega))) (by simp only [Sr2plData.cellCost, Expr.cost]; omega)
  set L2 := Function.update (Function.update loc 22 (lo : ℤ)) 23 (hi : ℤ) with hL2
  have L2lt : ∀ i, i ≠ 22 → i ≠ 23 → L2 i = loc i := fun i h1 h2 => by
    simp [hL2, Function.update_of_ne h1, Function.update_of_ne h2]
  have hcellμ : ∀ μ' : ℕ → ℤ, (∀ a < D.HEAD, μ' a = μ0 a) →
      Sr2hpCell μ' D.E_D D.MOD D.Q D.Rb lo hi D.val D.keyE :=
    fun μ' hμ' => ⟨fun p _ hp2 => ⟨by rw [hμ' _ (by omega)]; exact (hin.hval p (by omega)).1,
        (hin.hval p (by omega)).2⟩,
      fun p _ hp2 => ⟨by rw [hμ' _ (by have := (hin.hval p (by omega)).2; omega)]
                         exact hin.hmod _ (hin.hval p (by omega)).2,
        Nat.mod_lt _ hin.hRb⟩⟩
  -- thread
  refine sr_next (40 * (hi - lo) + 10)
    (sr2hpIns_ends (rH := 17) (rX := 18) (rD := 9) (rM := 10) (rLo := 22) (rHi := 23) (rp := 26)
      (rr := 27) (HEAD := D.HEAD) (NEXT := D.NEXT) (CELL_D := D.E_D) (MOD := D.MOD) (Q := D.Q)
      (Rb := D.Rb) (lo := lo) (hi := hi) (val := D.val) (key := D.keyE) (by decide)
      ((L2lt 17 (by decide) (by decide)).trans a17) ((L2lt 18 (by decide) (by decide)).trans a18)
      ((L2lt 9 (by decide) (by decide)).trans a9) ((L2lt 10 (by decide) (by decide)).trans a10)
      (by simp [hL2]) (by simp [hL2]) hc01 (hcellμ μ hμ) hheads
      ⟨by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega, by omega⟩ hsw hw1)
    (by simp only [Sr2plData.cellCost, Expr.cost]; omega) ?_
  rintro ⟨L3, μ1⟩ ⟨h26, hoth1, hwalk1, hmem1⟩
  dsimp only at h26 hoth1 hwalk1 hmem1
  have L3lt : ∀ i, i ≠ 22 → i ≠ 23 → i ≠ 26 → i ≠ 27 → L3 i = loc i := fun i h1 h2 h3 h4 => by
    rw [hoth1 i h3 h4]; exact L2lt i h1 h2
  have hμ1 : ∀ a < D.HEAD, μ1 a = μ0 a := fun a ha => by
    rw [hmem1 a (Or.inl ha) (Or.inl (by omega))]; exact hμ a ha
  -- bucket
  refine sr_next (((D.bkt c).map fun t => 30 * (D.chain t).length + 260).sum + 20)
    (sr2hcBkt_ends hin (hlo.congr fun i hi => L3lt i (by omega) (by omega) (by omega) (by omega))
      ((L3lt 20 (by decide) (by decide) (by decide) (by decide)).trans h20)
      ((L3lt 21 (by decide) (by decide) (by decide) (by decide)).trans h21) hc hμ1 hwalk1 hcnt)
    (by simp only [Sr2plData.cellCost, Expr.cost]; omega) ?_
  rintro ⟨L4, μ2⟩ ⟨h21', hoth2, hmem2, hseg2⟩
  dsimp only at h21' hoth2 hmem2 hseg2
  have hμ2 : ∀ a < D.HEAD, μ2 a = μ0 a := fun a ha => by
    rw [hmem2 a (by omega)]; exact hμ1 a ha
  have g : ∀ i ∈ [17, 9, 10, 22, 23], L4 i = L3 i := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact hoth2 _ (by decide) (by decide) (by decide) (by decide)
  have g22 : L3 22 = (lo : ℤ) := by rw [hoth1 22 (by decide) (by decide)]; simp [hL2]
  have g23 : L3 23 = (hi : ℤ) := by rw [hoth1 23 (by decide) (by decide)]; simp [hL2]
  -- reset
  refine sr_next (40 * (hi - lo) + 10)
    (sr2hpClr_ends (rH := 17) (rD := 9) (rM := 10) (rLo := 22) (rHi := 23) (rp := 26)
      (HEAD := D.HEAD) (CELL_D := D.E_D) (MOD := D.MOD) (Q := D.Q) (Rb := D.Rb) (lo := lo)
      (hi := hi) (val := D.val) (key := D.keyE) (by decide)
      ((g 17 (by simp)).trans ((L3lt 17 (by decide) (by decide) (by decide) (by decide)).trans a17))
      ((g 9 (by simp)).trans ((L3lt 9 (by decide) (by decide) (by decide) (by decide)).trans a9))
      ((g 10 (by simp)).trans ((L3lt 10 (by decide) (by decide) (by decide) (by decide)).trans a10))
      ((g 22 (by simp)).trans g22) ((g 23 (by simp)).trans g23) hc01 (hcellμ μ2 hμ2)
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩ hsw hw1)
    (by simp only [Sr2plData.cellCost, Expr.cost]; omega) ?_
  rintro ⟨L5, μ3⟩ ⟨hL5, hheads3, hmem3⟩
  dsimp only at hL5 hheads3 hmem3
  subst hL5
  have hwalk2 : ∀ r < D.Rb, sr2hpWalk μ2 D.NEXT (μ2 (D.HEAD + r))
      (sr2hpChain D.keyE lo (hi - lo) r) := fun r hr => by
    rw [hmem2 (D.HEAD + r) (by omega)]
    refine sr2hpWalk_congr (fun q hq => ?_) (hwalk1 r hr)
    have := sr2hpChain_mem.1 hq
    exact hmem2 _ (by omega)
  have hreset := sr2hp_heads_reset hwalk2 hheads3
  have g20 : Function.update L4 26 (hi : ℤ) 20 = (c : ℤ) := by
    rw [Function.update_of_ne (by decide), hoth2 20 (by decide) (by decide) (by decide) (by decide)]
    exact (L3lt 20 (by decide) (by decide) (by decide) (by decide)).trans h20
  refine sr_set ((c + 1 : ℕ) : ℤ) ?_
    (sr_gv_addN (sr_gv_var g20) (sr_gv_const (c := 1) hw1) (by omega)) (by simp only [Sr2plData.cellCost, Expr.cost]; omega)
  refine ⟨by simp, ?_, fun i hi0 => ?_, fun a ha => ?_, fun r hr => ?_, fun a ha1 ha2 => ?_, ?_⟩
  · show Function.update (Function.update L4 26 (hi : ℤ)) 20 ((c + 1 : ℕ) : ℤ) 21 = _
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h21'
  · show Function.update (Function.update L4 26 (hi : ℤ)) 20 ((c + 1 : ℕ) : ℤ) i = _
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      hoth2 i (by omega) (by omega) (by omega) (by omega)]
    exact L3lt i (by omega) (by omega) (by omega) (by omega)
  · show μ3 a = μ a
    rw [hmem3 a (Or.inl ha), hmem2 a (by omega), hmem1 a (Or.inl ha) (Or.inl (by omega))]
  · exact hreset r hr
  · show μ3 a = μ a
    rw [hmem3 a (Or.inr (by omega)), hmem2 a ha2,
      hmem1 a (Or.inr (by omega)) (Or.inr (by omega))]
  · show Seg μ3 _ _
    refine hseg2.congr fun i _ => hmem3 _ (Or.inr (by omega))


/-- `c := 0; while c < RJ: cell`. -/
def sr2hcCellsStmt : Stmt := .set 20 (k 0) ;; .while (v 20 <' v 4) sr2hcCellStmt

set_option maxHeartbeats 1600000 in
lemma sr2hcCells_ends {lim : Limits} {P : Program} {d : ℕ} {D : Sr2plData} {loc μ μ0 : ℕ → ℤ}
    (hin : Sr2plIn lim D μ0) (hlo : D.LocOK loc) (h21 : loc 21 = 0)
    (hμ : ∀ a < D.HEAD, μ a = μ0 a) (hheads : ∀ r < D.Rb, μ (D.HEAD + r) = -1) :
    Ends lim P d sr2hcCellsStmt ⟨loc, μ⟩ ((∑ c ∈ Finset.range D.RJ, (D.cellCost c + 4)) + 10)
      fun σ =>
      σ.loc 21 = (((D.outL D.RJ).length : ℕ) : ℤ) ∧ (∀ i < 20, σ.loc i = loc i) ∧
      (∀ a < D.HEAD, σ.mem a = μ a) ∧ Seg σ.mem D.OUT ((D.outL D.RJ).flatMap D.hcWords) := by
  have hlo' := hlo
  obtain ⟨_, _, _, _, a4, _⟩ := hlo'
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := hin.lay
  have hsw := hin.hsw
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  unfold sr2hcCellsStmt
  refine sr_setThen 0 ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let Inv (c : ℕ) (σ : State) : Prop :=
    c ≤ D.RJ ∧ σ.loc 20 = (c : ℤ) ∧ σ.loc 21 = (((D.outL c).length : ℕ) : ℤ) ∧
      (∀ i < 20, σ.loc i = loc i) ∧ (∀ a < D.HEAD, σ.mem a = μ a) ∧
      (∀ r < D.Rb, σ.mem (D.HEAD + r) = -1) ∧ Seg σ.mem D.OUT ((D.outL c).flatMap D.hcWords)
  have hI0 : Inv 0 ⟨Function.update loc 20 ((0 : ℕ) : ℤ), μ⟩ :=
    ⟨Nat.zero_le _, by simp, by simp [h21, Sr2plData.outL],
      fun i hi => by simp [Function.update_of_ne (show i ≠ 20 by omega)], fun _ _ => rfl, hheads,
      fun i hi => absurd hi (by simp [Sr2plData.outL])⟩
  refine (Ends.while Inv D.RJ D.cellCost hI0 ?_ ?_).mono ?_ fun _ h => h
  · rintro c ⟨lc, μc⟩ hc ⟨_, g20, g21, goth, gmem, gheads, gseg⟩
    dsimp only at g20 g21 goth gmem gseg gheads
    have g4 : lc 4 = D.RJ := (goth 4 (by decide)).trans a4
    refine ⟨⟨trivial, trivial⟩, by change lc 20 < lc 4; rw [g20, g4]; exact_mod_cast hc, ?_⟩
    have hcnt := D.outL_length_le c
    refine (sr2hcCell_ends hin (hlo.congr goth) g20 g21 hc
      (fun a ha => (gmem a ha).trans (hμ a ha)) gheads hcnt).mono le_rfl ?_
    rintro ⟨lf, μf⟩ ⟨f20, f21, foth, fmem, fheads, fout, fseg⟩
    dsimp only at f20 f21 foth fmem fheads fout fseg
    refine ⟨by omega, f20, by show lf 21 = _; rw [f21, D.outL_succ, List.length_append], fun i hi => ?_,
      fun a ha => (fmem a ha).trans (gmem a ha), fheads, ?_⟩
    · show lf i = _; rw [foth i hi]; exact goth i hi
    · rw [D.outL_succ, List.flatMap_append, seg_append, sr2hc_flatMap_words_length]
      refine ⟨gseg.congr fun i hi => ?_, fseg⟩
      rw [sr2hc_flatMap_words_length] at hi
      exact fout _ (by omega) (by omega)
  · rintro ⟨lf, μf⟩ hI
    have hI' := hI
    obtain ⟨_, g20, g21, goth, gmem, _, gseg⟩ := hI'
    change lf 20 = _ at g20
    have g4 : lf 4 = D.RJ := (goth 4 (by decide)).trans a4
    refine ⟨⟨trivial, trivial⟩, by change ¬ lf 20 < lf 4; rw [g20, g4]; exact lt_irrefl _,
      g21, goth, gmem, gseg⟩
  · have h1 : ∑ c ∈ Finset.range D.RJ, (Cond.cost (v 20 <' v 4) + 1 + D.cellCost c) =
        ∑ c ∈ Finset.range D.RJ, (D.cellCost c + 4) := by
      refine Finset.sum_congr rfl fun c _ => ?_; simp only [Cond.cost, Expr.cost]; ring
    rw [h1]; simp only [Cond.cost, Expr.cost]; omega


/-- The lift driver procedure (`iCsr`: the counting sort `akkBuildCsrBody`). -/
def sr2hcLiftBody (iCsr : ℕ) : Stmt :=
  sr2plKeyStmt ;;
  .call iCsr [v 13, v 1, v 4, v 14, v 15, v 16] 26 ;;
  sr2hpInitStmt 17 12 26 ;;
  .set 21 (k 0) ;;
  sr2hcCellsStmt ;;
  .set 0 (v 21)

set_option maxHeartbeats 3200000 in
/-- **The lift driver.** -/
theorem sr2hcLift_meets {lim : Limits} {P : Program} {d iCsr iLift : ℕ} {D : Sr2plData}
    {μ : ℕ → ℤ}
    (hpL : P[iLift]? = some (sr2hcLiftBody iCsr)) (hpC : P[iCsr]? = some akkBuildCsrBody)
    (hd : d < lim.depth) (hin : Sr2plIn0 lim D μ) :
    Meets lim P iLift d D.args μ D.steps fun r μ' =>
      r = (((D.outL D.RJ).length : ℕ) : ℤ) ∧ Seg μ' D.OUT ((D.outL D.RJ).flatMap D.hcWords) ∧
      ∀ a < D.KEY, μ' a = μ a := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hin.lay
  have hsw := hin.hsw
  have hw1 : (1 : ℤ) ≤ lim.word := by have := hin.hQw; have := hin.hRb; omega
  refine Meets.of_body hpL ?_
  unfold sr2hcLiftBody
  have hlo := D.locOK_args
  refine sr_next (30 * D.nM + 10) (sr2plKey_ends hin hlo) (by unfold Sr2plData.steps; omega) ?_
  rintro ⟨L1, μ1⟩ ⟨g1, gkey, gmem1⟩
  dsimp only at g1 gkey gmem1
  have hlo1 : D.LocOK L1 := hlo.congr fun i hi => g1 i (by omega)
  obtain ⟨_, e1, _, _, e4, _, _, _, _, _, _, _, e12, e13, e14, e15, e16, e17, _, _⟩ := hlo1
  have hmeets : Meets lim P iCsr (d + 1)
      [(D.KEY : ℤ), (D.nM : ℤ), (D.RJ : ℤ), (D.OFF : ℤ), (D.CUR : ℤ), (D.VAL : ℤ)] μ1
      (85 * D.nM + 65 * D.RJ + 90) fun _ μ' =>
        (∀ a, (a < D.OFF ∨ D.OFF + (D.RJ + 1) ≤ a) → (a < D.CUR ∨ D.CUR + D.RJ ≤ a) →
          (a < D.VAL ∨ D.VAL + D.nM ≤ a) → μ' a = μ1 a) ∧
        (∀ b ≤ D.RJ, μ' (D.OFF + b) = (akkCsr_off D.keyF D.nM b : ℤ)) ∧
        (∀ b < D.RJ, ∀ k < (akkCsr_bucket D.keyF D.nM b).length,
          μ' (D.VAL + (akkCsr_off D.keyF D.nM b + k)) =
            ((akkCsr_bucket D.keyF D.nM b).getD k 0 : ℤ)) :=
    Meets.of_body hpC (akkBuildCsr_ends (fun t ht => ⟨gkey t ht, hin.hkey t ht⟩)
      (Or.inl l5) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl l6) (Or.inl (by omega))
      (Or.inl l7) (by omega) (by omega) (by omega) (by omega) hsw hw1)
  refine Ends.callThen hmeets ?_ ⟨by simp [Expr.Safe], by simp [Expr.val, e1, e4, e13, e14, e15, e16]⟩
    hd (by unfold Sr2plData.steps; simp only [List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Expr.cost]; omega)
  rintro r μ2 ⟨gmem2, goff, gvalt⟩
  have f17 : Function.update L1 26 r 17 = D.HEAD := by simp [e17]
  have f12 : Function.update L1 26 r 12 = D.Rb := by simp [e12]
  refine sr_next (20 * D.Rb + 10) (sr2hpInit_ends (rh := 17) (rn := 12) (rc := 26) (by decide)
    (by decide) f17 f12 (by omega) hsw hw1)
    (by simp only [Sr2plData.steps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega) ?_
  rintro ⟨L3, μ3⟩ ⟨gL3, gheads, gmem3⟩
  dsimp only at gL3 gheads gmem3
  subst gL3
  have h3 : ∀ a < D.KEY, μ3 a = μ a := fun a ha => by
    rw [gmem3 a (Or.inl (by omega)), gmem2 a (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)), gmem1 a (Or.inl ha)]
  have hin3 : Sr2plIn lim D μ3 := hin.toIn h3
    (fun b hb => by rw [gmem3 _ (Or.inl (by omega))]; exact goff b hb)
    (fun b hb k hk => by
      have := akkCsr_off_succ D.keyF D.nM b
      have h2 : akkCsr_off D.keyF D.nM (b + 1) ≤ akkCsr_off D.keyF D.nM D.RJ :=
        akkCsr_off_mono _ _ (by omega)
      have h4 := akkCsr_off_total D.keyF D.nM D.RJ hin.hkey
      unfold akkCsr_cnt at this
      rw [gmem3 _ (Or.inl (by omega))]; exact gvalt b hb k hk)
  set L4 := Function.update (Function.update L1 26 r) 26 (D.Rb : ℤ) with hL4
  refine sr_setThen 0 ?_ (sr_gv_const (c := 0) (by omega))
    (by simp only [Sr2plData.steps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  have hlo5 : D.LocOK (Function.update L4 21 ((0 : ℕ) : ℤ)) :=
    hlo.congr fun i hi => by
      simp [hL4, Function.update_of_ne (show i ≠ 21 by omega),
        Function.update_of_ne (show i ≠ 26 by omega), g1 i (by omega)]
  refine sr_next ((∑ c ∈ Finset.range D.RJ, (D.cellCost c + 4)) + 10)
    (sr2hcCells_ends hin3 hlo5 (by simp) (fun _ _ => rfl) gheads)
    (by simp only [Sr2plData.steps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega) ?_
  rintro ⟨L6, μ6⟩ ⟨g21, -, gmem6, gseg⟩
  dsimp only at g21 gmem6 gseg
  refine sr_set (((D.outL D.RJ).length : ℕ) : ℤ) ⟨by simp, gseg, fun a ha => ?_⟩
    (sr_gv_var g21) (by simp only [Sr2plData.steps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  show μ6 a = μ a
  rw [gmem6 a (by omega)]; exact h3 a ha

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
# Piece callee, tail mode: the lift driver on a candidate list (`ModSr2HubPieceCallTailLift`)

Part of `sr2hb_pieceLib_done` (task (d), tail mode). `sr2plLift_sem` needs the merged list `Lm`
to be **exactly** the masked reduced solutions. The tail has no child call, so it feeds the lift a
list of **candidates** instead: for every child row `v`, column `i` and slab cell `j` with a
nonempty receiver `L(v, j) ∋ e₀` and `mask i j`, the record `(v, i, (T − e₀) mod 2^wRed, j,
e₀ mod 2^wRed)` (`Sr2pcTCand`). Every merged solution is a candidate (`Sr2pcTIn.hcomp`), and the
lift of a candidate is emitted iff `T − e₀ ∈ E(v, i)`, so the lift still returns exactly the masked
full solutions (`sr2pcTLift_sem`), in the same time bound (a chain step is still an unmerged
reduced tuple). Only the four record words read by the driver are required in memory.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Cand

variable {R J I w wRed : ℕ}

/-- A lift candidate: masked, with receiver value `e ∈ L(v, j)`, `l = e mod 2^wRed` and
`d = (T − e) mod 2^wRed`. -/
def Sr2pcTCand (ch : SrListInst R J I w) (mask : Fin J → Fin I → Bool) (hw : wRed ≤ w)
    (s : SrSol R J I wRed) : Prop :=
  mask s.i s.j = true ∧ ∃ e ∈ ch.L s.v s.j, reduceMod hw e = s.l ∧
    reduceMod hw (ch.T s.i s.j - e) = s.d

lemma sr2pcT_cand_e0 {ch : SrListInst R J I w} {mask : Fin J → Fin I → Bool} {hw : wRed ≤ w}
    {s : SrSol R J I wRed} (hs : Sr2pcTCand ch mask hw s) (hL1 : (ch.L s.v s.j).card ≤ 1) :
    sr2plE0 ch s ∈ ch.L s.v s.j ∧ reduceMod hw (sr2plE0 ch s) = s.l ∧
      reduceMod hw (ch.T s.i s.j - sr2plE0 ch s) = s.d ∧ mask s.i s.j = true := by
  obtain ⟨hm, e, he, hl, hd⟩ := hs
  have hne : (ch.L s.v s.j).Nonempty := ⟨e, he⟩
  have he0 : sr2plE0 ch s ∈ ch.L s.v s.j := by
    unfold sr2plE0; rw [dif_pos hne]; exact hne.choose_spec
  have hel : sr2plE0 ch s = e := Finset.card_le_one.mp hL1 _ he0 _ he
  exact ⟨he0, by rw [hel, hl], by rw [hel, hd], hm⟩

/-- Merged masked reduced solutions are candidates. -/
lemma sr2pcT_cand_of_sol {ch : SrListInst R J I w} {mask : Fin J → Fin I → Bool} {hw : wRed ≤ w}
    {s : SrSol R J I wRed} (hs : s ∈ srListSolsMasked (ch.reduce hw) mask)
    (hL1 : (ch.L s.v s.j).card ≤ 1) : Sr2pcTCand ch mask hw s := by
  obtain ⟨he0, hl, hd, hm⟩ := sr2pl_merged_e0 hs hL1
  exact ⟨hm, _, he0, hl, hd⟩

end Cand

/-- Inputs of the lift driver on a candidate list (`Sr2plChildIn` with `hLm` weakened to
candidates plus completeness, and pointwise record words instead of the full segment). -/
structure Sr2pcTIn {R J I w wRed : ℕ} (lim : Limits) (ch : SrListInst R J I w)
    (mask : Fin J → Fin I → Bool) (hw : wRed ≤ w) (μ : ℕ → ℤ) (csr : SrListCsr ch μ)
    (Lm : List (SrSol R J I wRed)) (eco : ℕ → ℕ)
    (MSOL ECELL E_D MOD eTot KEY OFF CUR VAL HEAD NEXT OUT : ℕ) : Prop where
  hnd : Lm.Nodup
  hcand : ∀ s ∈ Lm, Sr2pcTCand ch mask hw s
  hcomp : ∀ s ∈ srListSolsMasked (ch.reduce hw) mask, s ∈ Lm
  hrec : ∀ t (ht : t < Lm.length), μ (MSOL + 5 * t) = ((Lm[t]).v.val : ℤ) ∧
    μ (MSOL + 5 * t + 1) = ((Lm[t]).i.val : ℤ) ∧ μ (MSOL + 5 * t + 2) = ((Lm[t]).d.val : ℤ) ∧
    μ (MSOL + 5 * t + 3) = ((Lm[t]).j.val : ℤ)
  hL1 : ∀ (v : Fin R) (j : Fin I),
    csr.lOff (v.val * I + j.val + 1) - csr.lOff (v.val * I + j.val) = (ch.L v j).card ∧
      (ch.L v j).card ≤ 1
  heco : ∀ c ≤ R * J, μ (ECELL + c) = eco c
  hecoMono : ∀ c < R * J, eco c ≤ eco (c + 1)
  hecoTot : eco (R * J) ≤ eTot
  hED : ∀ p < eTot, 0 ≤ μ (E_D + p) ∧ μ (E_D + p) < ((2 ^ w : ℕ) : ℤ)
  hEcell : ∀ (v : Fin R) (i : Fin J),
    (∀ p₁ p₂, eco (v.val * J + i.val) ≤ p₁ → p₁ < eco (v.val * J + i.val + 1) →
      eco (v.val * J + i.val) ≤ p₂ → p₂ < eco (v.val * J + i.val + 1) →
      μ (E_D + p₁) = μ (E_D + p₂) → p₁ = p₂) ∧
    (∀ x : ZMod (2 ^ w), x ∈ ch.E v i ↔
      ∃ p, eco (v.val * J + i.val) ≤ p ∧ p < eco (v.val * J + i.val + 1) ∧ μ (E_D + p) = x.val)
  hmod : ∀ x < 2 ^ w, μ (MOD + x) = ((x % 2 ^ wRed : ℕ) : ℤ)
  lay : MSOL + 5 * Lm.length ≤ KEY ∧ ECELL + R * J + 1 ≤ KEY ∧ E_D + eTot ≤ KEY ∧
    MOD + 2 ^ w ≤ KEY ∧ csr.T_TAB + J * I ≤ KEY ∧ csr.L_OFF + R * I + 1 ≤ KEY ∧
    csr.L_VAL + csr.lOff (R * I) ≤ KEY ∧ KEY + Lm.length ≤ OFF ∧ OFF + R * J + 1 ≤ CUR ∧
    CUR + R * J ≤ VAL ∧ VAL + Lm.length ≤ HEAD ∧ HEAD + 2 ^ wRed ≤ NEXT ∧ NEXT + eTot ≤ OUT ∧
    OUT + 5 * Lm.length ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hQw : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word

section Inst

variable {R J I w wRed : ℕ} {lim : Limits} {ch : SrListInst R J I w}
  {mask : Fin J → Fin I → Bool} {hw : wRed ≤ w} {μ : ℕ → ℤ} {csr : SrListCsr ch μ}
  {Lm : List (SrSol R J I wRed)} {eco : ℕ → ℕ}
  {MSOL ECELL E_D MOD eTot KEY OFF CUR VAL HEAD NEXT OUT : ℕ} {D : Sr2plData}

lemma Sr2pcTIn.e0 (hin : Sr2pcTIn lim ch mask hw μ csr Lm eco MSOL ECELL E_D MOD eTot KEY OFF CUR
      VAL HEAD NEXT OUT) {s : SrSol R J I wRed} (hs : s ∈ Lm) :
    sr2plE0 ch s ∈ ch.L s.v s.j ∧ reduceMod hw (sr2plE0 ch s) = s.l ∧
      reduceMod hw (ch.T s.i s.j - sr2plE0 ch s) = s.d ∧ mask s.i s.j = true :=
  sr2pcT_cand_e0 (hin.hcand s hs) (hin.hL1 s.v s.j).2

set_option maxHeartbeats 1600000 in
lemma Sr2pcTIn.in0
    (hin : Sr2pcTIn lim ch mask hw μ csr Lm eco MSOL ECELL E_D MOD eTot KEY OFF CUR VAL HEAD
      NEXT OUT) :
    Sr2plIn0 lim (sr2plD ch csr Lm eco μ MSOL ECELL E_D MOD eTot KEY OFF CUR VAL HEAD NEXT OUT)
      μ := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14⟩ := hin.lay
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    hin.heco, hin.hecoMono, hin.hecoTot, fun p hp => ?_, hin.hmod,
    ⟨l1, l2, l3, l4, l8, l9, l10, l11, l12, l13, l14⟩, Nat.two_pow_pos _, hin.hsw, hin.hQw⟩
  · have ht' : t < Lm.length := ht
    obtain ⟨a, b, c, e⟩ := hin.hrec t ht'
    simp only [sr2plD, sr2plAt_of_lt ht']
    exact ⟨a, b, c, e⟩
  · show sr2plAt Lm (fun s => s.v.val) t * J + sr2plAt Lm (fun s => s.i.val) t < R * J
    rw [sr2plAt_of_lt ht, sr2plAt_of_lt ht]
    exact sr2pl_idx_lt Lm[t].v.isLt Lm[t].i.isLt
  · show sr2plAt Lm (fun s => s.d.val) t < 2 ^ wRed
    rw [sr2plAt_of_lt ht]; exact ZMod.val_lt _
  · show μ (csr.T_TAB + sr2plAt Lm (fun s => s.i.val) t * I + sr2plAt Lm (fun s => s.j.val) t) =
        sr2plAt Lm (fun s => (ch.T s.i s.j).val) t ∧ sr2plAt Lm (fun s => (ch.T s.i s.j).val) t < 2 ^ w ∧
        csr.T_TAB + sr2plAt Lm (fun s => s.i.val) t * I + sr2plAt Lm (fun s => s.j.val) t < KEY
    rw [sr2plAt_of_lt ht, sr2plAt_of_lt ht, sr2plAt_of_lt ht]
    have := sr2pl_idx_lt Lm[t].i.isLt Lm[t].j.isLt
    exact ⟨csr.hT _ _, ZMod.val_lt _, by omega⟩
  · show μ (csr.L_OFF + sr2plAt Lm (fun s => s.v.val) t * I + sr2plAt Lm (fun s => s.j.val) t) =
        sr2plAt Lm (fun s => csr.lOff (s.v.val * I + s.j.val)) t ∧
      μ (csr.L_OFF + sr2plAt Lm (fun s => s.v.val) t * I + sr2plAt Lm (fun s => s.j.val) t + 1) =
        sr2plAt Lm (fun s => csr.lOff (s.v.val * I + s.j.val + 1)) t ∧
      csr.L_OFF + sr2plAt Lm (fun s => s.v.val) t * I + sr2plAt Lm (fun s => s.j.val) t + 1 < KEY ∧
      sr2plAt Lm (fun s => (sr2plE0 ch s).val) t < 2 ^ w ∧
      (sr2plAt Lm (fun s => csr.lOff (s.v.val * I + s.j.val)) t <
          sr2plAt Lm (fun s => csr.lOff (s.v.val * I + s.j.val + 1)) t →
        μ (csr.L_VAL + sr2plAt Lm (fun s => csr.lOff (s.v.val * I + s.j.val)) t) =
          sr2plAt Lm (fun s => (sr2plE0 ch s).val) t ∧
        csr.L_VAL + sr2plAt Lm (fun s => csr.lOff (s.v.val * I + s.j.val)) t < KEY)
    simp only [sr2plAt_of_lt ht]
    set s := Lm[t]
    have hidx := sr2pl_idx_lt s.v.isLt s.j.isLt
    obtain ⟨hc1, hc2⟩ := hin.hL1 s.v s.j
    refine ⟨by have := csr.hlOff_mem (s.v.val * I + s.j.val) (by omega)
               simpa only [← add_assoc] using this,
      by have := csr.hlOff_mem (s.v.val * I + s.j.val + 1) (by omega)
         simpa only [← add_assoc] using this, by omega, ZMod.val_lt _, fun hlt => ?_⟩
    have hle := sr2pl_lOff_le csr (a := s.v.val * I + s.j.val + 1) (by omega)
    have hne : (ch.L s.v s.j).Nonempty := Finset.card_pos.mp (by omega)
    have he0 : sr2plE0 ch s ∈ ch.L s.v s.j := by
      unfold sr2plE0; rw [dif_pos hne]; exact hne.choose_spec
    obtain ⟨p, hp1, hp2, hp3⟩ := (csr.hl_mem_iff s.v s.j _).1 he0
    have hp : p = csr.lOff (s.v.val * I + s.j.val) := by omega
    exact ⟨hp ▸ hp3, by omega⟩
  · obtain ⟨a, b⟩ := hin.hED p hp
    show μ (E_D + p) = (((μ (E_D + p)).toNat : ℕ) : ℤ) ∧ (μ (E_D + p)).toNat < 2 ^ w
    exact ⟨(Int.toNat_of_nonneg a).symm, by omega⟩

lemma sr2pcT_em_iff
    (hin : Sr2pcTIn lim ch mask hw μ csr Lm eco MSOL ECELL E_D MOD eTot KEY OFF CUR VAL HEAD
      NEXT OUT)
    (hD : D = sr2plD ch csr Lm eco μ MSOL ECELL E_D MOD eTot KEY OFF CUR VAL HEAD NEXT OUT)
    {t : ℕ} (ht : t < Lm.length) :
    D.em t ↔ ch.T Lm[t].i Lm[t].j - sr2plE0 ch Lm[t] ∈ ch.E Lm[t].v Lm[t].i := by
  obtain ⟨he0, -, hd, -⟩ := hin.e0 (List.getElem_mem ht)
  obtain ⟨hc1, -⟩ := hin.hL1 Lm[t].v Lm[t].j
  have hcpos : 0 < (ch.L Lm[t].v Lm[t].j).card := Finset.card_pos.mpr ⟨_, he0⟩
  have hidx := sr2pl_idx_lt Lm[t].v.isLt Lm[t].i.isLt
  have hcm : eco (Lm[t].v.val * J + Lm[t].i.val + 1) ≤ eTot := by
    have h2 : ∀ a b, a ≤ b → b ≤ R * J → eco a ≤ eco b := fun a b hab hb => by
      induction hab with
      | refl => exact le_rfl
      | step hm ih => exact (ih (by omega)).trans (hin.hecoMono _ (by omega))
    exact (h2 _ _ (by omega) le_rfl).trans hin.hecoTot
  subst hD
  unfold Sr2plData.em sr2plEm Sr2plData.chain
  simp only [sr2plD, Sr2plData.keyF, Sr2plData.keyE, sr2plAt_of_lt ht, sr2plX_eq]
  rw [List.mem_map]
  constructor
  · rintro ⟨-, q, hq, hqv⟩
    rw [sr2hpChain_mem] at hq
    obtain ⟨hq1, hq2, -⟩ := hq
    have hnn := (hin.hED q (by omega)).1
    refine ((hin.hEcell _ _).2 _).2 ⟨q, hq1, by omega, ?_⟩
    rw [← hqv, Int.toNat_of_nonneg hnn]
  · intro hx
    obtain ⟨q, hq1, hq2, hq3⟩ := ((hin.hEcell _ _).2 _).1 hx
    refine ⟨by omega, q, sr2hpChain_mem.2 ⟨hq1, by omega, ?_⟩, by simp only [hq3, Int.toNat_natCast]⟩
    show (μ (E_D + q)).toNat % 2 ^ wRed = Lm[t].d.val
    rw [hq3, Int.toNat_natCast, ← reduceMod_val hw, hd]

lemma sr2pcT_mem_outL
    (hin : Sr2pcTIn lim ch mask hw μ csr Lm eco MSOL ECELL E_D MOD eTot KEY OFF CUR VAL HEAD
      NEXT OUT)
    (hD : D = sr2plD ch csr Lm eco μ MSOL ECELL E_D MOD eTot KEY OFF CUR VAL HEAD NEXT OUT)
    {t : ℕ} : t ∈ D.outL D.RJ ↔ t < Lm.length ∧ D.em t := by
  have hkey := (hD ▸ hin.in0).hkey
  have hnM : D.nM = Lm.length := by subst hD; rfl
  unfold Sr2plData.outL Sr2plData.emB Sr2plData.bkt
  simp only [List.mem_flatMap, List.mem_range, List.mem_filter, akkCsr_bucket_mem_iff,
    decide_eq_true_eq]
  constructor
  · rintro ⟨c, -, ⟨h1, -⟩, h2⟩; exact ⟨hnM ▸ h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨D.keyF t, hkey t (hnM ▸ h1), ⟨hnM ▸ h1, rfl⟩, h2⟩

set_option maxHeartbeats 1600000 in
lemma sr2pcTOut_spec
    (hin : Sr2pcTIn lim ch mask hw μ csr Lm eco MSOL ECELL E_D MOD eTot KEY OFF CUR VAL HEAD
      NEXT OUT)
    (hD : D = sr2plD ch csr Lm eco μ MSOL ECELL E_D MOD eTot KEY OFF CUR VAL HEAD NEXT OUT) :
    (sr2plOut ch Lm D).Nodup ∧
      (∀ y, y ∈ sr2plOut ch Lm D ↔ y ∈ srListSolsMasked ch mask) ∧
      (D.outL D.RJ).length = (sr2plOut ch Lm D).length ∧
      (D.outL D.RJ).flatMap D.words = (sr2plOut ch Lm D).flatMap srSolWords := by
  have hlt : ∀ t ∈ D.outL D.RJ, t < Lm.length := fun t ht => ((sr2pcT_mem_outL hin hD).1 ht).1
  have hback : ∀ s ∈ Lm, ∀ s' ∈ Lm, sr2plLiftSol ch s = sr2plLiftSol ch s' → s = s' := by
    intro s hs s' hs' he
    obtain ⟨-, hl, hd, -⟩ := hin.e0 hs
    obtain ⟨-, hl', hd', -⟩ := hin.e0 hs'
    simp only [sr2plLiftSol, SrSol.mk.injEq] at he
    obtain ⟨hv, hi, hdd, hj, hll⟩ := he
    ext
    · rw [hv]
    · rw [hi]
    · rw [← hd, ← hd', hdd]
    · rw [hj]
    · rw [← hl, ← hl', hll]
  refine ⟨sr2pl_filterMap_nodup (D.outL_nodup _) ?_, fun y => ?_, ?_, ?_⟩
  · intro a ha a' ha' b h1 h2
    have h1' := hlt a ha
    have h2' := hlt a' ha'
    rw [List.getElem?_eq_getElem h1', Option.map_some, Option.some.injEq] at h1
    rw [List.getElem?_eq_getElem h2', Option.map_some, Option.some.injEq] at h2
    have := hback _ (List.getElem_mem h1') _ (List.getElem_mem h2') (h1.trans h2.symm)
    exact (hin.hnd.getElem_inj_iff).1 this
  · unfold sr2plOut
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, hy⟩
      obtain ⟨htl, hem⟩ := (sr2pcT_mem_outL hin hD).1 ht
      rw [List.getElem?_eq_getElem htl, Option.map_some, Option.some.injEq] at hy
      subst hy
      have hx := (sr2pcT_em_iff hin hD htl).1 hem
      obtain ⟨he0, -, -, hm⟩ := hin.e0 (List.getElem_mem htl)
      rw [mem_srListSolsMasked]
      exact ⟨hm, hx, he0, by simp [sr2plLiftSol]⟩
    · intro hy
      rw [mem_srListSolsMasked] at hy
      obtain ⟨hm, hd, hl, hsum⟩ := hy
      let s : SrSol R J I wRed := ⟨y.v, y.i, reduceMod hw y.d, y.j, reduceMod hw y.l⟩
      have hs : s ∈ srListSolsMasked (ch.reduce hw) mask := by
        rw [mem_srListSolsMasked]
        exact ⟨hm, Finset.mem_image_of_mem _ hd, Finset.mem_image_of_mem _ hl,
          by show reduceMod hw y.d + reduceMod hw y.l = reduceMod hw (ch.T y.i y.j)
             rw [← map_add, hsum]⟩
      obtain ⟨t, htl, hts⟩ := List.mem_iff_getElem.1 (hin.hcomp s hs)
      obtain ⟨he0, -, -, -⟩ := sr2pl_merged_e0 hs (hin.hL1 s.v s.j).2
      have hey : sr2plE0 ch s = y.l := Finset.card_le_one.mp (hin.hL1 y.v y.j).2 _ he0 _ hl
      have hTy : ch.T y.i y.j - y.l = y.d := by rw [← hsum]; ring
      refine ⟨t, (sr2pcT_mem_outL hin hD).2 ⟨htl, (sr2pcT_em_iff hin hD htl).2 ?_⟩, ?_⟩
      · rw [hts, hey]; show ch.T y.i y.j - y.l ∈ ch.E y.v y.i; rw [hTy]; exact hd
      · rw [List.getElem?_eq_getElem htl, Option.map_some, hts]
        simp only [sr2plLiftSol, hey, hTy, s]
  · exact (sr2pl_filterMap_aux Lm (sr2plLiftSol ch) D.words srSolWords
      (fun t ht => sr2pl_words_eq hD ht) _ hlt).1.symm
  · exact (sr2pl_filterMap_aux Lm (sr2plLiftSol ch) D.words srSolWords
      (fun t ht => sr2pl_words_eq hD ht) _ hlt).2

set_option maxHeartbeats 1600000 in
/-- Every step along a chain is an unmerged reduced tuple: `Σ_t |chain t| ≤ Iw`. -/
lemma sr2pcT_chain_sum_le
    (hin : Sr2pcTIn lim ch mask hw μ csr Lm eco MSOL ECELL E_D MOD eTot KEY OFF CUR VAL HEAD
      NEXT OUT)
    (hD : D = sr2plD ch csr Lm eco μ MSOL ECELL E_D MOD eTot KEY OFF CUR VAL HEAD NEXT OUT) :
    ∑ t ∈ Finset.range D.nM, (D.chain t).length ≤ reducedSolCountMasked ch mask hw := by
  classical
  have hnM : D.nM = Lm.length := by subst hD; rfl
  rw [hnM, ← Fin.sum_univ_eq_sum_range]
  rw [Finset.sum_congr rfl fun t _ => (List.toFinset_card_of_nodup (by
    unfold Sr2plData.chain; exact sr2hpChain_nodup _ _ _ _)).symm, ← Finset.card_sigma]
  have hmemq : ∀ (t : ℕ) (ht : t < Lm.length) (q : ℕ), q ∈ D.chain t →
      eco (Lm[t].v.val * J + Lm[t].i.val) ≤ q ∧ q < eco (Lm[t].v.val * J + Lm[t].i.val + 1) ∧
      (μ (E_D + q)).toNat % 2 ^ wRed = Lm[t].d.val := by
    intro t ht q hq
    subst hD
    unfold Sr2plData.chain at hq
    simp only [sr2plD, Sr2plData.keyF, Sr2plData.keyE, sr2plAt_of_lt ht] at hq
    rw [sr2hpChain_mem] at hq
    exact ⟨hq.1, by omega, hq.2.2⟩
  have hcm : ∀ (t : ℕ) (ht : t < Lm.length), eco (Lm[t].v.val * J + Lm[t].i.val + 1) ≤ eTot := by
    intro t ht
    have hidx := sr2pl_idx_lt Lm[t].v.isLt Lm[t].i.isLt
    have h2 : ∀ a b, a ≤ b → b ≤ R * J → eco a ≤ eco b := fun a b hab hb => by
      induction hab with
      | refl => exact le_rfl
      | step hm ih => exact (ih (by omega)).trans (hin.hecoMono _ (by omega))
    exact (h2 _ _ (by omega) le_rfl).trans hin.hecoTot
  have hval : ∀ (t : ℕ) (ht : t < Lm.length) (q : ℕ), q ∈ D.chain t →
      μ (E_D + q) = (((μ (E_D + q)).toNat : ℕ) : ZMod (2 ^ w)).val ∧
      reduceMod hw (((μ (E_D + q)).toNat : ℕ) : ZMod (2 ^ w)) = Lm[t].d := by
    intro t ht q hq
    obtain ⟨h1, h2, h3⟩ := hmemq t ht q hq
    obtain ⟨hn, hlt⟩ := hin.hED q (by have := hcm t ht; omega)
    have hv : (((μ (E_D + q)).toNat : ℕ) : ZMod (2 ^ w)).val = (μ (E_D + q)).toNat := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    refine ⟨by rw [hv, Int.toNat_of_nonneg hn], ZMod.val_injective _ ?_⟩
    rw [reduceMod_val, hv, h3]
  unfold reducedSolCountMasked
  refine Finset.card_le_card_of_injOn (fun x => (⟨(Lm[x.1.val]'x.1.isLt).v,
    (Lm[x.1.val]'x.1.isLt).i, (((μ (E_D + x.2)).toNat : ℕ) : ZMod (2 ^ w)),
    (Lm[x.1.val]'x.1.isLt).j, sr2plE0 ch (Lm[x.1.val]'x.1.isLt)⟩ : SrSol R J I w)) ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_sigma, List.mem_toFinset, Finset.mem_univ,
      true_and] at hx
    obtain ⟨⟨t, ht⟩, q⟩ := x
    have hq : q ∈ D.chain t := hx
    obtain ⟨he0, hl, hd, hm⟩ := hin.e0 (List.getElem_mem ht)
    obtain ⟨hv1, hv2⟩ := hval t ht q hq
    obtain ⟨h1, h2, -⟩ := hmemq t ht q hq
    have hsum : Lm[t].d + Lm[t].l = reduceMod hw (ch.T Lm[t].i Lm[t].j) := by
      rw [← hd, ← hl, ← map_add]; ring_nf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
      Finset.mem_filter, Finset.mem_coe]
    exact ⟨hm, ((hin.hEcell _ _).2 _).2 ⟨q, h1, h2, hv1⟩, he0, by rw [hv2, hl, hsum]⟩
  · intro x hx x' hx' he
    simp only [Finset.mem_coe, Finset.mem_sigma, List.mem_toFinset, Finset.mem_univ,
      true_and] at hx hx'
    obtain ⟨⟨t, ht⟩, q⟩ := x
    obtain ⟨⟨t', ht'⟩, q'⟩ := x'
    have hq : q ∈ D.chain t := hx
    have hq' : q' ∈ D.chain t' := hx'
    simp only [SrSol.mk.injEq] at he
    obtain ⟨hv, hi, hd, hj, hl⟩ := he
    obtain ⟨-, hl0, -, -⟩ := hin.e0 (List.getElem_mem ht)
    obtain ⟨-, hl0', -, -⟩ := hin.e0 (List.getElem_mem ht')
    obtain ⟨hv1, hv2⟩ := hval t ht q hq
    obtain ⟨hv1', hv2'⟩ := hval t' ht' q' hq'
    have hss : Lm[t] = Lm[t'] := by
      ext
      · rw [hv]
      · rw [hi]
      · rw [← hv2, ← hv2', hd]
      · rw [hj]
      · rw [← hl0, ← hl0', hl]
    have htt : t = t' := (hin.hnd.getElem_inj_iff).1 hss
    subst htt
    have hqq : q = q' := by
      obtain ⟨h1, h2, -⟩ := hmemq t ht q hq
      obtain ⟨h1', h2', -⟩ := hmemq t ht q' hq'
      exact (hin.hEcell _ _).1 q q' h1 h2 h1' h2' (by rw [hv1, hv1', hd])
    subst hqq
    rfl


end Inst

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
# Hub2 piece callee: what the position-record lift computes (`ModSr2Hub2CallLiftSem`)

Part of `sr2hb2_pieceLib`. `sr2hcLift_sem` is `sr2pcTLift_sem` (`ModSr2HubPieceCallTailLift`, the
lift on a **candidate** list `Sr2pcTIn`, which covers both the child output of mode 0 and the tail
generator) for the driver `sr2hcLiftBody`: the emitted records are the **position records**
`sr2hcPW pos y = (v, i, pos y, j, l)` of the masked full solutions `y`, where `pos y`
(`sr2hcPos`) is the position of the key `y.d` inside the `E` cell `(y.v, y.i)` (unique by
`hEcell`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Pos

variable {R J I w : ℕ}

open Classical in
/-- The position of the key `y.d` in the `E` cell `(y.v, y.i)` (`0` if absent). -/
noncomputable def sr2hcPos (μ : ℕ → ℤ) (E_D : ℕ) (eco : ℕ → ℕ) (y : SrSol R J I w) : ℕ :=
  if h : ∃ q, eco (y.v.val * J + y.i.val) ≤ q ∧ q < eco (y.v.val * J + y.i.val + 1) ∧
      μ (E_D + q) = (y.d.val : ℤ) then h.choose else 0

lemma sr2hcPos_spec {μ : ℕ → ℤ} {E_D : ℕ} {eco : ℕ → ℕ} {y : SrSol R J I w}
    (h : ∃ q, eco (y.v.val * J + y.i.val) ≤ q ∧ q < eco (y.v.val * J + y.i.val + 1) ∧
      μ (E_D + q) = (y.d.val : ℤ)) :
    eco (y.v.val * J + y.i.val) ≤ sr2hcPos μ E_D eco y ∧
      sr2hcPos μ E_D eco y < eco (y.v.val * J + y.i.val + 1) ∧
      μ (E_D + sr2hcPos μ E_D eco y) = (y.d.val : ℤ) := by
  unfold sr2hcPos; rw [dif_pos h]; exact h.choose_spec

/-- The position record of a full solution. -/
def sr2hcPW (pos : SrSol R J I w → ℕ) (y : SrSol R J I w) : List ℤ :=
  [(y.v.val : ℤ), (y.i.val : ℤ), (pos y : ℤ), (y.j.val : ℤ), (y.l.val : ℤ)]

end Pos

lemma sr2hc_filterMap_aux {α β : Type*} (Lm : List α) (g : α → β) (W : ℕ → List ℤ)
    (SW : β → List ℤ) :
    ∀ l : List ℕ, (∀ t ∈ l, t < Lm.length) →
      (∀ t ∈ l, ∀ ht : t < Lm.length, W t = SW (g Lm[t])) →
      l.flatMap W = (l.filterMap fun t => Lm[t]?.map g).flatMap SW
  | [], _, _ => by simp
  | t :: l, hl, hW => by
    have ht := hl t (List.mem_cons_self ..)
    have h2 := sr2hc_filterMap_aux Lm g W SW l (fun u hu => hl u (List.mem_cons_of_mem _ hu))
      (fun u hu => hW u (List.mem_cons_of_mem _ hu))
    rw [List.filterMap_cons, List.getElem?_eq_getElem ht, Option.map_some]
    simp only [List.flatMap_cons, h2, hW t (List.mem_cons_self ..) ht]

section Inst

variable {R J I w wRed : ℕ} {lim : Limits} {ch : SrListInst R J I w}
  {mask : Fin J → Fin I → Bool} {hw : wRed ≤ w} {μ : ℕ → ℤ} {csr : SrListCsr ch μ}
  {Lm : List (SrSol R J I wRed)} {eco : ℕ → ℕ}
  {MSOL ECELL E_D MOD eTot KEY OFF CUR VAL HEAD NEXT OUT : ℕ} {D : Sr2plData}

set_option maxHeartbeats 1600000 in
/-- The record of an emitting merged record is the position record of its lift. -/
lemma sr2hc_words_eq
    (hin : Sr2pcTIn lim ch mask hw μ csr Lm eco MSOL ECELL E_D MOD eTot KEY OFF CUR VAL HEAD
      NEXT OUT)
    (hD : D = sr2plD ch csr Lm eco μ MSOL ECELL E_D MOD eTot KEY OFF CUR VAL HEAD NEXT OUT)
    {t : ℕ} (ht : t < Lm.length) (hem : D.em t) :
    D.hcWords t = sr2hcPW (sr2hcPos μ E_D eco) (sr2plLiftSol ch Lm[t]) := by
  have hcm : eco (Lm[t].v.val * J + Lm[t].i.val + 1) ≤ eTot := by
    have hidx := sr2pl_idx_lt Lm[t].v.isLt Lm[t].i.isLt
    have h2 : ∀ a b, a ≤ b → b ≤ R * J → eco a ≤ eco b := fun a b hab hb => by
      induction hab with
      | refl => exact le_rfl
      | step hm ih => exact (ih (by omega)).trans (hin.hecoMono _ (by omega))
    exact (h2 _ _ (by omega) le_rfl).trans hin.hecoTot
  -- the chain node found
  have hem' := hem
  unfold Sr2plData.em sr2plEm at hem'
  obtain ⟨-, hx⟩ := hem'
  obtain ⟨hqm, hqv⟩ := sr2hcLast_mem hx
  set q := sr2hcLast (D.chain t) (fun q => (D.val q : ℤ)) ((sr2plX (D.tv t) (D.evF t) D.Q : ℕ) : ℤ)
    with hqdef
  have hqc : eco (Lm[t].v.val * J + Lm[t].i.val) ≤ q ∧
      q < eco (Lm[t].v.val * J + Lm[t].i.val + 1) := by
    have hq := hqm
    rw [hD] at hq
    unfold Sr2plData.chain at hq
    simp only [sr2plD, Sr2plData.keyF, Sr2plData.keyE, sr2plAt_of_lt ht] at hq
    rw [sr2hpChain_mem] at hq
    exact ⟨hq.1, by omega⟩
  -- its value is the key of the lift
  have hxv : ((sr2plX (D.tv t) (D.evF t) D.Q : ℕ) : ℤ) =
      ((ch.T Lm[t].i Lm[t].j - sr2plE0 ch Lm[t]).val : ℤ) := by
    subst hD; simp only [sr2plD, sr2plAt_of_lt ht, sr2plX_eq]
  have hμq : μ (E_D + q) = ((ch.T Lm[t].i Lm[t].j - sr2plE0 ch Lm[t]).val : ℤ) := by
    rw [← hxv, ← hqv]
    have hnn := (hin.hED q (by omega)).1
    subst hD; simp only [sr2plD]; rw [Int.toNat_of_nonneg hnn]
  have hex : ∃ q', eco ((sr2plLiftSol ch Lm[t]).v.val * J + (sr2plLiftSol ch Lm[t]).i.val) ≤ q' ∧
      q' < eco ((sr2plLiftSol ch Lm[t]).v.val * J + (sr2plLiftSol ch Lm[t]).i.val + 1) ∧
      μ (E_D + q') = ((sr2plLiftSol ch Lm[t]).d.val : ℤ) := ⟨q, hqc.1, hqc.2, hμq⟩
  obtain ⟨p1, p2, p3⟩ := sr2hcPos_spec hex
  have hpq : sr2hcPos μ E_D eco (sr2plLiftSol ch Lm[t]) = q :=
    (hin.hEcell Lm[t].v Lm[t].i).1 _ _ p1 p2 hqc.1 hqc.2 (by rw [p3, hμq]; rfl)
  unfold Sr2plData.hcWords sr2hcPW
  rw [hpq, ← hqdef]
  subst hD
  simp only [sr2plD, sr2plAt_of_lt ht, sr2plLiftSol]

set_option maxHeartbeats 1600000 in
/-- **The position-record lift on a candidate list.** Same bound as `sr2pcTLift_sem`. -/
theorem sr2hcLift_sem {P : Program} {d iCsr iLift : ℕ}
    (hpL : P[iLift]? = some (sr2hcLiftBody iCsr)) (hpC : P[iCsr]? = some akkBuildCsrBody)
    (hd : d < lim.depth)
    (hin : Sr2pcTIn lim ch mask hw μ csr Lm eco MSOL ECELL E_D MOD eTot KEY OFF CUR VAL HEAD
      NEXT OUT) :
    Meets lim P iLift d
      (sr2plD ch csr Lm eco μ MSOL ECELL E_D MOD eTot KEY OFF CUR VAL HEAD NEXT OUT).args μ
      (400 * (Lm.length + R * J + 2 ^ wRed + eTot + reducedSolCountMasked ch mask hw + 1))
      fun r μ' => ∃ Lf : List (SrSol R J I w), Lf.Nodup ∧
        (∀ y, y ∈ Lf ↔ y ∈ srListSolsMasked ch mask) ∧ r = (Lf.length : ℤ) ∧
        Seg μ' OUT (Lf.flatMap (sr2hcPW (sr2hcPos μ E_D eco))) ∧ ∀ a < KEY, μ' a = μ a := by
  set D := sr2plD ch csr Lm eco μ MSOL ECELL E_D MOD eTot KEY OFF CUR VAL HEAD NEXT OUT with hD
  have hin0 := hin.in0
  rw [← hD] at hin0
  have hsteps := D.steps_le hin0.hkey hin0.hcellMono hin0.hcellTot
  have hch := sr2pcT_chain_sum_le hin hD
  have hnM : D.nM = Lm.length := rfl
  have hRJ : D.RJ = R * J := rfl
  have hRb : D.Rb = 2 ^ wRed := rfl
  have heT : D.eTot = eTot := rfl
  have hOUT : D.OUT = OUT := rfl
  obtain ⟨hnd, hmem, hlen, -⟩ := sr2pcTOut_spec hin hD
  have hfl : (D.outL D.RJ).flatMap D.hcWords =
      (sr2plOut ch Lm D).flatMap (sr2hcPW (sr2hcPos μ E_D eco)) := by
    unfold sr2plOut
    refine sr2hc_filterMap_aux Lm (sr2plLiftSol ch) D.hcWords _ _
      (fun t ht => ((sr2pcT_mem_outL hin hD).1 ht).1) (fun t ht htl => ?_)
    exact sr2hc_words_eq hin hD htl ((sr2pcT_mem_outL hin hD).1 ht).2
  refine (sr2hcLift_meets hpL hpC hd hin0).mono (by clear_value D; omega) ?_
  rintro r μ' ⟨hr, hseg, hkeep⟩
  refine ⟨sr2plOut ch Lm D, hnd, hmem, by rw [hr, hlen], ?_, fun a ha => hkeep a ha⟩
  rw [← hOUT, ← hfl]; exact hseg

end Inst

end APSPResearch.Modular.SharedRows

end
end

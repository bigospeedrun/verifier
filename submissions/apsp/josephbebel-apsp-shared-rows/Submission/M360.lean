module

public import Submission.M133
public import Submission.M139
public import Submission.M160
public import Submission.M167
public import Submission.M168
public meta import Submission.M3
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
# W16(a) affine kind RAM, point data: the two-index fill, table on either side of the context
(`ModSr2LayAffineKindRamFrPtsPf`)

Prefix `sr2lakptPf`. The same procedure `sr2lkrf2Body iX` as `sr2lkrf2_meets`
(ModSr2LayVisKindProjRamFrLp), but the table may lie **below** the context record (the per-point
outputs sit below the record, `Sr2lakptTabs.ctx`): hypothesis `CTX + 2 ≤ TAB ∨ TAB + n ≤ CTX`.
Kept: every cell below `PB` outside the table and the two counter cells (`Sr2lakptPfOut`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The cells kept by the two-index fill: below `PB`, outside the table and the counters. -/
def Sr2lakptPfOut (CTX TAB n PB a : ℕ) : Prop :=
  a < PB ∧ (a < TAB ∨ TAB + n ≤ a) ∧ (a < CTX ∨ CTX + 2 ≤ a)

set_option maxHeartbeats 8000000 in
/-- **The two-index fill procedure meets** its contract. -/
theorem sr2lakptPf_meets {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d D : ℕ}
    {e : Sr2lnkrexE} (hp : P[p]? = some (sr2lkrf2Body iX))
    (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog e))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {n1 n2 nc TAB PB CTX tE : ℕ} {f : ℕ → ℕ → ℕ → ℕ}
    (hCT : CTX + 2 ≤ TAB ∨ TAB + n1 * n2 * nc ≤ CTX) (hCS : CTX + 2 ≤ PB) (hTP : TAB + n1 * n2 * nc ≤ PB) (hD : 5 + sr2lnkrexDep e ≤ D)
    (hsp : PB + D ≤ lim.space) (hnn : n1 * n2 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hval : ∀ l₁ < n1, ∀ l₂ < n2, ∀ c < nc, ∀ ν : ℕ → ℤ,
      (∀ a, Sr2lakptPfOut CTX TAB (n1 * n2 * nc) PB a → ν a = μ a) →
      ν CTX = (l₁ : ℤ) → ν (CTX + 1) = (l₂ : ℤ) →
      Sr2lnkrexG lim.word lim.space PB D ν e
        (sr2lakrfxEnv nc (TAB + (l₁ * n2 + l₂) * nc) PB CTX c) (f l₁ l₂ c) tE) :
    Meets lim P p d [(n1 : ℤ), (n2 : ℤ), (nc : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T n1 n2 nc tE)
      fun res μ' => res = 0 ∧
        (∀ l₁ < n1, ∀ l₂ < n2, ∀ c < nc,
          μ' (TAB + (l₁ * n2 + l₂) * nc + c) = (f l₁ l₂ c : ℤ)) ∧
        ∀ a, Sr2lakptPfOut CTX TAB (n1 * n2 * nc) PB a → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lkrf2Body sr2lkrf2T
  have hspz : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hnnz : ((n1 : ℤ) * n2) ≤ lim.space := by exact_mod_cast hnn
  have hnT0 : (0 : ℤ) ≤ (n1 : ℤ) * n2 := by positivity
  light_set ((n1 : ℤ) * n2)
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  let I : ℕ → State → Prop := fun i σ => ∃ μ' : ℕ → ℤ, ∃ z : ℤ,
    σ = ⟨frame [(n1 : ℤ), (n2 : ℤ), (nc : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ), (i : ℤ),
      ((i / n2 : ℕ) : ℤ), ((i % n2 : ℕ) : ℤ), (n1 : ℤ) * n2, z], μ'⟩ ∧
      (∀ i' < i, ∀ c < nc, μ' (TAB + i' * nc + c) = (f (i' / n2) (i' % n2) c : ℤ)) ∧
      ∀ a, a < PB → (a < TAB ∨ TAB + i * nc ≤ a) → (a < CTX ∨ CTX + 2 ≤ a) → μ' a = μ a
  refine Ends.next (n1 * n2 * (sr2lakrfxT nc tE + 80) + 10)
    (Ends.for I (n1 * n2) (sr2lakrfxT nc tE + 72) ?start ?round ?done ?bound
    (by push_cast; omega) (by simp only [Expr.cost]; ring_nf; omega))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  case start =>
    refine ⟨μ, 0, ?_, fun i' hi' => absurd hi' (Nat.not_lt_zero _), fun a _ _ _ => rfl⟩
    simp only [State.mk.injEq, and_true]
    rw [update_frame_setLocal]
    funext i
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [frame]
  case bound =>
    rintro i σ hi - ⟨μ', z, rfl, -⟩
    simp [frame]
  case done =>
    rintro σ - ⟨μ', z, rfl, hG1, hG2⟩
    refine Ends.setLast ?_ (by simp; linarith) (by simp [Expr.cost])
    refine ⟨by simp, fun l₁ hl₁ l₂ hl₂ c hc => ?_, fun a ⟨ha1, ha2, ha3⟩ => hG2 a ha1 ha2 ha3⟩
    have hlt : l₁ * n2 + l₂ < n1 * n2 := by
      have := sr2lvkdsl_mul n2 hl₁; omega
    have e := hG1 _ hlt c hc
    have hq : (l₁ * n2 + l₂) / n2 = l₁ ∧ (l₁ * n2 + l₂) % n2 = l₂ :=
      (Nat.div_mod_unique (by omega)).2 ⟨by ring, hl₂⟩
    rw [hq.1, hq.2] at e
    exact e
  case round =>
    rintro i σ hi - ⟨μ', z, rfl, hG1, hG2⟩
    have hn2 : 0 < n2 := by
      rcases Nat.eq_zero_or_pos n2 with h | h
      · subst h; simp at hi
      · exact h
    have hl₁ : i / n2 < n1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)
    have hl₂ : i % n2 < n2 := Nat.mod_lt _ hn2
    have hdm : i / n2 * n2 + i % n2 = i := Nat.div_add_mod' i n2
    have hinc := sr2lvkdsl_mul nc hi
    have hTi : TAB + i * nc + nc ≤ PB := by omega
    -- the two counter stores
    have hCz : (CTX : ℤ) + 1 + 1 ≤ lim.space := by exact_mod_cast (show CTX + 2 ≤ lim.space by omega)
    have hq1 : ((i / n2 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show i / n2 ≤ lim.space by
      have : i / n2 ≤ i := Nat.div_le_self _ _; omega)
    have hq2 : ((i % n2 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show i % n2 ≤ lim.space by
      have : i % n2 ≤ i := Nat.mod_le _ _; omega)
    light_store CTX ((i / n2 : ℕ) : ℤ)
    light_store (CTX + 1) ((i % n2 : ℕ) : ℤ)
    -- the row fill
    set μ2 := Function.update (Function.update μ' CTX ((i / n2 : ℕ) : ℤ)) (CTX + 1)
      ((i % n2 : ℕ) : ℤ) with hμ2
    have hrow := sr2lakrfx_meets (lim := lim) (P := P) (d := d + 1) (D := D) (μ := μ2)
      (n := nc) (OUT := TAB + i * nc) (PB := PB) (CTX := CTX) (tE := tE)
      (f := f (i / n2) (i % n2)) hX hE hdiv hpow hlog (by omega) hD hsp hsw
      (le_trans (by exact_mod_cast (show CTX ≤ lim.space by omega)) hsw) (by omega)
      (fun c hc ν hag => by
        have := hval (i / n2) hl₁ (i % n2) hl₂ c hc ν (fun a ⟨ha1, ha2, ha3⟩ => by
            have hout : a < TAB + i * nc ∨ TAB + i * nc + nc ≤ a := by
              have : i * nc + nc ≤ n1 * n2 * nc := hinc; omega
            rw [hag a ha1 hout, hμ2, Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]
            exact hG2 a ha1 (by
              rcases ha2 with h | h
              · exact Or.inl h
              · exact Or.inr (by omega)) ha3)
          (by rw [hag CTX (by omega) (by omega), hμ2, Function.update_of_ne (by omega),
            Function.update_self])
          (by rw [hag (CTX + 1) (by omega) (by omega), hμ2, Function.update_self])
        rwa [hdm] at this)
    have hOz : ((TAB + i * nc : ℕ) : ℤ) = (TAB : ℤ) + (i : ℤ) * (nc : ℤ) := by push_cast; ring
    light_call hrow using hOz with r1 μ1 ⟨hP1, hP2⟩
    have hmem : (∀ i' < i + 1, ∀ c < nc, μ1 (TAB + i' * nc + c) =
        (f (i' / n2) (i' % n2) c : ℤ)) ∧
        ∀ a, a < PB → (a < TAB ∨ TAB + (i + 1) * nc ≤ a) → (a < CTX ∨ CTX + 2 ≤ a) →
          μ1 a = μ a := by
      refine ⟨fun i' hi' c hc => ?_, fun a ha1 ha2 ha3 => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | rfl
        · have := sr2lvkdsl_mul nc h
          rw [hP2 _ (by omega) (Or.inl (by omega)), hμ2, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
          exact hG1 i' h c hc
        · exact hP1 c hc
      · rw [Nat.add_mul, one_mul] at ha2
        rcases ha2 with h | h
        · rw [hP2 a ha1 (Or.inl (by omega)), hμ2, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
          exact hG2 a ha1 (Or.inl h) ha3
        · rw [hP2 a ha1 (Or.inr (by omega)), hμ2, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
          exact hG2 a ha1 (Or.inr (by omega)) ha3
    obtain ⟨hst1, hst2⟩ := sr2lvkdsl_step (i := i) hn2
    have hqz : ((i / n2 : ℕ) : ℤ) + 1 ≤ lim.space := by
      exact_mod_cast (show i / n2 + 1 ≤ lim.space by
        have : i / n2 < n1 := hl₁
        have : n1 ≤ n1 * n2 := Nat.le_mul_of_pos_right _ hn2
        omega)
    have hrz : ((i % n2 : ℕ) : ℤ) + 1 ≤ lim.space := by
      exact_mod_cast (show i % n2 + 1 ≤ lim.space by
        have hn1 : 0 < n1 := by
          rcases Nat.eq_zero_or_pos n1 with h | h
          · subst h; simp at hi
          · exact h
        have : n2 ≤ n1 * n2 := Nat.le_mul_of_pos_left _ hn1
        omega)
    have c1 : ((i / n2 : ℕ) : ℤ) = (i : ℤ) / (n2 : ℤ) := Int.natCast_div i n2
    have c2 : ((i % n2 : ℕ) : ℤ) = (i : ℤ) % (n2 : ℤ) := Int.natCast_mod i n2
    have y0 : (0 : ℤ) ≤ (i : ℤ) / (n2 : ℤ) := by rw [← c1]; positivity
    have y1 : (i : ℤ) / (n2 : ℤ) + 1 ≤ lim.space := by rw [← c1]; exact hqz
    have y2 : (0 : ℤ) ≤ (i : ℤ) % (n2 : ℤ) := by rw [← c2]; positivity
    have y3 : (i : ℤ) % (n2 : ℤ) + 1 ≤ lim.space := by rw [← c2]; exact hrz
    light_if f1 f2 : i % n2 + 1 = n2
    · obtain ⟨e1, e2⟩ := hst1 f1
      have x1 : ((i + 1 : ℕ) : ℤ) / (n2 : ℤ) = ((i / n2 : ℕ) : ℤ) + 1 := by
        rw [← Int.natCast_div, e1]; push_cast; ring
      have x2 : ((i + 1 : ℕ) : ℤ) % (n2 : ℤ) = 0 := by
        rw [← Int.natCast_mod, e2]; rfl
      have x1' : ((i : ℤ) + 1) / (n2 : ℤ) = ((i / n2 : ℕ) : ℤ) + 1 := by rw [← x1]; push_cast; rfl
      have x2' : ((i : ℤ) + 1) % (n2 : ℤ) = 0 := by rw [← x2]; push_cast; rfl
      have y4 : ((i : ℤ) + 1) / (n2 : ℤ) = (i : ℤ) / (n2 : ℤ) + 1 := by rw [x1', c1]
      light_set (0 : ℤ) using x1, x2, x1', x2', hqz, y0, y1, y4
      light_set (((i / n2 : ℕ) : ℤ) + 1) using x1, x2, x1', x2', hqz, y0, y1, y4
      refine ⟨by simp, μ1, r1, ?_, hmem.1, hmem.2⟩
      simp only [State.mk.injEq, and_true]
      rw [update_frame_setLocal]
      simp only [setLocal, e1, e2]
      push_cast
      rfl
    · obtain ⟨e1, e2⟩ := hst2 f2
      have x1 : ((i + 1 : ℕ) : ℤ) / (n2 : ℤ) = ((i / n2 : ℕ) : ℤ) := by
        rw [← Int.natCast_div, e1]
      have x2 : ((i + 1 : ℕ) : ℤ) % (n2 : ℤ) = ((i % n2 : ℕ) : ℤ) + 1 := by
        rw [← Int.natCast_mod, e2]; push_cast; ring
      have x1' : ((i : ℤ) + 1) / (n2 : ℤ) = ((i / n2 : ℕ) : ℤ) := by rw [← x1]; push_cast; rfl
      have x2' : ((i : ℤ) + 1) % (n2 : ℤ) = ((i % n2 : ℕ) : ℤ) + 1 := by rw [← x2]; push_cast; rfl
      have y4 : ((i : ℤ) + 1) / (n2 : ℤ) = (i : ℤ) / (n2 : ℤ) := by rw [x1', c1]
      have y5 : ((i : ℤ) + 1) % (n2 : ℤ) = (i : ℤ) % (n2 : ℤ) + 1 := by rw [x2', c2]
      light_set (((i % n2 : ℕ) : ℤ) + 1) using x1, x2, x1', x2', hrz, y0, y1, y2, y3, y4, y5
      refine ⟨by simp, μ1, r1, ?_, hmem.1, hmem.2⟩
      simp only [State.mk.injEq, and_true]
      rw [update_frame_setLocal]
      simp only [setLocal, e1, e2]
      push_cast
      rfl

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
# W16(a) affine kind RAM, point data: the local keys KB (`ModSr2LayAffineKindRamFrPtsKb`)

Prefix `sr2lakptKb`. Per point `r = v·nP + a` and block `β < nB`:

    KB[r·nB + β] = sr2lakptK lay φ v a β

(`0` at dense blocks, else `(OSblk·2^ap + APblk)·17^nJ + Enc17 nJ (J (CX U) (SPd ls) β)`), from the
CXP table (`CTX[kC]`, `CXP[r·dX + l] = (CX U l).val`), FR (`CTX + 3`), MT (`CTX + 7`) and LAY.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-- `17^n`. -/
def sr2lakptKbP (n : Sr2lnkrexE) : Sr2lnkrexE := red .prod n (c 1) (c 17)

/-- The coefficient sum `Σ_{i<dX} MT[FR'[(m − dX)·dX + i]]·CXP'[i]` (env length 27: `21` dX, `22`
`FR + OffT`, `23` `CXP + r·dX`, `24` MT, `26` m). -/
def sr2lakptKbS : Sr2lnkrexE :=
  red .sum (v 21) (c 0) (mul (ld (add (v 24) (ld (add (v 22)
    (add (mul (sub (v 26) (v 21)) (v 21)) (v 27)))))) (ld (add (v 23) (v 27))))

/-- The digit `(M x b m).val` (env length 26, `25` = c; binds `26` = m = off nJ + c). -/
def sr2lakptKbJE : Sr2lnkrexE :=
  lett (add (v 20) (v 25)) <|
  Sr2lnkrexE.lt (v 26) (v 21) (ld (add (v 23) (v 26)))
    (sr2lnkrexmLmd 27 (add (sr2lnkrexmLmd 27 (sr2lnkrexmLdiv 27 (v 16)
      (sr2lakptKbP (sub (v 26) (v 21)))) (c 17)) sr2lakptKbS) (c 17))

/-- The numeric digit. -/
def sr2lakptKbJ (xv dv : ℕ → ℕ) (lsp dX m : ℕ) : ℕ :=
  if m < dX then xv m else
    (lsp / 17 ^ (m - dX) % 17 + ∑ i ∈ range dX, dv ((m - dX) * dX + i) % 17 * xv i) % 17

/-- Per-type tables. -/
def sr2lakptKbDn (τ : Sr2lakTy) : ℕ := if τ.dense then 1 else 0

/-- Bound of the per-type tables. -/
def sr2lakptKbK (lay : Sr2lakLay) : ℕ :=
  ∑ j ∈ range lay.nTy, ((lay.tys j).oS + (lay.tys j).ap + (lay.tys j).nJ) + lay.nTy + 1

theorem sr2lakptKb_K (lay : Sr2lakLay) (f : Sr2lakTy → ℕ)
    (hf : ∀ τ, f τ ≤ τ.oS + τ.ap + τ.nJ + 1) : ∀ y ∈ sr2lakptTab lay f, y ≤ sr2lakptKbK lay := by
  intro y hy
  unfold sr2lakptTab at hy
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
  have := single_le_sum (f := fun j => (lay.tys j).oS + (lay.tys j).ap + (lay.tys j).nJ)
    (fun _ _ => Nat.zero_le _) (mem_range.2 (List.mem_range.1 hj))
  have := hf (lay.tys j)
  unfold sr2lakptKbK; omega

/-- The key body at a non-dense block (env length 9: `5` row, `6` LAY, `7` the block record,
`8` the type). -/
def sr2lakptKbBE (lay : Sr2lakLay) (kC : ℕ) : Sr2lnkrexE :=
  lett (ld (add (v 3) (c 1))) <|
  lett (pow2 (add (add (ld (add (v 6) (c 21))) (ld (add (v 6) (c 22)))) (ld (add (v 6) (c 23))))) <|
  lett (sr2lnkrexmLdiv 11 (v 9) (v 10)) <|
  lett (ld (add (v 6) (c 18))) <|
  lett (Sr2lnkrexE.lt (v 12) (c 1) (v 11) (sr2lnkrexmLmd 13 (v 11) (v 12))) <|
  lett (sr2lakptKbP (ld (add (v 6) (c 4)))) <|
  lett (pow2 (ld (add (v 6) (c 5)))) <|
  lett (sr2lnkrexmLmd 16 (sr2lnkrexmLdiv 16 (v 13) (v 15)) (v 14)) <|
  lett (sr2lnkrexmLmd 17 (sr2lnkrexmLdiv 17 (sr2lnkrexmLdiv 17 (v 9) (pow2 (ld (add (v 6) (c 21)))))
    (pow2 (ld (add (v 7) (c 13))))) (pow2 (tab (sr2lakptTab lay (·.oS)) (v 8)))) <|
  lett (sr2lnkrexmLmd 18 (sr2lnkrexmLdiv 18 (sr2lnkrexmLdiv 18 (v 13) (mul (v 15) (v 14)))
    (pow2 (ld (add (v 7) (c 5))))) (pow2 (tab (sr2lakptTab lay (·.ap)) (v 8)))) <|
  lett (tab (sr2lakptTab lay (·.nJ)) (v 8)) <|
  lett (ld (add (v 7) (c 4))) <|
  lett (ld (add (v 6) (c 1))) <|
  lett (add (ld (add (v 3) (c 3))) (ld (add (v 6) (c 13)))) <|
  lett (add (ld (add (v 3) (c kC))) (mul (v 5) (v 21))) <|
  lett (ld (add (v 3) (c 7))) <|
  add (mul (add (mul (v 17) (pow2 (tab (sr2lakptTab lay (·.ap)) (v 8)))) (v 18))
    (sr2lakptKbP (v 19))) (red .sum (v 19) (c 0) (mul sr2lakptKbJE (sr2lakptKbP (v 25))))

/-- The KB expression (env `[nc, OUT, PB, CTX, β]`). -/
def sr2lakptKbE (lay : Sr2lakLay) (kC : ℕ) : Sr2lnkrexE :=
  lett (add (mul (ld (v 3)) (ld (add (v 3) (c 18)))) (ld (add (v 3) (c 1)))) <|
  lett (ld (add (v 3) (c 2))) <|
  lett (add (v 6) (add (c 28) (mul (c 18) (v 4)))) <|
  lett (ld (v 7)) <|
  Sr2lnkrexE.eq (tab (sr2lakptTab lay sr2lakptKbDn) (v 8)) (c 1) (c 0) (sr2lakptKbBE lay kC)


set_option maxRecDepth 100000 in
theorem sr2lakptKb_dep (lay : Sr2lakLay) (kC : ℕ) : 5 + sr2lnkrexDep (sr2lakptKbE lay kC) ≤ 60 := by
  simp only [sr2lakptKbE, sr2lakptKbBE, sr2lakptKbJE, sr2lakptKbS, sr2lakptKbP, sr2lnkrexmLmd,
    sr2lnkrexmLdiv, sr2lnkrexDep]
  decide  -- closed after unfolding (CONSOL)


section Val

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lakptKb_p17 {env : List ℕ} {n : Sr2lnkrexE} {k tn : ℕ}
    (hn : Sr2lnkrexG W S PB D ν n env k tn) (hW : ((17 ^ k + k + 17 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptKbP n) env (17 ^ k) (10 + tn + 30 + k * 60) := by
  have hWn : ∀ y : ℕ, y ≤ 17 ^ k + k + 17 → (y : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast hy) hW
  have hP := Nat.zero_le (17 ^ k)
  have h1 := hWn (k + 1) (by linarith)
  have h17 := hWn 17 (by linarith)
  push_cast at h1 h17
  have h := Sr2lnkrexG.prod (fun _ => 17) hn h1 (fun j _ => Sr2lnkrexG.c h17)
    (fun j hj => hWn _ (by
      rw [prod_const, card_range]
      have := Nat.pow_le_pow_right (show 0 < 17 by norm_num) hj; omega))
  rw [prod_const, card_range] at h
  exact h.mono (by omega)

/-- The coefficient sum. -/
theorem sr2lakptKb_S {e : List ℕ} {dX TB XB MT m : ℕ} {xv dv : ℕ → ℕ}
    (hl : e.length = 27) (h21 : e.getD 21 0 = dX) (h22 : e.getD 22 0 = TB) (h23 : e.getD 23 0 = XB)
    (h24 : e.getD 24 0 = MT) (h26 : e.getD 26 0 = m)
    (hx : ∀ i < dX, ν (XB + i) = (xv i : ℤ)) (hxl : ∀ i < dX, xv i < 17)
    (hd : ∀ i < dX, ν (TB + ((m - dX) * dX + i)) = (dv ((m - dX) * dX + i) : ℤ))
    (hdX : ∀ i < dX, dv ((m - dX) * dX + i) ≤ S)
    (hmt : ∀ i < dX, ν (MT + dv ((m - dX) * dX + i)) = ((dv ((m - dX) * dX + i) % 17 : ℕ) : ℤ))
    (hxa : XB + dX ≤ PB) (hta : TB + ((m - dX) * dX + dX) ≤ PB)
    (hma : ∀ i < dX, MT + dv ((m - dX) * dX + i) < PB) (hPS : PB ≤ S)
    (hmS : m ≤ S) (hdXS : dX ≤ S)
    (hW : ((S + 289 * dX + 100 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lakptKbS e
      (∑ i ∈ range dX, dv ((m - dX) * dX + i) % 17 * xv i) (100 + dX * 400) := by
  have hWn : ∀ y : ℕ, y ≤ S + 289 * dX + 100 → (y : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast hy) hW
  have hsum : ∑ i ∈ range dX, dv ((m - dX) * dX + i) % 17 * xv i ≤ 289 * dX := by
    have : ∀ i ∈ range dX, dv ((m - dX) * dX + i) % 17 * xv i ≤ 289 := fun i hi => by
      have h1 := Nat.mod_lt (dv ((m - dX) * dX + i)) (show 0 < 17 by norm_num)
      have h2 := hxl i (mem_range.1 hi)
      nlinarith
    have := sum_le_sum this
    simpa [mul_comm] using this
  have G := Sr2lnkrexG.sum (fun i => dv ((m - dX) * dX + i) % 17 * xv i)
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (k := 21) (by omega)
      h21 (by apply hWn; omega)) (by have h1 := hWn (dX + 1) (by omega); push_cast at h1; exact h1)
    (fun i hi => by
      have hel : (e ++ [i]).length = 28 := by simp [hl]
      have g : ∀ k y, k < 27 → e.getD k 0 = y → (e ++ [i]).getD k 0 = y := fun k y hk hy => by
        rw [List.getD_append _ _ _ _ (by omega)]; exact hy
      have hdi := hdX i hi
      have hmi := hmt i hi
      have hdm : dv ((m - dX) * dX + i) % 17 ≤ 17 := (Nat.mod_lt _ (by norm_num)).le
      have hxi := hxl i hi
      have hpr : dv ((m - dX) * dX + i) % 17 * xv i ≤ 289 := by nlinarith
      have hdd : (m - dX) * dX + i < (m - dX) * dX + dX := by omega
      have Ga := Sr2lnkrexG.ldv (x := TB + ((m - dX) * dX + i)) (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e ++ [i]) (k := 22) (y := TB) (by omega)
          (g 22 TB (by omega) h22) (by apply hWn; omega))
        (Sr2lnkrexG.add (Sr2lnkrexG.mul (Sr2lnkrexG.sub (Sr2lnkrexG.vat (k := 26) (y := m)
          (by omega) (g 26 m (by omega) h26) (by apply hWn; omega))
          (Sr2lnkrexG.vat (k := 21) (y := dX) (by omega) (g 21 dX (by omega) h21)
            (by apply hWn; omega)))
          (Sr2lnkrexG.vat (k := 21) (y := dX) (by omega) (g 21 dX (by omega) h21)
            (by apply hWn; omega)) (by apply hWn; omega))
          (Sr2lnkrexG.vat (k := 27) (y := i) (by omega) (by simp [List.getD_append_right, hl])
            (by apply hWn; omega)) (by apply hWn; omega)) (by apply hWn; omega))
        (by omega) (Or.inl (by omega)) (hd i hi) (by apply hWn; omega)
      have hmai := hma i hi
      have Gb := Sr2lnkrexG.ldv (x := MT + dv ((m - dX) * dX + i)) (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e ++ [i]) (k := 24) (y := MT) (by omega)
          (g 24 MT (by omega) h24) (by apply hWn; omega)) Ga (by apply hWn; omega))
        (by have := hma i hi; omega) (Or.inl (hma i hi)) hmi (by apply hWn; omega)
      have Gc := Sr2lnkrexG.ldv (x := XB + i) (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e ++ [i]) (k := 23) (y := XB) (by omega)
          (g 23 XB (by omega) h23) (by apply hWn; omega))
          (Sr2lnkrexG.vat (k := 27) (y := i) (by omega) (by simp [List.getD_append_right, hl])
            (by apply hWn; omega)) (by apply hWn; omega))
        (by omega) (Or.inl (by omega)) (hx i hi) (by apply hWn; omega)
      exact (Sr2lnkrexG.mul Gb Gc (hWn (dv ((m - dX) * dX + i) % 17 * xv i) (by omega))).mono
        (le_refl _))
    (by apply hWn; omega)
  refine G.mono ?_
  omega

/-- Time of one key digit. -/
def sr2lakptKbTc (X dX n : ℕ) : ℕ := 2000 + 3 * sr2lnkrexmLdT X X + 400 * dX + 200 * n

set_option maxRecDepth 100000 in
/-- One key digit `(M x b (off + c)).val · 17^c` (env length 26: `16` lsp, `20` off nJ, `21` dX,
`22` `FR + OffT`, `23` `CXP + r·dX`, `24` MT, `25` c). -/
theorem sr2lakptKb_J {e : List ℕ} {lsp oJ dX TB XB MT cc NT X n : ℕ} {xv dv : ℕ → ℕ}
    (hl : e.length = 26) (h16 : e.getD 16 0 = lsp) (h20 : e.getD 20 0 = oJ)
    (h21 : e.getD 21 0 = dX) (h22 : e.getD 22 0 = TB) (h23 : e.getD 23 0 = XB)
    (h24 : e.getD 24 0 = MT) (h25 : e.getD 25 0 = cc)
    (hx : ∀ i < dX, ν (XB + i) = (xv i : ℤ)) (hxl : ∀ i < dX, xv i < 17)
    (hd : ∀ j < NT, ν (TB + j) = (dv j : ℤ)) (hdS : ∀ j < NT, dv j ≤ S)
    (hmt : ∀ j < NT, ν (MT + dv j) = ((dv j % 17 : ℕ) : ℤ)) (hma : ∀ j < NT, MT + dv j < PB)
    (hNT : dX ≤ oJ + cc → (oJ + cc - dX) * dX + dX ≤ NT)
    (hxa : XB + dX ≤ PB) (hta : TB + NT ≤ PB) (hPS : PB ≤ S)
    (hlsp : lsp ≤ X) (h17m : dX ≤ oJ + cc → 17 ^ (oJ + cc - dX) ≤ X) (h17c : 17 ^ (cc + 1) ≤ X)
    (hdX : 289 * dX + 100 ≤ X) (hmX : oJ + cc ≤ X) (hmn : oJ + cc ≤ n) (hmS : oJ + cc ≤ S)
    (hdXS : dX ≤ S) (hW : ((S + 64 * X + 400 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (mul sr2lakptKbJE (sr2lakptKbP (v 25))) e
      (sr2lakptKbJ xv dv lsp dX (oJ + cc) * 17 ^ cc) (sr2lakptKbTc X dX n) := by
  have hWn : ∀ y : ℕ, y ≤ S + 64 * X + 400 → (y : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast hy) hW
  have hc17 : 17 ^ cc * 17 = 17 ^ (cc + 1) := (pow_succ 17 cc).symm
  have hc1 : 1 ≤ 17 ^ cc := Nat.one_le_pow _ _ (by norm_num)
  have hcc : cc < 17 ^ cc := Nat.lt_pow_self (by norm_num)
  set m := oJ + cc with hm
  have Gm := Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := e) (k := 20) (y := oJ) (by omega) h20 (by apply hWn; omega))
    (Sr2lnkrexG.vat (k := 25) (y := cc) (by omega) h25 (by apply hWn; omega)) (by apply hWn; omega)
  have g : ∀ k y, k < 26 → e.getD k 0 = y → (e ++ [m]).getD k 0 = y := fun k y hk hy => by
    rw [List.getD_append _ _ _ _ (by omega)]; exact hy
  have h26 : (e ++ [m]).getD 26 0 = m := by simp [List.getD_append_right, hl]
  have hel : (e ++ [m]).length = 27 := by simp [hl]
  have hJ := Sr2lnkrexG.lt (p := ld (add (v 23) (v 26)))
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e ++ [m]) (k := 26)
      (y := m) (by omega) h26 (by apply hWn; omega))
    (Sr2lnkrexG.vat (k := 21) (y := dX) (by omega) (g 21 dX (by omega) h21) (by apply hWn; omega))
    (vp := xv m)
    (fun hlt => by
      have := hxl m hlt
      exact Sr2lnkrexG.ldv (x := XB + m) (Sr2lnkrexG.add (Sr2lnkrexG.vat (k := 23) (y := XB)
        (by omega) (g 23 XB (by omega) h23) (by apply hWn; omega))
        (Sr2lnkrexG.vat (k := 26) (y := m) (by omega) h26 (by apply hWn; omega))
        (by apply hWn; omega)) (by omega) (Or.inl (by omega)) (hx m hlt) (by apply hWn; omega))
    (vq := (lsp / 17 ^ (m - dX) % 17 + ∑ i ∈ range dX, dv ((m - dX) * dX + i) % 17 * xv i) % 17)
    (tq := 1500 + 3 * sr2lnkrexmLdT X X + 400 * dX + 60 * n)
    (fun hge => by
      have hge' : dX ≤ m := by omega
      have hNT' := hNT hge'
      have h17 := h17m hge'
      have hk1 : 1 ≤ 17 ^ (m - dX) := Nat.one_le_pow _ _ (by norm_num)
      have hkk : m - dX < 17 ^ (m - dX) := Nat.lt_pow_self (by norm_num)
      have GS := sr2lakptKb_S (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (xv := xv) (dv := dv)
        hel (g 21 dX (by omega) h21) (g 22 TB (by omega) h22) (g 23 XB (by omega) h23)
        (g 24 MT (by omega) h24) h26 hx hxl
        (fun i hi => hd _ (by have := Nat.mul_le_mul_right dX (le_refl (m - dX)); omega))
        (fun i hi => hdS _ (by omega)) (fun i hi => hmt _ (by omega))
        hxa (by omega) (fun i hi => hma _ (by omega)) hPS (by omega) hdXS
        (by apply hWn; omega)
      have hsum : ∑ i ∈ range dX, dv ((m - dX) * dX + i) % 17 * xv i ≤ 289 * dX := by
        have : ∀ i ∈ range dX, dv ((m - dX) * dX + i) % 17 * xv i ≤ 289 := fun i hi => by
          have h1 := Nat.mod_lt (dv ((m - dX) * dX + i)) (show 0 < 17 by norm_num)
          have h2 := hxl i (mem_range.1 hi)
          nlinarith
        have := sum_le_sum this
        simpa [mul_comm] using this
      have GP := sr2lakptKb_p17 (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
        (env := e ++ [m] ++ [lsp]) (Sr2lnkrexG.sub
          (Sr2lnkrexG.vat (k := 26) (y := m) (by simp [hl])
            (by rw [List.getD_append _ _ _ _ (by simp [hl])]; exact h26) (by apply hWn; omega))
          (Sr2lnkrexG.vat (k := 21) (y := dX) (by simp [hl])
            (by rw [List.getD_append _ _ _ _ (by simp [hl])]; exact g 21 dX (by omega) h21)
            (by apply hWn; omega))) (by apply hWn; omega)
      have Gd := Sr2lnkrexG.ldiv (ℓ := 27) hel (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB)
        (D := D) (ν := ν) (env := e ++ [m]) (k := 16) (y := lsp) (by omega)
        (g 16 lsp (by omega) h16) (by apply hWn; omega)) GP hk1 (by apply hWn; omega)
      have hq : lsp / 17 ^ (m - dX) ≤ lsp := Nat.div_le_self _ _
      have Gr := Sr2lnkrexG.lmd (ℓ := 27) hel Gd (Sr2lnkrexG.c (n := 17) (by apply hWn; omega))
        (by norm_num) (by apply hWn; omega)
      have hr : lsp / 17 ^ (m - dX) % 17 < 17 := Nat.mod_lt _ (by norm_num)
      have GA := Sr2lnkrexG.add Gr GS (by apply hWn; omega)
      have Gf := Sr2lnkrexG.lmd (ℓ := 27) hel GA (Sr2lnkrexG.c (n := 17) (by apply hWn; omega))
        (by norm_num) (by apply hWn; omega)
      refine Gf.mono ?_
      have L1 := sr2lnkrexm_ldT_mono (x := lsp) (y := 17 ^ (m - dX)) (X := X) (Y := X) hlsp h17
      have L2 := sr2lnkrexm_ldT_mono (x := lsp / 17 ^ (m - dX)) (y := 17) (X := X) (Y := X)
        (by omega) (by omega)
      have L3 := sr2lnkrexm_ldT_mono
        (x := lsp / 17 ^ (m - dX) % 17 + ∑ i ∈ range dX, dv ((m - dX) * dX + i) % 17 * xv i)
        (y := 17) (X := X) (Y := X) (by omega) (by omega)
      omega)
  have hJv : (if m < dX then xv m else
      (lsp / 17 ^ (m - dX) % 17 + ∑ i ∈ range dX, dv ((m - dX) * dX + i) % 17 * xv i) % 17) =
      sr2lakptKbJ xv dv lsp dX m := rfl
  rw [hJv] at hJ
  have hJl : sr2lakptKbJ xv dv lsp dX m < 17 := by
    unfold sr2lakptKbJ; split_ifs with h
    · exact hxl m h
    · exact Nat.mod_lt _ (by norm_num)
  have GJ := Sr2lnkrexG.lett Gm hJ
  have GP := sr2lakptKb_p17 (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e)
    (Sr2lnkrexG.vat (k := 25) (y := cc) (by omega) h25 (by apply hWn; omega))
    (by apply hWn; omega)
  have hJP : sr2lakptKbJ xv dv lsp dX m * 17 ^ cc ≤ 17 ^ (cc + 1) := by
    rw [← hc17, mul_comm (17 ^ cc)]; exact Nat.mul_le_mul_right _ hJl.le
  refine (Sr2lnkrexG.mul GJ GP (by apply hWn; omega)).mono ?_
  unfold sr2lakptKbTc
  omega

/-- A context/record read `ld (v k + o)`. -/
theorem sr2lakptKb_rd {env : List ℕ} {k b o y : ℕ} (hk : k < env.length) (hb : env.getD k 0 = b)
    (hν : ν (b + o) = (y : ℤ)) (hP : b + o < PB) (hPS : PB ≤ S)
    (hW : (S : ℤ) ≤ W) (hy : (y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (ld (add (v k) (c o))) env y 60 := by
  have hWn : ∀ z : ℕ, z ≤ S → (z : ℤ) ≤ W := fun z hz => le_trans (by exact_mod_cast hz) hW
  exact (Sr2lnkrexG.ldv (x := b + o) (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB)
    (D := D) (ν := ν) (env := env) (k := k) (y := b) hk hb (by apply hWn; omega))
    (Sr2lnkrexG.c (n := o) (by apply hWn; omega)) (by apply hWn; omega)) (by omega)
    (Or.inl hP) hν hy).mono (by omega)

/-- The numeric key at a non-dense block. -/
def sr2lakptKbN (lay : Sr2lakLay) (β a : ℕ) (xv dv : ℕ → ℕ) : ℕ :=
  (a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β % 2 ^ (lay.ty β).oS * 2 ^ (lay.ty β).ap +
    a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS / (2 ^ lay.RL * 17 ^ lay.SP) /
      2 ^ lay.off (·.ap) β % 2 ^ (lay.ty β).ap) * 17 ^ (lay.ty β).nJ +
  ∑ cc ∈ range (lay.ty β).nJ, sr2lakptKbJ xv dv
    (a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS / 2 ^ lay.RL % 17 ^ lay.SP) lay.dX
    (lay.off (·.nJ) β + cc) * 17 ^ cc


end Val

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
# W16(a) affine kind RAM, point data: the shifted omitted word `w'` (`ModSr2LayAffineKindRamFrPtsWs`)

Prefix `sr2lakptWs`. Per point `r = v·nP + a` and omitted site `s < mO`:

    WSN[r·mO + s] = SH[((Σ_{l < dX} NFO[s·dX + l] · CXP[r·dX + l]) % 17) · 2^17 + VSN[r·mO + s]]

(`SH` the rotation table, `RotE`). With `NFO = Mat (−PFO)`, `CXP = CX (U r)`, `VSN = W (V r)` this
is `W (w' s)`, `w' = O (−CX U) 0 V` (`sr2lakptWs_word`). Pointers: `SH = CTX[6]`, `NFO = CTX[14]`,
`CXP = CTX[kC]`, `VSN = CTX[kV]`, `dX = CTX[kD]`, `nP = CTX[18]`; `mO = nc`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-! ## 1. The math -/

section Math

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- The shift at site `s` as a number. -/
theorem sr2lakptWs_shift (x : Fin lay.dX → ZMod 17) (s : Fin lay.mO) :
    (sr2lagPFO φ (-x) s + sr2lagPO φ 0 s).val =
      (∑ l ∈ range lay.dX, sr2lakptMat (sr2lakptNFO φ) s.val l * (if h : l < lay.dX then
        (x ⟨l, h⟩).val else 0)) % 17 := by
  rw [map_zero, Pi.zero_apply, add_zero, sr2lakpt_NFO_act]
  have e : (∑ i : Fin lay.dX, sr2lakptNFO φ s i * x i) =
      ((∑ l ∈ range lay.dX, sr2lakptMat (sr2lakptNFO φ) s.val l * (if h : l < lay.dX then
        (x ⟨l, h⟩).val else 0) : ℕ) : ZMod 17) := by
    rw [← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [sr2lakptMat, dif_pos (And.intro s.isLt i.isLt), dif_pos i.isLt, Nat.cast_mul,
      ZMod.natCast_val, ZMod.cast_id', id]
  rw [e, ZMod.val_natCast]

/-- **The site number of `w'`.** -/
theorem sr2lakptWs_word (x : Fin lay.dX → ZMod 17) (w : SrSites17 lay.mO) (s : Fin lay.mO) :
    sr2lakptW (((sr2lagAct φ).O (-x) 0 w) s) =
      sr2lakptRotE ((∑ l ∈ range lay.dX, sr2lakptMat (sr2lakptNFO φ) s.val l *
        (if h : l < lay.dX then (x ⟨l, h⟩).val else 0)) % 17 * 2 ^ 17 + sr2lakptW (w s)) := by
  rw [← sr2lakptWs_shift, sr2lakpt_rot_shift]
  rfl

end Math

/-! ## 2. The expression -/

/-- The expression (env `[nc, OUT, PB, CTX, s]`): `5` row, `6` dX, `7` NFO, `8` CXP, `9` dot,
`10` shift, `11` the `V` site number. -/
def sr2lakptWsE (kC kV kD : ℕ) : Sr2lnkrexE :=
  lett (add (mul (ld (v 3)) (ld (add (v 3) (c 18)))) (ld (add (v 3) (c 1)))) <|
  lett (ld (add (v 3) (c kD))) <|
  lett (ld (add (v 3) (c 14))) <|
  lett (ld (add (v 3) (c kC))) <|
  lett (red .sum (v 6) (c 0) (mul (ld (add (v 7) (add (mul (v 4) (v 6)) (v 9))))
    (ld (add (v 8) (add (mul (v 5) (v 6)) (v 9)))))) <|
  lett (sr2lnkrexmLmd 10 (v 9) (c 17)) <|
  lett (ld (add (ld (add (v 3) (c kV))) (add (mul (v 5) (v 0)) (v 4)))) <|
  ld (add (ld (add (v 3) (c 6))) (add (mul (v 10) (c 131072)) (v 11)))

theorem sr2lakptWs_dep (kC kV kD : ℕ) : 5 + sr2lnkrexDep (sr2lakptWsE kC kV kD) ≤ 60 := by
  simp only [sr2lakptWsE, sr2lnkrexmLmd, sr2lnkrexmLdiv, sr2lnkrexDep]
  decide  -- closed after unfolding: `.c _` has depth 1 (CONSOL)

/-- Time of the expression. -/
def sr2lakptWsT (dX : ℕ) : ℕ := 1500 + dX * 400 + sr2lnkrexmLdT (256 * dX) 17

section Val

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem sr2lakptWs_val {kC kV kD nc OUT CTX s l₁ l₂ n2 dX SH NFO CXP VSN : ℕ}
    {nf : ℕ → ℕ} {cx : ℕ → ℕ} {vs : ℕ}
    (hC0 : ν CTX = (l₁ : ℤ)) (hC1 : ν (CTX + 1) = (l₂ : ℤ)) (hC18 : ν (CTX + 18) = (n2 : ℤ))
    (hCD : ν (CTX + kD) = (dX : ℤ)) (hC14 : ν (CTX + 14) = (NFO : ℤ))
    (hCC : ν (CTX + kC) = (CXP : ℤ)) (hCV : ν (CTX + kV) = (VSN : ℤ))
    (hC6 : ν (CTX + 6) = (SH : ℤ))
    (hnf : ∀ l < dX, ν (NFO + (s * dX + l)) = (nf l : ℤ)) (hnfl : ∀ l < dX, nf l < 17)
    (hcx : ∀ l < dX, ν (CXP + ((l₁ * n2 + l₂) * dX + l)) = (cx l : ℤ)) (hcxl : ∀ l < dX, cx l < 17)
    (hvs : ν (VSN + ((l₁ * n2 + l₂) * nc + s)) = (vs : ℤ)) (hvsl : vs < 2 ^ 17)
    (hsh : ∀ i < 17 * 2 ^ 17, ν (SH + i) = (sr2lakptRotE i : ℤ))
    (hs : s < nc)
    (hCB : CTX + 40 ≤ PB) (hkC : kC < 40) (hkV : kV < 40) (hkD : kD < 40)
    (hNB : NFO + nc * dX ≤ PB) (hXB : CXP + (l₁ * n2 + l₂) * dX + dX ≤ PB)
    (hVB : VSN + (l₁ * n2 + l₂) * nc + nc ≤ PB) (hSB : SH + 17 * 2 ^ 17 ≤ PB)
    (hPS : PB ≤ S) (hl1 : l₁ ≤ S) (hn2 : n2 ≤ S) (hl : l₁ * n2 + l₂ ≤ S) (hdX : dX ≤ S)
    (hW : ((S + 4096 * dX + 2 ^ 22 + 1000 : ℕ) : ℤ) ≤ W) (hn : nc ≤ S) (hO : OUT ≤ S) :
    Sr2lnkrexG W S PB D ν (sr2lakptWsE kC kV kD) [nc, OUT, PB, CTX, s]
      (sr2lakptRotE ((∑ l ∈ range dX, nf l * cx l) % 17 * 2 ^ 17 + vs)) (sr2lakptWsT dX) := by
  have hWn : ∀ x : ℕ, x ≤ S + 4096 * dX + 2 ^ 22 + 1000 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hsd : s * dX + dX ≤ nc * dX := sr2lvkdsl_mul dX hs
  have hrv : (l₁ * n2 + l₂) * nc + s < (l₁ * n2 + l₂) * nc + nc := by omega
  have e0 : [nc, OUT, PB, CTX, s].getD 3 0 = CTX := rfl
  -- the row
  have G1 := Sr2lnkrexG.ldv (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [nc, OUT, PB, CTX, s]) (k := 3) (by simp) e0 (hWn _ (by omega))) (by omega)
    (Or.inl (by omega)) hC0 (hWn _ (by omega))
  have G2 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := [nc, OUT, PB, CTX, s]) (k := 3) (by simp) e0 (hWn _ (by omega)))
    (Sr2lnkrexG.c (hWn 18 (by omega))) (hWn _ (by omega))) (by omega) (Or.inl (by omega)) hC18
    (hWn n2 (by omega))
  have G3 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := [nc, OUT, PB, CTX, s]) (k := 3) (by simp) e0 (hWn _ (by omega)))
    (Sr2lnkrexG.c (hWn 1 (by omega))) (hWn _ (by omega))) (by omega) (Or.inl (by omega)) hC1
    (hWn _ (by omega))
  have Grow := Sr2lnkrexG.add (Sr2lnkrexG.mul G1 G2 (hWn _ (by omega))) G3 (hWn _ (by omega))
  -- pointers
  have GD := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := [nc, OUT, PB, CTX, s] ++ [l₁ * n2 + l₂]) (k := 3) (y := CTX) (by simp) rfl
    (hWn _ (by omega))) (Sr2lnkrexG.c (hWn kD (by omega))) (hWn _ (by omega))) (by omega)
    (Or.inl (by omega)) hCD (hWn _ (by omega))
  have GN := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := [nc, OUT, PB, CTX, s] ++ [l₁ * n2 + l₂] ++ [dX]) (k := 3) (y := CTX)
    (by simp) rfl (hWn _ (by omega))) (Sr2lnkrexG.c (hWn 14 (by omega))) (hWn _ (by omega)))
    (by omega) (Or.inl (by omega)) hC14 (hWn _ (by omega))
  have GC := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := [nc, OUT, PB, CTX, s] ++ [l₁ * n2 + l₂] ++ [dX] ++ [NFO]) (k := 3) (y := CTX)
    (by simp) rfl (hWn _ (by omega))) (Sr2lnkrexG.c (hWn kC (by omega))) (hWn _ (by omega)))
    (by omega) (Or.inl (by omega)) hCC (hWn _ (by omega))
  -- the dot product
  have hdot : ∑ l ∈ range dX, nf l * cx l ≤ 256 * dX := by
    calc _ ≤ ∑ _l ∈ range dX, 256 := sum_le_sum fun l hl => by
          have h1 := hnfl l (mem_range.1 hl); have h2 := hcxl l (mem_range.1 hl)
          have : nf l * cx l ≤ 16 * 16 := Nat.mul_le_mul (by omega) (by omega)
          omega
      _ = 256 * dX := by rw [sum_const, card_range, smul_eq_mul, mul_comm]
  have Gb : ∀ l < dX, Sr2lnkrexG W S PB D ν
      (mul (ld (add (v 7) (add (mul (v 4) (v 6)) (v 9))))
        (ld (add (v 8) (add (mul (v 5) (v 6)) (v 9)))))
      ([nc, OUT, PB, CTX, s] ++ [l₁ * n2 + l₂] ++ [dX] ++ [NFO] ++ [CXP] ++ [l])
      (nf l * cx l) 300 := by
    intro l hl
    have h1 := hnfl l hl; have h2 := hcxl l hl
    have Ga := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB)
      (D := D) (ν := ν) (env := [nc, OUT, PB, CTX, s] ++ [l₁ * n2 + l₂] ++ [dX] ++ [NFO] ++ [CXP] ++
        [l]) (k := 7) (y := NFO) (by simp) rfl (hWn _ (by omega)))
      (Sr2lnkrexG.add (Sr2lnkrexG.mul (Sr2lnkrexG.vat (k := 4) (y := s) (by simp) rfl
        (hWn _ (by omega))) (Sr2lnkrexG.vat (k := 6) (y := dX) (by simp) rfl (hWn _ (by omega)))
        (hWn _ (by omega))) (Sr2lnkrexG.vat (k := 9) (y := l) (by simp) rfl (hWn _ (by omega)))
        (hWn _ (by omega))) (hWn _ (by omega)))
      (by omega) (Or.inl (by omega)) (hnf l hl) (hWn _ (by omega))
    have hxl : (l₁ * n2 + l₂) * dX + l < (l₁ * n2 + l₂) * dX + dX := by omega
    have Gc := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB)
      (D := D) (ν := ν) (env := [nc, OUT, PB, CTX, s] ++ [l₁ * n2 + l₂] ++ [dX] ++ [NFO] ++ [CXP] ++
        [l]) (k := 8) (y := CXP) (by simp) rfl (hWn _ (by omega)))
      (Sr2lnkrexG.add (Sr2lnkrexG.mul (Sr2lnkrexG.vat (k := 5) (y := l₁ * n2 + l₂) (by simp) rfl
        (hWn _ (by omega))) (Sr2lnkrexG.vat (k := 6) (y := dX) (by simp) rfl (hWn _ (by omega)))
        (hWn _ (by omega))) (Sr2lnkrexG.vat (k := 9) (y := l) (by simp) rfl (hWn _ (by omega)))
        (hWn _ (by omega))) (hWn _ (by omega)))
      (by omega) (Or.inl (by omega)) (hcx l hl) (hWn _ (by omega))
    have : nf l * cx l ≤ 16 * 16 := Nat.mul_le_mul (by omega) (by omega)
    exact (Sr2lnkrexG.mul Ga Gc (hWn _ (by omega))).mono (by omega)
  have Gdot := Sr2lnkrexG.sum (fun l => nf l * cx l) (Sr2lnkrexG.vat (W := W) (S := S)
    (PB := PB) (D := D) (ν := ν) (env := [nc, OUT, PB, CTX, s] ++ [l₁ * n2 + l₂] ++ [dX] ++ [NFO] ++
      [CXP]) (k := 6) (y := dX) (by simp) rfl (hWn _ (by omega)))
    (by have := hWn (dX + 1) (by omega); push_cast at this; exact this) Gb
    (hWn _ (by omega))
  -- the shift
  set dt := ∑ l ∈ range dX, nf l * cx l with hdt
  have Gsh := Sr2lnkrexG.lmd (ℓ := 10) (env := [nc, OUT, PB, CTX, s] ++ [l₁ * n2 + l₂] ++ [dX] ++
      [NFO] ++ [CXP] ++ [dt]) (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (by simp)
    (Sr2lnkrexG.vat (k := 9) (y := dt) (by simp) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.c (hWn 17 (by omega))) (by norm_num) (hWn _ (by omega))
  have hsh17 : dt % 17 < 17 := Nat.mod_lt _ (by norm_num)
  -- the V site number
  have GVp := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := [nc, OUT, PB, CTX, s] ++ [l₁ * n2 + l₂] ++ [dX] ++ [NFO] ++ [CXP] ++ [dt] ++
      [dt % 17]) (k := 3) (y := CTX) (by simp) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.c (hWn kV (by omega))) (hWn _ (by omega))) (by omega) (Or.inl (by omega)) hCV
    (hWn _ (by omega))
  have GV := Sr2lnkrexG.ldv (Sr2lnkrexG.add GVp (Sr2lnkrexG.add (Sr2lnkrexG.mul
    (Sr2lnkrexG.vat (k := 5) (y := l₁ * n2 + l₂) (by simp) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 0) (y := nc) (by simp) rfl (hWn _ (by omega))) (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 4) (y := s) (by simp) rfl (hWn _ (by omega))) (hWn _ (by omega)))
    (hWn _ (by omega))) (by omega) (Or.inl (by omega)) hvs (hWn _ (by omega))
  -- the rotation
  have hidx : dt % 17 * 131072 + vs < 17 * 2 ^ 17 := by omega
  have GSp := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := [nc, OUT, PB, CTX, s] ++ [l₁ * n2 + l₂] ++ [dX] ++ [NFO] ++ [CXP] ++ [dt] ++
      [dt % 17] ++ [vs]) (k := 3) (y := CTX) (by simp) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.c (hWn 6 (by omega))) (hWn _ (by omega))) (by omega) (Or.inl (by omega)) hC6
    (hWn _ (by omega))
  have hrot := sr2lakpt_rotE_lt (dt % 17 * 131072 + vs)
  have GR := Sr2lnkrexG.ldv (Sr2lnkrexG.add GSp (Sr2lnkrexG.add (Sr2lnkrexG.mul
    (Sr2lnkrexG.vat (k := 10) (y := dt % 17) (by simp) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.c (hWn 131072 (by omega))) (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 11) (y := vs) (by simp) rfl (hWn _ (by omega))) (hWn _ (by omega)))
    (hWn _ (by omega))) (by omega) (Or.inl (by omega)) (hsh _ hidx) (hWn _ (by omega))
  have G := Sr2lnkrexG.lett Grow (Sr2lnkrexG.lett GD (Sr2lnkrexG.lett GN (Sr2lnkrexG.lett GC
    (Sr2lnkrexG.lett Gdot (Sr2lnkrexG.lett Gsh (Sr2lnkrexG.lett GV GR))))))
  rw [show (2 : ℕ) ^ 17 = 131072 by norm_num]
  refine G.mono ?_
  have hL := sr2lnkrexm_ldT_mono (x := dt) (y := 17) (X := 256 * dX) (Y := 17) hdot le_rfl
  unfold sr2lakptWsT
  have : dX * (300 + 50) ≤ dX * 400 := Nat.mul_le_mul_left _ (by omega)
  omega

/-- **The `w'` fill.** -/
theorem sr2lakptWs_fill {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d : ℕ} {kC kV kD : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptWsE kC kV kD)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {n1 n2 nc TAB PB CTX dX SH NFO CXP VSN : ℕ}
    {nf cx vs : ℕ → ℕ → ℕ}
    (hkC : 2 ≤ kC) (hkC' : kC < 40) (hkV : 2 ≤ kV) (hkV' : kV < 40) (hkD : 2 ≤ kD) (hkD' : kD < 40)
    (hC18 : μ (CTX + 18) = (n2 : ℤ)) (hCD : μ (CTX + kD) = (dX : ℤ))
    (hC14 : μ (CTX + 14) = (NFO : ℤ)) (hCC : μ (CTX + kC) = (CXP : ℤ))
    (hCV : μ (CTX + kV) = (VSN : ℤ)) (hC6 : μ (CTX + 6) = (SH : ℤ))
    (hnf : ∀ s < nc, ∀ l < dX, μ (NFO + (s * dX + l)) = (nf s l : ℤ))
    (hnfl : ∀ s < nc, ∀ l < dX, nf s l < 17)
    (hcx : ∀ r < n1 * n2, ∀ l < dX, μ (CXP + (r * dX + l)) = (cx r l : ℤ))
    (hcxl : ∀ r < n1 * n2, ∀ l < dX, cx r l < 17)
    (hvs : ∀ r < n1 * n2, ∀ s < nc, μ (VSN + (r * nc + s)) = (vs r s : ℤ))
    (hvsl : ∀ r < n1 * n2, ∀ s < nc, vs r s < 2 ^ 17)
    (hsh : ∀ i < 17 * 2 ^ 17, μ (SH + i) = (sr2lakptRotE i : ℤ))
    (hout : ∀ a, (CTX + 2 ≤ a ∧ a < CTX + 40) ∨ (NFO ≤ a ∧ a < NFO + nc * dX) ∨
      (CXP ≤ a ∧ a < CXP + n1 * n2 * dX) ∨ (VSN ≤ a ∧ a < VSN + n1 * n2 * nc) ∨
      (SH ≤ a ∧ a < SH + 17 * 2 ^ 17) → Sr2lakptPfOut CTX TAB (n1 * n2 * nc) PB a)
    (hNB : NFO + nc * dX ≤ PB) (hXB : CXP + n1 * n2 * dX ≤ PB) (hVB : VSN + n1 * n2 * nc ≤ PB)
    (hSB : SH + 17 * 2 ^ 17 ≤ PB)
    (hCT : CTX + 2 ≤ TAB ∨ TAB + n1 * n2 * nc ≤ CTX) (hCS2 : CTX + 40 ≤ PB)
    (hTP : TAB + n1 * n2 * nc ≤ PB) (hsp : PB + 60 ≤ lim.space) (hnn : n1 * n2 ≤ lim.space)
    (hdXS : dX ≤ lim.space) (hW : ((lim.space + 4096 * dX + 2 ^ 22 + 1000 : ℕ) : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P p d [(n1 : ℤ), (n2 : ℤ), (nc : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T n1 n2 nc (sr2lakptWsT dX)) fun res μ' => res = 0 ∧
      (∀ l₁ < n1, ∀ l₂ < n2, ∀ s < nc, μ' (TAB + (l₁ * n2 + l₂) * nc + s) =
        (sr2lakptRotE ((∑ l ∈ range dX, nf s l * cx (l₁ * n2 + l₂) l) % 17 * 2 ^ 17 +
          vs (l₁ * n2 + l₂) s) : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX TAB (n1 * n2 * nc) PB a → μ' a = μ a := by
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show lim.space ≤ lim.space + 4096 * dX + 2 ^ 22 + 1000 by omega)) hW
  refine sr2lakptPf_meets (μ := μ) (D := 60) hp hX hE hdiv hpow hlog hCT (by omega) hTP
    (sr2lakptWs_dep kC kV kD) hsp hnn hsw hd fun l₁ hl₁ l₂ hl₂ s hs ν hag hν0 hν1 => ?_
  have hr : l₁ * n2 + l₂ < n1 * n2 := by have := sr2lvkdsl_mul n2 hl₁; omega
  have hrd : (l₁ * n2 + l₂) * dX + dX ≤ n1 * n2 * dX := sr2lvkdsl_mul dX hr
  have hrn : (l₁ * n2 + l₂) * nc + nc ≤ n1 * n2 * nc := sr2lvkdsl_mul nc hr
  have hsd : s * dX + dX ≤ nc * dX := sr2lvkdsl_mul dX hs
  have hn2 : n2 ≤ n1 * n2 := Nat.le_mul_of_pos_left _ (by omega)
  have hn1 : n1 ≤ n1 * n2 := Nat.le_mul_of_pos_right _ (by omega)
  have hnc : nc ≤ n1 * n2 * nc := Nat.le_mul_of_pos_left _ (by omega)
  have hl1 : l₁ ≤ n1 * n2 := by omega
  exact sr2lakptWs_val (S := lim.space) (PB := PB) (ν := ν) (nf := nf s)
    (cx := cx (l₁ * n2 + l₂)) (vs := vs (l₁ * n2 + l₂) s) hν0 hν1
    (by rw [hag (CTX + 18) (hout _ (Or.inl ⟨by omega, by omega⟩)), hC18])
    (by rw [hag (CTX + kD) (hout _ (Or.inl ⟨by omega, by omega⟩)), hCD])
    (by rw [hag (CTX + 14) (hout _ (Or.inl ⟨by omega, by omega⟩)), hC14])
    (by rw [hag (CTX + kC) (hout _ (Or.inl ⟨by omega, by omega⟩)), hCC])
    (by rw [hag (CTX + kV) (hout _ (Or.inl ⟨by omega, by omega⟩)), hCV])
    (by rw [hag (CTX + 6) (hout _ (Or.inl ⟨by omega, by omega⟩)), hC6])
    (fun l hl => by
      rw [hag (NFO + (s * dX + l)) (hout _ (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
      exact hnf s hs l hl)
    (hnfl s hs)
    (fun l hl => by
      rw [hag (CXP + ((l₁ * n2 + l₂) * dX + l))
        (hout _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))]
      exact hcx _ hr l hl)
    (hcxl _ hr)
    (by
      rw [hag (VSN + ((l₁ * n2 + l₂) * nc + s))
        (hout _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))]
      exact hvs _ hr s hs)
    (hvsl _ hr s hs)
    (fun i hi => by
      rw [hag (SH + i) (hout _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))]
      exact hsh i hi)
    hs hCS2 (by omega) (by omega) (by omega) hNB (by omega) (by omega) hSB
    (by omega) (by omega) (by omega) (by omega) hdXS hW (by omega) (by omega)

end Val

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
# W16(a) affine kind RAM, point data: oriented slot words (`ModSr2LayAffineKindRamFrPtsUw`)

Prefix `sr2lakptUw`. Shared by the `U` and `V` site numbers (`…FrPtsU`, `…FrPtsV*`).

* Math: `sr2lakptUw_word`: the site number of `Aff(d) · Phys r sb tb so tO` is
  `Σ_{j<17} bit_j · 2^j`, `bit_j` = the physical bit at `i = INV[d % 16]·(j + 17 − d/16 % 17) % 17`
  (`sr2lakptUwIv d j`), i.e. a source bit `sb (so + SRank r i)` if `r.testBit i`, else a target bit.
  `sr2lakptUw_bit`: `[(x / 2^E).testBit k] = x / 2^(E+k) % 2`.
* Tables: `sr2lakptT4` (flat 4-index table), the slot tables `sr2lakptUwMT`/`sr2lakptUwOT`
  (mask bit and bit offset at type `j`, permutation digit `x`, site `q`, position `i`).
* The expression `sr2lakptUwE` and its rule `sr2lakptUw_val`: the sum over `j < 17` with
  `bit_j = a / 2^(EA + OFF) % 2` (mask) or `v / 2^(EV + OFF) % 2`, `OFF`, mask from the tables at
  `B0 + iv j`. Bits use a `log2` guard (`sr2lakptUwBit`), so no power above the bit's number is formed.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-! ## 1. The math -/

/-- Inverses of the units `t + 1` mod 17, `t < 16`. -/
def sr2lakptUwInvT : List ℕ :=
  (List.range 16).map fun t => ((((sr2lagAff t).1⁻¹ : (ZMod 17)ˣ) : ZMod 17)).val

theorem sr2lakptUw_invT_len : sr2lakptUwInvT.length = 16 := by
  rw [sr2lakptUwInvT, List.length_map, List.length_range]

theorem sr2lakptUw_unit (d : ℕ) : (sr2lagAff (d % 16)).1 = (sr2lagAff d).1 := by
  apply Units.ext
  simp only [sr2lagAff, ZMod.coe_unitOfCoprime, Nat.mod_mod]

theorem sr2lakptUw_inv_get (d : ℕ) :
    sr2lakptUwInvT.getD (d % 16) 0 = ((((sr2lagAff d).1⁻¹ : (ZMod 17)ˣ) : ZMod 17)).val := by
  unfold sr2lakptUwInvT
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getElem?_range (show d % 16 < 16 by omega)]
  change ((((sr2lagAff (d % 16)).1⁻¹ : (ZMod 17)ˣ) : ZMod 17)).val = _
  rw [sr2lakptUw_unit]

theorem sr2lakptUw_inv_lt (t : ℕ) : sr2lakptUwInvT.getD t 0 < 17 := by
  by_cases ht : t < 16
  · rw [← Nat.mod_eq_of_lt ht, sr2lakptUw_inv_get]; exact ZMod.val_lt _
  · rw [List.getD_eq_default _ _ (by rw [sr2lakptUw_invT_len]; omega)]; omega

/-- The pulled-back position of output position `j` under the orientation digit `d`. -/
def sr2lakptUwIv (d j : ℕ) : ℕ := sr2lakptUwInvT.getD (d % 16) 0 * (j + 17 - d / 16 % 17) % 17

theorem sr2lakptUw_iv (d : ℕ) (j : ZMod 17) :
    ((((sr2lagAff d).1⁻¹ : (ZMod 17)ˣ) : ZMod 17) * (j - (sr2lagAff d).2)).val =
      sr2lakptUwIv d j.val := by
  unfold sr2lakptUwIv
  rw [sr2lakptUw_inv_get, ← ZMod.val_natCast (n := 17)]
  congr 1
  have hb : d / 16 % 17 ≤ j.val + 17 := by omega
  have h2 : (sr2lagAff d).2 = ((d / 16 % 17 : ℕ) : ZMod 17) := rfl
  rw [h2, Nat.cast_mul, Nat.cast_sub hb, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    ZMod.natCast_self, add_zero]

/-- A Boolean as `0/1`. -/
def sr2lakptB (b : Bool) : ℕ := if b then 1 else 0

/-- **The site number of an oriented physical word.** -/
theorem sr2lakptUw_word (d r : ℕ) (sb tb : ℕ → Bool) (so tO : ℕ) :
    sr2lakptW (srAff17ActWord (sr2lagAff d) (sr2lagPhys r sb tb so tO)) =
      ∑ j ∈ range 17, (if r.testBit (sr2lakptUwIv d j)
        then sr2lakptB (sb (so + sr2lagSRank r (sr2lakptUwIv d j)))
        else sr2lakptB (tb (tO + (sr2lakptUwIv d j - sr2lagSRank r (sr2lakptUwIv d j))))) * 2 ^ j := by
  have key : ∀ z : ZMod 17, (if srAff17ActWord (sr2lagAff d) (sr2lagPhys r sb tb so tO) z then 1 else 0) =
      (if r.testBit (sr2lakptUwIv d z.val)
        then sr2lakptB (sb (so + sr2lagSRank r (sr2lakptUwIv d z.val)))
        else sr2lakptB (tb (tO + (sr2lakptUwIv d z.val - sr2lagSRank r (sr2lakptUwIv d z.val))))) := by
    intro z
    have hp : ∀ y : ZMod 17, sr2lagPhys r sb tb so tO y = (if r.testBit y.val then
        sb (so + sr2lagSRank r y.val) else tb (tO + (y.val - sr2lagSRank r y.val))) := fun y => rfl
    have h1 : srAff17ActWord (sr2lagAff d) (sr2lagPhys r sb tb so tO) z =
        (if r.testBit (sr2lakptUwIv d z.val) then sb (so + sr2lagSRank r (sr2lakptUwIv d z.val))
          else tb (tO + (sr2lakptUwIv d z.val - sr2lagSRank r (sr2lakptUwIv d z.val)))) := by
      show sr2lagPhys r sb tb so tO _ = _
      rw [hp, sr2lakptUw_iv]
    rw [h1]
    unfold sr2lakptB
    split_ifs <;> rfl
  rw [sr2lakptW_eq, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun j _ => congrArg (· * 2 ^ (j : ℕ)) (key j)

theorem sr2lakptUw_bit (x E k : ℕ) : sr2lakptB ((x / 2 ^ E).testBit k) = x / 2 ^ (E + k) % 2 := by
  unfold sr2lakptB
  rw [Nat.testBit_div_two_pow, Nat.testBit_eq_decide_div_mod_eq, add_comm k E]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ (E + k)) with h | h <;> simp [h]

/-! ## 2. Tables -/

/-- A flat 4-index table, entry `f a b c d` at `((a·B + b)·C + c)·D + d`. -/
def sr2lakptT4 (A B C D : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) : List ℕ :=
  (List.range (A * (B * (C * D)))).map fun i =>
    f (i / (B * (C * D))) (i / (C * D) % B) (i / D % C) (i % D)

theorem sr2lakpt_t4_len (A B C D : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) :
    (sr2lakptT4 A B C D f).length = A * (B * (C * D)) := by simp [sr2lakptT4]

theorem sr2lakpt_t4_idx {A B C D a b c d : ℕ} (ha : a < A) (hb : b < B) (hc : c < C) (hd : d < D) :
    ((a * B + b) * C + c) * D + d < A * (B * (C * D)) := by
  have h1 : ((a * B + b) * C + c) * D + d < ((a * B + b) * C + c + 1) * D := by nlinarith
  have h2 : ((a * B + b) * C + c + 1) * D ≤ ((a * B + b) * C + C) * D :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : ((a * B + b) * C + C) * D ≤ ((a * B + B) * C) * D := by
    have : (a * B + b) * C + C ≤ (a * B + B) * C := by nlinarith
    exact Nat.mul_le_mul_right _ this
  have h4 : ((a * B + B) * C) * D ≤ A * (B * (C * D)) := by
    have : (a * B + B) ≤ A * B := by nlinarith
    calc ((a * B + B) * C) * D ≤ ((A * B) * C) * D :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
      _ = A * (B * (C * D)) := by ring
  omega

theorem sr2lakpt_t4_get {A B C D a b c d : ℕ} (f : ℕ → ℕ → ℕ → ℕ → ℕ) (ha : a < A) (hb : b < B)
    (hc : c < C) (hd : d < D) :
    (sr2lakptT4 A B C D f).getD (((a * B + b) * C + c) * D + d) 0 = f a b c d := by
  have hlt := sr2lakpt_t4_idx ha hb hc hd
  unfold sr2lakptT4
  rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
  simp only [List.getElem_map, List.getElem_range]
  have hD : 0 < D := by omega
  have hC : 0 < C := by omega
  have hB : 0 < B := by omega
  have e1 : (((a * B + b) * C + c) * D + d) / D = (a * B + b) * C + c := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hd, zero_add]
  have e2 : (((a * B + b) * C + c) * D + d) / (C * D) = a * B + b := by
    rw [mul_comm C D, ← Nat.div_div_eq_div_mul, e1, Nat.add_comm, Nat.add_mul_div_right _ _ hC,
      Nat.div_eq_of_lt hc, zero_add]
  have e3 : (((a * B + b) * C + c) * D + d) / (B * (C * D)) = a := by
    rw [mul_comm B, ← Nat.div_div_eq_div_mul, e2, Nat.add_comm, Nat.add_mul_div_right _ _ hB,
      Nat.div_eq_of_lt hb, zero_add]
  rw [e1, e2, e3, Nat.add_comm (((a * B + b) * C + c) * D), Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hd, Nat.add_comm (a * B), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb,
    Nat.add_comm _ c, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

theorem sr2lakpt_le_lsum {l : List ℕ} {y : ℕ} (hy : y ∈ l) : y ≤ l.sum :=
  List.le_sum_of_mem hy

section SlotTabs

variable (lay : Sr2lakLay) (nn : Sr2lakTy → ℕ) (ms : Sr2lakTy → List ℕ)

/-- Bounds of the permutation digit and the local site over all types. -/
def sr2lakptUwPD : ℕ := ∑ j ∈ range lay.nTy, Nat.factorial (nn (lay.tys j))
def sr2lakptUwPQ : ℕ := ∑ j ∈ range lay.nTy, nn (lay.tys j)

/-- The slot of site `q` at permutation digit `x` (type `j`). -/
def sr2lakptUwSl (j x q : ℕ) : ℕ := sr2lagPerm (nn (lay.tys j)) x q

/-- The mask table: `1` iff position `i` of slot `p` is a source position. -/
def sr2lakptUwMT : List ℕ :=
  sr2lakptT4 lay.nTy (sr2lakptUwPD lay nn) (sr2lakptUwPQ lay nn) 17 fun j x q i =>
    sr2lakptB (((ms (lay.tys j)).getD (sr2lakptUwSl lay nn j x q) 0).testBit i)

/-- The offset table: the bit offset of position `i` of slot `p` in the block's source or target
bits. -/
def sr2lakptUwOT : List ℕ :=
  sr2lakptT4 lay.nTy (sr2lakptUwPD lay nn) (sr2lakptUwPQ lay nn) 17 fun j x q i =>
    if ((ms (lay.tys j)).getD (sr2lakptUwSl lay nn j x q) 0).testBit i then
      sr2lagSlotS (ms (lay.tys j)) (sr2lakptUwSl lay nn j x q) +
        sr2lagSRank ((ms (lay.tys j)).getD (sr2lakptUwSl lay nn j x q) 0) i
    else sr2lagSlotT (ms (lay.tys j)) (sr2lakptUwSl lay nn j x q) +
      (i - sr2lagSRank ((ms (lay.tys j)).getD (sr2lakptUwSl lay nn j x q) 0) i)

/-- The factorial table. -/
def sr2lakptUwFT : List ℕ := sr2lakptTab lay fun τ => Nat.factorial (nn τ)

theorem sr2lakptUw_PD_ge {j : ℕ} (hj : j < lay.nTy) :
    Nat.factorial (nn (lay.tys j)) ≤ sr2lakptUwPD lay nn :=
  sr2lakpt_le_sumT lay (fun τ => Nat.factorial (nn τ)) hj

theorem sr2lakptUw_PQ_ge {j : ℕ} (hj : j < lay.nTy) : nn (lay.tys j) ≤ sr2lakptUwPQ lay nn :=
  sr2lakpt_le_sumT lay nn hj

end SlotTabs

/-! ## 3. Guarded shifts and bits -/

/-- `x / 2^k` with a `log2` guard (`x` at `ℓ`, `k` at `ℓ + 1`). -/
def sr2lakptUwDv (ℓ : ℕ) (x k : Sr2lnkrexE) : Sr2lnkrexE :=
  lett x (lett k (Sr2lnkrexE.lt (log2 (v ℓ)) (v (ℓ + 1)) (c 0)
    (sr2lnkrexmLdiv (ℓ + 2) (v ℓ) (pow2 (v (ℓ + 1))))))

/-- Bit `k` of `x`: `x / 2^k % 2`. -/
def sr2lakptUwBit (ℓ : ℕ) (x k : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lnkrexmLmd ℓ (sr2lakptUwDv ℓ x k) (c 2)

/-- Times (`B` bounds the shifted number). -/
def sr2lakptUwDT (B : ℕ) : ℕ := 200 + srLog2Steps B + 30 * Nat.log2 B + sr2lnkrexmLdT B B
def sr2lakptUwBT (B : ℕ) : ℕ := sr2lakptUwDT B + 160 + sr2lnkrexmLdT B 2

theorem sr2lakptUw_gd {env : List ℕ} {ℓ : ℕ} (hℓ : env.length = ℓ) (xs : List ℕ) (k : ℕ) :
    (env ++ xs).getD (ℓ + k) 0 = xs.getD k 0 := by subst hℓ; exact sr2lnkrexm_getD_app env xs k

theorem sr2lakptUw_gl {env : List ℕ} {ℓ : ℕ} (hℓ : env.length = ℓ) (xs : List ℕ) {k : ℕ}
    (hk : k < ℓ) : (env ++ xs).getD k 0 = env.getD k 0 :=
  sr2lnkrexm_getD_left xs (by omega)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

theorem uwDv {ℓ : ℕ} {x k : Sr2lnkrexE} {X K tx tk B : ℕ} (hℓ : env.length = ℓ)
    (hx : Sr2lnkrexG W S PB D ν x env X tx) (hk : Sr2lnkrexG W S PB D ν k (env ++ [X]) K tk)
    (hXB : X ≤ B) (hB1 : 1 ≤ B) (hW : ((64 * B + 64 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptUwDv ℓ x k) env (X / 2 ^ K) (tx + tk + sr2lakptUwDT B) := by
  have hWn : ∀ n : ℕ, n ≤ 64 * B + 64 → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast hn) hW
  have e1 : (env ++ [X]) ++ [K] = env ++ [X, K] := by simp
  have g0 : ((env ++ [X]) ++ [K]).getD ℓ 0 = X := by
    rw [e1, ← Nat.add_zero ℓ, sr2lakptUw_gd hℓ]; rfl
  have g1 : ((env ++ [X]) ++ [K]).getD (ℓ + 1) 0 = K := by
    rw [e1, sr2lakptUw_gd hℓ]; rfl
  have hlen : ((env ++ [X]) ++ [K]).length = ℓ + 2 := by simp [hℓ]
  have vX := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := ℓ) (y := X) (by omega) g0
    (hWn X (by omega))
  have hlog := Sr2lnkrexG.log2 vX (by have := hWn (2 * X + 2) (by omega); push_cast at this; omega)
  have hl1 : Nat.log2 X ≤ B := le_trans (Nat.log2_le_self X) hXB
  have hq : ¬ Nat.log2 X < K → Sr2lnkrexG W S PB D ν (sr2lnkrexmLdiv (ℓ + 2) (.v ℓ) (.pow2 (.v (ℓ + 1))))
      ((env ++ [X]) ++ [K]) (X / 2 ^ K) (80 + 30 * Nat.log2 B + sr2lnkrexmLdT B B) := by
    intro hK
    have hK' : K ≤ Nat.log2 X := by omega
    have hP : 2 ^ K ≤ B := by
      rcases Nat.eq_zero_or_pos X with h0 | h0
      · rw [h0] at hK'; have : K = 0 := by simpa using hK'
        rw [this]; simpa using hB1
      · have := Nat.log2_self_le (show X ≠ 0 by omega)
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hK'
        omega
    have hKB : K ≤ B := le_trans hK' hl1
    have vK := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := ((env ++ [X]) ++ [K]) ++ [X]) (k := ℓ + 1) (by simp [hℓ])
      (by rw [sr2lnkrexm_getD_left _ (by omega), g1]) (hWn K (by omega))
    have hp2 := Sr2lnkrexG.pow2 vK (hWn _ (by omega))
    have hd := Sr2lnkrexG.ldiv (ℓ := ℓ + 2) hlen vX hp2 Nat.one_le_two_pow (hWn _ (by omega))
    refine hd.mono ?_
    have := sr2lnkrexm_ldT_mono (x := X) (y := 2 ^ K) (X := B) (Y := B) hXB (by omega)
    have : 30 * K ≤ 30 * Nat.log2 B := Nat.mul_le_mul_left _
      (le_trans hK' (sr2lnkrexm_log2_mono hXB))
    omega
  have vK := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := (env ++ [X]) ++ [K])
    (k := ℓ + 1) (by omega) g1 (hk.le)
  have hlt := Sr2lnkrexG.lt hlog vK (fun _ => Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := (env ++ [X]) ++ [K]) (n := 0) (hWn 0 (by omega))) hq
  have hval : (if Nat.log2 X < K then 0 else X / 2 ^ K) = X / 2 ^ K := by
    split_ifs with h
    · have := Nat.lt_log2_self (n := X)
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show Nat.log2 X + 1 ≤ K by omega)
      rw [Nat.div_eq_of_lt (by omega)]
    · rfl
  rw [hval] at hlt
  have G := Sr2lnkrexG.lett hx (Sr2lnkrexG.lett hk hlt)
  refine G.mono ?_
  have := sr2lnkrexm_log2_mono hXB
  unfold sr2lakptUwDT srLog2Steps
  omega

theorem uwBit {ℓ : ℕ} {x k : Sr2lnkrexE} {X K tx tk B : ℕ} (hℓ : env.length = ℓ)
    (hx : Sr2lnkrexG W S PB D ν x env X tx) (hk : Sr2lnkrexG W S PB D ν k (env ++ [X]) K tk)
    (hXB : X ≤ B) (hB1 : 1 ≤ B) (hW : ((64 * B + 64 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptUwBit ℓ x k) env (X / 2 ^ K % 2) (tx + tk + sr2lakptUwBT B) := by
  have hWn : ∀ n : ℕ, n ≤ 64 * B + 64 → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast hn) hW
  have hd := uwDv hℓ hx hk hXB hB1 hW
  have hq : X / 2 ^ K ≤ B := le_trans (Nat.div_le_self _ _) hXB
  generalize X / 2 ^ K = Q at hd hq ⊢
  have G := Sr2lnkrexG.lmd (ℓ := ℓ) (b := .c 2) (y := 2) hℓ hd (Sr2lnkrexG.c (hWn 2 (by omega)))
    (by norm_num) (hWn (16 * (Q + 2 + 2)) (by omega))
  refine G.mono ?_
  have := sr2lnkrexm_ldT_mono (x := Q) (y := 2) (X := B) (Y := 2) hq le_rfl
  unfold sr2lakptUwBT
  omega

end Sr2lnkrexG

/-! ## 4. The word expression -/

/-- Pulled-back position from the table inverse index `t` and the shift `b`. -/
def sr2lakptUwJ (t b j : ℕ) : ℕ := sr2lakptUwInvT.getD t 0 * (j + 17 - b) % 17

theorem sr2lakptUw_J (d j : ℕ) : sr2lakptUwJ (d % 16) (d / 16 % 17) j = sr2lakptUwIv d j := rfl

/-- The summand at output position `j`. -/
def sr2lakptUwS (lM lO : List ℕ) (A V EA EV B0 t b j : ℕ) : ℕ :=
  (if 0 < lM.getD (B0 + sr2lakptUwJ t b j) 0
    then A / 2 ^ (EA + lO.getD (B0 + sr2lakptUwJ t b j) 0) % 2
    else V / 2 ^ (EV + lO.getD (B0 + sr2lakptUwJ t b j) 0) % 2) * 2 ^ j

/-- **The oriented-word expression** (env of length `ℓ`; `ℓ` the inverse, `ℓ+1` the output position
`j`, `ℓ+2` the pulled-back position, `ℓ+3` the table index). -/
def sr2lakptUwBd (ℓ : ℕ) (lM lO : List ℕ) (ka kv kEA kEV kB0 kb : ℕ) : Sr2lnkrexE :=
  lett (sr2lnkrexmLmd (ℓ + 2) (mul (v ℓ) (sub (add (v (ℓ + 1)) (c 17)) (v kb))) (c 17)) <|
  lett (add (v kB0) (v (ℓ + 2))) <|
  mul (Sr2lnkrexE.lt (c 0) (tab lM (v (ℓ + 3)))
        (sr2lakptUwBit (ℓ + 4) (v ka) (add (v kEA) (tab lO (v (ℓ + 3)))))
        (sr2lakptUwBit (ℓ + 4) (v kv) (add (v kEV) (tab lO (v (ℓ + 3))))))
      (pow2 (v (ℓ + 1)))

def sr2lakptUwE (ℓ : ℕ) (lM lO : List ℕ) (ka kv kEA kEV kB0 kt kb : ℕ) : Sr2lnkrexE :=
  lett (tab sr2lakptUwInvT (v kt)) <|
  red .sum (c 17) (c 0) (sr2lakptUwBd ℓ lM lO ka kv kEA kEV kB0 kb)

/-- Time of the word expression. -/
def sr2lakptUwT (B LM LO : ℕ) : ℕ :=
  1000 + 17 * (3100 + sr2lnkrexmLdT 528 17 + 15 * (LM + LO) + sr2lakptUwBT B)

theorem sr2lakptUw_old {env xs : List ℕ} {ℓ k y : ℕ} (hℓ : env.length = ℓ) (hk : k < ℓ)
    (hy : env.getD k 0 = y) : (env ++ xs).getD k 0 = y := by
  rw [sr2lakptUw_gl hℓ xs hk, hy]

theorem sr2lakptUw_new0 {env : List ℕ} {ℓ : ℕ} (hℓ : env.length = ℓ) (xs : List ℕ) :
    (env ++ xs).getD ℓ 0 = xs.getD 0 0 := by
  have := sr2lakptUw_gd hℓ xs 0; simpa using this

theorem sr2lakptUw_sum_le (f : ℕ → ℕ) (hf : ∀ j < 17, f j ≤ 2 ^ j) :
    ∑ j ∈ range 17, f j ≤ 2 ^ 17 := by
  have h : ∑ j ∈ range 17, f j ≤ ∑ j ∈ range 17, 2 ^ j :=
    sum_le_sum fun j hj => hf j (mem_range.1 hj)
  have e : ∑ j ∈ range 17, (2 : ℕ) ^ j = 131071 := by decide
  omega

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem uwE {ℓ : ℕ} {lM lO : List ℕ} {ka kv kEA kEV kB0 kt kb A V EA EV B0 t b B : ℕ}
    (hℓ : env.length = ℓ) (hka : ka < ℓ) (hkv : kv < ℓ) (hkEA : kEA < ℓ) (hkEV : kEV < ℓ)
    (hkB0 : kB0 < ℓ) (hkt : kt < ℓ) (hkb : kb < ℓ)
    (ha : env.getD ka 0 = A) (hv : env.getD kv 0 = V) (hEA : env.getD kEA 0 = EA)
    (hEV : env.getD kEV 0 = EV) (hB0 : env.getD kB0 0 = B0) (ht : env.getD kt 0 = t)
    (hb : env.getD kb 0 = b)
    (hAB : A ≤ B) (hVB : V ≤ B) (hEAB : EA ≤ B) (hEVB : EV ≤ B) (hB0B : B0 ≤ B) (htB : t ≤ B)
    (hbB : b ≤ B) (hB1 : 1 ≤ B)
    (hW : ((64 * B + 2 ^ 18 + lM.sum + lO.sum + lM.length + lO.length + 1000 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptUwE ℓ lM lO ka kv kEA kEV kB0 kt kb) env
      (∑ j ∈ range 17, sr2lakptUwS lM lO A V EA EV B0 t b j)
      (sr2lakptUwT B lM.length lO.length) := by
  have hWn : ∀ n : ℕ, n ≤ 64 * B + 2 ^ 18 + lM.sum + lO.sum + lM.length + lO.length + 1000 →
      (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hW
  set ui := sr2lakptUwInvT.getD t 0 with hui
  have hui17 : ui < 17 := sr2lakptUw_inv_lt t
  have GI := Sr2lnkrexG.tab (l := sr2lakptUwInvT) (vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := env) (k := kt) (y := t) (by omega) ht (hWn t (by omega)))
    (fun y hy => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
      have := ZMod.val_lt ((((sr2lagAff i).1⁻¹ : (ZMod 17)ˣ) : ZMod 17))
      exact hWn _ (by omega))
    (by rw [sr2lakptUw_invT_len]; exact hWn 16 (by omega))
  rw [← hui, sr2lakptUw_invT_len] at GI
  have hl1 : (env ++ [ui]).length = ℓ + 1 := by simp [hℓ]
  have Gb : ∀ j < 17, Sr2lnkrexG W S PB D ν (sr2lakptUwBd ℓ lM lO ka kv kEA kEV kB0 kb)
      ((env ++ [ui]) ++ [j]) (sr2lakptUwS lM lO A V EA EV B0 t b j)
      (3000 + sr2lnkrexmLdT 528 17 + 15 * (lM.length + lO.length) + sr2lakptUwBT B) := by
    intro j hj
    unfold sr2lakptUwBd
    have hl2 : ((env ++ [ui]) ++ [j]).length = ℓ + 2 := by simp [hℓ]
    have g2 : ∀ k < ℓ, ∀ y, env.getD k 0 = y → ((env ++ [ui]) ++ [j]).getD k 0 = y :=
      fun k hk y hy => by rw [List.append_assoc]; exact sr2lakptUw_old hℓ hk hy
    have vU := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := (env ++ [ui]) ++ [j])
      (k := ℓ) (y := ui) (by omega) (by rw [List.append_assoc, sr2lakptUw_new0 hℓ]; rfl)
      (hWn ui (by omega))
    have vJ := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := (env ++ [ui]) ++ [j])
      (k := ℓ + 1) (y := j) (by omega) (by rw [List.append_assoc, sr2lakptUw_gd hℓ]; rfl)
      (hWn j (by omega))
    have vb := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := (env ++ [ui]) ++ [j])
      (k := kb) (y := b) (by omega) (g2 kb hkb b hb) (hWn b (by omega))
    have hmul : ui * (j + 17 - b) ≤ 528 := by
      have : ui * (j + 17 - b) ≤ 16 * 33 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have Gm := Sr2lnkrexG.mul vU (Sr2lnkrexG.sub (Sr2lnkrexG.add vJ
      (Sr2lnkrexG.c (hWn 17 (by omega))) (hWn (j + 17) (by omega))) vb) (hWn _ (by omega))
    have Giv := Sr2lnkrexG.lmd (ℓ := ℓ + 2) (b := .c 17) (y := 17) hl2 Gm
      (Sr2lnkrexG.c (hWn 17 (by omega))) (by norm_num)
      (hWn (16 * (ui * (j + 17 - b) + 17 + 2)) (by omega))
    have eJ : ui * (j + 17 - b) % 17 = sr2lakptUwJ t b j := rfl
    rw [eJ] at Giv
    set J := sr2lakptUwJ t b j with hJ
    have hJ17 : J < 17 := Nat.mod_lt _ (by norm_num)
    -- the table index
    have hl3 : (((env ++ [ui]) ++ [j]) ++ [J]).length = ℓ + 3 := by simp [hℓ]
    have vB0 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := ((env ++ [ui]) ++ [j]) ++ [J]) (k := kB0) (y := B0) (by omega)
      (by rw [List.append_assoc, List.append_assoc]; exact sr2lakptUw_old hℓ hkB0 hB0)
      (hWn B0 (by omega))
    have vJ' := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := ((env ++ [ui]) ++ [j]) ++ [J]) (k := ℓ + 2) (y := J) (by omega)
      (by rw [List.append_assoc, List.append_assoc, sr2lakptUw_gd hℓ]; rfl) (hWn J (by omega))
    have Gidx := Sr2lnkrexG.add vB0 vJ' (hWn (B0 + J) (by omega))
    -- the body at env4
    set e4 := (((env ++ [ui]) ++ [j]) ++ [J]) ++ [B0 + J] with he4
    have e4a : e4 = env ++ [ui, j, J, B0 + J] := by simp [he4]
    have hl4 : e4.length = ℓ + 4 := by simp [he4, hℓ]
    have g4 : ∀ k < ℓ, ∀ y, env.getD k 0 = y → e4.getD k 0 = y :=
      fun k hk y hy => by rw [e4a]; exact sr2lakptUw_old hℓ hk hy
    have vI := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e4) (k := ℓ + 3)
      (y := B0 + J) (by omega) (by rw [e4a, sr2lakptUw_gd hℓ]; rfl) (hWn _ (by omega))
    have hlM : ∀ y ∈ lM, (y : ℤ) ≤ W := fun y hy => hWn y (by have := sr2lakpt_le_lsum hy; omega)
    have hlO : ∀ y ∈ lO, (y : ℤ) ≤ W := fun y hy => hWn y (by have := sr2lakpt_le_lsum hy; omega)
    have GM := Sr2lnkrexG.tab vI hlM (hWn _ (by omega))
    have hOf : lO.getD (B0 + J) 0 ≤ lO.sum := by
      rcases Nat.lt_or_ge (B0 + J) lO.length with h | h
      · rw [List.getD_eq_getElem _ _ h]; exact sr2lakpt_le_lsum (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ h]; omega
    have bit : ∀ (kx X kE E : ℕ), kx < ℓ → env.getD kx 0 = X → X ≤ B → kE < ℓ →
        env.getD kE 0 = E → E ≤ B →
        Sr2lnkrexG W S PB D ν (sr2lakptUwBit (ℓ + 4) (.v kx) (.add (.v kE) (.tab lO (.v (ℓ + 3))))) e4
          (X / 2 ^ (E + lO.getD (B0 + J) 0) % 2) (15 + (50 + 15 * (lO.length + 1)) + sr2lakptUwBT B) := by
      intro kx X kE E hkx hX hXB hkE hE hEB
      have vX := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e4) (k := kx) (y := X)
        (by omega) (g4 kx hkx X hX) (hWn X (by omega))
      have vE := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e4 ++ [X]) (k := kE)
        (y := E) (by simp [hl4]; omega) (by rw [sr2lnkrexm_getD_left _ (by omega)]; exact g4 kE hkE E hE)
        (hWn E (by omega))
      have vI' := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e4 ++ [X])
        (k := ℓ + 3) (y := B0 + J) (by simp [hl4])
        (by rw [sr2lnkrexm_getD_left _ (by omega), e4a, sr2lakptUw_gd hℓ]; rfl) (hWn _ (by omega))
      have GO := Sr2lnkrexG.tab vI' hlO (hWn _ (by omega))
      have GK := Sr2lnkrexG.add vE GO (hWn (E + lO.getD (B0 + J) 0) (by omega))
      have G := Sr2lnkrexG.uwBit (ℓ := ℓ + 4) hl4 vX GK hXB hB1 (hWn _ (by omega))
      exact G.mono (by omega)
    have GA := bit ka A kEA EA hka ha hAB hkEA hEA hEAB
    have GV := bit kv V kEV EV hkv hv hVB hkEV hEV hEVB
    have GLt := Sr2lnkrexG.lt (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := e4) (n := 0) (hWn 0 (by omega))) GM (fun _ => GA) (fun _ => GV)
    have vJ4 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e4) (k := ℓ + 1)
      (y := j) (by omega) (by rw [e4a, sr2lakptUw_gd hℓ]; rfl) (hWn j (by omega))
    have hj2 : 2 ^ j ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have GP := Sr2lnkrexG.pow2 vJ4 (hWn _ (by omega))
    have hbit : (if 0 < lM.getD (B0 + J) 0 then A / 2 ^ (EA + lO.getD (B0 + J) 0) % 2
        else V / 2 ^ (EV + lO.getD (B0 + J) 0) % 2) ≤ 1 := by split_ifs <;> omega
    have GMul := Sr2lnkrexG.mul GLt GP (hWn _ (by
      have : (if 0 < lM.getD (B0 + J) 0 then A / 2 ^ (EA + lO.getD (B0 + J) 0) % 2
        else V / 2 ^ (EV + lO.getD (B0 + J) 0) % 2) * 2 ^ j ≤ 1 * 2 ^ 16 :=
          Nat.mul_le_mul hbit hj2
      omega))
    have G := Sr2lnkrexG.lett Giv (Sr2lnkrexG.lett Gidx GMul)
    refine G.mono ?_
    have := sr2lnkrexm_ldT_mono (x := ui * (j + 17 - b)) (y := 17) (X := 528) (Y := 17) hmul le_rfl
    have : 30 * j ≤ 30 * 16 := Nat.mul_le_mul_left _ (by omega)
    have : max (15 + (50 + 15 * (lO.length + 1)) + sr2lakptUwBT B)
        (15 + (50 + 15 * (lO.length + 1)) + sr2lakptUwBT B) =
        15 + (50 + 15 * (lO.length + 1)) + sr2lakptUwBT B := max_self _
    omega
  have hsum := sr2lakptUw_sum_le (fun j => sr2lakptUwS lM lO A V EA EV B0 t b j) fun j hj => by
    unfold sr2lakptUwS
    have : (if 0 < lM.getD (B0 + sr2lakptUwJ t b j) 0
        then A / 2 ^ (EA + lO.getD (B0 + sr2lakptUwJ t b j) 0) % 2
        else V / 2 ^ (EV + lO.getD (B0 + sr2lakptUwJ t b j) 0) % 2) ≤ 1 := by split_ifs <;> omega
    calc _ ≤ 1 * 2 ^ j := Nat.mul_le_mul_right _ this
      _ = 2 ^ j := one_mul _
  have GS := Sr2lnkrexG.sum (fun j => sr2lakptUwS lM lO A V EA EV B0 t b j)
    (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [ui]) (n := 17)
      (hWn 17 (by omega))) (by have := hWn 18 (by omega); push_cast at this; omega) Gb
    (hWn _ (by omega))
  have G := Sr2lnkrexG.lett GI GS
  refine G.mono ?_
  unfold sr2lakptUwT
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
# W16(a) affine kind RAM, point data: the omitted site numbers, part 0 (`ModSr2LayAffineKindRamFrPtsPtV0`)

Prefix `sr2lakptP0`. Clone of `…FrPtsU` for the omitted sites: `sr2lakptP0Wd φ v a s` is the oriented
physical omitted word (`sr2lagV` before the visible shift `−Vis`); `sr2lakptP0_math` (its site number
is the sum `Σ_j UwS …` with the omitted tables), levels from 16 of the expression (`sr2lakptP0E3`,
`sr2lakptP0_g3`: given the frame digits `d = D(OFix)`, `d' = D(OFix + 1 + q)`). The expression for
the key `κ`, the frame address and the fill are in `…FrPtsPtV1`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

section Tabs

variable (lay : Sr2lakLay)

/-- The fixed slot tables. -/
def sr2lakptP0MT : List ℕ := sr2lakptUwMT lay (·.nO) (·.oM)
def sr2lakptP0OT : List ℕ := sr2lakptUwOT lay (·.nO) (·.oM)
def sr2lakptP0FT : List ℕ := sr2lakptUwFT lay (·.nO)
def sr2lakptP0PD : ℕ := sr2lakptUwPD lay (·.nO)
def sr2lakptP0PQ : ℕ := sr2lakptUwPQ lay (·.nO)

/-- The table constant of the word bound. -/
def sr2lakptP0K : ℕ :=
  (sr2lakptP0MT lay).sum + (sr2lakptP0OT lay).sum + (sr2lakptP0MT lay).length +
    (sr2lakptP0OT lay).length + (sr2lakptP0FT lay).sum + (sr2lakptP0FT lay).length +
    sr2lakptP0PD lay + sr2lakptP0PQ lay + lay.nTy

end Tabs

/-! ## 1. The math -/

section Math

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2lakptP0_perm_mod (n d q : ℕ) : sr2lagPerm n (d % Nat.factorial n) q = sr2lagPerm n d q := by
  unfold sr2lagPerm; rw [Nat.mod_mod]

theorem sr2lakptP0_bpos (b : Bool) : (0 < sr2lakptB b) ↔ b = true := by
  cases b <;> simp [sr2lakptB]

/-- The block of an omitted site, its local site, and the local frame key. -/
def sr2lakptP0Kp (v a s : ℕ) : ℕ :=
  sr2lagKap (lay := lay) (sr2lagLabS lay a) (sr2lagLabT lay v) (sr2lakptSB lay (·.nO) s)

/-- **The oriented omitted word** (before the visible shift) of the point `(v, a)` at site `s`. -/
def sr2lakptP0Wd (v a s : ℕ) : SrWord17 :=
  srAff17ActWord (sr2lagAff (sr2lagD φ (sr2lagOFix lay (sr2lakptSB lay (·.nO) s)
      (sr2lakptP0Kp (lay := lay) v a s) + 1 + (s - lay.off (·.nO) (sr2lakptSB lay (·.nO) s)))))
    (sr2lagPhysO lay v a (sr2lakptSB lay (·.nO) s)
      (sr2lagOSlot φ (sr2lakptSB lay (·.nO) s) (sr2lakptP0Kp (lay := lay) v a s)
        (s - lay.off (·.nO) (sr2lakptSB lay (·.nO) s))))

/-- **The omitted site number** as the word sum. -/
theorem sr2lakptP0_math (v a s : ℕ) (hs : s < lay.mO)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) :
    sr2lakptW (sr2lakptP0Wd φ v a s) =
      ∑ j ∈ range 17, sr2lakptUwS (sr2lakptP0MT lay) (sr2lakptP0OT lay) a v
        (lay.US + lay.off (·.oS) (sr2lakptSB lay (·.nO) s))
        (lay.UT + lay.off (·.oT) (sr2lakptSB lay (·.nO) s))
        (((lay.blkTy (sr2lakptSB lay (·.nO) s) * sr2lakptP0PD lay +
            sr2lagD φ (sr2lagOFix lay (sr2lakptSB lay (·.nO) s) (sr2lakptP0Kp (lay := lay) v a s)) %
              Nat.factorial (lay.ty (sr2lakptSB lay (·.nO) s)).nO) * sr2lakptP0PQ lay +
            (s - lay.off (·.nO) (sr2lakptSB lay (·.nO) s))) * 17)
        (sr2lagD φ (sr2lagOFix lay (sr2lakptSB lay (·.nO) s) (sr2lakptP0Kp (lay := lay) v a s) + 1 +
          (s - lay.off (·.nO) (sr2lakptSB lay (·.nO) s))) % 16)
        (sr2lagD φ (sr2lagOFix lay (sr2lakptSB lay (·.nO) s) (sr2lakptP0Kp (lay := lay) v a s) + 1 +
          (s - lay.off (·.nO) (sr2lakptSB lay (·.nO) s))) / 16 % 17) j := by
  obtain ⟨hβ, h1, h2⟩ := sr2lakpt_SB_spec lay (·.nO) hs
  set β := sr2lakptSB lay (·.nO) s with hβd
  set q := s - lay.off (·.nO) β with hq
  set κ := sr2lakptP0Kp (lay := lay) v a s with hκ
  set F := sr2lagOFix lay β κ with hF
  set d := sr2lagD φ F with hd
  set d' := sr2lagD φ (F + 1 + q) with hd'
  set j0 := lay.blkTy β with hj0
  have hj0T : j0 < lay.nTy := hty β hβ
  have hτ : lay.ty β = lay.tys j0 := rfl
  have hqn : q < (lay.tys j0).nO := by rw [← hτ]; omega
  have hx : d % Nat.factorial (lay.tys j0).nO < Nat.factorial (lay.tys j0).nO :=
    Nat.mod_lt _ (Nat.factorial_pos _)
  have hPD := sr2lakptUw_PD_ge lay (·.nO) hj0T
  have hPQ := sr2lakptUw_PQ_ge lay (·.nO) hj0T
  have hU : sr2lakptP0Wd φ v a s = srAff17ActWord (sr2lagAff d')
      (sr2lagPhysO lay v a β (sr2lagOSlot φ β κ q)) := rfl
  rw [hU]
  unfold sr2lagPhysO
  rw [sr2lakptUw_word]
  refine sum_congr rfl fun j hj => ?_
  have hJ : sr2lakptUwIv d' j < 17 := Nat.mod_lt _ (by norm_num)
  have hidx : ((j0 * sr2lakptP0PD lay + d % Nat.factorial (lay.ty β).nO) * sr2lakptP0PQ lay + q) * 17 +
      sr2lakptUwJ (d' % 16) (d' / 16 % 17) j =
      ((j0 * sr2lakptUwPD lay (·.nO) + d % Nat.factorial (lay.tys j0).nO) *
        sr2lakptUwPQ lay (·.nO) + q) * 17 + sr2lakptUwIv d' j := rfl
  have hSl : sr2lakptUwSl lay (·.nO) j0 (d % Nat.factorial (lay.tys j0).nO) q =
      sr2lagOSlot φ β κ q := by
    unfold sr2lakptUwSl sr2lagOSlot; rw [sr2lakptP0_perm_mod]; rfl
  have eM : (sr2lakptP0MT lay).getD (((j0 * sr2lakptP0PD lay + d % Nat.factorial (lay.ty β).nO) *
      sr2lakptP0PQ lay + q) * 17 + sr2lakptUwJ (d' % 16) (d' / 16 % 17) j) 0 =
      sr2lakptB (((lay.ty β).oM.getD (sr2lagOSlot φ β κ q) 0).testBit (sr2lakptUwIv d' j)) := by
    rw [hidx]; unfold sr2lakptP0MT sr2lakptUwMT
    rw [sr2lakpt_t4_get _ hj0T (lt_of_lt_of_le hx hPD) (lt_of_lt_of_le hqn hPQ) hJ, hSl]
    try rfl
  have eO : (sr2lakptP0OT lay).getD (((j0 * sr2lakptP0PD lay + d % Nat.factorial (lay.ty β).nO) *
      sr2lakptP0PQ lay + q) * 17 + sr2lakptUwJ (d' % 16) (d' / 16 % 17) j) 0 =
      (if ((lay.ty β).oM.getD (sr2lagOSlot φ β κ q) 0).testBit (sr2lakptUwIv d' j) then
        sr2lagSlotS (lay.ty β).oM (sr2lagOSlot φ β κ q) +
          sr2lagSRank ((lay.ty β).oM.getD (sr2lagOSlot φ β κ q) 0) (sr2lakptUwIv d' j)
      else sr2lagSlotT (lay.ty β).oM (sr2lagOSlot φ β κ q) +
        (sr2lakptUwIv d' j -
          sr2lagSRank ((lay.ty β).oM.getD (sr2lagOSlot φ β κ q) 0) (sr2lakptUwIv d' j))) := by
    rw [hidx]; unfold sr2lakptP0OT sr2lakptUwOT
    rw [sr2lakpt_t4_get _ hj0T (lt_of_lt_of_le hx hPD) (lt_of_lt_of_le hqn hPQ) hJ, hSl]
    try rfl
  unfold sr2lakptUwS
  rw [eM, eO]
  simp only [sr2lakptP0_bpos, sr2lakptUw_J]
  unfold sr2lagOSb sr2lagOTb sr2lagBit
  split_ifs with hb
  · rw [sr2lakptUw_bit]; ac_rfl
  · rw [sr2lakptUw_bit]; ac_rfl

end Math

/-! ## 2. The expression -/

/-- Levels from 16: `16 x = d % nF!`, `17 t = d' % 16`, `18 b = d' / 16 % 17`, `19 EA`, `20 EV`,
`21 B0`, then the word. -/
def sr2lakptP0E3 (lay : Sr2lakLay) : Sr2lnkrexE :=
  lett (sr2lnkrexmLmd 16 (ld (v 14)) (tab (sr2lakptP0FT lay) (v 11))) <|
  lett (sr2lnkrexmLmd 17 (v 15) (c 16)) <|
  lett (sr2lnkrexmLmd 18 (sr2lnkrexmLdiv 18 (v 15) (c 16)) (c 17)) <|
  lett (add (ld (add (v 7) (c 21))) (ld (add (v 10) (c 13)))) <|
  lett (add (ld (add (v 7) (c 24))) (ld (add (v 10) (c 15)))) <|
  lett (mul (add (mul (add (mul (v 11) (c (sr2lakptP0PD lay))) (v 16)) (c (sr2lakptP0PQ lay))) (v 12))
    (c 17)) <|
  sr2lakptUwE 22 (sr2lakptP0MT lay) (sr2lakptP0OT lay) 6 5 19 20 21 17 18

theorem sr2lakptP0_rdc {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {k X e y : ℕ}
    (hk : k < env.length) (hX : env.getD k 0 = X) (hν : ν (X + e) = (y : ℤ)) (hS : X + e < S)
    (hP : X + e < PB) (hW1 : ((X + e : ℕ) : ℤ) ≤ W) (hW2 : (y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (ld (add (v k) (c e))) env y 60 :=
  (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat hk hX
    (le_trans (by exact_mod_cast Nat.le_add_right X e) hW1))
    (Sr2lnkrexG.c (le_trans (by exact_mod_cast Nat.le_add_left e X) hW1)) hW1) hS (Or.inl hP) hν
    hW2).mono (by norm_num)

theorem sr2lakptP0_K (lay : Sr2lakLay) :
    (sr2lakptP0MT lay).sum + (sr2lakptP0OT lay).sum + (sr2lakptP0MT lay).length +
      (sr2lakptP0OT lay).length ≤ sr2lakptP0K lay := by
  unfold sr2lakptP0K; omega

theorem sr2lakptP0_B0 (lay : Sr2lakLay) {j x q : ℕ} (hj : j < lay.nTy) (hx : x < sr2lakptP0PD lay)
    (hq : q < sr2lakptP0PQ lay) : ((j * sr2lakptP0PD lay + x) * sr2lakptP0PQ lay + q) * 17 + 16 <
      (sr2lakptP0MT lay).length := by
  unfold sr2lakptP0MT sr2lakptUwMT
  rw [sr2lakpt_t4_len]
  exact sr2lakpt_t4_idx hj hx hq (by norm_num)

/-- Time of the levels from 16. -/
def sr2lakptP0T3 (lay : Sr2lakLay) (B : ℕ) : ℕ :=
  5000 + 5 * sr2lnkrexmLdT B B + 15 * sr2lakptP0K lay +
    sr2lakptUwT B (sr2lakptP0MT lay).length (sr2lakptP0OT lay).length

section Val

variable {lay : Sr2lakLay} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem sr2lakptP0_g3 {nc OUT CTX s vv a LAY FR β q ls FF d' dd B : ℕ}
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hβ : β < lay.nB) (hτT : lay.blkTy β < lay.nTy)
    (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S) (h300 : 300 ≤ B)
    (hUK : sr2lakptP0K lay ≤ B)
    (hFF : ν FF = (dd : ℤ)) (hFFP : FF < PB) (hddB : dd ≤ B) (hd'B : d' ≤ B)
    (hvB : vv ≤ B) (haB : a ≤ B) (hq : q < (lay.ty β).nO)
    (hEA : lay.US + lay.off (·.oS) β ≤ B) (hEV : lay.UT + lay.off (·.oT) β ≤ B)
    (hW : ((S + 64 * B + 2 ^ 18 + sr2lakptP0K lay + 1000 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptP0E3 lay)
      [nc, OUT, PB, CTX, s, vv, a, LAY, FR, β, LAY + (28 + 18 * β), lay.blkTy β, q, ls, FF, d']
      (∑ j ∈ range 17, sr2lakptUwS (sr2lakptP0MT lay) (sr2lakptP0OT lay) a vv
        (lay.US + lay.off (·.oS) β) (lay.UT + lay.off (·.oT) β)
        (((lay.blkTy β * sr2lakptP0PD lay + dd % Nat.factorial (lay.ty β).nO) * sr2lakptP0PQ lay + q) * 17)
        (d' % 16) (d' / 16 % 17) j)
      (sr2lakptP0T3 lay B) := by
  have hWn : ∀ x : ℕ, x ≤ S + 64 * B + 2 ^ 18 + sr2lakptP0K lay + 1000 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hK := sr2lakptP0_K lay
  have hnT : lay.nTy ≤ sr2lakptP0K lay := by unfold sr2lakptP0K; omega
  have rH : ∀ e < 28, ν (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) := fun e he =>
    sr2lakqk_seg_hdr hlay he
  have rB : ∀ e < 18, ν (LAY + (28 + 18 * β) + e) = (((sr2lakqBlk lay β).getD e 0 : ℕ) : ℤ) :=
    fun e he => by rw [show LAY + (28 + 18 * β) + e = LAY + (28 + 18 * β + e) by omega]
                   exact sr2lakqk_seg_blk hlay hβ he
  have hβB : LAY + (28 + 18 * β) + 18 ≤ PB := by omega
  set τ := lay.blkTy β with hτd
  have hFT : (sr2lakptP0FT lay).getD τ 0 = Nat.factorial (lay.ty β).nO :=
    sr2lakpt_tab_get lay (fun t => Nat.factorial t.nO) hτT
  have hFTs : Nat.factorial (lay.ty β).nO ≤ (sr2lakptP0FT lay).sum := by
    rw [← hFT]
    rcases Nat.lt_or_ge τ (sr2lakptP0FT lay).length with h | h
    · rw [List.getD_eq_getElem _ _ h]; exact sr2lakpt_le_lsum (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ h]; omega
  have hFK : (sr2lakptP0FT lay).sum + (sr2lakptP0FT lay).length ≤ sr2lakptP0K lay := by
    unfold sr2lakptP0K; omega
  have hf1 : 1 ≤ Nat.factorial (lay.ty β).nO := Nat.factorial_pos _
  -- level 16: x
  set e16 : List ℕ :=
    [nc, OUT, PB, CTX, s, vv, a, LAY, FR, β, LAY + (28 + 18 * β), τ, q, ls, FF, d'] with he16
  have Gd := Sr2lnkrexG.ldv (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := e16) (k := 14) (y := FF) (by simp [he16]) (by simp [he16]) (hWn FF (by omega)))
    (by omega) (Or.inl hFFP) hFF (hWn dd (by omega))
  have GF := Sr2lnkrexG.tab (l := sr2lakptP0FT lay) (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB)
    (D := D) (ν := ν) (env := e16 ++ [dd]) (k := 11) (y := τ) (by simp [he16]) (by simp [he16])
    (hWn τ (by omega)))
    (fun y hy => hWn y (by have := sr2lakpt_le_lsum hy; omega)) (hWn _ (by omega))
  rw [hFT] at GF
  have Gx := Sr2lnkrexG.lmd (ℓ := 16) (by simp [he16]) Gd GF hf1 (hWn _ (by omega))
  set x := dd % Nat.factorial (lay.ty β).nO with hxd
  have hxl : x < Nat.factorial (lay.ty β).nO := Nat.mod_lt _ hf1
  -- level 17: t
  set e17 := e16 ++ [x] with he17
  have Gt := Sr2lnkrexG.lmd (ℓ := 17) (b := c 16) (y := 16) (by simp [he17, he16])
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e17) (k := 15) (y := d')
      (by simp [he17, he16]) (by simp [he17, he16])
      (hWn d' (by omega))) (Sr2lnkrexG.c (hWn 16 (by omega))) (by norm_num)
    (hWn (16 * (d' + 16 + 2)) (by omega))
  -- level 18: b
  set e18 := e17 ++ [d' % 16] with he18
  have Gq := Sr2lnkrexG.ldiv (ℓ := 18) (b := c 16) (y := 16) (by simp [he18, he17, he16])
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e18) (k := 15) (y := d')
      (by simp [he18, he17, he16]) (by simp [he18, he17, he16])
      (hWn d' (by omega))) (Sr2lnkrexG.c (hWn 16 (by omega))) (by norm_num)
    (hWn (16 * (d' + 16 + 2)) (by omega))
  have hq16 : d' / 16 ≤ d' := Nat.div_le_self _ _
  have Gb := Sr2lnkrexG.lmd (ℓ := 18) (b := c 17) (y := 17) (by simp [he18, he17, he16]) Gq
    (Sr2lnkrexG.c (hWn 17 (by omega))) (by norm_num) (hWn (16 * (d' / 16 + 17 + 2)) (by omega))
  -- levels 19, 20: EA, EV
  set e19 := e18 ++ [d' / 16 % 17] with he19
  have rd19 : ∀ (env : List ℕ) (k X e y : ℕ), k < env.length → env.getD k 0 = X →
      ν (X + e) = (y : ℤ) → X + e < PB → y ≤ B →
      Sr2lnkrexG W S PB D ν (ld (add (v k) (c e))) env y 60 :=
    fun env k X e y hk hX hν hP hy => sr2lakptP0_rdc hk hX hν (by omega) hP
      (hWn _ (by omega)) (hWn y (by omega))
  have hoS : lay.off (·.oS) β ≤ B := by omega
  have hoT : lay.off (·.oT) β ≤ B := by omega
  have GEA := Sr2lnkrexG.add
    (rd19 e19 7 LAY 21 lay.US (by simp [he19, he18, he17, he16]) (by simp [he19, he18, he17, he16])
      (by rw [rH 21 (by norm_num)]; rfl) (by omega) (by omega))
    (rd19 e19 10 (LAY + (28 + 18 * β)) 13 (lay.off (·.oS) β) (by simp [he19, he18, he17, he16])
      (by simp [he19, he18, he17, he16]) (by rw [rB 13 (by norm_num)]; rfl) (by omega) hoS)
    (hWn _ (by omega))
  set e20 := e19 ++ [lay.US + lay.off (·.oS) β] with he20
  have GEV := Sr2lnkrexG.add
    (rd19 e20 7 LAY 24 lay.UT (by simp [he20, he19, he18, he17, he16])
      (by simp [he20, he19, he18, he17, he16]) (by rw [rH 24 (by norm_num)]; rfl) (by omega) (by omega))
    (rd19 e20 10 (LAY + (28 + 18 * β)) 15 (lay.off (·.oT) β) (by simp [he20, he19, he18, he17, he16])
      (by simp [he20, he19, he18, he17, he16]) (by rw [rB 15 (by norm_num)]; rfl) (by omega) hoT)
    (hWn _ (by omega))
  -- level 21: B0
  set e21 := e20 ++ [lay.UT + lay.off (·.oT) β] with he21
  have hPD := sr2lakptUw_PD_ge lay (·.nO) hτT
  have hPQ := sr2lakptUw_PQ_ge lay (·.nO) hτT
  have hB0 := sr2lakptP0_B0 lay hτT (lt_of_lt_of_le hxl hPD) (lt_of_lt_of_le hq hPQ)
  set B0 := ((τ * sr2lakptP0PD lay + x) * sr2lakptP0PQ lay + q) * 17 with hB0d
  have hPQ1 : 1 ≤ sr2lakptP0PQ lay := by
    have h := lt_of_lt_of_le hq hPQ
    show 1 ≤ sr2lakptUwPQ lay (·.nO); omega
  have hm1 : τ * sr2lakptP0PD lay ≤ B0 := by
    have : τ * sr2lakptP0PD lay + x ≤ (τ * sr2lakptP0PD lay + x) * sr2lakptP0PQ lay :=
      Nat.le_mul_of_pos_right _ hPQ1
    omega
  have hm2 : (τ * sr2lakptP0PD lay + x) * sr2lakptP0PQ lay ≤ B0 := by omega
  have hPDB : sr2lakptP0PD lay ≤ B := by unfold sr2lakptP0K at hUK; omega
  have hPQB : sr2lakptP0PQ lay ≤ B := by unfold sr2lakptP0K at hUK; omega
  have vv' : ∀ (k y : ℕ), k < e21.length → e21.getD k 0 = y → y ≤ B →
      Sr2lnkrexG W S PB D ν (v k) e21 y 15 :=
    fun k y hk hy hyB => Sr2lnkrexG.vat hk hy (hWn y (by omega))
  have GB0 := Sr2lnkrexG.mul (Sr2lnkrexG.add (Sr2lnkrexG.mul (Sr2lnkrexG.add (Sr2lnkrexG.mul
    (vv' 11 τ (by simp [he21, he20, he19, he18, he17, he16]) (by simp [he21, he20, he19, he18, he17, he16]) (by omega))
    (Sr2lnkrexG.c (hWn (sr2lakptP0PD lay) (by omega))) (hWn _ (by omega)))
    (vv' 16 x (by simp [he21, he20, he19, he18, he17, he16]) (by simp [he21, he20, he19, he18, he17, he16]) (by omega))
    (hWn _ (by omega)))
    (Sr2lnkrexG.c (hWn (sr2lakptP0PQ lay) (by omega))) (hWn _ (by omega)))
    (vv' 12 q (by simp [he21, he20, he19, he18, he17, he16]) (by simp [he21, he20, he19, he18, he17, he16]) (by omega))
    (hWn _ (by omega))) (Sr2lnkrexG.c (hWn 17 (by omega))) (hWn _ (by omega))
  -- the word
  set e22 := e21 ++ [B0] with he22
  have GW := Sr2lnkrexG.uwE (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e22) (ℓ := 22)
    (lM := sr2lakptP0MT lay) (lO := sr2lakptP0OT lay) (A := a) (V := vv)
    (EA := lay.US + lay.off (·.oS) β) (EV := lay.UT + lay.off (·.oT) β)
    (B0 := B0) (t := d' % 16) (b := d' / 16 % 17) (B := B) (ka := 6) (kv := 5) (kEA := 19)
    (kEV := 20) (kB0 := 21) (kt := 17) (kb := 18)
    (by simp [he22, he21, he20, he19, he18, he17, he16]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [he22, he21, he20, he19, he18, he17, he16]) (by simp [he22, he21, he20, he19, he18, he17, he16])
    (by simp [he22, he21, he20, he19, he18, he17, he16]) (by simp [he22, he21, he20, he19, he18, he17, he16])
    (by simp [he22, he21, he20, he19, he18, he17, he16]) (by simp [he22, he21, he20, he19, he18, he17, he16])
    (by simp [he22, he21, he20, he19, he18, he17, he16])
    haB hvB hEA hEV (by omega) (by omega) (by omega) (by omega) (hWn _ (by omega))
  have G := Sr2lnkrexG.lett Gx (Sr2lnkrexG.lett Gt (Sr2lnkrexG.lett Gb (Sr2lnkrexG.lett GEA
    (Sr2lnkrexG.lett GEV (Sr2lnkrexG.lett GB0 GW)))))
  refine G.mono ?_
  have l1 := sr2lnkrexm_ldT_mono (x := dd) (y := Nat.factorial (lay.ty β).nO) (X := B) (Y := B)
    hddB (by omega)
  have l2 := sr2lnkrexm_ldT_mono (x := d') (y := 16) (X := B) (Y := B) hd'B (by omega)
  have l3 := sr2lnkrexm_ldT_mono (x := d' / 16) (y := 17) (X := B) (Y := B) (by omega) (by omega)
  have hFL : (sr2lakptP0FT lay).length ≤ sr2lakptP0K lay := by unfold sr2lakptP0K; omega
  unfold sr2lakptP0T3
  omega

end Val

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
# W16(a) affine kind RAM, point data: the outer and row bins (`ModSr2LayAffineKindRamFrPtsBn`)

Prefix `sr2lakptBn`. Both `outer` and `rpre` of `sr2lagPts` have the shape

    sr2lakptBnV x E N Wd R k = ((x % 2^E · (N / Wd + 1) + x / Wd) · R + k) % max 1 (2^E · (N / Wd + 1) · R)

* outer: `x = a`, `E = US`, `N = nP`, `Wd = srcW`, `R = |RepsX|`, `k = RankA (U v a)`;
* rpre: `x = v`, `E = UT`, `N = numR`, `Wd = tgtW`, `R = RKr`, `k = RankB (CB …)`.

The expression `sr2lakptBnE kx kE kN kW kR kK kB` reads `x = CTX[kx]` (`kx = 0`: the row counter
`v`, `kx = 1`: `a`), the constants `E, N, Wd, R` from context cells, and the rank `k = RK[B[r]]`
(`RK = CTX[kK]`, `B = CTX[kB]`, `r = v·nP + a`). Long division throughout.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-- The bin value. -/
def sr2lakptBnV (x E N Wd R k : ℕ) : ℕ :=
  ((x % 2 ^ E * (N / Wd + 1) + x / Wd) * R + k) % max 1 (2 ^ E * (N / Wd + 1) * R)

/-- The bin expression (env `[nc, OUT, PB, CTX, i]`): `5` row, `6` x, `7` E, `8` N, `9` Wd, `10` R,
`11` k, `12` `2^E`, `13` `N / Wd + 1`, `14` the modulus. -/
def sr2lakptBnE (kx kE kN kW kR kK kB : ℕ) : Sr2lnkrexE :=
  lett (add (mul (ld (v 3)) (ld (add (v 3) (c 18)))) (ld (add (v 3) (c 1)))) <|
  lett (ld (add (v 3) (c kx))) <|
  lett (ld (add (v 3) (c kE))) <|
  lett (ld (add (v 3) (c kN))) <|
  lett (ld (add (v 3) (c kW))) <|
  lett (ld (add (v 3) (c kR))) <|
  lett (ld (add (ld (add (v 3) (c kK))) (ld (add (ld (add (v 3) (c kB))) (v 5))))) <|
  lett (pow2 (v 7)) <|
  lett (add (sr2lnkrexmLdiv 13 (v 8) (v 9)) (c 1)) <|
  lett (Sr2lnkrexE.lt (mul (mul (v 12) (v 13)) (v 10)) (c 1) (c 1) (mul (mul (v 12) (v 13)) (v 10))) <|
  sr2lnkrexmLmd 15 (add (mul (add (mul (sr2lnkrexmLmd 15 (v 6) (v 12)) (v 13))
    (sr2lnkrexmLdiv 15 (v 6) (v 9))) (v 10)) (v 11)) (v 14)

theorem sr2lakptBn_dep (kx kE kN kW kR kK kB : ℕ) :
    5 + sr2lnkrexDep (sr2lakptBnE kx kE kN kW kR kK kB) ≤ 60 := by
  simp only [sr2lakptBnE, sr2lnkrexmLmd, sr2lnkrexmLdiv, sr2lnkrexDep]
  decide  -- closed after unfolding: `.c _` has depth 1 (CONSOL)

/-- Time of the bin expression (`B` bounds every intermediate value; `E` is the layout shift,
`2 ^ E + E ≤ Xc ≤ B` at the call sites, so the time is `c * polylog B + c * Xc`). -/
def sr2lakptBnT (B E : ℕ) : ℕ := 2500 + 30 * E + 4 * sr2lnkrexmLdT B B


section Val

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem sr2lakptBn_val {kx kE kN kW kR kK kB nc OUT CTX i l₁ l₂ n2 x E N Wd R RK BB g k B Xc : ℕ}
    (hC0 : ν CTX = (l₁ : ℤ)) (hC1 : ν (CTX + 1) = (l₂ : ℤ)) (hC18 : ν (CTX + 18) = (n2 : ℤ))
    (hCx : ν (CTX + kx) = (x : ℤ)) (hCE : ν (CTX + kE) = (E : ℤ)) (hCN : ν (CTX + kN) = (N : ℤ))
    (hCW : ν (CTX + kW) = (Wd : ℤ)) (hCR : ν (CTX + kR) = (R : ℤ))
    (hCK : ν (CTX + kK) = (RK : ℤ)) (hCB : ν (CTX + kB) = (BB : ℤ))
    (hg : ν (BB + (l₁ * n2 + l₂)) = (g : ℤ)) (hk : ν (RK + g) = (k : ℤ))
    (hCP : CTX + 40 ≤ PB) (hkx : kx < 40) (hkE : kE < 40) (hkN : kN < 40) (hkW : kW < 40)
    (hkR : kR < 40) (hkK : kK < 40) (hkB : kB < 40)
    (hgP : BB + (l₁ * n2 + l₂) < PB) (hkP : RK + g < PB)
    (hPS : PB ≤ S) (hl1 : l₁ ≤ S) (hn2 : n2 ≤ S) (hl : l₁ * n2 + l₂ ≤ S)
    (hW1 : 1 ≤ Wd) (hR1 : 1 ≤ R) (hxB : x ≤ B) (hXc : Xc ≤ B) (hEB : 2 ^ E + E ≤ B) (hNB : N ≤ B)
    (hWB : Wd ≤ B) (hRB : R ≤ B) (hkB' : k ≤ B)
    (hA : (x % 2 ^ E * (N / Wd + 1) + x / Wd) * R + k ≤ B) (hM : 2 ^ E * (N / Wd + 1) * R ≤ B)
    (hW : ((S + 64 * B + 64 : ℕ) : ℤ) ≤ W) (hn : nc ≤ S) (hO : OUT ≤ S) :
    Sr2lnkrexG W S PB D ν (sr2lakptBnE kx kE kN kW kR kK kB) [nc, OUT, PB, CTX, i]
      (sr2lakptBnV x E N Wd R k) (sr2lakptBnT B E) := by
  have hWn : ∀ y : ℕ, y ≤ S + 64 * B + 64 → (y : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast hy) hW
  have e0 : [nc, OUT, PB, CTX, i].getD 3 0 = CTX := rfl
  have hEB' : E ≤ B := le_trans (Nat.le_add_left _ _) hEB
  have hPB : 2 ^ E ≤ B := le_trans (Nat.le_add_right _ _) hEB
  unfold sr2lakptBnV
  have hND : N / Wd ≤ N := Nat.div_le_self _ _
  have hxd : x / Wd ≤ x := Nat.div_le_self _ _
  have hxm : x % 2 ^ E < 2 ^ E := Nat.mod_lt _ (by positivity)
  have hxmY : x % 2 ^ E ≤ x % 2 ^ E * (N / Wd + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hxP : x % 2 ^ E * (N / Wd + 1) + x / Wd ≤ (x % 2 ^ E * (N / Wd + 1) + x / Wd) * R :=
    Nat.le_mul_of_pos_right _ hR1
  have hPY : 2 ^ E * (N / Wd + 1) ≤ 2 ^ E * (N / Wd + 1) * R := Nat.le_mul_of_pos_right _ hR1
  have hP1 : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  have hP2Y : 2 ^ E ≤ 2 ^ E * (N / Wd + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  generalize hq : N / Wd = q at *
  generalize hxq : x / Wd = xd at *
  generalize hxr : x % 2 ^ E = xr at *
  have G1 := Sr2lnkrexG.ldv (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [nc, OUT, PB, CTX, i]) (k := 3) (by simp) e0 (hWn _ (by omega))) (by omega)
    (Or.inl (by omega)) hC0 (hWn _ (by omega))
  have G2 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := [nc, OUT, PB, CTX, i]) (k := 3) (by simp) e0 (hWn _ (by omega)))
    (Sr2lnkrexG.c (hWn 18 (by omega))) (hWn _ (by omega))) (by omega) (Or.inl (by omega)) hC18
    (hWn n2 (by omega))
  have G3 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := [nc, OUT, PB, CTX, i]) (k := 3) (by simp) e0 (hWn _ (by omega)))
    (Sr2lnkrexG.c (hWn 1 (by omega))) (hWn _ (by omega))) (by omega) (Or.inl (by omega)) hC1
    (hWn _ (by omega))
  have Grow := Sr2lnkrexG.add (Sr2lnkrexG.mul G1 G2 (hWn _ (by omega))) G3 (hWn _ (by omega))
  -- a context read at a given env
  have rd : ∀ (env : List ℕ) (kk y : ℕ), env.length ≥ 4 → env.getD 3 0 = CTX → kk < 40 →
      ν (CTX + kk) = (y : ℤ) → y ≤ S + B →
      Sr2lnkrexG W S PB D ν (ld (add (v 3) (c kk))) env y 60 := fun env kk y hl4 h3 hk hy hyB =>
    Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := env) (k := 3) (y := CTX) (by omega) h3 (hWn _ (by omega)))
      (Sr2lnkrexG.c (hWn kk (by omega))) (hWn _ (by omega))) (by omega) (Or.inl (by omega)) hy
      (hWn _ (by omega))
  have Gx := rd ([nc, OUT, PB, CTX, i] ++ [l₁ * n2 + l₂]) kx x (by simp) rfl hkx hCx (by omega)
  have GE := rd ([nc, OUT, PB, CTX, i] ++ [l₁ * n2 + l₂] ++ [x]) kE E (by simp) rfl hkE hCE
    (by omega)
  have GN := rd ([nc, OUT, PB, CTX, i] ++ [l₁ * n2 + l₂] ++ [x] ++ [E]) kN N (by simp) rfl hkN hCN
    (by omega)
  have GW := rd ([nc, OUT, PB, CTX, i] ++ [l₁ * n2 + l₂] ++ [x] ++ [E] ++ [N]) kW Wd (by simp) rfl
    hkW hCW (by omega)
  have GR := rd ([nc, OUT, PB, CTX, i] ++ [l₁ * n2 + l₂] ++ [x] ++ [E] ++ [N] ++ [Wd]) kR R
    (by simp) rfl hkR hCR (by omega)
  set e10 := [nc, OUT, PB, CTX, i] ++ [l₁ * n2 + l₂] ++ [x] ++ [E] ++ [N] ++ [Wd] ++ [R] with he10
  have GBp := rd e10 kB BB (by simp [he10]) (by simp [he10]) hkB hCB (by omega)
  have GKp := rd e10 kK RK (by simp [he10]) (by simp [he10]) hkK hCK (by omega)
  have Gg := Sr2lnkrexG.ldv (Sr2lnkrexG.add GBp (Sr2lnkrexG.vat (k := 5) (y := l₁ * n2 + l₂)
    (by simp [he10]) (by simp [he10]) (hWn _ (by omega))) (hWn _ (by omega))) (by omega)
    (Or.inl hgP) hg (hWn _ (by omega))
  have Gk := Sr2lnkrexG.ldv (Sr2lnkrexG.add GKp Gg (hWn _ (by omega))) (by omega) (Or.inl hkP) hk
    (hWn _ (by omega))
  set e11 := e10 ++ [k] with he11
  have GP := Sr2lnkrexG.pow2 (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := e11) (k := 7) (y := E) (by simp [he11, he10]) (by simp [he11, he10])
    (hWn _ (by omega))) (hWn _ (by omega))
  set e12 := e11 ++ [2 ^ E] with he12
  have GY := Sr2lnkrexG.add (Sr2lnkrexG.ldiv (ℓ := 13) (env := e12) (by simp [he12, he11, he10])
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 8) (y := N)
      (by simp [he12, he11, he10]) (by simp [he12, he11, he10]) (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 9) (y := Wd) (by simp [he12, he11, he10]) (by simp [he12, he11, he10])
      (hWn _ (by omega))) hW1 (hWn _ (by omega)))
    (Sr2lnkrexG.c (hWn 1 (by omega))) (hWn _ (by omega))
  rw [hq] at GY
  set e13 := e12 ++ [q + 1] with he13
  have GPY : ∀ e : List ℕ, e.length ≥ 14 → e.getD 12 0 = 2 ^ E → e.getD 13 0 = q + 1 →
      e.getD 10 0 = R → Sr2lnkrexG W S PB D ν (mul (mul (v 12) (v 13)) (v 10)) e
        (2 ^ E * (q + 1) * R) 85 := fun e hl h12 h13 h10 =>
    Sr2lnkrexG.mul (Sr2lnkrexG.mul (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := e) (k := 12) (by omega) h12 (hWn _ (by omega)))
      (Sr2lnkrexG.vat (k := 13) (by omega) h13 (hWn _ (by omega))) (hWn _ (by omega)))
      (Sr2lnkrexG.vat (k := 10) (by omega) h10 (hWn _ (by omega))) (hWn _ (by omega))
  have Gm := Sr2lnkrexG.lt (GPY e13 (by simp [he13, he12, he11, he10])
      (by simp [he13, he12, he11, he10]) (by simp [he13, he12, he11, he10])
      (by simp [he13, he12, he11, he10]))
    (Sr2lnkrexG.c (hWn 1 (by omega))) (fun _ => Sr2lnkrexG.c (hWn 1 (by omega)))
    (fun _ => GPY e13 (by simp [he13, he12, he11, he10]) (by simp [he13, he12, he11, he10])
      (by simp [he13, he12, he11, he10]) (by simp [he13, he12, he11, he10]))
  have hmx : (if 2 ^ E * (q + 1) * R < 1 then 1 else 2 ^ E * (q + 1) * R) =
      max 1 (2 ^ E * (q + 1) * R) := by
    split_ifs with h <;> omega
  rw [hmx] at Gm
  set e14 := e13 ++ [max 1 (2 ^ E * (q + 1) * R)] with he14
  have Ga := Sr2lnkrexG.lmd (ℓ := 15) (env := e14) (by simp [he14, he13, he12, he11, he10])
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 6) (y := x)
      (by simp [he14, he13, he12, he11, he10]) (by simp [he14, he13, he12, he11, he10])
      (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 12) (y := 2 ^ E) (by simp [he14, he13, he12, he11, he10])
      (by simp [he14, he13, he12, he11, he10]) (hWn _ (by omega))) hP1 (hWn _ (by omega))
  rw [hxr] at Ga
  have Gb := Sr2lnkrexG.ldiv (ℓ := 15) (env := e14) (by simp [he14, he13, he12, he11, he10])
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 6) (y := x)
      (by simp [he14, he13, he12, he11, he10]) (by simp [he14, he13, he12, he11, he10])
      (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 9) (y := Wd) (by simp [he14, he13, he12, he11, he10])
      (by simp [he14, he13, he12, he11, he10]) (hWn _ (by omega))) hW1 (hWn _ (by omega))
  rw [hxq] at Gb
  have GA := Sr2lnkrexG.add (Sr2lnkrexG.mul (Sr2lnkrexG.add (Sr2lnkrexG.mul Ga
      (Sr2lnkrexG.vat (k := 13) (y := q + 1) (by simp [he14, he13, he12, he11, he10])
        (by simp [he14, he13, he12, he11, he10]) (hWn _ (by omega))) (hWn _ (by omega)))
      Gb (hWn _ (by omega)))
      (Sr2lnkrexG.vat (k := 10) (y := R) (by simp [he14, he13, he12, he11, he10])
        (by simp [he14, he13, he12, he11, he10]) (hWn _ (by omega))) (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 11) (y := k) (by simp [he14, he13, he12, he11, he10])
      (by simp [he14, he13, he12, he11, he10]) (hWn _ (by omega))) (hWn _ (by omega))
  have hmB : max 1 (2 ^ E * (q + 1) * R) ≤ B := by omega
  have Gf := Sr2lnkrexG.lmd (ℓ := 15) (env := e14) (by simp [he14, he13, he12, he11, he10]) GA
    (Sr2lnkrexG.vat (k := 14) (y := max 1 (2 ^ E * (q + 1) * R))
      (by simp [he14, he13, he12, he11, he10]) (by simp [he14, he13, he12, he11, he10])
      (hWn _ (by omega))) (by omega) (hWn _ (by omega))
  have G := Sr2lnkrexG.lett Grow (Sr2lnkrexG.lett Gx (Sr2lnkrexG.lett GE (Sr2lnkrexG.lett GN
    (Sr2lnkrexG.lett GW (Sr2lnkrexG.lett GR (Sr2lnkrexG.lett Gk (Sr2lnkrexG.lett GP
    (Sr2lnkrexG.lett GY (Sr2lnkrexG.lett Gm Gf)))))))))
  refine G.mono ?_
  have L1 := sr2lnkrexm_ldT_mono (x := N) (y := Wd) (X := B) (Y := B) hNB hWB
  have L2 := sr2lnkrexm_ldT_mono (x := x) (y := 2 ^ E) (X := B) (Y := B) hxB (by omega)
  have L3 := sr2lnkrexm_ldT_mono (x := x) (y := Wd) (X := B) (Y := B) hxB hWB
  have L4 := sr2lnkrexm_ldT_mono (x := (xr * (q + 1) + xd) * R + k)
    (y := max 1 (2 ^ E * (q + 1) * R)) (X := B) (Y := B) hA hmB
  unfold sr2lakptBnT
  omega

/-- **The bin fill.** `TAB[l₁·n2 + l₂] = BnV x E N Wd R k` with `x = l₁` (`kx = 0`) or `l₂`
(`kx = 1`) and `k = RK[BB[l₁·n2 + l₂]]`. -/
theorem sr2lakptBn_fill {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d : ℕ}
    {kx kE kN kW kR kK kB : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptBnE kx kE kN kW kR kK kB)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {n1 n2 TAB PB CTX E N Wd R RK BB GN B Xc : ℕ} {g k : ℕ → ℕ}
    (hkx : kx ≤ 1) (hkE : 2 ≤ kE) (hkE' : kE < 40) (hkN : 2 ≤ kN) (hkN' : kN < 40)
    (hkW : 2 ≤ kW) (hkW' : kW < 40) (hkR : 2 ≤ kR) (hkR' : kR < 40) (hkK : 2 ≤ kK) (hkK' : kK < 40)
    (hkB : 2 ≤ kB) (hkB' : kB < 40)
    (hC18 : μ (CTX + 18) = (n2 : ℤ)) (hCE : μ (CTX + kE) = (E : ℤ)) (hCN : μ (CTX + kN) = (N : ℤ))
    (hCW : μ (CTX + kW) = (Wd : ℤ)) (hCR : μ (CTX + kR) = (R : ℤ))
    (hCK : μ (CTX + kK) = (RK : ℤ)) (hCB : μ (CTX + kB) = (BB : ℤ))
    (hg : ∀ r < n1 * n2, μ (BB + r) = (g r : ℤ)) (hgl : ∀ r < n1 * n2, g r < GN)
    (hk : ∀ r < n1 * n2, μ (RK + g r) = (k r : ℤ))
    (hout : ∀ a, (CTX + 2 ≤ a ∧ a < CTX + 40) ∨ (BB ≤ a ∧ a < BB + n1 * n2) ∨
      (RK ≤ a ∧ a < RK + GN) → Sr2lakptPfOut CTX TAB (n1 * n2 * 1) PB a)
    (hBP : BB + n1 * n2 ≤ PB) (hKP : RK + GN ≤ PB)
    (hCT : CTX + 2 ≤ TAB ∨ TAB + n1 * n2 * 1 ≤ CTX) (hCS2 : CTX + 40 ≤ PB)
    (hTP : TAB + n1 * n2 * 1 ≤ PB) (hsp : PB + 60 ≤ lim.space) (hnn : n1 * n2 ≤ lim.space)
    (hW1 : 1 ≤ Wd) (hR1 : 1 ≤ R) (hn1B : n1 ≤ B) (hn2B : n2 ≤ B) (hXc : Xc ≤ B) (hEB : 2 ^ E + E ≤ B) (hNB : N ≤ B)
    (hWB : Wd ≤ B) (hRB : R ≤ B) (hkB'' : ∀ r < n1 * n2, k r ≤ B)
    (hA : ∀ l₁ < n1, ∀ l₂ < n2, ((if kx = 0 then l₁ else l₂) % 2 ^ E * (N / Wd + 1) +
      (if kx = 0 then l₁ else l₂) / Wd) * R + k (l₁ * n2 + l₂) ≤ B)
    (hM : 2 ^ E * (N / Wd + 1) * R ≤ B)
    (hW : ((lim.space + 64 * B + 64 : ℕ) : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P p d [(n1 : ℤ), (n2 : ℤ), (1 : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T n1 n2 1 (sr2lakptBnT B E)) fun res μ' => res = 0 ∧
      (∀ l₁ < n1, ∀ l₂ < n2, μ' (TAB + (l₁ * n2 + l₂)) =
        (sr2lakptBnV (if kx = 0 then l₁ else l₂) E N Wd R (k (l₁ * n2 + l₂)) : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX TAB (n1 * n2 * 1) PB a → μ' a = μ a := by
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show lim.space ≤ lim.space + 64 * B + 64 by omega)) hW
  have hf := sr2lakptPf_meets (μ := μ) (D := 60)
    (f := fun l₁ l₂ _ => sr2lakptBnV (if kx = 0 then l₁ else l₂) E N Wd R (k (l₁ * n2 + l₂)))
    hp hX hE hdiv hpow hlog hCT (by omega) hTP
    (sr2lakptBn_dep kx kE kN kW kR kK kB) hsp hnn hsw hd fun l₁ hl₁ l₂ hl₂ i hi ν hag hν0 hν1 => by
      have hr : l₁ * n2 + l₂ < n1 * n2 := by have := sr2lvkdsl_mul n2 hl₁; omega
      have hn2 : n2 ≤ n1 * n2 := Nat.le_mul_of_pos_left _ (by omega)
      have hn1 : n1 ≤ n1 * n2 := Nat.le_mul_of_pos_right _ (by omega)
      have hgr := hgl _ hr
      have hCx : ν (CTX + kx) = ((if kx = 0 then l₁ else l₂ : ℕ) : ℤ) := by
        rcases Nat.lt_or_ge kx 1 with h | h
        · rw [if_pos (by omega), show CTX + kx = CTX by omega]; exact hν0
        · rw [if_neg (by omega), show kx = 1 by omega]; exact hν1
      have hxB : (if kx = 0 then l₁ else l₂) ≤ B := by split_ifs <;> omega
      exact sr2lakptBn_val (S := lim.space) (PB := PB) (ν := ν) hν0 hν1
        (by rw [hag (CTX + 18) (hout _ (Or.inl ⟨by omega, by omega⟩)), hC18]) hCx
        (by rw [hag (CTX + kE) (hout _ (Or.inl ⟨by omega, by omega⟩)), hCE])
        (by rw [hag (CTX + kN) (hout _ (Or.inl ⟨by omega, by omega⟩)), hCN])
        (by rw [hag (CTX + kW) (hout _ (Or.inl ⟨by omega, by omega⟩)), hCW])
        (by rw [hag (CTX + kR) (hout _ (Or.inl ⟨by omega, by omega⟩)), hCR])
        (by rw [hag (CTX + kK) (hout _ (Or.inl ⟨by omega, by omega⟩)), hCK])
        (by rw [hag (CTX + kB) (hout _ (Or.inl ⟨by omega, by omega⟩)), hCB])
        (by rw [hag (BB + (l₁ * n2 + l₂)) (hout _ (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
            exact hg _ hr)
        (by rw [hag (RK + g (l₁ * n2 + l₂)) (hout _ (Or.inr (Or.inr ⟨by omega, by omega⟩)))]
            exact hk _ hr)
        hCS2 (by omega) hkE' hkN' hkW' hkR' hkK' hkB' (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hW1 hR1 hxB hXc hEB hNB hWB hRB (hkB'' _ hr)
        (hA l₁ hl₁ l₂ hl₂) hM hW (by omega) (by omega)
  refine hf.mono le_rfl fun r μ' ⟨h0, hM', hO⟩ => ⟨h0, fun l₁ hl₁ l₂ hl₂ => ?_, hO⟩
  have := hM' l₁ hl₁ l₂ hl₂ 0 (by omega)
  simpa only [mul_one, add_zero] using this

end Val

/-! ## The bridges to the frame data -/

theorem sr2lakptBn_outer (lay : Sr2lakLay) (φ : Sr2lakDig lay) {numR numJ nP : ℕ}
    (π : Fin numJ → Fin nP) (P : Fin numR × Fin nP) :
    (sr2lagPts lay φ π : Sr2lakPts numR numJ nP).outer P =
      sr2lakptBnV P.2.val lay.US nP lay.srcW (sr2lagRepsX φ).card
        (sr2lagRankA φ (sr2lagU φ P.1.val P.2.val)) := rfl

theorem sr2lakptBn_rpre (lay : Sr2lakLay) (φ : Sr2lakDig lay) {numR numJ nP : ℕ}
    (π : Fin numJ → Fin nP) (P : Fin numR × Fin nP) :
    (sr2lagPts lay φ π : Sr2lakPts numR numJ nP).rpre P =
      sr2lakptBnV P.1.val lay.UT numR lay.tgtW (sr2lagRKr lay)
        (sr2lagRankB φ (sr2lagCB φ (sr2lagU φ P.1.val P.2.val) (sr2lagV φ P.1.val P.2.val))) := rfl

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
# W16(a) affine kind RAM, point data: the `U` site numbers (`ModSr2LayAffineKindRamFrPtsU`)

Prefix `sr2lakptU`. Per point `r = v·nP + a` and fixed site `s < mF` (block `β = SBF[s]`, local
site `q = s − off nF β`):

    USN[r·mF + s] = W (U v a s)

computed as `sr2lakptUwE` (ModSr2LayAffineKindRamFrPtsUw) with `ls = a / 2^(US+OS+FS) % labS`,
the frame digit address `FFix ls β = OffFF + ls·FFW + Σ_{i<β} FW i` (header 14, 20, block field
16), permutation digit `d = D(FFix)` reduced mod `nF!`, orientation digit `d' = D(FFix + 1 + q)`,
`EA = US + OS + off fS β`, `EV = UT + OT + off fT β`, and the slot tables of the fixed masks
`fM`. Math: `sr2lakptU_math`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

section Tabs

variable (lay : Sr2lakLay)

/-- The fixed slot tables. -/
def sr2lakptUMT : List ℕ := sr2lakptUwMT lay (·.nF) (·.fM)
def sr2lakptUOT : List ℕ := sr2lakptUwOT lay (·.nF) (·.fM)
def sr2lakptUFT : List ℕ := sr2lakptUwFT lay (·.nF)
def sr2lakptUPD : ℕ := sr2lakptUwPD lay (·.nF)
def sr2lakptUPQ : ℕ := sr2lakptUwPQ lay (·.nF)

/-- The table constant of the word bound. -/
def sr2lakptUK : ℕ :=
  (sr2lakptUMT lay).sum + (sr2lakptUOT lay).sum + (sr2lakptUMT lay).length +
    (sr2lakptUOT lay).length + (sr2lakptUFT lay).sum + (sr2lakptUFT lay).length +
    sr2lakptUPD lay + sr2lakptUPQ lay + lay.nTy

end Tabs

/-! ## 1. The math -/

section Math

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2lakptU_perm_mod (n d q : ℕ) : sr2lagPerm n (d % Nat.factorial n) q = sr2lagPerm n d q := by
  unfold sr2lagPerm; rw [Nat.mod_mod]

theorem sr2lakptU_bpos (b : Bool) : (0 < sr2lakptB b) ↔ b = true := by
  cases b <;> simp [sr2lakptB]

/-- **The `U` site number** as the word sum. -/
theorem sr2lakptU_math (v a s : ℕ) (hs : s < lay.mF)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) :
    sr2lakptW (sr2lagU φ v a ⟨s, hs⟩) =
      ∑ j ∈ range 17, sr2lakptUwS (sr2lakptUMT lay) (sr2lakptUOT lay) a v
        (lay.US + lay.OS + lay.off (·.fS) (sr2lakptSB lay (·.nF) s))
        (lay.UT + lay.OT + lay.off (·.fT) (sr2lakptSB lay (·.nF) s))
        (((lay.blkTy (sr2lakptSB lay (·.nF) s) * sr2lakptUPD lay +
            sr2lagD φ (sr2lagFFix lay (sr2lagLabS lay a) (sr2lakptSB lay (·.nF) s)) %
              Nat.factorial (lay.ty (sr2lakptSB lay (·.nF) s)).nF) * sr2lakptUPQ lay +
            (s - lay.off (·.nF) (sr2lakptSB lay (·.nF) s))) * 17)
        (sr2lagD φ (sr2lagFFix lay (sr2lagLabS lay a) (sr2lakptSB lay (·.nF) s) + 1 +
          (s - lay.off (·.nF) (sr2lakptSB lay (·.nF) s))) % 16)
        (sr2lagD φ (sr2lagFFix lay (sr2lagLabS lay a) (sr2lakptSB lay (·.nF) s) + 1 +
          (s - lay.off (·.nF) (sr2lakptSB lay (·.nF) s))) / 16 % 17) j := by
  obtain ⟨hβ, h1, h2⟩ := sr2lakpt_SB_spec lay (·.nF) hs
  have hFS := sr2lakpt_FS_SB (lay := lay) hs
  set β := sr2lakptSB lay (·.nF) s with hβd
  set q := s - lay.off (·.nF) β with hq
  set ls := sr2lagLabS lay a with hls
  set F := sr2lagFFix lay ls β with hF
  set d := sr2lagD φ F with hd
  set d' := sr2lagD φ (F + 1 + q) with hd'
  set j0 := lay.blkTy β with hj0
  have hj0T : j0 < lay.nTy := hty β hβ
  have hτ : lay.ty β = lay.tys j0 := rfl
  have hqn : q < (lay.tys j0).nF := by rw [← hτ]; omega
  have hx : d % Nat.factorial (lay.tys j0).nF < Nat.factorial (lay.tys j0).nF :=
    Nat.mod_lt _ (Nat.factorial_pos _)
  have hPD := sr2lakptUw_PD_ge lay (·.nF) hj0T
  have hPQ := sr2lakptUw_PQ_ge lay (·.nF) hj0T
  have hU : sr2lagU φ v a ⟨s, hs⟩ = srAff17ActWord (sr2lagAff d')
      (sr2lagPhysF lay v a β (sr2lagFSlot φ ls β q)) := by
    unfold sr2lagU; rw [hFS]; rfl
  rw [hU]
  unfold sr2lagPhysF
  rw [sr2lakptUw_word]
  refine sum_congr rfl fun j hj => ?_
  have hJ : sr2lakptUwIv d' j < 17 := Nat.mod_lt _ (by norm_num)
  have hidx : ((j0 * sr2lakptUPD lay + d % Nat.factorial (lay.ty β).nF) * sr2lakptUPQ lay + q) * 17 +
      sr2lakptUwJ (d' % 16) (d' / 16 % 17) j =
      ((j0 * sr2lakptUwPD lay (·.nF) + d % Nat.factorial (lay.tys j0).nF) *
        sr2lakptUwPQ lay (·.nF) + q) * 17 + sr2lakptUwIv d' j := rfl
  have hSl : sr2lakptUwSl lay (·.nF) j0 (d % Nat.factorial (lay.tys j0).nF) q =
      sr2lagFSlot φ ls β q := by
    unfold sr2lakptUwSl sr2lagFSlot; rw [sr2lakptU_perm_mod]; rfl
  have eM : (sr2lakptUMT lay).getD (((j0 * sr2lakptUPD lay + d % Nat.factorial (lay.ty β).nF) *
      sr2lakptUPQ lay + q) * 17 + sr2lakptUwJ (d' % 16) (d' / 16 % 17) j) 0 =
      sr2lakptB (((lay.ty β).fM.getD (sr2lagFSlot φ ls β q) 0).testBit (sr2lakptUwIv d' j)) := by
    rw [hidx]; unfold sr2lakptUMT sr2lakptUwMT
    rw [sr2lakpt_t4_get _ hj0T (lt_of_lt_of_le hx hPD) (lt_of_lt_of_le hqn hPQ) hJ, hSl]
    try rfl
  have eO : (sr2lakptUOT lay).getD (((j0 * sr2lakptUPD lay + d % Nat.factorial (lay.ty β).nF) *
      sr2lakptUPQ lay + q) * 17 + sr2lakptUwJ (d' % 16) (d' / 16 % 17) j) 0 =
      (if ((lay.ty β).fM.getD (sr2lagFSlot φ ls β q) 0).testBit (sr2lakptUwIv d' j) then
        sr2lagSlotS (lay.ty β).fM (sr2lagFSlot φ ls β q) +
          sr2lagSRank ((lay.ty β).fM.getD (sr2lagFSlot φ ls β q) 0) (sr2lakptUwIv d' j)
      else sr2lagSlotT (lay.ty β).fM (sr2lagFSlot φ ls β q) +
        (sr2lakptUwIv d' j -
          sr2lagSRank ((lay.ty β).fM.getD (sr2lagFSlot φ ls β q) 0) (sr2lakptUwIv d' j))) := by
    rw [hidx]; unfold sr2lakptUOT sr2lakptUwOT
    rw [sr2lakpt_t4_get _ hj0T (lt_of_lt_of_le hx hPD) (lt_of_lt_of_le hqn hPQ) hJ, hSl]
    try rfl
  unfold sr2lakptUwS
  rw [eM, eO]
  simp only [sr2lakptU_bpos, sr2lakptUw_J]
  unfold sr2lagFSb sr2lagFTb sr2lagBit
  split_ifs with hb
  · rw [sr2lakptUw_bit]; ac_rfl
  · rw [sr2lakptUw_bit]; ac_rfl

end Math

/-! ## 2. The expression -/

/-- Levels from 16: `16 x = d % nF!`, `17 t = d' % 16`, `18 b = d' / 16 % 17`, `19 EA`, `20 EV`,
`21 B0`, then the word. -/
def sr2lakptUE3 (lay : Sr2lakLay) : Sr2lnkrexE :=
  lett (sr2lnkrexmLmd 16 (ld (v 14)) (tab (sr2lakptUFT lay) (v 11))) <|
  lett (sr2lnkrexmLmd 17 (v 15) (c 16)) <|
  lett (sr2lnkrexmLmd 18 (sr2lnkrexmLdiv 18 (v 15) (c 16)) (c 17)) <|
  lett (add (add (ld (add (v 7) (c 21))) (ld (add (v 7) (c 22)))) (ld (add (v 10) (c 12)))) <|
  lett (add (add (ld (add (v 7) (c 24))) (ld (add (v 7) (c 25)))) (ld (add (v 10) (c 14)))) <|
  lett (mul (add (mul (add (mul (v 11) (c (sr2lakptUPD lay))) (v 16)) (c (sr2lakptUPQ lay))) (v 12))
    (c 17)) <|
  sr2lakptUwE 22 (sr2lakptUMT lay) (sr2lakptUOT lay) 6 5 19 20 21 17 18

/-- Levels 13–15: `13 ls`, `14` the address `FR + FFix ls β`, `15 d'`. -/
def sr2lakptUE2 (lay : Sr2lakLay) : Sr2lnkrexE :=
  lett (sr2lnkrexmLmd 13 (sr2lakptUwDv 13 (v 6)
      (add (add (ld (add (v 7) (c 21))) (ld (add (v 7) (c 22)))) (ld (add (v 7) (c 23)))))
    (ld (add (v 7) (c 18)))) <|
  lett (add (add (v 8) (ld (add (v 7) (c 14)))) (add (mul (v 13) (ld (add (v 7) (c 20))))
    (ld (add (v 10) (c 16))))) <|
  lett (ld (add (add (v 14) (c 1)) (v 12))) <|
  sr2lakptUE3 lay

/-- **The `U` site-number expression** (env `[nc, OUT, PB, CTX, s]`): `5 v`, `6 a`, `7 LAY`, `8 FR`,
`9 β`, `10` block record, `11 τ`, `12 q`. -/
def sr2lakptUE (lay : Sr2lakLay) : Sr2lnkrexE :=
  lett (ld (add (v 3) (c 0))) <|
  lett (ld (add (v 3) (c 1))) <|
  lett (ld (add (v 3) (c 2))) <|
  lett (ld (add (v 3) (c 3))) <|
  lett (ld (add (ld (add (v 3) (c 5))) (v 4))) <|
  lett (add (v 7) (add (c 28) (mul (c 18) (v 9)))) <|
  lett (ld (v 10)) <|
  lett (sub (v 4) (ld (add (v 10) (c 1)))) <|
  sr2lakptUE2 lay

set_option maxHeartbeats 2000000 in
theorem sr2lakptU_dep (lay : Sr2lakLay) : 5 + sr2lnkrexDep (sr2lakptUE lay) ≤ 60 := by
  unfold sr2lakptUE sr2lakptUE2 sr2lakptUE3 sr2lakptUwE sr2lakptUwBd sr2lakptUwBit sr2lakptUwDv
    sr2lnkrexmLmd sr2lnkrexmLdiv
  simp only [sr2lnkrexDep]
  decide

/-- Time of the expression (`B` bounds every number). -/
def sr2lakptUT (lay : Sr2lakLay) (B : ℕ) : ℕ :=
  20000 + 10 * sr2lnkrexmLdT B B + 2 * sr2lakptUwDT B + 15 * sr2lakptUK lay +
    sr2lakptUwT B (sr2lakptUMT lay).length (sr2lakptUOT lay).length

/-! ## 3. The value of the expression -/

theorem sr2lakptU_rdc {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {k X e y : ℕ}
    (hk : k < env.length) (hX : env.getD k 0 = X) (hν : ν (X + e) = (y : ℤ)) (hS : X + e < S)
    (hP : X + e < PB) (hW1 : ((X + e : ℕ) : ℤ) ≤ W) (hW2 : (y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (ld (add (v k) (c e))) env y 60 :=
  (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat hk hX
    (le_trans (by exact_mod_cast Nat.le_add_right X e) hW1))
    (Sr2lnkrexG.c (le_trans (by exact_mod_cast Nat.le_add_left e X) hW1)) hW1) hS (Or.inl hP) hν
    hW2).mono (by norm_num)

theorem sr2lakptU_K (lay : Sr2lakLay) :
    (sr2lakptUMT lay).sum + (sr2lakptUOT lay).sum + (sr2lakptUMT lay).length +
      (sr2lakptUOT lay).length ≤ sr2lakptUK lay := by
  unfold sr2lakptUK; omega

theorem sr2lakptU_B0 (lay : Sr2lakLay) {j x q : ℕ} (hj : j < lay.nTy) (hx : x < sr2lakptUPD lay)
    (hq : q < sr2lakptUPQ lay) : ((j * sr2lakptUPD lay + x) * sr2lakptUPQ lay + q) * 17 + 16 <
      (sr2lakptUMT lay).length := by
  unfold sr2lakptUMT sr2lakptUwMT
  rw [sr2lakpt_t4_len]
  exact sr2lakpt_t4_idx hj hx hq (by norm_num)

/-- Time of the levels from 16. -/
def sr2lakptUT3 (lay : Sr2lakLay) (B : ℕ) : ℕ :=
  5000 + 5 * sr2lnkrexmLdT B B + 15 * sr2lakptUK lay +
    sr2lakptUwT B (sr2lakptUMT lay).length (sr2lakptUOT lay).length

section Val

variable {lay : Sr2lakLay} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem sr2lakptU_g3 {nc OUT CTX s vv a LAY FR β q ls FF d' dd B : ℕ}
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hβ : β < lay.nB) (hτT : lay.blkTy β < lay.nTy)
    (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S) (h300 : 300 ≤ B)
    (hUK : sr2lakptUK lay ≤ B)
    (hFF : ν FF = (dd : ℤ)) (hFFP : FF < PB) (hddB : dd ≤ B) (hd'B : d' ≤ B)
    (hvB : vv ≤ B) (haB : a ≤ B) (hq : q < (lay.ty β).nF)
    (hEA : lay.US + lay.OS + lay.off (·.fS) β ≤ B) (hEV : lay.UT + lay.OT + lay.off (·.fT) β ≤ B)
    (hW : ((S + 64 * B + 2 ^ 18 + sr2lakptUK lay + 1000 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptUE3 lay)
      [nc, OUT, PB, CTX, s, vv, a, LAY, FR, β, LAY + (28 + 18 * β), lay.blkTy β, q, ls, FF, d']
      (∑ j ∈ range 17, sr2lakptUwS (sr2lakptUMT lay) (sr2lakptUOT lay) a vv
        (lay.US + lay.OS + lay.off (·.fS) β) (lay.UT + lay.OT + lay.off (·.fT) β)
        (((lay.blkTy β * sr2lakptUPD lay + dd % Nat.factorial (lay.ty β).nF) * sr2lakptUPQ lay + q) * 17)
        (d' % 16) (d' / 16 % 17) j)
      (sr2lakptUT3 lay B) := by
  have hWn : ∀ x : ℕ, x ≤ S + 64 * B + 2 ^ 18 + sr2lakptUK lay + 1000 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hK := sr2lakptU_K lay
  have hnT : lay.nTy ≤ sr2lakptUK lay := by unfold sr2lakptUK; omega
  have rH : ∀ e < 28, ν (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) := fun e he =>
    sr2lakqk_seg_hdr hlay he
  have rB : ∀ e < 18, ν (LAY + (28 + 18 * β) + e) = (((sr2lakqBlk lay β).getD e 0 : ℕ) : ℤ) :=
    fun e he => by rw [show LAY + (28 + 18 * β) + e = LAY + (28 + 18 * β + e) by omega]
                   exact sr2lakqk_seg_blk hlay hβ he
  have hβB : LAY + (28 + 18 * β) + 18 ≤ PB := by omega
  set τ := lay.blkTy β with hτd
  have hFT : (sr2lakptUFT lay).getD τ 0 = Nat.factorial (lay.ty β).nF :=
    sr2lakpt_tab_get lay (fun t => Nat.factorial t.nF) hτT
  have hFTs : Nat.factorial (lay.ty β).nF ≤ (sr2lakptUFT lay).sum := by
    rw [← hFT]
    rcases Nat.lt_or_ge τ (sr2lakptUFT lay).length with h | h
    · rw [List.getD_eq_getElem _ _ h]; exact sr2lakpt_le_lsum (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ h]; omega
  have hFK : (sr2lakptUFT lay).sum + (sr2lakptUFT lay).length ≤ sr2lakptUK lay := by
    unfold sr2lakptUK; omega
  have hf1 : 1 ≤ Nat.factorial (lay.ty β).nF := Nat.factorial_pos _
  -- level 16: x
  set e16 : List ℕ :=
    [nc, OUT, PB, CTX, s, vv, a, LAY, FR, β, LAY + (28 + 18 * β), τ, q, ls, FF, d'] with he16
  have Gd := Sr2lnkrexG.ldv (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := e16) (k := 14) (y := FF) (by simp [he16]) (by simp [he16]) (hWn FF (by omega)))
    (by omega) (Or.inl hFFP) hFF (hWn dd (by omega))
  have GF := Sr2lnkrexG.tab (l := sr2lakptUFT lay) (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB)
    (D := D) (ν := ν) (env := e16 ++ [dd]) (k := 11) (y := τ) (by simp [he16]) (by simp [he16])
    (hWn τ (by omega)))
    (fun y hy => hWn y (by have := sr2lakpt_le_lsum hy; omega)) (hWn _ (by omega))
  rw [hFT] at GF
  have Gx := Sr2lnkrexG.lmd (ℓ := 16) (by simp [he16]) Gd GF hf1 (hWn _ (by omega))
  set x := dd % Nat.factorial (lay.ty β).nF with hxd
  have hxl : x < Nat.factorial (lay.ty β).nF := Nat.mod_lt _ hf1
  -- level 17: t
  set e17 := e16 ++ [x] with he17
  have Gt := Sr2lnkrexG.lmd (ℓ := 17) (b := c 16) (y := 16) (by simp [he17, he16])
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e17) (k := 15) (y := d')
      (by simp [he17, he16]) (by simp [he17, he16])
      (hWn d' (by omega))) (Sr2lnkrexG.c (hWn 16 (by omega))) (by norm_num)
    (hWn (16 * (d' + 16 + 2)) (by omega))
  -- level 18: b
  set e18 := e17 ++ [d' % 16] with he18
  have Gq := Sr2lnkrexG.ldiv (ℓ := 18) (b := c 16) (y := 16) (by simp [he18, he17, he16])
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e18) (k := 15) (y := d')
      (by simp [he18, he17, he16]) (by simp [he18, he17, he16])
      (hWn d' (by omega))) (Sr2lnkrexG.c (hWn 16 (by omega))) (by norm_num)
    (hWn (16 * (d' + 16 + 2)) (by omega))
  have hq16 : d' / 16 ≤ d' := Nat.div_le_self _ _
  have Gb := Sr2lnkrexG.lmd (ℓ := 18) (b := c 17) (y := 17) (by simp [he18, he17, he16]) Gq
    (Sr2lnkrexG.c (hWn 17 (by omega))) (by norm_num) (hWn (16 * (d' / 16 + 17 + 2)) (by omega))
  -- levels 19, 20: EA, EV
  set e19 := e18 ++ [d' / 16 % 17] with he19
  have rd19 : ∀ (env : List ℕ) (k X e y : ℕ), k < env.length → env.getD k 0 = X →
      ν (X + e) = (y : ℤ) → X + e < PB → y ≤ B →
      Sr2lnkrexG W S PB D ν (ld (add (v k) (c e))) env y 60 :=
    fun env k X e y hk hX hν hP hy => sr2lakptU_rdc hk hX hν (by omega) hP
      (hWn _ (by omega)) (hWn y (by omega))
  have hoS : lay.off (·.fS) β ≤ B := by omega
  have hoT : lay.off (·.fT) β ≤ B := by omega
  have GEA := Sr2lnkrexG.add (Sr2lnkrexG.add
    (rd19 e19 7 LAY 21 lay.US (by simp [he19, he18, he17, he16]) (by simp [he19, he18, he17, he16])
      (by rw [rH 21 (by norm_num)]; rfl) (by omega) (by omega))
    (rd19 e19 7 LAY 22 lay.OS (by simp [he19, he18, he17, he16]) (by simp [he19, he18, he17, he16])
      (by rw [rH 22 (by norm_num)]; rfl) (by omega) (by omega)) (hWn _ (by omega)))
    (rd19 e19 10 (LAY + (28 + 18 * β)) 12 (lay.off (·.fS) β) (by simp [he19, he18, he17, he16])
      (by simp [he19, he18, he17, he16]) (by rw [rB 12 (by norm_num)]; rfl) (by omega) hoS)
    (hWn _ (by omega))
  set e20 := e19 ++ [lay.US + lay.OS + lay.off (·.fS) β] with he20
  have GEV := Sr2lnkrexG.add (Sr2lnkrexG.add
    (rd19 e20 7 LAY 24 lay.UT (by simp [he20, he19, he18, he17, he16])
      (by simp [he20, he19, he18, he17, he16]) (by rw [rH 24 (by norm_num)]; rfl) (by omega) (by omega))
    (rd19 e20 7 LAY 25 lay.OT (by simp [he20, he19, he18, he17, he16])
      (by simp [he20, he19, he18, he17, he16]) (by rw [rH 25 (by norm_num)]; rfl) (by omega) (by omega))
    (hWn _ (by omega)))
    (rd19 e20 10 (LAY + (28 + 18 * β)) 14 (lay.off (·.fT) β) (by simp [he20, he19, he18, he17, he16])
      (by simp [he20, he19, he18, he17, he16]) (by rw [rB 14 (by norm_num)]; rfl) (by omega) hoT)
    (hWn _ (by omega))
  -- level 21: B0
  set e21 := e20 ++ [lay.UT + lay.OT + lay.off (·.fT) β] with he21
  have hPD := sr2lakptUw_PD_ge lay (·.nF) hτT
  have hPQ := sr2lakptUw_PQ_ge lay (·.nF) hτT
  have hB0 := sr2lakptU_B0 lay hτT (lt_of_lt_of_le hxl hPD) (lt_of_lt_of_le hq hPQ)
  set B0 := ((τ * sr2lakptUPD lay + x) * sr2lakptUPQ lay + q) * 17 with hB0d
  have hPQ1 : 1 ≤ sr2lakptUPQ lay := by
    have h := lt_of_lt_of_le hq hPQ
    show 1 ≤ sr2lakptUwPQ lay (·.nF); omega
  have hm1 : τ * sr2lakptUPD lay ≤ B0 := by
    have : τ * sr2lakptUPD lay + x ≤ (τ * sr2lakptUPD lay + x) * sr2lakptUPQ lay :=
      Nat.le_mul_of_pos_right _ hPQ1
    omega
  have hm2 : (τ * sr2lakptUPD lay + x) * sr2lakptUPQ lay ≤ B0 := by omega
  have hPDB : sr2lakptUPD lay ≤ B := by unfold sr2lakptUK at hUK; omega
  have hPQB : sr2lakptUPQ lay ≤ B := by unfold sr2lakptUK at hUK; omega
  have vv' : ∀ (k y : ℕ), k < e21.length → e21.getD k 0 = y → y ≤ B →
      Sr2lnkrexG W S PB D ν (v k) e21 y 15 :=
    fun k y hk hy hyB => Sr2lnkrexG.vat hk hy (hWn y (by omega))
  have GB0 := Sr2lnkrexG.mul (Sr2lnkrexG.add (Sr2lnkrexG.mul (Sr2lnkrexG.add (Sr2lnkrexG.mul
    (vv' 11 τ (by simp [he21, he20, he19, he18, he17, he16]) (by simp [he21, he20, he19, he18, he17, he16]) (by omega))
    (Sr2lnkrexG.c (hWn (sr2lakptUPD lay) (by omega))) (hWn _ (by omega)))
    (vv' 16 x (by simp [he21, he20, he19, he18, he17, he16]) (by simp [he21, he20, he19, he18, he17, he16]) (by omega))
    (hWn _ (by omega)))
    (Sr2lnkrexG.c (hWn (sr2lakptUPQ lay) (by omega))) (hWn _ (by omega)))
    (vv' 12 q (by simp [he21, he20, he19, he18, he17, he16]) (by simp [he21, he20, he19, he18, he17, he16]) (by omega))
    (hWn _ (by omega))) (Sr2lnkrexG.c (hWn 17 (by omega))) (hWn _ (by omega))
  -- the word
  set e22 := e21 ++ [B0] with he22
  have GW := Sr2lnkrexG.uwE (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e22) (ℓ := 22)
    (lM := sr2lakptUMT lay) (lO := sr2lakptUOT lay) (A := a) (V := vv)
    (EA := lay.US + lay.OS + lay.off (·.fS) β) (EV := lay.UT + lay.OT + lay.off (·.fT) β)
    (B0 := B0) (t := d' % 16) (b := d' / 16 % 17) (B := B) (ka := 6) (kv := 5) (kEA := 19)
    (kEV := 20) (kB0 := 21) (kt := 17) (kb := 18)
    (by simp [he22, he21, he20, he19, he18, he17, he16]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [he22, he21, he20, he19, he18, he17, he16]) (by simp [he22, he21, he20, he19, he18, he17, he16])
    (by simp [he22, he21, he20, he19, he18, he17, he16]) (by simp [he22, he21, he20, he19, he18, he17, he16])
    (by simp [he22, he21, he20, he19, he18, he17, he16]) (by simp [he22, he21, he20, he19, he18, he17, he16])
    (by simp [he22, he21, he20, he19, he18, he17, he16])
    haB hvB hEA hEV (by omega) (by omega) (by omega) (by omega) (hWn _ (by omega))
  have G := Sr2lnkrexG.lett Gx (Sr2lnkrexG.lett Gt (Sr2lnkrexG.lett Gb (Sr2lnkrexG.lett GEA
    (Sr2lnkrexG.lett GEV (Sr2lnkrexG.lett GB0 GW)))))
  refine G.mono ?_
  have l1 := sr2lnkrexm_ldT_mono (x := dd) (y := Nat.factorial (lay.ty β).nF) (X := B) (Y := B)
    hddB (by omega)
  have l2 := sr2lnkrexm_ldT_mono (x := d') (y := 16) (X := B) (Y := B) hd'B (by omega)
  have l3 := sr2lnkrexm_ldT_mono (x := d' / 16) (y := 17) (X := B) (Y := B) (by omega) (by omega)
  have hFL : (sr2lakptUFT lay).length ≤ sr2lakptUK lay := by unfold sr2lakptUK; omega
  unfold sr2lakptUT3
  omega

end Val

theorem sr2lakptU_ffix (lay : Sr2lakLay) {ls β q : ℕ} (hls : ls < lay.labS) (hβ : β < lay.nB)
    (hq : q < (lay.ty β).nF) : sr2lagFFix lay ls β + 1 + q < sr2lagND lay := by
  have h1 : ∑ i ∈ range β, sr2lagFW lay i + sr2lagFW lay β ≤ sr2lagFFW lay := by
    rw [← sum_range_succ]; unfold sr2lagFFW
    exact sum_le_sum_of_subset (range_subset_range.2 (by omega))
  have h2 : ls * sr2lagFFW lay + sr2lagFFW lay ≤ lay.labS * sr2lagFFW lay := by
    have := Nat.mul_le_mul_right (sr2lagFFW lay) (show ls + 1 ≤ lay.labS by omega)
    rw [Nat.add_mul, one_mul] at this; exact this
  have h3 : sr2lagFW lay β = 1 + (lay.ty β).nF := rfl
  unfold sr2lagFFix sr2lagND sr2lagOffOF
  omega

/-- Time of the levels from 13. -/
def sr2lakptUT2 (lay : Sr2lakLay) (B : ℕ) : ℕ :=
  2000 + sr2lakptUwDT B + sr2lnkrexmLdT B B + sr2lakptUT3 lay B

section Val2

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem sr2lakptU_g2 {nc OUT CTX s vv a LAY FR β q B : ℕ}
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hβ : β < lay.nB) (hτT : lay.blkTy β < lay.nTy)
    (hfr : ∀ i < sr2lagND lay, ν (FR + i) = (sr2lagD φ i : ℤ)) (hFP : FR + sr2lagND lay ≤ PB)
    (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S) (h300 : 300 ≤ B) (hND : sr2lagND lay + lay.nB + lay.mF ≤ B)
    (hUK : sr2lakptUK lay ≤ B) (hlab : lay.labS ≤ B) (hrad : sr2lagRad lay ≤ B)
    (hvB : vv ≤ B) (haB : a ≤ B) (hq : q < (lay.ty β).nF)
    (hEA : lay.US + lay.OS + lay.FS ≤ B) (hEV : lay.UT + lay.OT + lay.FT ≤ B)
    (hW : ((S + 64 * B + 2 ^ 18 + sr2lakptUK lay + 1000 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptUE2 lay)
      [nc, OUT, PB, CTX, s, vv, a, LAY, FR, β, LAY + (28 + 18 * β), lay.blkTy β, q]
      (∑ j ∈ range 17, sr2lakptUwS (sr2lakptUMT lay) (sr2lakptUOT lay) a vv
        (lay.US + lay.OS + lay.off (·.fS) β) (lay.UT + lay.OT + lay.off (·.fT) β)
        (((lay.blkTy β * sr2lakptUPD lay + sr2lagD φ (sr2lagFFix lay (sr2lagLabS lay a) β) %
          Nat.factorial (lay.ty β).nF) * sr2lakptUPQ lay + q) * 17)
        (sr2lagD φ (sr2lagFFix lay (sr2lagLabS lay a) β + 1 + q) % 16)
        (sr2lagD φ (sr2lagFFix lay (sr2lagLabS lay a) β + 1 + q) / 16 % 17) j)
      (sr2lakptUT2 lay B) := by
  have hWn : ∀ x : ℕ, x ≤ S + 64 * B + 2 ^ 18 + sr2lakptUK lay + 1000 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have rH : ∀ e < 28, ν (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) := fun e he =>
    sr2lakqk_seg_hdr hlay he
  have rB : ∀ e < 18, ν (LAY + (28 + 18 * β) + e) = (((sr2lakqBlk lay β).getD e 0 : ℕ) : ℤ) :=
    fun e he => by rw [show LAY + (28 + 18 * β) + e = LAY + (28 + 18 * β + e) by omega]
                   exact sr2lakqk_seg_blk hlay hβ he
  have rd : ∀ (env : List ℕ) (k X e y : ℕ), k < env.length → env.getD k 0 = X →
      ν (X + e) = (y : ℤ) → X + e < PB → y ≤ B →
      Sr2lnkrexG W S PB D ν (ld (add (v k) (c e))) env y 60 :=
    fun env k X e y hk hX hν hP hy => sr2lakptU_rdc hk hX hν (by omega) hP
      (hWn _ (by omega)) (hWn y (by omega))
  set τ := lay.blkTy β with hτd
  set e13 : List ℕ := [nc, OUT, PB, CTX, s, vv, a, LAY, FR, β, LAY + (28 + 18 * β), τ, q] with he13
  -- level 13: ls
  have hFSB : lay.FS ≤ B := by omega
  have GK := Sr2lnkrexG.add (Sr2lnkrexG.add
    (rd (e13 ++ [a]) 7 LAY 21 lay.US (by simp [he13]) (by simp [he13])
      (by rw [rH 21 (by norm_num)]; rfl) (by omega) (by omega))
    (rd (e13 ++ [a]) 7 LAY 22 lay.OS (by simp [he13]) (by simp [he13])
      (by rw [rH 22 (by norm_num)]; rfl) (by omega) (by omega)) (hWn _ (by omega)))
    (rd (e13 ++ [a]) 7 LAY 23 lay.FS (by simp [he13]) (by simp [he13])
      (by rw [rH 23 (by norm_num)]; rfl) (by omega) hFSB) (hWn _ (by omega))
  have Gdv := Sr2lnkrexG.uwDv (ℓ := 13) (B := B) (by simp [he13])
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e13) (k := 6) (y := a)
      (by simp [he13]) (by simp [he13]) (hWn a (by omega))) GK haB (by omega) (hWn _ (by omega))
  have hdvB : a / 2 ^ (lay.US + lay.OS + lay.FS) ≤ B := le_trans (Nat.div_le_self _ _) haB
  have hlab1 : 1 ≤ lay.labS := Nat.one_le_iff_ne_zero.2 (by unfold Sr2lakLay.labS; positivity)
  have Glab := rd (e13 ++ [a / 2 ^ (lay.US + lay.OS + lay.FS)]) 7 LAY 18 lay.labS (by simp [he13])
    (by simp [he13]) (by rw [rH 18 (by norm_num)]; rfl) (by omega) hlab
  have Gls := Sr2lnkrexG.lmd (ℓ := 13) (by simp [he13]) Gdv Glab hlab1
    (hWn (16 * (a / 2 ^ (lay.US + lay.OS + lay.FS) + lay.labS + 2)) (by omega))
  have hls : a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS = sr2lagLabS lay a := by
    unfold sr2lagLabS; rw [← pow_add, ← pow_add]
  rw [hls] at Gls
  set ls := sr2lagLabS lay a with hlsd
  have hlsl : ls < lay.labS := by rw [← hls]; exact Nat.mod_lt _ (by omega)
  -- level 14: the frame address
  have hfx := sr2lakptU_ffix lay hlsl hβ hq
  set F := sr2lagFFix lay ls β with hFd
  set e14 := e13 ++ [ls] with he14
  have hsF : ls * sr2lagFFW lay + ∑ i ∈ range β, sr2lagFW lay i ≤ F := by
    rw [hFd]; unfold sr2lagFFix; omega
  have hmF : ls * sr2lagFFW lay ≤ F := by omega
  have hOFF : sr2lagOffFF lay ≤ F := by rw [hFd]; unfold sr2lagFFix; omega
  have hFFW : sr2lagFFW lay ≤ B := by
    have : sr2lagFFW lay ≤ sr2lagND lay := by
      have h2 : sr2lagFFW lay ≤ lay.labS * sr2lagFFW lay := Nat.le_mul_of_pos_left _ hlab1
      unfold sr2lagND sr2lagOffOF; omega
    omega
  have GA := Sr2lnkrexG.add (Sr2lnkrexG.add
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e14) (k := 8) (y := FR)
      (by simp [he14, he13]) (by simp [he14, he13]) (hWn FR (by omega)))
    (rd e14 7 LAY 14 (sr2lagOffFF lay) (by simp [he14, he13]) (by simp [he14, he13])
      (by rw [rH 14 (by norm_num)]; rfl) (by omega) (by omega)) (hWn _ (by omega)))
    (Sr2lnkrexG.add (Sr2lnkrexG.mul
      (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e14) (k := 13) (y := ls)
        (by simp [he14, he13]) (by simp [he14, he13]) (hWn ls (by omega)))
      (rd e14 7 LAY 20 (sr2lagFFW lay) (by simp [he14, he13]) (by simp [he14, he13])
        (by rw [rH 20 (by norm_num)]; rfl) (by omega) hFFW) (hWn _ (by omega)))
      (rd e14 10 (LAY + (28 + 18 * β)) 16 (∑ i ∈ range β, sr2lagFW lay i) (by simp [he14, he13])
        (by simp [he14, he13]) (by rw [rB 16 (by norm_num)]; rfl) (by omega) (by omega))
      (hWn _ (by omega))) (hWn (FR + sr2lagOffFF lay + (ls * sr2lagFFW lay +
        ∑ i ∈ range β, sr2lagFW lay i)) (by omega))
  have eF : FR + sr2lagOffFF lay + (ls * sr2lagFFW lay + ∑ i ∈ range β, sr2lagFW lay i) = FR + F := by
    rw [hFd]; unfold sr2lagFFix; omega
  rw [eF] at GA
  -- level 15: d'
  set e15 := e14 ++ [FR + F] with he15
  have hd'R := sr2lakpt_D_lt φ (F + 1 + q)
  have Gd' := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.add
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e15) (k := 14)
      (y := FR + F) (by simp [he15, he14, he13]) (by simp [he15, he14, he13]) (hWn _ (by omega)))
    (Sr2lnkrexG.c (hWn 1 (by omega))) (hWn _ (by omega)))
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e15) (k := 12) (y := q)
      (by simp [he15, he14, he13]) (by simp [he15, he14, he13]) (hWn q (by omega)))
    (hWn _ (by omega))) (by omega) (Or.inl (by omega))
    (by rw [show FR + F + 1 + q = FR + (F + 1 + q) by omega]; exact hfr _ hfx)
    (hWn _ (by omega))
  have G3 := sr2lakptU_g3 (nc := nc) (OUT := OUT) (CTX := CTX) (s := s) (FR := FR) (ls := ls)
    (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (B := B)
    hlay hβ hτT hLP hPS h300 hUK (hfr F (by omega)) (by omega)
    (le_trans (sr2lakpt_D_lt φ F).le hrad) (le_trans hd'R.le hrad) hvB haB hq
    (le_trans (by have := sr2lakpt_off_mono lay (·.fS) hβ.le; unfold Sr2lakLay.FS Sr2lakLay.tot at *
                  omega) hEA)
    (le_trans (by have := sr2lakpt_off_mono lay (·.fT) hβ.le; unfold Sr2lakLay.FT Sr2lakLay.tot at *
                  omega) hEV) hW
  have G := Sr2lnkrexG.lett Gls (Sr2lnkrexG.lett GA (Sr2lnkrexG.lett Gd' G3))
  refine G.mono ?_
  have := sr2lnkrexm_ldT_mono (x := a / 2 ^ (lay.US + lay.OS + lay.FS)) (y := lay.labS) (X := B)
    (Y := B) hdvB hlab
  unfold sr2lakptUT2
  omega

end Val2

section Val1

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **The value of the `U` site-number expression.** -/
theorem sr2lakptU_val {nc OUT CTX s l₁ l₂ LAY FR SBF B : ℕ} (hs : s < lay.mF)
    (hC0 : ν CTX = (l₁ : ℤ)) (hC1 : ν (CTX + 1) = (l₂ : ℤ)) (hC2 : ν (CTX + 2) = (LAY : ℤ))
    (hC3 : ν (CTX + 3) = (FR : ℤ)) (hC5 : ν (CTX + 5) = (SBF : ℤ))
    (hlay : Seg ν LAY (sr2lakqLay lay))
    (hfr : ∀ i < sr2lagND lay, ν (FR + i) = (sr2lagD φ i : ℤ))
    (hsbf : ∀ s' < lay.mF, ν (SBF + s') = (sr2lakptSB lay (·.nF) s' : ℤ))
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hCP : CTX + 40 ≤ PB) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hFP : FR + sr2lagND lay ≤ PB)
    (hSP : SBF + lay.mF ≤ PB) (hPS : PB ≤ S) (h300 : 300 ≤ B) (hND : sr2lagND lay + lay.nB + lay.mF ≤ B)
    (hUK : sr2lakptUK lay ≤ B) (hlab : lay.labS ≤ B) (hrad : sr2lagRad lay ≤ B)
    (hl1 : l₁ ≤ B) (hl2 : l₂ ≤ B)
    (hEA : lay.US + lay.OS + lay.FS ≤ B) (hEV : lay.UT + lay.OT + lay.FT ≤ B)
    (hW : ((S + 64 * B + 2 ^ 18 + sr2lakptUK lay + 1000 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptUE lay) [nc, OUT, PB, CTX, s]
      (sr2lakptW (sr2lagU φ l₁ l₂ ⟨s, hs⟩)) (sr2lakptUT lay B) := by
  have hWn : ∀ x : ℕ, x ≤ S + 64 * B + 2 ^ 18 + sr2lakptUK lay + 1000 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  obtain ⟨hβ, h1, h2⟩ := sr2lakpt_SB_spec lay (·.nF) hs
  set β := sr2lakptSB lay (·.nF) s with hβd
  have hτT := hty β hβ
  have rd : ∀ (env : List ℕ) (k X e y : ℕ), k < env.length → env.getD k 0 = X →
      ν (X + e) = (y : ℤ) → X + e < PB → y ≤ S + B →
      Sr2lnkrexG W S PB D ν (ld (add (v k) (c e))) env y 60 :=
    fun env k X e y hk hX hν hP hy => sr2lakptU_rdc hk hX hν (by omega) hP
      (hWn _ (by omega)) (hWn y (by omega))
  set e5 : List ℕ := [nc, OUT, PB, CTX, s] with he5
  have G5 := rd e5 3 CTX 0 l₁ (by simp [he5]) (by simp [he5]) (by simpa using hC0) (by omega) (by omega)
  have G6 := rd (e5 ++ [l₁]) 3 CTX 1 l₂ (by simp [he5]) (by simp [he5]) hC1 (by omega) (by omega)
  have G7 := rd (e5 ++ [l₁] ++ [l₂]) 3 CTX 2 LAY (by simp [he5]) (by simp [he5]) hC2 (by omega)
    (by omega)
  have G8 := rd (e5 ++ [l₁] ++ [l₂] ++ [LAY]) 3 CTX 3 FR (by simp [he5]) (by simp [he5]) hC3
    (by omega) (by omega)
  set e9 := e5 ++ [l₁] ++ [l₂] ++ [LAY] ++ [FR] with he9
  have hβB : β ≤ B := by omega
  have G9 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (rd e9 3 CTX 5 SBF (by simp [he9, he5])
    (by simp [he9, he5]) hC5 (by omega) (by omega))
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e9) (k := 4) (y := s)
      (by simp [he9, he5]) (by simp [he9, he5]) (hWn s (by omega))) (hWn _ (by omega)))
    (by omega) (Or.inl (by omega)) (hsbf s hs) (hWn β (by omega))
  set e10 := e9 ++ [β] with he10
  have G10 := Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := e10) (k := 7) (y := LAY) (by simp [he10, he9, he5]) (by simp [he10, he9, he5])
      (hWn LAY (by omega)))
    (Sr2lnkrexG.add (Sr2lnkrexG.c (hWn 28 (by omega))) (Sr2lnkrexG.mul (Sr2lnkrexG.c (hWn 18 (by omega)))
      (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e10) (k := 9) (y := β)
        (by simp [he10, he9, he5]) (by simp [he10, he9, he5]) (hWn β (by omega))) (hWn _ (by omega)))
      (hWn _ (by omega))) (hWn _ (by omega))
  set e11 := e10 ++ [LAY + (28 + 18 * β)] with he11
  have rB : ∀ e < 18, ν (LAY + (28 + 18 * β) + e) = (((sr2lakqBlk lay β).getD e 0 : ℕ) : ℤ) :=
    fun e he => by rw [show LAY + (28 + 18 * β) + e = LAY + (28 + 18 * β + e) by omega]
                   exact sr2lakqk_seg_blk hlay hβ he
  have hnT : lay.nTy ≤ sr2lakptUK lay := by unfold sr2lakptUK; omega
  have G11 := Sr2lnkrexG.ldv (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := e11) (k := 10) (y := LAY + (28 + 18 * β)) (by simp [he11, he10, he9, he5])
      (by simp [he11, he10, he9, he5]) (hWn _ (by omega))) (by omega) (Or.inl (by omega))
    (by have := rB 0 (by norm_num); rw [Nat.add_zero] at this; rw [this]; rfl)
    (hWn (lay.blkTy β) (by omega))
  set e12 := e11 ++ [lay.blkTy β] with he12
  have hoff : lay.off (·.nF) β ≤ B := by omega
  have G12 := Sr2lnkrexG.sub (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := e12) (k := 4) (y := s) (by simp [he12, he11, he10, he9, he5])
      (by simp [he12, he11, he10, he9, he5]) (hWn s (by omega)))
    (rd e12 10 (LAY + (28 + 18 * β)) 1 (lay.off (·.nF) β) (by simp [he12, he11, he10, he9, he5])
      (by simp [he12, he11, he10, he9, he5]) (by rw [rB 1 (by norm_num)]; rfl) (by omega) (by omega))
  have G2 := sr2lakptU_g2 φ (nc := nc) (OUT := OUT) (CTX := CTX) (s := s) (vv := l₁) (a := l₂)
    (LAY := LAY) (FR := FR) (β := β) (q := s - lay.off (·.nF) β) (B := B) (W := W) (S := S)
    (PB := PB) (D := D) (ν := ν) hlay hβ hτT hfr hFP hLP hPS h300 hND hUK hlab hrad hl1 hl2
    (by omega) hEA hEV hW
  have G := Sr2lnkrexG.lett G5 (Sr2lnkrexG.lett G6 (Sr2lnkrexG.lett G7 (Sr2lnkrexG.lett G8
    (Sr2lnkrexG.lett G9 (Sr2lnkrexG.lett G10 (Sr2lnkrexG.lett G11 (Sr2lnkrexG.lett G12 G2)))))))
  rw [sr2lakptU_math φ l₁ l₂ s hs hty]
  refine G.mono ?_
  unfold sr2lakptUT sr2lakptUT2 sr2lakptUT3
  omega

end Val1

/-- The total value of the fill. -/
def sr2lakptUF (lay : Sr2lakLay) (φ : Sr2lakDig lay) (l₁ l₂ s : ℕ) : ℕ :=
  if h : s < lay.mF then sr2lakptW (sr2lagU φ l₁ l₂ ⟨s, h⟩) else 0

set_option maxHeartbeats 4000000 in
/-- **The `USN` fill.** -/
theorem sr2lakptU_fill {lay : Sr2lakLay} (φ : Sr2lakDig lay) {lim : Limits} {P : Program}
    {p iX iE iDiv iPow iLog d : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptUE lay)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {n1 n2 TAB PB CTX LAY FR SBF B : ℕ}
    (hC2 : μ (CTX + 2) = (LAY : ℤ)) (hC3 : μ (CTX + 3) = (FR : ℤ)) (hC5 : μ (CTX + 5) = (SBF : ℤ))
    (hlay : Seg μ LAY (sr2lakqLay lay))
    (hfr : ∀ i < sr2lagND lay, μ (FR + i) = (sr2lagD φ i : ℤ))
    (hsbf : ∀ s' < lay.mF, μ (SBF + s') = (sr2lakptSB lay (·.nF) s' : ℤ))
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hout : ∀ a, (CTX + 2 ≤ a ∧ a < CTX + 40) ∨ (LAY ≤ a ∧ a < LAY + (28 + 18 * lay.nB)) ∨
      (FR ≤ a ∧ a < FR + sr2lagND lay) ∨ (SBF ≤ a ∧ a < SBF + lay.mF) →
      Sr2lakptPfOut CTX TAB (n1 * n2 * lay.mF) PB a)
    (hCT : CTX + 2 ≤ TAB ∨ TAB + n1 * n2 * lay.mF ≤ CTX) (hCS2 : CTX + 40 ≤ PB)
    (hTP : TAB + n1 * n2 * lay.mF ≤ PB) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB)
    (hFP : FR + sr2lagND lay ≤ PB) (hSP : SBF + lay.mF ≤ PB)
    (hsp : PB + 60 ≤ lim.space) (hnn : n1 * n2 ≤ lim.space)
    (h300 : 300 ≤ B) (hND : sr2lagND lay + lay.nB + lay.mF ≤ B) (hUK : sr2lakptUK lay ≤ B) (hlab : lay.labS ≤ B)
    (hrad : sr2lagRad lay ≤ B) (hn1 : n1 ≤ B) (hn2 : n2 ≤ B)
    (hEA : lay.US + lay.OS + lay.FS ≤ B) (hEV : lay.UT + lay.OT + lay.FT ≤ B)
    (hW : ((lim.space + 64 * B + 2 ^ 18 + sr2lakptUK lay + 1000 : ℕ) : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P p d [(n1 : ℤ), (n2 : ℤ), (lay.mF : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T n1 n2 lay.mF (sr2lakptUT lay B)) fun res μ' => res = 0 ∧
      (∀ l₁ < n1, ∀ l₂ < n2, ∀ s (hs : s < lay.mF), μ' (TAB + (l₁ * n2 + l₂) * lay.mF + s) =
        (sr2lakptW (sr2lagU φ l₁ l₂ ⟨s, hs⟩) : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX TAB (n1 * n2 * lay.mF) PB a → μ' a = μ a := by
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show lim.space ≤ lim.space + 64 * B + 2 ^ 18 + sr2lakptUK lay + 1000 by omega)) hW
  have M := sr2lakptPf_meets (μ := μ) (D := 60) (f := sr2lakptUF lay φ) hp hX hE hdiv hpow hlog
    hCT (by omega) hTP (sr2lakptU_dep lay) hsp hnn hsw hd
    fun l₁ hl₁ l₂ hl₂ s hs ν hag hν0 hν1 => by
      have hS : ∀ a, (CTX + 2 ≤ a ∧ a < CTX + 40) ∨ (LAY ≤ a ∧ a < LAY + (28 + 18 * lay.nB)) ∨
          (FR ≤ a ∧ a < FR + sr2lagND lay) ∨ (SBF ≤ a ∧ a < SBF + lay.mF) → ν a = μ a :=
        fun a ha => hag a (hout a ha)
      have hlay' : Seg ν LAY (sr2lakqLay lay) := by
        intro i hi
        rw [hS (LAY + i) (Or.inr (Or.inl ⟨by omega, by
          have := sr2lakqk_lay_len lay; omega⟩))]
        exact hlay i hi
      unfold sr2lakptUF
      rw [dif_pos hs]
      exact sr2lakptU_val φ (S := lim.space) (PB := PB) (ν := ν) (B := B) hs hν0 hν1
        (by rw [hS (CTX + 2) (Or.inl ⟨by omega, by omega⟩), hC2])
        (by rw [hS (CTX + 3) (Or.inl ⟨by omega, by omega⟩), hC3])
        (by rw [hS (CTX + 5) (Or.inl ⟨by omega, by omega⟩), hC5]) hlay'
        (fun i hi => by rw [hS (FR + i) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]; exact hfr i hi)
        (fun s' hs' => by
          rw [hS (SBF + s') (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))]; exact hsbf s' hs')
        hty hCS2 hLP hFP hSP (by omega) h300 hND hUK hlab hrad (by omega) (by omega) hEA hEV hW
  refine M.mono le_rfl fun res μ' ⟨h1, h2, h3⟩ => ⟨h1, fun l₁ hl₁ l₂ hl₂ s hs => ?_, h3⟩
  rw [h2 l₁ hl₁ l₂ hl₂ s hs]
  unfold sr2lakptUF
  rw [dif_pos hs]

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
# W16(a) affine kind RAM, point data: the per-point gather (`ModSr2LayAffineKindRamFrPtsGa`)

Prefix `sr2lakptGa`. A per-point table read through an index table: row `r = v·nP + a`
(counters `CTX[0] = v`, `CTX[1] = a`, `CTX[18] = nP`), pointers `A = CTX[kA]`, `B = CTX[kB]`:

    TAB[r·nc + i] = A[B[r]·nc + i]

Instances: `CXP` (`A = ARGF`, `B = UC`), `CKP` (`A = ARGO`, `B = WC`), `CBC` (`A = MINO`, `nc = 1`).
Expression `sr2lakptGaE kA kB` (no `lay`), fill `sr2lakptGa_fill` (two-index fill
`sr2lakptPf_meets`, `n1 = numR`, `n2 = nP`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-- The gather expression (env `[nc, OUT, PB, CTX, i]`): level `5` the row, `6` the index. -/
def sr2lakptGaE (kA kB : ℕ) : Sr2lnkrexE :=
  lett (add (mul (ld (v 3)) (ld (add (v 3) (c 18)))) (ld (add (v 3) (c 1)))) <|
  lett (ld (add (ld (add (v 3) (c kB))) (v 5))) <|
  ld (add (ld (add (v 3) (c kA))) (add (mul (v 6) (v 0)) (v 4)))

theorem sr2lakptGa_dep (kA kB : ℕ) : 5 + sr2lnkrexDep (sr2lakptGaE kA kB) ≤ 60 := by
  simp only [sr2lakptGaE, sr2lnkrexDep]
  omega

/-- Time of the gather expression. -/
def sr2lakptGaT : ℕ := 600

section Val

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 2000000 in
theorem sr2lakptGa_val {kA kB nc OUT CTX i l₁ l₂ n2 A B G Hm : ℕ} {g : ℕ} {hv : ℕ}
    (hC0 : ν CTX = (l₁ : ℤ)) (hC1 : ν (CTX + 1) = (l₂ : ℤ)) (hC18 : ν (CTX + 18) = (n2 : ℤ))
    (hCA : ν (CTX + kA) = (A : ℤ)) (hCB : ν (CTX + kB) = (B : ℤ))
    (hg : ν (B + (l₁ * n2 + l₂)) = (g : ℤ)) (hgG : g < G)
    (hh : ν (A + (g * nc + i)) = (hv : ℤ)) (hhW : hv ≤ Hm) (hi : i < nc)
    (hRd : ∀ a ∈ [CTX, CTX + 1, CTX + 18, CTX + kA, CTX + kB, B + (l₁ * n2 + l₂),
      A + (g * nc + i)], a < PB)
    (hPS : PB ≤ S) (hl : l₁ * n2 + l₂ ≤ S) (hl1 : l₁ ≤ S) (hn2 : n2 ≤ S)
    (hW : ((S + G * nc + Hm + kA + kB + 18 : ℕ) : ℤ) ≤ W) (hn : nc ≤ S) (hO : OUT ≤ S) :
    Sr2lnkrexG W S PB D ν (sr2lakptGaE kA kB) [nc, OUT, PB, CTX, i] hv sr2lakptGaT := by
  have hWn : ∀ x : ℕ, x ≤ S + G * nc + Hm + kA + kB + 18 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hRd
  obtain ⟨r0, r1, r18, rA, rB, rg, rh⟩ := hRd
  have hgi : g * nc + i < G * nc := by
    have := Nat.mul_le_mul_right nc (show g + 1 ≤ G by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hGn : G ≤ G * nc := Nat.le_mul_of_pos_right _ (by omega)
  have e0 : [nc, OUT, PB, CTX, i].getD 3 0 = CTX := rfl
  have G1 := Sr2lnkrexG.ldv (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [nc, OUT, PB, CTX, i]) (k := 3) (by simp) e0 (hWn _ (by omega))) (by omega)
    (Or.inl r0) hC0 (hWn _ (by omega))
  have G2 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := [nc, OUT, PB, CTX, i]) (k := 3) (by simp) e0 (hWn _ (by omega)))
    (Sr2lnkrexG.c (hWn 18 (by omega))) (hWn _ (by omega))) (by omega) (Or.inl r18) hC18
    (hWn n2 (by omega))
  have G3 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := [nc, OUT, PB, CTX, i]) (k := 3) (by simp) e0 (hWn _ (by omega)))
    (Sr2lnkrexG.c (hWn 1 (by omega))) (hWn _ (by omega))) (by omega) (Or.inl r1) hC1
    (hWn _ (by omega))
  have Grow := Sr2lnkrexG.add (Sr2lnkrexG.mul G1 G2 (hWn _ (by omega))) G3 (hWn _ (by omega))
  have e1 : ([nc, OUT, PB, CTX, i] ++ [l₁ * n2 + l₂]).getD 3 0 = CTX := rfl
  have GB := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := [nc, OUT, PB, CTX, i] ++ [l₁ * n2 + l₂]) (k := 3) (by simp) e1
    (hWn _ (by omega))) (Sr2lnkrexG.c (hWn kB (by omega))) (hWn _ (by omega))) (by omega)
    (Or.inl rB) hCB (hWn _ (by omega))
  have Gg := Sr2lnkrexG.ldv (Sr2lnkrexG.add GB (Sr2lnkrexG.vat (k := 5) (y := l₁ * n2 + l₂)
    (by simp) rfl (hWn _ (by omega))) (hWn _ (by omega))) (by omega) (Or.inl rg) hg
    (hWn _ (by omega))
  have e2 : ([nc, OUT, PB, CTX, i] ++ [l₁ * n2 + l₂] ++ [g]).getD 3 0 = CTX := rfl
  have GA := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := [nc, OUT, PB, CTX, i] ++ [l₁ * n2 + l₂] ++ [g]) (k := 3) (by simp) e2
    (hWn _ (by omega))) (Sr2lnkrexG.c (hWn kA (by omega))) (hWn _ (by omega))) (by omega)
    (Or.inl rA) hCA (hWn _ (by omega))
  have Gix := Sr2lnkrexG.add (Sr2lnkrexG.mul (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB)
      (D := D) (ν := ν) (env := [nc, OUT, PB, CTX, i] ++ [l₁ * n2 + l₂] ++ [g]) (k := 6) (y := g)
      (by simp) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 0) (y := nc) (by simp) rfl (hWn _ (by omega))) (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 4) (y := i) (by simp) rfl (hWn _ (by omega))) (hWn _ (by omega))
  have Gh := Sr2lnkrexG.ldv (Sr2lnkrexG.add GA Gix (hWn _ (by omega))) (by omega) (Or.inl rh)
    hh (hWn _ (by omega))
  refine (Sr2lnkrexG.lett Grow (Sr2lnkrexG.lett Gg Gh)).mono ?_
  unfold sr2lakptGaT
  omega

end Val

/-- **The gather fill.** `TAB[(l₁·n2 + l₂)·nc + i] = h (g (l₁·n2 + l₂)) i`. -/
theorem sr2lakptGa_fill {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d : ℕ} {kA kB : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptGaE kA kB)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {n1 n2 nc TAB PB CTX A B G Hm : ℕ} {g : ℕ → ℕ} {h : ℕ → ℕ → ℕ}
    (hkA : 2 ≤ kA) (hkA' : kA < 40) (hkB : 2 ≤ kB) (hkB' : kB < 40)
    (hC18 : μ (CTX + 18) = (n2 : ℤ)) (hCA : μ (CTX + kA) = (A : ℤ)) (hCB : μ (CTX + kB) = (B : ℤ))
    (hg : ∀ r < n1 * n2, μ (B + r) = (g r : ℤ)) (hgG : ∀ r < n1 * n2, g r < G)
    (hh : ∀ x < G, ∀ i < nc, μ (A + (x * nc + i)) = (h x i : ℤ)) (hhW : ∀ x < G, ∀ i < nc, h x i ≤ Hm)
    (hout : ∀ a, (CTX + 2 ≤ a ∧ a < CTX + 40) ∨ (B ≤ a ∧ a < B + n1 * n2) ∨
      (A ≤ a ∧ a < A + G * nc) → Sr2lakptPfOut CTX TAB (n1 * n2 * nc) PB a)
    (hCT : CTX + 2 ≤ TAB ∨ TAB + n1 * n2 * nc ≤ CTX) (hCS : CTX + 2 ≤ PB)
    (hTP : TAB + n1 * n2 * nc ≤ PB) (hsp : PB + 60 ≤ lim.space) (hnn : n1 * n2 ≤ lim.space)
    (hW : ((lim.space + G * nc + Hm + 100 : ℕ) : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P p d [(n1 : ℤ), (n2 : ℤ), (nc : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T n1 n2 nc sr2lakptGaT) fun res μ' => res = 0 ∧
      (∀ l₁ < n1, ∀ l₂ < n2, ∀ i < nc,
        μ' (TAB + (l₁ * n2 + l₂) * nc + i) = (h (g (l₁ * n2 + l₂)) i : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX TAB (n1 * n2 * nc) PB a → μ' a = μ a := by
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show lim.space ≤ lim.space + G * nc + Hm + 100 by omega)) hW
  refine sr2lakptPf_meets hp hX hE hdiv hpow hlog hCT hCS hTP (sr2lakptGa_dep kA kB) hsp hnn hsw hd
    fun l₁ hl₁ l₂ hl₂ i hi ν hag hν0 hν1 => ?_
  have hr : l₁ * n2 + l₂ < n1 * n2 := by have := sr2lvkdsl_mul n2 hl₁; omega
  have hgr := hgG _ hr
  have ho := fun a ha => (hout a ha).1
  have hgi : g (l₁ * n2 + l₂) * nc + i < G * nc := by
    have := Nat.mul_le_mul_right nc (show g (l₁ * n2 + l₂) + 1 ≤ G by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hn1 : l₁ ≤ n1 * n2 := le_trans (Nat.le_of_lt hl₁) (Nat.le_mul_of_pos_right _ (by omega))
  have hn2 : n2 ≤ n1 * n2 := Nat.le_mul_of_pos_left _ (by omega)
  refine sr2lakptGa_val (S := lim.space) (G := G) (Hm := Hm) hν0 hν1
    (by rw [hag _ (hout _ (Or.inl ⟨by omega, by omega⟩)), hC18])
    (by rw [hag _ (hout _ (Or.inl ⟨by omega, by omega⟩)), hCA])
    (by rw [hag _ (hout _ (Or.inl ⟨by omega, by omega⟩)), hCB])
    (by rw [hag _ (hout _ (Or.inr (Or.inl ⟨by omega, by omega⟩)))]; exact hg _ hr) hgr
    (by rw [hag _ (hout _ (Or.inr (Or.inr ⟨by omega, by omega⟩)))]; exact hh _ hgr i hi)
    (hhW _ hgr i hi) hi ?_ (by omega) (by omega) (by omega) (by omega)
    (le_trans (by exact_mod_cast (show lim.space + G * nc + Hm + kA + kB + 18 ≤
      lim.space + G * nc + Hm + 100 by omega)) hW) ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · exact ho _ (Or.inl ⟨by omega, by omega⟩)
    · exact ho _ (Or.inl ⟨by omega, by omega⟩)
    · exact ho _ (Or.inl ⟨by omega, by omega⟩)
    · exact ho _ (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · exact ho _ (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · have := hTP; have := sr2lvkdsl_mul nc hr
    rcases Nat.eq_zero_or_pos nc with h0 | h0
    · omega
    · have : n1 * n2 ≤ n1 * n2 * nc := Nat.le_mul_of_pos_right _ h0
      omega
  · have := hTP; have := sr2lvkdsl_mul nc hr; omega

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
# W16(a) affine kind RAM, point data: per-point word codes (`ModSr2LayAffineKindRamFrPtsCd`)

Prefix `sr2lakptCd`. From a per-point site-number table `SN[r·m + s]` (`r = v·nP + a`) the code

    C[r] = Σ_{s < m} SN[r·m + s] · 2^{17 s}     (= sr2lagCodeS m u, `sr2lakptCd_codeS`)

Pointers: `SN = CTX[kS]`, `m = CTX[kM]`, `nP = CTX[18]`. Expression `sr2lakptCdE kS kM` (no `lay`),
fill `sr2lakptCd_fill` (`sr2lakptPf_meets`, `nc = 1`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

theorem sr2lakptCd_nmO (m : ℕ) : sr2lakptNmO (fun _ => 17) m = 17 * m := by
  simp [sr2lakptNmO, mul_comm]


/-- The code expression (env `[nc, OUT, PB, CTX, i]`): `5` row, `6` m, `7` SN base, `8` site. -/
def sr2lakptCdE (kS kM : ℕ) : Sr2lnkrexE :=
  lett (add (mul (ld (v 3)) (ld (add (v 3) (c 18)))) (ld (add (v 3) (c 1)))) <|
  lett (ld (add (v 3) (c kM))) <|
  lett (ld (add (v 3) (c kS))) <|
  red .sum (v 6) (c 0) <|
    mul (ld (add (v 7) (add (mul (v 5) (v 6)) (v 8)))) (pow2 (mul (c 17) (v 8)))

theorem sr2lakptCd_dep (kS kM : ℕ) : 5 + sr2lnkrexDep (sr2lakptCdE kS kM) ≤ 60 := by
  simp only [sr2lakptCdE, sr2lnkrexDep]
  omega

/-- Time of the code expression. -/
def sr2lakptCdT (m : ℕ) : ℕ := 600 + m * (800 + 510 * m)

section Val

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
theorem sr2lakptCd_val {kS kM nc OUT CTX i l₁ l₂ n2 SN m : ℕ} {sn : ℕ → ℕ}
    (hC0 : ν CTX = (l₁ : ℤ)) (hC1 : ν (CTX + 1) = (l₂ : ℤ)) (hC18 : ν (CTX + 18) = (n2 : ℤ))
    (hCS : ν (CTX + kS) = (SN : ℤ)) (hCM : ν (CTX + kM) = (m : ℤ))
    (hsn : ∀ s < m, ν (SN + ((l₁ * n2 + l₂) * m + s)) = (sn s : ℤ)) (hsnl : ∀ s < m, sn s < 2 ^ 17)
    (hRd : ∀ a ∈ [CTX, CTX + 1, CTX + 18, CTX + kS, CTX + kM], a < PB)
    (hRs : ∀ s < m, SN + ((l₁ * n2 + l₂) * m + s) < PB)
    (hPS : PB ≤ S) (hl : (l₁ * n2 + l₂) * m + m ≤ S) (hl' : l₁ * n2 + l₂ ≤ S) (hn2 : n2 ≤ S) (hl1 : l₁ ≤ S) (hSNS : SN ≤ S)
    (hW : ((S + 4 * 2 ^ (17 * m) + kS + kM + 18 : ℕ) : ℤ) ≤ W) (hn : nc ≤ S) (hO : OUT ≤ S) :
    Sr2lnkrexG W S PB D ν (sr2lakptCdE kS kM) [nc, OUT, PB, CTX, i]
      (sr2lakptNmS (fun _ => 17) sn m) (sr2lakptCdT m) := by
  have hWn : ∀ x : ℕ, x ≤ S + 4 * 2 ^ (17 * m) + kS + kM + 18 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hRd
  obtain ⟨r0, r1, r18, rS, rM⟩ := hRd
  have hm : 17 * m < 2 ^ (17 * m) := Nat.lt_two_pow_self
  have e0 : [nc, OUT, PB, CTX, i].getD 3 0 = CTX := rfl
  have G1 := Sr2lnkrexG.ldv (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [nc, OUT, PB, CTX, i]) (k := 3) (by simp) e0 (hWn _ (by omega))) (by omega)
    (Or.inl r0) hC0 (hWn _ (by omega))
  have G2 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := [nc, OUT, PB, CTX, i]) (k := 3) (by simp) e0 (hWn _ (by omega)))
    (Sr2lnkrexG.c (hWn 18 (by omega))) (hWn _ (by omega))) (by omega) (Or.inl r18) hC18
    (hWn n2 (by omega))
  have G3 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := [nc, OUT, PB, CTX, i]) (k := 3) (by simp) e0 (hWn _ (by omega)))
    (Sr2lnkrexG.c (hWn 1 (by omega))) (hWn _ (by omega))) (by omega) (Or.inl r1) hC1
    (hWn _ (by omega))
  have Grow := Sr2lnkrexG.add (Sr2lnkrexG.mul G1 G2 (hWn _ (by omega))) G3 (hWn _ (by omega))
  have GM := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := [nc, OUT, PB, CTX, i] ++ [l₁ * n2 + l₂]) (k := 3) (y := CTX) (by simp) rfl
    (hWn _ (by omega))) (Sr2lnkrexG.c (hWn kM (by omega))) (hWn _ (by omega))) (by omega)
    (Or.inl rM) hCM (hWn _ (by omega))
  have GS := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := [nc, OUT, PB, CTX, i] ++ [l₁ * n2 + l₂] ++ [m]) (k := 3) (y := CTX) (by simp) rfl
    (hWn _ (by omega))) (Sr2lnkrexG.c (hWn kS (by omega))) (hWn _ (by omega))) (by omega)
    (Or.inl rS) hCS (hWn _ (by omega))
  have hsum := sr2lakpt_nmS_lt (fun _ => 17) sn m (fun s hs => hsnl s hs)
  rw [sr2lakptCd_nmO] at hsum
  have Gb : ∀ s < m, Sr2lnkrexG W S PB D ν
      (mul (ld (add (v 7) (add (mul (v 5) (v 6)) (v 8)))) (pow2 (mul (c 17) (v 8))))
      ([nc, OUT, PB, CTX, i] ++ [l₁ * n2 + l₂] ++ [m] ++ [SN] ++ [s])
      (sn s * 2 ^ (17 * s)) (250 + 510 * m) := by
    intro s hs
    have hsm : (l₁ * n2 + l₂) * m + s < (l₁ * n2 + l₂) * m + m := by omega
    have hps : 2 ^ (17 * s) * 2 ^ 17 ≤ 2 ^ (17 * m) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsn1 : sn s * 2 ^ (17 * s) < 2 ^ (17 * m) := by
      have := Nat.mul_lt_mul_of_pos_right (hsnl s hs) (show 0 < 2 ^ (17 * s) by positivity)
      rw [mul_comm (2 ^ 17)] at this; omega
    have h17 : 2 ^ 17 ≤ 2 ^ (17 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have Gld := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB)
      (D := D) (ν := ν) (env := [nc, OUT, PB, CTX, i] ++ [l₁ * n2 + l₂] ++ [m] ++ [SN] ++ [s])
      (k := 7) (y := SN) (by simp) rfl (hWn _ (by have := hRs s hs; omega)))
      (Sr2lnkrexG.add (Sr2lnkrexG.mul (Sr2lnkrexG.vat (k := 5) (y := l₁ * n2 + l₂) (by simp) rfl
        (hWn _ (by omega))) (Sr2lnkrexG.vat (k := 6) (y := m) (by simp) rfl (hWn _ (by omega)))
        (hWn _ (by omega))) (Sr2lnkrexG.vat (k := 8) (y := s) (by simp) rfl (hWn _ (by omega)))
        (hWn _ (by omega))) (hWn _ (by have := hRs s hs; omega)))
      (by have := hRs s hs; omega) (Or.inl (hRs s hs)) (hsn s hs)
      (hWn _ (by have := hsnl s hs; omega))
    have hp : 2 ^ (17 * s) ≤ 2 ^ (17 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have Gp := Sr2lnkrexG.pow2 (Sr2lnkrexG.mul (Sr2lnkrexG.c (W := W) (S := S) (PB := PB)
      (D := D) (ν := ν) (env := [nc, OUT, PB, CTX, i] ++ [l₁ * n2 + l₂] ++ [m] ++ [SN] ++ [s])
      (hWn 17 (by omega))) (Sr2lnkrexG.vat (k := 8) (y := s) (by simp) rfl (hWn _ (by omega)))
      (hWn _ (by omega))) (hWn _ (by omega))
    refine (Sr2lnkrexG.mul Gld Gp (hWn _ (by omega))).mono ?_
    omega
  have Gsum := Sr2lnkrexG.sum (fun s => sn s * 2 ^ (17 * s)) (Sr2lnkrexG.vat (W := W) (S := S)
    (PB := PB) (D := D) (ν := ν) (env := [nc, OUT, PB, CTX, i] ++ [l₁ * n2 + l₂] ++ [m] ++ [SN])
    (k := 6) (y := m) (by simp) rfl (hWn _ (by omega)))
    (by have := hWn (m + 1) (by omega); push_cast at this; exact this) Gb
    (hWn _ (by
      show ∑ j ∈ range m, sn j * 2 ^ (17 * j) ≤ _
      have : ∑ j ∈ range m, sn j * 2 ^ (17 * j) = sr2lakptNmS (fun _ => 17) sn m := by
        unfold sr2lakptNmS; refine sum_congr rfl fun j _ => ?_; rw [sr2lakptCd_nmO]
      omega))
  have e : ∑ j ∈ range m, sn j * 2 ^ (17 * j) = sr2lakptNmS (fun _ => 17) sn m := by
    unfold sr2lakptNmS; refine sum_congr rfl fun j _ => ?_; rw [sr2lakptCd_nmO]
  rw [e] at Gsum
  refine (Sr2lnkrexG.lett Grow (Sr2lnkrexG.lett GM (Sr2lnkrexG.lett GS Gsum))).mono ?_
  unfold sr2lakptCdT
  have : m * (250 + 510 * m + 50) ≤ m * (800 + 510 * m) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- **The code fill.** `C[l₁·n2 + l₂] = Σ_s sn (l₁·n2 + l₂) s · 2^{17 s}`. -/
theorem sr2lakptCd_fill {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d : ℕ} {kS kM : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptCdE kS kM)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {n1 n2 TAB PB CTX SN m : ℕ} {sn : ℕ → ℕ → ℕ}
    (hkS : 2 ≤ kS) (hkS' : kS < 40) (hkM : 2 ≤ kM) (hkM' : kM < 40)
    (hC18 : μ (CTX + 18) = (n2 : ℤ)) (hCS : μ (CTX + kS) = (SN : ℤ)) (hCM : μ (CTX + kM) = (m : ℤ))
    (hsn : ∀ r < n1 * n2, ∀ s < m, μ (SN + (r * m + s)) = (sn r s : ℤ))
    (hsnl : ∀ r < n1 * n2, ∀ s < m, sn r s < 2 ^ 17)
    (hout : ∀ a, (CTX + 2 ≤ a ∧ a < CTX + 40) ∨ (SN ≤ a ∧ a < SN + n1 * n2 * m) →
      Sr2lakptPfOut CTX TAB (n1 * n2 * 1) PB a)
    (hCT : CTX + 2 ≤ TAB ∨ TAB + n1 * n2 * 1 ≤ CTX) (hCS2 : CTX + 2 ≤ PB) (hSNP : SN ≤ PB)
    (hTP : TAB + n1 * n2 * 1 ≤ PB) (hsp : PB + 60 ≤ lim.space) (hnn : n1 * n2 ≤ lim.space)
    (hW : ((lim.space + 4 * 2 ^ (17 * m) + 100 : ℕ) : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P p d [(n1 : ℤ), (n2 : ℤ), (1 : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T n1 n2 1 (sr2lakptCdT m)) fun res μ' => res = 0 ∧
      (∀ l₁ < n1, ∀ l₂ < n2,
        μ' (TAB + (l₁ * n2 + l₂)) = (sr2lakptNmS (fun _ => 17) (sn (l₁ * n2 + l₂)) m : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX TAB (n1 * n2 * 1) PB a → μ' a = μ a := by
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show lim.space ≤ lim.space + 4 * 2 ^ (17 * m) + 100 by omega)) hW
  have hf := sr2lakptPf_meets (f := fun l₁ l₂ _ => sr2lakptNmS (fun _ => 17) (sn (l₁ * n2 + l₂)) m)
    (D := 60) (μ := μ) (tE := sr2lakptCdT m) hp hX hE hdiv hpow hlog hCT hCS2 hTP (sr2lakptCd_dep kS kM)
    hsp (by omega) hsw hd fun l₁ hl₁ l₂ hl₂ i hi ν hag hν0 hν1 => by
      have hr : l₁ * n2 + l₂ < n1 * n2 := by have := sr2lvkdsl_mul n2 hl₁; omega
      have ho := fun a ha => (hout a ha).1
      have hrm : (l₁ * n2 + l₂) * m + m ≤ n1 * n2 * m := by
        have := sr2lvkdsl_mul m hr; omega
      have hn2 : n2 ≤ n1 * n2 := Nat.le_mul_of_pos_left _ (by omega)
      refine sr2lakptCd_val (S := lim.space) (PB := PB) (ν := ν) (sn := sn (l₁ * n2 + l₂)) hν0 hν1
        (by rw [hag (CTX + 18) (hout _ (Or.inl ⟨by omega, by omega⟩)), hC18])
        (by rw [hag (CTX + kS) (hout _ (Or.inl ⟨by omega, by omega⟩)), hCS])
        (by rw [hag (CTX + kM) (hout _ (Or.inl ⟨by omega, by omega⟩)), hCM])
        (fun s hs => by
          rw [hag (SN + ((l₁ * n2 + l₂) * m + s)) (hout _ (Or.inr ⟨by omega, by omega⟩))]
          exact hsn _ hr s hs)
        (hsnl _ hr) ?_ (fun s hs => ho _ (Or.inr ⟨by omega, by omega⟩)) (by omega) ?_ (by omega)
        (by omega) (by have := Nat.le_mul_of_pos_right n1 (show 0 < n2 by omega); omega)
        (by omega) (le_trans (by exact_mod_cast (show lim.space + 4 * 2 ^ (17 * m) + kS + kM + 18 ≤
          lim.space + 4 * 2 ^ (17 * m) + 100 by omega)) hW) (by omega) (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨by omega, by omega, ho _ (Or.inl ⟨by omega, by omega⟩),
          ho _ (Or.inl ⟨by omega, by omega⟩), ho _ (Or.inl ⟨by omega, by omega⟩)⟩
      · rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0; omega
        · have := ho (SN + ((l₁ * n2 + l₂) * m + (m - 1))) (Or.inr ⟨by omega, by omega⟩)
          omega
  refine hf.mono le_rfl fun r μ' ⟨h0, hM, hO⟩ => ⟨h0, fun l₁ hl₁ l₂ hl₂ => ?_, hO⟩
  have := hM l₁ hl₁ l₂ hl₂ 0 (by omega)
  simpa only [mul_one, add_zero] using this

end Val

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
# Projected wFrame: the one-entry table stages (`ModSr2LayVisKindProjRamFrTb`)

Prefix `sr2lvkpfrt`. Each stage is `sr2lkrf2_meets` (ModSr2LayVisKindProjRamFrLp) with the
expression `e` of ModSr2LayVisKindProjRamFrS and the value of its `G`-lemma; the context record
`CTX = [l₁, l₂, PAR, ROW, POOL, nP, BIN, numJ]` (`CTX[0, 1]` are written by `sr2lkrf2`), all
inputs in cells kept by the fill (`Sr2lvkpfrtIn`, i.e. outside `[CTX, CTX + 2)` and the table,
below `PB`).

* `sr2lvkpfrt_out` (OUTER, `numR × nP × 1`), `sr2lvkpfrt_rp` (RPRE, `numR × nP × 1`),
  `sr2lvkpfrt_cl` (PCL, `numR × nP × 1`), `sr2lvkpfrt_mp` (MPRE, `numR × numJ × 1`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The cells `[X, X + m)` are kept by the two-index fill (`Sr2lkrf2Out`). -/
def Sr2lvkpfrtIn (CTX TAB n PB X m : ℕ) : Prop :=
  ∀ a, X ≤ a → a < X + m → Sr2lkrf2Out CTX TAB n PB a

theorem sr2lvkpfrt_in_of {CTX TAB n PB X m : ℕ} (hPB : X + m ≤ PB)
    (h : X + m ≤ CTX ∨ (CTX + 2 ≤ X ∧ X + m ≤ TAB) ∨ TAB + n ≤ X) :
    Sr2lvkpfrtIn CTX TAB n PB X m := fun a h1 h2 => ⟨by omega, by omega⟩

/-- The record slots `CTX + 2 … CTX + 7`. -/
theorem sr2lvkpfrt_rec {CTX TAB n PB : ℕ} (h1 : CTX + 8 ≤ TAB) (h2 : TAB + n ≤ PB) :
    Sr2lvkpfrtIn CTX TAB n PB (CTX + 2) 6 :=
  sr2lvkpfrt_in_of (by omega) (Or.inr (Or.inl ⟨le_rfl, by omega⟩))

theorem sr2lvkpfrt_get {μ ν : ℕ → ℤ} {CTX TAB n PB X m a : ℕ} {y : ℤ}
    (hag : ∀ a, Sr2lkrf2Out CTX TAB n PB a → ν a = μ a) (hI : Sr2lvkpfrtIn CTX TAB n PB X m)
    (h1 : X ≤ a) (h2 : a < X + m) (hy : μ a = y) : ν a = y :=
  (hag a (hI a h1 h2)).trans hy

theorem sr2lvkpfrt_lt {CTX TAB n PB X m a : ℕ} (hI : Sr2lvkpfrtIn CTX TAB n PB X m)
    (h1 : X ≤ a) (h2 : a < X + m) : a < PB :=
  (hI a h1 h2).1

theorem sr2lvkpfrt_idx {v a n1 n2 : ℕ} (hv : v < n1) (ha : a < n2) : v * n2 + a < n1 * n2 := by
  have := sr2lvkdsl_mul n2 hv; omega

/-! ## OUTER -/

set_option maxHeartbeats 1000000 in
/-- **OUTER**: `TAB[v·nP + a] = BIN[i] + 2^NF · (nP / 2^(nK+FF+FO) + 1) · (ROW[i] / 2^NO)`. -/
theorem sr2lvkpfrt_out {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d D : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog sr2lvkpfrsOutE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {numR nP TAB PB CTX PAR ROW BIN LP NF nK FF NO FO Y tE : ℕ}
    {row bin : ℕ → ℕ → ℕ}
    (hc2 : μ (CTX + 2) = PAR) (hc3 : μ (CTX + 3) = ROW) (hc5 : μ (CTX + 5) = nP)
    (hc6 : μ (CTX + 6) = BIN)
    (hNF : μ (PAR + 5) = NF) (hnK : μ (PAR + 3) = nK) (hFF : μ (PAR + 6) = FF)
    (hNO : μ (PAR + 9) = NO) (hFO : μ (PAR + 10) = FO)
    (hrow : ∀ v < numR, ∀ a < nP, μ (ROW + (v * nP + a)) = row v a)
    (hbin : ∀ v < numR, ∀ a < nP, μ (BIN + (v * nP + a)) = bin v a)
    (hIP : Sr2lvkpfrtIn CTX TAB (numR * nP * 1) PB PAR LP) (hLP : 11 ≤ LP)
    (hIR : Sr2lvkpfrtIn CTX TAB (numR * nP * 1) PB ROW (numR * nP))
    (hIB : Sr2lvkpfrtIn CTX TAB (numR * nP * 1) PB BIN (numR * nP))
    (hCT : CTX + 8 ≤ TAB) (hTP : TAB + numR * nP * 1 ≤ PB)
    (hD : 5 + sr2lnkrexDep sr2lvkpfrsOutE ≤ D)
    (hsp : PB + D ≤ lim.space) (hnn : numR * nP ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hY : ∀ v < numR, ∀ a < nP, v * nP + a + v + PB + 4 * row v a + 4 * nP + 2 ^ NF + NF + NO +
      nK + FF + FO + 8 + 2 ^ NF * (nP / 2 ^ (nK + FF + FO) + 1) +
      (bin v a + 2 ^ NF * (nP / 2 ^ (nK + FF + FO) + 1) * (row v a / 2 ^ NO)) ≤ Y)
    (hW : ((Y : ℕ) : ℤ) ≤ lim.word)
    (htE : ∀ v < numR, ∀ a < nP, sr2lvkpfrsOutT (row v a) nP NF + 400 ≤ tE) :
    Meets lim P p d [(numR : ℤ), (nP : ℤ), ((1 : ℕ) : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T numR nP 1 tE)
      fun res μ' => res = 0 ∧
        (∀ l₁ < numR, ∀ l₂ < nP, ∀ c < 1, μ' (TAB + (l₁ * nP + l₂) * 1 + c) =
          ((bin l₁ l₂ + 2 ^ NF * (nP / 2 ^ (nK + FF + FO) + 1) * (row l₁ l₂ / 2 ^ NO) : ℕ) : ℤ)) ∧
        ∀ a, Sr2lkrf2Out CTX TAB (numR * nP * 1) PB a → μ' a = μ a := by
  have hR := sr2lvkpfrt_rec hCT hTP
  refine sr2lkrf2_meets (f := fun l₁ l₂ _ =>
      bin l₁ l₂ + 2 ^ NF * (nP / 2 ^ (nK + FF + FO) + 1) * (row l₁ l₂ / 2 ^ NO))
    hp hX hE hdiv hpow hlog (by omega) hTP hD hsp hnn hsw hd ?_
  intro l₁ hl₁ l₂ hl₂ c _ ν hag h0 h1
  have hi := sr2lvkpfrt_idx hl₁ hl₂
  exact (sr2lvkpfrs_out h0 h1 (sr2lvkpfrt_get hag hR (by omega) (by omega) hc2)
    (sr2lvkpfrt_get hag hR (by omega) (by omega) hc3)
    (sr2lvkpfrt_get hag hR (by omega) (by omega) hc5)
    (sr2lvkpfrt_get hag hR (by omega) (by omega) hc6)
    (sr2lvkpfrt_get hag hIB (by omega) (by omega) (hbin l₁ hl₁ l₂ hl₂))
    (sr2lvkpfrt_get hag hIR (by omega) (by omega) (hrow l₁ hl₁ l₂ hl₂))
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) hNF)
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) hnK)
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) hFF)
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) hNO)
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) hFO)
    (by omega) (sr2lvkpfrt_lt hIB (by omega) (by omega))
    (sr2lvkpfrt_lt hIR (by omega) (by omega)) (sr2lvkpfrt_lt hIP (by omega) (by omega))
    (by omega) (hY l₁ hl₁ l₂ hl₂) hW).mono (htE l₁ hl₁ l₂ hl₂)

/-! ## RPRE -/

set_option maxHeartbeats 1000000 in
/-- **RPRE**: `TAB[v·nP + a] = ROW[v·nP + a] % 2^NOd`. -/
theorem sr2lvkpfrt_rp {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d D : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog sr2lvkpfrsRpE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {numR nP TAB PB CTX PAR ROW LP NOd Y tE : ℕ} {row : ℕ → ℕ → ℕ}
    (hc2 : μ (CTX + 2) = PAR) (hc3 : μ (CTX + 3) = ROW) (hc5 : μ (CTX + 5) = nP)
    (hNOd : μ (PAR + 7) = NOd)
    (hrow : ∀ v < numR, ∀ a < nP, μ (ROW + (v * nP + a)) = row v a)
    (hIP : Sr2lvkpfrtIn CTX TAB (numR * nP * 1) PB PAR LP) (hLP : 8 ≤ LP)
    (hIR : Sr2lvkpfrtIn CTX TAB (numR * nP * 1) PB ROW (numR * nP))
    (hCT : CTX + 8 ≤ TAB) (hTP : TAB + numR * nP * 1 ≤ PB)
    (hD : 5 + sr2lnkrexDep sr2lvkpfrsRpE ≤ D)
    (hsp : PB + D ≤ lim.space) (hnn : numR * nP ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hY : ∀ v < numR, ∀ a < nP, v * nP + a + v + PB + nP + 2 * row v a + NOd + 4 ≤ Y)
    (hW : ((Y : ℕ) : ℤ) ≤ lim.word)
    (htE : ∀ v < numR, ∀ a < nP, sr2lkrfdLowT (row v a) + 600 ≤ tE) :
    Meets lim P p d [(numR : ℤ), (nP : ℤ), ((1 : ℕ) : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T numR nP 1 tE)
      fun res μ' => res = 0 ∧
        (∀ l₁ < numR, ∀ l₂ < nP, ∀ c < 1, μ' (TAB + (l₁ * nP + l₂) * 1 + c) =
          ((row l₁ l₂ % 2 ^ NOd : ℕ) : ℤ)) ∧
        ∀ a, Sr2lkrf2Out CTX TAB (numR * nP * 1) PB a → μ' a = μ a := by
  have hR := sr2lvkpfrt_rec hCT hTP
  refine sr2lkrf2_meets (f := fun l₁ l₂ _ => row l₁ l₂ % 2 ^ NOd)
    hp hX hE hdiv hpow hlog (by omega) hTP hD hsp hnn hsw hd ?_
  intro l₁ hl₁ l₂ hl₂ c _ ν hag h0 h1
  have hi := sr2lvkpfrt_idx hl₁ hl₂
  exact (sr2lvkpfrs_rp h0 h1 (sr2lvkpfrt_get hag hR (by omega) (by omega) hc2)
    (sr2lvkpfrt_get hag hR (by omega) (by omega) hc3)
    (sr2lvkpfrt_get hag hR (by omega) (by omega) hc5)
    (sr2lvkpfrt_get hag hIR (by omega) (by omega) (hrow l₁ hl₁ l₂ hl₂))
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) hNOd)
    (by omega) (sr2lvkpfrt_lt hIR (by omega) (by omega)) (sr2lvkpfrt_lt hIP (by omega) (by omega))
    (by omega) (hY l₁ hl₁ l₂ hl₂) hW).mono (htE l₁ hl₁ l₂ hl₂)

/-! ## PCL -/

set_option maxHeartbeats 1000000 in
/-- **PCL**: `TAB[v·nP + a] = v·nP + a`. -/
theorem sr2lvkpfrt_cl {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d D : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog sr2lvkpfrsClE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {numR nP TAB PB CTX Y : ℕ}
    (hc5 : μ (CTX + 5) = nP)
    (hCT : CTX + 8 ≤ TAB) (hTP : TAB + numR * nP * 1 ≤ PB)
    (hD : 5 + sr2lnkrexDep sr2lvkpfrsClE ≤ D)
    (hsp : PB + D ≤ lim.space) (hnn : numR * nP ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hY : ∀ v < numR, ∀ a < nP, v * nP + a + v + PB + nP + 4 ≤ Y)
    (hW : ((Y : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(numR : ℤ), (nP : ℤ), ((1 : ℕ) : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T numR nP 1 200)
      fun res μ' => res = 0 ∧
        (∀ l₁ < numR, ∀ l₂ < nP, ∀ c < 1, μ' (TAB + (l₁ * nP + l₂) * 1 + c) =
          ((l₁ * nP + l₂ : ℕ) : ℤ)) ∧
        ∀ a, Sr2lkrf2Out CTX TAB (numR * nP * 1) PB a → μ' a = μ a := by
  have hR := sr2lvkpfrt_rec hCT hTP
  refine sr2lkrf2_meets (f := fun l₁ l₂ _ => l₁ * nP + l₂)
    hp hX hE hdiv hpow hlog (by omega) hTP hD hsp hnn hsw hd ?_
  intro l₁ hl₁ l₂ hl₂ c _ ν hag h0 h1
  exact sr2lvkpfrs_cl h0 h1 (sr2lvkpfrt_get hag hR (by omega) (by omega) hc5)
    (by omega) (by omega) (hY l₁ hl₁ l₂ hl₂) hW

/-! ## MPRE -/

set_option maxHeartbeats 1000000 in
/-- **MPRE** (donors `(v, j)`, `a = POOL[j]`):
`TAB[v·numJ + j] = j / nP + (numJ / nP + 1) · (a / 2^(nK+FF) % 2^FOd + 2^FOd · (a % 2^nKr))`. -/
theorem sr2lvkpfrt_mp {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d D : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog sr2lvkpfrsMpE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {numR numJ nP TAB PB CTX PAR POOL LP nK FF FOd nKr KB Y tE : ℕ}
    {pool : ℕ → ℕ}
    (hc2 : μ (CTX + 2) = PAR) (hc4 : μ (CTX + 4) = POOL) (hc5 : μ (CTX + 5) = nP)
    (hc7 : μ (CTX + 7) = numJ)
    (hnK : μ (PAR + 3) = nK) (hFF : μ (PAR + 6) = FF) (hFOd : μ (PAR + 8) = FOd)
    (hnKr : μ (PAR + 11) = nKr)
    (hpool : ∀ j < numJ, μ (POOL + j) = pool j)
    (hIP : Sr2lvkpfrtIn CTX TAB (numR * numJ * 1) PB PAR LP) (hLP : 12 ≤ LP)
    (hIQ : Sr2lvkpfrtIn CTX TAB (numR * numJ * 1) PB POOL numJ)
    (hnP : 1 ≤ nP) (hK : nK + FF + FOd ≤ KB) (hKr : nKr ≤ KB)
    (hCT : CTX + 8 ≤ TAB) (hTP : TAB + numR * numJ * 1 ≤ PB)
    (hD : 5 + sr2lnkrexDep sr2lvkpfrsMpE ≤ D)
    (hsp : PB + D ≤ lim.space) (hnn : numR * numJ ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hY : ∀ v < numR, ∀ j < numJ, 16 * (j + numJ + nP + 2) + v + PB + 2 ^ KB + KB +
      4 * pool j + 4 + (j / nP + (numJ / nP + 1) * (pool j / 2 ^ (nK + FF) % 2 ^ FOd +
        2 ^ FOd * (pool j % 2 ^ nKr))) ≤ Y)
    (hW : ((Y : ℕ) : ℤ) ≤ lim.word)
    (htE : ∀ j < numJ, sr2lvkpfrsMpT j numJ nP (pool j) KB ≤ tE) :
    Meets lim P p d [(numR : ℤ), (numJ : ℤ), ((1 : ℕ) : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T numR numJ 1 tE)
      fun res μ' => res = 0 ∧
        (∀ l₁ < numR, ∀ l₂ < numJ, ∀ c < 1, μ' (TAB + (l₁ * numJ + l₂) * 1 + c) =
          ((l₂ / nP + (numJ / nP + 1) * (pool l₂ / 2 ^ (nK + FF) % 2 ^ FOd +
            2 ^ FOd * (pool l₂ % 2 ^ nKr)) : ℕ) : ℤ)) ∧
        ∀ a, Sr2lkrf2Out CTX TAB (numR * numJ * 1) PB a → μ' a = μ a := by
  have hR := sr2lvkpfrt_rec hCT hTP
  refine sr2lkrf2_meets (f := fun _ l₂ _ => l₂ / nP + (numJ / nP + 1) *
      (pool l₂ / 2 ^ (nK + FF) % 2 ^ FOd + 2 ^ FOd * (pool l₂ % 2 ^ nKr)))
    hp hX hE hdiv hpow hlog (by omega) hTP hD hsp hnn hsw hd ?_
  intro l₁ hl₁ l₂ hl₂ c _ ν hag h0 h1
  exact (sr2lvkpfrs_mp h0 h1 (sr2lvkpfrt_get hag hR (by omega) (by omega) hc2)
    (sr2lvkpfrt_get hag hR (by omega) (by omega) hc4)
    (sr2lvkpfrt_get hag hR (by omega) (by omega) hc5)
    (sr2lvkpfrt_get hag hR (by omega) (by omega) hc7)
    (sr2lvkpfrt_get hag hIQ (by omega) (by omega) (hpool l₂ hl₂))
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) hnK)
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) hFF)
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) hFOd)
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) hnKr)
    (by omega) (sr2lvkpfrt_lt hIQ (by omega) (by omega)) (sr2lvkpfrt_lt hIP (by omega) (by omega))
    (by omega) hnP hK hKr (hY l₁ hl₁ l₂ hl₂) hW).mono (htE l₂ hl₂)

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
# Projected wFrame: the point digit table stages (`ModSr2LayVisKindProjRamFrTbA`)

Prefix `sr2lvkpfrt`. `sr2lkrf2_meets` with `e = sr2lvkpfrdPtE Rs LcT IsPT nb lD fin` over
`numR × nP × (t·nb)` (entry `c = s·nb + g`, `s = c / nb`, `g = c % nb`):

* `sr2lvkpfrt_ptA` (DIGA): `fin = sr2lvkpfrdAcuF`, `lD = 15` (`D = A`), value `sr2lvkpfrtAcuV`;
* `sr2lvkpfrt_ptC` (DIGC): `fin = sr2lvkpfrdCuF`, `lD = 16` (`D = B`), value `sr2lvkpfrtCuV`.

The group cells `PAR[39 + 16 g]` (`kk g`) and `PAR[40 + 16 g]` (`preg g`), `g < nb`, lie in the
param block `[PAR, PAR + LP)`, `39 + 16 nb ≤ LP`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The copy field of copy `cc` of the point digit `(s, g)` at the row word `x`. -/
def sr2lvkpfrtY (LcT IsPT : List ℕ) (NOd RW pg s g x cc : ℕ) : ℕ :=
  if IsPT.getD g 0 = 1 then x / 2 ^ (NOd + s * RW + pg + cc * LcT.getD g 0) % 2 ^ LcT.getD g 0
  else 0

/-- **The `acu` digit value** of entry `c` (row word `x`). -/
def sr2lvkpfrtAcuV (Rs : List Sr2IncRec) (LcT IsPT : List ℕ) (nb NOd RW : ℕ) (preg kk : ℕ → ℕ)
    (x c : ℕ) : ℕ :=
  if h : c % nb < Rs.length then
    sr2itEncD Rs[c % nb].A (fun cc => Rs[c % nb].preF (sr2lvkpfrtY LcT IsPT NOd RW
      (preg (c % nb)) (c / nb) (c % nb) x cc) / Rs[c % nb].B % Rs[c % nb].A) (kk (c % nb))
  else 0

/-- **The `cu` digit value** of entry `c` (row word `x`). -/
def sr2lvkpfrtCuV (Rs : List Sr2IncRec) (LcT IsPT : List ℕ) (nb NOd RW : ℕ) (preg kk : ℕ → ℕ)
    (x c : ℕ) : ℕ :=
  if h : c % nb < Rs.length then
    sr2itEncD Rs[c % nb].B (fun cc => Rs[c % nb].preF (sr2lvkpfrtY LcT IsPT NOd RW
      (preg (c % nb)) (c / nb) (c % nb) x cc) % Rs[c % nb].B) (kk (c % nb))
  else 0

theorem sr2lvkpfrt_AM (Rs : List Sr2IncRec) {g M : ℕ} (hg : g < Rs.length) (hM : sr2lkrfrM Rs ≤ M) :
    Rs[g].A ≤ M ∧ Rs[g].B ≤ M := by
  have h1 := sr2lkrfr_ent_le Rs (sr2lkrfr_mem_all Rs).1 g
  have h2 := sr2lkrfr_ent_le Rs (sr2lkrfr_mem_all Rs).2.1 g
  unfold sr2lkrfrTA at h1; unfold sr2lkrfrTB at h2
  rw [sr2lkrfr_map_get _ _ hg] at h1 h2
  exact ⟨by omega, by omega⟩

theorem sr2lvkpfrt_ci {c t nb : ℕ} (hc : c < t * nb) :
    0 < nb ∧ c = c / nb * nb + c % nb ∧ c % nb < nb ∧ c / nb < t := by
  have hnb : 0 < nb := Nat.pos_of_ne_zero (by rintro rfl; simp at hc)
  exact ⟨hnb, (Nat.div_add_mod' c nb).symm, Nat.mod_lt _ hnb,
    Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hc)⟩

set_option maxHeartbeats 2000000 in
/-- **DIGA** (`acu` point digits). -/
theorem sr2lvkpfrt_ptA (Rs : List Sr2IncRec) (LcT IsPT : List ℕ) (nb : ℕ)
    {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d D : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog
      (sr2lvkpfrdPtE Rs LcT IsPT nb 15 sr2lvkpfrdAcuF)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {numR nP t TAB PB CTX PAR ROW LP NOd RW M KB X tE : ℕ}
    {row : ℕ → ℕ → ℕ} {preg kk : ℕ → ℕ}
    (hc2 : μ (CTX + 2) = PAR) (hc3 : μ (CTX + 3) = ROW) (hc5 : μ (CTX + 5) = nP)
    (hNOd : μ (PAR + 7) = NOd) (hRW : μ (PAR + 18) = RW)
    (hkk : ∀ g < nb, μ (PAR + 39 + 16 * g) = kk g)
    (hpre : ∀ g < nb, μ (PAR + 40 + 16 * g) = preg g)
    (hrow : ∀ v < numR, ∀ a < nP, μ (ROW + (v * nP + a)) = row v a)
    (hIP : Sr2lvkpfrtIn CTX TAB (numR * nP * (t * nb)) PB PAR LP) (hLP : 39 + 16 * nb ≤ LP)
    (hIR : Sr2lvkpfrtIn CTX TAB (numR * nP * (t * nb)) PB ROW (numR * nP))
    (hgR : nb ≤ Rs.length) (hnP : 1 ≤ nP)
    (hM : sr2lkrfrM Rs ≤ M) (hLcT : ∀ y ∈ LcT, y ≤ M) (hLcL : LcT.length ≤ M)
    (hIsT : ∀ y ∈ IsPT, y ≤ M) (hIsL : IsPT.length ≤ M)
    (hKB : ∀ s < t, ∀ g < nb, NOd + s * RW + preg g + kk g * LcT.getD g 0 ≤ KB)
    (hkkB : ∀ g < nb, kk g ≤ KB)
    (hrX : ∀ v < numR, ∀ a < nP, row v a ≤ X)
    (hRA : ∀ g (hg : g < Rs.length), g < nb → 1 ≤ Rs[g].A)
    (hRB : ∀ g (hg : g < Rs.length), g < nb → 1 ≤ Rs[g].B)
    (hDW : ∀ g (hg : g < Rs.length), g < nb → ((Rs[g].A ^ kk g : ℕ) : ℤ) ≤ lim.word)
    (hCT : CTX + 8 ≤ TAB) (hTP : TAB + numR * nP * (t * nb) ≤ PB)
    (hD : 5 + sr2lnkrexDep (sr2lvkpfrdPtE Rs LcT IsPT nb 15 sr2lvkpfrdAcuF) ≤ D)
    (hsp : PB + D ≤ lim.space) (hnn : numR * nP ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hW : ((2 ^ KB + KB + 2 * X + 2 * M + PB + t * nb + nb + nP + RW + 8 : ℕ) : ℤ) ≤
      lim.word)
    (htE : ∀ v < numR, ∀ a < nP, ∀ c < t * nb,
      sr2lvkpfrdPtT Rs (row v a) KB M c nb (kk (c % nb)) (sr2lvkpfrdFinT M) ≤ tE) :
    Meets lim P p d [(numR : ℤ), (nP : ℤ), ((t * nb : ℕ) : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T numR nP (t * nb) tE)
      fun res μ' => res = 0 ∧
        (∀ l₁ < numR, ∀ l₂ < nP, ∀ c < t * nb, μ' (TAB + (l₁ * nP + l₂) * (t * nb) + c) =
          (sr2lvkpfrtAcuV Rs LcT IsPT nb NOd RW preg kk (row l₁ l₂) c : ℤ)) ∧
        ∀ a, Sr2lkrf2Out CTX TAB (numR * nP * (t * nb)) PB a → μ' a = μ a := by
  have hR := sr2lvkpfrt_rec hCT hTP
  refine sr2lkrf2_meets (f := fun l₁ l₂ c => sr2lvkpfrtAcuV Rs LcT IsPT nb NOd RW preg kk
      (row l₁ l₂) c) hp hX hE hdiv hpow hlog (by omega) hTP hD hsp hnn hsw hd ?_
  intro l₁ hl₁ l₂ hl₂ c hc ν hag h0 h1
  have hi := sr2lvkpfrt_idx hl₁ hl₂
  obtain ⟨hnb, hci, hg, hs⟩ := sr2lvkpfrt_ci hc
  have hgR' : c % nb < Rs.length := by omega
  have hAB := sr2lvkpfrt_AM Rs hgR' hM
  have hA1 := hRA _ hgR' hg
  have hB1 := hRB _ hgR' hg
  have hrx := hrX l₁ hl₁ l₂ hl₂
  have hKB2 : 0 < 2 ^ KB := Nat.two_pow_pos _
  have hWM : ((2 * M + 2 : ℕ) : ℤ) ≤ lim.word := hW.trans' (Nat.cast_le.mpr (by omega))
  have G := sr2lvkpfrd_pt (W := lim.word) (S := lim.space) (D := D) Rs LcT IsPT nb 15
    sr2lvkpfrdAcuF (fun p => p / Rs[c % nb].B % Rs[c % nb].A) (tf := sr2lvkpfrdFinT M)
    (M := M) (KB := KB) (nc := t * nb) (OUT := TAB + (l₁ * nP + l₂) * (t * nb)) hci hg hgR' hnP h0 h1
    (sr2lvkpfrt_get hag hR (by omega) (by omega) hc2)
    (sr2lvkpfrt_get hag hR (by omega) (by omega) hc3)
    (sr2lvkpfrt_get hag hR (by omega) (by omega) hc5)
    (sr2lvkpfrt_get hag hIR (by omega) (by omega) (hrow l₁ hl₁ l₂ hl₂))
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) hNOd)
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) hRW)
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) (hkk _ hg))
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) (hpre _ hg))
    (by omega) (sr2lvkpfrt_lt hIP (by omega) (by omega)) (sr2lvkpfrt_lt hIR (by omega) (by omega))
    (by omega) hM hLcT hLcL hIsT hIsL (hKB _ hs _ hg) (hkkB _ hg)
    (hW.trans' (Nat.cast_le.mpr (by omega))) (by norm_num) rfl (hDW _ hgR' hg) hAB.1
    (fun _ => Nat.mod_lt _ (by omega))
    (fun e pre he h15 h16 hp => sr2lvkpfrd_acuF he h15 h16 hA1 hB1 hp hAB.1 hAB.2 hWM)
  have hv : sr2lvkpfrtAcuV Rs LcT IsPT nb NOd RW preg kk (row l₁ l₂) c =
      sr2itEncD Rs[c % nb].A (fun cc => (fun p => p / Rs[c % nb].B % Rs[c % nb].A)
        (Rs[c % nb].preF (if IsPT.getD (c % nb) 0 = 1 then row l₁ l₂ / 2 ^ (NOd + c / nb * RW +
          preg (c % nb) + cc * LcT.getD (c % nb) 0) % 2 ^ LcT.getD (c % nb) 0 else 0)))
        (kk (c % nb)) := by
    unfold sr2lvkpfrtAcuV sr2lvkpfrtY; simp only [hgR', ↓reduceDIte]
  rw [hv]
  exact G.mono (htE l₁ hl₁ l₂ hl₂ c hc)

set_option maxHeartbeats 2000000 in
/-- **DIGC** (`cu` point digits). -/
theorem sr2lvkpfrt_ptC (Rs : List Sr2IncRec) (LcT IsPT : List ℕ) (nb : ℕ)
    {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d D : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog
      (sr2lvkpfrdPtE Rs LcT IsPT nb 16 sr2lvkpfrdCuF)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {numR nP t TAB PB CTX PAR ROW LP NOd RW M KB X tE : ℕ}
    {row : ℕ → ℕ → ℕ} {preg kk : ℕ → ℕ}
    (hc2 : μ (CTX + 2) = PAR) (hc3 : μ (CTX + 3) = ROW) (hc5 : μ (CTX + 5) = nP)
    (hNOd : μ (PAR + 7) = NOd) (hRW : μ (PAR + 18) = RW)
    (hkk : ∀ g < nb, μ (PAR + 39 + 16 * g) = kk g)
    (hpre : ∀ g < nb, μ (PAR + 40 + 16 * g) = preg g)
    (hrow : ∀ v < numR, ∀ a < nP, μ (ROW + (v * nP + a)) = row v a)
    (hIP : Sr2lvkpfrtIn CTX TAB (numR * nP * (t * nb)) PB PAR LP) (hLP : 39 + 16 * nb ≤ LP)
    (hIR : Sr2lvkpfrtIn CTX TAB (numR * nP * (t * nb)) PB ROW (numR * nP))
    (hgR : nb ≤ Rs.length) (hnP : 1 ≤ nP)
    (hM : sr2lkrfrM Rs ≤ M) (hLcT : ∀ y ∈ LcT, y ≤ M) (hLcL : LcT.length ≤ M)
    (hIsT : ∀ y ∈ IsPT, y ≤ M) (hIsL : IsPT.length ≤ M)
    (hKB : ∀ s < t, ∀ g < nb, NOd + s * RW + preg g + kk g * LcT.getD g 0 ≤ KB)
    (hkkB : ∀ g < nb, kk g ≤ KB)
    (hrX : ∀ v < numR, ∀ a < nP, row v a ≤ X)
    (hRB : ∀ g (hg : g < Rs.length), g < nb → 1 ≤ Rs[g].B)
    (hDW : ∀ g (hg : g < Rs.length), g < nb → ((Rs[g].B ^ kk g : ℕ) : ℤ) ≤ lim.word)
    (hCT : CTX + 8 ≤ TAB) (hTP : TAB + numR * nP * (t * nb) ≤ PB)
    (hD : 5 + sr2lnkrexDep (sr2lvkpfrdPtE Rs LcT IsPT nb 16 sr2lvkpfrdCuF) ≤ D)
    (hsp : PB + D ≤ lim.space) (hnn : numR * nP ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hW : ((2 ^ KB + KB + 2 * X + 2 * M + PB + t * nb + nb + nP + RW + 8 : ℕ) : ℤ) ≤
      lim.word)
    (htE : ∀ v < numR, ∀ a < nP, ∀ c < t * nb,
      sr2lvkpfrdPtT Rs (row v a) KB M c nb (kk (c % nb)) (sr2lvkpfrdFinT M) ≤ tE) :
    Meets lim P p d [(numR : ℤ), (nP : ℤ), ((t * nb : ℕ) : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T numR nP (t * nb) tE)
      fun res μ' => res = 0 ∧
        (∀ l₁ < numR, ∀ l₂ < nP, ∀ c < t * nb, μ' (TAB + (l₁ * nP + l₂) * (t * nb) + c) =
          (sr2lvkpfrtCuV Rs LcT IsPT nb NOd RW preg kk (row l₁ l₂) c : ℤ)) ∧
        ∀ a, Sr2lkrf2Out CTX TAB (numR * nP * (t * nb)) PB a → μ' a = μ a := by
  have hR := sr2lvkpfrt_rec hCT hTP
  refine sr2lkrf2_meets (f := fun l₁ l₂ c => sr2lvkpfrtCuV Rs LcT IsPT nb NOd RW preg kk
      (row l₁ l₂) c) hp hX hE hdiv hpow hlog (by omega) hTP hD hsp hnn hsw hd ?_
  intro l₁ hl₁ l₂ hl₂ c hc ν hag h0 h1
  have hi := sr2lvkpfrt_idx hl₁ hl₂
  obtain ⟨hnb, hci, hg, hs⟩ := sr2lvkpfrt_ci hc
  have hgR' : c % nb < Rs.length := by omega
  have hAB := sr2lvkpfrt_AM Rs hgR' hM
  have hB1 := hRB _ hgR' hg
  have hrx := hrX l₁ hl₁ l₂ hl₂
  have hKB2 : 0 < 2 ^ KB := Nat.two_pow_pos _
  have hWM : ((2 * M + 2 : ℕ) : ℤ) ≤ lim.word := hW.trans' (Nat.cast_le.mpr (by omega))
  have G := sr2lvkpfrd_pt (W := lim.word) (S := lim.space) (D := D) Rs LcT IsPT nb 16
    sr2lvkpfrdCuF (fun p => p % Rs[c % nb].B) (tf := sr2lvkpfrdFinT M)
    (M := M) (KB := KB) (nc := t * nb) (OUT := TAB + (l₁ * nP + l₂) * (t * nb)) hci hg hgR' hnP h0 h1
    (sr2lvkpfrt_get hag hR (by omega) (by omega) hc2)
    (sr2lvkpfrt_get hag hR (by omega) (by omega) hc3)
    (sr2lvkpfrt_get hag hR (by omega) (by omega) hc5)
    (sr2lvkpfrt_get hag hIR (by omega) (by omega) (hrow l₁ hl₁ l₂ hl₂))
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) hNOd)
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) hRW)
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) (hkk _ hg))
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) (hpre _ hg))
    (by omega) (sr2lvkpfrt_lt hIP (by omega) (by omega)) (sr2lvkpfrt_lt hIR (by omega) (by omega))
    (by omega) hM hLcT hLcL hIsT hIsL (hKB _ hs _ hg) (hkkB _ hg)
    (hW.trans' (Nat.cast_le.mpr (by omega))) (by norm_num) rfl (hDW _ hgR' hg) hAB.2
    (fun _ => Nat.mod_lt _ (by omega))
    (fun e pre he _ h16 hp => sr2lvkpfrd_cuF he h16 hB1 hp hAB.2 hWM)
  have hv : sr2lvkpfrtCuV Rs LcT IsPT nb NOd RW preg kk (row l₁ l₂) c =
      sr2itEncD Rs[c % nb].B (fun cc => (fun p => p % Rs[c % nb].B)
        (Rs[c % nb].preF (if IsPT.getD (c % nb) 0 = 1 then row l₁ l₂ / 2 ^ (NOd + c / nb * RW +
          preg (c % nb) + cc * LcT.getD (c % nb) 0) % 2 ^ LcT.getD (c % nb) 0 else 0)))
        (kk (c % nb)) := by
    unfold sr2lvkpfrtCuV sr2lvkpfrtY; simp only [hgR', ↓reduceDIte]
  rw [hv]
  exact G.mono (htE l₁ hl₁ l₂ hl₂ c hc)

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
# Projected wFrame core, Proc C: the seven table stages (`ModSr2LayVisKindProjRamFrCc`)

Prefix `sr2lvkpfrcc`. `sr2lvkpfrccBody i1 … i7`, args `[numR, numJ, nP, tnb, PBx, CTX, DIGA,
DIGC, DIGB, OUTER, RPRE, PCL, MPRE]`, runs seven two-index fills (`sr2lkrf2Body` procedures
`i1 … i7`) in sequence:

    DIGA  [numR, nP,   tnb]   DIGC [numR, nP, tnb]   DIGB [numR, numJ, tnb]
    OUTER [numR, nP,   1]     RPRE [numR, nP, 1]     PCL  [numR, nP,   1]
    MPRE  [numR, numJ, 1]

all with expression scratch `PBx` and context `CTX`. Generic: each stage is given as a hypothesis
`Sr2lvkpfrccSt` (its contract for every memory agreeing with the input on `Sr2lvkpfrccU`, the
cells below `PBx` outside `[CTX, CTX + 2)` and the table region `[DIGA, MPRE + numR·numJ)`), to be
instantiated with the stage lemmas of ModSr2LayVisKindProjRamFrTb/TbA/TbB (transfer the inputs
with `sr2lvkpfrcc_get`, the layout with `sr2lvkpfrcc_in`).

**`sr2lvkpfrcc_meets`**: the seven tables, and every cell of `Sr2lvkpfrccU` kept.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Proc C. Args `0 numR, 1 numJ, 2 nP, 3 tnb, 4 PBx, 5 CTX, 6 DIGA, 7 DIGC, 8 DIGB, 9 OUTER,
10 RPRE, 11 PCL, 12 MPRE`; local `13 junk`. -/
def sr2lvkpfrccBody (i1 i2 i3 i4 i5 i6 i7 : ℕ) : Stmt :=
  .call i1 [v 0, v 2, v 3, v 6, v 4, v 5] 13 ;;
  .call i2 [v 0, v 2, v 3, v 7, v 4, v 5] 13 ;;
  .call i3 [v 0, v 1, v 3, v 8, v 4, v 5] 13 ;;
  .call i4 [v 0, v 2, k 1, v 9, v 4, v 5] 13 ;;
  .call i5 [v 0, v 2, k 1, v 10, v 4, v 5] 13 ;;
  .call i6 [v 0, v 2, k 1, v 11, v 4, v 5] 13 ;;
  .call i7 [v 0, v 1, k 1, v 12, v 4, v 5] 13 ;;
  .set 0 (k 0)

/-- The cells kept by Proc C. -/
def Sr2lvkpfrccU (PBx CTX DIGA TEND a : ℕ) : Prop :=
  a < PBx ∧ (a < CTX ∨ (CTX + 2 ≤ a ∧ a < DIGA) ∨ TEND ≤ a)

/-- **A stage**: the `sr2lkrf2` contract for every memory agreeing with `μ` on `U`. -/
def Sr2lvkpfrccSt (lim : Limits) (P : Program) (p d : ℕ) (U : ℕ → Prop) (μ : ℕ → ℤ)
    (n1 n2 nc TAB PB CTX T : ℕ) (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ μ0 : ℕ → ℤ, (∀ a, U a → μ0 a = μ a) →
    Meets lim P p d [(n1 : ℤ), (n2 : ℤ), (nc : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ)] μ0 T
      fun res μ' => res = 0 ∧
        (∀ l₁ < n1, ∀ l₂ < n2, ∀ c < nc, μ' (TAB + (l₁ * n2 + l₂) * nc + c) = (f l₁ l₂ c : ℤ)) ∧
        ∀ a, Sr2lkrf2Out CTX TAB (n1 * n2 * nc) PB a → μ' a = μ0 a

/-! ## Helpers for instantiating the stages -/


/-- An input block in `U` is kept by a fill whose table lies in `[DIGA, TEND)`. -/
theorem sr2lvkpfrcc_in {PBx CTX DIGA TEND TAB n X m : ℕ} (hT1 : DIGA ≤ TAB)
    (hT2 : TAB + n ≤ TEND)
    (hX : ∀ a, X ≤ a → a < X + m → Sr2lvkpfrccU PBx CTX DIGA TEND a) :
    Sr2lvkpfrtIn CTX TAB n PBx X m := fun a h1 h2 => by
  obtain ⟨hp, h⟩ := hX a h1 h2
  exact ⟨hp, by omega⟩

/-- A block below `CTX`, between `CTX + 2` and `DIGA`, or in `[TEND, PBx)` is in `U`. -/
theorem sr2lvkpfrcc_U_of {PBx CTX DIGA TEND X m : ℕ} (hP : X + m ≤ PBx)
    (h : X + m ≤ CTX ∨ (CTX + 2 ≤ X ∧ X + m ≤ DIGA) ∨ TEND ≤ X) :
    ∀ a, X ≤ a → a < X + m → Sr2lvkpfrccU PBx CTX DIGA TEND a := fun a h1 h2 =>
  ⟨by omega, by omega⟩

theorem sr2lvkpfrcc_ix {l₁ l₂ c n1 n2 nc : ℕ} (h1 : l₁ < n1) (h2 : l₂ < n2) (h3 : c < nc) :
    (l₁ * n2 + l₂) * nc + c < n1 * n2 * nc := by
  have b := Nat.mul_le_mul_right nc (show l₁ * n2 + l₂ + 1 ≤ n1 * n2 by
    have := sr2lvkdsl_mul n2 h1; omega)
  rw [Nat.add_mul, one_mul] at b
  omega

theorem sr2lvkpfrcc_keep {μ μ' : ℕ → ℤ} {CTX TAB n PB a : ℕ}
    (hK : ∀ a, Sr2lkrf2Out CTX TAB n PB a → μ' a = μ a) (ha : a < PB)
    (h : a < CTX ∨ (CTX + 2 ≤ a ∧ a < TAB) ∨ TAB + n ≤ a) : μ' a = μ a :=
  hK a ⟨ha, h⟩

/-- Time of Proc C. -/
def sr2lvkpfrccT (T1 T2 T3 T4 T5 T6 T7 : ℕ) : ℕ := T1 + T2 + T3 + T4 + T5 + T6 + T7 + 100

set_option maxHeartbeats 16000000 in
/-- **Proc C meets** its contract. -/
theorem sr2lvkpfrcc_meets {lim : Limits} {P : Program} {p i1 i2 i3 i4 i5 i6 i7 d : ℕ}
    (hp : P[p]? = some (sr2lvkpfrccBody i1 i2 i3 i4 i5 i6 i7))
    {μ : ℕ → ℤ} {numR numJ nP tnb PBx CTX DIGA DIGC DIGB OUTER RPRE PCL MPRE : ℕ}
    {T1 T2 T3 T4 T5 T6 T7 : ℕ} {f1 f2 f3 f4 f5 f6 f7 : ℕ → ℕ → ℕ → ℕ}
    (hC : CTX + 2 ≤ DIGA) (h12 : DIGA + numR * nP * tnb ≤ DIGC)
    (h23 : DIGC + numR * nP * tnb ≤ DIGB) (h34 : DIGB + numR * numJ * tnb ≤ OUTER)
    (h45 : OUTER + numR * nP * 1 ≤ RPRE) (h56 : RPRE + numR * nP * 1 ≤ PCL)
    (h67 : PCL + numR * nP * 1 ≤ MPRE) (h7P : MPRE + numR * numJ * 1 ≤ PBx)
    (hd : d + 2 < lim.depth) (hw1 : (1 : ℤ) ≤ lim.word)
    (hS1 : Sr2lvkpfrccSt lim P i1 (d + 1) (Sr2lvkpfrccU PBx CTX DIGA (MPRE + numR * numJ * 1)) μ
      numR nP tnb DIGA PBx CTX T1 f1)
    (hS2 : Sr2lvkpfrccSt lim P i2 (d + 1) (Sr2lvkpfrccU PBx CTX DIGA (MPRE + numR * numJ * 1)) μ
      numR nP tnb DIGC PBx CTX T2 f2)
    (hS3 : Sr2lvkpfrccSt lim P i3 (d + 1) (Sr2lvkpfrccU PBx CTX DIGA (MPRE + numR * numJ * 1)) μ
      numR numJ tnb DIGB PBx CTX T3 f3)
    (hS4 : Sr2lvkpfrccSt lim P i4 (d + 1) (Sr2lvkpfrccU PBx CTX DIGA (MPRE + numR * numJ * 1)) μ
      numR nP 1 OUTER PBx CTX T4 f4)
    (hS5 : Sr2lvkpfrccSt lim P i5 (d + 1) (Sr2lvkpfrccU PBx CTX DIGA (MPRE + numR * numJ * 1)) μ
      numR nP 1 RPRE PBx CTX T5 f5)
    (hS6 : Sr2lvkpfrccSt lim P i6 (d + 1) (Sr2lvkpfrccU PBx CTX DIGA (MPRE + numR * numJ * 1)) μ
      numR nP 1 PCL PBx CTX T6 f6)
    (hS7 : Sr2lvkpfrccSt lim P i7 (d + 1) (Sr2lvkpfrccU PBx CTX DIGA (MPRE + numR * numJ * 1)) μ
      numR numJ 1 MPRE PBx CTX T7 f7) :
    Meets lim P p d [(numR : ℤ), (numJ : ℤ), (nP : ℤ), (tnb : ℤ), (PBx : ℤ), (CTX : ℤ),
        (DIGA : ℤ), (DIGC : ℤ), (DIGB : ℤ), (OUTER : ℤ), (RPRE : ℤ), (PCL : ℤ), (MPRE : ℤ)] μ
      (sr2lvkpfrccT T1 T2 T3 T4 T5 T6 T7)
      fun res μ' => res = 0 ∧
        (∀ l₁ < numR, ∀ l₂ < nP, ∀ c < tnb,
          μ' (DIGA + (l₁ * nP + l₂) * tnb + c) = (f1 l₁ l₂ c : ℤ)) ∧
        (∀ l₁ < numR, ∀ l₂ < nP, ∀ c < tnb,
          μ' (DIGC + (l₁ * nP + l₂) * tnb + c) = (f2 l₁ l₂ c : ℤ)) ∧
        (∀ l₁ < numR, ∀ l₂ < numJ, ∀ c < tnb,
          μ' (DIGB + (l₁ * numJ + l₂) * tnb + c) = (f3 l₁ l₂ c : ℤ)) ∧
        (∀ l₁ < numR, ∀ l₂ < nP, ∀ c < 1,
          μ' (OUTER + (l₁ * nP + l₂) * 1 + c) = (f4 l₁ l₂ c : ℤ)) ∧
        (∀ l₁ < numR, ∀ l₂ < nP, ∀ c < 1,
          μ' (RPRE + (l₁ * nP + l₂) * 1 + c) = (f5 l₁ l₂ c : ℤ)) ∧
        (∀ l₁ < numR, ∀ l₂ < nP, ∀ c < 1,
          μ' (PCL + (l₁ * nP + l₂) * 1 + c) = (f6 l₁ l₂ c : ℤ)) ∧
        (∀ l₁ < numR, ∀ l₂ < numJ, ∀ c < 1,
          μ' (MPRE + (l₁ * numJ + l₂) * 1 + c) = (f7 l₁ l₂ c : ℤ)) ∧
        ∀ a, Sr2lvkpfrccU PBx CTX DIGA (MPRE + numR * numJ * 1) a → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lvkpfrccBody sr2lvkpfrccT
  light_call (hS1 μ fun _ _ => rfl) with r1 μ1 ⟨-, T1f, K1⟩
  have U1 : ∀ a, Sr2lvkpfrccU PBx CTX DIGA (MPRE + numR * numJ * 1) a → μ1 a = μ a :=
    fun a hU => sr2lvkpfrcc_keep K1 hU.1 (by obtain ⟨_, h⟩ := hU; omega)
  light_call (hS2 μ1 U1) with r2 μ2 ⟨-, T2f, K2⟩
  have U2 : ∀ a, Sr2lvkpfrccU PBx CTX DIGA (MPRE + numR * numJ * 1) a → μ2 a = μ a :=
    fun a hU => (sr2lvkpfrcc_keep K2 hU.1 (by obtain ⟨_, h⟩ := hU; omega)).trans (U1 a hU)
  light_call (hS3 μ2 U2) with r3 μ3 ⟨-, T3f, K3⟩
  have U3 : ∀ a, Sr2lvkpfrccU PBx CTX DIGA (MPRE + numR * numJ * 1) a → μ3 a = μ a :=
    fun a hU => (sr2lvkpfrcc_keep K3 hU.1 (by obtain ⟨_, h⟩ := hU; omega)).trans (U2 a hU)
  light_call (hS4 μ3 U3) with r4 μ4 ⟨-, T4f, K4⟩
  have U4 : ∀ a, Sr2lvkpfrccU PBx CTX DIGA (MPRE + numR * numJ * 1) a → μ4 a = μ a :=
    fun a hU => (sr2lvkpfrcc_keep K4 hU.1 (by obtain ⟨_, h⟩ := hU; omega)).trans (U3 a hU)
  light_call (hS5 μ4 U4) with r5 μ5 ⟨-, T5f, K5⟩
  have U5 : ∀ a, Sr2lvkpfrccU PBx CTX DIGA (MPRE + numR * numJ * 1) a → μ5 a = μ a :=
    fun a hU => (sr2lvkpfrcc_keep K5 hU.1 (by obtain ⟨_, h⟩ := hU; omega)).trans (U4 a hU)
  light_call (hS6 μ5 U5) with r6 μ6 ⟨-, T6f, K6⟩
  have U6 : ∀ a, Sr2lvkpfrccU PBx CTX DIGA (MPRE + numR * numJ * 1) a → μ6 a = μ a :=
    fun a hU => (sr2lvkpfrcc_keep K6 hU.1 (by obtain ⟨_, h⟩ := hU; omega)).trans (U5 a hU)
  light_call (hS7 μ6 U6) with r7 μ7 ⟨-, T7f, K7⟩
  have U7 : ∀ a, Sr2lvkpfrccU PBx CTX DIGA (MPRE + numR * numJ * 1) a → μ7 a = μ a :=
    fun a hU => (sr2lvkpfrcc_keep K7 hU.1 (by obtain ⟨_, h⟩ := hU; omega)).trans (U6 a hU)
  light_set (0 : ℤ)
  refine ⟨rfl, fun l₁ h1 l₂ h2 c h3 => ?_, fun l₁ h1 l₂ h2 c h3 => ?_,
    fun l₁ h1 l₂ h2 c h3 => ?_, fun l₁ h1 l₂ h2 c h3 => ?_, fun l₁ h1 l₂ h2 c h3 => ?_,
    fun l₁ h1 l₂ h2 c h3 => ?_, fun l₁ h1 l₂ h2 c h3 => ?_, U7⟩
  all_goals have hx := sr2lvkpfrcc_ix h1 h2 h3
  · exact (sr2lvkpfrcc_keep K7 (by omega) (by omega)).trans <| (sr2lvkpfrcc_keep K6 (by omega) (by omega)).trans <| (sr2lvkpfrcc_keep K5 (by omega) (by omega)).trans <| (sr2lvkpfrcc_keep K4 (by omega) (by omega)).trans <| (sr2lvkpfrcc_keep K3 (by omega) (by omega)).trans <| (sr2lvkpfrcc_keep K2 (by omega) (by omega)).trans <| T1f l₁ h1 l₂ h2 c h3
  · exact (sr2lvkpfrcc_keep K7 (by omega) (by omega)).trans <| (sr2lvkpfrcc_keep K6 (by omega) (by omega)).trans <| (sr2lvkpfrcc_keep K5 (by omega) (by omega)).trans <| (sr2lvkpfrcc_keep K4 (by omega) (by omega)).trans <| (sr2lvkpfrcc_keep K3 (by omega) (by omega)).trans <| T2f l₁ h1 l₂ h2 c h3
  · exact (sr2lvkpfrcc_keep K7 (by omega) (by omega)).trans <| (sr2lvkpfrcc_keep K6 (by omega) (by omega)).trans <| (sr2lvkpfrcc_keep K5 (by omega) (by omega)).trans <| (sr2lvkpfrcc_keep K4 (by omega) (by omega)).trans <| T3f l₁ h1 l₂ h2 c h3
  · exact (sr2lvkpfrcc_keep K7 (by omega) (by omega)).trans <| (sr2lvkpfrcc_keep K6 (by omega) (by omega)).trans <| (sr2lvkpfrcc_keep K5 (by omega) (by omega)).trans <| T4f l₁ h1 l₂ h2 c h3
  · exact (sr2lvkpfrcc_keep K7 (by omega) (by omega)).trans <| (sr2lvkpfrcc_keep K6 (by omega) (by omega)).trans <| T5f l₁ h1 l₂ h2 c h3
  · exact (sr2lvkpfrcc_keep K7 (by omega) (by omega)).trans <| T6f l₁ h1 l₂ h2 c h3
  · exact T7f l₁ h1 l₂ h2 c h3

end APSPResearch.Modular.SharedRows

end
end

module

public import Submission.M104
public import Submission.M110
public import Submission.M116
public import Submission.M117
public import Submission.M118
public import Submission.M120
public import Submission.M123
public import Submission.M124
public import Submission.M13
public meta import Submission.M3
public import Submission.M39
public import Submission.M40
public import Submission.M51
public import Submission.M54
public import Submission.M72
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# Shared-Rows Root Primary Foreign-Debit Descriptor Loop (`ModSrRootPrimaryPlanRdesc`)

1. Copies the 96-word shared template `RDESC_TMPL[0..95]` into `RDESC_BASE + 96 * p + 0..95`.
2.
3. Patches all 33 per-piece descriptor slots from `PMETA[14 * p + 0..13]` and the 7 map pointers.
4. Stores `nPieces` at `NPIECES_CELL` and returns `nPieces`.

Total step count: `O(nPieces * (numI + maxR * maxJ + 1))` with **full memory preservation** outside
`(VR_MAP_ALL..DELTA_ALL, RDESC_BASE, NPIECES_CELL)`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Per-Piece Metadata & Patched 96-Word Descriptor -/

/-- Pure-math 14-word metadata record for a single compressed root foreign-tuple piece `p`. -/
structure SrRootPieceMeta (nB numI nJ : ℕ) where
  mode : ℕ
  R_rect : ℕ
  I_slab : ℕ
  J_rect : ℕ
  rStart : ℕ
  iStart : ℕ
  jStart : ℕ
  TUP_VD : ℕ
  COL_OK : ℕ
  COL_AD : ℕ
  fam : ℕ
  e : ℕ
  w_c : ℕ
  Q_c : ℕ
  hR : rStart + R_rect ≤ nB
  hI : iStart + I_slab ≤ numI
  hJ : jStart + J_rect ≤ nJ




/-! ## 2. Generic Patch-List Statement & Verification -/






/-! ## 3. End-to-End Verification (`srBuildRdescLoop_ends`) -/



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Root Primary Top-Level Driver & Rate Reduction (`ModSrRootPrimaryPlanTop`)

```lean
theorem srFastRootSolverRate_of_planFactory
    (hF : ∀ ε : ℝ, 0 < ε → Nonempty (SrRootPrimaryPlanFactory ε)) :
    SrFastRootSolverRate
```
Key components:
1. **`srSolvesN_behind`**: `Meets` transport across `Program.behind P_pre P_a ++ R`.
2. **`srRootReadTupleOfCsr`**: extracts `(readBlk, readI, readD)` from `csr : SrListCsr (rootInstOfListInst x w) μ1`,
   proving injectivity of `(readBlk, readI)`, surjectivity, per-read solution cap `≤ x.K`, and
   `R = 0 → srFilteredRootSols x w = ∅`.
3. **`SrRootPrimaryPlanFactory`**: modular contract for `(P_plan, iPlan, iBins, iDebits)` at `srCeilExp + ε`.
4. **`srRootPrimarySolveBody` / `srRootPrimarySolveProg`**:
   - `K = 0` → returns `0` immediately;
   - `1 ≤ K ≤ K_thresh(n)` → runs `srMaskRootTBody` → `srBuildRootReadsBody` (`R = 0` shortcut) →
     `srBuildReadIdxBody` → `srBuildPrimeCandsBody` → `srRootDemHistBody` → writes 26-word `TALLY_CTX` →
     `srOracleFreeRecoveryLoopBody` (`srRootPrimaryTallyBody` + `hpresF`) → `srKnownToSubSolsBody`.
5. **`srFastRootSolverRate_of_planFactory`**: proves `PolyNeedN`, unconditional `SrRootSolverSpec`
   for all `K`, and `C * n^(srCeilExp + ε)` asymptotic rate via `srRootPrimary_asymptotic_total_le`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light Filter

/-! ## 1. `Program.behind` Transport & Root CSR Read Extraction -/

lemma srSolvesN_behind {task : TaskN} {P_pre P_a R : Program} {i_a : ℕ}
    {T_a : List ℕ → ℕ} {need_a : List ℕ → Need}
    (hSol : SolvesN task P_a i_a T_a need_a)
    {lim : Limits} {dp : ℕ} {x : task.Inst} {μ : ℕ → ℤ} {fr : ℕ}
    (hpre : task.Pre x μ fr) (hneed : (need_a (task.pars x)).Ok lim fr dp) :
    Meets lim (Program.behind P_pre P_a ++ R) (i_a + P_pre.length) dp
      (task.args x ++ [(fr : ℤ)]) μ (T_a (task.pars x))
      (fun r μ' => task.Post x μ fr r μ') := by
  obtain ⟨body, hget, hend⟩ := hSol
  have h1 := hend [] lim dp x μ fr hpre hneed
  rw [List.append_nil] at h1
  exact ⟨body.shift P_pre.length,
    by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp (Program.getElem?_behind_right P_pre hget)).1]
       exact Program.getElem?_behind_right P_pre hget,
    h1.shift_append P_pre R⟩

lemma srCsrReadBlk_exists {nB numI nJ w : ℕ} {inst : SrListInst nB numI nJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (p : Fin (csr.eOff nB)) :
    ∃ v : Fin nB, csr.eOff v.val ≤ p.val ∧ p.val < csr.eOff (v.val + 1) := by
  have hrec : ∀ k ≤ nB, p.val < csr.eOff k → ∃ v < k, csr.eOff v ≤ p.val ∧ p.val < csr.eOff (v + 1) := by
    intro k; induction k with
    | zero => intro _ h; rw [csr.heOff_zero] at h; omega
    | succ k ih =>
      intro hk hlt
      by_cases hle : csr.eOff k ≤ p.val
      · exact ⟨k, Nat.lt_succ_self k, hle, hlt⟩
      · obtain ⟨v, hv, h1, h2⟩ := ih (by omega) (by omega)
        exact ⟨v, by omega, h1, h2⟩
  obtain ⟨v, hv, h1, h2⟩ := hrec nB le_rfl p.isLt
  exact ⟨⟨v, hv⟩, h1, h2⟩

/-- Unique block index `v < n` owning read position `p < csr.eOff n`. -/
noncomputable def srCsrReadBlk {nB numI nJ w : ℕ} {inst : SrListInst nB numI nJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (p : Fin (csr.eOff nB)) : Fin nB := by
  classical exact Classical.choose (srCsrReadBlk_exists csr p)

lemma srCsrReadBlk_spec {nB numI nJ w : ℕ} {inst : SrListInst nB numI nJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (p : Fin (csr.eOff nB)) :
    csr.eOff (srCsrReadBlk csr p).val ≤ p.val ∧ p.val < csr.eOff ((srCsrReadBlk csr p).val + 1) := by
  classical exact Classical.choose_spec (srCsrReadBlk_exists csr p)

lemma srCsrRead_root_props {x : ListInst} {w fr : ℕ} {μ μ1 : ℕ → ℤ}
    (hpre : x.Pre μ fr) (hq : x.q = 2 ^ w) (csr : SrListCsr (rootInstOfListInst x w) μ1) :
    let R := csr.eOff x.n
    let readBlk : Fin R → Fin x.n := srCsrReadBlk csr
    let readI : Fin R → Fin x.n := fun r => csr.eI r.val
    let readD : Fin R → ZMod (2 ^ w) := fun r => csr.eD r.val
    let allSols := srInstSolSetMasked (rootInstOfListInst x w) (srRootEyMask x) readBlk readI readD
    R ≤ x.n * x.n ∧
    Function.Injective (fun r : Fin R => (readBlk r, readI r)) ∧
    Function.Injective (fun r : Fin R => (readBlk r, readI r, readD r)) ∧
    (∀ r : Fin R, readD r ∈ (rootInstOfListInst x w).E (readBlk r) (readI r)) ∧
    (∀ (v i : Fin x.n) (d : ZMod (2 ^ w)), d ∈ (rootInstOfListInst x w).E v i →
      ∃ r : Fin R, readBlk r = v ∧ readI r = i ∧ readD r = d) ∧
    (∀ r : Fin R, (allSols r).card ≤ x.K) ∧
    (∀ (r : Fin R) (u : ℕ), u ∈ allSols r → u < x.n) ∧
    (R = 0 → srFilteredRootSols x w = ∅) := by
  intro R readBlk readI readD allSols
  have hR_le : R ≤ x.n * x.n := by
    have h1 := csr.eOff_le x.n le_rfl
    simpa [rootInstOfListInst, SrListInst.ofRoot] using h1
  have hmem : ∀ r : Fin R, readD r ∈ (rootInstOfListInst x w).E (readBlk r) (readI r) := fun r => by
    have hsp := srCsrReadBlk_spec csr r
    exact csr.he_sound (readBlk r) r.val hsp.1 hsp.2
  have hinj3 : Function.Injective (fun r : Fin R => (readBlk r, readI r, readD r)) := by
    intro r1 r2 heq
    have hv : readBlk r1 = readBlk r2 := congrArg Prod.fst heq
    have hi : readI r1 = readI r2 := congrArg (fun p => p.2.1) heq
    have hd : readD r1 = readD r2 := congrArg (fun p => p.2.2) heq
    have hsp1 := srCsrReadBlk_spec csr r1
    have hsp2 := srCsrReadBlk_spec csr r2
    dsimp only [readBlk] at hv; rw [hv] at hsp1
    exact Fin.ext (csr.he_nodup (readBlk r2) r1.val r2.val hsp1.1 hsp1.2 hsp2.1 hsp2.2 hi hd)
  have hinj2 : Function.Injective (fun r : Fin R => (readBlk r, readI r)) := by
    intro r1 r2 heq
    have hv : readBlk r1 = readBlk r2 := congrArg Prod.fst heq
    have hi : readI r1 = readI r2 := congrArg Prod.snd heq
    have hm1 := hmem r1; have hm2 := hmem r2
    rw [hv, hi] at hm1
    have hd : readD r1 = readD r2 := by
      simp only [rootInstOfListInst, SrListInst.ofRoot] at hm1 hm2
      split_ifs at hm1 hm2 with h
      · exact (Finset.mem_singleton.mp hm1).trans (Finset.mem_singleton.mp hm2).symm
      · simp at hm1
    exact hinj3 (Prod.ext hv (Prod.ext hi hd))
  have hsurj : ∀ (v i : Fin x.n) (d : ZMod (2 ^ w)), d ∈ (rootInstOfListInst x w).E v i →
      ∃ r : Fin R, readBlk r = v ∧ readI r = i ∧ readD r = d := by
    intro v i d hd
    obtain ⟨p, hp1, hp2, hpi, hpd⟩ := csr.he_complete v i d hd
    have hp_lt : p < R := by
      have hmono : ∀ a b, a ≤ b → b ≤ x.n → csr.eOff a ≤ csr.eOff b := by
        intro a b hab hb; induction b with
        | zero => rw [Nat.le_zero.mp hab]
        | succ b ih =>
          rcases Nat.le_succ_iff.mp hab with hle | rfl
          · exact le_trans (ih hle (by omega)) (csr.heOff_mono b (by omega))
          · exact le_rfl
      exact lt_of_lt_of_le hp2 (hmono (v.val + 1) x.n v.isLt le_rfl)
    let rF : Fin R := ⟨p, hp_lt⟩
    have hblk_eq : readBlk rF = v := by
      have hsp := srCsrReadBlk_spec csr rF
      have hmono : ∀ a b, a ≤ b → b ≤ x.n → csr.eOff a ≤ csr.eOff b := by
        intro a b hab hb; induction b with
        | zero => rw [Nat.le_zero.mp hab]
        | succ b ih =>
          rcases Nat.le_succ_iff.mp hab with hle | rfl
          · exact le_trans (ih hle (by omega)) (csr.heOff_mono b (by omega))
          · exact le_rfl
      apply Fin.ext; by_contra hne
      dsimp only [readBlk, rF] at hsp hne ⊢
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have := hmono ((srCsrReadBlk csr ⟨p, hp_lt⟩).val + 1) v.val hlt (Nat.le_of_lt v.isLt); omega
      · have := hmono (v.val + 1) (srCsrReadBlk csr ⟨p, hp_lt⟩).val hgt (Nat.le_of_lt (srCsrReadBlk csr ⟨p, hp_lt⟩).isLt); omega
    exact ⟨rF, hblk_eq, hpi, hpd⟩
  have hlt_n : ∀ (r : Fin R) (u : ℕ), u ∈ allSols r → u < x.n := by
    intro r u hu
    simp only [allSols, srInstSolSetMasked, Finset.mem_image] at hu
    rcases hu with ⟨j, _, rfl⟩; exact j.isLt
  have hcap : ∀ r : Fin R, (allSols r).card ≤ x.K := by
    intro r
    have hE := hmem r
    have hRQ : mget x.RQ x.n (readBlk r).val (readI r).val = 1 := by
      simp only [rootInstOfListInst, SrListInst.ofRoot] at hE
      split_ifs at hE with h
      · exact of_decide_eq_true h
      · simp at hE
    have hcap_x := hpre.cap (readBlk r).val (readBlk r).isLt (readI r).val (readI r).isLt hRQ
    have hcard_inj : (allSols r).card ≤
        ((listSols x).filter fun t => t.1 = (readBlk r).val ∧ t.2.1 = (readI r).val).card := by
      refine Finset.card_le_card_of_injOn (fun u => ((readBlk r).val, (readI r).val, u)) ?_ ?_
      · intro u hu
        dsimp only [allSols, srInstSolSetMasked] at hu
        rw [Finset.mem_coe, Finset.mem_image] at hu
        rcases hu with ⟨j, hjf, rfl⟩
        rw [Finset.mem_filter] at hjf
        rcases hjf with ⟨_, hey, hL⟩
        have hs : (⟨readBlk r, readI r, readD r, j, (rootInstOfListInst x w).T (readI r) j - readD r⟩ :
            SrSol x.n x.n x.n w) ∈ srListSols (rootInstOfListInst x w) := by
          rw [mem_srListSols]; exact ⟨hE, hL, by ring⟩
        have hsr := (mem_srListSols_ofRoot _ _ _ _ _ _).mp hs
        have hEY1 : mget x.EY x.n j.val (readI r).val = 1 := by
          unfold srRootEyMask at hey; exact of_decide_eq_true hey
        have hXnn := (rootCodec_mget_in hpre.lenX hpre.inX (readBlk r).isLt j.isLt).1
        have hYnn := (rootCodec_mget_in hpre.lenY hpre.inY j.isLt (readI r).isLt).1
        have hZnn := (rootCodec_mget_in hpre.lenZ hpre.inZ (readBlk r).isLt (readI r).isLt).1
        have hsum := hsr.2.2.2.2
        simp only [hEY1, ↓reduceIte] at hsum
        rw [rootCodec_zmod_eq_iff_mod, Int.toNat_of_nonneg hXnn, Int.toNat_of_nonneg hYnn,
          Int.toNat_of_nonneg hZnn] at hsum
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨?_, rfl, rfl⟩
        rw [listSols, Finset.mem_filter]
        exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (readBlk r).isLt,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (readI r).isLt, Finset.mem_range.mpr j.isLt⟩⟩,
          hRQ, by simpa using hsr.2.2.1, hEY1, hq ▸ hsum⟩
      · intro u1 _ u2 _ h; exact congrArg (fun t => t.2.2) h
    exact le_trans hcard_inj hcap_x
  have hR0 : R = 0 → srFilteredRootSols x w = ∅ := by
    intro h0; rw [Finset.eq_empty_iff_forall_notMem]
    intro s hs
    have hsRoot := (Finset.mem_filter.mp hs).1
    obtain ⟨r, _⟩ := hsurj s.v s.i s.d ((mem_srListSols _ _).mp hsRoot).1
    have := r.isLt; omega
  exact ⟨hR_le, hinj2, hinj3, hmem, hsurj, hcap, hlt_n, hR0⟩

/-! ## 2. Modular Per-Tally Planner Factory (`SrRootPrimaryPlanFactory`) -/

/-- Exact 26-word static context layout at `TALLY_CTX`:
- `0..6`: `SrRootPrimaryTallyCtx` (`R, BDESC_BASE, RDESC_BASE, RAW_OUT, ACC_CNT, ACC_SUM, NPIECES_CELL`)
- `7..25`: static root parameters & buffers for `iPlan`
  (`n, q, w+1, K, B, T_TAB, E_OFF, E_I, E_D, L_OFF, L_VAL, EY, T_MASKED, READ_BLK, READ_I, READ_D, READ_IDX, H_FULL, PLAN_SCR`). -/
def srRootPlanCtxMem {R B : ℕ} (ctx : SrRootPrimaryTallyCtx R B)
    (n q w K T_TAB E_OFF E_I E_D L_OFF L_VAL EY T_MASKED READ_BLK READ_I READ_D READ_IDX H_FULL PLAN_SCR : ℕ)
    (μ : ℕ → ℤ) : Prop :=
  μ (ctx.TALLY_CTX + 0) = (R : ℤ) ∧
  μ (ctx.TALLY_CTX + 1) = (ctx.BDESC_BASE : ℤ) ∧
  μ (ctx.TALLY_CTX + 2) = (ctx.RDESC_BASE : ℤ) ∧
  μ (ctx.TALLY_CTX + 3) = (ctx.RAW_OUT : ℤ) ∧
  μ (ctx.TALLY_CTX + 4) = (ctx.ACC_CNT : ℤ) ∧
  μ (ctx.TALLY_CTX + 5) = (ctx.ACC_SUM : ℤ) ∧
  μ (ctx.TALLY_CTX + 6) = (ctx.NPIECES_CELL : ℤ) ∧
  μ (ctx.TALLY_CTX + 7) = (n : ℤ) ∧
  μ (ctx.TALLY_CTX + 8) = (q : ℤ) ∧
  μ (ctx.TALLY_CTX + 9) = ((w + 1 : ℕ) : ℤ) ∧
  μ (ctx.TALLY_CTX + 10) = (K : ℤ) ∧
  μ (ctx.TALLY_CTX + 11) = (B : ℤ) ∧
  μ (ctx.TALLY_CTX + 12) = (T_TAB : ℤ) ∧
  μ (ctx.TALLY_CTX + 13) = (E_OFF : ℤ) ∧
  μ (ctx.TALLY_CTX + 14) = (E_I : ℤ) ∧
  μ (ctx.TALLY_CTX + 15) = (E_D : ℤ) ∧
  μ (ctx.TALLY_CTX + 16) = (L_OFF : ℤ) ∧
  μ (ctx.TALLY_CTX + 17) = (L_VAL : ℤ) ∧
  μ (ctx.TALLY_CTX + 18) = (EY : ℤ) ∧
  μ (ctx.TALLY_CTX + 19) = (T_MASKED : ℤ) ∧
  μ (ctx.TALLY_CTX + 20) = (READ_BLK : ℤ) ∧
  μ (ctx.TALLY_CTX + 21) = (READ_I : ℤ) ∧
  μ (ctx.TALLY_CTX + 22) = (READ_D : ℤ) ∧
  μ (ctx.TALLY_CTX + 23) = (READ_IDX : ℤ) ∧
  μ (ctx.TALLY_CTX + 24) = (H_FULL : ℤ) ∧
  μ (ctx.TALLY_CTX + 25) = (PLAN_SCR : ℤ)

/-- Modular factory interface for the per-tally dynamic planner + outer-bin + debit engine
at target exponent `srCeilExp + ε`. -/
structure SrRootPrimaryPlanFactory (ε : ℝ) where
  N0 : ℕ
  M : ℕ
  kThreshNum : ℕ
  P_plan : Program
  iPlan : ℕ
  iBins : ℕ
  iDebits : ℕ
  tPlan : ℕ → ℕ → ℕ → ℕ
  tBins : ℕ → ℕ → ℕ → ℕ
  tDebits : ℕ → ℕ → ℕ → ℕ
  planNeed : List ℕ → Need
  hN0 : 16 ≤ N0
  hM : 1 ≤ M
  hkThresh_lo : 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 - 31840987000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 < kThreshNum
  hkThresh_hi : kThreshNum < 90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  hPoly : PolyNeedN planNeed
  hPlanSpec :
    ∀ (Rext : Program) (lim : Limits) (dp : ℕ) (x : ListInst) (w fr : ℕ)
      (μ _μ1 μ2 : ℕ → ℤ)
      (csr : SrListCsr (rootInstOfListInst x w) μ2)
      (R B : ℕ)
      (ctx : SrRootPrimaryTallyCtx R B)
      (T_MASKED READ_BLK READ_I READ_D READ_IDX H_FULL PLAN_SCR : ℕ)
      (readBlk readI : Fin R → Fin x.n) (readD : Fin R → ZMod (2 ^ w))
      (tallyStatic tallyOut : ℕ → Prop),
      x.Pre μ fr → x.q = 2 ^ w →
      N0 ≤ x.n → srQWinLo x.n ≤ x.q → x.q ≤ 16 * srQWinLo x.n →
      1 ≤ x.K → x.K ≤ 2 ^ ((Nat.log2 x.n * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) →
      1 ≤ R → R ≤ x.n * x.n → B = Nat.log2 (8 * x.K) + 1 →
      (planNeed [x.n, x.q, x.K]).Ok lim PLAN_SCR (dp + 1) →
      srRootPlanCtxMem ctx x.n x.q w x.K csr.T_TAB csr.E_OFF csr.E_I csr.E_D csr.L_OFF csr.L_VAL
        x.ey T_MASKED READ_BLK READ_I READ_D READ_IDX H_FULL PLAN_SCR μ2 →
      (∀ i j : Fin x.n, μ2 (T_MASKED + i.val * x.n + j.val) =
        if srRootEyMask x i j = true then (((rootInstOfListInst x w).T i j).val : ℤ) else -1) →
      (∀ r : Fin R, μ2 (READ_BLK + r.val) = ((readBlk r).val : ℤ) ∧
        μ2 (READ_I + r.val) = ((readI r).val : ℤ) ∧
        μ2 (READ_D + r.val) = ((readD r).val : ℤ)) →
      (∀ r : Fin R, μ2 (READ_IDX + (readBlk r).val * x.n + (readI r).val) = (r.val : ℤ)) →
      (∀ (v j : Fin x.n) (δ : ZMod (2 ^ w)),
        μ2 (H_FULL + (v.val * x.n + j.val) * x.q + δ.val) =
          (srDemHist (rootInstOfListInst x w) (srRootEyMask x) w v j δ : ℤ)) →
      (∀ a < fr, μ2 a = μ a) →
      (∀ a, tallyStatic a ↔ a < ctx.TALLY_CTX + 32) →
      (∀ a, tallyOut a ↔ ctx.RAW_OUT - 3 * (x.n * x.n * 2 ^ B) ≤ a) →
      ctx.RAW_OUT + 2 * (x.n * x.n * 2 ^ B) = ctx.ACC_CNT →
      ctx.ACC_CNT + x.n * x.n * 2 ^ B = ctx.ACC_SUM →
      ctx.ACC_SUM + x.n * x.n * 2 ^ B = ctx.NPIECES_CELL →
      ctx.NPIECES_CELL + 1 = ctx.BDESC_BASE →
      ctx.BDESC_BASE + 56 * (x.n * x.n) = ctx.RDESC_BASE →
      ctx.RDESC_BASE + 96 * (x.n * x.n) = PLAN_SCR →
      ctx.TALLY_CTX + 32 ≤ ctx.RAW_OUT - 3 * (x.n * x.n * 2 ^ B) →
      SrRootPrimaryPlanSpec lim (P_plan ++ Rext) iPlan iBins iDebits (n := x.n)
        ctx (srInstSolSetMasked (rootInstOfListInst x w) (srRootEyMask x) readBlk readI readD)
        (tPlan x.n x.q x.K) (tBins x.n x.q x.K) (tDebits x.n x.q x.K)
        tallyStatic tallyOut μ2 dp
  hRate :
    ∃ (C_bins C_deb C_plan : ℝ) (K_B K_D : ℕ),
      0 ≤ C_bins ∧ 0 ≤ C_deb ∧ 0 ≤ C_plan ∧
      ∀ᶠ n : ℕ in atTop, ∀ q K : ℕ,
        (n : ℝ) ^ (srP : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ 4 * (n : ℝ) ^ (srP : ℝ) →
        1 ≤ K → K ≤ 2 ^ ((Nat.log2 n * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) →
        (tPlan n q K : ℝ) ≤ C_plan * (n : ℝ) ^ srCeilExp ∧
        (tBins n q K : ℝ) ≤ C_bins * (Real.log n + 1) ^ K_B * (n : ℝ) ^ srCeilExp ∧
        (tDebits n q K : ℝ) ≤ C_deb * (Real.log n + 1) ^ K_D * (n : ℝ) ^ (srCeilExp + ε / 2)

/-! ## 3. Top-Level 15-Arg Root Solver (`srRootPrimarySolveBody`) -/

/-- Exact threshold `K_thresh(n) = 2 ^ ((Nat.log2 n * kThreshNum) / 10^98)`. -/
def srRootKThresh (kThreshNum n : ℕ) : ℕ :=
  2 ^ ((Nat.log2 n * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Top-level 15-arg root solver body (`SrRootSolverSpec` contract).
Entry locals (`0..14`):
`0: n, 1: q, 2: K, 3: w+1, 4: PARAM_OUT, 5: T_TAB, 6: E_OFF, 7: E_I, 8: E_D,`
`9: L_OFF, 10: L_VAL, 11: POW2, 12: SOLS_OUT, 13: SCRATCH, 14: EY`. -/
def srRootPrimarySolveBody (C_p kThreshNum iLog2 iDiv iPow2S iFall iMaskT iBuildReads
    iBuildReadIdx iPrimeCands iDemHist iRecov iKnownToSols : ℕ) : Stmt :=
  .ite (v 2 =' k 0)
    (.set 0 (k 0))
    (-- Compute K_thresh = 2 ^ ((M[PARAM_OUT + 0] * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     .set 15 (M (v 4)) ;; -- logN
     .call iDiv [v 15 *' k kThreshNum, k 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000] 16 ;; -- kExp
     .call iPow2S [v 16] 17 ;; -- K_thresh
     .ite (v 17 <' v 2)
       (.call iFall [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14] 0)
       (-- Fast path: 1 ≤ K ≤ K_thresh
        .set 18 (v 15 +' k 1) ;; -- L = logN + 1
        .call iLog2 [k 8 *' v 2] 19 ;;
        .set 19 (v 19 +' k 1) ;; -- B = Nat.log2 (8 * K) + 1
        .call iPow2S [v 19] 20 ;; -- twoB = 2 ^ B
        .call iLog2 [v 18] 21 ;; -- logL
        .call iLog2 [k C_p *' v 18 *' v 18 *' v 18 *' (v 21 +' k 2)] 22 ;;
        .set 22 (v 22 +' k 1) ;; -- M_p = srPrimeExpOf C_p L
        .call iPow2S [v 22] 23 ;; -- powMp = 2 ^ M_p
        .set 24 (v 23 *' v 23) ;; -- pow2Mp = powMp * powMp
        .call iPow2S [v 18] 25 ;; -- nPow = 2 ^ L
        .set 26 (v 0 *' v 0) ;;   -- nn = n * n
        -- Monotonic arena above SCRATCH (v 13)
        .set 27 (v 13) ;;                         -- T_MASKED
        .set 28 (v 27 +' v 26) ;;                 -- READ_BLK
        .set 29 (v 28 +' v 26) ;;                 -- READ_I
        .set 30 (v 29 +' v 26) ;;                 -- READ_D
        .set 31 (v 30 +' v 26) ;;                 -- READ_IDX
        .set 32 (v 31 +' v 26) ;;                 -- CANDS
        .set 33 (v 32 +' k 2 *' v 24) ;;          -- SIEVE_SCR
        .set 34 (v 33 +' k 2 *' v 23) ;;          -- PHI
        .set 35 (v 34 +' k 1) ;;                  -- X_OUT
        .set 36 (v 35 +' v 25 *' v 25 *' v 1) ;;  -- Y_OUT
        .set 37 (v 36 +' v 25 *' v 25 *' v 1) ;;  -- Z_OUT
        .set 38 (v 37 +' v 25 *' v 25 *' (k 2 *' v 1 -' k 1)) ;; -- H_FULL (= ipFr)
        .set 39 (v 38 +' v 26 *' v 1) ;;          -- TALLY_CTX
        .set 40 (v 39 +' k 32) ;;                 -- KNOWN
        .set 41 (v 40 +' k 2 *' (v 26 *' v 2 +' v 26 *' v 20)) ;; -- POOL_OUT
        .set 42 (v 41 +' v 0) ;;                  -- CHOSEN
        .set 43 (v 42 +' k 2 *' v 19) ;;          -- COLL_ARR
        .set 44 (v 43 +' v 24) ;;                 -- AUX
        .set 45 (v 44 +' k 2 *' v 18 +' v 22 +' k 3 *' v 0) ;; -- COLL_OUT
        .set 46 (v 45 +' k 1) ;;                  -- BUCKETS (= TALLY_OUT_START)
        .set 47 (v 46 +' k 3 *' v 26 *' v 20) ;;  -- RAW_OUT
        .set 48 (v 47 +' k 2 *' v 26 *' v 20) ;;  -- ACC_CNT
        .set 49 (v 48 +' v 26 *' v 20) ;;         -- ACC_SUM
        .set 50 (v 49 +' v 26 *' v 20) ;;         -- NPIECES_CELL
        .set 51 (v 50 +' k 1) ;;                  -- BDESC_BASE
        .set 52 (v 51 +' k 56 *' v 26) ;;         -- RDESC_BASE
        .set 53 (v 52 +' k 96 *' v 26) ;;         -- PLAN_SCR
        -- Stage 1: T_MASKED & root reads
        .call iMaskT [v 0, v 5, v 14, v 27] 54 ;;
        .call iBuildReads [v 0, v 6, v 7, v 8, v 28, v 29, v 30] 54 ;; -- R
        .ite (v 54 =' k 0)
          (.set 0 (k 0))
          (-- Stage 2: READ_IDX, prime cands, demand histogram
           .call iBuildReadIdx [v 0, v 54, v 28, v 29, v 31] 55 ;;
           .call iPrimeCands [v 22, v 32, v 33] 55 ;; -- C
           .call iDemHist [v 0, v 25, v 1, k 2, v 18, v 6, v 7, v 8, v 27,
                           v 34, v 35, v 36, v 37, v 38, v 38] 56 ;;
           -- Stage 3: write 26-word TALLY_CTX
           .store (v 39 +' k 0) (v 54) ;;  .store (v 39 +' k 1) (v 51) ;;
           .store (v 39 +' k 2) (v 52) ;;  .store (v 39 +' k 3) (v 47) ;;
           .store (v 39 +' k 4) (v 48) ;;  .store (v 39 +' k 5) (v 49) ;;
           .store (v 39 +' k 6) (v 50) ;;  .store (v 39 +' k 7) (v 0) ;;
           .store (v 39 +' k 8) (v 1) ;;   .store (v 39 +' k 9) (v 3) ;;
           .store (v 39 +' k 10) (v 2) ;;  .store (v 39 +' k 11) (v 19) ;;
           .store (v 39 +' k 12) (v 5) ;;  .store (v 39 +' k 13) (v 6) ;;
           .store (v 39 +' k 14) (v 7) ;;  .store (v 39 +' k 15) (v 8) ;;
           .store (v 39 +' k 16) (v 9) ;;  .store (v 39 +' k 17) (v 10) ;;
           .store (v 39 +' k 18) (v 14) ;; .store (v 39 +' k 19) (v 27) ;;
           .store (v 39 +' k 20) (v 28) ;; .store (v 39 +' k 21) (v 29) ;;
           .store (v 39 +' k 22) (v 30) ;; .store (v 39 +' k 23) (v 31) ;;
           .store (v 39 +' k 24) (v 38) ;; .store (v 39 +' k 25) (v 53) ;;
           -- Stage 4: oracle-free recovery loop + decode to SOLS_OUT
           .set 56 (M (v 4 +' k 3)) ;; -- nRounds
           .call iRecov [v 56, v 0, v 18, v 19, v 54, v 55, v 22, v 40, v 32,
                         v 41, v 42, v 43, v 46, v 39, v 44, v 45] 57 ;; -- nKnown
           .call iKnownToSols [v 57, v 0, v 1, v 40, v 28, v 29, v 30, v 5, v 12] 0)))

/-- Base scratch cells above `SCRATCH` used before `PLAN_SCR`. -/
def srRootPrimaryTopBaseCells (C_p n q K : ℕ) : ℕ :=
  let L := Nat.log2 n + 1
  let B := Nat.log2 (8 * K) + 1
  let twoB := 2 ^ B
  let M_p := srPrimeExpOf C_p L
  let powMp := 2 ^ M_p
  let pow2Mp := powMp * powMp
  let nPow := 2 ^ L
  let nn := n * n
  5 * nn + 2 * pow2Mp + 2 * powMp + 1 +
  nPow * nPow * q + nPow * nPow * q + nPow * nPow * (2 * q - 1) +
  nn * q + 32 + 2 * (nn * K + nn * twoB) + n + 2 * B + pow2Mp +
  (2 * L + M_p + 3 * n) + 1 +
  7 * nn * twoB + 1 + 56 * nn + 96 * nn + 64

/-- Step budget for `srRootPrimarySolveBody`. -/
def srRootPrimarySolveSteps (C_p kThreshNum : ℕ)
    (T_hist : List ℕ → ℕ) (tPlan tBins tDebits : ℕ → ℕ → ℕ → ℕ) (ps : List ℕ) : ℕ :=
  let n := ps.getD 0 0
  let q := ps.getD 1 0
  let K := ps.getD 2 0
  let w := Nat.log2 q
  let Kth := srRootKThresh kThreshNum n
  if K = 0 then 64
  else if Kth < K then
    srDivNatSteps (Nat.log2 n * kThreshNum) 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 + srPow2ScalarSteps ((Nat.log2 n * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) +
      srRootDirectFallbackSteps n w + 200
  else
    let L := Nat.log2 n + 1
    let B := Nat.log2 (8 * K) + 1
    let twoB := 2 ^ B
    let M_p := srPrimeExpOf C_p L
    let Cmax := 2 ^ M_p * 2 ^ M_p
    let nRounds := Nat.log 4 (n * n * K + 1) + 1
    let nn := n * n
    let T_tally := srRootPrimaryTallySteps nn twoB (tPlan n q K) (tBins n q K) (tDebits n q K)
    let xPars :=
      [(incMixDims [IncFactor.dense 1 1 1 1] 1).BC, (incMixDims [IncFactor.dense 1 1 1 1] 1).AB,
       (incMixDims [IncFactor.dense 1 1 1 1] 1).AC, (incMixDims [IncFactor.dense 1 1 1 1] 1).ACU,
       (incMixDims [IncFactor.dense 1 1 1 1] 1).ABU, (incMixDims [IncFactor.dense 1 1 1 1] 1).CU,
       L, q, n, incSize (incMixDims [IncFactor.dense 1 1 1 1] 1) L q] ++
      incUsPars (incMixUs [IncFactor.dense 1 1 1 1] 1)
    srDivNatSteps (Nat.log2 n * kThreshNum) 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 + srPow2ScalarSteps ((Nat.log2 n * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) +
    srLog2Steps (8 * K) + srPow2ScalarSteps B + srLog2Steps L +
    srLog2Steps (C_p * L ^ 3 * (Nat.log2 L + 2)) + srPow2ScalarSteps M_p + srPow2ScalarSteps L +
    srMaskRootTSteps n + srBuildRootReadsSteps n nn + srBuildReadIdxSteps n nn +
    srBuildPrimeCandsSteps M_p + srRootDemHistSteps n 1 L w nn (T_hist xPars) +
    srOracleFreeRecoverySteps nRounds T_tally n L B Cmax M_p K nn +
    srKnownToSubSolsSteps (nn * K) + 2000

/-- Combined Light-RAM program: `Program.behind P_plan P_hist ++ helpers`. -/
def srRootPrimarySolveProg (C_p kThreshNum : ℕ) (P_plan P_hist : Program)
    (iPlan iBins iDebits iHist : ℕ) : Program :=
  let P0 := Program.behind P_plan P_hist
  let iHist' := iHist + P_plan.length
  let b := P0.length
  let iLog2 := b + 0
  let iDiv := b + 1
  let iPow2S := b + 2
  let iPow2 := b + 3
  let iBin := b + 4
  let iTransEy := b + 5
  let iDictM := b + 6
  let iFall := b + 7
  let iMaskT := b + 8
  let iBuildReads := b + 9
  let iBuildReadIdx := b + 10
  let iSieve := b + 11
  let iPrimeCands := b + 12
  let iPackX := b + 13
  let iPackY := b + 14
  let iExtract := b + 15
  let iDemHist := b + 16
  let iSubAcc := b + 17
  let iAdapt := b + 18
  let iTally := b + 19
  let iHash := b + 20
  let iBitSuf := b + 21
  let iTryPool := b + 22
  let iSubKnown := b + 23
  let iColl := b + 24
  let iSelect := b + 25
  let iBitSelect := b + 26
  let iPeel := b + 27
  let iRecov := b + 28
  let iKnownToSols := b + 29
  P0 ++ [
    srLog2Body,
    srDivNatBody,
    srPow2ScalarBody,
    srPow2Body,
    srBinSearchBody,
    srTransposeEyBody,
    srDirectDictMaskedBody iPow2 iBin,
    srRootDirectFallbackBody iTransEy iDictM,
    srMaskRootTBody,
    srBuildRootReadsBody,
    srBuildReadIdxBody,
    sieveBody,
    srBuildPrimeCandsBody iSieve,
    srPackRootHistXBody,
    srPackRootHistYBody,
    srExtractRootHistFoldBody,
    srRootDemHistBody iPackX iPackY iHist' iExtract,
    srSubAccFromRawBody,
    srAdaptBucketsBody,
    srRootPrimaryTallyBody iPlan iBins iDebits iSubAcc iAdapt,
    srPrimeParityHashBody,
    srBitSufArrBody,
    srBuildTryPoolBody iHash,
    srSubtractKnownBody,
    srOracleFreeCollBody,
    srGreedyBitSelectBody,
    srOracleFreeBitSelectBody iBitSuf iTryPool iTally iSubKnown iColl iSelect,
    srTwoMarkPeelBody,
    srOracleFreeRecoveryLoopBody iBitSelect iTally iSubKnown iPeel,
    srKnownToSubSolsBody,
    srRootPrimarySolveBody C_p kThreshNum iLog2 iDiv iPow2S iFall iMaskT iBuildReads
      iBuildReadIdx iPrimeCands iDemHist iRecov iKnownToSols
  ]

/-- Resource need for `srRootPrimarySolveProg`. -/
def srRootPrimarySolveNeed (C_p kThreshNum : ℕ)
    (need_hist planNeed : List ℕ → Need) (ps : List ℕ) : Need :=
  let n := ps.getD 0 0
  let q := ps.getD 1 0
  let K := ps.getD 2 0
  let L := Nat.log2 n + 1
  let B := Nat.log2 (8 * K) + 1
  let M_p := srPrimeExpOf C_p L
  let xPars :=
    [(incMixDims [IncFactor.dense 1 1 1 1] 1).BC, (incMixDims [IncFactor.dense 1 1 1 1] 1).AB,
     (incMixDims [IncFactor.dense 1 1 1 1] 1).AC, (incMixDims [IncFactor.dense 1 1 1 1] 1).ACU,
     (incMixDims [IncFactor.dense 1 1 1 1] 1).ABU, (incMixDims [IncFactor.dense 1 1 1 1] 1).CU,
     L, q, n, incSize (incMixDims [IncFactor.dense 1 1 1 1] 1) L q] ++
    incUsPars (incMixUs [IncFactor.dense 1 1 1 1] 1)
  let nh := need_hist xPars
  let np := planNeed [n, q, K]
  let base := srRootPrimaryTopBaseCells C_p n q K
  let cells := max (n * n) (base + max nh.cells np.cells)
  let word := max (max nh.word np.word)
    (100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * (Nat.log2 n + 2) + kThreshNum * (Nat.log2 n + 2) +
     4 * (n * n * K + 1) * (n * n * K + 1) + 4 * n * n * (2 ^ B + 1) +
     4 * 2 ^ (2 * M_p) + 4 * 2 ^ L + 4 * q + C_p * L ^ 3 * (Nat.log2 L + 2) + 1024)
  let depth := max nh.depth np.depth + 20
  ⟨word, cells, depth⟩

/-! ## 4. Polynomial Resource Bound (`srRootPrimarySolveNeed_poly`) -/

private lemma sr_getD_le_prod_succ_top (ps : List ℕ) (i : ℕ) :
    ps.getD i 0 + 1 ≤ (ps.map (· + 1)).prod := by
  by_cases hi : i < ps.length
  · rw [List.getD_eq_getElem _ _ hi]
    have hmem : ps[i]'hi + 1 ∈ ps.map (· + 1) := List.mem_map.mpr ⟨ps[i]'hi, List.getElem_mem hi, rfl⟩
    have hpos : ∀ x ∈ ps.map (· + 1), 1 ≤ x := fun x hx => by
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; omega
    have hprod_pos : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → 1 ≤ l.prod := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a t ih => intro h; simp only [List.prod_cons]; have := h a (by simp); have := ih (fun x hx => h x (by simp [hx])); nlinarith
    generalize ps.map (· + 1) = L at hmem hpos
    induction L with
    | nil => simp at hmem
    | cons hd tl ih =>
      simp only [List.prod_cons]
      rcases List.mem_cons.mp hmem with rfl | htl
      · have := hprod_pos tl (fun x hx => hpos x (by simp [hx])); nlinarith
      · have hhd := hpos hd (by simp)
        have := ih htl (fun x hx => hpos x (by simp [hx]))
        nlinarith
  · rw [List.getD_eq_default _ _ (by omega)]
    clear hi; induction ps with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons, List.prod_cons]; nlinarith

set_option maxHeartbeats 800000 in
theorem srRootPrimarySolveNeed_poly {C_p kThreshNum : ℕ}
    {need_hist planNeed : List ℕ → Need}
    (hCp : 0 < C_p) (hHistP : PolyNeedN need_hist) (hPlanP : PolyNeedN planNeed) :
    PolyNeedN (srRootPrimarySolveNeed C_p kThreshNum need_hist planNeed) := by
  obtain ⟨sH, kH, hH⟩ := hHistP
  obtain ⟨sP, kP, hP⟩ := hPlanP
  -- Upper bound for xPars product in terms of P = (ps.map (· + 1)).prod
  have hxPars_prod : ∀ n q : ℕ, ∀ P : ℕ, 1 ≤ P → n + 1 ≤ P → q + 1 ≤ P →
      let L := Nat.log2 n + 1
      let xPars :=
        [(incMixDims [IncFactor.dense 1 1 1 1] 1).BC, (incMixDims [IncFactor.dense 1 1 1 1] 1).AB,
         (incMixDims [IncFactor.dense 1 1 1 1] 1).AC, (incMixDims [IncFactor.dense 1 1 1 1] 1).ACU,
         (incMixDims [IncFactor.dense 1 1 1 1] 1).ABU, (incMixDims [IncFactor.dense 1 1 1 1] 1).CU,
         L, q, n, incSize (incMixDims [IncFactor.dense 1 1 1 1] 1) L q] ++
        incUsPars (incMixUs [IncFactor.dense 1 1 1 1] 1)
      (xPars.map (· + 1)).prod ≤ 2 ^ 20 * P ^ 7 := by
    intro n q P hP1 hnP hqP L xPars
    have hL_le : L ≤ P := by have := Nat.log2_le_self n; omega
    have h2L_le : 2 ^ L ≤ 2 * P := by
      by_cases hn0 : n = 0
      · subst hn0; simp [L]; omega
      · dsimp only [L]; rw [pow_succ']
        have := Nat.log2_self_le hn0; omega
    have hd_eq : incMixDims [IncFactor.dense 1 1 1 1] 1 = ⟨2, 2, 2, 1, 1, 1⟩ := by
      simp [incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow]
    have hus_eq : incUsPars (incMixUs [IncFactor.dense 1 1 1 1] 1) = [1, 1, 1] := by
      decide
    have hsz : incSize ⟨2, 2, 2, 1, 1, 1⟩ L q + 1 ≤ 32 * P ^ 3 := by
      unfold incSize; dsimp only
      have h1 : 2 ^ L * 2 ^ L ≤ 4 * P ^ 2 := by
        calc 2 ^ L * 2 ^ L ≤ (2 * P) * (2 * P) := Nat.mul_le_mul h2L_le h2L_le
          _ = 4 * P ^ 2 := by ring
      have h2 : q ≤ P := by omega
      have h3 : 1 ≤ P ^ 2 := Nat.one_le_pow 2 P hP1
      have h4 : 1 ≤ P ^ 3 := Nat.one_le_pow 3 P hP1
      have h5 : 2 ^ L * 2 ^ L * q ≤ 4 * P ^ 3 := by
        calc 2 ^ L * 2 ^ L * q ≤ (4 * P ^ 2) * P := Nat.mul_le_mul h1 h2
          _ = 4 * P ^ 3 := by ring
      have h6 : 2 ^ L * 2 ^ L * (2 * q - 1) ≤ 8 * P ^ 3 := by
        have hq2 : 2 * q - 1 ≤ 2 * q := by omega
        calc 2 ^ L * 2 ^ L * (2 * q - 1) ≤ 2 ^ L * 2 ^ L * (2 * q) := Nat.mul_le_mul_left _ hq2
          _ = 2 * (2 ^ L * 2 ^ L * q) := by ring
          _ ≤ 8 * P ^ 3 := by omega
      have h7 : 1 ^ L = 1 := one_pow L
      simp only [h7, mul_one, one_mul]
      omega
    have hP1' : L + 1 ≤ 2 * P := by omega
    dsimp only [xPars]
    rw [hd_eq, hus_eq]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have h1 : (2 + 1) * ((2 + 1) * ((2 + 1) * ((1 + 1) * ((1 + 1) * ((1 + 1) *
        ((L + 1) * ((q + 1) * ((n + 1) * ((incSize ⟨2, 2, 2, 1, 1, 1⟩ L q + 1) *
          ((1 + 1) * ((1 + 1) * (1 + 1)))))))))))) ≤
        216 * (2 * P) * P * P * (32 * P ^ 3) * 8 := by
      have hnn : 0 ≤ (2 + 1) * ((2 + 1) * ((2 + 1) * ((1 + 1) * ((1 + 1) * (1 + 1))))) := by omega
      have hprod : (L + 1) * ((q + 1) * ((n + 1) * (incSize ⟨2, 2, 2, 1, 1, 1⟩ L q + 1))) ≤
          (2 * P) * (P * (P * (32 * P ^ 3))) :=
        Nat.mul_le_mul hP1' (Nat.mul_le_mul hqP (Nat.mul_le_mul hnP hsz))
      nlinarith
    have hP6 : P ^ 6 ≤ P ^ 7 := Nat.pow_le_pow_right hP1 (by omega)
    have h2 : 216 * (2 * P) * P * P * (32 * P ^ 3) * 8 = 110592 * P ^ 6 := by ring
    have h3 : 110592 ≤ 2 ^ 20 := by norm_num
    nlinarith
  let c0 := C_p + kThreshNum + 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 + 4096
  let k0 := max (max (7 * kH) (3 * kP)) 16
  let s0 := max (sH + 20 * kH) (max sP (2 * Nat.log2 c0 + 40)) + 20
  refine ⟨s0, k0, fun ps => ?_⟩
  set P := (ps.map (· + 1)).prod
  set n := ps.getD 0 0
  set q := ps.getD 1 0
  set K := ps.getD 2 0
  have hnP : n + 1 ≤ P := sr_getD_le_prod_succ_top ps 0
  have hqP : q + 1 ≤ P := sr_getD_le_prod_succ_top ps 1
  have hKP : K + 1 ≤ P := sr_getD_le_prod_succ_top ps 2
  have hP1 : 1 ≤ P := by omega
  have hPk_ge : ∀ m ≤ k0, P ^ m ≤ P ^ k0 := fun m hm => Nat.pow_le_pow_right hP1 hm
  have hc0_le : c0 ≤ 2 ^ (Nat.log2 c0 + 1) := (Nat.lt_log2_self (n := c0)).le
  set L := Nat.log2 n + 1
  set B := Nat.log2 (8 * K) + 1
  set M_p := srPrimeExpOf C_p L
  have hL_le : L ≤ P := by have := Nat.log2_le_self n; omega
  have hB_le : B ≤ 8 * P := by have := Nat.log2_le_self (8 * K); omega
  have h2L_le : 2 ^ L ≤ 2 * P := by
    by_cases hn0 : n = 0
    · dsimp only [L]; rw [hn0]; simp; omega
    · dsimp only [L]; rw [pow_succ']; have := Nat.log2_self_le hn0; omega
  have h2B_le : 2 ^ B ≤ 16 * P := by
    by_cases hK0 : K = 0
    · dsimp only [B]; rw [hK0]; simp; omega
    · dsimp only [B]; rw [pow_succ']
      have := Nat.log2_self_le (show 8 * K ≠ 0 by omega); omega
  have h2Mp_le4 : 2 ^ M_p ≤ 6 * c0 * P ^ 4 := by
    unfold M_p srPrimeExpOf; rw [pow_succ']
    have hlogL : Nat.log2 L + 2 ≤ 3 * P := by have := Nat.log2_le_self L; omega
    have hL3 : L ^ 3 ≤ P ^ 3 := Nat.pow_le_pow_left hL_le 3
    have hX : C_p * L ^ 3 * (Nat.log2 L + 2) ≤ 3 * c0 * P ^ 4 := by
      have h1 : C_p * L ^ 3 ≤ c0 * P ^ 3 := Nat.mul_le_mul (by omega) hL3
      calc C_p * L ^ 3 * (Nat.log2 L + 2) ≤ c0 * P ^ 3 * (3 * P) := Nat.mul_le_mul h1 hlogL
        _ = 3 * c0 * P ^ 4 := by ring
    by_cases h0 : C_p * L ^ 3 * (Nat.log2 L + 2) = 0
    · rw [h0]; simp; have : 1 ≤ c0 := by omega
      have : 1 ≤ P ^ 4 := Nat.one_le_pow 4 P hP1; nlinarith
    · have hle := Nat.log2_self_le h0
      calc 2 * 2 ^ Nat.log2 (C_p * L ^ 3 * (Nat.log2 L + 2)) ≤ 2 * (C_p * L ^ 3 * (Nat.log2 L + 2)) :=
            Nat.mul_le_mul_left 2 hle
        _ ≤ 2 * (3 * c0 * P ^ 4) := Nat.mul_le_mul_left 2 hX
        _ = 6 * c0 * P ^ 4 := by ring
  have hMp_le : M_p ≤ 6 * c0 * P ^ 4 := le_trans (Nat.le_of_lt Nat.lt_two_pow_self) h2Mp_le4
  have h2_2Mp : 2 ^ (2 * M_p) ≤ 36 * c0 ^ 2 * P ^ 8 := by
    rw [mul_comm, pow_mul]
    calc (2 ^ M_p) ^ 2 ≤ (6 * c0 * P ^ 4) ^ 2 := Nat.pow_le_pow_left h2Mp_le4 2
      _ = 36 * c0 ^ 2 * P ^ 8 := by ring
  have hc0_2 : 2 ^ 16 * c0 ^ 2 ≤ 2 ^ (s0 - 4) := by
    have h1 : c0 ^ 2 ≤ (2 ^ (Nat.log2 c0 + 1)) ^ 2 := Nat.pow_le_pow_left hc0_le 2
    rw [← pow_mul] at h1
    calc 2 ^ 16 * c0 ^ 2 ≤ 2 ^ 16 * 2 ^ ((Nat.log2 c0 + 1) * 2) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (16 + (Nat.log2 c0 + 1) * 2) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (s0 - 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnh := hH ([(incMixDims [IncFactor.dense 1 1 1 1] 1).BC, (incMixDims [IncFactor.dense 1 1 1 1] 1).AB,
     (incMixDims [IncFactor.dense 1 1 1 1] 1).AC, (incMixDims [IncFactor.dense 1 1 1 1] 1).ACU,
     (incMixDims [IncFactor.dense 1 1 1 1] 1).ABU, (incMixDims [IncFactor.dense 1 1 1 1] 1).CU,
     L, q, n, incSize (incMixDims [IncFactor.dense 1 1 1 1] 1) L q] ++
    incUsPars (incMixUs [IncFactor.dense 1 1 1 1] 1))
  have hnh_pb : polyBound sH kH ([(incMixDims [IncFactor.dense 1 1 1 1] 1).BC, (incMixDims [IncFactor.dense 1 1 1 1] 1).AB,
     (incMixDims [IncFactor.dense 1 1 1 1] 1).AC, (incMixDims [IncFactor.dense 1 1 1 1] 1).ACU,
     (incMixDims [IncFactor.dense 1 1 1 1] 1).ABU, (incMixDims [IncFactor.dense 1 1 1 1] 1).CU,
     L, q, n, incSize (incMixDims [IncFactor.dense 1 1 1 1] 1) L q] ++
    incUsPars (incMixUs [IncFactor.dense 1 1 1 1] 1)) ≤ 2 ^ (s0 - 4) * P ^ k0 := by
    unfold polyBound
    have hx := hxPars_prod n q P hP1 hnP hqP
    calc 2 ^ sH * (_ ^ kH) ≤ 2 ^ sH * (2 ^ 20 * P ^ 7) ^ kH := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx kH)
      _ = 2 ^ (sH + 20 * kH) * P ^ (7 * kH) := by rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
      _ ≤ 2 ^ (s0 - 4) * P ^ k0 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) (hPk_ge (7 * kH) (by omega))
  have hnp := hP [n, q, K]
  have hnp_pb : polyBound sP kP [n, q, K] ≤ 2 ^ (s0 - 4) * P ^ k0 := by
    unfold polyBound
    have hprod3 : ([n, q, K].map (· + 1)).prod ≤ P ^ 3 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      calc (n + 1) * ((q + 1) * (K + 1)) ≤ P * (P * P) := Nat.mul_le_mul hnP (Nat.mul_le_mul hqP hKP)
        _ = P ^ 3 := by ring
    calc 2 ^ sP * (_ ^ kP) ≤ 2 ^ sP * (P ^ 3) ^ kP := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprod3 kP)
      _ = 2 ^ sP * P ^ (3 * kP) := by rw [← pow_mul]
      _ ≤ 2 ^ (s0 - 4) * P ^ k0 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) (hPk_ge (3 * kP) (by omega))
  have hquarter : 4 * (2 ^ (s0 - 4) * P ^ k0) ≤ polyBound s0 k0 ps := by
    unfold polyBound; dsimp only [P]
    have h4le : 4 * 2 ^ (s0 - 4) ≤ 2 ^ s0 := by
      have : 2 ^ 2 * 2 ^ (s0 - 4) = 2 ^ (2 + (s0 - 4)) := (pow_add 2 2 (s0 - 4)).symm
      calc 4 * 2 ^ (s0 - 4) = 2 ^ (2 + (s0 - 4)) := by simpa using this
        _ ≤ 2 ^ s0 := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 4 * (2 ^ (s0 - 4) * (List.map (fun x => x + 1) ps).prod ^ k0)
        = (4 * 2 ^ (s0 - 4)) * (List.map (fun x => x + 1) ps).prod ^ k0 := by ring
      _ ≤ 2 ^ s0 * (List.map (fun x => x + 1) ps).prod ^ k0 := Nat.mul_le_mul_right _ h4le
  have hPk8 : P ^ 8 ≤ P ^ k0 := hPk_ge 8 (by omega)
  have hPk6 : P ^ 6 ≤ P ^ k0 := hPk_ge 6 (by omega)
  have hPk4 : P ^ 4 ≤ P ^ k0 := hPk_ge 4 (by omega)
  have hPk3 : P ^ 3 ≤ P ^ k0 := hPk_ge 3 (by omega)
  have hPk2 : P ^ 2 ≤ P ^ k0 := hPk_ge 2 (by omega)
  have hPk1 : P ≤ P ^ k0 := by simpa using hPk_ge 1 (by omega)
  have hPk0 : 1 ≤ P ^ k0 := Nat.one_le_pow k0 P hP1
  have hc0_ge1 : 1 ≤ c0 := by omega
  have hc0_le2 : c0 ≤ c0 ^ 2 := by nlinarith
  have hnn : n * n ≤ P ^ 2 := by nlinarith
  have hnnq : n * n * q ≤ P ^ 3 := by nlinarith
  have hnnK : n * n * K ≤ P ^ 3 := by nlinarith
  have hnn2B : n * n * 2 ^ B ≤ 16 * P ^ 3 := by nlinarith
  have h2L2q : 2 ^ L * 2 ^ L * q ≤ 4 * P ^ 3 := by
    have h1 : 2 ^ L * 2 ^ L ≤ 4 * P ^ 2 := by
      calc 2 ^ L * 2 ^ L ≤ (2 * P) * (2 * P) := Nat.mul_le_mul h2L_le h2L_le
        _ = 4 * P ^ 2 := by ring
    calc 2 ^ L * 2 ^ L * q ≤ (4 * P ^ 2) * P := Nat.mul_le_mul h1 (by omega)
      _ = 4 * P ^ 3 := by ring
  have h2Mp2 : 2 ^ M_p * 2 ^ M_p ≤ 36 * c0 ^ 2 * P ^ 8 := by
    rw [← pow_add, show M_p + M_p = 2 * M_p by omega]; exact h2_2Mp
  have hbase_le : srRootPrimaryTopBaseCells C_p n q K ≤ 2 ^ (s0 - 4) * P ^ k0 := by
    set C2P := c0 ^ 2 * P ^ k0
    have h1_le : 1 ≤ C2P := Nat.mul_pos (Nat.pow_pos hc0_ge1) hPk0
    have hP_le : P ≤ C2P := by calc P ≤ 1 * P ^ k0 := by omega
      _ ≤ c0 ^ 2 * P ^ k0 := Nat.mul_le_mul_right _ (Nat.pow_pos hc0_ge1)
    have hP2_le : P ^ 2 ≤ C2P := by calc P ^ 2 ≤ 1 * P ^ k0 := by omega
      _ ≤ c0 ^ 2 * P ^ k0 := Nat.mul_le_mul_right _ (Nat.pow_pos hc0_ge1)
    have hP3_le : P ^ 3 ≤ C2P := by calc P ^ 3 ≤ 1 * P ^ k0 := by omega
      _ ≤ c0 ^ 2 * P ^ k0 := Nat.mul_le_mul_right _ (Nat.pow_pos hc0_ge1)
    have hMP_le : c0 * P ^ 4 ≤ C2P := Nat.mul_le_mul hc0_le2 hPk4
    have hMP2_le : c0 ^ 2 * P ^ 8 ≤ C2P := Nat.mul_le_mul_left _ hPk8
    have hsub : 2 ^ L * 2 ^ L * (2 * q - 1) ≤ 8 * P ^ 3 := by
      have : 2 * q - 1 ≤ 2 * q := by omega
      calc 2 ^ L * 2 ^ L * (2 * q - 1) ≤ 2 ^ L * 2 ^ L * (2 * q) := Nat.mul_le_mul_left _ this
        _ = 2 * (2 ^ L * 2 ^ L * q) := by ring
        _ ≤ 8 * P ^ 3 := by omega
    have h7nn : 7 * (n * n) * 2 ^ B = 7 * (n * n * 2 ^ B) := by ring
    have h2Mp_c : 2 ^ M_p ≤ 6 * C2P := by
      calc 2 ^ M_p ≤ 6 * c0 * P ^ 4 := h2Mp_le4
        _ = 6 * (c0 * P ^ 4) := by ring
        _ ≤ 6 * C2P := Nat.mul_le_mul_left 6 hMP_le
    have hMp_c : M_p ≤ 6 * C2P := le_trans (Nat.le_of_lt Nat.lt_two_pow_self) h2Mp_c
    have h2Mp2_c : 2 ^ M_p * 2 ^ M_p ≤ 36 * C2P := by
      calc 2 ^ M_p * 2 ^ M_p ≤ 36 * c0 ^ 2 * P ^ 8 := h2Mp2
        _ = 36 * (c0 ^ 2 * P ^ 8) := by ring
        _ ≤ 36 * C2P := Nat.mul_le_mul_left 36 hMP2_le
    have hsum : srRootPrimaryTopBaseCells C_p n q K ≤ 2 ^ 16 * C2P := by
      have h1000 : srRootPrimaryTopBaseCells C_p n q K ≤ 1000 * C2P := by
        unfold srRootPrimaryTopBaseCells
        dsimp only [L, B, M_p] at hL_le hB_le h2L2q h2Mp2_c h2Mp_c hMp_c hsub hnn2B h7nn ⊢
        omega
      exact le_trans h1000 (Nat.mul_le_mul_right C2P (by norm_num))
    calc srRootPrimaryTopBaseCells C_p n q K ≤ 2 ^ 16 * (c0 ^ 2 * P ^ k0) := hsum
      _ = (2 ^ 16 * c0 ^ 2) * P ^ k0 := by ring
      _ ≤ 2 ^ (s0 - 4) * P ^ k0 := Nat.mul_le_mul_right _ hc0_2
  have hword_tail :
      100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * (Nat.log2 n + 2) + kThreshNum * (Nat.log2 n + 2) +
      4 * (n * n * K + 1) * (n * n * K + 1) + 4 * n * n * (2 ^ B + 1) +
      4 * 2 ^ (2 * M_p) + 4 * 2 ^ L + 4 * q + C_p * L ^ 3 * (Nat.log2 L + 2) + 1024 ≤
      2 ^ (s0 - 4) * P ^ k0 := by
    set C2P := c0 ^ 2 * P ^ k0
    have h1_le : 1 ≤ C2P := Nat.mul_pos (Nat.pow_pos hc0_ge1) hPk0
    have hP_le : P ≤ C2P := by calc P ≤ 1 * P ^ k0 := by omega
      _ ≤ c0 ^ 2 * P ^ k0 := Nat.mul_le_mul_right _ (Nat.pow_pos hc0_ge1)
    have hP2_le : P ^ 2 ≤ C2P := by calc P ^ 2 ≤ 1 * P ^ k0 := by omega
      _ ≤ c0 ^ 2 * P ^ k0 := Nat.mul_le_mul_right _ (Nat.pow_pos hc0_ge1)
    have hP3_le : P ^ 3 ≤ C2P := by calc P ^ 3 ≤ 1 * P ^ k0 := by omega
      _ ≤ c0 ^ 2 * P ^ k0 := Nat.mul_le_mul_right _ (Nat.pow_pos hc0_ge1)
    have hP6_le : P ^ 6 ≤ C2P := by calc P ^ 6 ≤ 1 * P ^ k0 := by omega
      _ ≤ c0 ^ 2 * P ^ k0 := Nat.mul_le_mul_right _ (Nat.pow_pos hc0_ge1)
    have hcP_le : c0 * P ≤ C2P := Nat.mul_le_mul hc0_le2 hPk1
    have hMP_le : c0 * P ^ 4 ≤ C2P := Nat.mul_le_mul hc0_le2 hPk4
    have hMP2_le : c0 ^ 2 * P ^ 8 ≤ C2P := Nat.mul_le_mul_left _ hPk8
    have hlogn : Nat.log2 n + 2 ≤ 2 * P := by have := Nat.log2_le_self n; omega
    have h100 : 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * (Nat.log2 n + 2) + kThreshNum * (Nat.log2 n + 2) ≤ 4 * (c0 * P) := by
      have ha : 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 + kThreshNum ≤ c0 := by omega
      have hb : (100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 + kThreshNum) * (Nat.log2 n + 2) ≤ c0 * (2 * P) := Nat.mul_le_mul ha hlogn
      calc 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * (Nat.log2 n + 2) + kThreshNum * (Nat.log2 n + 2)
          = (100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 + kThreshNum) * (Nat.log2 n + 2) := by ring
        _ ≤ c0 * (2 * P) := hb
        _ ≤ 4 * (c0 * P) := by ring_nf; omega
    have hnnK1 : (n * n * K + 1) * (n * n * K + 1) ≤ 4 * P ^ 6 := by
      have hle : n * n * K + 1 ≤ 2 * P ^ 3 := by have : 1 ≤ P ^ 3 := Nat.one_le_pow 3 P hP1; omega
      calc (n * n * K + 1) * (n * n * K + 1) ≤ (2 * P ^ 3) * (2 * P ^ 3) := Nat.mul_le_mul hle hle
        _ = 4 * P ^ 6 := by ring
    have hX : C_p * L ^ 3 * (Nat.log2 L + 2) ≤ 3 * (c0 * P ^ 4) := by
      have hlogL : Nat.log2 L + 2 ≤ 3 * P := by have := Nat.log2_le_self L; omega
      have hL3 : L ^ 3 ≤ P ^ 3 := Nat.pow_le_pow_left hL_le 3
      have h1 : C_p * L ^ 3 ≤ c0 * P ^ 3 := Nat.mul_le_mul (by omega) hL3
      calc C_p * L ^ 3 * (Nat.log2 L + 2) ≤ c0 * P ^ 3 * (3 * P) := Nat.mul_le_mul h1 hlogL
        _ = 3 * (c0 * P ^ 4) := by ring
    have h4nn : 4 * n * n * (2 ^ B + 1) = 4 * (n * n * 2 ^ B) + 4 * (n * n) := by ring
    have h2_2Mp_c : 2 ^ (2 * M_p) ≤ 36 * C2P := by
      calc 2 ^ (2 * M_p) ≤ 36 * c0 ^ 2 * P ^ 8 := h2_2Mp
        _ = 36 * (c0 ^ 2 * P ^ 8) := by ring
        _ ≤ 36 * C2P := Nat.mul_le_mul_left 36 hMP2_le
    have h4nnK1 : 4 * (n * n * K + 1) * (n * n * K + 1) = 4 * ((n * n * K + 1) * (n * n * K + 1)) := by ring
    have hsum : 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * (Nat.log2 n + 2) + kThreshNum * (Nat.log2 n + 2) +
        4 * (n * n * K + 1) * (n * n * K + 1) + 4 * n * n * (2 ^ B + 1) +
        4 * 2 ^ (2 * M_p) + 4 * 2 ^ L + 4 * q + C_p * L ^ 3 * (Nat.log2 L + 2) + 1024 ≤
        2 ^ 16 * C2P := by
      have h2000 : 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * (Nat.log2 n + 2) + kThreshNum * (Nat.log2 n + 2) +
          4 * (n * n * K + 1) * (n * n * K + 1) + 4 * n * n * (2 ^ B + 1) +
          4 * 2 ^ (2 * M_p) + 4 * 2 ^ L + 4 * q + C_p * L ^ 3 * (Nat.log2 L + 2) + 1024 ≤
          2000 * C2P := by
        omega
      exact le_trans h2000 (Nat.mul_le_mul_right C2P (by norm_num))
    calc _ ≤ 2 ^ 16 * (c0 ^ 2 * P ^ k0) := hsum
      _ = (2 ^ 16 * c0 ^ 2) * P ^ k0 := by ring
      _ ≤ 2 ^ (s0 - 4) * P ^ k0 := Nat.mul_le_mul_right _ hc0_2
  have h1 : (srRootPrimarySolveNeed C_p kThreshNum need_hist planNeed ps).cells ≤ polyBound s0 k0 ps := by
    have hnh_c := le_trans hnh.2.1 hnh_pb
    have hnp_c := le_trans hnp.2.1 hnp_pb
    have hnn_le : n * n ≤ 2 ^ (s0 - 4) * P ^ k0 := by
      have : 1 ≤ 2 ^ (s0 - 4) := Nat.one_le_two_pow
      calc n * n ≤ P ^ 2 := hnn
        _ ≤ P ^ k0 := hPk2
        _ = 1 * P ^ k0 := (one_mul _).symm
        _ ≤ 2 ^ (s0 - 4) * P ^ k0 := Nat.mul_le_mul_right _ this
    unfold srRootPrimarySolveNeed
    dsimp only [n, q, K, L, B, M_p] at hnh_c hnp_c hnn_le hbase_le ⊢
    omega
  have h2 : (srRootPrimarySolveNeed C_p kThreshNum need_hist planNeed ps).word ≤ polyBound s0 k0 ps := by
    have hnh_w := le_trans hnh.1 hnh_pb
    have hnp_w := le_trans hnp.1 hnp_pb
    unfold srRootPrimarySolveNeed
    dsimp only [n, q, K, L, B, M_p] at hnh_w hnp_w hword_tail ⊢
    omega
  have h3 : (srRootPrimarySolveNeed C_p kThreshNum need_hist planNeed ps).depth ≤ polyBound s0 k0 ps := by
    have hnh_d := le_trans hnh.2.2 hnh_pb
    have hnp_d := le_trans hnp.2.2 hnp_pb
    have h20 : 20 ≤ 2 ^ (s0 - 4) * P ^ k0 := by
      have h20a : 20 ≤ 2 ^ (s0 - 4) := le_trans (by norm_num : 20 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
      calc 20 = 20 * 1 := (mul_one 20).symm
        _ ≤ 2 ^ (s0 - 4) * P ^ k0 := Nat.mul_le_mul h20a hPk0
    unfold srRootPrimarySolveNeed
    dsimp only [n, q, K, L, B, M_p] at hnh_d hnp_d ⊢
    omega
  exact ⟨h2, h1, h3⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298 skeleton: retargeted contracts (`ModSr2SkeletonDefs`)

* §1 integer order window `srQWinLo2` and the full-driver need `srFullListNeed2` (C12, C14);
* §2 `SrFastRootSolverRate2`: the fast root solver contract of `ModSrFullDriver`, retargeted to
  `srP2`, `srQWinLo2`, `srCeilExp2`;
* §3 `SrRootPrimaryPlanFactory2 ε`: the route-A planner factory of `ModSrRootPrimaryPlanTop`,
  retargeted (the plan time may carry a polylog);
* §4 family interpolation (C18-C20): `srFamOrder2`, `srFamSaving2`, `srInFamInterval2`;
* §5 `SrFamListRate2 f` and `SrChildListRate2`: the child list-solver contract of
  `ModSrChildRateSpec` with the new constants, exact sizes `srExpSizeExact` (W9 option A),
  and *no lower bound on the child order* (the mask adapter W8 lifts any `q = O(N^{w_f})`);
* §6 rank-certified incidence factors `Sr2PriceOK`, `sr2FactorOK`, `Sr2IncProdOK`, and
  `Sr2SixConeOK` (the bridge from the old `PriceTestOK` to the rank bound).

Everything is in namespace `APSPResearch.Modular.SharedRows`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Filter

/-! ## 1. Integer order window and the full-driver need at `p = 799647887/2500000000` -/

/-- Exact integer lower exponent `⌊log₂ n · 799647887 / 2500000000⌋` of the `q ≈ n^srP2` window. -/
def srQWinExp2 (n : ℕ) : ℕ :=
  (Nat.log2 n * 799647887) / 2500000000

/-- Lower end `2 ^ srQWinExp2 n` of the integer `q`-window; the fast path runs for
`srQWinLo2 n ≤ q ≤ 16 · srQWinLo2 n`. -/
def srQWinLo2 (n : ℕ) : ℕ :=
  2 ^ srQWinExp2 n

/-- Need of the retargeted full driver: `srFullListNeed` with the word bound widened for the
constants `799647887`, `2500000000`. -/
def srFullListNeed2 (N0 M : ℕ) (solveNeed : List ℕ → Need) (ps : List ℕ) : Need :=
  let n := ps.getD 0 0
  let q := ps.getD 1 0
  let K := ps.getD 2 0
  let sN := solveNeed ps
  { word := max (max (srListTaskFallbackNeed ps).word sN.word)
      (srQScale * M + 3 * srQScale * (Nat.log2 n + 1) +
        4 * (n * n * K + 1) + 2 ^ (3 * Nat.log2 n) +
        2500000000 * (Nat.log2 n + 2) + 16 * n + 2 * q + N0 + 256)
    cells := max (srListTaskFallbackCells n q) (srRootPipelineBaseCells n q K + sN.cells)
    depth := max 10 (sN.depth + 6) }

/-! ## 2. Fast root solver contract (retargeted `SrFastRootSolverRate`) -/

/-- **Fast root CSR solver at the 2.8532298 target.** Identical to `SrFastRootSolverRate`
(`ModSrFullDriver`) except: window `srQWinLo2`, order exponent `srP2`, ceiling `srCeilExp2`,
need `srFullListNeed2`. The parameter block at `PARAM_OUT` is still the one written by the
existing `srPlanParamsBody` (`srComputeParams`); a solver may ignore it. -/
def SrFastRootSolverRate2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (N0 M : ℕ) (P_solve : Program) (iSolve : ℕ) (solveSteps : List ℕ → ℕ)
      (solveNeed : List ℕ → Need),
      1 ≤ M ∧ PolyNeedN solveNeed ∧
      (∀ (R : Program) (lim : Limits) (dp : ℕ) (x : ListInst) (w fr : ℕ) (μ μ1 : ℕ → ℤ),
        x.Pre μ fr → x.q = 2 ^ w →
        N0 ≤ x.n → srQWinLo2 x.n ≤ x.q → x.q ≤ 16 * srQWinLo2 x.n →
        (srFullListNeed2 N0 M solveNeed [x.n, x.q, x.K]).Ok lim fr dp →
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
        SrRootSolverSpec lim (P_solve ++ R) (dp + 1) iSolve x w fr
          PARAM_OUT T_TAB E_OFF E_I E_D L_OFF L_VAL POW2 SOLS_OUT SCRATCH
          (solveSteps [x.n, x.q, x.K]) μ1) ∧
      (∀ κ : ℕ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ q K : ℕ,
        (n : ℝ) ^ ((srP2 : ℚ) : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ 4 * (n : ℝ) ^ ((srP2 : ℚ) : ℝ) →
        (K : ℝ) ≤ (κ + 1) * (n : ℝ) ^ (1 - ((srP2 : ℚ) : ℝ)) * (Real.log n + 1) ^ κ →
        (solveSteps [n, q, K] : ℝ) ≤ C * (n : ℝ) ^ (srCeilExp2 + ε))

/-! ## 3. Route-A planner factory (retargeted `SrRootPrimaryPlanFactory`) -/

/-- **Route-A per-tally planner factory at `srCeilExp2 + ε`.** Same fields and the same
`hPlanSpec` as `SrRootPrimaryPlanFactory` (`ModSrRootPrimaryPlanTop`), with the window
`srQWinLo2`, `K_thresh` exponent strictly above `1 − srP2` (`1700352113/2500000000`), rates at
`srP2`/`srCeilExp2`, and a polylog factor allowed on the plan time. -/
structure SrRootPrimaryPlanFactory2 (ε : ℝ) where
  N0 : ℕ
  M : ℕ
  kThreshNum : ℕ
  P_plan : Program
  iPlan : ℕ
  iBins : ℕ
  iDebits : ℕ
  tPlan : ℕ → ℕ → ℕ → ℕ
  tBins : ℕ → ℕ → ℕ → ℕ
  tDebits : ℕ → ℕ → ℕ → ℕ
  planNeed : List ℕ → Need
  hN0 : 16 ≤ N0
  hM : 1 ≤ M
  hkThresh_lo : 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 < kThreshNum
  hkThresh_hi : kThreshNum < 90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  hPoly : PolyNeedN planNeed
  hPlanSpec :
    ∀ (Rext : Program) (lim : Limits) (dp : ℕ) (x : ListInst) (w fr : ℕ)
      (μ _μ1 μ2 : ℕ → ℤ)
      (csr : SrListCsr (rootInstOfListInst x w) μ2)
      (R B : ℕ)
      (ctx : SrRootPrimaryTallyCtx R B)
      (T_MASKED READ_BLK READ_I READ_D READ_IDX H_FULL PLAN_SCR : ℕ)
      (readBlk readI : Fin R → Fin x.n) (readD : Fin R → ZMod (2 ^ w))
      (tallyStatic tallyOut : ℕ → Prop),
      x.Pre μ fr → x.q = 2 ^ w →
      N0 ≤ x.n → srQWinLo2 x.n ≤ x.q → x.q ≤ 16 * srQWinLo2 x.n →
      1 ≤ x.K → x.K ≤ 2 ^ ((Nat.log2 x.n * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) →
      1 ≤ R → R ≤ x.n * x.n → B = Nat.log2 (8 * x.K) + 1 →
      (planNeed [x.n, x.q, x.K]).Ok lim PLAN_SCR (dp + 1) →
      srRootPlanCtxMem ctx x.n x.q w x.K csr.T_TAB csr.E_OFF csr.E_I csr.E_D csr.L_OFF csr.L_VAL
        x.ey T_MASKED READ_BLK READ_I READ_D READ_IDX H_FULL PLAN_SCR μ2 →
      (∀ i j : Fin x.n, μ2 (T_MASKED + i.val * x.n + j.val) =
        if srRootEyMask x i j = true then (((rootInstOfListInst x w).T i j).val : ℤ) else -1) →
      (∀ r : Fin R, μ2 (READ_BLK + r.val) = ((readBlk r).val : ℤ) ∧
        μ2 (READ_I + r.val) = ((readI r).val : ℤ) ∧
        μ2 (READ_D + r.val) = ((readD r).val : ℤ)) →
      (∀ r : Fin R, μ2 (READ_IDX + (readBlk r).val * x.n + (readI r).val) = (r.val : ℤ)) →
      (∀ (v j : Fin x.n) (δ : ZMod (2 ^ w)),
        μ2 (H_FULL + (v.val * x.n + j.val) * x.q + δ.val) =
          (srDemHist (rootInstOfListInst x w) (srRootEyMask x) w v j δ : ℤ)) →
      (∀ a < fr, μ2 a = μ a) →
      (∀ a, tallyStatic a ↔ a < ctx.TALLY_CTX + 32) →
      (∀ a, tallyOut a ↔ ctx.RAW_OUT - 3 * (x.n * x.n * 2 ^ B) ≤ a) →
      ctx.RAW_OUT + 2 * (x.n * x.n * 2 ^ B) = ctx.ACC_CNT →
      ctx.ACC_CNT + x.n * x.n * 2 ^ B = ctx.ACC_SUM →
      ctx.ACC_SUM + x.n * x.n * 2 ^ B = ctx.NPIECES_CELL →
      ctx.NPIECES_CELL + 1 = ctx.BDESC_BASE →
      ctx.BDESC_BASE + 56 * (x.n * x.n) = ctx.RDESC_BASE →
      ctx.RDESC_BASE + 96 * (x.n * x.n) = PLAN_SCR →
      ctx.TALLY_CTX + 32 ≤ ctx.RAW_OUT - 3 * (x.n * x.n * 2 ^ B) →
      (fr + 64 ≤ csr.T_TAB ∧ csr.T_TAB + x.n * x.n ≤ csr.E_OFF ∧ csr.E_OFF + x.n + 1 ≤ csr.E_I ∧
        csr.E_I + x.n * x.n ≤ csr.E_D ∧ csr.E_D + x.n * x.n ≤ csr.L_OFF ∧
        csr.L_OFF + x.n * x.n + 1 ≤ csr.L_VAL ∧ csr.L_VAL + x.n * x.n * x.q ≤ T_MASKED ∧
        T_MASKED + x.n * x.n ≤ READ_BLK ∧ READ_BLK + x.n * x.n ≤ READ_I ∧
        READ_I + x.n * x.n ≤ READ_D ∧ READ_D + x.n * x.n ≤ READ_IDX ∧
        READ_IDX + x.n * x.n ≤ H_FULL ∧ H_FULL + x.n * x.n * x.q ≤ ctx.TALLY_CTX) →
      (∀ b i : Fin x.n, (∀ r : Fin R, ¬(readBlk r = b ∧ readI r = i)) →
        μ2 (READ_IDX + b.val * x.n + i.val) = -1) →
      (∀ r : Fin R, (rootInstOfListInst x w).E (readBlk r) (readI r) = {readD r}) →
      (∀ p < csr.lOff (x.n * x.n),
        0 ≤ μ2 (csr.L_VAL + p) ∧ μ2 (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ)) →
      SrRootPrimaryPlanSpec lim (P_plan ++ Rext) iPlan iBins iDebits (n := x.n)
        ctx (srInstSolSetMasked (rootInstOfListInst x w) (srRootEyMask x) readBlk readI readD)
        (tPlan x.n x.q x.K) (tBins x.n x.q x.K) (tDebits x.n x.q x.K)
        tallyStatic tallyOut μ2 dp
  hRate :
    ∃ (C_bins C_deb C_plan : ℝ) (K_B K_D K_P : ℕ),
      0 ≤ C_bins ∧ 0 ≤ C_deb ∧ 0 ≤ C_plan ∧
      ∀ᶠ n : ℕ in atTop, ∀ q K : ℕ,
        (n : ℝ) ^ ((srP2 : ℚ) : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ 4 * (n : ℝ) ^ ((srP2 : ℚ) : ℝ) →
        1 ≤ K → K ≤ 2 ^ ((Nat.log2 n * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) →
        (tPlan n q K : ℝ) ≤ C_plan * (Real.log n + 1) ^ K_P * (n : ℝ) ^ srCeilExp2 ∧
        (tBins n q K : ℝ) ≤ C_bins * (Real.log n + 1) ^ K_B * (n : ℝ) ^ srCeilExp2 ∧
        (tDebits n q K : ℝ) ≤ C_deb * (Real.log n + 1) ^ K_D * (n : ℝ) ^ (srCeilExp2 + ε / 2)

/-! ## 4. Family interpolation (three roles, C18-C20) -/

/-- Cyclic-order exponent `w_f(x)`, linear between the two **anchors** of family `f`. -/
def srFamOrder2 (f : Fin 6) (x : ℚ) : ℚ :=
  ((srFamAnchorR2 f - x) * srFamAnchorW0_2 f + (x - srFamAnchorL2 f) * srFamAnchorW1_2 f) /
    (srFamAnchorR2 f - srFamAnchorL2 f)

/-- Saving `d_f(x)`, linear between the two **anchors** of family `f`. -/
def srFamSaving2 (f : Fin 6) (x : ℚ) : ℚ :=
  ((srFamAnchorR2 f - x) * srFamAnchorD0_2 f + (x - srFamAnchorL2 f) * srFamAnchorD1_2 f) /
    (srFamAnchorR2 f - srFamAnchorL2 f)

/-- The range a family solver must serve: `[left anchor, charged stop]`. It contains the charged
interval `[srFamChargedL2 f, srFamStop2 f]` and lies inside the anchor interval. -/
def srInFamInterval2 (f : Fin 6) (x : ℚ) : Prop :=
  srFamAnchorL2 f ≤ x ∧ x ≤ srFamStop2 f

/-! ## 5. Child list-solver contracts -/

/-- Size and layout hypotheses of one compressed child call of family `f` at base `N` and
integer exchange `e` (`x = srExchRate N e`), as in `SrChildListRate` but with the new constants,
exact sizes, and only an **upper** bound `2^w ≤ 16·N^{w_f(x)}` on the given order. -/
def SrChildCallPre2 (N : ℕ) (f : Fin 6) (e numR numI numJ w : ℕ)
    (inst : SrListInst numR numI numJ w) : Prop :=
  srInFamInterval2 f (srExchRate N e) ∧
  numR ≤ 4 * srExpSizeExact N (1 - srExchRate N e) ∧
  numI ≤ 4 * srExpSizeExact N (1 - srNu2 - srExchRate N e) ∧
  numJ ≤ 4 * srExpSizeExact N (1 + srJ2) ∧
  inst.capA ≤ 4 * srExpSizeExact N (1 - srNu2) ∧
  inst.capB ≤ 4 * srExpSizeExact N (1 + srJ2) ∧
  2 ^ w ≤ 16 * srExpSizeExact N (srFamOrder2 f (srExchRate N e))

/-- Child cost of family `f` at exchange `x`, base `N`, input count `Iw`:
`C (log N + 1)^K (1 + Iw / N^{H − x − w_f(x)}) N^{H − x − d_f(x) + ε}`
(handoff: `N^{H−x−d} + I N^{w−d}`). -/
noncomputable def srChildCost2 (C : ℝ) (K : ℕ) (ε : ℝ) (N : ℕ) (f : Fin 6) (x : ℚ) (Iw : ℕ) : ℝ :=
  C * (Real.log (N : ℝ) + 1) ^ K *
    (1 + (Iw : ℝ) / (N : ℝ) ^ (((srH2 - x - srFamOrder2 f x : ℚ) : ℝ))) *
    (N : ℝ) ^ (((srH2 - x - srFamSaving2 f x : ℚ) : ℝ) + ε)

/-- Correctness clause of a child solver `(P, i)` with step function `steps` and need `need`,
for the families `f` satisfying `fam f` (memory layout exactly as in `SrChildListRate`). -/
def SrChildSolves2 (fam : Fin 6 → Prop) (N0 : ℕ) (P : Program) (i : ℕ)
    (steps : ℕ → Fin 6 → ℕ → ℕ → ℕ) (need : List ℕ → Need) : Prop :=
  ∀ (R : Program) (lim : Limits) (dp : ℕ)
    (N : ℕ) (f : Fin 6) (e numR numI numJ w : ℕ)
    (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool)
    (T_TAB E_OFF E_I E_D L_OFF L_VAL EY_MASK SOLS_OUT SCRATCH : ℕ) (μ : ℕ → ℤ)
    (csr : SrListCsr inst μ),
    fam f → N0 ≤ N →
    SrChildCallPre2 N f e numR numI numJ w inst →
    csr.T_TAB = T_TAB → csr.E_OFF = E_OFF → csr.E_I = E_I →
    csr.E_D = E_D → csr.L_OFF = L_OFF → csr.L_VAL = L_VAL →
    (∀ (i : Fin numI) (j : Fin numJ),
      μ (EY_MASK + i.val * numJ + j.val) = if eyMask i j then 1 else 0) →
    (need [N, numR, numI, numJ, 2 ^ w]).Ok lim SCRATCH dp →
    T_TAB + numI * numJ ≤ SCRATCH →
    E_OFF + numR + 1 ≤ SCRATCH →
    E_I + csr.eOff numR ≤ SCRATCH →
    E_D + csr.eOff numR ≤ SCRATCH →
    L_OFF + numR * numJ + 1 ≤ SCRATCH →
    L_VAL + csr.lOff (numR * numJ) ≤ SCRATCH →
    L_VAL + csr.lOff (numR * numJ) + 2 ^ (w + 1) ≤ lim.space →
    EY_MASK + numI * numJ ≤ SCRATCH →
    SOLS_OUT + 5 * (srListSolsMasked inst eyMask).card ≤ SCRATCH →
    (∀ a, (T_TAB ≤ a ∧ a < T_TAB + numI * numJ) ∨
          (E_OFF ≤ a ∧ a < E_OFF + numR + 1) ∨
          (E_I ≤ a ∧ a < E_I + csr.eOff numR) ∨
          (E_D ≤ a ∧ a < E_D + csr.eOff numR) ∨
          (L_OFF ≤ a ∧ a < L_OFF + numR * numJ + 1) ∨
          (L_VAL ≤ a ∧ a < L_VAL + csr.lOff (numR * numJ)) ∨
          (EY_MASK ≤ a ∧ a < EY_MASK + numI * numJ) →
      a < SOLS_OUT ∨ SOLS_OUT + 5 * (srListSolsMasked inst eyMask).card ≤ a) →
    SrChildListCallSpec lim (P ++ R) dp i N f e numR numI numJ w inst eyMask
      T_TAB E_OFF E_I E_D L_OFF L_VAL EY_MASK SOLS_OUT SCRATCH
      (steps N f e (reducedSolCountMasked inst eyMask le_rfl))
      (need [N, numR, numI, numJ, 2 ^ w]).cells μ

/-- Rate contract for the families satisfying `fam`: one program (for each `ε`) with polynomial
need, correct on every admissible child call, with step bound `srChildCost2`. -/
def SrChildListRateOn2 (fam : Fin 6 → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (N0 : ℕ) (P : Program) (i : ℕ) (steps : ℕ → Fin 6 → ℕ → ℕ → ℕ)
      (need : List ℕ → Need) (C : ℝ) (K : ℕ),
      1 ≤ N0 ∧ 0 ≤ C ∧ PolyNeedN need ∧
      SrChildSolves2 fam N0 P i steps need ∧
      (∀ (N : ℕ) (f : Fin 6) (e Iw : ℕ), fam f → N0 ≤ N →
        srInFamInterval2 f (srExchRate N e) →
        (steps N f e Iw : ℝ) ≤ srChildCost2 C K ε N f (srExchRate N e) Iw)

/-- One family's child list solver (the program may depend on `f`). -/
def SrFamListRate2 (f : Fin 6) : Prop :=
  SrChildListRateOn2 (fun g => g = f)

def SrChildListRate2 : Prop :=
  SrChildListRateOn2 (fun _ => True)

/-! ## 6. Rank-certified incidence factors -/

/-- A sparse axes record certified by its **asymptotic-rank** bound (the conclusion of
`modIncRank_le`). Six-cone prices reach it through `PriceTestOK` (`Sr2SixConeOK`); the seven
cap/edges prices (W20-W24) reach it directly. -/
def Sr2PriceOK (a : IncAxes) : Prop :=
  a.Valid ∧ ∀ (M : ℕ) (φ : (ShareDims.ofAxes a M).LegU → ℚ), (∃ u, φ u ≠ 0) →
    finiteTensorAsymptoticRank (shareTensor (ShareDims.ofAxes a M) φ) ≤
      (⌈(2 : ℝ) ^ ((M : ℝ) * a.price)⌉₊ : ℕ)

/-- Admissible factor for the new menus: rank-certified sparse axes, or a positive dense shape. -/
def sr2FactorOK : IncFactor → Prop
  | .sparse a _ => Sr2PriceOK a
  | .dense l w c _ => 0 < l ∧ 0 < w ∧ 0 < c

/-- The incidence-product native for every finite menu of rank-certified factors. -/
def Sr2IncProdOK : Prop :=
  ∀ S : List (List IncFactor × ℕ), (∀ s ∈ S, ∀ f ∈ s.1, sr2FactorOK f) → IncProdRate S

/-- Six-cone (B.5) prices certify the rank bound. -/
def Sr2SixConeOK : Prop :=
  ∀ a : IncAxes, a.Valid → PriceTestOK a → Sr2PriceOK a

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
```
apsp_target_sr2                                    (ModSr2Assembly, proved glue)
└ sr2sk_apsp_of_modList                       W4   outer reduction at srP2/srTarget2
  └ sr2sk_modList_of_rootSolver               W4,W10 full driver at srQWinLo2
    └ sr2sk_rootSolver_of_planFactory         W10  root solve driver from the factory
      └ sr2sk_planFactory ★                   W6,W7,W8,W11,W17,W21-W25  route-A root tally
          ├ SrChildListRate2 ← sr2sk_childListRate_of_families   W26 dispatch
          │     ├ sr2sk_turnFamilies ★        W16,W18 (+W3) families 1-4
          │     └ sr2sk_highFamilies ★        W16,W18 (+W3) families 5-6
          ├ Sr2IncProdOK  ← sr2sk_incProdOK   W12-W15,W25
          ├ Sr2SixConeOK  ← sr2sk_sixConeOK   W19 bridge
          ├ sr2sk_famOrder_lt_p               W5 (proved: ModSr2SkeletonDone)
          └ sr2sk_famCover                    W5 (proved: ModSr2SkeletonDone)
```
-/

namespace APSPResearch.Modular.SharedRows

open Light Filter

/-! ## A. The retargeted chain (W4, W10) -/



set_option linter.unusedVariables false in
/-- **W10 (root solve driver).** Retarget `srFastRootSolverRate_of_planFactory`
(ModSrRootPrimaryPlanTopEnds/TopProof/TopStage, which were never built: finish them first), to
`SrRootPrimaryPlanFactory2`. Correct for every `K` (fallback above `K_thresh`), rate absorbs the
plan-time polylog into `ε`. -/
def sr2sk_rootSolver_of_planFactory.stmt (_ :
    (∀ ε : ℝ, 0 < ε → Nonempty (SrRootPrimaryPlanFactory2 ε)) → SrFastRootSolverRate2) :
    Prop := True

/-! ## B. The root tally (route A) ★ -/

set_option linter.unusedVariables false in
/-- **★ Route-A root tally at 2.8532298** (planner, outer bins, foreign debits, rates).
Given the child list solver, the incidence-product native and the price bridges, build for each
`ε > 0` a planner factory: one primary product at full scale per bin and trial (bins: masked
own + foreign, `srCyclicRawAnswer_eq_own_add_foreign_of_suffix`), the foreign debits through the
padding/batching lemma (W7) into child calls of the family selected by the **first stop ≥ x**
(`sr2sk_famCover`), with the h-scaled mask adapter (W8), the point map (W11), the direct tail
above `79/250`, and the rates: primary bill `2.8532297389`, corrections `≤ 2.853229725832024`
(two moments, 24 comparisons, W6/W17), visits, tail. Must NOT use the unsatisfiable total
`readIdx` of `srRootAccumToQ_ends`, oracle tally specs, or rate lemmas over assumed costs. -/
def sr2sk_planFactory.stmt (_ :
    SrChildListRate2 → Sr2IncProdOK → Sr2SixConeOK →
    (∀ (f : Fin 6) (x : ℚ), srInFamInterval2 f x → srC2 * srFamOrder2 f x < srP2) →
    (∀ x : ℚ, 0 ≤ x → x ≤ srTail2 →
      ∃ f : Fin 6, srFamChargedL2 f ≤ x ∧ x ≤ srFamStop2 f ∧ srInFamInterval2 f x ∧
        ∀ g : Fin 6, g < f → srFamStop2 g < x) →
    ∀ ε : ℝ, 0 < ε → Nonempty (SrRootPrimaryPlanFactory2 ε)) :
    Prop := True

/-! ## C. The child list solver (W26, W16, W18) -/

set_option linter.unusedVariables false in
/-- **W26 dispatch.** Six per-family programs give one program: dispatch on argument 1 (`f`),
link the six programs (`Program.behind`), max of the needs, max of the constants. -/
def sr2sk_childListRate_of_families.stmt (_ :
    (∀ f : Fin 6, SrFamListRate2 f) → SrChildListRate2) :
    Prop := True

set_option linter.unusedVariables false in
/-- **★ Turn families 1-4** (concise §7 "Turn families"): the affine root product of each turn
anchor with its knots, the `same|swap / masked|visible|fixed|last` segments, terminal formula
layouts, horizontal `repeat` reuse, and the recursive corrections (depth ≤ 4, depth-0 direct
dictionary), all realized as anchor mixtures (concise §6 "Uniform implementation of a mixture",
§7 "One rule for interpolation"), uniformly in `x = e / log₂ N` over `[anchorL, stop]`. -/
def sr2sk_turnFamilies.stmt (_ :
    Sr2IncProdOK → Sr2SixConeOK → ∀ f : Fin 6, f.val < 4 → SrFamListRate2 f) :
    Prop := True

set_option linter.unusedVariables false in
/-- **★ Grouped and individual families 5-6** (concise §7 "Last two families"): envelope
product with the nested section `(oi, of, yi, yf)`, inside/outside grids, terminal formula and
`repeat` layouts, recursive corrections, anchor mixtures uniformly in `x`. -/
def sr2sk_highFamilies.stmt (_ :
    Sr2IncProdOK → Sr2SixConeOK → ∀ f : Fin 6, 4 ≤ f.val → SrFamListRate2 f) :
    Prop := True

/-! ## D. Products and prices -/

set_option linter.unusedVariables false in
/-- **Incidence-product native for rank-certified menus** (W12-W15, W25). Generalize
`modIncProd_rate_of_parts` (`ipPlan_exists_done`, `ipNative_exists_done`, `ipTime_rate_done`)
from `IncFactor.OK` (`PriceTestOK`) to `sr2FactorOK` (the rank bound itself). -/
def sr2sk_incProdOK.stmt (_ : Sr2IncProdOK) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Six-cone bridge** (W19): `PriceTestOK → rank bound`, i.e. `modIncRank_le` with the proved
`modSharePrice_le_done` and `zhou_realization_done`. -/
def sr2sk_sixConeOK.stmt (_ : Sr2SixConeOK) :
    Prop := True

/-! ## E. Family-table facts (W5) -/

set_option linter.unusedVariables false in
/-- `c · w_f(x) < p` on every family's solver range (gap `10⁻⁸`), so the child order divides
the root order for large `n` (C22). -/
def sr2sk_famOrder_lt_p.stmt (_ :
    ∀ (f : Fin 6) (x : ℚ), srInFamInterval2 f x → srC2 * srFamOrder2 f x < srP2) :
    Prop := True

set_option linter.unusedVariables false in
/-- The charged intervals cover `[0, 79/250]`; the family chosen by the **first stop ≥ x**
contains `x` in its charged interval and in its solver range (C18, C21). -/
def sr2sk_famCover.stmt (_ :
    ∀ x : ℚ, 0 ≤ x → x ≤ srTail2 →
      ∃ f : Fin 6, srFamChargedL2 f ≤ x ∧ x ≤ srFamStop2 f ∧ srInFamInterval2 f x ∧
        ∀ g : Fin 6, g < f → srFamStop2 g < x) :
    Prop := True

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


namespace APSPResearch.Modular.SharedRows

theorem sr2sk_famOrder_lt_p_done : stub_pi% @sr2sk_famOrder_lt_p.stmt := by
  intro f x hx
  have hsub := srFamCharged2_sub_anchor f
  have hb := sr2_interp_order_bounds (srFamAnchor2_lt f) hx.1 (le_trans hx.2 hsub.2)
    (srFamAnchorW0_2_bounds f) (srFamAnchorW1_2_bounds f)
  exact sr2_c_mul_lt_p hb.2

private theorem sr2skd_cover_of (f : Fin 6) {x : ℚ} (hL : srFamChargedL2 f ≤ x)
    (hR : x ≤ srFamStop2 f) (hprev : ∀ g : Fin 6, g < f → srFamStop2 g < x) :
    ∃ f : Fin 6, srFamChargedL2 f ≤ x ∧ x ≤ srFamStop2 f ∧ srInFamInterval2 f x ∧
      ∀ g : Fin 6, g < f → srFamStop2 g < x :=
  ⟨f, hL, hR, ⟨le_trans (srFamCharged2_sub_anchor f).1 hL, hR⟩, hprev⟩

theorem sr2sk_famCover_done : stub_pi% @sr2sk_famCover.stmt := by
  intro x hx0 hxT
  unfold srTail2 at hxT
  rcases le_or_gt x (621 / 20000) with h0 | h0
  · exact sr2skd_cover_of 0 (by simp [srFamChargedL2, hx0]) (by simpa [srFamStop2] using h0)
      (fun g hg => absurd hg (Fin.not_lt_zero g))
  rcases le_or_gt x (891 / 20000) with h1 | h1
  · refine sr2skd_cover_of 1 (by simp [srFamChargedL2]; linarith) (by simpa [srFamStop2] using h1) ?_
    intro g hg; fin_cases g <;> simp_all [srFamStop2] <;> contradiction
  rcases le_or_gt x (3783 / 40000) with h2 | h2
  · refine sr2skd_cover_of 2 (by simp [srFamChargedL2]; linarith) (by simpa [srFamStop2] using h2) ?_
    intro g hg; fin_cases g <;> simp_all [srFamStop2] <;> first | contradiction | linarith
  rcases le_or_gt x (204899697 / 1000000000) with h3 | h3
  · refine sr2skd_cover_of 3 (by simp [srFamChargedL2]; linarith) (by simpa [srFamStop2] using h3) ?_
    intro g hg; fin_cases g <;> simp_all [srFamStop2] <;> first | contradiction | linarith
  rcases le_or_gt x (285937 / 1000000) with h4 | h4
  · refine sr2skd_cover_of 4 (by simp [srFamChargedL2]; linarith) (by simpa [srFamStop2] using h4) ?_
    intro g hg; fin_cases g <;> simp_all [srFamStop2] <;> first | contradiction | linarith
  · refine sr2skd_cover_of 5 (by simp [srFamChargedL2]; linarith) (by simpa [srFamStop2] using hxT) ?_
    intro g hg; fin_cases g <;> simp_all [srFamStop2] <;> first | contradiction | linarith

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Full `listTask` Driver & Top-Level Reduction (`ModSrFullDriver`)

1. Computes `eLo = ⌊Nat.log2 n · srP2⌋` and `qLo = 2 ^ eLo` in `O(log₂ n)` steps using
   `srLog2Body`, `srDivNatBody`, and `srPow2ScalarBody`.
2. Branches on `(N₀ ≤ n ∧ qLo ≤ q ∧ q ≤ 16 * qLo)`:
   - **Fast path**: invokes `srRootPipelineBody` (`srPlanParamsBody` → `srEncodeRootCsrBody` →
     fast root CSR solver `iSolve` → `srDecodeSolsToListTaskBody`).
3. Proves:
   - `sr2fFullListProg_solves : SolvesN listTask ...` (unconditional correctness for all `n, q, K`)
   - `srFullListProg_polyNeed : PolyNeedN ...` (polynomial word, cell, and depth bounds)
   - `sr2fModList_solved_of_rootSolver`: reduces `SrModListSolved srP2 srTarget2`
     to `SrFastRootSolverRate2` (the concrete sub-cubic root CSR solver rate).
   - `sr2f_apsp_target_2853230_of_rootSolver`: reduces `EndStatement.APSP.SolvedInTime (14266149 / 5000000)`
     to `SrFastRootSolverRate2` via `sr2o_apsp_target_2853230_of_srModList`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Filter

/-! ## 1. Exact Integer `q`-Window Bounds -/

lemma sr2fQWinExp_le_log2 (n : ℕ) : srQWinExp2 n ≤ Nat.log2 n := by
  unfold srQWinExp2
  exact Nat.div_le_of_le_mul (by omega)

lemma sr2fQWinLo_le_n {n : ℕ} (hn : 1 ≤ n) : srQWinLo2 n ≤ n := by
  unfold srQWinLo2
  calc 2 ^ srQWinExp2 n ≤ 2 ^ Nat.log2 n := Nat.pow_le_pow_right (by norm_num) (sr2fQWinExp_le_log2 n)
    _ ≤ n := Nat.log2_self_le (by omega)

/-- Every `(n, q)` with `n ≥ 1` and `n ^ srP2 ≤ q ≤ 4 * n ^ srP2` lies in the exact integer
window `srQWinLo2 n ≤ q ∧ q ≤ 16 * srQWinLo2 n`. -/
theorem sr2fQWin_of_rpow {n q : ℕ} (hn : 1 ≤ n)
    (hlo : (n : ℝ) ^ (srP2 : ℝ) ≤ (q : ℝ))
    (hhi : (q : ℝ) ≤ 4 * (n : ℝ) ^ (srP2 : ℝ)) :
    srQWinLo2 n ≤ q ∧ q ≤ 16 * srQWinLo2 n := by
  set L := Nat.log2 n
  have h2L_le : (2 : ℝ) ^ (L : ℝ) ≤ (n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.log2_self_le (by omega : n ≠ 0)
  have hn_lt : (n : ℝ) ≤ (2 : ℝ) ^ ((L + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_log2_self (n := n)).le
  have hp_nn : (0 : ℝ) ≤ (srP2 : ℝ) := sr2oP_pos.le
  have hp_le1 : (srP2 : ℝ) ≤ 1 := sr2oP_lt_one.le
  have he_le : ((srQWinExp2 n : ℕ) : ℝ) ≤ (L : ℝ) * (srP2 : ℝ) := by
    unfold srQWinExp2 srP2
    have hmul : (L * 799647887) / 2500000000 * 2500000000 ≤ L * 799647887 := Nat.div_mul_le_self _ _
    have hR : (((L * 799647887) / 2500000000 : ℕ) : ℝ) * 2500000000 ≤ (L : ℝ) * 799647887 := by
      exact_mod_cast hmul
    push_cast
    linarith
  have he_gt : (L : ℝ) * (srP2 : ℝ) ≤ ((srQWinExp2 n : ℕ) : ℝ) + 1 := by
    unfold srQWinExp2 srP2
    have hlt : L * 799647887 < ((L * 799647887) / 2500000000 + 1) * 2500000000 := by
      have := Nat.lt_div_mul_add (a := L * 799647887) (b := 2500000000) (by norm_num)
      linarith
    have hR : (L : ℝ) * 799647887 ≤ ((((L * 799647887) / 2500000000 : ℕ) : ℝ) + 1) * 2500000000 := by
      exact_mod_cast hlt.le
    push_cast
    linarith
  constructor
  · have h1 : ((srQWinLo2 n : ℕ) : ℝ) ≤ (q : ℝ) := by
      unfold srQWinLo2
      calc ((2 ^ srQWinExp2 n : ℕ) : ℝ)
          = (2 : ℝ) ^ ((srQWinExp2 n : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
        _ ≤ (2 : ℝ) ^ ((L : ℝ) * (srP2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he_le
        _ = ((2 : ℝ) ^ (L : ℝ)) ^ (srP2 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]
        _ ≤ (n : ℝ) ^ (srP2 : ℝ) := Real.rpow_le_rpow (by positivity) h2L_le hp_nn
        _ ≤ (q : ℝ) := hlo
    exact_mod_cast h1
  · have h2 : (q : ℝ) ≤ ((16 * srQWinLo2 n : ℕ) : ℝ) := by
      unfold srQWinLo2
      have hexp : ((L + 1 : ℕ) : ℝ) * (srP2 : ℝ) ≤ ((srQWinExp2 n : ℕ) : ℝ) + 2 := by
        push_cast; nlinarith
      have hpow : (2 : ℝ) ^ (((srQWinExp2 n : ℕ) : ℝ) + 2) = 4 * ((2 ^ srQWinExp2 n : ℕ) : ℝ) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
        push_cast; ring
      calc (q : ℝ)
          ≤ 4 * (n : ℝ) ^ (srP2 : ℝ) := hhi
        _ ≤ 4 * ((2 : ℝ) ^ ((L + 1 : ℕ) : ℝ)) ^ (srP2 : ℝ) := by
            gcongr
        _ = 4 * (2 : ℝ) ^ (((L + 1 : ℕ) : ℝ) * (srP2 : ℝ)) := by
            rw [← Real.rpow_mul (by norm_num)]
        _ ≤ 4 * (2 : ℝ) ^ (((srQWinExp2 n : ℕ) : ℝ) + 2) := by
            gcongr; norm_num
        _ = ((16 * 2 ^ srQWinExp2 n : ℕ) : ℝ) := by rw [hpow]; push_cast; ring
    exact_mod_cast h2

/-! ## 2. Concrete Light-RAM Branching Driver (`sr2fFullListBody`) -/

/-- **Top-Level Light-RAM Branching Driver (`sr2fFullListBody`)**:
Checks `N₀ ≤ n` and `srQWinLo2 n ≤ q ≤ 16 * srQWinLo2 n`:
- If inside the window, calls `iFast` (`srRootPipelineBody`).
- Otherwise, calls `iFallback` (`srListTaskFallbackBody`).
Entry locals (`0..11`): `listTask.args x ++ [fr]`. Scratch: `12..15`. -/
def sr2fFullListBody (N0 iLog2 iDiv iPow2S iFast iFallback : ℕ) : Stmt :=
  .ite (v 0 <' k N0)
    (.call iFallback [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11] 0)
    (.call iLog2 [v 0] 12 ;;
     .set 13 (v 12 *' k 799647887) ;;
     .call iDiv [v 13, k 2500000000] 14 ;;
     .call iPow2S [v 14] 15 ;;
     .ite (v 1 <' v 15)
       (.call iFallback [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11] 0)
       (.ite (k 16 *' v 15 <' v 1)
         (.call iFallback [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11] 0)
         (.call iFast [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11] 0)))

/-- Window-check overhead of `sr2fFullListBody`: `O(Nat.log2 n + 1)`. -/
def sr2fFullWindowSteps (n : ℕ) : ℕ :=
  srLog2Steps n + srDivNatSteps (Nat.log2 n * 799647887) 2500000000 +
    srPow2ScalarSteps (srQWinExp2 n) + 120

/-- Concrete `TaskN` step function for `sr2fFullListBody`:
returns `fastSteps` inside the `(N₀, qLo)` window and `fallbackSteps` outside. -/
def sr2fFullListTime (N0 : ℕ) (solveSteps : List ℕ → ℕ) (ps : List ℕ) : ℕ :=
  let n := ps.getD 0 0
  let q := ps.getD 1 0
  let K := ps.getD 2 0
  let qLo := srQWinLo2 n
  sr2fFullWindowSteps n +
    if N0 ≤ n ∧ qLo ≤ q ∧ q ≤ 16 * qLo then
      srRootPipelineSteps n q K (solveSteps [n, q, K])
    else
      srListTaskFallbackSteps n q

/-- Concrete `TaskN` resource need for `sr2fFullListBody`:
max of fallback need, root-pipeline base need, and solver need. -/
private lemma sr_getD_le_prod_succ_drv (ps : List ℕ) (i : ℕ) :
    ps.getD i 0 + 1 ≤ (ps.map (· + 1)).prod := by
  by_cases hi : i < ps.length
  · rw [List.getD_eq_getElem _ _ hi]
    have hmem : ps[i] + 1 ∈ ps.map (· + 1) := List.mem_map.mpr ⟨ps[i], List.getElem_mem hi, rfl⟩
    have hpos : ∀ a ∈ ps.map (· + 1), 1 ≤ a := by
      intro a ha; rcases List.mem_map.mp ha with ⟨b, _, rfl⟩; omega
    generalize hL : ps.map (· + 1) = L at hmem hpos ⊢
    clear hL
    induction L with
    | nil => cases hmem
    | cons hd tl ih =>
      simp only [List.prod_cons, List.mem_cons] at hmem ⊢
      rcases hmem with rfl | htl
      · have htl_pos : 1 ≤ tl.prod := by
          clear * - hpos
          induction tl with
          | nil => simp
          | cons x xs ihx =>
            simp only [List.prod_cons]
            have h1 := hpos x (by simp)
            have h2 := ihx (fun a ha => hpos a (by simp only [List.mem_cons] at ha ⊢; tauto))
            nlinarith
        nlinarith
      · have hhd_pos := hpos hd (by simp)
        have hle := ih htl (fun a ha => hpos a (by simp [ha]))
        nlinarith
  · rw [List.getD_eq_default _ _ (by omega)]
    clear hi
    induction ps with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons, List.prod_cons]; nlinarith

/-- **`srFullListNeed2` is `PolyNeedN`** whenever `solveNeed` is `PolyNeedN`. -/
theorem sr2fFullListNeed_poly {N0 M : ℕ} {solveNeed : List ℕ → Need}
    (hsolve : PolyNeedN solveNeed) :
    PolyNeedN (srFullListNeed2 N0 M solveNeed) := by
  obtain ⟨sS, kS, hS⟩ := hsolve
  obtain ⟨sF, kF, hF⟩ := srListTaskFallbackNeed_poly
  let c0 := srQScale * M + N0 + 1024
  let s0 := max (max sS sF) (Nat.log2 c0 + 42) + 2
  let k0 := max (max kS kF) 3
  refine ⟨s0, k0, fun ps => ?_⟩
  set P := (ps.map (· + 1)).prod
  have h0 : ps.getD 0 0 + 1 ≤ P := sr_getD_le_prod_succ_drv ps 0
  have h1 : ps.getD 1 0 + 1 ≤ P := sr_getD_le_prod_succ_drv ps 1
  have h2 : ps.getD 2 0 + 1 ≤ P := sr_getD_le_prod_succ_drv ps 2
  have hP1 : 1 ≤ P := by omega
  have hP2 : P ≤ P ^ 2 := by nlinarith
  have hP3 : P ^ 2 ≤ P ^ 3 := by nlinarith
  have hP3k : P ^ 3 ≤ P ^ k0 := Nat.pow_le_pow_right hP1 (by omega)
  have hn : ps.getD 0 0 ≤ P := by omega
  have hq : ps.getD 1 0 ≤ P := by omega
  have hK : ps.getD 2 0 ≤ P := by omega
  have hn2 : ps.getD 0 0 * ps.getD 0 0 ≤ P ^ 2 := by nlinarith
  have hn2q : ps.getD 0 0 * ps.getD 0 0 * ps.getD 1 0 ≤ P ^ 3 := by nlinarith
  have hn2K : ps.getD 0 0 * ps.getD 0 0 * ps.getD 2 0 ≤ P ^ 3 := by nlinarith
  have hlog : Nat.log2 (ps.getD 0 0) ≤ P := le_trans (Nat.log2_le_self _) hn
  have hpow3 : 2 ^ (3 * Nat.log2 (ps.getD 0 0)) ≤ P ^ 3 := by
    by_cases hn0 : ps.getD 0 0 = 0
    · rw [hn0]; simp; exact le_trans hP1 (le_trans hP2 hP3)
    · have h2L : 2 ^ Nat.log2 (ps.getD 0 0) ≤ P :=
        le_trans (Nat.log2_self_le hn0) hn
      calc 2 ^ (3 * Nat.log2 (ps.getD 0 0))
          = (2 ^ Nat.log2 (ps.getD 0 0)) ^ 3 := by rw [mul_comm, pow_mul]
        _ ≤ P ^ 3 := Nat.pow_le_pow_left h2L 3
  have hc0_le : c0 ≤ 2 ^ (Nat.log2 c0 + 1) := (Nat.lt_log2_self (n := c0)).le
  have h2s_c0 : 2 ^ (Nat.log2 c0 + 1) * 2 ^ 41 ≤ 2 ^ (s0 - 1) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2_41 : 10 ^ 12 ≤ 2 ^ 41 := by norm_num
  have hhalf_pb : 2 ^ (s0 - 1) * P ^ k0 + 2 ^ (s0 - 1) * P ^ k0 = polyBound s0 k0 ps := by
    unfold polyBound; dsimp only [P]
    have hpow : 2 ^ s0 = 2 * 2 ^ (s0 - 1) := by
      have : s0 = (s0 - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    rw [hpow]; ring
  have hS_le : polyBound sS kS ps ≤ 2 ^ (s0 - 1) * P ^ k0 := by
    have hm := polyBound_mono (s := sS) (s' := s0 - 1) (k := kS) (k' := k0) (by omega) (by omega) ps
    simpa [polyBound, P] using hm
  have hF_le : polyBound sF kF ps ≤ 2 ^ (s0 - 1) * P ^ k0 := by
    have hm := polyBound_mono (s := sF) (s' := s0 - 1) (k := kF) (k' := k0) (by omega) (by omega) ps
    simpa [polyBound, P] using hm
  have hSps := hS ps
  have hFps := hF ps
  set B2 : ℕ := 2 ^ (s0 - 1)
  have hbase_le : c0 ≤ B2 := by
    have h1 : 1 ≤ 2 ^ 41 := Nat.one_le_two_pow
    have h2 : c0 * 1 ≤ 2 ^ (Nat.log2 c0 + 1) * 2 ^ 41 := Nat.mul_le_mul hc0_le h1
    rw [mul_one] at h2
    exact le_trans h2 h2s_c0
  have h10_11 : 10 ^ 11 ≤ B2 := by
    have h1 : 1 ≤ 2 ^ (Nat.log2 c0 + 1) := Nat.one_le_two_pow
    have h2 : 10 ^ 11 ≤ 10 ^ 12 := by norm_num
    have h3 : 1 * 10 ^ 12 ≤ 2 ^ (Nat.log2 c0 + 1) * 2 ^ 41 := Nat.mul_le_mul h1 h2_41
    rw [one_mul] at h3
    exact le_trans h2 (le_trans h3 h2s_c0)
  have h100_le : 100 ≤ B2 := le_trans (by norm_num : 100 ≤ 10 ^ 11) h10_11
  have hPk0_pos : 1 ≤ P ^ k0 := Nat.pow_pos hP1
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [srFullListNeed2]
    refine max_le (max_le (le_trans hFps.1 (by omega)) (le_trans hSps.1 (by omega))) ?_
    have h2 : srQScale * M + N0 + 256 ≤ c0 := by dsimp only [c0]; omega
    have h3 : 3 * srQScale * (Nat.log2 (ps.getD 0 0) + 1) +
        4 * (ps.getD 0 0 * ps.getD 0 0 * ps.getD 2 0 + 1) +
        2 ^ (3 * Nat.log2 (ps.getD 0 0)) +
        2500000000 * (Nat.log2 (ps.getD 0 0) + 2) +
        16 * ps.getD 0 0 + 2 * ps.getD 1 0 ≤ 10 ^ 11 * P ^ 3 := by
      have hP3_1 : 1 ≤ P ^ 3 := by nlinarith
      have hsc : srQScale = 10 ^ 10 := rfl
      rw [hsc]
      clear * - hn hq hK hlog hn2K hpow3 hP1 hP2 hP3 hP3_1
      nlinarith
    have h4 : 10 ^ 11 * P ^ 3 ≤ B2 * P ^ k0 := Nat.mul_le_mul h10_11 hP3k
    have h5 : c0 ≤ B2 * P ^ k0 := le_trans hbase_le (Nat.le_mul_of_pos_right _ hPk0_pos)
    clear * - h2 h3 h4 h5 hhalf_pb
    omega
  · dsimp only [srFullListNeed2]
    refine max_le (le_trans hFps.2.1 (by omega)) ?_
    have hbase : srRootPipelineBaseCells (ps.getD 0 0) (ps.getD 1 0) (ps.getD 2 0) ≤ B2 * P ^ k0 := by
      unfold srRootPipelineBaseCells
      have h1 : 5 * ps.getD 0 0 * ps.getD 0 0 * ps.getD 2 0 +
          4 * ps.getD 0 0 * ps.getD 0 0 + ps.getD 0 0 * ps.getD 0 0 * ps.getD 1 0 +
          ps.getD 0 0 + 3 * ps.getD 1 0 + 80 ≤ 100 * P ^ 3 := by
        have hP3_1 : 1 ≤ P ^ 3 := by nlinarith
        have h5a : 5 * ps.getD 0 0 * ps.getD 0 0 * ps.getD 2 0 =
            5 * (ps.getD 0 0 * ps.getD 0 0 * ps.getD 2 0) := by ring
        have h4a : 4 * ps.getD 0 0 * ps.getD 0 0 = 4 * (ps.getD 0 0 * ps.getD 0 0) := by ring
        clear * - hn hq hn2 hn2q hn2K hP1 hP2 hP3 hP3_1 h5a h4a
        nlinarith
      exact le_trans h1 (Nat.mul_le_mul h100_le hP3k)
    have hsc : (solveNeed ps).cells ≤ B2 * P ^ k0 := le_trans hSps.2.1 hS_le
    clear * - hbase hsc hhalf_pb
    omega
  · dsimp only [srFullListNeed2]
    have h1 : 10 ≤ B2 * P ^ k0 :=
      le_trans (le_trans (by norm_num : 10 ≤ 100) h100_le) (Nat.le_mul_of_pos_right _ hPk0_pos)
    have h2 : (solveNeed ps).depth ≤ B2 * P ^ k0 := le_trans hSps.2.2 hS_le
    have h3 : 6 ≤ B2 * P ^ k0 := le_trans (by norm_num : 6 ≤ 10) h1
    clear * - h1 h2 h3 hhalf_pb
    omega

/-! ## 3. Complete `SolvesN listTask` & Top-Level Reduction Theorems -/

/-- Assembled full Light-RAM program combining `P_solve`, `srListTaskFallbackProg`,
`srPlanParamsBody`, `srRootPipelineBody`, and `sr2fFullListBody`. -/
def sr2fFullListProg (N0 M : ℕ) (P_solve : Program) (iSolve : ℕ) : Program :=
  let b := P_solve.length
  let iPow2 := b + 0
  let iBin := b + 1
  let iDict := b + 2
  let iEnc := b + 3
  let iDec := b + 4
  let iFall := b + 5
  let iLog2 := b + 6
  let iLog4 := b + 7
  let iDiv := b + 8
  let iPow2S := b + 9
  let iPlan := b + 10
  let iFast := b + 11
  P_solve ++
    [ srPow2Body,
      srBinSearchBody,
      srDirectDictBody iPow2 iBin,
      srEncodeRootCsrBody,
      srDecodeSolsToListTaskBody,
      srListTaskFallbackBody iEnc iDict iDec,
      srLog2Body,
      srLog4Plus1Body,
      srDivNatBody,
      srPow2ScalarBody,
      srPlanParamsBody iLog2 iLog4 iDiv iPow2S,
      srRootPipelineBody M iPlan iEnc iSolve iDec,
      sr2fFullListBody N0 iLog2 iDiv iPow2S iFast iFall ]

set_option maxHeartbeats 1200000 in
/-- **Unconditional `SolvesN listTask` Theorem for `sr2fFullListProg`**:
solves `listTask` for ALL `n ≥ 1`, ALL power-of-two `q = 2^w`, and ALL `K`, dispatching to
`srRootPipelineBody` inside the `(N₀, qLo)` window and `srListTaskFallbackBody` outside. -/
theorem sr2fFullListProg_solves {N0 M : ℕ} {P_solve : Program} {iSolve : ℕ}
    {solveSteps : List ℕ → ℕ} {solveNeed : List ℕ → Need}
    (hM : 1 ≤ M)
    (hSolve : ∀ (R : Program) (lim : Limits) (dp : ℕ) (x : ListInst) (w fr : ℕ) (μ μ1 : ℕ → ℤ),
      x.Pre μ fr → x.q = 2 ^ w →
      N0 ≤ x.n → srQWinLo2 x.n ≤ x.q → x.q ≤ 16 * srQWinLo2 x.n →
      (srFullListNeed2 N0 M solveNeed [x.n, x.q, x.K]).Ok lim fr dp →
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
      SrRootSolverSpec lim (P_solve ++ R) (dp + 1) iSolve x w fr
        PARAM_OUT T_TAB E_OFF E_I E_D L_OFF L_VAL POW2 SOLS_OUT SCRATCH
        (solveSteps [x.n, x.q, x.K]) μ1) :
    SolvesN listTask (sr2fFullListProg N0 M P_solve iSolve) (P_solve.length + 12)
      (sr2fFullListTime N0 solveSteps) (srFullListNeed2 N0 M solveNeed) := by
  let b := P_solve.length
  let suffix : Program :=
    [ srPow2Body,
      srBinSearchBody,
      srDirectDictBody (b + 0) (b + 1),
      srEncodeRootCsrBody,
      srDecodeSolsToListTaskBody,
      srListTaskFallbackBody (b + 3) (b + 2) (b + 4),
      srLog2Body,
      srLog4Plus1Body,
      srDivNatBody,
      srPow2ScalarBody,
      srPlanParamsBody (b + 6) (b + 7) (b + 8) (b + 9),
      srRootPipelineBody M (b + 10) (b + 3) iSolve (b + 4),
      sr2fFullListBody N0 (b + 6) (b + 8) (b + 9) (b + 11) (b + 5) ]
  have hprog_eq : sr2fFullListProg N0 M P_solve iSolve = P_solve ++ suffix := rfl
  refine ⟨sr2fFullListBody N0 (b + 6) (b + 8) (b + 9) (b + 11) (b + 5), ?_, ?_⟩
  · rw [hprog_eq, List.getElem?_append_right (Nat.le_add_right b 12), Nat.add_sub_cancel_left]; rfl
  intro Rext lim dp x μ fr hpre hok
  set P := sr2fFullListProg N0 M P_solve iSolve ++ Rext
  have hP_eq : P = P_solve ++ (suffix ++ Rext) := by
    dsimp only [P]; rw [hprog_eq, List.append_assoc]
  have hsl : suffix.length = 13 := rfl
  have hget : ∀ k (hk : k < 13), P[b + k]? = suffix[k]? := fun k hk => by
    rw [hP_eq, List.getElem?_append_right (Nat.le_add_right b k), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  have hpPow2 : P[b + 0]? = some srPow2Body := hget 0 (by omega)
  have hpBin : P[b + 1]? = some srBinSearchBody := hget 1 (by omega)
  have hpDict : P[b + 2]? = some (srDirectDictBody (b + 0) (b + 1)) := hget 2 (by omega)
  have hpEnc : P[b + 3]? = some srEncodeRootCsrBody := hget 3 (by omega)
  have hpDec : P[b + 4]? = some srDecodeSolsToListTaskBody := hget 4 (by omega)
  have hpFall : P[b + 5]? = some (srListTaskFallbackBody (b + 3) (b + 2) (b + 4)) := hget 5 (by omega)
  have hpLog2 : P[b + 6]? = some srLog2Body := hget 6 (by omega)
  have hpLog4 : P[b + 7]? = some srLog4Plus1Body := hget 7 (by omega)
  have hpDiv : P[b + 8]? = some srDivNatBody := hget 8 (by omega)
  have hpPow2S : P[b + 9]? = some srPow2ScalarBody := hget 9 (by omega)
  have hpPlan : P[b + 10]? = some (srPlanParamsBody (b + 6) (b + 7) (b + 8) (b + 9)) := hget 10 (by omega)
  have hpFast : P[b + 11]? = some (srRootPipelineBody M (b + 10) (b + 3) iSolve (b + 4)) := hget 11 (by omega)
  have hn1 : 1 ≤ x.n := hpre.n_pos
  have hsw : (lim.space : ℤ) ≤ lim.word := hok.space
  have hok_w := hok.word
  have hok_c := hok.cells
  have hok_d := hok.depth
  simp only [listTask, srFullListNeed2, List.getD_cons_zero, List.getD_cons_succ] at hok_w hok_c hok_d
  have hword_big : ((srQScale * M + 3 * srQScale * (Nat.log2 x.n + 1) +
      4 * (x.n * x.n * x.K + 1) + 2 ^ (3 * Nat.log2 x.n) +
      2500000000 * (Nat.log2 x.n + 2) + 16 * x.n + 2 * x.q + N0 + 256 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast le_max_right _ _) hok_w
  have hw_pipe : ((srQScale * M + 3 * srQScale * (Nat.log2 x.n + 1) +
      4 * (x.n * x.n * x.K + 1) + 2 ^ (3 * Nat.log2 x.n) + 2 * x.q + 64 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : srQScale * M + 3 * srQScale * (Nat.log2 x.n + 1) +
      4 * (x.n * x.n * x.K + 1) + 2 ^ (3 * Nat.log2 x.n) + 2 * x.q + 64 ≤
      srQScale * M + 3 * srQScale * (Nat.log2 x.n + 1) +
      4 * (x.n * x.n * x.K + 1) + 2 ^ (3 * Nat.log2 x.n) +
      2500000000 * (Nat.log2 x.n + 2) + 16 * x.n + 2 * x.q + N0 + 256)) hword_big
  have hw_tail : ((2500000000 * (Nat.log2 x.n + 2) + 16 * x.n + 2 * x.q + N0 + 256 : ℕ) : ℤ) ≤ lim.word := by
    have hle : 2500000000 * (Nat.log2 x.n + 2) + 16 * x.n + 2 * x.q + N0 + 256 ≤
        srQScale * M + 3 * srQScale * (Nat.log2 x.n + 1) +
        4 * (x.n * x.n * x.K + 1) + 2 ^ (3 * Nat.log2 x.n) +
        2500000000 * (Nat.log2 x.n + 2) + 16 * x.n + 2 * x.q + N0 + 256 := by
      have h0 : 0 ≤ srQScale * M + 3 * srQScale * (Nat.log2 x.n + 1) +
          4 * (x.n * x.n * x.K + 1) + 2 ^ (3 * Nat.log2 x.n) := Nat.zero_le _
      linarith
    exact le_trans (by exact_mod_cast hle) hword_big
  have hw_N0 : (N0 : ℤ) ≤ lim.word := by omega
  have hw_q : ((2 * x.q + 64 : ℕ) : ℤ) ≤ lim.word := by omega
  have hw_2n2 : ((2 * x.n + 2 : ℕ) : ℤ) ≤ lim.word := by omega
  have hdp_fall : dp + 1 + 4 ≤ lim.depth := by
    have : 10 ≤ max 10 ((solveNeed [x.n, x.q, x.K]).depth + 6) := le_max_left _ _
    omega
  have hdp_fast : dp + 1 + 3 ≤ lim.depth := by omega
  have hsp_fall : fr + srListTaskFallbackCells x.n x.q ≤ lim.space := by
    have : srListTaskFallbackCells x.n x.q ≤ max (srListTaskFallbackCells x.n x.q)
        (srRootPipelineBaseCells x.n x.q x.K + (solveNeed [x.n, x.q, x.K]).cells) := le_max_left _ _
    omega
  have hsp_fast : fr + srRootPipelineBaseCells x.n x.q x.K ≤ lim.space := by
    have : srRootPipelineBaseCells x.n x.q x.K ≤ max (srListTaskFallbackCells x.n x.q)
        (srRootPipelineBaseCells x.n x.q x.K + (solveNeed [x.n, x.q, x.K]).cells) :=
      le_trans (Nat.le_add_right _ _) (le_max_right _ _)
    omega
  have hFall_meets : Meets lim P (b + 5) (dp + 1) (listTask.args x ++ [(fr : ℤ)]) μ
      (srListTaskFallbackSteps x.n x.q) fun r μ' => listTask.Post x μ fr r μ' :=
    Meets.of_body hpFall (srListTaskFallback_ends hpPow2 hpBin hpDict hpEnc hpDec
      hpre hdp_fall hsp_fall hsw hw_q)
  unfold sr2fFullListBody sr2fFullListTime
  simp only [listTask, List.getD_cons_zero, List.getD_cons_succ]
  set loc0 := frame (listTask.args x ++ [(fr : ℤ)])
  have hl0 : loc0 0 = (x.n : ℤ) := by simp [loc0, listTask, frame]
  have hl1 : loc0 1 = (x.q : ℤ) := by simp [loc0, listTask, frame]
  have hargs0 : (∀ e ∈ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11],
      e.Safe lim ⟨loc0, μ⟩) ∧
      [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11].map (Expr.val ⟨loc0, μ⟩) =
        listTask.args x ++ [(fr : ℤ)] := by
    simp [loc0, listTask, Expr.Safe, Expr.val, frame]
  have hwin_def : sr2fFullWindowSteps x.n =
      srLog2Steps x.n + srDivNatSteps (Nat.log2 x.n * 799647887) 2500000000 +
      srPow2ScalarSteps (srQWinExp2 x.n) + 120 := rfl
  refine Ends.iteLast (fun hltN0 => ?_) (fun hgeN0 => ?_)
    (by simp [Cond.Safe, Expr.Safe]; omega) (by simp only [Cond.cost, Expr.cost]; omega)
  · have hn_lt : x.n < N0 := by simp [Cond.Holds, Expr.val] at hltN0; omega
    have hcond_f : ¬ (N0 ≤ x.n ∧ srQWinLo2 x.n ≤ x.q ∧ x.q ≤ 16 * srQWinLo2 x.n) := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hcond_f)]
    refine Ends.callLast hFall_meets (fun _ _ h => h) hargs0 (by omega)
      (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost, hwin_def]; omega)
  · have hn_ge : N0 ≤ x.n := by simp [Cond.Holds, Expr.val] at hgeN0; omega
    refine Ends.callThen (srLog2_meets hpLog2 hn1 hw_2n2) ?_
      (by simp [Expr.Safe, Expr.val]) (by omega)
      (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost, hwin_def]; omega)
    rintro rL μL ⟨hμL, hrL⟩; subst μL; subst hrL
    set loc1 := Function.update loc0 12 (Nat.log2 x.n : ℤ)
    have hmul_w : ((Nat.log2 x.n * 799647887 : ℕ) : ℤ) ≤ lim.word := by
      have : Nat.log2 x.n * 799647887 ≤ 2500000000 * (Nat.log2 x.n + 2) := by clear * -; omega
      clear * - this hw_tail; omega
    refine sr_setThen ((Nat.log2 x.n * 799647887 : ℕ) : ℤ) ?_
      (sr_gv_mulN (sr_gv_var (i := 12) (w := (Nat.log2 x.n : ℤ)) (by simp))
        (sr_gv_const (c := 799647887) (by clear * - hw_tail; omega)) hmul_w)
      (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost, hwin_def]; omega)
    set loc2 := Function.update loc1 13 ((Nat.log2 x.n * 799647887 : ℕ) : ℤ)
    have hdiv_w : ((Nat.log2 x.n * 799647887 + 2500000000 + 1 : ℕ) : ℤ) ≤ lim.word := by
      have : Nat.log2 x.n * 799647887 + 2500000000 + 1 ≤ 2500000000 * (Nat.log2 x.n + 2) := by clear * -; omega
      clear * - this hw_tail; omega
    refine Ends.callThen (srDivNat_meets hpDiv (a := Nat.log2 x.n * 799647887) (b := 2500000000)
        (by norm_num) hdiv_w) ?_
      (by simp [Expr.Safe, Expr.val]; clear * - hw_tail; omega) (by omega)
      (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost, hwin_def]; omega)
    rintro rE μE ⟨hμE, hrE⟩; subst μE; subst hrE
    set loc3 := Function.update loc2 14 ((srQWinExp2 x.n : ℕ) : ℤ)
    have hqLo_le : srQWinLo2 x.n ≤ x.n := sr2fQWinLo_le_n hn1
    have hpow_w : ((srQWinLo2 x.n : ℕ) : ℤ) ≤ lim.word := by clear * - hqLo_le hw_2n2; omega
    refine Ends.callThen (srPow2Scalar_meets hpPow2S (e := srQWinExp2 x.n) hpow_w) ?_
      (by simp [Expr.Safe, Expr.val, srQWinExp2]) (by omega)
      (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost, hwin_def]; omega)
    rintro rQ μQ ⟨hμQ, hrQ⟩; subst μQ; subst hrQ
    set loc4 := Function.update loc3 15 ((srQWinLo2 x.n : ℕ) : ℤ)
    have hargs4 : (∀ e ∈ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11],
        e.Safe lim ⟨loc4, μ⟩) ∧
        [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11].map (Expr.val ⟨loc4, μ⟩) =
          listTask.args x ++ [(fr : ℤ)] := by
      simp [loc4, loc3, loc2, loc1, loc0, listTask, Expr.Safe, Expr.val, frame]
    have hl1_4 : loc4 1 = (x.q : ℤ) := by simp [loc4, loc3, loc2, loc1, hl1]
    have hl15_4 : loc4 15 = (srQWinLo2 x.n : ℤ) := by simp [loc4, srQWinLo2]
    refine Ends.iteLast (fun hq_lt => ?_) (fun hq_ge => ?_)
      (by simp [Cond.Safe, Expr.Safe])
      (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost, hwin_def]; omega)
    · have hlt : x.q < srQWinLo2 x.n := by
        have h' : loc4 1 < loc4 15 := hq_lt
        rw [hl1_4, hl15_4] at h'; omega
      have hcond_f : ¬ (N0 ≤ x.n ∧ srQWinLo2 x.n ≤ x.q ∧ x.q ≤ 16 * srQWinLo2 x.n) := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hcond_f)]
      refine Ends.callLast hFall_meets (fun _ _ h => h) hargs4 (by omega)
        (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost, hwin_def]; omega)
    · have hge : srQWinLo2 x.n ≤ x.q := by
        have h' : ¬ (loc4 1 < loc4 15) := hq_ge
        rw [hl1_4, hl15_4] at h'; omega
      have h16qLo : SrGives lim ⟨loc4, μ⟩ (k 16 *' v 15) ((16 * srQWinLo2 x.n : ℕ) : ℤ) :=
        sr_gv_mulN (sr_gv_const (c := 16) (by clear * - hw_tail; omega)) (sr_gv_var hl15_4)
          (by clear * - hqLo_le hw_tail; omega)
      refine Ends.iteLast (fun hq_gt => ?_) (fun hq_le => ?_)
        ⟨h16qLo.1, trivial⟩
        (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost, hwin_def]; omega)
      · have hgt : 16 * srQWinLo2 x.n < x.q := by
          have h' : (k 16 *' v 15).val ⟨loc4, μ⟩ < loc4 1 := hq_gt
          rw [h16qLo.2, hl1_4] at h'; omega
        have hcond_f : ¬ (N0 ≤ x.n ∧ srQWinLo2 x.n ≤ x.q ∧ x.q ≤ 16 * srQWinLo2 x.n) := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hcond_f)]
        refine Ends.callLast hFall_meets (fun _ _ h => h) hargs4 (by omega)
          (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost, hwin_def]; omega)
      · have hle : x.q ≤ 16 * srQWinLo2 x.n := by
          have h' : ¬ ((k 16 *' v 15).val ⟨loc4, μ⟩ < loc4 1) := hq_le
          rw [h16qLo.2, hl1_4] at h'; omega
        have hcond_t : N0 ≤ x.n ∧ srQWinLo2 x.n ≤ x.q ∧ x.q ≤ 16 * srQWinLo2 x.n := ⟨hn_ge, hge, hle⟩
        rw [ite_eq_left_iff.mpr (fun h => absurd hcond_t h)]
        have hFast_meets : Meets lim P (b + 11) (dp + 1) (listTask.args x ++ [(fr : ℤ)]) μ
            (srRootPipelineSteps x.n x.q x.K (solveSteps [x.n, x.q, x.K]))
            fun r μ' => listTask.Post x μ fr r μ' := by
          refine Meets.of_body hpFast ?_
          refine sr2rpRootPipeline_ends hpLog2 hpLog4 hpDiv hpPow2S hpPlan hpEnc hpDec hpre hM
            hdp_fast hsp_fast hsw hw_pipe ?_
          intro w hq
          dsimp only
          intro μ1 hpres1 hcsr1 hparam1
          rw [hP_eq]
          exact hSolve (suffix ++ Rext) lim dp x w fr μ μ1 hpre hq hn_ge hge hle hok
            hpres1 hcsr1 hparam1
        refine Ends.callLast hFast_meets (fun _ _ h => h) hargs4 (by omega)
          (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost, hwin_def]; omega)

private lemma sr_nat_log2_le_rpow {n : ℕ} :
    (Nat.log2 n : ℝ) ≤ (n : ℝ) := by
  exact_mod_cast Nat.log2_le_self n

private lemma sr_rpow_polylog_le_srCeilExp (κ : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((κ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (3 - (srP2 : ℝ)) * (Real.log (n : ℝ) + 1) ^ κ ≤
        (n : ℝ) ^ (srCeilExp2 + ε) := by
  have hgap : (0 : ℝ) < (srCeilExp2 + ε) - (3 - (srP2 : ℝ)) := by
    linarith [srCeilExp2_lower.1]
  have hlog := sr_eventually_log_pow_le κ ((κ + 1 : ℕ) : ℝ) (r := (srCeilExp2 + ε) - (3 - (srP2 : ℝ))) hgap
  filter_upwards [hlog, eventually_ge_atTop 1] with n hln hn1
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  calc ((κ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (3 - (srP2 : ℝ)) * (Real.log (n : ℝ) + 1) ^ κ
      = (n : ℝ) ^ (3 - (srP2 : ℝ)) * (((κ + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 1) ^ κ) := by ring
    _ ≤ (n : ℝ) ^ (3 - (srP2 : ℝ)) * (n : ℝ) ^ ((srCeilExp2 + ε) - (3 - (srP2 : ℝ))) := by
        gcongr
    _ = (n : ℝ) ^ (srCeilExp2 + ε) := by
        rw [← Real.rpow_add hnR]; congr 1; ring

/-- Keep the rate witness available for any strict final target. -/
theorem sr2f_rate_of_rootSolver (hFast : SrFastRootSolverRate2) :
    SrModListRate srP2 srCeilExp2 := by
  intro ε hε
  obtain ⟨N0, M, P_solve, iSolve, solveSteps, solveNeed, hM, hPoly, hSol, hRate⟩ := hFast ε hε
  refine ⟨sr2fFullListProg N0 M P_solve iSolve, P_solve.length + 12,
    sr2fFullListTime N0 solveSteps, srFullListNeed2 N0 M solveNeed,
    sr2fFullListProg_solves hM hSol, sr2fFullListNeed_poly hPoly, ?_⟩
  intro κ
  obtain ⟨Cs, hCs⟩ := hRate κ
  have hKbd := sr_rpow_polylog_le_srCeilExp κ ε hε
  have hceil_gt2 : (2 : ℝ) ≤ srCeilExp2 + ε := by
    linarith [srCeilExp2_lower.2.2.2]
  have hceil_gt1 : (1 : ℝ) ≤ srCeilExp2 + ε := by linarith
  have hceil_gt0 : (0 : ℝ) ≤ srCeilExp2 + ε := by linarith
  refine ⟨max Cs 0 + 10000, ?_⟩
  filter_upwards [hCs, hKbd, eventually_ge_atTop (max N0 16)] with n hnCs hnK hnBig
  intro q K hqLo hqHi hK
  have hn1 : 1 ≤ n := by omega
  have hnN0 : N0 ≤ n := le_trans (le_max_left _ _) hnBig
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hnBig
  have hwin := sr2fQWin_of_rpow hn1 hqLo hqHi
  have hcond : N0 ≤ n ∧ srQWinLo2 n ≤ q ∧ q ≤ 16 * srQWinLo2 n := ⟨hnN0, hwin.1, hwin.2⟩
  have htime_eq : sr2fFullListTime N0 solveSteps [n, q, K] =
      sr2fFullWindowSteps n + srRootPipelineSteps n q K (solveSteps [n, q, K]) := by
    unfold sr2fFullListTime
    simp only [List.getD_cons_zero, List.getD_cons_succ, hcond, and_self, ↓reduceIte]
  rw [htime_eq]
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set E : ℝ := (n : ℝ) ^ (srCeilExp2 + ε)
  have hpow1 : (n : ℝ) ≤ E := by
    simpa [E, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnR1 hceil_gt1
  have hpow2 : (n : ℝ) ^ (2 : ℕ) ≤ E := by
    dsimp only [E]; rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hnR1 hceil_gt2
  have hpow0 : (1 : ℝ) ≤ E := Real.one_le_rpow hnR1 hceil_gt0
  have hlog_le : (Nat.log2 n : ℝ) ≤ (n : ℝ) := sr_nat_log2_le_rpow
  have hq_le : (q : ℝ) ≤ 16 * (n : ℝ) := by
    have : q ≤ 16 * n := le_trans hwin.2 (Nat.mul_le_mul_left 16 (sr2fQWinLo_le_n hn1))
    exact_mod_cast this
  have hlogq_le : (Nat.log2 q : ℝ) ≤ 16 * (n : ℝ) :=
    le_trans (by exact_mod_cast Nat.log2_le_self q) hq_le
  have hwin_nat : sr2fFullWindowSteps n ≤ 100 * n + 300 := by
    unfold sr2fFullWindowSteps srLog2Steps srDivNatSteps srPow2ScalarSteps
    have h1 : srQWinExp2 n ≤ Nat.log2 n := sr2fQWinExp_le_log2 n
    have h2 : Nat.log2 n * 799647887 / 2500000000 ≤ Nat.log2 n := h1
    have h3 : Nat.log2 n ≤ n := Nat.log2_le_self n
    omega
  have hwin_R : (sr2fFullWindowSteps n : ℝ) ≤ 400 * E := by
    have : (sr2fFullWindowSteps n : ℝ) ≤ 100 * (n : ℝ) + 300 := by exact_mod_cast hwin_nat
    linarith
  have hn2K_R : ((n * n * K : ℕ) : ℝ) ≤ E := by
    have h1 : ((n * n * K : ℕ) : ℝ) = (n : ℝ) ^ (2 : ℝ) * (K : ℝ) := by
      rw [Real.rpow_two]; push_cast; ring
    rw [h1]
    have hK' : (K : ℝ) ≤ ((κ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (1 - (srP2 : ℝ)) * (Real.log (n : ℝ) + 1) ^ κ := by
      push_cast; exact hK
    have h2 : (n : ℝ) ^ (2 : ℝ) * (K : ℝ) ≤
        (n : ℝ) ^ (2 : ℝ) * (((κ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (1 - (srP2 : ℝ)) * (Real.log (n : ℝ) + 1) ^ κ) :=
      mul_le_mul_of_nonneg_left hK' (Real.rpow_nonneg hnR_pos.le 2)
    have h3 : (n : ℝ) ^ (2 : ℝ) * (((κ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (1 - (srP2 : ℝ)) * (Real.log (n : ℝ) + 1) ^ κ) =
        ((κ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (3 - (srP2 : ℝ)) * (Real.log (n : ℝ) + 1) ^ κ := by
      have hadd : (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (1 - (srP2 : ℝ)) = (n : ℝ) ^ (3 - (srP2 : ℝ)) := by
        rw [← Real.rpow_add hnR_pos]; congr 1; ring
      calc (n : ℝ) ^ (2 : ℝ) * (((κ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (1 - (srP2 : ℝ)) * (Real.log (n : ℝ) + 1) ^ κ)
          = ((κ + 1 : ℕ) : ℝ) * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (1 - (srP2 : ℝ))) * (Real.log (n : ℝ) + 1) ^ κ := by ring
        _ = ((κ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (3 - (srP2 : ℝ)) * (Real.log (n : ℝ) + 1) ^ κ := by rw [hadd]
    exact le_trans (le_trans h2 h3.le) hnK
  have hlog4_R : (Nat.log 4 (n * n * K + 1) : ℝ) ≤ E + 1 := by
    have : Nat.log 4 (n * n * K + 1) ≤ n * n * K + 1 := Nat.log_le_self 4 _
    have hR : (Nat.log 4 (n * n * K + 1) : ℝ) ≤ ((n * n * K : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hplan_R : (srPlanParamsSteps n K : ℝ) ≤ 3000 * E := by
    unfold srPlanParamsSteps; push_cast; linarith
  have henc_R : (srEncodeRootCsrSteps n : ℝ) ≤ 400 * E := by
    unfold srEncodeRootCsrSteps
    have hsq : ((n * n : ℕ) : ℝ) = (n : ℝ) ^ (2 : ℕ) := by push_cast; ring
    have hcast : (190 * n * n + 80 * n + 100 : ℝ) = 190 * ((n * n : ℕ) : ℝ) + 80 * (n : ℝ) + 100 := by
      push_cast; ring
    push_cast; rw [hcast, hsq]; linarith
  have hdec_R : (srDecodeSolsToListTaskSteps (n * n * K) : ℝ) ≤ 200 * E := by
    unfold srDecodeSolsToListTaskSteps; push_cast at hn2K_R ⊢; linarith
  have hsolve_R : (solveSteps [n, q, K] : ℝ) ≤ max Cs 0 * E :=
    le_trans (hnCs q K hqLo hqHi hK) (mul_le_mul_of_nonneg_right (le_max_left Cs 0) (by positivity))
  unfold srRootPipelineSteps
  push_cast
  linarith



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: six-cone price bridge (W19 bridge, `ModSr2PriceFanBridge`)

`sr2sk_sixConeOK_done : type_of% @sr2sk_sixConeOK`, i.e. `Valid ∧ PriceTestOK → Sr2PriceOK`.

The rank bound is `ipIncRank_le` (ModIpRank: the proof of `modIncRank_le` with the Zhou
realization as a hypothesis and the proved `modSharePrice_le_done`), applied to the proved
`zhou_realization_done` (ModZbZhou).
-/

namespace APSPResearch.Modular.SharedRows

/-- **Six-cone bridge.** A valid axes record that passes the barycenter price test (B.5)
is rank-certified: `Sr2PriceOK`. -/
theorem sr2sk_sixConeOK_done : stub_pi% @sr2sk_sixConeOK.stmt := by
  intro a ha hok
  exact ⟨ha, fun M φ hφ => ipIncRank_le zhou_realization_done a ha hok M φ hφ⟩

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
# `sr2sk_incProdOK`, part 1: plans for rank-certified menus (`ModSr2IncProdP`)

The proved IP parts (`ModIpDims`, `ModIpRank`, `ModIpMix`, `ModIpP`) take `IncFactor.OK`
(`Valid ∧ PriceTestOK`). Of `PriceTestOK` they use only the asymptotic-rank bound
`ipIncRank_le`, which is exactly the second half of `Sr2PriceOK`. Here the same proofs are
restated for `sr2FactorOK`:
* `sr2ipWeak`: the part of admissibility that the leg-size and price lemmas use (`Valid` for a
  sparse factor, positive rates for a dense one); both `IncFactor.OK` and `sr2FactorOK` give it.
* `sr2ip_factor_legs`, `sr2ip_mixDims_le`, `sr2ip_price_nonneg` (from `ipFactor_legs`,
  `ipMixDims_le_done`, `ipt_price_nonneg`).
* `sr2ip_sparse_rank` (IP1-S from the rank bound itself; no Zhou placement needed),
  `sr2ip_mixT_rank`, `sr2ip_mix_rank` (IP2-M).
* `sr2ip_plan_exists` (IP-P for `sr2FactorOK` menus).
-/

namespace APSPResearch.Modular.SharedRows

open Classical Finset

/-! ## Weak admissibility -/

/-- What the leg-size and price lemmas use of an admissible factor. -/
def sr2ipWeak : IncFactor → Prop
  | .sparse a _ => a.Valid
  | .dense l w c _ => 0 < l ∧ 0 < w ∧ 0 < c


theorem sr2ip_weak_of_sr2 {f : IncFactor} (hf : sr2FactorOK f) : sr2ipWeak f := by
  cases f with
  | sparse a k => exact hf.1
  | dense l w c k => exact hf

/-! ## Leg sizes and prices (copies of `ModIpDims`, `ipt_price_nonneg`) -/
/-- Generic: a multiplicative leg size bounded per copy is bounded on the mixed block. -/
theorem sr2ip_leg_mix (L : ShareDims → ℕ)
    (hmul : ∀ d e, L (incDimsMul d e) = L d * L e) (hpow : ∀ d k, L (incDimsPow d k) = L d ^ k)
    (hone : L ⟨1, 1, 1, 1, 1, 1⟩ = 1) (M : ℕ)
    (h1 : ∀ f : IncFactor, sr2ipWeak f → (L (f.dims1 M) : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * ipPrice1 f)) :
    ∀ fs : List IncFactor, (∀ f ∈ fs, sr2ipWeak f) →
      (L (incMixDims fs M) : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * incMixPrice fs)
  | [], _ => by simp [incMixDims, incMixPrice, hone]
  | f :: fs, hfs => by
    have ih := sr2ip_leg_mix L hmul hpow hone M h1 fs fun g hg => hfs g (List.mem_cons_of_mem _ hg)
    have hf := h1 f (hfs f List.mem_cons_self)
    have e1 : incMixDims (f :: fs) M = incDimsMul (incDimsPow (f.dims1 M) f.mult) (incMixDims fs M) :=
      rfl
    have e2 : incMixPrice (f :: fs) = f.price + incMixPrice fs := by
      simp [incMixPrice]
    rw [e1, e2, hmul, hpow, Nat.cast_mul, Nat.cast_pow, mul_add, Real.rpow_add (by norm_num),
      ipFactor_price]
    apply mul_le_mul _ ih (by positivity) (by positivity)
    calc ((L (f.dims1 M) : ℕ) : ℝ) ^ f.mult ≤ ((2 : ℝ) ^ ((M : ℝ) * ipPrice1 f)) ^ f.mult :=
          pow_le_pow_left₀ (by positivity) hf _
      _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1; ring

/-- Per-copy bounds for the three legs. -/
theorem sr2ip_factor_legs (f : IncFactor) (hf : sr2ipWeak f) (M : ℕ) :
    (ipXs (f.dims1 M) : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * ipPrice1 f) ∧
      (ipYs (f.dims1 M) : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * ipPrice1 f) ∧
      (ipZs (f.dims1 M) : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * ipPrice1 f) := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  cases f with
  | sparse a k =>
    obtain ⟨hd0, hdrm, hrl, hmw, hwl, hp⟩ := hf
    have hdr : a.d < a.r := lt_of_lt_of_le hdrm (min_le_left _ _)
    have hdm : a.d < a.m := lt_of_lt_of_le hdrm (min_le_right _ _)
    have hw1 : a.w ≤ 1 := hwl.trans (min_le_right _ _)
    have hlw : a.l + a.w ≤ a.price := (le_max_left _ _).trans hp
    have hl1 : a.l + 1 ≤ a.price := ((le_max_left _ _).trans (le_max_right _ _)).trans hp
    have hw1p : a.w + 1 ≤ a.price := ((le_max_right _ _).trans (le_max_right _ _)).trans hp
    have hlw' : (a.l : ℝ) + a.w ≤ a.price := by exact_mod_cast hlw
    have hl1' : (a.l : ℝ) + 1 ≤ a.price := by exact_mod_cast hl1
    have hw1' : (a.w : ℝ) + 1 ≤ a.price := by exact_mod_cast hw1p
    have hd' : (0 : ℝ) < a.d := by exact_mod_cast hd0
    have gBC := ipTwoM M
    have gAB := ipTwoFloor_le M (a.w - a.m) (by linarith)
    have gAC := ipTwoFloor_le M (a.l - a.r) (by linarith)
    have gACU := ipTwoFloor_le M (a.r - a.d) (by linarith)
    have gABU := ipTwoFloor_le M a.m (by linarith)
    have gCU := ipTwoFloor_le M a.d (by linarith)
    simp only [IncFactor.dims1, ShareDims.ofAxes, ipXs, ipYs, ipZs, ipPrice1, Nat.cast_mul]
    refine ⟨?_, ?_, ?_⟩
    · calc _ ≤ (2 : ℝ) ^ ((M : ℝ) * ((a.w - a.m : ℚ) : ℝ)) * 2 ^ ((M : ℝ) * ((a.l - a.r : ℚ) : ℝ)) *
            2 ^ ((M : ℝ) * ((a.r - a.d : ℚ) : ℝ)) * 2 ^ ((M : ℝ) * (a.m : ℝ)) := by gcongr
        _ ≤ _ := by
          simp only [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          nlinarith
    · calc _ ≤ (2 : ℝ) ^ ((M : ℝ) * ((1 : ℚ) : ℝ)) * 2 ^ ((M : ℝ) * ((a.w - a.m : ℚ) : ℝ)) *
            2 ^ ((M : ℝ) * (a.m : ℝ)) := by rw [← gBC]; gcongr
        _ ≤ _ := by
          simp only [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          nlinarith
    · calc _ ≤ (2 : ℝ) ^ ((M : ℝ) * ((1 : ℚ) : ℝ)) * 2 ^ ((M : ℝ) * ((a.l - a.r : ℚ) : ℝ)) *
            2 ^ ((M : ℝ) * ((a.r - a.d : ℚ) : ℝ)) * 2 ^ ((M : ℝ) * (a.d : ℝ)) := by rw [← gBC]; gcongr
        _ ≤ _ := by
          simp only [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          nlinarith
  | dense l w c k =>
    obtain ⟨hl, hw, hc⟩ := hf
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    have hw' : (0 : ℝ) < w := by exact_mod_cast hw
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    obtain ⟨p1, p2, p3⟩ := pair_le_matrixCurve (l : ℝ) w c hl' hw' hc'
    have gc := ipTwoFloor_le M c hc.le
    have gw := ipTwoFloor_le M w hw.le
    have gl := ipTwoFloor_le M l hl.le
    simp only [IncFactor.dims1, ipXs, ipYs, ipZs, ipPrice1, Nat.cast_mul, mul_one]
    refine ⟨?_, ?_, ?_⟩
    · calc _ ≤ (2 : ℝ) ^ ((M : ℝ) * (w : ℝ)) * 2 ^ ((M : ℝ) * (l : ℝ)) := by gcongr
        _ ≤ _ := by
          rw [← Real.rpow_add (by norm_num)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          nlinarith
    · calc _ ≤ (2 : ℝ) ^ ((M : ℝ) * (c : ℝ)) * 2 ^ ((M : ℝ) * (w : ℝ)) := by gcongr
        _ ≤ _ := by
          rw [← Real.rpow_add (by norm_num)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          nlinarith
    · calc _ ≤ (2 : ℝ) ^ ((M : ℝ) * (c : ℝ)) * 2 ^ ((M : ℝ) * (l : ℝ)) := by gcongr
        _ ≤ _ := by
          rw [← Real.rpow_add (by norm_num)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          nlinarith

/-- `ipMixDims_le` for weakly admissible factors. -/
theorem sr2ip_mixDims_le (fs : List IncFactor) (hfs : ∀ f ∈ fs, sr2ipWeak f) (M : ℕ) :
    (ipXs (incMixDims fs M) : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * incMixPrice fs) ∧
      (ipYs (incMixDims fs M) : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * incMixPrice fs) ∧
      (ipZs (incMixDims fs M) : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * incMixPrice fs) :=
  ⟨sr2ip_leg_mix ipXs (fun d e => by simp only [ipXs, incDimsMul]; ring)
      (fun d k => by simp only [ipXs, incDimsPow]; ring) rfl M
      (fun f hf => (sr2ip_factor_legs f hf M).1) fs hfs,
    sr2ip_leg_mix ipYs (fun d e => by simp only [ipYs, incDimsMul]; ring)
      (fun d k => by simp only [ipYs, incDimsPow]; ring) rfl M
      (fun f hf => (sr2ip_factor_legs f hf M).2.1) fs hfs,
    sr2ip_leg_mix ipZs (fun d e => by simp only [ipZs, incDimsMul]; ring)
      (fun d k => by simp only [ipZs, incDimsPow]; ring) rfl M
      (fun f hf => (sr2ip_factor_legs f hf M).2.2) fs hfs⟩

theorem sr2ip_price_nonneg : ∀ fs : List IncFactor, (∀ f ∈ fs, sr2ipWeak f) → 0 ≤ incMixPrice fs
  | [], _ => by simp [incMixPrice]
  | f :: fs, h => by
    have ih := sr2ip_price_nonneg fs fun g hg => h g (List.mem_cons_of_mem _ hg)
    have hf : 0 ≤ f.price := by
      have hok := h f List.mem_cons_self
      cases f with
      | sparse a k => exact mul_nonneg (Nat.cast_nonneg _) (ipPrice_pos a hok).le
      | dense l w c k =>
        obtain ⟨hl, hw, hc⟩ := hok
        exact mul_nonneg (Nat.cast_nonneg _) (matrixCurve_pos _ _ _ (by exact_mod_cast hl)
          (by exact_mod_cast hw) (by exact_mod_cast hc)).le
    have e : incMixPrice (f :: fs) = f.price + incMixPrice fs := by simp [incMixPrice]
    rw [e]; linarith

/-! ## IP1-S from the rank bound (copy of `ipSparse_rank`) -/

/-- **IP1-S.** A fixed power of the sparse factor `(a, k)` at block size `M`, for any `U`-table
`Φ` on its `k` copies, has rank at most `2^{n M (k·price + ε)}`. -/
theorem sr2ip_sparse_rank
    (a : IncAxes) (hok : Sr2PriceOK a) (k M : ℕ)
    (Φ : (incDimsPow (ShareDims.ofAxes a M) k).LegU → ℚ) (ε : ℝ) (hε : 0 < ε) :
    ∃ n r : ℕ, 0 < n ∧
      FiniteTensorRankLE (finiteTensorPower (shareTensor (incDimsPow (ShareDims.ofAxes a M) k) Φ) n) r ∧
      (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (M : ℝ) * ((k : ℝ) * a.price + ε)) := by
  have ha : a.Valid := hok.1
  have hp := ipPrice_pos a ha
  have hexp0 : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ) * (M : ℝ) * ((k : ℝ) * a.price + ε) := fun n => by
    positivity
  -- zero table
  by_cases hΦ : ∀ u, Φ u = 0
  · refine ⟨1, 0, one_pos, ipRank_zero _ fun x y z => ?_, by
      simpa using Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _⟩
    unfold finiteTensorPower shareTensor
    simp [hΦ]
  push Not at hΦ
  obtain ⟨u, hu⟩ := hΦ
  -- trivial block
  by_cases hkM : k = 0 ∨ M = 0
  · have hBC : (incDimsPow (ShareDims.ofAxes a M) k).BC = 1 := by
      rcases hkM with hk | hM <;> simp [incDimsPow, ShareDims.ofAxes, *]
    have hcard : ∀ g : ℕ, ∀ x : ℚ, g = (2 ^ ⌊(M : ℚ) * x⌋₊) ^ k → g = 1 := by
      intro g x hg
      rcases hkM with hk | hM <;> simp [*]
    have hAB : (incDimsPow (ShareDims.ofAxes a M) k).AB = 1 := hcard _ _ rfl
    have hAC : (incDimsPow (ShareDims.ofAxes a M) k).AC = 1 := hcard _ _ rfl
    have hACU : (incDimsPow (ShareDims.ofAxes a M) k).ACU = 1 := hcard _ _ rfl
    have hABU : (incDimsPow (ShareDims.ofAxes a M) k).ABU = 1 := hcard _ _ rfl
    have hCU : (incDimsPow (ShareDims.ofAxes a M) k).CU = 1 := hcard _ _ rfl
    refine ⟨1, 1, one_pos, ipRank_unit _ ?_ ?_, ?_⟩
    · simp [ShareDims.LegA, hAB, hAC, hACU, hABU]
    · simp [ShareDims.LegB, hBC, hAB, hABU]
    · push_cast
      exact Real.one_le_rpow (by norm_num) (by positivity)
  push Not at hkM
  obtain ⟨hk, hM⟩ := hkM
  -- choose `j` with `j M ε ≥ 1`
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
  have hj1 : 1 ≤ j := by
    have : (0 : ℝ) < j := (by positivity : (0 : ℝ) < 1 / ε).trans hj
    exact_mod_cast this
  have hjε : 1 ≤ (j : ℝ) * M * ε := by
    have h1 : 1 ≤ (j : ℝ) * ε := by
      have := (div_lt_iff₀ hε).1 hj
      linarith
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hM
    nlinarith
  set N := k * M * j with hN
  obtain ⟨hd0, hdrm, hrl, hmw, -⟩ := id ha
  have hdr : a.d < a.r := lt_of_lt_of_le hdrm (min_le_left _ _)
  have hdm : a.d < a.m := lt_of_lt_of_le hdrm (min_le_right _ _)
  have e : IpEmb (incDimsPow (ShareDims.ofAxes a M) k) (ShareDims.ofAxes a N) j :=
    ipEmbOfLe _ (ShareDims.ofAxes a N) j
    (by simp only [incDimsPow, ShareDims.ofAxes, hN]; rw [← pow_mul, ← pow_mul]; ring_nf; rfl)
    (ipFloor_pow_le M k j _ (by linarith)) (ipFloor_pow_le M k j _ (by linarith))
    (ipFloor_pow_le M k j _ (by linarith)) (ipFloor_pow_le M k j _ (by linarith))
    (ipFloor_pow_le M k j _ (by linarith))
  -- the extended table is nonzero
  have hφ' : ∃ u', e.phi Φ u' ≠ 0 := by
    refine ⟨(e.acu fun _ => u.1, e.abu fun _ => u.2.1, e.cu fun _ => u.2.2), ?_⟩
    rw [IpEmb.phi_apply]
    exact Finset.prod_ne_zero_iff.2 fun _ _ => hu
  have hasy := hok.2 N (e.phi Φ) hφ'
  set R : ℝ := (2 : ℝ) ^ ((j : ℝ) * M * ((k : ℝ) * a.price + ε)) with hR
  have hR0 : 0 < R := by positivity
  have hlt : ((⌈(2 : ℝ) ^ ((N : ℝ) * a.price)⌉₊ : ℕ) : ℝ) < R := by
    set x := (2 : ℝ) ^ ((N : ℝ) * a.price) with hx
    have hx1 : 1 ≤ x := Real.one_le_rpow (by norm_num) (by positivity)
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) * M * ε) := by
      calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hjε
    have hRx : R = x * (2 : ℝ) ^ ((j : ℝ) * M * ε) := by
      rw [hR, hx, ← Real.rpow_add (by norm_num)]
      congr 1
      rw [hN]; push_cast; ring
    calc ((⌈x⌉₊ : ℕ) : ℝ) < x + 1 := Nat.ceil_lt_add_one (by positivity)
      _ ≤ x * 2 := by linarith
      _ ≤ R := by rw [hRx]; gcongr
  obtain ⟨m, r, hm, hr, hrR⟩ :=
    (finiteTensorAsymptoticRank_lt_iff _ R hR0).1 (hasy.trans_lt hlt)
  refine ⟨m * j, r, Nat.mul_pos hm hj1, ipRank_of_emb e Φ hr, hrR.le.trans (le_of_eq ?_)⟩
  rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  push_cast
  ring

/-! ## IP2-M for `sr2FactorOK` (copy of `ipFactor_rank`, `ipMixT_rank`, `ipMix_rank_of`) -/

/-- One factor (sparse: IP1-S; dense: IP1-D). -/
theorem sr2ip_factor_rank
    (f : IncFactor) (hf : sr2FactorOK f) (M : ℕ) (φ : (incDimsPow (f.dims1 M) f.mult).LegU → ℚ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n r : ℕ, 0 < n ∧
      FiniteTensorRankLE (finiteTensorPower (shareTensor (incDimsPow (f.dims1 M) f.mult) φ) n) r ∧
      (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (M : ℝ) * (f.price + ε)) := by
  cases f with
  | sparse a k => exact sr2ip_sparse_rank a hf k M φ ε hε
  | dense l w c k => exact ipDense_rank_done l w c hf.1 hf.2.1 hf.2.2 k M φ ε hε

/-- **IP2-M (typed).** -/
theorem sr2ip_mixT_rank (M : ℕ) :
    ∀ fs : List IncFactor, (∀ f ∈ fs, sr2FactorOK f) → ∀ φ : (incMixDims fs M).LegU → ℚ, IpSplitT M fs φ →
      ∀ ε : ℝ, 0 < ε → ∃ n r : ℕ, 0 < n ∧
        FiniteTensorRankLE (finiteTensorPower (shareTensor (incMixDims fs M) φ) n) r ∧
        (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (M : ℝ) * (incMixPrice fs + ε))
  | [], _, φ, _, ε, hε => by
    refine ⟨1, 1, one_pos, ipRank_unit _ ?_ ?_, ?_⟩
    · simp only [incMixDims, List.foldr, ShareDims.LegA]
      exact Fintype.card_eq_one_iff.2 ⟨fun _ => (0, 0, 0, 0), fun y => funext fun i =>
        Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _)
          (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))⟩
    · simp only [incMixDims, List.foldr, ShareDims.LegB]
      exact Fintype.card_eq_one_iff.2 ⟨fun _ => (0, 0, 0), fun y => funext fun i =>
        Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
    · push_cast
      exact Real.one_le_rpow (by norm_num) (by simp [incMixPrice]; positivity)
  | f :: fs, hfs, φ, ⟨φ₁, φ₂, hs, hφ⟩, ε, hε => by
    obtain ⟨n₁, r₁, hn₁, hr₁, hb₁⟩ :=
      sr2ip_factor_rank f (hfs f List.mem_cons_self) M φ₁ (ε / 2) (by positivity)
    obtain ⟨n₂, r₂, hn₂, hr₂, hb₂⟩ := sr2ip_mixT_rank M fs
      (fun g hg => hfs g (List.mem_cons_of_mem _ hg)) φ₂ hs (ε / 2) (by positivity)
    have h1 := ipRank_pow_mul _ hr₁ n₂
    have h2 := ipRank_pow_mul _ hr₂ n₁
    rw [mul_comm n₁ n₂] at h2
    refine ⟨n₂ * n₁, r₁ ^ n₂ * r₂ ^ n₁, Nat.mul_pos hn₂ hn₁,
      ipRank_mul (d := incDimsPow (f.dims1 M) f.mult) (e := incMixDims fs M) φ φ₁ φ₂ hφ h1 h2, ?_⟩
    have e2 : incMixPrice (f :: fs) = f.price + incMixPrice fs := by simp [incMixPrice]
    rw [e2]
    push_cast
    calc (r₁ : ℝ) ^ n₂ * (r₂ : ℝ) ^ n₁ ≤
          ((2 : ℝ) ^ ((n₁ : ℝ) * M * (f.price + ε / 2))) ^ n₂ *
            ((2 : ℝ) ^ ((n₂ : ℝ) * M * (incMixPrice fs + ε / 2))) ^ n₁ := by gcongr
      _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1
          ring

/-- **IP2-M** for `sr2FactorOK` blocks. -/
theorem sr2ip_mix_rank (fs : List IncFactor) (hfs : ∀ f ∈ fs, sr2FactorOK f) (M : ℕ) (Φ : List ℤ)
    (hΦ : ipAdm (incMixUs fs M) (incMixDims fs M) Φ) (ε : ℝ) (hε : 0 < ε) :
    ∃ n r : ℕ, 0 < n ∧
      FiniteTensorRankLE
        (finiteTensorPower (shareTensor (incMixDims fs M) (ipPhiQ (incMixDims fs M) Φ)) n) r ∧
      (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (M : ℝ) * (incMixPrice fs + ε)) := by
  obtain ⟨-, -, ⟨e1, e2, e3, φs, hφs⟩⟩ := hΦ
  apply sr2ip_mixT_rank M fs hfs _ _ ε hε
  have heq : ipPhiQ (incMixDims fs M) Φ = fun u => ∏ j ∈ range (incMixUs fs M).length,
      ((φs j (incSplitDigit ((incMixUs fs M).map (·.1)) u.1 j)
        (incSplitDigit ((incMixUs fs M).map (·.2.1)) u.2.1 j)
        (incSplitDigit ((incMixUs fs M).map (·.2.2)) u.2.2 j) : ℤ) : ℚ) := by
    funext u
    unfold ipPhiQ
    rw [hφs _ u.1.isLt _ u.2.1.isLt _ u.2.2.isLt, Int.cast_prod]
  rw [heq]
  have hl : (incMixUs fs M).length = fs.length := by simp [incMixUs]
  rw [hl]
  exact ipSplit_typed M fs fun j a b c => (φs j a b c : ℚ)

/-! ## IP-P for `sr2FactorOK` menus (copy of `ModIpP`) -/

/-- The size of an entry built from the menu entry `(fs, M)`. -/
theorem sr2ip_size_le (fs : List IncFactor) (hfs : ∀ f ∈ fs, sr2ipWeak f) (M : ℕ) (Φ : List ℤ) (n r : ℕ)
    (ε : ℝ) (hε : 0 < ε) (hr : (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (M : ℝ) * (incMixPrice fs + ε)))
    (F : PpFormula) (hF : F.U.R ≤ max r 1) :
    ((⟨incMixDims fs M, Φ, n, F⟩ : IpEnt).size : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * (M : ℝ) * (incMixPrice fs + ε)) := by
  set B := (2 : ℝ) ^ ((n : ℝ) * (M : ℝ) * (incMixPrice fs + ε)) with hB
  obtain ⟨hX, hY, hZ⟩ := sr2ip_mixDims_le fs hfs M
  have hleg : ∀ x : ℕ, (x : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * incMixPrice fs) → ((x ^ n : ℕ) : ℝ) ≤ B := by
    intro x hx
    calc ((x ^ n : ℕ) : ℝ) = (x : ℝ) ^ n := by push_cast; rfl
      _ ≤ ((2 : ℝ) ^ ((M : ℝ) * incMixPrice fs)) ^ n := pow_le_pow_left₀ (by positivity) hx n
      _ = (2 : ℝ) ^ ((n : ℝ) * (M : ℝ) * incMixPrice fs) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ ≤ B := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have : (0 : ℝ) ≤ (n : ℝ) * M * ε := by positivity
          nlinarith
  have h1 : (1 : ℝ) ≤ B := by
    have hx1 : 1 ≤ ipXs (incMixDims fs M) ^ n := Nat.one_le_pow _ _ (ippXs_pos fs M)
    have := hleg _ hX
    calc (1 : ℝ) ≤ ((ipXs (incMixDims fs M) ^ n : ℕ) : ℝ) := by exact_mod_cast hx1
      _ ≤ B := this
  have hR : (F.U.R : ℝ) ≤ B := by
    have : (F.U.R : ℝ) ≤ max (r : ℝ) 1 := by exact_mod_cast hF
    exact this.trans (max_le hr h1)
  unfold IpEnt.size
  simp only
  push_cast
  exact max_le hR (max_le (by exact_mod_cast hleg _ hX) (max_le (by exact_mod_cast hleg _ hY)
    (by exact_mod_cast hleg _ hZ)))

/-- One good entry for each admissible pair of the menu. -/
theorem sr2ip_entry
    (S : List (List IncFactor × ℕ)) (hS : ∀ s ∈ S, ∀ f ∈ s.1, sr2FactorOK f) (ε : ℝ) (hε : 0 < ε)
    (s0 : List IncFactor × ℕ) (hs0 : s0 ∈ S) (Φ : List ℤ)
    (hΦ : ipAdm (incMixUs s0.1 s0.2) (incMixDims s0.1 s0.2) Φ) :
    ∃ e : IpEnt, IppGood S ε e ∧ e.d = incMixDims s0.1 s0.2 ∧ e.Φ = Φ := by
  set d0 := incMixDims s0.1 s0.2 with hd0
  set A := S.toFinset.filter fun s => incMixDims s.1 s.2 = d0 ∧ ipAdm (incMixUs s.1 s.2) d0 Φ
  have hA : A.Nonempty := ⟨s0, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hs0, rfl, hΦ⟩⟩
  obtain ⟨s1, hs1, hmin⟩ := Finset.exists_min_image A
    (fun s : List IncFactor × ℕ => (s.2 : ℝ) * (incMixPrice s.1 + ε)) hA
  obtain ⟨hs1S, hd1, hΦ1⟩ := Finset.mem_filter.1 hs1
  have hs1S' := List.mem_toFinset.1 hs1S
  rw [← hd1] at hΦ1
  obtain ⟨n, r, hn, hrank, hr⟩ := sr2ip_mix_rank s1.1 (hS s1 hs1S') s1.2 Φ hΦ1 ε hε
  obtain ⟨F, hok, hF⟩ := ipEnt_of_rank_done _ Φ n r hn hrank
  have hsz := sr2ip_size_le s1.1 (fun f hf => sr2ip_weak_of_sr2 (hS s1 hs1S' f hf)) s1.2 Φ n r ε hε hr F hF
  refine ⟨⟨incMixDims s1.1 s1.2, Φ, n, F⟩, ⟨hok, ?_⟩, hd1, rfl⟩
  intro s hs hds hadm
  have hsA : s ∈ A := Finset.mem_filter.2 ⟨List.mem_toFinset.2 hs, hds.trans hd1, by
    have h : ipAdm (incMixUs s.1 s.2) (incMixDims s1.1 s1.2) Φ := hadm
    rwa [hd1] at h⟩
  have hm := hmin s hsA
  refine hsz.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  simp only at hm ⊢
  push_cast
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (n : ℝ) * s1.2 * (incMixPrice s1.1 + ε) = n * (s1.2 * (incMixPrice s1.1 + ε)) := by ring
    _ ≤ n * (s.2 * (incMixPrice s.1 + ε)) := mul_le_mul_of_nonneg_left hm hn0
    _ = n * s.2 * (incMixPrice s.1 + ε) := by ring

/-- **IP-P for `sr2FactorOK` menus** (`ipPlan_exists_done` without the Zhou placement). -/
theorem sr2ip_plan_exists (S : List (List IncFactor × ℕ))
    (hS : ∀ s ∈ S, ∀ f ∈ s.1, sr2FactorOK f) (ε : ℝ) (hε : 0 < ε) :
    ∃ pl : IpPlan, pl.Valid ∧ (∀ s ∈ S, IpCovers pl s ε) ∧ pl.conv.Fine ε := by
  obtain ⟨ents, hcov, hgood⟩ := ipp_list S ε (ipp_admFinite S).toFinset.toList (by
    intro p hp
    obtain ⟨s, hs, hd, hadm⟩ := (Set.Finite.mem_toFinset _).1 (Finset.mem_toList.1 hp)
    obtain ⟨e, he, hed, heΦ⟩ := sr2ip_entry S hS ε hε s hs p.2 (hd ▸ hadm)
    exact ⟨e, he, hed.trans hd.symm, heΦ⟩)
  obtain ⟨c, hc⟩ := ppConv_fine_exists ε hε
  refine ⟨⟨ents, c⟩, fun e he => (hgood e he).1, fun s hs => ⟨?_, ?_⟩, hc⟩
  · intro Φ hΦ
    exact hcov (incMixDims s.1 s.2, Φ) (Finset.mem_toList.2 ((Set.Finite.mem_toFinset _).2
      ⟨s, hs, rfl, hΦ⟩))
  · intro e he hd hadm
    exact (hgood e he).2 s hs hd.symm hadm

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

@[expose] public section


/-!
# `sr2sk_incProdOK`: the incidence-product native for rank-certified menus (`ModSr2IncProd`)

`sr2sk_incProdOK_done : type_of% @sr2sk_incProdOK`, i.e. `IncProdRate S` for every finite menu
`S` whose factors satisfy `sr2FactorOK` (sparse axes with the asymptotic-rank bound
`Sr2PriceOK`, or positive dense shapes). The proof is `modIncProd_rate_of_parts` with
* IP-P `sr2ip_plan_exists` (ModSr2IncProdP; the rank bound replaces `PriceTestOK` + Zhou);
* IP-N `ipNative_exists_done` (unchanged: the native does not depend on the admissibility);
* IP-T `sr2ip_time_rate` (here; a copy of `ipTime_rate_done` that only needs `sr2ipWeak`).

The
consumer (W25) picks the per-entry ε from `srLocalSlack` (C28), not from the bill margin.

Also: `sr2ip_incProdRate_of_mixed` for menus mixing `IncFactor.OK` and `sr2FactorOK` factors
(via `Sr2SixConeOK`), and the type-grouping menu `sr2itMenu` of `sr2FactorOK` templates
(`sr2ip_itMenu_incProdRate`), which W25 uses with `sr2it_exponent_le`.
-/

namespace APSPResearch.Modular.SharedRows

open Classical

/-! ## IP-T (copy of `ipt_log_le`, `ipTime_rate_done`) -/

theorem sr2ip_log_le (s : List IncFactor × ℕ) (hfs : ∀ f ∈ s.1, sr2ipWeak f) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t L Bd : ℕ, Bd ≤ 2 ^ (s.2 * t * κ) →
      ((Nat.log 2 (incSize (incMixDims s.1 s.2) t L + Bd + 2) + 1 : ℕ) : ℝ) ^ 3 ≤
        C * (2 : ℝ) ^ (((s.2 * t : ℕ) : ℝ) * ε) * ((L : ℝ) + 1) ^ ε := by
  set d := incMixDims s.1 s.2
  set p := incMixPrice s.1
  obtain ⟨A, hA⟩ := exists_nat_ge (max (max p κ) 1)
  have hA1 : (1 : ℝ) ≤ A := (le_max_right _ _).trans hA
  have hAp : p ≤ A := (le_max_left _ _).trans ((le_max_left _ _).trans hA)
  have hAκ : (κ : ℝ) ≤ A := (le_max_right _ _).trans ((le_max_left _ _).trans hA)
  have hA0 : (0 : ℝ) < A := by linarith
  set cU : ℕ := d.ACU * d.ABU * d.CU
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c2 : ℝ := Real.log (cU + 7) / Real.log 2 + 1 / Real.log 2 + 1
  have hcU7 : (0 : ℝ) < (cU : ℝ) + 7 := by positivity
  have hc2a : 0 ≤ Real.log (cU + 7) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by linarith [(cU.cast_nonneg : (0 : ℝ) ≤ cU)])) hl2.le
  have hc2 : 1 ≤ c2 := by
    have : 0 ≤ 1 / Real.log 2 := by positivity
    simp only [c2]; linarith
  obtain ⟨C₀, hC₀, hpoly⟩ := ipt_poly (ε := ε / A) (by positivity)
  refine ⟨c2 ^ 3 * C₀, by positivity, ?_⟩
  intro t L Bd hBd
  set Y : ℝ := ((s.2 * t : ℕ) : ℝ)
  have hY : 0 ≤ Y := Nat.cast_nonneg _
  set E : ℝ := (2 : ℝ) ^ (Y * A)
  have hE1 : 1 ≤ E := Real.one_le_rpow (by norm_num) (by positivity)
  have hL0 : (0 : ℝ) ≤ L := L.cast_nonneg
  obtain ⟨hX, hYs, hZ⟩ := sr2ip_mixDims_le s.1 hfs s.2
  have hleg : ∀ x : ℕ, (x : ℝ) ≤ (2 : ℝ) ^ ((s.2 : ℝ) * p) → ((x ^ t : ℕ) : ℝ) ≤ E := by
    intro x hx
    calc ((x ^ t : ℕ) : ℝ) = (x : ℝ) ^ t := by push_cast; rfl
      _ ≤ ((2 : ℝ) ^ ((s.2 : ℝ) * p)) ^ t := pow_le_pow_left₀ (by positivity) hx t
      _ = (2 : ℝ) ^ (Y * p) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1
          simp only [Y]; push_cast; ring
      _ ≤ E := Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hAp hY)
  have hBdE : (Bd : ℝ) ≤ E := by
    have h1 : (Bd : ℝ) ≤ ((2 ^ (s.2 * t * κ) : ℕ) : ℝ) := by exact_mod_cast hBd
    refine h1.trans ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    simp only [Y]; push_cast
    have : (0 : ℝ) ≤ (s.2 : ℝ) * t := by positivity
    nlinarith
  -- the size bound
  have hsize : ((incSize d t L + Bd + 2 : ℕ) : ℝ) ≤ ((cU : ℝ) + 7) * E * ((L : ℝ) + 1) := by
    have e1 : d.AB ^ t * d.AC ^ t * d.ACU ^ t * d.ABU ^ t = ipXs d ^ t := by
      simp only [ipXs, mul_pow]
    have e2 : d.BC ^ t * d.AB ^ t * d.ABU ^ t = ipYs d ^ t := by simp only [ipYs, mul_pow]
    have e3 : d.BC ^ t * d.AC ^ t * d.ACU ^ t * d.CU ^ t = ipZs d ^ t := by
      simp only [ipZs, mul_pow]
    have hX' := hleg _ hX
    have hY' := hleg _ hYs
    have hZ' := hleg _ hZ
    have h2L : ((2 * L - 1 : ℕ) : ℝ) ≤ 2 * L + 1 := by
      have : 2 * L - 1 ≤ 2 * L + 1 := by omega
      exact_mod_cast this
    unfold incSize
    rw [e1, e2, e3]
    push_cast
    have hcU0 : (0 : ℝ) ≤ cU := cU.cast_nonneg
    have hX0 : (0 : ℝ) ≤ ((ipXs d ^ t : ℕ) : ℝ) := Nat.cast_nonneg _
    have hY0 : (0 : ℝ) ≤ ((ipYs d ^ t : ℕ) : ℝ) := Nat.cast_nonneg _
    have hZ0 : (0 : ℝ) ≤ ((ipZs d ^ t : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at hX' hY' hZ' hX0 hY0 hZ0 h2L
    have hcUc : ((d.ACU : ℝ) * d.ABU * d.CU) = cU := by simp only [cU]; push_cast; ring
    rw [hcUc]
    nlinarith [mul_le_mul_of_nonneg_right hX' hL0, mul_le_mul_of_nonneg_right hY' hL0,
      mul_le_mul_of_nonneg_right hZ' (by linarith : (0 : ℝ) ≤ 2 * L + 1),
      mul_le_mul_of_nonneg_left h2L hZ0, mul_nonneg hcU0 hL0, mul_nonneg hcU0 (by linarith : (0:ℝ) ≤ E - 1),
      mul_nonneg (mul_nonneg hcU0 (by linarith : (0:ℝ) ≤ E - 1)) hL0, mul_nonneg (by linarith : (0:ℝ) ≤ E - 1) hL0]
  -- logarithm
  set S : ℕ := incSize d t L + Bd + 2
  have hS0 : (0 : ℝ) < (S : ℝ) := by positivity
  have hlogS : Real.log (S : ℝ) ≤ Real.log ((cU : ℝ) + 7) + Y * A * Real.log 2 +
      Real.log ((L : ℝ) + 1) := by
    calc Real.log (S : ℝ) ≤ Real.log (((cU : ℝ) + 7) * E * ((L : ℝ) + 1)) :=
          Real.log_le_log hS0 hsize
      _ = _ := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
            (by positivity), Real.log_rpow (by norm_num)]
  have hlg : (((Nat.log 2 S + 1 : ℕ)) : ℝ) ≤ c2 * (Y * A + Real.log ((L : ℝ) + 1) + 1) := by
    have hnl := Real.natLog_le_logb S 2
    rw [Real.logb, Nat.cast_ofNat] at hnl
    push_cast
    have hq : Real.log (S : ℝ) / Real.log 2 ≤ Real.log ((cU : ℝ) + 7) / Real.log 2 + Y * A +
        Real.log ((L : ℝ) + 1) / Real.log 2 := by
      rw [div_le_iff₀ hl2]
      have : (Real.log ((cU : ℝ) + 7) / Real.log 2 + Y * A + Real.log ((L : ℝ) + 1) / Real.log 2) *
          Real.log 2 = Real.log ((cU : ℝ) + 7) + Y * A * Real.log 2 + Real.log ((L : ℝ) + 1) := by
        field_simp
      rw [this]; exact hlogS
    have hy0 : 0 ≤ Real.log ((L : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hYA : 0 ≤ Y * A := by positivity
    have hinv : Real.log ((L : ℝ) + 1) / Real.log 2 ≤ (1 / Real.log 2) * Real.log ((L : ℝ) + 1) := by
      rw [div_eq_inv_mul, one_div]
    have hinv0 : 0 ≤ 1 / Real.log 2 := by positivity
    simp only [c2]
    nlinarith [mul_le_mul_of_nonneg_right (by simp only [c2] at hc2; linarith :
      1 / Real.log 2 ≤ Real.log (cU + 7) / Real.log 2 + 1 / Real.log 2 + 1) hy0,
      mul_le_mul_of_nonneg_right (le_of_eq (rfl : (1 : ℝ) = 1)) hYA,
      mul_nonneg hc2a hYA, mul_nonneg hc2a hy0, mul_nonneg hinv0 hYA]
  have hp := hpoly (Y * A) L (by positivity)
  have hlg0 : (0 : ℝ) ≤ ((Nat.log 2 S + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have e2 : (2 : ℝ) ^ (Y * A * (ε / A)) = (2 : ℝ) ^ (Y * ε) := by
    congr 1; field_simp
  have hLε : ((L : ℝ) + 1) ^ (ε / A) ≤ ((L : ℝ) + 1) ^ ε := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    rw [div_le_iff₀ hA0]; nlinarith
  rw [e2] at hp
  calc (((Nat.log 2 S + 1 : ℕ)) : ℝ) ^ 3 ≤ (c2 * (Y * A + Real.log ((L : ℝ) + 1) + 1)) ^ 3 :=
        pow_le_pow_left₀ hlg0 hlg 3
    _ = c2 ^ 3 * (Y * A + Real.log ((L : ℝ) + 1) + 1) ^ 3 := by ring
    _ ≤ c2 ^ 3 * (C₀ * (2 : ℝ) ^ (Y * ε) * ((L : ℝ) + 1) ^ ε) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine hp.trans ?_
        apply mul_le_mul_of_nonneg_left hLε (by positivity)
    _ = _ := by ring

/-- **IP-T** for weakly admissible blocks (copy of `ipTime_rate_done`). -/
theorem sr2ip_time_rate (pl : IpPlan) (K : ℕ) (s : List IncFactor × ℕ) (ε : ℝ) (κ : ℕ)
    (hε : 0 < ε) (hv : pl.Valid) (hfs : ∀ f ∈ s.1, sr2ipWeak f) (hcov : IpCovers pl s ε)
    (hfine : pl.conv.Fine ε) :
    ∃ C : ℝ, ∀ t L Bd : ℕ, Bd ≤ 2 ^ (s.2 * t * κ) →
      (ipTime pl K (ipParsOf s t L Bd) : ℝ) ≤
        C * (2 : ℝ) ^ (((s.2 * t : ℕ) : ℝ) * (incMixPrice s.1 + 2 * ε)) * ((L : ℝ) + 1) ^ (1 + 2 * ε) := by
  have hp := sr2ip_price_nonneg s.1 hfs
  obtain ⟨C₁, hC₁, hlog⟩ := sr2ip_log_le s hfs κ hε
  set Bb : ℝ := (pl.conv.b : ℝ) ^ (1 + ε)
  set Cs : ℝ := (iptCsum pl : ℝ)
  refine ⟨K * (C₁ * Cs * Bb + 1), ?_⟩
  intro t L Bd hBd
  obtain ⟨hd, hus, ht, hL, hlg⟩ := ipt_pars s t L Bd
  set Y : ℝ := ((s.2 * t : ℕ) : ℝ)
  have hY : 0 ≤ Y := Nat.cast_nonneg _
  set p := incMixPrice s.1
  have hcost := ipt_cost_le pl hv s ε (by linarith) hcov t
  have hT := ppToom_le pl.conv hε hfine L
  have hLg := hlog t L Bd hBd
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [(L.cast_nonneg : (0 : ℝ) ≤ L)]
  have hone : (1 : ℝ) ≤ (2 : ℝ) ^ (Y * (p + 2 * ε)) * ((L : ℝ) + 1) ^ (1 + 2 * ε) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
      (Real.one_le_rpow hL1 (by linarith))
  have hprod : ((ipLog (ipParsOf s t L Bd) : ℕ) : ℝ) ^ 3 *
      ((ipCost pl (incMixDims s.1 s.2) (incMixUs s.1 s.2) (ipTeff (incMixDims s.1 s.2) t) : ℝ) *
        (((2 * pl.conv.b - 1) ^ Nat.clog pl.conv.b L : ℕ) : ℝ)) ≤
      C₁ * Cs * Bb * ((2 : ℝ) ^ (Y * (p + 2 * ε)) * ((L : ℝ) + 1) ^ (1 + 2 * ε)) := by
    rw [hlg]
    have e1 : (2 : ℝ) ^ (Y * ε) * (2 : ℝ) ^ (Y * (p + ε)) = (2 : ℝ) ^ (Y * (p + 2 * ε)) := by
      rw [← Real.rpow_add (by norm_num)]; ring_nf
    have e2 : ((L : ℝ) + 1) ^ ε * ((L : ℝ) + 1) ^ (1 + ε) = ((L : ℝ) + 1) ^ (1 + 2 * ε) := by
      rw [← Real.rpow_add (by linarith)]; ring_nf
    calc _ ≤ (C₁ * (2 : ℝ) ^ (Y * ε) * ((L : ℝ) + 1) ^ ε) *
          ((Cs * (2 : ℝ) ^ (Y * (p + ε))) * (Bb * ((L : ℝ) + 1) ^ (1 + ε))) := by
          apply mul_le_mul hLg (mul_le_mul hcost hT (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = C₁ * Cs * Bb * (((2 : ℝ) ^ (Y * ε) * (2 : ℝ) ^ (Y * (p + ε))) *
          (((L : ℝ) + 1) ^ ε * ((L : ℝ) + 1) ^ (1 + ε))) := by ring
      _ = _ := by rw [e1, e2]
  unfold ipTime
  rw [hd, hus, ht, hL]
  push_cast
  have hK : (0 : ℝ) ≤ K := K.cast_nonneg
  have hcast : (((2 * pl.conv.b - 1) ^ Nat.clog pl.conv.b L : ℕ) : ℝ) =
      ((2 * pl.conv.b - 1 : ℕ) : ℝ) ^ Nat.clog pl.conv.b L := by rw [Nat.cast_pow]
  rw [hcast] at hprod
  calc _ ≤ (K : ℝ) * (C₁ * Cs * Bb * ((2 : ℝ) ^ (Y * (p + 2 * ε)) * ((L : ℝ) + 1) ^ (1 + 2 * ε)) +
          (2 : ℝ) ^ (Y * (p + 2 * ε)) * ((L : ℝ) + 1) ^ (1 + 2 * ε)) := by
        apply mul_le_mul_of_nonneg_left _ hK
        linarith
    _ = _ := by ring

/-! ## Composition -/

/-- **`sr2sk_incProdOK`.** -/
theorem sr2sk_incProdOK_done : stub_pi% @sr2sk_incProdOK.stmt := by
  unfold Sr2IncProdOK
  intro S hS ε hε
  obtain ⟨pl, hv, hcov, hfine⟩ := sr2ip_plan_exists S hS (ε / 2) (by positivity)
  obtain ⟨K, P, entry, need, hsol, hneed⟩ := ipNative_exists_done pl hv
  refine ⟨P, entry, ipTime pl K, need, hsol, hneed, fun s hs κ => ?_⟩
  obtain ⟨C, hC⟩ := sr2ip_time_rate pl K s (ε / 2) κ (by positivity) hv
    (fun f hf => sr2ip_weak_of_sr2 (hS s hs f hf)) (hcov s hs) hfine
  refine ⟨C, fun t L Bd hBd => ?_⟩
  have h := hC t L Bd hBd
  rw [show 2 * (ε / 2) = ε by ring] at h
  exact h

/-! ## Consumer forms -/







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
# Shared-rows 2.8532298: the six-family child dispatcher (`ModSr2ChildDispatch`, W26)

Proves `sr2sk_childListRate_of_families_done : type_of% @sr2sk_childListRate_of_families`.

**Program.** Procedure `0` is the dispatcher `sr2cdDisp`; behind it the six family programs are
linked in order with `Program.behind` (`sr2cdLink`). The dispatcher reads argument `1` (the family
`f`, which the caller has chosen by the first stop `≥ x`, `sr2sk_famCover`) and forwards all
sixteen arguments unchanged to the entry of family `f`, storing its result in local `0`. The
memory is not touched, so the callee's postcondition is the dispatcher's.

**Rates.** Time `steps_f + 42` (six tests and one call); constant `Σ C_f + 42`, polylog power
`max K_f`, `N₀ = max 1 (max N₀_f)`. The overhead is absorbed because the cost exponent
`H − x − d_f(x) + ε` is positive on the solver range (`sr2cd_costExp_nonneg`). Need: word
`max 16 (max word_f)`, cells `max cells_f`, depth `max depth_f + 1`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Filter

/-! ## 1. Program layout -/

/-- The sixteen forwarded arguments `v 0, …, v 15`. -/
def sr2cdArgs : List Expr := (List.range 16).map fun i => v i

theorem sr2cdArgs_safe {lim : Limits} {σ : State} : ∀ e ∈ sr2cdArgs, e.Safe lim σ := by
  intro e he
  simp only [sr2cdArgs, List.mem_map, List.mem_range] at he
  obtain ⟨i, _, rfl⟩ := he
  simp [Expr.Safe]

theorem sr2cdArgs_cost : (sr2cdArgs.map Expr.cost).sum = 16 := by
  rfl

theorem sr2cdArgs_val {vals : List ℤ} (hlen : vals.length = 16) (μ : ℕ → ℤ) :
    sr2cdArgs.map (·.val ⟨frame vals, μ⟩) = vals := by
  apply List.ext_getElem
  · simp [sr2cdArgs, hlen]
  · intro i h1 h2
    simp [sr2cdArgs, Expr.val, frame, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- Dispatch chain: test `v 1 = j`, call entry `e` on the sixteen arguments, else go on with
`j + 1`. -/
def sr2cdDisp : ℕ → List ℕ → Stmt
  | _, [] => .skip
  | j, e :: es => .ite (v 1 =' k j) (.call e sr2cdArgs 0) (sr2cdDisp (j + 1) es)

/-- `Q` followed by `Ps 0, …, Ps (n-1)`, each linked behind the previous ones. -/
def sr2cdLink (Q : Program) (Ps : ℕ → Program) : ℕ → Program
  | 0 => Q
  | n + 1 => Program.behind (sr2cdLink Q Ps n) (Ps n)

theorem sr2cdLink_length (Q : Program) (Ps : ℕ → Program) (n : ℕ) :
    (sr2cdLink Q Ps n).length = Q.length + ∑ j ∈ Finset.range n, (Ps j).length := by
  induction n with
  | zero => simp [sr2cdLink]
  | succ n ih =>
    simp only [sr2cdLink, Program.behind, List.length_append, List.length_map, ih,
      Finset.sum_range_succ]
    omega

theorem sr2cdLink_prefix (Q : Program) (Ps : ℕ → Program) {m n : ℕ} (h : m ≤ n) :
    sr2cdLink Q Ps m <+: sr2cdLink Q Ps n := by
  induction n with
  | zero => obtain rfl : m = 0 := by omega
            exact List.prefix_rfl
  | succ n ih =>
    rcases Nat.le_succ_iff.mp h with h' | rfl
    · exact (ih h').trans (by simp only [sr2cdLink, Program.behind]; exact List.prefix_append _ _)
    · exact List.prefix_rfl

theorem sr2cd_meets_prefix {lim : Limits} {A B : Program} (hAB : A <+: B) {p d T : ℕ}
    {vals : List ℤ} {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (h : Meets lim A p d vals μ T post) (R : Program) : Meets lim (B ++ R) p d vals μ T post := by
  obtain ⟨t, rfl⟩ := hAB
  rw [List.append_assoc]
  exact h.append _

theorem sr2cd_meets_behind {lim : Limits} {Q P : Program} {p d T : ℕ}
    {vals : List ℤ} {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (h : Meets lim (P ++ []) p d vals μ T post) :
    Meets lim (Program.behind Q P) (p + Q.length) d vals μ T post := by
  obtain ⟨body, hget, hE⟩ := h
  rw [List.append_nil] at hget hE
  exact ⟨body.shift Q.length, Program.getElem?_behind_right Q hget, hE.shift Q⟩

/-! ## 2. The dispatcher run -/

theorem sr2cd_disp_ends {lim : Limits} {P : Program} {d T : ℕ} {vals : List ℤ} {μ : ℕ → ℤ}
    {post : ℤ → (ℕ → ℤ) → Prop} (f : ℕ) (hlen : vals.length = 16)
    (h1 : vals.getD 1 0 = (f : ℤ)) (hd : d < lim.depth) :
    ∀ (es : List ℕ) (j : ℕ), j ≤ f → f < j + es.length → ((j + es.length : ℕ) : ℤ) ≤ lim.word →
      Meets lim P (es.getD (f - j) 0) (d + 1) vals μ T post →
      Ends lim P d (sr2cdDisp j es) ⟨frame vals, μ⟩ (T + 4 * es.length + 18)
        (fun σ => post (σ.loc 0) σ.mem)
  | [], j, _, hf, _, _ => by simp at hf; omega
  | e :: es, j, hj, hf, hw, hM => by
    have hfr : frame vals 1 = (f : ℤ) := by simpa [frame] using h1
    simp only [List.length_cons] at hf hw
    simp only [sr2cdDisp]
    refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) ?_ ?_
    · have hfj : f = j := by
        simp only [Cond.Holds, Expr.val, hfr] at hc
        exact_mod_cast hc
      subst hfj
      simp only [Nat.sub_self, List.getD_cons_zero] at hM
      refine Ends.callLast hM (fun r μ' h => by simpa using h)
        ⟨sr2cdArgs_safe, sr2cdArgs_val hlen μ⟩ hd ?_
      simp only [sr2cdArgs_cost, Cond.cost, Expr.cost, List.length_cons]
      omega
    · have hfj : f ≠ j := by
        intro hfj; apply hc
        simp only [Cond.Holds, Expr.val, hfr, hfj]
      have hget : (e :: es).getD (f - j) 0 = es.getD (f - (j + 1)) 0 := by
        obtain ⟨t, ht⟩ : ∃ t, f - j = t + 1 := ⟨f - j - 1, by omega⟩
        rw [ht, List.getD_cons_succ]
        congr 1
        omega
      rw [hget] at hM
      have := sr2cd_disp_ends f hlen h1 hd es (j + 1) (by omega) (by omega)
        (le_trans (by push_cast; omega) hw) hM
      exact this.mono (by simp only [Cond.cost, Expr.cost, List.length_cons]; omega) (fun _ h => h)
    · simp only [Cond.Safe, Expr.Safe]
      exact ⟨trivial, le_trans (by push_cast; omega) hw⟩
    · simp only [Cond.cost, Expr.cost]
      omega

/-! ## 3. The linked program and its need -/

/-- Family index of a natural number (`n mod 6`). -/
def sr2cdFi (n : ℕ) : Fin 6 := ⟨n % 6, Nat.mod_lt _ (by norm_num)⟩

theorem sr2cdFi_val (f : Fin 6) : sr2cdFi f.val = f :=
  Fin.ext (Nat.mod_eq_of_lt f.isLt)

/-- Entry of family `n` in the linked program: its own entry plus the dispatcher and the programs
of the families before it. -/
def sr2cdEnt (Pf : Fin 6 → Program) (ifam : Fin 6 → ℕ) (n : ℕ) : ℕ :=
  ifam (sr2cdFi n) + (1 + ∑ j ∈ Finset.range n, (Pf (sr2cdFi j)).length)

/-- The dispatcher body (procedure `0`). -/
def sr2cdBody (Pf : Fin 6 → Program) (ifam : Fin 6 → ℕ) : Stmt :=
  sr2cdDisp 0 ((List.range 6).map (sr2cdEnt Pf ifam))

/-- **The linked six-family program**: dispatcher, then families `0, …, 5`. -/
def sr2cdProg (Pf : Fin 6 → Program) (ifam : Fin 6 → ℕ) : Program :=
  sr2cdLink [sr2cdBody Pf ifam] (fun n => Pf (sr2cdFi n)) 6

/-- Need of the linked program: maximum of the family needs, one more call level, word `≥ 16`. -/
def sr2cdNeed (needf : Fin 6 → List ℕ → Need) (ps : List ℕ) : Need :=
  { word := max 16 (Finset.univ.sup fun f => (needf f ps).word)
    cells := Finset.univ.sup fun f => (needf f ps).cells
    depth := (Finset.univ.sup fun f => (needf f ps).depth) + 1 }

theorem sr2cdNeed_ok {needf : Fin 6 → List ℕ → Need} {ps : List ℕ} {lim : Limits} {fr dp : ℕ}
    (h : (sr2cdNeed needf ps).Ok lim fr dp) (f : Fin 6) :
    (needf f ps).Ok lim fr (dp + 1) := by
  refine h.mono ?_ ?_ ?_
  · exact le_max_of_le_right (Finset.le_sup (f := fun f => (needf f ps).word) (Finset.mem_univ f))
  · exact Nat.add_le_add_left
      (Finset.le_sup (f := fun f => (needf f ps).cells) (Finset.mem_univ f)) _
  · have := Finset.le_sup (f := fun f => (needf f ps).depth) (Finset.mem_univ f)
    simp only [sr2cdNeed]
    omega

theorem sr2cdNeed_poly {needf : Fin 6 → List ℕ → Need} (h : ∀ f, PolyNeedN (needf f)) :
    PolyNeedN (sr2cdNeed needf) := by
  choose s kk hb using h
  refine ⟨Finset.univ.sup s + 5, Finset.univ.sup kk, fun ps => ?_⟩
  set B := polyBound (Finset.univ.sup s) (Finset.univ.sup kk) ps with hB
  have hB32 : polyBound (Finset.univ.sup s + 5) (Finset.univ.sup kk) ps = 32 * B := by
    simp only [hB, polyBound, pow_add]; ring
  have hB1 : 1 ≤ B := Light.one_le_polyBound _ _ _
  have hle : ∀ f, polyBound (s f) (kk f) ps ≤ B := fun f =>
    Light.polyBound_mono (Finset.le_sup (Finset.mem_univ f)) (Finset.le_sup (Finset.mem_univ f)) ps
  have hw : (Finset.univ.sup fun f => (needf f ps).word) ≤ B :=
    Finset.sup_le fun f _ => le_trans (hb f ps).1 (hle f)
  have hc : (Finset.univ.sup fun f => (needf f ps).cells) ≤ B :=
    Finset.sup_le fun f _ => le_trans (hb f ps).2.1 (hle f)
  have hd : (Finset.univ.sup fun f => (needf f ps).depth) ≤ B :=
    Finset.sup_le fun f _ => le_trans (hb f ps).2.2 (hle f)
  rw [hB32]
  simp only [sr2cdNeed]
  refine ⟨max_le (by omega) (by omega), by omega, by omega⟩

/-! ## 4. Correctness -/

theorem sr2cd_entry_meets {Pf : Fin 6 → Program} {ifam : Fin 6 → ℕ} (f : Fin 6)
    {lim : Limits} {d T : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (h : Meets lim (Pf f ++ []) (ifam f) d vals μ T post) (R : Program) :
    Meets lim (sr2cdProg Pf ifam ++ R) (sr2cdEnt Pf ifam f.val) d vals μ T post := by
  have h' : Meets lim ((fun n => Pf (sr2cdFi n)) f.val ++ []) (ifam (sr2cdFi f.val)) d vals μ T
      post := by
    simpa only [sr2cdFi_val] using h
  have hb := sr2cd_meets_behind (Q := sr2cdLink [sr2cdBody Pf ifam] (fun n => Pf (sr2cdFi n)) f.val) h'
  rw [sr2cdLink_length] at hb
  have hpre := sr2cdLink_prefix [sr2cdBody Pf ifam] (fun n => Pf (sr2cdFi n))
    (Nat.succ_le_of_lt f.isLt)
  exact sr2cd_meets_prefix hpre (by simpa [sr2cdLink, sr2cdEnt] using hb) R

theorem sr2cd_body_get (Pf : Fin 6 → Program) (ifam : Fin 6 → ℕ) (R : Program) :
    (sr2cdProg Pf ifam ++ R)[0]? = some (sr2cdBody Pf ifam) := by
  simp [sr2cdProg, sr2cdLink, Program.behind]

theorem sr2cd_solves {N0f : Fin 6 → ℕ} {Pf : Fin 6 → Program} {ifam : Fin 6 → ℕ}
    {stf : Fin 6 → ℕ → Fin 6 → ℕ → ℕ → ℕ} {needf : Fin 6 → List ℕ → Need} {N0 : ℕ}
    (hN0 : ∀ f, N0f f ≤ N0)
    (h : ∀ f, SrChildSolves2 (fun g => g = f) (N0f f) (Pf f) (ifam f) (stf f) (needf f)) :
    SrChildSolves2 (fun _ => True) N0 (sr2cdProg Pf ifam) 0
      (fun N f e Iw => stf f N f e Iw + 42) (sr2cdNeed needf) := by
  intro R lim dp N f e numR numI numJ w inst eyMask T_TAB E_OFF E_I E_D L_OFF L_VAL EY_MASK
    SOLS_OUT SCRATCH μ csr _ hN hpre h1 h2 h3 h4 h5 h6 hmask hneed l1 l2 l3 l4 l5 l6 l7 l8 l9 hdisj
  have hneedf := sr2cdNeed_ok hneed f
  have hf := h f [] lim (dp + 1) N f e numR numI numJ w inst eyMask T_TAB E_OFF E_I E_D L_OFF
    L_VAL EY_MASK SOLS_OUT SCRATCH μ csr rfl (le_trans (hN0 f) hN) hpre h1 h2 h3 h4 h5 h6 hmask
    hneedf l1 l2 l3 l4 l5 l6 l7 l8 l9 hdisj
  unfold SrChildListCallSpec at hf ⊢
  have hent := sr2cd_entry_meets f hf R
  have hdep : dp < lim.depth := by
    have := hneed.depth; simp only [sr2cdNeed] at this; omega
  have hword : ((0 + ((List.range 6).map (sr2cdEnt Pf ifam)).length : ℕ) : ℤ) ≤ lim.word := by
    have hw := hneed.word
    have h6 : ((0 + ((List.range 6).map (sr2cdEnt Pf ifam)).length : ℕ) : ℤ) ≤
        ((sr2cdNeed needf [N, numR, numI, numJ, 2 ^ w]).word : ℤ) := by
      simp only [sr2cdNeed, List.length_map, List.length_range]
      exact_mod_cast le_trans (by norm_num) (le_max_left 16 _)
    exact le_trans h6 hw
  refine Meets.of_body (sr2cd_body_get Pf ifam R) ?_
  unfold sr2cdBody
  refine (sr2cd_disp_ends (T := stf f N f e (reducedSolCountMasked inst eyMask le_rfl)) f.val
    (by simp) (by simp) hdep ((List.range 6).map (sr2cdEnt Pf ifam)) 0 (Nat.zero_le _)
    (by simp only [List.length_map, List.length_range]; omega) hword
    (by simpa [List.getD_eq_getElem?_getD] using hent)).mono
    (by simp only [List.length_map, List.length_range]; omega) (fun _ h => h)

/-! ## 5. Rates -/

/-- The interpolated saving stays below `1/3` on the anchor interval. -/
theorem sr2cd_saving_le (f : Fin 6) {x : ℚ} (hx : srInFamInterval2 f x) :
    srFamSaving2 f x ≤ 1 / 3 := by
  have hlt := srFamAnchor2_lt f
  have hR := le_trans hx.2 (srFamCharged2_sub_anchor f).2
  have hd := srFamAnchorD2_bounds f
  have hden : 0 < srFamAnchorR2 f - srFamAnchorL2 f := sub_pos.mpr hlt
  have h1 : 0 ≤ srFamAnchorR2 f - x := sub_nonneg.mpr hR
  have h2 : 0 ≤ x - srFamAnchorL2 f := sub_nonneg.mpr hx.1
  unfold srFamSaving2
  rw [div_le_iff₀ hden]
  nlinarith [hd.2.1, hd.2.2.2]

/-- The child cost exponent `H − x − d_f(x)` is nonnegative on the solver range. -/
theorem sr2cd_costExp_nonneg (f : Fin 6) {x : ℚ} (hx : srInFamInterval2 f x) :
    0 ≤ srH2 - x - srFamSaving2 f x := by
  have hd := sr2cd_saving_le f hx
  have hxT : x ≤ srTail2 :=
    le_trans hx.2 (le_trans (srFamCharged2_sub_anchor f).2 (srFamAnchorR2_le_tail f))
  have hH := srH2_bounds
  unfold srTail2 at hxT
  linarith [hH.1]

/-- Absorbing the dispatcher overhead `42` into the child cost. -/
theorem sr2cd_cost_le {C' C ε a : ℝ} {K' K N : ℕ} (hε : 0 < ε) (hN : 1 ≤ N) {f : Fin 6} {x : ℚ}
    (hx : srInFamInterval2 f x) {Iw : ℕ} (ha : a ≤ srChildCost2 C' K' ε N f x Iw)
    (hC' : 0 ≤ C') (hC : C' + 42 ≤ C) (hK : K' ≤ K) :
    a + 42 ≤ srChildCost2 C K ε N f x Iw := by
  unfold srChildCost2 at ha ⊢
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 1 ≤ Real.log (N : ℝ) + 1 := by linarith [Real.log_nonneg hN1]
  have hA : 1 ≤ 1 + (Iw : ℝ) / (N : ℝ) ^ (((srH2 - x - srFamOrder2 f x : ℚ) : ℝ)) := by
    have : 0 ≤ (Iw : ℝ) / (N : ℝ) ^ (((srH2 - x - srFamOrder2 f x : ℚ) : ℝ)) :=
      div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith
  have hexp : 0 ≤ (((srH2 - x - srFamSaving2 f x : ℚ) : ℝ)) + ε := by
    have := sr2cd_costExp_nonneg f hx
    have : (0 : ℝ) ≤ ((srH2 - x - srFamSaving2 f x : ℚ) : ℝ) := by exact_mod_cast this
    linarith
  have hB : 1 ≤ (N : ℝ) ^ ((((srH2 - x - srFamSaving2 f x : ℚ) : ℝ)) + ε) :=
    Real.one_le_rpow hN1 hexp
  generalize (N : ℝ) ^ ((((srH2 - x - srFamSaving2 f x : ℚ) : ℝ)) + ε) = B at hB ha ⊢
  generalize 1 + (Iw : ℝ) / (N : ℝ) ^ (((srH2 - x - srFamOrder2 f x : ℚ) : ℝ)) = A at hA ha ⊢
  generalize Real.log (N : ℝ) + 1 = L at hL ha ⊢
  have hLK : L ^ K' ≤ L ^ K := pow_le_pow_right₀ hL hK
  have hLK1 : 1 ≤ L ^ K := one_le_pow₀ hL
  have hP : 1 ≤ L ^ K * A * B := by
    have := mul_le_mul hLK1 hA zero_le_one (by linarith)
    have := mul_le_mul this hB zero_le_one (by nlinarith)
    simpa using this
  have hAB : 0 ≤ A * B := by nlinarith
  have h1 : C' * L ^ K' * A * B ≤ C' * L ^ K * A * B := by
    have := mul_le_mul_of_nonneg_left hLK hC'
    have := mul_le_mul_of_nonneg_right this hAB
    simpa [mul_assoc] using this
  have h2 : (C' + 42) * (L ^ K * A * B) ≤ C * (L ^ K * A * B) :=
    mul_le_mul_of_nonneg_right hC (by linarith)
  nlinarith

/-- **W26 dispatch.** Six per-family child list solvers give one program for all six families. -/
theorem sr2sk_childListRate_of_families_done : stub_pi% @sr2sk_childListRate_of_families.stmt := by
  intro hF ε hε
  choose N0f Pf ifam stf needf Cf Kf hN0f hCf hPolyf hSolf hRatef using fun f : Fin 6 => hF f ε hε
  have hCsum : ∀ f, Cf f ≤ ∑ g, Cf g := fun f =>
    Finset.single_le_sum (fun g _ => hCf g) (Finset.mem_univ f)
  refine ⟨max 1 (Finset.univ.sup N0f), sr2cdProg Pf ifam, 0,
    fun N f e Iw => stf f N f e Iw + 42, sr2cdNeed needf, ∑ f, Cf f + 42, Finset.univ.sup Kf,
    le_max_left _ _, ?_, sr2cdNeed_poly hPolyf,
    sr2cd_solves (fun f => le_max_of_le_right (Finset.le_sup (Finset.mem_univ f))) hSolf, ?_⟩
  · have := Finset.sum_nonneg (fun g (_ : g ∈ Finset.univ) => hCf g)
    linarith
  · intro N f e Iw _ hN hx
    have hNf : N0f f ≤ N :=
      le_trans (le_max_of_le_right (Finset.le_sup (f := N0f) (Finset.mem_univ f))) hN
    have h := hRatef f N f e Iw rfl hNf hx
    push_cast
    exact sr2cd_cost_le hε (le_trans (le_max_left _ _) hN) hx h (hCf f)
      (by linarith [hCsum f]) (Finset.le_sup (f := Kf) (Finset.mem_univ f))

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
# Shared-rows 2.8532298: node contract, family adapter and schedule trees (`ModSr2ChildDispatchFam`)

* **C1 node contract** `SrNodeRate2 S`. This is `SrNodeSolverRate` at exact sizes
  (`srExpSizeExact`), with only an upper bound on the order, and **uniform over a parameter
  family** `S : Sr2NodeSpec`. The parameters are rationals `xs = es.map (srExchRate N)` computed
  from integer crossing counts `es`, which are passed as extra trailing arguments. The state
  `S.st xs`, the order `S.w xs` and the saving `S.d xs` depend on them. The node arguments are
  `[N, numR, numI, numJ, Q, T_TAB, E_OFF, E_I, E_D, L_OFF, L_VAL, EY_MASK, SOLS_OUT, SCRATCH] ++ es`.
* **Family adapter.** `sr2fs_famRate_of_node f : SrNodeRate2 (sr2fsFamSpec f) →
  SrFamListRate2 f`. A one-call wrapper drops argument `1` (`f`) and passes `e` as the single
  parameter. `sr2fsFamSpec f` is the root child `(1 − x, 1 − ν, 1 + J, x, 0)` at order `w_f(x)`
  and saving `d_f(x)`, for `x ∈ [anchorL f, stop f]`.
* **C6 glue.** A finite schedule tree `Sr2SchedTree` has two kinds of node:
  - `direct S`: a direct-dictionary leaf with obligation `Sr2DirectOK S`;
  - `step S kids`: one product level, with obligation "the kids' rates give `S`'s rate", given
    `Sr2IncProdOK` and `Sr2SixConeOK`.

  `sr2fs_tree_rate` proves by induction that the root of an OK tree has a node rate.
-/

namespace APSPResearch.Modular.SharedRows

open Light Filter

/-! ## 1. C1: parameterized node contract -/

/-- `F = R + A + B` of a list state. -/
def sr2fsF (s : Sr2Lists) : ℚ := s.R + s.A + s.B

/-- A family of list states over a rational parameter vector. -/
structure Sr2NodeSpec where
  /-- Parameter range served (the parameters are `es.map (srExchRate N)`). -/
  dom : List ℚ → Prop
  /-- State `(R, A, B, X, G)` at the parameters. -/
  st : List ℚ → Sr2Lists
  /-- Nominal cyclic order exponent (upper bound on the given order). -/
  w : List ℚ → ℚ
  /-- Saving. -/
  d : List ℚ → ℚ

/-- Size hypotheses of a node call at state `s` and nominal order `wo` (exact sizes). -/
def Sr2NodePre (N : ℕ) (s : Sr2Lists) (wo : ℚ) (numR numI numJ w : ℕ)
    (inst : SrListInst numR numI numJ w) : Prop :=
  numR ≤ 4 * srExpSizeExact N s.R ∧
  numI ≤ 4 * srExpSizeExact N (s.A - s.X) ∧
  numJ ≤ 4 * srExpSizeExact N (s.B - s.G) ∧
  inst.capA ≤ 4 * srExpSizeExact N s.A ∧
  inst.capB ≤ 4 * srExpSizeExact N s.B ∧
  2 ^ w ≤ 16 * srExpSizeExact N wo

/-- Node cost `C (log N + 1)^K (1 + Iw / N^{F − w}) N^{F − d + ε}` (concise (1)). -/
noncomputable def sr2fsCost (C : ℝ) (K : ℕ) (ε : ℝ) (N : ℕ) (s : Sr2Lists) (wo d : ℚ) (Iw : ℕ) :
    ℝ :=
  C * (Real.log (N : ℝ) + 1) ^ K *
    (1 + (Iw : ℝ) / (N : ℝ) ^ (((sr2fsF s - wo : ℚ) : ℝ))) *
    (N : ℝ) ^ (((sr2fsF s - d : ℚ) : ℝ) + ε)

/-- Output postcondition of a list call (as in `SrChildListCallSpec`). -/
def sr2fsPost {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool) (SOLS_OUT SCRATCH : ℕ) (μ : ℕ → ℤ) :
    ℤ → (ℕ → ℤ) → Prop :=
  fun res μ' =>
    ∃ outList : List (SrSol numR numI numJ w),
      outList.Nodup ∧
      outList.toFinset = srListSolsMasked inst eyMask ∧
      res = (outList.length : ℤ) ∧
      Seg μ' SOLS_OUT (outList.flatMap srSolWords) ∧
      (∀ a < SCRATCH, (a < SOLS_OUT ∨ SOLS_OUT + 5 * outList.length ≤ a) → μ' a = μ a)

/-- **C1: node rate uniform over the parameter family `S`.** One program (for each `ε`) with
polynomial need (in `[N, numR, numI, numJ, 2^w]`), correct on every call whose parameters lie
in `S.dom`, within the node cost. -/
def SrNodeRate2 (S : Sr2NodeSpec) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (N0 : ℕ) (P : Program) (i : ℕ) (steps : ℕ → List ℕ → ℕ → ℕ)
      (need : List ℕ → Need) (C : ℝ) (K : ℕ),
      1 ≤ N0 ∧ 0 ≤ C ∧ PolyNeedN need ∧
      (∀ (R : Program) (lim : Limits) (dp : ℕ)
        (N : ℕ) (es : List ℕ) (numR numI numJ w : ℕ)
        (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool)
        (T_TAB E_OFF E_I E_D L_OFF L_VAL EY_MASK SOLS_OUT SCRATCH : ℕ) (μ : ℕ → ℤ)
        (csr : SrListCsr inst μ),
        N0 ≤ N → S.dom (es.map (srExchRate N)) →
        Sr2NodePre N (S.st (es.map (srExchRate N))) (S.w (es.map (srExchRate N)))
          numR numI numJ w inst →
        csr.T_TAB = T_TAB → csr.E_OFF = E_OFF → csr.E_I = E_I →
        csr.E_D = E_D → csr.L_OFF = L_OFF → csr.L_VAL = L_VAL →
        (∀ (i : Fin numI) (j : Fin numJ),
          μ (EY_MASK + i.val * numJ + j.val) = if eyMask i j then 1 else 0) →
        (need [N, numR, numI, numJ, 2 ^ w]).Ok lim SCRATCH dp →
        T_TAB + numI * numJ ≤ SCRATCH →
        E_OFF + numR + 1 ≤ SCRATCH →
        E_I + csr.eOff numR ≤ SCRATCH →
        E_D + csr.eOff numR ≤ SCRATCH →
        L_OFF + numR * numJ + 1 ≤ SCRATCH →
        L_VAL + csr.lOff (numR * numJ) ≤ SCRATCH →
        L_VAL + csr.lOff (numR * numJ) + 2 ^ (w + 1) ≤ lim.space →
        EY_MASK + numI * numJ ≤ SCRATCH →
        SOLS_OUT + 5 * (srListSolsMasked inst eyMask).card ≤ SCRATCH →
        (∀ a, (T_TAB ≤ a ∧ a < T_TAB + numI * numJ) ∨
              (E_OFF ≤ a ∧ a < E_OFF + numR + 1) ∨
              (E_I ≤ a ∧ a < E_I + csr.eOff numR) ∨
              (E_D ≤ a ∧ a < E_D + csr.eOff numR) ∨
              (L_OFF ≤ a ∧ a < L_OFF + numR * numJ + 1) ∨
              (L_VAL ≤ a ∧ a < L_VAL + csr.lOff (numR * numJ)) ∨
              (EY_MASK ≤ a ∧ a < EY_MASK + numI * numJ) →
          a < SOLS_OUT ∨ SOLS_OUT + 5 * (srListSolsMasked inst eyMask).card ≤ a) →
        Meets lim (P ++ R) i dp
          ([(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ),
            (T_TAB : ℤ), (E_OFF : ℤ), (E_I : ℤ), (E_D : ℤ), (L_OFF : ℤ), (L_VAL : ℤ),
            (EY_MASK : ℤ), (SOLS_OUT : ℤ), (SCRATCH : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
          (steps N es (reducedSolCountMasked inst eyMask le_rfl))
          (sr2fsPost inst eyMask SOLS_OUT SCRATCH μ)) ∧
      (∀ (N : ℕ) (es : List ℕ) (Iw : ℕ), N0 ≤ N → S.dom (es.map (srExchRate N)) →
        (steps N es Iw : ℝ) ≤
          sr2fsCost C K ε N (S.st (es.map (srExchRate N))) (S.w (es.map (srExchRate N)))
            (S.d (es.map (srExchRate N))) Iw)

/-! ## 2. The family root child and the adapter -/

/-- Root child of family `f`: state `(1 − x, 1 − ν, 1 + J, x, 0)`, order `w_f(x)`, saving
`d_f(x)`, for the single parameter `x ∈ [anchorL f, stop f]`. -/
def sr2fsFamSpec (f : Fin 6) : Sr2NodeSpec where
  dom := fun xs => ∃ x, xs = [x] ∧ srInFamInterval2 f x
  st := fun xs => ⟨1 - xs.headD 0, 1 - srNu2, 1 + srJ2, xs.headD 0, 0⟩
  w := fun xs => srFamOrder2 f (xs.headD 0)
  d := fun xs => srFamSaving2 f (xs.headD 0)

theorem sr2fs_famCost_eq (C : ℝ) (K : ℕ) (ε : ℝ) (N : ℕ) (f : Fin 6) (x : ℚ) (Iw : ℕ) :
    sr2fsCost C K ε N ⟨1 - x, 1 - srNu2, 1 + srJ2, x, 0⟩ (srFamOrder2 f x) (srFamSaving2 f x) Iw =
      srChildCost2 C K ε N f x Iw := by
  have hF : sr2fsF ⟨1 - x, 1 - srNu2, 1 + srJ2, x, 0⟩ = srH2 - x := by
    simp only [sr2fsF, srH2]; ring
  unfold sr2fsCost srChildCost2
  rw [hF]

/-- The wrapper's arguments: `N`, then arguments `3..15`, then `e` (argument `2`). -/
def sr2fsWrapArgs : List Expr :=
  [v 0, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14, v 15, v 2]

/-- Wrapper body: call the node solver (procedure `iNode + 1` behind the wrapper). -/
def sr2fsWrapBody (iNode : ℕ) : Stmt := .call (iNode + 1) sr2fsWrapArgs 0

/-- The family program: wrapper, then the node program. -/
def sr2fsWrapProg (P : Program) (iNode : ℕ) : Program :=
  Program.behind [sr2fsWrapBody iNode] P

theorem sr2fs_famRate_of_node (f : Fin 6) (h : SrNodeRate2 (sr2fsFamSpec f)) :
    SrFamListRate2 f := by
  intro ε hε
  obtain ⟨N0, P, i, steps, need, C, K, hN0, hC, hPoly, hSol, hRate⟩ := h ε hε
  refine ⟨N0, sr2fsWrapProg P i, 0, fun N _ e Iw => steps N [e] Iw + 42,
    sr2cdNeed (fun _ => need), C + 42, K, hN0, by linarith,
    sr2cdNeed_poly (fun _ => hPoly), ?_, ?_⟩
  · intro R lim dp N f' e numR numI numJ w inst eyMask T_TAB E_OFF E_I E_D L_OFF L_VAL EY_MASK
      SOLS_OUT SCRATCH μ csr hf' hN hpre h1 h2 h3 h4 h5 h6 hmask hneed l1 l2 l3 l4 l5 l6 l7 l8 l9
      hdisj
    subst hf'
    obtain ⟨hx, hR, hI, hJ, hA, hB, hw⟩ := hpre
    have hneedN := sr2cdNeed_ok hneed f'
    have hdom : (sr2fsFamSpec f').dom ([e].map (srExchRate N)) := ⟨_, rfl, hx⟩
    have hpre' : Sr2NodePre N ((sr2fsFamSpec f').st ([e].map (srExchRate N)))
        ((sr2fsFamSpec f').w ([e].map (srExchRate N))) numR numI numJ w inst := by
      refine ⟨hR, hI, ?_, hA, hB, hw⟩
      simpa [sr2fsFamSpec] using hJ
    have hM := hSol [] lim (dp + 1) N [e] numR numI numJ w inst eyMask T_TAB E_OFF E_I E_D L_OFF
      L_VAL EY_MASK SOLS_OUT SCRATCH μ csr hN hdom hpre' h1 h2 h3 h4 h5 h6 hmask hneedN
      l1 l2 l3 l4 l5 l6 l7 l8 l9 hdisj
    have hM' := sr2cd_meets_prefix List.prefix_rfl
      (sr2cd_meets_behind (Q := [sr2fsWrapBody i]) hM) R
    have hdep : dp < lim.depth := by
      have := hneed.depth; simp only [sr2cdNeed] at this; omega
    unfold SrChildListCallSpec
    refine Meets.of_body (body := sr2fsWrapBody i) (by simp [sr2fsWrapProg, Program.behind]) ?_
    refine Ends.callLast (by simpa [sr2fsWrapProg] using hM') (fun r μ' hr => by simpa [sr2fsPost] using hr)
      ⟨by simp [sr2fsWrapArgs, Expr.Safe], by simp [sr2fsWrapArgs, Expr.val, frame]⟩ hdep ?_
    simp [sr2fsWrapArgs, Expr.cost]; omega
  · intro N f' e Iw hf' hN hx
    subst hf'
    have h := hRate N [e] Iw hN ⟨_, rfl, hx⟩
    simp only [List.map_cons, List.map_nil, sr2fsFamSpec, List.headD_cons] at h
    rw [sr2fs_famCost_eq] at h
    push_cast
    exact sr2cd_cost_le hε (le_trans hN0 hN) hx h hC le_rfl le_rfl

/-! ## 3. C6 glue: schedule trees -/

/-- Direct-dictionary leaf obligation (C2). The saving is at most the second excess `G`
(probe cost `N^{F−G}`). The widths are nonnegative, with `X ≤ A` and `G ≤ min(A, B)`, and the
order satisfies `0 ≤ w ≤ 1`, which bounds the binary-search depth uniformly. -/
def Sr2DirectOK (S : Sr2NodeSpec) : Prop :=
  ∀ xs, S.dom xs →
    0 ≤ (S.st xs).R ∧ 0 ≤ (S.st xs).X ∧ (S.st xs).X ≤ (S.st xs).A ∧
      0 ≤ (S.st xs).G ∧ (S.st xs).G ≤ (S.st xs).A ∧ (S.st xs).G ≤ (S.st xs).B ∧
      0 ≤ S.w xs ∧ S.w xs ≤ 1 ∧ S.d xs ≤ (S.st xs).G

/-- A finite schedule: direct-dictionary leaves and one-product steps with finitely many child
node families (the correction calls, by segment/knot/branch). -/
inductive Sr2SchedTree : Type where
  | direct (S : Sr2NodeSpec)
  | step (S : Sr2NodeSpec) (n : ℕ) (kids : Fin n → Sr2SchedTree)

namespace Sr2SchedTree

/-- The node family at the root of the tree. -/
def spec : Sr2SchedTree → Sr2NodeSpec
  | direct S => S
  | step S _ _ => S

/-- Obligations of a tree: `Sr2DirectOK` at leaves, and at each step: **C3** "one product
level, given the children's node rates, the incidence-product native and the six-cone bridge,
gives the parent's node rate". -/
def OK : Sr2SchedTree → Prop
  | direct S => Sr2DirectOK S
  | step S n kids =>
      ((∀ i : Fin n, SrNodeRate2 (kids i).spec) → Sr2IncProdOK → Sr2SixConeOK →
        SrNodeRate2 S) ∧ ∀ i : Fin n, (kids i).OK

end Sr2SchedTree

/-- **C6 glue.** An OK schedule tree gives the node rate of its root. -/
theorem sr2fs_tree_rate (hD : ∀ S, Sr2DirectOK S → SrNodeRate2 S) (hI : Sr2IncProdOK)
    (hS : Sr2SixConeOK) : ∀ t : Sr2SchedTree, t.OK → SrNodeRate2 t.spec
  | .direct S, h => hD S h
  | .step _ _ kids, h => h.1 (fun i => sr2fs_tree_rate hD hI hS (kids i) (h.2 i)) hI hS

/-- An OK schedule tree for family `f` (C3-C7 for that family). -/
def Sr2FamTreeOK (f : Fin 6) : Prop :=
  ∃ t : Sr2SchedTree, t.spec = sr2fsFamSpec f ∧ t.OK

/-- **Turn families from parts**: the direct dictionary (C2) and an OK schedule tree for each
turn family give `sr2sk_turnFamilies`. -/
theorem sr2sk_turnFamilies_of_parts (hD : ∀ S, Sr2DirectOK S → SrNodeRate2 S)
    (hT : ∀ f : Fin 6, f.val < 4 → Sr2FamTreeOK f) :
    Sr2IncProdOK → Sr2SixConeOK → ∀ f : Fin 6, f.val < 4 → SrFamListRate2 f := by
  intro hI hS f hf
  obtain ⟨t, ht, hok⟩ := hT f hf
  exact sr2fs_famRate_of_node f (ht ▸ sr2fs_tree_rate hD hI hS t hok)

/-- **Grouped and individual families from parts.** -/
theorem sr2sk_highFamilies_of_parts (hD : ∀ S, Sr2DirectOK S → SrNodeRate2 S)
    (hH : ∀ f : Fin 6, 4 ≤ f.val → Sr2FamTreeOK f) :
    Sr2IncProdOK → Sr2SixConeOK → ∀ f : Fin 6, 4 ≤ f.val → SrFamListRate2 f := by
  intro hI hS f hf
  obtain ⟨t, ht, hok⟩ := hH f hf
  exact sr2fs_famRate_of_node f (ht ▸ sr2fs_tree_rate hD hI hS t hok)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
This file splits `sr2sk_turnFamilies` and `sr2sk_highFamilies` (ModSr2SkeletonStubs) into the
leaves below. The glue is proved in `ModSr2ChildDispatchFam` (`sr2sk_turnFamilies_of_parts`,
`sr2sk_highFamilies_of_parts`).

| Leaf | Plan item | Meaning |
|---|---|---|
| `sr2fs_directDict` | C2 | Masked direct dictionary at exact sizes, uniform over any node family with `Sr2DirectOK`. **Proved**: `sr2fs_directDict_done` in ModSr2ChildDispatchDict. |
| `sr2fs_tree_fam1` … `_fam4` | C3-C7 (turn) | An OK schedule tree rooted at `sr2fsFamSpec f`. |
| `sr2fs_tree_fam5`, `_fam6` | C3-C7 (grouped, individual) | The same for the last two families. |

**How a family tree is built (next split; uses the W3 API of `ModSr2LedgerSound*`).**
- *Root step (turn).* The parameter is `[x]`. It is one affine product: the anchor mixture of
  concise §7 "One rule for interpolation", with a product record `p(x)` satisfying
  `Sr2ProductOK`.
- *Correction children.* The parameter is `[x, g]`, one child per turn segment
  `[knot_l, knot_r]`. The state is `s(x).child y t g swap`, at the parent order. The required
  saving is `max_u (b_u(x) + u g)`; W3 supplies "provided saving ≥ fee at every `g` in the
  segment". Above the top knot the child is a `direct` leaf (the turnTail guard).
- *Segment children.* Each is a `step` node of kind masked/visible/fixed/last (C5, W16 layouts).
  - Its own children are the terminal/last products. The terminal formula is W3's identities.
  - The fixed and family grids use the grid rule with parameters `[x, g, g']`.
  - The leaves are `direct` nodes.
- *High families.* The root is a nested-permutation product with grids `inside`/`outside`, whose
  vertices become child families. The final transposed last product is checked at
  `g₂ ∈ {0, w}`, using the padding lemma.

Each `step` obligation (`Sr2SchedTree.OK`) is one RAM + math lemma:
- C3, one product level: product program + corrections + setup estimate;
- C4: the mixture realization;
- C7: prices via `Sr2IncProdOK` / `Sr2SixConeOK`.
-/

namespace APSPResearch.Modular.SharedRows

set_option linter.unusedVariables false in
/-- **C2.** Masked direct dictionary, exact sizes, any parameter family. -/
def sr2fs_directDict.stmt (_ : ∀ S : Sr2NodeSpec, Sr2DirectOK S → SrNodeRate2 S) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Family 1 (turn: transpose masked, transpose visible, transpose fixed).** -/
def sr2fs_tree_fam1.stmt (_ : Sr2FamTreeOK 0) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Family 2 (turn: transpose masked, transpose visible, transpose fixed).** -/
def sr2fs_tree_fam2.stmt (_ : Sr2FamTreeOK 1) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Family 3 (turn: keep masked, transpose masked, transpose visible, transpose fixed).** -/
def sr2fs_tree_fam3.stmt (_ : Sr2FamTreeOK 2) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Family 4 (turn: keep masked, transpose last).** -/
def sr2fs_tree_fam4.stmt (_ : Sr2FamTreeOK 3) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Family 5 (grouped: inside and outside grids, nested section).** -/
def sr2fs_tree_fam5.stmt (_ : Sr2FamTreeOK 4) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Family 6 (individual: outside grid, nested section).** -/
def sr2fs_tree_fam6.stmt (_ : Sr2FamTreeOK 5) :
    Prop := True



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Root planner split at 2.8532298: interfaces (`ModSr2PlanDefs`)

* `Sr2PlanEnv` / `Sr2PlanEnv.Ok`: the binders and hypotheses of `hPlanSpec` of
  `SrRootPrimaryPlanFactory2` (with the call depth of `SrRootPrimaryPlanSpec` kept separate).
* `Sr2PlanMem`: the tally memory between the three phases (planner aux tables, `RAW_OUT`, `ACC_*`,
  static block and the `tallyOut` frame).
* `Sr2BinCallOK` / `Sr2PieceCallOK`: **operational** one-call contracts of a bin descriptor (adds
  its raw `(cnt, sum)` to `RAW_OUT`) and of a debit piece (adds its debits to `ACC_*`).
* `Sr2RootPlan`: what the planner materializes (descriptors, semantic values, step counts, the
  one-call proofs); `Sr2RootPlan.Account`: `Σ bins − Σ pieces = bucket` (no oracle: both sides are
  computed by the bins/debits runs).
* `sr2plBudget C k e n = C·(log₂ n + 1)^k·2^⌊log₂ n·e⌋`: the step budgets.
* `Sr2Planner ε`: the planner hub's output (factory fields with budgets in place of `hRate`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Filter

/-- Binders of one `hPlanSpec` call of `SrRootPrimaryPlanFactory2` (`_μ1` dropped). -/
structure Sr2PlanEnv where
  lim : Limits
  dp : ℕ
  x : ListInst
  w : ℕ
  fr : ℕ
  μ : ℕ → ℤ
  μ2 : ℕ → ℤ
  csr : SrListCsr (rootInstOfListInst x w) μ2
  R : ℕ
  B : ℕ
  ctx : SrRootPrimaryTallyCtx R B
  T_MASKED : ℕ
  READ_BLK : ℕ
  READ_I : ℕ
  READ_D : ℕ
  READ_IDX : ℕ
  H_FULL : ℕ
  PLAN_SCR : ℕ
  readBlk : Fin R → Fin x.n
  readI : Fin R → Fin x.n
  readD : Fin R → ZMod (2 ^ w)
  tallyStatic : ℕ → Prop
  tallyOut : ℕ → Prop

/-- The hypotheses of `hPlanSpec` (verbatim, in order). The read index is **partial**: only
actual reads are constrained (never the total `readIdx` of `srRootAccumToQ_ends`). -/
structure Sr2PlanEnv.Ok (N0 kThreshNum : ℕ) (planNeed : List ℕ → Need) (E : Sr2PlanEnv) : Prop where
  pre : E.x.Pre E.μ E.fr
  hq : E.x.q = 2 ^ E.w
  hN0 : N0 ≤ E.x.n
  hwinLo : srQWinLo2 E.x.n ≤ E.x.q
  hwinHi : E.x.q ≤ 16 * srQWinLo2 E.x.n
  hK1 : 1 ≤ E.x.K
  hKthr : E.x.K ≤ 2 ^ ((Nat.log2 E.x.n * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
  hR1 : 1 ≤ E.R
  hRn : E.R ≤ E.x.n * E.x.n
  hB : E.B = Nat.log2 (8 * E.x.K) + 1
  hneed : (planNeed [E.x.n, E.x.q, E.x.K]).Ok E.lim E.PLAN_SCR (E.dp + 1)
  hctx : srRootPlanCtxMem E.ctx E.x.n E.x.q E.w E.x.K E.csr.T_TAB E.csr.E_OFF E.csr.E_I E.csr.E_D
    E.csr.L_OFF E.csr.L_VAL E.x.ey E.T_MASKED E.READ_BLK E.READ_I E.READ_D E.READ_IDX E.H_FULL
    E.PLAN_SCR E.μ2
  hTm : ∀ i j : Fin E.x.n, E.μ2 (E.T_MASKED + i.val * E.x.n + j.val) =
    if srRootEyMask E.x i j = true then (((rootInstOfListInst E.x E.w).T i j).val : ℤ) else -1
  hreads : ∀ r : Fin E.R, E.μ2 (E.READ_BLK + r.val) = ((E.readBlk r).val : ℤ) ∧
    E.μ2 (E.READ_I + r.val) = ((E.readI r).val : ℤ) ∧
    E.μ2 (E.READ_D + r.val) = ((E.readD r).val : ℤ)
  hridx : ∀ r : Fin E.R,
    E.μ2 (E.READ_IDX + (E.readBlk r).val * E.x.n + (E.readI r).val) = (r.val : ℤ)
  hhist : ∀ (v j : Fin E.x.n) (δ : ZMod (2 ^ E.w)),
    E.μ2 (E.H_FULL + (v.val * E.x.n + j.val) * E.x.q + δ.val) =
      (srDemHist (rootInstOfListInst E.x E.w) (srRootEyMask E.x) E.w v j δ : ℤ)
  hfr : ∀ a < E.fr, E.μ2 a = E.μ a
  hstat : ∀ a, E.tallyStatic a ↔ a < E.ctx.TALLY_CTX + 32
  hout : ∀ a, E.tallyOut a ↔ E.ctx.RAW_OUT - 3 * (E.x.n * E.x.n * 2 ^ E.B) ≤ a
  hl1 : E.ctx.RAW_OUT + 2 * (E.x.n * E.x.n * 2 ^ E.B) = E.ctx.ACC_CNT
  hl2 : E.ctx.ACC_CNT + E.x.n * E.x.n * 2 ^ E.B = E.ctx.ACC_SUM
  hl3 : E.ctx.ACC_SUM + E.x.n * E.x.n * 2 ^ E.B = E.ctx.NPIECES_CELL
  hl4 : E.ctx.NPIECES_CELL + 1 = E.ctx.BDESC_BASE
  hl5 : E.ctx.BDESC_BASE + 56 * (E.x.n * E.x.n) = E.ctx.RDESC_BASE
  hl6 : E.ctx.RDESC_BASE + 96 * (E.x.n * E.x.n) = E.PLAN_SCR
  hl7 : E.ctx.TALLY_CTX + 32 ≤ E.ctx.RAW_OUT - 3 * (E.x.n * E.x.n * 2 ^ E.B)
  /-- Static layout chain: root CSR, masked `T`, read tables, read index, histogram, then the
  tally context (mirrors `hPlanSpec`). -/
  hcsrLay : E.fr + 64 ≤ E.csr.T_TAB ∧ E.csr.T_TAB + E.x.n * E.x.n ≤ E.csr.E_OFF ∧
    E.csr.E_OFF + E.x.n + 1 ≤ E.csr.E_I ∧ E.csr.E_I + E.x.n * E.x.n ≤ E.csr.E_D ∧
    E.csr.E_D + E.x.n * E.x.n ≤ E.csr.L_OFF ∧ E.csr.L_OFF + E.x.n * E.x.n + 1 ≤ E.csr.L_VAL ∧
    E.csr.L_VAL + E.x.n * E.x.n * E.x.q ≤ E.T_MASKED ∧ E.T_MASKED + E.x.n * E.x.n ≤ E.READ_BLK ∧
    E.READ_BLK + E.x.n * E.x.n ≤ E.READ_I ∧ E.READ_I + E.x.n * E.x.n ≤ E.READ_D ∧
    E.READ_D + E.x.n * E.x.n ≤ E.READ_IDX ∧ E.READ_IDX + E.x.n * E.x.n ≤ E.H_FULL ∧
    E.H_FULL + E.x.n * E.x.n * E.x.q ≤ E.ctx.TALLY_CTX
  /-- The read index holds `-1` at non-read cells. -/
  hridx_none : ∀ b i : Fin E.x.n, (∀ r : Fin E.R, ¬(E.readBlk r = b ∧ E.readI r = i)) →
    E.μ2 (E.READ_IDX + b.val * E.x.n + i.val) = -1
  /-- Every read is a requested pair carrying its own `Z` value. -/
  hreadE : ∀ r : Fin E.R, (rootInstOfListInst E.x E.w).E (E.readBlk r) (E.readI r) = {E.readD r}
  /-- Every `L_VAL` cell below `lOff (n * n)` holds a residue in `[0, 2^w)`. -/
  hLR : ∀ p < E.csr.lOff (E.x.n * E.x.n),
    0 ≤ E.μ2 (E.csr.L_VAL + p) ∧ E.μ2 (E.csr.L_VAL + p) < ((2 ^ E.w : ℕ) : ℤ)

/-- The masked root solution sets the tally must bucket (`allSols` of the factory). -/
def sr2plSols (E : Sr2PlanEnv) : Fin E.R → Finset ℕ :=
  srInstSolSetMasked (rootInstOfListInst E.x E.w) (srRootEyMask E.x) E.readBlk E.readI E.readD

/-- Tally memory between phases: planner tables `aux`, raw and accumulated `(cnt, sum)` values,
static block unchanged from `E.μ2`, and nothing outside `tallyOut` changed from `μent` (the memory
at planner entry). -/
def Sr2PlanMem (E : Sr2PlanEnv) (nPools : ℕ) (aux : (ℕ → ℤ) → Prop) (μent : ℕ → ℤ)
    (raw acc : Fin (E.R * nPools) → ℤ × ℤ) (μ' : ℕ → ℤ) : Prop :=
  aux μ' ∧
  (∀ q : Fin (E.R * nPools),
    μ' (E.ctx.RAW_OUT + 2 * q.val) = (raw q).1 ∧ μ' (E.ctx.RAW_OUT + 2 * q.val + 1) = (raw q).2 ∧
    μ' (E.ctx.ACC_CNT + q.val) = (acc q).1 ∧ μ' (E.ctx.ACC_SUM + q.val) = (acc q).2) ∧
  (∀ a, E.tallyStatic a → μ' a = E.μ2 a) ∧
  (∀ a, ¬ E.tallyOut a → μ' a = μent a)

/-- One bin call (`iCyc`, the primary product of one outer bin and trial, at depth `d`) with
descriptor `desc` adds `val` to `RAW_OUT` and keeps the rest of the tally memory. -/
def Sr2BinCallOK (E : Sr2PlanEnv) (nPools : ℕ) (Prog : Program) (iCyc d : ℕ)
    (aux : (ℕ → ℤ) → Prop) (μent : ℕ → ℤ) (desc : Fin srRootBinDescStride → ℤ)
    (val : Fin (E.R * nPools) → ℤ × ℤ) (steps : ℕ) : Prop :=
  ∀ (raw acc : Fin (E.R * nPools) → ℤ × ℤ) (μb : ℕ → ℤ),
    Sr2PlanMem E nPools aux μent raw acc μb →
    (∀ q, 0 ≤ (raw q).1 ∧ 0 ≤ (raw q).2 ∧ (raw q + val q).1 ≤ E.lim.word ∧
      (raw q + val q).2 ≤ E.lim.word) →
    Meets E.lim Prog iCyc d (srRootBinDescSlice desc) μb steps
      (fun _ μ' => Sr2PlanMem E nPools aux μent (raw + val) acc μ')

/-- One debit-piece call (`iPiece` at depth `d`, argument the descriptor pointer) adds `val` to
`ACC_*`. In the intended realization (R5) a piece is: extract → `sr2maEncodeBody` (h-scaled table,
keys ×h; `hLv` supplied by the extractor; child masks `sr2maMemMask_child`) → `SrChildListRate2`
at order `w' + s` → `sr2maDownBody` → lift → accumulate, or the direct tail above `79/250`. -/
def Sr2PieceCallOK (E : Sr2PlanEnv) (nPools : ℕ) (Prog : Program) (iPiece d : ℕ)
    (aux : (ℕ → ℤ) → Prop) (μent : ℕ → ℤ) (ptr : ℕ)
    (val : Fin (E.R * nPools) → ℤ × ℤ) (steps : ℕ) : Prop :=
  ∀ (raw acc : Fin (E.R * nPools) → ℤ × ℤ) (μp : ℕ → ℤ),
    Sr2PlanMem E nPools aux μent raw acc μp →
    (∀ q, 0 ≤ (acc q).1 ∧ 0 ≤ (acc q).2 ∧ (acc q + val q).1 ≤ E.lim.word ∧
      (acc q + val q).2 ≤ E.lim.word) →
    Meets E.lim Prog iPiece d [(ptr : ℤ)] μp steps
      (fun _ μ' => Sr2PlanMem E nPools aux μent raw (acc + val) μ')

/-- What the planner materializes for one tally (pools `nPools`), for program `Prog`, bin callee
`iCyc`, piece callee `iPiece`, both called at depth `d + 2`, planner entry memory `μent`. -/
structure Sr2RootPlan (E : Sr2PlanEnv) (nPools : ℕ) (Prog : Program) (iCyc iPiece d : ℕ)
    (μent : ℕ → ℤ) where
  nBin : ℕ
  nPieces : ℕ
  bdesc : Fin nBin → Fin srRootBinDescStride → ℤ
  binVal : Fin nBin → Fin (E.R * nPools) → ℤ × ℤ
  pieceVal : Fin nPieces → Fin (E.R * nPools) → ℤ × ℤ
  binSteps : Fin nBin → ℕ
  pieceSteps : Fin nPieces → ℕ
  aux : (ℕ → ℤ) → Prop
  aux_bdesc : ∀ μ', aux μ' → ∀ (b : Fin nBin) (j : Fin srRootBinDescStride),
    μ' (E.ctx.BDESC_BASE + b.val * srRootBinDescStride + j.val) = bdesc b j
  aux_npieces : ∀ μ', aux μ' → μ' E.ctx.NPIECES_CELL = (nPieces : ℤ)
  nBin_le : nBin ≤ E.x.n * E.x.n
  nPieces_le : nPieces ≤ E.x.n * E.x.n
  /-- Bin and piece values are nonnegative, and their totals fit in a word (so every partial
  sum the loops form does). -/
  binVal_nonneg : ∀ b q, 0 ≤ (binVal b q).1 ∧ 0 ≤ (binVal b q).2
  pieceVal_nonneg : ∀ pc q, 0 ≤ (pieceVal pc q).1 ∧ 0 ≤ (pieceVal pc q).2
  binWord : ∀ q, ((∑ b, binVal b) q).1 ≤ E.lim.word ∧ ((∑ b, binVal b) q).2 ≤ E.lim.word
  pieceWord : ∀ q, ((∑ pc, pieceVal pc) q).1 ≤ E.lim.word ∧
    ((∑ pc, pieceVal pc) q).2 ≤ E.lim.word
  binOK : ∀ b, Sr2BinCallOK E nPools Prog iCyc (d + 2) aux μent (bdesc b) (binVal b) (binSteps b)
  pieceOK : ∀ pc : Fin nPieces, Sr2PieceCallOK E nPools Prog iPiece (d + 2) aux μent
    (E.ctx.RDESC_BASE + pc.val * srRootDebitFixedDescStride) (pieceVal pc) (pieceSteps pc)

namespace Sr2RootPlan

variable {E : Sr2PlanEnv} {nPools : ℕ} {Prog : Program} {iCyc iPiece d : ℕ} {μent : ℕ → ℤ}

/-- Raw totals over all bins. -/
def binTot (pl : Sr2RootPlan E nPools Prog iCyc iPiece d μent) : Fin (E.R * nPools) → ℤ × ℤ :=
  ∑ b, pl.binVal b

/-- Debit totals over all pieces. -/
def pieceTot (pl : Sr2RootPlan E nPools Prog iCyc iPiece d μent) : Fin (E.R * nPools) → ℤ × ℤ :=
  ∑ pc, pl.pieceVal pc

/-- Steps of the bins loop `srRootPrimaryBinsBody` over this plan. -/
def binsTime (pl : Sr2RootPlan E nPools Prog iCyc iPiece d μent) : ℕ :=
  (∑ b, (pl.binSteps b + 240)) + 40

/-- Steps of the debits loop `srRootAllDebitsLoopFixedBody` over this plan. -/
def debitsTime (pl : Sr2RootPlan E nPools Prog iCyc iPiece d μent) : ℕ :=
  (∑ pc, (pl.pieceSteps pc + 32)) + 40

/-- **Accounting** (own + foreign − debits = bucket), in the exact form of
`SrRootPrimaryPlanSpec`, plus its word bounds. -/
def Account (pl : Sr2RootPlan E nPools Prog iCyc iPiece d μent) (p : ℕ → Fin nPools) : Prop :=
  (∀ q : Fin (E.R * nPools),
    |(pl.pieceTot q).2 - (pl.pieceTot q).1| ≤ E.lim.word ∧
    |(pl.binTot q).1 - (pl.pieceTot q).1| ≤ E.lim.word ∧
    |(pl.binTot q).2 - ((pl.pieceTot q).2 - (pl.pieceTot q).1)| ≤ E.lim.word) ∧
  (∀ (r : Fin E.R) (a : Fin nPools),
    have hq : r.val * nPools + a.val < E.R * nPools := by
      have := Nat.mul_le_mul_right nPools r.isLt; rw [Nat.succ_mul] at this; omega
    let q : Fin (E.R * nPools) := ⟨r.val * nPools + a.val, hq⟩
    (pl.binTot q).1 - (pl.pieceTot q).1 = (bucketCount (sr2plSols E) p r a : ℤ) ∧
    (pl.binTot q).2 - ((pl.pieceTot q).2 - (pl.pieceTot q).1) = (bucketSum (sr2plSols E) p r a : ℤ))

end Sr2RootPlan

/-- Step budget `C·(log₂ n + 1)^k·2^⌊log₂ n · e⌋` (`≤ C·(log₂ n+1)^k·n^e`). -/
def sr2plBudget (C k : ℕ) (e : ℚ) (n : ℕ) : ℕ :=
  C * (Nat.log2 n + 1) ^ k * srExpSizeExact n e

/-- The pool/entry hypotheses of `SrRootPrimaryPlanSpec` at call depth `d`. -/
def Sr2PlanCallPre (E : Sr2PlanEnv) (d nPools POOL_IN : ℕ) (p : ℕ → Fin nPools)
    (μ : ℕ → ℤ) : Prop :=
  d + 2 ≤ E.lim.depth ∧ 0 < nPools ∧ nPools ≤ 2 ^ E.B ∧
  (∀ a, E.tallyStatic a → μ a = E.μ2 a) ∧
  (∀ u < E.x.n, μ (POOL_IN + u) = ((p u).val : ℤ)) ∧
  POOL_IN + E.x.n ≤ E.lim.space ∧
  (∀ a, POOL_IN ≤ a ∧ a < POOL_IN + E.x.n → ¬ E.tallyOut a)

/-- **Planner hub output** for one `ε`: the factory fields, with the three step functions given
as budgets and the planner contract stated through `Sr2RootPlan`. -/
structure Sr2Planner (ε : ℝ) where
  N0 : ℕ
  M : ℕ
  kThreshNum : ℕ
  P_plan : Program
  iPlan : ℕ
  iBins : ℕ
  iDebits : ℕ
  iCyc : ℕ
  iPiece : ℕ
  planNeed : List ℕ → Need
  CP : ℕ
  kP : ℕ
  eP : ℚ
  CB : ℕ
  kB : ℕ
  eB : ℚ
  CD : ℕ
  kD : ℕ
  eD : ℚ
  hN0 : 16 ≤ N0
  hM : 1 ≤ M
  hkThresh_lo : 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 < kThreshNum
  hkThresh_hi : kThreshNum < 90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  hPoly : PolyNeedN planNeed
  heP : 0 ≤ eP ∧ (eP : ℝ) ≤ srCeilExp2
  heB : 0 ≤ eB ∧ (eB : ℝ) ≤ srCeilExp2
  heD : 0 ≤ eD ∧ (eD : ℝ) ≤ srCeilExp2 + ε / 2
  hBinsBody : ∀ Rext : Program, (P_plan ++ Rext)[iBins]? = some (srRootPrimaryBinsBody iCyc)
  hDebitsBody : ∀ Rext : Program,
    (P_plan ++ Rext)[iDebits]? = some (srRootAllDebitsLoopFixedBody iPiece)
  hPlan : ∀ (Rext : Program) (E : Sr2PlanEnv), Sr2PlanEnv.Ok N0 kThreshNum planNeed E →
    ∀ (d nPools POOL_IN : ℕ) (p : ℕ → Fin nPools) (μ : ℕ → ℤ),
      Sr2PlanCallPre E d nPools POOL_IN p μ → d ≤ E.dp →
      Meets E.lim (P_plan ++ Rext) iPlan (d + 1)
        [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ)] μ (sr2plBudget CP kP eP E.x.n)
        (fun rB μ1 => ∃ pl : Sr2RootPlan E nPools (P_plan ++ Rext) iCyc iPiece d μ,
          rB = (pl.nBin : ℤ) ∧ Sr2PlanMem E nPools pl.aux μ 0 0 μ1 ∧ pl.Account p ∧
          pl.binsTime ≤ sr2plBudget CB kB eB E.x.n ∧
          pl.debitsTime ≤ sr2plBudget CD kD eD E.x.n)

/-! ## Statements of the math leaves consumed by the hub -/

def Sr2PrimaryPriceOK : Prop :=
  ∀ a : IncAxes, ∀ fan : Sr2Fan, (a, fan) ∈ sr2LPriceCalls (sr2LRootLog srCert2) →
    fan = .capPrimary → Sr2PriceOK a

/-- Root main/pure `(power, gain)` pairs. -/
def sr2plMoments : List (ℚ × ℚ) :=
  [(srCert2.primary.powers.1, (sr2LGains srCert2.primary.aff srCert2.primary.powers).1),
   (srCert2.primary.powers.2, (sr2LGains srCert2.primary.aff srCert2.primary.powers).2)]

/-- **Root charge (W6, 24 comparisons + tail).** For both moments, every family `f` and every
`x` in its *charged* interval, `3 − gain − c(d_f(x) − u x) ≤ 2.8532297389`; above `79/250` the
direct tail saves `c·x`. (Shape agreed with W3's `ModSr2LedgerSoundRoot`.) -/
def Sr2RootChargeOK : Prop :=
  (∀ ug ∈ sr2plMoments, ∀ (f : Fin 6) (x : ℚ), srFamChargedL2 f ≤ x → x ≤ srFamStop2 f →
    3 - ug.2 - srC2 * (srFamSaving2 f x - ug.1 * x) ≤ srPrimaryBill2) ∧
  (∀ ug ∈ sr2plMoments, ∀ x : ℚ, srTail2 ≤ x → x ≤ 1 →
    3 - ug.2 - srC2 * x * (1 - ug.1) ≤ srPrimaryBill2)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
```
sr2sk_planFactory_done                          (ModSr2PlanParts, proved glue)
├ sr2pl_planner ★   R1 R2 R4 R5 R8  planner hub: layout, planner RAM, foreign partition,
│                                    per-bin / per-piece call contracts (mask adapter inside),
│                                    moments, cost ≤ budgets
├ sr2pl_binsLoop     R3              bins loop over the planned bin descriptors
├ sr2pl_debitsLoop   R5 (loop)       debits loop over the planned pieces
├ sr2pl_primaryPrice R6              Sr2PriceOK of the capPrimary gates (W20-W24)
├ sr2pl_rootCharge   R7              24 comparisons + tail (W3 `ModSr2LedgerSoundRoot`)
└ sr2pl_budget_rate  R9              budget → real rate
```
-/

namespace APSPResearch.Modular.SharedRows

open Light Filter

set_option linter.unusedVariables false in
/-- **★ Planner hub (R1, R2, R4, R5, R8).** For each `ε > 0` a planner program whose `iPlan`
materializes a `Sr2RootPlan` (outer-bin descriptors of the **one** primary product per bin and
trial; debit pieces from the padding/batching lemma `ModSr2Batch*` with the transposed child state
and `x = e / log₂ N`, family = first stop `≥ x`), proves its accounting
(`srCyclicRawAnswer_eq_own_add_foreign_of_suffix` for own + foreign, the point map
`ModSr2PointMap` for the foreign partition), proves each bin call (`srCyclicMenuCall_ends_masked`
over `Sr2IncProdOK` on the primary menu) and each piece call (extract → `sr2maEncodeBody` →
`SrChildListRate2` at order `w' + s` → `sr2maDownBody` → lift → accumulate; direct tail above
`79/250`), all through a **partial** read index, and bounds the two loops by budgets at exponents
`≤ srCeilExp2` (bins, plan) and `≤ srCeilExp2 + ε/2` (debits) via the root charge and the
two-moment derandomized choice (W17). -/
def sr2pl_planner.stmt (_ :
    SrChildListRate2 → Sr2IncProdOK → Sr2SixConeOK → Sr2PrimaryPriceOK → Sr2RootChargeOK →
    (∀ (f : Fin 6) (x : ℚ), srInFamInterval2 f x → srC2 * srFamOrder2 f x < srP2) →
    (∀ x : ℚ, 0 ≤ x → x ≤ srTail2 →
      ∃ f : Fin 6, srFamChargedL2 f ≤ x ∧ x ≤ srFamStop2 f ∧ srInFamInterval2 f x ∧
        ∀ g : Fin 6, g < f → srFamStop2 g < x) →
    ∀ ε : ℝ, 0 < ε → Nonempty (Sr2Planner ε)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **R3 bins loop.** `srRootPrimaryBinsBody iCyc` over the planned descriptors adds every bin's
raw value (`srRootPrimaryBins_ends` with `Inv b = Sr2PlanMem … (Σ_{b'<b} binVal b') 0`). -/
def sr2pl_binsLoop.stmt (_ :
    ∀ (N0 kThreshNum : ℕ) (planNeed : List ℕ → Need) (E : Sr2PlanEnv),
      Sr2PlanEnv.Ok N0 kThreshNum planNeed E →
    ∀ (d nPools : ℕ) (Prog : Program) (iBins iCyc iPiece : ℕ) (μent μ1 : ℕ → ℤ)
      (pl : Sr2RootPlan E nPools Prog iCyc iPiece d μent),
      d + 2 ≤ E.lim.depth → Prog[iBins]? = some (srRootPrimaryBinsBody iCyc) →
      Sr2PlanMem E nPools pl.aux μent 0 0 μ1 →
      Meets E.lim Prog iBins (d + 1) [(pl.nBin : ℤ), (E.ctx.BDESC_BASE : ℤ)] μ1 pl.binsTime
        (fun _ μ2 => Sr2PlanMem E nPools pl.aux μent pl.binTot 0 μ2)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **R5 debits loop.** `srRootAllDebitsLoopFixedBody iPiece` over the planned pieces adds every
piece's debits (`srRootAllDebitsLoopFixed_ends`). -/
def sr2pl_debitsLoop.stmt (_ :
    ∀ (N0 kThreshNum : ℕ) (planNeed : List ℕ → Need) (E : Sr2PlanEnv),
      Sr2PlanEnv.Ok N0 kThreshNum planNeed E →
    ∀ (d nPools : ℕ) (Prog : Program) (iDebits iCyc iPiece : ℕ) (μent μ2 : ℕ → ℤ)
      (pl : Sr2RootPlan E nPools Prog iCyc iPiece d μent),
      d + 2 ≤ E.lim.depth → Prog[iDebits]? = some (srRootAllDebitsLoopFixedBody iPiece) →
      Sr2PlanMem E nPools pl.aux μent pl.binTot 0 μ2 →
      Meets E.lim Prog iDebits (d + 1) [(pl.nPieces : ℤ), (E.ctx.RDESC_BASE : ℤ)] μ2
        pl.debitsTime
        (fun _ μ3 => Sr2PlanMem E nPools pl.aux μent pl.binTot pl.pieceTot μ3)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **R6 primary price** (W20-W24 cap/edges + radial, at the root only). -/
def sr2pl_primaryPrice.stmt (_ : Sr2PrimaryPriceOK) :
    Prop := True


set_option linter.unusedVariables false in
/-- **R9 budget rate.** `sr2plBudget C k e n ≤ C·2^k·(log n + 1)^k·n^e` for `n ≥ 1`
(`Nat.log2 n ≤ 2·log n`, `srExpSizeExact n e ≤ n^e`). -/
def sr2pl_budget_rate.stmt (_ :
    ∀ (C k : ℕ) (e : ℚ), 0 ≤ e → ∀ n : ℕ, 1 ≤ n →
      (sr2plBudget C k e n : ℝ) ≤
        ((C : ℝ) * 2 ^ k) * (Real.log n + 1) ^ k * (n : ℝ) ^ ((e : ℚ) : ℝ)) :
    Prop := True

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Root planner split: glue `sr2sk_planFactory_done` (`ModSr2PlanParts`)
-/

namespace APSPResearch.Modular.SharedRows

open Light Filter

lemma sr2pl_meets_mono {lim : Limits} {P : Program} {i d : ℕ} {vals : List ℤ} {μ : ℕ → ℤ}
    {T T' : ℕ} {Q Q' : ℤ → (ℕ → ℤ) → Prop} (h : Meets lim P i d vals μ T Q) (hT : T ≤ T')
    (hQ : ∀ r μ', Q r μ' → Q' r μ') : Meets lim P i d vals μ T' Q' := by
  obtain ⟨b, hb, he⟩ := h
  exact ⟨b, hb, he.mono hT (fun σ h => hQ _ _ h)⟩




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
# Shared-rows ledger soundness at 2.8532298: the root (W3, `ModSr2LedgerSoundRoot`)

From the root shard of the certificate (`srCert2_root_ok`) and the model shard:

* `sr2LS_interp_eq` : the checker's anchor interpolation `sr2LInterp` is `srFamSaving2`;
* `sr2LS_root_charge` : for both moments `(u, gain)` and every `x` in the **charged** interval of
  family `f`, `3 − gain − c(d_f(x) − u x) ≤ 2.8532297389` (the 24 endpoint comparisons, extended
  to the whole interval because the charge is affine in `x`);
* `sr2LS_root_tail` : for `x ≥ 79/250`, `3 − gain − c·x·(1 − u) ≤ 2.8532297389`;
* `sr2LS_root_primary` : the primary product (identity, axes, price, gate valid, witness
  `capPrimary`), the primary bill, the visits/filter/listing bills and the root extension guards.
-/

namespace APSPResearch.Modular.SharedRows

/-! ## Affine interpolation -/

/-- `srFamSaving2 f` is affine: it commutes with convex combinations. -/
theorem sr2LS_famSaving_mix (f : Fin 6) (a b t : ℚ) :
    srFamSaving2 f ((1 - t) * a + t * b) = (1 - t) * srFamSaving2 f a + t * srFamSaving2 f b := by
  unfold srFamSaving2
  have hne : srFamAnchorR2 f - srFamAnchorL2 f ≠ 0 := by
    fin_cases f <;> norm_num [srFamAnchorR2, srFamAnchorL2]
  field_simp
  ring


/-- The checker's interpolation `sr2LInterp` on the anchors of family `f` is `srFamSaving2 f`. -/
theorem sr2LS_interp_eq (f : Fin 6) (x : ℚ) :
    sr2LInterp (srCert2Fam f).kind.ends x = srFamSaving2 f x := by
  obtain ⟨_, h1, h2, _, _, h3, h4⟩ := srCert2_fam_params f
  have hne : srFamAnchorR2 f - srFamAnchorL2 f ≠ 0 := by
    fin_cases f <;> norm_num [srFamAnchorR2, srFamAnchorL2]
  unfold sr2LInterp srFamSaving2
  rw [h1, h2, h3, h4]
  field_simp
  ring

/-- An affine function bounded at both ends of an interval is bounded inside it. -/
theorem sr2LS_affine_le {φ : ℚ → ℚ}
    (hφ : ∀ a b t : ℚ, φ ((1 - t) * a + t * b) = (1 - t) * φ a + t * φ b)
    {a b x K : ℚ} (hax : a ≤ x) (hxb : x ≤ b) (ha : φ a ≤ K) (hb : φ b ≤ K) : φ x ≤ K := by
  rcases eq_or_lt_of_le (hax.trans hxb) with hab | hab
  · have : x = a := le_antisymm (hab ▸ hxb) hax
    rw [this]; exact ha
  set t := (x - a) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hx : x = (1 - t) * a + t * b := by
    simp only [t]; field_simp; ring
  rw [hx, hφ]
  nlinarith

/-! ## The certificate's comparisons -/

/-- Both charged endpoints of every family appear in the root's comparison list. -/
theorem sr2LS_checks_mem : ∀ f : Fin 6,
    (srFamChargedL2 f, sr2LInterp (srCert2Fam f).kind.ends (srFamChargedL2 f)) ∈
        sr2LChecks srCert2.start srCert2.families ∧
      (srFamStop2 f, sr2LInterp (srCert2Fam f).kind.ends (srFamStop2 f)) ∈
        sr2LChecks srCert2.start srCert2.families := by
  decide +kernel

theorem sr2LS_root_ok : Sr2LOk sr2LSlack sr2LBillCap (sr2LRootLog srCert2) :=
  sr2LOk_iff_all.2 srCert2_root_ok

theorem sr2LS_model_ok : Sr2LOk sr2LSlack sr2LBillCap (sr2LModelLog srCert2) :=
  sr2LOk_iff_all.2 srCert2_model_ok

/-- A root moment `(u, gain)` with its comparison and tail bills. -/
theorem sr2LS_root_moment_bills {u gain : ℚ}
    (hm : Sr2LOk sr2LSlack sr2LBillCap
      (sr2LMomentLog srCert2 (sr2LChecks srCert2.start srCert2.families)
        (sr2LLastStop srCert2.start srCert2.families) u gain)) :
    (∀ xd ∈ sr2LChecks srCert2.start srCert2.families,
      3 - gain - srCert2.c * (xd.2 - u * xd.1) ≤ sr2LBillCap) ∧
    3 - gain - srCert2.c * sr2LLastStop srCert2.start srCert2.families * (1 - u) ≤
      sr2LBillCap := by
  refine ⟨fun xd hxd => hm.bill (tag := .corrections) ?_, hm.bill (tag := .tail) ?_⟩
  · simp only [sr2LMomentLog, List.mem_append, List.mem_flatMap]
    exact Or.inl ⟨xd, hxd, by simp⟩
  · simp [sr2LMomentLog]

/-- The two root moments `(u, gain)` with their bills. -/
theorem sr2LS_root_moments : ∀ ug ∈ sr2plMoments,
    Sr2LOk sr2LSlack sr2LBillCap
      (sr2LMomentLog srCert2 (sr2LChecks srCert2.start srCert2.families)
        (sr2LLastStop srCert2.start srCert2.families) ug.1 ug.2) := by
  intro ug hug
  have h := sr2LS_root_ok
  unfold sr2LRootLog at h
  simp only [sr2plMoments, List.mem_cons, List.not_mem_nil, or_false] at hug
  rcases hug with rfl | rfl
  · exact h.left.right
  · exact h.right

/-- The root powers lie in `(0, 1]`. -/
theorem sr2LS_root_powers :
    0 < srCert2.primary.powers.1 ∧ srCert2.primary.powers.1 ≤ 1 ∧
      0 < srCert2.primary.powers.2 ∧ srCert2.primary.powers.2 ≤ 1 := by
  have h := sr2LS_root_ok
  unfold sr2LRootLog at h
  have h2 := h.left.left.right
  have := h2.req (tag := .tiltPower)
    (b := decide (0 < srCert2.primary.powers.1) && decide (srCert2.primary.powers.1 ≤ 1) &&
      decide (0 < srCert2.primary.powers.2) && decide (srCert2.primary.powers.2 ≤ 1))
    (by simp [sr2LAffineLog])
  simpa [and_assoc] using this

/-- **Root charge on the charged intervals** (24 comparisons, both moments). -/
theorem sr2LS_root_charge : ∀ ug ∈ sr2plMoments, ∀ (f : Fin 6) (x : ℚ),
    srFamChargedL2 f ≤ x → x ≤ srFamStop2 f →
    3 - ug.2 - srC2 * (srFamSaving2 f x - ug.1 * x) ≤ srPrimaryBill2 := by
  intro ug hug f x hl hr
  obtain ⟨hb, _⟩ := sr2LS_root_moment_bills (sr2LS_root_moments ug hug)
  obtain ⟨hcL, hcR⟩ := sr2LS_checks_mem f
  have hc : srCert2.c = srC2 := srCert2_params.2.2.2.1
  have hcap : sr2LBillCap = srPrimaryBill2 := srCert2_params.2.2.2.2.2.2.2.2.2.1
  have e1 := hb _ hcL
  have e2 := hb _ hcR
  simp only [sr2LS_interp_eq, hc, hcap] at e1 e2
  refine sr2LS_affine_le (φ := fun x => 3 - ug.2 - srC2 * (srFamSaving2 f x - ug.1 * x))
    (fun a b t => ?_) hl hr e1 e2
  simp only [sr2LS_famSaving_mix]
  ring

/-- **Root tail**: above `79/250` the direct lookup saves `c·x`. -/
theorem sr2LS_root_tail : ∀ ug ∈ sr2plMoments, ∀ x : ℚ, srTail2 ≤ x →
    3 - ug.2 - srC2 * x * (1 - ug.1) ≤ srPrimaryBill2 := by
  intro ug hug x hx
  obtain ⟨_, ht⟩ := sr2LS_root_moment_bills (sr2LS_root_moments ug hug)
  have hc : srCert2.c = srC2 := srCert2_params.2.2.2.1
  have hcap : sr2LBillCap = srPrimaryBill2 := srCert2_params.2.2.2.2.2.2.2.2.2.1
  have hlo : sr2LLastStop srCert2.start srCert2.families = srTail2 :=
    srCert2_params.2.2.2.2.2.2.2.2.2.2.2
  rw [hc, hcap, hlo] at ht
  have hu : ug.1 ≤ 1 := by
    obtain ⟨_, h1, _, h2⟩ := sr2LS_root_powers
    simp only [sr2plMoments, List.mem_cons, List.not_mem_nil, or_false] at hug
    rcases hug with rfl | rfl
    · exact h1
    · exact h2
  have : 0 ≤ srC2 * (x - srTail2) * (1 - ug.1) :=
    mul_nonneg (mul_nonneg srC2_pos.le (by linarith)) (by linarith)
  nlinarith

theorem sr2pl_rootCharge_done : Sr2RootChargeOK :=
  ⟨sr2LS_root_charge, fun ug hug x hx _ => sr2LS_root_tail ug hug x hx⟩

/-! ## The primary product and the global bills -/

/-- The primary product record (root state `(1,1,1,0,0)`, order `p`, saving `3 − target`). -/
def sr2LSPrimaryRec : Sr2ProductRec :=
  let P := srCert2.primary
  let a := P.aff
  let Fe := sr2LEvalF a P.powers.1
  let Oe := sr2LEvalO a P.powers.1 P.powers.2
  ⟨sr2LRootState, srCert2.p, 3 - srCert2.target, a.k, Fe.target, Oe.source, a.t, a.z,
    some ⟨Oe.target + Oe.source - a.rho, Oe.source + a.xf + a.vy, Oe.source - a.rho - a.vt, a.fan⟩,
    some P.price⟩

/-- The root affine log passes. -/
theorem sr2LS_root_affine_ok :
    Sr2LOk sr2LSlack sr2LBillCap
      (sr2LAffineLog sr2LRootState srCert2.p srCert2.p (3 - srCert2.target) srCert2.primary.aff
        srCert2.primary.powers (some srCert2.primary.price)) := by
  have h := sr2LS_root_ok
  unfold sr2LRootLog at h
  exact h.left.left.right

/-- **The primary product**: sound (identity, axes `0 < W < min(L,C)`, price (7) with slack
`1e-9`), sparse with valid axes and a witness, priced by `srCert2.primary.price` with bill
`B* + p + price ≤ 2.8532297389`; the root setup estimate; the visits, filter and listing-output
bills; and the root extension guards `cut − s ≥ 1e-9`, `cν + cut − v ≥ 1e-9`. -/
theorem sr2LS_root_primary :
    Sr2ProductOK sr2LSlack sr2LBillCap sr2LSPrimaryRec ∧
    sr2LSPrimaryRec.b + sr2LSPrimaryRec.w + srCert2.primary.price ≤ srPrimaryBill2 ∧
    Sr2StateInv sr2LSlack sr2LRootState srCert2.p srCert2.p (3 - srCert2.target)
      srCert2.primary.aff.k srCert2.primary.aff.t ∧
    3 - srCert2.p + srCert2.primary.aff.k ≤ srPrimaryBill2 ∧
    9 / 4 + 3 * srCert2.p / 2 ≤ srPrimaryBill2 ∧ 3 - srCert2.p ≤ srPrimaryBill2 ∧
    sr2LSlack ≤ srCert2.cut - srCert2.primary.s ∧
    sr2LSlack ≤ srCert2.c * srCert2.nu + srCert2.cut - srCert2.primary.v := by
  have hcap : sr2LBillCap = srPrimaryBill2 := srCert2_params.2.2.2.2.2.2.2.2.2.1
  have ha := sr2LS_root_affine_ok
  have hok : Sr2ProductOK sr2LSlack sr2LBillCap sr2LSPrimaryRec :=
    sr2LS_product_sound sr2LSlack_pos (by unfold sr2LAffineLog at ha; exact ha.left.right)
  have hm := sr2LS_model_ok
  have hr := sr2LS_root_ok
  unfold sr2LRootLog at hr
  have hr0 := hr.left.left.left
  refine ⟨hok, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hok.kind with ⟨hd, _⟩ | ⟨_, _, _, _, _, _, hb⟩
    · simp [Sr2ProductRec.isDense, sr2LSPrimaryRec] at hd
    · rw [← hcap]; exact hb _ rfl
  · unfold sr2LAffineLog at ha
    exact sr2LS_state_sound ha.left.left.left
  · rw [← hcap]; exact hm.bill (tag := .visits) (by simp [sr2LModelLog])
  · rw [← hcap]; exact hm.bill (tag := .filter) (by simp [sr2LModelLog])
  · rw [← hcap]; exact hm.bill (tag := .listingOutput) (by simp [sr2LModelLog])
  · exact hr0.guard (tag := .rootExtension) (by simp)
  · exact hr0.guard (tag := .rootExtension) (by simp)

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
# Root planner split: the two tally loops and the budget rate (`ModSr2PlanLoops`)

The layout/word bounds come from `Sr2PlanEnv.Ok`
(`hneed`, `hl4`–`hl6`, `pre.n_pos`) and `nBin_le`/`nPieces_le`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Filter
open scoped BigOperators

private lemma sr2plp_meets_mono {lim : Limits} {P : Program} {i d : ℕ} {vals : List ℤ}
    {μ : ℕ → ℤ} {T T' : ℕ} {Q Q' : ℤ → (ℕ → ℤ) → Prop} (h : Meets lim P i d vals μ T Q)
    (hT : T ≤ T') (hQ : ∀ r μ', Q r μ' → Q' r μ') : Meets lim P i d vals μ T' Q' := by
  obtain ⟨b, hb, he⟩ := h
  exact ⟨b, hb, he.mono hT (fun σ h => hQ _ _ h)⟩

/-- Partial sum `Σ_{i < b} f i` over `Fin m`. -/
def sr2plpPartial {α : Type*} [AddCommMonoid α] {m : ℕ} (f : Fin m → α) (b : ℕ) : α :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < b), f i

lemma sr2plpPartial_zero {α : Type*} [AddCommMonoid α] {m : ℕ} (f : Fin m → α) :
    sr2plpPartial f 0 = 0 := by
  simp [sr2plpPartial]

lemma sr2plpPartial_succ {α : Type*} [AddCommMonoid α] {m : ℕ} (f : Fin m → α) (b : Fin m) :
    sr2plpPartial f (b.val + 1) = sr2plpPartial f b.val + f b := by
  unfold sr2plpPartial
  have hset : Finset.univ.filter (fun i : Fin m => i.val < b.val + 1) =
      insert b (Finset.univ.filter (fun i : Fin m => i.val < b.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · rintro (rfl | h) <;> omega
  rw [hset, Finset.sum_insert (by simp), add_comm]

lemma sr2plpPartial_full {α : Type*} [AddCommMonoid α] {m : ℕ} (f : Fin m → α) :
    sr2plpPartial f m = ∑ i, f i := by
  unfold sr2plpPartial
  congr 1
  ext i
  simp

/-- Partial sums of nonnegative values are nonnegative and at most the total, componentwise. -/
lemma sr2plpPartial_bounds {m Q : ℕ} (f : Fin m → Fin Q → ℤ × ℤ)
    (hf : ∀ i q, 0 ≤ (f i q).1 ∧ 0 ≤ (f i q).2) (k : ℕ) (q : Fin Q) :
    0 ≤ (sr2plpPartial f k q).1 ∧ 0 ≤ (sr2plpPartial f k q).2 ∧
      (sr2plpPartial f k q).1 ≤ ((∑ i, f i) q).1 ∧ (sr2plpPartial f k q).2 ≤ ((∑ i, f i) q).2 := by
  unfold sr2plpPartial
  simp only [Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]
  refine ⟨Finset.sum_nonneg fun i _ => (hf i q).1, Finset.sum_nonneg fun i _ => (hf i q).2,
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => (hf i q).1,
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => (hf i q).2⟩

/-- The word precondition of one call inside a loop over nonnegative values with a bounded total. -/
lemma sr2plpPartial_pre {m Q : ℕ} {W : ℤ} (f : Fin m → Fin Q → ℤ × ℤ)
    (hf : ∀ i q, 0 ≤ (f i q).1 ∧ 0 ≤ (f i q).2)
    (hW : ∀ q, ((∑ i, f i) q).1 ≤ W ∧ ((∑ i, f i) q).2 ≤ W) (b : Fin m) (q : Fin Q) :
    0 ≤ (sr2plpPartial f b.val q).1 ∧ 0 ≤ (sr2plpPartial f b.val q).2 ∧
      (sr2plpPartial f b.val q + f b q).1 ≤ W ∧ (sr2plpPartial f b.val q + f b q).2 ≤ W := by
  have h0 := sr2plpPartial_bounds f hf b.val q
  have h1 := sr2plpPartial_bounds f hf (b.val + 1) q
  rw [sr2plpPartial_succ, Pi.add_apply] at h1
  exact ⟨h0.1, h0.2.1, h1.2.2.1.trans (hW q).1, h1.2.2.2.trans (hW q).2⟩

/-- **R3 bins loop.** -/
theorem sr2pl_binsLoop_done : stub_pi% @sr2pl_binsLoop.stmt := by
  intro N0 kThreshNum planNeed E hOk d nPools Prog iBins iCyc iPiece μent μ1 pl hd hbody hmem
  have hcells := hOk.hneed.cells
  have hsw := hOk.hneed.space
  have hn1 := hOk.pre.n_pos
  have hl5 := hOk.hl5
  have hl6 := hOk.hl6
  have hnB := pl.nBin_le
  have hnn : 1 ≤ E.x.n * E.x.n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hBsp : E.ctx.BDESC_BASE + pl.nBin * srRootBinDescStride ≤ E.lim.space := by
    unfold srRootBinDescStride; omega
  have hE := srRootPrimaryBins_ends (lim := E.lim) (Prog := Prog) (dp := d + 1)
    (iCyclicMenu := iCyc) (BDESC_BASE := E.ctx.BDESC_BASE) (μ := μ1) pl.bdesc pl.binSteps
    (fun b μ => Sr2PlanMem E nPools pl.aux μent (sr2plpPartial pl.binVal b) 0 μ)
    (by omega) hsw (by unfold srRootBinDescStride; push_cast; omega) hBsp (by push_cast; omega)
    ⟨by simpa [sr2plpPartial_zero] using hmem, pl.aux_bdesc μ1 hmem.1⟩ ?_
  · refine ⟨_, hbody, hE.mono le_rfl ?_⟩
    rintro σ ⟨_, hInv⟩
    simpa [sr2plpPartial_full, Sr2RootPlan.binTot] using hInv
  · intro b μb hInv _
    have hcall := pl.binOK b (sr2plpPartial pl.binVal b.val) 0 μb hInv
      (sr2plpPartial_pre pl.binVal pl.binVal_nonneg pl.binWord b)
    refine sr2plp_meets_mono hcall le_rfl ?_
    intro _ μ' h
    refine ⟨?_, pl.aux_bdesc μ' h.1⟩
    rw [sr2plpPartial_succ]
    exact h

/-- **R5 debits loop.** -/
theorem sr2pl_debitsLoop_done : stub_pi% @sr2pl_debitsLoop.stmt := by
  intro N0 kThreshNum planNeed E hOk d nPools Prog iDebits iCyc iPiece μent μ2 pl hd hbody hmem
  have hcells := hOk.hneed.cells
  have hsw := hOk.hneed.space
  have hn1 := hOk.pre.n_pos
  have hl6 := hOk.hl6
  have hnP := pl.nPieces_le
  have hnn : 1 ≤ E.x.n * E.x.n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hRsp : E.ctx.RDESC_BASE + pl.nPieces * srRootDebitFixedDescStride ≤ E.lim.space := by
    unfold srRootDebitFixedDescStride; omega
  have hE := srRootAllDebitsLoopFixed_ends (lim := E.lim) (Prog := Prog) (dp := d + 1)
    (iPiece := iPiece) (RDESC_BASE := E.ctx.RDESC_BASE) (μ := μ2) pl.pieceSteps
    (fun p μ => Sr2PlanMem E nPools pl.aux μent pl.binTot (sr2plpPartial pl.pieceVal p) μ)
    (by omega) hsw (by unfold srRootDebitFixedDescStride; push_cast; omega) hRsp
    (by push_cast; omega) (by simpa [sr2plpPartial_zero] using hmem) ?_
  · refine ⟨_, hbody, hE.mono le_rfl ?_⟩
    rintro σ ⟨_, hInv⟩
    simpa [sr2plpPartial_full, Sr2RootPlan.pieceTot] using hInv
  · intro pc μp hInv
    have hcall := pl.pieceOK pc pl.binTot (sr2plpPartial pl.pieceVal pc.val) μp hInv
      (sr2plpPartial_pre pl.pieceVal pl.pieceVal_nonneg pl.pieceWord pc)
    refine sr2plp_meets_mono hcall le_rfl ?_
    intro _ μ' h
    rw [sr2plpPartial_succ]
    exact h

private lemma sr2plp_log2_le (n : ℕ) (hn : 1 ≤ n) :
    ((Nat.log2 n : ℕ) : ℝ) + 1 ≤ 2 * (Real.log (n : ℝ) + 1) := by
  have h2L : (2 : ℝ) ^ (Nat.log2 n : ℕ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.log2_self_le (by omega : n ≠ 0)
  have hlog : Real.log ((2 : ℝ) ^ (Nat.log2 n : ℕ)) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) h2L
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnn : (0 : ℝ) ≤ (Nat.log2 n : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **R9 budget rate.** -/
theorem sr2pl_budget_rate_done : stub_pi% @sr2pl_budget_rate.stmt := by
  intro C k e he n hn
  unfold sr2plBudget
  push_cast
  have h1 : (srExpSizeExact n e : ℝ) ≤ (n : ℝ) ^ ((e : ℚ) : ℝ) := srExpSizeExact_le_rpow hn he
  have hl := sr2plp_log2_le n hn
  have hl0 : (0 : ℝ) ≤ ((Nat.log2 n : ℕ) : ℝ) + 1 := by positivity
  have hpow : (((Nat.log2 n : ℕ) : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * (Real.log (n : ℝ) + 1) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hl0 hl k
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have hS : (0 : ℝ) ≤ (srExpSizeExact n e : ℝ) := Nat.cast_nonneg _
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ k * (Real.log (n : ℝ) + 1) ^ k := le_trans (by positivity) hpow
  calc (C : ℝ) * (((Nat.log2 n : ℕ) : ℝ) + 1) ^ k * (srExpSizeExact n e : ℝ)
      ≤ (C : ℝ) * ((2 : ℝ) ^ k * (Real.log (n : ℝ) + 1) ^ k) * (n : ℝ) ^ ((e : ℚ) : ℝ) := by
        gcongr
    _ = ((C : ℝ) * 2 ^ k) * (Real.log (n : ℝ) + 1) ^ k * (n : ℝ) ^ ((e : ℚ) : ℝ) := by ring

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
# Shared-rows 2.8532298: the direct-dictionary leaf (`ModSr2ChildDispatchDict`, C2)

Proves `sr2fs_directDict_done : type_of% @sr2fs_directDict`. The masked direct dictionary
`srDirectDictNodeProg` (ModSrListSolverBase) solves every node family with `Sr2DirectOK` at
exact sizes:
- the trailing parameter arguments are ignored;
- only an upper bound on the order is needed;
- the cost is `N^{F−G+ε} ≤ N^{F−d+ε}`.

This is a retarget of `srDirectDictMasked_nodeRate`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Filter

private lemma sr2cdd_steps_mono {r1 r2 a1 a2 j1 j2 w1 w2 : ℕ}
    (hr : r1 ≤ r2) (ha : a1 ≤ a2) (hj : j1 ≤ j2) (hw : w1 ≤ w2) :
    srDirectDictMaskedSteps r1 a1 j1 w1 ≤ srDirectDictMaskedSteps r2 a2 j2 w2 := by
  unfold srDirectDictMaskedSteps srPow2Steps srBinSearchSteps
  gcongr

/-- Step bound of the direct dictionary at state `state` and nominal order `w_ord`. -/
def sr2cddSteps (N : ℕ) (state : Sr2Lists) (w_ord : ℚ) : ℕ :=
  srLog2Steps (16 * srExpSizeExact N w_ord) +
    srDirectDictMaskedSteps (4 * srExpSizeExact N state.R) (4 * srExpSizeExact N state.A)
      (4 * srExpSizeExact N (state.B - state.G)) (srDyadicExpExact (Nat.log2 N) w_ord + 4) + 40

/-- Rate of the direct dictionary: `N^{F − G + ε}` times a uniform constant and one log. -/
theorem sr2cdd_rate (state : Sr2Lists) (w_ord : ℚ) (hR : 0 ≤ state.R) (hA : 0 ≤ state.A)
    (hBG : 0 ≤ state.B - state.G) (hw_ord : 0 ≤ w_ord) (hw1 : w_ord ≤ 1) {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (hN2 : 2 ≤ N) (Iw : ℕ) :
    (sr2cddSteps N state w_ord : ℝ) ≤
      (500000 * (1 / Real.log 2 + 10)) * (Real.log (N : ℝ) + 1) ^ 1 *
        (1 + (Iw : ℝ) / (N : ℝ) ^ (((sr2fsF state - w_ord : ℚ) : ℝ))) *
        (N : ℝ) ^ (((sr2fsF state - state.G : ℚ) : ℝ) + ε) := by
  set Cw : ℝ := 1 / Real.log 2 + 10 with hCwdef
  have hCw_pos : 0 < Cw := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  set C : ℝ := 500000 * Cw with hCdef
  have hN1 : 1 ≤ N := by omega
  have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN_nn : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg hNR1
  have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) + 1 := by linarith
  have hnatlog_le : (Nat.log2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    have h2L : ((2 ^ Nat.log2 N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.log2_self_le (by omega)
    have hlog := Real.log_le_log (by positivity) h2L
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
    exact (le_div_iff₀ hlog2_pos).mpr hlog
  have hdyad_le : (srDyadicExpExact (Nat.log2 N) w_ord : ℝ) ≤ (w_ord : ℝ) * (Real.log (N : ℝ) / Real.log 2) := by
    have h1 := srDyadicExpExact_le_mul (Nat.log2 N) hw_ord
    have h2 : (0 : ℝ) ≤ (w_ord : ℝ) := by exact_mod_cast hw_ord
    nlinarith
  have hwMax_le : ((srDyadicExpExact (Nat.log2 N) w_ord + 4 : ℕ) : ℝ) + 1 ≤
      Cw * (Real.log (N : ℝ) + 1) := by
    have hwR0 : (0 : ℝ) ≤ (w_ord : ℝ) := by exact_mod_cast hw_ord
    have hwR1 : (w_ord : ℝ) ≤ 1 := by exact_mod_cast hw1
    have hq : 0 ≤ Real.log (N : ℝ) / Real.log 2 := div_nonneg hlogN_nn hlog2_pos.le
    have hd : (srDyadicExpExact (Nat.log2 N) w_ord : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
      le_trans hdyad_le (by nlinarith)
    have hCw : Cw * (Real.log (N : ℝ) + 1) =
        Real.log (N : ℝ) / Real.log 2 + 1 / Real.log 2 + 10 * Real.log (N : ℝ) + 10 := by
      dsimp only [Cw]; field_simp; ring
    have : 0 ≤ 1 / Real.log 2 := by positivity
    push_cast; rw [hCw]; linarith
  have hR_le : (srExpSizeExact N state.R : ℝ) ≤ (N : ℝ) ^ (state.R : ℝ) := srExpSizeExact_le_rpow hN1 hR
  have hA_le : (srExpSizeExact N state.A : ℝ) ≤ (N : ℝ) ^ (state.A : ℝ) := srExpSizeExact_le_rpow hN1 hA
  have hBG_le : (srExpSizeExact N (state.B - state.G) : ℝ) ≤ (N : ℝ) ^ ((state.B - state.G : ℚ) : ℝ) :=
    srExpSizeExact_le_rpow hN1 hBG
  have hR1 : (1 : ℝ) ≤ (N : ℝ) ^ (state.R : ℝ) := Real.one_le_rpow hNR1 (by exact_mod_cast hR)
  have hA1 : (1 : ℝ) ≤ (N : ℝ) ^ (state.A : ℝ) := Real.one_le_rpow hNR1 (by exact_mod_cast hA)
  have hBG1 : (1 : ℝ) ≤ (N : ℝ) ^ ((state.B - state.G : ℚ) : ℝ) := Real.one_le_rpow hNR1 (by exact_mod_cast hBG)
  have hprod_eq : (N : ℝ) ^ (state.R : ℝ) * (N : ℝ) ^ (state.A : ℝ) * (N : ℝ) ^ ((state.B - state.G : ℚ) : ℝ) =
      (N : ℝ) ^ ((sr2fsF state - state.G : ℚ) : ℝ) := by
    rw [← Real.rpow_add hNR_pos, ← Real.rpow_add hNR_pos]
    congr 1; unfold sr2fsF; push_cast; ring
  have hFG_le_eps : (N : ℝ) ^ ((sr2fsF state - state.G : ℚ) : ℝ) ≤ (N : ℝ) ^ (((sr2fsF state - state.G : ℚ) : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith)
  have hIw_fac : (1 : ℝ) ≤ 1 + (Iw : ℝ) / (N : ℝ) ^ (((sr2fsF state - w_ord : ℚ) : ℝ)) := by
    have : (0 : ℝ) ≤ (Iw : ℝ) / (N : ℝ) ^ (((sr2fsF state - w_ord : ℚ) : ℝ)) := by positivity
    linarith
  have hlog2_16 : Nat.log2 (16 * srExpSizeExact N w_ord) ≤ srDyadicExpExact (Nat.log2 N) w_ord + 4 := by
    have heq : 16 * srExpSizeExact N w_ord = 2 ^ (srDyadicExpExact (Nat.log2 N) w_ord + 4) := by
      unfold srExpSizeExact; rw [pow_add]; ring
    rw [heq, sr_log2_two_pow]
  have hsteps_nat : sr2cddSteps N state w_ord ≤
      200000 * (srExpSizeExact N state.R * srExpSizeExact N state.A * srExpSizeExact N (state.B - state.G)) *
        (srDyadicExpExact (Nat.log2 N) w_ord + 5) := by
    unfold sr2cddSteps
    unfold srLog2Steps srDirectDictMaskedSteps srPow2Steps srBinSearchSteps
    set r := srExpSizeExact N state.R; set a := srExpSizeExact N state.A
    set j := srExpSizeExact N (state.B - state.G); set wm := srDyadicExpExact (Nat.log2 N) w_ord + 4
    have hr1 : 1 ≤ r := Nat.one_le_two_pow; have ha1 : 1 ≤ a := Nat.one_le_two_pow
    have hj1 : 1 ≤ j := Nat.one_le_two_pow; have hwm1 : 1 ≤ wm + 1 := by omega
    have h1 : 1 ≤ r * a * j := Nat.mul_pos (Nat.mul_pos hr1 ha1) hj1
    have h2 : r ≤ r * a * j := by have : 1 ≤ a * j := Nat.mul_pos ha1 hj1; nlinarith
    have h3 : r * a ≤ r * a * j := by nlinarith
    have h4 : 4 * r * (4 * a * (4 * j * (50 * (wm + 1) + 60 + 140) + 60) + 50) ≤
        190000 * (r * a * j) * (wm + 1) := by
      have : 4 * r * (4 * a * (4 * j * (50 * (wm + 1) + 60 + 140) + 60) + 50) =
          3200 * (r * a * j) * (wm + 1) + 12800 * (r * a * j) + 960 * (r * a) + 200 * r := by ring
      nlinarith
    have h5 : 30 * Nat.log2 (16 * srExpSizeExact N w_ord) + 35 + (30 * (wm + 1) + 30) + 80 + 40 ≤
        10000 * (r * a * j) * (wm + 1) := by
      have : Nat.log2 (16 * srExpSizeExact N w_ord) ≤ wm := hlog2_16
      nlinarith
    have hwm_eq : srDyadicExpExact (Nat.log2 N) w_ord + 5 = wm + 1 := by omega
    rw [hwm_eq]
    have h45 := Nat.add_le_add h4 h5
    have hsum : 190000 * (r * a * j) * (wm + 1) + 10000 * (r * a * j) * (wm + 1) =
        200000 * (r * a * j) * (wm + 1) := by ring
    clear * - h45 hsum; omega
  have hsteps_R : (sr2cddSteps N state w_ord : ℝ) ≤
      200000 * (N : ℝ) ^ ((sr2fsF state - state.G : ℚ) : ℝ) * (Cw * (Real.log (N : ℝ) + 1)) := by
    have hnatR : (sr2cddSteps N state w_ord : ℝ) ≤
        200000 * ((srExpSizeExact N state.R : ℝ) * (srExpSizeExact N state.A : ℝ) *
          (srExpSizeExact N (state.B - state.G) : ℝ)) * (((srDyadicExpExact (Nat.log2 N) w_ord + 4 : ℕ) : ℝ) + 1) := by
      exact_mod_cast hsteps_nat
    have hprod_le : (srExpSizeExact N state.R : ℝ) * (srExpSizeExact N state.A : ℝ) *
        (srExpSizeExact N (state.B - state.G) : ℝ) ≤ (N : ℝ) ^ ((sr2fsF state - state.G : ℚ) : ℝ) := by
      rw [← hprod_eq]
      exact mul_le_mul (mul_le_mul hR_le hA_le (by positivity) (by positivity)) hBG_le (by positivity) (by positivity)
    calc (sr2cddSteps N state w_ord : ℝ)
        ≤ 200000 * ((srExpSizeExact N state.R : ℝ) * (srExpSizeExact N state.A : ℝ) *
            (srExpSizeExact N (state.B - state.G) : ℝ)) * (((srDyadicExpExact (Nat.log2 N) w_ord + 4 : ℕ) : ℝ) + 1) := hnatR
      _ ≤ 200000 * (N : ℝ) ^ ((sr2fsF state - state.G : ℚ) : ℝ) * (Cw * (Real.log (N : ℝ) + 1)) := by
          gcongr
  have hmain : 200000 * (N : ℝ) ^ ((sr2fsF state - state.G : ℚ) : ℝ) * (Cw * (Real.log (N : ℝ) + 1)) ≤
      C * (Real.log (N : ℝ) + 1) ^ 1 * (1 + (Iw : ℝ) / (N : ℝ) ^ (((sr2fsF state - w_ord : ℚ) : ℝ))) *
        (N : ℝ) ^ (((sr2fsF state - state.G : ℚ) : ℝ) + ε) := by
    have h1 : 200000 * (N : ℝ) ^ ((sr2fsF state - state.G : ℚ) : ℝ) * (Cw * (Real.log (N : ℝ) + 1)) ≤
        C * (Real.log (N : ℝ) + 1) ^ 1 * 1 * (N : ℝ) ^ (((sr2fsF state - state.G : ℚ) : ℝ) + ε) := by
      simp only [pow_one, mul_one, C]
      have h2 : 200000 * Cw * (Real.log (N : ℝ) + 1) ≤ 500000 * Cw * (Real.log (N : ℝ) + 1) := by
        nlinarith [hCw_pos, hlog1]
      have h3 : (200000 * Cw * (Real.log (N : ℝ) + 1)) * (N : ℝ) ^ ((sr2fsF state - state.G : ℚ) : ℝ) ≤
          (500000 * Cw * (Real.log (N : ℝ) + 1)) * (N : ℝ) ^ (((sr2fsF state - state.G : ℚ) : ℝ) + ε) :=
        mul_le_mul h2 hFG_le_eps (by positivity) (by positivity)
      linarith
    exact h1.trans (by gcongr)
  exact le_trans hsteps_R hmain


set_option maxHeartbeats 1600000 in
theorem sr2fs_directDict_done : stub_pi% @sr2fs_directDict.stmt := by
  intro S hS ε hε
  refine ⟨2, srDirectDictNodeProg, 4,
    fun N es _ => sr2cddSteps N (S.st (es.map (srExchRate N))) (S.w (es.map (srExchRate N))),
    srDirectDictNodeNeed, 500000 * (1 / Real.log 2 + 10), 1, by omega,
    by have : 0 < Real.log 2 := Real.log_pos (by norm_num)
       positivity,
    srDirectDictNodeNeed_poly, ?_, ?_⟩
  · intro Rext lim dp N es numR numI numJ w inst eyMask
      T_TAB E_OFF E_I E_D L_OFF L_VAL EY_MASK SOLS_OUT SCRATCH μ csr
      hN2 hdom hpre
      hT_eq hEo_eq hEi_eq hEd_eq hLo_eq hLv_eq hEY_mem hok
      hT_sc hEo_sc hEi_sc hEd_sc hLo_sc hLv_sc hLv_sp hEY_sc hout_sc hdisj_in
    obtain ⟨hnumR, hnumI, hnumJ, hcapA, hcapB, hw_hi⟩ := hpre
    set state := S.st (es.map (srExchRate N))
    set w_ord := S.w (es.map (srExchRate N))
    subst hT_eq; subst hEo_eq; subst hEi_eq; subst hEd_eq; subst hLo_eq; subst hLv_eq
    set P := srDirectDictNodeProg ++ Rext
    have hPow2 : P[0]? = some srPow2Body := rfl
    have hBin : P[1]? = some srBinSearchBody := rfl
    have hLog2 : P[2]? = some srLog2Body := rfl
    have hDictM : P[3]? = some (srDirectDictMaskedBody 0 1) := rfl
    have hNode : P[4]? = some (srDirectDictNodeBody 2 3) := rfl
    have hsw : (lim.space : ℤ) ≤ lim.word := hok.space
    have hok_w := hok.word; have hok_c := hok.cells; have hok_d := hok.depth
    simp only [srDirectDictNodeNeed, List.getD_cons_zero, List.getD_cons_succ] at hok_w hok_c hok_d
    have hT_sp : csr.T_TAB + numI * numJ ≤ lim.space := by omega
    have hEo_sp : csr.E_OFF + numR + 1 ≤ lim.space := by omega
    have hEi_sp : csr.E_I + csr.eOff numR ≤ lim.space := by omega
    have hEd_sp : csr.E_D + csr.eOff numR ≤ lim.space := by omega
    have hLo_sp : csr.L_OFF + numR * numJ + 1 ≤ lim.space := by omega
    have hEY_sp : EY_MASK + numI * numJ ≤ lim.space := by omega
    have hout_sp : SOLS_OUT + 5 * (srListSolsMasked inst eyMask).card ≤ lim.space := by omega
    have h2w_pos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    have hw_lt_2w : w + 1 ≤ 2 ^ w + 2 := by
      have := Nat.lt_two_pow_self (n := w); omega
    have h2w1 : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ]; ring
    have hpow_w : ((2 ^ (w + 1) : ℕ) : ℤ) ≤ lim.word := by rw [h2w1]; omega
    have hw5 : (5 : ℤ) ≤ lim.word := by omega
    have hw_le_max : w ≤ srDyadicExpExact (Nat.log2 N) w_ord + 4 := by
      have h1 : 2 ^ w ≤ 2 ^ (srDyadicExpExact (Nat.log2 N) w_ord + 4) := by
        rw [pow_add]; simpa [srExpSizeExact, mul_comm] using hw_hi
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h1
    have hsteps_le : srLog2Steps (2 ^ w) + srDirectDictMaskedSteps numR inst.capA numJ w + 40 ≤
        sr2cddSteps N state w_ord := by
      unfold sr2cddSteps
      have h1 : srLog2Steps (2 ^ w) ≤ srLog2Steps (16 * srExpSizeExact N w_ord) := by
        unfold srLog2Steps
        have hlg : Nat.log2 (2 ^ w) ≤ Nat.log2 (16 * srExpSizeExact N w_ord) := by
          rw [sr_log2_two_pow]
          have heq : 16 * srExpSizeExact N w_ord = 2 ^ (srDyadicExpExact (Nat.log2 N) w_ord + 4) := by
            unfold srExpSizeExact; rw [pow_add]; ring
          rw [heq, sr_log2_two_pow]; exact hw_le_max
        omega
      have h2 := sr2cdd_steps_mono hnumR hcapA hnumJ hw_le_max
      omega
    refine Meets.of_body hNode ?_
    unfold srDirectDictNodeBody
    refine Ends.mono (T := srLog2Steps (2 ^ w) + srDirectDictMaskedSteps numR inst.capA numJ w + 40)
      ?_ hsteps_le (fun _ h => h)
    refine Ends.callThen (srLog2_meets hLog2 h2w_pos (by omega)) ?_
      (by simp [Expr.Safe, Expr.val, frame]) (by omega)
      (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
    rintro rL μL ⟨hμL, hrL⟩; subst μL; subst hrL
    rw [sr_log2_two_pow]
    refine sr_setThen ((w + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_const (c := 1) (by omega)) (by omega))
      (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
    have hdict_meets : Meets lim P 3 (dp + 1)
        [(numR : ℤ), numJ, (2 ^ w : ℕ), (w + 1 : ℕ),
         csr.T_TAB, csr.E_OFF, csr.E_I, csr.E_D,
         csr.L_OFF, csr.L_VAL, EY_MASK, SCRATCH, SOLS_OUT] μ
        (srDirectDictMaskedSteps numR inst.capA numJ w) fun res μ' =>
          ∃ outList : List (SrSol numR numI numJ w),
            outList.Nodup ∧ outList.toFinset = srListSolsMasked inst eyMask ∧
            res = (outList.length : ℤ) ∧ Seg μ' SOLS_OUT (outList.flatMap srSolWords) ∧
            (∀ a < SCRATCH, (a < SOLS_OUT ∨ SOLS_OUT + 5 * outList.length ≤ a) → μ' a = μ a) := by
      refine Meets.of_body hDictM ((srDirectDictMasked_ends csr hPow2 hBin (by omega) hsw hw5 hpow_w
        hEY_mem hT_sp hEo_sp hEi_sp hEd_sp hLo_sp hLv_sp hEY_sp (by omega) hout_sp
        (fun a ha1 ha2 => by omega)
        (fun a ha1 ha2 => by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · by_contra h; exact absurd (hdisj_in a (Or.inl ⟨by omega, by omega⟩)) (by omega)
          · by_contra h; exact absurd (hdisj_in a (Or.inr (Or.inl ⟨by omega, by omega⟩))) (by omega)
          · by_contra h; exact absurd (hdisj_in a (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (by omega)
          · by_contra h; exact absurd (hdisj_in a (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))) (by omega)
          · by_contra h; exact absurd (hdisj_in a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))) (by omega)
          · by_contra h; exact absurd (hdisj_in a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))) (by omega)
          · by_contra h; exact absurd (hdisj_in a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))))) (by omega))).mono
        le_rfl fun σ ⟨outList, hnd, hfin, hres, hseg, hpres⟩ =>
          ⟨outList, hnd, hfin, hres, hseg, fun a haS haO => hpres a (Or.inl haS) haO⟩)
    refine Ends.callLast hdict_meets (fun res μ' h => by simpa [sr2fsPost, srDirectDictNodeNeed] using h)
      (by simp [Expr.Safe, Expr.val, frame]) (by omega)
      (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  · intro N es Iw hN2 hdom
    obtain ⟨hR, _, _, _, hGA, hGB, hw0, hw1, hd⟩ := hS _ hdom
    set state := S.st (es.map (srExchRate N))
    set w_ord := S.w (es.map (srExchRate N))
    have h := sr2cdd_rate state w_ord hR (by linarith) (by linarith) hw0 hw1 hε hN2 Iw
    refine le_trans h ?_
    unfold sr2fsCost
    have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hexp : (((sr2fsF state - state.G : ℚ) : ℝ) + ε) ≤
        (((sr2fsF state - S.d (es.map (srExchRate N)) : ℚ) : ℝ) + ε) := by
      have : ((sr2fsF state - state.G : ℚ) : ℝ) ≤ ((sr2fsF state - S.d (es.map (srExchRate N)) : ℚ) : ℝ) := by
        exact_mod_cast (by linarith : sr2fsF state - state.G ≤ sr2fsF state - S.d (es.map (srExchRate N)))
      linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le hNR1 hexp
    have hfac : 0 ≤ (500000 * (1 / Real.log 2 + 10)) * (Real.log (N : ℝ) + 1) ^ 1 *
        (1 + (Iw : ℝ) / (N : ℝ) ^ (((sr2fsF state - w_ord : ℚ) : ℝ))) := by
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNR1
      positivity
    exact mul_le_mul_of_nonneg_left hpow hfac

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub rates at 2.8532298: analytic helpers (`ModSr2HubRateBase`)

Helpers for `sr2hb_binsRate` / `sr2hb_debitsRate` (`ModSr2HubRateBins`, `ModSr2HubRateDebits`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Is the fan the primary cap gate? -/
def sr2hrIsCapPrimary : Sr2Fan → Bool
  | .capPrimary => true
  | _ => false

/-- The root price calls: exactly one, the primary `capPrimary` gate, priced at the primary price. -/
theorem sr2hr_calls_fields :
    (sr2LPriceCalls (sr2LRootLog srCert2)).map
      (fun af => ([af.1.l, af.1.w, af.1.r, af.1.m, af.1.d, af.1.price], sr2hrIsCapPrimary af.2)) =
      [([46961166110242990861 / 40000000000000000000, 30468428252380774861 / 40000000000000000000,
        2931033554384841 / 2500000000000000, 1103879641593493 / 2500000000000000,
        267168287715381 / 1000000000000000, 88012202702242990861 / 40000000000000000000], true)] := by
  decide +kernel

theorem sr2hr_calls :
    ∃ a : IncAxes, sr2LPriceCalls (sr2LRootLog srCert2) = [(a, Sr2Fan.capPrimary)] ∧
      a.price = srCert2.primary.price := by
  have h := sr2hr_calls_fields
  generalize sr2LPriceCalls (sr2LRootLog srCert2) = l at h
  rcases l with _ | ⟨⟨a, f⟩, _ | ⟨x, l⟩⟩
  · simp at h
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at h
    obtain ⟨⟨-, -, -, -, -, hp⟩, hf⟩ := h
    refine ⟨a, ?_, ?_⟩
    · cases f <;> simp_all [sr2hrIsCapPrimary]
    · rw [hp]; decide +kernel
  · simp at h

/-! ## Tensor power, dimensions, sizes -/





lemma sr2hr_floor_le {y : ℚ} (hy : 0 ≤ y) : ((⌊y⌋₊ : ℕ) : ℚ) ≤ y := Nat.floor_le hy

/-- Leg `A` exponent: `⌊M(w−m)⌋ + ⌊M(l−r)⌋ + ⌊M(r−d)⌋ + ⌊Mm⌋ ≤ M · price`. -/
theorem sr2hr_legA_exp (a : IncAxes) (ha : a.Valid) (M : ℕ) :
    ((⌊(M : ℚ) * (a.w - a.m)⌋₊ + ⌊(M : ℚ) * (a.l - a.r)⌋₊ + ⌊(M : ℚ) * (a.r - a.d)⌋₊ +
      ⌊(M : ℚ) * a.m⌋₊ : ℕ) : ℚ) ≤ (M : ℚ) * a.price := by
  obtain ⟨hd, hdrm, hrl, hmw, hwl, hp⟩ := ha
  have hdr : a.d < a.r := lt_of_lt_of_le hdrm (min_le_left _ _)
  have hdm : a.d < a.m := lt_of_lt_of_le hdrm (min_le_right _ _)
  have hwl' : a.w ≤ a.l := le_trans hwl (min_le_left _ _)
  have hlw : a.l + a.w ≤ a.price := le_trans (le_max_left _ _) hp
  have hM0 : (0 : ℚ) ≤ M := Nat.cast_nonneg M
  have e1 := sr2hr_floor_le (mul_nonneg hM0 (sub_nonneg.2 hmw))
  have e2 := sr2hr_floor_le (mul_nonneg hM0 (sub_nonneg.2 hrl))
  have e3 := sr2hr_floor_le (mul_nonneg hM0 (sub_nonneg.2 hdr.le))
  have e4 := sr2hr_floor_le (mul_nonneg hM0 (by linarith : (0:ℚ) ≤ a.m))
  push_cast
  nlinarith

/-- Leg `B` exponent: `M + ⌊M(w−m)⌋ + ⌊Mm⌋ ≤ M · price`. -/
theorem sr2hr_legB_exp (a : IncAxes) (ha : a.Valid) (M : ℕ) :
    ((M + ⌊(M : ℚ) * (a.w - a.m)⌋₊ + ⌊(M : ℚ) * a.m⌋₊ : ℕ) : ℚ) ≤ (M : ℚ) * a.price := by
  obtain ⟨hd, hdrm, hrl, hmw, hwl, hp⟩ := ha
  have hdm : a.d < a.m := lt_of_lt_of_le hdrm (min_le_right _ _)
  have hw1 : a.w + 1 ≤ a.price := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hp
  have hM0 : (0 : ℚ) ≤ M := Nat.cast_nonneg M
  have e1 := sr2hr_floor_le (mul_nonneg hM0 (sub_nonneg.2 hmw))
  have e4 := sr2hr_floor_le (mul_nonneg hM0 (by linarith : (0:ℚ) ≤ a.m))
  push_cast
  nlinarith

/-- `2 ^ (t · F) ≤ 2 ^ (T · P)` in `ℝ` when `F ≤ M·P` (rationally) and `M · t ≤ T`, `P ≥ 0`. -/
theorem sr2hr_pow_le {t F M : ℕ} {P : ℚ} {T : ℝ} (hF : (F : ℚ) ≤ (M : ℚ) * P) (hP : 0 ≤ P)
    (hT : ((M * t : ℕ) : ℝ) ≤ T) :
    ((2 ^ (t * F) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (T * (P : ℝ)) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hF' : (F : ℝ) ≤ (M : ℝ) * (P : ℝ) := by exact_mod_cast hF
  have hP' : (0 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  push_cast at hT ⊢
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  calc (t : ℝ) * F ≤ t * (M * P) := mul_le_mul_of_nonneg_left hF' ht
    _ = (M * t) * P := by ring
    _ ≤ T * P := mul_le_mul_of_nonneg_right hT hP'

/-- `srExpSizeExact n r ≤ 2^{log₂ n · r}`. -/
theorem sr2hr_size_le (n : ℕ) {r : ℚ} (hr : 0 ≤ r) :
    (srExpSizeExact n r : ℝ) ≤ (2 : ℝ) ^ ((Nat.log2 n : ℝ) * (r : ℝ)) := by
  unfold srExpSizeExact
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (srDyadicExpExact_le_mul _ hr)

/-- `2^{log₂ n · r} ≤ 2 · srExpSizeExact n r`. -/
theorem sr2hr_size_ge (n : ℕ) {r : ℚ} (hr : 0 ≤ r) :
    (2 : ℝ) ^ ((Nat.log2 n : ℝ) * (r : ℝ)) ≤ 2 * (srExpSizeExact n r : ℝ) := by
  unfold srExpSizeExact
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  have h := srDyadicExpExact_ge_sub (Nat.log2 n) hr
  calc (2 : ℝ) ^ ((Nat.log2 n : ℝ) * (r : ℝ))
      ≤ (2 : ℝ) ^ (((srDyadicExpExact (Nat.log2 n) r : ℕ) : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 2 * (2 : ℝ) ^ ((srDyadicExpExact (Nat.log2 n) r : ℕ) : ℝ) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring

/-- Lower bound for the budget. -/
theorem sr2hr_budget_ge (C k n : ℕ) {e : ℚ} (he : 0 ≤ e) :
    (C : ℝ) * ((Nat.log2 n + 1 : ℕ) : ℝ) ^ k * (2 : ℝ) ^ ((Nat.log2 n : ℝ) * (e : ℝ)) ≤
      2 * (sr2plBudget C k e n : ℝ) := by
  unfold sr2plBudget
  have h := sr2hr_size_ge n he
  have h0 : (0 : ℝ) ≤ (C : ℝ) * ((Nat.log2 n + 1 : ℕ) : ℝ) ^ k := by positivity
  push_cast at h0 ⊢
  nlinarith

/-- The order window: `2^w ≤ 16 · srQWinLo2 n` gives `2^w ≤ 16 · 2^{log₂ n · p}`. -/
theorem sr2hr_q_le {w n : ℕ} (h : 2 ^ w ≤ 16 * srQWinLo2 n) :
    ((2 ^ w : ℕ) : ℝ) ≤ 16 * (2 : ℝ) ^ ((Nat.log2 n : ℝ) * ((srP2 : ℚ) : ℝ)) := by
  have h' : ((2 ^ w : ℕ) : ℝ) ≤ 16 * (srQWinLo2 n : ℝ) := by exact_mod_cast h
  refine h'.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  unfold srQWinLo2 srQWinExp2
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have := Nat.cast_div_le (α := ℝ) (m := Nat.log2 n * 799647887) (n := 2500000000)
  push_cast at this
  simp only [srP2]; push_cast
  linarith

/-! ## One bin call, in `ℕ` -/

/-- Steps of one bin call (menu call plus the wrapper's pass), linear in the sizes plus the two
leg tables and the IP time. -/
theorem sr2hr_binSteps_le (d : ShareDims) (t w nRow nMid n nD totalL nQ tIP : ℕ)
    (hn : n ≤ d.BC ^ t * d.AB ^ t * d.ABU ^ t)
    (hnm : n * nMid ≤ d.BC ^ t * d.AB ^ t * d.ABU ^ t) :
    srCyclicMenuCallSteps d t w nRow nMid n nD totalL nQ tIP + 60 * nQ + 600 ≤
      320 * (nQ + nRow + nMid + totalL + nD) + 26 * (d.ACU * d.ABU * d.CU) +
        60 * (d.AB ^ t * d.AC ^ t * d.ACU ^ t * d.ABU ^ t * 2 ^ w) +
        200 * (d.BC ^ t * d.AB ^ t * d.ABU ^ t * 2 ^ w) + tIP + 1500 := by
  unfold srCyclicMenuCallSteps srPackCyclicMenuSteps srPackCyclicXSteps srPackCyclicYSteps
    srExtractCyclicZSteps srDivModTabSteps srCopyArrSteps
  generalize d.BC ^ t * d.AB ^ t * d.ABU ^ t = B at hn hnm ⊢
  generalize d.AB ^ t * d.AC ^ t * d.ACU ^ t * d.ABU ^ t = A
  have hQ : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  generalize 2 ^ w = Q at hQ ⊢
  have hBQ : B ≤ B * Q := Nat.le_mul_of_pos_right B hQ
  nlinarith

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows ledger soundness at 2.8532298: lines, grids, mixtures, reuse (W3, `ModSr2LedgerSoundLines`)

The pure ℚ/ℝ lemmas behind the recursion inequalities of concise §6–§7:

* **interpolation rule** (§7 "One rule for interpolation"): list states, the child map (3),
  the anchor states and the linear product data are affine, so mixtures of checked records are
  checked: `sr2LS_lists_mix`, `sr2LS_child_mix`, `sr2LS_anchorState_mix`, `Sr2StateInv.mix`,
  `Sr2ProdLin` (the linear content of `Sr2ProductOK`) and `Sr2ProdLin.mix`; and the anchors of
  family `f` interpolate to `srFamOrder2`, `srFamSaving2` (`sr2LS_fam_interp`);
* **line covers**: `sr2LS_chord_cover` (an affine requirement below both endpoint goals stays below
  the chord), `sr2LS_turnFee_convex` (the turn fee `max_u(b_u + u g)` is jointly convex in
  `(b, g)`), `sr2LS_turnFee_tail` (beyond the last knot direct lookup pays);
* **masked inner grid**: `sr2LS_masked_cover` (`2(1−a)b + a g` covers `2(1−u)b + u g` below `2b`
  for every `u ≥ a`, and the line is at most `g` above `2b`);
* **terminal formula**: `sr2LS_formula_visits` (`w − d′ − k′ = ℓ/2`), `sr2LS_formula_mult`
  (`g + k′ − d′ = 3ℓ/2`);
* **grid rule** (§7 "Last two families"): `sr2LS_grid_fill` (feasibility of
  `min(gᵢ, qᵢ) ≤ gᵢ′ ≤ eᵢ`, `Σ λᵢ gᵢ′ = g`) and `sr2LS_grid_cover` (the paid line at `gᵢ′` covers the
  line at `gᵢ`);
* **horizontal reuse** (§7 "Terminal products and horizontal segments"):
  `sr2LS_dense_excess_mono` (the dense excess price can only decrease when `L, W` both lose `Δ`) and
  `sr2LS_coupling_loss` (a coupling that loses at most `Δ` crossings loses at most `uΔ` of score).
-/

namespace APSPResearch.Modular.SharedRows

/-! ## Convex combinations -/

/-- `(1 − t) a + t b ≥ σ` from both ends. -/
theorem sr2LS_mix_ge {σ a b t : ℚ} (ha : σ ≤ a) (hb : σ ≤ b) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    σ ≤ (1 - t) * a + t * b := by nlinarith

/-- `(1 − t) a + t b ≤ K` from both ends. -/
theorem sr2LS_mix_le {K a b t : ℚ} (ha : a ≤ K) (hb : b ≤ K) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (1 - t) * a + t * b ≤ K := by nlinarith


/-- Mixtures preserve `≤`. -/
theorem sr2LS_mix_le2 {a b a' b' t : ℚ} (h : a ≤ b) (h' : a' ≤ b') (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (1 - t) * a + t * a' ≤ (1 - t) * b + t * b' := by nlinarith

/-- Mixtures preserve `<`. -/
theorem sr2LS_mix_lt2 {a b a' b' t : ℚ} (h : a < b) (h' : a' < b') (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (1 - t) * a + t * a' < (1 - t) * b + t * b' := by
  rcases eq_or_lt_of_le t0 with rfl | ht
  · simpa using h
  · nlinarith





/-- The linear content of `Sr2ProductOK` at an explicit price `π` (dense curve, sparse allowance,
or a mixture of them): the array axes and (7). The product identity holds definitionally
(`sr2LS_product_ident`). -/
structure Sr2ProdLin (σ : ℚ) (p : Sr2ProductRec) (π : ℚ) : Prop where
  b_pos : σ ≤ p.b
  u_pos : σ ≤ p.u
  u_lt_l : σ ≤ p.l - p.u
  u_lt_c : σ ≤ p.c - p.u
  xkd : σ ≤ p.s.X + p.k - p.d
  price_le : π + σ ≤ p.bound

/-- The product identity `B* + w + L + C = F − X − k` is an identity of the definitions. -/
theorem sr2LS_product_ident (p : Sr2ProductRec) :
    p.b + p.w + p.l + p.c = p.s.R + p.s.A + p.s.B - p.s.X - p.k := by
  simp only [Sr2ProductRec.b, Sr2ProductRec.l, Sr2ProductRec.c]; ring


/-- The budget `B* + w + π + σ ≤ F − d` of a linear product. -/
theorem Sr2ProdLin.budget {σ π : ℚ} {p : Sr2ProductRec} (h : Sr2ProdLin σ p π) :
    p.b + p.w + π + σ ≤ p.F - p.d := by
  have := sr2LS_product_ident p; have := h.price_le
  simp only [Sr2ProductRec.F, Sr2ProductRec.bound] at *
  linarith




/-! ## Line covers -/



/-- The turn fee is the maximum of its lines (`max_u (b_u + u g)`). -/
theorem sr2LS_turnFee_ge (base pw : ℚ × ℚ) (g : ℚ) :
    base.1 + g * pw.1 ≤ sr2LTurnFee base pw g ∧ base.2 + g * pw.2 ≤ sr2LTurnFee base pw g :=
  ⟨le_max_left _ _, le_max_right _ _⟩


/-! ## Masked inner grid -/


/-! ## Terminal formula -/




/-! ## The grid rule -/



/-! ## Horizontal reuse -/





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
# Shared-rows ledger soundness at 2.8532298: visible products and turn families (W3, `ModSr2LedgerSoundTurn`)

* `Sr2VisibleOK` (from `sr2LVisibleLog`): the state estimate, the word guards, the χ preconditions
  (`srChi_sound` applies, `sr2LS_chi_sound`), the product (`Sr2ProductOK` of `sr2LVisibleRec`),
  the menu guards of a projected section and the **return** `line + S(u) − k − d ≥ σ`
  (`u = 1` for a last product, `1/2` before a terminal);
* `Sr2FinishOK` (from `sr2LFinishLog`): formula axes guards and the two terminal visible products at
  `g = G` and `g = w` with saving `(w+g)/2 − ℓ` (the formula identities are in
  `ModSr2LedgerSoundLines`);
* `Sr2SegOK` (from `sr2LSegmentLog`): per branch term `last | visible | fixed | masked`;
* `Sr2TurnAnchorOK` (from `sr2LTurnAnchorLog`): header, the anchor's affine log, the turn returns
  `b_u + gain_u − d ≥ σ`, the grid and tail, and every segment's two endpoint words at the turn fee;
  with `Sr2TurnAnchorOK.tail_ge` (direct lookup beyond the last knot: `fee(g) + σ ≤ g`);
* `sr2LS_cert_turn` : both anchors of every turn family of the certificate are OK.
-/

namespace APSPResearch.Modular.SharedRows

/-! ## Visible products -/

/-- The slope of a visible product: `1` for a last product, `1/2` before a terminal. -/
def sr2LVisU (loss : Option ℚ) : ℚ := if loss.isNone then 1 else 1 / 2

/-- The return line of a visible product: `G` (last) or `(w + G)/2 − ℓ`. -/
def sr2LVisLine (s : Sr2Lists) (w : ℚ) : Option ℚ → ℚ
  | none => s.G
  | some ell => (w + s.G) / 2 - ell

/-- The product record of `Proof.visible`. -/
def sr2LVisibleRec (s : Sr2Lists) (w d : ℚ) (v : Sr2Word) : Sr2ProductRec :=
  ⟨s, w, d, v.k, v.m, v.o, 0, 0,
    v.proj.map fun b => ⟨s.R - v.m + v.o, v.o + b.y, v.o - b.extra, b.fan⟩, none⟩

/-- **Visible product soundness** (concise §4 "Visible", §6, §7 "Last"/"Visible"). -/
structure Sr2VisibleOK (σ κ : ℚ) (s : Sr2Lists) (parent w d : ℚ) (v : Sr2Word)
    (loss : Option ℚ) : Prop where
  state : Sr2StateInv σ s parent w d v.k 0
  m_pos : σ ≤ v.m
  f_pos : σ ≤ v.f
  o_pos : σ ≤ v.o
  n_pos : σ ≤ s.R - v.m
  room : σ ≤ s.B - w - v.k - v.f - v.o
  margin : σ ≤ s.R - v.m - v.o
  chi_o : 0 < sr2LChiZ (s.R - v.m) v.o (sr2LVisU loss) 0
  chi_m : 0 < sr2LChiZ v.m v.f (sr2LVisU loss) 0
  product : Sr2ProductOK σ κ (sr2LVisibleRec s w d v)
  menu : ∀ b, v.proj = some b → b.r = 1 ∧ σ ≤ b.y ∧ σ ≤ b.extra ∧ σ ≤ v.o - b.extra ∧
    σ ≤ v.k - b.y ∧ σ ≤ b.y + b.extra - srChi (s.R - v.m) v.o (sr2LVisU loss)
  /-- The return (6): `line + χ(m, f, u) + χ(R − m, o, u) − k − d ≥ σ`. -/
  ret : σ ≤ sr2LVisLine s w loss + (srChi v.m v.f (sr2LVisU loss) +
    srChi (s.R - v.m) v.o (sr2LVisU loss)) - v.k - d
  /-- The padding guards of a projected word (main-approved 2026-12-22, projected `pe`):
  `c ≤ 11/10`, `(33/10)(R − m) ≤ 2 π` and `χ(R − m, o, u) ≥ σ`. -/
  pad : ∀ b, v.proj = some b → σ ≤ 11 / 10 - (s.A - s.X) ∧
    σ ≤ 2 * (sr2LVisibleRec s w d v).alloc - 33 / 10 * (s.R - v.m) ∧
    σ ≤ srChi (s.R - v.m) v.o (sr2LVisU loss)

theorem sr2LVisU_pos (loss : Option ℚ) : 0 < sr2LVisU loss := by
  unfold sr2LVisU; split <;> norm_num

theorem sr2LS_visible_sound {σ κ : ℚ} (hσ : 0 < σ) {s : Sr2Lists} {parent w d : ℚ}
    {v : Sr2Word} {loss : Option ℚ} (h : Sr2LOk σ κ (sr2LVisibleLog s parent w d v loss)) :
    Sr2VisibleOK σ κ s parent w d v loss := by
  have hu : sr2LVisU loss ≠ 0 := (sr2LVisU_pos loss).ne'
  have hU : (if loss.isNone = true then (1 : ℚ) else 1 / 2) = sr2LVisU loss := rfl
  unfold sr2LVisibleLog at h
  simp only [hU] at h
  have hret := h.right.guard (List.mem_cons_self ..)
  have hc1 := h.chi (m := s.R - v.m) (f := v.o) (t := sr2LVisU loss) (sh := 0) (by simp)
  have hc2 := h.chi (m := v.m) (f := v.f) (t := sr2LVisU loss) (sh := 0) (by simp)
  have hmid := h.left.right
  refine ⟨sr2LS_state_sound h.left.left.left, h.guard (tag := .visible) (by simp),
    h.guard (tag := .visible) (by simp), h.guard (tag := .visible) (by simp),
    h.guard (tag := .visible) (by simp), h.guard (tag := .visible) (by simp),
    h.guard (tag := .visible) (by simp), hc1.2.2.2.resolve_left hu, hc2.2.2.2.resolve_left hu, ?_, ?_, ?_, ?_⟩
  · cases hp : v.proj with
    | none =>
      simp only [hp] at hmid
      exact sr2LS_product_sound hσ (p := sr2LVisibleRec s w d v) (by
        simpa [sr2LVisibleRec, hp] using hmid)
    | some b =>
      simp only [hp] at hmid
      exact sr2LS_product_sound hσ (p := sr2LVisibleRec s w d v) (by
        simpa [sr2LVisibleRec, hp] using hmid.right)
  · intro b hb
    simp only [hb] at hmid
    have h0 := hmid.left
    have hr := h0.req (tag := .fullSection) (b := b.r == 1) (by simp)
    exact ⟨by simpa using hr, h0.guard (tag := .menu) (by simp), h0.guard (tag := .menu) (by simp),
      h0.guard (tag := .menu) (by simp), h0.guard (tag := .menu) (by simp),
      h0.guard (tag := .menu) (by simp)⟩
  · cases loss <;> exact hret
  · intro b hb
    simp only [hb] at hmid
    have h0 := hmid.left
    refine ⟨h0.guard (tag := .menu) (by simp), ?_, h0.guard (tag := .menu) (by simp)⟩
    have hg := h0.guard (tag := .menu) (v := 2 * Sr2ProductRec.alloc ⟨s, w, d, v.k, v.m, v.o, 0, 0,
      some ⟨s.R - v.m + v.o, v.o + b.y, v.o - b.extra, b.fan⟩, none⟩ - 33 / 10 * (s.R - v.m))
      (by simp)
    have he : (sr2LVisibleRec s w d v).alloc = Sr2ProductRec.alloc ⟨s, w, d, v.k, v.m, v.o, 0, 0,
        some ⟨s.R - v.m + v.o, v.o + b.y, v.o - b.extra, b.fan⟩, none⟩ := by
      simp [sr2LVisibleRec, hb]
    rw [he]; exact hg

/-! ## Terminals (`Proof.finish`) -/

/-- **Terminal soundness**: formula axes (`LC − W(L+C) ≥ σ` at both ends, so the dense price is
`L + C`) and the two terminal visible products, at `g = G` and `g = w`, each a last product at
order `w` with saving `(w + g)/2 − ℓ`. -/
structure Sr2FinishOK (σ κ : ℚ) (s : Sr2Lists) (w ell : ℚ) (term : Sr2Terminal) : Prop where
  axes : term = .formula → σ ≤ sr2LFormulaAxes s w ell s.G ∧ σ ≤ sr2LFormulaAxes s w ell w
  left : Sr2VisibleOK σ κ (s.child 0 0 s.G) w w ((w + s.G) / 2 - ell)
    (sr2LTerminalWords s w ell term).1 none
  right : Sr2VisibleOK σ κ (s.child 0 0 w) w w ((w + w) / 2 - ell)
    (sr2LTerminalWords s w ell term).2 none

theorem sr2LS_finish_sound {σ κ : ℚ} (hσ : 0 < σ) {s : Sr2Lists} {w ell : ℚ}
    {term : Sr2Terminal} (h : Sr2LOk σ κ (sr2LFinishLog s w ell term)) :
    Sr2FinishOK σ κ s w ell term := by
  unfold sr2LFinishLog at h
  refine ⟨fun ht => ?_, sr2LS_visible_sound hσ h.left.right, sr2LS_visible_sound hσ h.right⟩
  subst ht
  have h0 := h.left.left
  exact ⟨h0.guard (tag := .terminalAxes) (by simp), h0.guard (tag := .terminalAxes) (by simp)⟩

/-! ## Segments (`Proof.segment`) -/

/-- **Fixed segment** (concise §7 "Fixed"): the state, the grid `0 < u ≤ 1`, `G < mid < top < w`,
the word guards and `top − d − k ≥ σ`, the χ precondition, the fixed-only product, the `repeat`
requirement, and the three last products at `G, mid, top` with saving the fee line
`d + k + u(g − G) − χ(m, f, u)`, then `max(·, d + k)`, then `d + k`. -/
structure Sr2FixedOK (σ κ : ℚ) (s : Sr2Lists) (parent d : ℚ) (fw : Sr2FixedWord) : Prop where
  state : Sr2StateInv σ s parent fw.w d fw.k 0
  grid : 0 < fw.tilt ∧ fw.tilt ≤ 1 ∧ s.G < fw.mid ∧ fw.mid < fw.top ∧ fw.top < fw.w
  m_pos : σ ≤ fw.m
  f_pos : σ ≤ fw.f
  n_pos : σ ≤ s.R - fw.m
  room : σ ≤ s.B - fw.w - fw.k - fw.f
  top_gt : σ ≤ fw.top - d - fw.k
  chi : 0 < sr2LChiZ fw.m fw.f fw.tilt 0
  product : Sr2ProductOK σ κ ⟨s, fw.w, d, fw.k, fw.m, 0, 0, 0, none, none⟩
  rep : fw.rep = true → ∃ v, fw.last.getLast? = some v ∧ v.proj = none ∧ v.m < 1 / 3
  words : ∃ w0 w1 w2, sr2LFixedWords fw = [w0, w1, w2] ∧
    Sr2VisibleOK σ κ (s.child fw.k 0 s.G false) fw.w fw.w (sr2LFixedFee s d fw s.G + sr2Eps) w0
      none ∧
    Sr2VisibleOK σ κ (s.child fw.k 0 fw.mid false) fw.w fw.w
      (max (sr2LFixedFee s d fw fw.mid) (d + fw.k) + sr2Eps) w1 none ∧
    Sr2VisibleOK σ κ (s.child fw.k 0 fw.top false) fw.w fw.w (d + fw.k + sr2Eps) w2 none

/-- **Masked segment** (concise §7 "Masked"): the inner grid `G < 2b < top ≤ w`, the passing inner
affine log (the input of W17), `0 < a ≤ u, v ≤ 1`, the inner returns
`2(1−u)b + uG + gain_u − d ≥ σ` for both moments, and the two terminal last products at
`g = G` and `g = top` with saving `2(1−a)b + a g`. -/
structure Sr2MaskedOK (σ κ : ℚ) (s : Sr2Lists) (parent d : ℚ) (mw : Sr2MaskedWord)
    (inner : Sr2Inner) : Prop where
  prime : inner.prime = 17
  grid : s.G < 2 * mw.b ∧ 2 * mw.b < mw.top ∧ mw.top ≤ mw.w
  affine : Sr2LOk σ κ (sr2LAffineLog s parent mw.w d mw.aff inner.powers none)
  powers : 0 < inner.slope ∧ inner.slope ≤ inner.powers.1 ∧ inner.powers.1 ≤ 1 ∧
    inner.slope ≤ inner.powers.2 ∧ inner.powers.2 ≤ 1
  ret_main : σ ≤ 2 * (1 - inner.powers.1) * mw.b + inner.powers.1 * s.G +
    (sr2LGains mw.aff inner.powers).1 - d
  ret_pure : σ ≤ 2 * (1 - inner.powers.2) * mw.b + inner.powers.2 * s.G +
    (sr2LGains mw.aff inner.powers).2 - d
  term_left : Sr2VisibleOK σ κ (s.child mw.aff.y mw.aff.t s.G) mw.w
    (mw.terminal.1.order.getD mw.terminalOrder)
    (2 * (1 - inner.slope) * mw.b + inner.slope * s.G) mw.terminal.1 none
  term_right : Sr2VisibleOK σ κ (s.child mw.aff.y mw.aff.t mw.top) mw.w
    (mw.terminal.2.order.getD mw.terminalOrder)
    (2 * (1 - inner.slope) * mw.b + inner.slope * mw.top) mw.terminal.2 none

/-- Segment soundness by branch term. -/
def Sr2SegOK (σ κ : ℚ) (s : Sr2Lists) (parent d : ℚ) (term : Sr2Term) (word : Sr2SegWord)
    (inner : Sr2Inner) : Prop :=
  match term, word with
  | .last, .last w v => Sr2VisibleOK σ κ s parent w d v none
  | .visible, .visible w v ell terminal =>
    σ ≤ ell ∧ Sr2VisibleOK σ κ s parent w d v (some ell) ∧
      Sr2FinishOK σ κ (s.child v.k 0 s.G false) w ell terminal
  | .fixed, .fixed fw => Sr2FixedOK σ κ s parent d fw
  | .masked, .masked mw => Sr2MaskedOK σ κ s parent d mw inner
  | _, _ => False

theorem sr2LS_fixed_sound {σ κ : ℚ} (hσ : 0 < σ) {s : Sr2Lists} {parent d : ℚ}
    {fw : Sr2FixedWord} {inner : Sr2Inner}
    (h : Sr2LOk σ κ (sr2LSegmentLog s parent d .fixed (.fixed fw) inner)) :
    Sr2FixedOK σ κ s parent d fw := by
  simp only [sr2LSegmentLog] at h
  have hpts := h.right
  have hA := h.left.left.left.left
  have hrep := h.left.left.right
  have hshape := h.left.right
  have hst := hA.left
  have hg := hA.right
  have hgr := hg.req (tag := .fixedGrid)
    (b := decide (0 < fw.tilt) && decide (fw.tilt ≤ 1) && decide (s.G < fw.mid) &&
      decide (fw.mid < fw.top) && decide (fw.top < fw.w)) (by simp)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgr
  have hchi := hg.chi (m := fw.m) (f := fw.f) (t := fw.tilt) (sh := 0) (by simp)
  have hlen := hshape.req (tag := .shape) (b := (sr2LFixedWords fw).length == 3) (by simp)
  simp only [beq_iff_eq] at hlen
  refine ⟨sr2LS_state_sound hst, ⟨hgr.1.1.1.1, hgr.1.1.1.2, hgr.1.1.2, hgr.1.2, hgr.2⟩,
    hg.guard (tag := .fixed) (by simp), hg.guard (tag := .fixed) (by simp),
    hg.guard (tag := .fixed) (by simp), hg.guard (tag := .fixed) (by simp),
    hg.guard (tag := .fixed) (by simp),
    hchi.2.2.2.resolve_left (by linarith [hgr.1.1.1.1]),
    sr2LS_product_sound hσ h.left.left.left.right, fun hr => ?_, ?_⟩
  · simp only [hr, ite_true] at hrep
    have := hrep.req (List.mem_cons_self ..)
    revert this
    cases hl : fw.last.getLast? with
    | none => simp
    | some v =>
      intro hv
      simp only [sr2LHorizontalOk, Bool.and_eq_true, Option.isNone_iff_eq_none,
        decide_eq_true_eq] at hv
      exact ⟨v, rfl, hv⟩
  · obtain ⟨w0, w1, w2, hw⟩ := List.length_eq_three.mp hlen
    rw [hw] at hpts
    simp only [sr2LPointsLog, List.zip, List.zipWith, List.append_nil] at hpts
    exact ⟨w0, w1, w2, hw, sr2LS_visible_sound hσ hpts.left,
      sr2LS_visible_sound hσ hpts.right.left, sr2LS_visible_sound hσ hpts.right.right⟩

theorem sr2LS_masked_sound {σ κ : ℚ} (hσ : 0 < σ) {s : Sr2Lists} {parent d : ℚ}
    {mw : Sr2MaskedWord} {inner : Sr2Inner}
    (h : Sr2LOk σ κ (sr2LSegmentLog s parent d .masked (.masked mw) inner)) :
    Sr2MaskedOK σ κ s parent d mw inner := by
  simp only [sr2LSegmentLog] at h
  have h0 := h.left.left.left.left
  have h2 := h.left.left.right
  have hf := h0.req (tag := .field) (b := inner.prime == 17) (by simp)
  have hgr := h0.req (tag := .innerGrid)
    (b := decide (s.G < 2 * mw.b) && decide (2 * mw.b < mw.top) && decide (mw.top ≤ mw.w))
    (by simp)
  have hp1 := h2.req (tag := .innerPowers)
    (b := decide (0 < inner.slope) && decide (inner.slope ≤ inner.powers.1) &&
      decide (inner.powers.1 ≤ 1)) (by simp)
  have hp2 := h2.req (tag := .innerPowers)
    (b := decide (0 < inner.slope) && decide (inner.slope ≤ inner.powers.2) &&
      decide (inner.powers.2 ≤ 1)) (by simp)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf hgr hp1 hp2
  exact ⟨hf, ⟨hgr.1.1, hgr.1.2, hgr.2⟩, h.left.left.left.right,
    ⟨hp1.1.1, hp1.1.2, hp1.2, hp2.1.2, hp2.2⟩,
    h2.guard (tag := .innerReturn) (by simp), h2.guard (tag := .innerReturn) (by simp),
    sr2LS_visible_sound hσ h.left.right, sr2LS_visible_sound hσ h.right⟩

theorem sr2LS_segment_sound {σ κ : ℚ} (hσ : 0 < σ) {s : Sr2Lists} {parent d : ℚ}
    {term : Sr2Term} {word : Sr2SegWord} {inner : Sr2Inner}
    (h : Sr2LOk σ κ (sr2LSegmentLog s parent d term word inner)) :
    Sr2SegOK σ κ s parent d term word inner := by
  match term, word, h with
  | .last, .last w v, h => exact sr2LS_visible_sound hσ (by simpa [sr2LSegmentLog] using h)
  | .visible, .visible w v ell terminal, h =>
    simp only [sr2LSegmentLog] at h
    exact ⟨h.left.left.guard (tag := .loss) (by simp), sr2LS_visible_sound hσ h.left.right,
      sr2LS_finish_sound hσ h.right⟩
  | .fixed, .fixed fw, h => exact sr2LS_fixed_sound hσ h
  | .masked, .masked mw, h => exact sr2LS_masked_sound hσ h
  | .last, .visible .., h | .last, .fixed _, h | .last, .masked _, h
  | .visible, .last .., h | .visible, .fixed _, h | .visible, .masked _, h
  | .fixed, .last .., h | .fixed, .visible .., h | .fixed, .masked _, h
  | .masked, .last .., h | .masked, .visible .., h | .masked, .fixed _, h =>
    exact absurd (h.req (tag := .branch) (b := false) (by simp [sr2LSegmentLog])) (by decide)

/-! ## Turn anchors -/

/-- **Turn anchor soundness** (concise §7 "Turn families"). -/
structure Sr2TurnAnchorOK (σ κ : ℚ) (C : SrCert2) (pw : ℚ × ℚ) (branches : List Sr2Mode)
    (inner : Sr2Inner) (a : Sr2TurnAnchor) : Prop where
  hdr : 0 ≤ a.x ∧ a.x < 1 ∧ C.c * a.w < C.p
  /-- The anchor's affine product (state estimate, product, W17 moment input). -/
  affine : Sr2LOk σ κ (sr2LAffineLog (C.anchorState a.x) (C.p / C.c) a.w a.d a.aff pw none)
  powers : 0 < pw.1 ∧ pw.1 ≤ 1 ∧ 0 < pw.2 ∧ pw.2 ≤ 1
  /-- Turn returns `b_u + gain_u − d ≥ σ`. -/
  ret_main : σ ≤ a.base.1 + (sr2LGains a.aff pw).1 - a.d
  ret_pure : σ ≤ a.base.2 + (sr2LGains a.aff pw).2 - a.d
  knots0 : a.knots.head? = some 0
  top_le : a.knots.getLastD 0 ≤ a.w
  /-- Beyond the last knot the turn fee is paid by direct lookup (`top − fee(top) ≥ σ`). -/
  tail : σ ≤ a.knots.getLastD 0 - sr2LTurnFee a.base pw (a.knots.getLastD 0)
  shape : a.knots.length = branches.length + 1 ∧ branches.length = a.steps.length
  /-- Every segment `[l, r]`: `l < r` and both endpoint words, at the child state
  `s.child y t g swap` and saving `fee(g)`. -/
  segs : ∀ seg ∈ sr2LTurnSegs a branches, seg.1 < seg.2.1 ∧
    Sr2SegOK σ κ ((C.anchorState a.x).child a.aff.y a.aff.t seg.1 seg.2.2.1.swap) a.w
      (sr2LTurnFee a.base pw seg.1) seg.2.2.1.term seg.2.2.2.1 inner ∧
    Sr2SegOK σ κ ((C.anchorState a.x).child a.aff.y a.aff.t seg.2.1 seg.2.2.1.swap) a.w
      (sr2LTurnFee a.base pw seg.2.1) seg.2.2.1.term seg.2.2.2.2 inner

theorem sr2LS_segsLog_sound {σ κ : ℚ} (hσ : 0 < σ) (s : Sr2Lists) (row : Sr2TurnAnchor)
    (pw : ℚ × ℚ) (inner : Sr2Inner) :
    ∀ l, Sr2LOk σ κ (sr2LSegsLog s row pw inner l) → ∀ seg ∈ l, seg.1 < seg.2.1 ∧
      Sr2SegOK σ κ (s.child row.aff.y row.aff.t seg.1 seg.2.2.1.swap) row.w
        (sr2LTurnFee row.base pw seg.1) seg.2.2.1.term seg.2.2.2.1 inner ∧
      Sr2SegOK σ κ (s.child row.aff.y row.aff.t seg.2.1 seg.2.2.1.swap) row.w
        (sr2LTurnFee row.base pw seg.2.1) seg.2.2.1.term seg.2.2.2.2 inner
  | [], _, _, hm => absurd hm List.not_mem_nil
  | (l, r, mode, (w0, w1)) :: rest, h, seg, hm => by
    unfold sr2LSegsLog at h
    rcases List.mem_cons.1 hm with rfl | hm'
    · have hlr := h.left.left.left.req (tag := .turn) (b := decide (l < r)) (by simp)
      exact ⟨by simpa using hlr, sr2LS_segment_sound hσ h.left.left.right,
        sr2LS_segment_sound hσ h.left.right⟩
    · exact sr2LS_segsLog_sound hσ s row pw inner rest h.right seg hm'

theorem sr2LS_turnAnchor_sound {σ κ : ℚ} (hσ : 0 < σ) {C : SrCert2} {pw : ℚ × ℚ}
    {branches : List Sr2Mode} {inner : Sr2Inner} {a : Sr2TurnAnchor}
    (h : Sr2LOk σ κ (sr2LTurnAnchorLog C pw branches inner a)) :
    Sr2TurnAnchorOK σ κ C pw branches inner a := by
  unfold sr2LTurnAnchorLog sr2LAnchorHdr sr2LTurnLog at h
  have hh := h.left.req (tag := .anchor)
    (b := decide (0 ≤ a.x) && decide (a.x < 1) && decide (C.c * a.w < C.p)) (by simp)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  have ht := h.right
  have haff := ht.left.left
  have hmid := ht.left.right
  have hpow := haff.req (tag := .tiltPower)
    (b := decide (0 < pw.1) && decide (pw.1 ≤ 1) && decide (0 < pw.2) && decide (pw.2 ≤ 1))
    (by simp [sr2LAffineLog])
  have hgrid := hmid.req (tag := .turnGrid)
    (b := decide (a.knots.head? = some 0) && decide (a.knots.getLastD 0 ≤ a.w)) (by simp)
  have hshape := hmid.req (tag := .shape)
    (b := a.knots.length == branches.length + 1 && branches.length == a.steps.length) (by simp)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpow hgrid hshape
  exact ⟨⟨hh.1.1, hh.1.2, hh.2⟩, haff, ⟨hpow.1.1.1, hpow.1.1.2, hpow.1.2, hpow.2⟩,
    hmid.guard (tag := .turnReturn) (by simp), hmid.guard (tag := .turnReturn) (by simp),
    hgrid.1, hgrid.2, hmid.guard (tag := .turnTail) (by simp), hshape,
    sr2LS_segsLog_sound hσ _ a pw inner _ ht.right⟩

namespace Sr2TurnAnchorOK

variable {σ κ : ℚ} {C : SrCert2} {pw : ℚ × ℚ} {branches : List Sr2Mode} {inner : Sr2Inner}
  {a : Sr2TurnAnchor}


/-- The anchor state estimate. -/
theorem state (h : Sr2TurnAnchorOK σ κ C pw branches inner a) :
    Sr2StateInv σ (C.anchorState a.x) (C.p / C.c) a.w a.d a.aff.k a.aff.t := by
  have ha := h.affine
  unfold sr2LAffineLog at ha
  exact sr2LS_state_sound ha.left.left.left


end Sr2TurnAnchorOK

/-! ## The certificate's turn families -/

theorem sr2LS_cert_turn : ∀ f ∈ srCert2.families, ∀ pw branches inner a0 a1,
    f.kind = .turn pw branches inner a0 a1 →
      Sr2TurnAnchorOK sr2LSlack sr2LBillCap srCert2 pw branches inner a0 ∧
      Sr2TurnAnchorOK sr2LSlack sr2LBillCap srCert2 pw branches inner a1 := by
  intro f hf pw branches inner a0 a1 hk
  obtain ⟨h0, h1⟩ := srCert2_anchors_ok f hf
  rw [hk] at h0 h1
  exact ⟨sr2LS_turnAnchor_sound sr2LSlack_pos (sr2LOk_iff_all.2 h0),
    sr2LS_turnAnchor_sound sr2LSlack_pos (sr2LOk_iff_all.2 h1)⟩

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
# Shared-rows ledger soundness at 2.8532298: grouped and individual families (W3, `ModSr2LedgerSoundHigh`)

* `Sr2GridOK` (from `sr2LGridLog`): the nested caps (`ℓ`, `bound − k`, `w − X − r` all `≥ σ`), the
  capped terminal (`Sr2FinishOK` at the state with key cap `bound`: the padding lemma replaces the
  actual `k + k₃` by this upper bound, and `ordinaryWire` gives `k + k₃ + σ ≤ bound` at every
  vertex), the `repeat` requirement, the grid shape (`0 = g₀ < … < g_top = (w + X + r)/2`, slopes in
  `[0,1]`, last slope `0`), the χ preconditions of the score at every slope, the direct plateau
  `top − b_last ≥ σ` and every vertex (`Sr2GridRowsOK`): a visible product at the child
  `s.child k 0 g false r D` with saving the larger of the two incident lines;
* `sr2LS_gridGoal_ge_prev` / `_cur`: the goal at a vertex dominates both incident lines, so by
  `sr2LS_chord_cover` the interpolated vertex products pay the required line `b_u + u g` at every
  `g` of each segment, with `b_u = d + a − S(u) + 10⁻⁹` (`sr2LS_grid_intercept`);
* `Sr2HighAnchorOK` (from `sr2LHighAnchorLog`) and `sr2LS_cert_high`.
-/

namespace APSPResearch.Modular.SharedRows

/-- The vertices of a grid, recursively (mirrors `sr2LGridRowsLog`). -/
def Sr2GridRowsOK (σ κ : ℚ) (s : Sr2Lists) (w k share cut ell cap : ℚ) :
    Option (ℚ × ℚ) → List Sr2Vertex → List (ℚ × ℚ) → Prop
  | _, [], _ => True
  | prev, v :: vs, lines =>
    Sr2VisibleOK σ κ (s.child k 0 v.g false share cut) w w (sr2LGridGoal v.g prev lines.head?)
      v.word (some ell) ∧ σ ≤ cap - k - v.word.k ∧
    Sr2GridRowsOK σ κ s w k share cut ell cap lines.head? vs lines.tail

theorem sr2LS_gridRows_sound {σ κ : ℚ} (hσ : 0 < σ) (s : Sr2Lists) (w k share cut ell cap : ℚ) :
    ∀ (prev : Option (ℚ × ℚ)) (vs : List Sr2Vertex) (lines : List (ℚ × ℚ)),
      Sr2LOk σ κ (sr2LGridRowsLog s w k share cut ell cap prev vs lines) →
      Sr2GridRowsOK σ κ s w k share cut ell cap prev vs lines
  | _, [], _, _ => trivial
  | prev, v :: vs, lines, h => by
    unfold sr2LGridRowsLog at h
    exact ⟨sr2LS_visible_sound hσ h.left.left,
      h.left.right.guard (tag := .ordinaryWire) (List.mem_cons_self ..),
      sr2LS_gridRows_sound hσ s w k share cut ell cap _ vs _ h.right⟩

/-- The goal at a vertex dominates the previous line. -/
theorem sr2LS_gridGoal_ge_prev (g : ℚ) (p : ℚ × ℚ) (c : Option (ℚ × ℚ)) :
    p.1 + g * p.2 ≤ sr2LGridGoal g (some p) c := by
  cases c <;> simp [sr2LGridGoal]

/-- The goal at a vertex dominates the current line. -/
theorem sr2LS_gridGoal_ge_cur (g : ℚ) (p : Option (ℚ × ℚ)) (c : ℚ × ℚ) :
    c.1 + g * c.2 ≤ sr2LGridGoal g p (some c) := by
  cases p <;> simp [sr2LGridGoal]


/-- χ preconditions of a nested score at a positive slope. -/
def Sr2ScoreOK (sc : Sr2Score) (u : ℚ) : Prop :=
  0 < sc.m ∧ 0 < sc.f ∧ 0 ≤ sc.sh ∧ 0 < sr2LChiZ sc.m sc.f u sc.sh ∧
    (sc.hasO = true → 0 < sc.n ∧ 0 < sc.o ∧ 0 ≤ sc.osh ∧ 0 < sr2LChiZ sc.n sc.o u sc.osh)

theorem sr2LS_score_sound {σ κ : ℚ} {sc : Sr2Score} {u : ℚ} (hu : u ≠ 0)
    (h : Sr2LOk σ κ (sc.log u)) : Sr2ScoreOK sc u := by
  unfold Sr2Score.log at h
  have h1 := h.left.chi (List.mem_cons_self ..)
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.resolve_left hu, fun ho => ?_⟩
  have h2 := h.right
  simp only [ho, ite_true] at h2
  have := h2.chi (List.mem_cons_self ..)
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.resolve_left hu⟩

/-- **Grid soundness** (concise §7 "Last two families", "Terminal products"). -/
structure Sr2GridOK (σ κ : ℚ) (s : Sr2Lists) (w d : ℚ) (br : Sr2Branch)
    (k share cut penalty : ℚ) (score : Sr2Score) : Prop where
  ell_pos : σ ≤ br.ell
  cap_gt : σ ≤ br.bound - k
  top_pos : σ ≤ w - s.X - share
  finish : Sr2FinishOK σ κ (s.child br.bound 0 0 false share cut) w br.ell br.terminal
  rep : br.rep = true → ∃ v, br.vertices.getLast? = some v ∧ v.word.proj = none ∧ v.word.m < 1 / 3
  shape : 2 ≤ (sr2LGridRows br ((w + s.X + share) / 2)).length ∧
    ((sr2LGridRows br ((w + s.X + share) / 2)).map (·.g)).head? = some 0 ∧
    ((sr2LGridRows br ((w + s.X + share) / 2)).map (·.g)).getLast? =
      some ((w + s.X + share) / 2) ∧
    ((sr2LGridRows br ((w + s.X + share) / 2)).dropLast.map (·.t)).getLast? = some 0 ∧
    sr2LStrictInc ((sr2LGridRows br ((w + s.X + share) / 2)).map (·.g)) = true ∧
    ∀ u ∈ (sr2LGridRows br ((w + s.X + share) / 2)).dropLast.map (·.t), 0 ≤ u ∧ u ≤ 1
  /-- χ preconditions at every slope (and at slope `0` the score is `0`). -/
  chi : ∀ u ∈ (sr2LGridRows br ((w + s.X + share) / 2)).dropLast.map (·.t), u ≠ 0 →
    Sr2ScoreOK score u
  /-- Direct plateau: the last (horizontal) line is below `top`. -/
  plateau : σ ≤ (w + s.X + share) / 2 -
    (((sr2LGridRows br ((w + s.X + share) / 2)).dropLast.map (·.t)).map
      fun u => d + penalty - score.eval u + sr2Eps).getLastD 0
  rows : Sr2GridRowsOK σ κ s w k share cut br.ell br.bound none
    (sr2LGridRows br ((w + s.X + share) / 2))
    (List.zip (((sr2LGridRows br ((w + s.X + share) / 2)).dropLast.map (·.t)).map
      fun u => d + penalty - score.eval u + sr2Eps)
      ((sr2LGridRows br ((w + s.X + share) / 2)).dropLast.map (·.t)))

theorem sr2LS_grid_sound {σ κ : ℚ} (hσ : 0 < σ) {s : Sr2Lists} {w d : ℚ} {br : Sr2Branch}
    {k share cut penalty : ℚ} {score : Sr2Score}
    (h : Sr2LOk σ κ (sr2LGridLog s w d br k share cut penalty score)) :
    Sr2GridOK σ κ s w d br k share cut penalty score := by
  unfold sr2LGridLog at h
  have h6 := h.right
  have h5 := h.left.right
  have h4 := h.left.left.right
  have h3 := h.left.left.left.right
  have h2 := h.left.left.left.left.right
  have h1 := h.left.left.left.left.left
  have hcap := h1.left
  have hrep := h2
  refine ⟨hcap.guard (tag := .nestedCap) (List.mem_cons_self ..),
    hcap.guard (tag := .nestedCap) (by simp), hcap.guard (tag := .nestedCap) (by simp),
    sr2LS_finish_sound hσ h1.right, fun hr => ?_, ?_, fun u hu hu0 => ?_,
    h5.guard (List.mem_cons_self ..), sr2LS_gridRows_sound hσ _ _ _ _ _ _ _ _ _ _ h6⟩
  · simp only [hr, ite_true] at hrep
    have := hrep.req (List.mem_cons_self ..)
    revert this
    cases hl : br.vertices.getLast? with
    | none => simp
    | some v =>
      intro hv
      simp only [sr2LHorizontalOk, Bool.and_eq_true, Option.isNone_iff_eq_none,
        decide_eq_true_eq] at hv
      exact ⟨v, rfl, hv⟩
  · have := h3.req (List.mem_cons_self ..)
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
    obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := this
    exact ⟨a1, a2, a3, a4, a5, fun u hu => by simpa using a6 u hu⟩
  · have hm : Sr2LOk σ κ (score.log u) := fun e he => h4 e (List.mem_flatMap.2 ⟨u, hu, he⟩)
    exact sr2LS_score_sound hu0 hm

/-! ## High anchors -/

/-- **Grouped / individual anchor soundness** (concise §4 "Families", §7 "Last two families"). -/
structure Sr2HighAnchorOK (σ κ : ℚ) (C : SrCert2) (grouped : Bool) (row : Sr2HighAnchor) :
    Prop where
  hdr : 0 ≤ row.x ∧ row.x < 1 ∧ C.c * row.w < C.p
  state : Sr2StateInv σ (C.anchorState row.x) (C.p / C.c) row.w row.d row.k 0
  family : if grouped then 0 < row.h ∧ 0 < row.S else row.h = 0 ∧ row.S = 0
  innerChunk : (row.chunks.1 = 0 ∧ row.chunks.2.2.1 = 0) ∨
    (0 < row.chunks.1 ∧ row.chunks.1 < row.S ∧ 0 < row.chunks.2.2.1 ∧ row.chunks.2.2.1 < row.h)
  outerChunk : (row.chunks.2.1 = 0 ∧ row.chunks.2.2.2 = 0) ∨
    (0 < row.chunks.2.1 ∧ 0 < row.chunks.2.2.2 ∧ row.chunks.2.2.2 < row.k - row.h)
  env_kh : σ ≤ row.k - row.h
  env_m : σ ≤ row.m
  env_f : σ ≤ row.f
  env_n : σ ≤ (C.anchorState row.x).R - row.m
  env_room : σ ≤ (C.anchorState row.x).B - row.w - row.k - (row.S - row.chunks.1) - row.f -
    (row.chunks.1 + row.chunks.2.1)
  /-- The envelope product (gate `r = L`, `m_U = o + yi + yf`, `d_U = o`). -/
  product : Sr2ProductOK σ κ ⟨C.anchorState row.x, row.w, row.d, row.k, row.m,
    row.chunks.1 + row.chunks.2.1, 0, 0,
    (match row.sec with
      | some sc => if row.chunks.1 + row.chunks.2.1 = 0 then none else
          some ⟨(C.anchorState row.x).R - row.m + (row.chunks.1 + row.chunks.2.1),
            row.chunks.1 + row.chunks.2.1 + row.chunks.2.2.1 + row.chunks.2.2.2,
            row.chunks.1 + row.chunks.2.1, sc.fan⟩
      | none => none), none⟩
  inside : grouped = true → ∃ br, row.inside = some br ∧
    Sr2GridOK σ κ (C.anchorState row.x) row.w row.d br row.k 0 0 row.h
      (row.insideScore (C.anchorState row.x))
  outside : Sr2GridOK σ κ (C.anchorState row.x) row.w row.d row.outside row.k row.h row.S row.k
    (row.outsideScore (C.anchorState row.x))
  /-- Row margin over the crossing caps (`m + o_i`, `m + o_f`). -/
  env_r : σ ≤ (C.anchorState row.x).R - row.m - (row.chunks.1 + row.chunks.2.1)

theorem sr2LS_highAnchor_sound {σ κ : ℚ} (hσ : 0 < σ) {C : SrCert2} {grouped : Bool}
    {row : Sr2HighAnchor} (h : Sr2LOk σ κ (sr2LHighAnchorLog C grouped row)) :
    Sr2HighAnchorOK σ κ C grouped row := by
  unfold sr2LHighAnchorLog sr2LAnchorHdr sr2LHighLog at h
  have hh := h.left.req (List.mem_cons_self ..)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  have ht := h.right
  rcases hc : row.chunks with ⟨oi, of, yi, yf⟩
  simp only [hc] at ht ⊢
  have hA := ht.left.left.left
  have hP := ht.left.left.right
  have hI := ht.left.right
  have hO := ht.right
  have hfam := hA.right.req (List.mem_cons_self ..)
  have hic := hA.right.req (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hoc := hA.right.req (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  refine ⟨⟨hh.1.1, hh.1.2, hh.2⟩, sr2LS_state_sound hA.left, ?_, ?_, ?_,
    hA.right.guard (tag := .envelope) (by simp), hA.right.guard (tag := .envelope) (by simp),
    hA.right.guard (tag := .envelope) (by simp), hA.right.guard (tag := .envelope) (by simp),
    ?_, ?_, fun hg => ?_, sr2LS_grid_sound hσ hO, ?_⟩
  · cases grouped <;> simpa using hfam
  · simp only [hc]; simpa [Bool.or_eq_true, Bool.and_eq_true, and_assoc] using hic
  · simp only [hc]; simpa [Bool.or_eq_true, Bool.and_eq_true, and_assoc] using hoc
  · simp only [hc]; exact hA.right.guard (tag := .envelope) (by simp)
  · simp only [hc]; exact sr2LS_product_sound hσ hP
  · subst hg
    simp only [ite_true] at hI
    cases hin : row.inside with
    | none => simp only [hin] at hI; exact absurd (hI.req (List.mem_cons_self ..)) (by decide)
    | some br =>
      simp only [hin] at hI
      exact ⟨br, rfl, sr2LS_grid_sound hσ hI⟩
  · simp only [hc]; exact hA.right.guard (tag := .envelope) (by simp)

theorem sr2LS_cert_high : ∀ f ∈ srCert2.families,
    (∀ a0 a1, f.kind = .grouped a0 a1 →
      Sr2HighAnchorOK sr2LSlack sr2LBillCap srCert2 true a0 ∧
      Sr2HighAnchorOK sr2LSlack sr2LBillCap srCert2 true a1) ∧
    (∀ a0 a1, f.kind = .individual a0 a1 →
      Sr2HighAnchorOK sr2LSlack sr2LBillCap srCert2 false a0 ∧
      Sr2HighAnchorOK sr2LSlack sr2LBillCap srCert2 false a1) := by
  intro f hf
  obtain ⟨h0, h1⟩ := srCert2_anchors_ok f hf
  refine ⟨fun a0 a1 hk => ?_, fun a0 a1 hk => ?_⟩ <;> rw [hk] at h0 h1 <;>
    exact ⟨sr2LS_highAnchor_sound sr2LSlack_pos (sr2LOk_iff_all.2 h0),
      sr2LS_highAnchor_sound sr2LSlack_pos (sr2LOk_iff_all.2 h1)⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: the generic step C3, definitions (`ModSr2StepDefs`)

**Chain of contracts** (all uniform over the parameter family `S : Sr2NodeSpec`, args
`[...] ++ es`, `xs = es.map (srExchRate N)`):

```
SrNodeRate2 S        node: mask, any order ≤ 16 N^w                          (given)
 ⇐ Sr2BandRate S     unmasked, tight order, every read degree ≤ Kd           (S1a: adapter, histogram, bands)
 ⇐ Sr2CapRate S      unmasked, tight order, ≤ Kc ≈ N^{B−w+η} sols per read  (S1b: groups, offsets, registration)
 ⇐ Sr2TallyRate S    bucket marks (count, name sum) per (read, pool)         (S1c: recovery loop + probes)
 ⇐ Sr2LayCore        product (raw = own + foreign) + tuple system           (S3: one layout per kind, W16)
   + Sr2CorrRate     subtract the foreign marks via the kids                 (S2a: batching, adapter, kids, expansion)
                                                                             (S2b: compose the two)
```

* **Blocks and mixtures.** A layout spec `Sr2LaySpec` is a mixture of finitely many *blocks*
  (anchor × segment-endpoint records), each checked by its own ledger log (`Sr2BlockOK`, i.e. a
  passing W1 log, which gives `Sr2ProductOK`/`Sr2StateInv` of the block via W3), with weights
  `lam xs` (concise §7 "One rule for interpolation"). The mixed product is priced per block
  (`Sr2ProdLin.mix`); a mixed record never needs `Sr2ProductOK`.
* **Populations.** Each block lists its populations of foreign tuples (`Sr2PopVal`: the widths
  `y t r D` of (3) and power alternatives `(u, gain = S(u) − a)`, concise §5). The step data
  (`Sr2StepData`) adds the required intercepts `b` (6) and a *route* sending a tuple with crossing
  counts `σs` (one per block) to a kid, its parameters and its orientation.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Layout kinds, block records, populations -/

/-- The six layout kinds of W16. -/
inductive Sr2LayKind where
  | affine | visible | menu | fixed | nested | terminal
deriving DecidableEq, Repr

/-- The ledger record of one block of a product layout. -/
inductive Sr2LayRec where
  /-- Affine (masked prime-17) layout with `(main, pure)` powers (`sr2LAffineLog`). -/
  | affine (a : Sr2Affine) (pw : ℚ × ℚ)
  /-- Visible word (`sr2LVisibleLog`); `loss = none` for a last product (`u = 1`), else `u = 1/2`.
  With `v.proj = some _` this is the **menu** kind. -/
  | visible (v : Sr2Word) (loss : Option ℚ)
  /-- Fixed-only visible word with its tilt/mid/top grid (`sr2LSegmentLog .fixed`). -/
  | fixed (fw : Sr2FixedWord)
  /-- Nested family permutations of a grouped / individual anchor (`sr2LHighLog`). -/
  | nested (pc : ℚ) (row : Sr2HighAnchor) (grouped : Bool)
  /-- Terminal (transposed last) product of `Proof.finish s0 w ell term` at the left (`g = G`) or
  right (`g = w`) endpoint (`sr2LFinishLog`). -/
  | terminal (s0 : Sr2Lists) (ell : ℚ) (term : Sr2Terminal) (right : Bool)
deriving DecidableEq, Repr

/-- The kind of a block record. -/
def Sr2LayRec.kind : Sr2LayRec → Sr2LayKind
  | .affine _ _ => .affine
  | .visible v _ => if v.proj.isSome then .menu else .visible
  | .fixed _ => .fixed
  | .nested _ _ _ => .nested
  | .terminal _ _ _ _ => .terminal

/-- One block: the product state, parent order, order, saving and ledger record. -/
structure Sr2Block where
  s : Sr2Lists
  parent : ℚ
  w : ℚ
  d : ℚ
  lrec : Sr2LayRec
deriving DecidableEq, Repr

/-- The endpoint word of a terminal block. -/
def sr2stTermWord (s0 : Sr2Lists) (w ell : ℚ) (term : Sr2Terminal) (right : Bool) : Sr2Word :=
  if right then (sr2LTerminalWords s0 w ell term).2 else (sr2LTerminalWords s0 w ell term).1

/-- **Ledger check of a block** at `σ = sr2LSlack`, `κ = sr2LBillCap`: the block's W1 log passes
(and the block's fields are the ones the log was run on). -/
def Sr2BlockOK (b : Sr2Block) : Prop :=
  match b.lrec with
  | .affine a pw => Sr2LOk sr2LSlack sr2LBillCap (sr2LAffineLog b.s b.parent b.w b.d a pw none)
  | .visible v loss => Sr2LOk sr2LSlack sr2LBillCap (sr2LVisibleLog b.s b.parent b.w b.d v loss)
  | .fixed fw => b.w = fw.w ∧
      Sr2LOk sr2LSlack sr2LBillCap (sr2LSegmentLog b.s b.parent b.d .fixed (.fixed fw) ⟨17, 0, (0, 0)⟩)
  | .nested pc row grouped => b.parent = pc ∧ b.w = row.w ∧ b.d = row.d ∧
      Sr2LOk sr2LSlack sr2LBillCap (sr2LHighLog pc b.s row grouped)
  | .terminal s0 ell term right =>
      let g := if right then b.w else s0.G
      term = .formula ∧ b.s = s0.child 0 0 g ∧ b.parent = b.w ∧ b.d = (b.w + g) / 2 - ell ∧
      Sr2LOk sr2LSlack sr2LBillCap (sr2LFinishLog s0 b.w ell term)

/-- The W1 ledger log of a block (the log `Sr2BlockOK` requires to pass). -/
def sr2stBlockLog (b : Sr2Block) : List Sr2Entry :=
  match b.lrec with
  | .affine a pw => sr2LAffineLog b.s b.parent b.w b.d a pw none
  | .visible v loss => sr2LVisibleLog b.s b.parent b.w b.d v loss
  | .fixed fw => sr2LSegmentLog b.s b.parent b.d .fixed (.fixed fw) ⟨17, 0, (0, 0)⟩
  | .nested pc row grouped => sr2LHighLog pc b.s row grouped
  | .terminal s0 ell term _ => sr2LFinishLog s0 b.w ell term

/-- **Sparse gates of a block are priced**: every sparse product of the block's ledger log with a
gate passes the six-cone price test (`Sr2PriceOK`). Discharged by the family trees from the
certificate, via the six-cone bridge or the cap bridge (W23). -/
def Sr2laGateOK (b : Sr2Block) : Prop :=
  ∀ p ∈ sr2LProducts (sr2stBlockLog b), p.isDense = false → ∀ g, p.gate = some g →
    Sr2PriceOK (p.axes g)

/-- A power alternative of a population: power `u` and gain `S(u) − a` (concise §5). -/
structure Sr2Alt where
  u : ℚ
  gain : ℚ
deriving DecidableEq, Repr

/-- A population of foreign tuples at one block: the widths of the child state (3)
`(R − t − σ, A + r, B − y − D, X + r, G + σ)` (= `Sr2Lists.child y t g swap r D`) and its power
alternatives. A tuple may be charged to any one alternative; every alternative must return (6). -/
structure Sr2PopVal where
  y : ℚ
  t : ℚ
  r : ℚ
  D : ℚ
  alts : List Sr2Alt
deriving DecidableEq, Repr

/-- Default population (used by `getD`). -/
def sr2stPop0 : Sr2PopVal := ⟨0, 0, 0, 0, []⟩

/-- Visible gain `χ(m, f, u) + χ(R − m, o, u) − k` (`sr2LVisibleLog`). -/
def sr2stVisGain (s : Sr2Lists) (v : Sr2Word) (u : ℚ) : ℚ :=
  srChi v.m v.f u + srChi (s.R - v.m) v.o u - v.k

/-- Slopes of a nested grid branch (`sr2LGridLog`). -/
def sr2stGridSlopes (br : Sr2Branch) (top : ℚ) : List ℚ :=
  (sr2LGridRows br top).dropLast.map (·.t)

/-- **Populations of a block** (concise §4–§7, the formulas of the W1 checker):
* affine: main `(y, t, 0, 0; u, gain_main)` and pure `(y, t, 0, 0; v, gain_pure)` (`sr2LGains`);
* visible / menu / terminal: one population `(k, 0, 0, 0; u, χ + χ − k)`, `u = 1` (last) or `1/2`;
* fixed: one population `(k, 0, 0, 0)` with the tilted `(tilt, χ − k)` and horizontal `(0, −k)`
  alternatives;
* nested: inside (grouped only) `(k, 0, 0, 0)` at the inside slopes with penalty `h`, and outside
  `(k, 0, h, S)` at the outside slopes with penalty `k` (grid children `s.child k 0 g false h S`). -/
def sr2stBlockPops (b : Sr2Block) : List Sr2PopVal :=
  match b.lrec with
  | .affine a pw =>
      [⟨a.y, a.t, 0, 0, [⟨pw.1, (sr2LGains a pw).1⟩]⟩, ⟨a.y, a.t, 0, 0, [⟨pw.2, (sr2LGains a pw).2⟩]⟩]
  | .visible v loss =>
      let u : ℚ := if loss.isNone then 1 else 1 / 2
      [⟨v.k, 0, 0, 0, [⟨u, sr2stVisGain b.s v u⟩]⟩]
  | .fixed fw =>
      [⟨fw.k, 0, 0, 0, [⟨fw.tilt, srChi fw.m fw.f fw.tilt - fw.k⟩, ⟨0, -fw.k⟩]⟩]
  | .nested _ row grouped =>
      let out : Sr2PopVal := ⟨row.k, 0, row.h, row.S,
        (sr2stGridSlopes row.outside ((b.w + b.s.X + row.h) / 2)).map fun u =>
          ⟨u, (row.outsideScore b.s).eval u - row.k⟩⟩
      match grouped, row.inside with
      | true, some br =>
          [⟨row.k, 0, 0, 0, (sr2stGridSlopes br ((b.w + b.s.X) / 2)).map fun u =>
            ⟨u, (row.insideScore b.s).eval u - row.h⟩⟩, out]
      | _, _ => [out]
  | .terminal s0 ell term right =>
      let v := sr2stTermWord s0 b.w ell term right
      [⟨v.k, 0, 0, 0, [⟨1, sr2stVisGain b.s v 1⟩]⟩]

/-- Key (sharing) rate `k` of a block: each donor has at most `N^k` possible receivers. -/
def sr2stBlockK (b : Sr2Block) : ℚ :=
  match b.lrec with
  | .affine a _ => a.k
  | .visible v _ => v.k
  | .fixed fw => fw.k
  | .nested _ row _ => row.k
  | .terminal s0 ell term right => (sr2stTermWord s0 b.w ell term right).k

/-! ## 2. Layout specs (mixtures of blocks) -/

/-- **Layout spec of a step node** (the W16 interface): `nb` blocks with weights `lam xs`, all
of kind `kind`; `np` populations with `na p` alternatives each (the same shape in every block). -/
structure Sr2LaySpec where
  kind : Sr2LayKind
  nb : ℕ
  lam : List ℚ → Fin nb → ℚ
  blk : Fin nb → Sr2Block
  np : ℕ
  na : ℕ → ℕ
  /-- Alternative selector: combination `α` of population `p` uses alternative `sel p α j` of block `j`
  (diagonal layouts: `sel := fun _ α _ => α`). -/
  sel : ℕ → ℕ → Fin nb → ℕ

namespace Sr2LaySpec

variable (L : Sr2LaySpec)

/-- Weighted mixture `Σ_j λ_j f_j`. -/
def mix (xs : List ℚ) (f : Fin L.nb → ℚ) : ℚ := ∑ j, L.lam xs j * f j

/-- Population `p` of block `j`. -/
def pop (j : Fin L.nb) (p : ℕ) : Sr2PopVal := (sr2stBlockPops (L.blk j)).getD p sr2stPop0

/-- Alternative `α` of population `p` at block `j`. -/
def alt (j : Fin L.nb) (p α : ℕ) : Sr2Alt := (L.pop j p).alts.getD (L.sel p α j) ⟨0, 0⟩

/-- Mixed state `Σ λ_j s_j`. -/
def st (xs : List ℚ) : Sr2Lists :=
  ⟨L.mix xs (fun j => (L.blk j).s.R), L.mix xs (fun j => (L.blk j).s.A),
    L.mix xs (fun j => (L.blk j).s.B), L.mix xs (fun j => (L.blk j).s.X),
    L.mix xs (fun j => (L.blk j).s.G)⟩

/-- Mixed key rate. -/
def k (xs : List ℚ) : ℚ := L.mix xs (fun j => sr2stBlockK (L.blk j))

/-- Mixed gain of alternative `α` of population `p`. -/
def gain (p α : ℕ) (xs : List ℚ) : ℚ := L.mix xs (fun j => (L.alt j p α).gain)

/-- Blockwise powers against the crossing counts: `Σ_j u_{j,α} · σ_j / log N`. -/
def usig (N : ℕ) (p α : ℕ) (σs : List ℕ) : ℚ :=
  ∑ j : Fin L.nb, (L.alt j p α).u * srExchRate N (σs.getD j 0)

end Sr2LaySpec

/-- **Crossing cap of a block** (per block, rate units): the most a child's `G` can grow over the
block's by section crossings. Visible / menu / terminal word `(m, f, o)`: `min(m, f)` fixed plus
`min(R − m, o)` omitted (if `o ≠ 0`); fixed: `min(m, f)`; affine: the fixed and omitted source
rates; nested: the larger of the inside `min(m, S − o_i) + min(R − m, o_i)` and outside
`min(m, f) + min(R − m, o_f)` crossings (`chunks = (o_i, o_f, y_i, y_f)`). -/
def sr2stCrossCap (b : Sr2Block) : ℚ :=
  match b.lrec with
  | .visible v _ => min v.m v.f + (if v.o = 0 then 0 else min (b.s.R - v.m) v.o)
  | .terminal s0 ell term right =>
      min (sr2stTermWord s0 b.w ell term right).m (sr2stTermWord s0 b.w ell term right).f +
        (if (sr2stTermWord s0 b.w ell term right).o = 0 then 0
          else min (b.s.R - (sr2stTermWord s0 b.w ell term right).m)
            (sr2stTermWord s0 b.w ell term right).o)
  | .fixed fw => min fw.m fw.f
  | .affine a pw => (sr2LEvalF a pw.1).source + (sr2LEvalO a pw.1 pw.2).source
  | .nested _ row _ =>
      max (min row.m (row.S - row.chunks.1) + min (b.s.R - row.m) row.chunks.1)
        (min row.m row.f + min (b.s.R - row.m) row.chunks.2.1)

/-- **Validity of a layout spec for the node family `S`**: at least one block, all blocks of the
spec's kind and checked by the ledger, equal population shapes, and at every served parameter the
weights form a convex combination whose state and order are `S`'s, with `S`'s saving at most
the mixed saving; crossings bounded by `sr2stCrossCap`. -/
structure Sr2LaySpecOK (S : Sr2NodeSpec) (L : Sr2LaySpec) : Prop where
  nb_pos : 0 < L.nb
  /-- All blocks have the spec's kind; a menu spec may also mix unprojected visible blocks
  (degenerate menu blocks, concise §7: grid children of families 5–6). -/
  kind : ∀ j, (L.blk j).lrec.kind = L.kind ∨
    (L.kind = .menu ∧ (L.blk j).lrec.kind = .visible)
  blk : ∀ j, Sr2BlockOK (L.blk j)
  gate : ∀ j, Sr2laGateOK (L.blk j)
  np : ∀ j, (sr2stBlockPops (L.blk j)).length = L.np
  na : ∀ j, ∀ p < L.np, ∀ α < L.na p, L.sel p α j < (L.pop j p).alts.length
  lam_nonneg : ∀ xs, S.dom xs → ∀ j, 0 ≤ L.lam xs j
  lam_sum : ∀ xs, S.dom xs → ∑ j, L.lam xs j = 1
  st : ∀ xs, S.dom xs → S.st xs = L.st xs
  w : ∀ xs, S.dom xs → S.w xs = L.mix xs (fun j => (L.blk j).w)
  d : ∀ xs, S.dom xs → S.d xs ≤ L.mix xs (fun j => (L.blk j).d)
  /-- Crossings keep the child's `G` below its `A`, with slack (bit rounding at finite `N`). -/
  cross : ∀ j, (L.blk j).s.G + sr2stCrossCap (L.blk j) + sr2LSlack ≤ (L.blk j).s.A

/-- The child state (3) of a population-`p` tuple with crossing counts `σs`, orientation `sw`:
`(S.st xs).child y t (G + Σσ/log N) sw r D` with mixed widths. -/
def sr2stChild (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es σs : List ℕ) (p : ℕ) (sw : Bool) :
    Sr2Lists :=
  let xs := es.map (srExchRate N)
  let s := S.st xs
  s.child (L.mix xs fun j => (L.pop j p).y) (L.mix xs fun j => (L.pop j p).t)
    (s.G + srExchRate N σs.sum) sw (L.mix xs fun j => (L.pop j p).r) (L.mix xs fun j => (L.pop j p).D)

/-- Setup estimate of a step (concise §6), with the layout's mixed key rate. -/
def Sr2StepSetup (S : Sr2NodeSpec) (L : Sr2LaySpec) : Prop :=
  ∀ xs, S.dom xs → ∃ parent t : ℚ, 0 ≤ t ∧
    Sr2StateInv sr2LSlack (S.st xs) parent (S.w xs) (S.d xs) (L.k xs) t

/-- Uniform bound on the rates of a node (every node is a subinstance of the `N^3` problem):
`F = R + A + B ≤ 3`. Polylog loop counts in the lower contracts multiply by `R + A + 2`. -/
def Sr2StepFBound (S : Sr2NodeSpec) : Prop := ∀ xs, S.dom xs → sr2fsF (S.st xs) ≤ 3

/-! ## 3. Routes -/

/-- A route: scale `L = max 1 (log₂ N)`, population, parent parameters, crossing counts ↦ kid, kid
parameters, orientation (`true` = transpose the child). The scale is needed: a crossing rate
`σ / L` moves across knots as `N` varies. -/
abbrev Sr2Route (n : ℕ) := ℕ → ℕ → List ℕ → List ℕ → Fin n × List ℕ × Bool

/-- Padding cost of serving a child state `c` by a kid state `k` (the padding lemma, concise §2):
the excess of the child over the kid in `R`, in `A` or the name rate `A − X`, and in `B` or the
name rate `B − G`. It is `0` when the kid dominates the child. -/
def sr2stPad (c k : Sr2Lists) : ℚ :=
  max 0 (c.R - k.R) + max (max 0 (c.A - k.A)) ((c.A - c.X) - (k.A - k.X)) +
    max (max 0 (c.B - k.B)) ((c.B - c.G) - (k.B - k.G))

theorem sr2stPad_nonneg (c k : Sr2Lists) : 0 ≤ sr2stPad c k :=
  add_nonneg (add_nonneg (le_max_left _ _) (le_max_of_le_left (le_max_left _ _)))
    (le_max_of_le_left (le_max_left _ _))

/-- Room of a kid (concise §6, "row records and table sizes below `F − d`"). -/
def Sr2KidRoom (s : Sr2Lists) (d : ℚ) : Prop :=
  0 ≤ d ∧ d ≤ s.A ∧ d ≤ s.B ∧ d ≤ s.A + s.G ∧ d ≤ s.R + s.X + s.G

/-- **Route soundness** (concise §3 (4), (6)): for every served parameter, population `p` and
crossing counts (one per block) with a nonnegative child row rate and child `G ≤ B, A` (crossings
are bounded by section sizes; `Sr2TupOK.child_G`), the routed kid serves the kid
parameters, has a nonnegative row rate, runs at an order at most the parent's, and for some
alternative `α` its effective saving `d_kid − (F_kid − F_child) − pad(child, kid)` (the child in
the routed orientation; `sr2stPad`) is at least `b p α + Σ u σ`; if its order is below the
parent's that requirement is at most its order (reduced expansions, `d_c ≤ log_N q_c`). -/
def Sr2RouteOK (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ) {n : ℕ}
    (kids : Fin n → Sr2NodeSpec) (route : Sr2Route n) : Prop :=
  ∀ (N : ℕ) (es σs : List ℕ) (p : ℕ), S.dom (es.map (srExchRate N)) → p < L.np →
    σs.length = L.nb → 0 ≤ (sr2stChild S L N es σs p false).R →
    (sr2stChild S L N es σs p false).G ≤ (sr2stChild S L N es σs p false).B ∧
      (sr2stChild S L N es σs p false).G ≤ (sr2stChild S L N es σs p false).A →
    let r := route (max 1 (Nat.log2 N)) p es σs
    let K := kids r.1
    let ys := r.2.1.map (srExchRate N)
    let xs := es.map (srExchRate N)
    let c := sr2stChild S L N es σs p r.2.2
    K.dom ys ∧ 0 ≤ (K.st ys).R ∧ K.w ys ≤ S.w xs ∧ Sr2KidRoom (K.st ys) (K.d ys) ∧
      ∃ α < L.na p,
        sr2fsF (K.st ys) - K.d ys + sr2stPad c (K.st ys) ≤ sr2fsF c - (b p α xs + L.usig N p α σs) ∧
        (K.w ys = S.w xs ∨ b p α xs + L.usig N p α σs ≤ K.w ys)

/-- **RAM route**: a procedure computing the route in polylog time. Args
`[L, p, ne, nb, IN, OUT]` with `es ++ σs` at `IN`; it writes `kid :: swap :: es'` at `OUT` and
returns `es'.length`. -/
def Sr2RouteImpl {n : ℕ} (route : Sr2Route n) : Prop :=
  ∃ (P : Program) (i : ℕ) (C K : ℕ) (need : List ℕ → Need), PolyNeedN need ∧
    ∀ (R : Program) (lim : Limits) (dp L p : ℕ) (es σs : List ℕ) (IN OUT : ℕ) (μ : ℕ → ℤ),
      (∀ q (hq : q < (es ++ σs).length), μ (IN + q) = ((es ++ σs)[q] : ℤ)) →
      IN + (es ++ σs).length ≤ OUT →
      (need (L :: (es ++ σs).sum :: (es ++ σs).length :: [])).Ok lim OUT dp →
      Meets lim (P ++ R) i dp
        [(L : ℤ), (p : ℤ), (es.length : ℤ), (σs.length : ℤ), (IN : ℤ), (OUT : ℤ)] μ
        (C * ((es ++ σs).sum + (es ++ σs).length + p + L + 2) ^ K)
        (fun res μ' =>
          let r := route L p es σs
          res = (r.2.1.length : ℤ) ∧
          Seg μ' OUT ((r.1.val : ℤ) :: (if r.2.2 then 1 else 0) :: r.2.1.map (fun e : ℕ => (e : ℤ))) ∧
          ∀ a < OUT, μ' a = μ a)

/-- The child order rate of a routed tuple: the kid's order at the kid parameters. -/
def sr2stWc {n : ℕ} (kids : Fin n → Sr2NodeSpec) (route : Sr2Route n) (p N : ℕ)
    (es σs : List ℕ) : ℚ :=
  (kids (route (max 1 (Nat.log2 N)) p es σs).1).w
    ((route (max 1 (Nat.log2 N)) p es σs).2.1.map (srExchRate N))

/-! ## 4. Instances, marks, memory conventions -/

/-- The all-true mask (instances below the node contract are unmasked: the node driver applies
the mask adapter W8 first). -/
def sr2stAll {numI numJ : ℕ} : Fin numI → Fin numJ → Bool := fun _ _ => true

/-- `η`-inflated sizes at state `s`. -/
def Sr2SizeEta {numR numI numJ w : ℕ} (N : ℕ) (s : Sr2Lists) (η : ℚ)
    (inst : SrListInst numR numI numJ w) : Prop :=
  numR ≤ srExpSizeExact N (s.R + η) ∧ numI ≤ srExpSizeExact N (s.A - s.X + η) ∧
  numJ ≤ srExpSizeExact N (s.B - s.G + η) ∧ inst.capA ≤ srExpSizeExact N (s.A + η) ∧
  inst.capB ≤ srExpSizeExact N (s.B + η)

/-- Tight order `N^w ≍ 2^w` (after the mask adapter). -/
def Sr2TightOrd (N : ℕ) (wo : ℚ) (w : ℕ) : Prop :=
  srExpSizeExact N wo ≤ 2 ^ w ∧ 2 ^ w ≤ 32 * srExpSizeExact N wo

/-- The input regions of a CSR instance. -/
def sr2stIn {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (a : ℕ) : Prop :=
  (csr.T_TAB ≤ a ∧ a < csr.T_TAB + numI * numJ) ∨ (csr.E_OFF ≤ a ∧ a < csr.E_OFF + numR + 1) ∨
  (csr.E_I ≤ a ∧ a < csr.E_I + csr.eOff numR) ∨ (csr.E_D ≤ a ∧ a < csr.E_D + csr.eOff numR) ∨
  (csr.L_OFF ≤ a ∧ a < csr.L_OFF + numR * numJ + 1) ∨
  (csr.L_VAL ≤ a ∧ a < csr.L_VAL + csr.lOff (numR * numJ))

/-- The CSR arrays lie below `SCRATCH`, the `L_VAL` cells hold keys in range (the `hLv` caveat
of W8), and the `2^{w+1}` sentinel space after `L_VAL` fits. -/
structure Sr2Room {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (lim : Limits) (SCRATCH : ℕ) : Prop where
  below : ∀ a, sr2stIn csr a → a < SCRATCH
  sentinel : csr.L_VAL + csr.lOff (numR * numJ) + 2 ^ (w + 1) ≤ lim.space
  lrange : ∀ p < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < 2 ^ w

/-- The six CSR address arguments. -/
def sr2stCsrArgs {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) : List ℤ :=
  [(csr.T_TAB : ℤ), (csr.E_OFF : ℤ), (csr.E_I : ℤ), (csr.E_D : ℤ), (csr.L_OFF : ℤ),
    (csr.L_VAL : ℤ)]

/-- Degree of a read: the number of right names with a solution at `(v, i, e)`. -/
def sr2stDeg {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w) (v : Fin numR)
    (i : Fin numI) (e : ZMod (2 ^ w)) : ℕ :=
  (Finset.univ.filter fun j : Fin numJ => inst.T i j - e ∈ inst.L v j).card

/-- Own mark count at read `(v, i, e)` and pool `a` (`bucketCount`). -/
def sr2stCnt {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (v : Fin numR) (i : Fin numI) (e : ZMod (2 ^ w)) (a : Fin nP) : ℕ :=
  (Finset.univ.filter fun j : Fin numJ => π j = a ∧ inst.T i j - e ∈ inst.L v j).card

/-- Own mark name sum at read `(v, i, e)` and pool `a` (`bucketSum`). -/
def sr2stSum {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (v : Fin numR) (i : Fin numI) (e : ZMod (2 ^ w)) (a : Fin nP) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin numJ => π j = a ∧ inst.T i j - e ∈ inst.L v j), j.val

/-- A trial pool map in memory: `POOL[j] = π j < nP`, LSB-first (`(π j, j / nP)` determines `j`, so a
name is decoded from pool and slot, `numJ ≤ nP · SLOTS`), with `nP ≤ numJ + 1`, `nP ≲ N^{B − w + η}`, `SLOTS ≲ N^{w − G + η}`. -/
def Sr2PoolIn (μ : ℕ → ℤ) (N : ℕ) (s : Sr2Lists) (wo η : ℚ) {numJ nP : ℕ}
    (π : Fin numJ → Fin nP) (POOL SLOTS : ℕ) : Prop :=
  (∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ)) ∧
  (∀ j j' : Fin numJ, π j = π j' → j.val / nP = j'.val / nP → j = j') ∧ numJ ≤ nP * SLOTS ∧
  0 < nP ∧ nP ≤ numJ + 1 ∧ nP ≤ srExpSizeExact N (s.B - wo + η) ∧ 0 < SLOTS ∧ SLOTS ≤ srExpSizeExact N (wo - s.G + η)

/-- Tally output: the 3-word bucket `(p, count, sum)` of read position `p` and pool `a`. -/
def Sr2Buckets (μ' : ℕ → ℤ) (BUCKETS nP : ℕ) (p : ℕ) (a : ℕ) (cnt sum : ℤ) : Prop :=
  μ' (BUCKETS + 3 * (p * nP + a)) = (p : ℤ) ∧ μ' (BUCKETS + 3 * (p * nP + a) + 1) = cnt ∧
    μ' (BUCKETS + 3 * (p * nP + a) + 2) = sum

/-- Steps budget `C (log N + 1)^K N^{F − d + ε}` at the parameters `xs`. -/
noncomputable def sr2stBudget (S : Sr2NodeSpec) (C : ℝ) (K : ℕ) (ε : ℝ) (N : ℕ)
    (xs : List ℚ) : ℝ :=
  C * (Real.log (N : ℝ) + 1) ^ K * (N : ℝ) ^ (((sr2fsF (S.st xs) - S.d xs : ℚ) : ℝ) + ε)

/-! ## 5. Lower contracts -/

/-- **Band contract** (`S1a`'s callee): unmasked list solver at tight order for instances whose
reads all have degree `≤ Kd`; cost `C (log N+1)^K (1 + nReads·Kd / N^{F−w}) N^{F−d+ε}`
(`nReads = eOff numR`). Args `[N, numR, numI, numJ, 2^w, T_TAB…L_VAL, Kd, HIST, SOLS_OUT, SCRATCH]
++ es`. The caller supplies degree histograms at `HIST + (v·numI + i)·2^w + x`: upper bounds on
`sr2stDeg inst v i x`, summing to at most `capB` over `x` for each `(v, i)`; below `SCRATCH` and
disjoint from the output. -/
def Sr2BandRate (S : Sr2NodeSpec) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (η : ℚ) (N0 : ℕ) (P : Program) (i : ℕ) (steps : ℕ → List ℕ → ℕ → ℕ → ℕ)
      (need : List ℕ → Need) (C : ℝ) (K : ℕ),
      0 < η ∧ 1 ≤ N0 ∧ 0 ≤ C ∧ PolyNeedN need ∧
      (∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w : ℕ)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (Kd HIST SOLS_OUT SCRATCH : ℕ),
        N0 ≤ N → S.dom (es.map (srExchRate N)) →
        Sr2SizeEta N (S.st (es.map (srExchRate N))) η inst →
        Sr2TightOrd N (S.w (es.map (srExchRate N))) w →
        (∀ v i e, e ∈ inst.E v i → sr2stDeg inst v i e ≤ Kd) →
        (∀ (v : Fin numR) (i : Fin numI) (x : ZMod (2 ^ w)),
          (sr2stDeg inst v i x : ℤ) ≤ μ (HIST + (v.val * numI + i.val) * 2 ^ w + x.val)) →
        (∀ (v : Fin numR) (i : Fin numI),
          ∑ x : ZMod (2 ^ w), μ (HIST + (v.val * numI + i.val) * 2 ^ w + x.val) ≤ (inst.capB : ℤ)) →
        HIST + numR * numI * 2 ^ w ≤ SCRATCH →
        (∀ a, HIST ≤ a → a < HIST + numR * numI * 2 ^ w →
          a < SOLS_OUT ∨ SOLS_OUT + 5 * (srListSolsMasked inst sr2stAll).card ≤ a) →
        (need [N, numR, numI, numJ, 2 ^ w]).Ok lim SCRATCH dp →
        Sr2Room csr lim SCRATCH →
        SOLS_OUT + 5 * (srListSolsMasked inst sr2stAll).card ≤ SCRATCH →
        (∀ a, sr2stIn csr a →
          a < SOLS_OUT ∨ SOLS_OUT + 5 * (srListSolsMasked inst sr2stAll).card ≤ a) →
        Meets lim (P ++ R) i dp
          ([(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++ sr2stCsrArgs csr ++
            [(Kd : ℤ), (HIST : ℤ), (SOLS_OUT : ℤ), (SCRATCH : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
          (steps N es (csr.eOff numR) Kd) (sr2fsPost inst sr2stAll SOLS_OUT SCRATCH μ)) ∧
      (∀ (N : ℕ) (es : List ℕ) (nReads Kd : ℕ), N0 ≤ N → S.dom (es.map (srExchRate N)) →
        (steps N es nReads Kd : ℝ) ≤
          (1 + (nReads : ℝ) * Kd /
              (N : ℝ) ^ (((sr2fsF (S.st (es.map (srExchRate N))) -
                S.w (es.map (srExchRate N)) : ℚ) : ℝ))) *
            sr2stBudget S C K ε N (es.map (srExchRate N)))

/-- Band shift of a state (concise §2 "From requests to buckets"): groups of `N^{ηb}` rows merged
with offsets, `(R−ηb, A, B+ηb, X, G+ηb)` (same F, same name universe B−G). -/
def sr2stShift (s : Sr2Lists) (ηb : ℚ) : Sr2Lists := ⟨s.R - ηb, s.A, s.B + ηb, s.X, s.G + ηb⟩

/-- **Capped contract** (`S1b`'s callee): unmasked list solver at tight order for *group*
instances at the band-shifted state `sr2stShift (S.st xs) ηb`, `ηb = eb / log N ∈ [0, w − G]`,
with at most `Kc ≤ N^{B + ηb − w + η}` solutions per read; cost `C (log N+1)^K N^{F−d+ε}`.
Args `[N, numR, numI, numJ, 2^w, T_TAB…L_VAL, eb, Kc, SOLS_OUT, SCRATCH] ++ es`. -/
def Sr2CapRate (S : Sr2NodeSpec) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (η : ℚ) (N0 : ℕ) (P : Program) (i : ℕ) (steps : ℕ → List ℕ → ℕ)
      (need : List ℕ → Need) (C : ℝ) (K : ℕ),
      0 < η ∧ 1 ≤ N0 ∧ 0 ≤ C ∧ PolyNeedN need ∧
      (∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w : ℕ)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (eb Kc SOLS_OUT SCRATCH : ℕ),
        N0 ≤ N → S.dom (es.map (srExchRate N)) →
        srExchRate N eb ≤ S.w (es.map (srExchRate N)) - (S.st (es.map (srExchRate N))).G →
        Sr2SizeEta N (sr2stShift (S.st (es.map (srExchRate N))) (srExchRate N eb)) η inst →
        Sr2TightOrd N (S.w (es.map (srExchRate N))) w →
        (∀ v i e, e ∈ inst.E v i → sr2stDeg inst v i e ≤ Kc) →
        Kc ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B + srExchRate N eb -
          S.w (es.map (srExchRate N)) + η) →
        (need [N, numR, numI, numJ, 2 ^ w]).Ok lim SCRATCH dp →
        Sr2Room csr lim SCRATCH →
        SOLS_OUT + 5 * (srListSolsMasked inst sr2stAll).card ≤ SCRATCH →
        (∀ a, sr2stIn csr a →
          a < SOLS_OUT ∨ SOLS_OUT + 5 * (srListSolsMasked inst sr2stAll).card ≤ a) →
        Meets lim (P ++ R) i dp
          ([(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++ sr2stCsrArgs csr ++
            [(eb : ℤ), (Kc : ℤ), (SOLS_OUT : ℤ), (SCRATCH : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
          (steps N es) (sr2fsPost inst sr2stAll SOLS_OUT SCRATCH μ)) ∧
      (∀ (N : ℕ) (es : List ℕ), N0 ≤ N → S.dom (es.map (srExchRate N)) →
        (steps N es : ℝ) ≤ sr2stBudget S C K ε N (es.map (srExchRate N)))

/-- Common hypotheses of a tally call: sizes, order, pool map, room, bucket region. -/
structure Sr2TallyPre {numR numI numJ w nP : ℕ} (S : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ) (lim : Limits)
    (π : Fin numJ → Fin nP) (POOL SLOTS BUCKETS SCRATCH : ℕ) : Prop where
  dom : S.dom (es.map (srExchRate N))
  size : Sr2SizeEta N (S.st (es.map (srExchRate N))) η inst
  ord : Sr2TightOrd N (S.w (es.map (srExchRate N))) w
  pool : Sr2PoolIn μ N (S.st (es.map (srExchRate N))) (S.w (es.map (srExchRate N))) η π POOL SLOTS
  room : Sr2Room csr lim SCRATCH
  pool_below : POOL + numJ ≤ SCRATCH
  buck_below : BUCKETS + 3 * (csr.eOff numR * nP) ≤ SCRATCH
  pool_disj : ∀ a, sr2stIn csr a → a < POOL ∨ POOL + numJ ≤ a
  buck_disj : ∀ a, (sr2stIn csr a ∨ (POOL ≤ a ∧ a < POOL + numJ)) →
    a < BUCKETS ∨ BUCKETS + 3 * (csr.eOff numR * nP) ≤ a

/-- **Tally contract** (`S1c`'s callee; the `SrTallySpec` of the recovery loop): for every read
position `p` (row `v`, `(eI p, eD p)`) and pool `a`, write `(p, count, name sum)` of the own
solutions in pool `a`; cost `C (log N+1)^K N^{F−d+ε}`. Args
`[N, numR, numI, numJ, 2^w, T_TAB…L_VAL, nP, POOL, SLOTS, BUCKETS, SCRATCH] ++ es`. -/
def Sr2TallyRate (S : Sr2NodeSpec) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (η : ℚ) (N0 : ℕ) (P : Program) (i : ℕ) (steps : ℕ → List ℕ → ℕ)
      (need : List ℕ → Need) (C : ℝ) (K : ℕ),
      0 < η ∧ 1 ≤ N0 ∧ 0 ≤ C ∧ PolyNeedN need ∧
      (∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (π : Fin numJ → Fin nP) (POOL SLOTS BUCKETS SCRATCH : ℕ),
        N0 ≤ N → Sr2TallyPre S η N es inst μ csr lim π POOL SLOTS BUCKETS SCRATCH →
        (need [N, numR, numI, numJ, 2 ^ w]).Ok lim SCRATCH dp →
        Meets lim (P ++ R) i dp
          ([(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++ sr2stCsrArgs csr ++
            [(nP : ℤ), (POOL : ℤ), (SLOTS : ℤ), (BUCKETS : ℤ), (SCRATCH : ℤ)] ++
            es.map (fun e : ℕ => (e : ℤ))) μ
          (steps N es)
          (fun _ μ' =>
            (∀ (v : Fin numR) (p : ℕ), csr.eOff v.val ≤ p → p < csr.eOff (v.val + 1) →
              ∀ a : Fin nP, Sr2Buckets μ' BUCKETS nP p a.val
                (sr2stCnt inst π v (csr.eI p) (csr.eD p) a)
                (sr2stSum inst π v (csr.eI p) (csr.eD p) a)) ∧
            ∀ a < SCRATCH, (a < BUCKETS ∨ BUCKETS + 3 * (csr.eOff numR * nP) ≤ a) → μ' a = μ a)) ∧
      (∀ (N : ℕ) (es : List ℕ), N0 ≤ N → S.dom (es.map (srExchRate N)) →
        (steps N es : ℝ) ≤ sr2stBudget S C K ε N (es.map (srExchRate N)))

/-! ## 6. Tuple systems (the output of a layout) -/

/-- One foreign tuple (concise §3 "A rectangle"): its population, crossing counts (one per block),
the **full-order tuple instance** `ti` (keys already phase-shifted: `e + ξ_P`, `l − ξ_D`; table
`T(i, j)` of the decoded names, row-independent), in the unswapped orientation of
`sr2stChild … false`, and the preimage lists: of a child read, the tally read positions with
their receiver label `g`; of a child donor record, the original donors `(v', j, l)` (one record
per donor, pool-free). The receiving pool of donor `D` for label `g` is `rpool D g` (`none`: a
virtual pool of the frame box).
Single-receiver kinds use label `0` and `rpool D 0` = the donor's own pool. -/
structure Sr2Tup (numR numJ w nP : ℕ) where
  pop : ℕ
  sig : List ℕ
  cR : ℕ
  cI : ℕ
  cJ : ℕ
  ti : SrListInst cR cI cJ w
  ePre : Fin cR → Fin cI → ZMod (2 ^ w) → Finset (ℕ × ℕ)
  lPre : Fin cR → Fin cJ → ZMod (2 ^ w) → Finset (Fin numR × Fin numJ × ZMod (2 ^ w))
  /-- Number of receiver labels (a bound only; not stored in memory). -/
  nLab : ℕ
  /-- Receiving pool of a donor `(v', j)` for a receiver label. -/
  rpool : Fin numR × Fin numJ → ℕ → Option (Fin nP)
  rpool_lab : ∀ D g, nLab ≤ g → rpool D g = none

namespace Sr2Tup

variable {numR numJ w nP : ℕ} (c : Sr2Tup numR numJ w nP)

/-- Donor preimages of a child donor record received in pool `a` for receiver label `g`. -/
def lPreAt (ρ : Fin c.cR) (j' : Fin c.cJ) (l : ZMod (2 ^ w)) (g : ℕ) (a : Fin nP) :
    Finset (Fin numR × Fin numJ × ZMod (2 ^ w)) :=
  (c.lPre ρ j' l).filter fun q => c.rpool (q.1, q.2.1) g = some a

/-- Foreign count contributed to read position `p`, pool `a`. -/
def fCnt (p : ℕ) (a : Fin nP) : ℕ :=
  ∑ s ∈ srListSols c.ti, ∑ e ∈ c.ePre s.v s.i s.d,
    if e.1 = p then (c.lPreAt s.v s.j s.l e.2 a).card else 0

/-- Foreign name sum contributed to read position `p`, pool `a`. -/
def fSum (p : ℕ) (a : Fin nP) : ℕ :=
  ∑ s ∈ srListSols c.ti,
    ∑ e ∈ c.ePre s.v s.i s.d,
      if e.1 = p then ∑ q ∈ c.lPreAt s.v s.j s.l e.2 a, q.2.1.val else 0

/-- Incidence of the tuple at order `2^{w'}` **before merging** (W11 `sr2pmI`): all original
preimage pairs (any pools) whose child keys solve modulo `2^{w'}`. -/
def redI (w' : ℕ) (hw : w' ≤ w) : ℕ :=
  ∑ s ∈ Finset.univ.filter (fun s : SrSol c.cR c.cI c.cJ w =>
      s.d ∈ c.ti.E s.v s.i ∧ s.l ∈ c.ti.L s.v s.j ∧
      reduceMod hw s.d + reduceMod hw s.l = reduceMod hw (c.ti.T s.i s.j)),
    (c.ePre s.v s.i s.d).card * (c.lPre s.v s.j s.l).card

/-- Installed (preimage) donor mass of the tuple: every child donor record counted with its
original donors. Phase-independent (the merged mass `Σ |ti.L ρ j|` is not: key collisions depend
on the phases); at least the merged mass under `pre_ne` (`sr2st_lMass_ge_merged`). -/
def lMass : ℕ := ∑ ρ : Fin c.cR, ∑ j : Fin c.cJ, ∑ l ∈ c.ti.L ρ j, (c.lPre ρ j l).card

end Sr2Tup

/-- The installed mass bounds the merged donor mass when every child donor record has a
preimage. -/
theorem sr2st_lMass_ge_merged {numR numJ w nP : ℕ} (c : Sr2Tup numR numJ w nP)
    (hne : ∀ ρ j' l, l ∈ c.ti.L ρ j' → (c.lPre ρ j' l).Nonempty) :
    ∑ ρ : Fin c.cR, ∑ j : Fin c.cJ, (c.ti.L ρ j).card ≤ c.lMass := by
  unfold Sr2Tup.lMass
  refine Finset.sum_le_sum fun ρ _ => Finset.sum_le_sum fun j _ => ?_
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun l hl => Finset.card_pos.2 (hne ρ j l hl)

/-- Total foreign count of a system at `(p, a)`. -/
def sr2stFCnt {numR numJ w nP : ℕ} (sys : List (Sr2Tup numR numJ w nP)) (p : ℕ) (a : Fin nP) : ℕ :=
  (sys.map fun c => c.fCnt p a).sum

/-- Total foreign name sum of a system at `(p, a)`. -/
def sr2stFSum {numR numJ w nP : ℕ} (sys : List (Sr2Tup numR numJ w nP)) (p : ℕ) (a : Fin nP) : ℕ :=
  (sys.map fun c => c.fSum p a).sum

/-- Padded work `ω_c = (N^{R_c} + cR + mass_c / N^{B_c}) · N^{A_c + B_c}` of a tuple at its child
state `cs` (≈ `N^{F − y − t + r}(1 + m_l)`, concise (4)). -/
noncomputable def sr2stOmega {numR numJ w nP : ℕ} (N : ℕ) (cs : Sr2Lists)
    (c : Sr2Tup numR numJ w nP) : ℝ :=
  ((N : ℝ) ^ ((cs.R : ℚ) : ℝ) + c.cR + c.lMass / (N : ℝ) ^ ((cs.B : ℚ) : ℝ)) *
    (N : ℝ) ^ (((cs.A + cs.B : ℚ)) : ℝ)

/-- **Guarantees of a tuple system** at base `N`, parameters `es`, slack `η`, constants `C0, K0`
(concise (3)–(6), §5):
* shapes: population index, one crossing count per block, nonnegative child row rate;
* sizes: child names and per-row reads within `N^{rate+σ/4+η}` of the child state (`σ/4`: a fixed
  grouping slack, paid by the return (6)) (rows and donor
  mass are free: the corrections pack them, concise §3 "One translation");
* **moments**: for every population `p` and alternative `α`,
  `Σ_{c ∈ p} ω_c N^{−Σ u σ_c} ≤ C0 (log N+1)^K0 N^{F − gain + σ/4 + η}` (`σ = sr2LSlack`, a fixed
  slack absorbed by the return (6), `Sr2StepData.hret`);
* **phases** (5): with `q_c = 2^{min(w, ⌊log₂N · wc⌋)}` and `b_{cα} = b p α + Σ u σ_c`,
  `Σ_c (I_c(q/2) + Σ_α q_c N^{−b_{cα}} I_c(q_c)) ≤ C0 (log N+1)^K0 N^{σ/4+η} (N^{F+k+σ/4−w} + Σ_c Σ_α ω_c N^{−b_{cα}})`. -/
structure Sr2TupOK (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ)
    (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) (N : ℕ) (es : List ℕ) (η : ℚ) (C0 : ℝ) (K0 : ℕ)
    {numR numJ w nP : ℕ} (sys : List (Sr2Tup numR numJ w nP)) : Prop where
  pop_lt : ∀ c ∈ sys, c.pop < L.np
  sig_len : ∀ c ∈ sys, c.sig.length = L.nb
  child_R : ∀ c ∈ sys, 0 ≤ (sr2stChild S L N es c.sig c.pop false).R
  /-- Crossings are bounded by section sizes: the child's `G` is at most its `B` and its `A`. -/
  child_G : ∀ c ∈ sys,
    let cs := sr2stChild S L N es c.sig c.pop false
    cs.G ≤ cs.B ∧ cs.G ≤ cs.A
  /-- Every present child record has a preimage. -/
  pre_ne : ∀ c ∈ sys, (∀ ρ i' e, e ∈ c.ti.E ρ i' → (c.ePre ρ i' e).Nonempty) ∧
    (∀ ρ j' l, l ∈ c.ti.L ρ j' → (c.lPre ρ j' l).Nonempty)
  sizes : ∀ c ∈ sys,
    let cs := sr2stChild S L N es c.sig c.pop false
    c.cI ≤ srExpSizeExact N (cs.A - cs.X + sr2LSlack / 4 + η) ∧
      c.cJ ≤ srExpSizeExact N (cs.B - cs.G + sr2LSlack / 4 + η) ∧
      c.ti.capA ≤ srExpSizeExact N (cs.A + sr2LSlack / 4 + η)
  moment : ∀ p < L.np, ∀ α < L.na p,
    ((sys.filter fun c => c.pop = p).map fun c =>
      sr2stOmega N (sr2stChild S L N es c.sig c.pop false) c *
        (N : ℝ) ^ (-((L.usig N p α c.sig : ℚ) : ℝ))).sum ≤
      C0 * (Real.log (N : ℝ) + 1) ^ K0 *
        (N : ℝ) ^ (((sr2fsF (S.st (es.map (srExchRate N))) - L.gain p α (es.map (srExchRate N)) +
          sr2LSlack / 4 + η : ℚ) : ℝ))
  phase :
    (sys.map fun c =>
      (c.redI (w - 1) (Nat.sub_le _ _) : ℝ) +
        ((List.range (L.na c.pop)).map fun α =>
          ((2 ^ (min w (srDyadicExpExact (Nat.log2 N) (wc c.pop N es c.sig))) : ℕ) : ℝ) *
            (N : ℝ) ^ (-((b c.pop α (es.map (srExchRate N)) + L.usig N c.pop α c.sig : ℚ) : ℝ)) *
            (c.redI (min w (srDyadicExpExact (Nat.log2 N) (wc c.pop N es c.sig)))
              (Nat.min_le_left _ _) : ℝ)).sum).sum ≤
      C0 * (Real.log (N : ℝ) + 1) ^ K0 * (N : ℝ) ^ ((sr2LSlack / 4 + η : ℚ) : ℝ) *
        ((N : ℝ) ^ (((sr2fsF (S.st (es.map (srExchRate N))) + L.k (es.map (srExchRate N)) +
            sr2LSlack / 4 - S.w (es.map (srExchRate N)) : ℚ) : ℝ)) +
          (sys.map fun c =>
            ((List.range (L.na c.pop)).map fun α =>
              sr2stOmega N (sr2stChild S L N es c.sig c.pop false) c *
                (N : ℝ) ^ (-((b c.pop α (es.map (srExchRate N)) + L.usig N c.pop α c.sig : ℚ) :
                  ℝ))).sum).sum)

/-- A list of preimage words: `lst` occupies `width`-word entries `lo .. lo + lst.length` at `BASE`. -/
def Sr2PreSeg (μ : ℕ → ℤ) (BASE width lo : ℕ) (lst : List (List ℤ)) : Prop :=
  ∀ q (hq : q < lst.length), ∀ r (hr : r < (lst[q]).length),
    μ (BASE + width * (lo + q) + r) = (lst[q])[r]

/-- One tuple in memory at header `H` (16 words: `pop, cR, cI, cJ, T_TAB, E_OFF, E_I, E_D,
L_OFF, L_VAL, EP_OFF, EP, LP_OFF, LP, SIG, nSig`): a valid CSR of `ti`, the crossing counts, and
CSR-like preimage arrays (2 words `(p, g)` per read preimage, 4 words `(v', j, l, RPB)` per donor
preimage) indexed by the child CSR positions. -/
def Sr2TupAt {numR numJ w nP : ℕ} (μ : ℕ → ℤ) (H : ℕ) (c : Sr2Tup numR numJ w nP) : Prop :=
  ∃ (csr : SrListCsr c.ti μ) (EP_OFF EP LP_OFF LP SIG : ℕ) (epOff lpOff : ℕ → ℕ),
    μ H = (c.pop : ℤ) ∧ μ (H + 1) = (c.cR : ℤ) ∧ μ (H + 2) = (c.cI : ℤ) ∧ μ (H + 3) = (c.cJ : ℤ) ∧
    μ (H + 4) = (csr.T_TAB : ℤ) ∧ μ (H + 5) = (csr.E_OFF : ℤ) ∧ μ (H + 6) = (csr.E_I : ℤ) ∧
    μ (H + 7) = (csr.E_D : ℤ) ∧ μ (H + 8) = (csr.L_OFF : ℤ) ∧ μ (H + 9) = (csr.L_VAL : ℤ) ∧
    μ (H + 10) = (EP_OFF : ℤ) ∧ μ (H + 11) = (EP : ℤ) ∧ μ (H + 12) = (LP_OFF : ℤ) ∧
    μ (H + 13) = (LP : ℤ) ∧ μ (H + 14) = (SIG : ℤ) ∧ μ (H + 15) = (c.sig.length : ℤ) ∧
    (∀ q (hq : q < c.sig.length), μ (SIG + q) = (c.sig[q] : ℤ)) ∧
    (∀ p ≤ csr.eOff c.cR, μ (EP_OFF + p) = (epOff p : ℤ)) ∧
    (∀ (ρ : Fin c.cR) (p : ℕ), csr.eOff ρ.val ≤ p → p < csr.eOff (ρ.val + 1) →
      epOff p ≤ epOff (p + 1) ∧
      ∃ lst : List (ℕ × ℕ), lst.Nodup ∧ lst.toFinset = c.ePre ρ (csr.eI p) (csr.eD p) ∧
        lst.length = epOff (p + 1) - epOff p ∧
        Sr2PreSeg μ EP 2 (epOff p) (lst.map fun q => [(q.1 : ℤ), (q.2 : ℤ)])) ∧
    (∀ p ≤ csr.lOff (c.cR * c.cJ), μ (LP_OFF + p) = (lpOff p : ℤ)) ∧
    (∀ (ρ : Fin c.cR) (j' : Fin c.cJ) (p : ℕ), csr.lOff (ρ.val * c.cJ + j'.val) ≤ p →
      p < csr.lOff (ρ.val * c.cJ + j'.val + 1) →
      lpOff p ≤ lpOff (p + 1) ∧
      ∃ (l : ZMod (2 ^ w)) (lst : List ((Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ)),
        μ (csr.L_VAL + p) = (l.val : ℤ) ∧ (lst.map Prod.fst).Nodup ∧
        (lst.map Prod.fst).toFinset = c.lPre ρ j' l ∧
        lst.length = lpOff (p + 1) - lpOff p ∧
        Sr2PreSeg μ LP 4 (lpOff p) (lst.map fun q =>
          [(q.1.1.val : ℤ), (q.1.2.1.val : ℤ), (q.1.2.2.val : ℤ), (q.2 : ℤ)]) ∧
        -- the receiving-pool table `RPB_D + g ↦ pool + 1` (`0`: none) of each donor record, for
        -- every label `g` occurring in the row's read preimages
        ∀ q ∈ lst, ∀ g, (∃ (i' : Fin c.cI) (e : ZMod (2 ^ w)), ∃ x ∈ c.ePre ρ i' e, x.2 = g) →
          μ (q.2 + g) = (((c.rpool (q.1.1, q.1.2.1) g).elim 0 fun a => a.val + 1 : ℕ) : ℤ))

/-- A tuple system in memory at `TUP`: the count, then one 16-word header per tuple. -/
def Sr2TupMem {numR numJ w nP : ℕ} (μ : ℕ → ℤ) (TUP : ℕ) (sys : List (Sr2Tup numR numJ w nP)) :
    Prop :=
  μ TUP = (sys.length : ℤ) ∧ ∀ t (ht : t < sys.length), Sr2TupAt μ (TUP + 1 + 16 * t) sys[t]

/-- The tuple system is stored inside `[TUP, TEND)`: it is read correctly from any memory that
agrees there. -/
def Sr2TupMemLoc {numR numJ w nP : ℕ} (μ : ℕ → ℤ) (TUP TEND : ℕ)
    (sys : List (Sr2Tup numR numJ w nP)) : Prop :=
  ∀ μ'' : ℕ → ℤ, (∀ a, TUP ≤ a → a < TEND → μ'' a = μ a) → Sr2TupMem μ'' TUP sys

/-! ## 7. Layout and correction contracts -/

/-- **Layout core** (one per kind; S3), given the incidence-product native of its menu: on a tally
call (args as `Sr2TallyRate` with `TUP` in place of `SCRATCH`), install the product, run it, write
the **raw** marks `own + foreign` into the buckets and a tuple system `sys` in `[TUP, TEND)`
satisfying `Sr2TupOK` (frames chosen by the moment selection §5, phases by (5)); return `TEND`.
Cost `C (log N+1)^K N^{F−d+ε}`. The input inflation `η` and the output slack `ηt ≤ ε` are
separate (moment sums inflate by `N^{O(η)}`). -/
def Sr2LayCore (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ)
    (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (η ηt : ℚ) (C0 : ℝ) (K0 : ℕ) (N0 : ℕ) (P : Program) (i : ℕ) (steps : ℕ → List ℕ → ℕ)
      (need : List ℕ → Need) (C : ℝ) (K : ℕ),
      0 < η ∧ 0 < ηt ∧ (ηt : ℝ) ≤ ε ∧ 1 ≤ N0 ∧ 0 ≤ C ∧ PolyNeedN need ∧
      (∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (π : Fin numJ → Fin nP) (POOL SLOTS BUCKETS TUP : ℕ),
        N0 ≤ N → Sr2TallyPre S η N es inst μ csr lim π POOL SLOTS BUCKETS TUP →
        (need [N, numR, numI, numJ, 2 ^ w]).Ok lim TUP dp →
        Meets lim (P ++ R) i dp
          ([(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++ sr2stCsrArgs csr ++
            [(nP : ℤ), (POOL : ℤ), (SLOTS : ℤ), (BUCKETS : ℤ), (TUP : ℤ)] ++
            es.map (fun e : ℕ => (e : ℤ))) μ
          (steps N es)
          (fun res μ' => ∃ (TEND : ℕ) (sys : List (Sr2Tup numR numJ w nP)),
            res = (TEND : ℤ) ∧ TUP ≤ TEND ∧ TEND ≤ TUP + (need [N, numR, numI, numJ, 2 ^ w]).cells ∧
            Sr2TupMemLoc μ' TUP TEND sys ∧ Sr2TupOK S L b wc N es ηt C0 K0 sys ∧
            (∀ c ∈ sys, ∀ ρ i' e, ∀ q ∈ c.ePre ρ i' e, q.1 < csr.eOff numR) ∧
            (∀ (v : Fin numR) (p : ℕ), csr.eOff v.val ≤ p → p < csr.eOff (v.val + 1) →
              ∀ a : Fin nP, Sr2Buckets μ' BUCKETS nP p a.val
                ((sr2stCnt inst π v (csr.eI p) (csr.eD p) a + sr2stFCnt sys p a : ℕ) : ℤ)
                ((sr2stSum inst π v (csr.eI p) (csr.eD p) a + sr2stFSum sys p a : ℕ) : ℤ)) ∧
            (∀ p < csr.eOff numR, ∀ a : Fin nP,
              μ' (BUCKETS + 3 * (p * nP + a.val) + 1) ≤ lim.word ∧
                μ' (BUCKETS + 3 * (p * nP + a.val) + 2) ≤ lim.word) ∧
            ∀ a < TUP, (a < BUCKETS ∨ BUCKETS + 3 * (csr.eOff numR * nP) ≤ a) → μ' a = μ a)) ∧
      (∀ (N : ℕ) (es : List ℕ), N0 ≤ N → S.dom (es.map (srExchRate N)) →
        (steps N es : ℝ) ≤ sr2stBudget S C K ε N (es.map (srExchRate N)))

/-- **Layout rate of a kind** (W16): a menu of rank-certified factors (sparse gates certified once
the six-cone bridge is available; cap/edges gates via the cap bridge) and the layout core given
its incidence-product native. -/
def Sr2LayoutRate (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ)
    (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) : Prop :=
  ∃ menu : List (List IncFactor × ℕ),
    (Sr2SixConeOK → ∀ s ∈ menu, ∀ f ∈ s.1, sr2FactorOK f) ∧ (IncProdRate menu → Sr2LayCore S L b wc)

/-- **Correction contract** (S2a): given a tuple system with its guarantees in `[TUP, TEND)` and
any marks in the buckets, subtract every foreign contribution: batch each tuple into kid-sized
calls (W7), transpose when the route says so, lift with the mask adapter (W8), call the routed
kid, expand the preimages (W11), keep the full-order solutions and debit `(1, j)` at `(p, a)`: read
preimage `p`, donor preimage pool `a`. Args `[N, 2^w, nP, nReads, BUCKETS, TUP, TEND] ++ es`. The marks are
words that dominate the foreign marks (`F ≤ μ ≤ word`, so every debit stays a word). Cost
`C (log N+1)^K N^{F − d + ε + 4η}` for any fixed `η, C0, K0`. -/
def Sr2CorrRate (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ) {n : ℕ}
    (kids : Fin n → Sr2NodeSpec) (route : Sr2Route n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ (η : ℚ) (C0 : ℝ) (K0 : ℕ), 0 < η →
    ∃ (N0 : ℕ) (P : Program) (i : ℕ) (steps : ℕ → List ℕ → ℕ) (need : List ℕ → Need)
      (C : ℝ) (K : ℕ),
      1 ≤ N0 ∧ 0 ≤ C ∧ PolyNeedN need ∧
      (∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numJ w nP : ℕ)
        (sys : List (Sr2Tup numR numJ w nP)) (μ : ℕ → ℤ) (nReads BUCKETS TUP TEND : ℕ),
        N0 ≤ N → S.dom (es.map (srExchRate N)) →
        Sr2TightOrd N (S.w (es.map (srExchRate N))) w →
        Sr2TupMemLoc μ TUP TEND sys →
        Sr2TupOK S L b (sr2stWc kids route) N es η C0 K0 sys →
        (∀ c ∈ sys, ∀ ρ i' e, ∀ q ∈ c.ePre ρ i' e, q.1 < nReads) →
        BUCKETS + 3 * (nReads * nP) ≤ TUP →
        (∀ p < nReads, ∀ a : Fin nP, μ (BUCKETS + 3 * (p * nP + a.val)) = (p : ℤ)) →
        (∀ p < nReads, ∀ a : Fin nP,
          (sr2stFCnt sys p a : ℤ) ≤ μ (BUCKETS + 3 * (p * nP + a.val) + 1) ∧ μ (BUCKETS + 3 * (p * nP + a.val) + 1) ≤ lim.word ∧
            (sr2stFSum sys p a : ℤ) ≤ μ (BUCKETS + 3 * (p * nP + a.val) + 2) ∧ μ (BUCKETS + 3 * (p * nP + a.val) + 2) ≤ lim.word) →
        TUP ≤ TEND →
        (need [N, nReads, nP, 2 ^ w, TEND - TUP]).Ok lim TEND dp →
        Meets lim (P ++ R) i dp
          ([(N : ℤ), ((2 ^ w : ℕ) : ℤ), (nP : ℤ), (nReads : ℤ), (BUCKETS : ℤ), (TUP : ℤ),
            (TEND : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
          (steps N es)
          (fun _ μ' =>
            (∀ p < nReads, ∀ a : Fin nP,
              Sr2Buckets μ' BUCKETS nP p a.val
                (μ (BUCKETS + 3 * (p * nP + a.val) + 1) - (sr2stFCnt sys p a : ℤ))
                (μ (BUCKETS + 3 * (p * nP + a.val) + 2) - (sr2stFSum sys p a : ℤ))) ∧
            ∀ a < TEND, (a < BUCKETS ∨ BUCKETS + 3 * (nReads * nP) ≤ a) → μ' a = μ a)) ∧
      (∀ (N : ℕ) (es : List ℕ), N0 ≤ N → S.dom (es.map (srExchRate N)) →
        (steps N es : ℝ) ≤ sr2stBudget S C K (ε + 4 * η) N (es.map (srExchRate N)))

/-! ## 8. Step data -/

/-- Dyadic exponents `⌊log₂N · r⌋` of `R, A, B, X, G, w, d` at `xs = es.map (srExchRate N)`. -/
def sr2stSpecExps (S : Sr2NodeSpec) (N : ℕ) (es : List ℕ) : List ℤ :=
  let xs := es.map (srExchRate N)
  [(S.st xs).R, (S.st xs).A, (S.st xs).B, (S.st xs).X, (S.st xs).G, S.w xs, S.d xs].map
    fun r => ((srDyadicExpExact (Nat.log2 N) r : ℕ) : ℤ)

/-- RAM evaluation of the spec's dyadic exponents in polylog time. Args `[N, OUT] ++ es`; writes
the 7 words at `OUT`, touches nothing below `OUT`. -/
def Sr2SpecImpl (S : Sr2NodeSpec) (m : ℕ) : Prop :=
  ∃ (P : Program) (i C K : ℕ) (need : List ℕ → Need), PolyNeedN need ∧
    ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (OUT : ℕ) (μ : ℕ → ℤ),
      es.length = m → S.dom (es.map (srExchRate N)) →
      (need [N]).Ok lim OUT dp →
      Meets lim (P ++ R) i dp ([(N : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
        (C * (Nat.log2 N + es.sum + 2) ^ K)
        (fun _ μ' => Seg μ' OUT (sr2stSpecExps S N es) ∧ ∀ a < OUT, μ' a = μ a)

/-- RAM evaluation of the layout weights `λ_j(xs)` in polylog time (`xs = es.map (srExchRate N)`).
Args `[N, OUT] ++ es`; for every block `j` writes `λ_j = num/den` as two words `num, den` at
`OUT + 2j, OUT + 2j + 1` (`0 < den`, both `≤ (N+2)^K`; `λ_j ≥ 0` on the domain), touches nothing
below `OUT`. Mirrors `Sr2SpecImpl`. -/
def Sr2LamImpl (S : Sr2NodeSpec) (L : Sr2LaySpec) (m : ℕ) : Prop :=
  ∃ (P : Program) (i C K : ℕ) (need : List ℕ → Need), PolyNeedN need ∧
    ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (OUT : ℕ) (μ : ℕ → ℤ),
      es.length = m → S.dom (es.map (srExchRate N)) →
      (need [N]).Ok lim OUT dp →
      Meets lim (P ++ R) i dp ([(N : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
        (C * (Nat.log2 N + es.sum + 2) ^ K)
        (fun _ μ' => (∀ j : Fin L.nb, ∃ num den : ℕ, 0 < den ∧ num ≤ (N + 2) ^ K ∧
            den ≤ (N + 2) ^ K ∧ μ' (OUT + 2 * j.val) = num ∧ μ' (OUT + 2 * j.val + 1) = den ∧
            L.lam (es.map (srExchRate N)) j = (num : ℚ) / den) ∧ ∀ a < OUT, μ' a = μ a)

/-- Fixed arity of a node family: every served parameter list has length `m` (a RAM call has a
fixed number of arguments, so the parameters `es` can only be forwarded if their number is known). -/
def Sr2Arity (S : Sr2NodeSpec) (m : ℕ) : Prop := ∀ xs, S.dom xs → xs.length = m

/-- Bounded domain: every served parameter is at most a constant `B`. Then the forwarded integer
parameters satisfy `e ≤ B · log N + O(1)`, so polylog-cost RAM calls on `es` (routes, spec
programs) stay within polylog budgets uniformly in `es`. -/
def Sr2DomBd (S : Sr2NodeSpec) : Prop := ∃ B : ℚ, ∀ xs, S.dom xs → ∀ x ∈ xs, x ≤ B

/-- **Step data of a `.step S n kids` node** (C3): a checked layout spec (blocks of one kind with
their ledger logs, mixture weights), the setup estimate, the intercepts `b` with the return (6)
for every population and alternative, and a computable sound route to the kids. Everything is a
finite record of ledger data plus rational inequalities, except `himpl` (a tiny RAM program). -/
structure Sr2StepData (S : Sr2NodeSpec) {n : ℕ} (kids : Fin n → Sr2NodeSpec) where
  L : Sr2LaySpec
  hL : Sr2LaySpecOK S L
  hsetup : Sr2StepSetup S L
  b : ℕ → ℕ → List ℚ → ℚ
  /-- (6) with the fixed slack `3σ/4` (`σ = sr2LSlack`; it absorbs the `σ/4` of
  `Sr2TupOK.moment`, the `σ/2` of the sizes in the pipe cost, and the `σ/4` of the phases). The ledger gives the full `σ` (visible/turn `ret` guards, grid `sr2Eps`). -/
  hret : ∀ xs, S.dom xs → ∀ p < L.np, ∀ α < L.na p,
    S.d xs + 3 * sr2LSlack / 4 ≤ b p α xs + L.gain p α xs
  route : Sr2Route n
  hroute : Sr2RouteOK S L b kids route
  himpl : Sr2RouteImpl route
  /-- Arity of the node family. -/
  m : ℕ
  har : Sr2Arity S m
  /-- Arities of the kids. -/
  kar : Fin n → ℕ
  hkar : ∀ i, Sr2Arity (kids i) (kar i)
  /-- RAM evaluation of the node's exponents. -/
  hspec : Sr2SpecImpl S m
  /-- RAM evaluation of the layout weights `λ_j` (the layout families use their exact values). -/
  hlam : Sr2LamImpl S L m
  /-- RAM evaluation of the kids' exponents (the corrections need the kid call orders). -/
  hkspec : ∀ i, Sr2SpecImpl (kids i) (kar i)
  /-- Bounded domains of the node and of the kids (polylog route and spec calls). -/
  hbd : Sr2DomBd S
  hkbd : ∀ i, Sr2DomBd (kids i)
  /-- `F ≤ 3` at every served parameter. -/
  hFle : Sr2StepFBound S


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: the generic layout core, kind interface (`ModSr2LayCoreDefs`)

Definitions only.
The kind's menu
restriction (e.g. `Sr2laMenuFactor`, `Sr2lvcMenuFactor`) is the kind's own statement about
`K.menu`.

**What the core does** (shared by every kind; concise §3, §5 "Selection rule", (5), §6):
1. *Frame selection* with a pessimistic estimator: greedy over the frame digits, calling the
   kind's estimator procedure (`Sr2lcFam.pe`); the result meets the kind's moment bounds.
2. Writes the frame tables (kind procedure `wFrame`) and the edge table with the tuple classes
   (kind procedure `wEdges`).
3. *Phase selection* (5), by conditional averaging over one phase per point, with one test per
   tuple class `(pop, sig)` and dyadic order `j₀ ≤ w`. It needs neither `b` nor `wc`, so
   `Sr2TupOK.phase` holds for **every** `b, wc`: each class test is at most #tests × its mean,
   and the mean of `I_c(2^{j₀})` is at most `cand_c / 2^{j₀}` because edges join distinct points
   (the first term of (5) is taken at `w − 1`).
4. *Install, run, read*: packs the cyclic-monomial incidence product (`srCyclicMenuIncInst`) from
   the frame and phases, calls the `IncProdRate menu` native, and writes the raw marks
   `own + foreign` into the buckets (`srCyclicMenuCall_ends`, `srCyclicRawAnswer_eq_runSum`).
5. Writes the tuple system (kind procedure `wTups`), then proves `Sr2TupOK` and the cost.

**What a kind supplies** (`Sr2lcKindData`):
* the menu;
* for every small `η > 0` and every instance, a *frame family* `Sr2lcFam`: digits `φ`, frames,
  tuple systems at any phases, the edge ↦ tuple map, and the estimator. Its math is
  `Sr2lcFamOK`: frame soundness (functional incidence pattern, dimensions, price); the score
  inequalities as an estimator (`pe_step`, `pe_init`, `pe_final` ⇒ moments); exactness of the
  tuples against the foreign run-sum; incidence and candidate bounds; the tuple shapes;
* the RAM procedures `Sr2lcKindRam` (estimator, frame writer, edge writer, tuple writer) and
  their cost, at every slack `0 < η ≤ ηmax` (`ram η hη hηm`). Each procedure is claimed only
  for `N0 ≤ N`, with the threshold `(ram η hη hηm).N0` (default `0`).

Points are `(row v, pool a) : Fin numR × Fin nP`. Phases are chosen per *phase class* of
points (`Sr2lcFrame.cls`, `ξ : ℕ → ZMod 2^w` on class indices); edges join distinct classes. A frame sends a point to `(bin, product row)`
and a donor `(v, j)` to a middle index. An *edge* pairs an enabled donor `(v', j)` with a
receiving point `P ≠ (v', π j)` of the same `(bin, row)`. The edges are exactly the foreign
contributions of the product (`srCyclicRawAnswer_eq_runSum`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Frames -/

/-- A **frame realization** on an instance with `numR` rows, `numJ` names and `nP` pools: the
menu entry and tensor power of the product, the `U`-leg table of one block, and the address maps
of points (bin, full product row) and of donors (middle). -/
structure Sr2lcFrame (numR numJ nP : ℕ) where
  ent : List IncFactor × ℕ
  t : ℕ
  Φ : List ℤ
  /-- Number of outer bins: the core runs one product per outer bin (`bin / ACU^t`); the inner
  bin `bin % ACU^t` is the `ACU` coordinate of the product. Dense entries: `ACU = 1`. -/
  nOut : ℕ
  nBin : ℕ
  nRow : ℕ
  nMid : ℕ
  bin : Fin numR × Fin nP → Fin nBin
  row : Fin numR × Fin nP → Fin nRow
  mid : Fin numR → Fin numJ → Fin nMid
  /-- Number of phase classes. -/
  nCls : ℕ
  /-- Phase class of a point: points of one class share a phase (nested unions: `(v, tag a)`;
  single receivers: the point itself). -/
  cls : Fin numR × Fin nP → Fin nCls

namespace Sr2lcFrame

variable {numR numJ nP : ℕ} (F : Sr2lcFrame numR numJ nP)

/-- Per-block dimensions of the frame's menu entry. -/
def dims : ShareDims := incMixDims F.ent.1 F.ent.2

/-- The `t`-th tensor power of the `U`-leg table (`incPhi` of the packed instance). -/
def phi (acu abu cu : ℕ) : ℤ :=
  incPhi ⟨F.dims, incMixUs F.ent.1 F.ent.2, F.t, 1, 0, 0, 0, 0, 0, F.Φ, [], []⟩ acu abu cu


end Sr2lcFrame

/-- **Soundness of a frame** for the instance `inst` and the pool map `π`. These are the
hypotheses of `srCyclicMenuCall_ends` / `srCyclicRawAnswer_eq_runSum` with `route = srRouteFn`:
* the entry is on the menu and the legs fit;
* `Φ` is a 0/1 Kronecker product;
* the outer bin and the middle determine the name (the right array of one outer bin is indexed
  by the middle only);
* `Φ` selects exactly the donor's row suffix, given its prefix. -/
structure Sr2lcFrameOK {numR numI numJ w nP : ℕ} (menu : List (List IncFactor × ℕ))
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) :
    Prop where
  ent : F.ent ∈ menu
  pos : 0 < F.dims.BC ∧ 0 < F.dims.AB ∧ 0 < F.dims.AC ∧ 0 < F.dims.ACU ∧ 0 < F.dims.ABU ∧
    0 < F.dims.CU
  nI : numI ≤ F.dims.BC ^ F.t
  nBin : F.nBin ≤ F.nOut * F.dims.ACU ^ F.t
  nMid : F.nMid ≤ F.dims.AB ^ F.t * F.dims.ABU ^ F.t
  nRow : F.nRow ≤ F.dims.AC ^ F.t * F.dims.CU ^ F.t
  split : IncPhiSplit (incMixUs F.ent.1 F.ent.2) F.dims F.Φ
  lenΦ : F.Φ.length = F.dims.ACU * F.dims.ABU * F.dims.CU
  binΦ : ∀ v ∈ F.Φ, v = 0 ∨ v = 1
  func : ∀ (v₁ v₂ : Fin numR) (j₁ j₂ : Fin numJ), (inst.L v₁ j₁).Nonempty →
    (inst.L v₂ j₂).Nonempty → (F.bin (v₁, π j₁)).val / F.dims.ACU ^ F.t =
      (F.bin (v₂, π j₂)).val / F.dims.ACU ^ F.t → F.mid v₁ j₁ = F.mid v₂ j₂ → j₁ = j₂
  phi_on : ∀ (v : Fin numR) (j : Fin numJ), (inst.L v j).Nonempty →
    F.phi ((F.bin (v, π j)).val % F.dims.ACU ^ F.t) ((F.mid v j).val % F.dims.ABU ^ F.t)
      ((F.row (v, π j)).val % F.dims.CU ^ F.t) = 1
  phi_fun : ∀ (v : Fin numR) (j : Fin numJ), (inst.L v j).Nonempty → ∀ r : Fin F.nRow,
    F.phi ((F.bin (v, π j)).val % F.dims.ACU ^ F.t) ((F.mid v j).val % F.dims.ABU ^ F.t)
        (r.val % F.dims.CU ^ F.t) ≠ 0 →
      r.val / F.dims.CU ^ F.t = (F.row (v, π j)).val / F.dims.CU ^ F.t → r = F.row (v, π j)
  /-- Edges join distinct phase classes (so a random phase difference is uniform). -/
  cls_ne : ∀ (v' : Fin numR) (j : Fin numJ) (v : Fin numR) (a : Fin nP),
    (inst.L v' j).Nonempty → (v', π j) ≠ (v, a) → F.bin (v', π j) = F.bin (v, a) →
      F.row (v', π j) = F.row (v, a) → F.cls (v', π j) ≠ F.cls (v, a)

/-! ## 2. Reads, edges, foreign contributions -/

/-- The read layout of a CSR instance: row offsets and the `(i, e)` of every read position. -/
structure Sr2lcRd (numI w : ℕ) where
  eOff : ℕ → ℕ
  eI : ℕ → Fin numI
  eD : ℕ → ZMod (2 ^ w)

/-- The read layout of a CSR. -/
def Sr2lcRd.ofCsr {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) : Sr2lcRd numI w :=
  ⟨csr.eOff, csr.eI, csr.eD⟩

/-- An edge `(v', j, v, a)`: enabled donor `(v', j)`, receiving point `(v, a)`. -/
abbrev Sr2lcEdge (numR numJ nP : ℕ) := Fin numR × Fin numJ × Fin numR × Fin nP

/-- **The edges of a frame**: enabled donors and distinct receiving points with the same key. -/
def sr2lcEdges {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) : Finset (Sr2lcEdge numR numJ nP) :=
  Finset.univ.filter fun x =>
    (inst.L x.1 x.2.1).Nonempty ∧ (x.1, π x.2.1) ≠ (x.2.2.1, x.2.2.2) ∧
      F.bin (x.1, π x.2.1) = F.bin (x.2.2.1, x.2.2.2) ∧
      F.row (x.1, π x.2.1) = F.row (x.2.2.1, x.2.2.2)

/-- **Foreign donor records** at read `(v, i, e)` and pool `a` under phases `ξ`: the run-sum of
the product minus the own point (concise (2): `e + l − ξ_D + ξ_P = T(i, j)`). -/
def sr2lcFor {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (ξ : ℕ → ZMod (2 ^ w))
    (v : Fin numR) (i : Fin numI) (e : ZMod (2 ^ w)) (a : Fin nP) :
    Finset (Fin numR × Fin numJ × ZMod (2 ^ w)) :=
  Finset.univ.filter fun q =>
    (q.1, q.2.1, v, a) ∈ sr2lcEdges inst π F ∧ q.2.2 ∈ inst.L q.1 q.2.1 ∧
      e + (q.2.2 - ξ (F.cls (q.1, π q.2.1)).val + ξ (F.cls (v, a)).val) = inst.T i q.2.1

/-- Incidence at order `2^{w'}` of the edges with tuple index `τ`: the triples (edge, read
position of the receiving row, donor key) that solve (2) modulo `2^{w'}`. -/
def sr2lcInc {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w)
    (ξ : ℕ → ZMod (2 ^ w)) (etup : Sr2lcEdge numR numJ nP → ℕ) (τ w' : ℕ)
    (hw : w' ≤ w) : ℕ :=
  ∑ x ∈ (sr2lcEdges inst π F).filter (fun x => etup x = τ),
    ∑ p ∈ Finset.Ico (rd.eOff x.2.2.1.val) (rd.eOff (x.2.2.1.val + 1)),
      ((inst.L x.1 x.2.1).filter fun l =>
        reduceMod hw (rd.eD p + (l - ξ (F.cls (x.1, π x.2.1)).val + ξ (F.cls (x.2.2.1, x.2.2.2)).val)) =
          reduceMod hw (inst.T (rd.eI p) x.2.1)).card

/-- Candidate triples of tuple `τ`: (edge, read of the receiving row, donor key), for any phases. -/
def sr2lcCand {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w)
    (etup : Sr2lcEdge numR numJ nP → ℕ) (τ : ℕ) : ℕ :=
  ∑ x ∈ (sr2lcEdges inst π F).filter (fun x => etup x = τ),
    (rd.eOff (x.2.2.1.val + 1) - rd.eOff x.2.2.1.val) * (inst.L x.1 x.2.1).card

/-- **The core's own work** on frame `F` with `nT` tuples: the bucket writes and per-bin query
lists (`(eOff numR + 1)(nP + 1)`), the donor, point, decode and bin tables (`numR (numJ + nP)`),
the `nOut` bins, the `nT` tuple headers, and the folded histograms at all orders `2^{j₀}` with the
value-wise greedy phase scan (`(w + 1) 2^w (numR numJ + Σ_edges |L(donor)|)`). -/
def sr2lcWork {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) (F : Sr2lcFrame numR numJ nP) (nT : ℕ) : ℕ :=
  (rd.eOff numR + 1) * (nP + 1) + numR * (numJ + nP) + F.nOut + nT +
    (w + 1) * 2 ^ w * (numR * numJ + ∑ x ∈ sr2lcEdges inst π F, (inst.L x.1 x.2.1).card)

/-- The phase-independent shape of a tuple: population, crossing counts, sizes, donor mass. -/
def sr2lcShape {numR numJ w nP : ℕ} (c : Sr2Tup numR numJ w nP) :
    ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (c.pop, c.sig, c.cR, c.cI, c.cJ, c.ti.capA, c.lMass)

/-- The moment sum of population `p` and alternative `α` (the left side of
`Sr2TupOK.moment`). -/
noncomputable def sr2lcMoment (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
    {numR numJ w nP : ℕ} (sys : List (Sr2Tup numR numJ w nP)) (p α : ℕ) : ℝ :=
  ((sys.filter fun c => c.pop = p).map fun c =>
    sr2stOmega N (sr2stChild S L N es c.sig c.pop false) c *
      (N : ℝ) ^ (-((L.usig N p α c.sig : ℚ) : ℝ))).sum

/-- `C (log N + 1)^K N^r`. -/
noncomputable def sr2lcPow (C : ℝ) (K : ℕ) (N : ℕ) (r : ℚ) : ℝ :=
  C * (Real.log (N : ℝ) + 1) ^ K * (N : ℝ) ^ ((r : ℚ) : ℝ)

/-- The `keycls` slack: a bound at `k + η` gives the `Sr2lcFamOK.keycls` bound at
`k + sr2LSlack / 4 + η`. -/
theorem sr2lcPow_keycls_le {C : ℝ} (hC : 0 ≤ C) (K : ℕ) {N : ℕ} (hN : 1 ≤ N) (k η : ℚ) :
    sr2lcPow C K N (k + η) ≤ sr2lcPow C K N (k + sr2LSlack / 4 + η) := by
  unfold sr2lcPow
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 ≤ Real.log (N : ℝ) + 1 := by have := Real.log_nonneg hN1; linarith
  have hs : (0 : ℚ) ≤ sr2LSlack / 4 := by sr2_slack
  have hr : (N : ℝ) ^ (((k + η : ℚ)) : ℝ) ≤ (N : ℝ) ^ (((k + sr2LSlack / 4 + η : ℚ)) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by exact_mod_cast (show k + η ≤ k + sr2LSlack / 4 + η
      by linarith))
  exact mul_le_mul_of_nonneg_left hr (by positivity)

/-- `sr2lcPow` is monotone in the exponent (`N ≥ 1`, `C ≥ 0`). With `r' = r + sr2LSlack / 4`
this turns a moment bound at `F − gain + η` into the `Sr2lcFamOK.pe_final` form. -/
theorem sr2lcPow_mono {C : ℝ} (hC : 0 ≤ C) (K : ℕ) {N : ℕ} (hN : 1 ≤ N) {r r' : ℚ}
    (h : r ≤ r') : sr2lcPow C K N r ≤ sr2lcPow C K N r' := by
  unfold sr2lcPow
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 ≤ Real.log (N : ℝ) + 1 := by have := Real.log_nonneg hN1; linarith
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hN1 (by exact_mod_cast h)) (by positivity)

/-- `srExpSizeExact` is monotone in the exponent (also for negative exponents). -/
theorem sr2lcSize_mono (n : ℕ) {a b : ℚ} (hab : a ≤ b) :
    srExpSizeExact n a ≤ srExpSizeExact n b := by
  rcases le_or_gt 0 a with ha | ha
  · exact srExpSizeExact_mono n ha hab
  · unfold srExpSizeExact
    have h0 : srDyadicExpExact (Nat.log2 n) a = 0 := by
      unfold srDyadicExpExact
      have : a.num.toNat = 0 := Int.toNat_eq_zero.mpr (le_of_lt (Rat.num_neg.mpr ha))
      simp [this]
    rw [h0]
    exact Nat.one_le_two_pow

/-- The size slack: a size bound at `a + η` gives the `Sr2lcFamOK.sizes` form `a + σ/4 + η`. -/
theorem sr2lcSize_slack_le (n : ℕ) (a η : ℚ) :
    srExpSizeExact n (a + η) ≤ srExpSizeExact n (a + sr2LSlack / 4 + η) :=
  sr2lcSize_mono n (by
    have : (0 : ℚ) ≤ sr2LSlack := by sr2_slack
    linarith)

/-- A size triple at `+ η` gives the `Sr2lcFamOK.sizes` triple at `+ σ/4 + η`. -/
theorem sr2lcSizes_slack {N cI cJ capA : ℕ} {cs : Sr2Lists} {η : ℚ}
    (h : cI ≤ srExpSizeExact N (cs.A - cs.X + η) ∧ cJ ≤ srExpSizeExact N (cs.B - cs.G + η) ∧
      capA ≤ srExpSizeExact N (cs.A + η)) :
    cI ≤ srExpSizeExact N (cs.A - cs.X + sr2LSlack / 4 + η) ∧
      cJ ≤ srExpSizeExact N (cs.B - cs.G + sr2LSlack / 4 + η) ∧
      capA ≤ srExpSizeExact N (cs.A + sr2LSlack / 4 + η) :=
  ⟨h.1.trans (sr2lcSize_slack_le _ _ _), h.2.1.trans (sr2lcSize_slack_le _ _ _),
    h.2.2.trans (sr2lcSize_slack_le _ _ _)⟩

/-! ## 3. Frame families -/

/-- **A frame family on one instance**: frames indexed by `nd` digits of range `rad`, the tuple
system of every frame at every phase assignment, the edge ↦ tuple-index map, and a pessimistic
estimator `pe` on digit prefixes with threshold `peB`.

**Pool box** (a′): frames and edges live on the box `Fin numR × Fin nPv` with `nP ≤ nPv`. Box
points `(v, a)` with `a ≥ nP` are *virtual* receivers (nested unions: a label `g` of row `v`);
donors sit at `(v', π j)` cast into the box (`Sr2lcFam.pv`). Reads are queried only at real pools
`a < nP`. Single-receiver kinds take `nPv = nP`. -/
structure Sr2lcFam (numR numJ w nP : ℕ) where
  nd : ℕ
  rad : ℕ
  /-- Pool-box width. -/
  nPv : ℕ
  hPv : nP ≤ nPv
  frame : (Fin nd → Fin rad) → Sr2lcFrame numR numJ nPv
  tups : (Fin nd → Fin rad) → (ℕ → ZMod (2 ^ w)) → List (Sr2Tup numR numJ w nP)
  etup : (Fin nd → Fin rad) → Sr2lcEdge numR numJ nPv → ℕ
  pe : List ℕ → ℕ
  peB : ℕ
  /-- Index of the histogram tile covering the instance (in the kind's tile list, `tile_at`). -/
  si : ℕ
  /-- The histogram tile `(rows, inner, cols)` exponents. -/
  tile : ℚ × ℚ × ℚ

/-- The pool map cast into the pool box. -/
def Sr2lcFam.pv {numR numJ w nP : ℕ} (fam : Sr2lcFam numR numJ w nP) (π : Fin numJ → Fin nP) :
    Fin numJ → Fin fam.nPv :=
  fun j => Fin.castLE fam.hPv (π j)

/-- A real pool as a box pool. -/
def Sr2lcFam.box {numR numJ w nP : ℕ} (fam : Sr2lcFam numR numJ w nP) (a : Fin nP) :
    Fin fam.nPv :=
  Fin.castLE fam.hPv a

/-- The digit list of a frame index. -/
def sr2lcDigits {nd rad : ℕ} (φ : Fin nd → Fin rad) : List ℕ := List.ofFn fun s => (φ s).val

/-- Zero phases. -/
def sr2lcξ0 {w : ℕ} : ℕ → ZMod (2 ^ w) := fun _ => 0

/-- **The math a kind proves about its family** on one instance. The data: base `N`,
parameters `es`, slack `η`, constants `C0, K0`; write `xs = es.map (srExchRate N)` and
`F = sr2fsF (S.st xs)`.
* Every φ-indexed field is required only at *good* digits, `pe φ ≤ peB` (the core only uses
  the greedy choice). Frames: sound; product price and table sizes within `N^{F − d + η}`; `M t = O(log N)`.
* Key classes have at most `N^{k + η}` points (each donor has `≤ N^k` receivers).
* Tuples, at every phase assignment:
  * the shape is independent of the phases;
  * they are exact against the foreign run-sum;
  * incidence `redI ≤ sr2lcInc` and candidates `≤ N^η ω`;
  * they satisfy the shape fields of `Sr2TupOK`;
  * crossing counts are `O(log N)`, and read preimages are read positions.
* The edge map hits tuple indices.
* The **score inequalities**, as an estimator: from every prefix some digit does not increase
  `pe`; `pe [] ≤ peB`; and a full frame with `pe ≤ peB` meets every moment bound. -/
structure Sr2lcFamOK (S : Sr2NodeSpec) (L : Sr2LaySpec) (menu : List (List IncFactor × ℕ))
    (N : ℕ) (es : List ℕ) (η : ℚ) (C0 : ℝ) (K0 : ℕ) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    (fam : Sr2lcFam numR numJ w nP) : Prop where
  rad_pos : 0 < fam.rad
  frame : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → Sr2lcFrameOK menu inst (fam.pv π) (fam.frame φ)
  price : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ((fam.frame φ).nOut : ℝ) * (2 : ℝ) ^ ((((fam.frame φ).ent.2 * (fam.frame φ).t : ℕ) : ℝ) *
      incMixPrice (fam.frame φ).ent.1) * (2 : ℝ) ^ w ≤
    sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + η)
  tlog : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → (fam.frame φ).ent.2 * (fam.frame φ).t ≤ K0 * (Nat.log2 N + 1)
  /-- The tensor power is `O(log N)`, and coefficients `numR·numJ` fit the product's bound
  `Bd ≤ 2^{M t κ}` at `κ = K0`. -/
  tsz : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → (fam.frame φ).t ≤ K0 * (Nat.log2 N + 1) ∧
    numR * numJ ≤ 2 ^ ((fam.frame φ).ent.2 * (fam.frame φ).t * K0)
  /-- **Histogram product** (dense rectangular, the phase histograms): the instance fits the tile
  `fam.tile`, and its price `N^{matrixCurve} · 2^w` is within the budget. -/
  hist : numR ≤ srExpSizeExact N fam.tile.1 ∧ numI ≤ srExpSizeExact N fam.tile.2.1 ∧
    numJ ≤ srExpSizeExact N fam.tile.2.2 ∧
    (N : ℝ) ^ (matrixCurve (fam.tile.1 : ℝ) (fam.tile.2.1 : ℝ) (fam.tile.2.2 : ℝ)) * (2 : ℝ) ^ w ≤
      sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + η)
  isize : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ((fam.frame φ).nOut : ℝ) * (incSize (fam.frame φ).dims (fam.frame φ).t (2 * 2 ^ w) : ℝ) ≤
    sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + η)
  keycls : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ∀ (D : Fin numR × Fin fam.nPv),
    (((Finset.univ.filter fun P =>
        (fam.frame φ).bin P = (fam.frame φ).bin D ∧ (fam.frame φ).row P = (fam.frame φ).row D).card :
        ℕ) : ℝ) ≤
      sr2lcPow C0 K0 N (L.k (es.map (srExchRate N)) + sr2LSlack / 4 + η)
  shape : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ∀ ξ, (fam.tups φ ξ).map sr2lcShape = (fam.tups φ sr2lcξ0).map sr2lcShape
  exact_cnt : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ∀ ξ (v : Fin numR) (p : ℕ), rd.eOff v.val ≤ p → p < rd.eOff (v.val + 1) →
    ∀ a : Fin nP, sr2stFCnt (fam.tups φ ξ) p a =
      (sr2lcFor inst (fam.pv π) (fam.frame φ) ξ v (rd.eI p) (rd.eD p) (fam.box a)).card
  exact_sum : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ∀ ξ (v : Fin numR) (p : ℕ), rd.eOff v.val ≤ p → p < rd.eOff (v.val + 1) →
    ∀ a : Fin nP, sr2stFSum (fam.tups φ ξ) p a =
      ∑ q ∈ sr2lcFor inst (fam.pv π) (fam.frame φ) ξ v (rd.eI p) (rd.eD p) (fam.box a), q.2.1.val
  etup_lt : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ∀ x ∈ sr2lcEdges inst (fam.pv π) (fam.frame φ),
    fam.etup φ x < (fam.tups φ sr2lcξ0).length
  inc : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ∀ ξ τ (hτ : τ < (fam.tups φ ξ).length) (w' : ℕ) (hw : w' ≤ w),
    ((fam.tups φ ξ)[τ]).redI w' hw ≤ sr2lcInc inst (fam.pv π) (fam.frame φ) rd ξ (fam.etup φ) τ w' hw
  cand : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ∀ τ (hτ : τ < (fam.tups φ sr2lcξ0).length),
    (sr2lcCand inst (fam.pv π) (fam.frame φ) rd (fam.etup φ) τ : ℝ) ≤
      sr2lcPow C0 K0 N (sr2LSlack / 4 + η) *
        sr2stOmega N (sr2stChild S L N es ((fam.tups φ sr2lcξ0)[τ]).sig
          ((fam.tups φ sr2lcξ0)[τ]).pop false) ((fam.tups φ sr2lcξ0)[τ])
  /-- The core's own work (`sr2lcWork`) is within the budget. -/
  work : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB →
    (sr2lcWork inst (fam.pv π) rd (fam.frame φ) (fam.tups φ sr2lcξ0).length : ℝ) ≤
      sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + η)
  pop_lt : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ∀ ξ, ∀ c ∈ fam.tups φ ξ, c.pop < L.np
  sig_len : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ∀ ξ, ∀ c ∈ fam.tups φ ξ, c.sig.length = L.nb
  sig_le : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ∀ ξ, ∀ c ∈ fam.tups φ ξ, ∀ σ ∈ c.sig, σ ≤ K0 * (Nat.log2 N + 1)
  child_R : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ∀ ξ, ∀ c ∈ fam.tups φ ξ, 0 ≤ (sr2stChild S L N es c.sig c.pop false).R
  /-- The unswapped child state has `G ≤ B` and `G ≤ A` (passed to `Sr2TupOK.child_G`). -/
  child_G : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ∀ ξ, ∀ c ∈ fam.tups φ ξ,
    (sr2stChild S L N es c.sig c.pop false).G ≤ (sr2stChild S L N es c.sig c.pop false).B ∧
      (sr2stChild S L N es c.sig c.pop false).G ≤ (sr2stChild S L N es c.sig c.pop false).A
  pre_ne : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ∀ ξ, ∀ c ∈ fam.tups φ ξ,
    (∀ ρ i' e, e ∈ c.ti.E ρ i' → (c.ePre ρ i' e).Nonempty) ∧
      (∀ ρ j' l, l ∈ c.ti.L ρ j' → (c.lPre ρ j' l).Nonempty)
  sizes : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ∀ ξ, ∀ c ∈ fam.tups φ ξ,
    let cs := sr2stChild S L N es c.sig c.pop false
    c.cI ≤ srExpSizeExact N (cs.A - cs.X + sr2LSlack / 4 + η) ∧
      c.cJ ≤ srExpSizeExact N (cs.B - cs.G + sr2LSlack / 4 + η) ∧
      c.ti.capA ≤ srExpSizeExact N (cs.A + sr2LSlack / 4 + η)
  epre_lt : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ∀ ξ, ∀ c ∈ fam.tups φ ξ, ∀ ρ i' e, ∀ q ∈ c.ePre ρ i' e, q.1 < rd.eOff numR
  pe_step : ∀ pre : List ℕ, pre.length < fam.nd → (∀ x ∈ pre, x < fam.rad) →
    ∃ d < fam.rad, fam.pe (pre ++ [d]) ≤ fam.pe pre
  pe_init : fam.pe [] ≤ fam.peB
  pe_word : ∀ pre : List ℕ, fam.pe pre ≤ N ^ K0
  /-- Uniform sizes: digits, radix, at good frames the class and outer-bin counts, and the
  pool-box width. -/
  sz : fam.nd ≤ N ^ K0 ∧ fam.rad ≤ N ^ K0 ∧ (∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB →
    ((fam.frame φ).nCls ≤ N ^ K0 ∧ (fam.frame φ).nOut ≤ N ^ K0 ∧
      (fam.frame φ).nCls ≤ numR * fam.nPv)) ∧ fam.nPv ≤ N ^ K0
  /-- Moments at a good frame, with the fixed slack `sr2LSlack / 4` (absorbed by the return (6),
  `Sr2StepData.hret`); a kind proving `F − gain + η` gets it by `sr2lcPow_keycls_le`. -/
  pe_final : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ∀ p < L.np, ∀ α < L.na p,
    sr2lcMoment S L N es (fam.tups φ sr2lcξ0) p α ≤
      sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) -
        L.gain p α (es.map (srExchRate N)) + sr2LSlack / 4 + η)

/-! ## 4. Memory formats of the kind procedures -/

/-- Common argument prefix of the kind procedures (the tally arguments up to `SLOTS`). -/
def sr2lcArgs {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (N nP POOL SLOTS : ℕ) : List ℤ :=
  [(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++ sr2stCsrArgs csr ++
    [(nP : ℤ), (POOL : ℤ), (SLOTS : ℤ)]

/-- Frame digits at `FR`. -/
def Sr2lcDigitsAt (μ : ℕ → ℤ) (FR : ℕ) (ds : List ℕ) : Prop :=
  ∀ s (hs : s < ds.length), μ (FR + s) = (ds[s] : ℤ)

/-- A frame in memory at `OUT`. The header is `[menu index, t, nBin, nRow, nMid, BIN, ROW, MID,
PHI, nCls, PCL, nOut]`, followed by the tables `BIN[v·nP + a]`, `ROW[v·nP + a]`, `MID[v·numJ + j]`,
`Φ` and the phase classes `PCL[v·nP + a]` at the stored addresses. -/
def Sr2lcFrameAt {numR numJ nP : ℕ} (μ : ℕ → ℤ) (OUT : ℕ) (menu : List (List IncFactor × ℕ))
    (F : Sr2lcFrame numR numJ nP) : Prop :=
  ∃ (ie BIN ROW MID PHI PCL : ℕ), menu[ie]? = some F.ent ∧
    μ OUT = (ie : ℤ) ∧ μ (OUT + 1) = (F.t : ℤ) ∧ μ (OUT + 2) = (F.nBin : ℤ) ∧
    μ (OUT + 3) = (F.nRow : ℤ) ∧ μ (OUT + 4) = (F.nMid : ℤ) ∧ μ (OUT + 5) = (BIN : ℤ) ∧
    μ (OUT + 6) = (ROW : ℤ) ∧ μ (OUT + 7) = (MID : ℤ) ∧ μ (OUT + 8) = (PHI : ℤ) ∧
    μ (OUT + 9) = (F.nCls : ℤ) ∧ μ (OUT + 10) = (PCL : ℤ) ∧ μ (OUT + 11) = (F.nOut : ℤ) ∧
    (∀ (v : Fin numR) (a : Fin nP), μ (PCL + v.val * nP + a.val) = ((F.cls (v, a)).val : ℤ)) ∧
    (∀ (v : Fin numR) (a : Fin nP), μ (BIN + v.val * nP + a.val) = ((F.bin (v, a)).val : ℤ)) ∧
    (∀ (v : Fin numR) (a : Fin nP), μ (ROW + v.val * nP + a.val) = ((F.row (v, a)).val : ℤ)) ∧
    (∀ (v : Fin numR) (j : Fin numJ), μ (MID + v.val * numJ + j.val) = ((F.mid v j).val : ℤ)) ∧
    Seg μ PHI F.Φ

/-- The frame is stored inside `[OUT, END)`. -/
def Sr2lcFrameLoc {numR numJ nP : ℕ} (μ : ℕ → ℤ) (OUT END : ℕ)
    (menu : List (List IncFactor × ℕ)) (F : Sr2lcFrame numR numJ nP) : Prop :=
  ∀ μ'' : ℕ → ℤ, (∀ a, OUT ≤ a → a < END → μ'' a = μ a) → Sr2lcFrameAt μ'' OUT menu F

/-- The edge table at `EDG` and the class table at `CLS`.
* Edge table: a count, then 5 words `(v', j, v, a, τ)` per edge. Every edge of the frame occurs
  exactly once, with its tuple index.
* Class table: a count, then `1 + nb` words `(pop, sig…)` per tuple. -/
def Sr2lcEdgesAt {numR numI numJ w nP : ℕ} (μ : ℕ → ℤ) (EDG CLS nb : ℕ)
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP)
    (etup : Sr2lcEdge numR numJ nP → ℕ) (cls : List (ℕ × List ℕ)) : Prop :=
  ∃ lst : List (Sr2lcEdge numR numJ nP), lst.Nodup ∧ lst.toFinset = sr2lcEdges inst π F ∧
    μ EDG = (lst.length : ℤ) ∧
    (∀ q (hq : q < lst.length),
      μ (EDG + 1 + 5 * q) = ((lst[q]).1.val : ℤ) ∧
      μ (EDG + 1 + 5 * q + 1) = ((lst[q]).2.1.val : ℤ) ∧
      μ (EDG + 1 + 5 * q + 2) = ((lst[q]).2.2.1.val : ℤ) ∧
      μ (EDG + 1 + 5 * q + 3) = ((lst[q]).2.2.2.val : ℤ) ∧
      μ (EDG + 1 + 5 * q + 4) = (etup lst[q] : ℤ)) ∧
    μ CLS = (cls.length : ℤ) ∧
    ∀ τ (hτ : τ < cls.length), μ (CLS + 1 + (1 + nb) * τ) = ((cls[τ]).1 : ℤ) ∧
      (cls[τ]).2.length = nb ∧
      ∀ r (hr : r < (cls[τ]).2.length), μ (CLS + 1 + (1 + nb) * τ + 1 + r) = ((cls[τ]).2[r] : ℤ)

/-- The edge and class tables are stored inside `[EDG, END)`. -/
def Sr2lcEdgesLoc {numR numI numJ w nP : ℕ} (μ : ℕ → ℤ) (EDG CLS nb END : ℕ)
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP)
    (etup : Sr2lcEdge numR numJ nP → ℕ) (cls : List (ℕ × List ℕ)) : Prop :=
  ∀ μ'' : ℕ → ℤ, (∀ a, EDG ≤ a → a < END → μ'' a = μ a) →
    Sr2lcEdgesAt μ'' EDG CLS nb inst π F etup cls

/-- Class phases at `PH`: `PH[c] = ξ c` for `c < nCls`. -/
def Sr2lcPhasesAt {w : ℕ} (μ : ℕ → ℤ) (PH nCls : ℕ) (ξ : ℕ → ZMod (2 ^ w)) : Prop :=
  ∀ c < nCls, μ (PH + c) = ((ξ c).val : ℤ)

/-- Common preconditions of a kind procedure on an instance: the tally preconditions at `η`,
with `BASE` as the start of free space. -/
structure Sr2lcPre {numR numI numJ w nP : ℕ} (S : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ) (lim : Limits)
    (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ) : Prop where
  dom : S.dom (es.map (srExchRate N))
  size : Sr2SizeEta N (S.st (es.map (srExchRate N))) η inst
  ord : Sr2TightOrd N (S.w (es.map (srExchRate N))) w
  pool : Sr2PoolIn μ N (S.st (es.map (srExchRate N))) (S.w (es.map (srExchRate N))) η π POOL SLOTS
  room : Sr2Room csr lim BASE
  pool_below : POOL + numJ ≤ BASE

/-- The family map type: a frame family for every base, parameters, instance, pool map and read
layout. -/
abbrev Sr2lcFamMap :=
  (N : ℕ) → List ℕ → {numR numI numJ w nP : ℕ} → SrListInst numR numI numJ w →
    (Fin numJ → Fin nP) → Sr2lcRd numI w → Sr2lcFam numR numJ w nP

/-! ## 5. The RAM procedures of a kind -/

/-- **RAM procedures of a kind** for the family map `fam` at slack `η`. All four procedures read
the instance (CSR, pool map) and their input tables below their output address. They write
only at or above that address, and they are timed by `T* N es`.
* `dims`: args `sr2lcArgs ++ [OUT] ++ es`. Writes `nd`, `rad`, `si`, `nPv` at `OUT … OUT + 3`.
* `pe`: args `sr2lcArgs ++ [k, FR, BASE] ++ es`, with the prefix digits at `FR`. Returns
  `pe prefix`.
* `wFrame`: args `… ++ [FR, OUT] ++ es`, with the digits of `φ` at `FR`. Writes frame `φ` in
  `[OUT, END)` and returns `END`.
* `wEdges`: args `… ++ [FR, OUTC, EDG] ++ es`. Writes the edge table at `EDG` and the class
  table of `tups φ ξ0` at `CLS`, inside `[EDG, END)`. Stores `CLS` at `OUTC < EDG` and returns
  `END`.
* `wTups`: args `… ++ [FR, PH, TUP] ++ es`, with the class phases at `PH`. Writes the tuple system
  `tups φ ξ` in `[TUP, TEND)` and returns `TEND`. -/
structure Sr2lcKindRam (S : Sr2NodeSpec) (L : Sr2LaySpec) (menu : List (List IncFactor × ℕ))
    (η : ℚ) (fam : Sr2lcFamMap) where
  P : Program
  iPe : ℕ
  iFrame : ℕ
  iEdges : ℕ
  iTups : ℕ
  iDims : ℕ
  /-- Size threshold: the procedures are claimed only for `N0 ≤ N` (default `0`). -/
  N0 : ℕ := 0
  need : List ℕ → Need
  hneed : PolyNeedN need
  Tpe : ℕ → List ℕ → ℕ
  Tfr : ℕ → List ℕ → ℕ
  Ted : ℕ → List ℕ → ℕ
  Ttu : ℕ → List ℕ → ℕ
  Tdm : ℕ → List ℕ → ℕ
  dims : ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS OUT : ℕ),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUT →
      (need [N, numR, numI, numJ, 2 ^ w]).Ok lim OUT dp →
      Meets lim (P ++ R) iDims dp
        (sr2lcArgs csr N nP POOL SLOTS ++ [(OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
        (Tdm N es)
        (fun _ μ' => μ' OUT = ((fam N es inst π (Sr2lcRd.ofCsr csr)).nd : ℤ) ∧
          μ' (OUT + 1) = ((fam N es inst π (Sr2lcRd.ofCsr csr)).rad : ℤ) ∧
          μ' (OUT + 2) = ((fam N es inst π (Sr2lcRd.ofCsr csr)).si : ℤ) ∧
          μ' (OUT + 3) = ((fam N es inst π (Sr2lcRd.ofCsr csr)).nPv : ℤ) ∧
          ∀ a < OUT, μ' a = μ a)
  pe : ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS FR BASE : ℕ) (pre : List ℕ),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
      pre.length ≤ (fam N es inst π (Sr2lcRd.ofCsr csr)).nd →
      (∀ x ∈ pre, x < (fam N es inst π (Sr2lcRd.ofCsr csr)).rad) →
      Sr2lcDigitsAt μ FR pre → FR + (fam N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ BASE →
      (need [N, numR, numI, numJ, 2 ^ w]).Ok lim BASE dp →
      Meets lim (P ++ R) iPe dp
        (sr2lcArgs csr N nP POOL SLOTS ++ [(pre.length : ℤ), (FR : ℤ), (BASE : ℤ)] ++
          es.map (fun e : ℕ => (e : ℤ))) μ
        (Tpe N es)
        (fun res μ' => res = ((fam N es inst π (Sr2lcRd.ofCsr csr)).pe pre : ℤ) ∧
          ∀ a < BASE, μ' a = μ a)
  wFrame : ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS FR OUT : ℕ)
      (φ : Fin (fam N es inst π (Sr2lcRd.ofCsr csr)).nd →
        Fin (fam N es inst π (Sr2lcRd.ofCsr csr)).rad),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUT →
      (fam N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤ (fam N es inst π (Sr2lcRd.ofCsr csr)).peB →
      Sr2lcDigitsAt μ FR (sr2lcDigits φ) → FR + (fam N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ OUT →
      (need [N, numR, numI, numJ, 2 ^ w]).Ok lim OUT dp →
      Meets lim (P ++ R) iFrame dp
        (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++
          es.map (fun e : ℕ => (e : ℤ))) μ
        (Tfr N es)
        (fun res μ' => ∃ END : ℕ, res = (END : ℤ) ∧ OUT ≤ END ∧
          END ≤ OUT + (need [N, numR, numI, numJ, 2 ^ w]).cells ∧
          Sr2lcFrameLoc μ' OUT END menu ((fam N es inst π (Sr2lcRd.ofCsr csr)).frame φ) ∧
          ∀ a < OUT, μ' a = μ a)
  wEdges : ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS FR OUTC EDG : ℕ)
      (φ : Fin (fam N es inst π (Sr2lcRd.ofCsr csr)).nd →
        Fin (fam N es inst π (Sr2lcRd.ofCsr csr)).rad),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUTC →
      (fam N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤ (fam N es inst π (Sr2lcRd.ofCsr csr)).peB →
      Sr2lcDigitsAt μ FR (sr2lcDigits φ) →
      FR + (fam N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ OUTC → OUTC < EDG →
      (need [N, numR, numI, numJ, 2 ^ w]).Ok lim EDG dp →
      Meets lim (P ++ R) iEdges dp
        (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
          es.map (fun e : ℕ => (e : ℤ))) μ
        (Ted N es)
        (fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧ EDG ≤ CLS ∧
          CLS ≤ END ∧ END ≤ EDG + (need [N, numR, numI, numJ, 2 ^ w]).cells ∧
          Sr2lcEdgesLoc μ' EDG CLS L.nb END inst
            ((fam N es inst π (Sr2lcRd.ofCsr csr)).pv π)
            ((fam N es inst π (Sr2lcRd.ofCsr csr)).frame φ)
            ((fam N es inst π (Sr2lcRd.ofCsr csr)).etup φ)
            (((fam N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0).map fun c => (c.pop, c.sig)) ∧
          (∀ a < EDG, a ≠ OUTC → μ' a = μ a))
  wTups : ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS FR PH TUP : ℕ)
      (φ : Fin (fam N es inst π (Sr2lcRd.ofCsr csr)).nd →
        Fin (fam N es inst π (Sr2lcRd.ofCsr csr)).rad)
      (ξ : ℕ → ZMod (2 ^ w)),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS TUP →
      (fam N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤ (fam N es inst π (Sr2lcRd.ofCsr csr)).peB →
      Sr2lcDigitsAt μ FR (sr2lcDigits φ) → FR + (fam N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ TUP →
      Sr2lcPhasesAt μ PH ((fam N es inst π (Sr2lcRd.ofCsr csr)).frame φ).nCls ξ →
      PH + ((fam N es inst π (Sr2lcRd.ofCsr csr)).frame φ).nCls ≤ TUP →
      (need [N, numR, numI, numJ, 2 ^ w]).Ok lim TUP dp →
      Meets lim (P ++ R) iTups dp
        (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (PH : ℤ), (TUP : ℤ)] ++
          es.map (fun e : ℕ => (e : ℤ))) μ
        (Ttu N es)
        (fun res μ' => ∃ TEND : ℕ, res = (TEND : ℤ) ∧ TUP ≤ TEND ∧
          TEND ≤ TUP + (need [N, numR, numI, numJ, 2 ^ w]).cells ∧
          Sr2TupMemLoc μ' TUP TEND ((fam N es inst π (Sr2lcRd.ofCsr csr)).tups φ ξ) ∧
          ∀ a < TUP, μ' a = μ a)

/-! ## 6. Kind data -/

/-- **Kind data**: everything a layout kind supplies to the generic core.
* A menu of factors (the kind states and proves its own restriction on them).
* For every small slack `η > 0`, a frame-family map with its math: `Sr2lcFamOK` at slack
  `kη · η`, on every instance that meets the tally preconditions at `η`.
* Its RAM procedures, and their cost within `N^{F − d + kη·η}`. -/
structure Sr2lcKindData (S : Sr2NodeSpec) (L : Sr2LaySpec) where
  menu : List (List IncFactor × ℕ)
  /-- Parameter arity of the node family (the core forwards `es` to the kind procedures with
  fixed-arity calls); set from the step data, `m := D.m`, `har := D.har`. -/
  m : ℕ
  har : Sr2Arity S m
  /-- Slack multiplier: inputs inflated by `η` give outputs within `kη · η`. -/
  kη : ℕ
  /-- Histogram tiles at slack `η`: a finite list of positive `(rows, inner, cols)` exponents;
  every family's tile is the entry at its index `si`. -/
  tiles : ℚ → List (ℚ × ℚ × ℚ)
  tiles_pos : ∀ η, ∀ s ∈ tiles η, 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2
  /-- The frame-family map at slack `η`. -/
  fam : ℚ → Sr2lcFamMap
  /-- The largest slack the math is claimed for (the core only uses tiny slacks). -/
  ηmax : ℚ := 1
  ηmax_pos : 0 < ηmax := by norm_num
  /-- The math, on every instance with the tally preconditions, at every slack in `(0, ηmax]`. -/
  famOK : ∀ η : ℚ, 0 < η → η ≤ ηmax → ∃ (N0 : ℕ) (C0 : ℝ) (K0 : ℕ), 1 ≤ N0 ∧ 0 ≤ C0 ∧
    ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
      Sr2lcFamOK S L menu N es (kη * η) C0 K0 inst π (Sr2lcRd.ofCsr csr)
        (fam η N es inst π (Sr2lcRd.ofCsr csr))
  tile_at : ∀ (η : ℚ) (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w),
    (tiles η)[(fam η N es inst π rd).si]? = some (fam η N es inst π rd).tile
  /-- The RAM procedures at every slack `0 < η ≤ ηmax` (each with its own size threshold
  `(ram η hη hηm).N0`). -/
  ram : ∀ η : ℚ, 0 < η → η ≤ ηmax → Sr2lcKindRam S L menu η (fam η)
  /-- Their cost: `nd · rad` estimator calls (plus one step each), the dimensions, one frame, one edge table, one tuple system.
  Only at slacks `η ≤ ηmax` (as `famOK`). -/
  cost : ∀ (η : ℚ) (hη : 0 < η) (hηm : η ≤ ηmax), ∃ (N0 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ (N : ℕ) (es : List ℕ)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (rd : Sr2lcRd numI w), N0 ≤ N → S.dom (es.map (srExchRate N)) →
    (((fam η N es inst π rd).nd * (fam η N es inst π rd).rad * ((ram η hη hηm).Tpe N es + 1) +
        (ram η hη hηm).Tdm N es + (ram η hη hηm).Tfr N es + (ram η hη hηm).Ted N es +
        (ram η hη hηm).Ttu N es : ℕ) : ℝ) ≤
      sr2lcPow C K N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
        kη * η)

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
# Shared-rows 2.8532298: visible words for the generic visible core (`ModSr2LayVisDefs`)
-/

namespace APSPResearch.Modular.SharedRows

/-- A visible word with its power alternatives (the generic block of the visible core). -/
structure Sr2VisWord where
  /-- Key (tag) rate `k`. -/
  k : ℚ
  /-- Fixed-section target width `m`. -/
  m : ℚ
  /-- Fixed-section source width `f`. -/
  f : ℚ
  /-- Omitted-section source width `o` (`0`: no omitted section). -/
  o : ℚ
  /-- Projected omitted section with a menu string (sparse gate), if any. -/
  proj : Option Sr2Projection
  /-- Power alternatives `(u_α, gain_α)` of the single population. -/
  alts : List Sr2Alt
deriving DecidableEq, Repr

/-- Score of the omitted section: `χ(n, o, u)`, or `0` without an omitted section. -/
def sr2lvcSec (n o u : ℚ) : ℚ := if o = 0 then 0 else srChi n o u

namespace Sr2VisWord

variable (W : Sr2VisWord)

/-- The product record of the word at state `s`, order `w`, saving `d` (`sr2LVisibleRec` for a
visible word; the fixed-only product for `o = 0`, no projection). -/
def prod (s : Sr2Lists) (w d : ℚ) : Sr2ProductRec :=
  ⟨s, w, d, W.k, W.m, W.o, 0, 0,
    W.proj.map fun b => ⟨s.R - W.m + W.o, W.o + b.y, W.o - b.extra, b.fan⟩, none⟩

/-- The exchange score of power `u` at state `s`: `χ(m, f, u) + χ(R − m, o, u) − k`. -/
def score (s : Sr2Lists) (u : ℚ) : ℚ := srChi W.m W.f u + sr2lvcSec (s.R - W.m) W.o u - W.k

/-- The single population of the word. -/
def pop : Sr2PopVal := ⟨W.k, 0, 0, 0, W.alts⟩

/-- The word of a visible product at power `u` (gain `= χ + χ − k`). -/
def ofWord (v : Sr2Word) (s : Sr2Lists) (u : ℚ) : Sr2VisWord :=
  ⟨v.k, v.m, v.f, v.o, v.proj, [⟨u, sr2stVisGain s v u⟩]⟩

end Sr2VisWord

/-- **What the visible core uses about one block** (slack `σ`, bill cap `κ`): the single
population and key rate, the setup estimate, the section guards, every alternative's power in
`[0, 1]` with gain at most the χ score and the χ preconditions, the product (dense, or sparse
with the projected gate), and the menu guards of a projected section. -/
structure Sr2VisCoreOK (σ κ : ℚ) (blk : Sr2Block) (W : Sr2VisWord) : Prop where
  pops : sr2stBlockPops blk = [W.pop]
  key : sr2stBlockK blk = W.k
  state : Sr2StateInv σ blk.s blk.parent blk.w blk.d W.k 0
  m_pos : σ ≤ W.m
  f_pos : σ ≤ W.f
  n_pos : σ ≤ blk.s.R - W.m
  o_pos : W.o = 0 ∨ σ ≤ W.o
  room : σ ≤ blk.s.B - blk.w - W.k - W.f - W.o
  alts_ne : W.alts ≠ []
  alt : ∀ a ∈ W.alts, 0 ≤ a.u ∧ a.u ≤ 1 ∧ a.gain ≤ W.score blk.s a.u ∧
    (0 < a.u → 0 < sr2LChiZ W.m W.f a.u 0 ∧ (W.o ≠ 0 → 0 < sr2LChiZ (blk.s.R - W.m) W.o a.u 0))
  product : Sr2ProductOK σ κ (W.prod blk.s blk.w blk.d)
  menu : ∀ b, W.proj = some b → b.r = 1 ∧ σ ≤ b.y ∧ σ ≤ b.extra ∧ σ ≤ W.o - b.extra ∧
    σ ≤ W.k - b.y ∧ ∀ a ∈ W.alts, σ ≤ b.y + b.extra - srChi (blk.s.R - W.m) W.o a.u
  /-- Crossing room of the child rate `R` (ledger guard `R − m − o ≥ σ`). -/
  margin : σ ≤ blk.s.R - W.m - W.o
  /-- The padding guards of a projected word (ledger, main-approved 2026-12-22): `c ≤ 11/10`,
  `(33/10)(R − m) ≤ 2 π` and `χ(R − m, o, u) ≥ σ` at every alternative. -/
  pad : ∀ b, W.proj = some b → σ ≤ 11 / 10 - (blk.s.A - blk.s.X) ∧
    σ ≤ 2 * (W.prod blk.s blk.w blk.d).alloc - 33 / 10 * (blk.s.R - W.m) ∧
    ∀ a ∈ W.alts, σ ≤ srChi (blk.s.R - W.m) W.o a.u

/-- Rank certificate of every sparse (non-dense) gated product of the words (what
`Sr2LaySpecOK.gate` gives for the products of the ledger logs). -/
def Sr2VisGateOK (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : Prop :=
  ∀ j (g : Sr2Gate), ((W j).prod (L.blk j).s (L.blk j).w (L.blk j).d).isDense = false →
    ((W j).prod (L.blk j).s (L.blk j).w (L.blk j).d).gate = some g →
      Sr2PriceOK (((W j).prod (L.blk j).s (L.blk j).w (L.blk j).d).axes g)

/-- Gate-free words certify vacuously. -/
theorem sr2lvc_gateOK_of_none {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    (h : ∀ j, (W j).proj = none) : Sr2VisGateOK L W := by
  intro j g _ hg
  simp [Sr2VisWord.prod, h j] at hg

/-- The (sparse, gated) product of a visible log is one of its products. -/
theorem sr2lvc_visRec_mem (s : Sr2Lists) (parent w d : ℚ) (v : Sr2Word) (loss : Option ℚ)
    (hd : (sr2LVisibleRec s w d v).isDense = false) {g : Sr2Gate}
    (hg : (sr2LVisibleRec s w d v).gate = some g) :
    sr2LVisibleRec s w d v ∈ sr2LProducts (sr2LVisibleLog s parent w d v loss) := by
  unfold sr2LProducts sr2LVisibleLog
  rw [List.mem_filterMap]
  refine ⟨.product (sr2LVisibleRec s w d v), ?_, rfl⟩
  cases hp : v.proj with
  | none => simp [sr2LVisibleRec, hp] at hg
  | some b =>
    have : sr2LVisibleRec s w d v =
        ⟨s, w, d, v.k, v.m, v.o, 0, 0, some ⟨s.R - v.m + v.o, v.o + b.y, v.o - b.extra, b.fan⟩,
          none⟩ := by
      simp [sr2LVisibleRec, hp]
    rw [this] at hd ⊢
    simp [sr2LProductLog, hd]

/-- **The incidence factor of a visible block** with multiplicity `k`: the dense shape `(L, W, C)`
if the product passes the dense test, else its gate axes `(L, W, r, m_U, d_U, a)/C`. -/
def sr2lvcFactor (W : Sr2VisWord) (s : Sr2Lists) (w d : ℚ) (k : ℕ) : IncFactor :=
  match (W.prod s w d).isDense, (W.prod s w d).gate with
  | false, some g => .sparse ((W.prod s w d).axes g) k
  | _, _ => .dense (W.prod s w d).l (W.prod s w d).u (W.prod s w d).c k

/-- A factor allowed in a visible core's menu: some block's factor (any multiplicity), or a
positive dense shape (padding, zero-rate wires). -/
def Sr2lvcMenuFactor (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (f : IncFactor) : Prop :=
  (∃ (j : Fin L.nb) (k : ℕ), f = sr2lvcFactor (W j) (L.blk j).s (L.blk j).w (L.blk j).d k) ∨
  (∃ (l w c : ℚ) (k : ℕ), f = .dense l w c k ∧ 0 < l ∧ 0 < w ∧ 0 < c)

/-- Every factor of a visible core's menu is admissible, given the gate certificates. -/
theorem sr2lvc_menuFactor_ok {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) (hgate : Sr2VisGateOK L W)
    {f : IncFactor} (hf : Sr2lvcMenuFactor L W f) : sr2FactorOK f := by
  have hσ : (0 : ℚ) < sr2LSlack := by sr2_slack
  rcases hf with ⟨j, k, rfl⟩ | ⟨l, w, c, k, rfl, hl, hw, hc⟩
  · have hP := (hW j).product
    have := hP.u_pos; have := hP.u_lt_l; have := hP.u_lt_c
    unfold sr2lvcFactor
    split
    · rename_i g hd hg
      exact hgate j g hd hg
    · simp only [sr2FactorOK]
      refine ⟨by linarith, by linarith, by linarith⟩
  · exact ⟨hl, hw, hc⟩

/-! ## The bridge from a checked visible product -/

/-- A checked visible product (`Sr2VisibleOK`, from the ledger) gives the core's block facts for
the one-power word `Sr2VisWord.ofWord v s (sr2LVisU loss)`, at any block with that state, order,
saving and populations. Used by the visible, menu and terminal adapters. -/
theorem sr2lvc_ofVisible {σ κ : ℚ} (hσ : 0 < σ) {blk : Sr2Block} {v : Sr2Word}
    {loss : Option ℚ}
    (hok : Sr2VisibleOK σ κ blk.s blk.parent blk.w blk.d v loss)
    (hpops : sr2stBlockPops blk = [⟨v.k, 0, 0, 0, [⟨sr2LVisU loss, sr2stVisGain blk.s v (sr2LVisU loss)⟩]⟩])
    (hkey : sr2stBlockK blk = v.k) :
    Sr2VisCoreOK σ κ blk (Sr2VisWord.ofWord v blk.s (sr2LVisU loss)) := by
  have ho : v.o ≠ 0 := by have := hok.o_pos; intro h; rw [h] at this; linarith
  have hu := sr2LVisU_pos loss
  have hu1 : sr2LVisU loss ≤ 1 := by unfold sr2LVisU; split <;> norm_num
  refine ⟨hpops, hkey, hok.state, hok.m_pos, hok.f_pos, hok.n_pos, Or.inr hok.o_pos, hok.room,
    by simp [Sr2VisWord.ofWord], ?_, hok.product, ?_, hok.margin, ?_⟩
  · intro a ha
    simp only [Sr2VisWord.ofWord, List.mem_singleton] at ha
    subst ha
    refine ⟨hu.le, hu1, ?_, fun _ => ⟨hok.chi_m, fun _ => hok.chi_o⟩⟩
    simp [Sr2VisWord.score, sr2stVisGain, sr2lvcSec, ho, Sr2VisWord.ofWord]
  · intro b hb
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hok.menu b hb
    refine ⟨h1, h2, h3, h4, h5, ?_⟩
    intro a ha
    simp only [Sr2VisWord.ofWord, List.mem_singleton] at ha
    subst ha
    exact h6
  · intro b hb
    obtain ⟨h1, h2, h3⟩ := hok.pad b hb
    refine ⟨h1, h2, ?_⟩
    intro a ha
    simp only [Sr2VisWord.ofWord, List.mem_singleton] at ha
    subst ha
    exact h3

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
`sr2lc_core`: kind data plus the incidence-product native of its menu give the layout core, for
any intercepts `b` and child orders `wc`. Prove it as `sr2lc_core_done : type_of% @sr2lc_core`.
Every layout kind (`sr2la_core`, `sr2lvc_coreMenu`, nested) reduces to `Sr2lcKindData`.

Plan of the proof (`ModSr2LayCoreSel` holds the frame-selection part):
1. frame selection: `sr2lcSel_famOK` (greedy pessimistic estimator, proved);
2. phase selection (5) per class `(pop, sig)` and order `j₀ ≤ w`, mean `≤ cand/2^{j₀}` by
   `cls_ne`; Σ cand ≤ N^{F+k+O(η)} from `keycls` and the sizes; first term at `w − 1`;
3. engine: `srCyclicMenuCall_ends` with the bin folded into the middle (`srFoldBinIntoMid`),
   run-sum `srCyclicRawAnswer_eq_runSum` re-derived from `phi_on`/`phi_fun` (no row-functional
   middle), minus own = `sr2lcFor`;
4. tuple writer, `Sr2TupOK` assembly, cost.

Proposed fix: a separate existential
output slack `ηt ≤ ε` in `Sr2LayCore`.
-/

namespace APSPResearch.Modular.SharedRows

/-! ## Phase selection (5) -/

/-- Tuple indices of class `κ` in the class table. -/
def sr2lcClsIdx (cls : List (ℕ × List ℕ)) (κ : ℕ × List ℕ) : Finset ℕ :=
  (Finset.range cls.length).filter fun τ => cls[τ]? = some κ

/-- Phases `ξ` are **good** for `nT` tests: for every class `κ` and order `j₀ ≤ w`, the class
incidence at `2^{j₀}` is at most `nT` times its mean `Σ cand / 2^{j₀}`. -/
def Sr2lcPhaseGood {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w)
    (etup : Sr2lcEdge numR numJ nP → ℕ) (cls : List (ℕ × List ℕ)) (ξ : ℕ → ZMod (2 ^ w))
    (nT : ℕ) : Prop :=
  ∀ κ ∈ cls, ∀ (j₀ : ℕ) (hj : j₀ ≤ w),
    ((∑ τ ∈ sr2lcClsIdx cls κ, sr2lcInc inst π F rd ξ etup τ j₀ hj : ℕ) : ℝ) * 2 ^ j₀ ≤
      (nT : ℝ) * ∑ τ ∈ sr2lcClsIdx cls κ, (sr2lcCand inst π F rd etup τ : ℝ)

/-- Class phases extended by `0` to all of `ℕ`. -/
def sr2lcExt {w nCls : ℕ} (ξ : Fin nCls → ZMod (2 ^ w)) : ℕ → ZMod (2 ^ w) :=
  fun c => if h : c < nCls then ξ ⟨c, h⟩ else 0


set_option linter.unusedVariables false in
/-- Suppose also:
* the instance meets the kind preconditions at `η`, and the family is checked at slack `η`;
* the frame index is good;
* the class phases are good for `nT = #classes · (w + 1)` tests.
Then the tuple system meets the phase bound of `Sr2TupOK` for **any** `b, wc`, at slack `4η`,
with constants depending only on `C0, K0`. -/
def sr2lc_phase_bound.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (C0 : ℝ) (K0 : ℕ)
    (hS : ∃ W : ℚ, ∀ xs, S.dom xs → 0 ≤ (S.st xs).R ∧ 0 ≤ (S.st xs).A ∧ 0 ≤ (S.st xs).B ∧
      S.w xs ≤ W) (_ :
    ∃ (C1 : ℝ) (K1 : ℕ), ∀ (b : ℕ → ℕ → List ℚ → ℚ) (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ)
      (menu : List (List IncFactor × ℕ)) (η : ℚ) (lim : Light.Limits) (N : ℕ) (es : List ℕ)
      (numR numI numJ w nP : ℕ) (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ)
      (csr : SrListCsr inst μ) (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ)
      (fam : Sr2lcFam numR numJ w nP) (φ : Fin fam.nd → Fin fam.rad) (ξ : ℕ → ZMod (2 ^ w)),
      0 < η → 2 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
      Sr2lcFamOK S L menu N es η C0 K0 inst π (Sr2lcRd.ofCsr csr) fam →
      fam.pe (sr2lcDigits φ) ≤ fam.peB →
      Sr2lcPhaseGood inst (fam.pv π) (fam.frame φ) (Sr2lcRd.ofCsr csr) (fam.etup φ)
        ((fam.tups φ sr2lcξ0).map fun c => (c.pop, c.sig)) ξ
        (2 * ((fam.tups φ sr2lcξ0).map fun c => (c.pop, c.sig)).dedup.length * (w + 1)) →
      let sys := fam.tups φ ξ
      (sys.map fun c =>
        (c.redI (w - 1) (Nat.sub_le _ _) : ℝ) +
          ((List.range (L.na c.pop)).map fun α =>
            ((2 ^ (min w (srDyadicExpExact (Nat.log2 N) (wc c.pop N es c.sig))) : ℕ) : ℝ) *
              (N : ℝ) ^ (-((b c.pop α (es.map (srExchRate N)) + L.usig N c.pop α c.sig : ℚ) : ℝ)) *
              (c.redI (min w (srDyadicExpExact (Nat.log2 N) (wc c.pop N es c.sig)))
                (Nat.min_le_left _ _) : ℝ)).sum).sum ≤
        C1 * (Real.log (N : ℝ) + 1) ^ K1 * (N : ℝ) ^ (((sr2LSlack / 4 + 4 * η : ℚ)) : ℝ) *
          ((N : ℝ) ^ (((sr2fsF (S.st (es.map (srExchRate N))) + L.k (es.map (srExchRate N)) +
              sr2LSlack / 4 - S.w (es.map (srExchRate N)) : ℚ) : ℝ)) +
            (sys.map fun c =>
              ((List.range (L.na c.pop)).map fun α =>
                sr2stOmega N (sr2stChild S L N es c.sig c.pop false) c *
                  (N : ℝ) ^ (-((b c.pop α (es.map (srExchRate N)) + L.usig N c.pop α c.sig : ℚ) :
                    ℝ))).sum).sum)) :
    Prop := True

/-! ## Engine: one outer bin -/

/-- The instance restricted to the donors of outer bin `o`. -/
def sr2lcRestr {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (o : ℕ) : SrListInst numR numI numJ w where
  T := inst.T
  E := inst.E
  L := fun v j => if (F.bin (v, π j)).val / F.dims.ACU ^ F.t = o then inst.L v j else ∅
  capA := inst.capA
  capB := inst.capB
  hcapA := inst.hcapA
  hcapB := fun v => le_trans (Finset.sum_le_sum fun j _ => by
    split_ifs <;> simp) (inst.hcapB v)

/-- The inner bin of a point (its `ACU` coordinate). -/
def sr2lcInner {numR numJ nP : ℕ} (F : Sr2lcFrame numR numJ nP) (h : 0 < F.dims.ACU ^ F.t)
    (P : Fin numR × Fin nP) : Fin (F.dims.ACU ^ F.t) :=
  ⟨(F.bin P).val % F.dims.ACU ^ F.t, Nat.mod_lt _ h⟩

set_option linter.unusedVariables false in
/-- Pack the cyclic product of the donors of
`o`, with the inner bins, the frame's rows and middles, the class phases, and any decoder that is
correct on those donors. Its raw answer at a read whose point lies in `o` is the own bucket plus
the foreign records `sr2lcFor`. Only `func`, `phi_on` and `phi_fun` are used; no route
`(bin, mid) ↦ row` is assumed. -/
def sr2lc_runsum.stmt {numR numI numJ w nP nR : ℕ} {menu : List (List IncFactor × ℕ)}
    {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
    (hF : Sr2lcFrameOK menu inst π F) (h : 0 < F.dims.ACU ^ F.t) (o : ℕ)
    (ξ : ℕ → ZMod (2 ^ w)) (decodeMid : Fin F.nMid → Option (Fin numJ))
    (hdec : ∀ v j, (inst.L v j).Nonempty → (F.bin (v, π j)).val / F.dims.ACU ^ F.t = o →
      decodeMid (F.mid v j) = some j)
    (p : ℕ → Fin nP) (hp : ∀ j : Fin numJ, p j.val = π j)
    (readBlock : Fin nR → Fin numR) (readI : Fin nR → Fin numI) (readD : Fin nR → ZMod (2 ^ w))
    (Bd PHI X_OUT Y_OUT Z_OUT : ℕ) (r : Fin nR) (a : Fin nP)
    (ho : (F.bin (readBlock r, a)).val / F.dims.ACU ^ F.t = o) (_ :
    let x := srCyclicMenuIncInst F.ent F.t F.Φ (sr2lcRestr inst π F o) π (sr2lcInner F h) F.row
      (fun P => ξ (F.cls P).val) F.mid decodeMid Bd PHI X_OUT Y_OUT Z_OUT
    srCyclicRawAnswer x (sr2lcInner F h) F.row (fun P => ξ (F.cls P).val) readBlock readI readD
        r a =
      ((bucketCount (srInstSolSet inst readBlock readI readD) p r a : ℤ),
        (bucketSum (srInstSolSet inst readBlock readI readD) p r a : ℤ)) +
      (((sr2lcFor inst π F ξ (readBlock r) (readI r) (readD r) a).card : ℤ),
        ((∑ q ∈ sr2lcFor inst π F ξ (readBlock r) (readI r) (readD r) a, q.2.1.val : ℕ) : ℤ))) :
    Prop := True

set_option linter.unusedVariables false in
/-- Proof: `sr2lc_core_done` (`ModSr2LayCoreMain`). -/
def sr2lc_core.stmt {S : Sr2NodeSpec} {L : Sr2LaySpec} (K : Sr2lcKindData S L)
    (b : ℕ → ℕ → List ℚ → ℚ) (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ)
    (hS : ∃ W : ℚ, ∀ xs, S.dom xs → 0 ≤ (S.st xs).R ∧ 0 ≤ (S.st xs).A ∧ 0 ≤ (S.st xs).B ∧
      S.w xs ≤ W) (_ :
    IncProdRate K.menu → Sr2LayCore S L b wc) :
    Prop := True

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: the generic visible-word layout core (`ModSr2LayVisCore`)

Remaining, in order:
1. `sr2lvk_data`: build the `Sr2lcKindData S L` for visible words; the plan is in the
   ModSr2LayVisKind doc. Interface notes from a5f06ee2a7c48222d (CoreDefs of 12:29):
   - use one phase class per point (`nCls = numR·nP`, `cls (v,a) = v·nP + a`);
   - FamOK and the writers are needed only at good digits;
   - `func` asks only that the outer bin plus the middle determine `j`;
   - the core loops over outer bins (`nOut`); dense entries have bin = outer bin.
2.

Pitfalls:
* `Sr2LaySpecOK.kind` is a disjunction.
* `Sr2VisWord.pop` is namespaced, but dupscan still lists it.
* A changed signature in CoreDefs needs a bq build before pqc of dependents sees it.

One layout core for every **visible-word** block kind of W16: the visible (unprojected) and
menu (projected, `extra` string) kinds, the fixed-only kind (`o = 0`, two powers) and the
terminal kind (a visible last product). concise §3, §4 "Visible", §5, §6.

A block is described by a *visible word* `Sr2VisWord`: key rate `k`, the fixed section `(m, f)`
(target width `m`, source width `f`), the omitted section `(R − m, o)` (`o = 0`: no omitted
section), an optional projected section with a menu string (the sparse gate), and a **list of
power alternatives** `(u_α, gain_α)` with `u_α ∈ [0, 1]` and
`gain_α ≤ χ(m, f, u_α) + χ(R − m, o, u_α) − k` (the omitted term is `0` when `o = 0`).

* visible / menu / terminal: one alternative `u ∈ {1, 1/2}`, gain `= χ + χ − k`
  (`sr2lvc_ofVisible`, from `Sr2VisibleOK` of the ledger);
* fixed: `o = 0`, alternatives `(tilt, χ(m, f, tilt) − k)` and `(0, −k)`.

`Sr2VisCoreOK` lists everything the core uses about a block; `sr2lvc_core` is the layout rate
from it.

The gate hypothesis `hgate` (`Sr2VisGateOK`) is vacuous for gate-free blocks (visible, fixed,
terminal); for visible records it follows from `Sr2LaySpecOK.gate` (`sr2lv_gateOK`).
-/

namespace APSPResearch.Modular.SharedRows

/-- Bounded nonnegative widths and order from the setup estimate (`A, B > 3/4`,
`R > 2/3 − G ≥ 1/3 − w > 0`, `w < 1/3`). -/
theorem sr2lvc_widths {S : Sr2NodeSpec} {L : Sr2LaySpec} (hset : Sr2StepSetup S L) :
    ∃ W : ℚ, ∀ xs, S.dom xs →
      0 ≤ (S.st xs).R ∧ 0 ≤ (S.st xs).A ∧ 0 ≤ (S.st xs).B ∧ S.w xs ≤ W := by
  refine ⟨1 / 3, fun xs hxs => ?_⟩
  obtain ⟨parent, t, ht, h⟩ := hset xs hxs
  have hσ : (0 : ℚ) < sr2LSlack := by sr2_slack
  have := h.RG; have := h.G_lt; have := h.w_lt; have := h.A_gt; have := h.B_gt
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
| Stub | Meaning | Reuse | Size |
|---|---|---|---|
| `sr2st_node_of_band` (S1a) | node ⇐ band: mask adapter to a tight order, read-degree histogram (cyclic product), dyadic bands, band sub-instances, output concatenation | W8 `sr2maEncodeBody`/`sr2maDownBody`; ModSrNodeStepHist*, ModSrNodeArenaOuter* (bands), `srDemHist` | M-L |
| `sr2st_band_of_cap` (S1b) | band ⇐ capped: groups of `N^{ηb}` rows with offsets (greedy), registration rounds, de-merge probes of the original lists | ModSrNodeArena*, ModSrNodeStepBatch*/Rot, ModSrListRec `twoCap_batches_bound` | L (≤2k each if split at the registration loop) |
| `sr2st_cap_of_tally` (S1c) | capped ⇐ tally: virtual groups, trial pool maps, two-mark recovery loop, probes `l = T − e` | `srOracleFreeRecoveryLoop_ends`, ModSrRecoveryMath, ModSrRecovNative | M |
| `sr2st_corr_of_kids` (S2a) | corrections: per tuple batch (W7), transpose, adapter (W8), route + kid call, expand preimages (W11), full-order filter, debit | `sr2Batch_*`, `sr2ma*`, `sr2pmList_*`, ModSr2PointMapRam | L (split: batching/kid loop; expansion/debit; rate sum) |
| `sr2st_tally_of_layout` (S2b) | tally ⇐ layout core + corrections (call both, sum the costs) | — | S-M |
| `sr2st_layout_affine` | W16(a) affine layout (prime-17 masks, mixed projection) | ModSrPrime17*, W17 ModSr2Moments* | L |
| `sr2st_layout_visible` | W16 visible (unprojected) layout, `χ` scores | ModSrVisiblePerm*, ModSrVisibleWordRam | M-L |
| `sr2st_layout_menu` | W16(b) projected visible with menu string | ModSrProjWord*, `sr2Sel_menu_score` | M-L |
| `sr2st_layout_fixed` | W16(c) fixed-only visible, tilt/mid/top grid | (visible) | M |
| `sr2st_layout_terminal` | W16(f) terminal formula layout (a visible last product) | (visible) | M |

Gates with cap/edges fans need the cap bridge (W23) for
`sr2FactorOK`; six-cone gates get it from `Sr2SixConeOK`.
-/

namespace APSPResearch.Modular.SharedRows

set_option linter.unusedVariables false in
/-- **S1a. Node driver, outer part.** -/
def sr2st_node_of_band.stmt {S : Sr2NodeSpec} {L : Sr2LaySpec} {m : ℕ} (har : Sr2Arity S m)
    (hspec : Sr2SpecImpl S m)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hbd : Sr2DomBd S)
    (h : Sr2BandRate S) (_ : SrNodeRate2 S) :
    Prop := True

set_option linter.unusedVariables false in
/-- **S1b. Node driver, groups and offsets.** -/
def sr2st_band_of_cap.stmt {S : Sr2NodeSpec} {L : Sr2LaySpec} {m : ℕ} (har : Sr2Arity S m)
    (hspec : Sr2SpecImpl S m)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hbd : Sr2DomBd S)
    (h : Sr2CapRate S) (_ : Sr2BandRate S) :
    Prop := True

set_option linter.unusedVariables false in
/-- **S1c. Recovery of capped reads from bucket marks.** -/
def sr2st_cap_of_tally.stmt {S : Sr2NodeSpec} {L : Sr2LaySpec} {m : ℕ} (har : Sr2Arity S m)
    (hspec : Sr2SpecImpl S m)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hbd : Sr2DomBd S)
    (h : Sr2TallyRate S) (_ : Sr2CapRate S) :
    Prop := True

set_option linter.unusedVariables false in
/-- **S2a. Exact corrections through the kids.** -/
def sr2st_corr_of_kids.stmt {S : Sr2NodeSpec} {L : Sr2LaySpec} {b : ℕ → ℕ → List ℚ → ℚ} {n : ℕ}
    {kids : Fin n → Sr2NodeSpec} {route : Sr2Route n} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L)
    (hret : ∀ xs, S.dom xs → ∀ p < L.np, ∀ α < L.na p,
      S.d xs + 3 * sr2LSlack / 4 ≤ b p α xs + L.gain p α xs)
    (hroute : Sr2RouteOK S L b kids route) (himpl : Sr2RouteImpl route) {m : ℕ}
    (har : Sr2Arity S m) {kar : Fin n → ℕ} (hkar : ∀ i, Sr2Arity (kids i) (kar i))
    (hkspec : ∀ i, Sr2SpecImpl (kids i) (kar i))
    (hk : ∀ i, SrNodeRate2 (kids i)) (hbd : Sr2DomBd S) (hkbd : ∀ i, Sr2DomBd (kids i)) (_ :
    Sr2CorrRate S L b kids route) :
    Prop := True

set_option linter.unusedVariables false in
/-- **S2b. Tally = layout (product, raw marks, tuples) then corrections.** -/
def sr2st_tally_of_layout.stmt {S : Sr2NodeSpec} {L : Sr2LaySpec} {b : ℕ → ℕ → List ℚ → ℚ}
    {n : ℕ} {kids : Fin n → Sr2NodeSpec} {route : Sr2Route n} {m : ℕ} (har : Sr2Arity S m)
    (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) (hlay : Sr2LayCore S L b (sr2stWc kids route))
    (hcorr : Sr2CorrRate S L b kids route) (_ : Sr2TallyRate S) :
    Prop := True

set_option linter.unusedVariables false in
/-- **W16(a). Affine layout.** -/
def sr2st_layout_affine.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ)
    (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (_ :
    Sr2LayoutRate S L b wc) :
    Prop := True

set_option linter.unusedVariables false in
/-- **W16. Visible (unprojected) layout.** -/
def sr2st_layout_visible.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ)
    (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) (hk : L.kind = .visible) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (_ :
    Sr2LayoutRate S L b wc) :
    Prop := True

set_option linter.unusedVariables false in
/-- **W16(b). Projected visible layout with a menu string.** -/
def sr2st_layout_menu.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ)
    (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) (hk : L.kind = .menu) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (_ :
    Sr2LayoutRate S L b wc) :
    Prop := True

set_option linter.unusedVariables false in
/-- **W16(c). Fixed-only visible layout.** -/
def sr2st_layout_fixed.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ)
    (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) (hk : L.kind = .fixed) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (_ :
    Sr2LayoutRate S L b wc) :
    Prop := True

set_option linter.unusedVariables false in
/-- **W16(d). Nested family-permutation layout.** -/
def sr2st_layout_nested.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ)
    (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (_ :
    Sr2LayoutRate S L b wc) :
    Prop := True

set_option linter.unusedVariables false in
/-- **W16(f). Terminal formula layout.** -/
def sr2st_layout_terminal.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ)
    (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) (hk : L.kind = .terminal) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (_ :
    Sr2LayoutRate S L b wc) :
    Prop := True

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
# W16(c): the fixed-only visible layout (`ModSr2LayFixed`)

`sr2st_layout_fixed_done : type_of% @sr2st_layout_fixed`, from the generic visible core
`sr2lvc_core` (ModSr2LayVisCore).

A fixed block `.fixed fw` (concise §7 "Fixed") is a fixed-only visible product: omitted width
`o = 0`, no projection, and two power alternatives for its single population, the tilted
`(tilt, χ(m, f, tilt) − k)` and the horizontal `(0, −k)`. Its core word is
`⟨k, m, f, 0, none, [(tilt, χ − k), (0, −k)]⟩` (`sr2lfWord`). Everything the core needs is in
`Sr2FixedOK` (ModSr2LedgerSoundTurn): the state, the grid `0 < tilt ≤ 1`, the word guards, the
χ precondition at the tilt, and the fixed-only product, which is the word's product record
(`Sr2VisWord.prod` with `o = 0`, no gate). At `u = 0` the score is `χ(m, f, 0) − k = −k`. The
grid words (at `G`, `mid`, `top`) belong to the children and are not used here.
-/

namespace APSPResearch.Modular.SharedRows

/-- The core word of a fixed word. -/
def sr2lfOfFixed (fw : Sr2FixedWord) : Sr2VisWord :=
  ⟨fw.k, fw.m, fw.f, 0, none,
    [⟨fw.tilt, srChi fw.m fw.f fw.tilt - fw.k⟩, ⟨0, -fw.k⟩]⟩

/-- The core word of a block: for a fixed block, `sr2lfOfFixed`. -/
def sr2lfWord (blk : Sr2Block) : Sr2VisWord :=
  match blk.lrec with
  | .fixed fw => sr2lfOfFixed fw
  | _ => ⟨0, 0, 0, 0, none, []⟩

theorem sr2lf_chi_zero (m f : ℚ) : srChi m f 0 = 0 := by
  simp [srChi]

/-- The block facts of a checked fixed block. -/
theorem sr2lf_coreOK {blk : Sr2Block} (hk : blk.lrec.kind = .fixed) (hb : Sr2BlockOK blk) :
    Sr2VisCoreOK sr2LSlack sr2LBillCap blk (sr2lfWord blk) ∧ (sr2lfWord blk).proj = none := by
  obtain ⟨s, parent, w, d, lrec⟩ := blk
  cases lrec with
  | affine a pw => simp [Sr2LayRec.kind] at hk
  | visible v loss =>
      simp only [Sr2LayRec.kind] at hk
      split at hk <;> simp at hk
  | nested pc row grouped => simp [Sr2LayRec.kind] at hk
  | terminal s0 ell term right => simp [Sr2LayRec.kind] at hk
  | fixed fw =>
      have hσ : (0 : ℚ) < sr2LSlack := by sr2_slack
      obtain ⟨hw, hlog⟩ := hb
      simp only at hw hlog
      subst hw
      have h := sr2LS_fixed_sound hσ hlog
      refine ⟨⟨rfl, rfl, h.state, h.m_pos, h.f_pos, h.n_pos, Or.inl rfl, ?_, by simp [sr2lfWord,
        sr2lfOfFixed], ?_, h.product, ?_, ?_, ?_⟩, rfl⟩
      · have := h.room
        simp only [sr2lfWord, sr2lfOfFixed]
        linarith
      · intro a ha
        simp only [sr2lfWord, sr2lfOfFixed, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · refine ⟨h.grid.1.le, h.grid.2.1, ?_, fun _ => ⟨h.chi, fun h0 => absurd rfl h0⟩⟩
          simp [Sr2VisWord.score, sr2lvcSec, sr2lfWord, sr2lfOfFixed]
        · refine ⟨le_rfl, zero_le_one, ?_, fun h0 => absurd h0 (lt_irrefl _)⟩
          simp [Sr2VisWord.score, sr2lvcSec, sr2lfWord, sr2lfOfFixed, sr2lf_chi_zero]
      · intro b hb
        simp [sr2lfWord, sr2lfOfFixed] at hb
      · have := h.n_pos
        simp only [sr2lfWord, sr2lfOfFixed] at this ⊢
        linarith
      · intro b hb
        simp [sr2lfWord, sr2lfOfFixed] at hb


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(f): the terminal formula layout (`ModSr2LayTerminal`)

`sr2st_layout_terminal_done : type_of% @sr2st_layout_terminal`, from the generic visible core
`sr2lvc_core` (ModSr2LayVisCore).

A terminal block `.terminal s0 ell .formula right` is the transposed last product of
`Proof.finish s0 w ell` at the endpoint `g = G` (`right = false`) or `g = w` (`right = true`):
state `s0.child 0 0 g`, parent order `w`, saving `(w + g)/2 − ℓ`. The finish log contains the
visible log of the endpoint word at exactly that state, order and saving, so `Sr2FinishOK`
(ModSr2LedgerSoundTurn) gives `Sr2VisibleOK … none` of the block, and `sr2lvc_ofVisible` turns it
into the core's block facts for the one-power word (`u = 1`). Formula words have no projection, so
the gate condition is vacuous.

The formula identities `w − d′ − k′ = ℓ/2` and `g + k′ − d′ = 3ℓ/2` are not needed here: the
ledger checks the visible log of each endpoint word directly.
-/

namespace APSPResearch.Modular.SharedRows

/-- The core word of a block: for a terminal block, the endpoint word at power `1`. -/
def sr2ltWord (blk : Sr2Block) : Sr2VisWord :=
  match blk.lrec with
  | .terminal s0 ell term right =>
      Sr2VisWord.ofWord (sr2stTermWord s0 blk.w ell term right) blk.s 1
  | _ => ⟨0, 0, 0, 0, none, []⟩

theorem sr2lt_formula_proj (s0 : Sr2Lists) (w ell : ℚ) (right : Bool) :
    (sr2stTermWord s0 w ell .formula right).proj = none := by
  cases right <;> rfl

/-- The block facts of a checked terminal block. -/
theorem sr2lt_coreOK {blk : Sr2Block} (hk : blk.lrec.kind = .terminal) (hb : Sr2BlockOK blk) :
    Sr2VisCoreOK sr2LSlack sr2LBillCap blk (sr2ltWord blk) ∧ (sr2ltWord blk).proj = none := by
  obtain ⟨s, parent, w, d, lrec⟩ := blk
  cases lrec with
  | affine a pw => simp [Sr2LayRec.kind] at hk
  | visible v loss =>
      simp only [Sr2LayRec.kind] at hk
      split at hk <;> simp at hk
  | fixed fw => simp [Sr2LayRec.kind] at hk
  | nested pc row grouped => simp [Sr2LayRec.kind] at hk
  | terminal s0 ell term right =>
      have hσ : (0 : ℚ) < sr2LSlack := by sr2_slack
      obtain ⟨hterm, hs, hpar, hd, hlog⟩ := hb
      simp only at hs hpar hd hterm
      subst hterm
      have hfin := sr2LS_finish_sound hσ hlog
      have hvis : Sr2VisibleOK sr2LSlack sr2LBillCap s parent w d
          (sr2stTermWord s0 w ell .formula right) none := by
        cases right
        · simp only [Bool.false_eq_true, ite_false] at hs hd
          subst hs hpar hd
          exact hfin.left
        · simp only [ite_true] at hs hd
          subst hs hpar hd
          exact hfin.right
      refine ⟨sr2lvc_ofVisible (blk := ⟨s, parent, w, d, .terminal s0 ell .formula right⟩)
        hσ hvis rfl rfl, ?_⟩
      exact sr2lt_formula_proj s0 w ell right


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
# Shared-rows 2.8532298: W16 visible (unprojected) layout (`ModSr2LayVisible`)

`sr2st_layout_visible_done : type_of% @sr2st_layout_visible`, from the generic visible core
`sr2lvc_core` (`ModSr2LayVisCore`): every block of a visible-kind spec is a checked visible
product (`sr2LS_visible_sound`) without projection, i.e. a one-power visible word.
-/

namespace APSPResearch.Modular.SharedRows

/-- The visible word of a block (one power `sr2LVisU loss`); junk for other records. -/
def sr2lvVisWord (blk : Sr2Block) : Sr2VisWord :=
  match blk.lrec with
  | .visible v loss => Sr2VisWord.ofWord v blk.s (sr2LVisU loss)
  | _ => ⟨0, 0, 0, 0, none, []⟩

/-- A checked visible-record block satisfies the core's block facts. -/
theorem sr2lv_coreOK {blk : Sr2Block} {v : Sr2Word} {loss : Option ℚ}
    (hrec : blk.lrec = .visible v loss) (hok : Sr2BlockOK blk) :
    Sr2VisCoreOK sr2LSlack sr2LBillCap blk (sr2lvVisWord blk) := by
  have hσ : (0 : ℚ) < sr2LSlack := by sr2_slack
  unfold Sr2BlockOK at hok
  rw [hrec] at hok
  have hv := sr2LS_visible_sound hσ hok
  unfold sr2lvVisWord
  rw [hrec]
  refine sr2lvc_ofVisible hσ hv ?_ ?_
  · simp only [sr2stBlockPops, hrec]; rfl
  · simp only [sr2stBlockK, hrec]

/-- The crossing cap of a visible-record block is its word's. -/
theorem sr2lv_cap {blk : Sr2Block} {v : Sr2Word} {loss : Option ℚ}
    (hrec : blk.lrec = .visible v loss) :
    min (sr2lvVisWord blk).m (sr2lvVisWord blk).f + (if (sr2lvVisWord blk).o = 0 then 0 else
      min (blk.s.R - (sr2lvVisWord blk).m) (sr2lvVisWord blk).o) ≤ sr2stCrossCap blk := by
  simp [sr2lvVisWord, sr2stCrossCap, hrec, Sr2VisWord.ofWord]

/-- In a visible-kind spec every block is a visible record without projection. -/
theorem sr2lv_rec {L : Sr2LaySpec} (hk : L.kind = .visible) {S : Sr2NodeSpec}
    (hL : Sr2LaySpecOK S L) (j : Fin L.nb) :
    ∃ v loss, (L.blk j).lrec = .visible v loss ∧ v.proj = none := by
  have h := hL.kind j
  rw [hk] at h
  cases hr : (L.blk j).lrec with
  | visible v loss =>
    refine ⟨v, loss, rfl, ?_⟩
    rw [hr] at h
    simp only [Sr2LayRec.kind] at h
    cases hp : v.proj with
    | none => rfl
    | some _ => simp [hp] at h
  | affine _ _ => rw [hr] at h; simp [Sr2LayRec.kind] at h
  | fixed _ => rw [hr] at h; simp [Sr2LayRec.kind] at h
  | nested _ _ _ => rw [hr] at h; simp [Sr2LayRec.kind] at h
  | terminal _ _ _ _ => rw [hr] at h; simp [Sr2LayRec.kind] at h


/-- The gate certificates of visible-record blocks follow from `Sr2LaySpecOK.gate`. -/
theorem sr2lv_gateOK {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hrec : ∀ j, ∃ v loss, (L.blk j).lrec = .visible v loss) :
    Sr2VisGateOK L fun j => sr2lvVisWord (L.blk j) := by
  intro j g hd hg
  obtain ⟨v, loss, hr⟩ := hrec j
  have hp : (sr2lvVisWord (L.blk j)).prod (L.blk j).s (L.blk j).w (L.blk j).d =
      sr2LVisibleRec (L.blk j).s (L.blk j).w (L.blk j).d v := by
    simp only [sr2lvVisWord, hr, Sr2VisWord.ofWord, Sr2VisWord.prod, sr2LVisibleRec]
  rw [hp] at hd hg ⊢
  have hgate := hL.gate j
  unfold Sr2laGateOK at hgate
  refine hgate _ ?_ hd g hg
  simp only [sr2stBlockLog, hr]
  exact sr2lvc_visRec_mem _ _ _ _ _ _ hd hg


/-- A block of kind `visible` or `menu` is a visible record. -/
theorem sr2lv_rec_of_kind {blk : Sr2Block} (h : blk.lrec.kind = .visible ∨ blk.lrec.kind = .menu) :
    ∃ v loss, blk.lrec = .visible v loss := by
  cases hr : blk.lrec with
  | visible v loss => exact ⟨v, loss, rfl⟩
  | _ => rw [hr] at h; simp [Sr2LayRec.kind] at h

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: W16(b) projected visible layout with a menu string (`ModSr2LayMenu`)

`sr2st_layout_menu_done : type_of% @sr2st_layout_menu`. A menu-kind spec may mix projected
(`.menu`) and unprojected (`.visible`) visible records (families 5–6 grid children); both are
visible words of the generic core `sr2lvc_core` (`ModSr2LayVisCore`), each priced per block: a
gate-free block by its dense product, a projected block by its sparse gate, whose rank
certificate comes from `Sr2LaySpecOK.gate` (`sr2lv_gateOK`).
-/

namespace APSPResearch.Modular.SharedRows

/-- In a menu-kind spec every block is a visible record (projected or not). -/
theorem sr2lm_recs {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .menu)
    (hL : Sr2LaySpecOK S L) (j : Fin L.nb) : ∃ v loss, (L.blk j).lrec = .visible v loss := by
  apply sr2lv_rec_of_kind
  have h := hL.kind j
  rw [hk] at h
  rcases h with h | ⟨_, h⟩
  · exact Or.inr h
  · exact Or.inl h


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
# W16(d) nested layout: soundness of a nested block's ledger log (`ModSr2LayNestedHigh`)

`Sr2BlockOK` of a `.nested pc row grouped` block is a passing `sr2LHighLog pc s row grouped`
at the block's own state `s` (not only at an anchor state). `sr2ln_high_sound` unpacks it into
`Sr2HighOK` (the `Sr2HighAnchorOK` fields without the anchor header): state invariant, family
type, the two chunk requirements, the envelope guards, the envelope product (gate `r = L`,
`m_U = o + y_i + y_f`, `d_U = o`) and the inside/outside grids. `sr2ln_highOK_inside_score` /
`_outside_score` give the χ preconditions at every nonzero grid slope.
-/

namespace APSPResearch.Modular.SharedRows

/-- The nested product record of `sr2LHighLog`. -/
def sr2lnProd (s : Sr2Lists) (row : Sr2HighAnchor) : Sr2ProductRec :=
  ⟨s, row.w, row.d, row.k, row.m, row.chunks.1 + row.chunks.2.1, 0, 0,
    (match row.sec with
      | some sc => if row.chunks.1 + row.chunks.2.1 = 0 then none else
          some ⟨s.R - row.m + (row.chunks.1 + row.chunks.2.1),
            row.chunks.1 + row.chunks.2.1 + row.chunks.2.2.1 + row.chunks.2.2.2,
            row.chunks.1 + row.chunks.2.1, sc.fan⟩
      | none => none), none⟩

/-- **Soundness of a nested block** (`sr2LHighLog` at any state). -/
structure Sr2HighOK (σ κ pc : ℚ) (s : Sr2Lists) (grouped : Bool) (row : Sr2HighAnchor) :
    Prop where
  state : Sr2StateInv σ s pc row.w row.d row.k 0
  family : if grouped then 0 < row.h ∧ 0 < row.S else row.h = 0 ∧ row.S = 0
  innerChunk : (row.chunks.1 = 0 ∧ row.chunks.2.2.1 = 0) ∨
    (0 < row.chunks.1 ∧ row.chunks.1 < row.S ∧ 0 < row.chunks.2.2.1 ∧ row.chunks.2.2.1 < row.h)
  outerChunk : (row.chunks.2.1 = 0 ∧ row.chunks.2.2.2 = 0) ∨
    (0 < row.chunks.2.1 ∧ 0 < row.chunks.2.2.2 ∧ row.chunks.2.2.2 < row.k - row.h)
  env_kh : σ ≤ row.k - row.h
  env_m : σ ≤ row.m
  env_f : σ ≤ row.f
  env_n : σ ≤ s.R - row.m
  env_room : σ ≤ s.B - row.w - row.k - (row.S - row.chunks.1) - row.f -
    (row.chunks.1 + row.chunks.2.1)
  product : Sr2ProductOK σ κ (sr2lnProd s row)
  inside : grouped = true → ∃ br, row.inside = some br ∧
    Sr2GridOK σ κ s row.w row.d br row.k 0 0 row.h (row.insideScore s)
  outside : Sr2GridOK σ κ s row.w row.d row.outside row.k row.h row.S row.k (row.outsideScore s)
  /-- Row margin over the crossing caps (`m + o_i`, `m + o_f`). -/
  env_r : σ ≤ s.R - row.m - (row.chunks.1 + row.chunks.2.1)
  /-- A dense envelope product has no chunks (the dense omitted word lies in the row and the
  middle prefix, so the nested estimator gets no omitted penalty there). -/
  dense_chunks : ((sr2lnProd s row).isDense = true ∨ (sr2lnProd s row).gate = none) →
    row.chunks.2.2.1 = 0 ∧ row.chunks.2.2.2 = 0

theorem sr2ln_high_sound {σ κ : ℚ} (hσ : 0 < σ) {pc : ℚ} {s : Sr2Lists} {grouped : Bool}
    {row : Sr2HighAnchor} (h : Sr2LOk σ κ (sr2LHighLog pc s row grouped)) :
    Sr2HighOK σ κ pc s grouped row := by
  unfold sr2LHighLog at h
  rcases hc : row.chunks with ⟨oi, of, yi, yf⟩
  simp only [hc] at h
  have hA := h.left.left.left
  have hP := h.left.left.right
  have hI := h.left.right
  have hO := h.right
  have hfam := hA.right.req (List.mem_cons_self ..)
  have hic := hA.right.req (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hoc := hA.right.req (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  refine ⟨sr2LS_state_sound hA.left, ?_, ?_, ?_,
    hA.right.guard (tag := .envelope) (by simp), hA.right.guard (tag := .envelope) (by simp),
    hA.right.guard (tag := .envelope) (by simp), hA.right.guard (tag := .envelope) (by simp),
    ?_, ?_, fun hg => ?_, sr2LS_grid_sound hσ hO, ?_, fun hd => ?_⟩
  · cases grouped <;> simpa using hfam
  · simp only [hc]; simpa [Bool.or_eq_true, Bool.and_eq_true, and_assoc] using hic
  · simp only [hc]; simpa [Bool.or_eq_true, Bool.and_eq_true, and_assoc] using hoc
  · simp only [hc]; exact hA.right.guard (tag := .envelope) (by simp)
  · unfold sr2lnProd; simp only [hc]; exact sr2LS_product_sound hσ hP
  · subst hg
    simp only [ite_true] at hI
    cases hin : row.inside with
    | none => simp only [hin] at hI; exact absurd (hI.req (List.mem_cons_self ..)) (by decide)
    | some br =>
      simp only [hin] at hI
      exact ⟨br, rfl, sr2LS_grid_sound hσ hI⟩
  · simp only [hc]; exact hA.right.guard (tag := .envelope) (by simp)
  · have hdc := hA.right.req (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    have key : ((!(sr2lnProd s row).isDense && (sr2lnProd s row).gate.isSome) ||
        (decide (row.chunks.2.2.1 = 0) && decide (row.chunks.2.2.2 = 0))) = true := by
      unfold sr2lnProd; simp only [hc]; exact hdc
    rcases hd with hd | hd <;>
      simpa [hd, Bool.and_eq_true, decide_eq_true_eq] using key

/-- χ preconditions of the outside score at every nonzero outside slope. -/
theorem sr2ln_highOK_outside_score {σ κ pc : ℚ} {s : Sr2Lists} {grouped : Bool}
    {row : Sr2HighAnchor} (h : Sr2HighOK σ κ pc s grouped row) {u : ℚ}
    (hu : u ∈ (sr2LGridRows row.outside ((row.w + s.X + row.h) / 2)).dropLast.map (·.t))
    (hu0 : u ≠ 0) : Sr2ScoreOK (row.outsideScore s) u :=
  h.outside.chi u hu hu0

/-- χ preconditions of the inside score at every nonzero inside slope (grouped blocks). -/
theorem sr2ln_highOK_inside_score {σ κ pc : ℚ} {s : Sr2Lists} {row : Sr2HighAnchor}
    (h : Sr2HighOK σ κ pc s true row) {br : Sr2Branch} (hbr : row.inside = some br) {u : ℚ}
    (hu : u ∈ (sr2LGridRows br ((row.w + s.X + 0) / 2)).dropLast.map (·.t)) (hu0 : u ≠ 0) :
    Sr2ScoreOK (row.insideScore s) u := by
  obtain ⟨br', hbr', hg⟩ := h.inside rfl
  rw [hbr] at hbr'; cases hbr'
  exact hg.chi u hu hu0

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: frames with the same keys (`ModSr2LayVisKindProjXfer`)

Kind-independent. The edges (`sr2lcEdges`), foreign records (`sr2lcFor`), incidences
(`sr2lcInc`), candidates (`sr2lcCand`) and key classes of a frame depend only on the **key
relation** `SameKey` (equal bin and row) and on the phase classes. So two realizations of one
frame (e.g. a dense frame and its sparse realization: outer bin + inner prefix + suffix row, the
projected visible kind) with the same key relation and the same class numbers have the same
edges, records, incidences and candidates, and every tuple fact proved for one holds for the
other (`exact_cnt`, `exact_sum`, `etup_lt`, `inc`, `cand`, `keycls`). The core work differs only
in the outer-bin count (`sr2lvkpx_work`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nP : ℕ}

/-- Two frames have the same key relation and the same class numbers. -/
structure Sr2lvkpxSame (F G : Sr2lcFrame numR numJ nP) : Prop where
  key : ∀ P Q, (F.bin P = F.bin Q ∧ F.row P = F.row Q) ↔ (G.bin P = G.bin Q ∧ G.row P = G.row Q)
  cls : ∀ P, (F.cls P).val = (G.cls P).val

theorem sr2lvkpx_edges (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    {F G : Sr2lcFrame numR numJ nP} (h : Sr2lvkpxSame F G) :
    sr2lcEdges inst π F = sr2lcEdges inst π G := by
  unfold sr2lcEdges
  refine filter_congr fun x _ => ?_
  rw [h.key]




theorem sr2lvkpx_keycls {F G : Sr2lcFrame numR numJ nP} (h : Sr2lvkpxSame F G)
    (D : Fin numR × Fin nP) :
    (univ.filter fun P => F.bin P = F.bin D ∧ F.row P = F.row D) =
      (univ.filter fun P => G.bin P = G.bin D ∧ G.row P = G.row D) :=
  filter_congr fun P _ => h.key P D



end APSPResearch.Modular.SharedRows

end
end

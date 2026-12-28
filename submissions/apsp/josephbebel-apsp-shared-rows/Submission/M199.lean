module

public import Submission.M131
public import Submission.M133
public import Submission.M139
public import Submission.M140
public import Submission.M143
public import Submission.M144
public import Submission.M147
public import Submission.M152
public import Submission.M160
public import Submission.M162
public import Submission.M168
public import Submission.M171
public import Submission.M188
public import Submission.M195
public import Submission.M201
public meta import Submission.M3
public import Submission.M349
public import Submission.M360
public import Submission.M50
public import Submission.M51
public meta import Submission.M69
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
# Shared-rows 2.8532298: kind RAM library, closed-form bounds of the tuple core
(`ModSr2LayKindRamLibTupsAdB`)

Prefix `sr2lkrta`. Closed forms for the time `sr2lkrtCoreT` and the end `sr2lkrtTEnd` of the
generic tuple core (ModSr2LayKindRamLibTupsCore), in terms of the number of edges `nE`, the number
of donor records `m`, `nP`, `numI`, the read cap `A = sr2lvtCapA rd numR` and the tuple shapes
`cR τ, cJ τ` (`τ < nT`):
* `sr2lkrta_coreT_le : sr2lkrtCoreT csr lab lst ≤ sr2lkrtaCT nE m nP numI A nT cR cJ`;
* `sr2lkrta_tEnd_le : sr2lkrtTEnd csr lab lst REC ≤ REC + sr2lkrtaCE m nP numI A nT cR cJ`;
* `sr2lkrta_m_le : m ≤ nE · 2^w`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Per-tuple size term. -/
def sr2lkrtaU (nI A cR cJ : ℕ) : ℕ := nI * (cJ + 1) + cR * (cJ + A + 1) + 1

/-- The closed-form time bound of the core. -/
def sr2lkrtaCT (nE m nP nI A nT : ℕ) (cR cJ : ℕ → ℕ) : ℕ :=
  5000 * (nE + 1 + (m + 1) * (Nat.log 2 m + 1) + nP) +
    ∑ τ ∈ range nT, 6000 * sr2lkrtaU nI A (cR τ) (cJ τ)

/-- The closed-form extent bound of the core (above `REC`). -/
def sr2lkrtaCE (m nP nI A nT : ℕ) (cR cJ : ℕ → ℕ) : ℕ :=
  22 * m + nP + 2 + ∑ τ ∈ range nT, 9 * sr2lkrtaU nI A (cR τ) (cJ τ)

variable {numR numI numJ w nP : ℕ}

/-- The read total of a tuple is at most `cR · A`. -/
theorem sr2lkrta_tot_le {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (vf : ℕ → Fin numR) (n : ℕ) :
    sr2lkrtPre (sr2lkrtTrl (fun ρ => (vf ρ).val) csr.eOff) n ≤
      n * sr2lvtCapA (Sr2lcRd.ofCsr csr) numR := by
  unfold sr2lkrtPre
  calc ∑ r ∈ range n, sr2lkrtTrl (fun ρ => (vf ρ).val) csr.eOff r
      ≤ ∑ _r ∈ range n, sr2lvtCapA (Sr2lcRd.ofCsr csr) numR := by
        refine sum_le_sum fun r _ => ?_
        unfold sr2lkrtTrl sr2lvtCapA
        exact le_sup (f := fun v : Fin numR => (Sr2lcRd.ofCsr csr).eOff (v.val + 1) -
          (Sr2lcRd.ofCsr csr).eOff v.val) (mem_univ (vf r))
    _ = n * sr2lvtCapA (Sr2lcRd.ofCsr csr) numR := by simp

theorem sr2lkrta_tpT_le (nI cR cJ A tot : ℕ) (h : tot ≤ cR * A) :
    sr2lkrtTpT nI cR cJ tot + 120 + cR * cJ * 110 ≤ 6000 * sr2lkrtaU nI A cR cJ := by
  unfold sr2lkrtTpT sr2lkrtTcpT sr2lkrtLoopT sr2lkrtPsdT sr2lkrtaU
  nlinarith [Nat.zero_le (nI * cJ), Nat.zero_le (cR * cJ), Nat.zero_le (cR * A)]

/-- **The time of the core** in closed form. -/
theorem sr2lkrta_coreT_le {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (lab : Sr2lvtLab numR numJ nP)
    (lst : List (Sr2lcEdge numR numJ nP)) :
    sr2lkrtCoreT csr lab lst ≤ sr2lkrtaCT lst.length (sr2lkrtQ csr lst).length nP numI
      (sr2lvtCapA (Sr2lcRd.ofCsr csr) numR) lab.nT lab.cR lab.cJ := by
  generalize hA : sr2lvtCapA (Sr2lcRd.ofCsr csr) numR = A
  have hS : sr2lkrtSB lab lab.nT = ∑ τ ∈ range lab.nT, lab.cR τ * lab.cJ τ := rfl
  have hTl : sr2lkrtTlT numI lab.cR lab.cJ (fun τ ρ => (lab.vOf τ ρ).val) csr.eOff lab.nT +
      110 * sr2lkrtSB lab lab.nT ≤ ∑ τ ∈ range lab.nT, 6000 * sr2lkrtaU numI A (lab.cR τ)
        (lab.cJ τ) + 30 := by
    unfold sr2lkrtTlT
    rw [hS, mul_sum, add_right_comm, ← sum_add_distrib]
    gcongr with τ
    have := sr2lkrta_tpT_le numI (lab.cR τ) (lab.cJ τ) A _
      (hA ▸ sr2lkrta_tot_le csr (lab.vOf τ) (lab.cR τ))
    linarith
  rw [hS] at hTl
  unfold sr2lkrtCoreT sr2lkrtaCT sr2lkrtC1T sr2lkrtC2T sr2lkrtRecsT sr2lkrtGpT sr2lkrtPsdT
    sr2lkrtLoopT
  rw [hS]
  generalize (sr2lkrtQ csr lst).length = m
  generalize hL : Nat.log 2 m + 1 = L
  have hL1 : 1 ≤ L := by omega
  have h1 : 500 * ((m + 1) * L * (8 + 1)) + 230 * m ≤ 5000 * ((m + 1) * L) := by
    have : m ≤ (m + 1) * L := by nlinarith
    nlinarith
  omega

/-- **The end of the core** in closed form. -/
theorem sr2lkrta_tEnd_le {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (lab : Sr2lvtLab numR numJ nP)
    (lst : List (Sr2lcEdge numR numJ nP)) (REC : ℕ) :
    sr2lkrtTEnd csr lab lst REC ≤ REC + sr2lkrtaCE (sr2lkrtQ csr lst).length nP numI
      (sr2lvtCapA (Sr2lcRd.ofCsr csr) numR) lab.nT lab.cR lab.cJ := by
  generalize hA : sr2lvtCapA (Sr2lcRd.ofCsr csr) numR = A
  have key : ∀ n F0, sr2lkrtFr F0 numI lab.cR lab.cJ (fun τ ρ => (lab.vOf τ ρ).val) csr.eOff n +
      3 * sr2lkrtSB lab n ≤ F0 + ∑ τ ∈ range n, 9 * sr2lkrtaU numI A (lab.cR τ) (lab.cJ τ) := by
    intro n F0
    induction n with
    | zero => simp [sr2lkrtFr, sr2lkrtSB]
    | succ n ih =>
      rw [sr2lkrtFr_succ, sr2lkrtSB_succ, sum_range_succ]
      have ht : _ ≤ lab.cR n * A := hA ▸ sr2lkrta_tot_le csr (lab.vOf n) (lab.cR n)
      unfold sr2lkrtTpEnd
      generalize ∑ τ ∈ range n, 9 * sr2lkrtaU numI A (lab.cR τ) (lab.cJ τ) = S0 at ih ⊢
      have hU : 9 * sr2lkrtaU numI A (lab.cR n) (lab.cJ n) = 9 * (numI * lab.cJ n) + 9 * numI +
          9 * (lab.cR n * lab.cJ n) + 9 * (lab.cR n * A) + 9 * lab.cR n + 9 := by
        unfold sr2lkrtaU; ring
      rw [hU]
      generalize numI * lab.cJ n = X1 at *
      generalize lab.cR n * lab.cJ n = X2 at *
      generalize lab.cR n * A = X3 at *
      omega
  unfold sr2lkrtTEnd sr2lkrtF0 sr2lkrtaCE
  have := key lab.nT (REC + 22 * (sr2lkrtQ csr lst).length + 2 + 3 * sr2lkrtSB lab lab.nT + nP)
  omega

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
# Hub planner stage E: the greedy pass (`ModSr2Hub2PlanQCoreEGGreedy`)

Prefix `sr2h2qeg`. `sr2h2qeg_buckets`: the bucket lists of `sr2h2qerBk_meets` give `Sr2lcpBuckets`.
`sr2h2qeg_meets`: the class loop `sr2lcpGBody` with the one-order edge procedure writes
`greedyPhase edges` at `PH`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section
variable {V Q E : ℕ}

theorem sr2h2qeg_max_val {n : ℕ} (a b : Fin n) : (max a b).val = max a.val b.val := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Fin.le_iff_val_le_val.1 h)]
  · rw [max_eq_left h, max_eq_left (Fin.le_iff_val_le_val.1 h)]

/-- The bucket lists of the bucket pass are the buckets of the greedy. -/
theorem sr2h2qeg_buckets {μ : ℕ → ℤ} {HEAD NXT : ℕ} (edges : Fin E → PhaseEdge V Q)
    (ca cb : ℕ → ℕ) (hca : ∀ p (hp : p < E), ca p = (edges ⟨p, hp⟩).a.val)
    (hcb : ∀ p (hp : p < E), cb p = (edges ⟨p, hp⟩).b.val)
    (hLL : ∀ c < V, Sr2lcpLL μ NXT (μ (HEAD + c)) (sr2lcpBk (fun q => max (ca q) (cb q)) E c)) :
    Sr2lcpBuckets μ HEAD NXT edges (sr2lcpBk (fun q => max (ca q) (cb q)) E) := by
  intro c hc
  refine ⟨hLL c hc, sr2lcpBk_nodup _ _ _, fun p => ?_⟩
  rw [sr2lcpBk_mem]
  constructor
  · rintro ⟨hp, hm⟩
    refine ⟨hp, Fin.ext ?_⟩
    rw [sr2h2qeg_max_val, ← hca p hp, ← hcb p hp]
    exact hm
  · rintro ⟨hp, hm⟩
    refine ⟨hp, ?_⟩
    have := congrArg Fin.val hm
    rw [sr2h2qeg_max_val, ← hca p hp, ← hcb p hp] at this
    exact this

end

section
variable {V Q E : ℕ} [NeZero Q]

set_option maxHeartbeats 4000000 in
/-- **The greedy pass.** Everything but `BUF`, `PH` is frozen; all data lies below `BUF`. -/
theorem sr2h2qeg_meets (edges : Fin E → PhaseEdge V Q) {lim : Limits} {P : Program}
    {i iPE d : ℕ} {μ : ℕ → ℤ} {EA HEAD NXT BUF PH LV : ℕ}
    (hP : P[i]? = some (sr2lcpGBody iPE)) (hPE : P[iPE]? = some sr2h2qerPEBody)
    (ca cb qlo qhi HBr dsc Ωf REDf mf : ℕ → ℕ) (hvf : ℕ → ℕ → ℕ) (lv : ℕ → ℕ)
    (hca : ∀ p (hp : p < E), ca p = (edges ⟨p, hp⟩).a.val)
    (hcb : ∀ p (hp : p < E), cb p = (edges ⟨p, hp⟩).b.val)
    (hEA : Sr2lcpEA μ EA edges qlo qhi HBr dsc)
    (hLL : ∀ c < V, Sr2lcpLL μ NXT (μ (HEAD + c)) (sr2lcpBk (fun q => max (ca q) (cb q)) E c))
    (hD : ∀ p < E, μ (dsc p) = (Ωf p : ℤ) ∧ μ (dsc p + 1) = (REDf p : ℤ) ∧
      (∀ n < 3 * Q, μ (REDf p + n) = ((n % mf p : ℕ) : ℤ)) ∧
      (∀ x < mf p, μ (HBr p + x) = (hvf p x : ℤ)) ∧
      ∀ q, qlo p ≤ q → q < qhi p → μ (LV + q) = (lv q : ℤ) ∧ lv q < Q)
    (hgeo : ∀ p < E, 0 < mf p ∧ qlo p ≤ qhi p ∧ REDf p + 3 * Q ≤ BUF ∧ HBr p + mf p ≤ BUF ∧
      LV + qhi p ≤ BUF ∧ dsc p + 2 ≤ BUF)
    (hcost : ∀ p < E, ∀ ξo < Q, ∀ dir, (dir = 0 ∨ dir = 1) → ∀ s < Q,
      sr2h2qerESum Q (Ωf p) (mf p) (hvf p) ξo dir lv (qlo p) (qhi p) s =
        sr2lcpECost edges p ξo dir s)
    (bEA : EA + 6 * E ≤ BUF) (bH : HEAD + V ≤ BUF) (bN : NXT + E ≤ BUF)
    (bBP : BUF + Q ≤ PH) (hsp : PH + V ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h6w : (6 : ℤ) ≤ lim.word) (hQw : (3 * Q : ℤ) ≤ lim.word)
    (htab : (phaseTableSum edges : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim P i d [(V : ℤ), (Q : ℤ), ((0 : ℕ) : ℤ), (PH : ℤ), (HEAD : ℤ), (NXT : ℤ), (BUF : ℤ),
      (EA : ℤ), (LV : ℤ), ((0 : ℕ) : ℤ)] μ
      (sr2lcpGTime Q V (sr2lcpBk (fun q => max (ca q) (cb q)) E)
        (fun p => sr2h2qerPETime Q (qlo p) (qhi p)))
      fun _ μ' => (∀ c (hc : c < V), μ' (PH + c) = ((greedyPhase edges ⟨c, hc⟩).val : ℤ)) ∧
        ∀ a, (a < PH ∨ PH + V ≤ a) → (a < BUF ∨ BUF + Q ≤ a) → μ' a = μ a := by
  have hbk := sr2h2qeg_buckets (μ := μ) (HEAD := HEAD) edges ca cb hca hcb hLL
  have hPES := sr2h2qer_pe_spec (lim := lim) (P := P) (iPE := iPE) (w := 0) (BUF := BUF)
    (RED := 0) (LV := LV) edges hPE qlo qhi HBr dsc Ωf REDf mf hvf lv
    (fun μ' => ∀ a, (a < PH ∨ PH + V ≤ a) → (a < BUF ∨ BUF + Q ≤ a) → μ' a = μ a)
    (fun μ' hfz p hp => by
      obtain ⟨h0, h1, h2, h3, h4⟩ := hD p hp
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hgeo p hp
      have fz : ∀ a, a < BUF → μ' a = μ a := fun a ha => hfz a (Or.inl (by omega)) (Or.inl ha)
      refine ⟨by rw [fz _ (by omega)]; exact h0, by rw [fz _ (by omega)]; exact h1,
        fun n hn => by rw [fz _ (by omega)]; exact h2 n hn,
        fun x hx => by rw [fz _ (by omega)]; exact h3 x hx,
        fun q hq1 hq2 => by rw [fz _ (by omega)]; exact h4 q hq1 hq2⟩)
    (fun p hp => by
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hgeo p hp
      exact ⟨g1, g2, Or.inr g3, Or.inr g4, Or.inr g5, Or.inr g6, by omega, by omega, by omega,
        by omega⟩)
    (by omega) hsw hQw hcost
  refine Meets.of_body hP ?_
  exact sr2lcpG_ends (lim := lim) (P := P) (d := d) (μ := μ) edges iPE (w := 0) (PH := PH)
    (HEAD := HEAD) (NXT := NXT) (BUF := BUF) (EA := EA) (LV := LV) (RED := 0)
    qlo qhi HBr dsc (fun p => sr2h2qerPETime Q (qlo p) (qhi p))
    (fun μ' => ∀ a, (a < PH ∨ PH + V ≤ a) → (a < BUF ∨ BUF + Q ≤ a) → μ' a = μ a)
    _ hbk hEA (fun _ _ _ => rfl)
    (fun μ' μ'' h1 h2 a ha1 ha2 => by rw [h2 a ha1 ha2]; exact h1 a ha1 ha2)
    (Or.inl bEA) (Or.inl bN) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) (Or.inl bH) (by omega) (by omega) (by omega) (by omega) (by omega)
    hsw h6w hPES htab hd

end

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
# Hub planner stage E: the edge cost sums (`ModSr2Hub2PlanQCoreEGCost`)

Prefix `sr2h2qeg`. `sr2h2qeg_esum_eq`: the procedure's sum over the donor keys at `[qlo, qhi)`
is `Ω · Σ_{l0 ∈ L} H[red_r (l0 + d)]`, the semantic edge cost.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qeg_red {r w : ℕ} (hr : r ≤ w) (z : ZMod (2 ^ w)) :
    reduceMod hr z = (((z.val % 2 ^ r : ℕ)) : ZMod (2 ^ r)) := by
  rw [ZMod.natCast_mod]
  unfold reduceMod
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem sr2h2qeg_red_add {r w : ℕ} (hr : r ≤ w) (l d : ℕ) (_hl : l < 2 ^ w) (_hd : d < 2 ^ w) :
    reduceMod hr (((l : ℕ) : ZMod (2 ^ w)) + ((d : ℕ) : ZMod (2 ^ w))) =
      ((((l + d) % 2 ^ r : ℕ)) : ZMod (2 ^ r)) := by
  have : NeZero (2 ^ w) := ⟨by positivity⟩
  rw [sr2h2qeg_red, ← Nat.cast_add, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hr)]

/-- **The procedure's sum is the semantic edge cost.** -/
theorem sr2h2qeg_esum_eq {w r : ℕ} (hr : r ≤ w) (H : ZMod (2 ^ r) → ℕ) (Ω : ℕ)
    (L : Finset (ZMod (2 ^ w))) (lv : ℕ → ℕ) (qlo qhi : ℕ)
    (hlv : ∀ q, qlo ≤ q → q < qhi → lv q < 2 ^ w)
    (hinj : Set.InjOn (fun q => ((lv q : ℕ) : ZMod (2 ^ w))) (Finset.Ico qlo qhi : Set ℕ))
    (himg : (Finset.Ico qlo qhi).image (fun q => ((lv q : ℕ) : ZMod (2 ^ w))) = L)
    (ξo dir s : ℕ) (hξo : ξo < 2 ^ w) (hs : s < 2 ^ w) (hdir : dir = 0 ∨ dir = 1) :
    haveI : NeZero (2 ^ w) := ⟨by positivity⟩
    sr2h2qerESum (2 ^ w) Ω (2 ^ r) (fun x => H ((x : ℕ) : ZMod (2 ^ r))) ξo dir lv qlo qhi s =
      Ω * ∑ l0 ∈ L, H (reduceMod hr (l0 + (((sr2h2qerDf (2 ^ w) ξo dir s).val : ℕ) :
        ZMod (2 ^ w)))) := by
  have : NeZero (2 ^ w) := ⟨by positivity⟩
  unfold sr2h2qerESum
  rw [Finset.mul_sum, ← himg, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_Ico] at hq
  rw [sr2h2qer_idx_mod (Nat.pow_dvd_pow 2 hr) ξo dir (lv q) s hξo hs hdir,
    sr2h2qeg_red_add hr _ _ (hlv q hq.1 hq.2) (sr2h2qerDf (2 ^ w) ξo dir s).isLt]

/-- **The greedy pass's time**, when every edge has at most one donor key. -/
theorem sr2h2qeg_time_le (f : ℕ → ℕ) (nE V Q : ℕ) (qlo qhi : ℕ → ℕ)
    (h1 : ∀ p < nE, qhi p - qlo p ≤ 1) :
    sr2lcpGTime Q V (sr2lcpBk f nE) (fun p => sr2h2qerPETime Q (qlo p) (qhi p)) ≤
      40 * V + 10 + nE * (74 * Q + 261) := by
  refine (sr2lcpGTime_le f nE V Q _).trans ?_
  have : ∑ p ∈ Finset.range nE, (sr2h2qerPETime Q (qlo p) (qhi p) + 44 * Q + 181) ≤
      ∑ _p ∈ Finset.range nE, (74 * Q + 261) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have := h1 p (Finset.mem_range.1 hp)
    unfold sr2h2qerPETime
    have : (qhi p - qlo p) * (30 * Q + 60) ≤ 1 * (30 * Q + 60) := Nat.mul_le_mul_right _ this
    omega
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
  omega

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
# Projected wFrame core, Proc A: geometry and dense scratch frame (`ModSr2LayVisKindProjRamFrCa`)

Prefix `sr2lvkpfrca`. `sr2lvkpfrcaBody np iG iLg iF`, args `[PB, FR, POOL, numR, numJ, nP, Z]`:
`PG := PB + np`; the G procedure (`sr2lvkpgl_meets`) writes the projected geometry `g` at `PG`
and returns `R0 = PG + len`; `Wb := nK + NF + NO + log₂(numR + numJ + nP + 1) + 1`;
`SCRF := R0 + Z`, `EA := sr2lkrfwEnd SCRF numR numJ nP 1`; the dense writer (`sr2lvkdfw_meets`,
menu `[ent]`, `ie = 0`, `t = 0`) writes `sr2lvgFrame g ent 0 π` at `SCRF` (scratch from `EA`).
Returns `R0`.

**`sr2lvkpfrca_meets`**: the BIN/ROW/MID tables of the scratch frame (addresses at
`SCRF + 5/6/7`, inside `[SCRF, EA)`, entries `g.binN`, `g.rowN`, `g.midN`), and every cell below
`PG` or in `[R0, SCRF)` kept.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Proc A. Args `0 PB, 1 FR, 2 POOL, 3 numR, 4 numJ, 5 nP, 6 Z`; locals `7 PG, 8 R0, 9 Wb,
10 SCRF, 11 EA, 12 junk`. -/
def sr2lvkpfrcaBody (np iG iLg iF : ℕ) : Stmt :=
  .set 7 (v 0 +' k np) ;;
  .call iG [v 0, v 1, v 7] 8 ;;
  .call iLg [v 3 +' v 4 +' v 5 +' k 1] 9 ;;
  .set 9 (M (v 7) +' M (v 7 +' k 1) +' M (v 7 +' k 3) +' v 9 +' k 1) ;;
  .set 10 (v 8 +' v 6) ;;
  .set 11 (v 10 +' k 12 +' k 3 *' (v 3 *' v 5) +' v 3 *' v 4 +' k 1) ;;
  .call iF [v 7, v 2, v 3, v 4, v 5, v 9, k 0, k 0, v 11, v 10] 12 ;;
  .ite (v 3 =' k 0) (.store (v 10 +' k 5) (k 0) ;; .store (v 10 +' k 6) (k 0)) .skip ;;
  .set 0 (v 8)

section Inst

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The dense-writer width. -/
noncomputable def sr2lvkpfrcaWb (numR numJ nP : ℕ) : ℕ :=
  (sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).NF + sr2lvkpgiNO L W η N es +
    Nat.log2 (numR + numJ + nP + 1) + 1

/-- The geometry. -/
noncomputable abbrev sr2lvkpfrcaG
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) : Sr2lvgPar :=
  sr2lvkpPar L W η N es (sr2lvkpWord L W η N es φ)

/-- `R0 = PB + np + len`. -/
noncomputable def sr2lvkpfrcaR0 (PB : ℕ) : ℕ := PB + sr2lvkprpNp L.nb + sr2lvkpgiLen L W η N es

/-- Time of Proc A. -/
noncomputable def sr2lvkpfrcaT (numR numJ nP : ℕ) : ℕ :=
  sr2lvkpgiT L W η N es + srLog2Steps (numR + numJ + nP + 1) +
    sr2lvkdfwT numR numJ nP (sr2lvkpfrcaWb L W η N es numR numJ nP) + 200

theorem sr2lvkpfrca_gNO
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) :
    (sr2lvkpfrcaG L W η N es φ).NO = sr2lvkpgiNO L W η N es ∧
      (sr2lvkpfrcaG L W η N es φ).nK = (sr2lvkpGd L W N es).nK ∧
      (sr2lvkpfrcaG L W η N es φ).NF = (sr2lvkpGd L W N es).NF := by
  have h := sr2lvkpgi_par L W η N es (sr2lvkpWord L W η N es φ)
  unfold sr2lvkpfrcaG
  refine ⟨?_, ?_, ?_⟩
  · rw [← h]; rfl
  · rw [← h]; rfl
  · rw [← h]; rfl

end Inst

theorem sr2lvkpfrca_ld {μ : ℕ → ℤ} {a : ℤ} {b : ℕ} (h : a = (b : ℤ)) {z : ℤ} (hz : μ b = z) :
    μ a.toNat = z := by
  subst h; simpa using hz

/-- A table read back from a frame lies in `[OUT, END)` as a block. -/
theorem sr2lvkpfrca_blk {n m T OUT END : ℕ}
    (h : ∀ (v : Fin n) (a : Fin m), OUT ≤ T + v.val * m + a.val ∧ T + v.val * m + a.val < END) :
    ∀ x, T ≤ x → x < T + n * m → OUT ≤ x ∧ x < END := by
  intro x h1 h2
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp at h2; omega
    · exact h0
  have hq : (x - T) / m < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have hr : (x - T) % m < m := Nat.mod_lt _ hm
  have := h ⟨_, hq⟩ ⟨_, hr⟩
  have e : T + (x - T) / m * m + (x - T) % m = x := by
    have := Nat.div_add_mod' (x - T) m; omega
  simp only at this
  rw [e] at this
  exact this

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 20000 in
/-- **Proc A meets** its contract. -/
theorem sr2lvkpfrca_meets {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    {η : ℚ} {N : ℕ} {lim : Limits} {Q : Program} {p bG bF iLg iDiv iBits iLow iPass dp : ℕ}
    (hp : Q[p]? = some (sr2lvkpfrcaBody (sr2lvkprpNp L.nb) bG iLg bF))
    (hG : ∀ i < 25, Q[bG + i]? = (sr2lvkpglLib L W bG)[i]?)
    (hF : ∀ i < 20, Q[bF + i]? = (sr2lvkdfwLib bF iDiv iBits iLow iPass)[i]?)
    (hLg : Q[iLg]? = some srLog2Body) (hdv : Q[iDiv]? = some srDivNatBody)
    (hbits : Q[iBits]? = some sr2lkreBitsBody) (hlow : Q[iLow]? = some sr2lkreLowBody)
    (hpass : Q[iPass]? = some sr2lkrePassBody) (hd : dp + 10 < lim.depth)
    {μ : ℕ → ℤ} {numR numJ nP POOL FR PB Z : ℕ} {π : Fin numJ → Fin nP}
    (es : List ℕ) (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (ent : List IncFactor × ℕ)
    (hseg : Seg μ PB (sr2lvkpRamPar S L W η N es))
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hlimG : Sr2lvkpgiLim lim L W η N es PB FR (PB + sr2lvkprpNp L.nb))
    (hpool : ∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ))
    (hPA : POOL + numJ ≤ PB + sr2lvkprpNp L.nb) (hP0 : 0 < nP)
    (hsp : sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB + Z) numR numJ nP 1 +
      sr2lvkdfwLen (sr2lvkpfrcaWb L W η N es numR numJ nP) numR numJ nP (sr2lvgSL numJ nP) ≤
      lim.space)
    (hword : (((2 * sr2lvkpfrcaWb L W η N es numR numJ nP + 3) *
      2 ^ (2 * sr2lvkpfrcaWb L W η N es numR numJ nP + 2) : ℕ) : ℤ) + lim.space ≤ lim.word) :
    Meets lim Q p dp [(PB : ℤ), (FR : ℤ), (POOL : ℤ), (numR : ℤ), (numJ : ℤ), (nP : ℤ), (Z : ℤ)]
      μ (sr2lvkpfrcaT L W η N es numR numJ nP)
      (fun res μ' => res = (sr2lvkpfrcaR0 L W η N es PB : ℤ) ∧
        (0 < numR → Sr2lcFrameLoc μ' (sr2lvkpfrcaR0 L W η N es PB + Z)
          (sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB + Z) numR numJ nP 1) [ent]
          (sr2lvgFrame (sr2lvkpfrcaG L W η N es φ) ent 0 (numR := numR) π)) ∧
        (∃ BIN ROW MID : ℕ,
          μ' (sr2lvkpfrcaR0 L W η N es PB + Z + 5) = (BIN : ℤ) ∧
          μ' (sr2lvkpfrcaR0 L W η N es PB + Z + 6) = (ROW : ℤ) ∧
          μ' (sr2lvkpfrcaR0 L W η N es PB + Z + 7) = (MID : ℤ) ∧
          BIN + numR * nP ≤ sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB + Z) numR numJ nP 1 ∧
          ROW + numR * nP ≤ sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB + Z) numR numJ nP 1 ∧
          (sr2lvkpfrcaR0 L W η N es PB + Z ≤ BIN ∨ numR = 0 ∧ BIN = 0) ∧
          (sr2lvkpfrcaR0 L W η N es PB + Z ≤ ROW ∨ numR = 0 ∧ ROW = 0) ∧
          (∀ x, BIN ≤ x → x < BIN + numR * nP → sr2lvkpfrcaR0 L W η N es PB + Z ≤ x ∧
            x < sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB + Z) numR numJ nP 1) ∧
          (∀ x, ROW ≤ x → x < ROW + numR * nP → sr2lvkpfrcaR0 L W η N es PB + Z ≤ x ∧
            x < sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB + Z) numR numJ nP 1) ∧
          (∀ x, MID ≤ x → x < MID + numR * numJ → sr2lvkpfrcaR0 L W η N es PB + Z ≤ x ∧
            x < sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB + Z) numR numJ nP 1) ∧
          (∀ v < numR, ∀ a < nP,
            μ' (BIN + (v * nP + a)) = ((sr2lvkpfrcaG L W η N es φ).binN v a : ℤ) ∧
            μ' (ROW + (v * nP + a)) = ((sr2lvkpfrcaG L W η N es φ).rowN v a : ℤ)) ∧
          (∀ (v : Fin numR) (j : Fin numJ), μ' (MID + (v.val * numJ + j.val)) =
            ((sr2lvkpfrcaG L W η N es φ).midN (sr2lvgSL numJ nP) (j.val / nP) (π j).val : ℤ))) ∧
        ∀ a, (a < PB + sr2lvkprpNp L.nb ∨
          (sr2lvkpfrcaR0 L W η N es PB ≤ a ∧ a < sr2lvkpfrcaR0 L W η N es PB + Z)) →
          μ' a = μ a) := by
  have gL : ∀ i (hi : i < 20), Q[bF + i]? = some ((sr2lvkdfwLib bF iDiv iBits iLow iPass)[i]'(by
      simp [sr2lvkdfwLib]; omega)) := fun i hi => by rw [hF i hi, List.getElem?_eq_getElem]
  -- names
  set g := sr2lvkpfrcaG L W η N es φ with hg
  obtain ⟨hgNO, hgK, hgF⟩ := sr2lvkpfrca_gNO L W η N es φ
  rw [← hg] at hgNO hgK hgF
  obtain ⟨PG, hPG⟩ : ∃ x, x = PB + sr2lvkprpNp L.nb := ⟨_, rfl⟩
  rw [← hPG] at hlimG hPA ⊢
  obtain ⟨len, hlen⟩ : ∃ x, x = sr2lvkpgiLen L W η N es := ⟨_, rfl⟩
  have hR0 : sr2lvkpfrcaR0 L W η N es PB = PG + len := by
    rw [hPG, hlen]; rfl
  rw [hR0] at hsp ⊢
  obtain ⟨Wb, hWb⟩ : ∃ x, x = sr2lvkpfrcaWb L W η N es numR numJ nP := ⟨_, rfl⟩
  rw [← hWb] at hsp hword
  obtain ⟨SCRF, hSCRF⟩ : ∃ x, x = PG + len + Z := ⟨_, rfl⟩
  rw [← hSCRF] at hsp ⊢
  obtain ⟨EA, hEA⟩ : ∃ x, x = sr2lkrfwEnd SCRF numR numJ nP 1 := ⟨_, rfl⟩
  rw [← hEA] at hsp ⊢
  have hEAv : EA = SCRF + 12 + 3 * (numR * nP) + numR * numJ + 1 := by rw [hEA]; rfl
  have hspz : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hsw : (lim.space : ℤ) ≤ lim.word := by
    have : (0 : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := Nat.cast_nonneg _
    linarith
  have hspE : EA ≤ lim.space := by
    have := Nat.zero_le (sr2lvkdfwLen Wb numR numJ nP (sr2lvgSL numJ nP)); omega
  refine Meets.of_body hp ?_
  unfold sr2lvkpfrcaBody sr2lvkpfrcaT
  rw [← hWb]
  -- PG
  have hPGz : (PG : ℤ) = PB + ((sr2lvkprpNp L.nb : ℕ) : ℤ) := by rw [hPG]; push_cast; ring
  have hPBw : (PB : ℤ) + ((sr2lvkprpNp L.nb : ℕ) : ℤ) ≤ lim.word := by
    have : (PB : ℤ) + ((sr2lvkprpNp L.nb : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast (show PB + sr2lvkprpNp L.nb ≤ lim.space by omega)
    linarith
  light_set (PG : ℤ) using hPGz, hPBw
  -- the geometry
  have hGl := sr2lvkpgl_meets (P := Q) (b := bG) (d := dp + 1) hG (by omega) φ hseg hdig hlimG
  rw [← hlen] at hGl
  light_call hGl with r1 μ1 ⟨rfl, hPL, hk1, hTabs⟩
  obtain ⟨t5, t6, t7, t8, t9⟩ := hTabs
  -- log2
  obtain ⟨n0, hn0⟩ : ∃ x, x = numR + numJ + nP + 1 := ⟨_, rfl⟩
  have eWb : Wb = g.nK + g.NF + g.NO + Nat.log2 n0 + 1 := by
    rw [hWb, hn0, hgNO, hgK, hgF]; rfl
  have hn0lt : n0 < 2 ^ (Nat.log2 n0 + 1) := Nat.lt_log2_self
  have h2W : 2 ^ (Nat.log2 n0 + 1) ≤ 2 ^ Wb := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hBig : 2 ^ (Wb + 1) ≤ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hn0z : ((2 * n0 + 2 : ℕ) : ℤ) ≤ lim.word := by
    have e1 : 2 * n0 + 2 ≤ 2 ^ (Wb + 1) := by rw [pow_succ]; omega
    have : ((2 * n0 + 2 : ℕ) : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
      exact_mod_cast e1.trans hBig
    linarith
  have hLgM := srLog2_meets (lim := lim) (P := Q) (d := dp + 1) (n := n0) (μ := μ1) hLg
    (by rw [hn0]; omega) hn0z
  have hn0e : ((numR : ℤ) + numJ + nP + 1) = (n0 : ℤ) := by rw [hn0]; push_cast; ring
  have hT0 : (srLog2Steps n0 : ℤ) = (srLog2Steps (1 + numR + numJ + nP) : ℤ) := by
    rw [hn0]; congr 2; omega
  light_call hLgM using hn0e, hT0 with r2 μ2 ⟨rfl, rfl⟩
  -- Wb
  obtain ⟨SFT, SOT, RFT, ROT, SIGT, a0, a1, -, a3, -⟩ := hPL.at
  replace a0 : μ2 PG = (g.nK : ℤ) := a0
  replace a1 : μ2 (PG + 1) = (g.NF : ℤ) := a1
  replace a3 : μ2 (PG + 3) = (g.NO : ℤ) := a3
  have l0 := sr2lvkpfrca_ld (μ := μ2) (a := (PG : ℤ)) (b := PG) rfl a0
  have l1 := sr2lvkpfrca_ld (μ := μ2) (a := (PG : ℤ) + 1) (b := PG + 1) (by push_cast; ring) a1
  have l3 := sr2lvkpfrca_ld (μ := μ2) (a := (PG : ℤ) + 3) (b := PG + 3) (by push_cast; ring) a3
  have hWbz : (Wb : ℤ) = (g.nK : ℤ) + g.NF + g.NO + (Nat.log2 n0 : ℤ) + 1 := by
    rw [eWb]; push_cast; ring
  have hWbw : (Wb : ℤ) ≤ lim.word := by
    have : ((Wb : ℕ) : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
      exact_mod_cast (show Wb ≤ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) by
        have : Wb < 2 ^ (2 * Wb + 2) := lt_of_lt_of_le Nat.lt_two_pow_self
          (Nat.pow_le_pow_right (by norm_num) (by omega))
        nlinarith)
    linarith
  have hLen : len = 11 + sr2lvkdtlTT (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpGd L W N es).NF
      (sr2lvkpgiNO L W η N es) + sr2lvkpgiW L W η N es +
      2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK * L.nb +
      (sr2lvkpruList L W).length + sr2lvkpraLen L.nb +
      ((sr2lvkpGd L W N es).Bt + 1) * ((sr2lvkpGd L W N es).Bt + 1) +
      sr2lvkpgiW L W η N es := by rw [hlen]; rfl
  have h11 : 11 ≤ len := by rw [hLen]; omega
  have hPG1 : (PG : ℤ) + 1 < lim.space := by exact_mod_cast (show PG + 1 < lim.space by omega)
  have hPG3 : (PG : ℤ) + 3 < lim.space := by exact_mod_cast (show PG + 3 < lim.space by omega)
  have hPG0 : (PG : ℤ) < lim.space := by exact_mod_cast (show PG < lim.space by omega)
  light_set (Wb : ℤ) using l0, l1, l3, a0, a1, a3, hWbz, hPG0, hPG1, hPG3, hWbw
  -- SCRF, EA
  have hSz : ((PG + len : ℕ) : ℤ) + (Z : ℤ) = (SCRF : ℤ) := by rw [hSCRF]; push_cast; ring
  have hSw : (SCRF : ℤ) ≤ lim.word := by
    have : (SCRF : ℤ) ≤ lim.space := by exact_mod_cast (show SCRF ≤ lim.space by omega)
    linarith
  light_set (SCRF : ℤ) using hSz, hSw
  have hEz : (SCRF : ℤ) + 12 + 3 * ((numR : ℤ) * nP) + (numR : ℤ) * numJ + 1 = (EA : ℤ) := by
    rw [hEAv]; push_cast; ring
  have hEw : (EA : ℤ) ≤ lim.word := by
    have : (EA : ℤ) ≤ lim.space := by exact_mod_cast hspE
    linarith
  have hm1 : (numR : ℤ) * nP ≤ lim.word := by
    have : ((numR * nP : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show numR * nP ≤ lim.space by omega)
    push_cast at this; linarith
  have hm2 : (numR : ℤ) * numJ ≤ lim.word := by
    have : ((numR * numJ : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast (show numR * numJ ≤ lim.space by omega)
    push_cast at this; linarith
  light_set (EA : ℤ) using hEz, hEw, hm1, hm2
  -- the dense writer
  have hTT : sr2lvkdtlTT (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpGd L W N es).NF
      (sr2lvkpgiNO L W η N es) = 2 * (2 ^ (sr2lvkpGd L W N es).nK * (sr2lvkpGd L W N es).NF) +
        2 * (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpgiNO L W η N es) := rfl
  have hk1' : ∀ a < PG, μ2 a = μ a := fun a ha => hk1 a (Or.inl ha)
  have hFw := sr2lvkdfw_meets (lim := lim) (P := Q) (b := bF) (d := dp + 1) hF hdv hbits hlow
    hpass (by omega) (μ := μ2) (g := g) (PG := PG) (PGE := PG + len) (SFT := PG + 11)
    (SOT := PG + 11 + 2 ^ (sr2lvkpGd L W N es).nK * (sr2lvkpGd L W N es).NF)
    (RFT := PG + 11 + 2 ^ (sr2lvkpGd L W N es).nK * (sr2lvkpGd L W N es).NF +
      2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpgiNO L W η N es)
    (ROT := PG + 11 + 2 ^ (sr2lvkpGd L W N es).nK * (sr2lvkpGd L W N es).NF +
      2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpgiNO L W η N es +
      2 ^ (sr2lvkpGd L W N es).nK * (sr2lvkpGd L W N es).NF)
    (SIGT := PG + 11 + sr2lvkdtlTT (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpGd L W N es).NF
      (sr2lvkpgiNO L W η N es) + sr2lvkpgiW L W η N es)
    (PA := POOL) (numR := numR) (numJ := numJ) (nP := nP) (Wb := Wb) (ie := 0) (t := 0)
    (SCR := EA) (OUT := SCRF) (π := π) (menu := [ent]) (ent := ent)
    hPL t5 t6 t7 t8 t9 (by omega)
    (by rw [hgK, hgF, hgNO, hLen, hTT]; omega)
    (by omega) (sr2lvkpi_par_ok L W η N es _) (by rw [eWb]; omega) hword rfl (Nat.zero_le _)
    (Nat.zero_le _) (fun j => by rw [hk1' _ (by have := j.isLt; omega)]; exact hpool j)
    (by omega) (by omega) (by omega) (by omega) hP0 (by rw [hEA]) hsp
  rw [← hEA] at hFw
  light_call hFw with r3 μ3 ⟨-, hFL, hk3⟩
  have hk : ∀ a, (a < PG ∨ (PG + len ≤ a ∧ a < SCRF)) → μ3 a = μ a := by
    intro a ha
    rw [hk3 a (by omega) (Or.inl (by omega))]
    exact hk1 a (by omega)
  have hE12 : SCRF + 12 ≤ EA := by omega
  obtain ⟨BIN, ROW, MID, e5, e6, e7, hB, hRw, hM⟩ := sr2lvkpfrr_tabs hFL hE12
  have hBblk := sr2lvkpfrca_blk fun v a => (⟨(hB v a).1, (hB v a).2.1⟩ : _ ∧ _)
  have hRblk := sr2lvkpfrca_blk fun v a => (⟨(hRw v a).1, (hRw v a).2.1⟩ : _ ∧ _)
  have hMblk := sr2lvkpfrca_blk fun v j => (⟨(hM v j).1, (hM v j).2.1⟩ : _ ∧ _)
  have hS7 : ((SCRF + 7 : ℕ) : ℤ) < lim.space := by exact_mod_cast (show SCRF + 7 < lim.space by omega)
  have e5z : ((SCRF + 5 : ℕ) : ℤ) = (SCRF : ℤ) + 5 := by push_cast; ring
  have e6z : ((SCRF + 6 : ℕ) : ℤ) = (SCRF : ℤ) + 6 := by push_cast; ring
  light_if h1 h2 : (numR : ℤ) = 0
  · have hR0' : numR = 0 := by exact_mod_cast h1
    light_store (SCRF + 5) (0 : ℤ) using e5z
    light_store (SCRF + 6) (0 : ℤ) using e6z
    light_set (((PG + len : ℕ) : ℤ))
    refine ⟨rfl, fun h => by omega, ⟨0, 0, MID, by simp [Function.update_apply], by simp [Function.update_apply],
      ?_, by simp [hR0'], by simp [hR0'], Or.inr ⟨hR0', rfl⟩, Or.inr ⟨hR0', rfl⟩, ?_, ?_, ?_, ?_, fun v j => ?_⟩, fun a ha => ?_⟩
    · dsimp only; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact e7
    · intro x h1 h2; rw [hR0'] at h2; first | omega | simp at h2
    · intro x h1 h2; rw [hR0'] at h2; first | omega | simp at h2
    · intro x h1 h2; rw [hR0'] at h2; first | omega | simp at h2
    · intro v hv; exact absurd hv (by omega)
    · exact absurd v.isLt (by omega)
    · dsimp only; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hk a (by omega)
  · have hRpos : 0 < numR := by omega
    have hnn : 0 < numR * nP := Nat.mul_pos hRpos hP0
    light_set (((PG + len : ℕ) : ℤ))
    refine ⟨rfl, fun _ => hFL, ⟨BIN, ROW, MID, e5, e6, e7, ?_, ?_,
      Or.inl (hBblk BIN le_rfl (by omega)).1, Or.inl (hRblk ROW le_rfl (by omega)).1,
      hBblk, hRblk, hMblk, fun v hv a ha => ⟨?_, ?_⟩, fun v j => ?_⟩, hk⟩
    · have := (hBblk (BIN + numR * nP - 1) (by omega) (by omega)).2; omega
    · have := (hRblk (ROW + numR * nP - 1) (by omega) (by omega)).2; omega
    · have := (hB ⟨v, hv⟩ ⟨a, ha⟩).2.2
      rw [← Nat.add_assoc]; exact this
    · have := (hRw ⟨v, hv⟩ ⟨a, ha⟩).2.2
      rw [← Nat.add_assoc]; exact this
    · have := (hM v j).2.2
      rw [← Nat.add_assoc]; exact this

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
# Projected wFrame: Φ and the radices as constant tables (`ModSr2LayVisKindProjRamFrQm`)

Prefix `sr2lvkpfrq`. Pure math. The entry, the local tables and hence `Φ` of the projected frame
depend on the instance only through the copy vector `kk = sr2lvkpKk` (`kk_g ≤ B = sr2lvkdB`,
`sr2lvkprw_kk_le`). With the **copy key** `key = sr2itEncD (B+1) kk nb` (Horner in RAM) every
such datum is a constant table entry indexed by `key < (B+1)^nb`:

* `sr2lvkpfrqEnt L W key` (`= sr2lvkpEnt` at the instance key, `sr2lvkpfrq_ent`);
* `sr2lvkpfrqPhi L W key` (`Φ` as naturals; `sr2lvkpfrq_phi`: entry `i` cast is `F.Φ[i]`);
* the radix lists `(sr2lnkfA/B/C ent).getD g 1`.

The records `sr2lvkpfRec` do not depend on `η, N, es` (`sr2lvkpfrq_rec`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Defs

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)

/-- The copy radix `B + 1`. -/
noncomputable def sr2lvkpfrqR : ℕ := sr2lvkdB L W + 1

/-- The copy vector of a key. -/
noncomputable def sr2lvkpfrqKs (key : ℕ) : Fin L.nb → ℕ := fun g => incDigit (sr2lvkpfrqR L W) key g.val

/-- The copies of a key (`0` outside `nb`). -/
noncomputable def sr2lvkpfrqKk (key : ℕ) (g : ℕ) : ℕ :=
  if g < L.nb then incDigit (sr2lvkpfrqR L W) key g else 0

/-- The entry of a key. -/
noncomputable def sr2lvkpfrqEnt (key : ℕ) : List IncFactor × ℕ :=
  (sr2itFactors (sr2lvkdTy L W) (sr2lvkpfrqKs L W key), sr2lvkpMB L W)

/-- The constant cell record (its W12 fields do not depend on the instance). -/
noncomputable def sr2lvkpfrqC : Sr2lvkpfCells := sr2lvkpCellsOf L W 0 0 []

/-- The local tables of a key. -/
noncomputable def sr2lvkpfrqLoc (key : ℕ) : Sr2lakLoc :=
  sr2lvkpfLoc (sr2lvkpfrqC L W) (sr2lvkpfrqKk L W key) (sr2lvkpAbu L W)

/-- `Φ` of a key, as naturals. -/
noncomputable def sr2lvkpfrqPhi (key : ℕ) : List ℕ :=
  (sr2itPhi (sr2lnkfUs (sr2lvkpfrqEnt L W key)) (sr2lvkpfrqLoc L W key).tabs).map Int.toNat

/-- The number of keys. -/
noncomputable def sr2lvkpfrqNK : ℕ := sr2lvkpfrqR L W ^ L.nb

/-- The flat `Φ` table, its offsets and lengths. -/
noncomputable def sr2lvkpfrqPT : List ℕ := (List.range (sr2lvkpfrqNK L W)).flatMap (sr2lvkpfrqPhi L W)
noncomputable def sr2lvkpfrqOT : List ℕ := sr2lkrfrOffs (sr2lvkpfrqPhi L W) (List.range (sr2lvkpfrqNK L W))
noncomputable def sr2lvkpfrqLT : List ℕ :=
  (List.range (sr2lvkpfrqNK L W)).map fun key => (sr2lvkpfrqPhi L W key).length

/-- The radices of a key (`r = 0, 1, 2`: `A, B, C`). -/
noncomputable def sr2lvkpfrqRad (r key : ℕ) : List ℕ :=
  (List.range L.nb).map fun g =>
    ((match r with | 0 => sr2lnkfA | 1 => sr2lnkfB | _ => sr2lnkfC) (sr2lvkpfrqEnt L W key)).getD g 1

/-- The flat radix table and its offsets. -/
noncomputable def sr2lvkpfrqRT (r : ℕ) : List ℕ :=
  (List.range (sr2lvkpfrqNK L W)).flatMap (sr2lvkpfrqRad L W r)
noncomputable def sr2lvkpfrqRO (r : ℕ) : List ℕ :=
  sr2lkrfrOffs (sr2lvkpfrqRad L W r) (List.range (sr2lvkpfrqNK L W))

/-- The copy key of an instance. -/
noncomputable def sr2lvkpfrqKey (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2itEncD (sr2lvkpfrqR L W) (sr2lvkpKk L W η N es) L.nb

end Defs

section Math

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lvkpfrq_R_pos : 0 < sr2lvkpfrqR L W := by unfold sr2lvkpfrqR; omega

theorem sr2lvkpfrq_kk_lt (g : ℕ) : sr2lvkpKk L W η N es g < sr2lvkpfrqR L W := by
  have := sr2lvkprw_kk_le L W η N es g; unfold sr2lvkpfrqR; omega

theorem sr2lvkpfrq_key_lt : sr2lvkpfrqKey L W η N es < sr2lvkpfrqNK L W :=
  sr2itEncD_lt fun s _ => sr2lvkpfrq_kk_lt L W η N es s

theorem sr2lvkpfrq_digit {g : ℕ} (hg : g < L.nb) :
    incDigit (sr2lvkpfrqR L W) (sr2lvkpfrqKey L W η N es) g = sr2lvkpKk L W η N es g :=
  sr2itEncD_digit (sr2lvkpfrq_R_pos L W) (fun s _ => sr2lvkpfrq_kk_lt L W η N es s) g hg

theorem sr2lvkpfrq_ks : sr2lvkpfrqKs L W (sr2lvkpfrqKey L W η N es) = sr2lvkpKs L W η N es := by
  funext g
  rw [sr2lvkpfrqKs, sr2lvkpfrq_digit L W η N es g.isLt]
  simp [sr2lvkpKk, g.isLt]

theorem sr2lvkpfrq_kk (g : ℕ) :
    sr2lvkpfrqKk L W (sr2lvkpfrqKey L W η N es) g = sr2lvkpKk L W η N es g := by
  unfold sr2lvkpfrqKk
  split_ifs with hg
  · exact sr2lvkpfrq_digit L W η N es hg
  · simp [sr2lvkpKk, hg]

/-- **The entry** of the instance key. -/
theorem sr2lvkpfrq_ent :
    sr2lvkpfrqEnt L W (sr2lvkpfrqKey L W η N es) = sr2lvkpEnt L W η N es := by
  unfold sr2lvkpfrqEnt sr2lvkpEnt; rw [sr2lvkpfrq_ks]

/-- A W12 record only reads the N-independent fields of the cells. -/
theorem sr2lvkpfrq_rec_congr {C C' : Sr2lvkpfCells} (h1 : C.isP = C'.isP) (h2 : C.LA = C'.LA)
    (h3 : C.LB = C'.LB) (h4 : C.fc = C'.fc) (h5 : C.yc = C'.yc) (h6 : C.ac = C'.ac)
    (h7 : C.kE = C'.kE) (h8 : C.tab = C'.tab) (g : ℕ) : sr2lvkpfRec C g = sr2lvkpfRec C' g := by
  obtain ⟨isP, LA, LB, fc, yc, ac, kE, oc, ro, ko, so, tab⟩ := C
  obtain ⟨isP', LA', LB', fc', yc', ac', kE', oc', ro', ko', so', tab'⟩ := C'
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8
  subst h1 h2 h3 h4 h5 h6 h7 h8
  rfl

/-- The W12 records do not depend on the instance. -/
theorem sr2lvkpfrq_rec (g : ℕ) :
    sr2lvkpfRec (sr2lvkpCellsOf L W η N es) g = sr2lvkpfRec (sr2lvkpfrqC L W) g :=
  sr2lvkpfrq_rec_congr (C := sr2lvkpCellsOf L W η N es) (C' := sr2lvkpfrqC L W)
    ((rfl : (sr2lvkpCellsOf L W η N es).isP = sr2lvkpIsP L W).trans
      (rfl : (sr2lvkpCellsOf L W 0 0 []).isP = sr2lvkpIsP L W).symm)
    ((rfl : (sr2lvkpCellsOf L W η N es).LA = fun g => (sr2lvkpLAB L W g).1).trans
      (rfl : (sr2lvkpCellsOf L W 0 0 []).LA = fun g => (sr2lvkpLAB L W g).1).symm)
    ((rfl : (sr2lvkpCellsOf L W η N es).LB = fun g => (sr2lvkpLAB L W g).2.1).trans
      (rfl : (sr2lvkpCellsOf L W 0 0 []).LB = fun g => (sr2lvkpLAB L W g).2.1).symm)
    ((rfl : (sr2lvkpCellsOf L W η N es).fc = sr2lvkpFc L W).trans
      (rfl : (sr2lvkpCellsOf L W 0 0 []).fc = sr2lvkpFc L W).symm)
    ((rfl : (sr2lvkpCellsOf L W η N es).yc = sr2lvkpYc L W).trans
      (rfl : (sr2lvkpCellsOf L W 0 0 []).yc = sr2lvkpYc L W).symm)
    ((rfl : (sr2lvkpCellsOf L W η N es).ac = sr2lvkpAc L W).trans
      (rfl : (sr2lvkpCellsOf L W 0 0 []).ac = sr2lvkpAc L W).symm)
    ((rfl : (sr2lvkpCellsOf L W η N es).kE = sr2lvkpKE L W).trans
      (rfl : (sr2lvkpCellsOf L W 0 0 []).kE = sr2lvkpKE L W).symm)
    ((rfl : (sr2lvkpCellsOf L W η N es).tab = sr2lvkpTab L W).trans
      (rfl : (sr2lvkpCellsOf L W 0 0 []).tab = sr2lvkpTab L W).symm) g

/-- **The local tables** of the instance key. -/
theorem sr2lvkpfrq_loc :
    sr2lvkpfrqLoc L W (sr2lvkpfrqKey L W η N es) =
      sr2lvkpfLoc (sr2lvkpCellsOf L W η N es) (sr2lvkpKk L W η N es) (sr2lvkpAbu L W) := by
  have hR : sr2lvkpfRec (sr2lvkpfrqC L W) = sr2lvkpfRec (sr2lvkpCellsOf L W η N es) :=
    funext fun g => (sr2lvkpfrq_rec L W η N es g).symm
  have hK : sr2lvkpfrqKk L W (sr2lvkpfrqKey L W η N es) = sr2lvkpKk L W η N es :=
    funext fun g => sr2lvkpfrq_kk L W η N es g
  unfold sr2lvkpfrqLoc sr2lvkpfLoc
  rw [hR, hK]

/-! ## Φ entries -/

theorem sr2lvkpfrq_rphi01 (R : Sr2IncRec) (a b c : ℕ) : R.phi a b c = 0 ∨ R.phi a b c = 1 := by
  unfold Sr2IncRec.phi; split_ifs <;> simp

theorem sr2lvkpfrq_phi01 {us : List (ℕ × ℕ × ℕ)} {φs : ℕ → ℕ → ℕ → ℕ → ℤ}
    (h : ∀ j a b c, φs j a b c = 0 ∨ φs j a b c = 1) :
    ∀ x ∈ sr2itPhi us φs, x = 0 ∨ x = 1 := by
  intro x hx
  simp only [sr2itPhi, List.mem_map, List.mem_range] at hx
  obtain ⟨idx, -, rfl⟩ := hx
  exact sr2it_prod01 _ _ (fun j _ => h _ _ _ _)

theorem sr2lvkpfrq_tabs01 (loc : Sr2lakLoc) (g a b c : ℕ) :
    loc.tabs g a b c = 0 ∨ loc.tabs g a b c = 1 :=
  sr2itPowTab_bin _ _ (fun a b c => sr2lvkpfrq_rphi01 _ a b c) a b c

/-- **Φ of the frame** is the key's table. -/
theorem sr2lvkpfrq_frame_phi {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) :
    (sr2lvkpFrameOf L W η N es (numR := numR) π φ).Φ =
      sr2itPhi (sr2lnkfUs (sr2lvkpfrqEnt L W (sr2lvkpfrqKey L W η N es)))
        (sr2lvkpfrqLoc L W (sr2lvkpfrqKey L W η N es)).tabs := by
  rw [sr2lvkpfrq_ent, sr2lvkpfrq_loc]; rfl

/-- Entry `i` of the key's natural table, cast, is `Φ[i]`. -/
theorem sr2lvkpfrq_phi_get {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) {i : ℕ}
    (hi : i < (sr2lvkpFrameOf L W η N es (numR := numR) π φ).Φ.length) :
    (((sr2lvkpfrqPhi L W (sr2lvkpfrqKey L W η N es)).getD i 0 : ℕ) : ℤ) =
      (sr2lvkpFrameOf L W η N es (numR := numR) π φ).Φ[i] := by
  have hF := sr2lvkpfrq_frame_phi L W η N es (numR := numR) π φ
  have h01 := sr2lvkpfrq_phi01 (us := sr2lnkfUs (sr2lvkpfrqEnt L W (sr2lvkpfrqKey L W η N es)))
    (φs := (sr2lvkpfrqLoc L W (sr2lvkpfrqKey L W η N es)).tabs)
    (fun j a b c => sr2lvkpfrq_tabs01 _ j a b c)
  have hi' := hi
  rw [hF] at hi'
  unfold sr2lvkpfrqPhi
  rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map]
  simp only [hF]
  rcases h01 _ (List.getElem_mem hi') with h | h <;> rw [h] <;> rfl

theorem sr2lvkpfrq_phi_len {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) :
    (sr2lvkpfrqPhi L W (sr2lvkpfrqKey L W η N es)).length =
      (sr2lvkpFrameOf L W η N es (numR := numR) π φ).Φ.length := by
  rw [sr2lvkpfrq_frame_phi L W η N es (numR := numR) π φ]; simp [sr2lvkpfrqPhi]

/-- The radices of the instance key. -/
theorem sr2lvkpfrq_rad {g : ℕ} (hg : g < L.nb) (r : ℕ) :
    (sr2lvkpfrqRad L W r (sr2lvkpfrqKey L W η N es)).getD g 0 =
      ((match r with | 0 => sr2lnkfA | 1 => sr2lnkfB | _ => sr2lnkfC) (sr2lvkpEnt L W η N es)).getD
        g 1 := by
  unfold sr2lvkpfrqRad
  rw [List.getD_eq_getElem _ _ (by simpa using hg), List.getElem_map, List.getElem_range,
    sr2lvkpfrq_ent]

end Math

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
# Projected wFrame: the `Φ` and radix fills (`ModSr2LayVisKindProjRamFrPh`)

Prefix `sr2lvkpfrh`. Expressions for `sr2lakrfx_meets` (env `[n, OUT, PB, PAR, i]`, the fourth
argument is the projected parameter block, whose group cell `PAR + 39 + 16 g` holds `kk_g`):

* `sr2lvkpfrhKeyE R nb`: the copy key `sr2itEncD R kk nb` (Horner over the group cells);
* `sr2lvkpfrhEntE T O R nb`: entry `T[O[key] + i]` of a flat constant table with offsets `O`.

`sr2lvkpfrh_ent` gives the value and a constant time bound. With `T, O` the flat `Φ` (radix)
tables of `ModSr2LayVisKindProjRamFrQm`, entry `i` is `Φ[i]` (the radix of group `i`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- Digit `c` of the key: `kk_c = PAR[39 + 16 c]` (env `… ++ [j, acc] ++ [c]` at level 9). -/
def sr2lvkpfrhDigE : Sr2lnkrexE := ld (add (add (v 3) (c 39)) (mul (c 16) (v 9)))

/-- The copy key (levels `5 R`, `6 nb`). -/
def sr2lvkpfrhKeyE (R nb : ℕ) : Sr2lnkrexE :=
  lett (c R) <| lett (c nb) <| sr2lkrfdEncDE 7 5 6 sr2lvkpfrhDigE

/-- Entry `i` of the key's block of a flat table `T` with offsets `O`. -/
def sr2lvkpfrhEntE (T O : List ℕ) (R nb : ℕ) : Sr2lnkrexE :=
  lett (sr2lvkpfrhKeyE R nb) <| tab T (add (tab O (v 5)) (v 4))

/-- Time of the key. -/
def sr2lvkpfrhKeyT (nb : ℕ) : ℕ := 100 + sr2lkrfdEncDT nb 200

/-- Time of an entry. -/
def sr2lvkpfrhEntT (T O : List ℕ) (nb : ℕ) : ℕ :=
  sr2lvkpfrhKeyT nb + 15 * (T.length + 1) + 15 * (O.length + 1) + 100

/-- A list bound. -/
def sr2lvkpfrhLM (l : List ℕ) : ℕ := l.sum + l.length

theorem sr2lvkpfrh_le_LM {l : List ℕ} {y : ℕ} (hy : y ∈ l) : y ≤ sr2lvkpfrhLM l :=
  (List.le_sum_of_mem hy).trans (Nat.le_add_right _ _)

section G

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lvkpfrh_key {n OUT PAR i R nb : ℕ} {kk : ℕ → ℕ}
    (hkk : ∀ g < nb, ν (PAR + 39 + 16 * g) = (kk g : ℤ)) (hkR : ∀ g < nb, kk g < R)
    (hA : PAR + 39 + 16 * nb < PB) (hPS : PB ≤ S)
    (hW : ((R ^ nb + R + nb + PAR + 39 + 16 * nb + 2 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lvkpfrhKeyE R nb) [n, OUT, PB, PAR, i]
      (sr2itEncD R kk nb) (sr2lvkpfrhKeyT nb) := by
  have hWn : ∀ m : ℕ, m ≤ R ^ nb + R + nb + PAR + 39 + 16 * nb + 2 → (m : ℤ) ≤ W :=
    fun m hm => le_trans (by exact_mod_cast hm) hW
  have G5 : Sr2lnkrexG W S PB D ν (c R) [n, OUT, PB, PAR, i] R 10 :=
    Sr2lnkrexG.c (hWn _ (by omega))
  have G6 : Sr2lnkrexG W S PB D ν (c nb) ([n, OUT, PB, PAR, i] ++ [R]) nb 10 :=
    Sr2lnkrexG.c (hWn _ (by omega))
  have hE : Sr2lnkrexG W S PB D ν (sr2lkrfdEncDE 7 5 6 sr2lvkpfrhDigE)
      ([n, OUT, PB, PAR, i] ++ [R] ++ [nb]) (sr2itEncD R kk nb) (sr2lkrfdEncDT nb 200) := by
    have h := sr2lkrfd_encD (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := [n, OUT, PB, PAR, i] ++ [R] ++ [nb]) (lD := 5) (lK := 6) (dig := sr2lvkpfrhDigE)
      (Dv := R) (Kv := nb) (td := 200) (f := kk) (by simp) (by simp) rfl rfl hkR
      (hWn _ (by omega)) (hWn _ (by omega))
      (by have := hWn (nb + 1) (by omega); push_cast at this; exact this)
      (fun j a cc hc => by
        show Sr2lnkrexG W S PB D ν sr2lvkpfrhDigE
          ([n, OUT, PB, PAR, i] ++ [R] ++ [nb] ++ [j, a] ++ [cc]) (kk cc) 200
        have h16 : 16 * cc ≤ 16 * nb := by omega
        have hkc := hkR cc hc
        have hRp : R ≤ R ^ nb := Nat.le_self_pow (by omega) R
        refine (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.add
          (Sr2lnkrexG.vat (k := 3) (y := PAR) (by simp) rfl (hWn _ (by omega)))
          (Sr2lnkrexG.c (n := 39) (hWn _ (by omega))) (hWn _ (by omega)))
          (Sr2lnkrexG.mul (Sr2lnkrexG.c (n := 16) (hWn _ (by omega)))
            (Sr2lnkrexG.vat (k := 9) (y := cc) (by simp) rfl (hWn _ (by omega)))
            (hWn _ (by omega))) (hWn _ (by omega))) (by omega) (Or.inl (by omega))
          (hkk cc hc) (hWn _ (by omega))).mono (by omega))
    have hl : ([n, OUT, PB, PAR, i] ++ [R] ++ [nb]).length = 7 := rfl
    rw [hl] at h; exact h
  exact (Sr2lnkrexG.lett G5 (Sr2lnkrexG.lett G6 hE)).mono (by unfold sr2lvkpfrhKeyT; omega)

theorem sr2lvkpfrh_ent {n OUT PAR i R nb : ℕ} {kk : ℕ → ℕ} (T O : List ℕ)
    (hkk : ∀ g < nb, ν (PAR + 39 + 16 * g) = (kk g : ℤ)) (hkR : ∀ g < nb, kk g < R)
    (hA : PAR + 39 + 16 * nb < PB) (hPS : PB ≤ S) (hi : i ≤ sr2lvkpfrhLM T) (hOB : OUT ≤ PB)
    (hW : ((R ^ nb + R + nb + 39 + 16 * nb + 2 + sr2lvkpfrhLM T + sr2lvkpfrhLM O + PB : ℕ) : ℤ)
      ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lvkpfrhEntE T O R nb) [n, OUT, PB, PAR, i]
      (T.getD (O.getD (sr2itEncD R kk nb) 0 + i) 0) (sr2lvkpfrhEntT T O nb) := by
  have hWn : ∀ m : ℕ, m ≤ R ^ nb + R + nb + 39 + 16 * nb + 2 + sr2lvkpfrhLM T +
      sr2lvkpfrhLM O + PB → (m : ℤ) ≤ W := fun m hm => le_trans (by exact_mod_cast hm) hW
  have GK := sr2lvkpfrh_key (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (n := n) (OUT := OUT)
    (i := i) hkk hkR hA hPS
    (hWn _ (by omega))
  set key := sr2itEncD R kk nb with hkey
  have hgo : O.getD key 0 ≤ sr2lvkpfrhLM O := by
    by_cases h : key < O.length
    · rw [List.getD_eq_getElem _ _ h]; exact sr2lvkpfrh_le_LM (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  have hO : ∀ y ∈ O, (y : ℤ) ≤ W := fun y hy => hWn _ (by have := sr2lvkpfrh_le_LM hy; omega)
  have hT : ∀ y ∈ T, (y : ℤ) ≤ W := fun y hy => hWn _ (by have := sr2lvkpfrh_le_LM hy; omega)
  have hOl : (O.length : ℤ) ≤ W := hWn _ (by unfold sr2lvkpfrhLM; omega)
  have hTl : (T.length : ℤ) ≤ W := hWn _ (by unfold sr2lvkpfrhLM; omega)
  have Gb := Sr2lnkrexG.tab (l := T) (Sr2lnkrexG.add (Sr2lnkrexG.tab (l := O)
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := [n, OUT, PB, PAR, i] ++ [key]) (k := 5) (y := key) (by simp) rfl GK.le) hO hOl)
    (Sr2lnkrexG.vat (k := 4) (y := i) (by simp) rfl (hWn _ (by omega))) (hWn _ (by omega)))
    hT hTl
  exact (Sr2lnkrexG.lett GK Gb).mono (by unfold sr2lvkpfrhEntT; omega)

end G

/-! ## The flat tables at a key -/

theorem sr2lvkpfrh_flat (f : ℕ → List ℕ) (NK : ℕ) {key y : ℕ} (hk : key < NK)
    (hy : y < (f key).length) :
    ((List.range NK).flatMap f).getD ((sr2lkrfrOffs f (List.range NK)).getD key 0 + y) 0 =
      (f key).getD y 0 := by
  rw [sr2lkrfr_offs_get f _ (by simpa using hk)]
  have := sr2lkrfr_flat_get f (List.range NK) key (by simpa using hk) y (by simpa using hy)
  simpa using this

section Meets

open Light

theorem sr2lvkpfrh_post {lim : Limits} {P : Program} {p d : ℕ} {vals : List ℤ} {μ : ℕ → ℤ}
    {T T' : ℕ} {Q Q' : ℤ → (ℕ → ℤ) → Prop} (h : Meets lim P p d vals μ T Q) (hT : T ≤ T')
    (hQ : ∀ r out, Q r out → Q' r out) : Meets lim P p d vals μ T' Q' := by
  obtain ⟨body, hb, hE⟩ := h
  exact ⟨body, hb, hE.mono hT (fun σ h => hQ _ _ h)⟩

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The word bound of the `Φ` and radix fills. -/
noncomputable def sr2lvkpfrhWB : ℕ :=
  sr2lvkpfrqNK L W + sr2lvkpfrqR L W + L.nb + 16 * L.nb + 41 + sr2lvkpfrhLM (sr2lvkpfrqPT L W) +
    sr2lvkpfrhLM (sr2lvkpfrqOT L W) + sr2lvkpfrhLM (sr2lvkpfrqRT L W 0) +
    sr2lvkpfrhLM (sr2lvkpfrqRT L W 1) + sr2lvkpfrhLM (sr2lvkpfrqRT L W 2) +
    sr2lvkpfrhLM (sr2lvkpfrqRO L W 0) + sr2lvkpfrhLM (sr2lvkpfrqRO L W 1) +
    sr2lvkpfrhLM (sr2lvkpfrqRO L W 2)

/-- Time of the `Φ` fill. -/
noncomputable def sr2lvkpfrhPhiT (n : ℕ) : ℕ :=
  sr2lakrfxT n (sr2lvkpfrhEntT (sr2lvkpfrqPT L W) (sr2lvkpfrqOT L W) L.nb)

theorem sr2lvkpfrh_len_le {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) :
    (sr2lvkpFrameOf L W η N es (numR := numR) π φ).Φ.length ≤ sr2lvkpfrhLM (sr2lvkpfrqPT L W) := by
  rw [← sr2lvkpfrq_phi_len L W η N es π φ]
  have hk := sr2lvkpfrq_key_lt L W η N es
  unfold sr2lvkpfrhLM sr2lvkpfrqPT
  have : (sr2lvkpfrqPhi L W (sr2lvkpfrqKey L W η N es)).length ≤
      ((List.range (sr2lvkpfrqNK L W)).flatMap (sr2lvkpfrqPhi L W)).length := by
    rw [List.length_flatMap]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.mem_range.mpr hk, rfl⟩)
  omega

set_option maxHeartbeats 4000000 in
/-- **The `Φ` fill**: writes the frame's `Φ` at `OUT`. -/
theorem sr2lvkpfrh_phi_meets {lim : Limits} {P : Program} {p iE iDiv iPow iLog d Dd : ℕ}
    (hp : P[p]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog
      (sr2lvkpfrhEntE (sr2lvkpfrqPT L W) (sr2lvkpfrqOT L W) (sr2lvkpfrqR L W) L.nb)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    {μ : ℕ → ℤ} {OUT PB PAR nn : ℕ}
    (hn1 : (sr2lvkpFrameOf L W η N es (numR := numR) π φ).Φ.length ≤ nn) (hn2 : nn ≤ sr2lvkpfrhLM (sr2lvkpfrqPT L W))
    (hkk : ∀ g < L.nb, μ (PAR + 39 + 16 * g) = (sr2lvkpKk L W η N es g : ℤ))
    (hA : PAR + 39 + 16 * L.nb < PB)
    (hPO : PAR + 39 + 16 * L.nb < OUT ∨ OUT + nn ≤ PAR)
    (hOP : OUT + nn ≤ PB)
    (hD : 5 + sr2lnkrexDep (sr2lvkpfrhEntE (sr2lvkpfrqPT L W) (sr2lvkpfrqOT L W)
      (sr2lvkpfrqR L W) L.nb) ≤ Dd)
    (hsp : PB + Dd ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hW : ((sr2lvkpfrhWB L W + PB : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(nn : ℤ), (OUT : ℤ),
        (PB : ℤ), (PAR : ℤ)] μ
      (sr2lvkpfrhPhiT L W nn)
      (fun _ μ' => Seg μ' OUT (sr2lvkpFrameOf L W η N es (numR := numR) π φ).Φ ∧
        ∀ a < PB, (a < OUT ∨ OUT + nn ≤ a) →
          μ' a = μ a) := by
  have hlenT := sr2lvkpfrh_len_le L W η N es (numR := numR) π φ
  have hkR := sr2lvkpfrq_kk_lt L W η N es
  have hNK : sr2lvkpfrqR L W ^ L.nb = sr2lvkpfrqNK L W := rfl
  have hWn : ∀ m : ℕ, m ≤ sr2lvkpfrhWB L W + PB → (m : ℤ) ≤ lim.word :=
    fun m hm => le_trans (by exact_mod_cast hm) hW
  have hCw : (PAR : ℤ) ≤ lim.word := hWn _ (by omega)
  have M := sr2lakrfx_meets (lim := lim) (P := P) (d := d) (D := Dd) (μ := μ) (n := nn)
    (OUT := OUT) (PB := PB) (CTX := PAR) (tE := sr2lvkpfrhEntT (sr2lvkpfrqPT L W) (sr2lvkpfrqOT L W) L.nb)
    (f := fun i => (sr2lvkpfrqPT L W).getD ((sr2lvkpfrqOT L W).getD
      (sr2itEncD (sr2lvkpfrqR L W) (sr2lvkpKk L W η N es) L.nb) 0 + i) 0)
    hp hE hdiv hpow hlog hOP hD hsp hsw hCw hd
    (fun i hi ν hag => by
      have hkk' : ∀ g < L.nb, ν (PAR + 39 + 16 * g) = (sr2lvkpKk L W η N es g : ℤ) := fun g hg => by
        rw [hag _ (by omega) (by omega)]; exact hkk g hg
      exact sr2lvkpfrh_ent (sr2lvkpfrqPT L W) (sr2lvkpfrqOT L W) hkk' (fun g _ => hkR g) hA
        (by omega) (by omega) (by omega) (hWn _ (by unfold sr2lvkpfrhWB; rw [← hNK]; omega)))
  refine sr2lvkpfrh_post M le_rfl fun _ μ' ⟨h1, h2⟩ => ⟨fun i hi => ?_, h2⟩
  rw [h1 i (lt_of_lt_of_le hi hn1)]
  have hk := sr2lvkpfrq_key_lt L W η N es
  have hlen := sr2lvkpfrq_phi_len L W η N es (numR := numR) π φ
  exact (congrArg (fun x : ℕ => (x : ℤ))
    (sr2lvkpfrh_flat (sr2lvkpfrqPhi L W) _ hk (by rw [hlen]; exact hi))).trans
    (sr2lvkpfrq_phi_get L W η N es (numR := numR) π φ hi)

/-- Time of a radix fill. -/
noncomputable def sr2lvkpfrhRadT (r : ℕ) : ℕ :=
  sr2lakrfxT L.nb (sr2lvkpfrhEntT (sr2lvkpfrqRT L W r) (sr2lvkpfrqRO L W r) L.nb)

set_option maxHeartbeats 4000000 in
/-- **A radix fill** (`r = 0, 1, 2`: `A, B, C`): writes the `nb` radices at `OUT`. -/
theorem sr2lvkpfrh_rad_meets (r : ℕ) {lim : Limits} {P : Program} {p iE iDiv iPow iLog d Dd : ℕ}
    (hp : P[p]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog
      (sr2lvkpfrhEntE (sr2lvkpfrqRT L W r) (sr2lvkpfrqRO L W r) (sr2lvkpfrqR L W) L.nb)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {OUT PB PAR : ℕ}
    (hkk : ∀ g < L.nb, μ (PAR + 39 + 16 * g) = (sr2lvkpKk L W η N es g : ℤ))
    (hA : PAR + 39 + 16 * L.nb < PB)
    (hPO : PAR + 39 + 16 * L.nb < OUT ∨ OUT + L.nb ≤ PAR) (hOP : OUT + L.nb ≤ PB)
    (hD : 5 + sr2lnkrexDep (sr2lvkpfrhEntE (sr2lvkpfrqRT L W r) (sr2lvkpfrqRO L W r)
      (sr2lvkpfrqR L W) L.nb) ≤ Dd)
    (hsp : PB + Dd ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hr : r < 3) (hW : ((sr2lvkpfrhWB L W + PB : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(L.nb : ℤ), (OUT : ℤ), (PB : ℤ), (PAR : ℤ)] μ (sr2lvkpfrhRadT L W r)
      (fun _ μ' => (∀ g < L.nb, μ' (OUT + g) =
          (((match r with | 0 => sr2lnkfA | 1 => sr2lnkfB | _ => sr2lnkfC)
            (sr2lvkpEnt L W η N es)).getD g 1 : ℤ)) ∧
        ∀ a < PB, (a < OUT ∨ OUT + L.nb ≤ a) → μ' a = μ a) := by
  have hWn : ∀ m : ℕ, m ≤ sr2lvkpfrhWB L W + PB → (m : ℤ) ≤ lim.word :=
    fun m hm => le_trans (by exact_mod_cast hm) hW
  have hkR := sr2lvkpfrq_kk_lt L W η N es
  have hNK : sr2lvkpfrqR L W ^ L.nb = sr2lvkpfrqNK L W := rfl
  have hRT : sr2lvkpfrhLM (sr2lvkpfrqRT L W r) + sr2lvkpfrhLM (sr2lvkpfrqRO L W r) ≤
      sr2lvkpfrhLM (sr2lvkpfrqRT L W 0) + sr2lvkpfrhLM (sr2lvkpfrqRT L W 1) +
      sr2lvkpfrhLM (sr2lvkpfrqRT L W 2) + sr2lvkpfrhLM (sr2lvkpfrqRO L W 0) +
      sr2lvkpfrhLM (sr2lvkpfrqRO L W 1) + sr2lvkpfrhLM (sr2lvkpfrqRO L W 2) := by
    interval_cases r <;> omega
  have hk := sr2lvkpfrq_key_lt L W η N es
  have hlenR : (sr2lvkpfrqRad L W r (sr2lvkpfrqKey L W η N es)).length = L.nb := by
    simp [sr2lvkpfrqRad]
  have hnbT : L.nb ≤ sr2lvkpfrhLM (sr2lvkpfrqRT L W r) := by
    unfold sr2lvkpfrhLM sr2lvkpfrqRT
    have : (sr2lvkpfrqRad L W r (sr2lvkpfrqKey L W η N es)).length ≤
        ((List.range (sr2lvkpfrqNK L W)).flatMap (sr2lvkpfrqRad L W r)).length := by
      rw [List.length_flatMap]
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.mem_range.mpr hk, rfl⟩)
    omega
  have M := sr2lakrfx_meets (lim := lim) (P := P) (d := d) (D := Dd) (μ := μ) (n := L.nb)
    (OUT := OUT) (PB := PB) (CTX := PAR)
    (tE := sr2lvkpfrhEntT (sr2lvkpfrqRT L W r) (sr2lvkpfrqRO L W r) L.nb)
    (f := fun i => (sr2lvkpfrqRT L W r).getD ((sr2lvkpfrqRO L W r).getD
      (sr2itEncD (sr2lvkpfrqR L W) (sr2lvkpKk L W η N es) L.nb) 0 + i) 0)
    hp hE hdiv hpow hlog hOP hD hsp hsw (hWn _ (by omega)) hd
    (fun i hi ν hag => by
      have hkk' : ∀ g < L.nb, ν (PAR + 39 + 16 * g) = (sr2lvkpKk L W η N es g : ℤ) := fun g hg => by
        rw [hag _ (by omega) (by omega)]; exact hkk g hg
      exact sr2lvkpfrh_ent (sr2lvkpfrqRT L W r) (sr2lvkpfrqRO L W r) hkk' (fun g _ => hkR g) hA
        (by omega) (by omega) (by omega) (hWn _ (by unfold sr2lvkpfrhWB; rw [← hNK]; omega)))
  refine sr2lvkpfrh_post M le_rfl fun _ μ' ⟨h1, h2⟩ => ⟨fun g hg => ?_, h2⟩
  rw [h1 g hg]
  have e1 := sr2lvkpfrh_flat (sr2lvkpfrqRad L W r) _ hk (y := g) (by rw [hlenR]; exact hg)
  have e2 := sr2lvkpfrq_rad L W η N es hg r
  exact congrArg (fun x : ℕ => (x : ℤ)) (e1.trans e2)

end Meets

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
# Projected wFrame, procedure B: the context record, the radices and `Φ` (`ModSr2LayVisKindProjRamFrBp`)

Prefix `sr2lvkpfrbp`. Args `0 PAR, 1 POOL, 2 nP, 3 numJ, 4 numR, 5 CTX, 6 SCRF, 7 RADA, 8 PHI,
9 PBx`. Stores the context record `CTX[2..8] = [PAR, ROW, POOL, nP, BIN, numJ, numR]` (`ROW, BIN`
read from the header of the dense scratch frame at `SCRF`), then fills the radix tables
`RADA[g] = A_g`, `RADA[nb + g] = B_g`, `RADA[2 nb + g] = C_g` and `Φ` at `PHI`
(`LP = sr2lvkpfrhLM (sr2lvkpfrqPT L W)` entries; the first `|Φ|` are `Φ`), expression scratch
from `PBx`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The body. -/
def sr2lvkpfrbpBody (nb LP iR0 iR1 iR2 iPh : ℕ) : Stmt :=
  .store (v 5 +' k 2) (v 0) ;;
  .store (v 5 +' k 3) (M (v 6 +' k 6)) ;;
  .store (v 5 +' k 4) (v 1) ;;
  .store (v 5 +' k 5) (v 2) ;;
  .store (v 5 +' k 6) (M (v 6 +' k 5)) ;;
  .store (v 5 +' k 7) (v 3) ;;
  .store (v 5 +' k 8) (v 4) ;;
  .call iR0 [k nb, v 7, v 9, v 0] 10 ;;
  .call iR1 [k nb, v 7 +' k nb, v 9, v 0] 10 ;;
  .call iR2 [k nb, v 7 +' k (2 * nb), v 9, v 0] 10 ;;
  .call iPh [k LP, v 8, v 9, v 0] 10 ;;
  .set 0 (k 0)

theorem sr2lvkpfrbp_ld {μ : ℕ → ℤ} {a : ℤ} {b : ℕ} (h : a = (b : ℤ)) {z : ℤ} (hz : μ b = z) :
    μ a.toNat = z := by
  subst h; simpa using hz

section Meets

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The phi-table length. -/
noncomputable def sr2lvkpfrbpLP : ℕ := sr2lvkpfrhLM (sr2lvkpfrqPT L W)

/-- Time of procedure B. -/
noncomputable def sr2lvkpfrbpT : ℕ :=
  sr2lvkpfrhRadT L W 0 + sr2lvkpfrhRadT L W 1 + sr2lvkpfrhRadT L W 2 +
    sr2lvkpfrhPhiT L W (sr2lvkpfrbpLP L W) + 400

/-- The expression of radix table `r` and of `Φ`. -/
noncomputable def sr2lvkpfrbpER (r : ℕ) : Sr2lnkrexE :=
  sr2lvkpfrhEntE (sr2lvkpfrqRT L W r) (sr2lvkpfrqRO L W r) (sr2lvkpfrqR L W) L.nb
noncomputable def sr2lvkpfrbpEP : Sr2lnkrexE :=
  sr2lvkpfrhEntE (sr2lvkpfrqPT L W) (sr2lvkpfrqOT L W) (sr2lvkpfrqR L W) L.nb

/-- The expression depth bound. -/
noncomputable def sr2lvkpfrbpDd : ℕ :=
  5 + (sr2lnkrexDep (sr2lvkpfrbpER L W 0) + sr2lnkrexDep (sr2lvkpfrbpER L W 1) +
    sr2lnkrexDep (sr2lvkpfrbpER L W 2) + sr2lnkrexDep (sr2lvkpfrbpEP L W))

set_option maxHeartbeats 16000000 in
/-- **Procedure B meets** its contract. -/
theorem sr2lvkpfrbp_meets {lim : Limits} {P : Program} {p iR0 iR1 iR2 iPh iE0 iE1 iE2 iEP iDiv
      iPow iLog d : ℕ}
    (hp : P[p]? = some (sr2lvkpfrbpBody L.nb (sr2lvkpfrbpLP L W) iR0 iR1 iR2 iPh))
    (hR0 : P[iR0]? = some (sr2lakrfxBody iE0)) (hR1 : P[iR1]? = some (sr2lakrfxBody iE1))
    (hR2 : P[iR2]? = some (sr2lakrfxBody iE2)) (hPh : P[iPh]? = some (sr2lakrfxBody iEP))
    (hE0 : P[iE0]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lvkpfrbpER L W 0)))
    (hE1 : P[iE1]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lvkpfrbpER L W 1)))
    (hE2 : P[iE2]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lvkpfrbpER L W 2)))
    (hEP : P[iEP]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lvkpfrbpEP L W)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (hd : d + 2 < lim.depth)
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    {μ : ℕ → ℤ} {PAR POOL CTX SCRF RADA PHI PBx BIN ROW : ℕ}
    (hkk : ∀ g < L.nb, μ (PAR + 39 + 16 * g) = (sr2lvkpKk L W η N es g : ℤ))
    (hB : μ (SCRF + 5) = (BIN : ℤ)) (hR : μ (SCRF + 6) = (ROW : ℤ))
    (hPC : PAR + 40 + 16 * L.nb ≤ CTX) (hCR : CTX + 9 ≤ RADA) (hRP : RADA + 3 * L.nb ≤ PHI)
    (hPS : PHI + sr2lvkpfrbpLP L W ≤ SCRF) (hSB : SCRF + 7 ≤ PBx)
    (hsp : PBx + sr2lvkpfrbpDd L W ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hBIN : BIN ≤ PBx) (hROW : ROW ≤ PBx) (hPOOL : POOL ≤ PBx)
    (hW : ((sr2lvkpfrhWB L W + PBx + numR + numJ + nP : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(PAR : ℤ), (POOL : ℤ), (nP : ℤ), (numJ : ℤ), (numR : ℤ), (CTX : ℤ),
        (SCRF : ℤ), (RADA : ℤ), (PHI : ℤ), (PBx : ℤ)] μ (sr2lvkpfrbpT L W)
      (fun res μ' => res = 0 ∧
        μ' (CTX + 2) = (PAR : ℤ) ∧ μ' (CTX + 3) = (ROW : ℤ) ∧ μ' (CTX + 4) = (POOL : ℤ) ∧
        μ' (CTX + 5) = (nP : ℤ) ∧ μ' (CTX + 6) = (BIN : ℤ) ∧ μ' (CTX + 7) = (numJ : ℤ) ∧
        μ' (CTX + 8) = (numR : ℤ) ∧
        (∀ g < L.nb, μ' (RADA + g) = (((sr2lnkfA (sr2lvkpEnt L W η N es)).getD g 1 : ℕ) : ℤ) ∧
          μ' (RADA + L.nb + g) = (((sr2lnkfB (sr2lvkpEnt L W η N es)).getD g 1 : ℕ) : ℤ) ∧
          μ' (RADA + 2 * L.nb + g) = (((sr2lnkfC (sr2lvkpEnt L W η N es)).getD g 1 : ℕ) : ℤ)) ∧
        Seg μ' PHI (sr2lvkpFrameOf L W η N es (numR := numR) π φ).Φ ∧
        ∀ a < PBx, (a < CTX + 2 ∨ SCRF ≤ a) → μ' a = μ a) := by
  have hlenT := sr2lvkpfrh_len_le L W η N es (numR := numR) π φ
  have hWn : ∀ m : ℕ, m ≤ sr2lvkpfrhWB L W + PBx + numR + numJ + nP →
      (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) hW
  have hDd : 5 + sr2lnkrexDep (sr2lvkpfrbpER L W 0) ≤ sr2lvkpfrbpDd L W ∧
      5 + sr2lnkrexDep (sr2lvkpfrbpER L W 1) ≤ sr2lvkpfrbpDd L W ∧
      5 + sr2lnkrexDep (sr2lvkpfrbpER L W 2) ≤ sr2lvkpfrbpDd L W ∧
      5 + sr2lnkrexDep (sr2lvkpfrbpEP L W) ≤ sr2lvkpfrbpDd L W := by
    unfold sr2lvkpfrbpDd; omega
  have hW' : ((sr2lvkpfrhWB L W + PBx : ℕ) : ℤ) ≤ lim.word := hWn _ (by omega)
  -- integer forms of the addresses and values
  have hS : ∀ m : ℕ, m < PBx → (m : ℤ) < lim.space := fun m hm => by
    exact_mod_cast (show m < lim.space by omega)
  have hPw : (PAR : ℤ) ≤ lim.word := hWn _ (by omega)
  have hQw : (POOL : ℤ) ≤ lim.word := hWn _ (by omega)
  have hnPw : (nP : ℤ) ≤ lim.word := hWn _ (by omega)
  have hnJw : (numJ : ℤ) ≤ lim.word := hWn _ (by omega)
  have hnRw : (numR : ℤ) ≤ lim.word := hWn _ (by omega)
  have hBw : (BIN : ℤ) ≤ lim.word := hWn _ (by omega)
  have hRw : (ROW : ℤ) ≤ lim.word := hWn _ (by omega)
  have hnbw : (L.nb : ℤ) ≤ lim.word := hWn _ (by unfold sr2lvkpfrhWB; omega)
  have hLPw : ((sr2lvkpfrbpLP L W : ℕ) : ℤ) ≤ lim.word := hWn _ (by
    unfold sr2lvkpfrhWB sr2lvkpfrbpLP; omega)
  have hPBxw : (PBx : ℤ) ≤ lim.word := hWn _ (by omega)
  have hCTXs := hS (CTX + 8) (by omega)
  have hSCs := hS (SCRF + 6) (by omega)
  have hRAs := hS (RADA + 2 * L.nb) (by omega)
  have hPHs := hS PHI (by omega)
  have e2 : ((CTX + 2 : ℕ) : ℤ) = (CTX : ℤ) + 2 := by push_cast; ring
  have e3 : ((CTX + 3 : ℕ) : ℤ) = (CTX : ℤ) + 3 := by push_cast; ring
  have e4 : ((CTX + 4 : ℕ) : ℤ) = (CTX : ℤ) + 4 := by push_cast; ring
  have e5 : ((CTX + 5 : ℕ) : ℤ) = (CTX : ℤ) + 5 := by push_cast; ring
  have e6 : ((CTX + 6 : ℕ) : ℤ) = (CTX : ℤ) + 6 := by push_cast; ring
  have e7 : ((CTX + 7 : ℕ) : ℤ) = (CTX : ℤ) + 7 := by push_cast; ring
  have e8 : ((CTX + 8 : ℕ) : ℤ) = (CTX : ℤ) + 8 := by push_cast; ring
  -- the reads of the scratch header
  have r6 : Function.update μ (CTX + 2) (PAR : ℤ) (SCRF + 6) = (ROW : ℤ) := by
    rw [Function.update_of_ne (by omega)]; exact hR
  have r6' := sr2lvkpfrbp_ld (μ := Function.update μ (CTX + 2) (PAR : ℤ))
    (a := (SCRF : ℤ) + 6) (b := SCRF + 6) (by push_cast; ring) r6
  have r5 : Function.update (Function.update (Function.update (Function.update μ (CTX + 2)
      (PAR : ℤ)) (CTX + 3) (ROW : ℤ)) (CTX + 4) (POOL : ℤ)) (CTX + 5) (nP : ℤ) (SCRF + 5) =
      (BIN : ℤ) := by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hB
  have r5' := sr2lvkpfrbp_ld (μ := Function.update (Function.update (Function.update
    (Function.update μ (CTX + 2) (PAR : ℤ)) (CTX + 3) (ROW : ℤ)) (CTX + 4) (POOL : ℤ)) (CTX + 5)
    (nP : ℤ)) (a := (SCRF : ℤ) + 5) (b := SCRF + 5) (by push_cast; ring) r5
  refine Meets.of_body hp ?_
  unfold sr2lvkpfrbpBody sr2lvkpfrbpT
  light_store (CTX + 2) (PAR : ℤ) using e2
  light_store (CTX + 3) (ROW : ℤ) using e3, r6', r6
  light_store (CTX + 4) (POOL : ℤ) using e4
  light_store (CTX + 5) (nP : ℤ) using e5
  light_store (CTX + 6) (BIN : ℤ) using e6, r5', r5
  light_store (CTX + 7) (numJ : ℤ) using e7
  light_store (CTX + 8) (numR : ℤ) using e8
  set μ7 := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update μ (CTX + 2) (PAR : ℤ)) (CTX + 3) (ROW : ℤ)) (CTX + 4)
    (POOL : ℤ)) (CTX + 5) (nP : ℤ)) (CTX + 6) (BIN : ℤ)) (CTX + 7) (numJ : ℤ)) (CTX + 8)
    (numR : ℤ) with hμ7
  have h7 : ∀ a, (a < CTX + 2 ∨ CTX + 9 ≤ a) → μ7 a = μ a := fun a ha => by
    simp only [hμ7, Function.update_apply]
    split_ifs <;> omega
  have hkk7 : ∀ g < L.nb, μ7 (PAR + 39 + 16 * g) = (sr2lvkpKk L W η N es g : ℤ) := fun g hg => by
    rw [h7 _ (Or.inl (by omega))]; exact hkk g hg
  have eR1 : ((RADA + L.nb : ℕ) : ℤ) = (RADA : ℤ) + (L.nb : ℤ) := by push_cast; ring
  have eR2 : ((RADA + 2 * L.nb : ℕ) : ℤ) = (RADA : ℤ) + ((2 * L.nb : ℕ) : ℤ) := by push_cast; ring
  -- radix A
  have F0 := sr2lvkpfrh_rad_meets L W η N es 0 (P := P) (d := d + 1) (Dd := sr2lvkpfrbpDd L W)
    hR0 hE0 hdiv hpow hlog (μ := μ7) (OUT := RADA) (PB := PBx) (PAR := PAR) hkk7 (by omega)
    (Or.inl (by omega)) (by omega) hDd.1 hsp hsw (by omega) (by norm_num) hW'
  light_call F0 with r8 μ8 ⟨hA8, hk8⟩
  have hkk8 : ∀ g < L.nb, μ8 (PAR + 39 + 16 * g) = (sr2lvkpKk L W η N es g : ℤ) := fun g hg => by
    rw [hk8 _ (by omega) (Or.inl (by omega))]; exact hkk7 g hg
  -- radix B
  have F1 := sr2lvkpfrh_rad_meets L W η N es 1 (P := P) (d := d + 1) (Dd := sr2lvkpfrbpDd L W)
    hR1 hE1 hdiv hpow hlog (μ := μ8) (OUT := RADA + L.nb) (PB := PBx) (PAR := PAR) hkk8
    (by omega) (Or.inl (by omega)) (by omega) hDd.2.1 hsp hsw (by omega) (by norm_num) hW'
  light_call F1 using eR1 with r9 μ9 ⟨hA9, hk9⟩
  have hkk9 : ∀ g < L.nb, μ9 (PAR + 39 + 16 * g) = (sr2lvkpKk L W η N es g : ℤ) := fun g hg => by
    rw [hk9 _ (by omega) (Or.inl (by omega))]; exact hkk8 g hg
  -- radix C
  have F2 := sr2lvkpfrh_rad_meets L W η N es 2 (P := P) (d := d + 1) (Dd := sr2lvkpfrbpDd L W)
    hR2 hE2 hdiv hpow hlog (μ := μ9) (OUT := RADA + 2 * L.nb) (PB := PBx) (PAR := PAR) hkk9
    (by omega) (Or.inl (by omega)) (by omega) hDd.2.2.1 hsp hsw (by omega) (by norm_num) hW'
  light_call F2 using eR2 with r10 μ10 ⟨hA10, hk10⟩
  have hkk10 : ∀ g < L.nb, μ10 (PAR + 39 + 16 * g) = (sr2lvkpKk L W η N es g : ℤ) :=
    fun g hg => by rw [hk10 _ (by omega) (Or.inl (by omega))]; exact hkk9 g hg
  -- Φ
  have FP := sr2lvkpfrh_phi_meets L W η N es (P := P) (d := d + 1) (Dd := sr2lvkpfrbpDd L W)
    hPh hEP hdiv hpow hlog π φ (μ := μ10) (OUT := PHI) (PB := PBx) (PAR := PAR)
    (nn := sr2lvkpfrbpLP L W) hlenT le_rfl hkk10 (by omega) (Or.inl (by omega)) (by omega)
    hDd.2.2.2 hsp hsw (by omega) hW'
  light_call FP with r11 μ11 ⟨hΦ, hk11⟩
  light_set (0 : ℤ)
  have hK : ∀ a < PBx, (a < RADA ∨ SCRF ≤ a) → μ11 a = μ7 a := fun a ha ho => by
    have c1 : a < PHI ∨ PHI + sr2lvkpfrbpLP L W ≤ a := by rcases ho with h | h <;> omega
    have c2 : a < RADA + 2 * L.nb ∨ RADA + 2 * L.nb + L.nb ≤ a := by
      rcases ho with h | h <;> omega
    have c3 : a < RADA + L.nb ∨ RADA + L.nb + L.nb ≤ a := by rcases ho with h | h <;> omega
    have c4 : a < RADA ∨ RADA + L.nb ≤ a := by rcases ho with h | h <;> omega
    rw [hk11 a ha c1, hk10 a ha c2, hk9 a ha c3, hk8 a ha c4]
  have hKC : ∀ k, 2 ≤ k → k < 9 → μ11 (CTX + k) = μ7 (CTX + k) := fun k h1 h2 =>
    hK _ (by omega) (Or.inl (by omega))
  have hK9 : ∀ a < PBx, a < RADA + 2 * L.nb → μ11 a = μ9 a := fun a ha ho => by
    rw [hk11 a ha (by omega), hk10 a ha (by omega)]
  have hK10 : ∀ a < PBx, a < RADA + 3 * L.nb → μ11 a = μ10 a := fun a ha ho => by
    rw [hk11 a ha (by omega)]
  have hK8 : ∀ a < PBx, a < RADA + L.nb → μ11 a = μ8 a := fun a ha ho => by
    rw [hk11 a ha (by omega), hk10 a ha (by omega), hk9 a ha (by omega)]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun g hg => ⟨?_, ?_, ?_⟩, hΦ, fun a ha hout => ?_⟩
  · simp [frame, setLocal]
  · rw [hKC 2 (by norm_num) (by norm_num)]; simp [hμ7]
  · rw [hKC 3 (by norm_num) (by norm_num)]; simp [hμ7]
  · rw [hKC 4 (by norm_num) (by norm_num)]; simp [hμ7]
  · rw [hKC 5 (by norm_num) (by norm_num)]; simp [hμ7]
  · rw [hKC 6 (by norm_num) (by norm_num)]; simp [hμ7]
  · rw [hKC 7 (by norm_num) (by norm_num)]; simp [hμ7]
  · rw [hKC 8 (by norm_num) (by norm_num)]; simp [hμ7]
  · rw [hK8 _ (by omega) (by omega)]; exact hA8 g hg
  · rw [hK9 _ (by omega) (by omega)]; exact hA9 g hg
  · rw [hK10 _ (by omega) (by omega)]; exact hA10 g hg
  · rcases hout with h | h
    · rw [hK a ha (Or.inl (by omega))]; exact h7 a (Or.inl h)
    · rw [hK a ha (Or.inr h)]; exact h7 a (Or.inr (by omega))

end Meets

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
# Projected wFrame: the writer header numbers (`ModSr2LayVisKindProjRamFrHd`)

Prefix `sr2lvkpfrhd`. Pure math. The header of `sr2lkrfw_meets` holds `nBin = nOut (∏A)^t`,
`nRow = nRP (∏C)^t`, `nMid = nMP (∏B)^t`, `nCls`, `nOut`, `|Φ|` of the projected frame
`F = sr2lvkpFrameOf …`. Every group radix is a power of two (`A = 2^{LA·kk}`, `B = 2^{LABU·kk}`,
`C = 2^{LB·kk}` for projected groups, `1` for dense ones; `sr2lvkpl_us_get`), so

    (∏ A)^t = 2^(t · ET 0 [key]),  (∏ B)^t = 2^(t · ET 1 [key]),  (∏ C)^t = 2^(t · ET 2 [key])

with constant exponent tables `sr2lvkpfrhdET r` by the copy key `key = sr2lvkpfrqKey`
(ModSr2LayVisKindProjRamFrQm), and `|Φ| = LT[key]`.

* `sr2lvkpfrhd_nOut`, `sr2lvkpfrhd_nBin`, `sr2lvkpfrhd_nRow`, `sr2lvkpfrhd_nMid`,
  `sr2lvkpfrhd_nCls`, `sr2lvkpfrhd_t`, `sr2lvkpfrhd_phiLen`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Defs

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)

/-- Per-copy exponent of radix `r` (`0 = A: LA`, `1 = B: LABU`, `2 = C: LB`). -/
noncomputable def sr2lvkpfrhdX (r g : ℕ) : ℕ :=
  match r with
  | 0 => (sr2lvkpLAB L W g).1
  | 1 => (sr2lvkpLAB L W g).2.2
  | _ => (sr2lvkpLAB L W g).2.1

/-- The exponent of `∏` radix `r` at a copy key. -/
noncomputable def sr2lvkpfrhdE (r key : ℕ) : ℕ :=
  ∑ g ∈ range L.nb, if sr2lvkpIsP L W g then sr2lvkpfrhdX L W r g * sr2lvkpfrqKk L W key g else 0

/-- The exponent table of radix `r`, indexed by the copy key. -/
noncomputable def sr2lvkpfrhdET (r : ℕ) : List ℕ :=
  (List.range (sr2lvkpfrqNK L W)).map (sr2lvkpfrhdE L W r)

end Defs

/-! ## 1. Generic facts -/

theorem sr2lvkpfrhd_prod_range : ∀ l : List ℕ, l.prod = ∏ i ∈ range l.length, l.getD i 1
  | [] => by simp
  | a :: l => by
    rw [List.prod_cons, sr2lvkpfrhd_prod_range l, List.length_cons, prod_range_succ',
      mul_comm]
    simp

theorem sr2lvkpfrhd_pow {l : List ℕ} {e : ℕ → ℕ} (t : ℕ)
    (h : ∀ g < l.length, l.getD g 1 = 2 ^ e g) :
    l.prod ^ t = 2 ^ (t * ∑ g ∈ range l.length, e g) := by
  rw [sr2lvkpfrhd_prod_range, prod_congr rfl (fun g hg => h g (mem_range.1 hg)),
    prod_pow_eq_pow_sum, ← pow_mul, mul_comm]

theorem sr2lvkpfrhd_getD {f : ℕ → ℕ} {n g : ℕ} (hg : g < n) :
    ((List.range n).map f).getD g 0 = f g := by
  rw [List.getD_eq_getElem _ _ (by simpa using hg)]; simp

/-! ## 2. The radices at the instance -/

section Inst

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The per-group exponent at the instance. -/
noncomputable def sr2lvkpfrhdEg (r g : ℕ) : ℕ :=
  if sr2lvkpIsP L W g then sr2lvkpfrhdX L W r g * sr2lvkpKk L W η N es g else 0

theorem sr2lvkpfrhd_rad {g : ℕ} (hg : g < L.nb) :
    (sr2lnkfA (sr2lvkpEnt L W η N es)).getD g 1 = 2 ^ sr2lvkpfrhdEg L W η N es 0 g ∧
    (sr2lnkfB (sr2lvkpEnt L W η N es)).getD g 1 = 2 ^ sr2lvkpfrhdEg L W η N es 1 g ∧
    (sr2lnkfC (sr2lvkpEnt L W η N es)).getD g 1 = 2 ^ sr2lvkpfrhdEg L W η N es 2 g := by
  obtain ⟨eA, eB, eC⟩ := sr2lvkpl_us_get L W η N es hg
  rw [eA, eB, eC]
  unfold sr2lvkpfrhdEg
  cases hP : sr2lvkpIsP L W g
  · obtain ⟨dA, dB, dC⟩ := sr2lvkpl_dense_dims L W hP (sr2lvkpMB L W)
    simp [dA, dB, dC]
  · obtain ⟨dA, dB, dC⟩ := sr2lvkpl_dims_P L W (sr2lvkpMB L W) hg hP
    simp only [dA, dB, dC, ← pow_mul, ite_true, sr2lvkpfrhdX, sr2lvkpLAB]
    exact ⟨trivial, trivial, trivial⟩

theorem sr2lvkpfrhd_lenA : (sr2lnkfA (sr2lvkpEnt L W η N es)).length = L.nb := by
  rw [sr2lnkf_lenA, sr2lvkpl_us_len]

theorem sr2lvkpfrhd_lenB : (sr2lnkfB (sr2lvkpEnt L W η N es)).length = L.nb := by
  rw [sr2lnkf_lenB, sr2lvkpl_us_len]

theorem sr2lvkpfrhd_lenC : (sr2lnkfC (sr2lvkpEnt L W η N es)).length = L.nb := by
  rw [sr2lnkf_lenC, sr2lvkpl_us_len]

/-- The exponent table at the instance key. -/
theorem sr2lvkpfrhd_ET (r : ℕ) :
    (sr2lvkpfrhdET L W r).getD (sr2lvkpfrqKey L W η N es) 0 =
      ∑ g ∈ range L.nb, sr2lvkpfrhdEg L W η N es r g := by
  unfold sr2lvkpfrhdET
  rw [sr2lvkpfrhd_getD (sr2lvkpfrq_key_lt L W η N es)]
  unfold sr2lvkpfrhdE sr2lvkpfrhdEg
  refine sum_congr rfl fun g _ => ?_
  rw [sr2lvkpfrq_kk]

theorem sr2lvkpfrhd_powA :
    (sr2lnkfA (sr2lvkpEnt L W η N es)).prod ^ sr2lvkpT L W η N es =
      2 ^ (sr2lvkpT L W η N es * (sr2lvkpfrhdET L W 0).getD (sr2lvkpfrqKey L W η N es) 0) := by
  rw [sr2lvkpfrhd_ET, ← sr2lvkpfrhd_lenA L W η N es]
  exact sr2lvkpfrhd_pow _ fun g hg =>
    (sr2lvkpfrhd_rad L W η N es (by rw [sr2lvkpfrhd_lenA] at hg; exact hg)).1

theorem sr2lvkpfrhd_powB :
    (sr2lnkfB (sr2lvkpEnt L W η N es)).prod ^ sr2lvkpT L W η N es =
      2 ^ (sr2lvkpT L W η N es * (sr2lvkpfrhdET L W 1).getD (sr2lvkpfrqKey L W η N es) 0) := by
  rw [sr2lvkpfrhd_ET, ← sr2lvkpfrhd_lenB L W η N es]
  exact sr2lvkpfrhd_pow _ fun g hg =>
    (sr2lvkpfrhd_rad L W η N es (by rw [sr2lvkpfrhd_lenB] at hg; exact hg)).2.1

theorem sr2lvkpfrhd_powC :
    (sr2lnkfC (sr2lvkpEnt L W η N es)).prod ^ sr2lvkpT L W η N es =
      2 ^ (sr2lvkpT L W η N es * (sr2lvkpfrhdET L W 2).getD (sr2lvkpfrqKey L W η N es) 0) := by
  rw [sr2lvkpfrhd_ET, ← sr2lvkpfrhd_lenC L W η N es]
  exact sr2lvkpfrhd_pow _ fun g hg =>
    (sr2lvkpfrhd_rad L W η N es (by rw [sr2lvkpfrhd_lenC] at hg; exact hg)).2.2

/-! ## 3. The header numbers of the frame -/

variable {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
  (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)

/-- **`nOut`** (any tag words: the bit widths do not depend on them). -/
theorem sr2lvkpfrhd_nOut (word : ℕ → ℕ) :
    (sr2lvkpFrameOf L W η N es (numR := numR) π φ).nOut =
      2 ^ (sr2lvkpDat L W η N es word).par.NF *
        (nP / 2 ^ ((sr2lvkpDat L W η N es word).par.nK + (sr2lvkpDat L W η N es word).par.FF +
          (sr2lvkpDat L W η N es word).par.FO) + 1) *
        (numR / 2 ^ ((sr2lvkpDat L W η N es word).par.MF + (sr2lvkpDat L W η N es word).par.MO) +
          1) := rfl

/-- **`nBin`**. -/
theorem sr2lvkpfrhd_nBin :
    (sr2lvkpFrameOf L W η N es (numR := numR) π φ).nBin =
      (sr2lvkpFrameOf L W η N es (numR := numR) π φ).nOut *
        2 ^ (sr2lvkpT L W η N es * (sr2lvkpfrhdET L W 0).getD (sr2lvkpfrqKey L W η N es) 0) := by
  rw [← sr2lvkpfrhd_powA]; rfl

/-- **`nRow`**. -/
theorem sr2lvkpfrhd_nRow :
    (sr2lvkpFrameOf L W η N es (numR := numR) π φ).nRow =
      2 ^ ((sr2lvkpGd L W N es).NO +
        sr2lvkpT L W η N es * (sr2lvkpfrhdET L W 2).getD (sr2lvkpfrqKey L W η N es) 0) := by
  rw [pow_add, ← sr2lvkpfrhd_powC]; rfl

/-- **`nMid`**. -/
theorem sr2lvkpfrhd_nMid :
    (sr2lvkpFrameOf L W η N es (numR := numR) π φ).nMid =
      (numJ / nP + 1) * 2 ^ ((sr2lvkpGd L W N es).FO + sr2lvkpNKr L W η N es +
        sr2lvkpT L W η N es * (sr2lvkpfrhdET L W 1).getD (sr2lvkpfrqKey L W η N es) 0) := by
  rw [pow_add, pow_add, ← sr2lvkpfrhd_powB, ← mul_assoc]; rfl




/-- **`|Φ|`** is the key's entry of the length table. -/
theorem sr2lvkpfrhd_phiLen :
    (sr2lvkpFrameOf L W η N es (numR := numR) π φ).Φ.length =
      (sr2lvkpfrqLT L W).getD (sr2lvkpfrqKey L W η N es) 0 := by
  unfold sr2lvkpfrqLT
  rw [sr2lvkpfrhd_getD (sr2lvkpfrq_key_lt L W η N es)]
  exact (sr2lvkpfrq_phi_len L W η N es (numR := numR) π φ).symm

end Inst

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
# Projected wFrame: the writer header expression (`ModSr2LayVisKindProjRamFrHdR`)

Prefix `sr2lvkpfrhd`. The FrX expression `sr2lvkpfrhdHdE` (env `[8, HD, PBx, CTX, i]`) whose
value at `i < 8` is entry `i` of `sr2lvkpfrhdVals` = `[ie, t, nBin, nRow, nMid, nCls, nOut, |Φ|]`
computed from the context record (`CTX + 2 PAR, + 5 nP, + 7 numJ, + 8 numR`), the param block
(`PAR + 3 nK, 5 NF, 6 FF, 7 NOd, 8 FOd, 9 NO, 10 FO, 11 nKr, 12 t, 13 ie`, `kk` at
`PAR + 39 + 16 g`) and constant tables by the copy key (exponents `ET0/1/2`, lengths `LT`).

Levels: `5 PAR`, `6 key`, `7 t`, `8 nOut`; inside `nOut`: `8 nP`, `9 numR`, `10 nK+FF+FO`,
`11 MF+MO`. Generic part: `sr2lvkpfrhd_hdE` (values as a record `Sr2lvkpfrhdIn`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-! ## 1. The expression -/

/-- `ν (env[b] + k)`. -/
def sr2lvkpfrhdLd (b k : ℕ) : Sr2lnkrexE := ld (add (v b) (c k))

/-- The copy key with `PAR` at level 5 (env length 6). -/
def sr2lvkpfrhdKeyE (R nb : ℕ) : Sr2lnkrexE :=
  lett (c R) <| lett (c nb) <|
    sr2lkrfdEncDE 8 6 7 (ld (add (add (v 5) (c 39)) (mul (c 16) (v 10))))

/-- `nOut = 2^NF (nP / 2^(nK+FF+FO) + 1) (numR / 2^(MF+MO) + 1)` (env length 8). -/
def sr2lvkpfrhdOutE : Sr2lnkrexE :=
  lett (sr2lvkpfrhdLd 3 5) <| lett (sr2lvkpfrhdLd 3 8) <|
  lett (add (add (sr2lvkpfrhdLd 5 3) (sr2lvkpfrhdLd 5 6)) (sr2lvkpfrhdLd 5 10)) <|
  lett (add (sub (sr2lvkpfrhdLd 5 5) (sr2lvkpfrhdLd 5 6))
    (sub (sr2lvkpfrhdLd 5 9) (sr2lvkpfrhdLd 5 10))) <|
  mul (mul (pow2 (sr2lvkpfrhdLd 5 5)) (add (sr2lkrfdShrE 12 8 10) (c 1)))
    (add (sr2lkrfdShrE 12 9 11) (c 1))

/-- The selection by `i` (env length 9). -/
def sr2lvkpfrhdSelE (ET0 ET1 ET2 LT : List ℕ) : Sr2lnkrexE :=
  eq (v 4) (c 0) (sr2lvkpfrhdLd 5 13) <|
  eq (v 4) (c 1) (v 7) <|
  eq (v 4) (c 2) (mul (v 8) (pow2 (mul (v 7) (tab ET0 (v 6))))) <|
  eq (v 4) (c 3) (pow2 (add (sr2lvkpfrhdLd 5 7) (mul (v 7) (tab ET2 (v 6))))) <|
  eq (v 4) (c 4) (mul (add (div (sr2lvkpfrhdLd 3 7) (sr2lvkpfrhdLd 3 5)) (c 1))
    (pow2 (add (add (sr2lvkpfrhdLd 5 8) (sr2lvkpfrhdLd 5 11)) (mul (v 7) (tab ET1 (v 6)))))) <|
  eq (v 4) (c 5) (mul (sr2lvkpfrhdLd 3 8) (sr2lvkpfrhdLd 3 5)) <|
  eq (v 4) (c 6) (v 8) <|
  tab LT (v 6)

/-- **The header expression** (env `[8, HD, PBx, CTX, i]`). -/
def sr2lvkpfrhdHdE (R nb : ℕ) (ET0 ET1 ET2 LT : List ℕ) : Sr2lnkrexE :=
  lett (sr2lvkpfrhdLd 3 2) <| lett (sr2lvkpfrhdKeyE R nb) <| lett (sr2lvkpfrhdLd 5 12) <|
  lett sr2lvkpfrhdOutE <| sr2lvkpfrhdSelE ET0 ET1 ET2 LT

/-! ## 2. Values -/

/-- The cell values read by the expression. -/
structure Sr2lvkpfrhdIn where
  PAR : ℕ
  nP : ℕ
  numJ : ℕ
  numR : ℕ
  nK : ℕ
  NF : ℕ
  FF : ℕ
  NOd : ℕ
  FOd : ℕ
  NO : ℕ
  FO : ℕ
  nKr : ℕ
  t : ℕ
  ie : ℕ

namespace Sr2lvkpfrhdIn

variable (I : Sr2lvkpfrhdIn)

/-- The cells hold the values. -/
def Cells (ν : ℕ → ℤ) (CTX nb : ℕ) (kk : ℕ → ℕ) : Prop :=
  ν (CTX + 2) = I.PAR ∧ ν (CTX + 5) = I.nP ∧ ν (CTX + 7) = I.numJ ∧ ν (CTX + 8) = I.numR ∧
  ν (I.PAR + 3) = I.nK ∧ ν (I.PAR + 5) = I.NF ∧ ν (I.PAR + 6) = I.FF ∧ ν (I.PAR + 7) = I.NOd ∧
  ν (I.PAR + 8) = I.FOd ∧ ν (I.PAR + 9) = I.NO ∧ ν (I.PAR + 10) = I.FO ∧
  ν (I.PAR + 11) = I.nKr ∧ ν (I.PAR + 12) = I.t ∧ ν (I.PAR + 13) = I.ie ∧
  ∀ g < nb, ν (I.PAR + 39 + 16 * g) = kk g

/-- `nOut`. -/
def hdOut : ℕ := 2 ^ I.NF * (I.nP / 2 ^ (I.nK + I.FF + I.FO) + 1) *
  (I.numR / 2 ^ (I.NF - I.FF + (I.NO - I.FO)) + 1)

/-- **The eight header values** at a key. -/
def vals (key : ℕ) (ET0 ET1 ET2 LT : List ℕ) : List ℕ :=
  [I.ie, I.t, I.hdOut * 2 ^ (I.t * ET0.getD key 0), 2 ^ (I.NOd + I.t * ET2.getD key 0),
    (I.numJ / I.nP + 1) * 2 ^ (I.FOd + I.nKr + I.t * ET1.getD key 0), I.numR * I.nP, I.hdOut,
    LT.getD key 0]

/-- The word bound. -/
def wb (key R nb : ℕ) (ET0 ET1 ET2 LT : List ℕ) (AD : ℕ) : ℕ :=
  R ^ nb + R + nb + 39 + 16 * nb + 2 + sr2lvkpfrhLM ET0 + sr2lvkpfrhLM ET1 +
    sr2lvkpfrhLM ET2 + sr2lvkpfrhLM LT + 4 * (I.numR + I.numJ + I.nP) +
    2 * ((I.vals key ET0 ET1 ET2 LT).getD 2 0 + (I.vals key ET0 ET1 ET2 LT).getD 3 0 +
      (I.vals key ET0 ET1 ET2 LT).getD 4 0 + I.hdOut + I.numR * I.nP) +
    I.nK + I.NF + I.FF + I.NOd + I.FOd + I.NO + I.FO + I.nKr + I.t + I.ie + AD + 16

/-- The branch time bound. -/
def hdTb (key : ℕ) (ET0 ET1 ET2 LT : List ℕ) : ℕ :=
  2000 + sr2lkrfdShrT I.nP + sr2lkrfdShrT I.numR + srDivNatSteps I.numJ I.nP +
    30 * (I.NF + I.t * ET0.getD key 0 + I.NOd + I.t * ET2.getD key 0 + I.FOd + I.nKr +
      I.t * ET1.getD key 0) +
    15 * (ET0.length + ET1.length + ET2.length + LT.length)

/-- **The time** of the header expression. -/
def tm (key nb : ℕ) (ET0 ET1 ET2 LT : List ℕ) : ℕ :=
  2 * I.hdTb key ET0 ET1 ET2 LT + 1000 + sr2lkrfdEncDT nb 200

end Sr2lvkpfrhdIn

/-! ## 3. Pieces -/

section G

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lvkpfrhd_ld {env : List ℕ} {b k base y : ℕ} (hb : b < env.length)
    (hbv : env.getD b 0 = base) (hS : base + k < S) (hPB : base + k < PB)
    (hy : ν (base + k) = y) (hW : ((base + k : ℕ) : ℤ) ≤ W) (hWy : (y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lvkpfrhdLd b k) env y 60 := by
  have hWn : ∀ m : ℕ, m ≤ base + k → (m : ℤ) ≤ W :=
    fun m hm => le_trans (by exact_mod_cast hm) hW
  exact (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (k := b) (y := base) hb hbv
    (hWn _ (by omega))) (Sr2lnkrexG.c (n := k) (hWn _ (by omega))) (hWn _ (by omega)))
    hS (Or.inl hPB) hy hWy).mono (by omega)

theorem sr2lvkpfrhd_eqk {env : List ℕ} {p q : Sr2lnkrexE} {i k vp vq X : ℕ}
    (h4 : 4 < env.length) (hi : env.getD 4 0 = i) (hiW : (i : ℤ) ≤ W) (hkW : (k : ℤ) ≤ W)
    (hp : i = k → Sr2lnkrexG W S PB D ν p env vp X)
    (hq : ¬ i = k → Sr2lnkrexG W S PB D ν q env vq X) :
    Sr2lnkrexG W S PB D ν (eq (v 4) (c k) p q) env (if i = k then vp else vq) (X + 40) := by
  refine (Sr2lnkrexG.eq (Sr2lnkrexG.vat (k := 4) (y := i) h4 hi hiW) (Sr2lnkrexG.c hkW) hp hq).mono
    ?_
  rw [max_self]; omega

/-- The copy key, `PAR` at level 5. -/
theorem sr2lvkpfrhd_key {n OUT CTX i PAR R nb : ℕ} {kk : ℕ → ℕ}
    (hkk : ∀ g < nb, ν (PAR + 39 + 16 * g) = (kk g : ℤ)) (hkR : ∀ g < nb, kk g < R)
    (hA : PAR + 39 + 16 * nb < PB) (hPS : PB ≤ S)
    (hW : ((R ^ nb + R + nb + PAR + 39 + 16 * nb + 2 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lvkpfrhdKeyE R nb) [n, OUT, PB, CTX, i, PAR]
      (sr2itEncD R kk nb) (sr2lvkpfrhKeyT nb) := by
  have hWn : ∀ m : ℕ, m ≤ R ^ nb + R + nb + PAR + 39 + 16 * nb + 2 → (m : ℤ) ≤ W :=
    fun m hm => le_trans (by exact_mod_cast hm) hW
  have G6 : Sr2lnkrexG W S PB D ν (c R) [n, OUT, PB, CTX, i, PAR] R 10 :=
    Sr2lnkrexG.c (hWn _ (by omega))
  have G7 : Sr2lnkrexG W S PB D ν (c nb) ([n, OUT, PB, CTX, i, PAR] ++ [R]) nb 10 :=
    Sr2lnkrexG.c (hWn _ (by omega))
  have hE : Sr2lnkrexG W S PB D ν (sr2lkrfdEncDE 8 6 7
        (ld (add (add (v 5) (c 39)) (mul (c 16) (v 10)))))
      ([n, OUT, PB, CTX, i, PAR] ++ [R] ++ [nb]) (sr2itEncD R kk nb) (sr2lkrfdEncDT nb 200) := by
    have h := sr2lkrfd_encD (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := [n, OUT, PB, CTX, i, PAR] ++ [R] ++ [nb]) (lD := 6) (lK := 7)
      (dig := ld (add (add (v 5) (c 39)) (mul (c 16) (v 10))))
      (Dv := R) (Kv := nb) (td := 200) (f := kk) (by simp) (by simp) rfl rfl hkR
      (hWn _ (by omega)) (hWn _ (by omega))
      (by have := hWn (nb + 1) (by omega); push_cast at this; exact this)
      (fun j a cc hc => by
        show Sr2lnkrexG W S PB D ν (ld (add (add (v 5) (c 39)) (mul (c 16) (v 10))))
          ([n, OUT, PB, CTX, i, PAR] ++ [R] ++ [nb] ++ [j, a] ++ [cc]) (kk cc) 200
        have h16 : 16 * cc ≤ 16 * nb := by omega
        have hkc := hkR cc hc
        have hRp : R ≤ R ^ nb := Nat.le_self_pow (by omega) R
        refine (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.add
          (Sr2lnkrexG.vat (k := 5) (y := PAR) (by simp) rfl (hWn _ (by omega)))
          (Sr2lnkrexG.c (n := 39) (hWn _ (by omega))) (hWn _ (by omega)))
          (Sr2lnkrexG.mul (Sr2lnkrexG.c (n := 16) (hWn _ (by omega)))
            (Sr2lnkrexG.vat (k := 10) (y := cc) (by simp) rfl (hWn _ (by omega)))
            (hWn _ (by omega))) (hWn _ (by omega))) (by omega) (Or.inl (by omega))
          (hkk cc hc) (hWn _ (by omega))).mono (by omega))
    have hl : ([n, OUT, PB, CTX, i, PAR] ++ [R] ++ [nb]).length = 8 := rfl
    rw [hl] at h; exact h
  exact (Sr2lnkrexG.lett G6 (Sr2lnkrexG.lett G7 hE)).mono (by unfold sr2lvkpfrhKeyT; omega)

theorem sr2lvkpfrhd_pos_mul {a b : ℕ} (hb : 1 ≤ b) : a ≤ a * b := Nat.le_mul_of_pos_right _ hb

theorem sr2lvkpfrhd_lt_two_pow (x : ℕ) : x < 2 ^ x := Nat.lt_two_pow_self

/-- `nOut` (env length 8). -/
theorem sr2lvkpfrhd_out (I : Sr2lvkpfrhdIn) {n OUT CTX i key t : ℕ} (hPS : PB ≤ S)
    (hC : CTX + 9 ≤ PB) (hP : I.PAR + 14 ≤ PB)
    (h5 : ν (CTX + 5) = I.nP) (h8 : ν (CTX + 8) = I.numR) (h3 : ν (I.PAR + 3) = I.nK)
    (h5' : ν (I.PAR + 5) = I.NF) (h6 : ν (I.PAR + 6) = I.FF) (h9 : ν (I.PAR + 9) = I.NO)
    (h10 : ν (I.PAR + 10) = I.FO)
    (hW : ((2 ^ I.NF + 4 * (I.nP + I.numR) + 2 * I.hdOut + I.nK + I.NF + I.FF + I.NO + I.FO +
      PB + 16 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lvkpfrhdOutE [n, OUT, PB, CTX, i, I.PAR, key, t] I.hdOut
      (1000 + sr2lkrfdShrT I.nP + sr2lkrfdShrT I.numR + 30 * I.NF) := by
  obtain ⟨P2, hP2⟩ : ∃ x, 2 ^ I.NF = x := ⟨_, rfl⟩
  rw [hP2] at hW
  have hWn : ∀ m : ℕ, m ≤ P2 + 4 * (I.nP + I.numR) + 2 * I.hdOut + I.nK + I.NF + I.FF +
      I.NO + I.FO + PB + 16 → (m : ℤ) ≤ W :=
    fun m hm => le_trans (by exact_mod_cast hm) hW
  have z1 : 0 ≤ I.nP / 2 ^ (I.nK + I.FF + I.FO) := Nat.zero_le _
  have z2 : 0 ≤ I.numR / 2 ^ (I.NF - I.FF + (I.NO - I.FO)) := Nat.zero_le _
  set E8 := [n, OUT, PB, CTX, i, I.PAR, key, t] with hE8
  have G8 := sr2lvkpfrhd_ld (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E8)
    (b := 3) (k := 5) (base := CTX) (y := I.nP) (by simp [hE8]) rfl (by omega) (by omega) h5
    (hWn _ (by omega)) (hWn _ (by omega))
  set E9 := E8 ++ [I.nP] with hE9
  have G9 := sr2lvkpfrhd_ld (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E9)
    (b := 3) (k := 8) (base := CTX) (y := I.numR) (by simp [hE9, hE8]) rfl (by omega) (by omega) h8
    (hWn _ (by omega)) (hWn _ (by omega))
  set E10 := E9 ++ [I.numR] with hE10
  have LP : ∀ (env : List ℕ) (k y : ℕ), 5 < env.length → env.getD 5 0 = I.PAR → k < 14 →
      ν (I.PAR + k) = y → y ≤ I.nK + I.NF + I.FF + I.NO + I.FO →
      Sr2lnkrexG W S PB D ν (sr2lvkpfrhdLd 5 k) env y 60 :=
    fun env k y hl hb hk hy hyb => sr2lvkpfrhd_ld hl hb (by omega) (by omega) hy (hWn _ (by omega)) (hWn _ (by omega))
  have G10 := Sr2lnkrexG.add (Sr2lnkrexG.add
    (LP E10 3 I.nK (by simp [hE10, hE9, hE8]) rfl (by omega) h3 (by omega))
    (LP E10 6 I.FF (by simp [hE10, hE9, hE8]) rfl (by omega) h6 (by omega)) (hWn _ (by omega)))
    (LP E10 10 I.FO (by simp [hE10, hE9, hE8]) rfl (by omega) h10 (by omega)) (hWn _ (by omega))
  set E11 := E10 ++ [I.nK + I.FF + I.FO] with hE11
  have G11 := Sr2lnkrexG.add (Sr2lnkrexG.sub
    (LP E11 5 I.NF (by simp [hE11, hE10, hE9, hE8]) rfl (by omega) h5' (by omega))
    (LP E11 6 I.FF (by simp [hE11, hE10, hE9, hE8]) rfl (by omega) h6 (by omega)))
    (Sr2lnkrexG.sub
      (LP E11 9 I.NO (by simp [hE11, hE10, hE9, hE8]) rfl (by omega) h9 (by omega))
      (LP E11 10 I.FO (by simp [hE11, hE10, hE9, hE8]) rfl (by omega) h10 (by omega)))
    (hWn _ (by omega))
  set E12 := E11 ++ [I.NF - I.FF + (I.NO - I.FO)] with hE12
  have hl12 : E12.length = 12 := by simp [hE12, hE11, hE10, hE9, hE8]
  have S1 := sr2lkrfd_shr (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E12)
    (lx := 8) (le := 10) (xv := I.nP) (ev := I.nK + I.FF + I.FO) (by omega) (by omega) rfl rfl
    (by have := hWn (4 * I.nP + 4) (by omega); push_cast at this; exact this)
    (by have := hWn (I.nK + I.FF + I.FO + 1) (by omega); push_cast at this; exact this)
  have S2 := sr2lkrfd_shr (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E12)
    (lx := 9) (le := 11) (xv := I.numR) (ev := I.NF - I.FF + (I.NO - I.FO)) (by omega) (by omega)
    rfl rfl (by have := hWn (4 * I.numR + 4) (by omega); push_cast at this; exact this)
    (by have := hWn (I.NF - I.FF + (I.NO - I.FO) + 1) (by omega); push_cast at this; exact this)
  rw [hl12] at S1 S2
  have hNF := sr2lvkpfrhd_lt_two_pow I.NF
  rw [hP2] at hNF
  have hq1 : I.nP / 2 ^ (I.nK + I.FF + I.FO) ≤ I.nP := Nat.div_le_self _ _
  have hq2 : I.numR / 2 ^ (I.NF - I.FF + (I.NO - I.FO)) ≤ I.numR := Nat.div_le_self _ _
  have ho1 : 2 ^ I.NF ≤ 2 ^ I.NF * (I.nP / 2 ^ (I.nK + I.FF + I.FO) + 1) :=
    sr2lvkpfrhd_pos_mul (by omega)
  have ho2 : 2 ^ I.NF * (I.nP / 2 ^ (I.nK + I.FF + I.FO) + 1) ≤ I.hdOut :=
    sr2lvkpfrhd_pos_mul (by omega)
  have Gp := Sr2lnkrexG.pow2
    (LP E12 5 I.NF (by omega) rfl (by omega) h5' (by omega)) (hWn _ (by rw [hP2]; omega))
  have GB := Sr2lnkrexG.mul (Sr2lnkrexG.mul Gp
      (Sr2lnkrexG.add S1 (Sr2lnkrexG.c (n := 1) (hWn _ (by omega))) (hWn _ (by omega)))
      (hWn _ (by omega)))
    (Sr2lnkrexG.add S2 (Sr2lnkrexG.c (n := 1) (hWn _ (by omega))) (hWn _ (by omega)))
    (hWn I.hdOut (by omega))
  exact (Sr2lnkrexG.lett G8 (Sr2lnkrexG.lett G9 (Sr2lnkrexG.lett G10
    (Sr2lnkrexG.lett G11 GB)))).mono (by omega)

theorem sr2lvkpfrhd_out_pos (I : Sr2lvkpfrhdIn) : 1 ≤ I.hdOut := by
  unfold Sr2lvkpfrhdIn.hdOut
  exact Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)

theorem sr2lvkpfrhd_tab_le {l : List ℕ} {W : ℤ} {B : ℕ} (hB : sr2lvkpfrhLM l ≤ B)
    (hW : (B : ℤ) ≤ W) : (∀ y ∈ l, (y : ℤ) ≤ W) ∧ (l.length : ℤ) ≤ W := by
  refine ⟨fun y hy => le_trans (by exact_mod_cast (sr2lvkpfrh_le_LM hy).trans hB) hW,
    le_trans (by exact_mod_cast (show l.length ≤ B by unfold sr2lvkpfrhLM at hB; omega)) hW⟩

theorem sr2lvkpfrhd_sel_val (I : Sr2lvkpfrhdIn) {i : ℕ} (hi : i < 8) (key : ℕ)
    (ET0 ET1 ET2 LT : List ℕ) :
    (if i = 0 then I.ie else if i = 1 then I.t else
      if i = 2 then I.hdOut * 2 ^ (I.t * ET0.getD key 0) else
      if i = 3 then 2 ^ (I.NOd + I.t * ET2.getD key 0) else
      if i = 4 then (I.numJ / I.nP + 1) * 2 ^ (I.FOd + I.nKr + I.t * ET1.getD key 0) else
      if i = 5 then I.numR * I.nP else if i = 6 then I.hdOut else LT.getD key 0) =
      (I.vals key ET0 ET1 ET2 LT).getD i 0 := by
  interval_cases i <;> rfl

set_option maxHeartbeats 8000000 in
/-- The selection (env length 9). -/
theorem sr2lvkpfrhd_sel (I : Sr2lvkpfrhdIn) {n OUT CTX i key R nb : ℕ} (ET0 ET1 ET2 LT : List ℕ)
    (hi : i < 8) (hkey : key < R ^ nb) (hPS : PB ≤ S) (hC : CTX + 9 ≤ PB)
    (hP : I.PAR + 14 ≤ PB) (hnP : 1 ≤ I.nP)
    (h5 : ν (CTX + 5) = I.nP) (h7 : ν (CTX + 7) = I.numJ) (h8 : ν (CTX + 8) = I.numR)
    (hp7 : ν (I.PAR + 7) = I.NOd) (hp8 : ν (I.PAR + 8) = I.FOd) (hp11 : ν (I.PAR + 11) = I.nKr)
    (hp13 : ν (I.PAR + 13) = I.ie)
    (hW : ((I.wb key R nb ET0 ET1 ET2 LT PB : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lvkpfrhdSelE ET0 ET1 ET2 LT)
      [n, OUT, PB, CTX, i, I.PAR, key, I.t, I.hdOut] ((I.vals key ET0 ET1 ET2 LT).getD i 0)
      (I.hdTb key ET0 ET1 ET2 LT + 280) := by
  set B := I.wb key R nb ET0 ET1 ET2 LT PB with hB
  have hWn : ∀ m : ℕ, m ≤ B → (m : ℤ) ≤ W := fun m hm => le_trans (by exact_mod_cast hm) hW
  set X := I.hdTb key ET0 ET1 ET2 LT with hX
  have z0 : 1 ≤ 2 ^ (I.t * ET0.getD key 0) := Nat.one_le_two_pow
  have z1 : 1 ≤ 2 ^ (I.NOd + I.t * ET2.getD key 0) := Nat.one_le_two_pow
  have z2 : 1 ≤ 2 ^ (I.FOd + I.nKr + I.t * ET1.getD key 0) := Nat.one_le_two_pow
  have z3 : 0 ≤ I.numJ / I.nP := Nat.zero_le _
  have z4 : 0 ≤ R ^ nb := Nat.zero_le _
  set E9 := [n, OUT, PB, CTX, i, I.PAR, key, I.t, I.hdOut] with hE9
  have hl9 : E9.length = 9 := rfl
  have hv2 : (I.vals key ET0 ET1 ET2 LT).getD 2 0 = I.hdOut * 2 ^ (I.t * ET0.getD key 0) := rfl
  have hv3 : (I.vals key ET0 ET1 ET2 LT).getD 3 0 = 2 ^ (I.NOd + I.t * ET2.getD key 0) := rfl
  have hv4 : (I.vals key ET0 ET1 ET2 LT).getD 4 0 =
      (I.numJ / I.nP + 1) * 2 ^ (I.FOd + I.nKr + I.t * ET1.getD key 0) := rfl
  have hBe : R ^ nb + sr2lvkpfrhLM ET0 + sr2lvkpfrhLM ET1 + sr2lvkpfrhLM ET2 + sr2lvkpfrhLM LT +
      4 * (I.numR + I.numJ + I.nP) + 2 * (I.hdOut * 2 ^ (I.t * ET0.getD key 0) +
        2 ^ (I.NOd + I.t * ET2.getD key 0) +
        (I.numJ / I.nP + 1) * 2 ^ (I.FOd + I.nKr + I.t * ET1.getD key 0) + I.hdOut +
        I.numR * I.nP) + I.NOd + I.FOd + I.nKr + I.t + I.ie + PB + 16 ≤ B := by
    rw [hB]; unfold Sr2lvkpfrhdIn.wb; rw [hv2, hv3, hv4]; omega
  have hT0 := sr2lvkpfrhd_tab_le (W := W) (B := B) (l := ET0) (by omega) hW
  have hT1 := sr2lvkpfrhd_tab_le (W := W) (B := B) (l := ET1) (by omega) hW
  have hT2 := sr2lvkpfrhd_tab_le (W := W) (B := B) (l := ET2) (by omega) hW
  have hTL := sr2lvkpfrhd_tab_le (W := W) (B := B) (l := LT) (by omega) hW
  have hgD : ∀ l : List ℕ, l.getD key 0 ≤ sr2lvkpfrhLM l := fun l => by
    by_cases h : key < l.length
    · rw [List.getD_eq_getElem _ _ h]; exact sr2lvkpfrh_le_LM (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  have Gk : Sr2lnkrexG W S PB D ν (v 6) E9 key 15 :=
    Sr2lnkrexG.vat (by omega) rfl (hWn _ (by omega))
  have Gt : Sr2lnkrexG W S PB D ν (v 7) E9 I.t 15 :=
    Sr2lnkrexG.vat (by omega) rfl (hWn _ (by omega))
  have Go : Sr2lnkrexG W S PB D ν (v 8) E9 I.hdOut 15 :=
    Sr2lnkrexG.vat (by omega) rfl (hWn _ (by omega))
  have LP : ∀ (k y : ℕ), k < 14 → ν (I.PAR + k) = y → y ≤ B →
      Sr2lnkrexG W S PB D ν (sr2lvkpfrhdLd 5 k) E9 y 60 :=
    fun k y hk hy hyb => sr2lvkpfrhd_ld (base := I.PAR) (by omega) rfl (by omega) (by omega) hy
      (hWn _ (by omega)) (hWn _ (by omega))
  have LC : ∀ (k y : ℕ), k < 9 → ν (CTX + k) = y → y ≤ B →
      Sr2lnkrexG W S PB D ν (sr2lvkpfrhdLd 3 k) E9 y 60 :=
    fun k y hk hy hyb => sr2lvkpfrhd_ld (base := CTX) (by omega) rfl (by omega) (by omega) hy
      (hWn _ (by omega)) (hWn _ (by omega))
  have hop := sr2lvkpfrhd_out_pos I
  -- 2: nBin
  have he0B := hgD ET0
  have hx0 := sr2lvkpfrhd_lt_two_pow (I.t * (ET0.getD key 0))
  have hx0' : 2 ^ (I.t * (ET0.getD key 0)) ≤ I.hdOut * 2 ^ (I.t * (ET0.getD key 0)) := Nat.le_mul_of_pos_left _ hop
  have B2 := Sr2lnkrexG.mul Go (Sr2lnkrexG.pow2 (Sr2lnkrexG.mul Gt
    (Sr2lnkrexG.tab Gk hT0.1 hT0.2) (hWn _ (by omega))) (hWn _ (by omega))) (hWn _ (by omega))
  -- 3: nRow
  have he2B := hgD ET2
  have hx2 := sr2lvkpfrhd_lt_two_pow (I.NOd + I.t * (ET2.getD key 0))
  have B3 := Sr2lnkrexG.pow2 (Sr2lnkrexG.add (LP 7 I.NOd (by omega) hp7 (by omega))
    (Sr2lnkrexG.mul Gt (Sr2lnkrexG.tab Gk hT2.1 hT2.2) (hWn _ (by omega))) (hWn _ (by omega)))
    (hWn _ (by omega))
  -- 4: nMid
  have he1B := hgD ET1
  have hx1 := sr2lvkpfrhd_lt_two_pow (I.FOd + I.nKr + I.t * (ET1.getD key 0))
  have hx1' : 2 ^ (I.FOd + I.nKr + I.t * (ET1.getD key 0)) ≤
      (I.numJ / I.nP + 1) * 2 ^ (I.FOd + I.nKr + I.t * (ET1.getD key 0)) := Nat.le_mul_of_pos_left _ (by omega)
  have hq : I.numJ / I.nP + 1 ≤ (I.numJ / I.nP + 1) * 2 ^ (I.FOd + I.nKr + I.t * (ET1.getD key 0)) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hdv : I.numJ / I.nP ≤ I.numJ := Nat.div_le_self _ _
  have B4 := Sr2lnkrexG.mul (Sr2lnkrexG.add (Sr2lnkrexG.div (LC 7 I.numJ (by omega) h7 (by omega))
      (LC 5 I.nP (by omega) h5 (by omega)) hnP (hWn _ (by omega)))
      (Sr2lnkrexG.c (n := 1) (hWn _ (by omega))) (hWn _ (by omega)))
    (Sr2lnkrexG.pow2 (Sr2lnkrexG.add (Sr2lnkrexG.add (LP 8 I.FOd (by omega) hp8 (by omega))
      (LP 11 I.nKr (by omega) hp11 (by omega)) (hWn _ (by omega)))
      (Sr2lnkrexG.mul Gt (Sr2lnkrexG.tab Gk hT1.1 hT1.2) (hWn _ (by omega))) (hWn _ (by omega)))
      (hWn _ (by omega))) (hWn _ (by omega))
  -- 5: nCls
  have B5 := Sr2lnkrexG.mul (LC 8 I.numR (by omega) h8 (by omega))
    (LC 5 I.nP (by omega) h5 (by omega)) (hWn _ (by omega))
  -- 7: |Φ|
  have B7 := Sr2lnkrexG.tab (l := LT) Gk hTL.1 hTL.2
  have hDiv : srDivNatSteps I.numJ I.nP ≤ X := by rw [hX]; unfold Sr2lvkpfrhdIn.hdTb; omega
  have hXT : 15 * (ET0.length + ET1.length + ET2.length + LT.length) + 2000 +
      30 * (I.NF + I.t * (ET0.getD key 0) + I.NOd + I.t * (ET2.getD key 0) + I.FOd + I.nKr + I.t * (ET1.getD key 0)) +
      srDivNatSteps I.numJ I.nP ≤ X := by
    rw [hX]; unfold Sr2lvkpfrhdIn.hdTb; omega
  have hiW : (i : ℤ) ≤ W := hWn _ (by omega)
  have hkW : ∀ k : ℕ, k ≤ 7 → (k : ℤ) ≤ W := fun k hk => hWn _ (by omega)
  have C7 := B7.mono (show _ ≤ X by omega)
  have C6 := sr2lvkpfrhd_eqk (i := i) (k := 6) (by omega) rfl hiW (hkW 6 (by omega))
    (fun _ => Go.mono (show 15 ≤ X by omega)) (fun _ => C7)
  have C5 := sr2lvkpfrhd_eqk (i := i) (k := 5) (by omega) rfl hiW (hkW 5 (by omega))
    (fun _ => B5.mono (show _ ≤ X + 40 by omega)) (fun _ => C6)
  have C4 := sr2lvkpfrhd_eqk (i := i) (k := 4) (by omega) rfl hiW (hkW 4 (by omega))
    (fun _ => B4.mono (show _ ≤ X + 40 + 40 by omega)) (fun _ => C5)
  have C3 := sr2lvkpfrhd_eqk (i := i) (k := 3) (by omega) rfl hiW (hkW 3 (by omega))
    (fun _ => B3.mono (show _ ≤ X + 40 + 40 + 40 by omega)) (fun _ => C4)
  have C2 := sr2lvkpfrhd_eqk (i := i) (k := 2) (by omega) rfl hiW (hkW 2 (by omega))
    (fun _ => B2.mono (show _ ≤ X + 40 + 40 + 40 + 40 by omega)) (fun _ => C3)
  have C1 := sr2lvkpfrhd_eqk (i := i) (k := 1) (by omega) rfl hiW (hkW 1 (by omega))
    (fun _ => Gt.mono (show 15 ≤ X + 40 + 40 + 40 + 40 + 40 by omega)) (fun _ => C2)
  have C0 := sr2lvkpfrhd_eqk (i := i) (k := 0) (by omega) rfl hiW (hkW 0 (by omega))
    (fun _ => (LP 13 I.ie (by omega) hp13 (by omega)).mono
      (show 60 ≤ X + 40 + 40 + 40 + 40 + 40 + 40 by omega)) (fun _ => C1)
  rw [sr2lvkpfrhd_sel_val I hi key ET0 ET1 ET2 LT] at C0
  exact C0.mono (by omega)

set_option maxHeartbeats 4000000 in
/-- **The header expression** (generic values). -/
theorem sr2lvkpfrhd_hdE (I : Sr2lvkpfrhdIn) {n OUT CTX i R nb : ℕ} {kk : ℕ → ℕ}
    (ET0 ET1 ET2 LT : List ℕ) (hi : i < 8) (hkR : ∀ g < nb, kk g < R) (hPS : PB ≤ S)
    (hC : CTX + 9 ≤ PB) (hP : I.PAR + 39 + 16 * nb < PB) (hnP : 1 ≤ I.nP)
    (hcells : I.Cells ν CTX nb kk)
    (hW : ((I.wb (sr2itEncD R kk nb) R nb ET0 ET1 ET2 LT PB : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lvkpfrhdHdE R nb ET0 ET1 ET2 LT) [n, OUT, PB, CTX, i]
      ((I.vals (sr2itEncD R kk nb) ET0 ET1 ET2 LT).getD i 0)
      (I.tm (sr2itEncD R kk nb) nb ET0 ET1 ET2 LT) := by
  obtain ⟨c2, c5, c7, c8, p3, p5, p6, p7, p8, p9, p10, p11, p12, p13, hkk⟩ := hcells
  set key := sr2itEncD R kk nb with hkey
  have hkl : key < R ^ nb := sr2itEncD_lt hkR
  set B := I.wb key R nb ET0 ET1 ET2 LT PB with hB
  have hWn : ∀ m : ℕ, m ≤ B → (m : ℤ) ≤ W := fun m hm => le_trans (by exact_mod_cast hm) hW
  have z0 : 1 ≤ 2 ^ I.NF := Nat.one_le_two_pow
  have z1 : 1 ≤ 2 ^ (I.t * ET0.getD key 0) := Nat.one_le_two_pow
  have z2 : 1 ≤ 2 ^ (I.NOd + I.t * ET2.getD key 0) := Nat.one_le_two_pow
  have z3 : 1 ≤ 2 ^ (I.FOd + I.nKr + I.t * ET1.getD key 0) := Nat.one_le_two_pow
  have z4 : 0 ≤ I.numJ / I.nP := Nat.zero_le _
  have z5 : 0 ≤ R ^ nb := Nat.zero_le _
  have hBo : 2 ^ I.NF + 4 * (I.nP + I.numR) + 2 * I.hdOut + I.nK + I.NF + I.FF + I.NO + I.FO +
      PB + 16 ≤ B := by
    have h1 : 2 ^ I.NF ≤ I.hdOut := by
      unfold Sr2lvkpfrhdIn.hdOut
      exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have h2 : I.hdOut ≤ (I.vals key ET0 ET1 ET2 LT).getD 2 0 :=
      show I.hdOut ≤ I.hdOut * 2 ^ (I.t * ET0.getD key 0) from
        Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
    rw [hB]; unfold Sr2lvkpfrhdIn.wb; omega
  have hBk : R ^ nb + R + nb + I.PAR + 39 + 16 * nb + 2 ≤ B := by
    rw [hB]; unfold Sr2lvkpfrhdIn.wb; omega
  have G5 := sr2lvkpfrhd_ld (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [n, OUT, PB, CTX, i]) (b := 3) (k := 2) (base := CTX) (y := I.PAR) (by simp) rfl
    (by omega) (by omega) c2 (hWn _ (by omega)) (hWn _ (by omega))
  have G6 := sr2lvkpfrhd_key (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (n := n)
    (OUT := OUT) (CTX := CTX) (i := i) (PAR := I.PAR) (R := R) (nb := nb) (kk := kk)
    (fun g hg => hkk g hg) hkR hP hPS (hWn _ hBk)
  have G7 := sr2lvkpfrhd_ld (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [n, OUT, PB, CTX, i, I.PAR, key]) (b := 5) (k := 12) (base := I.PAR) (y := I.t)
    (by simp) rfl (by omega) (by omega) p12 (hWn _ (by rw [hB]; unfold Sr2lvkpfrhdIn.wb; omega)) (hWn _ (by rw [hB]; unfold Sr2lvkpfrhdIn.wb; omega))
  have G8 := sr2lvkpfrhd_out (W := W) (S := S) (PB := PB) (D := D) (ν := ν) I (n := n)
    (OUT := OUT) (CTX := CTX) (i := i) (key := key) (t := I.t) hPS hC (by omega) c5 c8 p3 p5 p6
    p9 p10 (hWn _ hBo)
  have G9 := sr2lvkpfrhd_sel (W := W) (S := S) (PB := PB) (D := D) (ν := ν) I (n := n)
    (OUT := OUT) (CTX := CTX) (i := i) (key := key) (R := R) (nb := nb) ET0 ET1 ET2 LT hi hkl
    hPS hC (by omega) hnP c5 c7 c8 p7 p8 p11 p13 hW
  refine (Sr2lnkrexG.lett G5 (Sr2lnkrexG.lett G6 (Sr2lnkrexG.lett G7
    (Sr2lnkrexG.lett G8 G9)))).mono ?_
  unfold Sr2lvkpfrhdIn.tm Sr2lvkpfrhdIn.hdTb sr2lvkpfrhKeyT
  omega

end G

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
# Projected wFrame: the RAM digit values match the affine frame (`ModSr2LayVisKindProjRamFrMt`)

Prefix `sr2lvkpfrmt`. Pure math. With the constant tables over `range nb`
(`sr2lvkpfrmtRs/LcT/IsPT/AbT/YcT/FcT`) and the prefix sums `sr2lvkpfrmtPreS`:
* (A) `sr2lvkpfrmt_acu`: the RAM `acu` value is `sr2lakfAcu loc D ent (v, a) s g`;
* (B) `sr2lvkpfrmt_cu`: the RAM `cu` value is `sr2lakfCu loc D ent (v, a) s g`;
* (C) `sr2lvkpfrmt_abu`: the donor value (`sr2lvkpfrnV`) is `sr2lakfAbu loc D π ent v j s g`;
* (D) `sr2lvkpfrmt_outer`, `sr2lvkpfrmt_rpre`, `sr2lvkpfrmt_mpre`: the point prefixes.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Defs

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)

/-- The constant W12 records. -/
noncomputable def sr2lvkpfrmtRs : List Sr2IncRec :=
  (List.range L.nb).map (sr2lvkpfRec (sr2lvkpfrqC L W))

noncomputable def sr2lvkpfrmtLcT : List ℕ :=
  (List.range L.nb).map fun g => (sr2lvkpfrqC L W).LA g + (sr2lvkpfrqC L W).LB g

noncomputable def sr2lvkpfrmtIsPT : List ℕ :=
  (List.range L.nb).map fun g => if (sr2lvkpfrqC L W).isP g then 1 else 0

noncomputable def sr2lvkpfrmtAbT : List ℕ := (List.range L.nb).map (sr2lvkpAbu L W)

noncomputable def sr2lvkpfrmtYcT : List ℕ := (List.range L.nb).map (sr2lvkpfrqC L W).yc

noncomputable def sr2lvkpfrmtFcT : List ℕ := (List.range L.nb).map (sr2lvkpfrqC L W).fc

/-- Prefix sum of the projected cell widths `x` before group `g`. -/
noncomputable def sr2lvkpfrmtPreS (η : ℚ) (N : ℕ) (es : List ℕ) (x : ℕ → ℕ) (g : ℕ) : ℕ :=
  ∑ g' ∈ range g, if sr2lvkpIsP L W g' then sr2lvkpKk L W η N es g' * x g' else 0

end Defs

/-! ## 1. Generic facts -/

theorem sr2lvkpfrmt_getD {f : ℕ → ℕ} {n g : ℕ} (hg : g < n) :
    ((List.range n).map f).getD g 0 = f g := by
  rw [List.getD_eq_getElem _ _ (by simpa using hg)]; simp

/-- The final clamp of an encoded group digit is the identity. -/
theorem sr2lvkpfrmt_encMod {A K M : ℕ} {f : ℕ → ℕ} (hM : M = A ^ K) (hf : ∀ c < K, f c < A) :
    sr2itEncD A f K % M = sr2itEncD A f K := by
  subst hM; exact Nat.mod_eq_of_lt (sr2itEncD_lt hf)

section Inst

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)
  (word : ℕ → ℕ)

/-! ## 2. The tables at the instance -/

theorem sr2lvkpfrmt_Rs_len : (sr2lvkpfrmtRs L W).length = L.nb := by simp [sr2lvkpfrmtRs]

theorem sr2lvkpfrmt_Rs {g : ℕ} (hgR : g < (sr2lvkpfrmtRs L W).length) :
    (sr2lvkpfrmtRs L W)[g] =
      (sr2lvkpfLoc (sr2lvkpDat L W η N es word).C (sr2lvkpDat L W η N es word).kk
        (sr2lvkpAbu L W)).R g := by
  simp only [sr2lvkpfrmtRs, List.getElem_map, List.getElem_range]
  exact (sr2lvkpfrq_rec L W η N es g).symm

theorem sr2lvkpfrmt_LcT {g : ℕ} (hg : g < L.nb) :
    (sr2lvkpfrmtLcT L W).getD g 0 = (sr2lvkpDat L W η N es word).C.Lc g :=
  sr2lvkpfrmt_getD hg

theorem sr2lvkpfrmt_IsPT {g : ℕ} (hg : g < L.nb) :
    (sr2lvkpfrmtIsPT L W).getD g 0 = if sr2lvkpIsP L W g then 1 else 0 :=
  sr2lvkpfrmt_getD hg

theorem sr2lvkpfrmt_AbT {g : ℕ} (hg : g < L.nb) :
    (sr2lvkpfrmtAbT L W).getD g 0 = sr2lvkpAbu L W g :=
  sr2lvkpfrmt_getD hg

theorem sr2lvkpfrmt_YcT {g : ℕ} (hg : g < L.nb) :
    (sr2lvkpfrmtYcT L W).getD g 0 = sr2lvkpYc L W g :=
  sr2lvkpfrmt_getD hg

theorem sr2lvkpfrmt_FcT {g : ℕ} (hg : g < L.nb) :
    (sr2lvkpfrmtFcT L W).getD g 0 = sr2lvkpFc L W g :=
  sr2lvkpfrmt_getD hg

/-- The cell offsets as prefix sums. -/
theorem sr2lvkpfrmt_off (x : ℕ → ℕ) (s g c : ℕ) :
    sr2lvkpOff L W η N es x s g c =
      s * sr2lvkpRepW L W η N es x + sr2lvkpfrmtPreS L W η N es x g + c * x g := rfl

/-! ## 3. The local name -/

/-- **The local name** of a point at a cell, from the row word. -/
theorem sr2lvkpfrmt_y (v a : ℕ) {s g c : ℕ} (hs : s < sr2lvkpT L W η N es) (hg : g < L.nb)
    (hc : c < sr2lvkpKk L W η N es g) :
    (if (sr2lvkpfrmtIsPT L W).getD g 0 = 1 then
      (sr2lvkpDat L W η N es word).par.rowN v a /
        2 ^ ((sr2lvkpGd L W N es).NO +
          s * sr2lvkpRepW L W η N es (fun g => (sr2lvkpDat L W η N es word).C.LA g +
            (sr2lvkpDat L W η N es word).C.LB g) +
          sr2lvkpfrmtPreS L W η N es (fun g => (sr2lvkpDat L W η N es word).C.LA g +
            (sr2lvkpDat L W η N es word).C.LB g) g +
          c * (sr2lvkpfrmtLcT L W).getD g 0) % 2 ^ ((sr2lvkpfrmtLcT L W).getD g 0)
     else 0) = (sr2lvkpDat L W η N es word).yN v a s g c := by
  rw [sr2lvkpfrmt_IsPT L W hg, sr2lvkpfrmt_LcT L W η N es word hg]
  cases hP : sr2lvkpIsP L W g
  · have hP' : (sr2lvkpDat L W η N es word).C.isP g = false := hP
    rw [Sr2lvkpfDat.sr2lvkpfrm_y_dense _ v a s g c hP']
    simp
  · have hP' : (sr2lvkpDat L W η N es word).C.isP g = true := hP
    rw [Sr2lvkpfDat.sr2lvkpfrm_y _ v a s g c hP' (sr2lvkpfrb_cell L W η N es word hs hg hP hc)]
    have hoc : (sr2lvkpDat L W η N es word).NOd + (sr2lvkpDat L W η N es word).C.oc s g c =
        (sr2lvkpGd L W N es).NO +
          s * sr2lvkpRepW L W η N es (fun g => (sr2lvkpDat L W η N es word).C.LA g +
            (sr2lvkpDat L W η N es word).C.LB g) +
          sr2lvkpfrmtPreS L W η N es (fun g => (sr2lvkpDat L W η N es word).C.LA g +
            (sr2lvkpDat L W η N es word).C.LB g) g +
          c * (sr2lvkpDat L W η N es word).C.Lc g := by
      show (sr2lvkpGd L W N es).NO + sr2lvkpOff L W η N es _ s g c = _
      rw [sr2lvkpfrmt_off]; simp only [Nat.add_assoc]; rfl
    rw [hoc]; simp

end Inst


section Main

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)
  (word : ℕ → ℕ)

/-! ## 4. The radices -/

/-- The local tables' radices at the instance (`sr2lvkpl_locOK`). -/
theorem sr2lvkpfrmt_ok (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) {g : ℕ} (hg : g < L.nb) :
    0 < ((sr2lvkpfLoc (sr2lvkpDat L W η N es word).C (sr2lvkpDat L W η N es word).kk
        (sr2lvkpAbu L W)).R g).A ∧
    0 < ((sr2lvkpfLoc (sr2lvkpDat L W η N es word).C (sr2lvkpDat L W η N es word).kk
        (sr2lvkpAbu L W)).R g).B ∧
    0 < sr2lvkpAbu L W g ∧
    (sr2lnkfA (sr2lvkpEnt L W η N es)).getD g 1 =
      ((sr2lvkpfLoc (sr2lvkpDat L W η N es word).C (sr2lvkpDat L W η N es word).kk
        (sr2lvkpAbu L W)).R g).A ^ sr2lvkpKk L W η N es g ∧
    (sr2lnkfB (sr2lvkpEnt L W η N es)).getD g 1 = sr2lvkpAbu L W g ^ sr2lvkpKk L W η N es g ∧
    (sr2lnkfC (sr2lvkpEnt L W η N es)).getD g 1 =
      ((sr2lvkpfLoc (sr2lvkpDat L W η N es word).C (sr2lvkpDat L W η N es word).kk
        (sr2lvkpAbu L W)).R g).B ^ sr2lvkpKk L W η N es g := by
  obtain ⟨-, hA, hB, hab, -, -, eA, eB, eC⟩ := sr2lvkpl_locOK L W η N es hW hBig g
    (by rw [sr2lvkpl_us_len]; exact hg)
  exact ⟨hA, hB, hab, eA, eB, eC⟩

/-! ## 5. (A), (B): the point digits -/

/-- **(A) The `acu` digit.** -/
theorem sr2lvkpfrmt_acu (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (v : Fin numR) (a : Fin nP) {s g : ℕ} (hs : s < sr2lvkpT L W η N es) (hg : g < L.nb)
    (hgR : g < (sr2lvkpfrmtRs L W).length) :
    sr2itEncD (sr2lvkpfrmtRs L W)[g].A (fun cc => (sr2lvkpfrmtRs L W)[g].preF
        (if (sr2lvkpfrmtIsPT L W).getD g 0 = 1 then
          (sr2lvkpDat L W η N es word).par.rowN v.val a.val /
            2 ^ ((sr2lvkpGd L W N es).NO +
              s * sr2lvkpRepW L W η N es (fun g => (sr2lvkpDat L W η N es word).C.LA g +
                (sr2lvkpDat L W η N es word).C.LB g) +
              sr2lvkpfrmtPreS L W η N es (fun g => (sr2lvkpDat L W η N es word).C.LA g +
                (sr2lvkpDat L W η N es word).C.LB g) g +
              cc * (sr2lvkpfrmtLcT L W).getD g 0) % 2 ^ ((sr2lvkpfrmtLcT L W).getD g 0)
         else 0) / (sr2lvkpfrmtRs L W)[g].B % (sr2lvkpfrmtRs L W)[g].A)
        (sr2lvkpKk L W η N es g) =
      sr2lakfAcu (sr2lvkpfLoc (sr2lvkpDat L W η N es word).C (sr2lvkpDat L W η N es word).kk
        (sr2lvkpAbu L W)) ((sr2lvkpDat L W η N es word).pts numR numJ nP π)
        (sr2lvkpEnt L W η N es) (v, a) s g := by
  obtain ⟨hA, -, -, eA, -, -⟩ := sr2lvkpfrmt_ok L W η N es word hW hBig hg
  rw [sr2lvkpfrmt_Rs L W η N es word hgR]
  unfold sr2lakfAcu
  refine Eq.trans ?_ (sr2lvkpfrmt_encMod eA (fun c _ => Nat.mod_lt _ hA)).symm
  apply sr2itEncD_congr
  intro c hc
  rw [sr2lvkpfrmt_y L W η N es word v.val a.val hs hg hc]
  rfl

/-- **(B) The `cu` digit.** -/
theorem sr2lvkpfrmt_cu (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (v : Fin numR) (a : Fin nP) {s g : ℕ} (hs : s < sr2lvkpT L W η N es) (hg : g < L.nb)
    (hgR : g < (sr2lvkpfrmtRs L W).length) :
    sr2itEncD (sr2lvkpfrmtRs L W)[g].B (fun cc => (sr2lvkpfrmtRs L W)[g].preF
        (if (sr2lvkpfrmtIsPT L W).getD g 0 = 1 then
          (sr2lvkpDat L W η N es word).par.rowN v.val a.val /
            2 ^ ((sr2lvkpGd L W N es).NO +
              s * sr2lvkpRepW L W η N es (fun g => (sr2lvkpDat L W η N es word).C.LA g +
                (sr2lvkpDat L W η N es word).C.LB g) +
              sr2lvkpfrmtPreS L W η N es (fun g => (sr2lvkpDat L W η N es word).C.LA g +
                (sr2lvkpDat L W η N es word).C.LB g) g +
              cc * (sr2lvkpfrmtLcT L W).getD g 0) % 2 ^ ((sr2lvkpfrmtLcT L W).getD g 0)
         else 0) % (sr2lvkpfrmtRs L W)[g].B)
        (sr2lvkpKk L W η N es g) =
      sr2lakfCu (sr2lvkpfLoc (sr2lvkpDat L W η N es word).C (sr2lvkpDat L W η N es word).kk
        (sr2lvkpAbu L W)) ((sr2lvkpDat L W η N es word).pts numR numJ nP π)
        (sr2lvkpEnt L W η N es) (v, a) s g := by
  obtain ⟨-, hB, -, -, -, eC⟩ := sr2lvkpfrmt_ok L W η N es word hW hBig hg
  rw [sr2lvkpfrmt_Rs L W η N es word hgR]
  unfold sr2lakfCu
  refine Eq.trans ?_ (sr2lvkpfrmt_encMod eC (fun c _ => Nat.mod_lt _ hB)).symm
  apply sr2itEncD_congr
  intro c hc
  rw [sr2lvkpfrmt_y L W η N es word v.val a.val hs hg hc]
  rfl

end Main


section Donor

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)
  (word : ℕ → ℕ)

/-! ## 6. (C): the donor digit -/

/-- **The local key** of a donor at a cell, from the pool entry. -/
theorem sr2lvkpfrmt_key (a : ℕ) {s g c : ℕ} (hg : g < L.nb) :
    sr2lvkpfrnKey ((sr2lvkpfrmtIsPT L W).getD g 0) (a % 2 ^ (sr2lvkpGd L W N es).nK) a
      (sr2lvkpNKr L W η N es + s * sr2lvkpRepW L W η N es (sr2lvkpYc L W) +
        sr2lvkpfrmtPreS L W η N es (sr2lvkpYc L W) g + c * (sr2lvkpfrmtYcT L W).getD g 0)
      ((sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).FF + (sr2lvkpGd L W N es).FO +
        s * sr2lvkpRepW L W η N es (sr2lvkpFc L W) + sr2lvkpfrmtPreS L W η N es (sr2lvkpFc L W) g +
        c * (sr2lvkpfrmtFcT L W).getD g 0)
      ((sr2lvkpfrmtYcT L W).getD g 0) ((sr2lvkpfrmtFcT L W).getD g 0) =
      (sr2lvkpDat L W η N es word).keyN a s g c := by
  rw [sr2lvkpfrmt_IsPT L W hg, sr2lvkpfrmt_YcT L W hg, sr2lvkpfrmt_FcT L W hg]
  cases hP : sr2lvkpIsP L W g
  · have hP' : (sr2lvkpDat L W η N es word).C.isP g = false := hP
    simp [Sr2lvkpfDat.keyN, hP', sr2lvkpfrnKey]
  · have hP' : (sr2lvkpDat L W η N es word).C.isP g = true := hP
    have e1 : (sr2lvkpDat L W η N es word).C.ko s g c = sr2lvkpNKr L W η N es +
        s * sr2lvkpRepW L W η N es (sr2lvkpYc L W) +
        sr2lvkpfrmtPreS L W η N es (sr2lvkpYc L W) g + c * sr2lvkpYc L W g := by
      show sr2lvkpNKr L W η N es + sr2lvkpOff L W η N es (sr2lvkpYc L W) s g c = _
      rw [sr2lvkpfrmt_off]; ring
    have e2 : (sr2lvkpDat L W η N es word).par.nK + (sr2lvkpDat L W η N es word).par.FF +
        (sr2lvkpDat L W η N es word).C.ro s g c =
        (sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).FF + (sr2lvkpGd L W N es).FO +
        s * sr2lvkpRepW L W η N es (sr2lvkpFc L W) + sr2lvkpfrmtPreS L W η N es (sr2lvkpFc L W) g +
        c * sr2lvkpFc L W g := by
      show (sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).FF +
        ((sr2lvkpGd L W N es).FO + sr2lvkpOff L W η N es (sr2lvkpFc L W) s g c) = _
      rw [sr2lvkpfrmt_off]; ring
    simp only [Sr2lvkpfDat.keyN, hP', ite_true, Sr2lvkpfCells.chunk, e1, e2, sr2lvkpfrnKey]
    rfl

/-- **One donor copy digit** is the affine frame's enlarged local middle. -/
theorem sr2lvkpfrmt_abuC {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v : Fin numR)
    (j : Fin numJ) {s g c : ℕ} (hs : s < sr2lvkpT L W η N es) (hg : g < L.nb)
    (hc : c < sr2lvkpKk L W η N es g) (hgR : g < (sr2lvkpfrmtRs L W).length) :
    sr2lvkpfrnV (sr2lvkpfrmtRs L W)[g] ((sr2lvkpfrmtAbT L W).getD g 0)
        ((sr2lvkpfrmtIsPT L W).getD g 0) ((sr2lvkpDat L W η N es word).par.rowN v.val (π j).val)
        ((π j).val % 2 ^ (sr2lvkpGd L W N es).nK) (π j).val
        ((sr2lvkpGd L W N es).NO +
          s * sr2lvkpRepW L W η N es (fun g => (sr2lvkpDat L W η N es word).C.LA g +
            (sr2lvkpDat L W η N es word).C.LB g) +
          sr2lvkpfrmtPreS L W η N es (fun g => (sr2lvkpDat L W η N es word).C.LA g +
            (sr2lvkpDat L W η N es word).C.LB g) g)
        ((sr2lvkpfrmtLcT L W).getD g 0)
        (sr2lvkpNKr L W η N es + s * sr2lvkpRepW L W η N es (sr2lvkpYc L W) +
          sr2lvkpfrmtPreS L W η N es (sr2lvkpYc L W) g)
        ((sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).FF + (sr2lvkpGd L W N es).FO +
          s * sr2lvkpRepW L W η N es (sr2lvkpFc L W) + sr2lvkpfrmtPreS L W η N es (sr2lvkpFc L W) g)
        ((sr2lvkpfrmtYcT L W).getD g 0) ((sr2lvkpfrmtFcT L W).getD g 0) c =
      sr2lakfAbuC (sr2lvkpfLoc (sr2lvkpDat L W η N es word).C (sr2lvkpDat L W η N es word).kk
        (sr2lvkpAbu L W)) ((sr2lvkpDat L W η N es word).pts numR numJ nP π) π v j s g c := by
  rw [sr2lvkpfrmt_Rs L W η N es word hgR, sr2lvkpfrmt_AbT L W hg]
  unfold sr2lvkpfrnV
  rw [sr2lvkpfrmt_key L W η N es word (π j).val hg,
    sr2lvkpfrmt_y L W η N es word v.val (π j).val hs hg hc]
  rfl

/-- **(C) The `abu` digit.** -/
theorem sr2lvkpfrmt_abu (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (v : Fin numR) (j : Fin numJ) {s g : ℕ} (hs : s < sr2lvkpT L W η N es) (hg : g < L.nb)
    (hgR : g < (sr2lvkpfrmtRs L W).length) :
    sr2itEncD ((sr2lvkpfrmtAbT L W).getD g 0)
      (sr2lvkpfrnV (sr2lvkpfrmtRs L W)[g] ((sr2lvkpfrmtAbT L W).getD g 0)
        ((sr2lvkpfrmtIsPT L W).getD g 0) ((sr2lvkpDat L W η N es word).par.rowN v.val (π j).val)
        ((π j).val % 2 ^ (sr2lvkpGd L W N es).nK) (π j).val
        ((sr2lvkpGd L W N es).NO +
          s * sr2lvkpRepW L W η N es (fun g => (sr2lvkpDat L W η N es word).C.LA g +
            (sr2lvkpDat L W η N es word).C.LB g) +
          sr2lvkpfrmtPreS L W η N es (fun g => (sr2lvkpDat L W η N es word).C.LA g +
            (sr2lvkpDat L W η N es word).C.LB g) g)
        ((sr2lvkpfrmtLcT L W).getD g 0)
        (sr2lvkpNKr L W η N es + s * sr2lvkpRepW L W η N es (sr2lvkpYc L W) +
          sr2lvkpfrmtPreS L W η N es (sr2lvkpYc L W) g)
        ((sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).FF + (sr2lvkpGd L W N es).FO +
          s * sr2lvkpRepW L W η N es (sr2lvkpFc L W) + sr2lvkpfrmtPreS L W η N es (sr2lvkpFc L W) g)
        ((sr2lvkpfrmtYcT L W).getD g 0) ((sr2lvkpfrmtFcT L W).getD g 0))
      (sr2lvkpKk L W η N es g) =
      sr2lakfAbu (sr2lvkpfLoc (sr2lvkpDat L W η N es word).C (sr2lvkpDat L W η N es word).kk
        (sr2lvkpAbu L W)) ((sr2lvkpDat L W η N es word).pts numR numJ nP π) π
        (sr2lvkpEnt L W η N es) v j s g := by
  obtain ⟨-, -, hab, -, eB, -⟩ := sr2lvkpfrmt_ok L W η N es word hW hBig hg
  unfold sr2lakfAbu
  refine Eq.trans ?_ (sr2lvkpfrmt_encMod eB (fun c _ => Nat.mod_lt _ hab)).symm
  rw [sr2lvkpfrmt_AbT L W hg]
  apply sr2itEncD_congr
  intro c hc
  have := sr2lvkpfrmt_abuC L W η N es word π v j hs hg hc hgR
  rw [sr2lvkpfrmt_AbT L W hg] at this
  exact this

/-! ## 7. (D): outer bin, row prefix, middle prefix -/

/-- **(D1) The outer bin.** -/
theorem sr2lvkpfrmt_outer {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v : Fin numR)
    (a : Fin nP) :
    (sr2lvkpDat L W η N es word).par.binN v.val a.val +
        2 ^ (sr2lvkpDat L W η N es word).par.NF *
          (nP / 2 ^ ((sr2lvkpDat L W η N es word).par.nK + (sr2lvkpDat L W η N es word).par.FF +
            (sr2lvkpDat L W η N es word).par.FO) + 1) *
        ((sr2lvkpDat L W η N es word).par.rowN v.val a.val /
          2 ^ (sr2lvkpDat L W η N es word).par.NO) =
      ((sr2lvkpDat L W η N es word).pts numR numJ nP π).outer (v, a) :=
  (Sr2lvkpfDat.sr2lvkpfrm_outer _ nP v.val a.val).symm

/-- **(D2) The row prefix.** -/
theorem sr2lvkpfrmt_rpre {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v : Fin numR)
    (a : Fin nP) :
    (sr2lvkpDat L W η N es word).par.rowN v.val a.val % 2 ^ (sr2lvkpGd L W N es).NO =
      ((sr2lvkpDat L W η N es word).pts numR numJ nP π).rpre (v, a) :=
  (Sr2lvkpfDat.sr2lvkpfrm_rpre _ v.val a.val (Nat.le_add_right _ _)).symm

/-- **(D3) The middle prefix.** -/
theorem sr2lvkpfrmt_mpre {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v : Fin numR)
    (j : Fin numJ) :
    j.val / nP + (numJ / nP + 1) *
        ((π j).val / 2 ^ ((sr2lvkpDat L W η N es word).par.nK +
            (sr2lvkpDat L W η N es word).par.FF) % 2 ^ (sr2lvkpGd L W N es).FO +
          2 ^ (sr2lvkpGd L W N es).FO * ((π j).val % 2 ^ sr2lvkpNKr L W η N es)) =
      ((sr2lvkpDat L W η N es word).pts numR numJ nP π).mpre v j := by
  have hK : sr2lvkpNKr L W η N es ≤ (sr2lvkpGd L W N es).nK := Nat.sub_le _ _
  show _ = j.val / nP + (numJ / nP + 1) *
    ((π j).val / 2 ^ ((sr2lvkpDat L W η N es word).par.nK +
        (sr2lvkpDat L W η N es word).par.FF) % 2 ^ (sr2lvkpGd L W N es).FO +
      2 ^ (sr2lvkpGd L W N es).FO *
        ((π j).val % 2 ^ (sr2lvkpGd L W N es).nK % 2 ^ sr2lvkpNKr L W η N es))
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hK)]

end Donor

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
# Projected wFrame: the param-block cells read by the frame writer (`ModSr2LayVisKindProjRamFrMtP`)

Prefix `sr2lvkpfrmt` (file FrMtP). Pure math. With the param block
`Seg μ PB (sr2lvkpRamPar S L W η N es)` (layout in ModSr2LayVisKindProjRamPar):
* `sr2lvkpfrmt_parH`: header cells `3 nK, 5 NF, 6 FF, 7 NOd, 8 FOd, 9 NO, 10 FO, 11 nKr, 12 t,
  18/19/20 RepW of (LA+LB, fc, yc)`;
* `sr2lvkpfrmt_parG`: group cells `39/40/41/42 + 16 g` = `kk g`, `preS (LA+LB) g`, `preS fc g`,
  `preS yc g`;
* `sr2lvkpfrmt_par`: both.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

section Par

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ} {N : ℕ}
  {es : List ℕ} {μ : ℕ → ℤ} {PB : ℕ}

theorem sr2lvkpfrmt_hdrAt (h : Seg μ PB (sr2lvkpRamPar S L W η N es)) {i : ℕ} (hi : i < 32) :
    μ (PB + i) = (sr2lvkprpHdr S L W η N es).getD i 0 := by
  rw [sr2lvkpRamPar_get h (by unfold sr2lvkprpNp; omega), sr2lvkprpF_hdr S L W η N es hi]

theorem sr2lvkpfrmt_grpAt (h : Seg μ PB (sr2lvkpRamPar S L W η N es)) {g r : ℕ} (hg : g < L.nb)
    (hr : r < 16) : μ (PB + (32 + 16 * g + r)) = (sr2lvkprpGrp L W η N es g).getD r 0 := by
  have hi : sr2lvkprpOffG g r < sr2lvkprpNp L.nb := by
    unfold sr2lvkprpOffG sr2lvkprpNp; omega
  rw [← sr2lvkprpF_grp S L W η N es g r hr, ← sr2lvkpRamPar_get h hi]
  rfl

theorem sr2lvkpfrmt_grp_get {g : ℕ} (hg : g < L.nb) :
    (sr2lvkprpGrp L W η N es g).getD 7 0 = (sr2lvkpKk L W η N es g : ℤ) ∧
    (sr2lvkprpGrp L W η N es g).getD 8 0 =
      (sr2lvkpfrmtPreS L W η N es (fun g => (sr2lvkpLAB L W g).1 + (sr2lvkpLAB L W g).2.1) g : ℤ) ∧
    (sr2lvkprpGrp L W η N es g).getD 9 0 = (sr2lvkpfrmtPreS L W η N es (sr2lvkpFc L W) g : ℤ) ∧
    (sr2lvkprpGrp L W η N es g).getD 10 0 = (sr2lvkpfrmtPreS L W η N es (sr2lvkpYc L W) g : ℤ) := by
  simp only [sr2lvkprpGrp, hg, dite_true]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **The header cells** read by the frame writer. -/
theorem sr2lvkpfrmt_parH (h : Seg μ PB (sr2lvkpRamPar S L W η N es)) (word : ℕ → ℕ) :
    μ (PB + 3) = ((sr2lvkpGd L W N es).nK : ℤ) ∧
    μ (PB + 5) = ((sr2lvkpGd L W N es).NF : ℤ) ∧
    μ (PB + 6) = ((sr2lvkpGd L W N es).FF : ℤ) ∧
    μ (PB + 7) = ((sr2lvkpGd L W N es).NO : ℤ) ∧
    μ (PB + 8) = ((sr2lvkpGd L W N es).FO : ℤ) ∧
    μ (PB + 9) = ((sr2lvkpDat L W η N es word).par.NO : ℤ) ∧
    μ (PB + 10) = ((sr2lvkpDat L W η N es word).par.FO : ℤ) ∧
    μ (PB + 11) = (sr2lvkpNKr L W η N es : ℤ) ∧
    μ (PB + 12) = (sr2lvkpT L W η N es : ℤ) ∧
    μ (PB + 18) = (sr2lvkpRepW L W η N es
      (fun g => (sr2lvkpDat L W η N es word).C.LA g + (sr2lvkpDat L W η N es word).C.LB g) : ℤ) ∧
    μ (PB + 19) = (sr2lvkpRepW L W η N es (sr2lvkpFc L W) : ℤ) ∧
    μ (PB + 20) = (sr2lvkpRepW L W η N es (sr2lvkpYc L W) : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [sr2lvkpfrmt_hdrAt h (by norm_num)]; rfl)

/-- **The group cells** of group `g` read by the frame writer. -/
theorem sr2lvkpfrmt_parG (h : Seg μ PB (sr2lvkpRamPar S L W η N es)) (word : ℕ → ℕ) {g : ℕ}
    (hg : g < L.nb) :
    μ (PB + 39 + 16 * g) = (sr2lvkpKk L W η N es g : ℤ) ∧
    μ (PB + 40 + 16 * g) = (sr2lvkpfrmtPreS L W η N es
      (fun g => (sr2lvkpDat L W η N es word).C.LA g + (sr2lvkpDat L W η N es word).C.LB g) g : ℤ) ∧
    μ (PB + 41 + 16 * g) = (sr2lvkpfrmtPreS L W η N es (sr2lvkpFc L W) g : ℤ) ∧
    μ (PB + 42 + 16 * g) = (sr2lvkpfrmtPreS L W η N es (sr2lvkpYc L W) g : ℤ) := by
  obtain ⟨e7, e8, e9, e10⟩ := sr2lvkpfrmt_grp_get (η := η) (N := N) (es := es) hg
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show PB + 39 + 16 * g = PB + (32 + 16 * g + 7) by omega,
      sr2lvkpfrmt_grpAt h hg (by norm_num), e7]
  · rw [show PB + 40 + 16 * g = PB + (32 + 16 * g + 8) by omega,
      sr2lvkpfrmt_grpAt h hg (by norm_num), e8]
    rfl
  · rw [show PB + 41 + 16 * g = PB + (32 + 16 * g + 9) by omega,
      sr2lvkpfrmt_grpAt h hg (by norm_num), e9]
  · rw [show PB + 42 + 16 * g = PB + (32 + 16 * g + 10) by omega,
      sr2lvkpfrmt_grpAt h hg (by norm_num), e10]

/-- **The param-block cells** read by the frame writer (header and every group). -/
theorem sr2lvkpfrmt_par (h : Seg μ PB (sr2lvkpRamPar S L W η N es)) (word : ℕ → ℕ) :
    (μ (PB + 3) = ((sr2lvkpGd L W N es).nK : ℤ) ∧
    μ (PB + 5) = ((sr2lvkpGd L W N es).NF : ℤ) ∧
    μ (PB + 6) = ((sr2lvkpGd L W N es).FF : ℤ) ∧
    μ (PB + 7) = ((sr2lvkpGd L W N es).NO : ℤ) ∧
    μ (PB + 8) = ((sr2lvkpGd L W N es).FO : ℤ) ∧
    μ (PB + 9) = ((sr2lvkpDat L W η N es word).par.NO : ℤ) ∧
    μ (PB + 10) = ((sr2lvkpDat L W η N es word).par.FO : ℤ) ∧
    μ (PB + 11) = (sr2lvkpNKr L W η N es : ℤ) ∧
    μ (PB + 12) = (sr2lvkpT L W η N es : ℤ) ∧
    μ (PB + 18) = (sr2lvkpRepW L W η N es
      (fun g => (sr2lvkpDat L W η N es word).C.LA g + (sr2lvkpDat L W η N es word).C.LB g) : ℤ) ∧
    μ (PB + 19) = (sr2lvkpRepW L W η N es (sr2lvkpFc L W) : ℤ) ∧
    μ (PB + 20) = (sr2lvkpRepW L W η N es (sr2lvkpYc L W) : ℤ)) ∧
    ∀ g < L.nb,
      μ (PB + 39 + 16 * g) = (sr2lvkpKk L W η N es g : ℤ) ∧
      μ (PB + 40 + 16 * g) = (sr2lvkpfrmtPreS L W η N es
        (fun g => (sr2lvkpDat L W η N es word).C.LA g + (sr2lvkpDat L W η N es word).C.LB g) g :
          ℤ) ∧
      μ (PB + 41 + 16 * g) = (sr2lvkpfrmtPreS L W η N es (sr2lvkpFc L W) g : ℤ) ∧
      μ (PB + 42 + 16 * g) = (sr2lvkpfrmtPreS L W η N es (sr2lvkpYc L W) g : ℤ) :=
  ⟨sr2lvkpfrmt_parH h word, fun _ hg => sr2lvkpfrmt_parG h word hg⟩

end Par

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
# Projected wFrame: the writer header fill (`ModSr2LayVisKindProjRamFrHdM`)

Prefix `sr2lvkpfrhd`. `sr2lvkpfrhd_meets`: the FrX fill (`sr2lakrfx_meets`, `n = 8`, `OUT = HD`,
`CTX` the record pointer) with the expression `sr2lvkpfrhdHdE` writes
`HD[i] = [ie, F.t, F.nBin, F.nRow, F.nMid, F.nCls, F.nOut, |F.Φ|][i]` (`sr2lvkpfrhdH`) for the
projected frame `F = sr2lvkpFrameOf … π φ` and `ie = sr2lvkprpIe` (param cell 13).
Record: `CTX + 2 = PAR` (with `Seg μ PAR (sr2lvkpRamPar …)`), `+ 5 nP`, `+ 7 numJ`, `+ 8 numR`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- The eight header numbers of a frame. -/
def sr2lvkpfrhdH {numR numJ nP : ℕ} (F : Sr2lcFrame numR numJ nP) (ie : ℕ) : List ℕ :=
  [ie, F.t, F.nBin, F.nRow, F.nMid, F.nCls, F.nOut, F.Φ.length]

section Inst

variable (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
  (es : List ℕ)

/-- The cell values of the instance. -/
noncomputable def sr2lvkpfrhdInst (PAR nP numJ numR : ℕ) : Sr2lvkpfrhdIn where
  PAR := PAR
  nP := nP
  numJ := numJ
  numR := numR
  nK := (sr2lvkpGd L W N es).nK
  NF := (sr2lvkpGd L W N es).NF
  FF := (sr2lvkpGd L W N es).FF
  NOd := (sr2lvkpGd L W N es).NO
  FOd := (sr2lvkpGd L W N es).FO
  NO := (sr2lvkpPar L W η N es fun _ => 0).NO
  FO := (sr2lvkpPar L W η N es fun _ => 0).FO
  nKr := sr2lvkpNKr L W η N es
  t := sr2lvkpT L W η N es
  ie := sr2lvkprpIe L W η N es

/-- The header expression of the instance. -/
noncomputable def sr2lvkpfrhdHdI : Sr2lnkrexE :=
  sr2lvkpfrhdHdE (sr2lvkpfrqR L W) L.nb (sr2lvkpfrhdET L W 0) (sr2lvkpfrhdET L W 1)
    (sr2lvkpfrhdET L W 2) (sr2lvkpfrqLT L W)

/-- The word bound of the instance. -/
noncomputable def sr2lvkpfrhdWBI (PAR nP numJ numR CTX : ℕ) : ℕ :=
  (sr2lvkpfrhdInst L W η N es PAR nP numJ numR).wb (sr2lvkpfrqKey L W η N es) (sr2lvkpfrqR L W)
    L.nb (sr2lvkpfrhdET L W 0) (sr2lvkpfrhdET L W 1) (sr2lvkpfrhdET L W 2) (sr2lvkpfrqLT L W) CTX

/-- The expression time of the instance. -/
noncomputable def sr2lvkpfrhdTI (PAR nP numJ numR : ℕ) : ℕ :=
  (sr2lvkpfrhdInst L W η N es PAR nP numJ numR).tm (sr2lvkpfrqKey L W η N es) L.nb
    (sr2lvkpfrhdET L W 0) (sr2lvkpfrhdET L W 1) (sr2lvkpfrhdET L W 2) (sr2lvkpfrqLT L W)

/-- **The values are the frame's header.** -/
theorem sr2lvkpfrhd_vals {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) (PAR : ℕ) :
    (sr2lvkpfrhdInst L W η N es PAR nP numJ numR).vals (sr2lvkpfrqKey L W η N es)
        (sr2lvkpfrhdET L W 0) (sr2lvkpfrhdET L W 1) (sr2lvkpfrhdET L W 2) (sr2lvkpfrqLT L W) =
      sr2lvkpfrhdH (sr2lvkpFrameOf L W η N es (numR := numR) π φ) (sr2lvkprpIe L W η N es) := by
  unfold sr2lvkpfrhdH
  rw [sr2lvkpfrhd_nBin, sr2lvkpfrhd_nRow, sr2lvkpfrhd_nMid, sr2lvkpfrhd_phiLen,
    sr2lvkpfrhd_nOut L W η N es π φ (fun _ => 0)]
  rfl

variable {S L W η N es}

/-- The cells in `μ`. -/
theorem sr2lvkpfrhd_cells {μ : ℕ → ℤ} {CTX PAR nP numJ numR : ℕ}
    (hPar : Seg μ PAR (sr2lvkpRamPar S L W η N es)) (hc2 : μ (CTX + 2) = PAR)
    (hc5 : μ (CTX + 5) = nP) (hc7 : μ (CTX + 7) = numJ) (hc8 : μ (CTX + 8) = numR) :
    (sr2lvkpfrhdInst L W η N es PAR nP numJ numR).Cells μ CTX L.nb (sr2lvkpKk L W η N es) := by
  obtain ⟨p3, p5, p6, p7, p8, p9, p10, p11, p12, -, -, -⟩ := sr2lvkpfrmt_parH hPar (fun _ => 0)
  have p13 : μ (PAR + 13) = (sr2lvkprpIe L W η N es : ℤ) := by
    rw [sr2lvkpfrmt_hdrAt hPar (by norm_num)]; rfl
  exact ⟨hc2, hc5, hc7, hc8, p3, p5, p6, p7, p8, p9, p10, p11, p12, p13,
    fun g hg => (sr2lvkpfrmt_parG hPar (fun _ => 0) hg).1⟩

theorem sr2lvkpfrhd_cells_ag {μ ν : ℕ → ℤ} {I : Sr2lvkpfrhdIn} {CTX nb : ℕ} {kk : ℕ → ℕ}
    (h : I.Cells μ CTX nb kk)
    (hag : ∀ a, (CTX ≤ a ∧ a < CTX + 9) ∨ (I.PAR ≤ a ∧ a < I.PAR + 32 + 16 * nb) → ν a = μ a) :
    I.Cells ν CTX nb kk := by
  obtain ⟨c2, c5, c7, c8, p3, p5, p6, p7, p8, p9, p10, p11, p12, p13, hkk⟩ := h
  have hC : ∀ k < 9, ν (CTX + k) = μ (CTX + k) := fun k hk => hag _ (Or.inl ⟨by omega, by omega⟩)
  have hP : ∀ k < 14, ν (I.PAR + k) = μ (I.PAR + k) := fun k hk =>
    hag _ (Or.inr ⟨by omega, by omega⟩)
  refine ⟨(hC 2 (by omega)).trans c2, (hC 5 (by omega)).trans c5, (hC 7 (by omega)).trans c7,
    (hC 8 (by omega)).trans c8, (hP 3 (by omega)).trans p3, (hP 5 (by omega)).trans p5,
    (hP 6 (by omega)).trans p6, (hP 7 (by omega)).trans p7, (hP 8 (by omega)).trans p8,
    (hP 9 (by omega)).trans p9, (hP 10 (by omega)).trans p10, (hP 11 (by omega)).trans p11,
    (hP 12 (by omega)).trans p12, (hP 13 (by omega)).trans p13, fun g hg => ?_⟩
  rw [hag _ (Or.inr ⟨by omega, by omega⟩)]; exact hkk g hg

set_option maxHeartbeats 4000000 in
/-- **The header fill**: writes the eight header numbers of the projected frame at `HD`. -/
theorem sr2lvkpfrhd_meets {lim : Limits} {P : Program} {p iE iDiv iPow iLog d Dd : ℕ}
    (hp : P[p]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lvkpfrhdHdI L W)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    {μ : ℕ → ℤ} {HD PBx CTX PAR : ℕ}
    (hPar : Seg μ PAR (sr2lvkpRamPar S L W η N es)) (hc2 : μ (CTX + 2) = PAR)
    (hc5 : μ (CTX + 5) = nP) (hc7 : μ (CTX + 7) = numJ) (hc8 : μ (CTX + 8) = numR)
    (hnP : 1 ≤ nP)
    (hCH : CTX + 9 ≤ HD ∨ HD + 8 ≤ CTX) (hPH : PAR + sr2lvkprpNp L.nb ≤ HD ∨ HD + 8 ≤ PAR)
    (hC : CTX + 9 ≤ PBx) (hPP : PAR + 39 + 16 * L.nb < PBx) (hOP : HD + 8 ≤ PBx)
    (hD : 5 + sr2lnkrexDep (sr2lvkpfrhdHdI L W) ≤ Dd)
    (hsp : PBx + Dd ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hW : ((sr2lvkpfrhdWBI L W η N es PAR nP numJ numR PBx : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(8 : ℤ), (HD : ℤ), (PBx : ℤ), (CTX : ℤ)] μ
      (sr2lakrfxT 8 (sr2lvkpfrhdTI L W η N es PAR nP numJ numR))
      (fun _ μ' => (∀ i < 8, μ' (HD + i) =
          ((sr2lvkpfrhdH (sr2lvkpFrameOf L W η N es (numR := numR) π φ)
            (sr2lvkprpIe L W η N es)).getD i 0 : ℤ)) ∧
        ∀ a < PBx, (a < HD ∨ HD + 8 ≤ a) → μ' a = μ a) := by
  have hcells := sr2lvkpfrhd_cells (L := L) (W := W) (η := η) (N := N) (es := es) hPar hc2 hc5
    hc7 hc8
  have hCw : (CTX : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (show CTX ≤ sr2lvkpfrhdWBI L W η N es PAR nP numJ numR PBx by
      unfold sr2lvkpfrhdWBI Sr2lvkpfrhdIn.wb; omega)) hW
  have hNp : sr2lvkprpNp L.nb = 32 + 16 * L.nb := rfl
  have M := sr2lakrfx_meets (lim := lim) (P := P) (d := d) (D := Dd) (μ := μ) (n := 8)
    (OUT := HD) (PB := PBx) (CTX := CTX) (tE := sr2lvkpfrhdTI L W η N es PAR nP numJ numR)
    (f := fun i => ((sr2lvkpfrhdInst L W η N es PAR nP numJ numR).vals
      (sr2lvkpfrqKey L W η N es) (sr2lvkpfrhdET L W 0) (sr2lvkpfrhdET L W 1)
      (sr2lvkpfrhdET L W 2) (sr2lvkpfrqLT L W)).getD i 0)
    hp hE hdiv hpow hlog hOP hD hsp hsw hCw hd
    (fun i hi ν hag => by
      have hc' := sr2lvkpfrhd_cells_ag hcells (ν := ν) fun a ha => by
        rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hag a (by omega) (by omega)
        · have e : (sr2lvkpfrhdInst L W η N es PAR nP numJ numR).PAR = PAR := rfl
          rw [e] at h1 h2
          exact hag a (by omega) (by omega)
      exact sr2lvkpfrhd_hdE (W := lim.word) (S := lim.space) (PB := PBx) (D := Dd) (ν := ν)
        (sr2lvkpfrhdInst L W η N es PAR nP numJ numR) (n := 8) (OUT := HD) (CTX := CTX) (i := i)
        (R := sr2lvkpfrqR L W) (nb := L.nb) (kk := sr2lvkpKk L W η N es)
        (sr2lvkpfrhdET L W 0) (sr2lvkpfrhdET L W 1) (sr2lvkpfrhdET L W 2) (sr2lvkpfrqLT L W) hi
        (fun g _ => sr2lvkpfrq_kk_lt L W η N es g) (by omega) hC hPP hnP hc' hW)
  refine sr2lvkpfrh_post M le_rfl fun _ μ' ⟨h1, h2⟩ => ⟨fun i hi => ?_, h2⟩
  rw [h1 i hi, sr2lvkpfrhd_vals L W η N es π φ PAR]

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
# Projected wFrame core, Proc C at the instance: the point tables match the frame (`ModSr2LayVisKindProjRamFrCcM`)

Prefix `sr2lvkpfrccm`. Pure math. The values of the OUTER/DIGA (bin), RPRE/DIGC (row) and PCL
stages at the projected instance (`word` the tag words), as named functions
`sr2lvkpfrccmOA/DA/OC/DC/PC`, and the matching facts of Proc D (`sr2lvkpfrcd_meets`):
* `sr2lvkpfrccm_hmA`: `sr2lnkfEnc (sr2lnkfA ent) t (OA v a 0) (DA v a (s·nb + g)) = F.bin`;
* `sr2lvkpfrccm_hmC`: the same for `C` and `F.row`;
at `F = sr2lvkpFrameOf L W η N es π φ` (`word = sr2lvkpWord φ`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Two codes agree if their prefixes and their digits (`s < t`, `g < |bs|`) agree. -/
theorem sr2lvkpfrccm_enc_congr {bs : List ℕ} {t pre pre' : ℕ} {dig dig' : ℕ → ℕ → ℕ}
    (hp : pre = pre') (hd : ∀ s < t, ∀ g < bs.length, dig s g = dig' s g) :
    sr2lnkfEnc bs t pre dig = sr2lnkfEnc bs t pre' dig' := by
  subst hp
  unfold sr2lnkfEnc sr2lnkfLow
  congr 1
  exact sr2itEncD_congr fun s hs => sr2itEncS_congr bs (hd s hs)

theorem sr2lvkpfrccm_ci {s g nb : ℕ} (hg : g < nb) : (s * nb + g) % nb = g ∧ (s * nb + g) / nb = s := by
  have hnb : 0 < nb := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg]
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnb, Nat.div_eq_of_lt hg, zero_add]

/-- The pool as a function on `ℕ`. -/
def sr2lvkpfrccmPool {numJ nP : ℕ} (π : Fin numJ → Fin nP) (j : ℕ) : ℕ :=
  if h : j < numJ then (π ⟨j, h⟩).val else 0

theorem sr2lvkpfrccm_pool {numJ nP : ℕ} (π : Fin numJ → Fin nP) (j : Fin numJ) :
    sr2lvkpfrccmPool π j.val = (π j).val := by
  simp [sr2lvkpfrccmPool, j.isLt]

theorem sr2lvkpfrccm_pool_lt {numJ nP : ℕ} (π : Fin numJ → Fin nP) {j : ℕ} (hj : j < numJ) :
    sr2lvkpfrccmPool π j < nP := by
  simp only [sr2lvkpfrccmPool, hj, dite_true]; exact (π _).isLt

section Inst

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)
  (word : ℕ → ℕ)

/-- The row-word bit offset per repetition (`PAR[18]`). -/
noncomputable abbrev sr2lvkpfrccmRW : ℕ :=
  sr2lvkpRepW L W η N es
    (fun g => (sr2lvkpDat L W η N es word).C.LA g + (sr2lvkpDat L W η N es word).C.LB g)

/-- The group bit offsets (`PAR[40 + 16 g]`). -/
noncomputable abbrev sr2lvkpfrccmPg : ℕ → ℕ :=
  sr2lvkpfrmtPreS L W η N es
    (fun g => (sr2lvkpDat L W η N es word).C.LA g + (sr2lvkpDat L W η N es word).C.LB g)

/-- OUTER at the instance. -/
noncomputable def sr2lvkpfrccmOA (nP l₁ l₂ _c : ℕ) : ℕ :=
  (sr2lvkpDat L W η N es word).par.binN l₁ l₂ +
    2 ^ (sr2lvkpGd L W N es).NF * (nP / 2 ^ ((sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).FF +
      (sr2lvkpDat L W η N es word).par.FO) + 1) *
    ((sr2lvkpDat L W η N es word).par.rowN l₁ l₂ / 2 ^ (sr2lvkpDat L W η N es word).par.NO)

/-- DIGA at the instance. -/
noncomputable def sr2lvkpfrccmDA (l₁ l₂ c : ℕ) : ℕ :=
  sr2lvkpfrtAcuV (sr2lvkpfrmtRs L W) (sr2lvkpfrmtLcT L W) (sr2lvkpfrmtIsPT L W) L.nb
    (sr2lvkpGd L W N es).NO (sr2lvkpfrccmRW L W η N es word) (sr2lvkpfrccmPg L W η N es word)
    (sr2lvkpKk L W η N es) ((sr2lvkpDat L W η N es word).par.rowN l₁ l₂) c

/-- RPRE at the instance. -/
noncomputable def sr2lvkpfrccmOC (l₁ l₂ _c : ℕ) : ℕ :=
  (sr2lvkpDat L W η N es word).par.rowN l₁ l₂ % 2 ^ (sr2lvkpGd L W N es).NO

/-- DIGC at the instance. -/
noncomputable def sr2lvkpfrccmDC (l₁ l₂ c : ℕ) : ℕ :=
  sr2lvkpfrtCuV (sr2lvkpfrmtRs L W) (sr2lvkpfrmtLcT L W) (sr2lvkpfrmtIsPT L W) L.nb
    (sr2lvkpGd L W N es).NO (sr2lvkpfrccmRW L W η N es word) (sr2lvkpfrccmPg L W η N es word)
    (sr2lvkpKk L W η N es) ((sr2lvkpDat L W η N es word).par.rowN l₁ l₂) c

/-- MPRE at the instance. -/
noncomputable def sr2lvkpfrccmOB {numJ nP : ℕ} (π : Fin numJ → Fin nP) (_l₁ l₂ _c : ℕ) : ℕ :=
  l₂ / nP + (numJ / nP + 1) * (sr2lvkpfrccmPool π l₂ / 2 ^ ((sr2lvkpGd L W N es).nK +
    (sr2lvkpGd L W N es).FF) % 2 ^ (sr2lvkpGd L W N es).FO +
    2 ^ (sr2lvkpGd L W N es).FO * (sr2lvkpfrccmPool π l₂ % 2 ^ sr2lvkpNKr L W η N es))

/-- PCL. -/
def sr2lvkpfrccmPC (nP l₁ l₂ _c : ℕ) : ℕ := l₁ * nP + l₂

end Inst

section Match

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lvkpfrccm_lenA : (sr2lnkfA (sr2lvkpEnt L W η N es)).length = L.nb := by
  rw [sr2lnkf_lenA, sr2lvkpl_us_len]

theorem sr2lvkpfrccm_lenB : (sr2lnkfB (sr2lvkpEnt L W η N es)).length = L.nb := by
  rw [sr2lnkf_lenB, sr2lvkpl_us_len]

theorem sr2lvkpfrccm_lenC : (sr2lnkfC (sr2lvkpEnt L W η N es)).length = L.nb := by
  rw [sr2lnkf_lenC, sr2lvkpl_us_len]

/-- **Matching, bins.** -/
theorem sr2lvkpfrccm_hmA (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (v : Fin numR) (a : Fin nP) :
    sr2lnkfEnc (sr2lnkfA (sr2lvkpEnt L W η N es)) (sr2lvkpT L W η N es)
      (sr2lvkpfrccmOA L W η N es (sr2lvkpWord L W η N es φ) nP v a 0)
      (fun s g => sr2lvkpfrccmDA L W η N es (sr2lvkpWord L W η N es φ) v a (s * L.nb + g)) =
      ((sr2lvkpFrameOf L W η N es π φ).bin (v, a)).val := by
  refine sr2lvkpfrccm_enc_congr (sr2lvkpfrmt_outer L W η N es _ π v a) ?_
  intro s hs g hg
  rw [sr2lvkpfrccm_lenA] at hg
  have hgR : g < (sr2lvkpfrmtRs L W).length := by rw [sr2lvkpfrmt_Rs_len]; exact hg
  obtain ⟨e1, e2⟩ := sr2lvkpfrccm_ci (s := s) hg
  have := sr2lvkpfrmt_acu L W η N es (sr2lvkpWord L W η N es φ) hW hBig π v a hs hg hgR
  unfold sr2lvkpfrccmDA sr2lvkpfrtAcuV sr2lvkpfrtY
  simp only [e1, e2, hgR, ↓reduceDIte]
  exact this

/-- **Matching, rows.** -/
theorem sr2lvkpfrccm_hmC (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (v : Fin numR) (a : Fin nP) :
    sr2lnkfEnc (sr2lnkfC (sr2lvkpEnt L W η N es)) (sr2lvkpT L W η N es)
      (sr2lvkpfrccmOC L W η N es (sr2lvkpWord L W η N es φ) v a 0)
      (fun s g => sr2lvkpfrccmDC L W η N es (sr2lvkpWord L W η N es φ) v a (s * L.nb + g)) =
      ((sr2lvkpFrameOf L W η N es π φ).row (v, a)).val := by
  refine sr2lvkpfrccm_enc_congr (sr2lvkpfrmt_rpre L W η N es _ π v a) ?_
  intro s hs g hg
  rw [sr2lvkpfrccm_lenC] at hg
  have hgR : g < (sr2lvkpfrmtRs L W).length := by rw [sr2lvkpfrmt_Rs_len]; exact hg
  obtain ⟨e1, e2⟩ := sr2lvkpfrccm_ci (s := s) hg
  have := sr2lvkpfrmt_cu L W η N es (sr2lvkpWord L W η N es φ) hW hBig π v a hs hg hgR
  unfold sr2lvkpfrccmDC sr2lvkpfrtCuV sr2lvkpfrtY
  simp only [e1, e2, hgR, ↓reduceDIte]
  exact this


end Match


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
# Projected wFrame core, Proc C at the instance: bounds, inputs and layout (`ModSr2LayVisKindProjRamFrCcB`)

Prefix `sr2lvkpfrccb`. The named constants of the seven stages at the projected instance:
* `sr2lvkpfrccbM` (table bound `M`), `sr2lvkpfrccbKB` (bit offsets), `sr2lvkpfrccbX`
  (rows, bins and pool entries), `sr2lvkpfrccbPA` (group radices), with their lemmas;
* the inputs `Sr2lvkpfrccbIn` (param block, record `CTX[2..8)`, BIN/ROW/POOL tables) and the
  layout `Sr2lvkpfrccbLay`, and the transfer `sr2lvkpfrccb_in_of` to memories agreeing on
  `Sr2lvkpfrccU`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

section Bounds

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The table bound `M` (records and the five constant tables). -/
noncomputable def sr2lvkpfrccbM : ℕ :=
  sr2lkrfrM (sr2lvkpfrmtRs L W) + (sr2lvkpfrmtLcT L W).sum + (sr2lvkpfrmtIsPT L W).sum +
    (sr2lvkpfrmtAbT L W).sum + (sr2lvkpfrmtYcT L W).sum + (sr2lvkpfrmtFcT L W).sum + L.nb

theorem sr2lvkpfrccb_M :
    sr2lkrfrM (sr2lvkpfrmtRs L W) ≤ sr2lvkpfrccbM L W ∧
    ∀ l ∈ [sr2lvkpfrmtLcT L W, sr2lvkpfrmtIsPT L W, sr2lvkpfrmtAbT L W, sr2lvkpfrmtYcT L W,
      sr2lvkpfrmtFcT L W], (∀ y ∈ l, y ≤ sr2lvkpfrccbM L W) ∧ l.length ≤ sr2lvkpfrccbM L W := by
  refine ⟨by unfold sr2lvkpfrccbM; omega, ?_⟩
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  have hL : l.length = L.nb := by
    rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp [sr2lvkpfrmtLcT, sr2lvkpfrmtIsPT,
      sr2lvkpfrmtAbT, sr2lvkpfrmtYcT, sr2lvkpfrmtFcT]
  have hs : l.sum ≤ sr2lvkpfrccbM L W := by
    unfold sr2lvkpfrccbM; rcases hl with rfl | rfl | rfl | rfl | rfl <;> omega
  exact ⟨fun y hy => (List.le_sum_of_mem hy).trans hs, by
    rw [hL]; unfold sr2lvkpfrccbM; omega⟩

/-- `Σ_g kk g · x g`. -/
noncomputable def sr2lvkpfrccbQ (x : ℕ → ℕ) : ℕ :=
  ∑ g ∈ range L.nb, sr2lvkpKk L W η N es g * x g

theorem sr2lvkpfrccb_preS_le (x : ℕ → ℕ) {g : ℕ} (hg : g < L.nb) :
    sr2lvkpfrmtPreS L W η N es x g + sr2lvkpKk L W η N es g * x g ≤
      sr2lvkpfrccbQ L W η N es x := by
  unfold sr2lvkpfrmtPreS sr2lvkpfrccbQ
  have h1 : ∑ g' ∈ range g, (if sr2lvkpIsP L W g' then sr2lvkpKk L W η N es g' * x g' else 0) ≤
      ∑ g' ∈ range g, sr2lvkpKk L W η N es g' * x g' :=
    Finset.sum_le_sum fun i _ => by split_ifs <;> omega
  have h2 : ∑ g' ∈ range (g + 1), sr2lvkpKk L W η N es g' * x g' ≤
      ∑ g' ∈ range L.nb, sr2lvkpKk L W η N es g' * x g' :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  calc _ ≤ ∑ g' ∈ range g, sr2lvkpKk L W η N es g' * x g' + sr2lvkpKk L W η N es g * x g :=
        Nat.add_le_add_right h1 _
    _ = ∑ g' ∈ range (g + 1), sr2lvkpKk L W η N es g' * x g' := (Finset.sum_range_succ _ _).symm
    _ ≤ _ := h2

theorem sr2lvkpfrccb_repW_le (x : ℕ → ℕ) :
    sr2lvkpRepW L W η N es x ≤ sr2lvkpfrccbQ L W η N es x := by
  unfold sr2lvkpRepW sr2lvkpfrccbQ
  exact Finset.sum_le_sum fun i _ => by split_ifs <;> omega

/-- The bit-offset bound `KB`. -/
noncomputable def sr2lvkpfrccbKB : ℕ :=
  (sr2lvkpGd L W N es).NO + sr2lvkpNKr L W η N es + (sr2lvkpGd L W N es).nK +
    (sr2lvkpGd L W N es).FF + (sr2lvkpGd L W N es).FO +
    (sr2lvkpT L W η N es + 1) * (sr2lvkpfrccbQ L W η N es
        (fun g => (sr2lvkpCellsOf L W η N es).LA g + (sr2lvkpCellsOf L W η N es).LB g) +
      sr2lvkpfrccbQ L W η N es (sr2lvkpFc L W) + sr2lvkpfrccbQ L W η N es (sr2lvkpYc L W)) +
    ∑ g ∈ range L.nb, sr2lvkpKk L W η N es g

theorem sr2lvkpfrccb_sQ {s t RW Q : ℕ} (hs : s < t) (hRW : RW ≤ Q) : s * RW ≤ t * Q :=
  Nat.mul_le_mul (by omega) hRW

/-- **The bit offsets** of the three digit stages are below `KB`. -/
theorem sr2lvkpfrccb_KB (word : ℕ → ℕ) :
    (∀ s < sr2lvkpT L W η N es, ∀ g < L.nb, (sr2lvkpGd L W N es).NO +
      s * sr2lvkpfrccmRW L W η N es word + sr2lvkpfrccmPg L W η N es word g +
      sr2lvkpKk L W η N es g * (sr2lvkpfrmtLcT L W).getD g 0 ≤ sr2lvkpfrccbKB L W η N es) ∧
    (∀ s < sr2lvkpT L W η N es, ∀ g < L.nb, sr2lvkpNKr L W η N es +
      s * sr2lvkpRepW L W η N es (sr2lvkpYc L W) + sr2lvkpfrmtPreS L W η N es (sr2lvkpYc L W) g +
      sr2lvkpKk L W η N es g * (sr2lvkpfrmtYcT L W).getD g 0 ≤ sr2lvkpfrccbKB L W η N es) ∧
    (∀ s < sr2lvkpT L W η N es, ∀ g < L.nb, (sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).FF +
      (sr2lvkpGd L W N es).FO + s * sr2lvkpRepW L W η N es (sr2lvkpFc L W) +
      sr2lvkpfrmtPreS L W η N es (sr2lvkpFc L W) g +
      sr2lvkpKk L W η N es g * (sr2lvkpfrmtFcT L W).getD g 0 ≤ sr2lvkpfrccbKB L W η N es) ∧
    (∀ g < L.nb, sr2lvkpKk L W η N es g ≤ sr2lvkpfrccbKB L W η N es) ∧
    (sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).FF + (sr2lvkpGd L W N es).FO ≤
      sr2lvkpfrccbKB L W η N es ∧
    sr2lvkpNKr L W η N es ≤ sr2lvkpfrccbKB L W η N es := by
  set x1 : ℕ → ℕ := fun g => (sr2lvkpCellsOf L W η N es).LA g + (sr2lvkpCellsOf L W η N es).LB g
    with hx1
  have eRW : sr2lvkpfrccmRW L W η N es word = sr2lvkpRepW L W η N es x1 := rfl
  have ePg : sr2lvkpfrccmPg L W η N es word = sr2lvkpfrmtPreS L W η N es x1 := rfl
  obtain ⟨Q1, hQ1⟩ : ∃ q, q = sr2lvkpfrccbQ L W η N es x1 := ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ q, q = sr2lvkpfrccbQ L W η N es (sr2lvkpFc L W) := ⟨_, rfl⟩
  obtain ⟨Q3, hQ3⟩ : ∃ q, q = sr2lvkpfrccbQ L W η N es (sr2lvkpYc L W) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ q, q = sr2lvkpT L W η N es := ⟨_, rfl⟩
  have eKB : sr2lvkpfrccbKB L W η N es = (sr2lvkpGd L W N es).NO + sr2lvkpNKr L W η N es +
      (sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).FF + (sr2lvkpGd L W N es).FO +
      (t * Q1 + t * Q2 + t * Q3 + Q1 + Q2 + Q3) + ∑ g ∈ range L.nb, sr2lvkpKk L W η N es g := by
    unfold sr2lvkpfrccbKB; rw [← hQ1, ← hQ2, ← hQ3, ← ht]; ring
  rw [eKB, eRW, ePg, ← ht]
  refine ⟨fun s hs g hg => ?_, fun s hs g hg => ?_, fun s hs g hg => ?_, fun g hg => ?_,
    by omega, by omega⟩
  · have h1 := sr2lvkpfrccb_preS_le L W η N es x1 hg
    have h2 := sr2lvkpfrccb_sQ hs (sr2lvkpfrccb_repW_le L W η N es x1)
    rw [sr2lvkpfrmt_LcT L W η N es word hg]
    rw [← hQ1] at h1 h2
    have e : (sr2lvkpDat L W η N es word).C.Lc g = x1 g := rfl
    rw [e]
    omega
  · have h1 := sr2lvkpfrccb_preS_le L W η N es (sr2lvkpYc L W) hg
    have h2 := sr2lvkpfrccb_sQ hs (sr2lvkpfrccb_repW_le L W η N es (sr2lvkpYc L W))
    rw [sr2lvkpfrmt_YcT L W hg]
    rw [← hQ3] at h1 h2
    omega
  · have h1 := sr2lvkpfrccb_preS_le L W η N es (sr2lvkpFc L W) hg
    have h2 := sr2lvkpfrccb_sQ hs (sr2lvkpfrccb_repW_le L W η N es (sr2lvkpFc L W))
    rw [sr2lvkpfrmt_FcT L W hg]
    rw [← hQ2] at h1 h2
    omega
  · have := Finset.single_le_sum (f := sr2lvkpKk L W η N es) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hg)
    omega

/-- The row/bin/pool bound `X`. -/
noncomputable def sr2lvkpfrccbX (numR nP : ℕ) : ℕ :=
  2 ^ (sr2lvkpGd L W N es).NF * (nP + 1) +
    2 ^ (sr2lvkpPar L W η N es fun _ => 0).NO * (numR + 1) + nP

theorem sr2lvkpfrccb_X (word : ℕ → ℕ) {numR nP : ℕ} :
    nP ≤ sr2lvkpfrccbX L W η N es numR nP ∧
    ∀ v < numR, ∀ a < nP,
      (sr2lvkpDat L W η N es word).par.binN v a ≤ sr2lvkpfrccbX L W η N es numR nP ∧
      (sr2lvkpDat L W η N es word).par.rowN v a ≤ sr2lvkpfrccbX L W η N es numR nP := by
  refine ⟨by unfold sr2lvkpfrccbX; omega, fun v hv a ha => ⟨?_, ?_⟩⟩
  · have h1 := (sr2lvkpDat L W η N es word).par.binN_lt v ha
    have h2 : (sr2lvkpDat L W η N es word).par.unS nP ≤ nP := Nat.div_le_self _ _
    have h3 := Nat.mul_le_mul_left (2 ^ (sr2lvkpGd L W N es).NF) (show
      (sr2lvkpDat L W η N es word).par.unS nP + 1 ≤ nP + 1 by omega)
    have e : (sr2lvkpDat L W η N es word).par.NF = (sr2lvkpGd L W N es).NF := rfl
    rw [e] at h1
    unfold sr2lvkpfrccbX; omega
  · have h1 := (sr2lvkpDat L W η N es word).par.rowN_lt a hv
    have h2 : (sr2lvkpDat L W η N es word).par.unT numR ≤ numR := Nat.div_le_self _ _
    have h3 := Nat.mul_le_mul_left (2 ^ (sr2lvkpPar L W η N es fun _ => 0).NO) (show
      (sr2lvkpDat L W η N es word).par.unT numR + 1 ≤ numR + 1 by omega)
    have e : (sr2lvkpDat L W η N es word).par.NO = (sr2lvkpPar L W η N es fun _ => 0).NO := rfl
    rw [e] at h1
    unfold sr2lvkpfrccbX; omega

theorem sr2lvkpfrccb_getD_le (l : List ℕ) (h : ∀ g, 0 < l.getD g 1) (g : ℕ) :
    l.getD g 1 ≤ l.prod := by
  have hm : ∀ y ∈ l, 1 ≤ y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have := h i
    rw [List.getD_eq_getElem _ _ hi] at this
    exact this
  by_cases hg : g < l.length
  · rw [List.getD_eq_getElem _ _ hg]
    exact List.single_le_prod hm _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact List.one_le_prod_of_one_le hm

/-- The group radix bound. -/
noncomputable def sr2lvkpfrccbPA : ℕ :=
  (sr2lnkfA (sr2lvkpEnt L W η N es)).prod + (sr2lnkfB (sr2lvkpEnt L W η N es)).prod +
    (sr2lnkfC (sr2lvkpEnt L W η N es)).prod

/-- **The digit radices** `A^kk`, `B^kk`, `abu^kk` are below `PA`, and `A, B, abu ≥ 1`. -/
theorem sr2lvkpfrccb_rad (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) {g : ℕ} (hg : g < L.nb)
    (hgR : g < (sr2lvkpfrmtRs L W).length) :
    1 ≤ (sr2lvkpfrmtRs L W)[g].A ∧ 1 ≤ (sr2lvkpfrmtRs L W)[g].B ∧
    1 ≤ (sr2lvkpfrmtAbT L W).getD g 0 ∧
    (sr2lvkpfrmtRs L W)[g].A ^ sr2lvkpKk L W η N es g ≤ sr2lvkpfrccbPA L W η N es ∧
    (sr2lvkpfrmtRs L W)[g].B ^ sr2lvkpKk L W η N es g ≤ sr2lvkpfrccbPA L W η N es ∧
    (sr2lvkpfrmtAbT L W).getD g 0 ^ sr2lvkpKk L W η N es g ≤ sr2lvkpfrccbPA L W η N es := by
  obtain ⟨hA, hB, hab, eA, eB, eC⟩ := sr2lvkpfrmt_ok L W η N es (fun _ => 0) hW hBig hg
  rw [sr2lvkpfrmt_Rs L W η N es (fun _ => 0) hgR, sr2lvkpfrmt_AbT L W hg]
  have kA := sr2lvkpfrccb_getD_le _ (sr2lakf_A_pos (sr2lvkpEnt L W η N es)) g
  have kB := sr2lvkpfrccb_getD_le _ (sr2lakf_B_pos (sr2lvkpEnt L W η N es)) g
  have kC := sr2lvkpfrccb_getD_le _ (sr2lakf_C_pos (sr2lvkpEnt L W η N es)) g
  rw [eA] at kA; rw [eB] at kB; rw [eC] at kC
  unfold sr2lvkpfrccbPA
  exact ⟨hA, hB, hab, by omega, by omega, by omega⟩

theorem sr2lvkpfrccb_KB2 (word : ℕ → ℕ) :
    (sr2lvkpGd L W N es).NO + sr2lvkpNKr L W η N es + (sr2lvkpGd L W N es).nK +
      (sr2lvkpGd L W N es).FF + (sr2lvkpGd L W N es).FO + sr2lvkpfrccmRW L W η N es word +
      sr2lvkpRepW L W η N es (sr2lvkpFc L W) + sr2lvkpRepW L W η N es (sr2lvkpYc L W) ≤
      sr2lvkpfrccbKB L W η N es := by
  have h1 := sr2lvkpfrccb_repW_le L W η N es
    (fun g => (sr2lvkpCellsOf L W η N es).LA g + (sr2lvkpCellsOf L W η N es).LB g)
  have h2 := sr2lvkpfrccb_repW_le L W η N es (sr2lvkpFc L W)
  have h3 := sr2lvkpfrccb_repW_le L W η N es (sr2lvkpYc L W)
  have eRW : sr2lvkpfrccmRW L W η N es word = sr2lvkpRepW L W η N es
    (fun g => (sr2lvkpCellsOf L W η N es).LA g + (sr2lvkpCellsOf L W η N es).LB g) := rfl
  have e := Nat.add_mul (sr2lvkpT L W η N es) 1 (sr2lvkpfrccbQ L W η N es
        (fun g => (sr2lvkpCellsOf L W η N es).LA g + (sr2lvkpCellsOf L W η N es).LB g) +
      sr2lvkpfrccbQ L W η N es (sr2lvkpFc L W) + sr2lvkpfrccbQ L W η N es (sr2lvkpYc L W))
  unfold sr2lvkpfrccbKB; omega

end Bounds

/-! ## Inputs and layout -/

/-- **The inputs of Proc C**: the param block at `PAR`, the record `CTX[2..8)`, the dense BIN/ROW
tables of the geometry under `word` and the pool. -/
def Sr2lvkpfrccbIn (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ) (word : ℕ → ℕ) {numJ nP : ℕ} (π : Fin numJ → Fin nP) (numR : ℕ)
    (μ : ℕ → ℤ) (CTX PAR ROW POOL BIN : ℕ) : Prop :=
  Seg μ PAR (sr2lvkpRamPar S L W η N es) ∧
  μ (CTX + 2) = (PAR : ℤ) ∧ μ (CTX + 3) = (ROW : ℤ) ∧ μ (CTX + 4) = (POOL : ℤ) ∧
  μ (CTX + 5) = (nP : ℤ) ∧ μ (CTX + 6) = (BIN : ℤ) ∧ μ (CTX + 7) = (numJ : ℤ) ∧
  (∀ v < numR, ∀ a < nP,
    μ (BIN + (v * nP + a)) = ((sr2lvkpDat L W η N es word).par.binN v a : ℤ) ∧
    μ (ROW + (v * nP + a)) = ((sr2lvkpDat L W η N es word).par.rowN v a : ℤ)) ∧
  ∀ j < numJ, μ (POOL + j) = (sr2lvkpfrccmPool π j : ℤ)

/-- A block `[X, X + m)` kept by Proc C. -/
def Sr2lvkpfrccbBlk (PBx CTX DIGA TEND X m : ℕ) : Prop :=
  X + m ≤ PBx ∧ (X + m ≤ CTX ∨ (CTX + 2 ≤ X ∧ X + m ≤ DIGA) ∨ TEND ≤ X)

/-- **The layout of the inputs**: param block (with 8 spare cells), record, ROW, BIN, POOL. -/
def Sr2lvkpfrccbLay (nb numR numJ nP PBx CTX DIGA TEND PAR ROW POOL BIN : ℕ) : Prop :=
  Sr2lvkpfrccbBlk PBx CTX DIGA TEND PAR (40 + 16 * nb) ∧ CTX + 9 ≤ DIGA ∧ DIGA ≤ TEND ∧
  TEND ≤ PBx ∧
  Sr2lvkpfrccbBlk PBx CTX DIGA TEND ROW (numR * nP) ∧
  Sr2lvkpfrccbBlk PBx CTX DIGA TEND BIN (numR * nP) ∧
  Sr2lvkpfrccbBlk PBx CTX DIGA TEND POOL numJ

theorem sr2lvkpfrccb_U {PBx CTX DIGA TEND X m : ℕ} (h : Sr2lvkpfrccbBlk PBx CTX DIGA TEND X m) :
    ∀ a, X ≤ a → a < X + m → Sr2lvkpfrccU PBx CTX DIGA TEND a :=
  sr2lvkpfrcc_U_of h.1 h.2

/-- A kept block is kept by a stage whose table lies in `[DIGA, TEND)`. -/
theorem sr2lvkpfrccb_tin {PBx CTX DIGA TEND TAB n X m : ℕ}
    (h : Sr2lvkpfrccbBlk PBx CTX DIGA TEND X m) (h1 : DIGA ≤ TAB) (h2 : TAB + n ≤ TEND) :
    Sr2lvkpfrtIn CTX TAB n PBx X m :=
  sr2lvkpfrcc_in h1 h2 (sr2lvkpfrccb_U h)

theorem sr2lvkpfrccb_rec {nb numR numJ nP PBx CTX DIGA TEND PAR ROW POOL BIN : ℕ}
    (h : Sr2lvkpfrccbLay nb numR numJ nP PBx CTX DIGA TEND PAR ROW POOL BIN) {i : ℕ}
    (hi1 : 2 ≤ i) (hi2 : i < 8) : Sr2lvkpfrccU PBx CTX DIGA TEND (CTX + i) := by
  obtain ⟨-, h2, h3, h4, -⟩ := h
  exact ⟨by omega, by omega⟩

/-- **Transfer of the inputs** to a memory agreeing on the kept cells. -/
theorem sr2lvkpfrccb_in_of {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ}
    {N : ℕ} {es : List ℕ} {word : ℕ → ℕ} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR : ℕ}
    {μ μ0 : ℕ → ℤ} {PBx CTX DIGA TEND PAR ROW POOL BIN : ℕ}
    (hI : Sr2lvkpfrccbIn S L W η N es word π numR μ CTX PAR ROW POOL BIN)
    (hL : Sr2lvkpfrccbLay L.nb numR numJ nP PBx CTX DIGA TEND PAR ROW POOL BIN)
    (hag : ∀ a, Sr2lvkpfrccU PBx CTX DIGA TEND a → μ0 a = μ a) :
    Sr2lvkpfrccbIn S L W η N es word π numR μ0 CTX PAR ROW POOL BIN := by
  obtain ⟨hS, h2, h3, h4, h5, h6, h7, hBR, hQ⟩ := hI
  have hR := fun i (hi1 : 2 ≤ i) (hi2 : i < 8) => hag _ (sr2lvkpfrccb_rec hL hi1 hi2)
  obtain ⟨lP, -, -, -, lR, lB, lQ⟩ := hL
  refine ⟨hS.congr fun i hi => hag _ (sr2lvkpfrccb_U lP _ (by omega) (by
      rw [sr2lvkpRamPar_length] at hi; unfold sr2lvkprpNp at hi; omega)),
    (hR 2 (by omega) (by omega)).trans h2, (hR 3 (by omega) (by omega)).trans h3,
    (hR 4 (by omega) (by omega)).trans h4, (hR 5 (by omega) (by omega)).trans h5,
    (hR 6 (by omega) (by omega)).trans h6, (hR 7 (by omega) (by omega)).trans h7,
    fun v hv a ha => ?_, fun j hj => (hag _ (sr2lvkpfrccb_U lQ _ (by omega) (by omega))).trans
      (hQ j hj)⟩
  have hi := sr2lvkpfrt_idx hv ha
  exact ⟨(hag _ (sr2lvkpfrccb_U lB _ (by omega) (by omega))).trans (hBR v hv a ha).1,
    (hag _ (sr2lvkpfrccb_U lR _ (by omega) (by omega))).trans (hBR v hv a ha).2⟩

/-! ## Time monotonicity -/

theorem sr2lvkpfrccb_lowT {x y : ℕ} (h : x ≤ y) : sr2lkrfdLowT x ≤ sr2lkrfdLowT y := by
  have hl := sr2lnkrexm_log2_mono h
  have := Nat.mul_le_mul (Nat.add_le_add_right hl 1)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 30 hl) 300)
  unfold sr2lkrfdLowT; omega

theorem sr2lvkpfrccb_shrT {x y : ℕ} (h : x ≤ y) : sr2lkrfdShrT x ≤ sr2lkrfdShrT y := by
  have hl := sr2lnkrexm_log2_mono h
  have h2 := sr2lvkpfrccb_lowT h
  have := Nat.mul_le_mul (Nat.add_le_add_right hl 1)
    (show sr2lkrfdLowT x + 90 * Nat.log2 x + 700 ≤ sr2lkrfdLowT y + 90 * Nat.log2 y + 700 by omega)
  unfold sr2lkrfdShrT; omega

theorem sr2lvkpfrccb_ldT {x x' y : ℕ} (h : x ≤ x') : sr2lnkrexmLdT x y ≤ sr2lnkrexmLdT x' y := by
  have hl := sr2lnkrexm_log2_mono h
  have := Nat.mul_le_mul (Nat.add_le_add_right hl 2)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 30 hl) 700)
  unfold sr2lnkrexmLdT srLog2Steps; omega

theorem sr2lvkpfrccb_divT {a a' b : ℕ} (h : a ≤ a') : srDivNatSteps a b ≤ srDivNatSteps a' b := by
  have := Nat.div_le_div_right (c := b) h
  unfold srDivNatSteps; omega

theorem sr2lvkpfrccb_encT {K K' td td' : ℕ} (hK : K ≤ K') (ht : td ≤ td') :
    sr2lkrfdEncDT K td ≤ sr2lkrfdEncDT K' td' := by
  have := Nat.mul_le_mul hK (Nat.add_le_add_right ht 229)
  unfold sr2lkrfdEncDT; omega

theorem sr2lvkpfrccb_ptT (Rs : List Sr2IncRec) {x X KB M ci CI nb kk K tf : ℕ} (hx : x ≤ X)
    (hc : ci ≤ CI) (hk : kk ≤ K) :
    sr2lvkpfrdPtT Rs x KB M ci nb kk tf ≤ sr2lvkpfrdPtT Rs X KB M CI nb K tf := by
  have h1 := sr2lvkpfrccb_divT (b := nb) hc
  have h2 := sr2lvkpfrccb_lowT hx
  have h3 := sr2lvkpfrccb_encT hk (show tf + sr2lvkpfrdDigT Rs x KB M ≤
    tf + sr2lvkpfrdDigT Rs X KB M by unfold sr2lvkpfrdDigT; omega)
  unfold sr2lvkpfrdPtT; omega

theorem sr2lvkpfrccb_outT {x X nP NF : ℕ} (hx : x ≤ X) :
    sr2lvkpfrsOutT x nP NF ≤ sr2lvkpfrsOutT X nP NF := by
  have := sr2lvkpfrccb_shrT hx
  unfold sr2lvkpfrsOutT; omega

theorem sr2lvkpfrccb_mpT {j J numJ nP a A KB : ℕ} (hj : j ≤ J) (ha : a ≤ A) :
    sr2lvkpfrsMpT j numJ nP a KB ≤ sr2lvkpfrsMpT J numJ nP A KB := by
  have h1 := sr2lvkpfrccb_ldT (y := nP) hj
  have h2 := sr2lvkpfrccb_shrT ha
  have h3 := sr2lvkpfrccb_lowT ha
  unfold sr2lvkpfrsMpT; omega

/-! ## Named constants: time, word, depth -/

section Named

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- Entry time of DIGA / DIGC. -/
noncomputable def sr2lvkpfrccbTA (numR nP : ℕ) : ℕ :=
  sr2lvkpfrdPtT (sr2lvkpfrmtRs L W) (sr2lvkpfrccbX L W η N es numR nP) (sr2lvkpfrccbKB L W η N es)
    (sr2lvkpfrccbM L W) (sr2lvkpT L W η N es * L.nb) L.nb (sr2lvkpfrccbKB L W η N es)
    (sr2lvkpfrdFinT (sr2lvkpfrccbM L W))

/-- Entry time of OUTER. -/
noncomputable def sr2lvkpfrccbTO (numR nP : ℕ) : ℕ :=
  sr2lvkpfrsOutT (sr2lvkpfrccbX L W η N es numR nP) nP (sr2lvkpGd L W N es).NF + 400

/-- Entry time of RPRE. -/
noncomputable def sr2lvkpfrccbTR (numR nP : ℕ) : ℕ :=
  sr2lkrfdLowT (sr2lvkpfrccbX L W η N es numR nP) + 600

/-- Entry time of MPRE. -/
noncomputable def sr2lvkpfrccbTM (numJ nP : ℕ) : ℕ :=
  sr2lvkpfrsMpT numJ numJ nP nP (sr2lvkpfrccbKB L W η N es)

/-- `2^NF · (nP + 1)`. -/
noncomputable def sr2lvkpfrccbZ (nP : ℕ) : ℕ := 2 ^ (sr2lvkpGd L W N es).NF * (nP + 1)

/-- **The word bound** of Proc C (half of it). -/
noncomputable def sr2lvkpfrccbY (numR numJ nP PBx : ℕ) : ℕ :=
  2 ^ sr2lvkpfrccbKB L W η N es + 4 * sr2lvkpfrccbKB L W η N es +
    5 * sr2lvkpfrccbX L W η N es numR nP + 2 * sr2lvkpfrccbM L W + PBx +
    sr2lvkpT L W η N es * L.nb + L.nb + 4 * nP + 2 ^ sr2lvkpfrccbM L W +
    sr2lvkpfrnKM (sr2lvkpfrccbM L W) + sr2lvkpfrccbPA L W η N es + numR * nP + numR * numJ +
    numR + 2 * sr2lvkpfrccbZ L W N es nP + (sr2lvkpGd L W N es).NF +
    (sr2lvkpPar L W η N es fun _ => 0).NO + (sr2lvkpPar L W η N es fun _ => 0).FO +
    sr2lvkpfrccbZ L W N es nP * sr2lvkpfrccbX L W η N es numR nP + 16 * (2 * numJ + nP + 2) +
    numJ + (numJ + 1) * (2 ^ (sr2lvkpGd L W N es).FO * (nP + 1)) + 16

/-- **The word bound** of Proc C: `(sr2lvkpfrccbWB … : ℤ) ≤ lim.word`. -/
noncomputable def sr2lvkpfrccbWB (numR numJ nP PBx : ℕ) : ℕ :=
  sr2lvkpfrccbY L W η N es numR numJ nP PBx

end Named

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
# Projected wFrame core, Proc C at the instance: the one-entry stages (`ModSr2LayVisKindProjRamFrCcS`)

Prefix `sr2lvkpfrccs`. The OUTER, RPRE, PCL and MPRE stages of Proc C as `Sr2lvkpfrccSt`
facts at the projected instance (values `sr2lvkpfrccmOA/OC/PC/OB`), from the inputs
`Sr2lvkpfrccbIn`, the layout `Sr2lvkpfrccbLay` and the word bound `sr2lvkpfrccbWB`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Stages

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ} {N : ℕ}
  {es : List ℕ} {word : ℕ → ℕ} {numR numJ nP : ℕ} {π : Fin numJ → Fin nP}

theorem sr2lvkpfrccs_wb {lim : Limits} {numR numJ nP PBx : ℕ}
    (hW : ((sr2lvkpfrccbWB L W η N es numR numJ nP PBx : ℕ) : ℤ) ≤ lim.word) :
    ((sr2lvkpfrccbY L W η N es numR numJ nP PBx : ℕ) : ℤ) ≤ lim.word := hW

/-- The OUTER word bound. -/
theorem sr2lvkpfrccs_outY (word : ℕ → ℕ) {numR numJ nP PBx v a : ℕ} (hv : v < numR)
    (ha : a < nP) :
    v * nP + a + v + PBx + 4 * (sr2lvkpDat L W η N es word).par.rowN v a + 4 * nP +
      2 ^ (sr2lvkpGd L W N es).NF + (sr2lvkpGd L W N es).NF + (sr2lvkpDat L W η N es word).par.NO +
      (sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).FF + (sr2lvkpDat L W η N es word).par.FO + 8 +
      2 ^ (sr2lvkpGd L W N es).NF * (nP / 2 ^ ((sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).FF +
        (sr2lvkpDat L W η N es word).par.FO) + 1) +
      ((sr2lvkpDat L W η N es word).par.binN v a + 2 ^ (sr2lvkpGd L W N es).NF *
        (nP / 2 ^ ((sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).FF +
          (sr2lvkpDat L W η N es word).par.FO) + 1) *
        ((sr2lvkpDat L W η N es word).par.rowN v a / 2 ^ (sr2lvkpDat L W η N es word).par.NO)) ≤
      sr2lvkpfrccbY L W η N es numR numJ nP PBx := by
  have hi := sr2lvkpfrt_idx hv ha
  obtain ⟨hXn, hX⟩ := sr2lvkpfrccb_X L W η N es word (numR := numR) (nP := nP)
  obtain ⟨hb, hr⟩ := hX v hv a ha
  have hK := (sr2lvkpfrccb_KB L W η N es word).2.2.2.2.1
  have eNO : (sr2lvkpDat L W η N es word).par.NO = (sr2lvkpPar L W η N es fun _ => 0).NO := rfl
  have eFO : (sr2lvkpDat L W η N es word).par.FO = (sr2lvkpPar L W η N es fun _ => 0).FO := rfl
  obtain ⟨q, hq0⟩ : ∃ q, q = nP / 2 ^ ((sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).FF +
      (sr2lvkpDat L W η N es word).par.FO) := ⟨_, rfl⟩
  obtain ⟨r, hr0⟩ : ∃ r, r = (sr2lvkpDat L W η N es word).par.rowN v a /
      2 ^ (sr2lvkpDat L W η N es word).par.NO := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ r, r = 2 ^ (sr2lvkpGd L W N es).NF := ⟨_, rfl⟩
  have hq : q + 1 ≤ nP + 1 := by
    have := Nat.div_le_self nP (2 ^ ((sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).FF +
      (sr2lvkpDat L W η N es word).par.FO)); omega
  have hr2 : r ≤ sr2lvkpfrccbX L W η N es numR nP := hr0 ▸ (Nat.div_le_self _ _).trans hr
  have eZ : sr2lvkpfrccbZ L W N es nP = P2 * (nP + 1) := by rw [hP2]; rfl
  have hZ1 : P2 * (q + 1) ≤ sr2lvkpfrccbZ L W N es nP := eZ ▸ Nat.mul_le_mul_left P2 hq
  have hZ0 : P2 ≤ sr2lvkpfrccbZ L W N es nP := eZ ▸ Nat.le_mul_of_pos_right _ (by omega)
  have hZX : P2 * (q + 1) * r ≤ sr2lvkpfrccbZ L W N es nP * sr2lvkpfrccbX L W η N es numR nP :=
    Nat.mul_le_mul hZ1 hr2
  rw [← hq0, ← hr0, ← hP2]
  unfold sr2lvkpfrccbY
  clear eZ
  generalize sr2lvkpfrccbZ L W N es nP = Zv at *
  generalize sr2lvkpfrccbX L W η N es numR nP = Xv at *
  rw [eNO, eFO]
  have f1 : 4 * (sr2lvkpDat L W η N es word).par.rowN v a +
      (sr2lvkpDat L W η N es word).par.binN v a ≤ 5 * Xv := by omega
  have f2 : P2 + P2 * (q + 1) ≤ 2 * Zv := by omega
  have f3 : (sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).FF ≤ 4 * sr2lvkpfrccbKB L W η N es := by
    omega
  have f4 : v * nP + a + v ≤ numR * nP + numR := by omega
  clear hX hb hr hZ0 hZ1 hK hq hr2 hi hq0 hr0 hP2 eNO eFO
  have z1 := Nat.zero_le (numR * numJ)
  have z2 := Nat.zero_le (sr2lvkpT L W η N es * L.nb)
  have z3 := Nat.zero_le ((numJ + 1) * (2 ^ (sr2lvkpGd L W N es).FO * (nP + 1)))
  have z4 := Nat.zero_le (2 ^ sr2lvkpfrccbKB L W η N es)
  have z5 := Nat.zero_le (2 ^ sr2lvkpfrccbM L W)
  have z6 := Nat.zero_le (P2 * (q + 1) * r)
  have z7 := Nat.zero_le (v * nP)
  have z8 := Nat.zero_le (P2 * (q + 1))
  linarith

set_option maxHeartbeats 2000000 in
/-- **OUTER** at the instance. -/
theorem sr2lvkpfrccs_out {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d D : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog sr2lvkpfrsOutE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {PBx CTX DIGA TEND TAB PAR ROW POOL BIN : ℕ}
    (hI : Sr2lvkpfrccbIn S L W η N es word π numR μ CTX PAR ROW POOL BIN)
    (hL : Sr2lvkpfrccbLay L.nb numR numJ nP PBx CTX DIGA TEND PAR ROW POOL BIN)
    (hT1 : DIGA ≤ TAB) (hT2 : TAB + numR * nP * 1 ≤ TEND)
    (hD : 5 + sr2lnkrexDep sr2lvkpfrsOutE ≤ D) (hsp : PBx + D ≤ lim.space)
    (hnn : numR * nP ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hW : ((sr2lvkpfrccbWB L W η N es numR numJ nP PBx : ℕ) : ℤ) ≤ lim.word) :
    Sr2lvkpfrccSt lim P p (d + 1) (Sr2lvkpfrccU PBx CTX DIGA TEND) μ numR nP 1 TAB PBx CTX
      (sr2lkrf2T numR nP 1 (sr2lvkpfrccbTO L W η N es numR nP))
      (sr2lvkpfrccmOA L W η N es word nP) := by
  intro μ0 hag
  obtain ⟨hS, h2, h3, h4, h5, h6, h7, hBR, -⟩ := sr2lvkpfrccb_in_of hI hL hag
  obtain ⟨⟨p3, p5, p6, -, -, p9, p10, -⟩, -⟩ := sr2lvkpfrmt_par hS word
  obtain ⟨lP, lC, lD, lT, lR, lB, -⟩ := hL
  obtain ⟨-, hXv⟩ := sr2lvkpfrccb_X L W η N es word (numR := numR) (nP := nP)
  exact sr2lvkpfrt_out hp hX hE hdiv hpow hlog
    (row := fun v a => (sr2lvkpDat L W η N es word).par.rowN v a)
    (bin := fun v a => (sr2lvkpDat L W η N es word).par.binN v a)
    h2 h3 h5 h6 p5 p3 p6 p9 p10 (fun v hv a ha => (hBR v hv a ha).2)
    (fun v hv a ha => (hBR v hv a ha).1) (sr2lvkpfrccb_tin lP hT1 hT2) (by omega)
    (sr2lvkpfrccb_tin lR hT1 hT2) (sr2lvkpfrccb_tin lB hT1 hT2) (by omega) (by omega) hD hsp hnn
    hsw (by omega) (fun v hv a ha => sr2lvkpfrccs_outY word hv ha) (sr2lvkpfrccs_wb hW)
    (fun v hv a ha => Nat.add_le_add_right (sr2lvkpfrccb_outT (hXv v hv a ha).2) _)

theorem sr2lvkpfrccs_rpY (word : ℕ → ℕ) {numR numJ nP PBx v a : ℕ} (hv : v < numR)
    (ha : a < nP) :
    v * nP + a + v + PBx + nP + 2 * (sr2lvkpDat L W η N es word).par.rowN v a +
      (sr2lvkpGd L W N es).NO + 4 ≤ sr2lvkpfrccbY L W η N es numR numJ nP PBx := by
  have hi := sr2lvkpfrt_idx hv ha
  have hr := ((sr2lvkpfrccb_X L W η N es word (numR := numR) (nP := nP)).2 v hv a ha).2
  have hK := sr2lvkpfrccb_KB2 L W η N es word
  have f4 : v * nP + a + v ≤ numR * nP + numR := by omega
  have z1 := Nat.zero_le (numR * numJ)
  have z2 := Nat.zero_le (sr2lvkpT L W η N es * L.nb)
  have z3 := Nat.zero_le ((numJ + 1) * (2 ^ (sr2lvkpGd L W N es).FO * (nP + 1)))
  have z4 := Nat.zero_le (2 ^ sr2lvkpfrccbKB L W η N es)
  have z5 := Nat.zero_le (2 ^ sr2lvkpfrccbM L W)
  have z6 := Nat.zero_le (sr2lvkpfrccbZ L W N es nP * sr2lvkpfrccbX L W η N es numR nP)
  have z7 := Nat.zero_le (v * nP)
  unfold sr2lvkpfrccbY
  clear hi
  linarith

set_option maxHeartbeats 2000000 in
/-- **RPRE** at the instance. -/
theorem sr2lvkpfrccs_rp {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d D : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog sr2lvkpfrsRpE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {PBx CTX DIGA TEND TAB PAR ROW POOL BIN : ℕ}
    (hI : Sr2lvkpfrccbIn S L W η N es word π numR μ CTX PAR ROW POOL BIN)
    (hL : Sr2lvkpfrccbLay L.nb numR numJ nP PBx CTX DIGA TEND PAR ROW POOL BIN)
    (hT1 : DIGA ≤ TAB) (hT2 : TAB + numR * nP * 1 ≤ TEND)
    (hD : 5 + sr2lnkrexDep sr2lvkpfrsRpE ≤ D) (hsp : PBx + D ≤ lim.space)
    (hnn : numR * nP ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hW : ((sr2lvkpfrccbWB L W η N es numR numJ nP PBx : ℕ) : ℤ) ≤ lim.word) :
    Sr2lvkpfrccSt lim P p (d + 1) (Sr2lvkpfrccU PBx CTX DIGA TEND) μ numR nP 1 TAB PBx CTX
      (sr2lkrf2T numR nP 1 (sr2lvkpfrccbTR L W η N es numR nP))
      (sr2lvkpfrccmOC L W η N es word) := by
  intro μ0 hag
  obtain ⟨hS, h2, h3, h4, h5, h6, h7, hBR, -⟩ := sr2lvkpfrccb_in_of hI hL hag
  obtain ⟨⟨-, -, -, p7, -⟩, -⟩ := sr2lvkpfrmt_par hS word
  obtain ⟨lP, lC, lD, lT, lR, lB, -⟩ := hL
  obtain ⟨-, hXv⟩ := sr2lvkpfrccb_X L W η N es word (numR := numR) (nP := nP)
  exact sr2lvkpfrt_rp hp hX hE hdiv hpow hlog
    (row := fun v a => (sr2lvkpDat L W η N es word).par.rowN v a)
    h2 h3 h5 p7 (fun v hv a ha => (hBR v hv a ha).2) (sr2lvkpfrccb_tin lP hT1 hT2) (by omega)
    (sr2lvkpfrccb_tin lR hT1 hT2) (by omega) (by omega) hD hsp hnn
    hsw (by omega) (fun v hv a ha => sr2lvkpfrccs_rpY word hv ha) (sr2lvkpfrccs_wb hW)
    (fun v hv a ha => Nat.add_le_add_right (sr2lvkpfrccb_lowT (hXv v hv a ha).2) _)

theorem sr2lvkpfrccs_clY {numR numJ nP PBx v a : ℕ} (hv : v < numR) (ha : a < nP) :
    v * nP + a + v + PBx + nP + 4 ≤ sr2lvkpfrccbY L W η N es numR numJ nP PBx := by
  have hi := sr2lvkpfrt_idx hv ha
  have f4 : v * nP + a + v ≤ numR * nP + numR := by omega
  have z1 := Nat.zero_le (numR * numJ)
  have z2 := Nat.zero_le (sr2lvkpT L W η N es * L.nb)
  have z3 := Nat.zero_le ((numJ + 1) * (2 ^ (sr2lvkpGd L W N es).FO * (nP + 1)))
  have z4 := Nat.zero_le (2 ^ sr2lvkpfrccbKB L W η N es)
  have z5 := Nat.zero_le (2 ^ sr2lvkpfrccbM L W)
  have z6 := Nat.zero_le (sr2lvkpfrccbZ L W N es nP * sr2lvkpfrccbX L W η N es numR nP)
  have z7 := Nat.zero_le (v * nP)
  unfold sr2lvkpfrccbY
  clear hi
  linarith

set_option maxHeartbeats 2000000 in
/-- **PCL** at the instance. -/
theorem sr2lvkpfrccs_cl {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d D : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog sr2lvkpfrsClE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {PBx CTX DIGA TEND TAB PAR ROW POOL BIN : ℕ}
    (hI : Sr2lvkpfrccbIn S L W η N es word π numR μ CTX PAR ROW POOL BIN)
    (hL : Sr2lvkpfrccbLay L.nb numR numJ nP PBx CTX DIGA TEND PAR ROW POOL BIN)
    (hT1 : DIGA ≤ TAB) (hT2 : TAB + numR * nP * 1 ≤ TEND)
    (hD : 5 + sr2lnkrexDep sr2lvkpfrsClE ≤ D) (hsp : PBx + D ≤ lim.space)
    (hnn : numR * nP ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hW : ((sr2lvkpfrccbWB L W η N es numR numJ nP PBx : ℕ) : ℤ) ≤ lim.word) :
    Sr2lvkpfrccSt lim P p (d + 1) (Sr2lvkpfrccU PBx CTX DIGA TEND) μ numR nP 1 TAB PBx CTX
      (sr2lkrf2T numR nP 1 200) (sr2lvkpfrccmPC nP) := by
  intro μ0 hag
  obtain ⟨-, -, -, -, h5, -⟩ := sr2lvkpfrccb_in_of hI hL hag
  obtain ⟨lP, lC, lD, lT, -⟩ := hL
  exact sr2lvkpfrt_cl hp hX hE hdiv hpow hlog h5 (by omega) (by omega) hD hsp hnn
    hsw (by omega) (fun v hv a ha => sr2lvkpfrccs_clY hv ha) (sr2lvkpfrccs_wb hW)

theorem sr2lvkpfrccs_mpY {numR numJ nP PBx v j pl : ℕ} (hv : v < numR) (hj : j < numJ)
    (hpl : pl < nP) :
    16 * (j + numJ + nP + 2) + v + PBx + 2 ^ sr2lvkpfrccbKB L W η N es +
      sr2lvkpfrccbKB L W η N es + 4 * pl + 4 + (j / nP + (numJ / nP + 1) *
        (pl / 2 ^ ((sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).FF) %
          2 ^ (sr2lvkpGd L W N es).FO +
          2 ^ (sr2lvkpGd L W N es).FO * (pl % 2 ^ sr2lvkpNKr L W η N es))) ≤
      sr2lvkpfrccbY L W η N es numR numJ nP PBx := by
  obtain ⟨F, hF⟩ : ∃ F, F = 2 ^ (sr2lvkpGd L W N es).FO := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = pl / 2 ^ ((sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).FF) %
      2 ^ (sr2lvkpGd L W N es).FO := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = pl % 2 ^ sr2lvkpNKr L W η N es := ⟨_, rfl⟩
  have hA1 : A < F := by rw [hA, hF]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hB1 : B ≤ nP := by rw [hB]; exact (Nat.mod_le _ _).trans hpl.le
  have h1 : A + F * B ≤ F * (nP + 1) := by
    have := Nat.mul_le_mul_left F hB1
    rw [Nat.mul_add, Nat.mul_one]; omega
  have h2 : numJ / nP + 1 ≤ numJ + 1 := by have := Nat.div_le_self numJ nP; omega
  have h3 := Nat.mul_le_mul h2 h1
  have h4 : j / nP ≤ numJ := (Nat.div_le_self _ _).trans hj.le
  rw [← hA, ← hB, ← hF]
  have z1 := Nat.zero_le (numR * numJ)
  have z2 := Nat.zero_le (sr2lvkpT L W η N es * L.nb)
  have z4 := Nat.zero_le (2 ^ sr2lvkpfrccbKB L W η N es)
  have z5 := Nat.zero_le (2 ^ sr2lvkpfrccbM L W)
  have z6 := Nat.zero_le (sr2lvkpfrccbZ L W N es nP * sr2lvkpfrccbX L W η N es numR nP)
  have z7 := Nat.zero_le (numR * nP)
  have z8 := Nat.zero_le ((numJ / nP + 1) * (A + F * B))
  have hK := sr2lvkpfrccb_KB2 L W η N es (fun _ => 0)
  unfold sr2lvkpfrccbY
  rw [← hF]
  clear hA hB hA1 hB1 h1 h2
  linarith

set_option maxHeartbeats 2000000 in
/-- **MPRE** at the instance. -/
theorem sr2lvkpfrccs_mp {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d D : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog sr2lvkpfrsMpE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {PBx CTX DIGA TEND TAB PAR ROW POOL BIN : ℕ}
    (hI : Sr2lvkpfrccbIn S L W η N es word π numR μ CTX PAR ROW POOL BIN)
    (hL : Sr2lvkpfrccbLay L.nb numR numJ nP PBx CTX DIGA TEND PAR ROW POOL BIN)
    (hT1 : DIGA ≤ TAB) (hT2 : TAB + numR * numJ * 1 ≤ TEND) (hnP : 1 ≤ nP)
    (hD : 5 + sr2lnkrexDep sr2lvkpfrsMpE ≤ D) (hsp : PBx + D ≤ lim.space)
    (hnn : numR * numJ ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hW : ((sr2lvkpfrccbWB L W η N es numR numJ nP PBx : ℕ) : ℤ) ≤ lim.word) :
    Sr2lvkpfrccSt lim P p (d + 1) (Sr2lvkpfrccU PBx CTX DIGA TEND) μ numR numJ 1 TAB PBx CTX
      (sr2lkrf2T numR numJ 1 (sr2lvkpfrccbTM L W η N es numJ nP))
      (sr2lvkpfrccmOB L W η N es π) := by
  intro μ0 hag
  obtain ⟨hS, h2, h3, h4, h5, h6, h7, -, hQ⟩ := sr2lvkpfrccb_in_of hI hL hag
  obtain ⟨⟨p3, -, p6, -, p8, -, -, p11, -⟩, -⟩ := sr2lvkpfrmt_par hS word
  obtain ⟨lP, lC, lD, lT, -, -, lQ⟩ := hL
  have hK := (sr2lvkpfrccb_KB L W η N es word).2.2.2.2
  exact sr2lvkpfrt_mp hp hX hE hdiv hpow hlog (pool := sr2lvkpfrccmPool π)
    h2 h4 h5 h7 p3 p6 p8 p11 hQ (sr2lvkpfrccb_tin lP hT1 hT2) (by omega)
    (sr2lvkpfrccb_tin lQ hT1 hT2) hnP hK.1 hK.2 (by omega) (by omega) hD hsp hnn
    hsw (by omega)
    (fun v hv j hj => sr2lvkpfrccs_mpY hv hj (sr2lvkpfrccm_pool_lt π hj)) (sr2lvkpfrccs_wb hW)
    (fun j hj => sr2lvkpfrccb_mpT hj.le (sr2lvkpfrccm_pool_lt π hj).le)

end Stages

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
# Projected wFrame core, Proc C at the instance: the point digit stages (`ModSr2LayVisKindProjRamFrCcSa`)

Prefix `sr2lvkpfrccs` (file FrCcSa). DIGA and DIGC (`sr2lvkpfrt_ptA/ptC`) as `Sr2lvkpfrccSt`
facts at the projected instance (values `sr2lvkpfrccmDA/DC`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Stages

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ} {N : ℕ}
  {es : List ℕ} {word : ℕ → ℕ} {numR numJ nP : ℕ} {π : Fin numJ → Fin nP}

theorem sr2lvkpfrccs_ptW (word : ℕ → ℕ) {lim : Limits} {numR numJ nP PBx : ℕ}
    (hW : ((sr2lvkpfrccbWB L W η N es numR numJ nP PBx : ℕ) : ℤ) ≤ lim.word) :
    ((2 ^ sr2lvkpfrccbKB L W η N es + sr2lvkpfrccbKB L W η N es +
      2 * sr2lvkpfrccbX L W η N es numR nP + 2 * sr2lvkpfrccbM L W + PBx +
      sr2lvkpT L W η N es * L.nb + L.nb + nP + sr2lvkpfrccmRW L W η N es word + 8 : ℕ) : ℤ) ≤
      lim.word ∧
    ((sr2lvkpfrccbPA L W η N es : ℕ) : ℤ) ≤ lim.word := by
  have hK := sr2lvkpfrccb_KB2 L W η N es word
  have z1 := Nat.zero_le (numR * numJ)
  have z2 := Nat.zero_le (sr2lvkpT L W η N es * L.nb)
  have z3 := Nat.zero_le ((numJ + 1) * (2 ^ (sr2lvkpGd L W N es).FO * (nP + 1)))
  have z4 := Nat.zero_le (2 ^ sr2lvkpfrccbKB L W η N es)
  have z5 := Nat.zero_le (2 ^ sr2lvkpfrccbM L W)
  have z6 := Nat.zero_le (sr2lvkpfrccbZ L W N es nP * sr2lvkpfrccbX L W η N es numR nP)
  have z7 := Nat.zero_le (numR * nP)
  have hY : 2 ^ sr2lvkpfrccbKB L W η N es + sr2lvkpfrccbKB L W η N es +
      2 * sr2lvkpfrccbX L W η N es numR nP + 2 * sr2lvkpfrccbM L W + PBx +
      sr2lvkpT L W η N es * L.nb + L.nb + nP + sr2lvkpfrccmRW L W η N es word + 8 ≤
      sr2lvkpfrccbWB L W η N es numR numJ nP PBx ∧
      sr2lvkpfrccbPA L W η N es ≤ sr2lvkpfrccbWB L W η N es numR numJ nP PBx := by
    unfold sr2lvkpfrccbWB sr2lvkpfrccbY
    constructor <;> linarith
  exact ⟨hW.trans' (Nat.cast_le.mpr hY.1), hW.trans' (Nat.cast_le.mpr hY.2)⟩

theorem sr2lvkpfrccs_ci {c t nb : ℕ} (hc : c < t * nb) : c % nb < nb ∧ c ≤ t * nb := by
  have hnb : 0 < nb := Nat.pos_of_ne_zero (by rintro rfl; simp at hc)
  exact ⟨Nat.mod_lt _ hnb, hc.le⟩

set_option maxHeartbeats 4000000 in
/-- **DIGA** at the instance. -/
theorem sr2lvkpfrccs_ptA (hWc : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W))
    {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d D : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog
      (sr2lvkpfrdPtE (sr2lvkpfrmtRs L W) (sr2lvkpfrmtLcT L W) (sr2lvkpfrmtIsPT L W) L.nb 15
        sr2lvkpfrdAcuF)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {PBx CTX DIGA TEND TAB PAR ROW POOL BIN : ℕ}
    (hI : Sr2lvkpfrccbIn S L W η N es word π numR μ CTX PAR ROW POOL BIN)
    (hL : Sr2lvkpfrccbLay L.nb numR numJ nP PBx CTX DIGA TEND PAR ROW POOL BIN)
    (hT1 : DIGA ≤ TAB) (hT2 : TAB + numR * nP * (sr2lvkpT L W η N es * L.nb) ≤ TEND)
    (hnP : 1 ≤ nP)
    (hD : 5 + sr2lnkrexDep (sr2lvkpfrdPtE (sr2lvkpfrmtRs L W) (sr2lvkpfrmtLcT L W)
      (sr2lvkpfrmtIsPT L W) L.nb 15 sr2lvkpfrdAcuF) ≤ D) (hsp : PBx + D ≤ lim.space)
    (hnn : numR * nP ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hW : ((sr2lvkpfrccbWB L W η N es numR numJ nP PBx : ℕ) : ℤ) ≤ lim.word) :
    Sr2lvkpfrccSt lim P p (d + 1) (Sr2lvkpfrccU PBx CTX DIGA TEND) μ numR nP
      (sr2lvkpT L W η N es * L.nb) TAB PBx CTX
      (sr2lkrf2T numR nP (sr2lvkpT L W η N es * L.nb) (sr2lvkpfrccbTA L W η N es numR nP))
      (sr2lvkpfrccmDA L W η N es word) := by
  intro μ0 hag
  obtain ⟨hS, h2, h3, h4, h5, h6, h7, hBR, -⟩ := sr2lvkpfrccb_in_of hI hL hag
  obtain ⟨⟨-, -, -, p7, -, -, -, -, -, p18, -⟩, pG⟩ := sr2lvkpfrmt_par hS word
  obtain ⟨lP, lC, lD, lT, lR, -⟩ := hL
  obtain ⟨-, hXv⟩ := sr2lvkpfrccb_X L W η N es word (numR := numR) (nP := nP)
  obtain ⟨hM, hTl⟩ := sr2lvkpfrccb_M L W
  have hLc := hTl _ (List.mem_cons_self ..)
  have hIs := hTl _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨hK0, -, -, hkk, -⟩ := sr2lvkpfrccb_KB L W η N es word
  obtain ⟨hW1, hW2⟩ := sr2lvkpfrccs_ptW (L := L) (W := W) (η := η) (N := N) (es := es) word hW
  have hgR : L.nb ≤ (sr2lvkpfrmtRs L W).length := (sr2lvkpfrmt_Rs_len L W).ge
  exact sr2lvkpfrt_ptA (sr2lvkpfrmtRs L W) (sr2lvkpfrmtLcT L W) (sr2lvkpfrmtIsPT L W) L.nb
    hp hX hE hdiv hpow hlog
    (row := fun v a => (sr2lvkpDat L W η N es word).par.rowN v a)
    (preg := sr2lvkpfrccmPg L W η N es word) (kk := sr2lvkpKk L W η N es)
    h2 h3 h5 p7 p18 (fun g hg => (pG g hg).1) (fun g hg => (pG g hg).2.1)
    (fun v hv a ha => (hBR v hv a ha).2) (sr2lvkpfrccb_tin lP hT1 hT2) (by omega)
    (sr2lvkpfrccb_tin lR hT1 hT2) hgR hnP hM hLc.1 hLc.2 hIs.1 hIs.2 hK0 hkk
    (fun v hv a ha => (hXv v hv a ha).2)
    (fun g hgR hg => (sr2lvkpfrccb_rad L W η N es hWc hBig hg hgR).1)
    (fun g hgR hg => (sr2lvkpfrccb_rad L W η N es hWc hBig hg hgR).2.1)
    (fun g hgR hg => hW2.trans' (Nat.cast_le.mpr
      (sr2lvkpfrccb_rad L W η N es hWc hBig hg hgR).2.2.2.1))
    (by omega) (by omega) hD hsp hnn hsw (by omega) hW1
    (fun v hv a ha c hc => sr2lvkpfrccb_ptT _ (hXv v hv a ha).2 (sr2lvkpfrccs_ci hc).2
      (hkk _ (sr2lvkpfrccs_ci hc).1))

set_option maxHeartbeats 4000000 in
/-- **DIGC** at the instance. -/
theorem sr2lvkpfrccs_ptC (hWc : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W))
    {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d D : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog
      (sr2lvkpfrdPtE (sr2lvkpfrmtRs L W) (sr2lvkpfrmtLcT L W) (sr2lvkpfrmtIsPT L W) L.nb 16
        sr2lvkpfrdCuF)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {PBx CTX DIGA TEND TAB PAR ROW POOL BIN : ℕ}
    (hI : Sr2lvkpfrccbIn S L W η N es word π numR μ CTX PAR ROW POOL BIN)
    (hL : Sr2lvkpfrccbLay L.nb numR numJ nP PBx CTX DIGA TEND PAR ROW POOL BIN)
    (hT1 : DIGA ≤ TAB) (hT2 : TAB + numR * nP * (sr2lvkpT L W η N es * L.nb) ≤ TEND)
    (hnP : 1 ≤ nP)
    (hD : 5 + sr2lnkrexDep (sr2lvkpfrdPtE (sr2lvkpfrmtRs L W) (sr2lvkpfrmtLcT L W)
      (sr2lvkpfrmtIsPT L W) L.nb 16 sr2lvkpfrdCuF) ≤ D) (hsp : PBx + D ≤ lim.space)
    (hnn : numR * nP ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hW : ((sr2lvkpfrccbWB L W η N es numR numJ nP PBx : ℕ) : ℤ) ≤ lim.word) :
    Sr2lvkpfrccSt lim P p (d + 1) (Sr2lvkpfrccU PBx CTX DIGA TEND) μ numR nP
      (sr2lvkpT L W η N es * L.nb) TAB PBx CTX
      (sr2lkrf2T numR nP (sr2lvkpT L W η N es * L.nb) (sr2lvkpfrccbTA L W η N es numR nP))
      (sr2lvkpfrccmDC L W η N es word) := by
  intro μ0 hag
  obtain ⟨hS, h2, h3, h4, h5, h6, h7, hBR, -⟩ := sr2lvkpfrccb_in_of hI hL hag
  obtain ⟨⟨-, -, -, p7, -, -, -, -, -, p18, -⟩, pG⟩ := sr2lvkpfrmt_par hS word
  obtain ⟨lP, lC, lD, lT, lR, -⟩ := hL
  obtain ⟨-, hXv⟩ := sr2lvkpfrccb_X L W η N es word (numR := numR) (nP := nP)
  obtain ⟨hM, hTl⟩ := sr2lvkpfrccb_M L W
  have hLc := hTl _ (List.mem_cons_self ..)
  have hIs := hTl _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨hK0, -, -, hkk, -⟩ := sr2lvkpfrccb_KB L W η N es word
  obtain ⟨hW1, hW2⟩ := sr2lvkpfrccs_ptW (L := L) (W := W) (η := η) (N := N) (es := es) word hW
  have hgR : L.nb ≤ (sr2lvkpfrmtRs L W).length := (sr2lvkpfrmt_Rs_len L W).ge
  exact sr2lvkpfrt_ptC (sr2lvkpfrmtRs L W) (sr2lvkpfrmtLcT L W) (sr2lvkpfrmtIsPT L W) L.nb
    hp hX hE hdiv hpow hlog
    (row := fun v a => (sr2lvkpDat L W η N es word).par.rowN v a)
    (preg := sr2lvkpfrccmPg L W η N es word) (kk := sr2lvkpKk L W η N es)
    h2 h3 h5 p7 p18 (fun g hg => (pG g hg).1) (fun g hg => (pG g hg).2.1)
    (fun v hv a ha => (hBR v hv a ha).2) (sr2lvkpfrccb_tin lP hT1 hT2) (by omega)
    (sr2lvkpfrccb_tin lR hT1 hT2) hgR hnP hM hLc.1 hLc.2 hIs.1 hIs.2 hK0 hkk
    (fun v hv a ha => (hXv v hv a ha).2)
    (fun g hgR hg => (sr2lvkpfrccb_rad L W η N es hWc hBig hg hgR).2.1)
    (fun g hgR hg => hW2.trans' (Nat.cast_le.mpr
      (sr2lvkpfrccb_rad L W η N es hWc hBig hg hgR).2.2.2.2.1))
    (by omega) (by omega) hD hsp hnn hsw (by omega) hW1
    (fun v hv a ha c hc => sr2lvkpfrccb_ptT _ (hXv v hv a ha).2 (sr2lvkpfrccs_ci hc).2
      (hkk _ (sr2lvkpfrccs_ci hc).1))

end Stages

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
# Projected wFrame: frame tables from a (pre, dig) table pair (`ModSr2LayVisKindProjRamFrTbC`)

Prefix `sr2lvkpfrt`. `sr2lvkpfrt_tab`: `sr2lkrft_meets` (ModSr2LayAffineKindRamFrT) with
`n = n1·n2` entries, when the prefix table `PRE` and the digit table `DIG` are given in the
two-index layout written by `sr2lkrf2` (pre: `nc = 1`; dig: `nc = t·nb`, entry `s·nb + g`), and
`RAD[g] = bs[g]` with `|bs| = nb`. Result:
`TAB[l₁·n2 + l₂] = sr2lnkfEnc bs t (fpre l₁ l₂ 0) (fun s g => fdig l₁ l₂ (s·nb + g))`.
Generic in `bs`; the BIN / ROW / MID tables take `bs = sr2lnkfA / sr2lnkfC / sr2lnkfB ent`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lvkpfrt_qr {l₁ l₂ n2 : ℕ} (hl₂ : l₂ < n2) :
    (l₁ * n2 + l₂) / n2 = l₁ ∧ (l₁ * n2 + l₂) % n2 = l₂ :=
  (Nat.div_mod_unique (by omega)).2 ⟨by ring, hl₂⟩

set_option maxHeartbeats 1000000 in
/-- **A frame table from a (pre, dig) pair** in the two-index layout. -/
theorem sr2lvkpfrt_tab {lim : Limits} {P : Program} {p iH d : ℕ}
    (hp : P[p]? = some (sr2lkrftBody iH)) (hH : P[iH]? = some sr2lkrfhBody)
    {μ : ℕ → ℤ} {bs : List ℕ} {n1 n2 nb t PRE DIG RAD TAB : ℕ}
    {fpre fdig : ℕ → ℕ → ℕ → ℕ} (hbs : bs.length = nb)
    (hpos : ∀ g < nb, 0 < bs.getD g 1)
    (hrad : ∀ g < nb, μ (RAD + g) = ((bs.getD g 1 : ℕ) : ℤ))
    (hpre : ∀ l₁ < n1, ∀ l₂ < n2, ∀ c < 1, μ (PRE + (l₁ * n2 + l₂) * 1 + c) = (fpre l₁ l₂ c : ℤ))
    (hdig : ∀ l₁ < n1, ∀ l₂ < n2, ∀ c < t * nb,
      μ (DIG + (l₁ * n2 + l₂) * (t * nb) + c) = (fdig l₁ l₂ c : ℤ))
    (hsp1 : DIG + n1 * n2 * (t * nb) ≤ lim.space) (hsp2 : RAD + nb ≤ lim.space)
    (hsp3 : PRE + n1 * n2 ≤ lim.space) (hsp4 : TAB + n1 * n2 ≤ lim.space)
    (ht : t ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hV : ∀ l₁ < n1, ∀ l₂ < n2,
      (sr2lnkfEnc bs t (fpre l₁ l₂ 0) (fun s g => fdig l₁ l₂ (s * nb + g)) : ℤ) ≤ lim.word)
    (hd1 : DIG + n1 * n2 * (t * nb) ≤ TAB ∨ TAB + n1 * n2 ≤ DIG)
    (hd2 : RAD + nb ≤ TAB ∨ TAB + n1 * n2 ≤ RAD)
    (hd3 : PRE + n1 * n2 ≤ TAB ∨ TAB + n1 * n2 ≤ PRE) :
    Meets lim P p d [((n1 * n2 : ℕ) : ℤ), (PRE : ℤ), (DIG : ℤ), (t : ℤ), (nb : ℤ), (RAD : ℤ),
        (TAB : ℤ)] μ (sr2lkrftT (n1 * n2) t nb)
      (fun _ μ' => (∀ l₁ < n1, ∀ l₂ < n2, μ' (TAB + (l₁ * n2 + l₂)) =
          (sr2lnkfEnc bs t (fpre l₁ l₂ 0) (fun s g => fdig l₁ l₂ (s * nb + g)) : ℤ)) ∧
        ∀ a, (a < TAB ∨ TAB + n1 * n2 ≤ a) → μ' a = μ a) := by
  subst hbs
  have hpos' : 0 < n2 ∨ n1 * n2 = 0 := by
    rcases Nat.eq_zero_or_pos n2 with h | h
    · exact Or.inr (by rw [h, Nat.mul_zero])
    · exact Or.inl h
  have key : ∀ i < n1 * n2, 0 < n2 ∧ i / n2 < n1 ∧ i % n2 < n2 ∧ i / n2 * n2 + i % n2 = i := by
    intro i hi
    have hn2 : 0 < n2 := by
      rcases hpos' with h | h
      · exact h
      · omega
    exact ⟨hn2, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi), Nat.mod_lt _ hn2,
      Nat.div_add_mod' i n2⟩
  have H := sr2lkrft_meets (lim := lim) (μ := μ) (bs := bs) (n := n1 * n2) (t := t) (PRE := PRE)
    (DIG := DIG) (RAD := RAD) (TAB := TAB) (pre := fun i => fpre (i / n2) (i % n2) 0)
    (dig := fun i s g => fdig (i / n2) (i % n2) (s * bs.length + g)) hp hH hpos hrad
    (fun i hi => by
      obtain ⟨_, h1, h2, h3⟩ := key i hi
      have := hpre _ h1 _ h2 0 Nat.one_pos
      rwa [h3, Nat.mul_one, Nat.add_zero] at this)
    (fun i hi s hs g hg => by
      obtain ⟨_, h1, h2, h3⟩ := key i hi
      have hsg : s * bs.length + g < t * bs.length := by
        have := Nat.mul_le_mul_right bs.length (show s + 1 ≤ t by omega)
        rw [Nat.add_mul, one_mul] at this; omega
      have := hdig _ h1 _ h2 _ hsg
      rwa [h3, ← Nat.add_assoc] at this)
    hsp1 hsp2 hsp3 hsp4 ht hsw hd
    (fun i hi => by
      obtain ⟨_, h1, h2, _⟩ := key i hi
      exact hV _ h1 _ h2) hd1 hd2 hd3
  refine H.mono le_rfl fun r μ' ⟨h1, h2⟩ => ⟨fun l₁ hl₁ l₂ hl₂ => ?_, h2⟩
  have hi : l₁ * n2 + l₂ < n1 * n2 := by have := sr2lvkdsl_mul n2 hl₁; omega
  obtain ⟨q1, q2⟩ := sr2lvkpfrt_qr (l₁ := l₁) hl₂
  have := h1 _ hi
  simp only [q1, q2] at this
  exact this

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
# Projected wFrame: the donor digit table stage (`ModSr2LayVisKindProjRamFrTbB`)

Prefix `sr2lvkpfrt`. **DIGB** `sr2lvkpfrt_dn`: `sr2lkrf2_meets` with
`e = sr2lvkpfrpE Rs LcT IsPT AbT YcT FcT nb` over donors `numR × numJ × (t·nb)`
(`a = POOL[j]`, entry `c = s·nb + g`), value `sr2lvkpfrtDnV` (the value of `sr2lvkpfrp_dn`).
The group cells `PAR[39..42 + 16 g]`, `g < nb`, lie in `[PAR, PAR + LP)`, `39 + 16 nb ≤ LP`.

**MID** `sr2lvkpfrt_midT`: MPRE (`sr2lvkpfrt_mp`) + DIGB, groups `bs = sr2lnkfB ent`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- **The donor digit value** of entry `c` (row word `x`, pool entry `a`). -/
def sr2lvkpfrtDnV (Rs : List Sr2IncRec) (LcT IsPT AbT YcT FcT : List ℕ)
    (nb nK FF NOd FOd nKr RW0 RW1 RW2 : ℕ) (pr0 pr1 pr2 kk : ℕ → ℕ) (x a c : ℕ) : ℕ :=
  if h : c % nb < Rs.length then
    sr2itEncD (AbT.getD (c % nb) 0) (sr2lvkpfrnV Rs[c % nb] (AbT.getD (c % nb) 0)
      (IsPT.getD (c % nb) 0) x (a % 2 ^ nK) a (NOd + c / nb * RW0 + pr0 (c % nb))
      (LcT.getD (c % nb) 0) (nKr + c / nb * RW2 + pr2 (c % nb))
      (nK + FF + FOd + c / nb * RW1 + pr1 (c % nb)) (YcT.getD (c % nb) 0)
      (FcT.getD (c % nb) 0)) (kk (c % nb))
  else 0

set_option maxHeartbeats 4000000 in
/-- **DIGB** (donor digits). -/
theorem sr2lvkpfrt_dn (Rs : List Sr2IncRec) (LcT IsPT AbT YcT FcT : List ℕ) (nb : ℕ)
    {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d D : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog
      (sr2lvkpfrpE Rs LcT IsPT AbT YcT FcT nb)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {numR numJ nP t TAB PB CTX PAR ROW POOL LP : ℕ}
    {nK FF NOd FOd nKr RW0 RW1 RW2 M KB X tE : ℕ}
    {row : ℕ → ℕ → ℕ} {pool pr0 pr1 pr2 kk : ℕ → ℕ}
    (hc2 : μ (CTX + 2) = PAR) (hc3 : μ (CTX + 3) = ROW) (hc4 : μ (CTX + 4) = POOL)
    (hc5 : μ (CTX + 5) = nP)
    (hnK : μ (PAR + 3) = nK) (hFF : μ (PAR + 6) = FF) (hNOd : μ (PAR + 7) = NOd)
    (hFOd : μ (PAR + 8) = FOd) (hnKr : μ (PAR + 11) = nKr)
    (hR0 : μ (PAR + 18) = RW0) (hR1 : μ (PAR + 19) = RW1) (hR2 : μ (PAR + 20) = RW2)
    (hkk : ∀ g < nb, μ (PAR + 39 + 16 * g) = kk g)
    (hp0 : ∀ g < nb, μ (PAR + 40 + 16 * g) = pr0 g)
    (hp1 : ∀ g < nb, μ (PAR + 41 + 16 * g) = pr1 g)
    (hp2 : ∀ g < nb, μ (PAR + 42 + 16 * g) = pr2 g)
    (hrow : ∀ v < numR, ∀ a < nP, μ (ROW + (v * nP + a)) = row v a)
    (hpool : ∀ j < numJ, μ (POOL + j) = pool j) (hpP : ∀ j < numJ, pool j < nP)
    (hIP : Sr2lvkpfrtIn CTX TAB (numR * numJ * (t * nb)) PB PAR LP) (hLP : 39 + 16 * nb ≤ LP)
    (hIR : Sr2lvkpfrtIn CTX TAB (numR * numJ * (t * nb)) PB ROW (numR * nP))
    (hIQ : Sr2lvkpfrtIn CTX TAB (numR * numJ * (t * nb)) PB POOL numJ)
    (hgR : nb ≤ Rs.length) (hnP : 1 ≤ nP)
    (hM : sr2lkrfrM Rs ≤ M)
    (hT : ∀ l ∈ [LcT, IsPT, AbT, YcT, FcT], (∀ y ∈ l, y ≤ M) ∧ l.length ≤ M)
    (hAb1 : ∀ g < nb, 1 ≤ AbT.getD g 0)
    (hRA : ∀ g (hg : g < Rs.length), g < nb → 1 ≤ Rs[g].A)
    (hRB : ∀ g (hg : g < Rs.length), g < nb → 1 ≤ Rs[g].B)
    (hK0 : ∀ s < t, ∀ g < nb, NOd + s * RW0 + pr0 g + kk g * LcT.getD g 0 ≤ KB)
    (hK1 : ∀ s < t, ∀ g < nb, nKr + s * RW2 + pr2 g + kk g * YcT.getD g 0 ≤ KB)
    (hK2 : ∀ s < t, ∀ g < nb, nK + FF + FOd + s * RW1 + pr1 g + kk g * FcT.getD g 0 ≤ KB)
    (hkkB : ∀ g < nb, kk g ≤ KB)
    (hrX : ∀ v < numR, ∀ a < nP, row v a ≤ X) (hpX : ∀ j < numJ, pool j ≤ X)
    (hDW : ∀ g < nb, ((AbT.getD g 0 ^ kk g : ℕ) : ℤ) ≤ lim.word)
    (hCT : CTX + 8 ≤ TAB) (hTP : TAB + numR * numJ * (t * nb) ≤ PB)
    (hD : 5 + sr2lnkrexDep (sr2lvkpfrpE Rs LcT IsPT AbT YcT FcT nb) ≤ D)
    (hsp : PB + D ≤ lim.space) (hnn : numR * numJ ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hW : ((2 ^ KB + KB + 2 * X + 2 * M + PB + t * nb + nb + nP + RW0 + RW1 + RW2 + 2 ^ M +
      sr2lvkpfrnKM M + 8 : ℕ) : ℤ) ≤ lim.word)
    (htE : ∀ c < t * nb, sr2lvkpfrpT Rs X KB M c nb (kk (c % nb)) ≤ tE) :
    Meets lim P p d [(numR : ℤ), (numJ : ℤ), ((t * nb : ℕ) : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ)]
      μ (sr2lkrf2T numR numJ (t * nb) tE)
      fun res μ' => res = 0 ∧
        (∀ l₁ < numR, ∀ l₂ < numJ, ∀ c < t * nb, μ' (TAB + (l₁ * numJ + l₂) * (t * nb) + c) =
          (sr2lvkpfrtDnV Rs LcT IsPT AbT YcT FcT nb nK FF NOd FOd nKr RW0 RW1 RW2 pr0 pr1 pr2 kk
            (row l₁ (pool l₂)) (pool l₂) c : ℤ)) ∧
        ∀ a, Sr2lkrf2Out CTX TAB (numR * numJ * (t * nb)) PB a → μ' a = μ a := by
  have hR := sr2lvkpfrt_rec hCT hTP
  refine sr2lkrf2_meets (f := fun l₁ l₂ c => sr2lvkpfrtDnV Rs LcT IsPT AbT YcT FcT nb nK FF NOd
      FOd nKr RW0 RW1 RW2 pr0 pr1 pr2 kk (row l₁ (pool l₂)) (pool l₂) c)
    hp hX hE hdiv hpow hlog (by omega) hTP hD hsp hnn hsw hd ?_
  intro l₁ hl₁ l₂ hl₂ c hc ν hag h0 h1
  have hpl := hpP l₂ hl₂
  have hi := sr2lvkpfrt_idx hl₁ hpl
  obtain ⟨hnb, hci, hg, hs⟩ := sr2lvkpfrt_ci hc
  have hgR' : c % nb < Rs.length := by omega
  have hKB2 : 0 < 2 ^ KB := Nat.two_pow_pos _
  have hM2 : 0 < 2 ^ M := Nat.two_pow_pos _
  have G := sr2lvkpfrp_dn (W := lim.word) (S := lim.space) (D := D) Rs LcT IsPT AbT YcT FcT nb
    (M := M) (KB := KB) (X := X) (nc := t * nb) (OUT := TAB + (l₁ * numJ + l₂) * (t * nb))
    hci hg hgR' hnP h0 h1
    (sr2lvkpfrt_get hag hR (by omega) (by omega) hc2)
    (sr2lvkpfrt_get hag hR (by omega) (by omega) hc3)
    (sr2lvkpfrt_get hag hR (by omega) (by omega) hc4)
    (sr2lvkpfrt_get hag hR (by omega) (by omega) hc5)
    (sr2lvkpfrt_get hag hIQ (by omega) (by omega) (hpool l₂ hl₂))
    (sr2lvkpfrt_get hag hIR (by omega) (by omega) (hrow l₁ hl₁ _ hpl))
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) hnK)
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) hFF)
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) hNOd)
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) hFOd)
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) hnKr)
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) hR0)
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) hR1)
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) hR2)
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) (hkk _ hg))
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) (hp0 _ hg))
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) (hp1 _ hg))
    (sr2lvkpfrt_get hag hIP (by omega) (by omega) (hp2 _ hg))
    (by omega) (sr2lvkpfrt_lt hIP (by omega) (by omega)) (sr2lvkpfrt_lt hIR (by omega) (by omega))
    (sr2lvkpfrt_lt hIQ (by omega) (by omega)) (by omega) hM hT (hAb1 _ hg) (hRA _ hgR' hg)
    (hRB _ hgR' hg) (hK0 _ hs _ hg) (hK1 _ hs _ hg) (hK2 _ hs _ hg) (hkkB _ hg)
    (hrX l₁ hl₁ _ hpl) (hpX l₂ hl₂) (hW.trans' (Nat.cast_le.mpr (by omega))) (hDW _ hg)
  have hv : sr2lvkpfrtDnV Rs LcT IsPT AbT YcT FcT nb nK FF NOd FOd nKr RW0 RW1 RW2 pr0 pr1 pr2 kk
      (row l₁ (pool l₂)) (pool l₂) c =
      sr2itEncD (AbT.getD (c % nb) 0) (sr2lvkpfrnV Rs[c % nb] (AbT.getD (c % nb) 0)
        (IsPT.getD (c % nb) 0) (row l₁ (pool l₂)) (pool l₂ % 2 ^ nK) (pool l₂)
        (NOd + c / nb * RW0 + pr0 (c % nb)) (LcT.getD (c % nb) 0)
        (nKr + c / nb * RW2 + pr2 (c % nb)) (nK + FF + FOd + c / nb * RW1 + pr1 (c % nb))
        (YcT.getD (c % nb) 0) (FcT.getD (c % nb) 0)) (kk (c % nb)) := by
    unfold sr2lvkpfrtDnV; simp only [hgR', ↓reduceDIte]
  rw [hv]
  exact G.mono (htE c hc)



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Projected wFrame core, Proc C at the instance: the donor tables match the frame (`ModSr2LayVisKindProjRamFrCcMb`)

Prefix `sr2lvkpfrccm` (file FrCcMb). Pure math. The values of the MPRE and DIGB stages at the
projected instance (`sr2lvkpfrccmOB/DB`, pool `sr2lvkpfrccmPool π`) and the matching fact
`sr2lvkpfrccm_hmB`: `sr2lnkfEnc (sr2lnkfB ent) t (OB v j 0) (DB v j (s·nb + g)) = F.mid v j`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Inst

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)
  (word : ℕ → ℕ)

/-- DIGB at the instance. -/
noncomputable def sr2lvkpfrccmDB {numJ nP : ℕ} (π : Fin numJ → Fin nP) (l₁ l₂ c : ℕ) : ℕ :=
  sr2lvkpfrtDnV (sr2lvkpfrmtRs L W) (sr2lvkpfrmtLcT L W) (sr2lvkpfrmtIsPT L W)
    (sr2lvkpfrmtAbT L W) (sr2lvkpfrmtYcT L W) (sr2lvkpfrmtFcT L W) L.nb
    (sr2lvkpGd L W N es).nK (sr2lvkpGd L W N es).FF (sr2lvkpGd L W N es).NO
    (sr2lvkpGd L W N es).FO (sr2lvkpNKr L W η N es) (sr2lvkpfrccmRW L W η N es word)
    (sr2lvkpRepW L W η N es (sr2lvkpFc L W)) (sr2lvkpRepW L W η N es (sr2lvkpYc L W))
    (sr2lvkpfrccmPg L W η N es word) (sr2lvkpfrmtPreS L W η N es (sr2lvkpFc L W))
    (sr2lvkpfrmtPreS L W η N es (sr2lvkpYc L W)) (sr2lvkpKk L W η N es)
    ((sr2lvkpDat L W η N es word).par.rowN l₁ (sr2lvkpfrccmPool π l₂)) (sr2lvkpfrccmPool π l₂) c

end Inst

section Match

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- **Matching, middles.** -/
theorem sr2lvkpfrccm_hmB (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (v : Fin numR) (j : Fin numJ) :
    sr2lnkfEnc (sr2lnkfB (sr2lvkpEnt L W η N es)) (sr2lvkpT L W η N es)
      (sr2lvkpfrccmOB L W η N es π v j 0)
      (fun s g => sr2lvkpfrccmDB L W η N es (sr2lvkpWord L W η N es φ) π v j (s * L.nb + g)) =
      ((sr2lvkpFrameOf L W η N es π φ).mid v j).val := by
  refine sr2lvkpfrccm_enc_congr ?_ ?_
  · unfold sr2lvkpfrccmOB
    rw [sr2lvkpfrccm_pool π j]
    exact sr2lvkpfrmt_mpre L W η N es (sr2lvkpWord L W η N es φ) π v j
  intro s hs g hg
  rw [sr2lvkpfrccm_lenB] at hg
  have hgR : g < (sr2lvkpfrmtRs L W).length := by rw [sr2lvkpfrmt_Rs_len]; exact hg
  obtain ⟨e1, e2⟩ := sr2lvkpfrccm_ci (s := s) hg
  have := sr2lvkpfrmt_abu L W η N es (sr2lvkpWord L W η N es φ) hW hBig π v j hs hg hgR
  unfold sr2lvkpfrccmDB sr2lvkpfrtDnV
  simp only [e1, e2, hgR, ↓reduceDIte, sr2lvkpfrccm_pool π j]
  exact this

end Match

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
# Projected wFrame core, Proc C at the instance: the donor digit stage (`ModSr2LayVisKindProjRamFrCcSb`)

Prefix `sr2lvkpfrccs` (file FrCcSb; the named time `sr2lvkpfrccbT` and depth `sr2lvkpfrccbD` of
Proc C also live here, they need the donor expression). DIGB (`sr2lvkpfrt_dn`) as a
`Sr2lvkpfrccSt` fact at the projected instance (value `sr2lvkpfrccmDB`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lvkpfrccb_pT (Rs : List Sr2IncRec) {X KB M ci CI nb kk K : ℕ}
    (hc : ci ≤ CI) (hk : kk ≤ K) :
    sr2lvkpfrpT Rs X KB M ci nb kk ≤ sr2lvkpfrpT Rs X KB M CI nb K := by
  have h1 := sr2lvkpfrccb_divT (b := nb) hc
  have h3 := sr2lvkpfrccb_encT hk (le_refl (sr2lvkpfrnDigT Rs X KB M))
  unfold sr2lvkpfrpT; omega


section Named

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- Entry time of DIGB. -/
noncomputable def sr2lvkpfrccbTB (numR nP : ℕ) : ℕ :=
  sr2lvkpfrpT (sr2lvkpfrmtRs L W) (sr2lvkpfrccbX L W η N es numR nP) (sr2lvkpfrccbKB L W η N es)
    (sr2lvkpfrccbM L W) (sr2lvkpT L W η N es * L.nb) L.nb (sr2lvkpfrccbKB L W η N es)


/-- **The time of Proc C** at the instance. -/
noncomputable def sr2lvkpfrccbT (numR numJ nP : ℕ) : ℕ :=
  sr2lvkpfrccT
    (sr2lkrf2T numR nP (sr2lvkpT L W η N es * L.nb) (sr2lvkpfrccbTA L W η N es numR nP))
    (sr2lkrf2T numR nP (sr2lvkpT L W η N es * L.nb) (sr2lvkpfrccbTA L W η N es numR nP))
    (sr2lkrf2T numR numJ (sr2lvkpT L W η N es * L.nb) (sr2lvkpfrccbTB L W η N es numR nP))
    (sr2lkrf2T numR nP 1 (sr2lvkpfrccbTO L W η N es numR nP))
    (sr2lkrf2T numR nP 1 (sr2lvkpfrccbTR L W η N es numR nP))
    (sr2lkrf2T numR nP 1 200)
    (sr2lkrf2T numR numJ 1 (sr2lvkpfrccbTM L W η N es numJ nP))


/-- The expression depth of the seven stages. -/
noncomputable def sr2lvkpfrccbD : ℕ :=
  5 + sr2lnkrexDep (sr2lvkpfrdPtE (sr2lvkpfrmtRs L W) (sr2lvkpfrmtLcT L W) (sr2lvkpfrmtIsPT L W)
      L.nb 15 sr2lvkpfrdAcuF) +
    sr2lnkrexDep (sr2lvkpfrdPtE (sr2lvkpfrmtRs L W) (sr2lvkpfrmtLcT L W) (sr2lvkpfrmtIsPT L W)
      L.nb 16 sr2lvkpfrdCuF) +
    sr2lnkrexDep (sr2lvkpfrpE (sr2lvkpfrmtRs L W) (sr2lvkpfrmtLcT L W) (sr2lvkpfrmtIsPT L W)
      (sr2lvkpfrmtAbT L W) (sr2lvkpfrmtYcT L W) (sr2lvkpfrmtFcT L W) L.nb) +
    sr2lnkrexDep sr2lvkpfrsOutE + sr2lnkrexDep sr2lvkpfrsRpE + sr2lnkrexDep sr2lvkpfrsClE +
    sr2lnkrexDep sr2lvkpfrsMpE


end Named

section Stages

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ} {N : ℕ}
  {es : List ℕ} {word : ℕ → ℕ} {numR numJ nP : ℕ} {π : Fin numJ → Fin nP}

theorem sr2lvkpfrccs_dnW (word : ℕ → ℕ) {lim : Limits} {numR numJ nP PBx : ℕ}
    (hW : ((sr2lvkpfrccbWB L W η N es numR numJ nP PBx : ℕ) : ℤ) ≤ lim.word) :
    ((2 ^ sr2lvkpfrccbKB L W η N es + sr2lvkpfrccbKB L W η N es +
      2 * sr2lvkpfrccbX L W η N es numR nP + 2 * sr2lvkpfrccbM L W + PBx +
      sr2lvkpT L W η N es * L.nb + L.nb + nP + sr2lvkpfrccmRW L W η N es word +
      sr2lvkpRepW L W η N es (sr2lvkpFc L W) + sr2lvkpRepW L W η N es (sr2lvkpYc L W) +
      2 ^ sr2lvkpfrccbM L W + sr2lvkpfrnKM (sr2lvkpfrccbM L W) + 8 : ℕ) : ℤ) ≤ lim.word := by
  have hK := sr2lvkpfrccb_KB2 L W η N es word
  have z1 := Nat.zero_le (numR * numJ)
  have z2 := Nat.zero_le (sr2lvkpT L W η N es * L.nb)
  have z3 := Nat.zero_le ((numJ + 1) * (2 ^ (sr2lvkpGd L W N es).FO * (nP + 1)))
  have z4 := Nat.zero_le (2 ^ sr2lvkpfrccbKB L W η N es)
  have z5 := Nat.zero_le (2 ^ sr2lvkpfrccbM L W)
  have z6 := Nat.zero_le (sr2lvkpfrccbZ L W N es nP * sr2lvkpfrccbX L W η N es numR nP)
  have z7 := Nat.zero_le (numR * nP)
  refine hW.trans' (Nat.cast_le.mpr ?_)
  unfold sr2lvkpfrccbWB sr2lvkpfrccbY
  linarith

set_option maxHeartbeats 8000000 in
/-- **DIGB** at the instance. -/
theorem sr2lvkpfrccs_dn (hWc : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W))
    {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d D : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog
      (sr2lvkpfrpE (sr2lvkpfrmtRs L W) (sr2lvkpfrmtLcT L W) (sr2lvkpfrmtIsPT L W)
        (sr2lvkpfrmtAbT L W) (sr2lvkpfrmtYcT L W) (sr2lvkpfrmtFcT L W) L.nb)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {PBx CTX DIGA TEND TAB PAR ROW POOL BIN : ℕ}
    (hI : Sr2lvkpfrccbIn S L W η N es word π numR μ CTX PAR ROW POOL BIN)
    (hL : Sr2lvkpfrccbLay L.nb numR numJ nP PBx CTX DIGA TEND PAR ROW POOL BIN)
    (hT1 : DIGA ≤ TAB) (hT2 : TAB + numR * numJ * (sr2lvkpT L W η N es * L.nb) ≤ TEND)
    (hnP : 1 ≤ nP)
    (hD : 5 + sr2lnkrexDep (sr2lvkpfrpE (sr2lvkpfrmtRs L W) (sr2lvkpfrmtLcT L W)
      (sr2lvkpfrmtIsPT L W) (sr2lvkpfrmtAbT L W) (sr2lvkpfrmtYcT L W) (sr2lvkpfrmtFcT L W)
      L.nb) ≤ D) (hsp : PBx + D ≤ lim.space)
    (hnn : numR * numJ ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hW : ((sr2lvkpfrccbWB L W η N es numR numJ nP PBx : ℕ) : ℤ) ≤ lim.word) :
    Sr2lvkpfrccSt lim P p (d + 1) (Sr2lvkpfrccU PBx CTX DIGA TEND) μ numR numJ
      (sr2lvkpT L W η N es * L.nb) TAB PBx CTX
      (sr2lkrf2T numR numJ (sr2lvkpT L W η N es * L.nb) (sr2lvkpfrccbTB L W η N es numR nP))
      (sr2lvkpfrccmDB L W η N es word π) := by
  intro μ0 hag
  obtain ⟨hS, h2, h3, h4, h5, h6, h7, hBR, hQ⟩ := sr2lvkpfrccb_in_of hI hL hag
  obtain ⟨⟨p3, -, p6, p7, p8, -, -, p11, -, p18, p19, p20⟩, pG⟩ := sr2lvkpfrmt_par hS word
  obtain ⟨lP, lC, lD, lT, lR, -, lQ⟩ := hL
  obtain ⟨hXn, hXv⟩ := sr2lvkpfrccb_X L W η N es word (numR := numR) (nP := nP)
  obtain ⟨hM, hTl⟩ := sr2lvkpfrccb_M L W
  obtain ⟨hK0, hK1, hK2, hkk, -⟩ := sr2lvkpfrccb_KB L W η N es word
  have hgR : L.nb ≤ (sr2lvkpfrmtRs L W).length := (sr2lvkpfrmt_Rs_len L W).ge
  have hrad := fun g (hg : g < L.nb) => sr2lvkpfrccb_rad L W η N es hWc hBig hg (by omega)
  have hW2 : ((sr2lvkpfrccbPA L W η N es : ℕ) : ℤ) ≤ lim.word :=
    (sr2lvkpfrccs_ptW (L := L) (W := W) (η := η) (N := N) (es := es) word hW).2
  exact sr2lvkpfrt_dn (sr2lvkpfrmtRs L W) (sr2lvkpfrmtLcT L W) (sr2lvkpfrmtIsPT L W)
    (sr2lvkpfrmtAbT L W) (sr2lvkpfrmtYcT L W) (sr2lvkpfrmtFcT L W) L.nb
    hp hX hE hdiv hpow hlog
    (row := fun v a => (sr2lvkpDat L W η N es word).par.rowN v a)
    (pool := sr2lvkpfrccmPool π) (pr0 := sr2lvkpfrccmPg L W η N es word)
    (pr1 := sr2lvkpfrmtPreS L W η N es (sr2lvkpFc L W))
    (pr2 := sr2lvkpfrmtPreS L W η N es (sr2lvkpYc L W)) (kk := sr2lvkpKk L W η N es)
    h2 h3 h4 h5 p3 p6 p7 p8 p11 p18 p19 p20 (fun g hg => (pG g hg).1)
    (fun g hg => (pG g hg).2.1) (fun g hg => (pG g hg).2.2.1) (fun g hg => (pG g hg).2.2.2)
    (fun v hv a ha => (hBR v hv a ha).2) hQ (fun j hj => sr2lvkpfrccm_pool_lt π hj)
    (sr2lvkpfrccb_tin lP hT1 hT2) (by omega)
    (sr2lvkpfrccb_tin lR hT1 hT2) (sr2lvkpfrccb_tin lQ hT1 hT2) hgR hnP hM hTl
    (fun g hg => (hrad g hg).2.2.1)
    (fun g hgR hg => (sr2lvkpfrccb_rad L W η N es hWc hBig hg hgR).1)
    (fun g hgR hg => (sr2lvkpfrccb_rad L W η N es hWc hBig hg hgR).2.1)
    hK0 hK1 hK2 hkk (fun v hv a ha => (hXv v hv a ha).2)
    (fun j hj => ((sr2lvkpfrccm_pool_lt π hj).le).trans hXn)
    (fun g hg => hW2.trans' (Nat.cast_le.mpr (hrad g hg).2.2.2.2.2))
    (by omega) (by omega) hD hsp hnn hsw (by omega)
    (sr2lvkpfrccs_dnW (L := L) (W := W) (η := η) (N := N) (es := es) word hW)
    (fun c hc => sr2lvkpfrccb_pT _ (sr2lvkpfrccs_ci hc).2 (hkk _ (sr2lvkpfrccs_ci hc).1))

end Stages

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
# Projected wFrame core, Proc C at the instance (`ModSr2LayVisKindProjRamFrCcI`)

Prefix `sr2lvkpfrcci`. **`sr2lvkpfrcci_meets`**: Proc C (`sr2lvkpfrcc_meets`) with the seven
stages instantiated at the projected instance. Code: the library `sr2lvkpfrcciLib L W b iDiv
iPow iLog` (22 statements at `b`: Proc C, then 7 × [`sr2lkrf2Body`, `sr2lakrfxBody`, expression]
in the order DIGA, DIGC, DIGB, OUTER, RPRE, PCL, MPRE). Inputs `Sr2lvkpfrccbIn` (param block,
record `CTX[2..8)`, BIN/ROW of `(sr2lvkpDat … word).par`, POOL = `π`), layout
`Sr2lvkpfrccbLay` + the table chain, one word bound `(sr2lvkpfrccbWB … : ℤ) ≤ lim.word`, space
`PBx + sr2lvkpfrccbD L W ≤ lim.space`. Time `sr2lvkpfrccbT L W η N es numR numJ nP`.

Post: the seven tables with values `sr2lvkpfrccmDA/DC/DB/OA/OC/PC/OB` (the pre/dig shapes of
Proc D, `sr2lvkpfrcd_meets`) and every cell of `Sr2lvkpfrccU` kept. The matching facts of Proc D
are `sr2lvkpfrccm_hmA/hmC` (ModSr2LayVisKindProjRamFrCcM) and `sr2lvkpfrccm_hmB` (FrCcMb) at
`word = sr2lvkpWord L W η N es φ`; `sr2lvkpfrcci_pcl` turns PCL into Proc D's `hpcl`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The code of Proc C at the instance (22 statements from `b`). -/
noncomputable def sr2lvkpfrcciLib (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (b iDiv iPow iLog : ℕ) : List Stmt :=
  [sr2lvkpfrccBody (b + 1) (b + 4) (b + 7) (b + 10) (b + 13) (b + 16) (b + 19),
   sr2lkrf2Body (b + 2), sr2lakrfxBody (b + 3), sr2lnkrexBody 5 2 iDiv iPow iLog
     (sr2lvkpfrdPtE (sr2lvkpfrmtRs L W) (sr2lvkpfrmtLcT L W) (sr2lvkpfrmtIsPT L W) L.nb 15
       sr2lvkpfrdAcuF),
   sr2lkrf2Body (b + 5), sr2lakrfxBody (b + 6), sr2lnkrexBody 5 2 iDiv iPow iLog
     (sr2lvkpfrdPtE (sr2lvkpfrmtRs L W) (sr2lvkpfrmtLcT L W) (sr2lvkpfrmtIsPT L W) L.nb 16
       sr2lvkpfrdCuF),
   sr2lkrf2Body (b + 8), sr2lakrfxBody (b + 9), sr2lnkrexBody 5 2 iDiv iPow iLog
     (sr2lvkpfrpE (sr2lvkpfrmtRs L W) (sr2lvkpfrmtLcT L W) (sr2lvkpfrmtIsPT L W)
       (sr2lvkpfrmtAbT L W) (sr2lvkpfrmtYcT L W) (sr2lvkpfrmtFcT L W) L.nb),
   sr2lkrf2Body (b + 11), sr2lakrfxBody (b + 12), sr2lnkrexBody 5 2 iDiv iPow iLog sr2lvkpfrsOutE,
   sr2lkrf2Body (b + 14), sr2lakrfxBody (b + 15), sr2lnkrexBody 5 2 iDiv iPow iLog sr2lvkpfrsRpE,
   sr2lkrf2Body (b + 17), sr2lakrfxBody (b + 18), sr2lnkrexBody 5 2 iDiv iPow iLog sr2lvkpfrsClE,
   sr2lkrf2Body (b + 20), sr2lakrfxBody (b + 21), sr2lnkrexBody 5 2 iDiv iPow iLog sr2lvkpfrsMpE]

theorem sr2lvkpfrcci_lib_len (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (b iDiv iPow iLog : ℕ) :
    (sr2lvkpfrcciLib L W b iDiv iPow iLog).length = 22 := rfl


section Main

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ} {N : ℕ}
  {es : List ℕ} {word : ℕ → ℕ} {numR numJ nP : ℕ} {π : Fin numJ → Fin nP}

set_option maxHeartbeats 8000000 in
/-- **Proc C at the projected instance.** -/
theorem sr2lvkpfrcci_meets (hWc : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W))
    {lim : Limits} {P : Program} {b iDiv iPow iLog d : ℕ}
    (hLib : ∀ i < 22, P[b + i]? = (sr2lvkpfrcciLib L W b iDiv iPow iLog)[i]?)
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (hd : d + 3 < lim.depth)
    {μ : ℕ → ℤ} {PBx CTX DIGA DIGC DIGB OUTER RPRE PCL MPRE PAR ROW POOL BIN : ℕ}
    (hI : Sr2lvkpfrccbIn S L W η N es word π numR μ CTX PAR ROW POOL BIN)
    (hL : Sr2lvkpfrccbLay L.nb numR numJ nP PBx CTX DIGA (MPRE + numR * numJ * 1) PAR ROW POOL
      BIN)
    (h12 : DIGA + numR * nP * (sr2lvkpT L W η N es * L.nb) ≤ DIGC)
    (h23 : DIGC + numR * nP * (sr2lvkpT L W η N es * L.nb) ≤ DIGB)
    (h34 : DIGB + numR * numJ * (sr2lvkpT L W η N es * L.nb) ≤ OUTER)
    (h45 : OUTER + numR * nP * 1 ≤ RPRE) (h56 : RPRE + numR * nP * 1 ≤ PCL)
    (h67 : PCL + numR * nP * 1 ≤ MPRE) (hnP : 1 ≤ nP)
    (hsp : PBx + sr2lvkpfrccbD L W ≤ lim.space) (hnn1 : numR * nP ≤ lim.space)
    (hnn2 : numR * numJ ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hW : ((sr2lvkpfrccbWB L W η N es numR numJ nP PBx : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P b d [(numR : ℤ), (numJ : ℤ), (nP : ℤ), ((sr2lvkpT L W η N es * L.nb : ℕ) : ℤ),
        (PBx : ℤ), (CTX : ℤ), (DIGA : ℤ), (DIGC : ℤ), (DIGB : ℤ), (OUTER : ℤ), (RPRE : ℤ),
        (PCL : ℤ), (MPRE : ℤ)] μ
      (sr2lvkpfrccbT L W η N es numR numJ nP)
      fun res μ' => res = 0 ∧
        (∀ l₁ < numR, ∀ l₂ < nP, ∀ c < sr2lvkpT L W η N es * L.nb,
          μ' (DIGA + (l₁ * nP + l₂) * (sr2lvkpT L W η N es * L.nb) + c) =
            (sr2lvkpfrccmDA L W η N es word l₁ l₂ c : ℤ)) ∧
        (∀ l₁ < numR, ∀ l₂ < nP, ∀ c < sr2lvkpT L W η N es * L.nb,
          μ' (DIGC + (l₁ * nP + l₂) * (sr2lvkpT L W η N es * L.nb) + c) =
            (sr2lvkpfrccmDC L W η N es word l₁ l₂ c : ℤ)) ∧
        (∀ l₁ < numR, ∀ l₂ < numJ, ∀ c < sr2lvkpT L W η N es * L.nb,
          μ' (DIGB + (l₁ * numJ + l₂) * (sr2lvkpT L W η N es * L.nb) + c) =
            (sr2lvkpfrccmDB L W η N es word π l₁ l₂ c : ℤ)) ∧
        (∀ l₁ < numR, ∀ l₂ < nP, ∀ c < 1,
          μ' (OUTER + (l₁ * nP + l₂) * 1 + c) = (sr2lvkpfrccmOA L W η N es word nP l₁ l₂ c : ℤ)) ∧
        (∀ l₁ < numR, ∀ l₂ < nP, ∀ c < 1,
          μ' (RPRE + (l₁ * nP + l₂) * 1 + c) = (sr2lvkpfrccmOC L W η N es word l₁ l₂ c : ℤ)) ∧
        (∀ l₁ < numR, ∀ l₂ < nP, ∀ c < 1,
          μ' (PCL + (l₁ * nP + l₂) * 1 + c) = (sr2lvkpfrccmPC nP l₁ l₂ c : ℤ)) ∧
        (∀ l₁ < numR, ∀ l₂ < numJ, ∀ c < 1,
          μ' (MPRE + (l₁ * numJ + l₂) * 1 + c) = (sr2lvkpfrccmOB L W η N es π l₁ l₂ c : ℤ)) ∧
        ∀ a, Sr2lvkpfrccU PBx CTX DIGA (MPRE + numR * numJ * 1) a → μ' a = μ a := by
  have g : ∀ i (hi : i < 22), P[b + i]? = some ((sr2lvkpfrcciLib L W b iDiv iPow iLog)[i]'(by
      rw [sr2lvkpfrcci_lib_len]; exact hi)) := fun i hi => by
    rw [hLib i hi, List.getElem?_eq_getElem]
  obtain ⟨-, lC, -, lT, -⟩ := id hL
  have hw1 : (1 : ℤ) ≤ lim.word := by
    have h1 : 1 ≤ sr2lvkpfrccbWB L W η N es numR numJ nP PBx := by
      unfold sr2lvkpfrccbWB sr2lvkpfrccbY
      exact le_trans (by norm_num : 1 ≤ 16) (Nat.le_add_left 16 _)
    exact le_trans (by exact_mod_cast h1) hW
  refine sr2lvkpfrcc_meets (g 0 (by norm_num)) (by omega) h12 h23 h34 h45 h56 h67 (by omega)
    (by omega) hw1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact sr2lvkpfrccs_ptA hWc hBig (g 1 (by norm_num)) (g 2 (by norm_num)) (g 3 (by norm_num))
      hdiv hpow hlog hI hL le_rfl (by omega) hnP (by unfold sr2lvkpfrccbD; omega) hsp hnn1 hsw hd hW
  · exact sr2lvkpfrccs_ptC hWc hBig (g 4 (by norm_num)) (g 5 (by norm_num)) (g 6 (by norm_num))
      hdiv hpow hlog hI hL (by omega) (by omega) hnP (by unfold sr2lvkpfrccbD; omega) hsp hnn1 hsw hd hW
  · exact sr2lvkpfrccs_dn hWc hBig (g 7 (by norm_num)) (g 8 (by norm_num)) (g 9 (by norm_num))
      hdiv hpow hlog hI hL (by omega) (by omega) hnP (by unfold sr2lvkpfrccbD; omega) hsp hnn2 hsw hd hW
  · exact sr2lvkpfrccs_out (g 10 (by norm_num)) (g 11 (by norm_num)) (g 12 (by norm_num))
      hdiv hpow hlog hI hL (by omega) (by omega) (by unfold sr2lvkpfrccbD; omega) hsp hnn1 hsw hd hW
  · exact sr2lvkpfrccs_rp (g 13 (by norm_num)) (g 14 (by norm_num)) (g 15 (by norm_num))
      hdiv hpow hlog hI hL (by omega) (by omega) (by unfold sr2lvkpfrccbD; omega) hsp hnn1 hsw hd hW
  · exact sr2lvkpfrccs_cl (g 16 (by norm_num)) (g 17 (by norm_num)) (g 18 (by norm_num))
      hdiv hpow hlog hI hL (by omega) (by omega) (by unfold sr2lvkpfrccbD; omega) hsp hnn1 hsw hd hW
  · exact sr2lvkpfrccs_mp (g 19 (by norm_num)) (g 20 (by norm_num)) (g 21 (by norm_num))
      hdiv hpow hlog hI hL (by omega) (by omega) hnP (by unfold sr2lvkpfrccbD; omega) hsp hnn2 hsw hd hW

end Main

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
# Projected wFrame core, Proc D: the frame tables and the frame writer (`ModSr2LayVisKindProjRamFrCd`)

Prefix `sr2lvkpfrcd`. `sr2lvkpfrcdBody nb iT iW`, args `[numR, numJ, nP, t, OUTER, RPRE, MPRE,
DIGA, DIGC, DIGB, RADA, BINI, ROWI, MIDI, PCL, PHI, HD, OUT]`: three frame-table calls
(`sr2lkrftBody` at `iT`, ModSr2LayAffineKindRamFrT)

    BIN: [numR·nP,   OUTER, DIGA, t, nb, RADA,        BINI]
    ROW: [numR·nP,   RPRE,  DIGC, t, nb, RADA + 2 nb, ROWI]
    MID: [numR·numJ, MPRE,  DIGB, t, nb, RADA + nb,   MIDI]

then the frame writer (`sr2lkrfwBody` at `iW`) at `OUT` with the header numbers read from
`HD[0..8)` (`ie, t, nBin, nRow, nMid, nCls, nOut, |Φ|`), tables `BINI, ROWI, MIDI, PCL`, `Φ` at
`PHI`. Returns `END = sr2lkrfwEnd OUT numR numJ nP |Φ|`.

**`sr2lvkpfrcd_meets`** (generic in the frame `F`): with the pre/dig tables in the two-index
layout (`sr2lvkpfrt_tab`), the radices, the matching `sr2lnkfEnc … = F.bin/row/mid`, the classes,
`Φ` and the header, it writes `F` at `OUT` (`Sr2lcFrameLoc`). All inputs lie in `[LO, BINI)`, the
three tables in `[BINI, MIDI + numR·numJ)`, and that whole region is disjoint from the frame.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Proc D. Args `0 numR, 1 numJ, 2 nP, 3 t, 4 OUTER, 5 RPRE, 6 MPRE, 7 DIGA, 8 DIGC, 9 DIGB,
10 RADA, 11 BINI, 12 ROWI, 13 MIDI, 14 PCL, 15 PHI, 16 HD, 17 OUT`; locals `18 numR·nP,
19 numR·numJ, 20 junk`. -/
def sr2lvkpfrcdBody (nb iT iW : ℕ) : Stmt :=
  .set 18 (v 0 *' v 2) ;;
  .set 19 (v 0 *' v 1) ;;
  .call iT [v 18, v 4, v 7, v 3, k nb, v 10, v 11] 20 ;;
  .call iT [v 18, v 5, v 8, v 3, k nb, v 10 +' k (2 * nb), v 12] 20 ;;
  .call iT [v 19, v 6, v 9, v 3, k nb, v 10 +' k nb, v 13] 20 ;;
  .call iW [M (v 16), M (v 16 +' k 1), M (v 16 +' k 2), M (v 16 +' k 3), M (v 16 +' k 4),
    M (v 16 +' k 5), M (v 16 +' k 6), v 0, v 2, v 1, v 11, v 12, v 13, v 14, v 15,
    M (v 16 +' k 7), v 17] 0

/-- Time of Proc D. -/
def sr2lvkpfrcdT (numR numJ nP t nb lΦ : ℕ) : ℕ :=
  2 * sr2lkrftT (numR * nP) t nb + sr2lkrftT (numR * numJ) t nb +
    sr2lkrfwT (numR * nP) (numR * numJ) lΦ + 200

theorem sr2lvkpfrcd_idx {v a n1 n2 : ℕ} (hv : v < n1) (ha : a < n2) : v * n2 + a < n1 * n2 := by
  have := sr2lvkdsl_mul n2 hv; omega

theorem sr2lvkpfrcd_ix {l₁ l₂ c n1 n2 nc : ℕ} (h1 : l₁ < n1) (h2 : l₂ < n2) (h3 : c < nc) :
    (l₁ * n2 + l₂) * nc + c < n1 * n2 * nc := by
  have b := Nat.mul_le_mul_right nc (show l₁ * n2 + l₂ + 1 ≤ n1 * n2 by
    have := sr2lvkdsl_mul n2 h1; omega)
  rw [Nat.add_mul, one_mul] at b
  omega

theorem sr2lvkpfrcd_ld {μ : ℕ → ℤ} {a : ℤ} {b : ℕ} (h : a = (b : ℤ)) {z : ℤ} (hz : μ b = z) :
    μ a.toNat = z := by
  subst h; simpa using hz

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **Proc D meets** its contract. -/
theorem sr2lvkpfrcd_meets {lim : Limits} {P : Program} {p iT iH iW iC d nb : ℕ}
    (hp : P[p]? = some (sr2lvkpfrcdBody nb iT iW))
    (hT : P[iT]? = some (sr2lkrftBody iH)) (hH : P[iH]? = some sr2lkrfhBody)
    (hW : P[iW]? = some (sr2lkrfwBody iC)) (hC : P[iC]? = some sr2lkrfcBody)
    (hd : d + 3 < lim.depth)
    {μ : ℕ → ℤ} {numR numJ nP t : ℕ} {menu : List (List IncFactor × ℕ)}
    {F : Sr2lcFrame numR numJ nP} {ie : ℕ}
    {OUTER RPRE MPRE DIGA DIGC DIGB RADA BINI ROWI MIDI PCL PHI HD OUT LO : ℕ}
    {bsA bsB bsC : List ℕ} {fpA fdA fpC fdC fpB fdB : ℕ → ℕ → ℕ → ℕ}
    -- radices
    (hbA : bsA.length = nb) (hbB : bsB.length = nb) (hbC : bsC.length = nb)
    (hpA : ∀ g < nb, 0 < bsA.getD g 1) (hpB : ∀ g < nb, 0 < bsB.getD g 1)
    (hpC : ∀ g < nb, 0 < bsC.getD g 1)
    (hrA : ∀ g < nb, μ (RADA + g) = ((bsA.getD g 1 : ℕ) : ℤ))
    (hrB : ∀ g < nb, μ (RADA + nb + g) = ((bsB.getD g 1 : ℕ) : ℤ))
    (hrC : ∀ g < nb, μ (RADA + 2 * nb + g) = ((bsC.getD g 1 : ℕ) : ℤ))
    -- pre / dig tables
    (hOA : ∀ l₁ < numR, ∀ l₂ < nP, ∀ c < 1, μ (OUTER + (l₁ * nP + l₂) * 1 + c) = (fpA l₁ l₂ c : ℤ))
    (hDA : ∀ l₁ < numR, ∀ l₂ < nP, ∀ c < t * nb,
      μ (DIGA + (l₁ * nP + l₂) * (t * nb) + c) = (fdA l₁ l₂ c : ℤ))
    (hOC : ∀ l₁ < numR, ∀ l₂ < nP, ∀ c < 1, μ (RPRE + (l₁ * nP + l₂) * 1 + c) = (fpC l₁ l₂ c : ℤ))
    (hDC : ∀ l₁ < numR, ∀ l₂ < nP, ∀ c < t * nb,
      μ (DIGC + (l₁ * nP + l₂) * (t * nb) + c) = (fdC l₁ l₂ c : ℤ))
    (hOB : ∀ l₁ < numR, ∀ l₂ < numJ, ∀ c < 1,
      μ (MPRE + (l₁ * numJ + l₂) * 1 + c) = (fpB l₁ l₂ c : ℤ))
    (hDB : ∀ l₁ < numR, ∀ l₂ < numJ, ∀ c < t * nb,
      μ (DIGB + (l₁ * numJ + l₂) * (t * nb) + c) = (fdB l₁ l₂ c : ℤ))
    -- matching
    (hmA : ∀ (v : Fin numR) (a : Fin nP),
      sr2lnkfEnc bsA t (fpA v a 0) (fun s g => fdA v a (s * nb + g)) = (F.bin (v, a)).val)
    (hmC : ∀ (v : Fin numR) (a : Fin nP),
      sr2lnkfEnc bsC t (fpC v a 0) (fun s g => fdC v a (s * nb + g)) = (F.row (v, a)).val)
    (hmB : ∀ (v : Fin numR) (j : Fin numJ),
      sr2lnkfEnc bsB t (fpB v j 0) (fun s g => fdB v j (s * nb + g)) = (F.mid v j).val)
    (hpcl : ∀ (v : Fin numR) (a : Fin nP), μ (PCL + v.val * nP + a.val) = ((F.cls (v, a)).val : ℤ))
    (hphi : Seg μ PHI F.Φ)
    -- header
    (h0 : μ HD = (ie : ℤ)) (h1 : μ (HD + 1) = (F.t : ℤ)) (h2 : μ (HD + 2) = (F.nBin : ℤ))
    (h3 : μ (HD + 3) = (F.nRow : ℤ)) (h4 : μ (HD + 4) = (F.nMid : ℤ))
    (h5 : μ (HD + 5) = (F.nCls : ℤ)) (h6 : μ (HD + 6) = (F.nOut : ℤ))
    (h7 : μ (HD + 7) = (F.Φ.length : ℤ))
    (hie : menu[ie]? = some F.ent) (hFt : F.t = t)
    (hwB : (F.nBin : ℤ) ≤ lim.word) (hwR : (F.nRow : ℤ) ≤ lim.word)
    (hwM : (F.nMid : ℤ) ≤ lim.word)
    (hwH : (ie : ℤ) ≤ lim.word ∧ (F.nCls : ℤ) ≤ lim.word ∧ (F.nOut : ℤ) ≤ lim.word)
    -- layout: inputs in [LO, BINI), tables BINI < ROWI < MIDI, frame disjoint
    (iOA : LO ≤ OUTER ∧ OUTER + numR * nP ≤ BINI) (iOC : LO ≤ RPRE ∧ RPRE + numR * nP ≤ BINI)
    (iOB : LO ≤ MPRE ∧ MPRE + numR * numJ ≤ BINI)
    (iDA : LO ≤ DIGA ∧ DIGA + numR * nP * (t * nb) ≤ BINI)
    (iDC : LO ≤ DIGC ∧ DIGC + numR * nP * (t * nb) ≤ BINI)
    (iDB : LO ≤ DIGB ∧ DIGB + numR * numJ * (t * nb) ≤ BINI)
    (iR : LO ≤ RADA ∧ RADA + 3 * nb ≤ BINI) (iP : LO ≤ PCL ∧ PCL + numR * nP ≤ BINI)
    (iF : LO ≤ PHI ∧ PHI + F.Φ.length ≤ BINI) (iHD : LO ≤ HD ∧ HD + 8 ≤ BINI)
    (hBR : BINI + numR * nP ≤ ROWI) (hRM : ROWI + numR * nP ≤ MIDI)
    (hOut : MIDI + numR * numJ ≤ OUT ∨ sr2lkrfwEnd OUT numR numJ nP F.Φ.length ≤ LO)
    (hsp : MIDI + numR * numJ ≤ lim.space)
    (hend : sr2lkrfwEnd OUT numR numJ nP F.Φ.length ≤ lim.space)
    (ht : t ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(numR : ℤ), (numJ : ℤ), (nP : ℤ), (t : ℤ), (OUTER : ℤ), (RPRE : ℤ),
        (MPRE : ℤ), (DIGA : ℤ), (DIGC : ℤ), (DIGB : ℤ), (RADA : ℤ), (BINI : ℤ), (ROWI : ℤ),
        (MIDI : ℤ), (PCL : ℤ), (PHI : ℤ), (HD : ℤ), (OUT : ℤ)] μ
      (sr2lvkpfrcdT numR numJ nP t nb F.Φ.length)
      (fun res μ' => res = (sr2lkrfwEnd OUT numR numJ nP F.Φ.length : ℤ) ∧
        Sr2lcFrameLoc μ' OUT (sr2lkrfwEnd OUT numR numJ nP F.Φ.length) menu F ∧
        ∀ a, (a < OUT ∨ sr2lkrfwEnd OUT numR numJ nP F.Φ.length ≤ a) →
          (a < BINI ∨ MIDI + numR * numJ ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lvkpfrcdBody sr2lvkpfrcdT
  have hspz : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hm1 : ((numR * nP : ℕ) : ℤ) ≤ lim.word := by
    have : ((numR * nP : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show numR * nP ≤ lim.space by omega)
    linarith
  have hm2 : ((numR * numJ : ℕ) : ℤ) ≤ lim.word := by
    have : ((numR * numJ : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast (show numR * numJ ≤ lim.space by omega)
    linarith
  have hm1' : (numR : ℤ) * nP = ((numR * nP : ℕ) : ℤ) := by push_cast; ring
  have hm2' : (numR : ℤ) * numJ = ((numR * numJ : ℕ) : ℤ) := by push_cast; ring
  light_set ((numR * nP : ℕ) : ℤ) using hm1
  light_set ((numR * numJ : ℕ) : ℤ) using hm2
  have hnb : (nb : ℤ) ≤ lim.word := by
    have : (nb : ℤ) ≤ lim.space := by exact_mod_cast (show nb ≤ lim.space by omega)
    linarith
  -- BIN
  have TA := sr2lvkpfrt_tab (lim := lim) (P := P) (d := d + 1) (μ := μ) (bs := bsA) (n1 := numR)
    (n2 := nP) (nb := nb) (t := t) (PRE := OUTER) (DIG := DIGA) (RAD := RADA) (TAB := BINI)
    hT hH hbA hpA hrA hOA hDA (by omega) (by omega) (by omega) (by omega) ht hsw (by omega)
    (fun l₁ h1 l₂ h2 => by
      rw [hmA ⟨l₁, h1⟩ ⟨l₂, h2⟩]
      exact le_trans (by exact_mod_cast (F.bin (⟨l₁, h1⟩, ⟨l₂, h2⟩)).isLt.le) hwB)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  light_call TA with r1 μ1 ⟨TA1, KA⟩
  -- ROW
  have hrC1 : ∀ g < nb, μ1 (RADA + 2 * nb + g) = ((bsC.getD g 1 : ℕ) : ℤ) := fun g hg => by
    rw [KA _ (Or.inl (by omega))]; exact hrC g hg
  have hOC1 : ∀ l₁ < numR, ∀ l₂ < nP, ∀ c < 1, μ1 (RPRE + (l₁ * nP + l₂) * 1 + c) =
      (fpC l₁ l₂ c : ℤ) := fun l₁ h1 l₂ h2 c h3 => by
    have := sr2lvkpfrcd_idx h1 h2
    rw [KA _ (Or.inl (by omega))]; exact hOC l₁ h1 l₂ h2 c h3
  have hDC1 : ∀ l₁ < numR, ∀ l₂ < nP, ∀ c < t * nb, μ1 (DIGC + (l₁ * nP + l₂) * (t * nb) + c) =
      (fdC l₁ l₂ c : ℤ) := fun l₁ h1 l₂ h2 c h3 => by
    have := sr2lvkpfrcd_ix h1 h2 h3
    rw [KA _ (Or.inl (by omega))]; exact hDC l₁ h1 l₂ h2 c h3
  have hRz : (RADA : ℤ) + ((2 * nb : ℕ) : ℤ) = ((RADA + 2 * nb : ℕ) : ℤ) := by push_cast; ring
  have hRw : ((2 * nb : ℕ) : ℤ) ≤ lim.word := by
    have : ((2 * nb : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show 2 * nb ≤ lim.space by omega)
    linarith
  have hRw' : ((RADA + 2 * nb : ℕ) : ℤ) ≤ lim.word := by
    have : ((RADA + 2 * nb : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast (show RADA + 2 * nb ≤ lim.space by omega)
    linarith
  have hRw'' : (RADA : ℤ) + 2 * (nb : ℤ) ≤ lim.word := by push_cast at hRw'; linarith
  have TC := sr2lvkpfrt_tab (lim := lim) (P := P) (d := d + 1) (μ := μ1) (bs := bsC) (n1 := numR)
    (n2 := nP) (nb := nb) (t := t) (PRE := RPRE) (DIG := DIGC) (RAD := RADA + 2 * nb)
    (TAB := ROWI) hT hH hbC hpC hrC1 hOC1 hDC1 (by omega) (by omega) (by omega) (by omega) ht hsw
    (by omega)
    (fun l₁ h1 l₂ h2 => by
      rw [hmC ⟨l₁, h1⟩ ⟨l₂, h2⟩]
      exact le_trans (by exact_mod_cast (F.row (⟨l₁, h1⟩, ⟨l₂, h2⟩)).isLt.le) hwR)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  light_call TC using hRw, hRw'' with r2 μ2 ⟨TC2, KC⟩
  -- MID
  have hrB2 : ∀ g < nb, μ2 (RADA + nb + g) = ((bsB.getD g 1 : ℕ) : ℤ) := fun g hg => by
    rw [KC _ (Or.inl (by omega)), KA _ (Or.inl (by omega))]; exact hrB g hg
  have hOB2 : ∀ l₁ < numR, ∀ l₂ < numJ, ∀ c < 1, μ2 (MPRE + (l₁ * numJ + l₂) * 1 + c) =
      (fpB l₁ l₂ c : ℤ) := fun l₁ h1 l₂ h2 c h3 => by
    have := sr2lvkpfrcd_idx h1 h2
    rw [KC _ (Or.inl (by omega)), KA _ (Or.inl (by omega))]; exact hOB l₁ h1 l₂ h2 c h3
  have hDB2 : ∀ l₁ < numR, ∀ l₂ < numJ, ∀ c < t * nb,
      μ2 (DIGB + (l₁ * numJ + l₂) * (t * nb) + c) = (fdB l₁ l₂ c : ℤ) :=
    fun l₁ h1 l₂ h2 c h3 => by
      have := sr2lvkpfrcd_ix h1 h2 h3
      rw [KC _ (Or.inl (by omega)), KA _ (Or.inl (by omega))]; exact hDB l₁ h1 l₂ h2 c h3
  have hBz : (RADA : ℤ) + (nb : ℤ) = ((RADA + nb : ℕ) : ℤ) := by push_cast; ring
  have hBw : ((RADA + nb : ℕ) : ℤ) ≤ lim.word := by
    have : ((RADA + nb : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast (show RADA + nb ≤ lim.space by omega)
    linarith
  have hBw' : (RADA : ℤ) + (nb : ℤ) ≤ lim.word := by push_cast at hBw; linarith
  have TB := sr2lvkpfrt_tab (lim := lim) (P := P) (d := d + 1) (μ := μ2) (bs := bsB) (n1 := numR)
    (n2 := numJ) (nb := nb) (t := t) (PRE := MPRE) (DIG := DIGB) (RAD := RADA + nb)
    (TAB := MIDI) hT hH hbB hpB hrB2 hOB2 hDB2 (by omega) (by omega) (by omega) (by omega) ht hsw
    (by omega)
    (fun l₁ h1 l₂ h2 => by
      rw [hmB ⟨l₁, h1⟩ ⟨l₂, h2⟩]
      exact le_trans (by exact_mod_cast (F.mid ⟨l₁, h1⟩ ⟨l₂, h2⟩).isLt.le) hwM)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  light_call TB using hBw' with r3 μ3 ⟨TB3, KB⟩
  -- the writer
  have k3 : ∀ a, a < BINI → μ3 a = μ a := fun a ha => by
    rw [KB _ (Or.inl (by omega)), KC _ (Or.inl (by omega)), KA _ (Or.inl ha)]
  have wB : ∀ (v : Fin numR) (a : Fin nP), μ3 (BINI + v.val * nP + a.val) =
      ((F.bin (v, a)).val : ℤ) := fun v a => by
    have := sr2lvkpfrcd_idx v.isLt a.isLt
    rw [KB _ (Or.inl (by omega)), KC _ (Or.inl (by omega)), Nat.add_assoc, TA1 _ v.isLt _ a.isLt,
      hmA]
  have wR : ∀ (v : Fin numR) (a : Fin nP), μ3 (ROWI + v.val * nP + a.val) =
      ((F.row (v, a)).val : ℤ) := fun v a => by
    have := sr2lvkpfrcd_idx v.isLt a.isLt
    rw [KB _ (Or.inl (by omega)), Nat.add_assoc, TC2 _ v.isLt _ a.isLt, hmC]
  have wM : ∀ (v : Fin numR) (j : Fin numJ), μ3 (MIDI + v.val * numJ + j.val) =
      ((F.mid v j).val : ℤ) := fun v j => by
    rw [Nat.add_assoc, TB3 _ v.isLt _ j.isLt, hmB]
  have wP : ∀ (v : Fin numR) (a : Fin nP), μ3 (PCL + v.val * nP + a.val) =
      ((F.cls (v, a)).val : ℤ) := fun v a => by
    have := sr2lvkpfrcd_idx v.isLt a.isLt
    rw [k3 _ (by omega)]; exact hpcl v a
  have wF : Seg μ3 PHI F.Φ := fun i hi => by rw [k3 _ (by omega)]; exact hphi i hi
  have WR := sr2lkrfw_meets (lim := lim) (P := P) (d := d + 1) (μ := μ3) (menu := menu) (F := F)
    (ie := ie) (BINI := BINI) (ROWI := ROWI) (MIDI := MIDI) (PCLI := PCL) (PHII := PHI)
    (OUT := OUT) hW hC hie wB wR wP wM wF hend hsw (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have l0 := sr2lvkpfrcd_ld (μ := μ3) (a := (HD : ℤ)) (b := HD) rfl
    ((k3 _ (by omega)).trans h0)
  have l1 := sr2lvkpfrcd_ld (μ := μ3) (a := (HD : ℤ) + 1) (b := HD + 1) (by push_cast; ring)
    ((k3 _ (by omega)).trans h1)
  have l2 := sr2lvkpfrcd_ld (μ := μ3) (a := (HD : ℤ) + 2) (b := HD + 2) (by push_cast; ring)
    ((k3 _ (by omega)).trans h2)
  have l3 := sr2lvkpfrcd_ld (μ := μ3) (a := (HD : ℤ) + 3) (b := HD + 3) (by push_cast; ring)
    ((k3 _ (by omega)).trans h3)
  have l4 := sr2lvkpfrcd_ld (μ := μ3) (a := (HD : ℤ) + 4) (b := HD + 4) (by push_cast; ring)
    ((k3 _ (by omega)).trans h4)
  have l5 := sr2lvkpfrcd_ld (μ := μ3) (a := (HD : ℤ) + 5) (b := HD + 5) (by push_cast; ring)
    ((k3 _ (by omega)).trans h5)
  have l6 := sr2lvkpfrcd_ld (μ := μ3) (a := (HD : ℤ) + 6) (b := HD + 6) (by push_cast; ring)
    ((k3 _ (by omega)).trans h6)
  have l7 := sr2lvkpfrcd_ld (μ := μ3) (a := (HD : ℤ) + 7) (b := HD + 7) (by push_cast; ring)
    ((k3 _ (by omega)).trans h7)
  have hHD : (HD : ℤ) + 7 < lim.space := by exact_mod_cast (show HD + 7 < lim.space by omega)
  have hFtz : (F.t : ℤ) = (t : ℤ) := by rw [hFt]
  have htw : (t : ℤ) ≤ lim.word := by
    have : (t : ℤ) ≤ lim.space := by exact_mod_cast ht
    linarith
  have hlw : (F.Φ.length : ℤ) ≤ lim.word := by
    have : (F.Φ.length : ℤ) ≤ lim.space := by exact_mod_cast (show F.Φ.length ≤ lim.space by omega)
    linarith
  obtain ⟨hw0, hw5, hw6⟩ := hwH
  have e1 : ((HD : ℤ) + 1).toNat = HD + 1 := by omega
  have m1 : μ3 (HD + 1) = (F.t : ℤ) := (k3 _ (by omega)).trans h1
  have e2 : ((HD : ℤ) + 2).toNat = HD + 2 := by omega
  have m2 : μ3 (HD + 2) = (F.nBin : ℤ) := (k3 _ (by omega)).trans h2
  have e3 : ((HD : ℤ) + 3).toNat = HD + 3 := by omega
  have m3 : μ3 (HD + 3) = (F.nRow : ℤ) := (k3 _ (by omega)).trans h3
  have e4 : ((HD : ℤ) + 4).toNat = HD + 4 := by omega
  have m4 : μ3 (HD + 4) = (F.nMid : ℤ) := (k3 _ (by omega)).trans h4
  have e5 : ((HD : ℤ) + 5).toNat = HD + 5 := by omega
  have m5 : μ3 (HD + 5) = (F.nCls : ℤ) := (k3 _ (by omega)).trans h5
  have e6 : ((HD : ℤ) + 6).toNat = HD + 6 := by omega
  have m6 : μ3 (HD + 6) = (F.nOut : ℤ) := (k3 _ (by omega)).trans h6
  have e7 : ((HD : ℤ) + 7).toNat = HD + 7 := by omega
  have m7 : μ3 (HD + 7) = (F.Φ.length : ℤ) := (k3 _ (by omega)).trans h7
  have l0' : μ3 HD = (ie : ℤ) := (k3 _ (by omega)).trans h0
  light_call WR using l0', Int.toNat_natCast, e1, e2, e3, e4, e5, e6, e7, m1, m2, m3, m4, m5, m6, m7, hHD, hFtz, htw, hlw, hw0, hw5, hw6, hwB,
    hwR, hwM with r4 μ4 ⟨hr4, hFL, K4⟩
  refine ⟨hr4, hFL, fun a ha hb => (K4 a ha).trans ?_⟩
  rcases hb with hb | hb
  · exact k3 a hb
  · exact (KB _ (Or.inr (by omega))).trans ((KC _ (Or.inr (by omega))).trans
      (KA _ (Or.inr (by omega))))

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
# Projected wFrame: the top body and code block (`ModSr2LayVisKindProjRamFrTop`)

Prefix `sr2lvkpft`. The code block `sr2lvkpftCode L W m b` (89 procedures, entry `b`):
`b` top, `b+1` inner, `b+2..b+26` G library (`paPow2Body` at `b+3`), `b+27..b+46` dense-writer
library (`sr2lkrfwBody` at `b+45`, `sr2lkrfcBody` at `b+46`), `b+47..b+51` log/div/bits/low/pass,
`b+52` Proc B (`b+53..56` fills, `b+57..60` expressions), `b+61/62` header fill and expression,
`b+63..b+84` Proc C library, `b+85` Proc D, `b+86` table, `b+87` header, `b+88` Proc A.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Top. Args `0 N, 1 numR, 3 numJ, 11 nP, 12 POOL, 14 FR, 15 OUT, 16+m PB`. -/
def sr2lvkpftTop (m iIn : ℕ) : Stmt :=
  .call iIn [v (16 + m), v 14, v 12, v 1, v 3, v 11, v 15] 0

/-- Inner body. Args `0 PB, 1 FR, 2 POOL, 3 numR, 4 numJ, 5 nP, 6 OUT`. Locals `7 t, 8 tnb,
9 nPts, 10 nDon, 11 Z, 12 R0, 13 nPts·tnb, 14 nDon·tnb, 15 CTX, 16 RADA, 17 PHI, 18 HD,
19 DIGA, 20 DIGC, 21 DIGB, 22 OUTER, 23 RPRE, 24 PCL, 25 MPRE, 26 BINI, 27 ROWI, 28 MIDI,
29 SCRF, 30 EA, 31 junk`. -/
def sr2lvkpftBody (nb LP iA iB iH iC iD : ℕ) : Stmt :=
  .set 7 (M (v 0 +' k 12)) ;;
  .set 8 (v 7 *' k nb) ;;
  .set 9 (v 3 *' v 5) ;;
  .set 10 (v 3 *' v 4) ;;
  .set 13 (v 9 *' v 8) ;;
  .set 14 (v 10 *' v 8) ;;
  .set 11 (k (9 + 3 * nb + LP + 8) +' k 2 *' v 13 +' v 14 +' k 5 *' v 9 +' k 2 *' v 10) ;;
  .call iA [v 0, v 1, v 2, v 3, v 4, v 5, v 11] 12 ;;
  .set 15 (v 12) ;;
  .set 16 (v 15 +' k 9) ;;
  .set 17 (v 16 +' k (3 * nb)) ;;
  .set 18 (v 17 +' k LP) ;;
  .set 19 (v 18 +' k 8) ;;
  .set 20 (v 19 +' v 13) ;;
  .set 21 (v 20 +' v 13) ;;
  .set 22 (v 21 +' v 14) ;;
  .set 23 (v 22 +' v 9) ;;
  .set 24 (v 23 +' v 9) ;;
  .set 25 (v 24 +' v 9) ;;
  .set 26 (v 25 +' v 10) ;;
  .set 27 (v 26 +' v 9) ;;
  .set 28 (v 27 +' v 9) ;;
  .set 29 (v 12 +' v 11) ;;
  .set 30 (v 29 +' k 12 +' k 3 *' v 9 +' v 10 +' k 1) ;;
  .call iB [v 0, v 2, v 5, v 4, v 3, v 15, v 29, v 16, v 17, v 30] 31 ;;
  .call iH [k 8, v 18, v 30, v 15] 31 ;;
  .call iC [v 3, v 4, v 5, v 8, v 30, v 15, v 19, v 20, v 21, v 22, v 23, v 24, v 25] 31 ;;
  .call iD [v 3, v 4, v 5, v 7, v 22, v 23, v 25, v 19, v 20, v 21, v 16, v 26, v 27, v 28,
    v 24, v 17, v 18, v 6] 31 ;;
  .set 0 (v 31)

/-- **The code block** (entry `b`, 88 procedures). -/
noncomputable def sr2lvkpftCode (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (m b : ℕ) :
    List Stmt :=
  [sr2lvkpftTop m (b + 1),
   sr2lvkpftBody L.nb (sr2lvkpfrbpLP L W) (b + 88) (b + 52) (b + 61) (b + 63) (b + 85)] ++
  sr2lvkpglLib L W (b + 2) ++ sr2lvkdfwLib (b + 27) (b + 48) (b + 49) (b + 50) (b + 51) ++
  [srLog2Body, srDivNatBody, sr2lkreBitsBody, sr2lkreLowBody, sr2lkrePassBody,
   sr2lvkpfrbpBody L.nb (sr2lvkpfrbpLP L W) (b + 53) (b + 54) (b + 55) (b + 56),
   sr2lakrfxBody (b + 57), sr2lakrfxBody (b + 58), sr2lakrfxBody (b + 59), sr2lakrfxBody (b + 60),
   sr2lnkrexBody 5 2 (b + 48) (b + 3) (b + 47) (sr2lvkpfrbpER L W 0),
   sr2lnkrexBody 5 2 (b + 48) (b + 3) (b + 47) (sr2lvkpfrbpER L W 1),
   sr2lnkrexBody 5 2 (b + 48) (b + 3) (b + 47) (sr2lvkpfrbpER L W 2),
   sr2lnkrexBody 5 2 (b + 48) (b + 3) (b + 47) (sr2lvkpfrbpEP L W),
   sr2lakrfxBody (b + 62),
   sr2lnkrexBody 5 2 (b + 48) (b + 3) (b + 47) (sr2lvkpfrhdHdI L W)] ++
  sr2lvkpfrcciLib L W (b + 63) (b + 48) (b + 3) (b + 47) ++
  [sr2lvkpfrcdBody L.nb (b + 86) (b + 45), sr2lkrftBody (b + 87), sr2lkrfhBody,
   sr2lvkpfrcaBody (sr2lvkprpNp L.nb) (b + 2) (b + 47) (b + 27)]

theorem sr2lvkpft_code_len (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (m b : ℕ) :
    (sr2lvkpftCode L W m b).length = 89 := by
  simp [sr2lvkpftCode, sr2lvkpglLib, sr2lvkdfwLib, sr2lvkpfrcciLib]


/-- The size of my region of memory above the geometry. -/
def sr2lvkpftZ (nb LP numR numJ nP tnb : ℕ) : ℕ :=
  (9 + 3 * nb + LP + 8) + 2 * (numR * nP * tnb) + numR * numJ * tnb + 5 * (numR * nP) +
    2 * (numR * numJ)

theorem sr2lvkpft_ld {μ : ℕ → ℤ} {a : ℤ} {b : ℕ} (h : a = (b : ℤ)) {z : ℤ} (hz : μ b = z) :
    μ a.toNat = z := by
  subst h; simpa using hz

theorem sr2lvkpft_t {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ}
    {N : ℕ} {es : List ℕ} {μ : ℕ → ℤ} {PB : ℕ} (h : Seg μ PB (sr2lvkpRamPar S L W η N es)) :
    μ (PB + 12) = (sr2lvkpT L W η N es : ℤ) := by
  rw [sr2lvkpRamPar_get h (by unfold sr2lvkprpNp; omega), sr2lvkprpF_hdr S L W η N es (by omega)]
  simp [sr2lvkprpHdr]

/-- The time of the inner body. -/
noncomputable def sr2lvkpftT (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (numR : ℕ) {numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) (PB : ℕ) : ℕ :=
  sr2lvkpfrcaT L W η N es numR numJ nP + sr2lvkpfrbpT L W +
    sr2lakrfxT 8 (sr2lvkpfrhdTI L W η N es PB nP numJ numR) +
    sr2lvkpfrccbT L W η N es numR numJ nP + 3000 +
    sr2lvkpfrcdT numR numJ nP (sr2lvkpT L W η N es) L.nb
      (sr2lvkpFrameOf L W η N es (numR := numR) π φ).Φ.length

section Inner

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ} {N : ℕ}

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
theorem sr2lvkpft_inner
    (hWc : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W))
    {lim : Limits} {Q : Program} {p iA iB iH iC iD dp : ℕ}
    (hp : Q[p]? = some (sr2lvkpftBody L.nb (sr2lvkpfrbpLP L W) iA iB iH iC iD))
    -- Proc A (geometry and dense frame)
    {bG bF iLg iDiv iBits iLow iPass : ℕ}
    (hpA : Q[iA]? = some (sr2lvkpfrcaBody (sr2lvkprpNp L.nb) bG iLg bF))
    (hG : ∀ i < 25, Q[bG + i]? = (sr2lvkpglLib L W bG)[i]?)
    (hF : ∀ i < 20, Q[bF + i]? = (sr2lvkdfwLib bF iDiv iBits iLow iPass)[i]?)
    (hLg : Q[iLg]? = some srLog2Body) (hdv : Q[iDiv]? = some srDivNatBody)
    (hbits : Q[iBits]? = some sr2lkreBitsBody) (hlow : Q[iLow]? = some sr2lkreLowBody)
    (hpass : Q[iPass]? = some sr2lkrePassBody)
    -- Proc B
    {iR0 iR1 iR2 iPh iE0 iE1 iE2 iEP iPow : ℕ}
    (hpB : Q[iB]? = some (sr2lvkpfrbpBody L.nb (sr2lvkpfrbpLP L W) iR0 iR1 iR2 iPh))
    (hR0 : Q[iR0]? = some (sr2lakrfxBody iE0)) (hR1' : Q[iR1]? = some (sr2lakrfxBody iE1))
    (hR2 : Q[iR2]? = some (sr2lakrfxBody iE2)) (hPh : Q[iPh]? = some (sr2lakrfxBody iEP))
    (hE0 : Q[iE0]? = some (sr2lnkrexBody 5 2 iDiv iPow iLg (sr2lvkpfrbpER L W 0)))
    (hE1 : Q[iE1]? = some (sr2lnkrexBody 5 2 iDiv iPow iLg (sr2lvkpfrbpER L W 1)))
    (hE2 : Q[iE2]? = some (sr2lnkrexBody 5 2 iDiv iPow iLg (sr2lvkpfrbpER L W 2)))
    (hEP : Q[iEP]? = some (sr2lnkrexBody 5 2 iDiv iPow iLg (sr2lvkpfrbpEP L W)))
    (hpow : Q[iPow]? = some paPow2Body)
    -- header
    {iT iHh iW iCc : ℕ} (hpD : Q[iD]? = some (sr2lvkpfrcdBody L.nb iT iW))
    (hT : Q[iT]? = some (sr2lkrftBody iHh)) (hH' : Q[iHh]? = some sr2lkrfhBody)
    (hW' : Q[iW]? = some (sr2lkrfwBody iCc)) (hC' : Q[iCc]? = some sr2lkrfcBody)
    {iEh : ℕ} (hpH : Q[iH]? = some (sr2lakrfxBody iEh))
    (hEh : Q[iEh]? = some (sr2lnkrexBody 5 2 iDiv iPow iLg (sr2lvkpfrhdHdI L W)))
    (hdp : dp + 14 < lim.depth)
    {μ : ℕ → ℤ} {numR numJ nP POOL FR PB OUT : ℕ} {π : Fin numJ → Fin nP}
    (es : List ℕ) (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (ent : List IncFactor × ℕ)
    (hseg : Seg μ PB (sr2lvkpRamPar S L W η N es))
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hlimG : Sr2lvkpgiLim lim L W η N es PB FR (PB + sr2lvkprpNp L.nb))
    (hpool : ∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ))
    (hPA : POOL + numJ ≤ PB + sr2lvkprpNp L.nb) (hP0 : 0 < nP)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (htsp : sr2lvkpT L W η N es ≤ lim.space)
    (htnb : sr2lvkpT L W η N es * L.nb ≤ lim.space)
    (hspA : sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB +
        sr2lvkpftZ L.nb (sr2lvkpfrbpLP L W) numR numJ nP (sr2lvkpT L W η N es * L.nb))
        numR numJ nP 1 +
      sr2lvkdfwLen (sr2lvkpfrcaWb L W η N es numR numJ nP) numR numJ nP (sr2lvgSL numJ nP) ≤
      lim.space)
    (hie : (sr2lvkpMenu L W)[sr2lvkprpIe L W η N es]? = some (sr2lvkpEnt L W η N es))
    (hFw : ((sr2lvkpFrameOf L W η N es (numR := numR) π φ).nBin : ℤ) ≤ lim.word ∧
      ((sr2lvkpFrameOf L W η N es (numR := numR) π φ).nRow : ℤ) ≤ lim.word ∧
      ((sr2lvkpFrameOf L W η N es (numR := numR) π φ).nMid : ℤ) ≤ lim.word ∧
      ((sr2lvkprpIe L W η N es : ℕ) : ℤ) ≤ lim.word ∧
      ((sr2lvkpFrameOf L W η N es (numR := numR) π φ).nCls : ℤ) ≤ lim.word ∧
      ((sr2lvkpFrameOf L W η N es (numR := numR) π φ).nOut : ℤ) ≤ lim.word)
    (hEnd : sr2lkrfwEnd OUT numR numJ nP
      (sr2lvkpFrameOf L W η N es (numR := numR) π φ).Φ.length ≤ PB)
    (hwordA : (((2 * sr2lvkpfrcaWb L W η N es numR numJ nP + 3) *
      2 ^ (2 * sr2lvkpfrcaWb L W η N es numR numJ nP + 2) : ℕ) : ℤ) + lim.space ≤ lim.word)
    (hBsp : sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB +
        sr2lvkpftZ L.nb (sr2lvkpfrbpLP L W) numR numJ nP (sr2lvkpT L W η N es * L.nb))
        numR numJ nP 1 + sr2lvkpfrbpDd L W ≤ lim.space)
    (hBw : ((sr2lvkpfrhWB L W + sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB +
        sr2lvkpftZ L.nb (sr2lvkpfrbpLP L W) numR numJ nP (sr2lvkpT L W η N es * L.nb))
        numR numJ nP 1 + numR + numJ + nP : ℕ) : ℤ) ≤ lim.word)
    (hHsp : sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB +
        sr2lvkpftZ L.nb (sr2lvkpfrbpLP L W) numR numJ nP (sr2lvkpT L W η N es * L.nb))
        numR numJ nP 1 + (5 + sr2lnkrexDep (sr2lvkpfrhdHdI L W)) ≤ lim.space)
    (hLibC : ∀ i < 22, Q[iC + i]? = (sr2lvkpfrcciLib L W iC iDiv iPow iLg)[i]?)
    (hCsp : sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB +
        sr2lvkpftZ L.nb (sr2lvkpfrbpLP L W) numR numJ nP (sr2lvkpT L W η N es * L.nb))
        numR numJ nP 1 + sr2lvkpfrccbD L W ≤ lim.space)
    (hCw : ((sr2lvkpfrccbWB L W η N es numR numJ nP (sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB +
        sr2lvkpftZ L.nb (sr2lvkpfrbpLP L W) numR numJ nP (sr2lvkpT L W η N es * L.nb))
        numR numJ nP 1) : ℕ) : ℤ) ≤ lim.word)
    (hHw : ((sr2lvkpfrhdWBI L W η N es PB nP numJ numR (sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB +
        sr2lvkpftZ L.nb (sr2lvkpfrbpLP L W) numR numJ nP (sr2lvkpT L W η N es * L.nb))
        numR numJ nP 1) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim Q p dp [(PB : ℤ), (FR : ℤ), (POOL : ℤ), (numR : ℤ), (numJ : ℤ), (nP : ℤ), (OUT : ℤ)]
      μ (sr2lvkpftT L W η N es numR π φ PB)
      (fun res μ' => ∃ END : ℕ, res = (END : ℤ) ∧ OUT ≤ END ∧ END ≤ PB ∧
        Sr2lcFrameLoc μ' OUT END (sr2lvkpMenu L W)
          (sr2lvkpFrameOf L W η N es (numR := numR) π φ) ∧ ∀ a < OUT, μ' a = μ a) := by
  have hpv := sr2lvkpft_t hseg
  refine Meets.of_body hp ?_
  unfold sr2lvkpftBody sr2lvkpftT
  obtain ⟨t, ht⟩ : ∃ x, x = sr2lvkpT L W η N es := ⟨_, rfl⟩
  try rw [← ht]
  try rw [← ht] at hpv
  try rw [← ht] at htnb htsp
  try rw [← ht] at hspA
  try rw [← ht] at hBsp hBw hHsp hHw
  obtain ⟨tnb, htnbd⟩ : ∃ x, x = t * L.nb := ⟨_, rfl⟩
  try rw [← htnbd] at htnb
  try rw [← htnbd] at hspA hBsp hBw hHsp hHw
  obtain ⟨nPts, hnPts⟩ : ∃ x, x = numR * nP := ⟨_, rfl⟩
  obtain ⟨nDon, hnDon⟩ : ∃ x, x = numR * numJ := ⟨_, rfl⟩
  obtain ⟨pT, hpT⟩ : ∃ x, x = nPts * tnb := ⟨_, rfl⟩
  obtain ⟨dT, hdT⟩ : ∃ x, x = nDon * tnb := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ x, x = sr2lvkpftZ L.nb (sr2lvkpfrbpLP L W) numR numJ nP tnb := ⟨_, rfl⟩
  have hZv : Z = (9 + 3 * L.nb + sr2lvkpfrbpLP L W + 8) + 2 * pT + dT + 5 * nPts + 2 * nDon := by
    rw [hZ, hpT, hdT, hnPts, hnDon]; rfl
  rw [← hZ] at hspA hBsp hBw hHsp hHw
  obtain ⟨len, hlen⟩ : ∃ x, x = sr2lvkpgiLen L W η N es := ⟨_, rfl⟩
  have hLen : len = 11 + sr2lvkdtlTT (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpGd L W N es).NF
      (sr2lvkpgiNO L W η N es) + sr2lvkpgiW L W η N es +
      2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK * L.nb +
      (sr2lvkpruList L W).length + sr2lvkpraLen L.nb +
      ((sr2lvkpGd L W N es).Bt + 1) * ((sr2lvkpGd L W N es).Bt + 1) +
      sr2lvkpgiW L W η N es := by rw [hlen]; rfl
  have h11 : 11 ≤ len := by rw [hLen]; ram_omega
  have hR0e : sr2lvkpfrcaR0 L W η N es PB = PB + sr2lvkprpNp L.nb + len := by rw [hlen]; rfl
  obtain ⟨R0, hR0d⟩ : ∃ x, x = sr2lvkpfrcaR0 L W η N es PB := ⟨_, rfl⟩
  rw [← hR0d] at hspA hBsp hBw hHsp hHw
  rw [← hR0d] at hR0e
  have hnp : sr2lvkprpNp L.nb = 32 + 16 * L.nb := rfl
  obtain ⟨SCRF, hSCRF⟩ : ∃ x, x = R0 + Z := ⟨_, rfl⟩
  rw [← hSCRF] at hspA hBsp hBw hHsp hHw
  obtain ⟨EA, hEA⟩ : ∃ x, x = sr2lkrfwEnd SCRF numR numJ nP 1 := ⟨_, rfl⟩
  have hEAv : EA = SCRF + 12 + 3 * nPts + nDon + 1 := by rw [hEA, hnPts, hnDon]; rfl
  rw [← hEA] at hspA hBsp hBw hHsp hHw
  have hspz : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hspE : EA ≤ lim.space := by
    have := Nat.zero_le (sr2lvkdfwLen (sr2lvkpfrcaWb L W η N es numR numJ nP) numR numJ nP
      (sr2lvgSL numJ nP)); ram_omega
  have hwle : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ lim.space := by exact_mod_cast hx
    linarith
  have hnPtsE : nPts ≤ EA := by rw [hnPts] at hEAv ⊢; ram_omega
  have hnDonE : nDon ≤ EA := by ram_omega
  have hLPnb : 3 * nPts ≤ EA := by ram_omega
  -- t, tnb
  have hPB12 : PB + 12 ≤ lim.space := by
    have h1 : PB + 12 ≤ R0 := by ram_omega
    have h2 : R0 ≤ SCRF := by ram_omega
    have h3 : SCRF ≤ EA := by ram_omega
    ram_omega
  have hPBt : (PB : ℤ) + 12 = ((PB + 12 : ℕ) : ℤ) := by push_cast; ring
  have ltt := sr2lvkpft_ld (μ := μ) (a := (PB : ℤ) + 12) (b := PB + 12) hPBt hpv
  have htw : (t : ℤ) ≤ lim.word := by
    have : t ≤ lim.space := htsp
    exact hwle _ this
  light_set (t : ℤ) using ltt, hpv, htw, hwle _ hPB12
  have hnbE : L.nb ≤ lim.space := by
    have h1 : PB + 32 + 16 * L.nb ≤ R0 := by ram_omega
    have h2 : R0 ≤ SCRF := by ram_omega
    have h3 : SCRF ≤ EA := by ram_omega
    ram_omega
  have hnbw : ((L.nb : ℕ) : ℤ) ≤ lim.word := hwle _ hnbE
  have hZE : Z ≤ EA := by ram_omega
  have hpTE : pT ≤ EA := by ram_omega
  have hdTE : dT ≤ EA := by ram_omega
  have hnPtsw := hwle _ (hnPtsE.trans hspE)
  have hnDonw := hwle _ (hnDonE.trans hspE)
  have htnbw := hwle _ htnb
  have hpTw := hwle _ (hpTE.trans hspE)
  have hdTw := hwle _ (hdTE.trans hspE)
  have hZw := hwle _ (hZE.trans hspE)
  have h8 : (t : ℤ) * ((L.nb : ℕ) : ℤ) = (tnb : ℤ) := by rw [htnbd]; push_cast; ring
  light_set (tnb : ℤ) using h8, htw, hnbw, htnbw
  have h9 : (numR : ℤ) * nP = (nPts : ℤ) := by rw [hnPts]; push_cast; ring
  light_set (nPts : ℤ) using h9, hnPtsw
  have h10 : (numR : ℤ) * numJ = (nDon : ℤ) := by rw [hnDon]; push_cast; ring
  light_set (nDon : ℤ) using h10, hnDonw
  have h13 : (nPts : ℤ) * tnb = (pT : ℤ) := by rw [hpT]; push_cast; ring
  light_set (pT : ℤ) using h13, hpTw, hnPtsw, htnbw
  have h14 : (nDon : ℤ) * tnb = (dT : ℤ) := by rw [hdT]; push_cast; ring
  light_set (dT : ℤ) using h14, hdTw, hnDonw, htnbw
  have h11z : ((9 + 3 * L.nb + sr2lvkpfrbpLP L W + 8 : ℕ) : ℤ) + 2 * (pT : ℤ) + dT +
      5 * (nPts : ℤ) + 2 * (nDon : ℤ) = (Z : ℤ) := by rw [hZv]; push_cast; ring
  light_set (Z : ℤ) using h11z, hZw, hpTw, hdTw, hnPtsw, hnDonw
  have hspA' : sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB + Z) numR numJ nP 1 +
      sr2lvkdfwLen (sr2lvkpfrcaWb L W η N es numR numJ nP) numR numJ nP (sr2lvgSL numJ nP) ≤
      lim.space := by rw [← hR0d, ← hSCRF, ← hEA]; exact hspA
  have hAm := sr2lvkpfrca_meets (Q := Q) (p := iA) (dp := dp + 1) hpA hG hF hLg hdv hbits hlow
    hpass (by ram_omega) es φ ent hseg hdig hlimG hpool hPA hP0 hspA' hwordA
  rw [← hR0d, ← hSCRF, ← hEA] at hAm
  light_call hAm with r1 μ1 ⟨rfl, hFL, ⟨BIN, ROW, MID, e5, e6, e7, hBE, hRE, hBS, hRS, hBb, hRb, hMb, hbv, hmv⟩, hk1⟩
  -- addresses
  have hSE : SCRF ≤ EA := by ram_omega
  have hSsp : SCRF ≤ lim.space := hSE.trans hspE
  obtain ⟨CTX, hCTX⟩ : ∃ x, x = R0 := ⟨_, rfl⟩
  obtain ⟨RADA, hRADA⟩ : ∃ x, x = CTX + 9 := ⟨_, rfl⟩
  obtain ⟨PHI, hPHI⟩ : ∃ x, x = RADA + 3 * L.nb := ⟨_, rfl⟩
  obtain ⟨HD, hHD⟩ : ∃ x, x = PHI + sr2lvkpfrbpLP L W := ⟨_, rfl⟩
  obtain ⟨DIGA, hDIGA⟩ : ∃ x, x = HD + 8 := ⟨_, rfl⟩
  obtain ⟨DIGC, hDIGC⟩ : ∃ x, x = DIGA + pT := ⟨_, rfl⟩
  obtain ⟨DIGB, hDIGB⟩ : ∃ x, x = DIGC + pT := ⟨_, rfl⟩
  obtain ⟨OUTER, hOUTER⟩ : ∃ x, x = DIGB + dT := ⟨_, rfl⟩
  obtain ⟨RPRE, hRPRE⟩ : ∃ x, x = OUTER + nPts := ⟨_, rfl⟩
  obtain ⟨PCL, hPCL⟩ : ∃ x, x = RPRE + nPts := ⟨_, rfl⟩
  obtain ⟨MPRE, hMPRE⟩ : ∃ x, x = PCL + nPts := ⟨_, rfl⟩
  obtain ⟨BINI, hBINI⟩ : ∃ x, x = MPRE + nDon := ⟨_, rfl⟩
  obtain ⟨ROWI, hROWI⟩ : ∃ x, x = BINI + nPts := ⟨_, rfl⟩
  obtain ⟨MIDI, hMIDI⟩ : ∃ x, x = ROWI + nPts := ⟨_, rfl⟩
  have hMIDe : MIDI + nDon = SCRF := by rw [hMIDI, hROWI, hBINI, hMPRE, hPCL, hRPRE, hOUTER, hDIGB, hDIGC, hDIGA, hHD, hPHI, hRADA, hCTX]; ram_omega
  have hMID_le : MIDI ≤ lim.space := by ram_omega
  have zCTX : (R0 : ℤ) = (CTX : ℤ) := by rw [hCTX]
  have wCTX : (CTX : ℤ) ≤ lim.word := hwle _ (by ram_omega)
  light_set (CTX : ℤ) using zCTX, wCTX
  have zRADA : (CTX : ℤ) + 9 = (RADA : ℤ) := by rw [hRADA]; push_cast <;> ring
  have wRADA : (RADA : ℤ) ≤ lim.word := hwle _ (by ram_omega)
  light_set (RADA : ℤ) using zRADA, wRADA
  have zPHI : (RADA : ℤ) + ((3 * L.nb : ℕ) : ℤ) = (PHI : ℤ) := by rw [hPHI]; push_cast <;> ring
  have wPHI : (PHI : ℤ) ≤ lim.word := hwle _ (by ram_omega)
  light_set (PHI : ℤ) using zPHI, wPHI
  have zHD : (PHI : ℤ) + ((sr2lvkpfrbpLP L W : ℕ) : ℤ) = (HD : ℤ) := by rw [hHD]; push_cast <;> ring
  have wHD : (HD : ℤ) ≤ lim.word := hwle _ (by ram_omega)
  light_set (HD : ℤ) using zHD, wHD
  have zDIGA : (HD : ℤ) + 8 = (DIGA : ℤ) := by rw [hDIGA]; push_cast <;> ring
  have wDIGA : (DIGA : ℤ) ≤ lim.word := hwle _ (by ram_omega)
  light_set (DIGA : ℤ) using zDIGA, wDIGA
  have zDIGC : (DIGA : ℤ) + (pT : ℤ) = (DIGC : ℤ) := by rw [hDIGC]; push_cast <;> ring
  have wDIGC : (DIGC : ℤ) ≤ lim.word := hwle _ (by ram_omega)
  light_set (DIGC : ℤ) using zDIGC, wDIGC
  have zDIGB : (DIGC : ℤ) + (pT : ℤ) = (DIGB : ℤ) := by rw [hDIGB]; push_cast <;> ring
  have wDIGB : (DIGB : ℤ) ≤ lim.word := hwle _ (by ram_omega)
  light_set (DIGB : ℤ) using zDIGB, wDIGB
  have zOUTER : (DIGB : ℤ) + (dT : ℤ) = (OUTER : ℤ) := by rw [hOUTER]; push_cast <;> ring
  have wOUTER : (OUTER : ℤ) ≤ lim.word := hwle _ (by ram_omega)
  light_set (OUTER : ℤ) using zOUTER, wOUTER
  have zRPRE : (OUTER : ℤ) + (nPts : ℤ) = (RPRE : ℤ) := by rw [hRPRE]; push_cast <;> ring
  have wRPRE : (RPRE : ℤ) ≤ lim.word := hwle _ (by ram_omega)
  light_set (RPRE : ℤ) using zRPRE, wRPRE
  have zPCL : (RPRE : ℤ) + (nPts : ℤ) = (PCL : ℤ) := by rw [hPCL]; push_cast <;> ring
  have wPCL : (PCL : ℤ) ≤ lim.word := hwle _ (by ram_omega)
  light_set (PCL : ℤ) using zPCL, wPCL
  have zMPRE : (PCL : ℤ) + (nPts : ℤ) = (MPRE : ℤ) := by rw [hMPRE]; push_cast <;> ring
  have wMPRE : (MPRE : ℤ) ≤ lim.word := hwle _ (by ram_omega)
  light_set (MPRE : ℤ) using zMPRE, wMPRE
  have zBINI : (MPRE : ℤ) + (nDon : ℤ) = (BINI : ℤ) := by rw [hBINI]; push_cast <;> ring
  have wBINI : (BINI : ℤ) ≤ lim.word := hwle _ (by ram_omega)
  light_set (BINI : ℤ) using zBINI, wBINI
  have zROWI : (BINI : ℤ) + (nPts : ℤ) = (ROWI : ℤ) := by rw [hROWI]; push_cast <;> ring
  have wROWI : (ROWI : ℤ) ≤ lim.word := hwle _ (by ram_omega)
  light_set (ROWI : ℤ) using zROWI, wROWI
  have zMIDI : (ROWI : ℤ) + (nPts : ℤ) = (MIDI : ℤ) := by rw [hMIDI]; push_cast <;> ring
  have wMIDI : (MIDI : ℤ) ≤ lim.word := hwle _ (by ram_omega)
  light_set (MIDI : ℤ) using zMIDI, wMIDI
  have zSCRF : (R0 : ℤ) + (Z : ℤ) = (SCRF : ℤ) := by rw [hSCRF]; push_cast <;> ring
  have wSCRF : (SCRF : ℤ) ≤ lim.word := hwle _ hSsp
  light_set (SCRF : ℤ) using zSCRF, wSCRF, hZw
  have zEA : (SCRF : ℤ) + 12 + 3 * (nPts : ℤ) + (nDon : ℤ) + 1 = (EA : ℤ) := by rw [hEAv]; push_cast <;> ring
  have wEA : (EA : ℤ) ≤ lim.word := hwle _ hspE
  light_set (EA : ℤ) using zEA, wEA, hnPtsw, hnDonw
  -- Proc B
  have hBE' : BIN + nPts ≤ EA := by rw [hnPts]; exact hBE
  have hRE' : ROW + nPts ≤ EA := by rw [hnPts]; exact hRE
  have hBINw : (BIN : ℤ) ≤ lim.word := hwle _ (by ram_omega)
  have hROWw : (ROW : ℤ) ≤ lim.word := hwle _ (by ram_omega)
  have hkk : ∀ g < L.nb, μ1 (PB + 39 + 16 * g) = (sr2lvkpKk L W η N es g : ℤ) := by
    intro g hg
    have e1 : PB + 39 + 16 * g = PB + sr2lvkprpOffG g 7 := by unfold sr2lvkprpOffG; ram_omega
    rw [e1, hk1 _ (Or.inl (by unfold sr2lvkprpOffG sr2lvkprpNp; ram_omega)),
      sr2lvkpRamPar_get hseg (by unfold sr2lvkprpOffG sr2lvkprpNp; ram_omega),
      sr2lvkprpF_grp S L W η N es g 7 (by norm_num)]
    simp [sr2lvkprpGrp, hg]
  have hBm := sr2lvkpfrbp_meets L W η N es (P := Q) (p := iB) (d := dp + 1) hpB hR0 hR1' hR2 hPh hE0 hE1 hE2 hEP hdv hpow hLg (by ram_omega) π φ (μ := μ1) (PAR := PB) (POOL := POOL) (CTX := CTX) (SCRF := SCRF) (RADA := RADA) (PHI := PHI) (PBx := EA) (BIN := BIN) (ROW := ROW) hkk e5 e6 (by ram_omega) (by ram_omega) (by ram_omega) (by ram_omega) (by ram_omega) hBsp hsw (by ram_omega) (by ram_omega) (by ram_omega) hBw
  light_call hBm with r2 μ2 ⟨rfl, c2, c3, c4, c5, c6, c7, c8, hrad, hphi, hk2⟩
  have hk12 : ∀ a < PB + sr2lvkprpNp L.nb, μ2 a = μ a := fun a ha => by
    rw [hk2 a (by ram_omega) (Or.inl (by ram_omega))]; exact hk1 a (Or.inl ha)
  have hseg2 : Seg μ2 PB (sr2lvkpRamPar S L W η N es) := fun i hi => by
    rw [sr2lvkpRamPar_length] at hi
    rw [hk12 _ (by ram_omega)]; exact hseg i (by rw [sr2lvkpRamPar_length]; exact hi)
  have hWH : ((sr2lvkpfrhdWBI L W η N es PB nP numJ numR EA : ℕ) : ℤ) ≤ lim.word := hHw
  have hHm := sr2lvkpfrhd_meets (P := Q) (p := iH) (iE := iEh) (iDiv := iDiv) (iPow := iPow)
    (iLog := iLg) (d := dp + 1) (Dd := 5 + sr2lnkrexDep (sr2lvkpfrhdHdI L W)) hpH hEh hdv hpow hLg π φ
    (μ := μ2) (HD := HD) (PBx := EA) (CTX := CTX) (PAR := PB) hseg2 c2 c5 c7 c8 hP0
    (by ram_omega) (by ram_omega) (by ram_omega) (by ram_omega) (by ram_omega) le_rfl hHsp hsw (by ram_omega) hWH
  light_call hHm with r3 μ3 ⟨hHD, hk3⟩
  -- Proc C
  have pTe : numR * nP * (t * L.nb) = pT := by rw [hpT, hnPts, htnbd]
  have dTe : numR * numJ * (t * L.nb) = dT := by rw [hdT, hnDon, htnbd]
  have pTe' : nPts * (t * L.nb) = pT := by rw [hpT, htnbd]
  have dTe' : nDon * (t * L.nb) = dT := by rw [hdT, htnbd]
  have nPe : numR * nP = nPts := hnPts.symm
  have nDe : numR * numJ = nDon := hnDon.symm
  have hDat : (sr2lvkpDat L W η N es (sr2lvkpWord L W η N es φ)).par =
      sr2lvkpfrcaG L W η N es φ := rfl
  have hspC : EA + sr2lvkpfrccbD L W ≤ lim.space := by
    try rw [← ht] at hCsp
    try rw [← htnbd] at hCsp
    try rw [← hZ] at hCsp
    rw [← hR0d, ← hSCRF, ← hEA] at hCsp; exact hCsp
  have hCwE : ((sr2lvkpfrccbWB L W η N es numR numJ nP EA : ℕ) : ℤ) ≤ lim.word := by
    try rw [← ht] at hCw
    try rw [← htnbd] at hCw
    try rw [← hZ] at hCw
    rw [← hR0d, ← hSCRF, ← hEA] at hCw; exact hCw
  have hBIN' : ∀ x, BIN ≤ x → x < BIN + nPts → SCRF ≤ x ∧ x < EA := fun x h1 h2 =>
    hBb x h1 (by rw [← hnPts] at *; ram_omega)
  have hROW' : ∀ x, ROW ≤ x → x < ROW + nPts → SCRF ≤ x ∧ x < EA := fun x h1 h2 =>
    hRb x h1 (by rw [← hnPts] at *; ram_omega)
  have hBINe : BIN + nPts ≤ EA := hBE'
  have hROWe : ROW + nPts ≤ EA := hRE'
  have hHDsegk : ∀ a, a < HD → CTX + 2 ≤ a → μ3 a = μ2 a := fun a h1 h2 => hk3 a (by ram_omega) (Or.inl h1)
  have hI3 : Sr2lvkpfrccbIn S L W η N es (sr2lvkpWord L W η N es φ) π numR μ3 CTX PB ROW POOL BIN := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [sr2lvkpRamPar_length] at hi
      rw [hk3 _ (by ram_omega) (Or.inl (by ram_omega))]; exact hseg2 i (by rw [sr2lvkpRamPar_length]; exact hi)
    · rw [hHDsegk _ (by ram_omega) (by ram_omega)]; exact c2
    · rw [hHDsegk _ (by ram_omega) (by ram_omega)]; exact c3
    · rw [hHDsegk _ (by ram_omega) (by ram_omega)]; exact c4
    · rw [hHDsegk _ (by ram_omega) (by ram_omega)]; exact c5
    · rw [hHDsegk _ (by ram_omega) (by ram_omega)]; exact c6
    · rw [hHDsegk _ (by ram_omega) (by ram_omega)]; exact c7
    · intro v hv a ha
      have hx : v * nP + a < nPts := by
        have := sr2lvkdsl_mul nP hv; rw [hnPts]; clear * - this ha; ram_omega
      have h1 := (hBIN' (BIN + (v * nP + a)) (by ram_omega) (by ram_omega))
      have h2 := (hROW' (ROW + (v * nP + a)) (by ram_omega) (by ram_omega))
      obtain ⟨vb, vr⟩ := hbv v hv a ha
      refine ⟨?_, ?_⟩
      · rw [hk3 _ (by ram_omega) (Or.inr (by ram_omega)), hk2 _ (by ram_omega) (Or.inr h1.1)]; exact vb
      · rw [hk3 _ (by ram_omega) (Or.inr (by ram_omega)), hk2 _ (by ram_omega) (Or.inr h2.1)]; exact vr
    · intro j hj
      have hpj := hpool ⟨j, hj⟩
      have hlt : POOL + j < PB + sr2lvkprpNp L.nb := by ram_omega
      rw [hk3 _ (by ram_omega) (Or.inl (by ram_omega)), hk12 _ hlt]
      unfold sr2lvkpfrccmPool; rw [dif_pos hj]; exact hpj
  have hLay : Sr2lvkpfrccbLay L.nb numR numJ nP EA CTX DIGA (MPRE + numR * numJ * 1) PB ROW POOL BIN := by
    refine ⟨⟨by ram_omega, Or.inl (by ram_omega)⟩, by ram_omega, by ram_omega, by ram_omega, ⟨?_, ?_⟩,
      ⟨?_, ?_⟩, ⟨by ram_omega, Or.inl (by ram_omega)⟩⟩
    · rw [nPe]; ram_omega
    · rcases hRS with h | ⟨h0, h1⟩
      · exact Or.inr (Or.inr (by rw [mul_one, nDe]; ram_omega))
      · exact Or.inl (by rw [h0, h1]; simp)
    · rw [nPe]; ram_omega
    · rcases hBS with h | ⟨h0, h1⟩
      · exact Or.inr (Or.inr (by rw [mul_one, nDe]; ram_omega))
      · exact Or.inl (by rw [h0, h1]; simp)
  have eP : numR * nP * (sr2lvkpT L W η N es * L.nb) = pT := by rw [← ht, pTe]
  have eD : numR * numJ * (sr2lvkpT L W η N es * L.nb) = dT := by rw [← ht, dTe]
  have h12' : DIGA + numR * nP * (sr2lvkpT L W η N es * L.nb) ≤ DIGC := by rw [eP]; ram_omega
  have h23' : DIGC + numR * nP * (sr2lvkpT L W η N es * L.nb) ≤ DIGB := by rw [eP]; ram_omega
  have h34' : DIGB + numR * numJ * (sr2lvkpT L W η N es * L.nb) ≤ OUTER := by rw [eD]; ram_omega
  have h45' : OUTER + numR * nP * 1 ≤ RPRE := by rw [mul_one, nPe]; ram_omega
  have h56' : RPRE + numR * nP * 1 ≤ PCL := by rw [mul_one, nPe]; ram_omega
  have h67' : PCL + numR * nP * 1 ≤ MPRE := by rw [mul_one, nPe]; ram_omega
  have hn1' : numR * nP ≤ lim.space := by rw [nPe]; ram_omega
  have hn2' : numR * numJ ≤ lim.space := by rw [nDe]; ram_omega
  have hCm0 := sr2lvkpfrcci_meets (S := S) (L := L) (W := W) (η := η) (N := N) (es := es)
    (word := sr2lvkpWord L W η N es φ) (numR := numR) (numJ := numJ) (nP := nP) (π := π) hWc hBig
    (lim := lim) (P := Q) (b := iC) (iDiv := iDiv) (iPow := iPow) (iLog := iLg) (d := dp + 1)
    hLibC hdv hpow hLg (by ram_omega) (μ := μ3) hI3 hLay h12' h23' h34' h45' h56' h67' hP0 hspC
    hn1' hn2' hsw hCwE
  rw [← ht, ← htnbd] at hCm0
  have hCm := hCm0
  light_call hCm with r4 μ4 ⟨-, hDA, hDC, hDB, hOA, hOC, hPC, hOB, hk4⟩
  -- Proc D
  have hU : ∀ a, CTX + 2 ≤ a → a < DIGA → μ4 a = μ3 a := fun a h1 h2 =>
    hk4 a ⟨by ram_omega, Or.inr (Or.inl ⟨h1, h2⟩)⟩
  have hV : ∀ a, CTX + 2 ≤ a → a < HD → μ3 a = μ2 a := fun a h1 h2 =>
    hk3 a (by ram_omega) (Or.inl h2)
  have hRAD : ∀ g < L.nb, μ4 (RADA + g) = (((sr2lnkfA (sr2lvkpEnt L W η N es)).getD g 1 : ℕ) : ℤ) ∧
      μ4 (RADA + L.nb + g) = (((sr2lnkfB (sr2lvkpEnt L W η N es)).getD g 1 : ℕ) : ℤ) ∧
      μ4 (RADA + 2 * L.nb + g) = (((sr2lnkfC (sr2lvkpEnt L W η N es)).getD g 1 : ℕ) : ℤ) := by
    intro g hg
    obtain ⟨a1, a2, a3⟩ := hrad g hg
    refine ⟨?_, ?_, ?_⟩
    · rw [hU _ (by ram_omega) (by ram_omega), hV _ (by ram_omega) (by ram_omega)]; exact a1
    · rw [hU _ (by ram_omega) (by ram_omega), hV _ (by ram_omega) (by ram_omega)]; exact a2
    · rw [hU _ (by ram_omega) (by ram_omega), hV _ (by ram_omega) (by ram_omega)]; exact a3
  have hPHI4 : Seg μ4 PHI (sr2lvkpFrameOf L W η N es (numR := numR) π φ).Φ := fun i hi => by
    have hLe : (sr2lvkpFrameOf L W η N es (numR := numR) π φ).Φ.length ≤ sr2lvkpfrbpLP L W :=
      sr2lvkpfrh_len_le L W η N es (numR := numR) π φ
    rw [hU _ (by ram_omega) (by ram_omega), hV _ (by ram_omega) (by ram_omega)]; exact hphi i hi
  have hHD4 : ∀ i < 8, μ4 (HD + i) =
      ((sr2lvkpfrhdH (sr2lvkpFrameOf L W η N es (numR := numR) π φ) (sr2lvkprpIe L W η N es)).getD i 0 : ℕ) := by
    intro i hi
    rw [hU _ (by ram_omega) (by ram_omega)]; exact hHD i hi
  have hHDi : ∀ i < 8, ∀ x : ℕ, (sr2lvkpfrhdH (sr2lvkpFrameOf L W η N es (numR := numR) π φ)
      (sr2lvkprpIe L W η N es)).getD i 0 = x → μ4 (HD + i) = (x : ℤ) := fun i hi x hx => by
    rw [hHD4 i hi, hx]
  have hLPle : (sr2lvkpFrameOf L W η N es (numR := numR) π φ).Φ.length ≤ sr2lvkpfrbpLP L W :=
    sr2lvkpfrh_len_le L W η N es (numR := numR) π φ
  have hmA' := sr2lvkpfrccm_hmA L W η N es hWc hBig (numR := numR) π φ
  have hmC' := sr2lvkpfrccm_hmC L W η N es hWc hBig (numR := numR) π φ
  have hmB' := sr2lvkpfrccm_hmB L W η N es hWc hBig (numR := numR) π φ
  rw [← ht] at hmA' hmC' hmB'
  have hDm := sr2lvkpfrcd_meets (P := Q) (p := iD) (iT := iT) (iH := iHh) (iW := iW) (iC := iCc)
    (d := dp + 1) (nb := L.nb) hpD hT hH' hW' hC' (by ram_omega) (μ := μ4) (numR := numR)
    (numJ := numJ) (nP := nP) (t := t) (menu := sr2lvkpMenu L W)
    (F := sr2lvkpFrameOf L W η N es (numR := numR) π φ) (ie := sr2lvkprpIe L W η N es)
    (OUTER := OUTER) (RPRE := RPRE) (MPRE := MPRE) (DIGA := DIGA) (DIGC := DIGC) (DIGB := DIGB)
    (RADA := RADA) (BINI := BINI) (ROWI := ROWI) (MIDI := MIDI) (PCL := PCL) (PHI := PHI)
    (HD := HD) (OUT := OUT) (LO := CTX)
    (bsA := sr2lnkfA (sr2lvkpEnt L W η N es)) (bsB := sr2lnkfB (sr2lvkpEnt L W η N es))
    (bsC := sr2lnkfC (sr2lvkpEnt L W η N es))
    (fpA := fun l₁ l₂ c => sr2lvkpfrccmOA L W η N es (sr2lvkpWord L W η N es φ) nP l₁ l₂ c)
    (fdA := fun l₁ l₂ c => sr2lvkpfrccmDA L W η N es (sr2lvkpWord L W η N es φ) l₁ l₂ c)
    (fpC := fun l₁ l₂ c => sr2lvkpfrccmOC L W η N es (sr2lvkpWord L W η N es φ) l₁ l₂ c)
    (fdC := fun l₁ l₂ c => sr2lvkpfrccmDC L W η N es (sr2lvkpWord L W η N es φ) l₁ l₂ c)
    (fpB := sr2lvkpfrccmOB L W η N es π) (fdB := sr2lvkpfrccmDB L W η N es (sr2lvkpWord L W η N es φ) π)
    (by rw [sr2lnkf_lenA, sr2lvkpl_us_len]) (by rw [sr2lnkf_lenB, sr2lvkpl_us_len])
    (by rw [sr2lnkf_lenC, sr2lvkpl_us_len])
    (fun g _ => sr2lakf_A_pos _ g) (fun g _ => sr2lakf_B_pos _ g) (fun g _ => sr2lakf_C_pos _ g)
    (fun g hg => (hRAD g hg).1) (fun g hg => (hRAD g hg).2.1) (fun g hg => (hRAD g hg).2.2)
    hOA (by rw [htnbd] at hDA; exact hDA) hOC (by rw [htnbd] at hDC; exact hDC) hOB
    (by rw [htnbd] at hDB; exact hDB)
    hmA' hmC' hmB'
    (by
      intro v a
      have := hPC v.val v.isLt a.val a.isLt 0 (by norm_num)
      rw [show PCL + (v.val * nP + a.val) * 1 + 0 = PCL + v.val * nP + a.val by ring] at this
      rw [this]; rfl)
    hPHI4 (hHDi 0 (by norm_num) _ rfl) (hHDi 1 (by norm_num) _ rfl) (hHDi 2 (by norm_num) _ rfl)
    (hHDi 3 (by norm_num) _ rfl) (hHDi 4 (by norm_num) _ rfl) (hHDi 5 (by norm_num) _ rfl)
    (hHDi 6 (by norm_num) _ rfl) (hHDi 7 (by norm_num) _ rfl) hie (by rw [ht]; rfl) hFw.1 hFw.2.1 hFw.2.2.1
    ⟨hFw.2.2.2.1, hFw.2.2.2.2.1, hFw.2.2.2.2.2⟩
    (by (try simp only [pTe, dTe, pTe', dTe', nPe, nDe]); ram_omega) (by (try simp only [pTe, dTe, pTe', dTe', nPe, nDe]); ram_omega)
    (by (try simp only [pTe, dTe, pTe', dTe', nPe, nDe]); ram_omega) (by (try simp only [pTe, dTe, pTe', dTe', nPe, nDe]); ram_omega)
    (by (try simp only [pTe, dTe, pTe', dTe', nPe, nDe]); ram_omega) (by (try simp only [pTe, dTe, pTe', dTe', nPe, nDe]); ram_omega)
    (by (try simp only [pTe, dTe, pTe', dTe', nPe, nDe]); ram_omega) (by (try simp only [pTe, dTe, pTe', dTe', nPe, nDe]); ram_omega)
    (by (try simp only [pTe, dTe, pTe', dTe', nPe, nDe]); ram_omega) (by (try simp only [pTe, dTe, pTe', dTe', nPe, nDe]); ram_omega)
    (by (try simp only [pTe, dTe, pTe', dTe', nPe, nDe]); ram_omega) (by (try simp only [pTe, dTe, pTe', dTe', nPe, nDe]); ram_omega)
    (Or.inr (by ram_omega)) (by (try simp only [pTe, dTe, pTe', dTe', nPe, nDe]); ram_omega) (by ram_omega) htsp hsw
  have hOUTle : OUT ≤ PB := by have := hEnd; unfold sr2lkrfwEnd at this; ram_omega
  light_call hDm with r5 μ5 ⟨rfl, hFL5, hk5⟩
  light_set ((sr2lkrfwEnd OUT numR numJ nP
    (sr2lvkpFrameOf L W η N es (numR := numR) π φ).Φ.length : ℕ) : ℤ)
  refine ⟨_, rfl, ?_, hEnd, hFL5, fun a ha => ?_⟩
  · unfold sr2lkrfwEnd; ram_omega
  · change μ5 a = μ a
    rw [hk5 a (Or.inl ha) (Or.inl (by ram_omega))]
    rw [hk4 a ⟨by ram_omega, Or.inl (by ram_omega)⟩, hk3 a (by ram_omega) (Or.inl (by ram_omega)),
      hk2 a (by ram_omega) (Or.inl (by ram_omega))]
    exact hk1 a (Or.inl (by ram_omega))

end Inner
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
# Projected wFrame: the core (`ModSr2LayVisKindProjRamFrCore`)

Prefix `sr2lvkpft`. `sr2lvkpft_core`: the top procedure of the code block `sr2lvkpftCode`
(ModSr2LayVisKindProjRamFrTop) run on the contract's arguments `sr2lcArgs ++ [FR, OUT] ++ es ++ [PB]`
(`PB = OUT + bnd`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lvkpft_code_eq (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (m b : ℕ) :
    sr2lvkpftCode L W m b =
      [sr2lvkpftTop m (b + 1), sr2lvkpftBody L.nb (sr2lvkpfrbpLP L W) (b + 88) (b + 52) (b + 61)
        (b + 63) (b + 85)] ++ (sr2lvkpglLib L W (b + 2) ++
      (sr2lvkdfwLib (b + 27) (b + 48) (b + 49) (b + 50) (b + 51) ++
      ([srLog2Body, srDivNatBody, sr2lkreBitsBody, sr2lkreLowBody, sr2lkrePassBody,
   sr2lvkpfrbpBody L.nb (sr2lvkpfrbpLP L W) (b + 53) (b + 54) (b + 55) (b + 56),
   sr2lakrfxBody (b + 57), sr2lakrfxBody (b + 58), sr2lakrfxBody (b + 59), sr2lakrfxBody (b + 60),
   sr2lnkrexBody 5 2 (b + 48) (b + 3) (b + 47) (sr2lvkpfrbpER L W 0),
   sr2lnkrexBody 5 2 (b + 48) (b + 3) (b + 47) (sr2lvkpfrbpER L W 1),
   sr2lnkrexBody 5 2 (b + 48) (b + 3) (b + 47) (sr2lvkpfrbpER L W 2),
   sr2lnkrexBody 5 2 (b + 48) (b + 3) (b + 47) (sr2lvkpfrbpEP L W),
   sr2lakrfxBody (b + 62),
   sr2lnkrexBody 5 2 (b + 48) (b + 3) (b + 47) (sr2lvkpfrhdHdI L W)] ++
  (sr2lvkpfrcciLib L W (b + 63) (b + 48) (b + 3) (b + 47) ++
  [sr2lvkpfrcdBody L.nb (b + 86) (b + 45), sr2lkrftBody (b + 87), sr2lkrfhBody,
   sr2lvkpfrcaBody (sr2lvkprpNp L.nb) (b + 2) (b + 47) (b + 27)])))) := by
  simp [sr2lvkpftCode]

theorem sr2lvkpft_code_gl (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (m b i : ℕ) (hi : i < 25) :
    (sr2lvkpftCode L W m b)[2 + i]? = (sr2lvkpglLib L W (b + 2))[i]? := by
  rw [sr2lvkpft_code_eq, List.getElem?_append_right (by simp <;> omega)]
  simp only [List.length_cons, List.length_nil]
  rw [show 2 + i - (0 + 1 + 1) = i by omega, List.getElem?_append_left (by simp [sr2lvkpglLib] <;> omega)]

theorem sr2lvkpft_code_dfw (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (m b i : ℕ) (hi : i < 20) :
    (sr2lvkpftCode L W m b)[27 + i]? = (sr2lvkdfwLib (b + 27) (b + 48) (b + 49) (b + 50) (b + 51))[i]? := by
  rw [sr2lvkpft_code_eq, List.getElem?_append_right (by simp <;> omega)]
  simp only [List.length_cons, List.length_nil]
  rw [show 27 + i - (0 + 1 + 1) = 25 + i by omega, List.getElem?_append_right (by simp [sr2lvkpglLib] <;> omega)]
  rw [show 25 + i - (sr2lvkpglLib L W (b + 2)).length = i by (simp [sr2lvkpglLib]),
    List.getElem?_append_left (by simp [sr2lvkdfwLib] <;> omega)]

theorem sr2lvkpft_code_cci (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (m b i : ℕ) (hi : i < 22) :
    (sr2lvkpftCode L W m b)[63 + i]? = (sr2lvkpfrcciLib L W (b + 63) (b + 48) (b + 3) (b + 47))[i]? := by
  rw [sr2lvkpft_code_eq, List.getElem?_append_right (by simp <;> omega)]
  simp only [List.length_cons, List.length_nil]
  rw [show 63 + i - (0 + 1 + 1) = 61 + i by omega, List.getElem?_append_right (by simp [sr2lvkpglLib] <;> omega)]
  rw [show 61 + i - (sr2lvkpglLib L W (b + 2)).length = 36 + i by (simp [sr2lvkpglLib] <;> omega),
    List.getElem?_append_right (by simp [sr2lvkdfwLib] <;> omega)]
  rw [show 36 + i - (sr2lvkdfwLib (b + 27) (b + 48) (b + 49) (b + 50) (b + 51)).length = 16 + i by
    (simp [sr2lvkdfwLib] <;> omega), List.getElem?_append_right (by simp <;> omega)]
  simp only [List.length_cons, List.length_nil]
  rw [show 16 + i - 16 = i by omega, List.getElem?_append_left (by simp [sr2lvkpfrcciLib] <;> omega)]


/-- The arithmetic bundle of the core (space, word and size bounds), at `lim`. -/
structure Sr2lvkpftAr (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)
    (lim : Limits) (numR : ℕ) {numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (POOL FR PB OUT : ℕ) : Prop where
  hsw : (lim.space : ℤ) ≤ lim.word
  htsp : sr2lvkpT L W η N es ≤ lim.space
  htnb : sr2lvkpT L W η N es * L.nb ≤ lim.space
  hie : (sr2lvkpMenu L W)[sr2lvkprpIe L W η N es]? = some (sr2lvkpEnt L W η N es)
  hFw : ((sr2lvkpFrameOf L W η N es (numR := numR) π φ).nBin : ℤ) ≤ lim.word ∧
      ((sr2lvkpFrameOf L W η N es (numR := numR) π φ).nRow : ℤ) ≤ lim.word ∧
      ((sr2lvkpFrameOf L W η N es (numR := numR) π φ).nMid : ℤ) ≤ lim.word ∧
      ((sr2lvkprpIe L W η N es : ℕ) : ℤ) ≤ lim.word ∧
      ((sr2lvkpFrameOf L W η N es (numR := numR) π φ).nCls : ℤ) ≤ lim.word ∧
      ((sr2lvkpFrameOf L W η N es (numR := numR) π φ).nOut : ℤ) ≤ lim.word
  hEnd : sr2lkrfwEnd OUT numR numJ nP
      (sr2lvkpFrameOf L W η N es (numR := numR) π φ).Φ.length ≤ PB
  hspA : sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB +
        sr2lvkpftZ L.nb (sr2lvkpfrbpLP L W) numR numJ nP (sr2lvkpT L W η N es * L.nb))
        numR numJ nP 1 +
      sr2lvkdfwLen (sr2lvkpfrcaWb L W η N es numR numJ nP) numR numJ nP (sr2lvgSL numJ nP) ≤
      lim.space
  hwordA : (((2 * sr2lvkpfrcaWb L W η N es numR numJ nP + 3) *
      2 ^ (2 * sr2lvkpfrcaWb L W η N es numR numJ nP + 2) : ℕ) : ℤ) + lim.space ≤ lim.word
  hBsp : sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB +
        sr2lvkpftZ L.nb (sr2lvkpfrbpLP L W) numR numJ nP (sr2lvkpT L W η N es * L.nb))
        numR numJ nP 1 + sr2lvkpfrbpDd L W ≤ lim.space
  hBw : ((sr2lvkpfrhWB L W + sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB +
        sr2lvkpftZ L.nb (sr2lvkpfrbpLP L W) numR numJ nP (sr2lvkpT L W η N es * L.nb))
        numR numJ nP 1 + numR + numJ + nP : ℕ) : ℤ) ≤ lim.word
  hHsp : sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB +
        sr2lvkpftZ L.nb (sr2lvkpfrbpLP L W) numR numJ nP (sr2lvkpT L W η N es * L.nb))
        numR numJ nP 1 + (5 + sr2lnkrexDep (sr2lvkpfrhdHdI L W)) ≤ lim.space
  hHw : ((sr2lvkpfrhdWBI L W η N es PB nP numJ numR (sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB +
        sr2lvkpftZ L.nb (sr2lvkpfrbpLP L W) numR numJ nP (sr2lvkpT L W η N es * L.nb))
        numR numJ nP 1) : ℕ) : ℤ) ≤ lim.word
  hCsp : sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB +
        sr2lvkpftZ L.nb (sr2lvkpfrbpLP L W) numR numJ nP (sr2lvkpT L W η N es * L.nb))
        numR numJ nP 1 + sr2lvkpfrccbD L W ≤ lim.space
  hCw : ((sr2lvkpfrccbWB L W η N es numR numJ nP (sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB +
        sr2lvkpftZ L.nb (sr2lvkpfrbpLP L W) numR numJ nP (sr2lvkpT L W η N es * L.nb))
        numR numJ nP 1) : ℕ) : ℤ) ≤ lim.word
  hvw : (numR : ℤ) ≤ lim.word ∧ (numJ : ℤ) ≤ lim.word ∧ (nP : ℤ) ≤ lim.word ∧
    (POOL : ℤ) ≤ lim.word ∧ (FR : ℤ) ≤ lim.word ∧ (OUT : ℤ) ≤ lim.word ∧ (PB : ℤ) ≤ lim.word


set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **The core**: the top procedure. -/
theorem sr2lvkpft_core {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    (hWc : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) {η : ℚ} {N : ℕ}
    {lim : Limits} {Q : Program} {b dp m : ℕ}
    (hQ : ∀ i < 89, Q[b + i]? = (sr2lvkpftCode L W m b)[i]?) (hd : dp + 16 < lim.depth)
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {π : Fin numJ → Fin nP} {POOL SLOTS FR OUT PB : ℕ}
    (es : List ℕ) (hm : es.length = m)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (hseg : Seg μ PB (sr2lvkpRamPar S L W η N es))
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hlimG : Sr2lvkpgiLim lim L W η N es PB FR (PB + sr2lvkprpNp L.nb))
    (hpool : ∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ))
    (hPA : POOL + numJ ≤ PB + sr2lvkprpNp L.nb) (hP0 : 0 < nP)
    (A : Sr2lvkpftAr L W η N es lim numR π φ POOL FR PB OUT) :
    Meets lim Q b dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [((PB : ℕ) : ℤ)]) μ
      (sr2lvkpftT L W η N es numR π φ PB + 50)
      (fun res μ' => ∃ END : ℕ, res = (END : ℤ) ∧ OUT ≤ END ∧ END ≤ PB ∧
        Sr2lcFrameLoc μ' OUT END (sr2lvkpMenu L W)
          (sr2lvkpFrameOf L W η N es (numR := numR) π φ) ∧ ∀ a < OUT, μ' a = μ a) := by
  have g1 : Q[b + 1]? = some (sr2lvkpftBody L.nb (sr2lvkpfrbpLP L W) (b + 88) (b + 52) (b + 61)
      (b + 63) (b + 85)) := by
    simpa [sr2lvkpft_code_eq, sr2lvkpglLib, sr2lvkdfwLib, sr2lvkpfrcciLib] using hQ 1 (by norm_num)
  have gA : Q[b + 88]? = some (sr2lvkpfrcaBody (sr2lvkprpNp L.nb) (b + 2) (b + 47) (b + 27)) := by
    simpa [sr2lvkpft_code_eq, sr2lvkpglLib, sr2lvkdfwLib, sr2lvkpfrcciLib] using hQ 88 (by norm_num)
  have gG : ∀ i < 25, Q[(b + 2) + i]? = (sr2lvkpglLib L W (b + 2))[i]? := fun i hi => by
    rw [show b + 2 + i = b + (2 + i) by ring, hQ _ (by omega), sr2lvkpft_code_gl L W m b i hi]
  have gF : ∀ i < 20, Q[(b + 27) + i]? =
      (sr2lvkdfwLib (b + 27) (b + 48) (b + 49) (b + 50) (b + 51))[i]? := fun i hi => by
    rw [show b + 27 + i = b + (27 + i) by ring, hQ _ (by omega), sr2lvkpft_code_dfw L W m b i hi]
  have gLg : Q[b + 47]? = some srLog2Body := by simpa [sr2lvkpft_code_eq, sr2lvkpglLib, sr2lvkdfwLib, sr2lvkpfrcciLib] using hQ 47 (by norm_num)
  have gdv : Q[b + 48]? = some srDivNatBody := by simpa [sr2lvkpft_code_eq, sr2lvkpglLib, sr2lvkdfwLib, sr2lvkpfrcciLib] using hQ 48 (by norm_num)
  have gbits : Q[b + 49]? = some sr2lkreBitsBody := by
    simpa [sr2lvkpft_code_eq, sr2lvkpglLib, sr2lvkdfwLib, sr2lvkpfrcciLib] using hQ 49 (by norm_num)
  have glow : Q[b + 50]? = some sr2lkreLowBody := by
    simpa [sr2lvkpft_code_eq, sr2lvkpglLib, sr2lvkdfwLib, sr2lvkpfrcciLib] using hQ 50 (by norm_num)
  have gpass : Q[b + 51]? = some sr2lkrePassBody := by
    simpa [sr2lvkpft_code_eq, sr2lvkpglLib, sr2lvkdfwLib, sr2lvkpfrcciLib] using hQ 51 (by norm_num)
  have gB : Q[b + 52]? = some (sr2lvkpfrbpBody L.nb (sr2lvkpfrbpLP L W) (b + 53) (b + 54) (b + 55)
      (b + 56)) := by simpa [sr2lvkpft_code_eq, sr2lvkpglLib, sr2lvkdfwLib, sr2lvkpfrcciLib] using hQ 52 (by norm_num)
  have gR0 : Q[b + 53]? = some (sr2lakrfxBody (b + 57)) := by
    simpa [sr2lvkpft_code_eq, sr2lvkpglLib, sr2lvkdfwLib, sr2lvkpfrcciLib] using hQ 53 (by norm_num)
  have gR1 : Q[b + 54]? = some (sr2lakrfxBody (b + 58)) := by
    simpa [sr2lvkpft_code_eq, sr2lvkpglLib, sr2lvkdfwLib, sr2lvkpfrcciLib] using hQ 54 (by norm_num)
  have gR2 : Q[b + 55]? = some (sr2lakrfxBody (b + 59)) := by
    simpa [sr2lvkpft_code_eq, sr2lvkpglLib, sr2lvkdfwLib, sr2lvkpfrcciLib] using hQ 55 (by norm_num)
  have gPh : Q[b + 56]? = some (sr2lakrfxBody (b + 60)) := by
    simpa [sr2lvkpft_code_eq, sr2lvkpglLib, sr2lvkdfwLib, sr2lvkpfrcciLib] using hQ 56 (by norm_num)
  have gE0 : Q[b + 57]? = some (sr2lnkrexBody 5 2 (b + 48) (b + 3) (b + 47) (sr2lvkpfrbpER L W 0)) := by
    simpa [sr2lvkpft_code_eq, sr2lvkpglLib, sr2lvkdfwLib, sr2lvkpfrcciLib] using hQ 57 (by norm_num)
  have gE1 : Q[b + 58]? = some (sr2lnkrexBody 5 2 (b + 48) (b + 3) (b + 47) (sr2lvkpfrbpER L W 1)) := by
    simpa [sr2lvkpft_code_eq, sr2lvkpglLib, sr2lvkdfwLib, sr2lvkpfrcciLib] using hQ 58 (by norm_num)
  have gE2 : Q[b + 59]? = some (sr2lnkrexBody 5 2 (b + 48) (b + 3) (b + 47) (sr2lvkpfrbpER L W 2)) := by
    simpa [sr2lvkpft_code_eq, sr2lvkpglLib, sr2lvkdfwLib, sr2lvkpfrcciLib] using hQ 59 (by norm_num)
  have gEP : Q[b + 60]? = some (sr2lnkrexBody 5 2 (b + 48) (b + 3) (b + 47) (sr2lvkpfrbpEP L W)) := by
    simpa [sr2lvkpft_code_eq, sr2lvkpglLib, sr2lvkdfwLib, sr2lvkpfrcciLib] using hQ 60 (by norm_num)
  have gH : Q[b + 61]? = some (sr2lakrfxBody (b + 62)) := by
    simpa [sr2lvkpft_code_eq, sr2lvkpglLib, sr2lvkdfwLib, sr2lvkpfrcciLib] using hQ 61 (by norm_num)
  have gEh : Q[b + 62]? = some (sr2lnkrexBody 5 2 (b + 48) (b + 3) (b + 47) (sr2lvkpfrhdHdI L W)) := by
    simpa [sr2lvkpft_code_eq, sr2lvkpglLib, sr2lvkdfwLib, sr2lvkpfrcciLib] using hQ 62 (by norm_num)
  have gpow : Q[b + 3]? = some paPow2Body := by
    have := hQ 3 (by norm_num)
    rw [show 3 = 2 + 1 from rfl, sr2lvkpft_code_gl L W m b 1 (by norm_num)] at this
    simpa [sr2lvkpglLib] using this
  have gC : ∀ i < 22, Q[(b + 63) + i]? =
      (sr2lvkpfrcciLib L W (b + 63) (b + 48) (b + 3) (b + 47))[i]? := fun i hi => by
    rw [show b + 63 + i = b + (63 + i) by ring, hQ _ (by omega), sr2lvkpft_code_cci L W m b i hi]
  have gD : Q[b + 85]? = some (sr2lvkpfrcdBody L.nb (b + 86) (b + 45)) := by
    simpa [sr2lvkpft_code_eq, sr2lvkpglLib, sr2lvkdfwLib, sr2lvkpfrcciLib] using hQ 85 (by norm_num)
  have gT : Q[b + 86]? = some (sr2lkrftBody (b + 87)) := by
    simpa [sr2lvkpft_code_eq, sr2lvkpglLib, sr2lvkdfwLib, sr2lvkpfrcciLib] using hQ 86 (by norm_num)
  have gHh : Q[b + 87]? = some sr2lkrfhBody := by
    simpa [sr2lvkpft_code_eq, sr2lvkpglLib, sr2lvkdfwLib, sr2lvkpfrcciLib] using hQ 87 (by norm_num)
  have gW : Q[b + 45]? = some (sr2lkrfwBody (b + 46)) := by
    have := gF 18 (by norm_num)
    simpa [sr2lvkdfwLib, add_assoc] using this
  have gCc : Q[b + 46]? = some sr2lkrfcBody := by
    have := gF 19 (by norm_num)
    simpa [sr2lvkdfwLib, add_assoc] using this
  obtain ⟨hvR, hvJ, hvP, hvPl, hvFR, hvO, hvB⟩ := A.hvw
  have hin := sr2lvkpft_inner (S := S) (L := L) (W := W) (η := η) (N := N) hWc hBig
    (lim := lim) (Q := Q) (p := b + 1) (dp := dp + 1) (hp := g1) (hpA := gA) (hG := gG) (hF := gF)
    (hLg := gLg) (hdv := gdv) (hbits := gbits) (hlow := glow) (hpass := gpass) (hpB := gB)
    (hR0 := gR0) (hR1' := gR1) (hR2 := gR2) (hPh := gPh) (hE0 := gE0) (hE1 := gE1) (hE2 := gE2)
    (hEP := gEP) (hpow := gpow) (hpD := gD) (hT := gT) (hH' := gHh) (hW' := gW) (hC' := gCc)
    (hpH := gH) (hEh := gEh) (hdp := by omega) (μ := μ) (numR := numR) (numJ := numJ) (nP := nP)
    (POOL := POOL) (FR := FR) (PB := PB) (OUT := OUT) (π := π) es φ (sr2lvkpEnt L W η N es)
    hseg hdig hlimG hpool hPA hP0 (hsw := A.hsw) (htsp := A.htsp) (htnb := A.htnb)
    (hie := A.hie) (hFw := A.hFw) (hEnd := A.hEnd) (hLibC := gC) (hCsp := A.hCsp) (hCw := A.hCw)
    (hspA := A.hspA) (hwordA := A.hwordA) (hBsp := A.hBsp) (hBw := A.hBw) (hHsp := A.hHsp)
    (hHw := A.hHw)
  have q0 : Q[b]? = some (sr2lvkpftTop m (b + 1)) := by
    simpa [sr2lvkpft_code_eq, sr2lvkpglLib, sr2lvkdfwLib, sr2lvkpfrcciLib] using hQ 0 (by norm_num)
  refine Meets.of_body q0 ?_
  unfold sr2lvkpftTop
  set vals := sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++
    es.map (fun e : ℕ => (e : ℤ)) ++ [((PB : ℕ) : ℤ)] with hvals
  have h14 := sr2lkrw_args_len csr N nP POOL SLOTS
  have fA : ∀ i < 14, frame vals i = (sr2lcArgs csr N nP POOL SLOTS).getD i 0 := fun i hi => by
    simp only [hvals, frame, List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (by omega)]
  have hFR' : frame vals 14 = (FR : ℤ) := by
    simp only [hvals, frame, List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), h14]
    simp
  have hOC : frame vals 15 = (OUT : ℤ) := by
    simp only [hvals, frame, List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), h14]
    simp
  have hPBv : frame vals (16 + m) = (PB : ℤ) := by
    simp only [frame, List.getD_eq_getElem?_getD]
    rw [hvals, List.getElem?_append_right (by simp [h14, hm]; omega)]
    simp [h14, hm]
    rw [show 16 + m - (14 + (m + 1 + 1)) = 0 by omega]; rfl
  have hR : frame vals 1 = (numR : ℤ) := by rw [fA 1 (by norm_num)]; simp [sr2lcArgs]
  have hJ : frame vals 3 = (numJ : ℤ) := by rw [fA 3 (by norm_num)]; simp [sr2lcArgs]
  have hnP : frame vals 11 = (nP : ℤ) := by
    rw [fA 11 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have hPl : frame vals 12 = (POOL : ℤ) := by
    rw [fA 12 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have hPBv2 : vals[16 + m]?.getD 0 = (PB : ℤ) := by simpa [frame] using hPBv
  have ghFR := by simpa [frame] using hFR'
  have ghPl := by simpa [frame] using hPl
  have ghR := by simpa [frame] using hR
  have ghJ := by simpa [frame] using hJ
  have ghnP := by simpa [frame] using hnP
  have ghOC := by simpa [frame] using hOC
  light_head
  refine Ends.callToThen hin ?_ ?_ ?_ ?_
  · rintro r μ' hpost; light_skip; exact hpost
  · light_side [hPBv, hPBv2, hFR', hPl, hR, hJ, hnP, hOC, ghFR, ghPl, ghR, ghJ, ghnP, ghOC, hvR, hvJ, hvP, hvPl, hvFR, hvO, hvB]
  · omega
  · light_time [hPBv, hPBv2, hFR', hPl, hR, hJ, hnP, hOC, ghFR, ghPl, ghR, ghJ, ghnP, ghOC]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2lvkpa`. The wFrame package (`sr2lvkpa_fr_done`, ModSr2LayVisKindProjRamFrP) is the core
`sr2lvkpft_core` (ModSr2LayVisKindProjRamFrCore) run under a restricted space `Sp`. What is left is
pure arithmetic (`Sr2lvkpaFrFits`):
* a polynomial need `need η` (`PolyNeedN`), output-bound constants `c0, d0`, a threshold `N0`;
* the fit: from the contract's hypotheses (with `(need ps).Ok lim (OUT + bnd + np) dp`,
  `PB = OUT + bnd`) a restricted space `Sp ≤ lim.space` in which the core's arithmetic bundle
  `Sr2lvkpftAr` holds at `{lim with space := Sp}` (depth `dp + 16`, `0 < numR`, `0 < nP`,
  `Sr2lvkpgiLim`), and an instance-free time `T N es` bounding `sr2lvkpftT … + 50`.
Stub `sr2lvkpa_frfit`: such data for all `η`, fitting at every `0 < η ≤ σ²/16`, with the cost
`T ≤ N^{F − d + kη η}` (polylog, `Sr2lvkpaCost`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The fit of the wFrame package** at `η`. -/
def Sr2lvkpaFrFits (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (need : List ℕ → Need) (T : ℕ → List ℕ → ℕ) (c0 d0 N0 : ℕ) : Prop :=
  ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS FR OUT c d : ℕ)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2),
    c0 ≤ c → d0 ≤ d → N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUT →
    (sr2lvkpFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
      (sr2lvkpFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).peB →
    FR + 2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es ≤ OUT →
    (need (sr2lkrwPs N numR numI numJ w)).Ok lim
      (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lvkprpNp L.nb) dp →
    ∃ Sp : ℕ, Sp ≤ lim.space ∧ dp + 16 < lim.depth ∧ 0 < nP ∧
      Sr2lvkpgiLim { lim with space := Sp } L W η N es
        (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) FR
        (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lvkprpNp L.nb) ∧
      Sr2lvkpftAr L W η N es { lim with space := Sp } numR π φ POOL FR
        (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) OUT ∧
      sr2lvkpftT L W η N es numR π φ (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) + 50 ≤
        T N es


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
# Projected wFrame fit, part F: header word facts (`ModSr2LayVisKindProjRamFrFitF`)

Prefix `sr2lvkpaff`. `sr2lvkpaff_hFw` (frame header fields ≤ `sr2lvkpfrhdWBI`), additivity of the word
bounds in the address argument.
-/
namespace APSPResearch.Modular.SharedRows
open Light
theorem sr2lvkpaff_hFw (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) (PB EA : ℕ) :
    (sr2lvkpFrameOf L W η N es (numR := numR) π φ).nBin ≤ sr2lvkpfrhdWBI L W η N es PB nP numJ numR EA ∧
    (sr2lvkpFrameOf L W η N es (numR := numR) π φ).nRow ≤ sr2lvkpfrhdWBI L W η N es PB nP numJ numR EA ∧
    (sr2lvkpFrameOf L W η N es (numR := numR) π φ).nMid ≤ sr2lvkpfrhdWBI L W η N es PB nP numJ numR EA ∧
    sr2lvkprpIe L W η N es ≤ sr2lvkpfrhdWBI L W η N es PB nP numJ numR EA ∧
    (sr2lvkpFrameOf L W η N es (numR := numR) π φ).nCls ≤ sr2lvkpfrhdWBI L W η N es PB nP numJ numR EA ∧
    (sr2lvkpFrameOf L W η N es (numR := numR) π φ).nOut ≤ sr2lvkpfrhdWBI L W η N es PB nP numJ numR EA := by
  have hv := sr2lvkpfrhd_vals L W η N es (numR := numR) π φ PB
  unfold sr2lvkpfrhdH at hv
  have e2 := congrArg (fun l => l.getD 2 0) hv
  have e3 := congrArg (fun l => l.getD 3 0) hv
  have e4 := congrArg (fun l => l.getD 4 0) hv
  have e5 := congrArg (fun l => l.getD 5 0) hv
  have e6 := congrArg (fun l => l.getD 6 0) hv
  simp only [List.getD_cons_succ, List.getD_cons_zero] at e2 e3 e4 e5 e6
  have e5' : (sr2lvkpFrameOf L W η N es (numR := numR) π φ).nCls = numR * nP := by
    rw [← e5]; simp [Sr2lvkpfrhdIn.vals, sr2lvkpfrhdInst]
  have e6' : (sr2lvkpFrameOf L W η N es (numR := numR) π φ).nOut =
      (sr2lvkpfrhdInst L W η N es PB nP numJ numR).hdOut := by
    rw [← e6]; simp [Sr2lvkpfrhdIn.vals]
  unfold sr2lvkpfrhdWBI Sr2lvkpfrhdIn.wb
  simp only [sr2lvkpfrhdInst] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | skip
theorem sr2lvkpaff_hdWBI_add (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (PB nP numJ numR EA : ℕ) :
    sr2lvkpfrhdWBI L W η N es PB nP numJ numR EA =
      sr2lvkpfrhdWBI L W η N es PB nP numJ numR 0 + EA := by
  unfold sr2lvkpfrhdWBI Sr2lvkpfrhdIn.wb
  omega

theorem sr2lvkpaff_ccbWB_add (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (numR numJ nP EA : ℕ) :
    sr2lvkpfrccbWB L W η N es numR numJ nP EA = sr2lvkpfrccbWB L W η N es numR numJ nP 0 + EA := by
  unfold sr2lvkpfrccbWB sr2lvkpfrccbY
  omega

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
# Projected wFrame fit, part H: the arithmetic bundle (`ModSr2LayVisKindProjRamFrFitH`)

Prefix `sr2lvkpaff`. `sr2lvkpaff_ar`: the bundle `Sr2lvkpftAr` at the restricted space `Sp`, given
`PB + np + (XS + XE) ≤ Sp` and `Sp + (XW + XEW) ≤ lim.space` (`XS`, `XW` the ED shapes
`sr2lvkpefXS`, `sr2lvkpefXW`; `XE`, `XEW` the extra space and words of the frame writer). Pure
bookkeeping (no polynomial bounds).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Def

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The tail scratch of the pieces (dense writer, B, header, C). -/
noncomputable def sr2lvkpaffTail (numR numJ nP : ℕ) : ℕ :=
  sr2lvkdfwLen (sr2lvkpfrcaWb L W η N es numR numJ nP) numR numJ nP (sr2lvgSL numJ nP) +
    sr2lvkpfrbpDd L W + (5 + sr2lnkrexDep (sr2lvkpfrhdHdI L W)) + sr2lvkpfrccbD L W

/-- The extra space of the frame writer. -/
noncomputable def sr2lvkpaffXE (numR numJ nP : ℕ) : ℕ :=
  sr2lvkpftZ L.nb (sr2lvkpfrbpLP L W) numR numJ nP (sr2lvkpT L W η N es * L.nb) + 13 +
    3 * (numR * nP) + numR * numJ + sr2lvkpaffTail L W η N es numR numJ nP +
    sr2lvkpT L W η N es * L.nb

/-- The extra words of the frame writer. -/
noncomputable def sr2lvkpaffXEW (numR numJ nP : ℕ) : ℕ :=
  (2 * sr2lvkpfrcaWb L W η N es numR numJ nP + 3) *
      2 ^ (2 * sr2lvkpfrcaWb L W η N es numR numJ nP + 2) +
    sr2lvkpfrhWB L W + numR + numJ + nP + sr2lvkpfrhdWBI L W η N es 0 nP numJ numR 0 +
    sr2lvkpfrccbWB L W η N es numR numJ nP 0

theorem sr2lvkpaff_XS_ge (numR nP : ℕ) :
    sr2lvkpgiLen L W η N es ≤ sr2lvkpefXS L W η N es numR nP ∧
      sr2lvkpT L W η N es ≤ sr2lvkpefXS L W η N es numR nP := by
  have hlen : sr2lvkpgiLen L W η N es = 11 + (2 * (2 ^ (sr2lvkpGd L W N es).nK *
      (sr2lvkpGd L W N es).NF) + 2 * (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpgiNO L W η N es)) +
      sr2lvkpgiW L W η N es + 2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK * L.nb +
      (sr2lvkpruList L W).length + sr2lvkpraLen L.nb +
      ((sr2lvkpGd L W N es).Bt + 1) * ((sr2lvkpGd L W N es).Bt + 1) + sr2lvkpgiW L W η N es := rfl
  unfold sr2lvkpefXS sr2lvkpefPS
  constructor <;> omega

set_option maxHeartbeats 8000000 in
theorem sr2lvkpaff_ar {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (lim : Limits) (Sp POOL FR PB OUT : ℕ)
    (hS1 : PB + (32 + 16 * L.nb) + (sr2lvkpefXS L W η N es numR nP +
      sr2lvkpaffXE L W η N es numR numJ nP) ≤ Sp)
    (hS2 : Sp + (sr2lvkpefXW L W η N es numR nP + sr2lvkpaffXEW L W η N es numR numJ nP) ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hie : (sr2lvkpMenu L W)[sr2lvkprpIe L W η N es]? = some (sr2lvkpEnt L W η N es))
    (hEnd : sr2lkrfwEnd OUT numR numJ nP
      (sr2lvkpFrameOf L W η N es (numR := numR) π φ).Φ.length ≤ PB)
    (hOP : OUT ≤ PB) (hFO : FR ≤ OUT) (hPO : POOL ≤ PB + (32 + 16 * L.nb)) :
    Sr2lvkpftAr L W η N es { lim with space := Sp } numR π φ POOL FR PB OUT := by
  obtain ⟨hlen, hT⟩ := sr2lvkpaff_XS_ge L W η N es numR nP
  have hw : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ lim.space := by exact_mod_cast hx
    linarith
  have hnp : sr2lvkprpNp L.nb = 32 + 16 * L.nb := rfl
  have hR0 : sr2lvkpfrcaR0 L W η N es PB = PB + (32 + 16 * L.nb) + sr2lvkpgiLen L W η N es := rfl
  have hHd := sr2lvkpaff_hdWBI_add L W η N es 0 nP numJ numR
    (sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB +
        sr2lvkpftZ L.nb (sr2lvkpfrbpLP L W) numR numJ nP (sr2lvkpT L W η N es * L.nb))
        numR numJ nP 1)
  have hHd' := sr2lvkpaff_hdWBI_add L W η N es PB nP numJ numR
    (sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB +
        sr2lvkpftZ L.nb (sr2lvkpfrbpLP L W) numR numJ nP (sr2lvkpT L W η N es * L.nb))
        numR numJ nP 1)
  have hHd0 : sr2lvkpfrhdWBI L W η N es PB nP numJ numR 0 =
      sr2lvkpfrhdWBI L W η N es 0 nP numJ numR 0 := by
    rfl
  have hCc := sr2lvkpaff_ccbWB_add L W η N es numR numJ nP
    (sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB +
        sr2lvkpftZ L.nb (sr2lvkpfrbpLP L W) numR numJ nP (sr2lvkpT L W η N es * L.nb))
        numR numJ nP 1)
  unfold sr2lvkpaffXE sr2lvkpaffTail at hS1
  unfold sr2lvkpaffXEW at hS2
  obtain ⟨EA, hEA⟩ : ∃ x, x = sr2lkrfwEnd (sr2lvkpfrcaR0 L W η N es PB +
        sr2lvkpftZ L.nb (sr2lvkpfrbpLP L W) numR numJ nP (sr2lvkpT L W η N es * L.nb))
        numR numJ nP 1 := ⟨_, rfl⟩
  rw [← hEA] at hHd hHd' hCc
  have hEAv : EA = PB + (32 + 16 * L.nb) + sr2lvkpgiLen L W η N es +
      sr2lvkpftZ L.nb (sr2lvkpfrbpLP L W) numR numJ nP (sr2lvkpT L W η N es * L.nb) + 12 +
      3 * (numR * nP) + numR * numJ + 1 := by rw [hEA, hR0]; unfold sr2lkrfwEnd; omega
  have hSp : Sp ≤ lim.space := by omega
  have hHw : ((sr2lvkpfrhdWBI L W η N es PB nP numJ numR EA : ℕ) : ℤ) ≤ lim.word :=
    hw _ (by omega)
  have hFw := sr2lvkpaff_hFw L W η N es (numR := numR) π φ PB EA
  have hH : ∀ x : ℕ, x ≤ sr2lvkpfrhdWBI L W η N es PB nP numJ numR EA → (x : ℤ) ≤ lim.word :=
    fun x hx => (Int.ofNat_le.2 hx).trans hHw
  refine ⟨?_, ?_, ?_, hie, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hw _ hSp
  · (try dsimp only); omega
  · (try dsimp only); omega
  · exact ⟨hH _ hFw.1, hH _ hFw.2.1, hH _ hFw.2.2.1, hH _ hFw.2.2.2.1, hH _ hFw.2.2.2.2.1,
      hH _ hFw.2.2.2.2.2⟩
  · exact hEnd
  · (try dsimp only); omega
  · (try dsimp only)
    have : ((2 * sr2lvkpfrcaWb L W η N es numR numJ nP + 3) *
        2 ^ (2 * sr2lvkpfrcaWb L W η N es numR numJ nP + 2) + Sp : ℕ) ≤ lim.space := by omega
    have := Int.ofNat_le.2 this
    push_cast at this ⊢; linarith
  · (try dsimp only); omega
  · exact hw _ (by (try dsimp only); omega)
  · (try dsimp only); omega
  · rw [← hEA]; exact hHw
  · (try dsimp only); omega
  · rw [← hEA]; exact hw _ (by omega)
  · refine ⟨hw _ (by omega), hw _ (by omega), hw _ (by omega), hw _ (by omega), hw _ (by omega),
      hw _ (by omega), hw _ (by omega)⟩

end Def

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
# Projected wFrame fit, part I: the frame end (`ModSr2LayVisKindProjRamFrFitI`)

Prefix `sr2lvkpaff`. `sr2lvkpaff_end`: with `c0 = 16 + LP`, `d0 = 2` the frame fits in the output bound
(`hEnd` of `Sr2lvkpftAr`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lvkpaff_end (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) {numR numI numJ w nP : ℕ} (π : Fin numJ → Fin nP)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) (OUT c d : ℕ)
    (hP : nP ≤ numJ + 1) (hc : 16 + sr2lvkpfrbpLP L W ≤ c) (hd : 2 ≤ d) :
    sr2lkrfwEnd OUT numR numJ nP (sr2lvkpFrameOf L W η N es (numR := numR) π φ).Φ.length ≤
      OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) := by
  have hLP : (sr2lvkpFrameOf L W η N es (numR := numR) π φ).Φ.length ≤ sr2lvkpfrbpLP L W :=
    sr2lvkpfrh_len_le L W η N es (numR := numR) π φ
  obtain ⟨T, hT⟩ : ∃ T, T = sr2lkrwSum (sr2lkrwPs N numR numI numJ w) := ⟨_, rfl⟩
  have hsum : T = N + numR + numI + numJ + 2 ^ w + 1 := by rw [hT]; simp [sr2lkrwSum]
  have h2w : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hT2 : 2 ≤ T := by omega
  have hTT : T ^ 2 ≤ T ^ d := Nat.pow_le_pow_right (by omega) hd
  have hRT : numR ≤ T := by omega
  have hJT : numJ + 1 ≤ T := by omega
  have hm1 : numR * nP ≤ T * T := Nat.mul_le_mul hRT (by omega)
  have hm2 : numR * numJ ≤ T * T := Nat.mul_le_mul hRT (by omega)
  have h4 : 4 ≤ T * T := by nlinarith
  have hcT : c * T ^ 2 ≤ c * T ^ d := Nat.mul_le_mul_left c hTT
  have hLT : (16 + sr2lvkpfrbpLP L W) * (T * T) ≤ c * (T * T) := Nat.mul_le_mul_right _ hc
  have e2 : T ^ 2 = T * T := by ring
  have h5 : sr2lvkpfrbpLP L W ≤ sr2lvkpfrbpLP L W * (T * T) :=
    Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.add_mul] at hLT
  unfold sr2lkrfwEnd sr2lkrwBnd
  rw [← hT]
  rw [e2] at hcT
  omega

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
# Projected wFrame fit, part A: monotone closed forms of the times (`ModSr2LayVisKindProjRamFrFitA`)

Prefix `sr2lvkpaff`. For counts `numR ≤ A`, `numJ ≤ B`, `nP ≤ B + 1` every piece of the time
`sr2lvkpftT` is at most the same piece at `(A, B, B + 1)`:
`sr2lkrf2T`, `sr2lvkpfrccbT` (Proc C), `sr2lvkpfrhdTI` (header), `sr2lvkpfrcaT` (Proc A),
`sr2lvkpfrcdT` (Proc D).  The combined bound is in `ModSr2LayVisKindProjRamFrFitB`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lvkpaff_log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b :=
  sr2lvkdwb_log2_mono h

theorem sr2lvkpaff_f2T_mono {n1 n1' n2 n2' nc nc' tE tE' : ℕ} (h1 : n1 ≤ n1') (h2 : n2 ≤ n2')
    (hc : nc ≤ nc') (ht : tE ≤ tE') : sr2lkrf2T n1 n2 nc tE ≤ sr2lkrf2T n1' n2' nc' tE' := by
  unfold sr2lkrf2T sr2lakrfxT
  have : nc * (tE + 120) + 10 ≤ nc' * (tE' + 120) + 10 :=
    Nat.add_le_add_right (Nat.mul_le_mul hc (Nat.add_le_add_right ht _)) _
  have h3 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (Nat.add_le_add_right this 80)
  omega

theorem sr2lvkpaff_ld2 {x x' y y' : ℕ} (hx : x ≤ x') (hy : y ≤ y') :
    sr2lnkrexmLdT x y ≤ sr2lnkrexmLdT x' y' := by
  have hl := sr2lvkpaff_log2_mono hx
  have hl' := sr2lvkpaff_log2_mono hy
  have := Nat.mul_le_mul (Nat.add_le_add_right hl 2) (Nat.add_le_add_right (Nat.mul_le_mul_left 30 hl) 700)
  unfold sr2lnkrexmLdT srLog2Steps; omega

section Mono

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lvkpaff_X_mono {numR numR' nP nP' : ℕ} (hR : numR ≤ numR') (hP : nP ≤ nP') :
    sr2lvkpfrccbX L W η N es numR nP ≤ sr2lvkpfrccbX L W η N es numR' nP' := by
  unfold sr2lvkpfrccbX
  have := Nat.mul_le_mul_left (2 ^ (sr2lvkpGd L W N es).NF) (Nat.add_le_add_right hP 1)
  have := Nat.mul_le_mul_left (2 ^ (sr2lvkpPar L W η N es fun _ => 0).NO) (Nat.add_le_add_right hR 1)
  omega

theorem sr2lvkpaff_TA_mono {numR numR' nP nP' : ℕ} (hR : numR ≤ numR') (hP : nP ≤ nP') :
    sr2lvkpfrccbTA L W η N es numR nP ≤ sr2lvkpfrccbTA L W η N es numR' nP' := by
  unfold sr2lvkpfrccbTA
  exact sr2lvkpfrccb_ptT _ (sr2lvkpaff_X_mono L W η N es hR hP) le_rfl le_rfl

theorem sr2lvkpaff_TB_mono {numR numR' nP nP' : ℕ} (hR : numR ≤ numR') (hP : nP ≤ nP') :
    sr2lvkpfrccbTB L W η N es numR nP ≤ sr2lvkpfrccbTB L W η N es numR' nP' := by
  unfold sr2lvkpfrccbTB sr2lvkpfrpT
  have h1 := sr2lvkpfrccb_lowT (sr2lvkpaff_X_mono L W η N es hR hP)
  have h2 : sr2lvkpfrnDigT (sr2lvkpfrmtRs L W) (sr2lvkpfrccbX L W η N es numR nP)
      (sr2lvkpfrccbKB L W η N es) (sr2lvkpfrccbM L W) ≤
      sr2lvkpfrnDigT (sr2lvkpfrmtRs L W) (sr2lvkpfrccbX L W η N es numR' nP')
      (sr2lvkpfrccbKB L W η N es) (sr2lvkpfrccbM L W) := by
    have := sr2lvkpfrn_lowT_mono (sr2lvkpaff_X_mono L W η N es hR hP)
    unfold sr2lvkpfrnDigT; omega
  have h3 := sr2lvkpfrccb_encT (K := sr2lvkpfrccbKB L W η N es) le_rfl h2
  omega

end Mono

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
# Projected wFrame fit, part B: monotone pieces of the time (`ModSr2LayVisKindProjRamFrFitB`)

Prefix `sr2lvkpaff`. Proc C (`sr2lvkpaff_ccbT_mono`), header (`sr2lvkpaff_hdTI_le`), Proc A
(`sr2lvkpaff_caT_le`) and Proc D (`sr2lvkpaff_cdT_mono`) at counts `numR ≤ A`, `numJ ≤ B`,
`nP ≤ B + 1`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Mono2

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lvkpaff_ccbT_mono {numR numR' numJ numJ' nP nP' : ℕ} (hR : numR ≤ numR')
    (hJ : numJ ≤ numJ') (hP : nP ≤ nP') :
    sr2lvkpfrccbT L W η N es numR numJ nP ≤ sr2lvkpfrccbT L W η N es numR' numJ' nP' := by
  have tA := sr2lvkpaff_TA_mono L W η N es hR hP
  have tB := sr2lvkpaff_TB_mono L W η N es hR hP
  have tO : sr2lvkpfrccbTO L W η N es numR nP ≤ sr2lvkpfrccbTO L W η N es numR' nP' := by
    have h1 := sr2lvkpfrccb_shrT (sr2lvkpaff_X_mono L W η N es hR hP)
    have h2 := sr2lvkpfrccb_shrT hP
    unfold sr2lvkpfrccbTO sr2lvkpfrsOutT; omega
  have tR : sr2lvkpfrccbTR L W η N es numR nP ≤ sr2lvkpfrccbTR L W η N es numR' nP' := by
    have h1 := sr2lvkpfrccb_lowT (sr2lvkpaff_X_mono L W η N es hR hP)
    unfold sr2lvkpfrccbTR; omega
  have tM : sr2lvkpfrccbTM L W η N es numJ nP ≤ sr2lvkpfrccbTM L W η N es numJ' nP' := by
    have h1 := sr2lvkpaff_ld2 hJ hP
    have h2 := sr2lvkpaff_ld2 hJ hP
    have h3 := sr2lvkpfrccb_shrT hP
    have h4 := sr2lvkpfrccb_lowT hP
    unfold sr2lvkpfrccbTM sr2lvkpfrsMpT; omega
  unfold sr2lvkpfrccbT sr2lvkpfrccT
  have f1 := sr2lvkpaff_f2T_mono hR hP (le_refl (sr2lvkpT L W η N es * L.nb)) tA
  have f3 := sr2lvkpaff_f2T_mono hR hJ (le_refl (sr2lvkpT L W η N es * L.nb)) tB
  have f4 := sr2lvkpaff_f2T_mono hR hP (le_refl 1) tO
  have f5 := sr2lvkpaff_f2T_mono hR hP (le_refl 1) tR
  have f6 := sr2lvkpaff_f2T_mono hR hP (le_refl 1) (le_refl 200)
  have f7 := sr2lvkpaff_f2T_mono hR hJ (le_refl 1) tM
  omega

theorem sr2lvkpaff_hdTI_le (PAR : ℕ) {numR numJ nP A B : ℕ} (hR : numR ≤ A) (hJ : numJ ≤ B)
    (hP : nP ≤ B + 1) :
    sr2lvkpfrhdTI L W η N es PAR nP numJ numR ≤ sr2lvkpfrhdTI L W η N es 0 (B + 1) B A + 60 * B := by
  have h1 := sr2lvkpfrccb_shrT hP
  have h2 := sr2lvkpfrccb_shrT hR
  have h3 : srDivNatSteps numJ nP ≤ srDivNatSteps B (B + 1) + 30 * B := by
    have : numJ / nP ≤ B := (Nat.div_le_self _ _).trans hJ
    unfold srDivNatSteps; omega
  unfold sr2lvkpfrhdTI sr2lvkpfrhdInst Sr2lvkpfrhdIn.tm Sr2lvkpfrhdIn.hdTb
  simp only []
  omega

theorem sr2lvkpaff_caT_le {numR numJ nP A B : ℕ} (hR : numR ≤ A) (hJ : numJ ≤ B)
    (hP : nP ≤ B + 1) :
    sr2lvkpfrcaT L W η N es numR numJ nP ≤ sr2lvkpgiT L W η N es +
      srLog2Steps (A + B + (B + 1) + 1) + sr2lvkdwbFwT A B
        ((sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).NF + sr2lvkpgiNO L W η N es +
          Nat.log2 (A + B + (B + 1) + 1) + 1) + 200 := by
  have hl := sr2lvkpaff_log2_mono (show numR + numJ + nP + 1 ≤ A + B + (B + 1) + 1 by omega)
  have h1 : srLog2Steps (numR + numJ + nP + 1) ≤ srLog2Steps (A + B + (B + 1) + 1) := by
    unfold srLog2Steps; omega
  have h2 := sr2lvkdwb_fwT_le (numR := numR) (numJ := numJ) (nP := nP)
    (Wb := sr2lvkpfrcaWb L W η N es numR numJ nP) (A := A) (B := B)
    (Wb' := (sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).NF + sr2lvkpgiNO L W η N es +
          Nat.log2 (A + B + (B + 1) + 1) + 1) hR hJ hP (by unfold sr2lvkpfrcaWb; omega)
  unfold sr2lvkpfrcaT
  omega

theorem sr2lvkpaff_cdT_mono {numR numR' numJ numJ' nP nP' t nb l l' : ℕ} (hR : numR ≤ numR')
    (hJ : numJ ≤ numJ') (hP : nP ≤ nP') (hl : l ≤ l') :
    sr2lvkpfrcdT numR numJ nP t nb l ≤ sr2lvkpfrcdT numR' numJ' nP' t nb l' := by
  have e1 : numR * nP ≤ numR' * nP' := Nat.mul_le_mul hR hP
  have e2 : numR * numJ ≤ numR' * numJ' := Nat.mul_le_mul hR hJ
  have m1 : ∀ n n' : ℕ, n ≤ n' → sr2lkrftT n t nb ≤ sr2lkrftT n' t nb := fun n n' h => by
    have := Nat.mul_le_mul_right (sr2lkrfhT t nb + 29) h
    unfold sr2lkrftT; omega
  have h1 : sr2lkrftT (numR * nP) t nb ≤ sr2lkrftT (numR' * nP') t nb := m1 _ _ e1
  have h2 : sr2lkrftT (numR * numJ) t nb ≤ sr2lkrftT (numR' * numJ') t nb := m1 _ _ e2
  unfold sr2lvkpfrcdT sr2lkrfwT
  omega

end Mono2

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
# Projected wFrame fit, part C: the instance-free time (`ModSr2LayVisKindProjRamFrFitC`)

Prefix `sr2lvkpaff`. `sr2lvkpaffT S L W η N es`: closed form at `A = sr2lvkpefSA`, `B = sr2lvkpefSB`;
`sr2lvkpaff_T_le`: `sr2lvkpftT … + 50 ≤ sr2lvkpaffT`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section T

variable (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
  (es : List ℕ)

/-- **The instance-free time of the wFrame package.** -/
noncomputable def sr2lvkpaffT : ℕ :=
  (sr2lvkpgiT L W η N es + srLog2Steps (sr2lvkpefSA S η N es + sr2lvkpefSB S η N es +
      (sr2lvkpefSB S η N es + 1) + 1) +
    sr2lvkdwbFwT (sr2lvkpefSA S η N es) (sr2lvkpefSB S η N es)
      ((sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).NF + sr2lvkpgiNO L W η N es +
        Nat.log2 (sr2lvkpefSA S η N es + sr2lvkpefSB S η N es + (sr2lvkpefSB S η N es + 1) + 1) +
          1) + 200) +
  sr2lvkpfrbpT L W +
  sr2lakrfxT 8 (sr2lvkpfrhdTI L W η N es 0 (sr2lvkpefSB S η N es + 1) (sr2lvkpefSB S η N es)
    (sr2lvkpefSA S η N es) + 60 * sr2lvkpefSB S η N es) +
  sr2lvkpfrccbT L W η N es (sr2lvkpefSA S η N es) (sr2lvkpefSB S η N es)
    (sr2lvkpefSB S η N es + 1) + 3000 +
  sr2lvkpfrcdT (sr2lvkpefSA S η N es) (sr2lvkpefSB S η N es) (sr2lvkpefSB S η N es + 1)
    (sr2lvkpT L W η N es) L.nb (sr2lvkpfrbpLP L W) + 50

theorem sr2lvkpaff_T_le {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) (PB : ℕ)
    (hR : numR ≤ sr2lvkpefSA S η N es) (hJ : numJ ≤ sr2lvkpefSB S η N es) (hP : nP ≤ numJ + 1) :
    sr2lvkpftT L W η N es numR π φ PB + 50 ≤ sr2lvkpaffT S L W η N es := by
  have hP' : nP ≤ sr2lvkpefSB S η N es + 1 := by omega
  have h1 := sr2lvkpaff_caT_le L W η N es hR hJ hP'
  have h2 := sr2lvkpaff_hdTI_le L W η N es PB hR hJ hP'
  have h3 := sr2lvkpaff_ccbT_mono L W η N es hR hJ hP'
  have h4 : sr2lvkpfrcdT numR numJ nP (sr2lvkpT L W η N es) L.nb
      (sr2lvkpFrameOf L W η N es (numR := numR) π φ).Φ.length ≤
      sr2lvkpfrcdT (sr2lvkpefSA S η N es) (sr2lvkpefSB S η N es) (sr2lvkpefSB S η N es + 1)
        (sr2lvkpT L W η N es) L.nb (sr2lvkpfrbpLP L W) :=
    sr2lvkpaff_cdT_mono (t := sr2lvkpT L W η N es) (nb := L.nb) hR hJ hP'
      (sr2lvkpfrh_len_le L W η N es (numR := numR) π φ)
  have h5 : sr2lakrfxT 8 (sr2lvkpfrhdTI L W η N es PB nP numJ numR) ≤
      sr2lakrfxT 8 (sr2lvkpfrhdTI L W η N es 0 (sr2lvkpefSB S η N es + 1)
        (sr2lvkpefSB S η N es) (sr2lvkpefSA S η N es) + 60 * sr2lvkpefSB S η N es) := by
    unfold sr2lakrfxT; omega
  unfold sr2lvkpftT sr2lvkpaffT
  omega

end T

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
# Projected wFrame fit, part D: the atoms of Proc C (`ModSr2LayVisKindProjRamFrFitD`)

Prefix `sr2lvkpaff`. `sr2lvkpaff_KB_le`: `sr2lvkpfrccbKB` is `NO + NKr + nK + FF + FO + (t + 1)·C1 +
nb·dB` at most, with `C1` a constant of `(L, W)` (every copy count is at most `sr2lvkdB`,
`sr2lvkprw_kk_le`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Atoms

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lvkpaff_Q_le (f : ℕ → ℕ) :
    sr2lvkpfrccbQ L W η N es f ≤ sr2lvkdB L W * ∑ g ∈ range L.nb, f g := by
  unfold sr2lvkpfrccbQ
  rw [Finset.mul_sum]
  exact sum_le_sum fun g _ => Nat.mul_le_mul_right _ (sr2lvkprw_kk_le L W η N es g)

/-- The constant `C1`. -/
noncomputable def sr2lvkpaffC1 : ℕ :=
  sr2lvkdB L W * (∑ g ∈ range L.nb, ((sr2lvkpCellsOf L W η N es).LA g + (sr2lvkpCellsOf L W η N es).LB g) +
    ∑ g ∈ range L.nb, sr2lvkpFc L W g + ∑ g ∈ range L.nb, sr2lvkpYc L W g)

theorem sr2lvkpaff_KB_le :
    sr2lvkpfrccbKB L W η N es ≤ (sr2lvkpGd L W N es).NO + sr2lvkpNKr L W η N es +
      (sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).FF + (sr2lvkpGd L W N es).FO +
      (sr2lvkpT L W η N es + 1) * sr2lvkpaffC1 L W η N es + L.nb * sr2lvkdB L W := by
  have h1 := sr2lvkpaff_Q_le L W η N es (fun g => (sr2lvkpCellsOf L W η N es).LA g +
    (sr2lvkpCellsOf L W η N es).LB g)
  have h2 := sr2lvkpaff_Q_le L W η N es (sr2lvkpFc L W)
  have h3 := sr2lvkpaff_Q_le L W η N es (sr2lvkpYc L W)
  have h4 : ∑ g ∈ range L.nb, sr2lvkpKk L W η N es g ≤ L.nb * sr2lvkdB L W := by
    calc _ ≤ ∑ g ∈ range L.nb, sr2lvkdB L W := sum_le_sum fun g _ => sr2lvkprw_kk_le L W η N es g
      _ = _ := by simp
  have h5 := Nat.mul_le_mul_left (sr2lvkpT L W η N es + 1)
    (show sr2lvkpfrccbQ L W η N es (fun g => (sr2lvkpCellsOf L W η N es).LA g +
        (sr2lvkpCellsOf L W η N es).LB g) + sr2lvkpfrccbQ L W η N es (sr2lvkpFc L W) +
        sr2lvkpfrccbQ L W η N es (sr2lvkpYc L W) ≤ sr2lvkpaffC1 L W η N es by
      unfold sr2lvkpaffC1; rw [Nat.mul_add, Nat.mul_add]; omega)
  unfold sr2lvkpfrccbKB
  omega

end Atoms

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
# Affine wTups prep, part 1a: fill and stage meets of the table group (`ModSr2LayAffineKindRamTuAT1a`)

Prefix `sr2lakat1`. Survey (AT1, 2026-12-23), stage -> existing lemma -> missing:

| stage | before this file | this file |
|---|---|---|
| TOFF | `sr2lake3_toff_meets` (fill, proved, ToffM) | `sr2lakat1_toff_stage` |
| TR | rule `sr2lake3_trE` only | `sr2lakat1_tr_meets`, `_tr_stage` |
| SD | rule `sr2lake3_sdE` only | `sr2lakat1_sd_meets`, `_sd_stage` |
| SN | rule `sr2lake3_snE` only | `sr2lakat1_sn_meets`, `_sn_stage` |
| TC | rule `sr2lake3_tcE` only | `sr2lakat1_tc_meets`, `_tc_stage` |
| TZ | rule `sr2lake3_tzE` only | `sr2lakat1_tz_meets`, `_tz_stage` |
| CR | rule `sr2lake3_crE` only | `sr2lakat1_cr_meets`, `_cr_stage` |
| CJ | rule `sr2lake3_cjE` only | `sr2lakat1_cj_meets`, `_cj_stage` |
| (generic) | `sr2lake3FillX_meets`, `sr2lake3s_st_meets` | `sr2lakat1_stage` (fill at every header memory -> stage with post `sr2lakat1StR`) |

`_meets` = the fill (`sr2lake3FillBody q`, args `[A, n, H, PB]`) with
the value of the table; `_stage` = `sr2lake3sStBody p K` (header store + fill) with post
`sr2lakat1StR H A n PB hv tab μ` (result 0, table, header, rest below `PB` unchanged w.r.t. the
start memory `μ`). Inputs are read from `μ` with disjointness from the header (`H + K ≤` base, REL:
`H + K ≤ REL ∨ RelEnd ≤ H`). Part 1b (`ModSr2LayAffineKindRamTuAT1b`): the group procedure.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lakat1_ldT_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    sr2lnkrexmLdT a b ≤ sr2lnkrexmLdT a' b' := by
  have h1 := sr2lnkrexm_log2_mono ha
  have h2 := sr2lnkrexm_log2_mono hb
  unfold sr2lnkrexmLdT srLog2Steps
  gcongr

/-- Scratch of the TR expression procedure. -/
def sr2lakat1TrD : ℕ := 3 + sr2lnkrexDep sr2lake3TRE

/-- Time of the TR fill. -/
def sr2lakat1TrRT (lay : Sr2lakLay) : ℕ :=
  sr2lake3FillT (sr2lagNTb lay * (lay.FT + lay.OT))
    (sr2lake3TRT (sr2lagNTb lay * (lay.FT + lay.OT)) (lay.FT + lay.OT) + 160 + 40)

theorem sr2lakat1_tr_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3TRE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {μ : ℕ → ℤ} {H REL A PB : ℕ}
    (hH : ∀ s < 2, μ (H + s) = (([lay.FT + lay.OT, REL] : List ℕ).getD s 0 : ℤ)) (hHA : H + 2 ≤ A)
    (hrel : Sr2lake4RelAt μ REL φ) (hRA : sr2lake4RelEnd lay REL ≤ A)
    (hAP : A + sr2lagNTb lay * (lay.FT + lay.OT) ≤ PB) (hsp : PB + sr2lakat1TrD ≤ lim.space)
    (hW : ((16 * (sr2lagNTb lay * (lay.FT + lay.OT) + (lay.FT + lay.OT) + 2) : ℕ) : ℤ) ≤ lim.word)
    (hWr : ((sr2lake4W lay : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(A : ℤ), ((sr2lagNTb lay * (lay.FT + lay.OT) : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lakat1TrRT lay) fun r μ' => r = 0 ∧
        (∀ i < sr2lagNTb lay * (lay.FT + lay.OT),
          μ' (A + i) = (sr2lake3TRv φ (i / (lay.FT + lay.OT)) (i % (lay.FT + lay.OT)) : ℤ)) ∧
        ∀ x < PB, (x < A ∨ A + sr2lagNTb lay * (lay.FT + lay.OT) ≤ x) → μ' x = μ x := by
  have hm := sr2lake3FillX_meets (D := sr2lakat1TrD) (t := sr2lake3TRT (sr2lagNTb lay * (lay.FT + lay.OT)) (lay.FT + lay.OT) + 160) hp hq hdiv hpow
    hlog (μ := μ) (A := A) (n := sr2lagNTb lay * (lay.FT + lay.OT)) (H := H) (PB := PB)
    (fun i => sr2lake3TRv φ (i / (lay.FT + lay.OT)) (i % (lay.FT + lay.OT))) (by omega) le_rfl hsp hsw hd (fun i hi μc h1 h2 => ?_)
  · exact hm
  have hin : ∀ x < PB, sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc x = μc x :=
    fun x hx => sr2lake3_edIn_lt hx
  have hrelW := sr2lake3_rel_le φ
  have hlt : ∀ c k, c < sr2lagNTb lay → k < lay.FT + lay.OT →
      REL + c * (lay.FT + lay.OT) + k < REL + sr2lagNTb lay * (lay.FT + lay.OT) := fun c k hc hk =>
    sr2lake3_rel_addr_lt hc hk
  unfold sr2lake4RelEnd sr2lake4WT at hRA
  refine (sr2lake3_trE (H := H) (REL := REL) (i := i) (PB := PB) (S := lim.space) (D := sr2lakat1TrD)
    φ ⟨?_, ?_⟩ (by omega) (fun t ht => Or.inl (by omega)) hsw (fun c hc k hk => ?_) hi hW).mono ?_
  · rw [hin _ (by omega), h2 _ (by omega) (Or.inl (by omega))]; simpa using hH 0 (by omega)
  · rw [hin _ (by omega), h2 _ (by omega) (Or.inl (by omega))]; simpa using hH 1 (by omega)
  · have := hlt c k hc hk
    rw [hin _ (by omega), h2 _ (by omega) (Or.inl (by omega))]
    exact ⟨hrel.1 c hc k hk, by omega, Or.inl (by omega), le_trans (by exact_mod_cast sr2lake3_rel_le φ c k) hWr⟩
  · have : sr2lake3TRT i (lay.FT + lay.OT) ≤ sr2lake3TRT (sr2lagNTb lay * (lay.FT + lay.OT)) (lay.FT + lay.OT) := by
      unfold sr2lake3TRT
      have := sr2lakat1_ldT_mono (a := i) (a' := sr2lagNTb lay * (lay.FT + lay.OT)) (b := lay.FT + lay.OT) (b' := lay.FT + lay.OT) hi.le le_rfl
      omega
    omega



/-- Scratch of SD. -/
def sr2lakat1SdD : ℕ := 3 + sr2lnkrexDep sr2lake3SDE

/-- Time of the SD fill. -/
def sr2lakat1SdRT (lay : Sr2lakLay) : ℕ :=
  sr2lake3FillT (sr2lagNTb lay * (lay.FS + lay.OS))
    (sr2lake3SDT (sr2lagNTb lay * (lay.FS + lay.OS)) (lay.FS + lay.OS) (lay.FT + lay.OT) + 240 + 40)

theorem sr2lakat1_sd_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3SDE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {μ : ℕ → ℤ} {H REL A PB : ℕ}
    (hH : ∀ s < 3, μ (H + s) =
      (([lay.FT + lay.OT, REL, lay.FS + lay.OS] : List ℕ).getD s 0 : ℤ)) (hHA : H + 3 ≤ A)
    (hrel : Sr2lake4RelAt μ REL φ) (hRA : sr2lake4RelEnd lay REL ≤ A)
    (hAP : A + sr2lagNTb lay * (lay.FS + lay.OS) ≤ PB) (hsp : PB + sr2lakat1SdD ≤ lim.space)
    (hW : ((16 * (sr2lagNTb lay * (lay.FS + lay.OS) + (lay.FS + lay.OS) +
      4 * (lay.FT + lay.OT) + 4) : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hWr : ((sr2lake4W lay : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(A : ℤ), ((sr2lagNTb lay * (lay.FS + lay.OS) : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lakat1SdRT lay) fun r μ' => r = 0 ∧
        (∀ i < sr2lagNTb lay * (lay.FS + lay.OS),
          μ' (A + i) = (sr2lake3DSt φ (i / (lay.FS + lay.OS)) (i % (lay.FS + lay.OS))
            (lay.FT + lay.OT) : ℤ)) ∧
        ∀ x < PB, (x < A ∨ A + sr2lagNTb lay * (lay.FS + lay.OS) ≤ x) → μ' x = μ x := by
  have hm := sr2lake3FillX_meets (D := sr2lakat1SdD) (t := sr2lake3SDT (sr2lagNTb lay * (lay.FS + lay.OS)) (lay.FS + lay.OS) (lay.FT + lay.OT) + 240) hp hq hdiv hpow
    hlog (μ := μ) (A := A) (n := sr2lagNTb lay * (lay.FS + lay.OS)) (H := H) (PB := PB)
    (fun i => sr2lake3DSt φ (i / (lay.FS + lay.OS)) (i % (lay.FS + lay.OS)) (lay.FT + lay.OT))
    (by omega) le_rfl hsp hsw hd (fun i hi μc h1 h2 => ?_)
  · exact hm
  have hin : ∀ x < PB, sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc x = μc x :=
    fun x hx => sr2lake3_edIn_lt hx
  have hlt : ∀ c k, c < sr2lagNTb lay → k < lay.FT + lay.OT →
      REL + c * (lay.FT + lay.OT) + k < REL + sr2lagNTb lay * (lay.FT + lay.OT) := fun c k hc hk =>
    sr2lake3_rel_addr_lt hc hk
  unfold sr2lake4RelEnd sr2lake4WT at hRA
  refine (sr2lake3_sdE (H := H) (REL := REL) (WS := lay.FS + lay.OS) (i := i) (PB := PB) (S := lim.space) (D := sr2lakat1SdD)
    φ ⟨?_, ?_, ?_⟩ (by omega) (fun t ht => Or.inl (by omega)) hsw (fun c hc k hk => ?_) (by omega) hi hW).mono ?_
  · rw [hin _ (by omega), h2 _ (by omega) (Or.inl (by omega))]; simpa using hH 0 (by omega)
  · rw [hin _ (by omega), h2 _ (by omega) (Or.inl (by omega))]; simpa using hH 1 (by omega)
  · rw [hin _ (by omega), h2 _ (by omega) (Or.inl (by omega))]; simpa using hH 2 (by omega)
  · have := hlt c k hc hk
    rw [hin _ (by omega), h2 _ (by omega) (Or.inl (by omega))]
    exact ⟨hrel.1 c hc k hk, by omega, Or.inl (by omega), le_trans (by exact_mod_cast sr2lake3_rel_le φ c k) hWr⟩
  · have : sr2lake3SDT i (lay.FS + lay.OS) (lay.FT + lay.OT) ≤ sr2lake3SDT (sr2lagNTb lay * (lay.FS + lay.OS)) (lay.FS + lay.OS) (lay.FT + lay.OT) := by
      unfold sr2lake3SDT
      have := sr2lakat1_ldT_mono (a := i) (a' := sr2lagNTb lay * (lay.FS + lay.OS)) (b := lay.FS + lay.OS) (b' := lay.FS + lay.OS) hi.le le_rfl
      omega
    omega

/-- Scratch of SN. -/
def sr2lakat1SnD : ℕ := 3 + sr2lnkrexDep sr2lake3SNE

/-- Time of the SN fill. -/
def sr2lakat1SnRT (lay : Sr2lakLay) : ℕ :=
  sr2lake3FillT (sr2lagNTb lay * (lay.FS + lay.OS))
    (sr2lake3SNT (sr2lagNTb lay * (lay.FS + lay.OS)) (lay.FS + lay.OS) (lay.FT + lay.OT) + 160 + 40)

theorem sr2lakat1_sn_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3SNE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {μ : ℕ → ℤ} {H SD A PB : ℕ}
    (hH : ∀ s < 2, μ (H + s) = (([lay.FS + lay.OS, SD] : List ℕ).getD s 0 : ℤ)) (hHA : H + 2 ≤ A)
    (hsd : ∀ c < sr2lagNTb lay, ∀ s < lay.FS + lay.OS,
      μ (SD + c * (lay.FS + lay.OS) + s) = (sr2lake3DSt φ c s (lay.FT + lay.OT) : ℤ))
    (hSA : SD + sr2lagNTb lay * (lay.FS + lay.OS) ≤ A)
    (hAP : A + sr2lagNTb lay * (lay.FS + lay.OS) ≤ PB) (hsp : PB + sr2lakat1SnD ≤ lim.space)
    (hW : ((16 * (sr2lagNTb lay * (lay.FS + lay.OS) + (lay.FS + lay.OS) +
      4 * (lay.FT + lay.OT) + 4) : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(A : ℤ), ((sr2lagNTb lay * (lay.FS + lay.OS) : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lakat1SnRT lay) fun r μ' => r = 0 ∧
        (∀ i < sr2lagNTb lay * (lay.FS + lay.OS),
          μ' (A + i) = (sr2lake3SNv φ (i / (lay.FS + lay.OS)) (i % (lay.FS + lay.OS)) : ℤ)) ∧
        ∀ x < PB, (x < A ∨ A + sr2lagNTb lay * (lay.FS + lay.OS) ≤ x) → μ' x = μ x := by
  have hm := sr2lake3FillX_meets (D := sr2lakat1SnD) (t := sr2lake3SNT (sr2lagNTb lay * (lay.FS + lay.OS)) (lay.FS + lay.OS) (lay.FT + lay.OT) + 160) hp hq hdiv hpow
    hlog (μ := μ) (A := A) (n := sr2lagNTb lay * (lay.FS + lay.OS)) (H := H) (PB := PB)
    (fun i => sr2lake3SNv φ (i / (lay.FS + lay.OS)) (i % (lay.FS + lay.OS)))
    (by omega) le_rfl hsp hsw hd (fun i hi μc h1 h2 => ?_)
  · exact hm
  have hin : ∀ x < PB, sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc x = μc x :=
    fun x hx => sr2lake3_edIn_lt hx
  refine (sr2lake3_snE (H := H) (SD := SD) (WS := lay.FS + lay.OS) (i := i) (PB := PB) (S := lim.space) (D := sr2lakat1SnD)
    φ ⟨?_, ?_⟩ (by omega) (fun t ht => Or.inl (by omega)) hsw (fun c hc s hs => ?_) (by omega) hi hW).mono ?_
  · rw [hin _ (by omega), h2 _ (by omega) (Or.inl (by omega))]; simpa using hH 0 (by omega)
  · rw [hin _ (by omega), h2 _ (by omega) (Or.inl (by omega))]; simpa using hH 1 (by omega)
  · have := sr2lake3_rel_addr_lt (REL := SD) (n := sr2lagNTb lay) (WT := lay.FS + lay.OS) hc hs
    rw [hin _ (by omega), h2 _ (by omega) (Or.inl (by omega))]
    exact ⟨hsd c hc s hs, by omega, Or.inl (by omega)⟩
  · have : sr2lake3SNT i (lay.FS + lay.OS) (lay.FT + lay.OT) ≤ sr2lake3SNT (sr2lagNTb lay * (lay.FS + lay.OS)) (lay.FS + lay.OS) (lay.FT + lay.OT) := by
      unfold sr2lake3SNT
      have := sr2lakat1_ldT_mono (a := i) (a' := sr2lagNTb lay * (lay.FS + lay.OS)) (b := lay.FS + lay.OS) (b' := lay.FS + lay.OS) hi.le le_rfl
      omega
    omega



/-- The length of the per-tuple tables. -/
noncomputable def sr2lakat1NT {lay : Sr2lakLay} (φ : Sr2lakDig lay) : ℕ :=
  sr2lake4Toff φ (sr2lagNTb lay)

/-- Scratch of TC (none beyond `PB`). -/
def sr2lakat1TcRT (lay : Sr2lakLay) (n : ℕ) : ℕ :=
  sr2lake3FillT n (sr2lake3BsT (sr2lagNTb lay) + 160 + 40)

theorem sr2lakat1_tc_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3TcE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {μ : ℕ → ℤ} {H TOFF A PB : ℕ}
    (hH : ∀ s < 2, μ (H + s) = (([TOFF, sr2lagNTb lay] : List ℕ).getD s 0 : ℤ)) (hHA : H + 2 ≤ A)
    (htoff : ∀ c ≤ sr2lagNTb lay, μ (TOFF + c) = (sr2lake4Toff φ c : ℤ))
    (hTA : TOFF + sr2lagNTb lay + 1 ≤ A)
    (hAP : A + sr2lakat1NT φ ≤ PB) (hsp : PB + 3 + sr2lnkrexDep sr2lake3TcE ≤ lim.space)
    (hW : ((sr2lake3ToffB lay lim.space : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(A : ℤ), ((sr2lakat1NT φ : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lakat1TcRT lay (sr2lakat1NT φ)) fun r μ' => r = 0 ∧
        (∀ i < sr2lakat1NT φ, μ' (A + i) = (sr2lake3CodeOf φ i : ℤ)) ∧
        ∀ x < PB, (x < A ∨ A + sr2lakat1NT φ ≤ x) → μ' x = μ x := by
  have hm := sr2lake3FillX_meets (D := 3 + sr2lnkrexDep sr2lake3TcE) (t := sr2lake3BsT (sr2lagNTb lay) + 160) hp hq hdiv hpow
    hlog (μ := μ) (A := A) (n := sr2lakat1NT φ) (H := H) (PB := PB)
    (fun i => sr2lake3CodeOf φ i) (by omega) le_rfl (by omega) hsw hd (fun i hi μc h1 h2 => ?_)
  · exact hm
  have hin : ∀ x < PB, sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc x = μc x :=
    fun x hx => sr2lake3_edIn_lt hx
  exact sr2lake3_tcE (H := H) (TOFF := TOFF) (i := i) (PB := PB) (S := lim.space) φ
    (fun s hs => by
      rw [hin _ (by omega), h2 _ (by omega) (Or.inl (by omega))]
      exact ⟨hH s hs, by omega⟩)
    (fun c hc => by
      rw [hin _ (by omega), h2 _ (by omega) (Or.inl (by omega))]
      exact ⟨htoff c hc, by omega⟩)
    (by omega) hi hW

theorem sr2lakat1_tz_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3TzE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {μ : ℕ → ℤ} {H TOFF TC A PB : ℕ}
    (hH : ∀ s < 2, μ (H + s) = (([TOFF, TC] : List ℕ).getD s 0 : ℤ)) (hHA : H + 2 ≤ A)
    (htoff : ∀ c ≤ sr2lagNTb lay, μ (TOFF + c) = (sr2lake4Toff φ c : ℤ))
    (hTA : TOFF + sr2lagNTb lay + 1 ≤ A)
    (htc : ∀ i < sr2lakat1NT φ, μ (TC + i) = (sr2lake3CodeOf φ i : ℤ))
    (hCA : TC + sr2lakat1NT φ ≤ A)
    (hAP : A + sr2lakat1NT φ ≤ PB) (hsp : PB + 3 + sr2lnkrexDep sr2lake3TzE ≤ lim.space)
    (hW : ((sr2lake3ToffB lay lim.space : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(A : ℤ), ((sr2lakat1NT φ : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lake3FillT (sr2lakat1NT φ) (400 + 40)) fun r μ' => r = 0 ∧
        (∀ i < sr2lakat1NT φ,
          μ' (A + i) = ((i - sr2lake4Toff φ (sr2lake3CodeOf φ i) : ℕ) : ℤ)) ∧
        ∀ x < PB, (x < A ∨ A + sr2lakat1NT φ ≤ x) → μ' x = μ x := by
  have hm := sr2lake3FillX_meets (D := 3 + sr2lnkrexDep sr2lake3TzE) (t := 400) hp hq hdiv hpow
    hlog (μ := μ) (A := A) (n := sr2lakat1NT φ) (H := H) (PB := PB)
    (fun i => i - sr2lake4Toff φ (sr2lake3CodeOf φ i)) (by omega) le_rfl (by omega) hsw hd (fun i hi μc h1 h2 => ?_)
  · exact hm
  have hin : ∀ x < PB, sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc x = μc x :=
    fun x hx => sr2lake3_edIn_lt hx
  exact sr2lake3_tzE (H := H) (TOFF := TOFF) (TC := TC) (i := i) (PB := PB) (S := lim.space) φ
    (fun s hs => by
      rw [hin _ (by omega), h2 _ (by omega) (Or.inl (by omega))]
      exact ⟨hH s hs, by omega⟩)
    (fun c hc => by
      rw [hin _ (by omega), h2 _ (by omega) (Or.inl (by omega))]
      exact ⟨htoff c hc, by omega⟩)
    (by rw [hin _ (by omega), h2 _ (by omega) (Or.inl (by omega))]
        exact ⟨htc i hi, by omega⟩)
    (by omega) hi hW

theorem sr2lakat1_cr_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3CrE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {μ : ℕ → ℤ} {H TC REL numR A PB : ℕ}
    (hH : ∀ s < 6, μ (H + s) = ((sr2lake3CrH lay TC REL numR).getD s 0 : ℤ)) (hHA : H + 6 ≤ A)
    (hrel : Sr2lake4RelAt μ REL φ) (hRA : sr2lake4RelEnd lay REL ≤ A)
    (htc : ∀ i < sr2lakat1NT φ, μ (TC + i) = (sr2lake3CodeOf φ i : ℤ))
    (hCA : TC + sr2lakat1NT φ ≤ A)
    (hAP : A + sr2lakat1NT φ ≤ PB) (hsp : PB + 3 + sr2lnkrexDep sr2lake3CrE ≤ lim.space)
    (hW : ((sr2lake3CrB lay lim.space numR : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(A : ℤ), ((sr2lakat1NT φ : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lake3FillT (sr2lakat1NT φ) (sr2lake3CrT lay numR + 40)) fun r μ' => r = 0 ∧
        (∀ i < sr2lakat1NT φ, μ' (A + i) = ((2 ^ lay.UT * (numR / lay.tgtW + 1) *
          2 ^ (lay.FT + lay.OT - sr2lake4Sg φ (sr2lake3CodeOf φ i)) : ℕ) : ℤ)) ∧
        ∀ x < PB, (x < A ∨ A + sr2lakat1NT φ ≤ x) → μ' x = μ x := by
  have hm := sr2lake3FillX_meets (D := 3 + sr2lnkrexDep sr2lake3CrE) (t := sr2lake3CrT lay numR) hp hq hdiv hpow
    hlog (μ := μ) (A := A) (n := sr2lakat1NT φ) (H := H) (PB := PB)
    (fun i => 2 ^ lay.UT * (numR / lay.tgtW + 1) *
          2 ^ (lay.FT + lay.OT - sr2lake4Sg φ (sr2lake3CodeOf φ i))) (by omega) le_rfl (by omega) hsw hd (fun i hi μc h1 h2 => ?_)
  · exact hm
  have hin : ∀ x < PB, sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc x = μc x :=
    fun x hx => sr2lake3_edIn_lt hx
  unfold sr2lake4RelEnd sr2lake4WT at hRA
  exact sr2lake3_crE (H := H) (TC := TC) (REL := REL) (numR := numR) (i := i) (PB := PB) (S := lim.space) φ
    (fun s hs => by
      rw [hin _ (by omega), h2 _ (by omega) (Or.inl (by omega))]
      exact ⟨hH s hs, by omega⟩)
    (by omega)
    (fun c hc k hk => by
      have := sr2lake3_rel_addr_lt (REL := REL) (n := sr2lagNTb lay) hc hk
      rw [hin _ (by omega), h2 _ (by omega) (Or.inl (by omega))]
      exact ⟨hrel.1 c hc k hk, by omega⟩)
    (by omega)
    (by rw [hin _ (by omega), h2 _ (by omega) (Or.inl (by omega))]
        exact ⟨htc i hi, by omega⟩)
    hi hW

theorem sr2lakat1_cj_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3CjE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {μ : ℕ → ℤ} {H TC SD numJ nP A PB : ℕ}
    (hH : ∀ s < 7, μ (H + s) = ((sr2lake3CjH lay TC SD numJ nP).getD s 0 : ℤ)) (hHA : H + 7 ≤ A)
    (hsd : ∀ c < sr2lagNTb lay, ∀ s < lay.FS + lay.OS,
      μ (SD + c * (lay.FS + lay.OS) + s) = (sr2lake3DSt φ c s (lay.FT + lay.OT) : ℤ))
    (hSA : SD + sr2lagNTb lay * (lay.FS + lay.OS) ≤ A)
    (htc : ∀ i < sr2lakat1NT φ, μ (TC + i) = (sr2lake3CodeOf φ i : ℤ))
    (hCA : TC + sr2lakat1NT φ ≤ A) (hnP : 1 ≤ nP)
    (hAP : A + sr2lakat1NT φ ≤ PB) (hsp : PB + 3 + sr2lnkrexDep sr2lake3CjE ≤ lim.space)
    (hW : ((sr2lake3CjB lay lim.space numJ nP : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(A : ℤ), ((sr2lakat1NT φ : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lake3FillT (sr2lakat1NT φ) (sr2lake3CjT lay numJ nP + 40)) fun r μ' => r = 0 ∧
        (∀ i < sr2lakat1NT φ, μ' (A + i) = (((numJ / nP + 1) * (2 ^ lay.US * (nP / lay.srcW + 1)) *
          2 ^ sr2lake3SNv φ (sr2lake3CodeOf φ i) (lay.FS + lay.OS) : ℕ) : ℤ)) ∧
        ∀ x < PB, (x < A ∨ A + sr2lakat1NT φ ≤ x) → μ' x = μ x := by
  have hm := sr2lake3FillX_meets (D := 3 + sr2lnkrexDep sr2lake3CjE) (t := sr2lake3CjT lay numJ nP) hp hq hdiv hpow
    hlog (μ := μ) (A := A) (n := sr2lakat1NT φ) (H := H) (PB := PB)
    (fun i => (numJ / nP + 1) * (2 ^ lay.US * (nP / lay.srcW + 1)) *
          2 ^ sr2lake3SNv φ (sr2lake3CodeOf φ i) (lay.FS + lay.OS)) (by omega) le_rfl (by omega) hsw hd (fun i hi μc h1 h2 => ?_)
  · exact hm
  have hin : ∀ x < PB, sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc x = μc x :=
    fun x hx => sr2lake3_edIn_lt hx
  exact sr2lake3_cjE (H := H) (TC := TC) (SD := SD) (numJ := numJ) (nP := nP) (i := i) (PB := PB) (S := lim.space) φ
    (fun s hs => by
      rw [hin _ (by omega), h2 _ (by omega) (Or.inl (by omega))]
      exact ⟨hH s hs, by omega⟩)
    (by omega)
    (fun c hc s hs => by
      have := sr2lake3_rel_addr_lt (REL := SD) (n := sr2lagNTb lay) (WT := lay.FS + lay.OS) hc hs
      rw [hin _ (by omega), h2 _ (by omega) (Or.inl (by omega))]
      exact ⟨hsd c hc s hs, by omega⟩)
    (by omega)
    (by rw [hin _ (by omega), h2 _ (by omega) (Or.inl (by omega))]
        exact ⟨htc i hi, by omega⟩)
    hnP hi hW



/-- The post of a stage in terms of the memory `μ` before it: result `0`, the table `tab` at
`A`, the header `hv` at `H`, and everything else below `PB` kept. -/
def sr2lakat1StR (H A n PB : ℕ) (hv : List ℕ) (tab : ℕ → ℤ) (μ : ℕ → ℤ) :
    ℤ → (ℕ → ℤ) → Prop := fun r μ' => r = 0 ∧ (∀ i < n, μ' (A + i) = tab i) ∧
  (∀ s < hv.length, μ' (H + s) = (hv.getD s 0 : ℤ)) ∧
  ∀ x < PB, (x < H ∨ H + hv.length ≤ x) → (x < A ∨ A + n ≤ x) → μ' x = μ x

/-- A stage from its fill (the fill is stated at every memory holding the header). -/
theorem sr2lakat1_stage {lim : Limits} {P : Program} {ps p d : ℕ} {A n H PB T : ℕ}
    {hv : List ℕ} {tab : ℕ → ℤ} {μ : ℕ → ℤ}
    (hps : P[ps]? = some (sr2lake3sStBody p hv.length)) (hHA : H + hv.length ≤ A)
    (hAP : A + n ≤ PB) (hPS : PB ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd : d < lim.depth)
    (hfill : ∀ μ1 : ℕ → ℤ, (∀ s < hv.length, μ1 (H + s) = (hv.getD s 0 : ℤ)) →
      (∀ x, (x < H ∨ H + hv.length ≤ x) → μ1 x = μ x) →
      Meets lim P p (d + 1) [(A : ℤ), (n : ℤ), (H : ℤ), (PB : ℤ)] μ1 T
        fun r μ' => r = 0 ∧ (∀ i < n, μ' (A + i) = tab i) ∧
          ∀ x < PB, (x < A ∨ A + n ≤ x) → μ' x = μ1 x) :
    Meets lim P ps d (sr2lake3sStArgs A n H PB hv) μ (T + 10 * hv.length + 20)
      (sr2lakat1StR H A n PB hv tab μ) := by
  refine sr2lake3s_st_meets hps (fun μ1 h1 h2 => ?_) (by omega) hsw hd
  refine (hfill μ1 h1 h2).mono le_rfl fun r μ' ⟨hr, ht, hf⟩ => ⟨hr, ht, fun s hs => ?_, fun x hx hx1 hx2 => ?_⟩
  · rw [hf _ (by omega) (Or.inl (by omega))]; exact h1 s hs
  · rw [hf x hx hx2]; exact h2 x hx1



theorem sr2lakat1_relAt_transfer {lay : Sr2lakLay} {φ : Sr2lakDig lay} {μ μ1 : ℕ → ℤ}
    {REL H K : ℕ} (hrel : Sr2lake4RelAt μ REL φ) (h2 : ∀ x, (x < H ∨ H + K ≤ x) → μ1 x = μ x)
    (hHd : H + K ≤ REL ∨ sr2lake4RelEnd lay REL ≤ H) : Sr2lake4RelAt μ1 REL φ := by
  unfold sr2lake4RelEnd at hHd
  obtain ⟨h1, h3⟩ := hrel
  have hb : ∀ c k, c < sr2lagNTb lay → k < sr2lake4WT lay →
      REL + c * sr2lake4WT lay + k < REL + sr2lagNTb lay * sr2lake4WT lay :=
    fun c k hc hk => sr2lake3_rel_addr_lt hc hk
  refine ⟨fun c hc k hk => ?_, fun k hk => ?_⟩
  · have := hb c k hc hk
    rw [h2 _ (by omega)]; exact h1 c hc k hk
  · rw [h2 _ (by omega)]; exact h3 k hk

theorem sr2lakat1_tab_transfer {μ μ1 : ℕ → ℤ} {T n H K : ℕ} {f : ℕ → ℤ}
    (h : ∀ i < n, μ (T + i) = f i) (h2 : ∀ x, (x < H ∨ H + K ≤ x) → μ1 x = μ x)
    (hHd : H + K ≤ T) : ∀ i < n, μ1 (T + i) = f i := fun i hi => by
  rw [h2 _ (by omega)]; exact h i hi

theorem sr2lakat1_sd_transfer {lay : Sr2lakLay} {φ : Sr2lakDig lay} {μ μ1 : ℕ → ℤ} {SD H K : ℕ}
    (hsd : ∀ c < sr2lagNTb lay, ∀ s < lay.FS + lay.OS,
      μ (SD + c * (lay.FS + lay.OS) + s) = (sr2lake3DSt φ c s (lay.FT + lay.OT) : ℤ))
    (h2 : ∀ x, (x < H ∨ H + K ≤ x) → μ1 x = μ x) (hHd : H + K ≤ SD) :
    ∀ c < sr2lagNTb lay, ∀ s < lay.FS + lay.OS,
      μ1 (SD + c * (lay.FS + lay.OS) + s) = (sr2lake3DSt φ c s (lay.FT + lay.OT) : ℤ) :=
  fun c hc s hs => by rw [h2 _ (by omega)]; exact hsd c hc s hs

/-- The TOFF stage. -/
theorem sr2lakat1_toff_stage {lim : Limits} {P : Program} {ps p d q iDiv iPow iLog : ℕ}
    (hps : P[ps]? = some (sr2lake3sStBody p 7))
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3ToffE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {μ : ℕ → ℤ} {H REL A PB : ℕ} (hHA : H + 7 ≤ A)
    (hrel : Sr2lake4RelAt μ REL φ) (hRA : sr2lake4RelEnd lay REL ≤ A)
    (hHd : H + 7 ≤ REL ∨ sr2lake4RelEnd lay REL ≤ H)
    (hAP : A + sr2lagNTb lay + 1 ≤ PB) (hsp : PB + sr2lake3ToffD ≤ lim.space)
    (hW : ((sr2lake3ToffB lay lim.space : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P ps d (sr2lake3sStArgs A (sr2lagNTb lay + 1) H PB (sr2lake3ToffH lay REL A)) μ
      (sr2lake3ToffRT lay + 10 * 7 + 20)
      (sr2lakat1StR H A (sr2lagNTb lay + 1) PB (sr2lake3ToffH lay REL A)
        (fun c => (sr2lake4Toff φ c : ℤ)) μ) :=
  sr2lakat1_stage (by exact hps) (by simp [sr2lake3ToffH]; omega) hAP (by omega) hsw (by omega)
    fun μ1 h1 h2 => by
      refine (sr2lake3_toff_meets (d := d + 1) hp hq hdiv hpow hlog φ (μ := μ1) (H := H) (REL := REL) (A := A) (PB := PB)
        (fun s hs => h1 s hs) hHA (sr2lakat1_relAt_transfer hrel h2 (by simpa [sr2lake3ToffH] using hHd))
        hRA hAP hsp hW hsw (by omega)).mono le_rfl fun r μ' ⟨a, b, c⟩ => ⟨a, fun i hi => b i (by omega), c⟩

/-- The TR stage. -/
theorem sr2lakat1_tr_stage {lim : Limits} {P : Program} {ps p d q iDiv iPow iLog : ℕ}
    (hps : P[ps]? = some (sr2lake3sStBody p 2))
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3TRE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {μ : ℕ → ℤ} {H REL A PB : ℕ} (hHA : H + 2 ≤ A)
    (hrel : Sr2lake4RelAt μ REL φ) (hRA : sr2lake4RelEnd lay REL ≤ A)
    (hHd : H + 2 ≤ REL ∨ sr2lake4RelEnd lay REL ≤ H)
    (hAP : A + sr2lagNTb lay * (lay.FT + lay.OT) ≤ PB) (hsp : PB + sr2lakat1TrD ≤ lim.space)
    (hW : ((16 * (sr2lagNTb lay * (lay.FT + lay.OT) + (lay.FT + lay.OT) + 2) : ℕ) : ℤ) ≤ lim.word)
    (hWr : ((sr2lake4W lay : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P ps d (sr2lake3sStArgs A (sr2lagNTb lay * (lay.FT + lay.OT)) H PB [lay.FT + lay.OT, REL]) μ
      (sr2lakat1TrRT lay + 10 * 2 + 20)
      (sr2lakat1StR H A (sr2lagNTb lay * (lay.FT + lay.OT)) PB [lay.FT + lay.OT, REL]
        (fun i => (sr2lake3TRv φ (i / (lay.FT + lay.OT)) (i % (lay.FT + lay.OT)) : ℤ)) μ) :=
  sr2lakat1_stage (by exact hps) (by simpa using hHA) hAP (by omega) hsw (by omega)
    fun μ1 h1 h2 => by
      refine (sr2lakat1_tr_meets (d := d + 1) hp hq hdiv hpow hlog φ (μ := μ1) (H := H) (REL := REL) (A := A) (PB := PB)
        (fun s hs => h1 s hs) hHA (sr2lakat1_relAt_transfer hrel h2 (by simpa using hHd))
        hRA hAP hsp hW hWr hsw (by omega)).mono le_rfl fun r μ' h => h

/-- The SD stage. -/
theorem sr2lakat1_sd_stage {lim : Limits} {P : Program} {ps p d q iDiv iPow iLog : ℕ}
    (hps : P[ps]? = some (sr2lake3sStBody p 3))
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3SDE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {μ : ℕ → ℤ} {H REL A PB : ℕ} (hHA : H + 3 ≤ A)
    (hrel : Sr2lake4RelAt μ REL φ) (hRA : sr2lake4RelEnd lay REL ≤ A)
    (hHd : H + 3 ≤ REL ∨ sr2lake4RelEnd lay REL ≤ H)
    (hAP : A + sr2lagNTb lay * (lay.FS + lay.OS) ≤ PB) (hsp : PB + sr2lakat1SdD ≤ lim.space)
    (hW : ((16 * (sr2lagNTb lay * (lay.FS + lay.OS) + (lay.FS + lay.OS) +
      4 * (lay.FT + lay.OT) + 4) : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hWr : ((sr2lake4W lay : ℕ) : ℤ) ≤ lim.word)
    (hd : d + 2 < lim.depth) :
    Meets lim P ps d (sr2lake3sStArgs A (sr2lagNTb lay * (lay.FS + lay.OS)) H PB
      [lay.FT + lay.OT, REL, lay.FS + lay.OS]) μ (sr2lakat1SdRT lay + 10 * 3 + 20)
      (sr2lakat1StR H A (sr2lagNTb lay * (lay.FS + lay.OS)) PB
        [lay.FT + lay.OT, REL, lay.FS + lay.OS]
        (fun i => (sr2lake3DSt φ (i / (lay.FS + lay.OS)) (i % (lay.FS + lay.OS))
          (lay.FT + lay.OT) : ℤ)) μ) :=
  sr2lakat1_stage (by exact hps) (by simpa using hHA) hAP (by omega) hsw (by omega)
    fun μ1 h1 h2 => by
      refine (sr2lakat1_sd_meets (d := d + 1) hp hq hdiv hpow hlog φ (μ := μ1) (H := H) (REL := REL) (A := A) (PB := PB)
        (fun s hs => h1 s hs) hHA (sr2lakat1_relAt_transfer hrel h2 (by simpa using hHd))
        hRA hAP hsp hW hsw (by omega) hWr).mono le_rfl fun r μ' h => h

/-- The SN stage. -/
theorem sr2lakat1_sn_stage {lim : Limits} {P : Program} {ps p d q iDiv iPow iLog : ℕ}
    (hps : P[ps]? = some (sr2lake3sStBody p 2))
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3SNE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {μ : ℕ → ℤ} {H SD A PB : ℕ} (hHA : H + 2 ≤ A)
    (hsd : ∀ c < sr2lagNTb lay, ∀ s < lay.FS + lay.OS,
      μ (SD + c * (lay.FS + lay.OS) + s) = (sr2lake3DSt φ c s (lay.FT + lay.OT) : ℤ))
    (hSA : SD + sr2lagNTb lay * (lay.FS + lay.OS) ≤ A) (hHd : H + 2 ≤ SD)
    (hAP : A + sr2lagNTb lay * (lay.FS + lay.OS) ≤ PB) (hsp : PB + sr2lakat1SnD ≤ lim.space)
    (hW : ((16 * (sr2lagNTb lay * (lay.FS + lay.OS) + (lay.FS + lay.OS) +
      4 * (lay.FT + lay.OT) + 4) : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P ps d (sr2lake3sStArgs A (sr2lagNTb lay * (lay.FS + lay.OS)) H PB
      [lay.FS + lay.OS, SD]) μ (sr2lakat1SnRT lay + 10 * 2 + 20)
      (sr2lakat1StR H A (sr2lagNTb lay * (lay.FS + lay.OS)) PB [lay.FS + lay.OS, SD]
        (fun i => (sr2lake3SNv φ (i / (lay.FS + lay.OS)) (i % (lay.FS + lay.OS)) : ℤ)) μ) :=
  sr2lakat1_stage (by exact hps) (by simpa using hHA) hAP (by omega) hsw (by omega)
    fun μ1 h1 h2 => by
      refine (sr2lakat1_sn_meets (d := d + 1) hp hq hdiv hpow hlog φ (μ := μ1) (H := H) (SD := SD) (A := A) (PB := PB)
        (fun s hs => h1 s hs) hHA (sr2lakat1_sd_transfer hsd h2 (by omega))
        hSA hAP hsp hW hsw (by omega)).mono le_rfl fun r μ' h => h



theorem sr2lakat1_toff_transfer {lay : Sr2lakLay} {φ : Sr2lakDig lay} {μ μ1 : ℕ → ℤ}
    {TOFF H K : ℕ} (htoff : ∀ c ≤ sr2lagNTb lay, μ (TOFF + c) = (sr2lake4Toff φ c : ℤ))
    (h2 : ∀ x, (x < H ∨ H + K ≤ x) → μ1 x = μ x) (hHd : H + K ≤ TOFF) :
    ∀ c ≤ sr2lagNTb lay, μ1 (TOFF + c) = (sr2lake4Toff φ c : ℤ) :=
  fun c hc => by rw [h2 _ (by omega)]; exact htoff c hc

/-- The TC stage. -/
theorem sr2lakat1_tc_stage {lim : Limits} {P : Program} {ps p d q iDiv iPow iLog : ℕ}
    (hps : P[ps]? = some (sr2lake3sStBody p 2))
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3TcE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {μ : ℕ → ℤ} {H TOFF A PB : ℕ} (hHA : H + 2 ≤ A)
    (htoff : ∀ c ≤ sr2lagNTb lay, μ (TOFF + c) = (sr2lake4Toff φ c : ℤ))
    (hTA : TOFF + sr2lagNTb lay + 1 ≤ A) (hHd : H + 2 ≤ TOFF)
    (hAP : A + sr2lakat1NT φ ≤ PB) (hsp : PB + 3 + sr2lnkrexDep sr2lake3TcE ≤ lim.space)
    (hW : ((sr2lake3ToffB lay lim.space : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P ps d (sr2lake3sStArgs A (sr2lakat1NT φ) H PB [TOFF, sr2lagNTb lay]) μ
      (sr2lakat1TcRT lay (sr2lakat1NT φ) + 10 * 2 + 20)
      (sr2lakat1StR H A (sr2lakat1NT φ) PB [TOFF, sr2lagNTb lay]
        (fun i => (sr2lake3CodeOf φ i : ℤ)) μ) :=
  sr2lakat1_stage (by exact hps) (by simpa using hHA) hAP (by omega) hsw (by omega)
    fun μ1 h1 h2 => by
      refine (sr2lakat1_tc_meets (d := d + 1) hp hq hdiv hpow hlog φ (μ := μ1) (H := H) (TOFF := TOFF) (A := A) (PB := PB)
        (fun s hs => h1 s hs) hHA (sr2lakat1_toff_transfer htoff h2 hHd)
        hTA hAP hsp hW hsw (by omega)).mono le_rfl fun r μ' h => h

/-- The TZ stage. -/
theorem sr2lakat1_tz_stage {lim : Limits} {P : Program} {ps p d q iDiv iPow iLog : ℕ}
    (hps : P[ps]? = some (sr2lake3sStBody p 2))
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3TzE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {μ : ℕ → ℤ} {H TOFF TC A PB : ℕ} (hHA : H + 2 ≤ A)
    (htoff : ∀ c ≤ sr2lagNTb lay, μ (TOFF + c) = (sr2lake4Toff φ c : ℤ))
    (hTA : TOFF + sr2lagNTb lay + 1 ≤ A) (hHd : H + 2 ≤ TOFF) (hHc : H + 2 ≤ TC)
    (htc : ∀ i < sr2lakat1NT φ, μ (TC + i) = (sr2lake3CodeOf φ i : ℤ))
    (hCA : TC + sr2lakat1NT φ ≤ A)
    (hAP : A + sr2lakat1NT φ ≤ PB) (hsp : PB + 3 + sr2lnkrexDep sr2lake3TzE ≤ lim.space)
    (hW : ((sr2lake3ToffB lay lim.space : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P ps d (sr2lake3sStArgs A (sr2lakat1NT φ) H PB [TOFF, TC]) μ
      (sr2lake3FillT (sr2lakat1NT φ) (400 + 40) + 10 * 2 + 20)
      (sr2lakat1StR H A (sr2lakat1NT φ) PB [TOFF, TC]
        (fun i => ((i - sr2lake4Toff φ (sr2lake3CodeOf φ i) : ℕ) : ℤ)) μ) :=
  sr2lakat1_stage (by exact hps) (by simpa using hHA) hAP (by omega) hsw (by omega)
    fun μ1 h1 h2 => by
      refine (sr2lakat1_tz_meets (d := d + 1) hp hq hdiv hpow hlog φ (μ := μ1) (H := H) (TOFF := TOFF) (TC := TC) (A := A) (PB := PB)
        (fun s hs => h1 s hs) hHA (sr2lakat1_toff_transfer htoff h2 hHd)
        hTA (sr2lakat1_tab_transfer htc h2 hHc) hCA hAP hsp hW hsw (by omega)).mono le_rfl fun r μ' h => h

/-- The CR stage. -/
theorem sr2lakat1_cr_stage {lim : Limits} {P : Program} {ps p d q iDiv iPow iLog : ℕ}
    (hps : P[ps]? = some (sr2lake3sStBody p 6))
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3CrE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {μ : ℕ → ℤ} {H TC REL numR A PB : ℕ} (hHA : H + 6 ≤ A)
    (hrel : Sr2lake4RelAt μ REL φ) (hRA : sr2lake4RelEnd lay REL ≤ A)
    (hHd : H + 6 ≤ REL ∨ sr2lake4RelEnd lay REL ≤ H) (hHc : H + 6 ≤ TC)
    (htc : ∀ i < sr2lakat1NT φ, μ (TC + i) = (sr2lake3CodeOf φ i : ℤ))
    (hCA : TC + sr2lakat1NT φ ≤ A)
    (hAP : A + sr2lakat1NT φ ≤ PB) (hsp : PB + 3 + sr2lnkrexDep sr2lake3CrE ≤ lim.space)
    (hW : ((sr2lake3CrB lay lim.space numR : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P ps d (sr2lake3sStArgs A (sr2lakat1NT φ) H PB (sr2lake3CrH lay TC REL numR)) μ
      (sr2lake3FillT (sr2lakat1NT φ) (sr2lake3CrT lay numR + 40) + 10 * 6 + 20)
      (sr2lakat1StR H A (sr2lakat1NT φ) PB (sr2lake3CrH lay TC REL numR)
        (fun i => ((2 ^ lay.UT * (numR / lay.tgtW + 1) *
          2 ^ (lay.FT + lay.OT - sr2lake4Sg φ (sr2lake3CodeOf φ i)) : ℕ) : ℤ)) μ) :=
  sr2lakat1_stage (by exact hps) (by simpa [sr2lake3CrH] using hHA) hAP (by omega) hsw (by omega)
    fun μ1 h1 h2 => by
      refine (sr2lakat1_cr_meets (d := d + 1) hp hq hdiv hpow hlog φ (μ := μ1) (H := H) (TC := TC) (REL := REL) (numR := numR) (A := A) (PB := PB)
        (fun s hs => h1 s hs) hHA (sr2lakat1_relAt_transfer hrel h2 (by simpa [sr2lake3CrH] using hHd))
        hRA (sr2lakat1_tab_transfer htc h2 hHc) hCA hAP hsp hW hsw (by omega)).mono le_rfl fun r μ' h => h

/-- The CJ stage. -/
theorem sr2lakat1_cj_stage {lim : Limits} {P : Program} {ps p d q iDiv iPow iLog : ℕ}
    (hps : P[ps]? = some (sr2lake3sStBody p 7))
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3CjE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {μ : ℕ → ℤ} {H TC SD numJ nP A PB : ℕ} (hHA : H + 7 ≤ A)
    (hsd : ∀ c < sr2lagNTb lay, ∀ s < lay.FS + lay.OS,
      μ (SD + c * (lay.FS + lay.OS) + s) = (sr2lake3DSt φ c s (lay.FT + lay.OT) : ℤ))
    (hSA : SD + sr2lagNTb lay * (lay.FS + lay.OS) ≤ A) (hHs : H + 7 ≤ SD) (hHc : H + 7 ≤ TC)
    (htc : ∀ i < sr2lakat1NT φ, μ (TC + i) = (sr2lake3CodeOf φ i : ℤ))
    (hCA : TC + sr2lakat1NT φ ≤ A) (hnP : 1 ≤ nP)
    (hAP : A + sr2lakat1NT φ ≤ PB) (hsp : PB + 3 + sr2lnkrexDep sr2lake3CjE ≤ lim.space)
    (hW : ((sr2lake3CjB lay lim.space numJ nP : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P ps d (sr2lake3sStArgs A (sr2lakat1NT φ) H PB (sr2lake3CjH lay TC SD numJ nP)) μ
      (sr2lake3FillT (sr2lakat1NT φ) (sr2lake3CjT lay numJ nP + 40) + 10 * 7 + 20)
      (sr2lakat1StR H A (sr2lakat1NT φ) PB (sr2lake3CjH lay TC SD numJ nP)
        (fun i => (((numJ / nP + 1) * (2 ^ lay.US * (nP / lay.srcW + 1)) *
          2 ^ sr2lake3SNv φ (sr2lake3CodeOf φ i) (lay.FS + lay.OS) : ℕ) : ℤ)) μ) :=
  sr2lakat1_stage (by exact hps) (by simpa [sr2lake3CjH] using hHA) hAP (by omega) hsw (by omega)
    fun μ1 h1 h2 => by
      refine (sr2lakat1_cj_meets (d := d + 1) hp hq hdiv hpow hlog φ (μ := μ1) (H := H) (TC := TC) (SD := SD) (numJ := numJ) (nP := nP) (A := A) (PB := PB)
        (fun s hs => h1 s hs) hHA (sr2lakat1_sd_transfer hsd h2 hHs) hSA
        (sr2lakat1_tab_transfer htc h2 hHc) hCA hnP hAP hsp hW hsw (by omega)).mono le_rfl fun r μ' h => h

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
# Affine wTups prep, part 1b: the table group procedure (`ModSr2LayAffineKindRamTuAT1b`)

Prefix `sr2lakat1`.

**`sr2lakat1_grp_meets`**: the procedure `sr2lakat1GrpBody x` (at index `pg`; `x : Sr2lakat1Ix` holds
the 8 stage / fill / expression procedure indices and div/pow/log; `Sr2lakat1Code P x` says they are
in the program). Args (`Sr2lakat1GP.args`, locals 0..17), in order:
`[H, PB, A0, REL, WT, WS, NTb, 17^dZ, 17^dX, labT, labS, UT, US, numR, numJ, nP, tgtW, srcW]`
(`sr2lakat1GP φ H PB A0 REL numR numJ nP` fixes WT = FT+OT, WS = FS+OS, ... from the layout).
It writes consecutively from `A0`: TOFF (`NTb+1`), TR (`NTb·WT`), SD, SN (`NTb·WS` each), then TC, TZ,
CR, CJ (`nT = Toff NTb` each), and returns the end `a7 + nT` (`Sr2lakat1GP.End`). Post
`sr2lakat1GrpR`: result = end, the 8 tables (`Sr2lakat1Tab`, values `sr2lakat1ToffF/TrF/SdF/SnF/TcF/
TzF/CrF/CjF`), and all cells `x < PB` outside `[H, H+7)` and `[A0, end)` unchanged.
Hypotheses: `H+7 ≤ A0`, `Sr2lake4RelAt μ REL φ`, `RelEnd ≤ A0`, `H+7 ≤ REL ∨ RelEnd ≤ H`,
`End ≤ PB`, `PB + sr2lakat1GrpD ≤ space`, `space ≤ word`, word bounds `sr2lake3ToffB lay space`,
`16(NTb·WT+WT+2)`, `16(NTb·WS+WS+4WT+4)`, `sr2lake4W`, `sr2lake3CrB`, `sr2lake3CjB`, `1 ≤ nP`,
`d + 3 < depth`. Time `sr2lakat1GrpT φ numR numJ nP`. Locals used: 0..28 and 40 (scratch dst).
Values: `sr2lake3_labCR` / `sr2lake3_labCJ` convert CrF/CjF to `lab.cR/cJ` (`τ < nT`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-- Raw parameters of the group procedure (locals `0 … 17` of its args). -/
structure Sr2lakat1GP where
  H : ℕ
  PB : ℕ
  A0 : ℕ
  REL : ℕ
  WT : ℕ
  WS : ℕ
  NTb : ℕ
  Z : ℕ
  X : ℕ
  lT : ℕ
  lS : ℕ
  UT : ℕ
  US : ℕ
  numR : ℕ
  numJ : ℕ
  nP : ℕ
  tgtW : ℕ
  srcW : ℕ
  nT : ℕ

namespace Sr2lakat1GP

/-- The table addresses. -/
def A1 (g : Sr2lakat1GP) : ℕ := g.A0 + (g.NTb + 1)
def A2 (g : Sr2lakat1GP) : ℕ := g.A1 + g.NTb * g.WT
def A3 (g : Sr2lakat1GP) : ℕ := g.A2 + g.NTb * g.WS
def A4 (g : Sr2lakat1GP) : ℕ := g.A3 + g.NTb * g.WS
def A5 (g : Sr2lakat1GP) : ℕ := g.A4 + g.nT
def A6 (g : Sr2lakat1GP) : ℕ := g.A5 + g.nT
def A7 (g : Sr2lakat1GP) : ℕ := g.A6 + g.nT
def End (g : Sr2lakat1GP) : ℕ := g.A7 + g.nT

/-- The locals: args `0 … 17` and the derived `18 … 28`. -/
def G (g : Sr2lakat1GP) : ℕ → ℤ
  | 0 => (g.H : ℤ)
  | 1 => (g.PB : ℤ)
  | 2 => (g.A0 : ℤ)
  | 3 => (g.REL : ℤ)
  | 4 => (g.WT : ℤ)
  | 5 => (g.WS : ℤ)
  | 6 => (g.NTb : ℤ)
  | 7 => (g.Z : ℤ)
  | 8 => (g.X : ℤ)
  | 9 => (g.lT : ℤ)
  | 10 => (g.lS : ℤ)
  | 11 => (g.UT : ℤ)
  | 12 => (g.US : ℤ)
  | 13 => (g.numR : ℤ)
  | 14 => (g.numJ : ℤ)
  | 15 => (g.nP : ℤ)
  | 16 => (g.tgtW : ℤ)
  | 17 => (g.srcW : ℤ)
  | 18 => ((g.NTb + 1 : ℕ) : ℤ)
  | 19 => (g.A1 : ℤ)
  | 20 => ((g.NTb * g.WT : ℕ) : ℤ)
  | 21 => (g.A2 : ℤ)
  | 22 => ((g.NTb * g.WS : ℕ) : ℤ)
  | 23 => (g.A3 : ℤ)
  | 24 => (g.A4 : ℤ)
  | 25 => (g.nT : ℤ)
  | 26 => (g.A5 : ℤ)
  | 27 => (g.A6 : ℤ)
  | 28 => (g.A7 : ℤ)
  | _ => 0

/-- The args of the group procedure. -/
def args (g : Sr2lakat1GP) : List ℤ := (List.range 18).map g.G

end Sr2lakat1GP

/-- The procedure indices of the group (stages, fills, expression procedures, helpers). -/
structure Sr2lakat1Ix where
  stToff : ℕ
  fpToff : ℕ
  qToff : ℕ
  stTr : ℕ
  fpTr : ℕ
  qTr : ℕ
  stSd : ℕ
  fpSd : ℕ
  qSd : ℕ
  stSn : ℕ
  fpSn : ℕ
  qSn : ℕ
  stTc : ℕ
  fpTc : ℕ
  qTc : ℕ
  stTz : ℕ
  fpTz : ℕ
  qTz : ℕ
  stCr : ℕ
  fpCr : ℕ
  qCr : ℕ
  stCj : ℕ
  fpCj : ℕ
  qCj : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ

/-- The group's code is in the program. -/
structure Sr2lakat1Code (P : Program) (x : Sr2lakat1Ix) : Prop where
  sToff : P[x.stToff]? = some (sr2lake3sStBody x.fpToff 7)
  pToff : P[x.fpToff]? = some (sr2lake3FillBody x.qToff)
  qToff : P[x.qToff]? = some (sr2lake3XBody x.iDiv x.iPow x.iLog sr2lake3ToffE)
  sTr : P[x.stTr]? = some (sr2lake3sStBody x.fpTr 2)
  pTr : P[x.fpTr]? = some (sr2lake3FillBody x.qTr)
  qTr : P[x.qTr]? = some (sr2lake3XBody x.iDiv x.iPow x.iLog sr2lake3TRE)
  sSd : P[x.stSd]? = some (sr2lake3sStBody x.fpSd 3)
  pSd : P[x.fpSd]? = some (sr2lake3FillBody x.qSd)
  qSd : P[x.qSd]? = some (sr2lake3XBody x.iDiv x.iPow x.iLog sr2lake3SDE)
  sSn : P[x.stSn]? = some (sr2lake3sStBody x.fpSn 2)
  pSn : P[x.fpSn]? = some (sr2lake3FillBody x.qSn)
  qSn : P[x.qSn]? = some (sr2lake3XBody x.iDiv x.iPow x.iLog sr2lake3SNE)
  sTc : P[x.stTc]? = some (sr2lake3sStBody x.fpTc 2)
  pTc : P[x.fpTc]? = some (sr2lake3FillBody x.qTc)
  qTc : P[x.qTc]? = some (sr2lake3XBody x.iDiv x.iPow x.iLog sr2lake3TcE)
  sTz : P[x.stTz]? = some (sr2lake3sStBody x.fpTz 2)
  pTz : P[x.fpTz]? = some (sr2lake3FillBody x.qTz)
  qTz : P[x.qTz]? = some (sr2lake3XBody x.iDiv x.iPow x.iLog sr2lake3TzE)
  sCr : P[x.stCr]? = some (sr2lake3sStBody x.fpCr 6)
  pCr : P[x.fpCr]? = some (sr2lake3FillBody x.qCr)
  qCr : P[x.qCr]? = some (sr2lake3XBody x.iDiv x.iPow x.iLog sr2lake3CrE)
  sCj : P[x.stCj]? = some (sr2lake3sStBody x.fpCj 7)
  pCj : P[x.fpCj]? = some (sr2lake3FillBody x.qCj)
  qCj : P[x.qCj]? = some (sr2lake3XBody x.iDiv x.iPow x.iLog sr2lake3CjE)
  div : P[x.iDiv]? = some srDivNatBody
  pow : P[x.iPow]? = some paPow2Body
  log : P[x.iLog]? = some srLog2Body

/-- The group body. -/
def sr2lakat1GrpBody (x : Sr2lakat1Ix) : Stmt :=
  .set 18 (v 6 +' k 1) ;; .set 19 (v 2 +' v 18) ;; .set 20 (v 6 *' v 4) ;;
  .set 21 (v 19 +' v 20) ;; .set 22 (v 6 *' v 5) ;; .set 23 (v 21 +' v 22) ;;
  .set 24 (v 23 +' v 22) ;;
  .call x.stToff [v 2, v 18, v 0, v 1, v 4, v 3, v 2, v 7, v 8, v 9, v 10] 40 ;;
  .call x.stTr [v 19, v 20, v 0, v 1, v 4, v 3] 40 ;;
  .call x.stSd [v 21, v 22, v 0, v 1, v 4, v 3, v 5] 40 ;;
  .call x.stSn [v 23, v 22, v 0, v 1, v 5, v 21] 40 ;;
  .set 25 (.load (v 2 +' v 6)) ;;
  .call x.stTc [v 24, v 25, v 0, v 1, v 2, v 6] 40 ;;
  .set 26 (v 24 +' v 25) ;;
  .call x.stTz [v 26, v 25, v 0, v 1, v 2, v 24] 40 ;;
  .set 27 (v 26 +' v 25) ;;
  .call x.stCr [v 27, v 25, v 0, v 1, v 24, v 3, v 4, v 11, v 13, v 16] 40 ;;
  .set 28 (v 27 +' v 25) ;;
  .call x.stCj [v 28, v 25, v 0, v 1, v 24, v 21, v 5, v 14, v 15, v 12, v 17] 40 ;;
  .set 0 (v 28 +' v 25)


/-- The parameters at a layout. -/
noncomputable def sr2lakat1GP {lay : Sr2lakLay} (φ : Sr2lakDig lay) (H PB A0 REL numR numJ nP : ℕ) :
    Sr2lakat1GP where
  H := H
  PB := PB
  A0 := A0
  REL := REL
  WT := lay.FT + lay.OT
  WS := lay.FS + lay.OS
  NTb := sr2lagNTb lay
  Z := 17 ^ lay.dZ
  X := 17 ^ lay.dX
  lT := lay.labT
  lS := lay.labS
  UT := lay.UT
  US := lay.US
  numR := numR
  numJ := numJ
  nP := nP
  tgtW := lay.tgtW
  srcW := lay.srcW
  nT := sr2lakat1NT φ

/-- A table `f` of length `n` at `T`. -/
def Sr2lakat1Tab (μ : ℕ → ℤ) (T n : ℕ) (f : ℕ → ℤ) : Prop := ∀ i < n, μ (T + i) = f i

theorem sr2lakat1_tab_pres {μ μ' : ℕ → ℤ} {T n H K A m PB : ℕ} {f : ℕ → ℤ}
    (h : Sr2lakat1Tab μ T n f)
    (hf : ∀ x < PB, (x < H ∨ H + K ≤ x) → (x < A ∨ A + m ≤ x) → μ' x = μ x)
    (hHT : H + K ≤ T) (hTA : T + n ≤ A) (hTP : T + n ≤ PB) : Sr2lakat1Tab μ' T n f :=
  fun i hi => by rw [hf _ (by omega) (Or.inr (by omega)) (Or.inl (by omega))]; exact h i hi

theorem sr2lakat1_frame_step {μ0 μ1 μ2 : ℕ → ℤ} {H K A0 Alo n Ahi PB : ℕ} (hK : K ≤ 7)
    (hA : A0 ≤ Alo) (hhi : Alo + n = Ahi)
    (hf1 : ∀ x < PB, (x < H ∨ H + 7 ≤ x) → (x < A0 ∨ Alo ≤ x) → μ1 x = μ0 x)
    (hf2 : ∀ x < PB, (x < H ∨ H + K ≤ x) → (x < Alo ∨ Alo + n ≤ x) → μ2 x = μ1 x) :
    ∀ x < PB, (x < H ∨ H + 7 ≤ x) → (x < A0 ∨ Ahi ≤ x) → μ2 x = μ0 x := fun x hx h1 h2 => by
  rw [hf2 x hx (by omega) (by omega), hf1 x hx h1 (by omega)]

theorem sr2lakat1_gset {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} {G : ℕ → ℤ} {k : ℕ}
    {e : Expr} {s : Stmt} {T : ℕ} {Q : State → Prop}
    (hinv : ∀ i < k, loc i = G i) (he : e.Gives lim ⟨loc, μ⟩ (G k)) (hT : e.cost + 1 ≤ T)
    (h : ∀ loc' : ℕ → ℤ, (∀ i < k + 1, loc' i = G i) →
      Ends lim P d s ⟨loc', μ⟩ (T - (e.cost + 1)) Q) :
    Ends lim P d (.set k e ;; s) ⟨loc, μ⟩ T Q :=
  adn_setThen he hT (h _ fun i hi => by
    by_cases hik : i = k
    · subst hik; simp
    · rw [Function.update_of_ne hik]; exact hinv i (by omega))

theorem sr2lakat1_frame_eq (g : Sr2lakat1GP) : ∀ i < 18, frame g.args i = g.G i := by
  intro i hi
  simp only [Sr2lakat1GP.args]
  interval_cases i <;> rfl


section Tabs

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

noncomputable def sr2lakat1ToffF : ℕ → ℤ := fun c => (sr2lake4Toff φ c : ℤ)
noncomputable def sr2lakat1TrF : ℕ → ℤ := fun i =>
  (sr2lake3TRv φ (i / (lay.FT + lay.OT)) (i % (lay.FT + lay.OT)) : ℤ)
noncomputable def sr2lakat1SdF : ℕ → ℤ := fun i =>
  (sr2lake3DSt φ (i / (lay.FS + lay.OS)) (i % (lay.FS + lay.OS)) (lay.FT + lay.OT) : ℤ)
noncomputable def sr2lakat1SnF : ℕ → ℤ := fun i =>
  (sr2lake3SNv φ (i / (lay.FS + lay.OS)) (i % (lay.FS + lay.OS)) : ℤ)
noncomputable def sr2lakat1TcF : ℕ → ℤ := fun i => (sr2lake3CodeOf φ i : ℤ)
noncomputable def sr2lakat1TzF : ℕ → ℤ := fun i => ((i - sr2lake4Toff φ (sr2lake3CodeOf φ i) : ℕ) : ℤ)
noncomputable def sr2lakat1CrF (numR : ℕ) : ℕ → ℤ := fun i => ((2 ^ lay.UT * (numR / lay.tgtW + 1) *
  2 ^ (lay.FT + lay.OT - sr2lake4Sg φ (sr2lake3CodeOf φ i)) : ℕ) : ℤ)
noncomputable def sr2lakat1CjF (numJ nP : ℕ) : ℕ → ℤ := fun i =>
  (((numJ / nP + 1) * (2 ^ lay.US * (nP / lay.srcW + 1)) *
    2 ^ sr2lake3SNv φ (sr2lake3CodeOf φ i) (lay.FS + lay.OS) : ℕ) : ℤ)

/-- The post of the group. -/
noncomputable def sr2lakat1GrpR (g : Sr2lakat1GP) (numR numJ nP : ℕ) (μ : ℕ → ℤ) : ℤ → (ℕ → ℤ) → Prop :=
  fun r μ' => r = (g.End : ℤ) ∧ Sr2lakat1Tab μ' g.A0 (sr2lagNTb lay + 1) (sr2lakat1ToffF φ) ∧
    Sr2lakat1Tab μ' g.A1 (sr2lagNTb lay * (lay.FT + lay.OT)) (sr2lakat1TrF φ) ∧
    Sr2lakat1Tab μ' g.A2 (sr2lagNTb lay * (lay.FS + lay.OS)) (sr2lakat1SdF φ) ∧
    Sr2lakat1Tab μ' g.A3 (sr2lagNTb lay * (lay.FS + lay.OS)) (sr2lakat1SnF φ) ∧
    Sr2lakat1Tab μ' g.A4 (sr2lakat1NT φ) (sr2lakat1TcF φ) ∧
    Sr2lakat1Tab μ' g.A5 (sr2lakat1NT φ) (sr2lakat1TzF φ) ∧
    Sr2lakat1Tab μ' g.A6 (sr2lakat1NT φ) (sr2lakat1CrF φ numR) ∧
    Sr2lakat1Tab μ' g.A7 (sr2lakat1NT φ) (sr2lakat1CjF φ numJ nP) ∧
    ∀ x < g.PB, (x < g.H ∨ g.H + 7 ≤ x) → (x < g.A0 ∨ g.End ≤ x) → μ' x = μ x

/-- The scratch the group needs above `PB`. -/
def sr2lakat1GrpD : ℕ :=
  sr2lake3ToffD + sr2lakat1TrD + sr2lakat1SdD + sr2lakat1SnD + (3 + sr2lnkrexDep sr2lake3TcE) +
    (3 + sr2lnkrexDep sr2lake3TzE) + (3 + sr2lnkrexDep sr2lake3CrE) +
    (3 + sr2lnkrexDep sr2lake3CjE)

/-- The time of the group. -/
noncomputable def sr2lakat1GrpT (numR numJ nP : ℕ) : ℕ :=
  (sr2lake3ToffRT lay + 10 * 7 + 20) + (sr2lakat1TrRT lay + 10 * 2 + 20) +
  (sr2lakat1SdRT lay + 10 * 3 + 20) + (sr2lakat1SnRT lay + 10 * 2 + 20) +
  (sr2lakat1TcRT lay (sr2lakat1NT φ) + 10 * 2 + 20) +
  (sr2lake3FillT (sr2lakat1NT φ) (400 + 40) + 10 * 2 + 20) +
  (sr2lake3FillT (sr2lakat1NT φ) (sr2lake3CrT lay numR + 40) + 10 * 6 + 20) +
  (sr2lake3FillT (sr2lakat1NT φ) (sr2lake3CjT lay numJ nP + 40) + 10 * 7 + 20) + 400

end Tabs


theorem sr2lakat1_cost_vs (idx : List ℕ) : ((idx.map v).map Expr.cost).sum = idx.length := by
  induction idx with
  | nil => rfl
  | cons a l ih => simp [Expr.cost] at ih ⊢; omega

theorem sr2lakat1_gcall {lim : Limits} {P : Program} {d p dst k : ℕ} {loc μ : ℕ → ℤ} {G : ℕ → ℤ}
    {idx : List ℕ} {T' T : ℕ} {R : ℤ → (ℕ → ℤ) → Prop} {s : Stmt} {Q : State → Prop}
    (hidx : ∀ i ∈ idx, i < k) (hinv : ∀ i < k, loc i = G i)
    (hp : Meets lim P p (d + 1) (idx.map G) μ T' R) (hd : d < lim.depth) (hdst : k ≤ dst)
    (hT : idx.length + 2 + T' ≤ T)
    (h : ∀ loc' : ℕ → ℤ, (∀ i < k, loc' i = G i) → ∀ r μ', R r μ' →
      Ends lim P d s ⟨loc', μ'⟩ (T - (idx.length + 2 + T')) Q) :
    Ends lim P d (.call p (idx.map v) dst ;; s) ⟨loc, μ⟩ T Q := by
  refine Ends.callThen (args := idx.map v) (vals := idx.map G) hp (fun r μ' hR => ?_) ⟨?_, ?_⟩ hd
    (by rw [sr2lakat1_cost_vs]; exact hT)
  · rw [sr2lakat1_cost_vs]
    exact h _ (fun i hi => by rw [Function.update_of_ne (by omega)]; exact hinv i hi) r μ' hR
  · intro e he
    simp only [List.mem_map] at he
    obtain ⟨i, -, rfl⟩ := he
    trivial
  · rw [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    simp only [Function.comp, Expr.val]
    exact hinv i (hidx i hi)


theorem sr2lakat1_rel_pres {lay : Sr2lakLay} {φ : Sr2lakDig lay} {μ μ' : ℕ → ℤ}
    {REL H K A m PB : ℕ} (hrel : Sr2lake4RelAt μ REL φ)
    (hf : ∀ x < PB, (x < H ∨ H + K ≤ x) → (x < A ∨ A + m ≤ x) → μ' x = μ x)
    (hHd : H + K ≤ REL ∨ sr2lake4RelEnd lay REL ≤ H) (hRA : sr2lake4RelEnd lay REL ≤ A)
    (hAP : A ≤ PB) : Sr2lake4RelAt μ' REL φ := by
  simp only [Sr2lake4RelAt, sr2lake4RelEnd, sr2lake4WT] at hrel hHd hRA ⊢
  obtain ⟨h1, h3⟩ := hrel
  have hb : ∀ c k, c < sr2lagNTb lay → k < lay.FT + lay.OT →
      REL + c * (lay.FT + lay.OT) + k < REL + sr2lagNTb lay * (lay.FT + lay.OT) :=
    fun c k hc hk => sr2lake3_rel_addr_lt hc hk
  refine ⟨fun c hc k hk => ?_, fun k hk => ?_⟩
  · have := hb c k hc hk
    rw [hf _ (by omega) (by omega) (Or.inl (by omega))]; exact h1 c hc k hk
  · rw [hf _ (by omega) (by omega) (Or.inl (by omega))]
    exact h3 k hk

theorem sr2lakat1_sd_of_tab {lay : Sr2lakLay} {φ : Sr2lakDig lay} {μ : ℕ → ℤ} {SD : ℕ}
    (h : Sr2lakat1Tab μ SD (sr2lagNTb lay * (lay.FS + lay.OS)) (sr2lakat1SdF φ)) :
    ∀ c < sr2lagNTb lay, ∀ s < lay.FS + lay.OS,
      μ (SD + c * (lay.FS + lay.OS) + s) = (sr2lake3DSt φ c s (lay.FT + lay.OT) : ℤ) := by
  intro c hc s hs
  have hlt : c * (lay.FS + lay.OS) + s < sr2lagNTb lay * (lay.FS + lay.OS) := by
    have := sr2lake3_rel_addr_lt (REL := 0) (n := sr2lagNTb lay) (WT := lay.FS + lay.OS) hc hs
    omega
  have := h _ hlt
  rw [show SD + c * (lay.FS + lay.OS) + s = SD + (c * (lay.FS + lay.OS) + s) by ring, this]
  unfold sr2lakat1SdF
  have e1 : (c * (lay.FS + lay.OS) + s) / (lay.FS + lay.OS) = c := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs]; simp
  have e2 : (c * (lay.FS + lay.OS) + s) % (lay.FS + lay.OS) = s := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  rw [e1, e2]


/-- The post of the group with explicit addresses. -/
noncomputable def sr2lakat1GrpRc {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    (H PB A0 a1 a2 a3 a4 a5 a6 a7 numR numJ nP : ℕ) (μ : ℕ → ℤ) : ℤ → (ℕ → ℤ) → Prop :=
  fun r μ' => r = ((a7 + sr2lakat1NT φ : ℕ) : ℤ) ∧
    Sr2lakat1Tab μ' A0 (sr2lagNTb lay + 1) (sr2lakat1ToffF φ) ∧
    Sr2lakat1Tab μ' a1 (sr2lagNTb lay * (lay.FT + lay.OT)) (sr2lakat1TrF φ) ∧
    Sr2lakat1Tab μ' a2 (sr2lagNTb lay * (lay.FS + lay.OS)) (sr2lakat1SdF φ) ∧
    Sr2lakat1Tab μ' a3 (sr2lagNTb lay * (lay.FS + lay.OS)) (sr2lakat1SnF φ) ∧
    Sr2lakat1Tab μ' a4 (sr2lakat1NT φ) (sr2lakat1TcF φ) ∧
    Sr2lakat1Tab μ' a5 (sr2lakat1NT φ) (sr2lakat1TzF φ) ∧
    Sr2lakat1Tab μ' a6 (sr2lakat1NT φ) (sr2lakat1CrF φ numR) ∧
    Sr2lakat1Tab μ' a7 (sr2lakat1NT φ) (sr2lakat1CjF φ numJ nP) ∧
    ∀ x < PB, (x < H ∨ H + 7 ≤ x) → (x < A0 ∨ a7 + sr2lakat1NT φ ≤ x) → μ' x = μ x

set_option maxHeartbeats 16000000 in
/-- **The group procedure.** -/
theorem sr2lakat1_grp_meets {lim : Limits} {P : Program} {pg d : ℕ} {x : Sr2lakat1Ix}
    (hpg : P[pg]? = some (sr2lakat1GrpBody x)) (hc : Sr2lakat1Code P x)
    {lay : Sr2lakLay} (φ : Sr2lakDig lay) {μ : ℕ → ℤ} {H PB A0 REL numR numJ nP : ℕ}
    (hHA : H + 7 ≤ A0) (hrel : Sr2lake4RelAt μ REL φ) (hRA : sr2lake4RelEnd lay REL ≤ A0)
    (hHd : H + 7 ≤ REL ∨ sr2lake4RelEnd lay REL ≤ H)
    (hAP : (sr2lakat1GP φ H PB A0 REL numR numJ nP).End ≤ PB)
    (hsp : PB + sr2lakat1GrpD ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hW1 : ((sr2lake3ToffB lay lim.space : ℕ) : ℤ) ≤ lim.word)
    (hW2 : ((16 * (sr2lagNTb lay * (lay.FT + lay.OT) + (lay.FT + lay.OT) + 2) : ℕ) : ℤ) ≤ lim.word)
    (hW3 : ((16 * (sr2lagNTb lay * (lay.FS + lay.OS) + (lay.FS + lay.OS) +
      4 * (lay.FT + lay.OT) + 4) : ℕ) : ℤ) ≤ lim.word)
    (hWr : ((sr2lake4W lay : ℕ) : ℤ) ≤ lim.word)
    (hW4 : ((sr2lake3CrB lay lim.space numR : ℕ) : ℤ) ≤ lim.word)
    (hW5 : ((sr2lake3CjB lay lim.space numJ nP : ℕ) : ℤ) ≤ lim.word) (hnP : 1 ≤ nP)
    (hd : d + 3 < lim.depth) :
    Meets lim P pg d (sr2lakat1GP φ H PB A0 REL numR numJ nP).args μ (sr2lakat1GrpT φ numR numJ nP)
      (sr2lakat1GrpR φ (sr2lakat1GP φ H PB A0 REL numR numJ nP) numR numJ nP μ) := by
  have hinit := sr2lakat1_frame_eq (sr2lakat1GP φ H PB A0 REL numR numJ nP)
  have hargs : (sr2lakat1GP φ H PB A0 REL numR numJ nP).args =
    (List.range 18).map (sr2lakat1GP φ H PB A0 REL numR numJ nP).G := rfl
  set G := (sr2lakat1GP φ H PB A0 REL numR numJ nP).G with hGdef
  have hEnd : (sr2lakat1GP φ H PB A0 REL numR numJ nP).End = A0 + (sr2lagNTb lay + 1) +
      sr2lagNTb lay * (lay.FT + lay.OT) + sr2lagNTb lay * (lay.FS + lay.OS) +
      sr2lagNTb lay * (lay.FS + lay.OS) + sr2lakat1NT φ + sr2lakat1NT φ + sr2lakat1NT φ +
      sr2lakat1NT φ := rfl
  obtain ⟨a1, ha1⟩ : ∃ a1, a1 = A0 + (sr2lagNTb lay + 1) := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a2, a2 = a1 + sr2lagNTb lay * (lay.FT + lay.OT) := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ a3, a3 = a2 + sr2lagNTb lay * (lay.FS + lay.OS) := ⟨_, rfl⟩
  obtain ⟨a4, ha4⟩ : ∃ a4, a4 = a3 + sr2lagNTb lay * (lay.FS + lay.OS) := ⟨_, rfl⟩
  obtain ⟨a5, ha5⟩ : ∃ a5, a5 = a4 + sr2lakat1NT φ := ⟨_, rfl⟩
  obtain ⟨a6, ha6⟩ : ∃ a6, a6 = a5 + sr2lakat1NT φ := ⟨_, rfl⟩
  obtain ⟨a7, ha7⟩ : ∃ a7, a7 = a6 + sr2lakat1NT φ := ⟨_, rfl⟩
  have G0 : G 0 = (H : ℤ) := rfl
  have G1 : G 1 = (PB : ℤ) := rfl
  have G2 : G 2 = (A0 : ℤ) := rfl
  have G3 : G 3 = (REL : ℤ) := rfl
  have G4 : G 4 = ((lay.FT + lay.OT : ℕ) : ℤ) := rfl
  have G5 : G 5 = ((lay.FS + lay.OS : ℕ) : ℤ) := rfl
  have G6 : G 6 = ((sr2lagNTb lay : ℕ) : ℤ) := rfl
  have G7 : G 7 = ((17 ^ lay.dZ : ℕ) : ℤ) := rfl
  have G8 : G 8 = ((17 ^ lay.dX : ℕ) : ℤ) := rfl
  have G9 : G 9 = (lay.labT : ℤ) := rfl
  have G10 : G 10 = (lay.labS : ℤ) := rfl
  have G11 : G 11 = (lay.UT : ℤ) := rfl
  have G12 : G 12 = (lay.US : ℤ) := rfl
  have G13 : G 13 = (numR : ℤ) := rfl
  have G14 : G 14 = (numJ : ℤ) := rfl
  have G15 : G 15 = (nP : ℤ) := rfl
  have G16 : G 16 = (lay.tgtW : ℤ) := rfl
  have G17 : G 17 = (lay.srcW : ℤ) := rfl
  have G18 : G 18 = ((sr2lagNTb lay + 1 : ℕ) : ℤ) := rfl
  have G19 : G 19 = (a1 : ℤ) := by rw [ha1]; rfl
  have G20 : G 20 = ((sr2lagNTb lay * (lay.FT + lay.OT) : ℕ) : ℤ) := rfl
  have G21 : G 21 = (a2 : ℤ) := by rw [ha2, ha1]; rfl
  have G22 : G 22 = ((sr2lagNTb lay * (lay.FS + lay.OS) : ℕ) : ℤ) := rfl
  have G23 : G 23 = (a3 : ℤ) := by rw [ha3, ha2, ha1]; rfl
  have G24 : G 24 = (a4 : ℤ) := by rw [ha4, ha3, ha2, ha1]; rfl
  have G25 : G 25 = ((sr2lakat1NT φ : ℕ) : ℤ) := rfl
  have G26 : G 26 = (a5 : ℤ) := by rw [ha5, ha4, ha3, ha2, ha1]; rfl
  have G27 : G 27 = (a6 : ℤ) := by rw [ha6, ha5, ha4, ha3, ha2, ha1]; rfl
  have G28 : G 28 = (a7 : ℤ) := by rw [ha7, ha6, ha5, ha4, ha3, ha2, ha1]; rfl
  have hRfin : ∀ r μ', sr2lakat1GrpR φ (sr2lakat1GP φ H PB A0 REL numR numJ nP) numR numJ nP μ r μ' ↔
      sr2lakat1GrpRc φ H PB A0 a1 a2 a3 a4 a5 a6 a7 numR numJ nP μ r μ' := by
    intro r μ'
    subst ha7 ha6 ha5 ha4 ha3 ha2 ha1
    exact Iff.rfl
  have hAP' : a7 + sr2lakat1NT φ ≤ PB := by rw [hEnd] at hAP; omega
  clear_value G
  have hwd : ∀ y : ℕ, y ≤ PB → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast (show y ≤ lim.space by unfold sr2lakat1GrpD at hsp; omega)) hsw
  rw [hargs]
  refine Meets.of_body hpg (Ends.mono (Q := fun σ' => sr2lakat1GrpRc φ H PB A0 a1 a2 a3 a4 a5 a6 a7 numR numJ nP μ (σ'.loc 0) σ'.mem) ?_ le_rfl fun σ' h => (hRfin _ _).2 h)
  have hl0 : ∀ i < 18, (frame (List.map G (List.range 18))) i = G i := by
    intro i hi; rw [← hargs]; exact hinit i hi
  have V : ∀ (loc' : ℕ → ℤ) (m : ℕ → ℤ) (k i : ℕ) (z : ℤ), i < k → (∀ j < k, loc' j = G j) →
      G i = z → (v i).Gives lim ⟨loc', m⟩ z := fun loc' m k i z hi hl hz =>
    gv_var ((hl i hi).trans hz)
  have hz3 : 1 ≤ PB := by omega
  have K1 : ∀ (loc' : ℕ → ℤ) (m : ℕ → ℤ), (k 1).Gives lim ⟨loc', m⟩ ((1 : ℕ) : ℤ) := fun loc' m =>
    gv_const (hwd 1 hz3)
  unfold sr2lakat1GrpBody sr2lakat1GrpT
  refine sr2lakat1_gset (G := G) (k := 18) hl0 ?_ (by simp [Expr.cost] <;> omega) (fun loc18 hl18 => ?_)
  · have hl := hl0
    rw [G18]; exact gv_addN (V _ _ 18 6 _ (by norm_num) hl G6) (K1 _ _) (hwd _ (by omega))
  refine sr2lakat1_gset (G := G) (k := 19) hl18 ?_ (by simp [Expr.cost] <;> omega) (fun loc19 hl19 => ?_)
  · have hl := hl18
    rw [G19, ha1]; exact gv_addN (V _ _ 19 2 _ (by norm_num) hl G2) (V _ _ 19 18 _ (by norm_num) hl G18) (hwd _ (by omega))
  refine sr2lakat1_gset (G := G) (k := 20) hl19 ?_ (by simp [Expr.cost] <;> omega) (fun loc20 hl20 => ?_)
  · have hl := hl19
    rw [G20]; exact gv_mulN (V _ _ 20 6 _ (by norm_num) hl G6) (V _ _ 20 4 _ (by norm_num) hl G4) (hwd _ (by omega))
  refine sr2lakat1_gset (G := G) (k := 21) hl20 ?_ (by simp [Expr.cost] <;> omega) (fun loc21 hl21 => ?_)
  · have hl := hl20
    rw [G21, ha2]; exact gv_addN (V _ _ 21 19 _ (by norm_num) hl G19) (V _ _ 21 20 _ (by norm_num) hl G20) (hwd _ (by omega))
  refine sr2lakat1_gset (G := G) (k := 22) hl21 ?_ (by simp [Expr.cost] <;> omega) (fun loc22 hl22 => ?_)
  · have hl := hl21
    rw [G22]; exact gv_mulN (V _ _ 22 6 _ (by norm_num) hl G6) (V _ _ 22 5 _ (by norm_num) hl G5) (hwd _ (by omega))
  refine sr2lakat1_gset (G := G) (k := 23) hl22 ?_ (by simp [Expr.cost] <;> omega) (fun loc23 hl23 => ?_)
  · have hl := hl22
    rw [G23, ha3]; exact gv_addN (V _ _ 23 21 _ (by norm_num) hl G21) (V _ _ 23 22 _ (by norm_num) hl G22) (hwd _ (by omega))
  refine sr2lakat1_gset (G := G) (k := 24) hl23 ?_ (by simp [Expr.cost] <;> omega) (fun loc24 hl24 => ?_)
  · have hl := hl23
    rw [G24, ha4]; exact gv_addN (V _ _ 24 23 _ (by norm_num) hl G23) (V _ _ 24 22 _ (by norm_num) hl G22) (hwd _ (by omega))
  have hdd : d + 1 + 2 < lim.depth := by omega
  have hv0 : [2, 18, 0, 1, 4, 3, 2, 7, 8, 9, 10].map G = sr2lake3sStArgs A0 (sr2lagNTb lay + 1) H PB (sr2lake3ToffH lay REL A0) := by
    simp [sr2lake3sStArgs, sr2lake3ToffH, G0, G1, G2, G3, G4, G5, G6, G7, G8, G9, G10, G11, G12, G13, G14, G15, G16, G17, G18, G19, G20, G21, G22, G23, G24, G25, G26, G27, G28]
  refine sr2lakat1_gcall (G := G) (k := 25) (dst := 40) (idx := [2, 18, 0, 1, 4, 3, 2, 7, 8, 9, 10]) (by decide) hl24
    (by rw [hv0]; exact sr2lakat1_toff_stage hc.sToff hc.pToff hc.qToff hc.div hc.pow hc.log φ (μ := μ) (H := H) (REL := REL) (A := A0) (PB := PB) (by omega) hrel hRA hHd (by omega) (by unfold sr2lakat1GrpD at hsp; omega) hW1 hsw hdd)
    (by omega) (by omega) (by simp [Expr.cost] <;> omega) (fun loc25 hl25 r μ1 hR1 => ?_)
  obtain ⟨-, t0, -, hf0⟩ := hR1
  have hf0' : ∀ x < PB, (x < H ∨ H + 7 ≤ x) → (x < A0 ∨ A0 + (sr2lagNTb lay + 1) ≤ x) → μ1 x = μ x := hf0
  have hrel1 : Sr2lake4RelAt μ1 REL φ := sr2lakat1_rel_pres hrel hf0' hHd hRA (by omega)
  have hfc1 : ∀ x < PB, (x < H ∨ H + 7 ≤ x) → (x < A0 ∨ a1 ≤ x) → μ1 x = μ x := fun x hx h1 h2 =>
    hf0' x hx h1 (by omega)
  have hv1 : [19, 20, 0, 1, 4, 3].map G = sr2lake3sStArgs a1 (sr2lagNTb lay * (lay.FT + lay.OT)) H PB [lay.FT + lay.OT, REL] := by
    simp [sr2lake3sStArgs, G0, G1, G2, G3, G4, G5, G6, G7, G8, G9, G10, G11, G12, G13, G14, G15, G16, G17, G18, G19, G20, G21, G22, G23, G24, G25, G26, G27, G28]
  refine sr2lakat1_gcall (G := G) (k := 25) (dst := 40) (idx := [19, 20, 0, 1, 4, 3]) (by decide) hl25
    (by rw [hv1]; exact sr2lakat1_tr_stage hc.sTr hc.pTr hc.qTr hc.div hc.pow hc.log φ (μ := μ1) (H := H) (REL := REL) (A := a1) (PB := PB) (by omega) hrel1 (by omega) (by omega) (by omega) (by unfold sr2lakat1GrpD at hsp; omega) hW2 hWr hsw hdd)
    (by omega) (by omega) (by simp [Expr.cost] <;> omega) (fun loc25' hl25' r μ2 hR2 => ?_)
  obtain ⟨-, t1, -, hf1⟩ := hR2
  have hf1' : ∀ x < PB, (x < H ∨ H + 2 ≤ x) → (x < a1 ∨ a1 + sr2lagNTb lay * (lay.FT + lay.OT) ≤ x) → μ2 x = μ1 x := hf1
  have hrel2 : Sr2lake4RelAt μ2 REL φ := sr2lakat1_rel_pres hrel1 hf1' (by omega) (by omega) (by omega)
  have hfc2 := sr2lakat1_frame_step (K := 2) (by omega) (by omega) (show a1 + sr2lagNTb lay * (lay.FT + lay.OT) = a2 by omega) hfc1 hf1'
  have t0b : Sr2lakat1Tab μ2 A0 (sr2lagNTb lay + 1) (sr2lakat1ToffF φ) :=
    sr2lakat1_tab_pres t0 hf1' (by omega) (by omega) (by omega)
  have hvsd : [21, 22, 0, 1, 4, 3, 5].map G = sr2lake3sStArgs a2 (sr2lagNTb lay * (lay.FS + lay.OS)) H PB [lay.FT + lay.OT, REL, lay.FS + lay.OS] := by
    simp [sr2lake3sStArgs, sr2lake3ToffH, sr2lake3CrH, sr2lake3CjH, G0, G1, G2, G3, G4, G5, G6, G7, G8, G9, G10, G11, G12, G13, G14, G15, G16, G17, G18, G19, G20, G21, G22, G23, G24, G25, G26, G27, G28]
  refine sr2lakat1_gcall (G := G) (k := 25) (dst := 40) (idx := [21, 22, 0, 1, 4, 3, 5]) (by decide) hl25'
    (by rw [hvsd]; exact sr2lakat1_sd_stage hc.sSd hc.pSd hc.qSd hc.div hc.pow hc.log φ (μ := μ2) (H := H) (A := a2) (PB := PB) (by omega) hrel2 (by omega) (by omega) (by omega) (by unfold sr2lakat1GrpD at hsp; omega) hW3 hsw hWr hdd)
    (by omega) (by omega) (by simp [Expr.cost] <;> omega) (fun loc25'' hl_sd r μ3 hR_sd => ?_)
  obtain ⟨-, tn_sd, -, hf_sd⟩ := hR_sd
  have hff_sd : ∀ x < PB, (x < H ∨ H + 3 ≤ x) → (x < a2 ∨ a2 + sr2lagNTb lay * (lay.FS + lay.OS) ≤ x) → μ3 x = μ2 x := hf_sd
  have hfc_sd := sr2lakat1_frame_step (K := 3) (by omega) (by omega) (show a2 + sr2lagNTb lay * (lay.FS + lay.OS) = a3 by omega) hfc2 hff_sd
  have hrel_sd : Sr2lake4RelAt μ3 REL φ := sr2lakat1_rel_pres hrel2 hff_sd (by omega) (by omega) (by omega)
  have tn_sd' : Sr2lakat1Tab μ3 a2 (sr2lagNTb lay * (lay.FS + lay.OS)) (sr2lakat1SdF φ) := tn_sd
  have t0sd : Sr2lakat1Tab μ3 A0 (sr2lagNTb lay + 1) (sr2lakat1ToffF φ) := sr2lakat1_tab_pres t0b hff_sd (by omega) (by omega) (by omega)
  have t1sd : Sr2lakat1Tab μ3 a1 (sr2lagNTb lay * (lay.FT + lay.OT)) (sr2lakat1TrF φ) := sr2lakat1_tab_pres t1 hff_sd (by omega) (by omega) (by omega)
  have hvsn : [23, 22, 0, 1, 5, 21].map G = sr2lake3sStArgs a3 (sr2lagNTb lay * (lay.FS + lay.OS)) H PB [lay.FS + lay.OS, a2] := by
    simp [sr2lake3sStArgs, sr2lake3ToffH, sr2lake3CrH, sr2lake3CjH, G0, G1, G2, G3, G4, G5, G6, G7, G8, G9, G10, G11, G12, G13, G14, G15, G16, G17, G18, G19, G20, G21, G22, G23, G24, G25, G26, G27, G28]
  refine sr2lakat1_gcall (G := G) (k := 25) (dst := 40) (idx := [23, 22, 0, 1, 5, 21]) (by decide) hl_sd
    (by rw [hvsn]; exact sr2lakat1_sn_stage hc.sSn hc.pSn hc.qSn hc.div hc.pow hc.log φ (μ := μ3) (H := H) (A := a3) (PB := PB) (SD := a2) (by omega) (sr2lakat1_sd_of_tab tn_sd') (by omega) (by omega) (by omega) (by unfold sr2lakat1GrpD at hsp; omega) hW3 hsw hdd)
    (by omega) (by omega) (by simp [Expr.cost] <;> omega) (fun loc25''' hl_sn r μ4 hR_sn => ?_)
  obtain ⟨-, tn_sn, -, hf_sn⟩ := hR_sn
  have hff_sn : ∀ x < PB, (x < H ∨ H + 2 ≤ x) → (x < a3 ∨ a3 + sr2lagNTb lay * (lay.FS + lay.OS) ≤ x) → μ4 x = μ3 x := hf_sn
  have hfc_sn := sr2lakat1_frame_step (K := 2) (by omega) (by omega) (show a3 + sr2lagNTb lay * (lay.FS + lay.OS) = a4 by omega) hfc_sd hff_sn
  have hrel_sn : Sr2lake4RelAt μ4 REL φ := sr2lakat1_rel_pres hrel_sd hff_sn (by omega) (by omega) (by omega)
  have tn_sn' : Sr2lakat1Tab μ4 a3 (sr2lagNTb lay * (lay.FS + lay.OS)) (sr2lakat1SnF φ) := tn_sn
  have t0sn : Sr2lakat1Tab μ4 A0 (sr2lagNTb lay + 1) (sr2lakat1ToffF φ) := sr2lakat1_tab_pres t0sd hff_sn (by omega) (by omega) (by omega)
  have t1sn : Sr2lakat1Tab μ4 a1 (sr2lagNTb lay * (lay.FT + lay.OT)) (sr2lakat1TrF φ) := sr2lakat1_tab_pres t1sd hff_sn (by omega) (by omega) (by omega)
  have t2sn : Sr2lakat1Tab μ4 a2 (sr2lagNTb lay * (lay.FS + lay.OS)) (sr2lakat1SdF φ) := sr2lakat1_tab_pres tn_sd' hff_sn (by omega) (by omega) (by omega)
  refine sr2lakat1_gset (G := G) (k := 25) hl_sn ?_ (by simp [Expr.cost] <;> omega) (fun loc26 hl26 => ?_)
  · rw [G25]
    refine gv_load (A := A0 + sr2lagNTb lay) (gv_cast (gv_addN (V _ _ 25 2 _ (by norm_num) hl_sn G2) (V _ _ 25 6 _ (by norm_num) hl_sn G6) (hwd _ (by omega))) (by push_cast; ring)) (by unfold sr2lakat1GrpD at hsp; omega) ?_
    exact t0sn (sr2lagNTb lay) (by omega)
  have hvtc : [24, 25, 0, 1, 2, 6].map G = sr2lake3sStArgs a4 (sr2lakat1NT φ) H PB [A0, sr2lagNTb lay] := by
    simp [sr2lake3sStArgs, sr2lake3ToffH, sr2lake3CrH, sr2lake3CjH, G0, G1, G2, G3, G4, G5, G6, G7, G8, G9, G10, G11, G12, G13, G14, G15, G16, G17, G18, G19, G20, G21, G22, G23, G24, G25, G26, G27, G28]
  refine sr2lakat1_gcall (G := G) (k := 26) (dst := 40) (idx := [24, 25, 0, 1, 2, 6]) (by decide) hl26
    (by rw [hvtc]; exact sr2lakat1_tc_stage hc.sTc hc.pTc hc.qTc hc.div hc.pow hc.log φ (μ := μ4) (H := H) (A := a4) (PB := PB) (TOFF := A0) (by omega) (fun c hc => t0sn c (by omega)) (by omega) (by omega) (by omega) (by simp only [sr2lakat1GrpD] at hsp; omega) hW1 hsw hdd)
    (by omega) (by omega) (by simp [Expr.cost] <;> omega) (fun loc26' hl_tc r μ5 hR_tc => ?_)
  obtain ⟨-, tn_tc, -, hf_tc⟩ := hR_tc
  have hff_tc : ∀ x < PB, (x < H ∨ H + 2 ≤ x) → (x < a4 ∨ a4 + sr2lakat1NT φ ≤ x) → μ5 x = μ4 x := hf_tc
  have hfc_tc := sr2lakat1_frame_step (K := 2) (by omega) (by omega) (show a4 + sr2lakat1NT φ = a5 by omega) hfc_sn hff_tc
  have hrel_tc : Sr2lake4RelAt μ5 REL φ := sr2lakat1_rel_pres hrel_sn hff_tc (by omega) (by omega) (by omega)
  have tn_tc' : Sr2lakat1Tab μ5 a4 (sr2lakat1NT φ) (sr2lakat1TcF φ) := tn_tc
  have t0tc : Sr2lakat1Tab μ5 A0 (sr2lagNTb lay + 1) (sr2lakat1ToffF φ) := sr2lakat1_tab_pres t0sn hff_tc (by omega) (by omega) (by omega)
  have t1tc : Sr2lakat1Tab μ5 a1 (sr2lagNTb lay * (lay.FT + lay.OT)) (sr2lakat1TrF φ) := sr2lakat1_tab_pres t1sn hff_tc (by omega) (by omega) (by omega)
  have t2tc : Sr2lakat1Tab μ5 a2 (sr2lagNTb lay * (lay.FS + lay.OS)) (sr2lakat1SdF φ) := sr2lakat1_tab_pres t2sn hff_tc (by omega) (by omega) (by omega)
  have t3tc : Sr2lakat1Tab μ5 a3 (sr2lagNTb lay * (lay.FS + lay.OS)) (sr2lakat1SnF φ) := sr2lakat1_tab_pres tn_sn' hff_tc (by omega) (by omega) (by omega)
  refine sr2lakat1_gset (G := G) (k := 26) hl_tc ?_ (by simp [Expr.cost] <;> omega) (fun loc27 hl27 => ?_)
  · rw [G26, ha5]
    exact gv_addN (V _ _ 26 24 _ (by norm_num) hl_tc G24) (V _ _ 26 25 _ (by norm_num) hl_tc G25) (hwd _ (by omega))
  have hvtz : [26, 25, 0, 1, 2, 24].map G = sr2lake3sStArgs a5 (sr2lakat1NT φ) H PB [A0, a4] := by
    simp [sr2lake3sStArgs, sr2lake3ToffH, sr2lake3CrH, sr2lake3CjH, G0, G1, G2, G3, G4, G5, G6, G7, G8, G9, G10, G11, G12, G13, G14, G15, G16, G17, G18, G19, G20, G21, G22, G23, G24, G25, G26, G27, G28]
  refine sr2lakat1_gcall (G := G) (k := 27) (dst := 40) (idx := [26, 25, 0, 1, 2, 24]) (by decide) hl27
    (by rw [hvtz]; exact sr2lakat1_tz_stage hc.sTz hc.pTz hc.qTz hc.div hc.pow hc.log φ (μ := μ5) (H := H) (A := a5) (PB := PB) (TOFF := A0) (TC := a4) (by omega) (fun c hc => t0tc c (by omega)) (by omega) (by omega) (by omega) tn_tc' (by omega) (by omega) (by simp only [sr2lakat1GrpD] at hsp; omega) hW1 hsw hdd)
    (by omega) (by omega) (by simp [Expr.cost] <;> omega) (fun loc27' hl_tz r μ6 hR_tz => ?_)
  obtain ⟨-, tn_tz, -, hf_tz⟩ := hR_tz
  have hff_tz : ∀ x < PB, (x < H ∨ H + 2 ≤ x) → (x < a5 ∨ a5 + sr2lakat1NT φ ≤ x) → μ6 x = μ5 x := hf_tz
  have hfc_tz := sr2lakat1_frame_step (K := 2) (by omega) (by omega) (show a5 + sr2lakat1NT φ = a6 by omega) hfc_tc hff_tz
  have hrel_tz : Sr2lake4RelAt μ6 REL φ := sr2lakat1_rel_pres hrel_tc hff_tz (by omega) (by omega) (by omega)
  have tn_tz' : Sr2lakat1Tab μ6 a5 (sr2lakat1NT φ) (sr2lakat1TzF φ) := tn_tz
  have t0tz : Sr2lakat1Tab μ6 A0 (sr2lagNTb lay + 1) (sr2lakat1ToffF φ) := sr2lakat1_tab_pres t0tc hff_tz (by omega) (by omega) (by omega)
  have t1tz : Sr2lakat1Tab μ6 a1 (sr2lagNTb lay * (lay.FT + lay.OT)) (sr2lakat1TrF φ) := sr2lakat1_tab_pres t1tc hff_tz (by omega) (by omega) (by omega)
  have t2tz : Sr2lakat1Tab μ6 a2 (sr2lagNTb lay * (lay.FS + lay.OS)) (sr2lakat1SdF φ) := sr2lakat1_tab_pres t2tc hff_tz (by omega) (by omega) (by omega)
  have t3tz : Sr2lakat1Tab μ6 a3 (sr2lagNTb lay * (lay.FS + lay.OS)) (sr2lakat1SnF φ) := sr2lakat1_tab_pres t3tc hff_tz (by omega) (by omega) (by omega)
  have t4tz : Sr2lakat1Tab μ6 a4 (sr2lakat1NT φ) (sr2lakat1TcF φ) := sr2lakat1_tab_pres tn_tc' hff_tz (by omega) (by omega) (by omega)
  refine sr2lakat1_gset (G := G) (k := 27) hl_tz ?_ (by simp [Expr.cost] <;> omega) (fun loc28 hl28 => ?_)
  · rw [G27, ha6]
    exact gv_addN (V _ _ 27 26 _ (by norm_num) hl_tz G26) (V _ _ 27 25 _ (by norm_num) hl_tz G25) (hwd _ (by omega))
  have hvcr : [27, 25, 0, 1, 24, 3, 4, 11, 13, 16].map G = sr2lake3sStArgs a6 (sr2lakat1NT φ) H PB (sr2lake3CrH lay a4 REL numR) := by
    simp [sr2lake3sStArgs, sr2lake3ToffH, sr2lake3CrH, sr2lake3CjH, G0, G1, G2, G3, G4, G5, G6, G7, G8, G9, G10, G11, G12, G13, G14, G15, G16, G17, G18, G19, G20, G21, G22, G23, G24, G25, G26, G27, G28]
  refine sr2lakat1_gcall (G := G) (k := 28) (dst := 40) (idx := [27, 25, 0, 1, 24, 3, 4, 11, 13, 16]) (by decide) hl28
    (by rw [hvcr]; exact sr2lakat1_cr_stage hc.sCr hc.pCr hc.qCr hc.div hc.pow hc.log φ (μ := μ6) (H := H) (A := a6) (PB := PB) (TC := a4) (REL := REL) (numR := numR) (by omega) hrel_tz (by omega) (by omega) (by omega) t4tz (by omega) (by omega) (by simp only [sr2lakat1GrpD] at hsp; omega) hW4 hsw hdd)
    (by omega) (by omega) (by simp [Expr.cost] <;> omega) (fun loc28' hl_cr r μ7 hR_cr => ?_)
  obtain ⟨-, tn_cr, -, hf_cr⟩ := hR_cr
  have hff_cr : ∀ x < PB, (x < H ∨ H + 6 ≤ x) → (x < a6 ∨ a6 + sr2lakat1NT φ ≤ x) → μ7 x = μ6 x := hf_cr
  have hfc_cr := sr2lakat1_frame_step (K := 6) (by omega) (by omega) (show a6 + sr2lakat1NT φ = a7 by omega) hfc_tz hff_cr
  have hrel_cr : Sr2lake4RelAt μ7 REL φ := sr2lakat1_rel_pres hrel_tz hff_cr (by omega) (by omega) (by omega)
  have tn_cr' : Sr2lakat1Tab μ7 a6 (sr2lakat1NT φ) (sr2lakat1CrF φ numR) := tn_cr
  have t0cr : Sr2lakat1Tab μ7 A0 (sr2lagNTb lay + 1) (sr2lakat1ToffF φ) := sr2lakat1_tab_pres t0tz hff_cr (by omega) (by omega) (by omega)
  have t1cr : Sr2lakat1Tab μ7 a1 (sr2lagNTb lay * (lay.FT + lay.OT)) (sr2lakat1TrF φ) := sr2lakat1_tab_pres t1tz hff_cr (by omega) (by omega) (by omega)
  have t2cr : Sr2lakat1Tab μ7 a2 (sr2lagNTb lay * (lay.FS + lay.OS)) (sr2lakat1SdF φ) := sr2lakat1_tab_pres t2tz hff_cr (by omega) (by omega) (by omega)
  have t3cr : Sr2lakat1Tab μ7 a3 (sr2lagNTb lay * (lay.FS + lay.OS)) (sr2lakat1SnF φ) := sr2lakat1_tab_pres t3tz hff_cr (by omega) (by omega) (by omega)
  have t4cr : Sr2lakat1Tab μ7 a4 (sr2lakat1NT φ) (sr2lakat1TcF φ) := sr2lakat1_tab_pres t4tz hff_cr (by omega) (by omega) (by omega)
  have t5cr : Sr2lakat1Tab μ7 a5 (sr2lakat1NT φ) (sr2lakat1TzF φ) := sr2lakat1_tab_pres tn_tz' hff_cr (by omega) (by omega) (by omega)
  refine sr2lakat1_gset (G := G) (k := 28) hl_cr ?_ (by simp [Expr.cost] <;> omega) (fun loc29 hl29 => ?_)
  · rw [G28, ha7]
    exact gv_addN (V _ _ 28 27 _ (by norm_num) hl_cr G27) (V _ _ 28 25 _ (by norm_num) hl_cr G25) (hwd _ (by omega))
  have hvcj : [28, 25, 0, 1, 24, 21, 5, 14, 15, 12, 17].map G = sr2lake3sStArgs a7 (sr2lakat1NT φ) H PB (sr2lake3CjH lay a4 a2 numJ nP) := by
    simp [sr2lake3sStArgs, sr2lake3ToffH, sr2lake3CrH, sr2lake3CjH, G0, G1, G2, G3, G4, G5, G6, G7, G8, G9, G10, G11, G12, G13, G14, G15, G16, G17, G18, G19, G20, G21, G22, G23, G24, G25, G26, G27, G28]
  refine sr2lakat1_gcall (G := G) (k := 29) (dst := 40) (idx := [28, 25, 0, 1, 24, 21, 5, 14, 15, 12, 17]) (by decide) hl29
    (by rw [hvcj]; exact sr2lakat1_cj_stage hc.sCj hc.pCj hc.qCj hc.div hc.pow hc.log φ (μ := μ7) (H := H) (A := a7) (PB := PB) (TC := a4) (SD := a2) (numJ := numJ) (nP := nP) (by omega) (sr2lakat1_sd_of_tab t2cr) (by omega) (by omega) (by omega) t4cr (by omega) hnP (by omega) (by simp only [sr2lakat1GrpD] at hsp; omega) hW5 hsw hdd)
    (by omega) (by omega) (by simp [Expr.cost] <;> omega) (fun loc29' hl_cj r μ8 hR_cj => ?_)
  obtain ⟨-, tn_cj, -, hf_cj⟩ := hR_cj
  have hff_cj : ∀ x < PB, (x < H ∨ H + 7 ≤ x) → (x < a7 ∨ a7 + sr2lakat1NT φ ≤ x) → μ8 x = μ7 x := hf_cj
  have hfc_cj := sr2lakat1_frame_step (K := 7) (by omega) (by omega) (show a7 + sr2lakat1NT φ = a7 + sr2lakat1NT φ by omega) hfc_cr hff_cj
  have hrel_cj : Sr2lake4RelAt μ8 REL φ := sr2lakat1_rel_pres hrel_cr hff_cj (by omega) (by omega) (by omega)
  have tn_cj' : Sr2lakat1Tab μ8 a7 (sr2lakat1NT φ) (sr2lakat1CjF φ numJ nP) := tn_cj
  have t0cj : Sr2lakat1Tab μ8 A0 (sr2lagNTb lay + 1) (sr2lakat1ToffF φ) := sr2lakat1_tab_pres t0cr hff_cj (by omega) (by omega) (by omega)
  have t1cj : Sr2lakat1Tab μ8 a1 (sr2lagNTb lay * (lay.FT + lay.OT)) (sr2lakat1TrF φ) := sr2lakat1_tab_pres t1cr hff_cj (by omega) (by omega) (by omega)
  have t2cj : Sr2lakat1Tab μ8 a2 (sr2lagNTb lay * (lay.FS + lay.OS)) (sr2lakat1SdF φ) := sr2lakat1_tab_pres t2cr hff_cj (by omega) (by omega) (by omega)
  have t3cj : Sr2lakat1Tab μ8 a3 (sr2lagNTb lay * (lay.FS + lay.OS)) (sr2lakat1SnF φ) := sr2lakat1_tab_pres t3cr hff_cj (by omega) (by omega) (by omega)
  have t4cj : Sr2lakat1Tab μ8 a4 (sr2lakat1NT φ) (sr2lakat1TcF φ) := sr2lakat1_tab_pres t4cr hff_cj (by omega) (by omega) (by omega)
  have t5cj : Sr2lakat1Tab μ8 a5 (sr2lakat1NT φ) (sr2lakat1TzF φ) := sr2lakat1_tab_pres t5cr hff_cj (by omega) (by omega) (by omega)
  have t6cj : Sr2lakat1Tab μ8 a6 (sr2lakat1NT φ) (sr2lakat1CrF φ numR) := sr2lakat1_tab_pres tn_cr' hff_cj (by omega) (by omega) (by omega)
  refine adn_set (x := 0) (z := ((a7 + sr2lakat1NT φ : ℕ) : ℤ)) (gv_addN (V _ _ 29 28 _ (by norm_num) hl_cj G28) (V _ _ 29 25 _ (by norm_num) hl_cj G25) (hwd _ (by omega))) (by simp [Expr.cost] <;> omega) ?_
  simp only [Function.update_self]
  exact ⟨rfl, t0cj, t1cj, t2cj, t3cj, t4cj, t5cj, t6cj, tn_cj', hfc_cj⟩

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
# Affine wTups prep, composition of the four groups (`ModSr2LayAffineKindRamTuAT3a`)

Prefix `sr2lakat3`. Agent AT3.

* `Sr2lakat3P` (params: group-1 record `g : Sr2lakat1GP` + `EDG CLS POOL nb OT FT OS FS pU qU pS qS qJ
  nE nV nJ`), derived addresses `RC RI PC PI PV PJ SB INV KI ER EN E9 SIGA TTA VOFA JOFA fin`
  (layout: group 1 from `A0`, then 2a from `RC = g.End`, 2b from `INV = SB+nT+1`, 2c from `SIGA = E9+9nE`),
  `sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ` (all lay fields filled).
* Local vector `p.L`/`p.G` (80 locals): args `0..30` = `g.args` (0..17: `H PB A0 REL WT WS NTb Z X labT labS
  UT US numR numJ nP tgtW srcW`) then `18 EDG, 19 CLS, 20 POOL, 21 nb, 22 OT, 23 FT, 24 OS, 25 FS,
  26 2^UT, 27 numR/tgtW+1, 28 2^US, 29 nP/srcW+1, 30 numJ/nP+1`; derived `31 nT, 32 NTb+1, 33..41 A1..A7
  (33 TR,35 SD,37 SN,38 TC,39 TZ,40 CR,41 CJ; 34 = NTb*WT, 36 = NTb*WS), 42 RC, 43 RI, 44 PC, 45 PI,
  46 PV, 47 nT+1, 48 PJ, 49 SB, 50 INV, 51..54 = 0..3, 55 nE, 56 KI, 57 ER, 58 EN, 59 E9, 60 = 9,
  61 9nE, 62 SIGA, 63 nT*nb, 64 TTA, 65 = 8, 66 8nT, 67 VOFA, 68 nV, 69 JOFA, 70 nJ, 71 CLS+2, 72 1+nb,
  73 CLS+1, 74 2^UT*(numR/tgtW+1), 75 Z*X, 76 2^US*(nP/srcW+1), 77..79 Z*X*labT.., K1`.
* `sr2lakat3Body x1 pa pb pc` : call group 1 (`.call x1 (range 18)`), `sr2lakat3Blk1` (sets 31..54),
  call 2a (`sr2lakat3IdxA`), `sr2lakat3Blk2` (sets 55..79), call 2b (`IdxB`), call 2c (`IdxC`), result
  `set 0 (v 69 +' v 70)` = `fin`. Call result locals 100..103 (junk).
  Tactic `gval` evaluates `p.G i`.

1. `sr2lakat3_meets` itself (file AT3b): chain with `sr2lakat1_gcall` (`Ends.callThen`): call 1 with
   `idx1`, Blk1, call 2a with `idxA`, Blk2, call 2b `idxB`, call 2c `idxC`, final set. Needs the remaining
   bookkeeping: the word-bound fact `hw` (every address-like local `<= fin <= PB <= space <= word`;
   `Z*X*labT`, `Z*X*labT*labS` bounds as per-value hypotheses; 2^UT*qU, 2^US*qS from the group-2c
   `hWV/hWJ` bounds), the frame facts between groups, and the memory-fact transfers listed in the AT2f docstring
   (group-1 tables -> `gRel gTR gSD gSN cR cJ`; `sr2lakat1_sd_of_tab` exists; similar `tr/sn_of_tab`, `labCR/labCJ`;
   2a post `TabDs` -> `vRC/TI/vPC/SI` via `sr2lake3_ds_*`; `tPsV c c 0 = vPS c`; `sr2lakat2_inv_sa`).
   Recommended statement style to keep the statement short: take per group a hypothesis
   `hGk : ∀ μ, MemFacts_k μ → Meets lim P pk (d+1) args μ T_k Post_k` (the group lemma with its
   arithmetic hyps applied, memory facts open), exactly as the group lemmas state them.
2. Interface facts for the caller (AT4b): (a) args needed beyond the prologue post: `EDG CLS POOL nb OT FT OS
   FS 2^UT numR/tgtW+1 2^US nP/srcW+1 numJ/nP+1` (div/pow2 values, computed by the prologue with `srDivNat`/
   `paPow2` calls, or ask AT3 to add the 5 calls); (b) LAYOUT CONFLICT: AT4 puts `A0 = H+48` but `EDG`
   lies above it (`TUP+3G+48 <= EDG`), while group 2b requires `EDG+1+5nE <= INV` and all written tables
   (`[A0, fin)`) must not overwrite `EDG`, `POOL`, the CLS table or REL: choose `A0 >= EDG+1+5nE`
   (and `A0 >= CLS+1+(1+nb)nT`, `A0 >= POOL+numJ`) and `fin <= PB`; REL must satisfy `RelEnd <= H`.
3. Time: closed form `sr2lakat3T = T1 + T2a + T2b + T2c + 1000` where `T1 = sr2lakat1GrpT`, `T2k = sr2lakat2Tot ..`
   (glue is `18+28+30+82 + 8 + 89 + 97 + 4 + ..` < 400).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-- The parameters of the composition. -/
structure Sr2lakat3P where
  g : Sr2lakat1GP
  EDG : ℕ
  CLS : ℕ
  POOL : ℕ
  nb : ℕ
  OT : ℕ
  FT : ℕ
  OS : ℕ
  FS : ℕ
  pU : ℕ
  qU : ℕ
  pS : ℕ
  qS : ℕ
  qJ : ℕ
  nE : ℕ
  nV : ℕ
  nJ : ℕ

namespace Sr2lakat3P

variable (p : Sr2lakat3P)

def RC : ℕ := p.g.End
def RI : ℕ := p.RC + p.g.NTb * p.g.WT
def PC : ℕ := p.RI + p.g.NTb * p.g.WT
def PI : ℕ := p.PC + p.g.NTb * p.g.WS
def PV : ℕ := p.PI + p.g.NTb * p.g.WS
def PJ : ℕ := p.PV + (p.g.nT + 1)
def SB : ℕ := p.PJ + (p.g.nT + 1)
def INV : ℕ := p.SB + (p.g.nT + 1)
def KI : ℕ := p.qJ * p.g.nP
def ER : ℕ := p.INV + p.KI
def EN : ℕ := p.ER + p.nE
def E9 : ℕ := p.EN + p.nE
def SIGA : ℕ := p.E9 + p.nE * 9
def TTA : ℕ := p.SIGA + p.g.nT * p.nb
def VOFA : ℕ := p.TTA + 8 * p.g.nT
def JOFA : ℕ := p.VOFA + p.nV
def fin : ℕ := p.JOFA + p.nJ

/-- The local variables: args `0..30`, derived `31..79`. -/
def L : List ℤ :=
  p.g.args ++ ([(p.EDG : ℤ), (p.CLS : ℤ), (p.POOL : ℤ), (p.nb : ℤ), (p.OT : ℤ), (p.FT : ℤ),
    (p.OS : ℤ), (p.FS : ℤ), (p.pU : ℤ), (p.qU : ℤ), (p.pS : ℤ), (p.qS : ℤ), (p.qJ : ℤ)] : List ℤ) ++
  ([(p.g.nT : ℤ), ((p.g.NTb + 1 : ℕ) : ℤ), (p.g.A1 : ℤ), ((p.g.NTb * p.g.WT : ℕ) : ℤ),
    (p.g.A2 : ℤ), ((p.g.NTb * p.g.WS : ℕ) : ℤ), (p.g.A3 : ℤ), (p.g.A4 : ℤ), (p.g.A5 : ℤ),
    (p.g.A6 : ℤ), (p.g.A7 : ℤ), (p.RC : ℤ), (p.RI : ℤ), (p.PC : ℤ), (p.PI : ℤ),
    (p.PV : ℤ), ((p.g.nT + 1 : ℕ) : ℤ), (p.PJ : ℤ), (p.SB : ℤ), (p.INV : ℤ)] : List ℤ) ++
  ([(0 : ℤ), 1, 2, 3, (p.nE : ℤ), (p.KI : ℤ), (p.ER : ℤ), (p.EN : ℤ), (p.E9 : ℤ), 9,
    ((p.nE * 9 : ℕ) : ℤ), (p.SIGA : ℤ), ((p.g.nT * p.nb : ℕ) : ℤ), (p.TTA : ℤ), 8,
    ((8 * p.g.nT : ℕ) : ℤ), (p.VOFA : ℤ), (p.nV : ℤ), (p.JOFA : ℤ), (p.nJ : ℤ),
    ((p.CLS + 2 : ℕ) : ℤ), ((1 + p.nb : ℕ) : ℤ), ((p.CLS + 1 : ℕ) : ℤ),
    ((p.pU * p.qU : ℕ) : ℤ), ((p.g.Z * p.g.X : ℕ) : ℤ),
    ((p.pS * p.qS : ℕ) : ℤ), ((p.g.Z * p.g.X * p.g.lT : ℕ) : ℤ),
    ((p.g.Z * p.g.X * p.g.lT * p.g.lS : ℕ) : ℤ),
    ((p.g.Z * p.g.X * p.g.lT * p.g.lS * p.g.lT : ℕ) : ℤ)] : List ℤ)

def G (i : ℕ) : ℤ := p.L.getD i 0

def args : List ℤ := (List.range 31).map p.G

end Sr2lakat3P

/-- Index lists of the calls. -/
def sr2lakat3IdxA : List ℕ :=
  [0, 1, 3, 33, 35, 37, 40, 41, 42, 43, 44, 45, 46, 48, 49, 34, 36, 47, 4, 5, 22, 23, 24, 25, 51, 52,
    53, 54]
def sr2lakat3IdxB : List ℕ :=
  [0, 1, 50, 56, 57, 58, 59, 55, 61, 20, 14, 15, 18, 53, 52, 38, 42, 43, 44, 45, 4, 11, 16, 13, 5,
    12, 17, 49, 41, 51]
def sr2lakat3IdxC : List ℕ :=
  [0, 1, 62, 63, 64, 66, 67, 68, 69, 70] ++ [71, 72, 21] ++
  [65, 51, 51, 52, 73, 72, 51, 51, 52, 40, 52, 51, 51, 52, 41, 52, 67, 51, 52, 46, 52, 69, 51, 52,
    48, 52, 62, 21, 51, 0, 51, 21, 51, 51, 0, 51, 51, 51, 52, 49, 52] ++
  [46, 31, 38, 39, 42, 43, 4, 11, 27, 74, 75, 9, 13, 51] ++
  [48, 31, 38, 39, 44, 45, 5, 12, 29, 76, 79, 10, 15, 50]


namespace Sr2lakat3P
variable (p : Sr2lakat3P)

theorem idx1 : (List.range 18).map p.G = p.g.args := rfl

theorem idxA : sr2lakat3IdxA.map p.G = sr2lakat2GaArgs p.g.H p.g.PB p.g.REL p.g.A1 p.g.A2 p.g.A3
    p.g.A6 p.g.A7 p.RC p.RI p.PC p.PI p.PV p.PJ p.SB p.g.NTb p.g.WT p.g.WS p.OT p.FT p.OS p.FS
    p.g.nT := rfl

end Sr2lakat3P


/-- The parameters at a layout. -/
noncomputable def sr2lakat3PP {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    (H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ : ℕ) : Sr2lakat3P where
  g := sr2lakat1GP φ H PB A0 REL numR numJ nP
  EDG := EDG
  CLS := CLS
  POOL := POOL
  nb := nb
  OT := lay.OT
  FT := lay.FT
  OS := lay.OS
  FS := lay.FS
  pU := 2 ^ lay.UT
  qU := numR / lay.tgtW + 1
  pS := 2 ^ lay.US
  qS := nP / lay.srcW + 1
  qJ := numJ / nP + 1
  nE := nE
  nV := nV
  nJ := nJ




/-! ## Step lemmas for the derived-local sets -/

section Steps

variable {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} {G : ℕ → ℤ} {j a b : ℕ}
  {s : Stmt} {Q : State → Prop} {T : ℕ}

theorem sr2lakat3_gadd (hinv : ∀ i < j, loc i = G i) (ha : a < j) (hb : b < j)
    (hv : G a + G b = G j) (hw : |G j| ≤ lim.word) (hT : 4 ≤ T)
    (h : ∀ loc' : ℕ → ℤ, (∀ i < j + 1, loc' i = G i) → Ends lim P d s ⟨loc', μ⟩ (T - 4) Q) :
    Ends lim P d (.set j (v a +' v b) ;; s) ⟨loc, μ⟩ T Q :=
  sr2lakat1_gset hinv (gv_cast (gv_add (gv_var (hinv a ha)) (gv_var (hinv b hb)) (by rw [hv]; exact hw)) hv)
    (by simp [Expr.cost]; omega) (fun loc' hl => by simpa [Expr.cost] using h loc' hl)

theorem sr2lakat3_gmul (hinv : ∀ i < j, loc i = G i) (ha : a < j) (hb : b < j)
    (hv : G a * G b = G j) (hw : |G j| ≤ lim.word) (hT : 4 ≤ T)
    (h : ∀ loc' : ℕ → ℤ, (∀ i < j + 1, loc' i = G i) → Ends lim P d s ⟨loc', μ⟩ (T - 4) Q) :
    Ends lim P d (.set j (v a *' v b) ;; s) ⟨loc, μ⟩ T Q :=
  sr2lakat1_gset hinv (gv_cast (gv_mul (gv_var (hinv a ha)) (gv_var (hinv b hb)) (by rw [hv]; exact hw)) hv)
    (by simp [Expr.cost]; omega) (fun loc' hl => by simpa [Expr.cost] using h loc' hl)

theorem sr2lakat3_gaddk (hinv : ∀ i < j, loc i = G i) (ha : a < j) {c : ℕ}
    (hv : G a + (c : ℤ) = G j) (hw : |G j| ≤ lim.word) (hc : (c : ℤ) ≤ lim.word) (hT : 4 ≤ T)
    (h : ∀ loc' : ℕ → ℤ, (∀ i < j + 1, loc' i = G i) → Ends lim P d s ⟨loc', μ⟩ (T - 4) Q) :
    Ends lim P d (.set j (v a +' k c) ;; s) ⟨loc, μ⟩ T Q :=
  sr2lakat1_gset hinv (gv_cast (gv_add (gv_var (hinv a ha)) (gv_const hc) (by rw [hv]; exact hw)) hv)
    (by simp [Expr.cost]; omega) (fun loc' hl => by simpa [Expr.cost] using h loc' hl)

theorem sr2lakat3_gk (hinv : ∀ i < j, loc i = G i) {c : ℕ} (hv : (c : ℤ) = G j)
    (hc : (c : ℤ) ≤ lim.word) (hT : 2 ≤ T)
    (h : ∀ loc' : ℕ → ℤ, (∀ i < j + 1, loc' i = G i) → Ends lim P d s ⟨loc', μ⟩ (T - 2) Q) :
    Ends lim P d (.set j (k c) ;; s) ⟨loc, μ⟩ T Q :=
  sr2lakat1_gset hinv (gv_cast (gv_const hc) hv)
    (by simp [Expr.cost]; omega) (fun loc' hl => by simpa [Expr.cost] using h loc' hl)

theorem sr2lakat3_gld (hinv : ∀ i < j, loc i = G i) {A : ℕ} (ha : a < j)
    (hA : A < lim.space) (hav : G a = (A : ℤ)) (hv : μ A = G j) (hT : 3 ≤ T)
    (h : ∀ loc' : ℕ → ℤ, (∀ i < j + 1, loc' i = G i) → Ends lim P d s ⟨loc', μ⟩ (T - 3) Q) :
    Ends lim P d (.set j (M (v a)) ;; s) ⟨loc, μ⟩ T Q :=
  sr2lakat1_gset hinv (gv_load (gv_var (show loc a = _ by rw [hinv a ha]; exact hav)) hA hv)
    (by simp [Expr.cost]; omega) (fun loc' hl => by simpa [Expr.cost] using h loc' hl)

theorem sr2lakat3_gld2 (hinv : ∀ i < j, loc i = G i) {A : ℕ} (ha : a < j) (hb : b < j)
    (hA : A < lim.space) (hav : G a + G b = (A : ℤ)) (hwA : |G a + G b| ≤ lim.word)
    (hv : μ A = G j) (hT : 5 ≤ T)
    (h : ∀ loc' : ℕ → ℤ, (∀ i < j + 1, loc' i = G i) → Ends lim P d s ⟨loc', μ⟩ (T - 5) Q) :
    Ends lim P d (.set j (M (v a +' v b)) ;; s) ⟨loc, μ⟩ T Q :=
  sr2lakat1_gset hinv (gv_load (gv_cast (gv_add (gv_var (hinv a ha)) (gv_var (hinv b hb)) hwA) hav) hA hv)
    (by simp [Expr.cost]; omega) (fun loc' hl => by simpa [Expr.cost] using h loc' hl)

end Steps

section StepsO

variable {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} {G : ℕ → ℤ} {j a b : ℕ}
  {s : Stmt} {Q : State → Prop} {T : ℕ}

private theorem sr2lakat3_tr {l : ℕ → ℤ} {c : ℕ}
    (h : Ends lim P d s ⟨l, μ⟩ T Q) : Ends lim P d s ⟨l, μ⟩ (T + c - c) Q :=
  (congrArg (fun t => Ends lim P d s ⟨l, μ⟩ t Q) (Nat.add_sub_cancel T c)).mpr h

private theorem sr2lakat3_oadd (hinv : ∀ i < j, loc i = G i) (ha : a < j) (hb : b < j)
    (hv : G a + G b = G j) (hw : |G j| ≤ lim.word)
    (h : ∀ loc' : ℕ → ℤ, (∀ i < j + 1, loc' i = G i) → Ends lim P d s ⟨loc', μ⟩ T Q) :
    Ends lim P d (.set j (v a +' v b) ;; s) ⟨loc, μ⟩ (T + 4) Q :=
  sr2lakat3_gadd hinv ha hb hv hw (Nat.le_add_left 4 T) fun l hl => sr2lakat3_tr (h l hl)

private theorem sr2lakat3_omul (hinv : ∀ i < j, loc i = G i) (ha : a < j) (hb : b < j)
    (hv : G a * G b = G j) (hw : |G j| ≤ lim.word)
    (h : ∀ loc' : ℕ → ℤ, (∀ i < j + 1, loc' i = G i) → Ends lim P d s ⟨loc', μ⟩ T Q) :
    Ends lim P d (.set j (v a *' v b) ;; s) ⟨loc, μ⟩ (T + 4) Q :=
  sr2lakat3_gmul hinv ha hb hv hw (Nat.le_add_left 4 T) fun l hl => sr2lakat3_tr (h l hl)

private theorem sr2lakat3_oaddk (hinv : ∀ i < j, loc i = G i) (ha : a < j) {c : ℕ}
    (hv : G a + (c : ℤ) = G j) (hw : |G j| ≤ lim.word) (hc : (c : ℤ) ≤ lim.word)
    (h : ∀ loc' : ℕ → ℤ, (∀ i < j + 1, loc' i = G i) → Ends lim P d s ⟨loc', μ⟩ T Q) :
    Ends lim P d (.set j (v a +' k c) ;; s) ⟨loc, μ⟩ (T + 4) Q :=
  sr2lakat3_gaddk hinv ha hv hw hc (Nat.le_add_left 4 T) fun l hl => sr2lakat3_tr (h l hl)

private theorem sr2lakat3_ok (hinv : ∀ i < j, loc i = G i) {c : ℕ} (hv : (c : ℤ) = G j)
    (hc : (c : ℤ) ≤ lim.word)
    (h : ∀ loc' : ℕ → ℤ, (∀ i < j + 1, loc' i = G i) → Ends lim P d s ⟨loc', μ⟩ T Q) :
    Ends lim P d (.set j (k c) ;; s) ⟨loc, μ⟩ (T + 2) Q :=
  sr2lakat3_gk hinv hv hc (Nat.le_add_left 2 T) fun l hl => sr2lakat3_tr (h l hl)

private theorem sr2lakat3_old (hinv : ∀ i < j, loc i = G i) {A : ℕ} (ha : a < j)
    (hA : A < lim.space) (hav : G a = (A : ℤ)) (hv : μ A = G j)
    (h : ∀ loc' : ℕ → ℤ, (∀ i < j + 1, loc' i = G i) → Ends lim P d s ⟨loc', μ⟩ T Q) :
    Ends lim P d (.set j (M (v a)) ;; s) ⟨loc, μ⟩ (T + 3) Q :=
  sr2lakat3_gld hinv ha hA hav hv (Nat.le_add_left 3 T) fun l hl => sr2lakat3_tr (h l hl)

private theorem sr2lakat3_old2 (hinv : ∀ i < j, loc i = G i) {A : ℕ} (ha : a < j) (hb : b < j)
    (hA : A < lim.space) (hav : G a + G b = (A : ℤ)) (hwA : |G a + G b| ≤ lim.word)
    (hv : μ A = G j)
    (h : ∀ loc' : ℕ → ℤ, (∀ i < j + 1, loc' i = G i) → Ends lim P d s ⟨loc', μ⟩ T Q) :
    Ends lim P d (.set j (M (v a +' v b)) ;; s) ⟨loc, μ⟩ (T + 5) Q :=
  sr2lakat3_gld2 hinv ha hb hA hav hwA hv (Nat.le_add_left 5 T) fun l hl => sr2lakat3_tr (h l hl)

private theorem sr2lakat3_aw {x : ℕ} (h : ((x : ℕ) : ℤ) ≤ lim.word) :
    |((x : ℕ) : ℤ)| ≤ lim.word := by
  rw [abs_of_nonneg (Int.natCast_nonneg x)]; exact h

private theorem sr2lakat3_fin {T c : ℕ} (hT : c ≤ T) {S : Stmt} {σ : State}
    (h : Ends lim P d S σ (T - c + c) Q) : Ends lim P d S σ T Q :=
  (congrArg (fun t => Ends lim P d S σ t Q) (Nat.sub_add_cancel hT)).mp h

end StepsO


/-! ## The body -/

/-- Derived locals `31 .. 54` (after group 1). -/
def sr2lakat3Blk1 (s : Stmt) : Stmt :=
  .set 31 (M (v 2 +' v 6)) ;; .set 32 (v 6 +' k 1) ;; .set 33 (v 2 +' v 32) ;;
  .set 34 (v 6 *' v 4) ;; .set 35 (v 33 +' v 34) ;; .set 36 (v 6 *' v 5) ;;
  .set 37 (v 35 +' v 36) ;; .set 38 (v 37 +' v 36) ;; .set 39 (v 38 +' v 31) ;;
  .set 40 (v 39 +' v 31) ;; .set 41 (v 40 +' v 31) ;; .set 42 (v 41 +' v 31) ;;
  .set 43 (v 42 +' v 34) ;; .set 44 (v 43 +' v 34) ;; .set 45 (v 44 +' v 36) ;;
  .set 46 (v 45 +' v 36) ;; .set 47 (v 31 +' k 1) ;; .set 48 (v 46 +' v 47) ;;
  .set 49 (v 48 +' v 47) ;; .set 50 (v 49 +' v 47) ;; .set 51 (k 0) ;; .set 52 (k 1) ;;
  .set 53 (k 2) ;; .set 54 (k 3) ;; s

/-- Derived locals `55 .. 79` (after group 2a). -/
def sr2lakat3Blk2 (s : Stmt) : Stmt :=
  .set 55 (M (v 18)) ;; .set 56 (v 30 *' v 15) ;; .set 57 (v 50 +' v 56) ;;
  .set 58 (v 57 +' v 55) ;; .set 59 (v 58 +' v 55) ;; .set 60 (k 9) ;; .set 61 (v 55 *' v 60) ;;
  .set 62 (v 59 +' v 61) ;; .set 63 (v 31 *' v 21) ;; .set 64 (v 62 +' v 63) ;; .set 65 (k 8) ;;
  .set 66 (v 65 *' v 31) ;; .set 67 (v 64 +' v 66) ;; .set 68 (M (v 46 +' v 31)) ;;
  .set 69 (v 67 +' v 68) ;; .set 70 (M (v 48 +' v 31)) ;; .set 71 (v 19 +' v 53) ;;
  .set 72 (v 52 +' v 21) ;; .set 73 (v 19 +' v 52) ;; .set 74 (v 26 *' v 27) ;;
  .set 75 (v 7 *' v 8) ;; .set 76 (v 28 *' v 29) ;; .set 77 (v 75 *' v 9) ;;
  .set 78 (v 77 *' v 10) ;; .set 79 (v 78 *' v 9) ;; s

/-- The composition body: group 1 at `x1`, groups 2a, 2b, 2c at `pa pb pc`. Result: the end. -/
def sr2lakat3Body (x1 pa pb pc : ℕ) : Stmt :=
  .call x1 ((List.range 18).map v) 100 ;;
  sr2lakat3Blk1 (.call pa (sr2lakat3IdxA.map v) 101 ;;
    sr2lakat3Blk2 (.call pb (sr2lakat3IdxB.map v) 102 ;;
      .call pc (sr2lakat3IdxC.map v) 103 ;; .set 0 (v 69 +' v 70)))

/-- Evaluate a local value. -/
macro "gval" : tactic => `(tactic| (simp [Sr2lakat3P.G, Sr2lakat3P.L, Sr2lakat1GP.args, Sr2lakat1GP.G,
  Sr2lakat1GP.A1, Sr2lakat1GP.A2, Sr2lakat1GP.A3, Sr2lakat1GP.A4, Sr2lakat1GP.A5, Sr2lakat1GP.A6,
  Sr2lakat1GP.A7, Sr2lakat1GP.End, Sr2lakat3P.RC, Sr2lakat3P.RI, Sr2lakat3P.PC, Sr2lakat3P.PI,
  Sr2lakat3P.PV, Sr2lakat3P.PJ, Sr2lakat3P.SB, Sr2lakat3P.INV, Sr2lakat3P.ER, Sr2lakat3P.EN,
  Sr2lakat3P.E9, Sr2lakat3P.SIGA, Sr2lakat3P.TTA, Sr2lakat3P.VOFA, Sr2lakat3P.JOFA, Sr2lakat3P.KI] <;>
  (try push_cast) <;> (try ring)))

theorem sr2lakat3_blk1 {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} (p : Sr2lakat3P)
    {s : Stmt} {Q : State → Prop} {T : ℕ}
    (hinv : ∀ i < 31, loc i = p.G i)
    (hw : ∀ i, 31 ≤ i → i < 80 → |p.G i| ≤ lim.word)
    (hAd : p.g.A0 + p.g.NTb < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (h3 : 3 ≤ lim.space)
    (hld : μ (p.g.A0 + p.g.NTb) = (p.g.nT : ℤ)) (hT : 89 ≤ T)
    (h : ∀ loc' : ℕ → ℤ, (∀ i < 55, loc' i = p.G i) → Ends lim P d s ⟨loc', μ⟩ (T - 89) Q) :
    Ends lim P d (sr2lakat3Blk1 s) ⟨loc, μ⟩ T Q := by
  unfold sr2lakat3Blk1
  have hk : ∀ c : ℕ, c ≤ 3 → ((c : ℕ) : ℤ) ≤ lim.word := fun c hc =>
    le_trans (Int.ofNat_le.2 (Nat.le_trans hc h3)) hsw
  refine sr2lakat3_fin hT ?_
  refine sr2lakat3_old2 hinv (a := 2) (b := 6) (by decide) (by decide) hAd rfl
    (sr2lakat3_aw (x := p.g.A0 + p.g.NTb) (le_trans (Int.ofNat_le.2 hAd.le) hsw)) hld
    fun loc31 h31 => ?_
  refine sr2lakat3_oaddk h31 (a := 6) (by decide) (c := 1) rfl (hw 32 (by decide) (by decide)) (hk 1 (by decide)) fun loc32 h32 => ?_
  refine sr2lakat3_oadd h32 (a := 2) (b := 32) (by decide) (by decide) rfl (hw 33 (by decide) (by decide)) fun loc33 h33 => ?_
  refine sr2lakat3_omul h33 (a := 6) (b := 4) (by decide) (by decide) rfl (hw 34 (by decide) (by decide)) fun loc34 h34 => ?_
  refine sr2lakat3_oadd h34 (a := 33) (b := 34) (by decide) (by decide) rfl (hw 35 (by decide) (by decide)) fun loc35 h35 => ?_
  refine sr2lakat3_omul h35 (a := 6) (b := 5) (by decide) (by decide) rfl (hw 36 (by decide) (by decide)) fun loc36 h36 => ?_
  refine sr2lakat3_oadd h36 (a := 35) (b := 36) (by decide) (by decide) rfl (hw 37 (by decide) (by decide)) fun loc37 h37 => ?_
  refine sr2lakat3_oadd h37 (a := 37) (b := 36) (by decide) (by decide) rfl (hw 38 (by decide) (by decide)) fun loc38 h38 => ?_
  refine sr2lakat3_oadd h38 (a := 38) (b := 31) (by decide) (by decide) rfl (hw 39 (by decide) (by decide)) fun loc39 h39 => ?_
  refine sr2lakat3_oadd h39 (a := 39) (b := 31) (by decide) (by decide) rfl (hw 40 (by decide) (by decide)) fun loc40 h40 => ?_
  refine sr2lakat3_oadd h40 (a := 40) (b := 31) (by decide) (by decide) rfl (hw 41 (by decide) (by decide)) fun loc41 h41 => ?_
  refine sr2lakat3_oadd h41 (a := 41) (b := 31) (by decide) (by decide) rfl (hw 42 (by decide) (by decide)) fun loc42 h42 => ?_
  refine sr2lakat3_oadd h42 (a := 42) (b := 34) (by decide) (by decide) rfl (hw 43 (by decide) (by decide)) fun loc43 h43 => ?_
  refine sr2lakat3_oadd h43 (a := 43) (b := 34) (by decide) (by decide) rfl (hw 44 (by decide) (by decide)) fun loc44 h44 => ?_
  refine sr2lakat3_oadd h44 (a := 44) (b := 36) (by decide) (by decide) rfl (hw 45 (by decide) (by decide)) fun loc45 h45 => ?_
  refine sr2lakat3_oadd h45 (a := 45) (b := 36) (by decide) (by decide) rfl (hw 46 (by decide) (by decide)) fun loc46 h46 => ?_
  refine sr2lakat3_oaddk h46 (a := 31) (by decide) (c := 1) rfl (hw 47 (by decide) (by decide)) (hk 1 (by decide)) fun loc47 h47 => ?_
  refine sr2lakat3_oadd h47 (a := 46) (b := 47) (by decide) (by decide) rfl (hw 48 (by decide) (by decide)) fun loc48 h48 => ?_
  refine sr2lakat3_oadd h48 (a := 48) (b := 47) (by decide) (by decide) rfl (hw 49 (by decide) (by decide)) fun loc49 h49 => ?_
  refine sr2lakat3_oadd h49 (a := 49) (b := 47) (by decide) (by decide) rfl (hw 50 (by decide) (by decide)) fun loc50 h50 => ?_
  refine sr2lakat3_ok h50 (c := 0) rfl (hk 0 (by decide)) fun loc51 h51 => ?_
  refine sr2lakat3_ok h51 (c := 1) rfl (hk 1 (by decide)) fun loc52 h52 => ?_
  refine sr2lakat3_ok h52 (c := 2) rfl (hk 2 (by decide)) fun loc53 h53 => ?_
  refine sr2lakat3_ok h53 (c := 3) rfl (hk 3 (by decide)) fun loc54 h54 => ?_
  exact h loc54 h54

theorem sr2lakat3_blk2 {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} (p : Sr2lakat3P)
    {s : Stmt} {Q : State → Prop} {T : ℕ}
    (hinv : ∀ i < 55, loc i = p.G i)
    (hw : ∀ i, 55 ≤ i → i < 80 → |p.G i| ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h3 : 9 ≤ lim.space)
    (hEDG : p.EDG < lim.space) (hnE : μ p.EDG = (p.nE : ℤ))
    (hAV : p.PV + p.g.nT < lim.space) (hnV : μ (p.PV + p.g.nT) = (p.nV : ℤ))
    (hAJ : p.PJ + p.g.nT < lim.space) (hnJ : μ (p.PJ + p.g.nT) = (p.nJ : ℤ))
    (hwV : ((p.PV + p.g.nT : ℕ) : ℤ) ≤ lim.word) (hwJ : ((p.PJ + p.g.nT : ℕ) : ℤ) ≤ lim.word)
    (hT : 97 ≤ T)
    (h : ∀ loc' : ℕ → ℤ, (∀ i < 80, loc' i = p.G i) → Ends lim P d s ⟨loc', μ⟩ (T - 97) Q) :
    Ends lim P d (sr2lakat3Blk2 s) ⟨loc, μ⟩ T Q := by
  unfold sr2lakat3Blk2
  have hk : ∀ c : ℕ, c ≤ 9 → ((c : ℕ) : ℤ) ≤ lim.word := fun c hc =>
    le_trans (Int.ofNat_le.2 (Nat.le_trans hc h3)) hsw
  refine sr2lakat3_fin hT ?_
  refine sr2lakat3_old hinv (a := 18) (by decide) hEDG rfl hnE fun loc55 h55 => ?_
  refine sr2lakat3_omul h55 (a := 30) (b := 15) (by decide) (by decide) rfl (hw 56 (by decide) (by decide)) fun loc56 h56 => ?_
  refine sr2lakat3_oadd h56 (a := 50) (b := 56) (by decide) (by decide) rfl (hw 57 (by decide) (by decide)) fun loc57 h57 => ?_
  refine sr2lakat3_oadd h57 (a := 57) (b := 55) (by decide) (by decide) rfl (hw 58 (by decide) (by decide)) fun loc58 h58 => ?_
  refine sr2lakat3_oadd h58 (a := 58) (b := 55) (by decide) (by decide) rfl (hw 59 (by decide) (by decide)) fun loc59 h59 => ?_
  refine sr2lakat3_ok h59 (c := 9) rfl (hk 9 (by decide)) fun loc60 h60 => ?_
  refine sr2lakat3_omul h60 (a := 55) (b := 60) (by decide) (by decide) rfl (hw 61 (by decide) (by decide)) fun loc61 h61 => ?_
  refine sr2lakat3_oadd h61 (a := 59) (b := 61) (by decide) (by decide) rfl (hw 62 (by decide) (by decide)) fun loc62 h62 => ?_
  refine sr2lakat3_omul h62 (a := 31) (b := 21) (by decide) (by decide) rfl (hw 63 (by decide) (by decide)) fun loc63 h63 => ?_
  refine sr2lakat3_oadd h63 (a := 62) (b := 63) (by decide) (by decide) rfl (hw 64 (by decide) (by decide)) fun loc64 h64 => ?_
  refine sr2lakat3_ok h64 (c := 8) rfl (hk 8 (by decide)) fun loc65 h65 => ?_
  refine sr2lakat3_omul h65 (a := 65) (b := 31) (by decide) (by decide) rfl (hw 66 (by decide) (by decide)) fun loc66 h66 => ?_
  refine sr2lakat3_oadd h66 (a := 64) (b := 66) (by decide) (by decide) rfl (hw 67 (by decide) (by decide)) fun loc67 h67 => ?_
  refine sr2lakat3_old2 h67 (a := 46) (b := 31) (by decide) (by decide) hAV rfl (sr2lakat3_aw (x := p.PV + p.g.nT) hwV) hnV fun loc68 h68 => ?_
  refine sr2lakat3_oadd h68 (a := 67) (b := 68) (by decide) (by decide) rfl (hw 69 (by decide) (by decide)) fun loc69 h69 => ?_
  refine sr2lakat3_old2 h69 (a := 48) (b := 31) (by decide) (by decide) hAJ rfl (sr2lakat3_aw (x := p.PJ + p.g.nT) hwJ) hnJ fun loc70 h70 => ?_
  refine sr2lakat3_oadd h70 (a := 19) (b := 53) (by decide) (by decide) rfl (hw 71 (by decide) (by decide)) fun loc71 h71 => ?_
  refine sr2lakat3_oadd h71 (a := 52) (b := 21) (by decide) (by decide) rfl (hw 72 (by decide) (by decide)) fun loc72 h72 => ?_
  refine sr2lakat3_oadd h72 (a := 19) (b := 52) (by decide) (by decide) rfl (hw 73 (by decide) (by decide)) fun loc73 h73 => ?_
  refine sr2lakat3_omul h73 (a := 26) (b := 27) (by decide) (by decide) rfl (hw 74 (by decide) (by decide)) fun loc74 h74 => ?_
  refine sr2lakat3_omul h74 (a := 7) (b := 8) (by decide) (by decide) rfl (hw 75 (by decide) (by decide)) fun loc75 h75 => ?_
  refine sr2lakat3_omul h75 (a := 28) (b := 29) (by decide) (by decide) rfl (hw 76 (by decide) (by decide)) fun loc76 h76 => ?_
  refine sr2lakat3_omul h76 (a := 75) (b := 9) (by decide) (by decide) rfl (hw 77 (by decide) (by decide)) fun loc77 h77 => ?_
  refine sr2lakat3_omul h77 (a := 77) (b := 10) (by decide) (by decide) rfl (hw 78 (by decide) (by decide)) fun loc78 h78 => ?_
  refine sr2lakat3_omul h78 (a := 78) (b := 9) (by decide) (by decide) rfl (hw 79 (by decide) (by decide)) fun loc79 h79 => ?_
  exact h loc79 h79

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
# Affine wTups prep, composition of the four groups, the chain (`ModSr2LayAffineKindRamTuAT3b`)

Prefix `sr2lakat3`. Agent AT3b.

* `sr2lakat3_hw p ...`: every derived local `31..79` satisfies `|p.G i| <= word` from `fin <= word`, `9 <= word`
  and per-value hyps (`CLS+2`, `CLS+1`, `1+nb`, `pU*qU`, `Z*X`, `pS*qS`, `Z*X*lT`, `Z*X*lT*lS`, `Z*X*lT*lS*lT`).
* **`sr2lakat3_chain`** (generic `p : Sr2lakat3P`): `Meets lim P pg d p.args μ0 (T1+Ta+Tb+Tc+1000)
  (sr2lakat3Post p R1 Ra Rb Rc)` where `Post r μ' := r = fin ∧ ∃ r1 μ1 r2 μ2 r3 μ3 r4, R1 r1 μ1 ∧ Ra μ1 r2 μ2 ∧
  Rb μ2 r3 μ3 ∧ Rc μ3 r4 μ'`. Hyps: body at `pg`; `d < depth`; `space <= word`; `9 <= space`; `fin <= PB <= space`;
  `EDG < space`; the word hyps above; `hR1 : R1 r μ1 -> μ1 (A0+NTb) = nT ∧ μ1 EDG = nE`;
  `hRa : μ1 EDG = nE -> Ra μ1 r μ2 -> μ2 EDG = nE ∧ μ2 (PV+nT) = nV ∧ μ2 (PJ+nT) = nJ`; and the four group
  `Meets` hypotheses `hG1 hGa hGb hGc` (each at the memory the previous group left, with args
  `(List.range 18).map p.G`, `sr2lakat3IdxA/B/C.map p.G`, which `Sr2lakat3P.idxA`, `sr2lakat3_idxB/_idxC` identify).
  Frame/memory reasoning is entirely in the instantiation of `R1 Ra Rb Rc` (not in the chain).
* AT3c: **`sr2lakat3_ga_of_g1`** (R1 = `sr2lakat1GrpR`; supplies `hGa` with concrete `Ra := sr2lakat3RaPost ..`,
  data `sr2lake4Rel φ`, `sr2lake3TRv φ`, `DSt`, `SNv`, `lab.cR/cJ` of `sr2lagLab φ π v₀ j₀`); also `sr2lakat3_tab_div`.

* AT3d: **`sr2lakat3_gb_of_g1a`** (supplies `hGb`; `D = sr2lakat3D φ π v₀ j₀ ed` via `hD`, extra hyps
  `hpool0 hed0` (initial memory EDG/POOL tables), `hEDA : EDG+1+5nE <= A0`, `hPOA : POOL+numJ <= A0`; gb arithmetic
  hyps pass through), `sr2lakat3D`.
* AT3e: **`sr2lakat3_gc_of_g1ab`** (supplies `hGc`; post of 2b is `sr2lakat3RbPost D ..`; extra hyps `hpop0 hsg0`
  (CLS table at the initial memory), `hCLSA : CLS+1+(1+nb)*Toff <= A0`, layout equations incl. `SIGA = E9 + nE*9`; the
  gc arithmetic hyps pass through; `sb := tPsV cR cJ 1`), `sr2lakat3RbPost`, `sr2lakat3_ps00`.
* AT3f: **`sr2lakat3_meets`** for `p := sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ`: time
  `T1+Ta+Tb+Tc+1000`, post `sr2lakat3Post p (GrpR ..) (RaPost ..) (RbPost ..) Rc`; hyps: `hG1`, and per group
  `hGa hGb hGc` = the group `Meets` with explicit args at the posts of the earlier groups (so the caller applies
  `sr2lakat3_ga_of_g1` / `_gb_of_g1a` / `_gc_of_g1ab` inside `fun μ1 r1 hr => ..`; `Rc` abstract = gc post), plus
  `hnVe : nV = vPS cR nT`, `hnJe`, EDG initial fact `hEDG0 : μ0 EDG = nE`, `EDG < H ∨ H+41 <= EDG`, `EDG < A0`,
  the word bounds (`CLS+2`, `1+nb`, `2^UT*(numR/tgtW+1)`, `17^dZ*17^dX`, `2^US*(nP/srcW+1)`, `Z*X*labT`, `..*labS`, `..*labT`),
  `fin <= PB <= space`, `9 <= space`, `d < depth`.

1. Final wiring (caller/AT4b): instantiate `hGa hGb hGc` of `sr2lakat3_meets` with the three transfer lemmas (each needs its
   arithmetic hyps: bounds `BD BV BJ BS`, `Bu Bi K B ..`, word bounds, space bounds `PB + ..D <= space`; with the
   group-lemma `Meets` args converted by `sr2lakat3_meets_idxA` (AT3f) resp. `sr2lakat3_idxB/_idxC` (AT3a): the `hGb`
   hyp is stated with `sr2lakat3IdxB.map p.G`, rewrite by `sr2lakat3_idxB` before `exact`).
   The Post of 2c (`Rc`) is the lambda in `sr2lakat2_gc_meets` (sb := tPsV cR cJ 1 as in AT3e's conclusion).
2. Layout (main decision): `A0 = PARB+np+8`, `PB = A0 + Tb`; the layout hyps are plain hypotheses in the lemmas.
3.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lakat3_frame_args (p : Sr2lakat3P) : ∀ i < 31, frame p.args i = p.G i := by
  intro i hi
  simp [frame, Sr2lakat3P.args, List.getD_eq_getElem?_getD, hi]

macro "unfold_fin" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [Sr2lakat3P.fin, Sr2lakat3P.JOFA, Sr2lakat3P.VOFA,
  Sr2lakat3P.TTA, Sr2lakat3P.SIGA, Sr2lakat3P.E9, Sr2lakat3P.EN, Sr2lakat3P.ER, Sr2lakat3P.INV,
  Sr2lakat3P.KI, Sr2lakat3P.SB, Sr2lakat3P.PJ, Sr2lakat3P.PV, Sr2lakat3P.PI, Sr2lakat3P.PC,
  Sr2lakat3P.RI, Sr2lakat3P.RC, Sr2lakat1GP.End, Sr2lakat1GP.A7, Sr2lakat1GP.A6, Sr2lakat1GP.A5,
  Sr2lakat1GP.A4, Sr2lakat1GP.A3, Sr2lakat1GP.A2, Sr2lakat1GP.A1] $[$loc]?)

/-- The word bounds of all derived locals `31 .. 79`. -/
theorem sr2lakat3_hw {lim : Limits} (p : Sr2lakat3P) (hfw : (p.fin : ℤ) ≤ lim.word)
    (h9 : (9 : ℤ) ≤ lim.word)
    (hC2 : ((p.CLS + 2 : ℕ) : ℤ) ≤ lim.word) (hC1 : ((p.CLS + 1 : ℕ) : ℤ) ≤ lim.word)
    (hnb : ((1 + p.nb : ℕ) : ℤ) ≤ lim.word) (hU : ((p.pU * p.qU : ℕ) : ℤ) ≤ lim.word)
    (hZX : ((p.g.Z * p.g.X : ℕ) : ℤ) ≤ lim.word) (hS : ((p.pS * p.qS : ℕ) : ℤ) ≤ lim.word)
    (hZ1 : ((p.g.Z * p.g.X * p.g.lT : ℕ) : ℤ) ≤ lim.word)
    (hZ2 : ((p.g.Z * p.g.X * p.g.lT * p.g.lS : ℕ) : ℤ) ≤ lim.word)
    (hZ3 : ((p.g.Z * p.g.X * p.g.lT * p.g.lS * p.g.lT : ℕ) : ℤ) ≤ lim.word) :
    ∀ i, 31 ≤ i → i < 80 → |p.G i| ≤ lim.word := by
  have hfn : ∀ n : ℕ, n ≤ p.fin → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn) hfw
  intro i h1 h2
  interval_cases i
  · have e : p.G 31 = ((p.g.nT : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 32 = ((p.g.NTb + 1 : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 33 = ((p.g.A1 : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 34 = ((p.g.NTb * p.g.WT : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 35 = ((p.g.A2 : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 36 = ((p.g.NTb * p.g.WS : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 37 = ((p.g.A3 : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 38 = ((p.g.A4 : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 39 = ((p.g.A5 : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 40 = ((p.g.A6 : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 41 = ((p.g.A7 : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 42 = ((p.RC : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 43 = ((p.RI : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 44 = ((p.PC : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 45 = ((p.PI : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 46 = ((p.PV : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 47 = ((p.g.nT + 1 : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 48 = ((p.PJ : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 49 = ((p.SB : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 50 = ((p.INV : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 51 = (0 : ℤ) := rfl
    rw [e, abs_of_nonneg (by norm_num)]; linarith
  · have e : p.G 52 = (1 : ℤ) := rfl
    rw [e, abs_of_nonneg (by norm_num)]; linarith
  · have e : p.G 53 = (2 : ℤ) := rfl
    rw [e, abs_of_nonneg (by norm_num)]; linarith
  · have e : p.G 54 = (3 : ℤ) := rfl
    rw [e, abs_of_nonneg (by norm_num)]; linarith
  · have e : p.G 55 = ((p.nE : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 56 = ((p.KI : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 57 = ((p.ER : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 58 = ((p.EN : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 59 = ((p.E9 : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 60 = (9 : ℤ) := rfl
    rw [e, abs_of_nonneg (by norm_num)]; linarith
  · have e : p.G 61 = ((p.nE * 9 : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 62 = ((p.SIGA : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 63 = ((p.g.nT * p.nb : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 64 = ((p.TTA : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 65 = (8 : ℤ) := rfl
    rw [e, abs_of_nonneg (by norm_num)]; linarith
  · have e : p.G 66 = ((8 * p.g.nT : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 67 = ((p.VOFA : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 68 = ((p.nV : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 69 = ((p.JOFA : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 70 = ((p.nJ : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]
    exact hfn _ (by unfold_fin; omega)
  · have e : p.G 71 = ((p.CLS + 2 : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]; exact hC2
  · have e : p.G 72 = ((1 + p.nb : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]; exact hnb
  · have e : p.G 73 = ((p.CLS + 1 : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]; exact hC1
  · have e : p.G 74 = ((p.pU * p.qU : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]; exact hU
  · have e : p.G 75 = ((p.g.Z * p.g.X : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]; exact hZX
  · have e : p.G 76 = ((p.pS * p.qS : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]; exact hS
  · have e : p.G 77 = ((p.g.Z * p.g.X * p.g.lT : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]; exact hZ1
  · have e : p.G 78 = ((p.g.Z * p.g.X * p.g.lT * p.g.lS : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]; exact hZ2
  · have e : p.G 79 = ((p.g.Z * p.g.X * p.g.lT * p.g.lS * p.g.lT : ℕ) : ℤ) := rfl
    rw [e, abs_of_nonneg (by positivity)]; exact hZ3


/-- The post of the chain: the result is the end, and the four group posts hold in turn. -/
def sr2lakat3Post (p : Sr2lakat3P) (R1 : ℤ → (ℕ → ℤ) → Prop)
    (Ra Rb Rc : (ℕ → ℤ) → ℤ → (ℕ → ℤ) → Prop) : ℤ → (ℕ → ℤ) → Prop :=
  fun r μ' => r = (p.fin : ℤ) ∧ ∃ (r1 : ℤ) (μ1 : ℕ → ℤ) (r2 : ℤ) (μ2 : ℕ → ℤ) (r3 : ℤ)
    (μ3 : ℕ → ℤ) (r4 : ℤ), R1 r1 μ1 ∧ Ra μ1 r2 μ2 ∧ Rb μ2 r3 μ3 ∧ Rc μ3 r4 μ'

theorem sr2lakat3_G69 (p : Sr2lakat3P) : p.G 69 + p.G 70 = (p.fin : ℤ) := by
  have e1 : p.G 69 = (p.JOFA : ℤ) := rfl
  have e2 : p.G 70 = (p.nJ : ℤ) := rfl
  rw [e1, e2]; unfold Sr2lakat3P.fin; push_cast; ring

set_option maxHeartbeats 4000000 in
/-- **The chain**: groups 1, 2a, 2b, 2c in sequence with the derived-local blocks between them.
The group lemmas enter as hypotheses `hG1 hGa hGb hGc` (each at the memory the previous group left),
the blocks need the loads `hR1` (`nT`, `nE`) and `hRa` (`nE`, `nV`, `nJ`). -/
theorem sr2lakat3_chain {lim : Limits} {P : Program} {pg d x1 pa pb pc : ℕ}
    (hpg : P[pg]? = some (sr2lakat3Body x1 pa pb pc)) (p : Sr2lakat3P) {μ0 : ℕ → ℤ}
    {T1 Ta Tb Tc : ℕ} {R1 : ℤ → (ℕ → ℤ) → Prop}
    {Ra Rb Rc : (ℕ → ℤ) → ℤ → (ℕ → ℤ) → Prop}
    (hd : d < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word) (h9 : 9 ≤ lim.space)
    (hfin : p.fin ≤ p.g.PB) (hPB : p.g.PB ≤ lim.space) (hEDG : p.EDG < lim.space)
    (hC2 : ((p.CLS + 2 : ℕ) : ℤ) ≤ lim.word)
    (hnb : ((1 + p.nb : ℕ) : ℤ) ≤ lim.word) (hU : ((p.pU * p.qU : ℕ) : ℤ) ≤ lim.word)
    (hZX : ((p.g.Z * p.g.X : ℕ) : ℤ) ≤ lim.word) (hS : ((p.pS * p.qS : ℕ) : ℤ) ≤ lim.word)
    (hZ1 : ((p.g.Z * p.g.X * p.g.lT : ℕ) : ℤ) ≤ lim.word)
    (hZ2 : ((p.g.Z * p.g.X * p.g.lT * p.g.lS : ℕ) : ℤ) ≤ lim.word)
    (hZ3 : ((p.g.Z * p.g.X * p.g.lT * p.g.lS * p.g.lT : ℕ) : ℤ) ≤ lim.word)
    (hR1 : ∀ r μ1, R1 r μ1 → μ1 (p.g.A0 + p.g.NTb) = (p.g.nT : ℤ) ∧ μ1 p.EDG = (p.nE : ℤ))
    (hRa : ∀ μ1 r μ2, μ1 p.EDG = (p.nE : ℤ) → Ra μ1 r μ2 → μ2 p.EDG = (p.nE : ℤ) ∧
      μ2 (p.PV + p.g.nT) = (p.nV : ℤ) ∧ μ2 (p.PJ + p.g.nT) = (p.nJ : ℤ))
    (hG1 : Meets lim P x1 (d + 1) ((List.range 18).map p.G) μ0 T1 R1)
    (hGa : ∀ μ1 r1, R1 r1 μ1 →
      Meets lim P pa (d + 1) (sr2lakat3IdxA.map p.G) μ1 Ta (Ra μ1))
    (hGb : ∀ μ1 r1 μ2 r2, R1 r1 μ1 → Ra μ1 r2 μ2 →
      Meets lim P pb (d + 1) (sr2lakat3IdxB.map p.G) μ2 Tb (Rb μ2))
    (hGc : ∀ μ1 r1 μ2 r2 μ3 r3, R1 r1 μ1 → Ra μ1 r2 μ2 → Rb μ2 r3 μ3 →
      Meets lim P pc (d + 1) (sr2lakat3IdxC.map p.G) μ3 Tc (Rc μ3)) :
    Meets lim P pg d p.args μ0 (T1 + Ta + Tb + Tc + 1000) (sr2lakat3Post p R1 Ra Rb Rc) := by
  have hspw : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hsw
  have hfw : (p.fin : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hfin.trans hPB) hsw
  have h9w : (9 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h9) hsw
  have hC1 : ((p.CLS + 1 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.le_succ _) hC2
  have hw := sr2lakat3_hw (lim := lim) p hfw h9w hC2 hC1 hnb hU hZX hS hZ1 hZ2 hZ3
  refine Meets.of_body hpg ?_
  unfold sr2lakat3Body
  refine sr2lakat1_gcall (G := p.G) (idx := List.range 18) (k := 31) (dst := 100)
    (by intro i hi; simp at hi; omega) (sr2lakat3_frame_args p) hG1 hd (by omega)
    (by simp; omega) ?_
  intro loc1 hl1 r1 μ1 hR1'
  obtain ⟨hld, hnE1⟩ := hR1 r1 μ1 hR1'
  refine sr2lakat3_blk1 p (fun i hi => hl1 i hi) hw ?_ hsw (by omega) hld (by simp; omega) ?_
  · unfold_fin at hfin
    omega
  intro loc2 hl2
  refine sr2lakat1_gcall (G := p.G) (idx := sr2lakat3IdxA) (k := 55) (dst := 101)
    (by decide) hl2 (hGa μ1 r1 hR1') hd (by omega) (by simp [sr2lakat3IdxA, sr2lakat3IdxB, sr2lakat3IdxC]; omega) ?_
  intro loc3 hl3 r2 μ2 hRa'
  obtain ⟨hnE2, hnV, hnJ⟩ := hRa μ1 r2 μ2 hnE1 hRa'
  refine sr2lakat3_blk2 p (fun i hi => hl3 i hi) (fun i h1 h2 => hw i (by omega) h2) hsw h9 hEDG hnE2
    ?_ hnV ?_ hnJ ?_ ?_ (by simp [sr2lakat3IdxA, sr2lakat3IdxB, sr2lakat3IdxC]; omega) ?_
  · unfold_fin at hfin; unfold_fin; omega
  · unfold_fin at hfin; unfold_fin; omega
  · exact le_trans (by exact_mod_cast (show p.PV + p.g.nT ≤ lim.space by
      unfold_fin at hfin; unfold_fin; omega)) hsw
  · exact le_trans (by exact_mod_cast (show p.PJ + p.g.nT ≤ lim.space by
      unfold_fin at hfin; unfold_fin; omega)) hsw
  intro loc4 hl4
  refine sr2lakat1_gcall (G := p.G) (idx := sr2lakat3IdxB) (k := 80) (dst := 102)
    (by decide) hl4 (hGb μ1 r1 μ2 r2 hR1' hRa') hd (by omega) (by simp [sr2lakat3IdxA, sr2lakat3IdxB, sr2lakat3IdxC]; omega) ?_
  intro loc5 hl5 r3 μ3 hRb'
  refine sr2lakat1_gcall (G := p.G) (idx := sr2lakat3IdxC) (k := 80) (dst := 103)
    (by decide) hl5 (hGc μ1 r1 μ2 r2 μ3 r3 hR1' hRa' hRb') hd (by omega)
    (by simp [sr2lakat3IdxA, sr2lakat3IdxB, sr2lakat3IdxC]; omega) ?_
  intro loc6 hl6 r4 μ4 hRc'
  refine Ends.setVal (p.G 69 + p.G 70) ?_ (gv_add (gv_var (hl6 69 (by norm_num)))
    (gv_var (hl6 70 (by norm_num))) ?_) (by simp [Expr.cost, sr2lakat3IdxA, sr2lakat3IdxB, sr2lakat3IdxC]; omega)
  · refine ⟨?_, r1, μ1, r2, μ2, r3, μ3, r4, hR1', hRa', hRb', hRc'⟩
    simp only [Function.update_self]
    have : p.G 69 + p.G 70 = (p.fin : ℤ) := sr2lakat3_G69 p
    exact this
  · have : p.G 69 + p.G 70 = (p.fin : ℤ) := sr2lakat3_G69 p
    rw [this, abs_of_nonneg (by positivity)]; exact hfw

end APSPResearch.Modular.SharedRows

end
end

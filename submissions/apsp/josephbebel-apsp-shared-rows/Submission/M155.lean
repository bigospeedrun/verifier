module

public import Submission.M132
public import Submission.M133
public import Submission.M134
public import Submission.M135
public import Submission.M138
public import Submission.M141
public import Submission.M145
public import Submission.M146
public import Submission.M154
public meta import Submission.M3
public import Submission.M50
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
# Nested kind RAM, wTups: E records, emitted and sorted (`ModSr2LayNestedKindRamTuEa`)

Prefix `sr2lnkrtTuEa`.

**`sr2lnkrtTuEa_meets`**: `sr2lnkrtTuEaBody iEs iSort`, args `[nU, ITM, EOX, EI, ED, 2^w, REC]`:
the item pass `sr2lnkrtTuEs_meets` on the instance arrays, then the width-8 sort with workspace
`REC + 8m`. It returns `m = |sr2lnkrtTuElList rd it nU|`, and afterwards
`Seg μ' REC (ER.map (sr2lnkrtTuErRow w)).flatten` for a permutation `ER` of the emitted list,
monotone in `sr2lnkrtTuFE numI w`. Memory outside `[REC, REC + 16m)` is unchanged.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {numR numI numJ w nPv : ℕ}

/-- Args `[nU, ITM, EOX, EI, ED, W, REC]`; local `7` the record count. -/
def sr2lnkrtTuEaBody (iEs iSort : ℕ) : Stmt :=
  .call iEs [v 0, v 1, v 2, v 3, v 4, v 5, v 6] 7 ;;
  .call iSort [v 7, k 8, v 6, v 6 +' k 8 *' v 7] 8 ;;
  .set 0 (v 7)

/-- Time of `sr2lnkrtTuEaBody`. -/
def sr2lnkrtTuEaT (nU m : ℕ) : ℕ :=
  sr2lnkrtTuEsT nU m + 500 * ((m + 1) * (Nat.log 2 m + 1) * (8 + 1)) + 100

theorem sr2lnkrtTuEa_len (rd : Sr2lcRd numI w) (it : ℕ → ℕ → ℕ) (nU : ℕ) :
    (sr2lnkrtTuElList rd it nU).length =
      sr2lkrtS (fun u => sr2lnkrtTuElHi rd it u - sr2lnkrtTuElLo rd it u) nU := by
  induction nU with
  | zero => simp [sr2lnkrtTuElList, sr2lkrtS]
  | succ n ih =>
    simp only [sr2lnkrtTuElList, List.range_succ, List.flatMap_append, List.length_append] at ih ⊢
    rw [ih, sr2lkrtS_succ]
    simp

set_option maxHeartbeats 8000000 in
/-- **E records, emitted and sorted.** -/
theorem sr2lnkrtTuEa_meets {lim : Limits} {P : Program} {p iEs iEm iSort d : ℕ}
    (hp : P[p]? = some (sr2lnkrtTuEaBody iEs iSort))
    (hEs : P[iEs]? = some (sr2lnkrtTuEsBody iEm)) (hEm : P[iEm]? = some sr2lnkrtTuEmBody)
    (hsort : P[iSort]? = some APSPResearch.Frontier.h2q3sSortBody)
    (hd : d + 2 < lim.depth) (hS : Std lim) {μ : ℕ → ℤ} {nU ITM EOX EI ED REC nX nE : ℕ}
    {rd : Sr2lcRd numI w} (it : ℕ → ℕ → ℕ)
    (hIW : ((numI * 2 ^ w : ℕ) : ℤ) ≤ lim.word) (h2W : 2 * ((2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hITM : ITM + 4 * nU ≤ REC)
    (hit : ∀ u < nU, ∀ f < 4, μ (ITM + 4 * u + f) = (it u f : ℤ) ∧ (it u f : ℤ) ≤ lim.word)
    (hsh : ∀ u < nU, it u 3 < 2 ^ w) (hvx : ∀ u < nU, it u 2 < nX)
    (hEOX : ∀ x ≤ nX, μ (EOX + x) = (sr2lnkrtTuElEox rd x : ℤ) ∧ sr2lnkrtTuElEox rd x ≤ nE)
    (hmon : ∀ x < nX, sr2lnkrtTuElEox rd x ≤ sr2lnkrtTuElEox rd (x + 1))
    (hEOXb : EOX + nX < REC) (hEIb : EI + nE ≤ REC) (hEDb : ED + nE ≤ REC)
    (hv : ∀ q < nE, μ (EI + q) = ((rd.eI q).val : ℤ) ∧ μ (ED + q) = ((rd.eD q).val : ℤ))
    (hsp : REC + 16 * (sr2lnkrtTuElList rd it nU).length ≤ lim.space) :
    Meets lim P p d [(nU : ℤ), (ITM : ℤ), (EOX : ℤ), (EI : ℤ), (ED : ℤ), ((2 ^ w : ℕ) : ℤ),
        (REC : ℤ)] μ
      (sr2lnkrtTuEaT nU (sr2lnkrtTuElList rd it nU).length) fun r μ' =>
      r = ((sr2lnkrtTuElList rd it nU).length : ℤ) ∧
      ∃ ER : List (ℕ × ℕ × ℕ × ℕ × ℕ), ER.Perm (sr2lnkrtTuElList rd it nU) ∧
        Seg μ' REC (ER.map (sr2lnkrtTuErRow w)).flatten ∧
        (∀ i j (hij : i ≤ j) (hj : j < ER.length),
          sr2lnkrtTuFE numI w (ER[i]'(by omega)) ≤ sr2lnkrtTuFE numI w ER[j]) ∧
        ∀ x, x < REC ∨ REC + 16 * (sr2lnkrtTuElList rd it nU).length ≤ x → μ' x = μ x := by
  set L := sr2lnkrtTuElList rd it nU with hL
  set m := L.length with hm
  set n : ℕ → ℕ := fun u => sr2lnkrtTuElHi rd it u - sr2lnkrtTuElLo rd it u with hn
  have hmS : sr2lkrtS n nU = m := (sr2lnkrtTuEa_len rd it nU).symm
  have hsw := hS.space_le
  have hc := hS.const_le
  have hW0 : (0 : ℤ) < ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast Nat.two_pow_pos w
  have hmw : ((m * 8 : ℕ) : ℤ) ≤ lim.word := by
    have : m * 8 ≤ lim.space := by omega
    have : ((m * 8 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
    omega
  refine Meets.of_body hp ?_
  unfold sr2lnkrtTuEaBody
  -- the item pass
  have hEs1 := sr2lnkrtTuEs_meets (P := P) (d := d + 1) hEs hEm (by omega) (μ := μ) (nU := nU)
    (ITM := ITM) (EOX := EOX) (EI := EI) (ED := ED) (REC := REC) (W := ((2 ^ w : ℕ) : ℤ)) it
    (sr2lnkrtTuElLo rd it) (sr2lnkrtTuElHi rd it) (fun q => ((rd.eI q).val : ℤ))
    (fun q => ((rd.eD q).val : ℤ)) hW0 h2W (by omega) hsw hITM hit
    (fun u hu => by exact_mod_cast hsh u hu)
    (fun u hu => by
      have h1 := hEOX (it u 2) (by have := hvx u hu; omega)
      have h2 := hEOX (it u 2 + 1) (by have := hvx u hu; omega)
      have h3 := hmon (it u 2) (hvx u hu)
      have h4 := hvx u hu
      exact ⟨h1.1, h2.1, h3, by omega, by unfold sr2lnkrtTuElHi; omega,
        by unfold sr2lnkrtTuElHi; omega⟩)
    (fun u hu c hc' => by
      have h2 := hEOX (it u 2 + 1) (by have := hvx u hu; omega)
      have hq : sr2lnkrtTuElLo rd it u + c < nE := by unfold sr2lnkrtTuElHi at hc'; omega
      obtain ⟨a1, a2⟩ := hv _ hq
      have hI := (rd.eI (sr2lnkrtTuElLo rd it u + c)).isLt
      have hD := ZMod.val_lt (rd.eD (sr2lnkrtTuElLo rd it u + c))
      refine ⟨a1, a2, Nat.cast_nonneg _, Nat.cast_nonneg _, by exact_mod_cast hD, ?_⟩
      have : ((rd.eI (sr2lnkrtTuElLo rd it u + c)).val + 1) * 2 ^ w ≤ numI * 2 ^ w :=
        Nat.mul_le_mul_right _ hI
      have : (((((rd.eI (sr2lnkrtTuElLo rd it u + c)).val + 1) * 2 ^ w : ℕ)) : ℤ) ≤ lim.word :=
        le_trans (by exact_mod_cast this) hIW
      push_cast at this; exact this)
    (by rw [hmS]; omega)
  rw [hmS] at hEs1
  refine Ends.callToThen hEs1 (fun r1 μ1 ⟨hr1, hrec1, hfr1⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [frame, abs_le] <;> omega,
      by simp [frame]⟩ (by omega) (by unfold sr2lnkrtTuEaT; light_time)
  subst hr1
  -- the sort
  have hseg := sr2lnkrtTuEr_es_seg (μ := μ1) (REC := REC) (nU := nU) (rd := rd) (it := it) hsh
    (by rw [show (fun u => sr2lnkrtTuElHi rd it u - sr2lnkrtTuElLo rd it u) = n from rfl]
        exact hrec1)
  have hS2 := sr2lkrtSort_meets (P := P) (d := d + 1) hsort hS (m := m) (a := REC)
    (ws := REC + 8 * m) (rows := L.map (sr2lnkrtTuErRow w)) (by rw [List.length_map])
    (fun r hr => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hr; rfl) hseg (by omega) (by omega) hmw
  refine Ends.callToThen hS2 (fun r2 μ2 ⟨hk2, hseg2⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [frame, abs_le, Expr.Safe, Expr.val,
          Op.eval] <;> push_cast <;> omega,
      by simp [frame, Expr.val, Op.eval]⟩ (by omega)
    (by unfold sr2lnkrtTuEaT; light_time)
  -- the glue
  obtain ⟨ER, hsorted, hperm, hmono⟩ := sr2lnkrtTu_sort (fun e : ℕ × ℕ × ℕ × ℕ × ℕ => e.1)
    (fun e => e.2.1 * 2 ^ w + e.2.2.1)
    (fun e => [(e.2.2.2.1 : ℤ), (e.2.2.2.2 : ℤ), (e.2.1 : ℤ), (e.2.2.1 : ℤ)]) (numI * 2 ^ w) L
    (fun e he => by
      obtain ⟨b1, b2⟩ := sr2lnkrtTuEl_bnd e he
      have : (e.2.1 + 1) * 2 ^ w ≤ numI * 2 ^ w := Nat.mul_le_mul_right _ b1
      nlinarith)
  have hrow : (fun e : ℕ × ℕ × ℕ × ℕ × ℕ => [(e.1 : ℤ), 0, 0, ((e.2.1 * 2 ^ w + e.2.2.1 : ℕ) : ℤ)] ++
      [(e.2.2.2.1 : ℤ), (e.2.2.2.2 : ℤ), (e.2.1 : ℤ), (e.2.2.1 : ℤ)]) = sr2lnkrtTuErRow w := rfl
  rw [hrow] at hsorted
  rw [hsorted] at hseg2
  refine Ends.setTo ((m : ℕ) : ℤ) ?_ (by simp [frame, abs_le])
    (by unfold sr2lnkrtTuEaT; light_time)
  refine ⟨by simp [frame], ER, hperm, hseg2, fun i j hij hj => ?_, fun x hx => ?_⟩
  · have := hmono i j hij hj
    unfold sr2lnkrtTuFE
    exact_mod_cast this
  · show μ2 x = μ x
    rw [hk2 x (by omega) (by omega), hfr1 x (by omega)]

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
# Nested kind RAM, wTups: the global E phase (`ModSr2LayNestedKindRamTuEp`)

Prefix `sr2lnkrtTuEp`.

**`sr2lnkrtTuEp_meets`**: `sr2lnkrtTuEpBody iEa iEb iEg`, args
`[nU, ITM, EOX, EI, ED, 2^w, REC, nS]`: the records emitted and sorted (`sr2lnkrtTuEa_meets`),
the group pass with slot offsets at `KEYS = REC + 16m` (`sr2lnkrtTuEb_meets`), the per-record and
per-group arrays at `XI = KEYS + 6m + 2 + 3nS` (`sr2lnkrtTuEg_meets`). Returns `m`. Afterwards
`Sr2lnkrtTuEG` holds for a permutation `ER` of the emitted list. Memory outside
`[REC, sr2lnkrtTuEpEnd REC m nS)` is unchanged.

Addresses: `KEYS = sr2lnkrtTuEpK REC m`, `EPO = KEYS + m`, `OFF = KEYS + 6m + 1 + 2nS`,
`XI = sr2lnkrtTuEpX REC m nS`, `XD = XI + m`, `EIg = XI + 2m`, `EDg = XI + 3m`, `EP = XI + 4m`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {numR numI numJ w nPv : ℕ}

def sr2lnkrtTuEpK (REC m : ℕ) : ℕ := REC + 16 * m
def sr2lnkrtTuEpX (REC m nS : ℕ) : ℕ := REC + 22 * m + 2 + 3 * nS
def sr2lnkrtTuEpEnd (REC m nS : ℕ) : ℕ := REC + 28 * m + 8 + 3 * nS

/-- Every group number below the count has a start. -/
theorem sr2lnkrtTuEp_reach (sl kk : ℕ → ℕ) :
    ∀ m g, g < sr2lkrtGc sl kk m → ∃ i < m, sr2lkrtSt sl kk i ∧ sr2lkrtGc sl kk i = g
  | 0, g, h => by simp [sr2lkrtGc, sr2lkrtCnt] at h
  | m + 1, g, h => by
    rw [sr2lkrt_gc_succ] at h
    by_cases hg : g < sr2lkrtGc sl kk m
    · obtain ⟨i, hi, h1, h2⟩ := sr2lnkrtTuEp_reach sl kk m g hg
      exact ⟨i, by omega, h1, h2⟩
    · split_ifs at h with hs
      · exact ⟨m, by omega, hs, by omega⟩
      · omega

/-- **The global E data** in memory, for the sorted list `ER`. -/
structure Sr2lnkrtTuEG (w nS : ℕ) (μ : ℕ → ℤ) (REC : ℕ) (ER : List (ℕ × ℕ × ℕ × ℕ × ℕ)) :
    Prop where
  key : ∀ i < ER.length, sr2lkrtSt (sr2lnkrtTuSlE ER) (sr2lnkrtTuKkE w ER) i →
    μ (sr2lnkrtTuEpK REC ER.length + sr2lkrtGc (sr2lnkrtTuSlE ER) (sr2lnkrtTuKkE w ER) i) =
      (sr2lnkrtTuKkE w ER i : ℤ) ∧
    μ (sr2lnkrtTuEpK REC ER.length + ER.length +
      sr2lkrtGc (sr2lnkrtTuSlE ER) (sr2lnkrtTuKkE w ER) i) = (i : ℤ)
  gm : μ (sr2lnkrtTuEpK REC ER.length + ER.length +
      sr2lkrtGc (sr2lnkrtTuSlE ER) (sr2lnkrtTuKkE w ER) ER.length) = (ER.length : ℤ)
  off : ∀ s ≤ nS, μ (sr2lnkrtTuEpK REC ER.length + 6 * ER.length + 1 + 2 * nS + s) =
    (sr2lkrtPre (fun r => sr2lkrtGh (sr2lnkrtTuSlE ER) (sr2lnkrtTuKkE w ER) r ER.length) s : ℤ)
  xi : ∀ j (hj : j < ER.length), μ (sr2lnkrtTuEpX REC ER.length nS + j) = (ER[j].2.1 : ℤ) ∧
    μ (sr2lnkrtTuEpX REC ER.length nS + ER.length + j) = (ER[j].2.2.1 : ℤ)
  gat : ∀ g < sr2lkrtGc (sr2lnkrtTuSlE ER) (sr2lnkrtTuKkE w ER) ER.length,
    μ (sr2lnkrtTuEpX REC ER.length nS + 2 * ER.length + g) =
      μ (sr2lnkrtTuEpX REC ER.length nS +
        (μ (sr2lnkrtTuEpK REC ER.length + ER.length + g)).toNat) ∧
    μ (sr2lnkrtTuEpX REC ER.length nS + 3 * ER.length + g) =
      μ (sr2lnkrtTuEpX REC ER.length nS + ER.length +
        (μ (sr2lnkrtTuEpK REC ER.length + ER.length + g)).toNat)
  ep : ∀ j (hj : j < ER.length),
    μ (sr2lnkrtTuEpX REC ER.length nS + 4 * ER.length + 2 * j) = (ER[j].2.2.2.1 : ℤ) ∧
    μ (sr2lnkrtTuEpX REC ER.length nS + 4 * ER.length + 2 * j + 1) = (ER[j].2.2.2.2 : ℤ)

/-- Args `[nU, ITM, EOX, EI, ED, W, REC, nS]`; locals `8` the record count, `9` KEYS,
`10` the group count, `11` XI. -/
def sr2lnkrtTuEpBody (iEa iEb iEg : ℕ) : Stmt :=
  .call iEa [v 0, v 1, v 2, v 3, v 4, v 5, v 6] 8 ;;
  .set 9 (v 6 +' k 16 *' v 8) ;;
  .call iEb [v 8, v 6, v 7, v 9] 10 ;;
  .set 11 (v 9 +' k 6 *' v 8 +' k 2 +' k 3 *' v 7) ;;
  .call iEg [v 8, v 6, v 10, v 9 +' v 8, v 11] 12 ;;
  .set 0 (v 8)

/-- Time of `sr2lnkrtTuEpBody`. -/
def sr2lnkrtTuEpT (nU m nS : ℕ) : ℕ :=
  sr2lnkrtTuEaT nU m + sr2lnkrtTuEbT m nS + sr2lnkrtTuEgT m m + 100

/-- Bounds of the emitted records. -/
theorem sr2lnkrtTuEp_bnd {rd : Sr2lcRd numI w} {it : ℕ → ℕ → ℕ} {nU nS nE nX : ℕ} {b : ℤ}
    (hsl : ∀ u < nU, it u 0 < nS) (hg : ∀ u < nU, (it u 1 : ℤ) ≤ b) (hvx : ∀ u < nU, it u 2 < nX)
    (hEOX : ∀ x ≤ nX, sr2lnkrtTuElEox rd x ≤ nE) :
    ∀ e ∈ sr2lnkrtTuElList rd it nU, e.1 < nS ∧ e.2.1 < numI ∧ e.2.2.1 < 2 ^ w ∧
      e.2.2.2.1 < nE ∧ (e.2.2.2.2 : ℤ) ≤ b := by
  intro e he
  obtain ⟨u, hu, c, hc, rfl⟩ := sr2lnkrtTuEl_mem.1 he
  have h2 := hEOX (it u 2 + 1) (by have := hvx u hu; omega)
  refine ⟨hsl u hu, (rd.eI _).isLt, ZMod.val_lt _, ?_, hg u hu⟩
  show sr2lnkrtTuElLo rd it u + c < nE
  unfold sr2lnkrtTuElHi sr2lnkrtTuElLo at hc; unfold sr2lnkrtTuElLo; omega

set_option maxHeartbeats 16000000 in
/-- **The global E phase.** -/
theorem sr2lnkrtTuEp_meets {lim : Limits} {P : Program}
    {p iEa iEb iEg iEs iEm iSort iFill iGp iPsd iSc iGa iSc2 d : ℕ}
    (hp : P[p]? = some (sr2lnkrtTuEpBody iEa iEb iEg))
    (hEa : P[iEa]? = some (sr2lnkrtTuEaBody iEs iSort))
    (hEb : P[iEb]? = some (sr2lnkrtTuEbBody iFill iGp iPsd))
    (hEg : P[iEg]? = some (sr2lnkrtTuEgBody iSc iGa iSc2))
    (hEs : P[iEs]? = some (sr2lnkrtTuEsBody iEm)) (hEm : P[iEm]? = some sr2lnkrtTuEmBody)
    (hsort : P[iSort]? = some APSPResearch.Frontier.h2q3sSortBody)
    (hF : P[iFill]? = some sr2lkrtFillBody) (hGp : P[iGp]? = some sr2lkrtGpBody)
    (hPsd : P[iPsd]? = some sr2lkrtPsdBody) (hSc : P[iSc]? = some sr2lnkrtTuScBody)
    (hGa : P[iGa]? = some sr2lkrtGatherBody) (hSc2 : P[iSc2]? = some sr2lnkrtTuSc2Body)
    (hd : d + 3 < lim.depth) (hS : Std lim) {μ : ℕ → ℤ} {nU ITM EOX EI ED REC nX nE nS : ℕ}
    {rd : Sr2lcRd numI w} (it : ℕ → ℕ → ℕ)
    (hIW : ((numI * 2 ^ w : ℕ) : ℤ) ≤ lim.word) (h2W : 2 * ((2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hITM : ITM + 4 * nU ≤ REC)
    (hit : ∀ u < nU, ∀ f < 4, μ (ITM + 4 * u + f) = (it u f : ℤ) ∧ (it u f : ℤ) ≤ lim.word)
    (hsh : ∀ u < nU, it u 3 < 2 ^ w) (hvx : ∀ u < nU, it u 2 < nX)
    (hsl : ∀ u < nU, it u 0 < nS)
    (hEOX : ∀ x ≤ nX, μ (EOX + x) = (sr2lnkrtTuElEox rd x : ℤ) ∧ sr2lnkrtTuElEox rd x ≤ nE)
    (hmon : ∀ x < nX, sr2lnkrtTuElEox rd x ≤ sr2lnkrtTuElEox rd (x + 1))
    (hEOXb : EOX + nX < REC) (hEIb : EI + nE ≤ REC) (hEDb : ED + nE ≤ REC)
    (hv : ∀ q < nE, μ (EI + q) = ((rd.eI q).val : ℤ) ∧ μ (ED + q) = ((rd.eD q).val : ℤ))
    (hsp : sr2lnkrtTuEpEnd REC (sr2lnkrtTuElList rd it nU).length nS ≤ lim.space) :
    Meets lim P p d [(nU : ℤ), (ITM : ℤ), (EOX : ℤ), (EI : ℤ), (ED : ℤ), ((2 ^ w : ℕ) : ℤ),
        (REC : ℤ), (nS : ℤ)] μ
      (sr2lnkrtTuEpT nU (sr2lnkrtTuElList rd it nU).length nS) fun r μ' =>
      r = ((sr2lnkrtTuElList rd it nU).length : ℤ) ∧
      ∃ ER : List (ℕ × ℕ × ℕ × ℕ × ℕ), ER.Perm (sr2lnkrtTuElList rd it nU) ∧
        (∀ i j (hij : i ≤ j) (hj : j < ER.length),
          sr2lnkrtTuFE numI w (ER[i]'(by omega)) ≤ sr2lnkrtTuFE numI w ER[j]) ∧
        Sr2lnkrtTuEG w nS μ' REC ER ∧
        ∀ x, x < REC ∨ sr2lnkrtTuEpEnd REC (sr2lnkrtTuElList rd it nU).length nS ≤ x →
          μ' x = μ x := by
  obtain ⟨m, hm⟩ : ∃ m, (sr2lnkrtTuElList rd it nU).length = m := ⟨_, rfl⟩
  rw [hm]
  rw [hm] at hsp
  unfold sr2lnkrtTuEpEnd at hsp
  have hsw := hS.space_le
  have hc := hS.const_le
  have hs0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hspZ : ((REC + 28 * m + 8 + 3 * nS : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hspZ
  have hB := sr2lnkrtTuEp_bnd (b := lim.word) hsl (fun u hu => (hit u hu 1 (by norm_num)).2) hvx
    (fun x hx => (hEOX x hx).2)
  refine Meets.of_body hp ?_
  unfold sr2lnkrtTuEpBody
  -- emit and sort
  have c1 := sr2lnkrtTuEa_meets (P := P) (d := d + 1) hEa hEs hEm hsort (by omega) hS it hIW h2W
    hITM hit hsh hvx hEOX hmon hEOXb hEIb hEDb hv (by rw [hm]; omega)
  rw [hm] at c1
  refine Ends.callToThen c1 (fun r1 μ1 ⟨hr1, ER, hperm, hseg1, hmono, hf1⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [frame, abs_le] <;>
          push_cast <;> omega,
      by simp [frame]⟩ (by omega) (by unfold sr2lnkrtTuEpT; light_time)
  subst hr1
  have hlen : ER.length = m := by rw [hperm.length_eq, hm]
  subst hlen
  have hmem : ∀ i (hi : i < ER.length), ER[i] ∈ sr2lnkrtTuElList rd it nU := fun i hi => hperm.subset (List.getElem_mem hi)
  have hrow : ∀ i (hi : i < ER.length), ∀ f < 8,
      μ1 (REC + 8 * i + f) = (sr2lnkrtTuErRow w ER[i]).getD f 0 := fun i hi f hf => by
    rw [sr2lkrt_seg_row hseg1 (fun r hr => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hr; rfl)
      (by rw [List.length_map]; exact hi) hf, List.getElem_map]
  have hsl' : ∀ i (hi : i < ER.length), sr2lnkrtTuSlE ER i = ER[i].1 := fun i hi => by
    unfold sr2lnkrtTuSlE; rw [sr2lnkrtTu_getD_eq _ hi]
  have hkk' : ∀ i (hi : i < ER.length), sr2lnkrtTuKkE w ER i = ER[i].2.1 * 2 ^ w + ER[i].2.2.1 :=
    fun i hi => by unfold sr2lnkrtTuKkE; rw [sr2lnkrtTu_getD_eq _ hi]
  have hnIW : numI ≤ numI * 2 ^ w := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos w)
  have hW1 : 2 ^ w ≤ numI * 2 ^ w ∨ numI = 0 := by
    rcases Nat.eq_zero_or_pos numI with h | h
    · exact Or.inr h
    · exact Or.inl (Nat.le_mul_of_pos_left _ h)
  have hIWn : ((numI * 2 ^ w : ℕ) : ℤ) ≤ lim.word := hIW
  have hWw : ((2 ^ w : ℕ) : ℤ) ≤ lim.word := by
    have : (0 : ℤ) < ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast Nat.two_pow_pos w
    linarith
  -- word bounds of the records
  have hwd : ∀ i (hi : i < ER.length), ∀ f < 4, 0 ≤ μ1 (REC + 8 * i + 4 + f) ∧
      μ1 (REC + 8 * i + 4 + f) ≤ lim.word := fun i hi f hf => by
    obtain ⟨b0, b1, b2, b3, b4⟩ := hB _ (hmem i hi)
    rw [show REC + 8 * i + 4 + f = REC + 8 * i + (4 + f) by ring, hrow i hi _ (by omega)]
    have hI : ((ER[i].2.1 : ℕ) : ℤ) ≤ lim.word := by
      have : ER[i].2.1 ≤ numI * 2 ^ w := by omega
      exact le_trans (by exact_mod_cast this) hIWn
    have hK : ((ER[i].2.2.1 : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast b2.le) hWw
    have hP : ((ER[i].2.2.2.1 : ℕ) : ℤ) ≤ lim.word := by
      have : ((ER[i].2.2.2.1 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show _ ≤ lim.space by omega)
      omega
    interval_cases f <;> simp [sr2lnkrtTuErRow] <;> omega
  -- KEYS
  refine Ends.setToThen (((REC + 16 * ER.length : ℕ)) : ℤ) ?_
    (by simp [frame, abs_le, setLocal]; push_cast; constructor <;> omega)
    (by unfold sr2lnkrtTuEpT; light_time)
  -- the group pass
  have c2 := sr2lnkrtTuEb_meets (P := P) (d := d + 1) hEb hF hGp hPsd (by omega) hsw (by omega)
    (μ := μ1) (m := ER.length) (REC := REC) (nS := nS) (KEYS := REC + 16 * ER.length)
    (sl := sr2lnkrtTuSlE ER) (kk := sr2lnkrtTuKkE w ER) (by omega)
    (by unfold sr2lnkrtTuEbEnd; omega)
    (fun i hi => by
      obtain ⟨b0, b1, b2, b3, b4⟩ := hB _ (hmem i hi)
      have e0 := hrow i hi 0 (by norm_num)
      have e3 := hrow i hi 3 (by norm_num)
      simp only [add_zero, sr2lnkrtTuErRow] at e0 e3
      refine ⟨by rw [e0, hsl' i hi]; rfl, by rw [e3, hkk' i hi]; rfl, by rw [hsl' i hi]; exact b0, ?_⟩
      rw [hkk' i hi]
      have : ER[i].2.1 * 2 ^ w + ER[i].2.2.1 < numI * 2 ^ w :=
        sr2lnkrtTu_fE_inner ⟨b1, b2⟩
      exact le_trans (by exact_mod_cast this.le) hIWn)
    (fun i hi r hr => by
      obtain ⟨h1, h2⟩ := hwd i hi r (by omega)
      rw [abs_le]; constructor <;> omega)
    (fun i hi => hwd i hi 3 (by norm_num))
  refine Ends.callToThen c2 (fun r2 μ2 ⟨hr2, hK2, hG2, hC2, hL2, hA2, hO2, hf2⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [frame, setLocal, abs_le] <;> push_cast <;>
          omega,
      by simp [frame, setLocal]⟩ (by omega) (by unfold sr2lnkrtTuEpT; light_time)
  subst hr2
  have hgc := sr2lkrt_gc_le (sl := sr2lnkrtTuSlE ER) (kk := sr2lnkrtTuKkE w ER) ER.length
  -- XI
  refine Ends.setToThen (((REC + 22 * ER.length + 2 + 3 * nS : ℕ)) : ℤ) ?_
    (by simp [frame, abs_le, setLocal]; push_cast; constructor <;> omega)
    (by unfold sr2lnkrtTuEpT; light_time)
  -- the arrays
  have e21 : ∀ x, x < REC + 16 * ER.length → μ2 x = μ1 x := fun x hx => hf2 x (Or.inl hx)
  have c3 := (sr2lnkrtTuEg_meets (P := P) (d := d + 1) hEg hSc hGa hSc2 (by omega) hsw
    (by omega) (μ := μ2) (m := ER.length) (REC := REC)
    (G := sr2lkrtGc (sr2lnkrtTuSlE ER) (sr2lnkrtTuKkE w ER) ER.length)
    (GOFF := REC + 16 * ER.length + ER.length) (XI := REC + 22 * ER.length + 2 + 3 * nS)
    (by omega) (by omega) hgc (by omega) (by omega)
    (fun j hj f hf => by
      rw [e21 _ (by omega)]; obtain ⟨h1, h2⟩ := hwd j hj f hf
      rw [abs_le]; constructor <;> omega)
    (fun g hg => by
      obtain ⟨i, hi, hs, hgi⟩ := sr2lnkrtTuEp_reach _ _ _ g hg
      have := (hK2 i hi hs).2
      unfold sr2lnkrtTuEbGo at this
      rw [hgi] at this; rw [this]; constructor <;> omega)).mono
    (T' := sr2lnkrtTuEgT ER.length ER.length) (by unfold sr2lnkrtTuEgT sr2lkrtLoopT; omega)
    (fun r μ h => h)
  refine Ends.callToThen c3 (fun r3 μ3 ⟨_, hX3, hGo3, hGat3, hEP3, hf3⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [frame, setLocal, abs_le, Expr.Safe,
          Expr.val, Op.eval] <;> push_cast <;> omega,
      by simp [frame, setLocal, Expr.val, Op.eval] <;> push_cast <;> ring⟩ (by omega)
    (by unfold sr2lnkrtTuEpT; light_time)
  refine Ends.setTo ((ER.length : ℕ) : ℤ) ?_ (by simp [frame, setLocal, abs_le])
    (by unfold sr2lnkrtTuEpT; light_time)
  have e32 : ∀ x, x < REC + 22 * ER.length + 2 + 3 * nS → μ3 x = μ2 x :=
    fun x hx => hf3 x (Or.inl hx)
  refine ⟨by simp [frame, setLocal], ER, hperm, hmono, ⟨fun i hi hs => ?_, ?_, fun s hs => ?_,
    fun j hj => ?_, fun g hg => ?_, fun j hj => ?_⟩, fun x hx => ?_⟩ <;>
    dsimp only <;> (try unfold sr2lnkrtTuEpK) <;> (try unfold sr2lnkrtTuEpX)
  · have h := hK2 i hi hs
    unfold sr2lnkrtTuEbGo at h
    have := sr2lkrt_gc_le (sl := sr2lnkrtTuSlE ER) (kk := sr2lnkrtTuKkE w ER) i
    rw [e32 _ (by omega), e32 _ (by omega)]; exact h
  · unfold sr2lnkrtTuEbGo at hG2; rw [e32 _ (by omega)]; exact hG2
  · unfold sr2lnkrtTuEbOf at hO2; rw [e32 _ (by omega)]; exact hO2 s hs
  · obtain ⟨h1, h2⟩ := hX3 j hj
    rw [h1, h2, e21 _ (by omega), e21 _ (by omega), hrow j hj 6 (by norm_num),
      hrow j hj 7 (by norm_num)]
    simp [sr2lnkrtTuErRow]
  · exact hGat3 g hg
  · obtain ⟨h1, h2⟩ := hEP3 j hj
    rw [h1, h2, e21 _ (by omega), e21 _ (by omega), hrow j hj 4 (by norm_num),
      hrow j hj 5 (by norm_num)]
    simp [sr2lnkrtTuErRow]
  · show μ3 x = μ x
    unfold sr2lnkrtTuEpEnd at hx
    rcases hx with hx | hx
    · rw [hf3 x (Or.inl (by omega)), hf2 x (Or.inl (by omega)), hf1 x (Or.inl hx)]
    · rw [hf3 x (Or.inr (by omega)), hf2 x (Or.inr (by unfold sr2lnkrtTuEbEnd; omega)),
        hf1 x (Or.inr (by omega))]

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
# Nested kind RAM, wTups: the E part of one tuple (`ModSr2LayNestedKindRamTuEx`)

Prefix `sr2lnkrtTuEx`. Pure.

**`sr2lnkrtTuEx_eIn`**: after the global E phase (`Sr2lnkrtTuEG`, `ER` a monotone permutation
of the emitted list), a tuple whose items satisfy `Sr2lnkrtTuElIt` and whose `EO` table is the
shift `EO[ρ] = OFF[RB + ρ] − OFF[RB]` (`ρ ≤ cR`) has `Sr2lnkrtTuEIn` with `EIg = XI + 2m`,
`EDg = XI + 3m`, `EPO = KEYS + m`, `EP = XI + 4m`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {numR numI numJ w nPv : ℕ}

/-- **The E part of one tuple.** -/
theorem sr2lnkrtTuEx_eIn {rd : Sr2lcRd numI w} {ξ : ℕ → ZMod (2 ^ w)}
    {lab : Sr2ltmLab numR numJ nPv} {τ RB : ℕ} {it : ℕ → ℕ → ℕ} {nU nS REC EO : ℕ}
    {ER : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {μ : ℕ → ℤ}
    (hperm : ER.Perm (sr2lnkrtTuElList rd it nU))
    (hmono : ∀ i j (hij : i ≤ j) (hj : j < ER.length),
      sr2lnkrtTuFE numI w (ER[i]'(by omega)) ≤ sr2lnkrtTuFE numI w ER[j])
    (hG : Sr2lnkrtTuEG w nS μ REC ER) (h0 : rd.eOff 0 = 0)
    (hI : Sr2lnkrtTuElIt rd ξ lab τ RB it nU)
    (hinj : ∀ u < nU, ∀ u' < nU, it u 0 = it u' 0 → it u 1 = it u' 1 → u = u')
    (hRB : RB + lab.cR τ ≤ nS)
    (hEO : ∀ ρ ≤ lab.cR τ, μ (EO + ρ) =
      μ (sr2lnkrtTuEpK REC ER.length + 6 * ER.length + 1 + 2 * nS + (RB + ρ)) -
        μ (sr2lnkrtTuEpK REC ER.length + 6 * ER.length + 1 + 2 * nS + RB)) :
    Sr2lnkrtTuEIn rd ξ lab τ RB ER μ EO (sr2lnkrtTuEpX REC ER.length nS + 2 * ER.length)
      (sr2lnkrtTuEpX REC ER.length nS + 3 * ER.length) (sr2lnkrtTuEpK REC ER.length + ER.length)
      (sr2lnkrtTuEpX REC ER.length nS + 4 * ER.length) := by
  obtain ⟨hnd, hbnd, hsound, hcomplete⟩ := sr2lnkrtTuEc_list hperm h0 hI hinj
  refine sr2lnkrtTu_eIn_of (KEYS := sr2lnkrtTuEpK REC ER.length)
    (XI := sr2lnkrtTuEpX REC ER.length nS) (XD := sr2lnkrtTuEpX REC ER.length nS + ER.length)
    hnd hbnd hsound hcomplete hmono hG.key hG.gm (fun ρ hρ => ?_) (fun j hj => (hG.xi j hj).1)
    (fun j hj => (hG.xi j hj).2) (fun g hg => (hG.gat g hg).1) (fun g hg => (hG.gat g hg).2)
    hG.ep
  rw [hEO ρ hρ, hG.off _ (by omega), hG.off _ (by omega),
    Nat.cast_sub (sr2lkrtPre_mono _ (by omega))]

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
# Nested kind RAM, wTups: back-end glue lemmas (`ModSr2LayNestedKindRamTuBk`)

Prefix `sr2lnkrtTuBk`. Pure.

* `sr2lnkrtTuBk_egCongr`, `sr2lnkrtTuBk_lgCongr`: the E/L phase bundles only read their
  regions `[REC, sr2lnkrtTuEpEnd)` / `[REC, sr2lnkrtTuLpEnd)`.
* `sr2lnkrtTuBk_ce`, `sr2lnkrtTuBk_cl`: the Psd offsets are the counts `CE`, `CL` of the header.
-/

namespace APSPResearch.Modular.SharedRows

variable {numR numI numJ w nPv : ℕ}

theorem sr2lnkrtTuBk_egCongr {nS REC : ℕ} {ER : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {μ μ' : ℕ → ℤ}
    (h : Sr2lnkrtTuEG w nS μ REC ER)
    (hag : ∀ x, REC ≤ x → x < sr2lnkrtTuEpEnd REC ER.length nS → μ' x = μ x) :
    Sr2lnkrtTuEG w nS μ' REC ER := by
  obtain ⟨hkey, hgm, hoff, hxi, hgat, hep⟩ := h
  have gcm := sr2lkrt_gc_le (sl := sr2lnkrtTuSlE ER) (kk := sr2lnkrtTuKkE w ER) ER.length
  unfold sr2lnkrtTuEpEnd at hag
  have eK : sr2lnkrtTuEpK REC ER.length = REC + 16 * ER.length := rfl
  have eX : sr2lnkrtTuEpX REC ER.length nS = REC + 22 * ER.length + 2 + 3 * nS := rfl
  refine ⟨fun i hi hs => ?_, ?_, fun s hs => ?_, fun j hj => ?_, fun g hg => ?_, fun j hj => ?_⟩
  · have := sr2lkrt_gc_mono (sl := sr2lnkrtTuSlE ER) (kk := sr2lnkrtTuKkE w ER) hi.le
    rw [hag _ (by omega) (by omega), hag _ (by omega) (by omega)]; exact hkey i hi hs
  · rw [hag _ (by omega) (by omega)]; exact hgm
  · rw [hag _ (by omega) (by omega)]; exact hoff s hs
  · rw [hag _ (by omega) (by omega), hag _ (by omega) (by omega)]; exact hxi j hj
  · obtain ⟨i, hi, hs, rfl⟩ := sr2lnkrtTuEp_reach _ _ _ _ hg
    have hv := (hkey i hi hs).2
    have := sr2lkrt_gc_mono (sl := sr2lnkrtTuSlE ER) (kk := sr2lnkrtTuKkE w ER) hi.le
    have e1 : μ' (sr2lnkrtTuEpK REC ER.length + ER.length + sr2lkrtGc (sr2lnkrtTuSlE ER)
        (sr2lnkrtTuKkE w ER) i) = (i : ℤ) := by rw [hag _ (by omega) (by omega)]; exact hv
    obtain ⟨g1, g2⟩ := hgat _ hg
    rw [hv, Int.toNat_natCast] at g1 g2
    rw [e1, Int.toNat_natCast, hag _ (by omega) (by omega), hag _ (by omega) (by omega),
      hag _ (by omega) (by omega), hag _ (by omega) (by omega)]
    exact ⟨g1, g2⟩
  · rw [hag _ (by omega) (by omega), hag _ (by omega) (by omega)]; exact hep j hj

theorem sr2lnkrtTuBk_lgCongr {nS REC : ℕ}
    {LR : List (ℕ × ℕ × (Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ)} {μ μ' : ℕ → ℤ}
    (h : Sr2lnkrtTuLG nS μ REC LR)
    (hag : ∀ x, REC ≤ x → x < sr2lnkrtTuLpEnd REC LR.length nS → μ' x = μ x) :
    Sr2lnkrtTuLG nS μ' REC LR := by
  obtain ⟨hkey, hgm, hoff, hlpg⟩ := h
  have gcm := sr2lkrt_gc_le (sl := sr2lnkrtTuSlL LR) (kk := sr2lnkrtTuKkL LR) LR.length
  unfold sr2lnkrtTuLpEnd at hag
  refine ⟨fun i hi hs => ?_, ?_, fun s hs => ?_, fun j hj => ?_⟩
  · have := sr2lkrt_gc_mono (sl := sr2lnkrtTuSlL LR) (kk := sr2lnkrtTuKkL LR) hi.le
    rw [hag _ (by omega) (by omega), hag _ (by omega) (by omega)]; exact hkey i hi hs
  · rw [hag _ (by omega) (by omega)]; exact hgm
  · rw [hag _ (by omega) (by omega)]; exact hoff s hs
  · rw [hag _ (by omega) (by omega), hag _ (by omega) (by omega), hag _ (by omega) (by omega),
      hag _ (by omega) (by omega)]; exact hlpg j hj

theorem sr2lnkrtTuBk_ce {rd : Sr2lcRd numI w} {ξ : ℕ → ZMod (2 ^ w)}
    {lab : Sr2ltmLab numR numJ nPv} {τ RB : ℕ} {ER : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {μ : ℕ → ℤ}
    {EO EIg EDg EPO EP : ℕ} (hE : Sr2lnkrtTuEIn rd ξ lab τ RB ER μ EO EIg EDg EPO EP) (s : ℕ) :
    sr2lkrtPre (fun r => sr2lkrtGh (sr2lnkrtTuSlE ER) (sr2lnkrtTuKkE w ER) r ER.length) s =
      sr2lnkrtTuCE numI w ER s := by
  have hM : ∀ i < ER.length, sr2lnkrtTuKkE w ER i < numI * 2 ^ w := by
    intro i hi
    unfold sr2lnkrtTuKkE
    rw [sr2lnkrtTu_getD_eq _ hi]
    exact sr2lnkrtTu_fE_inner (hE.bnd _ (List.getElem_mem hi))
  have hzf : ∀ i < ER.length, sr2lnkrtTuZE numI w ER i =
      ((sr2lnkrtTuSlE ER i * (numI * 2 ^ w) + sr2lnkrtTuKkE w ER i : ℕ) : ℤ) := by
    intro i hi
    rw [sr2lnkrtTu_zE_get hi]
    unfold sr2lnkrtTuSlE sr2lnkrtTuKkE sr2lnkrtTuFE
    rw [sr2lnkrtTu_getD_eq _ hi]
  exact sr2lnkrtTu_pre_gh hM hzf hE.mono s

theorem sr2lnkrtTuBk_cl {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nPv}
    {F : Sr2lcFrame numR numJ nPv} {rd : Sr2lcRd numI w} {ξ : ℕ → ZMod (2 ^ w)}
    {lab : Sr2ltmLab numR numJ nPv} {nP τ SB : ℕ}
    {LR : List (ℕ × ℕ × (Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ)} {μ : ℕ → ℤ}
    {KEYS GOFF LPG APL LO : ℕ}
    (hL : Sr2lnkrtTuLIn inst π F rd ξ lab nP τ SB LR μ KEYS GOFF LPG APL LO) (s : ℕ) :
    sr2lkrtPre (fun r => sr2lkrtGh (sr2lnkrtTuSlL LR) (sr2lnkrtTuKkL LR) r LR.length) s =
      sr2lnkrtTuCL w LR s := by
  have hM : ∀ i < LR.length, sr2lnkrtTuKkL LR i < 2 ^ w := by
    intro i hi
    rw [sr2lnkrtTu_kkL_get hi]
    exact hL.bnd _ (List.getElem_mem hi)
  have hzf : ∀ i < LR.length, sr2lnkrtTuZL w LR i =
      ((sr2lnkrtTuSlL LR i * 2 ^ w + sr2lnkrtTuKkL LR i : ℕ) : ℤ) := by
    intro i hi
    rw [sr2lnkrtTu_zL_get hi, sr2lnkrtTu_slL_get hi, sr2lnkrtTu_kkL_get hi]
    rfl
  exact sr2lnkrtTu_pre_gh hM hzf hL.mono s

/-- **One tuple of the back end.** From the E and L phase bundles (at the final memory `μ` and at
the memory `μb` before the tuple loop), the item/entry facts of tuple `τ`, the padded `T` source
(`sT[i·(numJ+1)] = 0`, `sT[i·(numJ+1) + j + 1] = T(i, j)`), the `sig` table, and the tuple loop's
data `Sr2lnkrtTuTwDat μb μ` of this tuple: the tuple is in memory at `H`. -/
theorem sr2lnkrtTuBk_tupAt {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    {csr : SrListCsr inst μ0} {π : Fin numJ → Fin nPv} {F : Sr2lcFrame numR numJ nPv}
    {rd : Sr2lcRd numI w} {ξ ψ : ℕ → ZMod (2 ^ w)} {lab : Sr2ltmLab numR numJ nPv}
    {nP τ : ℕ} {μ μb : ℕ → ℤ}
    -- E side
    {RB nU nSE RECE : ℕ} {it : ℕ → ℕ → ℕ} {ER : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hEperm : ER.Perm (sr2lnkrtTuElList rd it nU))
    (hEmono : ∀ i j (hij : i ≤ j) (hj : j < ER.length),
      sr2lnkrtTuFE numI w (ER[i]'(by omega)) ≤ sr2lnkrtTuFE numI w ER[j])
    (hEG : Sr2lnkrtTuEG w nSE μ RECE ER) (hEGb : Sr2lnkrtTuEG w nSE μb RECE ER)
    (h0 : rd.eOff 0 = 0) (hEI : Sr2lnkrtTuElIt rd ξ lab τ RB it nU)
    (hinj : ∀ u < nU, ∀ u' < nU, it u 0 = it u' 0 → it u 1 = it u' 1 → u = u')
    (hRB : RB + lab.cR τ ≤ nSE)
    -- L side
    {SB nSL RECL : ℕ} {ent : List (Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ)}
    {LR : List (ℕ × ℕ × (Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ)}
    (hLR : Sr2lkrtLR csr) (hLI : Sr2lnkrtTuLlIt inst π F ξ ψ lab τ SB ent)
    (hnd : (ent.map fun e => (e.2.1, e.1.1, e.1.2.1)).Nodup)
    (hLperm : LR.Perm (sr2lnkrtTuLlList csr π F ξ ψ ent))
    (hLmono : ∀ i j (hij : i ≤ j) (hj : j < LR.length),
      sr2lnkrtTuFL w (LR[i]'(by omega)) ≤ sr2lnkrtTuFL w LR[j])
    (hLG : Sr2lnkrtTuLG nSL μ RECL LR) (hLGb : Sr2lnkrtTuLG nSL μb RECL LR)
    (hSB : SB + lab.cR τ * lab.cJ τ ≤ nSL)
    (hrpb : ∀ e ∈ ent, ∀ ρ < lab.cR τ, ∀ j' < lab.cJ τ, e.2.1 = SB + (ρ * lab.cJ τ + j') →
      ∀ g, (∃ p, (p, g) ∈ sr2ltmRL rd lab τ ρ) →
        μ (e.2.2.1 + g) = sr2lnkrtTuRpw (sr2ltmRp lab nP τ (e.1.1, e.1.2.1) g))
    -- T, sig
    {sT SIG : ℕ}
    (hsT : ∀ (i : Fin numI), μb (sT + i.val * (numJ + 1)) = 0 ∧
      ∀ j : Fin numJ, μb (sT + (i.val * (numJ + 1) + (j.val + 1))) = ((inst.T i j).val : ℤ))
    (hSIG : ∀ q (hq : q < (lab.sig τ).length), μ (SIG + q) = ((lab.sig τ)[q] : ℤ))
    -- the tuple's block and header
    {FREE H : ℕ}
    (hD : Sr2lnkrtTuTwDat μb μ FREE H numI (lab.cR τ) (lab.cJ τ) (numJ + 1) (lab.pop τ) SIG
      (lab.sig τ).length RB SB sT
      (sr2lnkrtTuEpK RECE ER.length + 6 * ER.length + 1 + 2 * nSE)
      (sr2lnkrtTuEpX RECE ER.length nSE + 2 * ER.length)
      (sr2lnkrtTuEpX RECE ER.length nSE + 3 * ER.length)
      (sr2lnkrtTuEpK RECE ER.length + ER.length)
      (sr2lnkrtTuEpX RECE ER.length nSE + 4 * ER.length)
      (RECL + 16 * LR.length + 6 * LR.length + 1 + 2 * nSL) (RECL + 16 * LR.length)
      (RECL + 16 * LR.length + LR.length) (RECL + 16 * LR.length + 2 * LR.length + 1 + nSL)
      (fun j' => (lab.jOf τ j').elim 0 fun j => j.val + 1)) :
    Sr2TupAt μ H (sr2ltmTup inst π F rd ξ lab nP τ) := by
  obtain ⟨dT, dEO, dLO, dH⟩ := hD
  have hE := sr2lnkrtTuEx_eIn (EO := FREE + numI * lab.cJ τ) hEperm hEmono hEG h0 hEI hinj hRB
    (fun ρ hρ => by
      rw [dEO ρ hρ, add_assoc _ RB ρ, hEGb.off (RB + ρ) (by omega), hEGb.off RB (by omega),
        hEG.off (RB + ρ) (by omega), hEG.off RB (by omega)])
  have hL := sr2lnkrtTuLx_lIn (LO := FREE + numI * lab.cJ τ + lab.cR τ + 1) hLR hLI hnd hLperm
    hLmono hLG hSB hrpb
    (fun idx hidx => by
      rw [dLO idx hidx, add_assoc _ SB idx, hLGb.off (SB + idx) (by omega),
        hLGb.off SB (by omega), hLG.off (SB + idx) (by omega), hLG.off SB (by omega)])
  have ce := sr2lnkrtTuBk_ce hE RB
  have cl := sr2lnkrtTuBk_cl hL SB
  have oE : μb (sr2lnkrtTuEpK RECE ER.length + 6 * ER.length + 1 + 2 * nSE + RB) =
      (sr2lnkrtTuCE numI w ER RB : ℤ) := by rw [hEGb.off _ (by omega), ce]
  have oL : μb (RECL + 16 * LR.length + 6 * LR.length + 1 + 2 * nSL + SB) =
      (sr2lnkrtTuCL w LR SB : ℤ) := by rw [hLGb.off _ (by omega), cl]
  obtain ⟨H0, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15⟩ := dH
  rw [oE] at H6 H7 H10
  rw [oL] at H9 H12
  refine sr2lnkrtTu_tupAt hE hL (fun i j' => ?_) hSIG
    ⟨H0, H1, H2, H3, H4, H5, by rw [H6]; push_cast; ring, by rw [H7]; push_cast; ring, H8,
      by rw [H9]; push_cast; ring, by rw [H10]; push_cast; ring, H11,
      by rw [H12]; push_cast; ring, H13, H14, H15⟩
  rw [dT i.val i.isLt j'.val j'.isLt]
  rcases hj : lab.jOf τ j'.val with _ | j
  · simp only [hj, Option.elim, Option.map_none, Option.getD_none, add_zero]
    simpa using (hsT i).1
  · simp only [hj, Option.elim, Option.map_some, Option.getD_some]
    exact (hsT i).2 j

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
# Nested kind RAM, wTups: the back end (`ModSr2LayNestedKindRamTuBe`)

Prefix `sr2lnkrtTuBe`.

**`sr2lnkrtTuBe_meets`**: `sr2lnkrtTuBeBody iEp iLp iTl`, args `sr2lnkrtTuBeA` =
`[nU, ITM, EOX, EI, ED, W, RECE, nSE, nE, EDG, LOFF, LVAL, numJ', PH, nSL, nT, TT, TUP, numI,
numJ + 1, sT]`. It runs the E phase at `RECE`, the L phase at `RECL = EpEnd`, and the tuple loop
at `FREE0 = LpEnd`; it returns the end `TEND` of the tuple blocks, and
`Sr2TupMemLoc μ' TUP TEND (sr2ltmTups inst π F rd ξ lab nP)`. The front-end tables (items,
entries, tuple table, padded `T`, `JOF`, `sig`, RPB words) are described by
**`Sr2lnkrtTuBeIn`**; they must lie in `[TUP + 1 + 16nT, RECE)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {numR numI numJ w nPv : ℕ}

def sr2lnkrtTuBeA (nU ITM EOX EI ED W RECE nSE nE EDG LOFF LVAL numJ' PH nSL nT TT TUP nI nJ1
    sT : ℕ) : List ℤ :=
  [nU, ITM, EOX, EI, ED, W, RECE, nSE, nE, EDG, LOFF, LVAL, numJ', PH, nSL, nT, TT, TUP, nI, nJ1,
    sT].map fun x : ℕ => (x : ℤ)

/-- Locals `21 mE, 22 RECL, 23 mL, 24 FREE0, 25 TEND`. -/
def sr2lnkrtTuBeBody (iEp iLp iTl : ℕ) : Stmt :=
  .call iEp [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] 21 ;;
  .set 22 (v 6 +' k 28 *' v 21 +' k 8 +' k 3 *' v 7) ;;
  .call iLp [v 8, v 9, v 10, v 11, v 12, v 13, v 5, v 22, v 14] 23 ;;
  .set 24 (v 22 +' k 22 *' v 23 +' k 8 +' k 3 *' v 14) ;;
  .call iTl [v 15, v 16, v 17, v 24, v 18, v 19, v 20,
    v 6 +' k 22 *' v 21 +' k 1 +' k 2 *' v 7,
    v 6 +' k 24 *' v 21 +' k 2 +' k 3 *' v 7,
    v 6 +' k 25 *' v 21 +' k 2 +' k 3 *' v 7,
    v 6 +' k 17 *' v 21,
    v 6 +' k 26 *' v 21 +' k 2 +' k 3 *' v 7,
    v 22 +' k 22 *' v 23 +' k 1 +' k 2 *' v 14,
    v 22 +' k 16 *' v 23,
    v 22 +' k 17 *' v 23,
    v 22 +' k 18 *' v 23 +' k 1 +' v 14] 25 ;;
  .set 0 (v 25)

/-- **The front-end tables** in memory `μ` (all below `RECE`, above the headers). -/
structure Sr2lnkrtTuBeIn (lim : Limits) (μ : ℕ → ℤ) {inst : SrListInst numR numI numJ w}
    {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv)
    (rd : Sr2lcRd numI w) (ξ ψ : ℕ → ZMod (2 ^ w)) (lab : Sr2ltmLab numR numJ nPv) (nP : ℕ)
    (nU ITM EOX EI ED RECE nSE nX nEr : ℕ) (it : ℕ → ℕ → ℕ)
    (nE EDG LOFF LVAL numJ' PH nSL : ℕ) (ed : ℕ → ℕ → ℕ) (lo hi : ℕ → ℕ) (lv ph : ℕ → ℤ)
    (ent : List (Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ))
    (TT TUP sT : ℕ) (RB SB JOF SIG : ℕ → ℕ) : Prop where
  -- the E phase inputs
  hIW : ((numI * 2 ^ w : ℕ) : ℤ) ≤ lim.word
  h2W : 2 * ((2 ^ w : ℕ) : ℤ) ≤ lim.word
  hITM : ITM + 4 * nU ≤ RECE
  hit : ∀ u < nU, ∀ f < 4, μ (ITM + 4 * u + f) = (it u f : ℤ) ∧ (it u f : ℤ) ≤ lim.word
  hsh : ∀ u < nU, it u 3 < 2 ^ w
  hvx : ∀ u < nU, it u 2 < nX
  hsl : ∀ u < nU, it u 0 < nSE
  hEOX : ∀ x ≤ nX, μ (EOX + x) = (sr2lnkrtTuElEox rd x : ℤ) ∧ sr2lnkrtTuElEox rd x ≤ nEr
  hmon : ∀ x < nX, sr2lnkrtTuElEox rd x ≤ sr2lnkrtTuElEox rd (x + 1)
  hEOXb : EOX + nX < RECE
  hEIb : EI + nEr ≤ RECE
  hEDb : ED + nEr ≤ RECE
  hv : ∀ q < nEr, μ (EI + q) = ((rd.eI q).val : ℤ) ∧ μ (ED + q) = ((rd.eD q).val : ℤ)
  -- the L phase inputs
  hRL : sr2lkrtRecList nE ed lo hi lv ph ((2 ^ w : ℕ) : ℤ) =
    (sr2lnkrtTuLlList csr π F ξ ψ ent).map sr2lnkrtTuLmRow
  hkb : ∀ e ∈ sr2lnkrtTuLlList csr π F ξ ψ ent, e.2.1 < 2 ^ w ∧ e.1 < nSL ∧
    (e.2.2.2 : ℤ) ≤ lim.word
  hRw : (numR : ℤ) ≤ lim.word ∧ (numJ : ℤ) ≤ lim.word
  hEDG : EDG + 9 * nE ≤ RECE
  hed : ∀ q < nE, ∀ f < 9, μ (EDG + 9 * q + f) = (ed q f : ℤ) ∧ (ed q f : ℤ) ≤ lim.word
  hL : ∀ q < nE, μ (LOFF + ed q 0 * numJ' + ed q 1) = (lo q : ℤ) ∧
    μ (LOFF + ed q 0 * numJ' + ed q 1 + 1) = (hi q : ℤ) ∧ lo q ≤ hi q ∧
    LOFF + ed q 0 * numJ' + ed q 1 + 1 < RECE ∧ LVAL + hi q ≤ RECE
  hlv : ∀ q < nE, ∀ c < hi q - lo q,
    μ (LVAL + lo q + c) = lv (lo q + c) ∧ 0 ≤ lv (lo q + c) ∧ lv (lo q + c) < ((2 ^ w : ℕ) : ℤ)
  hph : ∀ q < nE, ∀ f ∈ [7, 8], μ (PH + ed q f) = ph (ed q f) ∧ 0 ≤ ph (ed q f) ∧
    ph (ed q f) < ((2 ^ w : ℕ) : ℤ) ∧ PH + ed q f < RECE
  -- the tuple table, `T`, `JOF`, `sig`
  lay : TUP + 1 + 16 * lab.nT ≤ TT ∧ TT + 8 * lab.nT ≤ RECE ∧ TUP + 1 + 16 * lab.nT ≤ sT ∧
    sT + numI * (numJ + 1) ≤ RECE
  hnI : (numI : ℤ) ≤ lim.word
  tab : ∀ τ < lab.nT, μ (TT + 8 * τ) = lab.pop τ ∧ μ (TT + 8 * τ + 1) = lab.cR τ ∧
    μ (TT + 8 * τ + 2) = lab.cJ τ ∧ μ (TT + 8 * τ + 3) = JOF τ ∧ μ (TT + 8 * τ + 4) = SIG τ ∧
    μ (TT + 8 * τ + 5) = (lab.sig τ).length ∧ μ (TT + 8 * τ + 6) = RB τ ∧
    μ (TT + 8 * τ + 7) = SB τ
  small : ∀ τ < lab.nT, (lab.pop τ : ℤ) ≤ lim.word ∧ ((lab.sig τ).length : ℤ) ≤ lim.word
  cols : ∀ τ < lab.nT, TUP + 1 + 16 * lab.nT ≤ JOF τ ∧ JOF τ + lab.cJ τ ≤ RECE ∧
    ∀ j < lab.cJ τ, μ (JOF τ + j) = (((lab.jOf τ j).elim 0 fun j => j.val + 1 : ℕ) : ℤ)
  tv : ∀ q < numI * (numJ + 1), |μ (sT + q)| ≤ lim.word
  hsT : ∀ (i : Fin numI), μ (sT + i.val * (numJ + 1)) = 0 ∧
    ∀ j : Fin numJ, μ (sT + (i.val * (numJ + 1) + (j.val + 1))) = ((inst.T i j).val : ℤ)
  sig : ∀ τ < lab.nT, TUP + 1 + 16 * lab.nT ≤ SIG τ ∧ SIG τ + (lab.sig τ).length ≤ RECE ∧
    ∀ q (hq : q < (lab.sig τ).length), μ (SIG τ + q) = ((lab.sig τ)[q] : ℤ)
  -- items and entries per tuple
  h0 : rd.eOff 0 = 0
  elIt : ∀ τ < lab.nT, Sr2lnkrtTuElIt rd ξ lab τ (RB τ) it nU
  inj : ∀ u < nU, ∀ u' < nU, it u 0 = it u' 0 → it u 1 = it u' 1 → u = u'
  hRB : ∀ τ < lab.nT, RB τ + lab.cR τ ≤ nSE
  hLR : Sr2lkrtLR csr
  llIt : ∀ τ < lab.nT, Sr2lnkrtTuLlIt inst π F ξ ψ lab τ (SB τ) ent
  nd : (ent.map fun e => (e.2.1, e.1.1, e.1.2.1)).Nodup
  hSB : ∀ τ < lab.nT, SB τ + lab.cR τ * lab.cJ τ ≤ nSL
  rpb : ∀ τ < lab.nT, ∀ e ∈ ent, ∀ ρ < lab.cR τ, ∀ j' < lab.cJ τ,
    e.2.1 = SB τ + (ρ * lab.cJ τ + j') → ∀ g, (∃ p, (p, g) ∈ sr2ltmRL rd lab τ ρ) →
      TUP + 1 + 16 * lab.nT ≤ e.2.2.1 + g ∧ e.2.2.1 + g < RECE ∧
      μ (e.2.2.1 + g) = sr2lnkrtTuRpw (sr2ltmRp lab nP τ (e.1.1, e.1.2.1) g)

section gives

variable {lim : Limits} {σ : State}

theorem sr2lnkrtTuBe_gm {a : Expr} {y Z Y c : ℕ} (ha : a.Gives lim σ (Z : ℤ))
    (hy : σ.loc y = (Y : ℤ)) (hc : (c : ℤ) ≤ lim.word) (hw : Z + c * Y ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) : (a +' k c *' v y).Gives lim σ ((Z + c * Y : ℕ) : ℤ) := by
  have hb : ∀ n : ℕ, n ≤ lim.space → |(n : ℤ)| ≤ lim.word := fun n hn => by
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by exact_mod_cast hn) hsw
  exact sr2lkrt_gadd ha (sr2lkrt_gmul (z := ((c * Y : ℕ) : ℤ)) (sr2lkrt_gk hc) (sr2lkrt_gv hy)
    (by push_cast; ring) (hb _ (by omega))) (by push_cast; ring) (hb _ hw)

theorem sr2lnkrtTuBe_gk {a : Expr} {Z c : ℕ} (ha : a.Gives lim σ (Z : ℤ))
    (hc : (c : ℤ) ≤ lim.word) (hw : Z + c ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    (a +' k c).Gives lim σ ((Z + c : ℕ) : ℤ) := by
  have hb : ∀ n : ℕ, n ≤ lim.space → |(n : ℤ)| ≤ lim.word := fun n hn => by
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by exact_mod_cast hn) hsw
  exact sr2lkrt_gadd ha (sr2lkrt_gk hc) (by push_cast; ring) (hb _ hw)

theorem sr2lnkrtTuBe_gvv {a : Expr} {y Z Y : ℕ} (ha : a.Gives lim σ (Z : ℤ))
    (hy : σ.loc y = (Y : ℤ)) (hw : Z + Y ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    (a +' v y).Gives lim σ ((Z + Y : ℕ) : ℤ) := by
  have hb : ∀ n : ℕ, n ≤ lim.space → |(n : ℤ)| ≤ lim.word := fun n hn => by
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by exact_mod_cast hn) hsw
  exact sr2lkrt_gadd ha (sr2lkrt_gv hy) (by push_cast; ring) (hb _ hw)

end gives

macro "sr2lnkrtTuBe_l" : tactic => `(tactic| (simp (disch := (set_option lincert false in omega)) only
  [APSPResearch.Modular.SharedRows.sr2lkrt_upd_ne, APSPResearch.Modular.SharedRows.sr2lkrt_upd_eq,
   Light.frame, APSPResearch.Modular.SharedRows.sr2lnkrtTuBeA, List.map_cons, List.map_nil,
   List.getD_cons_succ, List.getD_cons_zero]) <;> first | rfl | (push_cast; ring))

/-- The start of the tuple blocks. -/
def sr2lnkrtTuBeF0 (RECE mE nSE mL nSL : ℕ) : ℕ :=
  sr2lnkrtTuLpEnd (sr2lnkrtTuEpEnd RECE mE nSE) mL nSL

/-- Time of the back end. -/
def sr2lnkrtTuBeT (nU mE nSE nE mL nSL nI : ℕ) (cR cJ : ℕ → ℕ) (nT : ℕ) : ℕ :=
  sr2lnkrtTuEpT nU mE nSE + sr2lnkrtTuLpT nE mL nSL + sr2lnkrtTuTlT nI cR cJ nT + 400

macro "sr2lnkrtTuBe_tm" : tactic => `(tactic| (simp only
  [APSPResearch.Modular.SharedRows.sr2lnkrtTuBeT,
  Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega))

set_option maxHeartbeats 16000000 in
/-- **The back end.** -/
theorem sr2lnkrtTuBe_meets {lim : Limits} {P : Program}
    {p iEp iLp iTl iEa iEb iEg iEs iEm iSort iFill iGp iPsd iSc iGa iSc2 iLa iRecs iE iTw iTcp
      iSh d : ℕ}
    (hp : P[p]? = some (sr2lnkrtTuBeBody iEp iLp iTl))
    (hEp : P[iEp]? = some (sr2lnkrtTuEpBody iEa iEb iEg))
    (hEa : P[iEa]? = some (sr2lnkrtTuEaBody iEs iSort))
    (hEb : P[iEb]? = some (sr2lnkrtTuEbBody iFill iGp iPsd))
    (hEg : P[iEg]? = some (sr2lnkrtTuEgBody iSc iGa iSc2))
    (hEs : P[iEs]? = some (sr2lnkrtTuEsBody iEm)) (hEm : P[iEm]? = some sr2lnkrtTuEmBody)
    (hsort : P[iSort]? = some APSPResearch.Frontier.h2q3sSortBody)
    (hF : P[iFill]? = some sr2lkrtFillBody) (hGp : P[iGp]? = some sr2lkrtGpBody)
    (hPsd : P[iPsd]? = some sr2lkrtPsdBody) (hSc : P[iSc]? = some sr2lnkrtTuScBody)
    (hGa : P[iGa]? = some sr2lkrtGatherBody) (hSc2 : P[iSc2]? = some sr2lnkrtTuSc2Body)
    (hLp : P[iLp]? = some (sr2lnkrtTuLpBody iLa iEb))
    (hLa : P[iLa]? = some (sr2lnkrtTuLaBody iRecs iSort))
    (hRecs : P[iRecs]? = some (sr2lkrtRecsBody iE)) (hE : P[iE]? = some sr2lkrtEdgeBody)
    (hTl : P[iTl]? = some (sr2lnkrtTuTlBody iTw)) (hTw : P[iTw]? = some (sr2lnkrtTuTwBody iTcp iSh))
    (hTcp : P[iTcp]? = some (sr2lkrtTcpBody iGa)) (hSh : P[iSh]? = some sr2lkrtShiftBody)
    (hd : d + 4 < lim.depth) (hS : Std lim) {μ : ℕ → ℤ}
    {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} {csr : SrListCsr inst μ0}
    {π : Fin numJ → Fin nPv} {F : Sr2lcFrame numR numJ nPv} {rd : Sr2lcRd numI w}
    {ξ ψ : ℕ → ZMod (2 ^ w)} {lab : Sr2ltmLab numR numJ nPv} {nP : ℕ}
    {nU ITM EOX EI ED RECE nSE nX nEr : ℕ} {it : ℕ → ℕ → ℕ}
    {nE EDG LOFF LVAL numJ' PH nSL : ℕ} {ed : ℕ → ℕ → ℕ} {lo hi : ℕ → ℕ} {lv ph : ℕ → ℤ}
    {ent : List (Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ)} {TT TUP sT : ℕ} {RB SB JOF SIG : ℕ → ℕ}
    (hin : Sr2lnkrtTuBeIn lim μ csr π F rd ξ ψ lab nP nU ITM EOX EI ED RECE nSE nX nEr it
      nE EDG LOFF LVAL numJ' PH nSL ed lo hi lv ph ent TT TUP sT RB SB JOF SIG)
    (hsp : sr2lnkrtTuTlFr (sr2lnkrtTuBeF0 RECE (sr2lnkrtTuElList rd it nU).length nSE
      (sr2lnkrtTuLlList csr π F ξ ψ ent).length nSL) numI lab.cR lab.cJ lab.nT ≤ lim.space) :
    Meets lim P p d (sr2lnkrtTuBeA nU ITM EOX EI ED (2 ^ w) RECE nSE nE EDG LOFF LVAL numJ' PH nSL
        lab.nT TT TUP numI (numJ + 1) sT) μ
      (sr2lnkrtTuBeT nU (sr2lnkrtTuElList rd it nU).length nSE nE
        (sr2lnkrtTuLlList csr π F ξ ψ ent).length nSL numI lab.cR lab.cJ lab.nT)
      fun r μ' =>
        r = (sr2lnkrtTuTlFr (sr2lnkrtTuBeF0 RECE (sr2lnkrtTuElList rd it nU).length nSE
          (sr2lnkrtTuLlList csr π F ξ ψ ent).length nSL) numI lab.cR lab.cJ lab.nT : ℤ) ∧
        TUP ≤ sr2lnkrtTuTlFr (sr2lnkrtTuBeF0 RECE (sr2lnkrtTuElList rd it nU).length nSE
          (sr2lnkrtTuLlList csr π F ξ ψ ent).length nSL) numI lab.cR lab.cJ lab.nT ∧
        (∀ a < TUP, μ' a = μ a) ∧
        Sr2TupMemLoc μ' TUP (sr2lnkrtTuTlFr (sr2lnkrtTuBeF0 RECE
          (sr2lnkrtTuElList rd it nU).length nSE (sr2lnkrtTuLlList csr π F ξ ψ ent).length nSL)
          numI lab.cR lab.cJ lab.nT) (sr2ltmTups inst π F rd ξ lab nP) := by
  obtain ⟨mE, hmE⟩ : ∃ m, (sr2lnkrtTuElList rd it nU).length = m := ⟨_, rfl⟩
  obtain ⟨mL, hmL⟩ : ∃ m, (sr2lnkrtTuLlList csr π F ξ ψ ent).length = m := ⟨_, rfl⟩
  rw [hmE, hmL] at hsp ⊢
  set RECL := sr2lnkrtTuEpEnd RECE mE nSE with hRECL
  set F0 := sr2lnkrtTuBeF0 RECE mE nSE mL nSL with hF0
  set Fr := sr2lnkrtTuTlFr F0 numI lab.cR lab.cJ with hFr
  have hF0e : F0 = RECL + 22 * mL + 8 + 3 * nSL := rfl
  have hRLe : RECL = RECE + 28 * mE + 8 + 3 * nSE := rfl
  have hFm : ∀ τ τ', τ ≤ τ' → Fr τ ≤ Fr τ' := fun _ _ h => sr2lnkrtTuTlFr_mono F0 numI _ _ h
  have hF00 : ∀ τ, F0 ≤ Fr τ := fun τ => hFm 0 τ (Nat.zero_le τ)
  have hFs := hF00 lab.nT
  have hsw := hS.space_le
  have hc := hS.const_le
  obtain ⟨hl1, hl2, hl3, hl4⟩ := hin.lay
  have kw : ∀ c : ℕ, c ≤ 100 → ((c : ℕ) : ℤ) ≤ lim.word := fun c hc' => by
    have : ((c : ℕ) : ℤ) ≤ 100 := by exact_mod_cast hc'
    omega
  refine Meets.of_body hp ?_
  unfold sr2lnkrtTuBeBody
  -- the E phase
  have hEpM := sr2lnkrtTuEp_meets (d := d + 1) hEp hEa hEb hEg hEs hEm hsort hF hGp hPsd hSc hGa
    hSc2 (by omega) hS (μ := μ) (REC := RECE) (nS := nSE) (nX := nX) (nE := nEr) (rd := rd) it
    hin.hIW hin.h2W hin.hITM hin.hit hin.hsh hin.hvx hin.hsl hin.hEOX hin.hmon hin.hEOXb hin.hEIb
    hin.hEDb hin.hv (by rw [hmE]; unfold sr2lnkrtTuEpEnd; omega)
  rw [hmE] at hEpM
  refine Ends.callThen hEpM (fun r μ1 ⟨hr1, ER, hEperm, hEmono, hEG1, hf1⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTuBe_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTuBe_l))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTuBe_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTuBe_l))
        (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTuBe_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTuBe_l))
          (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTuBe_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTuBe_l))
            sr2lkrt_argsN))))))))
    (by omega) (by sr2lnkrtTuBe_tm)
  subst hr1
  have hERl : ER.length = mE := by rw [hEperm.length_eq, hmE]
  have t1 : ∀ x, x < RECE → μ1 x = μ x := fun x hx => hf1 x (Or.inl hx)
  -- RECL
  refine Ends.setValThen (RECL : ℤ) ?_
    (sr2lnkrtTuBe_gm (sr2lnkrtTuBe_gk (sr2lnkrtTuBe_gm (sr2lkrt_gv (by sr2lnkrtTuBe_l))
      (by sr2lnkrtTuBe_l) (kw 28 (by norm_num)) (by omega) hsw) (kw 8 (by norm_num))
      (by omega) hsw) (by sr2lnkrtTuBe_l) (kw 3 (by norm_num)) (by omega) hsw)
    (by sr2lnkrtTuBe_tm)
  -- the L phase
  have hLpM := sr2lnkrtTuLp_meets (d := d + 1) hLp hLa hEb hRecs hE hsort hF hGp hPsd (by omega) hS
    (μ := μ1) (REC := RECL) (nS := nSL) (numJ' := numJ') (LOFF := LOFF) (LVAL := LVAL) (PH := PH)
    (EDG := EDG) (nE := nE)
    ed lo hi lv ph (sr2lnkrtTuLlList csr π F ξ ψ ent) hin.hRL hin.hkb hin.hRw hin.h2W
    (by have := hin.hEDG; omega)
    (fun q hq f hf => by
      rw [t1 _ (by have := hin.hEDG; omega)]; exact hin.hed q hq f hf)
    (fun q hq => by
      obtain ⟨a1, a2, a3, a4, a5⟩ := hin.hL q hq
      exact ⟨by rw [t1 _ (by omega)]; exact a1, by rw [t1 _ (by omega)]; exact a2, a3,
        by omega, by omega⟩)
    (fun q hq c hc' => by
      obtain ⟨-, -, a3, -, a5⟩ := hin.hL q hq
      rw [t1 _ (by omega)]; exact hin.hlv q hq c hc')
    (fun q hq f hf => by
      obtain ⟨a1, a2, a3, a4⟩ := hin.hph q hq f hf
      exact ⟨by rw [t1 _ a4]; exact a1, a2, a3, by omega⟩)
    (by rw [hmL]; show F0 ≤ _; omega)
  rw [hmL] at hLpM
  refine Ends.callThen hLpM (fun r μ2 ⟨hr2, LR, hLperm, hLmono, hLG2, hf2⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTuBe_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTuBe_l))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTuBe_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTuBe_l))
        (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTuBe_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTuBe_l))
          (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTuBe_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTuBe_l))
            (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTuBe_l)) sr2lkrt_argsN)))))))))
    (by omega) (by sr2lnkrtTuBe_tm)
  subst hr2
  have hLRl : LR.length = mL := by rw [hLperm.length_eq, hmL]
  have t2 : ∀ x, x < RECL → μ2 x = μ1 x := fun x hx => hf2 x (Or.inl hx)
  -- FREE0
  refine Ends.setValThen (F0 : ℤ) ?_
    (sr2lnkrtTuBe_gm (sr2lnkrtTuBe_gk (sr2lnkrtTuBe_gm (sr2lkrt_gv (by sr2lnkrtTuBe_l))
      (by sr2lnkrtTuBe_l) (kw 22 (by norm_num)) (by omega) hsw) (kw 8 (by norm_num))
      (by omega) hsw) (by sr2lnkrtTuBe_l) (kw 3 (by norm_num)) (by omega) hsw)
    (by sr2lnkrtTuBe_tm)
  -- the tuple loop
  have gc : ∀ {e : Expr} {σ : State} {a b : ℕ}, a = b → e.Gives lim σ (a : ℤ) →
      e.Gives lim σ (b : ℤ) := fun h g => h ▸ g
  have hEK : sr2lnkrtTuEpK RECE ER.length = RECE + 16 * mE := by unfold sr2lnkrtTuEpK; rw [hERl]
  have hEX : sr2lnkrtTuEpX RECE ER.length nSE = RECE + 22 * mE + 2 + 3 * nSE := by
    unfold sr2lnkrtTuEpX; rw [hERl]
  have hnT1 : TUP + 1 + 16 * lab.nT ≤ RECE := by omega
  have preE : ∀ s, sr2lkrtPre (fun r => sr2lkrtGh (sr2lnkrtTuSlE ER) (sr2lnkrtTuKkE w ER) r
      ER.length) s ≤ mE := fun s => hERl ▸ sr2lnkrtTuEb_pre_le _ _ s ER.length
  have preL : ∀ s, sr2lkrtPre (fun r => sr2lkrtGh (sr2lnkrtTuSlL LR) (sr2lnkrtTuKkL LR) r
      LR.length) s ≤ mL := fun s => hLRl ▸ sr2lnkrtTuEb_pre_le _ _ s LR.length
  have hTlM := sr2lnkrtTuTl_meets (d := d + 1) hTl hTw hTcp hGa hSh (by omega) (μ := μ2)
    (nT := lab.nT) (TT := TT) (TUP := TUP) (FREE0 := F0) (nI := numI) (nJ1 := numJ + 1) (sT := sT)
    (OFFE := sr2lnkrtTuEpK RECE ER.length + 6 * ER.length + 1 + 2 * nSE)
    (EIg := sr2lnkrtTuEpX RECE ER.length nSE + 2 * ER.length)
    (EDg := sr2lnkrtTuEpX RECE ER.length nSE + 3 * ER.length)
    (EPO := sr2lnkrtTuEpK RECE ER.length + ER.length)
    (EP := sr2lnkrtTuEpX RECE ER.length nSE + 4 * ER.length)
    (OFFL := RECL + 16 * LR.length + 6 * LR.length + 1 + 2 * nSL) (KL := RECL + 16 * LR.length)
    (GOL := RECL + 16 * LR.length + LR.length)
    (LPGL := RECL + 16 * LR.length + 2 * LR.length + 1 + nSL)
    lab.pop lab.cR lab.cJ JOF SIG (fun τ => (lab.sig τ).length) RB SB
    (fun τ j' => (lab.jOf τ j').elim 0 fun j => j.val + 1)
    ⟨hl1, by omega⟩ (by omega) hsw
    (fun τ hτ => by
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := hin.tab τ hτ
      have e : ∀ f < 8, μ2 (TT + 8 * τ + f) = μ (TT + 8 * τ + f) := fun f hf => by
        rw [t2 _ (by omega), t1 _ (by omega)]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show TT + 8 * τ = TT + 8 * τ + 0 from rfl, e 0 (by omega)]; exact a0
      · rw [e 1 (by omega)]; exact a1
      · rw [e 2 (by omega)]; exact a2
      · rw [e 3 (by omega)]; exact a3
      · rw [e 4 (by omega)]; exact a4
      · rw [e 5 (by omega)]; exact a5
      · rw [e 6 (by omega)]; exact a6
      · rw [e 7 (by omega)]; exact a7)
    (fun τ hτ μc hμc => by
      have ch : ∀ x, TUP + 1 + 16 * lab.nT ≤ x → x < RECE → μc x = μ x := fun x h1 h2 => by
        rw [hμc x ⟨by omega, Or.inr h1⟩, t2 _ (by omega), t1 _ h2]
      have chE : ∀ x, RECE ≤ x → x < RECL → μc x = μ1 x := fun x h1 h2 => by
        rw [hμc x ⟨by omega, Or.inr (by omega)⟩, t2 _ h2]
      have chL : ∀ x, RECL ≤ x → x < F0 → μc x = μ2 x := fun x h1 h2 =>
        hμc x ⟨h2, Or.inr (by omega)⟩
      have hFτ := hF00 τ
      have hFτ1 := hFm (τ + 1) lab.nT hτ
      have hsucc : Fr (τ + 1) = sr2lnkrtTuTwEnd (Fr τ) numI (lab.cR τ) (lab.cJ τ) := rfl
      obtain ⟨c1, c2, c3⟩ := hin.cols τ hτ
      obtain ⟨s1, s2, -⟩ := hin.sig τ hτ
      have hRBτ := hin.hRB τ hτ
      have hSBτ := hin.hSB τ hτ
      have ab : ∀ z : ℤ, 0 ≤ z → z ≤ lim.space → |z| ≤ lim.word := fun z h1 h2 => by
        rw [abs_of_nonneg h1]; omega
      have oE : ∀ ρ ≤ lab.cR τ, μc (sr2lnkrtTuEpK RECE ER.length + 6 * ER.length + 1 + 2 * nSE +
          RB τ + ρ) = (sr2lkrtPre (fun r => sr2lkrtGh (sr2lnkrtTuSlE ER) (sr2lnkrtTuKkE w ER) r
            ER.length) (RB τ + ρ) : ℤ) := fun ρ hρ => by
        rw [chE _ (by omega) (by rw [hEK]; omega), add_assoc _ (RB τ) ρ]
        exact hEG1.off _ (by omega)
      have oL : ∀ idx ≤ lab.cR τ * lab.cJ τ, μc (RECL + 16 * LR.length + 6 * LR.length + 1 +
          2 * nSL + SB τ + idx) = (sr2lkrtPre (fun r => sr2lkrtGh (sr2lnkrtTuSlL LR)
            (sr2lnkrtTuKkL LR) r LR.length) (SB τ + idx) : ℤ) := fun idx hidx => by
        rw [chL _ (by omega) (by rw [hLRl]; omega), add_assoc _ (SB τ) idx]
        exact hLG2.off _ (by omega)
      have oE0 := oE 0 (by omega)
      have oL0 := oL 0 (by omega)
      simp only [Nat.add_zero] at oE0 oL0
      have pE := preE (RB τ)
      have pL := preL (SB τ)
      have hFτ' : F0 ≤ sr2lnkrtTuTlFr F0 numI lab.cR lab.cJ τ := hFτ
      have hTT := hin.lay
      have hnT : τ + 1 ≤ lab.nT := hτ
      have L1 : TUP + 1 + 16 * τ + 16 ≤ sr2lnkrtTuTlFr F0 numI lab.cR lab.cJ τ := by omega
      refine ⟨⟨L1, by omega, by omega, by rw [hEK]; omega, by rw [hLRl]; omega,
        by rw [← hsucc]; omega⟩, hsw, ⟨hin.hnI, (hin.small τ hτ).1, by push_cast; omega,
        (hin.small τ hτ).2, by rw [hEX]; push_cast; omega, by rw [hLRl]; push_cast; omega⟩,
        fun j hj => ⟨by rw [ch _ (by omega) (by omega)]; exact c3 j hj, ?_⟩,
        fun q hq => by rw [ch _ (by omega) (by omega)]; exact hin.tv q hq,
        fun ρ hρ => ?_, fun idx hidx => ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
      · rcases lab.jOf τ j with _ | j0
        · simp
        · simp only [Option.elim]; omega
      · rw [oE ρ hρ]; have := preE (RB τ + ρ); constructor
        · positivity
        · push_cast; omega
      · rw [oL idx hidx]; have := preL (SB τ + idx); constructor
        · positivity
        · push_cast; omega
      · rw [oE0]; exact ab _ (by positivity) (by rw [hEX]; push_cast; omega)
      · rw [oE0]; exact ab _ (by positivity) (by rw [hEX]; push_cast; omega)
      · rw [oE0]; exact ab _ (by positivity) (by rw [hEK]; push_cast; omega)
      · rw [oL0]; exact ab _ (by positivity) (by push_cast; omega)
      · rw [oL0]; exact ab _ (by positivity) (by push_cast; omega))
    (fun τ hτ => by
      have hRBτ := hin.hRB τ hτ
      have hSBτ := hin.hSB τ hτ
      refine ⟨fun q hq => ⟨by omega, by omega⟩, fun ρ hρ => ⟨by rw [hEK]; omega, by
        rw [hEK]; omega⟩, fun idx hidx => ⟨by rw [hLRl]; omega, by omega⟩⟩)
  refine Ends.callThen hTlM (fun r μ3 ⟨hr3, hT3, hdat, hf3⟩ => ?_) ?_ (by omega)
    (by sr2lnkrtTuBe_tm)
  rotate_left
  · refine sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTuBe_l)) ?_
    refine sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTuBe_l)) ?_
    refine sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTuBe_l)) ?_
    refine sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTuBe_l)) ?_
    refine sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTuBe_l)) ?_
    refine sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTuBe_l)) ?_
    refine sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTuBe_l)) ?_
    refine sr2lkrt_argsC (gc (a := RECE + 22 * mE + 1 + 2 * nSE) (by rw [hEK, hERl]; ring) (sr2lnkrtTuBe_gm (sr2lnkrtTuBe_gk
      (sr2lnkrtTuBe_gm (sr2lkrt_gv (by sr2lnkrtTuBe_l)) (by sr2lnkrtTuBe_l) (kw 22 (by norm_num))
        (by omega) hsw) (kw 1 (by norm_num)) (by omega) hsw) (by sr2lnkrtTuBe_l)
      (kw 2 (by norm_num)) (by omega) hsw)) ?_
    refine sr2lkrt_argsC (gc (a := RECE + 24 * mE + 2 + 3 * nSE) (by rw [hEX, hERl]; ring) (sr2lnkrtTuBe_gm (sr2lnkrtTuBe_gk
      (sr2lnkrtTuBe_gm (sr2lkrt_gv (by sr2lnkrtTuBe_l)) (by sr2lnkrtTuBe_l) (kw 24 (by norm_num))
        (by omega) hsw) (kw 2 (by norm_num)) (by omega) hsw) (by sr2lnkrtTuBe_l)
      (kw 3 (by norm_num)) (by omega) hsw)) ?_
    refine sr2lkrt_argsC (gc (a := RECE + 25 * mE + 2 + 3 * nSE) (by rw [hEX, hERl]; ring) (sr2lnkrtTuBe_gm (sr2lnkrtTuBe_gk
      (sr2lnkrtTuBe_gm (sr2lkrt_gv (by sr2lnkrtTuBe_l)) (by sr2lnkrtTuBe_l) (kw 25 (by norm_num))
        (by omega) hsw) (kw 2 (by norm_num)) (by omega) hsw) (by sr2lnkrtTuBe_l)
      (kw 3 (by norm_num)) (by omega) hsw)) ?_
    refine sr2lkrt_argsC (gc (a := RECE + 17 * mE) (by rw [hEK, hERl]; ring) (sr2lnkrtTuBe_gm
      (sr2lkrt_gv (by sr2lnkrtTuBe_l)) (by sr2lnkrtTuBe_l) (kw 17 (by norm_num)) (by omega) hsw)) ?_
    refine sr2lkrt_argsC (gc (a := RECE + 26 * mE + 2 + 3 * nSE) (by rw [hEX, hERl]; ring) (sr2lnkrtTuBe_gm (sr2lnkrtTuBe_gk
      (sr2lnkrtTuBe_gm (sr2lkrt_gv (by sr2lnkrtTuBe_l)) (by sr2lnkrtTuBe_l) (kw 26 (by norm_num))
        (by omega) hsw) (kw 2 (by norm_num)) (by omega) hsw) (by sr2lnkrtTuBe_l)
      (kw 3 (by norm_num)) (by omega) hsw)) ?_
    refine sr2lkrt_argsC (gc (a := RECL + 22 * mL + 1 + 2 * nSL) (by rw [hLRl]; ring) (sr2lnkrtTuBe_gm (sr2lnkrtTuBe_gk
      (sr2lnkrtTuBe_gm (sr2lkrt_gv (by sr2lnkrtTuBe_l)) (by sr2lnkrtTuBe_l) (kw 22 (by norm_num))
        (by omega) hsw) (kw 1 (by norm_num)) (by omega) hsw) (by sr2lnkrtTuBe_l)
      (kw 2 (by norm_num)) (by omega) hsw)) ?_
    refine sr2lkrt_argsC (gc (a := RECL + 16 * mL) (by rw [hLRl]) (sr2lnkrtTuBe_gm
      (sr2lkrt_gv (by sr2lnkrtTuBe_l)) (by sr2lnkrtTuBe_l) (kw 16 (by norm_num)) (by omega) hsw)) ?_
    refine sr2lkrt_argsC (gc (a := RECL + 17 * mL) (by rw [hLRl]; ring) (sr2lnkrtTuBe_gm
      (sr2lkrt_gv (by sr2lnkrtTuBe_l)) (by sr2lnkrtTuBe_l) (kw 17 (by norm_num)) (by omega) hsw)) ?_
    refine sr2lkrt_argsC (gc (a := RECL + 18 * mL + 1 + nSL) (by rw [hLRl]; ring) (sr2lnkrtTuBe_gvv (sr2lnkrtTuBe_gk
      (sr2lnkrtTuBe_gm (sr2lkrt_gv (by sr2lnkrtTuBe_l)) (by sr2lnkrtTuBe_l) (kw 18 (by norm_num))
        (by omega) hsw) (kw 1 (by norm_num)) (by omega) hsw) (by sr2lnkrtTuBe_l) (by omega) hsw))
      sr2lkrt_argsN
  subst hr3
  refine Ends.setLast ?_ trivial (by sr2lnkrtTuBe_tm)
  have hTE : F0 ≤ Fr lab.nT := hFs
  have hlow : ∀ x, x < RECE → TUP + 1 + 16 * lab.nT ≤ x → μ3 x = μ x := fun x h1 h2 => by
    rw [hf3 x (Or.inl ⟨by omega, Or.inr h2⟩), t2 x (by omega), t1 x h1]
  have hEGv : ∀ μ'' : ℕ → ℤ, (∀ a, TUP ≤ a → a < Fr lab.nT → μ'' a = μ3 a) →
      Sr2lnkrtTuEG w nSE μ'' RECE ER := fun μ'' hag =>
    sr2lnkrtTuBk_egCongr hEG1 fun x h1 h2 => by
      have h2' : x < RECL := by rw [hERl] at h2; exact h2
      rw [hag x (by omega) (by omega), hf3 x (Or.inl ⟨by omega, Or.inr (by omega)⟩), t2 x h2']
  have hEG2 : Sr2lnkrtTuEG w nSE μ2 RECE ER := sr2lnkrtTuBk_egCongr hEG1 fun x _ hx =>
    t2 x (by rw [hERl] at hx; exact hx)
  simp only [Expr.val, Function.update_self]
  refine ⟨by simp <;> rfl, by omega, fun a ha => ?_, fun μ'' hag => ?_⟩
  · rw [hf3 a (Or.inl ⟨by omega, Or.inl ha⟩), t2 a (by omega), t1 a (by omega)]
  have hv : ∀ x, x < RECE → TUP + 1 + 16 * lab.nT ≤ x → μ'' x = μ x := fun x h1 h2 => by
    rw [hag x (by omega) (by omega), hlow x h1 h2]
  refine ⟨by rw [hag TUP le_rfl (by omega), hT3, sr2ltm_len], fun t ht => ?_⟩
  rw [sr2ltm_get]
  have ht' : t < lab.nT := by simpa using ht
  have hLGv : Sr2lnkrtTuLG nSL μ'' RECL LR := sr2lnkrtTuBk_lgCongr hLG2 fun x h1 h2 => by
    have h2' : x < F0 := by rw [hLRl] at h2; exact h2
    rw [hag x (by omega) (by omega), hf3 x (Or.inl ⟨h2', Or.inr (by omega)⟩)]
  have hFt := hF00 t
  have hFt1 := hFm (t + 1) lab.nT ht'
  have hsucc : Fr (t + 1) = sr2lnkrtTuTwEnd (Fr t) numI (lab.cR t) (lab.cJ t) := rfl
  refine sr2lnkrtTuBk_tupAt (μb := μ2) hEperm hEmono (hEGv μ'' hag) hEG2 hin.h0 (hin.elIt t ht')
    hin.inj (hin.hRB t ht') hin.hLR (hin.llIt t ht') hin.nd hLperm hLmono hLGv hLG2
    (hin.hSB t ht') (fun e he ρ hρ j' hj' hs g hg => ?_) (fun i => ?_) (fun q hq => ?_)
    (sr2lnkrtTuTw_dat_congr (hdat t ht') (fun x h1 h2 => ?_) (fun x h1 h2 => ?_))
  · obtain ⟨r1, r2, r3⟩ := hin.rpb t ht' e he ρ hρ j' hj' hs g hg
    rw [hv _ r2 r1]; exact r3
  · have hi : (i.val + 1) * (numJ + 1) ≤ numI * (numJ + 1) := Nat.mul_le_mul_right _ i.isLt
    rw [add_mul, one_mul] at hi
    obtain ⟨s1, s2⟩ := hin.hsT i
    refine ⟨by rw [t2 _ (by omega), t1 _ (by omega)]; exact s1, fun j => ?_⟩
    have := j.isLt
    rw [t2 _ (by omega), t1 _ (by omega)]; exact s2 j
  · obtain ⟨s1, s2, s3⟩ := hin.sig t ht'
    rw [hv _ (by omega) (by omega)]; exact s3 q hq
  · have e1 : sr2lnkrtTuTlFr F0 numI lab.cR lab.cJ t = Fr t := rfl
    have e2 : sr2lnkrtTuTlFr F0 numI lab.cR lab.cJ lab.nT = Fr lab.nT := rfl
    have e3 : sr2lnkrtTuTwEnd (sr2lnkrtTuTlFr F0 numI lab.cR lab.cJ t) numI (lab.cR t) (lab.cJ t)
        ≤ sr2lnkrtTuTlFr F0 numI lab.cR lab.cJ lab.nT := hFt1
    exact hag x (by omega) (by omega)
  · have e2 : sr2lnkrtTuTlFr F0 numI lab.cR lab.cJ lab.nT = Fr lab.nT := rfl
    exact hag x (by omega) (by omega)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups assembly: the generic stage chain (`ModSr2LayNestedKindRamTuAsChain`)

Prefix `sr2lnkrtTuAs`. A writer body is `call p0 a0 ;; call p1 a1 ;; ... ;; fin`. With an indexed invariant `Inv : ℕ → mem → Prop`
(`Inv k` = "stages `< k` ran"; cumulative, so it carries all earlier stage posts), **`sr2lnkrtTuAs_chain`** turns one `Meets` per stage
(`∀ μ, Inv (k+i) μ → Meets .. (st[i]) μ T_i (fun r μ' => Inv (k+i+1) μ')`) plus a tail `fin` into the whole tail, time
`Σ (args.length + 2 + T_i) + Tfin`. **`sr2lnkrtTuAs_lastRet`**: a final bare `call` that RETURNS the callee's result in local 0
(the back end returns `TEND`, so the body must NOT end with `set 0 0`; `sr2lnkrtTuAs_last` is for the zero-returning case).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A stage: procedure index, constant arguments, time. -/
abbrev Sr2lnkrtTuAsStg := ℕ × List ℤ × ℕ

/-- The straight-line body of the stages followed by `fin`. -/
def sr2lnkrtTuAsBody : List Sr2lnkrtTuAsStg → Stmt → Stmt
  | [], fin => fin
  | s :: l, fin => sr2lnkrtTuChASeqCall s.1 s.2.1 ;; sr2lnkrtTuAsBody l fin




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
# Nested kind RAM, wTups chain A: the `2^{|NS|}` and `cJ` rules (`ModSr2LayNestedKindRamTuChACn`)

Prefix `sr2lnkrtTuChACn`. Generic. Rules for the per-tuple counts that the CR/CN/CJ stages evaluate from a position builder:
* `sr2lnkrtTuChACnE ℓ lm eS`: `2^{|S|}` (the `ON` sizes, `S = NS`);
* `sr2lnkrtTuChACjE ℓ lm lSL lAO eS`: `SL * (AO * 2^{|S|})` (`cJ`, with `SL = numJ / nP + 1` and `AO = nPv / PA + 1` header slots).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- **`2^{|S|}`.** -/
def sr2lnkrtTuChACnE (ℓ lm : ℕ) (eS : ℕ → ℕ → Sr2lnkrexE) : Sr2lnkrexE :=
  lett (sr2lnkrtTuNxCt ℓ lm eS) (pow2 (v ℓ))

/-- **`cJ`**: `SL * (AO * 2^{|S|})`. -/
def sr2lnkrtTuChACjE (ℓ lm lSL lAO : ℕ) (eS : ℕ → ℕ → Sr2lnkrexE) : Sr2lnkrexE :=
  lett (sr2lnkrtTuNxCt ℓ lm eS) (mul (v lSL) (mul (v lAO) (pow2 (v ℓ))))

/-- Time of the count then `2^`. -/
def sr2lnkrtTuChACnT (m tS Cb : ℕ) : ℕ := sr2lnkrtTuNxCtT m tS + 30 * Cb + 200

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 2000000 in
/-- **The `2^{|S|}` rule.** -/
theorem sr2lnkrtTuChACn_rule {env : List ℕ} {ℓ lm m tS Cb : ℕ}
    {eS : ℕ → ℕ → Sr2lnkrexE} (s : ℕ → Bool) (hℓ : env.length = ℓ) (hlm : lm < ℓ)
    (vm : env.getD lm 0 = m)
    (hS : Sr2lnkrtTuNxB W S PB D ν eS env m (fun p => if s p then 1 else 0) tS)
    (hCb : ((range m).filter fun p => s p).card ≤ Cb)
    (hW : ((2 ^ Cb + Cb + m + 4 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuChACnE ℓ lm eS) env
      (2 ^ ((range m).filter fun p => s p).card) (sr2lnkrtTuChACnT m tS Cb) := by
  set ct := ((range m).filter fun p => s p).card with hct
  have h2c : 2 ^ ct ≤ 2 ^ Cb := Nat.pow_le_pow_right (by norm_num) hCb
  have hWn : ∀ y : ℕ, y ≤ 2 ^ Cb + Cb + m + 4 → (y : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast hy) hW
  have hK1 : 1 ≤ 2 ^ Cb := Nat.one_le_two_pow
  have hK2 : 1 ≤ 2 ^ ct := Nat.one_le_two_pow
  have hm1 : (m : ℤ) + 1 ≤ W := by have := hWn (m + 1) (by omega); exact_mod_cast this
  have g1 := sr2lnkrtTuNx_ct (W := W) (S := S) (PB := PB) (D := D) (ν := ν) s hℓ hlm vm hm1
    (hS.two hℓ)
  have gc := sr2lnkrtTuNx_vb (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) [ct]
    (i := 0) (k := ℓ) (y := ct) (by omega) (by simp) rfl (hWn ct (by omega))
  have gw := pow2 gc (hWn _ (by omega))
  refine (lett g1 gw).mono ?_
  unfold sr2lnkrtTuChACnT
  omega

set_option maxHeartbeats 2000000 in
/-- **The `cJ` rule.** -/
theorem sr2lnkrtTuChACj_rule {env : List ℕ} {ℓ lm lSL lAO m tS Cb SL AO : ℕ}
    {eS : ℕ → ℕ → Sr2lnkrexE} (s : ℕ → Bool) (hℓ : env.length = ℓ) (hlm : lm < ℓ)
    (hlS : lSL < ℓ) (hlA : lAO < ℓ)
    (vm : env.getD lm 0 = m) (vSL : env.getD lSL 0 = SL) (vAO : env.getD lAO 0 = AO)
    (hS : Sr2lnkrtTuNxB W S PB D ν eS env m (fun p => if s p then 1 else 0) tS)
    (hCb : ((range m).filter fun p => s p).card ≤ Cb)
    (hW : ((2 ^ Cb + Cb + m + 4 + SL + AO + AO * 2 ^ Cb + SL * (AO * 2 ^ Cb) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuChACjE ℓ lm lSL lAO eS) env
      (SL * (AO * 2 ^ ((range m).filter fun p => s p).card)) (sr2lnkrtTuChACnT m tS Cb + 100) := by
  set ct := ((range m).filter fun p => s p).card with hct
  have h2c : 2 ^ ct ≤ 2 ^ Cb := Nat.pow_le_pow_right (by norm_num) hCb
  have m1 : AO * 2 ^ ct ≤ AO * 2 ^ Cb := Nat.mul_le_mul_left _ h2c
  have m2 : SL * (AO * 2 ^ ct) ≤ SL * (AO * 2 ^ Cb) := Nat.mul_le_mul_left _ m1
  have hWn : ∀ y : ℕ, y ≤ 2 ^ Cb + Cb + m + 4 + SL + AO + AO * 2 ^ Cb + SL * (AO * 2 ^ Cb) → (y : ℤ) ≤ W :=
    fun y hy => le_trans (by exact_mod_cast hy) hW
  have hK1 : 1 ≤ 2 ^ Cb := Nat.one_le_two_pow
  have hK2 : 1 ≤ 2 ^ ct := Nat.one_le_two_pow
  have hm1 : (m : ℤ) + 1 ≤ W := by have := hWn (m + 1) (by omega); exact_mod_cast this
  have g1 := sr2lnkrtTuNx_ct (W := W) (S := S) (PB := PB) (D := D) (ν := ν) s hℓ hlm vm hm1
    (hS.two hℓ)
  have gc := sr2lnkrtTuNx_vb (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) [ct]
    (i := 0) (k := ℓ) (y := ct) (by omega) (by simp) rfl (hWn ct (by omega))
  have gw := pow2 gc (hWn _ (by omega))
  have hlS' : lSL < env.length := by omega
  have hlA' : lAO < env.length := by omega
  have gSL := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [ct]) (k := lSL) (y := SL)
    (by simp only [List.length_append, List.length_singleton]; omega) (by rw [sr2lnkrexm_getD_left [ct] hlS']; exact vSL) (hWn SL (by omega))
  have gAO := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [ct]) (k := lAO) (y := AO)
    (by simp only [List.length_append, List.length_singleton]; omega) (by rw [sr2lnkrexm_getD_left [ct] hlA']; exact vAO) (hWn AO (by omega))
  have ga := mul gAO gw (hWn _ (by have := m1; omega))
  have gb := mul gSL ga (hWn _ (by have := m2; omega))
  refine (lett g1 gb).mono ?_
  unfold sr2lnkrtTuChACnT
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
# Nested kind RAM, wTups chain A: the CR / CN / CJ body rules at the six-slot prefix (`ModSr2LayNestedKindRamTuChACr`)

Prefix `sr2lnkrtTuChACr`. Generic. Bodies at the block-decode environment `xs ++ pf τ` (`xs.length = 7 + K`, `pf τ` of length 6:
the tuple prefix `[x, κ, b, λ, dw, κ₁]`): first `lett (c N)` (the position count at level `13 + K`), then the count rule over the mask
builder `eS` (the RS or NS builder of `sr2lnkrtTuFq_rsB / _nsB`).
* **`sr2lnkrtTuChACr_hb`**: `cR = 2^{|S|} * (numR / PV + 1)` (header slots `snR`, `SlPV`);
* **`sr2lnkrtTuChACn_hb`**: `2^{|S|}`; **`sr2lnkrtTuChACj_hb`**: `SL * (AO * 2^{|S|})` (slots `SlSL`, `SlAO`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The position count `nktNPos = nW * Wn` (header slot `nW` times the program constant `Wn`; BLDNX3 option D). -/
def sr2lnkrtTuChACNpos (Wn : ℕ) : Sr2lnkrexE := .mul (.v (3 + sr2lnkrtTuSlnW)) (.c Wn)

/-- The CR body. -/
def sr2lnkrtTuChACrB (K Wn : ℕ) (eS : ℕ → ℕ → Sr2lnkrexE) : Sr2lnkrexE :=
  .lett (sr2lnkrtTuChACNpos Wn) (sr2lnkrtTuNxCrE (14 + K) (13 + K) (3 + sr2lnkrtTuSlnR) (3 + sr2lnkrtTuSlPV) eS)

/-- The CN body. -/
def sr2lnkrtTuChACnB (K Wn : ℕ) (eS : ℕ → ℕ → Sr2lnkrexE) : Sr2lnkrexE :=
  .lett (sr2lnkrtTuChACNpos Wn) (sr2lnkrtTuChACnE (14 + K) (13 + K) eS)

/-- The CJ body. -/
def sr2lnkrtTuChACjB (K Wn : ℕ) (eS : ℕ → ℕ → Sr2lnkrexE) : Sr2lnkrexE :=
  .lett (sr2lnkrtTuChACNpos Wn) (sr2lnkrtTuChACjE (14 + K) (13 + K) (3 + sr2lnkrtTuSlSL) (3 + sr2lnkrtTuSlAO) eS)


/-- Slot read: the header slot `s < K` is at level `3 + s` of the block-decode environment (before the `lett`). -/
theorem sr2lnkrtTuChACr_slot {K H PB f τ ρ : ℕ} {hvf : ℕ → ℕ} {xs pf : List ℕ}
    (hxs : Sr2lnkrtTuBqEnv K H PB hvf f τ ρ xs) (s : ℕ) (hs : s < K) :
    3 + s < (xs ++ pf).length ∧ (xs ++ pf).getD (3 + s) 0 = hvf s := by
  have hl := hxs.1
  refine ⟨by simp [hl]; omega, ?_⟩
  rw [sr2lnkrexm_getD_left pf (by rw [hl]; omega)]
  exact hxs.2.2.2.1 s hs

/-- The environment facts after `lett (c N)`: length, the count at level `13 + K`, and a header slot. -/
theorem sr2lnkrtTuChACr_env {K H PB f τ ρ N : ℕ} {hvf : ℕ → ℕ} {xs pf : List ℕ}
    (hxs : Sr2lnkrtTuBqEnv K H PB hvf f τ ρ xs) (hpl : pf.length = 6) :
    (xs ++ pf ++ [N]).length = 14 + K ∧ (xs ++ pf).length = 13 + K ∧
    (xs ++ pf ++ [N]).getD (13 + K) 0 = N ∧
    ∀ s < K, 3 + s < (xs ++ pf).length ∧ (xs ++ pf ++ [N]).getD (3 + s) 0 = hvf s := by
  have h1 : (xs ++ pf).length = 13 + K := by simp [hxs.1, hpl]; omega
  refine ⟨by simp [hxs.1, hpl]; omega, h1, ?_, fun s hs => ?_⟩
  · have := sr2lnkrexm_getD_app (xs ++ pf) [N] 0
    rw [h1] at this; simpa using this
  · have h2 : 3 + s < (xs ++ pf).length := by rw [h1]; omega
    refine ⟨h2, ?_⟩
    rw [sr2lnkrexm_getD_left [N] h2, sr2lnkrexm_getD_left pf (by rw [hxs.1]; omega)]
    exact hxs.2.2.2.1 s hs

set_option maxHeartbeats 4000000 in
/-- **The CR rule.** -/
theorem sr2lnkrtTuChACr_hb {W : ℤ} {S PB D A n H K m dv N Wn Cb X Y numR PV t0 : ℕ}
    {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ} {pf : ℕ → List ℕ} {eS : ℕ → ℕ → Sr2lnkrexE}
    {rs : ℕ → ℕ → Bool} (hK : sr2lnkrtTuSlPV < K ∧ sr2lnkrtTuSlnR < K)
    (hpl : ∀ τ, (pf τ).length = 6)
    (hRS : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eS env N (fun p => if rs τ p then 1 else 0) t0)
    (hnR : hvf sr2lnkrtTuSlnR = numR) (hPV : hvf sr2lnkrtTuSlPV = PV)
    (hCb : ∀ τ < m, ((range N).filter fun p => rs τ p).card ≤ Cb) (hX : numR ≤ X) (hP1 : 1 ≤ PV)
    (hY : PV ≤ Y) (hW : (sr2lnkrtTuNxCB N Cb X Y : ℤ) ≤ W) (hNW : (N : ℤ) ≤ W)
    (hKx : sr2lnkrtTuSlnW < K) (hNx : hvf sr2lnkrtTuSlnW * Wn = N)
    (hnWW : ((hvf sr2lnkrtTuSlnW : ℕ) : ℤ) ≤ W) (hWnW : (Wn : ℤ) ≤ W) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ _ _ env =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuChACrB K Wn eS) env
        (2 ^ ((range N).filter fun p => rs τ p).card * (numR / PV + 1))
        (15 + sr2lnkrtTuNxCT N t0 Cb X Y + 45) := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  obtain ⟨hl1, hl2, hl3, hl4⟩ := sr2lnkrtTuChACr_env (N := N) hxs (hpl τ)
  have hS := Sr2lnkrtTuNxB.sr2lnkrtTuNx_app (hRS ν hh hk τ hτ ρ hρ f hf xs hxs) [N]
  have hsl := sr2lnkrtTuChACr_slot (pf := pf τ) hxs _ hKx
  have gN0 := Sr2lnkrexG.mul (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs ++ pf τ) hsl.1
    hsl.2 hnWW) (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs ++ pf τ) hWnW)
    (by rw [hNx]; exact hNW)
  have gN : Sr2lnkrexG W S PB D ν (sr2lnkrtTuChACNpos Wn) (xs ++ pf τ) N (15 + 10 + 20) := hNx ▸ gN0
  have g := Sr2lnkrexG.sr2lnkrtTuNx_cr (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := xs ++ pf τ ++ [N]) (ℓ := 14 + K) (lm := 13 + K) (lnR := 3 + sr2lnkrtTuSlnR)
    (lPV := 3 + sr2lnkrtTuSlPV) (m := N) (numR := numR) (PV := PV) (tS := t0) (Cb := Cb) (X := X) (Y := Y)
    (eS := eS) (fun p => rs τ p) hl1 (by omega) (by have := hK.2; omega) (by have := hK.1; omega) hl3
    (by rw [(hl4 _ hK.2).2, hnR]) (by rw [(hl4 _ hK.1).2, hPV]) hS (hCb τ hτ) hX hP1 hY hW
  have := Sr2lnkrexG.lett gN g
  simpa [sr2lnkrtTuChACrB, sr2lnkrtTuChACNpos, Nat.add_comm, Nat.add_assoc] using this.mono (by omega)

set_option maxHeartbeats 4000000 in
/-- **The CN rule** (`2^{|S|}`). -/
theorem sr2lnkrtTuChACn_hb {W : ℤ} {S PB D A n H K m dv N Wn Cb t0 : ℕ}
    {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ} {pf : ℕ → List ℕ} {eS : ℕ → ℕ → Sr2lnkrexE}
    {rs : ℕ → ℕ → Bool} (hpl : ∀ τ, (pf τ).length = 6)
    (hRS : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eS env N (fun p => if rs τ p then 1 else 0) t0)
    (hCb : ∀ τ < m, ((range N).filter fun p => rs τ p).card ≤ Cb)
    (hW : ((2 ^ Cb + Cb + N + 4 : ℕ) : ℤ) ≤ W) (hNW : (N : ℤ) ≤ W)
    (hKx : sr2lnkrtTuSlnW < K) (hNx : hvf sr2lnkrtTuSlnW * Wn = N)
    (hnWW : ((hvf sr2lnkrtTuSlnW : ℕ) : ℤ) ≤ W) (hWnW : (Wn : ℤ) ≤ W) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ _ _ env =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuChACnB K Wn eS) env
        (2 ^ ((range N).filter fun p => rs τ p).card) (15 + sr2lnkrtTuChACnT N t0 Cb + 45) := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  obtain ⟨hl1, hl2, hl3, hl4⟩ := sr2lnkrtTuChACr_env (N := N) hxs (hpl τ)
  have hS := Sr2lnkrtTuNxB.sr2lnkrtTuNx_app (hRS ν hh hk τ hτ ρ hρ f hf xs hxs) [N]
  have hsl := sr2lnkrtTuChACr_slot (pf := pf τ) hxs _ hKx
  have gN0 := Sr2lnkrexG.mul (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs ++ pf τ) hsl.1
    hsl.2 hnWW) (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs ++ pf τ) hWnW)
    (by rw [hNx]; exact hNW)
  have gN : Sr2lnkrexG W S PB D ν (sr2lnkrtTuChACNpos Wn) (xs ++ pf τ) N (15 + 10 + 20) := hNx ▸ gN0
  have g := Sr2lnkrexG.sr2lnkrtTuChACn_rule (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := xs ++ pf τ ++ [N]) (ℓ := 14 + K) (lm := 13 + K) (m := N) (tS := t0) (Cb := Cb)
    (eS := eS) (fun p => rs τ p) hl1 (by omega) hl3 hS (hCb τ hτ) hW
  have := Sr2lnkrexG.lett gN g
  simpa [sr2lnkrtTuChACnB, sr2lnkrtTuChACNpos, Nat.add_comm, Nat.add_assoc] using this.mono (by omega)

set_option maxHeartbeats 4000000 in
/-- **The CJ rule** (`SL * (AO * 2^{|S|})`). -/
theorem sr2lnkrtTuChACj_hb {W : ℤ} {S PB D A n H K m dv N Wn Cb t0 SL AO : ℕ}
    {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ} {pf : ℕ → List ℕ} {eS : ℕ → ℕ → Sr2lnkrexE}
    {rs : ℕ → ℕ → Bool} (hK : sr2lnkrtTuSlSL < K ∧ sr2lnkrtTuSlAO < K)
    (hpl : ∀ τ, (pf τ).length = 6)
    (hRS : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eS env N (fun p => if rs τ p then 1 else 0) t0)
    (hSL : hvf sr2lnkrtTuSlSL = SL) (hAO : hvf sr2lnkrtTuSlAO = AO)
    (hCb : ∀ τ < m, ((range N).filter fun p => rs τ p).card ≤ Cb)
    (hW : ((2 ^ Cb + Cb + N + 4 + SL + AO + AO * 2 ^ Cb + SL * (AO * 2 ^ Cb) : ℕ) : ℤ) ≤ W)
    (hNW : (N : ℤ) ≤ W)
    (hKx : sr2lnkrtTuSlnW < K) (hNx : hvf sr2lnkrtTuSlnW * Wn = N)
    (hnWW : ((hvf sr2lnkrtTuSlnW : ℕ) : ℤ) ≤ W) (hWnW : (Wn : ℤ) ≤ W) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ _ _ env =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuChACjB K Wn eS) env
        (SL * (AO * 2 ^ ((range N).filter fun p => rs τ p).card))
        (15 + (sr2lnkrtTuChACnT N t0 Cb + 100) + 45) := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  obtain ⟨hl1, hl2, hl3, hl4⟩ := sr2lnkrtTuChACr_env (N := N) hxs (hpl τ)
  have hS := Sr2lnkrtTuNxB.sr2lnkrtTuNx_app (hRS ν hh hk τ hτ ρ hρ f hf xs hxs) [N]
  have hsl := sr2lnkrtTuChACr_slot (pf := pf τ) hxs _ hKx
  have gN0 := Sr2lnkrexG.mul (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs ++ pf τ) hsl.1
    hsl.2 hnWW) (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := xs ++ pf τ) hWnW)
    (by rw [hNx]; exact hNW)
  have gN : Sr2lnkrexG W S PB D ν (sr2lnkrtTuChACNpos Wn) (xs ++ pf τ) N (15 + 10 + 20) := hNx ▸ gN0
  have g := Sr2lnkrexG.sr2lnkrtTuChACj_rule (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := xs ++ pf τ ++ [N]) (ℓ := 14 + K) (lm := 13 + K) (lSL := 3 + sr2lnkrtTuSlSL)
    (lAO := 3 + sr2lnkrtTuSlAO) (m := N) (tS := t0) (Cb := Cb) (SL := SL) (AO := AO)
    (eS := eS) (fun p => rs τ p) hl1 (by omega) (by have := hK.1; omega) (by have := hK.2; omega) hl3
    (by rw [(hl4 _ hK.1).2, hSL]) (by rw [(hl4 _ hK.2).2, hAO]) hS (hCb τ hτ) hW
  have := Sr2lnkrexG.lett gN g
  simpa [sr2lnkrtTuChACjB, sr2lnkrtTuChACNpos, Nat.add_comm, Nat.add_assoc] using this.mono (by omega)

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
# Nested kind RAM, wTups tail: the crossing counts `SIG` (`ModSr2LayNestedKindRamTuTlSg`)

Prefix `sr2lnkrtTuTlSg`. `lab.sig τ = (range nG).map fun j => ((nktTgt λ \ Q(b,κ)).filter (nktG p = j)).card`
(`sr2lnktSig`). Count rule over positions `p < N` of the 0/1 mask `Pm p && !Q p && ((p / DD) % nG = j)`
(`Pm` = `[p ∈ Tgt λ]`, `Q = b ? E : T` as in `Sl_zsB`, `DD = nktW * 3 * Kc`; `j` = the block word `f`, level `4 + K`):
* `sr2lnkrtTuTlSgG_B`: the `G` builder as a `Sr2lnkrtTuNxB`; `sr2lnkrtTuTlSgNxB`: the combined mask;
* **`sr2lnkrtTuTlSg_hb`**: the count as a `Sr2lnkrtTuPfQ` rule at the six-slot prefix (value = the count, one per `(τ, f = j)`).
**Runtime constants (GA):** `N` and `DD` are header slots `sN`, `sDD` (`.v (3 + s)`; intended `SlEx 0`, `SlEx 24`): the body `sr2lnkrtTuTlSgB K sN sDD eT eE eP nG`
(`nG` stays a literal); hypotheses `hsN : sN < K`, `hvN : hvf sN = N`, `hsD : sDD < K`, `hvD : hvf sDD = DD`. The generic mask lemmas take the ENV index `lDD` of `DD`
(`hlD : lDD < env.length`, `hvD : env.getD lDD 0 = DD`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE Light

/-- `1 - e`. -/
def sr2lnkrtTuTlSgNot (eQ : ℕ → ℕ → Sr2lnkrexE) : ℕ → ℕ → Sr2lnkrexE :=
  fun ℓ' lp => Sr2lnkrexE.sub (Sr2lnkrexE.c 1) (eQ ℓ' lp)

/-- The `G` builder: `[(p / DD) % nG = j]` (`j` at level `lj`). -/
def sr2lnkrtTuTlSgGE (lDD nG lj : ℕ) : ℕ → ℕ → Sr2lnkrexE := fun _ lp =>
  .eq (.sub (.div (.v lp) (.v lDD)) (.mul (.div (.div (.v lp) (.v lDD)) (.c nG)) (.c nG))) (.v lj) (.c 1) (.c 0)

/-- The SIG mask builder. -/
def sr2lnkrtTuTlSgM (lb : ℕ) (eT eE eP : ℕ → ℕ → Sr2lnkrexE) (lDD nG lj : ℕ) : ℕ → ℕ → Sr2lnkrexE :=
  sr2lnkrtTuNxAnd (sr2lnkrtTuNxAnd eP (sr2lnkrtTuTlSgNot (sr2lnkrtTuNxQB lb eT eE)))
    (sr2lnkrtTuTlSgGE lDD nG lj)

/-- The SIG body (`lett (c N)` then the count; levels `13 + K`, `14 + K`). -/
def sr2lnkrtTuTlSgB (K sN sDD : ℕ) (eT eE eP : ℕ → ℕ → Sr2lnkrexE) (nG : ℕ) : Sr2lnkrexE :=
  .lett (.v (3 + sN)) (sr2lnkrtTuNxCt (14 + K) (13 + K) (sr2lnkrtTuTlSgM (9 + K) eT eE eP (3 + sDD) nG (4 + K)))

theorem sr2lnkrtTuTlSgG_B2 {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {N Q DD nG lj j lDD : ℕ}
    (hQ : N / DD ≤ Q) (hlj : lj < env.length) (hv : env.getD lj 0 = j)
    (hlD : lDD < env.length) (hvD : env.getD lDD 0 = DD) (hDD : 1 ≤ DD) (hnG : 1 ≤ nG)
    (hB : ((N + DD + nG + j + 2 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtTuTlSgGE lDD nG lj) env N
      (fun p => if decide ((p / DD) % nG = j) = true then 1 else 0) (90 * Q + 500) := by
  intro xs p hp
  have hWn : ∀ a : ℕ, a ≤ N + DD + nG + j + 2 → (a : ℤ) ≤ W := fun a ha =>
    le_trans (by exact_mod_cast ha) hB
  have gp : Sr2lnkrexG W S PB D ν (.v (env.length + xs.length)) (env ++ xs ++ [p]) p 15 := by
    have := Sr2lnkrexG.sr2lnkrtTuNx_vb (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := env ++ xs) [p] (i := 0) (k := env.length + xs.length) (by simp) (by simp) rfl
      (hWn p (by omega))
    simpa using this
  have gj : Sr2lnkrexG W S PB D ν (.v lj) (env ++ xs ++ [p]) j 15 := by
    have := Sr2lnkrexG.sr2lnkrtTuNx_vl (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hlj hv
      (hWn j (by omega)) (xs ++ [p])
    simpa [List.append_assoc] using this
  have gDD : Sr2lnkrexG W S PB D ν (.v lDD) (env ++ xs ++ [p]) DD 15 := by
    have := Sr2lnkrexG.sr2lnkrtTuNx_vl (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hlD hvD
      (hWn DD (by omega)) (xs ++ [p])
    simpa [List.append_assoc] using this
  have gnG := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ xs ++ [p])
    (n := nG) (hWn nG (by omega))
  have g1 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ xs ++ [p])
    (n := 1) (hWn 1 (by omega))
  have g0 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ xs ++ [p])
    (n := 0) (hWn 0 (by omega))
  have hx : p / DD ≤ p := Nat.div_le_self _ _
  have hx2 : p / DD / nG ≤ p / DD := Nat.div_le_self _ _
  have hx3 : p / DD / nG * nG ≤ p / DD := Nat.div_mul_le_self _ _
  have gx := Sr2lnkrexG.div gp gDD hDD (hWn _ (by omega))
  have gx2 := Sr2lnkrexG.div gx gnG hnG (hWn _ (by omega))
  have gm := Sr2lnkrexG.mul gx2 gnG (hWn _ (by omega))
  have gs := Sr2lnkrexG.sub gx gm
  have hmod : p / DD - p / DD / nG * nG = (p / DD) % nG := by
    have := Nat.div_add_mod (p / DD) nG
    rw [Nat.mul_comm] at this; omega
  have hp' : p ≤ N := by omega
  have := Sr2lnkrexG.eq gs gj (vp := 1) (vq := 0) (tp := 10) (tq := 10) (fun _ => g1) (fun _ => g0)
  rw [hmod] at this
  have e : (if (p / DD) % nG = j then 1 else 0 : ℕ) = if decide ((p / DD) % nG = j) = true then 1 else 0 := by
    simp
  rw [e] at this
  refine this.mono ?_
  have hq1 : p / DD ≤ Q := le_trans (Nat.div_le_div_right hp.le) hQ
  have h1 : srDivNatSteps p DD ≤ 30 * Q + 35 := by
    unfold srDivNatSteps; omega
  have h2 : srDivNatSteps (p / DD) nG ≤ 30 * Q + 35 := by
    unfold srDivNatSteps; have := Nat.div_le_self (p / DD) nG; omega
  omega


theorem sr2lnkrtTuTlSgNot_B {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {m tQ : ℕ}
    {eQ : ℕ → ℕ → Sr2lnkrexE} {Q : ℕ → Bool} (hW1 : (1 : ℤ) ≤ W)
    (hQ : Sr2lnkrtTuNxB W S PB D ν eQ env m (fun p => if Q p then 1 else 0) tQ) :
    Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtTuTlSgNot eQ) env m (fun p => if (!Q p) then 1 else 0) (tQ + 60) := by
  intro xs p hp
  have g1 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ xs ++ [p]) (n := 1) (by simpa using hW1)
  have := Sr2lnkrexG.sub g1 (hQ xs p hp)
  have hv : 1 - (if Q p then 1 else 0 : ℕ) = if (!Q p) then 1 else 0 := by cases Q p <;> rfl
  rw [hv] at this
  exact this.mono (by omega)

/-- **The combined mask.** -/
theorem sr2lnkrtTuTlSgM_B2 {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {N Q DD nG j lj lb lDD : ℕ}
    (hQ : N / DD ≤ Q)
    {b : Bool} {eT eE eP : ℕ → ℕ → Sr2lnkrexE} {T E Pm : ℕ → Bool} {tT tE tP : ℕ}
    (hlb : lb < env.length) (vb : env.getD lb 0 = if b then 1 else 0) (hW1 : (1 : ℤ) ≤ W)
    (hlj : lj < env.length) (hv : env.getD lj 0 = j)
    (hlD : lDD < env.length) (hvD : env.getD lDD 0 = DD) (hDD : 1 ≤ DD) (hnG : 1 ≤ nG)
    (hB : ((N + DD + nG + j + 2 : ℕ) : ℤ) ≤ W)
    (hT : Sr2lnkrtTuNxB W S PB D ν eT env N (fun p => if T p then 1 else 0) tT)
    (hE : Sr2lnkrtTuNxB W S PB D ν eE env N (fun p => if E p then 1 else 0) tE)
    (hP : Sr2lnkrtTuNxB W S PB D ν eP env N (fun p => if Pm p then 1 else 0) tP) :
    Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtTuTlSgM lb eT eE eP lDD nG lj) env N
      (fun p => if ((Pm p && !(if b then E p else T p)) && decide ((p / DD) % nG = j)) then 1 else 0)
      (tP + (40 + tT + tE + 60) + 20 + (90 * Q + 500) + 20) := by
  have hq := Sr2lnkrtTuNxB.sr2lnkrtTuNx_q hlb vb hW1 hT hE
  have hn := sr2lnkrtTuTlSgNot_B hW1 hq
  have h1 := Sr2lnkrtTuNxB.and hW1 hP hn
  have hg := sr2lnkrtTuTlSgG_B2 hQ (S := S) (PB := PB) (D := D) (ν := ν) hlj hv hlD hvD hDD hnG hB
  exact Sr2lnkrtTuNxB.and hW1 h1 hg



/-- The mask time with the QUOTIENT bound `Q ≥ N / DD` (`SgMT N = SgMT2 N` by `rfl`): `90 Q + 500` per position instead of `90 N + 500`. -/
def sr2lnkrtTuTlSgMT2 (Q tT tE tP : ℕ) : ℕ := tP + (40 + tT + tE + 60) + 20 + (90 * Q + 500) + 20

set_option maxHeartbeats 4000000 in
/-- **The SIG rule**: the count `#{p < N | Pm p, ¬Q p, (p / DD) % nG = f}` at the six-slot prefix. -/
theorem sr2lnkrtTuTlSg_hb2 {W : ℤ} {S PB D A n H K m dv N Q DD nG tT tE tP sN sDD : ℕ}
    (hQ : N / DD ≤ Q) {hvf : ℕ → ℕ} (hsN : sN < K) (hvN : hvf sN = N) (hsD : sDD < K) (hvD : hvf sDD = DD) {μ : ℕ → ℤ} {off : ℕ → ℕ} {pf : ℕ → List ℕ} {eT eE eP : ℕ → ℕ → Sr2lnkrexE}
    {T E Pm : ℕ → ℕ → Bool} {bb : ℕ → Bool}
    (hpf : ∀ τ, (pf τ).getD 2 0 = if bb τ then 1 else 0) (hpl : ∀ τ, (pf τ).length = 6)
    (hW1 : (1 : ℤ) ≤ W) (hDD : 1 ≤ DD) (hnG : 1 ≤ nG) (hdvG : dv ≤ nG)
    (hB : ((N + DD + nG + nG + 2 : ℕ) : ℤ) ≤ W) (hNW : ((N : ℤ) + 1) ≤ W) (hNW' : (N : ℤ) ≤ W)
    (hT : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eT env N (fun p => if T τ p then 1 else 0) tT)
    (hE : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eE env N (fun p => if E τ p then 1 else 0) tE)
    (hP : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eP env N (fun p => if Pm τ p then 1 else 0) tP) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ _ f env =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuTlSgB K sN sDD eT eE eP nG) env
        ((range N).filter fun p => (Pm τ p && !(if bb τ then E τ p else T τ p)) &&
          decide ((p / DD) % nG = f)).card
        (15 + sr2lnkrtTuNxCtT N (sr2lnkrtTuTlSgMT2 Q tT tE tP) + 15) := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  obtain ⟨hl1, hl2, hl3, hl4⟩ := sr2lnkrtTuChACr_env (N := N) hxs (hpl τ)
  have hx0 := hxs
  obtain ⟨hl, -, -, -, hf', -, hr'⟩ := hxs
  have hfG : f < nG := lt_of_lt_of_le hf hdvG
  have hb9 : (9 + K) < (xs ++ pf τ).length ∧ (xs ++ pf τ).getD (9 + K) 0 = if bb τ then 1 else 0 := by
    have := hpl τ
    have e := sr2lnkrexm_getD_app xs (pf τ) 2
    rw [hl] at e
    refine ⟨by simp [hl, this]; omega, ?_⟩
    rw [show 9 + K = 7 + K + 2 by omega, e]; exact hpf τ
  have hj : (4 + K) < (xs ++ pf τ).length ∧ (xs ++ pf τ).getD (4 + K) 0 = f := by
    refine ⟨by simp [hl]; omega, ?_⟩
    rw [sr2lnkrexm_getD_left (pf τ) (by omega), hf']
  have hvDD : (xs ++ pf τ).getD (3 + sDD) 0 = DD := by
    rw [sr2lnkrexm_getD_left _ (by omega), hx0.2.2.2.1 sDD hsD, hvD]
  have hvNN : (xs ++ pf τ).getD (3 + sN) 0 = N := by
    rw [sr2lnkrexm_getD_left _ (by omega), hx0.2.2.2.1 sN hsN, hvN]
  have hBf : ((N + DD + nG + f + 2 : ℕ) : ℤ) ≤ W :=
    le_trans (by exact_mod_cast (by omega : N + DD + nG + f + 2 ≤ N + DD + nG + nG + 2)) hB
  have hmask := sr2lnkrtTuTlSgM_B2 hQ (S := S) (PB := PB) (D := D) (ν := ν) (env := xs ++ pf τ) (N := N)
    (DD := DD) (nG := nG) (j := f) (lj := 4 + K) (lb := 9 + K) (b := bb τ) hb9.1 hb9.2 hW1 hj.1 hj.2
    (lDD := 3 + sDD) (by simp [hl]; omega) hvDD hDD hnG hBf (hT ν hh hk τ hτ ρ hρ f hf xs hx0) (hE ν hh hk τ hτ ρ hρ f hf xs hx0)
    (hP ν hh hk τ hτ ρ hρ f hf xs hx0)
  have hS := Sr2lnkrtTuNxB.sr2lnkrtTuNx_app hmask [N]
  have gN : Sr2lnkrexG W S PB D ν (.v (3 + sN)) (xs ++ pf τ) N 15 :=
    Sr2lnkrexG.vat (by simp [hl]; omega) hvNN hNW'
  have g := Sr2lnkrexG.sr2lnkrtTuNx_ct (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := xs ++ pf τ ++ [N]) (ℓ := 14 + K) (lm := 13 + K) (m := N)
    (tS := sr2lnkrtTuTlSgMT2 Q tT tE tP)
    (eSel := sr2lnkrtTuTlSgM (9 + K) eT eE eP (3 + sDD) nG (4 + K))
    (fun p => (Pm τ p && !(if bb τ then E τ p else T τ p)) && decide ((p / DD) % nG = f))
    hl1 (by omega) hl3 hNW (hS.two hl1)
  have := Sr2lnkrexG.lett gN g
  simpa [sr2lnkrtTuTlSgB, Nat.add_comm, Nat.add_assoc] using this.mono (by omega)



section Bridge

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))




end Bridge

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuTlSg_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {H A ID nG : ℕ} {μ : ℕ → ℤ} {body : Sr2lnkrexE} {V : ℕ → ℕ → ℕ → ℕ} {tb M : ℕ}
    (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ A ∧ A + nG * h.nT ≤ E) (hHA : H + sr2lnkrtTuLayK ≤ A ∨ A + nG * h.nT ≤ H)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h ID h.nT nG).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1) body))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1) body)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h ID h.nT nG s : ℕ) : ℤ) ≤ lim.word)
    (hID : ∀ c ≤ h.nT, μ (ID + c) = (c : ℤ))
    (hIDr : B0 ≤ ID ∧ ID + h.nT < E)
    (hIDH : ID + h.nT < H ∨ H + sr2lnkrtTuLayK ≤ ID) (hIDA : ID + h.nT < A ∨ A + nG * h.nT ≤ ID)
    (hW : ((lim.space + 16 * (2 * (nG * h.nT) + h.nT + 8) : ℕ) : ℤ) ≤ lim.word)
    (hnT : 1 ≤ h.nT) (hnG : 1 ≤ nG)
    {xv κv bv lv dw k1 : ℕ → ℕ} (hMW : (M : ℤ) ≤ lim.word)
    (c1 : Sr2lnkrtTuInCol lim.word lim.space PB D A (nG * h.nT) H sr2lnkrtTuLayK h.nT μ h.Cx xv M)
    (c2 : Sr2lnkrtTuInCol lim.word lim.space PB D A (nG * h.nT) H sr2lnkrtTuLayK h.nT μ h.Ck κv M)
    (c3 : Sr2lnkrtTuInCol lim.word lim.space PB D A (nG * h.nT) H sr2lnkrtTuLayK h.nT μ h.Cb bv M)
    (c4 : Sr2lnkrtTuInCol lim.word lim.space PB D A (nG * h.nT) H sr2lnkrtTuLayK h.nT μ h.Cl lv M)
    (c5 : Sr2lnkrtTuInCol lim.word lim.space PB D A (nG * h.nT) H sr2lnkrtTuLayK h.nT μ h.Cd dw M)
    (c6 : Sr2lnkrtTuInCol lim.word lim.space PB D A (nG * h.nT) H sr2lnkrtTuLayK h.nT μ h.Ck1 k1 M)
    (hb : Sr2lnkrtTuPfQ PB D A (nG * h.nT) H sr2lnkrtTuLayK (sr2lnkrtTuHvf h ID h.nT nG) μ h.nT nG (fun c => c)
      (fun τ => [xv τ, κv τ, bv τ, lv τ, dw τ, k1 τ])
      fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν body env (V τ ρ f) tb) :
    Meets lim P p d (sr2lake3sStArgs A (nG * h.nT) H PB (sr2lnkrtTuHvL h ID h.nT nG)) μ
      (sr2lnkrtTuKT sr2lnkrtTuLayK (nG * h.nT) (sr2lnkrtTuBqT sr2lnkrtTuLayK (nG * h.nT) h.nT
        (130 + (130 + (130 + (130 + (130 + (130 + tb + 15) + 15) + 15) + 15) + 15) + 15)))
      (sr2lnkrtTuKPost PB D A (nG * h.nT) H (sr2lnkrtTuHvL h ID h.nT nG)
        (sr2lnkrtTuBqSVal (fun c => c) h.nT nG V) μ) := by
  refine sr2lnkrtTuInBq_meets C (fun c => c) hH hAr hHA hp hfp hq hdiv hpow hlog (fun a b hab => hab) rfl
    (by simp) le_rfl hnG (Nat.le_mul_of_pos_right _ hnT) (Nat.le_mul_of_pos_left _ hnG) hD hsp hsw hd hvW hID ⟨hIDr.1, hIDr.2⟩ hIDH hIDA hW ?_
  exact sr2lnkrtTuInSix_toBq hMW xv κv bv lv dw k1 c1 c2 c3 c4 c5 c6 hb


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups chain A: the mask-builder numerics as structures (`ModSr2LayNestedKindRamTuChAMsk`)

Prefix `sr2lnkrtTuChAMk`. The numeric hypotheses of the mask builders `sr2lnkrtTuFq_tB`, `sr2lnkrtTuFq_eB`, `sr2lnkrtTuFq_rlB`
(and `sr2lnkrtTuFl6_tB`, which has the same hypotheses with `xv, κv := lv, k1`) bundled as structures, so that the
CR / CN / CJ / WB / NB stages (which use the same masks at different table addresses) share them. Each `.rule*` produces
the block-decode rule from a frame `Fm`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexG

/-- The numeric hypotheses of the target-mask builder (`Fq_tB`, and `Fl6_tB` with `xv, κv := lv, k1`). -/
structure Sr2lnkrtTuChAMkT (W : ℤ) (Λ : Sr2lnkrexrL) (FT : Sr2lnkrexrF) (t Kc : ℕ) (ks : ℕ → ℕ)
    (FR nT nF nB : ℕ) (dg : ℕ → ℕ) (Dm mb : ℕ) (xv κv : ℕ → ℕ) (Tab Meta WM0 WM1 : List ℕ)
    (J Wm Rm M Wn mk X wm wm0 wm1 : ℕ) : Prop where
  HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M
  hMW : (M : ℤ) ≤ W
  hG : 1 ≤ Λ.G
  hWn : 1 ≤ Wn
  hnk : FT.nk = 2
  hnB : nB = t * Λ.G * Kc
  hm : mk ≤ nB * (3 * Wn)
  hx : ∀ τ < mb, xv τ < nT
  hκ : ∀ τ < mb, κv τ < nF
  hxX : ∀ τ < mb, xv τ ≤ X
  hxM : ∀ τ < mb, xv τ ≤ M
  hJ : 6 * Λ.G ≤ J
  hwl : ∀ y ∈ FT.wl, y ≤ wm
  hWD : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * FT.nk) Kc Λ.G FT.nk FT.wl.length wm +
      t * Λ.G * Kc * FT.nk + t * Λ.G * Kc + t * Λ.G + t + (FT.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ) ≤ W
  hwm0 : ∀ y ∈ WM0, y ≤ wm0
  hwm1 : ∀ y ∈ WM1, y ≤ wm1
  hWm0 : 2 ^ wm0 ≤ Wm
  hWm1 : 2 ^ wm1 ≤ Wm
  hdD : ∀ τ < mb, ∀ j, incSplitDigit (FT.bs Λ t Kc ks) (xv τ) j ≤ Dm
  hM0 : 2 ^ wm0 + wm0 + WM0.length + 6 * Λ.G + 12 + FR + nB * (nT + nF) + Dm + nT + nF + nB ≤ M
  hM1 : 2 ^ wm1 + wm1 + WM1.length + 6 * Λ.G + 12 + 2 * nB + 1 ≤ M
  hV : mk + Wn + Kc + 3 * Λ.G + 16 * (Wm + 2 ^ Wn + 4) + Wn + 8 ≤ M
  hmM : mk ≤ M

/-- The numeric hypotheses of the envelope-mask builder (`Fq_eB`). -/
structure Sr2lnkrtTuChAMkE (W : ℤ) (Λ : Sr2lnkrexrL) (FF : Sr2lnkrexrF) (t Kc : ℕ) (ks : ℕ → ℕ)
    (FR nT nF nB : ℕ) (dg : ℕ → ℕ) (Dm mb : ℕ) (κv : ℕ → ℕ) (Tab Meta WM0 WM1 HY : List ℕ)
    (J Wm Rm M Wn mk X wm wm0 wm1 wy : ℕ) : Prop where
  HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M
  hMW : (M : ℤ) ≤ W
  hG : 1 ≤ Λ.G
  hWn : 1 ≤ Wn
  hnk : FF.nk = 2
  hnB : nB = t * Λ.G * Kc
  hm : mk ≤ nB * (3 * Wn)
  hκ : ∀ τ < mb, κv τ < nF
  hκX : ∀ τ < mb, κv τ ≤ X
  hκM : ∀ τ < mb, κv τ ≤ M
  hJ : 6 * Λ.G ≤ J
  hwl : ∀ y ∈ FF.wl, y ≤ wm
  hWD : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * FF.nk) Kc Λ.G FF.nk FF.wl.length wm +
      t * Λ.G * Kc * FF.nk + t * Λ.G * Kc + t * Λ.G + t + (FF.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ) ≤ W
  hwm0 : ∀ y ∈ WM0, y ≤ wm0
  hwm1 : ∀ y ∈ WM1, y ≤ wm1
  hWm0 : 2 ^ wm0 ≤ Wm
  hWm1 : 2 ^ wm1 ≤ Wm
  hwY : ∀ y ∈ HY, y ≤ wy
  hY2 : 2 ^ wy + wy + 1 ≤ M
  hYl : HY.length ≤ M
  hgM : 2 * Λ.G + 2 ≤ M
  hdD : ∀ τ < mb, ∀ j g, incSplitDigit (FF.bs Λ t Kc ks) (κv τ) j * 2 ^ HY.getD (g * 2 + 1) 0 ≤ Dm
  hDm : Dm ≤ M
  hM0 : 2 ^ wm0 + wm0 + WM0.length + 6 * Λ.G + 12 + FR + nB * (nT + nF) + Dm + nT + nF + nB ≤ M
  hM1 : 2 ^ wm1 + wm1 + WM1.length + 6 * Λ.G + 12 + 2 * nB + 1 ≤ M
  hV : mk + Wn + Kc + 3 * Λ.G + 16 * (Wm + 2 ^ Wn + 4) + Wn + 8 ≤ M
  hmM : mk ≤ M

/-- The numeric hypotheses of the real-position mask builder (`Fq_rlB`). -/
structure Sr2lnkrtTuChAMkR (W : ℤ) (Λ : Sr2lnkrexrL) (t Kc nB : ℕ) (WM0 WM1 WM2 : List ℕ)
    (M Wn mk Wm w0 w1 w2 : ℕ) : Prop where
  hnB : nB = t * Λ.G * Kc
  hMW : (M : ℤ) ≤ W
  hG : 1 ≤ Λ.G
  hWn : 1 ≤ Wn
  hmM : mk ≤ M
  hV : mk + Wn + Kc + 3 * Λ.G + 16 * (Wm + 2 ^ Wn + 4) + Wn + 8 ≤ M
  hwm0 : ∀ y ∈ WM0, y ≤ w0
  hwm1 : ∀ y ∈ WM1, y ≤ w1
  hwm2 : ∀ y ∈ WM2, y ≤ w2
  h0 : 2 ^ w0 ≤ Wm
  h1 : 2 ^ w1 ≤ Wm
  h2 : 2 ^ w2 ≤ Wm
  hM0 : 2 ^ w0 + w0 + WM0.length + Λ.G + 2 ≤ M
  hM1 : 2 ^ w1 + w1 + WM1.length + Λ.G + 2 ≤ M
  hM2 : 2 ^ w2 + w2 + WM2.length + Λ.G + 2 ≤ M

variable {W : ℤ} {S PB D A n H K : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ} {mb dv : ℕ}
  {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ} {FR nT nF nB : ℕ} {dg : ℕ → ℕ}
  {sP st sK sFR snT snF snB : ℕ} {Dm : ℕ}

/-- The T-mask rule at the four-slot prefix. -/
theorem Sr2lnkrtTuChAMkT.rule4 {FT : Sr2lnkrexrF} {xv κv : ℕ → ℕ} {Tab Meta WM0 WM1 : List ℕ}
    {J Wm Rm M Wn mk X wm wm0 wm1 : ℕ}
    (N : Sr2lnkrtTuChAMkT W Λ FT t Kc ks FR nT nF nB dg Dm mb xv κv Tab Meta WM0 WM1 J Wm Rm M Wn mk X wm wm0 wm1)
    (Fm : Sr2lnkrtTuFrame Λ W S PB D A n H K hvf μ P t Kc ks FR nT nF nB Dm dg sP st sK sFR snT snF snB)
    (bv lv : ℕ → ℕ) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off (fun τ => [xv τ, κv τ, bv τ, lv τ])
      fun ν τ _ _ env =>
        Sr2lnkrtTuNxB W S PB D ν
          (sr2lnkrtTuNxTB Tab Meta WM0 WM1 FT Λ Wn (3 + sFR) (3 + snT) (3 + snF) (3 + snB)
            (7 + K) (8 + K)) env mk
          (fun p => sr2lnkrtTuNxMkV ks Wn Λ.G Kc p
            (sr2lnkrtTuNxTW0 Tab Meta WM0 Wn Λ.G Kc nT nF nB (xv τ) (κv τ) dg p)
            (sr2lnkrtTuNxTW1 Tab Meta WM1 FT Λ t Kc ks Wn (xv τ) p))
          (sr2lnkrtTuNxMkT (sr2lnkrtTuNxT0T WM0.length wm0
              (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm))
            (sr2lnkrtTuNxT1T WM1.length wm1 (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
              (15 + 80 + sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk)
                FT.wl.length wm)) Wm Wn mk) :=
  sr2lnkrtTuFq_tBw N.HT N.hMW Fm xv κv bv lv N.hG N.hWn N.hnk N.hnB N.hm N.hx N.hκ N.hxX N.hxM N.hJ N.hwl
    N.hWD N.hwm0 N.hwm1 N.hWm0 N.hWm1 N.hdD N.hM0 N.hM1 N.hV N.hmM

/-- The P-mask rule at the six-slot prefix (`xv, κv := lv, k1` in the structure). -/
theorem Sr2lnkrtTuChAMkT.rule6 {FT : Sr2lnkrexrF} {Tab Meta WM0 WM1 : List ℕ}
    {J Wm Rm M Wn mk X wm wm0 wm1 : ℕ} {lv k1 : ℕ → ℕ}
    (N : Sr2lnkrtTuChAMkT W Λ FT t Kc ks FR nT nF nB dg Dm mb lv k1 Tab Meta WM0 WM1 J Wm Rm M Wn mk X wm wm0 wm1)
    (Fm : Sr2lnkrtTuFrame Λ W S PB D A n H K hvf μ P t Kc ks FR nT nF nB Dm dg sP st sK sFR snT snF snB)
    (xv κv bv dw : ℕ → ℕ) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off (fun τ => [xv τ, κv τ, bv τ, lv τ, dw τ, k1 τ])
      fun ν τ _ _ env =>
        Sr2lnkrtTuNxB W S PB D ν
          (sr2lnkrtTuNxTB Tab Meta WM0 WM1 FT Λ Wn (3 + sFR) (3 + snT) (3 + snF) (3 + snB)
            (10 + K) (12 + K)) env mk
          (fun p => sr2lnkrtTuNxMkV ks Wn Λ.G Kc p
            (sr2lnkrtTuNxTW0 Tab Meta WM0 Wn Λ.G Kc nT nF nB (lv τ) (k1 τ) dg p)
            (sr2lnkrtTuNxTW1 Tab Meta WM1 FT Λ t Kc ks Wn (lv τ) p))
          (sr2lnkrtTuNxMkT (sr2lnkrtTuNxT0T WM0.length wm0
              (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm))
            (sr2lnkrtTuNxT1T WM1.length wm1 (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
              (15 + 80 + sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk)
                FT.wl.length wm)) Wm Wn mk) :=
  sr2lnkrtTuFl6_tBw N.HT N.hMW Fm xv κv bv lv dw k1 N.hG N.hWn N.hnk N.hnB N.hm N.hx N.hκ N.hxX N.hxM N.hJ
    N.hwl N.hWD N.hwm0 N.hwm1 N.hWm0 N.hWm1 N.hdD N.hM0 N.hM1 N.hV N.hmM

/-- The E-mask rule at the four-slot prefix. -/
theorem Sr2lnkrtTuChAMkE.rule4 {FF : Sr2lnkrexrF} {κv : ℕ → ℕ} {Tab Meta WM0 WM1 HY : List ℕ}
    {J Wm Rm M Wn mk X wm wm0 wm1 wy : ℕ}
    (N : Sr2lnkrtTuChAMkE W Λ FF t Kc ks FR nT nF nB dg Dm mb κv Tab Meta WM0 WM1 HY J Wm Rm M Wn mk X wm wm0 wm1 wy)
    (Fm : Sr2lnkrtTuFrame Λ W S PB D A n H K hvf μ P t Kc ks FR nT nF nB Dm dg sP st sK sFR snT snF snB)
    (xv bv lv : ℕ → ℕ) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off (fun τ => [xv τ, κv τ, bv τ, lv τ])
      fun ν τ _ _ env =>
        Sr2lnkrtTuNxB W S PB D ν
          (sr2lnkrtTuNxEB Tab Meta WM0 WM1 HY FF Λ Wn (3 + sFR) (3 + snT) (3 + snF) (3 + snB)
            (8 + K)) env mk
          (fun p => sr2lnkrtTuNxMkV ks Wn Λ.G Kc p
            (sr2lnkrtTuNxEW0 Tab Meta WM0 Wn Λ.G Kc nT nF nB (κv τ) dg p)
            (sr2lnkrtTuNxEW1 Tab Meta WM1 HY FF Λ t Kc ks Wn (κv τ) p))
          (sr2lnkrtTuNxMkT (sr2lnkrtTuNxE0T WM0.length wm0
              (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm))
            (sr2lnkrtTuNxT1T WM1.length wm1 (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
              (15 + 80 + sr2lnkrexeTDL X (FF.bs Λ t Kc ks).prod (t * Λ.G * Kc * FF.nk)
                FF.wl.length wm + 15 * HY.length + 30 * wy + 600)) Wm Wn mk) :=
  sr2lnkrtTuFq_eBw N.HT N.hMW Fm xv κv bv lv N.hG N.hWn N.hnk N.hnB N.hm N.hκ N.hκX N.hκM N.hJ N.hwl
    N.hWD N.hwm0 N.hwm1 N.hWm0 N.hWm1 N.hwY N.hY2 N.hYl N.hgM N.hdD N.hDm N.hM0 N.hM1 N.hV N.hmM

/-- The R-mask rule at the four-slot prefix. -/
theorem Sr2lnkrtTuChAMkR.rule4 {WM0 WM1 WM2 : List ℕ} {M Wn mk Wm w0 w1 w2 : ℕ}
    (N : Sr2lnkrtTuChAMkR W Λ t Kc nB WM0 WM1 WM2 M Wn mk Wm w0 w1 w2)
    (Fm : Sr2lnkrtTuFrame Λ W S PB D A n H K hvf μ P t Kc ks FR nT nF nB Dm dg sP st sK sFR snT snF snB)
    (xv κv bv lv : ℕ → ℕ) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off (fun τ => [xv τ, κv τ, bv τ, lv τ])
      fun ν _ _ _ env =>
        Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtTuNxRlB WM0 WM1 WM2 Λ Wn) env mk
          (fun p => sr2lnkrtTuNxMkV3 ks Wn Λ.G Kc p
            (2 ^ WM0.getD (p / Wn / 3 / Kc % Λ.G) 0 - 1) (2 ^ WM1.getD (p / Wn / 3 / Kc % Λ.G) 0 - 1)
            (2 ^ WM2.getD (p / Wn / 3 / Kc % Λ.G) 0 - 1))
          (sr2lnkrtTuNxMkT3 (15 * WM0.length + 30 * w0 + 200) (15 * WM1.length + 30 * w1 + 200)
            (15 * WM2.length + 30 * w2 + 200) Wm Wn mk) :=
  sr2lnkrtTuFq_rlB Fm xv κv bv lv N.hnB N.hMW N.hG N.hWn N.hmM N.hV N.hwm0 N.hwm1 N.hwm2 N.h0 N.h1 N.h2
    N.hM0 N.hM1 N.hM2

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
# Nested kind RAM, wTups chain A: the CR / CN / CJ stages of the list (`ModSr2LayNestedKindRamTuChAS2`)

Prefix `sr2lnkrtTuChAS`. **`sr2lnkrtTuChAS_six`**: the `Sr2lnkrtTuChAStuff` of a six-column per-tuple stage with header
`HvL h ID nT 1` (the stages CR, CN, CJ): `A[τ] = val τ`; the body rule `hb` is a hypothesis (quantified over the stage memory;
discharge it with `sr2lnkrtTuChACr_hb` etc.).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuChAS_kpost_val {PB D A n H : ℕ} {hv : List ℕ} {val val' : ℕ → ℕ} {μ μ' : ℕ → ℤ} {r : ℤ}
    (hvv : ∀ i < n, val i = val' i) (h : sr2lnkrtTuKPost PB D A n H hv val μ r μ') :
    sr2lnkrtTuKPost PB D A n H hv val' μ r μ' :=
  ⟨h.1, fun i hi => by rw [← hvv i hi]; exact h.2.1 i hi, h.2.2.1, h.2.2.2⟩

theorem sr2lnkrtTuChAS_bqval {nT : ℕ} (V : ℕ → ℕ → ℕ → ℕ) {i : ℕ} (hi : i < nT) :
    sr2lnkrtTuBqSVal (fun c => c) nT 1 V i = V i 0 0 := by
  have := sr2lnkrtTuBqS_val (off := fun c => c) (fun a b hab => hab) (m := nT) (dv := 1) (τ := i) (ρ := 0)
    (f := 0) hi (by simp) (by simp) V
  simpa using this

set_option maxHeartbeats 4000000 in
/-- **A six-column per-tuple stage** (CR, CN, CJ). -/
theorem sr2lnkrtTuChAS_six {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ} {z : Sr2lnkrtTuSz}
    {Λ : Sr2lnkrexrL} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm) (hnT : h.nT = z.nT)
    (hE : E = sr2lnkrtTuChAE B0 z)
    (hcx : h.Cx = sr2lnkrtTuLayCx B0 z) (hck : h.Ck = sr2lnkrtTuLayCk B0 z) (hcb : h.Cb = sr2lnkrtTuLayCb B0 z)
    (hcl : h.Cl = sr2lnkrtTuLayCl B0 z) (hcd : h.Cd = sr2lnkrtTuLayCd B0 z) (hck1 : h.Ck1 = sr2lnkrtTuLayCk1 B0 z)
    {p fp q iDiv iPow iLog A : ℕ} {body : Sr2lnkrexE} {V : ℕ → ℕ → ℕ → ℕ} {val : ℕ → ℕ} {tb : ℕ}
    (hVv : ∀ i < z.nT, V i 0 0 = val i)
    (hA1 : sr2lnkrtTuChAID B0 z + (z.nT + 1) ≤ A) (hA2 : A + z.nT ≤ sr2lnkrtTuChAONES B0 z)
    {xv κv bv lv dw k1 : ℕ → ℕ} {done : List Sr2lnkrtTuChATab}
    (hmID : (sr2lnkrtTuChAID B0 z, z.nT + 1, fun i => i) ∈ done)
    (hmx : (sr2lnkrtTuLayCx B0 z, z.nT, xv) ∈ done) (hmk : (sr2lnkrtTuLayCk B0 z, z.nT, κv) ∈ done)
    (hmb : (sr2lnkrtTuLayCb B0 z, z.nT, bv) ∈ done) (hml : (sr2lnkrtTuLayCl B0 z, z.nT, lv) ∈ done)
    (hmd : (sr2lnkrtTuLayCd B0 z, z.nT, dw) ∈ done) (hm1 : (sr2lnkrtTuLayCk1 B0 z, z.nT, k1) ∈ done)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + z.nT ≤ t.1))
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h (sr2lnkrtTuChAID B0 z) h.nT 1).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1) body))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1) body)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h (sr2lnkrtTuChAID B0 z) h.nT 1 s : ℕ) : ℤ) ≤ lim.word)
    (hW : ((lim.space + 16 * (2 * h.nT + h.nT + 8) : ℕ) : ℤ) ≤ lim.word) (hnT1 : 1 ≤ z.nT)
    {M : ℕ} (hMW : (M : ℤ) ≤ lim.word) (hM : sr2lnkrtTuChAE B0 z + 2 * z.nT + 2 ≤ M)
    (hxW : ∀ τ, (xv τ : ℤ) ≤ lim.word) (hκW : ∀ τ, (κv τ : ℤ) ≤ lim.word) (hbW : ∀ τ, (bv τ : ℤ) ≤ lim.word)
    (hlW : ∀ τ, (lv τ : ℤ) ≤ lim.word) (hdW : ∀ τ, (dw τ : ℤ) ≤ lim.word) (h1W : ∀ τ, (k1 τ : ℤ) ≤ lim.word)
    (hb : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D A h.nT B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h (sr2lnkrtTuChAID B0 z) h.nT 1) μ h.nT 1
        (fun c => c) (fun τ => [xv τ, κv τ, bv τ, lv τ, dw τ, k1 τ])
        fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν body env (V τ ρ f) tb) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, h.nT, B0, sr2lnkrtTuHvL h (sr2lnkrtTuChAID B0 z) h.nT 1, val,
        sr2lnkrtTuKT sr2lnkrtTuLayK h.nT (sr2lnkrtTuBqT sr2lnkrtTuLayK h.nT h.nT
          (130 + (130 + (130 + (130 + (130 + (130 + tb + 15) + 15) + 15) + 15) + 15) + 15))⟩ done := by
  have hlen := sr2lnkrtTuHvL_len h (sr2lnkrtTuChAID B0 z) h.nT 1
  have hc := sr2lnkrtTuLay_mono B0 z
  have hcc := sr2lnkrtTuChAS_cols B0 z
  have hE' := sr2lnkrtTuChAE_eq B0 z
  have hBE := C.BE
  have hEPB := C.EPB
  have hON : sr2lnkrtTuChAONES B0 z = sr2lnkrtTuChAID B0 z + (z.nT + 1) + 3 * z.nT := by
    simp only [sr2lnkrtTuChAONES, sr2lnkrtTuChACJ, sr2lnkrtTuChACN, sr2lnkrtTuChACR]; ring
  have hID : sr2lnkrtTuChAID B0 z = sr2lnkrtTuLayDWE B0 z + z.nE * z.nW := rfl
  have hWBe : sr2lnkrtTuLayWB B0 z = sr2lnkrtTuChAID B0 z + (5 * z.nT + 2) := rfl
  have hvW' : ∀ s < (sr2lnkrtTuHvL h (sr2lnkrtTuChAID B0 z) h.nT 1).length,
      (((sr2lnkrtTuHvL h (sr2lnkrtTuChAID B0 z) h.nT 1).getD s 0 : ℕ) : ℤ) ≤ lim.word :=
    fun s hs => by
      rw [hlen] at hs; rw [sr2lnkrtTuHvL_getD h _ _ _ s hs]; exact hvW s hs
  dsimp only [Sr2lnkrtTuChAStuff]
  refine ⟨fun μ hx hh => ?_, ?_, ⟨by omega, by omega⟩, ⟨le_rfl, by rw [hlen]; omega⟩, ?_⟩
  · have hcol : ∀ {T : ℕ} {y : ℕ → ℕ}, (T, z.nT, y) ∈ done → (∀ τ, (y τ : ℤ) ≤ lim.word) →
        T + z.nT ≤ sr2lnkrtTuChAID B0 z → B0 + sr2lnkrtTuLayK ≤ T →
        Sr2lnkrtTuInCol lim.word lim.space PB D A h.nT B0 sr2lnkrtTuLayK h.nT μ T y M := by
      intro T y hmem hyW hT1 hT2
      have hd1 := hdone _ hmem
      simp only at hd1
      exact ⟨by omega, ⟨Or.inl (by omega), Or.inr (by omega), by rcases hd1.2.2 with h | h <;> [left; right] <;> omega⟩,
        fun τ hτ => hh _ hmem τ (by show τ < z.nT; omega), hyW, by omega⟩
    have hIDμ : ∀ c ≤ h.nT, μ (sr2lnkrtTuChAID B0 z + c) = (c : ℤ) := fun c hc =>
      hh _ hmID c (by show c < z.nT + 1; omega)
    have c1 := hcol (T := h.Cx) (by rw [hcx]; exact hmx) hxW (by omega) (by omega)
    have c2 := hcol (T := h.Ck) (by rw [hck]; exact hmk) hκW (by omega) (by omega)
    have c3 := hcol (T := h.Cb) (by rw [hcb]; exact hmb) hbW (by omega) (by omega)
    have c4 := hcol (T := h.Cl) (by rw [hcl]; exact hml) hlW (by omega) (by omega)
    have c5 := hcol (T := h.Cd) (by rw [hcd]; exact hmd) hdW (by omega) (by omega)
    have c6 := hcol (T := h.Ck1) (by rw [hck1]; exact hm1) h1W (by omega) (by omega)
    refine (sr2lnkrtTuChASix_meets (lim := lim) (P := P) (p := p) (d := d + 1) (D := D) C
      (H := B0) (A := A) (ID := sr2lnkrtTuChAID B0 z) (μ := μ) (body := body) (V := V) (tb := tb) (M := M)
      ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ (Or.inl (by omega)) hp hfp hq hdiv hpow hlog hD hsp hsw (by omega)
      hvW hIDμ ⟨by omega, by omega⟩ (Or.inr (by omega)) (Or.inl (by omega)) hW (by omega) hMW c1 c2 c3 c4 c5 c6
      (hb μ hx hh)).mono le_rfl ?_
    intro r μ' hP
    exact sr2lnkrtTuChAS_kpost_val (fun i hi => by
      rw [sr2lnkrtTuChAS_bqval V (by omega), hVv i (by omega)]) hP
  · exact sr2lnkrtTuChAS_seqOk (M := lim.space) hsw (by omega) (by omega) (by omega) (by omega) hvW'
  · intro t ht
    obtain ⟨h1, h2, h3⟩ := hdone t ht
    simp only [Sr2lnkrtTuChACDisj]
    rw [hlen]
    exact ⟨Or.inr (by omega), by rcases h3 with h | h <;> [left; right] <;> omega, Or.inl (by omega)⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups chain A: CR / CN / CJ body rules from the mask rules (`ModSr2LayNestedKindRamTuChAS3`)

Prefix `sr2lnkrtTuChAS`. `sr2lnkrtTuChAS_crHb / _cnHb / _cjHb` : the `hb` hypothesis of `sr2lnkrtTuChAS_six` from the
four-slot mask rules `hT0 hE0 hR0`, the six-slot `hP6` (from `Sr2lnkrtTuChAMk*.rule4 / .rule6`) and the value bridges.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

variable {W : ℤ} {S PB D A n H K m dv N Wn Cb X Y numR PV tT tE tP tR : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ}
  {xv κv lv dw k1 : ℕ → ℕ} {bb : ℕ → Bool} {eT eE eP eR : ℕ → ℕ → Sr2lnkrexE}
  {T E' Pm Rm : ℕ → ℕ → Bool} {vT vE vP vR : ℕ → ℕ → ℕ}

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuChAS_crHb
    (hK : sr2lnkrtTuSlPV < K ∧ sr2lnkrtTuSlnR < K)
    (hT0 : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eT env N (vT τ) tT)
    (hE0 : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eE env N (vE τ) tE)
    (hP6 : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off
      (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ, dw τ, k1 τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eP env N (vP τ) tP)
    (hTv : ∀ τ < m, ∀ p < N, vT τ p = if T τ p then 1 else 0)
    (hEv : ∀ τ < m, ∀ p < N, vE τ p = if E' τ p then 1 else 0)
    (hPv : ∀ τ < m, ∀ p < N, vP τ p = if Pm τ p then 1 else 0)
    (hW1' : (1 : ℤ) ≤ W)
    (hnR : hvf sr2lnkrtTuSlnR = numR) (hPV : hvf sr2lnkrtTuSlPV = PV)
    (hCb : ∀ τ < m, ((range N).filter fun p => ((if bb τ then E' τ p else T τ p) && Pm τ p) = true).card ≤ Cb)
    (hX : numR ≤ X) (hP1 : 1 ≤ PV) (hY : PV ≤ Y) (hW : (sr2lnkrtTuNxCB N Cb X Y : ℤ) ≤ W) (hNW : (N : ℤ) ≤ W)
    (hKx : sr2lnkrtTuSlnW < K) (hNx : hvf sr2lnkrtTuSlnW * Wn = N)
    (hnWW : ((hvf sr2lnkrtTuSlnW : ℕ) : ℤ) ≤ W) (hWnW : (Wn : ℤ) ≤ W) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ, dw τ, k1 τ])
      fun ν τ _ _ env =>
        Sr2lnkrexG W S PB D ν
          (sr2lnkrtTuChACrB K Wn (sr2lnkrtTuNxAnd (sr2lnkrtTuNxQB (9 + K) eT eE) eP)) env
          (2 ^ ((range N).filter fun p => ((if bb τ then E' τ p else T τ p) && Pm τ p) = true).card *
            (numR / PV + 1))
          (15 + sr2lnkrtTuNxCT N (40 + tT + tE + tP + 20) Cb X Y + 45) := by
  have hRS := sr2lnkrtTuFq_rsB (bb := bb) (T := T) (E := E') (Pm := Pm) (mk := N) (tT := tT) (tE := tE) (tP := tP)
    (pf := fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ, dw τ, k1 τ]) (fun τ => rfl)
    (fun τ => by simp) hW1' (sr2lnkrtTuP6_ext (ex := dw) (ex' := k1) hT0 hTv)
    (sr2lnkrtTuP6_ext (ex := dw) (ex' := k1) hE0 hEv) (sr2lnkrtTuStWb_rw hP6 hPv)
  exact sr2lnkrtTuChACr_hb (rs := fun τ p => (if bb τ then E' τ p else T τ p) && Pm τ p) hK (fun τ => rfl) hRS hnR hPV
    hCb hX hP1 hY hW hNW hKx hNx hnWW hWnW

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuChAS_nsRule
    (hT0 : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eT env N (vT τ) tT)
    (hE0 : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eE env N (vE τ) tE)
    (hP6 : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off
      (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ, dw τ, k1 τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eP env N (vP τ) tP)
    (hR0 : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eR env N (vR τ) tR)
    (hTv : ∀ τ < m, ∀ p < N, vT τ p = if T τ p then 1 else 0)
    (hEv : ∀ τ < m, ∀ p < N, vE τ p = if E' τ p then 1 else 0)
    (hPv : ∀ τ < m, ∀ p < N, vP τ p = if Pm τ p then 1 else 0)
    (hRv : ∀ τ < m, ∀ p < N, vR τ p = if Rm τ p then 1 else 0)
    (hW1' : (1 : ℤ) ≤ W) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ, dw τ, k1 τ])
      fun ν τ _ _ env =>
        Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtTuNxNs eR eP (sr2lnkrtTuNxQB (9 + K) eT eE)) env N
          (fun p => if (Rm τ p && !Pm τ p && !(if bb τ then E' τ p else T τ p)) then 1 else 0)
          (tR + tP + (40 + tT + tE) + 120) :=
  sr2lnkrtTuFq_nsB (bb := bb) (T := T) (E := E') (Pm := Pm) (Rm := Rm) (mk := N)
    (pf := fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ, dw τ, k1 τ]) (fun τ => rfl)
    (fun τ => by simp) hW1' (sr2lnkrtTuP6_ext (ex := dw) (ex' := k1) hT0 hTv)
    (sr2lnkrtTuP6_ext (ex := dw) (ex' := k1) hE0 hEv) (sr2lnkrtTuStWb_rw hP6 hPv)
    (sr2lnkrtTuP6_ext (ex := dw) (ex' := k1) hR0 hRv)



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups assembly: the SIG rule at the six-slot prefix (`ModSr2LayNestedKindRamTuAsSg`)

Prefix `sr2lnkrtTuAs`. **`sr2lnkrtTuAs_sigHb`**: the `hb` of `sr2lnkrtTuTlSg_meets` (value = crossing count
`#{p < N | Pm p, ¬Q p, (p / DD) % nG = f}`) from the four-slot mask rules `hT0 hE0` and the six-slot `hP6`
(the same hypotheses as `sr2lnkrtTuChAS_crHb`), via `P6_ext` / `StWb_rw`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

variable {W : ℤ} {S PB D A n H K m dv N Q DD nG tT tE tP : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ}
  {xv κv lv dw k1 : ℕ → ℕ} {bb : ℕ → Bool} {eT eE eP : ℕ → ℕ → Sr2lnkrexE}
  {T E' Pm : ℕ → ℕ → Bool} {vT vE vP : ℕ → ℕ → ℕ}

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAs_sigHb {sN sDD : ℕ} (hQ : N / DD ≤ Q) (hsN : sN < K) (hvN : hvf sN = N) (hsD : sDD < K)
    (hvD : hvf sDD = DD)
    (hT0 : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eT env N (vT τ) tT)
    (hE0 : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eE env N (vE τ) tE)
    (hP6 : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off
      (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ, dw τ, k1 τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eP env N (vP τ) tP)
    (hTv : ∀ τ < m, ∀ p < N, vT τ p = if T τ p then 1 else 0)
    (hEv : ∀ τ < m, ∀ p < N, vE τ p = if E' τ p then 1 else 0)
    (hPv : ∀ τ < m, ∀ p < N, vP τ p = if Pm τ p then 1 else 0)
    (hW1 : (1 : ℤ) ≤ W) (hDD : 1 ≤ DD) (hnG : 1 ≤ nG) (hdvG : dv ≤ nG)
    (hB : ((N + DD + nG + nG + 2 : ℕ) : ℤ) ≤ W) (hNW : ((N : ℤ) + 1) ≤ W) (hNW' : (N : ℤ) ≤ W) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ, dw τ, k1 τ])
      fun ν τ _ f env =>
        Sr2lnkrexG W S PB D ν (sr2lnkrtTuTlSgB K sN sDD eT eE eP nG) env
          ((range N).filter fun p => (Pm τ p && !(if bb τ then E' τ p else T τ p)) &&
            decide ((p / DD) % nG = f)).card
          (15 + sr2lnkrtTuNxCtT N (sr2lnkrtTuTlSgMT2 Q tT tE tP) + 15) :=
  sr2lnkrtTuTlSg_hb2 hQ hsN hvN hsD hvD (bb := bb) (T := T) (E := E') (Pm := Pm) (fun τ => rfl) (fun τ => by simp) hW1 hDD hnG hdvG
    hB hNW hNW' (sr2lnkrtTuP6_ext (ex := dw) (ex' := k1) hT0 hTv)
    (sr2lnkrtTuP6_ext (ex := dw) (ex' := k1) hE0 hEv) (sr2lnkrtTuStWb_rw hP6 hPv)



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
# Nested kind RAM, wTups tail: `Stuff` lemmas of SIG, TT (`ModSr2LayNestedKindRamTuAsG3a`)

Generic `Sr2lnkrtTuChAStuff` lemmas in the style of `ChAS1`..`ChAS6`, to be chained by
`sr2lnkrtTuChAS_ok_cons`. Placements, addresses and numeric bounds are hypotheses. Common conventions: the header is at `H = B0`
(length `hv.length`); `hdone : ∀ t ∈ done, B0 + K ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + n ≤ t.1)`; memory-form facts about
tables already done come from `Sr2lnkrtTuChACHolds μ done` and membership `(T, len, y) ∈ done`; the mask rules / expression rules
are hypotheses quantified over `μ` with `Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done → ..`.

## Statements (exact; see the theorems for the full hypothesis lists)

* **`sr2lnkrtTuAsG3_sig`** (this file): conclusion
  `Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 ⟨p, A, nG * h.nT, B0, sr2lnkrtTuHvL h ID h.nT nG,
     sr2lnkrtTuBqSVal (fun c => c) h.nT nG (fun τ _ f => ((Finset.range N).filter fun p => (Pm τ p && !(if bb τ then E' τ p else T τ p)) &&
       decide ((p / DD) % nG = f)).card),
     sr2lnkrtTuKT sr2lnkrtTuLayK (nG * h.nT) (sr2lnkrtTuBqT sr2lnkrtTuLayK (nG * h.nT) h.nT
       (130 + (130 + (130 + (130 + (130 + (130 + (15 + sr2lnkrtTuNxCtT N (sr2lnkrtTuTlSgMT2 Q tT tE tP) + 15) + 15) + 15) + 15) + 15) + 15))⟩ done`.
  The post cells then give `sr2lnkrtTuAs_sigCell` / `_sigField` (`SIG τ = A + τ nG`) and `sr2lnkrtTuAs_sigV` (needs `Y.env κ = sr2lnktEnvF ..`).
  Hypotheses: ID table `(ID, h.nT + 1, fun i => i) ∈ done`, the six columns `(Cx..Ck1, h.nT, xv/κv/(if bb τ then 1 else 0)/lv/dw/k1) ∈ done`,
  `hT0 hE0 hP6` (four-slot and six-slot mask rules), `hTv hEv hPv`, `hDD hnG hB hNW hNW'`.
* **`sr2lnkrtTuAsG3_tt`** (this file): conclusion
  `Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 ⟨p, A, 8 * h.nT, B0, sr2lnkrtTuHvL h ID h.nT 8,
     sr2lnkrtTuBqSVal (fun c => c) h.nT 8 (fun τ _ f => sr2lnkrtTuTlTTV pIn pOut JB SG nG cb cr cj oj ow sb τ f),
     sr2lnkrtTuKT sr2lnkrtTuLayK (8 * h.nT) (sr2lnkrtTuBqT sr2lnkrtTuLayK nb h.nT 600)⟩ done`.
  Hypotheses: the six input tables `(Cb, _, cb) (CR, _, cr) (CJ, _, cj) (OJ, _, oj) (OW, _, ow) (SB, _, sb) ∈ done` (each of length `≥ h.nT`)
  and the ID table. Post: `sr2lnkrtTuAs_ttCell/_ttTab/_ttTabOf`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A column of `done` gives the `InCol` facts at the stage memory. -/
theorem sr2lnkrtTuAsG3_inCol {W : ℤ} {S PB D B0 E A n K m M T nc : ℕ} {μ : ℕ → ℤ} {done : List Sr2lnkrtTuChATab}
    {y : ℕ → ℕ} (hmem : (T, nc, y) ∈ done) (hh : Sr2lnkrtTuChACHolds μ done)
    (hdone : ∀ t ∈ done, B0 + K ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + n ≤ t.1))
    (hm : m ≤ nc) (hEPB : E ≤ PB) (hsp : PB ≤ S) (hyW : ∀ τ, (y τ : ℤ) ≤ W) (hM : E + 2 * m + 2 ≤ M) :
    Sr2lnkrtTuInCol W S PB D A n B0 K m μ T y M := by
  have hd1 := hdone _ hmem
  simp only at hd1
  exact ⟨by omega, ⟨Or.inl (by omega), Or.inr (by omega), by rcases hd1.2.2 with h | h <;> [left; right] <;> omega⟩,
    fun τ hτ => hh _ hmem τ (by show τ < nc; omega), hyW, by omega⟩

/-- A table of `done` gives the `TlTab` facts at the stage memory. -/
theorem sr2lnkrtTuAsG3_tab {W : ℤ} {S PB D B0 E A n K nT M B nB : ℕ} {μ : ℕ → ℤ} {done : List Sr2lnkrtTuChATab}
    {y : ℕ → ℕ} (hmem : (B, nB, y) ∈ done) (hh : Sr2lnkrtTuChACHolds μ done)
    (hdone : ∀ t ∈ done, B0 + K ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + n ≤ t.1))
    (hm : nT ≤ nB) (hEPB : E ≤ PB) (hsp : PB ≤ S) (hyW : ∀ τ, (y τ : ℤ) ≤ W) (hM : E + 1 ≤ M) :
    Sr2lnkrtTuTlTab W S PB D A n B0 K M nT B μ y := by
  have hd1 := hdone _ hmem
  simp only at hd1
  intro τ hτ
  exact ⟨by omega, Or.inl (by omega), ⟨Or.inl (by omega), Or.inr (by omega),
    by rcases hd1.2.2 with h | h <;> [left; right] <;> omega⟩,
    hh _ hmem τ (by show τ < nB; omega), hyW τ, by omega⟩

set_option maxHeartbeats 8000000 in
/-- **The SIG stage** of the tail list (table of `nG * nT` cells, `A + (τ nG + f)` = crossing count `f` of tuple `τ`). -/
theorem sr2lnkrtTuAsG3_sig {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {Λ : Sr2lnkrexrL} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {A ID nG N Q DD M tT tE tP sN sDD : ℕ} {eT eE eP : ℕ → ℕ → Sr2lnkrexE}
    (hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + nG * h.nT ≤ E)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h ID h.nT nG).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1) (sr2lnkrtTuTlSgB sr2lnkrtTuLayK sN sDD eT eE eP nG)))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1) (sr2lnkrtTuTlSgB sr2lnkrtTuLayK sN sDD eT eE eP nG))) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h ID h.nT nG s : ℕ) : ℤ) ≤ lim.word)
    (hW : ((lim.space + 16 * (2 * (nG * h.nT) + h.nT + 8) : ℕ) : ℤ) ≤ lim.word)
    (hnT : 1 ≤ h.nT) (hnG : 1 ≤ nG) (hQ : N / DD ≤ Q)
    {xv κv lv dw k1 : ℕ → ℕ} {bb : ℕ → Bool} {T E' Pm : ℕ → ℕ → Bool} {vT vE vP : ℕ → ℕ → ℕ}
    (hMW : (M : ℤ) ≤ lim.word) (hM' : E + 2 * h.nT + 2 ≤ M)
    (hxW : ∀ τ, (xv τ : ℤ) ≤ lim.word) (hκW : ∀ τ, (κv τ : ℤ) ≤ lim.word)
    (hbW : ∀ τ, (((if bb τ then 1 else 0 : ℕ)) : ℤ) ≤ lim.word)
    (hlW : ∀ τ, (lv τ : ℤ) ≤ lim.word) (hdW : ∀ τ, (dw τ : ℤ) ≤ lim.word) (h1W : ∀ τ, (k1 τ : ℤ) ≤ lim.word)
    {done : List Sr2lnkrtTuChATab}
    (hmID : (ID, h.nT + 1, fun i => i) ∈ done)
    (hmx : (h.Cx, h.nT, xv) ∈ done) (hmk : (h.Ck, h.nT, κv) ∈ done)
    (hmb : (h.Cb, h.nT, fun τ => if bb τ then 1 else 0) ∈ done)
    (hml : (h.Cl, h.nT, lv) ∈ done) (hmd : (h.Cd, h.nT, dw) ∈ done) (hm1 : (h.Ck1, h.nT, k1) ∈ done)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧
      (t.1 + t.2.1 ≤ A ∨ A + nG * h.nT ≤ t.1))
    (hT0 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D A (nG * h.nT) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h ID h.nT nG) μ h.nT nG (fun c => c)
        (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
        fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eT env N (vT τ) tT)
    (hE0 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D A (nG * h.nT) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h ID h.nT nG) μ h.nT nG (fun c => c)
        (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
        fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eE env N (vE τ) tE)
    (hP6 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D A (nG * h.nT) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h ID h.nT nG) μ h.nT nG (fun c => c)
        (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ, dw τ, k1 τ])
        fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eP env N (vP τ) tP)
    (hTv : ∀ τ < h.nT, ∀ p < N, vT τ p = if T τ p then 1 else 0)
    (hEv : ∀ τ < h.nT, ∀ p < N, vE τ p = if E' τ p then 1 else 0)
    (hPv : ∀ τ < h.nT, ∀ p < N, vP τ p = if Pm τ p then 1 else 0)
    (hW1 : (1 : ℤ) ≤ lim.word) (hDD : 1 ≤ DD)
    (hB : ((N + DD + nG + nG + 2 : ℕ) : ℤ) ≤ lim.word) (hNW : ((N : ℤ) + 1) ≤ lim.word)
    (hNW' : (N : ℤ) ≤ lim.word)
    (hsN : sN < sr2lnkrtTuLayK) (hvN : sr2lnkrtTuHvf h ID h.nT nG sN = N)
    (hsD : sDD < sr2lnkrtTuLayK) (hvD : sr2lnkrtTuHvf h ID h.nT nG sDD = DD) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, nG * h.nT, B0, sr2lnkrtTuHvL h ID h.nT nG,
        sr2lnkrtTuBqSVal (fun c => c) h.nT nG (fun τ _ f =>
          ((Finset.range N).filter fun p => (Pm τ p && !(if bb τ then E' τ p else T τ p)) &&
            decide ((p / DD) % nG = f)).card),
        sr2lnkrtTuKT sr2lnkrtTuLayK (nG * h.nT) (sr2lnkrtTuBqT sr2lnkrtTuLayK (nG * h.nT) h.nT
          (130 + (130 + (130 + (130 + (130 + (130 + (15 + sr2lnkrtTuNxCtT N (sr2lnkrtTuTlSgMT2 Q tT tE tP) + 15)
            + 15) + 15) + 15) + 15) + 15) + 15))⟩ done := by
  have hlen := sr2lnkrtTuHvL_len h ID h.nT nG
  have hEPB := C.EPB
  have hBE := C.BE
  have hvW' : ∀ s < (sr2lnkrtTuHvL h ID h.nT nG).length,
      (((sr2lnkrtTuHvL h ID h.nT nG).getD s 0 : ℕ) : ℤ) ≤ lim.word :=
    fun s hs => by rw [hlen] at hs; rw [sr2lnkrtTuHvL_getD h _ _ _ s hs]; exact hvW s hs
  have hIDd := hdone _ hmID
  simp only at hIDd
  dsimp only [Sr2lnkrtTuChAStuff]
  refine ⟨fun μ hx hh => ?_, ?_, ⟨by omega, by omega⟩, ⟨le_rfl, by rw [hlen]; omega⟩, ?_⟩
  · have hID : ∀ c ≤ h.nT, μ (ID + c) = (c : ℤ) := fun c hc => hh _ hmID c (by show c < h.nT + 1; omega)
    have hcol := fun {T : ℕ} {y : ℕ → ℕ} (hmem : (T, h.nT, y) ∈ done) (hyW : ∀ τ, (y τ : ℤ) ≤ lim.word) =>
      sr2lnkrtTuAsG3_inCol (M := M) (S := lim.space) (D := D) (m := h.nT) hmem hh hdone le_rfl hEPB (by omega) hyW hM'
    have hb := sr2lnkrtTuAs_sigHb hQ hsN hvN hsD hvD (S := lim.space) (hvf := sr2lnkrtTuHvf h ID h.nT nG) (bb := bb) (T := T) (E' := E')
      (Pm := Pm) (hT0 μ hx hh) (hE0 μ hx hh) (hP6 μ hx hh) hTv hEv hPv hW1 hDD hnG le_rfl hB hNW hNW'
    exact sr2lnkrtTuTlSg_meets (lim := lim) (P := P) (p := p) (d := d + 1) (D := D) (fp := fp) (q := q) C
      (H := B0) (A := A) (ID := ID) (nG := nG) (μ := μ) ⟨le_rfl, by omega⟩ ⟨by omega, hAr.2⟩ (Or.inl hAr.1)
      hp hfp hq hdiv hpow hlog hD hsp hsw (by omega) hvW hID ⟨by omega, by omega⟩
      (Or.inr (by omega)) (by rcases hIDd.2.2 with h' | h' <;> [left; right] <;> omega) hW hnT hnG hMW
      (hcol hmx hxW) (hcol hmk hκW) (hcol hmb hbW) (hcol hml hlW) (hcol hmd hdW) (hcol hm1 h1W) hb
  · exact sr2lnkrtTuChAS_seqOk (M := lim.space) hsw (by omega) (by omega) (by omega) (by omega) hvW'
  · intro t ht
    obtain ⟨h1, h2, h3⟩ := hdone t ht
    simp only [Sr2lnkrtTuChACDisj]
    rw [hlen]
    exact ⟨Or.inr (by omega), h3, Or.inl (by omega)⟩

set_option maxHeartbeats 8000000 in
/-- **The TT stage** of the tail list (table of `8 * nT` cells; the input tables are in `done`). -/
theorem sr2lnkrtTuAsG3_tt {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {Λ : Sr2lnkrexrL} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {A ID nb M : ℕ} {pIn pOut JB SG nG Cb Cr Cj Oj Ow Sb nCb nCr nCj nOj nOw nSb sCb sCr sCj sJB sOj sSG sOw sSb : ℕ}
    {cb cr cj oj ow sb : ℕ → ℕ}
    (hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + 8 * h.nT ≤ E)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h ID h.nT 8).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlTTE sr2lnkrtTuLayK pIn pOut nG sCb sCr sCj sJB sOj sSG sOw sSb))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hnb : 8 * h.nT ≤ nb) (hnbd : 8 ≤ nb) (hnbm : h.nT ≤ nb)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlTTE sr2lnkrtTuLayK pIn pOut nG sCb sCr sCj sJB sOj sSG sOw sSb)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h ID h.nT 8 s : ℕ) : ℤ) ≤ lim.word)
    (hW : ((lim.space + 16 * (2 * nb + h.nT + 8) : ℕ) : ℤ) ≤ lim.word)
    {done : List Sr2lnkrtTuChATab}
    (hmID : (ID, h.nT + 1, fun i => i) ∈ done)
    (hmCb : (Cb, nCb, cb) ∈ done) (hmCr : (Cr, nCr, cr) ∈ done) (hmCj : (Cj, nCj, cj) ∈ done)
    (hmOj : (Oj, nOj, oj) ∈ done) (hmOw : (Ow, nOw, ow) ∈ done) (hmSb : (Sb, nSb, sb) ∈ done)
    (hnCb : h.nT ≤ nCb) (hnCr : h.nT ≤ nCr) (hnCj : h.nT ≤ nCj) (hnOj : h.nT ≤ nOj) (hnOw : h.nT ≤ nOw)
    (hnSb : h.nT ≤ nSb)
    (hcbW : ∀ τ, (cb τ : ℤ) ≤ lim.word) (hcrW : ∀ τ, (cr τ : ℤ) ≤ lim.word) (hcjW : ∀ τ, (cj τ : ℤ) ≤ lim.word)
    (hojW : ∀ τ, (oj τ : ℤ) ≤ lim.word) (howW : ∀ τ, (ow τ : ℤ) ≤ lim.word) (hsbW : ∀ τ, (sb τ : ℤ) ≤ lim.word)
    (hMW : (M : ℤ) ≤ lim.word) (hM' : E + 2 * h.nT + 2 ≤ M) (hM8 : 8 ≤ M)
    (hc : (pIn : ℤ) ≤ lim.word ∧ (pOut : ℤ) ≤ lim.word ∧ (JB : ℤ) ≤ lim.word ∧ (SG : ℤ) ≤ lim.word ∧
      (nG : ℤ) ≤ lim.word)
    (hJ : ∀ τ < h.nT, (((JB + oj τ : ℕ)) : ℤ) ≤ lim.word)
    (hSg : ∀ τ < h.nT, (((SG + τ * nG : ℕ)) : ℤ) ≤ lim.word)
    (hτn : ∀ τ < h.nT, ((τ * nG : ℕ) : ℤ) ≤ lim.word)
    (hsCb : sCb < sr2lnkrtTuLayK) (hvCb : sr2lnkrtTuHvf h ID h.nT 8 sCb = Cb)
    (hsCr : sCr < sr2lnkrtTuLayK) (hvCr : sr2lnkrtTuHvf h ID h.nT 8 sCr = Cr)
    (hsCj : sCj < sr2lnkrtTuLayK) (hvCj : sr2lnkrtTuHvf h ID h.nT 8 sCj = Cj)
    (hsJB : sJB < sr2lnkrtTuLayK) (hvJB : sr2lnkrtTuHvf h ID h.nT 8 sJB = JB)
    (hsOj : sOj < sr2lnkrtTuLayK) (hvOj : sr2lnkrtTuHvf h ID h.nT 8 sOj = Oj)
    (hsSG : sSG < sr2lnkrtTuLayK) (hvSG : sr2lnkrtTuHvf h ID h.nT 8 sSG = SG)
    (hsOw : sOw < sr2lnkrtTuLayK) (hvOw : sr2lnkrtTuHvf h ID h.nT 8 sOw = Ow)
    (hsSb : sSb < sr2lnkrtTuLayK) (hvSb : sr2lnkrtTuHvf h ID h.nT 8 sSb = Sb)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧
      (t.1 + t.2.1 ≤ A ∨ A + 8 * h.nT ≤ t.1)) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, 8 * h.nT, B0, sr2lnkrtTuHvL h ID h.nT 8,
        sr2lnkrtTuBqSVal (fun c => c) h.nT 8
          (fun τ _ f => sr2lnkrtTuTlTTV pIn pOut JB SG nG cb cr cj oj ow sb τ f),
        sr2lnkrtTuKT sr2lnkrtTuLayK (8 * h.nT) (sr2lnkrtTuBqT sr2lnkrtTuLayK nb h.nT 600)⟩ done := by
  have hlen := sr2lnkrtTuHvL_len h ID h.nT 8
  have hEPB := C.EPB
  have hBE := C.BE
  have hvW' : ∀ s < (sr2lnkrtTuHvL h ID h.nT 8).length,
      (((sr2lnkrtTuHvL h ID h.nT 8).getD s 0 : ℕ) : ℤ) ≤ lim.word :=
    fun s hs => by rw [hlen] at hs; rw [sr2lnkrtTuHvL_getD h _ _ _ s hs]; exact hvW s hs
  have hIDd := hdone _ hmID
  simp only at hIDd
  dsimp only [Sr2lnkrtTuChAStuff]
  refine ⟨fun μ hx hh => ?_, ?_, ⟨by omega, by omega⟩, ⟨le_rfl, by rw [hlen]; omega⟩, ?_⟩
  · have hID : ∀ c ≤ h.nT, μ (ID + c) = (c : ℤ) := fun c hc => hh _ hmID c (by show c < h.nT + 1; omega)
    have htab := fun {B nB : ℕ} {y : ℕ → ℕ} (hmem : (B, nB, y) ∈ done) (hnB : h.nT ≤ nB)
      (hyW : ∀ τ, (y τ : ℤ) ≤ lim.word) =>
      sr2lnkrtTuAsG3_tab (M := M) (S := lim.space) (D := D) (nT := h.nT) hmem hh hdone hnB hEPB (by omega) hyW
        (by omega)
    exact sr2lnkrtTuTlTT_meets (lim := lim) (P := P) (p := p) (d := d + 1) (D := D) (fp := fp) (q := q) C
      (H := B0) (A := A) (n := 8 * h.nT) (offA := ID) (m := h.nT) (dv := 8) (nb := nb) (μ := μ) (fun c => c)
      ⟨le_rfl, by omega⟩ ⟨by omega, hAr.2⟩ (Or.inl hAr.1) hp hfp hq hdiv hpow hlog (fun a b hab => hab) rfl rfl
      hnb (by omega) hnbd hnbm hD hsp hsw (by omega) hvW hID ⟨by omega, by omega⟩
      (Or.inr (by omega)) (by rcases hIDd.2.2 with h' | h' <;> [left; right] <;> omega) hW le_rfl (by omega)
      (htab hmCb hnCb hcbW) (htab hmCr hnCr hcrW) (htab hmCj hnCj hcjW) (htab hmOj hnOj hojW)
      (htab hmOw hnOw howW) (htab hmSb hnSb hsbW) hMW (by omega) hM8 hc hJ hSg hτn hsCb hvCb hsCr hvCr hsCj hvCj hsJB hvJB hsOj hvOj hsSG hvSG hsOw hvOw hsSb hvSb
  · exact sr2lnkrtTuChAS_seqOk (M := lim.space) hsw (by omega) (by omega) (by omega) (by omega) hvW'
  · intro t ht
    obtain ⟨h1, h2, h3⟩ := hdone t ht
    simp only [Sr2lnkrtTuChACDisj]
    rw [hlen]
    exact ⟨Or.inr (by omega), h3, Or.inl (by omega)⟩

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
# Nested kind RAM, wTups tail: the `Stuff` lemma of ITM (`ModSr2LayNestedKindRamTuAsG3b`)

**`sr2lnkrtTuAsG3_itm`**: conclusion
`Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 ⟨p, A, 4 * nU, B0, hv, fun i => sr2lnkrtTuFiIt lab sh nT (i / 4) (i % 4),
  sr2lnkrtTuKT hv.length (4 * nU) (sr2lnkrtTuIpT hv.length nU nT 500 1500)⟩ done`
(`nU = sr2lnkrtTuFiIB lab nT`), from `sr2lnkrtTuTlItC_meets`. The header `hv` (any list with `4 ≤ hv.length`,
`hv.getD 0 0 = IB`, `1 = nT`, `2 = RB`, `3 = NL`) sits at `H = B0`. Hypotheses: tables of `done` (memberships with pointwise
value equations): `IB` (`nT + 1` cells `FiIB lab c`), `RB` (`FeRB lab τ`), `NL` (`lab.nLab τ`), `VOF` (at `(RB τ + ρ) nI + g`:
`(vOf τ ρ g).elim 0 (v.val + 1)`), `RCL`, `PH` (`PH[r] = sh τ ρ g`, `r = RCL[idx]`); the numeric `≤ M` side goals of
`sr2lnkrtTuTlItC_meets` are hypotheses. `hdone : ∀ t ∈ done, B0 + hv.length ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧
(t.1 + t.2.1 ≤ A ∨ A + 4 * nU ≤ t.1)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A table of `done` gives a memory-form cell fact. -/
theorem sr2lnkrtTuAsG3_cellM {W : ℤ} {S PB B0 E A n K B nB i : ℕ} {μ : ℕ → ℤ} {done : List Sr2lnkrtTuChATab}
    {y : ℕ → ℕ} (hmem : (B, nB, y) ∈ done) (hh : Sr2lnkrtTuChACHolds μ done)
    (hdone : ∀ t ∈ done, B0 + K ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + n ≤ t.1))
    (hi : i < nB) (hEPB : E ≤ PB) (hsp : PB ≤ S) (hyW : (y i : ℤ) ≤ W) :
    Sr2lnkrtTuTlCellM W S PB B0 K A n μ B i (y i) := by
  have hd1 := hdone _ hmem
  simp only at hd1
  exact ⟨hh _ hmem i hi, by omega, by omega, Or.inr (by omega),
    by rcases hd1.2.2 with h | h <;> [left; right] <;> omega, hyW⟩

set_option maxHeartbeats 8000000 in
/-- **The ITM stage** of the tail list. -/
theorem sr2lnkrtTuAsG3_itm {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {numR numJ nPv : ℕ} (lab : Sr2ltmLab numR numJ nPv) (sh : ℕ → ℕ → ℕ → ℕ)
    {hv : List ℕ} {nI VOF RCL PH A nT nU M sI sV sR sP : ℕ}
    (hsI : sI < hv.length) (hvI : hv.getD sI 0 = nI) (hsV : sV < hv.length) (hvV : hv.getD sV 0 = VOF)
    (hsR : sR < hv.length) (hvR : hv.getD sR 0 = RCL) (hsP : sP < hv.length) (hvP : hv.getD sP 0 = PH)
    (hp : P[p]? = some (sr2lake3sStBody fp hv.length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog
      (sr2lnkrtTuIpE hv.length (sr2lnkrtTuTlItE2 hv.length sI sV) (sr2lnkrtTuTlItE3 hv.length sI sV sR sP))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hnU : sr2lnkrtTuFiIB lab nT = nU) (hEPB : E ≤ PB) (hAr : B0 + hv.length ≤ A ∧ A + 4 * nU ≤ E)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuIpE hv.length (sr2lnkrtTuTlItE2 hv.length sI sV)
      (sr2lnkrtTuTlItE3 hv.length sI sV sR sP)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hK : 4 ≤ hv.length) (h1 : hv.getD 1 0 = nT)
    (hvW : ∀ s < hv.length, ((hv.getD s 0 : ℕ) : ℤ) ≤ lim.word)
    (hW : ((16 * (4 * nU + nT + sr2lnkrtTuFeRB lab nT + 8) : ℕ) : ℤ) ≤ lim.word)
    (hRBS : ∀ τ < nT, (sr2lnkrtTuFeRB lab τ : ℤ) ≤ lim.word)
    (hMW : (M : ℤ) ≤ lim.word)
    {done : List Sr2lnkrtTuChATab} {IB RB NL nIB nRB nNL nV nR nPh : ℕ} {ibv rbv nlv vofv rclv phv : ℕ → ℕ}
    (hv0 : hv.getD 0 0 = IB) (hv2 : hv.getD 2 0 = RB) (hv3 : hv.getD 3 0 = NL)
    (hmIB : (IB, nIB, ibv) ∈ done) (hmRB : (RB, nRB, rbv) ∈ done) (hmNL : (NL, nNL, nlv) ∈ done)
    (hmV : (VOF, nV, vofv) ∈ done) (hmR : (RCL, nR, rclv) ∈ done) (hmP : (PH, nPh, phv) ∈ done)
    (hnIB : nT + 1 ≤ nIB) (hnRB : nT ≤ nRB) (hnNL : nT ≤ nNL)
    (hibv : ∀ c ≤ nT, ibv c = sr2lnkrtTuFiIB lab c) (hrbv : ∀ τ < nT, rbv τ = sr2lnkrtTuFeRB lab τ)
    (hnlv : ∀ τ < nT, nlv τ = lab.nLab τ)
    (hibW : ∀ c ≤ nT, (ibv c : ℤ) ≤ lim.word) (hnlW : ∀ τ < nT, (nlv τ : ℤ) ≤ lim.word)
    (hvofW : ∀ i, (vofv i : ℤ) ≤ lim.word) (hrclW : ∀ i, (rclv i : ℤ) ≤ lim.word)
    (hphW : ∀ i, (phv i : ℤ) ≤ lim.word)
    (hvof : ∀ τ < nT, ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ,
      (sr2lnkrtTuFeRB lab τ + ρ) * nI + g < nV ∧
      vofv ((sr2lnkrtTuFeRB lab τ + ρ) * nI + g) = (lab.vOf τ ρ g).elim 0 (fun v => v.val + 1) ∧
      (sr2lnkrtTuFeRB lab τ + ρ) * nI + g + nI + ρ + sr2lnkrtTuFeRB lab τ + τ + 1 ≤ M)
    (hrcl : ∀ τ < nT, ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ, (lab.vOf τ ρ g).elim 0 (fun v => v.val + 1) ≠ 0 →
      ∃ r, (sr2lnkrtTuFeRB lab τ + ρ) * nI + g < nR ∧ rclv ((sr2lnkrtTuFeRB lab τ + ρ) * nI + g) = r ∧
        r < nPh ∧ phv r = sh τ ρ g)
    (hsh0 : ∀ τ < nT, ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ, (lab.vOf τ ρ g).elim 0 (fun v => v.val + 1) = 0 →
      sh τ ρ g = 0)
    (hdone : ∀ t ∈ done, B0 + hv.length ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧
      (t.1 + t.2.1 ≤ A ∨ A + 4 * nU ≤ t.1)) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, 4 * nU, B0, hv, fun i => sr2lnkrtTuFiIt lab sh nT (i / 4) (i % 4),
        sr2lnkrtTuKT hv.length (4 * nU) (sr2lnkrtTuIpT hv.length nU nT 500 1500)⟩ done := by
  have hvW' := hvW
  dsimp only [Sr2lnkrtTuChAStuff]
  refine ⟨fun μ hx hh => ?_, ?_, ⟨by omega, by omega⟩, ⟨le_rfl, by omega⟩, ?_⟩
  · have cell := fun {B nB i : ℕ} {y : ℕ → ℕ} (hmem : (B, nB, y) ∈ done) (hi : i < nB) (hyW : (y i : ℤ) ≤ lim.word) =>
      sr2lnkrtTuAsG3_cellM (W := lim.word) (S := lim.space) (PB := PB) (A := A) (n := 4 * nU) (K := hv.length)
        (B0 := B0) (E := E) hmem hh hdone hi hEPB (by omega) hyW
    refine sr2lnkrtTuTlItC_meets (lim := lim) (P := P) (p := p) (d := d + 1) (D := D) (fp := fp) (q := q)
      lab sh hsI hvI hsV hvV hsR hvR hsP hvP (hv := hv) (nI := nI) (VOF := VOF) (RCL := RCL) (PH := PH) (M := M) (A := A) (n := 4 * nU) (H := B0)
      (PB := PB) (nT := nT) (nU := nU) hp hfp hq hdiv hpow hlog hnU rfl (Or.inl (by omega)) (by omega) hD hsp hsw
      (by omega) (by omega) (Or.inl (by omega)) hK h1 hvW ?_ ?_ ?_ hW ?_ hMW ?_ ?_ hsh0
    · intro c hc
      have := cell (B := IB) (nB := nIB) (i := c) (y := ibv) hmIB (by omega) (hibW c hc)
      rw [hv0]
      obtain ⟨a1, -, a3, a4, a5, -⟩ := this
      exact ⟨by rw [a1, hibv c hc], a3, a4, a5⟩
    · intro τ hτ
      have := cell (B := RB) (nB := nRB) (i := τ) (y := rbv) hmRB (by omega) (by rw [hrbv τ hτ]; exact hRBS τ hτ)
      rw [hv2]
      obtain ⟨a1, -, a3, a4, a5, -⟩ := this
      exact ⟨by rw [a1, hrbv τ hτ], a3, a4, a5⟩
    · intro τ hτ
      have := cell (B := NL) (nB := nNL) (i := τ) (y := nlv) hmNL (by omega) (hnlW τ hτ)
      rw [hv3]
      obtain ⟨a1, -, a3, a4, a5, -⟩ := this
      exact ⟨by rw [a1, hnlv τ hτ], a3, a4, a5⟩
    · intro τ hτ
      have := cell (B := RB) (nB := nRB) (i := τ) (y := rbv) hmRB (by omega) (by rw [hrbv τ hτ]; exact hRBS τ hτ)
      rw [hv2]
      exact ⟨this.2.1, hRBS τ hτ⟩
    · intro τ hτ ρ hρ g hg
      obtain ⟨b1, b2, b3⟩ := hvof τ hτ ρ hρ g hg
      have := cell (B := VOF) (nB := nV) (i := (sr2lnkrtTuFeRB lab τ + ρ) * nI + g) (y := vofv) hmV b1
        (hvofW _)
      rw [b2] at this
      exact ⟨this, b3⟩
    · intro τ hτ ρ hρ g hg hz
      obtain ⟨r, c1, c2, c3, c4⟩ := hrcl τ hτ ρ hρ g hg hz
      have e1 := cell (B := RCL) (nB := nR) (i := (sr2lnkrtTuFeRB lab τ + ρ) * nI + g) (y := rclv) hmR c1
        (hrclW _)
      have e2 := cell (B := PH) (nB := nPh) (i := r) (y := phv) hmP c3 (hphW _)
      rw [c2] at e1
      rw [c4] at e2
      exact ⟨r, e1, e2⟩
  · exact sr2lnkrtTuChAS_seqOk (M := lim.space) hsw (by omega) (by omega) (by omega) (by omega) hvW'
  · intro t ht
    obtain ⟨h1, h2, h3⟩ := hdone t ht
    simp only [Sr2lnkrtTuChACDisj]
    exact ⟨Or.inr (by omega), h3, Or.inl (by omega)⟩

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
# Nested kind RAM, wTups tail: the edge-indexed six-slot prefix (`ModSr2LayNestedKindRamTuTlEd`)

Prefix `sr2lnkrtTuTlEd`. Generic. A block-decoded stage with one block per EDGE `q` (`m = nE`, `dv = 1`, `off = id`; the
caller keeps an identity table `[0, 1, .., nE]` at `offA`). The prefix of block `q` is the six-slot prefix
`[x, κ, b, λ, dw, κ₁]` of the tuple `τ q = EDGE[1 + 5 q + 4]` of the edge, except `dw q = DWE + q * nW` (the staged donor words of
the edge itself):
* `sr2lnkrtTuTlEc K sE sT` = `T[EDGE[5 q + 5]]` (header slots `sE`, `sT`), `sr2lnkrtTuTlEdw K sD snW` = `DWE + q * nW`;
* `sr2lnkrtTuTlEdP K body` = `P6E` of the six reads (the expression of the edge stages);
* **`sr2lnkrtTuTlEd_toBq`**: a body rule at the six-slot prefix gives the block-decode rule of `sr2lnkrtTuTlEdP K sE .. body`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The word `k` of the edge block `q` (`EDGE + (5 q + k)`; `k = 1 + f` is word `f` of the edge row `v', j, v, a, τ`). -/
abbrev sr2lnkrtTuTlEw (K sE k : ℕ) : Sr2lnkrexE := sr2lnkrtTuPfRd (3 + sE) (5 + K) 5 k

/-- A tuple column read through the tuple `τ q` of the edge `q`. -/
def sr2lnkrtTuTlEc (K sE sT : ℕ) : Sr2lnkrexE := .ld (.add (.v (3 + sT)) (sr2lnkrtTuTlEw K sE 5))

/-- The staged donor-word block of the edge: `DWE + q * nW`. -/
def sr2lnkrtTuTlEdw (K sD snW : ℕ) : Sr2lnkrexE := .add (.v (3 + sD)) (.mul (.v (5 + K)) (.v (3 + snW)))

/-- The edge prefix expression. -/
def sr2lnkrtTuTlEdP (K sE sCx sCk sCb sCl sD snW sCk1 : ℕ) (body : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lnkrtTuP6E (sr2lnkrtTuTlEc K sE sCx) (sr2lnkrtTuTlEc K sE sCk) (sr2lnkrtTuTlEc K sE sCb)
    (sr2lnkrtTuTlEc K sE sCl) (sr2lnkrtTuTlEdw K sD snW) (sr2lnkrtTuTlEc K sE sCk1) body

set_option maxHeartbeats 4000000 in
/-- **The tuple-column read through the edge's tuple.** -/
theorem sr2lnkrtTuTlEc_rdQ {W : ℤ} {S PB D A n H K m dv E T M sE sT : ℕ} {hvf : ℕ → ℕ}
    {μ : ℕ → ℤ} {off : ℕ → ℕ} (te y : ℕ → ℕ) (hsE : sE < K) (hvE : hvf sE = E)
    (hsT : sT < K) (hvT : hvf sT = T) (ex : ℕ → List ℕ)
    (hS1 : ∀ q < m, E + (q * 5 + 5) < S)
    (hK1 : ∀ q < m, Sr2lnkrtTuKeep PB D A n H K (E + (q * 5 + 5)) 1)
    (hμ1 : ∀ q < m, μ (E + (q * 5 + 5)) = te q)
    (hS2 : ∀ q < m, T + te q < S)
    (hK2 : ∀ q < m, Sr2lnkrtTuKeep PB D A n H K (T + te q) 1)
    (hμ2 : ∀ q < m, μ (T + te q) = y q) (hyW : ∀ q, (y q : ℤ) ≤ W) (htW : ∀ q, (te q : ℤ) ≤ W)
    (hMW : (M : ℤ) ≤ W)
    (hM1 : ∀ q < m, E + (q * 5 + 5) + 5 + q + 1 ≤ M) (hM2 : ∀ q < m, T + te q + 1 ≤ M) :
    Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν q _ _ xs =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuTlEc K sE sT) (xs ++ ex q) (y q) 400 := by
  intro ν hh hk q hq ρ hρ f hf xs hxs
  obtain ⟨hl, -, -, hhv, -, hτx, -⟩ := hxs
  have hKp1 := hK1 q hq
  have hKp2 := hK2 q hq
  have hy1 : ν (E + (q * 5 + 5)) = te q := by
    rw [hKp1.eq hk (by omega) (by omega), hμ1 q hq]
  have hy2 : ν (T + te q) = y q := by
    rw [hKp2.eq hk (by omega) (by omega), hμ2 q hq]
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have hM1' := hM1 q hq
  have hM2' := hM2 q hq
  have g1 : Sr2lnkrexG W S PB D ν (sr2lnkrtTuTlEw K sE 5) (xs ++ ex q) (te q) 130 := by
    refine Sr2lnkrexG.sr2lnkrtTuPf_rd (T := E) (τ := q) (M := M) ⟨by simp; omega, ?_⟩
      ⟨by simp; omega, ?_⟩ (hS1 q hq) ?_ hy1 (htW q) hMW (hM1 q hq)
    · rw [sr2lnkrexm_getD_left _ (by omega), hhv sE hsE, hvE]
    · rw [sr2lnkrexm_getD_left _ (by omega), hτx]
    · obtain ⟨h3 | h3, -, -⟩ := hKp1 <;> [left; right] <;> omega
  have gT : Sr2lnkrexG W S PB D ν (.v (3 + sT)) (xs ++ ex q) T 15 := by
    refine Sr2lnkrexG.vat (by simp; omega) ?_ (hWn T (by omega))
    rw [sr2lnkrexm_getD_left _ (by omega), hhv sT hsT, hvT]
  have ga := Sr2lnkrexG.add gT g1 (hWn _ (by omega))
  have := Sr2lnkrexG.ldv ga (hS2 q hq) (by obtain ⟨h3 | h3, -, -⟩ := hKp2 <;> [left; right] <;> omega)
    hy2 (hyW q)
  unfold sr2lnkrtTuTlEc
  exact this.mono (by omega)

set_option maxHeartbeats 4000000 in
/-- **The edge donor-block read.** -/
theorem sr2lnkrtTuTlEdw_rdQ {W : ℤ} {S PB D A n H K m dv Dw nW M sD snW : ℕ} {hvf : ℕ → ℕ}
    {μ : ℕ → ℤ} {off : ℕ → ℕ} (ex : ℕ → List ℕ) (hsD : sD < K) (hvD : hvf sD = Dw)
    (hsn : snW < K) (hvn : hvf snW = nW) (hMW : (M : ℤ) ≤ W)
    (hM : ∀ q < m, Dw + q * nW + nW + q + 1 ≤ M) :
    Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν q _ _ xs =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuTlEdw K sD snW) (xs ++ ex q) (Dw + q * nW) 200 := by
  intro ν hh hk q hq ρ hρ f hf xs hxs
  obtain ⟨hl, -, -, hhv, -, hτx, -⟩ := hxs
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have gD : Sr2lnkrexG W S PB D ν (.v (3 + sD)) (xs ++ ex q) Dw 15 := by
    refine Sr2lnkrexG.vat (by simp; omega) ?_ (hWn Dw (by have := hM q hq; omega))
    rw [sr2lnkrexm_getD_left _ (by omega), hhv sD hsD, hvD]
  have gq : Sr2lnkrexG W S PB D ν (.v (5 + K)) (xs ++ ex q) q 15 := by
    refine Sr2lnkrexG.vat (by simp; omega) ?_ (hWn q (by have := hM q hq; omega))
    rw [sr2lnkrexm_getD_left _ (by omega), hτx]
  have gn : Sr2lnkrexG W S PB D ν (.v (3 + snW)) (xs ++ ex q) nW 15 := by
    refine Sr2lnkrexG.vat (by simp; omega) ?_ (hWn nW (by have := hM q hq; omega))
    rw [sr2lnkrexm_getD_left _ (by omega), hhv snW hsn, hvn]
  have gm := Sr2lnkrexG.mul gq gn (hWn _ (by have := hM q hq; omega))
  have := Sr2lnkrexG.add gD gm (hWn _ (by have := hM q hq; omega))
  unfold sr2lnkrtTuTlEdw
  exact this.mono (by omega)

/-- The memory facts of one tuple column read through the edge's tuple (`y q` = the column value at `te q`). -/
structure Sr2lnkrtTuTlEdT (W : ℤ) (S PB D A n H K m : ℕ) (μ : ℕ → ℤ) (T M : ℕ) (te y : ℕ → ℕ) : Prop where
  hS : ∀ q < m, T + te q < S
  hK : ∀ q < m, Sr2lnkrtTuKeep PB D A n H K (T + te q) 1
  hμ : ∀ q < m, μ (T + te q) = y q
  hyW : ∀ q, (y q : ℤ) ≤ W
  hM : ∀ q < m, T + te q + 1 ≤ M

/-- The memory facts of the edge rows `EDGE[5 q + 5] = te q`. -/
structure Sr2lnkrtTuTlEdE (W : ℤ) (S PB D A n H K m : ℕ) (μ : ℕ → ℤ) (E M : ℕ) (te : ℕ → ℕ) : Prop where
  hS : ∀ q < m, E + (q * 5 + 5) < S
  hK : ∀ q < m, Sr2lnkrtTuKeep PB D A n H K (E + (q * 5 + 5)) 1
  hμ : ∀ q < m, μ (E + (q * 5 + 5)) = te q
  htW : ∀ q, (te q : ℤ) ≤ W
  hM : ∀ q < m, E + (q * 5 + 5) + 5 + q + 1 ≤ M

/-- **The body rule at the edge prefix gives the block-decode rule of the edge prefix expression.** -/
theorem sr2lnkrtTuTlEd_toBq {W : ℤ} {S PB D A n H K m dv M E Dw nW : ℕ} {hvf : ℕ → ℕ}
    {μ : ℕ → ℤ} {off : ℕ → ℕ} {sE sCx sCk sCb sCl sD snW sCk1 : ℕ}
    {Tx Tk Tb Tl Tk1 : ℕ} {te xv κv bv lv k1 : ℕ → ℕ} {body : Sr2lnkrexE} {V : ℕ → ℕ → ℕ → ℕ} {t : ℕ}
    (hsE : sE < K) (hvE : hvf sE = E) (hsx : sCx < K) (hvx : hvf sCx = Tx) (hsk : sCk < K)
    (hvk : hvf sCk = Tk) (hsb : sCb < K) (hvb : hvf sCb = Tb) (hsl : sCl < K) (hvl : hvf sCl = Tl)
    (hsk1 : sCk1 < K) (hvk1 : hvf sCk1 = Tk1) (hsD : sD < K) (hvD : hvf sD = Dw) (hsn : snW < K)
    (hvn : hvf snW = nW) (hMW : (M : ℤ) ≤ W)
    (HE : Sr2lnkrtTuTlEdE W S PB D A n H K m μ E M te)
    (c1 : Sr2lnkrtTuTlEdT W S PB D A n H K m μ Tx M te xv)
    (c2 : Sr2lnkrtTuTlEdT W S PB D A n H K m μ Tk M te κv)
    (c3 : Sr2lnkrtTuTlEdT W S PB D A n H K m μ Tb M te bv)
    (c4 : Sr2lnkrtTuTlEdT W S PB D A n H K m μ Tl M te lv)
    (c6 : Sr2lnkrtTuTlEdT W S PB D A n H K m μ Tk1 M te k1)
    (hM : ∀ q < m, Dw + q * nW + nW + q + 1 ≤ M)
    (hb : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off
      (fun q => [xv q, κv q, bv q, lv q, Dw + q * nW, k1 q])
      fun ν q ρ f env => Sr2lnkrexG W S PB D ν body env (V q ρ f) t) :
    Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν q ρ f xs =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuTlEdP K sE sCx sCk sCb sCl sD snW sCk1 body) xs (V q ρ f)
        (400 + (400 + (400 + (400 + (200 + (400 + t + 15) + 15) + 15) + 15) + 15) + 15) := by
  have r : ∀ {T sT : ℕ} {y : ℕ → ℕ} (hsT : sT < K) (hvT : hvf sT = T)
      (c : Sr2lnkrtTuTlEdT W S PB D A n H K m μ T M te y) (ex : ℕ → List ℕ),
      Sr2lnkrtTuBqSQ PB D A n H K hvf μ m dv off fun ν q _ _ xs =>
        Sr2lnkrexG W S PB D ν (sr2lnkrtTuTlEc K sE sT) (xs ++ ex q) (y q) 400 :=
    fun hsT hvT c ex => sr2lnkrtTuTlEc_rdQ (M := M) te _ hsE hvE hsT hvT ex HE.hS HE.hK HE.hμ c.hS c.hK
      c.hμ c.hyW HE.htW hMW HE.hM c.hM
  have h1 := r hsx hvx c1 (fun _ => [])
  have h2 := r hsk hvk c2 (fun q => [xv q])
  have h3 := r hsb hvb c3 (fun q => [xv q, κv q])
  have h4 := r hsl hvl c4 (fun q => [xv q, κv q, bv q])
  have h5 := sr2lnkrtTuTlEdw_rdQ (W := W) (S := S) (PB := PB) (D := D) (A := A) (n := n) (H := H) (K := K)
    (m := m) (dv := dv) (μ := μ) (off := off) (hvf := hvf) (nW := nW) (Dw := Dw) (M := M)
    (fun q => [xv q, κv q, bv q, lv q]) hsD hvD hsn hvn hMW hM
  have h6 := r hsk1 hvk1 c6 (fun q => [xv q, κv q, bv q, lv q, Dw + q * nW])
  exact sr2lnkrtTuP6_toBq (t1 := 400) (t2 := 400) (t3 := 400) (t4 := 400) (t5 := 200) (t6 := 400)
    xv κv bv lv (fun q => Dw + q * nW) k1 (by simpa using h1) (by simpa using h2) (by simpa using h3)
    (by simpa using h4) (by simpa using h5) (by simpa using h6) hb

theorem sr2lnkrtTuTlEd_val (V : ℕ → ℕ) {nE i : ℕ} (hi : i < nE) :
    sr2lnkrtTuBqSVal (fun c => c) nE 1 (fun q _ _ => V q) i = V i := by
  have := sr2lnkrtTuBqS_val (off := fun c => c) (fun a b hab => hab) (m := nE) (dv := 1) (τ := i) (ρ := 0)
    (f := 0) hi (by simp) (by omega) (fun q _ _ => V q)
  simpa using this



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
# Nested kind RAM, wTups tail: the per-edge tables EGL, ECL (`ModSr2LayNestedKindRamTuTlEg`)

Prefix `sr2lnkrtTuTlEg`. Body rules at the edge prefix `[x, κ, b, λ, dw, κ₁]` (block = edge `q`), environment `xs ++ pf q` (`13 + K`):
* `sr2lnkrtTuTlEw_G`: the edge word `EDGE[5 q + k]` (`k = 1` is `v'`, `2` is `j`, `3` is `v`, `4` is the pool word `a`, `5` is `τ`);
* **`sr2lnkrtTuTlCl_hb`** (ECL): `λ + PA * v'`, bridge `sr2lnkrtTuTlCl_eq` (the donor class of the frame);
* **`sr2lnkrtTuTlEg_hb`** (EGL): `b = 0 ? 0 : ind(a)`, bridge `sr2lnkrtTuTlEg_eq` (`lab.eg x`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- **The edge word read**, at any environment whose header and block index are the Bq ones. -/
theorem sr2lnkrtTuTlEw_G {W : ℤ} {S PB D A n H K E M q k y sE : ℕ} {hvf : ℕ → ℕ} {μ ν : ℕ → ℤ}
    {f ρ : ℕ} {xs ex : List ℕ} (hxs : Sr2lnkrtTuBqEnv K H PB hvf f q ρ xs) (hsE : sE < K)
    (hvE : hvf sE = E) (hS : E + (q * 5 + k) < S)
    (hKp : Sr2lnkrtTuKeep PB D A n H K (E + (q * 5 + k)) 1)
    (hk : ∀ x, sr2lnkrtTuXzO PB D x → (x < H ∨ H + K ≤ x) → (x < A ∨ A + n ≤ x) → ν x = μ x)
    (hμ : μ (E + (q * 5 + k)) = y) (hyW : (y : ℤ) ≤ W) (hMW : (M : ℤ) ≤ W)
    (hM : E + (q * 5 + k) + 5 + q + 1 ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuTlEw K sE k) (xs ++ ex) y 130 := by
  obtain ⟨hl, -, -, hhv, -, hτx, -⟩ := hxs
  have hy : ν (E + (q * 5 + k)) = y := by rw [hKp.eq hk (by omega) (by omega), hμ]
  refine Sr2lnkrexG.sr2lnkrtTuPf_rd (T := E) (τ := q) (M := M) ⟨by simp; omega, ?_⟩
    ⟨by simp; omega, ?_⟩ hS ?_ hy hyW hMW hM
  · rw [sr2lnkrexm_getD_left _ (by omega), hhv sE hsE, hvE]
  · rw [sr2lnkrexm_getD_left _ (by omega), hτx]
  · obtain ⟨h3 | h3, -, -⟩ := hKp <;> [left; right] <;> omega



/-- The flat individual index of the pool word `a` (the value of `sr2lnkrtTuNx_in`). -/
def sr2lnkrtTuTlInV (FT FA : Sr2lnkrexrF) (HY : List ℕ) (Λ : Sr2lnkrexrL) (t Kc : ℕ) (ks : ℕ → ℕ) (a : ℕ) : ℕ :=
  sr2itEncS (FT.bs Λ t Kc ks) fun i =>
    incSplitDigit (FA.bs Λ t Kc ks) a (i / 2 * 5 + i % 2) %
      2 ^ HY.getD (i / 2 / Kc % Λ.G * 2 + i % 2) 0 % (FT.bs Λ t Kc ks).getD i 1



section Bridge

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))

/-- **The flat individual index of the rule is `ind`.** -/
theorem sr2lnkrtTuTlInV_eq (FT FA : Sr2lnkrexrF) (HY : List ℕ) (Λ : Sr2lnkrexrL) (Kc : ℕ) (ks : ℕ → ℕ)
    (hKc : Kc = Γ.Kc) (hG : Λ.G = sr2lnklG ent)
    (hFT : FT.bs Λ t Kc ks = sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Z))
    (hFA : FA.bs Λ t Kc ks = sr2lnkrtEdStBA (Γ := Γ) t)
    (hHY : ∀ i, HY.getD (i / 2 / Γ.Kc % sr2lnklG ent * 2 + i % 2) 0 =
      if i % 2 = 0 then Z.hi (i / 2 / Γ.Kc % sr2lnklG ent) else Z.yi (i / 2 / Γ.Kc % sr2lnklG ent))
    (a : ℕ) :
    sr2lnkrtTuTlInV FT FA HY Λ t Kc ks a = (sr2lnktYOf Z t fp).ind (Γ.tag t a) := by
  rw [sr2lnkrtTuNx_in_eq Z t fp a]
  unfold sr2lnkrtTuTlInV
  subst hKc
  rw [hFT, hFA, hG]
  simp only [hHY]

/-- **The EGL bridge**: the rule value is `lab.eg x`. -/
theorem sr2lnkrtTuTlEg_eq {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (pIn pOut nP : ℕ)
    (x : Sr2lcEdge numR numJ nPv) (FT FA : Sr2lnkrexrF) (HY : List ℕ) (Λ : Sr2lnkrexrL) (Kc : ℕ)
    (ks : ℕ → ℕ) (hKc : Kc = Γ.Kc) (hG : Λ.G = sr2lnklG ent)
    (hFT : FT.bs Λ t Kc ks = sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Z))
    (hFA : FA.bs Λ t Kc ks = sr2lnkrtEdStBA (Γ := Γ) t)
    (hHY : ∀ i, HY.getD (i / 2 / Γ.Kc % sr2lnklG ent * 2 + i % 2) 0 =
      if i % 2 = 0 then Z.hi (i / 2 / Γ.Kc % sr2lnklG ent) else Z.yi (i / 2 / Γ.Kc % sr2lnklG ent))
    {bq aq : ℕ} (hb : bq = if sr2lnktB Γ (sr2lnktYOf Z t fp) (Γ.tag t (π x.2.1).val)
      (Γ.tag t x.2.2.2.val) then 1 else 0) (ha : aq = x.2.2.2.val) :
    (if bq = 0 then 0 else sr2lnkrtTuTlInV FT FA HY Λ t Kc ks aq) =
      (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).eg x := by
  rw [sr2lnkrtTuTlInV_eq Z t fp FT FA HY Λ Kc ks hKc hG hFT hFA hHY, ha]
  show _ = if sr2lnktB Γ (sr2lnktYOf Z t fp) _ _ then _ else 0
  subst hb
  split_ifs <;> simp_all

end Bridge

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
# Nested kind RAM, wTups tail: the per-edge tables ERW, ENM (`ModSr2LayNestedKindRamTuTlEr`)

Prefix `sr2lnkrtTuTlEr`. Body rules at the edge prefix (environment `xs ++ pf q`, `13 + K`), over the position builders `eS` (the
`RS` / `NS` mask builder of `sr2lnkrtTuFq_rsB / _nsB`) and `eF` (the donor-bit builder `sr2lnkrtTuNxDbE (11 + K)` of the edge's own
staged words `dw q = DWE + q * nW`, `sr2lnkrtTuDbQ_db`):
* **`sr2lnkrtTuTlEr_hb`** (ERW): `pack(S, f) + 2^|S| * (v' / PV)` (`sr2lnkrtTuNxErV`);
* **`sr2lnkrtTuTlEn_hb`** (ENM): `j / nP + SL * (a₁ / PA + AO * pack(S, f))` (`sr2lnkrtTuNxEnV`), `a₁ = POOL[j]`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Facts about the environment `xs ++ pf ++ ex` of an edge round. -/
theorem sr2lnkrtTuTlEr_env {K H PB f q ρ : ℕ} {hvf : ℕ → ℕ} {xs pf ex : List ℕ}
    (hxs : Sr2lnkrtTuBqEnv K H PB hvf f q ρ xs) (hpl : pf.length = 6) :
    (xs ++ pf).length = 13 + K ∧ (xs ++ pf ++ ex).length = 13 + K + ex.length ∧
    (∀ i, (xs ++ pf ++ ex).getD (13 + K + i) 0 = ex.getD i 0) ∧
    (∀ s < K, 3 + s < (xs ++ pf).length ∧ (xs ++ pf ++ ex).getD (3 + s) 0 = hvf s) ∧
    (∀ k < 13 + K, (xs ++ pf ++ ex).getD k 0 = (xs ++ pf).getD k 0) := by
  have h1 : (xs ++ pf).length = 13 + K := by simp [hxs.1, hpl]; omega
  refine ⟨h1, by rw [List.length_append, h1], fun i => ?_, fun s hs => ?_, fun k hk => ?_⟩
  · have := sr2lnkrexm_getD_app (xs ++ pf) ex i
    rwa [h1] at this
  · have h2 : 3 + s < (xs ++ pf).length := by rw [h1]; omega
    refine ⟨h2, ?_⟩
    rw [sr2lnkrexm_getD_left ex h2, sr2lnkrexm_getD_left pf (by rw [hxs.1]; omega)]
    exact hxs.2.2.2.1 s hs
  · exact sr2lnkrexm_getD_left ex (by omega)

/-- The ERW body. -/
def sr2lnkrtTuTlErB (K sE sPV sN : ℕ) (eS eF : ℕ → ℕ → Sr2lnkrexE) : Sr2lnkrexE :=
  .lett (.v (3 + sN)) (.lett (sr2lnkrtTuTlEw K sE 1) (sr2lnkrtTuNxErE (15 + K) (13 + K) (14 + K) (3 + sPV) eS eF))

set_option maxHeartbeats 4000000 in
/-- **The ERW rule.** -/
theorem sr2lnkrtTuTlEr_hb {W : ℤ} {S PB D A n H K m dv E N PV Cb X Y M sE sPV sN tS tF : ℕ} {hvf : ℕ → ℕ}
    {μ : ℕ → ℤ} {off : ℕ → ℕ} {pf : ℕ → List ℕ} {eS eF : ℕ → ℕ → Sr2lnkrexE}
    {rs fb : ℕ → ℕ → Bool} {vv : ℕ → ℕ} (hsN : sN < K) (hvN' : hvf sN = N) (hpl : ∀ q, (pf q).length = 6)
    (hsE : sE < K) (hvE : hvf sE = E) (hsP : sPV < K) (hvP : hvf sPV = PV)
    (hS : ∀ q < m, E + (q * 5 + 1) < S)
    (hKp : ∀ q < m, Sr2lnkrtTuKeep PB D A n H K (E + (q * 5 + 1)) 1)
    (hμ : ∀ q < m, μ (E + (q * 5 + 1)) = vv q) (hvW : ∀ q, (vv q : ℤ) ≤ W) (hMW : (M : ℤ) ≤ W)
    (hM : ∀ q < m, E + (q * 5 + 1) + 5 + q + 1 ≤ M)
    (hRS : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν q _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eS env N (fun p => if rs q p then 1 else 0) tS)
    (hF : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν q _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eF env N (fun p => if fb q p then 1 else 0) tF)
    (hCb : ∀ q < m, ((range N).filter fun p => rs q p).card ≤ Cb) (hX : ∀ q < m, vv q ≤ X)
    (hP1 : 1 ≤ PV) (hY : PV ≤ Y) (hW : (sr2lnkrtTuNxErB N Cb X Y : ℤ) ≤ W) (hNW : (N : ℤ) ≤ W) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν q _ _ env =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuTlErB K sE sPV sN eS eF) env
        (sr2lnkrtTuNxErV N (rs q) (fb q) (vv q) PV) (sr2lnkrtTuNxErT N tS tF Cb X Y + 405) := by
  intro ν hh hk q hq ρ hρ f hf xs hxs
  obtain ⟨hl1, hl2, hl3, hl4, hl5⟩ := sr2lnkrtTuTlEr_env (ex := [N, vv q]) hxs (hpl q)
  have hS1 := Sr2lnkrtTuNxB.sr2lnkrtTuNx_app (hRS ν hh hk q hq ρ hρ f hf xs hxs) [N, vv q]
  have hF1 := Sr2lnkrtTuNxB.sr2lnkrtTuNx_app (hF ν hh hk q hq ρ hρ f hf xs hxs) [N, vv q]
  have gN : Sr2lnkrexG W S PB D ν (.v (3 + sN)) (xs ++ pf q) N 15 :=
    Sr2lnkrexG.vat (by simp [hxs.1, hpl q]; omega)
      (by rw [sr2lnkrexm_getD_left _ (by rw [hxs.1]; omega), hxs.2.2.2.1 sN hsN, hvN']) hNW
  have g1 := sr2lnkrtTuTlEw_G (S := S) (A := A) (n := n) (ex := pf q ++ [N]) hxs hsE hvE
    (hS q hq) (hKp q hq) hk (hμ q hq) (hvW q) hMW (hM q hq)
  rw [← List.append_assoc] at g1
  have hvP' : (xs ++ pf q ++ [N, vv q]).getD (3 + sPV) 0 = PV := by
    rw [(hl4 _ hsP).2, hvP]
  have hvN : (xs ++ pf q ++ [N, vv q]).getD (13 + K) 0 = N := by
    simpa using hl3 0
  have hvv : (xs ++ pf q ++ [N, vv q]).getD (14 + K) 0 = vv q := by
    have := hl3 1; rw [show 13 + K + 1 = 14 + K by omega] at this; simpa using this
  have g2 := Sr2lnkrexG.sr2lnkrtTuNx_er (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := xs ++ pf q ++ [N, vv q]) (ℓ := 15 + K) (lm := 13 + K) (lv := 14 + K) (lPV := 3 + sPV)
    (m := N) (vv := vv q) (PV := PV) (tS := tS) (tF := tF) (Cb := Cb) (X := X) (Y := Y)
    (eS := eS) (eF := eF) (fun p => rs q p) (fun p => fb q p) (by rw [hl2]; simp; omega) (by omega)
    (by omega) (by have := hsP; omega) hvN hvv hvP' hS1 hF1 (hCb q hq) (hX q hq) hP1 hY hW
  have := Sr2lnkrexG.lett gN (Sr2lnkrexG.lett (by simpa using g1) (by simpa using g2))
  unfold sr2lnkrtTuTlErB
  exact this.mono (by omega)

/-- The ENM body: lets `N`, `j`, `nP`, `numJ`, `a₁ = POOL[j]` at levels `13 + K .. 17 + K`, then the name word. -/
def sr2lnkrtTuTlEnB (K sE sPOOL sPA snPv sN snP snJ : ℕ) (eS eF : ℕ → ℕ → Sr2lnkrexE) : Sr2lnkrexE :=
  .lett (.v (3 + sN)) (.lett (sr2lnkrtTuTlEw K sE 2) (.lett (.v (3 + snP)) (.lett (.v (3 + snJ))
    (.lett (.ld (.add (.v (3 + sPOOL)) (.v (14 + K))))
      (sr2lnkrtTuNxEnE (18 + K) (13 + K) (14 + K) (15 + K) (16 + K) (17 + K) (3 + sPA) (3 + snPv) eS eF)))))

set_option maxHeartbeats 4000000 in
/-- **The ENM rule.** -/
theorem sr2lnkrtTuTlEn_hb {W : ℤ} {S PB D A n H K m dv E POOL N nP nJ PA nPv Cb X Y M sE sPOOL sPA snPv sN snP snJ tS tF : ℕ}
    {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ} {pf : ℕ → List ℕ} {eS eF : ℕ → ℕ → Sr2lnkrexE}
    {rs fb : ℕ → ℕ → Bool} {jq a1 : ℕ → ℕ} (hsN' : sN < K) (hvN' : hvf sN = N)
    (hsP' : snP < K) (hvP' : hvf snP = nP) (hsJ' : snJ < K) (hvJ' : hvf snJ = nJ)
    (hpl : ∀ q, (pf q).length = 6)
    (hsE : sE < K) (hvE : hvf sE = E) (hsO : sPOOL < K) (hvO : hvf sPOOL = POOL)
    (hsA : sPA < K) (hvA : hvf sPA = PA) (hsN : snPv < K) (hvN : hvf snPv = nPv)
    (hS : ∀ q < m, E + (q * 5 + 2) < S)
    (hKp : ∀ q < m, Sr2lnkrtTuKeep PB D A n H K (E + (q * 5 + 2)) 1)
    (hμ : ∀ q < m, μ (E + (q * 5 + 2)) = jq q) (hjW : ∀ q, (jq q : ℤ) ≤ W) (hMW : (M : ℤ) ≤ W)
    (hM : ∀ q < m, E + (q * 5 + 2) + 5 + q + 1 ≤ M)
    (hSO : ∀ q < m, POOL + jq q < S)
    (hKO : ∀ q < m, Sr2lnkrtTuKeep PB D A n H K (POOL + jq q) 1)
    (hμO : ∀ q < m, μ (POOL + jq q) = a1 q) (haW : ∀ q, (a1 q : ℤ) ≤ W)
    (hMO : ∀ q < m, POOL + jq q + 1 ≤ M)
    (hRS : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν q _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eS env N (fun p => if rs q p then 1 else 0) tS)
    (hF : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν q _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eF env N (fun p => if fb q p then 1 else 0) tF)
    (hCb : ∀ q < m, ((range N).filter fun p => rs q p).card ≤ Cb) (hj : ∀ q < m, jq q ≤ X)
    (hJ : nJ ≤ X) (ha : ∀ q < m, a1 q ≤ X) (hPv : nPv ≤ X) (hnP1 : 1 ≤ nP) (hnP : nP ≤ Y)
    (hPA1 : 1 ≤ PA) (hPA : PA ≤ Y) (hW : (sr2lnkrtTuNxEnB N Cb X Y : ℤ) ≤ W) (hNW : (N : ℤ) ≤ W)
    (hnPW : (nP : ℤ) ≤ W) (hnJW : (nJ : ℤ) ≤ W) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν q _ _ env =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuTlEnB K sE sPOOL sPA snPv sN snP snJ eS eF) env
        (sr2lnkrtTuNxEnV N (rs q) (fb q) (jq q) nP nJ (a1 q) PA nPv)
        (sr2lnkrtTuNxEnT N tS tF X Y + 815) := by
  intro ν hh hk q hq ρ hρ f hf xs hxs
  obtain ⟨hl1, hl2, hl3, hl4, hl5⟩ := sr2lnkrtTuTlEr_env (ex := [N, jq q, nP, nJ, a1 q]) hxs (hpl q)
  have hS1 := Sr2lnkrtTuNxB.sr2lnkrtTuNx_app (hRS ν hh hk q hq ρ hρ f hf xs hxs) [N, jq q, nP, nJ, a1 q]
  have hF1 := Sr2lnkrtTuNxB.sr2lnkrtTuNx_app (hF ν hh hk q hq ρ hρ f hf xs hxs) [N, jq q, nP, nJ, a1 q]
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have gN : Sr2lnkrexG W S PB D ν (.v (3 + sN)) (xs ++ pf q) N 15 :=
    Sr2lnkrexG.vat (by simp [hxs.1, hpl q]; omega)
      (by rw [sr2lnkrexm_getD_left _ (by rw [hxs.1]; omega), hxs.2.2.2.1 sN hsN', hvN']) hNW
  have g1 := sr2lnkrtTuTlEw_G (S := S) (A := A) (n := n) (ex := pf q ++ [N]) hxs hsE hvE
    (hS q hq) (hKp q hq) hk (hμ q hq) (hjW q) hMW (hM q hq)
  rw [← List.append_assoc] at g1
  obtain ⟨e1, e2, e3, e4, e5⟩ := sr2lnkrtTuTlEr_env (ex := [N, jq q]) hxs (hpl q)
  obtain ⟨f1, f2, f3, f4, f5⟩ := sr2lnkrtTuTlEr_env (ex := [N, jq q, nP]) hxs (hpl q)
  obtain ⟨d1, d2, d3, d4, d5⟩ := sr2lnkrtTuTlEr_env (ex := [N, jq q, nP, nJ]) hxs (hpl q)
  have gnP : Sr2lnkrexG W S PB D ν (.v (3 + snP)) (xs ++ pf q ++ [N, jq q]) nP 15 :=
    Sr2lnkrexG.vat (by rw [e2]; simp; omega) (by rw [(e4 _ hsP').2, hvP']) hnPW
  have gnJ : Sr2lnkrexG W S PB D ν (.v (3 + snJ)) (xs ++ pf q ++ [N, jq q, nP]) nJ 15 :=
    Sr2lnkrexG.vat (by rw [f2]; simp; omega) (by rw [(f4 _ hsJ').2, hvJ']) hnJW
  have hPO : (xs ++ pf q ++ [N, jq q, nP, nJ]).getD (3 + sPOOL) 0 = POOL := by
    rw [(d4 _ hsO).2, hvO]
  have hJ' : (xs ++ pf q ++ [N, jq q, nP, nJ]).getD (14 + K) 0 = jq q := by
    have := d3 1; rw [show 13 + K + 1 = 14 + K by omega] at this; simpa using this
  have gP := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := xs ++ pf q ++ [N, jq q, nP, nJ]) (k := 3 + sPOOL) (y := POOL) (by rw [d2]; simp; omega) hPO
    (hWn POOL (by have := hMO q hq; omega))
  have gj := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := xs ++ pf q ++ [N, jq q, nP, nJ]) (k := 14 + K) (y := jq q) (by rw [d2]; simp; omega) hJ'
    (hjW q)
  have ga := Sr2lnkrexG.ldv (Sr2lnkrexG.add gP gj (hWn _ (by have := hMO q hq; omega))) (hSO q hq)
    (by obtain ⟨h3 | h3, -, -⟩ := hKO q hq <;> [left; right] <;> omega)
    (by rw [(hKO q hq).eq hk (by omega) (by omega), hμO q hq]) (haW q)
  have hvm : (xs ++ pf q ++ [N, jq q, nP, nJ, a1 q]).getD (13 + K) 0 = N := by simpa using hl3 0
  have hvj : (xs ++ pf q ++ [N, jq q, nP, nJ, a1 q]).getD (14 + K) 0 = jq q := by
    have := hl3 1; rw [show 13 + K + 1 = 14 + K by omega] at this; simpa using this
  have hvp : (xs ++ pf q ++ [N, jq q, nP, nJ, a1 q]).getD (15 + K) 0 = nP := by
    have := hl3 2; rw [show 13 + K + 2 = 15 + K by omega] at this; simpa using this
  have hvJ : (xs ++ pf q ++ [N, jq q, nP, nJ, a1 q]).getD (16 + K) 0 = nJ := by
    have := hl3 3; rw [show 13 + K + 3 = 16 + K by omega] at this; simpa using this
  have hva : (xs ++ pf q ++ [N, jq q, nP, nJ, a1 q]).getD (17 + K) 0 = a1 q := by
    have := hl3 4; rw [show 13 + K + 4 = 17 + K by omega] at this; simpa using this
  have g2 := Sr2lnkrexG.sr2lnkrtTuNx_en (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := xs ++ pf q ++ [N, jq q, nP, nJ, a1 q]) (ℓ := 18 + K) (lm := 13 + K) (lj := 14 + K)
    (lnP := 15 + K) (lnJ := 16 + K) (la := 17 + K) (lPA := 3 + sPA) (lnPv := 3 + snPv)
    (m := N) (j := jq q) (nP := nP) (numJ := nJ) (a := a1 q) (PA := PA) (nPv := nPv) (tS := tS) (tF := tF)
    (Cb := Cb) (X := X) (Y := Y) (eS := eS) (eF := eF) (fun p => rs q p) (fun p => fb q p)
    (by rw [hl2]; simp; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hvm hvj hvp hvJ hva (by rw [(hl4 _ hsA).2, hvA]) (by rw [(hl4 _ hsN).2, hvN])
    hS1 hF1 (hCb q hq) (hj q hq) hJ (ha q hq) hPv hnP1 hnP hPA1 hPA hW
  have := Sr2lnkrexG.lett gN (Sr2lnkrexG.lett (by simpa using g1) (Sr2lnkrexG.lett (by simpa using gnP)
    (Sr2lnkrexG.lett (by simpa using gnJ) (Sr2lnkrexG.lett (by simpa using ga) (by simpa using g2)))))
  unfold sr2lnkrtTuTlEnB
  exact this.mono (by omega)

section Bridge

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
  (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (pIn pOut nP : ℕ)

/-- **The ERW bridge.** `hS`: the mask `s` decides `RS` below `m`; `hf`: the donor bits are `nktBit` below `m`. -/
theorem sr2lnkrtTuTlEr_eq (x : Sr2lcEdge numR numJ nPv) {m : ℕ} {s f' : ℕ → Bool}
    (hS : ∀ p, p ∈ sr2lnktRS Γ t fp Y (sr2lnktB Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val))
      (Γ.tag t (π x.2.1).val) (sr2lnktK Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val)) ↔
        p < m ∧ s p = true)
    (hf : ∀ p < m, f' p = Γ.nktBit fp t x.1.val (π x.2.1).val p) :
    sr2lnkrtTuNxErV m s f' x.1.val (Γ.PV t) =
      (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).erow x := by
  obtain ⟨h1, h2⟩ := sr2lnkrtTuNx_pk_congr hS (f := Γ.nktBit fp t x.1.val (π x.2.1).val)
    (fun p hp => hf p ((hS p).1 hp).1)
  unfold sr2lnkrtTuNxErV
  rw [h1, h2]
  rfl

/-- **The ENM bridge.** -/
theorem sr2lnkrtTuTlEn_eq (x : Sr2lcEdge numR numJ nPv) {m : ℕ} {s f' : ℕ → Bool}
    (hS : ∀ p, p ∈ sr2lnktNS Γ t fp Y (sr2lnktB Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val))
      (Γ.tag t (π x.2.1).val) (sr2lnktK Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val)) ↔
        p < m ∧ s p = true)
    (hf : ∀ p < m, f' p = Γ.nktBit fp t x.1.val (π x.2.1).val p) :
    sr2lnkrtTuNxEnV m s f' x.2.1.val nP numJ (π x.2.1).val (Γ.PA t) nPv =
      (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).ename x := by
  obtain ⟨h1, -⟩ := sr2lnkrtTuNx_pk_congr hS (f := Γ.nktBit fp t x.1.val (π x.2.1).val)
    (fun p hp => hf p ((hS p).1 hp).1)
  unfold sr2lnkrtTuNxEnV
  rw [h1]
  rfl

end Bridge

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups tail, group G4: header-less fill stages (`ModSr2LayNestedKindRamTuAsG4Xz`)

Prefix `sr2lnkrtTuAsG4`. **`sr2lnkrtTuAsG4_xz`**: `Sr2lnkrtTuChAStuff` of the stage record `⟨p, A, n, H, [], val, sr2lnkrtTuXfT n tq⟩`
(`p = sr2lake3FillBody q`, the call args are `[A, n, H, PB]`; `H` is the address of a header TABLE of `done`, read by the expression;
the empty header `hv = []` makes the disjointness condition `t.1 + t.2.1 ≤ H ∨ H ≤ t.1`, so `H` must not lie strictly inside a done table).
Hypothesis `hG`: the expression rule at each round memory `ν` (agrees with `μ` on `XzO` outside `[A, A+i)`, holds `A[i'] = val i'`, `i' < i`)
for every `μ` with `Ext` and `Holds μ done`.
Instances in the other G4 files: Sr (`_sr`), Et (`_et`), Gs start table (`_gsSt`), Hd store, Rz fill.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAsG4_xz {lim : Limits} {P : Program} {p d q iDiv iPow iLog PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {A n H tq : ℕ} {e : Sr2lnkrexE} {val : ℕ → ℕ} {done : List Sr2lnkrtTuChATab}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog e))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hAO : A + n ≤ PB ∨ PB + D ≤ A) (hAS : A + n ≤ lim.space) (hD : 3 + sr2lnkrexDep e ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hAr : B0 ≤ A ∧ A + n ≤ E) (hHr : B0 ≤ H ∧ H ≤ E)
    (hdis : ∀ t ∈ done, Sr2lnkrtTuChACDisj PB D ⟨p, A, n, H, [], val, sr2lnkrtTuXfT n tq⟩ t)
    (hG : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      ∀ i < n, ∀ ν : ℕ → ℤ, (∀ i' < i, ν (A + i') = val i') →
        (∀ x, sr2lnkrtTuXzO PB D x → (x < A ∨ A + i ≤ x) → ν x = μ x) →
        Sr2lnkrexG lim.word lim.space PB D ν e [H, PB, i] (val i) tq)
    (hHs : H ≤ lim.space) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 ⟨p, A, n, H, [], val, sr2lnkrtTuXfT n tq⟩ done := by
  dsimp only [Sr2lnkrtTuChAStuff]
  refine ⟨fun μ hx hh => ?_, ?_, hAr, ?_, hdis⟩
  · have := sr2lnkrtTuXz_meets (lim := lim) (P := P) (p := p) (d := d + 1) (q := q) (μ := μ) (A := A) (n := n) (H := H)
      (PB := PB) (tq := tq) (val := val) hp hq hdiv hpow hlog hAO hAS hD hsp hsw hd (hG μ hx hh)
    simp only [sr2lake3sStArgs, List.map_nil, List.append_nil]
    refine this.mono le_rfl ?_
    rintro r μ' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun s hs => by simp at hs, fun x hx h4 h5 => h3 x hx h5⟩
  · exact sr2lnkrtTuChAS_seqOk (M := lim.space) hsw (by omega) (by omega) (by omega) (by omega)
      (by intro s hs; simp at hs)
  · exact ⟨hHr.1, by simpa using hHr.2⟩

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
# Nested kind RAM, wTups tail, group G4: Sr, Et, Gs-start Stuff lemmas (`ModSr2LayNestedKindRamTuAsG4Rows`)

Prefix `sr2lnkrtTuAsG4`. Instances of `sr2lnkrtTuAsG4_xz`; memory hypotheses are `∀ μ, Ext → Holds μ done → ..` forms of those of
`sr2lnkrtTuTlSr_meets` / `TlEt_meets` / `TlGsSt_meets`.
* `sr2lnkrtTuAsG4_sr`: record `⟨p, A, 8n, H, [], fun i => (EwRow lab π F nP (xq (i/8))).getD (i%8) 0, XfT (8n) (SrT n)⟩`.
* `sr2lnkrtTuAsG4_et`: record `⟨p, A, n, H, [], EtV row R0 nLm cZ DUMJ, XfT n (EtT n)⟩`.
* `sr2lnkrtTuAsG4_gsSt`: record `⟨p, STA, n, H, [], GsSt (fun q => row q 0), XfT n 600⟩`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAsG4_sr {lim : Limits} {P : Program} {p d q iDiv iPow iLog PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {numR numJ nPv : ℕ} {π : Fin numJ → Fin nPv} {F : Sr2lcFrame numR numJ nPv}
    {lab : Sr2ltmLab numR numJ nPv} {done : List Sr2lnkrtTuChATab}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuSrE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {A n H EDG POOL DWE nW EGL ERW ENM ECL CR CJ SB nP Bd : ℕ}
    (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ)
    (hAP : A + 8 * n ≤ PB) (hD : 3 + sr2lnkrexDep sr2lnkrtTuSrE ≤ D) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hnB : 16 * (8 * n + 10) ≤ Bd)
    (hAr : B0 ≤ A ∧ A + 8 * n ≤ E) (hHr : B0 ≤ H ∧ H ≤ E) (hHs : H ≤ lim.space)
    (hdis : ∀ t ∈ done, Sr2lnkrtTuChACDisj PB D ⟨p, A, 8 * n, H, [],
      fun i => (sr2lnkrtTuEwRow lab π F nP (xq (i / 8))).getD (i % 8) 0, sr2lnkrtTuXfT (8 * n) (sr2lnkrtTuSrT n)⟩ t)
    (hH : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      ∀ q < n, ∀ ν : ℕ → ℤ, (∀ x < PB, (x < A ∨ A + 8 * n ≤ x) → ν x = μ x) →
      Sr2lnkrtTuSrH lim.word lim.space PB ν lab H EDG POOL DWE nW EGL ERW ENM ECL CR CJ SB nP q (a1q q)
        ((F.cls ((xq q).1, π (xq q).2.1)).val) Bd (xq q)) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 ⟨p, A, 8 * n, H, [],
      fun i => (sr2lnkrtTuEwRow lab π F nP (xq (i / 8))).getD (i % 8) 0, sr2lnkrtTuXfT (8 * n) (sr2lnkrtTuSrT n)⟩ done := by
  refine sr2lnkrtTuAsG4_xz hp hq hdiv hpow hlog (Or.inl hAP) (by omega) hD hsp hsw hd hAr hHr hdis ?_ hHs
  intro μ hx hh i hi ν hw hfr
  have hν : ∀ x < PB, (x < A ∨ A + 8 * n ≤ x) → ν x = μ x := fun x hx' hx'' =>
    hfr x (Or.inl hx') (by omega)
  exact Sr2lnkrexG.sr2lnkrtTuSr_G (hH μ hx hh (i / 8) (by omega) ν hν) hi hnB

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAsG4_et {lim : Limits} {P : Program} {p d q iDiv iPow iLog PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuEtE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {done : List Sr2lnkrtTuChATab}
    {A n H REC R0 nLm cZ DUMJ : ℕ} (row : ℕ → ℕ → ℕ)
    (hAP : A + n ≤ PB) (hD : 3 + sr2lnkrexDep sr2lnkrtTuEtE ≤ D) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hAr : B0 ≤ A ∧ A + n ≤ E) (hHr : B0 ≤ H ∧ H ≤ E) (hHs : H ≤ lim.space)
    (hdis : ∀ t ∈ done, Sr2lnkrtTuChACDisj PB D ⟨p, A, n, H, [], sr2lnkrtTuEtV row R0 nLm cZ DUMJ,
      sr2lnkrtTuXfT n (sr2lnkrtTuEtT n)⟩ t)
    (hHA : ∀ s ≤ 4, H + s < A ∨ A + n ≤ H + s)
    (hRA : ∀ i < n, ∀ c < 8, REC + 8 * (i / 9) + c < A ∨ A + n ≤ REC + 8 * (i / 9) + c)
    (hRAp : ∀ i < n, 0 < i / 9 → REC + 8 * (i / 9 - 1) < A ∨ A + n ≤ REC + 8 * (i / 9 - 1))
    (hbnd : ∀ i < n, ((R0 + nLm * (i / 9) : ℕ) : ℤ) ≤ lim.word ∧ (cZ : ℤ) ≤ lim.word ∧
      (DUMJ : ℤ) ≤ lim.word ∧ (row (i / 9 - 1) 0 : ℤ) ≤ lim.word ∧
      (∀ c < 8, (row (i / 9) c : ℤ) ≤ lim.word) ∧ (R0 : ℤ) ≤ lim.word ∧ (nLm : ℤ) ≤ lim.word)
    (hPW : (PB : ℤ) ≤ lim.word) (hW : ((16 * (n + 11) : ℕ) : ℤ) ≤ lim.word)
    (hmem : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      (H + 4 < PB ∧ μ H = REC ∧ μ (H + 1) = R0 ∧ μ (H + 2) = nLm ∧ μ (H + 3) = cZ ∧ μ (H + 4) = DUMJ) ∧
      (∀ i < n, REC + 8 * (i / 9) + 8 ≤ PB ∧ ∀ c < 8, μ (REC + 8 * (i / 9) + c) = row (i / 9) c) ∧
      (∀ i < n, 0 < i / 9 → μ (REC + 8 * (i / 9 - 1)) = row (i / 9 - 1) 0)) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 ⟨p, A, n, H, [], sr2lnkrtTuEtV row R0 nLm cZ DUMJ,
      sr2lnkrtTuXfT n (sr2lnkrtTuEtT n)⟩ done := by
  refine sr2lnkrtTuAsG4_xz hp hq hdiv hpow hlog (Or.inl hAP) (by omega) hD hsp hsw hd hAr hHr hdis ?_ hHs
  intro μ hx hh i hi ν hw hfr
  have hk : ∀ x < PB, (x < A ∨ A + n ≤ x) → ν x = μ x := fun x hx' hx'' =>
    hfr x (Or.inl hx') (by omega)
  obtain ⟨⟨h0, h1, h2, h3, h4, h5⟩, hRec, hRecp⟩ := hmem μ hx hh
  have hH' : ∀ s ≤ 4, ν (H + s) = μ (H + s) := fun s hs => hk _ (by omega) (hHA s hs)
  obtain ⟨hr1, hr2⟩ := hRec i hi
  exact sr2lnkrtTuEt_G (H := H) (REC := REC) (R0 := R0) (nLm := nLm) (cZ := cZ) (DUMJ := DUMJ) (row := row)
    ⟨by omega, hPW, ⟨h0, by have := hH' 0 (by omega); simp only [Nat.add_zero] at this; rw [this]; exact h1,
      by rw [hH' 1 (by omega)]; exact h2, by rw [hH' 2 (by omega)]; exact h3,
      by rw [hH' 3 (by omega)]; exact h4, by rw [hH' 4 (by omega)]; exact h5⟩,
      ⟨hr1, fun c hc => by rw [hk _ (by omega) (hRA i hi c hc)]; exact hr2 c hc⟩,
      fun hp0 => by rw [hk _ (by have := (hRec i hi).1; omega) (hRAp i hi hp0)]; exact hRecp i hi hp0,
      hbnd i hi⟩ (hiM := le_of_lt hi) hW

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAsG4_gsSt {lim : Limits} {P : Program} {p d q iDiv iPow iLog PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuGsStE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {done : List Sr2lnkrtTuChATab}
    {n H REC nLm STA : ℕ} (row : ℕ → ℕ → ℕ)
    (hAP : STA + n ≤ PB) (hD : 3 + sr2lnkrexDep sr2lnkrtTuGsStE ≤ D) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hAr : B0 ≤ STA ∧ STA + n ≤ E) (hHr : B0 ≤ H ∧ H ≤ E) (hHs : H ≤ lim.space)
    (hdis : ∀ t ∈ done, Sr2lnkrtTuChACDisj PB D ⟨p, STA, n, H, [], sr2lnkrtTuGsSt (fun q => row q 0),
      sr2lnkrtTuXfT n 600⟩ t)
    (hM : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuTlGsM lim.word lim.space PB μ H REC STA nLm n row STA n) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 ⟨p, STA, n, H, [], sr2lnkrtTuGsSt (fun q => row q 0),
      sr2lnkrtTuXfT n 600⟩ done := by
  refine sr2lnkrtTuAsG4_xz hp hq hdiv hpow hlog (Or.inl hAP) (by omega) hD hsp hsw hd hAr hHr hdis ?_ hHs
  intro μ hx hh i hi ν hw hfr
  have hν : ∀ x < PB, (x < STA ∨ STA + n ≤ x) → ν x = μ x := fun x hx' hx'' =>
    hfr x (Or.inl hx') (by omega)
  exact sr2lnkrtTuGsSt_G ((hM μ hx hh).toH hν hi) (fun hp0 => by
    have := hw (i - 1) (by omega)
    exact_mod_cast this)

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
# Nested kind RAM, wTups tail, group G4: sort and RPB scatter, outside `ChAStg` (`ModSr2LayNestedKindRamTuAsG4Sort`)

Prefix `sr2lnkrtTuAsG4`. These two stages do not fit `Sr2lnkrtTuChAStg` (call args not `[A, n, H, PB]`, written range not `[A, A+n)`);
the assembly chains them with `sr2lnkrtTuChASeq_cons` directly. Each lemma gives the three inputs of that call:
`Sr2lnkrtTuChASeqOk lim.word args`, the `Meets` (for every `μ` with `Ext` and `Holds μ done`), and the ranges. The `Meets` post is
`Ext μ' ∧ Holds μ' (new :: rest) ∧ facts`, so the next stage continues with `done' := new :: rest` (`rest ⊆ done`: the old table
at the written range is dropped; every table of `rest` is disjoint from the written ranges).

**Sort** `sr2lnkrtTuAsG4_sort`: procedure `p` = `h2q3sSortBody`, `args = [m, 8, a, ws]` (`a` = REC, `ws` = SRT workspace of `8m` cells,
`a + 8 m ≤ ws`), time `500 * ((m+1) * (Nat.log 2 m + 1) * (8+1))`, hypotheses `Std lim`, `rows.length = m`, rows of length 8,
`hseg : ∀ μ, Ext μ → Holds μ done → Seg μ a rows.flatten`. Post: `Ext μ' ∧ Holds μ' rest ∧ Seg μ' a (h2Q3NSorted rows).flatten`
(`sr2lnkrtTuTlSort_cell` turns the `Seg` into cells).

**RPB scatter** `sr2lnkrtTuAsG4_gsSc`: procedure `p = sr2lnkrtTuSvBody q₁ q₂`, `args = [A, n, H, PB]` (`sr2lake3sStArgs A n H PB []`), time
`sr2lnkrtTuXsT n 800`; the table `(A, K, fun _ => 0)`, `K = nLm * n + 1`, is in `done` (the `Rz` fill). Post: `Ext μ' ∧ Holds μ' rest ∧
∀ x < K, μ' (A + x) = SvC (GsAd row nLm n) (fun i => row i 2) (fun _ => 0) n x`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Tables of `rest` are in `done` and avoid the ranges `[a, a+la)` and `[b, b+lb)`. -/
def Sr2lnkrtTuAsG4Rest (done rest : List Sr2lnkrtTuChATab) (a la b lb : ℕ) : Prop :=
  ∀ t ∈ rest, t ∈ done ∧ (t.1 + t.2.1 ≤ a ∨ a + la ≤ t.1) ∧ (t.1 + t.2.1 ≤ b ∨ b + lb ≤ t.1)


theorem sr2lnkrtTuAsG4_svC_congr (adr : ℕ → ℕ) (val : ℕ → ℤ) {c0 c1 : ℕ → ℤ} {x : ℕ} (h : c0 x = c1 x) :
    ∀ n, sr2lnkrtTuSvC adr val c0 n x = sr2lnkrtTuSvC adr val c1 n x
  | 0 => h
  | n + 1 => by
    simp only [sr2lnkrtTuSvC]
    rw [sr2lnkrtTuAsG4_svC_congr adr val h n]

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAsG4_gsSc {lim : Limits} {P : Program} {p d q₁ q₂ iDiv iPow iLog PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {done rest : List Sr2lnkrtTuChATab} {z : ℕ → ℕ}
    (hp : P[p]? = some (sr2lnkrtTuSvBody q₁ q₂))
    (hq₁ : P[q₁]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuGsAdE))
    (hq₂ : P[q₂]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuGsRvE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {n H REC nLm STA A : ℕ} (row : ℕ → ℕ → ℕ)
    (hEPB : E ≤ PB) (hAP : A + (nLm * n + 1) ≤ PB) (hD₁ : 3 + sr2lnkrexDep sr2lnkrtTuGsAdE ≤ D)
    (hD₂ : 3 + sr2lnkrexDep sr2lnkrtTuGsRvE ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hnw : (n : ℤ) ≤ lim.word)
    (hns : n ≤ lim.space) (hd : d + 2 < lim.depth)
    (hAr : B0 ≤ A ∧ A + (nLm * n + 1) ≤ E) (hHs : H ≤ lim.space)
    (hzm : (A, nLm * n + 1, z) ∈ done) (hz : ∀ x, z x = 0)
    (hrest : Sr2lnkrtTuAsG4Rest done rest A (nLm * n + 1) A (nLm * n + 1))
    (hrP : ∀ t ∈ rest, t.1 + t.2.1 ≤ PB)
    (hM : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuTlGsM lim.word lim.space PB μ H REC STA nLm n row A (nLm * n + 1))
    (hSt : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      ∀ i < n, μ (STA + i) = (sr2lnkrtTuGsSt (fun q => row q 0) i : ℕ) ∧
        (STA + i < A ∨ A + (nLm * n + 1) ≤ STA + i)) :
    Sr2lnkrtTuChASeqOk lim.word (sr2lake3sStArgs A n H PB []) ∧
    (∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Meets lim P p (d + 1) (sr2lake3sStArgs A n H PB []) μ (sr2lnkrtTuXsT n 800) fun r μ' =>
        r = 0 ∧ Sr2lnkrtTuExt PB D B0 E μ0 μ' ∧ Sr2lnkrtTuChACHolds μ' rest ∧
          ∀ x < nLm * n + 1, μ' (A + x) =
            sr2lnkrtTuSvC (sr2lnkrtTuGsAd row nLm n) (fun i => (row i 2 : ℤ)) (fun _ => 0) n x) := by
  refine ⟨sr2lnkrtTuChAS_seqOk (M := lim.space) hsw (by omega) hns hHs (by omega)
    (by intro s hs; simp at hs), fun μ hx hh => ?_⟩
  have hM' := hM μ hx hh
  have hSt' := hSt μ hx hh
  have := sr2lnkrtTuChAQz_xs (lim := lim) (P := P) (p := p) (d := d + 1) (μ := μ) (A := A) (n := n)
    (K := nLm * n + 1) (H := H) (PB := PB) (tq := 800) hp hq₁ hq₂ hdiv hpow hlog
    (sr2lnkrtTuGsAd row nLm n) (fun i => row i 2) (Or.inl hAP) (by omega) hD₁ hD₂ hsp hsw hnw (by omega)
    (fun i hi => sr2lnkrtTuGs_ad_lt hi) ?_
  · simp only [sr2lake3sStArgs, List.map_nil, List.append_nil]
    refine this.mono le_rfl ?_
    rintro r μ' ⟨h0, hc, hf⟩
    refine ⟨h0, fun x hxO hxe => ?_, fun t ht i hi => ?_, fun x hx => ?_⟩
    · rw [hf x hxO (by omega), hx x hxO hxe]
    · obtain ⟨hm, d1, d2⟩ := hrest t ht
      have hb := hrP t ht
      rw [hf (t.1 + i) (Or.inl (by omega)) (by rcases d1 with h | h <;> [left; right] <;> omega)]
      exact hh t hm i hi
    · rw [hc x hx]
      exact sr2lnkrtTuAsG4_svC_congr _ _ (by rw [hh _ hzm x (by show x < nLm * n + 1; omega)]; show ((z x : ℕ) : ℤ) = 0; rw [hz]; rfl) n
  · intro i hi ν hν
    have hν' : ∀ x < PB, (x < A ∨ A + (nLm * n + 1) ≤ x) → ν x = μ x := fun x hx hx' =>
      hν x (Or.inl hx) hx'
    have hH := hM'.toH hν' hi
    obtain ⟨e1, e2⟩ := hSt' i hi
    refine ⟨sr2lnkrtTuGsAd_G hH hi ?_, sr2lnkrtTuGsRv_G hH⟩
    rw [hν' _ (by have := hM'.st i hi; omega) e2, e1]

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
# Nested kind RAM, wTups assembly: the TT lab bridge (`ModSr2LayNestedKindRamTuAsTtB`)

Prefix `sr2lnkrtTuAs`. **`sr2lnkrtTuAs_ttEq`**: the eight table values `sr2lnkrtTuTlTTV ..` of the TT stage equal
`pop cR cJ JOF SIG nSig RB SB` given the column facts (`pop τ = if cb τ = 0 then pIn else pOut`, `cr = cR`, `cj = cJ`, `JOF τ = JB + oj τ`,
`SIG τ = SG + τ nG`, `nSig τ = nG`, `rb = ow`, `sb`). With `pop τ = if o then np-1 else 0` (`ModSr2LayNestedKindTupSz` l.355) take `pIn = 0`,
`pOut = np - 1`, `cb τ = 0 ↔ ¬ o`. **`sr2lnkrtTuAs_ttTabOf`**: the `Sr2lnkrtTuBeIn.tab` field straight from the TT `KPost`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAs_ttEq {pIn pOut JB SG nG nT : ℕ} {cb cr cj oj ow sb pop cR cJ jof sig nsig rb sb' : ℕ → ℕ}
    (e : ∀ τ < nT, pop τ = (if cb τ = 0 then pIn else pOut) ∧ cR τ = cr τ ∧ cJ τ = cj τ ∧ jof τ = JB + oj τ ∧
      sig τ = SG + τ * nG ∧ nsig τ = nG ∧ rb τ = ow τ ∧ sb' τ = sb τ) :
    ∀ τ < nT, sr2lnkrtTuTlTTV pIn pOut JB SG nG cb cr cj oj ow sb τ 0 = pop τ ∧
      sr2lnkrtTuTlTTV pIn pOut JB SG nG cb cr cj oj ow sb τ 1 = cR τ ∧
      sr2lnkrtTuTlTTV pIn pOut JB SG nG cb cr cj oj ow sb τ 2 = cJ τ ∧
      sr2lnkrtTuTlTTV pIn pOut JB SG nG cb cr cj oj ow sb τ 3 = jof τ ∧
      sr2lnkrtTuTlTTV pIn pOut JB SG nG cb cr cj oj ow sb τ 4 = sig τ ∧
      sr2lnkrtTuTlTTV pIn pOut JB SG nG cb cr cj oj ow sb τ 5 = nsig τ ∧
      sr2lnkrtTuTlTTV pIn pOut JB SG nG cb cr cj oj ow sb τ 6 = rb τ ∧
      sr2lnkrtTuTlTTV pIn pOut JB SG nG cb cr cj oj ow sb τ 7 = sb' τ := by
  intro τ hτ
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := e τ hτ
  simp [sr2lnkrtTuTlTTV, e0, e1, e2, e3, e4, e5, e6, e7]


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
Prefix `sr2lnkrtTuAsTL`. Generic glue only:
* `sr2lnkrtTuAsTLStmt PB fin L` / `sr2lnkrtTuAsTLT PB Tfin L` and **`sr2lnkrtTuAsTL_tail`**: like `sr2lnkrtTuAsN_tail` but the final part is ANY `Stmt` `fin`
  that is a `Sr2lnkrtTuChATail` from every memory with `Ext` and all tables (`L.reverse.map ChACTab ++ done`) (so the sort / scatter / back end can follow).
* `Sr2lnkrtTuTLG` : the global numeric bundle (Zb style): `1 ≤ Zb`, `lim.space + 4000 * Zb ≤ lim.word`, `PB + D ≤ lim.space`, `d + 3 < lim.depth`, `B0 + LayK ≤ E ≤ PB`.
* `sr2lnkrtTuAsTL_hdone`: the `hdone` obligation of a stage from the tables before it.
* `sr2lnkrtTuAsTL_sort`: the sort stage with the new sorted table in `Holds` (`ER` = sorted edge list, `TLRow ER q c` = word `c` of sorted row `q`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The calls of the stages, then `fin`. -/
def sr2lnkrtTuAsTLStmt (PB : ℕ) (fin : Stmt) : List Sr2lnkrtTuChAStg → Stmt
  | [] => fin
  | s :: L => sr2lnkrtTuChASeqCall s.p (sr2lake3sStArgs s.A s.n s.H PB s.hv) ;; sr2lnkrtTuAsTLStmt PB fin L

/-- Total time, `Tfin` the time of `fin`. -/
def sr2lnkrtTuAsTLT (PB : ℕ) (Tfin : ℕ) : List Sr2lnkrtTuChAStg → ℕ
  | [] => Tfin
  | s :: L => (sr2lake3sStArgs s.A s.n s.H PB s.hv).length + 2 + s.T + sr2lnkrtTuAsTLT PB Tfin L


/-- **Global numeric bundle** (Zb style; `lim.space` is the restricted space `S'`). `Mb := lim.space + 4000 * Zb`. -/
structure Sr2lnkrtTuTLG (lim : Limits) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (d PB D B0 E Zb : ℕ) : Prop where
  one : 1 ≤ Zb
  hW : ((lim.space + 4000 * Zb : ℕ) : ℤ) ≤ lim.word
  hsp : PB + D ≤ lim.space
  hd : d + 3 < lim.depth
  hKE : B0 + sr2lnkrtTuLayK ≤ E
  hEPB : E ≤ PB
  hnTz : h.nT = z.nT
  znT : h.nT ≤ Zb
  znI : h.nI ≤ Zb
  hHv : ∀ s, 3 ≤ s → s < sr2lnkrtTuLayK → sr2lnkrtTuHvf h 0 0 0 s ≤ lim.space + 4000 * Zb

section G
variable {lim : Limits} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}

theorem Sr2lnkrtTuTLG.sw (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) : (lim.space : ℤ) ≤ lim.word :=
  le_trans (by exact_mod_cast (by omega : lim.space ≤ lim.space + 4000 * Zb)) G.hW

/-- Any natural number `≤ lim.space + 4000 * Zb` is `≤ lim.word`. -/
theorem Sr2lnkrtTuTLG.le (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb)
    {x : ℕ} (hx : x ≤ lim.space + 4000 * Zb) : (x : ℤ) ≤ lim.word :=
  le_trans (by exact_mod_cast hx) G.hW

theorem Sr2lnkrtTuTLG.one_le (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) : (1 : ℤ) ≤ lim.word := by
  have := G.le (x := 1) (by have := G.one; omega)
  simpa using this

theorem Sr2lnkrtTuTLG.eight_le (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) : (8 : ℤ) ≤ lim.word := by
  have := G.le (x := 8) (by have := G.one; omega)
  simpa using this

/-- The header words are `≤ word` (the stage-specific first three words are `≤ Mb`). -/
theorem Sr2lnkrtTuTLG.hvW (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) {off m dv : ℕ}
    (h1 : off ≤ lim.space + 4000 * Zb) (h2 : m ≤ lim.space + 4000 * Zb)
    (h3 : dv ≤ lim.space + 4000 * Zb) :
    ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h off m dv s : ℕ) : ℤ) ≤ lim.word := by
  intro s hs
  refine G.le ?_
  by_cases h3' : s < 3
  · interval_cases s
    · exact h1
    · exact h2
    · exact h3
  · have := G.hHv s (by omega) hs
    have e : sr2lnkrtTuHvf h off m dv s = sr2lnkrtTuHvf h 0 0 0 s := by
      rcases Nat.lt_or_ge s 35 with h35 | h35
      · interval_cases s <;> rfl
      · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 35 := ⟨s - 35, by omega⟩
        rfl
    rw [e]; exact this

theorem Sr2lnkrtTuTLG.hvL (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) {off m dv : ℕ}
    (h1 : off ≤ lim.space + 4000 * Zb) (h2 : m ≤ lim.space + 4000 * Zb)
    (h3 : dv ≤ lim.space + 4000 * Zb) :
    ∀ s < (sr2lnkrtTuHvL h off m dv).length, (((sr2lnkrtTuHvL h off m dv).getD s 0 : ℕ) : ℤ) ≤ lim.word := by
  intro s hs
  rw [sr2lnkrtTuHvL_len] at hs
  rw [sr2lnkrtTuHvL_getD h _ _ _ s hs]
  exact G.hvW h1 h2 h3 s hs

end G



/-- Word `c` of the sorted row `q`. -/
def sr2lnkrtTuAsTLRow {α : Type*} (rowN : α → List ℕ) (ER : List α) (q c : ℕ) : ℕ :=
  match ER[q]? with
  | some e => (rowN e).getD c 0
  | none => 0

/-- The sorted table (`8 m` cells). -/
def sr2lnkrtTuAsTLTab {α : Type*} (rowN : α → List ℕ) (ER : List α) (a m : ℕ) : Sr2lnkrtTuChATab :=
  (a, 8 * m, fun i => sr2lnkrtTuAsTLRow rowN ER (i / 8) (i % 8))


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
Prefix `sr2lnkrtTuAsTL`. Per stage a structure `Sr2lnkrtTuTL<X>` (the NON-derivable hypotheses of the `AsG*` lemma, numerics in Zb style) and a lemma
`sr2lnkrtTuAsTL_<x>` giving `Sr2lnkrtTuChAStuff` from it plus the derived obligations (`hdone`, memberships). Here: PS, NL, pk (IB/SB), cp (EI/ED), cz, st (EOX/sT).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **PS store** `val i = i * c` (`n` cells). -/
structure Sr2lnkrtTuTLPs (lim : Limits) (P : Program) (D B0 E Zb : ℕ) (p A n c sc : ℕ) : Prop where
  Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK p (.mul (.v 2) (.v (3 + sc)))
  hc : c ≤ Zb
  hnc : n * c ≤ lim.space
  hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + n ≤ E

theorem sr2lnkrtTuAsTL_ps {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}
    {μ0 : ℕ → ℤ} {p A n c sc : ℕ} {done : List Sr2lnkrtTuChATab}
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) (N : Sr2lnkrtTuTLPs lim P D B0 E Zb p A n c sc)
    (hsc : sc < sr2lnkrtTuLayK) (hvc : sr2lnkrtTuHvf h 0 0 0 sc = c)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + n ≤ t.1)) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, n, B0, sr2lnkrtTuHvL h 0 0 0, fun i => i * c,
        sr2lnkrtTuKT (sr2lnkrtTuHvL h 0 0 0).length n (60 + 80 * (sr2lnkrtTuHvL h 0 0 0).length)⟩ done := by
  obtain ⟨fp, q, iDiv, iPow, iLog, hp, hfp, hq, hdiv, hpow, hlog, hD⟩ := N.Pr
  have hlen := sr2lnkrtTuHvL_len h 0 0 0
  have hM := G.hW
  refine sr2lnkrtTuAsG1_ps (fp := fp) (q := q) (iDiv := iDiv) (iPow := iPow) (iLog := iLog)
    (by rw [hlen]; exact hp) hfp (by rw [hlen]; exact hq) hdiv hpow hlog (by rw [hlen]; exact hD) G.hsp G.sw
    G.hd ?_ (G.le (by have := N.hc; omega)) N.hnc (by rw [hlen]; exact hsc)
    (by rw [sr2lnkrtTuHvL_getD h 0 0 0 sc hsc]; exact hvc) ⟨by have := N.hAr; omega, N.hAr.2⟩
    (by rw [hlen]; exact G.hKE) (by rw [hlen]; exact N.hAr.1) G.hEPB (by have := G.hsp; omega) (by rw [hlen]; exact hdone)
  exact G.hvL (off := 0) (m := 0) (dv := 0) (by omega) (by omega) (by omega)

/-- **NL column** (`off = id`, `m = nT`, `dv = 1`; `nT` cells). -/
structure Sr2lnkrtTuTLNl (lim : Limits) (P : Program) (h : Sr2lnkrtTuHv) (D B0 E Zb : ℕ)
    (p A nb nI Cb nCb sCb snI : ℕ) (cbf : ℕ → ℕ) : Prop where
  Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlNlE sr2lnkrtTuLayK sCb snI))
  hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + h.nT ≤ E
  hnb : h.nT ≤ nb
  hnb1 : 1 ≤ nb
  hnbZ : nb ≤ Zb
  hnI : nI ≤ Zb
  hnC : h.nT ≤ nCb
  hcb : ∀ τ, cbf τ ≤ Zb

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAsTL_nl {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}
    {μ0 : ℕ → ℤ} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ} {p A ID nb nI Cb nCb sCb snI : ℕ} {cbf : ℕ → ℕ}
    {done : List Sr2lnkrtTuChATab}
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    (N : Sr2lnkrtTuTLNl lim P h D B0 E Zb p A nb nI Cb nCb sCb snI cbf)
    (hsCb : sCb < sr2lnkrtTuLayK) (hvCb : sr2lnkrtTuHvf h ID h.nT 1 sCb = Cb)
    (hsI : snI < sr2lnkrtTuLayK) (hvI : sr2lnkrtTuHvf h ID h.nT 1 snI = nI)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + h.nT ≤ t.1))
    (hmemO : (ID, h.nT + 1, fun i => i) ∈ done) (hmemC : (Cb, nCb, cbf) ∈ done) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, h.nT, B0, sr2lnkrtTuHvL h ID h.nT 1,
        sr2lnkrtTuBqSVal (fun c => c) h.nT 1 (fun τ _ _ => sr2lnkrtTuTlNlV nI cbf τ),
        sr2lnkrtTuKT sr2lnkrtTuLayK h.nT (sr2lnkrtTuBqT sr2lnkrtTuLayK nb h.nT 200)⟩ done := by
  obtain ⟨fp, q, iDiv, iPow, iLog, hp, hfp, hq, hdiv, hpow, hlog, hD⟩ := N.Pr
  obtain ⟨c1, c2, c3⟩ := hdone _ hmemC
  simp only at c1 c2 c3
  have hE := G.hEPB
  have hsp := G.hsp
  have hnT := G.znT
  have hnI := N.hnI
  have hID := hdone _ hmemO
  simp only at hID
  refine sr2lnkrtTuAsG1_nl (fp := fp) (q := q) (iDiv := iDiv) (iPow := iPow) (iLog := iLog) (dg := dg) (ks := ks)
    (Dm := Dm) (M := lim.space + 4000 * Zb) (no := h.nT + 1) (ov := fun i => i) (off := fun c => c)
    C (by have := G.hKE; omega) ⟨N.hAr.1, N.hAr.2⟩ hp hfp hq hdiv hpow hlog (fun a b hab => hab) rfl
    (by simp) N.hnb le_rfl N.hnb1 N.hnb hD G.hsp G.sw G.hd (G.hvW (by omega) (by omega) (by omega))
    hmemO (by omega) (fun c _ => rfl) ?_ (by omega) hmemC N.hnC (fun τ => G.le (by have := N.hcb τ; omega)) ?_
    G.hW (by omega) (by omega) hsCb hvCb hsI hvI hdone
  · have := N.hnbZ; have := G.one
    refine G.le ?_
    omega
  · omega

/-- **Prefix stage IB / SB** (`A`, `X`, `Y` tables, `nT + 1` cells). -/
structure Sr2lnkrtTuTLPk (lim : Limits) (P : Program) (z : Sr2lnkrtTuSz) (D B0 E Zb : ℕ)
    (p A X Y nX nY : ℕ) (xs ys : ℕ → ℕ) : Prop where
  Pr : sr2lnkrtTuAsG2Pr P D 3 p sr2lnkrtTuXpE
  hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + (z.nT + 1) ≤ E
  hXr : X + (z.nT + 1) ≤ E ∧ (X + (z.nT + 1) ≤ A ∨ A + (z.nT + 1) ≤ X)
  hYr : Y + (z.nT + 1) ≤ E ∧ (Y + (z.nT + 1) ≤ A ∨ A + (z.nT + 1) ≤ Y)
  hnX : z.nT ≤ nX
  hnY : z.nT ≤ nY
  hxW : ∀ j, xs j ≤ Zb
  hyW : ∀ j, ys j ≤ Zb
  hb : sr2lnkrtTuXpV xs ys (z.nT + 1) ≤ Zb

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAsTL_pk {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}
    {μ0 : ℕ → ℤ} {p A X Y nX nY : ℕ} {xs ys : ℕ → ℕ} {done : List Sr2lnkrtTuChATab}
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) (N : Sr2lnkrtTuTLPk lim P z D B0 E Zb p A X Y nX nY xs ys)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + (z.nT + 1) ≤ t.1))
    (hmx : (X, nX, xs) ∈ done) (hmy : (Y, nY, ys) ∈ done) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, z.nT + 1, B0, [A, X, Y], sr2lnkrtTuXpV xs ys,
        sr2lnkrtTuXfT (z.nT + 1) 500 + 10 * 3 + 20⟩ done := by
  obtain ⟨fp, q, iDiv, iPow, iLog, hp, hfp, hq, hdiv, hpow, hlog, hD⟩ := N.Pr
  have hE := G.hEPB
  have hsp := G.hsp
  have hK := G.hKE
  have hA := N.hAr
  have hX := hdone _ hmx
  have hY := hdone _ hmy
  simp only at hX hY
  refine sr2lnkrtTuAsG1_pk (fp := fp) (q := q) (iDiv := iDiv) (iPow := iPow) (iLog := iLog) (z := z) G.hEPB
    (by simp [sr2lnkrtTuLayK] at hK ⊢; omega) hp hfp hq hdiv hpow hlog hD G.hsp G.sw G.hd
    ⟨by simp [sr2lnkrtTuLayK] at hA ⊢; omega, hA.2⟩ N.hXr N.hYr hmx hmy N.hnX N.hnY
    (fun j => G.le (by have := N.hxW j; omega)) (fun j => G.le (by have := N.hyW j; omega))
    (G.le (by have := N.hb; omega)) ?_
  intro t ht
  obtain ⟨h1, h2, h3⟩ := hdone t ht
  refine ⟨by simp [sr2lnkrtTuLayK] at h1 ⊢; omega, h2, h3⟩

/-- **Copy stage** (EI, ED: `nC = nI`; PH', LOFF, LVAL: zero padded after `nC`): one block `m = 1`, `dv = 1`, `off c = c * nI`,
`nI` table cells, `nC` source cells at `Src` (a region of the START memory outside `[B0, E)`). -/
structure Sr2lnkrtTuTLCp (lim : Limits) (PB D B0 E Zb : ℕ) (μ0 : ℕ → ℤ)
    (p A nb Src nI nC : ℕ) (y : ℕ → ℕ) : Prop where
  hA : B0 + sr2lnkrtTuLayK ≤ A ∧ A + nI ≤ E
  hnb : nI ≤ nb
  hnb1 : 1 ≤ nb
  hnbZ : nb ≤ Zb
  hnI : nI ≤ Zb
  hnCI : nC ≤ nI
  hSr : Src + nC ≤ lim.space ∧ (Src + nC ≤ B0 ∨ (E ≤ Src ∧ (Src + nC ≤ PB ∨ PB + D ≤ Src)))
  hμ0 : ∀ i < nC, μ0 (Src + i) = y i
  hyW : ∀ i, y i ≤ Zb

theorem sr2lnkrtTuAsTL_cpKeep {PB D B0 E K A n Src nC : ℕ} (hK : B0 + K ≤ E) (hA : A + n ≤ E) (hEPB : E ≤ PB)
    (hSr : Src + nC ≤ B0 ∨ (E ≤ Src ∧ (Src + nC ≤ PB ∨ PB + D ≤ Src))) (hAB : B0 + K ≤ A) :
    ∀ i < nC, Sr2lnkrtTuKeep PB D A n B0 K (Src + i) 1 ∧ (Src + i < B0 ∨ E ≤ Src + i) := by
  intro i hi
  unfold Sr2lnkrtTuKeep
  rcases hSr with h | ⟨h1, h2 | h2⟩ <;> refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> omega

set_option maxHeartbeats 8000000 in
theorem sr2lnkrtTuAsTL_cp {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}
    {μ0 : ℕ → ℤ} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ} {p A offA nb Src nI sSrc : ℕ} {y : ℕ → ℕ}
    {done : List Sr2lnkrtTuChATab}
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    (Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCpE sr2lnkrtTuLayK sSrc)))
    (N : Sr2lnkrtTuTLCp lim PB D B0 E Zb μ0 p A nb Src nI nI y)
    (hsS : sSrc < sr2lnkrtTuLayK) (hvS : sr2lnkrtTuHvf h offA 1 1 sSrc = Src)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + nI ≤ t.1))
    (hmem : (offA, 1 + 1, fun c => c * nI) ∈ done) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, nI, B0, sr2lnkrtTuHvL h offA 1 1,
        sr2lnkrtTuBqSVal (fun c => c * nI) 1 1 (fun _ ρ _ => y ρ),
        sr2lnkrtTuKT sr2lnkrtTuLayK nI (sr2lnkrtTuBqT sr2lnkrtTuLayK nb 1 100)⟩ done := by
  have hE := G.hEPB
  have hsp := G.hsp
  have hK := G.hKE
  have ho := hdone _ hmem
  simp only at ho
  have hk := sr2lnkrtTuAsTL_cpKeep (D := D) (Src := Src) (nC := nI) hK N.hA.2 hE N.hSr.2 N.hA.1
  refine sr2lnkrtTuAsG2_cp (dg := dg) (ks := ks) (Dm := Dm) (off := fun c => c * nI) (dv := 1) (m := 1)
    (offv := fun c => c * nI) (M := lim.space + 4000 * Zb) C Pr N.hA hdone hmem (fun c _ => rfl)
    (fun a b hab => Nat.mul_le_mul_right _ hab) (by simp) (by simp) N.hnb le_rfl N.hnb1 (by simpa using N.hnb)
    G.hsp G.sw G.hd (G.hvW (by omega) (by omega) (by omega)) ?_ ?_ (fun i hi => by have := N.hSr.1; omega)
    (fun i hi => (hk i hi).1) (fun i hi => (hk i hi).2) N.hμ0 (fun i => G.le (by have := N.hyW i; omega))
    G.hW (fun i hi => by have := N.hSr.1; omega) (by have := N.hnI; omega) hsS hvS
  · refine G.le ?_
    have := N.hnbZ; have := G.one
    omega
  · intro τ hτ ρ hρ
    have : τ = 0 := by omega
    subst this
    omega

set_option maxHeartbeats 8000000 in
theorem sr2lnkrtTuAsTL_cz {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}
    {μ0 : ℕ → ℤ} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ} {p A offA nb Src nI nC sSrc sNC : ℕ} {y : ℕ → ℕ}
    {done : List Sr2lnkrtTuChATab}
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    (Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCzE sr2lnkrtTuLayK sSrc sNC)))
    (N : Sr2lnkrtTuTLCp lim PB D B0 E Zb μ0 p A nb Src nI nC y)
    (hsS : sSrc < sr2lnkrtTuLayK) (hvS : sr2lnkrtTuHvf h offA 1 1 sSrc = Src)
    (hsN : sNC < sr2lnkrtTuLayK) (hvN : sr2lnkrtTuHvf h offA 1 1 sNC = nC)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + nI ≤ t.1))
    (hmem : (offA, 1 + 1, fun c => c * nI) ∈ done) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, nI, B0, sr2lnkrtTuHvL h offA 1 1,
        sr2lnkrtTuBqSVal (fun c => c * nI) 1 1 (fun _ ρ _ => if ρ < nC then y ρ else 0),
        sr2lnkrtTuKT sr2lnkrtTuLayK nI (sr2lnkrtTuBqT sr2lnkrtTuLayK nb 1 200)⟩ done := by
  have hE := G.hEPB
  have hsp := G.hsp
  have hK := G.hKE
  have ho := hdone _ hmem
  simp only at ho
  have hk := sr2lnkrtTuAsTL_cpKeep (D := D) (Src := Src) (nC := nC) hK N.hA.2 hE N.hSr.2 N.hA.1
  refine sr2lnkrtTuAsG2_cz (dg := dg) (ks := ks) (Dm := Dm) (off := fun c => c * nI) (dv := 1) (m := 1)
    (offv := fun c => c * nI) (M := lim.space + 4000 * Zb) C Pr N.hA hdone hmem (fun c _ => rfl)
    (fun a b hab => Nat.mul_le_mul_right _ hab) (by simp) (by simp) N.hnb le_rfl N.hnb1 (by simpa using N.hnb)
    G.hsp G.sw G.hd (G.hvW (by omega) (by omega) (by omega)) ?_ ?_ (fun i hi => by have := N.hSr.1; omega)
    (fun i hi => (hk i hi).1) (fun i hi => (hk i hi).2) N.hμ0 (fun i => G.le (by have := N.hyW i; omega))
    G.hW (fun i hi => by have := N.hSr.1; omega) (by have := N.hnI; show nI ≤ lim.space + 4000 * Zb; omega)
    (by have := N.hnCI; have := N.hnI; show nC ≤ lim.space + 4000 * Zb; omega) hsS hvS hsN hvN
  · refine G.le ?_
    have := N.hnbZ; have := G.one
    omega
  · intro τ hτ ρ hρ
    have : τ = 0 := by omega
    subst this
    omega

/-- **sT / EOX stage**: one block (`m = 1`, `dv = nJ + 1`, `off c = c * nI`), `n = (nJ + 1) * nI` cells,
source `y i j` at `Tt + (i * nJ + j)` in the START memory (EOX: `nI = 1`). -/
structure Sr2lnkrtTuTLSt (lim : Limits) (PB D B0 E Zb : ℕ) (μ0 : ℕ → ℤ)
    (p A nb Tt nJ nI : ℕ) (y : ℕ → ℕ → ℕ) : Prop where
  hA : B0 + sr2lnkrtTuLayK ≤ A ∧ A + (nJ + 1) * nI ≤ E
  hnb : (nJ + 1) * nI ≤ nb
  hnbd : nJ + 1 ≤ nb
  hnbZ : nb ≤ Zb
  hnI : nI ≤ Zb
  hnJ : nJ ≤ Zb
  hnIJ : nI * nJ ≤ Zb
  hSr : Tt + nI * nJ ≤ lim.space ∧ (Tt + nI * nJ ≤ B0 ∨ (E ≤ Tt ∧ (Tt + nI * nJ ≤ PB ∨ PB + D ≤ Tt)))
  hμ0 : ∀ i < nI, ∀ j < nJ, μ0 (Tt + (i * nJ + j)) = y i j
  hyW : ∀ i j, y i j ≤ Zb

set_option maxHeartbeats 8000000 in
theorem sr2lnkrtTuAsTL_st {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}
    {μ0 : ℕ → ℤ} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ} {p A offA nb Tt nJ nI sTt snJ : ℕ} {y : ℕ → ℕ → ℕ}
    {done : List Sr2lnkrtTuChATab}
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    (Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlSTE sr2lnkrtTuLayK sTt snJ)))
    (N : Sr2lnkrtTuTLSt lim PB D B0 E Zb μ0 p A nb Tt nJ nI y)
    (hsT : sTt < sr2lnkrtTuLayK) (hvT : sr2lnkrtTuHvf h offA 1 (nJ + 1) sTt = Tt)
    (hsJ : snJ < sr2lnkrtTuLayK) (hvJ : sr2lnkrtTuHvf h offA 1 (nJ + 1) snJ = nJ)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + (nJ + 1) * nI ≤ t.1))
    (hmem : (offA, 1 + 1, fun c => c * nI) ∈ done) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, (nJ + 1) * nI, B0, sr2lnkrtTuHvL h offA 1 (nJ + 1),
        sr2lnkrtTuBqSVal (fun c => c * nI) 1 (nJ + 1) (fun _ ρ f => if f = 0 then 0 else y ρ (f - 1)),
        sr2lnkrtTuKT sr2lnkrtTuLayK ((nJ + 1) * nI) (sr2lnkrtTuBqT sr2lnkrtTuLayK nb 1 300)⟩ done := by
  obtain ⟨fp, q, iDiv, iPow, iLog, hp, hfp, hq, hdiv, hpow, hlog, hD⟩ := Pr
  have hE := G.hEPB
  have hsp := G.hsp
  have hK := G.hKE
  have hlen := sr2lnkrtTuHvL_len h offA 1 (nJ + 1)
  have ho := hdone _ hmem
  simp only at ho
  have hA := N.hA
  have hSr := N.hSr
  have hnJ := N.hnJ
  have hnI := N.hnI
  have hnbZ := N.hnbZ
  have hnIb : 1 * nI ≤ nb := by
    have : nI ≤ (nJ + 1) * nI := Nat.le_mul_of_pos_left _ (by omega)
    simpa using le_trans this N.hnb
  have hKeep : ∀ i < nI * nJ, Sr2lnkrtTuKeep PB D A ((nJ + 1) * nI) B0 sr2lnkrtTuLayK (Tt + i) 1 ∧
      (Tt + i < B0 ∨ E ≤ Tt + i) := by
    intro i hi
    have hk := sr2lnkrtTuAsTL_cpKeep (D := D) (Src := Tt) (nC := nI * nJ) hK hA.2 hE hSr.2 hA.1
    exact hk i hi
  have hlt : ∀ i < nI, ∀ j < nJ, i * nJ + j < nI * nJ := by
    intro i hi j hj
    have : (i + 1) * nJ ≤ nI * nJ := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at this
    omega
  have hvW' := G.hvL (off := offA) (m := 1) (dv := nJ + 1) (by omega) (by omega) (by have := N.hnJ; omega)
  refine sr2lnkrtTuAsG1_stuff (fun μ hx hh => ?_) ⟨by omega, hA.2⟩ (by rw [hlen]; exact hK) hE
    (by omega) G.sw hvW' (by rw [hlen]; exact hdone)
  have hμ : ∀ i < nI, ∀ j < nJ, μ (Tt + (i * nJ + j)) = y i j := fun i hi j hj => by
    have hk := hKeep _ (hlt i hi j hj)
    rw [hx _ (by have := hk.1.1; unfold sr2lnkrtTuXzO; omega) (by have := hk.2; omega)]
    exact N.hμ0 i hi j hj
  have hOffμ : ∀ c ≤ 1, μ (offA + c) = ((c * nI : ℕ) : ℤ) := fun c hc => by
    exact hh _ hmem c (by show c < 1 + 1; omega)
  refine sr2lnkrtTuTlST_meets (lim := lim) (P := P) (p := p) (d := d + 1) (fp := fp) (q := q) (Dm := Dm) C
    (fun c => c * nI) (H := B0) (m := 1) (dv := nJ + 1) (nb := nb) (M := lim.space + 4000 * Zb)
    ⟨le_rfl, hK⟩ ⟨by omega, hA.2⟩ (Or.inl (by omega)) (by rw [hlen]; exact hp) hfp hq hdiv hpow hlog
    (fun a b hab => Nat.mul_le_mul_right _ hab) (by simp) (by simp) N.hnb (by omega) N.hnbd
    hnIb hD G.hsp G.sw (by have := G.hd; omega) (G.hvW (by omega) (by omega) (by omega)) hOffμ
    ⟨by omega, by omega⟩ (Or.inr (by omega)) (by omega) ?_ ?_ (fun i hi j hj => by have := hSr.1; have := hlt i hi j hj; omega)
    (fun i hi j hj => (hKeep _ (hlt i hi j hj)).1) hμ (fun i j => G.le (by have := N.hyW i j; omega)) G.hW
    (by have := N.hnJ; omega)
    (fun i hi j hj => by have := hSr.1; have := hlt i hi j hj; omega) (by have := N.hnI; have := N.hnIJ; omega)
    (by have := N.hnJ; omega) le_rfl (by have := N.hnI; omega) hsT hvT hsJ hvJ
  · refine G.le ?_
    have := N.hnbZ; have := G.one
    omega
  · intro τ hτ ρ hρ
    have : τ = 0 := by omega
    subst this
    omega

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
Prefix `sr2lnkrtTuAsTL`. SIG, TT, ITM (structures `Sr2lnkrtTuTLSig/TT/Itm` + lemmas `sr2lnkrtTuAsTL_sig/_tt/_itm`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **SIG stage** (`nG * nT` cells at `A`; ID table `(ID, nT + 1)`). -/
structure Sr2lnkrtTuTLSig (lim : Limits) (P : Program) (h : Sr2lnkrtTuHv) (PB D B0 E Zb : ℕ) (μ0 : ℕ → ℤ)
    (p A ID nG N DD Q tT tE tP sN sDD : ℕ) (eT eE eP : ℕ → ℕ → Sr2lnkrexE) (xv κv lv dw k1 : ℕ → ℕ)
    (bb : ℕ → Bool) (T E' Pm : ℕ → ℕ → Bool) (vT vE vP : ℕ → ℕ → ℕ) (done : List Sr2lnkrtTuChATab) : Prop where
  Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK p (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1) (sr2lnkrtTuTlSgB sr2lnkrtTuLayK sN sDD eT eE eP nG)))
  hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + nG * h.nT ≤ E
  hnT : 1 ≤ h.nT
  hnG : 1 ≤ nG
  znG : nG ≤ Zb
  znGT : nG * h.nT ≤ Zb
  zN : N ≤ Zb
  zDD : DD ≤ Zb
  hDD : 1 ≤ DD
  hQ : N / DD ≤ Q
  hxW : ∀ τ, xv τ ≤ Zb
  hκW : ∀ τ, κv τ ≤ Zb
  hbW : ∀ τ, (if bb τ then 1 else 0 : ℕ) ≤ Zb
  hlW : ∀ τ, lv τ ≤ Zb
  hdW : ∀ τ, dw τ ≤ lim.space
  h1W : ∀ τ, k1 τ ≤ Zb
  hT0 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D A (nG * h.nT) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h ID h.nT nG) μ h.nT nG (fun c => c)
        (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
        fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eT env N (vT τ) tT
  hE0 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D A (nG * h.nT) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h ID h.nT nG) μ h.nT nG (fun c => c)
        (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
        fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eE env N (vE τ) tE
  hP6 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D A (nG * h.nT) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h ID h.nT nG) μ h.nT nG (fun c => c)
        (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ, dw τ, k1 τ])
        fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eP env N (vP τ) tP
  hTv : ∀ τ < h.nT, ∀ p < N, vT τ p = if T τ p then 1 else 0
  hEv : ∀ τ < h.nT, ∀ p < N, vE τ p = if E' τ p then 1 else 0
  hPv : ∀ τ < h.nT, ∀ p < N, vP τ p = if Pm τ p then 1 else 0

set_option maxHeartbeats 8000000 in
theorem sr2lnkrtTuAsTL_sig {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}
    {μ0 : ℕ → ℤ} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ} {p A ID nG N DD Q tT tE tP sN sDD : ℕ}
    {eT eE eP : ℕ → ℕ → Sr2lnkrexE} {xv κv lv dw k1 : ℕ → ℕ} {bb : ℕ → Bool} {T E' Pm : ℕ → ℕ → Bool}
    {vT vE vP : ℕ → ℕ → ℕ} {done : List Sr2lnkrtTuChATab}
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    (N' : Sr2lnkrtTuTLSig lim P h PB D B0 E Zb μ0 p A ID nG N DD Q tT tE tP sN sDD eT eE eP xv κv lv dw k1 bb T E' Pm vT vE vP done)
    (hsN : sN < sr2lnkrtTuLayK) (hvN : sr2lnkrtTuHvf h ID h.nT nG sN = N)
    (hsD : sDD < sr2lnkrtTuLayK) (hvD : sr2lnkrtTuHvf h ID h.nT nG sDD = DD)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + nG * h.nT ≤ t.1))
    (hmID : (ID, h.nT + 1, fun i => i) ∈ done)
    (hmx : (h.Cx, h.nT, xv) ∈ done) (hmk : (h.Ck, h.nT, κv) ∈ done)
    (hmb : (h.Cb, h.nT, fun τ => if bb τ then 1 else 0) ∈ done)
    (hml : (h.Cl, h.nT, lv) ∈ done) (hmd : (h.Cd, h.nT, dw) ∈ done) (hm1 : (h.Ck1, h.nT, k1) ∈ done) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, nG * h.nT, B0, sr2lnkrtTuHvL h ID h.nT nG,
        sr2lnkrtTuBqSVal (fun c => c) h.nT nG (fun τ _ f =>
          ((Finset.range N).filter fun p => (Pm τ p && !(if bb τ then E' τ p else T τ p)) &&
            decide ((p / DD) % nG = f)).card),
        sr2lnkrtTuKT sr2lnkrtTuLayK (nG * h.nT) (sr2lnkrtTuBqT sr2lnkrtTuLayK (nG * h.nT) h.nT
          (130 + (130 + (130 + (130 + (130 + (130 + (15 + sr2lnkrtTuNxCtT N (sr2lnkrtTuTlSgMT2 Q tT tE tP) + 15)
            + 15) + 15) + 15) + 15) + 15) + 15))⟩ done := by
  obtain ⟨fp, q, iDiv, iPow, iLog, hp, hfp, hq, hdiv, hpow, hlog, hD⟩ := N'.Pr
  have hE := G.hEPB
  have hsp := G.hsp
  have hnT := N'.hnT
  have hznT := G.znT
  have zG := N'.znG
  have zGT := N'.znGT
  have zN := N'.zN
  have zDD := N'.zDD
  have hone := G.one
  have hID := hdone _ hmID
  simp only at hID
  refine sr2lnkrtTuAsG3_sig (lim := lim) (P := P) (p := p) (d := d) (fp := fp) (q := q) (iDiv := iDiv)
    (iPow := iPow) (iLog := iLog) C (M := lim.space + 4000 * Zb) N'.hAr (by rw [sr2lnkrtTuHvL_len]; exact hp) hfp hq hdiv hpow hlog hD G.hsp G.sw G.hd
    (G.hvW (by omega) (by omega) (by omega)) ?_ N'.hnT N'.hnG N'.hQ G.hW (by omega)
    (fun τ => G.le (by have := N'.hxW τ; omega)) (fun τ => G.le (by have := N'.hκW τ; omega))
    (fun τ => G.le (by have := N'.hbW τ; omega)) (fun τ => G.le (by have := N'.hlW τ; omega))
    (fun τ => by have := N'.hdW τ; have := G.sw; omega) (fun τ => G.le (by have := N'.h1W τ; omega))
    hmID hmx hmk hmb hml hmd hm1 hdone N'.hT0 N'.hE0 N'.hP6 N'.hTv N'.hEv N'.hPv ?_ N'.hDD ?_ ?_ ?_ hsN hvN hsD hvD
  · refine G.le ?_
    omega
  · exact G.one_le
  · refine G.le ?_
    push_cast; omega
  · refine G.le ?_
    push_cast; omega
  · refine G.le ?_
    omega

/-- **TT stage** (`8 nT` cells). -/
structure Sr2lnkrtTuTLTT (lim : Limits) (P : Program) (h : Sr2lnkrtTuHv) (D B0 E Zb : ℕ)
    (p A nb pIn pOut JB SG nG Cb Cr Cj Oj Ow Sb nCb nCr nCj nOj nOw nSb sCb sCr sCj sJB sOj sSG sOw sSb : ℕ)
    (cb cr cj oj ow sb : ℕ → ℕ) : Prop where
  Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK p (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlTTE sr2lnkrtTuLayK pIn pOut nG sCb sCr sCj sJB sOj sSG sOw sSb))
  hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + 8 * h.nT ≤ E
  hnb : 8 * h.nT ≤ nb
  hnbd : 8 ≤ nb
  hnbm : h.nT ≤ nb
  hnbZ : nb ≤ Zb
  hnCb : h.nT ≤ nCb
  hnCr : h.nT ≤ nCr
  hnCj : h.nT ≤ nCj
  hnOj : h.nT ≤ nOj
  hnOw : h.nT ≤ nOw
  hnSb : h.nT ≤ nSb
  hcbW : ∀ τ, cb τ ≤ Zb
  hcrW : ∀ τ, cr τ ≤ Zb
  hcjW : ∀ τ, cj τ ≤ Zb
  hojW : ∀ τ, oj τ ≤ Zb
  howW : ∀ τ, ow τ ≤ Zb
  hsbW : ∀ τ, sb τ ≤ Zb
  hpIn : pIn ≤ Zb
  hpOut : pOut ≤ Zb
  hJB : JB ≤ lim.space
  hSG : SG ≤ lim.space
  hnG : nG ≤ Zb
  hJ : ∀ τ < h.nT, JB + oj τ ≤ lim.space + Zb
  hSg : ∀ τ < h.nT, SG + τ * nG ≤ lim.space + Zb
  hτn : ∀ τ < h.nT, τ * nG ≤ Zb

set_option maxHeartbeats 8000000 in
theorem sr2lnkrtTuAsTL_tt {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}
    {μ0 : ℕ → ℤ} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}
    {p A ID nb pIn pOut JB SG nG Cb Cr Cj Oj Ow Sb nCb nCr nCj nOj nOw nSb sCb sCr sCj sJB sOj sSG sOw sSb : ℕ}
    {cb cr cj oj ow sb : ℕ → ℕ}
    {done : List Sr2lnkrtTuChATab}
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    (N : Sr2lnkrtTuTLTT lim P h D B0 E Zb p A nb pIn pOut JB SG nG Cb Cr Cj Oj Ow Sb nCb nCr nCj nOj nOw nSb
      sCb sCr sCj sJB sOj sSG sOw sSb cb cr cj oj ow sb)
    (hsCb : sCb < sr2lnkrtTuLayK) (hvCb : sr2lnkrtTuHvf h ID h.nT 8 sCb = Cb)
    (hsCr : sCr < sr2lnkrtTuLayK) (hvCr : sr2lnkrtTuHvf h ID h.nT 8 sCr = Cr)
    (hsCj : sCj < sr2lnkrtTuLayK) (hvCj : sr2lnkrtTuHvf h ID h.nT 8 sCj = Cj)
    (hsJB : sJB < sr2lnkrtTuLayK) (hvJB : sr2lnkrtTuHvf h ID h.nT 8 sJB = JB)
    (hsOj : sOj < sr2lnkrtTuLayK) (hvOj : sr2lnkrtTuHvf h ID h.nT 8 sOj = Oj)
    (hsSG : sSG < sr2lnkrtTuLayK) (hvSG : sr2lnkrtTuHvf h ID h.nT 8 sSG = SG)
    (hsOw : sOw < sr2lnkrtTuLayK) (hvOw : sr2lnkrtTuHvf h ID h.nT 8 sOw = Ow)
    (hsSb : sSb < sr2lnkrtTuLayK) (hvSb : sr2lnkrtTuHvf h ID h.nT 8 sSb = Sb)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + 8 * h.nT ≤ t.1))
    (hmID : (ID, h.nT + 1, fun i => i) ∈ done)
    (hmCb : (Cb, nCb, cb) ∈ done) (hmCr : (Cr, nCr, cr) ∈ done) (hmCj : (Cj, nCj, cj) ∈ done)
    (hmOj : (Oj, nOj, oj) ∈ done) (hmOw : (Ow, nOw, ow) ∈ done) (hmSb : (Sb, nSb, sb) ∈ done) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, 8 * h.nT, B0, sr2lnkrtTuHvL h ID h.nT 8,
        sr2lnkrtTuBqSVal (fun c => c) h.nT 8
          (fun τ _ f => sr2lnkrtTuTlTTV pIn pOut JB SG nG cb cr cj oj ow sb τ f),
        sr2lnkrtTuKT sr2lnkrtTuLayK (8 * h.nT) (sr2lnkrtTuBqT sr2lnkrtTuLayK nb h.nT 600)⟩ done := by
  obtain ⟨fp, q, iDiv, iPow, iLog, hp, hfp, hq, hdiv, hpow, hlog, hD⟩ := N.Pr
  have hE := G.hEPB
  have hsp := G.hsp
  have hnT := G.znT
  have hnbZ := N.hnbZ
  have hone := G.one
  have hID := hdone _ hmID
  simp only at hID
  have hnG := N.hnG
  have hJB := N.hJB
  have hSG := N.hSG
  have hpI := N.hpIn
  have hpO := N.hpOut
  refine sr2lnkrtTuAsG3_tt (lim := lim) (P := P) (p := p) (d := d) (fp := fp) (q := q) (iDiv := iDiv)
    (iPow := iPow) (iLog := iLog) C (M := lim.space + 4000 * Zb) N.hAr (by rw [sr2lnkrtTuHvL_len]; exact hp) hfp hq hdiv
    hpow hlog N.hnb N.hnbd N.hnbm hD G.hsp G.sw G.hd (G.hvW (by omega) (by omega) (by omega)) ?_ hmID hmCb hmCr hmCj hmOj
    hmOw hmSb N.hnCb N.hnCr N.hnCj N.hnOj N.hnOw N.hnSb
    (fun τ => G.le (by have := N.hcbW τ; omega)) (fun τ => G.le (by have := N.hcrW τ; omega))
    (fun τ => G.le (by have := N.hcjW τ; omega)) (fun τ => G.le (by have := N.hojW τ; omega))
    (fun τ => G.le (by have := N.howW τ; omega)) (fun τ => G.le (by have := N.hsbW τ; omega))
    G.hW (by omega) (by omega) ⟨G.le (by omega), G.le (by omega), G.le (by omega), G.le (by omega), G.le (by omega)⟩
    (fun τ hτ => G.le (by have := N.hJ τ hτ; omega)) (fun τ hτ => G.le (by have := N.hSg τ hτ; omega))
    (fun τ hτ => G.le (by have := N.hτn τ hτ; omega)) hsCb hvCb hsCr hvCr hsCj hvCj hsJB hvJB hsOj hvOj hsSG hvSG
    hsOw hvOw hsSb hvSb hdone
  refine G.le ?_
  omega

/-- **ITM stage** (`4 nU` cells; header `hv` of length `≤ LayK` at `B0`, layout `[IB, nT, RB, NL, nI, VOF, RCL, PH, ..]`). -/
structure Sr2lnkrtTuTLItm (lim : Limits) (P : Program) {numR numJ nPv : ℕ} (lab : Sr2ltmLab numR numJ nPv)
    (sh : ℕ → ℕ → ℕ → ℕ) (D B0 E Zb : ℕ) (p A : ℕ) (hv : List ℕ) (nI VOF RCL PH nT nU IB RB NL : ℕ)
    (nIB nRB nNL nV nR nPh : ℕ) (ibv rbv nlv vofv rclv phv : ℕ → ℕ) : Prop where
  Pr : sr2lnkrtTuAsG2Pr P D hv.length p
    (sr2lnkrtTuIpE hv.length (sr2lnkrtTuTlItE2 hv.length 4 5) (sr2lnkrtTuTlItE3 hv.length 4 5 6 7))
  hnU : sr2lnkrtTuFiIB lab nT = nU
  hAr : B0 + hv.length ≤ A ∧ A + 4 * nU ≤ E
  hvl : hv.length ≤ sr2lnkrtTuLayK
  hK : 8 ≤ hv.length
  hv4 : hv.getD 4 0 = nI
  hv5 : hv.getD 5 0 = VOF
  hv6 : hv.getD 6 0 = RCL
  hv7 : hv.getD 7 0 = PH
  h1 : hv.getD 1 0 = nT
  hv0 : hv.getD 0 0 = IB
  hv2 : hv.getD 2 0 = RB
  hv3 : hv.getD 3 0 = NL
  hvW : ∀ s < hv.length, hv.getD s 0 ≤ lim.space + Zb
  znT : nT ≤ Zb
  znU : nU ≤ Zb
  zRB : sr2lnkrtTuFeRB lab nT ≤ Zb
  hRBS : ∀ τ < nT, sr2lnkrtTuFeRB lab τ ≤ Zb
  hnIB : nT + 1 ≤ nIB
  hnRB : nT ≤ nRB
  hnNL : nT ≤ nNL
  hibv : ∀ c ≤ nT, ibv c = sr2lnkrtTuFiIB lab c
  hrbv : ∀ τ < nT, rbv τ = sr2lnkrtTuFeRB lab τ
  hnlv : ∀ τ < nT, nlv τ = lab.nLab τ
  hibW : ∀ c ≤ nT, ibv c ≤ Zb
  hnlW : ∀ τ < nT, nlv τ ≤ Zb
  hvofW : ∀ i, vofv i ≤ Zb
  hrclW : ∀ i, rclv i ≤ Zb
  hphW : ∀ i, phv i ≤ Zb
  hvof : ∀ τ < nT, ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ,
      (sr2lnkrtTuFeRB lab τ + ρ) * nI + g < nV ∧
      vofv ((sr2lnkrtTuFeRB lab τ + ρ) * nI + g) = (lab.vOf τ ρ g).elim 0 (fun v => v.val + 1) ∧
      (sr2lnkrtTuFeRB lab τ + ρ) * nI + g + nI + ρ + sr2lnkrtTuFeRB lab τ + τ + 1 ≤ lim.space + 4000 * Zb
  hrcl : ∀ τ < nT, ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ, (lab.vOf τ ρ g).elim 0 (fun v => v.val + 1) ≠ 0 →
      ∃ r, (sr2lnkrtTuFeRB lab τ + ρ) * nI + g < nR ∧ rclv ((sr2lnkrtTuFeRB lab τ + ρ) * nI + g) = r ∧
        r < nPh ∧ phv r = sh τ ρ g
  hsh0 : ∀ τ < nT, ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ, (lab.vOf τ ρ g).elim 0 (fun v => v.val + 1) = 0 →
      sh τ ρ g = 0

set_option maxHeartbeats 8000000 in
theorem sr2lnkrtTuAsTL_itm {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}
    {μ0 : ℕ → ℤ} {numR numJ nPv : ℕ} {lab : Sr2ltmLab numR numJ nPv} {sh : ℕ → ℕ → ℕ → ℕ}
    {p A : ℕ} {hv : List ℕ} {nI VOF RCL PH nT nU IB RB NL nIB nRB nNL nV nR nPh : ℕ}
    {ibv rbv nlv vofv rclv phv : ℕ → ℕ} {done : List Sr2lnkrtTuChATab}
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb)
    (N : Sr2lnkrtTuTLItm lim P lab sh D B0 E Zb p A hv nI VOF RCL PH nT nU IB RB NL nIB nRB nNL nV nR nPh
      ibv rbv nlv vofv rclv phv)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + 4 * nU ≤ t.1))
    (hmIB : (IB, nIB, ibv) ∈ done) (hmRB : (RB, nRB, rbv) ∈ done) (hmNL : (NL, nNL, nlv) ∈ done)
    (hmV : (VOF, nV, vofv) ∈ done) (hmR : (RCL, nR, rclv) ∈ done) (hmP : (PH, nPh, phv) ∈ done) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, 4 * nU, B0, hv, fun i => sr2lnkrtTuFiIt lab sh nT (i / 4) (i % 4),
        sr2lnkrtTuKT hv.length (4 * nU) (sr2lnkrtTuIpT hv.length nU nT 500 1500)⟩ done := by
  obtain ⟨fp, q, iDiv, iPow, iLog, hp, hfp, hq, hdiv, hpow, hlog, hD⟩ := N.Pr
  have hE := G.hEPB
  have hsp := G.hsp
  have hnT := N.znT
  have hnU := N.znU
  have hzr := N.zRB
  have hone := G.one
  have hvl := N.hvl
  have hlt := G.hKE
  refine sr2lnkrtTuAsG3_itm (lim := lim) (P := P) (p := p) (d := d) (fp := fp) (q := q) (iDiv := iDiv)
    (iPow := iPow) (iLog := iLog) lab sh (by have := N.hK; omega) N.hv4 (by have := N.hK; omega) N.hv5
    (by have := N.hK; omega) N.hv6 (by have := N.hK; omega) N.hv7 (M := lim.space + 4000 * Zb) hp hfp hq hdiv hpow hlog N.hnU G.hEPB N.hAr hD
    G.hsp G.sw G.hd (by have := N.hK; omega) N.h1 (fun s hs => G.le (by have := N.hvW s hs; omega)) (G.le (by omega))
    (fun τ hτ => G.le (by have := N.hRBS τ hτ; omega)) G.hW N.hv0 N.hv2 N.hv3 hmIB hmRB hmNL hmV hmR hmP
    N.hnIB N.hnRB N.hnNL N.hibv N.hrbv N.hnlv (fun c hc => G.le (by have := N.hibW c hc; omega))
    (fun τ hτ => G.le (by have := N.hnlW τ hτ; omega)) (fun i => G.le (by have := N.hvofW i; omega))
    (fun i => G.le (by have := N.hrclW i; omega)) (fun i => G.le (by have := N.hphW i; omega))
    N.hvof N.hrcl N.hsh0 (fun t ht => by
      obtain ⟨a1, a2, a3⟩ := hdone t ht
      exact ⟨by omega, a2, a3⟩)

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
# WP5e: the edge stage lemmas without `1 <= nE` (`ModSr2LayNestedKindRamTuAsWP5eb`)

Prefix `sr2lnkrtTuAsWP5e`. `sr2lnkrtTuTlEd_meets'` = `TlEd_meets` and `sr2lnkrtTuAsG4_ed'` = `AsG4_ed` with the premise `hnE : 1 <= nE` DELETED (proof otherwise identical;
uses `sr2lnkrtTuInBq_meets'` of WP5ea). See WP5ea for the finding.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 4000000 in
/-- **The generic edge stage**: one block per edge, table `A[q] = V q` (`q < nE`). `offA` holds the identity table `offA + c = c`
(`c ≤ nE`). -/
theorem sr2lnkrtTuTlEd_meets' {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {H A offA nE M Dw : ℕ} {μ : ℕ → ℤ} {body : Sr2lnkrexE} {V : ℕ → ℕ} {tb : ℕ}
    (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ A ∧ A + nE ≤ E) (hHA : H + sr2lnkrtTuLayK ≤ A ∨ A + nE ≤ H)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h offA nE 1).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb
        sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 body))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb
        sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 body)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h offA nE 1 s : ℕ) : ℤ) ≤ lim.word)
    (hID : ∀ c ≤ nE, μ (offA + c) = (c : ℤ))
    (hIDr : B0 ≤ offA ∧ offA + nE < E)
    (hIDH : offA + nE < H ∨ H + sr2lnkrtTuLayK ≤ offA) (hIDA : offA + nE < A ∨ A + nE ≤ offA)
    (hW : ((lim.space + 16 * (2 * nE + nE + 8) : ℕ) : ℤ) ≤ lim.word)
    (hMW : (M : ℤ) ≤ lim.word)
    (hvE : sr2lnkrtTuHvf h offA nE 1 sr2lnkrtTuSlEDGE = h.EDGE)
    (hvx : sr2lnkrtTuHvf h offA nE 1 sr2lnkrtTuSlCx = h.Cx)
    (hvk : sr2lnkrtTuHvf h offA nE 1 sr2lnkrtTuSlCk = h.Ck)
    (hvb : sr2lnkrtTuHvf h offA nE 1 sr2lnkrtTuSlCb = h.Cb)
    (hvl : sr2lnkrtTuHvf h offA nE 1 sr2lnkrtTuSlCl = h.Cl)
    (hvk1 : sr2lnkrtTuHvf h offA nE 1 sr2lnkrtTuSlCk1 = h.Ck1)
    (hvD : sr2lnkrtTuHvf h offA nE 1 sr2lnkrtTuSlDWE = h.DWE)
    (hvn : sr2lnkrtTuHvf h offA nE 1 sr2lnkrtTuSlnW = h.nW)
    {te xv κv bv lv k1 : ℕ → ℕ}
    (HE : Sr2lnkrtTuTlEdE lim.word lim.space PB D A nE H sr2lnkrtTuLayK nE μ h.EDGE M te)
    (c1 : Sr2lnkrtTuTlEdT lim.word lim.space PB D A nE H sr2lnkrtTuLayK nE μ h.Cx M te xv)
    (c2 : Sr2lnkrtTuTlEdT lim.word lim.space PB D A nE H sr2lnkrtTuLayK nE μ h.Ck M te κv)
    (c3 : Sr2lnkrtTuTlEdT lim.word lim.space PB D A nE H sr2lnkrtTuLayK nE μ h.Cb M te bv)
    (c4 : Sr2lnkrtTuTlEdT lim.word lim.space PB D A nE H sr2lnkrtTuLayK nE μ h.Cl M te lv)
    (c6 : Sr2lnkrtTuTlEdT lim.word lim.space PB D A nE H sr2lnkrtTuLayK nE μ h.Ck1 M te k1)
    (hM : ∀ q < nE, h.DWE + q * h.nW + h.nW + q + 1 ≤ M)
    (hb : Sr2lnkrtTuPfQ PB D A nE H sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA nE 1) μ nE 1 (fun c => c)
      (fun q => [xv q, κv q, bv q, lv q, h.DWE + q * h.nW, k1 q])
      fun ν q ρ f env => Sr2lnkrexG lim.word lim.space PB D ν body env (V q) tb) :
    Meets lim P p d (sr2lake3sStArgs A nE H PB (sr2lnkrtTuHvL h offA nE 1)) μ
      (sr2lnkrtTuKT sr2lnkrtTuLayK nE (sr2lnkrtTuBqT sr2lnkrtTuLayK nE nE
        (400 + (400 + (400 + (400 + (200 + (400 + tb + 15) + 15) + 15) + 15) + 15) + 15)))
      (sr2lnkrtTuKPost PB D A nE H (sr2lnkrtTuHvL h offA nE 1)
        (sr2lnkrtTuBqSVal (fun c => c) nE 1 (fun q _ _ => V q)) μ) := by
  refine sr2lnkrtTuInBq_meets' C (fun c => c) hH hAr hHA hp hfp hq hdiv hpow hlog (fun a b hab => hab) rfl
    (by simp) le_rfl le_rfl hD hsp hsw hd hvW hID ⟨hIDr.1, hIDr.2⟩ hIDH hIDA hW ?_
  refine sr2lnkrtTuTlEd_toBq (M := M) (Dw := h.DWE) (nW := h.nW) (E := h.EDGE) (sE := sr2lnkrtTuSlEDGE)
    (by decide) hvE (by decide) hvx (by decide) hvk (by decide) hvb (by decide) hvl (by decide) hvk1 (by decide)
    hvD (by decide) hvn hMW HE c1 c2 c3 c4 c6 hM hb

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAsG4_ed' {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {Λ : Sr2lnkrexrL} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {H A offA nE M : ℕ} {body : Sr2lnkrexE} {V : ℕ → ℕ} {tb : ℕ}
    {done : List Sr2lnkrtTuChATab} {qI : ℕ → ℕ}
    (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ A ∧ A + nE ≤ E) (hHA : H + sr2lnkrtTuLayK ≤ A ∨ A + nE ≤ H)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h offA nE 1).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb
        sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 body))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb
        sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 body)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h offA nE 1 s : ℕ) : ℤ) ≤ lim.word)
    (hmem : (offA, nE + 1, qI) ∈ done) (hqI : ∀ c, qI c = c)
    (hIDr : B0 ≤ offA ∧ offA + nE < E)
    (hIDH : offA + nE < H ∨ H + sr2lnkrtTuLayK ≤ offA) (hIDA : offA + nE < A ∨ A + nE ≤ offA)
    (hW : ((lim.space + 16 * (2 * nE + nE + 8) : ℕ) : ℤ) ≤ lim.word)
    (hMW : (M : ℤ) ≤ lim.word)
    (hvE : sr2lnkrtTuHvf h offA nE 1 sr2lnkrtTuSlEDGE = h.EDGE)
    (hvx : sr2lnkrtTuHvf h offA nE 1 sr2lnkrtTuSlCx = h.Cx)
    (hvk : sr2lnkrtTuHvf h offA nE 1 sr2lnkrtTuSlCk = h.Ck)
    (hvb : sr2lnkrtTuHvf h offA nE 1 sr2lnkrtTuSlCb = h.Cb)
    (hvl : sr2lnkrtTuHvf h offA nE 1 sr2lnkrtTuSlCl = h.Cl)
    (hvk1 : sr2lnkrtTuHvf h offA nE 1 sr2lnkrtTuSlCk1 = h.Ck1)
    (hvD : sr2lnkrtTuHvf h offA nE 1 sr2lnkrtTuSlDWE = h.DWE)
    (hvn : sr2lnkrtTuHvf h offA nE 1 sr2lnkrtTuSlnW = h.nW)
    {te xv κv bv lv k1 : ℕ → ℕ}
    (HE : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuTlEdE lim.word lim.space PB D A nE H sr2lnkrtTuLayK nE μ h.EDGE M te)
    (c1 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuTlEdT lim.word lim.space PB D A nE H sr2lnkrtTuLayK nE μ h.Cx M te xv)
    (c2 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuTlEdT lim.word lim.space PB D A nE H sr2lnkrtTuLayK nE μ h.Ck M te κv)
    (c3 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuTlEdT lim.word lim.space PB D A nE H sr2lnkrtTuLayK nE μ h.Cb M te bv)
    (c4 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuTlEdT lim.word lim.space PB D A nE H sr2lnkrtTuLayK nE μ h.Cl M te lv)
    (c6 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuTlEdT lim.word lim.space PB D A nE H sr2lnkrtTuLayK nE μ h.Ck1 M te k1)
    (hM : ∀ q < nE, h.DWE + q * h.nW + h.nW + q + 1 ≤ M)
    (hb : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D A nE H sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA nE 1) μ nE 1 (fun c => c)
        (fun q => [xv q, κv q, bv q, lv q, h.DWE + q * h.nW, k1 q])
        fun ν q ρ f env => Sr2lnkrexG lim.word lim.space PB D ν body env (V q) tb)
    (hdis : ∀ t ∈ done, Sr2lnkrtTuChACDisj PB D
      ⟨p, A, nE, H, sr2lnkrtTuHvL h offA nE 1, sr2lnkrtTuBqSVal (fun c => c) nE 1 (fun q _ _ => V q),
        sr2lnkrtTuKT sr2lnkrtTuLayK nE (sr2lnkrtTuBqT sr2lnkrtTuLayK nE nE
          (400 + (400 + (400 + (400 + (200 + (400 + tb + 15) + 15) + 15) + 15) + 15) + 15))⟩ t) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, nE, H, sr2lnkrtTuHvL h offA nE 1, sr2lnkrtTuBqSVal (fun c => c) nE 1 (fun q _ _ => V q),
        sr2lnkrtTuKT sr2lnkrtTuLayK nE (sr2lnkrtTuBqT sr2lnkrtTuLayK nE nE
          (400 + (400 + (400 + (400 + (200 + (400 + tb + 15) + 15) + 15) + 15) + 15) + 15))⟩ done := by
  have hlen := sr2lnkrtTuHvL_len h offA nE 1
  have hg := fun s (hs : s < sr2lnkrtTuLayK) => sr2lnkrtTuHvL_getD h offA nE 1 s hs
  have hvW' : ∀ s < (sr2lnkrtTuHvL h offA nE 1).length, (((sr2lnkrtTuHvL h offA nE 1).getD s 0 : ℕ) : ℤ) ≤ lim.word :=
    fun s hs => by rw [hlen] at hs; rw [hg s hs]; exact hvW s hs
  have hBE := C.BE
  have hEPB := C.EPB
  dsimp only [Sr2lnkrtTuChAStuff]
  refine ⟨fun μ hx hh => ?_, ?_, hAr, ?_, hdis⟩
  · refine sr2lnkrtTuTlEd_meets' (lim := lim) (P := P) (p := p) (d := d + 1) (fp := fp) (q := q) (D := D) (Dw := 0)
      C hH hAr hHA hp hfp hq hdiv hpow hlog hD hsp hsw (by omega) hvW
      (fun c hc => by rw [hh _ hmem c (by show c < nE + 1; omega)]; exact_mod_cast hqI c) hIDr hIDH hIDA hW hMW hvE hvx hvk hvb hvl hvk1
      hvD hvn (HE μ hx hh) (c1 μ hx hh) (c2 μ hx hh) (c3 μ hx hh) (c4 μ hx hh) (c6 μ hx hh) hM (hb μ hx hh)
  · exact sr2lnkrtTuChAS_seqOk (M := lim.space) hsw (by omega) (by omega) (by omega) (by omega) hvW'
  · exact ⟨hH.1, by rw [hlen]; exact hH.2⟩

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
Prefix `sr2lnkrtTuAsTL`. Edge-table stages EGL/ERW/ENM/ECL (`Sr2lnkrtTuTLEd`, `sr2lnkrtTuAsTL_ed`; the identity table is a PS stage `(offA, nE + 1, fun i => i * 1)`),
header store (`_hd`), RPB zero fill (`_rz`), Sr (`_sr`), Et (`_et`), GsSt (`_gsSt`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **Edge-level table stage** (EGL ERW ENM ECL). Header at `B0`. -/
structure Sr2lnkrtTuTLEd (lim : Limits) (P : Program) (h : Sr2lnkrtTuHv) (PB D B0 E Zb : ℕ) (μ0 : ℕ → ℤ)
    (p A offA nE : ℕ) (body : Sr2lnkrexE) (V : ℕ → ℕ) (tb : ℕ) (te : ℕ → ℕ) (xv κv bv lv k1 : ℕ → ℕ)
    (done : List Sr2lnkrtTuChATab) : Prop where
  Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK p (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb
        sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 body))
  hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + nE ≤ E
  znE : nE ≤ Zb
  HE : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuTlEdE lim.word lim.space PB D A nE B0 sr2lnkrtTuLayK nE μ h.EDGE (lim.space + 4000 * Zb) te
  c1 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuTlEdT lim.word lim.space PB D A nE B0 sr2lnkrtTuLayK nE μ h.Cx (lim.space + 4000 * Zb) te xv
  c2 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuTlEdT lim.word lim.space PB D A nE B0 sr2lnkrtTuLayK nE μ h.Ck (lim.space + 4000 * Zb) te κv
  c3 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuTlEdT lim.word lim.space PB D A nE B0 sr2lnkrtTuLayK nE μ h.Cb (lim.space + 4000 * Zb) te bv
  c4 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuTlEdT lim.word lim.space PB D A nE B0 sr2lnkrtTuLayK nE μ h.Cl (lim.space + 4000 * Zb) te lv
  c6 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuTlEdT lim.word lim.space PB D A nE B0 sr2lnkrtTuLayK nE μ h.Ck1 (lim.space + 4000 * Zb) te k1
  hM : ∀ q < nE, h.DWE + q * h.nW + h.nW + q + 1 ≤ lim.space + 4000 * Zb
  hb : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D A nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA nE 1) μ nE 1 (fun c => c)
        (fun q => [xv q, κv q, bv q, lv q, h.DWE + q * h.nW, k1 q])
        fun ν q ρ f env => Sr2lnkrexG lim.word lim.space PB D ν body env (V q) tb

set_option maxHeartbeats 8000000 in
theorem sr2lnkrtTuAsTL_ed {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}
    {μ0 : ℕ → ℤ} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ} {p A offA nE : ℕ} {body : Sr2lnkrexE}
    {V : ℕ → ℕ} {tb : ℕ} {te : ℕ → ℕ} {xv κv bv lv k1 : ℕ → ℕ} {done : List Sr2lnkrtTuChATab}
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    (N : Sr2lnkrtTuTLEd lim P h PB D B0 E Zb μ0 p A offA nE body V tb te xv κv bv lv k1 done)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + nE ≤ t.1))
    (hmem : (offA, nE + 1, fun i => i * 1) ∈ done) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, nE, B0, sr2lnkrtTuHvL h offA nE 1, sr2lnkrtTuBqSVal (fun c => c) nE 1 (fun q _ _ => V q),
        sr2lnkrtTuKT sr2lnkrtTuLayK nE (sr2lnkrtTuBqT sr2lnkrtTuLayK nE nE
          (400 + (400 + (400 + (400 + (200 + (400 + tb + 15) + 15) + 15) + 15) + 15) + 15))⟩ done := by
  obtain ⟨fp, q, iDiv, iPow, iLog, hp, hfp, hq, hdiv, hpow, hlog, hD⟩ := N.Pr
  have hE := G.hEPB
  have hsp := G.hsp
  have hnE := N.znE
  have hone := G.one
  have hID := hdone _ hmem
  simp only at hID
  have hlen := sr2lnkrtTuHvL_len h offA nE 1
  refine sr2lnkrtTuAsG4_ed' (lim := lim) (P := P) (p := p) (d := d) (fp := fp) (q := q) (iDiv := iDiv)
    (iPow := iPow) (iLog := iLog) (M := lim.space + 4000 * Zb) (qI := fun i => i * 1) C ⟨le_rfl, G.hKE⟩ ⟨by have := N.hAr; omega, N.hAr.2⟩
    (Or.inl N.hAr.1) (by rw [hlen]; exact hp) hfp hq hdiv hpow hlog hD G.hsp G.sw G.hd
    (G.hvW (by omega) (by omega) (by omega)) hmem (fun c => by simp) ⟨by omega, by omega⟩ (Or.inr (by omega))
    (by omega) ?_ G.hW rfl rfl rfl rfl rfl rfl rfl rfl N.HE N.c1 N.c2 N.c3 N.c4 N.c6 N.hM N.hb ?_
  · exact G.le (by omega)
  · intro t ht
    obtain ⟨a1, a2, a3⟩ := hdone t ht
    simp only [Sr2lnkrtTuChACDisj, hlen]
    exact ⟨Or.inr (by omega), a3, Or.inl (by omega)⟩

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
Prefix `sr2lnkrtTuAsTL`. `Sr2lnkrtTuTLPrF` (program record of a `FillBody` stage), `_hdis` (the disjointness of a header-less stage from the
tables before it), `_recCell` (cells of the sorted table), and the stages hd, rz, sr, et, gsSt (`sr2lnkrtTuAsTL_hd/_rz/_sr/_et/_gsSt`) and the
out-of-chain RPB scatter (`_gsSc`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Program record of a header-less fill stage `p = FillBody q`, `q = Body 3 1 .. e`. -/
def Sr2lnkrtTuTLPrF (P : Program) (D p : ℕ) (e : Sr2lnkrexE) : Prop :=
  ∃ q iDiv iPow iLog, P[p]? = some (sr2lake3FillBody q) ∧ P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog e) ∧
    P[iDiv]? = some srDivNatBody ∧ P[iPow]? = some paPow2Body ∧ P[iLog]? = some srLog2Body ∧
    3 + sr2lnkrexDep e ≤ D

/-- Disjointness of a header-less stage `⟨p, A, n, H, [], val, T⟩` from the tables before it. -/
theorem sr2lnkrtTuAsTL_hdis {PB D E A n H p T : ℕ} {val : ℕ → ℕ} {done : List Sr2lnkrtTuChATab} (hE : E ≤ PB)
    (hdone : ∀ t ∈ done, t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + n ≤ t.1))
    (hH : ∀ t ∈ done, t.1 + t.2.1 ≤ H ∨ H ≤ t.1) :
    ∀ t ∈ done, Sr2lnkrtTuChACDisj PB D ⟨p, A, n, H, [], val, T⟩ t := by
  intro t ht
  obtain ⟨a1, a2⟩ := hdone t ht
  refine ⟨?_, a2, Or.inl (by omega)⟩
  rcases hH t ht with h | h
  · exact Or.inl h
  · exact Or.inr (by simpa using h)

/-- Cells of the sorted table (`nE` rows of 8 words). -/
theorem sr2lnkrtTuAsTL_recCell {α : Type*} {rowN : α → List ℕ} {ER : List α} {REC nE : ℕ} {μ : ℕ → ℤ}
    {done : List Sr2lnkrtTuChATab} (hh : Sr2lnkrtTuChACHolds μ done)
    (hm : sr2lnkrtTuAsTLTab rowN ER REC nE ∈ done) :
    ∀ q < nE, ∀ c < 8, μ (REC + 8 * q + c) = (sr2lnkrtTuAsTLRow rowN ER q c : ℤ) := by
  intro q hq c hc
  have := hh _ hm (8 * q + c) (by simp only [sr2lnkrtTuAsTLTab]; omega)
  simp only [sr2lnkrtTuAsTLTab] at this
  rw [show REC + 8 * q + c = REC + (8 * q + c) by omega, this]
  have e1 : (8 * q + c) / 8 = q := by omega
  have e2 : (8 * q + c) % 8 = c := by omega
  rw [e1, e2]

/-- **Header store** `hd` (`hd.length` cells) at `A`. -/
structure Sr2lnkrtTuTLHd (lim : Limits) (P : Program) (D B0 E Zb : ℕ) (p A : ℕ) (hd : List ℕ) : Prop where
  Pr : Sr2lnkrtTuTLPrF P D p (sr2lnkrtTuTlHdE 0 hd)
  hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + hd.length ≤ E
  hW : ∀ a ∈ hd, a ≤ lim.space + Zb


/-- **RPB zero fill** `n` cells at `A`. -/
structure Sr2lnkrtTuTLRz (P : Program) (D B0 E : ℕ) (p A n : ℕ) : Prop where
  Pr : Sr2lnkrtTuTLPrF P D p (.c 0)
  hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + n ≤ E

theorem sr2lnkrtTuAsTL_rz {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}
    {μ0 : ℕ → ℤ} {p A n : ℕ} {done : List Sr2lnkrtTuChATab}
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) (N : Sr2lnkrtTuTLRz P D B0 E p A n)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + n ≤ t.1)) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 ⟨p, A, n, B0, [], fun _ => 0, sr2lnkrtTuXfT n 10⟩ done := by
  obtain ⟨q, iDiv, iPow, iLog, hp, hq, hdiv, hpow, hlog, hD⟩ := N.Pr
  have hE := G.hEPB
  have hsp := G.hsp
  have hA := N.hAr
  exact sr2lnkrtTuAsG2_rz (lim := lim) (P := P) (p := p) (d := d) (q := q) (iDiv := iDiv) (iPow := iPow)
    (iLog := iLog) hp hq hdiv hpow hlog hD G.hEPB ⟨by omega, hA.2⟩ hdone G.hsp G.sw (by have := G.hd; omega)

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
Prefix `sr2lnkrtTuAsTL`. `sr2lnkrtTuAsTL_sr` (unsorted rows, header table at `H`), `_et` (entry table; header `[REC, R0, nLm, cZ, DUMJ]` at `H` and the sorted
table `sr2lnkrtTuAsTLTab rowN ER REC nE` in `done`), `_gsM` (the `TlGsM` memory facts from the tables), `_gsSt`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **Sr stage** (`8 n` cells; `H` = header table of 14 words). -/
structure Sr2lnkrtTuTLSr (lim : Limits) (P : Program) {numR numJ nPv : ℕ} (lab : Sr2ltmLab numR numJ nPv)
    (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (PB D B0 E : ℕ) (μ0 : ℕ → ℤ) (p A n H : ℕ)
    (EDG POOL DWE nW EGL ERW ENM ECL CR CJ SB nP Bd : ℕ) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ)
    (done : List Sr2lnkrtTuChATab) : Prop where
  Pr : Sr2lnkrtTuTLPrF P D p sr2lnkrtTuSrE
  hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + 8 * n ≤ E
  hHr : B0 ≤ H ∧ H ≤ E
  hnB : 16 * (8 * n + 10) ≤ Bd
  hH : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      ∀ q < n, ∀ ν : ℕ → ℤ, (∀ x < PB, (x < A ∨ A + 8 * n ≤ x) → ν x = μ x) →
      Sr2lnkrtTuSrH lim.word lim.space PB ν lab H EDG POOL DWE nW EGL ERW ENM ECL CR CJ SB nP q (a1q q)
        ((F.cls ((xq q).1, π (xq q).2.1)).val) Bd (xq q)

theorem sr2lnkrtTuAsTL_sr {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}
    {μ0 : ℕ → ℤ} {numR numJ nPv : ℕ} {lab : Sr2ltmLab numR numJ nPv} {π : Fin numJ → Fin nPv}
    {F : Sr2lcFrame numR numJ nPv} {p A n H EDG POOL DWE nW EGL ERW ENM ECL CR CJ SB nP Bd : ℕ}
    {xq : ℕ → Sr2lcEdge numR numJ nPv} {a1q : ℕ → ℕ} {done : List Sr2lnkrtTuChATab}
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb)
    (N : Sr2lnkrtTuTLSr lim P lab π F PB D B0 E μ0 p A n H EDG POOL DWE nW EGL ERW ENM ECL CR CJ SB nP Bd xq a1q done)
    (hdone : ∀ t ∈ done, t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + 8 * n ≤ t.1))
    (hH : ∀ t ∈ done, t.1 + t.2.1 ≤ H ∨ H ≤ t.1) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 ⟨p, A, 8 * n, H, [],
      fun i => (sr2lnkrtTuEwRow lab π F nP (xq (i / 8))).getD (i % 8) 0, sr2lnkrtTuXfT (8 * n) (sr2lnkrtTuSrT n)⟩ done := by
  obtain ⟨q, iDiv, iPow, iLog, hp, hq, hdiv, hpow, hlog, hD⟩ := N.Pr
  have hE := G.hEPB
  have hsp := G.hsp
  have hA := N.hAr
  have hHr := N.hHr
  exact sr2lnkrtTuAsG4_sr (lim := lim) (P := P) (p := p) (d := d) (q := q) (iDiv := iDiv) (iPow := iPow)
    (iLog := iLog) hp hq hdiv hpow hlog xq a1q (by omega) hD G.hsp G.sw (by have := G.hd; omega) N.hnB
    ⟨by omega, hA.2⟩ hHr (by omega) (sr2lnkrtTuAsTL_hdis hE hdone hH) N.hH

/-- The memory facts `TlGsM` from the header table, the sorted table and the start table. -/
theorem sr2lnkrtTuAsTL_gsM {lim : Limits} {α : Type*} {rowN : α → List ℕ} {ER : List α} {PB E : ℕ}
    {μ : ℕ → ℤ} {done : List Sr2lnkrtTuChATab} {H REC STA nLm n A K : ℕ}
    (hh : Sr2lnkrtTuChACHolds μ done) (hE : E ≤ PB) (hPS : PB ≤ lim.space) (hPW : (PB : ℤ) ≤ lim.word)
    (hmH : (H, 4, fun i => [REC, STA, nLm, n].getD i 0) ∈ done)
    (hmR : sr2lnkrtTuAsTLTab rowN ER REC n ∈ done) (hdone : ∀ t ∈ done, t.1 + t.2.1 ≤ E)
    (hdo : H + 4 ≤ A ∨ A + K ≤ H) (hrwo : REC + 8 * n ≤ A ∨ A + K ≤ REC) (hSTA : STA + n ≤ E)
    (hrowW : ∀ q c, ((sr2lnkrtTuAsTLRow rowN ER q c : ℕ) : ℤ) ≤ lim.word) (hnLm : ((nLm * n : ℕ) : ℤ) ≤ lim.word)
    (hnW : (n : ℤ) ≤ lim.word) :
    Sr2lnkrtTuTlGsM lim.word lim.space PB μ H REC STA nLm n (sr2lnkrtTuAsTLRow rowN ER) A K := by
  have hH4 := hdone _ hmH
  have hR := hdone _ hmR
  simp only [sr2lnkrtTuAsTLTab] at hH4 hR
  have hc := sr2lnkrtTuAsTL_recCell hh hmR
  have hHc : ∀ s < 4, μ (H + s) = (([REC, STA, nLm, n].getD s 0 : ℕ) : ℤ) := fun s hs => hh _ hmH s hs
  refine ⟨hPS, hPW, ⟨by omega, ?_, ?_, ?_, ?_⟩, fun s hs => ?_, fun i hi => ⟨by omega, fun c hc' => hc i hi c (by omega)⟩,
    fun i hi c hc' => ?_, fun i hi => by omega, fun i hi => ⟨fun c _ => hrowW _ _, hrowW _ _, hnLm, hnW⟩⟩
  · have := hHc 0 (by omega); simpa using this
  · have := hHc 1 (by omega); simpa using this
  · have := hHc 2 (by omega); simpa using this
  · have := hHc 3 (by omega); simpa using this
  · rcases hdo with h | h <;> [left; right] <;> omega
  · rcases hrwo with h | h <;> [left; right] <;> omega

/-- **GsSt stage** (start table `STA`, `n` cells; header `[REC, STA, nLm, n]` at `H`). -/
structure Sr2lnkrtTuTLGsSt (lim : Limits) (P : Program) {α : Type*} (rowN : α → List ℕ) (ER : List α)
    (D B0 E Zb : ℕ) (p STA n H REC nLm : ℕ) : Prop where
  Pr : Sr2lnkrtTuTLPrF P D p sr2lnkrtTuGsStE
  hAr : B0 + sr2lnkrtTuLayK ≤ STA ∧ STA + n ≤ E
  hHr : B0 ≤ H ∧ H ≤ E
  hHA : H + 4 ≤ STA ∨ STA + n ≤ H
  hREC : REC + 8 * n ≤ STA ∨ STA + n ≤ REC
  hrowW : ∀ q c, ((sr2lnkrtTuAsTLRow rowN ER q c : ℕ) : ℤ) ≤ lim.word
  hnLm : nLm * n ≤ Zb
  hnZ : n ≤ Zb

theorem sr2lnkrtTuAsTL_gsSt {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}
    {μ0 : ℕ → ℤ} {α : Type*} {rowN : α → List ℕ} {ER : List α} {p STA n H REC nLm : ℕ}
    {done : List Sr2lnkrtTuChATab}
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) (N : Sr2lnkrtTuTLGsSt lim P rowN ER D B0 E Zb p STA n H REC nLm)
    (hdone : ∀ t ∈ done, t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ STA ∨ STA + n ≤ t.1))
    (hH : ∀ t ∈ done, t.1 + t.2.1 ≤ H ∨ H ≤ t.1)
    (hmH : (H, 4, fun i => [REC, STA, nLm, n].getD i 0) ∈ done)
    (hmR : sr2lnkrtTuAsTLTab rowN ER REC n ∈ done) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 ⟨p, STA, n, H, [],
      sr2lnkrtTuGsSt (fun q => sr2lnkrtTuAsTLRow rowN ER q 0), sr2lnkrtTuXfT n 600⟩ done := by
  obtain ⟨q, iDiv, iPow, iLog, hp, hq, hdiv, hpow, hlog, hD⟩ := N.Pr
  have hE := G.hEPB
  have hsp := G.hsp
  have hA := N.hAr
  have hHr := N.hHr
  have hone := G.one
  have hnZ := N.hnZ
  have hnLm := N.hnLm
  refine sr2lnkrtTuAsG4_gsSt (lim := lim) (P := P) (p := p) (d := d) (q := q) (iDiv := iDiv) (iPow := iPow)
    (iLog := iLog) hp hq hdiv hpow hlog (H := H) (REC := REC) (nLm := nLm) (STA := STA)
    (fun q c => sr2lnkrtTuAsTLRow rowN ER q c) (by omega) hD G.hsp G.sw (by have := G.hd; omega)
    ⟨by omega, hA.2⟩ hHr (by omega) (sr2lnkrtTuAsTL_hdis hE hdone hH) ?_
  intro μ hx hh
  exact sr2lnkrtTuAsTL_gsM hh hE (by omega) (G.le (by omega)) hmH hmR (fun t ht => (hdone t ht).1) N.hHA N.hREC hA.2
    N.hrowW (G.le (by omega)) (G.le (by omega))

/-- **Et stage** (`9 nE` cells; header `[REC, R0, nLm, cZ, DUMJ]` at `H`; sorted table in `done`). -/
structure Sr2lnkrtTuTLEt (lim : Limits) (P : Program) {α : Type*} (rowN : α → List ℕ) (ER : List α)
    (D B0 E Zb : ℕ) (p A nE H REC R0 nLm cZ DUMJ : ℕ) : Prop where
  Pr : Sr2lnkrtTuTLPrF P D p sr2lnkrtTuEtE
  hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + 9 * nE ≤ E
  hHr : B0 ≤ H ∧ H ≤ E
  hHA : H + 5 ≤ A ∨ A + 9 * nE ≤ H
  hRA : REC + 8 * nE ≤ A ∨ A + 9 * nE ≤ REC
  hrowW : ∀ q c, ((sr2lnkrtTuAsTLRow rowN ER q c : ℕ) : ℤ) ≤ lim.word
  zR0 : R0 ≤ lim.space + 4000 * Zb
  zLm : nLm ≤ Zb
  zRn : R0 + nLm * nE ≤ lim.space + 4000 * Zb
  zcZ : cZ ≤ Zb
  zDUMJ : DUMJ ≤ Zb
  zn : 9 * nE ≤ Zb

theorem sr2lnkrtTuAsTL_et {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}
    {μ0 : ℕ → ℤ} {α : Type*} {rowN : α → List ℕ} {ER : List α} {p A nE H REC R0 nLm cZ DUMJ : ℕ}
    {done : List Sr2lnkrtTuChATab}
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) (N : Sr2lnkrtTuTLEt lim P rowN ER D B0 E Zb p A nE H REC R0 nLm cZ DUMJ)
    (hdone : ∀ t ∈ done, t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + 9 * nE ≤ t.1))
    (hH : ∀ t ∈ done, t.1 + t.2.1 ≤ H ∨ H ≤ t.1)
    (hmH : (H, 5, fun i => [REC, R0, nLm, cZ, DUMJ].getD i 0) ∈ done)
    (hmR : sr2lnkrtTuAsTLTab rowN ER REC nE ∈ done) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 ⟨p, A, 9 * nE, H, [],
      sr2lnkrtTuEtV (sr2lnkrtTuAsTLRow rowN ER) R0 nLm cZ DUMJ, sr2lnkrtTuXfT (9 * nE) (sr2lnkrtTuEtT (9 * nE))⟩ done := by
  obtain ⟨q, iDiv, iPow, iLog, hp, hq, hdiv, hpow, hlog, hD⟩ := N.Pr
  have hE := G.hEPB
  have hsp := G.hsp
  have hA := N.hAr
  have hHr := N.hHr
  have hone := G.one
  have hzn := N.zn
  have hzR := N.zRn
  have hzL := N.zLm
  have hz0 := N.zR0
  have hzc := N.zcZ
  have hzD := N.zDUMJ
  have hH5 := hdone _ hmH
  have hRR := hdone _ hmR
  simp only [sr2lnkrtTuAsTLTab] at hH5 hRR
  refine sr2lnkrtTuAsG4_et (lim := lim) (P := P) (p := p) (d := d) (q := q) (iDiv := iDiv) (iPow := iPow)
    (iLog := iLog) hp hq hdiv hpow hlog (H := H) (REC := REC) (R0 := R0) (nLm := nLm) (cZ := cZ) (DUMJ := DUMJ)
    (sr2lnkrtTuAsTLRow rowN ER) (by omega) hD G.hsp G.sw (by have := G.hd; omega) ⟨by omega, hA.2⟩ N.hHr
    (by omega) (sr2lnkrtTuAsTL_hdis hE hdone hH) ?_ ?_ ?_ ?_ (G.le (by omega)) (G.le (by omega)) ?_
  · intro s hs
    rcases N.hHA with h1 | h1 <;> [left; right] <;> omega
  · intro i hi c hc
    rcases N.hRA with h1 | h1 <;> [left; right] <;> omega
  · intro i hi hpos
    rcases N.hRA with h1 | h1 <;> [left; right] <;> omega
  · intro i hi
    have hq9 : i / 9 < nE := by omega
    have hmul : nLm * (i / 9) ≤ nLm * nE := Nat.mul_le_mul_left _ hq9.le
    refine ⟨G.le (by omega), G.le (by omega), G.le (by omega), N.hrowW (i / 9 - 1) 0,
      fun c _ => N.hrowW (i / 9) c, G.le (by omega), G.le (by omega)⟩
  · intro μ hx hh
    have hc := sr2lnkrtTuAsTL_recCell hh hmR
    have hHc : ∀ s < 5, μ (H + s) = (([REC, R0, nLm, cZ, DUMJ].getD s 0 : ℕ) : ℤ) := fun s hs => hh _ hmH s hs
    refine ⟨⟨by omega, ?_, ?_, ?_, ?_, ?_⟩, fun i hi => ⟨by omega, fun c hc' => hc (i / 9) (by omega) c hc'⟩,
      fun i hi hp0 => ?_⟩
    · have := hHc 0 (by omega); simpa using this
    · have := hHc 1 (by omega); simpa using this
    · have := hHc 2 (by omega); simpa using this
    · have := hHc 3 (by omega); simpa using this
    · have := hHc 4 (by omega); simpa using this
    · exact hc (i / 9 - 1) (by omega) 0 (by omega)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2lnkrtTuAsTL`. **`Sr2lnkrtTuTLPl`**: the placement data (procedure indices, table addresses, value functions) of the tail; the stage records
`sr2lnkrtTuAsTLR*`; the two stage lists `sr2lnkrtTuTLL1 pl` (PS ... Sr) and `sr2lnkrtTuTLL2 pl` (Hd Et Hd GsSt Rz), separated by the sort and followed by the
scatter (both outside `ChAStg`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

structure Sr2lnkrtTuTLPsD where
  p : ℕ
  A : ℕ
  c : ℕ

structure Sr2lnkrtTuTLCpD where
  p : ℕ
  A : ℕ
  nb : ℕ
  Src : ℕ
  nC : ℕ
  y : ℕ → ℕ

structure Sr2lnkrtTuTLStD where
  p : ℕ
  A : ℕ
  nb : ℕ
  Tt : ℕ
  nJ : ℕ
  y : ℕ → ℕ → ℕ

structure Sr2lnkrtTuTLEdD where
  p : ℕ
  A : ℕ
  body : Sr2lnkrexE
  V : ℕ → ℕ
  tb : ℕ
  te : ℕ → ℕ

structure Sr2lnkrtTuTLSigD where
  p : ℕ
  A : ℕ
  nG : ℕ
  N : ℕ
  DD : ℕ
  Q : ℕ
  tT : ℕ
  tE : ℕ
  tP : ℕ
  eT : ℕ → ℕ → Sr2lnkrexE
  eE : ℕ → ℕ → Sr2lnkrexE
  eP : ℕ → ℕ → Sr2lnkrexE
  T : ℕ → ℕ → Bool
  E' : ℕ → ℕ → Bool
  Pm : ℕ → ℕ → Bool
  vT : ℕ → ℕ → ℕ
  vE : ℕ → ℕ → ℕ
  vP : ℕ → ℕ → ℕ

structure Sr2lnkrtTuTLTtD where
  p : ℕ
  A : ℕ
  nb : ℕ
  pIn : ℕ
  pOut : ℕ
  JB : ℕ
  SG : ℕ

structure Sr2lnkrtTuTLItmD where
  p : ℕ
  A : ℕ
  hv : List ℕ
  VOF : ℕ
  RCL : ℕ
  PH : ℕ
  nV : ℕ
  nR : ℕ
  vofv : ℕ → ℕ
  rclv : ℕ → ℕ

structure Sr2lnkrtTuTLHdD where
  p : ℕ
  A : ℕ

/-- **The placement data of the tail.** Sizes: `nE` edges, `h.nT` tuples. -/
structure Sr2lnkrtTuTLPl (numR numJ nPv : ℕ) where
  lab : Sr2ltmLab numR numJ nPv
  sh : ℕ → ℕ → ℕ → ℕ
  π : Fin numJ → Fin nPv
  F : Sr2lcFrame numR numJ nPv
  ER : List (Sr2lcEdge numR numJ nPv)
  xq : ℕ → Sr2lcEdge numR numJ nPv
  a1q : ℕ → ℕ
  nP : ℕ
  -- sizes
  nE : ℕ
  nI : ℕ
  nLm : ℕ
  R0 : ℕ
  cZ : ℕ
  DUMJ : ℕ
  Bd : ℕ
  -- tables of `done0` (chains A and B) and their value functions
  ID : ℕ
  CRa : ℕ
  CJa : ℕ
  nCR : ℕ
  nCJ : ℕ
  cr : ℕ → ℕ
  cj : ℕ → ℕ
  OJa : ℕ
  OWa : ℕ
  nOJ : ℕ
  nOW : ℕ
  oj : ℕ → ℕ
  ow : ℕ → ℕ
  xv : ℕ → ℕ
  κv : ℕ → ℕ
  lv : ℕ → ℕ
  dw : ℕ → ℕ
  k1 : ℕ → ℕ
  bb : ℕ → Bool
  -- offset tables
  psEI : Sr2lnkrtTuTLPsD
  psPH : Sr2lnkrtTuTLPsD
  psLO : Sr2lnkrtTuTLPsD
  psLV : Sr2lnkrtTuTLPsD
  psST : Sr2lnkrtTuTLPsD
  psOX : Sr2lnkrtTuTLPsD
  psID : Sr2lnkrtTuTLPsD
  -- NL IB SB
  nlP : ℕ
  nlA : ℕ
  nlNb : ℕ
  ibP : ℕ
  ibA : ℕ
  sbP : ℕ
  sbA : ℕ
  -- copy and zero-padded copy stages
  ei : Sr2lnkrtTuTLCpD
  ed : Sr2lnkrtTuTLCpD
  ph : Sr2lnkrtTuTLCpD
  lo : Sr2lnkrtTuTLCpD
  lv' : Sr2lnkrtTuTLCpD
  ox : Sr2lnkrtTuTLStD
  st : Sr2lnkrtTuTLStD
  sig : Sr2lnkrtTuTLSigD
  tt : Sr2lnkrtTuTLTtD
  itm : Sr2lnkrtTuTLItmD
  eg : Sr2lnkrtTuTLEdD
  er : Sr2lnkrtTuTLEdD
  en : Sr2lnkrtTuTLEdD
  ec : Sr2lnkrtTuTLEdD
  hdSr : Sr2lnkrtTuTLHdD
  hdSrL : List ℕ
  srP : ℕ
  srA : ℕ
  ws : ℕ
  hdEt : Sr2lnkrtTuTLHdD
  etP : ℕ
  etA : ℕ
  hdGs : Sr2lnkrtTuTLHdD
  gsP : ℕ
  gsA : ℕ
  rz : Sr2lnkrtTuTLHdD

section recs

variable {numR numJ nPv : ℕ}

def sr2lnkrtTuAsTLRps (h : Sr2lnkrtTuHv) (B0 : ℕ) (D : Sr2lnkrtTuTLPsD) (n : ℕ) : Sr2lnkrtTuChAStg :=
  ⟨D.p, D.A, n, B0, sr2lnkrtTuHvL h 0 0 0, fun i => i * D.c,
    sr2lnkrtTuKT (sr2lnkrtTuHvL h 0 0 0).length n (60 + 80 * (sr2lnkrtTuHvL h 0 0 0).length)⟩

def sr2lnkrtTuAsTLRnl (h : Sr2lnkrtTuHv) (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) : Sr2lnkrtTuChAStg :=
  ⟨pl.nlP, pl.nlA, h.nT, B0, sr2lnkrtTuHvL h pl.ID h.nT 1,
    sr2lnkrtTuBqSVal (fun c => c) h.nT 1 (fun τ _ _ => sr2lnkrtTuTlNlV pl.nI (fun τ => if pl.bb τ then 1 else 0) τ),
    sr2lnkrtTuKT sr2lnkrtTuLayK h.nT (sr2lnkrtTuBqT sr2lnkrtTuLayK pl.nlNb h.nT 200)⟩

def sr2lnkrtTuAsTLRpk (z : Sr2lnkrtTuSz) (B0 p A X Y : ℕ) (xs ys : ℕ → ℕ) : Sr2lnkrtTuChAStg :=
  ⟨p, A, z.nT + 1, B0, [A, X, Y], sr2lnkrtTuXpV xs ys, sr2lnkrtTuXfT (z.nT + 1) 500 + 10 * 3 + 20⟩

def sr2lnkrtTuAsTLRcp (h : Sr2lnkrtTuHv) (B0 : ℕ) (D : Sr2lnkrtTuTLCpD) (offA nI : ℕ) : Sr2lnkrtTuChAStg :=
  ⟨D.p, D.A, nI, B0, sr2lnkrtTuHvL h offA 1 1, sr2lnkrtTuBqSVal (fun c => c * nI) 1 1 (fun _ ρ _ => D.y ρ),
    sr2lnkrtTuKT sr2lnkrtTuLayK nI (sr2lnkrtTuBqT sr2lnkrtTuLayK D.nb 1 100)⟩

def sr2lnkrtTuAsTLRcz (h : Sr2lnkrtTuHv) (B0 : ℕ) (D : Sr2lnkrtTuTLCpD) (offA nI : ℕ) : Sr2lnkrtTuChAStg :=
  ⟨D.p, D.A, nI, B0, sr2lnkrtTuHvL h offA 1 1,
    sr2lnkrtTuBqSVal (fun c => c * nI) 1 1 (fun _ ρ _ => if ρ < D.nC then D.y ρ else 0),
    sr2lnkrtTuKT sr2lnkrtTuLayK nI (sr2lnkrtTuBqT sr2lnkrtTuLayK D.nb 1 200)⟩

def sr2lnkrtTuAsTLRst (h : Sr2lnkrtTuHv) (B0 : ℕ) (D : Sr2lnkrtTuTLStD) (offA nI : ℕ) : Sr2lnkrtTuChAStg :=
  ⟨D.p, D.A, (D.nJ + 1) * nI, B0, sr2lnkrtTuHvL h offA 1 (D.nJ + 1),
    sr2lnkrtTuBqSVal (fun c => c * nI) 1 (D.nJ + 1) (fun _ ρ f => if f = 0 then 0 else D.y ρ (f - 1)),
    sr2lnkrtTuKT sr2lnkrtTuLayK ((D.nJ + 1) * nI) (sr2lnkrtTuBqT sr2lnkrtTuLayK D.nb 1 300)⟩

def sr2lnkrtTuAsTLRsig (h : Sr2lnkrtTuHv) (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) : Sr2lnkrtTuChAStg :=
  ⟨pl.sig.p, pl.sig.A, pl.sig.nG * h.nT, B0, sr2lnkrtTuHvL h pl.ID h.nT pl.sig.nG,
    sr2lnkrtTuBqSVal (fun c => c) h.nT pl.sig.nG (fun τ _ f =>
      ((Finset.range pl.sig.N).filter fun p => (pl.sig.Pm τ p && !(if pl.bb τ then pl.sig.E' τ p else pl.sig.T τ p)) &&
        decide ((p / pl.sig.DD) % pl.sig.nG = f)).card),
    sr2lnkrtTuKT sr2lnkrtTuLayK (pl.sig.nG * h.nT) (sr2lnkrtTuBqT sr2lnkrtTuLayK (pl.sig.nG * h.nT) h.nT
      (130 + (130 + (130 + (130 + (130 + (130 + (15 + sr2lnkrtTuNxCtT pl.sig.N
        (sr2lnkrtTuTlSgMT2 pl.sig.Q pl.sig.tT pl.sig.tE pl.sig.tP) + 15)
        + 15) + 15) + 15) + 15) + 15) + 15))⟩

def sr2lnkrtTuAsTLRtt (h : Sr2lnkrtTuHv) (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) : Sr2lnkrtTuChAStg :=
  ⟨pl.tt.p, pl.tt.A, 8 * h.nT, B0, sr2lnkrtTuHvL h pl.ID h.nT 8,
    sr2lnkrtTuBqSVal (fun c => c) h.nT 8 (fun τ _ f => sr2lnkrtTuTlTTV pl.tt.pIn pl.tt.pOut pl.tt.JB pl.tt.SG pl.sig.nG
      (fun τ => if pl.bb τ then 1 else 0) pl.cr pl.cj pl.oj pl.ow (sr2lnkrtTuXpV pl.cr pl.cj) τ f),
    sr2lnkrtTuKT sr2lnkrtTuLayK (8 * h.nT) (sr2lnkrtTuBqT sr2lnkrtTuLayK pl.tt.nb h.nT 600)⟩

def sr2lnkrtTuAsTLRitm (h : Sr2lnkrtTuHv) (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) : Sr2lnkrtTuChAStg :=
  ⟨pl.itm.p, pl.itm.A, 4 * sr2lnkrtTuFiIB pl.lab h.nT, B0, pl.itm.hv,
    fun i => sr2lnkrtTuFiIt pl.lab pl.sh h.nT (i / 4) (i % 4),
    sr2lnkrtTuKT pl.itm.hv.length (4 * sr2lnkrtTuFiIB pl.lab h.nT)
      (sr2lnkrtTuIpT pl.itm.hv.length (sr2lnkrtTuFiIB pl.lab h.nT) h.nT 500 1500)⟩

def sr2lnkrtTuAsTLRed (h : Sr2lnkrtTuHv) (B0 : ℕ) (D : Sr2lnkrtTuTLEdD) (offA nE : ℕ) : Sr2lnkrtTuChAStg :=
  ⟨D.p, D.A, nE, B0, sr2lnkrtTuHvL h offA nE 1, sr2lnkrtTuBqSVal (fun c => c) nE 1 (fun q _ _ => D.V q),
    sr2lnkrtTuKT sr2lnkrtTuLayK nE (sr2lnkrtTuBqT sr2lnkrtTuLayK nE nE
      (400 + (400 + (400 + (400 + (200 + (400 + D.tb + 15) + 15) + 15) + 15) + 15) + 15))⟩

def sr2lnkrtTuAsTLRhd (B0 : ℕ) (p A : ℕ) (hd : List ℕ) : Sr2lnkrtTuChAStg :=
  ⟨p, A, hd.length, B0, [], fun i => hd.getD i 0, sr2lnkrtTuXfT hd.length (160 * hd.length + 20)⟩

def sr2lnkrtTuAsTLRrz (B0 : ℕ) (p A n : ℕ) : Sr2lnkrtTuChAStg :=
  ⟨p, A, n, B0, [], fun _ => 0, sr2lnkrtTuXfT n 10⟩

def sr2lnkrtTuAsTLRsr (pl : Sr2lnkrtTuTLPl numR numJ nPv) : Sr2lnkrtTuChAStg :=
  ⟨pl.srP, pl.srA, 8 * pl.nE, pl.hdSr.A, [],
    fun i => (sr2lnkrtTuEwRow pl.lab pl.π pl.F pl.nP (pl.xq (i / 8))).getD (i % 8) 0,
    sr2lnkrtTuXfT (8 * pl.nE) (sr2lnkrtTuSrT pl.nE)⟩

/-- The header of the Et stage. -/
def sr2lnkrtTuAsTLHdEt (pl : Sr2lnkrtTuTLPl numR numJ nPv) : List ℕ := [pl.srA, pl.R0, pl.nLm, pl.cZ, pl.DUMJ]

/-- The header of the Gs stages. -/
def sr2lnkrtTuAsTLHdGs (pl : Sr2lnkrtTuTLPl numR numJ nPv) : List ℕ := [pl.srA, pl.gsA, pl.nLm, pl.nE]

/-- The rows of the sorted table. -/
def sr2lnkrtTuAsTLRowOf (pl : Sr2lnkrtTuTLPl numR numJ nPv) : ℕ → ℕ → ℕ :=
  sr2lnkrtTuAsTLRow (sr2lnkrtTuEwRow pl.lab pl.π pl.F pl.nP) pl.ER

def sr2lnkrtTuAsTLRet (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) : Sr2lnkrtTuChAStg :=
  ⟨pl.etP, pl.etA, 9 * pl.nE, pl.hdEt.A, [], sr2lnkrtTuEtV (sr2lnkrtTuAsTLRowOf pl) pl.R0 pl.nLm pl.cZ pl.DUMJ,
    sr2lnkrtTuXfT (9 * pl.nE) (sr2lnkrtTuEtT (9 * pl.nE))⟩

def sr2lnkrtTuAsTLRgs (pl : Sr2lnkrtTuTLPl numR numJ nPv) : Sr2lnkrtTuChAStg :=
  ⟨pl.gsP, pl.gsA, pl.nE, pl.hdGs.A, [], sr2lnkrtTuGsSt (fun q => sr2lnkrtTuAsTLRowOf pl q 0),
    sr2lnkrtTuXfT pl.nE 600⟩

/-- **The first stage list** (PS offset tables, NL IB SB, EI ED EOX sT PH' LOFF LVAL, SIG TT ITM, EGL ERW ENM ECL, Hd(Sr), Sr). -/
def sr2lnkrtTuTLL1 (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) :
    List Sr2lnkrtTuChAStg :=
  [sr2lnkrtTuAsTLRps h B0 pl.psEI 2, sr2lnkrtTuAsTLRps h B0 pl.psPH 2, sr2lnkrtTuAsTLRps h B0 pl.psLO 2,
    sr2lnkrtTuAsTLRps h B0 pl.psLV 2, sr2lnkrtTuAsTLRps h B0 pl.psST 2, sr2lnkrtTuAsTLRps h B0 pl.psOX 2,
    sr2lnkrtTuAsTLRps h B0 pl.psID (pl.nE + 1),
    sr2lnkrtTuAsTLRnl h B0 pl,
    sr2lnkrtTuAsTLRpk z B0 pl.ibP pl.ibA pl.CRa pl.nlA pl.cr
      (sr2lnkrtTuBqSVal (fun c => c) h.nT 1 (fun τ _ _ => sr2lnkrtTuTlNlV pl.nI (fun τ => if pl.bb τ then 1 else 0) τ)),
    sr2lnkrtTuAsTLRpk z B0 pl.sbP pl.sbA pl.CRa pl.CJa pl.cr pl.cj,
    sr2lnkrtTuAsTLRcp h B0 pl.ei pl.psEI.A pl.psEI.c, sr2lnkrtTuAsTLRcp h B0 pl.ed pl.psEI.A pl.psEI.c,
    sr2lnkrtTuAsTLRst h B0 pl.ox pl.psOX.A 1, sr2lnkrtTuAsTLRst h B0 pl.st pl.psST.A pl.psST.c,
    sr2lnkrtTuAsTLRcz h B0 pl.ph pl.psPH.A pl.psPH.c, sr2lnkrtTuAsTLRcz h B0 pl.lo pl.psLO.A pl.psLO.c,
    sr2lnkrtTuAsTLRcz h B0 pl.lv' pl.psLV.A pl.psLV.c,
    sr2lnkrtTuAsTLRsig h B0 pl, sr2lnkrtTuAsTLRtt h B0 pl, sr2lnkrtTuAsTLRitm h B0 pl,
    sr2lnkrtTuAsTLRed h B0 pl.eg pl.psID.A pl.nE, sr2lnkrtTuAsTLRed h B0 pl.er pl.psID.A pl.nE,
    sr2lnkrtTuAsTLRed h B0 pl.en pl.psID.A pl.nE, sr2lnkrtTuAsTLRed h B0 pl.ec pl.psID.A pl.nE,
    sr2lnkrtTuAsTLRhd B0 pl.hdSr.p pl.hdSr.A pl.hdSrL, sr2lnkrtTuAsTLRsr pl]

/-- **The second stage list** (after the sort): Hd(Et), Et, Hd(Gs), GsSt, Rz. -/
def sr2lnkrtTuTLL2 (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) : List Sr2lnkrtTuChAStg :=
  [sr2lnkrtTuAsTLRhd B0 pl.hdEt.p pl.hdEt.A (sr2lnkrtTuAsTLHdEt pl), sr2lnkrtTuAsTLRet B0 pl,
    sr2lnkrtTuAsTLRhd B0 pl.hdGs.p pl.hdGs.A (sr2lnkrtTuAsTLHdGs pl), sr2lnkrtTuAsTLRgs pl,
    sr2lnkrtTuAsTLRrz B0 pl.rz.p pl.rz.A (pl.nLm * pl.nE + 1)]

end recs

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2lnkrtTuAsTL`. `sr2lnkrtTuTLDn L k done0` = the tables before stage `k` of `L`; `sr2lnkrtTuTLSlots` = the layout slots `(A, n)` of the tail
(consecutive, increasing; the sort workspace follows `Sr`); **`Sr2lnkrtTuNum1`** = all hypotheses of the stages of `sr2lnkrtTuTLL1`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The tables before stage `k` (most recent first). -/
def sr2lnkrtTuTLDn (L : List Sr2lnkrtTuChAStg) (k : ℕ) (done0 : List Sr2lnkrtTuChATab) : List Sr2lnkrtTuChATab :=
  (L.take k).reverse.map sr2lnkrtTuChACTab ++ done0

section

variable {numR numJ nPv : ℕ}

/-- The layout slots `(address, length)` of the tail tables in stage order (`ws` = sort workspace after `Sr`). -/
def sr2lnkrtTuTLSlots (h : Sr2lnkrtTuHv) (pl : Sr2lnkrtTuTLPl numR numJ nPv) : List (ℕ × ℕ) :=
  [(pl.psEI.A, 2), (pl.psPH.A, 2), (pl.psLO.A, 2), (pl.psLV.A, 2), (pl.psST.A, 2), (pl.psOX.A, 2),
    (pl.psID.A, pl.nE + 1), (pl.nlA, h.nT), (pl.ibA, h.nT + 1), (pl.sbA, h.nT + 1),
    (pl.ei.A, pl.psEI.c), (pl.ed.A, pl.psEI.c), (pl.ox.A, pl.ox.nJ + 1), (pl.st.A, (pl.st.nJ + 1) * pl.psST.c),
    (pl.ph.A, pl.psPH.c), (pl.lo.A, pl.psLO.c), (pl.lv'.A, pl.psLV.c),
    (pl.sig.A, pl.sig.nG * h.nT), (pl.tt.A, 8 * h.nT), (pl.itm.A, 4 * sr2lnkrtTuFiIB pl.lab h.nT),
    (pl.eg.A, pl.nE), (pl.er.A, pl.nE), (pl.en.A, pl.nE), (pl.ec.A, pl.nE),
    (pl.hdSr.A, pl.hdSrL.length), (pl.srA, 8 * pl.nE), (pl.ws, 8 * pl.nE),
    (pl.hdEt.A, 5), (pl.etA, 9 * pl.nE), (pl.hdGs.A, 4), (pl.gsA, pl.nE), (pl.rz.A, pl.nLm * pl.nE + 1)]

/-- The layout: consecutive slots are ordered and the slots lie in `[B0 + LayK, E)`. -/
def Sr2lnkrtTuTLLay (h : Sr2lnkrtTuHv) (B0 E : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) : Prop :=
  List.Chain' (fun a b : ℕ × ℕ => a.1 + a.2 ≤ b.1) (sr2lnkrtTuTLSlots h pl) ∧
  (∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E)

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
# Nested kind RAM, wTups package: the header invariant for the header-reading stages (`ModSr2LayNestedKindRamTuAsNU4e`)

Prefix `sr2lnkrtTuAsNU4`. Agent NU4. The writer's Hd stages (`AsHTS.hd ws`, `.f2 (AsTD4bHdE 0 ws)`) READ the header cells `M[B0 + w]`; the chain framework
(`ChAC_ok`: `Ext` + `Holds done`) does not say what the header cells contain (they lie in the layout `[B0, E)`). So:
* `Sr2lnkrtTuNU4Hdr h B0 μ` : `∀ s, 8 ≤ s → s < LayK → μ (B0 + s) = Hvf h 0 0 0 s` (header words `≥ 3` do not depend on `off m dv`).
* `Sr2lnkrtTuNU4C_ok I lim P d PB D B0 E μ0 L done` : like `ChAC_ok` but every stage's `Meets` may use an invariant `I μ`, plus per-stage preservation
  `∀ μ μ' r, Ext μ → I μ → KPost μ r μ' → I μ'`. `sr2lnkrtTuAsNU4_tail` : the analogue of `sr2lnkrtTuAsTL_tail` (threads `I`).
* `sr2lnkrtTuAsNU4_C_of` : `ChAC_ok L done` + `HvOk` of every stage (`B0 + LayK ≤ A`, `H = B0`, `hv.length ≤ 8 ∨ hv = HvL h ..`) gives `NU4C_ok (Hdr h B0) L done`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The header cells `≥ 3` hold the header values. -/
def Sr2lnkrtTuNU4Hdr (h : Sr2lnkrtTuHv) (B0 : ℕ) (μ : ℕ → ℤ) : Prop :=
  ∀ s, 8 ≤ s → s < sr2lnkrtTuLayK → μ (B0 + s) = ((sr2lnkrtTuHvf h 0 0 0 s : ℕ) : ℤ)

theorem sr2lnkrtTuAsNU4_hvf_ge (h : Sr2lnkrtTuHv) (a b c s : ℕ) (hs : 3 ≤ s) :
    sr2lnkrtTuHvf h a b c s = sr2lnkrtTuHvf h 0 0 0 s := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 3 := ⟨s - 3, by omega⟩
  simp only [sr2lnkrtTuHvf]
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> rfl

/-- Chain hypotheses with an invariant `I` on the memory. -/
def Sr2lnkrtTuNU4C_ok (I : (ℕ → ℤ) → Prop) (lim : Limits) (P : Program) (d PB D B0 E : ℕ) (μ0 : ℕ → ℤ) :
    List Sr2lnkrtTuChAStg → List Sr2lnkrtTuChATab → Prop
  | [], _ => True
  | s :: L, done =>
    (∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done → I μ →
      Meets lim P s.p (d + 1) (sr2lake3sStArgs s.A s.n s.H PB s.hv) μ s.T
        (sr2lnkrtTuKPost PB D s.A s.n s.H s.hv s.val μ)) ∧
    (∀ μ μ' r, Sr2lnkrtTuExt PB D B0 E μ0 μ → I μ → sr2lnkrtTuKPost PB D s.A s.n s.H s.hv s.val μ r μ' → I μ') ∧
    Sr2lnkrtTuChASeqOk lim.word (sr2lake3sStArgs s.A s.n s.H PB s.hv) ∧
    (B0 ≤ s.A ∧ s.A + s.n ≤ E) ∧ (B0 ≤ s.H ∧ s.H + s.hv.length ≤ E) ∧
    (∀ t ∈ done, Sr2lnkrtTuChACDisj PB D s t) ∧
    Sr2lnkrtTuNU4C_ok I lim P d PB D B0 E μ0 L (sr2lnkrtTuChACTab s :: done)


/-- A stage that keeps the header: its table is above the header, and either its header argument is `B0` with at most 8 words (or the standard
`HvL h ..`), or its header argument lies above the header region. -/
def Sr2lnkrtTuNU4HvOk (h : Sr2lnkrtTuHv) (B0 : ℕ) (s : Sr2lnkrtTuChAStg) : Prop :=
  B0 + sr2lnkrtTuLayK ≤ s.A ∧
    ((s.H = B0 ∧ (s.hv.length ≤ 8 ∨ ∃ off m dv, s.hv = sr2lnkrtTuHvL h off m dv)) ∨ B0 + sr2lnkrtTuLayK ≤ s.H)

theorem sr2lnkrtTuAsNU4_pres {h : Sr2lnkrtTuHv} {PB D B0 E : ℕ} {μ μ' : ℕ → ℤ} {s : Sr2lnkrtTuChAStg} {r : ℤ}
    (hv : Sr2lnkrtTuNU4HvOk h B0 s) (hA : s.A + s.n ≤ E) (hE : E ≤ PB) (hI : Sr2lnkrtTuNU4Hdr h B0 μ)
    (hP : sr2lnkrtTuKPost PB D s.A s.n s.H s.hv s.val μ r μ') : Sr2lnkrtTuNU4Hdr h B0 μ' := by
  obtain ⟨hlo, hv⟩ := hv
  intro w hw3 hwK
  rcases hv with ⟨hH, e | ⟨off, m, dv, e⟩⟩ | hH
  · rw [hP.2.2.2 (B0 + w) (Or.inl (by omega)) (by right; rw [hH]; omega) (by left; omega)]
    exact hI w hw3 hwK
  · have := hP.2.2.1 w (by rw [e, sr2lnkrtTuHvL_len]; exact hwK)
    rw [hH, e, sr2lnkrtTuHvL_getD _ _ _ _ _ hwK, sr2lnkrtTuAsNU4_hvf_ge _ _ _ _ _ (by omega)] at this
    exact this
  · rw [hP.2.2.2 (B0 + w) (Or.inl (by omega)) (by left; omega) (by left; omega)]
    exact hI w hw3 hwK

/-- The first stage of the tail (header `HvL h ..` stored at `B0`) establishes the invariant from nothing. -/
theorem sr2lnkrtTuAsNU4_pres_head {h : Sr2lnkrtTuHv} {PB D B0 : ℕ} {μ μ' : ℕ → ℤ} {s : Sr2lnkrtTuChAStg} {r : ℤ}
    {off m dv : ℕ} (hH : s.H = B0) (e : s.hv = sr2lnkrtTuHvL h off m dv)
    (hP : sr2lnkrtTuKPost PB D s.A s.n s.H s.hv s.val μ r μ') : Sr2lnkrtTuNU4Hdr h B0 μ' := by
  intro w hw3 hwK
  have := hP.2.2.1 w (by rw [e, sr2lnkrtTuHvL_len]; exact hwK)
  rw [hH, e, sr2lnkrtTuHvL_getD _ _ _ _ _ hwK, sr2lnkrtTuAsNU4_hvf_ge _ _ _ _ _ (by omega)] at this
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
# Nested kind RAM, wTups package: classification of the stage constants (`ModSr2LayNestedKindRamTuAsTD4b`)

Prefix `sr2lnkrtTuAsTD4b`. Agent TDM, 2026-12-23. New file; extends the slot table of `AsTD4` (slots `41..53`) and fixes the LIST constants.

## 0. The criterion (corrects TD4 open item 1)
The package body `Sr2lnkraPkg.body η nl hb np` / `H η nl hb np` may depend on `η nl hb np` AND on the structure parameters `S L hk hL nc om` of
`Sr2lnkraPkg S L nc (Sr2lnkraTuC S L hk hL nc om)`. Everything that is a function of `(L, nc, om)` only (family widths, permutation tables, `Γ.nktW`, `L.nb`, `L.np`)
is a PROGRAM CONSTANT: it may stay as a `.c` / `.tab` literal. Only `N, es, inst, π, φ`-dependent values (via `t, Kc, nTg, nT, nE, numR numI numJ nP`, layout addresses)
need a header slot. Proof evidence: `sr2lnkreWF/WO/HY/Hi/Yi/Wm`, `sr2lnkreΛ` (EdDn1b: "functions of `(L, nc, om)` only, no `η N es`"), `sr2lnkrfTab L nc om`, `sr2lnkrfMeta L nc`
(FrTab), `sr2lnkreWE0/WE1` (EdDn12a), `Γ.nktW = ∑ g<G (fT+fS+oT+oS+us) + 1` with `Γ.fT = sr2lnksFT L nc` ... (TupRec; `Sr2lnkrtTuAsTLF_wbVf_wr hWn : Wn = Γ.nktW`).

## 1. LIST constants
| list | definition | depends on | decision |
|---|---|---|---|
| `Tab` | `sr2lnkrfTab L nc om` | (L, nc, om) | EMBED (`.tab` literal). Slot 30 `TabB` NOT USED. |
| `Meta` | `sr2lnkrfMeta L nc` | (L, nc) | EMBED. Slot 31 NOT USED. |
| `WF`, `WM0`, `FTl` | `sr2lnkreWF L nc = (range nb).map (sr2lnksFT L nc)` (Dn18e: `WM0 = FTl = WF`) | (L, nc) | EMBED. Slot 32/35 NOT USED. |
| `WO`, `WM1`, `OTl` | `sr2lnkreWO L nc` | (L, nc) | EMBED. Slots 33/36 NOT USED. |
| `HY` | `sr2lnkreHY L nc` | (L, nc) | EMBED. Slot 34 NOT USED. |
| `WE0 WE1` | `sr2lnkreWE0/WE1 L nc` | (L, nc) | EMBED. |
| `FV FA FT FF FI Λ mo` | `sr2lnkreFV/FA/FT/FF L nc`, `sr2lnkreΛ L`, `mo = sr2lnkrmM L.nb` | (L, nc) | EMBED (not lists of values, `Sr2lnkrexrF`, constants). |
| **`Lam`** | `i ↦ sr2lnkrtEdEnLamOf Γ t Y i`, `i < Z.nTag t` (ChB1 `rt = b MKT[..] + (1-b) Lam[x]`) | **`t, Kc, Y.rT`, length `nTag t`: DEPENDS on `η N es`** | **RUNTIME TABLE**, base = slot 37 `LamB` (see §3). `.tab Lam e` -> `.ld (.add (.v (3+35+37)) e)`. NOT embeddable (length unbounded in `N`). |
| `hdl` of `.hd` (3 stages `hdSr hdEt hdGs`) | `sr2lnkrtTuSrHd ..` (14 words: `EDG POOL DWE nW EGL ERW ENM ECL CR CJ SB numR numJ nP`), `AsTLHdEt = [srA,R0,nLm,cZ,DUMJ]`, `AsTLHdGs = [srA,gsA,nLm,nE]` | all instance (addresses / counts) | **NOT a table**: lengths 14/5/4 are constants but the VALUES are header words. The Hd stage expression `HdE k hdl` (constant selector) becomes `sr2lnkrtTuAsTD4bHdE k ws`: reads header word `μ (B0 + w)`, `w` = header index (`s` for an old slot, `35 + i` for extra slot `i`), `v 0 = H = B0` (the header is stored at `B0` by the first `s3` stage; `Keep` frames). Rule `sr2lnkrtTuAsTD4bHdE_G` below. Word index lists `sr2lnkrtTuAsTD4bHdSrW/EtW/GsW` below. Slot `HDB` (38) NOT USED. |
So: **no `Tab/Meta/WF/WO/HY/FTl/OTl` runtime table; exactly ONE runtime table (`Lam`), slot 37.** Slots 30..36 and 38 stay 0 (reserved, do not use).

## 2. Scalar constants, the complete table (Fx/Bx bodies, tail stage records of `Sr2lnkrtTuNum` (TM1) / `TLL1 TLL2`, stage-call arguments)
Legend: EMB = embed (program constant, keep `.c`, NO change to existing rule lemmas); SLOT i = extra slot `i` (header word `35 + i`, body reads `.v (3 + 35 + i)`, `sr2lnkrtTuAsTD4V i`);
HDR s = existing header slot (`.v (3 + s)`); ARG = runtime call argument (TD2 locals, not a body constant).
| name | where | value | depends on | decision |
|---|---|---|---|---|
| `K` (`LayK`) | all | `99` | structure | EMB |
| `N` (block-decode count) | `ChACrB/CnB/CjB`, `TlSgB`, `TlErB`, `TlEnB`, `ChAFin`? | `Γ.nktNPos t = t * G * Kc * 3 * nktW` | `t, Kc` (instance) times the (L,nc)-constant `3 * L.nb * nktW` | SLOT 0 (prologue: `t * Kc * cW`, `cW := 3 * L.nb * Γ.nktW` a literal) |
| `Wn` (Wb6/Nb6/NxW/NxB/TlTT?) | `Wb6Body K Wn`, `Nb6Body`, `NxWbE`, `NxB` `c Wn` | `Γ.nktW` | (L, nc) | **EMB** (CORRECTS TD4 rows 39: `Wn` is the bit stride `nktW`, NOT header `nW = 3 nB`; `hN : N ≤ nW * Wn`) |
| `nG` (`TlSgB`, `TlTT`, `sig.nG`) | SIG/TT | `sr2lnklG ent = L.nb` | (L) | **EMB** (slot 5 NOT USED; TBI2 `hnG : pl.sig.nG = sr2lnklG ent`) |
| `DD` | `TlSgGE` | `Γ.nktW * 3 * Kc` | `Kc` (instance) | SLOT 24 (prologue `Wc * 3 * Kc`, `Wc = nktW` literal) |
| `pIn` | `TlTTE`, `tt.pIn` | `0` | none | **EMB** (slot 12 NOT USED; `sr2lnkiLab` has `pIn = 0`) |
| `pOut` | `TlTTE`, `tt.pOut` | `L.np - 1` | (L) | **EMB** (slot 13 NOT USED). **BUG in TD5a: it sets `pOut = nP - 1` with `nP` the csr count; the lab (TBI1 doc, SZ8e `(L.np - 1)`) is `L.np - 1`.** |
| `nP` (`TlEnB .c nP`, `Hd(Sr)` word) | ENM, Sr | csr count `nP` (`j / nP`) | instance | SLOT 29 |
| `nJ` (`TlEnB .c nJ`; `st.nJ`) | ENM, ST(st) | `numJ` | instance | SLOT 15 |
| `nI` | `TlNlE`, `TlItE` (`.c nI`) | `numI` | instance | SLOT 4 |
| `Cb` | `TlNlE`, `TlTTE` `.c Cb` | column base `h.Cb` | layout | **HDR 27** (`.v (3+SlCb)`) |
| `Ow` | `TlTTE` `.c Ow` | `h.O` = OW base | layout | **HDR 11** |
| `Cr, Cj, Oj, Sb, JB, SG` | `TlTTE` | `ChACR`, `ChACJ`, OJ, `sbA`, JOF, `sig.A` | layout | SLOT 6, 7, 8, 9, 10, 11 |
| `Tt` (st), `nJ` (st) | `TlSTE` (stage `st`) | `T_TAB` (csr arg), `numJ` | csr | SLOT 14, 15 |
| `Tt` (ox) | `TlSTE` (stage `ox`) | `E_OFF` (csr arg) | csr | **SLOT 41 `TtOx`** (NEW; `ox` is a second `TlSTE` instance, TM1 `oxPr`) |
| `nJ` (ox) | `TlSTE` (stage `ox`) | `numR + 1` | csr | **SLOT 42 `nJOx`** (NEW) |
| `Src` (ei, ed, ph, lo, lv') | `TlCpE`, `TlCzE` | `E_I, E_D, PH, L_OFF, L_VAL` | csr / writer arg | SLOT 16..20 |
| `nC` (ph, lo, lv') | `TlCzE` | `cZ, numR numJ + 1, csr.lOff (numR numJ)` | csr | SLOT 21, 22, 23 |
| `c` of `ps` stages: `psST.c` | `TS.ps` (`.mul (.v 2) (.c c)`) | `nI` | instance | SLOT 25 `PSc` (TD4) |
| `c` of `psEI` | `TS.ps` | `csr.eOff numR` (`EI`/`ED` capacity) | csr cell | **SLOT 43 `PScEI`** (NEW; TM1 has SIX/seven separate PS stages `psEI psPH psLO psLV psST psOX psID`, TD4 had one slot) |
| `c` of `psPH` | `TS.ps` | `cZ + 1` | `PA * numR` | **SLOT 44 `PScPH`** (NEW) |
| `c` of `psLO` | `TS.ps` | `numR * numJ + 3` | csr counts | **SLOT 45 `PScLO`** (NEW) |
| `c` of `psLV` | `TS.ps` | `nCLV = csr.lOff (numR numJ)` | csr cell | **SLOT 46 `PScLV`** (NEW) |
| `c` of `psOX`, `psID` | `TS.ps` | `1` (TM1 `hOX1 hID1`) | none | **EMB** |
| `hl` of `TS.ps` | `KPhE 0 hl` | header length of the PS block | structure | EMB |
| `VOF, RCL, PH` | `TlItE2/E3` | tail regions `itm.VOF/RCL/PH` | layout | SLOT 26, 27, 28 |
| `EGL ERW ENM ECL` | `TS.ed` bodies read them via `sE` (`PfRd`), and word of `Hd(Sr)` | bases of the four per-edge tables (`pl.eg.A .. pl.ec.A`) | layout | **SLOT 47, 48, 49, 50** (NEW; needed as header words of `Hd(Sr)`) |
| `srA` | `Hd(Et)`, `Hd(Gs)` word | sorted table base | layout | **SLOT 51** (NEW) |
| `R0` | `Hd(Et)` | RPB base | layout | **SLOT 52** (NEW) |
| `gsA` | `Hd(Gs)` | Gs base | layout | **SLOT 53** (NEW) |
| `nLm` | `Hd(Et)`, `Hd(Gs)` | `nI` (TD6a: `nLm = nI`) | instance | SLOT 4 (no new slot) |
| `cZ` | `Hd(Et)` | `PA * numR` | instance | SLOT 21 (`nCPH`) |
| `DUMJ` | `Hd(Et)` | `numR * numJ + 1` | csr | SLOT 22 (`nCLO`, same value) |
| `nE` | `Hd(Gs)`, (also `nE` header) | `\|edges\|` | Ed cell | SLOT 1 |
| `EDG POOL DWE nW numR CR CJ SB` | `Hd(Sr)` words | | | HDR 22, 23, 24, 12, 34 (`SlnR`); SLOT 6, 7, 9 (`Cr Cj Sb`) |
| `mo sW sE sPl sFR` of `AsQFB` | DWE body | slot INDICES, `mo` = `sr2lnkrmM L.nb` | structure | EMB |
| `Λ.lP lt lK kOff G` | all radix bodies | `(7,8,9, mo+32, L.nb)` | (L) | EMB |
| `Dm Wm Rm wm`, `ks`, `dg` | proof-side bounds | | | not in bodies |
| masks `eT eE eP eR eT' eE' eP'` (`NxQB`, `NxMb`..) | Fx bodies | built from `FT FA Λ HY WM0 WM1 WE0 WE1 Tab Meta` + structural numerals (`0..6, 8, 9`) | (L, nc) | EMB (no instance `.c`) |
| structural numerals in `TlSr/Et/Gs/Ed` bodies (`8, 9, 14, 17..`) | | | | EMB |
| stage CALL arguments `A n H PB hv`, sort args `[m,8,a,ws]`, `aRep aB aBe` | writer | | runtime | ARG (TD2 locals; `n` of a stage that equals one of the above counts is the same local) |

New slots: `41 TtOx, 42 nJOx, 43 PScEI, 44 PScPH, 45 PScLO, 46 PScLV, 47 EGL, 48 ERW, 49 ENM, 50 ECL, 51 srA, 52 R0, 53 gsA`. Now `M = 54 ≤ 64`.
Slots now NOT USED (embed instead, or free): `5 nG, 12 pIn, 13 pOut, 30..36 (tables), 38 HDB, 39, 40`. (Slots 5, 12, 13 may still be filled with the literal for convenience; bodies must not read them.)
Slot index map for the header words: header word of extra slot `i` is `35 + i`.

## 3. The ONE runtime table: `Lam` (slot 37 `LamB`)
* **Memory layout:** `μ (LamB + x) = lamOf x`, `x < nTg` (`nTg = Z.nTag t`, header slot `nTg`... length `nTg`), `lamOf x = sr2lnkrtEdEnLamOf Γ t Y x`.
  `LamB` is a tail-region base (bump allocation, after `ChAE`; length `nTg`, so it is one more entry of `sr2lnkrtTuTLSlots`; TD5 assigns the address).
* **Body change:** `sr2lnkrtTuChBrtE` (ChB1) -> `sr2lnkrtTuAsTD4bRtE` (this file): `.tab Lam (.v lx)` becomes `.ld (.add (.v (3 + 35 + 37)) (.v lx))`; rule **`sr2lnkrtTuAsTD4b_rt`**
  (value `b * y + (1 - b) * lamx`, with `ν (LamB + x) = lamx`), time CONSTANT `400` (the old `sr2lnkrtTuChBrtT Lam = 280 + 15 (Lam.length + 1)` disappears; `hLam hLen hLamT` are replaced by `lamx ≤ W`). The rule lemmas `ChB9/ChBFront/TP1g/TP1i/TL5b/TLC1` that carry `Lam : List ℕ` take instead the cell fact `∀ x < nTg, μ (LamB + x) = lamx x`.
* **Prologue stage that fills it** (`s3 LayK (BqE LayK e)`, an ordinary `Bq` table stage, exactly like `TlCp`/`TlST`): `e = sr2lnkrtEdTtLE FT FA Λ' ℓ lx`, the tag word of tag index `x = r` (the `r`-level `6 + K` of the Bq env), with the proved rule
  `Sr2lnkrexG.sr2lnkrtEdTt_lam` (EdTt) and bridge `sr2lnkrtEdTt_lam_eq` to `lamOf`. `Λ'` = the radix layout adapted to the Bq env (as `sr2lnkrtTuChADwΛ Λ (ℓ0+5)` does for DWE). Table length `n = nTg`, `m = 1`, `dv = 1`.
  Time `<= nTg * (sr2lnkrtEdTtLT .. + 300) + const` = `nTg * polylog`; `nTg ≤ M` is already inside the layout bound `hbig2 (2 nTg ≤ M)` and the front-chain budget (tables of size `nT`, `nB`, `nTg` are the same order), so NO instance-independent constant is claimed: it is `O(nTg (log N + 1)^2)`, the same class as the `ID`/`NL`/`IB` stages (`n * (const + polylog)`).
  Position in the writer: after `PS/NL` (needs only the header; any time before the `RCL` B-stage, i.e. before `sr2lnkrtTuAsHBBody`); uses `nTg` and `t Kc ks` from the header/param block only.
* **`sr2lnkrtTuAsTD4b_tab_read`** (below): from the stage post `∀ i < n, μ (B + i) = f i` to `μ (B + i) = (((List.range n).map f).getD i 0 : ℕ)`, the list form used wherever a `List ℕ` view of the table is wanted.

## 4. Message to TD5 (prologue) / TDL
* Values to put in the slots: see §2; new slot sources: `41 = E_OFF` (csr arg), `42 = numR + 1`, `43 = M[E_OFF + numR]` (`heOff_mem`), `44 = cZ + 1`, `45 = numR*numJ + 3`, `46 = M[L_OFF + numR*numJ]`, `47..50 = eg/er/en/ec .A`, `51 = srA`, `52 = R0`, `53 = gsA`, `37 = LamB` (new tail region, length `nTg`).
* `nG`, `Wn`, `nktW`, `pIn = 0`, `pOut = L.np - 1`, `3 L.nb nktW` are LITERALS of `(L, nc)` in the prologue `set`s (`.c` in the writer body is fine: the body may depend on `L nc`).
* The three Hd stages keep their procedure shape (`f2`), but their expression is `sr2lnkrtTuAsTD4bHdE 0 words` and their `H` argument is the header base `B0` (NOT a fresh address): `sr2lake3sStArgs A len B0 PB []`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

abbrev sr2lnkrtTuAsTD4b_TtOx : ℕ := 41
abbrev sr2lnkrtTuAsTD4b_nJOx : ℕ := 42
abbrev sr2lnkrtTuAsTD4b_PScEI : ℕ := 43
abbrev sr2lnkrtTuAsTD4b_PScPH : ℕ := 44
abbrev sr2lnkrtTuAsTD4b_PScLO : ℕ := 45
abbrev sr2lnkrtTuAsTD4b_PScLV : ℕ := 46
abbrev sr2lnkrtTuAsTD4b_EGL : ℕ := 47
abbrev sr2lnkrtTuAsTD4b_ERW : ℕ := 48
abbrev sr2lnkrtTuAsTD4b_ENM : ℕ := 49
abbrev sr2lnkrtTuAsTD4b_ECL : ℕ := 50
abbrev sr2lnkrtTuAsTD4b_srA : ℕ := 51
abbrev sr2lnkrtTuAsTD4b_R0 : ℕ := 52
abbrev sr2lnkrtTuAsTD4b_gsA : ℕ := 53

/-- Number of used extra slots after this file (indices `< 54`). -/
abbrev sr2lnkrtTuAsTD4b_M : ℕ := 54


/-- Header word index of extra slot `i` (word `35 + i` of the header stored at `B0`). -/
abbrev sr2lnkrtTuAsTD4bW (i : ℕ) : ℕ := sr2lnkrtTuSlEx i

def sr2lnkrtTuAsTD4bHdSrW : List ℕ :=
  [sr2lnkrtTuSlEDGE, sr2lnkrtTuSlPOOL, sr2lnkrtTuSlDWE, sr2lnkrtTuSlnW, sr2lnkrtTuAsTD4bW 47, sr2lnkrtTuAsTD4bW 48,
    sr2lnkrtTuAsTD4bW 49, sr2lnkrtTuAsTD4bW 50, sr2lnkrtTuAsTD4bW 6, sr2lnkrtTuAsTD4bW 7, sr2lnkrtTuAsTD4bW 9,
    sr2lnkrtTuSlnR, sr2lnkrtTuAsTD4bW 15, sr2lnkrtTuAsTD4bW 29]

def sr2lnkrtTuAsTD4bHdEtW : List ℕ :=
  [sr2lnkrtTuAsTD4bW 51, sr2lnkrtTuAsTD4bW 52, sr2lnkrtTuAsTD4bW 4, sr2lnkrtTuAsTD4bW 21, sr2lnkrtTuAsTD4bW 22]

def sr2lnkrtTuAsTD4bHdGsW : List ℕ :=
  [sr2lnkrtTuAsTD4bW 51, sr2lnkrtTuAsTD4bW 53, sr2lnkrtTuAsTD4bW 4, sr2lnkrtTuAsTD4bW 1]

/-- **The uniform header-store selector**: `HdE k [w_0, ..]` is `M[H + w_{i-k}]` at `i = v 2` (`H = v 0`). -/
def sr2lnkrtTuAsTD4bHdE : ℕ → List ℕ → Sr2lnkrexE
  | _, [] => .c 0
  | k, w :: l => .eq (.v 2) (.c k) (.ld (.add (.v 0) (.c w))) (sr2lnkrtTuAsTD4bHdE (k + 1) l)

def sr2lnkrtTuAsTD4bHdT (l : List ℕ) : ℕ := 160 * l.length + 20


def sr2lnkrtTuAsTD4bRtE (lMT lnI lκ lf lb lx : ℕ) : Sr2lnkrexE :=
  .add (.mul (.v lb) (.ld (.add (.v lMT) (.add (.mul (.v lκ) (.v lnI)) (.v lf)))))
    (.mul (.sub (.c 1) (.v lb)) (.ld (.add (sr2lnkrtTuAsTD4V 37) (.v lx))))

/-- The two absolute addresses occur in different loads. Use their
maximum so translating the memory layout only adds the base once. -/
theorem sr2lnkrtTuAsTD4b_rt {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
    {lMX lnI lκ lf lb lx MX nI κ f b x y LB lamx M : ℕ}
    (vMX : lMX < env.length ∧ env.getD lMX 0 = MX) (vnI : lnI < env.length ∧ env.getD lnI 0 = nI)
    (vκ : lκ < env.length ∧ env.getD lκ 0 = κ) (vf : lf < env.length ∧ env.getD lf 0 = f)
    (vb : lb < env.length ∧ env.getD lb 0 = b) (vx : lx < env.length ∧ env.getD lx 0 = x)
    (vL : 3 + sr2lnkrtTuSlEx 37 < env.length ∧ env.getD (3 + sr2lnkrtTuSlEx 37) 0 = LB)
    (hS : MX + (κ * nI + f) < S) (hout : MX + (κ * nI + f) < PB ∨ PB + D ≤ MX + (κ * nI + f))
    (hy : ν (MX + (κ * nI + f)) = y)
    (hSL : LB + x < S) (houtL : LB + x < PB ∨ PB + D ≤ LB + x) (hyL : ν (LB + x) = lamx)
    (hb1 : b ≤ 1) (hMW : (M : ℤ) ≤ W)
    (hM : max LB MX + (κ * nI + f) + y + lamx + x + κ + f + nI + b + 5 ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuAsTD4bRtE lMX lnI lκ lf lb lx) env
      (b * y + (1 - b) * lamx) 400 := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have g1 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vb.1 vb.2 (hWn _ (by omega))
  have g2 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vκ.1 vκ.2 (hWn _ (by omega))
  have g3 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vnI.1 vnI.2 (hWn _ (by omega))
  have g4 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vf.1 vf.2 (hWn _ (by omega))
  have g5 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vMX.1 vMX.2 (hWn _ (by omega))
  have g6 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vx.1 vx.2 (hWn _ (by omega))
  have gL := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vL.1 vL.2 (hWn _ (by omega))
  have g7 := mul g2 g3 (hWn _ (by omega))
  have g8 := add g7 g4 (hWn _ (by omega))
  have g9 := add g5 g8 (hWn _ (by omega))
  have g10 := ldv g9 hS hout hy (hWn _ (by omega))
  have hby : b * y ≤ y := by interval_cases b <;> simp
  have hbx : (1 - b) * lamx ≤ lamx := by interval_cases b <;> simp
  have g11 := mul g1 g10 (hWn (b * y) (by omega))
  have g12 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := 1) (hWn 1 (by omega))
  have g13 := sub g12 g1
  have gA := add gL g6 (hWn _ (by omega))
  have g6' := ldv gA hSL houtL hyL (hWn _ (by omega))
  have g14 := mul g13 g6' (hWn ((1 - b) * lamx) (by omega))
  have g15 := add g11 g14 (hWn _ (by omega))
  exact g15.mono (by omega)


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
# Nested kind RAM, wTups tail: the header store from the memory header (`ModSr2LayNestedKindRamTuTlHdS`)

Prefix `sr2lnkrtTuTlHdS`. Agent GA, runtime-constants refactor. The `hd` list stages (`hdSr hdEt hdGs`) no longer carry the instance words as `.c`:
the stage expression is `sr2lnkrtTuAsTD4bHdE 0 ws` (`AsTD4b`): at `i = v 2` it reads the header word `M[H + w_i]` (`H = v 0`, the base `B0` of the header stored by
the first stage), `ws` = a LIST OF HEADER WORD INDICES (`sr2lnkrtTuAsTD4bHdSrW/EtW/GsW`, program constants).
* `sr2lnkrtTuTlHdS_G`: the corrected selector rule (`AsTD4b.sr2lnkrtTuAsTD4bHdE_G` assumes `∀ w : ℕ, H + w ≤ W`, which no finite `W` satisfies; here the bound is only for `w ∈ ws`);
* **`sr2lnkrtTuTlHdS_meets`**: the stage `Meets lim P p d [A, ws.length, H, PB] μ (XfT ws.length (HdT ws))` with post `μ' (A+i) = (ws.map val).getD i 0` (`val w` = the memory word `μ (H + w)`),
  frame outside `[A, A + ws.length)` below `PB` (`XzO`). Hypothesis `hmem`: each read header word is readable, below `PB`, outside the destination, equal to `val w`, and `≤ word`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The selector rule** (`HdE_G` with the bound only for the read words). -/
theorem sr2lnkrtTuTlHdS_G {W : ℤ} {S PB D H : ℕ} {ν : ℕ → ℤ} {env : List ℕ} (hv : 2 < env.length)
    (hH : env.getD 0 0 = H) (hH0 : (H : ℤ) ≤ W) (ws : List ℕ) (val : ℕ → ℕ)
    (hHW : ∀ w ∈ ws, ((H + w : ℕ) : ℤ) ≤ W)
    (hmem : ∀ w ∈ ws, H + w < S ∧ (H + w < PB ∨ PB + D ≤ H + w) ∧ ν (H + w) = val w ∧ (val w : ℤ) ≤ W)
    (i : ℕ) (hi : env.getD 2 0 = i) (hiW : (i : ℤ) ≤ W) :
    ∀ k, k ≤ i → ((k + ws.length : ℕ) : ℤ) ≤ W →
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuAsTD4bHdE k ws) env ((ws.map val).getD (i - k) 0)
      (sr2lnkrtTuAsTD4bHdT ws) := by
  induction ws with
  | nil =>
    intro k hki hkW
    simp only [sr2lnkrtTuAsTD4bHdE, List.map_nil, List.getD_nil]
    exact (Sr2lnkrexG.c (by simp at hkW ⊢; omega)).mono (by simp [sr2lnkrtTuAsTD4bHdT])
  | cons a l ih =>
    intro k hki hkW
    simp only [sr2lnkrtTuAsTD4bHdE]
    have hma := hmem a (by simp)
    have gv : Sr2lnkrexG W S PB D ν (.v 2) env i 15 := Sr2lnkrexG.vat hv hi hiW
    have gk : Sr2lnkrexG W S PB D ν (.c k) env k 10 := Sr2lnkrexG.c (by simp at hkW; omega)
    have g0 : Sr2lnkrexG W S PB D ν (.v 0) env H 15 := Sr2lnkrexG.vat (by omega) hH hH0
    have gw : Sr2lnkrexG W S PB D ν (.c a) env a 10 := Sr2lnkrexG.c (by
      have := hHW a (by simp); have h2 : (a : ℤ) ≤ ((H + a : ℕ) : ℤ) := by push_cast; omega
      omega)
    have gs := Sr2lnkrexG.add g0 gw (hHW a (by simp))
    have ga := Sr2lnkrexG.ldv gs hma.1 hma.2.1 hma.2.2.1 hma.2.2.2
    have ihl := ih (fun x hx => hHW x (List.mem_cons_of_mem _ hx)) (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
    by_cases hki' : k = i
    · subst hki'
      have := Sr2lnkrexG.eq (q := sr2lnkrtTuAsTD4bHdE (k + 1) l) gv gk (vp := val a)
        (vq := ((l.map val).getD (k - (k + 1)) 0)) (tp := 100) (tq := sr2lnkrtTuAsTD4bHdT l)
        (fun _ => ga.mono (by omega)) (fun h => absurd rfl h)
      simp only [if_true, Nat.sub_self, List.map_cons, List.getD_cons_zero] at this ⊢
      refine this.mono ?_
      unfold sr2lnkrtTuAsTD4bHdT; simp; omega
    · have hk1 : k + 1 ≤ i := by omega
      have ih'' := ihl (k + 1) hk1 (by simp at hkW ⊢; omega)
      have := Sr2lnkrexG.eq (p := .ld (.add (.v 0) (.c a))) gv gk (vp := val a)
        (vq := ((l.map val).getD (i - (k + 1)) 0)) (tp := 100)
        (tq := sr2lnkrtTuAsTD4bHdT l) (fun h => absurd h.symm hki') (fun _ => ih'')
      have e : i - k = (i - (k + 1)) + 1 := by omega
      rw [if_neg (Ne.symm hki')] at this
      rw [e, List.map_cons, List.getD_cons_succ]
      refine this.mono ?_
      unfold sr2lnkrtTuAsTD4bHdT; simp; omega

set_option maxHeartbeats 2000000 in
/-- **The header store from the memory header**: writes `val` of the words `ws` at `[A, A + ws.length)`. -/
theorem sr2lnkrtTuTlHdS_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog D : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q)) (ws : List ℕ) (val : ℕ → ℕ)
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuAsTD4bHdE 0 ws)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A H PB : ℕ}
    (hAO : A + ws.length ≤ PB ∨ PB + D ≤ A) (hAS : A + ws.length ≤ lim.space)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuAsTD4bHdE 0 ws) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hdp : d + 1 < lim.depth)
    (hH0 : (H : ℤ) ≤ lim.word) (hHW : ∀ w ∈ ws, ((H + w : ℕ) : ℤ) ≤ lim.word)
    (hmem : ∀ w ∈ ws, H + w < lim.space ∧ H + w < PB ∧ (H + w < A ∨ A + ws.length ≤ H + w) ∧
      μ (H + w) = val w ∧ (val w : ℤ) ≤ lim.word) :
    Meets lim P p d [(A : ℤ), (ws.length : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lnkrtTuXfT ws.length (sr2lnkrtTuAsTD4bHdT ws)) fun r μ' =>
      r = 0 ∧ (∀ i < ws.length, μ' (A + i) = (((ws.map val).getD i 0 : ℕ) : ℤ)) ∧
        ∀ x, sr2lnkrtTuXzO PB D x → (x < A ∨ A + ws.length ≤ x) → μ' x = μ x := by
  refine sr2lnkrtTuXz_meets hp hq hdiv hpow hlog (fun i => (ws.map val).getD i 0) hAO hAS hD hsp hsw hdp ?_
  intro i hi ν hw hfr
  have hiW : (i : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show i ≤ lim.space by omega)) hsw
  have hmem' : ∀ w ∈ ws, H + w < lim.space ∧ (H + w < PB ∨ PB + D ≤ H + w) ∧ ν (H + w) = val w ∧
      (val w : ℤ) ≤ lim.word := by
    intro w hwm
    obtain ⟨m1, m2, m3, m4, m5⟩ := hmem w hwm
    refine ⟨m1, Or.inl m2, ?_, m5⟩
    rw [hfr (H + w) (by unfold sr2lnkrtTuXzO; omega) (by omega), m4]
  have := sr2lnkrtTuTlHdS_G (W := lim.word) (S := lim.space) (PB := PB) (D := D) (H := H) (ν := ν)
    (env := [H, PB, i]) (by simp) (by simp) hH0 ws val hHW hmem' i (by simp) hiW 0 (by omega) (by
      have : ws.length ≤ lim.space := by omega
      simpa using le_trans (by exact_mod_cast this) hsw)
  simpa using this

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
# Nested kind RAM, wTups package: the header-store stages `Hd` (writer shape) (`ModSr2LayNestedKindRamTuAsNU4f`)

Prefix `sr2lnkrtTuAsNU4`. Agent NU4. `sr2lnkrtTuAsNU4_hdS`: the stage `AsHTS.hd ws` = procedure `FillBody q`, `q = Body 3 1 .. (AsTD4bHdE 0 ws)`, called with `[A, ws.length, B0, PB]`,
reads `M[B0 + w]` (`w ∈ ws`, `8 ≤ w < LayK`) and stores `Hvf h 0 0 0 w` at `A + i`. Stage record
`sr2lnkrtTuAsNU4HdRec B0 p A ws h = ⟨p, A, ws.length, B0, [], fun i => (ws.map (Hvf h 0 0 0)).getD i 0, XfT ws.length (AsTD4bHdT ws)⟩`.
The result is `Sr2lnkrtTuNU4Stuff (Hdr h B0)`, the per-stage content of `Sr2lnkrtTuNU4C_ok` (`sr2lnkrtTuAsNU4_ok_cons`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

def sr2lnkrtTuAsNU4HdRec (h : Sr2lnkrtTuHv) (B0 p A : ℕ) (ws : List ℕ) : Sr2lnkrtTuChAStg :=
  ⟨p, A, ws.length, B0, [], fun i => (ws.map (sr2lnkrtTuHvf h 0 0 0)).getD i 0,
    sr2lnkrtTuXfT ws.length (sr2lnkrtTuAsTD4bHdT ws)⟩

/-- The content of one stage of `NU4C_ok` (everything but the recursion). -/
def Sr2lnkrtTuNU4Stuff (I : (ℕ → ℤ) → Prop) (lim : Limits) (P : Program) (d PB D B0 E : ℕ) (μ0 : ℕ → ℤ)
    (s : Sr2lnkrtTuChAStg) (done : List Sr2lnkrtTuChATab) : Prop :=
  (∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done → I μ →
      Meets lim P s.p (d + 1) (sr2lake3sStArgs s.A s.n s.H PB s.hv) μ s.T
        (sr2lnkrtTuKPost PB D s.A s.n s.H s.hv s.val μ)) ∧
    (∀ μ μ' r, Sr2lnkrtTuExt PB D B0 E μ0 μ → I μ → sr2lnkrtTuKPost PB D s.A s.n s.H s.hv s.val μ r μ' → I μ') ∧
    Sr2lnkrtTuChASeqOk lim.word (sr2lake3sStArgs s.A s.n s.H PB s.hv) ∧
    (B0 ≤ s.A ∧ s.A + s.n ≤ E) ∧ (B0 ≤ s.H ∧ s.H + s.hv.length ≤ E) ∧
    (∀ t ∈ done, Sr2lnkrtTuChACDisj PB D s t)

theorem sr2lnkrtTuAsNU4_ok_cons {I : (ℕ → ℤ) → Prop} {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {s : Sr2lnkrtTuChAStg} {done : List Sr2lnkrtTuChATab} {L : List Sr2lnkrtTuChAStg}
    (h1 : Sr2lnkrtTuNU4Stuff I lim P d PB D B0 E μ0 s done)
    (h2 : Sr2lnkrtTuNU4C_ok I lim P d PB D B0 E μ0 L (sr2lnkrtTuChACTab s :: done)) :
    Sr2lnkrtTuNU4C_ok I lim P d PB D B0 E μ0 (s :: L) done :=
  ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2, h2⟩

/-- Lift an old `Stuff` of a header-keeping stage. -/
theorem sr2lnkrtTuAsNU4_stuff_of {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ} {h : Sr2lnkrtTuHv}
    {s : Sr2lnkrtTuChAStg} {done : List Sr2lnkrtTuChATab} (hE : E ≤ PB) (hv : Sr2lnkrtTuNU4HvOk h B0 s)
    (St : Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 s done) :
    Sr2lnkrtTuNU4Stuff (Sr2lnkrtTuNU4Hdr h B0) lim P d PB D B0 E μ0 s done :=
  ⟨fun μ hx hh _ => St.1 μ hx hh, fun _ _ _ _ hI hP => sr2lnkrtTuAsNU4_pres hv St.2.2.1.2 hE hI hP,
    St.2.1, St.2.2.1, St.2.2.2.1, St.2.2.2.2⟩

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAsNU4_hdS {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}
    {μ0 : ℕ → ℤ} {p q iDiv iPow iLog A : ℕ} {ws : List ℕ} {done : List Sr2lnkrtTuChATab}
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb)
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuAsTD4bHdE 0 ws)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body) (hlog : P[iLog]? = some srLog2Body)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuAsTD4bHdE 0 ws) ≤ D)
    (hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + ws.length ≤ E)
    (hws : ∀ w ∈ ws, 8 ≤ w ∧ w < sr2lnkrtTuLayK)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + ws.length ≤ t.1)) :
    Sr2lnkrtTuNU4Stuff (Sr2lnkrtTuNU4Hdr h B0) lim P d PB D B0 E μ0 (sr2lnkrtTuAsNU4HdRec h B0 p A ws) done := by
  have hE := G.hEPB
  have hsp := G.hsp
  have hW := G.hW
  have hd3 := G.hd
  obtain ⟨hs1, hs2, hs3, hs4⟩ := sr2lnkrtTuAsG2_nil (done := done) (val := fun i => (ws.map (sr2lnkrtTuHvf h 0 0 0)).getD i 0)
    (p := p) (T := sr2lnkrtTuXfT ws.length (sr2lnkrtTuAsTD4bHdT ws)) hE hsp G.sw ⟨by omega, hAr.2⟩ hdone
  refine ⟨fun μ hx hh hI => ?_, fun _ _ r _ hI hP => ?_, hs1, hs2, hs3, hs4⟩
  · have hB0 : (B0 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : B0 ≤ lim.space)) G.sw
    have := sr2lnkrtTuTlHdS_meets (lim := lim) (P := P) (p := p) (d := d + 1) (q := q) (iDiv := iDiv) (iPow := iPow)
      (iLog := iLog) (D := D) hp ws (sr2lnkrtTuHvf h 0 0 0) hq hdiv hpow hlog (μ := μ) (A := A) (H := B0) (PB := PB)
      (Or.inl (by omega)) (by omega) hD hsp G.sw (by omega) hB0
      (fun w hw => by
        obtain ⟨a1, a2⟩ := hws w hw
        have : B0 + w ≤ lim.space := by omega
        exact le_trans (by exact_mod_cast this) G.sw)
      (fun w hw => by
        obtain ⟨a1, a2⟩ := hws w hw
        refine ⟨by omega, by omega, Or.inl (by omega), hI w a1 a2, ?_⟩
        have := G.hHv w (by omega) a2
        have h2 : ((sr2lnkrtTuHvf h 0 0 0 w : ℕ) : ℤ) ≤ ((lim.space + 4000 * Zb : ℕ) : ℤ) := by exact_mod_cast this
        exact le_trans h2 hW)
    show Meets lim P p (d + 1) (sr2lake3sStArgs A ws.length B0 PB []) μ _ _
    rw [sr2lnkrtTuAsG2_nil_args]
    refine Meets.mono this le_rfl ?_
    rintro r μ' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by simp [sr2lnkrtTuAsNU4HdRec], fun x hx1 _ hx2 => h3 x hx1 hx2⟩
  · refine sr2lnkrtTuAsNU4_pres (s := sr2lnkrtTuAsNU4HdRec h B0 p A ws) ⟨hAr.1, Or.inl ⟨rfl, Or.inl (by simp [sr2lnkrtTuAsNU4HdRec])⟩⟩ hAr.2 hE hI hP

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: the `hdEt`/`hdGs` fields in the writer shape (`ModSr2LayNestedKindRamTuAsNU4g`)

Prefix `sr2lnkrtTuAsNU4`. Agent NU4.
* `Sr2lnkrtTuNU4Hd P D B0 E p A ws` : replaces `Sr2lnkrtTuTLHd` for the Hd stages (`Pr : TLPrF P D p (AsTD4bHdE 0 ws)`, `hAr`, `hws`).
* `sr2lnkrtTuAsNU4_hdEtW / _hdGsW` : the field from the layout slot (`s27`/`s29`), `Pr` (from `sr2lnkrtTuAsNU4_prF` with `e := AsTD4bHdE 0 HdEtW/HdGsW`), `HdEtW HdGsW` literal.
* `sr2lnkrtTuAsNU4_hdEt_val / _hdGs_val` : the stored words equal the old tables `AsTLHdEt pl` / `AsTLHdGs pl` as functions, from the header ties
  `h.ex 51 = pl.srA, h.ex 52 = pl.R0, h.ex 4 = pl.nLm, h.ex 21 = pl.cZ, h.ex 22 = pl.DUMJ` (Et) and `h.ex 51 = pl.srA, h.ex 53 = pl.gsA, h.ex 4 = pl.nLm, h.ex 1 = pl.nE` (Gs).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsNU4_rng' {numR numJ nPv : ℕ} {h : Sr2lnkrtTuHv} {pl : Sr2lnkrtTuTLPl numR numJ nPv} {B0 E : ℕ}
    (hl : Sr2lnkrtTuTLLay h B0 E pl) {a : ℕ × ℕ} {i : ℕ} (ha : (sr2lnkrtTuTLSlots h pl)[i]? = some a) :
    B0 + sr2lnkrtTuLayK ≤ a.1 ∧ a.1 + a.2 ≤ E :=
  hl.2 a (List.mem_of_getElem? ha)

structure Sr2lnkrtTuNU4Hd (P : Program) (D B0 E p A : ℕ) (ws : List ℕ) : Prop where
  Pr : Sr2lnkrtTuTLPrF P D p (sr2lnkrtTuAsTD4bHdE 0 ws)
  hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + ws.length ≤ E
  hws : ∀ w ∈ ws, 8 ≤ w ∧ w < sr2lnkrtTuLayK

theorem sr2lnkrtTuAsNU4_HdEtW_ok : ∀ w ∈ sr2lnkrtTuAsTD4bHdEtW, 8 ≤ w ∧ w < sr2lnkrtTuLayK := by
  decide +kernel

theorem sr2lnkrtTuAsNU4_HdGsW_ok : ∀ w ∈ sr2lnkrtTuAsTD4bHdGsW, 8 ≤ w ∧ w < sr2lnkrtTuLayK := by
  decide +kernel

section

variable {numR numJ nPv : ℕ} {P : Program} {h : Sr2lnkrtTuHv} {D B0 E : ℕ} {pl : Sr2lnkrtTuTLPl numR numJ nPv}

theorem sr2lnkrtTuAsNU4_hdEtW (hl : Sr2lnkrtTuTLLay h B0 E pl)
    (Pr : Sr2lnkrtTuTLPrF P D pl.hdEt.p (sr2lnkrtTuAsTD4bHdE 0 sr2lnkrtTuAsTD4bHdEtW)) :
    Sr2lnkrtTuNU4Hd P D B0 E pl.hdEt.p pl.hdEt.A sr2lnkrtTuAsTD4bHdEtW :=
  ⟨Pr, by simpa [sr2lnkrtTuAsTD4bHdEtW] using sr2lnkrtTuAsNU4_rng' hl (rfl : (sr2lnkrtTuTLSlots h pl)[27]? = some (pl.hdEt.A, 5)),
    sr2lnkrtTuAsNU4_HdEtW_ok⟩

theorem sr2lnkrtTuAsNU4_hdGsW (hl : Sr2lnkrtTuTLLay h B0 E pl)
    (Pr : Sr2lnkrtTuTLPrF P D pl.hdGs.p (sr2lnkrtTuAsTD4bHdE 0 sr2lnkrtTuAsTD4bHdGsW)) :
    Sr2lnkrtTuNU4Hd P D B0 E pl.hdGs.p pl.hdGs.A sr2lnkrtTuAsTD4bHdGsW :=
  ⟨Pr, by simpa [sr2lnkrtTuAsTD4bHdGsW] using sr2lnkrtTuAsNU4_rng' hl (rfl : (sr2lnkrtTuTLSlots h pl)[29]? = some (pl.hdGs.A, 4)),
    sr2lnkrtTuAsNU4_HdGsW_ok⟩



theorem sr2lnkrtTuAsNU4_hdRec_eq (h : Sr2lnkrtTuHv) (B0 p A : ℕ) (ws hd : List ℕ)
    (hv : ws.map (sr2lnkrtTuHvf h 0 0 0) = hd) :
    sr2lnkrtTuAsTLRhd B0 p A hd = sr2lnkrtTuAsNU4HdRec h B0 p A ws := by
  subst hv
  simp [sr2lnkrtTuAsTLRhd, sr2lnkrtTuAsNU4HdRec, sr2lnkrtTuAsTD4bHdT]

/-- The Hd stage from the package structure. -/
theorem sr2lnkrtTuAsNU4_hdS' {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}
    {μ0 : ℕ → ℤ} {p A : ℕ} {ws : List ℕ} {done : List Sr2lnkrtTuChATab}
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) (N : Sr2lnkrtTuNU4Hd P D B0 E p A ws)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + ws.length ≤ t.1)) :
    Sr2lnkrtTuNU4Stuff (Sr2lnkrtTuNU4Hdr h B0) lim P d PB D B0 E μ0 (sr2lnkrtTuAsNU4HdRec h B0 p A ws) done := by
  obtain ⟨q, iDiv, iPow, iLog, hp, hq, hdiv, hpow, hlog, hD⟩ := N.Pr
  exact sr2lnkrtTuAsNU4_hdS G hp hq hdiv hpow hlog hD N.hAr N.hws hdone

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
# Nested kind RAM, wTups package: the sort stage with the header invariant (`ModSr2LayNestedKindRamTuAsNU4h`)

Prefix `sr2lnkrtTuAsNU4`. Agent NU4. `sr2lnkrtTuAsNU4_sortI` = `sr2lnkrtTuAsTL_sort` with the extra pre `Hdr h B0 μ` and post conjunct `Hdr h B0 μ'`
(extra hypotheses `B0 + LayK ≤ a`, `B0 + LayK ≤ ws`, `E ≤ PB`; the sort frame leaves the header cells unchanged).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsNU4_sortI {lim : Limits} {P : Program} {p d PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {h : Sr2lnkrtTuHv} {done rest : List Sr2lnkrtTuChATab} {m a ws : ℕ} {α : Type*} (rowN : α → List ℕ) (ER : List α)
    (rows : List (List ℤ))
    (hp : P[p]? = some APSPResearch.Frontier.h2q3sSortBody) (hS : Std lim)
    (hlen : rows.length = m) (hrl : ∀ r ∈ rows, r.length = 8)
    (hER : APSPResearch.Frontier.h2Q3NSorted rows = ER.map fun e => (rowN e).map fun v : ℕ => (v : ℤ))
    (hERl : ∀ e ∈ ER, (rowN e).length = 8)
    (hseg : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done → Seg μ a rows.flatten)
    (hab : a + m * 8 ≤ ws) (hsp : ws + m * 8 ≤ lim.space) (hmw : ((m * 8 : ℕ) : ℤ) ≤ lim.word)
    (h8 : (8 : ℤ) ≤ lim.word) (hmW : (m : ℤ) ≤ lim.word) (haW : (a : ℤ) ≤ lim.word) (hwW : (ws : ℤ) ≤ lim.word)
    (hAr : B0 ≤ a ∧ a + m * 8 ≤ E) (hWr : B0 ≤ ws ∧ ws + m * 8 ≤ E)
    (hlo : B0 + sr2lnkrtTuLayK ≤ a) (hlo2 : B0 + sr2lnkrtTuLayK ≤ ws) (hE : E ≤ PB)
    (hrest : Sr2lnkrtTuAsG4Rest done rest a (m * 8) ws (m * 8)) :
    Sr2lnkrtTuChASeqOk lim.word [(m : ℤ), (8 : ℤ), (a : ℤ), (ws : ℤ)] ∧
    (∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done → Sr2lnkrtTuNU4Hdr h B0 μ →
      Meets lim P p (d + 1) [(m : ℤ), (8 : ℤ), (a : ℤ), (ws : ℤ)] μ
        (500 * ((m + 1) * (Nat.log 2 m + 1) * (8 + 1))) fun _ μ' =>
        Sr2lnkrtTuExt PB D B0 E μ0 μ' ∧
          Sr2lnkrtTuChACHolds μ' (sr2lnkrtTuAsTLTab rowN ER a m :: rest) ∧ Sr2lnkrtTuNU4Hdr h B0 μ') := by
  have hh1 : Sr2lnkrtTuChASeqOk lim.word [(m : ℤ), (8 : ℤ), (a : ℤ), (ws : ℤ)] := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨by positivity, hmW⟩
    · exact ⟨by norm_num, h8⟩
    · exact ⟨by positivity, haW⟩
    · exact ⟨by positivity, hwW⟩
  refine ⟨hh1, fun μ hx hh hI => ?_⟩
  have := sr2lkrtSort_meets (lim := lim) (P := P) (p := p) (d := d + 1) hp hS hlen hrl (hseg μ hx hh) hab hsp hmw
  refine this.mono le_rfl ?_
  rintro r μ' ⟨hf, hsg⟩
  have hx' : Sr2lnkrtTuExt PB D B0 E μ0 μ' := fun x hxO hxe => by
    rw [hf x (by omega) (by omega), hx x hxO hxe]
  have hh' : Sr2lnkrtTuChACHolds μ' rest := fun t ht i hi => by
    obtain ⟨hm, d1, d2⟩ := hrest t ht
    rw [hf (t.1 + i) (by rcases d1 with h | h <;> [left; right] <;> omega)
      (by rcases d2 with h | h <;> [left; right] <;> omega)]
    exact hh t hm i hi
  have hI' : Sr2lnkrtTuNU4Hdr h B0 μ' := fun s hs3 hsK => by
    rw [hf (B0 + s) (by left; omega) (by left; omega)]
    exact hI s hs3 hsK
  refine ⟨hx', ?_, hI'⟩
  intro t ht i hi
  rcases List.mem_cons.1 ht with rfl | ht
  · -- the sorted table
    simp only [sr2lnkrtTuAsTLTab] at hi ⊢
    have hl : ∀ r' ∈ (APSPResearch.Frontier.h2Q3NSorted rows), r'.length = 8 := by
      intro r' hr'
      rw [hER] at hr'
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr'
      simp [hERl e he]
    have hqlt : i / 8 < (APSPResearch.Frontier.h2Q3NSorted rows).length := by
      have : (APSPResearch.Frontier.h2Q3NSorted rows).length = m := by
        unfold APSPResearch.Frontier.h2Q3NSorted
        rw [List.length_insertionSort, hlen]
      have hi' : i < 8 * m := hi
      omega
    have := sr2lnkrtTuTlSort_cell _ hl hsg (i / 8) hqlt (i % 8) (Nat.mod_lt _ (by norm_num))
    rw [show a + 8 * (i / 8) + i % 8 = a + i by omega] at this
    rw [this]
    simp only [sr2lnkrtTuAsTLRow]
    have hq' : (i / 8) < ER.length := by
      have := hqlt
      rw [hER] at this
      simpa using this
    have e : (APSPResearch.Frontier.h2Q3NSorted rows)[i / 8] = (rowN ER[i / 8]).map fun v : ℕ => (v : ℤ) :=
      (List.getElem_of_eq hER hqlt).trans (List.getElem_map _)
    rw [e, List.getElem?_eq_getElem hq']
    exact sr2lnkrtTuTlSort_getD_cast _ _
  · exact hh' t ht i hi

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: stage-wise `NU4C_ok` (`ModSr2LayNestedKindRamTuAsNU4i`)

Prefix `sr2lnkrtTuAsNU4`. Agent NU4. `sr2lnkrtTuAsNU4_ok_of` = `sr2lnkrtTuAsTM_ok_of` for `Sr2lnkrtTuNU4C_ok I` (per-stage `Sr2lnkrtTuNU4Stuff`, tables `TLDn L k done0`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsNU4_ok_of {I : (ℕ → ℤ) → Prop} {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ} :
    ∀ (L : List Sr2lnkrtTuChAStg) (done : List Sr2lnkrtTuChATab),
      (∀ k (hk : k < L.length), Sr2lnkrtTuNU4Stuff I lim P d PB D B0 E μ0 L[k] (sr2lnkrtTuTLDn L k done)) →
      Sr2lnkrtTuNU4C_ok I lim P d PB D B0 E μ0 L done := by
  intro L
  induction L with
  | nil => intro done _; trivial
  | cons s L ih =>
    intro done H
    have h0 := H 0 (by simp)
    simp only [List.getElem_cons_zero, sr2lnkrtTuTLDn, List.take_zero, List.reverse_nil, List.map_nil,
      List.nil_append] at h0
    refine sr2lnkrtTuAsNU4_ok_cons h0 (ih _ fun k hk => ?_)
    have := H (k + 1) (by simpa using hk)
    simpa [sr2lnkrtTuTLDn, List.reverse_cons, List.map_append, List.append_assoc] using this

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
Prefix `sr2lnkrtTuAsTM`.

EXACT STATEMENTS.
* `Sr2lnkrtTuNum lim P h z d PB D B0 E Zb μ0 done0 Λ ks dg Dm pl pS pG : Prop` (structure, fields in TM1): `G` (TLG), `C` (Ctx), `lay` (TLLay), `hOX1 : pl.psOX.c = 1`,
  `hID1 : pl.psID.c = 1`, done0 facts `d0b` (tables in `[B0+LayK, E)`), `d0d` (disjoint from every slot), memberships `mCR mCJ mOJ mOW mID mCx mCk mCb mCl mCd mCk1`
  (`Cb` table value `sr2lnkrtTuAsTMBbf pl`), per-stage structures `ps0..ps6 nl ib sb eiPr eiN edPr edN oxPr oxN stPr stN phPr phN loPr loN lvPr lvN sig tt itm eg er en ec hdSr sr`
  (the `Sr2lnkrtTuTL*` structures of TL1..TL3c instantiated at the `pl` fields; `sig eg er en ec sr` carry `sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) k done0`, k = 17/20/21/22/23/25),
  `itm` (existential `nPh phv` plus the VOF/RCL memberships in done0 and the phase copy in the prefix through stage 18), the sort (`hpS : P[pS]? = some h2q3sSortBody`, `hStd : Std lim`,
  `hER : h2Q3NSorted (sr2lnkrtTuAsTMRows pl) = pl.ER.map (EwRow-cast)`), L2 stages (`hdEt et hdGs gsSt rz`) and `gsSc` (existential programs of the scatter and `3 + Dep ≤ D`).
* `sr2lnkrtTuAsTMDone h z B0 pl done0 = (L2.dropLast).reverse.map ChACTab ++ (sr2lnkrtTuAsTMSorted pl :: ((L1.dropLast).reverse.map ChACTab ++ done0))` (= TB2's `AsBITabs`).
* `sr2lnkrtTuTail_ok (N : Sr2lnkrtTuNum ..) {fin Tfin Q}
    (hfin : ∀ μ', Ext PB D B0 E μ0 μ' → Holds μ' (sr2lnkrtTuAsTMDone h z B0 pl done0) →
       (∀ x < pl.nLm * pl.nE + 1, μ' (pl.rz.A + x) = sr2lnkrtTuSvC (sr2lnkrtTuGsAd (sr2lnkrtTuAsTLRowOf pl) pl.nLm pl.nE) (fun i => ((sr2lnkrtTuAsTLRowOf pl i 2 : ℕ) : ℤ)) (fun _ => 0) pl.nE x) →
       Sr2lnkrtTuChATail lim P d fin μ' Tfin Q) :
    ∀ μ, Ext μ → Holds μ done0 → Sr2lnkrtTuChATail lim P d (sr2lnkrtTuAsTMStmt PB pS pG h z B0 pl fin) μ (sr2lnkrtTuAsTMT PB h z B0 pl Tfin) Q`.
  The statement is L1 calls, sort call `[nE, 8, srA, ws]`, L2 calls, scatter call `sr2lake3sStArgs rz.A nE hdGs.A PB []`, then `fin`.
Remaining for the final assembly: instantiate `Sr2lnkrtTuNum` (the concrete placement `pl` and every stage record numerics), and TB2's pl ties.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Slot `(A, n)` of a stage. -/
def sr2lnkrtTuAsTMSl (s : Sr2lnkrtTuChAStg) : ℕ × ℕ := (s.A, s.n)


/-- `hdone` of the `k`-th stage from pairwise-ordered slots. -/
theorem sr2lnkrtTuAsTM_hdone {L : List Sr2lnkrtTuChAStg} {done0 : List Sr2lnkrtTuChATab} {B0 E K : ℕ}
    (hpw : (L.map sr2lnkrtTuAsTMSl).Pairwise (fun a b => a.1 + a.2 ≤ b.1))
    (hb : ∀ s ∈ L, B0 + K ≤ s.A ∧ s.A + s.n ≤ E)
    (h0 : ∀ t ∈ done0, B0 + K ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ ∀ s ∈ L, (t.1 + t.2.1 ≤ s.A ∨ s.A + s.n ≤ t.1))
    (k : ℕ) (hk : k < L.length) :
    ∀ t ∈ sr2lnkrtTuTLDn L k done0, B0 + K ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧
      (t.1 + t.2.1 ≤ L[k].A ∨ L[k].A + L[k].n ≤ t.1) := by
  intro t ht
  unfold sr2lnkrtTuTLDn at ht
  rcases List.mem_append.1 ht with h | h
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
    rw [List.mem_reverse] at hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
    have hik : i < k := by simp at hi; exact hi.1
    have hiL : i < L.length := by omega
    have e : (L.take k)[i] = L[i] := List.getElem_take ..
    simp only [e]
    obtain ⟨b1, b2⟩ := hb _ (List.getElem_mem hiL)
    refine ⟨b1, b2, Or.inl ?_⟩
    have := List.pairwise_iff_getElem.1 hpw i k (by simpa using hiL) (by simpa using hk) hik
    simpa [sr2lnkrtTuAsTMSl, sr2lnkrtTuChACTab] using this
  · obtain ⟨b1, b2, b3⟩ := h0 t h
    exact ⟨b1, b2, b3 _ (List.getElem_mem hk)⟩

section

variable {numR numJ nPv : ℕ}

/-- All slots in memory order (the sort workspace between the two lists). -/
def sr2lnkrtTuAsTMAll (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) : List (ℕ × ℕ) :=
  (sr2lnkrtTuTLL1 h z B0 pl).map sr2lnkrtTuAsTMSl ++ ((pl.ws, 8 * pl.nE) :: (sr2lnkrtTuTLL2 B0 pl).map sr2lnkrtTuAsTMSl)

theorem sr2lnkrtTuAsTM_slots (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv)
    (hz : h.nT = z.nT) : sr2lnkrtTuTLSlots h pl = sr2lnkrtTuAsTMAll h z B0 pl := by
  simp [sr2lnkrtTuTLSlots, sr2lnkrtTuAsTMAll, sr2lnkrtTuTLL1, sr2lnkrtTuTLL2, sr2lnkrtTuAsTMSl, sr2lnkrtTuAsTLRps,
    sr2lnkrtTuAsTLRnl, sr2lnkrtTuAsTLRpk, sr2lnkrtTuAsTLRcp, sr2lnkrtTuAsTLRcz, sr2lnkrtTuAsTLRst, sr2lnkrtTuAsTLRsig,
    sr2lnkrtTuAsTLRtt, sr2lnkrtTuAsTLRitm, sr2lnkrtTuAsTLRed, sr2lnkrtTuAsTLRhd, sr2lnkrtTuAsTLRrz,
    sr2lnkrtTuAsTLRsr, sr2lnkrtTuAsTLRet, sr2lnkrtTuAsTLRgs, sr2lnkrtTuAsTLHdEt, sr2lnkrtTuAsTLHdGs, hz]

end

/-- **PS store with a literal multiplier** (`psOX`, `psID`: `.c c`, `c = 1`; GC1). -/
structure Sr2lnkrtTuTMPsC (lim : Limits) (P : Program) (D B0 E Zb : ℕ) (p A n c : ℕ) : Prop where
  Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK p (.mul (.v 2) (.c c))
  hc : c ≤ Zb
  hnc : n * c ≤ lim.space
  hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + n ≤ E

theorem sr2lnkrtTuAsTM_psC {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}
    {μ0 : ℕ → ℤ} {p A n c : ℕ} {done : List Sr2lnkrtTuChATab}
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) (N : Sr2lnkrtTuTMPsC lim P D B0 E Zb p A n c)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + n ≤ t.1)) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, A, n, B0, sr2lnkrtTuHvL h 0 0 0, fun i => i * c,
        sr2lnkrtTuKT (sr2lnkrtTuHvL h 0 0 0).length n (60 + 80 * (sr2lnkrtTuHvL h 0 0 0).length)⟩ done := by
  obtain ⟨fp, q, iDiv, iPow, iLog, hp, hfp, hq, hdiv, hpow, hlog, hD⟩ := N.Pr
  have hlen := sr2lnkrtTuHvL_len h 0 0 0
  have hM := G.hW
  refine sr2lnkrtTuAsG1_psC (fp := fp) (q := q) (iDiv := iDiv) (iPow := iPow) (iLog := iLog)
    (by rw [hlen]; exact hp) hfp (by rw [hlen]; exact hq) hdiv hpow hlog (by rw [hlen]; exact hD) G.hsp G.sw
    G.hd ?_ (G.le (by have := N.hc; omega)) N.hnc ⟨by have := N.hAr; omega, N.hAr.2⟩
    (by rw [hlen]; exact G.hKE) (by rw [hlen]; exact N.hAr.1) G.hEPB (by have := G.hsp; omega) (by rw [hlen]; exact hdone)
  exact G.hvL (off := 0) (m := 0) (dv := 0) (by omega) (by omega) (by omega)

/-- `Hvf` at an extra slot from `h.ex`. -/
theorem sr2lnkrtTuAsTM_hvex (h : Sr2lnkrtTuHv) (a b c i X : ℕ) (hi : i < 64) (e : h.ex i = X) :
    sr2lnkrtTuHvf h a b c (sr2lnkrtTuSlEx i) = X := (sr2lnkrtTuHvf_ex h a b c i hi).trans e

section Num

variable {numR numJ nPv : ℕ}

/-- The unsorted rows (as lists of integers). -/
def sr2lnkrtTuAsTMRows (pl : Sr2lnkrtTuTLPl numR numJ nPv) : List (List ℤ) :=
  (List.range pl.nE).map fun c => sr2lnkrtTuTlSortRow pl.lab pl.π pl.F pl.nP (pl.xq c)

/-- The sorted table of the Sr stage. -/
def sr2lnkrtTuAsTMSorted (pl : Sr2lnkrtTuTLPl numR numJ nPv) : Sr2lnkrtTuChATab :=
  sr2lnkrtTuAsTLTab (sr2lnkrtTuEwRow pl.lab pl.π pl.F pl.nP) pl.ER pl.srA pl.nE

/-- The 0/1 table of the boundary flags. -/
def sr2lnkrtTuAsTMBbf (pl : Sr2lnkrtTuTLPl numR numJ nPv) : ℕ → ℕ := fun τ => if pl.bb τ then 1 else 0

/-- The NL table values. -/
def sr2lnkrtTuAsTMNlv (h : Sr2lnkrtTuHv) (pl : Sr2lnkrtTuTLPl numR numJ nPv) : ℕ → ℕ :=
  sr2lnkrtTuBqSVal (fun c => c) h.nT 1 (fun τ _ _ => sr2lnkrtTuTlNlV pl.nI (sr2lnkrtTuAsTMBbf pl) τ)

/-- The tables after the whole tail (`Sr`, `Rz` gone, sorted table at `srA`). -/
def sr2lnkrtTuAsTMDone (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv)
    (done0 : List Sr2lnkrtTuChATab) : List Sr2lnkrtTuChATab :=
  (sr2lnkrtTuTLL2 B0 pl).dropLast.reverse.map sr2lnkrtTuChACTab ++
    (sr2lnkrtTuAsTMSorted pl :: ((sr2lnkrtTuTLL1 h z B0 pl).dropLast.reverse.map sr2lnkrtTuChACTab ++ done0))

/-- **The numeric / program hypotheses of the whole tail.** Stage `k` of `sr2lnkrtTuTLL1` sees the tables `sr2lnkrtTuTLDn L1 k done0`. -/
structure Sr2lnkrtTuNum (lim : Limits) (P : Program) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (d PB D B0 E Zb : ℕ)
    (μ0 : ℕ → ℤ) (done0 : List Sr2lnkrtTuChATab) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (pS pG : ℕ) : Prop where
  G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb
  C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm
  lay : Sr2lnkrtTuTLLay h B0 E pl
  hOX1 : pl.psOX.c = 1
  hID1 : pl.psID.c = 1
  -- tables of `done0`
  d0b : ∀ t ∈ done0, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E
  d0d : ∀ t ∈ done0, ∀ s ∈ sr2lnkrtTuTLSlots h pl, t.1 + t.2.1 ≤ s.1 ∨ s.1 + s.2 ≤ t.1
  mCR : (pl.CRa, pl.nCR, pl.cr) ∈ done0
  mCJ : (pl.CJa, pl.nCJ, pl.cj) ∈ done0
  mOJ : (pl.OJa, pl.nOJ, pl.oj) ∈ done0
  mOW : (pl.OWa, pl.nOW, pl.ow) ∈ done0
  mID : (pl.ID, h.nT + 1, fun i => i) ∈ done0
  mCx : (h.Cx, h.nT, pl.xv) ∈ done0
  mCk : (h.Ck, h.nT, pl.κv) ∈ done0
  mCb : (h.Cb, h.nT, sr2lnkrtTuAsTMBbf pl) ∈ done0
  mCl : (h.Cl, h.nT, pl.lv) ∈ done0
  mCd : (h.Cd, h.nT, pl.dw) ∈ done0
  mCk1 : (h.Ck1, h.nT, pl.k1) ∈ done0
  -- L1 stages
  ps0 : Sr2lnkrtTuTLPs lim P D B0 E Zb pl.psEI.p pl.psEI.A 2 pl.psEI.c (sr2lnkrtTuSlEx 43)
  ps0v : h.ex 43 = pl.psEI.c
  ps1 : Sr2lnkrtTuTLPs lim P D B0 E Zb pl.psPH.p pl.psPH.A 2 pl.psPH.c (sr2lnkrtTuSlEx 44)
  ps1v : h.ex 44 = pl.psPH.c
  ps2 : Sr2lnkrtTuTLPs lim P D B0 E Zb pl.psLO.p pl.psLO.A 2 pl.psLO.c (sr2lnkrtTuSlEx 45)
  ps2v : h.ex 45 = pl.psLO.c
  ps3 : Sr2lnkrtTuTLPs lim P D B0 E Zb pl.psLV.p pl.psLV.A 2 pl.psLV.c (sr2lnkrtTuSlEx 46)
  ps3v : h.ex 46 = pl.psLV.c
  ps4 : Sr2lnkrtTuTLPs lim P D B0 E Zb pl.psST.p pl.psST.A 2 pl.psST.c (sr2lnkrtTuSlEx 25)
  ps4v : h.ex 25 = pl.psST.c
  ps5 : Sr2lnkrtTuTMPsC lim P D B0 E Zb pl.psOX.p pl.psOX.A 2 pl.psOX.c
  ps6 : Sr2lnkrtTuTMPsC lim P D B0 E Zb pl.psID.p pl.psID.A (pl.nE + 1) pl.psID.c
  nl : Sr2lnkrtTuTLNl lim P h D B0 E Zb pl.nlP pl.nlA pl.nlNb pl.nI h.Cb h.nT sr2lnkrtTuSlCb (sr2lnkrtTuSlEx 4) (sr2lnkrtTuAsTMBbf pl)
  nlv : h.ex 4 = pl.nI
  ib : Sr2lnkrtTuTLPk lim P z D B0 E Zb pl.ibP pl.ibA pl.CRa pl.nlA pl.nCR h.nT pl.cr (sr2lnkrtTuAsTMNlv h pl)
  sb : Sr2lnkrtTuTLPk lim P z D B0 E Zb pl.sbP pl.sbA pl.CRa pl.CJa pl.nCR pl.nCJ pl.cr pl.cj
  eiPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ei.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCpE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 16)))
  eiv : h.ex 16 = pl.ei.Src
  eiN : Sr2lnkrtTuTLCp lim PB D B0 E Zb μ0 pl.ei.p pl.ei.A pl.ei.nb pl.ei.Src pl.psEI.c pl.psEI.c pl.ei.y
  edPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ed.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCpE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 17)))
  edv : h.ex 17 = pl.ed.Src
  edN : Sr2lnkrtTuTLCp lim PB D B0 E Zb μ0 pl.ed.p pl.ed.A pl.ed.nb pl.ed.Src pl.psEI.c pl.psEI.c pl.ed.y
  oxPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ox.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlSTE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 41) (sr2lnkrtTuSlEx 42)))
  oxv : h.ex 41 = pl.ox.Tt ∧ h.ex 42 = pl.ox.nJ
  oxN : Sr2lnkrtTuTLSt lim PB D B0 E Zb μ0 pl.ox.p pl.ox.A pl.ox.nb pl.ox.Tt pl.ox.nJ 1 pl.ox.y
  stPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.st.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlSTE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 14) (sr2lnkrtTuSlEx 15)))
  stv : h.ex 14 = pl.st.Tt ∧ h.ex 15 = pl.st.nJ
  stN : Sr2lnkrtTuTLSt lim PB D B0 E Zb μ0 pl.st.p pl.st.A pl.st.nb pl.st.Tt pl.st.nJ pl.psST.c pl.st.y
  phPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ph.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCzE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 18) (sr2lnkrtTuSlEx 21)))
  phv : h.ex 18 = pl.ph.Src ∧ h.ex 21 = pl.ph.nC
  phN : Sr2lnkrtTuTLCp lim PB D B0 E Zb μ0 pl.ph.p pl.ph.A pl.ph.nb pl.ph.Src pl.psPH.c pl.ph.nC pl.ph.y
  loPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.lo.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCzE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 19) (sr2lnkrtTuSlEx 22)))
  lov : h.ex 19 = pl.lo.Src ∧ h.ex 22 = pl.lo.nC
  loN : Sr2lnkrtTuTLCp lim PB D B0 E Zb μ0 pl.lo.p pl.lo.A pl.lo.nb pl.lo.Src pl.psLO.c pl.lo.nC pl.lo.y
  lvPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.lv'.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCzE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 20) (sr2lnkrtTuSlEx 23)))
  lvv : h.ex 20 = pl.lv'.Src ∧ h.ex 23 = pl.lv'.nC
  lvN : Sr2lnkrtTuTLCp lim PB D B0 E Zb μ0 pl.lv'.p pl.lv'.A pl.lv'.nb pl.lv'.Src pl.psLV.c pl.lv'.nC pl.lv'.y
  sig : Sr2lnkrtTuTLSig lim P h PB D B0 E Zb μ0 pl.sig.p pl.sig.A pl.ID pl.sig.nG pl.sig.N pl.sig.DD pl.sig.Q pl.sig.tT pl.sig.tE
    pl.sig.tP (sr2lnkrtTuSlEx 54) (sr2lnkrtTuSlEx 24) pl.sig.eT pl.sig.eE pl.sig.eP pl.xv pl.κv pl.lv pl.dw pl.k1 pl.bb pl.sig.T pl.sig.E' pl.sig.Pm pl.sig.vT
    pl.sig.vE pl.sig.vP (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 17 done0)
  sigv : h.ex 54 = pl.sig.N ∧ h.ex 24 = pl.sig.DD
  tt : Sr2lnkrtTuTLTT lim P h D B0 E Zb pl.tt.p pl.tt.A pl.tt.nb pl.tt.pIn pl.tt.pOut pl.tt.JB pl.tt.SG pl.sig.nG h.Cb
    pl.CRa pl.CJa pl.OJa pl.OWa pl.sbA h.nT pl.nCR pl.nCJ pl.nOJ pl.nOW (h.nT + 1) sr2lnkrtTuSlCb (sr2lnkrtTuSlEx 6) (sr2lnkrtTuSlEx 7) (sr2lnkrtTuSlEx 10) (sr2lnkrtTuSlEx 8)
    (sr2lnkrtTuSlEx 11) sr2lnkrtTuSlO (sr2lnkrtTuSlEx 9) (sr2lnkrtTuAsTMBbf pl) pl.cr pl.cj
    pl.oj pl.ow (sr2lnkrtTuXpV pl.cr pl.cj)
  ttv : h.ex 6 = pl.CRa ∧ h.ex 7 = pl.CJa ∧ h.ex 8 = pl.OJa ∧ h.ex 9 = pl.sbA ∧ h.ex 10 = pl.tt.JB ∧
    h.ex 11 = pl.tt.SG ∧ h.O = pl.OWa
  itm : ∃ nPh phv, Sr2lnkrtTuTLItm lim P pl.lab pl.sh D B0 E Zb pl.itm.p pl.itm.A pl.itm.hv pl.nI pl.itm.VOF pl.itm.RCL
      pl.itm.PH h.nT (sr2lnkrtTuFiIB pl.lab h.nT) pl.ibA pl.OWa pl.nlA (h.nT + 1) (h.nT + 1) h.nT pl.itm.nV pl.itm.nR nPh
      (sr2lnkrtTuXpV pl.cr (sr2lnkrtTuAsTMNlv h pl)) pl.ow (sr2lnkrtTuAsTMNlv h pl)
      pl.itm.vofv pl.itm.rclv phv ∧
    (pl.itm.VOF, pl.itm.nV, pl.itm.vofv) ∈ done0 ∧ (pl.itm.RCL, pl.itm.nR, pl.itm.rclv) ∈ done0 ∧
    (pl.itm.PH, nPh, phv) ∈ sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 19 done0
  itmL : pl.itm.hv.length ≤ 8
  nOWe : pl.nOW = h.nT + 1
  eg : Sr2lnkrtTuTLEd lim P h PB D B0 E Zb μ0 pl.eg.p pl.eg.A pl.psID.A pl.nE pl.eg.body pl.eg.V pl.eg.tb pl.eg.te
    (fun q => pl.xv (pl.eg.te q)) (fun q => pl.κv (pl.eg.te q)) (fun q => sr2lnkrtTuAsTMBbf pl (pl.eg.te q))
    (fun q => pl.lv (pl.eg.te q)) (fun q => pl.k1 (pl.eg.te q)) (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 20 done0)
  er : Sr2lnkrtTuTLEd lim P h PB D B0 E Zb μ0 pl.er.p pl.er.A pl.psID.A pl.nE pl.er.body pl.er.V pl.er.tb pl.er.te
    (fun q => pl.xv (pl.er.te q)) (fun q => pl.κv (pl.er.te q)) (fun q => sr2lnkrtTuAsTMBbf pl (pl.er.te q))
    (fun q => pl.lv (pl.er.te q)) (fun q => pl.k1 (pl.er.te q)) (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 21 done0)
  en : Sr2lnkrtTuTLEd lim P h PB D B0 E Zb μ0 pl.en.p pl.en.A pl.psID.A pl.nE pl.en.body pl.en.V pl.en.tb pl.en.te
    (fun q => pl.xv (pl.en.te q)) (fun q => pl.κv (pl.en.te q)) (fun q => sr2lnkrtTuAsTMBbf pl (pl.en.te q))
    (fun q => pl.lv (pl.en.te q)) (fun q => pl.k1 (pl.en.te q)) (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 22 done0)
  ec : Sr2lnkrtTuTLEd lim P h PB D B0 E Zb μ0 pl.ec.p pl.ec.A pl.psID.A pl.nE pl.ec.body pl.ec.V pl.ec.tb pl.ec.te
    (fun q => pl.xv (pl.ec.te q)) (fun q => pl.κv (pl.ec.te q)) (fun q => sr2lnkrtTuAsTMBbf pl (pl.ec.te q))
    (fun q => pl.lv (pl.ec.te q)) (fun q => pl.k1 (pl.ec.te q)) (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 23 done0)
  hdSr : Sr2lnkrtTuNU4Hd P D B0 E pl.hdSr.p pl.hdSr.A sr2lnkrtTuAsTD4bHdSrW
  hdSrv : sr2lnkrtTuAsTD4bHdSrW.map (sr2lnkrtTuHvf h 0 0 0) = pl.hdSrL
  sr : Sr2lnkrtTuTLSr lim P pl.lab pl.π pl.F PB D B0 E μ0 pl.srP pl.srA pl.nE pl.hdSr.A h.EDGE h.POOL h.DWE h.nW pl.eg.A
    pl.er.A pl.en.A pl.ec.A pl.CRa pl.CJa pl.sbA pl.nP pl.Bd pl.xq pl.a1q (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 25 done0)
  -- the sort
  hpS : P[pS]? = some APSPResearch.Frontier.h2q3sSortBody
  hStd : Std lim
  hER : APSPResearch.Frontier.h2Q3NSorted (sr2lnkrtTuAsTMRows pl) =
    pl.ER.map fun e => (sr2lnkrtTuEwRow pl.lab pl.π pl.F pl.nP e).map fun v : ℕ => (v : ℤ)
  -- L2 stages
  hdEt : Sr2lnkrtTuNU4Hd P D B0 E pl.hdEt.p pl.hdEt.A sr2lnkrtTuAsTD4bHdEtW
  hdEtv : sr2lnkrtTuAsTD4bHdEtW.map (sr2lnkrtTuHvf h 0 0 0) = sr2lnkrtTuAsTLHdEt pl
  et : Sr2lnkrtTuTLEt lim P (sr2lnkrtTuEwRow pl.lab pl.π pl.F pl.nP) pl.ER D B0 E Zb pl.etP pl.etA pl.nE pl.hdEt.A pl.srA
    pl.R0 pl.nLm pl.cZ pl.DUMJ
  hdGs : Sr2lnkrtTuNU4Hd P D B0 E pl.hdGs.p pl.hdGs.A sr2lnkrtTuAsTD4bHdGsW
  hdGsv : sr2lnkrtTuAsTD4bHdGsW.map (sr2lnkrtTuHvf h 0 0 0) = sr2lnkrtTuAsTLHdGs pl
  gsSt : Sr2lnkrtTuTLGsSt lim P (sr2lnkrtTuEwRow pl.lab pl.π pl.F pl.nP) pl.ER D B0 E Zb pl.gsP pl.gsA pl.nE pl.hdGs.A pl.srA
    pl.nLm
  rz : Sr2lnkrtTuTLRz P D B0 E pl.rz.p pl.rz.A (pl.nLm * pl.nE + 1)
  -- the RPB scatter
  gsSc : ∃ q₁ q₂ iDiv iPow iLog, P[pG]? = some (sr2lnkrtTuSvBody q₁ q₂) ∧
    P[q₁]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuGsAdE) ∧
    P[q₂]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuGsRvE) ∧ P[iDiv]? = some srDivNatBody ∧
    P[iPow]? = some paPow2Body ∧ P[iLog]? = some srLog2Body ∧ 3 + sr2lnkrexDep sr2lnkrtTuGsAdE ≤ D ∧
    3 + sr2lnkrexDep sr2lnkrtTuGsRvE ≤ D

end Num

/-- The `i`-th stage's table is among the tables before stage `k > i`. -/
theorem sr2lnkrtTuAsTM_memIdx {L : List Sr2lnkrtTuChAStg} {done0 : List Sr2lnkrtTuChATab} {i k : ℕ}
    (hik : i < k) (hi : i < L.length) : sr2lnkrtTuChACTab L[i] ∈ sr2lnkrtTuTLDn L k done0 := by
  unfold sr2lnkrtTuTLDn
  refine List.mem_append_left _ (List.mem_map.2 ⟨L[i], List.mem_reverse.2 ?_, rfl⟩)
  exact List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩

theorem sr2lnkrtTuAsTM_memDone0 {L : List Sr2lnkrtTuChAStg} {done0 : List Sr2lnkrtTuChATab} {k : ℕ}
    {t : Sr2lnkrtTuChATab} (ht : t ∈ done0) : t ∈ sr2lnkrtTuTLDn L k done0 :=
  List.mem_append_right _ ht

/-- Tables before stage `k` do not straddle the start `L[j].A` of an earlier stage `j < k`. -/
theorem sr2lnkrtTuAsTM_hH {L : List Sr2lnkrtTuChAStg} {done0 : List Sr2lnkrtTuChATab}
    (hpw : (L.map sr2lnkrtTuAsTMSl).Pairwise (fun a b => a.1 + a.2 ≤ b.1))
    (h0 : ∀ t ∈ done0, ∀ s ∈ L, (t.1 + t.2.1 ≤ s.A ∨ s.A + s.n ≤ t.1))
    (j k : ℕ) (hjk : j < k) (hk : k ≤ L.length) :
    ∀ t ∈ sr2lnkrtTuTLDn L k done0, t.1 + t.2.1 ≤ L[j].A ∨ L[j].A ≤ t.1 := by
  intro t ht
  unfold sr2lnkrtTuTLDn at ht
  rcases List.mem_append.1 ht with h | h
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
    rw [List.mem_reverse] at hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
    have hik : i < k := by simp at hi; exact hi.1
    have e : (L.take k)[i] = L[i] := List.getElem_take ..
    simp only [e]
    have hiL : i < L.length := by omega
    have hjL : j < L.length := by omega
    rcases lt_trichotomy i j with h1 | h1 | h1
    · left
      have := List.pairwise_iff_getElem.1 hpw i j (by simpa using hiL) (by simpa using hjL) h1
      simpa [sr2lnkrtTuAsTMSl, sr2lnkrtTuChACTab] using this
    · subst h1; right; simp [sr2lnkrtTuChACTab]
    · right
      have := List.pairwise_iff_getElem.1 hpw j i (by simpa using hjL) (by simpa using hiL) h1
      simp [sr2lnkrtTuAsTMSl, sr2lnkrtTuChACTab] at this ⊢
      omega
  · rcases h0 t h L[j] (List.getElem_mem _) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by omega)

/-- `Chain'` of consecutive slots gives pairwise order. -/
theorem sr2lnkrtTuAsTM_pw {l : List (ℕ × ℕ)} (h : List.Chain' (fun a b : ℕ × ℕ => a.1 + a.2 ≤ b.1) l) :
    l.Pairwise (fun a b => a.1 + a.2 ≤ b.1) := by
  have : Trans (fun a b : ℕ × ℕ => a.1 + a.2 ≤ b.1) (fun a b : ℕ × ℕ => a.1 + a.2 ≤ b.1)
      (fun a b : ℕ × ℕ => a.1 + a.2 ≤ b.1) :=
    ⟨fun {a b c} h1 h2 => by omega⟩
  exact List.IsChain.pairwise h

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
Prefix `sr2lnkrtTuAsTM`. `sr2lnkrtTuAsTM_ok1`: `Sr2lnkrtTuNum` gives `Sr2lnkrtTuChAC_ok .. (sr2lnkrtTuTLL1 h z B0 pl) done0`.
Also the layout facts used later (`_all_pw`, `_all_b`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {numR numJ nPv : ℕ} {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz}
  {d PB D B0 E Zb : ℕ} {μ0 : ℕ → ℤ} {done0 : List Sr2lnkrtTuChATab} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}
  {pl : Sr2lnkrtTuTLPl numR numJ nPv} {pS pG : ℕ}

theorem sr2lnkrtTuAsTM_all_pw (N : Sr2lnkrtTuNum lim P h z d PB D B0 E Zb μ0 done0 Λ ks dg Dm pl pS pG) :
    (sr2lnkrtTuAsTMAll h z B0 pl).Pairwise (fun a b => a.1 + a.2 ≤ b.1) := by
  rw [← sr2lnkrtTuAsTM_slots h z B0 pl N.G.hnTz]
  exact sr2lnkrtTuAsTM_pw N.lay.1

theorem sr2lnkrtTuAsTM_all_b (N : Sr2lnkrtTuNum lim P h z d PB D B0 E Zb μ0 done0 Λ ks dg Dm pl pS pG) :
    ∀ s ∈ sr2lnkrtTuAsTMAll h z B0 pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E := by
  rw [← sr2lnkrtTuAsTM_slots h z B0 pl N.G.hnTz]
  exact N.lay.2

/-- Facts for the first list. -/
theorem sr2lnkrtTuAsTM_facts1 (N : Sr2lnkrtTuNum lim P h z d PB D B0 E Zb μ0 done0 Λ ks dg Dm pl pS pG) :
    ((sr2lnkrtTuTLL1 h z B0 pl).map sr2lnkrtTuAsTMSl).Pairwise (fun a b => a.1 + a.2 ≤ b.1) ∧
    (∀ s ∈ sr2lnkrtTuTLL1 h z B0 pl, B0 + sr2lnkrtTuLayK ≤ s.A ∧ s.A + s.n ≤ E) ∧
    (∀ t ∈ done0, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧
      ∀ s ∈ sr2lnkrtTuTLL1 h z B0 pl, (t.1 + t.2.1 ≤ s.A ∨ s.A + s.n ≤ t.1)) := by
  have hpw := sr2lnkrtTuAsTM_all_pw N
  have hb := sr2lnkrtTuAsTM_all_b N
  unfold sr2lnkrtTuAsTMAll at hpw hb
  refine ⟨(List.pairwise_append.1 hpw).1, fun s hs => hb _ (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩)),
    fun t ht => ?_⟩
  obtain ⟨b1, b2⟩ := N.d0b t ht
  refine ⟨b1, b2, fun s hs => ?_⟩
  have := N.d0d t ht (sr2lnkrtTuAsTMSl s) (by
    rw [sr2lnkrtTuAsTM_slots h z B0 pl N.G.hnTz]
    exact List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩))
  exact this

set_option maxHeartbeats 16000000 in
/-- **The first stage list is `NU4C_ok (Hdr)`** (the Hd stages read the header cells). -/
theorem sr2lnkrtTuAsTM_ok1 (N : Sr2lnkrtTuNum lim P h z d PB D B0 E Zb μ0 done0 Λ ks dg Dm pl pS pG) :
    Sr2lnkrtTuNU4C_ok (Sr2lnkrtTuNU4Hdr h B0) lim P d PB D B0 E μ0 (sr2lnkrtTuTLL1 h z B0 pl) done0 := by
  obtain ⟨hpw1, hb1, h01⟩ := sr2lnkrtTuAsTM_facts1 N
  have G := N.G
  have hz := G.hnTz
  refine sr2lnkrtTuAsNU4_ok_of _ _ fun k hk => ?_
  have hd := sr2lnkrtTuAsTM_hdone hpw1 hb1 h01 k hk
  have hlen : (sr2lnkrtTuTLL1 h z B0 pl).length = 26 := rfl
  rw [hlen] at hk
  have hdrA : B0 + sr2lnkrtTuLayK ≤ pl.hdSr.A := by
    have := sr2lnkrtTuAsTM_all_b N (pl.hdSr.A, pl.hdSrL.length) (by
      rw [← sr2lnkrtTuAsTM_slots h z B0 pl N.G.hnTz]
      simp [sr2lnkrtTuTLSlots])
    exact this.1
  have hv : ∀ s ∈ sr2lnkrtTuTLL1 h z B0 pl, Sr2lnkrtTuNU4HvOk h B0 s := by
    intro s hs
    refine ⟨(hb1 s hs).1, ?_⟩
    simp only [sr2lnkrtTuTLL1, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact Or.inl ⟨rfl, Or.inr ⟨_, _, _, rfl⟩⟩
    | exact Or.inl ⟨rfl, Or.inl (by simp [sr2lnkrtTuAsTLRpk])⟩
    | exact Or.inl ⟨rfl, Or.inl (by simpa [sr2lnkrtTuAsTLRitm] using N.itmL)⟩
    | exact Or.inl ⟨rfl, Or.inl (by simp [sr2lnkrtTuAsTLRhd])⟩
    | exact Or.inr hdrA
  have hv' : ∀ k (hk : k < (sr2lnkrtTuTLL1 h z B0 pl).length), Sr2lnkrtTuNU4HvOk h B0 (sr2lnkrtTuTLL1 h z B0 pl)[k] :=
    fun k hk => hv _ (List.getElem_mem hk)
  have mi : ∀ i k' (hi : i < (sr2lnkrtTuTLL1 h z B0 pl).length), i < k' →
      sr2lnkrtTuChACTab (sr2lnkrtTuTLL1 h z B0 pl)[i] ∈ sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) k' done0 :=
    fun i k' hi hik => sr2lnkrtTuAsTM_memIdx hik hi
  interval_cases k
  · exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_ps G N.ps0 (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 43 _ (by norm_num) N.ps0v) hd)
  · exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_ps G N.ps1 (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 44 _ (by norm_num) N.ps1v) hd)
  · exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_ps G N.ps2 (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 45 _ (by norm_num) N.ps2v) hd)
  · exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_ps G N.ps3 (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 46 _ (by norm_num) N.ps3v) hd)
  · exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_ps G N.ps4 (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 25 _ (by norm_num) N.ps4v) hd)
  · exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTM_psC G N.ps5 hd)
  · exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTM_psC G N.ps6 hd)
  · exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_nl G N.C N.nl (by decide) rfl (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 4 _ (by norm_num) N.nlv) hd (sr2lnkrtTuAsTM_memDone0 N.mID) (sr2lnkrtTuAsTM_memDone0 N.mCb))
  · exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_pk G N.ib hd (sr2lnkrtTuAsTM_memDone0 N.mCR) (mi 7 8 (by rw [hlen]; omega) (by omega)))
  · exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_pk G N.sb hd (sr2lnkrtTuAsTM_memDone0 N.mCR) (sr2lnkrtTuAsTM_memDone0 N.mCJ))
  · exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_cp G N.C N.eiPr N.eiN (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 16 _ (by norm_num) N.eiv) hd (mi 0 10 (by rw [hlen]; omega) (by omega)))
  · exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_cp G N.C N.edPr N.edN (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 17 _ (by norm_num) N.edv) hd (mi 0 11 (by rw [hlen]; omega) (by omega)))
  · have hm := mi 5 12 (by rw [hlen]; omega) (by omega)
    have e : sr2lnkrtTuChACTab (sr2lnkrtTuTLL1 h z B0 pl)[5] = (pl.psOX.A, 1 + 1, fun c => c * 1) := by
      show (pl.psOX.A, 2, fun i => i * pl.psOX.c) = _
      rw [N.hOX1]
    exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_st G N.C N.oxPr N.oxN (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 41 _ (by norm_num) N.oxv.1) (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 42 _ (by norm_num) N.oxv.2) hd (e ▸ hm))
  · exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_st G N.C N.stPr N.stN (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 14 _ (by norm_num) N.stv.1) (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 15 _ (by norm_num) N.stv.2) hd (mi 4 13 (by rw [hlen]; omega) (by omega)))
  · exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_cz G N.C N.phPr N.phN (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 18 _ (by norm_num) N.phv.1) (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 21 _ (by norm_num) N.phv.2) hd (mi 1 14 (by rw [hlen]; omega) (by omega)))
  · exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_cz G N.C N.loPr N.loN (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 19 _ (by norm_num) N.lov.1) (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 22 _ (by norm_num) N.lov.2) hd (mi 2 15 (by rw [hlen]; omega) (by omega)))
  · exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_cz G N.C N.lvPr N.lvN (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 20 _ (by norm_num) N.lvv.1) (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 23 _ (by norm_num) N.lvv.2) hd (mi 3 16 (by rw [hlen]; omega) (by omega)))
  · exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_sig G N.C N.sig (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 54 _ (by norm_num) N.sigv.1) (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 24 _ (by norm_num) N.sigv.2) hd (sr2lnkrtTuAsTM_memDone0 N.mID) (sr2lnkrtTuAsTM_memDone0 N.mCx)
      (sr2lnkrtTuAsTM_memDone0 N.mCk) (sr2lnkrtTuAsTM_memDone0 N.mCb) (sr2lnkrtTuAsTM_memDone0 N.mCl)
      (sr2lnkrtTuAsTM_memDone0 N.mCd) (sr2lnkrtTuAsTM_memDone0 N.mCk1))
  · have hm := mi 9 18 (by rw [hlen]; omega) (by omega)
    have e : sr2lnkrtTuChACTab (sr2lnkrtTuTLL1 h z B0 pl)[9] = (pl.sbA, h.nT + 1, sr2lnkrtTuXpV pl.cr pl.cj) := by
      show (pl.sbA, z.nT + 1, sr2lnkrtTuXpV pl.cr pl.cj) = _
      rw [hz]
    exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_tt G N.C N.tt (by decide) rfl (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 6 _ (by norm_num) N.ttv.1) (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 7 _ (by norm_num) N.ttv.2.1) (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 10 _ (by norm_num) N.ttv.2.2.2.2.1) (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 8 _ (by norm_num) N.ttv.2.2.1) (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 11 _ (by norm_num) N.ttv.2.2.2.2.2.1) (by decide) N.ttv.2.2.2.2.2.2 (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 9 _ (by norm_num) N.ttv.2.2.2.1) hd (sr2lnkrtTuAsTM_memDone0 N.mID) (sr2lnkrtTuAsTM_memDone0 N.mCb)
      (sr2lnkrtTuAsTM_memDone0 N.mCR) (sr2lnkrtTuAsTM_memDone0 N.mCJ) (sr2lnkrtTuAsTM_memDone0 N.mOJ)
      (sr2lnkrtTuAsTM_memDone0 N.mOW) (e ▸ hm))
  · obtain ⟨nPh, phv, Ni, mV, mR, mP⟩ := N.itm
    have hm8 := mi 8 19 (by rw [hlen]; omega) (by omega)
    have e8 : sr2lnkrtTuChACTab (sr2lnkrtTuTLL1 h z B0 pl)[8] = (pl.ibA, h.nT + 1,
        sr2lnkrtTuXpV pl.cr (sr2lnkrtTuAsTMNlv h pl)) := by
      show (pl.ibA, z.nT + 1, sr2lnkrtTuXpV pl.cr (sr2lnkrtTuAsTMNlv h pl)) = _
      rw [hz]
    have hm9 : (pl.OWa, h.nT + 1, pl.ow) ∈ sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 19 done0 := by
      have := sr2lnkrtTuAsTM_memDone0 (L := sr2lnkrtTuTLL1 h z B0 pl) (k := 19) N.mOW
      rwa [N.nOWe] at this
    exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_itm G Ni hd (e8 ▸ hm8) hm9 (mi 7 19 (by rw [hlen]; omega) (by omega))
      (sr2lnkrtTuAsTM_memDone0 mV) (sr2lnkrtTuAsTM_memDone0 mR) mP)
  · have hm := mi 6 20 (by rw [hlen]; omega) (by omega)
    have e : sr2lnkrtTuChACTab (sr2lnkrtTuTLL1 h z B0 pl)[6] = (pl.psID.A, pl.nE + 1, fun i => i * 1) := by
      show (pl.psID.A, pl.nE + 1, fun i => i * pl.psID.c) = _
      rw [N.hID1]
    exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_ed G N.C N.eg hd (e ▸ hm))
  · have hm := mi 6 21 (by rw [hlen]; omega) (by omega)
    have e : sr2lnkrtTuChACTab (sr2lnkrtTuTLL1 h z B0 pl)[6] = (pl.psID.A, pl.nE + 1, fun i => i * 1) := by
      show (pl.psID.A, pl.nE + 1, fun i => i * pl.psID.c) = _
      rw [N.hID1]
    exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_ed G N.C N.er hd (e ▸ hm))
  · have hm := mi 6 22 (by rw [hlen]; omega) (by omega)
    have e : sr2lnkrtTuChACTab (sr2lnkrtTuTLL1 h z B0 pl)[6] = (pl.psID.A, pl.nE + 1, fun i => i * 1) := by
      show (pl.psID.A, pl.nE + 1, fun i => i * pl.psID.c) = _
      rw [N.hID1]
    exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_ed G N.C N.en hd (e ▸ hm))
  · have hm := mi 6 23 (by rw [hlen]; omega) (by omega)
    have e : sr2lnkrtTuChACTab (sr2lnkrtTuTLL1 h z B0 pl)[6] = (pl.psID.A, pl.nE + 1, fun i => i * 1) := by
      show (pl.psID.A, pl.nE + 1, fun i => i * pl.psID.c) = _
      rw [N.hID1]
    exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_ed G N.C N.ec hd (e ▸ hm))
  · have e := sr2lnkrtTuAsNU4_hdRec_eq h B0 pl.hdSr.p pl.hdSr.A _ _ N.hdSrv
    have hl : pl.hdSrL.length = sr2lnkrtTuAsTD4bHdSrW.length := by rw [← N.hdSrv]; simp
    show Sr2lnkrtTuNU4Stuff _ _ _ _ _ _ _ _ _ (sr2lnkrtTuAsTLRhd B0 pl.hdSr.p pl.hdSr.A pl.hdSrL) _
    rw [e]
    refine sr2lnkrtTuAsNU4_hdS' G N.hdSr (fun t ht => ?_)
    have this : _ ∧ _ ∧ (t.1 + t.2.1 ≤ pl.hdSr.A ∨ pl.hdSr.A + pl.hdSrL.length ≤ t.1) := hd t ht
    rw [hl] at this
    exact this
  · have hH := sr2lnkrtTuAsTM_hH (done0 := done0) hpw1 (fun t ht s hs => (h01 t ht).2.2 s hs) 24 25 (by omega) (by omega)
    exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_sr G N.sr (fun t ht => ⟨(hd t ht).2.1, (hd t ht).2.2⟩) hH)

/-- The first stage of the tail (old-style `Stuff`: it does not need the header invariant, it ESTABLISHES it). -/
theorem sr2lnkrtTuAsTM_ok1_head (N : Sr2lnkrtTuNum lim P h z d PB D B0 E Zb μ0 done0 Λ ks dg Dm pl pS pG) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 (sr2lnkrtTuAsTLRps h B0 pl.psEI 2) done0 := by
  obtain ⟨hpw1, hb1, h01⟩ := sr2lnkrtTuAsTM_facts1 N
  have hd := sr2lnkrtTuAsTM_hdone hpw1 hb1 h01 0 (by simp [sr2lnkrtTuTLL1])
  exact sr2lnkrtTuAsTL_ps N.G N.ps0 (by decide) (sr2lnkrtTuAsTM_hvex h _ _ _ 43 _ (by norm_num) N.ps0v) hd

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
Prefix `sr2lnkrtTuAsTM`. Layout facts for the sort and the second stage list (`_facts2`), `_ok2` (`ChAC_ok` of `sr2lnkrtTuTLL2` from the tables
`sorted :: restL1`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {numR numJ nPv : ℕ} {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz}
  {d PB D B0 E Zb : ℕ} {μ0 : ℕ → ℤ} {done0 : List Sr2lnkrtTuChATab} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}
  {pl : Sr2lnkrtTuTLPl numR numJ nPv} {pS pG : ℕ}

/-- The tables before the sort (`Sr` on top) are `Sr` :: rest. -/
theorem sr2lnkrtTuAsTM_split1 (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv)
    (done0 : List Sr2lnkrtTuChATab) :
    (sr2lnkrtTuTLL1 h z B0 pl).reverse.map sr2lnkrtTuChACTab ++ done0 =
      sr2lnkrtTuChACTab (sr2lnkrtTuAsTLRsr pl) ::
        ((sr2lnkrtTuTLL1 h z B0 pl).dropLast.reverse.map sr2lnkrtTuChACTab ++ done0) := rfl

theorem sr2lnkrtTuAsTM_split2 (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) (done2 : List Sr2lnkrtTuChATab) :
    (sr2lnkrtTuTLL2 B0 pl).reverse.map sr2lnkrtTuChACTab ++ done2 =
      sr2lnkrtTuChACTab (sr2lnkrtTuAsTLRrz B0 pl.rz.p pl.rz.A (pl.nLm * pl.nE + 1)) ::
        ((sr2lnkrtTuTLL2 B0 pl).dropLast.reverse.map sr2lnkrtTuChACTab ++ done2) := rfl

theorem sr2lnkrtTuAsTM_sr_mem (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) :
    sr2lnkrtTuAsTLRsr pl ∈ sr2lnkrtTuTLL1 h z B0 pl := by simp [sr2lnkrtTuTLL1]

/-- Facts for the sort and the second list. -/
theorem sr2lnkrtTuAsTM_facts2 (N : Sr2lnkrtTuNum lim P h z d PB D B0 E Zb μ0 done0 Λ ks dg Dm pl pS pG) :
    ((sr2lnkrtTuTLL2 B0 pl).map sr2lnkrtTuAsTMSl).Pairwise (fun a b => a.1 + a.2 ≤ b.1) ∧
    (∀ s ∈ sr2lnkrtTuTLL2 B0 pl, B0 + sr2lnkrtTuLayK ≤ s.A ∧ s.A + s.n ≤ E) ∧
    (∀ t ∈ sr2lnkrtTuAsTMSorted pl :: ((sr2lnkrtTuTLL1 h z B0 pl).dropLast.reverse.map sr2lnkrtTuChACTab ++ done0),
      B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧
      ∀ s ∈ sr2lnkrtTuTLL2 B0 pl, (t.1 + t.2.1 ≤ s.A ∨ s.A + s.n ≤ t.1)) ∧
    (pl.srA + 8 * pl.nE ≤ pl.ws ∧ B0 + sr2lnkrtTuLayK ≤ pl.srA ∧ pl.ws + 8 * pl.nE ≤ E) ∧
    (∀ t ∈ (sr2lnkrtTuTLL1 h z B0 pl).dropLast.reverse.map sr2lnkrtTuChACTab ++ done0,
      B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ pl.srA ∨ pl.srA + 8 * pl.nE ≤ t.1) ∧
        (t.1 + t.2.1 ≤ pl.ws ∨ pl.ws + 8 * pl.nE ≤ t.1)) := by
  have hpw := sr2lnkrtTuAsTM_all_pw N
  have hb := sr2lnkrtTuAsTM_all_b N
  unfold sr2lnkrtTuAsTMAll at hpw hb
  obtain ⟨hp1, hp2, hx⟩ := List.pairwise_append.1 hpw
  obtain ⟨hws2, hp2'⟩ := List.pairwise_cons.1 hp2
  have hSr : (pl.srA, 8 * pl.nE) ∈ (sr2lnkrtTuTLL1 h z B0 pl).map sr2lnkrtTuAsTMSl :=
    List.mem_map.2 ⟨_, sr2lnkrtTuAsTM_sr_mem h z B0 pl, rfl⟩
  have hbL2 : ∀ s ∈ sr2lnkrtTuTLL2 B0 pl, B0 + sr2lnkrtTuLayK ≤ s.A ∧ s.A + s.n ≤ E := fun s hs =>
    hb _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨s, hs, rfl⟩)))
  have hbL1 : ∀ s ∈ sr2lnkrtTuTLL1 h z B0 pl, B0 + sr2lnkrtTuLayK ≤ s.A ∧ s.A + s.n ≤ E := fun s hs =>
    hb _ (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩))
  have hbws := hb (pl.ws, 8 * pl.nE) (List.mem_append_right _ List.mem_cons_self)
  have hsw := hx _ hSr (pl.ws, 8 * pl.nE) List.mem_cons_self
  have hcross : ∀ s ∈ sr2lnkrtTuTLL1 h z B0 pl, ∀ s' ∈ sr2lnkrtTuTLL2 B0 pl, s.A + s.n ≤ s'.A :=
    fun s hs s' hs' => hx _ (List.mem_map.2 ⟨s, hs, rfl⟩) _
      (List.mem_cons_of_mem _ (List.mem_map.2 ⟨s', hs', rfl⟩))
  have hdrop : ∀ s ∈ (sr2lnkrtTuTLL1 h z B0 pl).dropLast, s.A + s.n ≤ pl.srA ∧ s.A + s.n ≤ pl.ws := by
    intro s hs
    have hsL := List.mem_of_mem_dropLast hs
    have hsr : s.A + s.n ≤ pl.srA := by
      have hp1' := hp1
      have : (sr2lnkrtTuTLL1 h z B0 pl) = (sr2lnkrtTuTLL1 h z B0 pl).dropLast ++ [sr2lnkrtTuAsTLRsr pl] := rfl
      rw [this, List.map_append, List.pairwise_append] at hp1'
      exact hp1'.2.2 _ (List.mem_map.2 ⟨s, hs, rfl⟩) (pl.srA, 8 * pl.nE) (by simp [sr2lnkrtTuAsTMSl, sr2lnkrtTuAsTLRsr])
    refine ⟨hsr, ?_⟩
    have := hx _ (List.mem_map.2 ⟨s, hsL, rfl⟩) (pl.ws, 8 * pl.nE) List.mem_cons_self
    exact this
  refine ⟨hp2', hbL2, ?_, ⟨hsw, (hbL1 _ (sr2lnkrtTuAsTM_sr_mem h z B0 pl)).1, hbws.2⟩, ?_⟩
  · intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · obtain ⟨b1, b2⟩ := hbL1 _ (sr2lnkrtTuAsTM_sr_mem h z B0 pl)
      refine ⟨b1, b2, fun s hs => Or.inl ?_⟩
      have := hcross _ (sr2lnkrtTuAsTM_sr_mem h z B0 pl) s hs
      exact this
    · rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
        have hsL := List.mem_of_mem_dropLast (List.mem_reverse.1 hs)
        obtain ⟨b1, b2⟩ := hbL1 s hsL
        exact ⟨b1, b2, fun s' hs' => Or.inl (hcross s hsL s' hs')⟩
      · obtain ⟨b1, b2⟩ := N.d0b t ht
        refine ⟨b1, b2, fun s hs => ?_⟩
        exact N.d0d t ht (sr2lnkrtTuAsTMSl s) (by
          rw [sr2lnkrtTuAsTM_slots h z B0 pl N.G.hnTz]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨s, hs, rfl⟩)))
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
      have hsL := List.mem_of_mem_dropLast (List.mem_reverse.1 hs)
      obtain ⟨b1, b2⟩ := hbL1 s hsL
      obtain ⟨d1, d2⟩ := hdrop s (List.mem_reverse.1 hs)
      exact ⟨b1, b2, Or.inl d1, Or.inl d2⟩
    · obtain ⟨b1, b2⟩ := N.d0b t ht
      refine ⟨b1, b2, ?_, ?_⟩
      · exact N.d0d t ht (pl.srA, 8 * pl.nE) (by
          rw [sr2lnkrtTuAsTM_slots h z B0 pl N.G.hnTz]
          exact List.mem_append_left _ hSr)
      · exact N.d0d t ht (pl.ws, 8 * pl.nE) (by
          rw [sr2lnkrtTuAsTM_slots h z B0 pl N.G.hnTz]
          exact List.mem_append_right _ List.mem_cons_self)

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
Prefix `sr2lnkrtTuAsTM`. `_sort` (sort `Meets` with post `Holds (sorted :: restL1)`), `_ok2` (`ChAC_ok` of the second list), `_gsSc` (scatter).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {numR numJ nPv : ℕ} {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz}
  {d PB D B0 E Zb : ℕ} {μ0 : ℕ → ℤ} {done0 : List Sr2lnkrtTuChATab} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}
  {pl : Sr2lnkrtTuTLPl numR numJ nPv} {pS pG : ℕ}

theorem sr2lnkrtTuAsTM_sort (N : Sr2lnkrtTuNum lim P h z d PB D B0 E Zb μ0 done0 Λ ks dg Dm pl pS pG) :
    Sr2lnkrtTuChASeqOk lim.word [(pl.nE : ℤ), (8 : ℤ), (pl.srA : ℤ), (pl.ws : ℤ)] ∧
    (∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ →
      Sr2lnkrtTuChACHolds μ ((sr2lnkrtTuTLL1 h z B0 pl).reverse.map sr2lnkrtTuChACTab ++ done0) →
      Sr2lnkrtTuNU4Hdr h B0 μ →
      Meets lim P pS (d + 1) [(pl.nE : ℤ), (8 : ℤ), (pl.srA : ℤ), (pl.ws : ℤ)] μ
        (500 * ((pl.nE + 1) * (Nat.log 2 pl.nE + 1) * (8 + 1))) fun _ μ' =>
        Sr2lnkrtTuExt PB D B0 E μ0 μ' ∧
          Sr2lnkrtTuChACHolds μ' (sr2lnkrtTuAsTMSorted pl ::
            ((sr2lnkrtTuTLL1 h z B0 pl).dropLast.reverse.map sr2lnkrtTuChACTab ++ done0)) ∧ Sr2lnkrtTuNU4Hdr h B0 μ') := by
  obtain ⟨_, _, _, ⟨hab, hKs, hwsE⟩, hrest⟩ := sr2lnkrtTuAsTM_facts2 N
  have G := N.G
  have hz := N.eg.znE
  have hsp := G.hsp
  have hEPB := G.hEPB
  have hbs : pl.srA + 8 * pl.nE ≤ E := by
    have := sr2lnkrtTuAsTM_all_b N (pl.srA, 8 * pl.nE) (by
      unfold sr2lnkrtTuAsTMAll
      exact List.mem_append_left _ (List.mem_map.2 ⟨_, sr2lnkrtTuAsTM_sr_mem h z B0 pl, rfl⟩))
    exact this.2
  refine sr2lnkrtTuAsNU4_sortI (h := h) (lim := lim) (P := P) (p := pS) (d := d) (PB := PB) (D := D) (B0 := B0) (E := E)
    (μ0 := μ0) (done := (sr2lnkrtTuTLL1 h z B0 pl).reverse.map sr2lnkrtTuChACTab ++ done0)
    (rest := (sr2lnkrtTuTLL1 h z B0 pl).dropLast.reverse.map sr2lnkrtTuChACTab ++ done0) (m := pl.nE) (a := pl.srA)
    (ws := pl.ws) (sr2lnkrtTuEwRow pl.lab pl.π pl.F pl.nP) pl.ER (sr2lnkrtTuAsTMRows pl) N.hpS N.hStd
    (by simp [sr2lnkrtTuAsTMRows]) (fun r hr => ?_) N.hER (fun e _ => by simp [sr2lnkrtTuEwRow]) ?_ (by omega)
    (by omega) (G.le (by omega)) G.eight_le (G.le (by omega)) (G.le (by omega)) (G.le (by omega))
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega) (by omega) hEPB ?_
  · simp only [sr2lnkrtTuAsTMRows, List.mem_map] at hr
    obtain ⟨c, _, rfl⟩ := hr
    exact sr2lnkrtTuTlSortRow_len _ _ _ _ _
  · intro μ _ hh
    refine sr2lnkrtTuTlSort_in pl.lab pl.π pl.F pl.nP pl.xq ?_
    intro c hc f hf
    have hmem : sr2lnkrtTuChACTab (sr2lnkrtTuAsTLRsr pl) ∈
        (sr2lnkrtTuTLL1 h z B0 pl).reverse.map sr2lnkrtTuChACTab ++ done0 := by
      rw [sr2lnkrtTuAsTM_split1]; exact List.mem_cons_self
    have := hh _ hmem (8 * c + f) (by show 8 * c + f < 8 * pl.nE; omega)
    have e : pl.srA + 8 * c + f = pl.srA + (8 * c + f) := by omega
    rw [e]
    refine (this : μ (pl.srA + (8 * c + f)) = _).trans ?_
    show (((sr2lnkrtTuEwRow pl.lab pl.π pl.F pl.nP (pl.xq ((8 * c + f) / 8))).getD ((8 * c + f) % 8) 0 : ℕ) : ℤ) = _
    have e1 : (8 * c + f) / 8 = c := by omega
    have e2 : (8 * c + f) % 8 = f := by omega
    rw [e1, e2]
  · intro t ht
    obtain ⟨_, _, h1, h2⟩ := hrest t ht
    refine ⟨?_, ?_, ?_⟩
    · rw [sr2lnkrtTuAsTM_split1]; exact List.mem_cons_of_mem _ ht
    · rcases h1 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    · rcases h2 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)

set_option maxHeartbeats 16000000 in
/-- **The second stage list is `ChAC_ok`** (tables `sorted :: restL1`). -/
theorem sr2lnkrtTuAsTM_ok2 (N : Sr2lnkrtTuNum lim P h z d PB D B0 E Zb μ0 done0 Λ ks dg Dm pl pS pG) :
    Sr2lnkrtTuNU4C_ok (Sr2lnkrtTuNU4Hdr h B0) lim P d PB D B0 E μ0 (sr2lnkrtTuTLL2 B0 pl)
      (sr2lnkrtTuAsTMSorted pl :: ((sr2lnkrtTuTLL1 h z B0 pl).dropLast.reverse.map sr2lnkrtTuChACTab ++ done0)) := by
  obtain ⟨hpw2, hb2, h02, _, _⟩ := sr2lnkrtTuAsTM_facts2 N
  have G := N.G
  refine sr2lnkrtTuAsNU4_ok_of _ _ fun k hk => ?_
  have hd := sr2lnkrtTuAsTM_hdone hpw2 hb2 h02 k hk
  have hlen : (sr2lnkrtTuTLL2 B0 pl).length = 5 := rfl
  rw [hlen] at hk
  have mi : ∀ i k' (hi : i < (sr2lnkrtTuTLL2 B0 pl).length), i < k' →
      sr2lnkrtTuChACTab (sr2lnkrtTuTLL2 B0 pl)[i] ∈ sr2lnkrtTuTLDn (sr2lnkrtTuTLL2 B0 pl) k'
        (sr2lnkrtTuAsTMSorted pl :: ((sr2lnkrtTuTLL1 h z B0 pl).dropLast.reverse.map sr2lnkrtTuChACTab ++ done0)) :=
    fun i k' hi hik => sr2lnkrtTuAsTM_memIdx hik hi
  have hmS : ∀ k', sr2lnkrtTuAsTMSorted pl ∈ sr2lnkrtTuTLDn (sr2lnkrtTuTLL2 B0 pl) k'
      (sr2lnkrtTuAsTMSorted pl :: ((sr2lnkrtTuTLL1 h z B0 pl).dropLast.reverse.map sr2lnkrtTuChACTab ++ done0)) :=
    fun k' => sr2lnkrtTuAsTM_memDone0 List.mem_cons_self
  have hbEt := hb2 (sr2lnkrtTuAsTLRhd B0 pl.hdEt.p pl.hdEt.A (sr2lnkrtTuAsTLHdEt pl)) (by simp [sr2lnkrtTuTLL2])
  have hbGs := hb2 (sr2lnkrtTuAsTLRhd B0 pl.hdGs.p pl.hdGs.A (sr2lnkrtTuAsTLHdGs pl)) (by simp [sr2lnkrtTuTLL2])
  have hv : ∀ s ∈ sr2lnkrtTuTLL2 B0 pl, Sr2lnkrtTuNU4HvOk h B0 s := by
    intro s hs
    refine ⟨(hb2 s hs).1, ?_⟩
    simp only [sr2lnkrtTuTLL2, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, Or.inl (by simp [sr2lnkrtTuAsTLRhd])⟩
    · exact Or.inr hbEt.1
    · exact Or.inl ⟨rfl, Or.inl (by simp [sr2lnkrtTuAsTLRhd])⟩
    · exact Or.inr hbGs.1
    · exact Or.inl ⟨rfl, Or.inl (by simp [sr2lnkrtTuAsTLRrz])⟩
  have hv' : ∀ k (hk : k < (sr2lnkrtTuTLL2 B0 pl).length), Sr2lnkrtTuNU4HvOk h B0 (sr2lnkrtTuTLL2 B0 pl)[k] :=
    fun k hk => hv _ (List.getElem_mem hk)
  interval_cases k
  · have e := sr2lnkrtTuAsNU4_hdRec_eq h B0 pl.hdEt.p pl.hdEt.A _ _ N.hdEtv
    have hl : (sr2lnkrtTuAsTLHdEt pl).length = sr2lnkrtTuAsTD4bHdEtW.length := by rw [← N.hdEtv]; simp
    show Sr2lnkrtTuNU4Stuff _ _ _ _ _ _ _ _ _ (sr2lnkrtTuAsTLRhd B0 pl.hdEt.p pl.hdEt.A (sr2lnkrtTuAsTLHdEt pl)) _
    rw [e]
    refine sr2lnkrtTuAsNU4_hdS' G N.hdEt (fun t ht => ?_)
    have this : _ ∧ _ ∧ (t.1 + t.2.1 ≤ pl.hdEt.A ∨ pl.hdEt.A + (sr2lnkrtTuAsTLHdEt pl).length ≤ t.1) := hd t ht
    rw [hl] at this
    exact this
  · have hH := sr2lnkrtTuAsTM_hH hpw2 (fun t ht s hs => (h02 t ht).2.2 s hs) 0 1 (by omega) (by omega)
    exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_et G N.et (fun t ht => ⟨(hd t ht).2.1, (hd t ht).2.2⟩) hH
      (mi 0 1 (by rw [hlen]; omega) (by omega)) (hmS 1))
  · have e := sr2lnkrtTuAsNU4_hdRec_eq h B0 pl.hdGs.p pl.hdGs.A _ _ N.hdGsv
    have hl : (sr2lnkrtTuAsTLHdGs pl).length = sr2lnkrtTuAsTD4bHdGsW.length := by rw [← N.hdGsv]; simp
    show Sr2lnkrtTuNU4Stuff _ _ _ _ _ _ _ _ _ (sr2lnkrtTuAsTLRhd B0 pl.hdGs.p pl.hdGs.A (sr2lnkrtTuAsTLHdGs pl)) _
    rw [e]
    refine sr2lnkrtTuAsNU4_hdS' G N.hdGs (fun t ht => ?_)
    have this : _ ∧ _ ∧ (t.1 + t.2.1 ≤ pl.hdGs.A ∨ pl.hdGs.A + (sr2lnkrtTuAsTLHdGs pl).length ≤ t.1) := hd t ht
    rw [hl] at this
    exact this
  · have hH := sr2lnkrtTuAsTM_hH hpw2 (fun t ht s hs => (h02 t ht).2.2 s hs) 2 3 (by omega) (by omega)
    exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_gsSt G N.gsSt (fun t ht => ⟨(hd t ht).2.1, (hd t ht).2.2⟩) hH
      (mi 2 3 (by rw [hlen]; omega) (by omega)) (hmS 3))
  · exact sr2lnkrtTuAsNU4_stuff_of G.hEPB (hv' _ (by rw [hlen]; omega)) (sr2lnkrtTuAsTL_rz G N.rz hd)

set_option maxHeartbeats 16000000 in
/-- **The RPB scatter.** -/
theorem sr2lnkrtTuAsTM_gsSc (N : Sr2lnkrtTuNum lim P h z d PB D B0 E Zb μ0 done0 Λ ks dg Dm pl pS pG) :
    Sr2lnkrtTuChASeqOk lim.word (sr2lake3sStArgs pl.rz.A pl.nE pl.hdGs.A PB []) ∧
    (∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ →
      Sr2lnkrtTuChACHolds μ ((sr2lnkrtTuTLL2 B0 pl).reverse.map sr2lnkrtTuChACTab ++
        (sr2lnkrtTuAsTMSorted pl :: ((sr2lnkrtTuTLL1 h z B0 pl).dropLast.reverse.map sr2lnkrtTuChACTab ++ done0))) →
      Meets lim P pG (d + 1) (sr2lake3sStArgs pl.rz.A pl.nE pl.hdGs.A PB []) μ (sr2lnkrtTuXsT pl.nE 800) fun r μ' =>
        r = 0 ∧ Sr2lnkrtTuExt PB D B0 E μ0 μ' ∧ Sr2lnkrtTuChACHolds μ' (sr2lnkrtTuAsTMDone h z B0 pl done0) ∧
          ∀ x < pl.nLm * pl.nE + 1, μ' (pl.rz.A + x) =
            sr2lnkrtTuSvC (sr2lnkrtTuGsAd (sr2lnkrtTuAsTLRowOf pl) pl.nLm pl.nE)
              (fun i => ((sr2lnkrtTuAsTLRowOf pl i 2 : ℕ) : ℤ)) (fun _ => 0) pl.nE x) := by
  obtain ⟨q₁, q₂, iDiv, iPow, iLog, hp, hq1, hq2, hdiv, hpow, hlog, hD1, hD2⟩ := N.gsSc
  obtain ⟨hpw2, hb2, h02, _, _⟩ := sr2lnkrtTuAsTM_facts2 N
  have G := N.G
  have hl5 : (sr2lnkrtTuTLL2 B0 pl).length = 5 := rfl
  have hsp := G.hsp
  have hEPB := G.hEPB
  have hd4 := sr2lnkrtTuAsTM_hdone hpw2 hb2 h02 4 (by rw [hl5]; omega)
  have hmI : ∀ i k' (hi : i < (sr2lnkrtTuTLL2 B0 pl).length), i < k' →
      sr2lnkrtTuChACTab (sr2lnkrtTuTLL2 B0 pl)[i] ∈ sr2lnkrtTuTLDn (sr2lnkrtTuTLL2 B0 pl) k'
        (sr2lnkrtTuAsTMSorted pl :: ((sr2lnkrtTuTLL1 h z B0 pl).dropLast.reverse.map sr2lnkrtTuChACTab ++ done0)) :=
    fun i k' hi hik => sr2lnkrtTuAsTM_memIdx hik hi
  have hbz := hb2 (sr2lnkrtTuAsTLRrz B0 pl.rz.p pl.rz.A (pl.nLm * pl.nE + 1)) (by simp [sr2lnkrtTuTLL2])
  have hbg := hb2 (sr2lnkrtTuAsTLRgs pl) (by simp [sr2lnkrtTuTLL2])
  have hbh := hb2 (sr2lnkrtTuAsTLRhd B0 pl.hdGs.p pl.hdGs.A (sr2lnkrtTuAsTLHdGs pl)) (by simp [sr2lnkrtTuTLL2])
  have hzE := N.gsSt.hnZ
  have hbz1 : B0 + sr2lnkrtTuLayK ≤ pl.rz.A := hbz.1
  have hbz2 : pl.rz.A + (pl.nLm * pl.nE + 1) ≤ E := hbz.2
  have hbg2 : pl.gsA + pl.nE ≤ E := hbg.2
  have hbh2 : pl.hdGs.A + 4 ≤ E := hbh.2
  have hdone3 : ∀ t ∈ (sr2lnkrtTuTLL2 B0 pl).reverse.map sr2lnkrtTuChACTab ++
      (sr2lnkrtTuAsTMSorted pl :: ((sr2lnkrtTuTLL1 h z B0 pl).dropLast.reverse.map sr2lnkrtTuChACTab ++ done0)),
      t.1 + t.2.1 ≤ E := by
    intro t ht
    rw [sr2lnkrtTuAsTM_split2] at ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hbz2
    · exact (hd4 t ht).2.1
  refine sr2lnkrtTuAsG4_gsSc (lim := lim) (P := P) (p := pG) (d := d) (q₁ := q₁) (q₂ := q₂) (iDiv := iDiv)
    (iPow := iPow) (iLog := iLog) (PB := PB) (D := D) (B0 := B0) (E := E) (μ0 := μ0)
    (done := (sr2lnkrtTuTLL2 B0 pl).reverse.map sr2lnkrtTuChACTab ++
      (sr2lnkrtTuAsTMSorted pl :: ((sr2lnkrtTuTLL1 h z B0 pl).dropLast.reverse.map sr2lnkrtTuChACTab ++ done0)))
    (rest := sr2lnkrtTuAsTMDone h z B0 pl done0) (z := fun _ => 0) hp hq1 hq2 hdiv hpow hlog
    (n := pl.nE) (H := pl.hdGs.A) (REC := pl.srA) (nLm := pl.nLm) (STA := pl.gsA) (A := pl.rz.A)
    (sr2lnkrtTuAsTLRowOf pl) hEPB (by omega) hD1 hD2 hsp G.sw (G.le (by omega)) (by omega) (by have := G.hd; omega)
    ⟨by omega, hbz2⟩ (by omega) ?_ (fun _ => rfl) ?_ ?_ ?_ ?_
  · rw [sr2lnkrtTuAsTM_split2]; exact List.mem_cons_self
  · intro t ht
    have ht' : t ∈ sr2lnkrtTuTLDn (sr2lnkrtTuTLL2 B0 pl) 4
        (sr2lnkrtTuAsTMSorted pl :: ((sr2lnkrtTuTLL1 h z B0 pl).dropLast.reverse.map sr2lnkrtTuChACTab ++ done0)) := ht
    obtain ⟨_, _, hdj⟩ := hd4 t ht'
    refine ⟨?_, hdj, hdj⟩
    rw [sr2lnkrtTuAsTM_split2]; exact List.mem_cons_of_mem _ ht
  · intro t ht
    have ht' : t ∈ sr2lnkrtTuTLDn (sr2lnkrtTuTLL2 B0 pl) 4
        (sr2lnkrtTuAsTMSorted pl :: ((sr2lnkrtTuTLL1 h z B0 pl).dropLast.reverse.map sr2lnkrtTuChACTab ++ done0)) := ht
    have := (hd4 t ht').2.1
    omega
  · intro μ hx hh
    have hmH : (pl.hdGs.A, 4, fun i => [pl.srA, pl.gsA, pl.nLm, pl.nE].getD i 0) ∈
        (sr2lnkrtTuTLL2 B0 pl).reverse.map sr2lnkrtTuChACTab ++
        (sr2lnkrtTuAsTMSorted pl :: ((sr2lnkrtTuTLL1 h z B0 pl).dropLast.reverse.map sr2lnkrtTuChACTab ++ done0)) :=
      hmI 2 5 (by rw [hl5]; omega) (by omega)
    have hmR : sr2lnkrtTuAsTMSorted pl ∈ (sr2lnkrtTuTLL2 B0 pl).reverse.map sr2lnkrtTuChACTab ++
        (sr2lnkrtTuAsTMSorted pl :: ((sr2lnkrtTuTLL1 h z B0 pl).dropLast.reverse.map sr2lnkrtTuChACTab ++ done0)) :=
      sr2lnkrtTuAsTM_memDone0 (L := sr2lnkrtTuTLL2 B0 pl) (k := 5) List.mem_cons_self
    have m2 := hmI 2 4 (by rw [hl5]; omega) (by omega)
    have mS : sr2lnkrtTuAsTMSorted pl ∈ sr2lnkrtTuTLDn (sr2lnkrtTuTLL2 B0 pl) 4
        (sr2lnkrtTuAsTMSorted pl :: ((sr2lnkrtTuTLL1 h z B0 pl).dropLast.reverse.map sr2lnkrtTuChACTab ++ done0)) :=
      sr2lnkrtTuAsTM_memDone0 List.mem_cons_self
    exact sr2lnkrtTuAsTL_gsM hh hEPB (by omega) (G.le (by omega)) hmH hmR hdone3 (hd4 _ m2).2.2 (hd4 _ mS).2.2 hbg2
      N.gsSt.hrowW (G.le (by have := N.gsSt.hnLm; omega))
      (G.le (by omega))
  · intro μ hx hh i hi
    have m3 := hmI 3 5 (by rw [hl5]; omega) (by omega)
    have m3' := hmI 3 4 (by rw [hl5]; omega) (by omega)
    have := hh _ m3 i hi
    have hdj := (hd4 _ m3').2.2
    refine ⟨this, ?_⟩
    rcases hdj with h1 | h1
    · left; have : i < pl.nE := hi; have h1' : pl.gsA + pl.nE ≤ pl.rz.A := h1
      show pl.gsA + i < pl.rz.A; omega
    · right; have h1' : pl.rz.A + (pl.nLm * pl.nE + 1) ≤ pl.gsA := h1
      show pl.rz.A + (pl.nLm * pl.nE + 1) ≤ pl.gsA + i; omega

end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2lnkrtTuAsTM`. **`sr2lnkrtTuTail_ok`**: from `Sr2lnkrtTuNum` and a continuation `hfin` (the code `fin` after the tail, run from any memory with
`Ext`, `Holds (sr2lnkrtTuAsTMDone h z B0 pl done0)` and the scatter fact), the statement `sr2lnkrtTuAsTMStmt` (L1 stage calls, sort call, L2 stage calls,
scatter call, `fin`) ends in time `sr2lnkrtTuAsTMT PB pl Tfin` from every memory with `Ext` and `Holds done0`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {numR numJ nPv : ℕ}


/-- The total time. -/
def sr2lnkrtTuAsTMT (PB : ℕ) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv)
    (Tfin : ℕ) : ℕ :=
  sr2lnkrtTuAsTLT PB ([(pl.nE : ℤ), (8 : ℤ), (pl.srA : ℤ), (pl.ws : ℤ)].length + 2 +
    500 * ((pl.nE + 1) * (Nat.log 2 pl.nE + 1) * (8 + 1)) +
    sr2lnkrtTuAsTLT PB ((sr2lake3sStArgs pl.rz.A pl.nE pl.hdGs.A PB []).length + 2 + sr2lnkrtTuXsT pl.nE 800 + Tfin)
      (sr2lnkrtTuTLL2 B0 pl)) (sr2lnkrtTuTLL1 h z B0 pl)

variable {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz}
  {d PB D B0 E Zb : ℕ} {μ0 : ℕ → ℤ} {done0 : List Sr2lnkrtTuChATab} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}
  {pl : Sr2lnkrtTuTLPl numR numJ nPv} {pS pG : ℕ}


end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: the local-argument stage chain (`ModSr2LayNestedKindRamTuAsTD2`)

Prefix `sr2lnkrtTuAsTD`. Agent TD. New file; touches nothing.

The writer body is `prologue ;; call p0 [v j00,..] ;; call p1 [v j10, ..] ;; .. ;; fin`: a stage call passes the CURRENT VALUES OF LOCALS (`.var j`),
so the call arguments are runtime values computed by the prologue (or read from memory by a `set j (load ..)` between stages).
* `Sr2lnkrtTuAsTDStg = ℕ × List ℕ × ℕ` : procedure index, argument LOCAL INDICES (all `≠ 0`: the call result goes to local 0), time.
* `sr2lnkrtTuAsTDBody`, `sr2lnkrtTuAsTDTime` (`Σ (js.length + 2 + T_i)`; a `var` costs 1, and is always `Safe`, so NO word bound on args is needed at the call:
  the word bound lives in the prologue's `set`s).
* **`sr2lnkrtTuAsTD_chain`**: invariant `Inv : ℕ → locals → memory → Prop`. Stage `i` hypothesis `hst`: from `Inv (k+i) loc μ` there are `args` with `js.map loc = args`,
  a `Meets` of the stage on `args`, and every post state gives `Inv (k+i+1) (update loc 0 r) μ'`. So the existing stage `Meets` lemmas (args = `sr2lake3sStArgs ..` by hypothesis) are reused:
  discharge `js.map loc = args` from the prologue post (`Sr2lnkrtTuAsTDLocs`).
* **`sr2lnkrtTuAsTD_last`**: the final bare call returning the callee result in local 0 (back end, `TEND`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A stage: procedure index, argument local indices, time. -/
abbrev Sr2lnkrtTuAsTDStg := ℕ × List ℕ × ℕ

/-- The call of stage `p` passing locals `js`, result into local 0. -/
def sr2lnkrtTuAsTDCall (p : ℕ) (js : List ℕ) : Stmt := .call p (js.map Expr.var) 0

/-- The locals `js` hold the values `args`. -/
def Sr2lnkrtTuAsTDLocs (loc : ℕ → ℤ) (js : List ℕ) (args : List ℤ) : Prop := js.map loc = args



theorem sr2lnkrtTuAsTD_cost (js : List ℕ) : ((js.map Expr.var).map Expr.cost).sum = js.length := by
  induction js with
  | nil => rfl
  | cons a l ih => simp [Expr.cost] at ih ⊢; omega

theorem sr2lnkrtTuAsTD_safe {lim : Limits} (js : List ℕ) {loc μ : ℕ → ℤ} {args : List ℤ}
    (h : Sr2lnkrtTuAsTDLocs loc js args) :
    (∀ e ∈ js.map Expr.var, e.Safe lim ⟨loc, μ⟩) ∧ (js.map Expr.var).map (·.val ⟨loc, μ⟩) = args := by
  constructor
  · intro e he
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
    simp [Expr.Safe]
  · rw [← h, List.map_map]
    exact List.map_congr_left fun j _ => by simp [Expr.val]

/-- A final bare call returning the callee's result in local 0. -/
theorem sr2lnkrtTuAsTD_last {lim : Limits} {P : Program} {d p T1 : ℕ} {js : List ℕ} {args : List ℤ}
    {loc μ : ℕ → ℤ} {R1 : ℤ → (ℕ → ℤ) → Prop} {Q : State → Prop}
    (hl : Sr2lnkrtTuAsTDLocs loc js args) (hst : Meets lim P p (d + 1) args μ T1 R1)
    (hd : d < lim.depth) (ht : ∀ r μ', R1 r μ' → Q ⟨Function.update loc 0 r, μ'⟩) :
    Ends lim P d (sr2lnkrtTuAsTDCall p js) ⟨loc, μ⟩ (js.length + 2 + T1) Q := by
  refine Ends.callLast (args := js.map Expr.var) hst ht (sr2lnkrtTuAsTD_safe js hl) hd ?_
  rw [sr2lnkrtTuAsTD_cost]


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
# Nested kind RAM, wTups package: local-argument stage calls, driver (`ModSr2LayNestedKindRamTuAsGY2`)

Prefix `sr2lnkrtTuAsGY`. Agent GY1, 2026-12-24. New file; touches nothing.
Local-args analogues of `sr2lnkrtTuAsTLStmt/_tail` (TL0) with `Ends` instead of `ChATail`.
A call is `sr2lnkrtTuAsTDCall p js` (`js` = argument LOCAL INDICES, all `≠ 0`); the entry locals `loc` are fixed
except for local 0 (call results): hypothesis `Sr2lnkrtTuAsGYLocs PB loc L J` = for every stage `s` with index list `j`,
`Sr2lnkrtTuAsTDLocs loc j (sr2lake3sStArgs s.A s.n s.H PB s.hv)` and `0 ∉ j`.
* `sr2lnkrtTuAsGY_cons`: one stage then a tail (`Ends`, state `⟨update loc 0 r, μ'⟩` after the call).
* `sr2lnkrtTuAsGYStmt PB fin L J`, time `sr2lnkrtTuAsTLT PB Tfin L` (unchanged).
* `sr2lnkrtTuAsGY_tail`: from `Sr2lnkrtTuChAC_ok .. L done` (UNCHANGED, reuses every stage lemma) and `Locs`, the call chain then `fin`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsGY_cons {lim : Limits} {P : Program} {d p T1 T2 : ℕ} {js : List ℕ} {args : List ℤ}
    {loc μ : ℕ → ℤ} {R1 : ℤ → (ℕ → ℤ) → Prop} {s : Stmt} {Q : State → Prop}
    (hl : Sr2lnkrtTuAsTDLocs loc js args) (hm : Meets lim P p (d + 1) args μ T1 R1) (hd : d < lim.depth)
    (ht : ∀ r μ', R1 r μ' → Ends lim P d s ⟨Function.update loc 0 r, μ'⟩ T2 Q) :
    Ends lim P d (sr2lnkrtTuAsTDCall p js ;; s) ⟨loc, μ⟩ (args.length + 2 + T1 + T2) Q := by
  have hlen : js.length = args.length := by rw [← hl]; simp
  refine Ends.callThen (args := js.map Expr.var) hm (fun r μ' hr => ?_)
    (sr2lnkrtTuAsTD_safe js hl) hd ?_
  · refine (ht r μ' hr).mono ?_ fun _ h => h
    rw [sr2lnkrtTuAsTD_cost]; omega
  · rw [sr2lnkrtTuAsTD_cost]; omega

/-- Stage `s` with index list `j`: the locals hold the arguments. -/
def Sr2lnkrtTuAsGYLocs (PB : ℕ) (loc : ℕ → ℤ) : List Sr2lnkrtTuChAStg → List (List ℕ) → Prop
  | [], [] => True
  | s :: L, j :: J => Sr2lnkrtTuAsTDLocs loc j (sr2lake3sStArgs s.A s.n s.H PB s.hv) ∧ 0 ∉ j ∧
      Sr2lnkrtTuAsGYLocs PB loc L J
  | _, _ => False

/-- The calls of the stages (local arguments), then `fin`. -/
def sr2lnkrtTuAsGYStmt (fin : Stmt) : List Sr2lnkrtTuChAStg → List (List ℕ) → Stmt
  | s :: L, j :: J => sr2lnkrtTuAsTDCall s.p j ;; sr2lnkrtTuAsGYStmt fin L J
  | _, _ => fin

theorem sr2lnkrtTuAsGYLocs_update {PB : ℕ} {loc : ℕ → ℤ} (r : ℤ) :
    ∀ {L : List Sr2lnkrtTuChAStg} {J : List (List ℕ)}, Sr2lnkrtTuAsGYLocs PB loc L J →
      Sr2lnkrtTuAsGYLocs PB (Function.update loc 0 r) L J
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | s :: L, j :: J, ⟨h1, h0, h2⟩ => by
    refine ⟨?_, h0, sr2lnkrtTuAsGYLocs_update r h2⟩
    unfold Sr2lnkrtTuAsTDLocs at h1 ⊢
    rw [← h1]
    refine List.map_congr_left fun x hx => ?_
    have : x ≠ 0 := fun e => h0 (e ▸ hx)
    simp [Function.update_of_ne this]

theorem sr2lnkrtTuAsGYLocs_congr {PB : ℕ} {loc loc' : ℕ → ℤ} (hc : ∀ x, x ≠ 0 → loc' x = loc x) :
    ∀ {L : List Sr2lnkrtTuChAStg} {J : List (List ℕ)}, Sr2lnkrtTuAsGYLocs PB loc L J →
      Sr2lnkrtTuAsGYLocs PB loc' L J
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | s :: L, j :: J, ⟨h1, h0, h2⟩ => by
    refine ⟨?_, h0, sr2lnkrtTuAsGYLocs_congr hc h2⟩
    unfold Sr2lnkrtTuAsTDLocs at h1 ⊢
    rw [← h1]
    refine List.map_congr_left fun x hx => ?_
    have : x ≠ 0 := fun e => h0 (e ▸ hx)
    exact hc x this

/-- **The tail with local arguments.** -/
theorem sr2lnkrtTuAsGY_tail {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {fin : Stmt} {Tfin : ℕ} {Q : State → Prop} (hd : d < lim.depth) :
    ∀ (L : List Sr2lnkrtTuChAStg) (done : List Sr2lnkrtTuChATab) (J : List (List ℕ)) (loc : ℕ → ℤ),
      Sr2lnkrtTuAsGYLocs PB loc L J →
      Sr2lnkrtTuChAC_ok lim P d PB D B0 E μ0 L done →
      (∀ loc', (∀ x, x ≠ 0 → loc' x = loc x) → ∀ μ', Sr2lnkrtTuExt PB D B0 E μ0 μ' →
        Sr2lnkrtTuChACHolds μ' (L.reverse.map sr2lnkrtTuChACTab ++ done) →
        Ends lim P d fin ⟨loc', μ'⟩ Tfin Q) →
      ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Ends lim P d (sr2lnkrtTuAsGYStmt fin L J) ⟨loc, μ⟩ (sr2lnkrtTuAsTLT PB Tfin L) Q := by
  intro L
  induction L with
  | nil =>
    intro done J loc hl _ hF μ hx hh
    cases J with
    | cons _ _ => exact hl.elim
    | nil =>
      simpa [sr2lnkrtTuAsGYStmt, sr2lnkrtTuAsTLT] using hF loc (fun _ _ => rfl) μ hx (by simpa using hh)
  | cons s L ih =>
    intro done J loc hl hok hF μ hx hh
    cases J with
    | nil => exact hl.elim
    | cons j J =>
      obtain ⟨hl1, hl0, hl2⟩ := hl
      obtain ⟨hS, hargs, hA, hH, hdis, hrest⟩ := hok
      have hm := hS μ hx hh
      simp only [sr2lnkrtTuAsGYStmt, sr2lnkrtTuAsTLT]
      refine sr2lnkrtTuAsGY_cons (T2 := sr2lnkrtTuAsTLT PB Tfin L) hl1 hm hd (fun r μ' hR => ?_)
      have hx' : Sr2lnkrtTuExt PB D B0 E μ0 μ' := sr2lnkrtTuInCh_ext hx hA hH hR
      have hh' := sr2lnkrtTuChAC_holds_step hdis hh hR
      refine ih _ J (Function.update loc 0 r) (sr2lnkrtTuAsGYLocs_update r hl2) hrest ?_ μ' hx' hh'
      intro loc'' hc μ'' hx'' hh''
      refine hF loc'' (fun x hx0 => by rw [hc x hx0, Function.update_of_ne hx0]) μ'' hx'' (fun t ht i hi => hh'' t ?_ i hi)
      simpa [List.reverse_cons, List.map_append, List.append_assoc] using ht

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
# Nested kind RAM, wTups package: prologue glue, interface (`ModSr2LayNestedKindRamTuAsTD8a`)

Prefix `sr2lnkrtTuAsTD8`. Agent TD8, 2026-12-24.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light




/-- Header word `s` (`3 ≤ s < 99`) -> local index. Frame base `c`; `jFR jPOOL` = argument locals of `FR`, `POOL`. -/
def sr2lnkrtTuAsTD8HW (c jFR jPOOL s : ℕ) : ℕ :=
  if s = 3 then c else if s = 4 then c + 4 else if s = 5 then c + 5 else if s = 6 then jFR
  else if s = 7 then c + 6 else if s = 8 then c + 7 else if s = 9 then c + 8 else if s = 10 then c + 46
  else if s = 11 then c + 35 else if s = 12 then c + 10 else if s = 13 then c + 18 else if s = 14 then c + 47
  else if s = 15 then c + 36 else if s = 16 then c + 9 else if s = 17 then c + 14 else if s = 18 then c + 15
  else if s = 19 then c + 52 else if s = 20 then c + 11 else if s = 21 then c + 38 else if s = 22 then c + 19
  else if s = 23 then jPOOL else if s = 24 then c + 45 else if s = 25 then c + 39 else if s = 26 then c + 40
  else if s = 27 then c + 41 else if s = 28 then c + 42 else if s = 29 then c + 43 else if s = 30 then c + 44
  else if s = 31 then c + 48 else if s = 32 then c + 49 else if s = 33 then c + 12 else if s = 34 then c + 125
  else c + 55 + (s - 35)

/-- The per-word header facts (words `3..98`). -/
def Sr2lnkrtTuAsTD8Hdr (c jFR jPOOL : ℕ) (loc : ℕ → ℤ) (h : Sr2lnkrtTuHv) : Prop :=
  ∀ s, 3 ≤ s → s < sr2lnkrtTuLayK → loc (sr2lnkrtTuAsTD8HW c jFR jPOOL s) = (sr2lnkrtTuHvf h 0 0 0 s : ℤ)

/-- The index list of a stage call `[jA, jn, jH, jPB] ++ 99 header locals` (`jo jm jd` = locals of words 0..2). -/
def sr2lnkrtTuAsTD8Js (c jFR jPOOL jA jn jH jPB jo jm jd : ℕ) : List ℕ :=
  [jA, jn, jH, jPB] ++ (List.range sr2lnkrtTuLayK).map fun s =>
    if s = 0 then jo else if s = 1 then jm else if s = 2 then jd else sr2lnkrtTuAsTD8HW c jFR jPOOL s

theorem sr2lnkrtTuAsTD8_locs {c jFR jPOOL jA jn jH jPB jo jm jd A n H PB off m dv : ℕ} {loc : ℕ → ℤ}
    {h : Sr2lnkrtTuHv} (hh : Sr2lnkrtTuAsTD8Hdr c jFR jPOOL loc h)
    (hA : loc jA = A) (hn : loc jn = n) (hH : loc jH = H) (hP : loc jPB = PB)
    (ho : loc jo = off) (hm : loc jm = m) (hd : loc jd = dv) :
    Sr2lnkrtTuAsTDLocs loc (sr2lnkrtTuAsTD8Js c jFR jPOOL jA jn jH jPB jo jm jd)
      (sr2lake3sStArgs A n H PB (sr2lnkrtTuHvL h off m dv)) := by
  unfold Sr2lnkrtTuAsTDLocs sr2lnkrtTuAsTD8Js sr2lake3sStArgs sr2lnkrtTuHvL
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, hA, hn, hH, hP]
  refine congrArg _ (List.map_congr_left fun s hs => ?_)
  have hs' : s < sr2lnkrtTuLayK := List.mem_range.1 hs
  simp only [Function.comp]
  by_cases h0 : s = 0
  · subst h0; simp [sr2lnkrtTuHvf, ho]
  by_cases h1 : s = 1
  · subst h1; simp [sr2lnkrtTuHvf, hm]
  by_cases h2 : s = 2
  · subst h2; simp [sr2lnkrtTuHvf, hd]
  rw [if_neg h0, if_neg h1, if_neg h2]
  have := hh s (by omega) hs'
  rw [this]
  have e : sr2lnkrtTuHvf h off m dv s = sr2lnkrtTuHvf h 0 0 0 s := by
    unfold sr2lnkrtTuHvf; split <;> first | omega | rfl
  rw [e]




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
# Nested kind RAM, wTups package: the tail PLACEMENT, address part (`ModSr2LayNestedKindRamTuAsTP2a`)

Prefix `sr2lnkrtTuAsTP2`. Agent TP2.

The address part of the placement `pl : Sr2lnkrtTuTLPl` is the 32 tail slots `sr2lnkrtTuTLSlots h pl` (PS tables, NL IB SB, Cp/Cz/St tables, SIG TT ITM,
EGL ERW ENM ECL, Hd(Sr), Sr, sort workspace, Hd(Et) Et Hd(Gs) Gs, Rz) BUMP-ALLOCATED from one start `S0` (the end of the front/B tables of `done0`):
the address of slot `k` is `S0 + (sum of the lengths of the slots before k)`.

* `sr2lnkrtTuAsTP2Place pl0 S0`: overwrite every address field of a "sizes-only" placement `pl0` by the bump addresses (everything else: procedure
  indices `p`, value functions, stage constants, is untouched, so the semantic part is supplied by `pl0`).
* `sr2lnkrtTuAsTP2Place_lay` : if `B0 + LayK <= S0` and `S0 + total <= E` then `Sr2lnkrtTuTLLay h B0 E (Place pl0 S0)`.
* `sr2lnkrtTuAsTP2_total_le` : `total <= 82 * Zb` when the size atoms are `<= Zb` (word bound `S0 + 82 Zb <= word` form: `E <= PB <= space`).
-/

namespace APSPResearch.Modular.SharedRows

section

variable {numR numJ nPv : ℕ}

/-- The lengths of the 32 tail slots (second components of `sr2lnkrtTuTLSlots`; independent of all address fields). -/
def sr2lnkrtTuAsTP2Lens (h : Sr2lnkrtTuHv) (pl : Sr2lnkrtTuTLPl numR numJ nPv) : List ℕ :=
  (sr2lnkrtTuTLSlots h pl).map Prod.snd

/-- The total length of the tail region. -/
def sr2lnkrtTuAsTP2Total (h : Sr2lnkrtTuHv) (pl : Sr2lnkrtTuTLPl numR numJ nPv) : ℕ :=
  (sr2lnkrtTuAsTP2Lens h pl).sum

/-- The bump address of slot `k`. -/
def sr2lnkrtTuAsTP2Ad (h : Sr2lnkrtTuHv) (pl0 : Sr2lnkrtTuTLPl numR numJ nPv) (S0 k : ℕ) : ℕ :=
  S0 + ((sr2lnkrtTuAsTP2Lens h pl0).take k).sum

/-- **The placement.** Every address field of `pl0` is replaced by its bump address from `S0`. -/
def sr2lnkrtTuAsTP2Place (h : Sr2lnkrtTuHv) (pl0 : Sr2lnkrtTuTLPl numR numJ nPv) (S0 : ℕ) :
    Sr2lnkrtTuTLPl numR numJ nPv :=
  { pl0 with
    psEI := { pl0.psEI with A := sr2lnkrtTuAsTP2Ad h pl0 S0 0 }
    psPH := { pl0.psPH with A := sr2lnkrtTuAsTP2Ad h pl0 S0 1 }
    psLO := { pl0.psLO with A := sr2lnkrtTuAsTP2Ad h pl0 S0 2 }
    psLV := { pl0.psLV with A := sr2lnkrtTuAsTP2Ad h pl0 S0 3 }
    psST := { pl0.psST with A := sr2lnkrtTuAsTP2Ad h pl0 S0 4 }
    psOX := { pl0.psOX with A := sr2lnkrtTuAsTP2Ad h pl0 S0 5 }
    psID := { pl0.psID with A := sr2lnkrtTuAsTP2Ad h pl0 S0 6 }
    nlA := sr2lnkrtTuAsTP2Ad h pl0 S0 7
    ibA := sr2lnkrtTuAsTP2Ad h pl0 S0 8
    sbA := sr2lnkrtTuAsTP2Ad h pl0 S0 9
    ei := { pl0.ei with A := sr2lnkrtTuAsTP2Ad h pl0 S0 10 }
    ed := { pl0.ed with A := sr2lnkrtTuAsTP2Ad h pl0 S0 11 }
    ox := { pl0.ox with A := sr2lnkrtTuAsTP2Ad h pl0 S0 12 }
    st := { pl0.st with A := sr2lnkrtTuAsTP2Ad h pl0 S0 13 }
    ph := { pl0.ph with A := sr2lnkrtTuAsTP2Ad h pl0 S0 14 }
    lo := { pl0.lo with A := sr2lnkrtTuAsTP2Ad h pl0 S0 15 }
    lv' := { pl0.lv' with A := sr2lnkrtTuAsTP2Ad h pl0 S0 16 }
    sig := { pl0.sig with A := sr2lnkrtTuAsTP2Ad h pl0 S0 17 }
    tt := { pl0.tt with A := sr2lnkrtTuAsTP2Ad h pl0 S0 18 }
    itm := { pl0.itm with A := sr2lnkrtTuAsTP2Ad h pl0 S0 19 }
    eg := { pl0.eg with A := sr2lnkrtTuAsTP2Ad h pl0 S0 20 }
    er := { pl0.er with A := sr2lnkrtTuAsTP2Ad h pl0 S0 21 }
    en := { pl0.en with A := sr2lnkrtTuAsTP2Ad h pl0 S0 22 }
    ec := { pl0.ec with A := sr2lnkrtTuAsTP2Ad h pl0 S0 23 }
    hdSr := { pl0.hdSr with A := sr2lnkrtTuAsTP2Ad h pl0 S0 24 }
    srA := sr2lnkrtTuAsTP2Ad h pl0 S0 25
    ws := sr2lnkrtTuAsTP2Ad h pl0 S0 26
    hdEt := { pl0.hdEt with A := sr2lnkrtTuAsTP2Ad h pl0 S0 27 }
    etA := sr2lnkrtTuAsTP2Ad h pl0 S0 28
    hdGs := { pl0.hdGs with A := sr2lnkrtTuAsTP2Ad h pl0 S0 29 }
    gsA := sr2lnkrtTuAsTP2Ad h pl0 S0 30
    rz := { pl0.rz with A := sr2lnkrtTuAsTP2Ad h pl0 S0 31 } }



theorem sr2lnkrtTuAsTP2_bump_le (S0 : ℕ) (Ls : List ℕ) {k : ℕ} (hk : k < Ls.length) :
    S0 + (Ls.take k).sum + Ls.getD k 0 ≤ S0 + Ls.sum := by
  have h1 : (Ls.take (k + 1)).sum = (Ls.take k).sum + Ls.getD k 0 := by
    rw [List.take_succ]
    simp [List.getElem?_eq_getElem hk, List.getD_eq_getElem?_getD, hk]
  have h2 : (Ls.take (k + 1)).sum ≤ Ls.sum := by
    conv_rhs => rw [← List.take_append_drop (k + 1) Ls]
    rw [List.sum_append]; omega
  omega

theorem sr2lnkrtTuAsTP2Lens_len (h : Sr2lnkrtTuHv) (pl : Sr2lnkrtTuTLPl numR numJ nPv) :
    (sr2lnkrtTuAsTP2Lens h pl).length = 32 := by
  simp [sr2lnkrtTuAsTP2Lens, sr2lnkrtTuTLSlots]



/-- **Total size, polynomial form** (atoms and three products bounded separately; no sum of base addresses). -/
theorem sr2lnkrtTuAsTP2_total_le (h : Sr2lnkrtTuHv) (pl : Sr2lnkrtTuTLPl numR numJ nPv) {Zb : ℕ} (hZ : 1 ≤ Zb)
    (hnE : pl.nE ≤ Zb) (hnT : h.nT ≤ Zb) (hcEI : pl.psEI.c ≤ Zb) (hcPH : pl.psPH.c ≤ Zb) (hcLO : pl.psLO.c ≤ Zb)
    (hcLV : pl.psLV.c ≤ Zb) (hox : pl.ox.nJ ≤ Zb) (hst : (pl.st.nJ + 1) * pl.psST.c ≤ Zb)
    (hsig : pl.sig.nG * h.nT ≤ Zb) (hitm : sr2lnkrtTuFiIB pl.lab h.nT ≤ Zb) (hhd : pl.hdSrL.length ≤ Zb)
    (hrz : pl.nLm * pl.nE ≤ Zb) :
    sr2lnkrtTuAsTP2Total h pl ≤ 82 * Zb := by
  simp only [sr2lnkrtTuAsTP2Total, sr2lnkrtTuAsTP2Lens, sr2lnkrtTuTLSlots, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  linarith

end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: placement bundle, hypothesis inventory, work split (`ModSr2LayNestedKindRamTuAsTP2b`)

Prefix `sr2lnkrtTuAsTP2`. Agent TP2 (2026-12-24).

## Placement design (the facts to use)
* `E <= PB`, `PB + D <= lim.space`, and `lim.space + 4000 Zb <= lim.word` (`Sr2lnkrtTuTLG.hW`): every tail address/end is `<= E <= lim.space <= word`.
  So no per-address word inequality of the form (sum of bases) is needed: only `S0 + Total <= E` where `S0 = end of the done0 tables`.
* `S0`: bump end of the front/B tables (`sr2lnkrtTuLayEnd B0 z` plus the front A chain region `sr2lnkrtTuChAE`; the BI/B-chain tables of `done0`); chosen as
  `S0 := max over done0 ends` (a `foldr max`), which gives `d0b`/`d0d` (done0 tables lie below `S0`, disjoint from all slots) once `done0 ends <= S0`.

## Hypothesis inventory of `sr2lnkra_tu_done_of` (classified; NOT a final list of fields, to be turned into `Sr2lnkrtTuAsTP2Hyp` as the owners publish)
(A)
(B) TN1 numerics: `Sr2lnkrtTuNum` fields `G` (TLG), `C`, numeric `x <= Zb` facts from SZ9 counts at `E = sr2lnkraE` via `Zb = 4 (N^K')^3`.
    NOTE (main, 2026-12-24): `Sr2lnkrtTuAsTNMargin` and `Sr2lnkrtTuSzTightW.wm` are NOT hypotheses (the margin guard fails at 73/206 states).
    The Wm/Lam time terms (`totW*nI*Wm`, `totW*nI*nTag`) are to be discharged by EN1 (polylog envelope encoder, per-element `LdT`) and TQ2 (`lamx` memory for RCL);
    `Z` = SZ9 counts only.
(C) TQ2: front chain (19 records, `sr2lnkrtTuAsTLF_front`, TF7/TF8 `okAt`), B chain (`ChBFront_meets` via `bchain'`), lab `Q` classification, `hRv`, `hcx..hc1`.
(D) GY1 (running): tail local-arg drivers (`sr2lnkrtTuAsTD_chain` stage lists at `pl`; slot-reading signatures GC1/GC2).
(E) Input: slot table TD4/TD4b; the runtime
    source of `nT` (data-dependent; pre-pass in the writer reading the Ed post cells `M[EDG]`, `M[M[EDG-1]]`).
(F) EB5 edge-writer: the `Sr2lcEdgesLoc` post at `EDG` (`CLS END`), `hed` (edge table at `EDGE`); gives `nE`, `nT` runtime cells.
(G) LG1: ledger side margins are not needed any more (see (B) note).
(H) `hpool0` loader contract: `Sr2lcPre.pool` (`pool_below`), `Sr2lcPre` unfolds to `Seg`/pool facts.
(I) BI5 / TBI: `Sr2lnkrtTuBeIn_of` inputs (`hxq hX hOK hun hmonoS hnL hcls hψ`, `hpop hcr hcj hOW hsigLen hSigV hsmall`, `hcols`) = lab bridges of BI1;
    B-post -> JOF table conversion: `sr2lnkrtTuAsTBI_beIn_lab`, `sr2lnkrtTuAsSZI_all` (SZ9) for the counts.
(J) Package fields: `need := sr2bd2Need s k ps` (`k` = max over stages), `hneed` (copy `FrDonePkC*`), `c0 d0` from `S0 + Total` and the back-end free area,
    `N0` from SZ9/B4f, `T := (Z N es + 1) * Q N es` closed forms (TC1 `sr2lnkrtTuAsTC_cost_gen`): front/B/back-end closed forms (b) NOT done.
-/

namespace APSPResearch.Modular.SharedRows

section

variable {numR numJ nPv : ℕ}

/-- **The placement bundle** (all numeric, no sums of bases). `S0` = end of the `done0` tables; the tail region `[S0, S0 + Total)` lies in `[.., E)`,
`E <= PB`, `PB + D <= space`, and `Total <= 82 Zb`. -/
structure Sr2lnkrtTuAsTP2Plc (h : Sr2lnkrtTuHv) (pl0 : Sr2lnkrtTuTLPl numR numJ nPv) (S0 B0 E PB D space Zb : ℕ) : Prop where
  hS : B0 + sr2lnkrtTuLayK ≤ S0
  hE : S0 + sr2lnkrtTuAsTP2Total h pl0 ≤ E
  hEPB : E ≤ PB
  hsp : PB + D ≤ space
  hTot : sr2lnkrtTuAsTP2Total h pl0 ≤ 82 * Zb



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
# Nested kind RAM, wTups package: the atoms at `M = N^K` (`ModSr2LayNestedKindRamTuAsB4c`)

Prefix `sr2lnkrtTuAsB4`. Agent BN. **`sr2lnkrtTuAsB4_at_pow`**: `Sr2lnkrtTuAsB4At (N^K) ..` from atom bounds in three exponent classes:
small atoms `≤ N^Ka` (`t Kc G nF nB nI PV PA`, the three radix products, `2^wm 2^wmV 2^wf`, `wl`/`FTl`/`OTl` lengths, `Wm Dm`),
instance sizes `≤ N^Kx` (`nR numJ nPJ nPv SL AO`), and the writer totals `nT ≤ N^KT`, `totW totN totJ ≤ N^KJ`.
`K = Ka + Kx + KT + KJ`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsB4_pw {N a K x : ℕ} (hN : 1 ≤ N) (hx : x ≤ N ^ a) (h : a ≤ K) : x ≤ N ^ K :=
  hx.trans (Nat.pow_le_pow_right hN h)

theorem sr2lnkrtTuAsB4_at_pow {N Ka Kx KT KJ : ℕ} (hN : 1 ≤ N) {Λ : Sr2lnkrexrL} {FV FT FA : Sr2lnkrexrF}
    {h : Sr2lnkrtTuHv} {ks : ℕ → ℕ} {Dm Wm wm wmV wf : ℕ} {FTl OTl : List ℕ}
    {totW totN totJ numJ nPJ nPv : ℕ}
    (nkT : FT.nk = 2) (nkV : FV.nk = 2) (nkA : FA.nk = 5)
    (zt : h.t ≤ N ^ Ka) (zKc : h.Kc ≤ N ^ Ka) (zG : Λ.G ≤ N ^ Ka) (znF : h.nF ≤ N ^ Ka) (znB : h.nB ≤ N ^ Ka)
    (znI : h.nI ≤ N ^ Ka) (zPV : h.PV ≤ N ^ Ka) (zPA : h.PA ≤ N ^ Ka)
    (zlT : FT.wl.length ≤ N ^ Ka) (zlV : FV.wl.length ≤ N ^ Ka) (zlA : FA.wl.length ≤ N ^ Ka)
    (z2wm : 2 ^ wm ≤ N ^ Ka) (z2wmV : 2 ^ wmV ≤ N ^ Ka) (z2wf : 2 ^ wf ≤ N ^ Ka)
    (zpT : (FT.bs Λ h.t h.Kc ks).prod ≤ N ^ Ka) (zpV : (FV.bs Λ h.t h.Kc ks).prod ≤ N ^ Ka)
    (zpA : (FA.bs Λ h.t h.Kc ks).prod ≤ N ^ Ka) (zWm : Wm ≤ N ^ Ka) (zDm : Dm ≤ N ^ Ka)
    (zFTl : FTl.length ≤ N ^ Ka) (zOTl : OTl.length ≤ N ^ Ka)
    (znR : h.nR ≤ N ^ Kx) (znJ : numJ ≤ N ^ Kx) (znPJ : nPJ ≤ N ^ Kx) (znPv : nPv ≤ N ^ Kx)
    (zSL : h.SL ≤ N ^ Kx) (zAO : h.AO ≤ N ^ Kx)
    (znT : h.nT ≤ N ^ KT) (znTg : h.nTg ≤ N ^ KT) (zW : totW ≤ N ^ KJ) (zN : totN ≤ N ^ KJ) (zJ : totJ ≤ N ^ KJ) :
    Sr2lnkrtTuAsB4At (N ^ (Ka + Kx + KT + KJ)) Λ FV FT FA h ks Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv := by
  have a : ∀ {x : ℕ}, x ≤ N ^ Ka → x ≤ N ^ (Ka + Kx + KT + KJ) := fun {x} hx => sr2lnkrtTuAsB4_pw hN hx (by omega)
  have b : ∀ {x : ℕ}, x ≤ N ^ Kx → x ≤ N ^ (Ka + Kx + KT + KJ) := fun {x} hx => sr2lnkrtTuAsB4_pw hN hx (by omega)
  exact ⟨Nat.one_le_pow _ _ hN, nkT, nkV, nkA, a zt, a zKc, a zG, sr2lnkrtTuAsB4_pw hN znT (by omega), sr2lnkrtTuAsB4_pw hN znTg (by omega), a znF, a znB,
    a znI, b znR, a zPV, a zPA, b zSL, b zAO, a zlT, a zlV, a zlA, a z2wm, a z2wmV, a z2wf, a zpT, a zpV, a zpA,
    a zWm, a zDm, sr2lnkrtTuAsB4_pw hN zW (by omega), sr2lnkrtTuAsB4_pw hN zN (by omega),
    sr2lnkrtTuAsB4_pw hN zJ (by omega), a zFTl, a zOTl, b znJ, b znPJ, b znPv⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the WB and NB stages at the layout (`ModSr2LayNestedKindRamTuInWb`)

Prefix `sr2lnkrtTuInWb`. **`sr2lnkrtTuInWb_meets`** / **`sr2lnkrtTuInNb_meets`**: `sr2lnkrtTuInBq_meets` (header
`HvL h offA m dv`, `m = nT`, `dv = nW`; WB: `offA = h.O`, NB: `offA = h.NO`) for the six-read prefix expression, with the six
column reads (`InSix_toBq`) and the body rule `sr2lnkrtTuStWb_hb` / `StNb_hb`. The mask rules `hT0 hE0 hP6 (hR0)` are
arguments: prove them with `sr2lnkrtTuFq_tB` / `_eB` / `sr2lnkrtTuFl6_tB` / `_rlB`, `Fm := C.frame hx hAr hH offA m dv`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The WB word value. -/
def sr2lnkrtTuWbVf (Wn : ℕ) (bb : ℕ → Bool) (T E Pm : ℕ → ℕ → Bool) (wd : ℕ → ℕ → ℕ)
    (τ ρ f : ℕ) : ℕ :=
  sr2lnkrtTuNxWbV Wn f ρ (fun p => sr2lnkrtTuWbIR (bb τ) (T τ p) (E τ p) (Pm τ p))
    (fun p => sr2lnkrtTuWbIZ (bb τ) (T τ p) (E τ p) (Pm τ p)) (sr2lnkrtTuNxDbV Wn (wd τ))

/-- The WB body time. -/
def sr2lnkrtTuWbTf (Wn N Wm Cb R tT tE tP : ℕ) : ℕ :=
  sr2lnkrtTuNxWbT Wn N (40 + tT + tE + tP + 20) (40 + tT + tE + (tP + 27 + 10) + 20 + 10)
    (sr2lnkrtTuAsQTDbT Wn N Wm) Cb R

/-- The NB word value. -/
def sr2lnkrtTuNbVf (Wn : ℕ) (bb : ℕ → Bool) (T E Pm Rm : ℕ → ℕ → Bool) (wd : ℕ → ℕ → ℕ)
    (τ ρ f : ℕ) : ℕ :=
  sr2lnkrtTuNxWbV Wn f ρ (fun p => sr2lnkrtTuNbIR (bb τ) (T τ p) (E τ p) (Pm τ p) (Rm τ p))
    (fun p => sr2lnkrtTuNbIZ (bb τ) (T τ p) (E τ p) (Pm τ p)) (sr2lnkrtTuNxDbV Wn (wd τ))

/-- The NB body time. -/
def sr2lnkrtTuNbTf (Wn N Wm Cb R tT tE tP tR : ℕ) : ℕ :=
  sr2lnkrtTuNxWbT Wn N (tR + tP + (40 + tT + tE) + 120) (40 + tT + tE + (tP + 27 + 10) + 20 + 10)
    (sr2lnkrtTuAsQTDbT Wn N Wm) Cb R

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuInWb_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {H n offA nb : ℕ} {μ : ℕ → ℤ} (off : ℕ → ℕ)
    (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ h.WB ∧ h.WB + n ≤ E) (hHA : H + sr2lnkrtTuLayK ≤ h.WB ∨ h.WB + n ≤ H)
    {Wn N Cb R M tT tE tP Wm : ℕ} {eT eE eP : ℕ → ℕ → Sr2lnkrexE}
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h offA h.nT h.nW).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn eT eE eP)))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hmono : Monotone off) (h0 : off 0 = 0)
    (hn : n = h.nW * off h.nT) (hnb : n ≤ nb) (hdv : 1 ≤ h.nW) (hdvn : h.nW ≤ nb) (hm : off h.nT ≤ nb)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuWb6Body sr2lnkrtTuLayK Wn eT eE eP))) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h offA h.nT h.nW s : ℕ) : ℤ) ≤ lim.word)
    (hOffμ : ∀ c ≤ h.nT, μ (offA + c) = (off c : ℤ))
    (hOffr : B0 ≤ offA ∧ offA + h.nT < E)
    (hOffH : offA + h.nT < H ∨ H + sr2lnkrtTuLayK ≤ offA) (hOffA : offA + h.nT < h.WB ∨ h.WB + n ≤ offA)
    (hW : ((lim.space + 16 * (2 * nb + h.nT + 8) : ℕ) : ℤ) ≤ lim.word)
    {xv κv lv dw k1 : ℕ → ℕ} {bb : ℕ → Bool} {wd : ℕ → ℕ → ℕ} {T E' Pm : ℕ → ℕ → Bool}
    {vT vE vP : ℕ → ℕ → ℕ}
    (hMW : (M : ℤ) ≤ lim.word)
    (c1 : Sr2lnkrtTuInCol lim.word lim.space PB D h.WB n H sr2lnkrtTuLayK h.nT μ h.Cx xv M)
    (c2 : Sr2lnkrtTuInCol lim.word lim.space PB D h.WB n H sr2lnkrtTuLayK h.nT μ h.Ck κv M)
    (c3 : Sr2lnkrtTuInCol lim.word lim.space PB D h.WB n H sr2lnkrtTuLayK h.nT μ h.Cb
      (fun τ => if bb τ then 1 else 0) M)
    (c4 : Sr2lnkrtTuInCol lim.word lim.space PB D h.WB n H sr2lnkrtTuLayK h.nT μ h.Cl lv M)
    (c5 : Sr2lnkrtTuInCol lim.word lim.space PB D h.WB n H sr2lnkrtTuLayK h.nT μ h.Cd dw M)
    (c6 : Sr2lnkrtTuInCol lim.word lim.space PB D h.WB n H sr2lnkrtTuLayK h.nT μ h.Ck1 k1 M)
    (hT0 : Sr2lnkrtTuPfQ PB D h.WB n H sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA h.nT h.nW) μ h.nT h.nW off
      (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eT env N (vT τ) tT)
    (hE0 : Sr2lnkrtTuPfQ PB D h.WB n H sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA h.nT h.nW) μ h.nT h.nW off
      (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eE env N (vE τ) tE)
    (hP6 : Sr2lnkrtTuPfQ PB D h.WB n H sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA h.nT h.nW) μ h.nT h.nW off
      (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ, dw τ, k1 τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eP env N (vP τ) tP)
    (hTv : ∀ τ < h.nT, ∀ p < N, vT τ p = if T τ p then 1 else 0)
    (hEv : ∀ τ < h.nT, ∀ p < N, vE τ p = if E' τ p then 1 else 0)
    (hPv : ∀ τ < h.nT, ∀ p < N, vP τ p = if Pm τ p then 1 else 0)
    (hW1' : (1 : ℤ) ≤ lim.word)
    (hN : N ≤ h.nW * Wn)
    (hwd : ∀ τ < h.nT, ∀ i < h.nW, μ (dw τ + i) = wd τ i)
    (hKeep : ∀ τ < h.nT, Sr2lnkrtTuKeep PB D h.WB n H sr2lnkrtTuLayK (dw τ) h.nW)
    (hwm : ∀ τ < h.nT, ∀ i < h.nW, wd τ i ≤ Wm)
    (hDS : ∀ τ < h.nT, dw τ + h.nW ≤ lim.space)
    (hMd : ∀ τ < h.nT, 16 * (Wm + 2 ^ Wn + N + 4) + Wn + dw τ + h.nW + 2 ≤ M)
    (hW1 : 1 ≤ Wn) (hdvN : h.nW * Wn ≤ N)
    (hCb : ∀ τ < h.nT, ((Finset.range N).filter fun q =>
      sr2lnkrtTuWbIR (bb τ) (T τ q) (E' τ q) (Pm τ q) = true).card ≤ Cb)
    (hρ : ∀ τ < h.nT, ∀ ρ < off (τ + 1) - off τ, ρ ≤ R)
    (hM : 16 * (R + 2 ^ Cb + 4) + Cb + N + 2 ^ Wn + Wn + 2 ≤ M) :
    Meets lim P p d (sr2lake3sStArgs h.WB n H PB (sr2lnkrtTuHvL h offA h.nT h.nW)) μ
      (sr2lnkrtTuKT sr2lnkrtTuLayK n (sr2lnkrtTuBqT sr2lnkrtTuLayK nb h.nT
        (130 + (130 + (130 + (130 + (130 + (130 + sr2lnkrtTuWbTf Wn N Wm Cb R tT tE tP + 15) + 15) + 15)
          + 15) + 15) + 15)))
      (sr2lnkrtTuKPost PB D h.WB n H (sr2lnkrtTuHvL h offA h.nT h.nW)
        (sr2lnkrtTuBqSVal off h.nT h.nW (sr2lnkrtTuWbVf Wn bb T E' Pm wd)) μ) :=
  sr2lnkrtTuInBq_meets C off hH hAr hHA hp hfp hq hdiv hpow hlog hmono h0 hn hnb hdv hdvn hm hD hsp hsw hd
    hvW hOffμ hOffr hOffH hOffA hW
    (sr2lnkrtTuInSix_toBq hMW xv κv (fun τ => if bb τ then 1 else 0) lv dw k1 c1 c2 c3 c4 c5 c6
      (sr2lnkrtTuStWb_hb hT0 hE0 hP6 hTv hEv hPv hW1' hN hwd hKeep hwm hDS hsw hMW hMd hW1 hdvN hCb hρ hMW hM))

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the NB stage at the layout (`ModSr2LayNestedKindRamTuInNb`)

Prefix `sr2lnkrtTuInNb`. **`sr2lnkrtTuInNb_meets`**: `sr2lnkrtTuInWb_meets` for NB (extra real mask `hR0`, `Fq_rlB`;
`offA = h.NO`, `hOffμ` is about the `ON` prefix table, table `h.NB`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuInNb_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {H n offA nb : ℕ} {μ : ℕ → ℤ} (off : ℕ → ℕ)
    (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ h.NB ∧ h.NB + n ≤ E) (hHA : H + sr2lnkrtTuLayK ≤ h.NB ∨ h.NB + n ≤ H)
    {Wn N Cb R M tT tE tP tR Wm : ℕ} {eT eE eP eR : ℕ → ℕ → Sr2lnkrexE}
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h offA h.nT h.nW).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn eT eE eP eR)))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hmono : Monotone off) (h0 : off 0 = 0)
    (hn : n = h.nW * off h.nT) (hnb : n ≤ nb) (hdv : 1 ≤ h.nW) (hdvn : h.nW ≤ nb) (hm : off h.nT ≤ nb)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn eT eE eP eR))) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h offA h.nT h.nW s : ℕ) : ℤ) ≤ lim.word)
    (hOffμ : ∀ c ≤ h.nT, μ (offA + c) = (off c : ℤ))
    (hOffr : B0 ≤ offA ∧ offA + h.nT < E)
    (hOffH : offA + h.nT < H ∨ H + sr2lnkrtTuLayK ≤ offA) (hOffA : offA + h.nT < h.NB ∨ h.NB + n ≤ offA)
    (hW : ((lim.space + 16 * (2 * nb + h.nT + 8) : ℕ) : ℤ) ≤ lim.word)
    {xv κv lv dw k1 : ℕ → ℕ} {bb : ℕ → Bool} {wd : ℕ → ℕ → ℕ} {T E' Pm Rm : ℕ → ℕ → Bool}
    {vT vE vP vR : ℕ → ℕ → ℕ}
    (hMW : (M : ℤ) ≤ lim.word)
    (c1 : Sr2lnkrtTuInCol lim.word lim.space PB D h.NB n H sr2lnkrtTuLayK h.nT μ h.Cx xv M)
    (c2 : Sr2lnkrtTuInCol lim.word lim.space PB D h.NB n H sr2lnkrtTuLayK h.nT μ h.Ck κv M)
    (c3 : Sr2lnkrtTuInCol lim.word lim.space PB D h.NB n H sr2lnkrtTuLayK h.nT μ h.Cb
      (fun τ => if bb τ then 1 else 0) M)
    (c4 : Sr2lnkrtTuInCol lim.word lim.space PB D h.NB n H sr2lnkrtTuLayK h.nT μ h.Cl lv M)
    (c5 : Sr2lnkrtTuInCol lim.word lim.space PB D h.NB n H sr2lnkrtTuLayK h.nT μ h.Cd dw M)
    (c6 : Sr2lnkrtTuInCol lim.word lim.space PB D h.NB n H sr2lnkrtTuLayK h.nT μ h.Ck1 k1 M)
    (hT0 : Sr2lnkrtTuPfQ PB D h.NB n H sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA h.nT h.nW) μ h.nT h.nW off
      (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eT env N (vT τ) tT)
    (hE0 : Sr2lnkrtTuPfQ PB D h.NB n H sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA h.nT h.nW) μ h.nT h.nW off
      (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eE env N (vE τ) tE)
    (hP6 : Sr2lnkrtTuPfQ PB D h.NB n H sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA h.nT h.nW) μ h.nT h.nW off
      (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ, dw τ, k1 τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eP env N (vP τ) tP)
    (hR0 : Sr2lnkrtTuPfQ PB D h.NB n H sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA h.nT h.nW) μ h.nT h.nW off
      (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
      fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eR env N (vR τ) tR)
    (hTv : ∀ τ < h.nT, ∀ p < N, vT τ p = if T τ p then 1 else 0)
    (hEv : ∀ τ < h.nT, ∀ p < N, vE τ p = if E' τ p then 1 else 0)
    (hPv : ∀ τ < h.nT, ∀ p < N, vP τ p = if Pm τ p then 1 else 0)
    (hRv : ∀ τ < h.nT, ∀ p < N, vR τ p = if Rm τ p then 1 else 0)
    (hW1' : (1 : ℤ) ≤ lim.word)
    (hN : N ≤ h.nW * Wn)
    (hwd : ∀ τ < h.nT, ∀ i < h.nW, μ (dw τ + i) = wd τ i)
    (hKeep : ∀ τ < h.nT, Sr2lnkrtTuKeep PB D h.NB n H sr2lnkrtTuLayK (dw τ) h.nW)
    (hwm : ∀ τ < h.nT, ∀ i < h.nW, wd τ i ≤ Wm)
    (hDS : ∀ τ < h.nT, dw τ + h.nW ≤ lim.space)
    (hMd : ∀ τ < h.nT, 16 * (Wm + 2 ^ Wn + N + 4) + Wn + dw τ + h.nW + 2 ≤ M)
    (hW1 : 1 ≤ Wn) (hdvN : h.nW * Wn ≤ N)
    (hCb : ∀ τ < h.nT, ((Finset.range N).filter fun q =>
      sr2lnkrtTuNbIR (bb τ) (T τ q) (E' τ q) (Pm τ q) (Rm τ q) = true).card ≤ Cb)
    (hρ : ∀ τ < h.nT, ∀ ρ < off (τ + 1) - off τ, ρ ≤ R)
    (hM : 16 * (R + 2 ^ Cb + 4) + Cb + N + 2 ^ Wn + Wn + 2 ≤ M) :
    Meets lim P p d (sr2lake3sStArgs h.NB n H PB (sr2lnkrtTuHvL h offA h.nT h.nW)) μ
      (sr2lnkrtTuKT sr2lnkrtTuLayK n (sr2lnkrtTuBqT sr2lnkrtTuLayK nb h.nT
        (130 + (130 + (130 + (130 + (130 + (130 + sr2lnkrtTuNbTf Wn N Wm Cb R tT tE tP tR + 15) + 15) + 15)
          + 15) + 15) + 15)))
      (sr2lnkrtTuKPost PB D h.NB n H (sr2lnkrtTuHvL h offA h.nT h.nW)
        (sr2lnkrtTuBqSVal off h.nT h.nW (sr2lnkrtTuNbVf Wn bb T E' Pm Rm wd)) μ) :=
  sr2lnkrtTuInBq_meets C off hH hAr hHA hp hfp hq hdiv hpow hlog hmono h0 hn hnb hdv hdvn hm hD hsp hsw hd
    hvW hOffμ hOffr hOffH hOffA hW
    (sr2lnkrtTuInSix_toBq hMW xv κv (fun τ => if bb τ then 1 else 0) lv dw k1 c1 c2 c3 c4 c5 c6
      (sr2lnkrtTuStNb_hb hT0 hE0 hP6 hR0 hTv hEv hPv hRv hW1' hN hwd hKeep hwm hDS hsw hMW hMd hW1 hdvN hCb hρ hMW hM))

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
# Nested kind RAM, wTups chain A: the WB and NB stages of the list (`ModSr2LayNestedKindRamTuChAS6`)

Prefix `sr2lnkrtTuChAS`. **`sr2lnkrtTuChAS_wb`** / **`sr2lnkrtTuChAS_nb`**: `Sr2lnkrtTuChAStuff` of the WB / NB tables
(`InWb_meets` / `InNb_meets`). The mask rules `hT0 hE0 hP6 (hR0)` are hypotheses quantified over the stage memory
(`fun μ hx _ => N.rule4 (C.frame hx hAr hH off nT nW) ..` with the numeric structures of `ChAMsk`); donor words come from the
`DWE` table (`dw τ = DWE + qf τ * nW`, `wd τ i = dweV (qf τ * nW + i)`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 8000000 in
theorem sr2lnkrtTuChAS_nb {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {z : Sr2lnkrtTuSz} {Λ : Sr2lnkrexrL} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm) (hnT : h.nT = z.nT)
    (hE : E = sr2lnkrtTuChAE B0 z)
    (hcx : h.Cx = sr2lnkrtTuLayCx B0 z) (hck : h.Ck = sr2lnkrtTuLayCk B0 z) (hcb : h.Cb = sr2lnkrtTuLayCb B0 z)
    (hcl : h.Cl = sr2lnkrtTuLayCl B0 z) (hcd : h.Cd = sr2lnkrtTuLayCd B0 z) (hck1 : h.Ck1 = sr2lnkrtTuLayCk1 B0 z)
    (hNBz : h.NB = sr2lnkrtTuLayNB B0 z) (hOz : h.NO = sr2lnkrtTuLayON B0 z) (hnWz : h.nW = z.nW)
    (hDWEz : h.DWE = sr2lnkrtTuLayDWE B0 z)
    {nb Wn N Cb R M tT tE tP tR Wm : ℕ} {eT eE eP eR : ℕ → ℕ → Sr2lnkrexE} {n : ℕ} (hn : n = z.nW * z.totN)
    {off : ℕ → ℕ} (hmono : Monotone off) (h0 : off 0 = 0) (hoff : off z.nT = z.totN)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h h.NO h.nT h.nW).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn eT eE eP eR)))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hnW1z : 1 ≤ z.nW) (hnb : n ≤ nb) (hdvn : h.nW ≤ nb) (hm : z.totN ≤ nb)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuNb6Body sr2lnkrtTuLayK Wn eT eE eP eR))) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h h.NO h.nT h.nW s : ℕ) : ℤ) ≤ lim.word)
    (hW : ((lim.space + 16 * (2 * nb + h.nT + 8) : ℕ) : ℤ) ≤ lim.word)
    {xv κv lv dw k1 : ℕ → ℕ} {bb : ℕ → Bool} {wd : ℕ → ℕ → ℕ} {T E' Pm Rm : ℕ → ℕ → Bool}
    {vT vE vP vR : ℕ → ℕ → ℕ}
    (hMW : (M : ℤ) ≤ lim.word) (hM' : sr2lnkrtTuChAE B0 z + 2 * z.nT + 2 ≤ M)
    (hxW : ∀ τ, (xv τ : ℤ) ≤ lim.word) (hκW : ∀ τ, (κv τ : ℤ) ≤ lim.word)
    (hbW : ∀ τ, (((if bb τ then 1 else 0 : ℕ)) : ℤ) ≤ lim.word)
    (hlW : ∀ τ, (lv τ : ℤ) ≤ lim.word) (hdW : ∀ τ, (dw τ : ℤ) ≤ lim.word) (h1W : ∀ τ, (k1 τ : ℤ) ≤ lim.word)
    {done : List Sr2lnkrtTuChATab}
    (hmOW : (sr2lnkrtTuLayON B0 z, z.nT + 1, off) ∈ done)
    (hmx : (sr2lnkrtTuLayCx B0 z, z.nT, xv) ∈ done) (hmk : (sr2lnkrtTuLayCk B0 z, z.nT, κv) ∈ done)
    (hmb : (sr2lnkrtTuLayCb B0 z, z.nT, fun τ => if bb τ then 1 else 0) ∈ done)
    (hml : (sr2lnkrtTuLayCl B0 z, z.nT, lv) ∈ done)
    (hmd : (sr2lnkrtTuLayCd B0 z, z.nT, dw) ∈ done) (hm1 : (sr2lnkrtTuLayCk1 B0 z, z.nT, k1) ∈ done)
    {dweV : ℕ → ℕ} {qf : ℕ → ℕ}
    (hmDWE : (sr2lnkrtTuLayDWE B0 z, z.nE * z.nW, dweV) ∈ done)
    (hqf : ∀ τ < z.nT, qf τ < z.nE) (hdw : ∀ τ < z.nT, dw τ = sr2lnkrtTuLayDWE B0 z + qf τ * z.nW)
    (hwdv : ∀ τ < z.nT, ∀ i < z.nW, wd τ i = dweV (qf τ * z.nW + i))
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧
      (t.1 + t.2.1 ≤ sr2lnkrtTuLayNB B0 z ∨ sr2lnkrtTuLayNB B0 z + n ≤ t.1))
    (hT0 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D h.NB n B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h h.NO h.nT h.nW) μ h.nT h.nW off
        (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
        fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eT env N (vT τ) tT)
    (hE0 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D h.NB n B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h h.NO h.nT h.nW) μ h.nT h.nW off
        (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
        fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eE env N (vE τ) tE)
    (hP6 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D h.NB n B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h h.NO h.nT h.nW) μ h.nT h.nW off
        (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ, dw τ, k1 τ])
        fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eP env N (vP τ) tP)
    (hR0 : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D h.NB n B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h h.NO h.nT h.nW) μ h.nT h.nW off
        (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
        fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eR env N (vR τ) tR)
    (hTv : ∀ τ < h.nT, ∀ p < N, vT τ p = if T τ p then 1 else 0)
    (hEv : ∀ τ < h.nT, ∀ p < N, vE τ p = if E' τ p then 1 else 0)
    (hPv : ∀ τ < h.nT, ∀ p < N, vP τ p = if Pm τ p then 1 else 0)
    (hRv : ∀ τ < h.nT, ∀ p < N, vR τ p = if Rm τ p then 1 else 0)
    (hW1' : (1 : ℤ) ≤ lim.word) (hN : N ≤ h.nW * Wn)
    (hwm : ∀ τ < h.nT, ∀ i < h.nW, wd τ i ≤ Wm)
    (hMd : ∀ τ < h.nT, 16 * (Wm + 2 ^ Wn + N + 4) + Wn + dw τ + h.nW + 2 ≤ M)
    (hW1 : 1 ≤ Wn) (hdvN : h.nW * Wn ≤ N)
    (hCb : ∀ τ < h.nT, ((Finset.range N).filter fun q =>
      sr2lnkrtTuNbIR (bb τ) (T τ q) (E' τ q) (Pm τ q) (Rm τ q) = true).card ≤ Cb)
    (hρ : ∀ τ < h.nT, ∀ ρ < off (τ + 1) - off τ, ρ ≤ R)
    (hM : 16 * (R + 2 ^ Cb + 4) + Cb + N + 2 ^ Wn + Wn + 2 ≤ M) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, h.NB, n, B0, sr2lnkrtTuHvL h h.NO h.nT h.nW,
        sr2lnkrtTuBqSVal off h.nT h.nW (sr2lnkrtTuNbVf Wn bb T E' Pm Rm wd),
        sr2lnkrtTuKT sr2lnkrtTuLayK n (sr2lnkrtTuBqT sr2lnkrtTuLayK nb h.nT
          (130 + (130 + (130 + (130 + (130 + (130 + sr2lnkrtTuNbTf Wn N Wm Cb R tT tE tP tR + 15) + 15) + 15)
            + 15) + 15) + 15))⟩ done := by
  have hlen := sr2lnkrtTuHvL_len h h.NO h.nT h.nW
  have hc := sr2lnkrtTuLay_mono B0 z
  have hcc := sr2lnkrtTuChAS_cols B0 z
  have hE' := sr2lnkrtTuChAE_eq B0 z
  have hBE := C.BE
  have hEPB := C.EPB
  have hvW' : ∀ s < (sr2lnkrtTuHvL h h.NO h.nT h.nW).length,
      (((sr2lnkrtTuHvL h h.NO h.nT h.nW).getD s 0 : ℕ) : ℤ) ≤ lim.word :=
    fun s hs => by
      rw [hlen] at hs; rw [sr2lnkrtTuHvL_getD h _ _ _ s hs]; exact hvW s hs
  have hnW1 : 1 ≤ h.nW := by rw [hnWz]; exact hnW1z
  have hn' : n = h.nW * off h.nT := by rw [hn, hnT, hoff, hnWz]
  dsimp only [Sr2lnkrtTuChAStuff]
  refine ⟨fun μ hx hh => ?_, ?_, ⟨by omega, by omega⟩, ⟨le_rfl, by rw [hlen]; omega⟩, ?_⟩
  · have hcol : ∀ {T : ℕ} {y : ℕ → ℕ}, (T, z.nT, y) ∈ done → (∀ τ, (y τ : ℤ) ≤ lim.word) →
        T + z.nT ≤ sr2lnkrtTuLayNB B0 z → B0 + sr2lnkrtTuLayK ≤ T →
        Sr2lnkrtTuInCol lim.word lim.space PB D h.NB n B0 sr2lnkrtTuLayK h.nT μ T y M := by
      intro T y hmem hyW hT1 hT2
      have hd1 := hdone _ hmem
      simp only at hd1
      exact ⟨by omega, ⟨Or.inl (by omega), Or.inr (by omega), Or.inl (by omega)⟩,
        fun τ hτ => hh _ hmem τ (by show τ < z.nT; omega), hyW, by omega⟩
    have c1 := hcol (T := h.Cx) (by rw [hcx]; exact hmx) hxW (by omega) (by omega)
    have c2 := hcol (T := h.Ck) (by rw [hck]; exact hmk) hκW (by omega) (by omega)
    have c3 := hcol (T := h.Cb) (by rw [hcb]; exact hmb) hbW (by omega) (by omega)
    have c4 := hcol (T := h.Cl) (by rw [hcl]; exact hml) hlW (by omega) (by omega)
    have c5 := hcol (T := h.Cd) (by rw [hcd]; exact hmd) hdW (by omega) (by omega)
    have c6 := hcol (T := h.Ck1) (by rw [hck1]; exact hm1) h1W (by omega) (by omega)
    have hOffμ : ∀ c ≤ h.nT, μ (h.NO + c) = (off c : ℤ) := fun c hc' => by
      rw [hOz]; exact hh _ hmOW c (by show c < z.nT + 1; omega)
    have hwd : ∀ τ < h.nT, ∀ i < h.nW, μ (dw τ + i) = wd τ i := by
      intro τ hτ i hi
      have hτ' : τ < z.nT := by omega
      have hi' : i < z.nW := by omega
      have hq := hqf τ hτ'
      have hlt : qf τ * z.nW + i < z.nE * z.nW := by
        have := Nat.mul_le_mul_right z.nW (show qf τ + 1 ≤ z.nE from hq)
        rw [Nat.add_mul, one_mul] at this
        omega
      rw [hdw τ hτ', hwdv τ hτ' i hi', show sr2lnkrtTuLayDWE B0 z + qf τ * z.nW + i =
        sr2lnkrtTuLayDWE B0 z + (qf τ * z.nW + i) by ring]
      exact hh _ hmDWE _ hlt
    have hKeep : ∀ τ < h.nT, Sr2lnkrtTuKeep PB D h.NB n B0 sr2lnkrtTuLayK (dw τ) h.nW := by
      intro τ hτ
      have hτ' : τ < z.nT := by omega
      have hq := hqf τ hτ'
      have hlt : qf τ * z.nW + z.nW ≤ z.nE * z.nW := by
        have := Nat.mul_le_mul_right z.nW (show qf τ + 1 ≤ z.nE from hq)
        rwa [Nat.add_mul, one_mul] at this
      have := hdw τ hτ'
      refine ⟨Or.inl (by omega), Or.inr (by omega), Or.inl (by omega)⟩
    have hDS : ∀ τ < h.nT, dw τ + h.nW ≤ lim.space := by
      intro τ hτ
      have hτ' : τ < z.nT := by omega
      have hq := hqf τ hτ'
      have hlt : qf τ * z.nW + z.nW ≤ z.nE * z.nW := by
        have := Nat.mul_le_mul_right z.nW (show qf τ + 1 ≤ z.nE from hq)
        rwa [Nat.add_mul, one_mul] at this
      have := hdw τ hτ'
      omega
    exact sr2lnkrtTuInNb_meets (lim := lim) (P := P) (p := p) (d := d + 1) (D := D) (fp := fp) (q := q) C
      (H := B0) (n := n) (offA := h.NO) (nb := nb) (μ := μ) off ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩
      (Or.inl (by omega)) hp hfp hq hdiv hpow hlog hmono h0 hn' hnb hnW1 hdvn (by rw [hnT, hoff]; exact hm) hD hsp hsw
      (by omega) hvW hOffμ ⟨by omega, by omega⟩ (Or.inr (by omega)) (Or.inl (by omega)) hW hMW c1 c2 c3 c4 c5 c6
      (hT0 μ hx hh) (hE0 μ hx hh) (hP6 μ hx hh) (hR0 μ hx hh) hTv hEv hPv hRv hW1' hN hwd hKeep hwm hDS hMd hW1 hdvN hCb hρ hM
  · exact sr2lnkrtTuChAS_seqOk (M := lim.space) hsw (by omega) (by omega) (by omega) (by omega) hvW'
  · intro t ht
    obtain ⟨h1, h2, h3⟩ := hdone t ht
    simp only [Sr2lnkrtTuChACDisj]
    rw [hlen]
    exact ⟨Or.inr (by omega), by rcases h3 with h | h <;> [left; right] <;> omega, Or.inl (by omega)⟩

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
# Nested kind RAM, wTups chain A: the MKX and MKT stages of the list (`ModSr2LayNestedKindRamTuChAS7`)

Prefix `sr2lnkrtTuChAS`. **`sr2lnkrtTuChAS_mkx`** / **`sr2lnkrtTuChAS_mkt`**: `Sr2lnkrtTuChAStuff` of the label tables
`MKX[κ nI + g] = mkX κ g = tagIx (mk κ g)` and `MKT[κ nI + g] = mkT κ g = mk κ g` (`hmkX`, `hmkT` give the closed form).
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 8000000 in
theorem sr2lnkrtTuChAS_mkx {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {z : Sr2lnkrtTuSz} {Λ : Sr2lnkrexrL} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm) (hE : E = sr2lnkrtTuChAE B0 z)
    (hMKXz : h.MKX = sr2lnkrtTuLayMKX B0 z) (hnMK : z.nMK = h.nF * h.nI)
    {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) {FT FF FI : Sr2lnkrexrF} {wm X : ℕ}
    (HF : Sr2lnkretxH Y FT FF FI Λ ks wm) (hKc : h.Kc = Γ.Kc)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h 0 0 0).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog
      (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL h 0 0 0).length
        (sr2lnkrtTuChAMkxB FT FF FI Λ (sr2lnkrtTuHvL h 0 0 0).length))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL h 0 0 0).length
        (sr2lnkrtTuChAMkxB FT FF FI Λ (sr2lnkrtTuHvL h 0 0 0).length)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h 0 0 0 s : ℕ) : ℤ) ≤ lim.word)
    (hI : 1 ≤ h.nI) (hXn : h.nF * h.nI ≤ X) (hXW : ((16 * (X + h.nI + 2) : ℕ) : ℤ) ≤ lim.word)
    (hW : ((16 * sr2lnkretxM (h.t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G h.t FT.wl.length FF.wl.length
      FI.wl.length wm (sr2lnkretxBT Y h.t).prod (sr2lnkretxBF Y h.t).prod (sr2lnkretxBI Y h.t).prod X :
        ℕ) : ℤ) ≤ lim.word)
    {mkX : ℕ → ℕ → ℕ} (hmkX : ∀ κ g, mkX κ g = Y.tagIx h.t (sr2lnktMk Y h.t κ g))
    {done : List Sr2lnkrtTuChATab}
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧
      (t.1 + t.2.1 ≤ sr2lnkrtTuLayMKX B0 z ∨ sr2lnkrtTuLayMKX B0 z + z.nMK ≤ t.1)) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, sr2lnkrtTuLayMKX B0 z, z.nMK, B0, sr2lnkrtTuHvL h 0 0 0, fun i => mkX (i / h.nI) (i % h.nI),
        sr2lnkrtTuKT (sr2lnkrtTuHvL h 0 0 0).length z.nMK
          (sr2lnkrtTuChAMkxT X (sr2lnkretxT (h.t * Λ.G * Γ.Kc * 2) FT.wl.length FF.wl.length
            FI.wl.length wm (sr2lnkretxBF Y h.t).prod (sr2lnkretxBI Y h.t).prod X) +
            80 * (sr2lnkrtTuHvL h 0 0 0).length)⟩ done := by
  have hlen := sr2lnkrtTuHvL_len h 0 0 0
  have hc := sr2lnkrtTuLay_mono B0 z
  have hcc := sr2lnkrtTuChAS_cols B0 z
  have hE' := sr2lnkrtTuChAE_eq B0 z
  have hBE := C.BE
  have hEPB := C.EPB
  have hvW' : ∀ s < (sr2lnkrtTuHvL h 0 0 0).length,
      (((sr2lnkrtTuHvL h 0 0 0).getD s 0 : ℕ) : ℤ) ≤ lim.word :=
    fun s hs => by
      rw [hlen] at hs; rw [sr2lnkrtTuHvL_getD h _ _ _ s hs]; exact hvW s hs
  dsimp only [Sr2lnkrtTuChAStuff]
  refine ⟨fun μ hx hh => ?_, ?_, ⟨by omega, by omega⟩, ⟨le_rfl, by rw [hlen]; omega⟩, ?_⟩
  · have := sr2lnkrtTuChAMkx_meets (lim := lim) (P := P) (p := p) (d := d + 1) (D := D) C hx (H := B0)
      ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ (Or.inl (by omega)) Y hZ HF hKc hp hfp hq hdiv hpow hlog hD hsp hsw
      (by omega) hvW hI hXn hXW hW
    rw [← hnMK, hMKXz] at this
    refine this.mono le_rfl fun r μ' hP => sr2lnkrtTuChAS_kpost_val (fun i hi => ?_) hP
    simp only [hmkX]
  · exact sr2lnkrtTuChAS_seqOk (M := lim.space) hsw (by omega) (by omega) (by omega) (by omega) hvW'
  · intro t ht
    obtain ⟨h1, h2, h3⟩ := hdone t ht
    simp only [Sr2lnkrtTuChACDisj]
    rw [hlen]
    exact ⟨Or.inr (by omega), h3, Or.inl (by omega)⟩

set_option maxHeartbeats 8000000 in
theorem sr2lnkrtTuChAS_mkt {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {z : Sr2lnkrtTuSz} {Λ : Sr2lnkrexrL} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm) (hE : E = sr2lnkrtTuChAE B0 z)
    (hMKXz : h.MKX = sr2lnkrtTuLayMKX B0 z) (hMKTz : h.MKT = sr2lnkrtTuLayMKT B0 z)
    (hnMK : z.nMK = h.nF * h.nI)
    {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    {FT FA : Sr2lnkrexrF} {wm X : ℕ}
    (hbA : FA.bs Λ h.t h.Kc ks = sr2lnkrtEdStBA (Γ := Γ) h.t)
    (hbT : FT.bs Λ h.t h.Kc ks = sr2lnklBs h.t (sr2lnklG ent) Γ.Kc 2 Y.rT)
    (hT : FT.nk = 2) (hA : FA.nk = 5) (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm)
    (hmk : ∀ i < h.nF * h.nI, Γ.tag h.t (sr2lnktMk Y h.t (i / h.nI) (i % h.nI)) =
      sr2lnktMk Y h.t (i / h.nI) (i % h.nI))
    (hxX : ∀ i < h.nF * h.nI, Y.tagIx h.t (sr2lnktMk Y h.t (i / h.nI) (i % h.nI)) ≤ X)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h 0 0 0).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog
      (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL h 0 0 0).length
        (sr2lnkrtTuChAMktB FT FA Λ (sr2lnkrtTuHvL h 0 0 0).length))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuKPhE 0 (sr2lnkrtTuHvL h 0 0 0).length
        (sr2lnkrtTuChAMktB FT FA Λ (sr2lnkrtTuHvL h 0 0 0).length)) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h 0 0 0 s : ℕ) : ℤ) ≤ lim.word)
    (hXW : (X : ℤ) ≤ lim.word)
    (hW : ((16 * sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t FA.wl.length
      FT.wl.length wm (FA.bs Λ h.t h.Kc ks).prod (FT.bs Λ h.t h.Kc ks).prod X : ℕ) : ℤ) ≤ lim.word)
    {mkT mkX : ℕ → ℕ → ℕ} (hmkT : ∀ κ g, mkT κ g = sr2lnktMk Y h.t κ g)
    (hmkX : ∀ κ g, mkX κ g = Y.tagIx h.t (sr2lnktMk Y h.t κ g))
    {done : List Sr2lnkrtTuChATab}
    (hmX : (sr2lnkrtTuLayMKX B0 z, z.nMK, fun i => mkX (i / h.nI) (i % h.nI)) ∈ done)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧
      (t.1 + t.2.1 ≤ sr2lnkrtTuLayMKT B0 z ∨ sr2lnkrtTuLayMKT B0 z + z.nMK ≤ t.1)) :
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0
      ⟨p, sr2lnkrtTuLayMKT B0 z, z.nMK, B0, sr2lnkrtTuHvL h 0 0 0, fun i => mkT (i / h.nI) (i % h.nI),
        sr2lnkrtTuKT (sr2lnkrtTuHvL h 0 0 0).length z.nMK
          (200 + sr2lnkrtEdTtLT (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) FA.wl.length
            FT.wl.length wm X (FA.bs Λ h.t h.Kc ks).prod (FT.bs Λ h.t h.Kc ks).prod +
            80 * (sr2lnkrtTuHvL h 0 0 0).length)⟩ done := by
  have hlen := sr2lnkrtTuHvL_len h 0 0 0
  have hc := sr2lnkrtTuLay_mono B0 z
  have hcc := sr2lnkrtTuChAS_cols B0 z
  have hE' := sr2lnkrtTuChAE_eq B0 z
  have hBE := C.BE
  have hEPB := C.EPB
  have hvW' : ∀ s < (sr2lnkrtTuHvL h 0 0 0).length,
      (((sr2lnkrtTuHvL h 0 0 0).getD s 0 : ℕ) : ℤ) ≤ lim.word :=
    fun s hs => by
      rw [hlen] at hs; rw [sr2lnkrtTuHvL_getD h _ _ _ s hs]; exact hvW s hs
  dsimp only [Sr2lnkrtTuChAStuff]
  refine ⟨fun μ hx hh => ?_, ?_, ⟨by omega, by omega⟩, ⟨le_rfl, by rw [hlen]; omega⟩, ?_⟩
  · have hμX : ∀ i < h.nF * h.nI, μ (h.MKX + i) =
        ((Y.tagIx h.t (sr2lnktMk Y h.t (i / h.nI) (i % h.nI)) : ℕ) : ℤ) := fun i hi => by
      have := hh _ hmX i (by show i < z.nMK; omega)
      simp only [hmkX] at this
      rw [hMKXz]; exact this
    have := sr2lnkrtTuChAMkt_meets (lim := lim) (P := P) (p := p) (d := d + 1) (D := D) C hx (H := B0)
      ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) Y hbA hbT hT hA hwA hwT hmk hμX hxX hp hfp hq hdiv hpow hlog hD hsp hsw
      (by omega) hvW hXW hW
    rw [← hnMK, hMKTz] at this
    refine this.mono le_rfl fun r μ' hP => sr2lnkrtTuChAS_kpost_val (fun i hi => ?_) hP
    simp only [hmkT]
  · exact sr2lnkrtTuChAS_seqOk (M := lim.space) hsw (by omega) (by omega) (by omega) (by omega) hvW'
  · intro t ht
    obtain ⟨h1, h2, h3⟩ := hdone t ht
    simp only [Sr2lnkrtTuChACDisj]
    rw [hlen]
    exact ⟨Or.inr (by omega), h3, Or.inl (by omega)⟩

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
# Nested kind RAM, wTups chain A: the instance of the front chain (`ModSr2LayNestedKindRamTuChAInst`)

Prefix `sr2lnkrtTuChAI`. **`sr2lnkrtTuChAInst_ok`**: the chain hypothesis `Sr2lnkrtTuChAC_ok` of the 19-stage list
`[sId, sOnes, sCx, sCk, sCb, sCl, sCd, sCk1, sCR, sCN, sCJ, sOW, sON, sOJ, sDwe, sWb, sNb, sMkx, sMkt]` from one hypothesis per stage.
A stage hypothesis for the stages other than ID / ONES has the form `Sr2lnkrtTuChAIG .. s pre`: for every list `done` that contains
the tables `pre` (a prefix of `sr2lnkrtTuChAFinTabs`) and whose tables all lie in the layout outside the stage's own table, the
`Sr2lnkrtTuChAStuff` of the stage holds. Each `Stuff` lemma (`sr2lnkrtTuChAS_col _cd _six _pk _dwe _wb _nb _mkx _mkt`) gives exactly this
(`hdone := hgood`, memberships `hm _ (by simp [..])`), and the disjointness of `_col _cd _pk` follows from `sr2lnkrtTuChAI_disj`.

The closed front theorem `sr2lnkrtTuChAFront_inst` is in `ModSr2LayNestedKindRamTuChAInstF` (statement: the front chain `pF` meets
`Sr2lnkrtTuChAPost` at `LayHv B0 z ..`; hypotheses: layout `hE : E = ChAE B0 z`, `E ≤ PB`, REP stage program, stage records `sId .. sMkt` with
`hL : ∀ qf, L0.map ChACTab = FinTabs.tail`, `h1 h2` (`Stuff`), `h3 .. h19` (`Sr2lnkrtTuChAIG`), `hbody`, totals). Bridges: `ModSr2LayNestedKindRamTuChAInstB`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A table `t` of `done` lies in the layout outside the stage `s`'s own table. -/
def Sr2lnkrtTuChAIGood (B0 E : ℕ) (s : Sr2lnkrtTuChAStg) (t : Sr2lnkrtTuChATab) : Prop :=
  B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ s.A ∨ s.A + s.n ≤ t.1)

/-- The stage hypothesis, for every `done` that holds the tables `pre`. -/
def Sr2lnkrtTuChAIG (lim : Limits) (P : Program) (d PB D B0 E : ℕ) (μ0 : ℕ → ℤ) (s : Sr2lnkrtTuChAStg)
    (pre : List Sr2lnkrtTuChATab) : Prop :=
  ∀ done : List Sr2lnkrtTuChATab, (∀ t ∈ pre, t ∈ done) → (∀ t ∈ done, Sr2lnkrtTuChAIGood B0 E s t) →
    Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 s done

/-- The tables written before the `m`-th stage (REP and the first `m - 1` stages). -/
abbrev sr2lnkrtTuChAIPre (B0 : ℕ) (z : Sr2lnkrtTuSz) (dweV : ℕ → ℕ) (wV nV : ℕ → ℕ → ℕ → ℕ)
    (qf xv κv bv lv dw k1 cr cn cj : ℕ → ℕ) (mkT mkX : ℕ → ℕ → ℕ) (m : ℕ) : List Sr2lnkrtTuChATab :=
  (sr2lnkrtTuChAFinTabs B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX).take m

/-- Disjointness of a stage from a table of `done` follows from `Good` (header at `B0`, `hv.length ≤ K`, `E ≤ PB`). -/
theorem sr2lnkrtTuChAI_disj {PB D B0 E : ℕ} {s : Sr2lnkrtTuChAStg} {t : Sr2lnkrtTuChATab}
    (hEPB : E ≤ PB) (hH : s.H = B0) (hK : s.hv.length ≤ sr2lnkrtTuLayK)
    (h : Sr2lnkrtTuChAIGood B0 E s t) : Sr2lnkrtTuChACDisj PB D s t := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨Or.inr (by omega), h3, Or.inl (by omega)⟩


set_option hygiene false in
/-- Close the `Good` side goal of a stage by cases on the explicit `done` list. -/
macro "chai_good" : tactic => `(tactic| (
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (simp only [Sr2lnkrtTuChAIGood, sr2lnkrtTuChACTab, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10, hA11, hA12, hA13, hA14, hA15, hA16, hA17, hA18, hA19, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12, hn13, hn14, hn15, hn16, hn17, hn18, hn19, sr2lnkrtTuLayOW, sr2lnkrtTuLayH, sr2lnkrtTuLayON, sr2lnkrtTuLayOJ, sr2lnkrtTuLayREP, sr2lnkrtTuLayCx, sr2lnkrtTuLayCk, sr2lnkrtTuLayCb, sr2lnkrtTuLayCl, sr2lnkrtTuLayCd, sr2lnkrtTuLayCk1, sr2lnkrtTuLayDWE, sr2lnkrtTuLayWB, sr2lnkrtTuLayNB, sr2lnkrtTuLayMKT, sr2lnkrtTuLayMKX, sr2lnkrtTuLayRCL, sr2lnkrtTuLayVOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayJOF, sr2lnkrtTuLayEnd, sr2lnkrtTuLayK, sr2lnkrtTuChAID, sr2lnkrtTuChACR, sr2lnkrtTuChACN, sr2lnkrtTuChACJ, sr2lnkrtTuChAONES, sr2lnkrtTuChAE]; clear * - hE; omega)))

set_option hygiene false in
/-- Close the membership side goal of a stage. -/
macro "chai_mem" : tactic => `(tactic| (
  intro t ht
  simp only [sr2lnkrtTuChAIPre, hF, List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero, List.mem_cons,
    List.not_mem_nil, or_false] at ht ⊢
  tauto))

/-! ## Address-sorted layout facts (shrink) -/

/-- The intervals of `S` follow each other from `lo`, all below `hi`. -/
private def sr2lnkrtTuChAIOk (hi : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | lo, [] => lo ≤ hi
  | lo, (a, n) :: S => lo ≤ a ∧ sr2lnkrtTuChAIOk hi (a + n) S

private def sr2lnkrtTuChAIAt : List (ℕ × ℕ) → ℕ → ℕ × ℕ
  | [], _ => (0, 0)
  | x :: _, 0 => x
  | _ :: S, k + 1 => sr2lnkrtTuChAIAt S k

private def sr2lnkrtTuChAIAtT : List Sr2lnkrtTuChATab → ℕ → ℕ × ℕ
  | [], _ => (0, 0)
  | t :: _, 0 => (t.1, t.2.1)
  | _ :: l, k + 1 => sr2lnkrtTuChAIAtT l k

private def sr2lnkrtTuChAILt : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => false
  | _ :: _, 0 => true
  | _ :: S, k + 1 => sr2lnkrtTuChAILt S k

/-- The tables in address order (`r` is REP). -/
private def sr2lnkrtTuChAIPerm (r : ℕ × ℕ) (l : List Sr2lnkrtTuChATab) : List (ℕ × ℕ) :=
  [sr2lnkrtTuChAIAtT l 11, sr2lnkrtTuChAIAtT l 12, sr2lnkrtTuChAIAtT l 13, r, sr2lnkrtTuChAIAtT l 2, sr2lnkrtTuChAIAtT l 3, sr2lnkrtTuChAIAtT l 4, sr2lnkrtTuChAIAtT l 5, sr2lnkrtTuChAIAtT l 6, sr2lnkrtTuChAIAtT l 7, sr2lnkrtTuChAIAtT l 14, sr2lnkrtTuChAIAtT l 0, sr2lnkrtTuChAIAtT l 8, sr2lnkrtTuChAIAtT l 9, sr2lnkrtTuChAIAtT l 10, sr2lnkrtTuChAIAtT l 1, sr2lnkrtTuChAIAtT l 15, sr2lnkrtTuChAIAtT l 16, sr2lnkrtTuChAIAtT l 18, sr2lnkrtTuChAIAtT l 17]

private theorem sr2lnkrtTuChAI_okle {hi : ℕ} : ∀ {lo : ℕ} {S : List (ℕ × ℕ)},
    sr2lnkrtTuChAIOk hi lo S → lo ≤ hi
  | _, [], h => h
  | _, (a, n) :: _, h => Nat.le_trans h.1 (Nat.le_trans (Nat.le_add_right a n) (sr2lnkrtTuChAI_okle h.2))

private theorem sr2lnkrtTuChAI_okmem {hi : ℕ} : ∀ {lo : ℕ} {S : List (ℕ × ℕ)} {i : ℕ},
    sr2lnkrtTuChAIOk hi lo S → sr2lnkrtTuChAILt S i = true →
    lo ≤ (sr2lnkrtTuChAIAt S i).1 ∧ (sr2lnkrtTuChAIAt S i).1 + (sr2lnkrtTuChAIAt S i).2 ≤ hi
  | _, [], _, _, h' => absurd h' Bool.false_ne_true
  | _, (_, _) :: _, 0, h, _ => ⟨h.1, sr2lnkrtTuChAI_okle h.2⟩
  | _, (a, n) :: _, _ + 1, h, h' =>
    have q := sr2lnkrtTuChAI_okmem h.2 h'
    ⟨Nat.le_trans h.1 (Nat.le_trans (Nat.le_add_right a n) q.1), q.2⟩

private theorem sr2lnkrtTuChAI_oklt {hi : ℕ} : ∀ {lo : ℕ} {S : List (ℕ × ℕ)} {i j : ℕ},
    sr2lnkrtTuChAIOk hi lo S → i < j → sr2lnkrtTuChAILt S j = true →
    (sr2lnkrtTuChAIAt S i).1 + (sr2lnkrtTuChAIAt S i).2 ≤ (sr2lnkrtTuChAIAt S j).1
  | _, [], _, _, _, _, h' => absurd h' Bool.false_ne_true
  | _, _ :: _, _, 0, _, hij, _ => absurd hij (Nat.not_lt_zero _)
  | _, (_, _) :: _, 0, _ + 1, h, _, h' => (sr2lnkrtTuChAI_okmem h.2 h').1
  | _, (_, _) :: _, _ + 1, _ + 1, h, hij, h' =>
    have q := sr2lnkrtTuChAI_oklt h.2 (Nat.lt_of_succ_lt_succ hij) h'
    q

/-- Two different positions of an `Ok` list: in range and disjoint. -/
private theorem sr2lnkrtTuChAI_gd {hi lo : ℕ} {S : List (ℕ × ℕ)} (hS : sr2lnkrtTuChAIOk hi lo S)
    (i j : ℕ) (h : (sr2lnkrtTuChAILt S i && sr2lnkrtTuChAILt S j && !(Nat.beq i j)) = true) :
    lo ≤ (sr2lnkrtTuChAIAt S i).1 ∧ (sr2lnkrtTuChAIAt S i).1 + (sr2lnkrtTuChAIAt S i).2 ≤ hi ∧
      ((sr2lnkrtTuChAIAt S i).1 + (sr2lnkrtTuChAIAt S i).2 ≤ (sr2lnkrtTuChAIAt S j).1 ∨
        (sr2lnkrtTuChAIAt S j).1 + (sr2lnkrtTuChAIAt S j).2 ≤ (sr2lnkrtTuChAIAt S i).1) := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hi', hj⟩, hij⟩ := h
  obtain ⟨h1, h2⟩ := sr2lnkrtTuChAI_okmem hS hi'
  refine ⟨h1, h2, ?_⟩
  rcases Nat.lt_or_gt_of_ne (Nat.ne_of_beq_eq_false hij) with h | h
  · exact Or.inl (sr2lnkrtTuChAI_oklt hS h hj)
  · exact Or.inr (sr2lnkrtTuChAI_oklt hS h hi')

private theorem sr2lnkrtTuChAI_c {hi lo a n : ℕ} {S : List (ℕ × ℕ)} (h1 : lo ≤ a)
    (h2 : sr2lnkrtTuChAIOk hi (a + n) S) : sr2lnkrtTuChAIOk hi lo ((a, n) :: S) := ⟨h1, h2⟩

private theorem sr2lnkrtTuChAI_n {hi lo : ℕ} (h : lo ≤ hi) : sr2lnkrtTuChAIOk hi lo [] := h

private theorem sr2lnkrtTuChAI_w (B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuChAONES B0 z + (z.nT + 1) ≤ sr2lnkrtTuLayWB B0 z := by
  unfold sr2lnkrtTuChAONES sr2lnkrtTuChACJ sr2lnkrtTuChACN sr2lnkrtTuChACR sr2lnkrtTuChAID sr2lnkrtTuLayWB
  omega

private theorem sr2lnkrtTuChAI_e (B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuLayMKX B0 z + z.nMK ≤ sr2lnkrtTuChAE B0 z := by
  unfold sr2lnkrtTuChAE sr2lnkrtTuLayEnd sr2lnkrtTuLayJOF sr2lnkrtTuLayINV sr2lnkrtTuLayVOF sr2lnkrtTuLayRCL
  omega

private theorem sr2lnkrtTuChAI_S0 {B0 E : ℕ} {z : Sr2lnkrtTuSz} (hE : E = sr2lnkrtTuChAE B0 z) :
    sr2lnkrtTuChAIOk E (B0 + sr2lnkrtTuLayK)
      [(sr2lnkrtTuLayOW B0, z.nT + 1), (sr2lnkrtTuLayON B0 z, z.nT + 1), (sr2lnkrtTuLayOJ B0 z, z.nT + 1),
       (sr2lnkrtTuLayREP B0 z, z.nT), (sr2lnkrtTuLayCx B0 z, z.nT), (sr2lnkrtTuLayCk B0 z, z.nT),
       (sr2lnkrtTuLayCb B0 z, z.nT), (sr2lnkrtTuLayCl B0 z, z.nT), (sr2lnkrtTuLayCd B0 z, z.nT),
       (sr2lnkrtTuLayCk1 B0 z, z.nT), (sr2lnkrtTuLayDWE B0 z, z.nE * z.nW), (sr2lnkrtTuChAID B0 z, z.nT + 1),
       (sr2lnkrtTuChACR B0 z, z.nT), (sr2lnkrtTuChACN B0 z, z.nT), (sr2lnkrtTuChACJ B0 z, z.nT),
       (sr2lnkrtTuChAONES B0 z, z.nT + 1), (sr2lnkrtTuLayWB B0 z, z.nW * z.totW),
       (sr2lnkrtTuLayNB B0 z, z.nW * z.totN), (sr2lnkrtTuLayMKT B0 z, z.nMK),
       (sr2lnkrtTuLayMKX B0 z, z.nMK)] := by
  subst hE
  exact sr2lnkrtTuChAI_c (Nat.le_refl _) <| sr2lnkrtTuChAI_c (Nat.le_refl _) <| sr2lnkrtTuChAI_c (Nat.le_refl _) <| sr2lnkrtTuChAI_c (Nat.le_refl _) <| sr2lnkrtTuChAI_c (Nat.le_refl _) <| sr2lnkrtTuChAI_c (Nat.le_refl _) <| sr2lnkrtTuChAI_c (Nat.le_refl _) <| sr2lnkrtTuChAI_c (Nat.le_refl _) <| sr2lnkrtTuChAI_c (Nat.le_refl _) <| sr2lnkrtTuChAI_c (Nat.le_refl _) <| sr2lnkrtTuChAI_c (Nat.le_refl _) <| sr2lnkrtTuChAI_c (Nat.le_refl _) <| sr2lnkrtTuChAI_c (Nat.le_refl _) <| sr2lnkrtTuChAI_c (Nat.le_refl _) <| sr2lnkrtTuChAI_c (Nat.le_refl _) <| sr2lnkrtTuChAI_c (Nat.le_refl _) <| sr2lnkrtTuChAI_c (sr2lnkrtTuChAI_w B0 z) <| sr2lnkrtTuChAI_c (Nat.le_refl _) <| sr2lnkrtTuChAI_c (Nat.le_refl _) <| sr2lnkrtTuChAI_c (Nat.le_refl _) <| sr2lnkrtTuChAI_n (sr2lnkrtTuChAI_e B0 z)

private theorem sr2lnkrtTuChAI_fa {p : Sr2lnkrtTuChATab → Prop} {a : Sr2lnkrtTuChATab}
    {l : List Sr2lnkrtTuChATab} (h : p a) (hl : ∀ t ∈ l, p t) : ∀ t ∈ a :: l, p t :=
  List.forall_mem_cons.2 ⟨h, hl⟩

private theorem sr2lnkrtTuChAI_fa0 {p : Sr2lnkrtTuChATab → Prop} :
    ∀ t ∈ ([] : List Sr2lnkrtTuChATab), p t :=
  fun _ h => absurd h List.not_mem_nil

private theorem sr2lnkrtTuChAI_mem {F G done : List Sr2lnkrtTuChATab} (hF : F = G) (m : ℕ)
    (hd : (G.take m).reverse = done) : ∀ t ∈ F.take m, t ∈ done := by
  subst hF hd; intro t ht; exact List.mem_reverse.2 ht

set_option maxHeartbeats 8000000 in
/-- **The chain hypothesis of the front chain from one hypothesis per stage.** -/
theorem sr2lnkrtTuChAInst_ok {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ} {z : Sr2lnkrtTuSz}
    (hE : E = sr2lnkrtTuChAE B0 z)
    (dweV : ℕ → ℕ) (wV nV : ℕ → ℕ → ℕ → ℕ) (qf xv κv bv lv dw k1 cr cn cj : ℕ → ℕ) (mkT mkX : ℕ → ℕ → ℕ)
    (sId sOnes sCx sCk sCb sCl sCd sCk1 sCR sCN sCJ sOW sON sOJ sDwe sWb sNb sMkx sMkt : Sr2lnkrtTuChAStg)
    (hL : [sId, sOnes, sCx, sCk, sCb, sCl, sCd, sCk1, sCR, sCN, sCJ, sOW, sON, sOJ, sDwe, sWb, sNb, sMkx, sMkt].map sr2lnkrtTuChACTab =
      (sr2lnkrtTuChAFinTabs B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX).tail)
    (h1 : Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 sId [(sr2lnkrtTuLayREP B0 z, z.nT, qf)])
    (h2 : Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 sOnes [sr2lnkrtTuChACTab sId, (sr2lnkrtTuLayREP B0 z, z.nT, qf)])
    (h3 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sCx (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 3))
    (h4 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sCk (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 4))
    (h5 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sCb (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 5))
    (h6 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sCl (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 6))
    (h7 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sCd (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 7))
    (h8 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sCk1 (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 8))
    (h9 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sCR (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 9))
    (h10 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sCN (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 10))
    (h11 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sCJ (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 11))
    (h12 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sOW (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 12))
    (h13 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sON (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 13))
    (h14 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sOJ (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 14))
    (h15 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sDwe (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 15))
    (h16 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sWb (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 16))
    (h17 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sNb (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 17))
    (h18 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sMkx (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 18))
    (h19 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sMkt (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 19))
    : Sr2lnkrtTuChAC_ok lim P d PB D B0 E μ0 [sId, sOnes, sCx, sCk, sCb, sCl, sCd, sCk1, sCR, sCN, sCJ, sOW, sON, sOJ, sDwe, sWb, sNb, sMkx, sMkt] [(sr2lnkrtTuLayREP B0 z, z.nT, qf)] := by
  have hF : sr2lnkrtTuChAFinTabs B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX =
      (sr2lnkrtTuLayREP B0 z, z.nT, qf) :: [sId, sOnes, sCx, sCk, sCb, sCl, sCd, sCk1, sCR, sCN, sCJ, sOW, sON, sOJ, sDwe, sWb, sNb, sMkx, sMkt].map sr2lnkrtTuChACTab :=
    (congrArg (List.cons (sr2lnkrtTuLayREP B0 z, z.nT, qf)) hL).symm
  have hS : sr2lnkrtTuChAIOk E (B0 + sr2lnkrtTuLayK)
      (sr2lnkrtTuChAIPerm (sr2lnkrtTuLayREP B0 z, z.nT) ([sId, sOnes, sCx, sCk, sCb, sCl, sCd, sCk1, sCR, sCN, sCJ, sOW, sON, sOJ, sDwe, sWb, sNb, sMkx, sMkt].map sr2lnkrtTuChACTab)) :=
    (congrArg (fun l => sr2lnkrtTuChAIOk E (B0 + sr2lnkrtTuLayK)
      (sr2lnkrtTuChAIPerm (sr2lnkrtTuLayREP B0 z, z.nT) l)) hL).mpr (sr2lnkrtTuChAI_S0 hE)
  refine sr2lnkrtTuChAS_ok_cons h1 ?_
  refine sr2lnkrtTuChAS_ok_cons h2 ?_
  refine sr2lnkrtTuChAS_ok_cons (h3 _ ?_ ?_) ?_
  · exact sr2lnkrtTuChAI_mem hF 3 rfl
  · exact sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 15 4 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 11 4 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 3 4 rfl) sr2lnkrtTuChAI_fa0
  refine sr2lnkrtTuChAS_ok_cons (h4 _ ?_ ?_) ?_
  · exact sr2lnkrtTuChAI_mem hF 4 rfl
  · exact sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 4 5 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 15 5 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 11 5 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 3 5 rfl) sr2lnkrtTuChAI_fa0
  refine sr2lnkrtTuChAS_ok_cons (h5 _ ?_ ?_) ?_
  · exact sr2lnkrtTuChAI_mem hF 5 rfl
  · exact sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 5 6 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 4 6 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 15 6 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 11 6 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 3 6 rfl) sr2lnkrtTuChAI_fa0
  refine sr2lnkrtTuChAS_ok_cons (h6 _ ?_ ?_) ?_
  · exact sr2lnkrtTuChAI_mem hF 6 rfl
  · exact sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 6 7 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 5 7 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 4 7 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 15 7 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 11 7 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 3 7 rfl) sr2lnkrtTuChAI_fa0
  refine sr2lnkrtTuChAS_ok_cons (h7 _ ?_ ?_) ?_
  · exact sr2lnkrtTuChAI_mem hF 7 rfl
  · exact sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 7 8 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 6 8 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 5 8 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 4 8 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 15 8 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 11 8 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 3 8 rfl) sr2lnkrtTuChAI_fa0
  refine sr2lnkrtTuChAS_ok_cons (h8 _ ?_ ?_) ?_
  · exact sr2lnkrtTuChAI_mem hF 8 rfl
  · exact sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 8 9 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 7 9 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 6 9 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 5 9 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 4 9 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 15 9 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 11 9 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 3 9 rfl) sr2lnkrtTuChAI_fa0
  refine sr2lnkrtTuChAS_ok_cons (h9 _ ?_ ?_) ?_
  · exact sr2lnkrtTuChAI_mem hF 9 rfl
  · exact sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 9 12 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 8 12 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 7 12 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 6 12 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 5 12 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 4 12 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 15 12 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 11 12 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 3 12 rfl) sr2lnkrtTuChAI_fa0
  refine sr2lnkrtTuChAS_ok_cons (h10 _ ?_ ?_) ?_
  · exact sr2lnkrtTuChAI_mem hF 10 rfl
  · exact sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 12 13 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 9 13 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 8 13 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 7 13 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 6 13 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 5 13 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 4 13 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 15 13 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 11 13 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 3 13 rfl) sr2lnkrtTuChAI_fa0
  refine sr2lnkrtTuChAS_ok_cons (h11 _ ?_ ?_) ?_
  · exact sr2lnkrtTuChAI_mem hF 11 rfl
  · exact sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 13 14 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 12 14 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 9 14 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 8 14 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 7 14 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 6 14 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 5 14 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 4 14 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 15 14 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 11 14 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 3 14 rfl) sr2lnkrtTuChAI_fa0
  refine sr2lnkrtTuChAS_ok_cons (h12 _ ?_ ?_) ?_
  · exact sr2lnkrtTuChAI_mem hF 12 rfl
  · exact sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 14 0 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 13 0 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 12 0 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 9 0 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 8 0 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 7 0 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 6 0 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 5 0 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 4 0 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 15 0 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 11 0 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 3 0 rfl) sr2lnkrtTuChAI_fa0
  refine sr2lnkrtTuChAS_ok_cons (h13 _ ?_ ?_) ?_
  · exact sr2lnkrtTuChAI_mem hF 13 rfl
  · exact sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 0 1 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 14 1 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 13 1 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 12 1 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 9 1 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 8 1 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 7 1 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 6 1 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 5 1 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 4 1 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 15 1 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 11 1 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 3 1 rfl) sr2lnkrtTuChAI_fa0
  refine sr2lnkrtTuChAS_ok_cons (h14 _ ?_ ?_) ?_
  · exact sr2lnkrtTuChAI_mem hF 14 rfl
  · exact sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 1 2 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 0 2 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 14 2 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 13 2 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 12 2 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 9 2 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 8 2 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 7 2 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 6 2 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 5 2 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 4 2 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 15 2 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 11 2 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 3 2 rfl) sr2lnkrtTuChAI_fa0
  refine sr2lnkrtTuChAS_ok_cons (h15 _ ?_ ?_) ?_
  · exact sr2lnkrtTuChAI_mem hF 15 rfl
  · exact sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 2 10 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 1 10 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 0 10 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 14 10 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 13 10 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 12 10 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 9 10 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 8 10 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 7 10 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 6 10 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 5 10 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 4 10 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 15 10 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 11 10 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 3 10 rfl) sr2lnkrtTuChAI_fa0
  refine sr2lnkrtTuChAS_ok_cons (h16 _ ?_ ?_) ?_
  · exact sr2lnkrtTuChAI_mem hF 16 rfl
  · exact sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 10 16 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 2 16 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 1 16 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 0 16 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 14 16 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 13 16 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 12 16 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 9 16 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 8 16 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 7 16 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 6 16 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 5 16 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 4 16 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 15 16 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 11 16 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 3 16 rfl) sr2lnkrtTuChAI_fa0
  refine sr2lnkrtTuChAS_ok_cons (h17 _ ?_ ?_) ?_
  · exact sr2lnkrtTuChAI_mem hF 17 rfl
  · exact sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 16 17 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 10 17 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 2 17 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 1 17 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 0 17 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 14 17 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 13 17 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 12 17 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 9 17 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 8 17 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 7 17 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 6 17 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 5 17 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 4 17 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 15 17 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 11 17 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 3 17 rfl) sr2lnkrtTuChAI_fa0
  refine sr2lnkrtTuChAS_ok_cons (h18 _ ?_ ?_) ?_
  · exact sr2lnkrtTuChAI_mem hF 18 rfl
  · exact sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 17 19 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 16 19 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 10 19 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 2 19 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 1 19 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 0 19 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 14 19 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 13 19 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 12 19 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 9 19 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 8 19 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 7 19 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 6 19 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 5 19 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 4 19 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 15 19 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 11 19 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 3 19 rfl) sr2lnkrtTuChAI_fa0
  refine sr2lnkrtTuChAS_ok_cons (h19 _ ?_ ?_) ?_
  · exact sr2lnkrtTuChAI_mem hF 19 rfl
  · exact sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 19 18 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 17 18 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 16 18 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 10 18 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 2 18 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 1 18 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 0 18 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 14 18 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 13 18 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 12 18 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 9 18 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 8 18 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 7 18 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 6 18 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 5 18 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 4 18 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 15 18 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 11 18 rfl) <| sr2lnkrtTuChAI_fa (sr2lnkrtTuChAI_gd hS 3 18 rfl) sr2lnkrtTuChAI_fa0
  trivial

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
# Nested kind RAM, wTups package: numeric bundle of the front chain A (`ModSr2LayNestedKindRamTuAsF1`)

Prefix `sr2lnkrtTuAsF`. Agent FN.
-/

namespace APSPResearch.Modular.SharedRows

open Light

structure Sr2lnkrtTuFNum (W : ℤ) (S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ)
    (z : Sr2lnkrtTuSz) (Ds : List Sr2lnkrexE) : Prop where
  one : 1 ≤ Zb
  hW : ((S + 4000 * Zb : ℕ) : ℤ) ≤ W
  hPD : PB + D ≤ S
  hEPB : sr2lnkrtTuChAE B0 z ≤ PB
  aE : sr2lnkrtTuChAE B0 z ≤ S
  aP : P ≤ S
  aFR : FR ≤ S
  aEDGE : EDGE ≤ S
  aPOOL : POOL ≤ S
  znT : z.nT ≤ Zb
  znTg : z.nTg ≤ Zb
  znE : z.nE ≤ Zb
  znW : z.nW ≤ Zb
  zW : z.totW ≤ Zb
  zN : z.totN ≤ Zb
  zJ : z.totJ ≤ Zb
  znI : z.nI ≤ Zb
  znMK : z.nMK ≤ Zb
  znInv : z.nInv ≤ Zb
  zt : t ≤ Zb
  zKc : Kc ≤ Zb
  znF : nF ≤ Zb
  znB : nB ≤ Zb
  zPV : PV ≤ Zb
  zPA : PA ≤ Zb
  zSL : SL ≤ Zb
  zAO : AO ≤ Zb
  znPv : nPv ≤ Zb
  znR : numR ≤ Zb
  zEW : z.nE * z.nW ≤ Zb
  zWW : z.nW * z.totW ≤ Zb
  zWN : z.nW * z.totN ≤ Zb
  zFI : nF * z.nI ≤ Zb
  hnT1 : 1 ≤ z.nT
  /-- expression depths of the front stage bodies `Ds` (all the `e` of the `.s3 hl e` shapes) fit in `D` -/
  hD : ∀ e ∈ Ds, 3 + sr2lnkrexDep e ≤ D
  /-- REP stage bodies -/
  hD₁ : 3 + sr2lnkrexDep sr2lnkrtTuRpAE ≤ D
  hD₂ : 3 + sr2lnkrexDep (.v 2) ≤ D

section
variable {W : ℤ} {S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz} {Ds : List Sr2lnkrexE}

/-- Every layout address (and `ID, CR, CN, CJ, ONES`) is `≤ E`. -/
theorem sr2lnkrtTuAsF_lay_le (B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuLayOW B0 ≤ sr2lnkrtTuChAE B0 z ∧ sr2lnkrtTuLayON B0 z ≤ sr2lnkrtTuChAE B0 z ∧
    sr2lnkrtTuLayOJ B0 z ≤ sr2lnkrtTuChAE B0 z ∧ sr2lnkrtTuLayREP B0 z ≤ sr2lnkrtTuChAE B0 z ∧
    sr2lnkrtTuLayCx B0 z ≤ sr2lnkrtTuChAE B0 z ∧ sr2lnkrtTuLayCk B0 z ≤ sr2lnkrtTuChAE B0 z ∧
    sr2lnkrtTuLayCb B0 z ≤ sr2lnkrtTuChAE B0 z ∧ sr2lnkrtTuLayCl B0 z ≤ sr2lnkrtTuChAE B0 z ∧
    sr2lnkrtTuLayCd B0 z ≤ sr2lnkrtTuChAE B0 z ∧ sr2lnkrtTuLayCk1 B0 z ≤ sr2lnkrtTuChAE B0 z ∧
    sr2lnkrtTuLayDWE B0 z ≤ sr2lnkrtTuChAE B0 z ∧ sr2lnkrtTuLayWB B0 z ≤ sr2lnkrtTuChAE B0 z ∧
    sr2lnkrtTuLayNB B0 z ≤ sr2lnkrtTuChAE B0 z ∧ sr2lnkrtTuLayMKT B0 z ≤ sr2lnkrtTuChAE B0 z ∧
    sr2lnkrtTuLayMKX B0 z ≤ sr2lnkrtTuChAE B0 z ∧ sr2lnkrtTuLayINV B0 z ≤ sr2lnkrtTuChAE B0 z ∧
    B0 ≤ sr2lnkrtTuChAE B0 z := by
  simp only [sr2lnkrtTuChAE, sr2lnkrtTuChAONES, sr2lnkrtTuChACJ, sr2lnkrtTuChACN, sr2lnkrtTuChACR,
    sr2lnkrtTuChAID, sr2lnkrtTuLayEnd, sr2lnkrtTuLayJOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayVOF,
    sr2lnkrtTuLayRCL, sr2lnkrtTuLayMKX, sr2lnkrtTuLayMKT, sr2lnkrtTuLayNB, sr2lnkrtTuLayWB, sr2lnkrtTuLayDWE,
    sr2lnkrtTuLayCk1, sr2lnkrtTuLayCd, sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk, sr2lnkrtTuLayCx,
    sr2lnkrtTuLayREP, sr2lnkrtTuLayOJ, sr2lnkrtTuLayON, sr2lnkrtTuLayOW, sr2lnkrtTuLayH, sr2lnkrtTuLayK]
  generalize z.nE * z.nW = a
  generalize z.nW * z.totW = b
  generalize z.nW * z.totN = c
  generalize z.nI * z.totW = d
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

variable (N : Sr2lnkrtTuFNum W S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
include N

theorem Sr2lnkrtTuFNum.cast {x : ℕ} (hx : x ≤ S + 4000 * Zb) : (x : ℤ) ≤ W :=
  le_trans (by exact_mod_cast hx) N.hW

theorem Sr2lnkrtTuFNum.hsw {lim : Limits} (hS : lim.space = S) (hWd : lim.word = W) : (lim.space : ℤ) ≤ lim.word := by
  rw [hS, hWd]; exact N.cast (by omega)

/-- The header words of a stage are `≤ W`. -/
theorem Sr2lnkrtTuFNum.hvW {off m dv : ℕ} (ho : off ≤ S) (hm : m ≤ Zb) (hdv : dv ≤ Zb) :
    ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR)
      off m dv s : ℕ) : ℤ) ≤ W := by
  intro s hs
  refine N.cast ?_
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17⟩ := sr2lnkrtTuAsF_lay_le B0 z
  have := N.one; have := N.aE; have := N.aP; have := N.aFR; have := N.aEDGE; have := N.aPOOL
  have := N.znT; have := N.znTg; have := N.znW; have := N.znI; have := N.zt; have := N.zKc; have := N.znF
  have := N.znB; have := N.zPV; have := N.zPA; have := N.zSL; have := N.zAO; have := N.znPv; have := N.znR
  rcases Nat.lt_or_ge s 35 with h35 | h35
  · interval_cases s <;> simp only [sr2lnkrtTuHvf, sr2lnkrtTuLayHv] <;> omega
  · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 35 := ⟨s - 35, by omega⟩
    simp only [sr2lnkrtTuHvf, sr2lnkrtTuLayHv]
    split <;> simp <;> omega

end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: front chain A numerics, stages ID / ONES / columns (`ModSr2LayNestedKindRamTuAsF2`)

Prefix `sr2lnkrtTuAsF`. Agent FN. Stage wrappers of the `ChAS_*` lemmas with every numeric side goal discharged from
`Sr2lnkrtTuFNum` (see `AsF1`). Conventions: `lim.space = S`, `lim.word = W` (`hlim hword`), `hE : E = ChAE B0 z`, the header is `LayHv ..`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section
variable {W : ℤ} {S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz}
  {Ds : List Sr2lnkrexE}

theorem sr2lnkrtTuAsF_prK {Pg : Program} {D p : ℕ} {body : Sr2lnkrexE} (h : Sr2lnkrtTuHv) (off m dv : ℕ)
    (H : Sr2lnkrtTuChAPr Pg D sr2lnkrtTuLayK p body) :
    Sr2lnkrtTuChAPr Pg D (sr2lnkrtTuHvL h off m dv).length p body := by
  rw [sr2lnkrtTuHvL_len]; exact H

variable (N : Sr2lnkrtTuFNum W S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
include N



end

end APSPResearch.Modular.SharedRows

end
end

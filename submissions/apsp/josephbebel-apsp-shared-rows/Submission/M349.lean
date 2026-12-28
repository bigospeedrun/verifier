module

public import Submission.M119
public import Submission.M129
public import Submission.M136
public import Submission.M137
public import Submission.M139
public import Submission.M140
public import Submission.M165
public import Submission.M167
public import Submission.M171
public import Submission.M18
public import Submission.M196
public meta import Submission.M3
public import Submission.M32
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
# Shared-rows 2.8532298, S1b-2c de-merge: walking a chain (`ModSr2BandRound2DemWalk`)

`sr2dmWalkBody`: follow the chain of group solutions from the head `h` (`h = t + 1`, `0` ends,
next head `NXT[t]`) and probe every solution of it (`sr2dmTryBody`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The chain from head `h` is the list `L`: `h = t + 1` for the first `t`, then `NXT[t]`, … , `0`. -/
def sr2dmChain (μ : ℕ → ℤ) (NXT : ℕ) : ℤ → List ℕ → Prop
  | h, [] => h = 0
  | h, t :: L => h = (t : ℤ) + 1 ∧ sr2dmChain μ NXT (μ (NXT + t)) L

theorem sr2dmChain_congr {μ μ' : ℕ → ℤ} {NXT : ℕ} :
    ∀ (L : List ℕ) (h : ℤ), (∀ t ∈ L, μ' (NXT + t) = μ (NXT + t)) →
      (sr2dmChain μ' NXT h L ↔ sr2dmChain μ NXT h L)
  | [], _, _ => Iff.rfl
  | t :: L, h, hL => by
    simp only [sr2dmChain]
    rw [hL t (by simp), sr2dmChain_congr L _ (fun t' ht' => hL t' (by simp [ht']))]

theorem sr2dm_words_length {numR numI numJ w : ℕ} (l : List (SrSol numR numI numJ w)) :
    (l.flatMap srSolWords).length = 5 * l.length := srSolWords_flatMap_length l

section
variable {lim : Limits} {P : Program} {d : ℕ}

/-- Args `[h, NXT, SOLS, TT, numJ, LOFF, LVAL, r, i, e, POW, K, Q, OUT, c]`; `t` in `15`. -/
def sr2dmWalkBody (pTry : ℕ) : Stmt :=
  .while (k 0 <' v 0)
    (.set 15 (v 0 -' k 1) ;;
     .call pTry [v 15, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14] 14 ;;
     .set 0 (M (v 1 +' v 15))) ;;
  .set 0 (v 14)

/-- The locals of the walk. -/
def sr2dmWL (hv : ℤ) (NXT SOLS TT numJ LOFF LVAL r i e POW w Q OUT c : ℕ) (z : ℤ) : List ℤ :=
  [hv, (NXT : ℤ), (SOLS : ℤ), (TT : ℤ), (numJ : ℤ), (LOFF : ℤ), (LVAL : ℤ), (r : ℤ), (i : ℤ),
    (e : ℤ), (POW : ℤ), (w : ℤ), (Q : ℤ), (OUT : ℤ), (c : ℤ), z]

/-- Time of a walk along `n` solutions. -/
def sr2dmWalkT (w n : ℕ) : ℕ := n * (sr2dmTryT w + 30) + 10

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem sr2dmWalk_meets {p pTry pBS : ℕ} (hp : P[p]? = some (sr2dmWalkBody pTry))
    (hTry : P[pTry]? = some (sr2dmTryBody pBS)) (hBS : P[pBS]? = some srBinSearchBody)
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ0 μ : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (hC : Sr2dmCsrOk csr lim μ) {h : ℤ} {NXT SOLS POW OUT c : ℕ}
    (rv : Fin numR) (iv : Fin numI) (ev : ZMod (2 ^ w))
    (emT : ℕ → List (SrSol numR numI numJ w)) (L : List ℕ)
    (hch : sr2dmChain μ NXT h L)
    (hj : ∀ t ∈ L, (∃ jv : Fin numJ, μ (SOLS + 5 * t + 3) = (jv.val : ℤ) ∧
      emT t = sr2dmEm inst rv iv ev jv) ∧ SOLS + 5 * t + 3 < lim.space ∧ NXT + t < lim.space)
    (hpow : ∀ b < w, μ (POW + b) = ((2 ^ b : ℕ) : ℤ)) (hPS : POW + w ≤ lim.space)
    (hOS : OUT + 5 * c + 5 * (L.flatMap emT).length + 5 ≤ lim.space)
    (hout : ∀ a, (sr2stIn csr a ∨ (∃ t ∈ L, a = SOLS + 5 * t + 3 ∨ a = NXT + t) ∨
        (POW ≤ a ∧ a < POW + w)) →
      a < OUT + 5 * c ∨ OUT + 5 * c + 5 * (L.flatMap emT).length ≤ a)
    (hL0 : L ≠ [] → 0 < csr.lOff (numR * numJ)) (hd : d + 2 < lim.depth) :
    Meets lim P p d (sr2dmWL h NXT SOLS csr.T_TAB numJ csr.L_OFF csr.L_VAL rv.val iv.val ev.val
        POW w (2 ^ w) OUT c 0).dropLast μ (sr2dmWalkT w L.length)
      (fun r μ' => r = ((c + (L.flatMap emT).length : ℕ) : ℤ) ∧
        Seg μ' (OUT + 5 * c) ((L.flatMap emT).flatMap srSolWords) ∧
        ∀ a, (a < OUT + 5 * c ∨ OUT + 5 * c + 5 * (L.flatMap emT).length ≤ a) →
          μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2dmWalkBody sr2dmWalkT
  set emOf : List ℕ → List (SrSol numR numI numJ w) := fun L' => L'.flatMap emT with hemOf
  set n := (emOf L).length with hn
  have hsw := hC.sw
  have hw5 : (5 : ℤ) ≤ lim.word := by omega
  have hemle : ∀ j, (emOf (L.take j)).length ≤ n := by
    intro j
    have : L.flatMap emT = (L.take j).flatMap emT ++ (L.drop j).flatMap emT := by
      rw [← List.flatMap_append, List.take_append_drop]
    show ((L.take j).flatMap emT).length ≤ (L.flatMap emT).length
    rw [this, List.length_append]; omega
  let I : ℕ → State → Prop := fun j σ => ∃ (hv z : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (sr2dmWL hv NXT SOLS csr.T_TAB numJ csr.L_OFF csr.L_VAL rv.val iv.val ev.val
        POW w (2 ^ w) OUT (c + (emOf (L.take j)).length) z), μ'⟩ ∧
      sr2dmChain μ NXT hv (L.drop j) ∧
      Seg μ' (OUT + 5 * c) ((emOf (L.take j)).flatMap srSolWords) ∧
      ∀ a, (a < OUT + 5 * c ∨ OUT + 5 * c + 5 * (emOf (L.take j)).length ≤ a) → μ' a = μ a
  have hstart : I 0 ⟨frame (sr2dmWL h NXT SOLS csr.T_TAB numJ csr.L_OFF csr.L_VAL rv.val iv.val
      ev.val POW w (2 ^ w) OUT c 0).dropLast, μ⟩ := by
    refine ⟨h, 0, μ, ?_, by simpa using hch, by simp [hemOf, Seg], fun _ _ => rfl⟩
    set X := sr2dmWL h NXT SOLS csr.T_TAB numJ csr.L_OFF csr.L_VAL rv.val iv.val ev.val POW w
        (2 ^ w) OUT c 0 with hX
    have e1 : X.dropLast ++ List.replicate 1 0 = X := by simp [hX, sr2dmWL]
    simp only [List.take_zero, hemOf, List.flatMap_nil, List.length_nil, Nat.add_zero]
    rw [← frame_append_zeros X.dropLast 1, e1]
  refine Ends.next (L.length * (sr2dmTryT w + 30) + 4)
    ((Ends.whileConst I L.length (sr2dmTryT w + 25) hstart ?round ?done (by
      simp only [Cond.cost, Expr.cost]
      have := Nat.mul_le_mul_left L.length
        (show 1 + 1 + 1 + 1 + (sr2dmTryT w + 25) ≤ sr2dmTryT w + 30 by omega)
      omega)).mono le_rfl (fun σ h => h)) (by omega)
  case done =>
    rintro σ ⟨hv, z, μ', rfl, hc, hseg, hfr⟩
    rw [List.drop_length] at hc
    simp only [sr2dmChain] at hc
    subst hc
    rw [List.take_length] at hseg hfr ⊢
    refine ⟨by simp [Cond.Safe, Expr.Safe, sr2dmWL, frame]; omega,
      by simp [Cond.Holds, sr2dmWL, frame], ?_⟩
    refine Ends.setTo ((c + n : ℕ) : ℤ) ⟨by simp [sr2dmWL], hseg, hfr⟩
      (by simp [sr2dmWL, frame, hn]) (by simp only [Expr.cost]; omega)
  case round =>
    rintro j σ hjL ⟨hv, z, μ', rfl, hc, hseg, hfr⟩
    have hdj := List.drop_eq_getElem_cons hjL
    have htL0 := List.getElem_mem hjL
    have hemT1 : emOf (L.take (j + 1)) = emOf (L.take j) ++ emT L[j] := by
      simp only [hemOf]; rw [List.take_succ_eq_append_getElem hjL, List.flatMap_append]; simp
    generalize htt : L[j] = t at hdj htL0 hemT1
    rw [hdj] at hc
    obtain ⟨rfl, hc'⟩ := hc
    have htL : t ∈ L := htL0
    obtain ⟨⟨jv, hjt, hemt⟩, hjs, hNs⟩ := hj t htL
    have hlen1 := hemT1
    have hle := hemle (j + 1)
    rw [hlen1, List.length_append] at hle
    rw [hemt] at hle
    set cj := c + (emOf (L.take j)).length with hcj
    have hrd : ∀ a, (sr2stIn csr a ∨ (∃ t ∈ L, a = SOLS + 5 * t + 3 ∨ a = NXT + t) ∨
        (POW ≤ a ∧ a < POW + w)) → μ' a = μ a := fun a ha => hfr a (by
      rcases hout a ha with h1 | h1 <;> [left; right] <;> omega)
    have hC' : Sr2dmCsrOk csr lim μ' := hC.mono fun a ha => hrd a (Or.inl ha)
    have hTm := sr2dmTry_meets (lim := lim) (d := d + 1) (t := t) (SOLS := SOLS) (POW := POW)
      (OUT := OUT) (c := cj) hTry hBS csr hC' rv iv ev jv
      (by rw [hrd _ (Or.inr (Or.inl ⟨t, htL, Or.inl rfl⟩))]; exact hjt) hjs
      (fun b hb => by rw [hrd _ (Or.inr (Or.inr ⟨by omega, by omega⟩))]; exact hpow b hb) hPS
      (by have := sr2dmEm_length_le inst rv iv ev jv; omega) (hL0 (List.ne_nil_of_mem htL)) (by omega)
    refine ⟨by simp [Cond.Safe, Expr.Safe, sr2dmWL, frame]; omega,
      by simp [Cond.Holds, sr2dmWL, frame], ?_⟩
    light_set ((t : ℕ) : ℤ) using sr2dmWL
    light_call hTm using sr2dmWL with r μ2 ⟨rfl, hseg2, hfr2⟩
    have hN : μ2 (NXT + t) = μ (NXT + t) := by
      rw [hfr2 _ (by
        have := hout (NXT + t) (Or.inr (Or.inl ⟨t, htL, Or.inr rfl⟩))
        omega), hrd _ (Or.inr (Or.inl ⟨t, htL, Or.inr rfl⟩))]
    have mN : μ2 ((NXT : ℤ) + (t : ℤ)).toNat = μ (NXT + t) := by
      rw [show ((NXT : ℤ) + (t : ℤ)).toNat = NXT + t by omega]; exact hN
    light_set (μ (NXT + t)) using sr2dmWL, mN
    have hl2 : (emOf (L.take (j + 1))).length = (emOf (L.take j)).length +
        (sr2dmEm inst rv iv ev jv).length := by rw [hlen1, List.length_append, hemt]
    refine ⟨μ (NXT + t), (t : ℤ), μ2, ?_, hc', ?_, ?_⟩
    · simp only [State.mk.injEq, and_true]
      congr 1
      simp only [sr2dmWL, setLocal, hl2, hcj]
      push_cast; ring_nf
    · rw [hlen1, hemt, List.flatMap_append, seg_append, sr2dm_words_length]
      refine ⟨hseg.congr fun i hi => hfr2 _ (Or.inl ?_), ?_⟩
      · rw [sr2dm_words_length] at hi; omega
      · have : OUT + 5 * c + 5 * (emOf (L.take j)).length = OUT + 5 * cj := by omega
        rw [this]; exact hseg2
    · intro a ha
      rw [hl2] at ha
      rw [hfr2 a (by omega), hfr a (by omega)]

end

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
# Shared-rows 2.8532298, S1b-2c de-merge: one batch row (`ModSr2BandRound2DemRow`)

`sr2dmRowBody`: for the reads `p ∈ [p0, p0 + n)` of a row `r` with rotation `ξ`, if `REG[p] = 1`,
look up the chain of group solutions at the shifted read `(i, e − ξ)` (`HEAD[i·Q + (e − ξ)]`) and
walk it (`sr2dmWalkBody`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The shifted key of a read `p` under the rotation `ξ`. -/
def sr2dmKey {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (ξ : ZMod (2 ^ w)) (p : ℕ) : ℕ :=
  (csr.eI p).val * 2 ^ w + (csr.eD p - ξ).val

/-- What a read emits at a group solution `t` (`jOpt t`: its name `j`). -/
noncomputable def sr2dmEmP {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) (rv : Fin numR) (jOpt : ℕ → Option (Fin numJ))
    (p t : ℕ) : List (SrSol numR numI numJ w) :=
  (jOpt t).elim [] (sr2dmEm inst rv (csr.eI p) (csr.eD p))

/-- What a read emits. -/
noncomputable def sr2dmRd {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) (rv : Fin numR) (ξ : ZMod (2 ^ w)) (reg : Finset ℕ)
    (chainF : ℕ → List ℕ) (jOpt : ℕ → Option (Fin numJ)) (p : ℕ) :
    List (SrSol numR numI numJ w) := by
  classical
  exact if p ∈ reg then (chainF (sr2dmKey csr ξ p)).flatMap (sr2dmEmP csr rv jOpt p) else []

/-- What a row emits. -/
noncomputable def sr2dmRowL {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) (rv : Fin numR) (ξ : ZMod (2 ^ w)) (reg : Finset ℕ)
    (chainF : ℕ → List ℕ) (jOpt : ℕ → Option (Fin numJ)) (p0 n : ℕ) :
    List (SrSol numR numI numJ w) :=
  (List.range n).flatMap fun u => sr2dmRd csr rv ξ reg chainF jOpt (p0 + u)

/-- Time of a read. -/
noncomputable def sr2dmRdT {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) (ξ : ZMod (2 ^ w)) (reg : Finset ℕ)
    (chainF : ℕ → List ℕ) (p : ℕ) : ℕ := by
  classical
  exact 120 + if p ∈ reg then sr2dmWalkT w (chainF (sr2dmKey csr ξ p)).length else 0

/-- Time of a row. -/
noncomputable def sr2dmRowT {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) (ξ : ZMod (2 ^ w)) (reg : Finset ℕ)
    (chainF : ℕ → List ℕ) (p0 n : ℕ) : ℕ :=
  ∑ u ∈ Finset.range n, (sr2dmRdT csr ξ reg chainF (p0 + u) + 10) + 10

theorem sr2dm_range_fm_succ {α : Type} (f : ℕ → List α) (n : ℕ) :
    (List.range (n + 1)).flatMap f = (List.range n).flatMap f ++ f n := by
  rw [List.range_succ, List.flatMap_append]; simp

theorem sr2dm_range_fm_le {α : Type} (f : ℕ → List α) {j n : ℕ} (h : j ≤ n) :
    ((List.range j).flatMap f).length ≤ ((List.range n).flatMap f).length := by
  induction n with
  | zero => obtain rfl : j = 0 := by omega
            exact le_rfl
  | succ n ih =>
    rcases Nat.lt_or_ge j (n + 1) with h' | h'
    · rw [sr2dm_range_fm_succ, List.length_append]; have := ih (by omega); omega
    · obtain rfl : j = n + 1 := by omega
      exact le_rfl

theorem sr2dmKey_lt {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (ξ : ZMod (2 ^ w)) (p : ℕ) :
    sr2dmKey csr ξ p < numI * 2 ^ w := by
  unfold sr2dmKey
  have h1 := (csr.eI p).2
  have h2 : (csr.eD p - ξ).val < 2 ^ w := ZMod.val_lt _
  have : ((csr.eI p).val + 1) * 2 ^ w ≤ numI * 2 ^ w := Nat.mul_le_mul_right _ h1
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

section
variable {lim : Limits} {P : Program} {d : ℕ}

/-- Args `[p0, n, xi, r, REG, EI, ED, HEAD, NXT, SOLS, TT, numJ, LOFF, LVAL, POW, K, Q, OUT, c]`;
counter `19`, `i, e, d, h` in `20 … 23`. -/
def sr2dmRowBody (pWalk : ℕ) : Stmt :=
  Stmt.for 19 (v 1)
    (.ite (M (v 4 +' v 0 +' v 19) =' k 1)
      (.set 20 (M (v 5 +' v 0 +' v 19)) ;;
       .set 21 (M (v 6 +' v 0 +' v 19)) ;;
       .set 22 (v 21 -' v 2) ;;
       .ite (v 22 <' k 0) (.set 22 (v 22 +' v 16)) .skip ;;
       .set 23 (M (v 7 +' v 20 *' v 16 +' v 22)) ;;
       .call pWalk [v 23, v 8, v 9, v 10, v 11, v 12, v 13, v 3, v 20, v 21, v 14, v 15, v 16,
         v 17, v 18] 18)
      .skip) ;;
  .set 0 (v 18)

/-- The locals of the row loop. -/
def sr2dmRL (p0 n xi r REG EI ED HEAD NXT SOLS TT numJ LOFF LVAL POW w Q OUT c u : ℕ)
    (z : List ℤ) : List ℤ :=
  [(p0 : ℤ), (n : ℤ), (xi : ℤ), (r : ℤ), (REG : ℤ), (EI : ℤ), (ED : ℤ), (HEAD : ℤ), (NXT : ℤ),
    (SOLS : ℤ), (TT : ℤ), (numJ : ℤ), (LOFF : ℤ), (LVAL : ℤ), (POW : ℤ), (w : ℤ), (Q : ℤ),
    (OUT : ℤ), (c : ℤ), (u : ℤ)] ++ z

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem sr2dmRow_meets {p pWalk pTry pBS : ℕ} (hp : P[p]? = some (sr2dmRowBody pWalk))
    (hW : P[pWalk]? = some (sr2dmWalkBody pTry)) (hTry : P[pTry]? = some (sr2dmTryBody pBS))
    (hBS : P[pBS]? = some srBinSearchBody)
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ0 μ : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (hC : Sr2dmCsrOk csr lim μ) {p0 n REG HEAD NXT SOLS POW OUT c : ℕ}
    (rv : Fin numR) (ξ : ZMod (2 ^ w)) (reg : Finset ℕ) (chainF : ℕ → List ℕ)
    (jOpt : ℕ → Option (Fin numJ))
    (hn : p0 + n ≤ csr.eOff numR)
    (hreg : ∀ u < n, μ (REG + (p0 + u)) = if p0 + u ∈ reg then 1 else 0)
    (hREG0 : 0 < n → REG + p0 + n ≤ lim.space) (hEIs0 : 0 < n → csr.E_I + csr.eOff numR ≤ lim.space)
    (hEDs0 : 0 < n → csr.E_D + csr.eOff numR ≤ lim.space) (hHS : HEAD + numI * 2 ^ w ≤ lim.space)
    (hch : ∀ a < numI * 2 ^ w, sr2dmChain μ NXT (μ (HEAD + a)) (chainF a))
    (hj : ∀ a < numI * 2 ^ w, ∀ t ∈ chainF a, (∃ jv : Fin numJ, jOpt t = some jv ∧
      μ (SOLS + 5 * t + 3) = (jv.val : ℤ)) ∧ SOLS + 5 * t + 3 < lim.space ∧ NXT + t < lim.space)
    (hpow : ∀ b < w, μ (POW + b) = ((2 ^ b : ℕ) : ℤ)) (hPS : POW + w ≤ lim.space)
    (hOS : OUT + 5 * c + 5 * (sr2dmRowL csr rv ξ reg chainF jOpt p0 n).length + 5 ≤ lim.space)
    (hout : ∀ a, (sr2stIn csr a ∨ (REG ≤ a ∧ a < REG + p0 + n) ∨
        (HEAD ≤ a ∧ a < HEAD + numI * 2 ^ w) ∨
        (∃ b < numI * 2 ^ w, ∃ t ∈ chainF b, a = SOLS + 5 * t + 3 ∨ a = NXT + t) ∨
        (POW ≤ a ∧ a < POW + w)) →
      a < OUT + 5 * c ∨ OUT + 5 * c + 5 * (sr2dmRowL csr rv ξ reg chainF jOpt p0 n).length ≤ a)
    (hL0 : ∀ a, chainF a ≠ [] → 0 < csr.lOff (numR * numJ)) (hd : d + 3 < lim.depth) :
    Meets lim P p d (sr2dmRL p0 n ξ.val rv.val REG csr.E_I csr.E_D HEAD NXT SOLS csr.T_TAB numJ
        csr.L_OFF csr.L_VAL POW w (2 ^ w) OUT c 0 []).dropLast μ
      (sr2dmRowT csr ξ reg chainF p0 n)
      (fun r μ' => r = ((c + (sr2dmRowL csr rv ξ reg chainF jOpt p0 n).length : ℕ) : ℤ) ∧
        Seg μ' (OUT + 5 * c) ((sr2dmRowL csr rv ξ reg chainF jOpt p0 n).flatMap srSolWords) ∧
        ∀ a, (a < OUT + 5 * c ∨
          OUT + 5 * c + 5 * (sr2dmRowL csr rv ξ reg chainF jOpt p0 n).length ≤ a) →
          μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2dmRowBody sr2dmRowT
  have hsw := hC.sw
  have hqw := hC.qw
  have hw5 : (5 : ℤ) ≤ lim.word := by omega
  have hQz : ((2 ^ w : ℕ) : ℤ) = (2 : ℤ) ^ w := by push_cast; rfl
  set xv := ξ.val with hxv
  set RL := sr2dmRowL csr rv ξ reg chainF jOpt p0 n with hRL
  set rdL : ℕ → List (SrSol numR numI numJ w) :=
    fun u => sr2dmRd csr rv ξ reg chainF jOpt (p0 + u) with hrdL
  set pre : ℕ → List (SrSol numR numI numJ w) := fun j => (List.range j).flatMap rdL with hpre
  have hpre1 : ∀ j, pre (j + 1) = pre j ++ rdL j := fun j => sr2dm_range_fm_succ rdL j
  have hprele : ∀ j ≤ n, (pre j).length ≤ RL.length := fun j hj => sr2dm_range_fm_le rdL hj
  set Lj : ℕ → ℕ → List ℤ → List ℤ := fun cc j z => sr2dmRL p0 n xv rv.val REG csr.E_I csr.E_D
    HEAD NXT SOLS csr.T_TAB numJ csr.L_OFF csr.L_VAL POW w (2 ^ w) OUT cc j z with hLj
  let I : ℕ → State → Prop := fun j σ => ∃ (z1 z2 z3 z4 : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (Lj (c + (pre j).length) j [z1, z2, z3, z4]), μ'⟩ ∧
      Seg μ' (OUT + 5 * c) ((pre j).flatMap srSolWords) ∧
      ∀ a, (a < OUT + 5 * c ∨ OUT + 5 * c + 5 * (pre j).length ≤ a) → μ' a = μ a
  have hsum : ∑ u ∈ Finset.range n, (1 + (sr2dmRdT csr ξ reg chainF (p0 + u) + 2) + 7) =
      ∑ u ∈ Finset.range n, (sr2dmRdT csr ξ reg chainF (p0 + u) + 10) :=
    Finset.sum_congr rfl fun u _ => by omega
  refine Ends.next (∑ u ∈ Finset.range n, (1 + (sr2dmRdT csr ξ reg chainF (p0 + u) + 2) + 7) + 6)
    (Ends.forVar I n (fun u => sr2dmRdT csr ξ reg chainF (p0 + u) + 2) ?start ?round ?done ?bound
      (by have : n ≤ lim.space := by omega
          omega) le_rfl) ?time
  case time =>
    omega
  case start =>
    refine ⟨0, 0, 0, 0, μ, ?_, by simp [hpre, Seg], fun _ _ => rfl⟩
    simp only [State.mk.injEq, and_true]
    rw [update_frame_setLocal]
    have e1 : Lj (c + (pre 0).length) 0 [0, 0, 0, 0] = Lj c 0 [] ++ List.replicate 4 0 := by
      simp [hLj, sr2dmRL, hpre]
    rw [e1, frame_append_zeros]
    simp [hLj, sr2dmRL]
  case bound =>
    rintro j σ hj - ⟨z1, z2, z3, z4, μ', rfl, -⟩
    simp [hLj, sr2dmRL, frame]
  case done =>
    rintro σ - ⟨z1, z2, z3, z4, μ', rfl, hseg, hfr⟩
    have hpren : pre n = RL := rfl
    rw [hpren] at hseg hfr ⊢
    refine Ends.setTo ((c + RL.length : ℕ) : ℤ) ⟨by simp [hLj, sr2dmRL, frame], hseg, hfr⟩
      (by simp [hLj, sr2dmRL, frame]) (by simp only [Expr.cost]; omega)
  case round =>
    rintro j σ hjn - ⟨z1, z2, z3, z4, μ', rfl, hseg, hfr⟩
    have hREG := hREG0 (by omega)
    have hEIs := hEIs0 (by omega)
    have hEDs := hEDs0 (by omega)
    set pp := p0 + j with hpp
    have hpe : pp < csr.eOff numR := by omega
    have hle := hprele (j + 1) hjn
    rw [hpre1, List.length_append] at hle
    set cj := c + (pre j).length with hcj
    have hrd : ∀ a, (sr2stIn csr a ∨ (REG ≤ a ∧ a < REG + p0 + n) ∨
        (HEAD ≤ a ∧ a < HEAD + numI * 2 ^ w) ∨
        (∃ b < numI * 2 ^ w, ∃ t ∈ chainF b, a = SOLS + 5 * t + 3 ∨ a = NXT + t) ∨
        (POW ≤ a ∧ a < POW + w)) → μ' a = μ a := fun a ha => hfr a (by
      rcases hout a ha with h1 | h1 <;> [left; right] <;> omega)
    have hC' : Sr2dmCsrOk csr lim μ' := hC.mono fun a ha => hrd a (Or.inl ha)
    have hregj := hreg j hjn
    have mR : μ' ((REG : ℤ) + (p0 : ℤ) + (j : ℤ)).toNat = if pp ∈ reg then 1 else 0 := by
      rw [show ((REG : ℤ) + (p0 : ℤ) + (j : ℤ)).toNat = REG + (p0 + j) by omega,
        hrd _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact hregj
    by_cases hpr : pp ∈ reg
    · rw [if_pos hpr] at mR
      have hrdj : rdL j = (chainF (sr2dmKey csr ξ pp)).flatMap (sr2dmEmP csr rv jOpt pp) := by
        simp only [hrdL, sr2dmRd]; exact if_pos hpr
      have hT : sr2dmRdT csr ξ reg chainF pp =
          120 + sr2dmWalkT w (chainF (sr2dmKey csr ξ pp)).length := by
        simp only [sr2dmRdT]; rw [if_pos hpr]
      rw [hT]
      light_if f1 f2 : True using hLj, sr2dmRL, mR
      swap
      · exact absurd trivial f2
      set iv := csr.eI pp with hiv
      set ee := (csr.eD pp).val with hee
      have hEI : μ' (csr.E_I + pp) = (iv.val : ℤ) := by
        rw [hC'.keep _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]; exact (csr.he_mem pp hpe).1
      have hED : μ' (csr.E_D + pp) = (ee : ℤ) := by
        rw [hC'.keep _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))]
        exact (csr.he_mem pp hpe).2
      have mI : μ' ((csr.E_I : ℤ) + (p0 : ℤ) + (j : ℤ)).toNat = (iv.val : ℤ) := by
        rw [show ((csr.E_I : ℤ) + (p0 : ℤ) + (j : ℤ)).toNat = csr.E_I + pp by omega]; exact hEI
      have mE : μ' ((csr.E_D : ℤ) + (p0 : ℤ) + (j : ℤ)).toNat = (ee : ℤ) := by
        rw [show ((csr.E_D : ℤ) + (p0 : ℤ) + (j : ℤ)).toNat = csr.E_D + pp by omega]; exact hED
      have heQ : ee < 2 ^ w := ZMod.val_lt _
      have hxQ : xv < 2 ^ w := ZMod.val_lt _
      have hiI : iv.val < numI := iv.2
      light_set (iv.val : ℤ) using hLj, sr2dmRL, mI
      light_set (ee : ℤ) using hLj, sr2dmRL, mE
      light_set ((ee : ℤ) - xv) using hLj, sr2dmRL
      set dv := (csr.eD pp - ξ).val with hdv
      have hdvz : (dv : ℤ) = if ee < xv then (ee : ℤ) - xv + (2 : ℤ) ^ w else (ee : ℤ) - xv := by
        rw [hdv, srZModSubVal]; split_ifs with h
        · rw [Nat.cast_sub (by omega)]; push_cast; ring
        · rw [Nat.cast_sub (by omega)]
      have hdQ : dv < 2 ^ w := ZMod.val_lt _
      set L4 := setLocal (setLocal (Lj cj j [z1, z2, z3, z4]) 20 (iv.val : ℤ)) 21 (ee : ℤ)
        with hL4
      light_assoc
      refine Ends.pieceThen (T₁ := 12) (R := fun σ => σ = ⟨frame (setLocal L4 22 (dv : ℤ)), μ'⟩)
        ?_ ?_ (by light_time)
      · refine Ends.iteLast (fun c1 => ?_) (fun c2 => ?_) (by light_side [hL4, hLj, sr2dmRL])
          (by light_time)
        · have c1' : ee < xv := by
            simp [Cond.Holds, frame, hL4, hLj, sr2dmRL] at c1; omega
          refine Ends.setTo (dv : ℤ) ?_ ?_ (by light_time)
          · rw [hL4]; simp only [← update_frame_setLocal, Function.update_idem]
          · rw [hdvz, if_pos c1']; light_side [hL4, hLj, sr2dmRL]
        · have c2' : ¬ ee < xv := by
            simp [Cond.Holds, frame, hL4, hLj, sr2dmRL] at c2; omega
          refine Ends.skip ?_
          congr 2
          rw [hdvz, if_neg c2']
      rintro σ rfl
      set key := sr2dmKey csr ξ pp with hkey
      have hkeyv : key = iv.val * 2 ^ w + dv := rfl
      have hkl : key < numI * 2 ^ w := sr2dmKey_lt csr ξ pp
      set hv := μ (HEAD + key) with hhv
      have mH : μ' ((HEAD : ℤ) + (iv.val : ℤ) * (2 : ℤ) ^ w + (dv : ℤ)).toNat = hv := by
        rw [show ((HEAD : ℤ) + (iv.val : ℤ) * (2 : ℤ) ^ w + (dv : ℤ)) = ((HEAD + key : ℕ) : ℤ) by
          rw [hkeyv]; push_cast; ring, Int.toNat_natCast,
          hrd _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
      have hk1 : 0 ≤ (iv.val : ℤ) * (2 : ℤ) ^ w := by positivity
      have hk2 : (iv.val : ℤ) * (2 : ℤ) ^ w + (dv : ℤ) < (numI : ℤ) * (2 : ℤ) ^ w := by
        have : ((iv.val * 2 ^ w + dv : ℕ) : ℤ) < ((numI * 2 ^ w : ℕ) : ℤ) := by
          rw [← hkeyv]; exact_mod_cast hkl
        push_cast at this; exact this
      have hk3 : (HEAD : ℤ) + (numI : ℤ) * (2 : ℤ) ^ w ≤ lim.space := by
        have : ((HEAD + numI * 2 ^ w : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hHS
        push_cast at this; exact this
      light_set hv using hL4, hLj, sr2dmRL, mH
      have hch' : sr2dmChain μ' NXT hv (chainF key) := by
        rw [sr2dmChain_congr _ _ (fun t ht => hrd _ (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨key, hkl, t, ht, Or.inr rfl⟩)))))]
        exact hch key hkl
      have hWm := sr2dmWalk_meets (lim := lim) (d := d + 1) (h := hv) (NXT := NXT) (SOLS := SOLS)
        (POW := POW) (OUT := OUT) (c := cj) hW hTry hBS csr hC' rv iv (csr.eD pp)
        (sr2dmEmP csr rv jOpt pp) (chainF key) hch'
        (fun t ht => by
          obtain ⟨⟨jv, hjo, hjm⟩, h2, h3⟩ := hj key hkl t ht
          refine ⟨⟨jv, ?_, ?_⟩, h2, h3⟩
          · rw [hrd _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨key, hkl, t, ht, Or.inl rfl⟩))))]
            exact hjm
          · simp [sr2dmEmP, hjo, hiv])
        (fun b hb => by rw [hrd _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))]
                        exact hpow b hb) hPS
        (by rw [← hrdj]; omega)
        (fun a ha => by
          have h0 : a < OUT + 5 * c ∨ OUT + 5 * c + 5 * RL.length ≤ a := by
            refine hout a ?_
            rcases ha with h | ⟨t, ht, h⟩ | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨key, hkl, t, ht, h⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          rw [← hrdj]; omega) (hL0 key) (by omega)
      simp only [← hee] at hWm
      light_call hWm using hL4, hLj, sr2dmRL, sr2dmWL with r μ2 ⟨rfl, hseg2, hfr2⟩
      rw [← hrdj] at hseg2 hfr2
      refine ⟨by simp [frame, hL4, hLj, sr2dmRL], (iv.val : ℤ), (ee : ℤ), (dv : ℤ), hv, μ2, ?_,
        ?_, ?_⟩
      · simp only [State.mk.injEq, and_true]
        rw [update_frame_setLocal]
        congr 1
        simp only [hL4, hLj, sr2dmRL, setLocal, hpre1, List.length_append, hcj, hrdj, List.cons_append,
          List.nil_append]
        push_cast; ring_nf
      · rw [hpre1, List.flatMap_append, seg_append, sr2dm_words_length]
        refine ⟨hseg.congr fun i hi => hfr2 _ (Or.inl ?_), ?_⟩
        · rw [sr2dm_words_length] at hi; omega
        · have : OUT + 5 * c + 5 * (pre j).length = OUT + 5 * cj := by omega
          rw [this]; exact hseg2
      · intro a ha
        rw [hpre1, List.length_append] at ha
        rw [hfr2 a (by omega), hfr a (by omega)]
    · rw [if_neg hpr] at mR
      have hrdj : rdL j = [] := by simp only [hrdL, sr2dmRd]; exact if_neg hpr
      have hT : sr2dmRdT csr ξ reg chainF pp = 120 := by
        simp only [sr2dmRdT]; rw [if_neg hpr]
      rw [hT]
      light_if f1 f2 : False using hLj, sr2dmRL, mR
      · exact absurd f1 id
      light_skip
      refine ⟨by simp [frame, hLj, sr2dmRL], z1, z2, z3, z4, μ', ?_, ?_, ?_⟩
      · simp only [State.mk.injEq, and_true]
        rw [update_frame_setLocal]
        congr 1
        simp only [hLj, sr2dmRL, setLocal, hpre1, List.length_append, hrdj, List.length_nil,
          Nat.add_zero, hcj, List.cons_append, List.nil_append]
        push_cast; ring_nf
      · rw [hpre1, hrdj, List.append_nil]; exact hseg
      · intro a ha
        rw [hpre1, hrdj, List.append_nil] at ha
        exact hfr a ha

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
# Shared-rows 2.8532298, S1b-2c de-merge: chaining a bucket (`ModSr2BandRound2DemIns`)

* `sr2dmInsBody`: for the group solutions `t = SRT[lo + u]` (`u < n`) of one bucket, push `t` on the
  chain of its key `i·Q + d` (`NXT[t] := HEAD[key]`, `HEAD[key] := t + 1`).
* `sr2dmClrBody`: clear the heads of the keys of the bucket again.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The chain invariant: the chain at key `a` lists the solutions of `Lp` with key `a`, last first. -/
def Sr2dmChains (μ : ℕ → ℤ) (HEAD NXT KN : ℕ) (key : ℕ → ℕ) (Lp : List ℕ) : Prop :=
  ∀ a < KN, sr2dmChain μ NXT (μ (HEAD + a)) ((Lp.filter fun t => key t = a).reverse)

theorem sr2dmChains_nil {μ : ℕ → ℤ} {HEAD NXT KN : ℕ} {key : ℕ → ℕ}
    (h0 : ∀ a < KN, μ (HEAD + a) = 0) : Sr2dmChains μ HEAD NXT KN key [] := by
  intro a ha; simp [sr2dmChain, h0 a ha]

/-- Pushing one solution. -/
theorem sr2dmChains_push {μ : ℕ → ℤ} {HEAD NXT KN nS : ℕ} {key : ℕ → ℕ} {Lp : List ℕ} {t : ℕ}
    (h : Sr2dmChains μ HEAD NXT KN key Lp) (ht : t ∉ Lp) (hk : key t < KN)
    (hLp : ∀ t' ∈ Lp, t' < nS) (htS : t < nS) (hNH : NXT + nS ≤ HEAD) :
    Sr2dmChains (Function.update (Function.update μ (NXT + t) (μ (HEAD + key t)))
      (HEAD + key t) ((t : ℤ) + 1)) HEAD NXT KN key (Lp ++ [t]) := by
  set μ2 := Function.update (Function.update μ (NXT + t) (μ (HEAD + key t)))
      (HEAD + key t) ((t : ℤ) + 1) with hμ2
  have hN : ∀ t' ∈ Lp, μ2 (NXT + t') = μ (NXT + t') := by
    intro t' ht'
    have h1 := hLp t' ht'
    have hne : t' ≠ t := fun e => ht (e ▸ ht')
    rw [hμ2, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  intro a ha
  rw [List.filter_append, List.reverse_append]
  by_cases hka : key t = a
  · subst hka
    simp only [List.filter_cons, List.filter_nil, decide_true, if_true, List.reverse_singleton,
      List.singleton_append, sr2dmChain]
    refine ⟨by rw [hμ2, Function.update_self], ?_⟩
    rw [hμ2, Function.update_of_ne (by omega), Function.update_self]
    rw [sr2dmChain_congr _ _ (fun t' ht' => hN t' (List.mem_filter.1 (List.mem_reverse.1 ht')).1)]
    exact h _ hk
  · simp only [List.filter_cons, List.filter_nil, hka, decide_false, Bool.false_eq_true,
      if_false, List.reverse_nil, List.nil_append]
    rw [sr2dmChain_congr _ _ (fun t' ht' => hN t' (List.mem_filter.1 (List.mem_reverse.1 ht')).1)]
    have : μ2 (HEAD + a) = μ (HEAD + a) := by
      rw [hμ2, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    rw [this]; exact h a ha

section
variable {lim : Limits} {P : Program} {d : ℕ}

/-- Args `[SRT, lo, n, SOLS, HEAD, NXT, Q]`; counter `7`, `t, key` in `8, 9`. -/
def sr2dmInsBody : Stmt :=
  Stmt.for 7 (v 2)
    (.set 8 (M (v 0 +' v 1 +' v 7)) ;;
     .set 9 (M (v 3 +' k 5 *' v 8 +' k 1) *' v 6 +' M (v 3 +' k 5 *' v 8 +' k 2)) ;;
     .store (v 5 +' v 8) (M (v 4 +' v 9)) ;;
     .store (v 4 +' v 9) (v 8 +' k 1)) ;;
  .set 0 (k 0)

/-- Args `[SRT, lo, n, SOLS, HEAD, Q]`; counter `6`, `t, key` in `7, 8`. -/
def sr2dmClrBody : Stmt :=
  Stmt.for 6 (v 2)
    (.set 7 (M (v 0 +' v 1 +' v 6)) ;;
     .set 8 (M (v 3 +' k 5 *' v 7 +' k 1) *' v 5 +' M (v 3 +' k 5 *' v 7 +' k 2)) ;;
     .store (v 4 +' v 8) (k 0)) ;;
  .set 0 (k 0)

/-- The bucket facts that both procedures read. -/
structure Sr2dmBucket (lim : Limits) (μ : ℕ → ℤ) (SRT lo SOLS NXT HEAD nS numI Q : ℕ)
    (B : List ℕ) (iF dF : ℕ → ℕ) : Prop where
  srt : ∀ u (hu : u < B.length), μ (SRT + lo + u) = (B[u] : ℤ)
  sols : ∀ t ∈ B, μ (SOLS + 5 * t + 1) = (iF t : ℤ) ∧ μ (SOLS + 5 * t + 2) = (dF t : ℤ)
  iLt : ∀ t ∈ B, iF t < numI
  dLt : ∀ t ∈ B, dF t < Q
  tLt : ∀ t ∈ B, t < nS
  nodup : B.Nodup
  srtB : SRT + lo + B.length ≤ NXT
  solsB : ∀ t ∈ B, SOLS + 5 * t + 2 < NXT
  nxtB : NXT + nS ≤ HEAD
  headB : HEAD + numI * Q ≤ lim.space
  sw : (lim.space : ℤ) ≤ lim.word
  w5 : (5 : ℤ) ≤ lim.word

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem sr2dmIns_meets {p : ℕ} (hp : P[p]? = some sr2dmInsBody) {μ : ℕ → ℤ}
    {SRT lo SOLS NXT HEAD nS numI Q : ℕ} {B : List ℕ} {iF dF : ℕ → ℕ}
    (hB : Sr2dmBucket lim μ SRT lo SOLS NXT HEAD nS numI Q B iF dF)
    (h0 : ∀ a < numI * Q, μ (HEAD + a) = 0) :
    Meets lim P p d [(SRT : ℤ), (lo : ℤ), (B.length : ℤ), (SOLS : ℤ), (HEAD : ℤ), (NXT : ℤ),
        (Q : ℤ)] μ (60 * B.length + 20)
      (fun _ μ' => Sr2dmChains μ' HEAD NXT (numI * Q) (fun t => iF t * Q + dF t) B ∧
        ∀ a, (a < NXT ∨ HEAD + numI * Q ≤ a ∨ (NXT + nS ≤ a ∧ a < HEAD)) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2dmInsBody
  obtain ⟨hsrt, hsols, hiLt, hdLt, htLt, hnd, hsrtB, hsolsB, hnxtB, hheadB, hsw, hw5⟩ := hB
  set n := B.length with hn
  set L0 : List ℤ := [(SRT : ℤ), (lo : ℤ), (n : ℤ), (SOLS : ℤ), (HEAD : ℤ), (NXT : ℤ), (Q : ℤ)]
    with hL0
  set key : ℕ → ℕ := fun t => iF t * Q + dF t with hkey
  let I : ℕ → State → Prop := fun j σ => ∃ (z1 z2 : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (L0 ++ [(j : ℤ), z1, z2]), μ'⟩ ∧ Sr2dmChains μ' HEAD NXT (numI * Q) key (B.take j) ∧
      ∀ a, (a < NXT ∨ HEAD + numI * Q ≤ a ∨ (NXT + nS ≤ a ∧ a < HEAD)) → μ' a = μ a
  refine Ends.next (58 * n + 6)
    (Ends.forVar I n (fun _ => 50) ?start ?round ?done ?bound (by omega) (by simp; omega)) (by omega)
  case start =>
    refine ⟨0, 0, μ, ?_, by simpa using sr2dmChains_nil h0, fun _ _ => rfl⟩
    simp only [State.mk.injEq, and_true]
    rw [update_frame_setLocal, ← frame_append_zeros (setLocal L0 7 0) 2]
    simp [hL0]
  case bound =>
    rintro j σ hj - ⟨z1, z2, μ', rfl, -⟩
    simp [hL0, frame]
  case done =>
    rintro σ - ⟨z1, z2, μ', rfl, hch, hfr⟩
    rw [List.take_length] at hch
    refine Ends.setTo (0 : ℤ) ⟨hch, hfr⟩ (by simp; omega) (by simp only [Expr.cost]; omega)
  case round =>
    rintro j σ hj - ⟨z1, z2, μ', rfl, hch, hfr⟩
    have htk := List.take_succ_eq_append_getElem hj
    have htm := List.getElem_mem hj
    have hnot : B[j] ∉ B.take j := by
      intro hm
      obtain ⟨u, hu, hue⟩ := List.getElem_of_mem hm
      rw [List.getElem_take] at hue
      have := (List.Nodup.getElem_inj_iff hnd).1 hue
      rw [List.length_take] at hu; omega
    have hT0 := hsrt j hj
    generalize B[j] = t at htk htm hnot hT0
    have hrd : ∀ a, a < NXT → μ' a = μ a := fun a ha => hfr a (Or.inl ha)
    obtain ⟨hs1, hs2⟩ := hsols t htm
    have hiq := hiLt t htm
    have hdq := hdLt t htm
    have hts := htLt t htm
    have hsb := hsolsB t htm
    have mT : μ' ((SRT : ℤ) + (lo : ℤ) + (j : ℤ)).toNat = (t : ℤ) := by
      rw [show ((SRT : ℤ) + (lo : ℤ) + (j : ℤ)).toNat = SRT + lo + j by omega, hrd _ (by omega)]
      exact hT0
    have mI : μ' ((SOLS : ℤ) + 5 * (t : ℤ) + 1).toNat = (iF t : ℤ) := by
      rw [show ((SOLS : ℤ) + 5 * (t : ℤ) + 1).toNat = SOLS + 5 * t + 1 by omega, hrd _ (by omega)]
      exact hs1
    have mD : μ' ((SOLS : ℤ) + 5 * (t : ℤ) + 2).toNat = (dF t : ℤ) := by
      rw [show ((SOLS : ℤ) + 5 * (t : ℤ) + 2).toNat = SOLS + 5 * t + 2 by omega, hrd _ (by omega)]
      exact hs2
    have hkl : key t < numI * Q := by
      simp only [hkey]
      have : (iF t + 1) * Q ≤ numI * Q := Nat.mul_le_mul_right _ hiq
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hkz : (iF t : ℤ) * (Q : ℤ) + (dF t : ℤ) = ((key t : ℕ) : ℤ) := by
      simp only [hkey]; push_cast; ring
    have hk0 : 0 ≤ (iF t : ℤ) * (Q : ℤ) := by positivity
    have mH : μ' ((HEAD : ℤ) + ((key t : ℕ) : ℤ)).toNat = μ' (HEAD + key t) := by
      rw [show ((HEAD : ℤ) + ((key t : ℕ) : ℤ)).toNat = HEAD + key t by omega]
    light_set (t : ℤ) using hL0, mT
    light_set ((key t : ℕ) : ℤ) using hL0, mI, mD, hkz
    light_store (NXT + t) (μ' (HEAD + key t)) using hL0, mH
    light_store (HEAD + key t) ((t : ℤ) + 1) using hL0
    refine ⟨by simp [hL0, frame], (t : ℤ), ((key t : ℕ) : ℤ),
      Function.update (Function.update μ' (NXT + t) (μ' (HEAD + key t))) (HEAD + key t)
        ((t : ℤ) + 1), ?_, ?_, ?_⟩
    · simp only [State.mk.injEq, and_true]
      rw [update_frame_setLocal]
      simp [hL0]
    · rw [htk]
      exact sr2dmChains_push hch hnot hkl (fun t' ht' => htLt t' (List.mem_of_mem_take ht'))
        hts hnxtB
    · intro a ha
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hfr a ha

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem sr2dmClr_meets {p : ℕ} (hp : P[p]? = some sr2dmClrBody) {μ : ℕ → ℤ}
    {SRT lo SOLS NXT HEAD nS numI Q : ℕ} {B : List ℕ} {iF dF : ℕ → ℕ}
    (hB : Sr2dmBucket lim μ SRT lo SOLS NXT HEAD nS numI Q B iF dF)
    (h0 : ∀ a < numI * Q, (∀ t ∈ B, iF t * Q + dF t ≠ a) → μ (HEAD + a) = 0) :
    Meets lim P p d [(SRT : ℤ), (lo : ℤ), (B.length : ℤ), (SOLS : ℤ), (HEAD : ℤ), (Q : ℤ)] μ
      (50 * B.length + 20)
      (fun _ μ' => (∀ a < numI * Q, μ' (HEAD + a) = 0) ∧
        ∀ a, (a < HEAD ∨ HEAD + numI * Q ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2dmClrBody
  obtain ⟨hsrt, hsols, hiLt, hdLt, htLt, hnd, hsrtB, hsolsB, hnxtB, hheadB, hsw, hw5⟩ := hB
  set n := B.length with hn
  set L0 : List ℤ := [(SRT : ℤ), (lo : ℤ), (n : ℤ), (SOLS : ℤ), (HEAD : ℤ), (Q : ℤ)] with hL0
  set key : ℕ → ℕ := fun t => iF t * Q + dF t with hkey
  let I : ℕ → State → Prop := fun j σ => ∃ (z1 z2 : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (L0 ++ [(j : ℤ), z1, z2]), μ'⟩ ∧
      (∀ a < numI * Q, ((∃ t ∈ B.take j, key t = a) ∨ (∀ t ∈ B, key t ≠ a)) →
        μ' (HEAD + a) = 0) ∧
      ∀ a, (a < HEAD ∨ HEAD + numI * Q ≤ a) → μ' a = μ a
  refine Ends.next (48 * n + 6)
    (Ends.forVar I n (fun _ => 40) ?start ?round ?done ?bound (by omega) (by simp; omega)) (by omega)
  case start =>
    refine ⟨0, 0, μ, ?_, fun a ha h => ?_, fun _ _ => rfl⟩
    · simp only [State.mk.injEq, and_true]
      rw [update_frame_setLocal, ← frame_append_zeros (setLocal L0 6 0) 2]
      simp [hL0]
    · rcases h with ⟨t, ht, -⟩ | h
      · simp at ht
      · exact h0 a ha h
  case bound =>
    rintro j σ hj - ⟨z1, z2, μ', rfl, -⟩
    simp [hL0, frame]
  case done =>
    rintro σ - ⟨z1, z2, μ', rfl, hz, hfr⟩
    rw [List.take_length] at hz
    refine Ends.setTo (0 : ℤ) ⟨fun a ha => hz a ha ?_, hfr⟩ (by simp; omega)
      (by simp only [Expr.cost]; omega)
    by_cases h : ∃ t ∈ B, key t = a
    · exact Or.inl h
    · exact Or.inr fun t ht e => h ⟨t, ht, e⟩
  case round =>
    rintro j σ hj - ⟨z1, z2, μ', rfl, hz, hfr⟩
    have htk := List.take_succ_eq_append_getElem hj
    have htm := List.getElem_mem hj
    have hT0 := hsrt j hj
    generalize B[j] = t at htk htm hT0
    have hrd : ∀ a, a < HEAD → μ' a = μ a := fun a ha => hfr a (Or.inl ha)
    obtain ⟨hs1, hs2⟩ := hsols t htm
    have hiq := hiLt t htm
    have hdq := hdLt t htm
    have hts := htLt t htm
    have hsb := hsolsB t htm
    have mT : μ' ((SRT : ℤ) + (lo : ℤ) + (j : ℤ)).toNat = (t : ℤ) := by
      rw [show ((SRT : ℤ) + (lo : ℤ) + (j : ℤ)).toNat = SRT + lo + j by omega, hrd _ (by omega)]
      exact hT0
    have mI : μ' ((SOLS : ℤ) + 5 * (t : ℤ) + 1).toNat = (iF t : ℤ) := by
      rw [show ((SOLS : ℤ) + 5 * (t : ℤ) + 1).toNat = SOLS + 5 * t + 1 by omega, hrd _ (by omega)]
      exact hs1
    have mD : μ' ((SOLS : ℤ) + 5 * (t : ℤ) + 2).toNat = (dF t : ℤ) := by
      rw [show ((SOLS : ℤ) + 5 * (t : ℤ) + 2).toNat = SOLS + 5 * t + 2 by omega, hrd _ (by omega)]
      exact hs2
    have hkl : key t < numI * Q := by
      simp only [hkey]
      have : (iF t + 1) * Q ≤ numI * Q := Nat.mul_le_mul_right _ hiq
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hkz : (iF t : ℤ) * (Q : ℤ) + (dF t : ℤ) = ((key t : ℕ) : ℤ) := by
      simp only [hkey]; push_cast; ring
    have hk0 : 0 ≤ (iF t : ℤ) * (Q : ℤ) := by positivity
    light_set (t : ℤ) using hL0, mT
    light_set ((key t : ℕ) : ℤ) using hL0, mI, mD, hkz
    light_store (HEAD + key t) (0 : ℤ) using hL0
    refine ⟨by simp [hL0, frame], (t : ℤ), ((key t : ℕ) : ℤ),
      Function.update μ' (HEAD + key t) 0, ?_, ?_, ?_⟩
    · simp only [State.mk.injEq, and_true]
      rw [update_frame_setLocal]
      simp [hL0]
    · intro a ha h
      by_cases hka : key t = a
      · subst hka; exact Function.update_self ..
      · rw [Function.update_of_ne (by omega)]
        refine hz a ha ?_
        rcases h with ⟨t', ht', e⟩ | h
        · rw [htk, List.mem_append, List.mem_singleton] at ht'
          rcases ht' with ht' | rfl
          · exact Or.inl ⟨t', ht', e⟩
          · exact absurd e hka
        · exact Or.inr h
    · intro a ha
      rw [Function.update_of_ne (by omega)]
      exact hfr a ha

end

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
# Shared-rows 2.8532298, S1b-2c de-merge: one group (`ModSr2BandRound2DemGroup`)

`sr2dmGrpBody`: chain the bucket of group `g` (`sr2dmInsBody`), run the batch rows
`k ∈ [GOFF[g], GOFF[g+1])` of the group (`sr2dmRowBody`), clear the chain heads (`sr2dmClrBody`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Ghost

variable {numR numI numJ w nB nG eb : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}

/-- What batch row `k` emits. -/
noncomputable def sr2dmKRow (csr : SrListCsr inst μ0) (G : Sr2bd2Grp numR nB nG eb)
    (ξ : Fin nB → ZMod (2 ^ w)) (reg : Finset ℕ) (chainF : ℕ → List ℕ)
    (jOpt : ℕ → Option (Fin numJ)) (k : ℕ) : List (SrSol numR numI numJ w) :=
  if h : k < nB then
    sr2dmRowL csr (G.rows ⟨k, h⟩) (ξ ⟨k, h⟩) reg chainF jOpt (csr.eOff (G.rows ⟨k, h⟩).val)
      (csr.eOff ((G.rows ⟨k, h⟩).val + 1) - csr.eOff (G.rows ⟨k, h⟩).val)
  else []

/-- Time of batch row `k`. -/
noncomputable def sr2dmKRowT (csr : SrListCsr inst μ0) (G : Sr2bd2Grp numR nB nG eb)
    (ξ : Fin nB → ZMod (2 ^ w)) (reg : Finset ℕ) (chainF : ℕ → List ℕ) (k : ℕ) : ℕ :=
  if h : k < nB then
    sr2dmRowT csr (ξ ⟨k, h⟩) reg chainF (csr.eOff (G.rows ⟨k, h⟩).val)
      (csr.eOff ((G.rows ⟨k, h⟩).val + 1) - csr.eOff (G.rows ⟨k, h⟩).val)
  else 0

/-- What group `g` emits. -/
noncomputable def sr2dmGrpL (csr : SrListCsr inst μ0) (G : Sr2bd2Grp numR nB nG eb)
    (ξ : Fin nB → ZMod (2 ^ w)) (reg : Finset ℕ) (chainF : ℕ → List ℕ)
    (jOpt : ℕ → Option (Fin numJ)) (g : ℕ) : List (SrSol numR numI numJ w) :=
  (List.range (G.goff (g + 1) - G.goff g)).flatMap fun u =>
    sr2dmKRow csr G ξ reg chainF jOpt (G.goff g + u)

/-- Time of group `g` with a bucket of `nb` solutions. -/
noncomputable def sr2dmGrpT (csr : SrListCsr inst μ0) (G : Sr2bd2Grp numR nB nG eb)
    (ξ : Fin nB → ZMod (2 ^ w)) (reg : Finset ℕ) (chainF : ℕ → List ℕ) (g nb : ℕ) : ℕ :=
  120 * nb + ∑ u ∈ Finset.range (G.goff (g + 1) - G.goff g),
    (sr2dmKRowT csr G ξ reg chainF (G.goff g + u) + 100) + 120

end Ghost

/-- The input cells that the group reads (all below `NXT`). -/
def sr2dmGIn {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (nB nG ROWS GOFF XI REG CNT SRT SOLS nS : ℕ) (a : ℕ) : Prop :=
  sr2stIn csr a ∨ (ROWS ≤ a ∧ a < ROWS + nB) ∨ (GOFF ≤ a ∧ a < GOFF + nG + 1) ∨
    (XI ≤ a ∧ a < XI + nB) ∨ (REG ≤ a ∧ a < REG + csr.eOff numR) ∨
    (CNT ≤ a ∧ a < CNT + nG + 1) ∨ (SRT ≤ a ∧ a < SRT + nS) ∨ (SOLS ≤ a ∧ a < SOLS + 5 * nS)

section
variable {lim : Limits} {P : Program} {d : ℕ}

theorem Sr2dmBucket.mono {μ μ' : ℕ → ℤ} {SRT lo SOLS NXT HEAD nS numI Q : ℕ} {B : List ℕ}
    {iF dF : ℕ → ℕ} (h : Sr2dmBucket lim μ SRT lo SOLS NXT HEAD nS numI Q B iF dF)
    (h' : ∀ a, (SRT ≤ a ∧ a < SRT + lo + B.length) ∨ (SOLS ≤ a ∧ a < SOLS + 5 * nS) →
      μ' a = μ a) : Sr2dmBucket lim μ' SRT lo SOLS NXT HEAD nS numI Q B iF dF := by
  obtain ⟨hsrt, hsols, hiLt, hdLt, htLt, hnd, hsrtB, hsolsB, hnxtB, hheadB, hsw, hw5⟩ := h
  refine ⟨fun u hu => ?_, fun t ht => ?_, hiLt, hdLt, htLt, hnd, hsrtB, hsolsB, hnxtB, hheadB, hsw,
    hw5⟩
  · rw [h' _ (Or.inl ⟨by omega, by omega⟩)]; exact hsrt u hu
  · have := htLt t ht
    rw [h' _ (Or.inr ⟨by omega, by omega⟩), h' _ (Or.inr ⟨by omega, by omega⟩)]; exact hsols t ht

/-- Args `[g, CNT, SRT, SOLS, HEAD, NXT, Q, GOFF, ROWS, XI, EOFF, REG, EI, ED, TT, numJ, LOFF,
LVAL, POW, K, OUT, c]`; locals `22 lo, 23 n, 24 u, 25 k, 26 r, 27 p0, 28 len, 29 ξ, 30 _, 31 k0,
32 m`. -/
def sr2dmGrpBody (pIns pClr pRow : ℕ) : Stmt :=
  .set 22 (M (v 1 +' v 0)) ;;
  .set 23 (M (v 1 +' v 0 +' k 1) -' v 22) ;;
  .call pIns [v 2, v 22, v 23, v 3, v 4, v 5, v 6] 30 ;;
  .set 31 (M (v 7 +' v 0)) ;;
  .set 32 (M (v 7 +' v 0 +' k 1) -' v 31) ;;
  Stmt.for 24 (v 32)
    (.set 25 (v 31 +' v 24) ;;
     .set 26 (M (v 8 +' v 25)) ;;
     .set 29 (M (v 9 +' v 25)) ;;
     .set 27 (M (v 10 +' v 26)) ;;
     .set 28 (M (v 10 +' v 26 +' k 1) -' v 27) ;;
     .call pRow [v 27, v 28, v 29, v 26, v 11, v 12, v 13, v 4, v 5, v 3, v 14, v 15, v 16, v 17,
       v 18, v 19, v 6, v 20, v 21] 21) ;;
  .call pClr [v 2, v 22, v 23, v 3, v 4, v 6] 30 ;;
  .set 0 (v 21)

/-- The locals of the group. -/
def sr2dmGA (g CNT SRT SOLS HEAD NXT Q GOFF ROWS XI EOFF REG EI ED TT numJ LOFF LVAL POW w OUT c : ℕ)
    (z : List ℤ) : List ℤ :=
  [(g : ℤ), (CNT : ℤ), (SRT : ℤ), (SOLS : ℤ), (HEAD : ℤ), (NXT : ℤ), (Q : ℤ), (GOFF : ℤ),
    (ROWS : ℤ), (XI : ℤ), (EOFF : ℤ), (REG : ℤ), (EI : ℤ), (ED : ℤ), (TT : ℤ), (numJ : ℤ),
    (LOFF : ℤ), (LVAL : ℤ), (POW : ℤ), (w : ℤ), (OUT : ℤ), (c : ℤ)] ++ z

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem sr2dmGrp_meets {p pIns pClr pRow pWalk pTry pBS : ℕ}
    (hp : P[p]? = some (sr2dmGrpBody pIns pClr pRow))
    (hIns : P[pIns]? = some sr2dmInsBody) (hClr : P[pClr]? = some sr2dmClrBody)
    (hRow : P[pRow]? = some (sr2dmRowBody pWalk))
    (hW : P[pWalk]? = some (sr2dmWalkBody pTry)) (hTry : P[pTry]? = some (sr2dmTryBody pBS))
    (hBS : P[pBS]? = some srBinSearchBody)
    {numR numI numJ w nB nG eb : ℕ} {inst : SrListInst numR numI numJ w} {μ0 μ : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (hC : Sr2dmCsrOk csr lim μ) (G : Sr2bd2Grp numR nB nG eb)
    (ξ : Fin nB → ZMod (2 ^ w)) (reg : Finset ℕ) (jOpt : ℕ → Option (Fin numJ))
    {g CNT SRT SOLS HEAD NXT ROWS GOFF XI REG POW OUT c lo nS : ℕ} {B : List ℕ}
    {iF dF : ℕ → ℕ}
    (hg : g < nG) (hGM : G.Mem μ ROWS GOFF) (hXI : ∀ k : Fin nB, μ (XI + k.val) = ((ξ k).val : ℤ))
    (hREGc : ∀ p < csr.eOff numR, μ (REG + p) = if p ∈ reg then 1 else 0)
    (hC1 : μ (CNT + g) = (lo : ℤ)) (hC2 : μ (CNT + g + 1) = ((lo + B.length : ℕ) : ℤ))
    (hlo : lo + B.length ≤ nS)
    (hB : Sr2dmBucket lim μ SRT lo SOLS NXT HEAD nS numI (2 ^ w) B iF dF)
    (hjB : ∀ t ∈ B, ∃ jv : Fin numJ, jOpt t = some jv ∧ μ (SOLS + 5 * t + 3) = (jv.val : ℤ))
    (h0 : ∀ a < numI * 2 ^ w, μ (HEAD + a) = 0)
    (hpow : ∀ b < w, μ (POW + b) = ((2 ^ b : ℕ) : ℤ)) (hHP : HEAD + numI * 2 ^ w ≤ POW)
    (hPS : POW + w ≤ lim.space)
    (hlow : ∀ a, sr2dmGIn csr nB nG ROWS GOFF XI REG CNT SRT SOLS nS a → a < NXT)
    (hEOs : csr.E_OFF + numR + 1 ≤ lim.space)
    (hON : OUT + 5 * c + 5 * (sr2dmGrpL csr G ξ reg
      (fun a => (B.filter fun t => iF t * 2 ^ w + dF t = a).reverse) jOpt g).length + 5 ≤ NXT)
    (hout : ∀ a, sr2dmGIn csr nB nG ROWS GOFF XI REG CNT SRT SOLS nS a →
      a < OUT + 5 * c ∨ OUT + 5 * c + 5 * (sr2dmGrpL csr G ξ reg
        (fun a => (B.filter fun t => iF t * 2 ^ w + dF t = a).reverse) jOpt g).length ≤ a)
    (hL0 : B ≠ [] → 0 < csr.lOff (numR * numJ)) (hd : d + 4 < lim.depth) :
    Meets lim P p d (sr2dmGA g CNT SRT SOLS HEAD NXT (2 ^ w) GOFF ROWS XI csr.E_OFF REG csr.E_I
        csr.E_D csr.T_TAB numJ csr.L_OFF csr.L_VAL POW w OUT c []) μ
      (sr2dmGrpT csr G ξ reg (fun a => (B.filter fun t => iF t * 2 ^ w + dF t = a).reverse) g
        B.length)
      (fun r μ' => r = ((c + (sr2dmGrpL csr G ξ reg
          (fun a => (B.filter fun t => iF t * 2 ^ w + dF t = a).reverse) jOpt g).length : ℕ) : ℤ) ∧
        Seg μ' (OUT + 5 * c) ((sr2dmGrpL csr G ξ reg
          (fun a => (B.filter fun t => iF t * 2 ^ w + dF t = a).reverse) jOpt g).flatMap
            srSolWords) ∧
        (∀ a < numI * 2 ^ w, μ' (HEAD + a) = 0) ∧
        ∀ a, (a < OUT + 5 * c ∨ OUT + 5 * c + 5 * (sr2dmGrpL csr G ξ reg
          (fun a => (B.filter fun t => iF t * 2 ^ w + dF t = a).reverse) jOpt g).length ≤ a) →
          (a < NXT ∨ HEAD + numI * 2 ^ w ≤ a ∨ (NXT + nS ≤ a ∧ a < HEAD)) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2dmGrpBody sr2dmGrpT
  have hsw := hC.sw
  have hqw := hC.qw
  obtain ⟨hGR, hGG⟩ := hGM
  have hB0 := hB
  obtain ⟨hsrt, hsols, hiLt, hdLt, htLt, hnd, hsrtB, hsolsB, hnxtB, hheadB, -, hw5⟩ := hB0
  set chainF : ℕ → List ℕ := fun a => (B.filter fun t => iF t * 2 ^ w + dF t = a).reverse
    with hchainF
  set gLs := sr2dmGrpL csr G ξ reg chainF jOpt g with hGL
  set kRL : ℕ → List (SrSol numR numI numJ w) :=
    fun u => sr2dmKRow csr G ξ reg chainF jOpt (G.goff g + u) with hkRL
  set pre : ℕ → List (SrSol numR numI numJ w) := fun j => (List.range j).flatMap kRL with hpre
  have hpre1 : ∀ j, pre (j + 1) = pre j ++ kRL j := fun j => sr2dm_range_fm_succ kRL j
  set m := G.goff (g + 1) - G.goff g with hm
  have hgLm : gLs = pre m := rfl
  have hprele : ∀ j ≤ m, (pre j).length ≤ gLs.length := fun j hj => sr2dm_range_fm_le kRL hj
  have hgm := G.goff_mono g hg
  have hgend : G.goff (g + 1) ≤ nB := by
    have := G.goff_mono' (a := g + 1) (b := nG) (by omega) le_rfl
    rwa [G.goff_end] at this
  have gIn : ∀ a, ((ROWS ≤ a ∧ a < ROWS + nB) ∨ (GOFF ≤ a ∧ a < GOFF + nG + 1) ∨
      (XI ≤ a ∧ a < XI + nB) ∨ (REG ≤ a ∧ a < REG + csr.eOff numR) ∨
      (CNT ≤ a ∧ a < CNT + nG + 1) ∨ (SRT ≤ a ∧ a < SRT + nS) ∨ (SOLS ≤ a ∧ a < SOLS + 5 * nS)) →
      sr2dmGIn csr nB nG ROWS GOFF XI REG CNT SRT SOLS nS a := fun a h => Or.inr h
  have hCNTb := hlow (CNT + nG) (gIn _ (by omega))
  have hGOb := hlow (GOFF + nG) (gIn _ (by omega))
  have hNS : NXT + nS ≤ lim.space := by omega
  have hEIs : 0 < csr.eOff numR → csr.E_I + csr.eOff numR ≤ lim.space := by
    intro h
    · have := hlow (csr.E_I + csr.eOff numR - 1) (Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
      omega
  have hEDs : 0 < csr.eOff numR → csr.E_D + csr.eOff numR ≤ lim.space := by
    intro h
    · have := hlow (csr.E_D + csr.eOff numR - 1)
        (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
      omega
  have hREGs : 0 < csr.eOff numR → REG + csr.eOff numR ≤ lim.space := by
    intro h
    · have := hlow (REG + csr.eOff numR - 1) (gIn _ (by omega)); omega
  have hnBs : nB ≤ lim.space := by
    rcases Nat.eq_zero_or_pos nB with h | h
    · omega
    · have := hlow (ROWS + nB - 1) (gIn _ (by omega)); omega
  have mC1 : μ ((CNT : ℤ) + (g : ℤ)).toNat = (lo : ℤ) := by
    rw [show ((CNT : ℤ) + (g : ℤ)).toNat = CNT + g by omega]; exact hC1
  have mC2 : μ ((CNT : ℤ) + (g : ℤ) + 1).toNat = (lo : ℤ) + (B.length : ℤ) := by
    rw [show ((CNT : ℤ) + (g : ℤ) + 1).toNat = CNT + g + 1 by omega, hC2]; push_cast; ring
  light_set (lo : ℤ) using sr2dmGA, mC1
  light_set (B.length : ℤ) using sr2dmGA, mC2
  have hInsm := sr2dmIns_meets (d := d + 1) hIns hB h0
  light_call hInsm using sr2dmGA with r1 μ1 ⟨hch1, hfr1⟩
  have h1low : ∀ a, a < NXT → μ1 a = μ a := fun a ha => hfr1 a (Or.inl ha)
  have mG1 : μ1 ((GOFF : ℤ) + (g : ℤ)).toNat = (G.goff g : ℤ) := by
    rw [show ((GOFF : ℤ) + (g : ℤ)).toNat = GOFF + g by omega, h1low _ (by omega)]
    exact hGG g hg.le
  have mG2 : μ1 ((GOFF : ℤ) + (g : ℤ) + 1).toNat = (G.goff g : ℤ) + (m : ℤ) := by
    rw [show ((GOFF : ℤ) + (g : ℤ) + 1).toNat = GOFF + (g + 1) by omega, h1low _ (by omega),
      hGG (g + 1) hg]
    omega
  have mG1' : μ1 (GOFF + g) = (G.goff g : ℤ) := by
    rw [h1low _ (by omega)]; exact hGG g hg.le
  have mG2' : μ1 (GOFF + g + 1) = (G.goff g : ℤ) + (m : ℤ) := by
    rw [h1low _ (by omega), add_assoc, hGG (g + 1) hg]; omega
  light_set (G.goff g : ℤ) using sr2dmGA, mG1, mG1'
  light_set (m : ℤ) using sr2dmGA, mG2, mG2'
  set Lg : ℕ → ℕ → List ℤ → List ℤ := fun cc u z => sr2dmGA g CNT SRT SOLS HEAD NXT (2 ^ w) GOFF
    ROWS XI csr.E_OFF REG csr.E_I csr.E_D csr.T_TAB numJ csr.L_OFF csr.L_VAL POW w OUT cc
    ([(lo : ℤ), (B.length : ℤ), (u : ℤ)] ++ z ++ [r1, (G.goff g : ℤ), (m : ℤ)]) with hLg
  let J : ℕ → State → Prop := fun u σ => ∃ (z1 z2 z3 z4 z5 : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (Lg (c + (pre u).length) u [z1, z2, z3, z4, z5]), μ'⟩ ∧
      Seg μ' (OUT + 5 * c) ((pre u).flatMap srSolWords) ∧
      ∀ a, (a < OUT + 5 * c ∨ OUT + 5 * c + 5 * (pre u).length ≤ a) → μ' a = μ1 a
  have hEw : (csr.eOff numR : ℤ) ≤ lim.word := by
    rcases Nat.eq_zero_or_pos (csr.eOff numR) with h | h
    · have : (0 : ℤ) ≤ lim.word := by omega
      rw [h]; exact_mod_cast this
    · have := hEIs h; omega
  have hlen := hprele m le_rfl
  have hROWb : 0 < nB → ROWS + nB ≤ NXT := fun h => by
    have := hlow (ROWS + nB - 1) (gIn _ (by omega)); omega
  have hXIb : 0 < nB → XI + nB ≤ NXT := fun h => by
    have := hlow (XI + nB - 1) (gIn _ (by omega)); omega
  have hSOLb : 0 < nS → SOLS + 5 * nS ≤ NXT := fun h => by
    have := hlow (SOLS + 5 * nS - 1) (gIn _ (by omega)); omega
  have hEOb : csr.E_OFF + numR + 1 ≤ NXT := by
    have := hlow (csr.E_OFF + numR) (Or.inl (Or.inr (Or.inl ⟨by omega, by omega⟩))); omega
  have hsum1 : ∑ u ∈ Finset.range m, (1 + (sr2dmKRowT csr G ξ reg chainF (G.goff g + u) + 80) + 7)
      ≤ ∑ u ∈ Finset.range m, (100 + sr2dmKRowT csr G ξ reg chainF (G.goff g + u)) :=
    Finset.sum_le_sum fun _ _ => by omega
  have hsum2 : ∑ u ∈ Finset.range m, (1 + (sr2dmKRowT csr G ξ reg chainF (G.goff g + u) + 80) + 7)
      ≤ ∑ u ∈ Finset.range m, (sr2dmKRowT csr G ξ reg chainF (G.goff g + u) + 100) :=
    Finset.sum_le_sum fun _ _ => by omega
  refine Ends.next (∑ u ∈ Finset.range m,
      (1 + (sr2dmKRowT csr G ξ reg chainF (G.goff g + u) + 80) + 7) + 6)
    (Ends.forVar J m (fun u => sr2dmKRowT csr G ξ reg chainF (G.goff g + u) + 80) ?start ?round
      ?done ?bound (by omega) le_rfl) ?time
  case time =>
    simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  case start =>
    refine ⟨0, 0, 0, 0, 0, μ1, ?_, by simp [hpre, Seg], fun _ _ => rfl⟩
    simp only [State.mk.injEq, and_true]
    rw [update_frame_setLocal]
    congr 1
  case bound =>
    rintro j σ hj - ⟨z1, z2, z3, z4, z5, μ', rfl, -⟩
    simp [hLg, sr2dmGA, frame]
  case done =>
    rintro σ - ⟨z1, z2, z3, z4, z5, μ', rfl, hseg, hfr⟩
    rw [← hgLm] at hseg hfr
    have hrd : ∀ a, sr2dmGIn csr nB nG ROWS GOFF XI REG CNT SRT SOLS nS a → μ' a = μ a :=
      fun a ha => by
        rw [hfr a (by rcases hout a ha with h | h <;> [left; right] <;> omega)]
        exact h1low a (hlow a ha)
    have hB' : Sr2dmBucket lim μ' SRT lo SOLS NXT HEAD nS numI (2 ^ w) B iF dF :=
      hB.mono fun a ha => hrd a (gIn a (by omega))
    have h0' : ∀ a < numI * 2 ^ w, (∀ t ∈ B, iF t * 2 ^ w + dF t ≠ a) → μ' (HEAD + a) = 0 := by
      intro a ha hna
      rw [hfr _ (Or.inr (by omega))]
      have := hch1 a ha
      have hnil : (B.filter fun t => iF t * 2 ^ w + dF t = a) = [] := by
        rw [List.filter_eq_nil_iff]; intro t ht; simpa using hna t ht
      simp only [hnil, List.reverse_nil, sr2dmChain] at this
      exact this
    have hClrm := sr2dmClr_meets (d := d + 1) hClr hB' h0'
    light_call hClrm using hLg, sr2dmGA with r3 μ3 ⟨hz3, hfr3⟩
    have hpm : (pre m).length = gLs.length := by rw [hgLm]
    refine Ends.setTo ((c + gLs.length : ℕ) : ℤ) ⟨by simp [frame, hLg, sr2dmGA], ?_, hz3, ?_⟩
      (by simp [hLg, sr2dmGA, frame, hpm])
      (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          omega)
    · refine hseg.congr fun i hi => hfr3 _ (Or.inl ?_)
      rw [srSolWords_flatMap_length] at hi; omega
    · intro a ha1 ha2
      have : a < HEAD ∨ HEAD + numI * 2 ^ w ≤ a := by omega
      show μ3 a = μ a
      rw [hfr3 a this, hfr a ha1]
      exact hfr1 a ha2
  case round =>
    rintro u σ hu - ⟨z1, z2, z3, z4, z5, μ', rfl, hseg, hfr⟩
    set k := G.goff g + u with hk
    have hkB : k < nB := by omega
    set kf : Fin nB := ⟨k, hkB⟩ with hkf
    set r := G.rows kf with hr
    have hle := hprele (u + 1) hu
    rw [hpre1, List.length_append] at hle
    set cu := c + (pre u).length with hcu
    have hrd : ∀ a, sr2dmGIn csr nB nG ROWS GOFF XI REG CNT SRT SOLS nS a → μ' a = μ a :=
      fun a ha => by
        rw [hfr a (by rcases hout a ha with h | h <;> [left; right] <;> omega)]
        exact h1low a (hlow a ha)
    have hrdN : ∀ a, NXT ≤ a → μ' a = μ1 a := fun a ha => hfr a (Or.inr (by omega))
    have hrv := r.2
    have := hROWb (by omega)
    have := hXIb (by omega)
    have hRk : μ (ROWS + k) = (r.val : ℤ) := hGR kf
    have hXk : μ (XI + k) = ((ξ kf).val : ℤ) := hXI kf
    have mR : μ' ((ROWS : ℤ) + (k : ℤ)).toNat = (r.val : ℤ) := by
      rw [show ((ROWS : ℤ) + (k : ℤ)).toNat = ROWS + k by omega, hrd _ (gIn _ (by omega))]
      exact hRk
    have mX : μ' ((XI : ℤ) + (k : ℤ)).toNat = ((ξ kf).val : ℤ) := by
      rw [show ((XI : ℤ) + (k : ℤ)).toNat = XI + k by omega, hrd _ (gIn _ (by omega))]
      exact hXk
    have hmono := csr.heOff_mono r.val r.2
    have hEn := sr2stT_eOff_mono csr (j := r.val + 1) (k := numR) (by omega) le_rfl
    have mE1 : μ' ((csr.E_OFF : ℤ) + (r.val : ℤ)).toNat = (csr.eOff r.val : ℤ) := by
      rw [show ((csr.E_OFF : ℤ) + (r.val : ℤ)).toNat = csr.E_OFF + r.val by omega,
        hrd _ (Or.inl (Or.inr (Or.inl ⟨by omega, by omega⟩))),
        hC.keep _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]
      exact csr.heOff_mem r.val (by omega)
    have mE2 : μ' ((csr.E_OFF : ℤ) + (r.val : ℤ) + 1).toNat =
        (csr.eOff r.val : ℤ) + ((csr.eOff (r.val + 1) - csr.eOff r.val : ℕ) : ℤ) := by
      rw [show ((csr.E_OFF : ℤ) + (r.val : ℤ) + 1).toNat = csr.E_OFF + (r.val + 1) by omega,
        hrd _ (Or.inl (Or.inr (Or.inl ⟨by omega, by omega⟩))),
        hC.keep _ (Or.inr (Or.inl ⟨by omega, by omega⟩)), csr.heOff_mem (r.val + 1) (by omega)]
      omega
    have hξw : ((ξ kf).val : ℤ) < 2 ^ w := by exact_mod_cast ZMod.val_lt (ξ kf)
    have mR' : μ' (ROWS + k) = (r.val : ℤ) := by
      rw [← mR]; congr 1
    have mX' : μ' (XI + k) = ((ξ kf).val : ℤ) := by
      rw [← mX]; congr 1
    have mE1' : μ' (csr.E_OFF + r.val) = (csr.eOff r.val : ℤ) := by
      rw [← mE1]; congr 1
    have mE2' : μ' (csr.E_OFF + r.val + 1) =
        (csr.eOff r.val : ℤ) + ((csr.eOff (r.val + 1) - csr.eOff r.val : ℕ) : ℤ) := by
      rw [← mE2]; congr 1
    light_set (k : ℤ) using hLg, sr2dmGA
    light_set (r.val : ℤ) using hLg, sr2dmGA, mR, mR'
    light_set ((ξ kf).val : ℤ) using hLg, sr2dmGA, mX, mX'
    light_set (csr.eOff r.val : ℤ) using hLg, sr2dmGA, mE1, mE1'
    light_set ((csr.eOff (r.val + 1) - csr.eOff r.val : ℕ) : ℤ) using hLg, sr2dmGA, mE2, mE2'
    have hkr : kRL u = sr2dmRowL csr r (ξ kf) reg chainF jOpt (csr.eOff r.val)
        (csr.eOff (r.val + 1) - csr.eOff r.val) := by
      simp only [hkRL]; unfold sr2dmKRow; rw [dif_pos (show G.goff g + u < nB from hkB)]
    have hkrT : sr2dmKRowT csr G ξ reg chainF k = sr2dmRowT csr (ξ kf) reg chainF
        (csr.eOff r.val) (csr.eOff (r.val + 1) - csr.eOff r.val) := by
      unfold sr2dmKRowT; rw [dif_pos (show G.goff g + u < nB from hkB)]
    rw [hkrT]
    have hRm := sr2dmRow_meets (d := d + 1) (lim := lim) (p0 := csr.eOff r.val)
      (n := csr.eOff (r.val + 1) - csr.eOff r.val) (REG := REG) (HEAD := HEAD) (NXT := NXT)
      (SOLS := SOLS) (POW := POW) (OUT := OUT) (c := cu)
      hRow hW hTry hBS csr (hC.mono fun a ha => hrd a (Or.inl ha)) r (ξ kf) reg chainF jOpt
      (by omega)
      (fun u' hu' => by rw [hrd _ (gIn _ (by omega))]; exact hREGc _ (by omega))
      (fun h => by have := hREGs (by omega); omega) (fun h => hEIs (by omega))
      (fun h => hEDs (by omega)) (by omega)
      (fun a ha => by
        rw [hrdN _ (by omega), sr2dmChain_congr _ _ (fun t ht => hrdN _ (by omega))]
        exact hch1 a ha)
      (fun a ha t ht => by
        have htB : t ∈ B := (List.mem_filter.1 (List.mem_reverse.1 ht)).1
        have := htLt t htB
        obtain ⟨jv, hjo, hjm⟩ := hjB t htB
        have := hSOLb (by omega)
        refine ⟨⟨jv, hjo, ?_⟩, by omega, by omega⟩
        rw [hrd _ (gIn _ (by omega))]; exact hjm)
      (fun b hb => by rw [hrdN _ (by omega), hfr1 _ (Or.inr (Or.inl (by omega)))]; exact hpow b hb)
      hPS (by rw [← hkr]; omega)
      (fun a ha => by
        rw [← hkr]
        rcases ha with h | h | h | ⟨b, hb, t, ht, h⟩ | h
        · rcases hout a (Or.inl h) with h' | h' <;> [left; right] <;> omega
        · rcases hout a (gIn _ (by omega)) with h' | h' <;> [left; right] <;> omega
        · right; omega
        · have htB : t ∈ B := (List.mem_filter.1 (List.mem_reverse.1 ht)).1
          have := htLt t htB
          rcases h with h | h
          · rcases hout a (gIn _ (by omega)) with h' | h' <;> [left; right] <;> omega
          · right; omega
        · right; omega)
      (fun a ha => hL0 fun hB => ha (by simp [hchainF, hB])) (by omega)
    light_call hRm using hLg, sr2dmGA, sr2dmRL with r2 μ2 ⟨rfl, hseg2, hfr2⟩
    rw [← hkr] at hseg2 hfr2
    refine ⟨by simp [frame, hLg, sr2dmGA], (k : ℤ), (r.val : ℤ), (csr.eOff r.val : ℤ),
      ((csr.eOff (r.val + 1) - csr.eOff r.val : ℕ) : ℤ), ((ξ kf).val : ℤ), μ2, ?_, ?_, ?_⟩
    · simp only [State.mk.injEq, and_true]
      rw [update_frame_setLocal]
      congr 1
      simp only [hLg, sr2dmGA, setLocal, hpre1, List.length_append, hcu, List.cons_append,
        List.nil_append, hkr]
      push_cast; ring_nf
    · rw [hpre1, List.flatMap_append, seg_append, srSolWords_flatMap_length]
      refine ⟨hseg.congr fun i hi => hfr2 _ (Or.inl ?_), ?_⟩
      · rw [srSolWords_flatMap_length] at hi; omega
      · have : OUT + 5 * c + 5 * (pre u).length = OUT + 5 * cu := by omega
        rw [this]; exact hseg2
    · intro a ha
      rw [hpre1, List.length_append] at ha
      rw [hfr2 a (by omega), hfr a (by omega)]

end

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
# Shared-rows 2.8532298, S1b-2c de-merge: the loop over the groups (`ModSr2BandRound2DemLoop`)

`sr2dmLoopBody`: `c := 0`; for each group `g < nG`, `c := GROUP(g, …, c)`; return `c`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section
variable {lim : Limits} {P : Program} {d : ℕ}

/-- Args `[nG, CNT, SRT, SOLS, HEAD, NXT, Q, GOFF, ROWS, XI, EOFF, REG, EI, ED, TT, numJ, LOFF,
LVAL, POW, K, OUT]`; locals `21 g, 22 c`. -/
def sr2dmLoopBody (pGrp : ℕ) : Stmt :=
  .set 22 (k 0) ;;
  Stmt.for 21 (v 0)
    (.call pGrp [v 21, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14,
      v 15, v 16, v 17, v 18, v 19, v 20, v 22] 22) ;;
  .set 0 (v 22)

/-- The locals of the loop. -/
def sr2dmLA (nG CNT SRT SOLS HEAD NXT Q GOFF ROWS XI EOFF REG EI ED TT numJ LOFF LVAL POW w OUT : ℕ)
    (z : List ℤ) : List ℤ :=
  [(nG : ℤ), (CNT : ℤ), (SRT : ℤ), (SOLS : ℤ), (HEAD : ℤ), (NXT : ℤ), (Q : ℤ), (GOFF : ℤ),
    (ROWS : ℤ), (XI : ℤ), (EOFF : ℤ), (REG : ℤ), (EI : ℤ), (ED : ℤ), (TT : ℤ), (numJ : ℤ),
    (LOFF : ℤ), (LVAL : ℤ), (POW : ℤ), (w : ℤ), (OUT : ℤ)] ++ z

/-- The chains of group `g`. -/
def sr2dmChF (B : ℕ → List ℕ) (iF dF : ℕ → ℕ) (w g : ℕ) (a : ℕ) : List ℕ :=
  ((B g).filter fun t => iF t * 2 ^ w + dF t = a).reverse

/-- What the groups `< n` emit. -/
noncomputable def sr2dmOutL {numR numI numJ w nB nG eb : ℕ} {inst : SrListInst numR numI numJ w}
    {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) (G : Sr2bd2Grp numR nB nG eb)
    (ξ : Fin nB → ZMod (2 ^ w)) (reg : Finset ℕ) (jOpt : ℕ → Option (Fin numJ))
    (B : ℕ → List ℕ) (iF dF : ℕ → ℕ) (n : ℕ) : List (SrSol numR numI numJ w) :=
  (List.range n).flatMap fun g => sr2dmGrpL csr G ξ reg (sr2dmChF B iF dF w g) jOpt g

/-- Time of the loop. -/
noncomputable def sr2dmLoopT {numR numI numJ w nB nG eb : ℕ} {inst : SrListInst numR numI numJ w}
    {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) (G : Sr2bd2Grp numR nB nG eb)
    (ξ : Fin nB → ZMod (2 ^ w)) (reg : Finset ℕ) (B : ℕ → List ℕ) (iF dF : ℕ → ℕ) : ℕ :=
  ∑ g ∈ Finset.range nG, (sr2dmGrpT csr G ξ reg (sr2dmChF B iF dF w g) g (B g).length + 40) + 20

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem sr2dmLoop_meets {p pGrp pIns pClr pRow pWalk pTry pBS : ℕ}
    (hp : P[p]? = some (sr2dmLoopBody pGrp))
    (hGrp : P[pGrp]? = some (sr2dmGrpBody pIns pClr pRow))
    (hIns : P[pIns]? = some sr2dmInsBody) (hClr : P[pClr]? = some sr2dmClrBody)
    (hRow : P[pRow]? = some (sr2dmRowBody pWalk))
    (hW : P[pWalk]? = some (sr2dmWalkBody pTry)) (hTry : P[pTry]? = some (sr2dmTryBody pBS))
    (hBS : P[pBS]? = some srBinSearchBody)
    {numR numI numJ w nB nG eb : ℕ} {inst : SrListInst numR numI numJ w} {μ0 μ : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (hC : Sr2dmCsrOk csr lim μ) (G : Sr2bd2Grp numR nB nG eb)
    (ξ : Fin nB → ZMod (2 ^ w)) (reg : Finset ℕ) (jOpt : ℕ → Option (Fin numJ))
    {CNT SRT SOLS HEAD NXT ROWS GOFF XI REG POW OUT nS : ℕ} {B : ℕ → List ℕ} {lo : ℕ → ℕ}
    {iF dF : ℕ → ℕ}
    (hGM : G.Mem μ ROWS GOFF) (hXI : ∀ k : Fin nB, μ (XI + k.val) = ((ξ k).val : ℤ))
    (hREGc : ∀ p < csr.eOff numR, μ (REG + p) = if p ∈ reg then 1 else 0)
    (hCNT : ∀ g ≤ nG, μ (CNT + g) = (lo g : ℤ))
    (hlo : ∀ g < nG, lo (g + 1) = lo g + (B g).length) (hloS : lo nG ≤ nS)
    (hB : ∀ g < nG, Sr2dmBucket lim μ SRT (lo g) SOLS NXT HEAD nS numI (2 ^ w) (B g) iF dF)
    (hjB : ∀ g < nG, ∀ t ∈ B g, ∃ jv : Fin numJ, jOpt t = some jv ∧
      μ (SOLS + 5 * t + 3) = (jv.val : ℤ))
    (h0 : ∀ a < numI * 2 ^ w, μ (HEAD + a) = 0)
    (hpow : ∀ b < w, μ (POW + b) = ((2 ^ b : ℕ) : ℤ)) (hHP : HEAD + numI * 2 ^ w ≤ POW)
    (hPS : POW + w ≤ lim.space)
    (hlow : ∀ a, sr2dmGIn csr nB nG ROWS GOFF XI REG CNT SRT SOLS nS a → a < NXT)
    (hEOs : csr.E_OFF + numR + 1 ≤ lim.space) (hNH : NXT + nS ≤ HEAD)
    (hON : OUT + 5 * (sr2dmOutL csr G ξ reg jOpt B iF dF nG).length + 5 ≤ NXT)
    (hout : ∀ a, sr2dmGIn csr nB nG ROWS GOFF XI REG CNT SRT SOLS nS a →
      a < OUT ∨ OUT + 5 * (sr2dmOutL csr G ξ reg jOpt B iF dF nG).length ≤ a)
    (hL0 : ∀ g < nG, B g ≠ [] → 0 < csr.lOff (numR * numJ)) (hd : d + 5 < lim.depth) :
    Meets lim P p d (sr2dmLA nG CNT SRT SOLS HEAD NXT (2 ^ w) GOFF ROWS XI csr.E_OFF REG csr.E_I
        csr.E_D csr.T_TAB numJ csr.L_OFF csr.L_VAL POW w OUT []) μ
      (sr2dmLoopT csr G ξ reg B iF dF)
      (fun r μ' => r = ((sr2dmOutL csr G ξ reg jOpt B iF dF nG).length : ℤ) ∧
        Seg μ' OUT ((sr2dmOutL csr G ξ reg jOpt B iF dF nG).flatMap srSolWords) ∧
        (∀ a < numI * 2 ^ w, μ' (HEAD + a) = 0) ∧
        ∀ a, (a < OUT ∨ OUT + 5 * (sr2dmOutL csr G ξ reg jOpt B iF dF nG).length ≤ a) →
          (a < NXT ∨ HEAD + numI * 2 ^ w ≤ a ∨ (NXT + nS ≤ a ∧ a < HEAD)) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2dmLoopBody sr2dmLoopT
  have hsw := hC.sw
  set oL := sr2dmOutL csr G ξ reg jOpt B iF dF with hoL
  set gL : ℕ → List (SrSol numR numI numJ w) :=
    fun g => sr2dmGrpL csr G ξ reg (sr2dmChF B iF dF w g) jOpt g with hgL
  have hoL1 : ∀ j, oL (j + 1) = oL j ++ gL j := fun j => sr2dm_range_fm_succ gL j
  have hoLle : ∀ j ≤ nG, (oL j).length ≤ (oL nG).length := fun j hj => sr2dm_range_fm_le gL hj
  have hloM : ∀ j g, g + j ≤ nG → lo g ≤ lo (g + j) := by
    intro j
    induction j with
    | zero => intro g _; exact le_rfl
    | succ j ih =>
      intro g h
      have h1 := ih g (by omega)
      have h2 := hlo (g + j) (by omega)
      rw [← Nat.add_assoc, h2]; omega
  have hloB : ∀ g < nG, lo g + (B g).length ≤ nS := fun g hg => by
    have h1 := hloM (nG - (g + 1)) (g + 1) (by omega)
    rw [show g + 1 + (nG - (g + 1)) = nG by omega] at h1
    have := hlo g hg; omega
  have gIn : ∀ a, ((ROWS ≤ a ∧ a < ROWS + nB) ∨ (GOFF ≤ a ∧ a < GOFF + nG + 1) ∨
      (XI ≤ a ∧ a < XI + nB) ∨ (REG ≤ a ∧ a < REG + csr.eOff numR) ∨
      (CNT ≤ a ∧ a < CNT + nG + 1) ∨ (SRT ≤ a ∧ a < SRT + nS) ∨ (SOLS ≤ a ∧ a < SOLS + 5 * nS)) →
      sr2dmGIn csr nB nG ROWS GOFF XI REG CNT SRT SOLS nS a := fun a h => Or.inr h
  have hGOb := hlow (GOFF + nG) (gIn _ (by omega))
  light_set (0 : ℤ) using sr2dmLA
  set LL : ℕ → ℕ → List ℤ := fun g c => sr2dmLA nG CNT SRT SOLS HEAD NXT (2 ^ w) GOFF ROWS XI
    csr.E_OFF REG csr.E_I csr.E_D csr.T_TAB numJ csr.L_OFF csr.L_VAL POW w OUT [(g : ℤ), (c : ℤ)]
    with hLL
  let J : ℕ → State → Prop := fun g σ => ∃ μ' : ℕ → ℤ,
    σ = ⟨frame (LL g (oL g).length), μ'⟩ ∧ Seg μ' OUT ((oL g).flatMap srSolWords) ∧
      (∀ a < numI * 2 ^ w, μ' (HEAD + a) = 0) ∧
      ∀ a, (a < OUT ∨ OUT + 5 * (oL g).length ≤ a) →
        (a < NXT ∨ HEAD + numI * 2 ^ w ≤ a ∨ (NXT + nS ≤ a ∧ a < HEAD)) → μ' a = μ a
  have hsumL : ∑ g ∈ Finset.range nG,
      (1 + (sr2dmGrpT csr G ξ reg (sr2dmChF B iF dF w g) g (B g).length + 30) + 7) ≤
      ∑ g ∈ Finset.range nG,
        (sr2dmGrpT csr G ξ reg (sr2dmChF B iF dF w g) g (B g).length + 40) :=
    Finset.sum_le_sum fun _ _ => by omega
  refine Ends.next (∑ g ∈ Finset.range nG,
      (1 + (sr2dmGrpT csr G ξ reg (sr2dmChF B iF dF w g) g (B g).length + 30) + 7) + 6)
    (Ends.forVar J nG (fun g => sr2dmGrpT csr G ξ reg (sr2dmChF B iF dF w g) g (B g).length + 30)
      ?start ?round ?done ?bound (by omega) le_rfl) ?time
  case time =>
    simp only [Expr.cost]; omega
  case start =>
    refine ⟨μ, ?_, by simp [hoL, sr2dmOutL, Seg], h0, fun _ _ _ => rfl⟩
    simp only [State.mk.injEq, and_true]
    rw [update_frame_setLocal]
    congr 1
  case bound =>
    rintro j σ hj - ⟨μ', rfl, -⟩
    simp [hLL, sr2dmLA, frame]
  case done =>
    rintro σ - ⟨μ', rfl, hseg, hz, hfr⟩
    refine Ends.setTo ((oL nG).length : ℤ) ⟨by simp [frame, hLL, sr2dmLA], hseg, hz, hfr⟩
      (by simp [hLL, sr2dmLA, frame]) (by simp only [Expr.cost]; omega)
  case round =>
    rintro g σ hg - ⟨μ', rfl, hseg, hz, hfr⟩
    have hle := hoLle (g + 1) hg
    rw [hoL1, List.length_append] at hle
    have hrd : ∀ a, sr2dmGIn csr nB nG ROWS GOFF XI REG CNT SRT SOLS nS a → μ' a = μ a :=
      fun a ha => hfr a (by rcases hout a ha with h | h <;> [left; right] <;> omega)
        (Or.inl (hlow a ha))
    have hBg := hB g hg
    have hBg' : Sr2dmBucket lim μ' SRT (lo g) SOLS NXT HEAD nS numI (2 ^ w) (B g) iF dF :=
      hBg.mono fun a ha => hrd a (gIn a (by have := hloB g hg; omega))
    have hGM' : G.Mem μ' ROWS GOFF := ⟨fun k => by
        rw [hrd _ (gIn _ (by have := k.2; omega))]; exact hGM.1 k,
      fun g' hg' => by rw [hrd _ (gIn _ (by omega))]; exact hGM.2 g' hg'⟩
    have hGm := sr2dmGrp_meets (d := d + 1) (lim := lim) (c := (oL g).length) (lo := lo g)
      hGrp hIns hClr hRow hW hTry hBS csr (hC.mono fun a ha => hrd a (Or.inl ha)) G ξ reg jOpt
      hg hGM'
      (fun k => by rw [hrd _ (gIn _ (by have := k.2; omega))]; exact hXI k)
      (fun p hp => by rw [hrd _ (gIn _ (by omega))]; exact hREGc p hp)
      (by rw [hrd _ (gIn _ (by omega))]; exact hCNT g hg.le)
      (by rw [hrd _ (gIn _ (by omega)), show CNT + g + 1 = CNT + (g + 1) by ring, hCNT (g + 1) hg,
        hlo g hg])
      (hloB g hg) hBg'
      (fun t ht => by
        obtain ⟨jv, h1, h2⟩ := hjB g hg t ht
        have := hBg.tLt t ht
        exact ⟨jv, h1, by rw [hrd _ (gIn _ (by omega))]; exact h2⟩)
      hz
      (fun b hb => by
        rw [hfr _ (Or.inr (by omega)) (Or.inr (Or.inl (by omega)))]; exact hpow b hb)
      hHP hPS hlow hEOs (by show OUT + 5 * (oL g).length + 5 * (gL g).length + 5 ≤ NXT; omega)
      (fun a ha => by
        show a < OUT + 5 * (oL g).length ∨ OUT + 5 * (oL g).length + 5 * (gL g).length ≤ a
        rcases hout a ha with h | h <;> [left; right] <;> omega) (hL0 g hg) (by omega)
    have hgT : sr2dmGrpT csr G ξ reg (fun a => ((B g).filter fun t => iF t * 2 ^ w + dF t = a).reverse)
        g (B g).length = sr2dmGrpT csr G ξ reg (sr2dmChF B iF dF w g) g (B g).length := rfl
    have hgg : sr2dmGrpL csr G ξ reg (fun a => ((B g).filter fun t => iF t * 2 ^ w + dF t = a).reverse)
        jOpt g = gL g := rfl
    light_call hGm using hLL, sr2dmLA, sr2dmGA with r2 μ2 ⟨rfl, hseg2, hz2, hfr2⟩
    rw [hgg] at hseg2 hfr2
    refine ⟨by simp [frame, hLL, sr2dmLA], μ2, ?_, ?_, hz2, ?_⟩
    · simp only [State.mk.injEq, and_true]
      rw [update_frame_setLocal]
      congr 1
      simp only [hLL, sr2dmLA, setLocal, hoL1, List.length_append, List.cons_append,
        List.nil_append, hgg]
      push_cast; ring_nf
    · rw [hoL1, List.flatMap_append, seg_append, srSolWords_flatMap_length]
      refine ⟨hseg.congr fun i hi => hfr2 _ (Or.inl ?_) (Or.inl ?_), hseg2⟩
      · rw [srSolWords_flatMap_length] at hi; omega
      · rw [srSolWords_flatMap_length] at hi; omega
    · intro a ha1 ha2
      rw [hoL1, List.length_append] at ha1
      rw [hfr2 a (by omega) ha2, hfr a (by omega) ha2]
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
# Shared-rows 2.8532298, S1b-2c de-merge: small procedures (`ModSr2BandRound2DemFlag`)

* `sr2dmFillBody`: `A[t] := t` (`mode = 1`) or `A[t] := 0` (`mode = 0`) for `t < n`.
* `sr2dmFlagBody`: copy `REG` to scratch `RG2`, then `FLAG[p] := 0` where `RG2[p] = 1` (the flags
  may overlap `REG`, so they are cleared from the copy).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section
variable {lim : Limits} {P : Program} {d : ℕ}

/-- Args `[A, n, mode]`; counter `3`. -/
def sr2dmFillBody : Stmt :=
  Stmt.for 3 (v 1) (.store (v 0 +' v 3) (v 3 *' v 2)) ;;
  .set 0 (k 0)

set_option maxHeartbeats 4000000 in
theorem sr2dmFill_meets {p : ℕ} (hp : P[p]? = some sr2dmFillBody) {μ : ℕ → ℤ} {A n md : ℕ}
    (hmd : md ≤ 1) (hA : A + n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(A : ℤ), (n : ℤ), (md : ℤ)] μ (20 * n + 20)
      (fun _ μ' => (∀ t < n, μ' (A + t) = (t : ℤ) * (md : ℤ)) ∧
        ∀ a, (a < A ∨ A + n ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2dmFillBody
  set L0 : List ℤ := [(A : ℤ), (n : ℤ), (md : ℤ)] with hL0
  let I : ℕ → State → Prop := fun j σ => ∃ μ' : ℕ → ℤ,
    σ = ⟨frame (L0 ++ [(j : ℤ)]), μ'⟩ ∧ (∀ t < j, μ' (A + t) = (t : ℤ) * (md : ℤ)) ∧
      ∀ a, (a < A ∨ A + j ≤ a) → μ' a = μ a
  refine Ends.next (18 * n + 6)
    (Ends.forVar I n (fun _ => 10) ?start ?round ?done ?bound (by omega) (by simp; omega))
    (by omega)
  case start =>
    refine ⟨μ, ?_, fun t ht => absurd ht (Nat.not_lt_zero _), fun _ _ => rfl⟩
    simp only [State.mk.injEq, and_true]
    rw [update_frame_setLocal]
    simp [hL0]
  case bound =>
    rintro j σ hj - ⟨μ', rfl, -⟩
    simp [hL0, frame]
  case done =>
    rintro σ - ⟨μ', rfl, h1, h2⟩
    exact Ends.setTo (0 : ℤ) ⟨h1, fun a ha => h2 a (by omega)⟩ (by simp [frame]; omega)
      (by simp only [Expr.cost]; omega)
  case round =>
    rintro j σ hj - ⟨μ', rfl, h1, h2⟩
    have hb : (j : ℤ) * (md : ℤ) ≤ j ∧ 0 ≤ (j : ℤ) * (md : ℤ) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hmd with h | h <;> simp [h]
    light_store (A + j) ((j : ℤ) * (md : ℤ)) using hL0
    refine ⟨by simp [hL0, frame], Function.update μ' (A + j) ((j : ℤ) * (md : ℤ)), ?_, ?_, ?_⟩
    · simp only [State.mk.injEq, and_true]
      rw [update_frame_setLocal]
      simp [hL0]
    · intro t ht
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | rfl
      · rw [Function.update_of_ne (by omega)]; exact h1 t h
      · exact Function.update_self ..
    · intro a ha
      rw [Function.update_of_ne (by omega)]; exact h2 a (by omega)

/-- Args `[E, REG, RG2, FLAG]`; counter `4`. -/
def sr2dmFlagBody : Stmt :=
  Stmt.for 4 (v 0) (.store (v 2 +' v 4) (M (v 1 +' v 4))) ;;
  Stmt.for 4 (v 0) (.ite (M (v 2 +' v 4) =' k 1) (.store (v 3 +' v 4) (k 0)) .skip) ;;
  .set 0 (k 0)

set_option maxHeartbeats 8000000 in
theorem sr2dmFlag_meets {p : ℕ} (hp : P[p]? = some sr2dmFlagBody) {μ : ℕ → ℤ}
    {E REG RG2 FLAG : ℕ} (reg : Finset ℕ)
    (hreg : ∀ q < E, μ (REG + q) = if q ∈ reg then 1 else 0)
    (hR : 0 < E → REG + E ≤ RG2) (hF : 0 < E → FLAG + E ≤ RG2) (hRS : RG2 + E ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(E : ℤ), (REG : ℤ), (RG2 : ℤ), (FLAG : ℤ)] μ (40 * E + 20)
      (fun _ μ' => (∀ q < E, μ' (FLAG + q) = if q ∈ reg then 0 else μ (FLAG + q)) ∧
        ∀ a, (a < FLAG ∨ FLAG + E ≤ a) → (a < RG2 ∨ RG2 + E ≤ a) → μ' a = μ a) := by
  classical
  refine Meets.of_body hp ?_
  unfold sr2dmFlagBody
  set L0 : List ℤ := [(E : ℤ), (REG : ℤ), (RG2 : ℤ), (FLAG : ℤ)] with hL0
  -- copy
  let I : ℕ → State → Prop := fun j σ => ∃ μ' : ℕ → ℤ,
    σ = ⟨frame (L0 ++ [(j : ℤ)]), μ'⟩ ∧
      (∀ q < j, μ' (RG2 + q) = if q ∈ reg then 1 else 0) ∧
      ∀ a, (a < RG2 ∨ RG2 + j ≤ a) → μ' a = μ a
  refine Ends.next (20 * E + 6)
    (Ends.forVar I E (fun _ => 12) ?start ?round ?done ?bound (by omega) (by simp; omega))
    (by omega)
  case start =>
    refine ⟨μ, ?_, fun t ht => absurd ht (Nat.not_lt_zero _), fun _ _ => rfl⟩
    simp only [State.mk.injEq, and_true]
    rw [update_frame_setLocal]
    simp [hL0]
  case bound =>
    rintro j σ hj - ⟨μ', rfl, -⟩
    simp [hL0, frame]
  case round =>
    rintro j σ hj - ⟨μ', rfl, h1, h2⟩
    have hR' := hR (by omega)
    have mR : μ' ((REG : ℤ) + (j : ℤ)).toNat = if j ∈ reg then 1 else 0 := by
      rw [show ((REG : ℤ) + (j : ℤ)).toNat = REG + j by omega, h2 _ (Or.inl (by omega))]
      exact hreg j hj
    have mR' : μ' (REG + j) = if j ∈ reg then 1 else 0 := by
      rw [h2 _ (Or.inl (by omega))]; exact hreg j hj
    have hv : (if j ∈ reg then (1 : ℤ) else 0) ≤ 1 ∧ 0 ≤ (if j ∈ reg then (1 : ℤ) else 0) := by
      split_ifs <;> simp
    light_store (RG2 + j) (if j ∈ reg then (1 : ℤ) else 0) using hL0, mR, mR'
    refine ⟨by simp [hL0, frame], Function.update μ' (RG2 + j) (if j ∈ reg then 1 else 0), ?_,
      ?_, ?_⟩
    · simp only [State.mk.injEq, and_true]
      rw [update_frame_setLocal]
      simp [hL0]
    · intro t ht
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | rfl
      · rw [Function.update_of_ne (by omega)]; exact h1 t h
      · exact Function.update_self ..
    · intro a ha
      rw [Function.update_of_ne (by omega)]; exact h2 a (by omega)
  case done =>
    rintro σ - ⟨μ1, rfl, hc1, hc2⟩
    let J : ℕ → State → Prop := fun j σ => ∃ μ' : ℕ → ℤ,
      σ = ⟨frame (L0 ++ [(j : ℤ)]), μ'⟩ ∧
        (∀ q < j, μ' (FLAG + q) = if q ∈ reg then 0 else μ (FLAG + q)) ∧
        (∀ q < E, μ' (RG2 + q) = if q ∈ reg then 1 else 0) ∧
        ∀ a, (a < FLAG ∨ FLAG + j ≤ a) → (a < RG2 ∨ RG2 + E ≤ a) → μ' a = μ a
    refine Ends.next (20 * E + 6)
      (Ends.forVar J E (fun _ => 12) ?start2 ?round2 ?done2 ?bound2 (by omega) (by simp; omega))
      (by omega)
    case start2 =>
      refine ⟨μ1, ?_, fun t ht => absurd ht (Nat.not_lt_zero _), hc1,
        fun a _ ha => hc2 a (by omega)⟩
      simp only [State.mk.injEq, and_true]
      rw [update_frame_setLocal]
      simp [hL0, setLocal]
    case bound2 =>
      rintro j σ hj - ⟨μ', rfl, -⟩
      simp [hL0, frame]
    case done2 =>
      rintro σ - ⟨μ', rfl, h1, -, h3⟩
      exact Ends.setTo (0 : ℤ) ⟨h1, fun a ha hb => h3 a (by omega) hb⟩ (by simp [frame]; omega)
        (by simp only [Expr.cost]; omega)
    case round2 =>
      rintro j σ hj - ⟨μ', rfl, h1, h2, h3⟩
      have hF' := hF (by omega)
      have mG : μ' ((RG2 : ℤ) + (j : ℤ)).toNat = if j ∈ reg then 1 else 0 := by
        rw [show ((RG2 : ℤ) + (j : ℤ)).toNat = RG2 + j by omega]; exact h2 j hj
      have mG' : μ' (RG2 + j) = if j ∈ reg then 1 else 0 := h2 j hj
      by_cases hjr : j ∈ reg
      · rw [if_pos hjr] at mG mG'
        light_if f1 f2 : True using hL0, mG, mG'
        swap
        · exact absurd trivial f2
        light_store (FLAG + j) (0 : ℤ) using hL0
        refine ⟨by simp [hL0, frame], Function.update μ' (FLAG + j) 0, ?_, ?_, ?_, ?_⟩
        · simp only [State.mk.injEq, and_true]
          rw [update_frame_setLocal]
          simp [hL0]
        · intro t ht
          rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | rfl
          · rw [Function.update_of_ne (by omega)]; exact h1 t h
          · rw [Function.update_self, if_pos hjr]
        · intro q hq
          rw [Function.update_of_ne (by omega)]; exact h2 q hq
        · intro a ha hb
          rw [Function.update_of_ne (by omega)]; exact h3 a (by omega) hb
      · rw [if_neg hjr] at mG mG'
        light_if f1 f2 : False using hL0, mG, mG'
        · exact absurd f1 id
        light_skip
        refine ⟨by simp [hL0, frame], μ', ?_, ?_, h2, ?_⟩
        · simp only [State.mk.injEq, and_true]
          rw [update_frame_setLocal]
          simp [hL0]
        · intro t ht
          rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | rfl
          · exact h1 t h
          · rw [if_neg hjr]; exact h3 _ (Or.inr le_rfl) (Or.inl (by omega))
        · intro a ha hb
          exact h3 a (by omega) hb

end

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
# Shared-rows 2.8532298, S1b-2c de-merge: the math (`ModSr2BandRound2DemMath`)

* `sr2dm_fm_sols`: a concatenation of lists, each listing the solutions at a set of positions
  without repetition, over pairwise disjoint sets, lists the solutions at the union.
* `sr2dm_rd_sols`: a registered read emits exactly its solutions (probe the chain of group
  solutions at its shifted key).
* `sr2dm_all_sols`: all groups together emit `sr2bdSolsAt csr reg`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {numR numI numJ w nB nG eb : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}

/-- The name `j` of group solution number `t`. -/
def sr2dmJOpt (gl : List (SrSol nG numI numJ w)) (t : ℕ) : Option (Fin numJ) :=
  (gl[t]?).map SrSol.j

theorem sr2dm_solsAt_empty (csr : SrListCsr inst μ0) : sr2bdSolsAt csr (∅ : Set ℕ) = ∅ := by
  ext s; simp [sr2bd_mem_solsAt]

/-- Concatenation over disjoint position sets. -/
theorem sr2dm_fm_sols {ι : Type} (csr : SrListCsr inst μ0) (l : List ι) (hl : l.Nodup)
    (f : ι → List (SrSol numR numI numJ w)) (P : ι → Set ℕ)
    (hf : ∀ x ∈ l, (f x).Nodup ∧ (f x).toFinset = sr2bdSolsAt csr (P x))
    (hd : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → Disjoint (P x) (P y)) :
    (l.flatMap f).Nodup ∧ (l.flatMap f).toFinset = sr2bdSolsAt csr {p | ∃ x ∈ l, p ∈ P x} := by
  classical
  induction l with
  | nil =>
    refine ⟨List.nodup_nil, ?_⟩
    simp only [List.flatMap_nil, List.toFinset_nil, List.not_mem_nil, false_and, exists_false,
      Set.setOf_false]
    exact (sr2dm_solsAt_empty csr).symm
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ih1, ih2⟩ := ih hl.2 (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      (fun x hx y hy => hd x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    obtain ⟨ha1, ha2⟩ := hf a List.mem_cons_self
    have hdis : Disjoint (P a) {p | ∃ x ∈ l, p ∈ P x} := by
      rw [Set.disjoint_left]
      rintro p hp ⟨x, hx, hpx⟩
      have hne : a ≠ x := fun e => hl.1 (e ▸ hx)
      exact Set.disjoint_left.1 (hd a List.mem_cons_self x (List.mem_cons_of_mem _ hx) hne) hp hpx
    have hset : {p | ∃ x ∈ a :: l, p ∈ P x} = P a ∪ {p | ∃ x ∈ l, p ∈ P x} := by
      ext p; simp
    rw [List.flatMap_cons, hset, sr2bdSolsAt_union, List.toFinset_append, ha2, ih2]
    refine ⟨List.Nodup.append ha1 ih1 ?_, rfl⟩
    intro s hs1 hs2
    have h1 : s ∈ (f a).toFinset := List.mem_toFinset.2 hs1
    have h2 : s ∈ (l.flatMap f).toFinset := List.mem_toFinset.2 hs2
    rw [ha2] at h1; rw [ih2] at h2
    exact Finset.disjoint_left.1 (sr2bdSolsAt_disjoint csr hdis) h1 h2

theorem sr2dm_key_inj {w a b c d : ℕ} (hb : b < 2 ^ w) (hd : d < 2 ^ w)
    (h : a * 2 ^ w + b = c * 2 ^ w + d) : a = c ∧ b = d := by
  have hp : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1 : (a * 2 ^ w + b) / 2 ^ w = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hb, Nat.zero_add]
  have h2 : (c * 2 ^ w + d) / 2 ^ w = c := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hd, Nat.zero_add]
  have hac : a = c := by rw [← h1, ← h2, h]
  subst hac
  exact ⟨rfl, by omega⟩

section Read

variable (csr : SrListCsr inst μ0) (G : Sr2bd2Grp numR nB nG eb) (hG : 0 < nG)
  (ξ : Fin nB → ZMod (2 ^ w)) (reg : Finset ℕ) (gl : List (SrSol nG numI numJ w))

/-- The chains of group `g`: chain `a` lists, without repetition, exactly the group solutions of
group `g` with key `a`. -/
def Sr2dmChainsOk (g : ℕ) (C : ℕ → List ℕ) : Prop :=
  ∀ a, (C a).Nodup ∧ ∀ t, t ∈ C a ↔ ∃ h : t < gl.length, (gl[t]).v.val = g ∧
    (gl[t]).i.val * 2 ^ w + (gl[t]).d.val = a

/-- **A read emits its solutions.** -/
theorem sr2dm_rd_sols (hgl : gl.Nodup)
    (hsols : gl.toFinset = srListSols (sr2bd2GInst inst csr G hG ξ reg)) (k : Fin nB)
    {C : ℕ → List ℕ} (hC : Sr2dmChainsOk gl (G.gidx k.val) C) {p : ℕ}
    (hp : Sr2bdAtRow csr p (G.rows k)) :
    (sr2dmRd csr (G.rows k) (ξ k) reg C (sr2dmJOpt gl) p).Nodup ∧
      (sr2dmRd csr (G.rows k) (ξ k) reg C (sr2dmJOpt gl) p).toFinset =
        sr2bdSolsAt csr {q | q = p ∧ q ∈ reg} := by
  classical
  by_cases hpr : p ∈ reg
  swap
  · have : {q | q = p ∧ q ∈ reg} = (∅ : Set ℕ) := by
      ext q; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl; exact hpr
    simp only [sr2dmRd, if_neg hpr, this, sr2dm_solsAt_empty]
    exact ⟨List.nodup_nil, rfl⟩
  set r := G.rows k with hr
  set a := sr2dmKey csr (ξ k) p with ha
  have hrd : sr2dmRd csr r (ξ k) reg C (sr2dmJOpt gl) p =
      (C a).flatMap (sr2dmEmP csr r (sr2dmJOpt gl) p) := by
    simp only [sr2dmRd, if_pos hpr]; rfl
  rw [hrd]
  obtain ⟨hCn, hCm⟩ := hC a
  -- the group solutions of the chain
  have hmem : ∀ t ∈ C a, ∃ h : t < gl.length, (gl[t]).v.val = G.gidx k.val ∧
      (gl[t]).i = csr.eI p ∧ (gl[t]).d = csr.eD p - ξ k := by
    intro t ht
    obtain ⟨h, h1, h2⟩ := (hCm t).1 ht
    refine ⟨h, h1, ?_⟩
    have := sr2dm_key_inj (ZMod.val_lt _) (ZMod.val_lt _) (h2.trans ha)
    exact ⟨Fin.ext this.1, ZMod.val_injective _ this.2⟩
  have hsol : ∀ t (h : t < gl.length), gl[t] ∈ srListSols (sr2bd2GInst inst csr G hG ξ reg) := by
    intro t h; rw [← hsols]; exact List.mem_toFinset.2 (List.getElem_mem h)
  have hemP : ∀ t (h : t < gl.length), sr2dmEmP csr r (sr2dmJOpt gl) p t =
      sr2dmEm inst r (csr.eI p) (csr.eD p) (gl[t]).j := by
    intro t h
    simp [sr2dmEmP, sr2dmJOpt, List.getElem?_eq_getElem h]
  -- distinct chain entries have distinct names
  have hjinj : ∀ t ∈ C a, ∀ t' ∈ C a, (gl[t]?).map SrSol.j = (gl[t']?).map SrSol.j → t = t' := by
    intro t ht t' ht' hj
    obtain ⟨h, hv, hi, hd⟩ := hmem t ht
    obtain ⟨h', hv', hi', hd'⟩ := hmem t' ht'
    rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem h'] at hj
    simp only [Option.map_some, Option.some.injEq] at hj
    have hl := sr2bdGroupInst_sol_l (hsol t h)
    have hl' := sr2bdGroupInst_sol_l (hsol t' h')
    have heq : gl[t] = gl[t'] := by
      ext
      · exact hv.trans hv'.symm
      · rw [hi, hi']
      · rw [hd, hd']
      · rw [hj]
      · change (gl[t]).l = (gl[t']).l
        rw [hl, hl', hi, hi', hd, hd', hj]
    exact (List.Nodup.getElem_inj_iff hgl).1 heq
  refine ⟨?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun t ht => ?_, hCn.pairwise_of_forall_ne fun t ht t' ht' hne => ?_⟩
    · obtain ⟨h, -⟩ := hmem t ht
      rw [hemP t h]; unfold sr2dmEm; split_ifs
      · exact List.nodup_singleton _
      · exact List.nodup_nil
    · obtain ⟨h, -⟩ := hmem t ht
      obtain ⟨h', -⟩ := hmem t' ht'
      rw [Function.onFun, hemP t h, hemP t' h']
      unfold sr2dmEm
      split_ifs with h1 h2 h2
      · intro x hx1 hx2
        rw [List.mem_singleton] at hx1 hx2
        have hm := congrArg SrSol.j (hx1.symm.trans hx2)
        simp only at hm
        apply hne
        apply hjinj t ht t' ht'
        rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem h']; simp only [Option.map_some, hm]
      all_goals simp
  · ext s
    rw [List.mem_toFinset, List.mem_flatMap, sr2bd_mem_solsAt]
    constructor
    · rintro ⟨t, ht, hs⟩
      obtain ⟨h, -⟩ := hmem t ht
      rw [hemP t h] at hs
      unfold sr2dmEm at hs
      split_ifs at hs with hl
      · rw [List.mem_singleton] at hs
        subst hs
        exact ⟨sr2bd_probe_sound (csr.he_sound r p hp.1 hp.2) hl, p, ⟨rfl, hpr⟩, hp, rfl, rfl⟩
      · simp at hs
    · rintro ⟨hs, q, ⟨rfl, -⟩, hq, hqi, hqd⟩
      have hsv : s.v = r := sr2bd2_atRow_unique csr hq hp
      have hB : G.inB s.v = true := by rw [hsv]; exact G.inB_rows k
      have hregs : s.d ∈ sr2bd2RegF csr reg s.v s.i :=
        (sr2bd2_mem_regF csr reg s.v s.i s.d).2 ⟨q, hpr, hq, hqi, hqd⟩
      have hgs := sr2bdGroupInst_complete (gof := G.gof hG) (ξ := G.xi ξ) hs hB hregs
      change _ ∈ srListSols (sr2bd2GInst inst csr G hG ξ reg) at hgs
      rw [← hsols, List.mem_toFinset, List.mem_iff_getElem] at hgs
      obtain ⟨t, h, hgt⟩ := hgs
      have hxi : G.xi ξ s.v = ξ k := by rw [hsv]; exact G.xi_rows ξ k
      refine ⟨t, (hCm t).2 ⟨h, ?_, ?_⟩, ?_⟩
      · rw [hgt]; simp only; rw [hsv]; exact G.gof_rows hG k
      · rw [hgt, ha, sr2dmKey]; simp only; rw [hxi, hqi, hqd]
      · rw [hemP t h, hgt]
        simp only
        rw [mem_srListSols] at hs
        obtain ⟨-, hl, hsum⟩ := hs
        have hl' : inst.T (csr.eI q) s.j - csr.eD q = s.l := by
          rw [hqi, hqd, ← hsum]; ring
        unfold sr2dmEm
        rw [if_pos (by rw [hl', ← hsv]; exact hl), List.mem_singleton]
        ext <;> simp [hsv, hqi, hqd]
        rw [← hsum]; ring

/-- **A row emits the solutions at its registered reads.** -/
theorem sr2dm_row_sols (hgl : gl.Nodup)
    (hsols : gl.toFinset = srListSols (sr2bd2GInst inst csr G hG ξ reg)) (k : Fin nB)
    {C : ℕ → List ℕ} (hC : Sr2dmChainsOk gl (G.gidx k.val) C) :
    (sr2dmRowL csr (G.rows k) (ξ k) reg C (sr2dmJOpt gl) (csr.eOff (G.rows k).val)
      (csr.eOff ((G.rows k).val + 1) - csr.eOff (G.rows k).val)).Nodup ∧
    (sr2dmRowL csr (G.rows k) (ξ k) reg C (sr2dmJOpt gl) (csr.eOff (G.rows k).val)
      (csr.eOff ((G.rows k).val + 1) - csr.eOff (G.rows k).val)).toFinset =
      sr2bdSolsAt csr {p | p ∈ reg ∧ Sr2bdAtRow csr p (G.rows k)} := by
  have hmono := csr.heOff_mono (G.rows k).val (G.rows k).2
  have h := sr2dm_fm_sols csr (List.range (csr.eOff ((G.rows k).val + 1) - csr.eOff (G.rows k).val))
    List.nodup_range (fun u => sr2dmRd csr (G.rows k) (ξ k) reg C (sr2dmJOpt gl) (csr.eOff (G.rows k).val + u))
    (fun u => {q | q = csr.eOff (G.rows k).val + u ∧ q ∈ reg})
    (fun u hu => sr2dm_rd_sols csr G hG ξ reg gl hgl hsols k hC
      (by rw [List.mem_range] at hu; exact ⟨by omega, by omega⟩))
    (fun u _ u' _ hne => by
      rw [Set.disjoint_left]; rintro q ⟨rfl, -⟩ ⟨h, -⟩; omega)
  have hset : {p | ∃ x ∈ List.range (csr.eOff ((G.rows k).val + 1) - csr.eOff (G.rows k).val),
      p ∈ {q | q = csr.eOff (G.rows k).val + x ∧ q ∈ reg}} = {p | p ∈ reg ∧ Sr2bdAtRow csr p (G.rows k)} := by
    ext p
    simp only [List.mem_range, Set.mem_setOf_eq, Sr2bdAtRow]
    constructor
    · rintro ⟨x, hx, rfl, hp⟩; exact ⟨hp, by omega, by omega⟩
    · rintro ⟨hp, h1, h2⟩; exact ⟨p - csr.eOff (G.rows k).val, by omega, by omega, hp⟩
  rw [hset] at h
  exact h

/-- **A group emits the solutions at the registered reads of its rows.** -/
theorem sr2dm_grp_sols (hgl : gl.Nodup)
    (hsols : gl.toFinset = srListSols (sr2bd2GInst inst csr G hG ξ reg)) {g : ℕ} (hg : g < nG)
    {C : ℕ → List ℕ} (hC : Sr2dmChainsOk gl g C) :
    (sr2dmGrpL csr G ξ reg C (sr2dmJOpt gl) g).Nodup ∧
    (sr2dmGrpL csr G ξ reg C (sr2dmJOpt gl) g).toFinset =
      sr2bdSolsAt csr {p | p ∈ reg ∧ ∃ k : Fin nB, G.gidx k.val = g ∧
        Sr2bdAtRow csr p (G.rows k)} := by
  have hgm := G.goff_mono g hg
  have hgend : G.goff (g + 1) ≤ nB := by
    have := G.goff_mono' (a := g + 1) (b := nG) (by omega) le_rfl
    rwa [G.goff_end] at this
  have h := sr2dm_fm_sols csr (List.range (G.goff (g + 1) - G.goff g)) List.nodup_range
    (fun u => sr2dmKRow csr G ξ reg C (sr2dmJOpt gl) (G.goff g + u))
    (fun u => {p | p ∈ reg ∧ ∃ h : G.goff g + u < nB,
      Sr2bdAtRow csr p (G.rows ⟨G.goff g + u, h⟩)})
    (fun u hu => by
      rw [List.mem_range] at hu
      have hk : G.goff g + u < nB := by omega
      have hgi : G.gidx (G.goff g + u) = g := G.gidx_eq hg (by omega) (by omega)
      have h1 := sr2dm_row_sols csr G hG ξ reg gl hgl hsols ⟨G.goff g + u, hk⟩
        (C := C) (by simp only; rw [hgi]; exact hC)
      have hset : {p | p ∈ reg ∧ ∃ h : G.goff g + u < nB,
          Sr2bdAtRow csr p (G.rows ⟨G.goff g + u, h⟩)} =
          {p | p ∈ reg ∧ Sr2bdAtRow csr p (G.rows ⟨G.goff g + u, hk⟩)} := by
        ext p; simp only [Set.mem_setOf_eq]
        exact ⟨fun ⟨a, _, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, hk, b⟩⟩
      simp only [sr2dmKRow, dif_pos hk]
      rw [hset]; exact h1)
    (fun u _ u' _ hne => by
      rw [Set.disjoint_left]
      rintro p ⟨-, h1, hp1⟩ ⟨-, h2, hp2⟩
      have := G.rows_inj (sr2bd2_atRow_unique csr hp1 hp2)
      simp only [Fin.mk.injEq] at this
      omega)
  have hset : {p | ∃ x ∈ List.range (G.goff (g + 1) - G.goff g), p ∈ {p | p ∈ reg ∧
      ∃ h : G.goff g + x < nB, Sr2bdAtRow csr p (G.rows ⟨G.goff g + x, h⟩)}} =
      {p | p ∈ reg ∧ ∃ k : Fin nB, G.gidx k.val = g ∧ Sr2bdAtRow csr p (G.rows k)} := by
    ext p
    simp only [List.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, hx, hp, hk, hpk⟩
      exact ⟨hp, ⟨G.goff g + x, hk⟩, G.gidx_eq (k := G.goff g + x) hg (by omega) (by omega), hpk⟩
    · rintro ⟨hp, k, hkg, hpk⟩
      have hs := G.gidx_spec k.2
      rw [hkg] at hs
      refine ⟨k.val - G.goff g, by omega, hp, by omega, ?_⟩
      have : (⟨G.goff g + (k.val - G.goff g), by omega⟩ : Fin nB) = k := Fin.ext (by simp; omega)
      rw [this]; exact hpk
  rw [hset] at h
  exact h

/-- **All groups emit the solutions at the registered reads.** -/
theorem sr2dm_all_sols (hgl : gl.Nodup)
    (hsols : gl.toFinset = srListSols (sr2bd2GInst inst csr G hG ξ reg))
    (hreg : ↑reg ⊆ G.pos csr) (C : ℕ → ℕ → List ℕ)
    (hC : ∀ g < nG, Sr2dmChainsOk gl g (C g)) :
    ((List.range nG).flatMap fun g => sr2dmGrpL csr G ξ reg (C g) (sr2dmJOpt gl) g).Nodup ∧
    ((List.range nG).flatMap fun g => sr2dmGrpL csr G ξ reg (C g) (sr2dmJOpt gl) g).toFinset =
      sr2bdSolsAt csr ↑reg := by
  have h := sr2dm_fm_sols csr (List.range nG) List.nodup_range
    (fun g => sr2dmGrpL csr G ξ reg (C g) (sr2dmJOpt gl) g)
    (fun g => {p | p ∈ reg ∧ ∃ k : Fin nB, G.gidx k.val = g ∧ Sr2bdAtRow csr p (G.rows k)})
    (fun g hg => sr2dm_grp_sols csr G hG ξ reg gl hgl hsols (List.mem_range.1 hg)
      (hC g (List.mem_range.1 hg)))
    (fun g _ g' _ hne => by
      rw [Set.disjoint_left]
      rintro p ⟨-, k, hk, hp1⟩ ⟨-, k', hk', hp2⟩
      have := G.rows_inj (sr2bd2_atRow_unique csr hp1 hp2)
      subst this
      exact hne (hk.symm.trans hk'))
  have hset : {p | ∃ x ∈ List.range nG, p ∈ {p | p ∈ reg ∧ ∃ k : Fin nB, G.gidx k.val = x ∧
      Sr2bdAtRow csr p (G.rows k)}} = (↑reg : Set ℕ) := by
    ext p
    simp only [List.mem_range, Set.mem_setOf_eq, Finset.mem_coe]
    constructor
    · rintro ⟨x, -, hp, -⟩; exact hp
    · intro hp
      obtain ⟨k, hk⟩ := hreg hp
      exact ⟨G.gidx k.val, (G.gidx_spec k.2).1, hp, k, rfl, hk⟩
  rw [hset] at h
  exact h

/-- Two group solutions of the list that agree on `(v, i, d, j)` are the same entry. -/
theorem sr2dm_gl_inj (hgl : gl.Nodup)
    (hsols : gl.toFinset = srListSols (sr2bd2GInst inst csr G hG ξ reg)) {t t' : ℕ}
    (h : t < gl.length) (h' : t' < gl.length) (hv : (gl[t]).v = (gl[t']).v)
    (hi : (gl[t]).i = (gl[t']).i) (hd : (gl[t]).d = (gl[t']).d) (hj : (gl[t]).j = (gl[t']).j) :
    t = t' := by
  have hsol : ∀ t (h : t < gl.length), gl[t] ∈ srListSols (sr2bd2GInst inst csr G hG ξ reg) := by
    intro t h; rw [← hsols]; exact List.mem_toFinset.2 (List.getElem_mem h)
  have hl := sr2bdGroupInst_sol_l (hsol t h)
  have hl' := sr2bdGroupInst_sol_l (hsol t' h')
  have heq : gl[t] = gl[t'] := by
    ext
    · rw [hv]
    · rw [hi]
    · rw [hd]
    · rw [hj]
    · change (gl[t]).l = (gl[t']).l
      rw [hl, hl', hi, hd, hj]
  exact (List.Nodup.getElem_inj_iff hgl).1 heq

/-- **Chains are short**: at most the group degree bound. -/
theorem sr2dm_chain_len (hgl : gl.Nodup)
    (hsols : gl.toFinset = srListSols (sr2bd2GInst inst csr G hG ξ reg)) {Kc : ℕ}
    (hdeg : ∀ g i d, d ∈ (sr2bd2GInst inst csr G hG ξ reg).E g i →
      sr2stDeg (sr2bd2GInst inst csr G hG ξ reg) g i d ≤ Kc)
    {g : ℕ} {C : ℕ → List ℕ} (hC : Sr2dmChainsOk gl g C) (a : ℕ) : (C a).length ≤ Kc := by
  classical
  obtain ⟨hCn, hCm⟩ := hC a
  rcases hC0 : C a with _ | ⟨t0, L⟩
  · simp
  have ht0 : t0 ∈ C a := by rw [hC0]; exact List.mem_cons_self
  obtain ⟨h0, hv0, hk0⟩ := (hCm t0).1 ht0
  have hsol : ∀ t (h : t < gl.length), gl[t] ∈ srListSols (sr2bd2GInst inst csr G hG ξ reg) := by
    intro t h; rw [← hsols]; exact List.mem_toFinset.2 (List.getElem_mem h)
  have hs0 := hsol t0 h0
  rw [mem_srListSols] at hs0
  set s0 := gl[t0] with hs0d
  have hsame : ∀ t ∈ C a, ∃ h : t < gl.length, (gl[t]).v = s0.v ∧ (gl[t]).i = s0.i ∧
      (gl[t]).d = s0.d := by
    intro t ht
    obtain ⟨h, hv, hk⟩ := (hCm t).1 ht
    have := sr2dm_key_inj (ZMod.val_lt _) (ZMod.val_lt _) (hk.trans hk0.symm)
    exact ⟨h, Fin.ext (hv.trans hv0.symm), Fin.ext this.1, ZMod.val_injective _ this.2⟩
  set jf : ℕ → Fin numJ := fun t => if h : t < gl.length then (gl[t]).j else s0.j with hjf
  have hinj : ∀ t ∈ C a, ∀ t' ∈ C a, jf t = jf t' → t = t' := by
    intro t ht t' ht' hj
    obtain ⟨h, hv, hi, hd⟩ := hsame t ht
    obtain ⟨h', hv', hi', hd'⟩ := hsame t' ht'
    simp only [hjf, dif_pos h, dif_pos h'] at hj
    exact sr2dm_gl_inj csr G hG ξ reg gl hgl hsols h h' (hv.trans hv'.symm) (hi.trans hi'.symm)
      (hd.trans hd'.symm) hj
  have hcard : (C a).length = ((C a).toFinset.image jf).card := by
    rw [Finset.card_image_of_injOn (fun t ht t' ht' e => hinj t (List.mem_toFinset.1 ht) t'
      (List.mem_toFinset.1 ht') e), List.toFinset_card_of_nodup hCn]
  have hsub : (C a).toFinset.image jf ⊆ Finset.univ.filter fun j : Fin numJ =>
      (sr2bd2GInst inst csr G hG ξ reg).T s0.i j - s0.d ∈
        (sr2bd2GInst inst csr G hG ξ reg).L s0.v j := by
    intro j hj
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hj
    have ht' := List.mem_toFinset.1 ht
    obtain ⟨h, hv, hi, hd⟩ := hsame t ht'
    have hst := hsol t h
    have hl := sr2bdGroupInst_sol_l hst
    rw [mem_srListSols] at hst
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hjf, dif_pos h]
    rw [← hi, ← hd, ← hv]
    change inst.T _ _ - _ ∈ _
    rw [← hl]; exact hst.2.1
  rw [← hC0, hcard]
  exact (Finset.card_le_card hsub).trans (hdeg s0.v s0.i s0.d hs0.1)

end Read

section Time

variable (csr : SrListCsr inst μ0) (G : Sr2bd2Grp numR nB nG eb)
  (ξ : Fin nB → ZMod (2 ^ w)) (reg : Finset ℕ)

open Classical in
/-- Time of a row, bounded by its length and its registered reads. -/
theorem sr2dm_rowT_le {Kc : ℕ} (C : ℕ → List ℕ) (hlen : ∀ a, (C a).length ≤ Kc)
    (ξk : ZMod (2 ^ w)) (r : Fin numR) :
    sr2dmRowT csr ξk reg C (csr.eOff r.val) (csr.eOff (r.val + 1) - csr.eOff r.val) ≤
      140 * (csr.eOff (r.val + 1) - csr.eOff r.val) + 10 +
        Kc * (50 * w + 330) * (reg.filter fun p => Sr2bdAtRow csr p r).card := by
  classical
  set n := csr.eOff (r.val + 1) - csr.eOff r.val with hn
  set A := Kc * (50 * w + 330) with hA
  have hrd : ∀ u, sr2dmRdT csr ξk reg C (csr.eOff r.val + u) + 10 ≤
      140 + (if csr.eOff r.val + u ∈ reg then A else 0) := by
    intro u
    unfold sr2dmRdT sr2dmWalkT sr2dmTryT
    split_ifs with h
    · have := Nat.mul_le_mul_right (50 * w + 300 + 30) (hlen (sr2dmKey csr ξk (csr.eOff r.val + u)))
      rw [hA]; ring_nf; ring_nf at this; omega
    · omega
  unfold sr2dmRowT
  have h1 := Finset.sum_le_sum fun u (_ : u ∈ Finset.range n) => hrd u
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Finset.sum_ite, Finset.sum_const_zero, Nat.add_zero] at h1
  have hc : ((Finset.range n).filter fun u => csr.eOff r.val + u ∈ reg).card ≤
      (reg.filter fun p => Sr2bdAtRow csr p r).card := by
    refine Finset.card_le_card_of_injOn (fun u => csr.eOff r.val + u) (fun u hu => ?_)
      (fun u _ u' _ e => by simpa using e)
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨hu.2, ?_⟩
    show csr.eOff r.val ≤ csr.eOff r.val + u ∧ csr.eOff r.val + u < csr.eOff (r.val + 1)
    omega
  have := Nat.mul_le_mul_right A hc
  have hs : ∑ u ∈ Finset.range n, (sr2dmRdT csr ξk reg C (csr.eOff r.val + u) + 10) =
      ∑ u ∈ Finset.range n, sr2dmRdT csr ξk reg C (csr.eOff r.val + u) + n * 10 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hcomm : A * (reg.filter fun p => Sr2bdAtRow csr p r).card =
      (reg.filter fun p => Sr2bdAtRow csr p r).card * A := Nat.mul_comm _ _
  omega

open Classical in
/-- The rows of the batch, their lengths and registered reads. -/
theorem sr2dm_batch_sums :
    (∑ k : Fin nB, (csr.eOff ((G.rows k).val + 1) - csr.eOff (G.rows k).val) ≤
      csr.eOff numR) ∧
    ∑ k : Fin nB, (reg.filter fun p => Sr2bdAtRow csr p (G.rows k)).card ≤ reg.card := by
  classical
  constructor
  · rw [← sr2bd2_sum_rowlen csr,
      ← Finset.sum_image (f := fun v : Fin numR => csr.eOff (v.val + 1) - csr.eOff v.val)
        (fun a _ b _ h => G.rows_inj h)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · rw [← Finset.card_biUnion]
    · exact Finset.card_le_card fun p hp => by
        obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.1 hp
        exact (Finset.mem_filter.1 hk).1
    · intro k _ k' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp hp'
      exact hne (G.rows_inj (sr2bd2_atRow_unique csr (Finset.mem_filter.1 hp).2
        (Finset.mem_filter.1 hp').2))

/-- **Time of all groups.** -/
theorem sr2dm_time_le {Kc : ℕ} (C : ℕ → ℕ → List ℕ) (hlen : ∀ g < nG, ∀ a, (C g a).length ≤ Kc) :
    ∑ g ∈ Finset.range nG, ∑ u ∈ Finset.range (G.goff (g + 1) - G.goff g),
      (sr2dmKRowT csr G ξ reg (C g) (G.goff g + u) + 100) ≤
      140 * csr.eOff numR + 110 * nB + Kc * (50 * w + 330) * reg.card := by
  classical
  set f : ℕ → ℕ := fun k => if h : k < nB then
    140 * (csr.eOff ((G.rows ⟨k, h⟩).val + 1) - csr.eOff (G.rows ⟨k, h⟩).val) + 110 +
      Kc * (50 * w + 330) * (reg.filter fun p => Sr2bdAtRow csr p (G.rows ⟨k, h⟩)).card else 0 with hf
  have hstep : ∀ g < nG, ∑ u ∈ Finset.range (G.goff (g + 1) - G.goff g),
      (sr2dmKRowT csr G ξ reg (C g) (G.goff g + u) + 100) ≤
      ∑ k ∈ Finset.Ico (G.goff g) (G.goff (g + 1)), f k := by
    intro g hg
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [Finset.mem_range] at hu
    have hgend : G.goff (g + 1) ≤ nB := by
      have := G.goff_mono' (a := g + 1) (b := nG) (by omega) le_rfl
      rwa [G.goff_end] at this
    have hk : G.goff g + u < nB := by omega
    simp only [sr2dmKRowT, hf, dif_pos hk]
    have := sr2dm_rowT_le csr reg (C g) (hlen g hg) (ξ ⟨G.goff g + u, hk⟩) (G.rows ⟨_, hk⟩)
    omega
  have h2 : ∀ n ≤ nG, ∑ k ∈ Finset.range (G.goff n), f k =
      ∑ g ∈ Finset.range n, ∑ k ∈ Finset.Ico (G.goff g) (G.goff (g + 1)), f k := by
    intro n hn
    induction n with
    | zero => simp [G.goff_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih (by omega), Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.sum_Ico_consecutive _ (Nat.zero_le _) (G.goff_mono n (by omega))]
  have h3 : ∑ k ∈ Finset.range nB, f k =
      140 * ∑ k : Fin nB, (csr.eOff ((G.rows k).val + 1) - csr.eOff (G.rows k).val) + 110 * nB +
        Kc * (50 * w + 330) * ∑ k : Fin nB, (reg.filter fun p => Sr2bdAtRow csr p (G.rows k)).card := by
    rw [← Fin.sum_univ_eq_sum_range f nB, Finset.mul_sum, Finset.mul_sum]
    rw [show 110 * nB = ∑ _k : Fin nB, 110 by simp [Nat.mul_comm]]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hf, dif_pos k.2]
  obtain ⟨hs1, hs2⟩ := sr2dm_batch_sums csr G reg
  calc _ ≤ ∑ g ∈ Finset.range nG, ∑ k ∈ Finset.Ico (G.goff g) (G.goff (g + 1)), f k :=
        Finset.sum_le_sum fun g hg => hstep g (Finset.mem_range.1 hg)
    _ = ∑ k ∈ Finset.range nB, f k := by rw [← h2 nG le_rfl, G.goff_end]
    _ ≤ _ := by
        rw [h3]
        have := Nat.mul_le_mul_left (Kc * (50 * w + 330)) hs2
        omega

end Time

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
# Shared-rows 2.8532298, S1b-2c de-merge: the main procedure (`ModSr2BandRound2DemMain`)

Layout from `S = SCRATCH`: `IDX = S+5` (`nS`), `SRT = IDX+nS` (`nS`), `CNT = SRT+nS` (`nG+1`),
`NXT = CNT+nG+1` (`nS`), `RG2 = NXT+nS` (`E`), `HEAD = RG2+E` (`numI·2^w`), `POW = HEAD+numI·2^w`
(`w`). Steps: `IDX[t] := t`; count-sort the solutions by group into `SRT` (bucket starts in
`CNT`); the table `POW[b] = 2^b`; zero `HEAD`; the loop over the groups; the flags.
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-! ## Buckets from the sort -/

section Bucket

/-- The item placed at `q` by the sort. -/
noncomputable def sr2dmInv (kf : ℕ → ℕ) (N q : ℕ) : ℕ := by
  classical
  exact if h : ∃ j < N, sortPos kf N j = q then Classical.choose h else 0

theorem sr2dmInv_spec (kf : ℕ → ℕ) {N q : ℕ} (hq : q < N) :
    sr2dmInv kf N q < N ∧ sortPos kf N (sr2dmInv kf N q) = q := by
  have h := exists_sortPos_eq (N := N) kf hq
  unfold sr2dmInv; rw [dif_pos h]
  exact Classical.choose_spec h

/-- The bucket of key `g`. -/
noncomputable def sr2dmBk (kf : ℕ → ℕ) (N g : ℕ) : List ℕ :=
  (List.range (cntLt kf (g + 1) N - cntLt kf g N)).map fun u => sr2dmInv kf N (cntLt kf g N + u)

theorem sr2dm_cnt_le (kf : ℕ → ℕ) (N g : ℕ) : cntLt kf g N ≤ cntLt kf (g + 1) N :=
  cntLt_mono_left kf (Nat.le_succ g) N

theorem sr2dm_sortPos_ge (kf : ℕ → ℕ) (N j : ℕ) : cntLt kf (kf j) N ≤ sortPos kf N j := by
  unfold sortPos; omega

theorem sr2dmBk_mem (kf : ℕ → ℕ) (N g t : ℕ) : t ∈ sr2dmBk kf N g ↔ t < N ∧ kf t = g := by
  have hle := sr2dm_cnt_le kf N g
  have hN : cntLt kf (g + 1) N ≤ N := cntLt_le ..
  unfold sr2dmBk
  rw [List.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [List.mem_range] at hu
    obtain ⟨h1, h2⟩ := sr2dmInv_spec kf (N := N) (q := cntLt kf g N + u) (by omega)
    refine ⟨h1, ?_⟩
    set t := sr2dmInv kf N (cntLt kf g N + u)
    have hlt := sortPos_lt_cntLt_succ (kf := kf) h1
    have hge := sr2dm_sortPos_ge kf N t
    rcases lt_trichotomy (kf t) g with h | h | h
    · have := cntLt_mono_left (kf := kf) (show kf t + 1 ≤ g by omega) N; omega
    · exact h
    · have := cntLt_mono_left (kf := kf) (show g + 1 ≤ kf t by omega) N; omega
  · rintro ⟨ht, rfl⟩
    have hlt := sortPos_lt_cntLt_succ (kf := kf) ht
    have hge := sr2dm_sortPos_ge kf N t
    refine ⟨sortPos kf N t - cntLt kf (kf t) N, List.mem_range.2 (by omega), ?_⟩
    rw [show cntLt kf (kf t) N + (sortPos kf N t - cntLt kf (kf t) N) = sortPos kf N t by omega]
    have hs := sr2dmInv_spec kf (q := sortPos kf N t) (sortPos_lt kf ht)
    exact eq_of_sortPos_eq (kf := kf) hs.1 ht hs.2

theorem sr2dmBk_nodup (kf : ℕ → ℕ) (N g : ℕ) : (sr2dmBk kf N g).Nodup := by
  have hN : cntLt kf (g + 1) N ≤ N := cntLt_le ..
  unfold sr2dmBk
  refine List.Nodup.map_on (fun u hu u' hu' e => ?_) List.nodup_range
  rw [List.mem_range] at hu hu'
  have h1 := sr2dmInv_spec kf (N := N) (q := cntLt kf g N + u) (by omega)
  have h2 := sr2dmInv_spec kf (N := N) (q := cntLt kf g N + u') (by omega)
  rw [e] at h1
  omega

theorem sr2dmBk_length (kf : ℕ → ℕ) (N g : ℕ) :
    (sr2dmBk kf N g).length = cntLt kf (g + 1) N - cntLt kf g N := by
  simp [sr2dmBk]

theorem sr2dmBk_get (kf : ℕ → ℕ) (N g u : ℕ) (hu : u < (sr2dmBk kf N g).length) :
    (sr2dmBk kf N g)[u] = sr2dmInv kf N (cntLt kf g N + u) := by
  simp [sr2dmBk]

theorem sr2dmBk_sum (kf : ℕ → ℕ) (N n : ℕ) :
    ∑ g ∈ Finset.range n, (sr2dmBk kf N g).length = cntLt kf n N := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, sr2dmBk_length]
    have := sr2dm_cnt_le kf N n; omega

end Bucket

/-! ## The words of a solution list -/

theorem sr2dm_seg_sol {nG numI numJ w : ℕ} {μ : ℕ → ℤ} {a : ℕ} {gl : List (SrSol nG numI numJ w)}
    (hs : Seg μ a (gl.flatMap srSolWords)) {t : ℕ} (ht : t < gl.length) :
    μ (a + 5 * t) = ((gl[t]).v.val : ℤ) ∧ μ (a + 5 * t + 1) = ((gl[t]).i.val : ℤ) ∧
      μ (a + 5 * t + 2) = ((gl[t]).d.val : ℤ) ∧ μ (a + 5 * t + 3) = ((gl[t]).j.val : ℤ) := by
  induction gl generalizing a t with
  | nil => simp at ht
  | cons s gl ih =>
    rw [List.flatMap_cons, seg_append, srSolWords_length] at hs
    rcases t with _ | t
    · have h := hs.1
      refine ⟨by simpa [srSolWords] using h 0 (by simp [srSolWords]),
        by simpa [srSolWords] using h 1 (by simp [srSolWords]),
        by simpa [srSolWords] using h 2 (by simp [srSolWords]),
        by simpa [srSolWords] using h 3 (by simp [srSolWords])⟩
    · have := ih hs.2 (t := t) (by simpa using ht)
      simp only [List.getElem_cons_succ]
      rw [show a + 5 * (t + 1) = a + 5 + 5 * t by ring]
      exact this

/-! ## The main procedure -/

/-- Args `[numR, numI, numJ, Q, TT, EOFF, EI, ED, LOFF, LVAL, nB, nG, ROWS, GOFF, XI, REG, SOLS, nS,
FLAG, OUT, S]`; locals `21 IDX, 22 SRT, 23 CNT, 24 NXT, 25 RG2, 26 HEAD, 27 POW, 28 K, 29 _, 30 c,
31 E`. -/
def sr2dmMainBody : Stmt :=
  .set 31 (M (v 5 +' v 0)) ;;
  .set 21 (v 20 +' k 5) ;;
  .set 22 (v 21 +' v 17) ;;
  .set 23 (v 22 +' v 17) ;;
  .set 24 (v 23 +' v 11 +' k 1) ;;
  .set 25 (v 24 +' v 17) ;;
  .set 26 (v 25 +' v 31) ;;
  .set 27 (v 26 +' v 1 *' v 3) ;;
  .call 11 [v 21, v 17, k 1] 29 ;;
  .call 7 [v 17, v 21, v 22, v 16, k 5, k 0, v 11, v 23] 29 ;;
  .call 8 [v 27, v 3] 28 ;;
  .call 11 [v 26, v 1 *' v 3, k 0] 29 ;;
  .call 1 [v 11, v 23, v 22, v 16, v 26, v 24, v 3, v 13, v 12, v 14, v 5, v 15, v 6, v 7, v 4,
    v 2, v 8, v 9, v 27, v 28, v 19] 30 ;;
  .call 12 [v 31, v 15, v 25, v 18] 29 ;;
  .set 0 (v 30)

/-- The procedures. -/
def sr2dmProg : Program :=
  [sr2dmMainBody, sr2dmLoopBody 2, sr2dmGrpBody 9 10 3, sr2dmRowBody 4, sr2dmWalkBody 5,
    sr2dmTryBody 6, srBinSearchBody, countSortBody, sr2dmPowBody, sr2dmInsBody, sr2dmClrBody,
    sr2dmFillBody, sr2dmFlagBody]

/-- Group of solution `t`. -/
def sr2dmKf {nG numI numJ w : ℕ} (gl : List (SrSol nG numI numJ w)) (t : ℕ) : ℕ :=
  if h : t < gl.length then (gl[t]).v.val else 0
def sr2dmIF {nG numI numJ w : ℕ} (gl : List (SrSol nG numI numJ w)) (t : ℕ) : ℕ :=
  if h : t < gl.length then (gl[t]).i.val else 0
def sr2dmDF {nG numI numJ w : ℕ} (gl : List (SrSol nG numI numJ w)) (t : ℕ) : ℕ :=
  if h : t < gl.length then (gl[t]).d.val else 0

theorem sr2dm_chainsOk {nG numI numJ w : ℕ} (gl : List (SrSol nG numI numJ w)) (g : ℕ) :
    Sr2dmChainsOk gl g (sr2dmChF (sr2dmBk (sr2dmKf gl) gl.length) (sr2dmIF gl) (sr2dmDF gl) w g) := by
  intro a
  refine ⟨List.nodup_reverse.2 ((sr2dmBk_nodup _ _ _).filter _), fun t => ?_⟩
  simp only [sr2dmChF, List.mem_reverse, List.mem_filter, sr2dmBk_mem, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h, hk⟩, hka⟩
    simp only [sr2dmKf, sr2dmIF, sr2dmDF, dif_pos h] at hk hka
    exact ⟨h, hk, hka⟩
  · rintro ⟨h, hk, hka⟩
    simp only [sr2dmKf, sr2dmIF, sr2dmDF, dif_pos h]
    exact ⟨⟨h, hk⟩, hka⟩


/-- Time of the loop over the groups. -/
theorem sr2dm_loopT_le {numR numI numJ w nB nG eb : ℕ} {inst : SrListInst numR numI numJ w}
    {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) (G : Sr2bd2Grp numR nB nG eb)
    (ξ : Fin nB → ZMod (2 ^ w)) (reg : Finset ℕ) (kf : ℕ → ℕ) (N : ℕ) (iF dF : ℕ → ℕ) {Kc : ℕ}
    (hkf : ∀ t < N, kf t < nG)
    (hlen : ∀ g < nG, ∀ a, (sr2dmChF (sr2dmBk kf N) iF dF w g a).length ≤ Kc) :
    sr2dmLoopT csr G ξ reg (sr2dmBk kf N) iF dF ≤
      120 * N + 160 * nG + 20 + 140 * csr.eOff numR + 110 * nB +
        Kc * (50 * w + 330) * reg.card := by
  have ht := sr2dm_time_le csr G ξ reg (fun g => sr2dmChF (sr2dmBk kf N) iF dF w g) hlen
  have hsum := sr2dmBk_sum kf N nG
  rw [cntLt_of_forall_lt hkf] at hsum
  unfold sr2dmLoopT sr2dmGrpT
  have e : ∀ g ∈ Finset.range nG, 120 * (sr2dmBk kf N g).length +
      ∑ u ∈ Finset.range (G.goff (g + 1) - G.goff g),
        (sr2dmKRowT csr G ξ reg (sr2dmChF (sr2dmBk kf N) iF dF w g) (G.goff g + u) + 100) + 120 + 40
      = 120 * (sr2dmBk kf N g).length + (∑ u ∈ Finset.range (G.goff (g + 1) - G.goff g),
        (sr2dmKRowT csr G ξ reg (sr2dmChF (sr2dmBk kf N) iF dF w g) (G.goff g + u) + 100) + 160) :=
    fun g _ => by ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hsum, Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega


set_option maxHeartbeats 64000000 in
set_option maxRecDepth 40000 in
theorem sr2dmMain_meets (R : Program) (lim : Limits) (dp : ℕ) (numR numI numJ w : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (eb nB nG ROWS GOFF XI REG SOLS nS FLAG OUT SCRATCH Kc : ℕ) (G : Sr2bd2Grp numR nB nG eb)
    (hG : 0 < nG) (ξ : Fin nB → ZMod (2 ^ w)) (reg : Finset ℕ)
    (gl : List (SrSol nG numI numJ w))
    (hGM : G.Mem μ ROWS GOFF)
    (hXI : ∀ k : Fin nB, μ (XI + k.val) = ((ξ k).val : ℤ))
    (hREGc : ∀ p < csr.eOff numR, μ (REG + p) = if p ∈ reg then 1 else 0)
    (hregP : ↑reg ⊆ G.pos csr)
    (hgl : gl.Nodup) (hsols : gl.toFinset = srListSols (sr2bd2GInst inst csr G hG ξ reg))
    (hnS : nS = gl.length)
    (hseg : Seg μ SOLS (gl.flatMap srSolWords))
    (hdeg : ∀ g i d, d ∈ (sr2bd2GInst inst csr G hG ξ reg).E g i →
        sr2stDeg (sr2bd2GInst inst csr G hG ξ reg) g i d ≤ Kc)
    (hLV : ∀ p < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < 2 ^ w)
    (hlowS : ∀ a, (sr2bd2DemIn csr nB nG ROWS GOFF XI REG SOLS nS a ∨
        (FLAG ≤ a ∧ a < FLAG + csr.eOff numR)) → a < SCRATCH)
    (hOS : OUT + 5 * (sr2bdSolsAt csr ↑reg).card ≤ SCRATCH)
    (hout : ∀ a, (sr2bd2DemIn csr nB nG ROWS GOFF XI REG SOLS nS a ∨
        (FLAG ≤ a ∧ a < FLAG + csr.eOff numR)) →
        a < OUT ∨ OUT + 5 * (sr2bdSolsAt csr ↑reg).card ≤ a)
    (hsp : SCRATCH + 10 * (1 + nG + nS + numI * 2 ^ w + csr.eOff numR) ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hWd : ((1 * ((1 + numI) * (1 + numJ) * 2 ^ w)) : ℕ) ≤ lim.word)
    (hd : dp + 8 ≤ lim.depth) :
    Meets lim (sr2dmProg ++ R) 0 dp
      ([(numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++ sr2stCsrArgs csr ++
        [(nB : ℤ), (nG : ℤ), (ROWS : ℤ), (GOFF : ℤ), (XI : ℤ), (REG : ℤ), (SOLS : ℤ), (nS : ℤ),
          (FLAG : ℤ), (OUT : ℤ), (SCRATCH : ℤ)]) μ
      (400 * (1 + nB + nG + csr.eOff numR + numI * 2 ^ w + nS + (w + 1) * reg.card * Kc))
      (fun res μ' => ∃ outList : List (SrSol numR numI numJ w),
        outList.Nodup ∧ outList.toFinset = sr2bdSolsAt csr ↑reg ∧
        res = (outList.length : ℤ) ∧ Seg μ' OUT (outList.flatMap srSolWords) ∧
        (∀ p < csr.eOff numR, μ' (FLAG + p) = if p ∈ reg then 0 else μ (FLAG + p)) ∧
        ∀ a < SCRATCH, (a < FLAG ∨ FLAG + csr.eOff numR ≤ a) →
          (a < OUT ∨ OUT + 5 * outList.length ≤ a) → μ' a = μ a) := by
  subst hnS
  refine Meets.of_body (show (sr2dmProg ++ R)[0]? = some sr2dmMainBody from rfl) ?_
  unfold sr2dmMainBody
  -- programs
  have hp1 : (sr2dmProg ++ R)[1]? = some (sr2dmLoopBody 2) := rfl
  have hp2 : (sr2dmProg ++ R)[2]? = some (sr2dmGrpBody 9 10 3) := rfl
  have hp3 : (sr2dmProg ++ R)[3]? = some (sr2dmRowBody 4) := rfl
  have hp4 : (sr2dmProg ++ R)[4]? = some (sr2dmWalkBody 5) := rfl
  have hp5 : (sr2dmProg ++ R)[5]? = some (sr2dmTryBody 6) := rfl
  have hp6 : (sr2dmProg ++ R)[6]? = some srBinSearchBody := rfl
  have hp7 : (sr2dmProg ++ R)[7]? = some countSortBody := rfl
  have hp8 : (sr2dmProg ++ R)[8]? = some sr2dmPowBody := rfl
  have hp9 : (sr2dmProg ++ R)[9]? = some sr2dmInsBody := rfl
  have hp10 : (sr2dmProg ++ R)[10]? = some sr2dmClrBody := rfl
  have hp11 : (sr2dmProg ++ R)[11]? = some sr2dmFillBody := rfl
  have hp12 : (sr2dmProg ++ R)[12]? = some sr2dmFlagBody := rfl
  -- sizes
  have hnI : 0 < numI := (csr.eI 0).pos
  have hQ : 0 < 2 ^ w := Nat.two_pow_pos w
  have hwQ : w < 2 ^ w := Nat.lt_two_pow_self
  have hIQ : 2 ^ w ≤ numI * 2 ^ w := Nat.le_mul_of_pos_left _ hnI
  have hW1 : numI * 2 ^ w ≤ (1 + numI) * (1 + numJ) * 2 ^ w := by
    apply Nat.mul_le_mul_right; nlinarith
  have hNQw : ((numI * 2 ^ w : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show numI * 2 ^ w ≤ 1 * ((1 + numI) * (1 + numJ) * 2 ^ w) by
      omega)) hWd
  have hQw : ((2 ^ w : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hIQ) hNQw
  have hNQ : ((numI * 2 ^ w : ℕ) : ℤ) = (numI : ℤ) * ((2 ^ w : ℕ) : ℤ) := by push_cast; ring
  set E := csr.eOff numR with hE
  set gL := gl.length with hgL
  -- input cells
  have dSt : ∀ a, sr2stIn csr a → sr2bd2DemIn csr nB nG ROWS GOFF XI REG SOLS gL a :=
    fun a h => Or.inl (Or.inl h)
  have dIn : ∀ a, ((ROWS ≤ a ∧ a < ROWS + nB) ∨ (GOFF ≤ a ∧ a < GOFF + nG + 1) ∨
      (XI ≤ a ∧ a < XI + nB) ∨ (REG ≤ a ∧ a < REG + E) ∨ (SOLS ≤ a ∧ a < SOLS + 5 * gL)) →
      sr2bd2DemIn csr nB nG ROWS GOFF XI REG SOLS gL a := by
    intro a h
    rcases h with h | h | h | h | h
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr h
  have hEOb := hlowS (csr.E_OFF + numR) (Or.inl (dSt _ (Or.inr (Or.inl ⟨by omega, by omega⟩))))
  have mE : μ ((csr.E_OFF : ℤ) + (numR : ℤ)).toNat = (E : ℤ) := by
    rw [show ((csr.E_OFF : ℤ) + (numR : ℤ)).toNat = csr.E_OFF + numR by omega]
    exact csr.heOff_mem numR le_rfl
  -- layout
  set IDX := SCRATCH + 5 with hIDX
  set SRT := IDX + gL with hSRT
  set CNT := SRT + gL with hCNT
  set NXT := CNT + nG + 1 with hNXT
  set RG2 := NXT + gL with hRG2
  set HEAD := RG2 + E with hHEAD
  set POW := HEAD + numI * 2 ^ w with hPOW
  have hPS : POW + w ≤ lim.space := by omega
  have mE' : μ (csr.E_OFF + numR) = (E : ℤ) := csr.heOff_mem numR le_rfl
  light_set (E : ℤ) using sr2stCsrArgs, mE, mE'
  light_set (IDX : ℤ) using sr2stCsrArgs
  light_set (SRT : ℤ) using sr2stCsrArgs
  light_set (CNT : ℤ) using sr2stCsrArgs
  light_set (NXT : ℤ) using sr2stCsrArgs
  light_set (RG2 : ℤ) using sr2stCsrArgs
  light_set (HEAD : ℤ) using sr2stCsrArgs
  have hNQ2 : ((numI * 2 ^ w : ℕ) : ℤ) = (numI : ℤ) * (2 : ℤ) ^ w := by push_cast; ring
  have hNQ3 : ((2 ^ w : ℕ) : ℤ) = (2 : ℤ) ^ w := by push_cast; ring
  light_set (POW : ℤ) using sr2stCsrArgs, hNQ
  set kf := sr2dmKf gl with hkf
  have hkfv : ∀ t (h : t < gL), kf t = (gl[t]).v.val := fun t h => by simp only [hkf, sr2dmKf]; rw [dif_pos h]
  have hkfLt : ∀ t < gL, kf t < nG := fun t h => by rw [hkfv t h]; exact (gl[t]).v.2
  have hlen : ∀ g < nG, ∀ a, (sr2dmChF (sr2dmBk kf gL) (sr2dmIF gl) (sr2dmDF gl) w g a).length ≤ Kc :=
    fun g _ a => sr2dm_chain_len csr G hG ξ reg gl hgl hsols hdeg (sr2dm_chainsOk gl g) a
  have hLT := sr2dm_loopT_le csr G ξ reg kf gL (sr2dmIF gl) (sr2dmDF gl) hkfLt hlen
  have hNL : Kc * (50 * w + 330) * reg.card ≤ 400 * ((w + 1) * reg.card * Kc) := by
    have : Kc * (50 * w + 330) * reg.card ≤ Kc * (400 * (w + 1)) * reg.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    calc _ ≤ _ := this
      _ = _ := by ring
  -- IDX[t] := t
  have hF1 := sr2dmFill_meets (lim := lim) (d := dp + 1) (μ := μ) hp11 (A := IDX) (n := gL)
    (md := 1) le_rfl (by omega) hsw
  light_call hF1 using sr2stCsrArgs with r1 μ1 ⟨hi1, hfr1⟩
  -- sort by group
  have hSOLb : 0 < gL → SOLS + 5 * gL ≤ SCRATCH := fun h => by
    have := hlowS (SOLS + 5 * gL - 1) (Or.inl (dIn _ (by omega))); omega
  have pre : CountSort.Pre lim μ1 ⟨gL, IDX, SRT, SOLS, 5, 0, nG, CNT⟩ (fun i => i) kf := by
    refine ⟨hsw, by simp; omega, by simp; omega, by simp; omega, fun i hi => ?_, fun i hi => ?_,
      fun i hi => ?_, fun i hi => ?_, Or.inl (by simp; omega), Or.inl (by simp; omega),
      Or.inl (by simp; omega), fun i hi => ?_,
      fun i hi => ?_⟩
    · simp only at hi ⊢; rw [hi1 i hi]; simp
    · simp only [CountSort.Args.keyCell] at hi ⊢; have := hSOLb (by omega); omega
    · simp only [CountSort.Args.keyCell] at hi ⊢
      have := hSOLb (by omega)
      rw [hfr1 _ (Or.inl (by omega)), hkfv i hi]
      have := (sr2dm_seg_sol hseg hi).1
      rw [show SOLS + i * 5 + 0 = SOLS + 5 * i by ring]; exact this
    · simp only at hi ⊢; rw [hkfv i hi]; exact (gl[i]).v.2
    · simp only [CountSort.Args.keyCell, Outside] at hi ⊢; have := hSOLb (by omega); omega
    · simp only [CountSort.Args.keyCell, Outside] at hi ⊢; have := hSOLb (by omega); omega
  have hCS := countSort_meets (lim := lim) (P := sr2dmProg ++ R) (d := dp + 1) hp7 pre
  simp only [countSortTime] at hCS
  light_call hCS using sr2stCsrArgs with r2 μ2 ⟨hplaced, hstarts, hsame⟩
  simp only at hplaced hstarts hsame
  -- the powers of two
  have hPw := sr2dmPow_meets (lim := lim) (P := sr2dmProg ++ R) (d := dp + 1) (μ := μ2) hp8 hsw
    hPS hQw
  light_call hPw using sr2stCsrArgs with r3 μ3 ⟨rfl, hpow3, hfr3⟩
  -- zero the heads
  have hF2 := sr2dmFill_meets (lim := lim) (d := dp + 1) (μ := μ3) hp11 (A := HEAD)
    (n := numI * 2 ^ w) (md := 0) (by norm_num) (by omega) hsw
  light_call hF2 using sr2stCsrArgs, hNQ with r4 μ4 ⟨hz4, hfr4⟩
  -- the memory after the preparation
  have h4low : ∀ a < SCRATCH, μ4 a = μ a := fun a ha => by
    rw [hfr4 a (Or.inl (by omega)), hfr3 a (Or.inl (by omega)),
      hsame a ⟨Or.inl (show a < SRT by omega), Or.inl (show a < CNT by omega)⟩, hfr1 a (Or.inl (by omega))]
  have hpow4 : ∀ b < w, μ4 (POW + b) = ((2 ^ b : ℕ) : ℤ) := fun b hb => by
    rw [hfr4 _ (Or.inr (by omega))]; exact hpow3 b hb
  have h04 : ∀ a < numI * 2 ^ w, μ4 (HEAD + a) = 0 := fun a ha => by rw [hz4 a ha]; simp
  have hCNT4 : ∀ g ≤ nG, μ4 (CNT + g) = (cntLt kf g gL : ℤ) := fun g hg => by
    rw [hfr4 _ (Or.inl (by omega)), hfr3 _ (Or.inl (by omega))]; exact hstarts g hg
  have hsrt4 : ∀ q < gL, μ4 (SRT + q) = (sr2dmInv kf gL q : ℤ) := fun q hq => by
    obtain ⟨h1, h2⟩ := sr2dmInv_spec kf hq
    have := hplaced _ h1
    rw [h2] at this
    rw [hfr4 _ (Or.inl (by omega)), hfr3 _ (Or.inl (by omega))]; exact this
  have hsol4 : ∀ t (h : t < gL), μ4 (SOLS + 5 * t + 1) = ((gl[t]).i.val : ℤ) ∧
      μ4 (SOLS + 5 * t + 2) = ((gl[t]).d.val : ℤ) ∧ μ4 (SOLS + 5 * t + 3) = ((gl[t]).j.val : ℤ) :=
    fun t h => by
      have := hSOLb (by omega)
      obtain ⟨-, e1, e2, e3⟩ := sr2dm_seg_sol hseg h
      rw [h4low _ (by omega), h4low _ (by omega), h4low _ (by omega)]
      exact ⟨e1, e2, e3⟩
  have hB4 : ∀ g < nG, Sr2dmBucket lim μ4 SRT (cntLt kf g gL) SOLS NXT HEAD gL numI (2 ^ w)
      (sr2dmBk kf gL g) (sr2dmIF gl) (sr2dmDF gl) := by
    intro g hg
    have hc1 := sr2dm_cnt_le kf gL g
    have hc2 : cntLt kf (g + 1) gL ≤ gL := cntLt_le ..
    have hlen' := sr2dmBk_length kf gL g
    refine ⟨fun u hu => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
      fun t ht => ((sr2dmBk_mem kf gL g t).1 ht).1, sr2dmBk_nodup kf gL g, by omega,
      fun t ht => ?_, by omega, by omega, hsw, by omega⟩
    · rw [sr2dmBk_get, show SRT + cntLt kf g gL + u = SRT + (cntLt kf g gL + u) by ring,
        hsrt4 _ (by omega)]
    · have h := ((sr2dmBk_mem kf gL g t).1 ht).1
      obtain ⟨e1, e2, -⟩ := hsol4 t h
      simp only [sr2dmIF, sr2dmDF]
      rw [dif_pos (show t < gl.length from h), dif_pos (show t < gl.length from h)]; exact ⟨e1, e2⟩
    · have h := ((sr2dmBk_mem kf gL g t).1 ht).1
      simp only [sr2dmIF]; rw [dif_pos (show t < gl.length from h)]; exact (gl[t]).i.2
    · have h := ((sr2dmBk_mem kf gL g t).1 ht).1
      simp only [sr2dmDF]; rw [dif_pos (show t < gl.length from h)]; exact ZMod.val_lt _
    · have h := ((sr2dmBk_mem kf gL g t).1 ht).1
      have := hSOLb (by omega); omega
  have hjB4 : ∀ g < nG, ∀ t ∈ sr2dmBk kf gL g, ∃ jv : Fin numJ, sr2dmJOpt gl t = some jv ∧
      μ4 (SOLS + 5 * t + 3) = (jv.val : ℤ) := fun g _ t ht => by
    have h := ((sr2dmBk_mem kf gL g t).1 ht).1
    exact ⟨(gl[t]).j, by simp [sr2dmJOpt, List.getElem?_eq_getElem (show t < gl.length from h)],
      (hsol4 t h).2.2⟩
  have hL04 : ∀ g < nG, sr2dmBk kf gL g ≠ [] → 0 < csr.lOff (numR * numJ) := by
    intro g _ hne
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
    have h := ((sr2dmBk_mem kf gL g t).1 ht).1
    have hs : gl[t] ∈ srListSols (sr2bd2GInst inst csr G hG ξ reg) := by
      rw [← hsols]; exact List.mem_toFinset.2 (List.getElem_mem h)
    rw [mem_srListSols] at hs
    obtain ⟨r, -, hr⟩ := sr2bd_mem_GL.1 hs.2.1
    obtain ⟨q, hq1, hq2, -⟩ := (csr.hl_mem_iff r (gl[t]).j _).1 hr
    have hidx : r.val * numJ + (gl[t]).j.val + 1 ≤ numR * numJ := by
      have h1 := r.2; have h2 := (gl[t]).j.2
      calc r.val * numJ + (gl[t]).j.val + 1 ≤ r.val * numJ + numJ := by omega
        _ = (r.val + 1) * numJ := by ring
        _ ≤ numR * numJ := Nat.mul_le_mul_right _ h1
    have := csr.lOff_mono_le hidx le_rfl
    omega
  -- the output, as a list
  have hall := sr2dm_all_sols csr G hG ξ reg gl hgl hsols hregP
    (fun g => sr2dmChF (sr2dmBk kf gL) (sr2dmIF gl) (sr2dmDF gl) w g)
    (fun g _ => sr2dm_chainsOk gl g)
  set outL := sr2dmOutL csr G ξ reg (sr2dmJOpt gl) (sr2dmBk kf gL) (sr2dmIF gl) (sr2dmDF gl) nG
    with houtL
  have hall' : outL.Nodup ∧ outL.toFinset = sr2bdSolsAt csr ↑reg := hall
  have hlenO : outL.length = (sr2bdSolsAt csr ↑reg).card := by
    rw [← hall'.2, List.toFinset_card_of_nodup hall'.1]
  -- the loop over the groups
  have hDlow : ∀ a, sr2bd2DemIn csr nB nG ROWS GOFF XI REG SOLS gL a → a < SCRATCH :=
    fun a ha => hlowS a (Or.inl ha)
  have hGIn : ∀ a, sr2dmGIn csr nB nG ROWS GOFF XI REG CNT SRT SOLS gL a →
      sr2bd2DemIn csr nB nG ROWS GOFF XI REG SOLS gL a ∨ (SRT ≤ a ∧ a < CNT + nG + 1) := by
    intro a ha
    rcases ha with h | h | h | h | h | h | h | h
    · exact Or.inl (dSt a h)
    · exact Or.inl (dIn a (Or.inl h))
    · exact Or.inl (dIn a (Or.inr (Or.inl h)))
    · exact Or.inl (dIn a (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inl (dIn a (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl (dIn a (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have hC4 : Sr2dmCsrOk csr lim μ4 := by
    refine ⟨fun a ha => h4low a (hDlow a (dSt a ha)), fun hJ => ?_, ?_, fun hL => ?_, hsw, hQw⟩
    · have hm := Nat.mul_pos hnI hJ
      have := hDlow (csr.T_TAB + numI * numJ - 1) (dSt _ (Or.inl ⟨by omega, by omega⟩))
      omega
    · have := hDlow (csr.L_OFF + numR * numJ) (dSt _ (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨by omega, by omega⟩))))))
      omega
    · have := hDlow (csr.L_VAL + csr.lOff (numR * numJ) - 1) (dSt _ (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr ⟨by omega, by omega⟩))))))
      omega
  have hGM4 : G.Mem μ4 ROWS GOFF := by
    refine ⟨fun k => ?_, fun g hg => ?_⟩
    · have := k.2
      rw [h4low _ (hDlow _ (dIn _ (Or.inl ⟨by omega, by omega⟩)))]; exact hGM.1 k
    · rw [h4low _ (hDlow _ (dIn _ (Or.inr (Or.inl ⟨by omega, by omega⟩))))]; exact hGM.2 g hg
  have hXI4 : ∀ k : Fin nB, μ4 (XI + k.val) = ((ξ k).val : ℤ) := by
    intro k; have := k.2
    rw [h4low _ (hDlow _ (dIn _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))]; exact hXI k
  have hREG4 : ∀ q < E, μ4 (REG + q) = if q ∈ reg then 1 else 0 := by
    intro q hq
    rw [h4low _ (hDlow _ (dIn _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))]
    exact hREGc q hq
  have hlow4 : ∀ a, sr2dmGIn csr nB nG ROWS GOFF XI REG CNT SRT SOLS gL a → a < NXT := by
    intro a ha
    rcases hGIn a ha with h | h
    · have := hDlow a h; omega
    · omega
  have hout4 : ∀ a, sr2dmGIn csr nB nG ROWS GOFF XI REG CNT SRT SOLS gL a →
      a < OUT ∨ OUT + 5 * outL.length ≤ a := by
    intro a ha
    rw [hlenO]
    rcases hGIn a ha with h | h
    · exact hout a (Or.inl h)
    · right; omega
  have hEO4 : csr.E_OFF + numR + 1 ≤ lim.space := by omega
  have hLm := sr2dmLoop_meets (lim := lim) (d := dp + 1) (μ := μ4) hp1 hp2 hp9 hp10 hp3 hp4 hp5
    hp6 csr hC4 G ξ reg (sr2dmJOpt gl) (CNT := CNT) (SRT := SRT) (SOLS := SOLS) (HEAD := HEAD)
    (NXT := NXT) (ROWS := ROWS) (GOFF := GOFF) (XI := XI) (REG := REG) (POW := POW) (OUT := OUT)
    (nS := gL) (B := sr2dmBk kf gL) (lo := fun g => cntLt kf g gL) (iF := sr2dmIF gl)
    (dF := sr2dmDF gl) hGM4 hXI4 hREG4 hCNT4
    (fun g _ => by rw [sr2dmBk_length]; have := sr2dm_cnt_le kf gL g; omega)
    (cntLt_le ..) hB4 hjB4 h04 hpow4 (by omega) hPS hlow4 hEO4 (by omega)
    (by rw [hlenO]; omega) hout4 hL04 (by omega)
  rw [← houtL] at hLm
  have hIQz : ((2 ^ w : ℕ) : ℤ) ≤ (numI : ℤ) * 2 ^ w := by exact_mod_cast hIQ
  have hIQz' : (2 : ℤ) ^ w ≤ (numI : ℤ) * 2 ^ w := by exact_mod_cast hIQ
  light_head
  refine Ends.callToThen hLm ?_ ?_ ?_ ?_
  on_goal -1 => (simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
                 omega)
  on_goal -1 => omega
  on_goal -1 => light_side [sr2stCsrArgs, hNQ3, sr2dmLA]
  on_goal -1 => (rintro r5 μ5 ⟨rfl, hseg5, hz5, hfr5⟩; try light_skip)
  -- the flags
  have hFlag : ∀ a, FLAG ≤ a → a < FLAG + E → a < OUT ∨ OUT + 5 * outL.length ≤ a := by
    intro a h1 h2; rw [hlenO]; exact hout a (Or.inr ⟨h1, h2⟩)
  have hFl := sr2dmFlag_meets (lim := lim) (P := sr2dmProg ++ R) (d := dp + 1) (μ := μ5) hp12
    (E := E) (REG := REG) (RG2 := RG2) (FLAG := FLAG) reg
    (fun q hq => by
      have hin := dIn (REG + q) (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
      have := hDlow _ hin
      rw [hfr5 _ (by rcases hout _ (Or.inl hin) with h | h <;> [left; right] <;> omega)
        (Or.inl (by omega)), h4low _ this]
      exact hREGc q hq)
    (fun hE0 => by
      have := hDlow (REG + E - 1) (dIn _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
      omega)
    (fun hE0 => by have := hlowS (FLAG + E - 1) (Or.inr ⟨by omega, by omega⟩); omega)
    (by omega) hsw
  light_call hFl using sr2stCsrArgs with r6 μ6 ⟨hfl6, hfr6⟩
  have hOw : ((outL.length : ℕ) : ℤ) ≤ lim.word := by
    have : outL.length ≤ lim.space := by rw [hlenO]; omega
    have h2 : ((outL.length : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast this
    exact le_trans h2 hsw
  refine Ends.setTo ((outL.length : ℕ) : ℤ) ⟨outL, hall'.1, hall'.2, by simp [frame], ?_, ?_, ?_⟩
    (by light_side [sr2stCsrArgs]) (by
      simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  · refine hseg5.congr fun i hi => ?_
    rw [srSolWords_flatMap_length] at hi
    refine hfr6 _ ?_ (Or.inl (by omega))
    by_contra hc
    push_neg at hc
    have := hFlag _ hc.1 hc.2
    omega
  · intro q hq
    dsimp only
    rw [hfl6 q hq]
    split_ifs
    · rfl
    · have := hlowS (FLAG + q) (Or.inr ⟨by omega, by omega⟩)
      rw [hfr5 _ (hFlag _ (by omega) (by omega)) (Or.inl (by omega)), h4low _ this]
  · intro a ha hf ho
    dsimp only
    rw [hfr6 a hf (Or.inl (by omega)), hfr5 a ho (Or.inl (by omega)), h4low a ha]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# S1b-2c: the de-merge procedure
-/

namespace APSPResearch.Modular.SharedRows

/-- **S1b-2c. De-merge.** -/
theorem sr2bd2_dem_done : Sr2bd2DemSpec :=
  ⟨sr2dmProg, 0, 400, 10, 1, 8,
    fun R lim dp numR numI numJ w inst μ csr eb nB nG ROWS GOFF XI REG SOLS nS FLAG OUT SCRATCH Kc
      G hG ξ reg gl hGM hXI hREGc hregP hgl hsols hnS hseg hdeg hLV hlowS hOS hout hsp hsw hWd hd =>
    sr2dmMain_meets R lim dp numR numI numJ w inst μ csr eb nB nG ROWS GOFF XI REG SOLS nS FLAG
      OUT SCRATCH Kc G hG ξ reg gl hGM hXI hREGc hregP hgl hsols hnS hseg hdeg hLV hlowS hOS hout
      hsp hsw hWd hd⟩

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
# Hub planner stage E: the one-order edge procedure (`ModSr2Hub2PlanQCoreERPe`)

Prefix `sr2h2qer`. `sr2h2qerPEBody` adds one edge's cost table into `BUF`, at a single order.
Args (as `Sr2lcpPESpec`): `0 BUF, 1 Q, 2 w, 3 RED, 4 LV, 5 qlo, 6 qhi, 7 HBr, 8 ξo, 9 dir,
10 DSC`. The descriptor holds `M[DSC] = Ω` (the weight) and `M[DSC + 1] = REDb` (the residue
table of the edge's order `m = 2^r`: `M[REDb + n] = n % m` for `n < 3Q`).
For every donor key `l = LV[q]`, `q ∈ [qlo, qhi)`: `K := l − ξo + Q, sg := 1` if `dir = 1`,
else `K := l + ξo + Q, sg := −1`; then the value loop `sr2lcpSLoop` with `pw := Ω`, `HBb := HBr`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The one-order edge procedure body. -/
def sr2h2qerPEBody : Stmt :=
  .set 15 (M (v 10)) ;; .set 18 (M (v 10 +' k 1)) ;; .set 17 (v 7) ;;
  .set 11 (v 5) ;;
  .while (v 11 <' v 6)
    (.set 12 (M (v 4 +' v 11)) ;;
     .ite (v 9 =' k 1)
       (.set 13 ((v 12 -' v 8) +' v 1) ;; .set 14 (k 1))
       (.set 13 ((v 12 +' v 8) +' v 1) ;; .set 14 (k 0 -' k 1)) ;;
     sr2lcpSLoop ;;
     .set 11 (v 11 +' k 1))

/-- The residue offset of donor key `l`. -/
def sr2h2qerK (Q ξo dir l : ℕ) : ℤ :=
  if dir = 1 then (l : ℤ) - ξo + Q else (l : ℤ) + ξo + Q

/-- The sign of the value in the residue index. -/
def sr2h2qerSg (dir : ℕ) : ℤ := if dir = 1 then 1 else -1

/-- The total added at value `s` by one edge. -/
def sr2h2qerESum (Q Ω m : ℕ) (hv : ℕ → ℕ) (ξo dir : ℕ) (lv : ℕ → ℕ) (qlo qhi s : ℕ) : ℕ :=
  ∑ q ∈ Finset.Ico qlo qhi,
    Ω * hv (sr2lcpIdx (sr2h2qerK Q ξo dir (lv q)) (sr2h2qerSg dir) s % m)

/-- Time of one edge. -/
def sr2h2qerPETime (Q qlo qhi : ℕ) : ℕ := (qhi - qlo) * (30 * Q + 60) + 20

set_option maxHeartbeats 1000000 in
theorem sr2h2qerPE_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {BUF Q w RED LV qlo qhi HBr ξo dir DSC Ω REDb m : ℕ} (hv : ℕ → ℕ) (b0 lv : ℕ → ℕ)
    (hdir : dir = 0 ∨ dir = 1) (hξo : ξo < Q) (hqq : qlo ≤ qhi) (hm : 0 < m)
    (hlv : ∀ q, qlo ≤ q → q < qhi → μ (LV + q) = (lv q : ℤ) ∧ lv q < Q)
    (hD0 : μ DSC = (Ω : ℤ)) (hD1 : μ (DSC + 1) = (REDb : ℤ))
    (hred : ∀ n < 3 * Q, μ (REDb + n) = ((n % m : ℕ) : ℤ))
    (hhist : ∀ x < m, μ (HBr + x) = (hv x : ℤ))
    (hbuf : ∀ s < Q, μ (BUF + s) = (b0 s : ℤ))
    (hdR : BUF + Q ≤ REDb ∨ REDb + 3 * Q ≤ BUF)
    (hdH : BUF + Q ≤ HBr ∨ HBr + m ≤ BUF)
    (hdL : BUF + Q ≤ LV + qlo ∨ LV + qhi ≤ BUF)
    (hdD : BUF + Q ≤ DSC ∨ DSC + 2 ≤ BUF)
    (hspB : BUF + Q ≤ lim.space) (hspR : REDb + 3 * Q ≤ lim.space)
    (hspH : HBr + m ≤ lim.space) (hspL : LV + qhi ≤ lim.space) (hspD : DSC + 2 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hQw : (3 * Q : ℤ) ≤ lim.word)
    (hword : ∀ s < Q,
      ((b0 s + sr2h2qerESum Q Ω m hv ξo dir lv qlo qhi s : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d sr2h2qerPEBody
      ⟨frame [(BUF : ℤ), (Q : ℤ), (w : ℤ), (RED : ℤ), (LV : ℤ), (qlo : ℤ), (qhi : ℤ),
        (HBr : ℤ), (ξo : ℤ), (dir : ℤ), (DSC : ℤ)], μ⟩
      (sr2h2qerPETime Q qlo qhi) fun σ =>
      (∀ s < Q, σ.mem (BUF + s) =
        ((b0 s + sr2h2qerESum Q Ω m hv ξo dir lv qlo qhi s : ℕ) : ℤ)) ∧
      ∀ a, (a < BUF ∨ BUF + Q ≤ a) → σ.mem a = μ a := by
  unfold sr2h2qerPEBody sr2h2qerPETime
  set args : List ℤ := [(BUF : ℤ), (Q : ℤ), (w : ℤ), (RED : ℤ), (LV : ℤ), (qlo : ℤ),
    (qhi : ℤ), (HBr : ℤ), (ξo : ℤ), (dir : ℤ), (DSC : ℤ)] with hargs
  have hle : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hsw
  have hEmono : ∀ s n, qlo + n ≤ qhi →
      sr2h2qerESum Q Ω m hv ξo dir lv qlo (qlo + n) s ≤
        sr2h2qerESum Q Ω m hv ξo dir lv qlo qhi s :=
    fun s n hn => Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl hn)
  have g10 : (frame args) 10 = (DSC : ℤ) := by rw [hargs]; rfl
  -- the three header loads
  refine sr_setThen (Ω : ℤ) ?_
    (sr_gv_load (sr_gv_var g10) (by omega) hD0) (by light_time)
  refine sr_setThen (REDb : ℤ) ?_
    (sr_gv_load (sr_gv_addN (sr_gv_var (by rw [Function.update_of_ne (by omega)]; exact g10)) (sr_gv_const (c := 1) (by omega))
      (hle _ (by omega))) (by omega) hD1) (by light_time)
  refine sr_setThen (HBr : ℤ) ?_ (sr_gv_var (by simp [hargs, frame])) (by light_time)
  set l0 := Function.update (Function.update (Function.update (frame args) 15 (Ω : ℤ)) 18
    (REDb : ℤ)) 17 (HBr : ℤ) with hl0
  have hl0a : ∀ r, r < 11 → l0 r = args.getD r 0 := fun r hr => by
    simp only [hl0]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    simp only [frame, hargs]
  let I (i : ℕ) (σ : State) : Prop :=
    (∀ r, r < 11 → σ.loc r = args.getD r 0) ∧ σ.loc 15 = Ω ∧ σ.loc 17 = HBr ∧
    σ.loc 18 = REDb ∧ σ.loc 11 = ((qlo + i : ℕ) : ℤ) ∧
    (∀ s < Q, σ.mem (BUF + s) =
      ((b0 s + sr2h2qerESum Q Ω m hv ξo dir lv qlo (qlo + i) s : ℕ) : ℤ)) ∧
    ∀ a, (a < BUF ∨ BUF + Q ≤ a) → σ.mem a = μ a
  refine sr_setThen ((qlo : ℕ) : ℤ) ?_ (sr_gv_var (by
    rw [hl0a 5 (by omega)]; rfl)) (by light_time)
  refine (Ends.whileConst I (qhi - qlo) (30 * Q + 54) ?_ ?_ ?_ ?_)
  · refine ⟨fun r hr => ?_, by simp [hl0], by simp [hl0], by simp [hl0], by simp,
      fun s hs => by simp [sr2h2qerESum, hbuf s hs], fun _ _ => rfl⟩
    dsimp only; rw [Function.update_of_ne (show r ≠ 11 by omega)]; exact hl0a r hr
  · rintro i ⟨li, μi⟩ hi ⟨hl, h15, h17, h18, h11, hb, hout⟩
    dsimp only at hl h15 h17 h18 h11 hb hout
    have e1 : li 1 = (Q : ℤ) := by simpa [hargs] using hl 1 (by omega)
    have e4 : li 4 = LV := by simpa [hargs] using hl 4 (by omega)
    have e6 : li 6 = qhi := by simpa [hargs] using hl 6 (by omega)
    have e8 : li 8 = ξo := by simpa [hargs] using hl 8 (by omega)
    have e9 : li 9 = dir := by simpa [hargs] using hl 9 (by omega)
    have e0 : li 0 = BUF := by simpa [hargs] using hl 0 (by omega)
    set q := qlo + i with hq
    have hqi : q < qhi := by omega
    obtain ⟨hlq, hlqQ⟩ := hlv q (by omega) hqi
    refine ⟨⟨trivial, trivial⟩, by simp [Cond.Holds, Expr.val, h11, e6]; omega, ?_⟩
    refine sr_setThen ((lv q : ℕ) : ℤ) ?_
      (sr_gv_load (sr_gv_addN (sr_gv_var e4) (sr_gv_var h11) (hle _ (by omega))) (by omega)
        (by show μi _ = _; rw [hout _ (by omega)]; exact hlq)) (by light_time)
    set li1 := Function.update li 12 ((lv q : ℕ) : ℤ) with hli1
    have hQ3 : (3 * (Q : ℤ)) ≤ lim.word := hQw
    have hξz : (ξo : ℤ) < Q := by exact_mod_cast hξo
    have hlz : ((lv q : ℕ) : ℤ) < Q := by exact_mod_cast hlqQ
    let Qd (σ : State) : Prop := σ.loc = Function.update (Function.update li1 13
      (sr2h2qerK Q ξo dir (lv q))) 14 (sr2h2qerSg dir) ∧ σ.mem = μi
    refine sr_next (Q1 := Qd) 16 (Ends.ite 12 ⟨trivial, by simp [Expr.Safe]; omega⟩
      (fun hc => ?_) (fun hc => ?_) (by light_time)) (by light_time) ?_
    · have hd1 : dir = 1 := by
        simp [Cond.Holds, Expr.val, hli1, e9] at hc; exact_mod_cast hc
      refine sr_setThen (sr2h2qerK Q ξo dir (lv q)) ?_
        (sr2lcp_gvEq (sr2lcp_gvAdd (sr2lcp_gvSub
          (sr_gv_var (w := ((lv q : ℕ) : ℤ)) (by simp [hli1]))
          (sr_gv_var (w := (ξo : ℤ)) (by simp [hli1, e8]))
          (by rw [abs_le]; constructor <;> omega))
          (sr_gv_var (w := (Q : ℤ)) (by simp [hli1, e1]))
          (by rw [abs_le]; constructor <;> omega))
          (by simp [sr2h2qerK, hd1])) (by light_time)
      refine sr_set (sr2h2qerSg dir) ?_ (sr2lcp_gvEq (sr_gv_const (c := 1) (by omega))
        (by simp [sr2h2qerSg, hd1])) (by light_time)
      exact ⟨rfl, rfl⟩
    · have hd0 : dir = 0 := by
        rcases hdir with h | h
        · exact h
        · exact absurd (by simp [Cond.Holds, Expr.val, hli1, e9, h]) hc
      refine sr_setThen (sr2h2qerK Q ξo dir (lv q)) ?_
        (sr2lcp_gvEq (sr2lcp_gvAdd (sr2lcp_gvAdd
          (sr_gv_var (w := ((lv q : ℕ) : ℤ)) (by simp [hli1]))
          (sr_gv_var (w := (ξo : ℤ)) (by simp [hli1, e8]))
          (by rw [abs_le]; constructor <;> omega))
          (sr_gv_var (w := (Q : ℤ)) (by simp [hli1, e1]))
          (by rw [abs_le]; constructor <;> omega))
          (by simp [sr2h2qerK, hd0])) (by light_time)
      refine sr_set (sr2h2qerSg dir) ?_ (sr2lcp_gvEq (sr2lcp_gvSub (sr_gv_const (c := 0) (by omega))
        (sr_gv_const (c := 1) (by omega)) (by simp; omega)) (by simp [sr2h2qerSg, hd0]))
        (by light_time)
      exact ⟨rfl, rfl⟩
    rintro ⟨li2, μi2⟩ ⟨hl2, hm2⟩
    dsimp only at hl2 hm2
    subst hl2
    rw [hm2]
    have hS := sr2lcpSLoop_ends (lim := lim) (P := P) (d := d)
      (loc := Function.update (Function.update li1 13 (sr2h2qerK Q ξo dir (lv q))) 14
        (sr2h2qerSg dir)) (μ := μi)
      (BUF := BUF) (Q := Q) (pw := Ω) (HBb := HBr) (REDb := REDb) (m := m)
      (K := sr2h2qerK Q ξo dir (lv q)) (sg := sr2h2qerSg dir) hv
      (fun s => b0 s + sr2h2qerESum Q Ω m hv ξo dir lv qlo q s)
      (by simp [hli1, e0]) (by simp [hli1, e1]) (by simp) (by simp)
      (by simp [hli1, h15]) (by simp [hli1, h17]) (by simp [hli1, h18])
      (by unfold sr2h2qerSg; split_ifs <;> simp)
      (fun s hs => by
        have hsz : (s : ℤ) < Q := by exact_mod_cast hs
        unfold sr2h2qerK sr2h2qerSg
        split_ifs <;> constructor <;> omega)
      hm
      (fun n hn => by rw [hout _ (by omega)]; exact hred n hn)
      (fun x hx => by rw [hout _ (by omega)]; exact hhist x hx)
      (fun s hs => hb s hs) hdR hdH hspB hspR hspH hsw hQw
      (fun s hs => by
        refine le_trans (Nat.cast_le.mpr ?_) (hword s hs)
        have := hEmono s (i + 1) (by omega)
        simp only [sr2h2qerESum] at this ⊢
        rw [show qlo + (i + 1) = q + 1 by omega, Finset.sum_Ico_succ_top (by omega)] at this
        omega)
    refine sr_next (30 * Q + 10) hS (by light_time) ?_
    rintro ⟨li3, μi3⟩ ⟨hl3, hb3, hout3⟩
    dsimp only at hl3 hb3 hout3
    subst hl3
    have g11' : SrGives lim ⟨Function.update (Function.update (Function.update li1 13
        (sr2h2qerK Q ξo dir (lv q))) 14 (sr2h2qerSg dir)) 19 (Q : ℤ), μi3⟩ (v 11 +' k 1)
        ((q + 1 : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var (by simp [hli1, h11])) (sr_gv_const (c := 1) (by omega))
        (hle _ (by omega))
    refine sr_set ((qlo + (i + 1) : ℕ) : ℤ) ?_ (sr2lcp_gvEq g11' (by push_cast; omega))
      (by light_time)
    refine ⟨fun r hr => ?_, by simp [hli1, h15], by simp [hli1, h17], by simp [hli1, h18],
      by simp, fun s hs => ?_, fun a ha => ?_⟩
    · simp only [hli1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact hl r hr
    · dsimp only
      rw [hb3 s hs]
      simp only [sr2h2qerESum]
      rw [show qlo + (i + 1) = q + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      push_cast; ring
    · dsimp only; rw [hout3 a ha]; exact hout a ha
  · rintro ⟨lf, μf⟩ ⟨hl, _, _, _, h11, hb, hout⟩
    dsimp only at hl h11 hb hout
    have e6 : lf 6 = qhi := by simpa [hargs] using hl 6 (by omega)
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h11, e6]; push_cast; omega,
      fun s hs => ?_, hout⟩
    show μf _ = _
    rw [hb s hs, show qlo + (qhi - qlo) = qhi by omega]
  · simp only [Cond.cost, Expr.cost]; ring_nf; omega

/-! ## The class loop's spec -/

section
variable {V Q E : ℕ} [NeZero Q]

set_option maxHeartbeats 1000000 in
/-- **The one-order procedure meets the class loop's spec**, for any edges whose cost tables are
the procedure's sums. -/
theorem sr2h2qer_pe_spec (edges : Fin E → PhaseEdge V Q) {lim : Limits} {P : Program}
    {iPE w BUF RED LV : ℕ} (hP : P[iPE]? = some sr2h2qerPEBody)
    (qlo qhi HBr dsc Ωf REDf mf : ℕ → ℕ) (hvf : ℕ → ℕ → ℕ) (lv : ℕ → ℕ)
    (frz : (ℕ → ℤ) → Prop)
    (hin : ∀ μ', frz μ' → ∀ p < E,
      μ' (dsc p) = (Ωf p : ℤ) ∧ μ' (dsc p + 1) = (REDf p : ℤ) ∧
      (∀ n < 3 * Q, μ' (REDf p + n) = ((n % mf p : ℕ) : ℤ)) ∧
      (∀ x < mf p, μ' (HBr p + x) = (hvf p x : ℤ)) ∧
      ∀ q, qlo p ≤ q → q < qhi p → μ' (LV + q) = (lv q : ℤ) ∧ lv q < Q)
    (hgeo : ∀ p < E, 0 < mf p ∧ qlo p ≤ qhi p ∧
      (BUF + Q ≤ REDf p ∨ REDf p + 3 * Q ≤ BUF) ∧ (BUF + Q ≤ HBr p ∨ HBr p + mf p ≤ BUF) ∧
      (BUF + Q ≤ LV + qlo p ∨ LV + qhi p ≤ BUF) ∧ (BUF + Q ≤ dsc p ∨ dsc p + 2 ≤ BUF) ∧
      REDf p + 3 * Q ≤ lim.space ∧ HBr p + mf p ≤ lim.space ∧ LV + qhi p ≤ lim.space ∧
      dsc p + 2 ≤ lim.space)
    (hspB : BUF + Q ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hQw : (3 * Q : ℤ) ≤ lim.word)
    (hcost : ∀ p < E, ∀ ξo < Q, ∀ dir, (dir = 0 ∨ dir = 1) → ∀ s < Q,
      sr2h2qerESum Q (Ωf p) (mf p) (hvf p) ξo dir lv (qlo p) (qhi p) s =
        sr2lcpECost edges p ξo dir s) :
    Sr2lcpPESpec lim P iPE edges w BUF RED LV qlo qhi HBr dsc
      (fun p => sr2h2qerPETime Q (qlo p) (qhi p)) frz := by
  intro d p μ' b0 ξo dir hp hfrz hξo hdir hbuf hword
  obtain ⟨hD0, hD1, hred, hhist, hlv⟩ := hin μ' hfrz p hp
  obtain ⟨hm, hqq, hdR, hdH, hdL, hdD, hspR, hspH, hspL, hspD⟩ := hgeo p hp
  refine Meets.of_body hP ?_
  refine (sr2h2qerPE_ends (μ := μ') (BUF := BUF) (Q := Q) (w := w) (RED := RED) (LV := LV)
    (qlo := qlo p) (qhi := qhi p) (HBr := HBr p) (ξo := ξo) (dir := dir) (DSC := dsc p)
    (Ω := Ωf p) (REDb := REDf p) (m := mf p) (hvf p) b0 lv hdir hξo hqq hm hlv hD0 hD1
    hred hhist hbuf hdR hdH hdL hdD hspB hspR hspH hspL hspD hsw hQw
    (fun s hs => by rw [hcost p hp ξo hξo dir hdir s hs]; exact hword s hs)).mono le_rfl ?_
  rintro σ ⟨h1, h2⟩
  exact ⟨fun s hs => by rw [h1 s hs, hcost p hp ξo hξo dir hdir s hs], h2⟩

end

/-! ## The residue index -/

/-- The phase difference the procedure reads at value `s`. -/
def sr2h2qerDf (Q : ℕ) [NeZero Q] (ξo dir s : ℕ) : Fin Q :=
  if dir = 1 then (⟨s % Q, Nat.mod_lt _ (NeZero.pos Q)⟩ : Fin Q) - ⟨ξo % Q, Nat.mod_lt _ (NeZero.pos Q)⟩
  else (⟨ξo % Q, Nat.mod_lt _ (NeZero.pos Q)⟩ : Fin Q) - ⟨s % Q, Nat.mod_lt _ (NeZero.pos Q)⟩

theorem sr2h2qer_idx_mod {Q m : ℕ} [NeZero Q] (hmQ : m ∣ Q) (ξo dir l s : ℕ) (hξo : ξo < Q)
    (hs : s < Q) (hdir : dir = 0 ∨ dir = 1) :
    sr2lcpIdx (sr2h2qerK Q ξo dir l) (sr2h2qerSg dir) s % m =
      (l + (sr2h2qerDf Q ξo dir s).val) % m := by
  unfold sr2lcpIdx sr2h2qerK sr2h2qerSg sr2h2qerDf
  rcases hdir with rfl | rfl
  · simp only [show (0 : ℕ) ≠ 1 by decide, ite_false]
    have e1 : ((l : ℤ) + ξo + Q + -1 * (s : ℤ)).toNat = l + (ξo + (Q - s)) := by omega
    rw [e1, Fin.sub_def]
    simp only [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hξo]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hmQ, ← Nat.add_mod]
    rw [add_comm (Q - s) ξo]
  · simp only [ite_true]
    have e1 : ((l : ℤ) - ξo + Q + 1 * (s : ℤ)).toNat = l + (s + (Q - ξo)) := by omega
    rw [e1, Fin.sub_def]
    simp only [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hξo]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hmQ, ← Nat.add_mod]
    rw [add_comm (Q - ξo) s]

theorem sr2h2qer_ecost_df {V Q E : ℕ} [NeZero Q] (edges : Fin E → PhaseEdge V Q) (p : ℕ)
    (hp : p < E) (ξo dir s : ℕ) :
    sr2lcpECost edges p ξo dir s = (edges ⟨p, hp⟩).cost (sr2h2qerDf Q ξo dir s) := by
  unfold sr2lcpECost sr2h2qerDf
  rw [dif_pos hp]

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
# W16(a) affine kind RAM, class tests: the power sum of one code (`ModSr2LayAffineKindRamQDSum`)

Prefix `sr2lakqd`.

* `sr2lakqdDotBody`, args `[A, B, n]`: returns `Σ_{i<n} A[i] · B[i]` and keeps the memory
  (`sr2lakqdDot_meets`, time `sr2lakqdDotT n = 25 n + 10`).
* `sr2lakqdExpBody iDiv`, args `[POW, D0, d, n, OUT]` (`POW[e] = 2^e`): writes
  `OUT[x] = 2^{sr2lakqdE d D0 x}` for `x < n` and keeps everything outside `[OUT, OUT + n)`
  (`sr2lakqdExp_meets`). Run once per call; then the sum of a code is
  `sr2lakqdS = dot(OUT, Law_nB, XM + 1)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Dot product -/

/-- Args `[A, B, n]`; locals `3 acc, 4 i`. -/
def sr2lakqdDotBody : Stmt :=
  .set 3 (k 0) ;; Stmt.for 4 (v 2) (.set 3 (v 3 +' M (v 0 +' v 4) *' M (v 1 +' v 4))) ;;
    .set 0 (v 3)

/-- Time of the dot product. -/
def sr2lakqdDotT (n : ℕ) : ℕ := 25 * n + 10

set_option maxHeartbeats 4000000 in
/-- **The dot product meets** its contract. -/
theorem sr2lakqdDot_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lakqdDotBody) (hstd : Std lim) {μ : ℕ → ℤ} {A B n W : ℕ}
    (a b : ℕ → ℕ) (ha : ∀ i < n, μ (A + i) = a i) (hb : ∀ i < n, μ (B + i) = b i)
    (hsA : A + n ≤ lim.space) (hsB : B + n ≤ lim.space)
    (hW : ∑ i ∈ range n, a i * b i ≤ W) (hWw : (W : ℤ) + lim.space ≤ lim.word) :
    Meets lim P p d [(A : ℤ), (B : ℤ), (n : ℤ)] μ (sr2lakqdDotT n) fun r μ' =>
      r = ((∑ i ∈ range n, a i * b i : ℕ) : ℤ) ∧ μ' = μ := by
  refine Meets.of_body hp ?_
  unfold sr2lakqdDotBody sr2lakqdDotT
  have hsw := hstd.space_le
  have hpart : ∀ j ≤ n, ∑ i ∈ range j, a i * b i ≤ W := fun j hj =>
    le_trans (sum_le_sum_of_subset (range_subset_range.2 hj)) hW
  have hnW : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  refine Ends.setToThen 0 ?_ (by light_side) (by light_time)
  refine Ends.next (n * 25 + 6) (Ends.for (fun j σ => σ = ⟨frame [(A : ℤ), (B : ℤ), (n : ℤ),
      ((∑ i ∈ range j, a i * b i : ℕ) : ℤ), (j : ℤ)], μ⟩) n 17 ?st ?rd ?dn ?bd hnW
      (by simp only [Expr.cost]; omega)) (by simp only [Expr.cost]; omega)
  case st =>
    simp only [State.mk.injEq, and_true]
    funext i
    simp only [frame, Function.update_apply, setLocal]
    rcases i with _ | _ | _ | _ | _ | i <;> simp
  case bd => rintro j σ - - rfl; simp
  case dn =>
    rintro σ - rfl
    exact Ends.setLast ⟨by simp, rfl⟩ (by light_side) (by simp only [Expr.cost]; omega)
  case rd =>
    rintro j σ hj - rfl
    have h1 := ha j hj
    have h2 := hb j hj
    have hs1 := hpart (j + 1) hj
    rw [sum_range_succ] at hs1
    obtain ⟨S0, hS0⟩ : ∃ S0, ∑ i ∈ range j, a i * b i = S0 := ⟨_, rfl⟩
    obtain ⟨ab, hab0⟩ : ∃ ab, a j * b j = ab := ⟨_, rfl⟩
    rw [hS0, hab0] at hs1
    have hab : (a j : ℤ) * (b j : ℤ) = (ab : ℤ) := by rw [← hab0]; push_cast; ring
    have hcW : (S0 : ℤ) + (ab : ℤ) ≤ W := by exact_mod_cast hs1
    have hsA' : A + j < lim.space := by omega
    have hsB' : B + j < lim.space := by omega
    refine Ends.setLast ⟨by simp, ?_⟩ ?_ (by simp only [Expr.cost]; omega)
    · simp only [State.mk.injEq, and_true]
      funext i
      simp only [frame, Function.update_apply, Expr.val, Op.eval, toNat_natCast_add_natCast, h1, h2,
        hab]
      rcases i with _ | _ | _ | _ | _ | i <;> simp [sum_range_succ, hS0, hab0, h1, h2, hab]
    · simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_succ, List.getD_cons_zero,
        toNat_natCast_add_natCast, h1, h2, Limits.Addr, true_and, abs_le, hab, hS0]
      have h0 : (0 : ℤ) ≤ (ab : ℤ) := by positivity
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> omega

/-! ## 2. The exponent table -/

/-- Args `[POW, D0, d, n, OUT]`; locals `5 x, 6 q`. -/
def sr2lakqdExpBody (iDiv : ℕ) : Stmt :=
  Stmt.for 5 (v 3)
    (.call iDiv [v 1 +' v 5 +' v 2 -' k 1, v 2] 6 ;; .store (v 4 +' v 5) (M (v 0 +' v 6))) ;;
    .set 0 (k 0)

/-- Time of the exponent table. -/
def sr2lakqdExpT (D0 d n : ℕ) : ℕ := n * (30 * (D0 + n + d) + 70) + 10

set_option maxHeartbeats 4000000 in
/-- **The exponent table meets** its contract. -/
theorem sr2lakqdExp_meets {lim : Limits} {P : Program} {p iDiv dp : ℕ}
    (hp : P[p]? = some (sr2lakqdExpBody iDiv)) (hdiv : P[iDiv]? = some srDivNatBody)
    (hstd : Std lim) {μ : ℕ → ℤ} {POW D0 d n OUT ne : ℕ} (hd : 1 ≤ d)
    (hpow : ∀ e < ne, μ (POW + e) = ((2 ^ e : ℕ) : ℤ)) (hne : ∀ x < n, sr2lakqdE d D0 x < ne)
    (hPO : POW + ne ≤ OUT) (hsp : OUT + n ≤ lim.space)
    (hw : ((D0 + n + 2 * d + 1 : ℕ) : ℤ) + lim.space ≤ lim.word) (hdp : dp + 1 < lim.depth) :
    Meets lim P p dp [(POW : ℤ), (D0 : ℤ), (d : ℤ), (n : ℤ), (OUT : ℤ)] μ (sr2lakqdExpT D0 d n)
      fun r μ' => r = 0 ∧ (∀ x < n, μ' (OUT + x) = ((2 ^ sr2lakqdE d D0 x : ℕ) : ℤ)) ∧
        ∀ a, (a < OUT ∨ OUT + n ≤ a) → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lakqdExpBody sr2lakqdExpT
  have hsw := hstd.space_le
  have hnW : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  set L0 : List ℤ := [(POW : ℤ), (D0 : ℤ), (d : ℤ), (n : ℤ), (OUT : ℤ)] with hL0
  let I : ℕ → (ℕ → ℤ) → Prop := fun x μ' =>
    (∀ y < x, μ' (OUT + y) = ((2 ^ sr2lakqdE d D0 y : ℕ) : ℤ)) ∧
      ∀ a, (a < OUT ∨ OUT + x ≤ a) → μ' a = μ a
  refine Ends.next (n * (30 * (D0 + n + d) + 70) + 6) (Ends.forScratch (l := L0) [6] I n
    (30 * (D0 + n + d) + 62) ⟨fun y hy => absurd hy (by omega), fun _ _ => rfl⟩ ?rd ?dn ?bd
    (by simp [Stmt.assigns]) (by simp) hnW (by simp only [Expr.cost]; ring_nf; omega))
    (by ring_nf; omega)
  case bd => intro j loc' μ' hj _; light_side [hL0]
  case dn =>
    rintro loc' μ' ⟨h1, h2⟩
    exact Ends.setLast ⟨by simp, fun y hy => h1 y hy, fun a ha => h2 a ha⟩ (by light_side)
      (by simp only [Expr.cost]; omega)
  case rd =>
    rintro x loc' μ' hx ⟨h1, h2⟩
    have hfr : setLocal (refreshLocals L0 loc' [6]) 5 (x : ℤ) =
        [(POW : ℤ), (D0 : ℤ), (d : ℤ), (n : ℤ), (OUT : ℤ), (x : ℤ), loc' 6] := by simp [hL0]
    rw [hfr]
    have hdq : (D0 + x + d - 1) / d ≤ D0 + n + d := le_trans (Nat.div_le_self _ _) (by omega)
    have hab : ((D0 + x + d - 1 + d + 1 : ℕ) : ℤ) ≤ lim.word := by
      have : D0 + x + d - 1 + d + 1 ≤ D0 + n + 2 * d + 1 := by omega
      have : ((D0 + x + d - 1 + d + 1 : ℕ) : ℤ) ≤ ((D0 + n + 2 * d + 1 : ℕ) : ℤ) := by
        exact_mod_cast this
      have : (0 : ℤ) ≤ lim.space := by positivity
      omega
    have hdiv' := srDivNat_meets (lim := lim) (d := dp + 1) (μ := μ') (a := D0 + x + d - 1) (b := d)
      hdiv hd hab
    have hargs : ((D0 : ℤ) + (x : ℤ) + (d : ℤ) - 1) = ((D0 + x + d - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hsteps : srDivNatSteps (D0 + x + d - 1) d ≤ 30 * (D0 + n + d) + 35 := by
      unfold srDivNatSteps; omega
    refine Ends.callToThen hdiv' ?_ ?_ (by omega) ?_
    · rintro r μ'' ⟨hμ, hr⟩
      rw [hμ]
      have hq : (D0 + x + d - 1) / d < ne := hne x hx
      have hpq := hpow _ hq
      have hld : μ' ((POW : ℤ) + r).toNat = ((2 ^ sr2lakqdE d D0 x : ℕ) : ℤ) := by
        rw [hr, toNat_natCast_add_natCast, h2 _ (Or.inl (by omega))]; exact hpq
      have hfr2 : setLocal [(POW : ℤ), (D0 : ℤ), (d : ℤ), (n : ℤ), (OUT : ℤ), (x : ℤ), loc' 6] 6 r =
          [(POW : ℤ), (D0 : ℤ), (d : ℤ), (n : ℤ), (OUT : ℤ), (x : ℤ), r] := by simp
      rw [hfr2]
      have hr0 : (0 : ℤ) ≤ r := by rw [hr]; positivity
      have hrq : r < ne := by rw [hr]; exact_mod_cast hq
      refine Ends.storeTo (OUT + x) ((2 ^ sr2lakqdE d D0 x : ℕ) : ℤ) ?_ ?_ ?_
      · refine ⟨fun y hy => ?_, fun a ha => ?_⟩
        · by_cases e : y = x
          · subst e; simp
          · dsimp only; rw [Function.update_of_ne (by omega)]; exact h1 y (by omega)
        · dsimp only; rw [Function.update_of_ne (by omega)]; exact h2 a (by omega)
      · simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_succ,
          List.getD_cons_zero, hld, Limits.Addr, true_and, abs_le]
        have : POW + ne < lim.space := by omega
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩ <;> push_cast <;> omega
      · simp only [Stmt.blockCost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil]
        omega
    · simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_succ,
        List.getD_cons_zero, List.map_cons, List.map_nil, true_and, abs_le, hargs]
      refine ⟨fun e he => ?_, by simp [hargs]⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp only [Expr.Safe, Expr.val, Op.eval, frame,
        List.getD_cons_succ, List.getD_cons_zero, true_and, abs_le] <;> push_cast at hw ⊢ <;>
        refine ⟨?_, ?_⟩ <;> try (refine ⟨?_, ?_⟩) <;> omega
    · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, srDivNatSteps]
      have : 30 * ((D0 + x + d - 1) / d) ≤ 30 * (D0 + n + d) := by omega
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
# Projected wFrame: reading back a stored frame (`ModSr2LayVisKindProjRamFrRb`)

Prefix `sr2lvkpfrr`. Pure. A frame stored inside `[OUT, END)` (`Sr2lcFrameLoc`) has its tables
inside `[OUT, END)` too, at the addresses in its header: `BIN = μ (OUT + 5)`,
`ROW = μ (OUT + 6)`, `MID = μ (OUT + 7)`. So a later program can read them through the header,
and any write outside `[OUT, END)` keeps them.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lvkpfrr_cell {μ : ℕ → ℤ} {OUT END x : ℕ} {z : ℤ}
    (h : ∀ μ'' : ℕ → ℤ, (∀ a, OUT ≤ a → a < END → μ'' a = μ a) → μ'' x = z) :
    OUT ≤ x ∧ x < END ∧ μ x = z := by
  have h0 := h μ (fun _ _ _ => rfl)
  by_contra hc
  have hx : ¬ (OUT ≤ x ∧ x < END) := fun hx => hc ⟨hx.1, hx.2, h0⟩
  have h1 := h (Function.update μ x (z + 1)) (fun a ha hb => by
    rw [Function.update_of_ne (by rintro rfl; exact hx ⟨ha, hb⟩)])
  rw [Function.update_self] at h1
  omega

/-- **The tables of a stored frame.** -/
theorem sr2lvkpfrr_tabs {numR numJ nP : ℕ} {μ : ℕ → ℤ} {OUT END : ℕ}
    {menu : List (List IncFactor × ℕ)} {F : Sr2lcFrame numR numJ nP}
    (hF : Sr2lcFrameLoc μ OUT END menu F) (hE : OUT + 12 ≤ END) :
    ∃ BIN ROW MID : ℕ, μ (OUT + 5) = (BIN : ℤ) ∧ μ (OUT + 6) = (ROW : ℤ) ∧
      μ (OUT + 7) = (MID : ℤ) ∧
      (∀ (v : Fin numR) (a : Fin nP), OUT ≤ BIN + v.val * nP + a.val ∧
        BIN + v.val * nP + a.val < END ∧
        μ (BIN + v.val * nP + a.val) = ((F.bin (v, a)).val : ℤ)) ∧
      (∀ (v : Fin numR) (a : Fin nP), OUT ≤ ROW + v.val * nP + a.val ∧
        ROW + v.val * nP + a.val < END ∧
        μ (ROW + v.val * nP + a.val) = ((F.row (v, a)).val : ℤ)) ∧
      (∀ (v : Fin numR) (j : Fin numJ), OUT ≤ MID + v.val * numJ + j.val ∧
        MID + v.val * numJ + j.val < END ∧
        μ (MID + v.val * numJ + j.val) = ((F.mid v j).val : ℤ)) := by
  obtain ⟨ie, BIN, ROW, MID, PHI, PCL, -, -, -, -, -, -, h5, h6, h7, -, -, -, -, -, hb, hr, hm, -⟩ :=
    hF μ (fun _ _ _ => rfl)
  refine ⟨BIN, ROW, MID, h5, h6, h7, fun v a => ?_, fun v a => ?_, fun v j => ?_⟩
  · refine sr2lvkpfrr_cell fun μ'' h => ?_
    obtain ⟨_, BIN', _, _, _, _, -, -, -, -, -, -, h5', -, -, -, -, -, -, -, hb', -⟩ := hF μ'' h
    have : BIN' = BIN := by
      have := h5'.symm.trans ((h (OUT + 5) (by omega) (by omega)).trans h5); exact_mod_cast this
    subst this; exact hb' v a
  · refine sr2lvkpfrr_cell fun μ'' h => ?_
    obtain ⟨_, _, ROW', _, _, _, -, -, -, -, -, -, -, h6', -, -, -, -, -, -, -, hr', -⟩ := hF μ'' h
    have : ROW' = ROW := by
      have := h6'.symm.trans ((h (OUT + 6) (by omega) (by omega)).trans h6); exact_mod_cast this
    subst this; exact hr' v a
  · refine sr2lvkpfrr_cell fun μ'' h => ?_
    obtain ⟨_, _, _, MID', _, _, -, -, -, -, -, -, -, -, h7', -, -, -, -, -, -, -, hm', -⟩ := hF μ'' h
    have : MID' = MID := by
      have := h7'.symm.trans ((h (OUT + 7) (by omega) (by omega)).trans h7); exact_mod_cast this
    subst this; exact hm' v j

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
# Projected wFrame: the point data from the dense frame numbers (`ModSr2LayVisKindProjRamFrM`)

Prefix `sr2lvkpfrm`. Pure math. The point data of the sparse frame (`Sr2lvkpfDat.pts`,
ModSr2LayVisKindProjFrame) are bit fields of the dense frame numbers `binN`, `rowN` of the full
geometry `d.par`, which the generic dense frame writer puts in memory:
* `sr2lvkpfrm_rpre`: `rpreN v a = rowN v a % 2^NOd` (`NOd ≤ NO`);
* `sr2lvkpfrm_y`: `yN v a s g c = rowN v a / 2^(NOd + oc s g c) % 2^(Lc g)` for a projected
  group whose cell lies below `NO`;
* `sr2lvkpfrm_outer`: `outerN nP v a = binN v a + nBinF nP · (rowN v a / 2^NO)`;
* `sr2lvkpfrm_mpre`: `mpreN SL slot a = midN SL slot a − SL (omS a + 2^FO tag a) + SL (dS a +
  2^FOd (tag a % 2^nKr))`.
-/

namespace APSPResearch.Modular.SharedRows

/-- A bit field of a bit word. -/
theorem sr2lvkpfrm_enc_fld (n : ℕ) (f : ℕ → Bool) {k m : ℕ} (h : k + m ≤ n) :
    sr2lvgEnc n f / 2 ^ k % 2 ^ m = sr2lvgEnc m fun i => f (k + i) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, sr2lvg_enc_testBit,
    sr2lvg_enc_testBit]
  by_cases hi : i < m
  · simp only [hi, decide_true, Bool.true_and, Nat.add_comm i k,
      show k + i < n by omega]
  · simp [hi]

/-- High parts above bit `n` do not change a field below `n`. -/
theorem sr2lvkpfrm_fld_add (A u : ℕ) {n k m : ℕ} (h : k + m ≤ n) :
    (A + 2 ^ n * u) / 2 ^ k % 2 ^ m = A / 2 ^ k % 2 ^ m := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self A, ← pow_add]
  congr 1
  rw [show 2 ^ n * u = 2 ^ (k + m) * (2 ^ (n - (k + m)) * u) by
    rw [← mul_assoc, ← pow_add]; congr 2; omega]
  exact Nat.add_mul_mod_self_left _ _ _

namespace Sr2lvgPar

variable (g : Sr2lvgPar)

theorem sr2lvkpfrm_row_fld (v a : ℕ) {k m : ℕ} (h : k + m ≤ g.NO) :
    g.rowN v a / 2 ^ k % 2 ^ m = sr2lvgEnc m fun i => g.ow (g.tag a) v a (k + i) := by
  unfold rowN
  rw [sr2lvkpfrm_fld_add _ _ h, sr2lvkpfrm_enc_fld _ _ h]

theorem sr2lvkpfrm_row_hi (v a : ℕ) : g.rowN v a / 2 ^ g.NO = g.unT v := by
  unfold rowN
  have hl := sr2lvg_enc_lt g.NO (g.ow (g.tag a) v a)
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl, Nat.zero_add]

end Sr2lvgPar

namespace Sr2lvkpfDat

variable (d : Sr2lvkpfDat)

theorem sr2lvkpfrm_rpre (v a : ℕ) (h : d.NOd ≤ d.par.NO) :
    d.rpreN v a = d.par.rowN v a % 2 ^ d.NOd := by
  have := d.par.sr2lvkpfrm_row_fld v a (k := 0) (m := d.NOd) (by omega)
  simp only [pow_zero, Nat.div_one, Nat.zero_add] at this
  rw [this]; rfl

theorem sr2lvkpfrm_y (v a s g c : ℕ) (hP : d.C.isP g = true)
    (h : d.NOd + d.C.oc s g c + d.C.Lc g ≤ d.par.NO) :
    d.yN v a s g c = d.par.rowN v a / 2 ^ (d.NOd + d.C.oc s g c) % 2 ^ (d.C.Lc g) := by
  rw [d.par.sr2lvkpfrm_row_fld v a h]
  simp only [yN, hP, ite_true]

theorem sr2lvkpfrm_y_dense (v a s g c : ℕ) (hP : d.C.isP g = false) : d.yN v a s g c = 0 := by
  simp [yN, hP]

theorem sr2lvkpfrm_outer (nP v a : ℕ) :
    d.outerN nP v a = d.par.binN v a + d.nBinF nP * (d.par.rowN v a / 2 ^ d.par.NO) := by
  rw [d.par.sr2lvkpfrm_row_hi]; rfl


end Sr2lvkpfDat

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
# Projected wFrame: the cells lie below `NO` (`ModSr2LayVisKindProjRamFrCb`)

Prefix `sr2lvkpfrb`. Pure math. `sr2lvkpfrb_cell_le` (generic offsets) and the instance
`sr2lvkpfrb_cell`: for `s < t`, `g < nb` projected and `c < kk g`, the cell's omitted slots
`[NOd + oc s g c, NOd + oc s g c + Lc g)` lie below `NO` of the full geometry, so
`sr2lvkpfrm_y` (ModSr2LayVisKindProjRamFrM) applies.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lvkpfrb_cell_le {nb t s g c : ℕ} {P : ℕ → Bool} {kk x : ℕ → ℕ} (hs : s < t)
    (hg : g < nb) (hP : P g = true) (hc : c < kk g) :
    s * (∑ g' ∈ range nb, if P g' then kk g' * x g' else 0) +
      (∑ g' ∈ range g, if P g' then kk g' * x g' else 0) + c * x g + x g ≤
      t * (∑ g' ∈ range nb, if P g' then kk g' * x g' else 0) := by
  set R := ∑ g' ∈ range nb, if P g' then kk g' * x g' else 0 with hR
  have h1 : (∑ g' ∈ range g, if P g' then kk g' * x g' else 0) + kk g * x g ≤ R := by
    have : (∑ g' ∈ range (g + 1), if P g' then kk g' * x g' else 0) ≤ R :=
      sum_le_sum_of_subset (range_subset_range.2 (by omega))
    rw [sum_range_succ, if_pos hP] at this
    exact this
  have h2 : c * x g + x g ≤ kk g * x g := by
    have := Nat.mul_le_mul_right (x g) (show c + 1 ≤ kk g by omega)
    rw [Nat.add_mul, one_mul] at this; exact this
  have h3 : s * R + R ≤ t * R := by
    have := Nat.mul_le_mul_right R (show s + 1 ≤ t by omega)
    rw [Nat.add_mul, one_mul] at this; exact this
  omega

theorem sr2lvkpfrb_cell (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (word : ℕ → ℕ) {s g c : ℕ} (hs : s < sr2lvkpT L W η N es) (hg : g < L.nb)
    (hP : sr2lvkpIsP L W g = true) (hc : c < sr2lvkpKk L W η N es g) :
    (sr2lvkpDat L W η N es word).NOd + (sr2lvkpDat L W η N es word).C.oc s g c +
      (sr2lvkpDat L W η N es word).C.Lc g ≤ (sr2lvkpDat L W η N es word).par.NO := by
  have := sr2lvkpfrb_cell_le (nb := L.nb) (P := sr2lvkpIsP L W) (kk := sr2lvkpKk L W η N es)
    (x := fun g => (sr2lvkpLAB L W g).1 + (sr2lvkpLAB L W g).2.1) hs hg hP hc
  show (sr2lvkpGd L W N es).NO + sr2lvkpOff L W η N es
      (fun g => (sr2lvkpLAB L W g).1 + (sr2lvkpLAB L W g).2.1) s g c +
      ((sr2lvkpLAB L W g).1 + (sr2lvkpLAB L W g).2.1) ≤
    (sr2lvkpGd L W N es).NO + sr2lvkpT L W η N es *
      sr2lvkpRepW L W η N es (fun g => (sr2lvkpLAB L W g).1 + (sr2lvkpLAB L W g).2.1)
  unfold sr2lvkpOff sr2lvkpRepW
  beta_reduce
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
# W16(a) affine kind RAM, wTups: the tuple decode tables (`ModSr2LayAffineKindRamTuTc`)

Prefix `sr2lake3`. For a tuple `τ < nT = Toff NTb`:
* **TC** `sr2lake3TcE` (header `[TOFF, NTb]`): `TC[τ] = sr2lake3CodeOf φ τ` by binary search over
  TOFF; rule **`sr2lake3_tcE`**;
* **TZ** `sr2lake3TzE` (header `[TOFF, TC]`): `TZ[τ] = τ − TOFF[TC[τ]]`; rule **`sr2lake3_tzE`**.
By `sr2lake3_tbAt`/`sr2lake3_zAt` these are the base code and the crossing values of tuple `τ`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- **TC**: header `[TOFF, NTb]` at levels 3, 4. -/
def sr2lake3TcE : Sr2lnkrexE := sr2lake3Pre 0 0 2 (sr2lake3BsE 5 3 4 2)

/-- **TZ**: header `[TOFF, TC]` at levels 3, 4. -/
def sr2lake3TzE : Sr2lnkrexE :=
  sr2lake3Pre 0 0 2 (sub (v 2) (ld (add (v 3) (ld (add (v 4) (v 2))))))

section Rule

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)


theorem sr2lake3_toff_ntb_le : sr2lake4Toff φ (sr2lagNTb lay) ≤
    sr2lagNTb lay * 2 ^ (lay.FT + lay.OT) := sr2lake3_toff_le φ _

set_option maxHeartbeats 4000000 in
/-- **The TC rule.** -/
theorem sr2lake3_tcE {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {H TOFF i : ℕ}
    (hH : ∀ s < 2, ν (H + s) = (([TOFF, sr2lagNTb lay] : List ℕ).getD s 0 : ℤ) ∧ H + s < PB)
    (htoff : ∀ c ≤ sr2lagNTb lay, ν (TOFF + c) = (sr2lake4Toff φ c : ℤ) ∧ TOFF + c < PB)
    (hPS : PB ≤ S) (hi : i < sr2lake4Toff φ (sr2lagNTb lay))
    (hW : ((sr2lake3ToffB lay S : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lake3TcE [H, PB, i] (sr2lake3CodeOf φ i)
      (sr2lake3BsT (sr2lagNTb lay) + 80 * 2) := by
  have hTn := sr2lake3_toff_ntb_le φ
  generalize hn : sr2lagNTb lay = n at hH htoff hi hTn
  generalize hWT : lay.FT + lay.OT = WT at hTn
  have hB : sr2lake3ToffB lay S ≥ S + 16 * (n * 2 ^ WT + n) := by
    unfold sr2lake3ToffB; rw [hn, hWT]
    generalize 17 ^ lay.dX = a; generalize 17 ^ lay.dZ = b; omega
  have hWn : ∀ x : ℕ, x ≤ S + 16 * (n * 2 ^ WT + n) → (x : ℤ) ≤ W := fun x hx =>
    le_trans (Int.ofNat_le.mpr (le_trans hx hB)) hW
  have hSW : (S : ℤ) ≤ W := hWn S (by omega)
  have hHS : H + 2 ≤ S := by have := (hH 1 (by norm_num)).2; omega
  have hTS : TOFF ≤ S := by have := (htoff 0 (Nat.zero_le _)).2; omega
  refine Sr2lnkrexG.pre (kH := 0) (H := H) (fun s => ([TOFF, n] : List ℕ).getD s 0) hSW 2 0
    [H, PB, i] (by simp) rfl (by simpa using hHS) (fun s hs => ?_) ?_
  · obtain ⟨h1, h2⟩ := hH s hs
    refine ⟨by simpa using h1, Or.inl (by simpa using h2), hWn _ ?_⟩
    simp only [Nat.zero_add]
    interval_cases s <;> simp <;> omega
  have he : [H, PB, i] ++ (List.range 2).map (fun s => ([TOFF, n] : List ℕ).getD (0 + s) 0) =
      [H, PB, i, TOFF, n] := by simp [List.range_succ]
  rw [he]
  have hbs := Sr2lnkrexG.bs (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [H, PB, i, TOFF, n]) (sr2lake4Toff φ) (ℓ := 5) (kA := 3) (km := 4) (kg := 2)
    (A := TOFF) (m := n) (g := i) rfl (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl
    (fun c hc => ⟨(htoff c hc).1, by have := (htoff c hc).2; omega,
      Or.inl (htoff c hc).2, hWn _ (by
        have := sr2lake3_toff_le φ c
        rw [hWT] at this
        have : c * 2 ^ WT ≤ n * 2 ^ WT := Nat.mul_le_mul_right _ hc
        omega)⟩) hSW (hWn _ (by omega))
  rw [sr2lake3_bs_eq _ (sr2lake3_toff_mono φ) (by simp [sr2lake4Toff]) Nat.lt_log2_self] at hbs
  unfold sr2lake3CodeOf
  rw [hn]
  exact hbs

set_option maxHeartbeats 4000000 in
/-- **The TZ rule.** -/
theorem sr2lake3_tzE {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {H TOFF TC i : ℕ}
    (hH : ∀ s < 2, ν (H + s) = (([TOFF, TC] : List ℕ).getD s 0 : ℤ) ∧ H + s < PB)
    (htoff : ∀ c ≤ sr2lagNTb lay, ν (TOFF + c) = (sr2lake4Toff φ c : ℤ) ∧ TOFF + c < PB)
    (htc : ν (TC + i) = (sr2lake3CodeOf φ i : ℤ) ∧ TC + i < PB)
    (hPS : PB ≤ S) (hi : i < sr2lake4Toff φ (sr2lagNTb lay))
    (hW : ((sr2lake3ToffB lay S : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lake3TzE [H, PB, i] (i - sr2lake4Toff φ (sr2lake3CodeOf φ i))
      400 := by
  have hTn := sr2lake3_toff_ntb_le φ
  have hcl := sr2lake3_codeOf_lt φ hi
  generalize hn : sr2lagNTb lay = n at htoff hi hTn hcl
  generalize hWT : lay.FT + lay.OT = WT at hTn
  have hB : sr2lake3ToffB lay S ≥ S + 16 * (n * 2 ^ WT + n) := by
    unfold sr2lake3ToffB; rw [hn, hWT]
    generalize 17 ^ lay.dX = a; generalize 17 ^ lay.dZ = b; omega
  have hWn : ∀ x : ℕ, x ≤ S + 16 * (n * 2 ^ WT + n) → (x : ℤ) ≤ W := fun x hx =>
    le_trans (Int.ofNat_le.mpr (le_trans hx hB)) hW
  have hSW : (S : ℤ) ≤ W := hWn S (by omega)
  have hHS : H + 2 ≤ S := by have := (hH 1 (by norm_num)).2; omega
  have hTS : TOFF ≤ S := by have := (htoff 0 (Nat.zero_le _)).2; omega
  refine Sr2lnkrexG.mono (t := 240 + 80 * 2) ?_ (by norm_num)
  refine Sr2lnkrexG.pre (kH := 0) (H := H) (fun s => ([TOFF, TC] : List ℕ).getD s 0) hSW 2 0
    [H, PB, i] (by simp) rfl (by simpa using hHS) (fun s hs => ?_) ?_
  · obtain ⟨h1, h2⟩ := hH s hs
    refine ⟨by simpa using h1, Or.inl (by simpa using h2), hWn _ ?_⟩
    simp only [Nat.zero_add]
    interval_cases s <;> simp <;> omega
  have he : [H, PB, i] ++ (List.range 2).map (fun s => ([TOFF, TC] : List ℕ).getD (0 + s) 0) =
      [H, PB, i, TOFF, TC] := by simp [List.range_succ]
  rw [he]
  have V : ∀ (k y : ℕ), k < 5 → [H, PB, i, TOFF, TC].getD k 0 = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (.v k) [H, PB, i, TOFF, TC] y 15 := fun k y h1 h2 h3 =>
    Sr2lnkrexG.vat (by simpa using h1) h2 h3
  have hiW := hWn i (by omega)
  have hco := hTn
  have l1 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (V 4 TC (by norm_num) rfl (hWn TC (by
    have := htc.2; omega))) (V 2 i (by norm_num) rfl hiW) (hWn _ (by have := htc.2; omega)))
    (by have := htc.2; omega) (Or.inl htc.2) htc.1 (hWn _ (by omega))
  obtain ⟨t1, t2⟩ := htoff _ hcl.le
  have l2 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (V 3 TOFF (by norm_num) rfl (hWn TOFF (by omega)))
    l1 (hWn _ (by omega))) (by omega) (Or.inl t2) t1 (hWn _ (by
      have := sr2lake3_toff_le φ (sr2lake3CodeOf φ i)
      rw [hWT] at this
      have : sr2lake3CodeOf φ i * 2 ^ WT ≤ n * 2 ^ WT :=
        Nat.mul_le_mul_right _ hcl.le
      omega))
  exact (Sr2lnkrexG.sub (V 2 i (by norm_num) rfl hiW) l2).mono (by omega)

end Rule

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
# W16(a) affine kind RAM, wTups: the per-code descriptor tables in row/pool order
(`ModSr2LayAffineKindRamTuDs`)

Prefix `sr2lake3`. One generic expression `sr2lake3DsE`, header `[W1, A1, A2, P, Q, fl]`, entry
`i < n·W1` (`c = i / W1`, `kk = i % W1`, `r = Pm P Q kk = kk < P ? Q + kk : kk − P`,
`d = A1[c·W1 + r]`): `sr2lake3DsV fl W1 d A2[c·W1 + r]`, i.e.
* `fl = 0`: `[W1 ≤ d]` (**RC**: `A1 = REL`, row crossing flag `TC`),
* `fl = 1`: `d` (**RI**: `A1 = TR`, row index `TI`),
* `fl = 2`: `d % 2` (**PC**: `A1 = SD`, pool crossing flag `SC`),
* `fl = 3`: `d odd ? d / 2 : A2[…]` (**PI**: `A1 = SD`, `A2 = SN`, pool index `SI`).
Rule **`sr2lake3_dsE`**; the four readings **`sr2lake3_ds_RC`**, `_RI`, `_PC`, `_PI`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The permutation `kk ↦ kk < P ? Q + kk : kk − P`. -/
def sr2lake3Pm (P Q kk : ℕ) : ℕ := if kk < P then Q + kk else kk - P

/-- The descriptor value. -/
def sr2lake3DsV (fl W1 d e : ℕ) : ℕ :=
  if fl = 0 then (if d < W1 then 0 else 1) else if fl = 1 then d else if fl = 2 then d % 2
  else if d % 2 = 1 then d / 2 else e

/-- **Descriptors**: header `[W1, A1, A2, P, Q, fl]` at `3 … 8`; `c` 9, `kk` 10, `r` 11, `d` 12. -/
def sr2lake3DsE : Sr2lnkrexE :=
  sr2lake3Pre 0 0 6
    (lett (sr2lnkrexmLdiv 9 (v 2) (v 3))
      (lett (sr2lnkrexmLmd 10 (v 2) (v 3))
        (lett (lt (v 10) (v 6) (add (v 7) (v 10)) (sub (v 10) (v 6)))
          (lett (ld (add (v 4) (add (mul (v 9) (v 3)) (v 11))))
            (eq (v 8) (c 0) (lt (v 12) (v 3) (c 0) (c 1))
              (eq (v 8) (c 1) (v 12)
                (eq (v 8) (c 2) (sr2lnkrexmLmd 13 (v 12) (c 2))
                  (eq (sr2lnkrexmLmd 13 (v 12) (c 2)) (c 1) (sr2lnkrexmLdiv 13 (v 12) (c 2))
                    (ld (add (v 5) (add (mul (v 9) (v 3)) (v 11))))))))))))

/-- The time bound of the descriptors. -/
def sr2lake3DsT (i W1 Bd : ℕ) : ℕ := 2 * sr2lnkrexmLdT i W1 + 2 * sr2lnkrexmLdT Bd 2 + 2500

theorem sr2lake3_pm_lt {P Q kk : ℕ} (hk : kk < P + Q) : sr2lake3Pm P Q kk < P + Q := by
  unfold sr2lake3Pm; split_ifs <;> omega

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 8000000 in
/-- **The descriptor rule.** -/
theorem sr2lake3_dsE {H W1 A1 A2 P Q fl n i Bd : ℕ} (g1 g2 : ℕ → ℕ → ℕ)
    (hH : ∀ s < 6, ν (H + s) = (([W1, A1, A2, P, Q, fl] : List ℕ).getD s 0 : ℤ) ∧ H + s < PB)
    (hPS : PB ≤ S) (hPQ : P + Q = W1) (hfl : fl ≤ 3) (hA1S : A1 ≤ S) (hA2S : A2 ≤ S)
    (hA1 : ∀ c < n, ∀ r < W1, ν (A1 + c * W1 + r) = (g1 c r : ℤ) ∧ A1 + c * W1 + r < PB ∧
      g1 c r ≤ Bd)
    (hA2 : fl = 3 → ∀ c < n, ∀ r < W1, ν (A2 + c * W1 + r) = (g2 c r : ℤ) ∧
      A2 + c * W1 + r < PB ∧ g2 c r ≤ Bd)
    (hi : i < n * W1) (hW : ((S + 16 * (Bd + i + W1 + 8) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lake3DsE [H, PB, i]
      (sr2lake3DsV fl W1 (g1 (i / W1) (sr2lake3Pm P Q (i % W1)))
        (g2 (i / W1) (sr2lake3Pm P Q (i % W1)))) (sr2lake3DsT i W1 Bd + 80 * 6) := by
  have hWn : ∀ x : ℕ, x ≤ S + 16 * (Bd + i + W1 + 8) → (x : ℤ) ≤ W := fun x hx =>
    le_trans (Int.ofNat_le.mpr hx) hW
  have hW1 : (1 : ℤ) ≤ W := hWn 1 (by omega)
  have hSW : (S : ℤ) ≤ W := hWn S (by omega)
  obtain ⟨hc, hkk, hW0⟩ := sr2lake3g_divmod hi
  have hci : i / W1 ≤ i := Nat.div_le_self _ _
  have hr := sr2lake3_pm_lt (P := P) (Q := Q) (kk := i % W1) (by omega)
  rw [hPQ] at hr
  generalize hcd : i / W1 = cc at hc hci
  generalize hkd : i % W1 = kk at hkk hr
  have hHS : H + 6 ≤ S := by have := (hH 5 (by norm_num)).2; omega
  refine pre (kH := 0) (H := H) (fun s => ([W1, A1, A2, P, Q, fl] : List ℕ).getD s 0) hSW 6 0
    [H, PB, i] (by simp) rfl (by simpa using hHS) (fun s hs => ?_) ?_
  · obtain ⟨h1, h2⟩ := hH s hs
    refine ⟨by simpa using h1, Or.inl (by simpa using h2), hWn _ ?_⟩
    simp only [Nat.zero_add]
    interval_cases s <;> simp <;> omega
  have he : [H, PB, i] ++ (List.range 6).map
      (fun s => ([W1, A1, A2, P, Q, fl] : List ℕ).getD (0 + s) 0) =
      [H, PB, i, W1, A1, A2, P, Q, fl] := by simp [List.range_succ]
  rw [he]
  have V : ∀ (e : List ℕ) (k y : ℕ), k < e.length → e.getD k 0 = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (.v k) e y 15 := fun e k y h1 h2 h3 => vat h1 h2 h3
  have dv := ldiv (env := [H, PB, i, W1, A1, A2, P, Q, fl]) (ℓ := 9) (by simp)
    (V _ 2 i (by simp) rfl (hWn i (by omega)))
    (V ([H, PB, i, W1, A1, A2, P, Q, fl] ++ [i]) 3 W1 (by simp) rfl (hWn W1 (by omega))) hW0
    (hWn _ (by omega))
  rw [hcd] at dv
  have md := lmd (env := [H, PB, i, W1, A1, A2, P, Q, fl, cc]) (ℓ := 10) (by simp)
    (V _ 2 i (by simp) rfl (hWn i (by omega)))
    (V ([H, PB, i, W1, A1, A2, P, Q, fl, cc] ++ [i]) 3 W1 (by simp) rfl (hWn W1 (by omega))) hW0
    (hWn _ (by omega))
  rw [hkd] at md
  set E2 := [H, PB, i, W1, A1, A2, P, Q, fl, cc, kk] with hE2
  have vk := V E2 10 kk (by simp [hE2]) rfl (hWn kk (by omega))
  have vP := V E2 6 P (by simp [hE2]) rfl (hWn P (by omega))
  have vQ := V E2 7 Q (by simp [hE2]) rfl (hWn Q (by omega))
  have rr := lt vk vP (p := Sr2lnkrexE.add (.v 7) (.v 10)) (q := Sr2lnkrexE.sub (.v 10) (.v 6))
    (vp := Q + kk) (vq := kk - P) (tp := 50) (tq := 57)
    (fun _ => add vQ vk (hWn _ (by omega))) (fun _ => sub vk vP)
  have er : (if kk < P then Q + kk else kk - P) = sr2lake3Pm P Q kk := rfl
  rw [er] at rr
  generalize sr2lake3Pm P Q kk = r at rr hr ⊢
  set E3 := E2 ++ [r] with hE3
  have hE3' : E3 = [H, PB, i, W1, A1, A2, P, Q, fl, cc, kk, r] := by rw [hE3, hE2]; rfl
  obtain ⟨q1, q2, q3⟩ := hA1 cc hc r hr
  have hcW : cc * W1 ≤ S := by
    have : cc * W1 + r < PB := by omega
    omega
  have AD : ∀ A, A ≤ S → A + cc * W1 + r < PB → Sr2lnkrexG W S PB D ν
      (.add (.v (if A = A1 then 4 else 5)) (.add (.mul (.v 9) (.v 3)) (.v 11))) E3 (A + cc * W1 + r)
      80 → True := fun _ _ _ _ => trivial
  clear AD
  have rdA : ∀ (k A : ℕ), k < 12 → E3.getD k 0 = A → A + cc * W1 + r < PB →
      Sr2lnkrexG W S PB D ν (.add (.v k) (.add (.mul (.v 9) (.v 3)) (.v 11))) E3
        (A + cc * W1 + r) 125 := by
    intro k A hk eA hlt
    have vA := V E3 k A (by rw [hE3']; simp; omega) eA (hWn A (by omega))
    have vc := V E3 9 cc (by rw [hE3']; simp) (by rw [hE3']; rfl) (hWn cc (by omega))
    have vW := V E3 3 W1 (by rw [hE3']; simp) (by rw [hE3']; rfl) (hWn W1 (by omega))
    have vr := V E3 11 r (by rw [hE3']; simp) (by rw [hE3']; rfl) (hWn r (by omega))
    have := add vA (add (mul vc vW (hWn _ (by omega))) vr (hWn _ (by omega))) (hWn _ (by omega))
    rw [← Nat.add_assoc] at this
    exact this.mono (by omega)
  have ldd := ldv (rdA 4 A1 (by norm_num) (by rw [hE3']; rfl) q2) (by omega) (Or.inl q2) q1
    (hWn _ (by omega))
  set d := g1 cc r with hd
  set E4 := E3 ++ [d] with hE4
  have hE4' : E4 = [H, PB, i, W1, A1, A2, P, Q, fl, cc, kk, r, d] := by simp [hE4, hE3']
  have g4 : ∀ k < 12, E4.getD k 0 = E3.getD k 0 := fun k hk =>
    sr2lnkrexm_getD_left _ (by rw [hE3']; simp; omega)
  have v8 := V E4 8 fl (by rw [hE4']; simp) (by rw [hE4']; rfl) (hWn fl (by omega))
  have v12 := V E4 12 d (by rw [hE4']; simp) (by rw [hE4']; rfl) (hWn d (by omega))
  have v3 := V E4 3 W1 (by rw [hE4']; simp) (by rw [hE4']; rfl) (hWn W1 (by omega))
  have C : ∀ m : ℕ, m ≤ 3 → Sr2lnkrexG W S PB D ν (.c m) E4 m 10 := fun m hm =>
    c (hWn m (by omega))
  have hl4 : E4.length = 13 := by rw [hE4']; rfl
  have md2 := lmd (env := E4) (ℓ := 13) hl4 v12 (c (env := E4 ++ [d]) (n := 2)
    (hWn 2 (by omega))) (by norm_num) (hWn _ (by omega))
  have dv2 := ldiv (env := E4) (ℓ := 13) hl4 v12 (c (env := E4 ++ [d]) (n := 2)
    (hWn 2 (by omega))) (by norm_num) (hWn _ (by omega))
  have hTd : sr2lnkrexmLdT d 2 ≤ sr2lnkrexmLdT Bd 2 := sr2lnkrexm_ldT_mono' (by omega)
  have b0 := lt v12 v3 (p := Sr2lnkrexE.c 0) (q := Sr2lnkrexE.c 1) (vp := 0) (vq := 1)
    (tp := 10) (tq := 10) (fun _ => C 0 (by omega)) (fun _ => C 1 (by omega))
  have b3 : fl = 3 → Sr2lnkrexG W S PB D ν
      (.eq (sr2lnkrexmLmd 13 (.v 12) (.c 2)) (.c 1) (sr2lnkrexmLdiv 13 (.v 12) (.c 2))
        (.ld (.add (.v 5) (.add (.mul (.v 9) (.v 3)) (.v 11))))) E4
      (if d % 2 = 1 then d / 2 else g2 cc r) (2 * sr2lnkrexmLdT Bd 2 + 600) := by
    intro h3
    obtain ⟨p1, p2, p3⟩ := hA2 h3 cc hc r hr
    have rd5 : Sr2lnkrexG W S PB D ν (.add (.v 5) (.add (.mul (.v 9) (.v 3)) (.v 11))) E4
        (A2 + cc * W1 + r) 125 := by
      have vA := V E4 5 A2 (by rw [hE4']; simp) (by rw [hE4']; rfl) (hWn A2 (by omega))
      have vc := V E4 9 cc (by rw [hE4']; simp) (by rw [hE4']; rfl) (hWn cc (by omega))
      have vW := V E4 3 W1 (by rw [hE4']; simp) (by rw [hE4']; rfl) (hWn W1 (by omega))
      have vr := V E4 11 r (by rw [hE4']; simp) (by rw [hE4']; rfl) (hWn r (by omega))
      have := add vA (add (mul vc vW (hWn _ (by omega))) vr (hWn _ (by omega))) (hWn _ (by omega))
      rw [← Nat.add_assoc] at this
      exact this.mono (by omega)
    have l5 := ldv rd5 (by omega) (Or.inl p2) p1 (hWn _ (by omega))
    have := eq md2 (C 1 (by omega)) (fun _ => dv2) (fun _ => l5)
    exact this.mono (by simp only [max_def]; split_ifs <;> omega)
  have b2 := fun (h0 : ¬ fl = 0) (h1 : ¬ fl = 1) =>
    eq v8 (C 2 (by omega)) (fun _ => md2) (fun h => b3 (by omega))
  have b1 := fun (h0 : ¬ fl = 0) =>
    eq v8 (C 1 (by omega)) (fun _ => v12) (fun h1 => b2 h0 h1)
  have b := eq v8 (C 0 (by omega)) (fun _ => b0) (fun h0 => b1 h0)
  have hv : (if fl = 0 then (if d < W1 then 0 else 1) else if fl = 1 then d else
      if fl = 2 then d % 2 else if d % 2 = 1 then d / 2 else g2 cc r) =
      sr2lake3DsV fl W1 d (g2 cc r) := rfl
  rw [hv] at b
  rw [hE4] at b
  refine (lett dv (lett md (lett rr (lett ldd b)))).mono ?_
  unfold sr2lake3DsT
  have hT1 : sr2lnkrexmLdT i W1 ≤ sr2lnkrexmLdT i W1 := le_rfl
  simp only [max_def]
  split_ifs <;> omega

end Sr2lnkrexG

/-! ## The four readings -/

section Read

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)



/-- **RC** (`fl = 0`, `A1 = REL`): the row crossing flag. -/
theorem sr2lake3_ds_RC (c kk e : ℕ) (hkk : kk < lay.OT + lay.FT) :
    sr2lake3DsV 0 (lay.FT + lay.OT) (sr2lake4Rel φ c (sr2lake3Rr lay kk)) e =
      (sr2lake3TC φ (sr2lagTbOf lay c) kk).toNat := by
  rw [sr2lake3_TC_eq φ c kk hkk]
  unfold sr2lake3DsV sr2lake3X
  by_cases h : sr2lake4Rel φ c (sr2lake3Rr lay kk) < lay.FT + lay.OT
  · simp [h, show ¬ lay.FT + lay.OT ≤ sr2lake4Rel φ c (sr2lake3Rr lay kk) by omega]
  · simp [h, show lay.FT + lay.OT ≤ sr2lake4Rel φ c (sr2lake3Rr lay kk) by omega]

/-- **RI** (`fl = 1`, `A1 = TR`): the row index. -/
theorem sr2lake3_ds_RI (W1 c kk e : ℕ) (hkk : kk < lay.OT + lay.FT) :
    sr2lake3DsV 1 W1 (sr2lake3TRv φ c (sr2lake3Rr lay kk)) e =
      sr2lake3TI φ (sr2lagTbOf lay c) kk := by
  rw [sr2lake3_TI_eq φ c kk hkk]; rfl

/-- **PC** (`fl = 2`, `A1 = SD`): the pool crossing flag. -/
theorem sr2lake3_ds_PC (W1 c kk e : ℕ) (hkk : kk < lay.OS + lay.FS) :
    sr2lake3DsV 2 W1 (sr2lake3DSt φ c (sr2lake3Sg lay kk) (lay.FT + lay.OT)) e =
      (sr2lake3SC φ (sr2lagTbOf lay c) kk).toNat := by
  rw [sr2lake3_SC_eq φ c kk hkk]
  unfold sr2lake3DsV
  rw [sr2lake3_dSt_eq]
  by_cases h : sr2lake3Sg lay kk ∈ sr2lake3GD φ c <;> simp [h] <;> omega

/-- **PI** (`fl = 3`, `A1 = SD`, `A2 = SN`): the pool index. -/
theorem sr2lake3_ds_PI (W1 c kk : ℕ) (hkk : kk < lay.OS + lay.FS) :
    sr2lake3DsV 3 W1 (sr2lake3DSt φ c (sr2lake3Sg lay kk) (lay.FT + lay.OT))
        (sr2lake3SNv φ c (sr2lake3Sg lay kk)) =
      sr2lake3SI φ (sr2lagTbOf lay c) kk := by
  rw [sr2lake3_SI_eq φ c kk hkk]
  unfold sr2lake3DsV
  rw [sr2lake3_dSt_eq]
  by_cases h : sr2lake3Sg lay kk ∈ sr2lake3GD φ c
  · simp only [h, if_true]
    generalize (sr2lake3GD φ c).idxOf (sr2lake3Sg lay kk) = q
    have : (2 * q + 1) % 2 = 1 := by omega
    simp only [this, if_true, show (3 : ℕ) ≠ 0 by norm_num, show (3 : ℕ) ≠ 1 by norm_num,
      show (3 : ℕ) ≠ 2 by norm_num, if_false]
    omega
  · simp only [h, if_false]
    generalize (sr2lake3GD φ c).idxOf (sr2lake3Sg lay kk) = q
    have : ¬ (2 * q + 0) % 2 = 1 := by omega
    simp only [this, if_false, show (3 : ℕ) ≠ 0 by norm_num, show (3 : ℕ) ≠ 1 by norm_num,
      show (3 : ℕ) ≠ 2 by norm_num]

end Read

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
# W16(a) affine kind RAM, wTups: the per-edge row/name words (`ModSr2LayAffineKindRamTuRw`)

Prefix `sr2lake3`. One generic expression `sr2lake3RwE uE preE` over edge `i` of the wEdges table
(`EDG + 1 + 5i + t`), header `[EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP]` (levels `3 … 13`):
`x = EDG[1+5i+OFF]`, `et = EDG[1+5i+4]`, `cc = TC[et]`, `base = cc·WR`, `u = uE`,
`N = num / w + 1`, value

  `(pre + ((u % 2^U)·N + u / w)) · 2^(Σ_k (1 − C k)) + Σ_k (1 − C k)·[u.testBit (U+k)]·2^(I k)`

with `C k = CT[base + k]`, `I k = IT[base + k]` (`k < WR`). Rule **`sr2lake3_rwE`**. The row word
(EROW: `uE = v 14`, `pre = 0`) and name word (ENAME: `uE = POOL[x]`, `pre = (x / nP)·(2^U·N)`)
are its instances.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The common part of the slot words. -/
def sr2lake3RwC : Sr2lnkrexE := sub (c 1) (ld (add (v 6) (add (v 17) (v 20))))

/-- **Row/name word**: levels `14` x, `15` et, `16` cc, `17` base, `18` u, `19` N. -/
def sr2lake3RwE (uE preE : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lake3Pre 0 0 11
    (lett (ld (add (v 3) (add (add (c 1) (mul (c 5) (v 2))) (v 4))))
      (lett (ld (add (v 3) (add (add (c 1) (mul (c 5) (v 2))) (c 4))))
        (lett (ld (add (v 5) (v 15)))
          (lett (mul (v 16) (v 8))
            (lett uE
              (lett (add (sr2lnkrexmLdiv 19 (v 11) (v 10)) (c 1))
                (add (mul (add preE (add (mul (sr2lnkrexmLmd 20 (v 18) (pow2 (v 9))) (v 19))
                      (sr2lnkrexmLdiv 20 (v 18) (v 10))))
                    (pow2 (red .sum (v 8) (c 0) sr2lake3RwC)))
                  (sr2lkrtaSS 8 sr2lake3RwC (sr2lkrtaTb 21 (v 18) (add (v 9) (v 20)))
                    (ld (add (v 7) (add (v 17) (v 20))))))))))))

/-- The value of the row/name word. -/
def sr2lake3RwV (gC gI : ℕ → ℕ) (WR U w num u pre : ℕ) : ℕ :=
  (pre + ((u % 2 ^ U) * (num / w + 1) + u / w)) * 2 ^ (∑ k ∈ range WR, (1 - gC k)) +
    ∑ k ∈ range WR, (1 - gC k) * (u.testBit (U + k)).toNat * 2 ^ gI k

/-- The time of the row/name word. -/
def sr2lake3RwT (tu tp WR U w num Bu Bi : ℕ) : ℕ :=
  tu + tp + sr2lnkrexmLdT num w + sr2lnkrexmLdT (2 ^ Bu) (2 ^ U) + sr2lnkrexmLdT (2 ^ Bu) w +
    30 * U + WR * (sr2lkrtaTbT Bu + 30 * Bi + 900) + 30 * WR + 2500 + 80 * 11

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 16000000 in
/-- **The row/name word rule.** -/
theorem sr2lake3_rwE {H EDG OFF TC CT IT WR U w num POOL nP i x et cc u pre Bu Bi K tu tp : ℕ}
    {uE preE : Sr2lnkrexE} (gC gI : ℕ → ℕ)
    (hH : ∀ s < 11, ν (H + s) =
      (([EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP] : List ℕ).getD s 0 : ℤ) ∧ H + s < PB)
    (hPS : PB ≤ S)
    (hx : ν (EDG + (1 + 5 * i + OFF)) = (x : ℤ) ∧ EDG + (1 + 5 * i + OFF) < PB)
    (het : ν (EDG + (1 + 5 * i + 4)) = (et : ℤ) ∧ EDG + (1 + 5 * i + 4) < PB)
    (hcc : ν (TC + et) = (cc : ℤ) ∧ TC + et < PB)
    (hC : ∀ k < WR, ν (CT + (cc * WR + k)) = (gC k : ℤ) ∧ CT + (cc * WR + k) < PB ∧ gC k ≤ 1)
    (hI : ∀ k < WR, ν (IT + (cc * WR + k)) = (gI k : ℤ) ∧ IT + (cc * WR + k) < PB ∧ gI k ≤ Bi)
    (hu : Sr2lnkrexG W S PB D ν uE
      [H, PB, i, EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP, x, et, cc, cc * WR] u tu)
    (hpre : Sr2lnkrexG W S PB D ν preE
      [H, PB, i, EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP, x, et, cc, cc * WR, u,
        num / w + 1] pre tp)
    (hCT : CT ≤ S) (hIT : IT ≤ S) (hPO : POOL ≤ S) (hw : 1 ≤ w) (huB : u < 2 ^ Bu)
    (hUB : U + WR + 1 ≤ Bu)
    (hK : (pre + (2 ^ U * (num / w + 1) + u)) * 2 ^ WR + WR * 2 ^ Bi ≤ K)
    (hW : ((S + 32 * (K + 2 * 2 ^ Bu + 2 ^ Bi + Bi + num + w + i + x + et + cc + cc * WR + WR + U +
      Bu + nP + 8) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lake3RwE uE preE) [H, PB, i]
      (sr2lake3RwV gC gI WR U w num u pre) (sr2lake3RwT tu tp WR U w num Bu Bi) := by
  generalize hPBu : 2 ^ Bu = PBu at hW
  generalize hPBi : 2 ^ Bi = PBi at hW
  generalize hCW : cc * WR = CW at hW
  have hWn : ∀ y : ℕ, y ≤ S + 32 * (K + 2 * PBu + PBi + Bi + num + w + i + x + et + cc +
      CW + WR + U + Bu + nP + 8) → (y : ℤ) ≤ W := fun y hy =>
    le_trans (Int.ofNat_le.mpr hy) hW
  have hW1 : (1 : ℤ) ≤ W := hWn 1 (by omega)
  have hSW : (S : ℤ) ≤ W := hWn S (by omega)
  have hHS : H + 11 ≤ S := by have := (hH 10 (by norm_num)).2; omega
  have hUp : 2 ^ U ≤ 2 ^ Bu := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hWp : 2 ^ WR ≤ 2 ^ Bu := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hUl : U < 2 ^ U := Nat.lt_two_pow_self
  have hWl : WR < 2 ^ WR := Nat.lt_two_pow_self
  have hBl : Bi < 2 ^ Bi := Nat.lt_two_pow_self
  have hN1 : num / w ≤ num := Nat.div_le_self _ _
  have huw : u / w ≤ u := Nat.div_le_self _ _
  have hum : u % 2 ^ U < 2 ^ U := Nat.mod_lt _ (by positivity)
  have hsC : ∑ k ∈ range WR, (1 - gC k) ≤ WR := by
    calc ∑ k ∈ range WR, (1 - gC k) ≤ ∑ _k ∈ range WR, 1 := sum_le_sum fun _ _ => by omega
      _ = WR := by simp
  have hsCp : 2 ^ (∑ k ∈ range WR, (1 - gC k)) ≤ 2 ^ WR := Nat.pow_le_pow_right (by norm_num) hsC
  have hSS : ∑ k ∈ range WR, (1 - gC k) * (u.testBit (U + k)).toNat * 2 ^ gI k ≤ WR * 2 ^ Bi := by
    calc ∑ k ∈ range WR, (1 - gC k) * (u.testBit (U + k)).toNat * 2 ^ gI k
        ≤ ∑ _k ∈ range WR, 2 ^ Bi := sum_le_sum fun k hk => by
          have h1 : (1 - gC k) * (u.testBit (U + k)).toNat ≤ 1 := by
            cases u.testBit (U + k) <;> simp
          have h2 : 2 ^ gI k ≤ 2 ^ Bi :=
            Nat.pow_le_pow_right (by norm_num) (hI k (mem_range.mp hk)).2.2
          calc (1 - gC k) * (u.testBit (U + k)).toNat * 2 ^ gI k ≤ 1 * 2 ^ gI k :=
                Nat.mul_le_mul_right _ h1
            _ ≤ 2 ^ Bi := by omega
      _ = WR * 2 ^ Bi := by simp
  generalize hWBe : WR * 2 ^ Bi = WB at hK hSS
  have hP1 : (pre + ((u % 2 ^ U) * (num / w + 1) + u / w)) * 2 ^ (∑ k ∈ range WR, (1 - gC k)) ≤
      (pre + (2 ^ U * (num / w + 1) + u)) * 2 ^ WR :=
    Nat.mul_le_mul (by have := Nat.mul_le_mul_right (num / w + 1) hum.le; omega) hsCp
  have hP0 : (u % 2 ^ U) * (num / w + 1) ≤ 2 ^ U * (num / w + 1) :=
    Nat.mul_le_mul_right _ hum.le
  have hP2 : pre + ((u % 2 ^ U) * (num / w + 1) + u / w) ≤
      (pre + (2 ^ U * (num / w + 1) + u)) * 2 ^ WR := by
    have : 1 ≤ 2 ^ WR := Nat.one_le_two_pow
    have := Nat.mul_le_mul_left (pre + (2 ^ U * (num / w + 1) + u)) this
    omega
  have hPK := le_trans hP2 (le_trans (Nat.le_add_right _ _) hK)
  have hAK := le_trans (Nat.add_le_add hP1 hSS) hK
  generalize hA1e : (pre + (2 ^ U * (num / w + 1) + u)) * 2 ^ WR = A1 at hK hP1 hP2
  generalize hA2e : (pre + ((u % 2 ^ U) * (num / w + 1) + u / w)) *
    2 ^ (∑ k ∈ range WR, (1 - gC k)) = A2 at hP1 hAK
  generalize hP0e : (u % 2 ^ U) * (num / w + 1) = P0 at hP0 hP2 hA2e hPK
  generalize hQe : 2 ^ U * (num / w + 1) = Q at hP0 hK hA1e
  have hQ : 2 ^ U ≤ Q := by rw [← hQe]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  generalize hUW : u / w = UW at hPK hP2 hA2e huw
  refine Sr2lnkrexG.mono (t := sr2lake3RwT tu tp WR U w num Bu Bi - 80 * 11 + 80 * 11) ?_
    (by unfold sr2lake3RwT; omega)
  refine Sr2lnkrexG.pre (kH := 0) (H := H)
    (fun s => ([EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP] : List ℕ).getD s 0) hSW 11 0
    [H, PB, i] (by simp) rfl (by simpa using hHS) (fun s hs => ?_) ?_
  · obtain ⟨h1, h2⟩ := hH s hs
    refine ⟨by simpa using h1, Or.inl (by simpa using h2), hWn _ ?_⟩
    simp only [Nat.zero_add]
    have := hx.2; have := het.2; have := hcc.2
    interval_cases s <;> simp <;> omega
  have he : [H, PB, i] ++ (List.range 11).map
      (fun s => ([EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP] : List ℕ).getD (0 + s) 0) =
      [H, PB, i, EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP] := by simp [List.range_succ]
  rw [he]
  have V : ∀ (e : List ℕ) (k y : ℕ), k < e.length → e.getD k 0 = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (.v k) e y 15 := fun e k y h1 h2 h3 => vat h1 h2 h3
  have C : ∀ (e : List ℕ) (m : ℕ), m ≤ 5 → Sr2lnkrexG W S PB D ν (.c m) e m 10 := fun e m hm =>
    c (hWn m (by omega))
  have hx2 := hx.2; have het2 := het.2; have hcc2 := hcc.2
  -- x
  have ax : ∀ (e : List ℕ), 14 ≤ e.length → e.getD 3 0 = EDG → e.getD 2 0 = i →
      ∀ (o : Sr2lnkrexE) (ov : ℕ), Sr2lnkrexG W S PB D ν o e ov 15 → EDG + (1 + 5 * i + ov) < PB →
      Sr2lnkrexG W S PB D ν (.add (.v 3) (.add (.add (.c 1) (.mul (.c 5) (.v 2))) o)) e
        (EDG + (1 + 5 * i + ov)) 145 := by
    intro e hl e3 e2 o ov ho hlt
    have m5 := mul (C e 5 (by norm_num)) (V e 2 i (by omega) e2 (hWn i (by omega)))
      (hWn (5 * i) (by omega))
    have a1 := add (C e 1 (by norm_num)) m5 (hWn (1 + 5 * i) (by omega))
    have a2 := add a1 ho (hWn (1 + 5 * i + ov) (by omega))
    have a3 := add (V e 3 EDG (by omega) e3 (hWn EDG (by omega))) a2 (hWn _ (by omega))
    exact a3.mono (by omega)
  have lx := ldv (ax [H, PB, i, EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP] (by simp) rfl rfl
    (.v 4) OFF (V _ 4 OFF (by simp) rfl (hWn OFF (by omega))) hx2) (by omega) (Or.inl hx2) hx.1
    (hWn x (by omega))
  have let' := ldv (ax [H, PB, i, EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP, x] (by simp) rfl
    rfl (.c 4) 4 ((C _ 4 (by norm_num)).mono (by omega)) het2) (by omega) (Or.inl het2) het.1
    (hWn et (by omega))
  have lcc := ldv (add (V [H, PB, i, EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP, x, et] 5 TC
      (by simp) rfl (hWn TC (by omega)))
    (V [H, PB, i, EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP, x, et] 15 et (by simp) rfl
      (hWn et (by omega))) (hWn _ (by omega))) (by omega) (Or.inl hcc2) hcc.1 (hWn cc (by omega))
  have lb := mul (V [H, PB, i, EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP, x, et, cc] 16 cc
      (by simp) rfl (hWn cc (by omega)))
    (V [H, PB, i, EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP, x, et, cc] 8 WR (by simp) rfl
      (hWn WR (by omega))) (hWn (cc * WR) (by omega))
  have hu2 : u ≤ PBu := by omega
  have lN := add (ldiv (ℓ := 19)
      (env := [H, PB, i, EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP, x, et, cc, cc * WR, u])
      (by simp) (V _ 11 num (by simp) rfl (hWn num (by omega)))
      (V ([H, PB, i, EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP, x, et, cc, cc * WR, u] ++
        [num]) 10 w (by simp) rfl (hWn w (by omega))) hw (hWn _ (by omega)))
    (C _ 1 (by norm_num)) (hWn (num / w + 1) (by omega))
  set E20 := [H, PB, i, EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP, x, et, cc, cc * WR, u,
    num / w + 1] with hE20
  have hl20 : E20.length = 20 := by rw [hE20]; rfl
  have vu := V E20 18 u (by omega) (by rw [hE20]; rfl) (hWn u (by omega))
  have hUP : 2 ^ U ≤ PBu := by omega
  have lm := lmd (ℓ := 20) hl20 vu
    (pow2 (V (E20 ++ [u]) 9 U (by simp [hE20]) (by rw [hE20]; rfl) (hWn U (by omega)))
      (hWn _ (by omega))) (Nat.one_le_two_pow) (hWn _ (by omega))
  have mN := mul lm (V E20 19 (num / w + 1) (by omega) (by rw [hE20]; rfl)
    (hWn _ (by omega))) (by rw [hP0e]; exact hWn P0 (by omega))
  rw [hP0e] at mN
  have dw := ldiv (ℓ := 20) hl20 vu (V (E20 ++ [u]) 10 w (by simp [hE20]) (by rw [hE20]; rfl)
    (hWn w (by omega))) hw (hWn _ (by omega))
  rw [hUW] at dw
  have aA := add hpre (add mN dw (hWn _ (by omega))) (hWn _ (by omega))
  -- the count
  have rC : ∀ k < WR, Sr2lnkrexG W S PB D ν sr2lake3RwC (E20 ++ [k]) (1 - gC k) 137 := by
    intro k hk
    obtain ⟨c1, c2, c3⟩ := hC k hk
    have a := add (V (E20 ++ [k]) 6 CT (by simp [hE20]) (by rw [hE20]; rfl) (hWn CT (by omega)))
      (add (V (E20 ++ [k]) 17 (cc * WR) (by simp [hE20]) (by rw [hE20]; rfl) (hWn _ (by omega)))
        (V (E20 ++ [k]) 20 k (by simp [hE20]) (by rw [hE20]; rfl)
        (hWn k (by omega))) (hWn _ (by omega))) (hWn _ (by omega))
    have l := ldv a (by omega) (Or.inl c2) c1 (hWn _ (by omega))
    exact sub (C _ 1 (by norm_num)) l
  have hWR := hWn (WR + 1) (by omega)
  push_cast at hWR
  have sm := sum (fun k => 1 - gC k) (V E20 8 WR (by omega) (by rw [hE20]; rfl)
    (hWn WR (by omega))) hWR rC (hWn _ (by omega))
  have hsP : 2 ^ (∑ k ∈ range WR, (1 - gC k)) ≤ PBu := by omega
  have pS := pow2 sm (hWn _ (by omega))
  have mA := mul aA pS (by rw [hA2e]; exact hWn A2 (by omega))
  rw [hA2e] at mA
  -- the slot sum
  have rB : ∀ k < WR, Sr2lnkrexG W S PB D ν (sr2lkrtaTb 21 (.v 18) (.add (.v 9) (.v 20)))
      (E20 ++ [k]) (u.testBit (U + k)).toNat (sr2lkrtaTbT Bu + 65) := by
    intro k hk
    have hp : 2 ^ (U + k + 1) ≤ 2 ^ Bu := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := tb (ℓ := 21) (by simp [hE20])
      (V (E20 ++ [k]) 18 u (by simp [hE20]) (by rw [hE20]; rfl) (hWn u (by omega)))
      (add (V (E20 ++ [k] ++ [u]) 9 U (by simp [hE20]) (by rw [hE20]; rfl) (hWn U (by omega)))
        (V (E20 ++ [k] ++ [u]) 20 k (by simp [hE20]) (by rw [hE20]; rfl) (hWn k (by omega)))
        (hWn (U + k) (by omega))) (hWn _ (by omega))
    have ht := sr2lkrta_tbT0_le (x := u) (i := U + k) huB (by omega)
    exact this.mono (by omega)
  have rI : ∀ k < WR, Sr2lnkrexG W S PB D ν (.ld (.add (.v 7) (.add (.v 17) (.v 20))))
      (E20 ++ [k]) (gI k) 100 := by
    intro k hk
    obtain ⟨c1, c2, c3⟩ := hI k hk
    have a := add (V (E20 ++ [k]) 7 IT (by simp [hE20]) (by rw [hE20]; rfl) (hWn IT (by omega)))
      (add (V (E20 ++ [k]) 17 (cc * WR) (by simp [hE20]) (by rw [hE20]; rfl) (hWn _ (by omega)))
        (V (E20 ++ [k]) 20 k (by simp [hE20]) (by rw [hE20]; rfl)
        (hWn k (by omega))) (hWn _ (by omega))) (hWn _ (by omega))
    exact ldv a (by omega) (Or.inl c2) c1 (hWn _ (by omega))
  have ss := slotSum (kn := 8) (n := WR) (wB := Bi) (by omega) (by rw [hE20]; rfl) hWR rC rB rI
    (fun k hk => ⟨by omega, by cases u.testBit (U + k) <;> simp⟩) (fun k hk => (hI k hk).2.2)
    (fun k hk => by
      have h1 := (hI k hk).2.2
      have h2 : 2 ^ gI k ≤ 2 ^ Bi := Nat.pow_le_pow_right (by norm_num) h1
      exact hWn _ (by omega)) (hWn _ (by omega))
  have fin := add mA ss (hWn _ (by omega))
  have hv : sr2lake3RwV gC gI WR U w num u pre = A2 +
      ∑ k ∈ range WR, (1 - gC k) * (u.testBit (U + k)).toNat * 2 ^ gI k := by
    unfold sr2lake3RwV; rw [hP0e, hUW, hA2e]
  rw [hv]
  refine (lett lx (lett let' (lett lcc (lett lb (lett hu (lett lN fin)))))).mono ?_
  have t1 : sr2lnkrexmLdT u (2 ^ U) ≤ sr2lnkrexmLdT (2 ^ Bu) (2 ^ U) :=
    sr2lnkrexm_ldT_mono' (by omega)
  have t2 : sr2lnkrexmLdT u w ≤ sr2lnkrexmLdT (2 ^ Bu) w := sr2lnkrexm_ldT_mono' (by omega)
  have t3 : WR * (137 + (sr2lkrtaTbT Bu + 65) + 100 + 30 * Bi + 200) + WR * (137 + 50) ≤
      WR * (sr2lkrtaTbT Bu + 30 * Bi + 900) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have t4 : 30 * (∑ k ∈ range WR, (1 - gC k)) ≤ 30 * WR := by omega
  unfold sr2lake3RwT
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
# W16(a) affine kind RAM, wTups: the per-edge row and name words (`ModSr2LayAffineKindRamTuSl`)

Prefix `sr2lake3`. Instances of `sr2lake3RwE`:
* **EROW** `sr2lake3ErE` (`OFF = 2`, `u = x = v`, `pre = 0`; tables RC/RI, `WR = OT + FT`,
  `U = UT`, `w = tgtW`, `num = numR`): rule **`sr2lake3_erE`**;
* **ENAME** `sr2lake3EnE` (`OFF = 1`, `x = j`, `u = POOL[j] = π j`, `pre = (j / nP)·(2^US·N)`;
  tables PC/PI, `WR = OS + FS`, `U = US`, `w = srcW`, `num = nP`): rule **`sr2lake3_enE`**.
Readings: **`sr2lake3_rwV_row`** (`= erow` of the edge at base tuple `TbOf c`) and
**`sr2lake3_rwV_name`** (`= ename`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

section Math

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) (τ : Sr2lagTb)

theorem sr2lake3_one_sub_toNat (b : Bool) : 1 - b.toNat = (!b).toNat := by cases b <;> rfl

/-- The common count by row descriptors. -/
theorem sr2lake3_cm_count :
    ∑ k ∈ range (lay.OT + lay.FT), (1 - (sr2lake3TC φ τ k).toNat) =
      (sr2lagCmF φ τ).length + (sr2lagCmO φ τ).length := by
  rw [sum_range_add]
  have h1 : ∑ k ∈ range lay.OT, (1 - (sr2lake3TC φ τ k).toNat) =
      ∑ k ∈ range lay.OT, (decide (k ∉ sr2lagCrO φ τ)).toNat := by
    refine sum_congr rfl fun k hk => ?_
    unfold sr2lake3TC; rw [if_pos (mem_range.mp hk), sr2lake3_one_sub_toNat]; simp
  have h2 : ∑ k ∈ range lay.FT, (1 - (sr2lake3TC φ τ (lay.OT + k)).toNat) =
      ∑ k ∈ range lay.FT, (decide (k ∉ sr2lagCrF φ τ)).toNat := by
    refine sum_congr rfl fun k hk => ?_
    unfold sr2lake3TC
    rw [if_neg (by omega), Nat.add_sub_cancel_left, sr2lake3_one_sub_toNat]; simp
  rw [h1, h2, sr2lake3_sum_toNat, sr2lake3_sum_toNat, Nat.add_comm]
  rfl

/-- The non-crossing count by pool descriptors. -/
theorem sr2lake3_nc_count :
    ∑ k ∈ range (lay.OS + lay.FS), (1 - (sr2lake3SC φ τ k).toNat) =
      (sr2lagNcF φ τ).length + (sr2lagNcO φ τ).length := by
  rw [sum_range_add]
  have h1 : ∑ k ∈ range lay.OS, (1 - (sr2lake3SC φ τ k).toNat) =
      ∑ k ∈ range lay.OS, (decide (k ∉ sr2lagDCrO φ τ)).toNat := by
    refine sum_congr rfl fun k hk => ?_
    unfold sr2lake3SC; rw [if_pos (mem_range.mp hk), sr2lake3_one_sub_toNat]; simp
  have h2 : ∑ k ∈ range lay.FS, (1 - (sr2lake3SC φ τ (lay.OS + k)).toNat) =
      ∑ k ∈ range lay.FS, (decide (k ∉ sr2lagDCrF φ τ)).toNat := by
    refine sum_congr rfl fun k hk => ?_
    unfold sr2lake3SC
    rw [if_neg (by omega), Nat.add_sub_cancel_left, sr2lake3_one_sub_toNat]; simp
  rw [h1, h2, sr2lake3_sum_toNat, sr2lake3_sum_toNat, Nat.add_comm]
  rfl

theorem sr2lake3_ss_ite (n : ℕ) (C : ℕ → Bool) (I : ℕ → ℕ) (B : ℕ → Bool) :
    ∑ k ∈ range n, (1 - (C k).toNat) * (B k).toNat * 2 ^ I k =
      ∑ k ∈ range n, if C k = false ∧ B k = true then 2 ^ I k else 0 :=
  sum_congr rfl fun k _ => by cases C k <;> cases B k <;> simp

/-- **The row word reading.** -/
theorem sr2lake3_rwV_row (numR v : ℕ) :
    sr2lake3RwV (fun k => (sr2lake3TC φ τ k).toNat) (sr2lake3TI φ τ) (lay.OT + lay.FT) lay.UT
        lay.tgtW numR v 0 =
      ((sr2lagUT lay v * sr2lagNOvT lay numR + sr2lagOvT lay v) *
        2 ^ ((sr2lagCmF φ τ).length + (sr2lagCmO φ τ).length)) + sr2lagComOf φ τ v := by
  unfold sr2lake3RwV
  rw [sr2lake3_cm_count, sr2lake3_ss_ite, sr2lake3_comOf]
  unfold sr2lagUT sr2lagNOvT sr2lagOvT
  ring

/-- **The name word reading.** -/
theorem sr2lake3_rwV_name (nP j a : ℕ) :
    sr2lake3RwV (fun k => (sr2lake3SC φ τ k).toNat) (sr2lake3SI φ τ) (lay.OS + lay.FS) lay.US
        lay.srcW nP a (j / nP * (2 ^ lay.US * (nP / lay.srcW + 1))) =
      ((j / nP * (2 ^ lay.US * sr2lagNOvS lay nP) +
          (sr2lagUS lay a * sr2lagNOvS lay nP + sr2lagOvS lay a)) *
        2 ^ ((sr2lagNcF φ τ).length + (sr2lagNcO φ τ).length)) + sr2lagNcOf φ τ a := by
  unfold sr2lake3RwV
  rw [sr2lake3_nc_count, sr2lake3_ss_ite, sr2lake3_ncOf]
  unfold sr2lagUS sr2lagNOvS sr2lagOvS
  ring

end Math

/-- **EROW**: the row word of edge `i`. -/
def sr2lake3ErE : Sr2lnkrexE := sr2lake3RwE (v 14) (c 0)

/-- **ENAME**: the name word of edge `i`. -/
def sr2lake3EnE : Sr2lnkrexE :=
  sr2lake3RwE (ld (add (v 12) (v 14)))
    (mul (sr2lnkrexmLdiv 20 (v 14) (v 13)) (mul (pow2 (v 9)) (v 19)))

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lake3_erE {H EDG OFF TC CT IT WR U w num POOL nP i x et cc Bu Bi K : ℕ}
    (gC gI : ℕ → ℕ)
    (hH : ∀ s < 11, ν (H + s) =
      (([EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP] : List ℕ).getD s 0 : ℤ) ∧ H + s < PB)
    (hPS : PB ≤ S)
    (hx : ν (EDG + (1 + 5 * i + OFF)) = (x : ℤ) ∧ EDG + (1 + 5 * i + OFF) < PB)
    (het : ν (EDG + (1 + 5 * i + 4)) = (et : ℤ) ∧ EDG + (1 + 5 * i + 4) < PB)
    (hcc : ν (TC + et) = (cc : ℤ) ∧ TC + et < PB)
    (hC : ∀ k < WR, ν (CT + (cc * WR + k)) = (gC k : ℤ) ∧ CT + (cc * WR + k) < PB ∧ gC k ≤ 1)
    (hI : ∀ k < WR, ν (IT + (cc * WR + k)) = (gI k : ℤ) ∧ IT + (cc * WR + k) < PB ∧ gI k ≤ Bi)
    (hCT : CT ≤ S) (hIT : IT ≤ S) (hPO : POOL ≤ S) (hw : 1 ≤ w) (huB : x < 2 ^ Bu) (hUB : U + WR + 1 ≤ Bu)
    (hK : (0 + (2 ^ U * (num / w + 1) + x)) * 2 ^ WR + WR * 2 ^ Bi ≤ K)
    (hW : ((S + 32 * (K + 2 * 2 ^ Bu + 2 ^ Bi + Bi + num + w + i + x + et + cc + cc * WR + WR +
      U + Bu + nP + 8) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lake3ErE [H, PB, i]
      (sr2lake3RwV gC gI WR U w num x 0) (sr2lake3RwT 15 10 WR U w num Bu Bi) := by
  have hWn : ∀ y : ℕ, y ≤ S + 32 * (K + 2 * 2 ^ Bu + 2 ^ Bi + Bi + num + w + i + x + et + cc +
      cc * WR + WR + U + Bu + nP + 8) → (y : ℤ) ≤ W := fun y hy =>
    le_trans (Int.ofNat_le.mpr hy) hW
  have hx0 : (x : ℤ) ≤ W := hWn x (by generalize 2 ^ Bu = A; generalize 2 ^ Bi = B; omega)
  have h00 : ((0 : ℕ) : ℤ) ≤ W := hWn 0 (Nat.zero_le _)
  exact sr2lake3_rwE gC gI hH hPS hx het hcc hC hI
    (vat (by simp) rfl hx0) (c h00) hCT hIT hPO hw huB hUB hK hW

theorem sr2lake3_enE {H EDG OFF TC CT IT WR U w num POOL nP i x et cc a Bu Bi K : ℕ}
    (gC gI : ℕ → ℕ)
    (hH : ∀ s < 11, ν (H + s) =
      (([EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP] : List ℕ).getD s 0 : ℤ) ∧ H + s < PB)
    (hPS : PB ≤ S)
    (hx : ν (EDG + (1 + 5 * i + OFF)) = (x : ℤ) ∧ EDG + (1 + 5 * i + OFF) < PB)
    (het : ν (EDG + (1 + 5 * i + 4)) = (et : ℤ) ∧ EDG + (1 + 5 * i + 4) < PB)
    (hcc : ν (TC + et) = (cc : ℤ) ∧ TC + et < PB)
    (hC : ∀ k < WR, ν (CT + (cc * WR + k)) = (gC k : ℤ) ∧ CT + (cc * WR + k) < PB ∧ gC k ≤ 1)
    (hI : ∀ k < WR, ν (IT + (cc * WR + k)) = (gI k : ℤ) ∧ IT + (cc * WR + k) < PB ∧ gI k ≤ Bi)
    (hpool : ν (POOL + x) = (a : ℤ) ∧ POOL + x < PB)
    (hCT : CT ≤ S) (hIT : IT ≤ S) (hPO : POOL ≤ S) (hw : 1 ≤ w) (hnP : 1 ≤ nP) (huB : a < 2 ^ Bu)
    (hUB : U + WR + 1 ≤ Bu)
    (hK : (x / nP * (2 ^ U * (num / w + 1)) + (2 ^ U * (num / w + 1) + a)) * 2 ^ WR +
      WR * 2 ^ Bi ≤ K)
    (hW : ((S + 32 * (K + 2 * 2 ^ Bu + 2 ^ Bi + Bi + num + w + i + x + et + cc + cc * WR + WR +
      U + Bu + nP + 8) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lake3EnE [H, PB, i]
      (sr2lake3RwV gC gI WR U w num a (x / nP * (2 ^ U * (num / w + 1))))
      (sr2lake3RwT 65 (sr2lnkrexmLdT x nP + 30 * U + 200) WR U w num Bu Bi) := by
  have hWn : ∀ y : ℕ, y ≤ S + 32 * (K + 2 * 2 ^ Bu + 2 ^ Bi + Bi + num + w + i + x + et + cc +
      cc * WR + WR + U + Bu + nP + 8) → (y : ℤ) ≤ W := fun y hy =>
    le_trans (Int.ofNat_le.mpr hy) hW
  have hUp : 2 ^ U ≤ 2 ^ Bu := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hUl : U < 2 ^ U := Nat.lt_two_pow_self
  have hpK : x / nP * (2 ^ U * (num / w + 1)) ≤ K := by
    have : 1 ≤ 2 ^ WR := Nat.one_le_two_pow
    have := Nat.mul_le_mul_left ((x / nP * (2 ^ U * (num / w + 1)) +
      (2 ^ U * (num / w + 1) + a))) this
    omega
  have hN1 : num / w ≤ num := Nat.div_le_self _ _
  have hxn : x / nP ≤ x := Nat.div_le_self _ _
  have hQ : 2 ^ U ≤ 2 ^ U * (num / w + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hQK : 2 ^ U * (num / w + 1) ≤ K := by
    have : 1 ≤ 2 ^ WR := Nat.one_le_two_pow
    have := Nat.mul_le_mul_left ((x / nP * (2 ^ U * (num / w + 1)) +
      (2 ^ U * (num / w + 1) + a))) this
    omega
  generalize hPBu : 2 ^ Bu = PBu at hW hWn hUp huB
  generalize hPBi : 2 ^ Bi = PBi at hW hWn
  generalize hCW : cc * WR = CW at hW hWn
  generalize hP : x / nP * (2 ^ U * (num / w + 1)) = P at hpK ⊢
  generalize hQe : 2 ^ U * (num / w + 1) = Q at hQ hQK hP ⊢
  generalize hXn : x / nP = Xn at hxn hP ⊢
  generalize hNw : num / w = Nw at hN1 hQe ⊢
  have V : ∀ (e : List ℕ) (k y : ℕ), k < e.length → e.getD k 0 = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (.v k) e y 15 := fun e k y h1 h2 h3 => vat h1 h2 h3
  set E20 := [H, PB, i, EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP, x, et, cc, cc * WR,
      a, Nw + 1] with hE20
  have hl : E20.length = 20 := by rw [hE20]; rfl
  have dv := ldiv (ℓ := 20) hl (V E20 14 x (by omega) (by rw [hE20]; rfl) (hWn x (by omega)))
    (V (E20 ++ [x]) 13 nP (by simp [hE20]) (by rw [hE20]; rfl) (hWn nP (by omega))) hnP
    (hWn _ (by omega))
  rw [hXn] at dv
  have pw := pow2 (V E20 9 U (by omega) (by rw [hE20]; rfl) (hWn U (by omega))) (hWn _ (by omega))
  have mq := mul pw (V E20 19 (Nw + 1) (by omega) (by rw [hE20]; rfl) (hWn _ (by omega)))
    (by rw [hQe]; exact hWn Q (by omega))
  rw [hQe] at mq
  have mp := mul dv mq (by rw [hP]; exact hWn P (by omega))
  rw [hP] at mp
  set E18 := [H, PB, i, EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP, x, et, cc, cc * WR]
    with hE18
  have lu := ldv (add (V E18 12 POOL (by rw [hE18]; simp) (by rw [hE18]; rfl) (hWn POOL (by omega)))
    (V E18 14 x (by rw [hE18]; simp) (by rw [hE18]; rfl) (hWn x (by omega))) (hWn _ (by omega)))
    (by have := hpool.2; omega) (Or.inl hpool.2) hpool.1 (hWn a (by omega))
  subst hNw hQe hXn hP hPBu hPBi hCW
  rw [hE20] at mp
  rw [hE18] at lu
  refine (sr2lake3_rwE gC gI hH hPS hx het hcc hC hI lu mp hCT hIT hPO hw huB hUB hK hW).mono ?_
  unfold sr2lake3RwT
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
# W16(a) affine kind RAM, wTups prep, part 2 (`ModSr2LayAffineKindRamTuAT2a`)

Prefix `sr2lakat2`. Agent AT2.

## Survey of the prep chain (my group)

| stage | fill / rule | meets lemma | status |
|---|---|---|---|
| EN | `sr2lake3EnE` | `sr2lakat2_en_meets` (post `RwV ..
| PV/PJ/SB | `sr2lake3_psE` | `sr2lake3t_ps_meets` (fill, TtPs) | fill done; stage wrapper (TopSt `sr2lake3s_st_meets`) missing |
| INV/VOFA/JOFA | Iv/Vo/Jo | `sr2lake3v_inv_meets`, `_vo_meets`, `_jo_meets` | fills done; stage wrappers missing |
| SIG, TT | Sg, Tt | `sr2lake3t_sig_meets`, `sr2lake3t_tt_meets` | fills done; stage wrappers missing |
| prologue (layw, REL, wEdges) | | | missing |
| chain composition (prep body, `Sr2lake3sPost`) | | | missing |

All AT2 fill lemmas share the shape of `sr2lake3t_sig_meets`: header at `H` (outside `[A, A+n)`), every
read cell `< PB` and outside the output range, `PB + D ≤ space`, additive word bound
`space + 16 (B + n + ...) ≤ word` (ER/EN: `32 (K + ... + nE + 5B ...)`); post: the table and
`x < PB` outside the table unchanged. ER/EN were in nobody's list: AT2 took them.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Scratch block of the descriptor expression. -/
def sr2lakat2DsD : ℕ := 3 + sr2lnkrexDep sr2lake3DsE

/-- Time of the descriptor fill. -/
def sr2lakat2DsT (n W1 B : ℕ) : ℕ :=
  sr2lake3FillT (n * W1) (2 * sr2lnkrexmLdT (n * W1) W1 + 2 * sr2lnkrexmLdT B 2 + 2980 + 40)

set_option maxHeartbeats 8000000 in
/-- **The descriptor fill** (RC/RI/PC/PI). -/
theorem sr2lakat2_ds_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3DsE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ}
    {A n H PB W1 A1 A2 Pp Qq fl B : ℕ} (g1 g2 : ℕ → ℕ → ℕ)
    (hH : ∀ s < 6, μ (H + s) = (([W1, A1, A2, Pp, Qq, fl] : List ℕ).getD s 0 : ℤ))
    (hHo : H + 6 ≤ A ∨ A + n * W1 ≤ H) (hHP : H + 6 ≤ PB)
    (hPQ : Pp + Qq = W1) (hfl : fl ≤ 3) (hA2S : A2 ≤ lim.space)
    (hA1 : ∀ c < n, ∀ r < W1, μ (A1 + c * W1 + r) = (g1 c r : ℤ) ∧ A1 + c * W1 + r < PB ∧
      (A1 + c * W1 + r < A ∨ A + n * W1 ≤ A1 + c * W1 + r) ∧ g1 c r ≤ B)
    (hA2 : fl = 3 → ∀ c < n, ∀ r < W1, μ (A2 + c * W1 + r) = (g2 c r : ℤ) ∧
      A2 + c * W1 + r < PB ∧ (A2 + c * W1 + r < A ∨ A + n * W1 ≤ A2 + c * W1 + r) ∧ g2 c r ≤ B)
    (hAP : A + n * W1 ≤ PB) (hsp : PB + sr2lakat2DsD ≤ lim.space)
    (hW : ((lim.space + 16 * (B + n * W1 + W1 + 8) : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(A : ℤ), ((n * W1 : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ (sr2lakat2DsT n W1 B)
      fun r μ' => r = 0 ∧
        (∀ c < n, ∀ k < W1, μ' (A + W1 * c + k) =
          (sr2lake3DsV fl W1 (g1 c (sr2lake3Pm Pp Qq k)) (g2 c (sr2lake3Pm Pp Qq k)) : ℤ)) ∧
        ∀ x < PB, (x < A ∨ A + n * W1 ≤ x) → μ' x = μ x := by
  have hm := sr2lake3FillX_meets (D := sr2lakat2DsD)
    (t := 2 * sr2lnkrexmLdT (n * W1) W1 + 2 * sr2lnkrexmLdT B 2 + 2980) hp hq hdiv hpow hlog
    (μ := μ) (A := A) (n := n * W1) (H := H) (PB := PB)
    (fun i => sr2lake3DsV fl W1 (g1 (i / W1) (sr2lake3Pm Pp Qq (i % W1)))
      (g2 (i / W1) (sr2lake3Pm Pp Qq (i % W1)))) hAP le_rfl hsp hsw hd (fun i hi μc h1 h2 => ?_)
  · refine hm.mono le_rfl fun r μ' ⟨h1, h2, h3⟩ => ⟨h1, fun c hc k hk => ?_, h3⟩
    have hW1 : 0 < W1 := by omega
    have hi : W1 * c + k < n * W1 := by
      have : W1 * c + k < W1 * (c + 1) := by rw [Nat.mul_succ]; omega
      have : W1 * (c + 1) ≤ W1 * n := Nat.mul_le_mul_left _ hc
      rw [Nat.mul_comm n]; omega
    have := h2 (W1 * c + k) hi
    rw [Nat.mul_add_div hW1, Nat.mul_add_mod, Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk,
      Nat.add_zero] at this
    rw [← add_assoc] at this
    exact this
  have hin : ∀ x < PB, (x < A ∨ A + n * W1 ≤ x) →
      sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc x = μ x := fun x hx hx' => by
    rw [sr2lake3_edIn_lt hx, h2 x hx (by omega)]
  obtain ⟨hc, hkk, hW0⟩ := sr2lake3g_divmod hi
  have hmn := sr2lnkrexm_ldT_mono (x := i) (y := W1) (X := n * W1) (Y := W1)
    (by omega) le_rfl
  have hr := sr2lake3_pm_lt (P := Pp) (Q := Qq) (kk := i % W1) (by omega)
  rw [hPQ] at hr
  obtain ⟨a1, a2, a3, a4⟩ := hA1 (i / W1) hc (sr2lake3Pm Pp Qq (i % W1)) hr
  have hA1S : A1 ≤ lim.space := by
    have : PB ≤ lim.space := by unfold sr2lakat2DsD at hsp; omega
    omega
  refine (Sr2lnkrexG.sr2lake3_dsE (H := H) (W1 := W1) (A1 := A1) (A2 := A2) (P := Pp)
    (Q := Qq) (fl := fl) (n := n) (i := i) (Bd := B) g1 g2 (fun s hs => ?_)
    (by unfold sr2lakat2DsD at hsp; omega) hPQ hfl hA1S hA2S
    (fun c hc r hr => ?_) (fun h c hc r hr => ?_) hi (by
      exact le_trans (by exact_mod_cast (show lim.space + 16 * (B + i + W1 + 8) ≤
        lim.space + 16 * (B + n * W1 + W1 + 8) by omega)) hW)).mono (by
    unfold sr2lake3DsT; omega)
  · refine ⟨?_, by omega⟩
    rw [hin _ (by omega) (by omega), hH s hs]
  · obtain ⟨b1, b2, b3, b4⟩ := hA1 c hc r hr
    exact ⟨by rw [hin _ b2 b3, b1], b2, b4⟩
  · obtain ⟨b1, b2, b3, b4⟩ := hA2 h c hc r hr
    exact ⟨by rw [hin _ b2 b3, b1], b2, b4⟩

/-- Scratch block of the E9 expression. -/
def sr2lakat2E9D : ℕ := 3 + sr2lnkrexDep sr2lake3E9E

/-- Time of the E9 fill. -/
def sr2lakat2E9T (nE : ℕ) : ℕ :=
  sr2lake3FillT (nE * 9) (2 * sr2lnkrexmLdT (nE * 9) 9 + 2560 + 40)

set_option maxHeartbeats 8000000 in
/-- **The E9 fill**: the core's 9-word edge table. -/
theorem sr2lakat2_e9_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3E9E))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ}
    {A nE H PB EDG SB ER CJ EN POOL nP B : ℕ} (ed : ℕ → ℕ → ℕ) (sb cj er en pool : ℕ → ℕ)
    (hH : ∀ s < 7, μ (H + s) = (([EDG, SB, ER, CJ, EN, POOL, nP] : List ℕ).getD s 0 : ℤ))
    (hHo : H + 7 ≤ A ∨ A + nE * 9 ≤ H) (hHP : H + 7 ≤ PB)
    (hed : ∀ q < nE, ∀ t < 5, μ (EDG + 1 + 5 * q + t) = (ed q t : ℤ) ∧
      EDG + 1 + 5 * q + t < PB ∧ (EDG + 1 + 5 * q + t < A ∨ A + nE * 9 ≤ EDG + 1 + 5 * q + t) ∧
      ed q t ≤ B)
    (hsb : ∀ q < nE, μ (SB + ed q 4) = (sb (ed q 4) : ℤ) ∧ SB + ed q 4 < PB ∧
      (SB + ed q 4 < A ∨ A + nE * 9 ≤ SB + ed q 4))
    (hcj : ∀ q < nE, μ (CJ + ed q 4) = (cj (ed q 4) : ℤ) ∧ CJ + ed q 4 < PB ∧
      (CJ + ed q 4 < A ∨ A + nE * 9 ≤ CJ + ed q 4))
    (her : ∀ q < nE, μ (ER + q) = (er q : ℤ) ∧ ER + q < PB ∧ (ER + q < A ∨ A + nE * 9 ≤ ER + q))
    (hen : ∀ q < nE, μ (EN + q) = (en q : ℤ) ∧ EN + q < PB ∧ (EN + q < A ∨ A + nE * 9 ≤ EN + q))
    (hpl : ∀ q < nE, μ (POOL + ed q 1) = (pool (ed q 1) : ℤ) ∧ POOL + ed q 1 < PB ∧
      (POOL + ed q 1 < A ∨ A + nE * 9 ≤ POOL + ed q 1))
    (hB : ∀ q < nE, sb (ed q 4) + er q * cj (ed q 4) + en q ≤ B ∧ er q ≤ B ∧ cj (ed q 4) ≤ B ∧
      ed q 0 * nP + pool (ed q 1) ≤ B ∧ ed q 2 * nP + ed q 3 ≤ B)
    (hnP : nP ≤ B) (hAP : A + nE * 9 ≤ PB) (hsp : PB + sr2lakat2E9D ≤ lim.space)
    (hW : ((lim.space + 16 * (B + nE * 9 + 20) : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(A : ℤ), ((nE * 9 : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ (sr2lakat2E9T nE)
      fun r μ' => r = 0 ∧
        (∀ q < nE, ∀ f < 9, μ' (A + 9 * q + f) =
          (sr2lake3E9V ed sb cj er en pool nP q f : ℤ)) ∧
        ∀ x < PB, (x < A ∨ A + nE * 9 ≤ x) → μ' x = μ x := by
  have hm := sr2lake3FillX_meets (D := sr2lakat2E9D) (t := 2 * sr2lnkrexmLdT (nE * 9) 9 + 2560)
    hp hq hdiv hpow hlog (μ := μ) (A := A) (n := nE * 9) (H := H) (PB := PB)
    (fun i => sr2lake3E9V ed sb cj er en pool nP (i / 9) (i % 9)) hAP le_rfl hsp hsw hd
    (fun i hi μc h1 h2 => ?_)
  · refine hm.mono le_rfl fun r μ' ⟨h1, h2, h3⟩ => ⟨h1, fun c hc k hk => ?_, h3⟩
    have hi : 9 * c + k < nE * 9 := by omega
    have := h2 (9 * c + k) hi
    rw [Nat.mul_add_div (by norm_num), Nat.mul_add_mod, Nat.mod_eq_of_lt hk,
      Nat.div_eq_of_lt hk, Nat.add_zero] at this
    rw [← add_assoc] at this
    exact this
  have hin : ∀ x < PB, (x < A ∨ A + nE * 9 ≤ x) →
      sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc x = μ x := fun x hx hx' => by
    rw [sr2lake3_edIn_lt hx, h2 x hx (by omega)]
  have hmn := sr2lnkrexm_ldT_mono (x := i) (y := 9) (X := nE * 9) (Y := 9) (by omega) le_rfl
  refine (Sr2lnkrexG.sr2lake3_e9E (H := H) (EDG := EDG) (SB := SB) (ER := ER) (CJ := CJ) (EN := EN) (POOL := POOL) (nP := nP) (nE := nE) (i := i) (B := B) ed sb cj er en pool
    (fun s hs => ?_) (by unfold sr2lakat2E9D at hsp; omega) hi
    (fun q hq t ht => ?_) (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
    (fun q hq => ?_) hB hnP (by
      exact le_trans (by exact_mod_cast (show lim.space + 16 * (B + i + 20) ≤
        lim.space + 16 * (B + nE * 9 + 20) by omega)) hW)).mono (by
    unfold sr2lake3E9T; omega)
  · refine ⟨?_, by omega⟩
    rw [hin _ (by omega) (by omega), hH s hs]
  · obtain ⟨b1, b2, b3, b4⟩ := hed q hq t ht
    exact ⟨by rw [hin _ b2 b3, b1], b2, b4⟩
  · obtain ⟨b1, b2, b3⟩ := hsb q hq
    exact ⟨by rw [hin _ b2 b3, b1], b2⟩
  · obtain ⟨b1, b2, b3⟩ := hcj q hq
    exact ⟨by rw [hin _ b2 b3, b1], b2⟩
  · obtain ⟨b1, b2, b3⟩ := her q hq
    exact ⟨by rw [hin _ b2 b3, b1], b2⟩
  · obtain ⟨b1, b2, b3⟩ := hen q hq
    exact ⟨by rw [hin _ b2 b3, b1], b2⟩
  · obtain ⟨b1, b2, b3⟩ := hpl q hq
    exact ⟨by rw [hin _ b2 b3, b1], b2⟩

/-! ## ER / EN: the per-edge row and name words -/

/-- Scratch block of the ER expression. -/
def sr2lakat2ErD : ℕ := 3 + sr2lnkrexDep sr2lake3ErE

/-- Scratch block of the EN expression. -/
def sr2lakat2EnD : ℕ := 3 + sr2lnkrexDep sr2lake3EnE

/-- Time of the ER fill. -/
def sr2lakat2ErT (nE WR U w num Bu Bi : ℕ) : ℕ :=
  sr2lake3FillT nE (sr2lake3RwT 15 10 WR U w num Bu Bi + 40)

/-- Time of the EN fill. -/
def sr2lakat2EnT (nE WR U w num Bu Bi nP B : ℕ) : ℕ :=
  sr2lake3FillT nE (sr2lake3RwT 65 (sr2lnkrexmLdT B nP + 30 * U + 200) WR U w num Bu Bi + 40)

set_option maxHeartbeats 8000000 in
/-- **The ER fill**: `ER[i] = RwV (gC (cc i)) (gI (cc i)) WR U w num (x i) 0`. -/
theorem sr2lakat2_er_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3ErE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ}
    {A nE H PB EDG OFF TC CT IT WR U w num POOL nP Bu Bi K B : ℕ}
    (x et cc : ℕ → ℕ) (gC gI : ℕ → ℕ → ℕ)
    (hH : ∀ s < 11, μ (H + s) =
      (([EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP] : List ℕ).getD s 0 : ℤ))
    (hHo : H + 11 ≤ A ∨ A + nE ≤ H) (hHP : H + 11 ≤ PB)
    (hx : ∀ i < nE, μ (EDG + (1 + 5 * i + OFF)) = (x i : ℤ) ∧ EDG + (1 + 5 * i + OFF) < PB ∧
      (EDG + (1 + 5 * i + OFF) < A ∨ A + nE ≤ EDG + (1 + 5 * i + OFF)))
    (het : ∀ i < nE, μ (EDG + (1 + 5 * i + 4)) = (et i : ℤ) ∧ EDG + (1 + 5 * i + 4) < PB ∧
      (EDG + (1 + 5 * i + 4) < A ∨ A + nE ≤ EDG + (1 + 5 * i + 4)))
    (hcc : ∀ i < nE, μ (TC + et i) = (cc i : ℤ) ∧ TC + et i < PB ∧
      (TC + et i < A ∨ A + nE ≤ TC + et i))
    (hC : ∀ i < nE, ∀ k < WR, μ (CT + (cc i * WR + k)) = (gC (cc i) k : ℤ) ∧
      CT + (cc i * WR + k) < PB ∧ (CT + (cc i * WR + k) < A ∨ A + nE ≤ CT + (cc i * WR + k)) ∧
      gC (cc i) k ≤ 1)
    (hI : ∀ i < nE, ∀ k < WR, μ (IT + (cc i * WR + k)) = (gI (cc i) k : ℤ) ∧
      IT + (cc i * WR + k) < PB ∧ (IT + (cc i * WR + k) < A ∨ A + nE ≤ IT + (cc i * WR + k)) ∧
      gI (cc i) k ≤ Bi)
    (hCT : CT ≤ lim.space) (hIT : IT ≤ lim.space) (hPO : POOL ≤ lim.space) (hw : 1 ≤ w)
    (hxB : ∀ i < nE, x i < 2 ^ Bu ∧ x i ≤ B ∧ et i ≤ B ∧ cc i ≤ B ∧ cc i * WR ≤ B)
    (hUB : U + WR + 1 ≤ Bu)
    (hK : (2 ^ U * (num / w + 1) + B) * 2 ^ WR + WR * 2 ^ Bi ≤ K)
    (hAP : A + nE ≤ PB) (hsp : PB + sr2lakat2ErD ≤ lim.space)
    (hW : ((lim.space + 32 * (K + 2 * 2 ^ Bu + 2 ^ Bi + Bi + num + w + nE + 4 * B + B + WR + U +
      Bu + nP + 8) : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(A : ℤ), (nE : ℤ), (H : ℤ), (PB : ℤ)] μ (sr2lakat2ErT nE WR U w num Bu Bi)
      fun r μ' => r = 0 ∧
        (∀ i < nE, μ' (A + i) = (sr2lake3RwV (gC (cc i)) (gI (cc i)) WR U w num (x i) 0 : ℤ)) ∧
        ∀ y < PB, (y < A ∨ A + nE ≤ y) → μ' y = μ y := by
  have hm := sr2lake3FillX_meets (D := sr2lakat2ErD) (t := sr2lake3RwT 15 10 WR U w num Bu Bi)
    hp hq hdiv hpow hlog (μ := μ) (A := A) (n := nE) (H := H) (PB := PB)
    (fun i => sr2lake3RwV (gC (cc i)) (gI (cc i)) WR U w num (x i) 0) hAP le_rfl hsp hsw hd
    (fun i hi μc h1 h2 => ?_)
  · exact hm
  have hin : ∀ y < PB, (y < A ∨ A + nE ≤ y) →
      sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc y = μ y := fun y hy hy' => by
    rw [sr2lake3_edIn_lt hy, h2 y hy (by omega)]
  obtain ⟨c1, c2, c3, c4, c5⟩ := hxB i hi
  obtain ⟨x1, x2, x3⟩ := hx i hi
  obtain ⟨e1, e2, e3⟩ := het i hi
  obtain ⟨k1, k2, k3⟩ := hcc i hi
  refine Sr2lnkrexG.sr2lake3_erE (H := H) (EDG := EDG) (OFF := OFF) (TC := TC) (CT := CT)
    (IT := IT) (WR := WR) (U := U) (w := w) (num := num) (POOL := POOL) (nP := nP) (i := i)
    (x := x i) (et := et i) (cc := cc i) (Bu := Bu) (Bi := Bi) (K := K) (gC (cc i)) (gI (cc i))
    (fun s hs => ⟨?_, by omega⟩) (by unfold sr2lakat2ErD at hsp; omega)
    ⟨by rw [hin _ x2 x3, x1], x2⟩ ⟨by rw [hin _ e2 e3, e1], e2⟩ ⟨by rw [hin _ k2 k3, k1], k2⟩
    (fun k hk => ?_) (fun k hk => ?_) hCT hIT hPO hw c1 hUB (by
      calc _ ≤ (2 ^ U * (num / w + 1) + B) * 2 ^ WR + WR * 2 ^ Bi := by
            have : 0 + (2 ^ U * (num / w + 1) + x i) ≤ 2 ^ U * (num / w + 1) + B := by omega
            exact Nat.add_le_add_right (Nat.mul_le_mul_right _ this) _
        _ ≤ K := hK) (by
      exact le_trans (by exact_mod_cast (show lim.space + 32 * (K + 2 * 2 ^ Bu + 2 ^ Bi + Bi +
        num + w + i + x i + et i + cc i + cc i * WR + WR + U + Bu + nP + 8) ≤
        lim.space + 32 * (K + 2 * 2 ^ Bu + 2 ^ Bi + Bi + num + w + nE + 4 * B + B + WR + U +
        Bu + nP + 8) by omega)) hW)
  · rw [hin _ (by omega) (by omega), hH s hs]
  · obtain ⟨b1, b2, b3, b4⟩ := hC i hi k hk
    exact ⟨by rw [hin _ b2 b3, b1], b2, b4⟩
  · obtain ⟨b1, b2, b3, b4⟩ := hI i hi k hk
    exact ⟨by rw [hin _ b2 b3, b1], b2, b4⟩

set_option maxHeartbeats 8000000 in
/-- **The EN fill**: `EN[i] = RwV (gC (cc i)) (gI (cc i)) WR U w num (a i) (x i / nP · (2^U (num/w+1)))`
where `a i = POOL[x i]`. -/
theorem sr2lakat2_en_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3EnE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ}
    {A nE H PB EDG OFF TC CT IT WR U w num POOL nP Bu Bi K B : ℕ}
    (x et cc a : ℕ → ℕ) (gC gI : ℕ → ℕ → ℕ)
    (hH : ∀ s < 11, μ (H + s) =
      (([EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP] : List ℕ).getD s 0 : ℤ))
    (hHP : H + 11 ≤ PB) (hHo : H + 11 ≤ A ∨ A + nE ≤ H)
    (hx : ∀ i < nE, μ (EDG + (1 + 5 * i + OFF)) = (x i : ℤ) ∧ EDG + (1 + 5 * i + OFF) < PB ∧
      (EDG + (1 + 5 * i + OFF) < A ∨ A + nE ≤ EDG + (1 + 5 * i + OFF)))
    (het : ∀ i < nE, μ (EDG + (1 + 5 * i + 4)) = (et i : ℤ) ∧ EDG + (1 + 5 * i + 4) < PB ∧
      (EDG + (1 + 5 * i + 4) < A ∨ A + nE ≤ EDG + (1 + 5 * i + 4)))
    (hcc : ∀ i < nE, μ (TC + et i) = (cc i : ℤ) ∧ TC + et i < PB ∧
      (TC + et i < A ∨ A + nE ≤ TC + et i))
    (hC : ∀ i < nE, ∀ k < WR, μ (CT + (cc i * WR + k)) = (gC (cc i) k : ℤ) ∧
      CT + (cc i * WR + k) < PB ∧ (CT + (cc i * WR + k) < A ∨ A + nE ≤ CT + (cc i * WR + k)) ∧
      gC (cc i) k ≤ 1)
    (hI : ∀ i < nE, ∀ k < WR, μ (IT + (cc i * WR + k)) = (gI (cc i) k : ℤ) ∧
      IT + (cc i * WR + k) < PB ∧ (IT + (cc i * WR + k) < A ∨ A + nE ≤ IT + (cc i * WR + k)) ∧
      gI (cc i) k ≤ Bi)
    (hpool : ∀ i < nE, μ (POOL + x i) = (a i : ℤ) ∧ POOL + x i < PB ∧
      (POOL + x i < A ∨ A + nE ≤ POOL + x i))
    (hCT : CT ≤ lim.space) (hIT : IT ≤ lim.space) (hPO : POOL ≤ lim.space) (hw : 1 ≤ w)
    (hnP : 1 ≤ nP)
    (hxB : ∀ i < nE, a i < 2 ^ Bu ∧ a i ≤ B ∧ x i ≤ B ∧ et i ≤ B ∧ cc i ≤ B ∧ cc i * WR ≤ B)
    (hUB : U + WR + 1 ≤ Bu)
    (hK : (B * (2 ^ U * (num / w + 1)) + (2 ^ U * (num / w + 1) + B)) * 2 ^ WR +
      WR * 2 ^ Bi ≤ K)
    (hAP : A + nE ≤ PB) (hsp : PB + sr2lakat2EnD ≤ lim.space)
    (hW : ((lim.space + 32 * (K + 2 * 2 ^ Bu + 2 ^ Bi + Bi + num + w + nE + 4 * B + B + WR + U +
      Bu + nP + 8) : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(A : ℤ), (nE : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lakat2EnT nE WR U w num Bu Bi nP B)
      fun r μ' => r = 0 ∧
        (∀ i < nE, μ' (A + i) = (sr2lake3RwV (gC (cc i)) (gI (cc i)) WR U w num (a i)
          (x i / nP * (2 ^ U * (num / w + 1))) : ℤ)) ∧
        ∀ y < PB, (y < A ∨ A + nE ≤ y) → μ' y = μ y := by
  have hm := sr2lake3FillX_meets (D := sr2lakat2EnD)
    (t := sr2lake3RwT 65 (sr2lnkrexmLdT B nP + 30 * U + 200) WR U w num Bu Bi)
    hp hq hdiv hpow hlog (μ := μ) (A := A) (n := nE) (H := H) (PB := PB)
    (fun i => sr2lake3RwV (gC (cc i)) (gI (cc i)) WR U w num (a i)
      (x i / nP * (2 ^ U * (num / w + 1)))) hAP le_rfl hsp hsw hd (fun i hi μc h1 h2 => ?_)
  · exact hm
  have hin : ∀ y < PB, (y < A ∨ A + nE ≤ y) →
      sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc y = μ y := fun y hy hy' => by
    rw [sr2lake3_edIn_lt hy, h2 y hy (by omega)]
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hxB i hi
  obtain ⟨x1, x2, x3⟩ := hx i hi
  obtain ⟨e1, e2, e3⟩ := het i hi
  obtain ⟨k1, k2, k3⟩ := hcc i hi
  obtain ⟨p1, p2, p3⟩ := hpool i hi
  have hmn : sr2lnkrexmLdT (x i) nP ≤ sr2lnkrexmLdT B nP := sr2lnkrexm_ldT_mono' c3
  refine (Sr2lnkrexG.sr2lake3_enE (H := H) (EDG := EDG) (OFF := OFF) (TC := TC) (CT := CT)
    (IT := IT) (WR := WR) (U := U) (w := w) (num := num) (POOL := POOL) (nP := nP) (i := i)
    (x := x i) (et := et i) (cc := cc i) (a := a i) (Bu := Bu) (Bi := Bi) (K := K)
    (gC (cc i)) (gI (cc i)) (fun s hs => ⟨?_, by omega⟩) (by unfold sr2lakat2EnD at hsp; omega)
    ⟨by rw [hin _ x2 x3, x1], x2⟩ ⟨by rw [hin _ e2 e3, e1], e2⟩ ⟨by rw [hin _ k2 k3, k1], k2⟩
    (fun k hk => ?_) (fun k hk => ?_) ⟨by rw [hin _ p2 p3, p1], p2⟩ hCT hIT hPO hw hnP c1 hUB (by
      have h1 : x i / nP ≤ B := le_trans (Nat.div_le_self _ _) c3
      have h2 : x i / nP * (2 ^ U * (num / w + 1)) ≤ B * (2 ^ U * (num / w + 1)) :=
        Nat.mul_le_mul_right _ h1
      calc _ ≤ (B * (2 ^ U * (num / w + 1)) + (2 ^ U * (num / w + 1) + B)) * 2 ^ WR +
            WR * 2 ^ Bi := by
            exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
        _ ≤ K := hK) (by
      exact le_trans (by exact_mod_cast (show lim.space + 32 * (K + 2 * 2 ^ Bu + 2 ^ Bi + Bi +
        num + w + i + x i + et i + cc i + cc i * WR + WR + U + Bu + nP + 8) ≤
        lim.space + 32 * (K + 2 * 2 ^ Bu + 2 ^ Bi + Bi + num + w + nE + 4 * B + B + WR + U +
        Bu + nP + 8) by omega)) hW)).mono (by unfold sr2lake3RwT; omega)
  · rw [hin _ (by omega) (by omega), hH s hs]
  · obtain ⟨b1, b2, b3, b4⟩ := hC i hi k hk
    exact ⟨by rw [hin _ b2 b3, b1], b2, b4⟩
  · obtain ⟨b1, b2, b3, b4⟩ := hI i hi k hk
    exact ⟨by rw [hin _ b2 b3, b1], b2, b4⟩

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
# W16(a) affine kind RAM, wTups: the row counts `cR` (`ModSr2LayAffineKindRamTuCr`)

Prefix `sr2lake3`. `cR τ = 2^UT · (numR / tgtW + 1) · 2^(WT − σ(c))` with `c = TC[τ]`
(**`sr2lake3_labCR`**, from `|CmF| + |CmO| + σ = WT`, `sr2lake3_cm_len`), as the expression
`sr2lake3CrE` at env `[H, PB, i]`, header `[TC, REL, WT, UT, numR, tgtW]`; rule **`sr2lake3_crE`**.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

section Math

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2lake3_cm_len (c : ℕ) :
    (sr2lagCmF φ (sr2lagTbOf lay c)).length + (sr2lagCmO φ (sr2lagTbOf lay c)).length +
      sr2lake4Sg φ c = lay.FT + lay.OT := by
  rw [sr2lake3_cmF_eq, sr2lake3_cmO_eq, sr2lake3_sg_eq, sr2lake3_split, List.length_append,
    List.length_map]
  have h1 := List.length_eq_length_filter_add (l := List.range lay.FT) (sr2lake3X φ c)
  have h2 := List.length_eq_length_filter_add (l := List.range lay.OT)
    (fun k => sr2lake3X φ c (lay.FT + k))
  simp only [List.length_range] at h1 h2
  omega

/-- **`cR` of the affine labelling.** -/
theorem sr2lake3_labCR {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v₀ : Fin numR) (j₀ : Fin numJ)
    {τ : ℕ} (hτ : τ < sr2lake4Toff φ (sr2lagNTb lay)) :
    (sr2lagLab φ π v₀ j₀).cR τ = 2 ^ lay.UT * (numR / lay.tgtW + 1) *
      2 ^ (lay.FT + lay.OT - sr2lake4Sg φ (sr2lake3CodeOf φ τ)) := by
  show 2 ^ lay.UT * sr2lagNOvT lay numR * 2 ^ ((sr2lagCmF φ (sr2lagTbAt φ τ)).length +
    (sr2lagCmO φ (sr2lagTbAt φ τ)).length) = _
  rw [sr2lake3_tbAt φ hτ]
  have := sr2lake3_cm_len φ (sr2lake3CodeOf φ τ)
  unfold sr2lagNOvT
  congr 2
  omega

theorem sr2lake3_tgtW_pos (lay : Sr2lakLay) : 1 ≤ lay.tgtW := by
  have : 0 < lay.tgtW := by unfold Sr2lakLay.tgtW Sr2lakLay.labT; positivity
  omega


end Math

/-- **CR**: header `[TC, REL, WT, UT, numR, tgtW]` at `3 … 8`, `c` at 9. -/
def sr2lake3CrE : Sr2lnkrexE :=
  sr2lake3Pre 0 0 6
    (lett (ld (add (v 3) (v 2)))
      (mul (mul (pow2 (v 6)) (add (sr2lnkrexmLdiv 10 (v 7) (v 8)) (c 1)))
        (pow2 (sub (v 5)
          (red .sum (v 5) (c 0) (sr2lake3XE (add (v 4) (add (mul (v 9) (v 5)) (v 10))) (v 5)))))))

/-- The header of CR. -/
def sr2lake3CrH (lay : Sr2lakLay) (TC REL numR : ℕ) : List ℕ :=
  [TC, REL, lay.FT + lay.OT, lay.UT, numR, lay.tgtW]

/-- The word bound of CR. -/
def sr2lake3CrB (lay : Sr2lakLay) (S numR : ℕ) : ℕ :=
  S + 16 * (2 ^ lay.UT * (numR + 1) * 2 ^ (lay.FT + lay.OT) + numR + lay.tgtW + sr2lake4W lay +
    lay.UT + sr2lagNTb lay + 4)

/-- The time bound of CR. -/
def sr2lake3CrT (lay : Sr2lakLay) (numR : ℕ) : ℕ :=
  sr2lnkrexmLdT numR lay.tgtW + 300 * (lay.FT + lay.OT) + 30 * lay.UT + 1500

section Rule

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

set_option maxHeartbeats 8000000 in
/-- **The CR rule.** -/
theorem sr2lake3_crE {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {H TC REL numR i : ℕ}
    (hH : ∀ s < 6, ν (H + s) = ((sr2lake3CrH lay TC REL numR).getD s 0 : ℤ) ∧ H + s < PB)
    (hPS : PB ≤ S)
    (hrel : ∀ c < sr2lagNTb lay, ∀ k < lay.FT + lay.OT,
      ν (REL + c * (lay.FT + lay.OT) + k) = (sr2lake4Rel φ c k : ℤ) ∧
        REL + c * (lay.FT + lay.OT) + k < PB)
    (hRP : REL ≤ PB) (htc : ν (TC + i) = (sr2lake3CodeOf φ i : ℤ) ∧ TC + i < PB)
    (hi : i < sr2lake4Toff φ (sr2lagNTb lay)) (hW : ((sr2lake3CrB lay S numR : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lake3CrE [H, PB, i]
      (2 ^ lay.UT * (numR / lay.tgtW + 1) *
        2 ^ (lay.FT + lay.OT - sr2lake4Sg φ (sr2lake3CodeOf φ i))) (sr2lake3CrT lay numR) := by
  have hcl := sr2lake3_codeOf_lt φ hi
  have hsg := sr2lake3_sg_le φ (sr2lake3CodeOf φ i)
  have htg := sr2lake3_tgtW_pos lay
  have hWTW : lay.FT + lay.OT ≤ sr2lake4W lay := by unfold sr2lake4W; omega
  have hrl : ∀ k, sr2lake4Rel φ (sr2lake3CodeOf φ i) k ≤ sr2lake4W lay := sr2lake3_rel_le φ _
  have hsgeq := sr2lake3_sg_eq φ (sr2lake3CodeOf φ i)
  have hW' : ((S + 16 * (2 ^ lay.UT * (numR + 1) * 2 ^ (lay.FT + lay.OT) + numR + lay.tgtW +
      sr2lake4W lay + lay.UT + sr2lagNTb lay + 4) : ℕ) : ℤ) ≤ W := hW
  have hK1 : 2 ^ lay.UT ≤ 2 ^ lay.UT * (numR + 1) * 2 ^ (lay.FT + lay.OT) := by
    have : 1 ≤ (numR + 1) * 2 ^ (lay.FT + lay.OT) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc 2 ^ lay.UT = 2 ^ lay.UT * 1 := by ring
      _ ≤ 2 ^ lay.UT * ((numR + 1) * 2 ^ (lay.FT + lay.OT)) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have hK2 : ∀ e ≤ lay.FT + lay.OT, ∀ q ≤ numR + 1,
      2 ^ lay.UT * q * 2 ^ e ≤ 2 ^ lay.UT * (numR + 1) * 2 ^ (lay.FT + lay.OT) := by
    intro e he q hq
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hq) (Nat.pow_le_pow_right (by norm_num) he)
  have hK3 : 2 ^ (lay.FT + lay.OT) ≤ 2 ^ lay.UT * (numR + 1) * 2 ^ (lay.FT + lay.OT) := by
    have := hK2 (lay.FT + lay.OT) le_rfl 1 (by omega)
    have h1 : 1 ≤ 2 ^ lay.UT * 1 := by rw [Nat.mul_one]; exact Nat.one_le_two_pow
    calc 2 ^ (lay.FT + lay.OT) = 1 * 2 ^ (lay.FT + lay.OT) := by ring
      _ ≤ 2 ^ lay.UT * 1 * 2 ^ (lay.FT + lay.OT) := Nat.mul_le_mul_right _ h1
      _ ≤ _ := this
  have hUT : lay.UT < 2 ^ lay.UT := Nat.lt_two_pow_self
  generalize hKe : 2 ^ lay.UT * (numR + 1) * 2 ^ (lay.FT + lay.OT) = K at hW' hK1 hK2 hK3
  generalize hP1 : 2 ^ lay.UT = P1 at hK1 hUT hK2
  have hWn : ∀ x : ℕ, x ≤ S + 16 * (K + numR + lay.tgtW + sr2lake4W lay + lay.UT +
      sr2lagNTb lay + 4) →
      (x : ℤ) ≤ W := fun x hx => le_trans (Int.ofNat_le.mpr hx) hW'
  have hW1 : (1 : ℤ) ≤ W := hWn 1 (by omega)
  have hSW : (S : ℤ) ≤ W := hWn S (by omega)
  have hHS : H + 6 ≤ S := by have := (hH 5 (by norm_num)).2; omega
  refine Sr2lnkrexG.mono (t := sr2lake3CrT lay numR - 480 + 80 * 6) ?_
    (by unfold sr2lake3CrT; omega)
  refine Sr2lnkrexG.pre (kH := 0) (H := H) (fun s => (sr2lake3CrH lay TC REL numR).getD s 0) hSW
    6 0 [H, PB, i] (by simp) rfl (by simpa using hHS) (fun s hs => ?_) ?_
  · obtain ⟨h1, h2⟩ := hH s hs
    refine ⟨by simpa using h1, Or.inl (by simpa using h2), hWn _ ?_⟩
    simp only [Nat.zero_add]
    have := htc.2
    interval_cases s <;> simp [sr2lake3CrH] <;> omega
  have he : [H, PB, i] ++ (List.range 6).map
      (fun s => (sr2lake3CrH lay TC REL numR).getD (0 + s) 0) =
      [H, PB, i, TC, REL, lay.FT + lay.OT, lay.UT, numR, lay.tgtW] := by
    simp [List.range_succ, sr2lake3CrH]
  rw [he]
  unfold sr2lake3CrT
  have hsub : sr2lake4Sg φ (sr2lake3CodeOf φ i) ≤ lay.FT + lay.OT := hsg
  generalize sr2lake3CodeOf φ i = cc at htc hcl hsg hrl hsgeq hsub ⊢
  generalize sr2lake4Sg φ cc = sg at hsg hsgeq hsub ⊢
  generalize sr2lagNTb lay = n at hrel hcl hWn
  generalize hWTe : lay.FT + lay.OT = WT at hW' hrel hsg hWTW hsgeq hsub hK2 hK3 ⊢
  generalize sr2lake4W lay = W4 at hWn hWTW hrl
  generalize lay.tgtW = tg at hWn htg ⊢
  generalize hUTe : lay.UT = UT at hWn hP1 ⊢
  have V : ∀ (e : List ℕ) (k y : ℕ), k < e.length → e.getD k 0 = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (.v k) e y 15 := fun e k y h1 h2 h3 => Sr2lnkrexG.vat h1 h2 h3
  -- `c`
  have lc := Sr2lnkrexG.ldv (Sr2lnkrexG.add
    (V [H, PB, i, TC, REL, WT, UT, numR, tg] 3 TC (by simp) rfl (hWn TC (by have := htc.2; omega)))
    (V [H, PB, i, TC, REL, WT, UT, numR, tg] 2 i (by simp) rfl (hWn i (by have := htc.2; omega)))
    (hWn _ (by have := htc.2; omega))) (by have := htc.2; omega) (Or.inl htc.2) htc.1
    (hWn _ (by omega))
  have e1 : [H, PB, i, TC, REL, WT, UT, numR, tg] ++ [cc] =
      [H, PB, i, TC, REL, WT, UT, numR, tg, cc] := rfl
  set E := [H, PB, i, TC, REL, WT, UT, numR, tg, cc] with hE
  have p1 := Sr2lnkrexG.pow2 (V E 6 UT (by simp [hE]) rfl (hWn UT (by omega)))
    (hWn _ (by rw [hP1]; omega))
  rw [hP1] at p1
  have dv := Sr2lnkrexG.ldiv (env := E) (ℓ := 10) (by simp [hE])
    (V E 7 numR (by simp [hE]) rfl (hWn numR (by omega)))
    (V (E ++ [numR]) 8 tg (by simp [hE]) rfl (hWn tg (by omega))) htg (hWn _ (by omega))
  have hdl : numR / tg ≤ numR := Nat.div_le_self _ _
  have a1 := Sr2lnkrexG.add dv (Sr2lnkrexG.c (env := E) (n := 1) hW1) (hWn _ (by omega))
  have hm1 : P1 * (numR / tg + 1) ≤ K := by
    have := hK2 0 (Nat.zero_le _) (numR / tg + 1) (by omega)
    simpa using this
  have m1 := Sr2lnkrexG.mul p1 a1 (hWn _ (by omega))
  -- σ
  have hsum := Sr2lnkrexG.sum (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E)
    (fun k => (sr2lake3X φ cc k).toNat) (V E 5 WT (by simp [hE]) rfl (hWn WT (by omega)))
    (by have := hWn (WT + 1) (by omega); push_cast at this; exact this) (tb := 200)
    (b := sr2lake3XE (add (v 4) (add (mul (v 9) (v 5)) (v 10))) (v 5)) (fun j hj => ?_) ?_
  rotate_left
  · obtain ⟨r1, r2⟩ := hrel cc hcl j hj
    have hRS : REL + cc * WT + j < S := by omega
    have e6 : E ++ [j] = [H, PB, i, TC, REL, WT, UT, numR, tg, cc, j] := by rw [hE]; rfl
    rw [e6]
    set E6 := [H, PB, i, TC, REL, WT, UT, numR, tg, cc, j]
    have vR := V E6 4 REL (by simp [E6]) rfl (hWn REL (by omega))
    have vc := V E6 9 cc (by simp [E6]) rfl (hWn cc (by omega))
    have vW := V E6 5 WT (by simp [E6]) rfl (hWn WT (by omega))
    have vj := V E6 10 j (by simp [E6]) rfl (hWn j (by omega))
    have mm := Sr2lnkrexG.mul vc vW (hWn _ (by omega))
    have ad1 := Sr2lnkrexG.add mm vj (hWn _ (by omega))
    have ad2 := Sr2lnkrexG.add vR ad1 (hWn _ (by omega))
    rw [← Nat.add_assoc] at ad2
    have x := Sr2lnkrexG.xE ad2 vW hRS (Or.inl r2) _ r1 (hWn _ (by have := hrl j; omega))
      (b := sr2lake3X φ cc j) (by unfold sr2lake3X; rw [hWTe]) hW1
    exact x.mono (by omega)
  · rw [sr2lake3_sum_toNat, ← hsgeq]
    exact hWn _ (by omega)
  rw [sr2lake3_sum_toNat, ← hsgeq] at hsum
  have sb := Sr2lnkrexG.sub (V E 5 WT (by simp [hE]) rfl (hWn WT (by omega))) hsum
  have h2le : 2 ^ (WT - sg) ≤ K := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hK3
  have hWTs : WT - sg < 2 ^ (WT - sg) := Nat.lt_two_pow_self
  have p2 := Sr2lnkrexG.pow2 sb (hWn _ (by
    generalize 2 ^ (WT - sg) = P2 at h2le hWTs ⊢; omega))
  have hm2 : P1 * (numR / tg + 1) * 2 ^ (WT - sg) ≤ K := by
    exact hK2 (WT - sg) (by omega) (numR / tg + 1) (by omega)
  have m2 := Sr2lnkrexG.mul m1 p2 (hWn _ (by omega))
  rw [← e1] at m2
  refine (Sr2lnkrexG.lett lc m2).mono ?_
  have : WT * (200 + 50) ≤ 300 * WT := by omega
  have : 30 * (WT - sg) ≤ 30 * WT := by omega
  omega

end Rule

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
# W16(a) affine kind RAM, wTups: the math of the VOFA table (`ModSr2LayAffineKindRamTuVoM`)

Prefix `sr2lake3v`.
* Prefix sums `sr2lake3vPS f t = Σ_{t'<t} f t'` and the binary search over them:
  **`sr2lake3v_bs_spec`** (entry `g < PS nT` lies in block `τ = bs g`, `τ < nT`),
  **`sr2lake3v_bs_at`** (`bs (PS τ + ρ) = τ` for `ρ < f τ`).
* Bounds: `sr2lake3v_z_lt` (`z < 2^(FT+OT)`), `sr2lake3v_TI_le`, `sr2lake3v_SI_le`.
* **`sr2lake3v_vof_eq`**: the value the VOFA expression computes from the tables is
  `(lab.vOf τ ρ).val` (with `v₀ = 0`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## Prefix sums and the binary search -/

/-- Prefix sums. -/
def sr2lake3vPS (f : ℕ → ℕ) (t : ℕ) : ℕ := ∑ t' ∈ range t, f t'

theorem sr2lake3v_ps_mono (f : ℕ → ℕ) : Monotone (sr2lake3vPS f) := fun a b h =>
  sum_le_sum_of_subset (range_subset_range.2 h)

theorem sr2lake3v_ps_succ (f : ℕ → ℕ) (t : ℕ) :
    sr2lake3vPS f (t + 1) = sr2lake3vPS f t + f t := sum_range_succ _ _

theorem sr2lake3v_bs_fg (f : ℕ → ℕ) (nT g : ℕ) :
    sr2lake3BsIt (sr2lake3vPS f) nT g (Nat.log2 nT + 1) (Nat.log2 nT + 1) =
      Nat.findGreatest (fun c => sr2lake3vPS f c ≤ g) nT :=
  sr2lake3_bs_eq _ (sr2lake3v_ps_mono f) (by simp [sr2lake3vPS]) Nat.lt_log2_self

/-- **The block of an entry.** -/
theorem sr2lake3v_bs_spec (f : ℕ → ℕ) {nT g : ℕ} (hg : g < sr2lake3vPS f nT) :
    Nat.findGreatest (fun c => sr2lake3vPS f c ≤ g) nT < nT ∧
      sr2lake3vPS f (Nat.findGreatest (fun c => sr2lake3vPS f c ≤ g) nT) ≤ g ∧
      g < sr2lake3vPS f (Nat.findGreatest (fun c => sr2lake3vPS f c ≤ g) nT) +
        f (Nat.findGreatest (fun c => sr2lake3vPS f c ≤ g) nT) := by
  generalize hτ : Nat.findGreatest (fun c => sr2lake3vPS f c ≤ g) nT = τ
  have hle : τ ≤ nT := hτ ▸ Nat.findGreatest_le _
  have hP : sr2lake3vPS f τ ≤ g :=
    hτ ▸ Nat.findGreatest_spec (P := fun c => sr2lake3vPS f c ≤ g) (Nat.zero_le _)
      (by simp [sr2lake3vPS])
  have hlt : τ < nT := lt_of_le_of_ne hle fun h => by rw [h] at hP; omega
  refine ⟨hlt, hP, ?_⟩
  have := Nat.findGreatest_is_greatest (P := fun c => sr2lake3vPS f c ≤ g)
    (show Nat.findGreatest (fun c => sr2lake3vPS f c ≤ g) nT < τ + 1 by omega) (by omega)
  rw [sr2lake3v_ps_succ] at this
  omega

/-- **The entry of a block.** -/
theorem sr2lake3v_bs_at (f : ℕ → ℕ) {nT τ ρ : ℕ} (hτ : τ < nT) (hρ : ρ < f τ) :
    Nat.findGreatest (fun c => sr2lake3vPS f c ≤ sr2lake3vPS f τ + ρ) nT = τ := by
  refine (Nat.findGreatest_eq_iff).2 ⟨hτ.le, fun _ => by simp, fun n hn hn' h => ?_⟩
  have h1 := sr2lake3v_ps_mono f (show τ + 1 ≤ n by omega)
  rw [sr2lake3v_ps_succ] at h1
  omega

section Lay

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-! ## Bounds -/

theorem sr2lake3v_z_lt {τ : ℕ} (hτ : τ < sr2lake4Toff φ (sr2lagNTb lay)) :
    τ - sr2lake4Toff φ (sr2lake3CodeOf φ τ) < 2 ^ (lay.FT + lay.OT) := by
  have hc := sr2lake3_codeOf_lt φ hτ
  generalize hce : sr2lake3CodeOf φ τ = c at hc
  have hP : sr2lake4Toff φ c ≤ τ := by
    rw [← hce]
    exact Nat.findGreatest_spec (P := fun c => sr2lake4Toff φ c ≤ τ) (Nat.zero_le _)
      (by simp [sr2lake4Toff])
  have hG := Nat.findGreatest_is_greatest (P := fun c => sr2lake4Toff φ c ≤ τ)
    (show sr2lake3CodeOf φ τ < c + 1 by omega) (show c + 1 ≤ sr2lagNTb lay by omega)
  have hs : sr2lake4Toff φ (c + 1) = sr2lake4Toff φ c +
      (if sr2lake4Ok (lay := lay) c then 2 ^ sr2lake4Sg φ c else 0) := sum_range_succ _ _
  have hSg : sr2lake4Sg φ c ≤ lay.FT + lay.OT := by have := sr2lake3_cm_len φ c; omega
  have hp : 2 ^ sr2lake4Sg φ c ≤ 2 ^ (lay.FT + lay.OT) := Nat.pow_le_pow_right (by norm_num) hSg
  split_ifs at hs <;> omega

theorem sr2lake3v_idxOf_le {l : List ℕ} {n : ℕ} (k : ℕ) (hl : l.length ≤ n) : l.idxOf k ≤ n :=
  le_trans List.idxOf_le_length hl

theorem sr2lake3v_TI_le (τ : Sr2lagTb) (k : ℕ) : sr2lake3TI φ τ k ≤ lay.FT + lay.OT := by
  have h1 : (sr2lagCrF φ τ).length ≤ lay.FT :=
    le_trans (List.length_filter_le _ _) (by simp)
  have h2 : (sr2lagCrO φ τ).length ≤ lay.OT :=
    le_trans (List.length_filter_le _ _) (by simp)
  have h3 : (sr2lagCmF φ τ).length ≤ lay.FT :=
    le_trans (List.length_filter_le _ _) (by simp)
  have h4 : (sr2lagCmO φ τ).length ≤ lay.OT :=
    le_trans (List.length_filter_le _ _) (by simp)
  unfold sr2lake3TI
  have := sr2lake3v_idxOf_le k h2
  have := sr2lake3v_idxOf_le k h4
  have := sr2lake3v_idxOf_le (k - lay.OT) h1
  have := sr2lake3v_idxOf_le (k - lay.OT) h3
  split_ifs <;> omega

theorem sr2lake3v_SI_le (τ : Sr2lagTb) (k : ℕ) :
    sr2lake3SI φ τ k ≤ lay.FT + lay.OT + (lay.FS + lay.OS) := by
  have h1 : (sr2lagDCrF φ τ).length ≤ lay.FT := by
    unfold sr2lagDCrF; rw [List.length_map]
    exact le_trans (List.length_filter_le _ _) (by simp)
  have h2 : (sr2lagDCrO φ τ).length ≤ lay.OT := by
    unfold sr2lagDCrO; rw [List.length_map]
    exact le_trans (List.length_filter_le _ _) (by simp)
  have h3 : (sr2lagNcF φ τ).length ≤ lay.FS :=
    le_trans (List.length_filter_le _ _) (by simp)
  have h4 : (sr2lagNcO φ τ).length ≤ lay.OS :=
    le_trans (List.length_filter_le _ _) (by simp)
  unfold sr2lake3SI
  have := sr2lake3v_idxOf_le k h2
  have := sr2lake3v_idxOf_le k h4
  have := sr2lake3v_idxOf_le (k - lay.OS) h1
  have := sr2lake3v_idxOf_le (k - lay.OS) h3
  split_ifs <;> omega

/-! ## The VOFA value -/

/-- The row crossing flag table entry. -/
def sr2lake3vRC (c k : ℕ) : ℕ := (sr2lake3TC φ (sr2lagTbOf lay c) k).toNat

/-- The word the VOFA expression assembles for tuple `τ`, offset `ρ`. -/
def sr2lake3vVoX (numR τ ρ : ℕ) : ℕ :=
  sr2lake3vX lay.UT (lay.FT + lay.OT)
    (ρ / 2 ^ (∑ k ∈ range (lay.FT + lay.OT), (1 - sr2lake3vRC φ (sr2lake3CodeOf φ τ) k)) %
      (2 ^ lay.UT * (numR / lay.tgtW + 1)) / (numR / lay.tgtW + 1))
    (sr2lake3vSS (sr2lake3vRC φ (sr2lake3CodeOf φ τ))
      (sr2lake3TI φ (sr2lagTbOf lay (sr2lake3CodeOf φ τ))) (lay.FT + lay.OT)
      (ρ % 2 ^ (∑ k ∈ range (lay.FT + lay.OT), (1 - sr2lake3vRC φ (sr2lake3CodeOf φ τ) k)))
      (τ - sr2lake4Toff φ (sr2lake3CodeOf φ τ)))
    (ρ / 2 ^ (∑ k ∈ range (lay.FT + lay.OT), (1 - sr2lake3vRC φ (sr2lake3CodeOf φ τ) k)) %
      (2 ^ lay.UT * (numR / lay.tgtW + 1)) % (numR / lay.tgtW + 1))
    lay.labT (sr2lake3CodeOf φ τ / (17 ^ lay.dZ * 17 ^ lay.dX) % lay.labT)

theorem sr2lake3v_ss_bits (τb : Sr2lagTb) (z com : ℕ) :
    sr2lake3vSS (fun k => (sr2lake3TC φ τb k).toNat) (sr2lake3TI φ τb) (lay.OT + lay.FT) com z =
      sr2lagBits (lay.OT + lay.FT) (sr2lake3TB φ τb z com) := by
  unfold sr2lake3vSS sr2lagBits sr2lake3TB
  refine sum_congr rfl fun k _ => ?_
  cases h : sr2lake3TC φ τb k <;> simp [h] <;>
    cases h' : Nat.testBit _ _ <;> simp

set_option maxHeartbeats 1000000 in
/-- **The VOFA word is the receiver row.** -/
theorem sr2lake3v_voX_row (numR : ℕ) {τ ρ : ℕ} (hτ : τ < sr2lake4Toff φ (sr2lagNTb lay))
    (hρ : ρ < 2 ^ lay.UT * sr2lagNOvT lay numR *
      2 ^ ((sr2lagCmF φ (sr2lagTbAt φ τ)).length + (sr2lagCmO φ (sr2lagTbAt φ τ)).length)) :
    sr2lake3vVoX φ numR τ ρ = sr2lagRowOf φ (sr2lagTbAt φ τ) (sr2lagZAt φ τ)
      (ρ / 2 ^ ((sr2lagCmF φ (sr2lagTbAt φ τ)).length + (sr2lagCmO φ (sr2lagTbAt φ τ)).length) /
        sr2lagNOvT lay numR)
      (ρ / 2 ^ ((sr2lagCmF φ (sr2lagTbAt φ τ)).length + (sr2lagCmO φ (sr2lagTbAt φ τ)).length) %
        sr2lagNOvT lay numR)
      (ρ % 2 ^ ((sr2lagCmF φ (sr2lagTbAt φ τ)).length + (sr2lagCmO φ (sr2lagTbAt φ τ)).length)) := by
  unfold sr2lake3vVoX
  rw [sr2lake3_tbAt φ hτ, sr2lake3_zAt φ hτ] at *
  generalize sr2lake3CodeOf φ τ = c at *
  have hn : ∑ k ∈ range (lay.FT + lay.OT), (1 - sr2lake3vRC φ c k) =
      (sr2lagCmF φ (sr2lagTbOf lay c)).length + (sr2lagCmO φ (sr2lagTbOf lay c)).length := by
    rw [Nat.add_comm lay.FT lay.OT]; exact sr2lake3_cm_count φ _
  rw [hn]
  generalize (sr2lagCmF φ (sr2lagTbOf lay c)).length + (sr2lagCmO φ (sr2lagTbOf lay c)).length =
    nC at hρ ⊢
  unfold sr2lagNOvT at hρ ⊢
  have hhi : ρ / 2 ^ nC < 2 ^ lay.UT * (numR / lay.tgtW + 1) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).2 hρ
  rw [Nat.mod_eq_of_lt hhi, sr2lake3_rowOf, Nat.add_comm lay.FT lay.OT]
  unfold sr2lake3vRC
  rw [sr2lake3v_ss_bits]
  have hlt : c / (17 ^ lay.dZ * 17 ^ lay.dX) % lay.labT = (sr2lagTbOf lay c).ltR := by
    show _ = c / 17 ^ lay.dZ / 17 ^ lay.dX % lay.labT
    rw [Nat.div_div_eq_div_mul]
  rw [hlt]
  unfold sr2lake3vX
  rw [Nat.add_assoc lay.UT lay.OT lay.FT]
  ring

/-- **The VOFA value.** -/
theorem sr2lake3v_vof_eq {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v₀ : Fin numR)
    (j₀ : Fin numJ) (hv₀ : v₀.val = 0) {τ ρ : ℕ} (hτ : τ < sr2lake4Toff φ (sr2lagNTb lay))
    (hρ : ρ < (sr2lagLab φ π v₀ j₀).cR τ) :
    (if sr2lake3vVoX φ numR τ ρ < numR then sr2lake3vVoX φ numR τ ρ else 0) =
      ((sr2lagLab φ π v₀ j₀).vOf τ ρ).val := by
  have hρ' : ρ < 2 ^ lay.UT * sr2lagNOvT lay numR *
      2 ^ ((sr2lagCmF φ (sr2lagTbAt φ τ)).length + (sr2lagCmO φ (sr2lagTbAt φ τ)).length) := hρ
  rw [sr2lake3v_voX_row φ numR hτ hρ']
  show _ = (if h : _ < numR then (⟨_, h⟩ : Fin numR) else v₀).val
  split_ifs with h <;> simp [hv₀]

end Lay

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
# W16(a) affine kind RAM, wTups: the VOFA fill (`ModSr2LayAffineKindRamTuVo`)

Prefix `sr2lake3v`. **`sr2lake3v_vo_meets`**: the call-fill loop `sr2lake3FillBody q` at `p` with the
expression procedure `sr2lake3XBody iDiv iPow iLog sr2lake3vVoE` at `q`, args `[VOFA, nV, H, PB]`
(`nT = Toff NTb`, `nV = PV[nT] = Σ_{τ<nT} cR τ`), header `sr2lake3vVoH lay PV nT TC TZ RC RI numR`
(14 words) at `H`, and the tables
* `PV[t] = Σ_{t'<t} lab.cR t'` (`t ≤ nT`), `TC[t] = CodeOf t`, `TZ[t] = t − Toff (CodeOf t)`
  (`t < nT`),
* `RC[c·WT + k] = (TC_c k).toNat`, `RI[c·WT + k] = TI_c k` (`c < NTb`, `k < WT = FT + OT`, row
  order `[OT | FT]`: the Ds readings `sr2lake3_ds_RC` / `_RI`),

all below `VOFA`, writes `VOFA[PV τ + ρ] = (lab.vOf τ ρ).val` for `τ < nT`, `ρ < cR τ`, where
`lab = sr2lagLab φ π v₀ j₀` with `v₀ = 0`. Word bound `sr2lake3vVoB … lim.space ≤ lim.word`
(additive), time `sr2lake3vVoRT`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE Light

/-- The VOFA final step: `x < numR ? x : 0`. -/
def sr2lake3vFinV : Sr2lnkrexE := lt (v 31) (v 15) (v 31) (c 0)

/-- **The VOFA expression.** -/
def sr2lake3vVoE : Sr2lnkrexE := sr2lake3vGE sr2lake3vFinV

/-- Its scratch depth. -/
def sr2lake3vVoD : ℕ := 3 + sr2lnkrexDep sr2lake3vVoE

section Defs

variable (lay : Sr2lakLay) (numR : ℕ)

/-- The VOFA header. -/
def sr2lake3vVoH (PV nT TC TZ RC RI : ℕ) : List ℕ :=
  [PV, nT, TC, TZ, RC, RI, lay.FT + lay.OT, lay.UT, numR / lay.tgtW + 1,
    2 ^ lay.UT * (numR / lay.tgtW + 1), 17 ^ lay.dZ * 17 ^ lay.dX, lay.labT, numR, 0]

/-- Bound of the small header constants. -/
def sr2lake3vVoBv : ℕ :=
  2 ^ lay.UT * (numR / lay.tgtW + 1) + (numR / lay.tgtW + 1) + 17 ^ lay.dZ * 17 ^ lay.dX + lay.labT

/-- Bound of the assembled word. -/
def sr2lake3vVoKx : ℕ :=
  sr2lake3vVoBv lay numR + 2 ^ lay.UT * 2 ^ (lay.FT + lay.OT) +
    2 ^ (lay.UT + (lay.FT + lay.OT)) *
      (sr2lake3vVoBv lay numR * sr2lake3vVoBv lay numR + sr2lake3vVoBv lay numR + 1)

/-- Bound of all header constants. -/
def sr2lake3vVoBh (nT : ℕ) : ℕ := nT + (lay.FT + lay.OT) + lay.UT + sr2lake3vVoBv lay numR + numR

/-- **The word bound** (`S` the space). -/
def sr2lake3vVoB (nT nV S : ℕ) : ℕ :=
  S + 32 * (sr2lake3vVoBh lay numR nT + nT + nV + sr2lagNTb lay * (lay.FT + lay.OT) +
    sr2lagNTb lay + 2 ^ (lay.FT + lay.OT) + 4 * sr2lake3vVoBv lay numR + sr2lake3vVoKx lay numR +
    2 * 2 ^ (lay.FT + lay.OT + 1) + (lay.FT + lay.OT + 1) + 8)

/-- The time of one round. -/
def sr2lake3vVoT (nT nV : ℕ) : ℕ :=
  60 + sr2lake3vGBT (lay.FT + lay.OT) lay.UT (lay.FT + lay.OT + 1) +
    sr2lake3vGMT nV (lay.FT + lay.OT) (2 ^ lay.UT * (numR / lay.tgtW + 1)) (numR / lay.tgtW + 1)
      (sr2lagNTb lay) (17 ^ lay.dZ * 17 ^ lay.dX) lay.labT +
    sr2lake3vGAT nT (lay.FT + lay.OT)

/-- **The time of the VOFA fill.** -/
def sr2lake3vVoRT (nT nV : ℕ) : ℕ := sr2lake3FillT nV (sr2lake3vVoT lay numR nT nV + 40)

end Defs

/-- The value of VOFA entry `g`. -/
def sr2lake3vVoVal {lay : Sr2lakLay} (φ : Sr2lakDig lay) (f : ℕ → ℕ) (numR nT g : ℕ) : ℕ :=
  if sr2lake3vVoX φ numR (Nat.findGreatest (fun c => sr2lake3vPS f c ≤ g) nT)
      (g - sr2lake3vPS f (Nat.findGreatest (fun c => sr2lake3vPS f c ≤ g) nT)) < numR then
    sr2lake3vVoX φ numR (Nat.findGreatest (fun c => sr2lake3vPS f c ≤ g) nT)
      (g - sr2lake3vPS f (Nat.findGreatest (fun c => sr2lake3vPS f c ≤ g) nT))
  else 0

theorem sr2lake3v_getD_le {B : ℕ} : ∀ {l : List ℕ}, (∀ x ∈ l, x ≤ B) → ∀ s, l.getD s 0 ≤ B
  | [], _, s => by simp
  | a :: l, h, 0 => by simpa using h a (by simp)
  | a :: l, h, s + 1 => by
    simpa using sr2lake3v_getD_le (l := l) (fun x hx => h x (by simp [hx])) s

theorem sr2lake3v_labT_pos (lay : Sr2lakLay) : 1 ≤ lay.labT := by
  have : 0 < lay.labT := by unfold Sr2lakLay.labT; positivity
  omega


set_option maxHeartbeats 4000000 in
/-- One round of the VOFA fill. -/
theorem sr2lake3v_vo_round {lay : Sr2lakLay} (φ : Sr2lakDig lay) (f : ℕ → ℕ) {numR : ℕ}
    {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {H PV TC TZ RC RI g : ℕ}
    (hH : ∀ s < 14, ν (H + s) = ((sr2lake3vVoH lay numR PV (sr2lake4Toff φ (sr2lagNTb lay)) TC TZ
      RC RI).getD s 0 : ℤ) ∧ H + s < PB)
    (hPS : PB ≤ S) (hadr : PV ≤ PB ∧ TC ≤ PB ∧ TZ ≤ PB ∧ RC ≤ PB ∧ RI ≤ PB)
    (hPV : ∀ t ≤ sr2lake4Toff φ (sr2lagNTb lay), ν (PV + t) = (sr2lake3vPS f t : ℤ) ∧ PV + t < PB)
    (hTC : ∀ t < sr2lake4Toff φ (sr2lagNTb lay), ν (TC + t) = (sr2lake3CodeOf φ t : ℤ) ∧
      TC + t < PB)
    (hTZ : ∀ t < sr2lake4Toff φ (sr2lagNTb lay),
      ν (TZ + t) = ((t - sr2lake4Toff φ (sr2lake3CodeOf φ t) : ℕ) : ℤ) ∧ TZ + t < PB)
    (hRC : ∀ c < sr2lagNTb lay, ∀ k < lay.FT + lay.OT,
      ν (RC + (c * (lay.FT + lay.OT) + k)) = (sr2lake3vRC φ c k : ℤ) ∧
        RC + (c * (lay.FT + lay.OT) + k) < PB)
    (hRI : ∀ c < sr2lagNTb lay, ∀ k < lay.FT + lay.OT,
      ν (RI + (c * (lay.FT + lay.OT) + k)) = (sr2lake3TI φ (sr2lagTbOf lay c) k : ℤ) ∧
        RI + (c * (lay.FT + lay.OT) + k) < PB)
    (hg : g < sr2lake3vPS f (sr2lake4Toff φ (sr2lagNTb lay)))
    (hW : ((sr2lake3vVoB lay numR (sr2lake4Toff φ (sr2lagNTb lay))
      (sr2lake3vPS f (sr2lake4Toff φ (sr2lagNTb lay))) S : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lake3vVoE [H, PB, g]
      (sr2lake3vVoVal φ f numR (sr2lake4Toff φ (sr2lagNTb lay)) g)
      (sr2lake3vVoT lay numR (sr2lake4Toff φ (sr2lagNTb lay))
        (sr2lake3vPS f (sr2lake4Toff φ (sr2lagNTb lay)))) := by
  generalize hnT : sr2lake4Toff φ (sr2lagNTb lay) = nT at *
  generalize hnV : sr2lake3vPS f nT = nV at *
  obtain ⟨b1, b2, b3⟩ := sr2lake3v_bs_spec f (hnV ▸ hg)
  generalize hτ : Nat.findGreatest (fun c => sr2lake3vPS f c ≤ g) nT = τ at b1 b2 b3
  have hτT : τ < sr2lake4Toff φ (sr2lagNTb lay) := hnT ▸ b1
  have hcl := sr2lake3_codeOf_lt φ hτT
  generalize hce : sr2lake3CodeOf φ τ = c at hcl
  have hzl := sr2lake3v_z_lt φ hτT
  rw [hce] at hzl
  set WT := lay.FT + lay.OT with hWT
  have hcW : c * WT ≤ sr2lagNTb lay * WT := Nat.mul_le_mul_right _ hcl.le
  have hBu : 2 ^ WT ≤ 2 ^ (WT + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpsn : ∀ t ≤ nT, sr2lake3vPS f t ≤ nV := fun t ht => hnV ▸ sr2lake3v_ps_mono f ht
  have hK1 : 1 ≤ 17 ^ lay.dZ * 17 ^ lay.dX := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hK2 := sr2lake3v_labT_pos lay
  have hval : sr2lake3vVoVal φ f numR nT g =
      if sr2lake3vVoX φ numR τ (g - sr2lake3vPS f τ) < numR then
        sr2lake3vVoX φ numR τ (g - sr2lake3vPS f τ) else 0 := by
    unfold sr2lake3vVoVal; rw [hτ]
  rw [hval]
  have hVo : sr2lake3vVoX φ numR τ (g - sr2lake3vPS f τ) = sr2lake3vX lay.UT WT
      ((g - sr2lake3vPS f τ) / 2 ^ (∑ k ∈ range WT, (1 - sr2lake3vRC φ c k)) %
        (2 ^ lay.UT * (numR / lay.tgtW + 1)) / (numR / lay.tgtW + 1))
      (sr2lake3vSS (sr2lake3vRC φ c) (sr2lake3TI φ (sr2lagTbOf lay c)) WT
        ((g - sr2lake3vPS f τ) % 2 ^ (∑ k ∈ range WT, (1 - sr2lake3vRC φ c k)))
        (τ - sr2lake4Toff φ c))
      ((g - sr2lake3vPS f τ) / 2 ^ (∑ k ∈ range WT, (1 - sr2lake3vRC φ c k)) %
        (2 ^ lay.UT * (numR / lay.tgtW + 1)) % (numR / lay.tgtW + 1))
      lay.labT (c / (17 ^ lay.dZ * 17 ^ lay.dX) % lay.labT) := by
    unfold sr2lake3vVoX; rw [hce]
  rw [hVo]
  have hbs : sr2lake3BsIt (sr2lake3vPS f) nT g (Nat.log2 nT + 1) (Nat.log2 nT + 1) = τ := by
    rw [sr2lake3v_bs_fg, hτ]
  refine Sr2lnkrexG.mono (Sr2lnkrexG.sr2lake3v_gE (sr2lake3vPS f) (sr2lake3vRC φ c)
    (sr2lake3TI φ (sr2lagTbOf lay c)) (G := nV) (Bh := sr2lake3vVoBh lay numR nT)
    (Bc := sr2lagNTb lay) (Bu := WT + 1) (Bv := sr2lake3vVoBv lay numR)
    (Kx := sr2lake3vVoKx lay numR) (fin := sr2lake3vFinV) (tf := 60) (PX := PV) (nT := nT) (TC := TC)
    (TZ := TZ) (FC := RC) (FI := RI) (Wd := WT) (U := lay.UT) (NOv := numR / lay.tgtW + 1)
    (M := 2 ^ lay.UT * (numR / lay.tgtW + 1)) (K1 := 17 ^ lay.dZ * 17 ^ lay.dX) (K2 := lay.labT)
    (X1 := numR) (X2 := 0)
    (fun s hs => ?_) hPS (fun t ht => ?_) (by omega) hbs rfl ?_ ?_ (fun k hk => ?_)
    (fun k hk => ?_) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)) (Nat.le_add_left 1 _) hK1 hK2
    (by unfold sr2lake3vVoBv; generalize 2 ^ lay.UT * (numR / lay.tgtW + 1) = a; generalize numR / lay.tgtW + 1 = b; omega)
    (by unfold sr2lake3vVoBv; generalize 2 ^ lay.UT * (numR / lay.tgtW + 1) = a; generalize numR / lay.tgtW + 1 = b; omega)
    (by unfold sr2lake3vVoBv; generalize 2 ^ lay.UT * (numR / lay.tgtW + 1) = a; generalize numR / lay.tgtW + 1 = b; omega)
    (by unfold sr2lake3vVoBv; generalize 2 ^ lay.UT * (numR / lay.tgtW + 1) = a; generalize numR / lay.tgtW + 1 = b; omega) hcl.le (lt_of_lt_of_le hzl hBu) (Nat.le_succ _) le_rfl ?_ ?_) ?_
  · obtain ⟨h1, h2⟩ := hH s hs
    refine ⟨h1, h2, ?_⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := hadr
    refine sr2lake3v_getD_le (fun x hx => ?_) s
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    unfold sr2lake3vVoBh sr2lake3vVoBv
    generalize 2 ^ lay.UT * (numR / lay.tgtW + 1) = a at hx
    generalize numR / lay.tgtW + 1 = b at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      <;> omega
  · obtain ⟨h1, h2⟩ := hPV t ht
    exact ⟨h1, h2, hpsn t ht⟩
  · obtain ⟨h1, h2⟩ := hTC τ b1; rw [hce] at h1; exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := hTZ τ b1; rw [hce] at h1; exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := hRC c hcl k hk
    refine ⟨h1, h2, ?_⟩
    unfold sr2lake3vRC; generalize (sr2lake3TC φ (sr2lagTbOf lay c) k) = b; cases b <;> simp
  · obtain ⟨h1, h2⟩ := hRI c hcl k hk
    exact ⟨h1, h2, by have := sr2lake3v_TI_le φ (sr2lagTbOf lay c) k; omega⟩
  · unfold sr2lake3vVoB at hW
    simp only [← hWT] at hW
    refine le_trans ?_ hW
    have : τ - sr2lake4Toff φ c ≤ 2 ^ WT := hzl.le
    exact_mod_cast (show _ ≤ _ by omega)
  · intro hx
    have hnR : ((numR : ℕ) : ℤ) ≤ W := by
      unfold sr2lake3vVoB sr2lake3vVoBh at hW
      exact le_trans (by exact_mod_cast (show numR ≤ _ by omega)) hW
    unfold sr2lake3vFinV
    exact Sr2lnkrexG.mono (Sr2lnkrexG.lt (Sr2lnkrexG.vat (by simp) rfl hx)
      (Sr2lnkrexG.vat (by simp) rfl hnR) (fun _ => Sr2lnkrexG.vat (by simp) rfl hx)
      (fun _ => Sr2lnkrexG.c (le_trans (by norm_num) hx))) (by norm_num)
  · unfold sr2lake3vVoT
    simp only [← hWT]
    omega

/-- **The VOFA fill.** -/
theorem sr2lake3v_vo_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3vVoE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v₀ : Fin numR) (j₀ : Fin numJ)
    (hv₀ : v₀.val = 0) {μ : ℕ → ℤ} {H PV TC TZ RC RI VOFA PB : ℕ}
    (hH : ∀ s < 14, μ (H + s) = ((sr2lake3vVoH lay numR PV (sr2lake4Toff φ (sr2lagNTb lay)) TC TZ
      RC RI).getD s 0 : ℤ))
    (hPV : ∀ t ≤ sr2lake4Toff φ (sr2lagNTb lay),
      μ (PV + t) = (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR t : ℤ))
    (hTC : ∀ t < sr2lake4Toff φ (sr2lagNTb lay), μ (TC + t) = (sr2lake3CodeOf φ t : ℤ))
    (hTZ : ∀ t < sr2lake4Toff φ (sr2lagNTb lay),
      μ (TZ + t) = ((t - sr2lake4Toff φ (sr2lake3CodeOf φ t) : ℕ) : ℤ))
    (hRC : ∀ c < sr2lagNTb lay, ∀ k < lay.FT + lay.OT,
      μ (RC + (c * (lay.FT + lay.OT) + k)) = (sr2lake3vRC φ c k : ℤ))
    (hRI : ∀ c < sr2lagNTb lay, ∀ k < lay.FT + lay.OT,
      μ (RI + (c * (lay.FT + lay.OT) + k)) = (sr2lake3TI φ (sr2lagTbOf lay c) k : ℤ))
    (hlow : H + 14 ≤ VOFA ∧ PV + sr2lake4Toff φ (sr2lagNTb lay) + 1 ≤ VOFA ∧
      TC + sr2lake4Toff φ (sr2lagNTb lay) ≤ VOFA ∧ TZ + sr2lake4Toff φ (sr2lagNTb lay) ≤ VOFA ∧
      RC + sr2lagNTb lay * (lay.FT + lay.OT) ≤ VOFA ∧ RI + sr2lagNTb lay * (lay.FT + lay.OT) ≤ VOFA)
    (hAP : VOFA + sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lake4Toff φ (sr2lagNTb lay)) ≤ PB)
    (hsp : PB + sr2lake3vVoD ≤ lim.space)
    (hW : ((sr2lake3vVoB lay numR (sr2lake4Toff φ (sr2lagNTb lay))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lake4Toff φ (sr2lagNTb lay))) lim.space : ℕ) : ℤ)
        ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(VOFA : ℤ),
        ((sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lake4Toff φ (sr2lagNTb lay)) : ℕ) : ℤ),
        (H : ℤ), (PB : ℤ)] μ
      (sr2lake3vVoRT lay numR (sr2lake4Toff φ (sr2lagNTb lay))
        (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lake4Toff φ (sr2lagNTb lay))))
      fun r μ' => r = 0 ∧
        (∀ τ < sr2lake4Toff φ (sr2lagNTb lay), ∀ ρ < (sr2lagLab φ π v₀ j₀).cR τ,
          μ' (VOFA + (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR τ + ρ)) =
            (((sr2lagLab φ π v₀ j₀).vOf τ ρ).val : ℤ)) ∧
        ∀ x < PB, (x < VOFA ∨ VOFA + sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR
          (sr2lake4Toff φ (sr2lagNTb lay)) ≤ x) → μ' x = μ x := by
  set f := (sr2lagLab φ π v₀ j₀).cR with hf
  set nT := sr2lake4Toff φ (sr2lagNTb lay) with hnT
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hlow
  have hm := sr2lake3FillX_meets (D := sr2lake3vVoD) (t := sr2lake3vVoT lay numR nT
    (sr2lake3vPS f nT)) hp hq hdiv hpow hlog (μ := μ) (A := VOFA) (n := sr2lake3vPS f nT)
    (H := H) (PB := PB) (sr2lake3vVoVal φ f numR nT) hAP le_rfl hsp hsw hd
    (fun i hi μc h1 h2 => ?_)
  · refine hm.mono le_rfl fun r μ' ⟨r0, h2, h3⟩ => ⟨r0, fun τ hτ ρ hρ => ?_, h3⟩
    have hlt : sr2lake3vPS f τ + ρ < sr2lake3vPS f nT := by
      have := sr2lake3v_ps_mono f (show τ + 1 ≤ nT by omega)
      rw [sr2lake3v_ps_succ] at this; omega
    rw [h2 _ hlt]
    unfold sr2lake3vVoVal
    rw [sr2lake3v_bs_at f hτ hρ, Nat.add_sub_cancel_left]
    exact_mod_cast sr2lake3v_vof_eq φ π v₀ j₀ hv₀ hτ hρ
  have hin : ∀ x < VOFA, sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc x = μ x := fun x hx => by
    rw [sr2lake3_edIn_lt (by omega), h2 x (by omega) (Or.inl hx)]
  have hcW : ∀ c < sr2lagNTb lay, ∀ k < lay.FT + lay.OT,
      c * (lay.FT + lay.OT) + k < sr2lagNTb lay * (lay.FT + lay.OT) := fun c hc k hk => by
    have : (c + 1) * (lay.FT + lay.OT) ≤ sr2lagNTb lay * (lay.FT + lay.OT) :=
      Nat.mul_le_mul_right _ hc
    rw [Nat.add_mul] at this; omega
  exact sr2lake3v_vo_round φ f (fun s hs => ⟨by rw [hin _ (by omega)]; exact hH s hs, by omega⟩)
    (by omega) ⟨by omega, by omega, by omega, by omega, by omega⟩ (fun t ht => ⟨by rw [hin _ (by omega)]; exact hPV t ht, by omega⟩)
    (fun t ht => ⟨by rw [hin _ (by omega)]; exact hTC t ht, by omega⟩)
    (fun t ht => ⟨by rw [hin _ (by omega)]; exact hTZ t ht, by omega⟩)
    (fun c hc k hk => ⟨by rw [hin _ (by have := hcW c hc k hk; omega)]; exact hRC c hc k hk,
      by have := hcW c hc k hk; omega⟩)
    (fun c hc k hk => ⟨by rw [hin _ (by have := hcW c hc k hk; omega)]; exact hRI c hc k hk,
      by have := hcW c hc k hk; omega⟩)
    hi hW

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
# Affine wTups prep, group 2: stage wrappers and the chain combinator (`ModSr2LayAffineKindRamTuAT2b`)

Prefix `sr2lakat2`. Agent AT2b (continues AT2).

* `sr2lake3_ilE2`, `sr2lakat2_tt_meets`: the TT fill with a SPACE-FREE word bound (the old
  `sr2lake3t_tt_meets` has a sum of ~12 table base addresses inside `16 * (B + ..) <= word`, not
  derivable; only that lemma had this form, all other Tu fills use value bounds only).
  New hypotheses: `hAd` (table bases `<= PB`), `hB` (values only).
* Generic: `sr2lakat2StP/StR` (stage post), `sr2lakat2_stageP/_stage` (header stores + fill),
  `sr2lakat2_xf` (table transfer), `sr2lakat2_rdx` (cell transfer), `sr2lakat2_idx`.
* Stages (each = `sr2lake3sStBody p K` + fill; all `Meets` at depth `d` with `d + 2 < depth`):
  `_ds_stage` (RC/RI/PC/PI, K = 6), `_ps_stage` (PV/PJ/SB, K = 4), `_sig_stage` (3), `_tt_stage` (41),
  `_inv_stage` (3, scatter; zero the block first with `sr2lkrtFill_meets`), `_er_stage`/`_en_stage` (11),
  `_e9_stage` (7), `_vo_stage` (14). Post of a flat stage: `sr2lakat2StR H A n PB hv tab μ`:
  `r = 0`, `μ' (A + i) = tab i` (`i < n`), header kept, memory below `PB` outside header and table kept.
* `sr2lakat2Seq`/`sr2lakat2_chain`: a chain of calls `p_j(locals idxs_j)` with a threaded invariant
  `Inv j μ` and exact time `sr2lakat2Tot`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE Light

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The interleave rule, address-aware**: header entries are bounded by `S + Bd` (addresses `≤ S`,
the rest `≤ Bd`), so `Bd` and the word bound are space-free. -/
theorem sr2lake3_ilE2 {H m nT i Bd : ℕ} (hd R : ℕ → ℕ → ℕ)
    (hH : ν H = (m : ℤ) ∧ H < PB)
    (hw : ∀ w < m, ∀ t < 5, ν (H + 1 + 5 * w + t) = (hd w t : ℤ) ∧ H + 1 + 5 * w + t < PB)
    (hR : ∀ w < m, ∀ τ < nT, ν (hd w 3 + hd w 4 * τ) = (R w τ : ℤ) ∧ hd w 3 + hd w 4 * τ < PB)
    (hPS : PB ≤ S) (hi : i < nT * m)
    (hb : ∀ w < m, ∀ τ < nT, (∀ t < 5, hd w t ≤ S + Bd) ∧ R w τ ≤ Bd ∧ hd w 1 * τ ≤ Bd ∧
      hd w 2 * R w τ ≤ Bd)
    (hW : ((S + 16 * (Bd + i + m + 2) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lake3IlE [H, PB, i] (sr2lake3IlV hd R (i % m) (i / m))
      (2 * sr2lnkrexmLdT i m + 1200) := by
  have hWn : ∀ x : ℕ, x ≤ S + 16 * (Bd + i + m + 2) → (x : ℤ) ≤ W := fun x hx =>
    le_trans (Int.ofNat_le.mpr hx) hW
  obtain ⟨hτ, hwm, hm0⟩ := sr2lake3g_divmod hi
  have hτi : i / m ≤ i := Nat.div_le_self i m
  generalize hτd : i / m = τ at hτ hτi
  generalize hwd : i % m = w at hwm
  obtain ⟨hbt, hbR, hb1, hb2⟩ := hb w hwm τ hτ
  have hb0 := hbt 0 (by norm_num)
  have V : ∀ (e : List ℕ) (k y : ℕ), k < e.length → e.getD k 0 = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (.v k) e y 15 := fun e k y h1 h2 h3 => vat h1 h2 h3
  have hHS : H < S := by omega
  have lm := ldv (V [H, PB, i] 0 H (by simp) rfl (hWn H (by omega))) hHS (Or.inl hH.2) hH.1
    (hWn m (by omega))
  have dv := ldiv (env := [H, PB, i, m]) (ℓ := 4) (by simp)
    (V [H, PB, i, m] 2 i (by simp) rfl (hWn i (by omega)))
    (V ([H, PB, i, m] ++ [i]) 3 m (by simp) rfl (hWn m (by omega))) hm0 (hWn _ (by omega))
  rw [hτd] at dv
  have md := lmd (env := [H, PB, i, m, τ]) (ℓ := 5) (by simp)
    (V [H, PB, i, m, τ] 2 i (by simp) rfl (hWn i (by omega)))
    (V ([H, PB, i, m, τ] ++ [i]) 3 m (by simp) rfl (hWn m (by omega))) hm0 (hWn _ (by omega))
  rw [hwd] at md
  have hbase : H + 1 + 5 * w + 4 < PB := (hw w hwm 4 (by norm_num)).2
  have ab := add (add (V [H, PB, i, m, τ, w] 0 H (by simp) rfl (hWn H (by omega)))
    (c (n := 1) (hWn 1 (by omega))) (hWn _ (by omega)))
    (mul (c (n := 5) (hWn 5 (by omega))) (V [H, PB, i, m, τ, w] 5 w (by simp) rfl
      (hWn w (by omega))) (hWn _ (by omega))) (hWn _ (by omega))
  have e4 : [H, PB, i] ++ [m] ++ [τ] ++ [w] ++ [H + 1 + 5 * w] =
      [H, PB, i, m, τ, w, H + 1 + 5 * w] := rfl
  have vb := V [H, PB, i, m, τ, w, H + 1 + 5 * w] 6 (H + 1 + 5 * w) (by simp) rfl
    (hWn _ (by omega))
  have vτ := V [H, PB, i, m, τ, w, H + 1 + 5 * w] 4 τ (by simp) rfl (hWn τ (by omega))
  have RD : ∀ t < 5, Sr2lnkrexG W S PB D ν (.ld (.add (.v 6) (.c t)))
      [H, PB, i, m, τ, w, H + 1 + 5 * w] (hd w t) 65 := by
    intro t ht
    obtain ⟨r1, r2⟩ := hw w hwm t ht
    exact (ldv (add vb (c (n := t) (hWn t (by omega))) (hWn _ (by omega))) (by omega)
      (Or.inl r2) r1 (hWn _ (by have := hbt t ht; omega))).mono (by norm_num)
  have r0 : Sr2lnkrexG W S PB D ν (.ld (.v 6)) [H, PB, i, m, τ, w, H + 1 + 5 * w] (hd w 0) 30 := by
    obtain ⟨r1, r2⟩ := hw w hwm 0 (by norm_num)
    simp only [Nat.add_zero] at r1 r2
    exact ldv vb (by omega) (Or.inl r2) r1 (hWn _ (by have := hbt 0 (by norm_num); omega))
  obtain ⟨q1, q2⟩ := hR w hwm τ hτ
  have hadr := mul (RD 4 (by norm_num)) vτ (hWn _ (by
    have : hd w 4 * τ ≤ hd w 3 + hd w 4 * τ := Nat.le_add_left _ _; omega))
  have ladr := ldv (add (RD 3 (by norm_num)) hadr (hWn _ (by omega))) (by omega) (Or.inl q2) q1
    (hWn _ (by omega))
  have t1 := add r0 (mul (RD 1 (by norm_num)) vτ (hWn _ (by omega))) (hWn _ (by omega))
  have t2 := mul (RD 2 (by norm_num)) ladr (hWn _ (by omega))
  have tt := add t1 t2 (hWn _ (by omega))
  rw [← e4] at tt
  refine (lett lm (lett dv (lett md (lett ab tt)))).mono ?_
  omega


end Sr2lnkrexG


set_option maxHeartbeats 4000000 in
/-- **The TT fill, space-free word bound** (`B` is a bound of the VALUES only; the table bases are
`≤ PB ≤ space` and are bounded by `S + B` inside the rule). -/
theorem sr2lakat2_tt_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3IlE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ}
    {A nT H PB CLS nb CR CJ VOFA PV JOFA PJ SIGA SB B : ℕ} (pop cR cJ pv pj sb : ℕ → ℕ)
    (hH : ∀ s < 41, μ (H + s) =
      ((sr2lake3tTtH CLS nb CR CJ VOFA PV JOFA PJ SIGA SB H).getD s 0 : ℤ))
    (hHo : H + 41 ≤ A ∨ A + 8 * nT ≤ H) (hHP : H + 41 ≤ PB)
    (hpop : ∀ τ < nT, μ (CLS + 1 + (1 + nb) * τ) = pop τ ∧ CLS + 1 + (1 + nb) * τ < PB ∧
      (CLS + 1 + (1 + nb) * τ < A ∨ A + 8 * nT ≤ CLS + 1 + (1 + nb) * τ))
    (hcR : ∀ τ < nT, μ (CR + τ) = cR τ ∧ CR + τ < PB ∧ (CR + τ < A ∨ A + 8 * nT ≤ CR + τ))
    (hcJ : ∀ τ < nT, μ (CJ + τ) = cJ τ ∧ CJ + τ < PB ∧ (CJ + τ < A ∨ A + 8 * nT ≤ CJ + τ))
    (hpv : ∀ τ < nT, μ (PV + τ) = pv τ ∧ PV + τ < PB ∧ (PV + τ < A ∨ A + 8 * nT ≤ PV + τ))
    (hpj : ∀ τ < nT, μ (PJ + τ) = pj τ ∧ PJ + τ < PB ∧ (PJ + τ < A ∨ A + 8 * nT ≤ PJ + τ))
    (hsb : ∀ τ < nT, μ (SB + τ) = sb τ ∧ SB + τ < PB ∧ (SB + τ < A ∨ A + 8 * nT ≤ SB + τ))
    (hAd : CLS + 1 ≤ PB ∧ CR ≤ PB ∧ CJ ≤ PB ∧ PV ≤ PB ∧ PJ ≤ PB ∧ SB ≤ PB ∧ VOFA ≤ PB ∧
      JOFA ≤ PB ∧ SIGA ≤ PB)
    (hB : ∀ τ < nT, pop τ + cR τ + cJ τ + sb τ + pv τ + pj τ + nb * τ + nb + 8 ≤ B)
    (hAP : A + 8 * nT ≤ PB) (hsp : PB + sr2lake3tIlD ≤ lim.space)
    (hW : ((lim.space + 16 * (B + 8 * nT + 10) : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(A : ℤ), ((8 * nT : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ (sr2lake3tTtT nT)
      fun r μ' => r = 0 ∧
        (∀ τ < nT, ∀ w < 8, μ' (A + 8 * τ + w) =
          (sr2lake3tTtV nb VOFA JOFA SIGA pop cR cJ pv pj sb w τ : ℤ)) ∧
        ∀ x < PB, (x < A ∨ A + 8 * nT ≤ x) → μ' x = μ x := by
  set hdl := sr2lake3tTtH CLS nb CR CJ VOFA PV JOFA PJ SIGA SB H with hhdl
  have hm := sr2lake3FillX_meets (D := sr2lake3tIlD)
    (t := 2 * sr2lnkrexmLdT (8 * nT + 8) (8 * nT + 8) + 1200) hp hq hdiv hpow hlog (μ := μ)
    (A := A) (n := 8 * nT) (H := H) (PB := PB)
    (fun i => sr2lake3IlV (fun w t => hdl.getD (1 + 5 * w + t) 0)
      (sr2lake3tTtR pop cR cJ pv pj sb) (i % 8) (i / 8)) hAP le_rfl hsp hsw hd
    (fun i hi μc h1 h2 => ?_)
  · refine hm.mono le_rfl fun r μ' ⟨h1, h2, h3⟩ => ⟨h1, fun τ hτ w hw => ?_, h3⟩
    have hi : 8 * τ + w < 8 * nT := by omega
    have := h2 (8 * τ + w) hi
    rw [show 8 * τ + w = w + 8 * τ by ring, Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by norm_num), Nat.mod_eq_of_lt hw, Nat.div_eq_of_lt hw,
      Nat.zero_add, sr2lake3t_ilV hw] at this
    rw [add_assoc, show 8 * τ + w = w + 8 * τ by ring]
    exact this
  have hin : ∀ x < PB, (x < A ∨ A + 8 * nT ≤ x) →
      sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc x = μ x := fun x hx hx' => by
    rw [sr2lake3_edIn_lt hx, h2 x hx (by omega)]
  have hτ8 : i / 8 < nT := by omega
  have hmn := sr2lnkrexm_ldT_mono (x := i) (y := 8) (X := 8 * nT + 8) (Y := 8 * nT + 8)
    (by omega) (by omega)
  refine (Sr2lnkrexG.sr2lake3_ilE2 (H := H) (m := 8) (nT := nT) (i := i) (Bd := B)
    (fun w t => hdl.getD (1 + 5 * w + t) 0) (sr2lake3tTtR pop cR cJ pv pj sb)
    ⟨?_, by omega⟩ (fun w hw t ht => ?_) (fun w hw τ hτ => ?_) (by omega) (by rw [Nat.mul_comm]; exact hi)
    (fun w hw τ hτ => ?_) (by
      have : 16 * (B + i + 8 + 2) ≤ 16 * (B + 8 * nT + 10) := by omega
      exact le_trans (by exact_mod_cast (show lim.space + 16 * (B + i + 8 + 2) ≤
        lim.space + 16 * (B + 8 * nT + 10) by omega)) hW)).mono (by omega)
  · rw [hin H (by omega) (by omega), ← add_zero H, hH 0 (by norm_num)]; rfl
  · have hs : 1 + 5 * w + t < 41 := by omega
    refine ⟨?_, by omega⟩
    rw [hin _ (by omega) (by omega), show H + 1 + 5 * w + t = H + (1 + 5 * w + t) by ring,
      hH _ hs]
  · obtain ⟨a1, a2, a3⟩ := hpop τ hτ
    obtain ⟨b1, b2, b3⟩ := hcR τ hτ
    obtain ⟨c1, c2, c3⟩ := hcJ τ hτ
    obtain ⟨d1, d2, d3⟩ := hpv τ hτ
    obtain ⟨e1, e2, e3⟩ := hpj τ hτ
    obtain ⟨f1, f2, f3⟩ := hsb τ hτ
    have hH0 : μ H = 8 := by rw [← add_zero H, hH 0 (by norm_num)]; rfl
    interval_cases w <;> simp only [hhdl, sr2lake3tTtH, sr2lake3tTtR] <;> norm_num
    · exact ⟨by rw [hin _ a2 a3, a1], a2⟩
    · exact ⟨by rw [hin _ b2 b3, b1], b2⟩
    · exact ⟨by rw [hin _ c2 c3, c1], c2⟩
    · exact ⟨by rw [hin _ d2 d3, d1], d2⟩
    · exact ⟨by rw [hin _ e2 e3, e1], e2⟩
    · exact ⟨by rw [hin _ (by omega) (by omega), hH0], by omega⟩
    · exact ⟨by rw [hin _ (by omega) (by omega), hH0], by omega⟩
    · exact ⟨by rw [hin _ f2 f3, f1], f2⟩
  · have hb := hB τ hτ
    obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := hAd
    have hPS : PB ≤ lim.space := by unfold sr2lake3tIlD at hsp; omega
    refine ⟨fun t ht => ?_, ?_, ?_, ?_⟩
    · interval_cases w <;> interval_cases t <;> simp [hhdl, sr2lake3tTtH] <;> omega
    · interval_cases w <;> simp [sr2lake3tTtR] <;> omega
    · interval_cases w <;> simp [hhdl, sr2lake3tTtH] <;> omega
    · interval_cases w <;> simp [hhdl, sr2lake3tTtH, sr2lake3tTtR] <;> omega



/-! ## 1. Generic: the stage post, transfer helpers -/

theorem sr2lakat2_idx {c n r W : ℕ} (hc : c < n) (hr : r < W) : c * W + r < n * W := by
  calc c * W + r < c * W + W := by omega
    _ = (c + 1) * W := by ring
    _ ≤ n * W := Nat.mul_le_mul_right _ hc

/-- The post of a stage in terms of the memory `μ` before it: result `0`, the table predicate `Tp`
(on the new memory), the header `hv` at `H`, everything else below `PB` outside the header and
the table `[A, A + K)` kept. -/
def sr2lakat2StP (H A K PB : ℕ) (hv : List ℕ) (Tp : (ℕ → ℤ) → Prop) (μ : ℕ → ℤ) :
    ℤ → (ℕ → ℤ) → Prop := fun r μ' => r = 0 ∧ Tp μ' ∧
  (∀ s < hv.length, μ' (H + s) = (hv.getD s 0 : ℤ)) ∧
  ∀ x < PB, (x < H ∨ H + hv.length ≤ x) → (x < A ∨ A + K ≤ x) → μ' x = μ x

/-- The flat form: `μ' (A + i) = tab i` for `i < K`. -/
def sr2lakat2StR (H A K PB : ℕ) (hv : List ℕ) (tab : ℕ → ℤ) (μ : ℕ → ℤ) :
    ℤ → (ℕ → ℤ) → Prop :=
  sr2lakat2StP H A K PB hv (fun m => ∀ i < K, m (A + i) = tab i) μ

/-- A stage from its fill (the fill is stated at every memory holding the header); `n` the loop
count (the fill's second argument), `K` the size of the written block. -/
theorem sr2lakat2_stageP {lim : Limits} {P : Program} {ps p d : ℕ} {A n K H PB T : ℕ}
    {hv : List ℕ} {Tp : (ℕ → ℤ) → Prop} {μ : ℕ → ℤ}
    (hps : P[ps]? = some (sr2lake3sStBody p hv.length)) (hHA : H + hv.length ≤ A)
    (hAP : A + K ≤ PB) (hPS : PB ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd : d < lim.depth)
    (hfill : ∀ μ1 : ℕ → ℤ, (∀ s < hv.length, μ1 (H + s) = (hv.getD s 0 : ℤ)) →
      (∀ x, (x < H ∨ H + hv.length ≤ x) → μ1 x = μ x) →
      Meets lim P p (d + 1) [(A : ℤ), (n : ℤ), (H : ℤ), (PB : ℤ)] μ1 T
        fun r μ' => r = 0 ∧ Tp μ' ∧
          ∀ x < PB, (x < A ∨ A + K ≤ x) → μ' x = μ1 x) :
    Meets lim P ps d (sr2lake3sStArgs A n H PB hv) μ (T + 10 * hv.length + 20)
      (sr2lakat2StP H A K PB hv Tp μ) := by
  refine sr2lake3s_st_meets hps (fun μ1 h1 h2 => ?_) (by omega) hsw hd
  refine (hfill μ1 h1 h2).mono le_rfl fun r μ' ⟨hr, ht, hf⟩ =>
    ⟨hr, ht, fun s hs => ?_, fun x hx hx1 hx2 => ?_⟩
  · rw [hf _ (by omega) (Or.inl (by omega))]; exact h1 s hs
  · rw [hf x hx hx2]; exact h2 x hx1

/-- The flat stage. -/
theorem sr2lakat2_stage {lim : Limits} {P : Program} {ps p d : ℕ} {A n H PB T : ℕ}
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
      (sr2lakat2StR H A n PB hv tab μ) :=
  sr2lakat2_stageP (Tp := fun m => ∀ i < n, m (A + i) = tab i) hps hHA hAP hPS hsw hd hfill

/-- Transfer of a table's values through a stage (chain level). -/
theorem sr2lakat2_xf {μ μ' : ℕ → ℤ} {PB H K A m c n : ℕ} {f : ℕ → ℤ}
    (hf : ∀ x < PB, (x < H ∨ H + K ≤ x) → (x < A ∨ A + m ≤ x) → μ' x = μ x)
    (h : ∀ i < n, μ (c + i) = f i) (h1 : c + n ≤ PB) (h2 : H + K ≤ c)
    (h3 : c + n ≤ A ∨ A + m ≤ c) : ∀ i < n, μ' (c + i) = f i := fun i hi => by
  rw [hf _ (by omega) (Or.inr (by omega)) (by omega)]; exact h i hi

/-! ## 2. The descriptor stage (RC / RI / PC / PI) -/

set_option maxHeartbeats 8000000 in
/-- **A descriptor stage**: header `[W1, A1, A2, P, Q, fl]` then the fill `sr2lakat2_ds_meets`. -/
theorem sr2lakat2_ds_stage {lim : Limits} {P : Program} {ps p d q iDiv iPow iLog : ℕ}
    (hps : P[ps]? = some (sr2lake3sStBody p 6))
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3DsE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ}
    {A n H PB W1 A1 A2 Pp Qq fl B : ℕ} (g1 g2 : ℕ → ℕ → ℕ)
    (hHA : H + 6 ≤ A) (hPQ : Pp + Qq = W1) (hfl : fl ≤ 3) (hA2S : A2 ≤ lim.space)
    (hA1 : ∀ c < n, ∀ r < W1, μ (A1 + c * W1 + r) = (g1 c r : ℤ) ∧ g1 c r ≤ B)
    (hA1r : A1 + n * W1 ≤ PB ∧ (A1 + n * W1 ≤ A ∨ A + n * W1 ≤ A1) ∧
      (H + 6 ≤ A1 ∨ A1 + n * W1 ≤ H))
    (hA2 : fl = 3 → (∀ c < n, ∀ r < W1, μ (A2 + c * W1 + r) = (g2 c r : ℤ) ∧ g2 c r ≤ B) ∧
      A2 + n * W1 ≤ PB ∧ (A2 + n * W1 ≤ A ∨ A + n * W1 ≤ A2) ∧ (H + 6 ≤ A2 ∨ A2 + n * W1 ≤ H))
    (hAP : A + n * W1 ≤ PB) (hsp : PB + sr2lakat2DsD ≤ lim.space)
    (hW : ((lim.space + 16 * (B + n * W1 + W1 + 8) : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P ps d (sr2lake3sStArgs A (n * W1) H PB [W1, A1, A2, Pp, Qq, fl]) μ
      (sr2lakat2DsT n W1 B + 10 * 6 + 20)
      (sr2lakat2StR H A (n * W1) PB [W1, A1, A2, Pp, Qq, fl]
        (fun i => (sr2lake3DsV fl W1 (g1 (i / W1) (sr2lake3Pm Pp Qq (i % W1)))
          (g2 (i / W1) (sr2lake3Pm Pp Qq (i % W1))) : ℤ)) μ) := by
  refine sr2lakat2_stage (by exact hps) (by simpa using hHA) hAP (by unfold sr2lakat2DsD at hsp; omega)
    hsw (by omega) fun μ1 h1 h2 => ?_
  have hH : ∀ s < 6, μ1 (H + s) = (([W1, A1, A2, Pp, Qq, fl] : List ℕ).getD s 0 : ℤ) :=
    fun s hs => h1 s (by simpa using hs)
  obtain ⟨e1, e2, e3⟩ := hA1r
  have hl : ([W1, A1, A2, Pp, Qq, fl] : List ℕ).length = 6 := rfl
  refine (sr2lakat2_ds_meets (d := d + 1) hp hq hdiv hpow hlog (μ := μ1) (A := A) (n := n) (H := H)
    (PB := PB) (W1 := W1) (A1 := A1) (A2 := A2) (Pp := Pp) (Qq := Qq) (fl := fl) (B := B) g1 g2
    hH (Or.inl (by omega)) (by omega) hPQ hfl hA2S (fun c hc r hr => ?_) (fun h c hc r hr => ?_)
    hAP hsp hW hsw (by omega)).mono le_rfl fun r μ' ⟨h0, h3, h4⟩ => ⟨h0, fun i hi => ?_, h4⟩
  · obtain ⟨a1, a2⟩ := hA1 c hc r hr
    have := sr2lakat2_idx hc hr
    refine ⟨by rw [h2 _ (by omega), a1], by omega, by omega, a2⟩
  · obtain ⟨b, b1, b2, b3⟩ := hA2 h
    obtain ⟨a1, a2⟩ := b c hc r hr
    have := sr2lakat2_idx hc hr
    refine ⟨by rw [h2 _ (by omega), a1], by omega, by omega, a2⟩
  · have hW0 : 0 < W1 := by
      rcases Nat.eq_zero_or_pos W1 with h | h
      · subst h; simp at hi
      · exact h
    have hc : i / W1 < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)
    have hk : i % W1 < W1 := Nat.mod_lt _ hW0
    have := h3 (i / W1) hc (i % W1) hk
    rw [add_assoc, Nat.div_add_mod] at this
    exact this


/-! ## 3. PV / PJ / SB, SIG, TT stages -/

set_option maxHeartbeats 8000000 in
/-- **A prefix-sum stage** (PV, PJ: `fl = 0`; SB: `fl ≠ 0`): header `[A, T1, T2, fl]`. -/
theorem sr2lakat2_ps_stage {lim : Limits} {P : Program} {ps p d q iDiv iPow iLog : ℕ}
    (hps : P[ps]? = some (sr2lake3sStBody p 4))
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3PsE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A nT H PB T1 T2 fl B : ℕ} (f g : ℕ → ℕ)
    (hHA : H + 4 ≤ A)
    (hT1 : (∀ j < nT, μ (T1 + j) = (f j : ℤ)) ∧ T1 + nT ≤ PB ∧ (T1 + nT ≤ A ∨ A + nT + 1 ≤ T1) ∧
      (H + 4 ≤ T1 ∨ T1 + nT ≤ H))
    (hT2 : fl ≠ 0 → (∀ j < nT, μ (T2 + j) = (g j : ℤ)) ∧ T2 + nT ≤ PB ∧
      (T2 + nT ≤ A ∨ A + nT + 1 ≤ T2) ∧ (H + 4 ≤ T2 ∨ T2 + nT ≤ H))
    (hT12 : T1 ≤ lim.space ∧ T2 ≤ lim.space)
    (hB : sr2lake3tPsV f g fl nT ≤ B ∧ ∀ j < nT, f j ≤ B ∧ (fl ≠ 0 → g j ≤ B))
    (hAP : A + nT + 1 ≤ PB) (hsp : PB + sr2lake3tPsD ≤ lim.space)
    (hW : ((lim.space + B + fl + nT + 1 : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P ps d (sr2lake3sStArgs A (nT + 1) H PB [A, T1, T2, fl]) μ
      (sr2lake3tPsT nT + 10 * 4 + 20)
      (sr2lakat2StR H A (nT + 1) PB [A, T1, T2, fl] (fun i => (sr2lake3tPsV f g fl i : ℤ)) μ) := by
  refine sr2lakat2_stage (by exact hps) (by simpa using hHA) hAP (by unfold sr2lake3tPsD at hsp; omega)
    hsw (by omega) fun μ1 h1 h2 => ?_
  have hH : ∀ s < 4, μ1 (H + s) = (([A, T1, T2, fl] : List ℕ).getD s 0 : ℤ) :=
    fun s hs => h1 s (by simpa using hs)
  have hl : ([A, T1, T2, fl] : List ℕ).length = 4 := rfl
  obtain ⟨a1, a2, a3, a4⟩ := hT1
  refine (sr2lake3t_ps_meets (d := d + 1) hp hq hdiv hpow hlog (μ := μ1) (A := A) (nT := nT)
    (H := H) (PB := PB) (T1 := T1) (T2 := T2) (fl := fl) (B := B) f g hH (Or.inl (by omega))
    (by omega) (fun j hj => ⟨by rw [h2 _ (by omega), a1 j hj], by omega, by omega⟩)
    (fun hfl j hj => ?_) hT12 hB hAP hsp hW hsw (by omega)).mono le_rfl fun r μ' ⟨h0, h3, h4⟩ =>
    ⟨h0, fun i hi => h3 i (by omega), fun x hx hx' => h4 x hx (by omega)⟩
  obtain ⟨b1, b2, b3, b4⟩ := hT2 hfl
  exact ⟨by rw [h2 _ (by omega), b1 j hj], by omega, by omega⟩

set_option maxHeartbeats 8000000 in
/-- **The SIG stage**: header `[CLS + 2, 1 + nb, nb]`. -/
theorem sr2lakat2_sig_stage {lim : Limits} {P : Program} {ps p d q iDiv iPow iLog : ℕ}
    (hps : P[ps]? = some (sr2lake3sStBody p 3))
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3CpE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {A nT nb H PB CLS B : ℕ}
    (sg : ℕ → ℕ → ℕ) (hHA : H + 3 ≤ A)
    (hR : ∀ τ < nT, ∀ r < nb, μ (CLS + 1 + (1 + nb) * τ + 1 + r) = (sg τ r : ℤ) ∧
      CLS + 1 + (1 + nb) * τ + 1 + r < PB ∧
      (CLS + 1 + (1 + nb) * τ + 1 + r < A ∨ A + nT * nb ≤ CLS + 1 + (1 + nb) * τ + 1 + r) ∧
      (CLS + 1 + (1 + nb) * τ + 1 + r < H ∨ H + 3 ≤ CLS + 1 + (1 + nb) * τ + 1 + r) ∧
      sg τ r ≤ B)
    (hAP : A + nT * nb ≤ PB) (hsp : PB + sr2lake3tCpD ≤ lim.space)
    (hW : ((lim.space + 16 * (B + nT * nb + nb + 2) : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P ps d (sr2lake3sStArgs A (nT * nb) H PB (sr2lake3tSgH CLS nb)) μ
      (sr2lake3tSgT nT nb + 10 * 3 + 20)
      (sr2lakat2StR H A (nT * nb) PB (sr2lake3tSgH CLS nb)
        (fun i => (sg (i / nb) (i % nb) : ℤ)) μ) := by
  refine sr2lakat2_stage (by exact hps) (by simpa [sr2lake3tSgH] using hHA) hAP
    (by unfold sr2lake3tCpD at hsp; omega) hsw (by omega) fun μ1 h1 h2 => ?_
  have hH : ∀ s < 3, μ1 (H + s) = ((sr2lake3tSgH CLS nb).getD s 0 : ℤ) :=
    fun s hs => h1 s (by simpa [sr2lake3tSgH] using hs)
  have hl : (sr2lake3tSgH CLS nb).length = 3 := rfl
  refine (sr2lake3t_sig_meets (d := d + 1) hp hq hdiv hpow hlog (μ := μ1) (A := A) (nT := nT)
    (nb := nb) (H := H) (PB := PB) (CLS := CLS) (B := B) sg hH (Or.inl (by omega)) (by omega)
    (fun τ hτ r hr => ?_) hAP hsp hW hsw (by omega)).mono le_rfl fun r μ' ⟨h0, h3, h4⟩ =>
    ⟨h0, fun i hi => ?_, h4⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := hR τ hτ r hr
    exact ⟨by rw [h2 _ (by omega), a1], a2, a3, a5⟩
  · have hnb : 0 < nb := by
      rcases Nat.eq_zero_or_pos nb with h | h
      · subst h; simp at hi
      · exact h
    have hτ : i / nb < nT := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)
    have := h3 (i / nb) hτ (i % nb) (Nat.mod_lt _ hnb)
    rw [add_assoc, Nat.div_add_mod] at this
    exact this

set_option maxHeartbeats 8000000 in
/-- **The TT stage**: the 41-word header `sr2lake3tTtH`. -/
theorem sr2lakat2_tt_stage {lim : Limits} {P : Program} {ps p d q iDiv iPow iLog : ℕ}
    (hps : P[ps]? = some (sr2lake3sStBody p 41))
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3IlE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ}
    {A nT H PB CLS nb CR CJ VOFA PV JOFA PJ SIGA SB B : ℕ} (pop cR cJ pv pj sb : ℕ → ℕ)
    (hHA : H + 41 ≤ A)
    (hpop : ∀ τ < nT, μ (CLS + 1 + (1 + nb) * τ) = (pop τ : ℤ) ∧ CLS + 1 + (1 + nb) * τ < PB ∧
      (CLS + 1 + (1 + nb) * τ < A ∨ A + 8 * nT ≤ CLS + 1 + (1 + nb) * τ) ∧
      (CLS + 1 + (1 + nb) * τ < H ∨ H + 41 ≤ CLS + 1 + (1 + nb) * τ))
    (hcR : (∀ τ < nT, μ (CR + τ) = (cR τ : ℤ)) ∧ CR + nT ≤ PB ∧ (CR + nT ≤ A ∨ A + 8 * nT ≤ CR) ∧
      (H + 41 ≤ CR ∨ CR + nT ≤ H))
    (hcJ : (∀ τ < nT, μ (CJ + τ) = (cJ τ : ℤ)) ∧ CJ + nT ≤ PB ∧ (CJ + nT ≤ A ∨ A + 8 * nT ≤ CJ) ∧
      (H + 41 ≤ CJ ∨ CJ + nT ≤ H))
    (hpv : (∀ τ < nT, μ (PV + τ) = (pv τ : ℤ)) ∧ PV + nT ≤ PB ∧ (PV + nT ≤ A ∨ A + 8 * nT ≤ PV) ∧
      (H + 41 ≤ PV ∨ PV + nT ≤ H))
    (hpj : (∀ τ < nT, μ (PJ + τ) = (pj τ : ℤ)) ∧ PJ + nT ≤ PB ∧ (PJ + nT ≤ A ∨ A + 8 * nT ≤ PJ) ∧
      (H + 41 ≤ PJ ∨ PJ + nT ≤ H))
    (hsb : (∀ τ < nT, μ (SB + τ) = (sb τ : ℤ)) ∧ SB + nT ≤ PB ∧ (SB + nT ≤ A ∨ A + 8 * nT ≤ SB) ∧
      (H + 41 ≤ SB ∨ SB + nT ≤ H))
    (hAd : CLS + 1 ≤ PB ∧ CR ≤ PB ∧ CJ ≤ PB ∧ PV ≤ PB ∧ PJ ≤ PB ∧ SB ≤ PB ∧ VOFA ≤ PB ∧
      JOFA ≤ PB ∧ SIGA ≤ PB)
    (hB : ∀ τ < nT, pop τ + cR τ + cJ τ + sb τ + pv τ + pj τ + nb * τ + nb + 8 ≤ B)
    (hAP : A + 8 * nT ≤ PB) (hsp : PB + sr2lake3tIlD ≤ lim.space)
    (hW : ((lim.space + 16 * (B + 8 * nT + 10) : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P ps d (sr2lake3sStArgs A (8 * nT) H PB
        (sr2lake3tTtH CLS nb CR CJ VOFA PV JOFA PJ SIGA SB H)) μ
      (sr2lake3tTtT nT + 10 * 41 + 20)
      (sr2lakat2StR H A (8 * nT) PB (sr2lake3tTtH CLS nb CR CJ VOFA PV JOFA PJ SIGA SB H)
        (fun i => (sr2lake3tTtV nb VOFA JOFA SIGA pop cR cJ pv pj sb (i % 8) (i / 8) : ℤ)) μ) := by
  have hl : (sr2lake3tTtH CLS nb CR CJ VOFA PV JOFA PJ SIGA SB H).length = 41 := rfl
  refine sr2lakat2_stage (by rw [hl]; exact hps) (by omega) hAP
    (by unfold sr2lake3tIlD at hsp; omega) hsw (by omega) fun μ1 h1 h2 => ?_
  rw [hl] at h1 h2
  have hH : ∀ s < 41, μ1 (H + s) =
      ((sr2lake3tTtH CLS nb CR CJ VOFA PV JOFA PJ SIGA SB H).getD s 0 : ℤ) := fun s hs => h1 s hs
  obtain ⟨c1, c2, c3, c4⟩ := hcR
  obtain ⟨j1, j2, j3, j4⟩ := hcJ
  obtain ⟨v1, v2, v3, v4⟩ := hpv
  obtain ⟨w1, w2, w3, w4⟩ := hpj
  obtain ⟨s1, s2, s3, s4⟩ := hsb
  refine (sr2lakat2_tt_meets (d := d + 1) hp hq hdiv hpow hlog (μ := μ1) (A := A) (nT := nT)
    (H := H) (PB := PB) (CLS := CLS) (nb := nb) (CR := CR) (CJ := CJ) (VOFA := VOFA) (PV := PV)
    (JOFA := JOFA) (PJ := PJ) (SIGA := SIGA) (SB := SB) (B := B) pop cR cJ pv pj sb hH
    (Or.inl hHA) (by omega) (fun τ hτ => ?_) (fun τ hτ => ?_) (fun τ hτ => ?_) (fun τ hτ => ?_)
    (fun τ hτ => ?_) (fun τ hτ => ?_) hAd hB hAP hsp hW hsw (by omega)).mono le_rfl
    fun r μ' ⟨h0, h3, h4⟩ => ⟨h0, fun i hi => ?_, h4⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hpop τ hτ
    exact ⟨by rw [h2 _ (by omega), a1], a2, a3⟩
  · exact ⟨by rw [h2 _ (by omega), c1 τ hτ], by omega, by omega⟩
  · exact ⟨by rw [h2 _ (by omega), j1 τ hτ], by omega, by omega⟩
  · exact ⟨by rw [h2 _ (by omega), v1 τ hτ], by omega, by omega⟩
  · exact ⟨by rw [h2 _ (by omega), w1 τ hτ], by omega, by omega⟩
  · exact ⟨by rw [h2 _ (by omega), s1 τ hτ], by omega, by omega⟩
  · have hτ : i / 8 < nT := by omega
    have := h3 (i / 8) hτ (i % 8) (Nat.mod_lt _ (by norm_num))
    rw [show A + 8 * (i / 8) + i % 8 = A + i by omega] at this
    exact this


/-! ## 4. INV, ER, EN stages -/

theorem sr2lakat2_rdx {μ μ1 : ℕ → ℤ} {H K A m PB c : ℕ} {v : ℤ}
    (h2 : ∀ x, (x < H ∨ H + K ≤ x) → μ1 x = μ x)
    (h : μ c = v ∧ c < PB ∧ (c < A ∨ A + m ≤ c) ∧ (c < H ∨ H + K ≤ c)) :
    μ1 c = v ∧ c < PB ∧ (c < A ∨ A + m ≤ c) :=
  ⟨by rw [h2 c h.2.2.2, h.1], h.2.1, h.2.2.1⟩

set_option maxHeartbeats 8000000 in
/-- **The INV stage** (scatter over `j < numJ`, after zeroing): header `[POOL, numJ, nP]`. -/
theorem sr2lakat2_inv_stage {lim : Limits} {P : Program} {ps p d q iDiv iPow iLog : ℕ}
    (hps : P[ps]? = some (sr2lake3sStBody p 3))
    (hp : P[p]? = some (sr2lake3ScatBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3vIvE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {numJ nP : ℕ} (π : Fin numJ → Fin nP)
    {μ : ℕ → ℤ} {H POOL INV PB : ℕ}
    (hpool : ∀ j (hj : j < numJ), μ (POOL + j) = ((π ⟨j, hj⟩).val : ℤ))
    (hHd : H + 3 ≤ POOL ∨ POOL + numJ ≤ H)
    (hHP : H + 3 ≤ INV) (hPP : POOL + numJ ≤ INV)
    (hzero : ∀ x < (numJ / nP + 1) * nP, μ (INV + x) = 0)
    (hAP : INV + (numJ / nP + 1) * nP ≤ PB) (hsp : PB + sr2lake3vIvD ≤ lim.space)
    (hW : ((lim.space + 16 * (numJ + nP + 8) : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P ps d (sr2lake3sStArgs INV numJ H PB [POOL, numJ, nP]) μ
      (sr2lake3vIvRT numJ nP + 10 * 3 + 20)
      (sr2lakat2StP H INV ((numJ / nP + 1) * nP) PB [POOL, numJ, nP]
        (fun m => ∀ s ≤ numJ / nP, ∀ a < nP, m (INV + (s * nP + a)) =
          (sr2lake3InvM π numJ s a : ℤ)) μ) := by
  have hl : ([POOL, numJ, nP] : List ℕ).length = 3 := rfl
  refine sr2lakat2_stageP (by exact hps) (by omega) hAP (by unfold sr2lake3vIvD at hsp; omega)
    hsw (by omega) fun μ1 h1 h2 => ?_
  rw [hl] at h1 h2
  refine (sr2lake3v_inv_meets (d := d + 1) hp hq hdiv hpow hlog π (μ := μ1) (H := H) (POOL := POOL)
    (INV := INV) (PB := PB) (fun s hs => h1 s (by omega)) (fun j hj => ?_) hHP hPP
    (fun x hx => ?_) hAP hsp hW hsw (by omega)).mono le_rfl fun r μ' h => h
  · rw [h2 _ (by omega)]; exact hpool j hj
  · rw [h2 _ (by omega)]; exact hzero x hx

set_option maxHeartbeats 8000000 in
/-- **The ER stage**: header `[EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP]`. -/
theorem sr2lakat2_er_stage {lim : Limits} {P : Program} {ps p d q iDiv iPow iLog : ℕ}
    (hps : P[ps]? = some (sr2lake3sStBody p 11))
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3ErE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ}
    {A nE H PB EDG OFF TC CT IT WR U w num POOL nP Bu Bi K B : ℕ}
    (x et cc : ℕ → ℕ) (gC gI : ℕ → ℕ → ℕ) (hHA : H + 11 ≤ A)
    (hx : ∀ i < nE, μ (EDG + (1 + 5 * i + OFF)) = (x i : ℤ) ∧ EDG + (1 + 5 * i + OFF) < PB ∧
      (EDG + (1 + 5 * i + OFF) < A ∨ A + nE ≤ EDG + (1 + 5 * i + OFF)) ∧
      (EDG + (1 + 5 * i + OFF) < H ∨ H + 11 ≤ EDG + (1 + 5 * i + OFF)))
    (het : ∀ i < nE, μ (EDG + (1 + 5 * i + 4)) = (et i : ℤ) ∧ EDG + (1 + 5 * i + 4) < PB ∧
      (EDG + (1 + 5 * i + 4) < A ∨ A + nE ≤ EDG + (1 + 5 * i + 4)) ∧
      (EDG + (1 + 5 * i + 4) < H ∨ H + 11 ≤ EDG + (1 + 5 * i + 4)))
    (hcc : ∀ i < nE, μ (TC + et i) = (cc i : ℤ) ∧ TC + et i < PB ∧
      (TC + et i < A ∨ A + nE ≤ TC + et i) ∧ (TC + et i < H ∨ H + 11 ≤ TC + et i))
    (hC : ∀ i < nE, ∀ k < WR, μ (CT + (cc i * WR + k)) = (gC (cc i) k : ℤ) ∧
      CT + (cc i * WR + k) < PB ∧ (CT + (cc i * WR + k) < A ∨ A + nE ≤ CT + (cc i * WR + k)) ∧
      (CT + (cc i * WR + k) < H ∨ H + 11 ≤ CT + (cc i * WR + k)) ∧ gC (cc i) k ≤ 1)
    (hI : ∀ i < nE, ∀ k < WR, μ (IT + (cc i * WR + k)) = (gI (cc i) k : ℤ) ∧
      IT + (cc i * WR + k) < PB ∧ (IT + (cc i * WR + k) < A ∨ A + nE ≤ IT + (cc i * WR + k)) ∧
      (IT + (cc i * WR + k) < H ∨ H + 11 ≤ IT + (cc i * WR + k)) ∧ gI (cc i) k ≤ Bi)
    (hCT : CT ≤ lim.space) (hIT : IT ≤ lim.space) (hPO : POOL ≤ lim.space) (hw : 1 ≤ w)
    (hxB : ∀ i < nE, x i < 2 ^ Bu ∧ x i ≤ B ∧ et i ≤ B ∧ cc i ≤ B ∧ cc i * WR ≤ B)
    (hUB : U + WR + 1 ≤ Bu)
    (hK : (2 ^ U * (num / w + 1) + B) * 2 ^ WR + WR * 2 ^ Bi ≤ K)
    (hAP : A + nE ≤ PB) (hsp : PB + sr2lakat2ErD ≤ lim.space)
    (hW : ((lim.space + 32 * (K + 2 * 2 ^ Bu + 2 ^ Bi + Bi + num + w + nE + 4 * B + B + WR + U +
      Bu + nP + 8) : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P ps d (sr2lake3sStArgs A nE H PB [EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP]) μ
      (sr2lakat2ErT nE WR U w num Bu Bi + 10 * 11 + 20)
      (sr2lakat2StR H A nE PB [EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP]
        (fun i => (sr2lake3RwV (gC (cc i)) (gI (cc i)) WR U w num (x i) 0 : ℤ)) μ) := by
  have hl : ([EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP] : List ℕ).length = 11 := rfl
  refine sr2lakat2_stage (by exact hps) (by omega) hAP (by unfold sr2lakat2ErD at hsp; omega)
    hsw (by omega) fun μ1 h1 h2 => ?_
  rw [hl] at h1 h2
  refine (sr2lakat2_er_meets (d := d + 1) hp hq hdiv hpow hlog (μ := μ1) (A := A) (nE := nE)
    (H := H) (PB := PB) (EDG := EDG) (OFF := OFF) (TC := TC) (CT := CT) (IT := IT) (WR := WR)
    (U := U) (w := w) (num := num) (POOL := POOL) (nP := nP) (Bu := Bu) (Bi := Bi) (K := K)
    (B := B) x et cc gC gI (fun s hs => h1 s (by omega)) (Or.inl (by omega)) (by omega)
    (fun i hi => sr2lakat2_rdx h2 (hx i hi)) (fun i hi => sr2lakat2_rdx h2 (het i hi))
    (fun i hi => sr2lakat2_rdx h2 (hcc i hi))
    (fun i hi k hk => ?_) (fun i hi k hk => ?_) hCT hIT hPO hw hxB hUB hK hAP hsp hW hsw
    (by omega)).mono le_rfl fun r μ' h => h
  · obtain ⟨a1, a2, a3, a4, a5⟩ := hC i hi k hk
    exact ⟨by rw [h2 _ a4, a1], a2, a3, a5⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := hI i hi k hk
    exact ⟨by rw [h2 _ a4, a1], a2, a3, a5⟩

set_option maxHeartbeats 8000000 in
/-- **The EN stage**: same header as ER (OFF = 1, tables PC/PI). -/
theorem sr2lakat2_en_stage {lim : Limits} {P : Program} {ps p d q iDiv iPow iLog : ℕ}
    (hps : P[ps]? = some (sr2lake3sStBody p 11))
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3EnE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ}
    {A nE H PB EDG OFF TC CT IT WR U w num POOL nP Bu Bi K B : ℕ}
    (x et cc a : ℕ → ℕ) (gC gI : ℕ → ℕ → ℕ) (hHA : H + 11 ≤ A)
    (hx : ∀ i < nE, μ (EDG + (1 + 5 * i + OFF)) = (x i : ℤ) ∧ EDG + (1 + 5 * i + OFF) < PB ∧
      (EDG + (1 + 5 * i + OFF) < A ∨ A + nE ≤ EDG + (1 + 5 * i + OFF)) ∧
      (EDG + (1 + 5 * i + OFF) < H ∨ H + 11 ≤ EDG + (1 + 5 * i + OFF)))
    (het : ∀ i < nE, μ (EDG + (1 + 5 * i + 4)) = (et i : ℤ) ∧ EDG + (1 + 5 * i + 4) < PB ∧
      (EDG + (1 + 5 * i + 4) < A ∨ A + nE ≤ EDG + (1 + 5 * i + 4)) ∧
      (EDG + (1 + 5 * i + 4) < H ∨ H + 11 ≤ EDG + (1 + 5 * i + 4)))
    (hcc : ∀ i < nE, μ (TC + et i) = (cc i : ℤ) ∧ TC + et i < PB ∧
      (TC + et i < A ∨ A + nE ≤ TC + et i) ∧ (TC + et i < H ∨ H + 11 ≤ TC + et i))
    (hC : ∀ i < nE, ∀ k < WR, μ (CT + (cc i * WR + k)) = (gC (cc i) k : ℤ) ∧
      CT + (cc i * WR + k) < PB ∧ (CT + (cc i * WR + k) < A ∨ A + nE ≤ CT + (cc i * WR + k)) ∧
      (CT + (cc i * WR + k) < H ∨ H + 11 ≤ CT + (cc i * WR + k)) ∧ gC (cc i) k ≤ 1)
    (hI : ∀ i < nE, ∀ k < WR, μ (IT + (cc i * WR + k)) = (gI (cc i) k : ℤ) ∧
      IT + (cc i * WR + k) < PB ∧ (IT + (cc i * WR + k) < A ∨ A + nE ≤ IT + (cc i * WR + k)) ∧
      (IT + (cc i * WR + k) < H ∨ H + 11 ≤ IT + (cc i * WR + k)) ∧ gI (cc i) k ≤ Bi)
    (hpool : ∀ i < nE, μ (POOL + x i) = (a i : ℤ) ∧ POOL + x i < PB ∧
      (POOL + x i < A ∨ A + nE ≤ POOL + x i) ∧ (POOL + x i < H ∨ H + 11 ≤ POOL + x i))
    (hCT : CT ≤ lim.space) (hIT : IT ≤ lim.space) (hPO : POOL ≤ lim.space) (hw : 1 ≤ w)
    (hnP : 1 ≤ nP)
    (hxB : ∀ i < nE, a i < 2 ^ Bu ∧ a i ≤ B ∧ x i ≤ B ∧ et i ≤ B ∧ cc i ≤ B ∧ cc i * WR ≤ B)
    (hUB : U + WR + 1 ≤ Bu)
    (hK : (B * (2 ^ U * (num / w + 1)) + (2 ^ U * (num / w + 1) + B)) * 2 ^ WR +
      WR * 2 ^ Bi ≤ K)
    (hAP : A + nE ≤ PB) (hsp : PB + sr2lakat2EnD ≤ lim.space)
    (hW : ((lim.space + 32 * (K + 2 * 2 ^ Bu + 2 ^ Bi + Bi + num + w + nE + 4 * B + B + WR + U +
      Bu + nP + 8) : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P ps d (sr2lake3sStArgs A nE H PB [EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP]) μ
      (sr2lakat2EnT nE WR U w num Bu Bi nP B + 10 * 11 + 20)
      (sr2lakat2StR H A nE PB [EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP]
        (fun i => (sr2lake3RwV (gC (cc i)) (gI (cc i)) WR U w num (a i)
          (x i / nP * (2 ^ U * (num / w + 1))) : ℤ)) μ) := by
  have hl : ([EDG, OFF, TC, CT, IT, WR, U, w, num, POOL, nP] : List ℕ).length = 11 := rfl
  refine sr2lakat2_stage (by exact hps) (by omega) hAP (by unfold sr2lakat2EnD at hsp; omega)
    hsw (by omega) fun μ1 h1 h2 => ?_
  rw [hl] at h1 h2
  refine (sr2lakat2_en_meets (d := d + 1) hp hq hdiv hpow hlog (μ := μ1) (A := A) (nE := nE)
    (H := H) (PB := PB) (EDG := EDG) (OFF := OFF) (TC := TC) (CT := CT) (IT := IT) (WR := WR)
    (U := U) (w := w) (num := num) (POOL := POOL) (nP := nP) (Bu := Bu) (Bi := Bi) (K := K)
    (B := B) x et cc a gC gI (fun s hs => h1 s (by omega)) (by omega) (Or.inl (by omega))
    (fun i hi => sr2lakat2_rdx h2 (hx i hi)) (fun i hi => sr2lakat2_rdx h2 (het i hi))
    (fun i hi => sr2lakat2_rdx h2 (hcc i hi))
    (fun i hi k hk => ?_) (fun i hi k hk => ?_) (fun i hi => sr2lakat2_rdx h2 (hpool i hi))
    hCT hIT hPO hw hnP hxB hUB hK hAP hsp hW hsw (by omega)).mono le_rfl fun r μ' h => h
  · obtain ⟨a1, a2, a3, a4, a5⟩ := hC i hi k hk
    exact ⟨by rw [h2 _ a4, a1], a2, a3, a5⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := hI i hi k hk
    exact ⟨by rw [h2 _ a4, a1], a2, a3, a5⟩


/-! ## 5. E9 and VOFA stages -/

set_option maxHeartbeats 8000000 in
/-- **The E9 stage**: header `[EDG, SB, ER, CJ, EN, POOL, nP]`. -/
theorem sr2lakat2_e9_stage {lim : Limits} {P : Program} {ps p d q iDiv iPow iLog : ℕ}
    (hps : P[ps]? = some (sr2lake3sStBody p 7))
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3E9E))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ}
    {A nE H PB EDG SB ER CJ EN POOL nP B : ℕ} (ed : ℕ → ℕ → ℕ) (sb cj er en pool : ℕ → ℕ)
    (hHA : H + 7 ≤ A)
    (hed : ∀ q < nE, ∀ t < 5, μ (EDG + 1 + 5 * q + t) = (ed q t : ℤ) ∧
      EDG + 1 + 5 * q + t < PB ∧ (EDG + 1 + 5 * q + t < A ∨ A + nE * 9 ≤ EDG + 1 + 5 * q + t) ∧
      (EDG + 1 + 5 * q + t < H ∨ H + 7 ≤ EDG + 1 + 5 * q + t) ∧ ed q t ≤ B)
    (hsb : ∀ q < nE, μ (SB + ed q 4) = (sb (ed q 4) : ℤ) ∧ SB + ed q 4 < PB ∧
      (SB + ed q 4 < A ∨ A + nE * 9 ≤ SB + ed q 4) ∧ (SB + ed q 4 < H ∨ H + 7 ≤ SB + ed q 4))
    (hcj : ∀ q < nE, μ (CJ + ed q 4) = (cj (ed q 4) : ℤ) ∧ CJ + ed q 4 < PB ∧
      (CJ + ed q 4 < A ∨ A + nE * 9 ≤ CJ + ed q 4) ∧ (CJ + ed q 4 < H ∨ H + 7 ≤ CJ + ed q 4))
    (her : ∀ q < nE, μ (ER + q) = (er q : ℤ) ∧ ER + q < PB ∧ (ER + q < A ∨ A + nE * 9 ≤ ER + q) ∧
      (ER + q < H ∨ H + 7 ≤ ER + q))
    (hen : ∀ q < nE, μ (EN + q) = (en q : ℤ) ∧ EN + q < PB ∧ (EN + q < A ∨ A + nE * 9 ≤ EN + q) ∧
      (EN + q < H ∨ H + 7 ≤ EN + q))
    (hpl : ∀ q < nE, μ (POOL + ed q 1) = (pool (ed q 1) : ℤ) ∧ POOL + ed q 1 < PB ∧
      (POOL + ed q 1 < A ∨ A + nE * 9 ≤ POOL + ed q 1) ∧ (POOL + ed q 1 < H ∨ H + 7 ≤ POOL + ed q 1))
    (hB : ∀ q < nE, sb (ed q 4) + er q * cj (ed q 4) + en q ≤ B ∧ er q ≤ B ∧ cj (ed q 4) ≤ B ∧
      ed q 0 * nP + pool (ed q 1) ≤ B ∧ ed q 2 * nP + ed q 3 ≤ B)
    (hnP : nP ≤ B) (hAP : A + nE * 9 ≤ PB) (hsp : PB + sr2lakat2E9D ≤ lim.space)
    (hW : ((lim.space + 16 * (B + nE * 9 + 20) : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P ps d (sr2lake3sStArgs A (nE * 9) H PB [EDG, SB, ER, CJ, EN, POOL, nP]) μ
      (sr2lakat2E9T nE + 10 * 7 + 20)
      (sr2lakat2StR H A (nE * 9) PB [EDG, SB, ER, CJ, EN, POOL, nP]
        (fun i => (sr2lake3E9V ed sb cj er en pool nP (i / 9) (i % 9) : ℤ)) μ) := by
  have hl : ([EDG, SB, ER, CJ, EN, POOL, nP] : List ℕ).length = 7 := rfl
  refine sr2lakat2_stage (by exact hps) (by omega) hAP (by unfold sr2lakat2E9D at hsp; omega)
    hsw (by omega) fun μ1 h1 h2 => ?_
  rw [hl] at h1 h2
  refine (sr2lakat2_e9_meets (d := d + 1) hp hq hdiv hpow hlog (μ := μ1) (A := A) (nE := nE)
    (H := H) (PB := PB) (EDG := EDG) (SB := SB) (ER := ER) (CJ := CJ) (EN := EN) (POOL := POOL)
    (nP := nP) (B := B) ed sb cj er en pool (fun s hs => h1 s (by omega)) (Or.inl (by omega))
    (by omega) (fun q hq t ht => ?_) (fun q hq => sr2lakat2_rdx h2 (hsb q hq))
    (fun q hq => sr2lakat2_rdx h2 (hcj q hq)) (fun q hq => sr2lakat2_rdx h2 (her q hq))
    (fun q hq => sr2lakat2_rdx h2 (hen q hq)) (fun q hq => sr2lakat2_rdx h2 (hpl q hq))
    hB hnP hAP hsp hW hsw (by omega)).mono le_rfl fun r μ' ⟨h0, h3, h4⟩ =>
    ⟨h0, fun i hi => ?_, h4⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := hed q hq t ht
    exact ⟨by rw [h2 _ a4, a1], a2, a3, a5⟩
  · have hc : i / 9 < nE := by omega
    have := h3 (i / 9) hc (i % 9) (Nat.mod_lt _ (by norm_num))
    rw [show A + 9 * (i / 9) + i % 9 = A + i by omega] at this
    exact this

set_option maxHeartbeats 8000000 in
/-- **The VOFA stage**: the 14-word header `sr2lake3vVoH`. Tables below the output, header below all. -/
theorem sr2lakat2_vo_stage {lim : Limits} {P : Program} {ps p d q iDiv iPow iLog : ℕ}
    (hps : P[ps]? = some (sr2lake3sStBody p 14))
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3vVoE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v₀ : Fin numR) (j₀ : Fin numJ)
    (hv₀ : v₀.val = 0) {μ : ℕ → ℤ} {H PV TC TZ RC RI VOFA PB : ℕ}
    (hHA : H + 14 ≤ VOFA)
    (hHd : H + 14 ≤ PV ∧ H + 14 ≤ TC ∧ H + 14 ≤ TZ ∧ H + 14 ≤ RC ∧ H + 14 ≤ RI)
    (hPV : ∀ t ≤ sr2lake4Toff φ (sr2lagNTb lay),
      μ (PV + t) = (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR t : ℤ))
    (hTC : ∀ t < sr2lake4Toff φ (sr2lagNTb lay), μ (TC + t) = (sr2lake3CodeOf φ t : ℤ))
    (hTZ : ∀ t < sr2lake4Toff φ (sr2lagNTb lay),
      μ (TZ + t) = ((t - sr2lake4Toff φ (sr2lake3CodeOf φ t) : ℕ) : ℤ))
    (hRC : ∀ c < sr2lagNTb lay, ∀ k < lay.FT + lay.OT,
      μ (RC + (c * (lay.FT + lay.OT) + k)) = (sr2lake3vRC φ c k : ℤ))
    (hRI : ∀ c < sr2lagNTb lay, ∀ k < lay.FT + lay.OT,
      μ (RI + (c * (lay.FT + lay.OT) + k)) = (sr2lake3TI φ (sr2lagTbOf lay c) k : ℤ))
    (hlow : PV + sr2lake4Toff φ (sr2lagNTb lay) + 1 ≤ VOFA ∧
      TC + sr2lake4Toff φ (sr2lagNTb lay) ≤ VOFA ∧ TZ + sr2lake4Toff φ (sr2lagNTb lay) ≤ VOFA ∧
      RC + sr2lagNTb lay * (lay.FT + lay.OT) ≤ VOFA ∧ RI + sr2lagNTb lay * (lay.FT + lay.OT) ≤ VOFA)
    (hAP : VOFA + sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lake4Toff φ (sr2lagNTb lay)) ≤ PB)
    (hsp : PB + sr2lake3vVoD ≤ lim.space)
    (hW : ((sr2lake3vVoB lay numR (sr2lake4Toff φ (sr2lagNTb lay))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lake4Toff φ (sr2lagNTb lay))) lim.space : ℕ) : ℤ)
        ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P ps d (sr2lake3sStArgs VOFA
        (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lake4Toff φ (sr2lagNTb lay))) H PB
        (sr2lake3vVoH lay numR PV (sr2lake4Toff φ (sr2lagNTb lay)) TC TZ RC RI)) μ
      (sr2lake3vVoRT lay numR (sr2lake4Toff φ (sr2lagNTb lay))
        (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lake4Toff φ (sr2lagNTb lay))) + 10 * 14 + 20)
      (sr2lakat2StP H VOFA (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lake4Toff φ (sr2lagNTb lay)))
        PB (sr2lake3vVoH lay numR PV (sr2lake4Toff φ (sr2lagNTb lay)) TC TZ RC RI)
        (fun m => ∀ τ < sr2lake4Toff φ (sr2lagNTb lay), ∀ ρ < (sr2lagLab φ π v₀ j₀).cR τ,
          m (VOFA + (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR τ + ρ)) =
            (((sr2lagLab φ π v₀ j₀).vOf τ ρ).val : ℤ)) μ) := by
  have hl : (sr2lake3vVoH lay numR PV (sr2lake4Toff φ (sr2lagNTb lay)) TC TZ RC RI).length = 14 :=
    rfl
  obtain ⟨d1, d2, d3, d4, d5⟩ := hHd
  refine sr2lakat2_stageP (by rw [hl]; exact hps) (by omega) hAP
    (by unfold sr2lake3vVoD at hsp; omega) hsw (by omega) fun μ1 h1 h2 => ?_
  rw [hl] at h1 h2
  exact (sr2lake3v_vo_meets (d := d + 1) hp hq hdiv hpow hlog φ π v₀ j₀ hv₀ (μ := μ1)
    (H := H) (PV := PV) (TC := TC) (TZ := TZ) (RC := RC) (RI := RI) (VOFA := VOFA) (PB := PB)
    (fun s hs => h1 s hs)
    (fun t ht => by rw [h2 _ (by omega)]; exact hPV t ht)
    (fun t ht => by rw [h2 _ (by omega)]; exact hTC t ht)
    (fun t ht => by rw [h2 _ (by omega)]; exact hTZ t ht)
    (fun c hc k hk => by rw [h2 _ (by omega)]; exact hRC c hc k hk)
    (fun c hc k hk => by rw [h2 _ (by omega)]; exact hRI c hc k hk)
    ⟨hHA, hlow⟩ hAP hsp hW hsw (by omega)).mono le_rfl fun r μ' h => h


/-! ## 7. A generic chain of calls with a threaded invariant -/

/-- `j`-th step: (procedure, argument locals, result local). The chain of `n` calls from `j`. -/
def sr2lakat2Seq (st : ℕ → ℕ × List ℕ × ℕ) : ℕ → ℕ → Stmt
  | _, 0 => .set 0 (k 0)
  | j, n + 1 => .call (st j).1 ((st j).2.1.map v) (st j).2.2 ;; sr2lakat2Seq st (j + 1) n

/-- Exact time of the chain. -/
def sr2lakat2Tot (st : ℕ → ℕ × List ℕ × ℕ) (Ts : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 2
  | j, n + 1 => ((st j).2.1.length + 2 + Ts j) + sr2lakat2Tot st Ts (j + 1) n

theorem sr2lakat2_costv (l : List ℕ) : (List.map (Expr.cost ∘ v) l).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp [Expr.cost] at ih ⊢; omega

theorem sr2lakat2_chain {lim : Limits} {P : Program} {d : ℕ} (hd : d < lim.depth)
    (hw0 : (0 : ℤ) ≤ lim.word)
    (st : ℕ → ℕ × List ℕ × ℕ) (Ts : ℕ → ℕ) (base : ℕ → ℤ) (N cnt : ℕ)
    (Inv : ℕ → (ℕ → ℤ) → Prop)
    (hres : ∀ j < cnt, N ≤ (st j).2.2)
    (hmeet : ∀ j < cnt, ∀ μ, Inv j μ →
      Meets lim P (st j).1 (d + 1) ((st j).2.1.map base) μ (Ts j)
        (fun r μ' => r = 0 ∧ Inv (j + 1) μ')) :
    ∀ n j (loc : ℕ → ℤ) (μ : ℕ → ℤ), j + n = cnt → (∀ i, i < N → loc i = base i) →
      (∀ j' < cnt, ∀ i ∈ (st j').2.1, i < N) → Inv j μ →
      Ends lim P d (sr2lakat2Seq st j n) ⟨loc, μ⟩ (sr2lakat2Tot st Ts j n)
        (fun σ => σ.loc 0 = 0 ∧ Inv cnt σ.mem) := by
  intro n
  induction n with
  | zero =>
    intro j loc μ hj hloc hN hI
    simp only [Nat.add_zero] at hj
    subst hj
    exact Ends.setLast ⟨by simp [Expr.val], hI⟩ (by simp [Expr.Safe, hw0]) (by simp [Expr.cost, sr2lakat2Tot])
  | succ n ih =>
    intro j loc μ hj hloc hN hI
    have hjc : j < cnt := by omega
    refine Ends.callThen (hmeet j hjc μ hI) (fun r μ' ⟨hr, hI'⟩ => ?_) ⟨?_, ?_⟩ hd ?_
    · refine (ih (j + 1) (Function.update loc (st j).2.2 r) μ' (by omega) (fun i hi => ?_) hN hI').mono
        ?_ fun σ h => h
      · rw [Function.update_of_ne (by have := hres j hjc; omega)]; exact hloc i hi
      · have := sr2lakat2_costv (st j).2.1
        simp only [sr2lakat2Tot, List.map_map]
        omega
    · intro e he
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
      trivial
    · rw [List.map_map]
      refine List.map_congr_left fun i hi => ?_
      simp [Expr.val]; exact hloc i (hN j hjc i hi)
    · have := sr2lakat2_costv (st j).2.1
      simp only [sr2lakat2Tot, List.map_map]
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
# Affine wTups prep, group 2a (`ModSr2LayAffineKindRamTuAT2c`)

Prefix `sr2lakat2`. Agent AT2b.

Header at `H` (41 cells reserved
by AT4: `H+41 <= RC`, REL ends `<= H`, other inputs `>= H+41` and `<= RC`). Inputs abstract
(`gRel gTR gSD gSN : ℕ → ℕ → ℕ`, `cR cJ`), bounds `BD BV BJ BS` and additive word hypotheses
`hWD hWV hWJ hWS` (space-free). Post: `r = 0`, the 7 tables (`sr2lakat2TabDs ..`, `sr2lake3tPsV ..`),
frame `x < PB`, outside header `[H, H+41)` and `[RC, SB+nT+1)` unchanged. Time `sr2lakat2Tot ..`.

1.
   So `sr2lake3v_jo_meets` does not exist yet.
2. Groups 2b/2c by the same recipe (copy `sr2lakat2_ga_meets`: `Seq`/`Ts`/`Inv`/per-step `ds_stage`
   style cases). Suggested order and layout (dynamic-size tables LAST):
   2b: zero-fill (`sr2lkrtFill_meets`, args `[INV, K, 0, 0]`) + INV, ER (OFF=2, RC/RI), EN (OFF=1,
   PC/PI), E9; 2c: SIG, TT, VOFA (base fixed), JOFA (base `VOFA + PV[nT]`, an expression `ld`).
   Headers: all scalars (nT, 2^UT.., numR/tgtW+1, ...) are passed as args by the caller.
3. Hand to AT4: compose group 1 (AT1b) -> loads nT -> 2a -> 2b -> 2c.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE Light

/-! ## 8. Group 2a: RC, RI, PC, PI, PV, PJ, SB -/

/-- The flat descriptor table value. -/
def sr2lakat2TabDs (fl W1 P Q : ℕ) (g1 g2 : ℕ → ℕ → ℕ) (i : ℕ) : ℤ :=
  ((sr2lake3DsV fl W1 (g1 (i / W1) (sr2lake3Pm P Q (i % W1)))
    (g2 (i / W1) (sr2lake3Pm P Q (i % W1))) : ℕ) : ℤ)

/-- The steps of group 2a: locals `0 H, 1 PB, 2 REL, 3 TR, 4 SD, 5 SN, 6 CR, 7 CJ, 8 RC, 9 RI,
10 PC, 11 PI, 12 PV, 13 PJ, 14 SB, 15 nC·WR, 16 nC·WS, 17 nT+1, 18 WR, 19 WS, 20 OT, 21 FT, 22 OS,
23 FS, 24..27 = 0,1,2,3`; results in `28 + j`. -/
def sr2lakat2GaSt (ixDs ixPs : ℕ) : ℕ → ℕ × List ℕ × ℕ
  | 0 => (ixDs, [8, 15, 0, 1, 18, 2, 2, 20, 21, 24], 28)
  | 1 => (ixDs, [9, 15, 0, 1, 18, 3, 3, 20, 21, 25], 29)
  | 2 => (ixDs, [10, 16, 0, 1, 19, 4, 4, 22, 23, 26], 30)
  | 3 => (ixDs, [11, 16, 0, 1, 19, 4, 5, 22, 23, 27], 31)
  | 4 => (ixPs, [12, 17, 0, 1, 12, 6, 6, 24], 32)
  | 5 => (ixPs, [13, 17, 0, 1, 13, 7, 7, 24], 33)
  | _ => (ixPs, [14, 17, 0, 1, 14, 6, 7, 25], 34)

/-- The body of group 2a. -/
def sr2lakat2GaBody (ixDs ixPs : ℕ) : Stmt := sr2lakat2Seq (sr2lakat2GaSt ixDs ixPs) 0 7

/-- The arguments of group 2a. -/
def sr2lakat2GaArgs (H PB REL TR SD SN CR CJ RC RI PC PI PV PJ SB nC WR WS OT FT OS FS nT : ℕ) :
    List ℤ :=
  [(H : ℤ), PB, REL, TR, SD, SN, CR, CJ, RC, RI, PC, PI, PV, PJ, SB, ((nC * WR : ℕ) : ℤ),
    ((nC * WS : ℕ) : ℤ), ((nT + 1 : ℕ) : ℤ), WR, WS, OT, FT, OS, FS, 0, 1, 2, 3]

/-- The step times. -/
def sr2lakat2GaTs (nC WR WS nT BD : ℕ) : ℕ → ℕ
  | 0 => sr2lakat2DsT nC WR BD + 10 * 6 + 20
  | 1 => sr2lakat2DsT nC WR BD + 10 * 6 + 20
  | 2 => sr2lakat2DsT nC WS BD + 10 * 6 + 20
  | 3 => sr2lakat2DsT nC WS BD + 10 * 6 + 20
  | _ => sr2lake3tPsT nT + 10 * 4 + 20

/-- The end of the first `j` tables. -/
def sr2lakat2GaA (RC RI PC PI PV PJ SB e : ℕ) : ℕ → ℕ
  | 0 => RC
  | 1 => RI
  | 2 => PC
  | 3 => PI
  | 4 => PV
  | 5 => PJ
  | 6 => SB
  | _ => e

/-- Persistence of the frame fact through one stage. -/
theorem sr2lakat2_inv_step {μ0 μ μ' : ℕ → ℤ} {H K PB RC Aj Aj1 : ℕ} (hK : K ≤ 41)
    (hH : H + 41 ≤ RC) (hR : RC ≤ Aj) (hj : Aj ≤ Aj1)
    (hI : ∀ x < PB, (x < H ∨ H + 41 ≤ x) → (x < RC ∨ Aj ≤ x) → μ x = μ0 x)
    (hf : ∀ x < PB, (x < H ∨ H + K ≤ x) → (x < Aj ∨ Aj1 ≤ x) → μ' x = μ x) :
    ∀ x < PB, (x < H ∨ H + 41 ≤ x) → (x < RC ∨ Aj1 ≤ x) → μ' x = μ0 x := fun x hx h1 h2 => by
  rw [hf x hx (by omega) (by omega), hI x hx h1 (by omega)]

/-- The invariant of group 2a after `j` steps. -/
def sr2lakat2GaInv (μ0 : ℕ → ℤ) (H PB RC RI PC PI PV PJ SB nC WR WS nT OT FT OS FS : ℕ)
    (gRel gTR gSD gSN : ℕ → ℕ → ℕ) (cR cJ : ℕ → ℕ) (j : ℕ) (μ : ℕ → ℤ) : Prop :=
  (∀ x < PB, (x < H ∨ H + 41 ≤ x) →
    (x < RC ∨ sr2lakat2GaA RC RI PC PI PV PJ SB (SB + (nT + 1)) j ≤ x) → μ x = μ0 x) ∧
  (1 ≤ j → ∀ i < nC * WR, μ (RC + i) = sr2lakat2TabDs 0 WR OT FT gRel gRel i) ∧
  (2 ≤ j → ∀ i < nC * WR, μ (RI + i) = sr2lakat2TabDs 1 WR OT FT gTR gTR i) ∧
  (3 ≤ j → ∀ i < nC * WS, μ (PC + i) = sr2lakat2TabDs 2 WS OS FS gSD gSD i) ∧
  (4 ≤ j → ∀ i < nC * WS, μ (PI + i) = sr2lakat2TabDs 3 WS OS FS gSD gSN i) ∧
  (5 ≤ j → ∀ i < nT + 1, μ (PV + i) = (sr2lake3tPsV cR cR 0 i : ℤ)) ∧
  (6 ≤ j → ∀ i < nT + 1, μ (PJ + i) = (sr2lake3tPsV cJ cJ 0 i : ℤ)) ∧
  (7 ≤ j → ∀ i < nT + 1, μ (SB + i) = (sr2lake3tPsV cR cJ 1 i : ℤ))

theorem sr2lakat2_ga_init (μ0 : ℕ → ℤ) (H PB RC RI PC PI PV PJ SB nC WR WS nT OT FT OS FS : ℕ)
    (gRel gTR gSD gSN : ℕ → ℕ → ℕ) (cR cJ : ℕ → ℕ) :
    sr2lakat2GaInv μ0 H PB RC RI PC PI PV PJ SB nC WR WS nT OT FT OS FS gRel gTR gSD gSN cR cJ 0 μ0 :=
  ⟨fun _ _ _ _ => rfl, fun h => absurd h (by omega), fun h => absurd h (by omega),
    fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega),
    fun h => absurd h (by omega), fun h => absurd h (by omega)⟩


set_option maxHeartbeats 16000000 in
/-- **Group 2a**: RC, RI, PC, PI (descriptor tables), PV, PJ, SB (prefix sums), as a chain of 7 stage
calls at consecutive addresses from `RC`. All inputs are abstract tables below `RC` (REL below `H`,
the others `≥ H + 41`). -/
theorem sr2lakat2_ga_meets {lim : Limits} {P : Program}
    {pg d ixDs ixPs pDs qDs pPs qPs iDiv iPow iLog : ℕ}
    (hpg : P[pg]? = some (sr2lakat2GaBody ixDs ixPs))
    (hxD : P[ixDs]? = some (sr2lake3sStBody pDs 6)) (hpD : P[pDs]? = some (sr2lake3FillBody qDs))
    (hqD : P[qDs]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3DsE))
    (hxP : P[ixPs]? = some (sr2lake3sStBody pPs 4)) (hpP : P[pPs]? = some (sr2lake3FillBody qPs))
    (hqP : P[qPs]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3PsE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ0 : ℕ → ℤ}
    {H PB REL TR SD SN CR CJ RC RI PC PI PV PJ SB nC WR WS OT FT OS FS nT BD BV BJ BS : ℕ}
    (gRel gTR gSD gSN : ℕ → ℕ → ℕ) (cR cJ : ℕ → ℕ)
    (hRI : RI = RC + nC * WR) (hPC : PC = RI + nC * WR) (hPI : PI = PC + nC * WS)
    (hPV : PV = PI + nC * WS) (hPJ : PJ = PV + (nT + 1)) (hSB : SB = PJ + (nT + 1))
    (hEnd : SB + (nT + 1) ≤ PB) (hHRC : H + 41 ≤ RC)
    (hOF : OT + FT = WR) (hOS : OS + FS = WS)
    (hREL : ∀ c < nC, ∀ r < WR, μ0 (REL + c * WR + r) = (gRel c r : ℤ) ∧ gRel c r ≤ BD)
    (hRELr : REL + nC * WR ≤ H)
    (hTR : ∀ c < nC, ∀ r < WR, μ0 (TR + c * WR + r) = (gTR c r : ℤ) ∧ gTR c r ≤ BD)
    (hTRr : H + 41 ≤ TR ∧ TR + nC * WR ≤ RC)
    (hSD : ∀ c < nC, ∀ r < WS, μ0 (SD + c * WS + r) = (gSD c r : ℤ) ∧ gSD c r ≤ BD)
    (hSDr : H + 41 ≤ SD ∧ SD + nC * WS ≤ RC)
    (hSN : ∀ c < nC, ∀ r < WS, μ0 (SN + c * WS + r) = (gSN c r : ℤ) ∧ gSN c r ≤ BD)
    (hSNr : H + 41 ≤ SN ∧ SN + nC * WS ≤ RC)
    (hCR : ∀ j < nT, μ0 (CR + j) = (cR j : ℤ)) (hCRr : H + 41 ≤ CR ∧ CR + nT ≤ RC)
    (hCJ : ∀ j < nT, μ0 (CJ + j) = (cJ j : ℤ)) (hCJr : H + 41 ≤ CJ ∧ CJ + nT ≤ RC)
    (hBV : sr2lake3tPsV cR cR 0 nT ≤ BV ∧ ∀ j < nT, cR j ≤ BV)
    (hBJ : sr2lake3tPsV cJ cJ 0 nT ≤ BJ ∧ ∀ j < nT, cJ j ≤ BJ)
    (hBS : sr2lake3tPsV cR cJ 1 nT ≤ BS ∧ ∀ j < nT, cR j ≤ BS ∧ cJ j ≤ BS)
    (hsp1 : PB + sr2lakat2DsD ≤ lim.space) (hsp2 : PB + sr2lake3tPsD ≤ lim.space)
    (hWD : ((lim.space + 16 * (BD + (nC * WR + nC * WS) + (WR + WS) + 8) : ℕ) : ℤ) ≤ lim.word)
    (hWV : ((lim.space + BV + 0 + nT + 1 : ℕ) : ℤ) ≤ lim.word)
    (hWJ : ((lim.space + BJ + 0 + nT + 1 : ℕ) : ℤ) ≤ lim.word)
    (hWS : ((lim.space + BS + 1 + nT + 1 : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth) :
    Meets lim P pg d (sr2lakat2GaArgs H PB REL TR SD SN CR CJ RC RI PC PI PV PJ SB nC WR WS OT FT
      OS FS nT) μ0 (sr2lakat2Tot (sr2lakat2GaSt ixDs ixPs) (sr2lakat2GaTs nC WR WS nT BD) 0 7)
      (fun r μ' => r = 0 ∧
        (∀ i < nC * WR, μ' (RC + i) = sr2lakat2TabDs 0 WR OT FT gRel gRel i) ∧
        (∀ i < nC * WR, μ' (RI + i) = sr2lakat2TabDs 1 WR OT FT gTR gTR i) ∧
        (∀ i < nC * WS, μ' (PC + i) = sr2lakat2TabDs 2 WS OS FS gSD gSD i) ∧
        (∀ i < nC * WS, μ' (PI + i) = sr2lakat2TabDs 3 WS OS FS gSD gSN i) ∧
        (∀ i < nT + 1, μ' (PV + i) = (sr2lake3tPsV cR cR 0 i : ℤ)) ∧
        (∀ i < nT + 1, μ' (PJ + i) = (sr2lake3tPsV cJ cJ 0 i : ℤ)) ∧
        (∀ i < nT + 1, μ' (SB + i) = (sr2lake3tPsV cR cJ 1 i : ℤ)) ∧
        ∀ x < PB, (x < H ∨ H + 41 ≤ x) → (x < RC ∨ SB + (nT + 1) ≤ x) → μ' x = μ0 x) := by
  have hsw0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hsw
  obtain ⟨hTR1, hTR2⟩ := hTRr
  obtain ⟨hSD1, hSD2⟩ := hSDr
  obtain ⟨hSN1, hSN2⟩ := hSNr
  obtain ⟨hCR1, hCR2⟩ := hCRr
  obtain ⟨hCJ1, hCJ2⟩ := hCJr
  have hPBs : PB ≤ lim.space := by unfold sr2lakat2DsD at hsp1; omega
  refine Meets.of_body hpg ?_
  unfold sr2lakat2GaBody
  have key := sr2lakat2_chain (lim := lim) (P := P) (d := d) (by omega) hsw0
    (sr2lakat2GaSt ixDs ixPs) (sr2lakat2GaTs nC WR WS nT BD)
    (frame (sr2lakat2GaArgs H PB REL TR SD SN CR CJ RC RI PC PI PV PJ SB nC WR WS OT FT
      OS FS nT)) 28 7
    (sr2lakat2GaInv μ0 H PB RC RI PC PI PV PJ SB nC WR WS nT OT FT OS FS gRel gTR gSD gSN cR cJ)
    (fun j hj => by interval_cases j <;> simp [sr2lakat2GaSt])
    (fun j hj μ hI => ?_) 7 0 _ μ0 rfl (fun i hi => rfl)
    (fun j hj i hi => by interval_cases j <;> simp [sr2lakat2GaSt] at hi <;> omega)
    (sr2lakat2_ga_init μ0 H PB RC RI PC PI PV PJ SB nC WR WS nT OT FT OS FS gRel gTR gSD gSN cR cJ)
  · refine key.mono le_rfl fun σ ⟨h0, hI⟩ => ?_
    obtain ⟨hF, t1, t2, t3, t4, t5, t6, t7⟩ := hI
    exact ⟨h0, t1 (by omega), t2 (by omega), t3 (by omega), t4 (by omega), t5 (by omega),
      t6 (by omega), t7 (by omega), by simpa [sr2lakat2GaA] using hF⟩
  interval_cases j
  · -- RC
    obtain ⟨hF, t1, t2, t3, t4, t5, t6, t7⟩ := hI
    simp only [sr2lakat2GaA] at hF
    have hst := sr2lakat2_ds_stage (lim := lim) (P := P) (ps := ixDs) (p := pDs) (d := d + 1)
      (q := qDs) (iDiv := iDiv) (iPow := iPow) (iLog := iLog) hxD hpD hqD hdiv hpow hlog
      (μ := μ) (A := RC) (n := nC) (H := H) (PB := PB) (W1 := WR) (A1 := REL) (A2 := REL)
      (Pp := OT) (Qq := FT) (fl := 0) (B := BD) gRel gRel (by omega) (by omega) (by omega)
      (by omega) (fun c hc r hr => ?_) ⟨by omega, by omega, by omega⟩
      (fun h => absurd h (by omega)) (by omega) hsp1
      (le_trans (by exact_mod_cast (show lim.space + 16 * (BD + nC * WR + WR + 8) ≤
        lim.space + 16 * (BD + (nC * WR + nC * WS) + (WR + WS) + 8) by omega)) hWD) hsw (by omega)
    · refine hst.mono le_rfl fun r μ' ⟨h0, htab, hh, hf⟩ => ⟨h0, ?_⟩
      have hfr : ∀ x < PB, (x < H ∨ H + 41 ≤ x) → (x < RC ∨ RI ≤ x) → μ' x = μ0 x :=
        fun x hx h1 h2 => sr2lakat2_inv_step (K := 6) (Aj := RC) (Aj1 := RC + nC * WR) (by omega)
          hHRC (by omega) (by omega) hF hf x hx h1 (by omega)
      refine ⟨by simpa [sr2lakat2GaA] using hfr, fun _ => htab, fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · have h3 := sr2lakat2_idx hc hr
      obtain ⟨a, b⟩ := hREL c hc r hr
      exact ⟨by rw [hF _ (by omega) (Or.inl (by omega)) (Or.inl (by omega)), a], b⟩
  · -- step 1
    obtain ⟨hF, t1, t2, t3, t4, t5, t6, t7⟩ := hI
    simp only [sr2lakat2GaA] at hF
    have hst := sr2lakat2_ds_stage (lim := lim) (P := P) (ps := ixDs) (p := pDs) (d := d + 1)
      (q := qDs) (iDiv := iDiv) (iPow := iPow) (iLog := iLog) hxD hpD hqD hdiv hpow hlog
      (μ := μ) (A := RI) (n := nC) (H := H) (PB := PB) (W1 := WR) (A1 := TR) (A2 := TR)
      (Pp := OT) (Qq := FT) (fl := 1) (B := BD) gTR gTR (by omega) (by omega) (by omega)
      (by omega) (fun c hc r hr => ?_) ⟨by omega, by omega, by omega⟩
      (fun h => absurd h (by omega)) (by omega) hsp1
      (le_trans (by exact_mod_cast (show lim.space + 16 * (BD + nC * WR + WR + 8) ≤
        lim.space + 16 * (BD + (nC * WR + nC * WS) + (WR + WS) + 8) by omega)) hWD) hsw (by omega)
    · refine hst.mono le_rfl fun r μ' ⟨h0, htab, hh, hf⟩ => ⟨h0, ?_⟩
      have hfr : ∀ x < PB, (x < H ∨ H + 41 ≤ x) → (x < RC ∨ PC ≤ x) → μ' x = μ0 x :=
        fun x hx h1 h2 => sr2lakat2_inv_step (K := 6) (Aj := RI) (Aj1 := RI + nC * WR) (by omega)
          hHRC (by omega) (by omega) hF hf x hx h1 (by omega)
      refine ⟨by simpa [sr2lakat2GaA] using hfr, fun h => sr2lakat2_xf (K := 6) hf (t1 (by omega)) (by omega) (by omega) (by omega), fun _ => htab, fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · have h3 := sr2lakat2_idx hc hr
      obtain ⟨a, b⟩ := hTR c hc r hr
      exact ⟨by rw [hF _ (by omega) (Or.inr (by omega)) (Or.inl (by omega)), a], b⟩
  · -- step 2
    obtain ⟨hF, t1, t2, t3, t4, t5, t6, t7⟩ := hI
    simp only [sr2lakat2GaA] at hF
    have hst := sr2lakat2_ds_stage (lim := lim) (P := P) (ps := ixDs) (p := pDs) (d := d + 1)
      (q := qDs) (iDiv := iDiv) (iPow := iPow) (iLog := iLog) hxD hpD hqD hdiv hpow hlog
      (μ := μ) (A := PC) (n := nC) (H := H) (PB := PB) (W1 := WS) (A1 := SD) (A2 := SD)
      (Pp := OS) (Qq := FS) (fl := 2) (B := BD) gSD gSD (by omega) (by omega) (by omega)
      (by omega) (fun c hc r hr => ?_) ⟨by omega, by omega, by omega⟩
      (fun h => absurd h (by omega)) (by omega) hsp1
      (le_trans (by exact_mod_cast (show lim.space + 16 * (BD + nC * WS + WS + 8) ≤
        lim.space + 16 * (BD + (nC * WR + nC * WS) + (WR + WS) + 8) by omega)) hWD) hsw (by omega)
    · refine hst.mono le_rfl fun r μ' ⟨h0, htab, hh, hf⟩ => ⟨h0, ?_⟩
      have hfr : ∀ x < PB, (x < H ∨ H + 41 ≤ x) → (x < RC ∨ PI ≤ x) → μ' x = μ0 x :=
        fun x hx h1 h2 => sr2lakat2_inv_step (K := 6) (Aj := PC) (Aj1 := PC + nC * WS) (by omega)
          hHRC (by omega) (by omega) hF hf x hx h1 (by omega)
      refine ⟨by simpa [sr2lakat2GaA] using hfr, fun h => sr2lakat2_xf (K := 6) hf (t1 (by omega)) (by omega) (by omega) (by omega), fun h => sr2lakat2_xf (K := 6) hf (t2 (by omega)) (by omega) (by omega) (by omega), fun _ => htab, fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · have h3 := sr2lakat2_idx hc hr
      obtain ⟨a, b⟩ := hSD c hc r hr
      exact ⟨by rw [hF _ (by omega) (Or.inr (by omega)) (Or.inl (by omega)), a], b⟩
  · -- step 3
    obtain ⟨hF, t1, t2, t3, t4, t5, t6, t7⟩ := hI
    simp only [sr2lakat2GaA] at hF
    have hst := sr2lakat2_ds_stage (lim := lim) (P := P) (ps := ixDs) (p := pDs) (d := d + 1)
      (q := qDs) (iDiv := iDiv) (iPow := iPow) (iLog := iLog) hxD hpD hqD hdiv hpow hlog
      (μ := μ) (A := PI) (n := nC) (H := H) (PB := PB) (W1 := WS) (A1 := SD) (A2 := SN)
      (Pp := OS) (Qq := FS) (fl := 3) (B := BD) gSD gSN (by omega) (by omega) (by omega)
      (by omega) (fun c hc r hr => ?_) ⟨by omega, by omega, by omega⟩
      (fun _ => ⟨fun c hc r hr => ?_, by omega, by omega, by omega⟩) (by omega) hsp1
      (le_trans (by exact_mod_cast (show lim.space + 16 * (BD + nC * WS + WS + 8) ≤
        lim.space + 16 * (BD + (nC * WR + nC * WS) + (WR + WS) + 8) by omega)) hWD) hsw (by omega)
    · refine hst.mono le_rfl fun r μ' ⟨h0, htab, hh, hf⟩ => ⟨h0, ?_⟩
      have hfr : ∀ x < PB, (x < H ∨ H + 41 ≤ x) → (x < RC ∨ PV ≤ x) → μ' x = μ0 x :=
        fun x hx h1 h2 => sr2lakat2_inv_step (K := 6) (Aj := PI) (Aj1 := PI + nC * WS) (by omega)
          hHRC (by omega) (by omega) hF hf x hx h1 (by omega)
      refine ⟨by simpa [sr2lakat2GaA] using hfr, fun h => sr2lakat2_xf (K := 6) hf (t1 (by omega)) (by omega) (by omega) (by omega), fun h => sr2lakat2_xf (K := 6) hf (t2 (by omega)) (by omega) (by omega) (by omega), fun h => sr2lakat2_xf (K := 6) hf (t3 (by omega)) (by omega) (by omega) (by omega), fun _ => htab, fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · have h3 := sr2lakat2_idx hc hr
      obtain ⟨a, b⟩ := hSD c hc r hr
      exact ⟨by rw [hF _ (by omega) (Or.inr (by omega)) (Or.inl (by omega)), a], b⟩
    · have h3 := sr2lakat2_idx hc hr
      obtain ⟨a, b⟩ := hSN c hc r hr
      exact ⟨by rw [hF _ (by omega) (Or.inr (by omega)) (Or.inl (by omega)), a], b⟩
  · -- step 4
    obtain ⟨hF, t1, t2, t3, t4, t5, t6, t7⟩ := hI
    simp only [sr2lakat2GaA] at hF
    have hst := sr2lakat2_ps_stage (lim := lim) (P := P) (ps := ixPs) (p := pPs) (d := d + 1)
      (q := qPs) (iDiv := iDiv) (iPow := iPow) (iLog := iLog) hxP hpP hqP hdiv hpow hlog
      (μ := μ) (A := PV) (nT := nT) (H := H) (PB := PB) (T1 := CR) (T2 := CR) (fl := 0)
      (B := BV) cR cR (by omega)
      ⟨fun j hj => by rw [hF _ (by omega) (Or.inr (by omega)) (Or.inl (by omega)), hCR j hj], by omega, by omega, by omega⟩
      (fun h => absurd rfl h) ⟨by omega, by omega⟩ ⟨hBV.1, fun j hj => ⟨hBV.2 j hj, fun h => absurd rfl h⟩⟩ (by omega) hsp2 hWV hsw (by omega)
    · refine hst.mono le_rfl fun r μ' ⟨h0, htab, hh, hf⟩ => ⟨h0, ?_⟩
      have hfr : ∀ x < PB, (x < H ∨ H + 41 ≤ x) → (x < RC ∨ PJ ≤ x) → μ' x = μ0 x :=
        fun x hx h1 h2 => sr2lakat2_inv_step (K := 4) (Aj := PV) (Aj1 := PV + (nT + 1)) (by omega)
          hHRC (by omega) (by omega) hF hf x hx h1 (by omega)
      refine ⟨by simpa [sr2lakat2GaA] using hfr, fun h => sr2lakat2_xf (K := 4) hf (t1 (by omega)) (by omega) (by omega) (by omega), fun h => sr2lakat2_xf (K := 4) hf (t2 (by omega)) (by omega) (by omega) (by omega), fun h => sr2lakat2_xf (K := 4) hf (t3 (by omega)) (by omega) (by omega) (by omega), fun h => sr2lakat2_xf (K := 4) hf (t4 (by omega)) (by omega) (by omega) (by omega), fun _ => htab, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  · -- step 5
    obtain ⟨hF, t1, t2, t3, t4, t5, t6, t7⟩ := hI
    simp only [sr2lakat2GaA] at hF
    have hst := sr2lakat2_ps_stage (lim := lim) (P := P) (ps := ixPs) (p := pPs) (d := d + 1)
      (q := qPs) (iDiv := iDiv) (iPow := iPow) (iLog := iLog) hxP hpP hqP hdiv hpow hlog
      (μ := μ) (A := PJ) (nT := nT) (H := H) (PB := PB) (T1 := CJ) (T2 := CJ) (fl := 0)
      (B := BJ) cJ cJ (by omega)
      ⟨fun j hj => by rw [hF _ (by omega) (Or.inr (by omega)) (Or.inl (by omega)), hCJ j hj], by omega, by omega, by omega⟩
      (fun h => absurd rfl h) ⟨by omega, by omega⟩ ⟨hBJ.1, fun j hj => ⟨hBJ.2 j hj, fun h => absurd rfl h⟩⟩ (by omega) hsp2 hWJ hsw (by omega)
    · refine hst.mono le_rfl fun r μ' ⟨h0, htab, hh, hf⟩ => ⟨h0, ?_⟩
      have hfr : ∀ x < PB, (x < H ∨ H + 41 ≤ x) → (x < RC ∨ SB ≤ x) → μ' x = μ0 x :=
        fun x hx h1 h2 => sr2lakat2_inv_step (K := 4) (Aj := PJ) (Aj1 := PJ + (nT + 1)) (by omega)
          hHRC (by omega) (by omega) hF hf x hx h1 (by omega)
      refine ⟨by simpa [sr2lakat2GaA] using hfr, fun h => sr2lakat2_xf (K := 4) hf (t1 (by omega)) (by omega) (by omega) (by omega), fun h => sr2lakat2_xf (K := 4) hf (t2 (by omega)) (by omega) (by omega) (by omega), fun h => sr2lakat2_xf (K := 4) hf (t3 (by omega)) (by omega) (by omega) (by omega), fun h => sr2lakat2_xf (K := 4) hf (t4 (by omega)) (by omega) (by omega) (by omega), fun h => sr2lakat2_xf (K := 4) hf (t5 (by omega)) (by omega) (by omega) (by omega), fun _ => htab, fun h => absurd h (by omega)⟩
  · -- step 6
    obtain ⟨hF, t1, t2, t3, t4, t5, t6, t7⟩ := hI
    simp only [sr2lakat2GaA] at hF
    have hst := sr2lakat2_ps_stage (lim := lim) (P := P) (ps := ixPs) (p := pPs) (d := d + 1)
      (q := qPs) (iDiv := iDiv) (iPow := iPow) (iLog := iLog) hxP hpP hqP hdiv hpow hlog
      (μ := μ) (A := SB) (nT := nT) (H := H) (PB := PB) (T1 := CR) (T2 := CJ) (fl := 1)
      (B := BS) cR cJ (by omega)
      ⟨fun j hj => by rw [hF _ (by omega) (Or.inr (by omega)) (Or.inl (by omega)), hCR j hj], by omega, by omega, by omega⟩
      (fun _ => ⟨fun j hj => by rw [hF _ (by omega) (Or.inr (by omega)) (Or.inl (by omega)), hCJ j hj], by omega, by omega, by omega⟩) ⟨by omega, by omega⟩ ⟨hBS.1, fun j hj => ⟨(hBS.2 j hj).1, fun _ => (hBS.2 j hj).2⟩⟩ (by omega) hsp2 hWS hsw (by omega)
    · refine hst.mono le_rfl fun r μ' ⟨h0, htab, hh, hf⟩ => ⟨h0, ?_⟩
      have hfr : ∀ x < PB, (x < H ∨ H + 41 ≤ x) → (x < RC ∨ (SB + (nT + 1)) ≤ x) → μ' x = μ0 x :=
        fun x hx h1 h2 => sr2lakat2_inv_step (K := 4) (Aj := SB) (Aj1 := SB + (nT + 1)) (by omega)
          hHRC (by omega) (by omega) hF hf x hx h1 (by omega)
      refine ⟨by simpa [sr2lakat2GaA] using hfr, fun h => sr2lakat2_xf (K := 4) hf (t1 (by omega)) (by omega) (by omega) (by omega), fun h => sr2lakat2_xf (K := 4) hf (t2 (by omega)) (by omega) (by omega) (by omega), fun h => sr2lakat2_xf (K := 4) hf (t3 (by omega)) (by omega) (by omega) (by omega), fun h => sr2lakat2_xf (K := 4) hf (t4 (by omega)) (by omega) (by omega) (by omega), fun h => sr2lakat2_xf (K := 4) hf (t5 (by omega)) (by omega) (by omega) (by omega), fun h => sr2lakat2_xf (K := 4) hf (t6 (by omega)) (by omega) (by omega) (by omega), fun _ => htab⟩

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
# W16(a) affine kind RAM, wTups: the math of the JOFA table (`ModSr2LayAffineKindRamTuJoM`)

Prefix `sr2lake3v`. The JOFA expression computes, for tuple `τ` and name offset `j`, the donor pool
`a' = sr2lake3vJoX` and the slot `sr2lake3vJoSl`, then `a' < nP ? INV[slot·nP + a'] − 1 : 0`.
* **`sr2lake3v_joX_pool`**: `a'` is `sr2lagPoolOf` of the labelling;
* **`sr2lake3v_jof_eq`**: the stored value is `(lab.jOf τ j).val` (with `j₀ = 0`);
* `sr2lake3v_joSl_le`: `slot ≤ numJ / nP` for `j < cJ τ`; `sr2lake3v_invM_le`: `INV ≤ numJ`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Lay

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- The pool crossing flag table entry. -/
def sr2lake3vPC (c k : ℕ) : ℕ := (sr2lake3SC φ (sr2lagTbOf lay c) k).toNat

/-- The non-crossing count of code `c`. -/
def sr2lake3vJoN (c : ℕ) : ℕ := ∑ k ∈ range (lay.FS + lay.OS), (1 - sr2lake3vPC φ c k)

/-- The invariant-block modulus `2^US · NOvS`. -/
def sr2lake3vJoMd (lay : Sr2lakLay) (nP : ℕ) : ℕ := 2 ^ lay.US * (nP / lay.srcW + 1)

/-- The code divisor of `lsD`. -/
def sr2lake3vJoK1 (lay : Sr2lakLay) : ℕ :=
  17 ^ lay.dZ * 17 ^ lay.dX * lay.labT * lay.labS * lay.labT

/-- The pool the JOFA expression assembles. -/
def sr2lake3vJoX (nP τ j : ℕ) : ℕ :=
  sr2lake3vX lay.US (lay.FS + lay.OS)
    (j / 2 ^ sr2lake3vJoN φ (sr2lake3CodeOf φ τ) % sr2lake3vJoMd lay nP / (nP / lay.srcW + 1))
    (sr2lake3vSS (sr2lake3vPC φ (sr2lake3CodeOf φ τ))
      (sr2lake3SI φ (sr2lagTbOf lay (sr2lake3CodeOf φ τ))) (lay.FS + lay.OS)
      (j % 2 ^ sr2lake3vJoN φ (sr2lake3CodeOf φ τ)) (τ - sr2lake4Toff φ (sr2lake3CodeOf φ τ)))
    (j / 2 ^ sr2lake3vJoN φ (sr2lake3CodeOf φ τ) % sr2lake3vJoMd lay nP % (nP / lay.srcW + 1))
    lay.labS (sr2lake3CodeOf φ τ / sr2lake3vJoK1 lay % lay.labS)

/-- The slot the JOFA expression computes. -/
def sr2lake3vJoSl (nP τ j : ℕ) : ℕ :=
  j / 2 ^ sr2lake3vJoN φ (sr2lake3CodeOf φ τ) / sr2lake3vJoMd lay nP

theorem sr2lake3v_ss_bitsS (τb : Sr2lagTb) (z nc : ℕ) :
    sr2lake3vSS (fun k => (sr2lake3SC φ τb k).toNat) (sr2lake3SI φ τb) (lay.OS + lay.FS) nc z =
      sr2lagBits (lay.OS + lay.FS) (sr2lake3SB φ τb z nc) := by
  unfold sr2lake3vSS sr2lagBits sr2lake3SB
  refine sum_congr rfl fun k _ => ?_
  cases h : sr2lake3SC φ τb k <;> simp [h] <;>
    cases h' : Nat.testBit _ _ <;> simp

theorem sr2lake3v_joN_eq (c : ℕ) :
    sr2lake3vJoN φ c =
      (sr2lagNcF φ (sr2lagTbOf lay c)).length + (sr2lagNcO φ (sr2lagTbOf lay c)).length := by
  unfold sr2lake3vJoN sr2lake3vPC
  rw [Nat.add_comm lay.FS lay.OS]; exact sr2lake3_nc_count φ _

theorem sr2lake3v_lsD (c : ℕ) (hc : c < sr2lagNTb lay) :
    c / sr2lake3vJoK1 lay % lay.labS = (sr2lagTbOf lay c).lsD := by
  show _ = c / 17 ^ lay.dZ / 17 ^ lay.dX / lay.labT / lay.labS / lay.labT
  simp only [Nat.div_div_eq_div_mul]
  unfold sr2lake3vJoK1
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (by
    have : 0 < lay.labT := by unfold Sr2lakLay.labT; positivity
    have : 0 < lay.labS := by unfold Sr2lakLay.labS; positivity
    positivity)]
  unfold sr2lagNTb at hc
  calc c < lay.labS * lay.labT * lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ := hc
    _ = lay.labS * (17 ^ lay.dZ * 17 ^ lay.dX * lay.labT * lay.labS * lay.labT) := by ring

set_option maxHeartbeats 1000000 in
/-- **The JOFA pool is the donor pool.** -/
theorem sr2lake3v_joX_pool (nP : ℕ) {τ j : ℕ} (hτ : τ < sr2lake4Toff φ (sr2lagNTb lay)) :
    sr2lake3vJoX φ nP τ j = sr2lagPoolOf φ (sr2lagTbAt φ τ) (sr2lagZAt φ τ)
      (j / 2 ^ ((sr2lagNcF φ (sr2lagTbAt φ τ)).length + (sr2lagNcO φ (sr2lagTbAt φ τ)).length) %
        (2 ^ lay.US * sr2lagNOvS lay nP) / sr2lagNOvS lay nP)
      (j / 2 ^ ((sr2lagNcF φ (sr2lagTbAt φ τ)).length + (sr2lagNcO φ (sr2lagTbAt φ τ)).length) %
        (2 ^ lay.US * sr2lagNOvS lay nP) % sr2lagNOvS lay nP)
      (j % 2 ^ ((sr2lagNcF φ (sr2lagTbAt φ τ)).length + (sr2lagNcO φ (sr2lagTbAt φ τ)).length)) := by
  have hc := sr2lake3_codeOf_lt φ hτ
  unfold sr2lake3vJoX
  rw [sr2lake3_tbAt φ hτ, sr2lake3_zAt φ hτ]
  generalize sr2lake3CodeOf φ τ = c at *
  rw [sr2lake3v_joN_eq, sr2lake3v_lsD (lay := lay) c hc]
  generalize (sr2lagNcF φ (sr2lagTbOf lay c)).length + (sr2lagNcO φ (sr2lagTbOf lay c)).length =
    nN
  unfold sr2lagNOvS sr2lake3vJoMd
  rw [sr2lake3_poolOf, Nat.add_comm lay.FS lay.OS]
  unfold sr2lake3vPC
  rw [sr2lake3v_ss_bitsS]
  unfold sr2lake3vX
  rw [Nat.add_assoc lay.US lay.OS lay.FS]
  ring

theorem sr2lake3v_joSl_eq (nP : ℕ) {τ j : ℕ} (hτ : τ < sr2lake4Toff φ (sr2lagNTb lay)) :
    sr2lake3vJoSl φ nP τ j =
      j / 2 ^ ((sr2lagNcF φ (sr2lagTbAt φ τ)).length + (sr2lagNcO φ (sr2lagTbAt φ τ)).length) /
        (2 ^ lay.US * sr2lagNOvS lay nP) := by
  unfold sr2lake3vJoSl
  rw [sr2lake3_tbAt φ hτ, sr2lake3v_joN_eq]; rfl

theorem sr2lake3v_joSl_le {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v₀ : Fin numR)
    (j₀ : Fin numJ) {τ j : ℕ} (hτ : τ < sr2lake4Toff φ (sr2lagNTb lay))
    (hj : j < (sr2lagLab φ π v₀ j₀).cJ τ) : sr2lake3vJoSl φ nP τ j ≤ numJ / nP := by
  rw [sr2lake3v_joSl_eq φ nP hτ]
  have hj' : j < (numJ / nP + 1) * (2 ^ lay.US * sr2lagNOvS lay nP) *
      2 ^ ((sr2lagNcF φ (sr2lagTbAt φ τ)).length + (sr2lagNcO φ (sr2lagTbAt φ τ)).length) := hj
  generalize (sr2lagNcF φ (sr2lagTbAt φ τ)).length + (sr2lagNcO φ (sr2lagTbAt φ τ)).length =
    nN at hj' ⊢
  have h1 : j / 2 ^ nN < (numJ / nP + 1) * (2 ^ lay.US * sr2lagNOvS lay nP) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).2 hj'
  have h2 : j / 2 ^ nN / (2 ^ lay.US * sr2lagNOvS lay nP) < numJ / nP + 1 :=
    (Nat.div_lt_iff_lt_mul (by unfold sr2lagNOvS; positivity)).2 h1
  omega

end Lay

theorem sr2lake3v_invM_le {numJ nP : ℕ} (π : Fin numJ → Fin nP) (s a : ℕ) :
    sr2lake3InvM π numJ s a ≤ numJ := by
  unfold sr2lake3InvM
  cases h : (List.range numJ).find? (sr2lake3Q π s a) with
  | none => simp
  | some j =>
    have := List.mem_range.mp (List.mem_of_find?_eq_some h)
    simp; omega

/-- **The JOFA value.** -/
theorem sr2lake3v_jof_eq {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP : ℕ}
    (π : Fin numJ → Fin nP) (v₀ : Fin numR) (j₀ : Fin numJ) (hj₀ : j₀.val = 0) {τ j : ℕ}
    (hτ : τ < sr2lake4Toff φ (sr2lagNTb lay)) :
    (if sr2lake3vJoX φ nP τ j < nP then
        sr2lake3InvM π numJ (sr2lake3vJoSl φ nP τ j) (sr2lake3vJoX φ nP τ j) - 1 else 0) =
      ((sr2lagLab φ π v₀ j₀).jOf τ j).val := by
  have e : (sr2lagLab φ π v₀ j₀).jOf τ j = ((List.finRange numJ).find? fun j' =>
      decide ((π j').val = sr2lagPoolOf φ (sr2lagTbAt φ τ) (sr2lagZAt φ τ)
        (j / 2 ^ ((sr2lagNcF φ (sr2lagTbAt φ τ)).length + (sr2lagNcO φ (sr2lagTbAt φ τ)).length) %
          (2 ^ lay.US * sr2lagNOvS lay nP) / sr2lagNOvS lay nP)
        (j / 2 ^ ((sr2lagNcF φ (sr2lagTbAt φ τ)).length + (sr2lagNcO φ (sr2lagTbAt φ τ)).length) %
          (2 ^ lay.US * sr2lagNOvS lay nP) % sr2lagNOvS lay nP)
        (j % 2 ^ ((sr2lagNcF φ (sr2lagTbAt φ τ)).length + (sr2lagNcO φ (sr2lagTbAt φ τ)).length)) ∧
        j'.val / nP = j / 2 ^ ((sr2lagNcF φ (sr2lagTbAt φ τ)).length +
          (sr2lagNcO φ (sr2lagTbAt φ τ)).length) / (2 ^ lay.US * sr2lagNOvS lay nP))).getD j₀ := rfl
  rw [e, sr2lake3v_joX_pool φ nP hτ, sr2lake3v_joSl_eq φ nP hτ]
  generalize sr2lagPoolOf φ (sr2lagTbAt φ τ) (sr2lagZAt φ τ) _ _ _ = a
  have hj0 : j₀ = ⟨0, j₀.pos⟩ := Fin.ext hj₀
  split_ifs with ha
  · rw [hj0, sr2lake3_jOf_inv π _ a j₀.pos]
  · have hn : ((List.finRange numJ).find? fun j' =>
        decide ((π j').val = a ∧ j'.val / nP = j / 2 ^ ((sr2lagNcF φ (sr2lagTbAt φ τ)).length +
          (sr2lagNcO φ (sr2lagTbAt φ τ)).length) / (2 ^ lay.US * sr2lagNOvS lay nP))) = none := by
      rw [List.find?_eq_none]
      intro x _
      have := (π x).isLt
      simp only [decide_eq_true_eq, not_and]
      intro h; omega
    rw [hn]; simp [hj₀]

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
# W16(a) affine kind RAM, wTups: the JOFA fill (`ModSr2LayAffineKindRamTuJo`)

Prefix `sr2lake3v`. **`sr2lake3v_jo_meets`**: the call-fill loop `sr2lake3FillBody q` at `p` with the
expression procedure `sr2lake3XBody iDiv iPow iLog sr2lake3vJoE` at `q`, args `[JOFA, nJ, H, PB]`
(`nT = Toff NTb`, `nJ = PJ[nT] = Σ_{τ<nT} cJ τ`), header `sr2lake3vJoH lay nP numJ PJ nT TC TZ PC PI
INV` (14 words) at `H`, and the tables
* `PJ[t] = Σ_{t'<t} lab.cJ t'` (`t ≤ nT`), `TC[t] = CodeOf t`, `TZ[t] = t − Toff (CodeOf t)`,
* `PC[c·WS + k] = (SC_c k).toNat`, `PI[c·WS + k] = SI_c k` (`c < NTb`, `k < WS = FS + OS`, pool
  order `[OS | FS]`: the Ds readings `sr2lake3_ds_PC` / `_PI`),
* `INV[s·nP + a] = sr2lake3InvM π numJ s a` (`s ≤ numJ / nP`, `a < nP`; `sr2lake3v_inv_meets`),

all below `JOFA`, writes `JOFA[PJ τ + j] = (lab.jOf τ j).val` for `τ < nT`, `j < cJ τ`, where
`lab = sr2lagLab φ π v₀ j₀` with `j₀ = 0`. Word bound `sr2lake3vJoB … lim.space ≤ lim.word`
(additive), time `sr2lake3vJoRT`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE Light

/-- The JOFA final step: `x < nP ? INV[slot·nP + x] − 1 : 0`. -/
def sr2lake3vFinJ : Sr2lnkrexE :=
  lt (v 31) (v 15) (sub (ld (add (v 16) (add (mul (v 25) (v 15)) (v 31)))) (c 1)) (c 0)

/-- **The JOFA expression.** -/
def sr2lake3vJoE : Sr2lnkrexE := sr2lake3vGE sr2lake3vFinJ

/-- Its scratch depth. -/
def sr2lake3vJoD : ℕ := 3 + sr2lnkrexDep sr2lake3vJoE

section Defs

variable (lay : Sr2lakLay) (nP numJ : ℕ)

/-- The JOFA header. -/
def sr2lake3vJoH (PJ nT TC TZ PC PI INV : ℕ) : List ℕ :=
  [PJ, nT, TC, TZ, PC, PI, lay.FS + lay.OS, lay.US, nP / lay.srcW + 1, sr2lake3vJoMd lay nP,
    sr2lake3vJoK1 lay, lay.labS, nP, INV]

/-- Bound of the small header constants. -/
def sr2lake3vJoBv : ℕ :=
  sr2lake3vJoMd lay nP + (nP / lay.srcW + 1) + sr2lake3vJoK1 lay + lay.labS

/-- Bound of the assembled pool. -/
def sr2lake3vJoKx : ℕ :=
  sr2lake3vJoBv lay nP + 2 ^ lay.US * 2 ^ (lay.FS + lay.OS) +
    2 ^ (lay.US + (lay.FS + lay.OS)) *
      (sr2lake3vJoBv lay nP * sr2lake3vJoBv lay nP + sr2lake3vJoBv lay nP + 1)

/-- The bit-index bound. -/
def sr2lake3vJoBu : ℕ := lay.FT + lay.OT + (lay.FS + lay.OS) + 1

/-- Bound of all header constants. -/
def sr2lake3vJoBh (nT : ℕ) : ℕ :=
  nT + (lay.FS + lay.OS) + lay.US + sr2lake3vJoBv lay nP + nP + numJ

/-- **The word bound** (`S` the space). -/
def sr2lake3vJoB (nT nJ S : ℕ) : ℕ :=
  S + 32 * (sr2lake3vJoBh lay nP numJ nT + nT + nJ + sr2lagNTb lay * (lay.FS + lay.OS) +
    sr2lagNTb lay + 2 ^ (lay.FT + lay.OT) + 4 * sr2lake3vJoBv lay nP + sr2lake3vJoKx lay nP +
    2 * 2 ^ sr2lake3vJoBu lay + sr2lake3vJoBu lay + 8)

/-- The time of one round. -/
def sr2lake3vJoT (nT nJ : ℕ) : ℕ :=
  250 + sr2lake3vGBT (lay.FS + lay.OS) lay.US (sr2lake3vJoBu lay) +
    sr2lake3vGMT nJ (lay.FS + lay.OS) (sr2lake3vJoMd lay nP) (nP / lay.srcW + 1)
      (sr2lagNTb lay) (sr2lake3vJoK1 lay) lay.labS +
    sr2lake3vGAT nT (lay.FS + lay.OS)

/-- **The time of the JOFA fill.** -/
def sr2lake3vJoRT (nT nJ : ℕ) : ℕ := sr2lake3FillT nJ (sr2lake3vJoT lay nP nT nJ + 40)

end Defs

/-- The value of JOFA entry `g`. -/
def sr2lake3vJoVal {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (f : ℕ → ℕ) (nT g : ℕ) : ℕ :=
  if sr2lake3vJoX φ nP (Nat.findGreatest (fun c => sr2lake3vPS f c ≤ g) nT)
      (g - sr2lake3vPS f (Nat.findGreatest (fun c => sr2lake3vPS f c ≤ g) nT)) < nP then
    sr2lake3InvM π numJ
      (sr2lake3vJoSl φ nP (Nat.findGreatest (fun c => sr2lake3vPS f c ≤ g) nT)
        (g - sr2lake3vPS f (Nat.findGreatest (fun c => sr2lake3vPS f c ≤ g) nT)))
      (sr2lake3vJoX φ nP (Nat.findGreatest (fun c => sr2lake3vPS f c ≤ g) nT)
        (g - sr2lake3vPS f (Nat.findGreatest (fun c => sr2lake3vPS f c ≤ g) nT))) - 1
  else 0

theorem sr2lake3v_labS_pos (lay : Sr2lakLay) : 1 ≤ lay.labS := by
  have : 0 < lay.labS := by unfold Sr2lakLay.labS; positivity
  omega

theorem sr2lake3v_joK1_pos (lay : Sr2lakLay) : 1 ≤ sr2lake3vJoK1 lay := by
  have := sr2lake3v_labS_pos lay
  have := sr2lake3v_labT_pos lay
  unfold sr2lake3vJoK1
  exact Nat.one_le_iff_ne_zero.2 (by positivity)

set_option maxHeartbeats 4000000 in
/-- One round of the JOFA fill. -/
theorem sr2lake3v_jo_round {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP : ℕ}
    (π : Fin numJ → Fin nP) (v₀ : Fin numR) (j₀ : Fin numJ)
    {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {H PJ TC TZ PC PI INV g : ℕ}
    (hH : ∀ s < 14, ν (H + s) = ((sr2lake3vJoH lay nP PJ (sr2lake4Toff φ (sr2lagNTb lay)) TC TZ
      PC PI INV).getD s 0 : ℤ) ∧ H + s < PB)
    (hPS : PB ≤ S) (hadr : PJ ≤ PB ∧ TC ≤ PB ∧ TZ ≤ PB ∧ PC ≤ PB ∧ PI ≤ PB ∧ INV ≤ PB)
    (hPJ : ∀ t ≤ sr2lake4Toff φ (sr2lagNTb lay),
      ν (PJ + t) = (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ t : ℤ) ∧ PJ + t < PB)
    (hTC : ∀ t < sr2lake4Toff φ (sr2lagNTb lay), ν (TC + t) = (sr2lake3CodeOf φ t : ℤ) ∧
      TC + t < PB)
    (hTZ : ∀ t < sr2lake4Toff φ (sr2lagNTb lay),
      ν (TZ + t) = ((t - sr2lake4Toff φ (sr2lake3CodeOf φ t) : ℕ) : ℤ) ∧ TZ + t < PB)
    (hPC : ∀ c < sr2lagNTb lay, ∀ k < lay.FS + lay.OS,
      ν (PC + (c * (lay.FS + lay.OS) + k)) = (sr2lake3vPC φ c k : ℤ) ∧
        PC + (c * (lay.FS + lay.OS) + k) < PB)
    (hPI : ∀ c < sr2lagNTb lay, ∀ k < lay.FS + lay.OS,
      ν (PI + (c * (lay.FS + lay.OS) + k)) = (sr2lake3SI φ (sr2lagTbOf lay c) k : ℤ) ∧
        PI + (c * (lay.FS + lay.OS) + k) < PB)
    (hINV : ∀ s ≤ numJ / nP, ∀ a < nP,
      ν (INV + (s * nP + a)) = (sr2lake3InvM π numJ s a : ℤ) ∧ INV + (s * nP + a) < PB)
    (hg : g < sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay)))
    (hW : ((sr2lake3vJoB lay nP numJ (sr2lake4Toff φ (sr2lagNTb lay))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay))) S : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lake3vJoE [H, PB, g]
      (sr2lake3vJoVal φ π (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay)) g)
      (sr2lake3vJoT lay nP (sr2lake4Toff φ (sr2lagNTb lay))
        (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay)))) := by
  set f := (sr2lagLab φ π v₀ j₀).cJ with hf
  generalize hnT : sr2lake4Toff φ (sr2lagNTb lay) = nT at *
  generalize hnV : sr2lake3vPS f nT = nV at *
  obtain ⟨b1, b2, b3⟩ := sr2lake3v_bs_spec f (hnV ▸ hg)
  generalize hτ : Nat.findGreatest (fun c => sr2lake3vPS f c ≤ g) nT = τ at b1 b2 b3
  have hτT : τ < sr2lake4Toff φ (sr2lagNTb lay) := hnT ▸ b1
  have hsl := sr2lake3v_joSl_le φ (nP := nP) π v₀ j₀ hτT (j := g - sr2lake3vPS f τ) (by rw [← hf]; omega)
  have hcl := sr2lake3_codeOf_lt φ hτT
  generalize hce : sr2lake3CodeOf φ τ = c at hcl
  have hzl := sr2lake3v_z_lt φ hτT
  rw [hce] at hzl
  set WS := lay.FS + lay.OS with hWS
  have hcW : c * WS ≤ sr2lagNTb lay * WS := Nat.mul_le_mul_right _ hcl.le
  have hBu : 2 ^ (lay.FT + lay.OT) ≤ 2 ^ sr2lake3vJoBu lay :=
    Nat.pow_le_pow_right (by norm_num) (by unfold sr2lake3vJoBu; omega)
  have hpsn : ∀ t ≤ nT, sr2lake3vPS f t ≤ nV := fun t ht => hnV ▸ sr2lake3v_ps_mono f ht
  have hK1 := sr2lake3v_joK1_pos lay
  have hK2 := sr2lake3v_labS_pos lay
  have hval : sr2lake3vJoVal φ π f nT g =
      if sr2lake3vJoX φ nP τ (g - sr2lake3vPS f τ) < nP then
        sr2lake3InvM π numJ (sr2lake3vJoSl φ nP τ (g - sr2lake3vPS f τ))
          (sr2lake3vJoX φ nP τ (g - sr2lake3vPS f τ)) - 1 else 0 := by
    unfold sr2lake3vJoVal; rw [hτ]
  rw [hval]
  have hJo : sr2lake3vJoX φ nP τ (g - sr2lake3vPS f τ) = sr2lake3vX lay.US WS
      ((g - sr2lake3vPS f τ) / 2 ^ (∑ k ∈ range WS, (1 - sr2lake3vPC φ c k)) %
        sr2lake3vJoMd lay nP / (nP / lay.srcW + 1))
      (sr2lake3vSS (sr2lake3vPC φ c) (sr2lake3SI φ (sr2lagTbOf lay c)) WS
        ((g - sr2lake3vPS f τ) % 2 ^ (∑ k ∈ range WS, (1 - sr2lake3vPC φ c k)))
        (τ - sr2lake4Toff φ c))
      ((g - sr2lake3vPS f τ) / 2 ^ (∑ k ∈ range WS, (1 - sr2lake3vPC φ c k)) %
        sr2lake3vJoMd lay nP % (nP / lay.srcW + 1))
      lay.labS (c / sr2lake3vJoK1 lay % lay.labS) := by
    unfold sr2lake3vJoX sr2lake3vJoN; rw [hce]
  have hJs : sr2lake3vJoSl φ nP τ (g - sr2lake3vPS f τ) =
      (g - sr2lake3vPS f τ) / 2 ^ (∑ k ∈ range WS, (1 - sr2lake3vPC φ c k)) /
        sr2lake3vJoMd lay nP := by
    unfold sr2lake3vJoSl sr2lake3vJoN; rw [hce]
  rw [hJs] at hsl ⊢
  rw [hJo]
  have hbs : sr2lake3BsIt (sr2lake3vPS f) nT g (Nat.log2 nT + 1) (Nat.log2 nT + 1) = τ := by
    rw [sr2lake3v_bs_fg, hτ]
  have hBv : ∀ y, y ∈ [sr2lake3vJoMd lay nP, nP / lay.srcW + 1, sr2lake3vJoK1 lay, lay.labS] →
      y ≤ sr2lake3vJoBv lay nP := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    unfold sr2lake3vJoBv
    generalize sr2lake3vJoMd lay nP = a at hy ⊢
    generalize nP / lay.srcW + 1 = b at hy ⊢
    rcases hy with rfl | rfl | rfl | rfl <;> omega
  refine Sr2lnkrexG.mono (Sr2lnkrexG.sr2lake3v_gE (sr2lake3vPS f) (sr2lake3vPC φ c)
    (sr2lake3SI φ (sr2lagTbOf lay c)) (G := nV) (Bh := sr2lake3vJoBh lay nP numJ nT)
    (Bc := sr2lagNTb lay) (Bu := sr2lake3vJoBu lay) (Bv := sr2lake3vJoBv lay nP)
    (Kx := sr2lake3vJoKx lay nP) (fin := sr2lake3vFinJ) (tf := 250) (PX := PJ) (nT := nT)
    (TC := TC) (TZ := TZ) (FC := PC) (FI := PI) (Wd := WS) (U := lay.US)
    (NOv := nP / lay.srcW + 1) (M := sr2lake3vJoMd lay nP) (K1 := sr2lake3vJoK1 lay)
    (K2 := lay.labS) (X1 := nP) (X2 := INV)
    (fun s hs => ?_) hPS (fun t ht => ?_) (by omega) hbs rfl ?_ ?_ (fun k hk => ?_)
    (fun k hk => ?_) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)) (Nat.le_add_left 1 _) hK1 hK2
    (hBv _ (by simp)) (hBv _ (by simp)) (hBv _ (by simp)) (hBv _ (by simp)) hcl.le
    (lt_of_lt_of_le hzl hBu) (by unfold sr2lake3vJoBu; omega) le_rfl ?_ ?_) ?_
  · obtain ⟨h1, h2⟩ := hH s hs
    refine ⟨h1, h2, ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hadr
    refine sr2lake3v_getD_le (fun x hx => ?_) s
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    have hb1 := hBv _ (show sr2lake3vJoMd lay nP ∈ _ by simp)
    have hb2 := hBv _ (show nP / lay.srcW + 1 ∈ _ by simp)
    have hb3 := hBv _ (show sr2lake3vJoK1 lay ∈ _ by simp)
    have hb4 := hBv _ (show lay.labS ∈ _ by simp)
    unfold sr2lake3vJoBh
    generalize sr2lake3vJoMd lay nP = a at hx hb1
    generalize nP / lay.srcW + 1 = b at hx hb2
    generalize sr2lake3vJoK1 lay = e at hx hb3
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      <;> omega
  · obtain ⟨h1, h2⟩ := hPJ t ht
    exact ⟨h1, h2, hpsn t ht⟩
  · obtain ⟨h1, h2⟩ := hTC τ b1; rw [hce] at h1; exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := hTZ τ b1; rw [hce] at h1; exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := hPC c hcl k hk
    refine ⟨h1, h2, ?_⟩
    unfold sr2lake3vPC; generalize (sr2lake3SC φ (sr2lagTbOf lay c) k) = b; cases b <;> simp
  · obtain ⟨h1, h2⟩ := hPI c hcl k hk
    exact ⟨h1, h2, by
      have := sr2lake3v_SI_le φ (sr2lagTbOf lay c) k; unfold sr2lake3vJoBu; omega⟩
  · unfold sr2lake3vJoB at hW
    simp only [← hWS] at hW
    refine le_trans ?_ hW
    have : τ - sr2lake4Toff φ c ≤ 2 ^ (lay.FT + lay.OT) := hzl.le
    exact_mod_cast (show _ ≤ _ by omega)
  · intro hx
    have hBh : nP + numJ ≤ sr2lake3vJoBh lay nP numJ nT := by unfold sr2lake3vJoBh; omega
    have hWn : ∀ n : ℕ, n ≤ S + sr2lake3vJoBh lay nP numJ nT + 8 → (n : ℤ) ≤ W := fun n hn => by
      unfold sr2lake3vJoB at hW
      exact le_trans (by exact_mod_cast (show n ≤ _ by omega)) hW
    unfold sr2lake3vFinJ
    generalize hsle : (g - sr2lake3vPS f τ) / 2 ^ (∑ k ∈ range WS, (1 - sr2lake3vPC φ c k)) /
      sr2lake3vJoMd lay nP = sl at hsl ⊢
    generalize sr2lake3vX lay.US WS
        ((g - sr2lake3vPS f τ) / 2 ^ (∑ k ∈ range WS, (1 - sr2lake3vPC φ c k)) %
          sr2lake3vJoMd lay nP / (nP / lay.srcW + 1))
        (sr2lake3vSS (sr2lake3vPC φ c) (sr2lake3SI φ (sr2lagTbOf lay c)) WS
          ((g - sr2lake3vPS f τ) % 2 ^ (∑ k ∈ range WS, (1 - sr2lake3vPC φ c k)))
          (τ - sr2lake4Toff φ c))
        ((g - sr2lake3vPS f τ) / 2 ^ (∑ k ∈ range WS, (1 - sr2lake3vPC φ c k)) %
          sr2lake3vJoMd lay nP % (nP / lay.srcW + 1))
        lay.labS (c / sr2lake3vJoK1 lay % lay.labS) = xx at hx ⊢
    have hsW : (sl : ℤ) ≤ W := by
      have : sl ≤ numJ := le_trans hsl (Nat.div_le_self _ _)
      exact hWn sl (by omega)
    refine Sr2lnkrexG.mono (Sr2lnkrexG.lt (tp := 172) (tq := 10) (ta := 15) (tb := 15) ?_ ?_
      (fun hlt => ?_) (fun _ => ?_)) (by norm_num)
    · exact Sr2lnkrexG.vat (k := 31) (by simp) rfl hx
    · exact Sr2lnkrexG.vat (k := 15) (by simp) rfl (hWn nP (by omega))
    · obtain ⟨i1, i2⟩ := hINV sl hsl _ hlt
      have hsn : sl * nP ≤ numJ := le_trans (Nat.mul_le_mul_right _ hsl) (Nat.div_mul_le_self _ _)
      have hIv := sr2lake3v_invM_le π sl xx
      refine Sr2lnkrexG.mono (Sr2lnkrexG.sub (ta := 135) (tb := 10) (Sr2lnkrexG.ldv (ta := 120)
        (x := INV + (sl * nP + xx)) (Sr2lnkrexG.add (ta := 15) (tb := 85)
        (Sr2lnkrexG.vat (k := 16) (y := INV) (by simp) rfl (hWn INV (by omega)))
        (Sr2lnkrexG.add (ta := 50) (tb := 15) (Sr2lnkrexG.mul (ta := 15) (tb := 15)
          (Sr2lnkrexG.vat (k := 25) (y := sl) (by simp) rfl hsW)
          (Sr2lnkrexG.vat (k := 15) (y := nP) (by simp) rfl (hWn nP (by omega)))
          (hWn (sl * nP) (by omega)))
          (Sr2lnkrexG.vat (k := 31) (y := xx) (by simp) rfl hx) (hWn _ (by omega)))
        (hWn _ (by omega))) (by omega) (Or.inl i2) i1 (hWn _ (by omega)))
        (Sr2lnkrexG.c (n := 1) (hWn 1 (by omega)))) (by norm_num)
    · exact Sr2lnkrexG.c (le_trans (by norm_num) hx)
  · unfold sr2lake3vJoT
    simp only [← hWS]
    omega

/-- **The JOFA fill.** -/
theorem sr2lake3v_jo_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3vJoE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v₀ : Fin numR) (j₀ : Fin numJ)
    (hj₀ : j₀.val = 0) {μ : ℕ → ℤ} {H PJ TC TZ PC PI INV JOFA PB : ℕ}
    (hH : ∀ s < 14, μ (H + s) = ((sr2lake3vJoH lay nP PJ (sr2lake4Toff φ (sr2lagNTb lay)) TC TZ
      PC PI INV).getD s 0 : ℤ))
    (hPJ : ∀ t ≤ sr2lake4Toff φ (sr2lagNTb lay),
      μ (PJ + t) = (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ t : ℤ))
    (hTC : ∀ t < sr2lake4Toff φ (sr2lagNTb lay), μ (TC + t) = (sr2lake3CodeOf φ t : ℤ))
    (hTZ : ∀ t < sr2lake4Toff φ (sr2lagNTb lay),
      μ (TZ + t) = ((t - sr2lake4Toff φ (sr2lake3CodeOf φ t) : ℕ) : ℤ))
    (hPC : ∀ c < sr2lagNTb lay, ∀ k < lay.FS + lay.OS,
      μ (PC + (c * (lay.FS + lay.OS) + k)) = (sr2lake3vPC φ c k : ℤ))
    (hPI : ∀ c < sr2lagNTb lay, ∀ k < lay.FS + lay.OS,
      μ (PI + (c * (lay.FS + lay.OS) + k)) = (sr2lake3SI φ (sr2lagTbOf lay c) k : ℤ))
    (hINV : ∀ s ≤ numJ / nP, ∀ a < nP, μ (INV + (s * nP + a)) = (sr2lake3InvM π numJ s a : ℤ))
    (hlow : H + 14 ≤ JOFA ∧ PJ + sr2lake4Toff φ (sr2lagNTb lay) + 1 ≤ JOFA ∧
      TC + sr2lake4Toff φ (sr2lagNTb lay) ≤ JOFA ∧ TZ + sr2lake4Toff φ (sr2lagNTb lay) ≤ JOFA ∧
      PC + sr2lagNTb lay * (lay.FS + lay.OS) ≤ JOFA ∧ PI + sr2lagNTb lay * (lay.FS + lay.OS) ≤ JOFA ∧
      INV + (numJ / nP + 1) * nP ≤ JOFA)
    (hAP : JOFA + sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay)) ≤ PB)
    (hsp : PB + sr2lake3vJoD ≤ lim.space)
    (hW : ((sr2lake3vJoB lay nP numJ (sr2lake4Toff φ (sr2lagNTb lay))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay))) lim.space : ℕ) : ℤ)
        ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(JOFA : ℤ),
        ((sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay)) : ℕ) : ℤ),
        (H : ℤ), (PB : ℤ)] μ
      (sr2lake3vJoRT lay nP (sr2lake4Toff φ (sr2lagNTb lay))
        (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay))))
      fun r μ' => r = 0 ∧
        (∀ τ < sr2lake4Toff φ (sr2lagNTb lay), ∀ j < (sr2lagLab φ π v₀ j₀).cJ τ,
          μ' (JOFA + (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ τ + j)) =
            (((sr2lagLab φ π v₀ j₀).jOf τ j).val : ℤ)) ∧
        ∀ x < PB, (x < JOFA ∨ JOFA + sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ
          (sr2lake4Toff φ (sr2lagNTb lay)) ≤ x) → μ' x = μ x := by
  set f := (sr2lagLab φ π v₀ j₀).cJ with hf
  set nT := sr2lake4Toff φ (sr2lagNTb lay) with hnT
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := hlow
  have hm := sr2lake3FillX_meets (D := sr2lake3vJoD) (t := sr2lake3vJoT lay nP nT
    (sr2lake3vPS f nT)) hp hq hdiv hpow hlog (μ := μ) (A := JOFA) (n := sr2lake3vPS f nT)
    (H := H) (PB := PB) (sr2lake3vJoVal φ π f nT) hAP le_rfl hsp hsw hd
    (fun i hi μc h1 h2 => ?_)
  · refine hm.mono le_rfl fun r μ' ⟨r0, h2, h3⟩ => ⟨r0, fun τ hτ j hj => ?_, h3⟩
    have hlt : sr2lake3vPS f τ + j < sr2lake3vPS f nT := by
      have := sr2lake3v_ps_mono f (show τ + 1 ≤ nT by omega)
      rw [sr2lake3v_ps_succ] at this; omega
    rw [h2 _ hlt]
    unfold sr2lake3vJoVal
    rw [sr2lake3v_bs_at f hτ hj, Nat.add_sub_cancel_left]
    exact_mod_cast sr2lake3v_jof_eq φ π v₀ j₀ hj₀ hτ
  have hin : ∀ x < JOFA, sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc x = μ x := fun x hx => by
    rw [sr2lake3_edIn_lt (by omega), h2 x (by omega) (Or.inl hx)]
  have hcW : ∀ c < sr2lagNTb lay, ∀ k < lay.FS + lay.OS,
      c * (lay.FS + lay.OS) + k < sr2lagNTb lay * (lay.FS + lay.OS) := fun c hc k hk => by
    have : (c + 1) * (lay.FS + lay.OS) ≤ sr2lagNTb lay * (lay.FS + lay.OS) :=
      Nat.mul_le_mul_right _ hc
    rw [Nat.add_mul] at this; omega
  have hiv : ∀ s ≤ numJ / nP, ∀ a < nP, s * nP + a < (numJ / nP + 1) * nP := fun s hs a ha => by
    have : s * nP ≤ numJ / nP * nP := Nat.mul_le_mul_right _ hs
    rw [Nat.add_mul]; omega
  exact sr2lake3v_jo_round φ π v₀ j₀
    (fun s hs => ⟨by rw [hin _ (by omega)]; exact hH s hs, by omega⟩)
    (by omega) ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    (fun t ht => ⟨by rw [hin _ (by omega)]; exact hPJ t ht, by omega⟩)
    (fun t ht => ⟨by rw [hin _ (by omega)]; exact hTC t ht, by omega⟩)
    (fun t ht => ⟨by rw [hin _ (by omega)]; exact hTZ t ht, by omega⟩)
    (fun c hc k hk => ⟨by rw [hin _ (by have := hcW c hc k hk; omega)]; exact hPC c hc k hk,
      by have := hcW c hc k hk; omega⟩)
    (fun c hc k hk => ⟨by rw [hin _ (by have := hcW c hc k hk; omega)]; exact hPI c hc k hk,
      by have := hcW c hc k hk; omega⟩)
    (fun s hs a ha => ⟨by rw [hin _ (by have := hiv s hs a ha; omega)]; exact hINV s hs a ha,
      by have := hiv s hs a ha; omega⟩)
    hi hW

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


/-! JOFA stage (AT2b). -/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE Light

/-! ## 6. JOFA stage -/

set_option maxHeartbeats 8000000 in
/-- **The JOFA stage**: the 14-word header `sr2lake3vJoH`. -/
theorem sr2lakat2_jo_stage {lim : Limits} {P : Program} {ps p d q iDiv iPow iLog : ℕ}
    (hps : P[ps]? = some (sr2lake3sStBody p 14))
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3vJoE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v₀ : Fin numR) (j₀ : Fin numJ)
    (hj₀ : j₀.val = 0) {μ : ℕ → ℤ} {H PJ TC TZ PC PI INV JOFA PB : ℕ}
    (hHA : H + 14 ≤ JOFA)
    (hHd : H + 14 ≤ PJ ∧ H + 14 ≤ TC ∧ H + 14 ≤ TZ ∧ H + 14 ≤ PC ∧ H + 14 ≤ PI ∧ H + 14 ≤ INV)
    (hPJ : ∀ t ≤ sr2lake4Toff φ (sr2lagNTb lay),
      μ (PJ + t) = (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ t : ℤ))
    (hTC : ∀ t < sr2lake4Toff φ (sr2lagNTb lay), μ (TC + t) = (sr2lake3CodeOf φ t : ℤ))
    (hTZ : ∀ t < sr2lake4Toff φ (sr2lagNTb lay),
      μ (TZ + t) = ((t - sr2lake4Toff φ (sr2lake3CodeOf φ t) : ℕ) : ℤ))
    (hPC : ∀ c < sr2lagNTb lay, ∀ k < lay.FS + lay.OS,
      μ (PC + (c * (lay.FS + lay.OS) + k)) = (sr2lake3vPC φ c k : ℤ))
    (hPI : ∀ c < sr2lagNTb lay, ∀ k < lay.FS + lay.OS,
      μ (PI + (c * (lay.FS + lay.OS) + k)) = (sr2lake3SI φ (sr2lagTbOf lay c) k : ℤ))
    (hINV : ∀ s ≤ numJ / nP, ∀ a < nP, μ (INV + (s * nP + a)) = (sr2lake3InvM π numJ s a : ℤ))
    (hlow : PJ + sr2lake4Toff φ (sr2lagNTb lay) + 1 ≤ JOFA ∧
      TC + sr2lake4Toff φ (sr2lagNTb lay) ≤ JOFA ∧ TZ + sr2lake4Toff φ (sr2lagNTb lay) ≤ JOFA ∧
      PC + sr2lagNTb lay * (lay.FS + lay.OS) ≤ JOFA ∧ PI + sr2lagNTb lay * (lay.FS + lay.OS) ≤ JOFA ∧
      INV + (numJ / nP + 1) * nP ≤ JOFA)
    (hAP : JOFA + sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay)) ≤ PB)
    (hsp : PB + sr2lake3vJoD ≤ lim.space)
    (hW : ((sr2lake3vJoB lay nP numJ (sr2lake4Toff φ (sr2lagNTb lay))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay))) lim.space : ℕ) : ℤ)
        ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P ps d (sr2lake3sStArgs JOFA
        (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay))) H PB
        (sr2lake3vJoH lay nP PJ (sr2lake4Toff φ (sr2lagNTb lay)) TC TZ PC PI INV)) μ
      (sr2lake3vJoRT lay nP (sr2lake4Toff φ (sr2lagNTb lay))
        (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay))) + 10 * 14 + 20)
      (sr2lakat2StP H JOFA (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay)))
        PB (sr2lake3vJoH lay nP PJ (sr2lake4Toff φ (sr2lagNTb lay)) TC TZ PC PI INV)
        (fun m => ∀ τ < sr2lake4Toff φ (sr2lagNTb lay), ∀ j < (sr2lagLab φ π v₀ j₀).cJ τ,
          m (JOFA + (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ τ + j)) =
            (((sr2lagLab φ π v₀ j₀).jOf τ j).val : ℤ)) μ) := by
  have hl : (sr2lake3vJoH lay nP PJ (sr2lake4Toff φ (sr2lagNTb lay)) TC TZ PC PI INV).length = 14 :=
    rfl
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hHd
  refine sr2lakat2_stageP (by rw [hl]; exact hps) (by omega) hAP
    (by unfold sr2lake3vJoD at hsp; omega) hsw (by omega) fun μ1 h1 h2 => ?_
  rw [hl] at h1 h2
  exact (sr2lake3v_jo_meets (d := d + 1) hp hq hdiv hpow hlog φ π v₀ j₀ hj₀ (μ := μ1)
    (H := H) (PJ := PJ) (TC := TC) (TZ := TZ) (PC := PC) (PI := PI) (INV := INV) (JOFA := JOFA)
    (PB := PB) (fun s hs => h1 s hs)
    (fun t ht => by rw [h2 _ (by omega)]; exact hPJ t ht)
    (fun t ht => by rw [h2 _ (by omega)]; exact hTC t ht)
    (fun t ht => by rw [h2 _ (by omega)]; exact hTZ t ht)
    (fun c hc k hk => by rw [h2 _ (by omega)]; exact hPC c hc k hk)
    (fun c hc k hk => by rw [h2 _ (by omega)]; exact hPI c hc k hk)
    (fun s hs a ha => by rw [h2 _ (by omega)]; exact hINV s hs a ha)
    ⟨hHA, hlow⟩ hAP hsp hW hsw (by omega)).mono le_rfl fun r μ' h => h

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
# Affine wTups prep, group 2b (`ModSr2LayAffineKindRamTuAT2e`)

Prefix `sr2lakat2`. Agent AT2e.

Group 2b: INV (zero fill + scatter), ER, EN, E9 at consecutive addresses from `INV`
(`ER = INV + KI`, `KI = (numJ/nP+1)*nP`, `EN = ER + nE`, `E9 = EN + nE`, end `E9 + 9 nE`).
All earlier tables are inputs below `INV` (disjoint from the header `[H, H+41)`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE Light

/-- The descriptor value of code `c`, column `k`. -/
def sr2lakat2Dg (fl W1 P Q : ℕ) (g1 g2 : ℕ → ℕ → ℕ) (c k : ℕ) : ℕ :=
  sr2lake3DsV fl W1 (g1 c (sr2lake3Pm P Q k)) (g2 c (sr2lake3Pm P Q k))

theorem sr2lakat2_tabDs_idx (fl W1 P Q : ℕ) (g1 g2 : ℕ → ℕ → ℕ) {c k : ℕ} (hk : k < W1) :
    sr2lakat2TabDs fl W1 P Q g1 g2 (c * W1 + k) = (sr2lakat2Dg fl W1 P Q g1 g2 c k : ℤ) := by
  have h1 : (c * W1 + k) / W1 = c := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk]; simp
  have h2 : (c * W1 + k) % W1 = k := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hk
  unfold sr2lakat2TabDs sr2lakat2Dg
  rw [h1, h2]

theorem sr2lakat2_dg0_le (W1 P Q : ℕ) (g1 g2 : ℕ → ℕ → ℕ) (c k : ℕ) :
    sr2lakat2Dg 0 W1 P Q g1 g2 c k ≤ 1 := by
  unfold sr2lakat2Dg sr2lake3DsV; split_ifs <;> omega

theorem sr2lakat2_dg2_le (W1 P Q : ℕ) (g1 g2 : ℕ → ℕ → ℕ) (c k : ℕ) :
    sr2lakat2Dg 2 W1 P Q g1 g2 c k ≤ 1 := by
  unfold sr2lakat2Dg sr2lake3DsV; simp; omega

/-- The pool table value. -/
def sr2lakat2Pool {numJ nP : ℕ} (π : Fin numJ → Fin nP) (j : ℕ) : ℕ :=
  if h : j < numJ then (π ⟨j, h⟩).val else 0

/-- The ER table value of edge `i`. -/
def sr2lakat2ErV (ed : ℕ → ℕ → ℕ) (cc : ℕ → ℕ) (gRel gTR : ℕ → ℕ → ℕ)
    (WR OT FT UT tgtW numR i : ℕ) : ℕ :=
  sr2lake3RwV (sr2lakat2Dg 0 WR OT FT gRel gRel (cc (ed i 4)))
    (sr2lakat2Dg 1 WR OT FT gTR gTR (cc (ed i 4))) WR UT tgtW numR (ed i 2) 0




/-- The arguments of group 2b. -/
def sr2lakat2GbArgs (H PB INV KI ER EN E9 nE POOL numJ nP EDG TC RC RI PC PI WR UT tgtW numR WS US
    srcW SB CJ : ℕ) : List ℤ :=
  [(H : ℤ), PB, INV, KI, ER, EN, E9, nE, ((nE * 9 : ℕ) : ℤ), POOL, numJ, nP, EDG, 2, 1, TC, RC, RI,
    PC, PI, WR, UT, tgtW, numR, WS, US, srcW, SB, CJ, 0]


/-- The end of the written block after `j` steps. -/
def sr2lakat2GbA (INV KI EN E9 e : ℕ) : ℕ → ℕ
  | 0 => INV
  | 1 => INV + KI
  | 2 => INV + KI
  | 3 => EN
  | 4 => E9
  | _ => e

/-- A cell of an input table survives (frame) and satisfies the stage side conditions. -/
theorem sr2lakat2_gb_cell {μ μ0 : ℕ → ℤ} {H INV Aj PB A n K c : ℕ} {v : ℤ}
    (hF : ∀ x < PB, (x < H ∨ H + 41 ≤ x) → (x < INV ∨ Aj ≤ x) → μ x = μ0 x)
    (h0 : μ0 c = v) (hc : c < INV) (hcP : c < PB) (hIA : INV ≤ A) (hH : c < H ∨ H + 41 ≤ c)
    (hK : K ≤ 41) : μ c = v ∧ c < PB ∧ (c < A ∨ A + n ≤ c) ∧ (c < H ∨ H + K ≤ c) :=
  ⟨by rw [hF c hcP hH (Or.inl hc), h0], hcP, Or.inl (by omega), by omega⟩

theorem sr2lakat2_inv_sa {f : ℕ → ℤ} {g : ℕ → ℕ → ℤ} {INV numJ nP : ℕ}
    (h : ∀ i < (numJ / nP + 1) * nP, f (INV + i) = g (i / nP) (i % nP)) :
    ∀ s ≤ numJ / nP, ∀ a < nP, f (INV + (s * nP + a)) = g s a := fun s hs a ha => by
  have hlt : s * nP + a < (numJ / nP + 1) * nP := by
    have : (s + 1) * nP ≤ (numJ / nP + 1) * nP := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hp : 0 < nP := by omega
  have e1 : (s * nP + a) / nP = s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt ha]; simp
  have e2 : (s * nP + a) % nP = a := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt ha
  rw [h _ hlt, e1, e2]

theorem sr2lakat2_sa_flat {f : ℕ → ℤ} {g : ℕ → ℕ → ℤ} {INV numJ nP : ℕ}
    (h : ∀ s ≤ numJ / nP, ∀ a < nP, f (INV + (s * nP + a)) = g s a) :
    ∀ i < (numJ / nP + 1) * nP, f (INV + i) = g (i / nP) (i % nP) := fun i hi => by
  have hp : 0 < nP := by
    rcases Nat.eq_zero_or_pos nP with h0 | h0
    · subst h0; simp at hi
    · exact h0
  have h1 : i / nP < numJ / nP + 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)
  have := h (i / nP) (by omega) (i % nP) (Nat.mod_lt _ hp)
  rwa [Nat.div_add_mod' i nP] at this

/-- The semantic data of group 2b. -/
structure Sr2lakat2GbD where
  numJ : ℕ
  nP : ℕ
  π : Fin numJ → Fin nP
  ed : ℕ → ℕ → ℕ
  cc : ℕ → ℕ
  gRel : ℕ → ℕ → ℕ
  gTR : ℕ → ℕ → ℕ
  gSD : ℕ → ℕ → ℕ
  gSN : ℕ → ℕ → ℕ
  sb : ℕ → ℕ
  cj : ℕ → ℕ
  WR : ℕ
  OT : ℕ
  FT : ℕ
  UT : ℕ
  tgtW : ℕ
  numR : ℕ
  WS : ℕ
  OS : ℕ
  FS : ℕ
  US : ℕ
  srcW : ℕ

namespace Sr2lakat2GbD

/-- ER values. -/
def er (D : Sr2lakat2GbD) (i : ℕ) : ℕ :=
  sr2lakat2ErV D.ed D.cc D.gRel D.gTR D.WR D.OT D.FT D.UT D.tgtW D.numR i



end Sr2lakat2GbD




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
# Affine wTups prep, group 2c (`ModSr2LayAffineKindRamTuAT2f`)

Prefix `sr2lakat2`. Agent AT2e.

* `ModSr2LayAffineKindRamTuJo`: `sr2lake3v_jo_meets` fixed (was: elaboration order of `Sr2lnkrexG.lt`
  with `?_`-less terms; now explicit `ta tb tp tq` and `vat (k := ..) (y := ..)`); `AT2d`:
  `sr2lakat2_jo_stage`.
Body `sr2lakat2GbBody ixF ixI ixR ixN ix9`
  (5 calls: zero fill `sr2lkrtFillBody` at `ixF`, INV scatter stage, ER stage, EN stage, E9 stage).
  Args `sr2lakat2GbArgs H PB INV KI ER EN E9 nE POOL numJ nP EDG TC RC RI PC PI WR UT tgtW numR WS US
  srcW SB CJ` (30 locals, header cells `H..H+10` used, needs `H+41 <= INV`). Layout `KI =
  (numJ/nP+1)*nP`, `ER = INV+KI`, `EN = ER+nE`, `E9 = EN+nE`, end `E9+9nE <= PB`. Semantic data in
  `Sr2lakat2GbD` (π, ed, cc, gRel gTR gSD gSN, sb, cj, WR OT FT UT tgtW numR WS OS FS US srcW).
  All earlier tables are INPUTS at `mu0`, below `INV`, disjoint from `[H, H+41)`: RC RI PC PI as
  `sr2lakat2TabDs` (exactly the group-2a post), TC (`cc`), SB, CJ (`sb`, `cj`), EDG (`ed q t` at
  `EDG+1+5q+t`), POOL (`π j`). Post: result 0, INV flat (`μ'(INV+i) = InvM π numJ (i/nP) (i%nP)`,
  `sr2lakat2_inv_sa` converts to the `s,a` form), ER/EN (`D.er`, `D.en`), E9 (`D.e9`), frame `x<PB`
  outside `[H,H+41)` and `[INV, E9+9nE)` unchanged. Time `sr2lakat2Tot (GbSt ..) (GbTs ..) 0 5`.
* `AT2f` (this file): group 2c **`sr2lakat2_gc_meets`**. Body `sr2lakat2GcBody ixS ixT ixV ixJ`
  (4 calls SIG, TT, VOFA, JOFA). Args `sr2lakat2GcArgs H PB SIGA (nT*nb) TTA (8nT) VOFA nV JOFA nJ hs
  ht hv hj` where `hs ht hv hj` are the four header lists `sr2lake3tSgH CLS nb`,
  `sr2lake3tTtH CLS nb CR CJ VOFA PV JOFA PJ SIGA SB H`, `sr2lake3vVoH lay numR PV nT TC TZ RC RI`,
  `sr2lake3vJoH lay nP PJ nT TC TZ PC PI INV` (82 locals; header cells `H..H+40`; needs `H+41 <= SIGA`).
  `nT = sr2lake4Toff φ (sr2lagNTb lay)`, `nV = vPS lab.cR nT`, `nJ = vPS lab.cJ nT`; layout
  `TTA = SIGA+nT*nb`, `VOFA = TTA+8nT`, `JOFA = VOFA+nV` are HYPOTHESES (the caller computes
  `JOFA` as a local `VOFA + ld(PV+nT)`, using `PV[nT] = vPS cR nT` from group 2a). Inputs (all at
  `mu0`, below `SIGA`, `>= H+41` or below `H`): CLS table (`pop`, `sg`), CR CJ (`lab.cR/cJ`), PV PJ
  (`vPS lab.cR/cJ t`, `t <= nT`), SB, TC (`CodeOf`), TZ, RC RI (`sr2lake3vRC`, `sr2lake3TI`), PC PI
  (`sr2lake3vPC`, `sr2lake3SI`), INV in `s,a` form. Post: SIG, TT (`sr2lake3tTtV`), VOFA, JOFA nested
  tables, frame outside `[H,H+41)` and `[SIGA, JOFA+nJ)`.

2. The composition group 1 (`sr2lakat1_grp_meets`) -> load nT -> 2a (`sr2lakat2_ga_meets`) -> 2b -> 2c
   as ONE procedure. Recipe: a `sr2lakat2Seq`/`sr2lakat2_chain` of 4 calls whose argument vector is
   the CONCATENATION of the four groups' arg lists (steps take `List.range' off len`, so no manual
   index plumbing; `base` = concatenated list); the invariant is the frame fact plus the post of each
   finished group, and each group's input hypotheses are discharged from the earlier posts by `xf`-style
   frame transfers. The bridging value conversions are pure math (no memory): group-1 `CrF/CjF/TcF/TzF`
   -> `lab.cR/cJ`, `CodeOf`, `t - Toff (CodeOf t)` (`sr2lake3_labCR/_labCJ`), 2a `TabDs 0/1/2/3` ->
   `sr2lake3vRC/TI/vPC/SI` (`sr2lake3_ds_RC/PI/PC...`), `sr2lake3tPsV c c 0 = sr2lake3vPS c` (sum of
   `f j * 1`), flat INV -> `s,a` (`sr2lakat2_inv_sa`).
Pitfalls: (a) `Sr2lnkrexG` terms with `mono`: give all times `ta tb tp tq` explicitly, never rely on
unification of `(by omega)` side goals with metavariable-typed holes; (b) after `interval_cases j` the
invariant has `sr2lakat2GbA .. (2+1)`: `simp only [sr2lakat2GbA] at h2` before `omega`; (c) `omega`
does not see `[..].length`: restate `hf` with `H + 14` by `have hf' : .. := hf`; (d) 41-word TT header
passes as `List.range' 13 41` of the concatenated header list (defeq works).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE Light

theorem sr2lakat2_ps_succ (f : ℕ → ℕ) (t : ℕ) : sr2lake3vPS f (t + 1) = sr2lake3vPS f t + f t := by
  unfold sr2lake3vPS; rw [Finset.sum_range_succ]

/-- The steps of group 2c; locals `0 H, 1 PB, 2 SIGA, 3 nT·nb, 4 TTA, 5 8nT, 6 VOFA, 7 nV, 8 JOFA,
9 nJ`, then the SIG header (10..12), the TT header (13..53), the VOFA header (54..67), the JOFA
header (68..81); results in `82 + j`. -/
def sr2lakat2GcSt (ixS ixT ixV ixJ : ℕ) : ℕ → ℕ × List ℕ × ℕ
  | 0 => (ixS, [2, 3, 0, 1, 10, 11, 12], 82)
  | 1 => (ixT, [4, 5, 0, 1] ++ List.range' 13 41, 83)
  | 2 => (ixV, [6, 7, 0, 1] ++ List.range' 54 14, 84)
  | _ => (ixJ, [8, 9, 0, 1] ++ List.range' 68 14, 85)

/-- The body of group 2c. -/
def sr2lakat2GcBody (ixS ixT ixV ixJ : ℕ) : Stmt := sr2lakat2Seq (sr2lakat2GcSt ixS ixT ixV ixJ) 0 4

/-- The arguments of group 2c: scalars then the four header words lists. -/
def sr2lakat2GcArgs (H PB SIGA nTnb TTA nT8 VOFA nV JOFA nJ : ℕ) (hs ht hv hj : List ℕ) : List ℤ :=
  [(H : ℤ), PB, SIGA, nTnb, TTA, nT8, VOFA, nV, JOFA, nJ] ++ (hs ++ ht ++ hv ++ hj).map
    fun x : ℕ => (x : ℤ)

/-- The step times. -/
def sr2lakat2GcTs (nT nb Tv Tj : ℕ) : ℕ → ℕ
  | 0 => sr2lake3tSgT nT nb + 10 * 3 + 20
  | 1 => sr2lake3tTtT nT + 10 * 41 + 20
  | 2 => Tv + 10 * 14 + 20
  | _ => Tj + 10 * 14 + 20

/-- The end of the written block after `j` steps. -/
def sr2lakat2GcA (SIGA TTA VOFA JOFA e : ℕ) : ℕ → ℕ
  | 0 => SIGA
  | 1 => TTA
  | 2 => VOFA
  | 3 => JOFA
  | _ => e


theorem sr2lakat2_ps_lt (f : ℕ → ℕ) {τ nT ρ : ℕ} (hτ : τ < nT) (hρ : ρ < f τ) :
    sr2lake3vPS f τ + ρ < sr2lake3vPS f nT := by
  have h1 := sr2lakat2_ps_succ f τ
  have h2 : sr2lake3vPS f (τ + 1) ≤ sr2lake3vPS f nT := sr2lake3v_ps_mono f (by omega)
  omega

theorem sr2lakat2_cls_idx {τ nT r nb : ℕ} (hτ : τ < nT) (hr : r < nb) :
    (1 + nb) * τ + 1 + r < (1 + nb) * nT := by
  have : (1 + nb) * (τ + 1) ≤ (1 + nb) * nT := Nat.mul_le_mul_left _ hτ
  nlinarith

theorem sr2lakat2_sa_lt {s nP numJ a : ℕ} (hs : s ≤ numJ / nP) (ha : a < nP) :
    s * nP + a < (numJ / nP + 1) * nP := by
  have : (s + 1) * nP ≤ (numJ / nP + 1) * nP := Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem sr2lakat2_cls_idx0 {τ nT nb : ℕ} (hτ : τ < nT) : (1 + nb) * τ + 1 ≤ (1 + nb) * nT := by
  have : (1 + nb) * (τ + 1) ≤ (1 + nb) * nT := Nat.mul_le_mul_left _ hτ
  nlinarith

/-- The invariant of group 2c after `j` steps. -/
def sr2lakat2GcInv (μ0 : ℕ → ℤ) (H PB SIGA TTA VOFA JOFA nJ nT nb : ℕ)
    (pop sb cR cJ : ℕ → ℕ) (sg : ℕ → ℕ → ℕ) (vo jo : ℕ → ℕ → ℕ) (j : ℕ) (μ : ℕ → ℤ) : Prop :=
  (∀ x < PB, (x < H ∨ H + 41 ≤ x) →
    (x < SIGA ∨ sr2lakat2GcA SIGA TTA VOFA JOFA (JOFA + nJ) j ≤ x) → μ x = μ0 x) ∧
  (1 ≤ j → ∀ i < nT * nb, μ (SIGA + i) = (sg (i / nb) (i % nb) : ℤ)) ∧
  (2 ≤ j → ∀ i < 8 * nT, μ (TTA + i) = (sr2lake3tTtV nb VOFA JOFA SIGA pop cR cJ
    (sr2lake3vPS cR) (sr2lake3vPS cJ) sb (i % 8) (i / 8) : ℤ)) ∧
  (3 ≤ j → ∀ τ < nT, ∀ ρ < cR τ, μ (VOFA + (sr2lake3vPS cR τ + ρ)) = (vo τ ρ : ℤ)) ∧
  (4 ≤ j → ∀ τ < nT, ∀ ρ < cJ τ, μ (JOFA + (sr2lake3vPS cJ τ + ρ)) = (jo τ ρ : ℤ))

theorem sr2lakat2_gc_init (μ0 : ℕ → ℤ) (H PB SIGA TTA VOFA JOFA nJ nT nb : ℕ)
    (pop sb cR cJ : ℕ → ℕ) (sg : ℕ → ℕ → ℕ) (vo jo : ℕ → ℕ → ℕ) :
    sr2lakat2GcInv μ0 H PB SIGA TTA VOFA JOFA nJ nT nb pop sb cR cJ sg vo jo 0 μ0 :=
  ⟨fun _ _ _ _ => rfl, fun h => absurd h (by omega), fun h => absurd h (by omega),
    fun h => absurd h (by omega), fun h => absurd h (by omega)⟩

set_option maxHeartbeats 16000000 in
/-- **Group 2c**: SIG, TT, VOFA, JOFA as a chain of 4 calls. -/
theorem sr2lakat2_gc_meets {lim : Limits} {P : Program}
    {pg d ixS pS qS ixT pT qT ixV pV qV ixJ pJ qJ iDiv iPow iLog : ℕ}
    (hpg : P[pg]? = some (sr2lakat2GcBody ixS ixT ixV ixJ))
    (hxS : P[ixS]? = some (sr2lake3sStBody pS 3)) (hpS : P[pS]? = some (sr2lake3FillBody qS))
    (hqS : P[qS]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3CpE))
    (hxT : P[ixT]? = some (sr2lake3sStBody pT 41)) (hpT : P[pT]? = some (sr2lake3FillBody qT))
    (hqT : P[qT]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3IlE))
    (hxV : P[ixV]? = some (sr2lake3sStBody pV 14)) (hpV : P[pV]? = some (sr2lake3FillBody qV))
    (hqV : P[qV]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3vVoE))
    (hxJ : P[ixJ]? = some (sr2lake3sStBody pJ 14)) (hpJ : P[pJ]? = some (sr2lake3FillBody qJ))
    (hqJ : P[qJ]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3vJoE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v₀ : Fin numR) (j₀ : Fin numJ)
    (hj₀ : j₀.val = 0) (hv₀ : v₀.val = 0) {μ0 : ℕ → ℤ}
    {H PB SIGA TTA VOFA JOFA CLS CR CJ PV PJ SB TC TZ RC RI PC PI INV nb BT Bsg : ℕ}
    (pop sb : ℕ → ℕ) (sg : ℕ → ℕ → ℕ)
    (hTTa : TTA = SIGA + (sr2lake4Toff φ (sr2lagNTb lay)) * nb) (hVOa : VOFA = TTA + 8 * (sr2lake4Toff φ (sr2lagNTb lay))) (hJOa : JOFA = VOFA + (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lake4Toff φ (sr2lagNTb lay))))
    (hEnd : JOFA + (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay))) ≤ PB) (hHS : H + 41 ≤ SIGA)
    (hpop : ∀ τ < (sr2lake4Toff φ (sr2lagNTb lay)), μ0 (CLS + 1 + (1 + nb) * τ) = (pop τ : ℤ))
    (hsg : ∀ τ < (sr2lake4Toff φ (sr2lagNTb lay)), ∀ r < nb, μ0 (CLS + 1 + (1 + nb) * τ + 1 + r) = (sg τ r : ℤ))
    (hBsg : ∀ τ < (sr2lake4Toff φ (sr2lagNTb lay)), ∀ r < nb, sg τ r ≤ Bsg)
    (hCLSr : CLS + 1 + (1 + nb) * (sr2lake4Toff φ (sr2lagNTb lay)) ≤ SIGA ∧ (CLS + 1 + (1 + nb) * (sr2lake4Toff φ (sr2lagNTb lay)) ≤ H ∨ H + 41 ≤ CLS))
    (hCR : ∀ τ < (sr2lake4Toff φ (sr2lagNTb lay)), μ0 (CR + τ) = (((sr2lagLab φ π v₀ j₀).cR) τ : ℤ)) (hCRr : CR + (sr2lake4Toff φ (sr2lagNTb lay)) ≤ SIGA ∧ (CR + (sr2lake4Toff φ (sr2lagNTb lay)) ≤ H ∨ H + 41 ≤ CR))
    (hCJ : ∀ τ < (sr2lake4Toff φ (sr2lagNTb lay)), μ0 (CJ + τ) = (((sr2lagLab φ π v₀ j₀).cJ) τ : ℤ)) (hCJr : CJ + (sr2lake4Toff φ (sr2lagNTb lay)) ≤ SIGA ∧ (CJ + (sr2lake4Toff φ (sr2lagNTb lay)) ≤ H ∨ H + 41 ≤ CJ))
    (hSB : ∀ τ < (sr2lake4Toff φ (sr2lagNTb lay)), μ0 (SB + τ) = (sb τ : ℤ)) (hSBr : SB + (sr2lake4Toff φ (sr2lagNTb lay)) ≤ SIGA ∧ (SB + (sr2lake4Toff φ (sr2lagNTb lay)) ≤ H ∨ H + 41 ≤ SB))
    (hPV : ∀ t ≤ (sr2lake4Toff φ (sr2lagNTb lay)), μ0 (PV + t) = (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cR) t : ℤ)) (hPVr : H + 41 ≤ PV ∧ PV + (sr2lake4Toff φ (sr2lagNTb lay)) + 1 ≤ SIGA)
    (hPJ : ∀ t ≤ (sr2lake4Toff φ (sr2lagNTb lay)), μ0 (PJ + t) = (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cJ) t : ℤ)) (hPJr : H + 41 ≤ PJ ∧ PJ + (sr2lake4Toff φ (sr2lagNTb lay)) + 1 ≤ SIGA)
    (hTC : ∀ t < (sr2lake4Toff φ (sr2lagNTb lay)), μ0 (TC + t) = (sr2lake3CodeOf φ t : ℤ)) (hTCr : H + 41 ≤ TC ∧ TC + (sr2lake4Toff φ (sr2lagNTb lay)) ≤ SIGA)
    (hTZ : ∀ t < (sr2lake4Toff φ (sr2lagNTb lay)), μ0 (TZ + t) = ((t - sr2lake4Toff φ (sr2lake3CodeOf φ t) : ℕ) : ℤ))
    (hTZr : H + 41 ≤ TZ ∧ TZ + (sr2lake4Toff φ (sr2lagNTb lay)) ≤ SIGA)
    (hRC : ∀ c < sr2lagNTb lay, ∀ k < lay.FT + lay.OT,
      μ0 (RC + (c * (lay.FT + lay.OT) + k)) = (sr2lake3vRC φ c k : ℤ))
    (hRCr : H + 41 ≤ RC ∧ RC + sr2lagNTb lay * (lay.FT + lay.OT) ≤ SIGA)
    (hRI : ∀ c < sr2lagNTb lay, ∀ k < lay.FT + lay.OT,
      μ0 (RI + (c * (lay.FT + lay.OT) + k)) = (sr2lake3TI φ (sr2lagTbOf lay c) k : ℤ))
    (hRIr : H + 41 ≤ RI ∧ RI + sr2lagNTb lay * (lay.FT + lay.OT) ≤ SIGA)
    (hPC : ∀ c < sr2lagNTb lay, ∀ k < lay.FS + lay.OS,
      μ0 (PC + (c * (lay.FS + lay.OS) + k)) = (sr2lake3vPC φ c k : ℤ))
    (hPCr : H + 41 ≤ PC ∧ PC + sr2lagNTb lay * (lay.FS + lay.OS) ≤ SIGA)
    (hPI : ∀ c < sr2lagNTb lay, ∀ k < lay.FS + lay.OS,
      μ0 (PI + (c * (lay.FS + lay.OS) + k)) = (sr2lake3SI φ (sr2lagTbOf lay c) k : ℤ))
    (hPIr : H + 41 ≤ PI ∧ PI + sr2lagNTb lay * (lay.FS + lay.OS) ≤ SIGA)
    (hINV : ∀ s ≤ numJ / nP, ∀ a < nP, μ0 (INV + (s * nP + a)) = (sr2lake3InvM π numJ s a : ℤ))
    (hINVr : H + 41 ≤ INV ∧ INV + (numJ / nP + 1) * nP ≤ SIGA)
    (hBT : ∀ τ < (sr2lake4Toff φ (sr2lagNTb lay)), pop τ + ((sr2lagLab φ π v₀ j₀).cR) τ + ((sr2lagLab φ π v₀ j₀).cJ) τ + sb τ + sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cR) τ + sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cJ) τ +
      nb * τ + nb + 8 ≤ BT)
    (hspS : PB + sr2lake3tCpD ≤ lim.space) (hspT : PB + sr2lake3tIlD ≤ lim.space)
    (hspV : PB + sr2lake3vVoD ≤ lim.space) (hspJ : PB + sr2lake3vJoD ≤ lim.space)
    (hWS : ((lim.space + 16 * (Bsg + (sr2lake4Toff φ (sr2lagNTb lay)) * nb + nb + 2) : ℕ) : ℤ) ≤ lim.word)
    (hWT : ((lim.space + 16 * (BT + 8 * (sr2lake4Toff φ (sr2lagNTb lay)) + 10) : ℕ) : ℤ) ≤ lim.word)
    (hWV : ((sr2lake3vVoB lay numR (sr2lake4Toff φ (sr2lagNTb lay)) (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lake4Toff φ (sr2lagNTb lay))) lim.space : ℕ) : ℤ) ≤ lim.word)
    (hWJ : ((sr2lake3vJoB lay nP numJ (sr2lake4Toff φ (sr2lagNTb lay)) (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay))) lim.space : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth) :
    Meets lim P pg d (sr2lakat2GcArgs H PB SIGA ((sr2lake4Toff φ (sr2lagNTb lay)) * nb) TTA (8 * (sr2lake4Toff φ (sr2lagNTb lay))) VOFA (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lake4Toff φ (sr2lagNTb lay))) JOFA (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay)))
      (sr2lake3tSgH CLS nb) (sr2lake3tTtH CLS nb CR CJ VOFA PV JOFA PJ SIGA SB H)
      (sr2lake3vVoH lay numR PV (sr2lake4Toff φ (sr2lagNTb lay)) TC TZ RC RI) (sr2lake3vJoH lay nP PJ (sr2lake4Toff φ (sr2lagNTb lay)) TC TZ PC PI INV)) μ0
      (sr2lakat2Tot (sr2lakat2GcSt ixS ixT ixV ixJ)
        (sr2lakat2GcTs (sr2lake4Toff φ (sr2lagNTb lay)) nb (sr2lake3vVoRT lay numR (sr2lake4Toff φ (sr2lagNTb lay)) (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lake4Toff φ (sr2lagNTb lay)))) (sr2lake3vJoRT lay nP (sr2lake4Toff φ (sr2lagNTb lay)) (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay))))) 0 4)
      (fun r μ' => r = 0 ∧
        (∀ i < (sr2lake4Toff φ (sr2lagNTb lay)) * nb, μ' (SIGA + i) = (sg (i / nb) (i % nb) : ℤ)) ∧
        (∀ i < 8 * (sr2lake4Toff φ (sr2lagNTb lay)), μ' (TTA + i) = (sr2lake3tTtV nb VOFA JOFA SIGA pop ((sr2lagLab φ π v₀ j₀).cR) ((sr2lagLab φ π v₀ j₀).cJ)
          (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cR)) (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cJ)) sb (i % 8) (i / 8) : ℤ)) ∧
        (∀ τ < (sr2lake4Toff φ (sr2lagNTb lay)), ∀ ρ < ((sr2lagLab φ π v₀ j₀).cR) τ, μ' (VOFA + (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cR) τ + ρ)) = ((fun τ ρ => (((sr2lagLab φ π v₀ j₀).vOf τ ρ).val)) τ ρ : ℤ)) ∧
        (∀ τ < (sr2lake4Toff φ (sr2lagNTb lay)), ∀ ρ < ((sr2lagLab φ π v₀ j₀).cJ) τ, μ' (JOFA + (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cJ) τ + ρ)) = ((fun τ ρ => (((sr2lagLab φ π v₀ j₀).jOf τ ρ).val)) τ ρ : ℤ)) ∧
        ∀ x < PB, (x < H ∨ H + 41 ≤ x) → (x < SIGA ∨ JOFA + (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay))) ≤ x) → μ' x = μ0 x) := by
  have hsw0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hsw
  obtain ⟨hCLS1, hCLS2⟩ := hCLSr
  obtain ⟨hCR1, hCR2⟩ := hCRr
  obtain ⟨hCJ1, hCJ2⟩ := hCJr
  obtain ⟨hSB1, hSB2⟩ := hSBr
  obtain ⟨hPV1, hPV2⟩ := hPVr
  obtain ⟨hPJ1, hPJ2⟩ := hPJr
  obtain ⟨hTC1, hTC2⟩ := hTCr
  obtain ⟨hTZ1, hTZ2⟩ := hTZr
  obtain ⟨hRC1, hRC2⟩ := hRCr
  obtain ⟨hRI1, hRI2⟩ := hRIr
  obtain ⟨hPC1, hPC2⟩ := hPCr
  obtain ⟨hPI1, hPI2⟩ := hPIr
  obtain ⟨hIN1, hIN2⟩ := hINVr
  have hPBs : PB ≤ lim.space := by unfold sr2lake3tCpD at hspS; omega
  refine Meets.of_body hpg ?_
  unfold sr2lakat2GcBody
  have key := sr2lakat2_chain (lim := lim) (P := P) (d := d) (by omega) hsw0
    (sr2lakat2GcSt ixS ixT ixV ixJ)
    (sr2lakat2GcTs (sr2lake4Toff φ (sr2lagNTb lay)) nb (sr2lake3vVoRT lay numR (sr2lake4Toff φ (sr2lagNTb lay)) (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cR) (sr2lake4Toff φ (sr2lagNTb lay)))) (sr2lake3vJoRT lay nP (sr2lake4Toff φ (sr2lagNTb lay)) (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cJ) (sr2lake4Toff φ (sr2lagNTb lay)))))
    (frame (sr2lakat2GcArgs H PB SIGA ((sr2lake4Toff φ (sr2lagNTb lay)) * nb) TTA (8 * (sr2lake4Toff φ (sr2lagNTb lay))) VOFA (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cR) (sr2lake4Toff φ (sr2lagNTb lay))) JOFA (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cJ) (sr2lake4Toff φ (sr2lagNTb lay)))
      (sr2lake3tSgH CLS nb) (sr2lake3tTtH CLS nb CR CJ VOFA PV JOFA PJ SIGA SB H)
      (sr2lake3vVoH lay numR PV (sr2lake4Toff φ (sr2lagNTb lay)) TC TZ RC RI) (sr2lake3vJoH lay nP PJ (sr2lake4Toff φ (sr2lagNTb lay)) TC TZ PC PI INV)))
    82 4
    (sr2lakat2GcInv μ0 H PB SIGA TTA VOFA JOFA (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cJ) (sr2lake4Toff φ (sr2lagNTb lay))) (sr2lake4Toff φ (sr2lagNTb lay)) nb pop sb ((sr2lagLab φ π v₀ j₀).cR) ((sr2lagLab φ π v₀ j₀).cJ) sg (fun τ ρ => (((sr2lagLab φ π v₀ j₀).vOf τ ρ).val)) (fun τ ρ => (((sr2lagLab φ π v₀ j₀).jOf τ ρ).val)))
    (fun j hj => by interval_cases j <;> simp [sr2lakat2GcSt])
    (fun j hj μ hI => ?_) 4 0 _ μ0 rfl (fun i hi => rfl)
    (fun j hj i hi => by interval_cases j <;> simp [sr2lakat2GcSt] at hi <;> omega)
    (sr2lakat2_gc_init μ0 H PB SIGA TTA VOFA JOFA (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cJ) (sr2lake4Toff φ (sr2lagNTb lay))) (sr2lake4Toff φ (sr2lagNTb lay)) nb pop sb ((sr2lagLab φ π v₀ j₀).cR) ((sr2lagLab φ π v₀ j₀).cJ) sg (fun τ ρ => (((sr2lagLab φ π v₀ j₀).vOf τ ρ).val)) (fun τ ρ => (((sr2lagLab φ π v₀ j₀).jOf τ ρ).val)))
  · refine key.mono le_rfl fun σ ⟨h0, hI⟩ => ?_
    obtain ⟨hF, t1, t2, t3, t4⟩ := hI
    exact ⟨h0, t1 (by omega), t2 (by omega), t3 (by omega), t4 (by omega),
      by simpa [sr2lakat2GcA] using hF⟩
  interval_cases j
  · -- SIG
    obtain ⟨hF, -, -, -, -⟩ := hI
    simp only [sr2lakat2GcA] at hF
    have C : ∀ {c K n : ℕ} {v : ℤ}, μ0 c = v → c < SIGA → (c < H ∨ H + 41 ≤ c) → K ≤ 41 →
        μ c = v ∧ c < PB ∧ (c < SIGA ∨ SIGA + n ≤ c) ∧ (c < H ∨ H + K ≤ c) :=
      fun h0 hc hH hK => sr2lakat2_gb_cell hF h0 hc (by omega) (by omega) hH hK
    have hst := sr2lakat2_sig_stage (lim := lim) (P := P) (ps := ixS) (p := pS) (d := d + 1)
      (q := qS) (iDiv := iDiv) (iPow := iPow) (iLog := iLog) hxS hpS hqS hdiv hpow hlog
      (μ := μ) (A := SIGA) (nT := (sr2lake4Toff φ (sr2lagNTb lay))) (nb := nb) (H := H) (PB := PB) (CLS := CLS) (B := Bsg) sg
      (by omega) (fun τ hτ r hr => ?_) (by omega) hspS hWS hsw (by omega)
    · refine hst.mono le_rfl fun r μ' ⟨h0, htab, hh, hf⟩ => ⟨h0, ?_, fun _ => htab,
        fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      intro x hx h1 h2
      simp only [sr2lakat2GcA] at h2
      exact sr2lakat2_inv_step (K := 3) (Aj := SIGA) (Aj1 := TTA) (RC := SIGA) (by omega) hHS
        (by omega) (by omega) (fun x hx h1 h2 => hF x hx h1 h2)
        (fun x hx h1 h2 => hf x hx h1 (by omega)) x hx h1 (by omega)
    · have hi := sr2lakat2_cls_idx hτ hr
      obtain ⟨a1, a2, a3, a4⟩ := C (n := (sr2lake4Toff φ (sr2lagNTb lay)) * nb) (K := 3) (hsg τ hτ r hr) (by omega)
        (by omega) (by norm_num)
      exact ⟨a1, a2, a3, a4, hBsg τ hτ r hr⟩
  · -- TT
    obtain ⟨hF, t1, -, -, -⟩ := hI
    simp only [sr2lakat2GcA] at hF
    have C : ∀ {c K n : ℕ} {v : ℤ}, μ0 c = v → c < SIGA → (c < H ∨ H + 41 ≤ c) → K ≤ 41 →
        μ c = v ∧ c < PB ∧ (c < TTA ∨ TTA + n ≤ c) ∧ (c < H ∨ H + K ≤ c) :=
      fun h0 hc hH hK => sr2lakat2_gb_cell hF h0 hc (by omega) (by omega) hH hK
    have hst := sr2lakat2_tt_stage (lim := lim) (P := P) (ps := ixT) (p := pT) (d := d + 1)
      (q := qT) (iDiv := iDiv) (iPow := iPow) (iLog := iLog) hxT hpT hqT hdiv hpow hlog
      (μ := μ) (A := TTA) (nT := (sr2lake4Toff φ (sr2lagNTb lay))) (H := H) (PB := PB) (CLS := CLS) (nb := nb) (CR := CR)
      (CJ := CJ) (VOFA := VOFA) (PV := PV) (JOFA := JOFA) (PJ := PJ) (SIGA := SIGA) (SB := SB)
      (B := BT) pop ((sr2lagLab φ π v₀ j₀).cR) ((sr2lagLab φ π v₀ j₀).cJ) (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cR)) (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cJ)) sb (by omega)
      (fun τ hτ => by
        have := sr2lakat2_cls_idx0 (nb := nb) hτ
        exact C (hpop τ hτ) (by omega) (by omega) (by norm_num))
      ⟨fun τ hτ => by rw [hF (CR + τ) (by omega) (by omega) (Or.inl (by omega)), hCR τ hτ],
        by omega, Or.inl (by omega), by omega⟩
      ⟨fun τ hτ => by rw [hF (CJ + τ) (by omega) (by omega) (Or.inl (by omega)), hCJ τ hτ],
        by omega, Or.inl (by omega), by omega⟩
      ⟨fun τ hτ => by rw [hF (PV + τ) (by omega) (by omega) (Or.inl (by omega)), hPV τ hτ.le],
        by omega, Or.inl (by omega), by omega⟩
      ⟨fun τ hτ => by rw [hF (PJ + τ) (by omega) (by omega) (Or.inl (by omega)), hPJ τ hτ.le],
        by omega, Or.inl (by omega), by omega⟩
      ⟨fun τ hτ => by rw [hF (SB + τ) (by omega) (by omega) (Or.inl (by omega)), hSB τ hτ],
        by omega, Or.inl (by omega), by omega⟩
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega) hBT (by omega) hspT hWT hsw
      (by omega)
    refine hst.mono le_rfl fun r μ' ⟨h0, htab, hh, hf⟩ => ⟨h0, ?_, fun _ => ?_, fun _ => htab,
      fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · intro x hx h1 h2
      simp only [sr2lakat2GcA] at h2
      exact sr2lakat2_inv_step (K := 41) (Aj := TTA) (Aj1 := VOFA) (RC := SIGA) (by omega) hHS
        (by omega) (by omega) (fun x hx h1 h2 => hF x hx h1 (by omega))
        (fun x hx h1 h2 => hf x hx h1 (by omega)) x hx h1 (by omega)
    · exact sr2lakat2_xf (K := 41) hf (t1 (by omega)) (by omega) (by omega) (by omega)
  · -- VOFA
    obtain ⟨hF, t1, t2, -, -⟩ := hI
    simp only [sr2lakat2GcA] at hF
    have hst := sr2lakat2_vo_stage (lim := lim) (P := P) (ps := ixV) (p := pV) (d := d + 1)
      (q := qV) (iDiv := iDiv) (iPow := iPow) (iLog := iLog) hxV hpV hqV hdiv hpow hlog φ π v₀ j₀
      hv₀ (μ := μ) (H := H) (PV := PV) (TC := TC) (TZ := TZ) (RC := RC) (RI := RI) (VOFA := VOFA)
      (PB := PB) (by omega) ⟨by omega, by omega, by omega, by omega, by omega⟩
      (fun t ht => by
        rw [hF (PV + t) (by omega) (Or.inr (by omega)) (Or.inl (by omega))]; exact hPV t ht)
      (fun t ht => by
        rw [hF (TC + t) (by omega) (Or.inr (by omega)) (Or.inl (by omega))]; exact hTC t ht)
      (fun t ht => by
        rw [hF (TZ + t) (by omega) (Or.inr (by omega)) (Or.inl (by omega))]; exact hTZ t ht)
      (fun c hc k hk => by
        have := sr2lakat2_idx hc hk
        rw [hF (RC + (c * (lay.FT + lay.OT) + k)) (by omega) (Or.inr (by omega))
          (Or.inl (by omega))]; exact hRC c hc k hk)
      (fun c hc k hk => by
        have := sr2lakat2_idx hc hk
        rw [hF (RI + (c * (lay.FT + lay.OT) + k)) (by omega) (Or.inr (by omega))
          (Or.inl (by omega))]; exact hRI c hc k hk)
      ⟨by omega, by omega, by omega, by omega, by omega⟩ (by omega) hspV hWV hsw (by omega)
    refine hst.mono le_rfl fun r μ' ⟨h0, htab, hh, hf⟩ => ⟨h0, ?_, fun _ => ?_, fun _ => ?_,
      fun _ => htab, fun h => absurd h (by omega)⟩
    · intro x hx h1 h2
      simp only [sr2lakat2GcA] at h2
      exact sr2lakat2_inv_step (K := 14) (Aj := VOFA) (Aj1 := JOFA) (RC := SIGA) (by omega) hHS
        (by omega) (by omega) (fun x hx h1 h2 => hF x hx h1 h2)
        (fun x hx h1 h2 => hf x hx h1 (by omega)) x hx h1 (by omega)
    · exact sr2lakat2_xf (K := 14) hf (t1 (by omega)) (by omega) (by omega) (by omega)
    · exact sr2lakat2_xf (K := 14) hf (t2 (by omega)) (by omega) (by omega) (by omega)
  · -- JOFA
    obtain ⟨hF, t1, t2, t3, -⟩ := hI
    simp only [sr2lakat2GcA] at hF
    have hst := sr2lakat2_jo_stage (lim := lim) (P := P) (ps := ixJ) (p := pJ) (d := d + 1)
      (q := qJ) (iDiv := iDiv) (iPow := iPow) (iLog := iLog) hxJ hpJ hqJ hdiv hpow hlog φ π v₀ j₀
      hj₀ (μ := μ) (H := H) (PJ := PJ) (TC := TC) (TZ := TZ) (PC := PC) (PI := PI) (INV := INV)
      (JOFA := JOFA) (PB := PB) (by omega) ⟨by omega, by omega, by omega, by omega, by omega,
        by omega⟩
      (fun t ht => by
        rw [hF (PJ + t) (by omega) (Or.inr (by omega)) (Or.inl (by omega))]; exact hPJ t ht)
      (fun t ht => by
        rw [hF (TC + t) (by omega) (Or.inr (by omega)) (Or.inl (by omega))]; exact hTC t ht)
      (fun t ht => by
        rw [hF (TZ + t) (by omega) (Or.inr (by omega)) (Or.inl (by omega))]; exact hTZ t ht)
      (fun c hc k hk => by
        have := sr2lakat2_idx hc hk
        rw [hF (PC + (c * (lay.FS + lay.OS) + k)) (by omega) (Or.inr (by omega))
          (Or.inl (by omega))]; exact hPC c hc k hk)
      (fun c hc k hk => by
        have := sr2lakat2_idx hc hk
        rw [hF (PI + (c * (lay.FS + lay.OS) + k)) (by omega) (Or.inr (by omega))
          (Or.inl (by omega))]; exact hPI c hc k hk)
      (fun s hs a ha => by
        have := sr2lakat2_sa_lt hs ha
        rw [hF (INV + (s * nP + a)) (by omega) (Or.inr (by omega)) (Or.inl (by omega))]
        exact hINV s hs a ha)
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by omega) hspJ hWJ hsw
      (by omega)
    refine hst.mono le_rfl fun r μ' ⟨h0, htab, hh, hf⟩ => ⟨h0, ?_, fun _ => ?_, fun _ => ?_,
      fun _ => ?_, fun _ => htab⟩
    · intro x hx h1 h2
      simp only [sr2lakat2GcA] at h2
      exact sr2lakat2_inv_step (K := 14) (Aj := JOFA) (Aj1 := JOFA + _) (RC := SIGA) (by omega)
        hHS (by omega) (by omega) (fun x hx h1 h2 => hF x hx h1 h2)
        (fun x hx h1 h2 => hf x hx h1 h2) x hx h1 h2
    · exact sr2lakat2_xf (K := 14) hf (t1 (by omega)) (by omega) (by omega) (by omega)
    · exact sr2lakat2_xf (K := 14) hf (t2 (by omega)) (by omega) (by omega) (by omega)
    · intro τ hτ ρ hρ
      have := sr2lakat2_ps_lt _ hτ hρ
      have hf' : ∀ x < PB, (x < H ∨ H + 14 ≤ x) → (x < JOFA ∨ JOFA + sr2lake3vPS
          (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay)) ≤ x) → μ' x = μ x := hf
      rw [hf' _ (by omega) (Or.inr (by omega)) (Or.inl (by omega))]
      exact t3 (by omega) τ hτ ρ hρ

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
# W16(a) affine kind RAM, wTups: the name counts `cJ` (`ModSr2LayAffineKindRamTuCj`)

Prefix `sr2lake3`. `cJ τ = (numJ / nP + 1) · (2^US · (nP / srcW + 1)) · 2^(nN c)` with `c = TC[τ]`
and `nN c = SNv φ c WS = #{s < WS : s ∉ GD c}` (`WS = FS + OS`; **`sr2lake3_nc_len`**,
**`sr2lake3_labCJ`**), the count read off the parities of the SD table
(`sr2lake3_dSt_mod`). Expression `sr2lake3CjE`, header `[TC, SD, WS, numJ, nP, US, srcW]`;
rule **`sr2lake3_cjE`**.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

section Math

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2lake3_nc_len (c : ℕ) :
    (sr2lagNcF φ (sr2lagTbOf lay c)).length + (sr2lagNcO φ (sr2lagTbOf lay c)).length =
      sr2lake3SNv φ c (lay.FS + lay.OS) := by
  unfold sr2lake3SNv sr2lagNcF sr2lagNcO
  rw [sr2lake3_split, List.length_append, List.length_map]
  congr 1
  · congr 1
    refine List.filter_congr fun s hs => ?_
    have := sr2lake3_mem_GD_F φ c (List.mem_range.mp hs)
    simp [this]
  · congr 1
    refine List.filter_congr fun t _ => ?_
    have := sr2lake3_mem_GD_O φ c t
    simp [this]

/-- **`cJ` of the affine labelling.** -/
theorem sr2lake3_labCJ {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v₀ : Fin numR) (j₀ : Fin numJ)
    {τ : ℕ} (hτ : τ < sr2lake4Toff φ (sr2lagNTb lay)) :
    (sr2lagLab φ π v₀ j₀).cJ τ = (numJ / nP + 1) * (2 ^ lay.US * (nP / lay.srcW + 1)) *
      2 ^ sr2lake3SNv φ (sr2lake3CodeOf φ τ) (lay.FS + lay.OS) := by
  show (numJ / nP + 1) * (2 ^ lay.US * sr2lagNOvS lay nP) * 2 ^ ((sr2lagNcF φ (sr2lagTbAt φ τ)).length +
    (sr2lagNcO φ (sr2lagTbAt φ τ)).length) = _
  rw [sr2lake3_tbAt φ hτ, sr2lake3_nc_len]
  rfl

theorem sr2lake3_srcW_one (lay : Sr2lakLay) : 1 ≤ lay.srcW := by
  have : 0 < lay.srcW := by unfold Sr2lakLay.srcW Sr2lakLay.labS; positivity
  omega

theorem sr2lake3_SNv_le (c s : ℕ) : sr2lake3SNv φ c s ≤ s := by
  unfold sr2lake3SNv
  have := List.length_filter_le (fun s' => decide (s' ∉ sr2lake3GD φ c)) (List.range s)
  simpa using this

end Math

/-- **CJ**: header `[TC, SD, WS, numJ, nP, US, srcW]` at `3 … 9`, `c` at 10. -/
def sr2lake3CjE : Sr2lnkrexE :=
  sr2lake3Pre 0 0 7
    (lett (ld (add (v 3) (v 2)))
      (mul (mul (add (sr2lnkrexmLdiv 11 (v 6) (v 7)) (c 1))
          (mul (pow2 (v 8)) (add (sr2lnkrexmLdiv 11 (v 7) (v 9)) (c 1))))
        (pow2 (red .sum (v 5) (c 0)
          (eq (sr2lnkrexmLmd 12 (ld (add (v 4) (add (mul (v 10) (v 5)) (v 11)))) (c 2)) (c 0)
            (c 1) (c 0))))))

/-- The header of CJ. -/
def sr2lake3CjH (lay : Sr2lakLay) (TC SD numJ nP : ℕ) : List ℕ :=
  [TC, SD, lay.FS + lay.OS, numJ, nP, lay.US, lay.srcW]

/-- The word bound of CJ. -/
def sr2lake3CjB (lay : Sr2lakLay) (S numJ nP : ℕ) : ℕ :=
  S + 16 * ((numJ + 1) * (2 ^ lay.US * (nP + 1)) * 2 ^ (lay.FS + lay.OS) + numJ + nP + lay.srcW +
    lay.US + lay.FS + lay.OS + sr2lagNTb lay + 4 * (lay.FT + lay.OT) + 8)

/-- The time bound of CJ. -/
def sr2lake3CjT (lay : Sr2lakLay) (numJ nP : ℕ) : ℕ :=
  sr2lnkrexmLdT numJ nP + sr2lnkrexmLdT nP lay.srcW +
    (lay.FS + lay.OS) * (sr2lnkrexmLdT (2 * (lay.FT + lay.OT)) 2 + 600) + 30 * lay.US +
    30 * (lay.FS + lay.OS) + 2000

section Rule

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

set_option maxHeartbeats 8000000 in
/-- **The CJ rule.** -/
theorem sr2lake3_cjE {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {H TC SD numJ nP i : ℕ}
    (hH : ∀ s < 7, ν (H + s) = ((sr2lake3CjH lay TC SD numJ nP).getD s 0 : ℤ) ∧ H + s < PB)
    (hPS : PB ≤ S)
    (hsd : ∀ c < sr2lagNTb lay, ∀ s < lay.FS + lay.OS,
      ν (SD + c * (lay.FS + lay.OS) + s) = (sr2lake3DSt φ c s (lay.FT + lay.OT) : ℤ) ∧
        SD + c * (lay.FS + lay.OS) + s < PB)
    (hSDP : SD ≤ PB) (htc : ν (TC + i) = (sr2lake3CodeOf φ i : ℤ) ∧ TC + i < PB)
    (hnP : 1 ≤ nP) (hi : i < sr2lake4Toff φ (sr2lagNTb lay))
    (hW : ((sr2lake3CjB lay S numJ nP : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lake3CjE [H, PB, i]
      ((numJ / nP + 1) * (2 ^ lay.US * (nP / lay.srcW + 1)) *
        2 ^ sr2lake3SNv φ (sr2lake3CodeOf φ i) (lay.FS + lay.OS)) (sr2lake3CjT lay numJ nP) := by
  have hcl := sr2lake3_codeOf_lt φ hi
  have hsw := sr2lake3_srcW_one lay
  have hnn := sr2lake3_SNv_le φ (sr2lake3CodeOf φ i) (lay.FS + lay.OS)
  have hdle : ∀ s, sr2lake3DSt φ (sr2lake3CodeOf φ i) s (lay.FT + lay.OT) ≤ 2 * (lay.FT + lay.OT) :=
    fun s => sr2lake3_dSt_le φ _ s _
  have hmod : ∀ s, (sr2lake3DSt φ (sr2lake3CodeOf φ i) s (lay.FT + lay.OT) % 2 = 0) ↔
      s ∉ sr2lake3GD φ (sr2lake3CodeOf φ i) := fun s => sr2lake3_dSt_mod φ _ s
  have hW' : ((S + 16 * ((numJ + 1) * (2 ^ lay.US * (nP + 1)) * 2 ^ (lay.FS + lay.OS) + numJ +
      nP + lay.srcW + lay.US + lay.FS + lay.OS + sr2lagNTb lay + 4 * (lay.FT + lay.OT) + 8) : ℕ) :
      ℤ) ≤ W := hW
  have hK2 : ∀ e ≤ lay.FS + lay.OS, ∀ q ≤ numJ + 1, ∀ r ≤ nP + 1,
      q * (2 ^ lay.US * r) * 2 ^ e ≤ (numJ + 1) * (2 ^ lay.US * (nP + 1)) * 2 ^ (lay.FS + lay.OS) :=
    fun e he q hq r hr => Nat.mul_le_mul (Nat.mul_le_mul hq (Nat.mul_le_mul_left _ hr))
      (Nat.pow_le_pow_right (by norm_num) he)
  have hK1 : 2 ^ lay.US ≤ (numJ + 1) * (2 ^ lay.US * (nP + 1)) * 2 ^ (lay.FS + lay.OS) := by
    have := hK2 0 (Nat.zero_le _) 1 (by omega) 1 (by omega)
    simpa using this
  have hK3 : 2 ^ (lay.FS + lay.OS) ≤
      (numJ + 1) * (2 ^ lay.US * (nP + 1)) * 2 ^ (lay.FS + lay.OS) := by
    have h := hK2 (lay.FS + lay.OS) le_rfl 1 (by omega) 1 (by omega)
    have h1 : 1 ≤ 1 * (2 ^ lay.US * 1) := by simp [Nat.one_le_two_pow]
    calc 2 ^ (lay.FS + lay.OS) = 1 * 2 ^ (lay.FS + lay.OS) := by ring
      _ ≤ 1 * (2 ^ lay.US * 1) * 2 ^ (lay.FS + lay.OS) := Nat.mul_le_mul_right _ h1
      _ ≤ _ := h
  have hUS : lay.US < 2 ^ lay.US := Nat.lt_two_pow_self
  generalize hKe : (numJ + 1) * (2 ^ lay.US * (nP + 1)) * 2 ^ (lay.FS + lay.OS) = K at hW' hK1 hK2 hK3
  generalize hP1 : 2 ^ lay.US = P1 at hK1 hUS hK2
  have hWn : ∀ x : ℕ, x ≤ S + 16 * (K + numJ + nP + lay.srcW + lay.US + lay.FS + lay.OS +
      sr2lagNTb lay + 4 * (lay.FT + lay.OT) + 8) → (x : ℤ) ≤ W := fun x hx =>
    le_trans (Int.ofNat_le.mpr hx) hW'
  have hW1 : (1 : ℤ) ≤ W := hWn 1 (by omega)
  have hSW : (S : ℤ) ≤ W := hWn S (by omega)
  have hHS : H + 7 ≤ S := by have := (hH 6 (by norm_num)).2; omega
  refine Sr2lnkrexG.mono (t := sr2lake3CjT lay numJ nP - 560 + 80 * 7) ?_
    (by unfold sr2lake3CjT; omega)
  refine Sr2lnkrexG.pre (kH := 0) (H := H) (fun s => (sr2lake3CjH lay TC SD numJ nP).getD s 0)
    hSW 7 0 [H, PB, i] (by simp) rfl (by simpa using hHS) (fun s hs => ?_) ?_
  · obtain ⟨h1, h2⟩ := hH s hs
    refine ⟨by simpa using h1, Or.inl (by simpa using h2), hWn _ ?_⟩
    simp only [Nat.zero_add]
    have := htc.2
    interval_cases s <;> simp [sr2lake3CjH] <;> omega
  have he : [H, PB, i] ++ (List.range 7).map
      (fun s => (sr2lake3CjH lay TC SD numJ nP).getD (0 + s) 0) =
      [H, PB, i, TC, SD, lay.FS + lay.OS, numJ, nP, lay.US, lay.srcW] := by
    simp [List.range_succ, sr2lake3CjH]
  rw [he]
  unfold sr2lake3CjT
  generalize sr2lake3CodeOf φ i = cc at htc hcl hnn hdle hmod ⊢
  generalize sr2lagNTb lay = n at hsd hcl hWn
  generalize hWSe : lay.FS + lay.OS = WS at hW' hsd hnn hK2 hK3 hWn ⊢
  have hsnv : ∑ j ∈ range WS, (decide (j ∉ sr2lake3GD φ cc)).toNat = sr2lake3SNv φ cc WS :=
    sr2lake3_sum_toNat _ _
  generalize sr2lake3SNv φ cc WS = nn at hnn hsnv ⊢
  generalize lay.FT + lay.OT = WT at hsd hdle hmod hWn ⊢
  generalize lay.srcW = sw at hWn hsw ⊢
  generalize hUSe : lay.US = US at hWn hP1 ⊢
  have V : ∀ (e : List ℕ) (k y : ℕ), k < e.length → e.getD k 0 = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (.v k) e y 15 := fun e k y h1 h2 h3 => Sr2lnkrexG.vat h1 h2 h3
  have lc := Sr2lnkrexG.ldv (Sr2lnkrexG.add
    (V [H, PB, i, TC, SD, WS, numJ, nP, US, sw] 3 TC (by simp) rfl
      (hWn TC (by have := htc.2; omega)))
    (V [H, PB, i, TC, SD, WS, numJ, nP, US, sw] 2 i (by simp) rfl
      (hWn i (by have := htc.2; omega)))
    (hWn _ (by have := htc.2; omega))) (by have := htc.2; omega) (Or.inl htc.2) htc.1
    (hWn _ (by omega))
  have e1 : [H, PB, i, TC, SD, WS, numJ, nP, US, sw] ++ [cc] =
      [H, PB, i, TC, SD, WS, numJ, nP, US, sw, cc] := rfl
  set E := [H, PB, i, TC, SD, WS, numJ, nP, US, sw, cc] with hE
  have d1 := Sr2lnkrexG.ldiv (env := E) (ℓ := 11) (by simp [hE])
    (V E 6 numJ (by simp [hE]) rfl (hWn numJ (by omega)))
    (V (E ++ [numJ]) 7 nP (by simp [hE]) rfl (hWn nP (by omega))) hnP (hWn _ (by omega))
  have hq1 : numJ / nP ≤ numJ := Nat.div_le_self _ _
  have a1 := Sr2lnkrexG.add d1 (Sr2lnkrexG.c (env := E) (n := 1) hW1) (hWn _ (by omega))
  have p1 := Sr2lnkrexG.pow2 (V E 8 US (by simp [hE]) rfl (hWn US (by omega)))
    (hWn _ (by rw [hP1]; omega))
  rw [hP1] at p1
  have d2 := Sr2lnkrexG.ldiv (env := E) (ℓ := 11) (by simp [hE])
    (V E 7 nP (by simp [hE]) rfl (hWn nP (by omega)))
    (V (E ++ [nP]) 9 sw (by simp [hE]) rfl (hWn sw (by omega))) hsw (hWn _ (by omega))
  have hq2 : nP / sw ≤ nP := Nat.div_le_self _ _
  have a2 := Sr2lnkrexG.add d2 (Sr2lnkrexG.c (env := E) (n := 1) hW1) (hWn _ (by omega))
  have hm1 : P1 * (nP / sw + 1) ≤ K := by
    have := hK2 0 (Nat.zero_le _) 1 (by omega) (nP / sw + 1) (by omega); simpa using this
  have m1 := Sr2lnkrexG.mul p1 a2 (hWn _ (by omega))
  have hm2 : (numJ / nP + 1) * (P1 * (nP / sw + 1)) ≤ K := by
    have := hK2 0 (Nat.zero_le _) (numJ / nP + 1) (by omega) (nP / sw + 1) (by omega)
    simpa using this
  have m2 := Sr2lnkrexG.mul a1 m1 (hWn _ (by omega))
  -- the count
  have hsum := Sr2lnkrexG.sum (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E)
    (fun s' => (decide (s' ∉ sr2lake3GD φ cc)).toNat)
    (V E 5 WS (by simp [hE]) rfl (hWn WS (by omega)))
    (by have := hWn (WS + 1) (by omega); push_cast at this; exact this)
    (tb := sr2lnkrexmLdT (2 * WT) 2 + 550)
    (b := eq (sr2lnkrexmLmd 12 (ld (add (v 4) (add (mul (v 10) (v 5)) (v 11)))) (c 2)) (c 0)
      (c 1) (c 0)) (fun j hj => ?_) (by rw [hsnv]; exact hWn _ (by omega))
  rotate_left
  · obtain ⟨q1, q2⟩ := hsd cc hcl j hj
    have e2 : E ++ [j] = [H, PB, i, TC, SD, WS, numJ, nP, US, sw, cc, j] := by rw [hE]; rfl
    rw [e2]
    set E2 := [H, PB, i, TC, SD, WS, numJ, nP, US, sw, cc, j] with hE2
    have hle := hdle j
    have vS := V E2 4 SD (by simp [hE2]) rfl (hWn SD (by omega))
    have vc := V E2 10 cc (by simp [hE2]) rfl (hWn cc (by omega))
    have vW := V E2 5 WS (by simp [hE2]) rfl (hWn WS (by omega))
    have vj := V E2 11 j (by simp [hE2]) rfl (hWn j (by omega))
    have mm := Sr2lnkrexG.mul vc vW (hWn _ (by omega))
    have ad1 := Sr2lnkrexG.add mm vj (hWn _ (by omega))
    have ad2 := Sr2lnkrexG.add vS ad1 (hWn _ (by omega))
    rw [← Nat.add_assoc] at ad2
    have ldd := Sr2lnkrexG.ldv ad2 (by omega) (Or.inl q2) q1 (hWn _ (by omega))
    have m2' := Sr2lnkrexG.lmd (ℓ := 12) (by simp [hE2]) ldd
      (Sr2lnkrexG.c (env := E2 ++ [sr2lake3DSt φ cc j WT]) (n := 2) (hWn 2 (by omega)))
      (by norm_num) (hWn _ (by omega))
    have := Sr2lnkrexG.eq m2' (Sr2lnkrexG.c (env := E2) (n := 0) (hWn 0 (by omega)))
      (p := Sr2lnkrexE.c 1) (q := Sr2lnkrexE.c 0) (fun _ => Sr2lnkrexG.c hW1)
      (fun _ => Sr2lnkrexG.c (hWn 0 (by omega)))
    have e : (if sr2lake3DSt φ cc j WT % 2 = 0 then 1 else 0) =
        (decide (j ∉ sr2lake3GD φ cc)).toNat := by
      by_cases h : j ∈ sr2lake3GD φ cc
      · have h2 : ¬ sr2lake3DSt φ cc j WT % 2 = 0 := fun h' => (hmod j).1 h' h
        rw [if_neg h2]; simp [h]
      · have h2 : sr2lake3DSt φ cc j WT % 2 = 0 := (hmod j).2 h
        rw [if_pos h2]; simp [h]
    rw [e] at this
    refine this.mono ?_
    have hm := sr2lnkrexm_ldT_mono (x := sr2lake3DSt φ cc j WT) (y := 2) (X := 2 * WT) (Y := 2)
      hle le_rfl
    omega
  rw [hsnv] at hsum
  have h2le : 2 ^ nn ≤ K := le_trans (Nat.pow_le_pow_right (by norm_num) hnn) hK3
  have hnn2 : nn < 2 ^ nn := Nat.lt_two_pow_self
  have p2 := Sr2lnkrexG.pow2 hsum (hWn _ (by
    generalize 2 ^ nn = P2 at h2le hnn2 ⊢; omega))
  have hm3 : (numJ / nP + 1) * (P1 * (nP / sw + 1)) * 2 ^ nn ≤ K :=
    hK2 nn hnn (numJ / nP + 1) (by omega) (nP / sw + 1) (by omega)
  have m3 := Sr2lnkrexG.mul m2 p2 (hWn _ (by omega))
  rw [← e1] at m3
  refine (Sr2lnkrexG.lett lc m3).mono ?_
  have : WS * (sr2lnkrexmLdT (2 * WT) 2 + 550 + 50) = WS * (sr2lnkrexmLdT (2 * WT) 2 + 600) := by
    ring
  have : 30 * nn ≤ 30 * WS := by omega
  omega

end Rule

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
# Affine wTups, copy-down of the edge/class tables: size and transport lemmas (`ModSr2LayAffineKindRamTuAT6a`)

Prefix `sr2lakat6`. Agent AT6.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-- **Size**: the edge table and the class table of `Sr2lcEdgesLoc μ EDG CLS nb END` lie inside
`[EDG, END)`: `EDG + 1 + 5 nE ≤ END` and `CLS + 1 + (1+nb) nC ≤ END` for `nE = μ EDG`, `nC = μ CLS`
(every cell of a table is a cast of a natural number, so a table cell outside `[EDG, END)` could be
changed to `-1` without changing the hypothesis). -/
theorem sr2lakat6_edges_size {numR numI numJ w nP : ℕ} {μ : ℕ → ℤ} {EDG CLS nb END : ℕ}
    {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
    {etup : Sr2lcEdge numR numJ nP → ℕ} {cls : List (ℕ × List ℕ)}
    (h : Sr2lcEdgesLoc μ EDG CLS nb END inst π F etup cls) :
    ∃ nE nC : ℕ, μ EDG = (nE : ℤ) ∧ μ CLS = (nC : ℤ) ∧ EDG + 1 + 5 * nE ≤ END ∧
      CLS + 1 + (1 + nb) * nC ≤ END := by
  obtain ⟨lst, -, -, hE0, hEq, hC0, hCq⟩ := h μ (fun _ _ _ => rfl)
  refine ⟨lst.length, cls.length, hE0, hC0, ?_, ?_⟩
  · by_contra hlt
    have hlt' : END ≤ EDG + 5 * lst.length := by omega
    obtain ⟨lst2, -, -, hE2, hEq2, -⟩ := h (Function.update μ (EDG + 5 * lst.length) (-1))
      (fun a ha1 ha2 => by
        rw [Function.update_of_ne (by omega)])
    rcases Nat.eq_zero_or_pos lst.length with h0 | hpos
    · rw [h0] at hE2
      simp at hE2
    · have hl2 : lst2.length = lst.length := by
        rw [Function.update_of_ne (by omega)] at hE2
        omega
      have hq : lst.length - 1 < lst2.length := by omega
      have := (hEq2 (lst.length - 1) hq).2.2.2.2
      rw [show EDG + 1 + 5 * (lst.length - 1) + 4 = EDG + 5 * lst.length by omega,
        Function.update_self] at this
      omega
  · by_contra hlt
    have hlt' : END ≤ CLS + (1 + nb) * cls.length := by omega
    obtain ⟨lst2, -, -, -, -, hC2, hCq2⟩ := h (Function.update μ (CLS + (1 + nb) * cls.length) (-1))
      (fun a ha1 ha2 => by
        rw [Function.update_of_ne (by omega)])
    rcases Nat.eq_zero_or_pos cls.length with h0 | hpos
    · have e0 : CLS + (1 + nb) * cls.length = CLS := by rw [h0]; simp
      rw [e0, Function.update_self] at hC2
      omega
    · have hl2 : (1 + nb) * cls.length > 0 := Nat.mul_pos (by omega) hpos
      rw [Function.update_of_ne (by omega)] at hC2
      have hq : cls.length - 1 < cls.length := by omega
      obtain ⟨hp, hlen, hr⟩ := hCq2 (cls.length - 1) hq
      rcases Nat.eq_zero_or_pos nb with hnb | hnb
      · subst hnb
        rw [show CLS + 1 + (1 + 0) * (cls.length - 1) = CLS + (1 + 0) * cls.length by
          omega, Function.update_self] at hp
        omega
      · have := hr (nb - 1) (by omega)
        rw [show CLS + 1 + (1 + nb) * (cls.length - 1) + 1 + (nb - 1) =
          CLS + (1 + nb) * cls.length by
          obtain ⟨c, hc⟩ : ∃ c, cls.length = c + 1 := ⟨cls.length - 1, by omega⟩
          obtain ⟨m, hm⟩ : ∃ m, nb = m + 1 := ⟨nb - 1, by omega⟩
          rw [hc, hm]
          simp only [Nat.add_sub_cancel]
          ring, Function.update_self] at this
        omega

/-- **Transport**: if `μ'` holds a copy of the edge table (cells `EDG + x`, `x < 1 + 5 nE`) at `EDG'`
and a copy of the class table (cells `CLS + x`, `x < 1 + (1+nb) nC`) at `CLS'`, then the readings
`Sr2lcEdgesAt` of `μ` at `EDG, CLS` hold for `μ'` at `EDG', CLS'`. -/
theorem sr2lakat6_edgesAt_copy {numR numI numJ w nP : ℕ} {μ μ' : ℕ → ℤ} {EDG CLS EDG' CLS' nb nE nC : ℕ}
    {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
    {etup : Sr2lcEdge numR numJ nP → ℕ} {cls : List (ℕ × List ℕ)}
    (h : Sr2lcEdgesAt μ EDG CLS nb inst π F etup cls) (hnE : μ EDG = (nE : ℤ))
    (hnC : μ CLS = (nC : ℤ))
    (hE : ∀ x < 1 + 5 * nE, μ' (EDG' + x) = μ (EDG + x))
    (hC : ∀ x < 1 + (1 + nb) * nC, μ' (CLS' + x) = μ (CLS + x)) :
    Sr2lcEdgesAt μ' EDG' CLS' nb inst π F etup cls := by
  obtain ⟨lst, hnd, hts, h0, hq, c0, hcq⟩ := h
  have e1 : lst.length = nE := by rw [h0] at hnE; exact_mod_cast hnE
  have e2 : cls.length = nC := by rw [c0] at hnC; exact_mod_cast hnC
  refine ⟨lst, hnd, hts, ?_, fun q hq' => ?_, ?_, fun τ hτ => ?_⟩
  · have := hE 0 (by omega)
    simp only [Nat.add_zero] at this
    rw [this, h0]
  · have := hq q hq'
    obtain ⟨a1, a2, a3, a4, a5⟩ := this
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [show EDG' + 1 + 5 * q = EDG' + (1 + 5 * q) by omega, hE _ (by omega)]
      rw [show EDG + (1 + 5 * q) = EDG + 1 + 5 * q by omega]; exact a1
    · rw [show EDG' + 1 + 5 * q + 1 = EDG' + (1 + 5 * q + 1) by omega, hE _ (by omega)]
      rw [show EDG + (1 + 5 * q + 1) = EDG + 1 + 5 * q + 1 by omega]; exact a2
    · rw [show EDG' + 1 + 5 * q + 2 = EDG' + (1 + 5 * q + 2) by omega, hE _ (by omega)]
      rw [show EDG + (1 + 5 * q + 2) = EDG + 1 + 5 * q + 2 by omega]; exact a3
    · rw [show EDG' + 1 + 5 * q + 3 = EDG' + (1 + 5 * q + 3) by omega, hE _ (by omega)]
      rw [show EDG + (1 + 5 * q + 3) = EDG + 1 + 5 * q + 3 by omega]; exact a4
    · rw [show EDG' + 1 + 5 * q + 4 = EDG' + (1 + 5 * q + 4) by omega, hE _ (by omega)]
      rw [show EDG + (1 + 5 * q + 4) = EDG + 1 + 5 * q + 4 by omega]; exact a5
  · have := hC 0 (by omega)
    simp only [Nat.add_zero] at this
    rw [this, c0]
  · obtain ⟨b1, b2, b3⟩ := hcq τ hτ
    refine ⟨?_, b2, fun r hr => ?_⟩
    · have hτ' : τ < nC := by omega
      have : 1 + (1 + nb) * τ < 1 + (1 + nb) * nC := by
        have := Nat.mul_lt_mul_of_pos_left hτ' (show 0 < 1 + nb by omega)
        omega
      rw [show CLS' + 1 + (1 + nb) * τ = CLS' + (1 + (1 + nb) * τ) by omega, hC _ this,
        show CLS + (1 + (1 + nb) * τ) = CLS + 1 + (1 + nb) * τ by omega]
      exact b1
    · have hτ' : τ < nC := by omega
      have hr' : r < nb := by rw [b2] at hr; exact hr
      have : 1 + (1 + nb) * τ + 1 + r < 1 + (1 + nb) * nC := by
        have h3 : (1 + nb) * (τ + 1) = (1 + nb) * τ + (1 + nb) := by ring
        have h4 : (1 + nb) * (τ + 1) ≤ (1 + nb) * nC := Nat.mul_le_mul_left _ hτ'
        omega
      rw [show CLS' + 1 + (1 + nb) * τ + 1 + r = CLS' + (1 + (1 + nb) * τ + 1 + r) by omega, hC _ this,
        show CLS + (1 + (1 + nb) * τ + 1 + r) = CLS + 1 + (1 + nb) * τ + 1 + r by omega]
      exact b3 r hr

end APSPResearch.Modular.SharedRows

end
end

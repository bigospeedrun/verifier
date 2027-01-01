module

public import Submission.M10
public import Submission.M119
public import Submission.M131
public import Submission.M132
public import Submission.M138
public import Submission.M143
public import Submission.M162
public import Submission.M165
public import Submission.M166
public import Submission.M167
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
# Shared-rows 2.8532298: kind RAM library, the clamped CSR for the tuple core
(`ModSr2LayKindRamLibTupsClamp`)

Prefix `sr2lkrc`. Generic (every kind's wTups wrapper). `Sr2lkrtCoreIn.blw` asks
`T_TAB + numI·numJ ≤ TUP`, `E_I + eOff numR ≤ TUP`, `E_D + eOff numR ≤ TUP` and
`L_VAL + lOff (numR·numJ) ≤ TUP`. `Sr2Room.below` bounds only cells that exist, so for an empty
array the address is unconstrained. The **clamped CSR** `sr2lkrcCsr csr` has the same tables
(`eOff, eI, eD, lOff`, hence the same `Sr2lcRd.ofCsr`, `sr2lkrc_rd`) and the address `0` for an
empty array (`sr2lkrcSel cnt a = if cnt = 0 then 0 else a`):
* **`sr2lkrc_blw`**: `blw` at the clamped CSR from `∀ a, sr2stIn csr a → a < TUP`
  (`Sr2Room.below`);
* **`sr2lkrc_lr`**: `Sr2lkrtLR` at the clamped CSR from `Sr2lkrtLR csr` (`Sr2Room.lrange`);
* the RAM side: **`sr2lkrc_sel_meets`**, the procedure `sr2lkrcSelBody` (args `[cnt, a]`, returns
  `sr2lkrcSel cnt a`, memory unchanged, time 10). A wrapper calls it with
  `cnt = numI·numJ` (`T_TAB`), `cnt = E_OFF[numR]` (`= eOff numR`, for `E_I` and `E_D`) and
  `cnt = L_OFF[numR·numJ]` (`= lOff (numR·numJ)`, for `L_VAL`), and passes the results to the
  core in place of the CSR addresses (`sr2lkrc_addr`).
Compose with `sr2nlCsrMove` (ModSr2StepNodeLoop) to move the CSR to the memory at the core call.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The clamped address: `0` if the array is empty. -/
def sr2lkrcSel (cnt a : ℕ) : ℕ := if cnt = 0 then 0 else a

theorem sr2lkrc_sel_of_ne {cnt a : ℕ} (h : cnt ≠ 0) : sr2lkrcSel cnt a = a := by
  simp [sr2lkrcSel, h]

variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}

theorem sr2lkrc_lOff_add (csr : SrListCsr inst μ) (idx : ℕ) :
    ∀ k, idx + k ≤ numR * numJ → csr.lOff idx ≤ csr.lOff (idx + k)
  | 0, _ => le_rfl
  | k + 1, h => (sr2lkrc_lOff_add csr idx k (by omega)).trans (csr.hlOff_mono _ (by omega))

theorem sr2lkrc_lOff_le (csr : SrListCsr inst μ) {idx : ℕ} (h : idx ≤ numR * numJ) :
    csr.lOff idx ≤ csr.lOff (numR * numJ) := by
  have := sr2lkrc_lOff_add csr idx (numR * numJ - idx) (by omega)
  rwa [Nat.add_sub_cancel' h] at this

theorem sr2lkrc_slot_lt {v j : ℕ} (hv : v < numR) (hj : j < numJ) : v * numJ + j + 1 ≤ numR * numJ := by
  have : (v + 1) * numJ ≤ numR * numJ := Nat.mul_le_mul_right _ hv
  rw [add_mul] at this; omega

/-- **The clamped CSR.** -/
def sr2lkrcCsr (csr : SrListCsr inst μ) : SrListCsr inst μ where
  T_TAB := sr2lkrcSel (numI * numJ) csr.T_TAB
  E_OFF := csr.E_OFF
  E_I := sr2lkrcSel (csr.eOff numR) csr.E_I
  E_D := sr2lkrcSel (csr.eOff numR) csr.E_D
  L_OFF := csr.L_OFF
  L_VAL := sr2lkrcSel (csr.lOff (numR * numJ)) csr.L_VAL
  eOff := csr.eOff
  eI := csr.eI
  eD := csr.eD
  lOff := csr.lOff
  hT := fun i j => by
    rw [sr2lkrc_sel_of_ne (Nat.mul_ne_zero (by have := i.isLt; omega) (by have := j.isLt; omega))]
    exact csr.hT i j
  heOff_zero := csr.heOff_zero
  heOff_mono := csr.heOff_mono
  heOff_mem := csr.heOff_mem
  he_mem := fun p hp => by
    rw [sr2lkrc_sel_of_ne (by omega), sr2lkrc_sel_of_ne (by omega)]
    exact csr.he_mem p hp
  he_sound := csr.he_sound
  he_nodup := csr.he_nodup
  he_complete := csr.he_complete
  hlOff_zero := csr.hlOff_zero
  hlOff_mono := csr.hlOff_mono
  hlOff_mem := csr.hlOff_mem
  hl_len := csr.hl_len
  hl_sorted := fun v j p₁ p₂ h1 h2 h3 => by
    have := sr2lkrc_lOff_le csr (sr2lkrc_slot_lt v.isLt j.isLt)
    rw [sr2lkrc_sel_of_ne (by omega)]
    exact csr.hl_sorted v j p₁ p₂ h1 h2 h3
  hl_mem_iff := fun v j l => by
    have := sr2lkrc_lOff_le csr (sr2lkrc_slot_lt v.isLt j.isLt)
    rw [csr.hl_mem_iff v j l]
    constructor
    · rintro ⟨p, h1, h2, h3⟩
      exact ⟨p, h1, h2, by rw [sr2lkrc_sel_of_ne (by omega)]; exact h3⟩
    · rintro ⟨p, h1, h2, h3⟩
      exact ⟨p, h1, h2, by rw [sr2lkrc_sel_of_ne (by omega)] at h3; exact h3⟩

@[simp] theorem sr2lkrc_rd (csr : SrListCsr inst μ) :
    Sr2lcRd.ofCsr (sr2lkrcCsr csr) = Sr2lcRd.ofCsr csr := rfl



theorem sr2lkrc_sel_le {cnt a TUP : ℕ} (h : cnt ≠ 0 → a + cnt ≤ TUP) : sr2lkrcSel cnt a + cnt ≤ TUP := by
  unfold sr2lkrcSel
  split_ifs with h0
  · subst h0; omega
  · exact h h0

/-- **`blw` at the clamped CSR** (the CSR arrays below `TUP`, e.g. `Sr2Room.below`). -/
theorem sr2lkrc_blw (csr : SrListCsr inst μ) {TUP : ℕ} (hb : ∀ a, sr2stIn csr a → a < TUP) :
    (sr2lkrcCsr csr).L_OFF + numR * numJ < TUP ∧
      (sr2lkrcCsr csr).L_VAL + (sr2lkrcCsr csr).lOff (numR * numJ) ≤ TUP ∧
      (sr2lkrcCsr csr).T_TAB + numI * numJ ≤ TUP ∧ (sr2lkrcCsr csr).E_OFF + numR + 1 ≤ TUP ∧
      (sr2lkrcCsr csr).E_I + (sr2lkrcCsr csr).eOff numR ≤ TUP ∧
      (sr2lkrcCsr csr).E_D + (sr2lkrcCsr csr).eOff numR ≤ TUP := by
  refine ⟨show csr.L_OFF + numR * numJ < TUP from
      hb _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))),
    sr2lkrc_sel_le fun h => ?_, sr2lkrc_sel_le fun h => ?_,
    show csr.E_OFF + numR + 1 ≤ TUP from hb _ (Or.inr (Or.inl ⟨by omega, by omega⟩)),
    sr2lkrc_sel_le fun h => ?_,
    sr2lkrc_sel_le fun h => ?_⟩
  · have := hb (csr.L_VAL + (csr.lOff (numR * numJ) - 1))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))); omega
  · have := hb (csr.T_TAB + (numI * numJ - 1)) (Or.inl ⟨by omega, by omega⟩); omega
  · have := hb (csr.E_I + (csr.eOff numR - 1)) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    omega
  · have := hb (csr.E_D + (csr.eOff numR - 1))
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))); omega

/-- **`Sr2lkrtLR` at the clamped CSR.** -/
theorem sr2lkrc_lr (csr : SrListCsr inst μ) (h : Sr2lkrtLR csr) : Sr2lkrtLR (sr2lkrcCsr csr) := by
  intro p hp
  have hp' : p < csr.lOff (numR * numJ) := hp
  show 0 ≤ μ (sr2lkrcSel (csr.lOff (numR * numJ)) csr.L_VAL + p) ∧
    μ (sr2lkrcSel (csr.lOff (numR * numJ)) csr.L_VAL + p) < 2 ^ w
  rw [sr2lkrc_sel_of_ne (by omega)]
  exact h p hp'

/-! ## The RAM side -/

/-- `return cnt = 0 ? 0 : a` (args `[cnt, a]`). -/
def sr2lkrcSelBody : Stmt := .ite (.eq (v 0) (k 0)) (.set 0 (k 0)) (.set 0 (v 1))

/-- **The clamp procedure.** -/
theorem sr2lkrc_sel_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lkrcSelBody) (hw : (0 : ℤ) ≤ lim.word) (cnt a : ℕ) (μ : ℕ → ℤ) :
    Meets lim P p d [(cnt : ℤ), (a : ℤ)] μ 10 fun r μ' => r = (sr2lkrcSel cnt a : ℤ) ∧ μ' = μ := by
  refine Meets.of_body hp ?_
  unfold sr2lkrcSelBody
  refine Ends.ite 5 (by simp [Cond.Safe, Expr.Safe]; exact hw) (fun hc => ?_) (fun hc => ?_)
    (by simp [Cond.cost, Expr.cost])
  · have h0 : cnt = 0 := by simpa [Cond.Holds, Expr.val, frame] using hc
    exact Ends.setLast ⟨by simp [Expr.val, sr2lkrcSel, h0], rfl⟩ (by simp [Expr.Safe]; exact hw)
      (by simp [Expr.cost])
  · have h0 : cnt ≠ 0 := by simpa [Cond.Holds, Expr.val, frame] using hc
    exact Ends.setLast ⟨by simp [Expr.val, sr2lkrcSel, h0, frame], rfl⟩ trivial
      (by simp [Expr.cost])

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
Canonical CSR addresses before the tuple loader. Each empty array gets base
zero. All changes are to argument locals. The procedure has no calls, reads
only the two last offset cells and has constant time.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace APSPResearch.Modular.SharedRows
open Light

def sr2lnkrtTuAsASMClampIf (e : Expr) (x : ℕ) : Stmt :=
  .ite (.eq e (.const 0)) (.set x (.const 0)) .skip

def sr2lnkrtTuAsASMClampE : Expr := .load (.op .add (.var 6) (.var 1))
def sr2lnkrtTuAsASMClampL : Expr := .load (.op .add (.var 9) (.op .mul (.var 1) (.var 3)))

/-- A CSR has a total map eI : ℕ → Fin numI, so numI is positive.
Thus checking numJ suffices to detect an empty T table. -/
def sr2lnkrtTuAsASMClamp : Stmt :=
  sr2lnkrtTuAsASMClampIf (.var 3) 5 ;;
  sr2lnkrtTuAsASMClampIf sr2lnkrtTuAsASMClampE 7 ;;
  sr2lnkrtTuAsASMClampIf sr2lnkrtTuAsASMClampE 8 ;;
  sr2lnkrtTuAsASMClampIf sr2lnkrtTuAsASMClampL 10

theorem sr2lnkrtTuAsASMClamp_step {lim : Limits} {P : Program} {d T : ℕ}
    {e : Expr} {x : ℕ} {loc μ : ℕ → ℤ} {Q : State → Prop} (cnt a : ℕ)
    (hw : 0 ≤ lim.word) (he : e.Safe lim ⟨loc, μ⟩)
    (hz : e.val ⟨loc, μ⟩ = 0 ↔ cnt = 0) (ha : loc x = a)
    (ht : e.cost + 5 ≤ T)
    (hq : Q ⟨Function.update loc x (sr2lkrcSel cnt a : ℤ), μ⟩) :
    Ends lim P d (sr2lnkrtTuAsASMClampIf e x) ⟨loc, μ⟩ T Q := by
  refine Ends.ite 2 ⟨he, by simpa [Expr.Safe] using hw⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost]; omega)
  · intro h
    have h0 := hz.mp h
    refine Ends.set (by simpa [Expr.Safe] using hw) (by simp [Expr.cost]) ?_
    simpa [sr2lkrcSel, h0, Expr.val] using hq
  · intro h
    have h0 : cnt ≠ 0 := fun h' => h (hz.mpr h')
    apply Ends.skip
    rw [sr2lkrc_sel_of_ne h0, ← ha, Function.update_eq_self] at hq
    exact hq

variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}

/-- The four local updates give exactly the canonical frame, also on the arbitrary suffix. -/
theorem sr2lnkrtTuAsASMClamp_frame (csr : SrListCsr inst μ) (N nP POOL SLOTS : ℕ) (xs : List ℤ) :
    Function.update (Function.update (Function.update (Function.update
      (frame (sr2lcArgs csr N nP POOL SLOTS ++ xs)) 5 (sr2lkrcSel (numI * numJ) csr.T_TAB : ℤ))
      7 (sr2lkrcSel (csr.eOff numR) csr.E_I : ℤ)) 8 (sr2lkrcSel (csr.eOff numR) csr.E_D : ℤ))
      10 (sr2lkrcSel (csr.lOff (numR * numJ)) csr.L_VAL : ℤ) =
      frame (sr2lcArgs (sr2lkrcCsr csr) N nP POOL SLOTS ++ xs) := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl

theorem sr2lnkrtTuAsASMClamp_ends {lim : Limits} {P : Program} {d TUP : ℕ}
    (csr : SrListCsr inst μ) (N nP POOL SLOTS : ℕ) (xs : List ℤ)
    (hb : ∀ a, sr2stIn csr a → a < TUP)
    (hT : TUP ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word) :
    Ends lim P d sr2lnkrtTuAsASMClamp ⟨frame (sr2lcArgs csr N nP POOL SLOTS ++ xs), μ⟩ 40
      (fun σ => σ = ⟨frame (sr2lcArgs (sr2lkrcCsr csr) N nP POOL SLOTS ++ xs), μ⟩) := by
  have hw0 : 0 ≤ lim.word := by omega
  have he : csr.E_OFF + numR < lim.space :=
    lt_of_lt_of_le (hb _ (Or.inr (Or.inl ⟨by omega, by omega⟩))) hT
  have hl : csr.L_OFF + numR * numJ < lim.space :=
    lt_of_lt_of_le (hb _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))) hT
  have hI : 0 < numI := Nat.pos_of_ne_zero (by have := (csr.eI 0).isLt; omega)
  have hse : ∀ l : ℕ → ℤ, l 6 = csr.E_OFF → l 1 = numR →
      sr2lnkrtTuAsASMClampE.Safe lim ⟨l, μ⟩ ∧
      (sr2lnkrtTuAsASMClampE.val ⟨l, μ⟩ = 0 ↔ csr.eOff numR = 0) := by
    intro l h6 h1
    simp only [sr2lnkrtTuAsASMClampE, Expr.val, Expr.Safe, Op.eval, h6, h1, true_and,
      ← Nat.cast_add, Int.toNat_natCast, csr.heOff_mem _ le_rfl, Limits.Addr, Int.natCast_nonneg,
      abs_of_nonneg, Nat.cast_eq_zero, and_true]
    omega
  have hsl : ∀ l : ℕ → ℤ, l 9 = csr.L_OFF → l 1 = numR → l 3 = numJ →
      sr2lnkrtTuAsASMClampL.Safe lim ⟨l, μ⟩ ∧
      (sr2lnkrtTuAsASMClampL.val ⟨l, μ⟩ = 0 ↔ csr.lOff (numR * numJ) = 0) := by
    intro l h9 h1 h3
    simp only [sr2lnkrtTuAsASMClampL, Expr.val, Expr.Safe, Op.eval, h9, h1, h3, true_and,
      ← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast, csr.hlOff_mem _ le_rfl, Limits.Addr,
      Int.natCast_nonneg, abs_of_nonneg, Nat.cast_eq_zero, and_true]
    omega
  unfold sr2lnkrtTuAsASMClamp
  refine Ends.seq 6 34 ?_ (by decide)
  refine sr2lnkrtTuAsASMClamp_step (numI * numJ) csr.T_TAB hw0 trivial ?_ rfl (by decide) ?_
  · change ((numJ : ℤ) = 0 ↔ numI * numJ = 0)
    simp [Nat.ne_of_gt hI]
  refine Ends.seq 10 24 ?_ (by decide)
  refine sr2lnkrtTuAsASMClamp_step (csr.eOff numR) csr.E_I hw0 (hse _ rfl rfl).1 (hse _ rfl rfl).2 rfl (by decide) ?_
  refine Ends.seq 10 14 ?_ (by decide)
  refine sr2lnkrtTuAsASMClamp_step (csr.eOff numR) csr.E_D hw0 (hse _ rfl rfl).1 (hse _ rfl rfl).2 rfl (by decide) ?_
  refine sr2lnkrtTuAsASMClamp_step (csr.lOff (numR * numJ)) csr.L_VAL hw0 (hsl _ rfl rfl rfl).1 (hsl _ rfl rfl rfl).2 rfl (by decide) ?_
  exact congrArg (fun l => (⟨l, μ⟩ : State)) (sr2lnkrtTuAsASMClamp_frame csr N nP POOL SLOTS xs)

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
# Shared-rows 2.8532298: step data of the high-family trees (`ModSr2FamTreeHighStep`)

The step data (`Sr2StepData`) of the three step levels of a high family tree, and the generic
tree theorem `sr2fth_famTreeOK`:

* terminal node `sr2fthTermSpec P` over the terminal leaf (`sr2fthTData`);
* vertex node `sr2fthVSpec P a` over the terminal subtree and the vertex leaf (`sr2fthVData`);
* nested root `sr2fsFamSpec f` over the kids `sr2fthRootKid` (`sr2fthRootData`).

Per-pair numeric facts (`Sr2fthNum`: `F ≤ 3` at both anchors of the terminal and vertex
states, crossing room of every terminal and vertex block) are checked on the certificate data by
`decide +kernel` in `ModSr2FamTreeHigh`.
-/

namespace APSPResearch.Modular.SharedRows

/-- Crossing room of a block (the `cross` field of `Sr2LaySpecOK`). -/
def sr2fthBCross (b : Sr2Block) : Prop := b.s.G + sr2stCrossCap b + sr2LSlack ≤ b.s.A

instance sr2fthBCross_dec (b : Sr2Block) : Decidable (sr2fthBCross b) := by
  unfold sr2fthBCross; infer_instance

/-- Numeric facts of a pair: `F ≤ 3` of the terminal and vertex anchor states, crossing room of
the terminal and vertex blocks. -/
structure Sr2fthNum (P : Sr2fthPair) : Prop where
  fT : ∀ j, ((P.G j).s.R + (P.G j).s.G) + ((P.G j).s.B - (P.G j).br.bound - (P.G j).cut) +
    ((P.G j).s.A + (P.G j).share) ≤ 3
  fV : ∀ j, ((P.G j).s.R + (P.G j).s.G) + ((P.G j).s.A + (P.G j).share) +
    ((P.G j).s.B - (P.G j).k - (P.G j).cut) ≤ 3
  tcross : ∀ j (right : Bool), sr2fthBCross ((P.G j).tblk right)
  vcross : ∀ j, ∀ i < P.nr j, sr2fthBCross ((P.G j).vblk i)

/-- `F ≤ 3` of a mixed state from the two anchors. -/
theorem sr2fth_mix_le3 {P : Sr2fthPair} (H : Sr2fthPairOK P) {x : ℚ} (hx0 : P.x0 ≤ x)
    (hx1 : x ≤ P.x1) {c0 c1 : ℚ} (h0 : c0 ≤ 3) (h1 : c1 ≤ 3) :
    P.lam x 0 * c0 + P.lam x 1 * c1 ≤ 3 := by
  obtain ⟨hl, hs⟩ := sr2fth_lam_convex H.lt hx0 hx1
  have := mul_le_mul_of_nonneg_left h0 (hl 0)
  have := mul_le_mul_of_nonneg_left h1 (hl 1)
  nlinarith

section
variable {P : Sr2fthPair}

/-! ## The terminal level -/

/-- The kids of the terminal node. -/
def sr2fthTKids (P : Sr2fthPair) : Fin 1 → Sr2SchedTree := ![.direct (sr2fthTermLeaf P)]

theorem sr2fth_TKids_spec (P : Sr2fthPair) :
    (fun i => (sr2fthTKids P i).spec) = ![sr2fthTermLeaf P] := by
  funext i; fin_cases i; rfl

theorem sr2fth_T_cross (hN : Sr2fthNum P) : Sr2fthCross (sr2fthTermL P) := by
  intro j
  fin_cases j
  · exact hN.tcross 0 false
  · exact hN.tcross 0 true
  · exact hN.tcross 1 false
  · exact hN.tcross 1 true

theorem sr2fth_T_Fle (H : Sr2fthPairOK P) (hN : Sr2fthNum P) : Sr2StepFBound (sr2fthTermSpec P) := by
  intro xs hdom
  obtain ⟨x, g, rfl, hx0, hx1, hg0, -⟩ := id hdom
  have hst : (sr2fthTermSpec P).st [x, g] = (sr2fthTermL P).st [x, g] := rfl
  rw [hst, sr2fth_termL_st' H]
  have := sr2fth_mix_le3 H hx0 hx1 (hN.fT 0) (hN.fT 1)
  unfold sr2fsF Sr2fthPair.aR Sr2fthPair.aT Sr2fthPair.aA
  simp only
  nlinarith

/-- Step data of the terminal node. -/
def sr2fthTData (H : Sr2fthPairOK P) (hN : Sr2fthNum P) (hcap : Sr2CapBridgeOK) :
    Sr2StepData (sr2fthTermSpec P) fun i => (sr2fthTKids P i).spec where
  L := sr2fthTermL P
  hL := sr2fth_term_laySpecOK H hcap (sr2fth_T_cross hN)
  hsetup := sr2fth_term_setup H
  b := sr2fthTermB P
  hret := sr2fth_term_ret H
  route := sr2frRoute sr2fthTermRT
  hroute := by rw [sr2fth_TKids_spec]; exact sr2fth_term_routeOK H
  himpl := sr2fr_routeImpl _
  m := 2
  har := sr2fth_T_arity P
  kar := fun _ => 3
  hkar := fun i => by fin_cases i; exact sr2fth_TL_arity P
  hspec := sr2fth_T_specImpl H
  hlam := sr2fl_T_lamImpl (sr2fth_term_laySpecOK H hcap (sr2fth_T_cross hN))
  hkspec := fun i => by fin_cases i; exact sr2fth_TL_specImpl H
  hbd := sr2fth_T_domBd
  hkbd := fun i => by fin_cases i; exact sr2fth_TL_domBd H
  hFle := sr2fth_T_Fle H hN


/-! ## The vertex level -/

/-- The kids of a vertex node. -/
def sr2fthVKids (P : Sr2fthPair) : Fin 2 → Sr2SchedTree := ![sr2fthTTree P, .direct (sr2fthVLeaf P)]

theorem sr2fth_VKids_spec (P : Sr2fthPair) :
    (fun i => (sr2fthVKids P i).spec) = ![sr2fthTermSpec P, sr2fthVLeaf P] := by
  funext i; fin_cases i <;> rfl

theorem sr2fth_V_cross (hN : Sr2fthNum P) {a : Fin 2 → ℕ} (ha : Sr2fthComb P a) :
    Sr2fthCross (sr2fthVL P a) := by
  have h0 := ha 0; have h1 := ha 1
  intro j
  fin_cases j
  · exact hN.vcross 0 (a 0) (by omega)
  · exact hN.vcross 0 (a 0 + 1) h0
  · exact hN.vcross 1 (a 1) (by omega)
  · exact hN.vcross 1 (a 1 + 1) h1

theorem sr2fth_V_Fle (H : Sr2fthPairOK P) (hN : Sr2fthNum P) (a : Fin 2 → ℕ) :
    Sr2StepFBound (sr2fthVSpec P a) := by
  rintro xs ⟨x, s0, s1, rfl, hx0, hx1, hs0, hs1, -⟩
  have := sr2fth_mix_le3 H hx0 hx1 (hN.fV 0) (hN.fV 1)
  show sr2fsF (sr2fthVSt P [x, s0, s1]) ≤ 3
  rw [sr2fth_VSt_eq]
  unfold sr2fsF Sr2fthPair.aR Sr2fthPair.aA Sr2fthPair.aB
  simp only
  nlinarith

/-- Step data of the vertex node of combination `a`. -/
def sr2fthVData (H : Sr2fthPairOK P) (hbig : Sr2fthBig P) (hN : Sr2fthNum P)
    (hcap : Sr2CapBridgeOK) {a : Fin 2 → ℕ} (ha : Sr2fthComb P a) :
    Sr2StepData (sr2fthVSpec P a) fun i => (sr2fthVKids P i).spec where
  L := sr2fthVL P a
  hL := sr2fth_V_laySpecOK H ha hcap (sr2fth_V_cross hN ha)
  hsetup := sr2fth_V_setup H ha
  b := sr2fthVB P a
  hret := sr2fth_V_ret H ha
  route := sr2frRoute (sr2fthVRT P).homT
  hroute := by rw [sr2fth_VKids_spec]; exact sr2fth_V_routeOK H hbig ha
  himpl := sr2fr_routeImpl _
  m := 3
  har := sr2fth_V_arity P a
  kar := ![2, 4]
  hkar := fun i => by
    fin_cases i
    · exact sr2fth_T_arity P
    · exact sr2fth_VL_arity P
  hspec := sr2fth_V_specImpl H a
  hlam := sr2fl_V_lamImpl H (sr2fth_V_laySpecOK H ha hcap (sr2fth_V_cross hN ha))
  hkspec := fun i => by
    fin_cases i
    · exact sr2fth_T_specImpl H
    · exact sr2fth_VL_specImpl H
  hbd := sr2fth_V_domBd H a
  hkbd := fun i => by
    fin_cases i
    · exact sr2fth_T_domBd
    · exact sr2fth_VL_domBd H
  hFle := sr2fth_V_Fle H hN a


end

/-! ## The root level -/

section
variable {f : Fin 6} {grouped : Bool} {a0 a1 : Sr2HighAnchor} {Pp : ℕ → Sr2fthPair} {np : ℕ}


theorem sr2fth_root_Fle (f : Fin 6) : Sr2StepFBound (sr2fsFamSpec f) := by
  rintro xs ⟨x, rfl, hx, -⟩
  have h0 : 0 ≤ srFamAnchorL2 f := by fin_cases f <;> simp [srFamAnchorL2] <;> norm_num
  have hJ : srJ2 ≤ srNu2 := by norm_num [srJ2, srNu2]
  simp only [sr2fsF, sr2fsFamSpec, List.headD_cons]
  linarith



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
# Shared-rows 2.8532298: the trees of the high families (`ModSr2FamTreeHigh`)

`sr2fs_tree_fam5_done` (family 5, grouped: populations inside and outside) and
`sr2fs_tree_fam6_done` (family 6, individual: population outside), from the generic tree theorem
`sr2fth_famTreeOK` (ModSr2FamTreeHighStep) on the certificate anchors. The numeric facts of the
certificate grids (orders, losses, terminals, `F ≤ 3`, crossing room, plateau sizes, populations)
are checked by `decide +kernel`; the gates use the cap bridge `sr2cb_bridge`.
-/

namespace APSPResearch.Modular.SharedRows

/-! ## Pairs of certificate grids -/

/-- The inside branch of a grouped anchor. -/
def sr2fthInsBr (a : Sr2HighAnchor) : Sr2Branch := a.inside.getD a.outside

/-- The inside grids of two grouped anchors. -/
def sr2fthInPair (a0 a1 : Sr2HighAnchor) : Sr2fthPair :=
  ⟨![sr2fthInside a0 (sr2fthInsBr a0), sr2fthInside a1 (sr2fthInsBr a1)], a0.x, a1.x⟩

/-- The outside grids of two anchors. -/
def sr2fthOutPair (a0 a1 : Sr2HighAnchor) : Sr2fthPair :=
  ⟨![sr2fthOutside a0, sr2fthOutside a1], a0.x, a1.x⟩

section
variable {f : Fin 6} {grouped : Bool} {a0 a1 : Sr2HighAnchor}

theorem sr2fth_anchor_ok
    (hk : (srCert2Fam f).kind = if grouped then .grouped a0 a1 else .individual a0 a1) :
    ∀ row ∈ [a0, a1], Sr2HighAnchorOK sr2LSlack sr2LBillCap srCert2 grouped row := by
  intro row hrow
  have key : ∀ side : Bool, sr2LAnchorLog srCert2 (srCert2Fam f).kind side =
      sr2LHighAnchorLog srCert2 grouped (if side then a1 else a0) := by
    intro side; rw [hk]; cases grouped <;> rfl
  refine sr2LS_highAnchor_sound sr2LSlack_pos (Sr2fthSub.ok ?_)
  rcases List.mem_cons.1 hrow with rfl | h
  · exact ⟨f, false, by rw [key]; exact List.infix_refl _⟩
  · rcases List.mem_singleton.1 h with rfl
    exact ⟨f, true, by rw [key]; exact List.infix_refl _⟩

theorem sr2fth_rootBlk_ok
    (hk : (srCert2Fam f).kind = if grouped then .grouped a0 a1 else .individual a0 a1)
    {row : Sr2HighAnchor} (hrow : row ∈ [a0, a1]) : Sr2BlockOK (sr2fthRootBlk grouped row) :=
  ⟨rfl, rfl, rfl, (sr2fth_highLog_sub hk row hrow).ok⟩

theorem sr2fth_rootBlk_gate (hcap : Sr2CapBridgeOK)
    (hk : (srCert2Fam f).kind = if grouped then .grouped a0 a1 else .individual a0 a1)
    {row : Sr2HighAnchor} (hrow : row ∈ [a0, a1]) : Sr2laGateOK (sr2fthRootBlk grouped row) :=
  sr2fth_gate_of_sub hcap (sr2fth_highLog_sub hk row hrow)

theorem sr2fth_outPair_ok
    (hk : (srCert2Fam f).kind = if grouped then .grouped a0 a1 else .individual a0 a1)
    (hlt : a0.x < a1.x) (hw : a1.w = a0.w) (hell : a1.outside.ell = a0.outside.ell)
    (ht0 : a0.outside.terminal = .formula) (ht1 : a1.outside.terminal = .formula) :
    Sr2fthPairOK (sr2fthOutPair a0 a1) := by
  refine ⟨hlt, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩ <;> fin_cases j
  · exact Sr2fthSub.trans (sr2fth_outside_infix a0 grouped)
      (sr2fth_highLog_sub hk a0 (List.mem_cons_self ..))
  · exact Sr2fthSub.trans (sr2fth_outside_infix a1 grouped)
      (sr2fth_highLog_sub hk a1 (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  · rfl
  · exact hw
  · rfl
  · exact hell
  · exact ht0
  · exact ht1

theorem sr2fth_inPair_ok
    (hk : (srCert2Fam f).kind = if true then .grouped a0 a1 else .individual a0 a1)
    (hin0 : a0.inside = some (sr2fthInsBr a0)) (hin1 : a1.inside = some (sr2fthInsBr a1))
    (hlt : a0.x < a1.x) (hw : a1.w = a0.w)
    (hell : (sr2fthInsBr a1).ell = (sr2fthInsBr a0).ell)
    (ht0 : (sr2fthInsBr a0).terminal = .formula) (ht1 : (sr2fthInsBr a1).terminal = .formula) :
    Sr2fthPairOK (sr2fthInPair a0 a1) := by
  refine ⟨hlt, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩ <;> fin_cases j
  · exact Sr2fthSub.trans (sr2fth_inside_infix a0 _ hin0)
      (sr2fth_highLog_sub hk a0 (List.mem_cons_self ..))
  · exact Sr2fthSub.trans (sr2fth_inside_infix a1 _ hin1)
      (sr2fth_highLog_sub hk a1 (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  · rfl
  · exact hw
  · rfl
  · exact hell
  · exact ht0
  · exact ht1

end

/-! ## Family 5 (grouped) -/

/-- Populations of family 5: inside (`p = 0`) and outside. -/
def sr2fthPp5 (p : ℕ) : Sr2fthPair :=
  if p = 0 then sr2fthInPair srCert2Fam5A0 srCert2Fam5A1
  else sr2fthOutPair srCert2Fam5A0 srCert2Fam5A1

theorem sr2fth_kind5 : (srCert2Fam 4).kind =
    if true then .grouped srCert2Fam5A0 srCert2Fam5A1 else .individual srCert2Fam5A0 srCert2Fam5A1 :=
  rfl

set_option maxRecDepth 100000 in
theorem sr2fth_pair5 : ∀ p < 2, Sr2fthPairOK (sr2fthPp5 p) := by
  intro p hp
  interval_cases p
  · exact sr2fth_inPair_ok sr2fth_kind5 rfl rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact sr2fth_outPair_ok sr2fth_kind5 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem sr2fth_root5 (hcap : Sr2CapBridgeOK) :
    Sr2fthRootFam 4 true srCert2Fam5A0 srCert2Fam5A1 sr2fthPp5 2 where
  ok0 := sr2fth_anchor_ok sr2fth_kind5 _ (List.mem_cons_self ..)
  ok1 := sr2fth_anchor_ok sr2fth_kind5 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  x0 := by decide +kernel
  x1 := by decide +kernel
  w0 := by decide +kernel
  w1 := by decide +kernel
  d0 := by decide +kernel
  d1 := by decide +kernel
  lt := by decide +kernel
  stop := by decide +kernel
  wc := by decide +kernel
  blk := fun j => by
    fin_cases j
    · exact sr2fth_rootBlk_ok sr2fth_kind5 (List.mem_cons_self ..)
    · exact sr2fth_rootBlk_ok sr2fth_kind5 (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  gate := fun j => by
    fin_cases j
    · exact sr2fth_rootBlk_gate hcap sr2fth_kind5 (List.mem_cons_self ..)
    · exact sr2fth_rootBlk_gate hcap sr2fth_kind5
        (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  np_eq := by decide +kernel
  pop := by decide +kernel
  pair := sr2fth_pair5
  px0 := fun p => by unfold sr2fthPp5; split <;> rfl
  px1 := fun p => by unfold sr2fthPp5; split <;> rfl
  gs := by
    intro p hp j
    interval_cases p <;> fin_cases j <;> exact ⟨rfl, rfl, rfl⟩
  big := by
    intro p hp
    interval_cases p <;> (unfold Sr2fthBig; decide +kernel)

set_option maxRecDepth 100000 in
theorem sr2fth_num5 : ∀ p < 2, Sr2fthNum (sr2fthPp5 p) := by
  intro p hp
  interval_cases p <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


/-! ## Family 6 (individual) -/

/-- Population of family 6: outside. -/
def sr2fthPp6 (_ : ℕ) : Sr2fthPair := sr2fthOutPair srCert2Fam6A0 srCert2Fam6A1

theorem sr2fth_kind6 : (srCert2Fam 5).kind =
    if false then .grouped srCert2Fam6A0 srCert2Fam6A1 else .individual srCert2Fam6A0 srCert2Fam6A1 :=
  rfl

set_option maxRecDepth 100000 in
theorem sr2fth_pair6 : ∀ p < 1, Sr2fthPairOK (sr2fthPp6 p) := fun _ _ =>
  sr2fth_outPair_ok sr2fth_kind6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem sr2fth_root6 (hcap : Sr2CapBridgeOK) :
    Sr2fthRootFam 5 false srCert2Fam6A0 srCert2Fam6A1 sr2fthPp6 1 where
  ok0 := sr2fth_anchor_ok sr2fth_kind6 _ (List.mem_cons_self ..)
  ok1 := sr2fth_anchor_ok sr2fth_kind6 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  x0 := by decide +kernel
  x1 := by decide +kernel
  w0 := by decide +kernel
  w1 := by decide +kernel
  d0 := by decide +kernel
  d1 := by decide +kernel
  lt := by decide +kernel
  stop := by decide +kernel
  wc := by decide +kernel
  blk := fun j => by
    fin_cases j
    · exact sr2fth_rootBlk_ok sr2fth_kind6 (List.mem_cons_self ..)
    · exact sr2fth_rootBlk_ok sr2fth_kind6 (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  gate := fun j => by
    fin_cases j
    · exact sr2fth_rootBlk_gate hcap sr2fth_kind6 (List.mem_cons_self ..)
    · exact sr2fth_rootBlk_gate hcap sr2fth_kind6
        (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  np_eq := by decide +kernel
  pop := by decide +kernel
  pair := sr2fth_pair6
  px0 := fun _ => rfl
  px1 := fun _ => rfl
  gs := by
    intro p hp j
    fin_cases j <;> exact ⟨rfl, rfl, rfl⟩
  big := fun _ _ => by unfold sr2fthPp6 Sr2fthBig; decide +kernel

set_option maxRecDepth 100000 in
theorem sr2fth_num6 : ∀ p < 1, Sr2fthNum (sr2fthPp6 p) := fun _ _ =>
  show Sr2fthNum (sr2fthOutPair srCert2Fam6A0 srCert2Fam6A1) from
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩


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
# Shared-rows 2.8532298: rational expressions for the family trees (`ModSr2FamTreeTE`)

A small language `Sr2fteE` of rational expressions (constants, variables, `+ − ×`, `/`, `max`,
`min`), compiled to decision trees with ratio leaves:

* `sr2fteC e : Sr2fpDL (Sr2fthQP × Sr2fthQP)`; where the divisors are nonzero (`Df`) the
  selected leaf `(n, d)` has `d > 0` and `n / d = e` (`sr2fte_comp_ok`);
* `sr2fteT e : Sr2fpDL Sr2fsRat` (integer ratio leaves): `Sr2fthQV (sr2fteT e) xs (e.eval ρ)`
  (`sr2fte_QV`), so spec trees (`Sr2fsOK`) and weight trees (`Sr2flOK`) are written as
  expressions;
* `sr2fteTest e pos neg`: a decision on the sign of `e` (`sr2fte_test_eval`), for routes;
* `Sr2fteSpec S m`: expressions for the seven exponents of a node family, giving
  `Sr2SpecImpl` (`sr2fte_specImpl`); `sr2fte_lamImpl` gives `Sr2LamImpl` from weight
  expressions.
-/

namespace APSPResearch.Modular.SharedRows

/-! ## Binding decision trees -/

/-- Substitute a tree at every leaf. -/
def Sr2fpDL.sr2fteBind {α β : Type} : Sr2fpDL α → (α → Sr2fpDL β) → Sr2fpDL β
  | .leaf a, f => f a
  | .test g pos neg, f => .test g (pos.sr2fteBind f) (neg.sr2fteBind f)
  | .ptest c lt ge, f => .ptest c (lt.sr2fteBind f) (ge.sr2fteBind f)

theorem sr2fte_bind_eval {α β γ : Type} [CommRing γ] [LinearOrder γ] (ρ : ℕ → γ) (p : ℕ)
    (t : Sr2fpDL α) (f : α → Sr2fpDL β) :
    (t.sr2fteBind f).eval ρ p = (f (t.eval ρ p)).eval ρ p := by
  induction t with
  | leaf a => rfl
  | test g pos neg ihp ihn =>
    simp only [Sr2fpDL.sr2fteBind, Sr2fpDL.eval]; split_ifs <;> assumption
  | ptest c lt ge ihl ihg =>
    simp only [Sr2fpDL.sr2fteBind, Sr2fpDL.eval]; split_ifs <;> assumption

/-! ## Expressions -/

/-- Rational expressions. -/
inductive Sr2fteE : Type
  | c (q : ℚ)
  | v (i : ℕ)
  | add (a b : Sr2fteE)
  | sub (a b : Sr2fteE)
  | mul (a b : Sr2fteE)
  | div (a b : Sr2fteE)
  | max (a b : Sr2fteE)
  | min (a b : Sr2fteE)

namespace Sr2fteE

/-- Value. -/
def eval (ρ : ℕ → ℚ) : Sr2fteE → ℚ
  | c q => q
  | v i => ρ i
  | add a b => a.eval ρ + b.eval ρ
  | sub a b => a.eval ρ - b.eval ρ
  | mul a b => a.eval ρ * b.eval ρ
  | div a b => a.eval ρ / b.eval ρ
  | max a b => Max.max (a.eval ρ) (b.eval ρ)
  | min a b => Min.min (a.eval ρ) (b.eval ρ)

/-- Every divisor is nonzero. -/
def Df (ρ : ℕ → ℚ) : Sr2fteE → Prop
  | c _ => True
  | v _ => True
  | add a b => a.Df ρ ∧ b.Df ρ
  | sub a b => a.Df ρ ∧ b.Df ρ
  | mul a b => a.Df ρ ∧ b.Df ρ
  | div a b => a.Df ρ ∧ b.Df ρ ∧ b.eval ρ ≠ 0
  | max a b => a.Df ρ ∧ b.Df ρ
  | min a b => a.Df ρ ∧ b.Df ρ

end Sr2fteE

open Sr2fteE

/-- Ratio leaf `(n, d)` of rational polynomials. -/
abbrev Sr2fteR := Sr2fthQP × Sr2fthQP

/-- Compilation to a tree of ratio leaves. -/
def sr2fteC : Sr2fteE → Sr2fpDL Sr2fteR
  | .c q => .leaf (.c q, .c 1)
  | .v i => .leaf (.v i, .c 1)
  | .add a b => (sr2fteC a).sr2fteBind fun A => (sr2fteC b).sr2fteBind fun B =>
      .leaf (.add (.mul A.1 B.2) (.mul B.1 A.2), .mul A.2 B.2)
  | .sub a b => (sr2fteC a).sr2fteBind fun A => (sr2fteC b).sr2fteBind fun B =>
      .leaf (.sub (.mul A.1 B.2) (.mul B.1 A.2), .mul A.2 B.2)
  | .mul a b => (sr2fteC a).sr2fteBind fun A => (sr2fteC b).sr2fteBind fun B =>
      .leaf (.mul A.1 B.1, .mul A.2 B.2)
  | .div a b => (sr2fteC a).sr2fteBind fun A => (sr2fteC b).sr2fteBind fun B =>
      sr2fthTest B.1 (.leaf (.mul A.1 B.2, .mul A.2 B.1))
        (.leaf (.sub (.c 0) (.mul A.1 B.2), .sub (.c 0) (.mul A.2 B.1)))
  | .max a b => (sr2fteC a).sr2fteBind fun A => (sr2fteC b).sr2fteBind fun B =>
      sr2fthTest (.sub (.mul A.1 B.2) (.mul B.1 A.2)) (.leaf A) (.leaf B)
  | .min a b => (sr2fteC a).sr2fteBind fun A => (sr2fteC b).sr2fteBind fun B =>
      sr2fthTest (.sub (.mul B.1 A.2) (.mul A.1 B.2)) (.leaf A) (.leaf B)

/-- The selected leaf is a positive-denominator ratio with the value of the expression. -/
def Sr2fteGood (ρ : ℕ → ℚ) (r : Sr2fteR) (x : ℚ) : Prop :=
  0 < r.2.eval ρ ∧ r.1.eval ρ / r.2.eval ρ = x

theorem sr2fte_comp_ok (ρ : ℕ → ℚ) (p : ℕ) :
    ∀ e : Sr2fteE, e.Df ρ → Sr2fteGood ρ ((sr2fteC e).eval ρ p) (e.eval ρ)
  | .c q, _ => ⟨by simp [sr2fteC, Sr2fpDL.eval, Sr2fthQP.eval], by simp [Sr2fthQP.eval, sr2fteC, Sr2fpDL.eval, eval]⟩
  | .v i, _ => ⟨by simp [sr2fteC, Sr2fpDL.eval, Sr2fthQP.eval],
      by simp [Sr2fthQP.eval, sr2fteC, Sr2fpDL.eval, eval]⟩
  | .add a b, ⟨ha, hb⟩ => by
    obtain ⟨d1, e1⟩ := sr2fte_comp_ok ρ p a ha
    obtain ⟨d2, e2⟩ := sr2fte_comp_ok ρ p b hb
    simp only [sr2fteC, sr2fte_bind_eval, Sr2fpDL.eval, Sr2fteGood, Sr2fthQP.eval, eval]
    refine ⟨mul_pos d1 d2, ?_⟩
    rw [← e1, ← e2]; field_simp
  | .sub a b, ⟨ha, hb⟩ => by
    obtain ⟨d1, e1⟩ := sr2fte_comp_ok ρ p a ha
    obtain ⟨d2, e2⟩ := sr2fte_comp_ok ρ p b hb
    simp only [sr2fteC, sr2fte_bind_eval, Sr2fpDL.eval, Sr2fteGood, Sr2fthQP.eval, eval]
    refine ⟨mul_pos d1 d2, ?_⟩
    rw [← e1, ← e2]; field_simp
  | .mul a b, ⟨ha, hb⟩ => by
    obtain ⟨d1, e1⟩ := sr2fte_comp_ok ρ p a ha
    obtain ⟨d2, e2⟩ := sr2fte_comp_ok ρ p b hb
    simp only [sr2fteC, sr2fte_bind_eval, Sr2fpDL.eval, Sr2fteGood, Sr2fthQP.eval, eval]
    refine ⟨mul_pos d1 d2, ?_⟩
    rw [← e1, ← e2]; field_simp
  | .div a b, ⟨ha, hb, hne⟩ => by
    obtain ⟨d1, e1⟩ := sr2fte_comp_ok ρ p a ha
    obtain ⟨d2, e2⟩ := sr2fte_comp_ok ρ p b hb
    simp only [sr2fteC, sr2fte_bind_eval, sr2fth_test_eval, eval]
    set A := (sr2fteC a).eval ρ p
    set B := (sr2fteC b).eval ρ p
    have hB1 : B.1.eval ρ ≠ 0 := by
      intro h0; apply hne; rw [← e2, h0, zero_div]
    rw [← e1, ← e2]
    split_ifs with hlt
    · simp only [Sr2fpDL.eval, Sr2fteGood, Sr2fthQP.eval]
      refine ⟨by nlinarith, ?_⟩
      field_simp
      ring
    · have hpos : 0 < B.1.eval ρ := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hB1)
      simp only [Sr2fpDL.eval, Sr2fteGood, Sr2fthQP.eval]
      refine ⟨mul_pos d1 hpos, ?_⟩
      field_simp
  | .max a b, ⟨ha, hb⟩ => by
    obtain ⟨d1, e1⟩ := sr2fte_comp_ok ρ p a ha
    obtain ⟨d2, e2⟩ := sr2fte_comp_ok ρ p b hb
    simp only [sr2fteC, sr2fte_bind_eval, sr2fth_test_eval, eval]
    set A := (sr2fteC a).eval ρ p
    set B := (sr2fteC b).eval ρ p
    have k1 : ∀ (x y z w : ℚ), 0 < y → 0 < w → (x * w - z * y < 0 → x / y ≤ z / w) ∧
        (¬ x * w - z * y < 0 → z / w ≤ x / y) := by
      intro x y z w hy hw
      constructor
      · intro h; rw [div_le_div_iff₀ hy hw]; linarith
      · intro h; rw [div_le_div_iff₀ hw hy]; linarith
    by_cases hlt : (Sr2fthQP.sub (.mul A.1 B.2) (.mul B.1 A.2)).eval ρ < 0
    · rw [if_pos hlt]
      refine ⟨d2, ?_⟩
      simp only [Sr2fpDL.eval]
      simp only [Sr2fthQP.eval] at hlt
      rw [← e1, ← e2, max_eq_right ((k1 _ _ _ _ d1 d2).1 hlt)]
    · rw [if_neg hlt]
      refine ⟨d1, ?_⟩
      simp only [Sr2fpDL.eval]
      simp only [Sr2fthQP.eval] at hlt
      rw [← e1, ← e2, max_eq_left ((k1 _ _ _ _ d1 d2).2 hlt)]
  | .min a b, ⟨ha, hb⟩ => by
    obtain ⟨d1, e1⟩ := sr2fte_comp_ok ρ p a ha
    obtain ⟨d2, e2⟩ := sr2fte_comp_ok ρ p b hb
    simp only [sr2fteC, sr2fte_bind_eval, sr2fth_test_eval, eval]
    set A := (sr2fteC a).eval ρ p
    set B := (sr2fteC b).eval ρ p
    have k1 : ∀ (x y z w : ℚ), 0 < y → 0 < w → (x * w - z * y < 0 → x / y ≤ z / w) ∧
        (¬ x * w - z * y < 0 → z / w ≤ x / y) := by
      intro x y z w hy hw
      constructor
      · intro h; rw [div_le_div_iff₀ hy hw]; linarith
      · intro h; rw [div_le_div_iff₀ hw hy]; linarith
    by_cases hlt : (Sr2fthQP.sub (.mul B.1 A.2) (.mul A.1 B.2)).eval ρ < 0
    · rw [if_pos hlt]
      refine ⟨d2, ?_⟩
      simp only [Sr2fpDL.eval]
      simp only [Sr2fthQP.eval] at hlt
      rw [← e1, ← e2, min_eq_right ((k1 _ _ _ _ d2 d1).1 hlt)]
    · rw [if_neg hlt]
      refine ⟨d1, ?_⟩
      simp only [Sr2fpDL.eval]
      simp only [Sr2fthQP.eval] at hlt
      rw [← e1, ← e2, min_eq_left ((k1 _ _ _ _ d2 d1).2 hlt)]

/-! ## Integer ratio trees -/

/-- Integer ratio leaf of a rational ratio. -/
def sr2fteZ (r : Sr2fteR) : Sr2fsRat :=
  (.mul r.1.toZ.1 (.const (r.2.toZ.2 : ℤ)), .mul r.2.toZ.1 (.const (r.1.toZ.2 : ℤ)))

/-- The integer ratio tree of an expression. -/
def sr2fteT (e : Sr2fteE) : Sr2fpDL Sr2fsRat := (sr2fteC e).map sr2fteZ

theorem sr2fte_QV {e : Sr2fteE} {xs : List ℚ} (h : e.Df (sr2fsRho xs)) :
    Sr2fthQV (sr2fteT e) xs (e.eval (sr2fsRho xs)) := by
  obtain ⟨hd, he⟩ := sr2fte_comp_ok (sr2fsRho xs) 0 e h
  set r := (sr2fteC e).eval (sr2fsRho xs) 0
  obtain ⟨hpn, hen⟩ := Sr2fthQP.toZ_spec (sr2fsRho xs) r.1
  obtain ⟨hpd, hed⟩ := Sr2fthQP.toZ_spec (sr2fsRho xs) r.2
  have hpn' : (0 : ℚ) < r.1.toZ.2 := by exact_mod_cast hpn
  have hpd' : (0 : ℚ) < r.2.toZ.2 := by exact_mod_cast hpd
  have ev : (sr2fteT e).eval (sr2fsRho xs) 0 = sr2fteZ r := by
    simp only [sr2fteT, Sr2fpDL.eval_map, r]
  refine ⟨?_, ?_⟩
  · simp only [sr2fsVal, ev, sr2fteZ, Sr2fpPoly.eval, hen, hed, Int.cast_natCast]
    rw [← he]; field_simp
  · simp only [sr2fsDen, ev, sr2fteZ, Sr2fpPoly.eval, hed, Int.cast_natCast]
    positivity

/-- A decision on the sign of an expression: `pos` when `e ≥ 0`. -/
def sr2fteTest {α : Type} (e : Sr2fteE) (pos neg : Sr2fpDL α) : Sr2fpDL α :=
  (sr2fteC e).sr2fteBind fun r => sr2fthTest r.1 pos neg

theorem sr2fte_test_eval {α : Type} (ρ : ℕ → ℚ) (p : ℕ) {e : Sr2fteE} (h : e.Df ρ)
    (pos neg : Sr2fpDL α) :
    (sr2fteTest e pos neg).eval ρ p = if e.eval ρ < 0 then neg.eval ρ p else pos.eval ρ p := by
  obtain ⟨hd, he⟩ := sr2fte_comp_ok ρ p e h
  simp only [sr2fteTest, sr2fte_bind_eval, sr2fth_test_eval]
  rw [← he]
  congr 1
  exact propext ⟨fun h => div_neg_of_neg_of_pos h hd,
    fun h => by by_contra hc; push Not at hc; exact absurd h (not_lt.2 (div_nonneg hc hd.le))⟩

/-! ## Sums and mixtures -/

/-- Sum of a list of expressions. -/
def sr2fteSum : List Sr2fteE → Sr2fteE
  | [] => .c 0
  | e :: es => .add e (sr2fteSum es)

theorem sr2fte_sum_eval (ρ : ℕ → ℚ) : ∀ l : List Sr2fteE,
    (sr2fteSum l).eval ρ = (l.map (Sr2fteE.eval ρ)).sum
  | [] => by simp [sr2fteSum, Sr2fteE.eval]
  | e :: es => by simp [sr2fteSum, Sr2fteE.eval, sr2fte_sum_eval ρ es]

theorem sr2fte_sum_df (ρ : ℕ → ℚ) : ∀ l : List Sr2fteE, (∀ e ∈ l, e.Df ρ) → (sr2fteSum l).Df ρ
  | [], _ => trivial
  | e :: es, h => ⟨h e (List.mem_cons_self ..),
      sr2fte_sum_df ρ es fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- The mixture `Σ_j λ_j a_j` with expression weights and constant values. -/
def sr2fteMix {n : ℕ} (lam : Fin n → Sr2fteE) (a : Fin n → ℚ) : Sr2fteE :=
  sr2fteSum (List.ofFn fun j => .mul (lam j) (.c (a j)))

theorem sr2fte_mix_eval {n : ℕ} (ρ : ℕ → ℚ) (lam : Fin n → Sr2fteE) (a : Fin n → ℚ) :
    (sr2fteMix lam a).eval ρ = ∑ j, (lam j).eval ρ * a j := by
  simp only [sr2fteMix, sr2fte_sum_eval, List.map_ofFn, List.sum_ofFn]
  rfl

theorem sr2fte_mix_df {n : ℕ} {ρ : ℕ → ℚ} {lam : Fin n → Sr2fteE} (h : ∀ j, (lam j).Df ρ)
    (a : Fin n → ℚ) : (sr2fteMix lam a).Df ρ := by
  refine sr2fte_sum_df ρ _ fun e he => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 he
  exact ⟨h j, trivial⟩

/-! ## Node families described by expressions -/

/-- Expressions for the seven exponents of a node family of arity `m`, valid at every
valuation that agrees with the parameters. -/
structure Sr2fteSpec (S : Sr2NodeSpec) (m : ℕ) where
  R : Sr2fteE
  A : Sr2fteE
  B : Sr2fteE
  X : Sr2fteE
  G : Sr2fteE
  w : Sr2fteE
  d : Sr2fteE
  ok : ∀ xs, S.dom xs → xs.length = m ∧
    R.Df (sr2fsRho xs) ∧ R.eval (sr2fsRho xs) = (S.st xs).R ∧
    A.Df (sr2fsRho xs) ∧ A.eval (sr2fsRho xs) = (S.st xs).A ∧
    B.Df (sr2fsRho xs) ∧ B.eval (sr2fsRho xs) = (S.st xs).B ∧
    X.Df (sr2fsRho xs) ∧ X.eval (sr2fsRho xs) = (S.st xs).X ∧
    G.Df (sr2fsRho xs) ∧ G.eval (sr2fsRho xs) = (S.st xs).G ∧
    w.Df (sr2fsRho xs) ∧ w.eval (sr2fsRho xs) = S.w xs ∧
    d.Df (sr2fsRho xs) ∧ d.eval (sr2fsRho xs) = S.d xs

/-- The spec trees of an expression spec. -/
def Sr2fteSpec.trees {S : Sr2NodeSpec} {m : ℕ} (F : Sr2fteSpec S m) : Sr2fsTrees :=
  ⟨sr2fteT F.R, sr2fteT F.A, sr2fteT F.B, sr2fteT F.X, sr2fteT F.G, sr2fteT F.w, sr2fteT F.d⟩

theorem Sr2fteSpec.arity {S : Sr2NodeSpec} {m : ℕ} (F : Sr2fteSpec S m) : Sr2Arity S m :=
  fun xs hx => (F.ok xs hx).1

theorem Sr2fteSpec.fsOK {S : Sr2NodeSpec} {m : ℕ} (F : Sr2fteSpec S m) (hbd : Sr2DomBd S) :
    Sr2fsOK S m F.trees := by
  refine sr2fth_fsOK _ hbd fun xs hx => ?_
  obtain ⟨-, h1, e1, h2, e2, h3, e3, h4, e4, h5, e5, h6, e6, h7, e7⟩ := F.ok xs hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← e1]; exact sr2fte_QV h1
  · rw [← e2]; exact sr2fte_QV h2
  · rw [← e3]; exact sr2fte_QV h3
  · rw [← e4]; exact sr2fte_QV h4
  · rw [← e5]; exact sr2fte_QV h5
  · rw [← e6]; exact sr2fte_QV h6
  · rw [← e7]; exact sr2fte_QV h7

theorem Sr2fteSpec.specImpl {S : Sr2NodeSpec} {m : ℕ} (F : Sr2fteSpec S m) (hbd : Sr2DomBd S) :
    Sr2SpecImpl S m :=
  sr2fs_specImpl _ (F.fsOK hbd)

/-- `Sr2LamImpl` from weight expressions. -/
theorem sr2fte_lamImpl {S : Sr2NodeSpec} {L : Sr2LaySpec} {m : ℕ} (lam : Fin L.nb → Sr2fteE)
    (hbd : Sr2DomBd S) (hL : Sr2LaySpecOK S L)
    (h : ∀ xs, S.dom xs → ∀ j, (lam j).Df (sr2fsRho xs) ∧
      (lam j).eval (sr2fsRho xs) = L.lam xs j) : Sr2LamImpl S L m :=
  sr2fl_lamImpl (fun j => sr2fteT (lam j)) (sr2fl_ok_of_QV hbd hL fun xs hx j => by
    rw [← (h xs hx j).2]; exact sr2fte_QV (h xs hx j).1)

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
# Shared-rows 2.8532298: generic mixture nodes of the turn trees (`ModSr2FamTreeTM`)

Building blocks for the schedule trees of the turn families (`sr2fs_tree_fam1..4`), generic in
the layout:

* `Sr2ftmLamE dom L m lamE`: weight expressions of a layout (valid at every valuation agreeing
  with the parameters); `sr2ftmSpecE` turns them into expressions for the generic node family
  `sr2ftSpec dom L` (constant blocks), so `Sr2SpecImpl` and `Sr2LamImpl` follow;
* `sr2ftm_Fle`: `F ≤ 3` of a convex mixture from the blocks;
* `sr2ftmB`, `sr2ftm_ret`: the generic intercepts `Σ λ_j (d_j − gain_j) + 3σ/4` and the
  return (6);
* `sr2ftmDcl m S L p`: the **direct child leaf** of population `p` of a step `(S, L)`: direct
  lookup at the unswapped child, parameters `xs ++ [s]` (`s` = total crossing rate), saving
  `G + s`. `sr2ftm_dcl_kid` proves the route conditions when the requirement is at most the
  child's `G`; `sr2ftmDclE` gives its expressions under a mixture node;
* `Sr2ftmLN L`: a layout of visible **last** products (certificate pieces), and
  `sr2ftm_LN_treeOK`: its step over the direct child leaf is an OK tree.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## Weight expressions and the mixture spec -/

/-- Weight expressions of a layout on a domain of arity `m`. -/
def Sr2ftmLamE (dom : List ℚ → Prop) (L : Sr2LaySpec) (m : ℕ) (lamE : Fin L.nb → Sr2fteE) :
    Prop :=
  ∀ xs, dom xs → xs.length = m ∧ ∀ ρ : ℕ → ℚ, (∀ i < m, ρ i = xs.getD i 0) →
    ∀ j, (lamE j).Df ρ ∧ (lamE j).eval ρ = L.lam xs j

theorem sr2ftm_rho_app {xs : List ℚ} {m : ℕ} (hm : xs.length = m) (s : ℚ) :
    ∀ i < m, sr2fsRho (xs ++ [s]) i = xs.getD i 0 := by
  intro i hi
  simp only [sr2fsRho, List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < xs.length by omega)]

theorem sr2ftm_rho_last {xs : List ℚ} {m : ℕ} (hm : xs.length = m) (s : ℚ) :
    sr2fsRho (xs ++ [s]) m = s := by
  subst hm; simp [sr2fsRho, List.getD_eq_getElem?_getD]

theorem sr2ftm_take {xs : List ℚ} {m : ℕ} (hm : xs.length = m) (s : ℚ) : (xs ++ [s]).take m = xs := by
  subst hm; simp

theorem sr2ftm_getD_last {xs : List ℚ} {m : ℕ} (hm : xs.length = m) (s : ℚ) :
    (xs ++ [s]).getD m 0 = s := by
  subst hm; simp [List.getD_eq_getElem?_getD]

theorem sr2ftm_mix_eval {dom : List ℚ → Prop} {L : Sr2LaySpec} {m : ℕ} {lamE : Fin L.nb → Sr2fteE}
    (h : Sr2ftmLamE dom L m lamE) {xs : List ℚ} (hx : dom xs) {ρ : ℕ → ℚ}
    (hρ : ∀ i < m, ρ i = xs.getD i 0) (a : Fin L.nb → ℚ) :
    (sr2fteMix lamE a).Df ρ ∧ (sr2fteMix lamE a).eval ρ = L.mix xs a := by
  have h' := (h xs hx).2 ρ hρ
  refine ⟨sr2fte_mix_df (fun j => (h' j).1) a, ?_⟩
  rw [sr2fte_mix_eval]
  simp only [Sr2LaySpec.mix, (h' _).2]

/-- Expressions of the generic node family of a layout with weight expressions. -/
def sr2ftmSpecE {dom : List ℚ → Prop} {L : Sr2LaySpec} {m : ℕ} {lamE : Fin L.nb → Sr2fteE}
    (h : Sr2ftmLamE dom L m lamE) : Sr2fteSpec (sr2ftSpec dom L) m where
  R := sr2fteMix lamE fun j => (L.blk j).s.R
  A := sr2fteMix lamE fun j => (L.blk j).s.A
  B := sr2fteMix lamE fun j => (L.blk j).s.B
  X := sr2fteMix lamE fun j => (L.blk j).s.X
  G := sr2fteMix lamE fun j => (L.blk j).s.G
  w := sr2fteMix lamE fun j => (L.blk j).w
  d := sr2fteMix lamE fun j => (L.blk j).d
  ok := by
    intro xs hx
    have M := sr2ftm_mix_eval h hx (ρ := sr2fsRho xs) (fun _ _ => rfl)
    exact ⟨(h xs hx).1, (M _).1, (M _).2, (M _).1, (M _).2, (M _).1, (M _).2, (M _).1, (M _).2,
      (M _).1, (M _).2, (M _).1, (M _).2, (M _).1, (M _).2⟩

/-! ## `F ≤ 3`, intercepts and return -/

theorem sr2ftm_Fle {dom : List ℚ → Prop} {L : Sr2LaySpec}
    (hc : ∀ xs, dom xs → Sr2ftConvex (L.lam xs)) (hF : ∀ j, sr2fsF (L.blk j).s ≤ 3) :
    Sr2StepFBound (sr2ftSpec dom L) := by
  intro xs hx
  have := sr2ft_mix_le (hc xs hx).nonneg (a := fun j => sr2fsF (L.blk j).s) (b := fun _ => 3) hF
  rw [sr2ft_mix_const (hc xs hx)] at this
  show L.mix xs _ + L.mix xs _ + L.mix xs _ ≤ 3
  simp only [Sr2LaySpec.mix, ← sr2ft_mix_add]
  simpa only [sr2fsF] using this

/-- Generic intercepts `b p α xs = Σ_j λ_j (d_j − gain_{j,p,α}) + 3σ/4`. -/
def sr2ftmB (L : Sr2LaySpec) (p α : ℕ) (xs : List ℚ) : ℚ :=
  (L.mix xs fun j => (L.blk j).d - (L.alt j p α).gain) + 3 * sr2LSlack / 4

theorem sr2ftm_ret {dom : List ℚ → Prop} (L : Sr2LaySpec) :
    ∀ xs, (sr2ftSpec dom L).dom xs → ∀ p < L.np, ∀ α < L.na p,
      (sr2ftSpec dom L).d xs + 3 * sr2LSlack / 4 ≤ sr2ftmB L p α xs + L.gain p α xs := by
  intro xs _ p _ α _
  simp only [sr2ftSpec, sr2ftmB, Sr2LaySpec.gain, Sr2LaySpec.mix]
  rw [add_right_comm, ← sr2ft_mix_add]
  simp only [sub_add_cancel, le_refl]

/-- The intercept is at most a mixture bound of the per-block returns. -/
theorem sr2ftm_B_le {L : Sr2LaySpec} {xs : List ℚ} (hc : Sr2ftConvex (L.lam xs)) {p α : ℕ}
    {c : Fin L.nb → ℚ} (h : ∀ j, (L.blk j).d + sr2LSlack ≤ c j + (L.alt j p α).gain) :
    sr2ftmB L p α xs + sr2LSlack / 4 ≤ L.mix xs c := by
  unfold sr2ftmB
  have h1 := sr2ft_mix_le hc.nonneg (a := fun j => (L.blk j).d - (L.alt j p α).gain + sr2LSlack)
    (b := c) fun j => by linarith [h j]
  simp only [sr2ft_mix_add, sr2ft_mix_const hc] at h1
  simp only [Sr2LaySpec.mix] at h1 ⊢
  linarith

/-! ## Crossing sums -/

theorem sr2ftm_exch_add (N a b : ℕ) :
    srExchRate N (a + b) = srExchRate N a + srExchRate N b := by
  unfold srExchRate; push_cast; ring

theorem sr2ftm_exch_nonneg (N e : ℕ) : 0 ≤ srExchRate N e := by
  unfold srExchRate; positivity

theorem sr2ftm_exch_sum (N : ℕ) : ∀ (l : List ℕ),
    srExchRate N l.sum = (l.map (srExchRate N)).sum
  | [] => by simp [srExchRate]
  | a :: l => by simp [sr2ftm_exch_add, sr2ftm_exch_sum N l]

theorem sr2ftm_sum_fin (f : ℕ → ℚ) : ∀ (σs : List ℕ) (n : ℕ), σs.length = n →
    ∑ j : Fin n, f (σs.getD j 0) = (σs.map f).sum := by
  intro σs n hn
  subst hn
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD]

/-- `Σ_j σ_j / L` over the blocks is the rate of the total crossing. -/
theorem sr2ftm_usig_one {L : Sr2LaySpec} {N p α : ℕ} {σs : List ℕ} (hσ : σs.length = L.nb)
    (hu : ∀ j, (L.alt j p α).u = 1) : L.usig N p α σs = srExchRate N σs.sum := by
  simp only [Sr2LaySpec.usig, hu, one_mul]
  rw [sr2ftm_sum_fin (srExchRate N) σs L.nb hσ, sr2ftm_exch_sum]

theorem sr2ftm_pad_self (c : Sr2Lists) : sr2stPad c c = 0 := by simp [sr2stPad]

/-! ## The direct child leaf -/

/-- The facts of `Sr2DirectOK` at a state, order and saving. -/
def Sr2ftmDirF (s : Sr2Lists) (w d : ℚ) : Prop :=
  0 ≤ s.R ∧ 0 ≤ s.X ∧ s.X ≤ s.A ∧ 0 ≤ s.G ∧ s.G ≤ s.A ∧ s.G ≤ s.B ∧ 0 ≤ w ∧ w ≤ 1 ∧ d ≤ s.G

/-- The unswapped child of population `p` at parameters `xs` and crossing rate `s`. -/
def sr2ftmChildAt (S : Sr2NodeSpec) (L : Sr2LaySpec) (p : ℕ) (xs : List ℚ) (s : ℚ) : Sr2Lists :=
  (S.st xs).child (L.mix xs fun j => (L.pop j p).y) (L.mix xs fun j => (L.pop j p).t)
    ((S.st xs).G + s) false (L.mix xs fun j => (L.pop j p).r) (L.mix xs fun j => (L.pop j p).D)

/-- **Direct child leaf** of population `p` of a step `(S, L)` of arity `m`. -/
def sr2ftmDcl (m : ℕ) (S : Sr2NodeSpec) (L : Sr2LaySpec) (p : ℕ) : Sr2NodeSpec where
  dom ys := ∃ xs s, ys = xs ++ [s] ∧ xs.length = m ∧ S.dom xs ∧ 0 ≤ s ∧
    s ≤ (sr2ftmChildAt S L p xs s).A ∧
    Sr2ftmDirF (sr2ftmChildAt S L p xs s) (S.w xs) ((S.st xs).G + s)
  st ys := sr2ftmChildAt S L p (ys.take m) (ys.getD m 0)
  w ys := S.w (ys.take m)
  d ys := (S.st (ys.take m)).G + ys.getD m 0

theorem sr2ftm_dcl_direct (m : ℕ) (S : Sr2NodeSpec) (L : Sr2LaySpec) (p : ℕ) :
    Sr2DirectOK (sr2ftmDcl m S L p) := by
  rintro ys ⟨xs, s, rfl, hm, -, -, -, hF⟩
  simp only [sr2ftmDcl, sr2ftm_take hm, sr2ftm_getD_last hm]
  exact hF

theorem sr2ftm_dcl_arity (m : ℕ) (S : Sr2NodeSpec) (L : Sr2LaySpec) (p : ℕ) :
    Sr2Arity (sr2ftmDcl m S L p) (m + 1) := by
  rintro ys ⟨xs, s, rfl, hm, -⟩; simp [hm]

theorem sr2ftm_dcl_domBd {m : ℕ} {S : Sr2NodeSpec} {L : Sr2LaySpec} {p : ℕ} (hS : Sr2DomBd S)
    {A0 : ℚ} (hA : ∀ xs s, S.dom xs → (sr2ftmChildAt S L p xs s).A ≤ A0) :
    Sr2DomBd (sr2ftmDcl m S L p) := by
  obtain ⟨B, hB⟩ := hS
  refine ⟨max B A0, ?_⟩
  rintro ys ⟨xs, s, rfl, hm, hx, -, hsA, -⟩ y hy
  rcases List.mem_append.1 hy with hy | hy
  · exact le_max_of_le_left (hB xs hx y hy)
  · rw [List.mem_singleton.1 hy]
    exact le_max_of_le_right (hsA.trans (hA xs s hx))

/-- The kid conditions of `Sr2RouteOK` for a routed kid `K` at parameters `ys`, orientation `sw`. -/
def Sr2ftmKidOK (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ) (N : ℕ)
    (es σs : List ℕ) (p : ℕ) (K : Sr2NodeSpec) (ys : List ℚ) (sw : Bool) : Prop :=
  K.dom ys ∧ 0 ≤ (K.st ys).R ∧ K.w ys ≤ S.w (es.map (srExchRate N)) ∧
    Sr2KidRoom (K.st ys) (K.d ys) ∧
    ∃ α < L.na p,
      sr2fsF (K.st ys) - K.d ys + sr2stPad (sr2stChild S L N es σs p sw) (K.st ys) ≤
          sr2fsF (sr2stChild S L N es σs p sw) -
            (b p α (es.map (srExchRate N)) + L.usig N p α σs) ∧
        (K.w ys = S.w (es.map (srExchRate N)) ∨
          b p α (es.map (srExchRate N)) + L.usig N p α σs ≤ K.w ys)

theorem sr2ftm_dcl_eval {m : ℕ} {S : Sr2NodeSpec} {L : Sr2LaySpec} {p N : ℕ} {es σs : List ℕ}
    (hes : es.length = m) :
    (sr2ftmDcl m S L p).st ((es ++ [σs.sum]).map (srExchRate N)) =
      sr2stChild S L N es σs p false ∧
    (sr2ftmDcl m S L p).d ((es ++ [σs.sum]).map (srExchRate N)) =
      (S.st (es.map (srExchRate N))).G + srExchRate N σs.sum ∧
    (sr2ftmDcl m S L p).w ((es ++ [σs.sum]).map (srExchRate N)) = S.w (es.map (srExchRate N)) ∧
    sr2ftmChildAt S L p (es.map (srExchRate N)) (srExchRate N σs.sum) =
      sr2stChild S L N es σs p false := by
  have hm : (es.map (srExchRate N)).length = m := by simp [hes]
  simp only [List.map_append, List.map_cons, List.map_nil, sr2ftmDcl, sr2ftm_take hm,
    sr2ftm_getD_last hm, sr2ftmChildAt, sr2stChild, and_self]

/-- **Route to the direct child leaf**: if the requirement is at most the child's `G`. -/
theorem sr2ftm_dcl_kid {m : ℕ} {S : Sr2NodeSpec} {L : Sr2LaySpec} {b : ℕ → ℕ → List ℚ → ℚ}
    {N p : ℕ} {es σs : List ℕ} (hes : es.length = m) (hdom : S.dom (es.map (srExchRate N)))
    (hr : ∀ j, (L.pop j p).r = 0)
    (hset : ∃ pa t k : ℚ, Sr2StateInv sr2LSlack (S.st (es.map (srExchRate N))) pa
      (S.w (es.map (srExchRate N))) (S.d (es.map (srExchRate N))) k t)
    (hR : 0 ≤ (sr2stChild S L N es σs p false).R)
    (hG : (sr2stChild S L N es σs p false).G ≤ (sr2stChild S L N es σs p false).B ∧
      (sr2stChild S L N es σs p false).G ≤ (sr2stChild S L N es σs p false).A)
    {α : ℕ} (hα : α < L.na p)
    (hreq : b p α (es.map (srExchRate N)) + L.usig N p α σs ≤
      (sr2stChild S L N es σs p false).G) :
    Sr2ftmKidOK S L b N es σs p (sr2ftmDcl m S L p) ((es ++ [σs.sum]).map (srExchRate N)) false := by
  obtain ⟨pa, t, k, hI⟩ := hset
  obtain ⟨hst, hdK, hwK, hcAt⟩ := sr2ftm_dcl_eval (S := S) (L := L) (p := p) (N := N) (σs := σs) hes
  have hm : (es.map (srExchRate N)).length = m := by simp [hes]
  have hr0 : (L.mix (es.map (srExchRate N)) fun j => (L.pop j p).r) = 0 := by
    simp [Sr2LaySpec.mix, hr]
  have hs0 := sr2ftm_exch_nonneg N σs.sum
  have cG : (sr2stChild S L N es σs p false).G =
      (S.st (es.map (srExchRate N))).G + srExchRate N σs.sum := by
    simp [sr2stChild, Sr2Lists.child]
  have cA : (sr2stChild S L N es σs p false).A = (S.st (es.map (srExchRate N))).A := by
    simp [sr2stChild, Sr2Lists.child, hr0]
  have cX : (sr2stChild S L N es σs p false).X = (S.st (es.map (srExchRate N))).X := by
    simp [sr2stChild, Sr2Lists.child, hr0]
  have hσ := sr2LSlack_pos
  have i1 := hI.X_nonneg; have i2 := hI.X_le; have i3 := hI.G_nonneg; have i4 := hI.w_lt
  have i5 := hI.A_gt
  refine ⟨⟨es.map (srExchRate N), srExchRate N σs.sum, by simp, hm, hdom, hs0, ?_, ?_⟩, ?_, ?_,
    ?_, α, hα, ?_, Or.inl hwK⟩
  · rw [hcAt]; linarith [hG.2]
  · rw [hcAt]
    refine ⟨hR, by linarith, by linarith, by linarith, hG.2, hG.1, by linarith, by linarith, ?_⟩
    rw [cG]
  · rw [hst]; exact hR
  · rw [hwK]
  · rw [hst, hdK, ← cG]
    refine ⟨by linarith, hG.2, hG.1, by linarith, by linarith⟩
  · rw [hst, hdK, ← cG, sr2ftm_pad_self]; linarith

/-- Expressions of the direct child leaf of a mixture node with weight expressions. -/
def sr2ftmDclE {dom : List ℚ → Prop} {L : Sr2LaySpec} {m : ℕ} {lamE : Fin L.nb → Sr2fteE}
    (h : Sr2ftmLamE dom L m lamE) (p : ℕ) : Sr2fteSpec (sr2ftmDcl m (sr2ftSpec dom L) L p) (m + 1) :=
  { R := .sub (.add (.sub (sr2fteMix lamE fun j => (L.blk j).s.R) (sr2fteMix lamE fun j => (L.pop j p).t))
        (sr2fteMix lamE fun j => (L.blk j).s.G)) (.add (sr2fteMix lamE fun j => (L.blk j).s.G) (.v m))
    A := .add (sr2fteMix lamE fun j => (L.blk j).s.A) (sr2fteMix lamE fun j => (L.pop j p).r)
    B := .sub (.sub (sr2fteMix lamE fun j => (L.blk j).s.B) (sr2fteMix lamE fun j => (L.pop j p).y))
        (sr2fteMix lamE fun j => (L.pop j p).D)
    X := .add (sr2fteMix lamE fun j => (L.blk j).s.X) (sr2fteMix lamE fun j => (L.pop j p).r)
    G := .add (sr2fteMix lamE fun j => (L.blk j).s.G) (.v m)
    w := sr2fteMix lamE fun j => (L.blk j).w
    d := .add (sr2fteMix lamE fun j => (L.blk j).s.G) (.v m)
    ok := by
      rintro ys ⟨xs, s, rfl, hm, hx, -⟩
      have Mx := sr2ftm_mix_eval h hx (sr2ftm_rho_app hm s)
      have hv := sr2ftm_rho_last hm s
      refine ⟨by simp [hm], ?_⟩
      simp only [sr2ftmDcl, sr2ftmChildAt, sr2ftm_take hm, sr2ftm_getD_last hm, Sr2fteE.Df,
        Sr2fteE.eval, (Mx _).1, (Mx _).2, hv, Sr2Lists.child, sr2ftSpec, Sr2LaySpec.st,
        Bool.false_eq_true, ↓reduceIte, and_true, true_and] }

theorem sr2ftm_dcl_specImpl {dom : List ℚ → Prop} {L : Sr2LaySpec} {m : ℕ}
    {lamE : Fin L.nb → Sr2fteE} (h : Sr2ftmLamE dom L m lamE) (p : ℕ)
    (hbd : Sr2DomBd (sr2ftmDcl m (sr2ftSpec dom L) L p)) :
    Sr2SpecImpl (sr2ftmDcl m (sr2ftSpec dom L) L p) (m + 1) :=
  (sr2ftmDclE h p).specImpl hbd

/-! ## Route trees that pass the parameters on -/

theorem sr2ftm_getD_app (es σs : List ℕ) (t : ℕ) :
    (es ++ σs).getD (es.length + t) 0 = σs.getD t 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem sr2ftm_sum_range : ∀ σs : List ℕ,
    ∑ t ∈ Finset.range σs.length, σs.getD t 0 = σs.sum
  | [] => by simp
  | a :: l => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, sr2ftm_sum_range l, List.sum_cons]
    ring

/-- Outputs `es ++ [Σσ]` (`m` parameters, `nb` crossing counts). -/
def sr2ftmOuts (m nb : ℕ) : List Sr2fpPoly := (List.range m).map sr2fthOv ++ [sr2fthOs m nb]

theorem sr2ftm_outs_eval (L : ℕ) {es σs : List ℕ} {m nb : ℕ} (hes : es.length = m)
    (hσ : σs.length = nb) :
    (sr2ftmOuts m nb).map (fun t => (t.eval (sr2frEnv L es σs)).toNat) = es ++ [σs.sum] := by
  subst hes hσ
  simp only [sr2ftmOuts, List.map_append, List.map_map, List.map_cons, List.map_nil]
  congr 1
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, Function.comp, sr2fth_ov_eval]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < es.length by simpa using h1),
      List.getElem?_eq_getElem h2]
  · rw [sr2fth_os_eval]
    simp only [Int.toNat_natCast, List.cons.injEq, and_true]
    rw [Finset.sum_congr rfl fun t _ => sr2ftm_getD_app es σs t]
    exact sr2ftm_sum_range σs

/-- The route tree to kid `kid` with parameters `es ++ [Σσ]`, orientation `sw`. -/
def sr2ftmPassT {n : ℕ} (kid : Fin n) (m nb : ℕ) (sw : Bool) : Sr2fpDL (Sr2frLeaf n) :=
  .leaf (kid, sr2ftmOuts m nb, sw)

theorem sr2ftm_pass_eq {n : ℕ} (kid : Fin n) {m nb : ℕ} (sw : Bool) (L p : ℕ) {es σs : List ℕ}
    (hes : es.length = m) (hσ : σs.length = nb) :
    sr2frRoute (sr2ftmPassT kid m nb sw) L p es σs = (kid, es ++ [σs.sum], sw) := by
  simp only [sr2fr_route_eq, sr2ftmPassT, Sr2fpDL.eval, sr2ftm_outs_eval L hes hσ]

/-! ## Visible last-product layouts -/

/-- A layout of visible last products (certificate pieces), one population, one alternative. -/
structure Sr2ftmLN (L : Sr2LaySpec) : Prop where
  nb_pos : 0 < L.nb
  kind : L.kind = .menu
  np : L.np = 1
  na : ∀ p, L.na p = 1
  sel : ∀ j, L.sel 0 0 j = 0
  vis : ∀ j, ∃ v, (L.blk j).lrec = .visible v none
  sub : ∀ j, Sr2fthSub (sr2stBlockLog (L.blk j))
  cross : ∀ j, (L.blk j).s.G + sr2stCrossCap (L.blk j) + sr2LSlack ≤ (L.blk j).s.A

section LN

variable {L : Sr2LaySpec}

theorem Sr2ftmLN.visOK (H : Sr2ftmLN L) (j : Fin L.nb) :
    ∃ v, (L.blk j).lrec = .visible v none ∧
      Sr2VisibleOK sr2LSlack sr2LBillCap (L.blk j).s (L.blk j).parent (L.blk j).w (L.blk j).d v none := by
  obtain ⟨v, hv⟩ := H.vis j
  have h := (H.sub j).ok
  simp only [sr2stBlockLog, hv] at h
  exact ⟨v, hv, sr2LS_visible_sound sr2LSlack_pos h⟩

theorem Sr2ftmLN.blocksOK (H : Sr2ftmLN L) (hcap : Sr2CapBridgeOK) : Sr2ftBlocksOK L := by
  refine ⟨H.nb_pos, fun j => ?_, fun j => ?_, fun j => sr2fth_gate_of_sub hcap (H.sub j),
    fun j => ?_, fun j p hp α hα => ?_, H.cross⟩
  · obtain ⟨v, hv⟩ := H.vis j
    rw [H.kind]
    simp only [Sr2LayRec.kind, hv]
    split
    · exact Or.inl (by trivial)
    · exact Or.inr ⟨by trivial, by trivial⟩
  · obtain ⟨v, hv⟩ := H.vis j
    have h := (H.sub j).ok
    unfold Sr2BlockOK; rw [hv]
    simpa only [sr2stBlockLog, hv] using h
  · obtain ⟨v, hv⟩ := H.vis j
    rw [H.np]; simp [sr2stBlockPops, hv]
  · rw [H.np] at hp
    rw [H.na] at hα
    obtain rfl : p = 0 := by omega
    obtain rfl : α = 0 := by omega
    obtain ⟨v, hv⟩ := H.vis j
    rw [H.sel]
    simp [Sr2LaySpec.pop, sr2stBlockPops, hv]

theorem Sr2ftmLN.setup (H : Sr2ftmLN L) {dom : List ℚ → Prop}
    (hc : ∀ xs, dom xs → Sr2ftConvex (L.lam xs)) : Sr2StepSetup (sr2ftSpec dom L) L := by
  refine sr2ft_setup hc fun j => ?_
  obtain ⟨v, hv, hV⟩ := H.visOK j
  exact ⟨(L.blk j).parent, 0, le_rfl, by simpa only [sr2stBlockK, hv] using hV.state⟩

theorem Sr2ftmLN.alt (H : Sr2ftmLN L) (j : Fin L.nb) :
    ∃ v, (L.blk j).lrec = .visible v none ∧ (L.alt j 0 0).u = 1 ∧
      (L.alt j 0 0).gain = sr2stVisGain (L.blk j).s v 1 := by
  obtain ⟨v, hv⟩ := H.vis j
  refine ⟨v, hv, ?_⟩
  simp [Sr2LaySpec.alt, Sr2LaySpec.pop, H.sel, sr2stBlockPops, hv]

/-- The requirement of an LN child is at most its `G`. -/
theorem Sr2ftmLN.req (H : Sr2ftmLN L) {dom : List ℚ → Prop}
    (hc : ∀ xs, dom xs → Sr2ftConvex (L.lam xs)) {N : ℕ} {es σs : List ℕ}
    (hdom : dom (es.map (srExchRate N))) (hσ : σs.length = L.nb) :
    sr2ftmB L 0 0 (es.map (srExchRate N)) + L.usig N 0 0 σs ≤
      (sr2stChild (sr2ftSpec dom L) L N es σs 0 false).G := by
  have hu : ∀ j, (L.alt j 0 0).u = 1 := fun j => by
    obtain ⟨v, -, h, -⟩ := H.alt j; exact h
  rw [sr2ftm_usig_one hσ hu]
  have hB := sr2ftm_B_le (hc _ hdom) (p := 0) (α := 0) (c := fun j => (L.blk j).s.G) fun j => by
    obtain ⟨v, hv, -, hg⟩ := H.alt j
    obtain ⟨v', hv', hV⟩ := H.visOK j
    rw [hv] at hv'; cases hv'
    have := hV.ret
    simp only [sr2LVisLine, sr2LVisU, Option.isNone_none, ↓reduceIte] at this
    rw [hg]; unfold sr2stVisGain; linarith
  have hσ0 := sr2LSlack_pos
  simp only [sr2stChild, Sr2Lists.child, Bool.false_eq_true, ↓reduceIte, sr2ftSpec,
    Sr2LaySpec.st]
  simp only [Sr2LaySpec.mix] at hB ⊢
  linarith

/-- The route of an LN node: always to the direct child leaf. -/
def sr2ftmLNRoute (m nb : ℕ) : Sr2Route 1 := sr2frRoute (sr2ftmPassT 0 m nb false)

theorem Sr2ftmLN.routeOK (H : Sr2ftmLN L) {dom : List ℚ → Prop} {m : ℕ}
    (hc : ∀ xs, dom xs → Sr2ftConvex (L.lam xs))
    (har : ∀ xs, dom xs → xs.length = m) :
    Sr2RouteOK (sr2ftSpec dom L) L (sr2ftmB L) ![sr2ftmDcl m (sr2ftSpec dom L) L 0]
      (sr2ftmLNRoute m L.nb) := by
  intro N es σs p hdom hp hσ hR hG
  rw [H.np] at hp
  obtain rfl : p = 0 := by omega
  have hes : es.length = m := by simpa using har _ hdom
  show Sr2ftmKidOK _ _ _ N es σs 0 _ _ _
  simp only [sr2ftmLNRoute, sr2ftm_pass_eq 0 false _ 0 hes hσ]
  have hsetup := H.setup hc _ hdom
  obtain ⟨pa, t, -, hI⟩ := hsetup
  refine sr2ftm_dcl_kid hes hdom (fun j => ?_) ⟨pa, t, _, hI⟩ hR hG (α := 0) (by rw [H.na]; omega)
    (H.req hc hdom hσ)
  obtain ⟨v, hv⟩ := H.vis j
  simp [Sr2LaySpec.pop, sr2stBlockPops, hv]

theorem sr2ftm_childA_bd {S : Sr2NodeSpec} {L : Sr2LaySpec} {p : ℕ} {xs : List ℚ}
    (hc : Sr2ftConvex (L.lam xs)) (hst : S.st xs = L.st xs) (s : ℚ) :
    (sr2ftmChildAt S L p xs s).A ≤ ∑ j, (|(L.blk j).s.A| + |(L.pop j p).r|) := by
  simp only [sr2ftmChildAt, Sr2Lists.child, Bool.false_eq_true, ↓reduceIte, hst, Sr2LaySpec.st,
    Sr2LaySpec.mix]
  rw [← sr2ft_mix_add]
  refine Finset.sum_le_sum fun j _ => ?_
  have h0 := hc.nonneg j
  have h1 : L.lam xs j ≤ 1 := by
    have := Finset.single_le_sum (f := L.lam xs) (fun i _ => hc.nonneg i) (Finset.mem_univ j)
    linarith [hc.sum]
  have a1 := le_abs_self (L.blk j).s.A
  have a2 := le_abs_self (L.pop j p).r
  have a3 := abs_nonneg (L.blk j).s.A
  have a4 := abs_nonneg (L.pop j p).r
  nlinarith

/-- The tree of an LN node over its direct child leaf. -/
def sr2ftmLNTree (dom : List ℚ → Prop) (L : Sr2LaySpec) (m : ℕ) : Sr2SchedTree :=
  .step (sr2ftSpec dom L) 1 ![.direct (sr2ftmDcl m (sr2ftSpec dom L) L 0)]

theorem sr2ftm_dcl_domBd' {dom : List ℚ → Prop} {L : Sr2LaySpec} {m p : ℕ}
    (hc : ∀ xs, dom xs → Sr2ftConvex (L.lam xs)) (hbd : Sr2DomBd (sr2ftSpec dom L)) :
    Sr2DomBd (sr2ftmDcl m (sr2ftSpec dom L) L p) :=
  sr2ftm_dcl_domBd hbd fun xs s hx => sr2ftm_childA_bd (hc xs hx) rfl s


end LN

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
# Shared-rows 2.8532298: pair layouts of last products (`ModSr2FamTreeTP`)

Below a mixture node `(sr2ftSpec dom L)` whose block `j` has state `s_j` (second excess `G_j`),
the children with total crossing rate `s` are served by a layout of `2 nb` last products: for
every block `j` one at the block's own `G_j` (`b0 j`) and one at `hi_j` (`b1 j`), both at
`s_j.child src_j tgt_j · sw`. Its weights are `λ_j (1 − r)` and `λ_j r` with
`r = s / Σ_j λ_j (hi_j − G_j)` (concise §7, "one rule for interpolation"). Then the mixed state
is the child `(Σ λ s_j).child (Σ λ src) (Σ λ tgt) (G + s) sw` (`sr2ftp_st`).

* `sr2ftpL L D m`, `sr2ftpDom`: the layout (parameters `xs ++ [s]`) and its range;
* `sr2ftp_convex`, `sr2ftp_mix` (mixtures), `sr2ftp_st`;
* `sr2ftp_lamE`: weight expressions; `sr2ftp_domBd`;
* `sr2ftp_treeOK`: with the LN facts, the pair layout is an OK tree (`sr2ftm_LN_treeOK`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Pair data over a layout `L`: right ends `hi`, child sources/targets, orientation, the two
blocks per block of `L`. -/
structure Sr2ftpD (L : Sr2LaySpec) where
  hi : Fin L.nb → ℚ
  src : Fin L.nb → ℚ
  tgt : Fin L.nb → ℚ
  sw : Bool
  b0 : Fin L.nb → Sr2Block
  b1 : Fin L.nb → Sr2Block

section

variable (L : Sr2LaySpec) (D : Sr2ftpD L) (m : ℕ)

/-- `Σ_j λ_j (hi_j − G_j)`. -/
def sr2ftpDen (xs : List ℚ) : ℚ := L.mix xs fun j => D.hi j - (L.blk j).s.G

/-- The fraction `r = s / Σ λ (hi − G)` at `xs ++ [s]`. -/
def sr2ftpR (ys : List ℚ) : ℚ := ys.getD m 0 / sr2ftpDen L D (ys.take m)

/-- Pair weights. -/
def sr2ftpLam (ys : List ℚ) : Fin (L.nb + L.nb) → ℚ :=
  Fin.append (fun j => L.lam (ys.take m) j * (1 - sr2ftpR L D m ys))
    (fun j => L.lam (ys.take m) j * sr2ftpR L D m ys)

/-- The pair layout. -/
@[reducible] def sr2ftpL : Sr2LaySpec where
  kind := .menu
  nb := L.nb + L.nb
  lam := sr2ftpLam L D m
  blk := Fin.append D.b0 D.b1
  np := 1
  na := fun _ => 1
  sel := fun _ _ _ => 0

/-- The range of the pair layout below `dom`. -/
def sr2ftpDom (dom : List ℚ → Prop) (ys : List ℚ) : Prop :=
  ∃ xs s, ys = xs ++ [s] ∧ xs.length = m ∧ dom xs ∧ 0 ≤ s ∧ s ≤ sr2ftpDen L D xs ∧
    0 < sr2ftpDen L D xs

end

section

variable {L : Sr2LaySpec} {D : Sr2ftpD L} {m : ℕ}

theorem sr2ftp_R_eq {xs : List ℚ} (hm : xs.length = m) (s : ℚ) :
    sr2ftpR L D m (xs ++ [s]) = s / sr2ftpDen L D xs := by
  rw [sr2ftpR, sr2ftm_take hm, sr2ftm_getD_last hm]

theorem sr2ftp_lam_eq {xs : List ℚ} (hm : xs.length = m) (s : ℚ) :
    sr2ftpLam L D m (xs ++ [s]) = Fin.append (fun j => L.lam xs j * (1 - s / sr2ftpDen L D xs))
      (fun j => L.lam xs j * (s / sr2ftpDen L D xs)) := by
  simp only [sr2ftpLam, sr2ftp_R_eq hm, sr2ftm_take hm]

/-- Sums over the appended blocks. -/
theorem sr2ftp_sum (lam : Fin L.nb → ℚ) (r : ℚ) (a b : Fin L.nb → ℚ) :
    ∑ i : Fin (L.nb + L.nb), Fin.append (fun j => lam j * (1 - r)) (fun j => lam j * r) i *
        Fin.append a b i =
      ∑ j, lam j * a j + r * ∑ j, lam j * (b j - a j) := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sr2ftp_sum_one (lam : Fin L.nb → ℚ) (r : ℚ) :
    ∑ i : Fin (L.nb + L.nb), Fin.append (fun j => lam j * (1 - r)) (fun j => lam j * r) i =
      ∑ j, lam j := by
  have h := sr2ftp_sum (L := L) lam r (fun _ => 1) (fun _ => 1)
  have e : (Fin.append (fun _ => (1 : ℚ)) (fun _ => (1 : ℚ)) : Fin (L.nb + L.nb) → ℚ) =
      fun _ => 1 := by
    funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  simp only [e, mul_one, sub_self, mul_zero, Finset.sum_const_zero, add_zero] at h
  exact h

/-- Mixtures of the pair layout. -/
theorem sr2ftp_mix {xs : List ℚ} (hm : xs.length = m) (s : ℚ) (a b : Fin L.nb → ℚ) :
    (sr2ftpL L D m).mix (xs ++ [s]) (Fin.append a b) =
      L.mix xs a + s / sr2ftpDen L D xs * L.mix xs fun j => b j - a j := by
  show ∑ i, sr2ftpLam L D m (xs ++ [s]) i * _ = _
  rw [sr2ftp_lam_eq hm, sr2ftp_sum]; rfl

theorem sr2ftp_convex {dom : List ℚ → Prop} (hc : ∀ xs, dom xs → Sr2ftConvex (L.lam xs))
    {ys : List ℚ} (hy : sr2ftpDom L D m dom ys) : Sr2ftConvex ((sr2ftpL L D m).lam ys) := by
  obtain ⟨xs, s, rfl, hm, hx, hs0, hsD, hD⟩ := hy
  have hc' := hc xs hx
  have r0 : 0 ≤ s / sr2ftpDen L D xs := div_nonneg hs0 hD.le
  have r1 : s / sr2ftpDen L D xs ≤ 1 := (div_le_one hD).2 hsD
  refine ⟨fun i => ?_, ?_⟩
  · show 0 ≤ sr2ftpLam L D m (xs ++ [s]) i
    rw [sr2ftp_lam_eq hm]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]; exact mul_nonneg (hc'.nonneg j) (by linarith)
    · simp only [Fin.append_right]; exact mul_nonneg (hc'.nonneg j) r0
  · show ∑ i, sr2ftpLam L D m (xs ++ [s]) i = 1
    rw [sr2ftp_lam_eq hm, sr2ftp_sum_one, hc'.sum]

/-- State facts of the pair blocks. -/
structure Sr2ftpOK (L : Sr2LaySpec) (D : Sr2ftpD L) : Prop where
  s0 : ∀ j, (D.b0 j).s = (L.blk j).s.child (D.src j) (D.tgt j) (L.blk j).s.G D.sw
  s1 : ∀ j, (D.b1 j).s = (L.blk j).s.child (D.src j) (D.tgt j) (D.hi j) D.sw

/-- **The mixed state of the pair layout is the child** at `G + s`. -/
theorem sr2ftp_st (H : Sr2ftpOK L D) {dom : List ℚ → Prop}
    (hc : ∀ xs, dom xs → Sr2ftConvex (L.lam xs)) {xs : List ℚ} (hm : xs.length = m) (hx : dom xs)
    {s : ℚ} (hD : 0 < sr2ftpDen L D xs) :
    (sr2ftpL L D m).st (xs ++ [s]) =
      (L.st xs).child (L.mix xs D.src) (L.mix xs D.tgt) ((L.st xs).G + s) D.sw := by
  have hc' := hc xs hx
  have key : ∀ (a : Fin L.nb → ℚ),
      (sr2ftpL L D m).mix (xs ++ [s]) (Fin.append a a) = L.mix xs a := by
    intro a; rw [sr2ftp_mix hm]; simp [Sr2LaySpec.mix]
  have hG : (sr2ftpL L D m).mix (xs ++ [s]) (Fin.append (fun j => (L.blk j).s.G) D.hi) =
      (L.st xs).G + s := by
    rw [sr2ftp_mix hm]
    show _ + s / sr2ftpDen L D xs * sr2ftpDen L D xs = _
    rw [div_mul_cancel₀ _ hD.ne']; rfl
  have hs : (fun i => ((sr2ftpL L D m).blk i).s) = fun i =>
      (Fin.append (fun j => (L.blk j).s) (fun j => (L.blk j).s) i).child
        (Fin.append D.src D.src i) (Fin.append D.tgt D.tgt i)
        (Fin.append (fun j => (L.blk j).s.G) D.hi i) D.sw
        ((fun _ => (0 : ℚ)) i) ((fun _ => (0 : ℚ)) i) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [sr2ftpL, Fin.append_left, H.s0 j]
    · simp only [sr2ftpL, Fin.append_right, H.s1 j]
  rw [sr2ft_lay_st, hs, ← sr2ft_child_mix]
  have e1 : sr2ftMixL ((sr2ftpL L D m).lam (xs ++ [s]))
      (Fin.append (fun j => (L.blk j).s) (fun j => (L.blk j).s)) = L.st xs := by
    have hR := key fun j => (L.blk j).s.R
    have hA := key fun j => (L.blk j).s.A
    have hB := key fun j => (L.blk j).s.B
    have hX := key fun j => (L.blk j).s.X
    have hG' := key fun j => (L.blk j).s.G
    simp only [Sr2LaySpec.mix] at hR hA hB hX hG'
    simp only [sr2ftMixL, Sr2LaySpec.st, Sr2LaySpec.mix]
    congr 1
    · rw [← hR]; congr 1; funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp only [Fin.append_left, Fin.append_right]
    · rw [← hA]; congr 1; funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp only [Fin.append_left, Fin.append_right]
    · rw [← hB]; congr 1; funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp only [Fin.append_left, Fin.append_right]
    · rw [← hX]; congr 1; funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp only [Fin.append_left, Fin.append_right]
    · rw [← hG']; congr 1; funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp only [Fin.append_left, Fin.append_right]
  rw [e1]
  have k1 := key D.src
  have k2 := key D.tgt
  simp only [Sr2LaySpec.mix] at k1 k2 hG
  simp only [k1, k2, hG, mul_zero, Finset.sum_const_zero]
  rfl

/-! ## Weight expressions and bounds -/

/-- Pair weight expressions from weight expressions of `L`. -/
def sr2ftpLamE (lamE : Fin L.nb → Sr2fteE) (D : Sr2ftpD L) (m : ℕ) :
    Fin (L.nb + L.nb) → Sr2fteE :=
  let rE : Sr2fteE := .div (.v m) (sr2fteMix lamE fun j => D.hi j - (L.blk j).s.G)
  Fin.append (fun j => .mul (lamE j) (.sub (.c 1) rE)) (fun j => .mul (lamE j) rE)

theorem sr2ftp_lamE {dom : List ℚ → Prop} {lamE : Fin L.nb → Sr2fteE}
    (h : Sr2ftmLamE dom L m lamE) :
    Sr2ftmLamE (sr2ftpDom L D m dom) (sr2ftpL L D m) (m + 1) (sr2ftpLamE lamE D m) := by
  rintro ys ⟨xs, s, rfl, hm, hx, -, -, hD⟩
  refine ⟨by simp [hm], fun ρ hρ i => ?_⟩
  have hρ' : ∀ i < m, ρ i = xs.getD i 0 := fun i hi => by
    rw [hρ i (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < xs.length by omega)]
  have hv : ρ m = s := by rw [hρ m (by omega)]; exact sr2ftm_getD_last hm s
  have M := sr2ftm_mix_eval h hx hρ'
  have hlj := (h xs hx).2 ρ hρ'
  have hden := M fun j => D.hi j - (L.blk j).s.G
  show _ ∧ _ = sr2ftpLam L D m (xs ++ [s]) i
  rw [sr2ftp_lam_eq hm]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [sr2ftpLamE, Fin.append_left, Sr2fteE.Df, Sr2fteE.eval, hden.1, hden.2, hv,
      (hlj j).1, (hlj j).2, true_and, and_true]
    exact ⟨hD.ne', rfl⟩
  · simp only [sr2ftpLamE, Fin.append_right, Sr2fteE.Df, Sr2fteE.eval, hden.1, hden.2, hv,
      (hlj j).1, (hlj j).2, true_and, and_true]
    exact ⟨hD.ne', rfl⟩

theorem sr2ftp_domBd {dom : List ℚ → Prop} (hc : ∀ xs, dom xs → Sr2ftConvex (L.lam xs))
    (hbd : ∃ B : ℚ, ∀ xs, dom xs → ∀ x ∈ xs, x ≤ B) :
    Sr2DomBd (sr2ftSpec (sr2ftpDom L D m dom) (sr2ftpL L D m)) := by
  obtain ⟨B, hB⟩ := hbd
  refine ⟨max B (∑ j, |D.hi j - (L.blk j).s.G|), ?_⟩
  rintro ys ⟨xs, s, rfl, hm, hx, -, hsD, -⟩ y hy
  rcases List.mem_append.1 hy with hy | hy
  · exact le_max_of_le_left (hB xs hx y hy)
  · rw [List.mem_singleton.1 hy]
    refine le_max_of_le_right (hsD.trans ?_)
    have hc' := hc xs hx
    unfold sr2ftpDen Sr2LaySpec.mix
    refine Finset.sum_le_sum fun j _ => ?_
    have h0 := hc'.nonneg j
    have h1 : L.lam xs j ≤ 1 := by
      have := Finset.single_le_sum (f := L.lam xs) (fun i _ => hc'.nonneg i) (Finset.mem_univ j)
      linarith [hc'.sum]
    have a1 := le_abs_self (D.hi j - (L.blk j).s.G)
    have a2 := abs_nonneg (D.hi j - (L.blk j).s.G)
    nlinarith

/-- LN facts of a pair layout from per-block facts. -/
theorem sr2ftp_LN (hv0 : ∀ j, ∃ v, (D.b0 j).lrec = .visible v none)
    (hv1 : ∀ j, ∃ v, (D.b1 j).lrec = .visible v none)
    (hs0 : ∀ j, Sr2fthSub (sr2stBlockLog (D.b0 j)))
    (hs1 : ∀ j, Sr2fthSub (sr2stBlockLog (D.b1 j)))
    (hx0 : ∀ j, (D.b0 j).s.G + sr2stCrossCap (D.b0 j) + sr2LSlack ≤ (D.b0 j).s.A)
    (hx1 : ∀ j, (D.b1 j).s.G + sr2stCrossCap (D.b1 j) + sr2LSlack ≤ (D.b1 j).s.A)
    (hnb : 0 < L.nb) : Sr2ftmLN (sr2ftpL L D m) := by
  refine ⟨by show 0 < L.nb + L.nb; omega, rfl, rfl, fun _ => rfl, fun _ => rfl, fun i => ?_,
    fun i => ?_, fun i => ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [sr2ftpL, Fin.append_left]; exact hv0 j
    · simp only [sr2ftpL, Fin.append_right]; exact hv1 j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [sr2ftpL, Fin.append_left]; exact hs0 j
    · simp only [sr2ftpL, Fin.append_right]; exact hs1 j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [sr2ftpL, Fin.append_left]; exact hx0 j
    · simp only [sr2ftpL, Fin.append_right]; exact hx1 j

/-- The tree of a pair layout. -/
def sr2ftpTree (L : Sr2LaySpec) (D : Sr2ftpD L) (m : ℕ) (dom : List ℚ → Prop) : Sr2SchedTree :=
  sr2ftmLNTree (sr2ftpDom L D m dom) (sr2ftpL L D m) (m + 1)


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
# Shared-rows 2.8532298: segment blocks of the turn families (`ModSr2FamTreeTurnSeg`)

The blocks of the segment kids of a turn family (concise §7 "Turn families"): at each anchor
and each endpoint knot `g` of a segment, the endpoint word of the segment, at the child state
`anchorState(x).child y t g swap`, parent order `a.w` and saving `fee(g)`.

* `sr2fttSegBlk`: the block of an endpoint word (masked → affine, visible → visible with loss,
  fixed → fixed, last → visible without loss);
* `sr2ftt_seg_sub`: every endpoint segment log of a turn anchor is a certificate piece
  (`Sr2fthSub`), so it passes and its gates are priced;
* `sr2ftt_blk_facts`: the block of a certificate segment is checked (`Sr2BlockOK`), is a
  certificate piece (gates), has the population shape of its term (`Sr2fttShape`) and the state
  estimate at parent `a.w`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## Segment logs are certificate pieces -/

theorem sr2ftt_segsLog_infix (s : Sr2Lists) (row : Sr2TurnAnchor) (pw : ℚ × ℚ)
    (inner : Sr2Inner) :
    ∀ l, ∀ seg ∈ l,
      sr2LSegmentLog (s.child row.aff.y row.aff.t seg.1 seg.2.2.1.swap) row.w
        (sr2LTurnFee row.base pw seg.1) seg.2.2.1.term seg.2.2.2.1 inner <:+:
          sr2LSegsLog s row pw inner l ∧
      sr2LSegmentLog (s.child row.aff.y row.aff.t seg.2.1 seg.2.2.1.swap) row.w
        (sr2LTurnFee row.base pw seg.2.1) seg.2.2.1.term seg.2.2.2.2 inner <:+:
          sr2LSegsLog s row pw inner l
  | [], _, hm => absurd hm List.not_mem_nil
  | (l, r, mode, (w0, w1)) :: rest, seg, hm => by
    unfold sr2LSegsLog
    rcases List.mem_cons.1 hm with rfl | hm'
    · exact ⟨by sr2fth_infix, by sr2fth_infix⟩
    · obtain ⟨h1, h2⟩ := sr2ftt_segsLog_infix s row pw inner rest seg hm'
      exact ⟨sr2fth_ir _ h1, sr2fth_ir _ h2⟩

/-- Every endpoint segment log of a turn anchor of the certificate is a certificate piece. -/
theorem sr2ftt_seg_sub {f : Fin 6} {pw : ℚ × ℚ} {br : List Sr2Mode} {inner : Sr2Inner}
    {a0 a1 : Sr2TurnAnchor} (hk : (srCert2Fam f).kind = .turn pw br inner a0 a1)
    {a : Sr2TurnAnchor} (ha : a = a0 ∨ a = a1) {seg : ℚ × ℚ × Sr2Mode × (Sr2SegWord × Sr2SegWord)}
    (hs : seg ∈ sr2LTurnSegs a br) :
    Sr2fthSub (sr2LSegmentLog ((srCert2.anchorState a.x).child a.aff.y a.aff.t seg.1
        seg.2.2.1.swap) a.w (sr2LTurnFee a.base pw seg.1) seg.2.2.1.term seg.2.2.2.1 inner) ∧
    Sr2fthSub (sr2LSegmentLog ((srCert2.anchorState a.x).child a.aff.y a.aff.t seg.2.1
        seg.2.2.1.swap) a.w (sr2LTurnFee a.base pw seg.2.1) seg.2.2.1.term seg.2.2.2.2 inner) := by
  obtain ⟨h1, h2⟩ := sr2ftt_segsLog_infix (srCert2.anchorState a.x) a pw inner _ seg hs
  obtain ⟨side, hside⟩ : ∃ side, sr2LTurnAnchorLog srCert2 pw br inner a =
      sr2LAnchorLog srCert2 (srCert2Fam f).kind side := by
    rcases ha with rfl | rfl
    · exact ⟨false, by rw [hk]; rfl⟩
    · exact ⟨true, by rw [hk]; rfl⟩
  have hA : sr2LSegsLog (srCert2.anchorState a.x) a pw inner (sr2LTurnSegs a br) <:+:
      sr2LAnchorLog srCert2 (srCert2Fam f).kind side := by
    rw [← hside]; unfold sr2LTurnAnchorLog sr2LTurnLog; sr2fth_infix
  exact ⟨⟨f, _, h1.trans hA⟩, ⟨f, _, h2.trans hA⟩⟩

/-! ## Segment blocks -/

/-- The block of an endpoint word of a segment at knot `g` (child orientation `sw`). -/
def sr2fttSegBlk (pw : ℚ × ℚ) (inner : Sr2Inner) (a : Sr2TurnAnchor) (sw : Bool) (g : ℚ) :
    Sr2SegWord → Sr2Block
  | .masked mw => ⟨(srCert2.anchorState a.x).child a.aff.y a.aff.t g sw, a.w, mw.w,
      sr2LTurnFee a.base pw g, .affine mw.aff inner.powers⟩
  | .visible w v ell _ => ⟨(srCert2.anchorState a.x).child a.aff.y a.aff.t g sw, a.w, w,
      sr2LTurnFee a.base pw g, .visible v (some ell)⟩
  | .fixed fw => ⟨(srCert2.anchorState a.x).child a.aff.y a.aff.t g sw, a.w, fw.w,
      sr2LTurnFee a.base pw g, .fixed fw⟩
  | .last w v => ⟨(srCert2.anchorState a.x).child a.aff.y a.aff.t g sw, a.w, w,
      sr2LTurnFee a.base pw g, .visible v none⟩

theorem sr2fttSegBlk_s (pw : ℚ × ℚ) (inner : Sr2Inner) (a : Sr2TurnAnchor) (sw : Bool) (g : ℚ)
    (wd : Sr2SegWord) :
    (sr2fttSegBlk pw inner a sw g wd).s = (srCert2.anchorState a.x).child a.aff.y a.aff.t g sw := by
  cases wd <;> rfl

theorem sr2fttSegBlk_parent (pw : ℚ × ℚ) (inner : Sr2Inner) (a : Sr2TurnAnchor) (sw : Bool)
    (g : ℚ) (wd : Sr2SegWord) : (sr2fttSegBlk pw inner a sw g wd).parent = a.w := by
  cases wd <;> rfl

theorem sr2fttSegBlk_d (pw : ℚ × ℚ) (inner : Sr2Inner) (a : Sr2TurnAnchor) (sw : Bool) (g : ℚ)
    (wd : Sr2SegWord) : (sr2fttSegBlk pw inner a sw g wd).d = sr2LTurnFee a.base pw g := by
  cases wd <;> rfl

/-- Layout kind of a segment term (visible and last words form menu layouts, which admit
unprojected visible blocks). -/
def sr2fttKind : Sr2Term → Sr2LayKind
  | .masked => .affine
  | .fixed => .fixed
  | .visible => .menu
  | .last => .menu

/-- Number of populations of a segment term. -/
def sr2fttNp : Sr2Term → ℕ
  | .masked => 2
  | _ => 1

/-- Alternatives per block of a segment term. -/
def sr2fttNAlt : Sr2Term → ℕ
  | .fixed => 2
  | _ => 1

/-- The shape facts of a block of term `te`. -/
structure Sr2fttShape (te : Sr2Term) (b : Sr2Block) : Prop where
  kind : b.lrec.kind = sr2fttKind te ∨ (sr2fttKind te = .menu ∧ b.lrec.kind = .visible)
  np : (sr2stBlockPops b).length = sr2fttNp te
  na : ∀ p < sr2fttNp te, ((sr2stBlockPops b).getD p sr2stPop0).alts.length = sr2fttNAlt te

/-- All facts of a certificate segment block. -/
structure Sr2fttBlkFacts (te : Sr2Term) (b : Sr2Block) : Prop where
  ok : Sr2BlockOK b
  sub : Sr2fthSub (sr2stBlockLog b)
  shape : Sr2fttShape te b
  state : ∃ t : ℚ, 0 ≤ t ∧ Sr2StateInv sr2LSlack b.s b.parent b.w b.d (sr2stBlockK b) t

theorem sr2ftt_affine_state {s : Sr2Lists} {parent w d : ℚ} {a : Sr2Affine} {pw : ℚ × ℚ}
    (h : Sr2LOk sr2LSlack sr2LBillCap (sr2LAffineLog s parent w d a pw none)) :
    0 ≤ a.t ∧ Sr2StateInv sr2LSlack s parent w d a.k a.t := by
  unfold sr2LAffineLog at h
  have ht := h.left.left.right.guard (tag := .affine) (v := a.t) (by simp)
  exact ⟨le_trans sr2LSlack_pos.le ht, sr2LS_state_sound h.left.left.left⟩

/-- The block facts of an endpoint word whose segment log is a certificate piece. -/
theorem sr2ftt_blk_facts {pw : ℚ × ℚ} {inner : Sr2Inner} {a : Sr2TurnAnchor} {sw : Bool} {g : ℚ}
    {te : Sr2Term} {wd : Sr2SegWord}
    (h : Sr2fthSub (sr2LSegmentLog ((srCert2.anchorState a.x).child a.aff.y a.aff.t g sw) a.w
      (sr2LTurnFee a.base pw g) te wd inner)) :
    Sr2fttBlkFacts te (sr2fttSegBlk pw inner a sw g wd) := by
  have hok := h.ok
  match te, wd, h, hok with
  | .masked, .masked mw, h, hok =>
    have hsub : Sr2fthSub (sr2LAffineLog ((srCert2.anchorState a.x).child a.aff.y a.aff.t g sw)
        a.w mw.w (sr2LTurnFee a.base pw g) mw.aff inner.powers none) :=
      Sr2fthSub.trans (by simp only [sr2LSegmentLog]; sr2fth_infix) h
    obtain ⟨ht, hst⟩ := sr2ftt_affine_state hsub.ok
    exact ⟨hsub.ok, hsub, ⟨Or.inl rfl, rfl, fun p hp => by
      simp only [sr2fttNp] at hp; interval_cases p <;> rfl⟩, ⟨_, ht, hst⟩⟩
  | .visible, .visible w v ell term, h, hok =>
    have hsub : Sr2fthSub (sr2LVisibleLog ((srCert2.anchorState a.x).child a.aff.y a.aff.t g sw)
        a.w w (sr2LTurnFee a.base pw g) v (some ell)) :=
      Sr2fthSub.trans (by simp only [sr2LSegmentLog]; sr2fth_infix) h
    have hv := sr2LS_visible_sound sr2LSlack_pos hsub.ok
    refine ⟨hsub.ok, hsub, ⟨?_, rfl, fun p hp => by
      simp only [sr2fttNp] at hp; interval_cases p; rfl⟩, ⟨0, le_rfl, hv.state⟩⟩
    simp only [sr2fttSegBlk, Sr2LayRec.kind, sr2fttKind]
    split <;> simp
  | .last, .last w v, h, hok =>
    have hsub : Sr2fthSub (sr2LVisibleLog ((srCert2.anchorState a.x).child a.aff.y a.aff.t g sw)
        a.w w (sr2LTurnFee a.base pw g) v none) := by
      simpa only [sr2LSegmentLog] using h
    have hv := sr2LS_visible_sound sr2LSlack_pos hsub.ok
    refine ⟨hsub.ok, hsub, ⟨?_, rfl, fun p hp => by
      simp only [sr2fttNp] at hp; interval_cases p; rfl⟩, ⟨0, le_rfl, hv.state⟩⟩
    simp only [sr2fttSegBlk, Sr2LayRec.kind, sr2fttKind]
    split <;> simp
  | .fixed, .fixed fw, h, hok =>
    have hsub : Sr2fthSub (sr2LSegmentLog ((srCert2.anchorState a.x).child a.aff.y a.aff.t g sw)
        a.w (sr2LTurnFee a.base pw g) .fixed (.fixed fw) ⟨17, 0, (0, 0)⟩) := h
    have hf := sr2LS_fixed_sound sr2LSlack_pos hsub.ok
    exact ⟨⟨rfl, hsub.ok⟩, hsub, ⟨Or.inl rfl, rfl, fun p hp => by
      simp only [sr2fttNp] at hp; interval_cases p; rfl⟩, ⟨0, le_rfl, hf.state⟩⟩
  | .last, .visible .., _, hok | .last, .fixed _, _, hok | .last, .masked _, _, hok
  | .visible, .last .., _, hok | .visible, .fixed _, _, hok | .visible, .masked _, _, hok
  | .fixed, .last .., _, hok | .fixed, .visible .., _, hok | .fixed, .masked _, _, hok
  | .masked, .last .., _, hok | .masked, .visible .., _, hok | .masked, .fixed _, _, hok =>
    exact absurd (hok.req (tag := .branch) (b := false) (by simp [sr2LSegmentLog])) (by decide)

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
# Shared-rows 2.8532298: the segment kids of a turn family (`ModSr2FamTreeTurnSegL`)

The segment kid of segment `[l, r]` of a turn family (concise §7 "One rule for interpolation",
"Turn families"): parameters `[x, g]`, four blocks (anchor `j` × endpoint `l | r`) with weights
`λ_j(x)(1 − q), λ_j(x) q`, where `λ = (1 − T, T)`, `T = (x − x₀)/(x₁ − x₀)` and
`q = (g − l(x))/(r(x) − l(x))` for the mixed knots `l(x), r(x)`.

* generic mixture facts: `sr2ftt_room_mix` (kid room), `sr2ftt_dw_mix` (`d ≤ w ≤ parent`);
* `sr2fttSegL`: the layout. Its alternatives are all per-block combinations
  (`sel p α j = digit j of α in base nAlt`);
* `sr2ftt_segL_blocksOK`, `sr2ftt_segL_convex`, `sr2ftt_segL_st` (the mixed state is the child
  of the mixed anchor state at `g`), `sr2ftt_segL_setup`, `sr2ftt_segL_fee` (the mixed saving
  covers every turn line `b_p(x) + u_p g`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## Generic mixture facts -/

/-- The kid room of a mixture of checked blocks. -/
theorem sr2ftt_room_mix {n : ℕ} {lam : Fin n → ℚ} (hc : Sr2ftConvex lam) {s : Fin n → Sr2Lists}
    {pa w d k t : Fin n → ℚ}
    (h : ∀ j, Sr2StateInv sr2LSlack (s j) (pa j) (w j) (d j) (k j) (t j)) :
    Sr2KidRoom (sr2ftMixL lam s) (∑ j, lam j * d j) := by
  have hσ := sr2LSlack_pos
  have M := fun (b : Fin n → ℚ) (hb : ∀ j, d j ≤ b j) => sr2ft_mix_le hc.nonneg (a := d) hb
  refine ⟨sr2ft_mix_ge hc fun j => by linarith [(h j).d_pos], ?_, ?_, ?_, ?_⟩ <;>
    simp only [sr2ftMixL]
  · exact M _ fun j => by
      have := h j; linarith [this.dk, this.k_pos, this.w_lt, this.A_gt]
  · exact M _ fun j => by
      have := h j; linarith [this.dk, this.k_pos, this.w_lt, this.B_gt]
  · rw [← sr2ft_mix_add]
    exact M _ fun j => by
      have := h j; linarith [this.dk, this.k_pos, this.w_lt, this.A_gt, this.G_nonneg]
  · rw [← sr2ft_mix_add, ← sr2ft_mix_add]
    exact M _ fun j => by
      have := h j; linarith [this.dk, this.k_pos, this.w_lt, this.RXG]

/-- `d ≤ w ≤ parent` for a mixture of checked blocks. -/
theorem sr2ftt_dw_mix {n : ℕ} {lam : Fin n → ℚ} (h0 : ∀ j, 0 ≤ lam j) {s : Fin n → Sr2Lists}
    {pa w d k t : Fin n → ℚ}
    (h : ∀ j, Sr2StateInv sr2LSlack (s j) (pa j) (w j) (d j) (k j) (t j)) :
    ∑ j, lam j * d j ≤ ∑ j, lam j * w j ∧ ∑ j, lam j * w j ≤ ∑ j, lam j * pa j := by
  have hσ := sr2LSlack_pos
  exact ⟨sr2ft_mix_le h0 fun j => by have := h j; linarith [this.dk, this.k_pos],
    sr2ft_mix_le h0 fun j => (h j).w_le⟩

/-! ## The segment layout -/

/-- A segment of a turn anchor: `(l, r, mode, (left word, right word))`. -/
abbrev Sr2fttSegT := ℚ × ℚ × Sr2Mode × (Sr2SegWord × Sr2SegWord)

section

variable (pw : ℚ × ℚ) (inner : Sr2Inner) (a0 a1 : Sr2TurnAnchor) (sg0 sg1 : Sr2fttSegT)

/-- Mixed left knot `l(x)`. -/
def sr2fttLo (x : ℚ) : ℚ := (1 - sr2ftT a0.x a1.x x) * sg0.1 + sr2ftT a0.x a1.x x * sg1.1

/-- Mixed right knot `r(x)`. -/
def sr2fttHi (x : ℚ) : ℚ := (1 - sr2ftT a0.x a1.x x) * sg0.2.1 + sr2ftT a0.x a1.x x * sg1.2.1

/-- Fraction `q = (g − l(x))/(r(x) − l(x))` along the segment. -/
def sr2fttQ (x g : ℚ) : ℚ :=
  (g - sr2fttLo a0 a1 sg0 sg1 x) / (sr2fttHi a0 a1 sg0 sg1 x - sr2fttLo a0 a1 sg0 sg1 x)

/-- Segment weights `λ_j(x)(1 − q), λ_j(x) q`. -/
def sr2fttSegLam (xs : List ℚ) : Fin 4 → ℚ :=
  ![(1 - sr2ftT a0.x a1.x (xs.headD 0)) * (1 - sr2fttQ a0 a1 sg0 sg1 (xs.headD 0) (xs.getD 1 0)),
    (1 - sr2ftT a0.x a1.x (xs.headD 0)) * sr2fttQ a0 a1 sg0 sg1 (xs.headD 0) (xs.getD 1 0),
    sr2ftT a0.x a1.x (xs.headD 0) * (1 - sr2fttQ a0 a1 sg0 sg1 (xs.headD 0) (xs.getD 1 0)),
    sr2ftT a0.x a1.x (xs.headD 0) * sr2fttQ a0 a1 sg0 sg1 (xs.headD 0) (xs.getD 1 0)]

/-- The four segment blocks (orientation of the left anchor's mode). -/
def sr2fttSegBlks : Fin 4 → Sr2Block :=
  ![sr2fttSegBlk pw inner a0 sg0.2.2.1.swap sg0.1 sg0.2.2.2.1,
    sr2fttSegBlk pw inner a0 sg0.2.2.1.swap sg0.2.1 sg0.2.2.2.2,
    sr2fttSegBlk pw inner a1 sg0.2.2.1.swap sg1.1 sg1.2.2.2.1,
    sr2fttSegBlk pw inner a1 sg0.2.2.1.swap sg1.2.1 sg1.2.2.2.2]

/-- The layout of a segment kid. Alternative `α` of a population picks digit `j` of `α` (base
`nAlt`) at block `j`: all per-block combinations. -/
@[reducible] def sr2fttSegL : Sr2LaySpec where
  kind := sr2fttKind sg0.2.2.1.term
  nb := 4
  lam := sr2fttSegLam a0 a1 sg0 sg1
  blk := sr2fttSegBlks pw inner a0 a1 sg0 sg1
  np := sr2fttNp sg0.2.2.1.term
  na := fun _ => sr2fttNAlt sg0.2.2.1.term ^ 4
  sel := fun _ α j => α / sr2fttNAlt sg0.2.2.1.term ^ j.val % sr2fttNAlt sg0.2.2.1.term

/-- The parameter range of a segment kid. -/
def sr2fttSegDom (xs : List ℚ) : Prop :=
  ∃ x g, xs = [x, g] ∧ 0 ≤ sr2ftT a0.x a1.x x ∧ sr2ftT a0.x a1.x x ≤ 1 ∧
    sr2fttLo a0 a1 sg0 sg1 x ≤ g ∧ g ≤ sr2fttHi a0 a1 sg0 sg1 x

/-- The node family of a segment kid. -/
def sr2fttSegSpec : Sr2NodeSpec :=
  sr2ftSpec (sr2fttSegDom a0 a1 sg0 sg1) (sr2fttSegL pw inner a0 a1 sg0 sg1)

end

/-- Hypotheses on a pair of matching certificate segments (same mode, both anchors). -/
structure Sr2fttSegH (pw : ℚ × ℚ) (inner : Sr2Inner) (a0 a1 : Sr2TurnAnchor)
    (sg0 sg1 : Sr2fttSegT) : Prop where
  mode : sg1.2.2.1 = sg0.2.2.1
  lt0 : sg0.1 < sg0.2.1
  lt1 : sg1.1 < sg1.2.1
  x01 : a0.x < a1.x
  l0 : Sr2fthSub (sr2LSegmentLog ((srCert2.anchorState a0.x).child a0.aff.y a0.aff.t sg0.1
    sg0.2.2.1.swap) a0.w (sr2LTurnFee a0.base pw sg0.1) sg0.2.2.1.term sg0.2.2.2.1 inner)
  r0 : Sr2fthSub (sr2LSegmentLog ((srCert2.anchorState a0.x).child a0.aff.y a0.aff.t sg0.2.1
    sg0.2.2.1.swap) a0.w (sr2LTurnFee a0.base pw sg0.2.1) sg0.2.2.1.term sg0.2.2.2.2 inner)
  l1 : Sr2fthSub (sr2LSegmentLog ((srCert2.anchorState a1.x).child a1.aff.y a1.aff.t sg1.1
    sg1.2.2.1.swap) a1.w (sr2LTurnFee a1.base pw sg1.1) sg1.2.2.1.term sg1.2.2.2.1 inner)
  r1 : Sr2fthSub (sr2LSegmentLog ((srCert2.anchorState a1.x).child a1.aff.y a1.aff.t sg1.2.1
    sg1.2.2.1.swap) a1.w (sr2LTurnFee a1.base pw sg1.2.1) sg1.2.2.1.term sg1.2.2.2.2 inner)

section

variable {pw : ℚ × ℚ} {inner : Sr2Inner} {a0 a1 : Sr2TurnAnchor} {sg0 sg1 : Sr2fttSegT}

theorem Sr2fttSegH.facts (H : Sr2fttSegH pw inner a0 a1 sg0 sg1) (j : Fin 4) :
    Sr2fttBlkFacts sg0.2.2.1.term (sr2fttSegBlks pw inner a0 a1 sg0 sg1 j) := by
  have l1 := H.l1; have r1 := H.r1
  rw [H.mode] at l1 r1
  fin_cases j
  · exact sr2ftt_blk_facts H.l0
  · exact sr2ftt_blk_facts H.r0
  · exact sr2ftt_blk_facts l1
  · exact sr2ftt_blk_facts r1

theorem sr2fttNAlt_pos (te : Sr2Term) : 0 < sr2fttNAlt te := by cases te <;> decide

/-- Per-block facts of the segment layout (gates via the cap bridge). -/
theorem sr2ftt_segL_blocksOK (hcap : Sr2CapBridgeOK) (H : Sr2fttSegH pw inner a0 a1 sg0 sg1)
    (hcross : ∀ j, ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G +
      sr2stCrossCap ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j) + sr2LSlack ≤
        ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.A) :
    Sr2ftBlocksOK (sr2fttSegL pw inner a0 a1 sg0 sg1) := by
  refine ⟨show 0 < 4 by norm_num, fun j => (H.facts j).shape.kind, fun j => (H.facts j).ok,
    fun j => sr2fth_gate_of_sub hcap (H.facts j).sub, fun j => (H.facts j).shape.np,
    fun j p hp α _ => ?_, hcross⟩
  show _ < ((sr2stBlockPops _).getD p sr2stPop0).alts.length
  rw [(H.facts j).shape.na p hp]
  exact Nat.mod_lt _ (sr2fttNAlt_pos _)

theorem sr2ftt_T_mix (hx : a0.x < a1.x) (x : ℚ) :
    (1 - sr2ftT a0.x a1.x x) * a0.x + sr2ftT a0.x a1.x x * a1.x = x := by
  have : a1.x - a0.x ≠ 0 := by linarith
  unfold sr2ftT; field_simp; ring

theorem sr2ftt_lo_lt_hi (H : Sr2fttSegH pw inner a0 a1 sg0 sg1) {x : ℚ}
    (t0 : 0 ≤ sr2ftT a0.x a1.x x) (t1 : sr2ftT a0.x a1.x x ≤ 1) :
    sr2fttLo a0 a1 sg0 sg1 x < sr2fttHi a0 a1 sg0 sg1 x := by
  unfold sr2fttLo sr2fttHi
  exact sr2LS_mix_lt2 H.lt0 H.lt1 t0 t1

/-- The weights are convex on the parameter range. -/
theorem sr2ftt_segL_convex (H : Sr2fttSegH pw inner a0 a1 sg0 sg1) (xs : List ℚ)
    (hx : sr2fttSegDom a0 a1 sg0 sg1 xs) :
    Sr2ftConvex ((sr2fttSegL pw inner a0 a1 sg0 sg1).lam xs) := by
  obtain ⟨x, g, rfl, t0, t1, hl, hh⟩ := hx
  have hlt := sr2ftt_lo_lt_hi H t0 t1
  have q0 : 0 ≤ sr2fttQ a0 a1 sg0 sg1 x g := div_nonneg (by linarith) (by linarith)
  have q1 : sr2fttQ a0 a1 sg0 sg1 x g ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> simp [sr2fttSegLam] <;> nlinarith
  · show ∑ j : Fin 4, sr2fttSegLam a0 a1 sg0 sg1 [x, g] j = 1
    simp [Fin.sum_univ_four, sr2fttSegLam]; ring


/-- The weighted knots average to `g`. -/
theorem sr2ftt_segL_g (H : Sr2fttSegH pw inner a0 a1 sg0 sg1) {x g : ℚ}
    (t0 : 0 ≤ sr2ftT a0.x a1.x x) (t1 : sr2ftT a0.x a1.x x ≤ 1) :
    sr2fttSegLam a0 a1 sg0 sg1 [x, g] 0 * sg0.1 + sr2fttSegLam a0 a1 sg0 sg1 [x, g] 1 * sg0.2.1 +
      sr2fttSegLam a0 a1 sg0 sg1 [x, g] 2 * sg1.1 +
      sr2fttSegLam a0 a1 sg0 sg1 [x, g] 3 * sg1.2.1 = g := by
  have hlt := sr2ftt_lo_lt_hi H t0 t1
  have hne : sr2fttHi a0 a1 sg0 sg1 x - sr2fttLo a0 a1 sg0 sg1 x ≠ 0 := by linarith
  simp only [sr2fttSegLam, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  unfold sr2fttQ at *
  field_simp
  unfold sr2fttLo sr2fttHi at *
  ring


/-- A four-term mixture whose values only depend on the anchor. -/
theorem sr2ftt_segL_pair (x g u v : ℚ) :
    ∑ j : Fin 4, sr2fttSegLam a0 a1 sg0 sg1 [x, g] j * (![u, u, v, v] : Fin 4 → ℚ) j =
      (1 - sr2ftT a0.x a1.x x) * u + sr2ftT a0.x a1.x x * v := by
  simp only [Fin.sum_univ_four, sr2fttSegLam, List.headD_cons, List.getD_cons_succ,
    List.getD_cons_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The weights are convex, as a `Sr2ftConvex` at `[x, g]`. -/
theorem sr2ftt_segL_convex' (H : Sr2fttSegH pw inner a0 a1 sg0 sg1) {x g : ℚ}
    (t0 : 0 ≤ sr2ftT a0.x a1.x x) (t1 : sr2ftT a0.x a1.x x ≤ 1)
    (hl : sr2fttLo a0 a1 sg0 sg1 x ≤ g) (hh : g ≤ sr2fttHi a0 a1 sg0 sg1 x) :
    Sr2ftConvex (sr2fttSegLam a0 a1 sg0 sg1 [x, g]) :=
  sr2ftt_segL_convex (pw := pw) (inner := inner) H [x, g] ⟨x, g, rfl, t0, t1, hl, hh⟩

/-- **The mixed state is the child of the mixed anchor state** at `g`, with the mixed common
frame `y` and tag `t`, in the segment's orientation. -/
theorem sr2ftt_segL_st (H : Sr2fttSegH pw inner a0 a1 sg0 sg1) {x g : ℚ}
    (t0 : 0 ≤ sr2ftT a0.x a1.x x) (t1 : sr2ftT a0.x a1.x x ≤ 1)
    (hl : sr2fttLo a0 a1 sg0 sg1 x ≤ g) (hh : g ≤ sr2fttHi a0 a1 sg0 sg1 x) :
    (sr2fttSegL pw inner a0 a1 sg0 sg1).st [x, g] =
      (srCert2.anchorState x).child
        ((1 - sr2ftT a0.x a1.x x) * a0.aff.y + sr2ftT a0.x a1.x x * a1.aff.y)
        ((1 - sr2ftT a0.x a1.x x) * a0.aff.t + sr2ftT a0.x a1.x x * a1.aff.t) g
        sg0.2.2.1.swap := by
  have hc := sr2ftt_segL_convex' H t0 t1 hl hh
  rw [sr2ft_lay_st]
  have hs : (fun j => ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s) = fun j =>
      (srCert2.anchorState ((![a0.x, a0.x, a1.x, a1.x] : Fin 4 → ℚ) j)).child
        ((![a0.aff.y, a0.aff.y, a1.aff.y, a1.aff.y] : Fin 4 → ℚ) j)
        ((![a0.aff.t, a0.aff.t, a1.aff.t, a1.aff.t] : Fin 4 → ℚ) j)
        ((![sg0.1, sg0.2.1, sg1.1, sg1.2.1] : Fin 4 → ℚ) j) sg0.2.2.1.swap
        ((fun _ => 0 : Fin 4 → ℚ) j) ((fun _ => 0 : Fin 4 → ℚ) j) := by
    funext j
    fin_cases j <;> simp [sr2fttSegBlks, sr2fttSegBlk_s]
  rw [hs, ← sr2ft_child_mix, ← sr2ft_anchorState_mix (C := srCert2) hc]
  show (srCert2.anchorState (∑ j : Fin 4, _)).child (∑ j : Fin 4, _) (∑ j : Fin 4, _)
    (∑ j : Fin 4, _) sg0.2.2.1.swap (∑ j : Fin 4, _) (∑ j : Fin 4, _) = _
  rw [sr2ftt_segL_pair, sr2ftt_segL_pair, sr2ftt_segL_pair, sr2ftt_T_mix H.x01]
  have hg := sr2ftt_segL_g (pw := pw) (inner := inner) H (g := g) t0 t1
  simp only [mul_zero, Finset.sum_const_zero]
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [hg]

/-- The setup estimate of a segment kid. -/
theorem sr2ftt_segL_setup (H : Sr2fttSegH pw inner a0 a1 sg0 sg1) :
    Sr2StepSetup (sr2fttSegSpec pw inner a0 a1 sg0 sg1) (sr2fttSegL pw inner a0 a1 sg0 sg1) :=
  sr2ft_setup (sr2ftt_segL_convex H) fun j => by
    obtain ⟨t, ht, hs⟩ := (H.facts j).state
    exact ⟨_, t, ht, hs⟩

/-- `Sr2LaySpecOK` of a segment kid. -/
theorem sr2ftt_segL_ok (hcap : Sr2CapBridgeOK) (H : Sr2fttSegH pw inner a0 a1 sg0 sg1)
    (hcross : ∀ j, ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G +
      sr2stCrossCap ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j) + sr2LSlack ≤
        ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.A) :
    Sr2LaySpecOK (sr2fttSegSpec pw inner a0 a1 sg0 sg1) (sr2fttSegL pw inner a0 a1 sg0 sg1) :=
  sr2ft_laySpecOK (sr2ftt_segL_blocksOK hcap H hcross) (sr2ftt_segL_convex H)

/-- Order, saving and room of a segment kid at `[x, g]`: `d ≤ w ≤ w_mix(x)` and the room. -/
theorem sr2ftt_segL_dw (H : Sr2fttSegH pw inner a0 a1 sg0 sg1) {x g : ℚ}
    (t0 : 0 ≤ sr2ftT a0.x a1.x x) (t1 : sr2ftT a0.x a1.x x ≤ 1)
    (hl : sr2fttLo a0 a1 sg0 sg1 x ≤ g) (hh : g ≤ sr2fttHi a0 a1 sg0 sg1 x) :
    (sr2fttSegSpec pw inner a0 a1 sg0 sg1).d [x, g] ≤ (sr2fttSegSpec pw inner a0 a1 sg0 sg1).w [x, g] ∧
    (sr2fttSegSpec pw inner a0 a1 sg0 sg1).w [x, g] ≤
      (1 - sr2ftT a0.x a1.x x) * a0.w + sr2ftT a0.x a1.x x * a1.w ∧
    Sr2KidRoom ((sr2fttSegSpec pw inner a0 a1 sg0 sg1).st [x, g])
      ((sr2fttSegSpec pw inner a0 a1 sg0 sg1).d [x, g]) := by
  have hc := sr2ftt_segL_convex' H t0 t1 hl hh
  choose t _ hst using fun j => (H.facts (pw := pw) (inner := inner) j).state
  obtain ⟨h1, h2⟩ := sr2ftt_dw_mix hc.nonneg hst
  refine ⟨h1, h2.trans_eq ?_, sr2ftt_room_mix hc hst⟩
  have hp : (fun j => (sr2fttSegBlks pw inner a0 a1 sg0 sg1 j).parent) =
      (![a0.w, a0.w, a1.w, a1.w] : Fin 4 → ℚ) := by
    funext j; fin_cases j <;> simp [sr2fttSegBlks, sr2fttSegBlk_parent]
  show ∑ j : Fin 4, _ * (sr2fttSegBlks pw inner a0 a1 sg0 sg1 j).parent = _
  rw [show (fun j => sr2fttSegLam a0 a1 sg0 sg1 [x, g] j *
      (sr2fttSegBlks pw inner a0 a1 sg0 sg1 j).parent) = fun j =>
      sr2fttSegLam a0 a1 sg0 sg1 [x, g] j * (![a0.w, a0.w, a1.w, a1.w] : Fin 4 → ℚ) j from by
    rw [← hp]]
  exact sr2ftt_segL_pair x g _ _

/-- **The segment saving covers every turn line**: `d ≥ b_u(x) + u g` for both powers, with
the mixed intercepts. -/
theorem sr2ftt_segL_fee (H : Sr2fttSegH pw inner a0 a1 sg0 sg1) {x g : ℚ}
    (t0 : 0 ≤ sr2ftT a0.x a1.x x) (t1 : sr2ftT a0.x a1.x x ≤ 1)
    (hl : sr2fttLo a0 a1 sg0 sg1 x ≤ g) (hh : g ≤ sr2fttHi a0 a1 sg0 sg1 x) :
    (1 - sr2ftT a0.x a1.x x) * a0.base.1 + sr2ftT a0.x a1.x x * a1.base.1 + g * pw.1 ≤
      (sr2fttSegSpec pw inner a0 a1 sg0 sg1).d [x, g] ∧
    (1 - sr2ftT a0.x a1.x x) * a0.base.2 + sr2ftT a0.x a1.x x * a1.base.2 + g * pw.2 ≤
      (sr2fttSegSpec pw inner a0 a1 sg0 sg1).d [x, g] := by
  have hc := sr2ftt_segL_convex' H t0 t1 hl hh
  have hg := sr2ftt_segL_g (pw := pw) (inner := inner) H (g := g) t0 t1
  have hd : ∀ j, (sr2fttSegBlks pw inner a0 a1 sg0 sg1 j).d =
      sr2LTurnFee ((![a0.base, a0.base, a1.base, a1.base] : Fin 4 → ℚ × ℚ) j) pw
        ((![sg0.1, sg0.2.1, sg1.1, sg1.2.1] : Fin 4 → ℚ) j) := by
    intro j; fin_cases j <;> simp [sr2fttSegBlks, sr2fttSegBlk_d]
  have key := fun (i : Fin 2) => sr2ft_mix_le hc.nonneg
    (a := fun j => (if i = 0 then ((![a0.base, a0.base, a1.base, a1.base] : Fin 4 → ℚ × ℚ) j).1
        else ((![a0.base, a0.base, a1.base, a1.base] : Fin 4 → ℚ × ℚ) j).2) +
      ((![sg0.1, sg0.2.1, sg1.1, sg1.2.1] : Fin 4 → ℚ) j) * (if i = 0 then pw.1 else pw.2))
    (b := fun j => (sr2fttSegBlks pw inner a0 a1 sg0 sg1 j).d) fun j => by
      rw [hd j]
      have := sr2LS_turnFee_ge ((![a0.base, a0.base, a1.base, a1.base] : Fin 4 → ℚ × ℚ) j) pw
        ((![sg0.1, sg0.2.1, sg1.1, sg1.2.1] : Fin 4 → ℚ) j)
      split_ifs
      · exact this.1
      · exact this.2
  have k0 := key 0; have k1 := key 1
  simp only [Fin.sum_univ_four, ite_true, ite_false, one_ne_zero] at k0 k1
  simp only [sr2fttSegSpec, sr2ftSpec, Sr2LaySpec.mix, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at k0 k1 hg ⊢
  have e0 : sr2fttSegLam a0 a1 sg0 sg1 [x, g] 0 + sr2fttSegLam a0 a1 sg0 sg1 [x, g] 1 =
      1 - sr2ftT a0.x a1.x x := by simp [sr2fttSegLam]; ring
  have e1 : sr2fttSegLam a0 a1 sg0 sg1 [x, g] 2 + sr2fttSegLam a0 a1 sg0 sg1 [x, g] 3 =
      sr2ftT a0.x a1.x x := by simp [sr2fttSegLam]; ring
  constructor
  · linear_combination k0 - a0.base.1 * e0 - a1.base.1 * e1 - pw.1 * hg
  · linear_combination k1 - a0.base.2 * e0 - a1.base.2 * e1 - pw.2 * hg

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
# Shared-rows 2.8532298: family facts, segments and the tail leaf of a turn family
(`ModSr2FamTreeTurnTail`)

* `sr2ftt_turnFam`: the root family facts `Sr2ftTurnFam` from the certificate (gates via the cap
  bridge, tags from the affine guards);
* `sr2fttSg a br j`: segment `j` of an anchor, and `sr2ftt_segH`: the two anchors' segment `j`
  satisfy `Sr2fttSegH`;
* `sr2ftt_root_child`: the child of the root at `x = e/L`, `g = Σσ/L` is the child of the anchor
  state at `x` with the mixed frame and tag;
* `sr2fttTailSpec`: the tail leaf beyond the mixed top knot at the **unswapped** child (direct
  lookup with saving `G = g` at the parent order), and `sr2ftt_tail_direct` (`Sr2DirectOK`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## Family facts from the certificate -/

/-- Root anchor blocks are certificate pieces. -/
theorem sr2ftt_rootBlk_sub {f : Fin 6} {pw : ℚ × ℚ} {br : List Sr2Mode} {inner : Sr2Inner}
    {a0 a1 : Sr2TurnAnchor} (hk : (srCert2Fam f).kind = .turn pw br inner a0 a1)
    {a : Sr2TurnAnchor} (ha : a = a0 ∨ a = a1) : Sr2fthSub (sr2stBlockLog (sr2ftTurnBlk pw a)) := by
  obtain ⟨side, hside⟩ : ∃ side, sr2LTurnAnchorLog srCert2 pw br inner a =
      sr2LAnchorLog srCert2 (srCert2Fam f).kind side := by
    rcases ha with rfl | rfl
    · exact ⟨false, by rw [hk]; rfl⟩
    · exact ⟨true, by rw [hk]; rfl⟩
  refine ⟨f, side, ?_⟩
  rw [← hside]
  show sr2LAffineLog _ _ _ _ _ _ _ <:+: _
  unfold sr2LTurnAnchorLog sr2LTurnLog; sr2fth_infix

/-- The root family facts of a turn family. -/
theorem sr2ftt_turnFam (hcap : Sr2CapBridgeOK) {f : Fin 6} {pw : ℚ × ℚ} {br : List Sr2Mode}
    {inner : Sr2Inner} {a0 a1 : Sr2TurnAnchor}
    (hk : (srCert2Fam f).kind = .turn pw br inner a0 a1) : Sr2ftTurnFam f pw br inner a0 a1 := by
  have s0 := sr2ftt_rootBlk_sub hk (Or.inl rfl)
  have s1 := sr2ftt_rootBlk_sub hk (Or.inr rfl)
  exact sr2ft_turnFam_of hk (sr2ftt_affine_state s0.ok).1 (sr2ftt_affine_state s1.ok).1
    (sr2fth_gate_of_sub hcap s0) (sr2fth_gate_of_sub hcap s1)

/-! ## Segments -/

/-- Default segment word. -/
def sr2fttWord0 : Sr2SegWord := .last 0 { k := 0, m := 0, f := 0, o := 0 }

/-- Segment `j` of an anchor: `(knot j, knot (j+1), mode, words)`. -/
def sr2fttSg (a : Sr2TurnAnchor) (br : List Sr2Mode) (j : ℕ) : Sr2fttSegT :=
  (a.knots.getD j 0, a.knots.getD (j + 1) 0, br.getD j ⟨false, .last⟩,
    a.steps.getD j (sr2fttWord0, sr2fttWord0))

theorem sr2ftt_sg_mem {a : Sr2TurnAnchor} {br : List Sr2Mode}
    (hs : a.knots.length = br.length + 1 ∧ br.length = a.steps.length) {j : ℕ}
    (hj : j < br.length) : sr2fttSg a br j ∈ sr2LTurnSegs a br := by
  have h1 : j < a.knots.length := by omega
  have h2 : j < a.knots.tail.length := by simp; omega
  have h3 : j < a.steps.length := by omega
  have hl : j < (sr2LTurnSegs a br).length := by
    simp [sr2LTurnSegs]; omega
  have he : (sr2LTurnSegs a br)[j] = sr2fttSg a br j := by
    simp only [sr2LTurnSegs, List.getElem_zip, sr2fttSg, List.getElem_tail,
      List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ h3,
      List.getD_eq_getElem _ _ (show j + 1 < a.knots.length by omega)]
  rw [← he]; exact List.getElem_mem hl

section

variable {f : Fin 6} {pw : ℚ × ℚ} {br : List Sr2Mode} {inner : Sr2Inner} {a0 a1 : Sr2TurnAnchor}

/-- The two anchors' segment `j` satisfy the segment hypotheses. -/
theorem sr2ftt_segH (hk : (srCert2Fam f).kind = .turn pw br inner a0 a1)
    (H : Sr2ftTurnFam f pw br inner a0 a1) {j : ℕ} (hj : j < br.length) :
    Sr2fttSegH pw inner a0 a1 (sr2fttSg a0 br j) (sr2fttSg a1 br j) := by
  have m0 := sr2ftt_sg_mem H.ok0.shape hj
  have m1 := sr2ftt_sg_mem H.ok1.shape hj
  obtain ⟨l0, r0⟩ := sr2ftt_seg_sub hk (Or.inl rfl) m0
  obtain ⟨l1, r1⟩ := sr2ftt_seg_sub hk (Or.inr rfl) m1
  have x01 : a0.x < a1.x := by rw [H.x0, H.x1]; exact H.lt
  exact ⟨rfl, (H.ok0.segs _ m0).1, (H.ok1.segs _ m1).1, x01, l0, r0, l1, r1⟩

/-! ## The root child -/

theorem sr2ftt_famSt (x : ℚ) : (sr2fsFamSpec f).st [x] = srCert2.anchorState x := by
  simp only [sr2fsFamSpec, List.headD_cons, SrCert2.anchorState, sr2ft_cert_nu, sr2ft_cert_invc]

/-- Mixed common frame of the root at `x`. -/
def sr2fttY (a0 a1 : Sr2TurnAnchor) (x : ℚ) : ℚ :=
  (1 - sr2ftT a0.x a1.x x) * a0.aff.y + sr2ftT a0.x a1.x x * a1.aff.y

/-- Mixed tag of the root at `x`. -/
def sr2fttTg (a0 a1 : Sr2TurnAnchor) (x : ℚ) : ℚ :=
  (1 - sr2ftT a0.x a1.x x) * a0.aff.t + sr2ftT a0.x a1.x x * a1.aff.t

/-- The root child: `anchorState(x).child y(x) t(x) g sw`. -/
theorem sr2ftt_root_child (N e : ℕ) (σs : List ℕ) {p : ℕ} (hp : p < 2) (sw : Bool) :
    sr2stChild (sr2fsFamSpec f) (sr2ftTurnRootL pw a0 a1) N [e] σs p sw =
      (srCert2.anchorState (srExchRate N e)).child (sr2fttY a0 a1 (srExchRate N e))
        (sr2fttTg a0 a1 (srExchRate N e)) (srExchRate N σs.sum) sw := by
  unfold sr2stChild
  simp only [List.map_cons, List.map_nil, sr2ftTurnRootL_mix, sr2ftt_famSt]
  interval_cases p <;>
    simp [Sr2LaySpec.pop, sr2stBlockPops, sr2ftTurnBlk, sr2fttY, sr2fttTg, SrCert2.anchorState]


/-! ## The tail leaf -/

/-- Mixed top knot. -/
def sr2fttTop (a0 a1 : Sr2TurnAnchor) (x : ℚ) : ℚ :=
  (1 - sr2ftT a0.x a1.x x) * a0.knots.getLastD 0 + sr2ftT a0.x a1.x x * a1.knots.getLastD 0

/-- The unswapped root child at `(x, g)`. -/
def sr2fttTailSt (a0 a1 : Sr2TurnAnchor) (x g : ℚ) : Sr2Lists :=
  (srCert2.anchorState x).child (sr2fttY a0 a1 x) (sr2fttTg a0 a1 x) g false

/-- **Tail leaf**: beyond the mixed top knot, direct lookup at the unswapped child, with saving
`G = g` at the parent order. -/
def sr2fttTailSpec (f : Fin 6) (a0 a1 : Sr2TurnAnchor) : Sr2NodeSpec where
  dom xs := ∃ x g, xs = [x, g] ∧ srInFamInterval2 f x ∧ sr2fttTop a0 a1 x ≤ g ∧ 0 ≤ g ∧
    0 ≤ (sr2fttTailSt a0 a1 x g).R ∧ (sr2fttTailSt a0 a1 x g).G ≤ (sr2fttTailSt a0 a1 x g).B ∧
    (sr2fttTailSt a0 a1 x g).G ≤ (sr2fttTailSt a0 a1 x g).A
  st xs := sr2fttTailSt a0 a1 (xs.headD 0) (xs.getD 1 0)
  w xs := srFamOrder2 f (xs.headD 0)
  d xs := xs.getD 1 0

/-- `T(x) ∈ [0, 1]` on a family's range. -/
theorem sr2ftt_T_unit (H : Sr2ftTurnFam f pw br inner a0 a1) {x : ℚ}
    (hx : srInFamInterval2 f x) : 0 ≤ sr2ftT a0.x a1.x x ∧ sr2ftT a0.x a1.x x ≤ 1 := by
  have hc := sr2ft_turnRoot_convex H [x] ⟨x, rfl, hx⟩
  have h0 := hc.nonneg 0; have h1 := hc.nonneg 1
  simp [sr2ftTurnRootL, sr2ftTurnLam] at h0 h1
  exact ⟨h1, h0⟩

/-- The order of a turn family at `x` is the anchor mixture, and lies in `[x, 1/3)`. -/
theorem sr2ftt_order (H : Sr2ftTurnFam f pw br inner a0 a1) {x : ℚ}
    (hx : srInFamInterval2 f x) :
    srFamOrder2 f x = (1 - sr2ftT a0.x a1.x x) * a0.w + sr2ftT a0.x a1.x x * a1.w ∧
      0 ≤ x ∧ x ≤ srFamOrder2 f x ∧ srFamOrder2 f x < 1 / 3 := by
  obtain ⟨t0, t1⟩ := sr2ftt_T_unit H hx
  have hw := (sr2ft_turnRoot_interp H x).2.1
  rw [sr2ftTurnRootL_mix] at hw
  simp only [sr2fsFamSpec, List.headD_cons, sr2ftTurnRootL, sr2ftTurnBlk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons] at hw
  have hxm := sr2ftt_T_mix (show a0.x < a1.x by rw [H.x0, H.x1]; exact H.lt) x
  have s0 := H.ok0.state; have s1 := H.ok1.state
  have e0 := s0.X_nonneg; have e1 := s1.X_nonneg; have l0 := s0.X_le; have l1 := s1.X_le
  have w0 := s0.w_lt; have w1 := s1.w_lt; have hσ := sr2LSlack_pos
  simp only [SrCert2.anchorState] at e0 e1 l0 l1
  refine ⟨hw, ?_, ?_, ?_⟩
  · rw [← hxm]; exact sr2LS_mix_ge e0 e1 t0 t1
  · rw [hw]; conv_lhs => rw [← hxm]
    exact sr2LS_mix_le2 l0 l1 t0 t1
  · rw [hw]
    have := sr2LS_mix_le (K := 1 / 3 - sr2LSlack) (a := a0.w) (b := a1.w) (by linarith)
      (by linarith) t0 t1
    linarith

/-- The tail leaf is a direct-dictionary leaf. -/
theorem sr2ftt_tail_direct (H : Sr2ftTurnFam f pw br inner a0 a1) :
    Sr2DirectOK (sr2fttTailSpec f a0 a1) := by
  rintro xs ⟨x, g, rfl, hx, -, hg0, hR, hGB, hGA⟩
  obtain ⟨-, hx0, hxw, hw3⟩ := sr2ftt_order H hx
  simp only [sr2fttTailSpec, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero]
  simp only [sr2fttTailSt, Sr2Lists.child, SrCert2.anchorState, Bool.false_eq_true,
    ↓reduceIte] at hR hGB hGA ⊢
  have hν : srCert2.nu = srNu2 := sr2ft_cert_nu
  refine ⟨hR, by linarith, ?_, hg0, hGA, hGB, by linarith, by linarith, le_rfl⟩
  rw [hν]; norm_num [srNu2]; linarith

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
# Shared-rows 2.8532298: the root route of a turn family (`ModSr2FamTreeTurnTop`)

* `sr2fttB`: the generic intercepts `b p α xs = Σ_j λ_j (d_j − gain_{j,α}) + 3σ/4` of a mixture
  layout (`σ = sr2LSlack`; the return (6) `d + 3σ/4 ≤ b + gain` of `Sr2StepData.hret` then holds
  with equality, `sr2ftt_ret`).
* knot facts (`sr2ftt_lo_zero`, `sr2ftt_lo_succ`, `sr2ftt_top_eq`) and the two root bounds
  `sr2ftt_root_bu` (intercept + powers ≤ mixed turn line) and `sr2ftt_tail_line` (the line is
  below `g` from the mixed top knot on).
The route itself is built in `ModSr2FamTreeTRoot` (expression guards of `ModSr2FamTreeTE`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## Generic intercepts -/

/-- Intercepts of a mixture layout: `b p α xs = Σ_j λ_j (d_j − gain_{j,α}) + 3σ/4`. -/
def sr2fttB (L : Sr2LaySpec) (p α : ℕ) (xs : List ℚ) : ℚ :=
  (L.mix xs fun j => (L.blk j).d - (L.alt j p α).gain) + 3 * sr2LSlack / 4

/-- The return (6) of a mixture layout with the generic intercepts. -/
theorem sr2ftt_ret {S : Sr2NodeSpec} {L : Sr2LaySpec}
    (hd : ∀ xs, S.dom xs → S.d xs = L.mix xs fun j => (L.blk j).d) :
    ∀ xs, S.dom xs → ∀ p < L.np, ∀ α < L.na p,
      S.d xs + 3 * sr2LSlack / 4 ≤ sr2fttB L p α xs + L.gain p α xs := by
  intro xs hx p _ α _
  rw [hd xs hx]
  simp only [sr2fttB, Sr2LaySpec.gain, Sr2LaySpec.mix]
  rw [add_right_comm, ← sr2ft_mix_add]
  simp only [sub_add_cancel, le_refl]

/-! ## Small facts -/



theorem sr2ftt_exch_eq (N e : ℕ) :
    srExchRate N e = (e : ℚ) / ((max 1 (Nat.log2 N) : ℕ) : ℚ) := by
  unfold srExchRate; push_cast; rfl


theorem sr2ftt_exch_add (N a b : ℕ) :
    srExchRate N (a + b) = srExchRate N a + srExchRate N b := by
  simp only [sr2ftt_exch_eq]; push_cast; ring

/-! ## The root route -/

section

variable {f : Fin 6} {pw : ℚ × ℚ} {br : List Sr2Mode} {inner : Sr2Inner} {a0 a1 : Sr2TurnAnchor}

theorem sr2ftt_lo_succ (j : ℕ) (x : ℚ) :
    sr2fttLo a0 a1 (sr2fttSg a0 br (j + 1)) (sr2fttSg a1 br (j + 1)) x =
      sr2fttHi a0 a1 (sr2fttSg a0 br j) (sr2fttSg a1 br j) x := rfl

theorem sr2ftt_knot0 {a : Sr2TurnAnchor} (h : a.knots.head? = some 0) : a.knots.getD 0 0 = 0 := by
  cases hk : a.knots with
  | nil => rw [hk] at h; simp at h
  | cons k ks => rw [hk] at h; simp at h; simp [h]

theorem sr2ftt_lo_zero (H : Sr2ftTurnFam f pw br inner a0 a1) (x : ℚ) :
    sr2fttLo a0 a1 (sr2fttSg a0 br 0) (sr2fttSg a1 br 0) x = 0 := by
  simp only [sr2fttLo, sr2fttSg, sr2ftt_knot0 H.ok0.knots0, sr2ftt_knot0 H.ok1.knots0]; ring

theorem sr2ftt_lastD {l : List ℚ} {n : ℕ} (h : l.length = n + 1) : l.getLastD 0 = l.getD n 0 := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, h]
  simp


/-- The root intercept plus the crossing powers is at most the mixed turn line. -/
theorem sr2ftt_root_bu (H : Sr2ftTurnFam f pw br inner a0 a1) {x : ℚ}
    (hx : srInFamInterval2 f x) (N s0 s1 : ℕ) {p : ℕ} (hp : p < 2) :
    sr2fttB (sr2ftTurnRootL pw a0 a1) p 0 [x] + (sr2ftTurnRootL pw a0 a1).usig N p 0 [s0, s1] ≤
      (1 - sr2ftT a0.x a1.x x) * (if p = 0 then a0.base.1 else a0.base.2) +
        sr2ftT a0.x a1.x x * (if p = 0 then a1.base.1 else a1.base.2) +
        srExchRate N (s0 + s1) * (if p = 0 then pw.1 else pw.2) := by
  obtain ⟨t0, t1⟩ := sr2ftt_T_unit H hx
  have r0m := H.ok0.ret_main; have r0p := H.ok0.ret_pure
  have r1m := H.ok1.ret_main; have r1p := H.ok1.ret_pure
  have hσ := sr2LSlack_pos
  rw [sr2ftt_exch_add]
  simp only [sr2fttB, sr2ftTurnRootL_mix, Sr2LaySpec.usig, Fin.sum_univ_two, List.headD_cons]
  interval_cases p <;>
    simp [Sr2LaySpec.alt, Sr2LaySpec.pop, sr2stBlockPops, sr2ftTurnBlk] <;> nlinarith

/-- The mixed turn line is below `g` from the mixed top knot on. -/
theorem sr2ftt_tail_line (H : Sr2ftTurnFam f pw br inner a0 a1) {x g : ℚ}
    (hx : srInFamInterval2 f x) (hg : sr2fttTop a0 a1 x ≤ g) {p : ℕ} :
    (1 - sr2ftT a0.x a1.x x) * (if p = 0 then a0.base.1 else a0.base.2) +
        sr2ftT a0.x a1.x x * (if p = 0 then a1.base.1 else a1.base.2) +
        g * (if p = 0 then pw.1 else pw.2) ≤ g := by
  obtain ⟨t0, t1⟩ := sr2ftt_T_unit H hx
  have k0 := H.ok0.tail; have k1 := H.ok1.tail
  have f0 := sr2LS_turnFee_ge a0.base pw (a0.knots.getLastD 0)
  have f1 := sr2LS_turnFee_ge a1.base pw (a1.knots.getLastD 0)
  have pw0 := H.ok0.powers
  have hσ := sr2LSlack_pos
  unfold sr2fttTop at hg
  set T := sr2ftT a0.x a1.x x
  set u := if p = 0 then pw.1 else pw.2
  have hu : 0 ≤ u ∧ u ≤ 1 := by
    simp only [u]; split_ifs <;> constructor <;> linarith [pw0.1, pw0.2.1, pw0.2.2.1, pw0.2.2.2]
  have hb0 : (if p = 0 then a0.base.1 else a0.base.2) + a0.knots.getLastD 0 * u ≤
      a0.knots.getLastD 0 := by simp only [u]; split_ifs <;> linarith [f0.1, f0.2]
  have hb1 : (if p = 0 then a1.base.1 else a1.base.2) + a1.knots.getLastD 0 * u ≤
      a1.knots.getLastD 0 := by simp only [u]; split_ifs <;> linarith [f1.1, f1.2]
  have := mul_nonneg (sub_nonneg.2 hg) (sub_nonneg.2 hu.2)
  nlinarith [mul_le_mul_of_nonneg_left hb0 (by linarith : (0 : ℚ) ≤ 1 - T),
    mul_le_mul_of_nonneg_left hb1 t0]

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
# Shared-rows 2.8532298: middle nodes of the turn trees (`ModSr2FamTreeTMid`)

A *middle node* is a mixture node `S = sr2ftSpec dom L` (a turn segment of term masked or
visible) with two kids: the pair layout of last products `sr2ftpTree L D m dom` (orientation
`D.sw`) for total crossing rates `s ≤ Q(xs)`, and the direct child leaf above. The guard
`Q(xs) − s ≥ 0` is an expression in the route rates (`sr2fteTest`).

* `sr2ftmd_pln_kid`: the route conditions for the pair-layout kid from the requirement bound
  `b + Σuσ ≤ d_kid`;
* `sr2ftmd_dcl_kid'`: the direct child leaf for a population with the same widths as `p0`;
* `sr2ftmd_treeOK`: the middle node is an OK tree.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## Child congruence -/

/-- Populations `p` and `p0` have the same widths at every block. -/
def Sr2ftmdSamePop (L : Sr2LaySpec) (p p0 : ℕ) : Prop :=
  ∀ j, (L.pop j p).y = (L.pop j p0).y ∧ (L.pop j p).t = (L.pop j p0).t ∧
    (L.pop j p).r = (L.pop j p0).r ∧ (L.pop j p).D = (L.pop j p0).D


theorem sr2ftmd_child_R (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es σs : List ℕ) (p : ℕ)
    (sw : Bool) : (sr2stChild S L N es σs p sw).R = (sr2stChild S L N es σs p false).R := by
  cases sw <;> rfl

/-- The direct child leaf of `p0` serves population `p` with the same widths. -/
theorem sr2ftmd_dcl_kid' {m : ℕ} {S : Sr2NodeSpec} {L : Sr2LaySpec} {b : ℕ → ℕ → List ℚ → ℚ}
    {N p p0 : ℕ} {es σs : List ℕ} (hpp : Sr2ftmdSamePop L p p0) (hes : es.length = m)
    (hdom : S.dom (es.map (srExchRate N))) (hr : ∀ j, (L.pop j p0).r = 0)
    (hset : ∃ pa t k : ℚ, Sr2StateInv sr2LSlack (S.st (es.map (srExchRate N))) pa
      (S.w (es.map (srExchRate N))) (S.d (es.map (srExchRate N))) k t)
    (hR : 0 ≤ (sr2stChild S L N es σs p false).R)
    (hG : (sr2stChild S L N es σs p false).G ≤ (sr2stChild S L N es σs p false).B ∧
      (sr2stChild S L N es σs p false).G ≤ (sr2stChild S L N es σs p false).A)
    {α : ℕ} (hα : α < L.na p)
    (hreq : b p α (es.map (srExchRate N)) + L.usig N p α σs ≤
      (sr2stChild S L N es σs p false).G) :
    Sr2ftmKidOK S L b N es σs p (sr2ftmDcl m S L p0) ((es ++ [σs.sum]).map (srExchRate N))
      false := by
  have e : sr2ftmChildAt S L p0 = sr2ftmChildAt S L p := by
    funext xs s
    unfold sr2ftmChildAt
    have e1 : (fun j => (L.pop j p).y) = fun j => (L.pop j p0).y := funext fun j => (hpp j).1
    have e2 : (fun j => (L.pop j p).t) = fun j => (L.pop j p0).t := funext fun j => (hpp j).2.1
    have e3 : (fun j => (L.pop j p).r) = fun j => (L.pop j p0).r := funext fun j => (hpp j).2.2.1
    have e4 : (fun j => (L.pop j p).D) = fun j => (L.pop j p0).D := funext fun j => (hpp j).2.2.2
    rw [e1, e2, e3, e4]
  have hK : sr2ftmDcl m S L p0 = sr2ftmDcl m S L p := by
    unfold sr2ftmDcl; rw [e]
  have hr' : ∀ j, (L.pop j p).r = 0 := fun j => by rw [(hpp j).2.2.1]; exact hr j
  rw [hK]
  exact sr2ftm_dcl_kid (b := b) (α := α) hes hdom hr' hset hR hG hα hreq

/-! ## The pair-layout kid -/

section

theorem sr2ftp_blk_fun {L : Sr2LaySpec} {D : Sr2ftpD L} {m : ℕ} (f : Sr2Block → ℚ) :
    (fun i => f ((sr2ftpL L D m).blk i)) = Fin.append (fun j => f (D.b0 j)) (fun j => f (D.b1 j)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [sr2ftpL, Fin.append_left]
  · simp only [sr2ftpL, Fin.append_right]

variable {dom : List ℚ → Prop} {L : Sr2LaySpec} {D : Sr2ftpD L} {m : ℕ}

/-- **Route conditions of the pair-layout kid** at total crossing rate `s ≤ Den`. -/
theorem sr2ftmd_pln_kid (H : Sr2ftpOK L D) (HN : Sr2ftmLN (sr2ftpL L D m))
    (hc : ∀ xs, dom xs → Sr2ftConvex (L.lam xs)) {b : ℕ → ℕ → List ℚ → ℚ}
    {N p : ℕ} {es σs : List ℕ} (hes : es.length = m) (hdom : dom (es.map (srExchRate N)))
    (hpop : ∀ j, (L.pop j p).y = D.src j ∧ (L.pop j p).t = D.tgt j ∧ (L.pop j p).r = 0 ∧
      (L.pop j p).D = 0)
    (hR : 0 ≤ (sr2stChild (sr2ftSpec dom L) L N es σs p false).R)
    (hw : ∀ j, (D.b0 j).w ≤ (L.blk j).w ∧ (D.b1 j).w ≤ (L.blk j).w)
    (hD : 0 < sr2ftpDen L D (es.map (srExchRate N)))
    (hs : srExchRate N σs.sum ≤ sr2ftpDen L D (es.map (srExchRate N)))
    (hreq : ∃ α < L.na p, b p α (es.map (srExchRate N)) + L.usig N p α σs ≤
      (sr2ftSpec (sr2ftpDom L D m dom) (sr2ftpL L D m)).d ((es ++ [σs.sum]).map (srExchRate N))) :
    Sr2ftmKidOK (sr2ftSpec dom L) L b N es σs p
      (sr2ftSpec (sr2ftpDom L D m dom) (sr2ftpL L D m)) ((es ++ [σs.sum]).map (srExchRate N))
      D.sw := by
  set xs := es.map (srExchRate N) with hxs
  have hm : xs.length = m := by simp [hxs, hes]
  have hys : (es ++ [σs.sum]).map (srExchRate N) = xs ++ [srExchRate N σs.sum] := by simp [hxs]
  have hs0 := sr2ftm_exch_nonneg N σs.sum
  have hK : sr2ftpDom L D m dom (xs ++ [srExchRate N σs.sum]) :=
    ⟨xs, _, rfl, hm, hdom, hs0, hs, hD⟩
  have hcv := sr2ftp_convex (m := m) hc hK
  have hst := sr2ftp_st (s := srExchRate N σs.sum) H hc hm hdom hD
  have hchild : sr2stChild (sr2ftSpec dom L) L N es σs p D.sw =
      (sr2ftpL L D m).st (xs ++ [srExchRate N σs.sum]) := by
    rw [hst]
    have e1 : (fun j => (L.pop j p).y) = D.src := funext fun j => (hpop j).1
    have e2 : (fun j => (L.pop j p).t) = D.tgt := funext fun j => (hpop j).2.1
    have e3 : (fun j => (L.pop j p).r) = fun _ => 0 := funext fun j => (hpop j).2.2.1
    have e4 : (fun j => (L.pop j p).D) = fun _ => 0 := funext fun j => (hpop j).2.2.2
    simp only [sr2stChild, e1, e2, e3, e4, ← hxs, sr2ftSpec]
    simp [Sr2LaySpec.mix]
  rw [hys]
  have hroom := sr2ftt_room_mix hcv (fun i => (HN.visOK i).choose_spec.2.state)
  have hdw := sr2ftt_dw_mix hcv.nonneg (fun i => (HN.visOK i).choose_spec.2.state)
  obtain ⟨α, hα, hle⟩ := hreq
  rw [hys] at hle
  refine ⟨hK, ?_, ?_, ?_, α, hα, ?_, Or.inr ?_⟩
  · show 0 ≤ ((sr2ftpL L D m).st _).R
    rw [← hchild, sr2ftmd_child_R]; exact hR
  · show (sr2ftpL L D m).mix _ (fun i => ((sr2ftpL L D m).blk i).w) ≤ L.mix xs _
    rw [sr2ftp_blk_fun (fun b => b.w), sr2ftp_mix hm]
    have hc' := hc xs hdom
    have r0 : 0 ≤ srExchRate N σs.sum / sr2ftpDen L D xs := div_nonneg hs0 hD.le
    have r1 : srExchRate N σs.sum / sr2ftpDen L D xs ≤ 1 := (div_le_one hD).2 hs
    have a1 := sr2ft_mix_le hc'.nonneg (a := fun j => (D.b0 j).w) (b := fun j => (L.blk j).w)
      fun j => (hw j).1
    have a2 := sr2ft_mix_le hc'.nonneg (a := fun j => (D.b1 j).w) (b := fun j => (L.blk j).w)
      fun j => (hw j).2
    simp only [Sr2LaySpec.mix, sr2ft_mix_sub] at a1 a2 ⊢
    nlinarith
  · exact hroom
  · show sr2fsF ((sr2ftpL L D m).st _) - _ + sr2stPad (sr2stChild _ L N es σs p D.sw) _ ≤ _
    have e : sr2stPad ((sr2ftpL L D m).st (xs ++ [srExchRate N σs.sum]))
        ((sr2ftSpec (sr2ftpDom L D m dom) (sr2ftpL L D m)).st (xs ++ [srExchRate N σs.sum])) = 0 :=
      sr2ftm_pad_self _
    rw [hchild, e]; linarith
  · exact hle.trans hdw.1

end

/-! ## Saving of the pair-layout kid -/

theorem sr2ftmd_pln_d {dom : List ℚ → Prop} {L : Sr2LaySpec} {D : Sr2ftpD L} {m : ℕ}
    {xs : List ℚ} (hm : xs.length = m) (s : ℚ) :
    (sr2ftSpec (sr2ftpDom L D m dom) (sr2ftpL L D m)).d (xs ++ [s]) =
      L.mix xs (fun j => (D.b0 j).d) +
        s / sr2ftpDen L D xs * L.mix xs (fun j => (D.b1 j).d - (D.b0 j).d) := by
  show (sr2ftpL L D m).mix _ (fun i => ((sr2ftpL L D m).blk i).d) = _
  rw [sr2ftp_blk_fun (fun b => b.d), sr2ftp_mix hm]

/-! ## The route of a middle node -/

/-- Rates of the route variables agree with the parameters. -/
theorem sr2ftmd_rates_agree (N : ℕ) {es : List ℕ} (σs : List ℕ) {m : ℕ} (hes : es.length = m) :
    ∀ i < m, sr2fthRates N es σs i = (es.map (srExchRate N)).getD i 0 := by
  intro i hi
  simp only [sr2fthRates, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (show i < es.length by omega), List.getElem?_map]
  rw [List.getElem?_eq_getElem (show i < es.length by omega)]
  simp

theorem sr2ftmd_rates_sig (N : ℕ) {es σs : List ℕ} {m nb : ℕ} (hes : es.length = m)
    (hσ : σs.length = nb) :
    (sr2fteSum (List.ofFn fun j : Fin nb => Sr2fteE.v (m + j))).eval (sr2fthRates N es σs) =
      srExchRate N σs.sum := by
  rw [sr2fte_sum_eval, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp, Sr2fteE.eval, sr2fthRates]
  rw [sr2ftm_exch_sum, ← sr2ftm_sum_fin (srExchRate N) σs nb hσ]
  refine Finset.sum_congr rfl fun j _ => ?_
  subst hes
  rw [sr2ftm_getD_app]

/-- The guard expression `Q − s`. -/
def sr2ftmdG {n : ℕ} (lamE : Fin n → Sr2fteE) (q : Fin n → ℚ) (m nb : ℕ) : Sr2fteE :=
  .sub (sr2fteMix lamE q) (sr2fteSum (List.ofFn fun j : Fin nb => Sr2fteE.v (m + j)))

/-- The route tree of a middle node. -/
def sr2ftmdRT {n : ℕ} (lamE : Fin n → Sr2fteE) (q : Fin n → ℚ) (m nb : ℕ) (sw : Bool) :
    Sr2fpDL (Sr2frLeaf 2) :=
  sr2fteTest (sr2ftmdG lamE q m nb) (.leaf (0, sr2ftmOuts m nb, sw))
    (.leaf (1, sr2ftmOuts m nb, false))

theorem sr2ftmd_route_eq {dom : List ℚ → Prop} {L : Sr2LaySpec} {m : ℕ}
    {lamE : Fin L.nb → Sr2fteE} (hlam : Sr2ftmLamE dom L m lamE) (q : Fin L.nb → ℚ) (sw : Bool)
    {N p : ℕ} {es σs : List ℕ} (hdom : dom (es.map (srExchRate N))) (hσ : σs.length = L.nb) :
    sr2frRoute (sr2ftmdRT lamE q m L.nb sw).homT (max 1 (Nat.log2 N)) p es σs =
      if L.mix (es.map (srExchRate N)) q - srExchRate N σs.sum < 0 then
        ((1 : Fin 2), es ++ [σs.sum], false) else ((0 : Fin 2), es ++ [σs.sum], sw) := by
  have hes : es.length = m := by simpa using (hlam _ hdom).1
  have hag := sr2ftmd_rates_agree N σs hes
  have M := sr2ftm_mix_eval hlam hdom hag q
  have hdf : (sr2ftmdG lamE q m L.nb).Df (sr2fthRates N es σs) := by
    refine ⟨M.1, sr2fte_sum_df _ _ fun e he => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 he; trivial
  have hev : (sr2ftmdG lamE q m L.nb).eval (sr2fthRates N es σs) =
      L.mix (es.map (srExchRate N)) q - srExchRate N σs.sum := by
    simp only [sr2ftmdG, Sr2fteE.eval, M.2, sr2ftmd_rates_sig N hes hσ]
  rw [sr2fr_route_eq, sr2fth_route_rates, sr2ftmdRT, sr2fte_test_eval _ _ hdf, hev]
  split_ifs <;> simp [Sr2fpDL.eval, sr2ftm_outs_eval _ hes hσ]

/-! ## The middle node -/

/-- The tree of a middle node. -/
def sr2ftmdTree (dom : List ℚ → Prop) (L : Sr2LaySpec) (D : Sr2ftpD L) (m : ℕ) :
    Sr2SchedTree :=
  .step (sr2ftSpec dom L) 2 ![sr2ftpTree L D m dom, .direct (sr2ftmDcl m (sr2ftSpec dom L) L 0)]

/-- Facts of a middle node. -/
structure Sr2ftmdFacts (dom : List ℚ → Prop) (L : Sr2LaySpec) (D : Sr2ftpD L) (m : ℕ)
    (lamE : Fin L.nb → Sr2fteE) (q : Fin L.nb → ℚ) : Prop where
  hL : Sr2LaySpecOK (sr2ftSpec dom L) L
  setup : Sr2StepSetup (sr2ftSpec dom L) L
  lam : Sr2ftmLamE dom L m lamE
  conv : ∀ xs, dom xs → Sr2ftConvex (L.lam xs)
  bd : ∃ B : ℚ, ∀ xs, dom xs → ∀ x ∈ xs, x ≤ B
  F : ∀ j, sr2fsF (L.blk j).s ≤ 3
  pair : Sr2ftpOK L D
  LN : Sr2ftmLN (sr2ftpL L D m)
  F0 : ∀ j, sr2fsF (D.b0 j).s ≤ 3
  F1 : ∀ j, sr2fsF (D.b1 j).s ≤ 3
  w : ∀ j, (D.b0 j).w ≤ (L.blk j).w ∧ (D.b1 j).w ≤ (L.blk j).w
  pop : ∀ p < L.np, ∀ j, (L.pop j p).y = D.src j ∧ (L.pop j p).t = D.tgt j ∧
    (L.pop j p).r = 0 ∧ (L.pop j p).D = 0
  Q : ∀ xs, dom xs → L.mix xs q ≤ sr2ftpDen L D xs
  den : ∀ xs, dom xs → 0 < sr2ftpDen L D xs
  /-- Requirement below the guard: paid by the pair layout. -/
  reqP : ∀ (N : ℕ) (es σs : List ℕ) (p : ℕ), dom (es.map (srExchRate N)) → p < L.np →
    σs.length = L.nb → srExchRate N σs.sum ≤ L.mix (es.map (srExchRate N)) q →
    ∃ α < L.na p, sr2ftmB L p α (es.map (srExchRate N)) + L.usig N p α σs ≤
      L.mix (es.map (srExchRate N)) (fun j => (D.b0 j).d) +
        srExchRate N σs.sum / sr2ftpDen L D (es.map (srExchRate N)) *
          L.mix (es.map (srExchRate N)) (fun j => (D.b1 j).d - (D.b0 j).d)
  /-- Requirement above the guard: at most the child's `G`. -/
  reqD : ∀ (N : ℕ) (es σs : List ℕ) (p : ℕ), dom (es.map (srExchRate N)) → p < L.np →
    σs.length = L.nb → L.mix (es.map (srExchRate N)) q < srExchRate N σs.sum →
    ∃ α < L.na p, sr2ftmB L p α (es.map (srExchRate N)) + L.usig N p α σs ≤
      (L.st (es.map (srExchRate N))).G + srExchRate N σs.sum

section
variable {dom : List ℚ → Prop} {L : Sr2LaySpec} {D : Sr2ftpD L} {m : ℕ}
  {lamE : Fin L.nb → Sr2fteE} {q : Fin L.nb → ℚ}

theorem Sr2ftmdFacts.routeOK (H : Sr2ftmdFacts dom L D m lamE q) :
    Sr2RouteOK (sr2ftSpec dom L) L (sr2ftmB L)
      ![sr2ftSpec (sr2ftpDom L D m dom) (sr2ftpL L D m), sr2ftmDcl m (sr2ftSpec dom L) L 0]
      (sr2frRoute (sr2ftmdRT lamE q m L.nb D.sw).homT) := by
  intro N es σs p hdom hp hσ hR hG
  have hes : es.length = m := by simpa using (H.lam _ hdom).1
  have hr := sr2ftmd_route_eq H.lam q D.sw (p := p) hdom hσ
  show Sr2ftmKidOK _ _ _ N es σs p _ _ _
  rw [hr]
  split_ifs with hlt
  · have hlt' : L.mix (es.map (srExchRate N)) q < srExchRate N σs.sum := by linarith
    obtain ⟨α, hα, hle⟩ := H.reqD N es σs p hdom hp hσ hlt'
    obtain ⟨pa, t, -, hI⟩ := H.setup _ hdom
    have hpp : Sr2ftmdSamePop L p 0 := fun j => by
      obtain ⟨a1, a2, a3, a4⟩ := H.pop p hp j
      obtain ⟨b1, b2, b3, b4⟩ := H.pop 0 (by omega) j
      exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm, a4.trans b4.symm⟩
    refine sr2ftmd_dcl_kid' hpp hes hdom (fun j => (H.pop 0 (by omega) j).2.2.1) ⟨pa, t, _, hI⟩
      hR hG hα (le_trans hle (le_of_eq ?_))
    simp [sr2stChild, Sr2Lists.child, sr2ftSpec]
  · have hle : srExchRate N σs.sum ≤ L.mix (es.map (srExchRate N)) q := by linarith
    obtain ⟨α, hα, hreq⟩ := H.reqP N es σs p hdom hp hσ hle
    refine sr2ftmd_pln_kid H.pair H.LN H.conv hes hdom (H.pop p hp) hR H.w (H.den _ hdom)
      (hle.trans (H.Q _ hdom)) ⟨α, hα, ?_⟩
    have hm : (es.map (srExchRate N)).length = m := by simp [hes]
    rw [show (es ++ [σs.sum]).map (srExchRate N) = es.map (srExchRate N) ++ [srExchRate N σs.sum]
      by simp, sr2ftmd_pln_d hm]
    exact hreq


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
# Shared-rows 2.8532298: segment nodes of the turn trees (`ModSr2FamTreeTSeg`)

The segment kid `sr2fttSegSpec` of a turn family (four blocks, anchor × endpoint knot) as an OK
schedule tree, by the term of the segment:

* `last`: the segment node is itself a node of last products (`sr2ftm_LN_treeOK`):
  `sr2ftsg_last_treeOK`;
* `masked`: a middle node (`Sr2ftmdFacts`) whose pair layout is made of the terminal words at
  `G` and at `top` (orientation `swap`), with guard `G + s ≤ 2b`: `sr2ftsg_masked_treeOK`.

Generic facts: the weight expressions `sr2ftsgLamE` (`Sr2ftmLamE`), the bounded range, and the
segment logs of the four blocks as certificate pieces (`Sr2fttSegH.logs`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2fteE

/-! ## Weight expressions -/

section
variable (a0 a1 : Sr2TurnAnchor) (sg0 sg1 : Sr2fttSegT)

/-- `T = (x − x₀)/(x₁ − x₀)`. -/
def sr2ftsgT : Sr2fteE := .div (.sub (.v 0) (.c a0.x)) (.c (a1.x - a0.x))

/-- `1 − e`. -/
def sr2ftsgOm (e : Sr2fteE) : Sr2fteE := .sub (.c 1) e

/-- Mixed knot `(1 − T) l₀ + T l₁`. -/
def sr2ftsgKnot (l0 l1 : ℚ) : Sr2fteE :=
  .add (.mul (sr2ftsgOm (sr2ftsgT a0 a1)) (.c l0)) (.mul (sr2ftsgT a0 a1) (.c l1))

/-- `q = (g − l(x))/(r(x) − l(x))`. -/
def sr2ftsgQ : Sr2fteE :=
  .div (.sub (.v 1) (sr2ftsgKnot a0 a1 sg0.1 sg1.1))
    (.sub (sr2ftsgKnot a0 a1 sg0.2.1 sg1.2.1) (sr2ftsgKnot a0 a1 sg0.1 sg1.1))

/-- The four segment weights. -/
def sr2ftsgLamE : Fin 4 → Sr2fteE :=
  ![.mul (sr2ftsgOm (sr2ftsgT a0 a1)) (sr2ftsgOm (sr2ftsgQ a0 a1 sg0 sg1)),
    .mul (sr2ftsgOm (sr2ftsgT a0 a1)) (sr2ftsgQ a0 a1 sg0 sg1),
    .mul (sr2ftsgT a0 a1) (sr2ftsgOm (sr2ftsgQ a0 a1 sg0 sg1)),
    .mul (sr2ftsgT a0 a1) (sr2ftsgQ a0 a1 sg0 sg1)]

end

section
variable {pw : ℚ × ℚ} {inner : Sr2Inner} {a0 a1 : Sr2TurnAnchor} {sg0 sg1 : Sr2fttSegT}

theorem sr2ftsg_lamE (H : Sr2fttSegH pw inner a0 a1 sg0 sg1) :
    Sr2ftmLamE (sr2fttSegDom a0 a1 sg0 sg1) (sr2fttSegL pw inner a0 a1 sg0 sg1) 2
      (sr2ftsgLamE a0 a1 sg0 sg1) := by
  intro xs hx
  obtain ⟨x, g, rfl, t0, t1, hl, hh⟩ := hx
  refine ⟨rfl, fun ρ hρ j => ?_⟩
  have h0 : ρ 0 = x := hρ 0 (by norm_num)
  have h1 : ρ 1 = g := hρ 1 (by norm_num)
  have hlt := sr2ftt_lo_lt_hi (pw := pw) (inner := inner) H t0 t1
  have n1 : a1.x - a0.x ≠ 0 := by linarith [H.x01]
  have n2 : sr2fttHi a0 a1 sg0 sg1 (ρ 0) - sr2fttLo a0 a1 sg0 sg1 (ρ 0) ≠ 0 := by
    rw [h0]; linarith
  have dT : (sr2ftsgT a0 a1).Df ρ := ⟨⟨trivial, trivial⟩, trivial, n1⟩
  have dO : (sr2ftsgOm (sr2ftsgT a0 a1)).Df ρ := ⟨trivial, dT⟩
  have dK : ∀ l0 l1, (sr2ftsgKnot a0 a1 l0 l1).Df ρ := fun _ _ =>
    ⟨⟨dO, trivial⟩, ⟨dT, trivial⟩⟩
  have dQ : (sr2ftsgQ a0 a1 sg0 sg1).Df ρ := ⟨⟨trivial, dK _ _⟩, ⟨dK _ _, dK _ _⟩, n2⟩
  have dQ' : (sr2ftsgOm (sr2ftsgQ a0 a1 sg0 sg1)).Df ρ := ⟨trivial, dQ⟩
  have ev : ∀ j, (sr2ftsgLamE a0 a1 sg0 sg1 j).eval ρ = sr2fttSegLam a0 a1 sg0 sg1 [ρ 0, ρ 1] j := by
    intro j; fin_cases j <;> rfl
  refine ⟨?_, ?_⟩
  · fin_cases j
    · exact ⟨dO, dQ'⟩
    · exact ⟨dO, dQ⟩
    · exact ⟨dT, dQ'⟩
    · exact ⟨dT, dQ⟩
  · rw [ev, h0, h1]

theorem sr2ftsg_domBd (H : Sr2fttSegH pw inner a0 a1 sg0 sg1) :
    ∃ B : ℚ, ∀ xs, sr2fttSegDom a0 a1 sg0 sg1 xs → ∀ x ∈ xs, x ≤ B := by
  refine ⟨max a1.x (max sg0.2.1 sg1.2.1), fun xs hx y hy => ?_⟩
  obtain ⟨x, g, rfl, t0, t1, hl, hh⟩ := hx
  have hT := sr2ftt_T_mix H.x01 x
  have m1 := le_max_left sg0.2.1 sg1.2.1
  have m2 := le_max_right sg0.2.1 sg1.2.1
  have m3 := le_max_right a1.x (max sg0.2.1 sg1.2.1)
  have m4 := le_max_left a1.x (max sg0.2.1 sg1.2.1)
  have hx01 := H.x01
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · nlinarith
  · unfold sr2fttHi at hh
    nlinarith

/-- The anchors, knots and words of the four blocks. -/
def sr2ftsgA (a0 a1 : Sr2TurnAnchor) : Fin 4 → Sr2TurnAnchor := ![a0, a0, a1, a1]
def sr2ftsgK (sg0 sg1 : Sr2fttSegT) : Fin 4 → ℚ := ![sg0.1, sg0.2.1, sg1.1, sg1.2.1]
def sr2ftsgW (sg0 sg1 : Sr2fttSegT) : Fin 4 → Sr2SegWord :=
  ![sg0.2.2.2.1, sg0.2.2.2.2, sg1.2.2.2.1, sg1.2.2.2.2]

/-- The state of block `j`. -/
def sr2ftsgS (a0 a1 : Sr2TurnAnchor) (sg0 sg1 : Sr2fttSegT) (j : Fin 4) : Sr2Lists :=
  (srCert2.anchorState (sr2ftsgA a0 a1 j).x).child (sr2ftsgA a0 a1 j).aff.y
    (sr2ftsgA a0 a1 j).aff.t (sr2ftsgK sg0 sg1 j) sg0.2.2.1.swap

theorem sr2ftsg_blk (j : Fin 4) :
    (sr2fttSegL pw inner a0 a1 sg0 sg1).blk j =
      sr2fttSegBlk pw inner (sr2ftsgA a0 a1 j) sg0.2.2.1.swap (sr2ftsgK sg0 sg1 j)
        (sr2ftsgW sg0 sg1 j) := by
  fin_cases j <;> rfl

theorem Sr2fttSegH.logs (H : Sr2fttSegH pw inner a0 a1 sg0 sg1) (j : Fin 4) :
    Sr2fthSub (sr2LSegmentLog (sr2ftsgS a0 a1 sg0 sg1 j) (sr2ftsgA a0 a1 j).w
      (sr2LTurnFee (sr2ftsgA a0 a1 j).base pw (sr2ftsgK sg0 sg1 j)) sg0.2.2.1.term
      (sr2ftsgW sg0 sg1 j) inner) := by
  have l1 := H.l1; have r1 := H.r1
  rw [H.mode] at l1 r1
  fin_cases j
  · exact H.l0
  · exact H.r0
  · exact l1
  · exact r1

/-! ## Last segments -/

theorem sr2ftsg_last_word {s : Sr2Lists} {parent d : ℚ} {wd : Sr2SegWord}
    (h : Sr2fthSub (sr2LSegmentLog s parent d .last wd inner)) :
    ∃ w v, wd = .last w v := by
  have hok := h.ok
  match wd, hok with
  | .last ww vv, _ => exact ⟨ww, vv, rfl⟩
  | .visible .., hok | .fixed _, hok | .masked _, hok =>
    exact absurd (hok.req (tag := .branch) (b := false) (by simp [sr2LSegmentLog])) (by decide)


end

/-! ## Linear mixtures -/

theorem sr2ftsg_sum_lin {n : ℕ} (lam f g : Fin n → ℚ) (α β : ℚ) :
    ∑ j, lam j * (α * f j + β * g j) = α * ∑ j, lam j * f j + β * ∑ j, lam j * g j := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sr2ftsg_usig {L : Sr2LaySpec} {N p α : ℕ} {σs : List ℕ} (hσ : σs.length = L.nb) {u : ℚ}
    (hu : ∀ j, (L.alt j p α).u = u) : L.usig N p α σs = u * srExchRate N σs.sum := by
  simp only [Sr2LaySpec.usig, hu]
  rw [← Finset.mul_sum, sr2ftm_sum_fin (srExchRate N) σs L.nb hσ, sr2ftm_exch_sum]

/-! ## Masked segments -/

section
variable {pw : ℚ × ℚ} {inner : Sr2Inner} {a0 a1 : Sr2TurnAnchor} {sg0 sg1 : Sr2fttSegT}

/-- The pair data of a masked segment: terminal words at `G` and at `top`. -/
def sr2ftsgMD (pw : ℚ × ℚ) (inner : Sr2Inner) (a0 a1 : Sr2TurnAnchor) (sg0 sg1 : Sr2fttSegT)
    (mw : Fin 4 → Sr2MaskedWord) : Sr2ftpD (sr2fttSegL pw inner a0 a1 sg0 sg1) where
  hi j := (mw j).top
  src j := (mw j).aff.y
  tgt j := (mw j).aff.t
  sw := true
  b0 j := ⟨(sr2ftsgS a0 a1 sg0 sg1 j).child (mw j).aff.y (mw j).aff.t
      (sr2ftsgS a0 a1 sg0 sg1 j).G, (mw j).w,
    (mw j).terminal.1.order.getD (mw j).terminalOrder,
    2 * (1 - inner.slope) * (mw j).b + inner.slope * (sr2ftsgS a0 a1 sg0 sg1 j).G,
    .visible (mw j).terminal.1 none⟩
  b1 j := ⟨(sr2ftsgS a0 a1 sg0 sg1 j).child (mw j).aff.y (mw j).aff.t (mw j).top, (mw j).w,
    (mw j).terminal.2.order.getD (mw j).terminalOrder,
    2 * (1 - inner.slope) * (mw j).b + inner.slope * (mw j).top,
    .visible (mw j).terminal.2 none⟩

/-- Hypotheses of a masked segment: its words and numeric checks. -/
structure Sr2ftsgMH (pw : ℚ × ℚ) (inner : Sr2Inner) (a0 a1 : Sr2TurnAnchor)
    (sg0 sg1 : Sr2fttSegT) (mw : Fin 4 → Sr2MaskedWord) : Prop where
  seg : Sr2fttSegH pw inner a0 a1 sg0 sg1
  term : sg0.2.2.1.term = .masked
  words : ∀ j, sr2ftsgW sg0 sg1 j = .masked (mw j)
  cross : ∀ j, ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G +
      sr2stCrossCap ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j) + sr2LSlack ≤
        ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.A
  F : ∀ j, sr2fsF ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s ≤ 3
  cross0 : ∀ j, ((sr2ftsgMD pw inner a0 a1 sg0 sg1 mw).b0 j).s.G +
      sr2stCrossCap ((sr2ftsgMD pw inner a0 a1 sg0 sg1 mw).b0 j) + sr2LSlack ≤
        ((sr2ftsgMD pw inner a0 a1 sg0 sg1 mw).b0 j).s.A
  cross1 : ∀ j, ((sr2ftsgMD pw inner a0 a1 sg0 sg1 mw).b1 j).s.G +
      sr2stCrossCap ((sr2ftsgMD pw inner a0 a1 sg0 sg1 mw).b1 j) + sr2LSlack ≤
        ((sr2ftsgMD pw inner a0 a1 sg0 sg1 mw).b1 j).s.A
  F0 : ∀ j, sr2fsF ((sr2ftsgMD pw inner a0 a1 sg0 sg1 mw).b0 j).s ≤ 3
  F1 : ∀ j, sr2fsF ((sr2ftsgMD pw inner a0 a1 sg0 sg1 mw).b1 j).s ≤ 3

variable {mw : Fin 4 → Sr2MaskedWord}

theorem Sr2ftsgMH.blk (H : Sr2ftsgMH pw inner a0 a1 sg0 sg1 mw) (j : Fin 4) :
    (sr2fttSegL pw inner a0 a1 sg0 sg1).blk j =
      ⟨sr2ftsgS a0 a1 sg0 sg1 j, (sr2ftsgA a0 a1 j).w, (mw j).w,
        sr2LTurnFee (sr2ftsgA a0 a1 j).base pw (sr2ftsgK sg0 sg1 j),
        .affine (mw j).aff inner.powers⟩ := by
  rw [sr2ftsg_blk, H.words j]; rfl

theorem Sr2ftsgMH.log (H : Sr2ftsgMH pw inner a0 a1 sg0 sg1 mw) (j : Fin 4) :
    Sr2fthSub (sr2LSegmentLog (sr2ftsgS a0 a1 sg0 sg1 j) (sr2ftsgA a0 a1 j).w
      (sr2LTurnFee (sr2ftsgA a0 a1 j).base pw (sr2ftsgK sg0 sg1 j)) .masked
      (.masked (mw j)) inner) := by
  have h := H.seg.logs j
  rw [H.term, H.words j] at h
  exact h

theorem Sr2ftsgMH.ok (H : Sr2ftsgMH pw inner a0 a1 sg0 sg1 mw) (j : Fin 4) :
    Sr2MaskedOK sr2LSlack sr2LBillCap (sr2ftsgS a0 a1 sg0 sg1 j) (sr2ftsgA a0 a1 j).w
      (sr2LTurnFee (sr2ftsgA a0 a1 j).base pw (sr2ftsgK sg0 sg1 j)) (mw j) inner :=
  sr2LS_masked_sound sr2LSlack_pos (H.log j).ok

theorem Sr2ftsgMH.pop (H : Sr2ftsgMH pw inner a0 a1 sg0 sg1 mw) (p : ℕ) (hp : p < 2) (j : Fin 4) :
    (sr2fttSegL pw inner a0 a1 sg0 sg1).pop j p =
      ⟨(mw j).aff.y, (mw j).aff.t, 0, 0,
        [if p = 0 then ⟨inner.powers.1, (sr2LGains (mw j).aff inner.powers).1⟩ else
          ⟨inner.powers.2, (sr2LGains (mw j).aff inner.powers).2⟩]⟩ := by
  unfold Sr2LaySpec.pop
  rw [H.blk j]
  interval_cases p <;> rfl

/-- The guard of a masked segment: `q_j = 2b_j − G_j`. -/
def sr2ftsgMQ (pw : ℚ × ℚ) (inner : Sr2Inner) (a0 a1 : Sr2TurnAnchor) (sg0 sg1 : Sr2fttSegT)
    (mw : Fin 4 → Sr2MaskedWord) (j : Fin 4) : ℚ :=
  2 * (mw j).b - ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G

theorem Sr2ftsgMH.alt (H : Sr2ftsgMH pw inner a0 a1 sg0 sg1 mw) (p : ℕ) (hp : p < 2) (j : Fin 4) :
    (sr2fttSegL pw inner a0 a1 sg0 sg1).alt j p 0 =
      if p = 0 then ⟨inner.powers.1, (sr2LGains (mw j).aff inner.powers).1⟩ else
        ⟨inner.powers.2, (sr2LGains (mw j).aff inner.powers).2⟩ := by
  unfold Sr2LaySpec.alt
  rw [H.pop p hp j]
  simp only [Nat.zero_div, Nat.zero_mod, List.getD_cons_zero]

theorem Sr2ftsgMH.sub0 (H : Sr2ftsgMH pw inner a0 a1 sg0 sg1 mw) (j : Fin 4) :
    Sr2fthSub (sr2stBlockLog ((sr2ftsgMD pw inner a0 a1 sg0 sg1 mw).b0 j)) :=
  Sr2fthSub.trans (by simp only [sr2stBlockLog, sr2ftsgMD, sr2LSegmentLog]; sr2fth_infix) (H.log j)

theorem Sr2ftsgMH.sub1 (H : Sr2ftsgMH pw inner a0 a1 sg0 sg1 mw) (j : Fin 4) :
    Sr2fthSub (sr2stBlockLog ((sr2ftsgMD pw inner a0 a1 sg0 sg1 mw).b1 j)) :=
  Sr2fthSub.trans (by simp only [sr2stBlockLog, sr2ftsgMD, sr2LSegmentLog]; sr2fth_infix) (H.log j)

/-- **The masked segment node is a middle node.** -/
theorem Sr2ftsgMH.facts (H : Sr2ftsgMH pw inner a0 a1 sg0 sg1 mw) (hcap : Sr2CapBridgeOK) :
    Sr2ftmdFacts (sr2fttSegDom a0 a1 sg0 sg1) (sr2fttSegL pw inner a0 a1 sg0 sg1)
      (sr2ftsgMD pw inner a0 a1 sg0 sg1 mw) 2 (sr2ftsgLamE a0 a1 sg0 sg1)
      (sr2ftsgMQ pw inner a0 a1 sg0 sg1 mw) := by
  have hG : ∀ j, ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G = (sr2ftsgS a0 a1 sg0 sg1 j).G :=
    fun j => by rw [H.blk j]
  have hG' : ∀ j : Fin 4, (sr2ftsgS a0 a1 sg0 sg1 j).G =
      ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G := fun j => (hG j).symm
  have hd : ∀ j, ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).d =
      sr2LTurnFee (sr2ftsgA a0 a1 j).base pw (sr2ftsgK sg0 sg1 j) := fun j => by rw [H.blk j]
  have hgrid := fun j => (H.ok j).grid
  have hpw := (H.ok 0).powers
  have hσ := sr2LSlack_pos
  -- the linear atoms
  have lin : ∀ (xs : List ℚ) (f g : Fin 4 → ℚ) (α β : ℚ) (e : Fin 4 → ℚ),
      (∀ j, e j = α * f j + β * g j) →
      (sr2fttSegL pw inner a0 a1 sg0 sg1).mix xs e =
        α * (sr2fttSegL pw inner a0 a1 sg0 sg1).mix xs f +
          β * (sr2fttSegL pw inner a0 a1 sg0 sg1).mix xs g := by
    intro xs f g α β e he
    simp only [Sr2LaySpec.mix, he]
    exact sr2ftsg_sum_lin _ f g α β
  have eDen : ∀ xs, sr2ftpDen (sr2fttSegL pw inner a0 a1 sg0 sg1) (sr2ftsgMD pw inner a0 a1 sg0 sg1 mw) xs = ((sr2fttSegL pw inner a0 a1 sg0 sg1).mix xs fun j => (mw j).top) - ((sr2fttSegL pw inner a0 a1 sg0 sg1).mix xs fun j => ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G) := by
    intro xs
    rw [sr2ftpDen, lin xs (fun j => (mw j).top) (fun j => ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G) 1 (-1) _ fun j => by
      simp only [sr2ftsgMD]; ring]
    ring
  have eQ : ∀ xs, (sr2fttSegL pw inner a0 a1 sg0 sg1).mix xs (sr2ftsgMQ pw inner a0 a1 sg0 sg1 mw) = 2 * ((sr2fttSegL pw inner a0 a1 sg0 sg1).mix xs fun j => (mw j).b) - ((sr2fttSegL pw inner a0 a1 sg0 sg1).mix xs fun j => ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G) := by
    intro xs
    rw [lin xs (fun j => (mw j).b) (fun j => ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G) 2 (-1) _ fun j => by
      simp only [sr2ftsgMQ]; ring]
    ring
  have eB0 : ∀ xs, ((sr2fttSegL pw inner a0 a1 sg0 sg1).mix xs fun j => ((sr2ftsgMD pw inner a0 a1 sg0 sg1 mw).b0 j).d) =
      2 * (1 - inner.slope) * ((sr2fttSegL pw inner a0 a1 sg0 sg1).mix xs fun j => (mw j).b) + inner.slope * ((sr2fttSegL pw inner a0 a1 sg0 sg1).mix xs fun j => ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G) := by
    intro xs
    exact lin xs (fun j => (mw j).b) (fun j => ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G) _ _ _ fun j => by
      simp only [sr2ftsgMD, hG']
  have eB1 : ∀ xs, ((sr2fttSegL pw inner a0 a1 sg0 sg1).mix xs fun j => ((sr2ftsgMD pw inner a0 a1 sg0 sg1 mw).b1 j).d -
      ((sr2ftsgMD pw inner a0 a1 sg0 sg1 mw).b0 j).d) =
      inner.slope * (((sr2fttSegL pw inner a0 a1 sg0 sg1).mix xs fun j => (mw j).top) - ((sr2fttSegL pw inner a0 a1 sg0 sg1).mix xs fun j => ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G)) := by
    intro xs
    rw [lin xs (fun j => (mw j).top) (fun j => ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G) inner.slope (-inner.slope) _
      fun j => by simp only [sr2ftsgMD, hG']; ring]
    ring
  have hden : ∀ xs, sr2fttSegDom a0 a1 sg0 sg1 xs →
      0 < sr2ftpDen (sr2fttSegL pw inner a0 a1 sg0 sg1) (sr2ftsgMD pw inner a0 a1 sg0 sg1 mw) xs := by
    intro xs hx
    have hc := sr2ftt_segL_convex (pw := pw) (inner := inner) H.seg xs hx
    have := sr2ft_mix_lt hc (a := fun _ => (0 : ℚ))
      (b := fun j => (mw j).top - ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G) fun j => by
        have := hgrid j; rw [hG j]; linarith
    rw [Finset.sum_congr rfl fun j _ => mul_zero ((sr2fttSegL pw inner a0 a1 sg0 sg1).lam xs j), Finset.sum_const_zero] at this
    exact this
  -- the common requirement bound
  have hB : ∀ (xs : List ℚ), sr2fttSegDom a0 a1 sg0 sg1 xs → ∀ p < 2,
      ∃ u : ℚ, inner.slope ≤ u ∧ u ≤ 1 ∧ (∀ j, ((sr2fttSegL pw inner a0 a1 sg0 sg1).alt j p 0).u = u) ∧
        sr2ftmB (sr2fttSegL pw inner a0 a1 sg0 sg1) p 0 xs + sr2LSlack / 4 ≤ 2 * (1 - u) * ((sr2fttSegL pw inner a0 a1 sg0 sg1).mix xs fun j => (mw j).b) + u * ((sr2fttSegL pw inner a0 a1 sg0 sg1).mix xs fun j => ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G) := by
    intro xs hx p hp
    have hc := sr2ftt_segL_convex (pw := pw) (inner := inner) H.seg xs hx
    have hpw' : ∀ j, (H.ok j).powers = (H.ok 0).powers := fun _ => rfl
    by_cases h0 : p = 0
    · refine ⟨inner.powers.1, hpw.2.1, hpw.2.2.1, fun j => by rw [H.alt p hp j, if_pos h0], ?_⟩
      have := sr2ftm_B_le (α := 0) (p := p) hc
        (c := fun j => 2 * (1 - inner.powers.1) * (mw j).b + inner.powers.1 * ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G)
        fun j => by
          rw [H.alt p hp j, if_pos h0, hd j, hG j]
          have := (H.ok j).ret_main; dsimp only; linarith
      rwa [lin xs (fun j => (mw j).b) (fun j => ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G) _ _ _ fun j => rfl] at this
    · refine ⟨inner.powers.2, hpw.2.2.2.1, hpw.2.2.2.2, fun j => by rw [H.alt p hp j, if_neg h0],
        ?_⟩
      have := sr2ftm_B_le (α := 0) (p := p) hc
        (c := fun j => 2 * (1 - inner.powers.2) * (mw j).b + inner.powers.2 * ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G)
        fun j => by
          rw [H.alt p hp j, if_neg h0, hd j, hG j]
          have := (H.ok j).ret_pure; dsimp only; linarith
      rwa [lin xs (fun j => (mw j).b) (fun j => ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G) _ _ _ fun j => rfl] at this
  have hnp : (sr2fttSegL pw inner a0 a1 sg0 sg1).np = 2 := by simp [H.term, sr2fttNp]
  have hna : ∀ p, (sr2fttSegL pw inner a0 a1 sg0 sg1).na p = 1 := fun p => by simp [H.term, sr2fttNAlt]
  refine
    { hL := sr2ftt_segL_ok hcap H.seg H.cross
      setup := sr2ftt_segL_setup H.seg
      lam := sr2ftsg_lamE H.seg
      conv := sr2ftt_segL_convex H.seg
      bd := sr2ftsg_domBd H.seg
      F := H.F
      pair := ⟨fun j => by rw [H.blk j]; rfl, fun j => by rw [H.blk j]; rfl⟩
      LN := sr2ftp_LN (fun j => ⟨_, rfl⟩) (fun j => ⟨_, rfl⟩) H.sub0 H.sub1 H.cross0 H.cross1
        (show 0 < 4 by norm_num)
      F0 := H.F0
      F1 := H.F1
      w := fun j => by
        rw [H.blk j]
        exact ⟨(H.ok j).term_left.state.w_le, (H.ok j).term_right.state.w_le⟩
      pop := fun p hp j => by
        rw [hnp] at hp
        rw [H.pop p hp j]
        exact ⟨rfl, rfl, rfl, rfl⟩
      Q := fun xs hx => by
        have hc := sr2ftt_segL_convex (pw := pw) (inner := inner) H.seg xs hx
        rw [sr2ftpDen]
        exact sr2ft_mix_le hc.nonneg fun j => by
          have := hgrid j; simp only [sr2ftsgMQ, sr2ftsgMD]; linarith
      den := hden
      reqP := fun N es σs p hx hp hσ hS => ⟨0, by rw [hna]; norm_num, ?_⟩
      reqD := fun N es σs p hx hp hσ hS => ⟨0, by rw [hna]; norm_num, ?_⟩ }
  · rw [hnp] at hp
    obtain ⟨u, hau, hu1, hu, hb⟩ := hB _ hx p hp
    rw [sr2ftsg_usig hσ hu, eB0, eB1]
    have hD := hden _ hx
    rw [eDen] at hD
    rw [eQ] at hS
    have e : srExchRate N σs.sum / sr2ftpDen (sr2fttSegL pw inner a0 a1 sg0 sg1) (sr2ftsgMD pw inner a0 a1 sg0 sg1 mw)
        (es.map (srExchRate N)) * (inner.slope * (((sr2fttSegL pw inner a0 a1 sg0 sg1).mix (es.map (srExchRate N)) fun j => (mw j).top) -
          ((sr2fttSegL pw inner a0 a1 sg0 sg1).mix (es.map (srExchRate N)) fun j => ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G))) = inner.slope * srExchRate N σs.sum := by
      rw [eDen]; field_simp
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.2 hau) (sub_nonneg.2 hS)]
  · rw [hnp] at hp
    obtain ⟨u, hau, hu1, hu, hb⟩ := hB _ hx p hp
    rw [sr2ftsg_usig hσ hu]
    rw [eQ] at hS
    show _ ≤ ((sr2fttSegL pw inner a0 a1 sg0 sg1).mix (es.map (srExchRate N)) fun j => ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G) + _
    nlinarith [mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hS.le)]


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
# Shared-rows 2.8532298: the root step of the turn trees (`ModSr2FamTreeTRoot`)

The root of a turn family (`sr2fsFamSpec f`, layout `sr2ftTurnRootL`: the two anchor blocks)
routes the total crossing rate `S = Σσ` to segment `j` of the mixed knots (`l_j(x) ≤ S ≤ r_j(x)`,
first match, a chain of tests `r_k(x) − S < 0`), or beyond the top knot to the tail leaf.

* `sr2ftrChain`, `sr2ftr_chain_eval`: the route tree and its semantics;
* `sr2ftrTailE`: expressions of the tail leaf; `sr2ftr_tail_domBd`;
* `sr2ftr_famTreeOK`: **a turn family has an OK tree** once each segment has one.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2fteE

/-! ## The route chain -/

/-- Total crossing rate `S = σ₀ + σ₁` (route variables `1, 2`). -/
def sr2ftrS : Sr2fteE := sr2fteSum (List.ofFn fun j : Fin 2 => Sr2fteE.v (1 + j))

/-- Right knot `r_k(x)` of segment `k`. -/
def sr2ftrHiE (a0 a1 : Sr2TurnAnchor) (k : ℕ) : Sr2fteE :=
  sr2ftsgKnot a0 a1 (a0.knots.getD (k + 1) 0) (a1.knots.getD (k + 1) 0)

/-- Leaf of segment `k`. -/
def sr2ftrLeaf (br : List Sr2Mode) (n k : ℕ) : Sr2frLeaf (n + 1) :=
  (⟨min k n, by omega⟩, sr2ftmOuts 1 2, (br.getD k ⟨false, .last⟩).swap)

/-- The route chain from segment `k` (`fuel` segments left). -/
def sr2ftrChain (a0 a1 : Sr2TurnAnchor) (br : List Sr2Mode) (n : ℕ) :
    ℕ → ℕ → Sr2fpDL (Sr2frLeaf (n + 1))
  | 0, _ => .leaf (Fin.last n, sr2ftmOuts 1 2, false)
  | fuel + 1, k => sr2fteTest (.sub (sr2ftrHiE a0 a1 k) sr2ftrS) (.leaf (sr2ftrLeaf br n k))
      (sr2ftrChain a0 a1 br n fuel (k + 1))

section
variable {a0 a1 : Sr2TurnAnchor} {br : List Sr2Mode} {n : ℕ}

theorem sr2ftr_knot_df (h01 : a1.x - a0.x ≠ 0) (ρ : ℕ → ℚ) (l0 l1 : ℚ) :
    (sr2ftsgKnot a0 a1 l0 l1).Df ρ :=
  ⟨⟨⟨trivial, ⟨⟨trivial, trivial⟩, trivial, h01⟩⟩, trivial⟩, ⟨⟨⟨trivial, trivial⟩, trivial, h01⟩,
    trivial⟩⟩

theorem sr2ftr_knot_eval (ρ : ℕ → ℚ) (l0 l1 : ℚ) :
    (sr2ftsgKnot a0 a1 l0 l1).eval ρ =
      (1 - sr2ftT a0.x a1.x (ρ 0)) * l0 + sr2ftT a0.x a1.x (ρ 0) * l1 := rfl

/-- **Semantics of the chain**: from `l_k(x) ≤ S`, the first segment `j ≥ k` with `S ≤ r_j(x)`,
or the tail with `l_n(x) ≤ S`. -/
theorem sr2ftr_chain_eval (h01 : a1.x - a0.x ≠ 0) (ρ : ℕ → ℚ) (p : ℕ) {S : ℚ}
    (hS : sr2ftrS.eval ρ = S) (hSd : sr2ftrS.Df ρ) :
    ∀ fuel k, fuel + k = n →
      sr2fttLo a0 a1 (sr2fttSg a0 br k) (sr2fttSg a1 br k) (ρ 0) ≤ S →
      (∃ j, j < n ∧ (sr2ftrChain a0 a1 br n fuel k).eval ρ p = sr2ftrLeaf br n j ∧
        sr2fttLo a0 a1 (sr2fttSg a0 br j) (sr2fttSg a1 br j) (ρ 0) ≤ S ∧
        S ≤ sr2fttHi a0 a1 (sr2fttSg a0 br j) (sr2fttSg a1 br j) (ρ 0)) ∨
      ((sr2ftrChain a0 a1 br n fuel k).eval ρ p = (Fin.last n, sr2ftmOuts 1 2, false) ∧
        sr2fttLo a0 a1 (sr2fttSg a0 br n) (sr2fttSg a1 br n) (ρ 0) ≤ S)
  | 0, k, hk, hlo => by
    simp only [zero_add] at hk; subst hk
    exact Or.inr ⟨rfl, hlo⟩
  | fuel + 1, k, hk, hlo => by
    have hdf : (Sr2fteE.sub (sr2ftrHiE a0 a1 k) sr2ftrS).Df ρ := ⟨sr2ftr_knot_df h01 ρ _ _, hSd⟩
    have hev : (Sr2fteE.sub (sr2ftrHiE a0 a1 k) sr2ftrS).eval ρ =
        sr2fttHi a0 a1 (sr2fttSg a0 br k) (sr2fttSg a1 br k) (ρ 0) - S := by
      rw [Sr2fteE.eval, hS]; rfl
    simp only [sr2ftrChain]
    rw [sr2fte_test_eval ρ p hdf, hev]
    split_ifs with hlt
    · exact sr2ftr_chain_eval h01 ρ p hS hSd fuel (k + 1) (by omega)
        (by rw [sr2ftt_lo_succ]; linarith)
    · exact Or.inl ⟨k, by omega, rfl, hlo, by linarith⟩

end

/-! ## The tail leaf as expressions -/

section
variable {f : Fin 6} {pw : ℚ × ℚ} {br : List Sr2Mode} {inner : Sr2Inner}
  {a0 a1 : Sr2TurnAnchor}

/-- Expressions of the tail leaf (on the family range). -/
def sr2ftrTailE (H : Sr2ftTurnFam f pw br inner a0 a1) : Sr2fteSpec (sr2fttTailSpec f a0 a1) 2 where
  R := .sub (.sub (.sub (.c 1) (.v 0)) (sr2ftsgKnot a0 a1 a0.aff.t a1.aff.t)) (.v 1)
  A := .c (1 - srCert2.nu)
  B := .sub (.c (1 / srCert2.c)) (sr2ftsgKnot a0 a1 a0.aff.y a1.aff.y)
  X := .v 0
  G := .v 1
  w := sr2ftsgKnot a0 a1 a0.w a1.w
  d := .v 1
  ok := by
    rintro xs ⟨x, g, rfl, hx, -⟩
    have h01 : a1.x - a0.x ≠ 0 := by
      have := H.lt; rw [H.x0, H.x1]; linarith
    have hw := (sr2ftt_order H hx).1
    refine ⟨rfl, ⟨⟨⟨trivial, trivial⟩, sr2ftr_knot_df h01 _ _ _⟩, trivial⟩, ?_, trivial, ?_,
      ⟨trivial, sr2ftr_knot_df h01 _ _ _⟩, ?_, trivial, ?_, trivial, ?_,
      sr2ftr_knot_df h01 _ _ _, ?_, trivial, ?_⟩
    all_goals simp only [Sr2fteE.eval, sr2ftr_knot_eval, sr2fttTailSpec, sr2fttTailSt,
      Sr2Lists.child, SrCert2.anchorState, sr2fttY, sr2fttTg, List.headD_cons,
      List.getD_cons_succ, List.getD_cons_zero, sr2fsRho, Bool.false_eq_true, ↓reduceIte, hw]
    all_goals ring

theorem sr2ftr_tail_domBd (f : Fin 6) (a0 a1 : Sr2TurnAnchor) :
    Sr2DomBd (sr2fttTailSpec f a0 a1) := by
  refine ⟨max 1 1, ?_⟩
  rintro xs ⟨x, g, rfl, hx, -, hg0, -, -, hGA⟩ y hy
  have hst := sr2fth_fam_stop_le f
  simp only [sr2fttTailSt, Sr2Lists.child, SrCert2.anchorState, Bool.false_eq_true,
    ↓reduceIte] at hGA
  have hν : srCert2.nu = srNu2 := sr2ft_cert_nu
  rw [hν] at hGA
  have : (0 : ℚ) ≤ srNu2 := by norm_num [srNu2]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · have := hx.2; simp; linarith
  · simp; linarith

end

/-! ## The root step -/

section
variable {f : Fin 6} {pw : ℚ × ℚ} {br : List Sr2Mode} {inner : Sr2Inner}
  {a0 a1 : Sr2TurnAnchor} {n : ℕ}

/-- Kid specs of the root: segments `j < n`, then the tail. -/
def sr2ftrKids (f : Fin 6) (pw : ℚ × ℚ) (inner : Sr2Inner) (a0 a1 : Sr2TurnAnchor)
    (br : List Sr2Mode) (n : ℕ) (i : Fin (n + 1)) : Sr2NodeSpec :=
  if i.val < n then sr2fttSegSpec pw inner a0 a1 (sr2fttSg a0 br i) (sr2fttSg a1 br i)
  else sr2fttTailSpec f a0 a1

/-- Root weights `(1 − T, T)`. -/
def sr2ftrLamE (a0 a1 : Sr2TurnAnchor) : Fin 2 → Sr2fteE :=
  ![sr2ftsgOm (sr2ftsgT a0 a1), sr2ftsgT a0 a1]

theorem sr2ftr_top_lo (H : Sr2ftTurnFam f pw br inner a0 a1) (hn : br.length = n) (x : ℚ) :
    sr2fttLo a0 a1 (sr2fttSg a0 br n) (sr2fttSg a1 br n) x = sr2fttTop a0 a1 x := by
  have e0 := sr2ftt_lastD H.ok0.shape.1
  have e1 := sr2ftt_lastD H.ok1.shape.1
  simp only [sr2fttTop, sr2fttLo, sr2fttSg, e0, e1, hn]

theorem sr2ftr_routeOK (hk : (srCert2Fam f).kind = .turn pw br inner a0 a1)
    (H : Sr2ftTurnFam f pw br inner a0 a1) (hn : br.length = n) :
    Sr2RouteOK (sr2fsFamSpec f) (sr2ftTurnRootL pw a0 a1) (sr2fttB (sr2ftTurnRootL pw a0 a1))
      (sr2ftrKids f pw inner a0 a1 br n) (sr2frRoute (sr2ftrChain a0 a1 br n n 0).homT) := by
  intro N es σs p hdom hp hσ hR hG
  obtain ⟨x, hxs, hx⟩ := hdom
  obtain ⟨e, rfl⟩ : ∃ e, es = [e] := by
    match es, hxs with
    | [e], _ => exact ⟨e, rfl⟩
  obtain ⟨s0, s1, rfl⟩ : ∃ s0 s1, σs = [s0, s1] := by
    match σs, hσ with
    | [s0, s1], _ => exact ⟨s0, s1, rfl⟩
  have hxe : srExchRate N e = x := by simpa using hxs
  subst hxe
  have hp2 : p < 2 := hp
  have hS0 : 0 ≤ srExchRate N [s0, s1].sum := sr2ftm_exch_nonneg _ _
  have hSum : srExchRate N [s0, s1].sum = srExchRate N (s0 + s1) := by simp
  have h01 : a1.x - a0.x ≠ 0 := by have := H.lt; rw [H.x0, H.x1]; linarith
  obtain ⟨t0, t1⟩ := sr2ftt_T_unit H hx
  have hag := sr2ftmd_rates_agree N [s0, s1] (es := [e]) (m := 1) rfl
  have hρ0 : sr2fthRates N [e] [s0, s1] 0 = srExchRate N e := by
    rw [hag 0 (by norm_num)]; rfl
  have hSe : sr2ftrS.eval (sr2fthRates N [e] [s0, s1]) = srExchRate N [s0, s1].sum :=
    sr2ftmd_rates_sig N (es := [e]) (σs := [s0, s1]) (m := 1) (nb := 2) rfl rfl
  have hSd : sr2ftrS.Df (sr2fthRates N [e] [s0, s1]) :=
    sr2fte_sum_df _ _ fun e he => by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 he; trivial
  have hlo0 : sr2fttLo a0 a1 (sr2fttSg a0 br 0) (sr2fttSg a1 br 0)
      (sr2fthRates N [e] [s0, s1] 0) ≤ srExchRate N [s0, s1].sum := by
    rw [sr2ftt_lo_zero H]; exact hS0
  have hC := sr2ftr_chain_eval (br := br) (n := n) h01 (sr2fthRates N [e] [s0, s1]) p hSe hSd
    n 0 (by omega) hlo0
  rw [hρ0] at hC
  have hout := sr2ftm_outs_eval (max 1 (Nat.log2 N)) (es := [e]) (σs := [s0, s1]) (m := 1)
    (nb := 2) rfl rfl
  have hbu := sr2ftt_root_bu H hx N s0 s1 hp2
  rw [← hSum] at hbu
  have hord := (sr2ftt_order H hx)
  have hna : 0 < (sr2ftTurnRootL pw a0 a1).na p := Nat.one_pos
  show Sr2ftmKidOK _ _ _ N [e] [s0, s1] p _ _ _
  rcases hC with ⟨j, hj, hev, hlo, hhi⟩ | ⟨hev, hlo⟩
  · have hr : sr2frRoute (sr2ftrChain a0 a1 br n n 0).homT (max 1 (Nat.log2 N)) p [e] [s0, s1] =
        (⟨j, by omega⟩, [e] ++ [[s0, s1].sum], (br.getD j ⟨false, .last⟩).swap) := by
      rw [sr2fr_route_eq, sr2fth_route_rates, hev]
      simp only [sr2ftrLeaf, hout, min_eq_left hj.le]
    rw [hr]
    have hK : sr2ftrKids f pw inner a0 a1 br n ⟨j, by omega⟩ =
        sr2fttSegSpec pw inner a0 a1 (sr2fttSg a0 br j) (sr2fttSg a1 br j) := if_pos hj
    rw [hK]
    have Hs := sr2ftt_segH hk H (show j < br.length by omega)
    have hst := sr2ftt_segL_st (pw := pw) (inner := inner) Hs t0 t1 hlo hhi
    have hc := sr2ftt_root_child (f := f) (pw := pw) (a0 := a0) (a1 := a1) N e [s0, s1] hp2
      (br.getD j ⟨false, .last⟩).swap
    have hys : ([e] ++ [[s0, s1].sum]).map (srExchRate N) =
        [srExchRate N e, srExchRate N [s0, s1].sum] := rfl
    rw [hys]
    have hKc : (sr2fttSegSpec pw inner a0 a1 (sr2fttSg a0 br j) (sr2fttSg a1 br j)).st
        [srExchRate N e, srExchRate N [s0, s1].sum] =
        sr2stChild (sr2fsFamSpec f) (sr2ftTurnRootL pw a0 a1) N [e] [s0, s1] p
          (br.getD j ⟨false, .last⟩).swap := by
      rw [hc]; exact hst
    have hdw := sr2ftt_segL_dw Hs t0 t1 hlo hhi
    have hfee := sr2ftt_segL_fee Hs t0 t1 hlo hhi
    have hle : sr2fttB (sr2ftTurnRootL pw a0 a1) p 0 [srExchRate N e] +
        (sr2ftTurnRootL pw a0 a1).usig N p 0 [s0, s1] ≤
        (sr2fttSegSpec pw inner a0 a1 (sr2fttSg a0 br j) (sr2fttSg a1 br j)).d
          [srExchRate N e, srExchRate N [s0, s1].sum] := by
      refine hbu.trans ?_
      by_cases h0 : p = 0
      · simp only [h0, if_true]; linarith [hfee.1]
      · simp only [h0, if_false]; linarith [hfee.2]
    refine ⟨⟨_, _, rfl, t0, t1, hlo, hhi⟩, ?_, ?_, hdw.2.2, 0, hna, ?_, Or.inr ?_⟩
    · rw [hKc, sr2ftmd_child_R]; exact hR
    · show _ ≤ srFamOrder2 f (srExchRate N e)
      rw [hord.1]; exact hdw.2.1
    · rw [hKc, sr2ftm_pad_self]; simp only [List.map_cons, List.map_nil]; linarith
    · simp only [List.map_cons, List.map_nil]; exact hle.trans hdw.1
  · have hr : sr2frRoute (sr2ftrChain a0 a1 br n n 0).homT (max 1 (Nat.log2 N)) p [e] [s0, s1] =
        (Fin.last n, [e] ++ [[s0, s1].sum], false) := by
      rw [sr2fr_route_eq, sr2fth_route_rates, hev]
      simp only [hout]
    rw [hr]
    have hK : sr2ftrKids f pw inner a0 a1 br n (Fin.last n) = sr2fttTailSpec f a0 a1 :=
      if_neg (by simp)
    rw [hK]
    have hc := sr2ftt_root_child (f := f) (pw := pw) (a0 := a0) (a1 := a1) N e [s0, s1] hp2 false
    have hys : ([e] ++ [[s0, s1].sum]).map (srExchRate N) =
        [srExchRate N e, srExchRate N [s0, s1].sum] := rfl
    rw [hys]
    have hKc : (sr2fttTailSpec f a0 a1).st [srExchRate N e, srExchRate N [s0, s1].sum] =
        sr2stChild (sr2fsFamSpec f) (sr2ftTurnRootL pw a0 a1) N [e] [s0, s1] p false := by
      rw [hc]; rfl
    rw [← hKc] at hR hG
    have htop : sr2fttTop a0 a1 (srExchRate N e) ≤ srExchRate N [s0, s1].sum := by
      rw [← sr2ftr_top_lo H hn]; exact hlo
    have hline := sr2ftt_tail_line H hx htop (p := p)
    have hx0 := hord.2.1
    refine ⟨⟨_, _, rfl, hx, htop, hS0, hR, hG.1, hG.2⟩, hR, le_rfl, ?_, 0, hna, ?_, Or.inl rfl⟩
    · simp only [Sr2KidRoom, sr2fttTailSpec, sr2fttTailSt, Sr2Lists.child, Bool.false_eq_true,
        ↓reduceIte, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero] at hR hG ⊢
      simp only [SrCert2.anchorState] at hR hG ⊢
      refine ⟨hS0, by linarith, by linarith, by linarith, by linarith⟩
    · rw [hKc, sr2ftm_pad_self]
      have : (sr2fttTailSpec f a0 a1).d [srExchRate N e, srExchRate N [s0, s1].sum] =
          srExchRate N [s0, s1].sum := rfl
      rw [this]
      simp only [List.map_cons, List.map_nil]
      linarith


end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: the tree of turn family 4 (`ModSr2FamTreeTFam4`)

`sr2fs_tree_fam4_done`: family 4 (`f = 3`, modes `[same masked, swap last]`) has an OK schedule
tree, from the generic root theorem `sr2ftr_famTreeOK` (ModSr2FamTreeTRoot) with segment 0 a
masked middle node (`Sr2ftsgMH.treeOK`) and segment 1 a node of last products
(`sr2ftsg_last_treeOK`). Numeric facts (crossing room, `F ≤ 3`) by `decide +kernel`; gates via
the cap bridge `sr2cb_bridge`.
-/

namespace APSPResearch.Modular.SharedRows

/-- A placeholder masked word (never reached on masked segment words). -/
def sr2ftsgMW0 : Sr2MaskedWord :=
  ⟨0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 17, ⟨[], []⟩, ⟨[], []⟩, .sixCone (0, 0, 0) (0, 0, 0)⟩, 0, 0, 0,
    ({ k := 0, m := 0, f := 0, o := 0 }, { k := 0, m := 0, f := 0, o := 0 })⟩

/-- The masked word of a segment word. -/
def sr2ftsgMWof : Sr2SegWord → Sr2MaskedWord
  | .masked mw => mw
  | _ => sr2ftsgMW0

def sr2ftf4Pw : ℚ × ℚ := ((24999999 / 50000000), (919 / 10000))
def sr2ftf4Br : List Sr2Mode := [⟨false, .masked⟩, ⟨true, .last⟩]
def sr2ftf4Inner : Sr2Inner := { prime := 17, slope := (1 / 2), powers := ((1 / 2), (1 / 2)) }

theorem sr2ftf4_kind : (srCert2Fam 3).kind =
    .turn sr2ftf4Pw sr2ftf4Br sr2ftf4Inner srCert2Fam4A0 srCert2Fam4A1 := rfl

/-- Segment `j` of an anchor of family 4. -/
abbrev sr2ftf4Sg (a : Sr2TurnAnchor) (j : ℕ) : Sr2fttSegT := sr2fttSg a sr2ftf4Br j

/-- The masked words of segment 0. -/
def sr2ftf4MW (j : Fin 4) : Sr2MaskedWord :=
  sr2ftsgMWof (sr2ftsgW (sr2ftf4Sg srCert2Fam4A0 0) (sr2ftf4Sg srCert2Fam4A1 0) j)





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
# Shared-rows 2.8532298: visible segments of the turn trees (`ModSr2FamTreeTVis`)

A turn segment of term `visible` (concise §7 "Visible") is a middle node (`Sr2ftmdFacts`): its
four blocks are the visible words `(w, v, ℓ, terminal)` with loss `ℓ` (one population
`(k, 0, 0, 0)` at power `u = 1/2`), and its pair layout is made of the two finish words at
`g = G` and `g = w`, at the state `(s.child k 0 G false).child 0 0 g = s.child k 0 g true`
(`sr2ftvs_child_child`), so `hi = w`, `src = k`, `tgt = 0`, `sw = true`. The guard is
`s ≤ Σ λ (w − G)` (the denominator itself); the savings of the pair words are `(w + G)/2 − ℓ`
and `w − ℓ`. The requirement comes from the visible return `Sr2VisibleOK.ret` (line
`sr2LVisLine s w (some ℓ) = (w + G)/2 − ℓ`).

* `Sr2ftvsH`: the words and numeric checks of a visible segment;
* `Sr2ftvsH.treeOK`: a visible segment is an OK tree.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2fteE

/-- The finish state is the swapped child of the segment state. -/
theorem sr2ftvs_child_child (s : Sr2Lists) (k g : ℚ) :
    (s.child k 0 s.G false).child 0 0 g = s.child k 0 g true := by
  simp only [Sr2Lists.child, Bool.false_eq_true, ite_false, ite_true, Sr2Lists.mk.injEq]
  exact ⟨by ring, by ring, by ring, trivial, by ring⟩

/-- The fields of a visible segment word. -/
structure Sr2ftvsW where
  w : ℚ
  v : Sr2Word
  ell : ℚ
  term : Sr2Terminal

/-- A placeholder (never reached on visible segment words). -/
def sr2ftvsW0 : Sr2ftvsW := ⟨0, ⟨0, 0, 0, 0, none, none⟩, 0, .formula⟩

/-- The fields of a visible segment word. -/
def sr2ftvsWof : Sr2SegWord → Sr2ftvsW
  | .visible ww vv ell t => ⟨ww, vv, ell, t⟩
  | _ => sr2ftvsW0

section
variable {pw : ℚ × ℚ} {inner : Sr2Inner} {a0 a1 : Sr2TurnAnchor} {sg0 sg1 : Sr2fttSegT}

/-- The finish state `s.child k 0 G false` of block `j`. -/
def sr2ftvsF (a0 a1 : Sr2TurnAnchor) (sg0 sg1 : Sr2fttSegT) (vw : Fin 4 → Sr2ftvsW)
    (j : Fin 4) : Sr2Lists :=
  (sr2ftsgS a0 a1 sg0 sg1 j).child (vw j).v.k 0 (sr2ftsgS a0 a1 sg0 sg1 j).G false

/-- The pair data of a visible segment: the finish words at `G` and at `w`. -/
def sr2ftvsD (pw : ℚ × ℚ) (inner : Sr2Inner) (a0 a1 : Sr2TurnAnchor) (sg0 sg1 : Sr2fttSegT)
    (vw : Fin 4 → Sr2ftvsW) : Sr2ftpD (sr2fttSegL pw inner a0 a1 sg0 sg1) where
  hi j := (vw j).w
  src j := (vw j).v.k
  tgt _ := 0
  sw := true
  b0 j := ⟨(sr2ftvsF a0 a1 sg0 sg1 vw j).child 0 0 (sr2ftvsF a0 a1 sg0 sg1 vw j).G, (vw j).w,
    (vw j).w, ((vw j).w + (sr2ftvsF a0 a1 sg0 sg1 vw j).G) / 2 - (vw j).ell,
    .visible (sr2LTerminalWords (sr2ftvsF a0 a1 sg0 sg1 vw j) (vw j).w (vw j).ell
      (vw j).term).1 none⟩
  b1 j := ⟨(sr2ftvsF a0 a1 sg0 sg1 vw j).child 0 0 (vw j).w, (vw j).w,
    (vw j).w, ((vw j).w + (vw j).w) / 2 - (vw j).ell,
    .visible (sr2LTerminalWords (sr2ftvsF a0 a1 sg0 sg1 vw j) (vw j).w (vw j).ell
      (vw j).term).2 none⟩

/-- Hypotheses of a visible segment: its words and numeric checks. -/
structure Sr2ftvsH (pw : ℚ × ℚ) (inner : Sr2Inner) (a0 a1 : Sr2TurnAnchor)
    (sg0 sg1 : Sr2fttSegT) (vw : Fin 4 → Sr2ftvsW) : Prop where
  seg : Sr2fttSegH pw inner a0 a1 sg0 sg1
  term : sg0.2.2.1.term = .visible
  words : ∀ j, sr2ftsgW sg0 sg1 j = .visible (vw j).w (vw j).v (vw j).ell (vw j).term
  cross : ∀ j, ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G +
      sr2stCrossCap ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j) + sr2LSlack ≤
        ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.A
  F : ∀ j, sr2fsF ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s ≤ 3
  cross0 : ∀ j, ((sr2ftvsD pw inner a0 a1 sg0 sg1 vw).b0 j).s.G +
      sr2stCrossCap ((sr2ftvsD pw inner a0 a1 sg0 sg1 vw).b0 j) + sr2LSlack ≤
        ((sr2ftvsD pw inner a0 a1 sg0 sg1 vw).b0 j).s.A
  cross1 : ∀ j, ((sr2ftvsD pw inner a0 a1 sg0 sg1 vw).b1 j).s.G +
      sr2stCrossCap ((sr2ftvsD pw inner a0 a1 sg0 sg1 vw).b1 j) + sr2LSlack ≤
        ((sr2ftvsD pw inner a0 a1 sg0 sg1 vw).b1 j).s.A
  F0 : ∀ j, sr2fsF ((sr2ftvsD pw inner a0 a1 sg0 sg1 vw).b0 j).s ≤ 3
  F1 : ∀ j, sr2fsF ((sr2ftvsD pw inner a0 a1 sg0 sg1 vw).b1 j).s ≤ 3

variable {vw : Fin 4 → Sr2ftvsW}

theorem Sr2ftvsH.blk (H : Sr2ftvsH pw inner a0 a1 sg0 sg1 vw) (j : Fin 4) :
    (sr2fttSegL pw inner a0 a1 sg0 sg1).blk j =
      ⟨sr2ftsgS a0 a1 sg0 sg1 j, (sr2ftsgA a0 a1 j).w, (vw j).w,
        sr2LTurnFee (sr2ftsgA a0 a1 j).base pw (sr2ftsgK sg0 sg1 j),
        .visible (vw j).v (some (vw j).ell)⟩ := by
  rw [sr2ftsg_blk, H.words j]; rfl

theorem Sr2ftvsH.log (H : Sr2ftvsH pw inner a0 a1 sg0 sg1 vw) (j : Fin 4) :
    Sr2fthSub (sr2LSegmentLog (sr2ftsgS a0 a1 sg0 sg1 j) (sr2ftsgA a0 a1 j).w
      (sr2LTurnFee (sr2ftsgA a0 a1 j).base pw (sr2ftsgK sg0 sg1 j)) .visible
      (.visible (vw j).w (vw j).v (vw j).ell (vw j).term) inner) := by
  have h := H.seg.logs j
  rw [H.term, H.words j] at h
  exact h

theorem Sr2ftvsH.ok (H : Sr2ftvsH pw inner a0 a1 sg0 sg1 vw) (j : Fin 4) :
    sr2LSlack ≤ (vw j).ell ∧
      Sr2VisibleOK sr2LSlack sr2LBillCap (sr2ftsgS a0 a1 sg0 sg1 j) (sr2ftsgA a0 a1 j).w (vw j).w
        (sr2LTurnFee (sr2ftsgA a0 a1 j).base pw (sr2ftsgK sg0 sg1 j)) (vw j).v
        (some (vw j).ell) :=
  have h := sr2LS_segment_sound sr2LSlack_pos (H.log j).ok
  ⟨h.1, h.2.1⟩

theorem Sr2ftvsH.pop (H : Sr2ftvsH pw inner a0 a1 sg0 sg1 vw) (j : Fin 4) :
    (sr2fttSegL pw inner a0 a1 sg0 sg1).pop j 0 =
      ⟨(vw j).v.k, 0, 0, 0,
        [⟨1 / 2, sr2stVisGain (sr2ftsgS a0 a1 sg0 sg1 j) (vw j).v (1 / 2)⟩]⟩ := by
  unfold Sr2LaySpec.pop
  rw [H.blk j]
  rfl

theorem Sr2ftvsH.alt (H : Sr2ftvsH pw inner a0 a1 sg0 sg1 vw) (j : Fin 4) :
    (sr2fttSegL pw inner a0 a1 sg0 sg1).alt j 0 0 =
      ⟨1 / 2, sr2stVisGain (sr2ftsgS a0 a1 sg0 sg1 j) (vw j).v (1 / 2)⟩ := by
  unfold Sr2LaySpec.alt
  rw [H.pop j]
  simp only [Nat.zero_div, Nat.zero_mod, List.getD_cons_zero]

theorem Sr2ftvsH.sub0 (H : Sr2ftvsH pw inner a0 a1 sg0 sg1 vw) (j : Fin 4) :
    Sr2fthSub (sr2stBlockLog ((sr2ftvsD pw inner a0 a1 sg0 sg1 vw).b0 j)) :=
  Sr2fthSub.trans (by
    simp only [sr2stBlockLog, sr2ftvsD, sr2LSegmentLog, sr2LFinishLog, sr2ftvsF]
    sr2fth_infix) (H.log j)

theorem Sr2ftvsH.sub1 (H : Sr2ftvsH pw inner a0 a1 sg0 sg1 vw) (j : Fin 4) :
    Sr2fthSub (sr2stBlockLog ((sr2ftvsD pw inner a0 a1 sg0 sg1 vw).b1 j)) :=
  Sr2fthSub.trans (by
    simp only [sr2stBlockLog, sr2ftvsD, sr2LSegmentLog, sr2LFinishLog, sr2ftvsF]
    sr2fth_infix) (H.log j)

theorem sr2ftvs_mix_congr {L : Sr2LaySpec} (xs : List ℚ) {f g : Fin L.nb → ℚ}
    (h : ∀ j, f j = g j) : L.mix xs f = L.mix xs g := by
  rw [funext h]

/-- **The visible segment node is a middle node.** -/
theorem Sr2ftvsH.facts (H : Sr2ftvsH pw inner a0 a1 sg0 sg1 vw) (hcap : Sr2CapBridgeOK) :
    Sr2ftmdFacts (sr2fttSegDom a0 a1 sg0 sg1) (sr2fttSegL pw inner a0 a1 sg0 sg1)
      (sr2ftvsD pw inner a0 a1 sg0 sg1 vw) 2 (sr2ftsgLamE a0 a1 sg0 sg1)
      (fun j => (vw j).w - ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G) := by
  have hG : ∀ j, ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G = (sr2ftsgS a0 a1 sg0 sg1 j).G :=
    fun j => by rw [H.blk j]
  have hS : ∀ j, ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s = sr2ftsgS a0 a1 sg0 sg1 j :=
    fun j => by rw [H.blk j]
  have hd : ∀ j, ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).d =
      sr2LTurnFee (sr2ftsgA a0 a1 j).base pw (sr2ftsgK sg0 sg1 j) := fun j => by rw [H.blk j]
  have hGw : ∀ j, ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G < (vw j).w := fun j => by
    rw [hG j]; exact (H.ok j).2.state.G_lt
  have hσ := sr2LSlack_pos
  have hDen : ∀ xs, sr2ftpDen (sr2fttSegL pw inner a0 a1 sg0 sg1) (sr2ftvsD pw inner a0 a1 sg0 sg1 vw)
      xs = (sr2fttSegL pw inner a0 a1 sg0 sg1).mix xs
        (fun j => (vw j).w - ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G) := fun _ => rfl
  have hden : ∀ xs, sr2fttSegDom a0 a1 sg0 sg1 xs →
      0 < sr2ftpDen (sr2fttSegL pw inner a0 a1 sg0 sg1) (sr2ftvsD pw inner a0 a1 sg0 sg1 vw) xs := by
    intro xs hx
    have hc := sr2ftt_segL_convex (pw := pw) (inner := inner) H.seg xs hx
    have := sr2ft_mix_lt hc (a := fun _ => (0 : ℚ))
      (b := fun j => (vw j).w - ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G) fun j => by
        have := hGw j; dsimp only; linarith
    rw [Finset.sum_congr rfl fun j _ => mul_zero ((sr2fttSegL pw inner a0 a1 sg0 sg1).lam xs j),
      Finset.sum_const_zero] at this
    exact this
  -- the saving of the pair words
  have eB0 : ∀ xs, ((sr2fttSegL pw inner a0 a1 sg0 sg1).mix xs fun j =>
      ((sr2ftvsD pw inner a0 a1 sg0 sg1 vw).b0 j).d) =
      (sr2fttSegL pw inner a0 a1 sg0 sg1).mix xs fun j =>
        ((vw j).w + ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G) / 2 - (vw j).ell := by
    intro xs
    refine sr2ftvs_mix_congr xs fun j => ?_
    rw [hG j]; rfl
  have eB1 : ∀ xs, ((sr2fttSegL pw inner a0 a1 sg0 sg1).mix xs fun j =>
      ((sr2ftvsD pw inner a0 a1 sg0 sg1 vw).b1 j).d - ((sr2ftvsD pw inner a0 a1 sg0 sg1 vw).b0 j).d) =
      1 / 2 * sr2ftpDen (sr2fttSegL pw inner a0 a1 sg0 sg1) (sr2ftvsD pw inner a0 a1 sg0 sg1 vw) xs := by
    intro xs
    rw [hDen, Sr2LaySpec.mix, Sr2LaySpec.mix, ← sr2ft_mix_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : (sr2ftvsF a0 a1 sg0 sg1 vw j).G = ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G := by
      rw [hG j]; rfl
    simp only [sr2ftvsD, e]
    ring
  -- the common requirement bound
  have hB : ∀ (xs : List ℚ), sr2fttSegDom a0 a1 sg0 sg1 xs →
      sr2ftmB (sr2fttSegL pw inner a0 a1 sg0 sg1) 0 0 xs + sr2LSlack / 4 ≤
        (sr2fttSegL pw inner a0 a1 sg0 sg1).mix xs fun j =>
          ((vw j).w + ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G) / 2 - (vw j).ell := by
    intro xs hx
    have hc := sr2ftt_segL_convex (pw := pw) (inner := inner) H.seg xs hx
    refine sr2ftm_B_le hc fun j => ?_
    rw [H.alt j, hd j, hG j]
    have hr := (H.ok j).2.ret
    simp only [sr2LVisLine, sr2LVisU, Option.isNone_some, Bool.false_eq_true, ite_false] at hr
    simp only [sr2stVisGain]
    linarith
  have hu : ∀ j, ((sr2fttSegL pw inner a0 a1 sg0 sg1).alt j 0 0).u = 1 / 2 := fun j => by
    rw [H.alt j]
  have hnp : (sr2fttSegL pw inner a0 a1 sg0 sg1).np = 1 := by simp [H.term, sr2fttNp]
  have hna : ∀ p, (sr2fttSegL pw inner a0 a1 sg0 sg1).na p = 1 := fun p => by
    simp [H.term, sr2fttNAlt]
  refine
    { hL := sr2ftt_segL_ok hcap H.seg H.cross
      setup := sr2ftt_segL_setup H.seg
      lam := sr2ftsg_lamE H.seg
      conv := sr2ftt_segL_convex H.seg
      bd := sr2ftsg_domBd H.seg
      F := H.F
      pair := ⟨fun j => by
          show (sr2ftvsF a0 a1 sg0 sg1 vw j).child 0 0 (sr2ftsgS a0 a1 sg0 sg1 j).G = _
          rw [hS j]; exact sr2ftvs_child_child _ _ _, fun j => ?_⟩
      LN := sr2ftp_LN (fun j => ⟨_, rfl⟩) (fun j => ⟨_, rfl⟩) H.sub0 H.sub1 H.cross0 H.cross1
        (show 0 < 4 by norm_num)
      F0 := H.F0
      F1 := H.F1
      w := fun j => by rw [H.blk j]; exact ⟨le_rfl, le_rfl⟩
      pop := fun p hp j => by
        rw [hnp] at hp
        obtain rfl : p = 0 := by omega
        rw [H.pop j]
        exact ⟨rfl, rfl, rfl, rfl⟩
      Q := fun xs _ => le_of_eq (hDen xs).symm
      den := hden
      reqP := fun N es σs p hx hp hσ' hS' => ⟨0, by rw [hna]; norm_num, ?_⟩
      reqD := fun N es σs p hx hp hσ' hS' => ⟨0, by rw [hna]; norm_num, ?_⟩ }
  · show (sr2ftvsF a0 a1 sg0 sg1 vw j).child 0 0 (vw j).w = _
    rw [hS j]; exact sr2ftvs_child_child _ _ _
  · rw [hnp] at hp
    obtain rfl : p = 0 := by omega
    have hb := hB _ hx
    rw [sr2ftsg_usig hσ' hu, eB0, eB1]
    have hD := hden _ hx
    have e : srExchRate N σs.sum / sr2ftpDen (sr2fttSegL pw inner a0 a1 sg0 sg1)
        (sr2ftvsD pw inner a0 a1 sg0 sg1 vw) (es.map (srExchRate N)) *
        (1 / 2 * sr2ftpDen (sr2fttSegL pw inner a0 a1 sg0 sg1) (sr2ftvsD pw inner a0 a1 sg0 sg1 vw)
          (es.map (srExchRate N))) = 1 / 2 * srExchRate N σs.sum := by
      field_simp
    rw [e]
    linarith
  · rw [hnp] at hp
    obtain rfl : p = 0 := by omega
    have hb := hB _ hx
    have hc := sr2ftt_segL_convex (pw := pw) (inner := inner) H.seg _ hx
    rw [sr2ftsg_usig hσ' hu]
    rw [← hDen] at hS'
    have h1 := sr2ft_mix_le hc.nonneg
      (a := fun j => ((vw j).w + ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G) / 2 - (vw j).ell)
      (b := fun j => ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G +
        1 / 2 * ((vw j).w - ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G)) fun j => by
        have := (H.ok j).1; dsimp only; linarith
    rw [sr2ft_mix_add, sr2ft_mix_smul] at h1
    rw [hDen] at hS'
    show _ ≤ ((sr2fttSegL pw inner a0 a1 sg0 sg1).mix (es.map (srExchRate N)) fun j =>
      ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G) + _
    simp only [Sr2LaySpec.mix] at hb hS' h1 ⊢
    linarith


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
# Shared-rows 2.8532298: fill layouts of three-point grids (`ModSr2FamTreeTFixL`)

Below a mixture node `(sr2ftSpec dom L)` whose block `j` (state `s_j`, second excess `G_j`, weight
`λ_j`) carries a three-point grid `G_j < mid_j < top_j` with last products `bG j`, `bM j`, `bT j`
at the three points (all at `s_j.child src_j tgt_j · sw`), the children with crossing counts
`σ_j` are served by a **fill layout** of `3 nb` blocks (concise §7, "Grid rule"): with
`a_j = λ_j (mid_j − G_j)`, `e_j = λ_j (top_j − G_j)` and `lo_j = min(σ_j, a_j)`, the block masses
`y_j = lo_j + θ (e_j − lo_j)`, `θ = (Σσ − Σlo)/Σ(e − lo)`, satisfy `lo_j ≤ y_j ≤ e_j` and
`Σ y_j = Σ σ_j`; block `j` is placed at `G_j + y_j/λ_j` by interpolating its two adjacent knots
(weights `λ_j − M0_j`, `M0_j − MT_j`, `MT_j` at `G, mid, top`). Its mixed state is the child at the
actual total `G + Σσ` (`sr2ftfx_st`).

The parameters of the fill layout are `xs ++ σ` (`m + nb` values); all divisors are constants
or `Σ(e − lo) ≥ Σ λ (top − mid) > 0`, so the weights are expressions (`sr2ftfx_lamE`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## Per-block algebra -/

/-- Mass at or above the middle point: `min(y, a)/(mid − G)`, `a = λ(mid − G)`. -/
def sr2ftfxM0 (lam G mid y : ℚ) : ℚ := min y (lam * (mid - G)) / (mid - G)

/-- Mass at the top point: `max(0, y − a)/(top − mid)`. -/
def sr2ftfxMT (lam G mid top y : ℚ) : ℚ := max 0 (y - lam * (mid - G)) / (top - mid)

theorem sr2ftfx_blk_nonneg {lam G mid top y : ℚ} (hGm : G < mid) (hmt : mid < top)
    (_hl : 0 ≤ lam) (hy0 : 0 ≤ y) (hye : y ≤ lam * (top - G)) :
    0 ≤ lam - sr2ftfxM0 lam G mid y ∧
      0 ≤ sr2ftfxM0 lam G mid y - sr2ftfxMT lam G mid top y ∧ 0 ≤ sr2ftfxMT lam G mid top y := by
  have h1 : 0 < mid - G := by linarith
  have h2 : 0 < top - mid := by linarith
  unfold sr2ftfxM0 sr2ftfxMT
  rcases le_total y (lam * (mid - G)) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
    refine ⟨?_, ?_, by simp⟩
    · rw [sub_nonneg, div_le_iff₀ h1]; exact h
    · simp only [zero_div, sub_zero]; exact div_nonneg hy0 h1.le
  · rw [min_eq_right h, max_eq_right (by linarith), mul_div_assoc, div_self h1.ne', mul_one]
    refine ⟨by simp, ?_, div_nonneg (by linarith) h2.le⟩
    rw [sub_nonneg, div_le_iff₀ h2]; nlinarith

theorem sr2ftfx_blk_g {lam G mid top y : ℚ} (hGm : G < mid) (hmt : mid < top) :
    (lam - sr2ftfxM0 lam G mid y) * G +
      (sr2ftfxM0 lam G mid y - sr2ftfxMT lam G mid top y) * mid +
        sr2ftfxMT lam G mid top y * top = lam * G + y := by
  have h1 : mid - G ≠ 0 := by linarith
  have h2 : top - mid ≠ 0 := by linarith
  unfold sr2ftfxM0 sr2ftfxMT
  rcases le_total y (lam * (mid - G)) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
    field_simp; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]
    field_simp; ring

/-! ## The fill -/

section
variable {n : ℕ}

/-- `lo_j = min(σ_j, a_j)`. -/
def sr2ftfxLo (A σ : Fin n → ℚ) (j : Fin n) : ℚ := min (σ j) (A j)

/-- `θ = (Σσ − Σlo)/Σ(e − lo)`. -/
def sr2ftfxTh (A E σ : Fin n → ℚ) : ℚ :=
  (∑ j, σ j - ∑ j, sr2ftfxLo A σ j) / ∑ j, (E j - sr2ftfxLo A σ j)

/-- `y_j = lo_j + θ (e_j − lo_j)`. -/
def sr2ftfxY (A E σ : Fin n → ℚ) (j : Fin n) : ℚ :=
  sr2ftfxLo A σ j + sr2ftfxTh A E σ * (E j - sr2ftfxLo A σ j)

theorem sr2ftfx_fill {A E σ : Fin n → ℚ} (hA0 : ∀ j, 0 ≤ A j) (hAE : ∀ j, A j ≤ E j)
    (hden : 0 < ∑ j, (E j - A j)) (hσ0 : ∀ j, 0 ≤ σ j) (hs : ∑ j, σ j ≤ ∑ j, E j) :
    0 < ∑ j, (E j - sr2ftfxLo A σ j) ∧
    (∀ j, min (σ j) (A j) ≤ sr2ftfxY A E σ j ∧ 0 ≤ sr2ftfxY A E σ j ∧
      sr2ftfxY A E σ j ≤ E j) ∧
    ∑ j, sr2ftfxY A E σ j = ∑ j, σ j := by
  have hlo : ∀ j, sr2ftfxLo A σ j ≤ A j := fun j => min_le_right _ _
  have hloσ : ∀ j, sr2ftfxLo A σ j ≤ σ j := fun j => min_le_left _ _
  have hlo0 : ∀ j, 0 ≤ sr2ftfxLo A σ j := fun j => le_min (hσ0 j) (hA0 j)
  have hD : 0 < ∑ j, (E j - sr2ftfxLo A σ j) :=
    lt_of_lt_of_le hden (Finset.sum_le_sum fun j _ => by linarith [hlo j])
  have hS1 : ∑ j, sr2ftfxLo A σ j ≤ ∑ j, σ j := Finset.sum_le_sum fun j _ => hloσ j
  have hS2 : ∑ j, σ j - ∑ j, sr2ftfxLo A σ j ≤ ∑ j, (E j - sr2ftfxLo A σ j) := by
    rw [Finset.sum_sub_distrib]; linarith
  have θ0 : 0 ≤ sr2ftfxTh A E σ := div_nonneg (by linarith) hD.le
  have θ1 : sr2ftfxTh A E σ ≤ 1 := (div_le_one hD).2 hS2
  refine ⟨hD, fun j => ?_, ?_⟩
  · have e1 : 0 ≤ E j - sr2ftfxLo A σ j := by linarith [hlo j, hAE j]
    have m1 : 0 ≤ sr2ftfxTh A E σ * (E j - sr2ftfxLo A σ j) := mul_nonneg θ0 e1
    have m2 : sr2ftfxTh A E σ * (E j - sr2ftfxLo A σ j) ≤ E j - sr2ftfxLo A σ j := by nlinarith
    unfold sr2ftfxY
    exact ⟨by unfold sr2ftfxLo at m1 ⊢; linarith, by linarith [hlo0 j], by linarith⟩
  · unfold sr2ftfxY
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sr2ftfxTh, div_mul_cancel₀ _ hD.ne']
    ring

end

/-! ## Sums over three appended copies -/

theorem sr2ftfx_sum3 {n : ℕ} (f : Fin (n + n + n) → ℚ) :
    ∑ i, f i = ∑ j : Fin n, (f (Fin.castAdd n (Fin.castAdd n j)) +
      f (Fin.castAdd n (Fin.natAdd n j)) + f (Fin.natAdd (n + n) j)) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

theorem sr2ftfx_app3_l {α : Type} {n : ℕ} (a b c : Fin n → α) (j : Fin n) :
    Fin.append (Fin.append a b) c (Fin.castAdd n (Fin.castAdd n j)) = a j := by
  simp only [Fin.append_left]

theorem sr2ftfx_app3_m {α : Type} {n : ℕ} (a b c : Fin n → α) (j : Fin n) :
    Fin.append (Fin.append a b) c (Fin.castAdd n (Fin.natAdd n j)) = b j := by
  simp only [Fin.append_left, Fin.append_right]

theorem sr2ftfx_app3_r {α : Type} {n : ℕ} (a b c : Fin n → α) (j : Fin n) :
    Fin.append (Fin.append a b) c (Fin.natAdd (n + n) j) = c j := by
  simp only [Fin.append_right]

theorem sr2ftfx_app3_map {α β : Type} {n : ℕ} (φ : α → β) (a b c : Fin n → α) :
    (fun i => φ (Fin.append (Fin.append a b) c i)) =
      Fin.append (Fin.append (fun j => φ (a j)) (fun j => φ (b j))) (fun j => φ (c j)) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Fin.append_left]
    · simp only [Fin.append_left, Fin.append_right]
  · simp only [Fin.append_right]

/-! ## The fill layout -/

/-- Grid data over a layout `L`: middle and top points, child sources/targets, orientation, and
the three last-product blocks per block of `L`. -/
structure Sr2ftfxD (L : Sr2LaySpec) where
  mid : Fin L.nb → ℚ
  top : Fin L.nb → ℚ
  src : Fin L.nb → ℚ
  tgt : Fin L.nb → ℚ
  sw : Bool
  bG : Fin L.nb → Sr2Block
  bM : Fin L.nb → Sr2Block
  bT : Fin L.nb → Sr2Block

section
variable (L : Sr2LaySpec) (D : Sr2ftfxD L) (m : ℕ)

/-- `a_j(xs) = λ_j (mid_j − G_j)`. -/
def sr2ftfxA (xs : List ℚ) (j : Fin L.nb) : ℚ := L.lam xs j * (D.mid j - (L.blk j).s.G)

/-- `e_j(xs) = λ_j (top_j − G_j)`. -/
def sr2ftfxE (xs : List ℚ) (j : Fin L.nb) : ℚ := L.lam xs j * (D.top j - (L.blk j).s.G)

/-- The crossing rates of the parameters `xs ++ σ`. -/
def sr2ftfxSig (ys : List ℚ) (j : Fin L.nb) : ℚ := ys.getD (m + j) 0

/-- Block masses `y_j` at `xs ++ σ`. -/
def sr2ftfxYs (ys : List ℚ) (j : Fin L.nb) : ℚ :=
  sr2ftfxY (sr2ftfxA L D (ys.take m)) (sr2ftfxE L D (ys.take m)) (sr2ftfxSig L m ys) j

/-- Fill weights. -/
def sr2ftfxLam (ys : List ℚ) : Fin (L.nb + L.nb + L.nb) → ℚ :=
  Fin.append (Fin.append
    (fun j => L.lam (ys.take m) j -
      sr2ftfxM0 (L.lam (ys.take m) j) (L.blk j).s.G (D.mid j) (sr2ftfxYs L D m ys j))
    (fun j => sr2ftfxM0 (L.lam (ys.take m) j) (L.blk j).s.G (D.mid j) (sr2ftfxYs L D m ys j) -
      sr2ftfxMT (L.lam (ys.take m) j) (L.blk j).s.G (D.mid j) (D.top j) (sr2ftfxYs L D m ys j)))
    (fun j => sr2ftfxMT (L.lam (ys.take m) j) (L.blk j).s.G (D.mid j) (D.top j)
      (sr2ftfxYs L D m ys j))

/-- The fill layout. -/
@[reducible] def sr2ftfxL : Sr2LaySpec where
  kind := .menu
  nb := L.nb + L.nb + L.nb
  lam := sr2ftfxLam L D m
  blk := Fin.append (Fin.append D.bG D.bM) D.bT
  np := 1
  na := fun _ => 1
  sel := fun _ _ _ => 0

/-- The range of the fill layout below `dom`: `xs ++ σ` with `σ ≥ 0`, `Σσ ≤ Σ λ (top − G)`. -/
def sr2ftfxDom (dom : List ℚ → Prop) (ys : List ℚ) : Prop :=
  ∃ xs σl, ys = xs ++ σl ∧ xs.length = m ∧ σl.length = L.nb ∧ dom xs ∧
    (∀ j : Fin L.nb, 0 ≤ σl.getD j 0) ∧
    ∑ j : Fin L.nb, σl.getD j 0 ≤ L.mix xs fun j => D.top j - (L.blk j).s.G

end

section
variable {L : Sr2LaySpec} {D : Sr2ftfxD L} {m : ℕ}

theorem sr2ftfx_getD_app {xs σl : List ℚ} (hm : xs.length = m) (j : ℕ) :
    (xs ++ σl).getD (m + j) 0 = σl.getD j 0 := by
  subst hm
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem sr2ftfx_take {xs σl : List ℚ} (hm : xs.length = m) : (xs ++ σl).take m = xs := by
  subst hm; simp

theorem sr2ftfx_sig_eq {xs σl : List ℚ} (hm : xs.length = m) :
    sr2ftfxSig L m (xs ++ σl) = fun j : Fin L.nb => σl.getD j 0 := by
  funext j; exact sr2ftfx_getD_app hm j

/-- Grid hypotheses: `G < mid < top` at every block. -/
def Sr2ftfxGrid (L : Sr2LaySpec) (D : Sr2ftfxD L) : Prop :=
  ∀ j, (L.blk j).s.G < D.mid j ∧ D.mid j < D.top j

/-- The fill facts at `xs ++ σl`. -/
theorem sr2ftfx_fill_at (hg : Sr2ftfxGrid L D) {dom : List ℚ → Prop}
    (hc : ∀ xs, dom xs → Sr2ftConvex (L.lam xs)) {ys : List ℚ}
    (hy : sr2ftfxDom L D m dom ys) :
    ∃ xs σl, ys = xs ++ σl ∧ xs.length = m ∧ dom xs ∧
      (∀ j, 0 ≤ sr2ftfxYs L D m ys j ∧ sr2ftfxYs L D m ys j ≤ sr2ftfxE L D xs j ∧
        min (σl.getD j 0) (sr2ftfxA L D xs j) ≤ sr2ftfxYs L D m ys j) ∧
      ∑ j, sr2ftfxYs L D m ys j = ∑ j : Fin L.nb, σl.getD j 0 ∧
      0 < ∑ j, (sr2ftfxE L D xs j - sr2ftfxLo (sr2ftfxA L D xs) (fun j : Fin L.nb => σl.getD j 0) j) := by
  obtain ⟨xs, σl, rfl, hm, -, hx, hσ0, hs⟩ := hy
  have hc' := hc xs hx
  have hA0 : ∀ j, 0 ≤ sr2ftfxA L D xs j := fun j =>
    mul_nonneg (hc'.nonneg j) (by linarith [(hg j).1])
  have hAE : ∀ j, sr2ftfxA L D xs j ≤ sr2ftfxE L D xs j := fun j =>
    mul_le_mul_of_nonneg_left (by linarith [(hg j).2]) (hc'.nonneg j)
  have hden : 0 < ∑ j, (sr2ftfxE L D xs j - sr2ftfxA L D xs j) := by
    have := sr2ft_mix_lt hc' (a := fun _ => (0 : ℚ)) (b := fun j => D.top j - D.mid j)
      fun j => by linarith [(hg j).2]
    simp only [mul_zero, Finset.sum_const_zero] at this
    refine this.trans_le (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    unfold sr2ftfxA sr2ftfxE; ring
  have hsE : ∑ j : Fin L.nb, σl.getD j 0 ≤ ∑ j, sr2ftfxE L D xs j := hs
  have F := sr2ftfx_fill hA0 hAE hden hσ0 hsE
  have hY : sr2ftfxYs L D m (xs ++ σl) = sr2ftfxY (sr2ftfxA L D xs) (sr2ftfxE L D xs)
      (fun j : Fin L.nb => σl.getD j 0) := by
    funext j
    simp only [sr2ftfxYs, sr2ftfx_take hm, sr2ftfx_sig_eq hm]
  refine ⟨xs, σl, rfl, hm, hx, fun j => ?_, ?_, F.1⟩
  · rw [hY]; exact ⟨(F.2.1 j).2.1, (F.2.1 j).2.2, (F.2.1 j).1⟩
  · rw [hY]; exact F.2.2

/-- The weights of block `j` at its three points. -/
theorem sr2ftfx_lam_parts (ys : List ℚ) (j : Fin L.nb) :
    sr2ftfxLam L D m ys (Fin.castAdd L.nb (Fin.castAdd L.nb j)) =
      L.lam (ys.take m) j -
        sr2ftfxM0 (L.lam (ys.take m) j) (L.blk j).s.G (D.mid j) (sr2ftfxYs L D m ys j) ∧
    sr2ftfxLam L D m ys (Fin.castAdd L.nb (Fin.natAdd L.nb j)) =
      sr2ftfxM0 (L.lam (ys.take m) j) (L.blk j).s.G (D.mid j) (sr2ftfxYs L D m ys j) -
        sr2ftfxMT (L.lam (ys.take m) j) (L.blk j).s.G (D.mid j) (D.top j) (sr2ftfxYs L D m ys j) ∧
    sr2ftfxLam L D m ys (Fin.natAdd (L.nb + L.nb) j) =
      sr2ftfxMT (L.lam (ys.take m) j) (L.blk j).s.G (D.mid j) (D.top j) (sr2ftfxYs L D m ys j) := by
  simp only [sr2ftfxLam, Fin.append_left, Fin.append_right, and_self]

/-- Mixtures of the fill layout of appended values. -/
theorem sr2ftfx_mix (ys : List ℚ) (a b c : Fin L.nb → ℚ) :
    (sr2ftfxL L D m).mix ys (Fin.append (Fin.append a b) c) =
      ∑ j, ((L.lam (ys.take m) j -
          sr2ftfxM0 (L.lam (ys.take m) j) (L.blk j).s.G (D.mid j) (sr2ftfxYs L D m ys j)) * a j +
        (sr2ftfxM0 (L.lam (ys.take m) j) (L.blk j).s.G (D.mid j) (sr2ftfxYs L D m ys j) -
          sr2ftfxMT (L.lam (ys.take m) j) (L.blk j).s.G (D.mid j) (D.top j)
            (sr2ftfxYs L D m ys j)) * b j +
        sr2ftfxMT (L.lam (ys.take m) j) (L.blk j).s.G (D.mid j) (D.top j)
          (sr2ftfxYs L D m ys j) * c j) := by
  show ∑ i, sr2ftfxLam L D m ys i * _ = _
  rw [sr2ftfx_sum3]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨e1, e2, e3⟩ := sr2ftfx_lam_parts (D := D) (m := m) ys j
  rw [e1, e2, e3, sr2ftfx_app3_l, sr2ftfx_app3_m, sr2ftfx_app3_r]

/-- A value constant over the three points mixes as in `L`. -/
theorem sr2ftfx_mix_same (ys : List ℚ) (a : Fin L.nb → ℚ) :
    (sr2ftfxL L D m).mix ys (Fin.append (Fin.append a a) a) = L.mix (ys.take m) a := by
  rw [sr2ftfx_mix]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sr2ftfx_convex (hg : Sr2ftfxGrid L D) {dom : List ℚ → Prop}
    (hc : ∀ xs, dom xs → Sr2ftConvex (L.lam xs)) {ys : List ℚ}
    (hy : sr2ftfxDom L D m dom ys) : Sr2ftConvex ((sr2ftfxL L D m).lam ys) := by
  obtain ⟨xs, σl, rfl, hm, hx, hY, -, -⟩ := sr2ftfx_fill_at hg hc hy
  have hc' := hc xs hx
  refine ⟨fun i => ?_, ?_⟩
  · show 0 ≤ sr2ftfxLam L D m (xs ++ σl) i
    have hb := fun j => sr2ftfx_blk_nonneg (y := sr2ftfxYs L D m (xs ++ σl) j) (hg j).1 (hg j).2
      (hc'.nonneg j) (hY j).1 (by have := (hY j).2.1; unfold sr2ftfxE at this; exact this)
    refine Fin.addCases (fun k => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) k
      · simp only [sr2ftfxLam, Fin.append_left, sr2ftfx_take hm]; exact (hb j).1
      · simp only [sr2ftfxLam, Fin.append_left, Fin.append_right, sr2ftfx_take hm]
        exact (hb j).2.1
    · simp only [sr2ftfxLam, Fin.append_right, sr2ftfx_take hm]; exact (hb j).2.2
  · show ∑ i, sr2ftfxLam L D m (xs ++ σl) i = 1
    rw [sr2ftfx_sum3, ← hc'.sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨e1, e2, e3⟩ := sr2ftfx_lam_parts (D := D) (m := m) (xs ++ σl) j
    rw [e1, e2, e3, sr2ftfx_take hm]; ring

/-- State facts of the three point blocks. -/
structure Sr2ftfxOK (L : Sr2LaySpec) (D : Sr2ftfxD L) : Prop where
  sG : ∀ j, (D.bG j).s = (L.blk j).s.child (D.src j) (D.tgt j) (L.blk j).s.G D.sw
  sM : ∀ j, (D.bM j).s = (L.blk j).s.child (D.src j) (D.tgt j) (D.mid j) D.sw
  sT : ∀ j, (D.bT j).s = (L.blk j).s.child (D.src j) (D.tgt j) (D.top j) D.sw

/-- **The mixed state of the fill layout is the child** at the total `G + Σσ`. -/
theorem sr2ftfx_st (H : Sr2ftfxOK L D) (hg : Sr2ftfxGrid L D) {dom : List ℚ → Prop}
    (hc : ∀ xs, dom xs → Sr2ftConvex (L.lam xs)) {ys : List ℚ}
    (hy : sr2ftfxDom L D m dom ys) :
    ∃ xs σl, ys = xs ++ σl ∧ xs.length = m ∧ dom xs ∧
      (sr2ftfxL L D m).st ys = (L.st xs).child (L.mix xs D.src) (L.mix xs D.tgt)
        ((L.st xs).G + ∑ j : Fin L.nb, σl.getD j 0) D.sw := by
  obtain ⟨xs, σl, rfl, hm, hx, -, hsum, -⟩ := sr2ftfx_fill_at hg hc hy
  refine ⟨xs, σl, rfl, hm, hx, ?_⟩
  have key : ∀ a : Fin L.nb → ℚ,
      (sr2ftfxL L D m).mix (xs ++ σl) (Fin.append (Fin.append a a) a) = L.mix xs a := by
    intro a; rw [sr2ftfx_mix_same, sr2ftfx_take hm]
  have hG : (sr2ftfxL L D m).mix (xs ++ σl)
      (Fin.append (Fin.append (fun j => (L.blk j).s.G) D.mid) D.top) =
      (L.st xs).G + ∑ j : Fin L.nb, σl.getD j 0 := by
    rw [sr2ftfx_mix, ← hsum]
    show _ = L.mix xs _ + _
    unfold Sr2LaySpec.mix
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sr2ftfx_take hm]
    exact sr2ftfx_blk_g (hg j).1 (hg j).2
  have hs : (fun i => ((sr2ftfxL L D m).blk i).s) = fun i =>
      (Fin.append (Fin.append (fun j => (L.blk j).s) (fun j => (L.blk j).s))
        (fun j => (L.blk j).s) i).child
        (Fin.append (Fin.append D.src D.src) D.src i) (Fin.append (Fin.append D.tgt D.tgt) D.tgt i)
        (Fin.append (Fin.append (fun j => (L.blk j).s.G) D.mid) D.top i) D.sw
        ((fun _ => (0 : ℚ)) i) ((fun _ => (0 : ℚ)) i) := by
    funext i
    refine Fin.addCases (fun k => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) k
      · simp only [Fin.append_left, H.sG j]
      · simp only [Fin.append_left, Fin.append_right, H.sM j]
    · simp only [Fin.append_right, H.sT j]
  rw [sr2ft_lay_st, hs, ← sr2ft_child_mix]
  have e1 : sr2ftMixL ((sr2ftfxL L D m).lam (xs ++ σl))
      (Fin.append (Fin.append (fun j => (L.blk j).s) (fun j => (L.blk j).s))
        (fun j => (L.blk j).s)) = L.st xs := by
    have hR := key fun j => (L.blk j).s.R
    have hA := key fun j => (L.blk j).s.A
    have hB := key fun j => (L.blk j).s.B
    have hX := key fun j => (L.blk j).s.X
    have hG' := key fun j => (L.blk j).s.G
    have mR := sr2ftfx_app3_map Sr2Lists.R (fun j => (L.blk j).s) (fun j => (L.blk j).s)
      (fun j => (L.blk j).s)
    have mA := sr2ftfx_app3_map Sr2Lists.A (fun j => (L.blk j).s) (fun j => (L.blk j).s)
      (fun j => (L.blk j).s)
    have mB := sr2ftfx_app3_map Sr2Lists.B (fun j => (L.blk j).s) (fun j => (L.blk j).s)
      (fun j => (L.blk j).s)
    have mX := sr2ftfx_app3_map Sr2Lists.X (fun j => (L.blk j).s) (fun j => (L.blk j).s)
      (fun j => (L.blk j).s)
    have mG := sr2ftfx_app3_map Sr2Lists.G (fun j => (L.blk j).s) (fun j => (L.blk j).s)
      (fun j => (L.blk j).s)
    simp only [Sr2LaySpec.mix] at hR hA hB hX hG'
    simp only [sr2ftMixL, Sr2LaySpec.st, Sr2LaySpec.mix]
    rw [← hR, ← hA, ← hB, ← hX, ← hG']
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [show (Fin.append (Fin.append (fun j => (L.blk j).s) (fun j => (L.blk j).s)) (fun j => (L.blk j).s) i).R = _ from congrFun mR i]
    · exact Finset.sum_congr rfl fun i _ => by rw [show (Fin.append (Fin.append (fun j => (L.blk j).s) (fun j => (L.blk j).s)) (fun j => (L.blk j).s) i).A = _ from congrFun mA i]
    · exact Finset.sum_congr rfl fun i _ => by rw [show (Fin.append (Fin.append (fun j => (L.blk j).s) (fun j => (L.blk j).s)) (fun j => (L.blk j).s) i).B = _ from congrFun mB i]
    · exact Finset.sum_congr rfl fun i _ => by rw [show (Fin.append (Fin.append (fun j => (L.blk j).s) (fun j => (L.blk j).s)) (fun j => (L.blk j).s) i).X = _ from congrFun mX i]
    · exact Finset.sum_congr rfl fun i _ => by rw [show (Fin.append (Fin.append (fun j => (L.blk j).s) (fun j => (L.blk j).s)) (fun j => (L.blk j).s) i).G = _ from congrFun mG i]
  rw [e1]
  have k1 := key D.src
  have k2 := key D.tgt
  simp only [Sr2LaySpec.mix] at k1 k2 hG
  simp only [k1, k2, hG, mul_zero, Finset.sum_const_zero]
  rfl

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
# Shared-rows 2.8532298: fill layouts as expressions (`ModSr2FamTreeTFixE`)

The weights of the fill layout `sr2ftfxL L D m` (ModSr2FamTreeTFixL) as expressions in the
parameters `xs ++ σ` (`sr2ftfxLamE`, `sr2ftfx_lamE`), from weight expressions of `L`; and the
bounded range of the fill node (`sr2ftfx_domBd`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2fteE

section
variable {L : Sr2LaySpec} (D : Sr2ftfxD L) (m : ℕ) (lamE : Fin L.nb → Sr2fteE)

/-- `a_j`. -/
def sr2ftfxAE (j : Fin L.nb) : Sr2fteE := .mul (lamE j) (.c (D.mid j - (L.blk j).s.G))
/-- `e_j`. -/
def sr2ftfxEE (j : Fin L.nb) : Sr2fteE := .mul (lamE j) (.c (D.top j - (L.blk j).s.G))
/-- `lo_j`. -/
def sr2ftfxLoE (j : Fin L.nb) : Sr2fteE := .min (.v (m + j)) (sr2ftfxAE D lamE j)
/-- `θ`. -/
def sr2ftfxThE : Sr2fteE :=
  .div (.sub (sr2fteSum (List.ofFn fun j : Fin L.nb => Sr2fteE.v (m + j)))
      (sr2fteSum (List.ofFn fun j => sr2ftfxLoE D m lamE j)))
    (sr2fteSum (List.ofFn fun j => .sub (sr2ftfxEE D lamE j) (sr2ftfxLoE D m lamE j)))
/-- `y_j`. -/
def sr2ftfxYE (j : Fin L.nb) : Sr2fteE :=
  .add (sr2ftfxLoE D m lamE j)
    (.mul (sr2ftfxThE D m lamE) (.sub (sr2ftfxEE D lamE j) (sr2ftfxLoE D m lamE j)))
/-- `M0_j`. -/
def sr2ftfxM0E (j : Fin L.nb) : Sr2fteE :=
  .div (.min (sr2ftfxYE D m lamE j) (sr2ftfxAE D lamE j)) (.c (D.mid j - (L.blk j).s.G))
/-- `MT_j`. -/
def sr2ftfxMTE (j : Fin L.nb) : Sr2fteE :=
  .div (.max (.c 0) (.sub (sr2ftfxYE D m lamE j) (sr2ftfxAE D lamE j))) (.c (D.top j - D.mid j))

/-- The fill weight expressions. -/
def sr2ftfxLamE : Fin (L.nb + L.nb + L.nb) → Sr2fteE :=
  Fin.append (Fin.append (fun j => .sub (lamE j) (sr2ftfxM0E D m lamE j))
    (fun j => .sub (sr2ftfxM0E D m lamE j) (sr2ftfxMTE D m lamE j))) (sr2ftfxMTE D m lamE)

end

theorem sr2ftfx_sumE_eval (ρ : ℕ → ℚ) {n : ℕ} (f : Fin n → Sr2fteE) :
    (sr2fteSum (List.ofFn f)).eval ρ = ∑ j, (f j).eval ρ := by
  rw [sr2fte_sum_eval, List.map_ofFn, List.sum_ofFn]; rfl

theorem sr2ftfx_sumE_df (ρ : ℕ → ℚ) {n : ℕ} (f : Fin n → Sr2fteE) (h : ∀ j, (f j).Df ρ) :
    (sr2fteSum (List.ofFn f)).Df ρ :=
  sr2fte_sum_df ρ _ fun e he => by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 he; exact h j

section
variable {dom : List ℚ → Prop} {L : Sr2LaySpec} {D : Sr2ftfxD L} {m : ℕ}
  {lamE : Fin L.nb → Sr2fteE}

theorem sr2ftfx_lamE (hg : Sr2ftfxGrid L D) (hc : ∀ xs, dom xs → Sr2ftConvex (L.lam xs))
    (h : Sr2ftmLamE dom L m lamE) :
    Sr2ftmLamE (sr2ftfxDom L D m dom) (sr2ftfxL L D m) (m + L.nb) (sr2ftfxLamE D m lamE) := by
  intro ys hy
  have hy' := hy
  obtain ⟨xs, σl, rfl, hm, hσl, hx, -, -⟩ := hy
  obtain ⟨xs', σl', e, hm', -, -, -, hden⟩ := sr2ftfx_fill_at hg hc hy'
  have h1 : xs' = xs := by
    have := congrArg (List.take m) e
    rw [sr2ftfx_take hm, sr2ftfx_take hm'] at this
    exact this.symm
  rw [h1] at e
  have h2 : σl' = σl := (List.append_cancel_left e).symm
  rw [h1, h2] at hden
  refine ⟨by simp [hm, hσl], fun ρ hρ i => ?_⟩
  have hρ' : ∀ i < m, ρ i = xs.getD i 0 := fun i hi => by
    rw [hρ i (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < xs.length by omega)]
  have hv : ∀ j : Fin L.nb, ρ (m + j) = σl.getD j 0 := fun j => by
    rw [hρ (m + j) (by omega)]; exact sr2ftfx_getD_app hm j
  have hlj := (h xs hx).2 ρ hρ'
  have hGm : ∀ j, D.mid j - (L.blk j).s.G ≠ 0 := fun j => by linarith [(hg j).1]
  have hmt : ∀ j, D.top j - D.mid j ≠ 0 := fun j => by linarith [(hg j).2]
  -- evaluations
  have eA : ∀ j, (sr2ftfxAE D lamE j).Df ρ ∧ (sr2ftfxAE D lamE j).eval ρ = sr2ftfxA L D xs j :=
    fun j => ⟨⟨(hlj j).1, trivial⟩, by simp only [sr2ftfxAE, Sr2fteE.eval, (hlj j).2]; rfl⟩
  have eE : ∀ j, (sr2ftfxEE D lamE j).Df ρ ∧ (sr2ftfxEE D lamE j).eval ρ = sr2ftfxE L D xs j :=
    fun j => ⟨⟨(hlj j).1, trivial⟩, by simp only [sr2ftfxEE, Sr2fteE.eval, (hlj j).2]; rfl⟩
  have eLo : ∀ j, (sr2ftfxLoE D m lamE j).Df ρ ∧ (sr2ftfxLoE D m lamE j).eval ρ =
      sr2ftfxLo (sr2ftfxA L D xs) (fun j : Fin L.nb => σl.getD j 0) j :=
    fun j => ⟨⟨trivial, (eA j).1⟩, by
      simp only [sr2ftfxLoE, Sr2fteE.eval, (eA j).2, hv, sr2ftfxLo]⟩
  have eTh : (sr2ftfxThE D m lamE).Df ρ ∧ (sr2ftfxThE D m lamE).eval ρ =
      sr2ftfxTh (sr2ftfxA L D xs) (sr2ftfxE L D xs) (fun j : Fin L.nb => σl.getD j 0) := by
    have eS := sr2ftfx_sumE_eval ρ fun j : Fin L.nb => Sr2fteE.v (m + j)
    have eSL := sr2ftfx_sumE_eval ρ fun j => sr2ftfxLoE D m lamE j
    have eDn := sr2ftfx_sumE_eval ρ fun j => Sr2fteE.sub (sr2ftfxEE D lamE j) (sr2ftfxLoE D m lamE j)
    simp only [Sr2fteE.eval, hv, (eLo _).2, (eE _).2] at eS eSL eDn
    refine ⟨⟨⟨sr2ftfx_sumE_df ρ _ fun _ => trivial, sr2ftfx_sumE_df ρ _ fun j => (eLo j).1⟩,
      sr2ftfx_sumE_df ρ _ fun j => ⟨(eE j).1, (eLo j).1⟩, ?_⟩, ?_⟩
    · rw [eDn]; exact hden.ne'
    · simp only [sr2ftfxThE, Sr2fteE.eval, eS, eSL, eDn, sr2ftfxTh]
  have eY : ∀ j, (sr2ftfxYE D m lamE j).Df ρ ∧ (sr2ftfxYE D m lamE j).eval ρ =
      sr2ftfxYs L D (m := m) (xs ++ σl) j := by
    intro j
    refine ⟨⟨(eLo j).1, eTh.1, (eE j).1, (eLo j).1⟩, ?_⟩
    simp only [sr2ftfxYE, Sr2fteE.eval, (eLo j).2, eTh.2, (eE j).2, sr2ftfxYs, sr2ftfx_take hm,
      sr2ftfx_sig_eq hm, sr2ftfxY]
  have eM0 : ∀ j, (sr2ftfxM0E D m lamE j).Df ρ ∧ (sr2ftfxM0E D m lamE j).eval ρ =
      sr2ftfxM0 (L.lam xs j) (L.blk j).s.G (D.mid j) (sr2ftfxYs L D (m := m) (xs ++ σl) j) := by
    intro j
    refine ⟨⟨⟨(eY j).1, (eA j).1⟩, trivial, hGm j⟩, ?_⟩
    simp only [sr2ftfxM0E, Sr2fteE.eval, (eY j).2, (eA j).2, sr2ftfxM0, sr2ftfxA]
  have eMT : ∀ j, (sr2ftfxMTE D m lamE j).Df ρ ∧ (sr2ftfxMTE D m lamE j).eval ρ =
      sr2ftfxMT (L.lam xs j) (L.blk j).s.G (D.mid j) (D.top j)
        (sr2ftfxYs L D (m := m) (xs ++ σl) j) := by
    intro j
    refine ⟨⟨⟨trivial, (eY j).1, (eA j).1⟩, trivial, hmt j⟩, ?_⟩
    simp only [sr2ftfxMTE, Sr2fteE.eval, (eY j).2, (eA j).2, sr2ftfxMT, sr2ftfxA]
  show _ ∧ _ = sr2ftfxLam L D m (xs ++ σl) i
  refine Fin.addCases (fun k => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [sr2ftfxLamE, sr2ftfxLam, Fin.append_left, sr2ftfx_take hm]
      exact ⟨⟨(hlj j).1, (eM0 j).1⟩, by simp only [Sr2fteE.eval, (hlj j).2, (eM0 j).2]⟩
    · simp only [sr2ftfxLamE, sr2ftfxLam, Fin.append_left, Fin.append_right, sr2ftfx_take hm]
      exact ⟨⟨(eM0 j).1, (eMT j).1⟩, by simp only [Sr2fteE.eval, (eM0 j).2, (eMT j).2]⟩
  · simp only [sr2ftfxLamE, sr2ftfxLam, Fin.append_right, sr2ftfx_take hm]
    exact eMT j

/-- The fill node has a bounded range. -/
theorem sr2ftfx_domBd (hc : ∀ xs, dom xs → Sr2ftConvex (L.lam xs))
    (hbd : ∃ B : ℚ, ∀ xs, dom xs → ∀ x ∈ xs, x ≤ B) :
    Sr2DomBd (sr2ftSpec (sr2ftfxDom L D m dom) (sr2ftfxL L D m)) := by
  obtain ⟨B, hB⟩ := hbd
  refine ⟨max B (∑ j, |D.top j - (L.blk j).s.G|), ?_⟩
  rintro ys ⟨xs, σl, rfl, hm, hσl, hx, hσ0, hs⟩ y hy
  rcases List.mem_append.1 hy with hy | hy
  · exact le_max_of_le_left (hB xs hx y hy)
  · refine le_max_of_le_right ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hiσ : σl[i] = σl.getD (⟨i, by omega⟩ : Fin L.nb) 0 := by
      simp [List.getD_eq_getElem?_getD, hi]
    rw [hiσ]
    have h1 : σl.getD (⟨i, by omega⟩ : Fin L.nb) 0 ≤ ∑ j : Fin L.nb, σl.getD j 0 :=
      Finset.single_le_sum (f := fun j : Fin L.nb => σl.getD j 0) (fun j _ => hσ0 j)
        (Finset.mem_univ _)
    refine h1.trans (hs.trans ?_)
    have hc' := hc xs hx
    unfold Sr2LaySpec.mix
    refine Finset.sum_le_sum fun j _ => ?_
    have h0 := hc'.nonneg j
    have h1 : L.lam xs j ≤ 1 := by
      have := Finset.single_le_sum (f := L.lam xs) (fun i _ => hc'.nonneg i) (Finset.mem_univ j)
      linarith [hc'.sum]
    have a1 := le_abs_self (D.top j - (L.blk j).s.G)
    have a2 := abs_nonneg (D.top j - (L.blk j).s.G)
    nlinarith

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
# Shared-rows 2.8532298: fill nodes (`ModSr2FamTreeTFixN`)

A *fill node* is a mixture node `S = sr2ftSpec dom L` with two kids: the fill layout of last
products `sr2ftfxL L D m` (ModSr2FamTreeTFixL; parameters `xs ++ σ`, orientation `D.sw`) for
total crossing rates `s ≤ Σ λ (top − G)`, and the direct child leaf above. The guard is the
expression `Σ λ (top − G) − s` (`sr2ftmdG`).

* `sr2ftfx_kid`: the route conditions of the fill kid from the requirement bound
  `b + Σ u σ ≤ d_kid`;
* `Sr2ftfxFacts`, `Sr2ftfxFacts.treeOK`: the fill node is an OK tree.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## Crossing rates as parameters -/

theorem sr2ftfx_getD_map (N : ℕ) (σs : List ℕ) (j : ℕ) :
    (σs.map (srExchRate N)).getD j 0 = srExchRate N (σs.getD j 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases σs[j]? <;> simp [srExchRate]

theorem sr2ftfx_sig_sum (N : ℕ) {σs : List ℕ} {nb : ℕ} (hσ : σs.length = nb) :
    ∑ j : Fin nb, (σs.map (srExchRate N)).getD j 0 = srExchRate N σs.sum := by
  simp only [sr2ftfx_getD_map]
  rw [sr2ftm_sum_fin (srExchRate N) σs nb hσ, sr2ftm_exch_sum]

/-- Outputs `es ++ σs` (`k` values). -/
def sr2ftfxOuts (k : ℕ) : List Sr2fpPoly := (List.range k).map sr2fthOv

theorem sr2ftfx_outs_eval (Lg : ℕ) {es σs : List ℕ} {k : ℕ} (hk : (es ++ σs).length = k) :
    (sr2ftfxOuts k).map (fun t => (t.eval (sr2frEnv Lg es σs)).toNat) = es ++ σs := by
  subst hk
  apply List.ext_getElem (by simp [sr2ftfxOuts])
  intro i h1 h2
  simp only [sr2ftfxOuts, List.map_map, List.getElem_map, List.getElem_range, Function.comp,
    sr2fth_ov_eval]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-! ## The fill kid -/

section
variable {dom : List ℚ → Prop} {L : Sr2LaySpec} {D : Sr2ftfxD L} {m : ℕ}

theorem sr2ftfx_st' (H : Sr2ftfxOK L D) (hg : Sr2ftfxGrid L D)
    (hc : ∀ xs, dom xs → Sr2ftConvex (L.lam xs)) {xs σl : List ℚ} (hm : xs.length = m)
    (hy : sr2ftfxDom L D m dom (xs ++ σl)) :
    (sr2ftfxL L D m).st (xs ++ σl) = (L.st xs).child (L.mix xs D.src) (L.mix xs D.tgt)
      ((L.st xs).G + ∑ j : Fin L.nb, σl.getD j 0) D.sw := by
  obtain ⟨xs', σl', e, hm', -, h⟩ := sr2ftfx_st (m := m) H hg hc hy
  have h1 : xs' = xs := by
    have := congrArg (List.take m) e
    rw [sr2ftfx_take hm, sr2ftfx_take hm'] at this
    exact this.symm
  rw [h1] at e
  have h2 : σl' = σl := (List.append_cancel_left e).symm
  rw [h1, h2] at h
  exact h

/-- The three weights of block `j` are nonnegative on the range. -/
theorem sr2ftfx_parts_nonneg (hg : Sr2ftfxGrid L D) (hc : ∀ xs, dom xs → Sr2ftConvex (L.lam xs))
    {ys : List ℚ} (hy : sr2ftfxDom L D m dom ys) (j : Fin L.nb) :
    0 ≤ L.lam (ys.take m) j -
        sr2ftfxM0 (L.lam (ys.take m) j) (L.blk j).s.G (D.mid j) (sr2ftfxYs L D m ys j) ∧
    0 ≤ sr2ftfxM0 (L.lam (ys.take m) j) (L.blk j).s.G (D.mid j) (sr2ftfxYs L D m ys j) -
        sr2ftfxMT (L.lam (ys.take m) j) (L.blk j).s.G (D.mid j) (D.top j) (sr2ftfxYs L D m ys j) ∧
    0 ≤ sr2ftfxMT (L.lam (ys.take m) j) (L.blk j).s.G (D.mid j) (D.top j)
        (sr2ftfxYs L D m ys j) := by
  have hcv := sr2ftfx_convex hg hc hy
  obtain ⟨e1, e2, e3⟩ := sr2ftfx_lam_parts (D := D) (m := m) ys j
  have n1 := hcv.nonneg (Fin.castAdd L.nb (Fin.castAdd L.nb j))
  have n2 := hcv.nonneg (Fin.castAdd L.nb (Fin.natAdd L.nb j))
  have n3 := hcv.nonneg (Fin.natAdd (L.nb + L.nb) j)
  change 0 ≤ sr2ftfxLam L D m ys _ at n1 n2 n3
  rw [e1] at n1; rw [e2] at n2; rw [e3] at n3
  exact ⟨n1, n2, n3⟩

/-- **Route conditions of the fill kid** at total crossing rate `s ≤ Σ λ (top − G)`. -/
theorem sr2ftfx_kid (H : Sr2ftfxOK L D) (hg : Sr2ftfxGrid L D) (HN : Sr2ftmLN (sr2ftfxL L D m))
    (hc : ∀ xs, dom xs → Sr2ftConvex (L.lam xs)) {b : ℕ → ℕ → List ℚ → ℚ}
    {N p : ℕ} {es σs : List ℕ} (hes : es.length = m) (hσ : σs.length = L.nb)
    (hdom : dom (es.map (srExchRate N)))
    (hpop : ∀ j, (L.pop j p).y = D.src j ∧ (L.pop j p).t = D.tgt j ∧ (L.pop j p).r = 0 ∧
      (L.pop j p).D = 0)
    (hR : 0 ≤ (sr2stChild (sr2ftSpec dom L) L N es σs p false).R)
    (hw : ∀ j, (D.bG j).w ≤ (L.blk j).w ∧ (D.bM j).w ≤ (L.blk j).w ∧ (D.bT j).w ≤ (L.blk j).w)
    (hs : srExchRate N σs.sum ≤
      L.mix (es.map (srExchRate N)) fun j => D.top j - (L.blk j).s.G)
    (hreq : ∃ α < L.na p, b p α (es.map (srExchRate N)) + L.usig N p α σs ≤
      (sr2ftSpec (sr2ftfxDom L D m dom) (sr2ftfxL L D m)).d ((es ++ σs).map (srExchRate N))) :
    Sr2ftmKidOK (sr2ftSpec dom L) L b N es σs p
      (sr2ftSpec (sr2ftfxDom L D m dom) (sr2ftfxL L D m)) ((es ++ σs).map (srExchRate N))
      D.sw := by
  set xs := es.map (srExchRate N) with hxs
  set σl := σs.map (srExchRate N) with hσl
  have hm : xs.length = m := by simp [hxs, hes]
  have hys : (es ++ σs).map (srExchRate N) = xs ++ σl := by simp [hxs, hσl]
  have hsum : ∑ j : Fin L.nb, σl.getD j 0 = srExchRate N σs.sum := sr2ftfx_sig_sum N hσ
  have hK : sr2ftfxDom L D m dom (xs ++ σl) :=
    ⟨xs, σl, rfl, hm, by simp [hσl, hσ], hdom, fun j => by
      rw [hσl, sr2ftfx_getD_map]; exact sr2ftm_exch_nonneg _ _, by rw [hsum]; exact hs⟩
  have hcv := sr2ftfx_convex hg hc hK
  have hst := sr2ftfx_st' H hg hc hm hK
  have hchild : sr2stChild (sr2ftSpec dom L) L N es σs p D.sw =
      (sr2ftfxL L D m).st (xs ++ σl) := by
    rw [hst, hsum]
    have e1 : (fun j => (L.pop j p).y) = D.src := funext fun j => (hpop j).1
    have e2 : (fun j => (L.pop j p).t) = D.tgt := funext fun j => (hpop j).2.1
    have e3 : (fun j => (L.pop j p).r) = fun _ => 0 := funext fun j => (hpop j).2.2.1
    have e4 : (fun j => (L.pop j p).D) = fun _ => 0 := funext fun j => (hpop j).2.2.2
    simp only [sr2stChild, e1, e2, e3, e4, ← hxs, sr2ftSpec]
    simp [Sr2LaySpec.mix]
  rw [hys]
  have hroom := sr2ftt_room_mix hcv (fun i => (HN.visOK i).choose_spec.2.state)
  have hdw := sr2ftt_dw_mix hcv.nonneg (fun i => (HN.visOK i).choose_spec.2.state)
  obtain ⟨α, hα, hle⟩ := hreq
  rw [hys] at hle
  refine ⟨hK, ?_, ?_, ?_, α, hα, ?_, Or.inr ?_⟩
  · show 0 ≤ ((sr2ftfxL L D m).st _).R
    rw [← hchild, sr2ftmd_child_R]; exact hR
  · show (sr2ftfxL L D m).mix _ (fun i => ((sr2ftfxL L D m).blk i).w) ≤ L.mix xs _
    rw [show (fun i => ((sr2ftfxL L D m).blk i).w) = _ from
      sr2ftfx_app3_map Sr2Block.w D.bG D.bM D.bT, sr2ftfx_mix]
    unfold Sr2LaySpec.mix
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨n1, n2, n3⟩ := sr2ftfx_parts_nonneg hg hc hK j
    rw [sr2ftfx_take hm] at n1 n2 n3 ⊢
    obtain ⟨w1, w2, w3⟩ := hw j
    nlinarith [mul_le_mul_of_nonneg_left w1 n1, mul_le_mul_of_nonneg_left w2 n2,
      mul_le_mul_of_nonneg_left w3 n3]
  · exact hroom
  · show sr2fsF ((sr2ftfxL L D m).st _) - _ + sr2stPad (sr2stChild _ L N es σs p D.sw) _ ≤ _
    have e : sr2stPad ((sr2ftfxL L D m).st (xs ++ σl))
        ((sr2ftSpec (sr2ftfxDom L D m dom) (sr2ftfxL L D m)).st (xs ++ σl)) = 0 :=
      sr2ftm_pad_self _
    rw [hchild, e]; linarith
  · exact hle.trans hdw.1

end

/-! ## The route of a fill node -/

/-- The route tree of a fill node: guard `Σ λ q − s`. -/
def sr2ftfxRT {n : ℕ} (lamE : Fin n → Sr2fteE) (q : Fin n → ℚ) (m nb : ℕ) (sw : Bool) :
    Sr2fpDL (Sr2frLeaf 2) :=
  sr2fteTest (sr2ftmdG lamE q m nb) (.leaf (0, sr2ftfxOuts (m + nb), sw))
    (.leaf (1, sr2ftmOuts m nb, false))

theorem sr2ftfx_route_eq {dom : List ℚ → Prop} {L : Sr2LaySpec} {m : ℕ}
    {lamE : Fin L.nb → Sr2fteE} (hlam : Sr2ftmLamE dom L m lamE) (q : Fin L.nb → ℚ) (sw : Bool)
    {N p : ℕ} {es σs : List ℕ} (hdom : dom (es.map (srExchRate N))) (hσ : σs.length = L.nb) :
    sr2frRoute (sr2ftfxRT lamE q m L.nb sw).homT (max 1 (Nat.log2 N)) p es σs =
      if L.mix (es.map (srExchRate N)) q - srExchRate N σs.sum < 0 then
        ((1 : Fin 2), es ++ [σs.sum], false) else ((0 : Fin 2), es ++ σs, sw) := by
  have hes : es.length = m := by simpa using (hlam _ hdom).1
  have hag := sr2ftmd_rates_agree N σs hes
  have M := sr2ftm_mix_eval hlam hdom hag q
  have hdf : (sr2ftmdG lamE q m L.nb).Df (sr2fthRates N es σs) := by
    refine ⟨M.1, sr2fte_sum_df _ _ fun e he => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 he; trivial
  have hev : (sr2ftmdG lamE q m L.nb).eval (sr2fthRates N es σs) =
      L.mix (es.map (srExchRate N)) q - srExchRate N σs.sum := by
    simp only [sr2ftmdG, Sr2fteE.eval, M.2, sr2ftmd_rates_sig N hes hσ]
  rw [sr2fr_route_eq, sr2fth_route_rates, sr2ftfxRT, sr2fte_test_eval _ _ hdf, hev]
  split_ifs
  · simp [Sr2fpDL.eval, sr2ftm_outs_eval _ hes hσ]
  · simp [Sr2fpDL.eval, sr2ftfx_outs_eval _ (show (es ++ σs).length = m + L.nb by simp [hes, hσ])]

/-! ## The fill node -/

/-- The tree of a fill node. -/
def sr2ftfxNTree (dom : List ℚ → Prop) (L : Sr2LaySpec) (D : Sr2ftfxD L) (m : ℕ) :
    Sr2SchedTree :=
  .step (sr2ftSpec dom L) 2 ![sr2ftmLNTree (sr2ftfxDom L D m dom) (sr2ftfxL L D m) (m + L.nb),
    .direct (sr2ftmDcl m (sr2ftSpec dom L) L 0)]

/-- Facts of a fill node. -/
structure Sr2ftfxFacts (dom : List ℚ → Prop) (L : Sr2LaySpec) (D : Sr2ftfxD L) (m : ℕ)
    (lamE : Fin L.nb → Sr2fteE) : Prop where
  hL : Sr2LaySpecOK (sr2ftSpec dom L) L
  setup : Sr2StepSetup (sr2ftSpec dom L) L
  lam : Sr2ftmLamE dom L m lamE
  conv : ∀ xs, dom xs → Sr2ftConvex (L.lam xs)
  bd : ∃ B : ℚ, ∀ xs, dom xs → ∀ x ∈ xs, x ≤ B
  F : ∀ j, sr2fsF (L.blk j).s ≤ 3
  grid : Sr2ftfxGrid L D
  pair : Sr2ftfxOK L D
  LN : Sr2ftmLN (sr2ftfxL L D m)
  FG : ∀ j, sr2fsF (D.bG j).s ≤ 3
  FM : ∀ j, sr2fsF (D.bM j).s ≤ 3
  FT : ∀ j, sr2fsF (D.bT j).s ≤ 3
  w : ∀ j, (D.bG j).w ≤ (L.blk j).w ∧ (D.bM j).w ≤ (L.blk j).w ∧ (D.bT j).w ≤ (L.blk j).w
  pop : ∀ p < L.np, ∀ j, (L.pop j p).y = D.src j ∧ (L.pop j p).t = D.tgt j ∧
    (L.pop j p).r = 0 ∧ (L.pop j p).D = 0
  /-- Requirement below the guard: paid by the fill layout. -/
  reqK : ∀ (N : ℕ) (es σs : List ℕ) (p : ℕ), dom (es.map (srExchRate N)) → p < L.np →
    σs.length = L.nb →
    srExchRate N σs.sum ≤ L.mix (es.map (srExchRate N)) (fun j => D.top j - (L.blk j).s.G) →
    ∃ α < L.na p, sr2ftmB L p α (es.map (srExchRate N)) + L.usig N p α σs ≤
      (sr2ftfxL L D m).mix (es.map (srExchRate N) ++ σs.map (srExchRate N))
        (fun i => ((sr2ftfxL L D m).blk i).d)
  /-- Requirement above the guard: at most the child's `G`. -/
  reqD : ∀ (N : ℕ) (es σs : List ℕ) (p : ℕ), dom (es.map (srExchRate N)) → p < L.np →
    σs.length = L.nb →
    L.mix (es.map (srExchRate N)) (fun j => D.top j - (L.blk j).s.G) < srExchRate N σs.sum →
    ∃ α < L.na p, sr2ftmB L p α (es.map (srExchRate N)) + L.usig N p α σs ≤
      (L.st (es.map (srExchRate N))).G + srExchRate N σs.sum

section
variable {dom : List ℚ → Prop} {L : Sr2LaySpec} {D : Sr2ftfxD L} {m : ℕ}
  {lamE : Fin L.nb → Sr2fteE}

theorem Sr2ftfxFacts.routeOK (H : Sr2ftfxFacts dom L D m lamE) :
    Sr2RouteOK (sr2ftSpec dom L) L (sr2ftmB L)
      ![sr2ftSpec (sr2ftfxDom L D m dom) (sr2ftfxL L D m), sr2ftmDcl m (sr2ftSpec dom L) L 0]
      (sr2frRoute (sr2ftfxRT lamE (fun j => D.top j - (L.blk j).s.G) m L.nb D.sw).homT) := by
  intro N es σs p hdom hp hσ hR hG
  have hes : es.length = m := by simpa using (H.lam _ hdom).1
  have hr := sr2ftfx_route_eq H.lam (fun j => D.top j - (L.blk j).s.G) D.sw (p := p) hdom hσ
  show Sr2ftmKidOK _ _ _ N es σs p _ _ _
  rw [hr]
  split_ifs with hlt
  · have hlt' : L.mix (es.map (srExchRate N)) (fun j => D.top j - (L.blk j).s.G) <
        srExchRate N σs.sum := by linarith
    obtain ⟨α, hα, hle⟩ := H.reqD N es σs p hdom hp hσ hlt'
    obtain ⟨pa, t, -, hI⟩ := H.setup _ hdom
    have hpp : Sr2ftmdSamePop L p 0 := fun j => by
      obtain ⟨a1, a2, a3, a4⟩ := H.pop p hp j
      obtain ⟨b1, b2, b3, b4⟩ := H.pop 0 (by omega) j
      exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm, a4.trans b4.symm⟩
    refine sr2ftmd_dcl_kid' hpp hes hdom (fun j => (H.pop 0 (by omega) j).2.2.1) ⟨pa, t, _, hI⟩
      hR hG hα (le_trans hle (le_of_eq ?_))
    simp [sr2stChild, Sr2Lists.child, sr2ftSpec]
  · have hle : srExchRate N σs.sum ≤
        L.mix (es.map (srExchRate N)) (fun j => D.top j - (L.blk j).s.G) := by linarith
    obtain ⟨α, hα, hreq⟩ := H.reqK N es σs p hdom hp hσ hle
    refine sr2ftfx_kid H.pair H.grid H.LN H.conv hes hσ hdom (H.pop p hp) hR H.w hle
      ⟨α, hα, ?_⟩
    rw [show (es ++ σs).map (srExchRate N) =
      es.map (srExchRate N) ++ σs.map (srExchRate N) by simp]
    exact hreq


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
# Shared-rows 2.8532298: fixed segments of the turn trees (`ModSr2FamTreeTFix`)

The segment kid `sr2fttSegSpec` of a turn family whose term is `fixed` (concise §7 "Fixed" and
"Grid rule") as an OK schedule tree: a fill node (`Sr2ftfxFacts`, ModSr2FamTreeTFixN) whose
grid at block `j` (state `s_j`, saving `d_j`, fixed word `fw_j`) is `G_j < mid_j < top_j` with the
three last products of the fixed log at `s_j.child k_j 0 g false`, dues `fee(G) + ε`,
`max(fee(mid), d + k) + ε`, `d + k + ε` (`sr2LSegmentLog .fixed`).

The requirement is met block by block (`sr2ftfx_blk_req`): block `j` is charged the tilted
alternative `u = tilt` when its fill mass `y_j` is below `a_j = λ_j (mid_j − G_j)` (then
`σ_j ≤ y_j`), and the horizontal alternative `u = 0` otherwise. Above `Σ λ (top − G)` the
horizontal alternatives are paid by the child's `G` (`top − d − k ≥ σ`).

* `Sr2ftfxH`: hypotheses of a fixed segment (certificate words and decidable numeric checks);
* `sr2ftfxTree`, `Sr2ftfxH.treeOK`: **a fixed segment is an OK tree**.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## Per-block requirement -/

/-- **Per-block requirement**: the fill weights of block `j` pay the tilted line below `a`
(with `σ ≤ y`) and the horizontal line above. -/
theorem sr2ftfx_blk_req {lam G mid top y σ d k chi t ε : ℚ} (hGm : G < mid) (hmt : mid < top)
    (hl : 0 ≤ lam) (hy0 : 0 ≤ y) (hye : y ≤ lam * (top - G))
    (hmin : min σ (lam * (mid - G)) ≤ y) (ht : 0 ≤ t) :
    (y < lam * (mid - G) →
      lam * (d + k - chi) + t * σ + lam * ε ≤
        (lam - sr2ftfxM0 lam G mid y) * (d + k + t * (G - G) - chi + ε) +
        (sr2ftfxM0 lam G mid y - sr2ftfxMT lam G mid top y) *
          (max (d + k + t * (mid - G) - chi) (d + k) + ε) +
        sr2ftfxMT lam G mid top y * (d + k + ε)) ∧
    (lam * (mid - G) ≤ y →
      lam * (d + k) + lam * ε ≤
        (lam - sr2ftfxM0 lam G mid y) * (d + k + t * (G - G) - chi + ε) +
        (sr2ftfxM0 lam G mid y - sr2ftfxMT lam G mid top y) *
          (max (d + k + t * (mid - G) - chi) (d + k) + ε) +
        sr2ftfxMT lam G mid top y * (d + k + ε)) := by
  have h1 : 0 < mid - G := by linarith
  have h2 : 0 < top - mid := by linarith
  have hM1 := le_max_left (d + k + t * (mid - G) - chi) (d + k)
  have hM2 := le_max_right (d + k + t * (mid - G) - chi) (d + k)
  set M := max (d + k + t * (mid - G) - chi) (d + k)
  have hb := sr2ftfx_blk_nonneg (top := top) (y := y) hGm hmt hl hy0 hye
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · have hσy : σ ≤ y := by
      rcases min_choice σ (lam * (mid - G)) with h | h
      · rw [h] at hmin; exact hmin
      · rw [h] at hmin; linarith
    have e0 : sr2ftfxM0 lam G mid y * (mid - G) = y := by
      unfold sr2ftfxM0; rw [min_eq_left hlt.le]; field_simp
    have eT : sr2ftfxMT lam G mid top y = 0 := by
      unfold sr2ftfxMT; rw [max_eq_left (by linarith)]; simp
    rw [eT] at hb ⊢
    have hq0 : 0 ≤ sr2ftfxM0 lam G mid y := by linarith [hb.2.1]
    nlinarith [mul_le_mul_of_nonneg_left hM1 hq0, mul_le_mul_of_nonneg_left hσy ht]
  · have e0 : sr2ftfxM0 lam G mid y = lam := by
      unfold sr2ftfxM0; rw [min_eq_right hge]; field_simp
    have hP := mul_le_mul_of_nonneg_left (add_le_add_right hM2 ε) hb.2.1
    rw [e0] at hP ⊢
    nlinarith [hP]

/-- Every per-block choice of two alternatives is a combination `α < 16`. -/
theorem sr2ftfx_sel_exists (c : Fin 4 → Bool) :
    ∃ α < 16, ∀ j : Fin 4, α / 2 ^ j.val % 2 = if c j then 1 else 0 := by
  revert c; decide

/-! ## The fixed segment -/

/-- A placeholder fixed word (never reached on fixed segment words). -/
def sr2ftfxFW0 : Sr2FixedWord :=
  { w := 0, k := 0, m := 0, f := 0, tilt := 0, mid := 0, top := 0, last := [] }

/-- The fixed word of a segment word. -/
def sr2ftfxFWof : Sr2SegWord → Sr2FixedWord
  | .fixed fw => fw
  | _ => sr2ftfxFW0

/-- A placeholder word. -/
def sr2ftfxW0 : Sr2Word := { k := 0, m := 0, f := 0, o := 0 }

section
variable (pw : ℚ × ℚ) (inner : Sr2Inner) (a0 a1 : Sr2TurnAnchor) (sg0 sg1 : Sr2fttSegT)
  (fw : Fin 4 → Sr2FixedWord)

/-- The saving of block `j` (the turn fee at its knot). -/
def sr2ftfxDd (j : Fin 4) : ℚ := sr2LTurnFee (sr2ftsgA a0 a1 j).base pw (sr2ftsgK sg0 sg1 j)

/-- The point block of block `j` at grid point `g` with due `b` and word index `i`. -/
def sr2ftfxPt (j : Fin 4) (g b : ℚ) (i : ℕ) : Sr2Block :=
  ⟨(sr2ftsgS a0 a1 sg0 sg1 j).child (fw j).k 0 g false, (fw j).w, (fw j).w, b,
    .visible ((sr2LFixedWords (fw j)).getD i sr2ftfxW0) none⟩

/-- The grid data of a fixed segment. -/
def sr2ftfxSD : Sr2ftfxD (sr2fttSegL pw inner a0 a1 sg0 sg1) where
  mid j := (fw j).mid
  top j := (fw j).top
  src j := (fw j).k
  tgt _ := 0
  sw := false
  bG j := sr2ftfxPt a0 a1 sg0 sg1 fw j (sr2ftsgS a0 a1 sg0 sg1 j).G
    (sr2LFixedFee (sr2ftsgS a0 a1 sg0 sg1 j) (sr2ftfxDd pw a0 a1 sg0 sg1 j) (fw j)
      (sr2ftsgS a0 a1 sg0 sg1 j).G + sr2Eps) 0
  bM j := sr2ftfxPt a0 a1 sg0 sg1 fw j (fw j).mid
    (max (sr2LFixedFee (sr2ftsgS a0 a1 sg0 sg1 j) (sr2ftfxDd pw a0 a1 sg0 sg1 j) (fw j) (fw j).mid)
      (sr2ftfxDd pw a0 a1 sg0 sg1 j + (fw j).k) + sr2Eps) 1
  bT j := sr2ftfxPt a0 a1 sg0 sg1 fw j (fw j).top
    (sr2ftfxDd pw a0 a1 sg0 sg1 j + (fw j).k + sr2Eps) 2

/-- The tree of a fixed segment. -/
def sr2ftfxTree : Sr2SchedTree :=
  sr2ftfxNTree (sr2fttSegDom a0 a1 sg0 sg1) (sr2fttSegL pw inner a0 a1 sg0 sg1)
    (sr2ftfxSD pw inner a0 a1 sg0 sg1 fw) 2


end

/-- Hypotheses of a fixed segment: its words and decidable numeric checks. -/
structure Sr2ftfxH (pw : ℚ × ℚ) (inner : Sr2Inner) (a0 a1 : Sr2TurnAnchor)
    (sg0 sg1 : Sr2fttSegT) (fw : Fin 4 → Sr2FixedWord) : Prop where
  seg : Sr2fttSegH pw inner a0 a1 sg0 sg1
  term : sg0.2.2.1.term = .fixed
  words : ∀ j, sr2ftsgW sg0 sg1 j = .fixed (fw j)
  cross : ∀ j, ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G +
      sr2stCrossCap ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j) + sr2LSlack ≤
        ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.A
  F : ∀ j, sr2fsF ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s ≤ 3
  crossG : ∀ j, ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).bG j).s.G +
      sr2stCrossCap ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).bG j) + sr2LSlack ≤
        ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).bG j).s.A
  crossM : ∀ j, ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).bM j).s.G +
      sr2stCrossCap ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).bM j) + sr2LSlack ≤
        ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).bM j).s.A
  crossT : ∀ j, ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).bT j).s.G +
      sr2stCrossCap ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).bT j) + sr2LSlack ≤
        ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).bT j).s.A
  FG : ∀ j, sr2fsF ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).bG j).s ≤ 3
  FM : ∀ j, sr2fsF ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).bM j).s ≤ 3
  FT : ∀ j, sr2fsF ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).bT j).s ≤ 3

section
variable {pw : ℚ × ℚ} {inner : Sr2Inner} {a0 a1 : Sr2TurnAnchor} {sg0 sg1 : Sr2fttSegT}
  {fw : Fin 4 → Sr2FixedWord}

theorem Sr2ftfxH.blk (H : Sr2ftfxH pw inner a0 a1 sg0 sg1 fw) (j : Fin 4) :
    (sr2fttSegL pw inner a0 a1 sg0 sg1).blk j =
      ⟨sr2ftsgS a0 a1 sg0 sg1 j, (sr2ftsgA a0 a1 j).w, (fw j).w,
        sr2ftfxDd pw a0 a1 sg0 sg1 j, .fixed (fw j)⟩ := by
  rw [sr2ftsg_blk, H.words j]; rfl

theorem Sr2ftfxH.log (H : Sr2ftfxH pw inner a0 a1 sg0 sg1 fw) (j : Fin 4) :
    Sr2fthSub (sr2LSegmentLog (sr2ftsgS a0 a1 sg0 sg1 j) (sr2ftsgA a0 a1 j).w
      (sr2ftfxDd pw a0 a1 sg0 sg1 j) .fixed (.fixed (fw j)) inner) := by
  have h := H.seg.logs j
  rw [H.term, H.words j] at h
  exact h

theorem Sr2ftfxH.ok (H : Sr2ftfxH pw inner a0 a1 sg0 sg1 fw) (j : Fin 4) :
    Sr2FixedOK sr2LSlack sr2LBillCap (sr2ftsgS a0 a1 sg0 sg1 j) (sr2ftsgA a0 a1 j).w
      (sr2ftfxDd pw a0 a1 sg0 sg1 j) (fw j) :=
  sr2LS_fixed_sound sr2LSlack_pos (H.log j).ok

/-- The three point logs are certificate pieces. -/
theorem Sr2ftfxH.pts (H : Sr2ftfxH pw inner a0 a1 sg0 sg1 fw) (j : Fin 4) :
    Sr2fthSub (sr2stBlockLog ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).bG j)) ∧
    Sr2fthSub (sr2stBlockLog ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).bM j)) ∧
    Sr2fthSub (sr2stBlockLog ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).bT j)) := by
  obtain ⟨w0, w1, w2, hw, -⟩ := (H.ok j).words
  have hl := H.log j
  simp only [sr2LSegmentLog, hw, sr2LPointsLog, List.zip, List.zipWith, List.append_nil] at hl
  refine ⟨Sr2fthSub.trans ?_ hl, Sr2fthSub.trans ?_ hl, Sr2fthSub.trans ?_ hl⟩ <;>
    simp only [sr2stBlockLog, sr2ftfxSD, sr2ftfxPt, hw, List.getD_cons_zero,
      List.getD_cons_succ] <;> sr2fth_infix

theorem sr2ftfx_eps : sr2Eps = sr2LSlack := rfl

theorem sr2ftfx_fill_at' {dom : List ℚ → Prop} {L : Sr2LaySpec} {D : Sr2ftfxD L} {m : ℕ}
    (hg : Sr2ftfxGrid L D) (hc : ∀ xs, dom xs → Sr2ftConvex (L.lam xs)) {xs σl : List ℚ}
    (hm : xs.length = m) (hy : sr2ftfxDom L D m dom (xs ++ σl)) :
    ∀ j, 0 ≤ sr2ftfxYs L D m (xs ++ σl) j ∧ sr2ftfxYs L D m (xs ++ σl) j ≤ sr2ftfxE L D xs j ∧
      min (σl.getD j 0) (sr2ftfxA L D xs j) ≤ sr2ftfxYs L D m (xs ++ σl) j := by
  obtain ⟨xs', σl', e, hm', -, h, -, -⟩ := sr2ftfx_fill_at hg hc hy
  have h1 : xs' = xs := by
    have := congrArg (List.take m) e
    rw [sr2ftfx_take hm, sr2ftfx_take hm'] at this
    exact this.symm
  rw [h1] at e
  have h2 : σl' = σl := (List.append_cancel_left e).symm
  rw [h1, h2] at h
  exact h

theorem sr2ftfx_kdom {dom : List ℚ → Prop} {L : Sr2LaySpec} {D : Sr2ftfxD L} {m N : ℕ}
    {es σs : List ℕ} (hm : (es.map (srExchRate N)).length = m) (hσ : σs.length = L.nb)
    (hx : dom (es.map (srExchRate N)))
    (hs : srExchRate N σs.sum ≤ L.mix (es.map (srExchRate N)) fun j => D.top j - (L.blk j).s.G) :
    sr2ftfxDom L D m dom (es.map (srExchRate N) ++ σs.map (srExchRate N)) :=
  ⟨_, _, rfl, hm, by simp [hσ], hx, fun j => by
    rw [sr2ftfx_getD_map]; exact sr2ftm_exch_nonneg _ _, by rw [sr2ftfx_sig_sum N hσ]; exact hs⟩

theorem Sr2ftfxH.pop0 (H : Sr2ftfxH pw inner a0 a1 sg0 sg1 fw) (j : Fin 4) :
    (sr2fttSegL pw inner a0 a1 sg0 sg1).pop j 0 =
      ⟨(fw j).k, 0, 0, 0, [⟨(fw j).tilt, srChi (fw j).m (fw j).f (fw j).tilt - (fw j).k⟩,
        ⟨0, -(fw j).k⟩]⟩ := by
  unfold Sr2LaySpec.pop; rw [H.blk j]; rfl

theorem Sr2ftfxH.alt0 (H : Sr2ftfxH pw inner a0 a1 sg0 sg1 fw) (α : ℕ) (j : Fin 4) :
    (sr2fttSegL pw inner a0 a1 sg0 sg1).alt j 0 α =
      if α / 2 ^ j.val % 2 = 0 then
        ⟨(fw j).tilt, srChi (fw j).m (fw j).f (fw j).tilt - (fw j).k⟩ else ⟨0, -(fw j).k⟩ := by
  unfold Sr2LaySpec.alt
  rw [H.pop0 j]
  simp only [H.term, sr2fttNAlt]
  have : α / 2 ^ j.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
  interval_cases h : α / 2 ^ j.val % 2 <;> rfl

theorem Sr2ftfxH.sG (H : Sr2ftfxH pw inner a0 a1 sg0 sg1 fw) (j : Fin 4) :
    ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s = sr2ftsgS a0 a1 sg0 sg1 j := by
  rw [H.blk j]

theorem Sr2ftfxH.dd (H : Sr2ftfxH pw inner a0 a1 sg0 sg1 fw) (j : Fin 4) :
    ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).d = sr2ftfxDd pw a0 a1 sg0 sg1 j := by
  rw [H.blk j]

theorem Sr2ftfxH.grid (H : Sr2ftfxH pw inner a0 a1 sg0 sg1 fw) :
    Sr2ftfxGrid (sr2fttSegL pw inner a0 a1 sg0 sg1) (sr2ftfxSD pw inner a0 a1 sg0 sg1 fw) :=
  fun j => by
    have := (H.ok j).grid
    rw [H.sG j]; exact ⟨this.2.2.1, this.2.2.2.1⟩

/-- Requirement below the guard. -/
theorem Sr2ftfxH.reqK (H : Sr2ftfxH pw inner a0 a1 sg0 sg1 fw) (N : ℕ) (es σs : List ℕ)
    (hx : sr2fttSegDom a0 a1 sg0 sg1 (es.map (srExchRate N))) (hσl : σs.length = 4)
    (hs : srExchRate N σs.sum ≤ (sr2fttSegL pw inner a0 a1 sg0 sg1).mix (es.map (srExchRate N))
      (fun j => (sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).top j -
        ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G)) :
    ∃ α < 16, sr2ftmB (sr2fttSegL pw inner a0 a1 sg0 sg1) 0 α (es.map (srExchRate N)) +
        (sr2fttSegL pw inner a0 a1 sg0 sg1).usig N 0 α σs ≤
      (sr2ftfxL (sr2fttSegL pw inner a0 a1 sg0 sg1) (sr2ftfxSD pw inner a0 a1 sg0 sg1 fw) 2).mix
        (es.map (srExchRate N) ++ σs.map (srExchRate N))
        (fun i => ((sr2ftfxL (sr2fttSegL pw inner a0 a1 sg0 sg1)
          (sr2ftfxSD pw inner a0 a1 sg0 sg1 fw) 2).blk i).d) := by
  have hm : (es.map (srExchRate N)).length = 2 := (sr2ftsg_lamE H.seg _ hx).1
  have hK := sr2ftfx_kdom (D := sr2ftfxSD pw inner a0 a1 sg0 sg1 fw) hm hσl hx hs
  have hc := sr2ftt_segL_convex (pw := pw) (inner := inner) H.seg _ hx
  have F := sr2ftfx_fill_at' H.grid (sr2ftt_segL_convex H.seg) hm hK
  obtain ⟨α, hα, hsel⟩ := sr2ftfx_sel_exists fun j =>
    decide (sr2ftfxA (sr2fttSegL pw inner a0 a1 sg0 sg1) (sr2ftfxSD pw inner a0 a1 sg0 sg1 fw)
      (es.map (srExchRate N)) j ≤
      sr2ftfxYs (sr2fttSegL pw inner a0 a1 sg0 sg1) (sr2ftfxSD pw inner a0 a1 sg0 sg1 fw) 2
        (es.map (srExchRate N) ++ σs.map (srExchRate N)) j)
  refine ⟨α, hα, ?_⟩
  have key : ∀ j : Fin 4,
      (sr2fttSegL pw inner a0 a1 sg0 sg1).lam (es.map (srExchRate N)) j *
          (((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).d -
            ((sr2fttSegL pw inner a0 a1 sg0 sg1).alt j 0 α).gain) +
        ((sr2fttSegL pw inner a0 a1 sg0 sg1).alt j 0 α).u * srExchRate N (σs.getD j 0) +
        (sr2fttSegL pw inner a0 a1 sg0 sg1).lam (es.map (srExchRate N)) j * sr2Eps ≤
      ((sr2fttSegL pw inner a0 a1 sg0 sg1).lam (es.map (srExchRate N)) j -
          sr2ftfxM0 ((sr2fttSegL pw inner a0 a1 sg0 sg1).lam (es.map (srExchRate N)) j)
            ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G
            ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).mid j)
            (sr2ftfxYs (sr2fttSegL pw inner a0 a1 sg0 sg1) (sr2ftfxSD pw inner a0 a1 sg0 sg1 fw) 2
              (es.map (srExchRate N) ++ σs.map (srExchRate N)) j)) *
          ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).bG j).d +
        (sr2ftfxM0 ((sr2fttSegL pw inner a0 a1 sg0 sg1).lam (es.map (srExchRate N)) j)
            ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G
            ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).mid j)
            (sr2ftfxYs (sr2fttSegL pw inner a0 a1 sg0 sg1) (sr2ftfxSD pw inner a0 a1 sg0 sg1 fw) 2
              (es.map (srExchRate N) ++ σs.map (srExchRate N)) j) -
          sr2ftfxMT ((sr2fttSegL pw inner a0 a1 sg0 sg1).lam (es.map (srExchRate N)) j)
            ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G
            ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).mid j) ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).top j)
            (sr2ftfxYs (sr2fttSegL pw inner a0 a1 sg0 sg1) (sr2ftfxSD pw inner a0 a1 sg0 sg1 fw) 2
              (es.map (srExchRate N) ++ σs.map (srExchRate N)) j)) *
          ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).bM j).d +
        sr2ftfxMT ((sr2fttSegL pw inner a0 a1 sg0 sg1).lam (es.map (srExchRate N)) j)
            ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G
            ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).mid j) ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).top j)
            (sr2ftfxYs (sr2fttSegL pw inner a0 a1 sg0 sg1) (sr2ftfxSD pw inner a0 a1 sg0 sg1 fw) 2
              (es.map (srExchRate N) ++ σs.map (srExchRate N)) j) *
          ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).bT j).d := by
    intro j
    obtain ⟨hy0, hye, hmin⟩ := F j
    have hgr := (H.ok j).grid
    have hl := hc.nonneg j
    rw [← sr2ftfx_getD_map] at *
    have hsj := hsel j
    rw [H.alt0 α j, H.dd j]
    unfold sr2ftfxA sr2ftfxE at *
    rw [H.sG j] at *
    generalize sr2ftfxYs (sr2fttSegL pw inner a0 a1 sg0 sg1) (sr2ftfxSD pw inner a0 a1 sg0 sg1 fw) 2
      (es.map (srExchRate N) ++ σs.map (srExchRate N)) j = y at *
    have R := sr2ftfx_blk_req (σ := (σs.map (srExchRate N)).getD j 0)
      (d := sr2ftfxDd pw a0 a1 sg0 sg1 j) (k := (fw j).k)
      (chi := srChi (fw j).m (fw j).f (fw j).tilt) (ε := sr2Eps) hgr.2.2.1 hgr.2.2.2.1 hl hy0 hye
      hmin hgr.1.le
    by_cases hc' : (sr2fttSegL pw inner a0 a1 sg0 sg1).lam (es.map (srExchRate N)) j *
        ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).mid j - (sr2ftsgS a0 a1 sg0 sg1 j).G) ≤ y
    · rw [decide_eq_true hc'] at hsj
      simp only [hsj, ite_true, one_ne_zero, ite_false]
      refine (le_of_eq (by ring)).trans (R.2 hc')
    · rw [decide_eq_false hc'] at hsj
      simp only [hsj, Bool.false_eq_true, ite_false, ite_true]
      exact (le_of_eq (by ring)).trans (R.1 (lt_of_not_ge hc'))
  rw [show (fun i => ((sr2ftfxL (sr2fttSegL pw inner a0 a1 sg0 sg1)
      (sr2ftfxSD pw inner a0 a1 sg0 sg1 fw) 2).blk i).d) = _ from
    sr2ftfx_app3_map Sr2Block.d _ _ _, sr2ftfx_mix, sr2ftfx_take hm]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => key j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hε := sr2ft_mix_const hc sr2Eps
  unfold sr2ftmB Sr2LaySpec.usig Sr2LaySpec.mix
  rw [sr2ftfx_eps] at hsum hε
  have := sr2LSlack_pos
  show _ ≤ ∑ j : Fin 4, _
  linarith

/-- Requirement above the guard: all horizontal (`α = 15`). -/
theorem Sr2ftfxH.reqD (H : Sr2ftfxH pw inner a0 a1 sg0 sg1 fw) (N : ℕ) (es σs : List ℕ)
    (hx : sr2fttSegDom a0 a1 sg0 sg1 (es.map (srExchRate N)))
    (hs : (sr2fttSegL pw inner a0 a1 sg0 sg1).mix (es.map (srExchRate N))
      (fun j => (sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).top j -
        ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G) < srExchRate N σs.sum) :
    sr2ftmB (sr2fttSegL pw inner a0 a1 sg0 sg1) 0 15 (es.map (srExchRate N)) +
        (sr2fttSegL pw inner a0 a1 sg0 sg1).usig N 0 15 σs ≤
      ((sr2fttSegL pw inner a0 a1 sg0 sg1).st (es.map (srExchRate N))).G +
        srExchRate N σs.sum := by
  have hc := sr2ftt_segL_convex (pw := pw) (inner := inner) H.seg _ hx
  have h15 : ∀ j : Fin 4, 15 / 2 ^ j.val % 2 = 1 := by decide
  have hu : ∀ j : Fin 4, ((sr2fttSegL pw inner a0 a1 sg0 sg1).alt j 0 15).u = 0 := fun j => by
    rw [H.alt0, h15]; rfl
  have key : ∀ j : Fin 4,
      (sr2fttSegL pw inner a0 a1 sg0 sg1).lam (es.map (srExchRate N)) j *
          (((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).d -
            ((sr2fttSegL pw inner a0 a1 sg0 sg1).alt j 0 15).gain) +
        (sr2fttSegL pw inner a0 a1 sg0 sg1).lam (es.map (srExchRate N)) j * sr2LSlack ≤
      (sr2fttSegL pw inner a0 a1 sg0 sg1).lam (es.map (srExchRate N)) j *
          ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).top j -
            ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G) +
        (sr2fttSegL pw inner a0 a1 sg0 sg1).lam (es.map (srExchRate N)) j *
          ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G := by
    intro j
    rw [H.alt0, h15, H.dd j]
    simp only [one_ne_zero, ite_false]
    have ht := (H.ok j).top_gt
    have hl := hc.nonneg j
    have : ((sr2ftfxSD pw inner a0 a1 sg0 sg1 fw).top j) = (fw j).top := rfl
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left ht hl]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => key j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hε := sr2ft_mix_const hc sr2LSlack
  have hz : (sr2fttSegL pw inner a0 a1 sg0 sg1).usig N 0 15 σs = 0 := by
    simp only [Sr2LaySpec.usig, hu, zero_mul, Finset.sum_const_zero]
  rw [hz]
  unfold sr2ftmB
  have := sr2LSlack_pos
  simp only [Sr2LaySpec.mix] at hs ⊢
  show _ ≤ ∑ j : Fin 4, (sr2fttSegL pw inner a0 a1 sg0 sg1).lam (es.map (srExchRate N)) j *
    ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G + _
  linarith

/-- **The fixed segment node is a fill node.** -/
theorem Sr2ftfxH.facts (H : Sr2ftfxH pw inner a0 a1 sg0 sg1 fw) (hcap : Sr2CapBridgeOK) :
    Sr2ftfxFacts (sr2fttSegDom a0 a1 sg0 sg1) (sr2fttSegL pw inner a0 a1 sg0 sg1)
      (sr2ftfxSD pw inner a0 a1 sg0 sg1 fw) 2 (sr2ftsgLamE a0 a1 sg0 sg1) := by
  have hG : ∀ j, ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s = sr2ftsgS a0 a1 sg0 sg1 j :=
    fun j => by rw [H.blk j]
  have hgrid : Sr2ftfxGrid (sr2fttSegL pw inner a0 a1 sg0 sg1)
      (sr2ftfxSD pw inner a0 a1 sg0 sg1 fw) := fun j => by
    have := (H.ok j).grid
    rw [hG j]; exact ⟨this.2.2.1, this.2.2.2.1⟩
  have hnp : (sr2fttSegL pw inner a0 a1 sg0 sg1).np = 1 := by simp [H.term, sr2fttNp]
  have hna : ∀ p, (sr2fttSegL pw inner a0 a1 sg0 sg1).na p = 16 := fun p => by
    simp [H.term, sr2fttNAlt]
  have hpop : ∀ j, (sr2fttSegL pw inner a0 a1 sg0 sg1).pop j 0 =
      ⟨(fw j).k, 0, 0, 0, [⟨(fw j).tilt, srChi (fw j).m (fw j).f (fw j).tilt - (fw j).k⟩,
        ⟨0, -(fw j).k⟩]⟩ := fun j => by
    unfold Sr2LaySpec.pop; rw [H.blk j]; rfl
  refine
    { hL := sr2ftt_segL_ok hcap H.seg H.cross
      setup := sr2ftt_segL_setup H.seg
      lam := sr2ftsg_lamE H.seg
      conv := sr2ftt_segL_convex H.seg
      bd := sr2ftsg_domBd H.seg
      F := H.F
      grid := hgrid
      pair := ⟨fun j => by rw [hG j]; rfl, fun j => by rw [hG j]; rfl, fun j => by rw [hG j]; rfl⟩
      LN := ?_
      FG := H.FG
      FM := H.FM
      FT := H.FT
      w := fun j => by rw [H.blk j]; exact ⟨le_rfl, le_rfl, le_rfl⟩
      pop := fun p hp j => by
        rw [hnp] at hp
        obtain rfl : p = 0 := by omega
        rw [hpop j]
        exact ⟨rfl, rfl, rfl, rfl⟩
      reqK := ?_
      reqD := ?_ }
  · -- the fill layout is a layout of visible last products
    refine ⟨show 0 < 4 + 4 + 4 by norm_num, rfl, rfl, fun _ => rfl, fun _ => rfl, fun i => ?_,
      fun i => ?_, fun i => ?_⟩
    · refine Fin.addCases (fun k => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) k
        · simp only [Fin.append_left]; exact ⟨_, rfl⟩
        · simp only [Fin.append_left, Fin.append_right]; exact ⟨_, rfl⟩
      · simp only [Fin.append_right]; exact ⟨_, rfl⟩
    · refine Fin.addCases (fun k => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) k
        · simp only [Fin.append_left]; exact (H.pts j).1
        · simp only [Fin.append_left, Fin.append_right]; exact (H.pts j).2.1
      · simp only [Fin.append_right]; exact (H.pts j).2.2
    · refine Fin.addCases (fun k => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) k
        · simp only [Fin.append_left]; exact H.crossG j
        · simp only [Fin.append_left, Fin.append_right]; exact H.crossM j
      · simp only [Fin.append_right]; exact H.crossT j
  · -- below the guard: the fill layout pays block by block
    intro N es σs p hx hp hσl hs
    rw [hnp] at hp
    obtain rfl : p = 0 := by omega
    obtain ⟨α, hα, h⟩ := H.reqK N es σs hx hσl hs
    exact ⟨α, by rw [hna]; exact hα, h⟩
  · -- above the guard: horizontal alternatives, paid by the child's `G`
    intro N es σs p hx hp hσl hs
    rw [hnp] at hp
    obtain rfl : p = 0 := by omega
    exact ⟨15, by rw [hna]; norm_num, H.reqD N es σs hx hs⟩


end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: the tree of turn family 1 (`ModSr2FamTreeTFam1`)

Family 1 (`f = 0`, modes `[swap masked, swap visible, swap fixed]`) has an OK schedule tree, from
the generic root theorem `sr2ftr_famTreeOK` (ModSr2FamTreeTRoot): segment 0 a masked middle node
(`Sr2ftsgMH.treeOK`), segment 1 a visible middle node (`Sr2ftvsH.treeOK`), segment 2 a fixed
segment tree (given as a hypothesis in `sr2ftf1_of_fix`). Numeric facts by `decide +kernel`.
-/

namespace APSPResearch.Modular.SharedRows

def sr2ftf1Pw : ℚ × ℚ := ((179003 / 250000), (58631 / 125000))
def sr2ftf1Br : List Sr2Mode := [⟨true, .masked⟩, ⟨true, .visible⟩, ⟨true, .fixed⟩]
def sr2ftf1Inner : Sr2Inner :=
  { prime := 17, slope := (248937 / 500000), powers := ((98841 / 125000), (248937 / 500000)) }

theorem sr2ftf1_kind : (srCert2Fam 0).kind =
    .turn sr2ftf1Pw sr2ftf1Br sr2ftf1Inner srCert2Fam1A0 srCert2Fam1A1 := rfl

/-- Segment `j` of an anchor of family 1. -/
abbrev sr2ftf1Sg (a : Sr2TurnAnchor) (j : ℕ) : Sr2fttSegT := sr2fttSg a sr2ftf1Br j

/-- The masked words of segment 0. -/
def sr2ftf1MW (j : Fin 4) : Sr2MaskedWord :=
  sr2ftsgMWof (sr2ftsgW (sr2ftf1Sg srCert2Fam1A0 0) (sr2ftf1Sg srCert2Fam1A1 0) j)

/-- The visible words of segment 1. -/
def sr2ftf1VW (j : Fin 4) : Sr2ftvsW :=
  sr2ftvsWof (sr2ftsgW (sr2ftf1Sg srCert2Fam1A0 1) (sr2ftf1Sg srCert2Fam1A1 1) j)






/-- The fixed words of segment 2. -/
def sr2ftf1FW (j : Fin 4) : Sr2FixedWord :=
  sr2ftfxFWof (sr2ftsgW (sr2ftf1Sg srCert2Fam1A0 2) (sr2ftf1Sg srCert2Fam1A1 2) j)



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: the tree of turn family 2 (`ModSr2FamTreeTFam2`)

Family 2 (`f = 1`, modes `[swap masked, swap visible, swap fixed]`) has an OK schedule tree, from
the generic root theorem `sr2ftr_famTreeOK` (ModSr2FamTreeTRoot): segment 0 a masked middle node
(`Sr2ftsgMH.treeOK`), segment 1 a visible middle node (`Sr2ftvsH.treeOK`), segment 2 a fixed
segment tree (given as a hypothesis in `sr2ftf2_of_fix`). Numeric facts by `decide +kernel`.
-/

namespace APSPResearch.Modular.SharedRows

def sr2ftf2Pw : ℚ × ℚ := ((336337 / 500000), (469499 / 1000000))
def sr2ftf2Br : List Sr2Mode := [⟨true, .masked⟩, ⟨true, .visible⟩, ⟨true, .fixed⟩]
def sr2ftf2Inner : Sr2Inner :=
  { prime := 17, slope := (497563 / 1000000), powers := ((40367 / 50000), (497563 / 1000000)) }

theorem sr2ftf2_kind : (srCert2Fam 1).kind =
    .turn sr2ftf2Pw sr2ftf2Br sr2ftf2Inner srCert2Fam2A0 srCert2Fam2A1 := rfl

/-- Segment `j` of an anchor of family 2. -/
abbrev sr2ftf2Sg (a : Sr2TurnAnchor) (j : ℕ) : Sr2fttSegT := sr2fttSg a sr2ftf2Br j

/-- The masked words of segment 0. -/
def sr2ftf2MW (j : Fin 4) : Sr2MaskedWord :=
  sr2ftsgMWof (sr2ftsgW (sr2ftf2Sg srCert2Fam2A0 0) (sr2ftf2Sg srCert2Fam2A1 0) j)

/-- The visible words of segment 1. -/
def sr2ftf2VW (j : Fin 4) : Sr2ftvsW :=
  sr2ftvsWof (sr2ftsgW (sr2ftf2Sg srCert2Fam2A0 1) (sr2ftf2Sg srCert2Fam2A1 1) j)






/-- The fixed words of segment 2. -/
def sr2ftf2FW (j : Fin 4) : Sr2FixedWord :=
  sr2ftfxFWof (sr2ftsgW (sr2ftf2Sg srCert2Fam2A0 2) (sr2ftf2Sg srCert2Fam2A1 2) j)



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: the tree of turn family 3 (`ModSr2FamTreeTFam3`)

Family 3 (`f = 2`, modes `[same masked, swap masked, swap visible, swap fixed]`) has an OK
schedule tree, from the generic root theorem `sr2ftr_famTreeOK` (ModSr2FamTreeTRoot): segments
0, 1 masked middle nodes (`Sr2ftsgMH.treeOK`), segment 2 a visible middle node
(`Sr2ftvsH.treeOK`), segment 3 a fixed segment tree (given as a hypothesis in `sr2ftf3_of_fix`). Numeric facts by `decide +kernel`.
-/

namespace APSPResearch.Modular.SharedRows

def sr2ftf3Pw : ℚ × ℚ := ((111 / 200), (298 / 625))
def sr2ftf3Br : List Sr2Mode := [⟨false, .masked⟩, ⟨true, .masked⟩, ⟨true, .visible⟩, ⟨true, .fixed⟩]
def sr2ftf3Inner : Sr2Inner :=
  { prime := 17, slope := (1 / 2), powers := ((1 / 2), (1 / 2)) }

theorem sr2ftf3_kind : (srCert2Fam 2).kind =
    .turn sr2ftf3Pw sr2ftf3Br sr2ftf3Inner srCert2Fam3A0 srCert2Fam3A1 := rfl

/-- Segment `j` of an anchor of family 3. -/
abbrev sr2ftf3Sg (a : Sr2TurnAnchor) (j : ℕ) : Sr2fttSegT := sr2fttSg a sr2ftf3Br j

/-- The masked words of segment `i`. -/
def sr2ftf3MW (i : ℕ) (j : Fin 4) : Sr2MaskedWord :=
  sr2ftsgMWof (sr2ftsgW (sr2ftf3Sg srCert2Fam3A0 i) (sr2ftf3Sg srCert2Fam3A1 i) j)

/-- The visible words of segment 2. -/
def sr2ftf3VW (j : Fin 4) : Sr2ftvsW :=
  sr2ftvsWof (sr2ftsgW (sr2ftf3Sg srCert2Fam3A0 2) (sr2ftf3Sg srCert2Fam3A1 2) j)







/-- The fixed words of segment 3. -/
def sr2ftf3FW (j : Fin 4) : Sr2FixedWord :=
  sr2ftfxFWof (sr2ftsgW (sr2ftf3Sg srCert2Fam3A0 3) (sr2ftf3Sg srCert2Fam3A1 3) j)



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
# Hub redesign, root moment: the tuple-to-class link (`ModSr2Hub2RootMomCls`)

Prefix `sr2h2mc`. Piece-independent. For the affine labelling `sr2lagLab φ π v₀ j₀` at a digit
vector with piece B's hypotheses, any per-tuple charge of the shape
`g τ ≤ (A·2^{-σ(τ)} + B·mass τ) · 2^{-⌊Σ u_g σ_g⌋}` (with `mass τ` the installed mass of the
tuple's edges) sums over a population to at most `(A + B·max 1 μ_tot/(labS·labT)) · T_p φ`,
`T_p = sr2lattCls u (sr2lattW lay inst π) p`. This is the counting core of `sr2latl_link`
without the step-level child state.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Link

variable {lay : Sr2lakLay} {M : ℕ} (φ : Sr2lakDig lay) {numR numI numJ w nP : ℕ}
  (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
  (v₀ : Fin numR) (j₀ : Fin numJ)

/-- Installed mass of the edges of tuple `τ`. -/
def sr2h2mcMass (lay : Sr2lakLay) (M : ℕ) (φ : Sr2lakDig lay) (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (v₀ : Fin numR) (j₀ : Fin numJ) (τ : ℕ) : ℕ :=
  ∑ x ∈ (sr2lcEdges inst π (sr2latlFr lay M φ π)).filter
      (fun x => (sr2lagLab φ π v₀ j₀).etup x = τ), (inst.L x.1 x.2.1).card

/-- **The class link.** -/
theorem sr2h2mc_link (rd : Sr2lcRd numI w) (H : Sr2lalHyp lay φ (sr2lagEnt lay M φ) lay.t numR π)
    (hdec : ∀ j₁ j₂ : Fin numJ, π j₁ = π j₂ → j₁.val / nP = j₂.val / nP → j₁ = j₂)
    (p : ℕ) (u : ℕ → ℚ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (g : ℕ → ℝ)
    (hg : ∀ τ < (sr2lagLab φ π v₀ j₀).nT, (sr2lagLab φ π v₀ j₀).pop τ = p →
      g τ ≤ (A * (2 : ℝ)⁻¹ ^ sr2lagSig φ (sr2lagTbAt φ τ) +
        B * (sr2h2mcMass lay M φ inst π v₀ j₀ τ : ℝ)) *
          ((sr2lattF u φ (sr2lagTbAt φ τ) : ℚ) : ℝ)) :
    ∑ τ ∈ range (sr2lagLab φ π v₀ j₀).nT,
        (if (sr2lagLab φ π v₀ j₀).pop τ = p then g τ else 0) ≤
      (A + B * ((max 1 (sr2lattMuTot inst) : ℕ) : ℝ) / ((lay.labS * lay.labT : ℕ) : ℝ)) *
        ((sr2lattCls u (sr2lattW lay inst π) p φ : ℚ) : ℝ) := by
  obtain ⟨hlab, hrp⟩ := sr2lal_labOK φ inst π v₀ j₀ H hdec
  set lab := sr2lagLab φ π v₀ j₀ with hlabdef
  set Fq : Sr2lagTb → ℝ := fun τb => ((sr2lattF u φ τb : ℚ) : ℝ) with hFq
  have hF0 : ∀ τb, 0 ≤ Fq τb := fun τb => by
    simp only [hFq]; exact_mod_cast (sr2lattF_pos u φ τb).le
  -- 1. per tuple
  have h1 : ∀ τ ∈ range lab.nT, (if lab.pop τ = p then g τ else 0) ≤
      A * ((2 : ℝ)⁻¹ ^ sr2lagSig φ (sr2lagTbAt φ τ) *
          (if sr2lattPop (sr2lagTbAt φ τ) = p then Fq (sr2lagTbAt φ τ) else 0)) +
        B * (if lab.pop τ = p then
          ((sr2lvtTup inst π (sr2latlFr lay M φ π) rd sr2lcξ0 lab τ).lMass : ℝ) *
            Fq (sr2lagTbAt φ τ) else 0) := by
    intro τ hτ
    by_cases hp : lab.pop τ = p
    · have hp' : sr2lattPop (sr2lagTbAt φ τ) = p := hp
      rw [if_pos hp, if_pos hp', if_pos hp]
      have hm : ((sr2lvtTup inst π (sr2latlFr lay M φ π) rd sr2lcξ0 lab τ).lMass : ℝ) =
          (sr2h2mcMass lay M φ inst π v₀ j₀ τ : ℝ) := by
        rw [sr2lvkdt_lMass inst π _ rd sr2lcξ0 lab hlab hrp τ]; rfl
      rw [hm]
      refine (hg τ (mem_range.1 hτ) hp).trans (le_of_eq ?_)
      simp only [hFq]; ring
    · rw [if_neg hp, if_neg (show ¬ sr2lattPop (sr2lagTbAt φ τ) = p from hp), if_neg hp]
      simp
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  -- 2. the two class sums
  have hS1 : ∑ τ ∈ range lab.nT, (2 : ℝ)⁻¹ ^ sr2lagSig φ (sr2lagTbAt φ τ) *
      (if sr2lattPop (sr2lagTbAt φ τ) = p then Fq (sr2lagTbAt φ τ) else 0) =
      ∑ c ∈ range (sr2lagNTb lay), (if sr2lattIn lay p c then Fq (sr2lagTbOf lay c) else 0) := by
    have := sr2latt_tups_sum_pow φ (fun τb => if sr2lattPop τb = p then Fq τb else 0)
    rw [show lab.nT = (sr2lagTups φ).length from rfl, this]
    refine sum_congr rfl fun c _ => ?_
    unfold sr2lattIn
    by_cases h1 : sr2lagTbOK (sr2lagTbOf lay c) = true <;>
      by_cases h2 : sr2lattPop (sr2lagTbOf lay c) = p <;> simp [h1, h2]
  have hS2 := sr2latl_mass_le φ inst π rd v₀ j₀ H hdec p Fq hF0
  rw [hS1]
  set ST := ((lay.labS * lay.labT : ℕ) : ℝ) with hSTdef
  set m := ((max 1 (sr2lattMuTot inst) : ℕ) : ℝ) with hmdef
  have hST : (0 : ℝ) < ST := by
    have := sr2lalb_labS_pos lay; have := sr2lalb_labT_pos lay; simp only [hSTdef]; positivity
  have hm : (0 : ℝ) < m := by
    have : 0 < max 1 (sr2lattMuTot inst) := lt_of_lt_of_le one_pos (le_max_left _ _)
    simp only [hmdef]; exact_mod_cast this
  have hCls : ((sr2lattCls u (sr2lattW lay inst π) p φ : ℚ) : ℝ) = ∑ c ∈ range (sr2lagNTb lay),
      (if sr2lattIn lay p c then (1 + ST *
        (sr2lattMu lay inst π (sr2lagTbOf lay c).lsD (sr2lagTbOf lay c).ltD : ℝ) / m) *
          Fq (sr2lagTbOf lay c) else 0) := by
    unfold sr2lattCls
    push_cast
    refine sum_congr rfl fun c _ => ?_
    split_ifs
    · unfold sr2lattW; simp only [hSTdef, hmdef, hFq]; push_cast; ring
    · simp
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hS2 hB) _).trans ?_
  rw [hCls, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  split_ifs with hIn
  · set Fc := Fq (sr2lagTbOf lay c)
    have hFc : 0 ≤ Fc := hF0 _
    set μc := (sr2lattMu lay inst π (sr2lagTbOf lay c).lsD (sr2lagTbOf lay c).ltD : ℝ)
    have hμ : 0 ≤ μc := by positivity
    have e : (A + B * m / ST) * ((1 + ST * μc / m) * Fc) = A * Fc + B * (μc * Fc) +
        (A * (ST * μc / m) * Fc + B * m / ST * Fc) := by
      field_simp; ring
    rw [e]
    have : 0 ≤ A * (ST * μc / m) * Fc + B * m / ST * Fc := by positivity
    linarith
  · simp

end Link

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
# Hub redesign, root moment: the class link on hub names (`ModSr2Hub2RootMomHub`)

Prefix `sr2h2mh`. Piece-independent. The hub datum is the pull-back (`sr2hreDat e inv`) of the
affine datum on the reindexed names `Fin numJ'`. The push-forward instance `sr2h2mhPush`
(`L'(v', j') = L(v', inv j')` on the image of `e`, empty elsewhere) has:
* edges = images of the hub edges (`sr2h2mh_edges_eq`), with the same labels;
* the same label masses and total mass (`sr2h2mh_mu`, `sr2h2mh_muTot`), hence the same class
  test weight (`sr2h2mh_W`);
* tuple masses = hub tuple masses (`sr2h2mh_mass`).
So `sr2h2mc_link` transports to the hub labelling (`sr2h2mh_link`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Push

variable {numR numI numJ numJ' w nP : ℕ} (e : Fin numJ → Fin numJ') (inv : Fin numJ' → Fin numJ)

/-- Push-forward of an instance along `e`. -/
def sr2h2mhPush (inst : SrListInst numR numI numJ w) : SrListInst numR numI numJ' w where
  T i j' := inst.T i (inv j')
  E := inst.E
  L v' j' := if e (inv j') = j' then inst.L v' (inv j') else ∅
  capA := inst.capA
  capB := univ.sup fun v' : Fin numR =>
    ∑ j' : Fin numJ', (if e (inv j') = j' then inst.L v' (inv j') else ∅).card
  hcapA := inst.hcapA
  hcapB v' := le_sup (f := fun v' : Fin numR =>
    ∑ j' : Fin numJ', (if e (inv j') = j' then inst.L v' (inv j') else ∅).card) (mem_univ v')

variable {e inv} (hinv : ∀ j, inv (e j) = j)
include hinv

theorem sr2h2mh_L_e (inst : SrListInst numR numI numJ w) (v' : Fin numR) (j : Fin numJ) :
    (sr2h2mhPush e inv inst).L v' (e j) = inst.L v' j := by
  show (if e (inv (e j)) = e j then inst.L v' (inv (e j)) else ∅) = _
  rw [hinv]; simp

theorem sr2h2mh_e_inj : Function.Injective e := fun a b h => by
  rw [← hinv a, ← hinv b, h]

/-- A sum over the reindexed names of a function vanishing off the image of `e`. -/
theorem sr2h2mh_sum_e {β : Type*} [AddCommMonoid β] (f : Fin numJ' → β)
    (hf : ∀ j', e (inv j') ≠ j' → f j' = 0) : ∑ j' : Fin numJ', f j' = ∑ j : Fin numJ, f (e j) := by
  classical
  rw [← sum_subset (subset_univ (univ.image e)) (fun j' _ hj' => hf j' (fun h => hj' (by
    rw [← h]; exact mem_image_of_mem e (mem_univ _))))]
  rw [sum_image (fun a _ b _ h => sr2h2mh_e_inj hinv h)]

theorem sr2h2mh_sumL (inst : SrListInst numR numI numJ w) (v' : Fin numR) (g : Fin numJ' → ℕ) :
    ∑ j' : Fin numJ', g j' * ((sr2h2mhPush e inv inst).L v' j').card =
      ∑ j : Fin numJ, g (e j) * (inst.L v' j).card := by
  rw [sr2h2mh_sum_e hinv (fun j' => g j' * ((sr2h2mhPush e inv inst).L v' j').card)
    (fun j' hj' => by
      show g j' * (if e (inv j') = j' then inst.L v' (inv j') else ∅).card = 0
      rw [if_neg hj']; simp)]
  refine sum_congr rfl fun j _ => ?_
  rw [sr2h2mh_L_e hinv]

/-- Label masses agree. -/
theorem sr2h2mh_mu (lay : Sr2lakLay) (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (π' : Fin numJ' → Fin nP) (hπ : ∀ j, π' (e j) = π j) (ls lt : ℕ) :
    sr2lattMu lay (sr2h2mhPush e inv inst) π' ls lt = sr2lattMu lay inst π ls lt := by
  unfold sr2lattMu
  refine sum_congr rfl fun v' _ => ?_
  have h := sr2h2mh_sumL hinv inst v'
    (fun j' => if sr2lagLabS lay (π' j').val = ls ∧ sr2lagLabT lay v'.val = lt then 1 else 0)
  simp only [hπ, ite_mul, one_mul, zero_mul] at h
  exact h

theorem sr2h2mh_muTot (inst : SrListInst numR numI numJ w) :
    sr2lattMuTot (sr2h2mhPush e inv inst) = sr2lattMuTot inst := by
  unfold sr2lattMuTot
  refine sum_congr rfl fun v' _ => ?_
  have h := sr2h2mh_sumL hinv inst v' (fun _ => 1)
  simp only [one_mul] at h
  exact h

theorem sr2h2mh_W (lay : Sr2lakLay) (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (π' : Fin numJ' → Fin nP) (hπ : ∀ j, π' (e j) = π j) :
    sr2lattW lay (sr2h2mhPush e inv inst) π' = sr2lattW lay inst π := by
  funext τ
  unfold sr2lattW
  rw [sr2h2mh_mu hinv lay inst π π' hπ, sr2h2mh_muTot hinv]

/-- Hub edges map onto the edges of the push-forward. -/
theorem sr2h2mh_edges_eq (inst : SrListInst numR numI numJ w) (d : Sr2lakDat numR numJ' nP)
    (π : Fin numJ → Fin nP) (π' : Fin numJ' → Fin nP) (hπ : ∀ j, π' (e j) = π j) :
    sr2lcEdges (sr2h2mhPush e inv inst) π' (d.frame π') =
      (sr2lcEdges inst π ((sr2hreDat e inv d).frame π)).image (sr2hreEdge e) := by
  ext y
  simp only [sr2lcEdges, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨hL, hne, hb, hr⟩
    have he : e (inv y.2.1) = y.2.1 := by
      by_contra h
      have : (sr2h2mhPush e inv inst).L y.1 y.2.1 = ∅ := by
        show (if e (inv y.2.1) = y.2.1 then inst.L y.1 (inv y.2.1) else ∅) = ∅
        rw [if_neg h]
      rw [this] at hL; exact Finset.not_nonempty_empty hL
    refine ⟨(y.1, inv y.2.1, y.2.2), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · have := sr2h2mh_L_e hinv inst y.1 (inv y.2.1)
      rw [he] at this; rw [← this]; exact hL
    · show (y.1, π (inv y.2.1)) ≠ (y.2.2.1, y.2.2.2)
      rw [← hπ, he]; exact hne
    · show (d.frame π').bin (y.1, π (inv y.2.1)) = (d.frame π').bin (y.2.2.1, y.2.2.2)
      rw [← hπ, he]; exact hb
    · show (d.frame π').row (y.1, π (inv y.2.1)) = (d.frame π').row (y.2.2.1, y.2.2.2)
      rw [← hπ, he]; exact hr
    · obtain ⟨a, b, c⟩ := y
      simp only [sr2hreEdge, he]
  · rintro ⟨x, ⟨hL, hne, hb, hr⟩, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ((sr2h2mhPush e inv inst).L x.1 (e x.2.1)).Nonempty
      rw [sr2h2mh_L_e hinv]; exact hL
    · show (x.1, π' (e x.2.1)) ≠ (x.2.2.1, x.2.2.2)
      rw [hπ]; exact hne
    · show (d.frame π').bin (x.1, π' (e x.2.1)) = (d.frame π').bin (x.2.2.1, x.2.2.2)
      rw [hπ]; exact hb
    · show (d.frame π').row (x.1, π' (e x.2.1)) = (d.frame π').row (x.2.2.1, x.2.2.2)
      rw [hπ]; exact hr

theorem sr2h2mh_edge_inj : Function.Injective (sr2hreEdge (numR := numR) (nP := nP) e) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [sr2hreEdge, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [h1, sr2h2mh_e_inj hinv h2, h3]

/-- **Hub tuple mass** of tuple `τ` (edge sum on hub names). -/
def sr2h2mhMass (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (lab : Sr2lvtLab numR numJ nP) (τ : ℕ) : ℕ :=
  ∑ x ∈ (sr2lcEdges inst π F).filter (fun x => lab.etup x = τ), (inst.L x.1 x.2.1).card

omit hinv in
theorem sr2h2mh_mass_def (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (lab : Sr2lvtLab numR numJ nP) (τ : ℕ) :
    sr2h2mhMass inst π F lab τ =
      ∑ x ∈ (sr2lcEdges inst π F).filter (fun x => lab.etup x = τ), (inst.L x.1 x.2.1).card := rfl

/-- The push-forward tuple mass is the hub tuple mass. -/
theorem sr2h2mh_mass (inst : SrListInst numR numI numJ w) (d : Sr2lakDat numR numJ' nP)
    (π : Fin numJ → Fin nP) (π' : Fin numJ' → Fin nP) (hπ : ∀ j, π' (e j) = π j) (τ : ℕ) :
    ∑ y ∈ (sr2lcEdges (sr2h2mhPush e inv inst) π' (d.frame π')).filter
        (fun y => d.lab.etup y = τ), ((sr2h2mhPush e inv inst).L y.1 y.2.1).card =
      sr2h2mhMass inst π ((sr2hreDat e inv d).frame π) (sr2hreDat e inv d).lab τ := by
  rw [sr2h2mh_edges_eq hinv inst d π π' hπ, filter_image, sum_image
    (fun a _ b _ h => sr2h2mh_edge_inj hinv h)]
  refine sum_congr rfl fun x _ => ?_
  show ((sr2h2mhPush e inv inst).L x.1 (e x.2.1)).card = _
  rw [sr2h2mh_L_e hinv]

end Push

/-! ## The hub class link -/

section HubLink

variable {lay : Sr2lakLay} {M : ℕ} (φ : Sr2lakDig lay) {numR numI numJ w nSub SL : ℕ}
  (inst : SrListInst numR numI numJ w) (sub : Fin numJ → Fin nSub)
  (e : Fin numJ → Fin (SL * nSub)) (inv : Fin (SL * nSub) → Fin numJ)
  (v₀ : Fin numR) (j₀ : Fin (SL * nSub))

/-- **The class link on hub names.** -/
theorem sr2h2mh_link (rd : Sr2lcRd numI w)
    (H : Sr2lalHyp lay φ (sr2lagEnt lay M φ) lay.t numR (sr2hreP (SL := SL) (nSub := nSub)))
    (hinv : ∀ j, inv (e j) = j) (hπ : ∀ j, sr2hreP (e j) = sub j)
    (p : ℕ) (u : ℕ → ℚ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (g : ℕ → ℝ)
    (hg : ∀ τ < (sr2lagLab φ sr2hreP v₀ j₀).nT, (sr2lagLab φ sr2hreP v₀ j₀).pop τ = p →
      g τ ≤ (A * (2 : ℝ)⁻¹ ^ sr2lagSig φ (sr2lagTbAt φ τ) +
        B * (sr2h2mhMass inst sub ((sr2hreDat e inv (sr2lagDat lay M sr2hreP v₀ j₀ φ)).frame sub)
          (sr2hreDat e inv (sr2lagDat lay M sr2hreP v₀ j₀ φ)).lab τ : ℝ)) *
          ((sr2lattF u φ (sr2lagTbAt φ τ) : ℚ) : ℝ)) :
    ∑ τ ∈ range (sr2lagLab φ sr2hreP v₀ j₀).nT,
        (if (sr2lagLab φ sr2hreP v₀ j₀).pop τ = p then g τ else 0) ≤
      (A + B * ((max 1 (sr2lattMuTot inst) : ℕ) : ℝ) / ((lay.labS * lay.labT : ℕ) : ℝ)) *
        ((sr2lattCls u (sr2lattW lay inst sub) p φ : ℚ) : ℝ) := by
  have hmass : ∀ τ, sr2h2mcMass lay M φ (sr2h2mhPush e inv inst) sr2hreP v₀ j₀ τ =
      sr2h2mhMass inst sub ((sr2hreDat e inv (sr2lagDat lay M sr2hreP v₀ j₀ φ)).frame sub)
        (sr2hreDat e inv (sr2lagDat lay M sr2hreP v₀ j₀ φ)).lab τ := fun τ =>
    sr2h2mh_mass hinv inst (sr2lagDat lay M sr2hreP v₀ j₀ φ) sub sr2hreP hπ τ
  have h := sr2h2mc_link φ (sr2h2mhPush e inv inst) sr2hreP v₀ j₀ rd H sr2hre_dec' p u hA hB g
    (fun τ hτ hp => by rw [hmass]; exact hg τ hτ hp)
  rw [sr2h2mh_muTot hinv, sr2h2mh_W hinv lay inst sub sr2hreP hπ] at h
  exact h

end HubLink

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
# Root `Bq` with floored widths: section factors (`ModSr2HubRootMomBq`)

Prefix `sr2hrqb`.  At the root the block widths are
`W = ⌊bw q⌋` with `bw = M − ⌊M/10^8⌋`, so `W = bw q` fails in general and `Sr2lbqTyH` does not
hold. Here the section factors of `ModSr2LayAffineKindTestsBqSec` are re-proved with floors,
losing only factors that do not depend on `bw` (`2^{|λ|}` per site, `3` per site), i.e.
`n^{O(1/M)}` over the `≈ log₂ n / M` root blocks:

* `sr2hrqb_pow_fl`: `X ≤ 2^{-L}`, `bw m − 1 ≤ c ≤ bw m` ⇒ `X^c ≤ 2^{|L|} 2^{-bw m L}`;
* `sr2hrqb_joB_le`: `JoB(masks, u) ≤ K_J · 2^{-bw · jointVals(u)}` (`K_J = sr2hrqbKJ`);
* `sr2hrqb_sepB_le`: `SepB(masks, u, Y) ≤ (len + 1)^{#sites} 3^{#sites} K_S · 2^{-bw · sepVals(u)}`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Floors -/

theorem sr2hrqb_W_le (bw : ℕ) {q : ℚ} (hq : 0 ≤ q) :
    ((sr2lakrW bw q : ℕ) : ℝ) ≤ (bw : ℝ) * (q : ℝ) := by
  unfold sr2lakrW
  have := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℚ) bw) hq)
  exact_mod_cast this

theorem sr2hrqb_W_ge (bw : ℕ) (q : ℚ) :
    (bw : ℝ) * (q : ℝ) - 1 ≤ ((sr2lakrW bw q : ℕ) : ℝ) := by
  unfold sr2lakrW
  have := Nat.lt_floor_add_one ((bw : ℚ) * q)
  have : ((bw : ℚ) * q - 1 : ℚ) ≤ (⌊(bw : ℚ) * q⌋₊ : ℚ) := by linarith
  exact_mod_cast this

/-- **One floored power.** -/
theorem sr2hrqb_pow_fl {X L b m : ℝ} {c : ℕ} (hX0 : 0 ≤ X) (hX : X ≤ (2 : ℝ) ^ (-L))
    (hc1 : b * m - 1 ≤ c) (hc2 : (c : ℝ) ≤ b * m) :
    X ^ c ≤ (2 : ℝ) ^ |L| * (2 : ℝ) ^ (-(b * (m * L))) := by
  have h1 : X ^ c ≤ ((2 : ℝ) ^ (-L)) ^ c := pow_le_pow_left₀ hX0 hX c
  have h2 : ((2 : ℝ) ^ (-L)) ^ c = (2 : ℝ) ^ (-L * c) := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
  have h3 : -L * c ≤ |L| + -(b * (m * L)) := by
    rcases le_total 0 L with hL | hL
    · rw [abs_of_nonneg hL]; nlinarith
    · rw [abs_of_nonpos hL]; nlinarith
  calc X ^ c ≤ (2 : ℝ) ^ (-L * c) := h1.trans (le_of_eq h2)
    _ ≤ (2 : ℝ) ^ (|L| + -(b * (m * L))) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
    _ = _ := Real.rpow_add (by norm_num) _ _

/-- A list product of floored powers. -/
theorem sr2hrqb_list_prod_le {α : Type*} (l : List α) (g : α → ℝ) (x : α → ℚ) (K : α → ℝ)
    (b : ℝ) (hg0 : ∀ s ∈ l, 0 ≤ g s) (hK : ∀ s ∈ l, 0 ≤ K s)
    (hg : ∀ s ∈ l, g s ≤ K s * (2 : ℝ) ^ (-(b * (x s : ℝ)))) :
    (l.map g).prod ≤ (l.map K).prod * (2 : ℝ) ^ (-(b * ((l.map x).sum : ℚ) : ℝ)) := by
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have h1 := hg s (List.mem_cons_self ..)
    have h2 := ih (fun t ht => hg0 t (List.mem_cons_of_mem _ ht))
      (fun t ht => hK t (List.mem_cons_of_mem _ ht)) (fun t ht => hg t (List.mem_cons_of_mem _ ht))
    have e : (2 : ℝ) ^ (-(b * (((x s + (l.map x).sum : ℚ)) : ℝ))) =
        (2 : ℝ) ^ (-(b * (x s : ℝ))) * (2 : ℝ) ^ (-(b * ((l.map x).sum : ℚ) : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]; push_cast; ring_nf
    have hp0 : 0 ≤ (l.map g).prod := List.prod_nonneg fun y hy => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
      exact hg0 t (List.mem_cons_of_mem _ ht)
    rw [e]
    calc g s * (l.map g).prod ≤ (K s * (2 : ℝ) ^ (-(b * (x s : ℝ)))) *
          ((l.map K).prod * (2 : ℝ) ^ (-(b * ((l.map x).sum : ℚ) : ℝ))) :=
          mul_le_mul h1 h2 hp0 (mul_nonneg (hK s (List.mem_cons_self ..)) (by positivity))
      _ = _ := by ring

/-! ## 2. The joint factor -/

/-- The joint constant `Π_s 2^{|λ_s|}`, `λ_s = srLg(scale/θJ(mask_s))`. -/
noncomputable def sr2hrqbKJ (sites : List (ℕ × ℚ)) (u : ℚ) : ℝ :=
  (sites.map fun s => (2 : ℝ) ^ |(srLg ((srScale : ℚ) / (sr2lklThJ 17 u s.1 : ℚ)) : ℝ)|).prod

theorem sr2hrqbKJ_nonneg (sites : List (ℕ × ℚ)) (u : ℚ) : 0 ≤ sr2hrqbKJ sites u :=
  List.prod_nonneg fun y hy => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hy
    positivity

/-- **Joint list product, floored.** -/
theorem sr2hrqb_thQ_list_le (bw : ℕ) (sites : List (ℕ × ℚ)) (scales : List (ℚ × List ℚ))
    (powers : List ℚ) {u : ℚ} (hu : u ∈ powers) (hm : ∀ s ∈ sites, 0 ≤ s.2) :
    ((sr2lakrMasks bw sites).map fun r => ((sr2lktThQ r u : ℚ) : ℝ)).prod ≤
      sr2hrqbKJ sites u * (2 : ℝ) ^ (-((bw : ℝ) *
        (srLookupQ (srEvalMaskSection 17 sites scales powers).jointVals u : ℝ))) := by
  rw [sr2lbq_masks_map_prod, sr2lkl_joint_lookup 17 sites scales powers hu]
  unfold sr2hrqbKJ
  refine sr2hrqb_list_prod_le sites _ _ _ (bw : ℝ)
    (fun s _ => pow_nonneg (sr2lbq_thQ_nonneg _ _) _) (fun s _ => by positivity)
    fun s hs => ?_
  rw [sr2lbq_thQ_cast, Rat.cast_mul]
  exact sr2hrqb_pow_fl (by have := srScale_pos; positivity) (sr2lkl_theta_le _)
    (sr2hrqb_W_ge bw s.2) (sr2hrqb_W_le bw (hm s hs))

/-- **`JoB`, floored.** -/
theorem sr2hrqb_joB_le (bw : ℕ) (sites : List (ℕ × ℚ)) (scales : List (ℚ × List ℚ))
    (powers : List ℚ) {u : ℚ} (hu : u ∈ powers) (hm : ∀ s ∈ sites, 0 ≤ s.2) :
    sr2lsecJoB (sr2lakrMasks bw sites) u ≤
      sr2hrqbKJ sites u * (2 : ℝ) ^ (-((bw : ℝ) *
        (srLookupQ (srEvalMaskSection 17 sites scales powers).jointVals u : ℝ))) := by
  unfold sr2lsecJoB
  rw [sr2lbq_prod_getD (sr2lakrMasks bw sites) (fun r => ((sr2lktThQ r u : ℚ) : ℝ))]
  exact sr2hrqb_thQ_list_le bw sites scales powers hu hm

/-! ## 3. The separated factor -/

/-- The separated constant `Π_i 2^{|λ_i|}`, `λ_i = srLg(z_i M / RowF_i)`. -/
noncomputable def sr2hrqbKS (sites : List (ℕ × ℚ)) (scales : List (ℚ × List ℚ)) (u : ℚ) : ℝ :=
  ∏ i : Fin sites.length, (2 : ℝ) ^ |(srLg ((sr2lklZ scales u).getD i.val 0 *
    (∑ j : Fin sites.length, (sites.get j).2) /
      sr2lklRowF 17 u scales (fun j => (sites.get j).1) (fun j => (sites.get j).2) i) : ℝ)|

theorem sr2hrqbKS_nonneg (sites : List (ℕ × ℚ)) (scales : List (ℚ × List ℚ)) (u : ℚ) :
    0 ≤ sr2hrqbKS sites scales u :=
  prod_nonneg fun _ _ => by positivity

/-- `(L₀/len)^{len} ≤ 3^k` when `len ≤ L₀ ≤ len + k`, `len > 0`. -/
theorem sr2hrqb_ratio_pow {L0 : ℝ} {len k : ℕ} (hlen : 0 < len) (h1 : (len : ℝ) ≤ L0)
    (h2 : L0 ≤ len + k) : (L0 / len) ^ len ≤ (3 : ℝ) ^ k := by
  have hl : (0 : ℝ) < len := by exact_mod_cast hlen
  set d := L0 - len
  have hd : 0 ≤ d := by simp only [d]; linarith
  have e : L0 / len = 1 + d / len := by simp only [d]; field_simp; ring
  rw [e]
  have hx : 1 + d / len ≤ Real.exp (d / len) := by
    have := Real.add_one_le_exp (d / len); linarith
  calc (1 + d / len) ^ len ≤ (Real.exp (d / len)) ^ len :=
        pow_le_pow_left₀ (by positivity) hx _
    _ = Real.exp d := by rw [← Real.exp_nat_mul]; congr 1; field_simp
    _ ≤ Real.exp k := Real.exp_le_exp.2 (by simp only [d]; linarith)
    _ = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (3 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_pos 1).le
          (le_trans Real.exp_one_lt_d9.le (by norm_num)) _

section Sep

variable {bw : ℕ} {sites : List (ℕ × ℚ)}

theorem sr2hrqb_masks_mem_iff (hWp : ∀ s ∈ sites, 0 < sr2lakrW bw s.2) (r : ℕ) :
    r ∈ sr2lakrMasks bw sites ↔ ∃ i : Fin sites.length, (sites.get i).1 = r := by
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := sr2lakry_masks_mem h
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hs
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    simp only [sr2lakrMasks, List.mem_flatMap, List.mem_replicate]
    exact ⟨sites.get i, List.get_mem _ _, (hWp _ (List.get_mem _ _)).ne', rfl⟩

/-- **`SepB`, floored**: distinct site masks, positive masses, positive widths, tilts equal to
the checker's (positive) scales at `u`. -/
theorem sr2hrqb_sepB_le (hm : ∀ s ∈ sites, 0 < s.2) (hWp : ∀ s ∈ sites, 0 < sr2lakrW bw s.2)
    (hnd : (sites.map Prod.fst).Nodup) (scales : List (ℚ × List ℚ)) (powers : List ℚ) {u : ℚ}
    (hu : u ∈ powers) (Y : ℕ → ℝ)
    (hz : ∀ i : Fin sites.length, 0 < (sr2lklZ scales u).getD i.val 0)
    (hY : ∀ i : Fin sites.length, Y (sites.get i).1 = ((sr2lklZ scales u).getD i.val 0 : ℝ)) :
    sr2lsecSepB (sr2lakrMasks bw sites) u Y ≤
      (((sr2lakrMasks bw sites).length + 1 : ℕ) : ℝ) ^ sites.length *
        ((3 : ℝ) ^ sites.length * sr2hrqbKS sites scales u *
        (2 : ℝ) ^ (-((bw : ℝ) *
          (srLookupQ (srEvalMaskSection 17 sites scales powers).sepVals u : ℝ)))) := by
  set L := sr2lakrMasks bw sites with hL
  set k := sites.length
  set msk : Fin k → ℕ := fun i => (sites.get i).1 with hmsk
  set m : Fin k → ℚ := fun i => (sites.get i).2 with hmdef
  have hsites : List.ofFn (fun i => (msk i, m i)) = sites := by
    simp only [hmsk, hmdef, Prod.mk.eta]; exact List.ofFn_get sites
  have hinj : Function.Injective msk := by
    intro i j hij
    have := (List.nodup_iff_injective_get.1 hnd)
    apply Fin.ext
    have h2 := @this ⟨i.val, by rw [List.length_map]; exact i.isLt⟩
      ⟨j.val, by rw [List.length_map]; exact j.isLt⟩
      (by simpa [hmsk] using hij)
    simpa using congrArg Fin.val h2
  have hfin : L.toFinset = univ.image msk := by
    ext r
    rw [List.mem_toFinset, sr2hrqb_masks_mem_iff hWp, mem_image]
    constructor
    · rintro ⟨i, h⟩; exact ⟨i, mem_univ _, h⟩
    · rintro ⟨i, -, h⟩; exact ⟨i, h⟩
  have hcnt : ∀ i, sr2lsecCnt L (msk i) = sr2lakrW bw (m i) := fun i => by
    rw [sr2lbq_cnt_eq_count]; exact sr2lbq_masks_count hnd (List.get_mem _ _)
  have hmpos : ∀ i, 0 < m i := fun i => hm _ (List.get_mem _ _)
  have hWle : ∀ i, ((sr2lakrW bw (m i) : ℕ) : ℝ) ≤ (bw : ℝ) * (m i : ℝ) := fun i =>
    sr2hrqb_W_le bw (hmpos i).le
  have hWge : ∀ i, (bw : ℝ) * (m i : ℝ) - 1 ≤ ((sr2lakrW bw (m i) : ℕ) : ℝ) := fun i =>
    sr2hrqb_W_ge bw (m i)
  set M : ℚ := ∑ j, m j with hM
  have hlenW : (L.length : ℝ) = ∑ i, ((sr2lakrW bw (m i) : ℕ) : ℝ) := by
    rw [hL, sr2lakry_masks_len, ← hsites, List.map_ofFn, List.sum_ofFn]; push_cast; rfl
  have hlen1 : (L.length : ℝ) ≤ (bw : ℝ) * (M : ℝ) := by
    rw [hlenW, hM]; push_cast; rw [Finset.mul_sum]; exact sum_le_sum fun i _ => hWle i
  have hlen2 : (bw : ℝ) * (M : ℝ) ≤ L.length + k := by
    rw [hlenW, hM]; push_cast; rw [Finset.mul_sum]
    have : ∑ i : Fin k, ((bw : ℝ) * (m i : ℝ)) ≤ ∑ i : Fin k, (((sr2lakrW bw (m i) : ℕ) : ℝ) + 1) :=
      sum_le_sum fun i _ => by linarith [hWge i]
    rw [sum_add_distrib] at this
    simpa using this
  unfold sr2lsecSepB
  rw [hfin, card_image_of_injective _ hinj, card_univ, Fintype.card_fin,
    prod_image fun a _ b _ h => hinj h]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · have : IsEmpty (Fin k) := by rw [hk]; exact Fin.isEmpty'
    have hs : srLookupQ (srEvalMaskSection 17 sites scales powers).sepVals u = 0 := by
      have hsep := sr2lkl_sep_lookup_fin 17 msk m scales powers hu
      rw [hsites] at hsep
      rw [hsep]; simp
    simp [hs, sr2hrqbKS, hk]
  have hMpos : 0 < M := Finset.sum_pos (fun j _ => hmpos j) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hbR : (0 : ℝ) ≤ bw := Nat.cast_nonneg _
  have hlenpos : 0 < L.length := by
    have h0 := hWp _ (List.get_mem sites ⟨0, hk⟩)
    have : sr2lakrW bw (m ⟨0, hk⟩) ≤ L.length := by
      have h' : ((sr2lakrW bw (m ⟨0, hk⟩) : ℕ) : ℝ) ≤ L.length := by
        rw [hlenW]
        exact single_le_sum (f := fun i => ((sr2lakrW bw (m i) : ℕ) : ℝ))
          (fun i _ => Nat.cast_nonneg _) (mem_univ _)
      exact_mod_cast h'
    exact lt_of_lt_of_le h0 this
  have hlR : (0 : ℝ) < L.length := by exact_mod_cast hlenpos
  have hYpos : ∀ j, (0 : ℝ) < Y (msk j) := fun j => by rw [hY]; exact_mod_cast hz j
  have hrs_nn : ∀ i, 0 ≤ sr2lklRowF 17 u scales msk m i := fun i =>
    Finset.sum_nonneg fun j _ => by
      have := srScale_pos
      have := hmpos j; have := hz j
      positivity
  set ρ : ℝ := (bw : ℝ) * (M : ℝ) / L.length with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  -- the bases
  set B : Fin k → ℝ := fun i => (∑ j, sr2lsecTh u (msk i) (msk j) *
      ((sr2lsecCnt L (msk j) : ℝ) / (L.length : ℝ)) * Y (msk j)) / Y (msk i) with hB
  have hB0 : ∀ i, 0 ≤ B i := fun i => by
    refine div_nonneg (Finset.sum_nonneg fun j _ => ?_) (hYpos i).le
    have h1 : 0 ≤ sr2lsecTh u (msk i) (msk j) := by unfold sr2lsecTh; have := srScale_pos; positivity
    exact mul_nonneg (mul_nonneg h1 (by positivity)) (hYpos j).le
  have hBle : ∀ i, B i ≤ ρ * ((sr2lklRowF 17 u scales msk m i : ℝ) /
      ((((sr2lklZ scales u).getD i.val 0) * M : ℚ) : ℝ)) := fun i => by
    have hY' : ∀ j, Y (msk j) = ((sr2lklZ scales u).getD j.val 0 : ℝ) := hY
    have h1 : (0 : ℝ) < (((sr2lklZ scales u).getD i.val 0 : ℚ) : ℝ) := by exact_mod_cast hz i
    have h3 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    simp only [hB, hcnt, hY', hρ]
    calc _ ≤ ∑ j, sr2lsecTh u (msk i) (msk j) * ((bw : ℝ) * (m j : ℝ) / L.length) *
          (((sr2lklZ scales u).getD j.val 0 : ℚ) : ℝ) / (((sr2lklZ scales u).getD i.val 0 : ℚ) : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun j _ => ?_
          have hzj : (0 : ℝ) ≤ (((sr2lklZ scales u).getD j.val 0 : ℚ) : ℝ) := by
            exact_mod_cast (hz j).le
          have hth : 0 ≤ sr2lsecTh u (msk i) (msk j) := by
            unfold sr2lsecTh; have := srScale_pos; positivity
          refine div_le_div_of_nonneg_right ?_ h1.le
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hth) hzj
          exact div_le_div_of_nonneg_right (hWle j) hlR.le
      _ = _ := by
          unfold sr2lklRowF
          push_cast
          rw [Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold sr2lsecTh sr2lklThS
          push_cast
          field_simp
  -- each power
  have hpow : ∀ i, B i ^ sr2lsecCnt L (msk i) ≤ ρ ^ sr2lakrW bw (m i) *
      ((2 : ℝ) ^ |(srLg (((sr2lklZ scales u).getD i.val 0) * M / sr2lklRowF 17 u scales msk m i) : ℝ)| *
       (2 : ℝ) ^ (-((bw : ℝ) * ((if 0 < sr2lklRowF 17 u scales msk m i ∧
          0 < (sr2lklZ scales u).getD i.val 0 then m i * srLg ((sr2lklZ scales u).getD i.val 0 *
            M / sr2lklRowF 17 u scales msk m i) else 0 : ℚ) : ℝ)))) := fun i => by
    rw [hcnt i]
    have hR0 : (0 : ℝ) ≤ (sr2lklRowF 17 u scales msk m i : ℝ) /
        ((((sr2lklZ scales u).getD i.val 0) * M : ℚ) : ℝ) := by
      have := hrs_nn i
      have : (0 : ℚ) ≤ (sr2lklZ scales u).getD i.val 0 * M := (mul_pos (hz i) hMpos).le
      positivity
    refine (pow_le_pow_left₀ (hB0 i) (hBle i) _).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hrs : 0 < sr2lklRowF 17 u scales msk m i
    · rw [if_pos ⟨hrs, hz i⟩]
      have := sr2hrqb_pow_fl hR0 (srDiv_le_two_rpow_neg_srLg hrs (mul_pos (hz i) hMpos))
        (hWge i) (hWle i)
      push_cast at this ⊢
      exact this
    · have h0 : sr2lklRowF 17 u scales msk m i = 0 := le_antisymm (not_lt.mp hrs) (hrs_nn i)
      rw [if_neg (fun h => hrs h.1), h0]
      have hW0 := hWp _ (List.get_mem sites i)
      rw [Rat.cast_zero, zero_div, zero_pow (Nat.pos_iff_ne_zero.1 hW0)]
      positivity
  -- assemble
  have hsep := sr2lkl_sep_lookup_fin 17 msk m scales powers hu
  rw [hsites, ← hM] at hsep
  rw [hsep, Rat.cast_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    Real.rpow_sum_of_pos (by norm_num), mul_assoc ((3 : ℝ) ^ k)]
  calc _ ≤ ∏ i, (ρ ^ sr2lakrW bw (m i) *
          ((2 : ℝ) ^ |(srLg (((sr2lklZ scales u).getD i.val 0) * M /
            sr2lklRowF 17 u scales msk m i) : ℝ)| *
          (2 : ℝ) ^ (-((bw : ℝ) * ((if 0 < sr2lklRowF 17 u scales msk m i ∧
            0 < (sr2lklZ scales u).getD i.val 0 then m i * srLg ((sr2lklZ scales u).getD i.val 0 *
              M / sr2lklRowF 17 u scales msk m i) else 0 : ℚ) : ℝ))))) :=
        prod_le_prod (fun i _ => by
          rw [sum_image fun a _ b _ h => hinj h]; exact pow_nonneg (hB0 i) _) fun i _ => by
          rw [sum_image fun a _ b _ h => hinj h]; exact hpow i
    _ = ρ ^ L.length * (sr2hrqbKS sites scales u * ∏ i, (2 : ℝ) ^ (-((bw : ℝ) *
          ((if 0 < sr2lklRowF 17 u scales msk m i ∧ 0 < (sr2lklZ scales u).getD i.val 0 then
            m i * srLg ((sr2lklZ scales u).getD i.val 0 * M / sr2lklRowF 17 u scales msk m i)
            else 0 : ℚ) : ℝ)))) := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum]
        congr 1
        · congr 1
          have : (L.length : ℕ) = ∑ i, sr2lakrW bw (m i) := by exact_mod_cast hlenW
          exact this.symm
    _ ≤ (3 : ℝ) ^ k * (sr2hrqbKS sites scales u * ∏ i, (2 : ℝ) ^ (-((bw : ℝ) *
          ((if 0 < sr2lklRowF 17 u scales msk m i ∧ 0 < (sr2lklZ scales u).getD i.val 0 then
            m i * srLg ((sr2lklZ scales u).getD i.val 0 * M / sr2lklRowF 17 u scales msk m i)
            else 0 : ℚ) : ℝ)))) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sr2hrqbKS_nonneg _ _ _)
          (prod_nonneg fun _ _ => by positivity))
        exact sr2hrqb_ratio_pow hlenpos (by rw [hρ] at *; linarith) hlen2

end Sep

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
# Root `Bq` with floored widths: abstract block factors (`ModSr2HubRootMomBqFac`)

Prefix `sr2hrqb`. The three block factors of `sr2lbq_main1/main2/pure` (ModSr2LayAffineKindTestsBqTy)
as real inequalities with **abstract constants**: every input bound
(`2^{rl+ap} 17^{sp} ≤ E(−y)`, `2^{tp+rt} ≤ E(−t)`, `17^{dX} ≤ E(−f)`, `17^{dZ} ≤ E(−z)`, the
section bounds `≤ K · E(·)`, `2^{-(ap+tp)} ≤ c₂ E(vy+vt)`, the equal-key value
`≤ K_A E(min(O.joint, ρ+xf))`) is a hypothesis, so the exact-width and the floored root cases
are both instances.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable (a : Sr2Affine) {bw : ℕ}

/-- **Main class, `lsR ≠ lsD` block factor**, abstract constants. -/
theorem sr2hrqb_main1_abs (u v : ℚ) {Psrc Pt PX PZ SF inv2 AMv SO KF c2 KA KO : ℝ}
    (_hPsrc0 : 0 ≤ Psrc) (hPt0 : 0 ≤ Pt) (hPX0 : 0 ≤ PX) (hPZ0 : 0 ≤ PZ) (hSF0 : 0 ≤ SF)
    (hinv0 : 0 ≤ inv2) (hAM0 : 0 ≤ AMv) (hSO0 : 0 ≤ SO) (hKF : 0 ≤ KF) (hc2 : 0 ≤ c2)
    (hKA : 0 ≤ KA) (hKO : 0 ≤ KO)
    (hsrc : Psrc ≤ sr2lbqE bw (-(a.y : ℝ))) (ht : Pt ≤ sr2lbqE bw (-(a.t : ℝ)))
    (hX : PX ≤ sr2lbqE bw (-((a.k - a.y - a.t - a.z : ℚ) : ℝ))) (hZ : PZ ≤ sr2lbqE bw (-(a.z : ℝ)))
    (hSF : SF ≤ KF * sr2lbqE bw (srLookupQ (sr2LEvalF a u).sepVals u))
    (hinv : inv2 ≤ c2 * sr2lbqE bw ((a.vy + a.vt : ℚ) : ℝ))
    (hAM : AMv ≤ KA * sr2lbqE bw (min (srLookupQ (sr2LEvalO a u v).jointVals u : ℝ)
      ((a.rho + a.xf : ℚ) : ℝ)))
    (hSO : SO ≤ KO * sr2lbqE bw (srLookupQ (sr2LEvalO a u v).sepVals u)) :
    Psrc * Pt * PX * PZ * SF * (inv2 * AMv + SO) ≤
      KF * (c2 * KA + KO) * sr2lbqE bw ((sr2LGains a (u, v)).1 : ℚ) := by
  have hb : (0 : ℝ) ≤ bw := Nat.cast_nonneg _
  set Fe := sr2LEvalF a u
  set Oe := sr2LEvalO a u v
  have hE := sr2lbqE_pos (bw : ℝ)
  -- the inner bracket
  have hin : inv2 * AMv + SO ≤ (c2 * KA + KO) *
      sr2lbqE bw (min ((a.vy + a.vt : ℚ) + min (srLookupQ Oe.jointVals u : ℝ)
        ((a.rho + a.xf : ℚ) : ℝ)) (srLookupQ Oe.sepVals u : ℝ)) := by
    have e1 : inv2 * AMv ≤ (c2 * KA) * sr2lbqE bw ((a.vy + a.vt : ℚ) +
        min (srLookupQ Oe.jointVals u : ℝ) ((a.rho + a.xf : ℚ) : ℝ)) := by
      rw [← sr2lbqE_mul]
      calc inv2 * AMv ≤ (c2 * sr2lbqE bw ((a.vy + a.vt : ℚ) : ℝ)) * (KA * sr2lbqE bw
            (min (srLookupQ Oe.jointVals u : ℝ) ((a.rho + a.xf : ℚ) : ℝ))) :=
            mul_le_mul hinv hAM hAM0 (mul_nonneg hc2 (hE _).le)
        _ = _ := by ring
    have := sr2lbq_two_le hb (mul_nonneg hc2 hKA) hKO
      (x := ((a.vy + a.vt : ℚ) : ℝ) + min (srLookupQ Oe.jointVals u : ℝ) ((a.rho + a.xf : ℚ) : ℝ))
      (y := (srLookupQ Oe.sepVals u : ℝ))
    linarith
  have hcnt : Psrc * Pt * PX * PZ ≤ sr2lbqE bw (-(a.k : ℝ)) := by
    have e : sr2lbqE bw (-(a.k : ℝ)) = sr2lbqE bw (-(a.y : ℝ)) * sr2lbqE bw (-(a.t : ℝ)) *
        sr2lbqE bw (-((a.k - a.y - a.t - a.z : ℚ) : ℝ)) * sr2lbqE bw (-(a.z : ℝ)) := by
      rw [sr2lbqE_mul, sr2lbqE_mul, sr2lbqE_mul]; push_cast; ring_nf
    rw [e]
    exact mul_le_mul (mul_le_mul (mul_le_mul hsrc ht hPt0 (hE _).le) hX hPX0
      (mul_nonneg (hE _).le (hE _).le)) hZ hPZ0
      (mul_nonneg (mul_nonneg (hE _).le (hE _).le) (hE _).le)
  have hq : (sr2LGains a (u, v)).1 ≤ srLookupQ Fe.sepVals u +
      min (a.vy + a.vt + min (srLookupQ Oe.jointVals u) (a.rho + a.xf)) (srLookupQ Oe.sepVals u) -
        a.k := by
    have := sr2lbq_main_le_sep (a := a) Fe Oe u
    show sr2LMain a Fe Oe u - a.k ≤ _
    linarith
  have hqR : ((sr2LGains a (u, v)).1 : ℝ) ≤ (srLookupQ Fe.sepVals u : ℝ) +
      min (((a.vy + a.vt : ℚ) : ℝ) + min (srLookupQ Oe.jointVals u : ℝ) ((a.rho + a.xf : ℚ) : ℝ))
        (srLookupQ Oe.sepVals u : ℝ) + (-(a.k : ℝ)) := by
    have := (Rat.cast_le (K := ℝ)).2 hq
    push_cast at this ⊢
    linarith
  calc _ ≤ sr2lbqE bw (-(a.k : ℝ)) * (KF * sr2lbqE bw (srLookupQ Fe.sepVals u)) *
        ((c2 * KA + KO) * sr2lbqE bw (min ((a.vy + a.vt : ℚ) + min (srLookupQ Oe.jointVals u : ℝ)
            ((a.rho + a.xf : ℚ) : ℝ)) (srLookupQ Oe.sepVals u : ℝ))) := by
        refine mul_le_mul (mul_le_mul hcnt hSF hSF0 (hE _).le) hin
          (add_nonneg (mul_nonneg hinv0 hAM0) hSO0)
          (mul_nonneg (hE _).le (mul_nonneg hKF (hE _).le))
    _ = KF * (c2 * KA + KO) *
          sr2lbqE bw ((srLookupQ Fe.sepVals u : ℝ) +
            min (((a.vy + a.vt : ℚ) : ℝ) + min (srLookupQ Oe.jointVals u : ℝ)
              ((a.rho + a.xf : ℚ) : ℝ)) (srLookupQ Oe.sepVals u : ℝ) + (-(a.k : ℝ))) := by
        rw [← sr2lbqE_mul, ← sr2lbqE_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sr2lbqE_anti hb hqR)
          (mul_nonneg hKF (add_nonneg (mul_nonneg hc2 hKA) hKO))

/-- **Main class, `lsR = lsD` block factor**, abstract constants. -/
theorem sr2hrqb_main2_abs (u v : ℚ) {Pt PX PZ JF inv2 AMv SO KJ c2 KA KO : ℝ}
    (_hPt0 : 0 ≤ Pt) (hPX0 : 0 ≤ PX) (hPZ0 : 0 ≤ PZ) (hJF0 : 0 ≤ JF)
    (hinv0 : 0 ≤ inv2) (hAM0 : 0 ≤ AMv) (hSO0 : 0 ≤ SO) (hKJ : 0 ≤ KJ) (hc2 : 0 ≤ c2)
    (hKA : 0 ≤ KA) (hKO : 0 ≤ KO)
    (ht : Pt ≤ sr2lbqE bw (-(a.t : ℝ)))
    (hX : PX ≤ sr2lbqE bw (-((a.k - a.y - a.t - a.z : ℚ) : ℝ))) (hZ : PZ ≤ sr2lbqE bw (-(a.z : ℝ)))
    (hJF : JF ≤ KJ * sr2lbqE bw (srLookupQ (sr2LEvalF a u).jointVals u))
    (hinv : inv2 ≤ c2 * sr2lbqE bw ((a.vt : ℚ) : ℝ))
    (hAM : AMv ≤ KA * sr2lbqE bw (min (srLookupQ (sr2LEvalO a u v).jointVals u : ℝ)
      ((a.rho + a.xf : ℚ) : ℝ)))
    (hSO : SO ≤ KO * sr2lbqE bw (srLookupQ (sr2LEvalO a u v).sepVals u)) :
    Pt * PX * PZ * JF * (inv2 * AMv + SO) ≤
      KJ * (c2 * KA + KO) * sr2lbqE bw ((sr2LGains a (u, v)).1 : ℚ) := by
  have hb : (0 : ℝ) ≤ bw := Nat.cast_nonneg _
  set Fe := sr2LEvalF a u
  set Oe := sr2LEvalO a u v
  have hE := sr2lbqE_pos (bw : ℝ)
  have hin : inv2 * AMv + SO ≤ (c2 * KA + KO) *
      sr2lbqE bw (min ((a.vt : ℚ) + min (srLookupQ Oe.jointVals u : ℝ)
        ((a.rho + a.xf : ℚ) : ℝ)) (srLookupQ Oe.sepVals u : ℝ)) := by
    have e1 : inv2 * AMv ≤ (c2 * KA) * sr2lbqE bw ((a.vt : ℚ) +
        min (srLookupQ Oe.jointVals u : ℝ) ((a.rho + a.xf : ℚ) : ℝ)) := by
      rw [← sr2lbqE_mul]
      calc inv2 * AMv ≤ (c2 * sr2lbqE bw ((a.vt : ℚ) : ℝ)) * (KA * sr2lbqE bw
            (min (srLookupQ Oe.jointVals u : ℝ) ((a.rho + a.xf : ℚ) : ℝ))) :=
            mul_le_mul hinv hAM hAM0 (mul_nonneg hc2 (hE _).le)
        _ = _ := by ring
    have := sr2lbq_two_le hb (mul_nonneg hc2 hKA) hKO
      (x := ((a.vt : ℚ) : ℝ) + min (srLookupQ Oe.jointVals u : ℝ) ((a.rho + a.xf : ℚ) : ℝ))
      (y := (srLookupQ Oe.sepVals u : ℝ))
    linarith
  have hcnt : Pt * PX * PZ ≤
      sr2lbqE bw (-((a.t : ℚ) : ℝ) + -(a.k - a.y - a.t - a.z : ℚ) + -(a.z : ℝ)) := by
    rw [← sr2lbqE_mul, ← sr2lbqE_mul]
    have hX' : PX ≤ sr2lbqE bw (-((a.k - a.y - a.t - a.z : ℚ) : ℝ)) := hX
    exact mul_le_mul (mul_le_mul ht hX' hPX0 (hE _).le) hZ hPZ0
      (mul_nonneg (hE _).le (hE _).le)
  have hq : (sr2LGains a (u, v)).1 ≤ srLookupQ Fe.jointVals u + a.y +
      min (a.vt + min (srLookupQ Oe.jointVals u) (a.rho + a.xf)) (srLookupQ Oe.sepVals u) -
        a.k := by
    have := sr2lbq_main_le_jo (a := a) Fe Oe u
    show sr2LMain a Fe Oe u - a.k ≤ _
    linarith
  have hqR : ((sr2LGains a (u, v)).1 : ℝ) ≤ (-((a.t : ℚ) : ℝ) + -(a.k - a.y - a.t - a.z : ℚ) +
      -(a.z : ℝ)) + (srLookupQ Fe.jointVals u : ℝ) +
      min (((a.vt : ℚ) : ℝ) + min (srLookupQ Oe.jointVals u : ℝ) ((a.rho + a.xf : ℚ) : ℝ))
        (srLookupQ Oe.sepVals u : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hq
    push_cast at this ⊢
    linarith
  calc _ ≤ sr2lbqE bw (-((a.t : ℚ) : ℝ) + -(a.k - a.y - a.t - a.z : ℚ) + -(a.z : ℝ)) *
          (KJ * sr2lbqE bw (srLookupQ Fe.jointVals u)) *
        ((c2 * KA + KO) * sr2lbqE bw (min ((a.vt : ℚ) + min (srLookupQ Oe.jointVals u : ℝ)
            ((a.rho + a.xf : ℚ) : ℝ)) (srLookupQ Oe.sepVals u : ℝ))) := by
        refine mul_le_mul (mul_le_mul hcnt hJF hJF0 (hE _).le) hin
          (add_nonneg (mul_nonneg hinv0 hAM0) hSO0)
          (mul_nonneg (hE _).le (mul_nonneg hKJ (hE _).le))
    _ = KJ * (c2 * KA + KO) *
          sr2lbqE bw ((-((a.t : ℚ) : ℝ) + -(a.k - a.y - a.t - a.z : ℚ) + -(a.z : ℝ)) +
            (srLookupQ Fe.jointVals u : ℝ) +
            min (((a.vt : ℚ) : ℝ) + min (srLookupQ Oe.jointVals u : ℝ)
              ((a.rho + a.xf : ℚ) : ℝ)) (srLookupQ Oe.sepVals u : ℝ)) := by
        rw [← sr2lbqE_mul3]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sr2lbqE_anti hb hqR)
          (mul_nonneg hKJ (add_nonneg (mul_nonneg hc2 hKA) hKO))

/-- **Pure class block factor**, abstract constants. -/
theorem sr2hrqb_pure_abs (u v : ℚ) {Pt PZ inv2 APv SO c2 KP KO : ℝ}
    (_hPt0 : 0 ≤ Pt) (hPZ0 : 0 ≤ PZ) (hinv0 : 0 ≤ inv2) (hAP0 : 0 ≤ APv) (hSO0 : 0 ≤ SO)
    (hc2 : 0 ≤ c2) (hKP : 0 ≤ KP) (hKO : 0 ≤ KO)
    (ht : Pt ≤ sr2lbqE bw (-(a.t : ℝ))) (hZ : PZ ≤ sr2lbqE bw (-(a.z : ℝ)))
    (hinv : inv2 ≤ c2 * sr2lbqE bw ((a.vt : ℚ) : ℝ))
    (hAP : APv ≤ KP * sr2lbqE bw (min (srLookupQ (sr2LEvalO a u v).jointVals v : ℝ) (a.rho : ℝ)))
    (hSO : SO ≤ KO * sr2lbqE bw (srLookupQ (sr2LEvalO a u v).sepVals v)) :
    Pt * PZ * (inv2 * APv + SO) ≤ (c2 * KP + KO) * sr2lbqE bw ((sr2LGains a (u, v)).2 : ℚ) := by
  have hb : (0 : ℝ) ≤ bw := Nat.cast_nonneg _
  set Oe := sr2LEvalO a u v
  have hE := sr2lbqE_pos (bw : ℝ)
  have hin : inv2 * APv + SO ≤ (c2 * KP + KO) *
      sr2lbqE bw (min ((a.vt : ℚ) + min (srLookupQ Oe.jointVals v : ℝ) (a.rho : ℝ))
        (srLookupQ Oe.sepVals v : ℝ)) := by
    have e1 : inv2 * APv ≤ (c2 * KP) * sr2lbqE bw ((a.vt : ℚ) +
        min (srLookupQ Oe.jointVals v : ℝ) (a.rho : ℝ)) := by
      rw [← sr2lbqE_mul]
      calc inv2 * APv ≤ (c2 * sr2lbqE bw ((a.vt : ℚ) : ℝ)) * (KP * sr2lbqE bw
            (min (srLookupQ Oe.jointVals v : ℝ) (a.rho : ℝ))) :=
            mul_le_mul hinv hAP hAP0 (mul_nonneg hc2 (hE _).le)
        _ = _ := by ring
    have := sr2lbq_two_le hb (mul_nonneg hc2 hKP) hKO
      (x := ((a.vt : ℚ) : ℝ) + min (srLookupQ Oe.jointVals v : ℝ) (a.rho : ℝ))
      (y := (srLookupQ Oe.sepVals v : ℝ))
    linarith
  have hcnt : Pt * PZ ≤ sr2lbqE bw (-((a.t : ℚ) : ℝ) + -(a.z : ℝ)) := by
    rw [← sr2lbqE_mul]
    exact mul_le_mul ht hZ hPZ0 (hE _).le
  have hqR : ((sr2LGains a (u, v)).2 : ℝ) ≤ (-((a.t : ℚ) : ℝ) + -(a.z : ℝ)) +
      min (((a.vt : ℚ) : ℝ) + min (srLookupQ Oe.jointVals v : ℝ) (a.rho : ℝ))
        (srLookupQ Oe.sepVals v : ℝ) := by
    have e : (sr2LGains a (u, v)).2 = min (srLookupQ Oe.sepVals v)
        (a.vt + min (srLookupQ Oe.jointVals v) a.rho) - a.z - a.t := rfl
    rw [e, min_comm]
    push_cast
    linarith
  calc _ ≤ sr2lbqE bw (-((a.t : ℚ) : ℝ) + -(a.z : ℝ)) *
        ((c2 * KP + KO) * sr2lbqE bw (min ((a.vt : ℚ) + min (srLookupQ Oe.jointVals v : ℝ)
            (a.rho : ℝ)) (srLookupQ Oe.sepVals v : ℝ))) :=
        mul_le_mul hcnt hin (add_nonneg (mul_nonneg hinv0 hAP0) hSO0) (hE _).le
    _ = (c2 * KP + KO) * sr2lbqE bw ((-((a.t : ℚ) : ℝ) + -(a.z : ℝ)) +
            min (((a.vt : ℚ) : ℝ) + min (srLookupQ Oe.jointVals v : ℝ) (a.rho : ℝ))
              (srLookupQ Oe.sepVals v : ℝ)) :=
        sr2lbqE_mul2 _ _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (sr2lbqE_anti hb hqR)
          (add_nonneg (mul_nonneg hc2 hKP) hKO)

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
# Root `Bq` with floored widths: roundings and equal-key values (`ModSr2HubRootMomBqRt`)

Prefix `sr2hrqb`. Floored versions (`W = ⌊bw q⌋`, `bw q − 1 ≤ W ≤ bw q`) of the roundings of
`ModSr2LayAffineKindTestsBqBlk`, each losing a constant factor:

* `2^W ≤ E(−q)`, `2^{-W} ≤ 2 E(q)`, `17^{-clog₁₇ 2^W} ≤ 2 E(q)`, `17^{-log₁₇ 2^W} ≤ 34 E(q)`,
  `17^{log₁₇ 2^W} ≤ E(−q)`;
* `sr2hrqb_AM_le`: `C Π θJ + 17^{-(ρ+nJ)} ≤ (C K_J + 68) E(min(O.joint, ρ+xf))`;
* `sr2hrqb_AP_le`: `C Π θJ + 17^{-ρ} ≤ (C K_J + 2) E(min(O.joint, ρ))`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2hrqb_two_W_le (bw : ℕ) {q : ℚ} (hq : 0 ≤ q) :
    (2 : ℝ) ^ sr2lakrW bw q ≤ sr2lbqE bw (-(q : ℝ)) := by
  unfold sr2lbqE
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [sr2hrqb_W_le bw hq])

theorem sr2hrqb_inv_W_le (bw : ℕ) (q : ℚ) :
    (2 : ℝ)⁻¹ ^ sr2lakrW bw q ≤ 2 * sr2lbqE bw (q : ℝ) := by
  unfold sr2lbqE
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  have h := sr2hrqb_W_ge bw q
  calc (2 : ℝ) ^ (-((sr2lakrW bw q : ℕ) : ℝ)) ≤ (2 : ℝ) ^ ((1 : ℝ) + -((bw : ℝ) * (q : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 2 * (2 : ℝ) ^ (-((bw : ℝ) * (q : ℝ))) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]

theorem sr2hrqb_clog_le (bw : ℕ) (q : ℚ) :
    (1 : ℝ) / (17 : ℝ) ^ (Nat.clog 17 (2 ^ sr2lakrW bw q)) ≤ 2 * sr2lbqE bw (q : ℝ) := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 17) (2 ^ sr2lakrW bw q)
  have h' : ((2 : ℝ) ^ sr2lakrW bw q) ≤ (17 : ℝ) ^ (Nat.clog 17 (2 ^ sr2lakrW bw q)) := by
    exact_mod_cast h
  refine le_trans ?_ (sr2hrqb_inv_W_le bw q)
  rw [inv_pow, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) h'

theorem sr2hrqb_log_inv_le (bw : ℕ) (q : ℚ) :
    (1 : ℝ) / (17 : ℝ) ^ (Nat.log 17 (2 ^ sr2lakrW bw q)) ≤ 34 * sr2lbqE bw (q : ℝ) := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 17) (2 ^ sr2lakrW bw q)
  have h' : ((2 : ℝ) ^ sr2lakrW bw q) ≤ 17 * (17 : ℝ) ^ (Nat.log 17 (2 ^ sr2lakrW bw q)) := by
    have : ((2 ^ sr2lakrW bw q : ℕ) : ℝ) ≤ ((17 ^ (Nat.log 17 (2 ^ sr2lakrW bw q) + 1) : ℕ) : ℝ) := by
      exact_mod_cast h.le
    push_cast at this; rw [pow_succ] at this; linarith
  have hp : (0 : ℝ) < (17 : ℝ) ^ (Nat.log 17 (2 ^ sr2lakrW bw q)) := by positivity
  have h2 := sr2hrqb_inv_W_le bw q
  rw [inv_pow] at h2
  have h3 : (1 : ℝ) / (17 : ℝ) ^ (Nat.log 17 (2 ^ sr2lakrW bw q)) ≤
      17 * ((2 : ℝ) ^ sr2lakrW bw q)⁻¹ := by
    rw [div_le_iff₀ hp]
    have h2p : (0 : ℝ) < (2 : ℝ) ^ sr2lakrW bw q := by positivity
    calc (1 : ℝ) = ((2 : ℝ) ^ sr2lakrW bw q)⁻¹ * (2 : ℝ) ^ sr2lakrW bw q := by field_simp
      _ ≤ ((2 : ℝ) ^ sr2lakrW bw q)⁻¹ * (17 * (17 : ℝ) ^ (Nat.log 17 (2 ^ sr2lakrW bw q))) :=
          mul_le_mul_of_nonneg_left h' (by positivity)
      _ = _ := by ring
  linarith

theorem sr2hrqb_pow_log_le (bw : ℕ) {q : ℚ} (hq : 0 ≤ q) :
    (17 : ℝ) ^ (Nat.log 17 (2 ^ sr2lakrW bw q)) ≤ sr2lbqE bw (-(q : ℝ)) := by
  refine le_trans ?_ (sr2hrqb_two_W_le bw hq)
  exact_mod_cast Nat.pow_log_le_self 17 (by positivity)

/-- **Equal-key main value, floored.** -/
theorem sr2hrqb_AM_le (tab : Sr2lktTab) (bw : ℕ) (a : Sr2Affine) (scales : List (ℚ × List ℚ))
    (powers : List ℚ) {u : ℚ} (hu : u ∈ powers) {C : ℚ} (hC : 0 ≤ C)
    (hm : ∀ s ∈ a.O.sites, 0 ≤ s.2)
    (htab : tab.oM = sr2lakrMasks bw a.O.sites)
    (hrho : tab.rho = Nat.clog 17 (2 ^ sr2lakrW bw a.rho))
    (hnJ : tab.nJ = Nat.log 17 (2 ^ sr2lakrW bw a.xf)) :
    ((C * ∏ q, sr2lktThQ (sr2lktMsk tab q) u + 1 / 17 ^ (tab.rho + tab.nJ) : ℚ) : ℝ) ≤
      ((C : ℝ) * sr2hrqbKJ a.O.sites u + 68) * sr2lbqE bw
        (min (srLookupQ (srEvalMaskSection 17 a.O.sites scales powers).jointVals u : ℝ)
          ((a.rho + a.xf : ℚ) : ℝ)) := by
  have hb : (0 : ℝ) ≤ bw := Nat.cast_nonneg _
  have hC' : (0 : ℝ) ≤ C := by exact_mod_cast hC
  have h1 : ((∏ q, sr2lktThQ (sr2lktMsk tab q) u : ℚ) : ℝ) ≤ sr2hrqbKJ a.O.sites u *
      sr2lbqE bw (srLookupQ (srEvalMaskSection 17 a.O.sites scales powers).jointVals u) := by
    push_cast
    have h := sr2lbq_prod_getD tab.oM (fun r => ((sr2lktThQ r u : ℚ) : ℝ))
    have e : ∏ q : Fin tab.nO, ((sr2lktThQ (sr2lktMsk tab q) u : ℚ) : ℝ) =
        ∏ q : Fin tab.oM.length, ((sr2lktThQ (tab.oM.getD q.val 0) u : ℚ) : ℝ) := rfl
    rw [e, h, htab]
    exact sr2hrqb_thQ_list_le bw a.O.sites scales powers hu hm
  have h2 : ((1 / 17 ^ (tab.rho + tab.nJ) : ℚ) : ℝ) ≤ 68 * sr2lbqE bw ((a.rho + a.xf : ℚ) : ℝ) := by
    push_cast
    rw [pow_add, show (1 : ℝ) / (17 ^ tab.rho * 17 ^ tab.nJ) =
      1 / 17 ^ tab.rho * (1 / 17 ^ tab.nJ) by ring, hrho, hnJ]
    have e1 := sr2hrqb_clog_le bw a.rho
    have e2 := sr2hrqb_log_inv_le bw a.xf
    have e3 : sr2lbqE bw ((a.rho : ℝ) + (a.xf : ℝ)) = sr2lbqE bw (a.rho : ℝ) * sr2lbqE bw (a.xf : ℝ) :=
      (sr2lbqE_mul _ _ _).symm
    rw [e3]
    calc 1 / (17 : ℝ) ^ Nat.clog 17 (2 ^ sr2lakrW bw a.rho) *
          (1 / (17 : ℝ) ^ Nat.log 17 (2 ^ sr2lakrW bw a.xf))
        ≤ (2 * sr2lbqE bw (a.rho : ℝ)) * (34 * sr2lbqE bw (a.xf : ℝ)) :=
          mul_le_mul e1 e2 (by positivity) (by have := sr2lbqE_pos (bw : ℝ) (a.rho : ℝ); linarith)
      _ = _ := by ring
  have hKJ := sr2hrqbKJ_nonneg a.O.sites u
  have := sr2lbq_two_le hb (mul_nonneg hC' hKJ) (by norm_num : (0 : ℝ) ≤ 68)
    (x := (srLookupQ (srEvalMaskSection 17 a.O.sites scales powers).jointVals u : ℝ))
    (y := ((a.rho + a.xf : ℚ) : ℝ))
  have hp : (0 : ℝ) ≤ ∏ q, ((sr2lktThQ (sr2lktMsk tab q) u : ℚ) : ℝ) :=
    prod_nonneg fun q _ => sr2lbq_thQ_nonneg _ _
  push_cast at h1 h2 this ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 hC']

/-- **Equal-key pure value, floored.** -/
theorem sr2hrqb_AP_le (tab : Sr2lktTab) (bw : ℕ) (a : Sr2Affine) (scales : List (ℚ × List ℚ))
    (powers : List ℚ) {u : ℚ} (hu : u ∈ powers) {C : ℚ} (hC : 0 ≤ C)
    (hm : ∀ s ∈ a.O.sites, 0 ≤ s.2)
    (htab : tab.oM = sr2lakrMasks bw a.O.sites)
    (hrho : tab.rho = Nat.clog 17 (2 ^ sr2lakrW bw a.rho)) :
    ((C * ∏ q, sr2lktThQ (sr2lktMsk tab q) u + 1 / 17 ^ tab.rho : ℚ) : ℝ) ≤
      ((C : ℝ) * sr2hrqbKJ a.O.sites u + 2) * sr2lbqE bw
        (min (srLookupQ (srEvalMaskSection 17 a.O.sites scales powers).jointVals u : ℝ)
          (a.rho : ℝ)) := by
  have hb : (0 : ℝ) ≤ bw := Nat.cast_nonneg _
  have hC' : (0 : ℝ) ≤ C := by exact_mod_cast hC
  have h1 : ((∏ q, sr2lktThQ (sr2lktMsk tab q) u : ℚ) : ℝ) ≤ sr2hrqbKJ a.O.sites u *
      sr2lbqE bw (srLookupQ (srEvalMaskSection 17 a.O.sites scales powers).jointVals u) := by
    push_cast
    have h := sr2lbq_prod_getD tab.oM (fun r => ((sr2lktThQ r u : ℚ) : ℝ))
    have e : ∏ q : Fin tab.nO, ((sr2lktThQ (sr2lktMsk tab q) u : ℚ) : ℝ) =
        ∏ q : Fin tab.oM.length, ((sr2lktThQ (tab.oM.getD q.val 0) u : ℚ) : ℝ) := rfl
    rw [e, h, htab]
    exact sr2hrqb_thQ_list_le bw a.O.sites scales powers hu hm
  have h2 : ((1 / 17 ^ tab.rho : ℚ) : ℝ) ≤ 2 * sr2lbqE bw (a.rho : ℝ) := by
    push_cast; rw [hrho]; exact sr2hrqb_clog_le bw a.rho
  have hKJ := sr2hrqbKJ_nonneg a.O.sites u
  have := sr2lbq_two_le hb (mul_nonneg hC' hKJ) (by norm_num : (0 : ℝ) ≤ 2)
    (x := (srLookupQ (srEvalMaskSection 17 a.O.sites scales powers).jointVals u : ℝ))
    (y := (a.rho : ℝ))
  have hp : (0 : ℝ) ≤ ∏ q, ((sr2lktThQ (sr2lktMsk tab q) u : ℚ) : ℝ) :=
    prod_nonneg fun q _ => sr2lbq_thQ_nonneg _ _
  push_cast at h1 h2 this ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 hC']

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
# W16(a) affine kind RAM, REL: the fill loop (`ModSr2LayAffineKindRamRelL`)

Prefix `sr2lake5l`. A copy of `sr2lakrfx_meets` (ModSr2LayAffineKindRamFrX) with args
`[FR, LAY, O, PB, n]` and expression environment `[FR, LAY, O, i, PB]`:

    O[i] := sr2lnkrexEv ν e [FR, LAY, O, i, PB]      (i < n)

by calling the expression procedure `sr2lnkrexBody 5 4 iDiv iPow iLog e` at `iE` once per entry.
`PB ≥ O + n` is the expression's scratch block. Time `sr2lake5lT n tE = n (tE + 120) + 10`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The fill procedure. Locals: `0 FR, 1 LAY, 2 O, 3 PB, 4 n, 5 i, 6 x`. -/
def sr2lake5lFill (iE : ℕ) : Stmt :=
  Stmt.for 5 (v 4)
    (.call iE [v 0, v 1, v 2, v 5, v 3] 6 ;; .store (v 2 +' v 5) (v 6))

/-- Time of the fill procedure. -/
def sr2lake5lT (n tE : ℕ) : ℕ := n * (tE + 120) + 10

/-- The environment of entry `i`. -/
def sr2lake5lEnv (FR LAY O PB i : ℕ) : List ℕ := [FR, LAY, O, i, PB]

set_option maxHeartbeats 4000000 in
/-- **The fill procedure meets** its contract. -/
theorem sr2lake5l_fill {lim : Limits} {P : Program} {p iE iDiv iPow iLog d D : ℕ}
    {e : Sr2lnkrexE} (hp : P[p]? = some (sr2lake5lFill iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 4 iDiv iPow iLog e))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {FR LAY O PB n tE : ℕ} {f : ℕ → ℕ}
    (hOP : O + n ≤ PB) (hD : 5 + sr2lnkrexDep e ≤ D) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hval : ∀ i < n, ∀ ν : ℕ → ℤ, Sr2lakrfxAg μ ν O n PB →
      Sr2lnkrexG lim.word lim.space PB D ν e (sr2lake5lEnv FR LAY O PB i) (f i) tE) :
    Meets lim P p d [(FR : ℤ), (LAY : ℤ), (O : ℤ), (PB : ℤ), (n : ℤ)] μ (sr2lake5lT n tE)
      (fun _ μ' => (∀ i < n, μ' (O + i) = (f i : ℤ)) ∧
        ∀ a < PB, (a < O ∨ O + n ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lake5lFill sr2lake5lT
  have hn : n ≤ lim.space := by omega
  refine Ends.for (fun j σ => ∃ (x : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame [(FR : ℤ), (LAY : ℤ), (O : ℤ),
      (PB : ℤ), (n : ℤ), (j : ℤ), x], μ'⟩ ∧ ∀ a < PB, μ' a = sr2lkrftM μ O f j a) n
      (tE + 105) ?start ?round ?done ?bound
    (by omega) (by simp only [Expr.cost]; nlinarith)
  case start =>
    refine ⟨0, μ, ?_, fun a _ => ?_⟩
    · simp only [State.mk.injEq, and_true]
      funext i
      simp only [frame, Function.update_apply]
      rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp
    · simp [sr2lkrftM]
  case bound =>
    rintro j σ - - ⟨x, μ', rfl, -⟩
    simp
  case done =>
    rintro σ - ⟨x, μ', rfl, hM⟩
    refine ⟨fun i hi => ?_, fun a ha ha' => ?_⟩
    · show μ' (O + i) = _
      rw [hM _ (by omega)]
      simp only [sr2lkrftM]
      rw [if_pos (by omega), show O + i - O = i by omega]
    · show μ' a = _
      rw [hM _ ha]
      simp only [sr2lkrftM]
      rw [if_neg (by omega)]
  case round =>
    rintro j σ hj - ⟨x, μ', rfl, hM⟩
    have hag : Sr2lakrfxAg μ
        (sr2lnkrtEdIn PB [(FR : ℤ), (LAY : ℤ), (O : ℤ), (j : ℤ), (PB : ℤ)] μ') O n PB := by
      intro a ha hout
      have e1 : sr2lnkrtEdIn PB [(FR : ℤ), (LAY : ℤ), (O : ℤ), (j : ℤ), (PB : ℤ)] μ' a = μ' a := by
        unfold sr2lnkrtEdIn sr2lnkrtEdInN; rw [if_neg (by simp; omega)]
      rw [e1, hM a ha]
      simp only [sr2lkrftM]; rw [if_neg (by omega)]
    have hG := hval j hj _ hag
    have henv : ([(FR : ℤ), (LAY : ℤ), (O : ℤ), (j : ℤ), (PB : ℤ)] : List ℤ).map Int.toNat =
        sr2lake5lEnv FR LAY O PB j := by
      simp [sr2lake5lEnv]
    have hcall := sr2lnkrex_meets (lim := lim) (P := P) (dp := d + 1) (p := iE) (na := 5) (pb := 4)
      (PB := PB) (D := D) (e := e)
      (args := [(FR : ℤ), (LAY : ℤ), (O : ℤ), (j : ℤ), (PB : ℤ)]) (μ := μ') hE hdiv hpow hlog rfl
      (by omega) (by simp) hD hsp hsw hd
      (by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> positivity)
      (by rw [henv]; exact hG.2.1)
    rw [henv, hG.1] at hcall
    have hT := hG.2.2
    refine (hcall.mono (T' := 10 * 5 + tE + 10) (by omega) (fun _ _ h => h)) |> fun hc => ?_
    light_call hc with r μ'' ⟨rfl, hm⟩
    have hfj : ((f j : ℕ) : ℤ) ≤ lim.word := hG.le
    light_store (O + j) ((f j : ℕ) : ℤ)
    refine ⟨by simp, ((f j : ℕ) : ℤ), Function.update μ'' (O + j) ((f j : ℕ) : ℤ), ?_, ?_⟩
    · simp only [State.mk.injEq, and_true]
      funext i
      simp only [frame, Function.update_apply]
      rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp
    · intro a ha
      rw [← sr2lkrft_M_succ]
      simp only [Function.update_apply]
      split_ifs with h
      · rfl
      · rw [hm a ha, hM a ha]

/-! ## The top procedure -/

/-- The top procedure (args `[FR, LAY, O]`): `n := eN(FR, LAY, O, 0, O)`; fill with `PB = O + n`;
return `O + n`. Locals: `0 FR, 1 LAY, 2 O, 3 n, 4 junk`. -/
def sr2lake5lTop (iN iF : ℕ) : Stmt :=
  .call iN [v 0, v 1, v 2, k 0, v 2] 3 ;;
  .call iF [v 0, v 1, v 2, v 2 +' v 3, v 3] 4 ;;
  .set 0 (v 2 +' v 3)

/-- Time of the top procedure. -/
def sr2lake5lTT (n tN tE : ℕ) : ℕ := tN + sr2lake5lT n tE + 200

set_option maxHeartbeats 4000000 in
/-- **The top procedure meets** its contract. -/
theorem sr2lake5l_top {lim : Limits} {P : Program} {p iN iF iE iDiv iPow iLog d D : ℕ}
    {e eN : Sr2lnkrexE} (hp : P[p]? = some (sr2lake5lTop iN iF))
    (hF : P[iF]? = some (sr2lake5lFill iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 4 iDiv iPow iLog e))
    (hEN : P[iN]? = some (sr2lnkrexBody 5 4 iDiv iPow iLog eN))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {FR LAY O n tN tE : ℕ} {f : ℕ → ℕ}
    (hD : 5 + sr2lnkrexDep e ≤ D) (hDN : 5 + sr2lnkrexDep eN ≤ D)
    (hsp : O + n + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hN : ∀ ν : ℕ → ℤ, (∀ a < O, ν a = μ a) →
      Sr2lnkrexG lim.word lim.space O D ν eN (sr2lake5lEnv FR LAY O O 0) n tN)
    (hval : ∀ i < n, ∀ ν : ℕ → ℤ, (∀ a < O, ν a = μ a) →
      Sr2lnkrexG lim.word lim.space (O + n) D ν e (sr2lake5lEnv FR LAY O (O + n) i) (f i) tE) :
    Meets lim P p d [(FR : ℤ), (LAY : ℤ), (O : ℤ)] μ (sr2lake5lTT n tN tE)
      (fun res μ' => res = ((O + n : ℕ) : ℤ) ∧ (∀ i < n, μ' (O + i) = (f i : ℤ)) ∧
        ∀ a < O, μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lake5lTop sr2lake5lTT
  have hOn : ((O + n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : O + n ≤ lim.space)) hsw
  have hO : (O : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : O ≤ lim.space)) hsw
  have hn : (n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : n ≤ lim.space)) hsw
  -- the size expression
  set args1 : List ℤ := [(FR : ℤ), (LAY : ℤ), (O : ℤ), ((0 : ℕ) : ℤ), (O : ℤ)] with hargs1
  have hout1 : ∀ a < O, sr2lnkrtEdIn O args1 μ a = μ a := by
    intro a ha; unfold sr2lnkrtEdIn sr2lnkrtEdInN; rw [if_neg (by omega)]
  have hG1 := hN _ hout1
  have henv1 : args1.map Int.toNat = sr2lake5lEnv FR LAY O O 0 := by
    simp [hargs1, sr2lake5lEnv]
  have hc1 := sr2lnkrex_meets (lim := lim) (P := P) (dp := d + 1) (p := iN) (na := 5) (pb := 4)
    (PB := O) (D := D) (e := eN) (args := args1) (μ := μ) hEN hdiv hpow hlog rfl
    (by omega) (by simp [hargs1]) hDN (by omega) hsw (by omega)
    (by
      intro a ha
      simp only [hargs1, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> positivity)
    (by rw [henv1]; exact hG1.2.1)
  rw [henv1, hG1.1] at hc1
  have hc1' := hc1.mono (T' := 10 * 5 + tN + 10) (by have := hG1.2.2; omega) (fun _ _ h => h)
  simp only [hargs1, Nat.cast_zero] at hc1'
  light_call hc1' with r μ1 ⟨rfl, hm1⟩
  -- the fill
  have hc2 := sr2lake5l_fill (lim := lim) (P := P) (d := d + 1) (D := D) (FR := FR) (LAY := LAY)
    (O := O) (PB := O + n) (n := n) (tE := tE) (f := f) (μ := μ1) hF hE hdiv hpow hlog le_rfl hD
    hsp hsw (by omega)
    (fun i hi ν hag => hval i hi ν fun a ha => by
      rw [hag a (by omega) (Or.inl ha), hm1 a ha])
  simp only [Nat.cast_add] at hc2
  light_call hc2 with r2 μ2 ⟨h2a, h2b⟩
  light_set ((O : ℤ) + (n : ℤ))
  refine ⟨by push_cast; rfl, h2a, fun a ha => ?_⟩
  show μ2 a = μ a
  rw [h2b a (by omega) (Or.inl ha), hm1 a ha]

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
# W16(a) affine kind RAM, REL: position lists by blocks (`ModSr2LayAffineKindRamRelPos`)

Prefix `sr2lake5`. The position lists `sr2lagPos lay fixed src` are flattened over the blocks of
block-local lists `sr2lake5Loc ms src` (`(p, i)` pairs, depending only on the block's type). So
* entry `off β + r` of a position list is `(β, (Loc ms_β).getD r)` (`sr2lake5_pos_getD`);
* the index of `(β, x)` is `off β + (Loc ms_β).idxOf x` (`sr2lake5_pos_idxOf`);
where `off β` is the prefix offset `lay.off (·.fT) β` (etc.) of the layout record.
* `sr2lake5Find`: the block of an index, as the fold `acc ← (k < off j ? acc : j)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Flattened lists -/

theorem sr2lake5_flat_getD {α : Type*} (g : ℕ → List α) (d : α) {N β r : ℕ} (hβ : β < N)
    (hr : r < (g β).length) :
    ((List.range N).flatMap g).getD ((∑ i ∈ range β, (g i).length) + r) d = (g β).getD r d :=
  RamLib.getD_flatMap_range_off g hβ hr d

theorem sr2lake5_flat_idxOf {α : Type*} [BEq α] [LawfulBEq α] (g : ℕ → List α) {N β : ℕ} {x : α}
    (hβ : β < N) (hx : x ∈ g β) (hd : ∀ β' < N, β' ≠ β → x ∉ g β') :
    ((List.range N).flatMap g).idxOf x = (∑ i ∈ range β, (g i).length) + (g β).idxOf x := by
  induction N with
  | zero => omega
  | succ N ih =>
    have e : (List.range (N + 1)).flatMap g = (List.range N).flatMap g ++ g N := by
      rw [List.range_succ, List.flatMap_append]; simp
    rw [e]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hβ with h | rfl
    · have hm : x ∈ (List.range N).flatMap g := List.mem_flatMap.2 ⟨β, List.mem_range.2 h, hx⟩
      rw [List.idxOf_append_of_mem hm, ih h fun β' hβ' hne => hd β' (by omega) hne]
    · have hm : x ∉ (List.range β).flatMap g := by
        intro hm
        obtain ⟨β', hβ', hx'⟩ := List.mem_flatMap.1 hm
        exact hd β' (by have := List.mem_range.1 hβ'; omega)
          (by have := List.mem_range.1 hβ'; omega) hx'
      rw [List.idxOf_append_of_notMem hm, sr2lalp_flat_len]

theorem sr2lake5_idxOf_map_pair {β : Type*} [BEq β] [LawfulBEq β] (b : ℕ) (l : List β) (x : β) :
    (l.map fun y => (b, y)).idxOf (b, x) = l.idxOf x := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases h : y = x
    · subst h; simp
    · -- explicit `beq` facts: on Lean v4.33.1 `simp [h, ih]` does not rewrite `(b, y) == (b, x)`
      have h1 : ((b, y) == (b, x)) = false := beq_eq_false_iff_ne.2 (by simp [h])
      have h2 : (y == x) = false := beq_eq_false_iff_ne.2 h
      rw [h1, h2, ih]

/-! ## 2. Block-local lists -/

/-- The block-local positions `(p, i)` of masks `ms`, of kind `src`. -/
def sr2lake5Loc (ms : List ℕ) (src : Bool) : List (ℕ × ℕ) :=
  (List.range ms.length).flatMap fun p => (sr2lalpS src (ms.getD p 0)).map fun i => (p, i)

theorem sr2lake5_gen_eq (N : ℕ) (ms : ℕ → List ℕ) (src : Bool) :
    sr2lalpGen N ms src = (List.range N).flatMap fun β => (sr2lake5Loc (ms β) src).map
      fun x => (β, x) := by
  unfold sr2lalpGen sr2lake5Loc
  congr 1; funext β
  rw [List.map_flatMap]
  congr 1; funext p
  simp [List.map_map]

theorem sr2lake5_loc_mem (ms : List ℕ) (src : Bool) (p i : ℕ) :
    (p, i) ∈ sr2lake5Loc ms src ↔
      p < ms.length ∧ i < 17 ∧ ((ms.getD p 0).testBit i == src) = true := by
  unfold sr2lake5Loc sr2lalpS
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨p', hp, i', ⟨hi, hb⟩, rfl, rfl⟩
    exact ⟨hp, hi, hb⟩
  · rintro ⟨hp, hi, hb⟩
    exact ⟨p, hp, i, ⟨hi, hb⟩, rfl, rfl⟩

theorem sr2lake5_loc_len (ms : List ℕ) (src : Bool) :
    (sr2lake5Loc ms src).length = ∑ p ∈ range ms.length, (sr2lalpS src (ms.getD p 0)).length := by
  unfold sr2lake5Loc; rw [sr2lalp_flat_len]; simp

theorem sr2lake5_loc_len_src (ms : List ℕ) :
    (sr2lake5Loc ms true).length = (ms.map Sr2lakTy.pop).sum := by
  rw [sr2lake5_loc_len, ← sr2lalp_slotS_len, sr2lalp_slotS _ le_rfl]

theorem sr2lake5_loc_len_tgt (ms : List ℕ) :
    (sr2lake5Loc ms false).length = 17 * ms.length - (ms.map Sr2lakTy.pop).sum := by
  rw [sr2lake5_loc_len, ← sr2lalp_slotT_len, sr2lalp_slotT _ le_rfl]

/-- Entries of a local list are valid pairs. -/
theorem sr2lake5_loc_get (ms : List ℕ) (src : Bool) {r : ℕ} (hr : r < (sr2lake5Loc ms src).length) :
    (sr2lake5Loc ms src).getD r (0, 0) ∈ sr2lake5Loc ms src := by
  rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr

/-! ## 3. Generic position lists by blocks -/

/-- The block offsets of a generic position list. -/
def sr2lake5Off (ms : ℕ → List ℕ) (src : Bool) (β : ℕ) : ℕ :=
  ∑ i ∈ range β, (sr2lake5Loc (ms i) src).length

theorem sr2lake5_gen_getD (ms : ℕ → List ℕ) (src : Bool) {N β r : ℕ} (hβ : β < N)
    (hr : r < (sr2lake5Loc (ms β) src).length) :
    (sr2lalpGen N ms src).getD (sr2lake5Off ms src β + r) (0, 0, 0) =
      (β, (sr2lake5Loc (ms β) src).getD r (0, 0)) := by
  rw [sr2lake5_gen_eq]
  have := sr2lake5_flat_getD (fun β => (sr2lake5Loc (ms β) src).map fun x => (β, x)) (0, 0, 0) hβ
    (r := r) (by rw [List.length_map]; exact hr)
  simp only [List.length_map] at this
  unfold sr2lake5Off
  rw [this, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hr),
    List.getD_eq_getElem _ _ hr, List.getElem_map]

theorem sr2lake5_gen_idxOf (ms : ℕ → List ℕ) (src : Bool) {N β : ℕ} {x : ℕ × ℕ} (hβ : β < N)
    (hx : x ∈ sr2lake5Loc (ms β) src) :
    (sr2lalpGen N ms src).idxOf (β, x) = sr2lake5Off ms src β + (sr2lake5Loc (ms β) src).idxOf x := by
  rw [sr2lake5_gen_eq]
  have := sr2lake5_flat_idxOf (fun β => (sr2lake5Loc (ms β) src).map fun x => (β, x)) (x := (β, x))
    hβ (List.mem_map.2 ⟨x, hx, rfl⟩) (fun β' _ hne hm => by
      obtain ⟨y, -, hy⟩ := List.mem_map.1 hm
      exact hne (Prod.mk.inj hy).1)
  simp only [List.length_map] at this
  rw [this, sr2lake5_idxOf_map_pair]
  rfl

/-! ## 4. The layout's position lists -/

section Lay

variable (lay : Sr2lakLay)

theorem sr2lake5_lenFT (β : ℕ) : (sr2lake5Loc (lay.ty β).fM false).length = (lay.ty β).fT := by
  rw [sr2lake5_loc_len_tgt]; rfl
theorem sr2lake5_lenFS (β : ℕ) : (sr2lake5Loc (lay.ty β).fM true).length = (lay.ty β).fS := by
  rw [sr2lake5_loc_len_src]; rfl
theorem sr2lake5_lenOT (β : ℕ) : (sr2lake5Loc (lay.ty β).oM false).length = (lay.ty β).oT := by
  rw [sr2lake5_loc_len_tgt]; rfl
theorem sr2lake5_lenOS (β : ℕ) : (sr2lake5Loc (lay.ty β).oM true).length = (lay.ty β).oS := by
  rw [sr2lake5_loc_len_src]; rfl

theorem sr2lake5_offFT (β : ℕ) : sr2lake5Off (fun β => (lay.ty β).fM) false β = lay.off (·.fT) β :=
  Finset.sum_congr rfl fun i _ => sr2lake5_lenFT lay i
theorem sr2lake5_offFS (β : ℕ) : sr2lake5Off (fun β => (lay.ty β).fM) true β = lay.off (·.fS) β :=
  Finset.sum_congr rfl fun i _ => sr2lake5_lenFS lay i
theorem sr2lake5_offOT (β : ℕ) : sr2lake5Off (fun β => (lay.ty β).oM) false β = lay.off (·.oT) β :=
  Finset.sum_congr rfl fun i _ => sr2lake5_lenOT lay i
theorem sr2lake5_offOS (β : ℕ) : sr2lake5Off (fun β => (lay.ty β).oM) true β = lay.off (·.oS) β :=
  Finset.sum_congr rfl fun i _ => sr2lake5_lenOS lay i

/-- The masks of a section. -/
def sr2lake5Ms (fixed : Bool) (β : ℕ) : List ℕ := if fixed then (lay.ty β).fM else (lay.ty β).oM

/-- The offset field of a section and kind. -/
def sr2lake5OffL (fixed src : Bool) (β : ℕ) : ℕ :=
  match fixed, src with
  | true, false => lay.off (·.fT) β
  | true, true => lay.off (·.fS) β
  | false, false => lay.off (·.oT) β
  | false, true => lay.off (·.oS) β

theorem sr2lake5_pos_gen (fixed src : Bool) :
    sr2lagPos lay fixed src = sr2lalpGen lay.nB (sr2lake5Ms lay fixed) src := by
  cases fixed <;> rfl

theorem sr2lake5_off_eq (fixed src : Bool) (β : ℕ) :
    sr2lake5Off (sr2lake5Ms lay fixed) src β = sr2lake5OffL lay fixed src β := by
  cases fixed <;> cases src
  · exact sr2lake5_offOT lay β
  · exact sr2lake5_offOS lay β
  · exact sr2lake5_offFT lay β
  · exact sr2lake5_offFS lay β

/-- **Entry `off β + r` of a position list.** -/
theorem sr2lake5_pos_getD (fixed src : Bool) {β r : ℕ} (hβ : β < lay.nB)
    (hr : r < (sr2lake5Loc (sr2lake5Ms lay fixed β) src).length) :
    (sr2lagPos lay fixed src).getD (sr2lake5OffL lay fixed src β + r) (0, 0, 0) =
      (β, (sr2lake5Loc (sr2lake5Ms lay fixed β) src).getD r (0, 0)) := by
  rw [sr2lake5_pos_gen, ← sr2lake5_off_eq]
  exact sr2lake5_gen_getD _ src hβ hr

/-- **The index of a listed position.** -/
theorem sr2lake5_pos_idxOf (fixed src : Bool) {β : ℕ} {x : ℕ × ℕ} (hβ : β < lay.nB)
    (hx : x ∈ sr2lake5Loc (sr2lake5Ms lay fixed β) src) :
    (sr2lagPos lay fixed src).idxOf (β, x) =
      sr2lake5OffL lay fixed src β + (sr2lake5Loc (sr2lake5Ms lay fixed β) src).idxOf x := by
  rw [sr2lake5_pos_gen, ← sr2lake5_off_eq]
  exact sr2lake5_gen_idxOf _ src hβ hx

end Lay

/-! ## 5. Finding the block of an index -/

/-- The fold `acc ← (k < off j ? acc : j)` for `j < m`, from `acc = 0`. -/
def sr2lake5Find (off : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if k < off j then sr2lake5Find off k j else j

theorem sr2lake5_find_spec (off : ℕ → ℕ) (k : ℕ) (h0 : off 0 = 0) :
    ∀ m, 0 < m → sr2lake5Find off k m < m ∧ off (sr2lake5Find off k m) ≤ k ∧
      ∀ j, sr2lake5Find off k m < j → j < m → k < off j
  | 0, h => absurd h (lt_irrefl 0)
  | m + 1, _ => by
    simp only [sr2lake5Find]
    by_cases hk : k < off m
    · rw [if_pos hk]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [h0] at hk; omega
      · obtain ⟨h1, h2, h3⟩ := sr2lake5_find_spec off k h0 m hm
        refine ⟨by omega, h2, fun j hj hjm => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hjm with h | rfl
        · exact h3 j hj h
        · exact hk
    · rw [if_neg hk]
      exact ⟨by omega, by omega, fun j hj hjm => by omega⟩

/-- **The found block contains the index**: for a monotone offset function with `off 0 = 0`
and `k < off m`, the result `β` has `off β ≤ k < off (β + 1)`. -/
theorem sr2lake5_find_mem (off : ℕ → ℕ) {k m : ℕ} (h0 : off 0 = 0) (hk : k < off m) :
    sr2lake5Find off k m < m ∧ off (sr2lake5Find off k m) ≤ k ∧
      k < off (sr2lake5Find off k m + 1) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rw [h0] at hk; omega
    · exact h
  obtain ⟨h1, h2, h3⟩ := sr2lake5_find_spec off k h0 m hm
  refine ⟨h1, h2, ?_⟩
  rcases Nat.lt_or_ge (sr2lake5Find off k m + 1) m with h | h
  · exact h3 _ (by omega) h
  · rwa [show sr2lake5Find off k m + 1 = m by omega]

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
# W16(a) affine kind RAM, REL: the table entry in natural-number form (`ModSr2LayAffineKindRamRelMath`)

Prefix `sr2lake5`. The `F₁₇` quantities of the relative map are given by natural-number
representatives (`(r : ZMod 17) = value`), computed with `+ · / %` only:
* `sr2lake5ES`: `Σ_i E(s, i) · vec(dx)_i` (`sr2lake5_ES_cast`);
* `sr2lake5Vis`: the visible offset `sr2lagVis` (`sr2lake5_vis_cast`);
* `sr2lake5OH`: the hidden shift `sr2lagOH` at `(vec dx, vec dk)` (`sr2lake5_OH_cast`);
* `sr2lake5Kap`: the local key `sr2lagKap` (`sr2lake5_kap`).
The entry: `sr2lake5RelF`/`sr2lake5RelO` (block found by `sr2lake5Find`, local position from the
type's local list) equal `sr2lake4Rel` (`sr2lake5_relF`, `sr2lake5_relO`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Math

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-! ## 1. Digits and bits -/

/-- Base-17 digit `i` of `x`. -/
def sr2lake5XD (x i : ℕ) : ℕ := x / 17 ^ i % 17

/-- Bit `i` of `x` as a number. -/
def sr2lake5Bt (x i : ℕ) : ℕ := x / 2 ^ i % 2

theorem sr2lake5_bit_cast (x i : ℕ) :
    ((if x.testBit i then 1 else 0 : ZMod 17)) = ((sr2lake5Bt x i : ℕ) : ZMod 17) := by
  unfold sr2lake5Bt
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]


/-- `F17` value of digit `i`. -/
def sr2lake5D17 (i : ℕ) : ℕ := sr2lagD φ i % 17

/-! ## 2. The fixed shift `Σ E·vec(dx)` -/

/-- `Σ_{t < dX} E(s, t) · vec(dx)_t`. -/
def sr2lake5ES (s dx : ℕ) : ℕ :=
  ∑ t ∈ range lay.dX, sr2lake5D17 φ (s * lay.dX + t) * sr2lake5XD dx t

theorem sr2lake5_ES_cast (s dx : ℕ) :
    ((sr2lake5ES φ s dx : ℕ) : ZMod 17) =
      ∑ i : Fin lay.dX, sr2lagE φ s i * sr2lagVec lay.dX dx i := by
  unfold sr2lake5ES
  rw [← Fin.sum_univ_eq_sum_range]
  push_cast
  rfl

/-! ## 3. The hidden shift -/

/-- `P_β(r, col)`. -/
def sr2lake5PN (β r col : ℕ) : ℕ :=
  sr2lake5D17 φ (sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn + col)

/-- `J(x, 0)` at block `β`, chunk entry `c'`. -/
def sr2lake5JN (dx β c' : ℕ) : ℕ :=
  if lay.off (·.nJ) β + c' < lay.dX then sr2lake5XD dx (lay.off (·.nJ) β + c')
  else ∑ i ∈ range lay.dX,
    sr2lake5D17 φ (sr2lagOffT lay + (lay.off (·.nJ) β + c' - lay.dX) * lay.dX + i) *
      sr2lake5XD dx i

/-- `P_β(x, k, 0, 0)` at row `r`. -/
def sr2lake5PoN (dx dk β r : ℕ) : ℕ :=
  (∑ i ∈ range lay.dX, sr2lake5PN φ β r i * sr2lake5XD dx i) +
    ∑ i ∈ range lay.dZ, sr2lake5PN φ β r (lay.dX + i) * sr2lake5XD dk i

/-- Local input `c` of the hidden shift. -/
def sr2lake5HIn (dx dk β c : ℕ) : ℕ :=
  if c < (lay.ty β).ap then 0 else if c < (lay.ty β).ap + (lay.ty β).tp then 0
  else if c < (lay.ty β).ap + (lay.ty β).tp + (lay.ty β).nJ then
    sr2lake5JN φ dx β (c - (lay.ty β).ap - (lay.ty β).tp)
  else sr2lake5PoN φ dx dk β (c - (lay.ty β).ap - (lay.ty β).tp - (lay.ty β).nJ)

/-- The local table entry as a number. -/
def sr2lake5LtV (τ : Sr2lakTy) (q c : ℕ) : ℕ := (τ.Lt q c).val

/-- **The hidden shift** `OH(vec dx, vec dk)` at `(β, q)`. -/
def sr2lake5OH (dx dk β q : ℕ) : ℕ :=
  ∑ c ∈ range (lay.ty β).nIn, sr2lake5LtV (lay.ty β) q c * sr2lake5HIn φ dx dk β c

theorem sr2lake5_JN_cast (dx β c' : ℕ) :
    ((sr2lake5JN φ dx β c' : ℕ) : ZMod 17) =
      sr2lagJ φ (sr2lagVec lay.dX dx) (fun _ => 0) β c' := by
  unfold sr2lake5JN sr2lagJ sr2lagM
  split_ifs with h
  · rfl
  · rw [← Fin.sum_univ_eq_sum_range]
    push_cast
    simp only [zero_add]
    rfl

theorem sr2lake5_PoN_cast (dx dk β r : ℕ) :
    ((sr2lake5PoN φ dx dk β r : ℕ) : ZMod 17) =
      sr2lagPout φ (sr2lagVec lay.dX dx) (sr2lagVec lay.dZ dk) (fun _ => 0) β r := by
  unfold sr2lake5PoN sr2lagPout
  simp only [mul_zero, Finset.sum_const_zero, add_zero]
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range (fun i => sr2lake5PN φ β r (lay.dX + i) * _)]
  push_cast
  rfl

theorem sr2lake5_OH_cast (dx dk β q : ℕ) :
    ((sr2lake5OH φ dx dk β q : ℕ) : ZMod 17) =
      sr2lagOH φ (sr2lagVec lay.dX dx) (sr2lagVec lay.dZ dk) β q := by
  unfold sr2lake5OH sr2lagOH sr2lagLoc
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold sr2lake5LtV
  rw [ZMod.natCast_zmod_val]
  congr 1
  unfold sr2lake5HIn sr2lagInp
  split_ifs
  · simp
  · simp
  · exact sr2lake5_JN_cast φ dx β _
  · exact sr2lake5_PoN_cast φ dx dk β _

/-! ## 4. The visible offset -/

/-- Spare digit `d` of a source label. -/
def sr2lake5SPd (lay : Sr2lakLay) (ls d : ℕ) : ℕ := (ls / 2 ^ lay.RL % 17 ^ lay.SP) / 17 ^ d % 17

/-- The `ap` part of a source label. -/
def sr2lake5Hi (lay : Sr2lakLay) (ls : ℕ) : ℕ := ls / (2 ^ lay.RL * 17 ^ lay.SP)

/-- Label coordinate `c`. -/
def sr2lake5Lc (lay : Sr2lakLay) (ls lt c : ℕ) : ℕ :=
  if c < lay.AP then sr2lake5Bt (sr2lake5Hi lay ls) c
  else if c < lay.AP + lay.SP then sr2lake5SPd lay ls (c - lay.AP)
  else if c < lay.AP + lay.SP + lay.RL then sr2lake5Bt (ls % 2 ^ lay.RL) (c - lay.AP - lay.SP)
  else if c < lay.AP + lay.SP + lay.RL + lay.TP then
    sr2lake5Bt (lt / 2 ^ lay.RT) (c - lay.AP - lay.SP - lay.RL)
  else sr2lake5Bt (lt % 2 ^ lay.RT) (c - lay.AP - lay.SP - lay.RL - lay.TP)

theorem sr2lake5_Lc_cast (ls lt c : ℕ) :
    ((sr2lake5Lc lay ls lt c : ℕ) : ZMod 17) = sr2lagLabCoord lay ls lt c := by
  unfold sr2lake5Lc sr2lagLabCoord sr2lagAPb sr2lagRLb sr2lagTPb sr2lagRTb sr2lake5Hi
  simp only [sr2lake5_bit_cast]
  split_ifs <;> rfl

/-- `P_β(0, 0, ls, lt)` at row `r`. -/
def sr2lake5PoV (ls lt β r : ℕ) : ℕ :=
  ∑ c ∈ range (lay.AP + lay.SP + lay.RL + (lay.TP + lay.RT)),
    sr2lake5PN φ β r (lay.dX + lay.dZ + c) * sr2lake5Lc lay ls lt c

/-- Local input `c` of the visible offset. -/
def sr2lake5VIn (ls lt β c : ℕ) : ℕ :=
  if c < (lay.ty β).ap then sr2lake5Bt (sr2lake5Hi lay ls) (lay.off (·.ap) β + c)
  else if c < (lay.ty β).ap + (lay.ty β).tp then
    sr2lake5Bt (lt / 2 ^ lay.RT) (lay.off (·.tp) β + (c - (lay.ty β).ap))
  else if c < (lay.ty β).ap + (lay.ty β).tp + (lay.ty β).nJ then
    (if lay.off (·.nJ) β + (c - (lay.ty β).ap - (lay.ty β).tp) < lay.dX then 0
      else sr2lake5SPd lay ls (lay.off (·.nJ) β + (c - (lay.ty β).ap - (lay.ty β).tp) - lay.dX))
  else sr2lake5PoV φ ls lt β (c - (lay.ty β).ap - (lay.ty β).tp - (lay.ty β).nJ)

/-- **The visible offset** at `(β, q)`. -/
def sr2lake5Vis (ls lt β q : ℕ) : ℕ :=
  ∑ c ∈ range (lay.ty β).nIn, sr2lake5LtV (lay.ty β) q c * sr2lake5VIn φ ls lt β c

theorem sr2lake5_PoV_cast (ls lt β r : ℕ) :
    ((sr2lake5PoV φ ls lt β r : ℕ) : ZMod 17) =
      sr2lagPout φ 0 0 (sr2lagLabCoord lay ls lt) β r := by
  unfold sr2lake5PoV sr2lagPout
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sr2lake5_Lc_cast]
  rfl

theorem sr2lake5_vis_cast (ls lt β q : ℕ) :
    ((sr2lake5Vis φ ls lt β q : ℕ) : ZMod 17) = sr2lagVis φ ls lt β q := by
  unfold sr2lake5Vis sr2lagVis sr2lagLoc
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold sr2lake5LtV
  rw [ZMod.natCast_zmod_val]
  congr 1
  unfold sr2lake5VIn sr2lagInp
  split_ifs with h1 h2 h3 h4
  · unfold sr2lagAPb sr2lake5Hi; simp only; rw [sr2lake5_bit_cast]
  · unfold sr2lagTPb; simp only; rw [sr2lake5_bit_cast]
  · unfold sr2lagJ sr2lagM; rw [dif_pos h4]; simp
  · unfold sr2lagJ sr2lagM; rw [dif_neg h4]; simp [sr2lake5SPd, sr2lagSPd]
  · exact sr2lake5_PoV_cast φ ls lt β _

/-! ## 5. The local key -/

theorem sr2lake5_blk_bits (x o n : ℕ) :
    ∑ i ∈ range n, (if x.testBit (o + i) then 2 ^ i else 0) = x / 2 ^ o % 2 ^ n := by
  rw [← sr2lalb_bits_eq_mod n (x / 2 ^ o)]
  unfold sr2lagBits
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Nat.testBit_div_two_pow, Nat.add_comm i o]

/-- **The local key** `κ(ls, lt, β)`. -/
def sr2lake5Kap (lay : Sr2lakLay) (ls lt β : ℕ) : ℕ :=
  sr2lake5Hi lay ls / 2 ^ lay.off (·.ap) β % 2 ^ (lay.ty β).ap * 2 ^ (lay.ty β).tp +
    lt / 2 ^ lay.RT / 2 ^ lay.off (·.tp) β % 2 ^ (lay.ty β).tp

theorem sr2lake5_kap (ls lt β : ℕ) : sr2lake5Kap lay ls lt β = sr2lagKap (lay := lay) ls lt β := by
  unfold sr2lake5Kap sr2lagKap sr2lagAPblk sr2lagTPblk sr2lagAPb sr2lagTPb sr2lake5Hi
  rw [sr2lake5_blk_bits, sr2lake5_blk_bits]

end Math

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
# W16(a) affine kind RAM, REL: the constant tables (`ModSr2LayAffineKindRamRelTab`)

Prefix `sr2lake5`. The type constants of the REL procedure, embedded in its code as constant
tables of the expression language. `K : Sr2lake5K` fixes the base types `tys j` (`j < nT`), a
width bound `Wb` (slot counts and local input counts) and a digit bound `Rc` (`rad ≤ Rc`).
* Per-type tables `sr2lake5TT K g` with stride `St = 17·Rc·Wb²`: entry `j·St + r` is
  `g (tys j) r` (`sr2lake5_TT`).
* Global tables `sr2lake5GTb n g`: entry `x < n` is `g x` (`sr2lake5_GTb`).
* The functions: constants (`sr2lake5gC`), local table `Lt` (`sr2lake5gLt`), local target
  positions (`sr2lake5gLP`, `sr2lake5gLI`), permutation tables (`sr2lake5gPI`, `sr2lake5gPE`),
  source flags and local indices (`sr2lake5gSR`, `sr2lake5gLX`), orientations (`sr2lake5gAF`,
  `sr2lake5gAI`).
* `sr2lake5TL K`: a bound on every entry and every length of the tables.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- **The constants of the REL tables.** -/
structure Sr2lake5K where
  nT : ℕ
  tys : ℕ → Sr2lakTy
  Wb : ℕ
  Rc : ℕ

namespace Sr2lake5K

variable (K : Sr2lake5K)

/-- The stride of the per-type tables. -/
def St : ℕ := 17 * K.Rc * K.Wb * K.Wb

end Sr2lake5K

/-! ## 1. Generic tables -/

/-- A per-type table. -/
def sr2lake5TT (K : Sr2lake5K) (g : Sr2lakTy → ℕ → ℕ) : List ℕ :=
  (List.range (K.nT * K.St)).map fun x => g (K.tys (x / K.St)) (x % K.St)

theorem sr2lake5_TT (K : Sr2lake5K) (g : Sr2lakTy → ℕ → ℕ) {j r : ℕ} (hj : j < K.nT)
    (hr : r < K.St) : (sr2lake5TT K g).getD (j * K.St + r) 0 = g (K.tys j) r := by
  have hl : j * K.St + r < K.nT * K.St := by nlinarith
  unfold sr2lake5TT
  rw [List.getD_eq_getElem _ _ (by simpa using hl)]
  simp only [List.getElem_map, List.getElem_range]
  congr 2
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-- A global table. -/
def sr2lake5GTb (n : ℕ) (g : ℕ → ℕ) : List ℕ := (List.range n).map g

theorem sr2lake5_GTb {n : ℕ} (g : ℕ → ℕ) {x : ℕ} (hx : x < n) : (sr2lake5GTb n g).getD x 0 = g x := by
  unfold sr2lake5GTb
  rw [List.getD_eq_getElem _ _ (by simpa using hx)]
  simp

/-! ## 2. The table functions -/

/-- The masks and the slot count of a section. -/
def sr2lake5TMs (τ : Sr2lakTy) (fixed : Bool) : List ℕ := if fixed then τ.fM else τ.oM
def sr2lake5TN (τ : Sr2lakTy) (fixed : Bool) : ℕ := if fixed then τ.nF else τ.nO

/-- Type constants by field: `[nF, nO, ap, tp, nJ, nIn]`. -/
def sr2lake5gC (τ : Sr2lakTy) (r : ℕ) : ℕ := [τ.nF, τ.nO, τ.ap, τ.tp, τ.nJ, τ.nIn].getD r 0

/-- The local table at `q·Wb + c`. -/
def sr2lake5gLt (Wb : ℕ) (τ : Sr2lakTy) (r : ℕ) : ℕ := sr2lake5LtV τ (r / Wb) (r % Wb)

/-- The local target positions `(p, i)`. -/
def sr2lake5gLP (fixed : Bool) (τ : Sr2lakTy) (r : ℕ) : ℕ :=
  ((sr2lake5Loc (sr2lake5TMs τ fixed) false).getD r (0, 0)).1
def sr2lake5gLI (fixed : Bool) (τ : Sr2lakTy) (r : ℕ) : ℕ :=
  ((sr2lake5Loc (sr2lake5TMs τ fixed) false).getD r (0, 0)).2

/-- Permutation tables at `d·Wb + p`. -/
def sr2lake5gPI (Wb : ℕ) (fixed : Bool) (τ : Sr2lakTy) (r : ℕ) : ℕ :=
  sr2lagPermInv (sr2lake5TN τ fixed) (r / Wb) (r % Wb)
def sr2lake5gPE (Wb : ℕ) (fixed : Bool) (τ : Sr2lakTy) (r : ℕ) : ℕ :=
  sr2lagPerm (sr2lake5TN τ fixed) (r / Wb) (r % Wb)

/-- Source flags and local indices at `p·17 + i`. -/
def sr2lake5gSR (fixed : Bool) (τ : Sr2lakTy) (r : ℕ) : ℕ :=
  if ((sr2lake5TMs τ fixed).getD (r / 17) 0).testBit (r % 17) then 1 else 0
def sr2lake5gLX (fixed : Bool) (τ : Sr2lakTy) (r : ℕ) : ℕ :=
  if ((sr2lake5TMs τ fixed).getD (r / 17) 0).testBit (r % 17) then
    (sr2lake5Loc (sr2lake5TMs τ fixed) true).idxOf (r / 17, r % 17)
  else (sr2lake5Loc (sr2lake5TMs τ fixed) false).idxOf (r / 17, r % 17)

/-- Orientations at `d·17 + x`. -/
def sr2lake5gAF (r : ℕ) : ℕ := (srAff17Apply (sr2lagAff (r / 17)) ((r % 17 : ℕ) : ZMod 17)).val
def sr2lake5gAI (r : ℕ) : ℕ := (sr2lagAffInv (sr2lagAff (r / 17)) ((r % 17 : ℕ) : ZMod 17)).val

/-! ## 3. The tables -/

section Tabs

variable (K : Sr2lake5K)

def sr2lake5tC : List ℕ := sr2lake5TT K sr2lake5gC
def sr2lake5tLt : List ℕ := sr2lake5TT K (sr2lake5gLt K.Wb)
def sr2lake5tLP (fixed : Bool) : List ℕ := sr2lake5TT K (sr2lake5gLP fixed)
def sr2lake5tLI (fixed : Bool) : List ℕ := sr2lake5TT K (sr2lake5gLI fixed)
def sr2lake5tPI (fixed : Bool) : List ℕ := sr2lake5TT K (sr2lake5gPI K.Wb fixed)
def sr2lake5tPE (fixed : Bool) : List ℕ := sr2lake5TT K (sr2lake5gPE K.Wb fixed)
def sr2lake5tSR (fixed : Bool) : List ℕ := sr2lake5TT K (sr2lake5gSR fixed)
def sr2lake5tLX (fixed : Bool) : List ℕ := sr2lake5TT K (sr2lake5gLX fixed)
def sr2lake5tAF : List ℕ := sr2lake5GTb (17 * K.Rc) sr2lake5gAF
def sr2lake5tAI : List ℕ := sr2lake5GTb (17 * K.Rc) sr2lake5gAI

/-- All tables. -/
def sr2lake5Tabs : List (List ℕ) :=
  [sr2lake5tC K, sr2lake5tLt K, sr2lake5tLP K true, sr2lake5tLP K false, sr2lake5tLI K true,
    sr2lake5tLI K false, sr2lake5tPI K true, sr2lake5tPI K false, sr2lake5tPE K true,
    sr2lake5tPE K false, sr2lake5tSR K true, sr2lake5tSR K false, sr2lake5tLX K true,
    sr2lake5tLX K false, sr2lake5tAF K, sr2lake5tAI K]

/-- **The table bound**: every entry and every length. -/
def sr2lake5TL : ℕ := ((sr2lake5Tabs K).map fun l => l.sum + l.length).sum

theorem sr2lake5_TL {l : List ℕ} (hl : l ∈ sr2lake5Tabs K) :
    (∀ y ∈ l, y ≤ sr2lake5TL K) ∧ l.length ≤ sr2lake5TL K := by
  have h : l.sum + l.length ≤ sr2lake5TL K :=
    List.le_sum_of_mem (List.mem_map.2 ⟨l, hl, rfl⟩)
  exact ⟨fun y hy => le_trans (List.le_sum_of_mem hy) (by omega), by omega⟩

end Tabs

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
# W16(a) affine kind RAM, REL: the entry by blocks (`ModSr2LayAffineKindRamRelEnt`)

Prefix `sr2lake5`. The donor position in natural-number form (`sr2lake5QF`, `sr2lake5QO`, equal to
`sr2lagSrcF`/`sr2lagSrcO`), its encoding by block offsets and local indices (`sr2lake5Enc`), and
**`sr2lake5_rel_F`**, **`sr2lake5_rel_O`**: the table entry `sr2lake4Rel φ c k` from the block
`β = sr2lake5Find off k nB` and the local position of `k − off β`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Ent

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)


/-! ## 1. Donor positions -/

/-- **Fixed donor position** of the receiver position `(β, p, i)` under `τ`. -/
def sr2lake5QF (τ : Sr2lagTb) (β p i : ℕ) : ℕ × ℕ × ℕ :=
  let q := sr2lagPermInv (lay.ty β).nF (sr2lagD φ (sr2lagFFix lay τ.lsR β)) p
  let u := (srAff17Apply (sr2lagFOri φ τ.lsR β q) (i : ZMod 17)).val
  let cv := (u + 16 * sr2lake5ES φ (lay.off (·.nF) β + q) τ.dx) % 17
  (β, sr2lagFSlot φ τ.lsD β q, (sr2lagAffInv (sr2lagFOri φ τ.lsD β q) (cv : ZMod 17)).val)

theorem sr2lake5_QF (τ : Sr2lagTb) (β p i : ℕ) :
    sr2lake5QF φ τ β p i = sr2lagSrcF φ τ (β, p, i) := by
  unfold sr2lake5QF sr2lagSrcF
  simp only
  congr 3
  rw [ZMod.natCast_mod]
  push_cast
  rw [ZMod.natCast_zmod_val, sr2lake5_ES_cast]
  have : (16 : ZMod 17) = -1 := by decide
  rw [this]; ring

/-- **Omitted donor position**. -/
def sr2lake5QO (τ : Sr2lagTb) (β p i : ℕ) : ℕ × ℕ × ℕ :=
  let κR := sr2lake5Kap lay τ.lsR τ.ltR β
  let κD := sr2lake5Kap lay τ.lsD τ.ltD β
  let q := sr2lagPermInv (lay.ty β).nO (sr2lagD φ (sr2lagOFix lay β κR)) p
  let u := (srAff17Apply (sr2lagOOri φ β κR q) (i : ZMod 17)).val
  let cv := (u + 16 * sr2lake5Vis φ τ.lsR τ.ltR β q + 16 * sr2lake5OH φ τ.dx τ.dk β q) % 17
  (β, sr2lagOSlot φ β κD q, (sr2lagAffInv (sr2lagOOri φ β κD q)
    (((cv + sr2lake5Vis φ τ.lsD τ.ltD β q) % 17 : ℕ) : ZMod 17)).val)

theorem sr2lake5_QO (τ : Sr2lagTb) (β p i : ℕ) :
    sr2lake5QO φ τ β p i = sr2lagSrcO φ τ (β, p, i) := by
  unfold sr2lake5QO sr2lagSrcO
  simp only [sr2lake5_kap]
  congr 3
  rw [ZMod.natCast_mod]
  push_cast
  rw [ZMod.natCast_mod]
  push_cast
  rw [ZMod.natCast_zmod_val, sr2lake5_vis_cast, sr2lake5_vis_cast, sr2lake5_OH_cast]
  have : (16 : ZMod 17) = -1 := by decide
  rw [this]; ring

/-! ## 2. Encoding -/

/-- The encoding of a donor position by block offsets and local indices. -/
def sr2lake5Enc (lay : Sr2lakLay) (fixed : Bool) (Q : ℕ × ℕ × ℕ) : ℕ :=
  if ((sr2lake5Ms lay fixed Q.1).getD Q.2.1 0).testBit Q.2.2 then
    (if fixed then lay.FT + lay.OT else lay.FT + lay.OT + lay.FS) +
      sr2lake5OffL lay fixed true Q.1 +
        (sr2lake5Loc (sr2lake5Ms lay fixed Q.1) true).idxOf (Q.2.1, Q.2.2)
  else (if fixed then 0 else lay.FT) + sr2lake5OffL lay fixed false Q.1 +
    (sr2lake5Loc (sr2lake5Ms lay fixed Q.1) false).idxOf (Q.2.1, Q.2.2)

theorem sr2lake5_enc_F {Q : ℕ × ℕ × ℕ} (h1 : Q.1 < lay.nB) (h2 : Q.2.1 < (lay.ty Q.1).nF)
    (h3 : Q.2.2 < 17) :
    sr2lake4Enc lay true (sr2lagIsSrcF (lay := lay) Q) Q = sr2lake5Enc lay true Q := by
  obtain ⟨β, p, i⟩ := Q
  simp only at h1 h2 h3
  unfold sr2lake5Enc sr2lagIsSrcF
  simp only
  have hMs : sr2lake5Ms lay true β = (lay.ty β).fM := rfl
  rw [hMs]
  cases hb : ((lay.ty β).fM.getD p 0).testBit i
  · have hx : (p, i) ∈ sr2lake5Loc (sr2lake5Ms lay true β) false :=
      (sr2lake5_loc_mem _ _ p i).2 ⟨h2, h3, by rw [hMs, hb]; rfl⟩
    have := sr2lake5_pos_idxOf lay true false h1 hx
    rw [hMs] at this
    simp only [sr2lake4Enc, Bool.false_eq_true, ite_false, ite_true, zero_add]
    exact this
  · have hx : (p, i) ∈ sr2lake5Loc (sr2lake5Ms lay true β) true :=
      (sr2lake5_loc_mem _ _ p i).2 ⟨h2, h3, by rw [hMs, hb]; rfl⟩
    have := sr2lake5_pos_idxOf lay true true h1 hx
    rw [hMs] at this
    simp only [sr2lake4Enc, ite_true]
    rw [this]; ring

theorem sr2lake5_enc_O {Q : ℕ × ℕ × ℕ} (h1 : Q.1 < lay.nB) (h2 : Q.2.1 < (lay.ty Q.1).nO)
    (h3 : Q.2.2 < 17) :
    sr2lake4Enc lay false (sr2lagIsSrcO (lay := lay) Q) Q = sr2lake5Enc lay false Q := by
  obtain ⟨β, p, i⟩ := Q
  simp only at h1 h2 h3
  unfold sr2lake5Enc sr2lagIsSrcO
  simp only
  have hMs : sr2lake5Ms lay false β = (lay.ty β).oM := rfl
  rw [hMs]
  cases hb : ((lay.ty β).oM.getD p 0).testBit i
  · have hx : (p, i) ∈ sr2lake5Loc (sr2lake5Ms lay false β) false :=
      (sr2lake5_loc_mem _ _ p i).2 ⟨h2, h3, by rw [hMs, hb]; rfl⟩
    have := sr2lake5_pos_idxOf lay false false h1 hx
    rw [hMs] at this
    simp only [sr2lake4Enc, Bool.false_eq_true, ite_false]
    rw [this]; ring
  · have hx : (p, i) ∈ sr2lake5Loc (sr2lake5Ms lay false β) true :=
      (sr2lake5_loc_mem _ _ p i).2 ⟨h2, h3, by rw [hMs, hb]; rfl⟩
    have := sr2lake5_pos_idxOf lay false true h1 hx
    rw [hMs] at this
    simp only [sr2lake4Enc, Bool.false_eq_true, ite_false, ite_true]
    rw [this]; ring

/-! ## 3. The block of a target index -/

theorem sr2lake5_off_succ (f : Sr2lakTy → ℕ) (β : ℕ) :
    lay.off f (β + 1) = lay.off f β + f (lay.ty β) := by
  unfold Sr2lakLay.off; rw [Finset.sum_range_succ]

theorem sr2lake5_off_zero (f : Sr2lakTy → ℕ) : lay.off f 0 = 0 := by
  unfold Sr2lakLay.off; simp

/-- The block of fixed target `k` and its local position. -/
def sr2lake5BF (lay : Sr2lakLay) (k : ℕ) : ℕ := sr2lake5Find (lay.off (·.fT)) k lay.nB
def sr2lake5XF (lay : Sr2lakLay) (k : ℕ) : ℕ × ℕ :=
  (sr2lake5Loc (lay.ty (sr2lake5BF lay k)).fM false).getD (k - lay.off (·.fT) (sr2lake5BF lay k))
    (0, 0)
def sr2lake5BO (lay : Sr2lakLay) (k : ℕ) : ℕ := sr2lake5Find (lay.off (·.oT)) k lay.nB
def sr2lake5XO (lay : Sr2lakLay) (k : ℕ) : ℕ × ℕ :=
  (sr2lake5Loc (lay.ty (sr2lake5BO lay k)).oM false).getD (k - lay.off (·.oT) (sr2lake5BO lay k))
    (0, 0)

theorem sr2lake5_posF {k : ℕ} (hk : k < lay.FT) :
    sr2lake5BF lay k < lay.nB ∧ sr2lake5XF lay k ∈ sr2lake5Loc (lay.ty (sr2lake5BF lay k)).fM false ∧
      (sr2lagPos lay true false).getD k (0, 0, 0) = (sr2lake5BF lay k, sr2lake5XF lay k) := by
  obtain ⟨h1, h2, h3⟩ := sr2lake5_find_mem (lay.off (·.fT)) (sr2lake5_off_zero _) hk
  rw [show sr2lake5Find (lay.off (·.fT)) k lay.nB = sr2lake5BF lay k from rfl] at h1 h2 h3
  set β := sr2lake5BF lay k with hβ
  rw [sr2lake5_off_succ] at h3
  have h2' : lay.off (·.fT) β ≤ k := h2
  have h3' : k < lay.off (·.fT) β + (lay.ty β).fT := h3
  have hr : k - lay.off (·.fT) β < (sr2lake5Loc (lay.ty β).fM false).length := by
    rw [sr2lake5_lenFT]; omega
  refine ⟨h1, sr2lake5_loc_get _ _ hr, ?_⟩
  have := sr2lake5_pos_getD lay true false h1 (r := k - lay.off (·.fT) β) hr
  rw [show sr2lake5OffL lay true false β + (k - lay.off (·.fT) β) = k by
    unfold sr2lake5OffL; simp only; omega] at this
  exact this

theorem sr2lake5_posO {k : ℕ} (hk : k < lay.OT) :
    sr2lake5BO lay k < lay.nB ∧ sr2lake5XO lay k ∈ sr2lake5Loc (lay.ty (sr2lake5BO lay k)).oM false ∧
      (sr2lagPos lay false false).getD k (0, 0, 0) = (sr2lake5BO lay k, sr2lake5XO lay k) := by
  obtain ⟨h1, h2, h3⟩ := sr2lake5_find_mem (lay.off (·.oT)) (sr2lake5_off_zero _) hk
  rw [show sr2lake5Find (lay.off (·.oT)) k lay.nB = sr2lake5BO lay k from rfl] at h1 h2 h3
  set β := sr2lake5BO lay k with hβ
  rw [sr2lake5_off_succ] at h3
  have h2' : lay.off (·.oT) β ≤ k := h2
  have h3' : k < lay.off (·.oT) β + (lay.ty β).oT := h3
  have hr : k - lay.off (·.oT) β < (sr2lake5Loc (lay.ty β).oM false).length := by
    rw [sr2lake5_lenOT]; omega
  refine ⟨h1, sr2lake5_loc_get _ _ hr, ?_⟩
  have := sr2lake5_pos_getD lay false false h1 (r := k - lay.off (·.oT) β) hr
  rw [show sr2lake5OffL lay false false β + (k - lay.off (·.oT) β) = k by
    unfold sr2lake5OffL; simp only; omega] at this
  exact this

/-! ## 4. The entry -/


/-- **The fixed entry.** -/
theorem sr2lake5_rel_F (c : ℕ) {k : ℕ} (hk : k < lay.FT) :
    sr2lake4Rel φ c k = sr2lake5Enc lay true (sr2lake5QF φ (sr2lagTbOf lay c) (sr2lake5BF lay k)
      (sr2lake5XF lay k).1 (sr2lake5XF lay k).2) := by
  obtain ⟨h1, h2, h3⟩ := sr2lake5_posF (lay := lay) hk
  unfold sr2lake4Rel sr2lake4RelF
  rw [if_pos hk, h3, sr2lake5_QF]
  have hx := (sr2lake5_loc_mem _ _ _ _).1 h2
  refine sr2lake5_enc_F h1 ?_ (by simp only [sr2lagSrcF]; exact ZMod.val_lt _)
  exact sr2lalb_perm_lt (sr2lalb_permInv_lt hx.1)

/-- **The omitted entry.** -/
theorem sr2lake5_rel_O (c : ℕ) {k : ℕ} (hk1 : lay.FT ≤ k) (hk : k < lay.FT + lay.OT) :
    sr2lake4Rel φ c k = sr2lake5Enc lay false (sr2lake5QO φ (sr2lagTbOf lay c)
      (sr2lake5BO lay (k - lay.FT)) (sr2lake5XO lay (k - lay.FT)).1
      (sr2lake5XO lay (k - lay.FT)).2) := by
  obtain ⟨h1, h2, h3⟩ := sr2lake5_posO (lay := lay) (k := k - lay.FT) (by omega)
  unfold sr2lake4Rel sr2lake4RelO
  rw [if_neg (by omega), h3, sr2lake5_QO]
  have hx := (sr2lake5_loc_mem _ _ _ _).1 h2
  refine sr2lake5_enc_O h1 ?_ (by simp only [sr2lagSrcO]; exact ZMod.val_lt _)
  exact sr2lalb_perm_lt (sr2lalb_permInv_lt hx.1)

end Ent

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
# W16(a) affine kind RAM, REL: expression macros (`ModSr2LayAffineKindRamRelEx`)

Prefix `sr2lake5`. Macros of the expression language with rules of the calculus `Sr2lake5G`
(ModSr2LayAffineKindRamRelG), under one size context `Sr2lake5Cx L K W`: every value is below
`2^K`, the word is at least `2^(2K+4)` and `L ≥ 2K + 2`.
* `sr2lake5eDiv`, `sr2lake5eMod`: long division and remainder;
* `sr2lake5eP17 n` = `17^n`; `sr2lake5eXD ℓ x t` = `x / 17^t % 17`; `sr2lake5eBt ℓ x e` =
  `x / 2^e % 2`;
* `sr2lake5eDig lF lN idx` = the digit `sr2lagD φ idx` (read at `FR + idx`, guarded by `ND`);
  `sr2lake5eD17` = the digit mod 17;
* memory reads of the layout record (`Sr2lake5M`) and table lookups.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-! ## 1. Macros -/

def sr2lake5eDiv (ℓ : ℕ) (a b : Sr2lnkrexE) : Sr2lnkrexE := sr2lake5Ldiv ℓ a b
def sr2lake5eMod (ℓ : ℕ) (a b : Sr2lnkrexE) : Sr2lnkrexE :=
  .lett a (.lett b (.sub (.v ℓ) (.mul (.v (ℓ + 1)) (sr2lake5Ldiv (ℓ + 2) (.v ℓ) (.v (ℓ + 1))))))
def sr2lake5eP17 (n : Sr2lnkrexE) : Sr2lnkrexE := .red .prod n (.c 1) (.c 17)
def sr2lake5eXD (ℓ : ℕ) (x t : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lake5eMod ℓ (sr2lake5eDiv ℓ x (sr2lake5eP17 t)) (.c 17)
def sr2lake5eBt (ℓ : ℕ) (x e : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lake5eMod ℓ (sr2lake5eDiv ℓ x (.pow2 e)) (.c 2)
def sr2lake5eDig (lF lN : ℕ) (idx : Sr2lnkrexE) : Sr2lnkrexE :=
  .lt idx (.v lN) (.ld (.add (.v lF) idx)) (.c 0)
def sr2lake5eD17 (ℓ lF lN : ℕ) (idx : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lake5eMod ℓ (sr2lake5eDig lF lN idx) (.c 17)
/-- Field `e` of the layout header (`LAY` at level 1). -/
def sr2lake5eH (e : ℕ) : Sr2lnkrexE := .ld (.add (.v 1) (.c e))
/-- Field `e` of a per-block record (record base at level `lr`). -/
def sr2lake5eR (lr e : ℕ) : Sr2lnkrexE := .ld (.add (.v lr) (.c e))

/-! ## 2. The size context -/

/-- Every value below `2^K`; word `≥ 2^(2K+4)`; loops and logarithms within `L`. -/
structure Sr2lake5Cx (L K : ℕ) (W : ℤ) : Prop where
  hW : ((2 ^ (2 * K + 4) : ℕ) : ℤ) ≤ W
  hL : 2 * K + 4 ≤ L
  hK : 5 ≤ K

namespace Sr2lake5Cx

variable {L K : ℕ} {W : ℤ} (cx : Sr2lake5Cx L K W)
include cx

theorem le {n : ℕ} (h : n < 2 ^ K) : (n : ℤ) ≤ W := by
  have : n ≤ 2 ^ (2 * K + 4) := le_trans h.le (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact le_trans (by exact_mod_cast this) cx.hW

theorem le1 {n : ℕ} (h : n < 2 ^ K) : (n : ℤ) + 1 ≤ W := by
  have : n + 1 ≤ 2 ^ (2 * K + 4) := le_trans h (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : ((n + 1 : ℕ) : ℤ) ≤ W := le_trans (by exact_mod_cast this) cx.hW
  push_cast at h2; exact h2

theorem log_lt {n : ℕ} (h : n < 2 ^ K) : Nat.log2 n < K := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; have := cx.hK; omega
  · exact (Nat.log2_lt (by omega)).2 h

theorem lt2 {n : ℕ} (h : n < 2 ^ K) : 2 * (Nat.log2 n + 2) ≤ L := by
  have := cx.hL; have := cx.log_lt h; omega

theorem ltL {n : ℕ} (h : n < 2 ^ K) : Nat.log2 n ≤ L := by
  have := cx.hL; have := cx.log_lt h; omega

theorem pK : 32 ≤ 2 ^ K :=
  le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) cx.hK)


theorem prod_le {x y : ℕ} (hx : x < 2 ^ K) (hy : y < 2 ^ K) :
    ((16 * (x + y + 2) : ℕ) : ℤ) ≤ W := by
  have := cx.pK
  have h : 16 * (x + y + 2) ≤ 2 ^ (2 * K + 4) := by
    have : 2 ^ (2 * K + 4) = 16 * (2 ^ K * 2 ^ K) := by rw [pow_add, pow_mul']; ring
    rw [this]; nlinarith
  exact le_trans (by exact_mod_cast h) cx.hW


end Sr2lake5Cx

/-! ## 3. Macro rules -/

namespace Sr2lake5G

variable {L K : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

theorem eDiv (cx : Sr2lake5Cx L K W) {ℓ : ℕ} {a b : Sr2lnkrexE} {x y : ℕ} (hℓ : env.length = ℓ)
    (ha : Sr2lake5G L W S PB D ν a env x) (hb : Sr2lake5G L W S PB D ν b (env ++ [x]) y)
    (hy : 1 ≤ y) (hx : x < 2 ^ K) (hyK : y < 2 ^ K) :
    Sr2lake5G L W S PB D ν (sr2lake5eDiv ℓ a b) env (x / y) :=
  ldiv hℓ ha hb hy (cx.prod_le hx hyK) (cx.lt2 hx) (cx.ltL hyK)

theorem eMod (cx : Sr2lake5Cx L K W) {ℓ : ℕ} {a b : Sr2lnkrexE} {x y : ℕ} (hℓ : env.length = ℓ)
    (ha : Sr2lake5G L W S PB D ν a env x) (hb : Sr2lake5G L W S PB D ν b (env ++ [x]) y)
    (hy : 1 ≤ y) (hx : x < 2 ^ K) (hyK : y < 2 ^ K) :
    Sr2lake5G L W S PB D ν (sr2lake5eMod ℓ a b) env (x % y) :=
  lmod hℓ ha hb hy (cx.prod_le hx hyK) (cx.lt2 hx) (cx.ltL hyK)

theorem eP17 (cx : Sr2lake5Cx L K W) {n : Sr2lnkrexE} {m : ℕ}
    (hn : Sr2lake5G L W S PB D ν n env m) (hmL : m ≤ L) (hm : 17 ^ m < 2 ^ K) :
    Sr2lake5G L W S PB D ν (sr2lake5eP17 n) env (17 ^ m) := by
  have hmm : m < 17 ^ m := Nat.lt_pow_self (by norm_num)
  have := prod (fun _ => 17) hn hmL (cx.le1 (lt_trans hmm hm))
    (fun j _ => c (cx.le (lt_of_le_of_lt (by
      calc 17 = 17 ^ 1 := by norm_num
        _ ≤ 17 ^ m := Nat.pow_le_pow_right (by norm_num) (by
          rcases Nat.eq_zero_or_pos m with h | h
          · omega
          · omega)) hm)))
    (fun j hj => by
      rw [prod_const, card_range]
      exact cx.le (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hj) hm))
  have e : ∏ j ∈ range m, (fun _ => 17) j = 17 ^ m := by simp
  rw [e] at this; exact this

theorem eXD (cx : Sr2lake5Cx L K W) {ℓ : ℕ} {x t : Sr2lnkrexE} {xv tv : ℕ} (hℓ : env.length = ℓ)
    (hx : Sr2lake5G L W S PB D ν x env xv) (ht : Sr2lake5G L W S PB D ν t (env ++ [xv]) tv)
    (hxK : xv < 2 ^ K) (htK : 17 ^ tv < 2 ^ K) (htL : tv ≤ L) (h17 : 17 < 2 ^ K) :
    Sr2lake5G L W S PB D ν (sr2lake5eXD ℓ x t) env (sr2lake5XD xv tv) := by
  have hp := eP17 cx ht htL htK
  have hd := eDiv cx hℓ hx hp (Nat.one_le_pow _ _ (by norm_num)) hxK htK
  exact eMod cx hℓ hd (c (cx.le h17)) (by norm_num)
    (lt_of_le_of_lt (Nat.div_le_self _ _) hxK) h17

theorem eBt (cx : Sr2lake5Cx L K W) {ℓ : ℕ} {x e : Sr2lnkrexE} {xv ev : ℕ} (hℓ : env.length = ℓ)
    (hx : Sr2lake5G L W S PB D ν x env xv) (he : Sr2lake5G L W S PB D ν e (env ++ [xv]) ev)
    (hxK : xv < 2 ^ K) (heK : ev + 1 < K) (heL : ev ≤ L) :
    Sr2lake5G L W S PB D ν (sr2lake5eBt ℓ x e) env (sr2lake5Bt xv ev) := by
  have h2 : 2 ^ ev + ev + 1 < 2 ^ K := by
    have a1 : 2 ^ (ev + 2) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a2 : ev < 2 ^ ev := Nat.lt_two_pow_self
    have a3 : 2 ^ (ev + 2) = 4 * 2 ^ ev := by ring
    omega
  have hp := pow2 he heL (cx.le h2)
  have hd := eDiv cx hℓ hx hp Nat.one_le_two_pow hxK (by omega)
  exact eMod cx hℓ hd (c (cx.le (by
    have : 2 ^ 1 ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num)
      (by have := cx.hK; omega : 2 ≤ K)) ))) (by norm_num)
    (lt_of_le_of_lt (Nat.div_le_self _ _) hxK) (lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2)
      (Nat.pow_le_pow_right (by norm_num) (by have := cx.hK; omega : 2 ≤ K)))

end Sr2lake5G

/-! ## 4. Memory -/

/-- **The memory the REL expressions read**: the digits at `FR`, the layout record at `LAY`. -/
structure Sr2lake5M (lay : Sr2lakLay) (φ : Sr2lakDig lay) (S PB : ℕ) (W : ℤ) (ν : ℕ → ℤ)
    (FR LAY : ℕ) : Prop where
  dig : ∀ s < sr2lagND lay, ν (FR + s) = (sr2lagD φ s : ℤ)
  hdr : ∀ e < 28, ν (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ)
  blk : ∀ β < lay.nB, ∀ e < 18, ν (LAY + (28 + 18 * β + e)) = (((sr2lakqBlk lay β).getD e 0 : ℕ) : ℤ)
  frB : FR + sr2lagND lay ≤ PB
  layB : LAY + 28 + 18 * lay.nB ≤ PB
  PBS : PB ≤ S
  SW : (S : ℤ) ≤ W

namespace Sr2lake5G

variable {L K : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {lay : Sr2lakLay} {φ : Sr2lakDig lay} {FR LAY : ℕ}

theorem addr (hm : Sr2lake5M lay φ S PB W ν FR LAY) {n : ℕ} (h : n < PB) : (n : ℤ) ≤ W :=
  le_trans (by exact_mod_cast (h.le.trans hm.PBS)) hm.SW

/-- **A digit**, guarded by `ND` (the value `sr2lagD φ x` is `0` from `ND` on). -/
theorem eDig (hm : Sr2lake5M lay φ S PB W ν FR LAY) {lF lN : ℕ} {idx : Sr2lnkrexE} {x : ℕ}
    (hF : lF < env.length) (hFv : env.getD lF 0 = FR) (hN : lN < env.length)
    (hNv : env.getD lN 0 = sr2lagND lay) (hidx : Sr2lake5G L W S PB D ν idx env x)
    (hrad : ((sr2lagRad lay : ℕ) : ℤ) ≤ W) :
    Sr2lake5G L W S PB D ν (sr2lake5eDig lF lN idx) env (sr2lagD φ x) := by
  have hND : ((sr2lagND lay : ℕ) : ℤ) ≤ W := le_trans (by
    exact_mod_cast (le_trans (by omega : sr2lagND lay ≤ FR + sr2lagND lay)
      (hm.frB.trans hm.PBS))) hm.SW
  have e := lt hidx (vat hN hNv hND) (vp := sr2lagD φ x) (vq := sr2lagD φ x)
    (fun h => by
      have hfr : FR + x < PB := by have := hm.frB; omega
      refine ldv (add (vat hF hFv (addr hm (by omega))) hidx (addr hm hfr)) (by
        have := hm.PBS; omega) (Or.inl hfr) (hm.dig x h) ?_
      unfold sr2lagD; rw [dif_pos h]
      exact le_trans (by exact_mod_cast (φ ⟨x, h⟩).isLt.le) hrad)
    (fun h => by
      have : sr2lagD φ x = 0 := by unfold sr2lagD; rw [dif_neg h]
      rw [this]; exact c (le_trans (by positivity) hND))
  rw [ite_self] at e; exact e

/-- **A header field.** -/
theorem eH (cx : Sr2lake5Cx L K W) (hm : Sr2lake5M lay φ S PB W ν FR LAY) {e : ℕ} (he : e < 28)
    (h1 : 1 < env.length) (h1v : env.getD 1 0 = LAY) (hv : (sr2lakqHdr lay).getD e 0 < 2 ^ K) :
    Sr2lake5G L W S PB D ν (sr2lake5eH e) env ((sr2lakqHdr lay).getD e 0) := by
  have hl : LAY + e < PB := by have := hm.layB; omega
  exact ldv (add (vat h1 h1v (addr hm (by omega))) (c (addr hm (by omega))) (addr hm hl))
    (by have := hm.PBS; omega) (Or.inl hl) (hm.hdr e he) (cx.le hv)

/-- **A per-block record field** (record base `LAY + 28 + 18 β` at level `lr`). -/
theorem eR (cx : Sr2lake5Cx L K W) (hm : Sr2lake5M lay φ S PB W ν FR LAY) {lr β e : ℕ}
    (hβ : β < lay.nB) (he : e < 18) (hr : lr < env.length)
    (hrv : env.getD lr 0 = LAY + 28 + 18 * β) (hv : (sr2lakqBlk lay β).getD e 0 < 2 ^ K) :
    Sr2lake5G L W S PB D ν (sr2lake5eR lr e) env ((sr2lakqBlk lay β).getD e 0) := by
  have hl : LAY + 28 + 18 * β + e < PB := by have := hm.layB; nlinarith
  have hv' := hm.blk β hβ e he
  rw [show LAY + (28 + 18 * β + e) = LAY + 28 + 18 * β + e by ring] at hv'
  exact ldv (add (vat hr hrv (addr hm (by omega))) (c (addr hm (by omega))) (addr hm hl))
    (by have := hm.PBS; omega) (Or.inl hl) hv' (cx.le hv)

/-- **A table lookup.** -/
theorem eT (cx : Sr2lake5Cx L K W) {l : List ℕ} {idx : Sr2lnkrexE} {x B : ℕ}
    (hi : Sr2lake5G L W S PB D ν idx env x) (hl : ∀ y ∈ l, y ≤ B) (hlen : l.length ≤ B)
    (hB : B < 2 ^ K) : Sr2lake5G L W S PB D ν (.tab l idx) env (l.getD x 0) :=
  tab hi (fun y hy => cx.le (lt_of_le_of_lt (hl y hy) hB)) (cx.le (lt_of_le_of_lt hlen hB))

end Sr2lake5G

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


/-
* RelExD: **all entry sub-expressions defined** (definitions only): eTI/eC (tables), eF (D17),
  eHi, eSPd, eKap, eES, ePN, eLc, ePoV, eVIn, eLt, eVis, eJN, ePoN, eHIn, eOH. Level conventions
  in its header; inner `lett` bodies use length ℓ+1.
* RelVa: `Sr2lake5Sy lay K Y` (size facts; REPLACES Sr2lake5Sz, which is unused), `Sr2lake5Bs`
  (FR at 0, LAY at 1, ND at 6; `.app`), rules hdr/rec/tb/cY/vY/addY/mulY/ti/tyC under
  `Sr2lake5Cx L (4*Y) W` (all values < 2^Y).
* RelVb: divY/modY/pw2Y/p17Y/c17/xdY/bitY, `fD` (eF), `hi` (eHi), `Sy.radY` (17·rad ≤ Y).
* RelVc: `Sr2lake5Lv` (record base at lr, blkTy at lt; `.app`), recB, tyB, **`kap`**.
* RelVd: **`es`** (eES, needs s < mF), **`pn`** (ePN, r < ρ_β, col < dIn). Uses Y ≥ 10.
* RelVe: **`spd`** (eSPd; caller gives dv ≤ Y, 17^dv < 2^Y), **`lc`** (eLc, c < AP+SP+RL+TP+RT),
  `sr2lake5_Lc_lt` (< 17), `sr2lake5_lab_parts`.

Remaining, in order:
1. Value lemmas: ePoV (sum over AP+SP+RL+TP+RT; PN at col dX+dZ+c' < dIn, Lc), eVIn (the
   SPd branch needs 17^(off_nJ+c'−dX) < 2^Y: add a JT bound to Sy or a hypothesis), eVis
   (= sr2lake5Vis), eJN, ePoN, eHIn, eOH (= sr2lake5OH). Pattern: `sum` rule, body env `env ++ [j]`,
   `bs.app`/`lv.app`, `sr2lake5_gL`/`sr2lake5_gA` for levels; bounds via sums ≤ 289·(Y+1).
2. Define + prove the top expression. Args env [FR, LAY, O, I, PB] (pb = 4), then lett:
   5 nB(H0) 6 ND(H16) 7 dX 8 dZ 9 FT(H26) 10 OT(H25) 11 FS(H23) 12 WT 13 17^dX 14 17^dZ
   15 labS(H18) 16 labT(H19) 17 M = labS·labT·labS·labT·17^dX·17^dZ·WT; `lt (v 3) (v 17) REL GT`.
   REL: 18 c=I/WT 19 k=I%WT 20 dk=c%17^dZ 21 c1=c/17^dZ 22 dx=c1%17^dX 23 c2=c1/17^dX
   24 ltR=c2%labT 25 c3=c2/labT 26 lsR=c3%labS 27 c4=c3/labS 28 ltD=c4%labT 29 lsD=c4/labT
   (matches sr2lagTbOf); `lt (v 19) (v 9) FIX OMI`.
   FIX (len 30): β = sr2lake5eFind 30 19 14 (NOTE eFind hardcodes nB at level 5, LAY at 1);
   R = LAY+28+18β; ty = rec0; r = k − rec14; p,i = tLP/tLI true at ty·St+r; FFix(lsR) =
   H14 + lsR·H20 + rec16; dR = eDig; q = tPI true at ty·St + dR·Wb + p; oR = eDig(FFix+1+q);
   u = tAF at oR·17+i; ES at s = rec1+q; cv = (u+16·ES)%17; same for lsD → p' = tPE true at
   ty·St + dD·Wb + q, i' = tAI at oD·17+cv; sr/lx = tSR/tLX true at ty·St + p'·17 + i';
   result `eq sr 1 (WT + rec12 + lx) (rec14 + lx)` = sr2lake5Enc lay true (QF …)
   (then `sr2lake5_rel_F`). OMI: same with k−FT, rec15, eKap, OFix = H15 + rec17 + κ·(1+nO),
   Vis/OH, `sr2lake5_rel_O`; result `eq sr 1 (WT+FS+rec13+lx) (FT+rec15+lx)`.
   GT: k = I − M, `lt k FT` → rec0 of eFind (field 14) else of eFind on k−FT (field 15).
3. RAM: copy `sr2lakrfx_meets` (ModSr2LayAffineKindRamFrX) with args [FR, LAY, O, PB, n] and
   env [FR, LAY, O, i, PB] (expression procedure `sr2lnkrexBody 5 4 …`, `sr2lnkrex_meets`);
   top body: call a size expression (n = M + WT, PB = O) then the fill, return O + n.
   Memory for the expression: `Sr2lake5M` from Seg/DigitsAt (sr2lakqep_hdr, sr2lakqk_seg_blk).
4. Need/time: tys = sr2lakTys L n, nT = L.nb, Wb/Rc from sr2lakzwWc (Rc = 272·Wc!, cf.
   sr2lakqenRc); Y := c·(sr2lakqenTN L n η N + 1) + TL + 10 (sizes via sr2lakqen_sz,
   sr2lake0m_M_le, hpre.dom); word 2^(8Y+4), L = 8Y+4; time from sr2lake5_TB_le
   (Nd·(100+30L)·(L+1)^Dp per entry) — note L must be ≤ c·(Sz+1) for the time shape, so bound
   Y by the layout (Sz) for time and by N for need (two different Y's are fine: Cx is monotone).
Pitfalls: Cx needs values < 2^(4Y), addresses go through `addr` (< PB ≤ S ≤ W) instead;
eDiv's second argument is evaluated at env ++ [x]; give `(D := D)` (sometimes also S, PB, ν)
to the outermost rule in each `have` (else "don't know how to synthesize implicit"); give
`(x := lay.F)` to `hdr`/`recB` whose bound is proved by `omega`, and `(k := …)` to `vY` when its
level proof is a tactic block; use `(env := env)` in `sr2lake5_gA` inside `rw`.
-/

@[expose] public section



/-!
# W16(a) affine kind RAM, REL: the fixed branch (`ModSr2LayAffineKindRamRelExF`)

Prefix `sr2lake5`. The size facts `Sr2lake5Sz`, the link `Sr2lake5LK` between the layout and the
table constants, the block search `sr2lake5eFind` (`Sr2lake5G.eFind`), the top environment
`sr2lake5E44` (header fields, powers, the decoded base tuple and the target index `k`), and the
**fixed branch** `sr2lake5eFix` with value `sr2lake5Enc lay true (sr2lake5QF …)`
(`Sr2lake5G.eFix`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-! ## 1. Size facts and the link to the tables -/

/-- The layout's base types are the table types, within the width and digit bounds. -/
structure Sr2lake5LK (lay : Sr2lakLay) (K : Sr2lake5K) : Prop where
  bt : ∀ β < lay.nB, lay.blkTy β < K.nT
  ty : ∀ β < lay.nB, lay.ty β = K.tys (lay.blkTy β)
  nF : ∀ j < K.nT, (K.tys j).nF ≤ K.Wb
  nO : ∀ j < K.nT, (K.tys j).nO ≤ K.Wb
  nIn : ∀ j < K.nT, (K.tys j).nIn ≤ K.Wb
  rad : sr2lagRad lay ≤ K.Rc

/-- **Size facts** with one size `Y`. -/
structure Sr2lake5Sz (lay : Sr2lakLay) (K : Sr2lake5K) (Y : ℕ) : Prop where
  nB : lay.nB ≤ Y
  dX : lay.dX ≤ Y
  dZ : lay.dZ ≤ Y
  AP : lay.AP ≤ Y
  SP : lay.SP ≤ Y
  RL : lay.RL ≤ Y
  TP : lay.TP ≤ Y
  RT : lay.RT ≤ Y
  dIn : lay.dIn ≤ Y
  mF : lay.mF ≤ Y
  mO : lay.mO ≤ Y
  JT : lay.JT ≤ Y
  FT : lay.FT ≤ Y
  OT : lay.OT ≤ Y
  FS : lay.FS ≤ Y
  Wb : K.Wb ≤ Y
  Rc : K.Rc ≤ Y
  TL : sr2lake5TL K ≤ Y
  ND : sr2lagND lay < 2 ^ Y
  NT : sr2lagNTb lay * (sr2lake4WT lay + 1) < 2 ^ Y

theorem sr2lake5_lt_two_pow (Y : ℕ) {x : ℕ} (h : x ≤ Y) : x < 2 ^ Y :=
  lt_of_le_of_lt h Nat.lt_two_pow_self

theorem sr2lake5_pow4 {Y x : ℕ} (h : x < 2 ^ Y) : x < 2 ^ (4 * Y) :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem sr2lake5_add4 {Y x y : ℕ} (hx : x < 2 ^ Y) (hy : y < 2 ^ Y) : x + y < 2 ^ (4 * Y) := by
  rcases Nat.eq_zero_or_pos Y with h | h
  · subst h; simp at hx hy; subst hx hy; simp
  · have : 2 ^ Y * 2 ≤ 2 ^ (4 * Y) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

theorem sr2lake5_mul4 {Y x y : ℕ} (hx : x < 2 ^ Y) (hy : y < 2 ^ Y) : x * y < 2 ^ (4 * Y) := by
  have h1 : x * y < 2 ^ Y * 2 ^ Y := Nat.mul_lt_mul'' hx hy
  have : 2 ^ Y * 2 ^ Y ≤ 2 ^ (4 * Y) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-! ## 2. The block search -/

/-- The fold `acc ← (k < rec_j[e] ? acc : j)` over the blocks (`nB` at level 5, `LAY` at 1, `k` at
level `lk`, the body at environment length `ℓ`). -/
def sr2lake5eFind (ℓ lk e : ℕ) : Sr2lnkrexE :=
  .red .fold (.v 5) (.c 0) (.lt (.v lk)
    (.ld (.add (.add (.v 1) (.c (28 + e))) (.mul (.c 18) (.v ℓ)))) (.v (ℓ + 1)) (.v ℓ))

namespace Sr2lake5G

variable {L K : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {lay : Sr2lakLay} {φ : Sr2lakDig lay} {FR LAY : ℕ}

/-- A block-record read at any address expression. -/
theorem ldBlk (cx : Sr2lake5Cx L K W) (hm : Sr2lake5M lay φ S PB W ν FR LAY) {idx : Sr2lnkrexE}
    {a β e : ℕ} (hi : Sr2lake5G L W S PB D ν idx env a) (ha : a = LAY + (28 + 18 * β + e))
    (hβ : β < lay.nB) (he : e < 18) (hv : (sr2lakqBlk lay β).getD e 0 < 2 ^ K) :
    Sr2lake5G L W S PB D ν (.ld idx) env ((sr2lakqBlk lay β).getD e 0) := by
  have hl : a < PB := by have := hm.layB; rw [ha]; nlinarith
  exact ldv hi (by have := hm.PBS; omega) (Or.inl hl) (by rw [ha]; exact hm.blk β hβ e he)
    (cx.le hv)

/-- **The block search.** -/
theorem eFind (cx : Sr2lake5Cx L K W) (hm : Sr2lake5M lay φ S PB W ν FR LAY) {ℓ lk e k : ℕ}
    (off : ℕ → ℕ) (hℓ : env.length = ℓ) (h5 : 5 < ℓ) (h5v : env.getD 5 0 = lay.nB)
    (h1 : 1 < ℓ) (h1v : env.getD 1 0 = LAY) (hk : lk < ℓ) (hkv : env.getD lk 0 = k)
    (he : e < 18) (hoff : ∀ β < lay.nB, (sr2lakqBlk lay β).getD e 0 = off β)
    (hob : ∀ β < lay.nB, off β < 2 ^ K) (hnB : lay.nB < 2 ^ K) (hkK : k < 2 ^ K)
    (hLAY : LAY + 28 + 18 * lay.nB ≤ PB) (hnL : lay.nB ≤ L) :
    Sr2lake5G L W S PB D ν (sr2lake5eFind ℓ lk e) env (sr2lake5Find off k lay.nB) := by
  have hFle : ∀ j, sr2lake5Find off k j ≤ j := by
    intro j; induction j with
    | zero => simp [sr2lake5Find]
    | succ j ih => simp only [sr2lake5Find]; split_ifs <;> omega
  have hW0 : ((0 : ℕ) : ℤ) ≤ W := cx.le (by have := cx.pK; omega)
  refine foldI (sr2lake5Find off k) (c hW0) (vat (by omega) h5v (cx.le hnB)) hnL (cx.le1 hnB)
    rfl (fun j hj => ?_) (fun j hj => cx.le (lt_of_le_of_lt (hFle _) (by omega)))
  have hl : (env ++ [j, sr2lake5Find off k j]).length = ℓ + 2 := by simp [hℓ]
  have gl : ∀ n, n < ℓ → (env ++ [j, sr2lake5Find off k j]).getD n 0 = env.getD n 0 :=
    fun n hn => List.getD_append _ _ _ _ (by omega)
  have gj : (env ++ [j, sr2lake5Find off k j]).getD ℓ 0 = j := by
    rw [← hℓ, ← Nat.add_zero env.length, sr2lake5_getD_app]; rfl
  have ga : (env ++ [j, sr2lake5Find off k j]).getD (ℓ + 1) 0 = sr2lake5Find off k j := by
    rw [← hℓ, sr2lake5_getD_app]; rfl
  have hjW : (j : ℤ) ≤ W := cx.le (by omega)
  have haW : ((sr2lake5Find off k j : ℕ) : ℤ) ≤ W := cx.le (lt_of_le_of_lt (hFle _) (by omega))
  have hval : sr2lake5Find off k (j + 1) =
      if k < (sr2lakqBlk lay j).getD e 0 then sr2lake5Find off k j else j := by
    rw [hoff j hj]; rfl
  rw [hval]
  refine lt (vat (by omega) (by rw [gl lk hk, hkv]) (cx.le hkK)) ?_ (fun _ => ?_) (fun _ => ?_)
  · have hlb := hm.layB
    have hA : LAY + (28 + e) + 18 * j < PB := by nlinarith
    have hidx : Sr2lake5G L W S PB D ν (.add (.add (.v 1) (.c (28 + e))) (.mul (.c 18) (.v ℓ)))
        (env ++ [j, sr2lake5Find off k j]) (LAY + (28 + e) + 18 * j) := add (add (vat (k := 1) (y := LAY) (by omega) (by rw [gl 1 h1, h1v])
        (addr hm (n := LAY) (by omega)))
      (c (n := 28 + e) (addr hm (by omega))) (addr hm (n := LAY + (28 + e)) (by omega)))
      (mul (c (n := 18) (cx.le (by have := cx.pK; omega))) (vat (k := ℓ) (y := j) (by omega) gj hjW)
        (addr hm (n := 18 * j) (by omega))) (addr hm hA)
    exact ldBlk cx hm hidx (by ring) hj he (by rw [hoff j hj]; exact hob j hj)
  · exact vat (by omega) ga haW
  · exact vat (by omega) gj hjW

end Sr2lake5G

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, REL: the entry expression (`ModSr2LayAffineKindRamRelExD`)

Prefix `sr2lake5`. Definitions only. The REL entry is one expression `sr2lake5eEnt K` of the
language `Sr2lnkrexE`, evaluated at the arguments `[FR, LAY, O, I, PB]` (levels `0 … 4`).

Levels.
* `5 … 17` (`sr2lake5eTop`): `nB, ND, dX, dZ, FT, OT, FS, WT, 17^dX, 17^dZ, labS, labT, M`,
  `M = NTb · WT`; then `I < M` selects the REL row, else the GT row.
* REL (`sr2lake5eRel`), `18 … 29`: `c = I / WT`, `k = I % WT`, then the base tuple of `c`
  (`dk, c1, dx, c2, ltR, c3, lsR, c4, ltD, lsD`); `k < FT` selects the fixed branch
  `sr2lake5eFix`, else the omitted branch `sr2lake5eOmi`.
* GT (`sr2lake5eGT`): the block type of target `I − M`.

Header fields are read in place (`sr2lake5eH e`), block records through the record base
(`sr2lake5eR lr e`), type constants from the tables (`sr2lake5eC`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

section Defs

variable (K : Sr2lake5K)

/-! ## 1. Small macros -/

/-- Table index `ty · St + r` (`ty` at level `lt`). -/
def sr2lake5eTI (lt : ℕ) (r : Sr2lnkrexE) : Sr2lnkrexE := .add (.mul (.v lt) (.c K.St)) r

/-- Type constant `f` (`[nF, nO, ap, tp, nJ, nIn]`) of the type at level `lt`. -/
def sr2lake5eC (lt f : ℕ) : Sr2lnkrexE := .tab (sr2lake5tC K) (sr2lake5eTI K lt (.c f))

/-- The digit `D(idx) % 17` (`FR` at level 0, `ND` at level 6). -/
def sr2lake5eF (ℓ : ℕ) (idx : Sr2lnkrexE) : Sr2lnkrexE := sr2lake5eD17 ℓ 0 6 idx

/-- `Hi(ls) = ls / (2^RL · 17^SP)`. -/
def sr2lake5eHi (ℓ : ℕ) (x : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lake5eDiv ℓ x (.mul (.pow2 (sr2lake5eH 5)) (sr2lake5eP17 (sr2lake5eH 4)))

/-- Spare digit `d` of the label `x`: `(x / 2^RL % 17^SP) / 17^d % 17`. -/
def sr2lake5eSPd (ℓ : ℕ) (x d : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lake5eXD ℓ (sr2lake5eMod ℓ (sr2lake5eDiv ℓ x (.pow2 (sr2lake5eH 5)))
    (sr2lake5eP17 (sr2lake5eH 4))) d

/-- **The local key** `κ(ls, lt, β)` (labels at `lls`, `llt`; record base at `lr`; type at `lt`). -/
def sr2lake5eKap (ℓ lls llt lr lt : ℕ) : Sr2lnkrexE :=
  .add (.mul (sr2lake5eMod ℓ (sr2lake5eDiv ℓ (sr2lake5eHi ℓ (.v lls)) (.pow2 (sr2lake5eR lr 5)))
      (.pow2 (sr2lake5eC K lt 2))) (.pow2 (sr2lake5eC K lt 3)))
    (sr2lake5eMod ℓ (sr2lake5eDiv ℓ (sr2lake5eDiv ℓ (.v llt) (.pow2 (sr2lake5eH 7)))
      (.pow2 (sr2lake5eR lr 8))) (.pow2 (sr2lake5eC K lt 3)))

/-- `Σ_{t < dX} D17(s·dX + t) · XD(dx, t)` (`s` at `ls`, `dx` at `ldx`). -/
def sr2lake5eES (ℓ ls ldx : ℕ) : Sr2lnkrexE :=
  .red .sum (sr2lake5eH 1) (.c 0)
    (.mul (sr2lake5eF (ℓ + 1) (.add (.mul (.v ls) (sr2lake5eH 1)) (.v ℓ)))
      (sr2lake5eXD (ℓ + 1) (.v ldx) (.v ℓ)))

/-- `P_β(r, col) = D17(OffP + (off_ρ β + r)·dIn + col)`. -/
def sr2lake5ePN (ℓ lr : ℕ) (r col : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lake5eF ℓ (.add (.add (sr2lake5eH 12) (.mul (.add (sr2lake5eR lr 3) r) (sr2lake5eH 11))) col)

/-! ## 2. The visible offset -/

/-- Label coordinate `c` (at level `lc`) of `(ls, lt)`. -/
def sr2lake5eLc (ℓ lls llt lc : ℕ) : Sr2lnkrexE :=
  .lt (.v lc) (sr2lake5eH 3) (sr2lake5eBt ℓ (sr2lake5eHi ℓ (.v lls)) (.v lc))
    (.lt (.v lc) (.add (sr2lake5eH 3) (sr2lake5eH 4))
      (sr2lake5eSPd ℓ (.v lls) (.sub (.v lc) (sr2lake5eH 3)))
      (.lt (.v lc) (.add (.add (sr2lake5eH 3) (sr2lake5eH 4)) (sr2lake5eH 5))
        (sr2lake5eBt ℓ (sr2lake5eMod ℓ (.v lls) (.pow2 (sr2lake5eH 5)))
          (.sub (.sub (.v lc) (sr2lake5eH 3)) (sr2lake5eH 4)))
        (.lt (.v lc) (.add (.add (.add (sr2lake5eH 3) (sr2lake5eH 4)) (sr2lake5eH 5))
            (sr2lake5eH 6))
          (sr2lake5eBt ℓ (sr2lake5eDiv ℓ (.v llt) (.pow2 (sr2lake5eH 7)))
            (.sub (.sub (.sub (.v lc) (sr2lake5eH 3)) (sr2lake5eH 4)) (sr2lake5eH 5)))
          (sr2lake5eBt ℓ (sr2lake5eMod ℓ (.v llt) (.pow2 (sr2lake5eH 7)))
            (.sub (.sub (.sub (.sub (.v lc) (sr2lake5eH 3)) (sr2lake5eH 4)) (sr2lake5eH 5))
              (sr2lake5eH 6))))))

/-- `P_β(0, 0, ls, lt)` at row `r` (level `lrr`). -/
def sr2lake5ePoV (ℓ lls llt lr lrr : ℕ) : Sr2lnkrexE :=
  .red .sum (.add (.add (.add (sr2lake5eH 3) (sr2lake5eH 4)) (sr2lake5eH 5))
      (.add (sr2lake5eH 6) (sr2lake5eH 7))) (.c 0)
    (.mul (sr2lake5ePN (ℓ + 1) lr (.v lrr) (.add (.add (sr2lake5eH 1) (sr2lake5eH 2)) (.v ℓ)))
      (sr2lake5eLc (ℓ + 1) lls llt ℓ))

/-- Local input `c` (level `lc`) of the visible offset. -/
def sr2lake5eVIn (ℓ lls llt lr lt lc : ℕ) : Sr2lnkrexE :=
  .lt (.v lc) (sr2lake5eC K lt 2)
    (sr2lake5eBt ℓ (sr2lake5eHi ℓ (.v lls)) (.add (sr2lake5eR lr 5) (.v lc)))
    (.lt (.v lc) (.add (sr2lake5eC K lt 2) (sr2lake5eC K lt 3))
      (sr2lake5eBt ℓ (sr2lake5eDiv ℓ (.v llt) (.pow2 (sr2lake5eH 7)))
        (.add (sr2lake5eR lr 8) (.sub (.v lc) (sr2lake5eC K lt 2))))
      (.lt (.v lc) (.add (.add (sr2lake5eC K lt 2) (sr2lake5eC K lt 3)) (sr2lake5eC K lt 4))
        (.lt (.add (sr2lake5eR lr 4) (.sub (.sub (.v lc) (sr2lake5eC K lt 2)) (sr2lake5eC K lt 3)))
            (sr2lake5eH 1) (.c 0)
          (sr2lake5eSPd ℓ (.v lls)
            (.sub (.add (sr2lake5eR lr 4) (.sub (.sub (.v lc) (sr2lake5eC K lt 2))
              (sr2lake5eC K lt 3))) (sr2lake5eH 1))))
        (.lett (.sub (.sub (.sub (.v lc) (sr2lake5eC K lt 2)) (sr2lake5eC K lt 3))
            (sr2lake5eC K lt 4))
          (sr2lake5ePoV (ℓ + 1) lls llt lr ℓ))))

/-- The local table entry `Lt(q, c)` (`q` at `lq`, `c` at `lc`). -/
def sr2lake5eLt (lt lq lc : ℕ) : Sr2lnkrexE :=
  .tab (sr2lake5tLt K) (sr2lake5eTI K lt (.add (.mul (.v lq) (.c K.Wb)) (.v lc)))

/-- **The visible offset** `Vis(ls, lt, β, q)`. -/
def sr2lake5eVis (ℓ lls llt lr lt lq : ℕ) : Sr2lnkrexE :=
  .red .sum (sr2lake5eC K lt 5) (.c 0)
    (.mul (sr2lake5eLt K lt lq ℓ) (sr2lake5eVIn K (ℓ + 1) lls llt lr lt ℓ))

/-! ## 3. The hidden shift -/

/-- `J(x, 0)` at chunk entry `c'` (level `lc`). -/
def sr2lake5eJN (ℓ ldx lr lc : ℕ) : Sr2lnkrexE :=
  .lt (.add (sr2lake5eR lr 4) (.v lc)) (sr2lake5eH 1)
    (sr2lake5eXD ℓ (.v ldx) (.add (sr2lake5eR lr 4) (.v lc)))
    (.red .sum (sr2lake5eH 1) (.c 0)
      (.mul (sr2lake5eF (ℓ + 1) (.add (.add (sr2lake5eH 13)
          (.mul (.sub (.add (sr2lake5eR lr 4) (.v lc)) (sr2lake5eH 1)) (sr2lake5eH 1))) (.v ℓ)))
        (sr2lake5eXD (ℓ + 1) (.v ldx) (.v ℓ))))

/-- `P_β(x, k, 0, 0)` at row `r` (level `lrr`). -/
def sr2lake5ePoN (ℓ ldx ldk lr lrr : ℕ) : Sr2lnkrexE :=
  .add (.red .sum (sr2lake5eH 1) (.c 0)
      (.mul (sr2lake5ePN (ℓ + 1) lr (.v lrr) (.v ℓ)) (sr2lake5eXD (ℓ + 1) (.v ldx) (.v ℓ))))
    (.red .sum (sr2lake5eH 2) (.c 0)
      (.mul (sr2lake5ePN (ℓ + 1) lr (.v lrr) (.add (sr2lake5eH 1) (.v ℓ)))
        (sr2lake5eXD (ℓ + 1) (.v ldk) (.v ℓ))))

/-- Local input `c` (level `lc`) of the hidden shift. -/
def sr2lake5eHIn (ℓ ldx ldk lr lt lc : ℕ) : Sr2lnkrexE :=
  .lt (.v lc) (.add (sr2lake5eC K lt 2) (sr2lake5eC K lt 3)) (.c 0)
    (.lt (.v lc) (.add (.add (sr2lake5eC K lt 2) (sr2lake5eC K lt 3)) (sr2lake5eC K lt 4))
      (.lett (.sub (.sub (.v lc) (sr2lake5eC K lt 2)) (sr2lake5eC K lt 3))
        (sr2lake5eJN (ℓ + 1) ldx lr ℓ))
      (.lett (.sub (.sub (.sub (.v lc) (sr2lake5eC K lt 2)) (sr2lake5eC K lt 3))
          (sr2lake5eC K lt 4))
        (sr2lake5ePoN (ℓ + 1) ldx ldk lr ℓ)))

/-- **The hidden shift** `OH(dx, dk, β, q)`. -/
def sr2lake5eOH (ℓ ldx ldk lr lt lq : ℕ) : Sr2lnkrexE :=
  .red .sum (sr2lake5eC K lt 5) (.c 0)
    (.mul (sr2lake5eLt K lt lq ℓ) (sr2lake5eHIn K (ℓ + 1) ldx ldk lr lt ℓ))

end Defs

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
| Stub | Part | Size |
|---|---|---|
| `sr2so_pipe_rate` | RAM: the per-kid pipeline `Sr2SolsPipe K` (spec call, `w'`, reduce, radix-merge with inverse lists, orient, W7 batcher with kid calls, map back, expand) | L |
| `sr2so_cost_le` | math: at the routed kid, `sr2soPipeCost ≤ C (log N+1)^K N^{2η} charge_c` | M |

Notes for `sr2so_pipe_rate`:
* merge by **binary radix passes** (`w'` stable `countSort` passes with 2 buckets, then by name,
  then by row/cell), never with `2^{w'}`-sized buckets: `2^{w'}` is not paid by the charge;
* the batcher is called with an all-true mask of strides `mI = mJ = 0` (one word `1`);
* kid capacities `sr2soCaps` satisfy `Sr2NodePre` (`numI ≤ 4·size(A − X)` since
  `⌊ℓA⌋ − ⌊ℓX⌋ ≤ ⌊ℓ(A−X)⌋ + 1`; `2^{w'} ≤ 16·size(w_K)` by `w' ≤ dyK + 4`); per-batch
  materialization is `≤ 4·N^{F_K − d_K}` by `Sr2KidRoom` and `0 ≤ R_K`;
* the spec call `C (log₂N + es'.sum + 2)^K` is polylog by `Sr2DomBd K`.

Notes for `sr2so_cost_le`: the inequalities are those of the per-tuple cost table in
`ModSr2StepCorrStubs` (pad term of `Sr2RouteOK`, `Sr2KidRoom`, sizes of `Sr2CorrTupPre`,
`I_{w'} ≤ redI(w') ≤ 4·phase_c` by `pre_ne` and `sr2sc_redI_order_le`, `charge_c ≥ 1`). Caveat:
the `P = 1 + n1/nI` term with `nI = 2^{dyA − dyX}` needs `X ≥ 0` on one side (kid `X_K ≥ 0`, or
the unswapped child `X_c = X + r ≥ 0`, i.e. population shares `r ≥ 0`); report if it fails.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option linter.unusedVariables false in
/-- **RAM: the per-kid pipeline.** -/
def sr2so_pipe_rate.stmt {K : Sr2NodeSpec} {k : ℕ} (hk : SrNodeRate2 K) (hspec : Sr2SpecImpl K k)
    (har : Sr2Arity K k) (hbd : Sr2DomBd K) (_ : Sr2SolsPipe K) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Math: the pipeline cost at the routed kid is within the per-tuple charge.** -/
def sr2so_cost_le.stmt {S : Sr2NodeSpec} {L : Sr2LaySpec} {b : ℕ → ℕ → List ℚ → ℚ} {n : ℕ}
    {kids : Fin n → Sr2NodeSpec} {route : Sr2Route n} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L)
    (hret : ∀ xs, S.dom xs → ∀ p < L.np, ∀ α < L.na p,
      S.d xs + 3 * sr2LSlack / 4 ≤ b p α xs + L.gain p α xs)
    (hroute : Sr2RouteOK S L b kids route) {η : ℚ} (hη : 0 < η) (_ :
    ∃ (C : ℝ) (Kc : ℕ), 0 ≤ C ∧
      ∀ (N : ℕ) (es : List ℕ) {numR numJ w nP : ℕ} (c : Sr2Tup numR numJ w nP),
        2 ≤ N → S.dom (es.map (srExchRate N)) →
        Sr2TightOrd N (S.w (es.map (srExchRate N))) w →
        Sr2CorrTupPre S L N es η c →
        sr2soPipeCost (kids (route (max 1 (Nat.log2 N)) c.pop es c.sig).1) N
            (route (max 1 (Nat.log2 N)) c.pop es c.sig).2.1 c
            (route (max 1 (Nat.log2 N)) c.pop es c.sig).2.2 ≤
          C * (Real.log (N : ℝ) + 1) ^ Kc * (N : ℝ) ^ (2 * (η : ℝ)) *
            sr2scCharge S L b (sr2stWc kids route) N es c) :
    Prop := True

end APSPResearch.Modular.SharedRows

end
end

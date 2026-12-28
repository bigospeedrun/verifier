module

public import Submission.M115
public import Submission.M119
public import Submission.M127
public import Submission.M128
public import Submission.M129
public import Submission.M134
public import Submission.M139
public meta import Submission.M3
public import Submission.M72
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# W16(a) affine kind, item 1: layout admissibility `Sr2lagLayOK` (`ModSr2LayAffineKindGeoOK`)

The block-local conditions a layout must meet for the frame of `sr2lagDat` to be sound. Everything
is stated **locally**, on one base type `τ` and one seed code `i` (a whole omitted frame table), so
the recipe (piece C) proves it by a finite check per type, independent of `φ` and of the instance.

* `sr2lagKSlot τ i κ q`, `sr2lagKOri τ i κ q`: the omitted frame table decoded from a seed code
  (equal to `sr2lagOSlot/OOri φ β κ q` when `i = sr2lagSeedCode φ β`).
* `sr2lagLAT/LRepT/LNameT τ`: the local pure action, representative and name on a base type
  (`sr2lagLAct/LRep/LName β` unfold to these at `τ = lay.ty β`).
* `sr2lagLocW τ i os ot apv tpv Jv`: the local omitted word of a point with block omitted source
  bits `os`, target bits `ot`, local key `(apv, tpv)` and mixed-word chunk `Jv` (pure inputs are
  absorbed by the local name).
* `sr2lagKeyL τ os apv Jv`: the local key (`sr2lagKeyB` in local form).
* `Sr2lagRecOK τ M r i`: the record `r` of seed code `i` is valid, has the factor's dimensions at
  `M`, and represents the local incidence; `Sr2lagLayOK lay M`: every block has a type `< nTy` and
  every record of every type is OK.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Local

variable (τ : Sr2lakTy)

/-- Frame code of local key `κ` inside a seed code. -/
def sr2lagKC (i κ : ℕ) : ℕ := i / sr2lagSeedW τ ^ κ % sr2lagSeedW τ

/-- Omitted slot of common site `q` under local key `κ`, decoded from seed code `i`. -/
def sr2lagKSlot (i κ q : ℕ) : ℕ := sr2lagPerm τ.nO (sr2lagKC τ i κ) q

/-- Omitted orientation of common site `q` under local key `κ`, decoded from seed code `i`. -/
def sr2lagKOri (i κ q : ℕ) : SrAff17 :=
  sr2lagAff (sr2lagKC τ i κ / Nat.factorial τ.nO / 272 ^ q % 272)

/-- Local table on a local input. -/
def sr2lagLocT (q : ℕ) (inp : ℕ → ZMod 17) : ZMod 17 := ∑ c ∈ range τ.nIn, τ.Lt q c * inp c

/-- Local input `(ap bits, tp bits, J, pure)`. -/
def sr2lagInpT (apb tpb J pr : ℕ → ZMod 17) (c : ℕ) : ZMod 17 :=
  if c < τ.ap then apb c else if c < τ.ap + τ.tp then tpb (c - τ.ap)
  else if c < τ.ap + τ.tp + τ.nJ then J (c - τ.ap - τ.tp)
  else pr (c - τ.ap - τ.tp - τ.nJ)

/-- Local pure action. -/
def sr2lagLAT (p : Fin τ.rho → ZMod 17) (w : SrSites17 τ.nO) : SrSites17 τ.nO := fun q =>
  srShift17ActWord (sr2lagLocT τ q.val (sr2lagInpT τ (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun c => if h : c < τ.rho then p ⟨c, h⟩ else 0))) (w q)

/-- Local pure representative. -/
def sr2lagLRepT (w : SrSites17 τ.nO) : SrSites17 τ.nO :=
  letI := sr2lagOrdS τ.nO
  (univ.image fun p => sr2lagLAT τ p w).min' ⟨_, mem_image_of_mem _ (mem_univ 0)⟩

/-- Local name: rank of the local representative. -/
def sr2lagLNameT (w : SrSites17 τ.nO) : ℕ :=
  ((univ.image (sr2lagLRepT τ)).filter fun r =>
    sr2lagCodeS _ r < sr2lagCodeS _ (sr2lagLRepT τ w)).card

/-- Bit `c` of `n` as a field element. -/
def sr2lagBitZ (n c : ℕ) : ZMod 17 := if n.testBit c then 1 else 0

/-- **The local omitted word**: site `q` reads slot `KSlot κ q` of the block's physical omitted
section (source bits `os`, target bits `ot`), oriented by `KOri κ q`, then shifted back by the
visible-plus-fixed local offset `L(apv, tpv, Jv, 0)`; `κ = apv · 2^tp + tpv`. -/
def sr2lagLocW (i os ot apv tpv : ℕ) (Jv : Fin τ.nJ → ZMod 17) : SrSites17 τ.nO := fun q =>
  srShift17ActWord (-(sr2lagLocT τ q.val (sr2lagInpT τ (sr2lagBitZ apv) (sr2lagBitZ tpv)
      (fun c => if h : c < τ.nJ then Jv ⟨c, h⟩ else 0) (fun _ => 0))))
    (srAff17ActWord (sr2lagKOri τ i (apv * 2 ^ τ.tp + tpv) q.val)
      (sr2lagPhys (τ.oM.getD (sr2lagKSlot τ i (apv * 2 ^ τ.tp + tpv) q.val) 0)
        os.testBit ot.testBit
        (sr2lagSlotS τ.oM (sr2lagKSlot τ i (apv * 2 ^ τ.tp + tpv) q.val))
        (sr2lagSlotT τ.oM (sr2lagKSlot τ i (apv * 2 ^ τ.tp + tpv) q.val))))

/-- **The local key** `(omitted sources, a_proj, J)`. -/
def sr2lagKeyL (os apv : ℕ) (Jv : Fin τ.nJ → ZMod 17) : ℕ :=
  (os * 2 ^ τ.ap + apv) * 17 ^ τ.nJ + sr2lagEnc17 τ.nJ fun c => if h : c < τ.nJ then Jv ⟨c, h⟩ else 0

/-- **A record is OK** for seed code `i` of base type `τ` at block parameter `M`: valid W12 record,
the base factor's dimensions, enough keys, every local name of an incident local word is an
incident name of its key (sparse types), the pair `(0, 0)` is incident (dense types), and the dummy
pair is incident. -/
structure Sr2lagRecOK (M : ℕ) (r : Sr2lakRec) (i : ℕ) : Prop where
  valid : r.R.Valid
  A_pos : 0 < r.R.A
  B_pos : 0 < r.R.B
  abu_pos : 0 < r.abu
  E_pos : 0 < r.R.E
  keyE : r.R.nKey * r.R.E ≤ r.abu
  dimA : (incDimsPow (τ.fac.dims1 M) τ.fac.mult).ACU = r.R.A
  dimB : (incDimsPow (τ.fac.dims1 M) τ.fac.mult).ABU = r.abu
  dimC : (incDimsPow (τ.fac.dims1 M) τ.fac.mult).CU = r.R.B
  /-- sparse types: every local name (all words, receivers too) fits the W12 name space -/
  norb : τ.dense = false → (univ.image (sr2lagLRepT τ)).card ≤ r.R.A * r.R.B
  nkey : τ.dense = false → 2 ^ τ.oS * 2 ^ τ.ap * 17 ^ τ.nJ ≤ r.R.nKey
  inc : τ.dense = false → ∀ os < 2 ^ τ.oS, ∀ ot < 2 ^ τ.oT, ∀ apv < 2 ^ τ.ap, ∀ tpv < 2 ^ τ.tp,
    ∀ Jv : Fin τ.nJ → ZMod 17,
      sr2lagLNameT τ (sr2lagLocW τ i os ot apv tpv Jv) < r.R.A * r.R.B ∧
        sr2lagLNameT τ (sr2lagLocW τ i os ot apv tpv Jv) ∈ r.R.names (sr2lagKeyL τ os apv Jv)
  y0_lt : r.y0 < r.R.A * r.R.B
  key0_lt : r.key0 < r.R.nKey
  y0_mem : r.y0 ∈ r.R.names r.key0
  /-- dense types: the trivial pair `(0, 0)` is incident (all names and keys are `0`) -/
  dense_inc : τ.dense = true → 0 < r.R.A * r.R.B ∧ 0 < r.R.nKey ∧ 0 ∈ r.R.names 0

end Local

/-- **Layout admissibility** at block parameter `M`: block types are in range, slot masks are
17-bit, and every seed code of every type has an OK record. -/
structure Sr2lagLayOK (lay : Sr2lakLay) (M : ℕ) : Prop where
  t_pos : 0 < lay.t
  /-- enough local pure digits for an injective pure projection (`sr2lagPhi0`) -/
  rho_ge : lay.dZ ≤ lay.RHO
  blkTy_lt : ∀ β < lay.nB, lay.blkTy β < lay.nTy
  mask_lt : ∀ j < lay.nTy, ∀ m ∈ (lay.tys j).fM ++ (lay.tys j).oM, m < 2 ^ 17
  rec_ok : ∀ j < lay.nTy, ∀ i < sr2lagNSeed (lay.tys j),
    Sr2lagRecOK (lay.tys j) M ((lay.tys j).recs i) i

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
# W16(a) affine kind, piece A: consequences of `Sr2lagLayOK` (`ModSr2LayAffineKindGeoOKLem`)

* `sr2lag_seed_lt`: seed codes are `< sr2lagNSeed`.
* `sr2lag_mem_grp`, `sr2lag_gty_ref`: the refined groups are exactly the refined types of blocks.
* `sr2lag_us_len`: one `U`-group per refined group.
* `sr2lag_locOK`: `Sr2lakLocOK (sr2lagEnt lay M φ) (sr2lagLoc' lay φ)`.
* `sr2lag_y_lt`: every point's local name (receivers too) fits its group's name space.
* `sr2lag_cov`: every block occupies a slot.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## Mixed-radix bounds -/

theorem sr2lago_digits_lt {B : ℕ} (f : ℕ → ℕ) (hf : ∀ q, f q < B) :
    ∀ n, ∑ q ∈ range n, B ^ q * f q < B ^ n
  | 0 => by simp
  | n + 1 => by
      rw [sum_range_succ, pow_succ]
      have h1 := sr2lago_digits_lt f hf n
      have h2 := hf n
      have h3 : B ^ n * (f n + 1) ≤ B ^ n * B := Nat.mul_le_mul_left _ h2
      nlinarith

section Seed

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2lag_seedW_pos (τ : Sr2lakTy) : 0 < sr2lagSeedW τ :=
  Nat.mul_pos (Nat.factorial_pos _) (by positivity)

theorem sr2lag_kcode_lt (β κ : ℕ) : sr2lagKCode φ β κ < sr2lagSeedW (lay.ty β) := by
  unfold sr2lagKCode sr2lagSeedW
  have h1 := Nat.mod_lt (sr2lagD φ (sr2lagOFix lay β κ)) (Nat.factorial_pos (lay.ty β).nO)
  have h2 : ∑ q ∈ range (lay.ty β).nO, 272 ^ q * (sr2lagD φ (sr2lagOFix lay β κ + 1 + q) % 272) <
      272 ^ (lay.ty β).nO :=
    sr2lago_digits_lt _ (fun q => Nat.mod_lt _ (by norm_num)) _
  set F := Nat.factorial (lay.ty β).nO
  set S := ∑ q ∈ range (lay.ty β).nO, 272 ^ q * (sr2lagD φ (sr2lagOFix lay β κ + 1 + q) % 272)
  have : F * (S + 1) ≤ F * 272 ^ (lay.ty β).nO := Nat.mul_le_mul_left _ h2
  nlinarith

/-- **Seed codes are in range.** -/
theorem sr2lag_seed_lt (β : ℕ) : sr2lagSeedCode φ β < sr2lagNSeed (lay.ty β) :=
  sr2lago_digits_lt _ (sr2lag_kcode_lt φ β) _

/-! ## Refined groups -/

theorem sr2lag_mem_grp {r : ℕ × ℕ} : r ∈ sr2lagGrp φ ↔ ∃ β < lay.nB, sr2lagRef φ β = r := by
  simp [sr2lagGrp, List.mem_mergeSort, List.mem_dedup]

/-- The refined type of a present group is that of one of its blocks. -/
theorem sr2lag_gty_ref {g : ℕ} (hg : g < (sr2lagGrp φ).length) :
    ∃ β < lay.nB, sr2lagRef φ β = sr2lagGTy φ g := by
  apply (sr2lag_mem_grp φ).1
  simp only [sr2lagGTy, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg, Option.getD_some]
  exact List.getElem_mem hg

theorem sr2lag_gblks_ref {g β : ℕ} (h : β ∈ sr2lagGBlks φ g) :
    β < lay.nB ∧ sr2lagRef φ β = sr2lagGTy φ g := by
  simpa [sr2lagGBlks] using h

theorem sr2lag_slot_mem {s g c β : ℕ} (h : sr2lagSlotBlk φ s g c = some β) :
    β ∈ sr2lagGBlks φ g := by
  unfold sr2lagSlotBlk at h
  exact List.mem_of_getElem? h

end Seed

/-! ## The entry -/

theorem sr2lag_dims1_scale (k : ℕ) (f : IncFactor) (M : ℕ) :
    (sr2itScale k f).dims1 M = f.dims1 M := by
  cases f <;> rfl

theorem sr2lag_mult_scale (k : ℕ) (f : IncFactor) : (sr2itScale k f).mult = k * f.mult := by
  cases f <;> rfl

section Ent

variable {lay : Sr2lakLay} (M : ℕ) (φ : Sr2lakDig lay)

theorem sr2lag_us_len : (sr2lnkfUs (sr2lagEnt lay M φ)).length = (sr2lagGrp φ).length := by
  simp [sr2lnkfUs, incMixUs, sr2lagEnt]

/-- The `U`-group of refined group `g`. -/
theorem sr2lag_us_get {g : ℕ} (hg : g < (sr2lagGrp φ).length) :
    (sr2lnkfUs (sr2lagEnt lay M φ)).getD g (1, 1, 1) =
      (((incDimsPow (((lay.tys (sr2lagGTy φ g).1).fac).dims1 M)
          ((lay.tys (sr2lagGTy φ g).1).fac.mult)).ACU) ^ sr2lagKK φ g,
        ((incDimsPow (((lay.tys (sr2lagGTy φ g).1).fac).dims1 M)
          ((lay.tys (sr2lagGTy φ g).1).fac.mult)).ABU) ^ sr2lagKK φ g,
        ((incDimsPow (((lay.tys (sr2lagGTy φ g).1).fac).dims1 M)
          ((lay.tys (sr2lagGTy φ g).1).fac.mult)).CU) ^ sr2lagKK φ g) := by
  simp only [sr2lnkfUs, incMixUs, sr2lagEnt, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hg, Option.map_some, Option.getD_some, sr2lag_dims1_scale,
    sr2lag_mult_scale, incDimsPow, ← pow_mul, Nat.mul_comm (sr2lagKK φ g)]

end Ent

/-! ## Consequences of `Sr2lagLayOK` -/

section OK

variable {lay : Sr2lakLay} {M : ℕ} (hok : Sr2lagLayOK lay M) (φ : Sr2lakDig lay)
include hok

/-- The record of a present group is OK. -/
theorem sr2lag_grec_ok {g : ℕ} (hg : g < (sr2lagGrp φ).length) :
    Sr2lagRecOK (lay.tys (sr2lagGTy φ g).1) M (sr2lagGRec φ g) (sr2lagGTy φ g).2 := by
  obtain ⟨β, hβ, hr⟩ := sr2lag_gty_ref φ hg
  unfold sr2lagGRec
  rw [← hr]
  exact hok.rec_ok _ (hok.blkTy_lt β hβ) _ (sr2lag_seed_lt φ β)

/-- **The local tables are OK.** -/
theorem sr2lag_locOK : Sr2lakLocOK (sr2lagEnt lay M φ) (sr2lagLoc' lay φ) := by
  intro g hg
  rw [sr2lag_us_len] at hg
  have h := sr2lag_grec_ok hok φ hg
  have hU := sr2lag_us_get M φ hg
  simp only [sr2lnkfA, sr2lnkfB, sr2lnkfC, List.getD_eq_getElem?_getD, List.getElem?_map]
  simp only [List.getD_eq_getElem?_getD] at hU
  rw [Option.getD_map (f := fun u : ℕ × ℕ × ℕ => u.1) (x := (1, 1, 1)),
    Option.getD_map (f := fun u : ℕ × ℕ × ℕ => u.2.1) (x := (1, 1, 1)),
    Option.getD_map (f := fun u : ℕ × ℕ × ℕ => u.2.2) (x := (1, 1, 1)), hU]
  exact ⟨h.valid, h.A_pos, h.B_pos, h.abu_pos, h.E_pos, h.keyE,
    by simp [sr2lagLoc', h.dimA], by simp [sr2lagLoc', h.dimB], by simp [sr2lagLoc', h.dimC]⟩

omit hok in
/-- A local name is smaller than the number of local orbits. -/
theorem sr2lag_lname_lt (β : ℕ) (w : SrSites17 (lay.ty β).nO) :
    sr2lagLName (lay := lay) β w < (univ.image (sr2lagLRep (lay := lay) β)).card := by
  unfold sr2lagLName
  apply card_lt_card
  refine (filter_ssubset).2 ⟨sr2lagLRep β w, mem_image_of_mem _ (mem_univ _), lt_irrefl _⟩

/-- **Every point's local name fits the name space of its group.** -/
theorem sr2lag_y_lt {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (P : Fin numR × Fin nP)
    (s g c : ℕ) (hg : g < (sr2lagGrp φ).length) :
    (sr2lagPts lay φ π).y P s g c <
      ((sr2lagLoc' lay φ).R g).A * ((sr2lagLoc' lay φ).R g).B := by
  have h := sr2lag_grec_ok hok φ hg
  simp only [sr2lagPts, sr2lagLoc']
  rcases hsl : sr2lagSlotBlk φ s g c with _ | β
  · exact h.y0_lt
  · obtain ⟨-, hr⟩ := sr2lag_gblks_ref φ (sr2lag_slot_mem φ hsl)
    have hty : lay.ty β = lay.tys (sr2lagGTy φ g).1 := by
      rw [← hr]; rfl
    by_cases hd : (lay.ty β).dense = true
    · simp only [hd, ite_true]
      exact (h.dense_inc (hty ▸ hd)).1
    · simp only [hd, if_false, Bool.false_eq_true]
      refine lt_of_lt_of_le (sr2lag_lname_lt β _) ?_
      have hn := h.norb (by rw [← hty]; simpa using hd)
      revert hn
      generalize hT : lay.tys (sr2lagGTy φ g).1 = T at hty
      subst hty
      intro hn
      exact hn

/-- **Every block occupies a slot.** -/
theorem sr2lag_cov : ∀ β < lay.nB, ∃ s < lay.t, ∃ g < (sr2lagGrp φ).length,
    ∃ c < sr2lagKK φ g, sr2lagSlotBlk φ s g c = some β := by
  intro β hβ
  have hmem : sr2lagRef φ β ∈ sr2lagGrp φ := (sr2lag_mem_grp φ).2 ⟨β, hβ, rfl⟩
  set g := (sr2lagGrp φ).idxOf (sr2lagRef φ β)
  have hg : g < (sr2lagGrp φ).length := List.idxOf_lt_length_iff.2 hmem
  have hgt : sr2lagGTy φ g = sr2lagRef φ β := by
    simp only [sr2lagGTy, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg,
      Option.getD_some, g, List.getElem_idxOf]
  have hb : β ∈ sr2lagGBlks φ g := by
    simp [sr2lagGBlks, hβ, hgt]
  set i := (sr2lagGBlks φ g).idxOf β
  have hi : i < (sr2lagGBlks φ g).length := List.idxOf_lt_length_iff.2 hb
  have ht := hok.t_pos
  refine ⟨i % lay.t, Nat.mod_lt _ ht, g, hg, i / lay.t, ?_, ?_⟩
  · unfold sr2lagKK sr2itCopies
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le ht]
    have h1 := Nat.div_mul_le_self i lay.t
    rw [Nat.add_mul, one_mul]
    generalize i / lay.t * lay.t = a at h1 ⊢
    omega
  · unfold sr2lagSlotBlk
    rw [Nat.mul_comm, Nat.div_add_mod, List.getElem?_eq_getElem hi, List.getElem_idxOf]

end OK

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind, piece B: the hypotheses from layout admissibility
(`ModSr2LayAffineKindLabHyp`)

`sr2lal_hyp`: `Sr2lagLayOK lay M` (piece A) plus the good-`φ` rank bound give `Sr2lalHyp` at the
frame datum's entry `sr2lagEnt lay M φ` and power `lay.t`. `sr2lal_labOK_dat`: the resulting
exactness for the datum `sr2lagDat`.
-/

namespace APSPResearch.Modular.SharedRows

variable {lay : Sr2lakLay} {M : ℕ} (φ : Sr2lakDig lay) {numR numI numJ w nP : ℕ}
  (π : Fin numJ → Fin nP)

/-- **Piece B's hypotheses from piece A's admissibility.** -/
theorem sr2lal_hyp (hok : Sr2lagLayOK lay M)
    (hrk : ∀ P : Fin numR × Fin nP,
      sr2lagRankB φ (sr2lagCB φ (sr2lagU φ P.1.val P.2.val) (sr2lagV φ P.1.val P.2.val)) <
        sr2lagRKr lay) :
    Sr2lalHyp lay φ (sr2lagEnt lay M φ) lay.t numR π where
  loc := sr2lag_locOK hok φ
  y_lt P s _ g hg c _ := sr2lag_y_lt hok φ π P s g c (by rwa [sr2lag_us_len] at hg)
  cov β hβ := by
    obtain ⟨s, hs, g, hg, c, hc, h⟩ := sr2lag_cov hok φ β hβ
    exact ⟨s, hs, g, by rw [sr2lag_us_len]; exact hg, c, hc, h⟩
  rk := hrk

/-- **Piece B at the frame datum**: the labelling of `sr2lagDat` is exact. -/
theorem sr2lal_labOK_dat (inst : SrListInst numR numI numJ w) (v₀ : Fin numR) (j₀ : Fin numJ)
    (hok : Sr2lagLayOK lay M)
    (hrk : ∀ P : Fin numR × Fin nP,
      sr2lagRankB φ (sr2lagCB φ (sr2lagU φ P.1.val P.2.val) (sr2lagV φ P.1.val P.2.val)) <
        sr2lagRKr lay)
    (hdec : ∀ j₁ j₂ : Fin numJ, π j₁ = π j₂ → j₁.val / nP = j₂.val / nP → j₁ = j₂) :
    Sr2lvtLabOK inst π ((sr2lagDat lay M π v₀ j₀ φ).frame π) (sr2lagDat lay M π v₀ j₀ φ).lab ∧
      Sr2lvtRpOK inst π ((sr2lagDat lay M π v₀ j₀ φ).frame π) (sr2lagDat lay M π v₀ j₀ φ).lab :=
  sr2lal_labOK φ inst π v₀ j₀ (sr2lal_hyp φ π hok hrk) hdec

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
# W16(a) affine kind, piece A: the row-rank bound (`ModSr2LayAffineKindGeoRank`)
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Block-major indexing of the omitted sites -/

section Blocks

/-- Prefix sums. -/
def sr2lagrOff (n : ℕ → ℕ) (β : ℕ) : ℕ := ∑ i ∈ range β, n i

theorem sr2lagr_off_succ (n : ℕ → ℕ) (β : ℕ) :
    sr2lagrOff n (β + 1) = sr2lagrOff n β + n β := by
  unfold sr2lagrOff; rw [sum_range_succ]

theorem sr2lagr_off_mono (n : ℕ → ℕ) {β β' : ℕ} (h : β ≤ β') :
    sr2lagrOff n β ≤ sr2lagrOff n β' :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

theorem sr2lagr_off_lt (n : ℕ → ℕ) {β β' q : ℕ} (h : β < β') (hq : q < n β) :
    sr2lagrOff n β + q < sr2lagrOff n β' := by
  have := sr2lagr_off_mono n (Nat.succ_le_of_lt h)
  rw [sr2lagr_off_succ] at this
  omega

/-- The block-major position map. -/
def sr2lagrF (nb : ℕ) (n : ℕ → ℕ) (b : (β : Fin nb) × Fin (n β)) : Fin (sr2lagrOff n nb) :=
  ⟨sr2lagrOff n b.1.val + b.2.val, sr2lagr_off_lt n b.1.isLt b.2.isLt⟩

theorem sr2lagrF_inj (nb : ℕ) (n : ℕ → ℕ) : Function.Injective (sr2lagrF nb n) := by
  rintro ⟨β, q⟩ ⟨β', q'⟩ h
  have h' : sr2lagrOff n β.val + q.val = sr2lagrOff n β'.val + q'.val := congrArg Fin.val h
  have hβ : β = β' := by
    rcases lt_trichotomy β.val β'.val with hl | he | hg
    · have := sr2lagr_off_lt n hl q.isLt; omega
    · exact Fin.ext he
    · have := sr2lagr_off_lt n hg q'.isLt; omega
  subst hβ
  have hq : q = q' := Fin.ext (by omega)
  subst hq; rfl

theorem sr2lagr_card_sigma (nb : ℕ) (n : ℕ → ℕ) :
    Fintype.card ((β : Fin nb) × Fin (n β)) = sr2lagrOff n nb := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  unfold sr2lagrOff
  exact Fin.sum_univ_eq_sum_range n nb

theorem sr2lagrF_surj (nb : ℕ) (n : ℕ → ℕ) : Function.Surjective (sr2lagrF nb n) :=
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨sr2lagrF_inj nb n, by rw [sr2lagr_card_sigma, Fintype.card_fin]⟩).2

/-- The block-major site list. -/
def sr2lagrL (nb : ℕ) (n : ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range nb).flatMap fun β => (List.range (n β)).map fun q => (β, q)

theorem sr2lagr_L_length (nb : ℕ) (n : ℕ → ℕ) : (sr2lagrL nb n).length = sr2lagrOff n nb := by
  induction nb with
  | zero => simp [sr2lagrL, sr2lagrOff]
  | succ k ih =>
    unfold sr2lagrL at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, sr2lagr_off_succ]
    simp

theorem sr2lagr_L_getD (nb : ℕ) (n : ℕ → ℕ) {β q : ℕ} (hβ : β < nb) (hq : q < n β) (d : ℕ × ℕ) :
    (sr2lagrL nb n).getD (sr2lagrOff n β + q) d = (β, q) := by
  induction nb with
  | zero => omega
  | succ k ih =>
    have hlen := sr2lagr_L_length k n
    unfold sr2lagrL at ih hlen ⊢
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_or_ge β k with hk | hk
    · have hlt : sr2lagrOff n β + q < ((List.range k).flatMap fun β =>
          (List.range (n β)).map fun q => (β, q)).length := by
        rw [hlen]; exact sr2lagr_off_lt n hk hq
      rw [List.getD_append _ _ _ _ hlt]
      exact ih hk
    · have hβk : β = k := by omega
      subst hβk
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega)]
      simp [hlen]
      rw [List.getElem?_eq_getElem (by simpa using hq)]
      simp

end Blocks

section Sites

variable {lay : Sr2lakLay}

/-- **Every omitted site is `(β, q)` at position `off β + q`.** -/
theorem sr2lagr_site (s : Fin lay.mO) :
    ∃ (β : Fin lay.nB) (q : Fin (lay.ty β.val).nO),
      s.val = lay.off (·.nO) β.val + q.val ∧ sr2lagOS (lay := lay) s.val = (β.val, q.val) := by
  obtain ⟨⟨β, q⟩, hb⟩ := sr2lagrF_surj lay.nB (fun i => (lay.ty i).nO) s
  have hs : s.val = sr2lagrOff (fun i => (lay.ty i).nO) β.val + q.val := by
    rw [← hb]; rfl
  refine ⟨β, q, hs, ?_⟩
  unfold sr2lagOS
  rw [hs]
  exact sr2lagr_L_getD lay.nB (fun i => (lay.ty i).nO) β.isLt q.isLt _

theorem sr2lagr_pos_lt (β : Fin lay.nB) (q : Fin (lay.ty β.val).nO) :
    lay.off (·.nO) β.val + q.val < lay.mO :=
  sr2lagr_off_lt (fun i => (lay.ty i).nO) β.isLt q.isLt

theorem sr2lagr_OS_pos (β : Fin lay.nB) (q : Fin (lay.ty β.val).nO) :
    sr2lagOS (lay := lay) (lay.off (·.nO) β.val + q.val) = (β.val, q.val) :=
  sr2lagr_L_getD lay.nB (fun i => (lay.ty i).nO) β.isLt q.isLt _

end Sites

/-! ## 2. The injectivity hypothesis -/

section PInj

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- **Injectivity of the pure projection**: every nonzero global pure label moves some local pure
input. -/
def sr2lagPInj : Prop :=
  ∀ k : Fin lay.dZ → ZMod 17, k ≠ 0 →
    ∃ β < lay.nB, ∃ r < (lay.ty β).rho, sr2lagPout φ 0 k (fun _ => 0) β r ≠ 0

instance : Decidable (sr2lagPInj φ) := by unfold sr2lagPInj; infer_instance

end PInj

/-! ## 3. The block actions -/

section Act

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- Local pure inputs of all blocks. -/
abbrev Sr2lagrPT (lay : Sr2lakLay) := (β : Fin lay.nB) → Fin (lay.ty β.val).rho → ZMod 17

/-- Zero-extension of the pure inputs of block `β`. -/
def sr2lagrExt (p : Sr2lagrPT lay) (β c : ℕ) : ZMod 17 :=
  if hβ : β < lay.nB then (if hc : c < (lay.ty β).rho then p ⟨β, hβ⟩ ⟨c, hc⟩ else 0) else 0

/-- Local pure shift at `(β, q)` of a pure input vector. -/
def sr2lagrLsh (β q : ℕ) (pr : ℕ → ZMod 17) : ZMod 17 :=
  sr2lagLoc (lay := lay) β q (sr2lagInp (lay := lay) β (fun _ => 0) (fun _ => 0) (fun _ => 0) pr)

theorem sr2lagr_lsh_add (β q : ℕ) (f g : ℕ → ZMod 17) :
    sr2lagrLsh (lay := lay) β q (fun c => f c + g c) =
      sr2lagrLsh (lay := lay) β q f + sr2lagrLsh (lay := lay) β q g := by
  unfold sr2lagrLsh
  rw [← sr2lag_loc_add]
  congr 1
  funext c
  unfold sr2lagInp
  split_ifs <;> simp

theorem sr2lagr_lsh_zero (β q : ℕ) : sr2lagrLsh (lay := lay) β q (fun _ => 0) = 0 := by
  unfold sr2lagrLsh sr2lagLoc
  apply Finset.sum_eq_zero
  intro c _
  unfold sr2lagInp
  split_ifs <;> simp

/-- **The blockwise local pure action** of `p` on omitted words. -/
def sr2lagrPA (p : Sr2lagrPT lay) (w : SrSites17 lay.mO) : SrSites17 lay.mO := fun s =>
  srShift17ActWord (sr2lagrLsh (lay := lay) (sr2lagOS (lay := lay) s.val).1
    (sr2lagOS (lay := lay) s.val).2 (sr2lagrExt p (sr2lagOS (lay := lay) s.val).1)) (w s)

theorem sr2lagr_ext_add (p p' : Sr2lagrPT lay) (β : ℕ) :
    sr2lagrExt (p + p') β = fun c => sr2lagrExt p β c + sr2lagrExt p' β c := by
  funext c
  unfold sr2lagrExt
  split_ifs <;> simp

theorem sr2lagr_PA_add (p p' : Sr2lagrPT lay) (w : SrSites17 lay.mO) :
    sr2lagrPA (p + p') w = sr2lagrPA p (sr2lagrPA p' w) := by
  funext s
  simp only [sr2lagrPA, sr2lagr_ext_add, sr2lagr_lsh_add, srShift17ActWord_add]


/-- The pure projection `ι k = (P_β(0, k))_β`. -/
def sr2lagrIota (k : Fin lay.dZ → ZMod 17) : Sr2lagrPT lay :=
  fun β r => sr2lagPout φ 0 k (fun _ => 0) β.val r.val

theorem sr2lagr_iota_add (k k' : Fin lay.dZ → ZMod 17) :
    sr2lagrIota φ (k + k') = sr2lagrIota φ k + sr2lagrIota φ k' := by
  funext β r
  simp only [sr2lagrIota, sr2lagPout, Pi.add_apply, Pi.zero_apply, mul_add,
    Finset.sum_add_distrib, mul_zero, Finset.sum_const_zero, add_zero]
  ring

theorem sr2lagr_iota_inj (h : sr2lagPInj φ) : Function.Injective (sr2lagrIota φ) := by
  intro k k' hk
  by_contra hne
  obtain ⟨β, hβ, r, hr, hP⟩ := h (k - k') (sub_ne_zero.2 hne)
  have h1 : sr2lagrIota φ (k - k') = 0 := by
    have := sr2lagr_iota_add φ (k - k') k'
    rw [sub_add_cancel, hk] at this
    have h2 : sr2lagrIota φ (k - k') + sr2lagrIota φ k' = 0 + sr2lagrIota φ k' := by
      rw [← this, zero_add]
    exact add_right_cancel h2
  exact hP (congrFun (congrFun h1 ⟨β, hβ⟩) ⟨r, hr⟩)

/-- The mixed word at `x = 0`, `b = 0` vanishes. -/
theorem sr2lagr_J_zero (β c : ℕ) : sr2lagJ φ 0 (fun _ => 0) β c = 0 := by
  unfold sr2lagJ sr2lagM
  split_ifs <;> simp

/-- **The pure group acts through `ι`.** -/
theorem sr2lagr_O_eq (k : Fin lay.dZ → ZMod 17) (w : SrSites17 lay.mO) :
    (sr2lagAct φ).O 0 k w = sr2lagrPA (sr2lagrIota φ k) w := by
  funext s
  obtain ⟨β, q, -, hOS⟩ := sr2lagr_site s
  simp only [sr2lagAct, srPrime17Action, map_zero, Pi.zero_apply, zero_add, sr2lagPO,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, sr2lagrPA, hOS]
  congr 1
  unfold sr2lagOH sr2lagrLsh sr2lagLoc
  apply Finset.sum_congr rfl
  intro c hc
  rw [Finset.mem_range] at hc
  congr 1
  unfold sr2lagInp
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · exact sr2lagr_J_zero φ _ _
  · have hr : c - (lay.ty β.val).ap - (lay.ty β.val).tp - (lay.ty β.val).nJ <
        (lay.ty β.val).rho := by
      unfold Sr2lakTy.nIn at hc; omega
    simp only [sr2lagrExt, β.isLt, dif_pos, hr, sr2lagrIota]

/-- On one block, the blockwise action is the local action. -/
theorem sr2lagr_blk_PA (p : Sr2lagrPT lay) (w : SrSites17 lay.mO) (β : Fin lay.nB) :
    sr2lagBlkW (sr2lagrPA p w) β.val = sr2lagLAct (lay := lay) β.val (p β) (sr2lagBlkW w β.val) := by
  funext q
  have hlt := sr2lagr_pos_lt β q
  simp only [sr2lagBlkW, hlt, dif_pos, sr2lagLAct, sr2lagrPA, sr2lagr_OS_pos β q]
  congr 2
  funext c
  simp [sr2lagrExt, β.isLt]

end Act

/-! ## 4. Local names and local orbits -/

section Local

variable {lay : Sr2lakLay}

theorem sr2lagr_lact_add (β : ℕ) (p p' : Fin (lay.ty β).rho → ZMod 17)
    (w : SrSites17 (lay.ty β).nO) :
    sr2lagLAct (lay := lay) β (p + p') w =
      sr2lagLAct (lay := lay) β p (sr2lagLAct (lay := lay) β p' w) := by
  funext q
  simp only [sr2lagLAct]
  rw [← srShift17ActWord_add]
  congr 1
  have := sr2lagr_lsh_add (lay := lay) β q.val
    (fun c => if h : c < (lay.ty β).rho then p ⟨c, h⟩ else 0)
    (fun c => if h : c < (lay.ty β).rho then p' ⟨c, h⟩ else 0)
  unfold sr2lagrLsh at this
  rw [← this]
  congr 2
  funext c
  split_ifs <;> simp

theorem sr2lagr_lact_zero (β : ℕ) (w : SrSites17 (lay.ty β).nO) :
    sr2lagLAct (lay := lay) β 0 w = w := by
  funext q
  simp only [sr2lagLAct]
  have := sr2lagr_lsh_zero (lay := lay) β q.val
  unfold sr2lagrLsh at this
  have h0 : (fun c => if h : c < (lay.ty β).rho then (0 : Fin (lay.ty β).rho → ZMod 17) ⟨c, h⟩
      else 0) = fun _ => (0 : ZMod 17) := by
    funext c; split_ifs <;> rfl
  rw [h0, this, srShift17ActWord_zero]

theorem sr2lagr_lrep_mem (β : ℕ) (w : SrSites17 (lay.ty β).nO) :
    ∃ p, sr2lagLRep (lay := lay) β w = sr2lagLAct (lay := lay) β p w := by
  unfold sr2lagLRep
  letI := sr2lagOrdS (lay.ty β).nO
  obtain ⟨p, -, hp⟩ := Finset.mem_image.1 (Finset.min'_mem
    (univ.image fun p => sr2lagLAct (lay := lay) β p w) ⟨_, mem_image_of_mem _ (mem_univ 0)⟩)
  exact ⟨p, hp.symm⟩

/-- Equal local names have equal local representatives. -/
theorem sr2lagr_lrep_of_lname (β : ℕ) {w₁ w₂ : SrSites17 (lay.ty β).nO}
    (h : sr2lagLName (lay := lay) β w₁ = sr2lagLName (lay := lay) β w₂) :
    sr2lagLRep (lay := lay) β w₁ = sr2lagLRep (lay := lay) β w₂ := by
  set S := univ.image (sr2lagLRep (lay := lay) β)
  have ha : sr2lagLRep (lay := lay) β w₁ ∈ S := mem_image_of_mem _ (mem_univ _)
  have hb : sr2lagLRep (lay := lay) β w₂ ∈ S := mem_image_of_mem _ (mem_univ _)
  have key : ∀ {a b}, a ∈ S → b ∈ S → sr2lagCodeS _ a < sr2lagCodeS _ b →
      (S.filter fun r => sr2lagCodeS _ r < sr2lagCodeS _ a).card <
        (S.filter fun r => sr2lagCodeS _ r < sr2lagCodeS _ b).card := by
    intro a b ha _ hab
    apply card_lt_card
    refine ⟨fun r hr => ?_, fun hsub => ?_⟩
    · simp only [mem_filter] at hr ⊢; exact ⟨hr.1, lt_trans hr.2 hab⟩
    · have := hsub (mem_filter.2 ⟨ha, hab⟩)
      simp at this
  unfold sr2lagLName at h
  apply sr2lagCodeS_inj
  rcases lt_trichotomy (sr2lagCodeS _ (sr2lagLRep (lay := lay) β w₁))
    (sr2lagCodeS _ (sr2lagLRep (lay := lay) β w₂)) with hl | he | hg
  · exact absurd h (ne_of_lt (key ha hb hl))
  · exact he
  · exact absurd h (ne_of_gt (key hb ha hg))

/-- Equal local names: one word is a local translate of the other. -/
theorem sr2lagr_lact_of_lname (β : ℕ) {w₁ w₂ : SrSites17 (lay.ty β).nO}
    (h : sr2lagLName (lay := lay) β w₁ = sr2lagLName (lay := lay) β w₂) :
    ∃ p, w₂ = sr2lagLAct (lay := lay) β p w₁ := by
  have hr := sr2lagr_lrep_of_lname β h
  obtain ⟨p₁, h₁⟩ := sr2lagr_lrep_mem (lay := lay) β w₁
  obtain ⟨p₂, h₂⟩ := sr2lagr_lrep_mem (lay := lay) β w₂
  refine ⟨-p₂ + p₁, ?_⟩
  rw [sr2lagr_lact_add, ← h₁, hr, h₂, ← sr2lagr_lact_add, neg_add_cancel, sr2lagr_lact_zero]

end Local

/-! ## 5. Pure representatives -/

section Reps

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2lagr_orbit_eq (k₀ : Fin lay.dZ → ZMod 17) (w : SrSites17 lay.mO) :
    (univ.image fun k : Fin lay.dZ → ZMod 17 => (sr2lagAct φ).O 0 k ((sr2lagAct φ).O 0 k₀ w)) =
      univ.image fun k : Fin lay.dZ → ZMod 17 => (sr2lagAct φ).O 0 k w := by
  ext y
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k + k₀, by rw [← (sr2lagAct φ).O_add, add_zero]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k - k₀, by rw [← (sr2lagAct φ).O_add, add_zero, sub_add_cancel]⟩

theorem sr2lagr_prep_O (k₀ : Fin lay.dZ → ZMod 17) (w : SrSites17 lay.mO) :
    sr2lagPRep φ ((sr2lagAct φ).O 0 k₀ w) = sr2lagPRep φ w := by
  unfold sr2lagPRep
  congr 1
  exact sr2lagr_orbit_eq φ k₀ w

theorem sr2lagr_prep_mem (w : SrSites17 lay.mO) :
    ∃ k, sr2lagPRep φ w = (sr2lagAct φ).O 0 k w := by
  unfold sr2lagPRep
  letI := sr2lagOrdS lay.mO
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (Finset.min'_mem
    (univ.image fun k : Fin lay.dZ → ZMod 17 => (sr2lagAct φ).O 0 k w)
    ⟨_, mem_image_of_mem _ (mem_univ 0)⟩)
  exact ⟨k, hk.symm⟩

/-- Representatives are fixed by `PRep`. -/
theorem sr2lagr_prep_idem {b : SrSites17 lay.mO} (hb : b ∈ sr2lagRepsK φ) :
    sr2lagPRep φ b = b := by
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hb
  obtain ⟨k, hk⟩ := sr2lagr_prep_mem φ w
  conv_lhs => rw [hk]
  exact sr2lagr_prep_O φ k w

/-- Two representatives in one `K`-orbit are equal. -/
theorem sr2lagr_rep_eq {b b' : SrSites17 lay.mO} (hb : b ∈ sr2lagRepsK φ)
    (hb' : b' ∈ sr2lagRepsK φ) (k : Fin lay.dZ → ZMod 17) (h : b' = (sr2lagAct φ).O 0 k b) :
    b' = b := by
  rw [← sr2lagr_prep_idem φ hb', ← sr2lagr_prep_idem φ hb, h, sr2lagr_prep_O]

/-- The canonical pure representative is a representative. -/
theorem sr2lagr_CB_mem (u : SrSites17 lay.mF) (v : SrSites17 lay.mO) :
    sr2lagCB φ u v ∈ sr2lagRepsK φ :=
  Finset.mem_image.2 ⟨(sr2lagAct φ).O (-(sr2lagCX φ u)) 0 v, mem_univ _, rfl⟩

end Reps

/-! ## 6. Counting -/

section Count

variable {lay : Sr2lakLay} {M : ℕ} (hok : Sr2lagLayOK lay M) (φ : Sr2lakDig lay)
  (hinj : sr2lagPInj φ)

theorem sr2lagr_card_PT : Fintype.card (Sr2lagrPT lay) = 17 ^ lay.RHO := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i => (lay.ty i).rho)]
  rfl

/-- The local name of block `β` as used for grouping: sparse names, dense names. -/
theorem sr2lagr_names_get {b b' : SrSites17 lay.mO} (h : sr2lagNames b' = sr2lagNames b)
    (β : Fin lay.nB) (hd : (lay.ty β.val).dense = false) :
    sr2lagLName (lay := lay) β.val (sr2lagBlkW b' β.val) =
      sr2lagLName (lay := lay) β.val (sr2lagBlkW b β.val) := by
  have := congrArg (fun l => l[β.val]?) h
  simp only [sr2lagNames, List.getElem?_map, List.getElem?_range β.isLt, Option.map_some,
    Option.some.injEq, List.getElem_range, hd, Bool.false_eq_true, if_false] at this
  exact this

/-- Dense local names of a word. -/
def sr2lagrDN (b : SrSites17 lay.mO) (β : Fin lay.nB) : ℕ :=
  if (lay.ty β.val).dense then sr2lagLName (lay := lay) β.val (sr2lagBlkW b β.val) else 0

include hinj in
/-- **One fiber**: pure representatives with the same names and dense names number at most
`17^(RHO − dZ)`. -/
theorem sr2lagr_fiber_le (hrho : lay.dZ ≤ lay.RHO) (F : Finset (SrSites17 lay.mO))
    (hF : ∀ b ∈ F, b ∈ sr2lagRepsK φ)
    (hN : ∀ b ∈ F, ∀ b' ∈ F, ∀ β : Fin lay.nB,
      sr2lagLName (lay := lay) β.val (sr2lagBlkW b' β.val) =
        sr2lagLName (lay := lay) β.val (sr2lagBlkW b β.val)) :
    F.card ≤ 17 ^ (lay.RHO - lay.dZ) := by
  rcases F.eq_empty_or_nonempty with hE | ⟨b₀, hb₀⟩
  · simp [hE]
  -- every member is a `P`-translate of `b₀`
  have hP : ∀ b ∈ F, ∃ p : Sr2lagrPT lay, b = sr2lagrPA p b₀ := by
    intro b hb
    have hloc : ∀ β : Fin lay.nB, ∃ pβ, sr2lagBlkW b β.val =
        sr2lagLAct (lay := lay) β.val pβ (sr2lagBlkW b₀ β.val) := fun β =>
      sr2lagr_lact_of_lname (w₁ := sr2lagBlkW b₀ β.val) (w₂ := sr2lagBlkW b β.val) β.val
        (hN b hb b₀ hb₀ β)
    choose p hp using hloc
    refine ⟨p, ?_⟩
    funext s
    obtain ⟨β, q, hs, hOS⟩ := sr2lagr_site s
    have hq := congrFun (hp β) q
    have hlt := sr2lagr_pos_lt β q
    have hsF : s = ⟨lay.off (·.nO) β.val + q.val, hlt⟩ := Fin.ext hs
    have h2 := congrFun (sr2lagr_blk_PA p b₀ β) q
    have h3 := hq.trans h2.symm
    simp only [sr2lagBlkW, hlt, dif_pos] at h3
    rw [hsF]; exact h3
  choose! pf hpf using hP
  -- disjoint cosets
  have hinjG : Set.InjOn (fun x : SrSites17 lay.mO × (Fin lay.dZ → ZMod 17) =>
      pf x.1 + sr2lagrIota φ x.2) ((F ×ˢ (univ : Finset (Fin lay.dZ → ZMod 17))) : Set _) := by
    rintro ⟨b, k⟩ hbk ⟨b', k'⟩ hbk' heq
    simp only [Set.mem_prod, mem_coe, coe_univ, Set.mem_univ, and_true] at hbk hbk'
    simp only at heq
    have hpb' : pf b' = pf b + sr2lagrIota φ (k - k') := by
      have : sr2lagrIota φ (k - k') = sr2lagrIota φ k - sr2lagrIota φ k' := by
        have := sr2lagr_iota_add φ (k - k') k'
        rw [sub_add_cancel] at this
        rw [this]; abel
      rw [this]
      have h' : pf b' = pf b + sr2lagrIota φ k - sr2lagrIota φ k' := by
        rw [heq]; abel
      rw [h']; abel
    have hbb : b' = (sr2lagAct φ).O 0 (k - k') b := by
      rw [sr2lagr_O_eq, hpf b hbk, ← sr2lagr_PA_add, hpf b' hbk', hpb', add_comm]
    have hb : b' = b := sr2lagr_rep_eq φ (hF b hbk) (hF b' hbk') _ hbb
    subst hb
    have hk : sr2lagrIota φ k = sr2lagrIota φ k' := add_left_cancel heq
    rw [sr2lagr_iota_inj φ hinj hk]
  rw [← coe_product] at hinjG
  have hcard := Finset.card_le_card_of_injOn _ (fun x _ => mem_univ _) hinjG
  rw [card_product, card_univ, card_univ, sr2lagr_card_PT, Fintype.card_fun, Fintype.card_fin,
    ZMod.card] at hcard
  have hsplit : 17 ^ lay.RHO = 17 ^ (lay.RHO - lay.dZ) * 17 ^ lay.dZ := by
    rw [← pow_add, Nat.sub_add_cancel hrho]
  rw [hsplit] at hcard
  exact Nat.le_of_mul_le_mul_right hcard (by positivity)

include hok hinj in
/-- **The row-rank bound.** -/
theorem sr2lag_rankB_lt (u : SrSites17 lay.mF) (v : SrSites17 lay.mO) :
    sr2lagRankB φ (sr2lagCB φ u v) < sr2lagRKr lay := by
  set b := sr2lagCB φ u v
  have hb := sr2lagr_CB_mem φ u v
  set C := (sr2lagRepsK φ).filter fun b' => sr2lagNames b' = sr2lagNames b
  have h1 : sr2lagRankB φ b < C.card := by
    unfold sr2lagRankB
    apply card_lt_card
    refine ⟨fun r hr => ?_, fun hsub => ?_⟩
    · simp only [C, mem_filter] at hr ⊢; exact ⟨hr.1, hr.2.1⟩
    · have := hsub (mem_filter.2 ⟨hb, rfl⟩)
      exact absurd (mem_filter.1 this).2.2 (lt_irrefl _)
  refine lt_of_lt_of_le h1 ?_
  -- fibers of the dense names
  have hfib : ∀ d ∈ C.image (sr2lagrDN (lay := lay)),
      (C.filter fun x => sr2lagrDN x = d).card ≤ 17 ^ (lay.RHO - lay.dZ) := by
    intro d _
    apply sr2lagr_fiber_le φ hinj hok.rho_ge
    · intro x hx; exact (mem_filter.1 (mem_filter.1 hx).1).1
    · intro x hx x' hx' β
      have hxC := mem_filter.1 hx
      have hx'C := mem_filter.1 hx'
      by_cases hd : (lay.ty β.val).dense = true
      · have h1 := congrFun hxC.2 β
        have h2 := congrFun hx'C.2 β
        simp only [sr2lagrDN, hd, ite_true] at h1 h2
        rw [h1, h2]
      · have hd' : (lay.ty β.val).dense = false := by simpa using hd
        rw [sr2lagr_names_get (mem_filter.1 hx'C.1).2 β hd',
          sr2lagr_names_get (mem_filter.1 hxC.1).2 β hd']
  have h2 := Finset.card_le_mul_card_image C _ hfib
  refine le_trans h2 ?_
  unfold sr2lagRKr
  apply Nat.mul_le_mul_left
  -- the dense names take at most `Π_dense NOrb` values
  have hsub : C.image (sr2lagrDN (lay := lay)) ⊆ Fintype.piFinset fun β : Fin lay.nB =>
      if (lay.ty β.val).dense then range (sr2lagNOrb lay β.val) else {0} := by
    intro d hd
    obtain ⟨x, -, rfl⟩ := mem_image.1 hd
    rw [Fintype.mem_piFinset]
    intro β
    unfold sr2lagrDN
    split_ifs
    · exact mem_range.2 (sr2lag_lname_lt β.val _)
    · exact mem_singleton_self _
  refine le_trans (card_le_card hsub) ?_
  rw [Fintype.card_piFinset]
  rw [← Fin.prod_univ_eq_prod_range (fun β => if (lay.ty β).dense then sr2lagNOrb lay β else 1)]
  apply le_of_eq
  apply Finset.prod_congr rfl
  intro β _
  split_ifs <;> simp

end Count

/-! ## 7. The degenerate base vector -/

section Phi0

variable {lay : Sr2lakLay}





end Phi0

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
# W16(a) affine kind, piece A: `Sr2lakPtsOK.inc` (`ModSr2LayAffineKindGeoPtsOKInc`)

Prefix `sr2lgpi`. Every donor's own local name is incident to its own local key:
* bit-sum and key bounds (`sr2lgpi_keyB_lt`);
* frames decoded from the seed code (`sr2lgpi_kslot`, `sr2lgpi_kori`);
* the physical omitted word of a block in local form (`sr2lgpi_physO`);
* the block of the `x`-undone omitted word is a local pure translate of the local word
  `sr2lagLocW` (`sr2lgpi_blk_undo`), so the local name of the canonical pure representative is
  `sr2lagLNameT (sr2lagLocW …)` (`sr2lgpi_lname`);
* `sr2lgpi_inc`: the `inc` field.
-/

set_option linter.style.haveILetI false

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Generic digit facts -/

theorem sr2lgpi_sum_encD (B : ℕ) (f : ℕ → ℕ) :
    ∀ n, ∑ q ∈ range n, B ^ q * f q = sr2itEncD B f n
  | 0 => by simp [sr2itEncD]
  | n + 1 => by rw [sum_range_succ, sr2lgpi_sum_encD B f n, sr2itEncD, Nat.mul_comm (B ^ n)]

theorem sr2lgpi_digit {B : ℕ} (hB : 0 < B) {f : ℕ → ℕ} (hf : ∀ q, f q < B) {n q : ℕ}
    (hq : q < n) : (∑ q ∈ range n, B ^ q * f q) / B ^ q % B = f q := by
  rw [sr2lgpi_sum_encD]
  have := sr2itEncD_digit hB (fun s _ => hf s) q hq
  unfold incDigit at this
  exact this

theorem sr2lgpi_enc17_lt (n : ℕ) (f : ℕ → ZMod 17) : sr2lagEnc17 n f < 17 ^ n := by
  unfold sr2lagEnc17
  rw [show (∑ c ∈ range n, (f c).val * 17 ^ c) = ∑ c ∈ range n, 17 ^ c * (f c).val from
    sum_congr rfl fun c _ => Nat.mul_comm _ _]
  exact sr2lago_digits_lt (fun c => (f c).val) (fun c => ZMod.val_lt _) n

theorem sr2lgpi_rk_lt (src : Bool) (r : ℕ) {i : ℕ} (hi : i < 17)
    (hb : (r.testBit i == src) = true) : sr2lalpRk src r i < (sr2lalpS src r).length := by
  unfold sr2lalpRk sr2lalpS
  have h1 : ((List.range (i + 1)).filter fun i' => r.testBit i' == src).length =
      ((List.range i).filter fun i' => r.testBit i' == src).length + 1 := by
    rw [List.range_succ, List.filter_append]; simp [hb]
  have h2 := ((List.range_sublist.2 (show i + 1 ≤ 17 by omega)).filter
    (fun i' => r.testBit i' == src)).length_le
  omega

/-- Source bit index of a slot position fits the section. -/
theorem sr2lgpi_src_lt {l : List ℕ} {p i : ℕ} (hp : p < l.length) (hi : i < 17)
    (hb : (l.getD p 0).testBit i = true) :
    sr2lagSlotS l p + sr2lagSRank (l.getD p 0) i < (l.map Sr2lakTy.pop).sum := by
  rw [sr2lalp_slotS l hp.le, ← sr2lalp_slotS_len, sr2lalp_slotS l le_rfl, sr2lalp_srank]
  have h1 := sr2lgpi_rk_lt true (l.getD p 0) hi (by simpa using hb)
  have h2 : ∑ i ∈ range (p + 1), (sr2lalpS true (l.getD i 0)).length ≤
      ∑ i ∈ range l.length, (sr2lalpS true (l.getD i 0)).length :=
    sum_le_sum_of_subset (range_subset_range.2 hp)
  rw [sum_range_succ] at h2
  omega

/-- Target bit index of a slot position fits the section. -/
theorem sr2lgpi_tgt_lt {l : List ℕ} {p i : ℕ} (hp : p < l.length) (hi : i < 17)
    (hb : (l.getD p 0).testBit i = false) :
    sr2lagSlotT l p + (i - sr2lagSRank (l.getD p 0) i) <
      17 * l.length - (l.map Sr2lakTy.pop).sum := by
  rw [sr2lalp_slotT l hp.le, ← sr2lalp_slotT_len, sr2lalp_slotT l le_rfl, sr2lalp_srank,
    ← sr2lalp_rk_false]
  have h1 := sr2lgpi_rk_lt false (l.getD p 0) hi (by simpa using hb)
  have h2 : ∑ i ∈ range (p + 1), (sr2lalpS false (l.getD i 0)).length ≤
      ∑ i ∈ range l.length, (sr2lalpS false (l.getD i 0)).length :=
    sum_le_sum_of_subset (range_subset_range.2 hp)
  rw [sum_range_succ] at h2
  omega

/-! ## 2. Block bits and keys -/

section Bits

variable (lay : Sr2lakLay)

/-- Block `β`'s omitted target bits as a number. -/
def sr2lgpiOTblk (v β : ℕ) : ℕ :=
  sr2lagBits (lay.ty β).oT fun i => sr2lagOTb lay v (lay.off (·.oT) β + i)

theorem sr2lgpi_OSblk_eq (a β : ℕ) : sr2lagOSblk lay a β =
    sr2lagBits (lay.ty β).oS fun i => sr2lagOSb lay a (lay.off (·.oS) β + i) := rfl

theorem sr2lgpi_APblk_eq (ls β : ℕ) : sr2lagAPblk lay ls β =
    sr2lagBits (lay.ty β).ap fun i => sr2lagAPb lay ls (lay.off (·.ap) β + i) := rfl

theorem sr2lgpi_TPblk_eq (lt β : ℕ) : sr2lagTPblk lay lt β =
    sr2lagBits (lay.ty β).tp fun i => sr2lagTPb lay lt (lay.off (·.tp) β + i) := rfl

theorem sr2lgpi_OSblk_lt (a β : ℕ) : sr2lagOSblk lay a β < 2 ^ (lay.ty β).oS := by
  rw [sr2lgpi_OSblk_eq]; exact sr2lalb_bits_lt _ _

theorem sr2lgpi_OTblk_lt (v β : ℕ) : sr2lgpiOTblk lay v β < 2 ^ (lay.ty β).oT :=
  sr2lalb_bits_lt _ _

theorem sr2lgpi_APblk_lt (ls β : ℕ) : sr2lagAPblk lay ls β < 2 ^ (lay.ty β).ap := by
  rw [sr2lgpi_APblk_eq]; exact sr2lalb_bits_lt _ _

theorem sr2lgpi_TPblk_lt (lt β : ℕ) : sr2lagTPblk lay lt β < 2 ^ (lay.ty β).tp := by
  rw [sr2lgpi_TPblk_eq]; exact sr2lalb_bits_lt _ _

end Bits

section Key

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)


/-- **Key bound**: `KeyB < 2^oS · 2^ap · 17^nJ`. -/
theorem sr2lgpi_keyB_lt (v a β : ℕ) : sr2lagKeyB φ v a β < sr2lagKW (lay := lay) β := by
  unfold sr2lagKeyB sr2lagKW
  exact sr2lnkf_mul_add_lt (sr2lnkf_mul_add_lt (sr2lgpi_OSblk_lt lay a β)
    (sr2lgpi_APblk_lt lay _ β)) (sr2lgpi_enc17_lt _ _)

end Key

/-! ## 3. Frames from the seed code -/

section Frames

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2lgpi_kc (β κ : ℕ) (hκ : κ < 2 ^ ((lay.ty β).ap + (lay.ty β).tp)) :
    sr2lagKC (lay.ty β) (sr2lagSeedCode φ β) κ = sr2lagKCode φ β κ := by
  unfold sr2lagKC sr2lagSeedCode
  exact sr2lgpi_digit (sr2lag_seedW_pos _) (fun q => sr2lag_kcode_lt φ β q) hκ

theorem sr2lgpi_kslot (β κ q : ℕ) (hκ : κ < 2 ^ ((lay.ty β).ap + (lay.ty β).tp)) :
    sr2lagKSlot (lay.ty β) (sr2lagSeedCode φ β) κ q = sr2lagOSlot φ β κ q := by
  unfold sr2lagKSlot sr2lagOSlot sr2lagPerm
  rw [sr2lgpi_kc φ β κ hκ]
  unfold sr2lagKCode
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

theorem sr2lgpi_aff_mod (d : ℕ) : sr2lagAff (d % 272) = sr2lagAff d := by
  have h1 : d % 272 % 16 = d % 16 := Nat.mod_mod_of_dvd d (by norm_num)
  have h2 : d % 272 / 16 % 17 = d / 16 % 17 := by
    rw [show (272 : ℕ) = 16 * 17 by norm_num, Nat.mod_mul_right_div_self, Nat.mod_mod]
  unfold sr2lagAff
  refine Prod.ext (Units.ext ?_) ?_
  · simp only [ZMod.coe_unitOfCoprime, h1]
  · show (((d % 272 / 16 % 17 : ℕ)) : ZMod 17) = ((d / 16 % 17 : ℕ) : ZMod 17)
    rw [h2]

theorem sr2lgpi_kori (β κ q : ℕ) (hκ : κ < 2 ^ ((lay.ty β).ap + (lay.ty β).tp))
    (hq : q < (lay.ty β).nO) :
    sr2lagKOri (lay.ty β) (sr2lagSeedCode φ β) κ q = sr2lagOOri φ β κ q := by
  unfold sr2lagKOri sr2lagOOri
  rw [sr2lgpi_kc φ β κ hκ]
  unfold sr2lagKCode
  rw [Nat.add_mul_div_left _ _ (Nat.factorial_pos _),
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.factorial_pos _)), zero_add,
    sr2lgpi_digit (by norm_num) (fun q => Nat.mod_lt _ (by norm_num)) hq, sr2lgpi_aff_mod]

end Frames

/-! ## 4. The physical omitted word in local form -/

section Phys

variable (lay : Sr2lakLay)

theorem sr2lgpi_physO (v a β p : ℕ) (hp : p < (lay.ty β).nO) :
    sr2lagPhysO lay v a β p = sr2lagPhys ((lay.ty β).oM.getD p 0)
      (sr2lagOSblk lay a β).testBit (sr2lgpiOTblk lay v β).testBit
      (sr2lagSlotS (lay.ty β).oM p) (sr2lagSlotT (lay.ty β).oM p) := by
  funext j
  have hj := ZMod.val_lt j
  unfold sr2lagPhysO sr2lagPhys
  split_ifs with hb
  · rw [sr2lgpi_OSblk_eq, sr2lalb_bits_testBit (lay.ty β).oS _ (sr2lgpi_src_lt hp hj hb),
      Nat.add_assoc]
  · rw [sr2lgpiOTblk, sr2lalb_bits_testBit (lay.ty β).oT _
      (sr2lgpi_tgt_lt hp hj (by simpa using hb)), Nat.add_assoc]

end Phys

/-! ## 5. Local names of the canonical pure representative -/

section Names

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2lgpi_CB_orbit (u : SrSites17 lay.mF) (v : SrSites17 lay.mO) :
    ∃ k, sr2lagCB φ u v = (sr2lagAct φ).O 0 k ((sr2lagAct φ).O (-(sr2lagCX φ u)) 0 v) := by
  letI := sr2lagOrdS lay.mF; letI := sr2lagOrdS lay.mO
  letI := sr2lagOrdV lay.dX; letI := sr2lagOrdV lay.dZ
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1
    (Finset.min'_mem (pureOrbit (sr2lagAct φ) u v) (pureOrbit_nonempty _ u v))
  exact ⟨k, hk.symm⟩

omit φ in
theorem sr2lgpi_lrep_lact (β : ℕ) (p : Fin (lay.ty β).rho → ZMod 17)
    (w : SrSites17 (lay.ty β).nO) :
    sr2lagLRep (lay := lay) β (sr2lagLAct (lay := lay) β p w) = sr2lagLRep (lay := lay) β w := by
  unfold sr2lagLRep
  congr 1
  ext y
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨p', rfl⟩
    exact ⟨p' + p, by rw [sr2lagr_lact_add]⟩
  · rintro ⟨p', rfl⟩
    exact ⟨p' - p, by rw [← sr2lagr_lact_add, sub_add_cancel]⟩

omit φ in
theorem sr2lgpi_lname_lact (β : ℕ) (p : Fin (lay.ty β).rho → ZMod 17)
    (w : SrSites17 (lay.ty β).nO) :
    sr2lagLName (lay := lay) β (sr2lagLAct (lay := lay) β p w) = sr2lagLName (lay := lay) β w := by
  unfold sr2lagLName
  rw [sr2lgpi_lrep_lact]

theorem sr2lgpi_lname_O (β : Fin lay.nB) (k : Fin lay.dZ → ZMod 17) (w : SrSites17 lay.mO) :
    sr2lagLName (lay := lay) β.val (sr2lagBlkW ((sr2lagAct φ).O 0 k w) β.val) =
      sr2lagLName (lay := lay) β.val (sr2lagBlkW w β.val) := by
  rw [sr2lagr_O_eq, sr2lagr_blk_PA, sr2lgpi_lname_lact]

/-- The mixed word splits into its hidden and spare parts. -/
theorem sr2lgpi_M_split (x : Fin lay.dX → ZMod 17) (b : ℕ → ZMod 17) (m : ℕ) :
    sr2lagM φ x (fun _ => 0) m + sr2lagM φ 0 b m = sr2lagM φ x b m := by
  unfold sr2lagM
  split_ifs <;> simp; ring

theorem sr2lgpi_OH_neg (x : Fin lay.dX → ZMod 17) (β q : ℕ) :
    sr2lagOH φ (-x) 0 β q = -sr2lagOH φ x 0 β q := by
  have h := sr2lag_OH_add φ x (-x) 0 0 β q
  rw [add_neg_cancel, add_zero, sr2lag_OH_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-- The hidden transporter of a point. -/
abbrev sr2lgpiX (v a : ℕ) : Fin lay.dX → ZMod 17 := sr2lagCX φ (sr2lagU φ v a)

/-- The block's `J` chunk of a point (its local key's mixed digits). -/
def sr2lgpiJv (v a β : ℕ) : Fin (lay.ty β).nJ → ZMod 17 := fun c =>
  sr2lagJ φ (sr2lgpiX φ v a) (sr2lagSPd lay (sr2lagLabS lay a)) β c.val

/-- The local pure input undone by the local name. -/
def sr2lgpiP0 (v a β : ℕ) : Fin (lay.ty β).rho → ZMod 17 := fun r =>
  -(sr2lagPout φ (sr2lgpiX φ v a) 0 (fun _ => 0) β r.val +
    sr2lagPout φ 0 0 (sr2lagLabCoord lay (sr2lagLabS lay a) (sr2lagLabT lay v)) β r.val)

/-- The local frame key of a point at block `β`. -/
abbrev sr2lgpiKap (v a β : ℕ) : ℕ :=
  sr2lagAPblk lay (sr2lagLabS lay a) β * 2 ^ (lay.ty β).tp + sr2lagTPblk lay (sr2lagLabT lay v) β

theorem sr2lgpi_kap_lt (v a β : ℕ) :
    sr2lgpiKap (lay := lay) v a β < 2 ^ ((lay.ty β).ap + (lay.ty β).tp) := by
  rw [pow_add]
  exact sr2lnkf_mul_add_lt (sr2lgpi_APblk_lt lay _ β) (sr2lgpi_TPblk_lt lay _ β)

/-- The local word of a point at block `β`. -/
abbrev sr2lgpiW (v a β : ℕ) : SrSites17 (lay.ty β).nO :=
  sr2lagLocW (lay.ty β) (sr2lagSeedCode φ β) (sr2lagOSblk lay a β) (sr2lgpiOTblk lay v β)
    (sr2lagAPblk lay (sr2lagLabS lay a) β) (sr2lagTPblk lay (sr2lagLabT lay v) β)
    (sr2lgpiJv φ v a β)

/-- Input identity behind `sr2lgpi_blk_undo`. -/
theorem sr2lgpi_inp (v a β c : ℕ) (hc : c < (lay.ty β).nIn) :
    sr2lagInp (lay := lay) β (fun _ => 0) (fun _ => 0)
        (sr2lagJ φ (sr2lgpiX φ v a) (fun _ => 0) β) (sr2lagPout φ (sr2lgpiX φ v a) 0 (fun _ => 0) β) c +
      sr2lagInp (lay := lay) β
        (fun c => if sr2lagAPb lay (sr2lagLabS lay a) (lay.off (·.ap) β + c) then 1 else 0)
        (fun c => if sr2lagTPb lay (sr2lagLabT lay v) (lay.off (·.tp) β + c) then 1 else 0)
        (sr2lagJ φ 0 (sr2lagSPd lay (sr2lagLabS lay a)) β)
        (sr2lagPout φ 0 0 (sr2lagLabCoord lay (sr2lagLabS lay a) (sr2lagLabT lay v)) β) c +
      sr2lagInp (lay := lay) β (fun _ => 0) (fun _ => 0) (fun _ => 0)
        (fun c => if h : c < (lay.ty β).rho then sr2lgpiP0 φ v a β ⟨c, h⟩ else 0) c =
    sr2lagInpT (lay.ty β) (sr2lagBitZ (sr2lagAPblk lay (sr2lagLabS lay a) β))
      (sr2lagBitZ (sr2lagTPblk lay (sr2lagLabT lay v) β))
      (fun c => if h : c < (lay.ty β).nJ then sr2lgpiJv φ v a β ⟨c, h⟩ else 0) (fun _ => 0) c := by
  unfold Sr2lakTy.nIn at hc
  unfold sr2lagInp sr2lagInpT
  by_cases h1 : c < (lay.ty β).ap
  · simp only [h1, ite_true]
    rw [sr2lagBitZ, sr2lgpi_APblk_eq, sr2lalb_bits_testBit _ _ h1]; simp
  by_cases h2 : c < (lay.ty β).ap + (lay.ty β).tp
  · simp only [h1, h2, ite_true, ite_false]
    rw [sr2lagBitZ, sr2lgpi_TPblk_eq, sr2lalb_bits_testBit _ _ (by omega)]; simp
  by_cases h3 : c < (lay.ty β).ap + (lay.ty β).tp + (lay.ty β).nJ
  · simp only [h1, h2, h3, ite_true, ite_false]
    rw [dif_pos (show c - (lay.ty β).ap - (lay.ty β).tp < (lay.ty β).nJ by omega)]
    simp only [sr2lgpiJv, add_zero]
    unfold sr2lagJ
    exact sr2lgpi_M_split φ _ _ _
  · simp only [h1, h2, h3, ite_false]
    rw [dif_pos (show c - (lay.ty β).ap - (lay.ty β).tp - (lay.ty β).nJ < (lay.ty β).rho by
      omega)]
    simp only [sr2lgpiP0]
    ring

/-- **The block of the `x`-undone omitted word is a local pure translate of the local word.** -/
theorem sr2lgpi_blk_undo (v a : ℕ) (β : Fin lay.nB) :
    sr2lagBlkW ((sr2lagAct φ).O (-(sr2lgpiX φ v a)) 0 (sr2lagV φ v a)) β.val =
      sr2lagLAct (lay := lay) β.val (sr2lgpiP0 φ v a β.val) (sr2lgpiW φ v a β.val) := by
  funext q
  have hlt := sr2lagr_pos_lt β q
  have hκ : sr2lagAPblk lay (sr2lagLabS lay a) β.val * 2 ^ (lay.ty β.val).tp +
      sr2lagTPblk lay (sr2lagLabT lay v) β.val < 2 ^ ((lay.ty β.val).ap + (lay.ty β.val).tp) :=
    sr2lgpi_kap_lt (lay := lay) v a β.val
  have hsl : sr2lagOSlot φ β.val (sr2lagAPblk lay (sr2lagLabS lay a) β.val * 2 ^ (lay.ty β.val).tp +
      sr2lagTPblk lay (sr2lagLabT lay v) β.val) q.val < (lay.ty β.val).nO :=
    sr2lalb_perm_lt q.isLt
  simp only [sr2lagBlkW, hlt, dif_pos, sr2lagLAct, sr2lagAct, srPrime17Action, sr2lagV,
    sr2lagr_OS_pos β q, sr2lagPFO, sr2lagPO, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sr2lagLocW,
    sr2lagKap]
  rw [sr2lgpi_kslot φ _ _ _ hκ, sr2lgpi_kori φ _ _ _ hκ q.isLt]
  rw [← sr2lgpi_physO lay v a β.val _ hsl]
  rw [← srShift17ActWord_add, ← srShift17ActWord_add]
  congr 1
  rw [sr2lgpi_OH_neg, sr2lag_OH_zero]
  unfold sr2lagOH sr2lagVis sr2lagLoc sr2lagLocT
  rw [add_zero, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun c hc => ?_
  have hI := sr2lgpi_inp φ v a β.val c (mem_range.1 hc)
  rw [← hI]
  ring

/-- **The local name of a donor's canonical pure representative** is the local name of its
local word. -/
theorem sr2lgpi_lname (v a : ℕ) (β : Fin lay.nB) :
    sr2lagLName (lay := lay) β.val
        (sr2lagBlkW (sr2lagCB φ (sr2lagU φ v a) (sr2lagV φ v a)) β.val) =
      sr2lagLNameT (lay.ty β.val) (sr2lgpiW φ v a β.val) := by
  obtain ⟨k, hk⟩ := sr2lgpi_CB_orbit φ (sr2lagU φ v a) (sr2lagV φ v a)
  rw [hk, sr2lgpi_lname_O, sr2lgpi_blk_undo, sr2lgpi_lname_lact]
  rfl

/-- The key of a point at block `β` is the local key of its local data. -/
theorem sr2lgpi_keyL (v a β : ℕ) :
    sr2lagKeyB φ v a β = sr2lagKeyL (lay.ty β) (sr2lagOSblk lay a β)
      (sr2lagAPblk lay (sr2lagLabS lay a) β) (sr2lgpiJv φ v a β) := by
  unfold sr2lagKeyB sr2lagKeyL
  congr 1
  unfold sr2lagEnc17
  refine sum_congr rfl fun c hc => ?_
  beta_reduce
  rw [dif_pos (mem_range.1 hc)]
  rfl

end Names

/-! ## 6. The `inc` field -/

section Inc

variable {lay : Sr2lakLay} {M : ℕ} (hok : Sr2lagLayOK lay M) (φ : Sr2lakDig lay)
include hok

/-- **Incidence at a slot**: a donor's local name at a slot fits, its key fits, and the name is
incident to the key. -/
theorem sr2lgpi_inc {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v : Fin numR) (j : Fin numJ)
    (s g c : ℕ) (hg : g < (sr2lagGrp φ).length) :
    (sr2lagPts lay φ π).y (v, π j) s g c <
        ((sr2lagLoc' lay φ).R g).A * ((sr2lagLoc' lay φ).R g).B ∧
      (sr2lagPts lay φ π).key v j s g c < ((sr2lagLoc' lay φ).R g).nKey ∧
      (sr2lagPts lay φ π).y (v, π j) s g c ∈
        ((sr2lagLoc' lay φ).R g).names ((sr2lagPts lay φ π).key v j s g c) := by
  have h := sr2lag_grec_ok hok φ hg
  simp only [sr2lagPts, sr2lagLoc']
  rcases hsl : sr2lagSlotBlk φ s g c with _ | β
  · exact ⟨h.y0_lt, h.key0_lt, h.y0_mem⟩
  · obtain ⟨hβ, hr⟩ := sr2lag_gblks_ref φ (sr2lag_slot_mem φ hsl)
    have hty : lay.ty β = lay.tys (sr2lagGTy φ g).1 := by rw [← hr]; rfl
    have hseed : sr2lagSeedCode φ β = (sr2lagGTy φ g).2 := by rw [← hr]; rfl
    by_cases hd : (lay.ty β).dense = true
    · simp only [hd, ite_true]
      exact (h.dense_inc (hty ▸ hd))
    · have hd' : (lay.ty β).dense = false := by simpa using hd
      simp only [hd', ite_false, Bool.false_eq_true]
      have h' : Sr2lagRecOK (lay.ty β) M (sr2lagGRec φ g) (sr2lagSeedCode φ β) := by
        rw [hty, hseed]; exact h
      obtain ⟨h1, h2⟩ := h'.inc hd' _ (sr2lgpi_OSblk_lt lay (π j).val β) _
        (sr2lgpi_OTblk_lt lay v.val β) _ (sr2lgpi_APblk_lt lay _ β) _
        (sr2lgpi_TPblk_lt lay _ β) (sr2lgpiJv φ v.val (π j).val β)
      have hn := sr2lgpi_lname φ v.val (π j).val ⟨β, hβ⟩
      simp only at hn
      rw [hn, sr2lgpi_keyL]
      refine ⟨h1, lt_of_lt_of_le ?_ (h'.nkey hd'), h2⟩
      rw [← sr2lgpi_keyL]
      exact sr2lgpi_keyB_lt φ _ _ _

end Inc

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
# W16(a) affine kind, piece A: `Sr2lakPtsOK.dec` (`ModSr2LayAffineKindGeoPtsOKDec`)

Prefix `sr2lgpd`. Outer bin, middle prefix and the (sparse) keys of a donor determine its pool
word and slot:
* outer bin → unused sources, pool overflow, fixed representative `CA` (no wraparound);
* middle prefix → slot `j / nP`, `rl` label bits, the mixed-word digits outside every `J` chunk,
  and the dense blocks' keys;
* keys (sparse from the slots, dense from the middle prefix) → omitted source bits, `a_proj` bits,
  `J` chunks;
* the whole mixed word → `x = CX(u)` and the spare digits; with `CA` → the fixed word `u`, hence
  the fixed source bits; then the pool word (`sr2lal_pool_eq`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Generic mixed radix -/

theorem sr2lgpd_mix_lt (r d : ℕ → ℕ) :
    ∀ n, (∀ i < n, d i < r i) →
      ∑ i ∈ range n, (∏ i' ∈ range i, r i') * d i < ∏ i ∈ range n, r i
  | 0, _ => by simp
  | n + 1, h => by
    rw [sum_range_succ, prod_range_succ]
    have ih := sr2lgpd_mix_lt r d n fun i hi => h i (by omega)
    have hn := h n (by omega)
    have : (∏ i' ∈ range n, r i') * (d n + 1) ≤ (∏ i ∈ range n, r i) * r n :=
      Nat.mul_le_mul_left _ hn
    rw [Nat.mul_add, Nat.mul_one] at this
    omega

theorem sr2lgpd_mix_inj (r d e : ℕ → ℕ) :
    ∀ n, (∀ i < n, d i < r i) → (∀ i < n, e i < r i) →
      ∑ i ∈ range n, (∏ i' ∈ range i, r i') * d i =
        ∑ i ∈ range n, (∏ i' ∈ range i, r i') * e i → ∀ i < n, d i = e i
  | 0, _, _, _ => fun i hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, hd, he, h => by
    rw [sum_range_succ, sum_range_succ] at h
    have h1 := sr2lgpd_mix_lt r d n fun i hi => hd i (by omega)
    have h2 := sr2lgpd_mix_lt r e n fun i hi => he i (by omega)
    have hP : 0 < ∏ i ∈ range n, r i := by
      rcases Nat.eq_zero_or_pos (∏ i ∈ range n, r i) with h0 | h0
      · omega
      · exact h0
    generalize hS₁ : ∑ i ∈ range n, (∏ i' ∈ range i, r i') * d i = S₁ at h h1
    generalize hS₂ : ∑ i ∈ range n, (∏ i' ∈ range i, r i') * e i = S₂ at h h2
    generalize hPd : ∏ i ∈ range n, r i = P at h h1 h2 hP
    have hm := congrArg (· % P) h
    have hq := congrArg (· / P) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm
    simp only [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2,
      zero_add] at hq
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · subst hS₁ hS₂ hPd
      exact sr2lgpd_mix_inj r d e n (fun i hi => hd i (by omega)) (fun i hi => he i (by omega))
        hm i hi
    · subst hi; exact hq

theorem sr2lgpd_enc17_inj {n : ℕ} {f g : ℕ → ZMod 17}
    (h : sr2lagEnc17 n f = sr2lagEnc17 n g) : ∀ c < n, f c = g c := by
  intro c hc
  unfold sr2lagEnc17 at h
  have e : ∀ f : ℕ → ZMod 17, ∑ c ∈ range n, (f c).val * 17 ^ c =
      ∑ c ∈ range n, 17 ^ c * (f c).val :=
    fun f => sum_congr rfl fun c _ => Nat.mul_comm _ _
  rw [e, e] at h
  have h1 := sr2lgpi_digit (B := 17) (by norm_num) (f := fun c => (f c).val)
    (fun c => ZMod.val_lt _) hc
  have h2 := sr2lgpi_digit (B := 17) (by norm_num) (f := fun c => (g c).val)
    (fun c => ZMod.val_lt _) hc
  rw [h] at h1
  exact ZMod.val_injective _ (h1.symm.trans h2)

theorem sr2lgpd_mod2 {W X x₁ y₁ x₂ y₂ : ℕ} (hx₁ : x₁ < X) (hy₁ : y₁ < W) (hx₂ : x₂ < X)
    (hy₂ : y₂ < W) (h : (x₁ * W + y₁) % max 1 (X * W) = (x₂ * W + y₂) % max 1 (X * W)) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (sr2lnkf_mul_add_lt hx₁ hy₁) (le_max_right _ _)),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (sr2lnkf_mul_add_lt hx₂ hy₂) (le_max_right _ _))] at h
  have e1 := sr2lal_divmod (x := x₁) hy₁
  have e2 := sr2lal_divmod (x := x₂) hy₂
  rw [h] at e1
  exact ⟨e1.1.symm.trans e2.1, e1.2.symm.trans e2.2⟩

theorem sr2lgpd_digits_eq {n S₁ S₂ : ℕ} (h₁ : S₁ < 17 ^ n) (h₂ : S₂ < 17 ^ n)
    (h : ∀ d < n, S₁ / 17 ^ d % 17 = S₂ / 17 ^ d % 17) : S₁ = S₂ := by
  rw [← sr2itEncD_digits h₁, ← sr2itEncD_digits h₂]
  exact sr2itEncD_congr fun d hd => by unfold incDigit; exact h d hd

/-! ## 2. Layout facts -/

section Lay

variable (lay : Sr2lakLay)

/-- Every index of a section lies in some block. -/
theorem sr2lgpd_site (f : Sr2lakTy → ℕ) {k : ℕ} (hk : k < lay.tot f) :
    ∃ β < lay.nB, ∃ i < f (lay.ty β), k = lay.off f β + i := by
  obtain ⟨⟨β, i⟩, hb⟩ := sr2lagrF_surj lay.nB (fun i => f (lay.ty i)) ⟨k, hk⟩
  exact ⟨β.val, β.isLt, i.val, i.isLt, (congrArg Fin.val hb).symm⟩

/-- The source label splits into `a_proj` bits, spare digits and `rl` bits. -/
theorem sr2lgpd_ls_split (ls : ℕ) :
    ls = ls / (2 ^ lay.RL * 17 ^ lay.SP) * (2 ^ lay.RL * 17 ^ lay.SP) +
      ls / 2 ^ lay.RL % 17 ^ lay.SP * 2 ^ lay.RL + ls % 2 ^ lay.RL := by
  have e1 := Nat.div_add_mod ls (2 ^ lay.RL)
  have e2 := Nat.div_add_mod (ls / 2 ^ lay.RL) (17 ^ lay.SP)
  rw [Nat.div_div_eq_div_mul] at e2
  have key : ∀ q R A S : ℕ, ls = 2 ^ lay.RL * q + R → q = 17 ^ lay.SP * A + S →
      ls = A * (2 ^ lay.RL * 17 ^ lay.SP) + S * 2 ^ lay.RL + R := by
    intro q R A S h1 h2; subst h2; rw [h1]; ring
  exact key _ _ _ _ e1.symm e2.symm

theorem sr2lgpd_A_lt (a : ℕ) :
    sr2lagLabS lay a / (2 ^ lay.RL * 17 ^ lay.SP) < 2 ^ lay.AP := by
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  have h := Nat.mod_lt (a / (2 ^ lay.US * 2 ^ lay.OS * 2 ^ lay.FS)) (sr2lalb_labS_pos lay)
  unfold sr2lagLabS
  unfold Sr2lakLay.labS at h
  calc _ < 2 ^ lay.AP * 17 ^ lay.SP * 2 ^ lay.RL := h
    _ = _ := by ring

end Lay

/-! ## 3. Decoding a donor -/

section Dec

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2lgpd_DKey_lt (v a : ℕ) : sr2lagDKey φ v a < sr2lagDKW lay := by
  unfold sr2lagDKey sr2lagDKW
  refine sr2lgpd_mix_lt (fun β => if (lay.ty β).dense then sr2lagKW (lay := lay) β else 1)
    (fun β => if (lay.ty β).dense then sr2lagKeyB φ v a β else 0) _ fun β _ => ?_
  split_ifs
  · exact sr2lgpi_keyB_lt φ v a β
  · exact one_pos

theorem sr2lgpd_DKey_inj {v₁ a₁ v₂ a₂ : ℕ} (h : sr2lagDKey φ v₁ a₁ = sr2lagDKey φ v₂ a₂)
    {β : ℕ} (hβ : β < lay.nB) (hd : (lay.ty β).dense = true) :
    sr2lagKeyB φ v₁ a₁ β = sr2lagKeyB φ v₂ a₂ β := by
  have hr : ∀ v a, ∀ i < lay.nB, (fun β => if (lay.ty β).dense then sr2lagKeyB φ v a β else 0) i <
      (fun β => if (lay.ty β).dense then sr2lagKW (lay := lay) β else 1) i := by
    intro v a i _
    simp only
    split_ifs
    · exact sr2lgpi_keyB_lt φ v a i
    · exact one_pos
  have := sr2lgpd_mix_inj _ _ _ lay.nB (hr v₁ a₁) (hr v₂ a₂) h β hβ
  simpa [hd] using this

theorem sr2lgpd_mid_lt (v a : ℕ) :
    sr2lagMid φ v a < 2 ^ lay.RL * 17 ^ sr2lagNU (lay := lay) * sr2lagDKW lay := by
  unfold sr2lagMid
  exact sr2lnkf_mul_add_lt (sr2lnkf_mul_add_lt (Nat.mod_lt _ (by positivity))
    (sr2lgpi_enc17_lt _ _)) (sr2lgpd_DKey_lt φ v a)

theorem sr2lgpd_keyB_inj {v₁ a₁ v₂ a₂ β : ℕ} (h : sr2lagKeyB φ v₁ a₁ β = sr2lagKeyB φ v₂ a₂ β) :
    sr2lagOSblk lay a₁ β = sr2lagOSblk lay a₂ β ∧
      sr2lagAPblk lay (sr2lagLabS lay a₁) β = sr2lagAPblk lay (sr2lagLabS lay a₂) β ∧
      ∀ c < (lay.ty β).nJ,
        sr2lagJ φ (sr2lgpiX φ v₁ a₁) (sr2lagSPd lay (sr2lagLabS lay a₁)) β c =
          sr2lagJ φ (sr2lgpiX φ v₂ a₂) (sr2lagSPd lay (sr2lagLabS lay a₂)) β c := by
  unfold sr2lagKeyB at h
  obtain ⟨h1, h2, h3⟩ := sr2lalk_mix3 (sr2lgpi_APblk_lt lay _ β) (sr2lgpi_enc17_lt _ _)
    (sr2lgpi_APblk_lt lay _ β) (sr2lgpi_enc17_lt _ _) h
  exact ⟨h1, h2, sr2lgpd_enc17_inj h3⟩

variable {M : ℕ} (hok : Sr2lagLayOK lay M)
include hok

/-- **A donor is determined by its outer bin, middle prefix and keys.** -/
theorem sr2lgpd_dec {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v₁ v₂ : Fin numR)
    (j₁ j₂ : Fin numJ)
    (ho : (sr2lagPts lay φ π).outer (v₁, π j₁) = (sr2lagPts lay φ π).outer (v₂, π j₂))
    (hm : (sr2lagPts lay φ π).mpre v₁ j₁ = (sr2lagPts lay φ π).mpre v₂ j₂)
    (hk : ∀ s < lay.t, ∀ g < (sr2lagGrp φ).length, ∀ c < sr2lagKK φ g,
      (sr2lagPts lay φ π).key v₁ j₁ s g c = (sr2lagPts lay φ π).key v₂ j₂ s g c) :
    π j₁ = π j₂ ∧ j₁.val / nP = j₂.val / nP := by
  -- outer bin
  have ho' := ho
  simp only [sr2lagPts, sr2lagNInvS] at ho'
  obtain ⟨hus, hov, hrk⟩ := sr2lalk_mix3_mod (sr2lalb_US_lt lay _)
    (sr2lalb_OvS_lt lay (π j₁).isLt) (sr2lalk_rank_lt _ _ (sr2lalk_CA_mem φ _))
    (sr2lalb_US_lt lay _) (sr2lalb_OvS_lt lay (π j₂).isLt)
    (sr2lalk_rank_lt _ _ (sr2lalk_CA_mem φ _)) ho'
  have hCA : sr2lagCA φ (sr2lagU φ v₁.val (π j₁).val) = sr2lagCA φ (sr2lagU φ v₂.val (π j₂).val) :=
    sr2lalk_rank_inj _ _ (fun x _ y _ e => sr2lagCodeS_inj _ e) (sr2lalk_CA_mem φ _)
      (sr2lalk_CA_mem φ _) hrk
  -- middle prefix
  have hm' := hm
  simp only [sr2lagPts] at hm'
  have hjlt : ∀ j : Fin numJ, j.val / nP < numJ / nP + 1 :=
    fun j => Nat.lt_succ_of_le (Nat.div_le_div_right j.isLt.le)
  obtain ⟨hj, hMid⟩ := sr2lgpd_mod2 (hjlt j₁) (sr2lgpd_mid_lt φ _ _) (hjlt j₂)
    (sr2lgpd_mid_lt φ _ _) hm'
  refine ⟨?_, hj⟩
  set a₁ := (π j₁).val with ha₁
  set a₂ := (π j₂).val with ha₂
  set w₁ := v₁.val with hw₁
  set w₂ := v₂.val with hw₂
  unfold sr2lagMid at hMid
  obtain ⟨hrl, hE, hDK⟩ := sr2lalk_mix3 (sr2lgpi_enc17_lt _ _) (sr2lgpd_DKey_lt φ _ _)
    (sr2lgpi_enc17_lt _ _) (sr2lgpd_DKey_lt φ _ _) hMid
  -- all block keys
  have hKB : ∀ β < lay.nB, sr2lagKeyB φ w₁ a₁ β = sr2lagKeyB φ w₂ a₂ β := by
    intro β hβ
    by_cases hd : (lay.ty β).dense = true
    · exact sr2lgpd_DKey_inj φ hDK hβ hd
    · obtain ⟨s, hs, g, hg, c, hc, hsl⟩ := sr2lag_cov hok φ β hβ
      have := hk s hs g hg c hc
      simp only [sr2lagPts, hsl] at this
      simpa [hd] using this
  have hOS := fun β hβ => (sr2lgpd_keyB_inj φ (hKB β hβ)).1
  have hAP := fun β hβ => (sr2lgpd_keyB_inj φ (hKB β hβ)).2.1
  have hJ := fun β hβ => (sr2lgpd_keyB_inj φ (hKB β hβ)).2.2
  -- the whole mixed word
  set x₁ := sr2lgpiX φ w₁ a₁ with hx₁
  set x₂ := sr2lgpiX φ w₂ a₂ with hx₂
  set ls₁ := sr2lagLabS lay a₁ with hls₁
  set ls₂ := sr2lagLabS lay a₂ with hls₂
  have hMw : ∀ m < lay.dX + lay.SP, sr2lagM φ x₁ (sr2lagSPd lay ls₁) m =
      sr2lagM φ x₂ (sr2lagSPd lay ls₂) m := by
    intro m hm
    rcases Nat.lt_or_ge m lay.JT with hJT | hJT
    · obtain ⟨β, hβ, c, hc, rfl⟩ := sr2lgpd_site lay (·.nJ) hJT
      exact hJ β hβ c hc
    · have hmu : m - lay.JT < sr2lagNU (lay := lay) := by unfold sr2lagNU; omega
      have := sr2lgpd_enc17_inj hE (m - lay.JT) hmu
      rwa [Nat.add_sub_cancel' hJT] at this
  have hx : x₁ = x₂ := by
    funext i
    have := hMw i.val (by have := i.isLt; omega)
    unfold sr2lagM at this
    simpa [i.isLt] using this
  have hsp : ∀ d < lay.SP, sr2lagSPd lay ls₁ d = sr2lagSPd lay ls₂ d := by
    intro d hd
    have := hMw (lay.dX + d) (by omega)
    unfold sr2lagM at this
    rw [dif_neg (by omega), dif_neg (by omega), Nat.add_sub_cancel_left, hx] at this
    exact add_right_cancel this
  -- the source label
  have hS : ls₁ / 2 ^ lay.RL % 17 ^ lay.SP = ls₂ / 2 ^ lay.RL % 17 ^ lay.SP := by
    refine sr2lgpd_digits_eq (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
      fun d hd => ?_
    have := hsp d hd
    unfold sr2lagSPd at this
    rw [ZMod.natCast_eq_natCast_iff'] at this
    simpa only [Nat.mod_mod] using this
  have hA : ls₁ / (2 ^ lay.RL * 17 ^ lay.SP) = ls₂ / (2 ^ lay.RL * 17 ^ lay.SP) := by
    apply Nat.eq_of_testBit_eq
    intro k
    rcases Nat.lt_or_ge k lay.AP with hkA | hkA
    · obtain ⟨β, hβ, i, hi, rfl⟩ := sr2lgpd_site lay (·.ap) hkA
      have h := congrArg (fun n => Nat.testBit n i) (hAP β hβ)
      simp only [sr2lgpi_APblk_eq, sr2lalb_bits_testBit _ _ hi] at h
      exact h
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (sr2lgpd_A_lt lay a₁)
          (Nat.pow_le_pow_right (by norm_num) hkA)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (sr2lgpd_A_lt lay a₂)
          (Nat.pow_le_pow_right (by norm_num) hkA))]
  have hls : ls₁ = ls₂ := by
    rw [sr2lgpd_ls_split lay ls₁, sr2lgpd_ls_split lay ls₂, hA, hS, hrl]
  -- the fixed word
  have hu : sr2lagU φ w₁ a₁ = sr2lagU φ w₂ a₂ := by
    rw [← sr2lalr_F_CX φ (sr2lagU φ w₁ a₁), ← sr2lalr_F_CX φ (sr2lagU φ w₂ a₂)]
    rw [hCA]
    exact congrArg (fun x => (sr2lagAct φ).F x _) hx
  have hF : ∀ β < lay.nB, ∀ p < (lay.ty β).nF, ∀ i < 17,
      ((lay.ty β).fM.getD p 0).testBit i = true →
        sr2lagPhysF lay w₁ a₁ β p (i : ZMod 17) = sr2lagPhysF lay w₂ a₂ β p (i : ZMod 17) := by
    intro β hβ p hp i _ _
    set q := sr2lagPermInv (lay.ty β).nF (sr2lagD φ (sr2lagFFix lay ls₁ β)) p with hq
    have hqlt : q < (lay.ty β).nF := sr2lalb_permInv_lt hp
    have hsl : sr2lagFSlot φ ls₁ β q = p := sr2lalb_perm_permInv hp
    have hslt : lay.off (·.nF) β + q < lay.mF := sr2lalr_off_lt lay (·.nF) hβ hqlt
    have h := congrFun hu ⟨_, hslt⟩
    simp only [sr2lagU, sr2lalr_fSite lay hβ hqlt] at h
    rw [← hls₁, ← hls₂, ← hls, hsl] at h
    have h2 := congrArg (fun w => w (srAff17Apply (sr2lagFOri φ ls₁ β q) (i : ZMod 17))) h
    simp only [srAff17ActWord_apply] at h2
    exact h2
  have hO : ∀ β < lay.nB, ∀ p < (lay.ty β).nO, ∀ i < 17,
      ((lay.ty β).oM.getD p 0).testBit i = true →
        sr2lagPhysO lay w₁ a₁ β p (i : ZMod 17) = sr2lagPhysO lay w₂ a₂ β p (i : ZMod 17) := by
    intro β hβ p hp i hi hb
    rw [sr2lgpi_physO lay _ _ _ _ hp, sr2lgpi_physO lay _ _ _ _ hp]
    unfold sr2lagPhys
    rw [sr2lalp_val17 hi, if_pos hb, if_pos hb, hOS β hβ]
  exact Fin.ext (sr2lal_pool_eq lay hus hov hls hF hO)

end Dec

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind, piece A: the point data are sound (`ModSr2LayAffineKindGeoPtsOK`)

**`sr2lag_ptsOK`**: under `Sr2lagLayOK lay M` and the pool decode `hdec` (a name is determined by
its pool word and slot `j / nP`), the affine point data `sr2lagPts lay φ π` satisfy
`Sr2lakPtsOK` at the entry `sr2lagEnt lay M φ`, power `lay.t` and local tables `sr2lagLoc' lay φ`,
for **every** digit vector `φ` (no good-`φ` hypothesis is needed).

* `inc` (`sr2lgpi_inc`, ModSr2LayAffineKindGeoPtsOKInc): the donor's local name at a slot is
  `sr2lagLNameT` of its local word `sr2lagLocW` (frames decoded from the seed code, the hidden and
  visible shifts absorbed by the local pure action), so `Sr2lagRecOK.inc` applies; dummy copies
  use `(y0, key0)`, dense blocks `(0, 0)`.
* `dec` (`sr2lgpd_dec`, ModSr2LayAffineKindGeoPtsOKDec): outer bin, middle prefix and keys
  rebuild the pool word and the slot; then `hdec`.

`sr2lag_ptsOK_dat` is the same statement at the frame datum `sr2lagDat`.
-/

namespace APSPResearch.Modular.SharedRows

/-- **The affine point data are sound.** -/
theorem sr2lag_ptsOK {lay : Sr2lakLay} {M : ℕ} (hok : Sr2lagLayOK lay M) (φ : Sr2lakDig lay)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (hdec : ∀ j₁ j₂ : Fin numJ, π j₁ = π j₂ → j₁.val / nP = j₂.val / nP → j₁ = j₂) :
    Sr2lakPtsOK inst π (sr2lagEnt lay M φ) lay.t (sr2lagLoc' lay φ) (sr2lagPts lay φ π) where
  inc v j _ s _ g hg c _ := by
    rw [sr2lag_us_len] at hg
    exact sr2lgpi_inc hok φ π v j s g c hg
  dec v₁ v₂ j₁ j₂ _ _ ho hm hk := by
    obtain ⟨h1, h2⟩ := sr2lgpd_dec φ hok π v₁ v₂ j₁ j₂ ho hm
      (fun s hs g hg c hc => hk s hs g (by rw [sr2lag_us_len]; exact hg) c hc)
    exact hdec j₁ j₂ h1 h2


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Planner hub: the sub-pool reindex of the affine root geometry (`ModSr2HubRootRe`)

Prefix `sr2hre`. Main-approved option B (hub only, no affine edits). The affine frame datum
`sr2lagDat lay M π v₀ j₀` uses the slot `j / nP` of a name `j : Fin numJ` in the middle prefix.
The hub wants the slot to be the **rank `rk j` of `j` inside its sub-pool** (`rk j < SL`,
`SL = 2^{⌊p·log₂ n⌋}`). So the affine datum is instantiated on the name space
`Fin (SL·nSub)` with pool map `π' j' = j' % nSub` (`sr2hreP`); a hub name `j` sits at
`e j = (rk j % SL)·nSub + sub j` (`sr2hreE`), so `π' (e j) = sub j` and `e j / nSub = rk j`. The
hub datum is the pull-back along `e` (`sr2hreDat`): point data and labels at `e j`, and the
labelling's name decoder composed with the inverse `sr2hreInv`.

* `sr2hre_dec'`: the affine decoding hypothesis `hdec` holds at `π'` (always).
* `sr2hre_E_inj`: `e` is injective given the Sel clauses `hsubdec` (`(sub, rk)` injective) and
  `hrk` (`rk j < SL`).
* `sr2hre_ptsOK`: the hub's `Sr2lakPtsOK` from the affine lemma (`sr2lag_ptsOK`) at `π'`.
* `sr2hre_labOK`: the hub's `Sr2lvtLabOK ∧ Sr2lvtRpOK` from the affine `sr2lal_labOK_dat` at
  `π'`, used on the full instance `sr2hreFull` (every name has a nonempty list, so every hub edge
  maps to an edge there).
* `nMP` of the pulled-back datum is `max 1 ((SL + 1)·…)` (`numJ' / nSub = SL`): the middle slot
  factor is `SL + 1` instead of `n/nSub + 1`.

1. **Sub-pools** (Sel4): fields `srk : Fin n → ℕ` (named `srk`; `Sr2hpySel.rk` is the rectangle of
   a piece); `OK.hsubdec : sub j₁ = sub j₂ → srk j₁ = srk j₂ → j₁ = j₂`;
   `OK.hrk : srk j < sr2hpySL n`, `sr2hpySL n = 2^(Nat.log2 n * 799647887 / 2500000000)`
   (`p = srCert2.p`); `OK.hnSub : nSub ≤ 64 * 2^(Nat.log2 n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10^98)` (= `Sr2hrnSubB`;
   `Sr2hrnSubCtx` is `hC.1.hnSub`); `OK.hpool` unchanged (`S ≤ 4N^{1−ν}`). The RAM sets
   `kThreshNum = 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001` (`Sr2hpRamOut.hkThresh_lo/hi` allow it).
2. **Geometry (option B, this file)**: `Sr2hpRootGeo` takes `srk` after `sub`;
   `sr2hrmDat lay M E sub srk hn φ` (RootMath) is the affine datum on `Fin (SL·nSub)` pulled back.
   Proved: label validity `sr2hrd_hlab` (needs `hsubdec`, `hrk`) and point validity
   `sr2hrd_ptsOK` (the RAM's `OK.hpts`, at every φ). No affine file was edited.
3. **Pessimistic estimator** (RootMath): data `D.U M E nSub sub srk i pre`; `pe pre =
   ⌊Dn·Σ_i U_i(pre)/θ_i⌋` (proper prefixes), `⌊Dn·Σ_i T_i(φ)/θ_i⌋` at full digits; `peB = Dn·#T`.
   `Sr2hrRootMeans D` = `Sr2hrmEst` at every env (θ_i > 0; `T_i φ ≤ U_i(digits φ)`;
   `Σ_{d<rad} U_i(pre++[d]) ≤ rad·U_i(pre)`; `Σ_i U_i([])/θ_i ≤ #T`). Proved: `sr2hrm_test_le`
   (needs only θ_i > 0), `sr2hrm_pe_exists` (greedy digits with `pe ≤ peB`: the RAM's choice),
   `sr2hrm_est_of_mean` (conditional means are exact estimators: `sr2hrm_meanQ_split`).
   Root tests (RootData): 0/1 cls (`sr2hrdTh`), 2 PI (1/9), 3 nOut (`sr2hrdTh3 = 1 +
   2·NInvS·2^{17mF}/17^{dX}`), 4 tail, 5 child (1/9); old test 4 dropped; `#T = 6`, factor 7.
   `sr2hrdD.U` = conditional means; `sr2hrd_means_of ThrMeans OutTh` (both proved:
   `sr2hrh_thr_of sr2hrj_indMeans`, `sr2hrn_outTh`).

*Piece-dependent* (single-donor pieces; to be re-targeted):
4. **Dyadic weight** (Sel4): `wt pc = 2^⌈log₂N·(d_f − s_f)⌉`, `wt_bounds : wtR ≤ wt ≤ 2·wtR`
   (Mom/Loc absorbs the 2 in kS). Only the per-piece `wt` is piece-level; the rounding lemma
   `sr2hpy_dyad_bounds` is generic.

Pitfall: `S.φ` lives in `Fin (rg …).nd → Fin (rg …).rad`;
state facts at `Sr2lakDig (D.lay M n)` and close with `exact`/`rw [← …]` (implicit `nd/rad` of
`sr2lcDigits` do not unify syntactically).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. The reindexing maps -/

section Maps

variable {n nSub : ℕ} {SL : ℕ}

theorem sr2hre_nSub_pos (j' : Fin (SL * nSub)) : 0 < nSub := by
  rcases Nat.eq_zero_or_pos nSub with h | h
  · subst h; exact absurd j'.isLt (by simp)
  · exact h

/-- The pool of a reindexed name: `j' % nSub`. -/
def sr2hreP (j' : Fin (SL * nSub)) : Fin nSub := ⟨j'.val % nSub, Nat.mod_lt _ (sr2hre_nSub_pos j')⟩

theorem sr2hre_E_lt (hSL : 0 < SL) (sub : Fin n → Fin nSub) (rk : Fin n → ℕ) (j : Fin n) : (rk j % SL) * nSub + (sub j).val < SL * nSub := by
  have h1 : rk j % SL + 1 ≤ SL := Nat.mod_lt _ hSL
  calc (rk j % SL) * nSub + (sub j).val < (rk j % SL) * nSub + nSub :=
        Nat.add_lt_add_left (sub j).isLt _
    _ = (rk j % SL + 1) * nSub := by ring
    _ ≤ SL * nSub := Nat.mul_le_mul_right _ h1

/-- The position of a hub name: `(rk j % SL)·nSub + sub j`. -/
def sr2hreE (hSL : 0 < SL) (sub : Fin n → Fin nSub) (rk : Fin n → ℕ) (j : Fin n) : Fin (SL * nSub) := ⟨(rk j % SL) * nSub + (sub j).val, sr2hre_E_lt hSL sub rk j⟩

theorem sr2hre_P_E (hSL : 0 < SL) (sub : Fin n → Fin nSub) (rk : Fin n → ℕ) (j : Fin n) : sr2hreP (sr2hreE hSL sub rk j) = sub j := by
  apply Fin.ext
  show ((rk j % SL) * nSub + (sub j).val) % nSub = (sub j).val
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (sub j).isLt]

theorem sr2hre_E_div (hSL : 0 < SL) (sub : Fin n → Fin nSub) (rk : Fin n → ℕ) (j : Fin n) : (sr2hreE hSL sub rk j).val / nSub = rk j % SL := by
  show ((rk j % SL) * nSub + (sub j).val) / nSub = rk j % SL
  have hpos : 0 < nSub := lt_of_le_of_lt (Nat.zero_le _) (sub j).isLt
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (sub j).isLt, Nat.zero_add]

/-- **`e` is injective** given `hsubdec` and `hrk`. -/
theorem sr2hre_E_inj (hSL : 0 < SL) (sub : Fin n → Fin nSub) (rk : Fin n → ℕ) (hdec : ∀ j₁ j₂ : Fin n, sub j₁ = sub j₂ → rk j₁ = rk j₂ → j₁ = j₂)
    (hrk : ∀ j, rk j < SL) : Function.Injective (sr2hreE hSL sub rk) := by
  intro j₁ j₂ h
  have h1 : sub j₁ = sub j₂ := by
    rw [← sr2hre_P_E hSL sub rk j₁, ← sr2hre_P_E hSL sub rk j₂, h]
  have h2 : rk j₁ = rk j₂ := by
    have := congrArg (fun j' : Fin (SL * nSub) => j'.val / nSub) h
    simp only [sr2hre_E_div] at this
    rwa [Nat.mod_eq_of_lt (hrk j₁), Nat.mod_eq_of_lt (hrk j₂)] at this
  exact hdec j₁ j₂ h1 h2

/-- The affine decoding hypothesis at `π' = sr2hreP`. -/
theorem sr2hre_dec' : ∀ j₁ j₂ : Fin (SL * nSub), sr2hreP (SL := SL) j₁ = sr2hreP j₂ →
    j₁.val / nSub = j₂.val / nSub → j₁ = j₂ := by
  intro j₁ j₂ h1 h2
  have h1' : j₁.val % nSub = j₂.val % nSub := congrArg Fin.val h1
  apply Fin.ext
  rw [← Nat.div_add_mod j₁.val nSub, ← Nat.div_add_mod j₂.val nSub, h1', h2]

/-- Inverse of `e` (default `j₀` off the image). -/
def sr2hreInv (hSL : 0 < SL) (sub : Fin n → Fin nSub) (rk : Fin n → ℕ) (j₀ : Fin n) (j' : Fin (SL * nSub)) : Fin n :=
  ((List.finRange n).find? fun j => decide (sr2hreE hSL sub rk j = j')).getD j₀

theorem sr2hre_inv_E (hSL : 0 < SL) (sub : Fin n → Fin nSub) (rk : Fin n → ℕ) (j₀ : Fin n) (hinj : Function.Injective (sr2hreE hSL sub rk)) (j : Fin n) :
    sr2hreInv hSL sub rk j₀ (sr2hreE hSL sub rk j) = j := by
  unfold sr2hreInv
  cases h : (List.finRange n).find? fun j' => decide (sr2hreE hSL sub rk j' = sr2hreE hSL sub rk j)
  · exfalso
    have := List.find?_eq_none.1 h j (List.mem_finRange j)
    simp at this
  · rename_i j₁
    have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    exact hinj this

end Maps

/-! ## 2. The full instance -/

/-- Every list is `{0}`, nothing else: every name is a donor of every row. -/
def sr2hreFull (numR numI numJ w : ℕ) : SrListInst numR numI numJ w where
  T _ _ := 0
  E _ _ := ∅
  L _ _ := {0}
  capA := 0
  capB := numJ
  hcapA _ := by simp
  hcapB _ := by simp

/-! ## 3. Pull-back of a datum -/

section Pull

variable {numR numJ numJ' nP : ℕ} (e : Fin numJ → Fin numJ') (inv : Fin numJ' → Fin numJ)

/-- Point data along `e`. -/
def sr2hrePts (P : Sr2lakPts numR numJ' nP) : Sr2lakPts numR numJ nP where
  nOut := P.nOut
  nRP := P.nRP
  nMP := P.nMP
  outer := P.outer
  rpre := P.rpre
  mpre v j := P.mpre v (e j)
  y := P.y
  key v j := P.key v (e j)
  outer_lt := P.outer_lt
  rpre_lt := P.rpre_lt
  mpre_lt v j := P.mpre_lt v (e j)

/-- An edge along `e`. -/
def sr2hreEdge (x : Sr2lcEdge numR numJ nP) : Sr2lcEdge numR numJ' nP := (x.1, e x.2.1, x.2.2)

/-- The labelling along `e` (name decoder through `inv`). -/
def sr2hreLab (L : Sr2lvtLab numR numJ' nP) : Sr2lvtLab numR numJ nP where
  nT := L.nT
  pop := L.pop
  sig := L.sig
  cR := L.cR
  cJ := L.cJ
  etup x := L.etup (sr2hreEdge e x)
  erow x := L.erow (sr2hreEdge e x)
  ename x := L.ename (sr2hreEdge e x)
  vOf := L.vOf
  jOf τ j' := inv (L.jOf τ j')
  rp τ D := L.rp τ (D.1, e D.2)

/-- **The pulled-back datum.** -/
def sr2hreDat (d : Sr2lakDat numR numJ' nP) : Sr2lakDat numR numJ nP :=
  ⟨d.ent, d.t, d.loc, sr2hrePts e d.pts, sr2hreLab e inv d.lab⟩




/-- Hub edges map to edges of the full instance. -/
theorem sr2hre_edge_mem {numI w : ℕ} (inst : SrListInst numR numI numJ w) (d : Sr2lakDat numR numJ' nP)
    (π : Fin numJ → Fin nP) (π' : Fin numJ' → Fin nP) (hπ : ∀ j, π' (e j) = π j)
    {x : Sr2lcEdge numR numJ nP} (hx : x ∈ sr2lcEdges inst π ((sr2hreDat e inv d).frame π)) :
    sr2hreEdge e x ∈ sr2lcEdges (sr2hreFull numR numI numJ' w) π' (d.frame π') := by
  simp only [sr2lcEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨-, hne, hb, hr⟩ := hx
  refine ⟨⟨0, Finset.mem_singleton_self _⟩, ?_, ?_, ?_⟩
  · show (x.1, π' (e x.2.1)) ≠ (x.2.2.1, x.2.2.2); rw [hπ]; exact hne
  · show (d.frame π').bin (x.1, π' (e x.2.1)) = (d.frame π').bin (x.2.2.1, x.2.2.2)
    rw [hπ]; exact hb
  · show (d.frame π').row (x.1, π' (e x.2.1)) = (d.frame π').row (x.2.2.1, x.2.2.2)
    rw [hπ]; exact hr

/-- **Label validity along `e`.** -/
theorem sr2hre_labOK_of {numI w : ℕ} (inst : SrListInst numR numI numJ w)
    (d : Sr2lakDat numR numJ' nP) (π : Fin numJ → Fin nP) (π' : Fin numJ' → Fin nP)
    (hπ : ∀ j, π' (e j) = π j) (hinv : ∀ j, inv (e j) = j)
    (h : Sr2lvtLabOK (sr2hreFull numR numI numJ' w) π' (d.frame π') d.lab ∧
      Sr2lvtRpOK (sr2hreFull numR numI numJ' w) π' (d.frame π') d.lab) :
    Sr2lvtLabOK inst π ((sr2hreDat e inv d).frame π) (sr2hreDat e inv d).lab ∧
      Sr2lvtRpOK inst π ((sr2hreDat e inv d).frame π) (sr2hreDat e inv d).lab := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h.1 _ (sr2hre_edge_mem e inv inst d π π' hπ hx)
    refine ⟨h1, h2, h3, h4, ?_⟩
    show inv (d.lab.jOf (d.lab.etup (sr2hreEdge e x)) (d.lab.ename (sr2hreEdge e x))) = x.2.1
    rw [h5]; exact hinv x.2.1
  · exact h.2 _ (sr2hre_edge_mem e inv inst d π π' hπ hx)

/-- **Point validity along `e`.** -/
theorem sr2hre_ptsOK_of {numI w : ℕ} (inst : SrListInst numR numI numJ w)
    {ent : List IncFactor × ℕ} {t : ℕ} {loc : Sr2lakLoc} (P : Sr2lakPts numR numJ' nP)
    (π : Fin numJ → Fin nP) (π' : Fin numJ' → Fin nP) (hπ : ∀ j, π' (e j) = π j)
    (hinj : Function.Injective e)
    (h : Sr2lakPtsOK (sr2hreFull numR numI numJ' w) π' ent t loc P) :
    Sr2lakPtsOK inst π ent t loc (sr2hrePts e P) where
  inc v j _ s hs g hg c hc := by
    have := h.inc v (e j) ⟨0, Finset.mem_singleton_self _⟩ s hs g hg c hc
    rw [hπ] at this
    exact this
  dec v₁ v₂ j₁ j₂ _ _ ho hm hk := by
    apply hinj
    refine h.dec v₁ v₂ (e j₁) (e j₂) ⟨0, Finset.mem_singleton_self _⟩
      ⟨0, Finset.mem_singleton_self _⟩ ?_ hm hk
    rw [hπ, hπ]; exact ho

end Pull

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
# W16(a) affine kind, piece C: the local W12 records of a base type (`ModSr2LayAffineKindRecipeRec`)

For a base type `τ` and seed code `i` (a whole omitted frame table), `sr2lakrrRec τ M i` is the
record `Sr2lagRecOK τ M · i` asks for:

* **sparse** types: dimensions `A = ACU`, `B = CU`, middle radix `abu = ABU` of
  `incDimsPow (τ.fac.dims1 M) τ.fac.mult` (one block of the base factor);
  keys `(os, apv, Jv)` encoded by `sr2lagKeyL` (`nKey = τ.nKey = 2^oS · 2^ap · 17^nJ`), the names of
  a key are the local names of all local words with that key (`sr2lakrrNm`, over `ot`, `tpv`), and
  the prefix permutation is a balanced one (`sr2if_balanced_exists`, ordinal radix
  `E = 2K`, `K = max 16 ⌈log₂ (nKey · A)⌉`);
* **dense** types: one key, the single name `0`, `E = 1`.

`sr2lakrr_ok_sparse` / `sr2lakrr_ok_dense` prove `Sr2lagRecOK` from the numeric facts
`2^oT · 2^tp ≤ A`, `#local orbits ≤ A·B`, `nKey · E ≤ abu` (sparse) and `0 < A, B, abu` (dense).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

section Key

variable (τ : Sr2lakTy)

/-- `F₁₇` digits as `Fin 17` (definitional). -/
def sr2lakrrTF (v : ZMod 17) : Fin 17 := v
def sr2lakrrOF (v : Fin 17) : ZMod 17 := v

theorem sr2lakrr_OF_TF (v : ZMod 17) : sr2lakrrOF (sr2lakrrTF v) = v := rfl

theorem sr2lakrr_enc_eq (n : ℕ) (f : ℕ → ZMod 17) :
    sr2lagEnc17 n f = (finFunctionFinEquiv (fun c : Fin n => sr2lakrrTF (f c))).val := by
  rw [finFunctionFinEquiv_apply, sr2lagEnc17,
    ← Fin.sum_univ_eq_sum_range (fun c => (f c).val * 17 ^ c)]
  rfl

/-- Key decoders: omitted sources, `a_proj`, `J`. -/
def sr2lakrrDO (key : ℕ) : ℕ := key / 17 ^ τ.nJ / 2 ^ τ.ap
def sr2lakrrDA (key : ℕ) : ℕ := key / 17 ^ τ.nJ % 2 ^ τ.ap
def sr2lakrrDJ (key : ℕ) : Fin τ.nJ → ZMod 17 := fun c =>
  sr2lakrrOF (finFunctionFinEquiv.symm
    (⟨key % 17 ^ τ.nJ, Nat.mod_lt _ (by positivity)⟩ : Fin (17 ^ τ.nJ)) c)

theorem sr2lakrr_keyL_eq (os apv : ℕ) (Jv : Fin τ.nJ → ZMod 17) :
    sr2lagKeyL τ os apv Jv = (os * 2 ^ τ.ap + apv) * 17 ^ τ.nJ +
      (finFunctionFinEquiv (fun c : Fin τ.nJ => sr2lakrrTF (Jv c))).val := by
  unfold sr2lagKeyL
  rw [sr2lakrr_enc_eq]
  congr 3
  funext c
  simp [c.isLt]

/-- **Key decoding.** -/
theorem sr2lakrr_dec {os apv : ℕ} (ha : apv < 2 ^ τ.ap) (Jv : Fin τ.nJ → ZMod 17) :
    sr2lakrrDO τ (sr2lagKeyL τ os apv Jv) = os ∧ sr2lakrrDA τ (sr2lagKeyL τ os apv Jv) = apv ∧
      sr2lakrrDJ τ (sr2lagKeyL τ os apv Jv) = Jv := by
  set F := finFunctionFinEquiv (fun c : Fin τ.nJ => sr2lakrrTF (Jv c)) with hF
  have hlt : F.val < 17 ^ τ.nJ := F.isLt
  have hp : 0 < 17 ^ τ.nJ := by positivity
  have hk := sr2lakrr_keyL_eq τ os apv Jv
  rw [← hF] at hk
  have hq : sr2lagKeyL τ os apv Jv / 17 ^ τ.nJ = os * 2 ^ τ.ap + apv := by
    rw [hk, Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hlt, zero_add]
  have hr : sr2lagKeyL τ os apv Jv % 17 ^ τ.nJ = F.val := by
    rw [hk, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  refine ⟨?_, ?_, ?_⟩
  · unfold sr2lakrrDO
    rw [hq, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt ha,
      zero_add]
  · unfold sr2lakrrDA
    rw [hq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  · funext c
    unfold sr2lakrrDJ
    have : (⟨sr2lagKeyL τ os apv Jv % 17 ^ τ.nJ, Nat.mod_lt _ hp⟩ : Fin (17 ^ τ.nJ)) = F :=
      Fin.ext hr
    rw [this, hF, Equiv.symm_apply_apply]
    exact sr2lakrr_OF_TF _

/-- **Key range.** -/
theorem sr2lakrr_key_lt {os apv : ℕ} (ho : os < 2 ^ τ.oS) (ha : apv < 2 ^ τ.ap)
    (Jv : Fin τ.nJ → ZMod 17) : sr2lagKeyL τ os apv Jv < τ.nKey := by
  have hlt := (finFunctionFinEquiv (fun c : Fin τ.nJ => sr2lakrrTF (Jv c))).isLt
  rw [sr2lakrr_keyL_eq]
  unfold Sr2lakTy.nKey
  have h1 : os * 2 ^ τ.ap + apv + 1 ≤ 2 ^ τ.oS * 2 ^ τ.ap := by
    calc os * 2 ^ τ.ap + apv + 1 ≤ os * 2 ^ τ.ap + 2 ^ τ.ap := by omega
      _ = (os + 1) * 2 ^ τ.ap := by ring
      _ ≤ 2 ^ τ.oS * 2 ^ τ.ap := Nat.mul_le_mul_right _ ho
  calc (os * 2 ^ τ.ap + apv) * 17 ^ τ.nJ + _ < (os * 2 ^ τ.ap + apv) * 17 ^ τ.nJ + 17 ^ τ.nJ :=
        by omega
    _ = (os * 2 ^ τ.ap + apv + 1) * 17 ^ τ.nJ := by ring
    _ ≤ 2 ^ τ.oS * 2 ^ τ.ap * 17 ^ τ.nJ := Nat.mul_le_mul_right _ h1

/-- A local name is below the number of local orbits. -/
theorem sr2lakrr_lname_lt (w : SrSites17 τ.nO) :
    sr2lagLNameT τ w < (univ.image (sr2lagLRepT τ)).card := by
  unfold sr2lagLNameT
  apply card_lt_card
  apply filter_ssubset.mpr
  exact ⟨_, mem_image_of_mem _ (mem_univ w), lt_irrefl _⟩

end Key

/-! ## The records -/

section Rec

variable (τ : Sr2lakTy) (M : ℕ)

/-- Record dimensions from the base factor. -/
def sr2lakrrA : ℕ := (incDimsPow (τ.fac.dims1 M) τ.fac.mult).ACU
def sr2lakrrB : ℕ := (incDimsPow (τ.fac.dims1 M) τ.fac.mult).CU
def sr2lakrrAbu : ℕ := (incDimsPow (τ.fac.dims1 M) τ.fac.mult).ABU

/-- The names of a key: local names of the local words with that key, over `ot`, `tpv`. -/
def sr2lakrrNm (i key : ℕ) : List ℕ :=
  (List.range (2 ^ τ.oT)).flatMap fun ot => (List.range (2 ^ τ.tp)).map fun tpv =>
    sr2lagLNameT τ (sr2lagLocW τ i (sr2lakrrDO τ key) ot (sr2lakrrDA τ key) tpv (sr2lakrrDJ τ key))

theorem sr2lakrr_nm_len (i key : ℕ) : (sr2lakrrNm τ i key).length = 2 ^ τ.oT * 2 ^ τ.tp := by
  simp [sr2lakrrNm, List.length_flatMap, List.map_const', List.sum_replicate]

/-- The incidence sets. -/
def sr2lakrrS (i : ℕ) (key : Fin τ.nKey) : Finset (Fin (sr2lakrrA τ M * sr2lakrrB τ M)) :=
  univ.filter fun y => y.val ∈ sr2lakrrNm τ i key.val

theorem sr2lakrr_S_card (i : ℕ) (key : Fin τ.nKey) :
    (sr2lakrrS τ M i key).card ≤ 2 ^ τ.oT * 2 ^ τ.tp := by
  rw [← sr2lakrr_nm_len τ i key.val]
  refine le_trans ?_ (List.toFinset_card_le _)
  refine card_le_card_of_injOn (fun y => y.val) ?_ ?_
  · intro y hy
    simp only [sr2lakrrS, coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hy
    simpa using hy
  · intro a _ b _ h; exact Fin.ext h

/-- The incidence lists. -/
def sr2lakrrAdj (i : ℕ) : List (List ℕ) :=
  (List.range τ.nKey).map fun key =>
    (sr2lakrrNm τ i key).filter fun x => x < sr2lakrrA τ M * sr2lakrrB τ M

theorem sr2lakrr_adj_rep (i : ℕ) : Sr2IfAdjRep (sr2lakrrS τ M i) (sr2lakrrAdj τ M i) := by
  refine ⟨by simp [sr2lakrrAdj], fun key x => ?_⟩
  rw [List.getD_eq_getElem _ _ (by simp [sr2lakrrAdj])]
  simp only [sr2lakrrAdj, List.getElem_map, List.getElem_range, List.mem_filter,
    decide_eq_true_eq, sr2lakrrS, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hm, hl⟩; exact ⟨⟨x, hl⟩, hm, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.isLt⟩

/-- Half the ordinal radix. -/
def sr2lakrrK : ℕ := max 16 (Nat.clog 2 (τ.nKey * sr2lakrrA τ M))

theorem sr2lakrr_K_ge : 16 ≤ sr2lakrrK τ M := le_max_left _ _

theorem sr2lakrr_K_cap : τ.nKey * sr2lakrrA τ M ≤ 2 ^ (2 * (2 * sr2lakrrK τ M)) := by
  refine (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right two_pos ?_)
  have := le_max_right 16 (Nat.clog 2 (τ.nKey * sr2lakrrA τ M))
  unfold sr2lakrrK; omega

/-- The sparse side conditions. -/
def Sr2lakrrHyp : Prop := 0 < sr2lakrrB τ M ∧ 2 ^ τ.oT * 2 ^ τ.tp ≤ sr2lakrrA τ M

theorem sr2lakrr_bal (i : ℕ) (h : Sr2lakrrHyp τ M) :
    ∃ σ : Equiv.Perm (Fin (sr2lakrrA τ M * sr2lakrrB τ M)), ∀ (loc adj : List (List ℕ)),
      Sr2IfAdjRep (sr2lakrrS τ M i) adj →
        (sr2ifOfPerm (sr2lakrrA τ M) (sr2lakrrB τ M) (2 * sr2lakrrK τ M) τ.nKey loc σ adj).Valid := by
  obtain ⟨σ, hσ⟩ := sr2if_balanced_exists (sr2lakrrS τ M i) h.1 (sr2lakrr_K_ge τ M)
    (fun key => (sr2lakrr_S_card τ M i key).trans h.2) (sr2lakrr_K_cap τ M)
  exact ⟨σ, fun loc adj ha => (hσ loc adj ha).1⟩

/-- **The balanced prefix permutation** of seed code `i`. -/
noncomputable def sr2lakrrSig (i : ℕ) : Equiv.Perm (Fin (sr2lakrrA τ M * sr2lakrrB τ M)) := by
  classical
  exact if h : Sr2lakrrHyp τ M then Classical.choose (sr2lakrr_bal τ M i h) else Equiv.refl _

/-- The dense incidence set: the single name `0`. -/
def sr2lakrrSD (_ : Fin 1) : Finset (Fin (sr2lakrrA τ M * sr2lakrrB τ M)) :=
  univ.filter fun y => y.val = 0

/-- **The record of seed code `i`.** -/
noncomputable def sr2lakrrRec (i : ℕ) : Sr2lakRec :=
  if τ.dense then
    ⟨sr2ifOfPerm (sr2lakrrA τ M) (sr2lakrrB τ M) 1 1 [] (Equiv.refl _) [[0]],
      sr2lakrrAbu τ M, 0, 0⟩
  else
    ⟨sr2ifOfPerm (sr2lakrrA τ M) (sr2lakrrB τ M) (2 * sr2lakrrK τ M) τ.nKey [] (sr2lakrrSig τ M i)
        (sr2lakrrAdj τ M i),
      sr2lakrrAbu τ M,
      sr2lagLNameT τ (sr2lagLocW τ i 0 0 0 0 fun _ => 0), sr2lagKeyL τ 0 0 fun _ => 0⟩

/-- **Sparse records are OK.** -/
theorem sr2lakrr_ok_sparse (hd : τ.dense = false) (i : ℕ) (hB : 0 < sr2lakrrB τ M)
    (hA : 2 ^ τ.oT * 2 ^ τ.tp ≤ sr2lakrrA τ M)
    (hname : (univ.image (sr2lagLRepT τ)).card ≤ sr2lakrrA τ M * sr2lakrrB τ M)
    (habu : τ.nKey * (2 * sr2lakrrK τ M) ≤ sr2lakrrAbu τ M) :
    Sr2lagRecOK τ M (sr2lakrrRec τ M i) i := by
  have hH : Sr2lakrrHyp τ M := ⟨hB, hA⟩
  have hA0 : 0 < sr2lakrrA τ M := lt_of_lt_of_le (by positivity) hA
  have hspec := Classical.choose_spec (sr2lakrr_bal τ M i hH)
  have hσ : sr2lakrrSig τ M i = Classical.choose (sr2lakrr_bal τ M i hH) := by
    unfold sr2lakrrSig; rw [dif_pos hH]
  have hV := hspec [] (sr2lakrrAdj τ M i) (sr2lakrr_adj_rep τ M i)
  rw [← hσ] at hV
  have hnK : 0 < τ.nKey := by unfold Sr2lakTy.nKey; positivity
  -- names of a decoded key
  have hmem : ∀ os < 2 ^ τ.oS, ∀ ot < 2 ^ τ.oT, ∀ apv < 2 ^ τ.ap, ∀ tpv < 2 ^ τ.tp,
      ∀ Jv : Fin τ.nJ → ZMod 17,
      sr2lagLNameT τ (sr2lagLocW τ i os ot apv tpv Jv) < sr2lakrrA τ M * sr2lakrrB τ M ∧
      sr2lagLNameT τ (sr2lagLocW τ i os ot apv tpv Jv) ∈
        (sr2lakrrAdj τ M i).getD (sr2lagKeyL τ os apv Jv) [] := by
    intro os hos ot hot apv hapv tpv htpv Jv
    have hlt := (sr2lakrr_lname_lt τ (sr2lagLocW τ i os ot apv tpv Jv)).trans_le hname
    refine ⟨hlt, ?_⟩
    have hk := sr2lakrr_key_lt τ hos hapv Jv
    rw [List.getD_eq_getElem _ _ (by simpa [sr2lakrrAdj] using hk)]
    simp only [sr2lakrrAdj, List.getElem_map, List.getElem_range, List.mem_filter,
      decide_eq_true_eq]
    refine ⟨?_, hlt⟩
    obtain ⟨h1, h2, h3⟩ := sr2lakrr_dec τ (os := os) hapv Jv
    simp only [sr2lakrrNm, List.mem_flatMap, List.mem_range, List.mem_map, h1, h2, h3]
    exact ⟨ot, hot, tpv, htpv, rfl⟩
  have hR : (sr2lakrrRec τ M i) = ⟨sr2ifOfPerm (sr2lakrrA τ M) (sr2lakrrB τ M)
      (2 * sr2lakrrK τ M) τ.nKey [] (sr2lakrrSig τ M i) (sr2lakrrAdj τ M i), sr2lakrrAbu τ M,
      sr2lagLNameT τ (sr2lagLocW τ i 0 0 0 0 fun _ => 0), sr2lagKeyL τ 0 0 fun _ => 0⟩ := by
    unfold sr2lakrrRec; rw [hd]; rfl
  have h0 := hmem 0 (by positivity) 0 (by positivity) 0 (by positivity) 0 (by positivity)
    (fun _ => 0)
  rw [hR]
  constructor
  · exact hV
  · exact hA0
  · exact hB
  · exact lt_of_lt_of_le (by have := sr2lakrr_K_ge τ M; positivity) habu
  · show 0 < 2 * sr2lakrrK τ M
    have := sr2lakrr_K_ge τ M; omega
  · exact habu
  · rfl
  · rfl
  · rfl
  · exact fun _ => hname
  · exact fun _ => le_rfl
  · exact fun _ os hos ot hot apv hapv tpv htpv Jv => hmem os hos ot hot apv hapv tpv htpv Jv
  · exact h0.1
  · show sr2lagKeyL τ 0 0 (fun _ => 0) < τ.nKey
    exact sr2lakrr_key_lt τ (by positivity) (by positivity) _
  · exact h0.2
  · intro h; rw [hd] at h; exact absurd h Bool.false_ne_true

/-- **Dense records are OK.** -/
theorem sr2lakrr_ok_dense (hd : τ.dense = true) (i : ℕ) (hA : 0 < sr2lakrrA τ M)
    (hB : 0 < sr2lakrrB τ M) (habu : 1 ≤ sr2lakrrAbu τ M) :
    Sr2lagRecOK τ M (sr2lakrrRec τ M i) i := by
  have hAB : 0 < sr2lakrrA τ M * sr2lakrrB τ M := Nat.mul_pos hA hB
  have hadj : Sr2IfAdjRep (sr2lakrrSD τ M) [[0]] := by
    refine ⟨rfl, fun key x => ?_⟩
    have hk : key.val = 0 := by omega
    rw [hk]
    simp only [List.getD_cons_zero, List.mem_singleton, sr2lakrrSD, mem_filter, mem_univ,
      true_and]
    constructor
    · rintro rfl; exact ⟨⟨0, hAB⟩, rfl, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
  have hV := sr2ifOfPerm_valid (E := 1) [] (sr2lakrrSD τ M) (Equiv.refl _) hadj
    (fun key a => by
      refine (card_filter_le _ _).trans (card_le_one.mpr fun a ha b hb => ?_)
      simp only [sr2lakrrSD, mem_filter, mem_univ, true_and] at ha hb
      exact Fin.ext (ha.trans hb.symm))
  have hR : (sr2lakrrRec τ M i) = ⟨sr2ifOfPerm (sr2lakrrA τ M) (sr2lakrrB τ M) 1 1 []
      (Equiv.refl _) [[0]], sr2lakrrAbu τ M, 0, 0⟩ := by
    unfold sr2lakrrRec; rw [hd]; rfl
  rw [hR]
  refine
    { valid := hV
      A_pos := hA
      B_pos := hB
      abu_pos := habu
      E_pos := one_pos
      keyE := by simpa [sr2ifOfPerm] using habu
      dimA := rfl
      dimB := rfl
      dimC := rfl
      norb := fun h => by rw [hd] at h; exact absurd h (by simp)
      nkey := fun h => by rw [hd] at h; exact absurd h (by simp)
      inc := fun h => by rw [hd] at h; exact absurd h (by simp)
      y0_lt := hAB
      key0_lt := one_pos
      y0_mem := by simp [Sr2IncRec.names, sr2ifOfPerm]
      dense_inc := fun _ => ⟨hAB, one_pos, by simp [Sr2IncRec.names, sr2ifOfPerm]⟩ }

end Rec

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
# Affine per-tuple moments: the local-table selection property (`ModSr2LayAffineKindMomTupSel`)

**Remaining, in order:**
2. Fixed section per base tuple, at the digits. Write `(2^{-u})^{|CrF|} = Π_β Π_q (…)` (bridge,
   `sr2lkm_pow_sum`). Split the digits (`Equiv.piEquivPiSubtypeProd`, as in `sr2ltd_digit_mean`)
   into the donor frame digits `FFix lsD β`, `FFix lsD β + 1 + q` (disjoint from `E` and from the
   receiver's when `lsD ≠ lsR`; needs `lsD, lsR < labS`) and the rest. Per block use
   `sr2ltfd_perm_sum` (`nF_β ≤ nmax`, so `nF! ∣ sr2lagRad`) and `sr2ltfd_aff_sum`, then
   `sr2ltf_sep_le` with `L_q = sr2ltfRelE (gR q) (e q)`. When `lsD = lsR`, both frames coincide:
   `sr2ltf_conj_shift`, then `sr2lkt_blk_mean_le` per block, then the `E` mean (`E Δx` uniform for
   `Δx ≠ 0`, via `sr2ltd_digit_mean17`/`sr2ltk_PF_eq`/`sr2lkm_mat_mean_eq`) with `sr2lthk_sum_blocks`
   and `sr2lkt_G_unif_sum` gives `Π θJ`. When `Δx = 0` (and `lsD = lsR`), `σ_F = 0`
   (`sr2lkt_exch_zero`).
3. Omitted section: the same bridge for `sr2lagCrO` (`sr2lagSrcO`: keys `κR, κD`, visible offsets
   cancel to the shift `Sh_β(j, P_β w)`); then distinct keys ⇒ `sr2ltf_sep_le`, equal keys ⇒
   `sr2lkt_blk_mean_le` + `sr2lkt_pure/main_mean_le`.
4. Class tests: agreed with the hub (a17a341bebe4af5de), form (a):
   `Σ_{τb ∈ class} w(τb) · F(σ(τb, φ))` with `w` φ-free and `F(σ) = 2^{-⌊u'σ⌋}`. `cR·cJ` and the
   `2^σ` crossing values reduce to powers `2^{-σ}`, so `u' = u + 1`. Per-tuple means come from items
   2 and 3 (`2^{-⌊uσ⌋} ≤ 2·(2^{-u})^σ`). Piece D (ae653fd598cfb8251) needs the moment link (b) of
   `sr2lakoe_final`.

Pitfalls (new): `rw [← Equiv.sum_comp e]` hits the first `Σ` (LHS); use `conv_rhs`. `simp_rw` with
`d = d % n!`-type lemmas loops; use `Finset.sum_congr rfl fun d _ => congrArg f (h d)`. Types
`Fin (sr2ltkTab lay β).rho` vs `Fin (lay.ty β).rho` are defeq but break `rw` motives; state lemmas
with the `sr2ltkTab` form. `simp` on `SrAff17` equalities can hit max recursion; use `Prod.ext` +
`show` + `Units.inv_mul`/`Units.mul_inv`.
(Earlier pitfalls:) Geo files are edited concurrently; oleans can vanish mid-build. `ext` on an
`AddMonoidHom` out of a pi type: `AddMonoidHom.ext fun x => funext fun s => ?_`. Use `ZMod.card 17`
explicitly in `simp`.

## Overview

The omitted local map `Lt` of a block type is a **constant** (chosen by finite search), not
random. On the omitted section with **equal local keys** (receiver and donor use the same
frame), the site shift at common site `q` is `y_q = Σ_c Lt(q, J c) j_c + Σ_r Lt(q, pure r) p_r`
(`sr2lktSh τ j p`), with `j` the block's chunk of the mixed word `J(Δx, Δsp)` and `p = P_β w`
uniform (`w ≠ 0` the global pure argument). The frame's uniform slot order `π` and uniform
orientation units then give (per block) the factor

  `G(y) = (1/n!) Σ_π Π_q F(mask(π q), y_q)`,  `F(S, 0) = 1`,  `F(S, c ≠ 0) = (17 θJ(S) − 1)/16`

(`sr2lktG`, rational; `θJ` is the checker's joint numerator over the scale, `sr2lktThQ`).
`sr2lkt_blk_mean_le`: the real orientation/order mean of `2^{-u·(crossing count)}` is at most `G(y)`.
For a uniform `y`, `Σ_y G(y) = 17^n Π_q θJ(mask q)` (`sr2lkt_G_unif_sum`), the common-frame
score `O_o`; for a uniform random table and a nonzero local input the mean of `G` is the same
(`sr2lkt_G_mat_mean`).

**Selection property** (what the finite search for `Lt` must guarantee, per type and per
power `u` of the tests; `C` = the finite-search constant, e.g. the number of tests):
* `sr2lktSelPure C τ u`: `Σ_{p ≠ 0} G(Lt(0, p)) ≤ C · 17^ρ · Π_q θJ(oM_q, u)` (pure tuples);
* `sr2lktSelMain C τ u`: `Σ_{(j,p) ≠ 0} G(Lt(j, p)) ≤ C · 17^{ρ+nJ} · Π_q θJ(oM_q, u)` (main
  tuples, used after extending the tuple sum so that `j` is uniform);
* `sr2lktSelOrb c τ`: `Σ_{p ≠ 0} |Fix(Lt(0, p))| ≤ c · 2^{17 nO}` (the local fixed-fraction sum;
  this is the `hE_K` input, `ModSr2LayAffineKindMomTupK`).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

/-! ## Site factors -/

/-- Joint θ of a mask at power `u`: the checker's joint numerator over the scale. -/
def sr2lktThQ (S : ℕ) (u : ℚ) : ℚ :=
  ((srThetaNums 17 S (srMaskBits 17 S) true [srPowTable 17 (srFactorNum u)]).headD 0 : ℚ) /
    (srScale : ℚ)

/-- The nonzero-shift factor `(17 θJ − 1)/16`. -/
def sr2lktThP (S : ℕ) (u : ℚ) : ℚ := (17 * sr2lktThQ S u - 1) / 16

/-- Site factor: `1` at a zero shift, `(17 θJ − 1)/16` at a nonzero one. -/
def sr2lktF (S : ℕ) (u : ℚ) (c : ZMod 17) : ℚ := if c = 0 then 1 else sr2lktThP S u

/-- **Block factor** `G(y) = (1/n!) Σ_π Π_q F(msk (π q), y_q)`. -/
def sr2lktG {n : ℕ} (msk : Fin n → ℕ) (u : ℚ) (y : Fin n → ZMod 17) : ℚ :=
  (∑ π : Equiv.Perm (Fin n), ∏ q, sr2lktF (msk (π q)) u (y q)) / (n.factorial : ℚ)

theorem sr2lkt_ThQ_cast (S : ℕ) (u : ℚ) :
    ((sr2lktThQ S u : ℚ) : ℝ) =
      ((srThetaNums 17 S (srMaskBits 17 S) true [srPowTable 17 (srFactorNum u)]).headD 0 : ℝ) /
        (srScale : ℝ) := by
  unfold sr2lktThQ; push_cast; rfl

/-- `srSiteExch S S` at the zero shift is `0`. -/
theorem sr2lkt_exch_zero (S : ℕ) : srSiteExch S S (srShift17Aff 0) = 0 := by
  unfold srSiteExch
  rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
  rwa [srAff17Apply_shift, add_zero]

/-- The mean over all shifts is at most `θJ` and at least `1/17`. -/
theorem sr2lkt_shift_sum_le (S : ℕ) (hS : S < 2 ^ 17) {u : ℚ} (hu : 0 ≤ u) :
    ∑ b : ZMod 17, ((2 : ℝ) ^ (-(u : ℝ))) ^ (srSiteExch S S (srShift17Aff b)) ≤
      17 * ((sr2lktThQ S u : ℚ) : ℝ) := by
  have h := srThetaNums_17_joint_bound S S hS hu
  rw [sr2lkt_ThQ_cast]
  linarith

theorem sr2lkt_ThQ_ge (S : ℕ) (hS : S < 2 ^ 17) {u : ℚ} (hu : 0 ≤ u) :
    (1 : ℝ) ≤ 17 * ((sr2lktThQ S u : ℚ) : ℝ) := by
  refine le_trans ?_ (sr2lkt_shift_sum_le S hS hu)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod 17)), sr2lkt_exch_zero, pow_zero]
  have : 0 ≤ ∑ b ∈ (univ : Finset (ZMod 17)).erase 0,
      ((2 : ℝ) ^ (-(u : ℝ))) ^ (srSiteExch S S (srShift17Aff b)) :=
    Finset.sum_nonneg fun _ _ => by positivity
  linarith

theorem sr2lkt_F_nonneg (S : ℕ) (hS : S < 2 ^ 17) {u : ℚ} (hu : 0 ≤ u) (c : ZMod 17) :
    0 ≤ sr2lktF S u c := by
  unfold sr2lktF sr2lktThP
  split_ifs
  · norm_num
  · have h := sr2lkt_ThQ_ge S hS hu
    have h' : (1 : ℚ) ≤ 17 * sr2lktThQ S u := by exact_mod_cast h
    linarith

theorem sr2lkt_G_nonneg {n : ℕ} (msk : Fin n → ℕ) (hmsk : ∀ q, msk q < 2 ^ 17) {u : ℚ} (hu : 0 ≤ u)
    (y : Fin n → ZMod 17) : 0 ≤ sr2lktG msk u y := by
  unfold sr2lktG
  exact div_nonneg (Finset.sum_nonneg fun π _ => Finset.prod_nonneg fun q _ =>
    sr2lkt_F_nonneg _ (hmsk _) hu _) (Nat.cast_nonneg _)

/-- Units of `ZMod 17` applied to a nonzero `c` cover the nonzero residues once. -/
theorem sr2lkt_units_sum {c : ZMod 17} (hc : c ≠ 0) (f : ZMod 17 → ℝ) :
    ∑ a : (ZMod 17)ˣ, f (((a⁻¹ : (ZMod 17)ˣ) : ZMod 17) * c) = (∑ d, f d) - f 0 := by
  have h1 : ∑ a : (ZMod 17)ˣ, f (((a⁻¹ : (ZMod 17)ˣ) : ZMod 17) * c) =
      ∑ a : (ZMod 17)ˣ, f ((a : ZMod 17) * c) :=
    Equiv.sum_comp (Equiv.inv (ZMod 17)ˣ) (fun a => f ((a : ZMod 17) * c))
  have h2 : ∑ a : (ZMod 17)ˣ, f ((a : ZMod 17) * c) =
      ∑ x : {x : ZMod 17 // x ≠ 0}, f ((x : ZMod 17) * c) :=
    Fintype.sum_equiv unitsEquivNeZero _ _ fun a => rfl
  have h3 : ∑ x : {x : ZMod 17 // x ≠ 0}, f ((x : ZMod 17) * c) =
      ∑ x ∈ (univ : Finset (ZMod 17)).erase 0, f (x * c) := by
    exact (Finset.sum_subtype ((univ : Finset (ZMod 17)).erase 0) (p := fun x => x ≠ 0)
      (fun x => by simp) (fun x => f (x * c))).symm
  have h4 : ∑ x : ZMod 17, f (x * c) = ∑ d, f d :=
    Equiv.sum_comp (Equiv.mulRight₀ c hc) f
  rw [h1, h2, h3, ← h4, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod 17)), zero_mul]
  ring

/-- **One site, equal frames**: the orientation mean of `2^{-u|(S + a⁻¹c) \ S|}` is at most
`F(S, c)`. -/
theorem sr2lkt_site_mean_le (S : ℕ) (hS : S < 2 ^ 17) {u : ℚ} (hu : 0 ≤ u) (c : ZMod 17) :
    (∑ g : SrAff17, ((2 : ℝ) ^ (-(u : ℝ))) ^
        (srSiteExch S S (srShift17Aff (((g.1⁻¹ : (ZMod 17)ˣ) : ZMod 17) * c)))) / 272 ≤
      ((sr2lktF S u c : ℚ) : ℝ) := by
  set f : ZMod 17 → ℝ := fun d => ((2 : ℝ) ^ (-(u : ℝ))) ^ (srSiteExch S S (srShift17Aff d)) with hf
  have hsplit : ∑ g : SrAff17, f (((g.1⁻¹ : (ZMod 17)ˣ) : ZMod 17) * c) =
      17 * ∑ a : (ZMod 17)ˣ, f (((a⁻¹ : (ZMod 17)ˣ) : ZMod 17) * c) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card 17, nsmul_eq_mul]
    rw [Finset.mul_sum]; push_cast; rfl
  rw [hsplit]
  unfold sr2lktF
  by_cases hc : c = 0
  · subst hc
    simp only [mul_zero, hf, sr2lkt_exch_zero, pow_zero, Finset.sum_const, Finset.card_univ,
      if_true, ZMod.card_units 17, nsmul_eq_mul]
    norm_num
  · rw [if_neg hc, sr2lkt_units_sum hc]
    have h0 : f 0 = 1 := by simp only [hf, sr2lkt_exch_zero, pow_zero]
    have hs := sr2lkt_shift_sum_le S hS hu
    rw [h0]
    unfold sr2lktThP
    push_cast
    rw [← hf] at hs
    linarith

/-- **Block mean at a fixed shift vector `y` and slot order `π`**: uniform independent
orientations give at most `Π_q F(msk (π q), y_q)`. -/
theorem sr2lkt_orient_mean_le {n : ℕ} (msk : Fin n → ℕ) (hmsk : ∀ q, msk q < 2 ^ 17) {u : ℚ}
    (hu : 0 ≤ u) (π : Equiv.Perm (Fin n)) (y : Fin n → ZMod 17) :
    (∑ g : Fin n → SrAff17, ((2 : ℝ) ^ (-(u : ℝ))) ^ (∑ q, srSiteExch (msk (π q)) (msk (π q))
        (srShift17Aff ((((g q).1⁻¹ : (ZMod 17)ˣ) : ZMod 17) * y q)))) / (272 : ℝ) ^ n ≤
      ((∏ q, sr2lktF (msk (π q)) u (y q) : ℚ) : ℝ) := by
  simp_rw [sr2lkm_pow_sum]
  rw [← Fintype.prod_sum (fun q (g : SrAff17) => ((2 : ℝ) ^ (-(u : ℝ))) ^ srSiteExch (msk (π q))
    (msk (π q)) (srShift17Aff ((((g.1)⁻¹ : (ZMod 17)ˣ) : ZMod 17) * y q)))]
  rw [show (272 : ℝ) ^ n = ∏ _q : Fin n, (272 : ℝ) by rw [prod_const, card_univ, Fintype.card_fin],
    ← Finset.prod_div_distrib, Rat.cast_prod]
  exact Finset.prod_le_prod (fun q _ => div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (by norm_num)) fun q _ => sr2lkt_site_mean_le _ (hmsk _) hu _

/-- **Block mean at a fixed shift vector**: a uniform slot order and uniform orientations give
at most `G(y)`. -/
theorem sr2lkt_blk_mean_le {n : ℕ} (msk : Fin n → ℕ) (hmsk : ∀ q, msk q < 2 ^ 17) {u : ℚ}
    (hu : 0 ≤ u) (y : Fin n → ZMod 17) :
    (∑ π : Equiv.Perm (Fin n), ∑ g : Fin n → SrAff17, ((2 : ℝ) ^ (-(u : ℝ))) ^
        (∑ q, srSiteExch (msk (π q)) (msk (π q))
          (srShift17Aff ((((g q).1⁻¹ : (ZMod 17)ˣ) : ZMod 17) * y q)))) /
        ((n.factorial : ℝ) * (272 : ℝ) ^ n) ≤ ((sr2lktG msk u y : ℚ) : ℝ) := by
  have hfact : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [mul_comm, ← div_div, Finset.sum_div]
  unfold sr2lktG
  push_cast
  refine div_le_div_of_nonneg_right ?_ hfact.le
  refine Finset.sum_le_sum fun π _ => ?_
  have := sr2lkt_orient_mean_le msk hmsk hu π y
  push_cast at this
  exact this

/-! ## The uniform mean of `G` -/

theorem sr2lkt_F_sum (S : ℕ) (u : ℚ) : ∑ c : ZMod 17, sr2lktF S u c = 17 * sr2lktThQ S u := by
  unfold sr2lktF
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod 17)), if_pos rfl,
    Finset.sum_congr rfl fun c hc => if_neg (Finset.ne_of_mem_erase hc), sum_const,
    card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  unfold sr2lktThP
  norm_num
  ring

/-- **Uniform shifts**: `Σ_y G(y) = 17^n Π_q θJ(msk q)` (the common-frame score `O_o`). -/
theorem sr2lkt_G_unif_sum {n : ℕ} (msk : Fin n → ℕ) (u : ℚ) :
    ∑ y : Fin n → ZMod 17, sr2lktG msk u y = 17 ^ n * ∏ q, sr2lktThQ (msk q) u := by
  unfold sr2lktG
  rw [← Finset.sum_div, Finset.sum_comm]
  have hπ : ∀ π : Equiv.Perm (Fin n), ∑ y : Fin n → ZMod 17, ∏ q, sr2lktF (msk (π q)) u (y q) =
      17 ^ n * ∏ q, sr2lktThQ (msk q) u := by
    intro π
    rw [← Fintype.prod_sum (fun q (c : ZMod 17) => sr2lktF (msk (π q)) u c)]
    simp_rw [sr2lkt_F_sum]
    rw [Finset.prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      Equiv.prod_comp π (fun q => sr2lktThQ (msk q) u)]
  simp_rw [hπ]
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp

/-- **Uniform random table**: at a nonzero local input `w`, the mean of `G(M w)` over all
`n × d` tables `M` is `Π_q θJ(msk q)` (so the selection tests have means
`≤ 17^{dim} Π θJ`). -/
theorem sr2lkt_G_mat_mean {n d : ℕ} (msk : Fin n → ℕ) (u : ℚ) (w : Fin d → ZMod 17) (hw : w ≠ 0) :
    (∑ M : Fin n → Fin d → ZMod 17, ((sr2lktG msk u (srMat17Hom M w) : ℚ) : ℝ)) /
        (Fintype.card (Fin n → Fin d → ZMod 17) : ℝ) =
      ((∏ q, sr2lktThQ (msk q) u : ℚ) : ℝ) := by
  have h := sr2lkm_mat_mean_eq (m := n) w hw 0 (fun y => ((sr2lktG msk u y : ℚ) : ℝ))
  simp only [Pi.zero_apply, add_zero] at h
  rw [h, ← Rat.cast_sum, sr2lkt_G_unif_sum]
  push_cast
  field_simp

/-! ## Local tables -/

/-- **A local table datum**: omitted slot masks, local input widths `(ap, tp, nJ, rho)` and the
constant local linear table `Lt` (site × input coordinate). For a block type `τ` and its
table: `⟨τ.oM, τ.ap, τ.tp, τ.nJ, τ.rho, Lt⟩`. -/
structure Sr2lktTab where
  oM : List ℕ
  ap : ℕ
  tp : ℕ
  nJ : ℕ
  rho : ℕ
  Lt : ℕ → ℕ → ZMod 17

/-- Omitted slot count. -/
def Sr2lktTab.nO (τ : Sr2lktTab) : ℕ := τ.oM.length

/-- Omitted slot masks of a type as a `Fin`-indexed family. -/
def sr2lktMsk (τ : Sr2lktTab) : Fin τ.nO → ℕ := fun q => τ.oM.getD q.val 0

/-- **Local shift vector** of a type at local input `(j, p)` (`J` chunk, pure part). -/
def sr2lktSh (τ : Sr2lktTab) (j : Fin τ.nJ → ZMod 17) (p : Fin τ.rho → ZMod 17) :
    Fin τ.nO → ZMod 17 := fun q =>
  (∑ c : Fin τ.nJ, τ.Lt q.val (τ.ap + τ.tp + c.val) * j c) +
    ∑ r : Fin τ.rho, τ.Lt q.val (τ.ap + τ.tp + τ.nJ + r.val) * p r

/-- Fixed words of a shift vector (as a natural count). -/
def sr2lktFix {n : ℕ} (y : Fin n → ZMod 17) : ℕ :=
  (univ.filter fun w : SrSites17 n => (fun q => srShift17ActWord (y q) (w q)) = w).card

/-- **Selection, pure tuples** (`j = 0`). -/
def sr2lktSelPure (C : ℚ) (τ : Sr2lktTab) (u : ℚ) : Prop :=
  ∑ p ∈ (univ : Finset (Fin τ.rho → ZMod 17)).erase 0, sr2lktG (sr2lktMsk τ) u (sr2lktSh τ 0 p) ≤
    C * 17 ^ τ.rho * ∏ q, sr2lktThQ (sr2lktMsk τ q) u

/-- **Selection, main tuples** (all nonzero local inputs). -/
def sr2lktSelMain (C : ℚ) (τ : Sr2lktTab) (u : ℚ) : Prop :=
  ∑ w ∈ (univ : Finset ((Fin τ.nJ → ZMod 17) × (Fin τ.rho → ZMod 17))).erase 0,
      sr2lktG (sr2lktMsk τ) u (sr2lktSh τ w.1 w.2) ≤
    C * 17 ^ (τ.rho + τ.nJ) * ∏ q, sr2lktThQ (sr2lktMsk τ q) u

/-- **Selection, local orbits**: `Σ_{p ≠ 0} |Fix(Lt(0,p))| ≤ c · 2^{17 nO}`. -/
def sr2lktSelOrb (c : ℚ) (τ : Sr2lktTab) : Prop :=
  ∑ p ∈ (univ : Finset (Fin τ.rho → ZMod 17)).erase 0, (sr2lktFix (sr2lktSh τ 0 p) : ℚ) ≤
    c * 2 ^ (17 * τ.nO)

instance (C : ℚ) (τ : Sr2lktTab) (u : ℚ) : Decidable (sr2lktSelPure C τ u) := by
  unfold sr2lktSelPure; infer_instance
instance (C : ℚ) (τ : Sr2lktTab) (u : ℚ) : Decidable (sr2lktSelMain C τ u) := by
  unfold sr2lktSelMain; infer_instance
instance (c : ℚ) (τ : Sr2lktTab) : Decidable (sr2lktSelOrb c τ) := by
  unfold sr2lktSelOrb; infer_instance

/-- **Equal-key block, pure input**: under `sr2lktSelPure`, the mean of `G` over a uniform pure
input `p` (with `j = 0`) is at most `C Π θJ + 17^{-ρ}` (score `min(O_o, ρ)`). -/
theorem sr2lkt_pure_mean_le {C : ℚ} {τ : Sr2lktTab} {u : ℚ} (h : sr2lktSelPure C τ u) :
    (∑ p : Fin τ.rho → ZMod 17, sr2lktG (sr2lktMsk τ) u (sr2lktSh τ 0 p)) / 17 ^ τ.rho ≤
      C * ∏ q, sr2lktThQ (sr2lktMsk τ q) u + 1 / 17 ^ τ.rho := by
  have h0 : sr2lktG (sr2lktMsk τ) u (sr2lktSh τ 0 0) = 1 := by
    unfold sr2lktG sr2lktF sr2lktSh
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, if_true, prod_const_one,
      sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have : (τ.nO.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    field_simp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin τ.rho → ZMod 17)), h0]
  have hpos : (0 : ℚ) < 17 ^ τ.rho := by positivity
  rw [div_le_iff₀ hpos]
  unfold sr2lktSelPure at h
  have : (C * ∏ q, sr2lktThQ (sr2lktMsk τ q) u + 1 / 17 ^ τ.rho) * 17 ^ τ.rho =
      C * 17 ^ τ.rho * ∏ q, sr2lktThQ (sr2lktMsk τ q) u + 1 := by
    field_simp
  rw [this]
  linarith

/-- **Equal-key block, all local inputs** (after extension, `j` uniform): under
`sr2lktSelMain`, the mean of `G` over uniform `(j, p)` is at most `C Π θJ + 17^{-(ρ + nJ)}`
(score `min(O_o, ρ + x_f)`). -/
theorem sr2lkt_main_mean_le {C : ℚ} {τ : Sr2lktTab} {u : ℚ} (h : sr2lktSelMain C τ u) :
    (∑ w : (Fin τ.nJ → ZMod 17) × (Fin τ.rho → ZMod 17), sr2lktG (sr2lktMsk τ) u (sr2lktSh τ w.1 w.2)) /
        17 ^ (τ.rho + τ.nJ) ≤
      C * ∏ q, sr2lktThQ (sr2lktMsk τ q) u + 1 / 17 ^ (τ.rho + τ.nJ) := by
  have h0 : sr2lktG (sr2lktMsk τ) u (sr2lktSh τ (0 : (Fin τ.nJ → ZMod 17) × (Fin τ.rho → ZMod 17)).1
      (0 : (Fin τ.nJ → ZMod 17) × (Fin τ.rho → ZMod 17)).2) = 1 := by
    unfold sr2lktG sr2lktF sr2lktSh
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      add_zero, if_true, prod_const_one, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    have : (τ.nO.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    field_simp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : (Fin τ.nJ → ZMod 17) × (Fin τ.rho → ZMod 17))),
    h0]
  have hpos : (0 : ℚ) < 17 ^ (τ.rho + τ.nJ) := by positivity
  rw [div_le_iff₀ hpos]
  unfold sr2lktSelMain at h
  have : (C * ∏ q, sr2lktThQ (sr2lktMsk τ q) u + 1 / 17 ^ (τ.rho + τ.nJ)) * 17 ^ (τ.rho + τ.nJ) =
      C * 17 ^ (τ.rho + τ.nJ) * ∏ q, sr2lktThQ (sr2lktMsk τ q) u + 1 := by
    field_simp
  rw [this]
  linarith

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
# W16(a) affine kind, piece C: the constant local linear tables (`ModSr2LayAffineKindRecipeLt`)

Prefix `sr2lakrl`.

* `sr2lktSelPure C τ u` and `sr2lktSelMain C τ u` for every power `u ∈ us`,
* `sr2lktSelOrb c τ` (the local fixed-fraction sum),

with `C = |I| = 2|us| + 1` and `c = |I| (17^ρ − 1) φ^{nO}` (`φ = (1 + 16·2^{-16})/17`).

* `sr2lakrl_sh`: the local shift of the table is `M (j ++ p)`.
* `sr2lakrl_exists`: some matrix passes (finite search `sr2lsf_exists_tests_le` with the
  matrix means `sr2lkt_G_mat_mean`, `sr2lkm_mat_fix_mean_eq`).
* `sr2lakrlLt oM ap tp nJ rho us`: the chosen table; `sr2lakrl_ok`: it passes all tests.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Tables from matrices -/

/-- The table of a matrix on the `J` and pure columns. -/
def sr2lakrlLtM (ap tp nJ rho nO : ℕ) (M : Fin nO → Fin (nJ + rho) → ZMod 17) :
    ℕ → ℕ → ZMod 17 := fun q c =>
  if hq : q < nO then
    if h1 : ap + tp ≤ c then
      if h2 : c - (ap + tp) < nJ + rho then M ⟨q, hq⟩ ⟨c - (ap + tp), h2⟩ else 0
    else 0
  else 0

/-- The table datum of a matrix. -/
def sr2lakrlTab (oM : List ℕ) (ap tp nJ rho : ℕ) (M : Fin oM.length → Fin (nJ + rho) → ZMod 17) :
    Sr2lktTab :=
  ⟨oM, ap, tp, nJ, rho, sr2lakrlLtM ap tp nJ rho oM.length M⟩

theorem sr2lakrl_lt_at {ap tp nJ rho nO : ℕ} (M : Fin nO → Fin (nJ + rho) → ZMod 17) (q : Fin nO)
    (i : Fin (nJ + rho)) : sr2lakrlLtM ap tp nJ rho nO M q.val (ap + tp + i.val) = M q i := by
  unfold sr2lakrlLtM
  have h2 : ap + tp + i.val - (ap + tp) < nJ + rho := by omega
  rw [dif_pos q.isLt, dif_pos (by omega), dif_pos h2]
  congr 1
  exact Fin.ext (by simp)

/-- **The local shift of a matrix table** is `M (j ++ p)`. -/
theorem sr2lakrl_sh (oM : List ℕ) (ap tp nJ rho : ℕ)
    (M : Fin oM.length → Fin (nJ + rho) → ZMod 17) (j : Fin nJ → ZMod 17)
    (p : Fin rho → ZMod 17) :
    sr2lktSh (sr2lakrlTab oM ap tp nJ rho M) j p = srMat17Hom M (Fin.append j p) := by
  funext q
  simp only [srMat17Hom_apply]
  rw [Fin.sum_univ_add]
  simp only [sr2lktSh, sr2lakrlTab, Fin.append_left, Fin.append_right]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    have := sr2lakrl_lt_at (ap := ap) (tp := tp) M q (Fin.castAdd rho c)
    simp only [Fin.coe_castAdd] at this
    rw [this]
  · refine Finset.sum_congr rfl fun r _ => ?_
    have := sr2lakrl_lt_at (ap := ap) (tp := tp) M q (Fin.natAdd nJ r)
    simp only [Fin.coe_natAdd, ← add_assoc] at this
    rw [this]

theorem sr2lakrl_append_ne {nJ rho : ℕ} {j : Fin nJ → ZMod 17} {p : Fin rho → ZMod 17}
    (h : (j, p) ≠ 0) : Fin.append j p ≠ 0 := by
  intro h0
  apply h
  have hj : j = 0 := by
    funext c
    have := congrFun h0 (Fin.castAdd rho c)
    simpa [Fin.append_left] using this
  have hp : p = 0 := by
    funext r
    have := congrFun h0 (Fin.natAdd nJ r)
    simpa [Fin.append_right] using this
  rw [hj, hp]; rfl

/-! ## 2. The selection predicate and the search -/

/-- `φ = (1 + 16·2^{-16})/17` as a rational. -/
def sr2lakrlPhi : ℚ := (1 + 16 / 65536) / 17

theorem sr2lakrlPhi_cast : ((sr2lakrlPhi : ℚ) : ℝ) = sr2lkmPhi := by
  unfold sr2lakrlPhi sr2lkmPhi; push_cast; norm_num

/-- Number of tests. -/
def sr2lakrlNI (us : List ℚ) : ℕ := 2 * us.length + 1

/-- The orbit allowance `c = |I| (17^ρ − 1) φ^{nO}`. -/
def sr2lakrlC (us : List ℚ) (rho nO : ℕ) : ℚ :=
  (sr2lakrlNI us : ℚ) * ((17 : ℚ) ^ rho - 1) * sr2lakrlPhi ^ nO

/-- **The selection tests** of a table datum. -/
def sr2lakrlOK (us : List ℚ) (τ : Sr2lktTab) : Prop :=
  (∀ u ∈ us, sr2lktSelPure (sr2lakrlNI us) τ u ∧ sr2lktSelMain (sr2lakrlNI us) τ u) ∧
    sr2lktSelOrb (sr2lakrlC us τ.rho τ.nO) τ

instance (us : List ℚ) (τ : Sr2lktTab) : Decidable (sr2lakrlOK us τ) := by
  unfold sr2lakrlOK; infer_instance

/-- Index `d < 17^{nO k}` read as a matrix (base-17 digits, `finFunctionFinEquiv`). -/
def sr2lakrlDec (nO k : ℕ) (d : Fin (17 ^ (nO * k))) : Fin nO → Fin k → ZMod 17 :=
  fun q c => (show ZMod 17 from (finFunctionFinEquiv.symm d) (finProdFinEquiv (q, c)))

theorem sr2lakrlDec_surj (nO k : ℕ) (M : Fin nO → Fin k → ZMod 17) :
    ∃ d, sr2lakrlDec nO k d = M := by
  refine ⟨finFunctionFinEquiv (fun i => (show Fin 17 from
    M (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)), ?_⟩
  funext q c
  unfold sr2lakrlDec
  rw [Equiv.symm_apply_apply]
  simp only [Equiv.symm_apply_apply]

/-- The first passing index. -/
def sr2lakrlIdx (oM : List ℕ) (ap tp nJ rho : ℕ) (us : List ℚ) :
    Option (Fin (17 ^ (oM.length * (nJ + rho)))) :=
  (List.finRange _).find? fun d =>
    decide (sr2lakrlOK us (sr2lakrlTab oM ap tp nJ rho (sr2lakrlDec _ _ d)))

/-- **The chosen local table** of a base type. -/
def sr2lakrlLt (oM : List ℕ) (ap tp nJ rho : ℕ) (us : List ℚ) : ℕ → ℕ → ZMod 17 :=
  match sr2lakrlIdx oM ap tp nJ rho us with
  | some d => sr2lakrlLtM ap tp nJ rho oM.length (sr2lakrlDec _ _ d)
  | none => fun _ _ => 0

/-! ## 3. Existence -/

section Exists

variable (oM : List ℕ) (ap tp nJ rho : ℕ) (us : List ℚ)

/-- Test index: `none` = orbit test, `some (false, i)` = pure test at `us[i]`,
`some (true, i)` = main test at `us[i]`. -/
abbrev Sr2lakrlI (us : List ℚ) := Option (Bool × Fin us.length)

theorem sr2lakrl_card_I : Fintype.card (Sr2lakrlI us) = sr2lakrlNI us := by
  simp [Sr2lakrlI, sr2lakrlNI, Fintype.card_option, Fintype.card_prod, Fintype.card_bool]

/-- The real test values of a matrix. -/
noncomputable def sr2lakrlF : Sr2lakrlI us → (Fin oM.length → Fin (nJ + rho) → ZMod 17) → ℝ
  | none, M => ∑ p ∈ (univ : Finset (Fin rho → ZMod 17)).erase 0,
      ((sr2lktFix (srMat17Hom M (Fin.append (0 : Fin nJ → ZMod 17) p)) : ℕ) : ℝ)
  | some (false, i), M => ∑ p ∈ (univ : Finset (Fin rho → ZMod 17)).erase 0,
      ((sr2lktG (fun q : Fin oM.length => oM.getD q.val 0) (us.get i)
        (srMat17Hom M (Fin.append (0 : Fin nJ → ZMod 17) p)) : ℚ) : ℝ)
  | some (true, i), M => ∑ w ∈ (univ : Finset ((Fin nJ → ZMod 17) × (Fin rho → ZMod 17))).erase 0,
      ((sr2lktG (fun q : Fin oM.length => oM.getD q.val 0) (us.get i)
        (srMat17Hom M (Fin.append w.1 w.2)) : ℚ) : ℝ)

end Exists

section Means

variable (oM : List ℕ) (nJ rho : ℕ)

/-- The matrix space. -/
abbrev Sr2lakrlMat (oM : List ℕ) (nJ rho : ℕ) := Fin oM.length → Fin (nJ + rho) → ZMod 17

theorem sr2lakrl_erase_card (k : ℕ) :
    (((univ : Finset (Fin k → ZMod 17)).erase 0).card : ℝ) = (17 : ℝ) ^ k - 1 := by
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have : 1 ≤ 17 ^ k := Nat.one_le_pow _ _ (by norm_num)
  push_cast [this]; ring

theorem sr2lakrl_erase_card2 :
    (((univ : Finset ((Fin nJ → ZMod 17) × (Fin rho → ZMod 17))).erase 0).card : ℝ) =
      (17 : ℝ) ^ (nJ + rho) - 1 := by
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
  have : 1 ≤ 17 ^ nJ * 17 ^ rho := Nat.one_le_iff_ne_zero.mpr (by positivity)
  push_cast [this]; ring

/-- Mean of `G` at a fixed nonzero argument, summed over all matrices. -/
theorem sr2lakrl_G_sum (u : ℚ) (x : Fin (nJ + rho) → ZMod 17) (hx : x ≠ 0) :
    ∑ M : Sr2lakrlMat oM nJ rho,
        ((sr2lktG (fun q : Fin oM.length => oM.getD q.val 0) u (srMat17Hom M x) : ℚ) : ℝ) =
      (Fintype.card (Sr2lakrlMat oM nJ rho) : ℝ) *
        ((∏ q : Fin oM.length, sr2lktThQ (oM.getD q.val 0) u : ℚ) : ℝ) := by
  have h := sr2lkt_G_mat_mean (fun q : Fin oM.length => oM.getD q.val 0) u x hx
  have hc : (0 : ℝ) < Fintype.card (Sr2lakrlMat oM nJ rho) := by
    exact_mod_cast Fintype.card_pos
  rw [div_eq_iff hc.ne'] at h
  rw [h]; ring

/-- Mean of the fixed count at a fixed nonzero argument, summed over all matrices. -/
theorem sr2lakrl_fix_sum (x : Fin (nJ + rho) → ZMod 17) (hx : x ≠ 0) :
    ∑ M : Sr2lakrlMat oM nJ rho, ((sr2lktFix (srMat17Hom M x) : ℕ) : ℝ) =
      (Fintype.card (Sr2lakrlMat oM nJ rho) : ℝ) * (2 : ℝ) ^ (17 * oM.length) *
        sr2lkmPhi ^ oM.length := by
  have h := sr2lkm_mat_fix_mean_eq (m := oM.length) x hx
  have hc : (0 : ℝ) < Fintype.card (Sr2lakrlMat oM nJ rho) := by
    exact_mod_cast Fintype.card_pos
  have h2 : (0 : ℝ) < ((2 ^ (17 * oM.length) : ℕ) : ℝ) := by positivity
  rw [div_eq_iff h2.ne', div_eq_iff hc.ne'] at h
  have e : ∑ M : Sr2lakrlMat oM nJ rho, ((sr2lktFix (srMat17Hom M x) : ℕ) : ℝ) =
      ∑ M : Fin oM.length → Fin (nJ + rho) → ZMod 17,
        ((univ.filter fun w : SrSites17 oM.length =>
          (fun s => srShift17ActWord (srMat17Hom M x s) (w s)) = w).card : ℝ) := rfl
  rw [e, h]; push_cast; ring

end Means

section Search

variable (oM : List ℕ) (ap tp nJ rho : ℕ) (us : List ℚ)

/-- The test bounds (means per matrix). -/
noncomputable def sr2lakrlB : Sr2lakrlI us → ℝ
  | none => ((17 : ℝ) ^ rho - 1) * (2 : ℝ) ^ (17 * oM.length) * sr2lkmPhi ^ oM.length
  | some (false, i) => ((17 : ℝ) ^ rho - 1) *
      ((∏ q : Fin oM.length, sr2lktThQ (oM.getD q.val 0) (us.get i) : ℚ) : ℝ)
  | some (true, i) => ((17 : ℝ) ^ (nJ + rho) - 1) *
      ((∏ q : Fin oM.length, sr2lktThQ (oM.getD q.val 0) (us.get i) : ℚ) : ℝ)

theorem sr2lakrl_F_sum (i : Sr2lakrlI us) :
    ∑ M : Sr2lakrlMat oM nJ rho, sr2lakrlF oM nJ rho us i M =
      (Fintype.card (Sr2lakrlMat oM nJ rho) : ℝ) * sr2lakrlB oM nJ rho us i := by
  rcases i with _ | ⟨_ | _, i⟩
  · simp only [sr2lakrlF, sr2lakrlB]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun p hp => sr2lakrl_fix_sum oM nJ rho _
      (sr2lakrl_append_ne (j := 0) (by
        intro h; exact (Finset.ne_of_mem_erase hp) (congrArg Prod.snd h)))]
    rw [sum_const, nsmul_eq_mul, sr2lakrl_erase_card]; ring
  · simp only [sr2lakrlF, sr2lakrlB]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun p hp => sr2lakrl_G_sum oM nJ rho _ _
      (sr2lakrl_append_ne (j := 0) (by
        intro h; exact (Finset.ne_of_mem_erase hp) (congrArg Prod.snd h)))]
    rw [sum_const, nsmul_eq_mul, sr2lakrl_erase_card]; ring
  · simp only [sr2lakrlF, sr2lakrlB]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun w hw => sr2lakrl_G_sum oM nJ rho _ _
      (sr2lakrl_append_ne (Finset.ne_of_mem_erase hw))]
    rw [sum_const, nsmul_eq_mul, sr2lakrl_erase_card2]; ring

variable {oM us}

theorem sr2lakrl_F_nonneg (hmsk : ∀ m ∈ oM, m < 2 ^ 17) (hu : ∀ u ∈ us, 0 ≤ u)
    (i : Sr2lakrlI us) (M : Sr2lakrlMat oM nJ rho) : 0 ≤ sr2lakrlF oM nJ rho us i M := by
  have hm : ∀ q : Fin oM.length, oM.getD q.val 0 < 2 ^ 17 := fun q => by
    rw [List.getD_eq_getElem _ _ q.isLt]; exact hmsk _ (List.getElem_mem _)
  rcases i with _ | ⟨_ | _, i⟩
  · exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  · exact Finset.sum_nonneg fun _ _ => by
      exact_mod_cast sr2lkt_G_nonneg _ hm (hu _ (List.get_mem _ _)) _
  · exact Finset.sum_nonneg fun _ _ => by
      exact_mod_cast sr2lkt_G_nonneg _ hm (hu _ (List.get_mem _ _)) _

/-- **Finite search**: some matrix has every test at most `|I|` times its mean. -/
theorem sr2lakrl_exists_F (hmsk : ∀ m ∈ oM, m < 2 ^ 17) (hu : ∀ u ∈ us, 0 ≤ u) :
    ∃ M : Sr2lakrlMat oM nJ rho, ∀ i : Sr2lakrlI us,
      sr2lakrlF oM nJ rho us i M ≤ (sr2lakrlNI us : ℝ) * sr2lakrlB oM nJ rho us i := by
  obtain ⟨M, -, hM⟩ := sr2lsf_exists_tests_le (univ : Finset (Sr2lakrlMat oM nJ rho))
    univ_nonempty (univ : Finset (Sr2lakrlI us)) (sr2lakrlF oM nJ rho us)
    (fun i _ M _ => sr2lakrl_F_nonneg nJ rho hmsk hu i M)
  refine ⟨M, fun i => ?_⟩
  have h := hM i (mem_univ _)
  rw [sr2lakrl_F_sum, card_univ, card_univ, sr2lakrl_card_I] at h
  have hc : (0 : ℝ) < Fintype.card (Sr2lakrlMat oM nJ rho) := by
    exact_mod_cast Fintype.card_pos
  nlinarith

end Search

section OK

variable {oM : List ℕ} {ap tp nJ rho : ℕ} {us : List ℚ}

theorem sr2lakrl_tab_ok (hmsk : ∀ m ∈ oM, m < 2 ^ 17) (hu : ∀ u ∈ us, 0 ≤ u)
    {M : Sr2lakrlMat oM nJ rho}
    (hM : ∀ i : Sr2lakrlI us, sr2lakrlF oM nJ rho us i M ≤ (sr2lakrlNI us : ℝ) * sr2lakrlB oM nJ rho us i) :
    sr2lakrlOK us (sr2lakrlTab oM ap tp nJ rho M) := by
  have hm : ∀ q : Fin oM.length, oM.getD q.val 0 < 2 ^ 17 := fun q => by
    rw [List.getD_eq_getElem _ _ q.isLt]; exact hmsk _ (List.getElem_mem _)
  have hNI : (0 : ℝ) ≤ sr2lakrlNI us := Nat.cast_nonneg _
  have hThQ : ∀ u ∈ us, (0 : ℝ) ≤ ((∏ q : Fin oM.length, sr2lktThQ (oM.getD q.val 0) u : ℚ) : ℝ) := by
    intro u hu'
    push_cast
    refine Finset.prod_nonneg fun q _ => ?_
    have := sr2lkt_ThQ_ge _ (hm q) (hu u hu')
    linarith
  refine ⟨fun u hu' => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hu'
    constructor
    · have h := hM (some (false, i))
      unfold sr2lakrlF sr2lakrlB at h
      unfold sr2lktSelPure
      have e : ∀ p : Fin (sr2lakrlTab oM ap tp nJ rho M).rho → ZMod 17,
          sr2lktSh (sr2lakrlTab oM ap tp nJ rho M)
            (0 : Fin (sr2lakrlTab oM ap tp nJ rho M).nJ → ZMod 17) p =
          srMat17Hom M (Fin.append (0 : Fin nJ → ZMod 17) p) := fun p => sr2lakrl_sh _ _ _ _ _ _ _ _
      simp only [e]
      have h17 : ((17 : ℝ) ^ rho - 1) ≤ (17 : ℝ) ^ rho := by linarith
      have key : ((∑ p ∈ (univ : Finset (Fin rho → ZMod 17)).erase 0,
          sr2lktG (sr2lktMsk (sr2lakrlTab oM ap tp nJ rho M)) (us.get i)
            (srMat17Hom M (Fin.append 0 p)) : ℚ) : ℝ) ≤
          (((sr2lakrlNI us : ℚ) * 17 ^ rho *
            ∏ q : Fin oM.length, sr2lktThQ (oM.getD q.val 0) (us.get i) : ℚ) : ℝ) := by
        push_cast at h ⊢
        refine h.trans ?_
        have := hThQ _ hu'; push_cast at this
        calc (sr2lakrlNI us : ℝ) * (((17 : ℝ) ^ rho - 1) *
              ∏ q : Fin oM.length, (sr2lktThQ (oM.getD q.val 0) (us.get i) : ℝ))
            ≤ (sr2lakrlNI us : ℝ) * ((17 : ℝ) ^ rho *
              ∏ q : Fin oM.length, (sr2lktThQ (oM.getD q.val 0) (us.get i) : ℝ)) := by
              gcongr
          _ = _ := by ring
      exact_mod_cast key
    · have h := hM (some (true, i))
      unfold sr2lakrlF sr2lakrlB at h
      unfold sr2lktSelMain
      have e : ∀ w : (Fin (sr2lakrlTab oM ap tp nJ rho M).nJ → ZMod 17) ×
            (Fin (sr2lakrlTab oM ap tp nJ rho M).rho → ZMod 17),
          sr2lktSh (sr2lakrlTab oM ap tp nJ rho M) w.1 w.2 = srMat17Hom M (Fin.append w.1 w.2) :=
        fun w => sr2lakrl_sh _ _ _ _ _ _ _ _
      simp only [e]
      have key : ((∑ w ∈ (univ : Finset ((Fin nJ → ZMod 17) × (Fin rho → ZMod 17))).erase 0,
          sr2lktG (sr2lktMsk (sr2lakrlTab oM ap tp nJ rho M)) (us.get i)
            (srMat17Hom M (Fin.append w.1 w.2)) : ℚ) : ℝ) ≤
          (((sr2lakrlNI us : ℚ) * 17 ^ (rho + nJ) *
            ∏ q : Fin oM.length, sr2lktThQ (oM.getD q.val 0) (us.get i) : ℚ) : ℝ) := by
        push_cast at h ⊢
        refine h.trans ?_
        have := hThQ _ hu'; push_cast at this
        rw [add_comm rho nJ]
        calc (sr2lakrlNI us : ℝ) * (((17 : ℝ) ^ (nJ + rho) - 1) *
              ∏ q : Fin oM.length, (sr2lktThQ (oM.getD q.val 0) (us.get i) : ℝ))
            ≤ (sr2lakrlNI us : ℝ) * ((17 : ℝ) ^ (nJ + rho) *
              ∏ q : Fin oM.length, (sr2lktThQ (oM.getD q.val 0) (us.get i) : ℝ)) := by
              gcongr; linarith
          _ = _ := by ring
      exact_mod_cast key
  · have h := hM none
    unfold sr2lakrlF sr2lakrlB at h
    unfold sr2lktSelOrb
    have e : ∀ p : Fin (sr2lakrlTab oM ap tp nJ rho M).rho → ZMod 17,
        sr2lktSh (sr2lakrlTab oM ap tp nJ rho M)
          (0 : Fin (sr2lakrlTab oM ap tp nJ rho M).nJ → ZMod 17) p =
        srMat17Hom M (Fin.append (0 : Fin nJ → ZMod 17) p) := fun p => sr2lakrl_sh _ _ _ _ _ _ _ _
    simp only [e]
    have key : ((∑ p ∈ (univ : Finset (Fin rho → ZMod 17)).erase 0,
        (sr2lktFix (srMat17Hom M (Fin.append 0 p)) : ℚ) : ℚ) : ℝ) ≤
        ((sr2lakrlC us rho oM.length * 2 ^ (17 * oM.length) : ℚ) : ℝ) := by
      push_cast at h ⊢
      refine h.trans (le_of_eq ?_)
      unfold sr2lakrlC
      push_cast
      rw [sr2lakrlPhi_cast]
      ring
    exact_mod_cast key

/-- **The chosen local table passes all selection tests.** -/
theorem sr2lakrl_ok (hmsk : ∀ m ∈ oM, m < 2 ^ 17) (hu : ∀ u ∈ us, 0 ≤ u) :
    sr2lakrlOK us ⟨oM, ap, tp, nJ, rho, sr2lakrlLt oM ap tp nJ rho us⟩ := by
  unfold sr2lakrlLt
  cases hI : sr2lakrlIdx oM ap tp nJ rho us with
  | some d =>
    have := List.find?_some hI
    exact of_decide_eq_true this
  | none =>
    exfalso
    obtain ⟨M, hM⟩ := sr2lakrl_exists_F nJ rho hmsk hu
    obtain ⟨d, rfl⟩ := sr2lakrlDec_surj _ _ M
    have h := List.find?_eq_none.mp hI d (List.mem_finRange d)
    simp only [decide_eq_true_eq] at h
    exact h (sr2lakrl_tab_ok hmsk hu hM)

end OK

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
# W16(a) affine kind, piece C: exact dimensions of the affine templates
(`ModSr2LayAffineKindSizeTpl`)

Prefix `sr2lakst`. Base type `j` of an affine spec has the template
`sr2lakstTy L n j = sr2laTy L (sr2lakMult L n) j` (block length `b′ = sr2lakBp L n`, base
`M = sr2lakM L`, exact copy count `mult_j · M = b′ C_j`). A menu factor is a scaled template
`sr2itScale k (sr2lakstTy L n j)` (`k` copies of a block of base type `j`).

* `sr2lakst_exact`: the template has exact floors at `M`.
* `sr2lakstEx L n j : ShareDims` holds the **per-block exponents** (`Nat.log 2` of the template
  block dimensions times `mult_j`), and `sr2lakst_scale_dims`: `k` copies have dimensions
  `2^{k · e}` componentwise.
* `sr2lakst_ex_rates`: `e = b′ · E(blk j)` with the per-unit exponents `sr2lakstE`
  (`BC, AB, AC, ACU, ABU, CU`): sparse `(c, u − m_U, l − r, r − d_U, m_U, d_U)`, dense
  `(c, u, l, 0, 0, 0)` (product record `sr2laProd`, gate `sr2laGate`).
* `sr2lakst_mix_dims`: an entry made of scaled templates `fs = [(j_i, k_i)]` has dimensions
  `2^{Σ_i k_i e(j_i)}` componentwise.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Templates and exactness -/

/-- The template of base type `j`. -/
abbrev sr2lakstTy (L : Sr2LaySpec) (n : ℕ) (j : Fin L.nb) : IncFactor :=
  sr2laTy L (sr2lakMult L n) j

theorem sr2lakst_rates_scale (k : ℕ) (f : IncFactor) :
    sr2ibFactorRates (sr2itScale k f) = sr2ibFactorRates f := by
  cases f <;> rfl

theorem sr2lakst_dims1_scale (k M : ℕ) (f : IncFactor) :
    (sr2itScale k f).dims1 M = f.dims1 M := by
  cases f <;> rfl

theorem sr2lakst_mult_scale (k : ℕ) (f : IncFactor) :
    (sr2itScale k f).mult = k * f.mult := by
  cases f <;> rfl

/-- The rates of an admissible factor are nonnegative. -/
theorem sr2lakst_rates_nonneg {f : IncFactor} (hf : sr2FactorOK f) :
    ∀ q ∈ sr2ibFactorRates f, 0 ≤ q := by
  cases f with
  | sparse a k => exact sr2ibRates_nonneg hf.1
  | dense l w c k =>
    obtain ⟨hl, hw, hc⟩ := hf
    intro q hq
    simp only [sr2ibFactorRates, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> linarith

/-- **Exact floors** of an affine template at the base `M`. -/
theorem sr2lakst_exact {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) (j : Fin L.nb) :
    Sr2ibFactorExact (sr2lakstTy L n j) (sr2lakM L) := by
  intro q hq
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hok : sr2FactorOK (sr2lakstTy L n j) := by
    show sr2FactorOK (sr2laTyOf (L.blk j) (sr2lakMult L n j))
    unfold sr2laTyOf; rw [hr]
    exact sr2la_factorOK hL hr _
  apply sr2ib_mul_nat (sr2lakst_rates_nonneg hok q hq)
  apply sr2ibDen_dvd
  refine List.mem_flatMap.mpr ⟨sr2laTyOf (L.blk j) 1, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  · have e : sr2lakstTy L n j = sr2itScale (sr2lakMult L n j) (sr2laTyOf (L.blk j) 1) :=
      sr2lakTyOf_eq_scale _ _
    rw [e, sr2lakst_rates_scale] at hq
    exact hq

/-! ## 2. Per-block exponents -/

/-- **Per-block exponents** of base type `j`: `log₂` of the template's block dimensions times
the copy count `mult_j`. -/
def sr2lakstEx (L : Sr2LaySpec) (n : ℕ) (j : Fin L.nb) : ShareDims :=
  let f := sr2lakstTy L n j
  let d := f.dims1 (sr2lakM L)
  ⟨Nat.log 2 d.BC * f.mult, Nat.log 2 d.AB * f.mult, Nat.log 2 d.AC * f.mult,
    Nat.log 2 d.ACU * f.mult, Nat.log 2 d.ABU * f.mult, Nat.log 2 d.CU * f.mult⟩

/-- Every field of a factor block is a power of two. -/
theorem sr2lakst_dims1_pow (M : ℕ) (f : IncFactor) :
    let d := f.dims1 M
    d.BC = 2 ^ Nat.log 2 d.BC ∧ d.AB = 2 ^ Nat.log 2 d.AB ∧ d.AC = 2 ^ Nat.log 2 d.AC ∧
      d.ACU = 2 ^ Nat.log 2 d.ACU ∧ d.ABU = 2 ^ Nat.log 2 d.ABU ∧ d.CU = 2 ^ Nat.log 2 d.CU := by
  have hl : ∀ e : ℕ, (2 : ℕ) ^ e = 2 ^ Nat.log 2 (2 ^ e) := fun e => by
    rw [Nat.log_pow (by norm_num)]
  cases f with
  | sparse a k =>
    simp only [IncFactor.dims1, ShareDims.ofAxes]
    exact ⟨hl _, hl _, hl _, hl _, hl _, hl _⟩
  | dense l w c k =>
    simp only [IncFactor.dims1]
    exact ⟨hl _, hl _, hl _, by simp, by simp, by simp⟩

/-- **`k` copies** of base type `j` have dimensions `2^{k e}`. -/
theorem sr2lakst_scale_dims (L : Sr2LaySpec) (n k : ℕ) (j : Fin L.nb) :
    incDimsPow ((sr2itScale k (sr2lakstTy L n j)).dims1 (sr2lakM L))
        (sr2itScale k (sr2lakstTy L n j)).mult =
      ⟨2 ^ (k * (sr2lakstEx L n j).BC), 2 ^ (k * (sr2lakstEx L n j).AB),
        2 ^ (k * (sr2lakstEx L n j).AC), 2 ^ (k * (sr2lakstEx L n j).ACU),
        2 ^ (k * (sr2lakstEx L n j).ABU), 2 ^ (k * (sr2lakstEx L n j).CU)⟩ := by
  rw [sr2lakst_dims1_scale, sr2lakst_mult_scale]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sr2lakst_dims1_pow (sr2lakM L) (sr2lakstTy L n j)
  simp only [incDimsPow, sr2lakstEx]
  rw [h1, h2, h3, h4, h5, h6]
  simp only [Nat.log_pow (show 1 < 2 by norm_num), ← pow_mul]
  simp only [ShareDims.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring_nf

/-! ## 3. The exponents as rates -/

/-- **Per-unit exponents** `(BC, AB, AC, ACU, ABU, CU)` of an affine block. -/
def sr2lakstE (b : Sr2Block) : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ :=
  match b.lrec with
  | .affine a pw =>
    if (sr2laProd b.s b.w b.d a pw).isDense then
      ((sr2laProd b.s b.w b.d a pw).c, (sr2laProd b.s b.w b.d a pw).u,
        (sr2laProd b.s b.w b.d a pw).l, 0, 0, 0)
    else
      ((sr2laProd b.s b.w b.d a pw).c,
        (sr2laProd b.s b.w b.d a pw).u - (sr2laGate a pw).middle,
        (sr2laProd b.s b.w b.d a pw).l - (sr2laGate a pw).r,
        (sr2laGate a pw).r - (sr2laGate a pw).loss, (sr2laGate a pw).middle,
        (sr2laGate a pw).loss)
  | _ => (1, 1, 1, 0, 0, 0)

/-- **The exponents are `b′` times the per-unit exponents.** -/
theorem sr2lakst_ex_rates {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) (j : Fin L.nb) :
    let e := sr2lakstEx L n j
    let E := sr2lakstE (L.blk j)
    let bp : ℚ := sr2lakBp L n
    (e.BC : ℚ) = bp * E.1 ∧ (e.AB : ℚ) = bp * E.2.1 ∧ (e.AC : ℚ) = bp * E.2.2.1 ∧
      (e.ACU : ℚ) = bp * E.2.2.2.1 ∧ (e.ABU : ℚ) = bp * E.2.2.2.2.1 ∧
      (e.CU : ℚ) = bp * E.2.2.2.2.2 := by
  intro e E bp
  have hex := sr2lakst_exact hk hL n j
  have hm := sr2lakMult_spec hL n j
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hP := (sr2la_affOK_of_blockOK (hL.blk j) hr).prod
  have hc0 : (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).c ≠ 0 := by
    have := hP.u_pos; have := hP.u_lt_c; have := sr2LSlack_pos; intro h; linarith
  have hty : sr2lakstTy L n j = sr2laFactor (L.blk j).s (L.blk j).w (L.blk j).d a pw
      (sr2lakMult L n j) := by
    show sr2laTyOf (L.blk j) (sr2lakMult L n j) = _
    unfold sr2laTyOf; rw [hr]
  have hcol : sr2lakCol L j = if (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense
      then 1 else (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).c := by
    simp only [sr2lakCol, sr2lakColOf, hr]
  have hE : E = if (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense then
      ((sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).c,
        (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).u,
        (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).l, 0, 0, 0)
    else
      ((sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).c,
        (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).u - (sr2laGate a pw).middle,
        (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).l - (sr2laGate a pw).r,
        (sr2laGate a pw).r - (sr2laGate a pw).loss, (sr2laGate a pw).middle,
        (sr2laGate a pw).loss) := by
    show sr2lakstE (L.blk j) = _
    simp only [sr2lakstE, hr]
  have exL : ∀ q ∈ sr2ibFactorRates (sr2lakstTy L n j),
      ((⌊(sr2lakM L : ℚ) * q⌋₊ : ℕ) : ℚ) = (sr2lakM L : ℚ) * q := hex
  rw [hty] at exL
  have he : e = sr2lakstEx L n j := rfl
  rw [he]
  unfold sr2lakstEx
  simp only []
  rw [hty]
  unfold sr2laFactor at exL ⊢
  rw [hcol] at hm
  generalize sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw = p at exL hm hE hc0 ⊢
  generalize sr2laGate a pw = g at exL hE ⊢
  by_cases hd : p.isDense = true
  · simp only [hd, ↓reduceIte] at exL hm hE ⊢
    rw [hE]
    simp only [IncFactor.dims1, IncFactor.mult, Nat.log_pow (show 1 < 2 by norm_num)]
    simp only [sr2ibFactorRates, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at exL
    obtain ⟨e1, e2, e3⟩ := exL
    push_cast
    rw [e1, e2, e3]
    refine ⟨by linear_combination p.c * hm, by linear_combination p.u * hm,
      by linear_combination p.l * hm, by simp, by simp, by simp⟩
  · have hd' : p.isDense = false := by simpa using hd
    simp only [hd', Bool.false_eq_true, ↓reduceIte] at exL hm hE ⊢
    rw [hE]
    simp only [IncFactor.dims1, IncFactor.mult, ShareDims.ofAxes,
      Nat.log_pow (show 1 < 2 by norm_num)]
    simp only [sr2ibFactorRates, sr2ibRates, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at exL
    obtain ⟨e1, e2, e3, e4, e5⟩ := exL
    push_cast
    simp only [e1, e2, e3, e4, e5]
    simp only [Sr2ProductRec.axes]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination hm
    · field_simp; linear_combination (p.u - g.middle) * hm
    · field_simp; linear_combination (p.l - g.r) * hm
    · field_simp; linear_combination (g.r - g.loss) * hm
    · field_simp; linear_combination g.middle * hm
    · field_simp; linear_combination g.loss * hm

/-! ## 4. Mixed entries -/

/-- **Dimensions of an entry of scaled templates**: `2^{Σ_i k_i e(j_i)}` componentwise. -/
theorem sr2lakst_mix_dims (L : Sr2LaySpec) (n : ℕ) (fs : List (Fin L.nb × ℕ)) :
    let d := incMixDims (fs.map fun x => sr2itScale x.2 (sr2lakstTy L n x.1)) (sr2lakM L)
    d.BC = 2 ^ (fs.map fun x => x.2 * (sr2lakstEx L n x.1).BC).sum ∧
    d.AB = 2 ^ (fs.map fun x => x.2 * (sr2lakstEx L n x.1).AB).sum ∧
    d.AC = 2 ^ (fs.map fun x => x.2 * (sr2lakstEx L n x.1).AC).sum ∧
    d.ACU = 2 ^ (fs.map fun x => x.2 * (sr2lakstEx L n x.1).ACU).sum ∧
    d.ABU = 2 ^ (fs.map fun x => x.2 * (sr2lakstEx L n x.1).ABU).sum ∧
    d.CU = 2 ^ (fs.map fun x => x.2 * (sr2lakstEx L n x.1).CU).sum := by
  induction fs with
  | nil => simp [incMixDims]
  | cons x fs ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    have hcons : incMixDims ((x :: fs).map fun x => sr2itScale x.2 (sr2lakstTy L n x.1))
        (sr2lakM L) = incDimsMul (incDimsPow ((sr2itScale x.2 (sr2lakstTy L n x.1)).dims1
          (sr2lakM L)) (sr2itScale x.2 (sr2lakstTy L n x.1)).mult)
          (incMixDims (fs.map fun x => sr2itScale x.2 (sr2lakstTy L n x.1)) (sr2lakM L)) := rfl
    simp only []
    rw [hcons, sr2lakst_scale_dims]
    simp only [incDimsMul, List.map_cons, List.sum_cons, pow_add]
    exact ⟨by rw [h1], by rw [h2], by rw [h3], by rw [h4], by rw [h5], by rw [h6]⟩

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
# W16(a) affine kind, piece C: the instance grouping and the size core
(`ModSr2LayAffineKindSizeGroup`)

Prefix `sr2laksg`. Kind-generic helpers of ModSr2LayNestedKindFamSize are reused: the content
scale `Lr = (log₂N + 1)(1 + η/δ)` (`sr2lnksLr`, `δ = sr2lnksDel L = min(σ, min_j (w_j − G_j))`),
`sr2lnks_exp_lt`, `sr2lnks_mix_ge`, `sr2lnks_mix_sub`.

* Base blocks per type `ns_j = ⌈λ_j Lr / b′⌉` at the affine block length `b′ = sr2lakBp L n`
  (`sr2laksgNs`), and repetitions `t = ⌊Σ ns / K⌋` (`sr2laksgT`) for a grouping constant `K`.
* `sr2laksg_cover`: `λ_j Lr ≤ ns_j b′`.
* `sr2laksg_size_core`: per-type counts `cnt_j = b′ ρ_j` of a word with mixed rate
  `r = Σ λ_j ρ_j ≥ δ` give `N^{r+η} < 2^{Σ_j ns_j cnt_j}` (content of the real base blocks).
* `sr2laksg_blk_rates`: an affine block has `R ≥ σ`, `B − w ≥ σ`, `A − X ≥ σ`, `G < w`;
  `sr2laksg_del_pos`: `δ > 0`.
* `sr2laksg_t_pos`: `t > 0` once `K b′ ≤ Lr`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Block rates of an affine spec -/

/-- **Rates of an affine block**: `R ≥ σ`, `B − w ≥ σ`, `A − X ≥ σ` and `G < w`. -/
theorem sr2laksg_blk_rates {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (j : Fin L.nb) :
    sr2LSlack ≤ (L.blk j).s.R ∧ sr2LSlack ≤ (L.blk j).s.B - (L.blk j).w ∧
      sr2LSlack ≤ (L.blk j).s.A - (L.blk j).s.X ∧ (L.blk j).s.G < (L.blk j).w := by
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have H := sr2la_affOK_of_blockOK (hL.blk j) hr
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have h1 := H.state.RG; have h2 := H.state.G_lt; have h3 := H.state.w_lt
  have h4 := H.state.B_gt; have h5 := H.state.A_gt; have h6 := H.state.X_le
  have h7 := H.state.G_nonneg; have h8 := H.t_pos
  refine ⟨by linarith, by linarith, by linarith, h2⟩

theorem sr2laksg_del_pos {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) : 0 < sr2lnksDel L := by
  refine sr2lnks_foldr_min_pos _ sr2LSlack_pos fun x hx => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
  have := (sr2laksg_blk_rates hk hL j).2.2.2
  linarith

/-! ## 2. Instance grouping -/

/-- **Base blocks per type**: `⌈λ_j Lr / b′⌉`. -/
noncomputable def sr2laksgNs (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    Fin L.nb → ℕ :=
  sr2lnkNs (fun j => ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ)) (sr2lnksLr L η N) (sr2lakBp L n)


section Group

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  {n : ℕ} (hn : 0 < n) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
  (hdom : S.dom (sr2lnksXs N es))


include hn in
/-- **Coverage**: `λ_j Lr ≤ ns_j b′`. -/
theorem sr2laksg_cover (j : Fin L.nb) :
    ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) * sr2lnksLr L η N ≤
      ((sr2laksgNs L n η N es j * sr2lakBp L n : ℕ) : ℝ) := by
  have hbp : (0 : ℝ) < sr2lakBp L n := by exact_mod_cast sr2lakBp_pos L hn
  have h := Nat.le_ceil (((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) * sr2lnksLr L η N / sr2lakBp L n)
  rw [div_le_iff₀ hbp] at h
  push_cast
  exact h

include hk hL hn hη hdom in
/-- **The size core**: per-type counts `cnt_j = b′ ρ_j` with mixed rate `r ≥ δ` give
`N^{r + η} < 2^{Σ_j ns_j cnt_j}`. -/
theorem sr2laksg_size_core (cnt : Fin L.nb → ℕ) (ρ : Fin L.nb → ℚ) (hρ : ∀ j, 0 ≤ ρ j)
    (hc : ∀ j, (cnt j : ℚ) = sr2lakBp L n * ρ j)
    (hr : sr2lnksDel L ≤ L.mix (sr2lnksXs N es) ρ) :
    srExpSizeExact N (L.mix (sr2lnksXs N es) ρ + η) <
      2 ^ (∑ j, sr2laksgNs L n η N es j * cnt j) := by
  apply sr2lnks_exp_lt (sr2laksg_del_pos hk hL) hr hη
  have hcov := sr2laksg_cover (L := L) (η := η) (N := N) (es := es) hn
  have e : ((((Nat.log2 N : ℚ) + 1) * (1 + η / sr2lnksDel L) : ℚ) : ℝ) = sr2lnksLr L η N := rfl
  rw [e]
  unfold Sr2LaySpec.mix
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := mul_le_mul_of_nonneg_right (hcov j) (by exact_mod_cast hρ j : (0 : ℝ) ≤ (ρ j : ℝ))
  have h2 : ((cnt j : ℕ) : ℝ) = (sr2lakBp L n : ℝ) * (ρ j : ℝ) := by exact_mod_cast hc j
  push_cast at h1
  rw [h2]
  nlinarith


end Group

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind, piece C: the recipe (`ModSr2LayAffineKindRecipe`)

Prefix `sr2lakr` (helpers), exported names `sr2lakTy`, `sr2lakLay`, `sr2lakRecipeOf`,
`sr2lakKη` (promised to piece D).

**Two block lengths** (main-approved, like the nested kind's `nc` vs `n`):
* the **templates** (`fac`, so the entry, the menu `sr2lakMenu L n` and the price) use
  `bp = sr2lakBp L n`;
* every **width** (labels, masks, unused bits, `J`, pure and hidden digits, block counts) uses the
  shorter `bw = sr2lakBw L n = sr2lakBp L nw`, `nw = n − n / D`, `D = ⌈8 Σ_j |c_j| / σ⌉ + 1`.
Every capacity-versus-load fit (`hI`, `hRP`, `hMP`, local names `≤ A·B`, `nKey · E ≤ ABU`) then
has `(bp − bw) · rate` spare bits per block, which pays for the per-block roundings (the W12
ordinal, `rho` rounded up, `dX, dZ` rounded down, the `+1` overflows); the price grows by the
factor `bp / bw ≤ 1 + 2/D` (`≤ σ/4` of the ledger slack).

Per base type `j` (affine block `(a, pw)`, `W q = ⌊bw q⌋`, exact on every ledger rate):
`ap = W vy`, `tp = W vt`, `rt = W t − tp`, masks `fM/oM` = the F/O site masks with multiplicity
`W m_i`, `uS = W B − W w − W y − fS − oS`, `uT = W R − W t − fT − oT`,
`nJ = ⌊W xf / log₂17⌋`, `dX_j = ⌊W f / log₂17⌋`, `dZ_j = ⌊W z / log₂17⌋`, `sp = nJ − dX_j`,
`rl = W y − ap − ⌈sp log₂17⌉`, `rho = ⌈W ρ / log₂17⌉`, `Lt = sr2lakrlLt oM ap tp nJ rho [u, v]`,
`dense = isDense`, `fac = sr2lakstTy L n j`, `recs = sr2lakrrRec τ M`.

Layout at `(η, N, es)`: `ns_j = ⌈λ_j Lr / bw⌉` real blocks of type `j` (block order by type),
`t = max 1 ⌊Σ ns / K⌋` (`K = sr2lakK L n`), `dX = Σ_β dX_β`, `dZ = Σ_β dZ_β`. Tiles and tile
index are the nested grid (`sr2lnkhTl`, `sr2lnkhSi`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Block lengths -/

/-- The width divisor `D = ⌈8 Σ_j |c_j| / σ⌉ + 1`. -/
noncomputable def sr2lakD (L : Sr2LaySpec) : ℕ :=
  ⌈8 * (∑ j, |sr2lakCost L j|) / (sr2LSlack : ℝ)⌉₊ + 1

theorem sr2lakD_pos (L : Sr2LaySpec) : 0 < sr2lakD L := Nat.succ_pos _

/-- The width multiplier `nw = n − n / D`. -/
noncomputable def sr2lakNw (L : Sr2LaySpec) (n : ℕ) : ℕ := n - n / sr2lakD L

/-- **The width block length** `bw = sr2lakBp L nw`. -/
noncomputable def sr2lakBw (L : Sr2LaySpec) (n : ℕ) : ℕ := sr2lakBp L (sr2lakNw L n)

theorem sr2lakNw_le (L : Sr2LaySpec) (n : ℕ) : sr2lakNw L n ≤ n := Nat.sub_le _ _

theorem sr2lakBw_le (L : Sr2LaySpec) (n : ℕ) : sr2lakBw L n ≤ sr2lakBp L n :=
  Nat.mul_le_mul_right _ (sr2lakNw_le L n)

/-! ## 2. Block data of a base type -/

/-- `⌊bw q⌋`. -/
def sr2lakrW (bw : ℕ) (q : ℚ) : ℕ := ⌊(bw : ℚ) * q⌋₊

/-- Site masks with multiplicities `⌊bw m⌋`. -/
def sr2lakrMasks (bw : ℕ) (sites : List (ℕ × ℚ)) : List ℕ :=
  sites.flatMap fun s => List.replicate (sr2lakrW bw s.2) s.1

/-- Source bits of a mask list. -/
def sr2lakrPop (ms : List ℕ) : ℕ := (ms.map Sr2lakTy.pop).sum

section TyA

variable (a : Sr2Affine) (bw : ℕ)

/-- Label and digit widths of an affine layout at block length `bw`. -/
def sr2lakrAp : ℕ := sr2lakrW bw a.vy
def sr2lakrTp : ℕ := sr2lakrW bw a.vt
def sr2lakrNJ : ℕ := Nat.log 17 (2 ^ sr2lakrW bw a.xf)
def sr2lakrDX : ℕ := Nat.log 17 (2 ^ sr2lakrW bw (a.k - a.y - a.t - a.z))
def sr2lakrDZ : ℕ := Nat.log 17 (2 ^ sr2lakrW bw a.z)
def sr2lakrSp : ℕ := sr2lakrNJ a bw - sr2lakrDX a bw
def sr2lakrRho : ℕ := Nat.clog 17 (2 ^ sr2lakrW bw a.rho)
def sr2lakrFM : List ℕ := sr2lakrMasks bw a.F.sites
def sr2lakrOM : List ℕ := sr2lakrMasks bw a.O.sites

/-- **An affine base type without records**, from the layout `a`, the powers `pw`, the block's
pool rate `B − w` (`Bw`) and row rate `R`, the dense flag, the template `fac`, and the width
block length `bw`. Usable without an `Sr2LaySpec` (hub root). -/
def sr2lakTyA (pw : ℚ × ℚ) (Bw R : ℚ) (dense : Bool) (fac : IncFactor) : Sr2lakTy where
  ap := sr2lakrAp a bw
  sp := sr2lakrSp a bw
  rl := sr2lakrW bw a.y - sr2lakrAp a bw - Nat.clog 2 (17 ^ sr2lakrSp a bw)
  tp := sr2lakrTp a bw
  rt := sr2lakrW bw a.t - sr2lakrTp a bw
  fM := sr2lakrFM a bw
  oM := sr2lakrOM a bw
  uS := sr2lakrW bw Bw - sr2lakrW bw a.y - sr2lakrPop (sr2lakrFM a bw) -
    sr2lakrPop (sr2lakrOM a bw)
  uT := sr2lakrW bw R - sr2lakrW bw a.t -
    (17 * (sr2lakrFM a bw).length - sr2lakrPop (sr2lakrFM a bw)) -
    (17 * (sr2lakrOM a bw).length - sr2lakrPop (sr2lakrOM a bw))
  nJ := sr2lakrNJ a bw
  rho := sr2lakrRho a bw
  Lt := sr2lakrlLt (sr2lakrOM a bw) (sr2lakrAp a bw) (sr2lakrTp a bw) (sr2lakrNJ a bw)
    (sr2lakrRho a bw) [pw.1, pw.2]
  dense := dense
  fac := fac
  recs := fun _ => default

/-- Attach the records `sr2lakrrRec` at base `M`. -/
noncomputable def sr2lakTyR (τ : Sr2lakTy) (M : ℕ) : Sr2lakTy :=
  { τ with recs := sr2lakrrRec τ M }

end TyA

/-- A placeholder type (non-affine blocks, indices `≥ nb`). -/
def sr2lakrTyNil : Sr2lakTy :=
  ⟨0, 0, 0, 0, 0, [], [], 0, 0, 0, 0, fun _ _ => 0, true, .dense 1 1 1 1, fun _ => default⟩

section Ty

variable (L : Sr2LaySpec) (n : ℕ) (j : Fin L.nb)

/-- **The base type `j` without its records** (template at `bp`, widths at `bw`). -/
noncomputable def sr2lakTy0 : Sr2lakTy :=
  match (L.blk j).lrec with
  | .affine a pw => sr2lakTyA a (sr2lakBw L n) pw ((L.blk j).s.B - (L.blk j).w) (L.blk j).s.R
      (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense (sr2lakstTy L n j)
  | _ => sr2lakrTyNil

/-- **The base type `j`**: its records are `sr2lakrrRec` at the base `M`. -/
noncomputable def sr2lakTy : Sr2lakTy := sr2lakTyR (sr2lakTy0 L n j) (sr2lakM L)

end Ty

/-! ## 3. The layout -/

section Lay

variable (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- Real blocks of type `j`: `⌈λ_j Lr / bw⌉`. -/
noncomputable def sr2lakNs : Fin L.nb → ℕ := sr2laksgNs L (sr2lakNw L n) η N es

/-- The block types in block order. -/
noncomputable def sr2lakBlks : List ℕ :=
  (List.finRange L.nb).flatMap fun j => List.replicate (sr2lakNs L n η N es j) j.val

/-- Types by index. -/
noncomputable def sr2lakTys (k : ℕ) : Sr2lakTy :=
  if h : k < L.nb then sr2lakTy L n ⟨k, h⟩ else sr2lakrTyNil

/-- Hidden digits `dX_j`, `dZ_j` of type index `k`. -/
noncomputable def sr2lakDXk (k : ℕ) : ℕ :=
  if h : k < L.nb then
    match (L.blk ⟨k, h⟩).lrec with
    | .affine a _ => sr2lakrDX a (sr2lakBw L n)
    | _ => 0
  else 0

noncomputable def sr2lakDZk (k : ℕ) : ℕ :=
  if h : k < L.nb then
    match (L.blk ⟨k, h⟩).lrec with
    | .affine a _ => sr2lakrDZ a (sr2lakBw L n)
    | _ => 0
  else 0

/-- **The layout** at `(η, N, es)`. -/
noncomputable def sr2lakLay : Sr2lakLay where
  nTy := L.nb
  tys := sr2lakTys L n
  nB := (sr2lakBlks L n η N es).length
  blkTy β := (sr2lakBlks L n η N es).getD β 0
  t := max 1 (sr2itRep (sr2lakK L n) (sr2lakBlks L n η N es).length)
  dX := ∑ β ∈ range (sr2lakBlks L n η N es).length,
    sr2lakDXk L n ((sr2lakBlks L n η N es).getD β 0)
  dZ := ∑ β ∈ range (sr2lakBlks L n η N es).length,
    sr2lakDZk L n ((sr2lakBlks L n η N es).getD β 0)

end Lay

/-! ## 4. The recipe -/

/-- The gain magnitudes `|Main − k| + |Pure − z − t|` of an affine block (`0` otherwise). -/
def sr2lakrGn (b : Sr2Block) : ℚ :=
  match b.lrec with
  | .affine a pw => |(sr2LGains a pw).1| + |(sr2LGains a pw).2|
  | _ => 0

noncomputable def sr2lakKη (L : Sr2LaySpec) (_n : ℕ) : ℕ :=
  ⌈(16 + ∑ j, (|(L.blk j).s.R| + sr2lakrGn (L.blk j))) / sr2lnksDel L⌉₊ + 9

/-- The tile index at `(η, N, es)` (nested grid). -/
def sr2lakSi (S : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ := sr2lnkhSi S η N es 0 0 0

/-- The tile at `(η, N, es)`. -/
def sr2lakTile (S : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ) : ℚ × ℚ × ℚ :=
  (sr2lnkhTl η).getD (sr2lakSi S η N es) (1, 1, 1)

/-- Estimator tests of the recipe (supplied by the moment layer). -/
abbrev Sr2lakTestsT (L : Sr2LaySpec) (n : ℕ) :=
  (η : ℚ) → (N : ℕ) → (es : List ℕ) → {numR numI numJ w nP : ℕ} →
    SrListInst numR numI numJ w → (Fin numJ → Fin nP) → Sr2lcRd numI w →
    Sr2lagTests (sr2lakLay L n η N es)

/-- **The affine recipe** with estimator scale `Dn` and tests `T`. -/
noncomputable def sr2lakRecipeOf (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ)
    (Dn : ℚ → ℕ → List ℕ → ℕ) (T : Sr2lakTestsT L n) : Sr2lagRecipe where
  lay := sr2lakLay L n
  M _ _ _ := sr2lakM L
  Dn := Dn
  tests := T
  si := sr2lakSi S
  tile := sr2lakTile S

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
# W16(a) affine kind, piece C: orbit counts from fixed fractions (`ModSr2LayAffineKindSizeOrb`)

Prefix `sr2lakso`. For an additive group `G` acting on a finite ordered set `W` by `act`
(`act 0 = id`, `act (g + h) = act g ∘ act h`), the least orbit representatives
`sr2laksoRep act w` satisfy (Burnside)

`#{representatives} · |G| ≤ |W| + Σ_{g ≠ 0} #Fix(g)`   (`sr2lakso_card_le`).

So when the fixed-fraction sum `Σ_{g≠0} #Fix(g) / |W|` is at most `1` (the estimator's tests
`bX, bK < 1`), there are at most `2|W|/|G|` representatives. Instances:
* `sr2lakso_repsX_le`: the fixed representatives `sr2lagRepsX φ` of a layout,
  `#RepsX · 17^{dX} ≤ 2^{17 mF} (1 + bX)` with `bX = srPrime17FixFracX` of the frame's action.
* `sr2lakso_repsK_le`: the pure representatives `sr2lagRepsK φ`,
  `#RepsK · 17^{dZ} ≤ 2^{17 mO} (1 + bK)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Generic

set_option linter.unusedSectionVars false

variable {G W : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype W] [DecidableEq W]
  [LinearOrder W]

/-- The least element of the orbit of `w`. -/
def sr2laksoRep (act : G → W → W) (w : W) : W :=
  (univ.image fun g => act g w).min' ⟨_, mem_image_of_mem _ (mem_univ 0)⟩

variable (act : G → W → W) (h0 : ∀ w, act 0 w = w) (hadd : ∀ g h w, act (g + h) w = act g (act h w))
include h0 hadd

theorem sr2lakso_orbit_eq (g : G) (w : W) :
    (univ.image fun h => act h (act g w)) = univ.image fun h => act h w := by
  ext r
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨h + g, hadd h g w⟩
  · rintro ⟨h, rfl⟩
    refine ⟨h - g, ?_⟩
    rw [← hadd, sub_add_cancel]

theorem sr2lakso_rep_act (g : G) (w : W) : sr2laksoRep act (act g w) = sr2laksoRep act w := by
  unfold sr2laksoRep
  congr 1
  exact sr2lakso_orbit_eq act h0 hadd g w

theorem sr2lakso_rep_mem (w : W) : ∃ g, act g w = sr2laksoRep act w := by
  have := Finset.min'_mem (univ.image fun g => act g w) ⟨_, mem_image_of_mem _ (mem_univ 0)⟩
  obtain ⟨g, -, hg⟩ := mem_image.mp this
  exact ⟨g, hg⟩

/-- **Burnside with the identity split off.** -/
theorem sr2lakso_card_le :
    (univ.image (sr2laksoRep act)).card * Fintype.card G ≤
      Fintype.card W + ∑ g ∈ univ.erase (0 : G), (univ.filter fun w => act g w = w).card := by
  classical
  let _ : AddAction G W := { vadd := act, zero_vadd := h0, add_vadd := hadd }
  have hB := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup G W
  have hfix : ∀ g : G, Fintype.card (AddAction.fixedBy W g) =
      (univ.filter fun w : W => act g w = w).card := by
    intro g
    rw [Fintype.card_subtype]
    rfl
  simp only [hfix] at hB
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : G))] at hB
  have e0 : (univ.filter fun w : W => act 0 w = w) = univ := by
    ext w; simp [h0]
  rw [e0, card_univ] at hB
  have hle : (univ.image (sr2laksoRep act)).card ≤
      Fintype.card (Quotient (AddAction.orbitRel G W)) := by
    rw [← card_univ]
    refine Finset.card_le_card_of_injOn (fun r => (Quotient.mk _ r : Quotient (AddAction.orbitRel G W)))
      (fun _ _ => mem_univ _) ?_
    intro r₁ hr₁ r₂ hr₂ heq
    obtain ⟨w₁, -, rfl⟩ := mem_image.mp (Finset.mem_coe.mp hr₁)
    obtain ⟨w₂, -, rfl⟩ := mem_image.mp (Finset.mem_coe.mp hr₂)
    have hq : sr2laksoRep act w₁ ∈ AddAction.orbit G (sr2laksoRep act w₂) := Quotient.exact heq
    rw [AddAction.mem_orbit_iff] at hq
    obtain ⟨g, hg⟩ := hq
    change act g (sr2laksoRep act w₂) = sr2laksoRep act w₁ at hg
    obtain ⟨g₁, hg₁⟩ := sr2lakso_rep_mem act h0 hadd w₁
    obtain ⟨g₂, hg₂⟩ := sr2lakso_rep_mem act h0 hadd w₂
    calc sr2laksoRep act w₁ = sr2laksoRep act (act g₁ w₁) := (sr2lakso_rep_act act h0 hadd _ _).symm
      _ = sr2laksoRep act (act g (sr2laksoRep act w₂)) := by rw [hg₁, hg]
      _ = sr2laksoRep act (act g₂ w₂) := by rw [sr2lakso_rep_act act h0 hadd, hg₂]
      _ = sr2laksoRep act w₂ := sr2lakso_rep_act act h0 hadd _ _
  calc (univ.image (sr2laksoRep act)).card * Fintype.card G
      ≤ Fintype.card (Quotient (AddAction.orbitRel G W)) * Fintype.card G :=
        Nat.mul_le_mul_right _ hle
    _ = _ := hB.symm

/-- **Few representatives** at a fixed-fraction sum `b`: `#reps · |G| ≤ |W| (1 + b)`. -/
theorem sr2lakso_card_le_frac {b : ℝ}
    (hb : (∑ g ∈ univ.erase (0 : G), ((univ.filter fun w => act g w = w).card : ℝ)) /
      (Fintype.card W : ℝ) ≤ b) :
    ((univ.image (sr2laksoRep act)).card : ℝ) * Fintype.card G ≤ Fintype.card W * (1 + b) := by
  have h := sr2lakso_card_le act h0 hadd
  rcases Nat.eq_zero_or_pos (Fintype.card W) with hW0 | hW0
  · have : (univ.image (sr2laksoRep act)).card = 0 := by
      have := card_le_univ (univ.image (sr2laksoRep act)); omega
    rw [this, hW0]; simp
  have hW : (0 : ℝ) < Fintype.card W := by exact_mod_cast hW0
  rw [div_le_iff₀ hW] at hb
  have h' : ((univ.image (sr2laksoRep act)).card * Fintype.card G : ℕ) ≤
      (Fintype.card W + ∑ g ∈ univ.erase (0 : G), (univ.filter fun w => act g w = w).card : ℕ) :=
    h
  have h'' : ((univ.image (sr2laksoRep act)).card : ℝ) * Fintype.card G ≤
      Fintype.card W + ∑ g ∈ univ.erase (0 : G), ((univ.filter fun w => act g w = w).card : ℝ) := by
    exact_mod_cast h'
  nlinarith

end Generic

/-! ## Transporter actions -/


section Transporter

set_option linter.unusedSectionVars false

variable {X K U V : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [LinearOrder X]
  [AddCommGroup K] [Fintype K] [DecidableEq K] [LinearOrder K]
  [Fintype U] [DecidableEq U] [LinearOrder U] [Fintype V] [DecidableEq V] [LinearOrder V]
  (A : TransporterAction X K U V)





end Transporter

/-! ## Prime-17 actions: the fixed fractions `bX`, `bK` -/

section Prime17

set_option linter.unusedSectionVars false

variable {X K : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
  [AddCommGroup K] [Fintype K] [DecidableEq K] {mF mO : ℕ}
  (PF : X →+ (Fin mF → ZMod 17)) (PFO : X →+ (Fin mO → ZMod 17)) (PO : K →+ (Fin mO → ZMod 17))

theorem sr2lakso_card_sites (m : ℕ) : Fintype.card (SrSites17 m) = 2 ^ (17 * m) := by
  simp only [SrSites17, SrWord17, Fintype.card_fun, ZMod.card, Fintype.card_bool,
    Fintype.card_fin]
  rw [← pow_mul, mul_comm]

/-- `#RepsX · |X| ≤ 2^{17 mF} (1 + bX)`, any order on the words. -/
theorem sr2lakso_fixX_le [LinearOrder (SrSites17 mF)] {b : ℝ}
    (hb : srPrime17FixFracX PF PFO PO ≤ b) :
    ((univ.image (sr2laksoRep (srPrime17Action PF PFO PO).F)).card : ℝ) * Fintype.card X ≤
      (2 ^ (17 * mF) : ℝ) * (1 + b) := by
  have h := sr2lakso_card_le_frac (srPrime17Action PF PFO PO).F (srPrime17Action PF PFO PO).F_zero
    (srPrime17Action PF PFO PO).F_add (b := b) ?_
  · rw [sr2lakso_card_sites] at h; exact_mod_cast h
  · rw [sr2lakso_card_sites]
    refine le_trans (le_of_eq ?_) hb
    unfold srPrime17FixFracX
    push_cast
    rfl


end Prime17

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
# W16(a) affine kind, piece C: spec-free facts about affine base types
(`ModSr2LayAffineKindRecipeTy`)

Prefix `sr2lakry`. For the types `sr2lakTyR (sr2lakTyA a bw pw Bw R dense fac) M` (also used
by the hub root):
* masks: `sr2lakry_pop_eq` (`pop = |srMaskBits|`), `sr2lakry_masks_len/_pop`, the evaluated
  section `sr2lakry_eval` (mass, source, target, free as sums), `sr2lakry_valid` (masks in
  `(0, 2^17 − 1)`);
* local orbits: the local pure action is a group action with fixed counts `sr2lktFix`
  (`sr2lakry_LAT_eq`), so the selected table bounds the local names
  (`sr2lakry_norb_le`);
* records: `sr2lakry_rec_ok_sparse/_dense` transfer `sr2lakrr_ok_*` to `sr2lakTyR`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

/-! ## 1. Masks -/

theorem sr2lakry_pop_eq (r : ℕ) : Sr2lakTy.pop r = (srMaskBits 17 r).length := by
  unfold Sr2lakTy.pop srMaskSet17 srMaskBits
  have e : ((List.range 17).filter fun j => r.testBit j).length =
      ((Finset.range 17).filter fun j => r.testBit j).card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1
    ext x
    simp
  rw [e, Finset.card_filter, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun j => if r.testBit j = true then 1 else 0) 17

theorem sr2lakry_masks_len (bw : ℕ) (sites : List (ℕ × ℚ)) :
    (sr2lakrMasks bw sites).length = (sites.map fun s => sr2lakrW bw s.2).sum := by
  induction sites with
  | nil => rfl
  | cons s l ih =>
    simp only [sr2lakrMasks, List.flatMap_cons, List.length_append, List.length_replicate,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

theorem sr2lakry_masks_pop (bw : ℕ) (sites : List (ℕ × ℚ)) :
    sr2lakrPop (sr2lakrMasks bw sites) =
      (sites.map fun s => sr2lakrW bw s.2 * Sr2lakTy.pop s.1).sum := by
  induction sites with
  | nil => rfl
  | cons s l ih =>
    simp only [sr2lakrPop, sr2lakrMasks, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_replicate, List.sum_replicate, smul_eq_mul, List.map_cons, List.sum_cons]
      at ih ⊢
    rw [ih]

theorem sr2lakry_masks_mem {bw : ℕ} {sites : List (ℕ × ℚ)} {m : ℕ}
    (h : m ∈ sr2lakrMasks bw sites) : ∃ s ∈ sites, s.1 = m := by
  simp only [sr2lakrMasks, List.mem_flatMap, List.mem_replicate] at h
  obtain ⟨s, hs, -, rfl⟩ := h
  exact ⟨s, hs, rfl⟩

theorem sr2lakry_foldl {α : Type*} (f : α → ℚ) (l : List α) (c : ℚ) :
    l.foldl (fun acc s => acc + f s) c = c + (l.map f).sum := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih => simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring

/-- **The evaluated mask section** as sums. -/
theorem sr2lakry_eval (sites : List (ℕ × ℚ)) (ws : List (ℚ × List ℚ)) (ps : List ℚ) :
    (srEvalMaskSection 17 sites ws ps).mass = (sites.map fun s => s.2).sum ∧
    (srEvalMaskSection 17 sites ws ps).source =
      (sites.map fun s => s.2 * ((srMaskBits 17 s.1).length : ℚ)).sum ∧
    (srEvalMaskSection 17 sites ws ps).target =
      (srEvalMaskSection 17 sites ws ps).mass * 17 - (srEvalMaskSection 17 sites ws ps).source ∧
    (srEvalMaskSection 17 sites ws ps).free =
      (srEvalMaskSection 17 sites ws ps).mass * 17 * srFreeRate 17 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show sites.foldl (fun acc s => acc + s.2) 0 = _
    rw [sr2lakry_foldl (fun s : ℕ × ℚ => s.2), zero_add]
  · show (sites.map fun s => (s.1, s.2, srMaskBits 17 s.1)).foldl
      (fun acc s => acc + s.2.1 * (s.2.2.length : ℚ)) 0 = _
    rw [sr2lakry_foldl (fun s : ℕ × ℚ × List ℕ => s.2.1 * (s.2.2.length : ℚ)), zero_add,
      List.map_map]
    rfl
  · show _ * ((17 : ℕ) : ℚ) - _ = _ * 17 - _
    push_cast
    rfl
  · show _ * ((17 : ℕ) : ℚ) * srFreeRate 17 = _ * 17 * srFreeRate 17
    push_cast
    rfl

/-- **Valid sections** have masks in `(0, 2^17 − 1)` and positive masses. -/
theorem sr2lakry_valid {sites : List (ℕ × ℚ)} {ws : List (ℚ × List ℚ)} {ps : List ℚ}
    (h : (srEvalMaskSection 17 sites ws ps).valid = true) :
    ∀ s ∈ sites, 0 < s.1 ∧ s.1 < 2 ^ 17 - 1 ∧ 0 < s.2 := by
  intro s hs
  simp only [srEvalMaskSection, Bool.and_eq_true, List.all_eq_true] at h
  have h3 := h.1.2 s hs
  simp only [decide_eq_true_eq] at h3
  refine ⟨h3.1.1, ?_, h3.2⟩
  have := h3.1.2
  simpa using this

/-- Exact multiplicities give `|masks| = bw · mass` and `pop = bw · source`. -/
theorem sr2lakry_masks_exact {bw : ℕ} {sites : List (ℕ × ℚ)}
    (hW : ∀ s ∈ sites, ((sr2lakrW bw s.2 : ℕ) : ℚ) = bw * s.2) :
    ((sr2lakrMasks bw sites).length : ℚ) = bw * (sites.map fun s => s.2).sum ∧
    ((sr2lakrPop (sr2lakrMasks bw sites) : ℕ) : ℚ) =
      bw * (sites.map fun s => s.2 * ((srMaskBits 17 s.1).length : ℚ)).sum := by
  rw [sr2lakry_masks_len, sr2lakry_masks_pop]
  push_cast
  constructor
  · rw [List.map_map, List.map_congr_left (g := fun s => (bw : ℚ) * s.2)
      (fun s hs => by simpa using hW s hs), List.sum_map_mul_left]
  · rw [List.map_map, List.map_congr_left
      (g := fun s => (bw : ℚ) * (s.2 * ((srMaskBits 17 s.1).length : ℚ)))
      (fun s hs => by simp [hW s hs, sr2lakry_pop_eq]; ring), List.sum_map_mul_left]

theorem sr2lakry_pop_le (r : ℕ) : Sr2lakTy.pop r ≤ 17 := by
  unfold Sr2lakTy.pop
  exact (card_le_univ _).trans (by simp)

theorem sr2lakry_pop_list_le (ms : List ℕ) : sr2lakrPop ms ≤ 17 * ms.length := by
  unfold sr2lakrPop
  induction ms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := sr2lakry_pop_le m
    omega

/-- **A mask section at block length `bw`**: slot count, source and target bits, mask range. -/
theorem sr2lakry_section {bw : ℕ} {sites : List (ℕ × ℚ)} {ws : List (ℚ × List ℚ)} {ps : List ℚ}
    (hval : (srEvalMaskSection 17 sites ws ps).valid = true)
    (hW : ∀ s ∈ sites, ((sr2lakrW bw s.2 : ℕ) : ℚ) = bw * s.2) :
    ((sr2lakrMasks bw sites).length : ℚ) = bw * (srEvalMaskSection 17 sites ws ps).mass ∧
    ((sr2lakrPop (sr2lakrMasks bw sites) : ℕ) : ℚ) =
      bw * (srEvalMaskSection 17 sites ws ps).source ∧
    ((17 * (sr2lakrMasks bw sites).length - sr2lakrPop (sr2lakrMasks bw sites) : ℕ) : ℚ) =
      bw * (srEvalMaskSection 17 sites ws ps).target ∧
    ∀ m ∈ sr2lakrMasks bw sites, m < 2 ^ 17 := by
  obtain ⟨e1, e2, e3, -⟩ := sr2lakry_eval sites ws ps
  obtain ⟨h1, h2⟩ := sr2lakry_masks_exact hW
  have hle := sr2lakry_pop_list_le (sr2lakrMasks bw sites)
  refine ⟨by rw [h1, e1], by rw [h2, e2], ?_, ?_⟩
  · rw [Nat.cast_sub hle, e3, e1, e2]
    push_cast
    rw [h1, h2]
    ring
  · intro m hm
    obtain ⟨s, hs, rfl⟩ := sr2lakry_masks_mem hm
    have := (sr2lakry_valid hval s hs).2.1
    omega

/-! ## 2. Local orbits -/

section Orb

variable (τ : Sr2lakTy)

/-- The table datum of a type (moment layer). -/
abbrev sr2lakryTab : Sr2lktTab := ⟨τ.oM, τ.ap, τ.tp, τ.nJ, τ.rho, τ.Lt⟩

theorem sr2lakry_locT_pure (q : ℕ) (p : Fin τ.rho → ZMod 17) :
    sr2lagLocT τ q (sr2lagInpT τ (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun c => if h : c < τ.rho then p ⟨c, h⟩ else 0)) =
    ∑ r : Fin τ.rho, τ.Lt q (τ.ap + τ.tp + τ.nJ + r.val) * p r := by
  unfold sr2lagLocT Sr2lakTy.nIn
  rw [Finset.sum_range_add]
  have h0 : ∑ c ∈ range (τ.ap + τ.tp + τ.nJ), τ.Lt q c * sr2lagInpT τ (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun c => if h : c < τ.rho then p ⟨c, h⟩ else 0) c = 0 := by
    refine Finset.sum_eq_zero fun c hc => ?_
    have := Finset.mem_range.1 hc
    unfold sr2lagInpT
    split_ifs <;> first | simp | omega
  rw [h0, zero_add, Finset.sum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold sr2lagInpT
  have hr := r.isLt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  beta_reduce
  rw [dif_pos (by omega)]
  congr 2
  exact Fin.ext (by dsimp only; omega)

theorem sr2lakry_sh_zero (T : Sr2lktTab) (p : Fin T.rho → ZMod 17) (q : Fin T.nO) :
    sr2lktSh T 0 p q = ∑ r : Fin T.rho, T.Lt q.val (T.ap + T.tp + T.nJ + r.val) * p r := by
  simp [sr2lktSh]

theorem sr2lakry_LAT_eq (p : Fin τ.rho → ZMod 17) (w : SrSites17 τ.nO) :
    sr2lagLAT τ p w = fun q => srShift17ActWord (sr2lktSh (sr2lakryTab τ) 0 p q) (w q) := by
  funext q
  unfold sr2lagLAT
  rw [sr2lakry_locT_pure]
  have e := sr2lakry_sh_zero (sr2lakryTab τ) p q
  rw [e]

theorem sr2lakry_sh_add (p p' : Fin τ.rho → ZMod 17) (q : Fin τ.nO) :
    sr2lktSh (sr2lakryTab τ) 0 (p + p') q =
      sr2lktSh (sr2lakryTab τ) 0 p q + sr2lktSh (sr2lakryTab τ) 0 p' q := by
  have e1 := sr2lakry_sh_zero (sr2lakryTab τ) (p + p') q
  have e2 := sr2lakry_sh_zero (sr2lakryTab τ) p q
  have e3 := sr2lakry_sh_zero (sr2lakryTab τ) p' q
  rw [e1, e2, e3]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem sr2lakry_LAT_zero (w : SrSites17 τ.nO) : sr2lagLAT τ 0 w = w := by
  rw [sr2lakry_LAT_eq]
  funext q
  have e := sr2lakry_sh_zero (sr2lakryTab τ) 0 q
  rw [e]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  exact srShift17ActWord_zero _

theorem sr2lakry_LAT_add (p p' : Fin τ.rho → ZMod 17) (w : SrSites17 τ.nO) :
    sr2lagLAT τ (p + p') w = sr2lagLAT τ p (sr2lagLAT τ p' w) := by
  have h1 := sr2lakry_LAT_eq τ (p + p') w
  have h2 := sr2lakry_LAT_eq τ p' w
  have h3 := sr2lakry_LAT_eq τ p (sr2lagLAT τ p' w)
  rw [h1, h3, h2]
  funext q
  beta_reduce
  rw [sr2lakry_sh_add τ p p' q, srShift17ActWord_add]

/-- **Local orbits from the orbit selection test.** -/
theorem sr2lakry_norb {c : ℚ} (hsel : sr2lktSelOrb c (sr2lakryTab τ)) :
    ((univ.image (sr2lagLRepT τ)).card : ℚ) * 17 ^ τ.rho ≤ 2 ^ (17 * τ.nO) * (1 + c) := by
  letI := sr2lagOrdS τ.nO
  have hB := sr2lakso_card_le (sr2lagLAT τ) (sr2lakry_LAT_zero τ) (sr2lakry_LAT_add τ)
  have hG : Fintype.card (Fin τ.rho → ZMod 17) = 17 ^ τ.rho := by simp
  have hfix : ∀ p : Fin τ.rho → ZMod 17,
      (univ.filter fun w => sr2lagLAT τ p w = w).card = sr2lktFix (sr2lktSh (sr2lakryTab τ) 0 p) := by
    intro p
    unfold sr2lktFix
    refine Finset.card_bij (fun w _ => w) ?_ ?_ ?_
    · intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw
      rw [sr2lakry_LAT_eq] at hw
      exact mem_filter.2 ⟨mem_univ _, hw⟩
    · intro a _ b _ h; exact h
    · intro b hb
      refine ⟨b, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and] at hb
      exact mem_filter.2 ⟨mem_univ _, (sr2lakry_LAT_eq τ p b).trans hb⟩
  rw [hG, sr2lakso_card_sites] at hB
  simp only [hfix] at hB
  have hrep : (univ.image (sr2laksoRep (sr2lagLAT τ))) = univ.image (sr2lagLRepT τ) := rfl
  rw [hrep] at hB
  have hB' : ((univ.image (sr2lagLRepT τ)).card : ℚ) * 17 ^ τ.rho ≤
      2 ^ (17 * τ.nO) + ∑ p ∈ univ.erase (0 : Fin τ.rho → ZMod 17),
        (sr2lktFix (sr2lktSh (sr2lakryTab τ) 0 p) : ℚ) := by exact_mod_cast hB
  have hs : ∑ p ∈ univ.erase (0 : Fin τ.rho → ZMod 17),
      (sr2lktFix (sr2lktSh (sr2lakryTab τ) 0 p) : ℚ) ≤ c * 2 ^ (17 * τ.nO) := hsel
  linarith

/-- **Local names fit `X`** for a type whose table is the selected one, from the two size
conditions `2 · 2^{17 nO} ≤ 17^rho X` and `2 NI 2^{17 nO} φ^{nO} ≤ X`. -/
theorem sr2lakry_norb_le (us : List ℚ)
    (hLt : τ.Lt = sr2lakrlLt τ.oM τ.ap τ.tp τ.nJ τ.rho us) (hmsk : ∀ m ∈ τ.oM, m < 2 ^ 17)
    (hu : ∀ u ∈ us, 0 ≤ u) {X : ℕ} (h1 : 2 * 2 ^ (17 * τ.nO) ≤ 17 ^ τ.rho * X)
    (h2 : 2 * (sr2lakrlNI us : ℚ) * 2 ^ (17 * τ.nO) * sr2lakrlPhi ^ τ.nO ≤ X) :
    (univ.image (sr2lagLRepT τ)).card ≤ X := by
  have hsel : sr2lktSelOrb (sr2lakrlC us τ.rho τ.nO) (sr2lakryTab τ) := by
    have := (sr2lakrl_ok (oM := τ.oM) (ap := τ.ap) (tp := τ.tp) (nJ := τ.nJ)
      (rho := τ.rho) (us := us) hmsk hu).2
    unfold sr2lakryTab
    rw [hLt]
    exact this
  have hB := sr2lakry_norb τ hsel
  have hP : (0 : ℚ) ≤ sr2lakrlPhi := by unfold sr2lakrlPhi; norm_num
  have h17 : (1 : ℚ) ≤ 17 ^ τ.rho := one_le_pow₀ (by norm_num)
  have h1' : (2 : ℚ) * 2 ^ (17 * τ.nO) ≤ 17 ^ τ.rho * X := by exact_mod_cast h1
  have hNI : (0 : ℚ) ≤ sr2lakrlNI us := by positivity
  unfold sr2lakrlC at hB
  have hc : (sr2lakrlNI us : ℚ) * ((17 : ℚ) ^ τ.rho - 1) * sr2lakrlPhi ^ τ.nO ≤
      (sr2lakrlNI us : ℚ) * 17 ^ τ.rho * sr2lakrlPhi ^ τ.nO := by
    have : (0 : ℚ) ≤ (sr2lakrlNI us : ℚ) * sr2lakrlPhi ^ τ.nO := by positivity
    nlinarith
  have hW : (0 : ℚ) ≤ 2 ^ (17 * τ.nO) := by positivity
  have key : ((univ.image (sr2lagLRepT τ)).card : ℚ) * 17 ^ τ.rho ≤ X * 17 ^ τ.rho := by
    have h3 := mul_le_mul_of_nonneg_left hc hW
    have h4 : (17 : ℚ) ^ τ.rho * (2 * (sr2lakrlNI us : ℚ) * 2 ^ (17 * τ.nO) *
        sr2lakrlPhi ^ τ.nO) ≤ 17 ^ τ.rho * X := mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  have := le_of_mul_le_mul_right key (by positivity)
  exact_mod_cast this

end Orb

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
# W16(a) affine kind, piece C: layout admissibility of the recipe (`ModSr2LayAffineKindRecipeOK`)

Prefix `sr2lakro`. For an affine spec (`L.kind = .affine`, `Sr2LaySpecOK S L`) and a block
multiplier `n` with `Sr2lakBig L n` (the spare template capacity `g = bp − bw` beats the per-block
roundings; holds for all large `n`):

* `sr2lakro_ty0_eq`: base type `j` is `sr2lakTyA a bw pw (B − w) R isDense (sr2lakstTy L n j)`;
* `sr2lakro_dims`: the template dimensions are `2^{bp E}` (`sr2lakst_ex_rates`);
* `sr2lakro_rec_ok`: every record of every type is OK;
* `sr2lakro_layOK`: `Sr2lagLayOK (sr2lakLay L n η N es) (sr2lakM L)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

/-! ## 1. Block data -/

section Blk

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hL in
/-- `⌊bw q⌋ = bw q` on every non-negative rate of block `j`. -/
theorem sr2lakro_W (j : Fin L.nb) {q : ℚ} (hq : q ∈ sr2lakRatesOf (L.blk j)) (hq0 : 0 ≤ q) :
    ((sr2lakrW (sr2lakBw L n) q : ℕ) : ℚ) = sr2lakBw L n * q :=
  sr2lak_bp_rate_nat L (sr2lakNw L n) j hq hq0

theorem sr2lakro_ty0_eq (j : Fin L.nb) {a : Sr2Affine} {pw : ℚ × ℚ}
    (hr : (L.blk j).lrec = .affine a pw) :
    sr2lakTy0 L n j = sr2lakTyA a (sr2lakBw L n) pw ((L.blk j).s.B - (L.blk j).w) (L.blk j).s.R
      (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense (sr2lakstTy L n j) := by
  unfold sr2lakTy0
  rw [hr]

/-- The template dimensions of type `j` at multiplicity one. -/
theorem sr2lakro_dims (j : Fin L.nb) :
    incDimsPow ((sr2lakstTy L n j).dims1 (sr2lakM L)) (sr2lakstTy L n j).mult =
      ⟨2 ^ (sr2lakstEx L n j).BC, 2 ^ (sr2lakstEx L n j).AB, 2 ^ (sr2lakstEx L n j).AC,
        2 ^ (sr2lakstEx L n j).ACU, 2 ^ (sr2lakstEx L n j).ABU, 2 ^ (sr2lakstEx L n j).CU⟩ := by
  have h := sr2lakst_scale_dims L n 1 j
  have e : sr2itScale 1 (sr2lakstTy L n j) = sr2lakstTy L n j := by
    cases h' : sr2lakstTy L n j <;> simp [sr2itScale]
  rw [e] at h
  rw [h]
  simp

end Blk

/-! ## 2. Per-type record conditions and the structural fields -/

/-- **The per-type record conditions** of base type `τ` at base `M`: the hypotheses of
`sr2lakrr_ok_dense` (dense) or `sr2lakrr_ok_sparse` (sparse). -/
def Sr2lakroRecC (τ : Sr2lakTy) (M : ℕ) : Prop :=
  (τ.dense = true → 0 < sr2lakrrA τ M ∧ 0 < sr2lakrrB τ M ∧ 1 ≤ sr2lakrrAbu τ M) ∧
  (τ.dense = false → 0 < sr2lakrrB τ M ∧ 2 ^ τ.oT * 2 ^ τ.tp ≤ sr2lakrrA τ M ∧
    (univ.image (sr2lagLRepT τ)).card ≤ sr2lakrrA τ M * sr2lakrrB τ M ∧
    τ.nKey * (2 * sr2lakrrK τ M) ≤ sr2lakrrAbu τ M)

/-- `Sr2lagRecOK` ignores the records of the type. -/
theorem sr2lakro_recOK_R {τ : Sr2lakTy} {M : ℕ} {r : Sr2lakRec} {i : ℕ}
    (h : Sr2lagRecOK τ M r i) : Sr2lagRecOK (sr2lakTyR τ M) M r i :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14, h.15, h.16⟩

/-- Every record of `sr2lakTyR τ M` is OK under the per-type conditions. -/
theorem sr2lakro_recR (τ : Sr2lakTy) (M : ℕ) (h : Sr2lakroRecC τ M) (i : ℕ) :
    Sr2lagRecOK (sr2lakTyR τ M) M ((sr2lakTyR τ M).recs i) i := by
  apply sr2lakro_recOK_R
  cases hd : τ.dense
  · obtain ⟨hB, hA, hn, ha⟩ := h.2 hd
    exact sr2lakrr_ok_sparse τ M hd i hB hA hn ha
  · obtain ⟨hA, hB, ha⟩ := h.1 hd
    exact sr2lakrr_ok_dense τ M hd i hA hB ha

section Struct

variable (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lakro_blks_lt {x : ℕ} (hx : x ∈ sr2lakBlks L n η N es) : x < L.nb := by
  simp only [sr2lakBlks, List.mem_flatMap, List.mem_replicate] at hx
  obtain ⟨j, -, -, rfl⟩ := hx
  exact j.isLt

theorem sr2lakro_t_pos : 0 < (sr2lakLay L n η N es).t :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

theorem sr2lakro_blkTy_lt :
    ∀ β < (sr2lakLay L n η N es).nB, (sr2lakLay L n η N es).blkTy β < (sr2lakLay L n η N es).nTy := by
  intro β hβ
  show (sr2lakBlks L n η N es).getD β 0 < L.nb
  rw [List.getD_eq_getElem _ _ hβ]
  exact sr2lakro_blks_lt L n η N es (List.getElem_mem _)

/-- `rec_ok` from the per-type conditions. -/
theorem sr2lakro_rec_ok (h : ∀ j : Fin L.nb, Sr2lakroRecC (sr2lakTy0 L n j) (sr2lakM L)) :
    ∀ j < (sr2lakLay L n η N es).nTy, ∀ i < sr2lagNSeed ((sr2lakLay L n η N es).tys j),
      Sr2lagRecOK ((sr2lakLay L n η N es).tys j) (sr2lakM L)
        (((sr2lakLay L n η N es).tys j).recs i) i := by
  intro j hj i _
  have hj' : j < L.nb := hj
  show Sr2lagRecOK (sr2lakTys L n j) (sr2lakM L) ((sr2lakTys L n j).recs i) i
  unfold sr2lakTys
  rw [dif_pos hj']
  exact sr2lakro_recR _ _ (h ⟨j, hj'⟩) i

end Struct

section Spec

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

include hk hL in
theorem sr2lakro_mask_lt :
    ∀ j < (sr2lakLay L n η N es).nTy, ∀ m ∈ ((sr2lakLay L n η N es).tys j).fM ++
      ((sr2lakLay L n η N es).tys j).oM, m < 2 ^ 17 := by
  intro j hj m hm
  have hj' : j < L.nb := hj
  change m ∈ (sr2lakTys L n j).fM ++ (sr2lakTys L n j).oM at hm
  unfold sr2lakTys at hm
  rw [dif_pos hj'] at hm
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL ⟨j, hj'⟩
  have hA := sr2la_affOK_of_blockOK (hL.blk ⟨j, hj'⟩) hr
  have hF := sr2lakry_valid hA.masksF
  have hO := sr2lakry_valid hA.masksO
  unfold sr2lakTy sr2lakTyR at hm
  rw [sr2lakro_ty0_eq n ⟨j, hj'⟩ hr] at hm
  simp only [sr2lakTyA, List.mem_append] at hm
  rcases hm with hm | hm
  · obtain ⟨s, hs, rfl⟩ := sr2lakry_masks_mem hm
    have := (hF s hs).2.1; omega
  · obtain ⟨s, hs, rfl⟩ := sr2lakry_masks_mem hm
    have := (hO s hs).2.1; omega

include hk hL in
/-- Per type index: `dZ_k ≤ rho`. -/
theorem sr2lakro_dZ_le (k : ℕ) : sr2lakDZk L n k ≤ (sr2lakTys L n k).rho := by
  unfold sr2lakDZk sr2lakTys
  split_ifs with h
  · obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL ⟨k, h⟩
    have hA := sr2la_affOK_of_blockOK (hL.blk ⟨k, h⟩) hr
    unfold sr2lakTy sr2lakTyR
    rw [sr2lakro_ty0_eq n ⟨k, h⟩ hr]
    simp only [hr, sr2lakTyA, sr2lakrDZ, sr2lakrRho]
    refine (Nat.log_le_clog _ _).trans (Nat.clog_mono_right _ (Nat.pow_le_pow_right two_pos ?_))
    unfold sr2lakrW
    apply Nat.floor_le_floor
    have := hA.rho_z; have := sr2LSlack_pos
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · exact Nat.zero_le _

include hk hL in
theorem sr2lakro_rho_ge : (sr2lakLay L n η N es).dZ ≤ (sr2lakLay L n η N es).RHO := by
  unfold Sr2lakLay.RHO Sr2lakLay.tot Sr2lakLay.off Sr2lakLay.ty
  show ∑ β ∈ range (sr2lakBlks L n η N es).length,
      sr2lakDZk L n ((sr2lakBlks L n η N es).getD β 0) ≤
    ∑ i ∈ range (sr2lakBlks L n η N es).length,
      (sr2lakTys L n ((sr2lakBlks L n η N es).getD i 0)).rho
  exact Finset.sum_le_sum fun β _ => sr2lakro_dZ_le hk hL n _

include hk hL in
/-- **`Sr2lagLayOK`** of the recipe layout from the per-type record conditions. -/
theorem sr2lakro_layOK_of (h : ∀ j : Fin L.nb, Sr2lakroRecC (sr2lakTy0 L n j) (sr2lakM L)) :
    Sr2lagLayOK (sr2lakLay L n η N es) (sr2lakM L) :=
  ⟨sr2lakro_t_pos L n η N es, sr2lakro_rho_ge hk hL n η N es, sr2lakro_blkTy_lt L n η N es,
    sr2lakro_mask_lt hk hL n η N es, sr2lakro_rec_ok L n η N es h⟩

end Spec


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
# Affine kind, goal 4: the class tests (`ModSr2LayAffineKindTestsDef`)

Prefix `sr2latt`. For a power vector `u : ℕ → ℚ` (one power per block type `g < nTy`), a weight
`wt` on base tuples (φ-free) and a population `p`:

* `sr2lattPop τ`: `1` (pure) iff `lsD = lsR ∧ dx = 0`, else `0` (main); it agrees with
  `(sr2lagLab φ π v₀ j₀).pop` (`sr2latt_lab_pop`);
* `sr2lattExp u φ τ = Σ_{g<nTy} u_g σ_g(τ, φ)`, `sr2lattF u φ τ = 2^{-⌊Exp⌋}` (rational);
* **the class test** `sr2lattCls u wt p φ = Σ_{c < NTb, TbOK c, pop c = p} wt(τ_c) · 2^{-⌊Exp⌋}`;
* donor masses `sr2lattMu inst π ls lt` (installed mass of the donors with visible labels
  `(ls, lt)`), the total `sr2lattMuTot`, and the mass weight
  `sr2lattW = 1 + labS·labT·μ(lsD, ltD)/max 1 μ_tot`.

Tuple-list sums (`sr2latt_tups_sum`): a sum over the tuple list `sr2lagTups φ` is the sum over
valid base codes of the sum over the `2^σ` crossing values.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Generic list sums -/

theorem sr2latt_list_range_sum (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i :=
  by intros; rfl

theorem sr2latt_getD_sum {α : Type*} (l : List α) (d : α) (h : α → ℝ) :
    ∑ i ∈ range l.length, h (l.getD i d) = (l.map h).sum := by
  rw [← sr2latt_list_range_sum]
  have : (List.range l.length).map (fun i => h (l.getD i d)) = l.map h := by
    apply List.ext_getElem
    · simp
    · intro i h1 _
      simp at h1
      simp [List.getElem?_eq_getElem h1]
  rw [this]

theorem sr2latt_sum_flatMap (l : List ℕ) (g : ℕ → List ℝ) :
    (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

section Defs

variable {lay : Sr2lakLay}

/-- Population of a base tuple: `1` (pure) iff equal source labels and `Δx = 0`. -/
def sr2lattPop (τ : Sr2lagTb) : ℕ := if τ.lsD = τ.lsR ∧ τ.dx = 0 then 1 else 0

/-- The weighted crossing exponent `Σ_{g<nTy} u_g σ_g`. -/
def sr2lattExp (u : ℕ → ℚ) (φ : Sr2lakDig lay) (τ : Sr2lagTb) : ℚ :=
  ∑ g ∈ range lay.nTy, u g * (sr2lagSigG φ τ g : ℚ)

/-- The rational crossing factor `2^{-⌊Σ u_g σ_g⌋}`. -/
def sr2lattF (u : ℕ → ℚ) (φ : Sr2lakDig lay) (τ : Sr2lagTb) : ℚ :=
  (2 : ℚ) ^ (-⌊sr2lattExp u φ τ⌋)

/-- Membership of a base code in the class of population `p`. -/
def sr2lattIn (lay : Sr2lakLay) (p c : ℕ) : Prop :=
  sr2lagTbOK (sr2lagTbOf lay c) = true ∧ sr2lattPop (sr2lagTbOf lay c) = p

instance (lay : Sr2lakLay) (p c : ℕ) : Decidable (sr2lattIn lay p c) := by
  unfold sr2lattIn; infer_instance

/-- **The class test** of population `p`: `Σ_{c ∈ class p} wt(τ_c) · 2^{-⌊Σ u_g σ_g(τ_c)⌋}`. -/
def sr2lattCls (u : ℕ → ℚ) (wt : Sr2lagTb → ℚ) (p : ℕ) (φ : Sr2lakDig lay) : ℚ :=
  ∑ c ∈ range (sr2lagNTb lay),
    if sr2lattIn lay p c then wt (sr2lagTbOf lay c) * sr2lattF u φ (sr2lagTbOf lay c) else 0

theorem sr2lattF_pos (u : ℕ → ℚ) (φ : Sr2lakDig lay) (τ : Sr2lagTb) : 0 < sr2lattF u φ τ := by
  unfold sr2lattF; positivity

theorem sr2lattCls_nonneg (u : ℕ → ℚ) {wt : Sr2lagTb → ℚ} (hw : ∀ τ, 0 ≤ wt τ) (p : ℕ)
    (φ : Sr2lakDig lay) : 0 ≤ sr2lattCls u wt p φ :=
  sum_nonneg fun c _ => by
    split_ifs
    · exact mul_nonneg (hw _) (sr2lattF_pos u φ _).le
    · exact le_rfl

/-- `2^{-x} ≤ 2^{-⌊x⌋}` (real form of the rational factor). -/
theorem sr2latt_rpow_le_F (u : ℕ → ℚ) (φ : Sr2lakDig lay) (τ : Sr2lagTb) :
    (2 : ℝ) ^ (-((sr2lattExp u φ τ : ℚ) : ℝ)) ≤ ((sr2lattF u φ τ : ℚ) : ℝ) := by
  unfold sr2lattF
  push_cast
  rw [← Real.rpow_intCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have := Int.floor_le (sr2lattExp u φ τ)
  push_cast
  have h2 : ((⌊sr2lattExp u φ τ⌋ : ℚ) : ℝ) ≤ ((sr2lattExp u φ τ : ℚ) : ℝ) := by exact_mod_cast this
  push_cast at h2
  linarith

/-- `2^{-⌊x⌋} ≤ 2 · 2^{-x}`. -/
theorem sr2latt_F_le_two_rpow (u : ℕ → ℚ) (φ : Sr2lakDig lay) (τ : Sr2lagTb) :
    ((sr2lattF u φ τ : ℚ) : ℝ) ≤ 2 * (2 : ℝ) ^ (-((sr2lattExp u φ τ : ℚ) : ℝ)) := by
  unfold sr2lattF
  push_cast
  rw [← Real.rpow_intCast]
  have h1 : (2 : ℝ) * (2 : ℝ) ^ (-((sr2lattExp u φ τ : ℚ) : ℝ)) =
      (2 : ℝ) ^ (1 - ((sr2lattExp u φ τ : ℚ) : ℝ)) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_neg (by norm_num)]
    field_simp
  rw [h1]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have := Int.lt_floor_add_one (sr2lattExp u φ τ)
  have h2 : ((sr2lattExp u φ τ : ℚ) : ℝ) < ((⌊sr2lattExp u φ τ⌋ : ℚ) : ℝ) + 1 := by
    exact_mod_cast this
  push_cast at h2 ⊢
  linarith

/-- The exponent as a product of per-type powers: `2^{-Σ u_g σ_g} = Π_g (2^{-u_g})^{σ_g}`. -/
theorem sr2latt_rpow_prod (u : ℕ → ℚ) (φ : Sr2lakDig lay) (τ : Sr2lagTb) :
    (2 : ℝ) ^ (-((sr2lattExp u φ τ : ℚ) : ℝ)) =
      ∏ g ∈ range lay.nTy, ((2 : ℝ) ^ (-((u g : ℚ) : ℝ))) ^ (sr2lagSigG φ τ g) := by
  unfold sr2lattExp
  push_cast
  rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos (by norm_num)]
  refine prod_congr rfl fun g _ => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  ring_nf

end Defs

/-! ## 2. Donor masses and the mass weight -/

section Mass

variable (lay : Sr2lakLay) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
  (π : Fin numJ → Fin nP)

/-- Installed mass of the donors with visible labels `(ls, lt)`. -/
def sr2lattMu (ls lt : ℕ) : ℕ :=
  ∑ v' : Fin numR, ∑ j : Fin numJ,
    if sr2lagLabS lay (π j).val = ls ∧ sr2lagLabT lay v'.val = lt then (inst.L v' j).card else 0

/-- Total installed mass. -/
def sr2lattMuTot : ℕ := ∑ v' : Fin numR, ∑ j : Fin numJ, (inst.L v' j).card

/-- **The mass weight** `1 + labS·labT·μ(lsD, ltD) / max 1 μ_tot` (φ-free). -/
def sr2lattW (τ : Sr2lagTb) : ℚ :=
  1 + ((lay.labS * lay.labT : ℕ) : ℚ) * (sr2lattMu lay inst π τ.lsD τ.ltD : ℚ) /
    (max 1 (sr2lattMuTot inst) : ℕ)

theorem sr2lattW_nonneg (τ : Sr2lagTb) : 0 ≤ sr2lattW lay inst π τ := by
  unfold sr2lattW; positivity


/-- The label masses sum to at most the total mass. -/
theorem sr2latt_mu_sum_le :
    ∑ ls ∈ range lay.labS, ∑ lt ∈ range lay.labT, sr2lattMu lay inst π ls lt ≤
      sr2lattMuTot inst := by
  unfold sr2lattMu sr2lattMuTot
  have key : ∀ (v' : Fin numR) (j : Fin numJ), ∑ ls ∈ range lay.labS, ∑ lt ∈ range lay.labT,
      (if sr2lagLabS lay (π j).val = ls ∧ sr2lagLabT lay v'.val = lt then (inst.L v' j).card
        else 0) ≤ (inst.L v' j).card := by
    intro v' j
    calc ∑ ls ∈ range lay.labS, ∑ lt ∈ range lay.labT,
          (if sr2lagLabS lay (π j).val = ls ∧ sr2lagLabT lay v'.val = lt then (inst.L v' j).card
            else 0)
        = ∑ ls ∈ range lay.labS, (if sr2lagLabS lay (π j).val = ls then
            ∑ lt ∈ range lay.labT, (if sr2lagLabT lay v'.val = lt then (inst.L v' j).card
              else 0) else 0) := by
          refine sum_congr rfl fun ls _ => ?_
          split_ifs with h
          · exact sum_congr rfl fun lt _ => by simp [h]
          · exact sum_eq_zero fun lt _ => by simp [h]
      _ ≤ (inst.L v' j).card := by
          rw [sum_ite_eq]
          split_ifs
          · rw [sum_ite_eq]; split_ifs <;> omega
          · omega
  set f : ℕ → ℕ → Fin numR → Fin numJ → ℕ := fun ls lt v' j =>
    if sr2lagLabS lay (π j).val = ls ∧ sr2lagLabT lay v'.val = lt then (inst.L v' j).card
      else 0 with hf
  calc ∑ ls ∈ range lay.labS, ∑ lt ∈ range lay.labT, ∑ v' : Fin numR, ∑ j : Fin numJ, f ls lt v' j
      = ∑ ls ∈ range lay.labS, ∑ v' : Fin numR, ∑ lt ∈ range lay.labT, ∑ j : Fin numJ,
          f ls lt v' j := sum_congr rfl fun ls _ => sum_comm
    _ = ∑ v' : Fin numR, ∑ ls ∈ range lay.labS, ∑ lt ∈ range lay.labT, ∑ j : Fin numJ,
          f ls lt v' j := sum_comm
    _ = ∑ v' : Fin numR, ∑ ls ∈ range lay.labS, ∑ j : Fin numJ, ∑ lt ∈ range lay.labT,
          f ls lt v' j := sum_congr rfl fun v' _ => sum_congr rfl fun ls _ => sum_comm
    _ = ∑ v' : Fin numR, ∑ j : Fin numJ, ∑ ls ∈ range lay.labS, ∑ lt ∈ range lay.labT,
          f ls lt v' j := sum_congr rfl fun v' _ => sum_comm
    _ ≤ ∑ v' : Fin numR, ∑ j : Fin numJ, (inst.L v' j).card :=
        sum_le_sum fun v' _ => sum_le_sum fun j _ => key v' j

end Mass

/-! ## 3. The tuple list -/

section Tups

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- **Tuple-list sums**: a sum over the tuple list is a sum over valid base codes of the sum over
the `2^σ` crossing values. -/
theorem sr2latt_tups_sum (h : ℕ × ℕ → ℝ) :
    ∑ τ ∈ range (sr2lagTups φ).length, h ((sr2lagTups φ).getD τ (0, 0)) =
      ∑ c ∈ range (sr2lagNTb lay), if sr2lagTbOK (sr2lagTbOf lay c) = true then
        ∑ z ∈ range (2 ^ sr2lagSig φ (sr2lagTbOf lay c)), h (c, z) else 0 := by
  rw [sr2latt_getD_sum]
  unfold sr2lagTups
  rw [List.map_flatMap, sr2latt_sum_flatMap, sr2latt_list_range_sum]
  refine sum_congr rfl fun c _ => ?_
  split_ifs
  · rw [List.map_map, sr2latt_list_range_sum]; rfl
  · simp

/-- Per base tuple, the `2^σ` crossing values cancel a factor `2^{-σ}`. -/
theorem sr2latt_tups_sum_pow (G : Sr2lagTb → ℝ) :
    ∑ τ ∈ range (sr2lagTups φ).length,
        (2 : ℝ)⁻¹ ^ sr2lagSig φ (sr2lagTbAt φ τ) * G (sr2lagTbAt φ τ) =
      ∑ c ∈ range (sr2lagNTb lay),
        if sr2lagTbOK (sr2lagTbOf lay c) = true then G (sr2lagTbOf lay c) else 0 := by
  have := sr2latt_tups_sum φ
    (fun cz => (2 : ℝ)⁻¹ ^ sr2lagSig φ (sr2lagTbOf lay cz.1) * G (sr2lagTbOf lay cz.1))
  simp only [sr2lagTbAt]
  rw [this]
  refine sum_congr rfl fun c _ => ?_
  split_ifs
  · show ∑ z ∈ range (2 ^ sr2lagSig φ (sr2lagTbOf lay c)),
        (2 : ℝ)⁻¹ ^ sr2lagSig φ (sr2lagTbOf lay c) * G (sr2lagTbOf lay c) = _
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
    push_cast
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]
  · rfl

end Tups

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
# Affine kind, goal 4: per-tuple moment terms (`ModSr2LayAffineKindTestsTup`)

Prefix `sr2latu`.

* Labelling facts at a digit vector: the crossing list sums to `σ(τb)` (`sr2latu_sig_sum`, needs
  `blkTy β < nTy`), its entries are the per-type counts (`sr2latu_sig_getD`), and the receiver
  count is `cR · 2^σ = 2^{UT} · NOvT · 2^{FT+OT}` (`sr2latu_cR_mul`).
* The child state of a population-`p` tuple: `R' = R₀ − σ/ℓ`, `A' = A₀`, `B' = B₀`
  (`sr2latuR0/A0/B0`, `sr2latu_child`).
* `sr2latu_npow_le`: `N^{-x/ℓ} ≤ 2^{-x}` for `N ≥ 2`, `x ≥ 0` (`ℓ = max 1 ⌊log₂ N⌋`).
* **`sr2latu_term_le`**: one moment term is at most
  `((N^{R₀} + CR₀) N^{A₀+B₀} 2^{-σ} + lMass · N^{A₀}) · 2^{-E}` when `usig = E/ℓ`,
  `cR ≤ CR₀ 2^{-σ}` and `Σ sig = σ`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Generic counting -/

theorem sr2latu_list_range_sum_nat (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i :=
  by intros; rfl

theorem sr2latu_filter_len_sum {α : Type*} (l : List α) (f : α → ℕ) (n : ℕ)
    (hf : ∀ x ∈ l, f x < n) :
    ∑ g ∈ range n, (l.filter fun x => decide (f x = g)).length = l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := hf x List.mem_cons_self
    have ih' := ih fun y hy => hf y (List.mem_cons_of_mem _ hy)
    simp only [List.filter_cons, List.length_cons]
    have : ∀ g ∈ range n, (if decide (f x = g) = true then
        (x :: l.filter fun y => decide (f y = g)) else l.filter fun y => decide (f y = g)).length =
        (if f x = g then 1 else 0) + (l.filter fun y => decide (f y = g)).length := by
      intro g _
      by_cases h : f x = g <;> simp [h, add_comm]
    rw [sum_congr rfl this, sum_add_distrib, ih', sum_ite_eq, if_pos (mem_range.2 hx)]
    ring

theorem sr2latu_filter_compl_len (n : ℕ) (P : ℕ → Bool) :
    ((List.range n).filter fun k => decide (k ∉ (List.range n).filter P)).length +
      ((List.range n).filter P).length = n := by
  have h : (List.range n).filter (fun k => decide (k ∉ (List.range n).filter P)) =
      (List.range n).filter (fun k => !P k) := by
    apply List.filter_congr
    intro k hk
    simp only [List.mem_filter, hk, true_and]
    cases P k <;> simp
  rw [h, add_comm, ← List.length_eq_length_filter_add, List.length_range]

/-! ## 2. Labelling facts -/

section Lab

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- The per-type crossing counts sum to the crossing count. -/
theorem sr2latu_sigG_sum (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (τ : Sr2lagTb) :
    ∑ g ∈ range lay.nTy, sr2lagSigG φ τ g = sr2lagSig φ τ := by
  unfold sr2lagSigG sr2lagSig
  rw [sum_add_distrib]
  congr 1
  · refine sr2latu_filter_len_sum _ (fun k => lay.blkTy ((sr2lagPos lay true false).getD k
      (0, 0, 0)).1) _ fun k hk => ?_
    have hk' : k < lay.FT := by
      unfold sr2lagCrF at hk; exact List.mem_range.1 (List.mem_filter.1 hk).1
    exact hty _ (sr2lal_posFT lay 0 0 hk').1.1
  · refine sr2latu_filter_len_sum _ (fun k => lay.blkTy ((sr2lagPos lay false false).getD k
      (0, 0, 0)).1) _ fun k hk => ?_
    have hk' : k < lay.OT := by
      unfold sr2lagCrO at hk; exact List.mem_range.1 (List.mem_filter.1 hk).1
    exact hty _ (sr2lal_posOT lay 0 0 hk').1.1

variable {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v₀ : Fin numR) (j₀ : Fin numJ)

theorem sr2latu_sig_sum (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (τ : ℕ) :
    ((sr2lagLab φ π v₀ j₀).sig τ).sum = sr2lagSig φ (sr2lagTbAt φ τ) := by
  simp only [sr2lagLab]
  rw [sr2latu_list_range_sum_nat, sr2latu_sigG_sum φ hty]

theorem sr2latu_sig_getD (τ : ℕ) {g : ℕ} (hg : g < lay.nTy) :
    ((sr2lagLab φ π v₀ j₀).sig τ).getD g 0 = sr2lagSigG φ (sr2lagTbAt φ τ) g := by
  simp only [sr2lagLab]
  rw [List.getD_eq_getElem _ _ (by simpa using hg)]
  simp

/-- The full receiver count of a base tuple. -/
def sr2latuCR0 (lay : Sr2lakLay) (numR : ℕ) : ℕ :=
  2 ^ lay.UT * sr2lagNOvT lay numR * 2 ^ (lay.FT + lay.OT)

theorem sr2latu_cR_mul (τ : ℕ) :
    (sr2lagLab φ π v₀ j₀).cR τ * 2 ^ sr2lagSig φ (sr2lagTbAt φ τ) = sr2latuCR0 lay numR := by
  simp only [sr2lagLab, sr2latuCR0, sr2lagSig]
  have h1 : (sr2lagCmF φ (sr2lagTbAt φ τ)).length + (sr2lagCrF φ (sr2lagTbAt φ τ)).length =
      lay.FT := sr2latu_filter_compl_len lay.FT _
  have h2 : (sr2lagCmO φ (sr2lagTbAt φ τ)).length + (sr2lagCrO φ (sr2lagTbAt φ τ)).length =
      lay.OT := sr2latu_filter_compl_len lay.OT _
  rw [mul_assoc, ← pow_add]
  congr 2
  omega

theorem sr2latu_cR_le (τ : ℕ) :
    (((sr2lagLab φ π v₀ j₀).cR τ : ℕ) : ℝ) ≤
      (sr2latuCR0 lay numR : ℝ) * (2 : ℝ)⁻¹ ^ sr2lagSig φ (sr2lagTbAt φ τ) := by
  rw [← sr2latu_cR_mul φ π v₀ j₀ τ]
  push_cast
  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]

end Lab

/-! ## 3. The child state and one moment term -/

section Term

variable (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (p : ℕ)

/-- `R₀ = R − t` (mixed), so that `R' = R₀ − σ/ℓ`. -/
def sr2latuR0 : ℚ := (S.st (es.map (srExchRate N))).R -
  L.mix (es.map (srExchRate N)) fun j => (L.pop j p).t
/-- `A₀ = A + r` (mixed). -/
def sr2latuA0 : ℚ := (S.st (es.map (srExchRate N))).A +
  L.mix (es.map (srExchRate N)) fun j => (L.pop j p).r
/-- `B₀ = B − y − D` (mixed). -/
def sr2latuB0 : ℚ := (S.st (es.map (srExchRate N))).B -
  L.mix (es.map (srExchRate N)) (fun j => (L.pop j p).y) -
    L.mix (es.map (srExchRate N)) fun j => (L.pop j p).D

theorem sr2latu_child (σs : List ℕ) :
    (sr2stChild S L N es σs p false).R = sr2latuR0 S L N es p - srExchRate N σs.sum ∧
      (sr2stChild S L N es σs p false).A = sr2latuA0 S L N es p ∧
      (sr2stChild S L N es σs p false).B = sr2latuB0 S L N es p := by
  simp only [sr2stChild, Sr2Lists.child, sr2latuR0, sr2latuA0, sr2latuB0, Bool.false_eq_true,
    if_false]
  refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl | ring

/-- `ℓ = max 1 ⌊log₂ N⌋` is `⌊log₂ N⌋` for `N ≥ 2`. -/
theorem sr2latu_ell_eq {N : ℕ} (hN : 2 ≤ N) :
    (max 1 (Nat.log2 N) : ℚ) = (Nat.log2 N : ℚ) ∧ 1 ≤ Nat.log2 N := by
  have h1 : 1 ≤ Nat.log2 N := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)
  refine ⟨max_eq_right (by exact_mod_cast h1), h1⟩

theorem sr2latu_npow_le {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    (N : ℝ) ^ (-(x / (Nat.log2 N : ℝ))) ≤ (2 : ℝ) ^ (-x) := by
  obtain ⟨-, h1⟩ := sr2latu_ell_eq hN
  have hm : (0 : ℝ) < (Nat.log2 N : ℝ) := by exact_mod_cast h1
  have hpow : ((2 ^ Nat.log2 N : ℕ) : ℝ) ≤ (N : ℝ) := by
    have : 2 ^ Nat.log2 N ≤ N := by
      rw [Nat.log2_eq_log_two]; exact Nat.pow_log_le_self 2 (by omega)
    exact_mod_cast this
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have key : (2 : ℝ) ^ x ≤ (N : ℝ) ^ (x / (Nat.log2 N : ℝ)) := by
    calc (2 : ℝ) ^ x = (((2 ^ Nat.log2 N : ℕ) : ℝ)) ^ (x / (Nat.log2 N : ℝ)) := by
          push_cast
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1; field_simp
      _ ≤ (N : ℝ) ^ (x / (Nat.log2 N : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hpow (div_nonneg hx hm.le)
  rw [Real.rpow_neg hN0.le, Real.rpow_neg (by norm_num)]
  exact inv_anti₀ (by positivity) key

variable {S L N es p}

/-- **One moment term.** -/
theorem sr2latu_term_le {numR numJ w nP : ℕ} (hN : 2 ≤ N) (α : ℕ) (c : Sr2Tup numR numJ w nP)
    (hp : c.pop = p) {E : ℚ} (hE : 0 ≤ E)
    (husig : L.usig N p α c.sig = E / (max 1 (Nat.log2 N) : ℚ)) {σ : ℕ} (hσ : c.sig.sum = σ)
    {CR0 : ℝ} (hcR : (c.cR : ℝ) ≤ CR0 * (2 : ℝ)⁻¹ ^ σ) :
    sr2stOmega N (sr2stChild S L N es c.sig c.pop false) c *
        (N : ℝ) ^ (-((L.usig N p α c.sig : ℚ) : ℝ)) ≤
      (((N : ℝ) ^ ((sr2latuR0 S L N es p : ℚ) : ℝ) + CR0) *
          (N : ℝ) ^ (((sr2latuA0 S L N es p + sr2latuB0 S L N es p : ℚ)) : ℝ) * (2 : ℝ)⁻¹ ^ σ +
        (c.lMass : ℝ) * (N : ℝ) ^ ((sr2latuA0 S L N es p : ℚ) : ℝ)) *
        (2 : ℝ) ^ (-((E : ℚ) : ℝ)) := by
  obtain ⟨hR, hA, hB⟩ := sr2latu_child S L N es p c.sig
  obtain ⟨hl, h1⟩ := sr2latu_ell_eq hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hm : (0 : ℝ) < (Nat.log2 N : ℝ) := by exact_mod_cast h1
  unfold sr2stOmega
  rw [hp, hR, hA, hB, husig, hσ]
  set R0 := sr2latuR0 S L N es p
  set A0 := sr2latuA0 S L N es p
  set B0 := sr2latuB0 S L N es p
  -- the usig factor
  have hU : (N : ℝ) ^ (-(((E / (max 1 (Nat.log2 N) : ℚ)) : ℚ) : ℝ)) ≤ (2 : ℝ) ^ (-((E : ℚ) : ℝ)) := by
    rw [hl]; push_cast
    exact sr2latu_npow_le hN (by exact_mod_cast hE)
  -- the row factor
  have hRr : (N : ℝ) ^ (((R0 - srExchRate N σ : ℚ)) : ℝ) ≤
      (N : ℝ) ^ ((R0 : ℚ) : ℝ) * (2 : ℝ)⁻¹ ^ σ := by
    unfold srExchRate
    rw [hl]; push_cast
    rw [sub_eq_add_neg, Real.rpow_add hN0]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := sr2latu_npow_le hN (x := (σ : ℝ)) (by positivity)
    have e : (2 : ℝ) ^ (-(σ : ℝ)) = (2 : ℝ)⁻¹ ^ σ := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
    rw [← e]
    convert this using 2
  have hmass : (c.lMass : ℝ) / (N : ℝ) ^ ((B0 : ℚ) : ℝ) * (N : ℝ) ^ (((A0 + B0 : ℚ)) : ℝ) =
      (c.lMass : ℝ) * (N : ℝ) ^ ((A0 : ℚ) : ℝ) := by
    push_cast
    rw [Real.rpow_add hN0]
    field_simp
  have hAB : 0 ≤ (N : ℝ) ^ (((A0 + B0 : ℚ)) : ℝ) := by positivity
  have hq : 0 ≤ (2 : ℝ)⁻¹ ^ σ := by positivity
  calc ((N : ℝ) ^ (((R0 - srExchRate N σ : ℚ)) : ℝ) + (c.cR : ℝ) +
          (c.lMass : ℝ) / (N : ℝ) ^ ((B0 : ℚ) : ℝ)) * (N : ℝ) ^ (((A0 + B0 : ℚ)) : ℝ) *
        (N : ℝ) ^ (-(((E / (max 1 (Nat.log2 N) : ℚ)) : ℚ) : ℝ))
      ≤ (((N : ℝ) ^ ((R0 : ℚ) : ℝ) + CR0) * (N : ℝ) ^ (((A0 + B0 : ℚ)) : ℝ) * (2 : ℝ)⁻¹ ^ σ +
          (c.lMass : ℝ) * (N : ℝ) ^ ((A0 : ℚ) : ℝ)) * (2 : ℝ) ^ (-((E : ℚ) : ℝ)) := by
        refine mul_le_mul ?_ hU (by positivity) ?_
        · rw [add_mul, hmass]
          have : ((N : ℝ) ^ (((R0 - srExchRate N σ : ℚ)) : ℝ) + (c.cR : ℝ)) *
              (N : ℝ) ^ (((A0 + B0 : ℚ)) : ℝ) ≤
              ((N : ℝ) ^ ((R0 : ℚ) : ℝ) + CR0) * (N : ℝ) ^ (((A0 + B0 : ℚ)) : ℝ) *
                (2 : ℝ)⁻¹ ^ σ := by
            rw [mul_right_comm]
            refine mul_le_mul_of_nonneg_right ?_ hAB
            rw [add_mul]; exact add_le_add hRr hcR
          linarith
        · refine add_nonneg (mul_nonneg (mul_nonneg ?_ hAB) hq) (by positivity)
          have : (0 : ℝ) ≤ (c.cR : ℝ) := by positivity
          have h0 : (0 : ℝ) ≤ (N : ℝ) ^ ((R0 : ℚ) : ℝ) := by positivity
          by_contra hneg
          push Not at hneg
          have : CR0 * (2 : ℝ)⁻¹ ^ σ < 0 := mul_neg_of_neg_of_pos (by linarith) (by positivity)
          linarith

end Term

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
# Affine kind, goal 4: the moment link (`ModSr2LayAffineKindTestsLink`)

Prefix `sr2latl`. At a digit vector `φ` where piece B's hypotheses hold (`Sr2lalHyp`, e.g. from
`sr2lal_hyp` at a good `φ`):

* `sr2latl_edge_tb`: the tuple of an edge has the edge's base tuple, which is a valid listed code;
* `sr2latl_edge_inj`: **one receiver per donor and base tuple** (piece B's `sr2lal_edge` with
  `sr2lal_pool_eq`/`sr2lal_row_eq`);
* `sr2latl_mass_le`: `Σ_{τ ∈ pop p} lMass_τ G(τb_τ) ≤ Σ_{c ∈ class p} μ(lsD, ltD) G(c)`;
* **`sr2latl_moment_le`**: the class moment is at most
  `K · Σ_{c∈p} 2^{-⌊E⌋} + N^{A₀} · Σ_{c∈p} μ(c) 2^{-⌊E⌋}` with `K = (N^{R₀} + CR₀) N^{A₀+B₀}`;
* **`sr2latl_link`**: `moment ≤ κ · T_p φ` for the class test `T_p = sr2lattCls u sr2lattW p`,
  `κ = sr2latlKap = K + N^{A₀} · max 1 μ_tot / (labS · labT)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Edge

variable {lay : Sr2lakLay} {M : ℕ} (φ : Sr2lakDig lay) {numR numI numJ w nP : ℕ}
  {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} (v₀ : Fin numR) (j₀ : Fin numJ)

/-- The frame of the affine datum at `φ`. -/
abbrev sr2latlFr (lay : Sr2lakLay) (M : ℕ) (φ : Sr2lakDig lay) (π : Fin numJ → Fin nP) :
    Sr2lcFrame numR numJ nP :=
  sr2lakfFrame (sr2lagEnt lay M φ) lay.t (sr2lagLoc' lay φ) (sr2lagPts lay φ π) π

variable (H : Sr2lalHyp lay φ (sr2lagEnt lay M φ) lay.t numR π)
include H

/-- **The tuple of an edge** carries the edge's base tuple, a valid listed code. -/
theorem sr2latl_edge_tb {x : Sr2lcEdge numR numJ nP}
    (hx : x ∈ sr2lcEdges inst π (sr2latlFr lay M φ π)) :
    (sr2lagLab φ π v₀ j₀).etup x < (sr2lagLab φ π v₀ j₀).nT ∧
      sr2lagTbAt φ ((sr2lagLab φ π v₀ j₀).etup x) =
        sr2lagTbOfPair φ x.1.val (π x.2.1).val x.2.2.1.val x.2.2.2.val ∧
      sr2lagTbCode lay (sr2lagTbOfPair φ x.1.val (π x.2.1).val x.2.2.1.val x.2.2.2.val) <
        sr2lagNTb lay ∧
      sr2lagTbOf lay (sr2lagTbCode lay
        (sr2lagTbOfPair φ x.1.val (π x.2.1).val x.2.2.1.val x.2.2.2.val)) =
        sr2lagTbOfPair φ x.1.val (π x.2.1).val x.2.2.1.val x.2.2.2.val ∧
      sr2lagTbOK (sr2lagTbOfPair φ x.1.val (π x.2.1).val x.2.2.1.val x.2.2.2.val) = true := by
  obtain ⟨hne, hus, hovs, hut, hovt, hF, hO⟩ := sr2lal_edge φ H hx
  obtain ⟨v', j, v, a⟩ := x
  simp only at hne hus hovs hut hovt hF hO ⊢
  set τ := sr2lagTbOfPair φ v'.val (π j).val v.val a.val with hτ
  have hne' : (v'.val, (π j).val) ≠ (v.val, a.val) := by
    intro h; apply hne
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨Fin.ext h.1, Fin.ext h.2⟩
  have hok := sr2lal_tbOK φ hne' hus hovs hut hovt hF hO
  obtain ⟨hcode, hclt⟩ := sr2lal_tbOfPair_code φ v'.val (π j).val v.val a.val
  have hz : sr2lagZOf φ τ v.val < 2 ^ sr2lagSig φ τ := by
    unfold sr2lagZOf sr2lagSig; exact sr2lalb_bits_lt _ _
  have hmem : (sr2lagTbCode lay τ, sr2lagZOf φ τ v.val) ∈ sr2lagTups φ :=
    sr2lal_mem_tups φ hclt (by rw [hcode]; exact hok) (by rw [hcode]; exact hz)
  obtain ⟨hlt, hTb, -⟩ := sr2lal_tups_get φ hmem
  rw [hcode] at hTb
  exact ⟨hlt, hTb, hclt, hcode, hok⟩

/-- **One receiver per donor and base tuple.** -/
theorem sr2latl_edge_inj {v' : Fin numR} {j : Fin numJ} {v₁ v₂ : Fin numR} {a₁ a₂ : Fin nP}
    (h₁ : (v', j, v₁, a₁) ∈ sr2lcEdges inst π (sr2latlFr lay M φ π))
    (h₂ : (v', j, v₂, a₂) ∈ sr2lcEdges inst π (sr2latlFr lay M φ π))
    (he : sr2lagTbOfPair φ v'.val (π j).val v₁.val a₁.val =
      sr2lagTbOfPair φ v'.val (π j).val v₂.val a₂.val) :
    v₁ = v₂ ∧ a₁ = a₂ := by
  obtain ⟨-, hus₁, hovs₁, hut₁, hovt₁, hF₁, hO₁⟩ := sr2lal_edge φ H h₁
  obtain ⟨-, hus₂, hovs₂, hut₂, hovt₂, hF₂, hO₂⟩ := sr2lal_edge φ H h₂
  simp only at hus₁ hovs₁ hut₁ hovt₁ hF₁ hO₁ hus₂ hovs₂ hut₂ hovt₂ hF₂ hO₂
  have hls : sr2lagLabS lay a₁.val = sr2lagLabS lay a₂.val := congrArg Sr2lagTb.lsR he
  have hlt : sr2lagLabT lay v₁.val = sr2lagLabT lay v₂.val := congrArg Sr2lagTb.ltR he
  have hF : ∀ β < lay.nB, ∀ p < (lay.ty β).nF, ∀ i : ℕ,
      sr2lagPhysF lay v₁.val a₁.val β p (i : ZMod 17) =
        sr2lagPhysF lay v₂.val a₂.val β p (i : ZMod 17) := by
    intro β hβ p hp i
    rw [hF₁ β hβ p hp i, hF₂ β hβ p hp i, he]
  have hO : ∀ β < lay.nB, ∀ p < (lay.ty β).nO, ∀ i : ℕ,
      sr2lagPhysO lay v₁.val a₁.val β p (i : ZMod 17) =
        sr2lagPhysO lay v₂.val a₂.val β p (i : ZMod 17) := by
    intro β hβ p hp i
    rw [hO₁ β hβ p hp i, hO₂ β hβ p hp i, he]
  have ha := sr2lal_pool_eq lay (hus₁.symm.trans hus₂) (hovs₁.symm.trans hovs₂) hls
    (fun β hβ p hp i _ _ => hF β hβ p hp i) (fun β hβ p hp i _ _ => hO β hβ p hp i)
  have hv := sr2lal_row_eq lay (hut₁.symm.trans hut₂) (hovt₁.symm.trans hovt₂) hlt
    (fun β hβ p hp i _ _ => hF β hβ p hp i) (fun β hβ p hp i _ _ => hO β hβ p hp i)
  exact ⟨Fin.ext hv, Fin.ext ha⟩

end Edge

/-! ## 2. The mass part -/

section Mass

variable {lay : Sr2lakLay} {M : ℕ} (φ : Sr2lakDig lay) {numR numI numJ w nP : ℕ}
  (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
  (v₀ : Fin numR) (j₀ : Fin numJ)

/-- The population of a tuple is the population of its base tuple. -/
theorem sr2latl_lab_pop (τ : ℕ) :
    (sr2lagLab φ π v₀ j₀).pop τ = sr2lattPop (sr2lagTbAt φ τ) := rfl

/-- **Donor sum.** For a fixed donor, the edges of a population have distinct base tuples. -/
theorem sr2latl_donor_le (H : Sr2lalHyp lay φ (sr2lagEnt lay M φ) lay.t numR π) (p : ℕ)
    (G : Sr2lagTb → ℝ) (hG : ∀ τ, 0 ≤ G τ) (v' : Fin numR) (j : Fin numJ) :
    ∑ y : Fin numR × Fin nP, (if (v', j, y.1, y.2) ∈ sr2lcEdges inst π (sr2latlFr lay M φ π) ∧
        sr2lattPop (sr2lagTbOfPair φ v'.val (π j).val y.1.val y.2.val) = p then
        G (sr2lagTbOfPair φ v'.val (π j).val y.1.val y.2.val) else 0) ≤
      ∑ c ∈ range (sr2lagNTb lay), (if sr2lattIn lay p c ∧
        (sr2lagTbOf lay c).lsD = sr2lagLabS lay (π j).val ∧
        (sr2lagTbOf lay c).ltD = sr2lagLabT lay v'.val then G (sr2lagTbOf lay c) else 0) := by
  set S := (univ : Finset (Fin numR × Fin nP)).filter fun y =>
    (v', j, y.1, y.2) ∈ sr2lcEdges inst π (sr2latlFr lay M φ π) ∧
      sr2lattPop (sr2lagTbOfPair φ v'.val (π j).val y.1.val y.2.val) = p with hS
  set code : Fin numR × Fin nP → ℕ := fun y =>
    sr2lagTbCode lay (sr2lagTbOfPair φ v'.val (π j).val y.1.val y.2.val) with hcode
  set T := (range (sr2lagNTb lay)).filter fun c => sr2lattIn lay p c ∧
    (sr2lagTbOf lay c).lsD = sr2lagLabS lay (π j).val ∧
    (sr2lagTbOf lay c).ltD = sr2lagLabT lay v'.val with hT
  rw [← sum_filter, ← sum_filter]
  have hinj : Set.InjOn code S := by
    intro y₁ hy₁ y₂ hy₂ hc
    simp only [hS, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hy₁ hy₂
    have e₁ := (sr2latl_edge_tb φ v' j H hy₁.1).2.2.2.1
    have e₂ := (sr2latl_edge_tb φ v' j H hy₂.1).2.2.2.1
    simp only at e₁ e₂
    have he : sr2lagTbOfPair φ v'.val (π j).val y₁.1.val y₁.2.val =
        sr2lagTbOfPair φ v'.val (π j).val y₂.1.val y₂.2.val := by
      rw [← e₁, ← e₂]; exact congrArg (sr2lagTbOf lay) hc
    obtain ⟨h1, h2⟩ := sr2latl_edge_inj φ H hy₁.1 hy₂.1 he
    exact Prod.ext h1 h2
  have hsub : S.image code ⊆ T := by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hc
    simp only [hS, mem_filter, mem_univ, true_and] at hy
    obtain ⟨-, -, hlt, hcd, hok⟩ := sr2latl_edge_tb φ v' j H hy.1
    simp only at hlt hcd hok
    rw [hT, mem_filter, mem_range]
    unfold sr2lattIn
    refine ⟨hlt, ⟨?_, ?_⟩, ?_, ?_⟩
    · show sr2lagTbOK (sr2lagTbOf lay (sr2lagTbCode lay _)) = true; rw [hcd]; exact hok
    · show sr2lattPop (sr2lagTbOf lay (sr2lagTbCode lay _)) = p; rw [hcd]; exact hy.2
    · show (sr2lagTbOf lay (sr2lagTbCode lay _)).lsD = _; rw [hcd]; rfl
    · show (sr2lagTbOf lay (sr2lagTbCode lay _)).ltD = _; rw [hcd]; rfl
  calc ∑ y ∈ S, G (sr2lagTbOfPair φ v'.val (π j).val y.1.val y.2.val)
      = ∑ y ∈ S, G (sr2lagTbOf lay (code y)) := by
        refine sum_congr rfl fun y hy => ?_
        simp only [hS, mem_filter, mem_univ, true_and] at hy
        rw [(sr2latl_edge_tb φ v' j H hy.1).2.2.2.1]
    _ = ∑ c ∈ S.image code, G (sr2lagTbOf lay c) := (sum_image (f := fun c => G (sr2lagTbOf lay c)) hinj).symm
    _ ≤ ∑ c ∈ T, G (sr2lagTbOf lay c) :=
        sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => hG _

/-- **The mass part of the moment.** -/
theorem sr2latl_mass_le (H : Sr2lalHyp lay φ (sr2lagEnt lay M φ) lay.t numR π)
    (hdec : ∀ j₁ j₂ : Fin numJ, π j₁ = π j₂ → j₁.val / nP = j₂.val / nP → j₁ = j₂) (p : ℕ)
    (G : Sr2lagTb → ℝ) (hG : ∀ τ, 0 ≤ G τ) :
    ∑ τ ∈ range (sr2lagLab φ π v₀ j₀).nT,
        (if (sr2lagLab φ π v₀ j₀).pop τ = p then
          ((sr2lvtTup inst π (sr2latlFr lay M φ π) rd sr2lcξ0 (sr2lagLab φ π v₀ j₀) τ).lMass : ℝ) *
            G (sr2lagTbAt φ τ) else 0) ≤
      ∑ c ∈ range (sr2lagNTb lay), (if sr2lattIn lay p c then
        (sr2lattMu lay inst π (sr2lagTbOf lay c).lsD (sr2lagTbOf lay c).ltD : ℝ) *
          G (sr2lagTbOf lay c) else 0) := by
  obtain ⟨hlab, hrp⟩ := sr2lal_labOK φ inst π v₀ j₀ H hdec
  set E := sr2lcEdges inst π (sr2latlFr lay M φ π) with hE
  set lab := sr2lagLab φ π v₀ j₀ with hlabdef
  -- Step 1: expand lMass and swap
  have h1 : ∀ τ ∈ range lab.nT, (if lab.pop τ = p then
      ((sr2lvtTup inst π (sr2latlFr lay M φ π) rd sr2lcξ0 lab τ).lMass : ℝ) * G (sr2lagTbAt φ τ)
        else 0) = ∑ x ∈ E, (if lab.etup x = τ ∧ lab.pop τ = p then
          ((inst.L x.1 x.2.1).card : ℝ) * G (sr2lagTbAt φ τ) else 0) := by
    intro τ _
    rw [sr2lvkdt_lMass inst π _ rd sr2lcξ0 lab hlab hrp τ]
    push_cast
    split_ifs with hp
    · rw [sum_mul, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : lab.etup x = τ <;> simp [hx, hp]
    · exact (sum_eq_zero fun x _ => by simp [hp]).symm
  rw [sum_congr rfl h1, sum_comm]
  -- Step 2: per edge, only `τ = etup x`
  have h2 : ∀ x ∈ E, ∑ τ ∈ range lab.nT, (if lab.etup x = τ ∧ lab.pop τ = p then
      ((inst.L x.1 x.2.1).card : ℝ) * G (sr2lagTbAt φ τ) else 0) =
      if (x ∈ E ∧ sr2lattPop (sr2lagTbOfPair φ x.1.val (π x.2.1).val x.2.2.1.val x.2.2.2.val) = p)
      then ((inst.L x.1 x.2.1).card : ℝ) *
        G (sr2lagTbOfPair φ x.1.val (π x.2.1).val x.2.2.1.val x.2.2.2.val) else 0 := by
    intro x hx
    obtain ⟨hlt, hTb, -⟩ := sr2latl_edge_tb φ v₀ j₀ H hx
    have : ∀ τ ∈ range lab.nT, (if lab.etup x = τ ∧ lab.pop τ = p then
        ((inst.L x.1 x.2.1).card : ℝ) * G (sr2lagTbAt φ τ) else 0) =
        if lab.etup x = τ then (if lab.pop (lab.etup x) = p then
          ((inst.L x.1 x.2.1).card : ℝ) * G (sr2lagTbAt φ (lab.etup x)) else 0) else 0 := by
      intro τ _
      by_cases h : lab.etup x = τ
      · subst h; simp
      · simp [h]
    rw [sum_congr rfl this, sum_ite_eq, if_pos (mem_range.2 hlt)]
    rw [sr2latl_lab_pop, hTb]
    simp [hx]
  rw [sum_congr rfl h2]
  -- Step 3: group by donor
  have h3 : ∑ x ∈ E, (if (x ∈ E ∧ sr2lattPop (sr2lagTbOfPair φ x.1.val (π x.2.1).val x.2.2.1.val
      x.2.2.2.val) = p) then ((inst.L x.1 x.2.1).card : ℝ) *
        G (sr2lagTbOfPair φ x.1.val (π x.2.1).val x.2.2.1.val x.2.2.2.val) else 0) =
      ∑ v' : Fin numR, ∑ j : Fin numJ, ((inst.L v' j).card : ℝ) *
        ∑ y : Fin numR × Fin nP, (if (v', j, y.1, y.2) ∈ E ∧
          sr2lattPop (sr2lagTbOfPair φ v'.val (π j).val y.1.val y.2.val) = p then
          G (sr2lagTbOfPair φ v'.val (π j).val y.1.val y.2.val) else 0) := by
    rw [sum_subset (subset_univ E) (fun x _ hx => by simp [hx])]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun v' _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  rw [h3]
  -- Step 4: donor bound, then regroup by code
  calc ∑ v' : Fin numR, ∑ j : Fin numJ, ((inst.L v' j).card : ℝ) *
        ∑ y : Fin numR × Fin nP, (if (v', j, y.1, y.2) ∈ E ∧
          sr2lattPop (sr2lagTbOfPair φ v'.val (π j).val y.1.val y.2.val) = p then
          G (sr2lagTbOfPair φ v'.val (π j).val y.1.val y.2.val) else 0)
      ≤ ∑ v' : Fin numR, ∑ j : Fin numJ, ((inst.L v' j).card : ℝ) *
          ∑ c ∈ range (sr2lagNTb lay), (if sr2lattIn lay p c ∧
            (sr2lagTbOf lay c).lsD = sr2lagLabS lay (π j).val ∧
            (sr2lagTbOf lay c).ltD = sr2lagLabT lay v'.val then G (sr2lagTbOf lay c) else 0) :=
        sum_le_sum fun v' _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (sr2latl_donor_le φ inst π H p G hG v' j) (by positivity)
    _ = ∑ c ∈ range (sr2lagNTb lay), (if sr2lattIn lay p c then
          (sr2lattMu lay inst π (sr2lagTbOf lay c).lsD (sr2lagTbOf lay c).ltD : ℝ) *
            G (sr2lagTbOf lay c) else 0) := by
        set f : ℕ → Fin numR → Fin numJ → ℝ := fun c v' j =>
          if sr2lattIn lay p c ∧ (sr2lagTbOf lay c).lsD = sr2lagLabS lay (π j).val ∧
            (sr2lagTbOf lay c).ltD = sr2lagLabT lay v'.val then
            ((inst.L v' j).card : ℝ) * G (sr2lagTbOf lay c) else 0 with hf
        have e1 : ∀ (v' : Fin numR) (j : Fin numJ), ((inst.L v' j).card : ℝ) *
            ∑ c ∈ range (sr2lagNTb lay), (if sr2lattIn lay p c ∧
              (sr2lagTbOf lay c).lsD = sr2lagLabS lay (π j).val ∧
              (sr2lagTbOf lay c).ltD = sr2lagLabT lay v'.val then G (sr2lagTbOf lay c) else 0) =
            ∑ c ∈ range (sr2lagNTb lay), f c v' j := by
          intro v' j
          rw [mul_sum]
          refine sum_congr rfl fun c _ => ?_
          simp only [hf]
          split_ifs <;> simp
        have e2 : ∀ c ∈ range (sr2lagNTb lay), (if sr2lattIn lay p c then
            (sr2lattMu lay inst π (sr2lagTbOf lay c).lsD (sr2lagTbOf lay c).ltD : ℝ) *
              G (sr2lagTbOf lay c) else 0) = ∑ v' : Fin numR, ∑ j : Fin numJ, f c v' j := by
          intro c _
          by_cases hIn : sr2lattIn lay p c
          · rw [if_pos hIn]
            unfold sr2lattMu
            push_cast
            rw [sum_mul]
            refine sum_congr rfl fun v' _ => ?_
            rw [sum_mul]
            refine sum_congr rfl fun j _ => ?_
            simp only [hf]
            by_cases h : (sr2lagTbOf lay c).lsD = sr2lagLabS lay (π j).val ∧
                (sr2lagTbOf lay c).ltD = sr2lagLabT lay v'.val
            · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos ⟨hIn, h⟩]
            · rw [if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), if_neg (fun h' => h h'.2),
                zero_mul]
          · rw [if_neg hIn]
            symm
            exact sum_eq_zero fun v' _ => sum_eq_zero fun j _ => by simp [hf, hIn]
        rw [sum_congr rfl e2]
        simp_rw [e1]
        calc ∑ v' : Fin numR, ∑ j : Fin numJ, ∑ c ∈ range (sr2lagNTb lay), f c v' j
            = ∑ v' : Fin numR, ∑ c ∈ range (sr2lagNTb lay), ∑ j : Fin numJ, f c v' j :=
              sum_congr rfl fun v' _ => sum_comm
          _ = _ := sum_comm

end Mass

/-! ## 3. Assembly -/

theorem sr2latl_filter_map_sum {α : Type*} (l : List α) (P : α → Bool) (f : α → ℝ) :
    ((l.filter P).map f).sum = (l.map fun x => if P x then f x else 0).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : P x
    · simp [List.filter_cons, h, ih]
    · simp [List.filter_cons, h, ih]

section Assembly

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {N : ℕ} {es : List ℕ}
  {lay : Sr2lakLay} {M : ℕ} (φ : Sr2lakDig lay) {numR numI numJ w nP : ℕ}
  (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
  (v₀ : Fin numR) (j₀ : Fin numJ)

/-- The tuple constant `K = (N^{R₀} + CR₀) N^{A₀+B₀}`. -/
noncomputable def sr2latlK (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (p : ℕ)
    (lay : Sr2lakLay) (numR : ℕ) : ℝ :=
  ((N : ℝ) ^ ((sr2latuR0 S L N es p : ℚ) : ℝ) + (sr2latuCR0 lay numR : ℝ)) *
    (N : ℝ) ^ (((sr2latuA0 S L N es p + sr2latuB0 S L N es p : ℚ)) : ℝ)

/-- **The link constant** `κ = K + N^{A₀} · max 1 μ_tot / (labS · labT)`. -/
noncomputable def sr2latlKap (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (p : ℕ)
    (lay : Sr2lakLay) {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w) : ℝ :=
  sr2latlK S L N es p lay numR + (N : ℝ) ^ ((sr2latuA0 S L N es p : ℚ) : ℝ) *
    ((max 1 (sr2lattMuTot inst) : ℕ) : ℝ) / ((lay.labS * lay.labT : ℕ) : ℝ)

/-- `usig` of a tuple is the class exponent over `ℓ`. -/
theorem sr2latl_usig {p α : ℕ} (u : ℕ → ℚ) (hnb : L.nb = lay.nTy)
    (hu : ∀ j : Fin L.nb, (L.alt j p α).u = u j.val) (τ : ℕ) :
    L.usig N p α ((sr2lagLab φ π v₀ j₀).sig τ) =
      sr2lattExp u φ (sr2lagTbAt φ τ) / (max 1 (Nat.log2 N) : ℚ) := by
  unfold Sr2LaySpec.usig sr2lattExp
  rw [Finset.sum_div]
  have : ∀ j : Fin L.nb, (L.alt j p α).u * srExchRate N (((sr2lagLab φ π v₀ j₀).sig τ).getD j 0) =
      (fun g => u g * (sr2lagSigG φ (sr2lagTbAt φ τ) g : ℚ) / (max 1 (Nat.log2 N) : ℚ)) j.val := by
    intro j
    rw [hu j, sr2latu_sig_getD φ π v₀ j₀ τ (hnb ▸ j.isLt)]
    unfold srExchRate; ring
  rw [Fintype.sum_congr _ _ this, Fin.sum_univ_eq_sum_range
    (fun g => u g * (sr2lagSigG φ (sr2lagTbAt φ τ) g : ℚ) / (max 1 (Nat.log2 N) : ℚ)), hnb]

theorem sr2latl_exp_nonneg (u : ℕ → ℚ) (hu0 : ∀ g, 0 ≤ u g) (τ : Sr2lagTb) :
    0 ≤ sr2lattExp u φ τ :=
  sum_nonneg fun g _ => mul_nonneg (hu0 g) (by positivity)

/-- **The class moment** is at most `K Σ_{c∈p} 2^{-⌊E⌋} + N^{A₀} Σ_{c∈p} μ(c) 2^{-⌊E⌋}`. -/
theorem sr2latl_moment_le (H : Sr2lalHyp lay φ (sr2lagEnt lay M φ) lay.t numR π)
    (hdec : ∀ j₁ j₂ : Fin numJ, π j₁ = π j₂ → j₁.val / nP = j₂.val / nP → j₁ = j₂)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (hN : 2 ≤ N) (p α : ℕ) (u : ℕ → ℚ)
    (hu0 : ∀ g, 0 ≤ u g) (hnb : L.nb = lay.nTy) (hu : ∀ j : Fin L.nb, (L.alt j p α).u = u j.val) :
    sr2lcMoment S L N es (sr2lvtTups inst π (sr2latlFr lay M φ π) rd sr2lcξ0
        (sr2lagLab φ π v₀ j₀)) p α ≤
      sr2latlK S L N es p lay numR * ∑ c ∈ range (sr2lagNTb lay),
          (if sr2lattIn lay p c then ((sr2lattF u φ (sr2lagTbOf lay c) : ℚ) : ℝ) else 0) +
        (N : ℝ) ^ ((sr2latuA0 S L N es p : ℚ) : ℝ) * ∑ c ∈ range (sr2lagNTb lay),
          (if sr2lattIn lay p c then
            (sr2lattMu lay inst π (sr2lagTbOf lay c).lsD (sr2lagTbOf lay c).ltD : ℝ) *
              ((sr2lattF u φ (sr2lagTbOf lay c) : ℚ) : ℝ) else 0) := by
  set lab := sr2lagLab φ π v₀ j₀ with hlab
  set Fr := sr2latlFr lay M φ π (numR := numR)
  set Fq : Sr2lagTb → ℝ := fun τb => ((sr2lattF u φ τb : ℚ) : ℝ) with hFq
  have hF0 : ∀ τb, 0 ≤ Fq τb := fun τb => by simp only [hFq]; exact_mod_cast (sr2lattF_pos u φ τb).le
  set K := sr2latlK S L N es p lay numR
  set NA := (N : ℝ) ^ ((sr2latuA0 S L N es p : ℚ) : ℝ)
  -- 1. the moment as a range sum
  have h1 : sr2lcMoment S L N es (sr2lvtTups inst π Fr rd sr2lcξ0 lab) p α =
      ∑ τ ∈ range lab.nT, (if lab.pop τ = p then
        sr2stOmega N (sr2stChild S L N es (lab.sig τ) (lab.pop τ) false)
            (sr2lvtTup inst π Fr rd sr2lcξ0 lab τ) *
          (N : ℝ) ^ (-((L.usig N p α (lab.sig τ) : ℚ) : ℝ)) else 0) := by
    unfold sr2lcMoment sr2lvtTups
    rw [sr2latl_filter_map_sum, List.map_map, sr2latt_list_range_sum]
    refine sum_congr rfl fun τ _ => ?_
    simp only [Function.comp, decide_eq_true_eq]
    rfl
  -- 2. per tuple
  have h2 : ∀ τ ∈ range lab.nT, (if lab.pop τ = p then
      sr2stOmega N (sr2stChild S L N es (lab.sig τ) (lab.pop τ) false)
          (sr2lvtTup inst π Fr rd sr2lcξ0 lab τ) *
        (N : ℝ) ^ (-((L.usig N p α (lab.sig τ) : ℚ) : ℝ)) else 0) ≤
      K * ((2 : ℝ)⁻¹ ^ sr2lagSig φ (sr2lagTbAt φ τ) *
          (if sr2lattPop (sr2lagTbAt φ τ) = p then Fq (sr2lagTbAt φ τ) else 0)) +
        NA * (if lab.pop τ = p then
          ((sr2lvtTup inst π Fr rd sr2lcξ0 lab τ).lMass : ℝ) * Fq (sr2lagTbAt φ τ) else 0) := by
    intro τ _
    by_cases hp : lab.pop τ = p
    · have hp' : sr2lattPop (sr2lagTbAt φ τ) = p := hp
      rw [if_pos hp, if_pos hp', if_pos hp]
      have ht := sr2latu_term_le (S := S) (L := L) (es := es) hN α
        (sr2lvtTup inst π Fr rd sr2lcξ0 lab τ) hp
        (sr2latl_exp_nonneg φ u hu0 (sr2lagTbAt φ τ)) (sr2latl_usig φ π v₀ j₀ u hnb hu τ)
        (sr2latu_sig_sum φ π v₀ j₀ hty τ) (sr2latu_cR_le φ π v₀ j₀ τ)
      refine ht.trans ?_
      have hE := sr2latt_rpow_le_F u φ (sr2lagTbAt φ τ)
      have hX : 0 ≤ ((N : ℝ) ^ ((sr2latuR0 S L N es p : ℚ) : ℝ) + (sr2latuCR0 lay numR : ℝ)) *
          (N : ℝ) ^ (((sr2latuA0 S L N es p + sr2latuB0 S L N es p : ℚ)) : ℝ) *
            (2 : ℝ)⁻¹ ^ sr2lagSig φ (sr2lagTbAt φ τ) +
          ((sr2lvtTup inst π Fr rd sr2lcξ0 lab τ).lMass : ℝ) * NA := by positivity
      calc _ ≤ (((N : ℝ) ^ ((sr2latuR0 S L N es p : ℚ) : ℝ) + (sr2latuCR0 lay numR : ℝ)) *
            (N : ℝ) ^ (((sr2latuA0 S L N es p + sr2latuB0 S L N es p : ℚ)) : ℝ) *
              (2 : ℝ)⁻¹ ^ sr2lagSig φ (sr2lagTbAt φ τ) +
            ((sr2lvtTup inst π Fr rd sr2lcξ0 lab τ).lMass : ℝ) * NA) * Fq (sr2lagTbAt φ τ) :=
            mul_le_mul_of_nonneg_left hE hX
        _ = _ := by simp only [K, sr2latlK]; ring
    · rw [if_neg hp, if_neg (show ¬ sr2lattPop (sr2lagTbAt φ τ) = p from hp), if_neg hp]
      simp
  rw [h1]
  refine (sum_le_sum h2).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · congr 1
    have := sr2latt_tups_sum_pow φ (fun τb => if sr2lattPop τb = p then Fq τb else 0)
    rw [show lab.nT = (sr2lagTups φ).length from rfl, this]
    refine sum_congr rfl fun c _ => ?_
    unfold sr2lattIn
    by_cases h1 : sr2lagTbOK (sr2lagTbOf lay c) = true <;>
      by_cases h2 : sr2lattPop (sr2lagTbOf lay c) = p <;> simp [h1, h2, hFq]
  · exact sr2latl_mass_le φ inst π rd v₀ j₀ H hdec p Fq hF0

/-- **The moment link**: `moment ≤ κ · T_p φ` for the class test with the mass weight. -/
theorem sr2latl_link (H : Sr2lalHyp lay φ (sr2lagEnt lay M φ) lay.t numR π)
    (hdec : ∀ j₁ j₂ : Fin numJ, π j₁ = π j₂ → j₁.val / nP = j₂.val / nP → j₁ = j₂)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (hN : 2 ≤ N) (p α : ℕ) (u : ℕ → ℚ)
    (hu0 : ∀ g, 0 ≤ u g) (hnb : L.nb = lay.nTy) (hu : ∀ j : Fin L.nb, (L.alt j p α).u = u j.val) :
    sr2lcMoment S L N es (sr2lvtTups inst π (sr2latlFr lay M φ π) rd sr2lcξ0
        (sr2lagLab φ π v₀ j₀)) p α ≤
      sr2latlKap S L N es p lay inst * ((sr2lattCls u (sr2lattW lay inst π) p φ : ℚ) : ℝ) := by
  refine (sr2latl_moment_le φ inst π rd v₀ j₀ H hdec hty hN p α u hu0 hnb hu).trans ?_
  set K := sr2latlK S L N es p lay numR with hKdef
  set NA := (N : ℝ) ^ ((sr2latuA0 S L N es p : ℚ) : ℝ) with hNA
  set ST := ((lay.labS * lay.labT : ℕ) : ℝ) with hSTdef
  set m := ((max 1 (sr2lattMuTot inst) : ℕ) : ℝ) with hmdef
  have hST : (0 : ℝ) < ST := by
    have := sr2lalb_labS_pos lay; have := sr2lalb_labT_pos lay; simp only [hSTdef]; positivity
  have hm : (0 : ℝ) < m := by
    have : 0 < max 1 (sr2lattMuTot inst) := lt_of_lt_of_le one_pos (le_max_left _ _)
    simp only [hmdef]; exact_mod_cast this
  have hK : 0 ≤ K := by simp only [hKdef]; unfold sr2latlK; positivity
  have hNA0 : 0 ≤ NA := by simp only [hNA]; positivity
  have hKap : sr2latlKap S L N es p lay inst = K + NA * m / ST := rfl
  have hCls : ((sr2lattCls u (sr2lattW lay inst π) p φ : ℚ) : ℝ) = ∑ c ∈ range (sr2lagNTb lay),
      (if sr2lattIn lay p c then (1 + ST *
        (sr2lattMu lay inst π (sr2lagTbOf lay c).lsD (sr2lagTbOf lay c).ltD : ℝ) / m) *
          ((sr2lattF u φ (sr2lagTbOf lay c) : ℚ) : ℝ) else 0) := by
    unfold sr2lattCls
    push_cast
    refine sum_congr rfl fun c _ => ?_
    split_ifs
    · unfold sr2lattW; simp only [hSTdef, hmdef]; push_cast; ring
    · simp
  rw [hKap, hCls, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  split_ifs with hIn
  · set Fc := ((sr2lattF u φ (sr2lagTbOf lay c) : ℚ) : ℝ)
    have hFc : 0 ≤ Fc := by simp only [Fc]; exact_mod_cast (sr2lattF_pos u φ _).le
    set μc := (sr2lattMu lay inst π (sr2lagTbOf lay c).lsD (sr2lagTbOf lay c).ltD : ℝ)
    have hμ : 0 ≤ μc := by positivity
    have e : (K + NA * m / ST) * ((1 + ST * μc / m) * Fc) = K * Fc + NA * (μc * Fc) +
        (K * (ST * μc / m) * Fc + NA * m / ST * Fc) := by
      field_simp; ring
    rw [e]
    have : 0 ≤ K * (ST * μc / m) * Fc + NA * m / ST * Fc := by positivity
    linarith
  · simp

end Assembly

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
# Affine per-tuple moments: the seed decoder is uniform (`ModSr2LayAffineKindMomTupDec`)

The digit vector `φ : Fin N → Fin R` is uniform. A decoded object that reads digits at
distinct indices `ι i`, each modulo a range `r_i ∣ R`, is uniform over `Π_i Fin r_i`
(`sr2ltd_digit_mean`). Specialisations to `ZMod 17` entries (`sr2ltd_digit_mean17`): the
entries `E`, `P`, `T` of `ModSr2LayAffineKindGeo` read `digit % 17` at pairwise distinct
indices below `sr2lagND` (`sr2ltd_E_idx_lt`, …), so `E` is a uniform `mF × dX` matrix,
`P_β` are uniform independent `ρ_β × dIn` matrices and `T` is a uniform `SP × dX` matrix.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

/-- Residues modulo `r ∣ R` are equidistributed on `Fin R`. -/
theorem sr2ltd_mod_card {R r : ℕ} (hr : 0 < r) (hrR : r ∣ R) (a : Fin r) :
    (univ.filter fun x : Fin R => x.val % r = a.val).card = R / r := by
  obtain ⟨k, rfl⟩ := hrR
  rw [Nat.mul_div_cancel_left _ hr]
  have hlt : ∀ b : Fin k, a.val + r * b.val < r * k := fun b => by
    have := a.2; have := b.2
    calc a.val + r * b.val < r + r * b.val := by omega
      _ = r * (b.val + 1) := by ring
      _ ≤ r * k := Nat.mul_le_mul_left _ (by omega)
  have h := Finset.card_bij (s := (univ : Finset (Fin k)))
    (t := univ.filter fun x : Fin (r * k) => x.val % r = a.val)
    (fun b _ => ⟨a.val + r * b.val, hlt b⟩)
    (fun b _ => by
      simp only [mem_filter, mem_univ, true_and]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.2])
    (fun b₁ _ b₂ _ h => by
      have h' := congrArg Fin.val h
      simp only at h'
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hr (by omega)))
    (fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx
      have hx2 : x.val / r < k := by
        exact (Nat.div_lt_iff_lt_mul hr).2 (lt_of_lt_of_eq x.2 (mul_comm r k))
      refine ⟨⟨x.val / r, hx2⟩, mem_univ _, Fin.ext ?_⟩
      simp only
      have := Nat.mod_add_div x.val r
      omega)
  rw [← h, card_univ, Fintype.card_fin]

/-- **Coordinatewise residues**: `Σ_ψ G(ψ mod r) = (Π_i R / r_i) Σ_v G v`. -/
theorem sr2ltd_mod_sum {R n : ℕ} (r : Fin n → ℕ) (hr : ∀ i, 0 < r i) (hrR : ∀ i, r i ∣ R)
    (G : ((i : Fin n) → Fin (r i)) → ℝ) :
    ∑ ψ : Fin n → Fin R, G (fun i => ⟨(ψ i).val % r i, Nat.mod_lt _ (hr i)⟩) =
      (∏ i, ((R / r i : ℕ) : ℝ)) * ∑ v, G v := by
  set m : (Fin n → Fin R) → ((i : Fin n) → Fin (r i)) :=
    fun ψ i => ⟨(ψ i).val % r i, Nat.mod_lt _ (hr i)⟩ with hm
  rw [← Finset.sum_fiberwise (univ : Finset (Fin n → Fin R)) m (fun ψ => G (m ψ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl fun ψ hψ => by rw [(Finset.mem_filter.mp hψ).2], sum_const,
    nsmul_eq_mul]
  congr 1
  have hfib : (univ.filter fun ψ => m ψ = v) =
      Fintype.piFinset fun i => univ.filter fun x : Fin R => x.val % r i = (v i).val := by
    ext ψ
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, hm, funext_iff, Fin.ext_iff]
  rw [hfib, Fintype.card_piFinset]
  push_cast
  exact Finset.prod_congr rfl fun i _ => by rw [sr2ltd_mod_card (hr i) (hrR i)]

/-- **The digit decoder is uniform**: digits at distinct indices `ι i`, read modulo `r_i ∣ R`. -/
theorem sr2ltd_digit_mean {N R n : ℕ} (hR : 0 < R) (ι : Fin n → Fin N) (hι : Function.Injective ι)
    (r : Fin n → ℕ) (hr : ∀ i, 0 < r i) (hrR : ∀ i, r i ∣ R)
    (G : ((i : Fin n) → Fin (r i)) → ℝ) :
    (∑ φ : Fin N → Fin R, G (fun i => ⟨(φ (ι i)).val % r i, Nat.mod_lt _ (hr i)⟩)) /
        (R : ℝ) ^ N = (∑ v, G v) / ∏ i, (r i : ℝ) := by
  classical
  set p : Fin N → Prop := fun j => j ∈ Set.range ι with hp
  let e := Equiv.piEquivPiSubtypeProd p (fun _ => Fin R)
  let eι : Fin n ≃ {j // p j} := Equiv.ofInjective ι hι
  have hsum : ∑ φ : Fin N → Fin R, G (fun i => ⟨(φ (ι i)).val % r i, Nat.mod_lt _ (hr i)⟩) =
      ∑ a : {j // p j} → Fin R, ∑ _b : {j // ¬ p j} → Fin R,
        G (fun i => ⟨(a (eι i)).val % r i, Nat.mod_lt _ (hr i)⟩) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    funext i
    have hpi : p (ι i) := ⟨i, rfl⟩
    simp only [e, Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos hpi]
    rfl
  rw [hsum]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hre : ∑ a : {j // p j} → Fin R, G (fun i => ⟨(a (eι i)).val % r i, Nat.mod_lt _ (hr i)⟩) =
      ∑ ψ : Fin n → Fin R, G (fun i => ⟨(ψ i).val % r i, Nat.mod_lt _ (hr i)⟩) :=
    Fintype.sum_equiv (Equiv.arrowCongr eι.symm (Equiv.refl (Fin R))) _ _ fun a => rfl
  rw [hre, sr2ltd_mod_sum r hr hrR G]
  -- counting
  have hcardp : Fintype.card {j // p j} = n := by
    exact (Fintype.card_congr eι.symm).trans (Fintype.card_fin n)
  have hcardnp : Fintype.card {j // ¬ p j} = N - n := by
    rw [Fintype.card_subtype_compl, hcardp, Fintype.card_fin]
  have hnN : n ≤ N := by
    have := Fintype.card_le_of_injective ι hι; simpa using this
  rw [Fintype.card_fun, hcardnp, Fintype.card_fin]
  have hprod : (∏ i, ((R / r i : ℕ) : ℝ)) * ∏ i, (r i : ℝ) = (R : ℝ) ^ n := by
    rw [← Finset.prod_mul_distrib]
    rw [show (R : ℝ) ^ n = ∏ _i : Fin n, (R : ℝ) by simp]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Nat.cast_mul, Nat.div_mul_cancel (hrR i)]
  have hRp : (0 : ℝ) < R := by exact_mod_cast hR
  have hrp : (0 : ℝ) < ∏ i, (r i : ℝ) := Finset.prod_pos fun i _ => by exact_mod_cast hr i
  rw [div_eq_div_iff (by positivity) hrp.ne']
  push_cast
  calc (R : ℝ) ^ (N - n) * ((∏ i, ((R / r i : ℕ) : ℝ)) * ∑ v, G v) * ∏ i, (r i : ℝ)
      = (R : ℝ) ^ (N - n) * ((∏ i, ((R / r i : ℕ) : ℝ)) * ∏ i, (r i : ℝ)) * ∑ v, G v := by ring
    _ = (∑ v, G v) * (R : ℝ) ^ N := by
        rw [hprod, ← pow_add, Nat.sub_add_cancel hnN]; ring

/-- `Fin 17 ≃ ZMod 17` reading. -/
theorem sr2ltd_digit_mean17 {N R n : ℕ} (hR : 0 < R) (h17 : 17 ∣ R) (ι : Fin n → Fin N)
    (hι : Function.Injective ι) (G : (Fin n → ZMod 17) → ℝ) :
    (∑ φ : Fin N → Fin R, G (fun i => (((φ (ι i)).val % 17 : ℕ) : ZMod 17))) / (R : ℝ) ^ N =
      (∑ v : Fin n → ZMod 17, G v) / (17 : ℝ) ^ n := by
  have h := sr2ltd_digit_mean hR ι hι (fun _ => 17) (fun _ => by norm_num) (fun _ => h17)
    (fun v => G (fun i => ((v i : Fin 17) : ZMod 17)))
  simp only [prod_const, card_univ, Fintype.card_fin] at h
  push_cast at h
  convert h using 2
  · refine Finset.sum_congr rfl fun φ _ => ?_
    congr 1; funext i
    apply Fin.ext
    show ((((φ (ι i)).val % 17 : ℕ) : ZMod 17)).val = (φ (ι i)).val % 17
    rw [ZMod.val_natCast, Nat.mod_mod]
  · rfl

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
# Affine per-tuple moments: `hE_X` in the concrete digits (`ModSr2LayAffineKindMomTupK`)

At the concrete geometry (`ModSr2LayAffineKindGeo`), `PF = E` reads the digits `0 … mF·dX − 1`
modulo `17` (`sr2lagE φ s i = digit (s·dX + i) % 17`), so over uniform digits `E` is a uniform
`mF × dX` matrix (`sr2ltk_PF_eq`, `ModSr2LayAffineKindMomTupDec`). Hence
`sr2ltk_fixFracX_mean_eq`: the digit mean of `srPrime17FixFracX (sr2lagPF φ) _ _` is exactly
`(17^{dX} − 1) φ^{mF}` (`sr2lkm_fixFracX_mean_eq`), whatever `PFO`, `PO` are.

**`hE_K` is different.** `PO k` at omitted site `(β, q)` is `Σ_r Lt_β(q, ap+tp+nJ+r) (P_β^z k)_r`:
the random part `P_β^z k` is uniform in `F₁₇^{ρ_β}` (independent over blocks) for `k ≠ 0`, but
`PO` itself is the constant table `Lt_β` applied to it, not a matrix with uniform in-block
entries, so `sr2lkb_fixFrac*` do not apply. Its mean is
`Σ_{k ≠ 0} Π_β 17^{-ρ_β} Σ_p |Fix(Lt_β(0,p))| / 2^{17 nO_β}`, bounded by the local orbit
selection `sr2lktSelOrb` (`ModSr2LayAffineKindMomTupSel`).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

section HX

variable {lay : Sr2lakLay}

theorem sr2ltk_rad_pos (lay : Sr2lakLay) : 0 < sr2lagRad lay := by
  unfold sr2lagRad; exact Nat.mul_pos (by norm_num) (Nat.factorial_pos _)

theorem sr2ltk_17_dvd_rad (lay : Sr2lakLay) : 17 ∣ sr2lagRad lay := by
  unfold sr2lagRad; exact Dvd.dvd.mul_right (by norm_num) _

theorem sr2ltk_offP_le (lay : Sr2lakLay) : lay.mF * lay.dX ≤ sr2lagND lay := by
  unfold sr2lagND sr2lagOffOF sr2lagOffFF sr2lagOffT sr2lagOffP
  omega

/-- The `E` digit indices. -/
def sr2ltkIE (lay : Sr2lakLay) : Fin (lay.mF * lay.dX) → Fin (sr2lagND lay) :=
  fun k => ⟨k.val, lt_of_lt_of_le k.2 (sr2ltk_offP_le lay)⟩

theorem sr2ltkIE_inj (lay : Sr2lakLay) : Function.Injective (sr2ltkIE lay) := by
  intro a b h
  simp only [sr2ltkIE, Fin.mk.injEq] at h
  exact Fin.ext h

/-- The `E` matrix decoded from a flat vector of `mF·dX` entries. -/
def sr2ltkEM (lay : Sr2lakLay) (v : Fin (lay.mF * lay.dX) → ZMod 17) :
    Fin lay.mF → Fin lay.dX → ZMod 17 := fun s i => v (finProdFinEquiv (s, i))

/-- **`PF = E` is the matrix of the decoded `E` entries.** -/
theorem sr2ltk_PF_eq (φ : Sr2lakDig lay) :
    sr2lagPF φ = srMat17Hom (sr2ltkEM lay fun k => (((φ (sr2ltkIE lay k)).val % 17 : ℕ) : ZMod 17)) := by
  refine AddMonoidHom.ext fun x => funext fun s => ?_
  show ∑ i : Fin lay.dX, sr2lagE φ s i * x i = ∑ i : Fin lay.dX, sr2ltkEM lay _ s i * x i
  unfold sr2ltkEM
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hlt : s.val * lay.dX + i.val < lay.mF * lay.dX := by
    have := s.2; have := i.2
    calc s.val * lay.dX + i.val < s.val * lay.dX + lay.dX := by omega
      _ = (s.val + 1) * lay.dX := by ring
      _ ≤ lay.mF * lay.dX := Nat.mul_le_mul_right _ (by omega)
  have hidx : ((finProdFinEquiv (s, i)) : ℕ) = s.val * lay.dX + i.val := by
    simp [finProdFinEquiv]; ring
  unfold sr2lagE sr2lagF17 sr2lagD
  rw [dif_pos (lt_of_lt_of_le hlt (sr2ltk_offP_le lay))]
  congr 3
  exact Fin.ext (by simp [sr2ltkIE, hidx])

/-- The mean over flat vectors equals the mean over matrices. -/
theorem sr2ltk_flat_mean {m d : ℕ} (G : (Fin m → Fin d → ZMod 17) → ℝ) :
    (∑ v : Fin (m * d) → ZMod 17, G (fun s i => v (finProdFinEquiv (s, i)))) / (17 : ℝ) ^ (m * d) =
      (∑ M : Fin m → Fin d → ZMod 17, G M) / (Fintype.card (Fin m → Fin d → ZMod 17) : ℝ) := by
  congr 1
  · exact Fintype.sum_equiv ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans
      (Equiv.curry _ _ _)) _ _ fun v => by
        congr 1
  · simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    push_cast; ring

/-- **`hE_X` at the concrete digits**: the digit mean of the fixed-section fixed-fraction sum is
`(17^{dX} − 1) φ^{mF}` (any `PFO`, `PO` depending on the digits). -/
theorem sr2ltk_fixFracX_mean_eq {Kgrp : Type*} [AddCommGroup Kgrp]
    (PFO : Sr2lakDig lay → (Fin lay.dX → ZMod 17) →+ (Fin lay.mO → ZMod 17))
    (PO : Sr2lakDig lay → Kgrp →+ (Fin lay.mO → ZMod 17)) :
    (∑ φ : Sr2lakDig lay, srPrime17FixFracX (sr2lagPF φ) (PFO φ) (PO φ)) /
        (Fintype.card (Sr2lakDig lay) : ℝ) =
      ((17 ^ lay.dX - 1 : ℕ) : ℝ) * sr2lkmPhi ^ lay.mF := by
  have hind : ∀ φ : Sr2lakDig lay, srPrime17FixFracX (sr2lagPF φ) (PFO φ) (PO φ) =
      srPrime17FixFracX (sr2lagPF φ) (0 : (Fin lay.dX → ZMod 17) →+ (Fin lay.mO → ZMod 17))
        (0 : (Fin lay.dX → ZMod 17) →+ (Fin lay.mO → ZMod 17)) := fun φ => rfl
  simp_rw [hind, sr2ltk_PF_eq]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [sr2ltd_digit_mean17 (sr2ltk_rad_pos lay) (sr2ltk_17_dvd_rad lay) (sr2ltkIE lay)
    (sr2ltkIE_inj lay) (fun v => srPrime17FixFracX (srMat17Hom (sr2ltkEM lay v))
      (0 : (Fin lay.dX → ZMod 17) →+ (Fin lay.mO → ZMod 17))
      (0 : (Fin lay.dX → ZMod 17) →+ (Fin lay.mO → ZMod 17)))]
  unfold sr2ltkEM
  rw [sr2ltk_flat_mean (m := lay.mF) (d := lay.dX) (fun M => srPrime17FixFracX (srMat17Hom M)
      (0 : (Fin lay.dX → ZMod 17) →+ (Fin lay.mO → ZMod 17))
      (0 : (Fin lay.dX → ZMod 17) →+ (Fin lay.mO → ZMod 17)))]
  exact sr2lkm_fixFracX_mean_eq _ _

end HX

/-! ## The local table of a block as a selection datum -/

/-- The selection datum of block `β`'s type. -/
def sr2ltkTab (lay : Sr2lakLay) (β : ℕ) : Sr2lktTab :=
  ⟨(lay.ty β).oM, (lay.ty β).ap, (lay.ty β).tp, (lay.ty β).nJ, (lay.ty β).rho, (lay.ty β).Lt⟩

/-- **Bridge**: the geometry's local table on a local input with zero label parts is the
selection datum's shift `sr2lktSh`. -/
theorem sr2ltk_loc_eq (lay : Sr2lakLay) (β q : ℕ) (hq : q < (lay.ty β).oM.length)
    (J pr : ℕ → ZMod 17) :
    sr2lagLoc (lay := lay) β q (sr2lagInp (lay := lay) β (fun _ => 0) (fun _ => 0) J pr) =
      sr2lktSh (sr2ltkTab lay β) (fun c => J c.val) (fun r => pr r.val) ⟨q, hq⟩ := by
  unfold sr2lagLoc sr2lktSh Sr2lakTy.nIn
  simp only [sr2ltkTab]
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ c ∈ range (lay.ty β).ap, (lay.ty β).Lt q c *
      sr2lagInp (lay := lay) β (fun _ => 0) (fun _ => 0) J pr c = 0 :=
    Finset.sum_eq_zero fun c hc => by
      have := Finset.mem_range.mp hc
      simp [sr2lagInp, this]
  have h2 : ∑ c ∈ range (lay.ty β).tp, (lay.ty β).Lt q ((lay.ty β).ap + c) *
      sr2lagInp (lay := lay) β (fun _ => 0) (fun _ => 0) J pr ((lay.ty β).ap + c) = 0 :=
    Finset.sum_eq_zero fun c hc => by
      have := Finset.mem_range.mp hc
      have hn : ¬ ((lay.ty β).ap + c < (lay.ty β).ap) := by omega
      have hy : (lay.ty β).ap + c < (lay.ty β).ap + (lay.ty β).tp := by omega
      simp [sr2lagInp, hn, hy]
  rw [h1, h2, zero_add, zero_add]
  congr 1
  · rw [Finset.sum_range (fun c => (lay.ty β).Lt q ((lay.ty β).ap + (lay.ty β).tp + c) *
      sr2lagInp (lay := lay) β (fun _ => 0) (fun _ => 0) J pr ((lay.ty β).ap + (lay.ty β).tp + c))]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := c.2
    have hn : ¬ ((lay.ty β).ap + (lay.ty β).tp + c.val < (lay.ty β).ap) := by omega
    have hn2 : ¬ ((lay.ty β).ap + (lay.ty β).tp + c.val < (lay.ty β).ap + (lay.ty β).tp) := by omega
    have hy : (lay.ty β).ap + (lay.ty β).tp + c.val <
        (lay.ty β).ap + (lay.ty β).tp + (lay.ty β).nJ := by omega
    simp only [sr2lagInp, hn, hn2, hy, if_false, if_true]
    congr 2; omega
  · rw [Finset.sum_range (fun c => (lay.ty β).Lt q ((lay.ty β).ap + (lay.ty β).tp + (lay.ty β).nJ + c) *
      sr2lagInp (lay := lay) β (fun _ => 0) (fun _ => 0) J pr
        ((lay.ty β).ap + (lay.ty β).tp + (lay.ty β).nJ + c))]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hn : ¬ ((lay.ty β).ap + (lay.ty β).tp + (lay.ty β).nJ + c.val < (lay.ty β).ap) := by omega
    have hn2 : ¬ ((lay.ty β).ap + (lay.ty β).tp + (lay.ty β).nJ + c.val <
        (lay.ty β).ap + (lay.ty β).tp) := by omega
    have hn3 : ¬ ((lay.ty β).ap + (lay.ty β).tp + (lay.ty β).nJ + c.val <
        (lay.ty β).ap + (lay.ty β).tp + (lay.ty β).nJ) := by omega
    simp only [sr2lagInp, hn, hn2, hn3, if_false]
    congr 2; omega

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
# Affine per-tuple moments: the concrete `hE_K` bound (`ModSr2LayAffineKindMomTupHK`)

Prefix `sr2lthk`. Block-major reindexing of the omitted sites and of the pure rows
(`sr2lthkE`: `Σ β : Fin nb, Fin (n β) ≃ Fin (Σ_{i<nb} n i)`, `sr2lthk_flat_getD`), the pure
`z₀`-columns of `P` as a uniform `RHO × dZ` matrix (`sr2lthkQM`), and

`sr2lthk_fixFracK_mean_le`: under `sr2lktSelOrb (c β) (sr2ltkTab lay β)` for every block,
`E_φ b_K ≤ (17^{dZ} − 1) Π_β (1 + c_β) / 17^{ρ_β}`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

/-! ## 1. Block-major indexing -/

section Blocks

/-- Prefix sums. -/
def sr2lthkOff (n : ℕ → ℕ) (β : ℕ) : ℕ := ∑ i ∈ range β, n i

theorem sr2lthk_off_succ (n : ℕ → ℕ) (β : ℕ) :
    sr2lthkOff n (β + 1) = sr2lthkOff n β + n β := by
  unfold sr2lthkOff; rw [sum_range_succ]

theorem sr2lthk_off_mono (n : ℕ → ℕ) {β β' : ℕ} (h : β ≤ β') :
    sr2lthkOff n β ≤ sr2lthkOff n β' :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

theorem sr2lthk_off_lt (n : ℕ → ℕ) {β β' q : ℕ} (h : β < β') (hq : q < n β) :
    sr2lthkOff n β + q < sr2lthkOff n β' := by
  have := sr2lthk_off_mono n (Nat.succ_le_of_lt h)
  rw [sr2lthk_off_succ] at this
  omega

/-- The block-major position map. -/
def sr2lthkF (nb : ℕ) (n : ℕ → ℕ) (b : (β : Fin nb) × Fin (n β)) : Fin (sr2lthkOff n nb) :=
  ⟨sr2lthkOff n b.1.val + b.2.val, sr2lthk_off_lt n b.1.isLt b.2.isLt⟩

theorem sr2lthkF_inj (nb : ℕ) (n : ℕ → ℕ) : Function.Injective (sr2lthkF nb n) := by
  rintro ⟨β, q⟩ ⟨β', q'⟩ h
  have h' : sr2lthkOff n β.val + q.val = sr2lthkOff n β'.val + q'.val := congrArg Fin.val h
  have hβ : β = β' := by
    rcases lt_trichotomy β.val β'.val with hl | he | hg
    · have := sr2lthk_off_lt n hl q.isLt; omega
    · exact Fin.ext he
    · have := sr2lthk_off_lt n hg q'.isLt; omega
  subst hβ
  have hq : q = q' := Fin.ext (by omega)
  subst hq; rfl

theorem sr2lthk_card_sigma (nb : ℕ) (n : ℕ → ℕ) :
    Fintype.card ((β : Fin nb) × Fin (n β)) = sr2lthkOff n nb := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  unfold sr2lthkOff
  exact Fin.sum_univ_eq_sum_range n nb

/-- **Block-major equivalence**. -/
noncomputable def sr2lthkE (nb : ℕ) (n : ℕ → ℕ) : ((β : Fin nb) × Fin (n β)) ≃ Fin (sr2lthkOff n nb) :=
  Equiv.ofBijective (sr2lthkF nb n)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨sr2lthkF_inj nb n, by rw [sr2lthk_card_sigma, Fintype.card_fin]⟩)

theorem sr2lthkE_val (nb : ℕ) (n : ℕ → ℕ) (b : (β : Fin nb) × Fin (n β)) :
    (sr2lthkE nb n b).val = sr2lthkOff n b.1.val + b.2.val := rfl

/-- The block-major site list. -/
def sr2lthkL (nb : ℕ) (n : ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range nb).flatMap fun β => (List.range (n β)).map fun q => (β, q)

theorem sr2lthk_L_length (nb : ℕ) (n : ℕ → ℕ) : (sr2lthkL nb n).length = sr2lthkOff n nb := by
  induction nb with
  | zero => simp [sr2lthkL, sr2lthkOff]
  | succ k ih =>
    unfold sr2lthkL at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, sr2lthk_off_succ]
    simp

theorem sr2lthk_L_getD (nb : ℕ) (n : ℕ → ℕ) {β q : ℕ} (hβ : β < nb) (hq : q < n β) (d : ℕ × ℕ) :
    (sr2lthkL nb n).getD (sr2lthkOff n β + q) d = (β, q) := by
  induction nb with
  | zero => omega
  | succ k ih =>
    have hlen := sr2lthk_L_length k n
    unfold sr2lthkL at ih hlen ⊢
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_or_ge β k with hk | hk
    · have hlt : sr2lthkOff n β + q < ((List.range k).flatMap fun β =>
          (List.range (n β)).map fun q => (β, q)).length := by
        rw [hlen]; exact sr2lthk_off_lt n hk hq
      rw [List.getD_append _ _ _ _ hlt]
      exact ih hk
    · have hβk : β = k := by omega
      subst hβk
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega)]
      simp [hlen]
      rw [List.getElem?_eq_getElem (by simpa using hq)]
      simp


/-- **Sums over block-split vectors factor**: `Σ_y Π_β g_β(y|_β) = Π_β Σ_p g_β p`. -/
theorem sr2lthk_sum_blocks (nb : ℕ) (n : ℕ → ℕ) (g : (β : Fin nb) → (Fin (n β) → ZMod 17) → ℝ) :
    ∑ y : Fin (sr2lthkOff n nb) → ZMod 17, ∏ β : Fin nb, g β (fun r => y (sr2lthkE nb n ⟨β, r⟩)) =
      ∏ β : Fin nb, ∑ p : Fin (n β) → ZMod 17, g β p := by
  rw [Fintype.prod_sum]
  symm
  refine Fintype.sum_equiv ((Equiv.piCurry (fun (β : Fin nb) (_ : Fin (n β)) => ZMod 17)).symm.trans
    (Equiv.arrowCongr (sr2lthkE nb n) (Equiv.refl _))) _ _ fun F => ?_
  refine Finset.prod_congr rfl fun β _ => ?_
  congr 1
  funext r
  simp [Equiv.arrowCongr_apply]
  rfl

/-- Products over block-major positions. -/
theorem sr2lthk_prod_blocks (nb : ℕ) (n : ℕ → ℕ) (f : Fin (sr2lthkOff n nb) → ℝ) :
    ∏ s, f s = ∏ β : Fin nb, ∏ q : Fin (n β), f (sr2lthkE nb n ⟨β, q⟩) := by
  rw [← Equiv.prod_comp (sr2lthkE nb n) f]
  exact Fintype.prod_sigma _

end Blocks

/-! ## 2. The pure `z₀` columns of `P` -/

section QM

variable (lay : Sr2lakLay)

/-- Pure row widths and omitted slot counts per block. -/
def sr2lthkNR (i : ℕ) : ℕ := (lay.ty i).rho
def sr2lthkNO (i : ℕ) : ℕ := (lay.ty i).nO


theorem sr2lthk_dIn : lay.dX + lay.dZ ≤ lay.dIn := by unfold Sr2lakLay.dIn; omega

theorem sr2lthk_idx_lt (a i : ℕ) (ha : a < lay.RHO) (hi : i < lay.dZ) :
    sr2lagOffP lay + a * lay.dIn + (lay.dX + i) < sr2lagND lay := by
  have h1 : a * lay.dIn + (lay.dX + i) < lay.RHO * lay.dIn := by
    have := sr2lthk_dIn lay
    calc a * lay.dIn + (lay.dX + i) < a * lay.dIn + lay.dIn := by omega
      _ = (a + 1) * lay.dIn := by ring
      _ ≤ lay.RHO * lay.dIn := Nat.mul_le_mul_right _ ha
  have h2 : sr2lagOffP lay + lay.RHO * lay.dIn ≤ sr2lagND lay := by
    unfold sr2lagND sr2lagOffOF sr2lagOffFF sr2lagOffT Sr2lakLay.RHO Sr2lakLay.tot
    omega
  omega

/-- The digit index of `P`'s entry at pure row `a`, `z₀`-column `i`. -/
def sr2lthkIQ (v : Fin (lay.RHO * lay.dZ)) : Fin (sr2lagND lay) :=
  ⟨sr2lagOffP lay + (finProdFinEquiv.symm v).1.val * lay.dIn + (lay.dX + (finProdFinEquiv.symm v).2.val),
    sr2lthk_idx_lt lay _ _ (finProdFinEquiv.symm v).1.isLt (finProdFinEquiv.symm v).2.isLt⟩

theorem sr2lthkIQ_inj : Function.Injective (sr2lthkIQ lay) := by
  intro v v' h
  have h' := congrArg Fin.val h
  simp only [sr2lthkIQ] at h'
  set a := (finProdFinEquiv.symm v).1 with ha
  set i := (finProdFinEquiv.symm v).2 with hi
  set a' := (finProdFinEquiv.symm v').1 with ha'
  set i' := (finProdFinEquiv.symm v').2 with hi'
  have hd := sr2lthk_dIn lay
  have hlt : lay.dX + i.val < lay.dIn := by have := i.isLt; omega
  have hlt' : lay.dX + i'.val < lay.dIn := by have := i'.isLt; omega
  have e : lay.dX + i.val + lay.dIn * a.val = lay.dX + i'.val + lay.dIn * a'.val := by
    rw [mul_comm lay.dIn, mul_comm lay.dIn]; omega
  have hq : a.val = a'.val := by
    have : (lay.dX + i.val + lay.dIn * a.val) / lay.dIn =
        (lay.dX + i'.val + lay.dIn * a'.val) / lay.dIn := by rw [e]
    rwa [Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hlt, Nat.div_eq_of_lt hlt', zero_add, zero_add] at this
  have hr : i.val = i'.val := by
    rw [hq] at e; omega
  apply finProdFinEquiv.symm.injective
  exact Prod.ext (Fin.ext hq) (Fin.ext hr)

theorem sr2lthkIQ_val (a : Fin lay.RHO) (i : Fin lay.dZ) :
    (sr2lthkIQ lay (finProdFinEquiv (a, i))).val = sr2lagOffP lay + a.val * lay.dIn + (lay.dX + i.val) := by
  simp [sr2lthkIQ]

/-- The matrix decoded from a flat vector. -/
def sr2lthkQM (v : Fin (lay.RHO * lay.dZ) → ZMod 17) : Fin lay.RHO → Fin lay.dZ → ZMod 17 :=
  fun a i => v (finProdFinEquiv (a, i))

variable {lay}

/-- The pure-row vector `y` of block `β`. -/
noncomputable def sr2lthkPB (y : Fin lay.RHO → ZMod 17) (β : Fin lay.nB) : Fin (lay.ty β).rho → ZMod 17 :=
  fun r => y (sr2lthkE lay.nB (sr2lthkNR lay) ⟨β, r⟩)

/-- The `z₀`-matrix read from the digits. -/
def sr2lthkQ (φ : Sr2lakDig lay) : Fin lay.RHO → Fin lay.dZ → ZMod 17 :=
  sr2lthkQM lay fun v => (((φ (sr2lthkIQ lay v)).val % 17 : ℕ) : ZMod 17)

theorem sr2lthk_J_zero (φ : Sr2lakDig lay) (β : ℕ) : sr2lagJ φ 0 (fun _ => 0) β = fun _ => 0 := by
  funext c
  unfold sr2lagJ sr2lagM
  split_ifs <;> simp

theorem sr2lthk_Pout (φ : Sr2lakDig lay) (k : Fin lay.dZ → ZMod 17) (β : Fin lay.nB)
    (r : Fin (lay.ty β).rho) :
    sr2lagPout φ 0 k (fun _ => 0) β r = srMat17Hom (sr2lthkQ φ) k
      (sr2lthkE lay.nB (sr2lthkNR lay) ⟨β, r⟩) := by
  simp only [sr2lagPout, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
    srMat17Hom_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold sr2lthkQ sr2lthkQM sr2lagP sr2lagF17 sr2lagD
  have hv := sr2lthkIQ_val lay (sr2lthkE lay.nB (sr2lthkNR lay) ⟨β, r⟩) i
  rw [sr2lthkE_val] at hv
  have hidx : sr2lagOffP lay + (lay.off (·.rho) β.val + r.val) * lay.dIn + (lay.dX + i.val) =
      (sr2lthkIQ lay (finProdFinEquiv (sr2lthkE lay.nB (sr2lthkNR lay) ⟨β, r⟩, i))).val := by
    rw [hv]; rfl
  rw [hidx, dif_pos (Fin.isLt _)]

/-- **The omitted pure shift at a block-major site** is the block's local shift of its pure rows. -/
theorem sr2lthk_PO_site (φ : Sr2lakDig lay) (k : Fin lay.dZ → ZMod 17) (β : Fin lay.nB)
    (q : Fin (lay.ty β).nO) :
    sr2lagPO φ k (sr2lthkE lay.nB (sr2lthkNO lay) ⟨β, q⟩) =
      sr2lktSh (sr2ltkTab lay β) 0 (sr2lthkPB (srMat17Hom (sr2lthkQ φ) k) β) q := by
  show sr2lagOH φ 0 k (sr2lagOS (lay := lay) _).1 (sr2lagOS (lay := lay) _).2 = _
  have hOS : sr2lagOS (lay := lay) (sr2lthkE lay.nB (sr2lthkNO lay) ⟨β, q⟩).val = (β.val, q.val) := by
    rw [sr2lthkE_val]
    exact sr2lthk_L_getD lay.nB (sr2lthkNO lay) β.isLt q.isLt _
  rw [hOS]
  unfold sr2lagOH
  rw [sr2ltk_loc_eq lay β.val q.val q.isLt, sr2lthk_J_zero]
  congr 1
  funext r
  exact sr2lthk_Pout φ k β r

end QM

/-! ## 3. The mean -/

section Mean

theorem sr2lthk_card_sites (n : ℕ) : Fintype.card (SrSites17 n) = 2 ^ (17 * n) := by
  simp [SrSites17, SrWord17, ZMod.card 17, pow_mul]

theorem sr2lthk_fix_zero (n : ℕ) : sr2lktFix (0 : Fin n → ZMod 17) = 2 ^ (17 * n) := by
  unfold sr2lktFix
  rw [Finset.filter_true_of_mem fun w _ => funext fun q => srShift17ActWord_zero (w q), card_univ,
    sr2lthk_card_sites]

theorem sr2lthk_sh_zero (τ : Sr2lktTab) : sr2lktSh τ 0 0 = 0 := by
  funext q; simp [sr2lktSh]

/-- **One block under the orbit selection**: `Σ_p |Fix(Lt(0,p))| ≤ 2^{17 nO} (1 + c)`. -/
theorem sr2lthk_blk_le {c : ℚ} {τ : Sr2lktTab} (h : sr2lktSelOrb c τ) :
    ∑ p : Fin τ.rho → ZMod 17, (sr2lktFix (sr2lktSh τ 0 p) : ℝ) ≤
      (2 : ℝ) ^ (17 * τ.nO) * ((1 + c : ℚ) : ℝ) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin τ.rho → ZMod 17)), sr2lthk_sh_zero,
    sr2lthk_fix_zero]
  unfold sr2lktSelOrb at h
  have h' : ∑ p ∈ (univ : Finset (Fin τ.rho → ZMod 17)).erase 0, (sr2lktFix (sr2lktSh τ 0 p) : ℝ) ≤
      (c : ℝ) * 2 ^ (17 * τ.nO) := by exact_mod_cast h
  push_cast
  linarith

variable {lay : Sr2lakLay}

/-- **Fixed words of `PO k` factor over the blocks.** -/
theorem sr2lthk_fix_PO (φ : Sr2lakDig lay) (k : Fin lay.dZ → ZMod 17) :
    ((univ.filter fun w : SrSites17 lay.mO =>
        (fun s => srShift17ActWord (sr2lagPO φ k s) (w s)) = w).card : ℝ) =
      ∏ β : Fin lay.nB, (sr2lktFix (sr2lktSh (sr2ltkTab lay β) 0
        (sr2lthkPB (srMat17Hom (sr2lthkQ φ) k) β)) : ℝ) := by
  rw [sr2lkm_fix_sites_card]
  refine (sr2lthk_prod_blocks lay.nB (sr2lthkNO lay) _).trans ?_
  refine Finset.prod_congr rfl fun β _ => ?_
  unfold sr2lktFix
  rw [sr2lkm_fix_sites_card]
  refine Finset.prod_congr rfl fun q _ => ?_
  exact congrArg (fun c => ((univ.filter fun w : SrWord17 => srShift17ActWord c w = w).card : ℝ))
    (sr2lthk_PO_site φ k β q)

/-- **The digit mean of `|Fix(PO k)|`** at `k ≠ 0` factors over the blocks. -/
theorem sr2lthk_fix_mean_eq (k : Fin lay.dZ → ZMod 17) (hk : k ≠ 0) :
    (∑ φ : Sr2lakDig lay, ((univ.filter fun w : SrSites17 lay.mO =>
        (fun s => srShift17ActWord (sr2lagPO φ k s) (w s)) = w).card : ℝ)) /
        (Fintype.card (Sr2lakDig lay) : ℝ) =
      (∏ β : Fin lay.nB, ∑ p : Fin (sr2ltkTab lay β).rho → ZMod 17,
        (sr2lktFix (sr2lktSh (sr2ltkTab lay β) 0 p) : ℝ)) / (17 : ℝ) ^ lay.RHO := by
  simp_rw [sr2lthk_fix_PO]
  set H' : (Fin lay.RHO → ZMod 17) → ℝ := fun y => ∏ β : Fin lay.nB,
    (sr2lktFix (sr2lktSh (sr2ltkTab lay β) 0 (sr2lthkPB y β)) : ℝ) with hH'
  have e1 : ∀ φ : Sr2lakDig lay, ∏ β : Fin lay.nB, (sr2lktFix (sr2lktSh (sr2ltkTab lay β) 0
      (sr2lthkPB (srMat17Hom (sr2lthkQ φ) k) β)) : ℝ) =
      (fun v => H' (srMat17Hom (sr2lthkQM lay v) k))
        (fun i => (((φ (sr2lthkIQ lay i)).val % 17 : ℕ) : ZMod 17)) := fun φ => rfl
  simp_rw [e1]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [sr2ltd_digit_mean17 (sr2ltk_rad_pos lay) (sr2ltk_17_dvd_rad lay) (sr2lthkIQ lay)
    (sr2lthkIQ_inj lay) (fun v => H' (srMat17Hom (sr2lthkQM lay v) k))]
  unfold sr2lthkQM
  rw [sr2ltk_flat_mean (m := lay.RHO) (d := lay.dZ) (fun M => H' (srMat17Hom M k))]
  have h := sr2lkm_mat_mean_eq (m := lay.RHO) k hk 0 H'
  simp only [Pi.zero_apply, add_zero] at h
  refine h.trans ?_
  congr 1
  exact sr2lthk_sum_blocks lay.nB (sr2lthkNR lay)
    (fun β p => (sr2lktFix (sr2lktSh (sr2ltkTab lay β) 0 p) : ℝ))

theorem sr2lthk_pow_RHO (lay : Sr2lakLay) :
    (17 : ℝ) ^ lay.RHO = ∏ β : Fin lay.nB, (17 : ℝ) ^ (lay.ty β).rho := by
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun i => (lay.ty i).rho) lay.nB).symm

theorem sr2lthk_pow_mO (lay : Sr2lakLay) :
    (2 : ℝ) ^ (17 * lay.mO) = ∏ β : Fin lay.nB, (2 : ℝ) ^ (17 * (lay.ty β).nO) := by
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  congr 2
  exact (Fin.sum_univ_eq_sum_range (fun i => (lay.ty i).nO) lay.nB).symm

/-- **`hE_K` at the concrete digits**: under the local orbit selection of every block,
`E_φ b_K ≤ (17^{dZ} − 1) Π_β (1 + c_β)/17^{ρ_β}`. -/
theorem sr2lthk_fixFracK_mean_le (c : ℕ → ℚ)
    (hc : ∀ β < lay.nB, sr2lktSelOrb (c β) (sr2ltkTab lay β)) :
    (∑ φ : Sr2lakDig lay, srPrime17FixFracK (sr2lagPF φ) (sr2lagPFO φ) (sr2lagPO φ)) /
        (Fintype.card (Sr2lakDig lay) : ℝ) ≤
      ((17 ^ lay.dZ - 1 : ℕ) : ℝ) *
        ∏ β ∈ range lay.nB, ((1 + c β : ℚ) : ℝ) / (17 : ℝ) ^ (lay.ty β).rho := by
  unfold srPrime17FixFracK
  simp only [srPrime17Action, map_zero, Pi.zero_apply, zero_add]
  rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_div, Finset.sum_div]
  have hterm : ∀ k ∈ (univ : Finset (Fin lay.dZ → ZMod 17)).erase 0,
      (∑ φ : Sr2lakDig lay, ((univ.filter fun w : SrSites17 lay.mO =>
          (fun s => srShift17ActWord (sr2lagPO φ k s) (w s)) = w).card : ℝ)) /
          ((2 ^ (17 * lay.mO) : ℕ) : ℝ) / (Fintype.card (Sr2lakDig lay) : ℝ) ≤
        ∏ β ∈ range lay.nB, ((1 + c β : ℚ) : ℝ) / (17 : ℝ) ^ (lay.ty β).rho := by
    intro k hk
    rw [div_right_comm, sr2lthk_fix_mean_eq k (ne_of_mem_erase hk), sr2lthk_pow_RHO,
      ← Fin.prod_univ_eq_prod_range (fun β => ((1 + c β : ℚ) : ℝ) / (17 : ℝ) ^ (lay.ty β).rho),
      show ((2 ^ (17 * lay.mO) : ℕ) : ℝ) = (2 : ℝ) ^ (17 * lay.mO) by push_cast; rfl,
      sr2lthk_pow_mO, div_div, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_le_prod (fun β _ => div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
      (by positivity)) fun β _ => ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := sr2lthk_blk_le (hc β.val β.isLt)
    have h17 : (0 : ℝ) < (17 : ℝ) ^ (lay.ty β.val).rho := by positivity
    calc (∑ p : Fin (sr2ltkTab lay β).rho → ZMod 17, (sr2lktFix (sr2lktSh (sr2ltkTab lay β) 0 p) : ℝ)) *
          (17 : ℝ) ^ (lay.ty β.val).rho ≤
        ((2 : ℝ) ^ (17 * (lay.ty β).nO) * ((1 + c β : ℚ) : ℝ)) * (17 : ℝ) ^ (lay.ty β.val).rho :=
          mul_le_mul_of_nonneg_right this h17.le
      _ = _ := by push_cast; ring
  calc _ ≤ ∑ _k ∈ (univ : Finset (Fin lay.dZ → ZMod 17)).erase 0,
        ∏ β ∈ range lay.nB, ((1 + c β : ℚ) : ℝ) / (17 : ℝ) ^ (lay.ty β).rho :=
        Finset.sum_le_sum fun k hk => by
          convert hterm k hk using 4
    _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun,
          ZMod.card, Fintype.card_fin]

end Mean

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
# Affine per-tuple moments: injectivity of the pure projection (`ModSr2LayAffineKindMomTupPI`)

Prefix `sr2ltpi`. The pure projection `k ↦ (P_β^{out}(0, k, 0)_r)_{β, r}` is the `RHO × dZ`
matrix `sr2lthkQ φ` (`z₀`-columns of `P`, block-major rows; `sr2lthk_Pout`).
* `sr2ltpiInj φ`: it is injective (`∀ k ≠ 0, Q k ≠ 0`); `sr2ltpi_inj_iff`: the same in terms of
  `sr2lagPout` at every block `β < nB` and pure row `r < ρ_β`.
* `sr2ltpiT φ = #{k ≠ 0 : Q k = 0}` (rational union-bound test; `< 1` iff `sr2ltpiInj φ`),
  `sr2ltpi_T_mean_le`: its digit mean is at most `(17^{dZ} − 1)/17^{RHO}` (each `k ≠ 0` has
  `Q k` uniform).
* `sr2ltpi_mean_eq`: for `k ≠ 0` and any `G`, `E_φ G(Q k) = E_y G(y)` (uniform in `F₁₇^{RHO}`).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

variable {lay : Sr2lakLay}

/-- **The pure projection is injective.** -/
def sr2ltpiInj (φ : Sr2lakDig lay) : Prop :=
  ∀ k : Fin lay.dZ → ZMod 17, k ≠ 0 → srMat17Hom (sr2lthkQ φ) k ≠ 0

instance (φ : Sr2lakDig lay) : Decidable (sr2ltpiInj φ) := by
  unfold sr2ltpiInj; infer_instance

/-- `sr2ltpiInj` in terms of the pure outputs of the blocks. -/
theorem sr2ltpi_inj_iff (φ : Sr2lakDig lay) :
    sr2ltpiInj φ ↔ ∀ k : Fin lay.dZ → ZMod 17, k ≠ 0 →
      ∃ β : Fin lay.nB, ∃ r : Fin (lay.ty β).rho, sr2lagPout φ 0 k (fun _ => 0) β r ≠ 0 := by
  unfold sr2ltpiInj
  refine forall_congr' fun k => imp_congr_right fun _ => ?_
  simp_rw [sr2lthk_Pout]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    apply h
    funext s
    obtain ⟨b, rfl⟩ := (sr2lthkE lay.nB (sr2lthkNR lay)).surjective s
    exact hc b.1 b.2
  · rintro ⟨β, r, h⟩ h0
    exact h (by rw [h0]; rfl)

/-- `sr2ltpiInj` in the `ℕ`-bounded form of `sr2lagPInj` (ModSr2LayAffineKindGeoRank). -/
theorem sr2ltpi_inj_iff_nat (φ : Sr2lakDig lay) :
    sr2ltpiInj φ ↔ ∀ k : Fin lay.dZ → ZMod 17, k ≠ 0 →
      ∃ β < lay.nB, ∃ r < (lay.ty β).rho, sr2lagPout φ 0 k (fun _ => 0) β r ≠ 0 := by
  rw [sr2ltpi_inj_iff]
  refine forall_congr' fun k => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨β, r, h⟩; exact ⟨β.val, β.isLt, r.val, r.isLt, h⟩
  · rintro ⟨β, hβ, r, hr, h⟩; exact ⟨⟨β, hβ⟩, ⟨r, hr⟩, h⟩

/-- **`Q k` is uniform** at `k ≠ 0`. -/
theorem sr2ltpi_mean_eq (k : Fin lay.dZ → ZMod 17) (hk : k ≠ 0) (G : (Fin lay.RHO → ZMod 17) → ℝ) :
    (∑ φ : Sr2lakDig lay, G (srMat17Hom (sr2lthkQ φ) k)) / (Fintype.card (Sr2lakDig lay) : ℝ) =
      (∑ y, G y) / (17 : ℝ) ^ lay.RHO := by
  have e1 : ∀ φ : Sr2lakDig lay, G (srMat17Hom (sr2lthkQ φ) k) =
      (fun v => G (srMat17Hom (sr2lthkQM lay v) k))
        (fun i => (((φ (sr2lthkIQ lay i)).val % 17 : ℕ) : ZMod 17)) := fun φ => rfl
  simp_rw [e1]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [sr2ltd_digit_mean17 (sr2ltk_rad_pos lay) (sr2ltk_17_dvd_rad lay) (sr2lthkIQ lay)
    (sr2lthkIQ_inj lay) (fun v => G (srMat17Hom (sr2lthkQM lay v) k))]
  unfold sr2lthkQM
  rw [sr2ltk_flat_mean (m := lay.RHO) (d := lay.dZ) (fun M => G (srMat17Hom M k))]
  have h := sr2lkm_mat_mean_eq (m := lay.RHO) k hk 0 G
  simp only [Pi.zero_apply, add_zero] at h
  exact h

/-- **The test** (union-bound form, RAM-friendly): the number of `k ≠ 0` with `Q k = 0`.
It is `0` iff `sr2ltpiInj φ`, and its mean is exactly `(17^{dZ} − 1)/17^{RHO}`. -/
def sr2ltpiT (φ : Sr2lakDig lay) : ℚ :=
  ∑ k ∈ (univ : Finset (Fin lay.dZ → ZMod 17)).erase 0,
    if srMat17Hom (sr2lthkQ φ) k = 0 then (1 : ℚ) else 0

theorem sr2ltpiT_nonneg (φ : Sr2lakDig lay) : 0 ≤ sr2ltpiT φ := by
  unfold sr2ltpiT
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- At a digit vector with `sr2ltpiT φ < 1`, the projection is injective. -/
theorem sr2ltpi_inj_of_T_lt (φ : Sr2lakDig lay) (h : sr2ltpiT φ < 1) : sr2ltpiInj φ := by
  intro k hk h0
  have hle : (1 : ℚ) ≤ sr2ltpiT φ := by
    unfold sr2ltpiT
    refine le_trans ?_ (Finset.single_le_sum (f := fun k =>
      if srMat17Hom (sr2lthkQ φ) k = 0 then (1 : ℚ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) (mem_erase.mpr ⟨hk, mem_univ k⟩))
    simp [h0]
  linarith

/-- The test is at most the number of `k ≠ 0`. -/
theorem sr2ltpiT_le_card (φ : Sr2lakDig lay) : sr2ltpiT φ ≤ ((17 ^ lay.dZ - 1 : ℕ) : ℚ) := by
  unfold sr2ltpiT
  calc _ ≤ ∑ _k ∈ (univ : Finset (Fin lay.dZ → ZMod 17)).erase 0, (1 : ℚ) :=
        Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
    _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun,
          ZMod.card, Fintype.card_fin, mul_one]

theorem sr2ltpiT_le_sum (φ : Sr2lakDig lay) :
    ((sr2ltpiT φ : ℚ) : ℝ) ≤ ∑ k ∈ (univ : Finset (Fin lay.dZ → ZMod 17)).erase 0,
      (if srMat17Hom (sr2lthkQ φ) k = 0 then (1 : ℝ) else 0) := by
  unfold sr2ltpiT
  push_cast
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => by split_ifs <;> norm_num)

/-- **Mean of the injectivity test**: `E_φ 1[¬ inj] ≤ (17^{dZ} − 1)/17^{RHO}`. -/
theorem sr2ltpi_T_mean_le :
    (∑ φ : Sr2lakDig lay, ((sr2ltpiT φ : ℚ) : ℝ)) / (Fintype.card (Sr2lakDig lay) : ℝ) ≤
      ((17 ^ lay.dZ - 1 : ℕ) : ℝ) / (17 : ℝ) ^ lay.RHO := by
  have hc : (0 : ℝ) < (Fintype.card (Sr2lakDig lay) : ℝ) := by
    have : 0 < Fintype.card (Sr2lakDig lay) := Fintype.card_pos_iff.mpr
      ⟨fun _ => ⟨0, sr2ltk_rad_pos lay⟩⟩
    exact_mod_cast this
  calc (∑ φ : Sr2lakDig lay, ((sr2ltpiT φ : ℚ) : ℝ)) / (Fintype.card (Sr2lakDig lay) : ℝ)
      ≤ (∑ φ : Sr2lakDig lay, ∑ k ∈ (univ : Finset (Fin lay.dZ → ZMod 17)).erase 0,
          (if srMat17Hom (sr2lthkQ φ) k = 0 then (1 : ℝ) else 0)) /
          (Fintype.card (Sr2lakDig lay) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun φ _ => sr2ltpiT_le_sum φ) hc.le
    _ = ∑ k ∈ (univ : Finset (Fin lay.dZ → ZMod 17)).erase 0,
          (∑ φ : Sr2lakDig lay, (if srMat17Hom (sr2lthkQ φ) k = 0 then (1 : ℝ) else 0)) /
          (Fintype.card (Sr2lakDig lay) : ℝ) := by
        rw [Finset.sum_comm, Finset.sum_div]
    _ = ∑ _k ∈ (univ : Finset (Fin lay.dZ → ZMod 17)).erase 0, 1 / (17 : ℝ) ^ lay.RHO := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [sr2ltpi_mean_eq k (ne_of_mem_erase hk) (fun y => if y = 0 then (1 : ℝ) else 0)]
        congr 1
        rw [Finset.sum_ite_eq' univ (0 : Fin lay.RHO → ZMod 17)]
        simp
    _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun,
          ZMod.card, Fintype.card_fin]
        push_cast
        ring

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
# Affine kind, goal 4: the test list, allowances and the estimator side (`ModSr2LayAffineKindTestsEst`)

Prefix `sr2late`.

* `sr2late_cls_mean_le`: **class-test mean**. If for every donor label pair `(ls, lt)` the class
  sum of the section means `Σ_{c ∈ p, lsD = ls, ltD = lt} E_φ 2^{-Σ u_g σ_g}` is at most `Bq`, then
  `E_φ T_p ≤ 4 · labS · labT · Bq` (factor 2 from the floor, factor 2 from the mass weight).
* The rational size/orbit tests: `sr2lateX φ` (fixed section, `= srPrime17FixFracX`) and
  `sr2lateK φ` (omitted section, `= srPrime17FixFracK`), with their means
  `(17^{dX} − 1) φ₁₇^{mF}` (`sr2late_X_mean`) and `≤ (17^{dZ} − 1) Π_β (1 + c_β)/17^{ρ_β}`
  (`sr2late_K_mean`); the P-injectivity test `sr2ltpiT` (mean `≤ (17^{dZ}−1)/17^{RHO}`).
* **The test list** `sr2lateTests u₀ u₁ inst π θ₀ θ₁ = [T_main, T_pure, X, K, PI]` with
  allowances `θ₀, θ₁` for the classes and `1` for the three threshold tests.
* `sr2late_fin`: at a good digit vector, `T_i ≤ θ_i · Mu`, `Mu = Σ_i mb_i/θ_i + 1/Dn`
  (from `sr2lagPe_final`), the hypothesis `hfin` of piece D's `sr2lakoe_final`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Decode

variable (lay : Sr2lakLay)

/-- Decoded donor labels of a code in range are in range. -/
theorem sr2late_tb_lt {c : ℕ} (hc : c < sr2lagNTb lay) :
    (sr2lagTbOf lay c).lsD < lay.labS ∧ (sr2lagTbOf lay c).ltD < lay.labT := by
  refine ⟨?_, Nat.mod_lt _ (sr2lalb_labT_pos lay)⟩
  unfold sr2lagNTb at hc
  simp only [sr2lagTbOf]
  have h1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hc)
  have h2 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at h1)
  have h3 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at h2)
  have h4 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at h3)
  exact Nat.div_lt_of_lt_mul (by rwa [mul_comm] at h4)

end Decode

/-! ## 1. The class-test mean -/

section ClsMean

variable {lay : Sr2lakLay} {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
  (π : Fin numJ → Fin nP)

/-- The section mean of a base code: `E_φ 2^{-Σ u_g σ_g}`. -/
noncomputable def sr2lateSec (lay : Sr2lakLay) (u : ℕ → ℚ) (c : ℕ) : ℝ :=
  (∑ φ : Sr2lakDig lay, (2 : ℝ) ^ (-((sr2lattExp u φ (sr2lagTbOf lay c) : ℚ) : ℝ))) /
    (Fintype.card (Sr2lakDig lay) : ℝ)

theorem sr2lateSec_nonneg (u : ℕ → ℚ) (c : ℕ) : 0 ≤ sr2lateSec lay u c := by
  unfold sr2lateSec; positivity

/-- **Per-donor section hypothesis**: at every donor label pair, the class sum of the section
means is at most `Bq`. -/
def Sr2lateSecOK (lay : Sr2lakLay) (u : ℕ → ℚ) (p : ℕ) (Bq : ℚ) : Prop :=
  ∀ ls lt : ℕ, ∑ c ∈ range (sr2lagNTb lay),
    (if sr2lattIn lay p c ∧ (sr2lagTbOf lay c).lsD = ls ∧ (sr2lagTbOf lay c).ltD = lt then
      sr2lateSec lay u c else 0) ≤ (Bq : ℝ)

theorem sr2late_card_pos (lay : Sr2lakLay) : (0 : ℝ) < (Fintype.card (Sr2lakDig lay) : ℝ) := by
  have : 0 < Fintype.card (Sr2lakDig lay) := Fintype.card_pos_iff.mpr
    ⟨fun _ => ⟨0, sr2ltk_rad_pos lay⟩⟩
  exact_mod_cast this

/-- **Class-test mean**: `E_φ T_p ≤ 4 · labS · labT · Bq`. -/
theorem sr2late_cls_mean_le (u : ℕ → ℚ) (p : ℕ) {Bq : ℚ} (hB : Sr2lateSecOK lay u p Bq) :
    (∑ φ : Sr2lakDig lay, ((sr2lattCls u (sr2lattW lay inst π) p φ : ℚ) : ℝ)) /
        (Fintype.card (Sr2lakDig lay) : ℝ) ≤
      4 * ((lay.labS * lay.labT : ℕ) : ℝ) * (Bq : ℝ) := by
  have hcard := sr2late_card_pos lay
  set W : Sr2lagTb → ℝ := fun τ => ((sr2lattW lay inst π τ : ℚ) : ℝ) with hW
  have hW0 : ∀ τ, 0 ≤ W τ := fun τ => by simp only [hW]; exact_mod_cast sr2lattW_nonneg lay inst π τ
  -- Bq ≥ 0
  have hBq : (0 : ℝ) ≤ (Bq : ℝ) := le_trans (sum_nonneg fun c _ => by
    split_ifs
    · exact sr2lateSec_nonneg u c
    · exact le_rfl) (hB 0 0)
  -- 1. mean ≤ 2 Σ_c [In] W(c) sec(c)
  have hc : ∀ φ : Sr2lakDig lay, ((sr2lattCls u (sr2lattW lay inst π) p φ : ℚ) : ℝ) =
      ∑ c ∈ range (sr2lagNTb lay), (if sr2lattIn lay p c then
        W (sr2lagTbOf lay c) * ((sr2lattF u φ (sr2lagTbOf lay c) : ℚ) : ℝ) else 0) := by
    intro φ
    unfold sr2lattCls
    push_cast
    refine sum_congr rfl fun c _ => ?_
    split_ifs <;> simp [hW]
  have h1 : (∑ φ : Sr2lakDig lay, ((sr2lattCls u (sr2lattW lay inst π) p φ : ℚ) : ℝ)) /
      (Fintype.card (Sr2lakDig lay) : ℝ) ≤
      2 * ∑ c ∈ range (sr2lagNTb lay),
        (if sr2lattIn lay p c then W (sr2lagTbOf lay c) * sr2lateSec lay u c else 0) := by
    simp_rw [hc]
    rw [sum_comm, sum_div, mul_sum]
    refine sum_le_sum fun c _ => ?_
    split_ifs with hIn
    · rw [← mul_sum, mul_div_assoc]
      unfold sr2lateSec
      have : ∑ φ : Sr2lakDig lay, ((sr2lattF u φ (sr2lagTbOf lay c) : ℚ) : ℝ) ≤
          2 * ∑ φ : Sr2lakDig lay, (2 : ℝ) ^ (-((sr2lattExp u φ (sr2lagTbOf lay c) : ℚ) : ℝ)) := by
        rw [mul_sum]
        exact sum_le_sum fun φ _ => sr2latt_F_le_two_rpow u φ _
      have h2 : (∑ φ : Sr2lakDig lay, ((sr2lattF u φ (sr2lagTbOf lay c) : ℚ) : ℝ)) /
          (Fintype.card (Sr2lakDig lay) : ℝ) ≤ 2 * ((∑ φ : Sr2lakDig lay,
            (2 : ℝ) ^ (-((sr2lattExp u φ (sr2lagTbOf lay c) : ℚ) : ℝ))) /
              (Fintype.card (Sr2lakDig lay) : ℝ)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right this hcard.le
      calc W (sr2lagTbOf lay c) * ((∑ φ : Sr2lakDig lay,
            ((sr2lattF u φ (sr2lagTbOf lay c) : ℚ) : ℝ)) / (Fintype.card (Sr2lakDig lay) : ℝ))
          ≤ W (sr2lagTbOf lay c) * (2 * ((∑ φ : Sr2lakDig lay,
            (2 : ℝ) ^ (-((sr2lattExp u φ (sr2lagTbOf lay c) : ℚ) : ℝ))) /
              (Fintype.card (Sr2lakDig lay) : ℝ))) := mul_le_mul_of_nonneg_left h2 (hW0 _)
        _ = _ := by ring
    · simp
  refine h1.trans ?_
  -- 2. regroup by donor labels
  set g : ℕ → ℝ := fun c =>
    if sr2lattIn lay p c then W (sr2lagTbOf lay c) * sr2lateSec lay u c else 0 with hg
  have hmaps : ∀ c ∈ range (sr2lagNTb lay),
      ((sr2lagTbOf lay c).lsD, (sr2lagTbOf lay c).ltD) ∈ range lay.labS ×ˢ range lay.labT := by
    intro c hc
    obtain ⟨h1, h2⟩ := sr2late_tb_lt lay (mem_range.1 hc)
    exact mem_product.2 ⟨mem_range.2 h1, mem_range.2 h2⟩
  rw [← sum_fiberwise_of_maps_to hmaps, sum_product]
  have h2 : ∀ ls ∈ range lay.labS, ∀ lt ∈ range lay.labT,
      ∑ c ∈ (range (sr2lagNTb lay)).filter
        (fun c => ((sr2lagTbOf lay c).lsD, (sr2lagTbOf lay c).ltD) = (ls, lt)), g c ≤
      ((sr2lattW lay inst π ⟨ls, lt, 0, 0, 0, 0⟩ : ℚ) : ℝ) * (Bq : ℝ) := by
    intro ls _ lt _
    rw [sum_filter]
    calc ∑ c ∈ range (sr2lagNTb lay),
          (if ((sr2lagTbOf lay c).lsD, (sr2lagTbOf lay c).ltD) = (ls, lt) then g c else 0)
        = ((sr2lattW lay inst π ⟨ls, lt, 0, 0, 0, 0⟩ : ℚ) : ℝ) * ∑ c ∈ range (sr2lagNTb lay),
            (if sr2lattIn lay p c ∧ (sr2lagTbOf lay c).lsD = ls ∧ (sr2lagTbOf lay c).ltD = lt then
              sr2lateSec lay u c else 0) := by
          rw [mul_sum]
          refine sum_congr rfl fun c _ => ?_
          simp only [hg, Prod.mk.injEq]
          by_cases hIn : sr2lattIn lay p c
          · by_cases hl : (sr2lagTbOf lay c).lsD = ls ∧ (sr2lagTbOf lay c).ltD = lt
            · rw [if_pos hl, if_pos hIn, if_pos ⟨hIn, hl⟩]
              congr 1
              simp only [hW, sr2lattW, hl.1, hl.2]
            · rw [if_neg hl, if_neg (fun h => hl h.2), mul_zero]
          · simp [hIn]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB ls lt) (hW0 _)
  calc 2 * ∑ ls ∈ range lay.labS, ∑ lt ∈ range lay.labT, ∑ c ∈ (range (sr2lagNTb lay)).filter
        (fun c => ((sr2lagTbOf lay c).lsD, (sr2lagTbOf lay c).ltD) = (ls, lt)), g c
      ≤ 2 * ∑ ls ∈ range lay.labS, ∑ lt ∈ range lay.labT,
          ((sr2lattW lay inst π ⟨ls, lt, 0, 0, 0, 0⟩ : ℚ) : ℝ) * (Bq : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun ls hls => sum_le_sum fun lt hlt =>
          h2 ls hls lt hlt) (by norm_num)
    _ ≤ 4 * ((lay.labS * lay.labT : ℕ) : ℝ) * (Bq : ℝ) := by
        simp_rw [← sum_mul]
        -- Σ W ≤ 2 · labS · labT
        have hm : (0 : ℝ) < ((max 1 (sr2lattMuTot inst) : ℕ) : ℝ) := by
          have : 0 < max 1 (sr2lattMuTot inst) := lt_of_lt_of_le one_pos (le_max_left _ _)
          exact_mod_cast this
        have hmu : ((∑ ls ∈ range lay.labS, ∑ lt ∈ range lay.labT,
            sr2lattMu lay inst π ls lt : ℕ) : ℝ) ≤ ((max 1 (sr2lattMuTot inst) : ℕ) : ℝ) := by
          exact_mod_cast (sr2latt_mu_sum_le lay inst π).trans (le_max_right _ _)
        have hsum : ∑ ls ∈ range lay.labS, ∑ lt ∈ range lay.labT,
            ((sr2lattW lay inst π ⟨ls, lt, 0, 0, 0, 0⟩ : ℚ) : ℝ) ≤
            2 * ((lay.labS * lay.labT : ℕ) : ℝ) := by
          unfold sr2lattW
          push_cast
          simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
          push_cast at hmu hm
          set Mx := max (1 : ℝ) (sr2lattMuTot inst : ℝ) with hMx
          have hST : (0 : ℝ) ≤ (lay.labS : ℝ) * (lay.labT : ℝ) := by positivity
          have e : ∀ x y, (lay.labS : ℝ) * (lay.labT : ℝ) * (sr2lattMu lay inst π x y : ℝ) / Mx =
              ((lay.labS : ℝ) * (lay.labT : ℝ) / Mx) * (sr2lattMu lay inst π x y : ℝ) := by
            intro x y; ring
          simp_rw [e, ← mul_sum]
          have : ((lay.labS : ℝ) * (lay.labT : ℝ) / Mx) *
              ∑ x ∈ range lay.labS, ∑ y ∈ range lay.labT, (sr2lattMu lay inst π x y : ℝ) ≤
              (lay.labS : ℝ) * (lay.labT : ℝ) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hm]
            exact mul_le_mul_of_nonneg_left hmu hST
          linarith
        nlinarith

end ClsMean

/-! ## 2. The threshold tests -/

section Thr

variable {lay : Sr2lakLay}

/-- **Fixed-section fixed fractions** (rational). -/
def sr2lateX (φ : Sr2lakDig lay) : ℚ :=
  (∑ x ∈ (univ : Finset (Fin lay.dX → ZMod 17)).erase 0,
    ((univ.filter fun w : SrSites17 lay.mF =>
      (srPrime17Action (sr2lagPF φ) (sr2lagPFO φ) (sr2lagPO φ)).F x w = w).card : ℚ)) /
    ((2 ^ (17 * lay.mF) : ℕ) : ℚ)

/-- **Omitted-section (pure) fixed fractions** (rational). -/
def sr2lateK (φ : Sr2lakDig lay) : ℚ :=
  (∑ k ∈ (univ : Finset (Fin lay.dZ → ZMod 17)).erase 0,
    ((univ.filter fun w : SrSites17 lay.mO =>
      (srPrime17Action (sr2lagPF φ) (sr2lagPFO φ) (sr2lagPO φ)).O 0 k w = w).card : ℚ)) /
    ((2 ^ (17 * lay.mO) : ℕ) : ℚ)

theorem sr2late_X_cast (φ : Sr2lakDig lay) :
    ((sr2lateX φ : ℚ) : ℝ) = srPrime17FixFracX (sr2lagPF φ) (sr2lagPFO φ) (sr2lagPO φ) := by
  unfold sr2lateX srPrime17FixFracX; push_cast; rfl

theorem sr2late_K_cast (φ : Sr2lakDig lay) :
    ((sr2lateK φ : ℚ) : ℝ) = srPrime17FixFracK (sr2lagPF φ) (sr2lagPFO φ) (sr2lagPO φ) := by
  unfold sr2lateK srPrime17FixFracK; push_cast; rfl

theorem sr2lateX_nonneg (φ : Sr2lakDig lay) : 0 ≤ sr2lateX φ := by unfold sr2lateX; positivity
theorem sr2lateK_nonneg (φ : Sr2lakDig lay) : 0 ≤ sr2lateK φ := by unfold sr2lateK; positivity

theorem sr2late_X_mean :
    (∑ φ : Sr2lakDig lay, ((sr2lateX φ : ℚ) : ℝ)) / (Fintype.card (Sr2lakDig lay) : ℝ) =
      ((17 ^ lay.dX - 1 : ℕ) : ℝ) * sr2lkmPhi ^ lay.mF := by
  simp_rw [sr2late_X_cast]
  exact sr2ltk_fixFracX_mean_eq (lay := lay) sr2lagPFO sr2lagPO

theorem sr2late_K_mean (c : ℕ → ℚ) (hc : ∀ β < lay.nB, sr2lktSelOrb (c β) (sr2ltkTab lay β)) :
    (∑ φ : Sr2lakDig lay, ((sr2lateK φ : ℚ) : ℝ)) / (Fintype.card (Sr2lakDig lay) : ℝ) ≤
      ((17 ^ lay.dZ - 1 : ℕ) : ℝ) *
        ∏ β ∈ range lay.nB, ((1 + c β : ℚ) : ℝ) / (17 : ℝ) ^ (lay.ty β).rho := by
  simp_rw [sr2late_K_cast]
  exact sr2lthk_fixFracK_mean_le c hc

/-- At `sr2ltpiT φ < 1` the pure projection is injective in piece A's sense. -/
theorem sr2late_pinj (φ : Sr2lakDig lay) (h : sr2ltpiT φ < 1) : sr2lagPInj φ :=
  (sr2ltpi_inj_iff_nat φ).1 (sr2ltpi_inj_of_T_lt φ h)

end Thr

/-! ## 3. The test list -/

section List

variable (lay : Sr2lakLay) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
  (π : Fin numJ → Fin nP)

/-- **The affine test list**: main and pure class tests with allowances `θ₀, θ₁`, and the fixed,
omitted and P-injectivity threshold tests with allowance `1`. -/
def sr2lateTests (u₀ u₁ : ℕ → ℚ) (θ₀ θ₁ : ℚ) : Sr2lagTests lay :=
  [(sr2lattCls u₀ (sr2lattW lay inst π) 0, θ₀), (sr2lattCls u₁ (sr2lattW lay inst π) 1, θ₁),
    (sr2lateX, 1), (sr2lateK, 1), (sr2ltpiT, 1)]

theorem sr2lateTests_len (u₀ u₁ : ℕ → ℚ) (θ₀ θ₁ : ℚ) :
    (sr2lateTests lay inst π u₀ u₁ θ₀ θ₁).length = 5 := rfl

/-- **Final test bounds** (`hfin` of piece D). Mean bounds `mb_i ≥ 0` with `E T_i ≤ mb_i` and
`θ_i > 0`; at a good digit vector, `T_i ≤ θ_i · (Σ_j mb_j/θ_j + 1/Dn)`. -/
theorem sr2late_fin {Dn : ℕ} (hD : 0 < Dn) (u₀ u₁ : ℕ → ℚ) {θ₀ θ₁ : ℚ} (hθ₀ : 0 < θ₀)
    (hθ₁ : 0 < θ₁) (mb : Fin 5 → ℝ) (hmb : ∀ i, 0 ≤ mb i)
    (hmean : ∀ i : Fin 5, (∑ φ, ((((sr2lateTests lay inst π u₀ u₁ θ₀ θ₁).get
      (Fin.cast (sr2lateTests_len lay inst π u₀ u₁ θ₀ θ₁).symm i)).1 φ : ℚ) : ℝ)) /
        (Fintype.card (Sr2lakDig lay) : ℝ) ≤ mb i)
    (φ : Sr2lakDig lay)
    (h : sr2lagPe Dn (sr2lateTests lay inst π u₀ u₁ θ₀ θ₁) (sr2lcDigits φ) ≤
      sr2lagPe Dn (sr2lateTests lay inst π u₀ u₁ θ₀ θ₁) []) :
    ∀ i : Fin (sr2lateTests lay inst π u₀ u₁ θ₀ θ₁).length,
      ((((sr2lateTests lay inst π u₀ u₁ θ₀ θ₁).get i).1 φ : ℚ) : ℝ) ≤
        (((sr2lateTests lay inst π u₀ u₁ θ₀ θ₁).get i).2 : ℝ) *
          ((∑ j : Fin 5, mb j / (((sr2lateTests lay inst π u₀ u₁ θ₀ θ₁).get
            (Fin.cast (sr2lateTests_len lay inst π u₀ u₁ θ₀ θ₁).symm j)).2 : ℝ)) + 1 / Dn) := by
  set T := sr2lateTests lay inst π u₀ u₁ θ₀ θ₁ with hT
  have hpos : ∀ i : Fin T.length, (0 : ℝ) < ((T.get i).2 : ℝ) := by
    intro i
    fin_cases i <;> simp [hT, sr2lateTests] <;> assumption
  have hnn : ∀ i : Fin T.length, ∀ φ, 0 ≤ (T.get i).1 φ := by
    intro i φ
    fin_cases i
    · exact sr2lattCls_nonneg u₀ (sr2lattW_nonneg lay inst π) 0 φ
    · exact sr2lattCls_nonneg u₁ (sr2lattW_nonneg lay inst π) 1 φ
    · exact sr2lateX_nonneg φ
    · exact sr2lateK_nonneg φ
    · exact sr2ltpiT_nonneg φ
  have := sr2lagPe_final hD T hnn (fun i => ((T.get i).2 : ℝ)) hpos (fun _ => le_rfl)
    (fun i => mb (Fin.cast (sr2lateTests_len lay inst π u₀ u₁ θ₀ θ₁) i) / ((T.get i).2 : ℝ))
    (fun i => div_nonneg (hmb _) (hpos i).le)
    (fun i => by
      rw [mul_div_cancel₀ _ (hpos i).ne']
      have := hmean (Fin.cast (sr2lateTests_len lay inst π u₀ u₁ θ₀ θ₁) i)
      have e : Fin.cast (sr2lateTests_len lay inst π u₀ u₁ θ₀ θ₁).symm
          (Fin.cast (sr2lateTests_len lay inst π u₀ u₁ θ₀ θ₁) i) = i := Fin.ext rfl
      rw [e] at this
      exact this) φ h
  intro i
  refine (this i).trans (le_of_eq ?_)
  congr 2
  first
  | exact Fintype.sum_equiv (finCongr (sr2lateTests_len lay inst π u₀ u₁ θ₀ θ₁)) _ _
      (fun j => by simp)
  | skip

end List

/-! ## 4. Piece D's moment link -/

section Link

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {N : ℕ} {es : List ℕ} {lay : Sr2lakLay} {M : ℕ}
  {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
  (rd : Sr2lcRd numI w) (v₀ : Fin numR) (j₀ : Fin numJ)

theorem sr2late_kap_nonneg (p : ℕ) : 0 ≤ sr2latlKap S L N es p lay inst := by
  unfold sr2latlKap sr2latlK; positivity

/-- **Piece B's hypotheses at a digit vector where the P-injectivity test is below `1`.** -/
theorem sr2late_hyp (hok : Sr2lagLayOK lay M) (φ : Sr2lakDig lay) (hpi : sr2ltpiT φ < 1) :
    Sr2lalHyp lay φ (sr2lagEnt lay M φ) lay.t numR π :=
  sr2lal_hyp φ π hok fun _ => sr2lag_rankB_lt hok φ (sr2late_pinj φ hpi) _ _

/-- **The moment link `hlink` of piece D** (`sr2lakoe_final`) at a digit vector where the tests
are within `θ_i · Mu` and `Mu < 1`: population `p ∈ {0, 1}` uses test `p` with constant
`κ = sr2latlKap`. The remaining obligation `hbud` is `κ_p θ_p Mu ≤ budget`. -/
theorem sr2late_hlink (hok : Sr2lagLayOK lay M)
    (hdec : ∀ j₁ j₂ : Fin numJ, π j₁ = π j₂ → j₁.val / nP = j₂.val / nP → j₁ = j₂)
    (hN : 2 ≤ N) (hnb : L.nb = lay.nTy) (hnp : L.np ≤ 2) (u₀ u₁ : ℕ → ℚ)
    (hu₀ : ∀ g, 0 ≤ u₀ g) (hu₁ : ∀ g, 0 ≤ u₁ g)
    (hu : ∀ p < L.np, ∀ α < L.na p, ∀ j : Fin L.nb,
      (L.alt j p α).u = (if p = 0 then u₀ else u₁) j.val)
    (θ₀ θ₁ : ℚ) (Mu : ℝ) (φ : Sr2lakDig lay)
    (hT : ∀ i : Fin (sr2lateTests lay inst π u₀ u₁ θ₀ θ₁).length,
      ((((sr2lateTests lay inst π u₀ u₁ θ₀ θ₁).get i).1 φ : ℚ) : ℝ) ≤
        (((sr2lateTests lay inst π u₀ u₁ θ₀ θ₁).get i).2 : ℝ) * Mu)
    (hMu : Mu < 1) (bud : ℕ → ℕ → ℝ)
    (hbud : ∀ p < L.np, ∀ α < L.na p,
      sr2latlKap S L N es p lay inst * (((if p = 0 then θ₀ else θ₁ : ℚ)) : ℝ) * Mu ≤ bud p α) :
    ∀ p < L.np, ∀ α < L.na p, ∃ i : Fin (sr2lateTests lay inst π u₀ u₁ θ₀ θ₁).length,
      ∃ κ : ℝ, 0 ≤ κ ∧
        sr2lcMoment S L N es (sr2lvtTups inst π ((sr2lagDat lay M π v₀ j₀ φ).frame π) rd sr2lcξ0
          (sr2lagDat lay M π v₀ j₀ φ).lab) p α ≤
          κ * ((((sr2lateTests lay inst π u₀ u₁ θ₀ θ₁).get i).1 φ : ℚ) : ℝ) ∧
        κ * (((sr2lateTests lay inst π u₀ u₁ θ₀ θ₁).get i).2 : ℝ) * Mu ≤ bud p α := by
  intro p hp α hα
  have hpi : sr2ltpiT φ < 1 := by
    have h4 := hT ⟨4, by simp [sr2lateTests]⟩
    simp only [sr2lateTests] at h4
    have : ((sr2ltpiT φ : ℚ) : ℝ) < 1 := by
      calc ((sr2ltpiT φ : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) * Mu := h4
        _ < 1 := by simpa using hMu
    exact_mod_cast this
  have H := sr2late_hyp (numR := numR) π hok φ hpi
  have hty := hok.blkTy_lt
  have hp2 : p = 0 ∨ p = 1 := by omega
  rcases hp2 with rfl | rfl
  · refine ⟨⟨0, by simp [sr2lateTests]⟩, sr2latlKap S L N es 0 lay inst,
      sr2late_kap_nonneg inst 0, ?_, ?_⟩
    · exact sr2latl_link φ inst π rd v₀ j₀ H hdec hty hN 0 α u₀ hu₀ hnb
        (fun j => by simpa using hu 0 hp α hα j)
    · have hb := hbud 0 hp α hα
      simp only [sr2lateTests, List.get_eq_getElem, List.getElem_cons_zero,
        List.getElem_cons_succ] at hb ⊢
      first | exact hb | simpa using hb
  · refine ⟨⟨1, by simp [sr2lateTests]⟩, sr2latlKap S L N es 1 lay inst,
      sr2late_kap_nonneg inst 1, ?_, ?_⟩
    · exact sr2latl_link φ inst π rd v₀ j₀ H hdec hty hN 1 α u₁ hu₁ hnb
        (fun j => by simpa using hu 1 hp α hα j)
    · have hb := hbud 1 hp α hα
      simp only [sr2lateTests, List.get_eq_getElem, List.getElem_cons_zero,
        List.getElem_cons_succ] at hb ⊢
      first | exact hb | simpa using hb

end Link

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
# Shared-rows 2.8532298: layout core, phase mean (`ModSr2LayCorePhaseMean`)

`sr2lc_phase_mean_done`: over uniform class phases, the incidence at order `2^{j₀}` has mean
exactly `cand / 2^{j₀}`. Every edge joins distinct classes (`cls_ne`), so translating the
receiver's class phase alone shows each congruence holds for a `2^{-j₀}` fraction of phases.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Fibres of `s ↦ reduceMod (s + c)` all have `2^w / 2^{j₀}` elements. -/
theorem sr2lcPh_fiber {w j₀ : ℕ} (hj : j₀ ≤ w) (c : ZMod (2 ^ w)) (t : ZMod (2 ^ j₀)) :
    ((#{s : ZMod (2 ^ w) | reduceMod hj (s + c) = t} : ℕ) : ℝ) = (2 ^ w : ℝ) / 2 ^ j₀ := by
  have hsurj : Function.Surjective (reduceMod hj) := ZMod.ringHom_surjective _
  let f : ZMod (2 ^ w) →+ ZMod (2 ^ j₀) := (reduceMod hj).toAddMonoidHom
  -- translate by `c`
  have htr : #{s : ZMod (2 ^ w) | reduceMod hj (s + c) = t} = #{s : ZMod (2 ^ w) | f s = t} := by
    rw [← Finset.card_map (Equiv.addRight c).toEmbedding, Finset.map_filter]
    congr 1
    ext s
    simp [f]
  -- all fibres are equal
  have heq : ∀ t' : ZMod (2 ^ j₀), #{s : ZMod (2 ^ w) | f s = t'} = #{s : ZMod (2 ^ w) | f s = 0} :=
    fun t' => AddMonoidHom.card_fiber_eq_of_mem_range f (hsurj t') ⟨0, map_zero f⟩
  have hsum : ∑ t' : ZMod (2 ^ j₀), #{s : ZMod (2 ^ w) | f s = t'} = 2 ^ w := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (by simp)]
    simp [ZMod.card]
  simp only [heq, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hsum
  rw [htr, heq t]
  have h2 : (0 : ℝ) < 2 ^ j₀ := by positivity
  rw [eq_div_iff h2.ne', mul_comm]
  exact_mod_cast hsum

/-- Summing an indicator of a congruence in `ξ P − ξ D` over all phase vectors, `P ≠ D`. -/
theorem sr2lcPh_sumξ {n w j₀ : ℕ} (hj : j₀ ≤ w) {cP cD : Fin n} (hne : cP ≠ cD)
    (c : ZMod (2 ^ w)) (t : ZMod (2 ^ j₀)) :
    ∑ ξ : Fin n → ZMod (2 ^ w), (if reduceMod hj (ξ cP - ξ cD + c) = t then (1 : ℝ) else 0) =
      (2 ^ w : ℝ) ^ n / 2 ^ j₀ := by
  set g : (Fin n → ZMod (2 ^ w)) → ℝ := fun ξ => if reduceMod hj (ξ cP - ξ cD + c) = t then 1 else 0
  have hshift : ∀ s : ZMod (2 ^ w), ∑ ξ, g ξ = ∑ ξ, g (ξ + (Pi.single cP s : Fin n → ZMod (2 ^ w))) := fun s =>
    (Fintype.sum_equiv (Equiv.addRight ((Pi.single cP s : Fin n → ZMod (2 ^ w)))) _ _ (fun _ => rfl)).symm
  have hinner : ∀ ξ : Fin n → ZMod (2 ^ w), ∑ s : ZMod (2 ^ w), g (ξ + (Pi.single cP s : Fin n → ZMod (2 ^ w))) =
      (2 ^ w : ℝ) / 2 ^ j₀ := by
    intro ξ
    have : ∀ s : ZMod (2 ^ w), g (ξ + (Pi.single cP s : Fin n → ZMod (2 ^ w))) =
        if reduceMod hj (s + (ξ cP - ξ cD + c)) = t then 1 else 0 := by
      intro s
      simp only [g, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne' hne]
      simp only [add_zero]
      congr 2; abel_nf
    simp only [this]
    rw [Finset.sum_boole]
    simpa using sr2lcPh_fiber hj (ξ cP - ξ cD + c) t
  have hcard : (Fintype.card (Fin n → ZMod (2 ^ w)) : ℝ) = (2 ^ w : ℝ) ^ n := by
    simp [ZMod.card]
  have key : (2 ^ w : ℝ) * ∑ ξ, g ξ = (2 ^ w : ℝ) ^ n * ((2 ^ w : ℝ) / 2 ^ j₀) := by
    calc (2 ^ w : ℝ) * ∑ ξ, g ξ = ∑ _s : ZMod (2 ^ w), ∑ ξ, g ξ := by
            simp [Finset.sum_const, ZMod.card]
      _ = ∑ s : ZMod (2 ^ w), ∑ ξ, g (ξ + (Pi.single cP s : Fin n → ZMod (2 ^ w))) := Finset.sum_congr rfl fun s _ => hshift s
      _ = ∑ ξ : Fin n → ZMod (2 ^ w), ∑ s : ZMod (2 ^ w), g (ξ + (Pi.single cP s : Fin n → ZMod (2 ^ w))) := Finset.sum_comm
      _ = ∑ _ξ : Fin n → ZMod (2 ^ w), (2 ^ w : ℝ) / 2 ^ j₀ := Finset.sum_congr rfl fun ξ _ => hinner ξ
      _ = (2 ^ w : ℝ) ^ n * ((2 ^ w : ℝ) / 2 ^ j₀) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have h2 : (0 : ℝ) < 2 ^ w := by positivity
  have : ∑ ξ, g ξ = (2 ^ w : ℝ) ^ n * ((2 ^ w : ℝ) / 2 ^ j₀) / 2 ^ w := by
    rw [← key]; field_simp
  rw [this]; field_simp

theorem sr2lcPh_ext_cls {w n : ℕ} (ξ : Fin n → ZMod (2 ^ w)) (i : Fin n) :
    sr2lcExt ξ i.val = ξ i := by
  simp [sr2lcExt]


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
# W16(a) affine kind, piece C: the per-type record conditions (`ModSr2LayAffineKindRecipeC`)

Prefix `sr2lakrc`. With the spare template capacity `g = b′ − b_w` (templates at `b′`, widths at
`b_w`), every sparse type passes `sr2lakrr_ok_sparse`: its names fit `A·B = 2^{b′ r}` once
`g r ≥ 4` (`Sr2lakBig.orb`), and its keys with W12 overhead fit `ABU = 2^{b′ m_U}` once
`2 max(16, ⌈b′(m_U + O_t + v_t)⌉) ≤ 2^{g m_U}` (`Sr2lakBig.key`). Dense types need nothing.

* `Sr2lakBig L n`: the two spare-capacity conditions per sparse block;
* `sr2lakrc_recC`: `Sr2lakroRecC (sr2lakTy0 L n j) (sr2lakM L)` for every `j`;
* `sr2lakrc_layOK`: `Sr2lagLayOK (sr2lakLay L n η N es) (sr2lakM L)` under `Sr2lakBig L n`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

/-- **Spare template capacity**: for every sparse affine block, with `g = b′ − b_w`,
`r = O_t + O_s − ρ` and `m_U = O_s + x_f + v_y`, (orb) `4 ≤ g r` and (key)
`2 max(16, ⌈b′(m_U + O_t + v_t)⌉) ≤ 2^{⌊g m_U⌋}`. Holds for all large `n`. -/
def Sr2lakBig (L : Sr2LaySpec) (n : ℕ) : Prop :=
  ∀ j : Fin L.nb, ∀ a pw, (L.blk j).lrec = .affine a pw →
    (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense = false →
    (4 : ℚ) ≤ ((sr2lakBp L n : ℚ) - sr2lakBw L n) *
        ((sr2LEvalO a pw.1 pw.2).target + (sr2LEvalO a pw.1 pw.2).source - a.rho) ∧
      2 * max 16 ⌈(sr2lakBp L n : ℚ) * ((sr2LEvalO a pw.1 pw.2).source + a.xf + a.vy +
          (sr2LEvalO a pw.1 pw.2).target + a.vt)⌉₊ ≤
        2 ^ ⌊((sr2lakBp L n : ℚ) - sr2lakBw L n) *
          ((sr2LEvalO a pw.1 pw.2).source + a.xf + a.vy)⌋₊

/-- The `φ`-weighted name count against `2^Z` (`NI = 5`). -/
theorem sr2lakrc_phi (u v : ℚ) (nO Z : ℕ)
    (hZ : (4 : ℝ) + 17 * nO * (1 - (srFreeRate 17 : ℝ)) ≤ Z) :
    2 * (sr2lakrlNI [u, v] : ℚ) * 2 ^ (17 * nO) * sr2lakrlPhi ^ nO ≤ ((2 ^ Z : ℕ) : ℚ) := by
  have hNI : sr2lakrlNI [u, v] = 5 := rfl
  rw [hNI]
  have hφ0 : 0 ≤ sr2lkmPhi := by unfold sr2lkmPhi; positivity
  have h1 : sr2lkmPhi ^ nO ≤ ((2 : ℝ) ^ (-(17 * (srFreeRate 17 : ℝ)))) ^ nO :=
    pow_le_pow_left₀ hφ0 sr2lkmPhi_le_rate nO
  rw [← Real.rpow_natCast ((2 : ℝ) ^ _) nO, ← Real.rpow_mul (by norm_num)] at h1
  have h2 : (2 : ℝ) ^ (17 * nO) = (2 : ℝ) ^ (((17 * nO : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
  have h3 : ((2 ^ Z : ℕ) : ℝ) = (2 : ℝ) ^ ((Z : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; push_cast; rfl
  have hP : (0 : ℝ) < (2 : ℝ) ^ (((17 * nO : ℕ) : ℝ)) := by positivity
  have key : 2 * (5 : ℝ) * 2 ^ (17 * nO) * sr2lkmPhi ^ nO ≤ ((2 ^ Z : ℕ) : ℝ) := by
    rw [h2, h3]
    calc 2 * 5 * (2 : ℝ) ^ (((17 * nO : ℕ) : ℝ)) * sr2lkmPhi ^ nO
        ≤ 2 * 5 * (2 : ℝ) ^ (((17 * nO : ℕ) : ℝ)) *
            (2 : ℝ) ^ (-(17 * (srFreeRate 17 : ℝ)) * nO) := by
          have : (0 : ℝ) ≤ 2 * 5 * (2 : ℝ) ^ (((17 * nO : ℕ) : ℝ)) := by positivity
          exact mul_le_mul_of_nonneg_left h1 this
      _ ≤ (2 : ℝ) ^ (4 : ℝ) * ((2 : ℝ) ^ (((17 * nO : ℕ) : ℝ)) *
            (2 : ℝ) ^ (-(17 * (srFreeRate 17 : ℝ)) * nO)) := by
          have e : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
          rw [e]
          have : (0 : ℝ) ≤ (2 : ℝ) ^ (((17 * nO : ℕ) : ℝ)) *
            (2 : ℝ) ^ (-(17 * (srFreeRate 17 : ℝ)) * nO) := by positivity
          nlinarith
      _ = (2 : ℝ) ^ ((4 : ℝ) + 17 * nO * (1 - (srFreeRate 17 : ℝ))) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1
          push_cast; ring
      _ ≤ (2 : ℝ) ^ ((Z : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hZ
  have e : ((2 * ((5 : ℕ) : ℚ) * 2 ^ (17 * nO) * sr2lakrlPhi ^ nO : ℚ) : ℝ) =
      2 * (5 : ℝ) * 2 ^ (17 * nO) * sr2lkmPhi ^ nO := by
    push_cast; rw [sr2lakrlPhi_cast]
  have : ((2 * ((5 : ℕ) : ℚ) * 2 ^ (17 * nO) * sr2lakrlPhi ^ nO : ℚ) : ℝ) ≤
      (((2 ^ Z : ℕ) : ℚ) : ℝ) := by
    rw [e]; push_cast at key ⊢; exact key
  exact_mod_cast this

/-- **The sparse conditions from exponents** `A = 2^{eA}`, `B = 2^{eB}`, `ABU = 2^{eU}`,
`nKey ≤ 2^{Kb}`. -/
theorem sr2lakrc_num (τ : Sr2lakTy) (M eA eB eU Kb : ℕ) (hA : sr2lakrrA τ M = 2 ^ eA)
    (hB : sr2lakrrB τ M = 2 ^ eB) (hU : sr2lakrrAbu τ M = 2 ^ eU) (h1 : τ.oT + τ.tp ≤ eA)
    (hn : (univ.image (sr2lagLRepT τ)).card ≤ 2 ^ (eA + eB)) (hKb : τ.nKey ≤ 2 ^ Kb)
    (hKe : Kb ≤ eU) (hK : 2 * max 16 (Kb + eA) ≤ 2 ^ (eU - Kb)) :
    0 < sr2lakrrB τ M ∧ 2 ^ τ.oT * 2 ^ τ.tp ≤ sr2lakrrA τ M ∧
      (univ.image (sr2lagLRepT τ)).card ≤ sr2lakrrA τ M * sr2lakrrB τ M ∧
      τ.nKey * (2 * sr2lakrrK τ M) ≤ sr2lakrrAbu τ M := by
  refine ⟨by rw [hB]; positivity, ?_, ?_, ?_⟩
  · rw [hA, ← pow_add]; exact Nat.pow_le_pow_right two_pos h1
  · rw [hA, hB, ← pow_add]; exact hn
  · have hK' : sr2lakrrK τ M ≤ max 16 (Kb + eA) := by
      unfold sr2lakrrK
      refine max_le_max le_rfl (Nat.clog_le_of_le_pow ?_)
      rw [hA, pow_add]; exact Nat.mul_le_mul_right _ hKb
    rw [hU]
    calc τ.nKey * (2 * sr2lakrrK τ M) ≤ 2 ^ Kb * 2 ^ (eU - Kb) :=
          Nat.mul_le_mul hKb ((Nat.mul_le_mul_left 2 hK').trans hK)
      _ = 2 ^ eU := by rw [← pow_add]; congr 1; omega

section Spec

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

set_option maxHeartbeats 1000000 in
include hk hL in
/-- **The sparse conditions** of a sparse affine type under `Sr2lakBig`. -/
theorem sr2lakrc_sparse (hBig : Sr2lakBig L n) (j : Fin L.nb) {a : Sr2Affine} {pw : ℚ × ℚ}
    (hr : (L.blk j).lrec = .affine a pw)
    (hd : (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense = false) :
    0 < sr2lakrrB (sr2lakTy0 L n j) (sr2lakM L) ∧
      2 ^ (sr2lakTy0 L n j).oT * 2 ^ (sr2lakTy0 L n j).tp ≤ sr2lakrrA (sr2lakTy0 L n j) (sr2lakM L) ∧
      (univ.image (sr2lagLRepT (sr2lakTy0 L n j))).card ≤
        sr2lakrrA (sr2lakTy0 L n j) (sr2lakM L) * sr2lakrrB (sr2lakTy0 L n j) (sr2lakM L) ∧
      (sr2lakTy0 L n j).nKey * (2 * sr2lakrrK (sr2lakTy0 L n j) (sr2lakM L)) ≤
        sr2lakrrAbu (sr2lakTy0 L n j) (sr2lakM L) := by
  have hAff := sr2la_affOK_of_blockOK (hL.blk j) hr
  obtain ⟨hOrb, hKey⟩ := hBig j a pw hr hd
  have hσ := sr2LSlack_pos
  obtain ⟨-, -, -, eACU, eABU, eCU⟩ := sr2lakst_ex_rates hk hL n j
  unfold sr2lakstE at eACU eABU eCU
  rw [hr] at eACU eABU eCU
  simp only [hd, Bool.false_eq_true, if_false, sr2laGate] at eACU eABU eCU
  rw [sr2lakro_ty0_eq n j hr, hd]
  set bw := sr2lakBw L n with hbw
  set e := sr2lakstEx L n j with he
  have hbwp : (bw : ℚ) ≤ sr2lakBp L n := by exact_mod_cast sr2lakBw_le L n
  have hbw0 : (0 : ℚ) ≤ bw := Nat.cast_nonneg _
  -- block length exactness
  have hmem : ∀ q ∈ sr2lakAffRates (L.blk j).s (L.blk j).w (L.blk j).d a pw, 0 ≤ q →
      ((sr2lakrW bw q : ℕ) : ℚ) = bw * q :=
    fun q hq h0 => sr2lakro_W hL n j (sr2lak_affRate_mem hr hq) h0
  have hWs : ∀ s ∈ a.O.sites, ((sr2lakrW bw s.2 : ℕ) : ℚ) = bw * s.2 := fun s hs =>
    hmem s.2 (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨s, hs, rfl⟩)))
      (sr2lakry_valid hAff.masksO s hs).2.2.le
  obtain ⟨eN, eS, eT, eM⟩ := sr2lakry_section (bw := bw) (sites := a.O.sites)
    (ws := a.O.weights) (ps := [pw.1, pw.2]) hAff.masksO hWs
  obtain ⟨-, -, eTgt, eFree⟩ := sr2lakry_eval a.O.sites a.O.weights [pw.1, pw.2]
  change ((sr2lakrMasks bw a.O.sites).length : ℚ) = bw * (sr2LEvalO a pw.1 pw.2).mass at eN
  change ((sr2lakrPop (sr2lakrMasks bw a.O.sites) : ℕ) : ℚ) =
    bw * (sr2LEvalO a pw.1 pw.2).source at eS
  change ((17 * (sr2lakrMasks bw a.O.sites).length - sr2lakrPop (sr2lakrMasks bw a.O.sites) : ℕ)
    : ℚ) = bw * (sr2LEvalO a pw.1 pw.2).target at eT
  change (sr2LEvalO a pw.1 pw.2).target = (sr2LEvalO a pw.1 pw.2).mass * 17 -
    (sr2LEvalO a pw.1 pw.2).source at eTgt
  change (sr2LEvalO a pw.1 pw.2).free = (sr2LEvalO a pw.1 pw.2).mass * 17 * srFreeRate 17
    at eFree
  have hvt := hmem a.vt (by simp [sr2lakAffRates]) (by linarith [hAff.vt_pos])
  have hvy := hmem a.vy (by simp [sr2lakAffRates]) (by linarith [hAff.vy_pos])
  have hxf := hmem a.xf (by simp [sr2lakAffRates]) (by linarith [hAff.xf_pos])
  have hrho := hmem a.rho (by simp [sr2lakAffRates]) (by linarith [hAff.rho_z, hAff.z_pos])
  have hcolO := hAff.colO_free
  have hcolS := hAff.colO_src
  have hrz := hAff.rho_z
  have hz := hAff.z_pos
  have hvt0 := hAff.vt_pos
  have hxf0 := hAff.xf_pos
  have hvy0 := hAff.vy_pos
  set Om := (sr2LEvalO a pw.1 pw.2).mass
  set Os := (sr2LEvalO a pw.1 pw.2).source
  set Ot := (sr2LEvalO a pw.1 pw.2).target
  set Of := (sr2LEvalO a pw.1 pw.2).free
  set bp : ℚ := (sr2lakBp L n : ℚ) with hbp
  -- the three exponents
  have hdims : incDimsPow ((sr2lakstTy L n j).dims1 (sr2lakM L)) (sr2lakstTy L n j).mult =
      ⟨2 ^ e.BC, 2 ^ e.AB, 2 ^ e.AC, 2 ^ e.ACU, 2 ^ e.ABU, 2 ^ e.CU⟩ := sr2lakro_dims n j
  have hA : sr2lakrrA (sr2lakTyA a bw pw ((L.blk j).s.B - (L.blk j).w) (L.blk j).s.R false
      (sr2lakstTy L n j)) (sr2lakM L) = 2 ^ e.ACU := by
    unfold sr2lakrrA; simp only [sr2lakTyA]; rw [hdims]
  have hB : sr2lakrrB (sr2lakTyA a bw pw ((L.blk j).s.B - (L.blk j).w) (L.blk j).s.R false
      (sr2lakstTy L n j)) (sr2lakM L) = 2 ^ e.CU := by
    unfold sr2lakrrB; simp only [sr2lakTyA]; rw [hdims]
  have hU : sr2lakrrAbu (sr2lakTyA a bw pw ((L.blk j).s.B - (L.blk j).w) (L.blk j).s.R false
      (sr2lakstTy L n j)) (sr2lakM L) = 2 ^ e.ABU := by
    unfold sr2lakrrAbu; simp only [sr2lakTyA]; rw [hdims]
  have qA : (e.ACU : ℚ) = bp * (Ot + a.vt) := by rw [eACU]; ring
  have qB : (e.CU : ℚ) = bp * (Os - a.rho - a.vt) := by rw [eCU]
  have qU : (e.ABU : ℚ) = bp * (Os + a.xf + a.vy) := by rw [eABU]
  set Kb := sr2lakrPop (sr2lakrMasks bw a.O.sites) + sr2lakrW bw a.vy + sr2lakrW bw a.xf
  have qKb : (Kb : ℚ) = bw * (Os + a.xf + a.vy) := by
    simp only [Kb]; push_cast; rw [eS, hvy, hxf]; ring
  have hpos : (0 : ℚ) < Os + a.xf + a.vy := by linarith
  have hKe : Kb ≤ e.ABU := by
    have : (Kb : ℚ) ≤ e.ABU := by
      rw [qKb, qU]; exact mul_le_mul_of_nonneg_right hbwp hpos.le
    exact_mod_cast this
  refine sr2lakrc_num _ _ e.ACU e.CU e.ABU Kb hA hB hU ?_ ?_ ?_ hKe ?_
  · -- oT + tp ≤ eA
    have : ((17 * (sr2lakrMasks bw a.O.sites).length - sr2lakrPop (sr2lakrMasks bw a.O.sites) +
        sr2lakrW bw a.vt : ℕ) : ℚ) ≤ e.ACU := by
      rw [Nat.cast_add, eT, hvt, qA]
      rcases hbw0.eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul, add_zero, ← qA]; exact Nat.cast_nonneg _
      · have hOt : 0 ≤ Ot := by
          have h := eT ▸ (Nat.cast_nonneg _ : (0 : ℚ) ≤
            ((17 * (sr2lakrMasks bw a.O.sites).length -
              sr2lakrPop (sr2lakrMasks bw a.O.sites) : ℕ) : ℚ))
          by_contra hc
          have := mul_neg_of_pos_of_neg h0 (lt_of_not_ge hc)
          linarith
        have := mul_le_mul_of_nonneg_right hbwp (by linarith : (0 : ℚ) ≤ Ot + a.vt)
        linarith
    exact_mod_cast this
  · -- names
    have hu : ∀ u ∈ [pw.1, pw.2], (0 : ℚ) ≤ u := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro u (rfl | rfl)
      · exact hAff.u_pos.le
      · exact hAff.v_pos.le
    refine sr2lakry_norb_le _ [pw.1, pw.2] rfl eM hu ?_ ?_
    · show 2 * 2 ^ (17 * (sr2lakrMasks bw a.O.sites).length) ≤
        17 ^ Nat.clog 17 (2 ^ sr2lakrW bw a.rho) * 2 ^ (e.ACU + e.CU)
      have hr17 : 2 ^ sr2lakrW bw a.rho ≤ 17 ^ Nat.clog 17 (2 ^ sr2lakrW bw a.rho) :=
        Nat.le_pow_clog (by norm_num) _
      have hex : 17 * (sr2lakrMasks bw a.O.sites).length + 1 ≤
          sr2lakrW bw a.rho + (e.ACU + e.CU) := by
        have : ((17 * (sr2lakrMasks bw a.O.sites).length + 1 : ℕ) : ℚ) ≤
            ((sr2lakrW bw a.rho + (e.ACU + e.CU) : ℕ) : ℚ) := by
          push_cast
          rw [eN, hrho, qA, qB, eTgt]
          rw [eTgt] at hOrb
          linarith
        exact_mod_cast this
      calc 2 * 2 ^ (17 * (sr2lakrMasks bw a.O.sites).length)
          = 2 ^ (17 * (sr2lakrMasks bw a.O.sites).length + 1) := by ring
        _ ≤ 2 ^ (sr2lakrW bw a.rho + (e.ACU + e.CU)) := Nat.pow_le_pow_right two_pos hex
        _ = 2 ^ sr2lakrW bw a.rho * 2 ^ (e.ACU + e.CU) := pow_add _ _ _
        _ ≤ _ := Nat.mul_le_mul_right _ hr17
    · refine sr2lakrc_phi pw.1 pw.2 _ _ ?_
      have : (4 : ℚ) + 17 * ((sr2lakrMasks bw a.O.sites).length : ℚ) * (1 - srFreeRate 17) ≤
          ((e.ACU + e.CU : ℕ) : ℚ) := by
        push_cast
        rw [eN, qA, qB, eTgt]
        have h0 := mul_nonneg hbw0 (show (0 : ℚ) ≤ Of - a.rho by linarith)
        rw [eFree] at h0
        rw [eTgt] at hOrb
        linarith
      exact_mod_cast this
  · -- nKey ≤ 2^Kb
    show 2 ^ sr2lakrPop (sr2lakrMasks bw a.O.sites) * 2 ^ sr2lakrW bw a.vy *
      17 ^ Nat.log 17 (2 ^ sr2lakrW bw a.xf) ≤ 2 ^ Kb
    simp only [Kb, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 17 (by positivity))
  · have hfl : ⌊(bp - bw) * (Os + a.xf + a.vy)⌋₊ = e.ABU - Kb := by
      have : (bp - bw) * (Os + a.xf + a.vy) = ((e.ABU - Kb : ℕ) : ℚ) := by
        rw [Nat.cast_sub hKe, qU, qKb]; ring
      rw [this, Nat.floor_natCast]
    have hce : Kb + e.ACU ≤ ⌈bp * (Os + a.xf + a.vy + Ot + a.vt)⌉₊ := by
      have : ((Kb + e.ACU : ℕ) : ℚ) ≤ bp * (Os + a.xf + a.vy + Ot + a.vt) := by
        push_cast
        rw [qKb, qA]
        have := mul_le_mul_of_nonneg_right hbwp hpos.le
        linarith
      exact_mod_cast this.trans (Nat.le_ceil _)
    calc 2 * max 16 (Kb + e.ACU) ≤ 2 * max 16 ⌈bp * (Os + a.xf + a.vy + Ot + a.vt)⌉₊ :=
          Nat.mul_le_mul_left 2 (max_le_max le_rfl hce)
      _ ≤ 2 ^ ⌊(bp - bw) * (Os + a.xf + a.vy)⌋₊ := hKey
      _ = 2 ^ (e.ABU - Kb) := by rw [hfl]

include hk hL in
/-- **The per-type record conditions** of every base type under `Sr2lakBig`. -/
theorem sr2lakrc_recC (hBig : Sr2lakBig L n) (j : Fin L.nb) :
    Sr2lakroRecC (sr2lakTy0 L n j) (sr2lakM L) := by
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hdims := sr2lakro_dims n j
  have hden : (sr2lakTy0 L n j).dense =
      (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense := by
    rw [sr2lakro_ty0_eq n j hr]; rfl
  have hfac : (sr2lakTy0 L n j).fac = sr2lakstTy L n j := by
    rw [sr2lakro_ty0_eq n j hr]; rfl
  refine ⟨fun _ => ?_, fun hd => sr2lakrc_sparse hk hL n hBig j hr (by rw [← hden]; exact hd)⟩
  unfold sr2lakrrA sr2lakrrB sr2lakrrAbu
  rw [hfac, hdims]
  exact ⟨by positivity, by positivity, Nat.one_le_two_pow⟩

include hk hL in
/-- **`Sr2lagLayOK` of the recipe layout** under `Sr2lakBig L n`. -/
theorem sr2lakrc_layOK (hBig : Sr2lakBig L n) (η : ℚ) (N : ℕ) (es : List ℕ) :
    Sr2lagLayOK (sr2lakLay L n η N es) (sr2lakM L) :=
  sr2lakro_layOK_of hk hL n η N es (sr2lakrc_recC hk hL n hBig)

end Spec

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
# W16(a) affine kind RAM, wTups: descriptors as ranks, common words as scatters
(`ModSr2LayAffineKindRamTuDesc`)

Prefix `sr2lake3`. Generic facts on filtered ranges `l = (range n).filter p`:
* `sr2lake3_filter_succ`: `filter p (range (n+1)) = filter p (range n) ++ (if p n then [n] else [])`;
* `sr2lake3_idxOf_filter`: for `k < n`, `p k`: `l.idxOf k = |filter p (range k)|` (the rank);
* `sr2lake3_bits_filter`: `Bits |l| (g ∘ l.getD · 0) = Σ_{k<n} [p k ∧ g k] 2^{rank k}`.
Affine instances:
* **`sr2lake3_comOf`**: `ComOf τ v = Σ_{k < OT+FT} [¬TC k ∧ v.testBit (UT + k)] 2^{TI k}`;
* **`sr2lake3_ncOf`**: `NcOf τ a' = Σ_{k < OS+FS} [¬SC k ∧ a'.testBit (US + k)] 2^{SI k}`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Filtered ranges -/

theorem sr2lake3_filter_succ (p : ℕ → Bool) (n : ℕ) :
    (List.range (n + 1)).filter p = (List.range n).filter p ++ (if p n then [n] else []) := by
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : p n <;> simp [h]

theorem sr2lake3_idxOf_filter (p : ℕ → Bool) {n k : ℕ} (hk : k < n) (hp : p k = true) :
    ((List.range n).filter p).idxOf k = ((List.range k).filter p).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sr2lake3_filter_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
    · have hm : k ∈ (List.range n).filter p := by simp [h, hp]
      rw [List.idxOf_append_of_mem hm, ih h]
    · subst h
      have hm : k ∉ (List.range k).filter p := by simp
      rw [List.idxOf_append_of_notMem hm, if_pos hp]
      simp

theorem sr2lake3_bits_filter (p g : ℕ → Bool) (n : ℕ) :
    sr2lagBits ((List.range n).filter p).length
        (fun m => g (((List.range n).filter p).getD m 0)) =
      ∑ k ∈ range n, if p k = true ∧ g k = true then 2 ^ ((List.range k).filter p).length else 0 := by
  induction n with
  | zero => simp [sr2lagBits]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hl : ∀ m < ((List.range n).filter p).length,
        g (((List.range (n + 1)).filter p).getD m 0) = g (((List.range n).filter p).getD m 0) := by
      intro m hm
      rw [sr2lake3_filter_succ, List.getD_append _ _ _ _ hm]
    by_cases hpn : p n = true
    · have hlen : ((List.range (n + 1)).filter p).length = ((List.range n).filter p).length + 1 := by
        rw [sr2lake3_filter_succ, if_pos hpn]; simp
      rw [hlen, sr2lalb_bits_succ, sr2lalb_bits_congr hl]
      have hget : ((List.range (n + 1)).filter p).getD ((List.range n).filter p).length 0 = n := by
        rw [sr2lake3_filter_succ, if_pos hpn, List.getD_append_right _ _ _ _ le_rfl]; simp
      rw [hget]
      by_cases hg : g n = true <;> simp [hpn, hg]
    · have hlen : ((List.range (n + 1)).filter p).length = ((List.range n).filter p).length := by
        rw [sr2lake3_filter_succ, if_neg hpn]; simp
      rw [hlen, sr2lalb_bits_congr hl]
      simp [hpn]

/-- A two-part common word as one sum. -/
theorem sr2lake3_bits_two (a b : ℕ) (f g : ℕ → Bool) :
    sr2lagBits (a + b) (fun m => if m < a then f m else g (m - a)) =
      sr2lagBits a f + 2 ^ a * sr2lagBits b g := by
  rw [sr2lake3_bits_add]
  congr 1
  · exact sr2lalb_bits_congr fun k hk => by simp [hk]
  · congr 1
    exact sr2lalb_bits_congr fun k _ => by simp


/-! ## 2. Common and non-crossing words -/

section Aff

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) (τ : Sr2lagTb)

/-- **The common word of a receiver row** as a descriptor scatter. -/
theorem sr2lake3_comOf (v : ℕ) :
    sr2lagComOf φ τ v = ∑ k ∈ range (lay.OT + lay.FT),
      if sr2lake3TC φ τ k = false ∧ v.testBit (lay.UT + k) = true then 2 ^ sr2lake3TI φ τ k
      else 0 := by
  unfold sr2lagComOf
  rw [sr2lake3_bits_two (sr2lagCmF φ τ).length (sr2lagCmO φ τ).length
    (fun m => sr2lagFTb lay v ((sr2lagCmF φ τ).getD m 0))
    (fun m => sr2lagOTb lay v ((sr2lagCmO φ τ).getD m 0))]
  have hF := sr2lake3_bits_filter (fun k => decide (k ∉ sr2lagCrF φ τ))
    (fun k => v.testBit (lay.UT + lay.OT + k)) lay.FT
  have hO := sr2lake3_bits_filter (fun k => decide (k ∉ sr2lagCrO φ τ))
    (fun k => v.testBit (lay.UT + k)) lay.OT
  have eF : sr2lagBits (sr2lagCmF φ τ).length (fun m => sr2lagFTb lay v ((sr2lagCmF φ τ).getD m 0)) =
      sr2lagBits ((List.range lay.FT).filter fun k => decide (k ∉ sr2lagCrF φ τ)).length
        (fun m => v.testBit (lay.UT + lay.OT +
          (((List.range lay.FT).filter fun k => decide (k ∉ sr2lagCrF φ τ)).getD m 0))) := by
    refine sr2lalb_bits_congr fun m _ => ?_
    unfold sr2lagFTb sr2lagBit
    rw [Nat.testBit_div_two_pow, Nat.add_comm _ (lay.UT + lay.OT)]
    rfl
  have eO : sr2lagBits (sr2lagCmO φ τ).length (fun m => sr2lagOTb lay v ((sr2lagCmO φ τ).getD m 0)) =
      sr2lagBits ((List.range lay.OT).filter fun k => decide (k ∉ sr2lagCrO φ τ)).length
        (fun m => v.testBit (lay.UT +
          (((List.range lay.OT).filter fun k => decide (k ∉ sr2lagCrO φ τ)).getD m 0))) := by
    refine sr2lalb_bits_congr fun m _ => ?_
    unfold sr2lagOTb sr2lagBit
    rw [Nat.testBit_div_two_pow, Nat.add_comm _ lay.UT]
    rfl
  rw [eF, eO, hF, hO, Finset.sum_range_add, Nat.add_comm, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < lay.OT := Finset.mem_range.mp hk
    unfold sr2lake3TC sr2lake3TI
    simp only [hk', if_true]
    by_cases hc : k ∈ sr2lagCrO φ τ
    · simp [hc]
    · have hidx := sr2lake3_idxOf_filter (fun k => decide (k ∉ sr2lagCrO φ τ)) hk'
        (by simpa using hc)
      have hlen : (sr2lagCmF φ τ).length =
          ((List.range lay.FT).filter fun k => decide (k ∉ sr2lagCrF φ τ)).length := rfl
      simp only [hc, decide_false, decide_true, not_false_eq_true, true_and, if_false,
        Bool.false_eq_true, Bool.not_eq_true']
      unfold sr2lagCmO
      rw [hidx, pow_add]
      split_ifs <;> simp
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < lay.FT := Finset.mem_range.mp hk
    unfold sr2lake3TC sr2lake3TI
    simp only [show ¬ lay.OT + k < lay.OT by omega, if_false, Nat.add_sub_cancel_left,
      ← Nat.add_assoc]
    by_cases hc : k ∈ sr2lagCrF φ τ
    · simp [hc]
    · have hidx := sr2lake3_idxOf_filter (fun k => decide (k ∉ sr2lagCrF φ τ)) hk'
        (by simpa using hc)
      unfold sr2lagCmF
      simp only [hc, decide_false, decide_true, not_false_eq_true, true_and, if_false]
      rw [hidx]

/-- **The non-crossing word of a donor pool** as a descriptor scatter. -/
theorem sr2lake3_ncOf (a' : ℕ) :
    sr2lagNcOf φ τ a' = ∑ k ∈ range (lay.OS + lay.FS),
      if sr2lake3SC φ τ k = false ∧ a'.testBit (lay.US + k) = true then 2 ^ sr2lake3SI φ τ k
      else 0 := by
  unfold sr2lagNcOf
  rw [sr2lake3_bits_two (sr2lagNcF φ τ).length (sr2lagNcO φ τ).length
    (fun m => sr2lagFSb lay a' ((sr2lagNcF φ τ).getD m 0))
    (fun m => sr2lagOSb lay a' ((sr2lagNcO φ τ).getD m 0))]
  have hF := sr2lake3_bits_filter (fun k => decide (k ∉ sr2lagDCrF φ τ))
    (fun k => a'.testBit (lay.US + lay.OS + k)) lay.FS
  have hO := sr2lake3_bits_filter (fun k => decide (k ∉ sr2lagDCrO φ τ))
    (fun k => a'.testBit (lay.US + k)) lay.OS
  have eF : sr2lagBits (sr2lagNcF φ τ).length (fun m => sr2lagFSb lay a' ((sr2lagNcF φ τ).getD m 0)) =
      sr2lagBits ((List.range lay.FS).filter fun k => decide (k ∉ sr2lagDCrF φ τ)).length
        (fun m => a'.testBit (lay.US + lay.OS +
          (((List.range lay.FS).filter fun k => decide (k ∉ sr2lagDCrF φ τ)).getD m 0))) := by
    refine sr2lalb_bits_congr fun m _ => ?_
    unfold sr2lagFSb sr2lagBit
    rw [Nat.testBit_div_two_pow, Nat.add_comm _ (lay.US + lay.OS)]
    rfl
  have eO : sr2lagBits (sr2lagNcO φ τ).length (fun m => sr2lagOSb lay a' ((sr2lagNcO φ τ).getD m 0)) =
      sr2lagBits ((List.range lay.OS).filter fun k => decide (k ∉ sr2lagDCrO φ τ)).length
        (fun m => a'.testBit (lay.US +
          (((List.range lay.OS).filter fun k => decide (k ∉ sr2lagDCrO φ τ)).getD m 0))) := by
    refine sr2lalb_bits_congr fun m _ => ?_
    unfold sr2lagOSb sr2lagBit
    rw [Nat.testBit_div_two_pow, Nat.add_comm _ lay.US]
    rfl
  rw [eF, eO, hF, hO, Finset.sum_range_add, Nat.add_comm, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < lay.OS := Finset.mem_range.mp hk
    unfold sr2lake3SC sr2lake3SI
    simp only [hk', if_true]
    by_cases hc : k ∈ sr2lagDCrO φ τ
    · simp [hc]
    · have hidx := sr2lake3_idxOf_filter (fun k => decide (k ∉ sr2lagDCrO φ τ)) hk'
        (by simpa using hc)
      have hlen : (sr2lagNcF φ τ).length =
          ((List.range lay.FS).filter fun k => decide (k ∉ sr2lagDCrF φ τ)).length := rfl
      simp only [hc, decide_false, decide_true, not_false_eq_true, true_and, if_false,
        Bool.false_eq_true, Bool.not_eq_true']
      unfold sr2lagNcO
      rw [hidx, pow_add]
      split_ifs <;> simp
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < lay.FS := Finset.mem_range.mp hk
    unfold sr2lake3SC sr2lake3SI
    simp only [show ¬ lay.OS + k < lay.OS by omega, if_false, Nat.add_sub_cancel_left,
      ← Nat.add_assoc]
    by_cases hc : k ∈ sr2lagDCrF φ τ
    · simp [hc]
    · have hidx := sr2lake3_idxOf_filter (fun k => decide (k ∉ sr2lagDCrF φ τ)) hk'
        (by simpa using hc)
      unfold sr2lagNcF
      simp only [hc, decide_false, decide_true, not_false_eq_true, true_and, if_false]
      rw [hidx]

end Aff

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
# W16(a) affine kind, piece D: the relative maps are injective (`ModSr2LayAffineKindOKInj`)

Prefix `sr2lakoj`. On valid positions `(β, p, i)` (`p` a slot of the section, `i < 17`) the fixed
and omitted relative maps `sr2lagSrcF φ τ`, `sr2lagSrcO φ τ` are injective (`sr2lakoj_srcF_inj`,
`sr2lakoj_srcO_inj`): the slot permutations are permutations and orientations are invertible.
Used for `σ ≤ FS + OS` (crossing receiver targets ↦ distinct donor sources).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Slot permutations are injective on slots. -/
theorem sr2lakoj_perm_inj {n d q q' : ℕ} (hq : q < n) (hq' : q' < n)
    (h : sr2lagPerm n d q = sr2lagPerm n d q') : q = q' := by
  unfold sr2lagPerm at h
  have hnd := (sr2lalb_permList_perm n d).nodup_iff.2 List.nodup_range
  have hlen := sr2lalb_permList_len n d
  generalize (List.permutations (List.range n)).getD (d % Nat.factorial n) (List.range n) = l
    at h hnd hlen
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
  exact (List.Nodup.getElem_inj_iff hnd).1 h

/-- Inverse slot permutations are injective on slots. -/
theorem sr2lakoj_permInv_inj {n d p p' : ℕ} (hp : p < n) (hp' : p' < n)
    (h : sr2lagPermInv n d p = sr2lagPermInv n d p') : p = p' := by
  rw [← sr2lalb_perm_permInv (d := d) hp, ← sr2lalb_perm_permInv (d := d) hp', h]

theorem sr2lakoj_affInv_apply (g : SrAff17) (j : ZMod 17) :
    sr2lagAffInv g (srAff17Apply g j) = j := by
  unfold sr2lagAffInv srAff17Apply
  rw [add_sub_cancel_right, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-- The affine step `i ↦ (g'⁻¹ (g i + s)).val` is injective on `i < 17`. -/
theorem sr2lakoj_aff_inj (g g' : SrAff17) (s : ZMod 17) {i i' : ℕ} (hi : i < 17) (hi' : i' < 17)
    (h : (sr2lagAffInv g' (srAff17Apply g (i : ZMod 17) + s)).val =
      (sr2lagAffInv g' (srAff17Apply g (i' : ZMod 17) + s)).val) : i = i' := by
  have h1 := ZMod.val_injective _ h
  unfold sr2lagAffInv at h1
  have hu : ((g'.1⁻¹ : (ZMod 17)ˣ) : ZMod 17) ≠ 0 := Units.ne_zero _
  have h2 := mul_left_cancel₀ hu h1
  have h3 : srAff17Apply g (i : ZMod 17) = srAff17Apply g (i' : ZMod 17) := by
    linear_combination h2
  have h4 : (i : ZMod 17) = (i' : ZMod 17) := by
    have := congrArg (sr2lagAffInv g) h3
    rwa [sr2lakoj_affInv_apply, sr2lakoj_affInv_apply] at this
  have := congrArg ZMod.val h4
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at this

section Rel

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- **The fixed relative map is injective on valid positions.** -/
theorem sr2lakoj_srcF_inj (τ : Sr2lagTb) {β p i β' p' i' : ℕ} (hp : p < (lay.ty β).nF)
    (hp' : p' < (lay.ty β').nF) (hi : i < 17) (hi' : i' < 17)
    (h : sr2lagSrcF φ τ (β, p, i) = sr2lagSrcF φ τ (β', p', i')) : (β, p, i) = (β', p', i') := by
  simp only [sr2lagSrcF, Prod.mk.injEq] at h
  obtain ⟨rfl, h2, h3⟩ := h
  unfold sr2lagFSlot at h2
  have hqq := sr2lakoj_perm_inj (sr2lalb_permInv_lt hp) (sr2lalb_permInv_lt hp') h2
  have hpp := sr2lakoj_permInv_inj hp hp' hqq
  subst hpp
  rw [sub_eq_add_neg, sub_eq_add_neg] at h3
  rw [sr2lakoj_aff_inj _ _ _ hi hi' h3]

/-- **The omitted relative map is injective on valid positions.** -/
theorem sr2lakoj_srcO_inj (τ : Sr2lagTb) {β p i β' p' i' : ℕ} (hp : p < (lay.ty β).nO)
    (hp' : p' < (lay.ty β').nO) (hi : i < 17) (hi' : i' < 17)
    (h : sr2lagSrcO φ τ (β, p, i) = sr2lagSrcO φ τ (β', p', i')) : (β, p, i) = (β', p', i') := by
  simp only [sr2lagSrcO, Prod.mk.injEq] at h
  obtain ⟨rfl, h2, h3⟩ := h
  unfold sr2lagOSlot at h2
  have hqq := sr2lakoj_perm_inj (sr2lalb_permInv_lt hp) (sr2lalb_permInv_lt hp') h2
  have hpp := sr2lakoj_permInv_inj hp hp' hqq
  subst hpp
  have e : ∀ x A B C : ZMod 17, x - A - B + C = x + (C - A - B) := fun x A B C => by ring
  rw [e, e] at h3
  rw [sr2lakoj_aff_inj _ _ _ hi hi' h3]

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
# W16(a) affine kind, piece D: `Sr2lcFamOK` of rectangle families (`ModSr2LayAffineKindOK`)

Generic layer (prefix `sr2lako`), independent of the prime-17 geometry. A **rectangle family**
`sr2lakoFam nd rad F lab pe peB si tile inst π rd` has frames `F φ` on the pool range
(`nPv = nP`), tuples `sr2lvtTups inst π (F φ) rd ξ (lab φ)` and edge map `(lab φ).etup`; the
affine family is one (`sr2lakFamOf_eq`).

`sr2lako_famOK` assembles `Sr2lcFamOK` from:
* `hframe` (piece A): frame soundness at good digits;
* `hlab` (piece B): `Sr2lvtLabOK ∧ Sr2lvtRpOK` at good digits;
* `Sr2lakoSizeOK` (piece C): the size fields `price, tlog, tsz, hist, isize, work, sizes, sz`
  (kind-agnostic, stated on any `Sr2lcFam`);
* `keycls` (geometry);
* `Sr2lakoChild` (per labelling: `sig_len`, `sig_le`, `pop_lt`, `child_R`, `child_G`, `0 ≤ A`);
* `Sr2lakoPeOK` (`pe_step, pe_init, pe_word, pe_final`).
The tuple fields `shape, exact_cnt, exact_sum, etup_lt, inc, pre_ne, epre_lt` and `cand`
(`cand ≤ capA·lMass ≤ N^η Ω` with `sizes.capA`, `sr2lvkdt_ok`, `sr2lvkdt_omega`) are proved here.

`sr2lako_famOK_deg`: the same for the degenerate family `sr2lakDegFam` (`numR = 0 ∨ numJ = 0`):
it has digits and an estimator like the positive family but no tuples. Everything but the size
fields, `keycls` and `pe_step/pe_init/pe_word` is proved (frame soundness at good digits from
`Sr2lakoDegFr`; `pe_final` is vacuous). The degenerate datum carries real point data
(`Sr2lakDeg.pts`), so `keycls` is the same geometric bound as for good frames.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Rectangle families -/

/-- **A rectangle family**: frames and labellings per digit vector, estimator, tile. -/
def sr2lakoFam {numR numI numJ w nP : ℕ} (nd rad : ℕ)
    (F : (Fin nd → Fin rad) → Sr2lcFrame numR numJ nP)
    (lab : (Fin nd → Fin rad) → Sr2lvtLab numR numJ nP) (pe : List ℕ → ℕ) (peB si : ℕ)
    (tile : ℚ × ℚ × ℚ) (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (rd : Sr2lcRd numI w) : Sr2lcFam numR numJ w nP where
  nd := nd
  rad := rad
  nPv := nP
  hPv := le_rfl
  frame := F
  tups φ ξ := sr2lvtTups inst π (F φ) rd ξ (lab φ)
  etup φ := (lab φ).etup
  pe := pe
  peB := peB
  si := si
  tile := tile

/-- The affine family is a rectangle family. -/
theorem sr2lakFamOf_eq {numR numI numJ w nP : ℕ} (fd : Sr2lakFD numR numJ w nP)
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) :
    sr2lakFamOf fd inst π rd = sr2lakoFam fd.nd fd.rad (fun φ => (fd.dat φ).frame π)
      (fun φ => (fd.dat φ).lab) fd.pe fd.peB fd.si fd.tile inst π rd := rfl

/-! ## 2. Hypothesis bundles -/

section Bundles

variable (S : Sr2NodeSpec) (L : Sr2LaySpec) (menu : List (List IncFactor × ℕ)) (N : ℕ)
  (es : List ℕ) (η : ℚ) (C0 : ℝ) (K0 : ℕ) {numR numI numJ w nP : ℕ}
  (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)

/-- **The size fields** of `Sr2lcFamOK` (piece C), on any family. -/
structure Sr2lakoSizeOK (fam : Sr2lcFam numR numJ w nP) : Prop where
  price : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ((fam.frame φ).nOut : ℝ) *
      (2 : ℝ) ^ ((((fam.frame φ).ent.2 * (fam.frame φ).t : ℕ) : ℝ) *
      incMixPrice (fam.frame φ).ent.1) * (2 : ℝ) ^ w ≤
    sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + η)
  tlog : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB →
    (fam.frame φ).ent.2 * (fam.frame φ).t ≤ K0 * (Nat.log2 N + 1)
  tsz : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → (fam.frame φ).t ≤ K0 * (Nat.log2 N + 1) ∧
    numR * numJ ≤ 2 ^ ((fam.frame φ).ent.2 * (fam.frame φ).t * K0)
  hist : numR ≤ srExpSizeExact N fam.tile.1 ∧ numI ≤ srExpSizeExact N fam.tile.2.1 ∧
    numJ ≤ srExpSizeExact N fam.tile.2.2 ∧
    (N : ℝ) ^ (matrixCurve (fam.tile.1 : ℝ) (fam.tile.2.1 : ℝ) (fam.tile.2.2 : ℝ)) * (2 : ℝ) ^ w ≤
      sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + η)
  isize : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ((fam.frame φ).nOut : ℝ) *
      (incSize (fam.frame φ).dims (fam.frame φ).t (2 * 2 ^ w) : ℝ) ≤
    sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + η)
  work : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB →
    (sr2lcWork inst (fam.pv π) rd (fam.frame φ) (fam.tups φ sr2lcξ0).length : ℝ) ≤
      sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + η)
  sizes : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ∀ ξ, ∀ c ∈ fam.tups φ ξ,
    let cs := sr2stChild S L N es c.sig c.pop false
    c.cI ≤ srExpSizeExact N (cs.A - cs.X + sr2LSlack / 4 + η) ∧
      c.cJ ≤ srExpSizeExact N (cs.B - cs.G + sr2LSlack / 4 + η) ∧
      c.ti.capA ≤ srExpSizeExact N (cs.A + sr2LSlack / 4 + η)
  sz : fam.nd ≤ N ^ K0 ∧ fam.rad ≤ N ^ K0 ∧ (∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB →
    ((fam.frame φ).nCls ≤ N ^ K0 ∧ (fam.frame φ).nOut ≤ N ^ K0 ∧
      (fam.frame φ).nCls ≤ numR * fam.nPv)) ∧ fam.nPv ≤ N ^ K0

/-- **The key-class field** of `Sr2lcFamOK`. -/
def Sr2lakoKeycls (fam : Sr2lcFam numR numJ w nP) : Prop :=
  ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ∀ (D : Fin numR × Fin fam.nPv),
    (((Finset.univ.filter fun P =>
        (fam.frame φ).bin P = (fam.frame φ).bin D ∧ (fam.frame φ).row P = (fam.frame φ).row D).card :
        ℕ) : ℝ) ≤
      sr2lcPow C0 K0 N (L.k (es.map (srExchRate N)) + sr2LSlack / 4 + η)

/-- **The estimator fields** of `Sr2lcFamOK`. -/
structure Sr2lakoPeOK (fam : Sr2lcFam numR numJ w nP) : Prop where
  pe_step : ∀ pre : List ℕ, pre.length < fam.nd → (∀ x ∈ pre, x < fam.rad) →
    ∃ d < fam.rad, fam.pe (pre ++ [d]) ≤ fam.pe pre
  pe_init : fam.pe [] ≤ fam.peB
  pe_word : ∀ pre : List ℕ, fam.pe pre ≤ N ^ K0
  pe_final : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ∀ p < L.np, ∀ α < L.na p,
    sr2lcMoment S L N es (fam.tups φ sr2lcξ0) p α ≤
      sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) -
        L.gain p α (es.map (srExchRate N)) + sr2LSlack / 4 + η)

/-- **Child facts of a labelling**: per tuple, the crossing list has one entry per spec block,
each `O(log N)`, the population is a spec population, and the unswapped child state has
`R ≥ 0`, `G ≤ B`, `G ≤ A` and `A ≥ 0`. -/
def Sr2lakoChild (lab : Sr2lvtLab numR numJ nP) : Prop :=
  ∀ τ < lab.nT, (lab.sig τ).length = L.nb ∧ (∀ σ ∈ lab.sig τ, σ ≤ K0 * (Nat.log2 N + 1)) ∧
    lab.pop τ < L.np ∧ 0 ≤ (sr2stChild S L N es (lab.sig τ) (lab.pop τ) false).R ∧
    (sr2stChild S L N es (lab.sig τ) (lab.pop τ) false).G ≤
      (sr2stChild S L N es (lab.sig τ) (lab.pop τ) false).B ∧
    (sr2stChild S L N es (lab.sig τ) (lab.pop τ) false).G ≤
      (sr2stChild S L N es (lab.sig τ) (lab.pop τ) false).A ∧
    0 ≤ (sr2stChild S L N es (lab.sig τ) (lab.pop τ) false).A

end Bundles

/-! ## 3. The rectangle family is checked -/

section Rect

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {menu : List (List IncFactor × ℕ)} {N : ℕ}
  {es : List ℕ} {η : ℚ} {C0 : ℝ} {K0 : ℕ} {numR numI numJ w nP : ℕ}
  {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {rd : Sr2lcRd numI w}
  {nd rad : ℕ} {F : (Fin nd → Fin rad) → Sr2lcFrame numR numJ nP}
  {lab : (Fin nd → Fin rad) → Sr2lvtLab numR numJ nP} {pe : List ℕ → ℕ} {peB si : ℕ}
  {tile : ℚ × ℚ × ℚ}

/-- Members of the tuple system are labelled tuples. -/
theorem sr2lako_mem {φ : Fin nd → Fin rad} {ξ : ℕ → ZMod (2 ^ w)} {c : Sr2Tup numR numJ w nP}
    (hc : c ∈ (sr2lakoFam nd rad F lab pe peB si tile inst π rd).tups φ ξ) :
    ∃ τ < (lab φ).nT, c.pop = (lab φ).pop τ ∧ c.sig = (lab φ).sig τ := by
  obtain ⟨τ, hτ, rfl⟩ := sr2lvt_mem inst π (F φ) rd ξ (lab φ) hc
  exact ⟨τ, hτ, rfl, rfl⟩

/-- **`Sr2lcFamOK` of a rectangle family.** -/
theorem sr2lako_famOK (hrad : 0 < rad) (hN : 1 ≤ N) (hη : 0 ≤ η) (hC : 1 ≤ C0)
    (hmono : ∀ v < numR, rd.eOff v ≤ rd.eOff (v + 1))
    (hframe : ∀ φ, pe (sr2lcDigits φ) ≤ peB → Sr2lcFrameOK menu inst π (F φ))
    (hlab : ∀ φ, pe (sr2lcDigits φ) ≤ peB →
      Sr2lvtLabOK inst π (F φ) (lab φ) ∧ Sr2lvtRpOK inst π (F φ) (lab φ))
    (hch : ∀ φ, pe (sr2lcDigits φ) ≤ peB → Sr2lakoChild S L N es K0 (lab φ))
    (hS : Sr2lakoSizeOK S L N es η C0 K0 inst π rd
      (sr2lakoFam nd rad F lab pe peB si tile inst π rd))
    (hkey : Sr2lakoKeycls L N es η C0 K0 (sr2lakoFam nd rad F lab pe peB si tile inst π rd))
    (hpe : Sr2lakoPeOK S L N es η C0 K0 (sr2lakoFam nd rad F lab pe peB si tile inst π rd)) :
    Sr2lcFamOK S L menu N es η C0 K0 inst π rd
      (sr2lakoFam nd rad F lab pe peB si tile inst π rd) := by
  have hok := fun φ (hφ : pe (sr2lcDigits φ) ≤ peB) =>
    sr2lvkdt_ok inst π (F φ) rd (lab φ) (hlab φ hφ).1 (hlab φ hφ).2 hmono
  have hchc : ∀ φ, pe (sr2lcDigits φ) ≤ peB → ∀ ξ, ∀ c ∈
      (sr2lakoFam nd rad F lab pe peB si tile inst π rd).tups φ ξ,
      c.sig.length = L.nb ∧ (∀ σ ∈ c.sig, σ ≤ K0 * (Nat.log2 N + 1)) ∧ c.pop < L.np ∧
      0 ≤ (sr2stChild S L N es c.sig c.pop false).R ∧
      (sr2stChild S L N es c.sig c.pop false).G ≤ (sr2stChild S L N es c.sig c.pop false).B ∧
      (sr2stChild S L N es c.sig c.pop false).G ≤ (sr2stChild S L N es c.sig c.pop false).A ∧
      0 ≤ (sr2stChild S L N es c.sig c.pop false).A := by
    intro φ hφ ξ c hc
    obtain ⟨τ, hτ, hp, hs⟩ := sr2lako_mem hc
    rw [hp, hs]
    exact hch φ hφ τ hτ
  exact {
    rad_pos := hrad
    frame := hframe
    price := hS.price
    tlog := hS.tlog
    tsz := hS.tsz
    hist := hS.hist
    isize := hS.isize
    keycls := fun φ hφ D => hkey φ hφ D
    shape := fun φ hφ => (hok φ hφ).1
    exact_cnt := fun φ hφ => (hok φ hφ).2.1
    exact_sum := fun φ hφ => (hok φ hφ).2.2.1
    etup_lt := fun φ hφ => (hok φ hφ).2.2.2.1
    inc := fun φ hφ => (hok φ hφ).2.2.2.2.1
    cand := fun φ hφ τ hτ => by
      have h8 := (hok φ hφ).2.2.2.2.2.2.2 τ hτ
      have hmem := List.getElem_mem hτ
      have hcap := (hS.sizes φ hφ sr2lcξ0 _ hmem).2.2
      have hA := (hchc φ hφ sr2lcξ0 _ hmem).2.2.2.2.2.2
      refine le_trans ?_ (sr2lvkdt_omega hN _ _ (add_nonneg (by sr2_slack) hη) hA
        (by simpa only [add_assoc] using hcap) hC K0)
      exact_mod_cast h8
    work := hS.work
    pop_lt := fun φ hφ ξ c hc => (hchc φ hφ ξ c hc).2.2.1
    sig_len := fun φ hφ ξ c hc => (hchc φ hφ ξ c hc).1
    sig_le := fun φ hφ ξ c hc => (hchc φ hφ ξ c hc).2.1
    child_R := fun φ hφ ξ c hc => (hchc φ hφ ξ c hc).2.2.2.1
    child_G := fun φ hφ ξ c hc => ⟨(hchc φ hφ ξ c hc).2.2.2.2.1, (hchc φ hφ ξ c hc).2.2.2.2.2.1⟩
    pre_ne := fun φ hφ => (hok φ hφ).2.2.2.2.2.1
    sizes := hS.sizes
    epre_lt := fun φ hφ => (hok φ hφ).2.2.2.2.2.2.1
    pe_step := hpe.pe_step
    pe_init := hpe.pe_init
    pe_word := hpe.pe_word
    sz := hS.sz
    pe_final := hpe.pe_final }

end Rect

/-! ## 4. The degenerate family -/

section Deg

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {menu : List (List IncFactor × ℕ)} {N : ℕ}
  {es : List ℕ} {η : ℚ} {C0 : ℝ} {K0 : ℕ} {numR numI numJ w nP : ℕ}
  {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {rd : Sr2lcRd numI w}

/-- **Frame soundness of the degenerate frame** at a digit vector from the entry, `numI ≤ BC^t`
and the local tables (no donors, so the point conditions are vacuous). -/
theorem sr2lako_deg_frame (d : Sr2lakDeg numR numJ nP) (φ : Fin d.nd → Fin d.rad)
    (hnone : Fin numR → Fin numJ → False)
    (hent : d.ent φ ∈ menu) (hI : numI ≤ (incMixDims (d.ent φ).1 (d.ent φ).2).BC ^ d.t)
    (hRP : (d.pts φ).nRP ≤ (incMixDims (d.ent φ).1 (d.ent φ).2).AC ^ d.t)
    (hMP : (d.pts φ).nMP ≤ (incMixDims (d.ent φ).1 (d.ent φ).2).AB ^ d.t)
    (hloc : Sr2lakLocOK (d.ent φ) (d.loc φ)) :
    Sr2lcFrameOK menu inst π (sr2lakfFrame (d.ent φ) d.t (d.loc φ) (d.pts φ) π) :=
  sr2lakf_ok hent hI hRP hMP hloc ⟨fun v j _ => (hnone v j).elim,
    fun v _ j _ _ _ _ _ _ => (hnone v j).elim⟩

/-- **The frame inputs of a degenerate datum** at a digit vector: entry on the menu, the three
size bounds and the local tables. -/
def Sr2lakoDegFr (menu : List (List IncFactor × ℕ)) (numI : ℕ) (d : Sr2lakDeg numR numJ nP)
    (φ : Fin d.nd → Fin d.rad) : Prop :=
  d.ent φ ∈ menu ∧ numI ≤ (incMixDims (d.ent φ).1 (d.ent φ).2).BC ^ d.t ∧
    (d.pts φ).nRP ≤ (incMixDims (d.ent φ).1 (d.ent φ).2).AC ^ d.t ∧
    (d.pts φ).nMP ≤ (incMixDims (d.ent φ).1 (d.ent φ).2).AB ^ d.t ∧
    Sr2lakLocOK (d.ent φ) (d.loc φ)

/-- **`Sr2lcFamOK` of the degenerate family** (`numR = 0 ∨ numJ = 0`): from the frame inputs at
good digits, the size fields, `keycls` and the estimator fields `pe_step, pe_init, pe_word`
(`pe_final` is vacuous: there are no tuples). -/
theorem sr2lako_famOK_deg (d : Sr2lakDeg numR numJ nP) (h : ¬ (0 < numR ∧ 0 < numJ))
    (hC : 0 ≤ C0) (hN : 1 ≤ N) (hrad : 0 < d.rad)
    (hfr : ∀ φ, d.pe (sr2lcDigits φ) ≤ d.peB → Sr2lakoDegFr menu numI d φ)
    (hS : Sr2lakoSizeOK S L N es η C0 K0 inst π rd (sr2lakDegFam (w := w) d π))
    (hkey : Sr2lakoKeycls L N es η C0 K0 (sr2lakDegFam (w := w) d π))
    (hstep : ∀ pre : List ℕ, pre.length < d.nd → (∀ x ∈ pre, x < d.rad) →
      ∃ x < d.rad, d.pe (pre ++ [x]) ≤ d.pe pre)
    (hinit : d.pe [] ≤ d.peB) (hword : ∀ pre : List ℕ, d.pe pre ≤ N ^ K0) :
    Sr2lcFamOK S L menu N es η C0 K0 inst π rd (sr2lakDegFam (w := w) d π) := by
  have hnone : ∀ (v : Fin numR) (j : Fin numJ), False := fun v j => h ⟨v.pos, j.pos⟩
  have hpow : ∀ r : ℚ, 0 ≤ sr2lcPow C0 K0 N r := fun r => by
    unfold sr2lcPow
    have : (0 : ℝ) ≤ Real.log (N : ℝ) + 1 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN); linarith
    positivity
  exact {
    rad_pos := hrad
    frame := fun φ hφ => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hfr φ hφ
      exact sr2lako_deg_frame d φ hnone h1 h2 h3 h4 h5
    price := hS.price
    tlog := hS.tlog
    tsz := hS.tsz
    hist := hS.hist
    isize := hS.isize
    keycls := fun φ hφ D => hkey φ hφ D
    shape := fun _ _ _ => rfl
    exact_cnt := fun φ _ ξ v p _ _ a => by
      show sr2stFCnt [] p a = _
      rw [card_eq_zero.2 (eq_empty_of_forall_notMem fun q _ => hnone v q.2.1)]; rfl
    exact_sum := fun φ _ ξ v p _ _ a => by
      show sr2stFSum [] p a = _
      rw [sum_eq_zero fun q _ => (hnone v q.2.1).elim]; rfl
    etup_lt := fun φ _ x _ => (hnone x.1 x.2.1).elim
    inc := fun φ _ ξ τ hτ => absurd hτ (by simp [sr2lakDegFam])
    cand := fun φ _ τ hτ => absurd hτ (by simp [sr2lakDegFam])
    work := hS.work
    pop_lt := fun φ _ ξ c hc => absurd hc (by simp [sr2lakDegFam])
    sig_len := fun φ _ ξ c hc => absurd hc (by simp [sr2lakDegFam])
    sig_le := fun φ _ ξ c hc => absurd hc (by simp [sr2lakDegFam])
    child_R := fun φ _ ξ c hc => absurd hc (by simp [sr2lakDegFam])
    child_G := fun φ _ ξ c hc => absurd hc (by simp [sr2lakDegFam])
    pre_ne := fun φ _ ξ c hc => absurd hc (by simp [sr2lakDegFam])
    sizes := hS.sizes
    epre_lt := fun φ _ ξ c hc => absurd hc (by simp [sr2lakDegFam])
    pe_step := hstep
    pe_init := hinit
    pe_word := hword
    sz := hS.sz
    pe_final := fun φ _ p _ α _ => by
      show sr2lcMoment S L N es [] p α ≤ _
      simp only [sr2lcMoment, List.filter_nil, List.map_nil, List.sum_nil]
      exact hpow _ }

end Deg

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
# W16(a) affine kind, piece D: generic counting for crossing bounds (`ModSr2LayAffineKindOKCross`)

Prefix `sr2lakox`. Geometry-free list counting used to bound the crossing counts of the affine
labelling (`sr2lagSigG`, `sr2lagCrF/CrO`):
* `sr2lakox_sum_groups_le`: per-group counts of a list sum to at most its length;
* `sr2lakox_cross_le`: if a filter over indices `k < n ≤ |PT|` of a position list
  `PT` (entries at distinct indices distinct) selects positions whose (injective) image lies in a list `PS`, the filter has at most
  `|PS|` elements (crossing targets ≤ donor sources).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- **Per-group counts** of a list sum to at most its length. -/
theorem sr2lakox_sum_groups_le {α : Type*} (l : List α) (h : α → ℕ) (G : ℕ) :
    ∑ g ∈ range G, (l.filter fun x => decide (h x = g)).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have e : ∀ g, ((x :: l).filter fun y => decide (h y = g)).length =
        (l.filter fun y => decide (h y = g)).length + (if h x = g then 1 else 0) := by
      intro g; by_cases hg : h x = g <;> simp [hg]
    simp only [e, sum_add_distrib, List.length_cons]
    have h1 : ∑ g ∈ range G, (if h x = g then 1 else 0) ≤ 1 := by
      rw [sum_ite_eq]; split_ifs <;> omega
    omega

/-- **Crossing targets are at most the donor sources.** -/
theorem sr2lakox_cross_le {α : Type*} [DecidableEq α] (PT PS : List α) (d : α)
    (hT : ∀ k < PT.length, ∀ k' < PT.length, PT.getD k d = PT.getD k' d → k = k')
    (f : α → α) (hinj : ∀ x ∈ PT, ∀ y ∈ PT, f x = f y → x = y) (P : α → Bool)
    (hS : ∀ x ∈ PT, P (f x) = true → f x ∈ PS) {n : ℕ} (hn : n ≤ PT.length) :
    ((List.range n).filter fun k => P (f (PT.getD k d))).length ≤ PS.length := by
  set l := (List.range n).filter fun k => P (f (PT.getD k d))
  have hnd : l.Nodup := List.nodup_range.filter _
  have hmem : ∀ k ∈ l, k < PT.length ∧ P (f (PT.getD k d)) = true := by
    intro k hk
    simp only [l, List.mem_filter, List.mem_range] at hk
    exact ⟨by omega, hk.2⟩
  have hget : ∀ k ∈ l, PT.getD k d ∈ PT := fun k hk => by
    rw [List.getD_eq_getElem _ _ (hmem k hk).1]; exact List.getElem_mem _
  rw [← List.toFinset_card_of_nodup hnd]
  refine le_trans ?_ (List.toFinset_card_le PS)
  refine Finset.card_le_card_of_injOn (fun k => f (PT.getD k d)) ?_ ?_
  · intro k hk
    have hk' := List.mem_toFinset.1 hk
    exact List.mem_toFinset.2 (hS _ (hget k hk') (hmem k hk').2)
  · intro k₁ hk₁ k₂ hk₂ he
    have h1 := List.mem_toFinset.1 hk₁
    have h2 := List.mem_toFinset.1 hk₂
    have e := hinj _ (hget k₁ h1) _ (hget k₂ h2) he
    exact hT _ (hmem k₁ h1).1 _ (hmem k₂ h2).1 e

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
# W16(a) affine kind, piece D: child states of affine tuples (`ModSr2LayAffineKindOKChild`)

Prefix `sr2lakoc`. For an affine layout spec (`L.kind = .affine`, `Sr2LaySpecOK S L`) every
block is `.affine a pw` with populations `(y, t, 0, 0)` (main and pure). The unswapped child
state of a population-`p` tuple (`p < 2`) with crossing counts `σs` is
`(R − t − σ/n, A, B − y, X, G + σ/n)` (mixed, `n = max 1 (log₂ N)`). From the ledger of each
block (`Sr2BlockOK`: `R − t − F.target − O.target ≥ ε`, `B − w − y − F.source − O.source ≥ ε`,
`G < w`, `min(A, B) ≥ 3/4 + ε`) and `Sr2LaySpecOK.cross` (`G + F.source + O.source + ε ≤ A`):

`sr2lakoc_child`: if the crossings are at most the mixed section target bits and at most the
mixed section source bits, both up to the slack `ε = sr2LSlack`,
`σ/n ≤ Σ λ_j (F.target + O.target)_j + ε` and `σ/n ≤ Σ λ_j (F.source + O.source)_j + ε`,
then `R ≥ 0`, `G ≤ B`, `G ≤ A` and `A ≥ 0` (the `child_R`/`child_G` fields and the
`0 ≤ A` used by `cand`).

`sr2lakoc_labChild` packages this with `sig_len`, `sig_le`, `pop_lt` into `Sr2lakoChild` for
any labelling with populations `< 2 = L.np`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Section target rate `F.target + O.target` of an affine block (`0` otherwise). -/
def sr2lakoTgt (b : Sr2Block) : ℚ :=
  match b.lrec with
  | .affine a pw => (sr2LEvalF a pw.1).target + (sr2LEvalO a pw.1 pw.2).target
  | _ => 0

/-- **Ledger facts of an affine block.** -/
theorem sr2lakoc_blk {b : Sr2Block} {a : Sr2Affine} {pw : ℚ × ℚ} (hb : b.lrec = .affine a pw)
    (hok : Sr2BlockOK b) :
    sr2LSlack ≤ b.s.R - a.t - (sr2LEvalF a pw.1).target - (sr2LEvalO a pw.1 pw.2).target ∧
    sr2LSlack ≤ b.s.B - b.w - a.y - (sr2LEvalF a pw.1).source - (sr2LEvalO a pw.1 pw.2).source ∧
    b.s.G < b.w ∧ sr2LSlack ≤ min b.s.A b.s.B - 3 / 4 := by
  unfold Sr2BlockOK at hok
  rw [hb] at hok
  refine ⟨hok.guard (tag := .affine) (by simp [sr2LAffineLog]),
    hok.guard (tag := .affine) (by simp [sr2LAffineLog]), ?_,
    hok.guard (tag := .setup) (by simp [sr2LAffineLog, sr2LStateLog])⟩
  have hm : Sr2Entry.req .order (decide (0 ≤ b.s.X) && decide (b.s.X ≤ b.w) &&
      decide (b.w ≤ b.parent) && decide (0 ≤ b.s.G) && decide (b.s.G < b.w)) ∈
      sr2LAffineLog b.s b.parent b.w b.d a pw none := by
    simp [sr2LAffineLog, sr2LStateLog]
  have := hok.req hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.2

/-- Populations of an affine block. -/
theorem sr2lakoc_pop {b : Sr2Block} {a : Sr2Affine} {pw : ℚ × ℚ} (hb : b.lrec = .affine a pw)
    {p : ℕ} (hp : p < 2) :
    ((sr2stBlockPops b).getD p sr2stPop0).y = a.y ∧ ((sr2stBlockPops b).getD p sr2stPop0).t = a.t ∧
      ((sr2stBlockPops b).getD p sr2stPop0).r = 0 ∧ ((sr2stBlockPops b).getD p sr2stPop0).D = 0 := by
  simp only [sr2stBlockPops, hb]
  interval_cases p <;> simp

/-- Every block of an affine spec is affine. -/
theorem sr2lakoc_aff {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hk : L.kind = .affine) (j : Fin L.nb) : ∃ a pw, (L.blk j).lrec = .affine a pw := by
  have hkj : (L.blk j).lrec.kind = .affine := by
    rcases hL.kind j with h | ⟨h, -⟩
    · rw [h, hk]
    · rw [hk] at h; cases h
  cases h : (L.blk j).lrec with
  | affine a pw => exact ⟨a, pw, rfl⟩
  | visible v _ =>
    rw [h] at hkj; simp only [Sr2LayRec.kind] at hkj; split_ifs at hkj
  | fixed _ => rw [h] at hkj; cases hkj
  | nested _ _ _ => rw [h] at hkj; cases hkj
  | terminal _ _ _ _ => rw [h] at hkj; cases hkj

section Mix

variable (L : Sr2LaySpec) (xs : List ℚ)

theorem sr2lakoc_mix_le (hlam : ∀ j, 0 ≤ L.lam xs j) {f g : Fin L.nb → ℚ} (h : ∀ j, f j ≤ g j) :
    L.mix xs f ≤ L.mix xs g :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hlam j)

theorem sr2lakoc_mix_add (f g : Fin L.nb → ℚ) :
    L.mix xs (fun j => f j + g j) = L.mix xs f + L.mix xs g := by
  simp only [Sr2LaySpec.mix, mul_add, sum_add_distrib]

theorem sr2lakoc_mix_const (hs : ∑ j, L.lam xs j = 1) (c : ℚ) : L.mix xs (fun _ => c) = c := by
  simp only [Sr2LaySpec.mix, ← sum_mul, hs, one_mul]

end Mix

/-- **Child state of an affine tuple.** -/
theorem sr2lakoc_child {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hk : L.kind = .affine) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))
    (σs : List ℕ) {p : ℕ} (hp : p < 2)
    (hR : srExchRate N σs.sum ≤
      L.mix (es.map (srExchRate N)) (fun j => sr2lakoTgt (L.blk j)) + sr2LSlack)
    (hG : srExchRate N σs.sum ≤
      L.mix (es.map (srExchRate N)) (fun j => sr2stCrossCap (L.blk j)) + sr2LSlack) :
    0 ≤ (sr2stChild S L N es σs p false).R ∧
      (sr2stChild S L N es σs p false).G ≤ (sr2stChild S L N es σs p false).B ∧
      (sr2stChild S L N es σs p false).G ≤ (sr2stChild S L N es σs p false).A ∧
      0 ≤ (sr2stChild S L N es σs p false).A := by
  set xs := es.map (srExchRate N) with hxs
  have hlam := hL.lam_nonneg xs hdom
  have hs := hL.lam_sum xs hdom
  have hst := hL.st xs hdom
  -- per-block facts
  have hblk : ∀ j : Fin L.nb,
      (L.pop j p).t + sr2lakoTgt (L.blk j) + sr2LSlack ≤ (L.blk j).s.R ∧
      (L.blk j).s.G + sr2stCrossCap (L.blk j) + sr2LSlack ≤ (L.blk j).s.A ∧
      (L.blk j).s.G + sr2stCrossCap (L.blk j) + sr2LSlack + (L.pop j p).y ≤ (L.blk j).s.B ∧
      0 ≤ (L.blk j).s.A ∧ (L.pop j p).r = 0 ∧ (L.pop j p).D = 0 := by
    intro j
    obtain ⟨a, pw, hb⟩ := sr2lakoc_aff hL hk j
    obtain ⟨h1, h2, h3, h4⟩ := sr2lakoc_blk hb (hL.blk j)
    obtain ⟨py, pt, pr, pD⟩ := sr2lakoc_pop hb hp
    have hc := hL.cross j
    have hcap : sr2stCrossCap (L.blk j) =
        (sr2LEvalF a pw.1).source + (sr2LEvalO a pw.1 pw.2).source := by
      simp only [sr2stCrossCap, hb]
    have htg : sr2lakoTgt (L.blk j) =
        (sr2LEvalF a pw.1).target + (sr2LEvalO a pw.1 pw.2).target := by
      simp only [sr2lakoTgt, hb]
    simp only [Sr2LaySpec.pop] at py pt pr pD ⊢
    rw [py, pt, pr, pD, hcap, htg]
    have hm1 := min_le_left (L.blk j).s.A (L.blk j).s.B
    have hsl : (0 : ℚ) < sr2LSlack := by sr2_slack
    refine ⟨by linarith, by rw [hcap] at hc; linarith, by linarith, by linarith, rfl, rfl⟩
  -- mix
  have mR := sr2lakoc_mix_le L xs hlam (fun j => (hblk j).1)
  have mA := sr2lakoc_mix_le L xs hlam (fun j => (hblk j).2.1)
  have mB := sr2lakoc_mix_le L xs hlam (fun j => (hblk j).2.2.1)
  have mA0 := sr2lakoc_mix_le L xs hlam (fun j => (hblk j).2.2.2.1)
  have mr : L.mix xs (fun j => (L.pop j p).r) = 0 := by
    rw [show (fun j => (L.pop j p).r) = fun _ => (0 : ℚ) from funext fun j => (hblk j).2.2.2.2.1,
      sr2lakoc_mix_const L xs hs]
  have mD : L.mix xs (fun j => (L.pop j p).D) = 0 := by
    rw [show (fun j => (L.pop j p).D) = fun _ => (0 : ℚ) from funext fun j => (hblk j).2.2.2.2.2,
      sr2lakoc_mix_const L xs hs]
  simp only [sr2lakoc_mix_add, sr2lakoc_mix_const L xs hs] at mR mA mB mA0
  have e : sr2stChild S L N es σs p false = (S.st xs).child (L.mix xs fun j => (L.pop j p).y)
      (L.mix xs fun j => (L.pop j p).t) ((S.st xs).G + srExchRate N σs.sum) false
      (L.mix xs fun j => (L.pop j p).r) (L.mix xs fun j => (L.pop j p).D) := rfl
  rw [e, mr, mD, hst]
  simp only [Sr2Lists.child, Sr2LaySpec.st, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- An affine spec has two populations (main, pure). -/
theorem sr2lakoc_np {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hk : L.kind = .affine) : L.np = 2 := by
  obtain ⟨a, pw, hb⟩ := sr2lakoc_aff hL hk ⟨0, hL.nb_pos⟩
  rw [← hL.np ⟨0, hL.nb_pos⟩]
  simp [sr2stBlockPops, hb]

/-- **Child facts of a labelling** for an affine spec: populations `< 2`, one crossing count per
spec block, each `≤ K0 (log₂ N + 1)`, and the total crossing (rate) within the mixed section
targets and sources up to the slack. -/
theorem sr2lakoc_labChild {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hk : L.kind = .affine) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))
    (K0 : ℕ) {numR numJ nP : ℕ} (lab : Sr2lvtLab numR numJ nP)
    (hpop : ∀ τ < lab.nT, lab.pop τ < 2)
    (hlen : ∀ τ < lab.nT, (lab.sig τ).length = L.nb)
    (hle : ∀ τ < lab.nT, ∀ σ ∈ lab.sig τ, σ ≤ K0 * (Nat.log2 N + 1))
    (hR : ∀ τ < lab.nT, srExchRate N (lab.sig τ).sum ≤
      L.mix (es.map (srExchRate N)) (fun j => sr2lakoTgt (L.blk j)) + sr2LSlack)
    (hG : ∀ τ < lab.nT, srExchRate N (lab.sig τ).sum ≤
      L.mix (es.map (srExchRate N)) (fun j => sr2stCrossCap (L.blk j)) + sr2LSlack) :
    Sr2lakoChild S L N es K0 lab := by
  intro τ hτ
  obtain ⟨h1, h2, h3, h4⟩ := sr2lakoc_child hL hk hdom (lab.sig τ) (hpop τ hτ) (hR τ hτ) (hG τ hτ)
  exact ⟨hlen τ hτ, hle τ hτ, by rw [sr2lakoc_np hL hk]; exact hpop τ hτ, h1, h2, h3, h4⟩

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
# W16(a) affine kind, piece D: crossing bounds of the affine labelling (`ModSr2LayAffineKindOKSig`)

Prefix `sr2lakos`. At any digit vector `φ` and base tuple `τ`:
* `sr2lakos_crF_le`, `sr2lakos_crO_le`: the crossing receiver targets map injectively
  (`sr2lakoj_srcF_inj`) to donor source positions, so `|CrF| ≤ FS`, `|CrO| ≤ OS`;
  trivially `|CrF| ≤ FT`, `|CrO| ≤ OT`;
* `sr2lakos_sig_sum_le`: the crossing counts of a tuple sum to at most `FS + OS` and at most
  `FT + OT`; every entry is at most `FT + OT`; there are `nTy` entries.
* `sr2lakos_labChild`: `Sr2lakoChild` of `sr2lagLab` from the layout facts (piece C):
  `nTy = L.nb`, `FT + OT ≤ K0 (log₂ N + 1)`, `(FT + OT)/n ≤ Σλ(F.tgt + O.tgt) + ε`,
  `(FS + OS)/n ≤ Σλ(F.src + O.src) + ε`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Entries of a generic position list at distinct indices are distinct. -/
theorem sr2lakos_gen_idx (N : ℕ) (ms : ℕ → List ℕ) (src : Bool) :
    ∀ k < (sr2lalpGen N ms src).length, ∀ k' < (sr2lalpGen N ms src).length,
      (sr2lalpGen N ms src).getD k (0, 0, 0) = (sr2lalpGen N ms src).getD k' (0, 0, 0) → k = k' := by
  intro k hk k' hk' h
  obtain ⟨β, -, p, -, i, -, -, hg, hkf⟩ := sr2lalp_gen_get N ms src hk
  obtain ⟨β', -, p', -, i', -, -, hg', hkf'⟩ := sr2lalp_gen_get N ms src hk'
  rw [hg, hg'] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rw [hkf, hkf']

theorem sr2lakos_sum_map_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ g ∈ range n, f g :=
  by intros; rfl

section Lay

variable (lay : Sr2lakLay)

theorem sr2lakos_posF (src : Bool) :
    sr2lagPos lay true src = sr2lalpGen lay.nB (fun β => (lay.ty β).fM) src := rfl

theorem sr2lakos_posO (src : Bool) :
    sr2lagPos lay false src = sr2lalpGen lay.nB (fun β => (lay.ty β).oM) src := rfl

theorem sr2lakos_FS : lay.FS = (sr2lagPos lay true true).length := by
  rw [sr2lakos_posF, sr2lalp_gen_len_src]; rfl

theorem sr2lakos_OS : lay.OS = (sr2lagPos lay false true).length := by
  rw [sr2lakos_posO, sr2lalp_gen_len_src]; rfl

theorem sr2lakos_FT : lay.FT = (sr2lagPos lay true false).length := by
  rw [sr2lakos_posF, sr2lalp_gen_len_tgt]; rfl

theorem sr2lakos_OT : lay.OT = (sr2lagPos lay false false).length := by
  rw [sr2lakos_posO, sr2lalp_gen_len_tgt]; rfl

end Lay

section Cross

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2lakos_crF_le (τ : Sr2lagTb) : (sr2lagCrF φ τ).length ≤ lay.FS := by
  unfold sr2lagCrF
  rw [sr2lakos_FS]
  refine sr2lakox_cross_le _ _ (0, 0, 0) ?_ (sr2lagSrcF φ τ) ?_ (sr2lagIsSrcF (lay := lay)) ?_
    (sr2lakos_FT lay).le
  · rw [sr2lakos_posF]; exact sr2lakos_gen_idx _ _ _
  · rintro ⟨β, p, i⟩ hx ⟨β', p', i'⟩ hy h
    rw [sr2lakos_posF, sr2lalp_gen_mem] at hx hy
    exact sr2lakoj_srcF_inj φ τ hx.2.1 hy.2.1 hx.2.2.1 hy.2.2.1 h
  · rintro ⟨β, p, i⟩ hx hs
    rw [sr2lakos_posF, sr2lalp_gen_mem] at hx
    obtain ⟨h1, h2, h3⟩ := sr2lalr_srcF_valid φ τ (i := i) hx.2.1
    rw [sr2lakos_posF]
    rcases e : sr2lagSrcF φ τ (β, p, i) with ⟨β', p', i'⟩
    rw [e] at h1 h2 h3 hs
    simp only at h1 h2 h3
    subst h1
    rw [sr2lalp_gen_mem]
    refine ⟨hx.1, h2, h3, ?_⟩
    simp only [sr2lagIsSrcF] at hs
    simpa using hs

theorem sr2lakos_crO_le (τ : Sr2lagTb) : (sr2lagCrO φ τ).length ≤ lay.OS := by
  unfold sr2lagCrO
  rw [sr2lakos_OS]
  refine sr2lakox_cross_le _ _ (0, 0, 0) ?_ (sr2lagSrcO φ τ) ?_ (sr2lagIsSrcO (lay := lay)) ?_
    (sr2lakos_OT lay).le
  · rw [sr2lakos_posO]; exact sr2lakos_gen_idx _ _ _
  · rintro ⟨β, p, i⟩ hx ⟨β', p', i'⟩ hy h
    rw [sr2lakos_posO, sr2lalp_gen_mem] at hx hy
    exact sr2lakoj_srcO_inj φ τ hx.2.1 hy.2.1 hx.2.2.1 hy.2.2.1 h
  · rintro ⟨β, p, i⟩ hx hs
    rw [sr2lakos_posO, sr2lalp_gen_mem] at hx
    obtain ⟨h1, h2, h3⟩ := sr2lalr_srcO_valid φ τ (i := i) hx.2.1
    rw [sr2lakos_posO]
    rcases e : sr2lagSrcO φ τ (β, p, i) with ⟨β', p', i'⟩
    rw [e] at h1 h2 h3 hs
    simp only at h1 h2 h3
    subst h1
    rw [sr2lalp_gen_mem]
    refine ⟨hx.1, h2, h3, ?_⟩
    simp only [sr2lagIsSrcO] at hs
    simpa using hs

theorem sr2lakos_crF_le_T (τ : Sr2lagTb) : (sr2lagCrF φ τ).length ≤ lay.FT := by
  unfold sr2lagCrF
  exact (List.length_filter_le _ _).trans (List.length_range).le

theorem sr2lakos_crO_le_T (τ : Sr2lagTb) : (sr2lagCrO φ τ).length ≤ lay.OT := by
  unfold sr2lagCrO
  exact (List.length_filter_le _ _).trans (List.length_range).le

/-- The per-type crossing counts sum to at most the total crossing count. -/
theorem sr2lakos_sigG_sum (τ : Sr2lagTb) :
    ∑ g ∈ range lay.nTy, sr2lagSigG φ τ g ≤ (sr2lagCrF φ τ).length + (sr2lagCrO φ τ).length := by
  unfold sr2lagSigG
  rw [sum_add_distrib]
  exact Nat.add_le_add
    (sr2lakox_sum_groups_le _ (fun k => lay.blkTy ((sr2lagPos lay true false).getD k (0, 0, 0)).1) _)
    (sr2lakox_sum_groups_le _ (fun k => lay.blkTy ((sr2lagPos lay false false).getD k (0, 0, 0)).1) _)

theorem sr2lakos_sigG_le (τ : Sr2lagTb) (g : ℕ) : sr2lagSigG φ τ g ≤ lay.FT + lay.OT := by
  unfold sr2lagSigG
  exact Nat.add_le_add (((List.length_filter_le _ _)).trans (sr2lakos_crF_le_T φ τ))
    (((List.length_filter_le _ _)).trans (sr2lakos_crO_le_T φ τ))

variable {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v₀ : Fin numR) (j₀ : Fin numJ)

/-- **Crossing counts of an affine tuple.** -/
theorem sr2lakos_sig (τ : ℕ) :
    ((sr2lagLab φ π v₀ j₀).sig τ).length = lay.nTy ∧
      (∀ σ ∈ (sr2lagLab φ π v₀ j₀).sig τ, σ ≤ lay.FT + lay.OT) ∧
      ((sr2lagLab φ π v₀ j₀).sig τ).sum ≤ lay.FS + lay.OS ∧
      ((sr2lagLab φ π v₀ j₀).sig τ).sum ≤ lay.FT + lay.OT := by
  have hsum : ((sr2lagLab φ π v₀ j₀).sig τ).sum = ∑ g ∈ range lay.nTy, sr2lagSigG φ (sr2lagTbAt φ τ) g := by
    simp only [sr2lagLab]
    exact sr2lakos_sum_map_range _ _
  refine ⟨by simp [sr2lagLab], fun σ hσ => ?_, ?_, ?_⟩
  · simp only [sr2lagLab, List.mem_map] at hσ
    obtain ⟨g, -, rfl⟩ := hσ
    exact sr2lakos_sigG_le φ _ g
  · rw [hsum]
    exact (sr2lakos_sigG_sum φ _).trans (Nat.add_le_add (sr2lakos_crF_le φ _) (sr2lakos_crO_le φ _))
  · rw [hsum]
    exact (sr2lakos_sigG_sum φ _).trans
      (Nat.add_le_add (sr2lakos_crF_le_T φ _) (sr2lakos_crO_le_T φ _))

end Cross

theorem sr2lakos_exch_mono (N : ℕ) {a b : ℕ} (h : a ≤ b) : srExchRate N a ≤ srExchRate N b := by
  unfold srExchRate
  have : (0 : ℚ) ≤ max 1 ((Nat.log2 N : ℕ) : ℚ) := le_trans zero_le_one (le_max_left _ _)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) this

/-- **Child facts of the affine labelling** from the layout facts of the recipe. -/
theorem sr2lakos_labChild {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hk : L.kind = .affine) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))
    (K0 : ℕ) {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (v₀ : Fin numR) (j₀ : Fin numJ) (hnTy : lay.nTy = L.nb)
    (hK : lay.FT + lay.OT ≤ K0 * (Nat.log2 N + 1))
    (hRt : srExchRate N (lay.FT + lay.OT) ≤
      L.mix (es.map (srExchRate N)) (fun j => sr2lakoTgt (L.blk j)) + sr2LSlack)
    (hGs : srExchRate N (lay.FS + lay.OS) ≤
      L.mix (es.map (srExchRate N)) (fun j => sr2stCrossCap (L.blk j)) + sr2LSlack) :
    Sr2lakoChild S L N es K0 (sr2lagLab φ π v₀ j₀) := by
  refine sr2lakoc_labChild hL hk hdom K0 _ (fun τ _ => sr2lag_pop_lt φ π v₀ j₀ τ)
    (fun τ _ => (sr2lakos_sig φ π v₀ j₀ τ).1.trans hnTy)
    (fun τ _ σ hσ => ((sr2lakos_sig φ π v₀ j₀ τ).2.1 σ hσ).trans hK)
    (fun τ _ => (sr2lakos_exch_mono N (sr2lakos_sig φ π v₀ j₀ τ).2.2.2).trans hRt)
    (fun τ _ => (sr2lakos_exch_mono N (sr2lakos_sig φ π v₀ j₀ τ).2.2.1).trans hGs)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind data: math and RAM halves (`ModSr2LayAffineKindRamStubs`)

`Sr2lcKindData S L` is split (ModSr2LayVisKindProjSplit, kind-agnostic) at the affine menu
`sr2lakMenu L n` and the affine family map `sr2lakFam geo` (ModSr2LayAffineKindFam) into
* `Sr2lakMath S L n geo := Sr2lvkpMath S L (sr2lakMenu L n) (sr2lakFam geo)`: slack multiplier,
  tiles and `Sr2lcFamOK` of every family (items 1–4);
* `Sr2lakRam S L n geo kη ηmax := Sr2lvkpRam S L (sr2lakMenu L n) (sr2lakFam geo) kη ηmax`: the
  kind procedures `dims, pe, wFrame, wEdges, wTups` and their cost at `η ≤ ηmax` (item 5).

`sr2lak_kind_of_parts har M R` gives the conclusion of `sr2la_kind` from the two halves (the menu
restriction is `sr2lakMenu_factor`).
-/

namespace APSPResearch.Modular.SharedRows

/-- **The math half** of affine kind data at a geometry map. -/
abbrev Sr2lakMath (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (geo : Sr2lakGeoMap) :=
  Sr2lvkpMath S L (sr2lakMenu L n) (sr2lakFam geo)

/-- **The RAM half** of affine kind data at a geometry map, slack multiplier and largest slack. -/
abbrev Sr2lakRam (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (geo : Sr2lakGeoMap) (kη : ℕ)
    (ηmax : ℚ) :=
  Sr2lvkpRam S L (sr2lakMenu L n) (sr2lakFam geo) kη ηmax

/-- **Assembly**: the two halves give the conclusion of `sr2la_kind`. -/
theorem sr2lak_kind_of_parts {S : Sr2NodeSpec} {L : Sr2LaySpec} {m : ℕ} (har : Sr2Arity S m)
    {n : ℕ} {geo : Sr2lakGeoMap} (M : Sr2lakMath S L n geo) (R : Sr2lakRam S L n geo M.kη M.ηmax) :
    ∃ K : Sr2lcKindData S L, ∀ s ∈ K.menu, ∀ f ∈ s.1, Sr2laMenuFactor L f :=
  ⟨sr2lvkpKindData har M R, sr2lakMenu_factor L n⟩


end APSPResearch.Modular.SharedRows

end
end

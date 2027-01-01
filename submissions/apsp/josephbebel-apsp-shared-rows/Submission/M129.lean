module

public import Submission.M109
public import Submission.M110
public import Submission.M116
public import Submission.M119
public import Submission.M120
public import Submission.M127
public import Submission.M128
public import Submission.M130
public meta import Submission.M3
public import Submission.M49
public import Submission.M54
public import Submission.M72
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
# W16(d) nested kind: the `work` field (`ModSr2LayNestedKindDims2Work`)

Prefix `sr2lnkw`.  A generic core-work bound
(adapted from `sr2lvkdw_work`, ModSr2LayVisKindFamWork), with
* key classes `≤ Ck · N^{k0 + e}` (a real constant and an `η`-part `e`, as `sr2lnkw_keycls`
  delivers), and
* the tuple count and the outer bins as hypotheses `≤ sr2lcPow C K N r`.

Terms (`r ≥ F − d + 3η + e`): buckets `(eOff numR + 1)(nP + 1) ≤ 4 N^r` (`d ≤ wo`), tables
`numR (numJ + nP) ≤ 2 N^r`, outer bins and tuples by hypothesis, histograms
`(w + 1) 2^w (numR numJ + Σ_edges |L|) ≤ 192 (1 + Ck)(log N + 1) N^r` (`R + B + k0 + wo ≤ F − d`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Counting and size helpers -/

/-- The edge mass is at most the key class size times the donor mass. -/
theorem sr2lnkw_edges_le {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (B : ℕ)
    (hB : ∀ D, (univ.filter fun P => F.bin P = F.bin D ∧ F.row P = F.row D).card ≤ B) :
    ∑ x ∈ sr2lcEdges inst π F, (inst.L x.1 x.2.1).card ≤ B * (numR * inst.capB) := by
  set f : Fin numR × Fin numJ × Fin numR × Fin nP → ℕ := fun x => (inst.L x.1 x.2.1).card
  have h1 : ∑ x ∈ sr2lcEdges inst π F, f x ≤ ∑ x ∈ univ.filter (fun x :
      Fin numR × Fin numJ × Fin numR × Fin nP =>
      F.bin x.2.2 = F.bin (x.1, π x.2.1) ∧ F.row x.2.2 = F.row (x.1, π x.2.1)), f x := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro x hx
    simp only [sr2lcEdges, mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨hx.2.2.1.symm, hx.2.2.2.symm⟩
  have h2 : ∑ x ∈ univ.filter (fun x : Fin numR × Fin numJ × Fin numR × Fin nP =>
      F.bin x.2.2 = F.bin (x.1, π x.2.1) ∧ F.row x.2.2 = F.row (x.1, π x.2.1)), f x =
      ∑ v : Fin numR, ∑ j : Fin numJ, (univ.filter fun P => F.bin P = F.bin (v, π j) ∧
        F.row P = F.row (v, π j)).card * (inst.L v j).card := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [f]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  rw [h2] at h1
  refine h1.trans ?_
  calc ∑ v : Fin numR, ∑ j : Fin numJ, (univ.filter fun P => F.bin P = F.bin (v, π j) ∧
        F.row P = F.row (v, π j)).card * (inst.L v j).card
      ≤ ∑ v : Fin numR, ∑ j : Fin numJ, B * (inst.L v j).card :=
        Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hB _)
    _ = B * ∑ v : Fin numR, ∑ j : Fin numJ, (inst.L v j).card := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
    _ ≤ B * ∑ _v : Fin numR, inst.capB :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum fun v _ => inst.hcapB v)
    _ = B * (numR * inst.capB) := by simp

theorem sr2lnkw_rpow_mul {N : ℕ} (hN : 1 ≤ N) (a b : ℝ) :
    (N : ℝ) ^ a * (N : ℝ) ^ b = (N : ℝ) ^ (a + b) :=
  (Real.rpow_add (by exact_mod_cast hN) a b).symm

theorem sr2lnkw_rpow_le {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (h : a ≤ b) :
    (N : ℝ) ^ a ≤ (N : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) h

theorem sr2lnkw_size {N : ℕ} (hN : 1 ≤ N) {r : ℚ} (hr : 0 ≤ r) :
    (1 : ℝ) ≤ srExpSizeExact N r ∧ (srExpSizeExact N r : ℝ) ≤ (N : ℝ) ^ (r : ℝ) :=
  ⟨by exact_mod_cast srExpSizeExact_pos N r, srExpSizeExact_le_rpow hN hr⟩

/-- The word width is logarithmic: `2^w ≤ 32 N^{wo}`, `wo ≤ 1/2` give `w + 1 ≤ 6 (log N + 1)`. -/
theorem sr2lnkw_w_le {N w : ℕ} (hN : 1 ≤ N) {wo : ℝ} (hwo0 : 0 ≤ wo) (hwo : wo ≤ 1 / 2)
    (h : (2 : ℝ) ^ w ≤ 32 * (N : ℝ) ^ wo) : (w : ℝ) + 1 ≤ 6 * (Real.log N + 1) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hNR, Real.log_pow] at hl
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  rw [h32] at hl
  have hl2 := Real.log_two_gt_d9
  have : wo * Real.log N ≤ Real.log 2 * Real.log N := by nlinarith
  have hw : (w : ℝ) ≤ 5 + Real.log N := by
    by_contra hc
    push_neg at hc
    nlinarith
  linarith

/-! ## 2. The generic work bound -/

set_option maxHeartbeats 1000000 in
/-- **The core work** from the sizes, a key-class bound `Ck N^{k0 + e}`, and the outer-bin and
tuple bounds. -/
theorem sr2lnkw_work_gen {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP)
    (nT : ℕ) {N : ℕ} (hN : 1 ≤ N) {R A B G wo k0 e d η : ℚ} {KC : ℕ} {Ck : ℝ}
    (hR : numR ≤ srExpSizeExact N (R + η)) (hJ : numJ ≤ srExpSizeExact N (B - G + η))
    (hA : inst.capA ≤ srExpSizeExact N (A + η)) (hB : inst.capB ≤ srExpSizeExact N (B + η))
    {CP : ℝ} {ep : ℚ} (hP : (nP : ℝ) ≤ CP * (N : ℝ) ^ (((B - wo + ep : ℚ)) : ℝ)) (hCP : 1 ≤ CP)
    (hep : 0 ≤ ep) (hord : 2 ^ w ≤ 32 * srExpSizeExact N wo)
    (hkey : ∀ D, (univ.filter fun P => F.bin P = F.bin D ∧ F.row P = F.row D).card ≤ KC)
    (hKC : (KC : ℝ) ≤ Ck * (N : ℝ) ^ (((k0 + e : ℚ)) : ℝ)) (hCk : 0 ≤ Ck)
    {CT : ℝ} {KT : ℕ} {C1 : ℝ} {K1 : ℕ} {r : ℚ}
    (hnT : (nT : ℝ) ≤ sr2lcPow CT KT N r) (hCT : 0 ≤ CT)
    (hOut : (F.nOut : ℝ) ≤ sr2lcPow C1 K1 N r) (hC1 : 0 ≤ C1)
    (hη : 0 ≤ η) (he : 0 ≤ e) (hG : 0 ≤ G) (hGB : G ≤ B) (hk : 0 ≤ k0) (hwo0 : 0 ≤ wo)
    (hwo : wo ≤ 1 / 2) (hwB : wo ≤ B) (hR0 : 0 ≤ R) (hA0 : 0 ≤ A) (hdw : d ≤ wo)
    (hcost : R + B + k0 + wo ≤ R + A + B - d) (hr : R + A + B - d + 3 * η + e ≤ r)
    (hrP : R + A + B - wo + 2 * η + ep ≤ r) :
    (sr2lcWork inst π (Sr2lcRd.ofCsr csr) F nT : ℝ) ≤
      sr2lcPow (C1 + CT + 1 + 6 * CP + 192 * (1 + Ck)) (max (max K1 KT) 1) N r := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := by linarith
  set Lg := Real.log N + 1
  have hLg : 1 ≤ Lg := by have := Real.log_nonneg hNR; simp only [Lg]; linarith
  set E : ℝ := (r : ℝ)
  obtain ⟨sR1, sR⟩ := sr2lnkw_size hN (r := R + η) (by linarith)
  obtain ⟨sJ1, sJ⟩ := sr2lnkw_size hN (r := B - G + η) (by linarith)
  obtain ⟨sA1, sA⟩ := sr2lnkw_size hN (r := A + η) (by linarith)
  obtain ⟨sB1, sB⟩ := sr2lnkw_size hN (r := B + η) (by linarith)
  obtain ⟨sW1, sW⟩ := sr2lnkw_size hN (r := wo) hwo0
  have hRr : (numR : ℝ) ≤ srExpSizeExact N (R + η) := by exact_mod_cast hR
  have hJr : (numJ : ℝ) ≤ srExpSizeExact N (B - G + η) := by exact_mod_cast hJ
  have hAr : (inst.capA : ℝ) ≤ srExpSizeExact N (A + η) := by exact_mod_cast hA
  have hBr : (inst.capB : ℝ) ≤ srExpSizeExact N (B + η) := by exact_mod_cast hB
  have hordr : ((2 ^ w : ℕ) : ℝ) ≤ 32 * (srExpSizeExact N wo : ℝ) := by exact_mod_cast hord
  push_cast at hordr
  set xR := (srExpSizeExact N (R + η) : ℝ)
  set xJ := (srExpSizeExact N (B - G + η) : ℝ)
  set xA := (srExpSizeExact N (A + η) : ℝ)
  set xB := (srExpSizeExact N (B + η) : ℝ)
  have hNP1 : (1 : ℝ) ≤ (N : ℝ) ^ (((B - wo + ep : ℚ)) : ℝ) :=
    Real.one_le_rpow hNR (by exact_mod_cast (show (0 : ℚ) ≤ B - wo + ep by linarith))
  set xP := CP * (N : ℝ) ^ (((B - wo + ep : ℚ)) : ℝ) with hxP
  have sP1 : 1 ≤ xP := by rw [hxP]; nlinarith
  have hPr : (nP : ℝ) ≤ xP := hP
  set xW := (srExpSizeExact N wo : ℝ)
  have hpow : ∀ a : ℚ, a ≤ r → (N : ℝ) ^ (a : ℝ) ≤ (N : ℝ) ^ E := fun a ha =>
    sr2lnkw_rpow_le hN (show (a : ℝ) ≤ (r : ℝ) by exact_mod_cast ha)
  have hNE : (0 : ℝ) ≤ (N : ℝ) ^ E := Real.rpow_nonneg hN0 _
  have m3 : ∀ a b c : ℚ, (N : ℝ) ^ (a : ℝ) * (N : ℝ) ^ (b : ℝ) * (N : ℝ) ^ (c : ℝ) =
      (N : ℝ) ^ (((a + b + c : ℚ)) : ℝ) := fun a b c => by
    rw [sr2lnkw_rpow_mul hN, sr2lnkw_rpow_mul hN]; push_cast; ring_nf
  have m2 : ∀ a b : ℚ, (N : ℝ) ^ (a : ℝ) * (N : ℝ) ^ (b : ℝ) =
      (N : ℝ) ^ (((a + b : ℚ)) : ℝ) := fun a b => by
    rw [sr2lnkw_rpow_mul hN]; push_cast; ring_nf
  -- T1: buckets
  have hT1 : (((Sr2lcRd.ofCsr csr).eOff numR + 1 : ℕ) : ℝ) * ((nP + 1 : ℕ) : ℝ) ≤
      4 * CP * (N : ℝ) ^ E := by
    have he := csr.eOff_le numR le_rfl
    have he' : ((csr.eOff numR : ℕ) : ℝ) ≤ (numR : ℝ) * inst.capA := by exact_mod_cast he
    change ((csr.eOff numR + 1 : ℕ) : ℝ) * _ ≤ _
    push_cast
    have h1 : (csr.eOff numR : ℝ) + 1 ≤ 2 * (xR * xA) := by
      have : (numR : ℝ) * inst.capA ≤ xR * xA := mul_le_mul hRr hAr (by positivity) (by linarith)
      nlinarith
    have h2 : (nP : ℝ) + 1 ≤ 2 * xP := by linarith
    have h3 : xR * xA * xP ≤ CP * (N : ℝ) ^ E := by
      have h3' : xR * xA * (N : ℝ) ^ (((B - wo + ep : ℚ)) : ℝ) ≤ (N : ℝ) ^ E := by
        calc xR * xA * (N : ℝ) ^ (((B - wo + ep : ℚ)) : ℝ) ≤
            (N : ℝ) ^ (((R + η : ℚ)) : ℝ) * (N : ℝ) ^ (((A + η : ℚ)) : ℝ) *
              (N : ℝ) ^ (((B - wo + ep : ℚ)) : ℝ) := by gcongr
          _ = _ := m3 _ _ _
          _ ≤ _ := hpow _ (by linarith)
      calc xR * xA * xP = CP * (xR * xA * (N : ℝ) ^ (((B - wo + ep : ℚ)) : ℝ)) := by
            rw [hxP]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3' (by linarith)
    calc ((csr.eOff numR : ℝ) + 1) * ((nP : ℝ) + 1) ≤ (2 * (xR * xA)) * (2 * xP) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 4 * (xR * xA * xP) := by ring
      _ ≤ _ := by linarith
  -- T2: tables
  have hT2 : ((numR * (numJ + nP) : ℕ) : ℝ) ≤ 2 * CP * (N : ℝ) ^ E := by
    push_cast
    have h1 : xR * xJ ≤ (N : ℝ) ^ E := by
      calc xR * xJ ≤ (N : ℝ) ^ (((R + η : ℚ)) : ℝ) * (N : ℝ) ^ (((B - G + η : ℚ)) : ℝ) := by
            gcongr
        _ = _ := m2 _ _
        _ ≤ _ := hpow _ (by linarith)
    have h2 : xR * xP ≤ CP * (N : ℝ) ^ E := by
      have h2' : xR * (N : ℝ) ^ (((B - wo + ep : ℚ)) : ℝ) ≤ (N : ℝ) ^ E := by
        calc xR * (N : ℝ) ^ (((B - wo + ep : ℚ)) : ℝ) ≤
            (N : ℝ) ^ (((R + η : ℚ)) : ℝ) * (N : ℝ) ^ (((B - wo + ep : ℚ)) : ℝ) := by
              gcongr
          _ = _ := m2 _ _
          _ ≤ _ := hpow _ (by linarith)
      calc xR * xP = CP * (xR * (N : ℝ) ^ (((B - wo + ep : ℚ)) : ℝ)) := by rw [hxP]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2' (by linarith)
    have h1' : (N : ℝ) ^ E ≤ CP * (N : ℝ) ^ E := by nlinarith
    have : (numR : ℝ) * (numJ + nP) ≤ xR * (xJ + xP) :=
      mul_le_mul hRr (by linarith) (by positivity) (by linarith)
    nlinarith
  -- T5: histograms
  have hw1 : (w : ℝ) + 1 ≤ 6 * Lg := by
    have hwo' : ((wo : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hwo
    push_cast at hwo'
    refine sr2lnkw_w_le hN (wo := (wo : ℝ)) (by exact_mod_cast hwo0) hwo' (hordr.trans ?_)
    linarith
  have hedge := sr2lnkw_edges_le inst π F KC hkey
  have hedge' : ((∑ x ∈ sr2lcEdges inst π F, (inst.L x.1 x.2.1).card : ℕ) : ℝ) ≤
      (KC : ℝ) * ((numR : ℝ) * inst.capB) := by exact_mod_cast hedge
  set X : ℚ := R + B + k0 + e + η + η with hX
  have hT5 : ((w + 1) * 2 ^ w * (numR * numJ + ∑ x ∈ sr2lcEdges inst π F,
      (inst.L x.1 x.2.1).card) : ℕ) ≤ (192 * (1 + Ck) * Lg) * (N : ℝ) ^ E := by
    push_cast
    push_cast at hedge'
    have h1 : xR * xJ ≤ (N : ℝ) ^ (X : ℝ) := by
      calc xR * xJ ≤ (N : ℝ) ^ (((R + η : ℚ)) : ℝ) * (N : ℝ) ^ (((B - G + η : ℚ)) : ℝ) := by
            gcongr
        _ = _ := m2 _ _
        _ ≤ _ := sr2lnkw_rpow_le hN
            (by exact_mod_cast (show R + η + (B - G + η) ≤ X by rw [hX]; linarith))
    have h2 : (KC : ℝ) * (xR * xB) ≤ Ck * (N : ℝ) ^ (X : ℝ) := by
      calc (KC : ℝ) * (xR * xB) ≤ (Ck * (N : ℝ) ^ (((k0 + e : ℚ)) : ℝ)) *
            ((N : ℝ) ^ (((R + η : ℚ)) : ℝ) * (N : ℝ) ^ (((B + η : ℚ)) : ℝ)) := by gcongr
        _ = Ck * ((N : ℝ) ^ (((R + η : ℚ)) : ℝ) * (N : ℝ) ^ (((B + η : ℚ)) : ℝ) *
            (N : ℝ) ^ (((k0 + e : ℚ)) : ℝ)) := by ring
        _ = Ck * (N : ℝ) ^ (((R + η + (B + η) + (k0 + e) : ℚ)) : ℝ) := by rw [m3]
        _ = _ := by rw [hX]; congr 3; ring
    have h3 : (numR : ℝ) * numJ + (KC : ℝ) * ((numR : ℝ) * inst.capB) ≤
        (1 + Ck) * (N : ℝ) ^ (X : ℝ) := by
      have a1 : (numR : ℝ) * numJ ≤ xR * xJ := mul_le_mul hRr hJr (by positivity) (by linarith)
      have a2 : (KC : ℝ) * ((numR : ℝ) * inst.capB) ≤ (KC : ℝ) * (xR * xB) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hRr hBr (by positivity) (by linarith))
          (by positivity)
      linarith
    have h4 : xW * (N : ℝ) ^ (X : ℝ) ≤ (N : ℝ) ^ E := by
      calc xW * (N : ℝ) ^ (X : ℝ) ≤ (N : ℝ) ^ ((wo : ℚ) : ℝ) * (N : ℝ) ^ (X : ℝ) := by gcongr
        _ = _ := m2 _ _
        _ ≤ _ := hpow _ (by rw [hX]; linarith)
    have hsum : (numR : ℝ) * numJ + ∑ x ∈ sr2lcEdges inst π F, ((inst.L x.1 x.2.1).card : ℝ) ≤
        (1 + Ck) * (N : ℝ) ^ (X : ℝ) := by linarith
    have hw0 : (0 : ℝ) ≤ (w : ℝ) + 1 := by positivity
    have hX0 : (0 : ℝ) ≤ (N : ℝ) ^ (X : ℝ) := Real.rpow_nonneg hN0 _
    calc ((w : ℝ) + 1) * 2 ^ w * ((numR : ℝ) * numJ +
          ∑ x ∈ sr2lcEdges inst π F, ((inst.L x.1 x.2.1).card : ℝ))
        ≤ (6 * Lg) * (32 * xW) * ((1 + Ck) * (N : ℝ) ^ (X : ℝ)) := by
          have h2w : (0 : ℝ) ≤ 2 ^ w := pow_nonneg (by norm_num) _
          have h6 : (0 : ℝ) ≤ 6 * Lg := by linarith
          have a : ((w : ℝ) + 1) * 2 ^ w ≤ (6 * Lg) * (32 * xW) :=
            mul_le_mul hw1 hordr h2w h6
          have hS0 : (0 : ℝ) ≤ (numR : ℝ) * numJ +
              ∑ x ∈ sr2lcEdges inst π F, ((inst.L x.1 x.2.1).card : ℝ) :=
            add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
          have hb0 : (0 : ℝ) ≤ 6 * Lg * (32 * xW) := mul_nonneg h6 (by linarith)
          exact mul_le_mul a hsum hS0 hb0
      _ = (192 * (1 + Ck) * Lg) * (xW * (N : ℝ) ^ (X : ℝ)) := by ring
      _ ≤ _ := by
          have : 0 ≤ 192 * (1 + Ck) * Lg := mul_nonneg (by linarith) (by linarith)
          exact mul_le_mul_of_nonneg_left h4 this
  -- the sum
  unfold sr2lcWork
  set KK := max (max K1 KT) 1
  have hLK : ∀ K, K ≤ KK → Lg ^ K ≤ Lg ^ KK := fun K hK => pow_le_pow_right₀ hLg hK
  have hOut' : (F.nOut : ℝ) ≤ C1 * Lg ^ KK * (N : ℝ) ^ E := by
    refine hOut.trans ?_
    unfold sr2lcPow
    change C1 * Lg ^ K1 * (N : ℝ) ^ E ≤ _
    have := hLK K1 (le_trans (le_max_left _ _) (le_max_left _ _))
    gcongr
  have hT4 : (nT : ℝ) ≤ CT * Lg ^ KK * (N : ℝ) ^ E := by
    refine hnT.trans ?_
    unfold sr2lcPow
    change CT * Lg ^ KT * (N : ℝ) ^ E ≤ _
    have := hLK KT (le_trans (le_max_right _ _) (le_max_left _ _))
    gcongr
  have hLgK : Lg ≤ Lg ^ KK := by
    calc Lg = Lg ^ 1 := (pow_one _).symm
      _ ≤ _ := hLK 1 (le_max_right _ _)
  have h1K : (1 : ℝ) ≤ Lg ^ KK := one_le_pow₀ hLg
  unfold sr2lcPow
  change _ ≤ (C1 + CT + 1 + 6 * CP + 192 * (1 + Ck)) * Lg ^ KK * (N : ℝ) ^ E
  push_cast
  push_cast at hT1 hT2 hT5
  have hCPN : (0 : ℝ) ≤ CP * (N : ℝ) ^ E := mul_nonneg (by linarith) hNE
  have e1 : 4 * CP * (N : ℝ) ^ E ≤ 4 * CP * Lg ^ KK * (N : ℝ) ^ E := by nlinarith
  have e2 : 2 * CP * (N : ℝ) ^ E ≤ 2 * CP * Lg ^ KK * (N : ℝ) ^ E := by nlinarith
  have hCk1 : (0 : ℝ) ≤ 192 * (1 + Ck) := by positivity
  have e5 : 192 * (1 + Ck) * Lg * (N : ℝ) ^ E ≤ 192 * (1 + Ck) * Lg ^ KK * (N : ℝ) ^ E := by
    have := mul_le_mul_of_nonneg_left hLgK hCk1
    exact mul_le_mul_of_nonneg_right this hNE
  have hsplit : (C1 + CT + 1 + 6 * CP + 192 * (1 + Ck)) * Lg ^ KK * (N : ℝ) ^ E =
      C1 * Lg ^ KK * (N : ℝ) ^ E + CT * Lg ^ KK * (N : ℝ) ^ E + 4 * CP * Lg ^ KK * (N : ℝ) ^ E +
        2 * CP * Lg ^ KK * (N : ℝ) ^ E + Lg ^ KK * (N : ℝ) ^ E +
        192 * (1 + Ck) * Lg ^ KK * (N : ℝ) ^ E := by ring
  rw [hsplit]
  have e0 : (0 : ℝ) ≤ Lg ^ KK * (N : ℝ) ^ E := mul_nonneg (by linarith) hNE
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
# W16(d) nested kind: grouped capacities as powers of `N` (`ModSr2LayNestedKindDims2Pool`)

Prefix `sr2lnkw`. A capacity `2^E` with `E = b t Σ_j ks_j c_j` (per-type content rates
`c_j ≥ 0`) is at most `Cg · N^{Σ_j λ_j c_j + σ/4 + Kg η}` once `K` covers `4 Σ_j c_j / σ`
(`sr2lnkw_group_pow`, the general form of `sr2lnkw_nTag_bound`). Applied to the pool word
(`c_j = B_j − w_j`, `sr2lnk_K_spec_pool`): `PA t ≤ Cp · N^{B − w + σ/4 + Kp η}`
(`sr2lnkw_PA_bound`). The pool box `nPv = PA t` enters the core work (bucket and table terms).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- `Σ_j |c_j|`. -/
noncomputable def sr2lnkwSa {L : Sr2LaySpec} (c : Fin L.nb → ℚ) : ℝ := ∑ j, |((c j : ℚ) : ℝ)|

/-- The `η`-multiplier of a grouped capacity. -/
noncomputable def sr2lnkwKg {L : Sr2LaySpec} (c : Fin L.nb → ℚ) : ℕ :=
  ⌈(sr2lnkwSa c + 1) / ((sr2lnksDel L : ℚ) : ℝ)⌉₊

/-- The constant of a grouped capacity. -/
noncomputable def sr2lnkwCg {L : Sr2LaySpec} (c : Fin L.nb → ℚ) (nc : ℕ) (η : ℚ) : ℝ :=
  (2 : ℝ) ^ ((sr2lnkBp L nc : ℝ) * (1 + L.nb) * sr2lnkwSa c +
    (1 + (η : ℝ) / ((sr2lnksDel L : ℚ) : ℝ)) * (sr2lnkwSa c + 1))

theorem sr2lnkwCg_nonneg {L : Sr2LaySpec} (c : Fin L.nb → ℚ) (nc : ℕ) (η : ℚ) :
    0 ≤ sr2lnkwCg c nc η := by unfold sr2lnkwCg; positivity

/-- **A grouped capacity is a power of `N`.** -/
theorem sr2lnkw_group_pow {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) {nc : ℕ} (hnc : 0 < nc) {η : ℚ} (hη : 0 ≤ η) {N : ℕ}
    (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) (c : Fin L.nb → ℚ) (hc : ∀ j, 0 ≤ c j)
    (hKc : sr2lnkwSa c / (sr2lnkK L : ℝ) ≤ (sr2LSlack : ℝ) / 4) (E : ℕ)
    (hE : (E : ℝ) = (sr2lnkBp L nc : ℝ) * ((sr2lnksT L nc η N es : ℝ) *
      ∑ j, ((sr2lnksKs L nc η N es j : ℕ) : ℝ) * ((c j : ℚ) : ℝ))) :
    ((2 ^ E : ℕ) : ℝ) ≤ sr2lcPow (sr2lnkwCg c nc η) 0 N
      (L.mix (es.map (srExchRate N)) c + sr2LSlack / 4 + sr2lnkwKg c * η) := by
  have hdom' : S.dom (sr2lnksXs N es) := hdom
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  set cR : Fin L.nb → ℝ := fun j => ((c j : ℚ) : ℝ) with hcR
  have hc0 : ∀ j, 0 ≤ cR j := fun j => by simp only [hcR]; exact_mod_cast hc j
  set lam : Fin L.nb → ℝ := fun j => ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) with hlamd
  have hlam : ∀ j, 0 ≤ lam j := fun j => by
    simp only [hlamd]; exact_mod_cast hL.lam_nonneg _ hdom' j
  have hsum : ∑ j, lam j = 1 := by
    simp only [hlamd]; rw [← Rat.cast_sum, hL.lam_sum _ hdom', Rat.cast_one]
  obtain ⟨-, -, -, h4⟩ := sr2lnk_group lam hlam hsum hbp (sr2lnkK_pos L) hLr cR hc0
  set Lr := sr2lnksLr L η N with hLrd
  set Ks := sr2lnkwSa c with hKs
  have hKsc : ∑ j, cR j = Ks := by
    rw [hKs, sr2lnkwSa]; exact Finset.sum_congr rfl fun j _ => (abs_of_nonneg (hc0 j)).symm
  have hKs0 : 0 ≤ Ks := by rw [← hKsc]; exact Finset.sum_nonneg fun j _ => hc0 j
  set Lk : ℝ := ((L.mix (es.map (srExchRate N)) c : ℚ) : ℝ) with hLk
  have hLkm : ∑ j, lam j * cR j = Lk := by
    simp only [hlamd, hcR, hLk, Sr2LaySpec.mix, sr2lnksXs]; push_cast; rfl
  have hLk0 : 0 ≤ Lk := by
    rw [← hLkm]; exact Finset.sum_nonneg fun j _ => mul_nonneg (hlam j) (hc0 j)
  have hLkK : Lk ≤ Ks := by
    rw [← hLkm, ← hKsc]
    refine Finset.sum_le_sum fun j _ => ?_
    have hl1 : lam j ≤ 1 := by
      rw [← hsum]; exact Finset.single_le_sum (fun i _ => hlam i) (Finset.mem_univ j)
    nlinarith [hc0 j, hlam j]
  have hσ : (0 : ℝ) < (sr2LSlack : ℝ) := by sr2_slack
  have hσ1 : (sr2LSlack : ℝ) / 4 ≤ 1 := by sr2_slack
  have hK1 : (1 : ℝ) ≤ sr2lnkK L := by exact_mod_cast sr2lnkK_pos L
  have hLr0 : 0 ≤ Lr := le_trans (by positivity) hLr
  have hmid : Lr / (sr2lnkK L : ℝ) * Ks ≤ Lr * ((sr2LSlack : ℝ) / 4) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hKc hLr0
  have hlast : (sr2lnkBp L nc : ℝ) * (1 + L.nb / (sr2lnkK L : ℝ)) * Ks ≤
      (sr2lnkBp L nc : ℝ) * (1 + L.nb) * Ks := by
    have : (L.nb : ℝ) / (sr2lnkK L : ℝ) ≤ L.nb := div_le_self (Nat.cast_nonneg _) hK1
    have hb0 : (0 : ℝ) ≤ sr2lnkBp L nc := Nat.cast_nonneg _
    apply mul_le_mul_of_nonneg_right _ hKs0
    apply mul_le_mul_of_nonneg_left _ hb0
    linarith
  set y : ℝ := Lk + (sr2LSlack : ℝ) / 4 with hy
  set δ : ℝ := ((sr2lnksDel L : ℚ) : ℝ) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; exact_mod_cast sr2lnksDel_pos hk hL
  have hη0 : (0 : ℝ) ≤ η := by exact_mod_cast hη
  set z : ℝ := (1 + (η : ℝ) / δ) * y with hz
  have hy0 : 0 ≤ y := by rw [hy]; linarith
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  have hLrz : Lr * y = ((Nat.log2 N : ℝ) + 1) * z := by
    rw [hLrd, sr2lnksLr, hz, hδ]; push_cast; ring
  set c0 : ℝ := (sr2lnkBp L nc : ℝ) * (1 + L.nb) * Ks with hc0d
  have hEle : (E : ℝ) ≤ c0 + ((Nat.log2 N : ℝ) + 1) * z := by
    rw [hE, ← hLrz]
    rw [hKsc, hLkm] at h4
    have h4' : (sr2lnkBp L nc : ℝ) * ((sr2lnksT L nc η N es : ℝ) *
        ∑ j, ((sr2lnksKs L nc η N es j : ℕ) : ℝ) * cR j) ≤
        Lr * Lk + Lr / (sr2lnkK L : ℝ) * Ks +
          (sr2lnkBp L nc : ℝ) * (1 + L.nb / (sr2lnkK L : ℝ)) * Ks := h4
    rw [hy]; nlinarith
  have hyK : y ≤ Ks + 1 := by rw [hy]; linarith
  have hzK : z ≤ y + (sr2lnkwKg c : ℝ) * η := by
    have hKk : (Ks + 1) / δ ≤ (sr2lnkwKg c : ℝ) := by
      rw [sr2lnkwKg, ← hKs, ← hδ]; exact Nat.le_ceil _
    have : (η : ℝ) / δ * y ≤ (sr2lnkwKg c : ℝ) * η := by
      calc (η : ℝ) / δ * y = η * (y / δ) := by ring
        _ ≤ η * ((Ks + 1) / δ) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hyK hδ0.le) hη0
        _ ≤ η * (sr2lnkwKg c : ℝ) := mul_le_mul_of_nonneg_left hKk hη0
        _ = _ := by ring
    rw [hz]; nlinarith
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  calc ((2 ^ E : ℕ) : ℝ) = (2 : ℝ) ^ (E : ℝ) := by push_cast; rw [Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ (c0 + ((Nat.log2 N : ℝ) + 1) * z) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hEle
    _ = 2 ^ c0 * 2 ^ (((Nat.log2 N : ℝ) + 1) * z) := Real.rpow_add two_pos _ _
    _ ≤ 2 ^ c0 * (2 ^ z * (N : ℝ) ^ z) :=
        mul_le_mul_of_nonneg_left (sr2lnkw_pow_log hN1 hz0) (by positivity)
    _ = 2 ^ (c0 + z) * (N : ℝ) ^ z := by rw [Real.rpow_add two_pos]; ring
    _ ≤ sr2lnkwCg c nc η * (N : ℝ) ^ (y + (sr2lnkwKg c : ℝ) * η) := by
        apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le hN1r hzK) (by positivity)
          (sr2lnkwCg_nonneg c nc η)
        rw [sr2lnkwCg]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [hc0d, ← hKs, ← hδ]
        have : z ≤ (1 + (η : ℝ) / δ) * (Ks + 1) := by
          rw [hz]; exact mul_le_mul_of_nonneg_left hyK (by positivity)
        linarith
    _ = sr2lcPow (sr2lnkwCg c nc η) 0 N
        (L.mix (es.map (srExchRate N)) c + sr2LSlack / 4 + sr2lnkwKg c * η) := by
        rw [sr2lcPow, pow_zero, mul_one, hy, hLk]; push_cast; ring_nf

/-- The pool rates `B_j − w_j`. -/
def sr2lnkwPr (L : Sr2LaySpec) : Fin L.nb → ℚ := fun j => (L.blk j).s.B - (L.blk j).w

/-- **The pool box is a power of `N`**: `PA t ≤ Cp · N^{B − w + σ/4 + Kp η}`. -/
theorem sr2lnkw_PA_bound {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) {n nc : ℕ} (hcap : Sr2lnksCaps L n nc) (hnc : 0 < nc)
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
    (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))
    (hdom : S.dom (es.map (srExchRate N))) :
    (((sr2lnksGeo L n nc hcap η N es om).PA (sr2lnksT L nc η N es) : ℕ) : ℝ) ≤
      sr2lcPow (sr2lnkwCg (sr2lnkwPr L) nc η) 0 N
        ((S.st (es.map (srExchRate N))).B - S.w (es.map (srExchRate N)) + sr2LSlack / 4 +
          sr2lnkwKg (sr2lnkwPr L) * η) := by
  have hc : ∀ j, 0 ≤ sr2lnkwPr L j := fun j => by
    have := (sr2lnks_blk_rates hk hL j).2.1
    have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
    simp only [sr2lnkwPr]; linarith
  have hmix : L.mix (es.map (srExchRate N)) (sr2lnkwPr L) =
      (S.st (es.map (srExchRate N))).B - S.w (es.map (srExchRate N)) := by
    have hdom' : S.dom (sr2lnksXs N es) := hdom
    show _ = (S.st (sr2lnksXs N es)).B - S.w (sr2lnksXs N es)
    rw [hL.st _ hdom', hL.w _ hdom']
    exact (sr2lnks_mix_sub L _ _ _).symm
  rw [sr2lnks_PA, ← hmix]
  refine sr2lnkw_group_pow hk hL hnc hη hN hdom _ hc (sr2lnk_K_spec_pool L) _ ?_
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := (sr2lnks_counts hk hL nc j).2.1
  have h' : ((sr2lnksTG L nc j : ℝ) + (sr2lnksCH L nc j : ℝ) + (sr2lnksFS L nc j : ℝ) +
      (sr2lnksOS L nc j : ℝ) + (sr2lnksUS L nc j : ℝ)) =
      (sr2lnkBp L nc : ℝ) * (((sr2lnkwPr L j : ℚ)) : ℝ) := by
    simp only [sr2lnkwPr]; exact_mod_cast this
  rw [h']; ring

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
# W16(d) nested kind: histogram tiles and the `hist` field (`ModSr2LayNestedKindHist`)

Prefix `sr2lnkh`.
* The grid tiles `sr2lnkhT S : Sr2lnkxTiles`. At slack `η`, the grid is the cube
  `{((i+1)η, (j+1)η, (k+1)η) : i, j, k ≤ ⌈5/η⌉}` (`List.ofFn`, mixed radix). The index of an
  instance is that of the rates `(R+η, A−X+η, B−G+η)`, each rounded up.
* `sr2lnkh_hist`: the `hist` field of `Sr2lnkxDimsAt` at `C0 = 32`, `K0 = 0`, slack multiplier
  `kη ≥ 9`, from `Sr2StepSetup` (`Sr2StateInv.setup_costs`), `Sr2StepFBound` (the rates are
  ≤ 3, so they lie inside the grid) and the preconditions `Sr2SizeEta`, `Sr2TightOrd`. The curve
  is bounded by `sr2lhc_matrixCurve_le`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. The grid -/

/-- The grid step (`η`, or `1` if `η ≤ 0`). -/
def sr2lnkhStep (η : ℚ) : ℚ := if 0 < η then η else 1

/-- The grid cap. -/
def sr2lnkhCap (η : ℚ) : ℕ := ⌈5 / sr2lnkhStep η⌉₊

/-- The grid index of a rate (rounded up, capped). -/
def sr2lnkhIdx (η x : ℚ) : ℕ := min ⌈x / sr2lnkhStep η⌉₊ (sr2lnkhCap η)

/-- The grid value of an index. -/
def sr2lnkhVal (η : ℚ) (i : ℕ) : ℚ := ((i : ℚ) + 1) * sr2lnkhStep η

/-- Decode a mixed-radix index. -/
def sr2lnkhDec (η : ℚ) (k : ℕ) : ℚ × ℚ × ℚ :=
  (sr2lnkhVal η (k / (sr2lnkhCap η + 1) / (sr2lnkhCap η + 1)),
    sr2lnkhVal η (k / (sr2lnkhCap η + 1) % (sr2lnkhCap η + 1)),
    sr2lnkhVal η (k % (sr2lnkhCap η + 1)))

/-- Encode three grid indices. -/
def sr2lnkhEnc (η : ℚ) (a b c : ℕ) : ℕ :=
  (a * (sr2lnkhCap η + 1) + b) * (sr2lnkhCap η + 1) + c

/-- The tiles at slack `η`. -/
def sr2lnkhTl (η : ℚ) : List (ℚ × ℚ × ℚ) :=
  List.ofFn fun k : Fin ((sr2lnkhCap η + 1) ^ 3) => sr2lnkhDec η k

/-- The histogram rates of an instance: `(R + η, A − X + η, B − G + η)`. -/
def sr2lnkhRates (S : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ) : ℚ × ℚ × ℚ :=
  ((S.st (es.map (srExchRate N))).R + η,
    (S.st (es.map (srExchRate N))).A - (S.st (es.map (srExchRate N))).X + η,
    (S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η)

/-- The tile index of an instance. -/
def sr2lnkhSi (S : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ) (_ _ _ : ℕ) : ℕ :=
  sr2lnkhEnc η (sr2lnkhIdx η (sr2lnkhRates S η N es).1) (sr2lnkhIdx η (sr2lnkhRates S η N es).2.1)
    (sr2lnkhIdx η (sr2lnkhRates S η N es).2.2)

theorem sr2lnkh_step_pos (η : ℚ) : 0 < sr2lnkhStep η := by
  unfold sr2lnkhStep; split_ifs with h
  · exact h
  · norm_num

theorem sr2lnkh_idx_le (η x : ℚ) : sr2lnkhIdx η x < sr2lnkhCap η + 1 :=
  Nat.lt_succ_of_le (min_le_right _ _)

theorem sr2lnkh_enc_lt (η : ℚ) {a b c : ℕ} (ha : a < sr2lnkhCap η + 1)
    (hb : b < sr2lnkhCap η + 1) (hc : c < sr2lnkhCap η + 1) :
    sr2lnkhEnc η a b c < (sr2lnkhCap η + 1) ^ 3 := by
  unfold sr2lnkhEnc
  set m := sr2lnkhCap η + 1
  have h1 : a * m + b < m * m := by
    calc a * m + b < a * m + m := by omega
      _ = (a + 1) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right _ ha
  have h2 : (a * m + b) * m + c < m * m * m := by
    calc (a * m + b) * m + c < (a * m + b) * m + m := by omega
      _ = (a * m + b + 1) * m := by ring
      _ ≤ m * m * m := Nat.mul_le_mul_right _ h1
  calc (a * m + b) * m + c < m * m * m := h2
    _ = m ^ 3 := by ring

theorem sr2lnkh_dec_enc (η : ℚ) {a b c : ℕ} (hb : b < sr2lnkhCap η + 1)
    (hc : c < sr2lnkhCap η + 1) :
    sr2lnkhDec η (sr2lnkhEnc η a b c) = (sr2lnkhVal η a, sr2lnkhVal η b, sr2lnkhVal η c) := by
  unfold sr2lnkhDec sr2lnkhEnc
  set m := sr2lnkhCap η + 1
  have hm : 0 < m := by omega
  have e1 : ((a * m + b) * m + c) / m = a * m + b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hc, zero_add]
  have e2 : (a * m + b) / m = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hb, zero_add]
  have e3 : (a * m + b) % m = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have e4 : ((a * m + b) * m + c) % m = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  rw [e1, e2, e3, e4]

theorem sr2lnkh_si_lt (S : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ) (a b c : ℕ) :
    sr2lnkhSi S η N es a b c < (sr2lnkhTl η).length := by
  rw [sr2lnkhTl, List.length_ofFn]
  exact sr2lnkh_enc_lt η (sr2lnkh_idx_le _ _) (sr2lnkh_idx_le _ _) (sr2lnkh_idx_le _ _)

theorem sr2lnkh_val_pos (η : ℚ) (i : ℕ) : 0 < sr2lnkhVal η i :=
  mul_pos (by positivity) (sr2lnkh_step_pos η)

theorem sr2lnkh_pos (η : ℚ) : ∀ s ∈ sr2lnkhTl η, 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2 := by
  intro s hs
  obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hs
  exact ⟨sr2lnkh_val_pos _ _, sr2lnkh_val_pos _ _, sr2lnkh_val_pos _ _⟩

/-- **The nested histogram tiles.** -/
def sr2lnkhT (S : Sr2NodeSpec) : Sr2lnkxTiles where
  tl := sr2lnkhTl
  si := sr2lnkhSi S
  si_lt := sr2lnkh_si_lt S
  pos := sr2lnkh_pos

/-- The tile entry at an encoded index. -/
theorem sr2lnkh_tile_eq (S : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ) (a b c : ℕ)
    (h : sr2lnkhSi S η N es a b c < (sr2lnkhTl η).length) :
    (sr2lnkhTl η)[sr2lnkhSi S η N es a b c]'h =
      (sr2lnkhVal η (sr2lnkhIdx η (sr2lnkhRates S η N es).1),
        sr2lnkhVal η (sr2lnkhIdx η (sr2lnkhRates S η N es).2.1),
        sr2lnkhVal η (sr2lnkhIdx η (sr2lnkhRates S η N es).2.2)) := by
  simp only [sr2lnkhTl, List.getElem_ofFn]
  exact sr2lnkh_dec_enc η (sr2lnkh_idx_le _ _) (sr2lnkh_idx_le _ _)

/-- The rounded value: `x ≤ Val (Idx x) ≤ x + 2η` for `0 ≤ x ≤ 5 + η`, `η > 0`. -/
theorem sr2lnkh_val_idx {η x : ℚ} (hη : 0 < η) (hx0 : 0 ≤ x) (hx5 : x ≤ 5 + η) :
    x ≤ sr2lnkhVal η (sr2lnkhIdx η x) ∧ sr2lnkhVal η (sr2lnkhIdx η x) ≤ x + 2 * η := by
  have hs : sr2lnkhStep η = η := by simp [sr2lnkhStep, hη]
  unfold sr2lnkhVal sr2lnkhIdx
  rw [hs]
  have hcap : sr2lnkhCap η = ⌈5 / η⌉₊ := by unfold sr2lnkhCap; rw [hs]
  rw [hcap]
  have hxη : 0 ≤ x / η := div_nonneg hx0 hη.le
  have hc1 : x / η ≤ (⌈x / η⌉₊ : ℚ) := Nat.le_ceil _
  have hc2 : (⌈x / η⌉₊ : ℚ) < x / η + 1 := Nat.ceil_lt_add_one hxη
  have hd : x / η * η = x := div_mul_cancel₀ x hη.ne'
  rcases le_total ⌈x / η⌉₊ ⌈5 / η⌉₊ with h | h
  · rw [min_eq_left h]
    constructor
    · have := mul_le_mul_of_nonneg_right hc1 hη.le
      nlinarith
    · have := mul_le_mul_of_nonneg_right hc2.le hη.le
      nlinarith
  · rw [min_eq_right h]
    have h5 : 5 / η ≤ (⌈5 / η⌉₊ : ℚ) := Nat.le_ceil _
    have hd5 : 5 / η * η = 5 := div_mul_cancel₀ 5 hη.ne'
    have hh : (⌈5 / η⌉₊ : ℚ) ≤ ⌈x / η⌉₊ := by exact_mod_cast h
    constructor
    · have := mul_le_mul_of_nonneg_right h5 hη.le
      nlinarith
    · have := mul_le_mul_of_nonneg_right (hh.trans hc2.le) hη.le
      nlinarith

/-! ## 2. The `hist` field -/

/-- The cube-tiling cost `a + b + c − (3/4) min` is monotone with unit slope. -/
theorem sr2lnkh_f_mono {a b c a' b' c' : ℝ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    a' + b' + c' - 3 / 4 * min a' (min b' c') ≤
      a + b + c - 3 / 4 * min a (min b c) + ((a' - a) + (b' - b) + (c' - c)) := by
  have : min a (min b c) ≤ min a' (min b' c') :=
    min_le_min ha (min_le_min hb hc)
  linarith

/-- **The `hist` field** of the nested family at the grid tiles. -/
theorem sr2lnkh_hist {S : Sr2NodeSpec} {L : Sr2LaySpec} (hset : Sr2StepSetup S L)
    (hF : Sr2StepFBound S) {η : ℚ} (hη : 0 < η) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    (hdom : S.dom (es.map (srExchRate N)))
    (hsz : Sr2SizeEta N (S.st (es.map (srExchRate N))) η inst)
    (hord : Sr2TightOrd N (S.w (es.map (srExchRate N))) w) {kη : ℕ} (hk : 9 ≤ kη)
    (h : sr2lnkhSi S η N es numR numI numJ < (sr2lnkhTl η).length) :
    numR ≤ srExpSizeExact N ((sr2lnkhTl η)[sr2lnkhSi S η N es numR numI numJ]'h).1 ∧
    numI ≤ srExpSizeExact N ((sr2lnkhTl η)[sr2lnkhSi S η N es numR numI numJ]'h).2.1 ∧
    numJ ≤ srExpSizeExact N ((sr2lnkhTl η)[sr2lnkhSi S η N es numR numI numJ]'h).2.2 ∧
    (N : ℝ) ^ (matrixCurve (((sr2lnkhTl η)[sr2lnkhSi S η N es numR numI numJ]'h).1 : ℝ)
      (((sr2lnkhTl η)[sr2lnkhSi S η N es numR numI numJ]'h).2.1 : ℝ)
      (((sr2lnkhTl η)[sr2lnkhSi S η N es numR numI numJ]'h).2.2 : ℝ)) * (2 : ℝ) ^ w ≤
      sr2lcPow 32 0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
        (kη : ℚ) * η) := by
  rw [sr2lnkh_tile_eq]
  set xs := es.map (srExchRate N)
  set s := S.st xs with hsdef
  obtain ⟨parent, t, ht, hinv⟩ := hset xs hdom
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hc := (hinv.setup_costs hσ ht).1
  have hFle := hF xs hdom
  have := hinv.X_nonneg; have := hinv.X_le; have := hinv.G_nonneg; have := hinv.G_lt
  have := hinv.w_lt; have := hinv.A_gt; have := hinv.B_gt; have := hinv.RG
  have hR0 : 0 ≤ s.R := by linarith
  simp only [sr2fsF] at hFle hc ⊢
  have hr1 := sr2lnkh_val_idx hη (x := s.R + η) (by linarith) (by linarith)
  have hr2 := sr2lnkh_val_idx hη (x := s.A - s.X + η) (by linarith) (by linarith)
  have hr3 := sr2lnkh_val_idx hη (x := s.B - s.G + η) (by linarith) (by linarith)
  simp only [sr2lnkhRates]
  set a := sr2lnkhVal η (sr2lnkhIdx η (s.R + η))
  set b := sr2lnkhVal η (sr2lnkhIdx η (s.A - s.X + η))
  set c := sr2lnkhVal η (sr2lnkhIdx η (s.B - s.G + η))
  refine ⟨hsz.1.trans (srExpSizeExact_mono N (by linarith) hr1.1),
    hsz.2.1.trans (srExpSizeExact_mono N (by linarith) hr2.1),
    hsz.2.2.1.trans (srExpSizeExact_mono N (by linarith) hr3.1), ?_⟩
  -- the curve
  have ha : (0 : ℝ) < a := by exact_mod_cast sr2lnkh_val_pos η _
  have hb : (0 : ℝ) < b := by exact_mod_cast sr2lnkh_val_pos η _
  have hcc : (0 : ℝ) < c := by exact_mod_cast sr2lnkh_val_pos η _
  have hcurve := sr2lhc_matrixCurve_le ha hb hcc
  have hR1 : (s.R : ℝ) ≤ a := by
    have : ((s.R + η : ℚ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hr1.1
    push_cast at this; linarith [(by exact_mod_cast hη.le : (0 : ℝ) ≤ η)]
  have hR2 : ((s.A - s.X : ℚ) : ℝ) ≤ b := by
    have : ((s.A - s.X + η : ℚ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hr2.1
    push_cast at this ⊢; linarith [(by exact_mod_cast hη.le : (0 : ℝ) ≤ η)]
  have hR3 : ((s.B - s.G : ℚ) : ℝ) ≤ c := by
    have : ((s.B - s.G + η : ℚ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hr3.1
    push_cast at this ⊢; linarith [(by exact_mod_cast hη.le : (0 : ℝ) ≤ η)]
  have hU1 : (a : ℝ) ≤ s.R + 3 * η := by
    have : (a : ℝ) ≤ ((s.R + η + 2 * η : ℚ) : ℝ) := by exact_mod_cast hr1.2
    push_cast at this; linarith
  have hU2 : (b : ℝ) ≤ ((s.A - s.X : ℚ) : ℝ) + 3 * η := by
    have : (b : ℝ) ≤ ((s.A - s.X + η + 2 * η : ℚ) : ℝ) := by exact_mod_cast hr2.2
    push_cast at this ⊢; linarith
  have hU3 : (c : ℝ) ≤ ((s.B - s.G : ℚ) : ℝ) + 3 * η := by
    have : (c : ℝ) ≤ ((s.B - s.G + η + 2 * η : ℚ) : ℝ) := by exact_mod_cast hr3.2
    push_cast at this ⊢; linarith
  have hmono := sr2lnkh_f_mono hR1 hR2 hR3
  -- the ledger, in ℝ
  have hcR : ((s.R + s.A + s.B - s.X - s.G - 3 / 4 * min (min s.R (s.A - s.X)) (s.B - s.G) +
      S.w xs : ℚ) : ℝ) < ((s.R + s.A + s.B - S.d xs : ℚ) : ℝ) := by exact_mod_cast hc
  have hmin : ((min (min s.R (s.A - s.X)) (s.B - s.G) : ℚ) : ℝ) =
      min (s.R : ℝ) (min ((s.A - s.X : ℚ) : ℝ) ((s.B - s.G : ℚ) : ℝ)) := by
    push_cast; rw [min_assoc]
  rw [Rat.cast_add, Rat.cast_sub, Rat.cast_sub, Rat.cast_mul, hmin] at hcR
  -- the order
  have hwo : 0 ≤ S.w xs := by linarith
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have h2w : (2 : ℝ) ^ w ≤ 32 * (N : ℝ) ^ ((S.w xs : ℚ) : ℝ) := by
    have h1 : ((2 ^ w : ℕ) : ℝ) ≤ ((32 * srExpSizeExact N (S.w xs) : ℕ) : ℝ) := by
      exact_mod_cast hord.2
    have h2 := srExpSizeExact_le_rpow hN hwo
    push_cast at h1; linarith
  set E : ℝ := (a : ℝ) + b + c - 3 / 4 * min (a : ℝ) (min (b : ℝ) c) with hE
  have hexp : E + ((S.w xs : ℚ) : ℝ) ≤
      (((s.R + s.A + s.B - S.d xs + (kη : ℚ) * η : ℚ)) : ℝ) := by
    have hk' : (9 : ℝ) ≤ kη := by exact_mod_cast hk
    have hηR : (0 : ℝ) ≤ η := by exact_mod_cast hη.le
    have : (9 : ℝ) * η ≤ kη * η := mul_le_mul_of_nonneg_right hk' hηR
    push_cast at hcR hmono hU1 hU2 hU3 ⊢
    linarith
  unfold sr2lcPow
  rw [pow_zero, mul_one]
  calc (N : ℝ) ^ matrixCurve (a : ℝ) (b : ℝ) (c : ℝ) * (2 : ℝ) ^ w
      ≤ (N : ℝ) ^ E * (32 * (N : ℝ) ^ ((S.w xs : ℚ) : ℝ)) :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le hNR hcurve) h2w (by positivity)
          (by positivity)
    _ = 32 * (N : ℝ) ^ (E + ((S.w xs : ℚ) : ℝ)) := by rw [Real.rpow_add hNpos]; ring
    _ ≤ 32 * (N : ℝ) ^ (((s.R + s.A + s.B - S.d xs + (kη : ℚ) * η : ℚ)) : ℝ) := by
        gcongr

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
# W16(d) nested kind: the price field (`ModSr2LayNestedKindPriceBd`)

Prefix `sr2lnkz`.

The frame of an instance (`sr2lnkdFrame`, at capacity `n ≥ nc` and content `nc`) pays
`nOut · 2^{M t price} · 2^w`:
* `M·price(ty_j) = b′(n)·cost_j` (`sr2lnkz_ty_price`), so `M t price = t Σ_j ks_j b′(n) cost_j`;
* `nOut ≤ 4 PO` and `PO = 2^{t Σ_j ks_j b(nc) B_*j}`;
* with `x = n/nc`, both together are `2^{b t Σ_j ks_j (x cost_j + B_*j)}`, and W14 (`sr2lnk_group`,
  the new `sr2lnkK` covering `Σ|cost| + Σ|B_*|`) bounds the exponent by
  `Lr (Σ_j λ_j (cost_j + B_*j) + 3σ/4) + const` once `x ≤ 1 + ϑ` (`ϑ = σ/(4(Σ|cost|+1))`);
* the ledger `sr2lnkmp_mix` gives `Σ λ (cost + w + B_*) ≤ F − d − σ`, and `2^w ≤ 32 N^{wo}`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Template prices and signs -/

/-- `M · price(ty_j) = b′(n) · cost_j`. -/
theorem sr2lnkz_ty_price {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (n : ℕ) (j : Fin L.nb) :
    (sr2lnkM L : ℝ) * (sr2lnkTy L n j).price = sr2lnkBp L n * sr2lnkCost L j := by
  have hmult := sr2lnkMult_spec hL.blk n j
  have hmR : ((sr2lnkMult L n j : ℕ) : ℝ) * sr2lnkM L = sr2lnkBp L n * ((sr2lnkCol L j : ℚ) : ℝ) := by
    exact_mod_cast hmult
  cases hD : sr2lnklmDense (sr2lnkTy L n) j with
  | false =>
    obtain ⟨pc, row, grouped, gt, hr, hdn, hgt, hty⟩ := sr2lnkc_tmpl hk hL n j hD
    have hty' : sr2lnkTy L n j = .sparse ((sr2lnProd (L.blk j).s row).axes gt) (sr2lnkMult L n j) :=
      hty _
    have hCc : sr2lnkCol L j = (sr2lnProd (L.blk j).s row).c := by
      simp only [sr2lnkCol, sr2lnkColOf, hr]; simp [hdn, hgt]
    have hcost : sr2lnkCost L j = ((sr2lnProd (L.blk j).s row).c : ℝ) *
        (((sr2lnProd (L.blk j).s row).axes gt).price : ℝ) := by
      simp only [sr2lnkCost, sr2lnkCostOf, hr, hdn, hgt]
    rw [hty', hcost, IncFactor.price, ← mul_assoc, mul_comm (sr2lnkM L : ℝ), hmR, hCc, mul_assoc]
  | true =>
    obtain ⟨pc, row, grouped, hr, hty, hcol⟩ := sr2lnkq_tmpl_dense hk hL n j hD
    have hty' : sr2lnkTy L n j = .dense (sr2lnProd (L.blk j).s row).l (sr2lnProd (L.blk j).s row).u
        (sr2lnProd (L.blk j).s row).c (sr2lnkMult L n j) := hty _
    have hcost : sr2lnkCost L j = matrixCurve ((sr2lnProd (L.blk j).s row).l : ℝ)
        ((sr2lnProd (L.blk j).s row).u : ℝ) ((sr2lnProd (L.blk j).s row).c : ℝ) := by
      have hnot : ¬ ((sr2lnProd (L.blk j).s row).isDense = false ∧
          ∃ g, (sr2lnProd (L.blk j).s row).gate = some g) := by
        rintro ⟨hdn, g, hg⟩
        have h1 : sr2lnkTyOf (L.blk j) 1 = .sparse ((sr2lnProd (L.blk j).s row).axes g) 1 := by
          simp only [sr2lnkTyOf, hr, sr2lnFactor, hdn, hg]
        rw [hty] at h1; exact absurd h1 (by simp)
      simp only [sr2lnkCost, sr2lnkCostOf, hr]
      cases hdn : (sr2lnProd (L.blk j).s row).isDense <;>
        cases hgt : (sr2lnProd (L.blk j).s row).gate
      · rfl
      · exact absurd ⟨hdn, _, hgt⟩ hnot
      · rfl
      · rfl
    rw [hcol] at hmR
    rw [hty', hcost, IncFactor.price, ← mul_assoc, mul_comm (sr2lnkM L : ℝ), hmR]
    push_cast; ring

/-- The two outer-rate spellings agree. -/
theorem sr2lnkz_outer_eq (b : Sr2Block) : sr2lnkOuterOf b = sr2lnkOuterRate b := by
  unfold sr2lnkOuterOf sr2lnkOuterRate; rfl

/-- Costs and outer rates of a nested spec are nonnegative. -/
theorem sr2lnkz_signs {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (j : Fin L.nb) :
    0 ≤ sr2lnkCost L j ∧ 0 ≤ sr2lnkOuterOf (L.blk j) := by
  obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
  obtain ⟨-, hw, -, H⟩ := sr2ln_blk_ok hr (hL.blk j)
  have hP := H.product
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hu := hP.u_pos; have hul := hP.u_lt_l; have huc := hP.u_lt_c; have hbp := hP.b_pos
  refine ⟨?_, ?_⟩
  · simp only [sr2lnkCost, sr2lnkCostOf, hr]
    cases hdn : (sr2lnProd (L.blk j).s row).isDense <;>
      cases hgt : (sr2lnProd (L.blk j).s row).gate
    · exact (matrixCurve_pos _ _ _ (by exact_mod_cast (by linarith : (0:ℚ) < _))
        (by exact_mod_cast (by linarith : (0:ℚ) < _))
        (by exact_mod_cast (by linarith : (0:ℚ) < _))).le
    · rename_i g
      simp only
      rcases hP.kind with ⟨hd', _⟩ | ⟨_, g', hg', hval, _, hlc, _⟩
      · rw [hdn] at hd'; exact absurd hd' (by decide)
      rw [hgt] at hg'; obtain rfl := Option.some.inj hg'
      have hc : (0 : ℚ) < (sr2lnProd (L.blk j).s row).c := by linarith
      have : (0 : ℚ) ≤ (sr2lnProd (L.blk j).s row).c * ((sr2lnProd (L.blk j).s row).axes g).price := by
        simp only [Sr2ProductRec.axes]
        rw [mul_div_cancel₀ _ hc.ne']; linarith
      exact_mod_cast this
    · exact (matrixCurve_pos _ _ _ (by exact_mod_cast (by linarith : (0:ℚ) < _))
        (by exact_mod_cast (by linarith : (0:ℚ) < _))
        (by exact_mod_cast (by linarith : (0:ℚ) < _))).le
    · exact (matrixCurve_pos _ _ _ (by exact_mod_cast (by linarith : (0:ℚ) < _))
        (by exact_mod_cast (by linarith : (0:ℚ) < _))
        (by exact_mod_cast (by linarith : (0:ℚ) < _))).le
  · have hb' : (sr2lnProd (L.blk j).s row).b = sr2lnkOuterOf (L.blk j) := by
      simp only [sr2lnkOuterOf, hr, Sr2ProductRec.b, sr2lnProd, hw]; ring
    rw [← hb']; linarith

/-! ## 2. Real-arithmetic helpers -/

/-- `2^{lg·r} ≤ N^r` once `2^lg ≤ N` and `r ≥ 0`. -/
theorem sr2lnkz_two_rpow_le {N lg : ℕ} (h : 2 ^ lg ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    (2 : ℝ) ^ ((lg : ℝ) * r) ≤ (N : ℝ) ^ r := by
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) hr

/-- `(lg + 1)(1 + e) Y ≤ lg (Z + e Cm) + Cm (1 + e)` for `0 ≤ Y ≤ min Z Cm`, `e ≥ 0`. -/
theorem sr2lnkz_exp_split (lg : ℕ) {e Y Z Cm : ℝ} (he : 0 ≤ e) (hY : 0 ≤ Y) (hYZ : Y ≤ Z)
    (hYC : Y ≤ Cm) : ((lg : ℝ) + 1) * (1 + e) * Y ≤ lg * (Z + e * Cm) + Cm * (1 + e) := by
  have hl : (0 : ℝ) ≤ lg := Nat.cast_nonneg _
  have h1 : (lg : ℝ) * Y ≤ lg * Z := mul_le_mul_of_nonneg_left hYZ hl
  have h2 : (lg : ℝ) * (e * Y) ≤ lg * (e * Cm) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYC he) hl
  have h3 : e * Y ≤ e * Cm := mul_le_mul_of_nonneg_left hYC he
  nlinarith

/-- **Monotonicity of the budget** in the constant, the log power and the exponent. -/
theorem sr2lnkq_pow_mono {C C' : ℝ} {K K' N : ℕ} {r r' : ℚ} (hC : 0 ≤ C) (hCC : C ≤ C')
    (hK : K ≤ K') (hN : 1 ≤ N) (hr : r ≤ r') : sr2lcPow C K N r ≤ sr2lcPow C' K' N r' := by
  unfold sr2lcPow
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : (0 : ℝ) ≤ Real.log N := Real.log_nonneg hN'
  have h1 : (Real.log (N : ℝ) + 1) ^ K ≤ (Real.log (N : ℝ) + 1) ^ K' :=
    pow_le_pow_right₀ (by linarith) hK
  have h2 : (N : ℝ) ^ ((r : ℚ) : ℝ) ≤ (N : ℝ) ^ ((r' : ℚ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN' (by exact_mod_cast hr)
  have h0 : (0 : ℝ) ≤ (Real.log (N : ℝ) + 1) ^ K := by positivity
  have h0' : (0 : ℝ) ≤ (N : ℝ) ^ ((r : ℚ) : ℝ) := by positivity
  exact mul_le_mul (mul_le_mul hCC h1 h0 (hC.trans hCC)) h2 h0'
    (mul_nonneg (hC.trans hCC) (h0.trans h1))

/-! ## 3. Constants -/

/-- `Cm = Σ|cost_j| + Σ|B_*j| + 1`. -/
noncomputable def sr2lnkzCm (L : Sr2LaySpec) : ℝ :=
  (∑ j, |sr2lnkCost L j|) + (∑ j, |((sr2lnkOuterRate (L.blk j) : ℚ) : ℝ)|) + 1

theorem sr2lnkzCm_pos (L : Sr2LaySpec) : 1 ≤ sr2lnkzCm L := by
  unfold sr2lnkzCm
  have := Finset.sum_nonneg fun j (_ : j ∈ (univ : Finset (Fin L.nb))) => abs_nonneg (sr2lnkCost L j)
  have := Finset.sum_nonneg fun j (_ : j ∈ (univ : Finset (Fin L.nb))) =>
    abs_nonneg (((sr2lnkOuterRate (L.blk j) : ℚ) : ℝ))
  linarith

/-- The admissible inflation `ϑ = σ / (4 Cm)`: the price needs `n ≤ (1 + ϑ) nc`. -/
noncomputable def sr2lnkzTheta (L : Sr2LaySpec) : ℝ := (sr2LSlack : ℝ) / (4 * sr2lnkzCm L)

theorem sr2lnkzTheta_pos (L : Sr2LaySpec) : 0 < sr2lnkzTheta L := by
  unfold sr2lnkzTheta
  have := sr2lnkzCm_pos L
  have : (0 : ℝ) < (sr2LSlack : ℝ) := by sr2_slack
  positivity

/-- The slack multiplier of the price: `kq ≥ Cm / δ`. -/
noncomputable def sr2lnkzKq (L : Sr2LaySpec) : ℕ := ⌈sr2lnkzCm L / (sr2lnksDel L : ℝ)⌉₊

/-- The price constant. -/
noncomputable def sr2lnkzC (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℝ :=
  128 * (2 : ℝ) ^ (2 * (sr2lnkBp L nc : ℝ) * (1 + L.nb) * sr2lnkzCm L) *
    (2 : ℝ) ^ (sr2lnkzCm L * (1 + (η : ℝ) / (sr2lnksDel L : ℝ)))


/-! ## 4. The outer capacity -/

/-- The outer-code capacity `PO t = 2^{t Σ_j ks_j (fT + fS + us)_j}`. -/
theorem sr2lnkz_PO (L : Sr2LaySpec) (n nc : ℕ) (hcap : Sr2lnksCaps L n nc) (η : ℚ) (N : ℕ)
    (es : List ℕ) (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))
    (t : ℕ) : (sr2lnksGeo L n nc hcap η N es om).PO t =
    2 ^ (t * ∑ j : Fin L.nb, sr2lnksKs L nc η N es j *
      (sr2lnksFT L nc j + sr2lnksFS L nc j + sr2lnksUS L nc j)) := by
  unfold Sr2lnklGeo.PO Sr2lnklGeo.rO
  rw [sr2lnklm_bsR_prod _ _ _ _ _ _ (sr2lnksGeo L n nc hcap η N es om).ks_le, sr2lnks_G,
    sr2lnks_geo_ks, sr2lnks_sum_range]
  congr 2

/-! ## 5. The price -/

/-- **The price field** of the nested family: at every digit vector,
`nOut · 2^{M t price} · 2^w ≤ C N^{F − d + kq η}`. -/
theorem sr2lnkz_price {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) {n nc : ℕ} (hcap : Sr2lnksCaps L n nc) (hn : nc ≤ n) (hnc : 0 < nc)
    (hx : (n : ℝ) ≤ (1 + sr2lnkzTheta L) * nc) {η : ℚ} (hη : 0 ≤ η) {N : ℕ}
    (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
    (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {lim : Light.Limits} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE)
    (φ : Fin (sr2lnkdNd L n nc hcap om η N es) → Fin (sr2lnkdRadOf L n nc hcap om η N es)) :
    ((sr2lnkdFrame L n nc hcap om η N es (numR := numR) π φ).nOut : ℝ) *
        (2 : ℝ) ^ ((((sr2lnkdFrame L n nc hcap om η N es (numR := numR) π φ).ent.2 *
          (sr2lnkdFrame L n nc hcap om η N es (numR := numR) π φ).t : ℕ) : ℝ) *
          incMixPrice (sr2lnkdFrame L n nc hcap om η N es (numR := numR) π φ).ent.1) *
        (2 : ℝ) ^ w ≤
      sr2lcPow (sr2lnkzC L nc η) 0 N (sr2fsF (S.st (es.map (srExchRate N))) -
        S.d (es.map (srExchRate N)) + sr2lnkzKq L * η) := by
  -- setup
  have hdom : S.dom (sr2lnksXs N es) := hpre.dom
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  set Γ := sr2lnksGeo L n nc hcap η N es om with hΓ
  set t := sr2lnksT L nc η N es with ht
  set ks := sr2lnksKs L nc η N es with hks
  have hRlt := sr2lnks_numR_lt hk hL hcap hnc hη hdom hLr om hpre.size.1
  have hPlt := sr2lnks_nP_lt hk hL hcap hnc hη hdom hLr om hpre.pool.2.2.2.2.2.1
  have hPv : sr2lnkdNPv L n nc hcap om η N es nP = Γ.PA t := max_eq_right hPlt.le
  have hnOut : (sr2lnkdFrame L n nc hcap om η N es (numR := numR) π φ).nOut ≤ 4 * Γ.PO t :=
    sr2lnklm_nOut_le Γ t numR numJ nP _ (fun j => Fin.castLE (le_max_left _ _) (π j))
      ((sr2lnkdSplitOf L n nc hcap η N es om).fp t φ) hRlt.le hPv.le
  -- notation
  set lam : Fin L.nb → ℝ := fun j => ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) with hlamdef
  set cost : Fin L.nb → ℝ := fun j => sr2lnkCost L j with hcostdef
  set Bs : Fin L.nb → ℝ := fun j => ((sr2lnkOuterOf (L.blk j) : ℚ) : ℝ) with hBsdef
  set b : ℝ := (sr2lnkBp L nc : ℝ) with hbdef
  set x : ℝ := (n : ℝ) / nc with hxdef
  set Lr := sr2lnksLr L η N with hLrdef
  have hncR : (0 : ℝ) < nc := by exact_mod_cast hnc
  have hbpn : (sr2lnkBp L n : ℝ) = x * b := by
    simp only [hxdef, hbdef, sr2lnkBp]; push_cast; field_simp
  have hx1 : 1 ≤ x := by
    rw [hxdef, le_div_iff₀ hncR, one_mul]; exact_mod_cast hn
  have hθ := sr2lnkzTheta_pos L
  have hCm := sr2lnkzCm_pos L
  have hσ : (0 : ℝ) < (sr2LSlack : ℝ) := by sr2_slack
  have hσ1 : (sr2LSlack : ℝ) ≤ 1 := by sr2_slack
  have hθ1 : sr2lnkzTheta L ≤ 1 := by
    unfold sr2lnkzTheta; rw [div_le_one (by positivity)]; linarith
  have hx2 : x ≤ 1 + sr2lnkzTheta L := by
    rw [hxdef, div_le_iff₀ hncR]; exact hx
  have hlam0 : ∀ j, 0 ≤ lam j := fun j => by
    show (0 : ℝ) ≤ ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ); exact_mod_cast hL.lam_nonneg _ hdom j
  have hlamsum : ∑ j, lam j = 1 := by
    simp only [hlamdef]; rw [← Rat.cast_sum, hL.lam_sum _ hdom, Rat.cast_one]
  have hlam1 : ∀ j, lam j ≤ 1 := fun j => by
    rw [← hlamsum]
    exact Finset.single_le_sum (f := lam) (fun i _ => hlam0 i) (mem_univ j)
  have hsg := fun j => sr2lnkz_signs hk hL j
  have hcost0 : ∀ j, 0 ≤ cost j := fun j => (hsg j).1
  have hBs0 : ∀ j, 0 ≤ Bs j := fun j => by simp only [hBsdef]; exact_mod_cast (hsg j).2
  have hcabs : ∑ j, |sr2lnkCost L j| = ∑ j, cost j :=
    Finset.sum_congr rfl fun j _ => abs_of_nonneg (hcost0 j)
  have hBabs : ∑ j, |((sr2lnkOuterRate (L.blk j) : ℚ) : ℝ)| = ∑ j, Bs j :=
    Finset.sum_congr rfl fun j _ => by
      rw [← sr2lnkz_outer_eq]; exact abs_of_nonneg (hBs0 j)
  have hCmeq : sr2lnkzCm L = ∑ j, cost j + ∑ j, Bs j + 1 := by
    unfold sr2lnkzCm; rw [hcabs, hBabs]
  -- the per-unit charges
  set c : Fin L.nb → ℝ := fun j => x * cost j + Bs j with hcdef
  have hc0 : ∀ j, 0 ≤ c j := fun j =>
    add_nonneg (mul_nonneg (by linarith) (hcost0 j)) (hBs0 j)
  obtain ⟨-, -, -, hgrp⟩ := sr2lnk_group lam hlam0 hlamsum
    (Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))) (sr2lnkK_pos L) hLr c hc0
  -- the bits of `nOut · 2^{price}`
  set Tb : ℝ := b * ((t : ℝ) * ∑ j, (ks j : ℝ) * c j) with hTbdef
  have hcontent : ∀ j : Fin L.nb, ((sr2lnksFT L nc j + sr2lnksFS L nc j + sr2lnksUS L nc j : ℕ) : ℝ) =
      b * Bs j := by
    intro j
    obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
    have := (sr2lnkq_content hL nc j hr).2.2.2.2.2
    simp only [hbdef, hBsdef]; exact_mod_cast this
  have hbits : ((t * ∑ j : Fin L.nb, ks j * (sr2lnksFT L nc j + sr2lnksFS L nc j +
      sr2lnksUS L nc j) : ℕ) : ℝ) + ((sr2lnkM L * t : ℕ) : ℝ) *
        incMixPrice (sr2itFactors (sr2lnkTy L n) ks) = Tb := by
    rw [sr2itFactors_price]
    simp only [hTbdef]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := hcontent j
    have h2 : (sr2lnkM L : ℝ) * (sr2lnkTy L n j).price = x * b * cost j := by
      rw [sr2lnkz_ty_price hk hL n j, hbpn]
    have h3 : c j = x * cost j + Bs j := rfl
    push_cast at h1
    rw [h3]
    linear_combination ((t : ℝ) * ks j) * h1 + ((t : ℝ) * ks j) * h2
  -- bounding the bits
  have hK1 : (1 : ℝ) ≤ sr2lnkK L := by exact_mod_cast sr2lnkK_pos L
  have hS1 : ∑ j, lam j * c j ≤ ∑ j, lam j * (cost j + Bs j) + (x - 1) * ∑ j, cost j := by
    have e : ∑ j, lam j * c j = ∑ j, lam j * (cost j + Bs j) + (x - 1) * ∑ j, lam j * cost j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [hcdef]; ring
    have h : ∑ j, lam j * cost j ≤ ∑ j, cost j := Finset.sum_le_sum fun j _ => by
      have := mul_le_mul_of_nonneg_right (hlam1 j) (hcost0 j); linarith
    have := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ x - 1)
    rw [e]; linarith
  have hS2 : ∑ j, c j ≤ x * (∑ j, cost j + ∑ j, Bs j) := by
    simp only [hcdef]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have : 0 ≤ ∑ j, Bs j := Finset.sum_nonneg fun j _ => hBs0 j
    have := mul_le_mul_of_nonneg_right hx1 this
    rw [mul_add]; linarith
  have hS3 : (∑ j, cost j + ∑ j, Bs j) / sr2lnkK L ≤ (sr2LSlack : ℝ) / 4 := by
    have := sr2lnk_K_spec_of L (x := ∑ j, cost j + ∑ j, Bs j) (by rw [hcabs, hBabs])
    exact this
  have hsc0 : 0 ≤ ∑ j, c j := Finset.sum_nonneg fun j _ => hc0 j
  have hS4 : ∑ j, c j ≤ 2 * sr2lnkzCm L := by
    rw [hCmeq]
    have : 0 ≤ ∑ j, cost j + ∑ j, Bs j :=
      add_nonneg (Finset.sum_nonneg fun j _ => hcost0 j) (Finset.sum_nonneg fun j _ => hBs0 j)
    have := mul_le_mul_of_nonneg_right (by linarith : x ≤ 2) this
    linarith
  have hLr0 : 0 ≤ Lr := le_trans (by positivity) hLr
  set Y : ℝ := ∑ j, lam j * (cost j + Bs j) + 3 * (sr2LSlack : ℝ) / 4 with hYdef
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  have hTb : Tb ≤ Lr * Y + 2 * b * (1 + L.nb) * sr2lnkzCm L := by
    have hgrp' : Tb ≤ Lr * ∑ j, lam j * c j + Lr / sr2lnkK L * ∑ j, c j +
        b * (1 + L.nb / sr2lnkK L) * ∑ j, c j := hgrp
    have hθc : (x - 1) * ∑ j, cost j ≤ (sr2LSlack : ℝ) / 4 := by
      have h1 : (x - 1) * ∑ j, cost j ≤ sr2lnkzTheta L * sr2lnkzCm L := by
        have : ∑ j, cost j ≤ sr2lnkzCm L := by
          rw [hCmeq]; have := Finset.sum_nonneg fun j (_ : j ∈ univ) => hBs0 j; linarith
        have h0 : 0 ≤ ∑ j, cost j := Finset.sum_nonneg fun j _ => hcost0 j
        exact mul_le_mul (by linarith) this h0 hθ.le
      have h2 : sr2lnkzTheta L * sr2lnkzCm L = (sr2LSlack : ℝ) / 4 := by
        unfold sr2lnkzTheta; field_simp
      linarith
    have hKc : (∑ j, c j) / sr2lnkK L ≤ x * ((sr2LSlack : ℝ) / 4) := by
      have hK0 : (0 : ℝ) < sr2lnkK L := by linarith
      calc (∑ j, c j) / sr2lnkK L ≤ x * (∑ j, cost j + ∑ j, Bs j) / sr2lnkK L :=
            div_le_div_of_nonneg_right hS2 hK0.le
        _ = x * ((∑ j, cost j + ∑ j, Bs j) / sr2lnkK L) := by ring
        _ ≤ x * ((sr2LSlack : ℝ) / 4) := mul_le_mul_of_nonneg_left hS3 (by linarith)
    have hm1 : Lr / sr2lnkK L * ∑ j, c j ≤ Lr * (x * ((sr2LSlack : ℝ) / 4)) := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hKc hLr0
    have hm2 : b * (1 + L.nb / sr2lnkK L) * ∑ j, c j ≤ 2 * b * (1 + L.nb) * sr2lnkzCm L := by
      have h1 : (L.nb : ℝ) / sr2lnkK L ≤ L.nb := div_le_self (Nat.cast_nonneg _) hK1
      have h2 : b * (1 + L.nb / sr2lnkK L) ≤ b * (1 + L.nb) :=
        mul_le_mul_of_nonneg_left (by linarith) hb0
      have h3 : 0 ≤ b * (1 + L.nb / sr2lnkK L) := by positivity
      calc b * (1 + L.nb / sr2lnkK L) * ∑ j, c j ≤ b * (1 + L.nb) * (2 * sr2lnkzCm L) :=
            mul_le_mul h2 hS4 hsc0 (by positivity)
        _ = 2 * b * (1 + L.nb) * sr2lnkzCm L := by ring
    have hm3 : Lr * ∑ j, lam j * c j + Lr * (x * ((sr2LSlack : ℝ) / 4)) ≤ Lr * Y := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hLr0
      simp only [hYdef]
      have : x * ((sr2LSlack : ℝ) / 4) ≤ (sr2LSlack : ℝ) / 2 := by
        have := mul_le_mul_of_nonneg_right (by linarith : x ≤ 2) (by linarith : (0 : ℝ) ≤ (sr2LSlack : ℝ) / 4)
        linarith
      linarith
    linarith
  -- the ledger
  set wo : ℝ := ((S.w (sr2lnksXs N es) : ℚ) : ℝ) with hwodef
  set FD : ℝ := ((sr2fsF (S.st (sr2lnksXs N es)) - S.d (sr2lnksXs N es) : ℚ) : ℝ) with hFDdef
  have hwo : wo = ∑ j, lam j * (((L.blk j).w : ℚ) : ℝ) := by
    simp only [hwodef, hlamdef]
    rw [hL.w _ hdom]; unfold Sr2LaySpec.mix; push_cast; rfl
  have hmix := sr2lnkmp_mix hk hL hdom
  have hmarg : sr2lnkmpMargin = sr2LSlack := by
    simp [sr2lnkmpMargin, sr2Eps_eq_slack]
  rw [hmarg] at hmix
  have hYZ : Y ≤ FD - wo - (sr2LSlack : ℝ) / 4 := by
    have e : ∑ j, ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) *
        (sr2lnkCostOf (L.blk j) + (((L.blk j).w + sr2lnkOuterOf (L.blk j) : ℚ) : ℝ)) =
        ∑ j, lam j * (cost j + Bs j) + ∑ j, lam j * (((L.blk j).w : ℚ) : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hlamdef, hcostdef, hBsdef, sr2lnkCost]; push_cast; ring
    rw [e, ← hwo] at hmix
    have : ((sr2fsF (S.st (sr2lnksXs N es)) - S.d (sr2lnksXs N es) - sr2LSlack : ℚ) : ℝ) =
        FD - (sr2LSlack : ℝ) := by simp only [hFDdef]; push_cast; ring
    rw [this] at hmix
    simp only [hYdef]; linarith
  have hY0 : 0 ≤ Y := by
    have : 0 ≤ ∑ j, lam j * (cost j + Bs j) := Finset.sum_nonneg fun j _ =>
      mul_nonneg (hlam0 j) (add_nonneg (hcost0 j) (hBs0 j))
    simp only [hYdef]; linarith
  have hYC : Y ≤ sr2lnkzCm L := by
    have : ∑ j, lam j * (cost j + Bs j) ≤ ∑ j, (cost j + Bs j) := Finset.sum_le_sum fun j _ => by
      have := mul_le_mul_of_nonneg_right (hlam1 j) (add_nonneg (hcost0 j) (hBs0 j)); linarith
    rw [Finset.sum_add_distrib] at this
    simp only [hYdef]; rw [hCmeq]; linarith
  -- the exponent split
  set e : ℝ := ((η : ℚ) : ℝ) / ((sr2lnksDel L : ℚ) : ℝ) with hedef
  have hδ : (0 : ℝ) < ((sr2lnksDel L : ℚ) : ℝ) := by exact_mod_cast sr2lnksDel_pos hk hL
  have he0 : 0 ≤ e := div_nonneg (by exact_mod_cast hη) hδ.le
  have hLreq : Lr = ((Nat.log2 N : ℝ) + 1) * (1 + e) := by
    simp only [hLrdef, sr2lnksLr, hedef]; push_cast; ring
  have hsplit := sr2lnkz_exp_split (Nat.log2 N) he0 hY0 hYZ hYC
  rw [← hLreq] at hsplit
  have hZ0 : 0 ≤ FD - wo - (sr2LSlack : ℝ) / 4 + e * sr2lnkzCm L := by
    have := mul_nonneg he0 (by linarith : (0 : ℝ) ≤ sr2lnkzCm L); linarith
  -- assembling
  have hwo0 : (0 : ℚ) ≤ S.w (sr2lnksXs N es) := by
    rw [hL.w _ hdom]
    unfold Sr2LaySpec.mix
    refine Finset.sum_nonneg fun j _ => mul_nonneg (hL.lam_nonneg _ hdom j) ?_
    have := (sr2lnks_blk_rates hk hL j).2.2
    obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
    obtain ⟨-, -, -, H⟩ := sr2ln_blk_ok hr (hL.blk j)
    have := H.state.G_nonneg
    linarith
  have hw2 : (2 : ℝ) ^ w ≤ 32 * (N : ℝ) ^ wo := by
    have h1 : ((2 ^ w : ℕ) : ℝ) ≤ 32 * (srExpSizeExact N (S.w (sr2lnksXs N es)) : ℝ) := by
      exact_mod_cast hpre.ord.2
    have h2 := srExpSizeExact_le_rpow hN1 hwo0
    push_cast at h1
    simp only [hwodef]
    linarith
  have hPO := sr2lnkz_PO L n nc hcap η N es om t
  set POb := t * ∑ j : Fin L.nb, ks j * (sr2lnksFT L nc j + sr2lnksFS L nc j + sr2lnksUS L nc j)
    with hPOb
  have hA : ((sr2lnkdFrame L n nc hcap om η N es (numR := numR) π φ).nOut : ℝ) ≤
      4 * (2 : ℝ) ^ (POb : ℝ) := by
    rw [Real.rpow_natCast]
    have : (sr2lnkdFrame L n nc hcap om η N es (numR := numR) π φ).nOut ≤ 4 * 2 ^ POb := by
      rw [← hPO]; exact hnOut
    exact_mod_cast this
  show ((sr2lnkdFrame L n nc hcap om η N es (numR := numR) π φ).nOut : ℝ) *
      (2 : ℝ) ^ (((sr2lnkM L * t : ℕ) : ℝ) * incMixPrice (sr2itFactors (sr2lnkTy L n) ks)) *
      (2 : ℝ) ^ w ≤ _
  set P := ((sr2lnkM L * t : ℕ) : ℝ) * incMixPrice (sr2itFactors (sr2lnkTy L n) ks) with hPdef
  have hTbP : (POb : ℝ) + P = Tb := hbits
  have hpowP : 0 < (2 : ℝ) ^ P := by positivity
  have step1 : ((sr2lnkdFrame L n nc hcap om η N es (numR := numR) π φ).nOut : ℝ) * (2 : ℝ) ^ P ≤
      4 * (2 : ℝ) ^ Tb := by
    calc _ ≤ 4 * (2 : ℝ) ^ (POb : ℝ) * (2 : ℝ) ^ P := mul_le_mul_of_nonneg_right hA hpowP.le
      _ = 4 * (2 : ℝ) ^ Tb := by rw [mul_assoc, ← Real.rpow_add (by norm_num), hTbP]
  set Cst : ℝ := 2 * b * (1 + L.nb) * sr2lnkzCm L with hCstdef
  set r : ℝ := FD - wo - (sr2LSlack : ℝ) / 4 + e * sr2lnkzCm L with hrdef
  have step2 : (2 : ℝ) ^ Tb ≤ (2 : ℝ) ^ Cst * (2 : ℝ) ^ (sr2lnkzCm L * (1 + e)) * (N : ℝ) ^ r := by
    have h1 : Tb ≤ Cst + sr2lnkzCm L * (1 + e) + (Nat.log2 N : ℝ) * r := by
      linarith
    have hN2 : 2 ^ Nat.log2 N ≤ N := Nat.log2_self_le (by omega)
    calc (2 : ℝ) ^ Tb ≤ (2 : ℝ) ^ (Cst + sr2lnkzCm L * (1 + e) + (Nat.log2 N : ℝ) * r) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = (2 : ℝ) ^ Cst * (2 : ℝ) ^ (sr2lnkzCm L * (1 + e)) * (2 : ℝ) ^ ((Nat.log2 N : ℝ) * r) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sr2lnkz_two_rpow_le hN2 hZ0) (by positivity)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hfin : r + wo ≤ ((sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
      sr2lnkzKq L * η : ℚ) : ℝ) := by
    have hkq : sr2lnkzCm L / ((sr2lnksDel L : ℚ) : ℝ) ≤ (sr2lnkzKq L : ℝ) := Nat.le_ceil _
    have hη' : (0 : ℝ) ≤ ((η : ℚ) : ℝ) := by exact_mod_cast hη
    have : e * sr2lnkzCm L ≤ (sr2lnkzKq L : ℝ) * ((η : ℚ) : ℝ) := by
      have : e * sr2lnkzCm L = sr2lnkzCm L / ((sr2lnksDel L : ℚ) : ℝ) * ((η : ℚ) : ℝ) := by
        simp only [hedef]; ring
      rw [this]; exact mul_le_mul_of_nonneg_right hkq hη'
    have hcast : ((sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
        sr2lnkzKq L * η : ℚ) : ℝ) = FD + (sr2lnkzKq L : ℝ) * ((η : ℚ) : ℝ) := by
      simp only [hFDdef, sr2lnksXs]; push_cast; ring
    rw [hcast]; simp only [hrdef]; linarith
  unfold sr2lcPow sr2lnkzC
  rw [pow_zero, mul_one]
  calc ((sr2lnkdFrame L n nc hcap om η N es (numR := numR) π φ).nOut : ℝ) * (2 : ℝ) ^ P * (2 : ℝ) ^ w
      ≤ (4 * ((2 : ℝ) ^ Cst * (2 : ℝ) ^ (sr2lnkzCm L * (1 + e)) * (N : ℝ) ^ r)) *
          (32 * (N : ℝ) ^ wo) := by
        refine mul_le_mul (step1.trans (mul_le_mul_of_nonneg_left step2 (by norm_num))) hw2
          (by positivity) (by positivity)
    _ = 128 * (2 : ℝ) ^ Cst * (2 : ℝ) ^ (sr2lnkzCm L * (1 + e)) * (N : ℝ) ^ (r + wo) := by
        rw [Real.rpow_add hNpos r wo]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1)
          hfin) (by positivity)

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
# W16(d) nested kind: table sizes below the price (`ModSr2LayNestedKindPriceLegs`)

Prefix `sr2lnky`. For an admissible factor list (`sr2FactorOK`), each of the four tables of the
incidence product (legs `A, B, C` and the `U` table) has size at most `2^{M·price}` per block
(`sr2lnky_mix_legs`). In the sparse case `Valid` gives `price ≥ max(l+w, l+1, w+1)`; in the dense
case we use `pair_le_matrixCurve`. Hence `incSize ≤ 9 · 2^{M t price} · 2^w` for `t ≥ 1`
(`sr2lnky_incSize_le`), and the `isize` field follows from the price field (`sr2lnky_isize`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The four table sizes of one block. -/
def sr2lnkyLegA (d : ShareDims) : ℕ := d.AB * d.AC * d.ACU * d.ABU
def sr2lnkyLegB (d : ShareDims) : ℕ := d.BC * d.AB * d.ABU
def sr2lnkyLegC (d : ShareDims) : ℕ := d.BC * d.AC * d.ACU * d.CU
def sr2lnkyLegU (d : ShareDims) : ℕ := d.ACU * d.ABU * d.CU

/-- All four legs are at most `X`. -/
def sr2lnkyLegsLe (d : ShareDims) (X : ℝ) : Prop :=
  (sr2lnkyLegA d : ℝ) ≤ X ∧ (sr2lnkyLegB d : ℝ) ≤ X ∧ (sr2lnkyLegC d : ℝ) ≤ X ∧
    (sr2lnkyLegU d : ℝ) ≤ X

/-- Per-copy price of a factor. -/
noncomputable def sr2lnkyPrice1 : IncFactor → ℝ
  | .sparse a _ => (a.price : ℝ)
  | .dense l w c _ => matrixCurve l w c

theorem sr2lnky_price_eq (f : IncFactor) : f.price = (f.mult : ℝ) * sr2lnkyPrice1 f := by
  cases f <;> rfl

/-- `(2^e : ℕ) ≤ 2^x` once `e ≤ x`. -/
theorem sr2lnky_two_pow_le {e : ℕ} {x : ℝ} (h : (e : ℝ) ≤ x) :
    ((2 ^ e : ℕ) : ℝ) ≤ (2 : ℝ) ^ x := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem sr2lnky_floor_le (M : ℕ) {q : ℚ} (hq : 0 ≤ q) :
    ((⌊(M : ℚ) * q⌋₊ : ℕ) : ℝ) ≤ (M : ℝ) * (q : ℝ) := by
  have h := Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) hq)
  have : ((⌊(M : ℚ) * q⌋₊ : ℕ) : ℝ) ≤ (((M : ℚ) * q : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at this; exact this

/-- **One copy of an admissible factor**: all legs `≤ 2^{M·price₁}`, and `price₁ ≥ 0`. -/
theorem sr2lnky_copy_legs {f : IncFactor} (hf : sr2FactorOK f) (M : ℕ) :
    sr2lnkyLegsLe (f.dims1 M) ((2 : ℝ) ^ ((M : ℝ) * sr2lnkyPrice1 f)) ∧
      0 ≤ sr2lnkyPrice1 f := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  cases f with
  | sparse a k =>
    have hv := hf.1
    have hr := sr2ibRates_nonneg hv
    simp only [sr2ibRates, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hr
    obtain ⟨h1, h2, h3, h4, h5⟩ := hr
    obtain ⟨-, -, -, -, -, hp⟩ := hv
    have hp1 : a.l + a.w ≤ a.price := le_trans (le_max_left _ _) hp
    have hp2 : a.l + 1 ≤ a.price := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hp
    have hp3 : a.w + 1 ≤ a.price :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hp
    have e1 := sr2lnky_floor_le M h1; have e2 := sr2lnky_floor_le M h2
    have e3 := sr2lnky_floor_le M h3; have e4 := sr2lnky_floor_le M h4
    have e5 := sr2lnky_floor_le M h5
    have q1 : ((a.w - a.m : ℚ) : ℝ) + ((a.l - a.r : ℚ) : ℝ) + ((a.r - a.d : ℚ) : ℝ) +
        (a.m : ℝ) ≤ a.price := by
      have : a.w - a.m + (a.l - a.r) + (a.r - a.d) + a.m ≤ a.price := by linarith
      exact_mod_cast this
    have q2 : 1 + ((a.w - a.m : ℚ) : ℝ) + (a.m : ℝ) ≤ a.price := by
      have : 1 + (a.w - a.m) + a.m ≤ a.price := by linarith
      exact_mod_cast this
    have q3 : 1 + ((a.l - a.r : ℚ) : ℝ) + ((a.r - a.d : ℚ) : ℝ) + (a.d : ℝ) ≤ a.price := by
      have : 1 + (a.l - a.r) + (a.r - a.d) + a.d ≤ a.price := by linarith
      exact_mod_cast this
    have q4 : ((a.r - a.d : ℚ) : ℝ) + (a.m : ℝ) + (a.d : ℝ) ≤ a.price := by
      have : (a.r - a.d) + a.m + a.d ≤ a.price := by linarith
      exact_mod_cast this
    have hP0 : (0 : ℝ) ≤ a.price := by
      have : (0 : ℚ) ≤ a.price := by linarith
      exact_mod_cast this
    have m1 := mul_le_mul_of_nonneg_left q1 hM
    have m2 := mul_le_mul_of_nonneg_left q2 hM
    have m3 := mul_le_mul_of_nonneg_left q3 hM
    have m4 := mul_le_mul_of_nonneg_left q4 hM
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hP0⟩ <;>
      simp only [sr2lnkyLegA, sr2lnkyLegB, sr2lnkyLegC, sr2lnkyLegU, IncFactor.dims1,
        ShareDims.ofAxes, sr2lnkyPrice1, ← pow_add] <;>
      refine sr2lnky_two_pow_le ?_ <;> push_cast <;> linarith
  | dense l w c k =>
    obtain ⟨hl, hw, hc⟩ := hf
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    have hw' : (0 : ℝ) < w := by exact_mod_cast hw
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    have hpair := pair_le_matrixCurve (l : ℝ) (w : ℝ) (c : ℝ) hl' hw' hc'
    have el := sr2lnky_floor_le M hl.le; have ew := sr2lnky_floor_le M hw.le
    have ec := sr2lnky_floor_le M hc.le
    have hP0 : 0 ≤ matrixCurve (l : ℝ) (w : ℝ) (c : ℝ) := by linarith [hpair.1]
    have m1 := mul_le_mul_of_nonneg_left hpair.1 hM
    have m2 := mul_le_mul_of_nonneg_left hpair.2.1 hM
    have m3 := mul_le_mul_of_nonneg_left hpair.2.2 hM
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hP0⟩ <;>
      simp only [sr2lnkyLegA, sr2lnkyLegB, sr2lnkyLegC, sr2lnkyLegU, IncFactor.dims1,
        sr2lnkyPrice1, mul_one, ← pow_add]
    · refine sr2lnky_two_pow_le ?_; push_cast; linarith
    · refine sr2lnky_two_pow_le ?_; push_cast; linarith
    · refine sr2lnky_two_pow_le ?_; push_cast; linarith
    · simp only [Nat.cast_one]
      exact Real.one_le_rpow (by norm_num) (mul_nonneg hM hP0)

theorem sr2lnky_nat_mul_le {u v : ℕ} {x y : ℝ} (hu : (u : ℝ) ≤ x) (hv : (v : ℝ) ≤ y) :
    ((u * v : ℕ) : ℝ) ≤ x * y := by
  push_cast; exact mul_le_mul hu hv (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hu)

/-- Legs of products and powers. -/
theorem sr2lnky_legs_mul {d e : ShareDims} {X Y : ℝ} (hd : sr2lnkyLegsLe d X)
    (he : sr2lnkyLegsLe e Y) : sr2lnkyLegsLe (incDimsMul d e) (X * Y) := by
  obtain ⟨a1, a2, a3, a4⟩ := hd
  obtain ⟨b1, b2, b3, b4⟩ := he
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := sr2lnky_nat_mul_le a1 b1
    simp only [sr2lnkyLegA, incDimsMul] at this ⊢
    convert this using 2; ring
  · have := sr2lnky_nat_mul_le a2 b2
    simp only [sr2lnkyLegB, incDimsMul] at this ⊢
    convert this using 2; ring
  · have := sr2lnky_nat_mul_le a3 b3
    simp only [sr2lnkyLegC, incDimsMul] at this ⊢
    convert this using 2; ring
  · have := sr2lnky_nat_mul_le a4 b4
    simp only [sr2lnkyLegU, incDimsMul] at this ⊢
    convert this using 2; ring

theorem sr2lnky_nat_pow_le {u : ℕ} {x : ℝ} (hu : (u : ℝ) ≤ x) (k : ℕ) :
    ((u ^ k : ℕ) : ℝ) ≤ x ^ k := by
  push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hu k

theorem sr2lnky_legs_pow {d : ShareDims} {X : ℝ} (hd : sr2lnkyLegsLe d X) (k : ℕ) :
    sr2lnkyLegsLe (incDimsPow d k) (X ^ k) := by
  obtain ⟨a1, a2, a3, a4⟩ := hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := sr2lnky_nat_pow_le a1 k
    simp only [sr2lnkyLegA, incDimsPow] at this ⊢
    convert this using 2; ring
  · have := sr2lnky_nat_pow_le a2 k
    simp only [sr2lnkyLegB, incDimsPow] at this ⊢
    convert this using 2; ring
  · have := sr2lnky_nat_pow_le a3 k
    simp only [sr2lnkyLegC, incDimsPow] at this ⊢
    convert this using 2; ring
  · have := sr2lnky_nat_pow_le a4 k
    simp only [sr2lnkyLegU, incDimsPow] at this ⊢
    convert this using 2; ring

/-- **Mixed blocks**: all legs `≤ 2^{M·incMixPrice}`, and the price is `≥ 0`. -/
theorem sr2lnky_mix_legs (M : ℕ) : ∀ fs : List IncFactor, (∀ f ∈ fs, sr2FactorOK f) →
    sr2lnkyLegsLe (incMixDims fs M) ((2 : ℝ) ^ ((M : ℝ) * incMixPrice fs)) ∧
      0 ≤ incMixPrice fs
  | [], _ => by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, by simp [incMixPrice]⟩ <;>
      simp [incMixDims, incMixPrice, sr2lnkyLegA, sr2lnkyLegB, sr2lnkyLegC, sr2lnkyLegU]
  | f :: fs, h => by
    obtain ⟨ih, ih0⟩ := sr2lnky_mix_legs M fs fun g hg => h g (List.mem_cons_of_mem _ hg)
    obtain ⟨hc, hc0⟩ := sr2lnky_copy_legs (h f List.mem_cons_self) M
    have hp : incMixPrice (f :: fs) = f.price + incMixPrice fs := by
      simp [incMixPrice]
    have hcons : incMixDims (f :: fs) M =
        incDimsMul (incDimsPow (f.dims1 M) f.mult) (incMixDims fs M) := rfl
    have hfp : 0 ≤ f.price := by
      rw [sr2lnky_price_eq]; exact mul_nonneg (Nat.cast_nonneg _) hc0
    refine ⟨?_, by rw [hp]; linarith⟩
    rw [hcons, hp]
    have e : (2 : ℝ) ^ ((M : ℝ) * (f.price + incMixPrice fs)) =
        ((2 : ℝ) ^ ((M : ℝ) * sr2lnkyPrice1 f)) ^ f.mult *
          (2 : ℝ) ^ ((M : ℝ) * incMixPrice fs) := by
      rw [sr2lnky_price_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      ring_nf
    rw [e]
    exact sr2lnky_legs_mul (sr2lnky_legs_pow hc _) ih

/-- **Table sizes below the price**: `incSize ≤ 9 · 2^{M t price} · 2^w` for `t ≥ 1`. -/
theorem sr2lnky_incSize_le (fs : List IncFactor) (M : ℕ) (hok : ∀ f ∈ fs, sr2FactorOK f)
    {t : ℕ} (ht : 1 ≤ t) (w : ℕ) :
    (incSize (incMixDims fs M) t (2 * 2 ^ w) : ℝ) ≤
      9 * ((2 : ℝ) ^ (((M * t : ℕ) : ℝ) * incMixPrice fs) * (2 : ℝ) ^ w) := by
  obtain ⟨⟨hA, hB, hC, hU⟩, hp0⟩ := sr2lnky_mix_legs M fs hok
  set d := incMixDims fs M
  set X := (2 : ℝ) ^ ((M : ℝ) * incMixPrice fs) with hX
  have hX1 : 1 ≤ X := Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hp0)
  have hXt : X ^ t = (2 : ℝ) ^ (((M * t : ℕ) : ℝ) * incMixPrice fs) := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; ring_nf
  have hXX : X ≤ X ^ t := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ t := pow_le_pow_right₀ hX1 ht
  have hW : (1 : ℝ) ≤ 2 ^ w := one_le_pow₀ (by norm_num)
  have hA' : (sr2lnkyLegA d : ℝ) ^ t ≤ X ^ t := pow_le_pow_left₀ (Nat.cast_nonneg _) hA t
  have hB' : (sr2lnkyLegB d : ℝ) ^ t ≤ X ^ t := pow_le_pow_left₀ (Nat.cast_nonneg _) hB t
  have hC' : (sr2lnkyLegC d : ℝ) ^ t ≤ X ^ t := pow_le_pow_left₀ (Nat.cast_nonneg _) hC t
  have hU' : (sr2lnkyLegU d : ℝ) ≤ X ^ t := hU.trans hXX
  have h0 : (0 : ℝ) ≤ X ^ t := by positivity
  have hL : ((2 * (2 * 2 ^ w) - 1 : ℕ) : ℝ) ≤ 4 * 2 ^ w := by
    have : 2 * (2 * 2 ^ w) - 1 ≤ 4 * 2 ^ w := by omega
    exact_mod_cast this
  have key : (incSize d t (2 * 2 ^ w) : ℝ) = (sr2lnkyLegU d : ℝ) +
      (sr2lnkyLegA d : ℝ) ^ t * (2 * 2 ^ w) + (sr2lnkyLegB d : ℝ) ^ t * (2 * 2 ^ w) +
      (sr2lnkyLegC d : ℝ) ^ t * ((2 * (2 * 2 ^ w) - 1 : ℕ) : ℝ) := by
    unfold incSize sr2lnkyLegA sr2lnkyLegB sr2lnkyLegC sr2lnkyLegU
    push_cast; ring
  rw [key, ← hXt]
  have hA2 := mul_le_mul_of_nonneg_right hA' (by positivity : (0 : ℝ) ≤ 2 * 2 ^ w)
  have hB2 := mul_le_mul_of_nonneg_right hB' (by positivity : (0 : ℝ) ≤ 2 * 2 ^ w)
  have hC2 := mul_le_mul hC' hL (Nat.cast_nonneg _) h0
  have hUW : (sr2lnkyLegU d : ℝ) ≤ X ^ t * 2 ^ w := hU'.trans (le_mul_of_one_le_right h0 hW)
  nlinarith

/-- **The `isize` field from the price field**, for any frame on an admissible menu entry with
`t ≥ 1`: `nOut · incSize ≤ 9 · P` whenever `nOut · 2^{M t price} · 2^w ≤ P`. -/
theorem sr2lnky_isize {numR numJ nP : ℕ} (F : Sr2lcFrame numR numJ nP)
    (hok : ∀ f ∈ F.ent.1, sr2FactorOK f) (ht : 1 ≤ F.t) (w : ℕ) {P : ℝ}
    (hP : (F.nOut : ℝ) * (2 : ℝ) ^ (((F.ent.2 * F.t : ℕ) : ℝ) * incMixPrice F.ent.1) *
      (2 : ℝ) ^ w ≤ P) :
    (F.nOut : ℝ) * (incSize F.dims F.t (2 * 2 ^ w) : ℝ) ≤ 9 * P := by
  have h := sr2lnky_incSize_le F.ent.1 F.ent.2 hok ht w
  have h0 : (0 : ℝ) ≤ F.nOut := Nat.cast_nonneg _
  calc (F.nOut : ℝ) * (incSize F.dims F.t (2 * 2 ^ w) : ℝ)
      ≤ F.nOut * (9 * ((2 : ℝ) ^ (((F.ent.2 * F.t : ℕ) : ℝ) * incMixPrice F.ent.1) *
          (2 : ℝ) ^ w)) := mul_le_mul_of_nonneg_left h h0
    _ = 9 * ((F.nOut : ℝ) * (2 : ℝ) ^ (((F.ent.2 * F.t : ℕ) : ℝ) * incMixPrice F.ent.1) *
          (2 : ℝ) ^ w) := by ring
    _ ≤ 9 * P := by linarith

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
# W16(d) nested kind: the content multiplier `nc` (`ModSr2LayNestedKindDimsNc`)

Prefix `sr2lnkn`.
`sr2lnkn_nc_large`: for every `ϑ > 0` there is `N1` with
`n ≤ (1 + ϑ) nc` for **every** `nc ≥ N1`. So the price (`ModSr2LayNestedKindPriceBd`, which needs
`n ≤ (1 + sr2lnkzTheta L) nc`) and any other "`nc` large" requirement (estimator block-scale error)
can be met at once.
-/

namespace APSPResearch.Modular.SharedRows

open Finset




/-- `2m + 1 ≤ 2^m` for `m ≥ 3`. -/
theorem sr2lnkn_lin_le_pow : ∀ m, 3 ≤ m → 2 * m + 1 ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

/-- Exponential beats linear: `B (ℓ + 1) ≤ 2^ℓ` for all large `ℓ`. -/
theorem sr2lnkn_exp_beats (B : ℕ) : ∃ L0, ∀ ℓ, L0 ≤ ℓ → B * (ℓ + 1) ≤ 2 ^ ℓ := by
  set m := B + 3
  have hBm : B < 2 ^ m := (Nat.lt_two_pow_self).trans_le' (by omega)
  have hBm' : B ≤ 2 ^ m := hBm.le
  refine ⟨2 * m, fun ℓ hℓ => ?_⟩
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    have h1 : 2 * m + 1 ≤ 2 ^ m := sr2lnkn_lin_le_pow m (by omega)
    calc B * (2 * m + 1) ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul hBm' h1
      _ = 2 ^ (2 * m) := by rw [← pow_add]; ring_nf
  | succ ℓ hℓ ih =>
    have h2 : 2 ^ m ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]
    nlinarith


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
# W16(d) nested kind: the dims bundle (`ModSr2LayNestedKindDims2`)

Prefix `sr2lnkw`.
* slack multiplier `kη = sr2lnkwKeta L = sr2lnkzKq L + sr2lnkwKk L + sr2lnkwKg (sr2lnkwPr L) + 9 + sr2lnkwKr L` (`Kr = ⌈Σ|R_j|/δ⌉ + 3`, for `sr2lnkr_zb`);
* `N ≥ N0 = 2^{K·b(nc)}`;
* constants `C0 = sr2lnkwC0 L nc η CT`, `K0 = sr2lnkwK0 L nc η KT`,
given `0 < nc`, `sr2lnkpN L nc ≤ (1 + ϑ) nc` (`sr2lnkn_nc_large`), `Sr2StepSetup`,
`Sr2StepFBound`, and the tuple count `Sr2lnkwTupCnt` (the `work` field's only open input).

`sr2lnkw_dims_inst` is the per-instance statement; `sr2lnkw_dimsAt` the `∀ η` form used by
`Sr2lnkxHyp`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The row-word part of the slack multiplier: `⌈Σ_j |R_j| / δ⌉ + 3` (the row words of the
nested estimator and the donor mass, `sr2lnkr_zb`). -/
noncomputable def sr2lnkwKr (L : Sr2LaySpec) : ℕ :=
  ⌈(∑ j, |(((L.blk j).s.R : ℚ) : ℝ)|) / ((sr2lnksDel L : ℚ) : ℝ)⌉₊ + 3

/-- **The slack multiplier** of the nested dims bundle. -/
noncomputable def sr2lnkwKeta (L : Sr2LaySpec) : ℕ :=
  sr2lnkzKq L + sr2lnkwKk L + sr2lnkwKg (sr2lnkwPr L) + 9 + sr2lnkwKr L

/-- The bundle constant `C0`. -/
noncomputable def sr2lnkwC0 (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (CT : ℝ) : ℝ :=
  9 * sr2lnkzC L nc η + CT + 39 + 6 * sr2lnkwCg (sr2lnkwPr L) nc η +
    192 * (1 + sr2lnkwCk L nc η) + sr2lnkwCk L nc η

/-- The bundle exponent `K0`. -/
noncomputable def sr2lnkwK0 (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (KT : ℕ) : ℕ :=
  sr2lnkwK L nc η + sr2lnkvKt L η + sr2lnkvKs L nc η + KT + 1

theorem sr2lnkw_pow_smul {c C : ℝ} {K N : ℕ} {r : ℚ} :
    c * sr2lcPow C K N r = sr2lcPow (c * C) K N r := by
  unfold sr2lcPow; ring

section Bundle

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  {nc : ℕ}

def Sr2lnkwTupCnt (nc : ℕ) (om : Sr2lnkxOm L nc)
    (lab : Sr2lnkxLabMap L nc (sr2lnkp_caps hk hL nc) om) (est : Sr2lnkxEstMap) : Prop :=
  ∀ η : ℚ, 0 < η → ∃ (CT : ℝ) (KT : ℕ), 0 ≤ CT ∧
    ∀ (lim : Light.Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
      2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N →
      Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
      ∀ φ, ((((sr2lnkFamOf hk hL nc om lab est (sr2lnkhT S) η N es inst π
          (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0).length : ℕ) : ℝ) ≤
        sr2lcPow CT KT N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
          sr2lnkwKeta L * η)

/-- **The dims bundle on one instance.** -/
theorem sr2lnkw_dims_inst (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hnc : 0 < nc) (hx : (sr2lnkpN L nc : ℝ) ≤ (1 + sr2lnkzTheta L) * nc)
    (om : Sr2lnkxOm L nc) (lab : Sr2lnkxLabMap L nc (sr2lnkp_caps hk hL nc) om)
    (est : Sr2lnkxEstMap) {η : ℚ} (hη : 0 < η) {N : ℕ}
    (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ} {numR numI numJ w nP : ℕ}
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} {csr : SrListCsr inst μ}
    {lim : Light.Limits} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE) {CT : ℝ} {KT : ℕ}
    (hCT : 0 ≤ CT)
    (hT : ∀ φ, ((((sr2lnkFamOf hk hL nc om lab est (sr2lnkhT S) η N es inst π
        (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0).length : ℕ) : ℝ) ≤
      sr2lcPow CT KT N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
        sr2lnkwKeta L * η)) :
    Sr2lnkxDimsAt S L (sr2lnkMenu L (sr2lnkpN L nc)) N es (sr2lnkwKeta L * η)
      (sr2lnkwC0 L nc η CT) (sr2lnkwK0 L nc η KT) inst π (Sr2lcRd.ofCsr csr)
      (sr2lnkFamOf hk hL nc om lab est (sr2lnkhT S) η N es inst π (Sr2lcRd.ofCsr csr)) := by
  have hn : nc ≤ sr2lnkpN L nc := Nat.le_add_right _ _
  have hη0 : 0 ≤ η := hη.le
  have hdom := hpre.dom
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have hLr := sr2lnkq_Lr hk hL nc hη0 hN
  have hCz : 0 ≤ sr2lnkzC L nc η := by unfold sr2lnkzC; positivity
  have hCk := sr2lnkwCk_nonneg L nc η
  have hCg := sr2lnkwCg_nonneg (sr2lnkwPr L) nc η
  have hC0 : sr2lnkwC0 L nc η CT = 9 * sr2lnkzC L nc η + CT + 39 +
      6 * sr2lnkwCg (sr2lnkwPr L) nc η + 192 * (1 + sr2lnkwCk L nc η) + sr2lnkwCk L nc η := rfl
  have hK0 : sr2lnkwK0 L nc η KT = sr2lnkwK L nc η + sr2lnkvKt L η + sr2lnkvKs L nc η + KT + 1 :=
    rfl
  have hKr0 : (0 : ℚ) ≤ sr2lnkwKr L := Nat.cast_nonneg _
  have hkη : (sr2lnkwKeta L : ℚ) = sr2lnkzKq L + sr2lnkwKk L + sr2lnkwKg (sr2lnkwPr L) + 9 +
      sr2lnkwKr L := by
    unfold sr2lnkwKeta; push_cast; ring
  have hKq : (sr2lnkzKq L : ℚ) * η ≤ (sr2lnkwKeta L : ℚ) * η := by
    apply mul_le_mul_of_nonneg_right _ hη0
    rw [hkη]; have : (0 : ℚ) ≤ sr2lnkwKk L := Nat.cast_nonneg _
    have : (0 : ℚ) ≤ sr2lnkwKg (sr2lnkwPr L) := Nat.cast_nonneg _; linarith
  -- the price on every frame
  have hprice := fun φ => sr2lnkz_price hk hL (sr2lnkp_caps hk hL nc) hn hnc hx hη0 hN om hpre φ
  have hok : ∀ f ∈ (sr2lnksEnt L (sr2lnkpN L nc) nc η N es).1, sr2FactorOK f :=
    sr2lnkMenu_ok hL _ _ (sr2lnks_ent_mem hL hnc hdom hLr)
  have ht1 : 1 ≤ sr2lnksT L nc η N es := (sr2lnkv_T_ge hk hL nc hnc hη0 hdom hN).1
  have hisize := fun φ => sr2lnky_isize
    (sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es (numR := numR) π φ)
    hok ht1 w (hprice φ)
  have hrF : sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
      sr2lnkzKq L * η ≤ sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
      sr2lnkwKeta L * η := by linarith
  have hmono := fun {C : ℝ} {K : ℕ} {r r' : ℚ} (hC : 0 ≤ C) (hCC : C ≤ sr2lnkwC0 L nc η CT)
      (hK : K ≤ sr2lnkwK0 L nc η KT) (hr : r ≤ r') =>
    sr2lnkq_pow_mono (N := N) hC hCC hK hN1 hr
  have htl := sr2lnkv_tlog hk hL nc hnc hη0 hdom
  have hM := sr2lnkM_pos L
  -- the state invariant
  obtain ⟨parent, tt, htt, hinv⟩ := hset _ hdom
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  obtain ⟨-, -, -, hG0, hGw, hdk, hkp, -, hw13, hA34, hB34, hRG, -, -, -⟩ := hinv
  refine ⟨fun φ => ?_, fun φ => ?_, fun φ => ?_, fun φ => ?_, ?_, fun φ => ?_, fun φ D => ?_,
    fun φ => ?_, ?_⟩
  · -- frame
    exact sr2lnkq_frame_ok hk hL (sr2lnkp_caps hk hL nc) hn hnc hη0 hN om hpre φ
  · -- price
    exact (hprice φ).trans (hmono hCz (by rw [hC0]; linarith) (Nat.zero_le _) hrF)
  · -- tlog
    show sr2lnkM L * sr2lnksT L nc η N es ≤ _
    exact htl.trans (Nat.mul_le_mul_right _ (by rw [hK0]; omega))
  · -- tsz
    show sr2lnksT L nc η N es ≤ _ ∧ numR * numJ ≤ 2 ^ (sr2lnkM L * sr2lnksT L nc η N es * _)
    refine ⟨?_, ?_⟩
    · have : sr2lnksT L nc η N es ≤ sr2lnkM L * sr2lnksT L nc η N es :=
        Nat.le_mul_of_pos_left _ hM
      exact this.trans (htl.trans (Nat.mul_le_mul_right _ (by rw [hK0]; omega)))
    · refine (sr2lnkv_tsz hk hL hset hF nc hnc hη0 hN hdom hpre.size).trans ?_
      exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by rw [hK0]; omega))
  · -- hist
    obtain ⟨a, b, c, d⟩ := sr2lnkh_hist hset hF hη hN1 hdom hpre.size hpre.ord
      (kη := sr2lnkwKeta L) (by unfold sr2lnkwKeta; omega)
      (sr2lnkh_si_lt S η N es numR numI numJ)
    exact ⟨a, b, c, d.trans (hmono (by norm_num) (by rw [hC0]; linarith) (Nat.zero_le _) le_rfl)⟩
  · -- isize
    refine (hisize φ).trans ?_
    rw [sr2lnkw_pow_smul]
    exact hmono (by positivity) (by rw [hC0]; linarith) (Nat.zero_le _) hrF
  · -- keycls
    have h1 := sr2lnkw_keycls L (sr2lnkp_caps hk hL nc) η N es om π φ D
    have h2 := sr2lnkw_nTag_bound hk hL (sr2lnkp_caps hk hL nc) hnc hη0 hN om hdom
    refine ((Nat.cast_le.mpr h1).trans h2).trans
      (hmono hCk (by rw [hC0]; linarith) (Nat.zero_le _) ?_)
    have : (sr2lnkwKk L : ℚ) * η ≤ (sr2lnkwKeta L : ℚ) * η := by
      apply mul_le_mul_of_nonneg_right _ hη0
      rw [hkη]; have : (0 : ℚ) ≤ sr2lnkzKq L := Nat.cast_nonneg _
      have : (0 : ℚ) ≤ sr2lnkwKg (sr2lnkwPr L) := Nat.cast_nonneg _; linarith
    linarith
  · -- work
    set Fr := sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es (numR := numR)
      π φ with hFr
    have hpos := (sr2lnkq_frame_ok hk hL (sr2lnkp_caps hk hL nc) hn hnc hη0 hN om hpre φ).pos
    have hinc : 1 ≤ incSize Fr.dims Fr.t (2 * 2 ^ w) := by
      have h0 := Nat.mul_pos (Nat.mul_pos hpos.2.2.2.1 hpos.2.2.2.2.1) hpos.2.2.2.2.2
      unfold incSize
      exact h0.trans_le (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _)
        (Nat.le_add_right _ _)))
    have hOut : (Fr.nOut : ℝ) ≤ sr2lcPow (9 * sr2lnkzC L nc η) 0 N
        (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
          sr2lnkwKeta L * η) := by
      have h9 := hisize φ
      rw [sr2lnkw_pow_smul] at h9
      have hinc' : (1 : ℝ) ≤ (incSize Fr.dims Fr.t (2 * 2 ^ w) : ℝ) := by exact_mod_cast hinc
      have hn0 : (0 : ℝ) ≤ Fr.nOut := Nat.cast_nonneg _
      calc (Fr.nOut : ℝ) ≤ (Fr.nOut : ℝ) * (incSize Fr.dims Fr.t (2 * 2 ^ w) : ℝ) := by nlinarith
        _ ≤ _ := h9
        _ ≤ _ := sr2lnkq_pow_mono (by positivity) le_rfl le_rfl hN1 hrF
    have h2 := sr2lnkw_nTag_bound hk hL (sr2lnkp_caps hk hL nc) hnc hη0 hN om hdom
    rw [sr2lcPow, pow_zero, mul_one] at h2
    have hPA := sr2lnkw_PA_bound hk hL (sr2lnkp_caps hk hL nc) hnc hη0 hN om hdom
    have hnPA := sr2lnks_nP_lt hk hL (sr2lnkp_caps hk hL nc) hnc hη0 hpre.dom hLr om
      hpre.pool.2.2.2.2.2.1
    have hCp := sr2lnkwCg_nonneg (sr2lnkwPr L) nc η
    have hPm : ((max nP ((sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).PA
        (sr2lnksT L nc η N es)) : ℕ) : ℝ) ≤ (1 + sr2lnkwCg (sr2lnkwPr L) nc η) *
        (N : ℝ) ^ ((((S.st (es.map (srExchRate N))).B - S.w (es.map (srExchRate N)) +
          (sr2LSlack / 4 + sr2lnkwKg (sr2lnkwPr L) * η) : ℚ)) : ℝ) := by
      rw [max_eq_right hnPA.le]
      refine hPA.trans ?_
      rw [sr2lcPow, pow_zero, mul_one]
      have e : ((((S.st (es.map (srExchRate N))).B - S.w (es.map (srExchRate N)) +
          sr2LSlack / 4 + sr2lnkwKg (sr2lnkwPr L) * η : ℚ)) : ℝ) =
          ((((S.st (es.map (srExchRate N))).B - S.w (es.map (srExchRate N)) +
          (sr2LSlack / 4 + sr2lnkwKg (sr2lnkwPr L) * η) : ℚ)) : ℝ) := by
        congr 1; ring
      rw [e]
      have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) N) ((((S.st (es.map (srExchRate N))).B -
        S.w (es.map (srExchRate N)) + (sr2LSlack / 4 + sr2lnkwKg (sr2lnkwPr L) * η) : ℚ)) : ℝ)
      nlinarith
    have hKk0 : (0 : ℚ) ≤ sr2lnkwKk L := Nat.cast_nonneg _
    have hKq0 : (0 : ℚ) ≤ sr2lnkzKq L := Nat.cast_nonneg _
    have hKp0 : (0 : ℚ) ≤ sr2lnkwKg (sr2lnkwPr L) := Nat.cast_nonneg _
    have hq4 : (0 : ℚ) ≤ sr2lnkwKr L * η := mul_nonneg hKr0 hη0
    have hkη' : (sr2lnkwKeta L : ℚ) * η = sr2lnkzKq L * η + sr2lnkwKk L * η +
        sr2lnkwKg (sr2lnkwPr L) * η + 9 * η + sr2lnkwKr L * η := by rw [hkη]; ring
    have hq1 : (0 : ℚ) ≤ sr2lnkzKq L * η := mul_nonneg hKq0 hη0
    have hq2 : (0 : ℚ) ≤ sr2lnkwKk L * η := mul_nonneg hKk0 hη0
    have hq3 : (0 : ℚ) ≤ sr2lnkwKg (sr2lnkwPr L) * η := mul_nonneg hKp0 hη0
    have hFd : sr2fsF (S.st (es.map (srExchRate N))) = (S.st (es.map (srExchRate N))).R +
        (S.st (es.map (srExchRate N))).A + (S.st (es.map (srExchRate N))).B := rfl
    have hW := sr2lnkw_work_gen (R := (S.st (es.map (srExchRate N))).R)
      (A := (S.st (es.map (srExchRate N))).A) (B := (S.st (es.map (srExchRate N))).B)
      (G := (S.st (es.map (srExchRate N))).G) (wo := S.w (es.map (srExchRate N)))
      (k0 := L.k (es.map (srExchRate N)) + sr2LSlack / 4) (e := sr2lnkwKk L * η)
      (d := S.d (es.map (srExchRate N))) (η := η)
      inst csr (fun j => Fin.castLE (le_max_left _ _) (π j)) Fr
      _ hN1 hpre.size.1 hpre.size.2.2.1 hpre.size.2.2.2.1 hpre.size.2.2.2.2
      hPm (by linarith) (by positivity) hpre.ord.2
      (sr2lnkw_keycls L (sr2lnkp_caps hk hL nc) η N es om π φ)
      h2 hCk (hT φ) hCT hOut (by positivity) hη0 hq2 hG0
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
      (by rw [hFd, hkη']; linarith) (by rw [hFd, hkη']; linarith)
    refine hW.trans (hmono (by positivity) (by rw [hC0]; linarith) ?_ le_rfl)
    rw [hK0]; omega
  · -- sz
    obtain ⟨a, b, c, d⟩ := sr2lnkw_sz hk hL (sr2lnkp_caps hk hL nc) hnc hη0 hN om hpre
    have hKK : ∀ x, x ≤ N ^ sr2lnkwK L nc η → x ≤ N ^ sr2lnkwK0 L nc η KT := fun x hx =>
      hx.trans (Nat.pow_le_pow_right hN1 (by rw [hK0]; omega))
    exact ⟨hKK _ a, hKK _ b, fun φ => ⟨hKK _ (c φ).1, hKK _ (c φ).2.1, (c φ).2.2⟩, hKK _ d⟩

/-- **The dims bundle** (`∀ η`, the form of `Sr2lnkxHyp`'s first component). -/
theorem sr2lnkw_dimsAt (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hnc : 0 < nc) (hx : (sr2lnkpN L nc : ℝ) ≤ (1 + sr2lnkzTheta L) * nc)
    (om : Sr2lnkxOm L nc) (lab : Sr2lnkxLabMap L nc (sr2lnkp_caps hk hL nc) om)
    (est : Sr2lnkxEstMap) (HT : Sr2lnkwTupCnt hk hL nc om lab est) :
    ∀ η : ℚ, 0 < η → ∃ (N0 : ℕ) (C0 : ℝ) (K0 : ℕ), 1 ≤ N0 ∧ 0 ≤ C0 ∧
      ∀ (lim : Light.Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
        N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
        Sr2lnkxDimsAt S L (sr2lnkMenu L (sr2lnkpN L nc)) N es (sr2lnkwKeta L * η) C0 K0 inst π
          (Sr2lcRd.ofCsr csr)
          (sr2lnkFamOf hk hL nc om lab est (sr2lnkhT S) η N es inst π (Sr2lcRd.ofCsr csr)) := by
  intro η hη
  obtain ⟨CT, KT, hCT, hT⟩ := HT η hη
  refine ⟨2 ^ (sr2lnkK L * sr2lnkBp L nc), sr2lnkwC0 L nc η CT, sr2lnkwK0 L nc η KT,
    Nat.one_le_two_pow, ?_, fun lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre =>
      sr2lnkw_dims_inst hk hL hset hF hnc hx om lab est hη hN hpre hCT
        (hT lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre)⟩
  have hCz : 0 ≤ sr2lnkzC L nc η := by unfold sr2lnkzC; positivity
  have hCk := sr2lnkwCk_nonneg L nc η
  have hCg := sr2lnkwCg_nonneg (sr2lnkwPr L) nc η
  unfold sr2lnkwC0; positivity

end Bundle

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2lnkr`.

* `sr2lnkr_zb` (**estimator math: om existence and the normalizer bound**): there are `nc` and
  `om` with `0 < nc`, `sr2lnkpN L nc ≤ (1 + ϑ) nc`, `u ≥ 0` on every alternative, and per
  `0 < η ≤ ηmax` the bound `(nA + 1/D) Z_{pK+α} ≤ N^{F − gain + σ/4 + kη η}` of every
  moment's test
  (`Z` = the cell-factorized mean of `sr2lnkesTst` at the empty prefix).
  What the RAM computes (all `L`/`nc`/`om`-dependent tables are program constants):
  - `dims`: `nd = sr2lnkdNd`, `rad = sr2lnkdRadOf` (a product of factorials), `nPv`, `si`
    (`sr2lnkhT S`).
  - `pe`: `(sr2lnkiEst …).pe nd rad pre` = `min ⌊D Σ_i (Σ_terms wt Π_cells cm)/Z_i⌋ (D nA + 1)`.
    Every number is a dyadic rational or a small integer: weights `sr2lnkesWt` (powers of two
    `sr2lnkesPw`, `2^{qB}`, `2^{Pc}`, `numR / PV + 1`, donor masses), and dyadic cell factors
    `2^{−⌊u_g (σ + o)⌋}` (`sr2lnkprDy`), so numerators and denominators have `poly(N)` size.
    A cell reads 4 digits (`sr2lnkecIx`), so its mean is a sum of at most `rad^4` terms,
    each decoding two Lehmer permutations (`sr2lnkdPerm`) of constant size.
  - `wFrame`, `wEdges`, `wTups`: the frame `sr2lnkdFrame` and the labelling `sr2lnktLab`.
-/

namespace APSPResearch.Modular.SharedRows

open Light


set_option linter.unusedVariables false in
def sr2lnkr_zb.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (_ :
    ∃ (nc : ℕ) (om : Sr2lnkxOm L nc), Sr2lnkxOmOK L nc om ∧ 0 < nc ∧
      (sr2lnkpN L nc : ℝ) ≤ (1 + sr2lnkzTheta L) * nc ∧
      (∀ p < L.np, ∀ α < L.na p, ∀ j, 0 ≤ (L.alt j p α).u) ∧
      ∀ η : ℚ, 0 < η → η ≤ sr2lnkEmax L → ∃ (N0 : ℕ) (C0 : ℝ) (K0 : ℕ), 1 ≤ N0 ∧ 0 ≤ C0 ∧
        ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
          (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
          (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
          N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
          ∀ p < L.np, ∀ α < L.na p,
            ((((sr2lnkiEst hk hL nc S om η N es inst π (Sr2lcRd.ofCsr csr)).nA : ℚ) +
                1 / (sr2lnkiEst hk hL nc S om η N es inst π (Sr2lcRd.ofCsr csr)).D) *
              (sr2lnkiEst hk hL nc S om η N es inst π (Sr2lcRd.ofCsr csr)).Z
                (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es)
                (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es)
                (p * sr2lnkesK L + α) : ℚ) ≤
              sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) -
                L.gain p α (es.map (srExchRate N)) + sr2LSlack / 4 + sr2lnkwKeta L * η)) :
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
# Shared-rows 2.8532298: dense visible kind RAM, linear-form specs of the param block
(`ModSr2LayVisKindDenseRamPar`)

Prefix `sr2lvkdpb`. The rates of the dense visible family (`sr2lvkdGeoOf`: `mF, fF, mO, fO, nK`)
as linear forms `Sr2lvkdrLS` in `λ` (ModSr2LayVisKindDenseRamLin), with the bridge lemmas
`spec.val = family quantity` when the table `lf` holds `λ_j = num_j / den_j`.

Param block offsets used here: `3 = nK`, `16 + 6j + r` for `r = 0..3` (`mF, fF, mO, fO` of
block `j`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The table sum against an exact `λ`. -/
theorem sr2lvkdpb_qsum {nb : ℕ} (lf : ℕ → ℤ × ℤ) (lam : Fin nb → ℚ)
    (hlf : ∀ j : Fin nb, lam j = (lf j).1 / (lf j).2) (c : Fin nb → ℚ) :
    sr2lvkdrQSum lf 0 (List.ofFn c) = ∑ j, c j * lam j := by
  rw [sr2lvkdrQSum_ofFn]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hlf j, zero_add]; ring

/-- The indicator coefficient list `a · e_j`. -/
def sr2lvkdpbInd (nb : ℕ) (j : Fin nb) (a : ℚ) : Fin nb → ℚ := fun i => if i = j then a else 0

theorem sr2lvkdpb_ind_sum {nb : ℕ} (j : Fin nb) (a : ℚ) (lam : Fin nb → ℚ) :
    ∑ i, sr2lvkdpbInd nb j a i * lam i = a * lam j := by
  simp [sr2lvkdpbInd]

/-- The coefficient of section `r` (`0 = mF, 1 = fF, 2 = mO, 3 = fO`) of block `j`. -/
def sr2lvkdpbCoef (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (j : Fin L.nb) : ℕ → ℚ
  | 0 => (W j).m
  | 1 => (W j).f
  | 2 => (L.blk j).s.R - (W j).m
  | _ => (W j).o

/-- Offset of section `r` of block `j` in the param block. -/
def sr2lvkdpbOff (j r : ℕ) : ℕ := 16 + 6 * j + r

/-- The section width spec: `⌊λ_j · coef · n⌋₊` at `16 + 6j + r`. -/
def sr2lvkdpbGeoS (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (j : Fin L.nb) (r : ℕ) :
    Sr2lvkdrLS :=
  ⟨List.ofFn (sr2lvkdpbInd L.nb j (sr2lvkdpbCoef L W j r)), 1, 0, false, sr2lvkdpbOff j r⟩

/-- The tag-bit spec: `⌊k · n⌋₊` at `3`. -/
def sr2lvkdpbKS (L : Sr2LaySpec) : Sr2lvkdrLS :=
  ⟨List.ofFn fun j => sr2stBlockK (L.blk j), 1, 0, false, 3⟩

/-- The table holds `λ` of the instance. -/
def Sr2lvkdpbLf (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (lf : ℕ → ℤ × ℤ) : Prop :=
  ∀ j : Fin L.nb, 0 < (lf j).2 ∧ L.lam (sr2lvkdXs N es) j = (lf j).1 / (lf j).2

theorem sr2lvkdpb_val_form (s : Sr2lvkdrLS) {nb : ℕ} (c : Fin nb → ℚ) (hc : s.c = List.ofFn c)
    (hp : 0 ≤ s.p) (hq : 0 ≤ s.q) (lf : ℕ → ℤ × ℤ) (lam : Fin nb → ℚ)
    (hlf : ∀ j : Fin nb, 0 < (lf j).2 ∧ lam j = (lf j).1 / (lf j).2) (n : ℕ) :
    s.val lf n = if s.ceil then ⌈(∑ j, c j * lam j) * (s.p * n + s.q)⌉₊
      else ⌊(∑ j, c j * lam j) * (s.p * n + s.q)⌋₊ := by
  rw [s.val_eq hp hq lf (fun r hr => by
    rw [hc, List.length_ofFn] at hr; exact (hlf ⟨r, hr⟩).1) n, hc,
    sr2lvkdpb_qsum lf lam (fun j => (hlf j).2) c]

/-- **The section widths** from their specs. -/
theorem sr2lvkdpb_geo_val (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (N : ℕ) (es : List ℕ)
    (lf : ℕ → ℤ × ℤ) (hlf : Sr2lvkdpbLf L N es lf) (j : Fin L.nb) :
    (sr2lvkdpbGeoS L W j 0).val lf (Nat.log2 N) = (sr2lvkdGeoOf L W N es).mF j ∧
    (sr2lvkdpbGeoS L W j 1).val lf (Nat.log2 N) = (sr2lvkdGeoOf L W N es).fF j ∧
    (sr2lvkdpbGeoS L W j 2).val lf (Nat.log2 N) = (sr2lvkdGeoOf L W N es).mO j ∧
    (sr2lvkdpbGeoS L W j 3).val lf (Nat.log2 N) = (sr2lvkdGeoOf L W N es).fO j := by
  have key : ∀ r, (sr2lvkdpbGeoS L W j r).val lf (Nat.log2 N) =
      ⌊L.lam (sr2lvkdXs N es) j * sr2lvkdpbCoef L W j r * (Nat.log2 N : ℚ)⌋₊ := by
    intro r
    rw [sr2lvkdpb_val_form _ _ rfl (by simp [sr2lvkdpbGeoS]) (by simp [sr2lvkdpbGeoS]) lf
      (L.lam (sr2lvkdXs N es)) hlf, sr2lvkdpb_ind_sum]
    simp only [sr2lvkdpbGeoS, Bool.false_eq_true, ite_false, one_mul, add_zero]
    congr 1; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [key] <;> rfl

/-- **The tag bits** from their spec. -/
theorem sr2lvkdpb_nK_val (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (N : ℕ) (es : List ℕ)
    (lf : ℕ → ℤ × ℤ) (hlf : Sr2lvkdpbLf L N es lf) :
    (sr2lvkdpbKS L).val lf (Nat.log2 N) = (sr2lvkdGeoOf L W N es).nK := by
  rw [sr2lvkdpb_val_form _ _ rfl (by simp [sr2lvkdpbKS]) (by simp [sr2lvkdpbKS]) lf
    (L.lam (sr2lvkdXs N es)) hlf]
  simp only [sr2lvkdpbKS, Bool.false_eq_true, ite_false, one_mul, add_zero, sr2lvkdGeoOf,
    Sr2LaySpec.k, Sr2LaySpec.mix]
  congr 1
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ## Copies, weights and tile indices -/

/-- Offsets after the per-block sections: `Ns_j` at `16 + 6nb + j`, the two weight exponents at
`16 + 7nb`, `17 + 7nb`, the tile indices (uncapped) at `18 + 7nb … 20 + 7nb`. -/
def sr2lvkdpbOffX (nb i : ℕ) : ℕ := 16 + 6 * nb + i

/-- The copies spec: `⌈λ_j/M · (n (1 + η/σ) + (2nb+4)/σ)⌉₊`. -/
def sr2lvkdpbNsS (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (j : Fin L.nb) :
    Sr2lvkdrLS :=
  ⟨List.ofFn (sr2lvkdpbInd L.nb j (1 / (sr2lvkdM L W : ℚ))), 1 + η / sr2LSlack,
    (2 * L.nb + 4) / sr2LSlack, true, sr2lvkdpbOffX L.nb j⟩

theorem sr2lvkdpb_natCeil_cast (x : ℚ) : ⌈(x : ℝ)⌉₊ = ⌈x⌉₊ := by
  rw [← Int.ceil_toNat, ← Int.ceil_toNat, Rat.ceil_cast]

/-- **The copies** from their spec. -/
theorem sr2lvkdpb_Ns_val (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η)
    (N : ℕ) (es : List ℕ) (lf : ℕ → ℤ × ℤ) (hlf : Sr2lvkdpbLf L N es lf) (j : Fin L.nb) :
    (sr2lvkdpbNsS L W η j).val lf (Nat.log2 N) = sr2lvkdNs L W η N es j := by
  have hσ : (0 : ℚ) < sr2LSlack := by sr2_slack
  rw [sr2lvkdpb_val_form _ _ rfl (by simp only [sr2lvkdpbNsS]; positivity)
    (by simp only [sr2lvkdpbNsS]; positivity) lf (L.lam (sr2lvkdXs N es)) hlf, sr2lvkdpb_ind_sum]
  simp only [sr2lvkdpbNsS, ite_true, sr2lvkdNs, sr2lnkNs, sr2lvkdLr]
  rw [← sr2lvkdpb_natCeil_cast]
  congr 1
  push_cast
  ring

/-- Coefficients `R_j + B_j − K_j` (`hi = true`) or `B_j − K_j` of the weight exponents. -/
def sr2lvkdpbPwC (L : Sr2LaySpec) (hi : Bool) (j : Fin L.nb) : ℚ :=
  (if hi then (L.blk j).s.R else 0) + (L.blk j).s.B - sr2stBlockK (L.blk j)

/-- The weight exponent spec: `⌈r (n + 1)⌉₊`. -/
def sr2lvkdpbPwS (L : Sr2LaySpec) (hi : Bool) : Sr2lvkdrLS :=
  ⟨List.ofFn (sr2lvkdpbPwC L hi), 1, 1, true, sr2lvkdpbOffX L.nb (L.nb + if hi then 0 else 1)⟩

/-- **The weight exponents** from their specs (under `S.st = L.st`). -/
theorem sr2lvkdpb_Pw_val (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
    (hS : S.st (sr2lvkdXs N es) = L.st (sr2lvkdXs N es))
    (lf : ℕ → ℤ × ℤ) (hlf : Sr2lvkdpbLf L N es lf) :
    (sr2lvkdpbPwS L true).val lf (Nat.log2 N) = ⌈((S.st (sr2lvkdXs N es)).R +
      (S.st (sr2lvkdXs N es)).B - L.k (sr2lvkdXs N es)) * ((Nat.log2 N : ℚ) + 1)⌉₊ ∧
    (sr2lvkdpbPwS L false).val lf (Nat.log2 N) = ⌈((S.st (sr2lvkdXs N es)).B -
      L.k (sr2lvkdXs N es)) * ((Nat.log2 N : ℚ) + 1)⌉₊ := by
  constructor <;>
  · rw [sr2lvkdpb_val_form _ _ rfl (by simp [sr2lvkdpbPwS]) (by simp [sr2lvkdpbPwS]) lf
      (L.lam (sr2lvkdXs N es)) hlf, hS]
    simp only [sr2lvkdpbPwS, ite_true, one_mul, Sr2LaySpec.st, Sr2LaySpec.k, Sr2LaySpec.mix,
      sr2lvkdpbPwC, ite_true, Bool.false_eq_true, ite_false, zero_add]
    congr 1
    congr 1
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Coefficients `(f_j + d)/st` of a tile index. -/
def sr2lvkdpbSiC {nb : ℕ} (f : Fin nb → ℚ) (d st : ℚ) (j : Fin nb) : ℚ := (f j + d) / st

/-- The (uncapped) tile index spec `⌈(Σ λ_j f_j + d)/st⌉₊` at offset `18 + 7nb + i`. -/
def sr2lvkdpbSiS {nb : ℕ} (f : Fin nb → ℚ) (d st : ℚ) (i : ℕ) : Sr2lvkdrLS :=
  ⟨List.ofFn (sr2lvkdpbSiC f d st), 0, 1, true, sr2lvkdpbOffX nb (nb + 2 + i)⟩

/-- **A tile index** from its spec (`Σ λ = 1`). -/
theorem sr2lvkdpb_Si_val {nb : ℕ} (f : Fin nb → ℚ) (d st : ℚ) (i : ℕ) (lf : ℕ → ℤ × ℤ)
    (lam : Fin nb → ℚ) (hlf : ∀ j : Fin nb, 0 < (lf j).2 ∧ lam j = (lf j).1 / (lf j).2)
    (hsum : ∑ j, lam j = 1) (n : ℕ) :
    (sr2lvkdpbSiS f d st i).val lf n = ⌈(∑ j, lam j * f j + d) / st⌉₊ := by
  rw [sr2lvkdpb_val_form _ _ rfl (by simp [sr2lvkdpbSiS]) (by simp [sr2lvkdpbSiS]) lf lam hlf]
  simp only [sr2lvkdpbSiS, ite_true, zero_mul, zero_add, mul_one, sr2lvkdpbSiC]
  congr 1
  have : ∑ j, (f j + d) / st * lam j = (∑ j, lam j * f j + d * ∑ j, lam j) / st := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [this, hsum, mul_one]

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
# Shared-rows 2.8532298: dense visible kind RAM, the param procedure (`ModSr2LayVisKindDenseRamPb`)

Prefix `sr2lvkdq`. The param procedure of the dense visible kind (args `[N, PB] ++ es`):

    head (ModSr2LayKindRamLibHead: λ table, n, the linear forms `sr2lvkdqSs` at `3 … E−1`) ;
    the block machine (ModSr2LayKindRamLibIns) on `sr2lvkdqL`: zero the other cells, then
    prefix sums, `t`, copies, menu key, menu index, `nc`, powers, tile index.

**Layout** (`E = 10 + 5 nb`, `np = E + 16 + 3 nb`):

    0 nd   1 rad = 2   2 si   3 n   4 nK   5 eHi   6 eLo   7–9 tile indices (r, i, c)
    10 + 5j + (0 mF, 1 fF, 2 mO, 3 fO, 4 Ns)                           (linear forms)
    E + (0 Bt, 1 NF, 2 FF, 3 NO, 4 FO, 5 t, 6 ie, 7 nc, 8 2^eHi, 9 2^eLo, 10 ΣNs, 11 nT,
         12 key, 13 log₂ n, 14 log₂ n + 1, 15 K)
    E + 16 + 3j + (0 offF, 1 offO, 2 ks)

The block is a deterministic function of `(N, es)`: `sr2lvkdqPar = run of sr2lvkdqL on
sr2lvkdqG0` (`sr2lvkdq_par_meets`, given the safety `sr2lkriOkL` of the run at `sr2lvkdqG0`, proved
in ModSr2LayVisKindDenseRamPbVal together with the values of the entries).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. The λ program -/

/-- The postcondition of the `Sr2LamImpl` program (output at `LAM`, exponent `K`). -/
def sr2lvkdqLamPost (L : Sr2LaySpec) (N K LAM : ℕ) (es : List ℕ) (μ : ℕ → ℤ) : Prop :=
  ∀ j : Fin L.nb, ∃ num den : ℕ, 0 < den ∧ num ≤ (N + 2) ^ K ∧ den ≤ (N + 2) ^ K ∧
    μ (LAM + 2 * j.val) = num ∧ μ (LAM + 2 * j.val + 1) = den ∧
    L.lam (es.map (srExchRate N)) j = (num : ℚ) / den

theorem sr2lvkdq_lamPost_tab {L : Sr2LaySpec} {N K LAM : ℕ} {es : List ℕ} {μ : ℕ → ℤ}
    (h : sr2lvkdqLamPost L N K LAM es μ) : ∀ r < L.nb,
      |μ (LAM + 2 * r)| ≤ (((N + 2) ^ (K + 1) : ℕ) : ℤ) ∧
      1 ≤ μ (LAM + 2 * r + 1) ∧ μ (LAM + 2 * r + 1) ≤ (((N + 2) ^ (K + 1) : ℕ) : ℤ) := by
  intro r hr
  obtain ⟨num, den, hd, hn, hdn, e1, e2, -⟩ := h ⟨r, hr⟩
  simp only at e1 e2
  have hK : (N + 2) ^ K ≤ (N + 2) ^ (K + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [e1, e2]
  refine ⟨?_, by omega, by exact_mod_cast hdn.trans hK⟩
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast hn.trans hK

theorem sr2lvkdq_lamPost_lf {L : Sr2LaySpec} {N K LAM : ℕ} {es : List ℕ} {μ : ℕ → ℤ}
    (h : sr2lvkdqLamPost L N K LAM es μ) : Sr2lvkdpbLf L N es (sr2lkrhLf LAM μ) := by
  intro j
  obtain ⟨num, den, hd, -, -, e1, e2, e3⟩ := h j
  simp only [sr2lkrhLf, e1, e2]
  exact ⟨by exact_mod_cast hd, by rw [sr2lvkdXs, e3]; push_cast; rfl⟩

/-- The canonical table of `λ`. -/
noncomputable def sr2lvkdqLf0 (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (r : ℕ) : ℤ × ℤ :=
  if h : r < L.nb then ((L.lam (sr2lvkdXs N es) ⟨r, h⟩).num, (L.lam (sr2lvkdXs N es) ⟨r, h⟩).den)
  else (0, 1)

theorem sr2lvkdq_lf0 (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) : Sr2lvkdpbLf L N es (sr2lvkdqLf0 L N es) := by
  intro j
  simp only [sr2lvkdqLf0, j.isLt, dite_true]
  exact ⟨by exact_mod_cast (L.lam (sr2lvkdXs N es) j).den_pos, by
    rw [Int.cast_natCast]; exact (Rat.num_div_den _).symm⟩

/-- The rational sum depends on the table only through the ratios. -/
theorem sr2lvkdq_qsum_congr {lf lf' : ℕ → ℤ × ℤ} : ∀ (c : List ℚ) (i : ℕ),
    (∀ r < c.length, ((lf (i + r)).1 : ℚ) / (lf (i + r)).2 = ((lf' (i + r)).1 : ℚ) / (lf' (i + r)).2) →
    sr2lvkdrQSum lf i c = sr2lvkdrQSum lf' i c
  | [], _, _ => rfl
  | x :: t, i, h => by
    simp only [sr2lvkdrQSum]
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero] at h0
    rw [mul_div_assoc, mul_div_assoc, h0]
    congr 1
    exact sr2lvkdq_qsum_congr t (i + 1) (fun r hr => by
      have := h (r + 1) (by simp; omega)
      rwa [show i + (r + 1) = i + 1 + r by omega] at this)

/-- The value of a linear form is the same for every table holding `λ`. -/
theorem sr2lvkdq_val_congr (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (s : Sr2lvkdrLS)
    (hp : 0 ≤ s.p) (hq : 0 ≤ s.q) (hc : s.c.length ≤ L.nb) {lf lf' : ℕ → ℤ × ℤ}
    (h1 : Sr2lvkdpbLf L N es lf) (h2 : Sr2lvkdpbLf L N es lf') (n : ℕ) :
    s.val lf n = s.val lf' n := by
  have hq' : sr2lvkdrQSum lf 0 s.c = sr2lvkdrQSum lf' 0 s.c :=
    sr2lvkdq_qsum_congr s.c 0 (fun r hr => by
      rw [Nat.zero_add]; exact (h1 ⟨r, by omega⟩).2.symm.trans (h2 ⟨r, by omega⟩).2)
  rw [s.val_eq hp hq lf (fun r hr => (h1 ⟨r, by omega⟩).1) n,
    s.val_eq hp hq lf' (fun r hr => (h2 ⟨r, by omega⟩).1) n, hq']

/-! ## 2. Layout and linear forms -/

/-- Start of the machine cells. -/
def sr2lvkdqE (nb : ℕ) : ℕ := 10 + 5 * nb

/-- Words of the param block. -/
def sr2lvkdqNp (nb : ℕ) : ℕ := 26 + 8 * nb

/-- The spec `n = ⌊(Σ λ_j) n⌋₊`. -/
def sr2lvkdqNS (L : Sr2LaySpec) : Sr2lvkdrLS := ⟨List.ofFn fun _ : Fin L.nb => (1 : ℚ), 1, 0, false, 3⟩

/-- The linear form stored at offset `i` (offset field not yet set). -/
noncomputable def sr2lvkdqSp0 (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (i : ℕ) :
    Sr2lvkdrLS :=
  if i = 3 then sr2lvkdqNS L
  else if i = 4 then sr2lvkdpbKS L
  else if i = 5 then sr2lvkdpbPwS L true
  else if i = 6 then sr2lvkdpbPwS L false
  else if i = 7 then sr2lvkdpbSiS (fun j => (L.blk j).s.R) η (sr2lvkdStep η) 0
  else if i = 8 then sr2lvkdpbSiS (fun j => (L.blk j).s.A - (L.blk j).s.X) η (sr2lvkdStep η) 0
  else if i = 9 then sr2lvkdpbSiS (fun j => (L.blk j).s.B - (L.blk j).s.G) η (sr2lvkdStep η) 0
  else if h : (i - 10) / 5 < L.nb then
    (if (i - 10) % 5 = 4 then sr2lvkdpbNsS L W η ⟨(i - 10) / 5, h⟩
      else sr2lvkdpbGeoS L W ⟨(i - 10) / 5, h⟩ ((i - 10) % 5))
  else sr2lvkdqNS L

/-- The linear form stored at offset `i`. -/
noncomputable def sr2lvkdqSp (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (i : ℕ) :
    Sr2lvkdrLS :=
  { sr2lvkdqSp0 L W η i with o := i }

/-- The linear forms of the head, at `3 … E − 1`. -/
noncomputable def sr2lvkdqSs (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) :
    List Sr2lvkdrLS :=
  (List.range (7 + 5 * L.nb)).map fun x => sr2lvkdqSp L W η (3 + x)

theorem sr2lvkdq_ss_o (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) :
    (sr2lvkdqSs L W η).map (·.o) = (List.range (7 + 5 * L.nb)).map (3 + ·) := by
  simp [sr2lvkdqSs, sr2lvkdqSp, Function.comp_def]

theorem sr2lvkdq_ss_nodup (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) :
    ((sr2lvkdqSs L W η).map (·.o)).Nodup := by
  rw [sr2lvkdq_ss_o]
  exact (List.nodup_range).map (fun a b h => by omega)

theorem sr2lvkdq_ss_mem {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ} {s : Sr2lvkdrLS}
    (hs : s ∈ sr2lvkdqSs L W η) : ∃ x, 3 ≤ x ∧ x < sr2lvkdqE L.nb ∧ s = sr2lvkdqSp L W η x := by
  simp only [sr2lvkdqSs, List.mem_map, List.mem_range] at hs
  obtain ⟨x, hx, rfl⟩ := hs
  exact ⟨3 + x, by omega, by unfold sr2lvkdqE; omega, rfl⟩

/-- Shape of every linear form: `nb` coefficients, `p, q ≥ 0`. -/
theorem sr2lvkdq_sp0_shape (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η)
    (i : ℕ) : (sr2lvkdqSp0 L W η i).c.length = L.nb ∧ 0 ≤ (sr2lvkdqSp0 L W η i).p ∧
      0 ≤ (sr2lvkdqSp0 L W η i).q := by
  have hσ : (0 : ℚ) < sr2LSlack := by sr2_slack
  unfold sr2lvkdqSp0
  split_ifs <;>
    simp only [sr2lvkdqNS, sr2lvkdpbKS, sr2lvkdpbPwS, sr2lvkdpbSiS, sr2lvkdpbNsS, sr2lvkdpbGeoS,
      List.length_ofFn] <;>
    exact ⟨by trivial, by positivity, by positivity⟩

theorem sr2lvkdq_sp_shape (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η)
    (i : ℕ) : (sr2lvkdqSp L W η i).c.length = L.nb ∧ 0 ≤ (sr2lvkdqSp L W η i).p ∧
      0 ≤ (sr2lvkdqSp L W η i).q ∧ (sr2lvkdqSp L W η i).o = i :=
  ⟨(sr2lvkdq_sp0_shape L W hη i).1, (sr2lvkdq_sp0_shape L W hη i).2.1,
    (sr2lvkdq_sp0_shape L W hη i).2.2, rfl⟩

/-- The block cells after the head and the zero phase (a function of `N, es` only). -/
noncomputable def sr2lvkdqG0 (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (x : ℕ) : ℤ :=
  if 3 ≤ x ∧ x < sr2lvkdqE L.nb then
    ((sr2lvkdqSp L W η x).val (sr2lvkdqLf0 L N es) (Nat.log2 N) : ℤ)
  else 0

/-! ## 3. The machine program -/

/-- Zero phase: every cell that is not a linear form. -/
def sr2lvkdqZ (nb : ℕ) : List Sr2lkriIns :=
  (List.range 3 ++ (List.range (16 + 3 * nb)).map (sr2lvkdqE nb + ·)).map fun x => .cst x 0

/-- Prefix sums of block `j`: offsets, `NF, FF, NO, FO`, `ΣNs`. -/
def sr2lvkdqP1 (nb j : ℕ) : List Sr2lkriIns :=
  [.addc (sr2lvkdqE nb + 16 + 3 * j) (sr2lvkdqE nb + 1) 0,
    .add (sr2lvkdqE nb + 1) (sr2lvkdqE nb + 1) (10 + 5 * j),
    .add (sr2lvkdqE nb + 1) (sr2lvkdqE nb + 1) (10 + 5 * j + 1),
    .add (sr2lvkdqE nb + 2) (sr2lvkdqE nb + 2) (10 + 5 * j + 1),
    .addc (sr2lvkdqE nb + 16 + 3 * j + 1) (sr2lvkdqE nb + 3) 0,
    .add (sr2lvkdqE nb + 3) (sr2lvkdqE nb + 3) (10 + 5 * j + 2),
    .add (sr2lvkdqE nb + 3) (sr2lvkdqE nb + 3) (10 + 5 * j + 3),
    .add (sr2lvkdqE nb + 4) (sr2lvkdqE nb + 4) (10 + 5 * j + 3),
    .add (sr2lvkdqE nb + 10) (sr2lvkdqE nb + 10) (10 + 5 * j + 4)]

/-- `Bt, nT, nd, rad, K, t`. -/
def sr2lvkdqP2 (nb K : ℕ) : List Sr2lkriIns :=
  [.add (sr2lvkdqE nb) (sr2lvkdqE nb + 1) (sr2lvkdqE nb + 3), .pow2 (sr2lvkdqE nb + 11) 4,
    .mul 0 (sr2lvkdqE nb + 11) (sr2lvkdqE nb), .cst 1 2, .cst (sr2lvkdqE nb + 15) K,
    .div (sr2lvkdqE nb + 5) (sr2lvkdqE nb + 10) (sr2lvkdqE nb + 15)]

/-- Copies of block `j`: `ks_j = ⌈Ns_j / t⌉` (`sr2itCopies t Ns_j`). -/
def sr2lvkdqP3 (nb j : ℕ) : List Sr2lkriIns :=
  [.cdiv (sr2lvkdqE nb + 16 + 3 * j + 2) (10 + 5 * j + 4) (sr2lvkdqE nb + 5)]

/-- Horner step of the menu key at block `j`. -/
def sr2lvkdqP4 (nb B j : ℕ) : List Sr2lkriIns :=
  [.mulc (sr2lvkdqE nb + 12) (sr2lvkdqE nb + 12) (B + 1),
    .add (sr2lvkdqE nb + 12) (sr2lvkdqE nb + 12) (sr2lvkdqE nb + 16 + 3 * j + 2)]

/-- Menu index, `nc`, powers, tile index. -/
def sr2lvkdqP5 (nb cap : ℕ) (tab : List ℕ) : List Sr2lkriIns :=
  [.tab (sr2lvkdqE nb + 6) (sr2lvkdqE nb + 12) tab, .log2 (sr2lvkdqE nb + 13) 3,
    .addc (sr2lvkdqE nb + 14) (sr2lvkdqE nb + 13) 1, .div (sr2lvkdqE nb + 7) 3 (sr2lvkdqE nb + 14),
    .pow2 (sr2lvkdqE nb + 8) 5, .pow2 (sr2lvkdqE nb + 9) 6, .minc 7 7 cap, .minc 8 8 cap,
    .minc 9 9 cap, .mulc 2 7 (cap + 1), .add 2 2 8, .mulc 2 2 (cap + 1), .add 2 2 9]

/-- The digits of a menu key. -/
def sr2lvkdqDig (nb B key : ℕ) : Fin nb → ℕ := fun j => key / (B + 1) ^ j.val % (B + 1)

/-- **The menu-index table**: key `↦` index of the entry with the key's digits as copies. -/
noncomputable def sr2lvkdqTab (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : List ℕ := by
  classical
  exact (List.range ((sr2lvkdB L W + 1) ^ L.nb)).map fun key =>
    (sr2lvkdMenu L W).idxOf
      (sr2itFactors (sr2lvkdTy L W) (sr2lvkdqDig L.nb (sr2lvkdB L W) key), sr2lvkdM L W)

/-- The machine program after the zero phase. -/
noncomputable def sr2lvkdqRest (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) :
    List Sr2lkriIns :=
  (List.range L.nb).flatMap (sr2lvkdqP1 L.nb) ++ sr2lvkdqP2 L.nb (sr2lvkdK L W) ++
    (List.range L.nb).flatMap (sr2lvkdqP3 L.nb) ++
    (List.range L.nb).reverse.flatMap (sr2lvkdqP4 L.nb (sr2lvkdB L W)) ++
    sr2lvkdqP5 L.nb (sr2lvkdCap η) (sr2lvkdqTab L W)

/-- The machine program. -/
noncomputable def sr2lvkdqL (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) :
    List Sr2lkriIns :=
  sr2lvkdqZ L.nb ++ sr2lvkdqRest L W η

/-- **The param block** of the dense visible kind. -/
noncomputable def sr2lvkdqPar (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : List ℤ :=
  List.ofFn fun i : Fin (sr2lvkdqNp L.nb) =>
    sr2lkriRun 0 (sr2lvkdqL L W η) (sr2lvkdqG0 L W η N es) i

theorem sr2lvkdqPar_length (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : (sr2lvkdqPar L W η N es).length = sr2lvkdqNp L.nb := by
  simp [sr2lvkdqPar]


/-! ## 4. Offsets of the machine -/

theorem sr2lvkdq_offs_P1 {nb j : ℕ} (hj : j < nb) :
    ∀ i ∈ sr2lvkdqP1 nb j, ∀ x ∈ i.offs, x < sr2lvkdqNp nb := by
  intro i hi x hx
  simp only [sr2lvkdqP1, List.mem_cons, List.not_mem_nil, or_false] at hi
  unfold sr2lvkdqNp
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false, sr2lvkdqE] at hx <;>
    omega

theorem sr2lvkdq_offs_P2 (nb K : ℕ) : ∀ i ∈ sr2lvkdqP2 nb K, ∀ x ∈ i.offs, x < sr2lvkdqNp nb := by
  intro i hi x hx
  simp only [sr2lvkdqP2, List.mem_cons, List.not_mem_nil, or_false] at hi
  unfold sr2lvkdqNp
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false, sr2lvkdqE] at hx <;>
    omega

theorem sr2lvkdq_offs_P3 {nb j : ℕ} (hj : j < nb) :
    ∀ i ∈ sr2lvkdqP3 nb j, ∀ x ∈ i.offs, x < sr2lvkdqNp nb := by
  intro i hi x hx
  simp only [sr2lvkdqP3, List.mem_cons, List.not_mem_nil, or_false] at hi
  unfold sr2lvkdqNp
  subst hi
  simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false, sr2lvkdqE] at hx
  omega

theorem sr2lvkdq_offs_P4 {nb B j : ℕ} (hj : j < nb) :
    ∀ i ∈ sr2lvkdqP4 nb B j, ∀ x ∈ i.offs, x < sr2lvkdqNp nb := by
  intro i hi x hx
  simp only [sr2lvkdqP4, List.mem_cons, List.not_mem_nil, or_false] at hi
  unfold sr2lvkdqNp
  rcases hi with rfl | rfl <;>
    simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false, sr2lvkdqE] at hx <;>
    omega

theorem sr2lvkdq_offs_P5 (nb cap : ℕ) (tab : List ℕ) :
    ∀ i ∈ sr2lvkdqP5 nb cap tab, ∀ x ∈ i.offs, x < sr2lvkdqNp nb := by
  intro i hi x hx
  simp only [sr2lvkdqP5, List.mem_cons, List.not_mem_nil, or_false] at hi
  unfold sr2lvkdqNp
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false, sr2lvkdqE] at hx <;>
    omega

theorem sr2lvkdq_offs_Z (nb : ℕ) : ∀ i ∈ sr2lvkdqZ nb, ∀ x ∈ i.offs, x < sr2lvkdqNp nb := by
  intro i hi x hx
  simp only [sr2lvkdqZ, List.mem_map, List.mem_append, List.mem_range] at hi
  obtain ⟨y, hy, rfl⟩ := hi
  simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  unfold sr2lvkdqNp
  rcases hy with hy | ⟨z, hz, rfl⟩
  · omega
  · unfold sr2lvkdqE; omega

theorem sr2lvkdq_offs (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) :
    ∀ i ∈ sr2lvkdqL L W η, ∀ x ∈ i.offs, x < sr2lvkdqNp L.nb := by
  intro i hi
  simp only [sr2lvkdqL, sr2lvkdqRest, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_reverse] at hi
  rcases hi with hi | ((((⟨j, hj, hi⟩ | hi) | ⟨j, hj, hi⟩) | ⟨j, hj, hi⟩) | hi)
  · exact sr2lvkdq_offs_Z _ i hi
  · exact sr2lvkdq_offs_P1 hj i hi
  · exact sr2lvkdq_offs_P2 _ _ i hi
  · exact sr2lvkdq_offs_P3 hj i hi
  · exact sr2lvkdq_offs_P4 hj i hi
  · exact sr2lvkdq_offs_P5 _ _ _ i hi

/-! ## 5. The zero phase -/

theorem sr2lvkdq_runZ_aux (g : ℕ → ℤ) : ∀ (xs : List ℕ) (y : ℕ),
    sr2lkriRun 0 (xs.map fun x => Sr2lkriIns.cst x 0) g y = if y ∈ xs then 0 else g y
  | [], y => by simp [sr2lkriRun]
  | x :: t, y => by
    simp only [List.map_cons, sr2lkriRun, sr2lvkdq_runZ_aux _ t y, List.mem_cons]
    by_cases h1 : y ∈ t
    · simp [h1]
    · simp only [h1, ite_false, or_false]
      rw [show y = 0 + y by omega, sr2lkriStep_g]
      simp [Sr2lkriIns.o, Sr2lkriIns.val, eq_comm]

/-- After the zero phase, a block agrees with `G0` once its linear-form cells do. -/
theorem sr2lvkdq_runZ (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (g : ℕ → ℤ)
    (hg : ∀ x, 3 ≤ x → x < sr2lvkdqE L.nb → g x = sr2lvkdqG0 L W η N es x) :
    ∀ x < sr2lvkdqNp L.nb, sr2lkriRun 0 (sr2lvkdqZ L.nb) g x =
      sr2lkriRun 0 (sr2lvkdqZ L.nb) (sr2lvkdqG0 L W η N es) x := by
  intro x hx
  unfold sr2lvkdqZ
  rw [sr2lvkdq_runZ_aux, sr2lvkdq_runZ_aux]
  split_ifs with h
  · rfl
  · simp only [List.mem_append, List.mem_range, List.mem_map, not_or, not_exists, not_and]
      at h
    unfold sr2lvkdqNp at hx
    exact hg x (by omega) (by
      by_contra hc
      exact h.2 (x - sr2lvkdqE L.nb) (by unfold sr2lvkdqE at hc ⊢; omega)
        (by unfold sr2lvkdqE at hc ⊢; omega))

/-! ## 6. The procedure -/

/-- **The param body** (args `[N, PB] ++ es`, `m` parameters). -/
noncomputable def sr2lvkdqBody (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (m iLam iLog iDiv iPow : ℕ) : Stmt :=
  sr2lkrhHead m (sr2lvkdqNp L.nb) iLam iLog iDiv (sr2lvkdqSs L W η) ;;
    sr2lkriS 1 (m + 8) iDiv iPow iLog (sr2lvkdqL L W η)

/-- The table bound `U = (N + 2)^{K+1}`. -/
def sr2lvkdqU (KL N : ℕ) : ℕ := (N + 2) ^ (KL + 1)

/-- Word bound of the linear forms. -/
noncomputable def sr2lvkdqWl (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (U : ℕ) : ℕ :=
  ((sr2lvkdqSs L W η).map fun s => s.W U).sum

/-- **The need of the param procedure**: the λ program's need at `PB + np`, the words of the
linear forms and of the machine (`Veng`). -/
noncomputable def sr2lvkdqNeed (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (KL : ℕ)
    (needL : List ℕ → Need) (Veng : ℕ → ℕ) (ps : List ℕ) : Need :=
  ⟨(needL [ps.getD 0 0]).word + sr2lvkdqWl L W η (sr2lvkdqU KL (ps.getD 0 0)) +
      Veng (ps.getD 0 0) + 2 * ps.getD 0 0 + 2,
    sr2lvkdqNp L.nb + 2 * L.nb + (needL [ps.getD 0 0]).cells, (needL [ps.getD 0 0]).depth + 1⟩

/-- The time of the param procedure. -/
noncomputable def sr2lvkdqTpar (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (m CL KL : ℕ)
    (N : ℕ) (es : List ℕ) : ℕ :=
  CL * (Nat.log2 N + es.sum + 2) ^ KL + srLog2Steps N +
    sr2lvkdrLinT (sr2lvkdqLf0 L N es) (Nat.log2 N) (sr2lvkdqSs L W η) + m + 60 +
    sr2lkriTL 0 (sr2lvkdqL L W η) (sr2lvkdqG0 L W η N es)

theorem sr2lvkdq_linT_congr (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η)
    {N : ℕ} {es : List ℕ} {lf : ℕ → ℤ × ℤ} (hlf : Sr2lvkdpbLf L N es lf) :
    sr2lvkdrLinT lf (Nat.log2 N) (sr2lvkdqSs L W η) =
      sr2lvkdrLinT (sr2lvkdqLf0 L N es) (Nat.log2 N) (sr2lvkdqSs L W η) := by
  unfold sr2lvkdrLinT
  congr 1
  refine List.map_congr_left fun s hs => ?_
  obtain ⟨x, -, -, rfl⟩ := sr2lvkdq_ss_mem hs
  obtain ⟨h1, h2, h3, -⟩ := sr2lvkdq_sp_shape L W hη x
  rw [sr2lvkdq_val_congr L N es _ h2 h3 h1.le hlf (sr2lvkdq_lf0 L N es)]

set_option maxHeartbeats 1000000 in
/-- **The param procedure meets** its contract, given the safety of the machine run at
`G0` under the word bound `Veng N`. -/
theorem sr2lvkdq_par_meets (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    {η : ℚ} (hη : 0 ≤ η) {m : ℕ} (har : Sr2Arity S m)
    {P : Program} {p iLam iLog iDiv iPow CL KL : ℕ} {needL : List ℕ → Need} {Veng : ℕ → ℕ}
    (hp : P[p]? = some (sr2lvkdqBody L W η m iLam iLog iDiv iPow))
    (hlog : P[iLog]? = some srLog2Body) (hdiv : P[iDiv]? = some srDivNatBody)
    (hpow : P[iPow]? = some paPow2Body)
    (hlam : ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (OUT : ℕ) (μ : ℕ → ℤ),
      es.length = m → S.dom (es.map (srExchRate N)) → (needL [N]).Ok lim OUT dp →
      Meets lim P iLam dp ([(N : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
        (CL * (Nat.log2 N + es.sum + 2) ^ KL)
        (fun _ μ' => sr2lvkdqLamPost L N KL OUT es μ' ∧ ∀ a < OUT, μ' a = μ a))
    (hok : ∀ (N : ℕ) (es : List ℕ) (Wd : ℤ), S.dom (es.map (srExchRate N)) → (Veng N : ℤ) ≤ Wd →
      sr2lkriOkL Wd 0 (sr2lvkdqL L W η) (sr2lvkdqG0 L W η N es))
    (lim : Limits) (dp N : ℕ) (es : List ℕ) (μ : ℕ → ℤ) (PB : ℕ)
    (hdom : S.dom (es.map (srExchRate N)))
    (hneed : (sr2lvkdqNeed L W η KL needL Veng [N]).Ok lim PB dp) :
    Meets lim P p dp ([(N : ℤ), (PB : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (sr2lvkdqTpar L W η m CL KL N es)
      (fun _ μ' => Seg μ' PB (sr2lvkdqPar L W η N es) ∧ ∀ a < PB, μ' a = μ a) := by
  have hm : es.length = m := by simpa using har _ hdom
  obtain ⟨hw, hc, hsw, hdp⟩ := hneed
  simp only [sr2lvkdqNeed, List.getD_cons_zero] at hw hc hdp
  set np := sr2lvkdqNp L.nb with hnp
  set U := sr2lvkdqU KL N with hU
  have hU1 : 1 ≤ U := Nat.one_le_pow _ _ (by omega)
  have hnU : Nat.log2 N ≤ U := by
    have h1 : Nat.log2 N ≤ N := (Nat.log2_le_self N)
    have h2 : N + 2 ≤ U := by
      calc N + 2 = (N + 2) ^ 1 := (pow_one _).symm
        _ ≤ U := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hcw : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hwl : ((sr2lvkdqWl L W η U : ℕ) : ℤ) ≤ lim.word := le_trans (by push_cast; omega) hw
  have hss : ∀ s ∈ sr2lvkdqSs L W η, s.c.length ≤ L.nb ∧ ((s.W U : ℕ) : ℤ) ≤ lim.word ∧
      s.o < np := by
    intro s hs
    refine ⟨?_, le_trans ?_ hwl, ?_⟩
    · obtain ⟨x, -, -, rfl⟩ := sr2lvkdq_ss_mem hs
      exact (sr2lvkdq_sp_shape L W hη x).1.le
    · exact_mod_cast List.le_sum_of_mem (List.mem_map_of_mem (f := fun s => s.W U) hs)
    · obtain ⟨x, -, hx, rfl⟩ := sr2lvkdq_ss_mem hs
      rw [(sr2lvkdq_sp_shape L W hη x).2.2.2, hnp]; unfold sr2lvkdqE at hx; unfold sr2lvkdqNp; omega
  refine Meets.of_body hp ?_
  unfold sr2lvkdqBody
  refine Ends.pieceThen (sr2lkrh_ends (nb := L.nb) (U := U) hlog hdiv hm (sr2lvkdqSs L W η)
    (hlam lim (dp + 1) N es (PB + np) μ hm hdom ⟨le_trans (by push_cast; omega) hw, by omega, hsw,
      by omega⟩)
    (fun μ' h => sr2lvkdq_lamPost_tab h)
    (fun μ' h => (sr2lvkdq_linT_congr L W hη (sr2lvkdq_lamPost_lf h)).le) hss hU1 hnU
    (by omega) hsw (le_trans (by push_cast; omega) hw) (by omega))
    (fun σ h => ?_) (by unfold sr2lvkdqTpar; omega)
  obtain ⟨μ₁, hR, hkeep, hmem, hloc, -, -⟩ := h
  obtain ⟨loc, μ₂⟩ := σ
  simp only at hmem hloc
  subst hmem
  have hl1 : loc 1 = (PB : ℤ) := by rw [hloc 1 (by omega)]; simp [frame]
  have hlf := sr2lvkdq_lamPost_lf hR
  -- the block after the head, at its linear-form cells
  set g := sr2lkriG PB (sr2lvkdrLinMem PB (sr2lkrhLf (PB + np) μ₁) (Nat.log2 N) μ₁
    (sr2lvkdqSs L W η)) with hg
  have hgL : ∀ x, 3 ≤ x → x < sr2lvkdqE L.nb → g x = sr2lvkdqG0 L W η N es x := by
    intro x h3 hx
    have hmemx : sr2lvkdqSp L W η x ∈ sr2lvkdqSs L W η := by
      simp only [sr2lvkdqSs, List.mem_map, List.mem_range]
      exact ⟨x - 3, by unfold sr2lvkdqE at hx; omega, by congr 1; omega⟩
    have := sr2lvkdrLinMem_mem PB (sr2lkrhLf (PB + np) μ₁) (Nat.log2 N) _ μ₁
      (sr2lvkdq_ss_nodup L W η) _ hmemx
    rw [(sr2lvkdq_sp_shape L W hη x).2.2.2] at this
    simp only [hg, sr2lkriG, this, sr2lvkdqG0, h3, hx, and_self, if_true]
    obtain ⟨h1, h2, h3', -⟩ := sr2lvkdq_sp_shape L W hη x
    rw [sr2lvkdq_val_congr L N es _ h2 h3' h1.le hlf (sr2lvkdq_lf0 L N es)]
  -- the machine
  have hZ := sr2lvkdq_runZ L W η N es g hgL
  have hoffs := sr2lvkdq_offs L W η
  have hoffR : ∀ i ∈ sr2lvkdqRest L W η, ∀ x ∈ i.offs, x < np := fun i hi =>
    hoffs i (List.mem_append_right _ hi)
  have hcong := sr2lkri_congr lim.word (sr2lvkdqRest L W η) hoffR hZ
  have hokG := hok N es lim.word hdom (le_trans (by push_cast; omega) hw)
  unfold sr2lvkdqL at hokG
  rw [sr2lkriOkL_append] at hokG
  have hokZ : sr2lkriOkL lim.word 0 (sr2lvkdqZ L.nb) g := by
    unfold sr2lvkdqZ
    generalize g = g'
    induction (List.range 3 ++ List.map (fun x => sr2lvkdqE L.nb + x) (List.range (16 + 3 * L.nb)))
      generalizing g' with
    | nil => trivial
    | cons a t ih =>
      exact ⟨show ((0 : ℕ) : ℤ) ≤ lim.word from le_trans (by positivity) hsw, ih _⟩
  have hTZ : ∀ g' g'' : ℕ → ℤ, sr2lkriTL 0 (sr2lvkdqZ L.nb) g' = sr2lkriTL 0 (sr2lvkdqZ L.nb) g'' := by
    unfold sr2lvkdqZ
    induction (List.range 3 ++ List.map (fun x => sr2lvkdqE L.nb + x) (List.range (16 + 3 * L.nb)))
      with
    | nil => intro _ _; rfl
    | cons a t ih =>
      intro g' g''
      simp only [List.map_cons, sr2lkriTL, Sr2lkriIns.T]
      rw [ih]
  have hsp : PB + np ≤ lim.space := by omega
  have hpz : (1 : ℕ) ≠ m + 8 := by omega
  have hOk : sr2lkriOkL lim.word PB (sr2lvkdqL L W η)
      (sr2lvkdrLinMem PB (sr2lkrhLf (PB + np) μ₁) (Nat.log2 N) μ₁ (sr2lvkdqSs L W η)) := by
    rw [sr2lkriOkL_shift, ← hg]
    unfold sr2lvkdqL
    rw [sr2lkriOkL_append]
    exact ⟨hokZ, hcong.1.mpr hokG.2⟩
  refine (sr2lkri_ends hdiv hpow hlog hpz hsp hsw (by omega) (sr2lvkdqL L W η) loc _ hoffs hl1
    hOk).mono ?_ fun σ hσ => ⟨fun i hi => ?_, fun a ha => ?_⟩
  · rw [sr2lkriTL_shift, ← hg]
    have e1 : sr2lkriTL 0 (sr2lvkdqL L W η) g =
        sr2lkriTL 0 (sr2lvkdqL L W η) (sr2lvkdqG0 L W η N es) := by
      unfold sr2lvkdqL
      rw [sr2lkriTL_append, sr2lkriTL_append, hcong.2.1, hTZ g (sr2lvkdqG0 L W η N es)]
    rw [e1]; unfold sr2lvkdqTpar; omega
  · rw [sr2lvkdqPar_length] at hi
    have e1 : σ.mem (PB + i) = sr2lkriG PB (sr2lkriRun PB (sr2lvkdqL L W η)
        (sr2lvkdrLinMem PB (sr2lkrhLf (PB + np) μ₁) (Nat.log2 N) μ₁ (sr2lvkdqSs L W η))) i := by
      rw [hσ.1]
    rw [e1, sr2lkriRun_shift, ← hg]
    simp only [sr2lvkdqPar, List.getElem_ofFn]
    unfold sr2lvkdqL
    rw [sr2lkriRun_append, sr2lkriRun_append]
    exact hcong.2.2 i hi
  · rw [hσ.1, sr2lkriRun_keep PB _ _ a (fun i _ => by omega),
      sr2lvkdrLinMem_not_mem PB _ _ _ μ₁ a (fun s _ => by omega)]
    exact hkeep a (by omega)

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
# W16(d) nested kind RAM: a generic param procedure (`ModSr2LayNestedKindRamPq`)

Prefix `sr2lnkrq`. A param procedure (args `[N, PB] ++ es`) made of

    head (ModSr2LayKindRamLibHead: λ table, n = log₂ N, the linear forms `ss`) ;
    the block machine (ModSr2LayKindRamLibIns) on `Z ++ l`

where `Z = sr2lnkrqZ np ss` zeroes every cell `< np` that is not a linear-form cell. The block is
`sr2lnkrqPar = run of l on G0` with `G0 = sr2lnkrqG0` (the linear forms at the canonical λ table
over the zero memory). **`sr2lnkrq_par_meets`**: the procedure meets the param contract, given
the safety of the run of `l` at `G0` (word bound `Veng N`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- Zero phase: every cell `< np` that is not a linear-form cell. -/
def sr2lnkrqZ (np : ℕ) (ss : List Sr2lvkdrLS) : List Sr2lkriIns :=
  ((List.range np).filter fun x => x ∉ ss.map (·.o)).map fun x => .cst x 0

/-- The block after the head (at the canonical table) and the zero phase. -/
noncomputable def sr2lnkrqG0 (L : Sr2LaySpec) (ss : List Sr2lvkdrLS) (N : ℕ) (es : List ℕ) :
    ℕ → ℤ :=
  sr2lvkdrLinMem 0 (sr2lvkdqLf0 L N es) (Nat.log2 N) (fun _ => 0) ss

/-- **The param block**: `np` cells of the run of `l` at `G0`. -/
noncomputable def sr2lnkrqPar (L : Sr2LaySpec) (np : ℕ) (ss : List Sr2lvkdrLS)
    (l : List Sr2lkriIns) (N : ℕ) (es : List ℕ) : List ℤ :=
  List.ofFn fun i : Fin np => sr2lkriRun 0 l (sr2lnkrqG0 L ss N es) i

theorem sr2lnkrqPar_length (L : Sr2LaySpec) (np : ℕ) (ss : List Sr2lvkdrLS)
    (l : List Sr2lkriIns) (N : ℕ) (es : List ℕ) : (sr2lnkrqPar L np ss l N es).length = np := by
  simp [sr2lnkrqPar]

theorem sr2lnkrqPar_get {L : Sr2LaySpec} {np : ℕ} {ss : List Sr2lvkdrLS} {l : List Sr2lkriIns}
    {N : ℕ} {es : List ℕ} {μ : ℕ → ℤ} {PB : ℕ} (h : Seg μ PB (sr2lnkrqPar L np ss l N es))
    {i : ℕ} (hi : i < np) : μ (PB + i) = sr2lkriRun 0 l (sr2lnkrqG0 L ss N es) i := by
  have := h i (by rw [sr2lnkrqPar_length]; exact hi)
  simpa [sr2lnkrqPar] using this

/-- **The param body** (args `[N, PB] ++ es`, `m` parameters). -/
def sr2lnkrqBody (np : ℕ) (ss : List Sr2lvkdrLS) (l : List Sr2lkriIns)
    (m iLam iLog iDiv iPow : ℕ) : Stmt :=
  sr2lkrhHead m np iLam iLog iDiv ss ;; sr2lkriS 1 (m + 8) iDiv iPow iLog (sr2lnkrqZ np ss ++ l)

/-- Word bound of the linear forms. -/
def sr2lnkrqWl (ss : List Sr2lvkdrLS) (U : ℕ) : ℕ := (ss.map fun s => s.W U).sum

/-- **The need of the param procedure.** -/
def sr2lnkrqNeed (np nb : ℕ) (ss : List Sr2lvkdrLS) (KL : ℕ) (needL : List ℕ → Need)
    (Veng : ℕ → ℕ) (ps : List ℕ) : Need :=
  ⟨(needL [ps.getD 0 0]).word + sr2lnkrqWl ss (sr2lvkdqU KL (ps.getD 0 0)) +
      Veng (ps.getD 0 0) + 2 * ps.getD 0 0 + 2,
    np + 2 * nb + (needL [ps.getD 0 0]).cells, (needL [ps.getD 0 0]).depth + 1⟩

/-- The time of the param procedure. -/
noncomputable def sr2lnkrqT (L : Sr2LaySpec) (np : ℕ) (ss : List Sr2lvkdrLS)
    (l : List Sr2lkriIns) (m CL KL : ℕ) (N : ℕ) (es : List ℕ) : ℕ :=
  CL * (Nat.log2 N + es.sum + 2) ^ KL + srLog2Steps N +
    sr2lvkdrLinT (sr2lvkdqLf0 L N es) (Nat.log2 N) ss + m + 60 + 10 * np +
    sr2lkriTL 0 l (sr2lnkrqG0 L ss N es)

/-- The shape of the linear forms: offsets distinct and `< np`, `≤ nb` coefficients,
`p, q ≥ 0`. -/
structure Sr2lnkrqShape (nb np : ℕ) (ss : List Sr2lvkdrLS) : Prop where
  nodup : (ss.map (·.o)).Nodup
  lt : ∀ s ∈ ss, s.o < np
  len : ∀ s ∈ ss, s.c.length ≤ nb
  p : ∀ s ∈ ss, 0 ≤ s.p
  q : ∀ s ∈ ss, 0 ≤ s.q

theorem sr2lnkrq_linT_congr {L : Sr2LaySpec} {np : ℕ} {ss : List Sr2lvkdrLS}
    (hs : Sr2lnkrqShape L.nb np ss) {N : ℕ} {es : List ℕ} {lf : ℕ → ℤ × ℤ}
    (hlf : Sr2lvkdpbLf L N es lf) :
    sr2lvkdrLinT lf (Nat.log2 N) ss = sr2lvkdrLinT (sr2lvkdqLf0 L N es) (Nat.log2 N) ss := by
  unfold sr2lvkdrLinT
  congr 1
  refine List.map_congr_left fun s h => ?_
  rw [sr2lvkdq_val_congr L N es s (hs.p s h) (hs.q s h) (hs.len s h) hlf (sr2lvkdq_lf0 L N es)]

/-- The zero phase writes `0` where `G0` is already `0`. -/
theorem sr2lnkrq_runZ_aux (g : ℕ → ℤ) : ∀ (xs : List ℕ) (y : ℕ),
    sr2lkriRun 0 (xs.map fun x => Sr2lkriIns.cst x 0) g y = if y ∈ xs then 0 else g y :=
  sr2lvkdq_runZ_aux g

theorem sr2lnkrq_offs_Z (np : ℕ) (ss : List Sr2lvkdrLS) :
    ∀ i ∈ sr2lnkrqZ np ss, ∀ x ∈ i.offs, x < np := by
  intro i hi x hx
  simp only [sr2lnkrqZ, List.mem_map, List.mem_filter, List.mem_range] at hi
  obtain ⟨y, ⟨hy, -⟩, rfl⟩ := hi
  simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false] at hx
  omega

/-- After the zero phase, the block at the head's memory agrees with `G0` below `np`. -/
theorem sr2lnkrq_runZ {L : Sr2LaySpec} {np : ℕ} {ss : List Sr2lvkdrLS}
    (hs : Sr2lnkrqShape L.nb np ss) (N : ℕ) (es : List ℕ) (g : ℕ → ℤ)
    (hg : ∀ s ∈ ss, g s.o = sr2lnkrqG0 L ss N es s.o) :
    ∀ x < np, sr2lkriRun 0 (sr2lnkrqZ np ss) g x = sr2lnkrqG0 L ss N es x := by
  intro x hx
  unfold sr2lnkrqZ
  rw [sr2lnkrq_runZ_aux]
  split_ifs with h
  · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at h
    unfold sr2lnkrqG0
    rw [sr2lvkdrLinMem_not_mem 0 _ _ ss _ x (fun s hs' he => h.2 (List.mem_map.2 ⟨s, hs', by
      simpa using he⟩))]
  · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, not_and, not_not] at h
    obtain ⟨s, hs', rfl⟩ := List.mem_map.1 (h hx)
    exact hg s hs'

theorem sr2lnkrq_okZ (W : ℤ) (hW : 0 ≤ W) (np : ℕ) (ss : List Sr2lvkdrLS) (g : ℕ → ℤ) :
    sr2lkriOkL W 0 (sr2lnkrqZ np ss) g := by
  unfold sr2lnkrqZ
  generalize ((List.range np).filter fun x => x ∉ ss.map (·.o)) = xs
  induction xs generalizing g with
  | nil => trivial
  | cons a t ih => exact ⟨show ((0 : ℕ) : ℤ) ≤ W by simpa using hW, ih _⟩

theorem sr2lnkrq_TZ_aux : ∀ (xs : List ℕ) (g : ℕ → ℤ),
    sr2lkriTL 0 (xs.map fun x => Sr2lkriIns.cst x 0) g ≤ 10 * xs.length
  | [], _ => by simp [sr2lkriTL]
  | a :: t, g => by
    simp only [List.map_cons, sr2lkriTL, Sr2lkriIns.T, List.length_cons]
    have := sr2lnkrq_TZ_aux t (sr2lkriStep 0 (Sr2lkriIns.cst a 0) g)
    omega

theorem sr2lnkrq_TZ (np : ℕ) (ss : List Sr2lvkdrLS) (g : ℕ → ℤ) :
    sr2lkriTL 0 (sr2lnkrqZ np ss) g ≤ 10 * np := by
  unfold sr2lnkrqZ
  have hlen := List.length_filter_le (fun x => decide (x ∉ ss.map (·.o))) (List.range np)
  rw [List.length_range] at hlen
  have := sr2lnkrq_TZ_aux ((List.range np).filter fun x => x ∉ ss.map (·.o)) g
  omega

set_option maxHeartbeats 1000000 in
/-- **The param procedure meets** its contract, given the safety of the machine run at `G0`
under the word bound `Veng N`. -/
theorem sr2lnkrq_par_meets (S : Sr2NodeSpec) (L : Sr2LaySpec) {np : ℕ} {ss : List Sr2lvkdrLS}
    {l : List Sr2lkriIns} (hs : Sr2lnkrqShape L.nb np ss) (hl : ∀ i ∈ l, ∀ x ∈ i.offs, x < np)
    {m : ℕ} (har : Sr2Arity S m)
    {P : Program} {p iLam iLog iDiv iPow CL KL : ℕ} {needL : List ℕ → Need} {Veng : ℕ → ℕ}
    (hp : P[p]? = some (sr2lnkrqBody np ss l m iLam iLog iDiv iPow))
    (hlog : P[iLog]? = some srLog2Body) (hdiv : P[iDiv]? = some srDivNatBody)
    (hpow : P[iPow]? = some paPow2Body)
    (hlam : ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (OUT : ℕ) (μ : ℕ → ℤ),
      es.length = m → S.dom (es.map (srExchRate N)) → (needL [N]).Ok lim OUT dp →
      Meets lim P iLam dp ([(N : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
        (CL * (Nat.log2 N + es.sum + 2) ^ KL)
        (fun _ μ' => sr2lvkdqLamPost L N KL OUT es μ' ∧ ∀ a < OUT, μ' a = μ a))
    (hok : ∀ (N : ℕ) (es : List ℕ) (Wd : ℤ), S.dom (es.map (srExchRate N)) → (Veng N : ℤ) ≤ Wd →
      sr2lkriOkL Wd 0 l (sr2lnkrqG0 L ss N es))
    (lim : Limits) (dp N : ℕ) (es : List ℕ) (μ : ℕ → ℤ) (PB : ℕ)
    (hdom : S.dom (es.map (srExchRate N)))
    (hneed : (sr2lnkrqNeed np L.nb ss KL needL Veng [N]).Ok lim PB dp) :
    Meets lim P p dp ([(N : ℤ), (PB : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (sr2lnkrqT L np ss l m CL KL N es)
      (fun _ μ' => Seg μ' PB (sr2lnkrqPar L np ss l N es) ∧ ∀ a < PB, μ' a = μ a) := by
  have hm : es.length = m := by simpa using har _ hdom
  obtain ⟨hw, hc, hsw, hdp⟩ := hneed
  simp only [sr2lnkrqNeed, List.getD_cons_zero] at hw hc hdp
  set U := sr2lvkdqU KL N with hU
  have hU1 : 1 ≤ U := Nat.one_le_pow _ _ (by omega)
  have hnU : Nat.log2 N ≤ U := by
    have h1 : Nat.log2 N ≤ N := (Nat.log2_le_self N)
    have h2 : N + 2 ≤ U := by
      calc N + 2 = (N + 2) ^ 1 := (pow_one _).symm
        _ ≤ U := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hwl : ((sr2lnkrqWl ss U : ℕ) : ℤ) ≤ lim.word := le_trans (by push_cast; omega) hw
  have hss : ∀ s ∈ ss, s.c.length ≤ L.nb ∧ ((s.W U : ℕ) : ℤ) ≤ lim.word ∧ s.o < np := by
    intro s h
    have h1 : s.W U ≤ sr2lnkrqWl ss U :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := fun s => s.W U) h)
    exact ⟨hs.len s h, le_trans (by exact_mod_cast h1) hwl, hs.lt s h⟩
  refine Meets.of_body hp ?_
  unfold sr2lnkrqBody
  refine Ends.pieceThen (sr2lkrh_ends (nb := L.nb) (U := U) hlog hdiv hm ss
    (hlam lim (dp + 1) N es (PB + np) μ hm hdom ⟨le_trans (by push_cast; omega) hw, by omega, hsw,
      by omega⟩)
    (fun μ' h => sr2lvkdq_lamPost_tab h)
    (fun μ' h => (sr2lnkrq_linT_congr hs (sr2lvkdq_lamPost_lf h)).le) hss hU1 hnU
    (by omega) hsw (le_trans (by push_cast; omega) hw) (by omega))
    (fun σ h => ?_) (by unfold sr2lnkrqT; omega)
  obtain ⟨μ₁, hR, hkeep, hmem, hloc, -, -⟩ := h
  obtain ⟨loc, μ₂⟩ := σ
  simp only at hmem hloc
  subst hmem
  have hl1 : loc 1 = (PB : ℤ) := by rw [hloc 1 (by omega)]; simp [frame]
  have hlf := sr2lvkdq_lamPost_lf hR
  set g := sr2lkriG PB (sr2lvkdrLinMem PB (sr2lkrhLf (PB + np) μ₁) (Nat.log2 N) μ₁ ss) with hg
  have hgL : ∀ s ∈ ss, g s.o = sr2lnkrqG0 L ss N es s.o := by
    intro s h
    have e1 := sr2lvkdrLinMem_mem PB (sr2lkrhLf (PB + np) μ₁) (Nat.log2 N) ss μ₁ hs.nodup s h
    have e2 := sr2lvkdrLinMem_mem 0 (sr2lvkdqLf0 L N es) (Nat.log2 N) ss (fun _ => 0) hs.nodup s h
    simp only [Nat.zero_add] at e2
    simp only [hg, sr2lkriG, e1, sr2lnkrqG0, e2]
    rw [sr2lvkdq_val_congr L N es s (hs.p s h) (hs.q s h) (hs.len s h) hlf (sr2lvkdq_lf0 L N es)]
  have hZ := sr2lnkrq_runZ hs N es g hgL
  have hcong := sr2lkri_congr lim.word l hl hZ
  have hokG := hok N es lim.word hdom (le_trans (by push_cast; omega) hw)
  have hoffs : ∀ i ∈ sr2lnkrqZ np ss ++ l, ∀ x ∈ i.offs, x < np := by
    intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · exact sr2lnkrq_offs_Z np ss i hi
    · exact hl i hi
  have hsp : PB + np ≤ lim.space := by omega
  have hpz : (1 : ℕ) ≠ m + 8 := by omega
  have hOk : sr2lkriOkL lim.word PB (sr2lnkrqZ np ss ++ l)
      (sr2lvkdrLinMem PB (sr2lkrhLf (PB + np) μ₁) (Nat.log2 N) μ₁ ss) := by
    rw [sr2lkriOkL_shift, ← hg, sr2lkriOkL_append]
    exact ⟨sr2lnkrq_okZ _ (le_trans (by positivity) hsw) np ss g, hcong.1.mpr hokG⟩
  refine (sr2lkri_ends hdiv hpow hlog hpz hsp hsw (by omega) (sr2lnkrqZ np ss ++ l) loc _ hoffs
    hl1 hOk).mono ?_ fun σ hσ => ⟨fun i hi => ?_, fun a ha => ?_⟩
  · rw [sr2lkriTL_shift, ← hg, sr2lkriTL_append, hcong.2.1]
    have := sr2lnkrq_TZ np ss g
    unfold sr2lnkrqT; omega
  · rw [sr2lnkrqPar_length] at hi
    have e1 : σ.mem (PB + i) = sr2lkriG PB (sr2lkriRun PB (sr2lnkrqZ np ss ++ l)
        (sr2lvkdrLinMem PB (sr2lkrhLf (PB + np) μ₁) (Nat.log2 N) μ₁ ss)) i := by
      rw [hσ.1]
    rw [e1, sr2lkriRun_shift, ← hg]
    simp only [sr2lnkrqPar, List.getElem_ofFn]
    rw [sr2lkriRun_append]
    exact hcong.2.2 i hi
  · rw [hσ.1, sr2lkriRun_keep PB _ _ a (fun i _ => by omega),
      sr2lvkdrLinMem_not_mem PB _ _ _ μ₁ a (fun s _ => by omega)]
    exact hkeep a (by omega)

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
# W16(d) nested kind RAM: the param machine (`ModSr2LayNestedKindRamPm`)

Prefix `sr2lnkrm`. The block machine of the nested param procedure (generic procedure:
ModSr2LayNestedKindRamPq) and the generic loop lemmas (dot products, copy loop).

**Layout** (`M = 7 + nb`, `X = 39 + 2 nb`, `np = X + nX`):

    0 nd   1 rad   2 si   3 PA
    4 + j          Ns_j (linear form, j < nb)
    4 + nb + i     uncapped tile index i (linear form, i < 3)
    M + (0 ΣNs, 1 K, 2 t, 3 Kc, 4 eTag, 5 eFam, 6 ePA, 7 tmp, 8 t·eTag, 9 nTag, 10 t·eFam,
         11 nFam, 12 t·ePA, 13 t·nb, 14 nBlk, 15 nTag + nFam, 16–18 capped tile indices,
         19–31 reserved)
    M + 32 + j     ks_j (j < nb)
    X + …          extra linear forms (the estimator's exponents)

`eTag = Σ ks_j wTC_j`, `eFam = Σ ks_j wFB_j`, `ePA = Σ ks_j wPA_j` with program-constant
widths; `nTag = 2^{t eTag}`, `nFam = 2^{t eFam}`, `PA = 2^{t ePA}`, `nd = t nb Kc (nTag + nFam)`,
`si = ((i₀ (cap+1)) + i₁)(cap+1) + i₂`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Layout and machine -/

/-- Machine base. -/
def sr2lnkrmM (nb : ℕ) : ℕ := 7 + nb

/-- Start of the extra linear forms. -/
def sr2lnkrmX (nb : ℕ) : ℕ := 39 + 2 * nb

/-- Words of the param block. -/
def sr2lnkrmNp (nb nX : ℕ) : ℕ := sr2lnkrmX nb + nX

/-- A dot-product loop `acc += Σ_{j<J} g(A + j) c_j` (scratch `tmp`). -/
def sr2lnkrmDot (acc tmp A : ℕ) (c : ℕ → ℕ) (J : ℕ) : List Sr2lkriIns :=
  (List.range J).flatMap fun j => [.mulc tmp (A + j) (c j), .add acc acc tmp]

/-- The copy loop `g(O + j) = ⌈g(A + j) / g b⌉`. -/
def sr2lnkrmCd (O A b J : ℕ) : List Sr2lkriIns :=
  (List.range J).map fun j => .cdiv (O + j) (A + j) b

/-- The straight-line tail (`M` the machine base). -/
def sr2lnkrmTail (nb M rad cap : ℕ) : List Sr2lkriIns :=
  [.mul (M + 8) (M + 2) (M + 4), .pow2 (M + 9) (M + 8),
    .mul (M + 10) (M + 2) (M + 5), .pow2 (M + 11) (M + 10),
    .mul (M + 12) (M + 2) (M + 6), .pow2 3 (M + 12),
    .mulc (M + 13) (M + 2) nb, .mul (M + 14) (M + 13) (M + 3), .add (M + 15) (M + 9) (M + 11),
    .mul 0 (M + 14) (M + 15), .cst 1 rad,
    .minc (M + 16) (4 + nb) cap, .minc (M + 17) (5 + nb) cap, .minc (M + 18) (6 + nb) cap,
    .mulc 2 (M + 16) (cap + 1), .add 2 2 (M + 17), .mulc 2 2 (cap + 1), .add 2 2 (M + 18)]

/-- **The nested param machine.** -/
def sr2lnkrmL (nb K rad cap : ℕ) (wTC wFB wPA : ℕ → ℕ) : List Sr2lkriIns :=
  sr2lnkrmDot (sr2lnkrmM nb) (sr2lnkrmM nb + 7) 4 (fun _ => 1) nb ++
    [.cst (sr2lnkrmM nb + 1) K, .div (sr2lnkrmM nb + 2) (sr2lnkrmM nb) (sr2lnkrmM nb + 1)] ++
    sr2lnkrmCd (sr2lnkrmM nb + 32) 4 (sr2lnkrmM nb + 2) nb ++
    sr2lnkrmDot (sr2lnkrmM nb + 3) (sr2lnkrmM nb + 7) (sr2lnkrmM nb + 32) (fun _ => 1) nb ++
    sr2lnkrmDot (sr2lnkrmM nb + 4) (sr2lnkrmM nb + 7) (sr2lnkrmM nb + 32) wTC nb ++
    sr2lnkrmDot (sr2lnkrmM nb + 5) (sr2lnkrmM nb + 7) (sr2lnkrmM nb + 32) wFB nb ++
    sr2lnkrmDot (sr2lnkrmM nb + 6) (sr2lnkrmM nb + 7) (sr2lnkrmM nb + 32) wPA nb ++
    sr2lnkrmTail nb (sr2lnkrmM nb) rad cap

/-! ## 2. Offsets -/

theorem sr2lnkrm_offs_dot {D acc tmp A J : ℕ} {c : ℕ → ℕ} (h1 : acc < D) (h2 : tmp < D)
    (h3 : A + J ≤ D) : ∀ i ∈ sr2lnkrmDot acc tmp A c J, ∀ x ∈ i.offs, x < D := by
  intro i hi x hx
  simp only [sr2lnkrmDot, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hi
  obtain ⟨j, hj, rfl | rfl⟩ := hi <;>
    simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false] at hx <;> omega

theorem sr2lnkrm_offs_cd {D O A b J : ℕ} (h1 : O + J ≤ D) (h2 : A + J ≤ D) (h3 : b < D) :
    ∀ i ∈ sr2lnkrmCd O A b J, ∀ x ∈ i.offs, x < D := by
  intro i hi x hx
  simp only [sr2lnkrmCd, List.mem_map, List.mem_range] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false] at hx
  omega

theorem sr2lnkrm_offs (nb nX K rad cap : ℕ) (wTC wFB wPA : ℕ → ℕ) :
    ∀ i ∈ sr2lnkrmL nb K rad cap wTC wFB wPA, ∀ x ∈ i.offs, x < sr2lnkrmNp nb nX := by
  have hM : sr2lnkrmM nb + 32 + nb ≤ sr2lnkrmNp nb nX := by
    unfold sr2lnkrmM sr2lnkrmNp sr2lnkrmX; omega
  intro i hi
  simp only [sr2lnkrmL, List.mem_append] at hi
  rcases hi with ((((((hi | hi) | hi) | hi) | hi) | hi) | hi) | hi
  · exact sr2lnkrm_offs_dot (by omega) (by omega) (by unfold sr2lnkrmM at hM; omega) i hi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> intro x hx <;>
      simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false] at hx <;> omega
  · exact sr2lnkrm_offs_cd (by omega) (by unfold sr2lnkrmM at hM; omega) (by omega) i hi
  · exact sr2lnkrm_offs_dot (by omega) (by omega) (by omega) i hi
  · exact sr2lnkrm_offs_dot (by omega) (by omega) (by omega) i hi
  · exact sr2lnkrm_offs_dot (by omega) (by omega) (by omega) i hi
  · exact sr2lnkrm_offs_dot (by omega) (by omega) (by omega) i hi
  · intro x hx
    simp only [sr2lnkrmTail, List.mem_cons, List.not_mem_nil, or_false] at hi
    unfold sr2lnkrmM at hM
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
      simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false, sr2lnkrmM] at hx <;>
      omega

/-! ## 3. Generic loops -/

theorem sr2lnkrm_keep {l : List Sr2lkriIns} {x : ℕ} (h : ∀ i ∈ l, i.o ≠ x) (g : ℕ → ℤ) :
    sr2lkriRun 0 l g x = g x :=
  sr2lkriRun_keep 0 l g x (fun i hi => by simpa using h i hi)

theorem sr2lnkrm_dot_o {acc tmp A J : ℕ} {c : ℕ → ℕ} :
    ∀ i ∈ sr2lnkrmDot acc tmp A c J, i.o = acc ∨ i.o = tmp := by
  intro i hi
  simp only [sr2lnkrmDot, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hi
  obtain ⟨j, -, rfl | rfl⟩ := hi <;> simp [Sr2lkriIns.o]

theorem sr2lnkrm_cd_o {O A b J : ℕ} : ∀ i ∈ sr2lnkrmCd O A b J, ∃ j < J, i.o = O + j := by
  intro i hi
  simp only [sr2lnkrmCd, List.mem_map, List.mem_range] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  exact ⟨j, hj, rfl⟩

theorem sr2lnkrm_dot_succ (acc tmp A : ℕ) (c : ℕ → ℕ) (J : ℕ) :
    sr2lnkrmDot acc tmp A c (J + 1) =
      sr2lnkrmDot acc tmp A c J ++ [.mulc tmp (A + J) (c J), .add acc acc tmp] := by
  simp [sr2lnkrmDot, List.range_succ, List.flatMap_append]

/-- **The dot loop**: the accumulator gains `Σ g(A + j) c_j`; other cells but `tmp` keep. -/
theorem sr2lnkrm_dot_run {acc tmp A : ℕ} (c : ℕ → ℕ) (hat : acc ≠ tmp) :
    ∀ (J : ℕ), (∀ j < J, A + j ≠ acc ∧ A + j ≠ tmp) → ∀ (g : ℕ → ℤ),
      sr2lkriRun 0 (sr2lnkrmDot acc tmp A c J) g acc =
        g acc + ∑ j ∈ range J, g (A + j) * c j
  | 0, _, g => by simp [sr2lnkrmDot, sr2lkriRun]
  | J + 1, hJ, g => by
    rw [sr2lnkrm_dot_succ, sr2lkriRun_append, sum_range_succ]
    have ih := sr2lnkrm_dot_run c hat J (fun j hj => hJ j (by omega)) g
    have hA : sr2lkriRun 0 (sr2lnkrmDot acc tmp A c J) g (A + J) = g (A + J) :=
      sr2lnkrm_keep (fun i hi => by
        rcases sr2lnkrm_dot_o i hi with h | h <;> rw [h]
        · exact (hJ J (by omega)).1.symm
        · exact (hJ J (by omega)).2.symm) g
    generalize sr2lkriRun 0 (sr2lnkrmDot acc tmp A c J) g = g' at ih hA
    simp only [sr2lkriRun, sr2lkriStep, sr2lkriG, Sr2lkriIns.o, Sr2lkriIns.val, Nat.zero_add]
    rw [Function.update_self, Function.update_of_ne hat, Function.update_self]
    rw [ih, hA]
    ring

theorem sr2lnkrm_dot_keep {acc tmp A J : ℕ} {c : ℕ → ℕ} {x : ℕ} (h1 : x ≠ acc) (h2 : x ≠ tmp)
    (g : ℕ → ℤ) : sr2lkriRun 0 (sr2lnkrmDot acc tmp A c J) g x = g x :=
  sr2lnkrm_keep (fun i hi => by rcases sr2lnkrm_dot_o i hi with h | h <;> rw [h] <;> omega) g

/-- **Safety of the dot loop**: nonnegative cells and a final value within the word. -/
theorem sr2lnkrm_dot_ok {acc tmp A : ℕ} (c : ℕ → ℕ) (hat : acc ≠ tmp) (W : ℤ) :
    ∀ (J : ℕ), (∀ j < J, A + j ≠ acc ∧ A + j ≠ tmp) → ∀ (g : ℕ → ℤ), 0 ≤ g acc →
      (∀ j < J, 0 ≤ g (A + j)) → (∀ j < J, (c j : ℤ) ≤ W) →
      g acc + ∑ j ∈ range J, g (A + j) * c j ≤ W →
      sr2lkriOkL W 0 (sr2lnkrmDot acc tmp A c J) g
  | 0, _, g, _, _, _, _ => by simp [sr2lnkrmDot, sr2lkriOkL]
  | J + 1, hJ, g, h0, hpos, hc, hW => by
    rw [sr2lnkrm_dot_succ, sr2lkriOkL_append]
    have hs : ∀ j ∈ range (J + 1), 0 ≤ g (A + j) * (c j : ℤ) := fun j hj =>
      mul_nonneg (hpos j (mem_range.1 hj)) (by positivity)
    rw [sum_range_succ] at hW
    have hsJ : 0 ≤ ∑ j ∈ range J, g (A + j) * (c j : ℤ) :=
      sum_nonneg fun j hj => hs j (mem_range.2 (by have := mem_range.1 hj; omega))
    have hlast : 0 ≤ g (A + J) * (c J : ℤ) := hs J (mem_range.2 (by omega))
    refine ⟨sr2lnkrm_dot_ok c hat W J (fun j hj => hJ j (by omega)) g h0
      (fun j hj => hpos j (by omega)) (fun j hj => hc j (by omega)) (by linarith), ?_⟩
    have ih := sr2lnkrm_dot_run c hat J (fun j hj => hJ j (by omega)) g
    have hA : sr2lkriRun 0 (sr2lnkrmDot acc tmp A c J) g (A + J) = g (A + J) :=
      sr2lnkrm_keep (fun i hi => by
        rcases sr2lnkrm_dot_o i hi with h | h <;> rw [h]
        · exact (hJ J (by omega)).1.symm
        · exact (hJ J (by omega)).2.symm) g
    generalize sr2lkriRun 0 (sr2lnkrmDot acc tmp A c J) g = g' at ih hA
    simp only [sr2lkriOkL, sr2lkriStep, sr2lkriG, Sr2lkriIns.o, Sr2lkriIns.Ok,
      Sr2lkriIns.val, Nat.zero_add, and_true]
    rw [Function.update_self, Function.update_of_ne hat, ih, hA]
    refine ⟨⟨hc J (by omega), ?_⟩, ?_⟩
    · rw [abs_of_nonneg hlast]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith

theorem sr2lnkrm_dot_T (acc tmp A : ℕ) (c : ℕ → ℕ) : ∀ (J : ℕ) (g : ℕ → ℤ),
    sr2lkriTL 0 (sr2lnkrmDot acc tmp A c J) g = 35 * J
  | 0, g => by simp [sr2lnkrmDot, sr2lkriTL]
  | J + 1, g => by
    rw [sr2lnkrm_dot_succ, sr2lkriTL_append, sr2lnkrm_dot_T acc tmp A c J g]
    simp only [sr2lkriTL, Sr2lkriIns.T]
    ring

theorem sr2lnkrm_cd_succ (O A b J : ℕ) :
    sr2lnkrmCd O A b (J + 1) = sr2lnkrmCd O A b J ++ [.cdiv (O + J) (A + J) b] := by
  simp [sr2lnkrmCd, List.range_succ]

/-- The value of a copy. -/
def sr2lnkrmCv (a b : ℤ) : ℤ := (((a.toNat + b.toNat - 1) / b.toNat : ℕ) : ℤ)

/-- **The copy loop**: `g(O + j) = ⌈g(A + j)/g b⌉` for `j < J`; other cells keep. -/
theorem sr2lnkrm_cd_run {O A b : ℕ} (hb : ∀ j, O + j ≠ b) :
    ∀ (J : ℕ), A + J ≤ O → ∀ (g : ℕ → ℤ),
      (∀ j < J, sr2lkriRun 0 (sr2lnkrmCd O A b J) g (O + j) = sr2lnkrmCv (g (A + j)) (g b)) ∧
      ∀ x, (∀ j < J, x ≠ O + j) → sr2lkriRun 0 (sr2lnkrmCd O A b J) g x = g x
  | 0, _, g => ⟨fun j hj => absurd hj (by omega), fun x _ => rfl⟩
  | J + 1, hJ, g => by
    obtain ⟨ih1, ih2⟩ := sr2lnkrm_cd_run (A := A) hb J (by omega) g
    rw [sr2lnkrm_cd_succ]
    simp only [sr2lkriRun_append, sr2lkriRun, sr2lkriStep, sr2lkriG, Sr2lkriIns.o,
      Sr2lkriIns.val, Nat.zero_add]
    have eA := ih2 (A + J) (fun (j : ℕ) (_ : j < J) => by omega)
    have eb := ih2 b (fun j _ => (hb j).symm)
    refine ⟨fun j hj => ?_, fun x hx => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [Function.update_of_ne (by omega), ih1 j hj]
      · rw [Function.update_self, eA, eb]; rfl
    · rw [Function.update_of_ne (hx J (by omega)), ih2 x (fun j hj => hx j (by omega))]

theorem sr2lnkrm_cd_ok {O A b : ℕ} (hb : ∀ j, O + j ≠ b) (W : ℤ) :
    ∀ (J : ℕ), A + J ≤ O → ∀ (g : ℕ → ℤ), 0 ≤ g b → (∀ j < J, 0 ≤ g (A + j) ∧ g (A + j) + 2 * g b + 1 ≤ W) →
      sr2lkriOkL W 0 (sr2lnkrmCd O A b J) g
  | 0, _, _, _, _ => by simp [sr2lnkrmCd, sr2lkriOkL]
  | J + 1, hJ, g, h0, h => by
    rw [sr2lnkrm_cd_succ, sr2lkriOkL_append]
    refine ⟨sr2lnkrm_cd_ok (A := A) hb W J (by omega) g h0 fun j hj => h j (by omega), ?_⟩
    have ih2 := (sr2lnkrm_cd_run (A := A) hb J (by omega) g).2
    simp only [sr2lkriOkL, Sr2lkriIns.Ok, sr2lkriG, Nat.zero_add, and_true]
    rw [ih2 (A + J) (fun (j : ℕ) (_ : j < J) => by omega), ih2 b (fun j _ => (hb j).symm)]
    exact ⟨(h J (by omega)).1, h0, (h J (by omega)).2⟩

theorem sr2lnkrm_cd_T {O A b : ℕ} (hb : ∀ j, O + j ≠ b) :
    ∀ (J : ℕ), A + J ≤ O → ∀ (g : ℕ → ℤ), sr2lkriTL 0 (sr2lnkrmCd O A b J) g =
      ∑ j ∈ range J, (40 + srDivNatSteps ((g (A + j)).toNat + (g b).toNat - 1) (g b).toNat)
  | 0, _, _ => by simp [sr2lnkrmCd, sr2lkriTL]
  | J + 1, hJ, g => by
    rw [sr2lnkrm_cd_succ, sr2lkriTL_append, sr2lnkrm_cd_T (A := A) hb J (by omega) g, sum_range_succ]
    have ih2 := (sr2lnkrm_cd_run (A := A) hb J (by omega) g).2
    simp only [sr2lkriTL, Sr2lkriIns.T, sr2lkriG, Nat.zero_add, add_zero]
    rw [ih2 (A + J) (fun (j : ℕ) (_ : j < J) => by omega), ih2 b (fun j _ => (hb j).symm)]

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
# W16(d) nested kind RAM: values of the param machine (`ModSr2LayNestedKindRamPv`)

Prefix `sr2lnkrv`. The cells after the run of `sr2lnkrmL` (ModSr2LayNestedKindRamPm) from a
block `g0` whose accumulators `M, M+3 … M+6` are `0`, in terms of the linear-form cells `g0`:
`sr2lnkrv_out`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lnkrv_step_eq {i : Sr2lkriIns} {x : ℕ} (h : x = i.o) (g : ℕ → ℤ) :
    sr2lkriStep 0 i g x = i.val g := by
  subst h; simp [sr2lkriStep]

theorem sr2lnkrv_step_ne {i : Sr2lkriIns} {x : ℕ} (h : x ≠ i.o) (g : ℕ → ℤ) :
    sr2lkriStep 0 i g x = g x := by
  simp [sr2lkriStep, Function.update_of_ne h]

/-- Lazy evaluation of a straight-line run at a cell. -/
macro "sr2lnkrv_ev" : tactic => `(tactic| (
  simp only [sr2lkriRun]
  repeat (first
    | (rw [sr2lnkrv_step_eq (by rfl)]; simp only [Sr2lkriIns.val])
    | (rw [sr2lnkrv_step_ne (by simp only [Sr2lkriIns.o, sr2lnkrmM]; omega)]))))

section Vals

variable (nb K : ℕ) (wTC wFB wPA : ℕ → ℕ) (g0 : ℕ → ℤ)

/-- `Σ Ns`. -/
def sr2lnkrvT : ℤ := ∑ j ∈ range nb, g0 (4 + j)
/-- The repetitions `t = ⌊Σ Ns / K⌋`. -/
def sr2lnkrvt : ℕ := (sr2lnkrvT nb g0).toNat / K
/-- The copies. -/
def sr2lnkrvKs (j : ℕ) : ℤ := sr2lnkrmCv (g0 (4 + j)) (sr2lnkrvt nb K g0)
/-- A weighted sum of the copies. -/
def sr2lnkrvW (w : ℕ → ℕ) : ℤ := ∑ j ∈ range nb, sr2lnkrvKs nb K g0 j * w j

end Vals

/-- The machine before its tail. -/
def sr2lnkrvHd (nb K : ℕ) (wTC wFB wPA : ℕ → ℕ) : List Sr2lkriIns :=
  sr2lnkrmDot (sr2lnkrmM nb) (sr2lnkrmM nb + 7) 4 (fun _ => 1) nb ++
    [.cst (sr2lnkrmM nb + 1) K, .div (sr2lnkrmM nb + 2) (sr2lnkrmM nb) (sr2lnkrmM nb + 1)] ++
    sr2lnkrmCd (sr2lnkrmM nb + 32) 4 (sr2lnkrmM nb + 2) nb ++
    sr2lnkrmDot (sr2lnkrmM nb + 3) (sr2lnkrmM nb + 7) (sr2lnkrmM nb + 32) (fun _ => 1) nb ++
    sr2lnkrmDot (sr2lnkrmM nb + 4) (sr2lnkrmM nb + 7) (sr2lnkrmM nb + 32) wTC nb ++
    sr2lnkrmDot (sr2lnkrmM nb + 5) (sr2lnkrmM nb + 7) (sr2lnkrmM nb + 32) wFB nb ++
    sr2lnkrmDot (sr2lnkrmM nb + 6) (sr2lnkrmM nb + 7) (sr2lnkrmM nb + 32) wPA nb

theorem sr2lnkrv_L_eq (nb K rad cap : ℕ) (wTC wFB wPA : ℕ → ℕ) :
    sr2lnkrmL nb K rad cap wTC wFB wPA =
      sr2lnkrvHd nb K wTC wFB wPA ++ sr2lnkrmTail nb (sr2lnkrmM nb) rad cap := rfl

/-- The accumulators start at `0`. -/
def Sr2lnkrvZ (nb : ℕ) (g0 : ℕ → ℤ) : Prop :=
  ∀ r ∈ [0, 3, 4, 5, 6], g0 (sr2lnkrmM nb + r) = 0

/-- The facts after the head of the machine. -/
structure Sr2lnkrvHdOut (nb K : ℕ) (wTC wFB wPA : ℕ → ℕ) (g0 g : ℕ → ℤ) : Prop where
  t : g (sr2lnkrmM nb + 2) = (sr2lnkrvt nb K g0 : ℤ)
  kc : g (sr2lnkrmM nb + 3) = sr2lnkrvW nb K g0 fun _ => 1
  tc : g (sr2lnkrmM nb + 4) = sr2lnkrvW nb K g0 wTC
  fb : g (sr2lnkrmM nb + 5) = sr2lnkrvW nb K g0 wFB
  pa : g (sr2lnkrmM nb + 6) = sr2lnkrvW nb K g0 wPA
  ks : ∀ j < nb, g (sr2lnkrmM nb + 32 + j) = sr2lnkrvKs nb K g0 j
  low : ∀ x < sr2lnkrmM nb, g x = g0 x
  high : ∀ x, sr2lnkrmM nb + 32 + nb ≤ x → g x = g0 x

set_option maxHeartbeats 1000000 in
theorem sr2lnkrv_hd (nb K : ℕ) (wTC wFB wPA : ℕ → ℕ) (g0 : ℕ → ℤ) (hz : Sr2lnkrvZ nb g0) :
    Sr2lnkrvHdOut nb K wTC wFB wPA g0 (sr2lkriRun 0 (sr2lnkrvHd nb K wTC wFB wPA) g0) := by
  set M := sr2lnkrmM nb with hM
  simp only [Sr2lnkrvZ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hz
  obtain ⟨z0, z3, z4, z5, z6⟩ := hz
  simp only [Nat.add_zero] at z0
  unfold sr2lnkrvHd
  simp only [sr2lkriRun_append]
  -- phase 1: Σ Ns
  set g1 := sr2lkriRun 0 (sr2lnkrmDot M (M + 7) 4 (fun _ => 1) nb) g0 with hg1
  have hMb : M = 7 + nb := rfl
  have g1M : g1 M = sr2lnkrvT nb g0 := by
    rw [hg1, sr2lnkrm_dot_run _ (by omega) nb (fun j hj => ⟨by omega, by omega⟩), z0]
    simp [sr2lnkrvT]
  have g1k : ∀ x, x ≠ M → x ≠ M + 7 → g1 x = g0 x := fun x h1 h2 =>
    sr2lnkrm_dot_keep h1 h2 g0
  -- phase 2: K, t
  set g2 := sr2lkriRun 0 [.cst (M + 1) K, .div (M + 2) M (M + 1)] g1 with hg2
  have g2t : g2 (M + 2) = (sr2lnkrvt nb K g0 : ℤ) := by
    rw [hg2]; sr2lnkrv_ev; rw [g1M]; simp [sr2lnkrvt]
  have g2k : ∀ x, x ≠ M + 1 → x ≠ M + 2 → g2 x = g1 x := fun x h1 h2 => by
    rw [hg2]; sr2lnkrv_ev
  -- phase 3: copies
  set g3 := sr2lkriRun 0 (sr2lnkrmCd (M + 32) 4 (M + 2) nb) g2 with hg3
  have hcd := sr2lnkrm_cd_run (O := M + 32) (A := 4) (b := M + 2) (fun j => by omega)
    nb (by omega) g2
  have g3ks : ∀ j < nb, g3 (M + 32 + j) = sr2lnkrvKs nb K g0 j := by
    intro j hj
    rw [hg3, hcd.1 j hj, g2t, g2k _ (by omega) (by omega), g1k _ (by omega) (by omega)]
    rfl
  have g3k : ∀ x, (∀ j < nb, x ≠ M + 32 + j) → g3 x = g2 x := fun x hx => hcd.2 x hx
  -- the four dot loops read the copies
  have hdot : ∀ (acc : ℕ) (w : ℕ → ℕ) (g : ℕ → ℤ), acc < M + 7 → M ≤ acc →
      (∀ j < nb, g (M + 32 + j) = sr2lnkrvKs nb K g0 j) →
      sr2lkriRun 0 (sr2lnkrmDot acc (M + 7) (M + 32) w nb) g acc =
        g acc + sr2lnkrvW nb K g0 w := by
    intro acc w g h1 h2 hg
    rw [sr2lnkrm_dot_run _ (by omega) nb (fun j hj => ⟨by omega, by omega⟩)]
    unfold sr2lnkrvW
    congr 1
    exact sum_congr rfl fun j hj => by rw [hg j (mem_range.1 hj)]
  have hkeep : ∀ (acc : ℕ) (w : ℕ → ℕ) (g : ℕ → ℤ) (x : ℕ), x ≠ acc → x ≠ M + 7 →
      sr2lkriRun 0 (sr2lnkrmDot acc (M + 7) (M + 32) w nb) g x = g x :=
    fun acc w g x h1 h2 => sr2lnkrm_dot_keep h1 h2 g
  set g4 := sr2lkriRun 0 (sr2lnkrmDot (M + 3) (M + 7) (M + 32) (fun _ => 1) nb) g3 with hg4
  set g5 := sr2lkriRun 0 (sr2lnkrmDot (M + 4) (M + 7) (M + 32) wTC nb) g4 with hg5
  set g6 := sr2lkriRun 0 (sr2lnkrmDot (M + 5) (M + 7) (M + 32) wFB nb) g5 with hg6
  set g7 := sr2lkriRun 0 (sr2lnkrmDot (M + 6) (M + 7) (M + 32) wPA nb) g6 with hg7
  -- cells below `M + 7` that phases 1–3 do not touch
  have h3low : ∀ x, x ≠ M → x ≠ M + 1 → x ≠ M + 2 → x ≠ M + 7 → x < M + 32 → g3 x = g0 x :=
    fun x a b c e d => by
    rw [g3k x (fun j _ => by omega), g2k x b c, g1k x a e]
  have k4 : ∀ j < nb, g4 (M + 32 + j) = sr2lnkrvKs nb K g0 j := fun j hj => by
    rw [hg4, hkeep _ _ _ _ (by omega) (by omega), g3ks j hj]
  have k5 : ∀ j < nb, g5 (M + 32 + j) = sr2lnkrvKs nb K g0 j := fun j hj => by
    rw [hg5, hkeep _ _ _ _ (by omega) (by omega), k4 j hj]
  have k6 : ∀ j < nb, g6 (M + 32 + j) = sr2lnkrvKs nb K g0 j := fun j hj => by
    rw [hg6, hkeep _ _ _ _ (by omega) (by omega), k5 j hj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hg7, hkeep _ _ _ _ (by omega) (by omega), hg6, hkeep _ _ _ _ (by omega) (by omega),
      hg5, hkeep _ _ _ _ (by omega) (by omega), hg4, hkeep _ _ _ _ (by omega) (by omega),
      g3k _ (fun j _ => by omega), g2t]
  · rw [hg7, hkeep _ _ _ _ (by omega) (by omega), hg6, hkeep _ _ _ _ (by omega) (by omega),
      hg5, hkeep _ _ _ _ (by omega) (by omega), hg4, hdot _ _ _ (by omega) (by omega) g3ks,
      h3low _ (by omega) (by omega) (by omega) (by omega) (by omega), z3, zero_add]
  · rw [hg7, hkeep _ _ _ _ (by omega) (by omega), hg6, hkeep _ _ _ _ (by omega) (by omega),
      hg5, hdot _ _ _ (by omega) (by omega) k4, hg4, hkeep _ _ _ _ (by omega) (by omega),
      h3low _ (by omega) (by omega) (by omega) (by omega) (by omega), z4, zero_add]
  · rw [hg7, hkeep _ _ _ _ (by omega) (by omega), hg6, hdot _ _ _ (by omega) (by omega) k5,
      hg5, hkeep _ _ _ _ (by omega) (by omega), hg4, hkeep _ _ _ _ (by omega) (by omega),
      h3low _ (by omega) (by omega) (by omega) (by omega) (by omega), z5, zero_add]
  · rw [hg7, hdot _ _ _ (by omega) (by omega) k6, hg6, hkeep _ _ _ _ (by omega) (by omega),
      hg5, hkeep _ _ _ _ (by omega) (by omega), hg4, hkeep _ _ _ _ (by omega) (by omega),
      h3low _ (by omega) (by omega) (by omega) (by omega) (by omega), z6, zero_add]
  · intro j hj
    rw [hg7, hkeep _ _ _ _ (by omega) (by omega), k6 j hj]
  · intro x hx
    rw [hg7, hkeep _ _ _ _ (by omega) (by omega), hg6, hkeep _ _ _ _ (by omega) (by omega),
      hg5, hkeep _ _ _ _ (by omega) (by omega), hg4, hkeep _ _ _ _ (by omega) (by omega),
      h3low _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  · intro x hx
    rw [hg7, hkeep _ _ _ _ (by omega) (by omega), hg6, hkeep _ _ _ _ (by omega) (by omega),
      hg5, hkeep _ _ _ _ (by omega) (by omega), hg4, hkeep _ _ _ _ (by omega) (by omega),
      g3k x (fun j _ => by omega), g2k x (by omega) (by omega), g1k x (by omega) (by omega)]

/-- The capped tile index. -/
def sr2lnkrvIx (cap : ℕ) (a : ℤ) : ℤ := min a cap

/-- **The cells after the machine.** -/
structure Sr2lnkrvOut (nb K rad cap : ℕ) (wTC wFB wPA : ℕ → ℕ) (g0 g : ℕ → ℤ) : Prop where
  nd : g 0 = (sr2lnkrvt nb K g0 : ℤ) * nb * sr2lnkrvW nb K g0 (fun _ => 1) *
    (((2 ^ ((sr2lnkrvt nb K g0 : ℤ) * sr2lnkrvW nb K g0 wTC).toNat : ℕ) : ℤ) +
      ((2 ^ ((sr2lnkrvt nb K g0 : ℤ) * sr2lnkrvW nb K g0 wFB).toNat : ℕ) : ℤ))
  rad : g 1 = rad
  si : g 2 = (sr2lnkrvIx cap (g0 (4 + nb)) * (cap + 1) + sr2lnkrvIx cap (g0 (5 + nb))) *
    (cap + 1) + sr2lnkrvIx cap (g0 (6 + nb))
  pa : g 3 = ((2 ^ ((sr2lnkrvt nb K g0 : ℤ) * sr2lnkrvW nb K g0 wPA).toNat : ℕ) : ℤ)
  t : g (sr2lnkrmM nb + 2) = (sr2lnkrvt nb K g0 : ℤ)
  kc : g (sr2lnkrmM nb + 3) = sr2lnkrvW nb K g0 fun _ => 1
  ntag : g (sr2lnkrmM nb + 9) =
    ((2 ^ ((sr2lnkrvt nb K g0 : ℤ) * sr2lnkrvW nb K g0 wTC).toNat : ℕ) : ℤ)
  nfam : g (sr2lnkrmM nb + 11) =
    ((2 ^ ((sr2lnkrvt nb K g0 : ℤ) * sr2lnkrvW nb K g0 wFB).toNat : ℕ) : ℤ)
  nblk : g (sr2lnkrmM nb + 14) =
    (sr2lnkrvt nb K g0 : ℤ) * nb * sr2lnkrvW nb K g0 (fun _ => 1)
  ks : ∀ j < nb, g (sr2lnkrmM nb + 32 + j) = sr2lnkrvKs nb K g0 j
  high : ∀ x, sr2lnkrmM nb + 32 + nb ≤ x → g x = g0 x

set_option maxHeartbeats 2000000 in
/-- **The values of the param machine.** -/
theorem sr2lnkrv_out (nb K rad cap : ℕ) (wTC wFB wPA : ℕ → ℕ) (g0 : ℕ → ℤ)
    (hz : Sr2lnkrvZ nb g0) :
    Sr2lnkrvOut nb K rad cap wTC wFB wPA g0
      (sr2lkriRun 0 (sr2lnkrmL nb K rad cap wTC wFB wPA) g0) := by
  have H := sr2lnkrv_hd nb K wTC wFB wPA g0 hz
  rw [sr2lnkrv_L_eq, sr2lkriRun_append]
  generalize sr2lkriRun 0 (sr2lnkrvHd nb K wTC wFB wPA) g0 = g at H
  obtain ⟨ht, hkc, htc, hfb, hpa, hks, hlow, hhigh⟩ := H
  have l4 : g (4 + nb) = g0 (4 + nb) := hlow _ (by unfold sr2lnkrmM; omega)
  have l5 : g (5 + nb) = g0 (5 + nb) := hlow _ (by unfold sr2lnkrmM; omega)
  have l6 : g (6 + nb) = g0 (6 + nb) := hlow _ (by unfold sr2lnkrmM; omega)
  unfold sr2lnkrmTail
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · sr2lnkrv_ev
    rw [ht, htc, hfb, hkc]
  · sr2lnkrv_ev
  · sr2lnkrv_ev
    rw [l4, l5, l6]
    simp only [sr2lnkrvIx]
    push_cast; ring
  · sr2lnkrv_ev
    rw [ht, hpa]
  · sr2lnkrv_ev
    exact ht
  · sr2lnkrv_ev
    exact hkc
  · sr2lnkrv_ev
    rw [ht, htc]
  · sr2lnkrv_ev
    rw [ht, hfb]
  · sr2lnkrv_ev
    rw [ht, hkc]
  · intro j hj
    sr2lnkrv_ev
    exact hks j hj
  · intro x hx
    sr2lnkrv_ev
    exact hhigh x hx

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
# W16(d) nested kind RAM: safety and time of the param machine (`ModSr2LayNestedKindRamPs`)

Prefix `sr2lnkro`. The run of `sr2lnkrmL` (ModSr2LayNestedKindRamPm) is safe under the word bound
`sr2lnkroW` and takes at most `sr2lnkroT` steps, once the `Ns` cells are in `[0, B]`, the tile
cells are `≥ 0` and the widths are `≤ wm` (`sr2lnkro_ok`, `sr2lnkro_T`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- Read the cells of a straight-line run (no leading `sr2lkriRun` unfolding). -/
macro "sr2lnkro_ev" : tactic => `(tactic| (
  repeat (first
    | (rw [sr2lnkrv_step_eq (by rfl)]; simp only [Sr2lkriIns.val])
    | (rw [sr2lnkrv_step_ne (by simp only [Sr2lkriIns.o, sr2lnkrmM]; omega)]))))

/-! ## 1. The tail -/

/-- The word requirement of the tail. -/
def sr2lnkroWt (nb rad cap E Q : ℕ) : ℕ := rad + (cap + 2) ^ 3 + (Q + 1) * 2 ^ (E + 2) + E + nb + 4

theorem sr2lnkro_pow_le {x : ℤ} {E : ℕ} (h0 : 0 ≤ x) (h : x ≤ E) :
    (2 : ℤ) ^ x.toNat ≤ 2 ^ E := by
  have : x.toNat ≤ E := by omega
  exact pow_le_pow_right₀ (by norm_num) this


set_option maxHeartbeats 4000000 in
/-- **Safety of the tail.** -/
theorem sr2lnkro_tail_ok (nb rad cap : ℕ) (g : ℕ → ℤ) {Wd : ℤ} {T Kc a4 a5 a6 s0 s1 s2 : ℤ}
    {E Q : ℕ} (e2 : g (sr2lnkrmM nb + 2) = T) (e3 : g (sr2lnkrmM nb + 3) = Kc)
    (e4 : g (sr2lnkrmM nb + 4) = a4) (e5 : g (sr2lnkrmM nb + 5) = a5)
    (e6 : g (sr2lnkrmM nb + 6) = a6) (f0 : g (4 + nb) = s0) (f1 : g (5 + nb) = s1)
    (f2 : g (6 + nb) = s2) (hT : 0 ≤ T) (hKc : 0 ≤ Kc)
    (h4 : 0 ≤ T * a4 ∧ T * a4 ≤ E) (h5 : 0 ≤ T * a5 ∧ T * a5 ≤ E) (h6 : 0 ≤ T * a6 ∧ T * a6 ≤ E)
    (hs0 : 0 ≤ s0) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (hTn : T * nb ≤ Q) (hTK : T * nb * Kc ≤ Q)
    (hW : (sr2lnkroWt nb rad cap E Q : ℤ) ≤ Wd) :
    sr2lkriOkL Wd 0 (sr2lnkrmTail nb (sr2lnkrmM nb) rad cap) g := by
  unfold sr2lnkroWt at hW
  push_cast at hW
  have hE2 : (2 : ℤ) ^ E ≥ 1 := one_le_pow₀ (by norm_num)
  have hE4 : (2 : ℤ) ^ (E + 2) = 4 * 2 ^ E := by ring
  rw [hE4] at hW
  have hQ0 : (0 : ℤ) ≤ Q := by positivity
  have hc0 : (0 : ℤ) ≤ cap := by positivity
  have hcap3 : ((cap : ℤ) + 2) ^ 3 ≥ ((cap : ℤ) * (cap + 1) + cap) * (cap + 1) + cap := by nlinarith
  have hp4 := sr2lnkro_pow_le h4.1 h4.2
  have hp5 := sr2lnkro_pow_le h5.1 h5.2
  have hp6 := sr2lnkro_pow_le h6.1 h6.2
  have hq4 : (0 : ℤ) ≤ (2 : ℤ) ^ (T * a4).toNat := by positivity
  have hq5 : (0 : ℤ) ≤ (2 : ℤ) ^ (T * a5).toNat := by positivity
  have hq6 : (0 : ℤ) ≤ (2 : ℤ) ^ (T * a6).toNat := by positivity
  have t4 : (((T * a4).toNat : ℕ) : ℤ) = T * a4 := Int.toNat_of_nonneg h4.1
  have t5 : (((T * a5).toNat : ℕ) : ℤ) = T * a5 := Int.toNat_of_nonneg h5.1
  have t6 : (((T * a6).toNat : ℕ) : ℤ) = T * a6 := Int.toNat_of_nonneg h6.1
  have hTn0 : 0 ≤ T * nb := by positivity
  have hTK0 : 0 ≤ T * nb * Kc := by positivity
  have hnd : T * nb * Kc * ((2 : ℤ) ^ (T * a4).toNat + (2 : ℤ) ^ (T * a5).toNat) ≤
      Q * (2 * 2 ^ E) := by
    have : (2 : ℤ) ^ (T * a4).toNat + (2 : ℤ) ^ (T * a5).toNat ≤ 2 * 2 ^ E := by
      linarith
    calc T * nb * Kc * ((2 : ℤ) ^ (T * a4).toNat + (2 : ℤ) ^ (T * a5).toNat)
        ≤ Q * ((2 : ℤ) ^ (T * a4).toNat + (2 : ℤ) ^ (T * a5).toNat) :=
          mul_le_mul_of_nonneg_right hTK (by positivity)
      _ ≤ Q * (2 * 2 ^ E) := mul_le_mul_of_nonneg_left this hQ0
  have m0 : 0 ≤ min s0 (cap : ℤ) := le_min hs0 hc0
  have m1 : 0 ≤ min s1 (cap : ℤ) := le_min hs1 hc0
  have m2 : 0 ≤ min s2 (cap : ℤ) := le_min hs2 hc0
  have n0 : min s0 (cap : ℤ) ≤ cap := min_le_right _ _
  have n1 : min s1 (cap : ℤ) ≤ cap := min_le_right _ _
  have n2 : min s2 (cap : ℤ) ≤ cap := min_le_right _ _
  have v15 : 0 ≤ min s0 (cap : ℤ) * (cap + 1) ∧ min s0 (cap : ℤ) * (cap + 1) ≤ cap * (cap + 1) :=
    ⟨by positivity, by nlinarith⟩
  unfold sr2lnkrmTail
  simp only [sr2lkriOkL]
  unfold sr2lkriG
  simp only [Nat.zero_add, Sr2lkriIns.Ok]
  sr2lnkro_ev
  simp only [e2, e3, e4, e5, e6, f0, f1, f2]
  push_cast
  have c3 : ((cap : ℤ) * (cap + 1) + cap) * (cap + 1) + cap ≤ Wd := by nlinarith
  have pq : (0 : ℤ) ≤ ((Q : ℤ) + 1) * (4 * 2 ^ E) := by positivity
  have pc : (0 : ℤ) ≤ ((cap : ℤ) + 2) ^ 3 := by positivity
  have pE : (0 : ℤ) ≤ (E : ℤ) := by positivity
  have v16 : 0 ≤ min s0 (cap : ℤ) * (cap + 1) + min s1 cap ∧
      min s0 (cap : ℤ) * (cap + 1) + min s1 cap ≤ cap * (cap + 1) + cap := ⟨by linarith, by linarith⟩
  have v17 : 0 ≤ (min s0 (cap : ℤ) * (cap + 1) + min s1 cap) * (cap + 1) ∧
      (min s0 (cap : ℤ) * (cap + 1) + min s1 cap) * (cap + 1) ≤ (cap * (cap + 1) + cap) * (cap + 1) :=
    ⟨by positivity, mul_le_mul_of_nonneg_right v16.2 (by positivity)⟩
  refine ⟨?_, ⟨h4.1, ?_⟩, ?_, ⟨h5.1, ?_⟩, ?_, ⟨h6.1, ?_⟩, ⟨by linarith, ?_⟩, ?_, ?_, ?_,
    by linarith, by nlinarith, by nlinarith, by nlinarith, ⟨by nlinarith, ?_⟩, ?_,
    ⟨by nlinarith, ?_⟩, ?_, trivial⟩
  · rw [abs_of_nonneg h4.1]; nlinarith
  · rw [t4]; nlinarith
  · rw [abs_of_nonneg h5.1]; nlinarith
  · rw [t5]; nlinarith
  · rw [abs_of_nonneg h6.1]; nlinarith
  · rw [t6]; nlinarith
  · rw [abs_of_nonneg hTn0]; nlinarith
  · rw [abs_of_nonneg hTK0]; nlinarith
  · rw [abs_of_nonneg (by positivity)]; nlinarith
  · rw [abs_of_nonneg (by positivity)]; nlinarith
  · rw [abs_of_nonneg v15.1]; nlinarith
  · rw [abs_of_nonneg v16.1]; nlinarith
  · rw [abs_of_nonneg v17.1]; nlinarith
  · rw [abs_of_nonneg (by linarith)]; nlinarith

/-! ## 2. Bounds on the machine values -/

theorem sr2lnkro_cd_le (a t : ℕ) : (a + t - 1) / t ≤ a := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul ht).2
      (lt_of_lt_of_le (show a + t - 1 < a + t by omega) (by nlinarith)))

theorem sr2lnkro_cd_mul (a t : ℕ) : t * ((a + t - 1) / t) ≤ a + t := by
  have := Nat.mul_div_le (a + t - 1) t
  omega

/-- The hypotheses on the start block. -/
structure Sr2lnkroH (nb K B wm : ℕ) (wTC wFB wPA : ℕ → ℕ) (g0 : ℕ → ℤ) : Prop where
  z : Sr2lnkrvZ nb g0
  ns : ∀ j < nb, 0 ≤ g0 (4 + j) ∧ g0 (4 + j) ≤ B
  si : ∀ i < 3, 0 ≤ g0 (4 + nb + i)
  w : ∀ j < nb, wTC j ≤ wm ∧ wFB j ≤ wm ∧ wPA j ≤ wm
  wm : 1 ≤ wm
  K : 1 ≤ K

section Bounds

variable {nb K B wm : ℕ} {wTC wFB wPA : ℕ → ℕ} {g0 : ℕ → ℤ}

theorem Sr2lnkroH.T (H : Sr2lnkroH nb K B wm wTC wFB wPA g0) :
    0 ≤ sr2lnkrvT nb g0 ∧ sr2lnkrvT nb g0 ≤ nb * B := by
  unfold sr2lnkrvT
  refine ⟨sum_nonneg fun j hj => (H.ns j (mem_range.1 hj)).1, ?_⟩
  calc ∑ j ∈ range nb, g0 (4 + j) ≤ ∑ _j ∈ range nb, (B : ℤ) :=
        sum_le_sum fun j hj => (H.ns j (mem_range.1 hj)).2
    _ = nb * B := by simp

theorem Sr2lnkroH.t (H : Sr2lnkroH nb K B wm wTC wFB wPA g0) :
    sr2lnkrvt nb K g0 ≤ nb * B := by
  unfold sr2lnkrvt
  have h := H.T
  have : (sr2lnkrvT nb g0).toNat ≤ nb * B := by
    have := h.2; omega
  exact (Nat.div_le_self _ _).trans this

theorem Sr2lnkroH.ks (H : Sr2lnkroH nb K B wm wTC wFB wPA g0) {j : ℕ} (hj : j < nb) :
    0 ≤ sr2lnkrvKs nb K g0 j ∧ sr2lnkrvKs nb K g0 j ≤ B ∧
      (sr2lnkrvt nb K g0 : ℤ) * sr2lnkrvKs nb K g0 j ≤ (nb + 1) * B := by
  obtain ⟨h0, h1⟩ := H.ns j hj
  have ht := H.t
  unfold sr2lnkrvKs sr2lnkrmCv
  rw [Int.toNat_natCast]
  set a := (g0 (4 + j)).toNat with ha
  have haB : a ≤ B := by omega
  refine ⟨by positivity, ?_, ?_⟩
  · exact_mod_cast (sr2lnkro_cd_le a _).trans haB
  · have := sr2lnkro_cd_mul a (sr2lnkrvt nb K g0)
    have : sr2lnkrvt nb K g0 * ((a + sr2lnkrvt nb K g0 - 1) / sr2lnkrvt nb K g0) ≤
        (nb + 1) * B := by nlinarith
    exact_mod_cast this

theorem Sr2lnkroH.W (H : Sr2lnkroH nb K B wm wTC wFB wPA g0) {w : ℕ → ℕ} {c : ℕ}
    (hw : ∀ j < nb, w j ≤ c) :
    0 ≤ sr2lnkrvW nb K g0 w ∧ sr2lnkrvW nb K g0 w ≤ nb * B * c ∧
      0 ≤ (sr2lnkrvt nb K g0 : ℤ) * sr2lnkrvW nb K g0 w ∧
      (sr2lnkrvt nb K g0 : ℤ) * sr2lnkrvW nb K g0 w ≤ nb * ((nb + 1) * B) * c := by
  unfold sr2lnkrvW
  have hk := fun j (hj : j ∈ range nb) => H.ks (mem_range.1 hj)
  have hw' := fun j (hj : j ∈ range nb) => hw j (mem_range.1 hj)
  refine ⟨sum_nonneg fun j hj => mul_nonneg (hk j hj).1 (by positivity), ?_,
    mul_nonneg (by positivity) (sum_nonneg fun j hj => mul_nonneg (hk j hj).1 (by positivity)), ?_⟩
  · calc ∑ j ∈ range nb, sr2lnkrvKs nb K g0 j * (w j : ℤ) ≤ ∑ _j ∈ range nb, (B : ℤ) * c :=
          sum_le_sum fun j hj => mul_le_mul (hk j hj).2.1 (by exact_mod_cast hw' j hj)
            (by positivity) (by positivity)
      _ = nb * B * c := by simp; ring
  · rw [mul_sum]
    calc ∑ j ∈ range nb, (sr2lnkrvt nb K g0 : ℤ) * (sr2lnkrvKs nb K g0 j * (w j : ℤ))
        ≤ ∑ _j ∈ range nb, ((nb + 1) * B : ℤ) * c :=
          sum_le_sum fun j hj => by
            rw [← mul_assoc]
            exact mul_le_mul (hk j hj).2.2 (by exact_mod_cast hw' j hj) (by positivity)
              (by positivity)
      _ = nb * ((nb + 1) * B) * c := by simp; ring

end Bounds

theorem sr2lnkro_X (nb B wm : ℕ) (hwm : 1 ≤ wm) :
    2 * ((nb + 1) * (B + 1)) ≤ (nb + 1) ^ 2 * (B + 1) * (wm + 1) ∧
      nb * B * wm + 1 ≤ (nb + 1) ^ 2 * (B + 1) * (wm + 1) ∧
      wm + 1 ≤ (nb + 1) ^ 2 * (B + 1) * (wm + 1) := by
  have e : (nb + 1) ^ 2 * (B + 1) * (wm + 1) = ((nb + 1) * (B + 1)) * ((nb + 1) * (wm + 1)) := by
    ring
  have ha : 1 ≤ (nb + 1) * (B + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hb : wm + 1 ≤ (nb + 1) * (wm + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : nb * B * wm ≤ (nb + 1) * (B + 1) * wm :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  have h4 : (nb + 1) * (B + 1) * (wm + 1) = (nb + 1) * (B + 1) * wm + (nb + 1) * (B + 1) := by ring
  have h5 : (nb + 1) * (B + 1) * (wm + 1) ≤ ((nb + 1) * (B + 1)) * ((nb + 1) * (wm + 1)) :=
    Nat.mul_le_mul_left _ hb
  rw [e]
  have h2 : 2 ≤ (nb + 1) * (wm + 1) := le_trans (by omega) hb
  refine ⟨by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ h2, by omega,
    le_trans hb (Nat.le_mul_of_pos_left _ ha)⟩

theorem sr2lnkro_q1 (nb B : ℕ) : nb * B * nb ≤ (nb + 1) ^ 3 * (B + 1) ^ 2 := by
  calc nb * B * nb ≤ (nb + 1) * (B + 1) * (nb + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    _ ≤ (nb + 1) * (B + 1) * (nb + 1) * ((nb + 1) * (B + 1)) :=
        Nat.le_mul_of_pos_right _ (by positivity)
    _ = (nb + 1) ^ 3 * (B + 1) ^ 2 := by ring

theorem sr2lnkro_q2 (nb B : ℕ) :
    (nb + 1) * B * (nb + 1) * ((nb + 1) * B) ≤ (nb + 1) ^ 3 * (B + 1) ^ 2 := by
  calc (nb + 1) * B * (nb + 1) * ((nb + 1) * B) = (nb + 1) ^ 3 * B ^ 2 := by ring
    _ ≤ (nb + 1) ^ 3 * (B + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-! ## 3. Safety of the machine -/

/-- The exponent bound `E = nb (nb + 1) B wm`. -/
def sr2lnkroE (nb B wm : ℕ) : ℕ := nb * ((nb + 1) * B) * wm

/-- The product bound `Q = (nb + 1)^3 (B + 1)^2`. -/
def sr2lnkroQ (nb B : ℕ) : ℕ := (nb + 1) ^ 3 * (B + 1) ^ 2

/-- **The word requirement of the machine.** -/
def sr2lnkroW (nb K rad cap B wm : ℕ) : ℕ :=
  sr2lnkroWt nb rad cap (sr2lnkroE nb B wm) (sr2lnkroQ nb B) + K + (nb + 1) ^ 2 * (B + 1) * (wm + 1)

set_option maxHeartbeats 4000000 in
/-- **The param machine is safe.** -/
theorem sr2lnkro_ok {nb K rad cap B wm : ℕ} {wTC wFB wPA : ℕ → ℕ} {g0 : ℕ → ℤ}
    (H : Sr2lnkroH nb K B wm wTC wFB wPA g0) {Wd : ℤ}
    (hW : (sr2lnkroW nb K rad cap B wm : ℤ) ≤ Wd) :
    sr2lkriOkL Wd 0 (sr2lnkrmL nb K rad cap wTC wFB wPA) g0 := by
  have hT := H.T
  have ht := H.t
  have hWt : (sr2lnkroWt nb rad cap (sr2lnkroE nb B wm) (sr2lnkroQ nb B) : ℤ) ≤ Wd := by
    unfold sr2lnkroW at hW; push_cast at hW
    have : (0 : ℤ) ≤ ((nb : ℤ) + 1) ^ 2 * ((B : ℤ) + 1) * ((wm : ℤ) + 1) := by positivity
    linarith
  have hH : ((K : ℤ) + (nb + 1) ^ 2 * (B + 1) * (wm + 1)) ≤ Wd := by
    unfold sr2lnkroW at hW; push_cast at hW
    have : (0 : ℤ) ≤ ((sr2lnkroWt nb rad cap (sr2lnkroE nb B wm) (sr2lnkroQ nb B) : ℕ) : ℤ) :=
      by positivity
    linarith
  obtain ⟨X1, X2, X3⟩ := sr2lnkro_X nb B wm H.wm
  have X1' : (2 : ℤ) * ((nb + 1) * (B + 1)) ≤ (nb + 1) ^ 2 * (B + 1) * (wm + 1) := by
    exact_mod_cast X1
  have X2' : (nb : ℤ) * B * wm + 1 ≤ (nb + 1) ^ 2 * (B + 1) * (wm + 1) := by exact_mod_cast X2
  have X3' : (wm : ℤ) + 1 ≤ (nb + 1) ^ 2 * (B + 1) * (wm + 1) := by exact_mod_cast X3
  have hB0 : (0 : ℤ) ≤ B := by positivity
  have hnb0 : (0 : ℤ) ≤ nb := by positivity
  have hwm1 : (1 : ℤ) ≤ wm := by exact_mod_cast H.wm
  have hK0 : (0 : ℤ) ≤ K := by positivity
  have hO := sr2lnkrv_hd nb K wTC wFB wPA g0 H.z
  have hz := H.z
  set M := sr2lnkrmM nb with hM
  have hMb : M = 7 + nb := rfl
  simp only [Sr2lnkrvZ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hz
  obtain ⟨z0, z3, z4, z5, z6⟩ := hz
  simp only [Nat.add_zero] at z0
  rw [sr2lnkrv_L_eq, sr2lkriOkL_append]
  refine ⟨?_, ?_⟩
  swap
  · obtain ⟨e2, e3, e4, e5, e6, -, hlow, -⟩ := hO
    have l : ∀ i < 3, sr2lkriRun 0 (sr2lnkrvHd nb K wTC wFB wPA) g0 (4 + nb + i) =
        g0 (4 + nb + i) := fun i hi => hlow _ (by omega)
    have l0 := l 0 (by norm_num); have l1 := l 1 (by norm_num); have l2 := l 2 (by norm_num)
    simp only [Nat.add_zero] at l0
    rw [show 4 + nb + 1 = 5 + nb by omega] at l1
    rw [show 4 + nb + 2 = 6 + nb by omega] at l2
    have w4 := H.W (w := wTC) fun j hj => (H.w j hj).1
    have w5 := H.W (w := wFB) fun j hj => (H.w j hj).2.1
    have w6 := H.W (w := wPA) fun j hj => (H.w j hj).2.2
    have w3 := H.W (w := fun _ => 1) (c := 1) fun j hj => le_rfl
    have hs := H.si
    refine sr2lnkro_tail_ok nb rad cap _ e2 e3 e4 e5 e6 l0 l1 l2 (by positivity) w3.1
      ⟨w4.2.2.1, by unfold sr2lnkroE; push_cast; linarith [w4.2.2.2]⟩
      ⟨w5.2.2.1, by unfold sr2lnkroE; push_cast; linarith [w5.2.2.2]⟩
      ⟨w6.2.2.1, by unfold sr2lnkroE; push_cast; linarith [w6.2.2.2]⟩
      (hs 0 (by norm_num)) (by have := hs 1 (by norm_num); rwa [show 4 + nb + 1 = 5 + nb by omega] at this)
      (by have := hs 2 (by norm_num); rwa [show 4 + nb + 2 = 6 + nb by omega] at this)
      ?_ ?_ hWt
    · have : (sr2lnkrvt nb K g0 : ℤ) ≤ nb * B := by exact_mod_cast ht
      have q := sr2lnkro_q1 nb B
      have : (sr2lnkrvt nb K g0 : ℤ) * nb ≤ nb * B * nb := mul_le_mul_of_nonneg_right this hnb0
      unfold sr2lnkroQ
      have q' : ((nb * B * nb : ℕ) : ℤ) ≤ (((nb + 1) ^ 3 * (B + 1) ^ 2 : ℕ) : ℤ) := by
        exact_mod_cast q
      push_cast at q' ⊢; linarith
    · have h1 : (sr2lnkrvt nb K g0 : ℤ) ≤ nb * B := by exact_mod_cast ht
      have h2 := w3.2.1
      have h3 : (sr2lnkrvt nb K g0 : ℤ) * nb ≤ (nb + 1) * B * (nb + 1) := by nlinarith
      have h4 : (sr2lnkrvt nb K g0 : ℤ) * nb * sr2lnkrvW nb K g0 (fun _ => 1) ≤
          (nb + 1) * B * (nb + 1) * ((nb + 1) * B) := by
        have : sr2lnkrvW nb K g0 (fun _ => 1) ≤ (nb + 1) * B := by
          push_cast at h2; nlinarith
        exact mul_le_mul h3 this w3.1 (by positivity)
      have q' : (((nb + 1) * B * (nb + 1) * ((nb + 1) * B) : ℕ) : ℤ) ≤
          (((nb + 1) ^ 3 * (B + 1) ^ 2 : ℕ) : ℤ) := by exact_mod_cast sr2lnkro_q2 nb B
      unfold sr2lnkroQ
      push_cast at q' ⊢; linarith
  -- the head
  unfold sr2lnkrvHd
  simp only [sr2lkriOkL_append, sr2lkriRun_append]
  set g1 := sr2lkriRun 0 (sr2lnkrmDot M (M + 7) 4 (fun _ => 1) nb) g0 with hg1
  have g1M : g1 M = sr2lnkrvT nb g0 := by
    rw [hg1, sr2lnkrm_dot_run _ (by omega) nb (fun j hj => ⟨by omega, by omega⟩), z0]
    simp [sr2lnkrvT]
  have g1k : ∀ x, x ≠ M → x ≠ M + 7 → g1 x = g0 x := fun x h1 h2 =>
    sr2lnkrm_dot_keep h1 h2 g0
  set g2 := sr2lkriRun 0 [.cst (M + 1) K, .div (M + 2) M (M + 1)] g1 with hg2
  have g2t : g2 (M + 2) = (sr2lnkrvt nb K g0 : ℤ) := by
    rw [hg2]; sr2lnkrv_ev; rw [g1M]; simp [sr2lnkrvt]
  have g2k : ∀ x, x ≠ M + 1 → x ≠ M + 2 → g2 x = g1 x := fun x h1 h2 => by
    rw [hg2]; sr2lnkrv_ev
  set g3 := sr2lkriRun 0 (sr2lnkrmCd (M + 32) 4 (M + 2) nb) g2 with hg3
  have hcd := sr2lnkrm_cd_run (O := M + 32) (A := 4) (b := M + 2) (fun j => by omega)
    nb (by omega) g2
  have g3ks : ∀ j < nb, g3 (M + 32 + j) = sr2lnkrvKs nb K g0 j := by
    intro j hj
    rw [hg3, hcd.1 j hj, g2t, g2k _ (by omega) (by omega), g1k _ (by omega) (by omega)]
    rfl
  have g3k : ∀ x, (∀ j < nb, x ≠ M + 32 + j) → g3 x = g2 x := fun x hx => hcd.2 x hx
  have hkeep : ∀ (acc : ℕ) (w : ℕ → ℕ) (g : ℕ → ℤ) (x : ℕ), x ≠ acc → x ≠ M + 7 →
      sr2lkriRun 0 (sr2lnkrmDot acc (M + 7) (M + 32) w nb) g x = g x :=
    fun acc w g x h1 h2 => sr2lnkrm_dot_keep h1 h2 g
  set g4 := sr2lkriRun 0 (sr2lnkrmDot (M + 3) (M + 7) (M + 32) (fun _ => 1) nb) g3 with hg4
  set g5 := sr2lkriRun 0 (sr2lnkrmDot (M + 4) (M + 7) (M + 32) wTC nb) g4 with hg5
  set g6 := sr2lkriRun 0 (sr2lnkrmDot (M + 5) (M + 7) (M + 32) wFB nb) g5 with hg6
  have h3low : ∀ x, x ≠ M → x ≠ M + 1 → x ≠ M + 2 → x ≠ M + 7 → x < M + 32 → g3 x = g0 x :=
    fun x a b c e d => by rw [g3k x (fun j _ => by omega), g2k x b c, g1k x a e]
  have k4 : ∀ j < nb, g4 (M + 32 + j) = sr2lnkrvKs nb K g0 j := fun j hj => by
    rw [hg4, hkeep _ _ _ _ (by omega) (by omega), g3ks j hj]
  have k5 : ∀ j < nb, g5 (M + 32 + j) = sr2lnkrvKs nb K g0 j := fun j hj => by
    rw [hg5, hkeep _ _ _ _ (by omega) (by omega), k4 j hj]
  have k6 : ∀ j < nb, g6 (M + 32 + j) = sr2lnkrvKs nb K g0 j := fun j hj => by
    rw [hg6, hkeep _ _ _ _ (by omega) (by omega), k5 j hj]
  have a3 : g3 (M + 3) = 0 := by rw [h3low _ (by omega) (by omega) (by omega) (by omega) (by omega), z3]
  have a4 : g4 (M + 4) = 0 := by
    rw [hg4, hkeep _ _ _ _ (by omega) (by omega), h3low _ (by omega) (by omega) (by omega) (by omega) (by omega), z4]
  have a5 : g5 (M + 5) = 0 := by
    rw [hg5, hkeep _ _ _ _ (by omega) (by omega), hg4, hkeep _ _ _ _ (by omega) (by omega),
      h3low _ (by omega) (by omega) (by omega) (by omega) (by omega), z5]
  have a6 : g6 (M + 6) = 0 := by
    rw [hg6, hkeep _ _ _ _ (by omega) (by omega), hg5, hkeep _ _ _ _ (by omega) (by omega),
      hg4, hkeep _ _ _ _ (by omega) (by omega),
      h3low _ (by omega) (by omega) (by omega) (by omega) (by omega), z6]
  -- the four dot loops
  have hdotok : ∀ (acc : ℕ) (w : ℕ → ℕ) (g : ℕ → ℤ), acc < M + 7 → M ≤ acc → g acc = 0 →
      (∀ j < nb, w j ≤ wm) → (∀ j < nb, g (M + 32 + j) = sr2lnkrvKs nb K g0 j) →
      sr2lkriOkL Wd 0 (sr2lnkrmDot acc (M + 7) (M + 32) w nb) g := by
    intro acc w g h1 h2 hg0 hw hg
    have hWw := H.W hw
    refine sr2lnkrm_dot_ok w (by omega) Wd nb (fun j hj => ⟨by omega, by omega⟩) g (by rw [hg0])
      (fun j hj => by rw [hg j hj]; exact (H.ks hj).1)
      (fun j hj => by
        have : ((w j : ℕ) : ℤ) ≤ wm := by exact_mod_cast hw j hj
        linarith) ?_
    rw [hg0, zero_add]
    have : ∑ j ∈ range nb, g (M + 32 + j) * (w j : ℤ) = sr2lnkrvW nb K g0 w :=
      sum_congr rfl fun j hj => by rw [hg j (mem_range.1 hj)]
    rw [this]
    have := hWw.2.1
    linarith
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, hdotok _ _ _ (by omega) (by omega) a3 (fun _ _ => H.wm) g3ks⟩,
    hdotok _ _ _ (by omega) (by omega) a4 (fun j hj => (H.w j hj).1) k4⟩,
    hdotok _ _ _ (by omega) (by omega) a5 (fun j hj => (H.w j hj).2.1) k5⟩,
    hdotok _ _ _ (by omega) (by omega) a6 (fun j hj => (H.w j hj).2.2) k6⟩
  · refine sr2lnkrm_dot_ok _ (by omega) Wd nb (fun j hj => ⟨by omega, by omega⟩) g0
      (by rw [z0]) (fun j hj => (H.ns j hj).1) (fun j hj => by push_cast; linarith) ?_
    rw [z0, zero_add]
    have : ∑ j ∈ range nb, g0 (4 + j) * (((fun _ => 1) j : ℕ) : ℤ) = sr2lnkrvT nb g0 := by
      simp [sr2lnkrvT]
    rw [this]
    have : (nb : ℤ) * B ≤ nb * B * wm := le_mul_of_one_le_right (by positivity) hwm1
    linarith [hT.2]
  · simp only [sr2lkriOkL]
    unfold sr2lkriG
    simp only [Nat.zero_add, Sr2lkriIns.Ok]
    sr2lnkro_ev
    rw [g1M]
    have : (nb : ℤ) * B ≤ nb * B * wm := le_mul_of_one_le_right (by positivity) hwm1
    refine ⟨by linarith, ⟨hT.1, by exact_mod_cast H.K, by linarith [hT.2]⟩, trivial⟩
  · refine sr2lnkrm_cd_ok (A := 4) (fun j => by omega) Wd nb (by omega) g2
      (by rw [g2t]; positivity) fun j hj => ?_
    rw [g2k _ (by omega) (by omega), g1k _ (by omega) (by omega), g2t]
    have := H.ns j hj
    have : (sr2lnkrvt nb K g0 : ℤ) ≤ nb * B := by exact_mod_cast ht
    have hb := (H.ns j hj).2
    exact ⟨(H.ns j hj).1, by nlinarith⟩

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
# W16(d) nested kind RAM: the param block, bridge lemmas (`ModSr2LayNestedKindRamPar`)

Prefix `sr2lnkrp`.
This file proves that the values
the engine and the arithmetic compute are the family's quantities:

* `sr2lnkrpNsLS L nc η j o`: the spec of `Ns_j = ⌈λ_j Lr / b⌉₊` (`sr2lnksNs`), with
  `Lr = (log₂N + 1)(1 + η/δ)`: indicator coefficients, `p = q = (1 + η/δ)/b`, ceiling.
  **`sr2lnkrp_ns_val`**: its value is `sr2lnksNs L nc η N es j`.
* closed forms from the `Ns_j`: `t = (Σ Ns)/K` (`sr2lnksT`), `ks_j = ⌈Ns_j/t⌉`
  (`sr2lnksKs`), `nTag = 2^{t Σ ks_j (TG+CH)_j}` (`sr2lnkw_nTag_eq`),
  `PA = 2^{t Σ ks_j (TG+CH+FS+OS+US)_j}` (`sr2lnks_PA`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- `⌈(q : ℝ)⌉₊ = ⌈q⌉₊`. -/
theorem sr2lnkrp_ceil_cast (q : ℚ) : ⌈(q : ℝ)⌉₊ = ⌈q⌉₊ := by
  apply le_antisymm
  · exact Nat.ceil_le.2 (by exact_mod_cast Nat.le_ceil q)
  · exact Nat.ceil_le.2 (by exact_mod_cast Nat.le_ceil (q : ℝ))

/-- The scale factor `(1 + η/δ)/b` of `Lr / b`. -/
noncomputable def sr2lnkrpSc (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℚ :=
  (1 + η / sr2lnksDel L) / sr2lnkBp L nc

/-- **The linear form of `Ns_j`**, stored at offset `o`. -/
noncomputable def sr2lnkrpNsLS (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (j : Fin L.nb) (o : ℕ) :
    Sr2lvkdrLS :=
  ⟨List.ofFn fun r : Fin L.nb => if r = j then 1 else 0, sr2lnkrpSc L nc η,
    sr2lnkrpSc L nc η, true, o⟩

theorem sr2lnkrp_sc_nonneg {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) {η : ℚ} (hη : 0 ≤ η) : 0 ≤ sr2lnkrpSc L nc η := by
  have := sr2lnksDel_pos hk hL
  unfold sr2lnkrpSc; positivity

/-- A `λ` table: `lf r = (num_r, den_r)` with `den_r > 0` and `λ_r = num_r / den_r`. -/
def Sr2lnkrpTab (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (lf : ℕ → ℤ × ℤ) : Prop :=
  ∀ r : Fin L.nb, 0 < (lf r).2 ∧ L.lam (es.map (srExchRate N)) r = ((lf r).1 : ℚ) / (lf r).2

/-- The indicator sum reads `λ_j`. -/
theorem sr2lnkrp_qsum_ind {L : Sr2LaySpec} {N : ℕ} {es : List ℕ} {lf : ℕ → ℤ × ℤ}
    (hT : Sr2lnkrpTab L N es lf) (j : Fin L.nb) :
    sr2lvkdrQSum lf 0 (List.ofFn fun r : Fin L.nb => if r = j then (1 : ℚ) else 0) =
      L.lam (es.map (srExchRate N)) j := by
  rw [sr2lvkdrQSum_ofFn]
  simp only [zero_add, ite_mul, one_mul, zero_mul, ite_div, zero_div]
  rw [Finset.sum_ite_eq' Finset.univ j, ite_cond_eq_true _ _ (eq_true (Finset.mem_univ _)), (hT j).2]

/-- **`Ns_j` from the table.** -/
theorem sr2lnkrp_ns_val {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    {lf : ℕ → ℤ × ℤ} (hT : Sr2lnkrpTab L N es lf) (j : Fin L.nb) (o : ℕ) :
    (sr2lnkrpNsLS L nc η j o).val lf (Nat.log2 N) = sr2lnksNs L nc η N es j := by
  have hsc := sr2lnkrp_sc_nonneg hk hL nc hη
  rw [Sr2lvkdrLS.val_eq _ hsc hsc lf (fun r hr => by
    simp only [sr2lnkrpNsLS, List.length_ofFn] at hr
    exact (hT ⟨r, hr⟩).1)]
  simp only [sr2lnkrpNsLS, ite_true]
  rw [sr2lnkrp_qsum_ind hT j]
  unfold sr2lnksNs sr2lnkNs sr2lnksLr
  rw [show ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) * ((((Nat.log2 N : ℚ) + 1) *
      (1 + η / sr2lnksDel L) : ℚ) : ℝ) / (sr2lnkBp L nc : ℝ) =
      ((L.lam (es.map (srExchRate N)) j * (sr2lnkrpSc L nc η * (Nat.log2 N : ℕ) +
        sr2lnkrpSc L nc η) : ℚ) : ℝ) by
    unfold sr2lnkrpSc sr2lnksXs; push_cast; ring, sr2lnkrp_ceil_cast]

/-- The repetitions from the `Ns_j`: `t = (Σ_j Ns_j) / K`. -/
theorem sr2lnkrp_t_eq (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    sr2lnksT L nc η N es = (∑ j, sr2lnksNs L nc η N es j) / sr2lnkK L := rfl

/-- The copies from the `Ns_j`: `ks_j = (Ns_j + t − 1) / t`. -/
theorem sr2lnkrp_ks_eq (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (j : Fin L.nb) :
    sr2lnksKs L nc η N es j =
      (sr2lnksNs L nc η N es j + sr2lnksT L nc η N es - 1) / sr2lnksT L nc η N es := rfl

/-- The family bits of a type: `(TG − hi) + (CH − yi)`. -/
def sr2lnkrpFB (L : Sr2LaySpec) (nc : ℕ) (g : ℕ) : ℕ :=
  (sr2lnksTG L nc g - ((sr2lnksPos L nc g).h - (sr2lnksPos L nc g).yi)) +
    (sr2lnksCH L nc g - (sr2lnksPos L nc g).yi)

/-- **`nFam t = 2^{t Σ_j ks_j FB_j}`.** -/
theorem sr2lnkrp_nFam_eq (L : Sr2LaySpec) (n nc : ℕ) (hcap : Sr2lnksCaps L n nc) (η : ℚ)
    (N : ℕ) (es : List ℕ)
    (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g))) (t : ℕ) :
    (sr2lnkdSplitOf L n nc hcap η N es om).nFam t =
      2 ^ (t * ∑ j : Fin L.nb, sr2lnksKs L nc η N es j * sr2lnkrpFB L nc j) := by
  unfold Sr2lnkdSplit.nFam Sr2lnkdSplit.rF
  rw [sr2lnklm_bsR_prod _ _ _ _ _ _ (sr2lnksGeo L n nc hcap η N es om).ks_le, sr2lnks_G,
    sr2lnks_geo_ks, sr2lnks_sum_range]
  congr 2

/-- **`nd` in closed form**: `t · nb · Kc · (nTag + nFam)`. -/
theorem sr2lnkrp_nd_eq (L : Sr2LaySpec) (n nc : ℕ) (hcap : Sr2lnksCaps L n nc) (η : ℚ)
    (N : ℕ) (es : List ℕ)
    (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g))) :
    sr2lnkdNd L n nc hcap om η N es =
      sr2lnksT L nc η N es * L.nb * (sr2lnksGeo L n nc hcap η N es om).Kc *
        (2 ^ (sr2lnksT L nc η N es * ∑ j : Fin L.nb, sr2lnksKs L nc η N es j *
            (sr2lnksTG L nc j + sr2lnksCH L nc j)) +
          2 ^ (sr2lnksT L nc η N es * ∑ j : Fin L.nb, sr2lnksKs L nc η N es j *
            sr2lnkrpFB L nc j)) := by
  unfold sr2lnkdNd Sr2lnkdSplit.nd Sr2lnkdSplit.nBlk
  rw [sr2lnkw_nTag_eq, sr2lnkrp_nFam_eq, sr2lnks_G]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(d) nested kind RAM: the tile index from the λ table (`ModSr2LayNestedKindRamSi`)

Prefix `sr2lnkrs`. The tile index `sr2lnkhSi S η N es` encodes the three grid indices of the
rates `R + η`, `A − X + η`, `B − G + η`.
**`sr2lnkrs_si_eq`**: the tile index is the encoding of the capped values of three linear forms.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The three block-rate vectors of the tile index. -/
def sr2lnkrsF (L : Sr2LaySpec) : ℕ → Fin L.nb → ℚ
  | 0 => fun j => (L.blk j).s.R
  | 1 => fun j => (L.blk j).s.A - (L.blk j).s.X
  | _ => fun j => (L.blk j).s.B - (L.blk j).s.G

/-- The capped grid index computed from the table. -/
def sr2lnkrsIx (L : Sr2LaySpec) (η : ℚ) (lf : ℕ → ℤ × ℤ) (n i : ℕ) : ℕ :=
  min ((sr2lvkdpbSiS (sr2lnkrsF L i) η η i).val lf n) (sr2lnkhCap η)

theorem sr2lnkrs_ix_eq {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {η : ℚ}
    (hη : 0 < η) {N : ℕ} {es : List ℕ} {lf : ℕ → ℤ × ℤ} (hT : Sr2lnkrpTab L N es lf)
    (hdom : S.dom (es.map (srExchRate N))) (n i : ℕ) :
    sr2lnkrsIx L η lf n i =
      sr2lnkhIdx η (∑ j, L.lam (es.map (srExchRate N)) j * sr2lnkrsF L i j + η) := by
  unfold sr2lnkrsIx sr2lnkhIdx
  rw [sr2lvkdpb_Si_val _ _ _ _ lf (L.lam (es.map (srExchRate N))) (fun j => hT j)
    (hL.lam_sum _ hdom), show sr2lnkhStep η = η by simp [sr2lnkhStep, hη]]

/-- **The tile index from the table.** -/
theorem sr2lnkrs_si_eq {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {η : ℚ}
    (hη : 0 < η) {N : ℕ} {es : List ℕ} {lf : ℕ → ℤ × ℤ} (hT : Sr2lnkrpTab L N es lf)
    (hdom : S.dom (es.map (srExchRate N))) (n a b c : ℕ) :
    sr2lnkhSi S η N es a b c = sr2lnkhEnc η (sr2lnkrsIx L η lf n 0) (sr2lnkrsIx L η lf n 1)
      (sr2lnkrsIx L η lf n 2) := by
  rw [sr2lnkrs_ix_eq hL hη hT hdom, sr2lnkrs_ix_eq hL hη hT hdom,
    sr2lnkrs_ix_eq hL hη hT hdom]
  unfold sr2lnkhSi sr2lnkhRates
  rw [hL.st _ hdom]
  simp only [Sr2LaySpec.st, Sr2LaySpec.mix, sr2lnkrsF, ← Finset.sum_sub_distrib, mul_sub]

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
# W16(d) nested kind RAM: the nested param block (`ModSr2LayNestedKindRamPb`)

Prefix `sr2lnkrb`. The nested instance of the generic param procedure
(ModSr2LayNestedKindRamPq) with the machine of ModSr2LayNestedKindRamPm:
* linear forms `sr2lnkrbSs L nc η ssX`: `Ns_j` at `4 + j` (`sr2lnkrpNsLS`), the three uncapped
  tile indices at `4 + nb + i` (`sr2lvkdpbSiS (sr2lnkrsF L i) η η i`), then extra forms `ssX`
  at offsets in `[X, X + nX)` (`X = 39 + 2nb`; reserved for the estimator);
* machine `sr2lnkrbL L nc η` (constants `K = sr2lnkK L`, `rad = sr2lnkrbRad L nc`,
  `cap = sr2lnkhCap η`, widths `TG + CH`, `FB`, `TG + CH + FS + OS + US`).

**`sr2lnkrb_vals`**: cells `0 … 3` of the machine run at `G0` are `nd`, `rad`, `si`, `PA` of the
nested family (`0 < η`, `S.dom`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Def

variable (L : Sr2LaySpec) (nc : ℕ) (η : ℚ)

/-- The `Ns_j` forms. -/
noncomputable def sr2lnkrbSsN : List Sr2lvkdrLS :=
  List.ofFn fun j : Fin L.nb => sr2lnkrpNsLS L nc η j (4 + j)

/-- The uncapped tile-index forms. -/
def sr2lnkrbSsS : List Sr2lvkdrLS :=
  List.ofFn fun i : Fin 3 => { sr2lvkdpbSiS (sr2lnkrsF L i) η η i with o := 4 + L.nb + i }

/-- All linear forms of the nested param block. -/
noncomputable def sr2lnkrbSs (ssX : List Sr2lvkdrLS) : List Sr2lvkdrLS :=
  sr2lnkrbSsN L nc η ++ sr2lnkrbSsS L η ++ ssX

/-- Tag widths. -/
def sr2lnkrbWTC (g : ℕ) : ℕ := sr2lnksTG L nc g + sr2lnksCH L nc g

/-- Pool-word widths. -/
def sr2lnkrbWPA (g : ℕ) : ℕ :=
  sr2lnksTG L nc g + sr2lnksCH L nc g + sr2lnksFS L nc g + sr2lnksOS L nc g + sr2lnksUS L nc g

/-- The radix (a program constant). -/
def sr2lnkrbRad : ℕ :=
  ∏ g ∈ range L.nb, (sr2lnksFT L nc g + (sr2lnksPos L nc g).b).factorial *
    (sr2lnksFT L nc g + sr2lnksFS L nc g).factorial

/-- **The nested param machine.** -/
noncomputable def sr2lnkrbL : List Sr2lkriIns :=
  sr2lnkrmL L.nb (sr2lnkK L) (sr2lnkrbRad L nc) (sr2lnkhCap η) (sr2lnkrbWTC L nc)
    (sr2lnkrpFB L nc) (sr2lnkrbWPA L nc)

end Def

/-- The extra forms: offsets in `[X, X + nX)`, distinct, the usual shape. -/
structure Sr2lnkrbXOk (nb nX : ℕ) (ssX : List Sr2lvkdrLS) : Prop where
  nodup : (ssX.map (·.o)).Nodup
  lo : ∀ s ∈ ssX, sr2lnkrmX nb ≤ s.o
  hi : ∀ s ∈ ssX, s.o < sr2lnkrmX nb + nX
  len : ∀ s ∈ ssX, s.c.length ≤ nb
  p : ∀ s ∈ ssX, 0 ≤ s.p
  q : ∀ s ∈ ssX, 0 ≤ s.q

theorem sr2lnkrb_mem_N {L : Sr2LaySpec} {nc : ℕ} {η : ℚ} {s : Sr2lvkdrLS}
    (hs : s ∈ sr2lnkrbSsN L nc η) : ∃ j : Fin L.nb, s = sr2lnkrpNsLS L nc η j (4 + j) := by
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hs
  exact ⟨j, rfl⟩

theorem sr2lnkrb_mem_S {L : Sr2LaySpec} {η : ℚ} {s : Sr2lvkdrLS} (hs : s ∈ sr2lnkrbSsS L η) :
    ∃ i : Fin 3, s = { sr2lvkdpbSiS (sr2lnkrsF L i) η η i with o := 4 + L.nb + i } := by
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hs
  exact ⟨i, rfl⟩

/-- **The shape of the nested forms.** -/
theorem sr2lnkrb_shape {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) {η : ℚ} (hη : 0 ≤ η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
    (hX : Sr2lnkrbXOk L.nb nX ssX) :
    Sr2lnkrqShape L.nb (sr2lnkrmNp L.nb nX) (sr2lnkrbSs L nc η ssX) := by
  have hNo : (sr2lnkrbSsN L nc η).map (·.o) = List.ofFn fun j : Fin L.nb => 4 + (j : ℕ) := by
    simp [sr2lnkrbSsN, sr2lnkrpNsLS, List.map_ofFn, Function.comp_def]
  have hSo : (sr2lnkrbSsS L η).map (·.o) = List.ofFn fun i : Fin 3 => 4 + L.nb + (i : ℕ) := by
    simp [sr2lnkrbSsS]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold sr2lnkrbSs
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append, hNo, hSo]
    refine ⟨⟨List.nodup_ofFn_ofInjective (fun a b h => Fin.ext (by simpa using h)),
      List.nodup_ofFn_ofInjective (fun a b h => Fin.ext (by simpa using h)), ?_⟩, hX.nodup, ?_⟩
    · intro a ha b hb hab
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 ha
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hb
      have := j.isLt
      dsimp only at hab
      omega
    · intro a ha b hb hab
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hb
      have := hX.lo s hs
      unfold sr2lnkrmX at this
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 ha
        have := j.isLt
        simp only at hab
        omega
      · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 ha
        have := i.isLt
        simp only at hab
        omega
  · intro s hs
    unfold sr2lnkrmNp sr2lnkrmX
    rcases List.mem_append.1 hs with hs | hs
    · rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨j, rfl⟩ := sr2lnkrb_mem_N hs
        have := j.isLt
        simp only [sr2lnkrpNsLS]
        omega
      · obtain ⟨i, rfl⟩ := sr2lnkrb_mem_S hs
        have := i.isLt
        simp only
        omega
    · have := hX.hi s hs
      unfold sr2lnkrmX at this
      omega
  · intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨j, rfl⟩ := sr2lnkrb_mem_N hs
        simp [sr2lnkrpNsLS]
      · obtain ⟨i, rfl⟩ := sr2lnkrb_mem_S hs
        simp [sr2lvkdpbSiS]
    · exact hX.len s hs
  · intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨j, rfl⟩ := sr2lnkrb_mem_N hs
        exact sr2lnkrp_sc_nonneg hk hL nc hη
      · obtain ⟨i, rfl⟩ := sr2lnkrb_mem_S hs
        simp [sr2lvkdpbSiS]
    · exact hX.p s hs
  · intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨j, rfl⟩ := sr2lnkrb_mem_N hs
        exact sr2lnkrp_sc_nonneg hk hL nc hη
      · obtain ⟨i, rfl⟩ := sr2lnkrb_mem_S hs
        simp [sr2lvkdpbSiS]
    · exact hX.q s hs

/-! ## The block `G0` -/

theorem sr2lnkrb_tab (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) :
    Sr2lnkrpTab L N es (sr2lvkdqLf0 L N es) := fun r => sr2lvkdq_lf0 L N es r

/-- **The linear-form cells of `G0`.** -/
theorem sr2lnkrb_g0 {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) {η : ℚ} (hη : 0 ≤ η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
    (hX : Sr2lnkrbXOk L.nb nX ssX) (N : ℕ) (es : List ℕ) :
    Sr2lnkrvZ L.nb (sr2lnkrqG0 L (sr2lnkrbSs L nc η ssX) N es) ∧
      (∀ j : Fin L.nb, sr2lnkrqG0 L (sr2lnkrbSs L nc η ssX) N es (4 + j) =
        (sr2lnksNs L nc η N es j : ℤ)) ∧
      ∀ i : Fin 3, sr2lnkrqG0 L (sr2lnkrbSs L nc η ssX) N es (4 + L.nb + i) =
        ((sr2lvkdpbSiS (sr2lnkrsF L i) η η i).val (sr2lvkdqLf0 L N es) (Nat.log2 N) : ℤ) := by
  have hs := sr2lnkrb_shape hk hL nc hη hX
  refine ⟨?_, fun j => ?_, fun i => ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    unfold sr2lnkrqG0
    refine sr2lvkdrLinMem_not_mem 0 _ _ _ _ _ fun s hs' => ?_
    unfold sr2lnkrmM
    rcases List.mem_append.1 hs' with hs' | hs'
    · rcases List.mem_append.1 hs' with hs' | hs'
      · obtain ⟨j, rfl⟩ := sr2lnkrb_mem_N hs'
        have := j.isLt
        simp only [sr2lnkrpNsLS]
        omega
      · obtain ⟨i, rfl⟩ := sr2lnkrb_mem_S hs'
        have := i.isLt
        simp only
        omega
    · have := hX.lo s hs'
      unfold sr2lnkrmX at this
      omega
  · have hm : sr2lnkrpNsLS L nc η j (4 + j) ∈ sr2lnkrbSs L nc η ssX :=
      List.mem_append_left _ (List.mem_append_left _ ((List.mem_ofFn' _ _).2 ⟨j, rfl⟩))
    have := sr2lvkdrLinMem_mem 0 (sr2lvkdqLf0 L N es) (Nat.log2 N) _ (fun _ => 0) hs.nodup _ hm
    have e : (sr2lnkrpNsLS L nc η j (4 + j)).o = 4 + j := rfl
    rw [e, Nat.zero_add] at this
    unfold sr2lnkrqG0
    rw [this]
    exact_mod_cast sr2lnkrp_ns_val hk hL nc hη (sr2lnkrb_tab L N es) j (4 + j)
  · have hm : { sr2lvkdpbSiS (sr2lnkrsF L i) η η i with o := 4 + L.nb + i } ∈
        sr2lnkrbSs L nc η ssX :=
      List.mem_append_left _ (List.mem_append_right _ ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩))
    have := sr2lvkdrLinMem_mem 0 (sr2lvkdqLf0 L N es) (Nat.log2 N) _ (fun _ => 0) hs.nodup _ hm
    simp only [Nat.zero_add] at this
    unfold sr2lnkrqG0
    rw [this]
    rfl

/-! ## The values -/

theorem sr2lnkrb_sum_fin {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ j ∈ range n, f j = ∑ j : Fin n, f j := (Fin.sum_univ_eq_sum_range f n).symm

set_option maxHeartbeats 1000000 in
/-- **The values of the nested param block**: `nd, rad, si, PA` at cells `0 … 3`. -/
theorem sr2lnkrb_vals {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η) {nX : ℕ}
    {ssX : List Sr2lvkdrLS} (hX : Sr2lnkrbXOk L.nb nX ssX) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) (a b c : ℕ) :
    sr2lkriRun 0 (sr2lnkrbL L nc η) (sr2lnkrqG0 L (sr2lnkrbSs L nc η ssX) N es) 0 =
        (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es : ℤ) ∧
      sr2lkriRun 0 (sr2lnkrbL L nc η) (sr2lnkrqG0 L (sr2lnkrbSs L nc η ssX) N es) 1 =
        (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es : ℤ) ∧
      sr2lkriRun 0 (sr2lnkrbL L nc η) (sr2lnkrqG0 L (sr2lnkrbSs L nc η ssX) N es) 2 =
        (sr2lnkhSi S η N es a b c : ℤ) ∧
      sr2lkriRun 0 (sr2lnkrbL L nc η) (sr2lnkrqG0 L (sr2lnkrbSs L nc η ssX) N es) 3 =
        ((sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).PA
          (sr2lnksT L nc η N es) : ℤ) := by
  obtain ⟨hz, hN, hS⟩ := sr2lnkrb_g0 hk hL nc hη.le hX N es
  set G0 := sr2lnkrqG0 L (sr2lnkrbSs L nc η ssX) N es with hG0
  have O := sr2lnkrv_out L.nb (sr2lnkK L) (sr2lnkrbRad L nc) (sr2lnkhCap η) (sr2lnkrbWTC L nc)
    (sr2lnkrpFB L nc) (sr2lnkrbWPA L nc) G0 hz
  unfold sr2lnkrbL
  -- t and the copies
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [O.nd, hpw, hpw, hW, ht, sr2lnkrp_nd_eq]
    have hKc : (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).Kc =
        ∑ j : Fin L.nb, sr2lnksKs L nc η N es j * 1 := by
      simp only [mul_one]; rfl
    rw [hKc]
    unfold sr2lnkrbWTC
    push_cast
    ring
  · rw [O.rad]
    unfold sr2lnkdRadOf sr2lnkdRad sr2lnkrbRad
    rw [sr2lnks_G]
    rfl
  · rw [O.si, sr2lnkrs_si_eq hL hη (sr2lnkrb_tab L N es) hdom (Nat.log2 N) a b c]
    have e0 := hS ⟨0, by norm_num⟩
    have e1 := hS ⟨1, by norm_num⟩
    have e2 := hS ⟨2, by norm_num⟩
    simp only [Nat.add_zero] at e0 e1 e2
    rw [show 5 + L.nb = 4 + L.nb + 1 by omega, show 6 + L.nb = 4 + L.nb + 2 by omega, e0, e1, e2]
    unfold sr2lnkhEnc sr2lnkrsIx sr2lnkrvIx
    push_cast
    rfl
  · rw [O.pa, hpw, sr2lnks_PA]
    rfl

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
# Shared-rows 2.8532298: dense visible kind RAM, the machine run of the param block
(`ModSr2LayVisKindDenseRamPbRun`)

Prefix `sr2lvkdv`. The values and the safety of the run of `sr2lvkdqRest` (ModSr2LayVisKindDenseRamPb)
from a block `g` whose machine cells are `0`, in terms of the linear-form cells `g x`, `3 ≤ x < E`
(`A r j = g (10 + 5j + r)`): prefix sums, offsets, `t`, copies, key, menu index, `nc`, powers,
tile index.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Steps at `PB = 0` -/




theorem sr2lvkdv_run_nil (g : ℕ → ℤ) : sr2lkriRun 0 [] g = g := rfl

section
variable (g : ℕ → ℤ) (o a b c : ℕ)
theorem sr2lvkdv_s_cst : sr2lkriStep 0 (.cst o c) g o = c := by simp [sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, sr2lkriG]
theorem sr2lvkdv_s_add : sr2lkriStep 0 (.add o a b) g o = g a + g b := by
  simp [sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, sr2lkriG]
theorem sr2lvkdv_s_addc : sr2lkriStep 0 (.addc o a c) g o = g a + c := by
  simp [sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, sr2lkriG]
theorem sr2lvkdv_s_mul : sr2lkriStep 0 (.mul o a b) g o = g a * g b := by
  simp [sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, sr2lkriG]
theorem sr2lvkdv_s_mulc : sr2lkriStep 0 (.mulc o a c) g o = g a * c := by
  simp [sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, sr2lkriG]
theorem sr2lvkdv_s_minc : sr2lkriStep 0 (.minc o a c) g o = min (g a) c := by
  simp [sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, sr2lkriG]
theorem sr2lvkdv_s_div : sr2lkriStep 0 (.div o a b) g o = (((g a).toNat / (g b).toNat : ℕ) : ℤ) := by
  simp [sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, sr2lkriG]
theorem sr2lvkdv_s_cdiv : sr2lkriStep 0 (.cdiv o a b) g o =
    ((((g a).toNat + (g b).toNat - 1) / (g b).toNat : ℕ) : ℤ) := by
  simp [sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, sr2lkriG]
theorem sr2lvkdv_s_pow2 : sr2lkriStep 0 (.pow2 o a) g o = ((2 ^ (g a).toNat : ℕ) : ℤ) := by
  simp [sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, sr2lkriG]
theorem sr2lvkdv_s_log2 : sr2lkriStep 0 (.log2 o a) g o = ((Nat.log2 (g a).toNat : ℕ) : ℤ) := by
  simp [sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, sr2lkriG]
theorem sr2lvkdv_s_tab (l : List ℕ) : sr2lkriStep 0 (.tab o a l) g o = ((l.getD (g a).toNat 0 : ℕ) : ℤ) := by
  simp [sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, sr2lkriG]
end

theorem sr2lvkdv_step_ne {i : Sr2lkriIns} {x : ℕ} (h : x ≠ i.o) (g : ℕ → ℤ) :
    sr2lkriStep 0 i g x = g x := by
  simp [sr2lkriStep, Function.update_of_ne h]

/-- Lazy evaluation of a straight-line run at a cell. -/
macro "sr2lvkdv_ev" : tactic => `(tactic|
  simp (disch := (simp only [Sr2lkriIns.o]; try omega)) only [sr2lkriRun,
    sr2lvkdv_step_ne, sr2lvkdv_s_cst, sr2lvkdv_s_add, sr2lvkdv_s_addc, sr2lvkdv_s_mul,
    sr2lvkdv_s_mulc, sr2lvkdv_s_minc, sr2lvkdv_s_div, sr2lvkdv_s_cdiv, sr2lvkdv_s_pow2,
    sr2lvkdv_s_log2, sr2lvkdv_s_tab])

theorem sr2lvkdv_flat_succ {α : Type} (f : ℕ → List α) (j : ℕ) :
    (List.range (j + 1)).flatMap f = (List.range j).flatMap f ++ f j := by
  simp [List.range_succ, List.flatMap_append]

theorem sr2lvkdv_flat_rev_succ {α : Type} (f : ℕ → List α) (j : ℕ) :
    (List.range (j + 1)).reverse.flatMap f = f j ++ (List.range j).reverse.flatMap f := by
  simp [List.range_succ, List.flatMap_append]

/-! ## 2. Prefix sums -/

/-- Prefix of a cell sum over blocks `< j`. -/
def sr2lvkdvPre (g : ℕ → ℤ) (rs : List ℕ) (j : ℕ) : ℤ :=
  ∑ i ∈ range j, (rs.map fun r => g (10 + 5 * i + r)).sum

theorem sr2lvkdvPre_succ (g : ℕ → ℤ) (rs : List ℕ) (j : ℕ) :
    sr2lvkdvPre g rs (j + 1) = sr2lvkdvPre g rs j + (rs.map fun r => g (10 + 5 * j + r)).sum := by
  simp [sr2lvkdvPre, sum_range_succ]

/-- The state facts after the prefix blocks `< j`. -/
structure Sr2lvkdvP1 (nb : ℕ) (g0 g : ℕ → ℤ) (j : ℕ) : Prop where
  nf : g (sr2lvkdqE nb + 1) = sr2lvkdvPre g0 [0, 1] j
  ff : g (sr2lvkdqE nb + 2) = sr2lvkdvPre g0 [1] j
  no : g (sr2lvkdqE nb + 3) = sr2lvkdvPre g0 [2, 3] j
  fo : g (sr2lvkdqE nb + 4) = sr2lvkdvPre g0 [3] j
  ns : g (sr2lvkdqE nb + 10) = sr2lvkdvPre g0 [4] j
  offF : ∀ i < j, g (sr2lvkdqE nb + 16 + 3 * i) = sr2lvkdvPre g0 [0, 1] i
  offO : ∀ i < j, g (sr2lvkdqE nb + 16 + 3 * i + 1) = sr2lvkdvPre g0 [2, 3] i
  keep : ∀ x, x ≠ sr2lvkdqE nb + 1 → x ≠ sr2lvkdqE nb + 2 → x ≠ sr2lvkdqE nb + 3 →
    x ≠ sr2lvkdqE nb + 4 → x ≠ sr2lvkdqE nb + 10 →
    (∀ i < j, x ≠ sr2lvkdqE nb + 16 + 3 * i ∧ x ≠ sr2lvkdqE nb + 16 + 3 * i + 1) → g x = g0 x

set_option maxHeartbeats 1000000 in
/-- One prefix block. -/
theorem sr2lvkdv_P1_step {nb j : ℕ} (hj : j < nb) {g0 g : ℕ → ℤ} (h : Sr2lvkdvP1 nb g0 g j) :
    Sr2lvkdvP1 nb g0 (sr2lkriRun 0 (sr2lvkdqP1 nb j) g) (j + 1) := by
  have hb : ∀ r < 5, g (10 + 5 * j + r) = g0 (10 + 5 * j + r) := fun r hr =>
    h.keep _ (by unfold sr2lvkdqE; omega) (by unfold sr2lvkdqE; omega)
      (by unfold sr2lvkdqE; omega) (by unfold sr2lvkdqE; omega) (by unfold sr2lvkdqE; omega)
      (fun i hi => ⟨by unfold sr2lvkdqE; omega, by unfold sr2lvkdqE; omega⟩)
  have b0 := hb 0 (by omega); have b1 := hb 1 (by omega); have b2 := hb 2 (by omega)
  have b3 := hb 3 (by omega); have b4 := hb 4 (by omega)
  simp only [Nat.add_zero] at b0
  simp only [sr2lvkdqP1]
  have hEj : 10 + 5 * j + 5 ≤ sr2lvkdqE nb := by unfold sr2lvkdqE; omega
  constructor
  · sr2lvkdv_ev
    rw [sr2lvkdvPre_succ, h.nf, b0, b1]; simp; ring
  · sr2lvkdv_ev
    rw [sr2lvkdvPre_succ, h.ff, b1]; simp
  · sr2lvkdv_ev
    rw [sr2lvkdvPre_succ, h.no, b2, b3]; simp; ring
  · sr2lvkdv_ev
    rw [sr2lvkdvPre_succ, h.fo, b3]; simp
  · sr2lvkdv_ev
    rw [sr2lvkdvPre_succ, h.ns, b4]; simp
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · sr2lvkdv_ev
      exact h.offF i hi
    · sr2lvkdv_ev
      rw [h.nf]; ring
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · sr2lvkdv_ev
      exact h.offO i hi
    · sr2lvkdv_ev
      rw [h.no]; ring
  · intro x h1 h2 h3 h4 h5 hx
    have hx' := hx j (by omega)
    sr2lvkdv_ev
    exact h.keep x h1 h2 h3 h4 h5 fun i hi => hx i (by omega)

/-- **The prefix phase.** -/
theorem sr2lvkdv_P1 (nb : ℕ) {g0 : ℕ → ℤ}
    (hz : ∀ r ∈ [1, 2, 3, 4, 10], g0 (sr2lvkdqE nb + r) = 0) :
    ∀ j ≤ nb, Sr2lvkdvP1 nb g0 (sr2lkriRun 0 ((List.range j).flatMap (sr2lvkdqP1 nb)) g0) j
  | 0, _ => by
    simp only [List.range_zero, List.flatMap_nil, sr2lvkdv_run_nil]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hz
    exact ⟨by simp [sr2lvkdvPre, hz.1], by simp [sr2lvkdvPre, hz.2.1],
      by simp [sr2lvkdvPre, hz.2.2.1], by simp [sr2lvkdvPre, hz.2.2.2.1],
      by simp [sr2lvkdvPre, hz.2.2.2.2], fun i hi => absurd hi (by omega),
      fun i hi => absurd hi (by omega), fun _ _ _ _ _ _ _ => rfl⟩
  | j + 1, hj => by
    rw [sr2lvkdv_flat_succ, sr2lkriRun_append]
    exact sr2lvkdv_P1_step (by omega) (sr2lvkdv_P1 nb hz j (by omega))

/-! ## 3. The other phases -/

/-- The machine values in terms of the linear-form cells `g0`. -/
structure Sr2lvkdvC where
  nb : ℕ
  K : ℕ
  B : ℕ
  cap : ℕ
  tab : List ℕ

namespace Sr2lvkdvC

variable (c : Sr2lvkdvC) (g0 : ℕ → ℤ)

def nF : ℤ := sr2lvkdvPre g0 [0, 1] c.nb
def nO : ℤ := sr2lvkdvPre g0 [2, 3] c.nb
def nS : ℤ := sr2lvkdvPre g0 [4] c.nb
def t : ℕ := (c.nS g0).toNat / c.K
def ks (j : ℕ) : ℕ := ((g0 (10 + 5 * j + 4)).toNat + c.t g0 - 1) / c.t g0
/-- Horner value of the key after the blocks `≥ j` (processed from the top). -/
def keyH (j : ℕ) : ℕ := ∑ i ∈ range j, c.ks g0 i * (c.B + 1) ^ i
def key : ℕ := c.keyH g0 c.nb
def i7 : ℤ := min (g0 7) c.cap
def i8 : ℤ := min (g0 8) c.cap
def i9 : ℤ := min (g0 9) c.cap
def si : ℤ := (c.i7 g0 * ((c.cap + 1 : ℕ) : ℤ) + c.i8 g0) * ((c.cap + 1 : ℕ) : ℤ) + c.i9 g0

/-- The program after the zero phase. -/
def rest : List Sr2lkriIns :=
  (List.range c.nb).flatMap (sr2lvkdqP1 c.nb) ++ sr2lvkdqP2 c.nb c.K ++
    (List.range c.nb).flatMap (sr2lvkdqP3 c.nb) ++
    (List.range c.nb).reverse.flatMap (sr2lvkdqP4 c.nb c.B) ++ sr2lvkdqP5 c.nb c.cap c.tab

end Sr2lvkdvC

/-- The facts after the phase `P2`. -/
structure Sr2lvkdvF2 (c : Sr2lvkdvC) (g0 g1 g : ℕ → ℤ) : Prop where
  bt : g (sr2lvkdqE c.nb) = c.nF g0 + c.nO g0
  nT : g (sr2lvkdqE c.nb + 11) = ((2 ^ (g0 4).toNat : ℕ) : ℤ)
  nd : g 0 = ((2 ^ (g0 4).toNat : ℕ) : ℤ) * (c.nF g0 + c.nO g0)
  rad : g 1 = 2
  kc : g (sr2lvkdqE c.nb + 15) = c.K
  t : g (sr2lvkdqE c.nb + 5) = (c.t g0 : ℤ)
  keep : ∀ x, x ≠ sr2lvkdqE c.nb → x ≠ sr2lvkdqE c.nb + 11 → x ≠ 0 → x ≠ 1 → x ≠ sr2lvkdqE c.nb + 15 → x ≠ sr2lvkdqE c.nb + 5 →
    g x = g1 x

set_option maxHeartbeats 1000000 in
/-- **Phase `P2`.** -/
theorem sr2lvkdv_P2 (c : Sr2lvkdvC) {g0 g : ℕ → ℤ} (h : Sr2lvkdvP1 c.nb g0 g c.nb) :
    Sr2lvkdvF2 c g0 g (sr2lkriRun 0 (sr2lvkdqP2 c.nb c.K) g) := by
  have hE : 10 + 5 * c.nb = sr2lvkdqE c.nb := rfl
  have h4 : g 4 = g0 4 := h.keep 4 (by unfold sr2lvkdqE; omega) (by unfold sr2lvkdqE; omega)
    (by unfold sr2lvkdqE; omega) (by unfold sr2lvkdqE; omega) (by unfold sr2lvkdqE; omega)
    (fun i _ => ⟨by unfold sr2lvkdqE; omega, by unfold sr2lvkdqE; omega⟩)
  simp only [sr2lvkdqP2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · sr2lvkdv_ev; rw [h.nf, h.no]; rfl
  · sr2lvkdv_ev; rw [h4]
  · sr2lvkdv_ev; rw [h4, h.nf, h.no]; rfl
  · sr2lvkdv_ev; rfl
  · sr2lvkdv_ev
  · sr2lvkdv_ev; rw [h.ns]; rfl
  · intro x h1 h2 h3 h4 h5 h6
    sr2lvkdv_ev

/-! ## 4. Copies, key, the last phase -/

/-- **Phase `P3`**: the copies. -/
theorem sr2lvkdv_P3 (c : Sr2lvkdvC) {g0 g2 : ℕ → ℤ}
    (hb : ∀ j < c.nb, g2 (10 + 5 * j + 4) = g0 (10 + 5 * j + 4))
    (ht : g2 (sr2lvkdqE c.nb + 5) = (c.t g0 : ℤ)) :
    ∀ j ≤ c.nb, (∀ i < j, sr2lkriRun 0 ((List.range j).flatMap (sr2lvkdqP3 c.nb)) g2
        (sr2lvkdqE c.nb + 16 + 3 * i + 2) = (c.ks g0 i : ℤ)) ∧
      ∀ x, (∀ i < j, x ≠ sr2lvkdqE c.nb + 16 + 3 * i + 2) →
        sr2lkriRun 0 ((List.range j).flatMap (sr2lvkdqP3 c.nb)) g2 x = g2 x
  | 0, _ => ⟨fun i hi => absurd hi (by omega), fun _ _ => rfl⟩
  | j + 1, hj => by
    obtain ⟨ih1, ih2⟩ := sr2lvkdv_P3 c hb ht j (by omega)
    rw [sr2lvkdv_flat_succ, sr2lkriRun_append]
    have hEj : 10 + 5 * j + 5 ≤ sr2lvkdqE c.nb := by unfold sr2lvkdqE; omega
    have rb : sr2lkriRun 0 ((List.range j).flatMap (sr2lvkdqP3 c.nb)) g2 (10 + 5 * j + 4) =
        g0 (10 + 5 * j + 4) := by rw [ih2 _ (fun i hi => by omega), hb j (by omega)]
    have rt : sr2lkriRun 0 ((List.range j).flatMap (sr2lvkdqP3 c.nb)) g2 (sr2lvkdqE c.nb + 5) =
        (c.t g0 : ℤ) := by rw [ih2 _ (fun i hi => by omega), ht]
    generalize sr2lkriRun 0 ((List.range j).flatMap (sr2lvkdqP3 c.nb)) g2 = g at ih1 ih2 rb rt
    simp only [sr2lvkdqP3]
    refine ⟨fun i hi => ?_, fun x hx => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · sr2lvkdv_ev; exact ih1 i hi
      · sr2lvkdv_ev; rw [rb, rt]; simp [Sr2lvkdvC.ks]
    · have := hx j (by omega)
      sr2lvkdv_ev; exact ih2 x fun i hi => hx i (by omega)

/-- **Phase `P4`**: the menu key, Horner from the top block. -/
theorem sr2lvkdv_P4 (c : Sr2lvkdvC) (g0 : ℕ → ℤ) :
    ∀ j ≤ c.nb, ∀ (g : ℕ → ℤ) (k0 : ℕ), g (sr2lvkdqE c.nb + 12) = k0 →
      (∀ i < j, g (sr2lvkdqE c.nb + 16 + 3 * i + 2) = (c.ks g0 i : ℤ)) →
      sr2lkriRun 0 ((List.range j).reverse.flatMap (sr2lvkdqP4 c.nb c.B)) g
          (sr2lvkdqE c.nb + 12) = ((k0 * (c.B + 1) ^ j + c.keyH g0 j : ℕ) : ℤ) ∧
        ∀ x, x ≠ sr2lvkdqE c.nb + 12 →
          sr2lkriRun 0 ((List.range j).reverse.flatMap (sr2lvkdqP4 c.nb c.B)) g x = g x
  | 0, _, g, k0, h0, _ => ⟨by simp [sr2lvkdv_run_nil, h0, Sr2lvkdvC.keyH], fun _ _ => rfl⟩
  | j + 1, hj, g, k0, h0, hks => by
    rw [sr2lvkdv_flat_rev_succ, sr2lkriRun_append]
    have hEj : 10 + 5 * j + 5 ≤ sr2lvkdqE c.nb := by unfold sr2lvkdqE; omega
    have e1 : sr2lkriRun 0 (sr2lvkdqP4 c.nb c.B j) g (sr2lvkdqE c.nb + 12) =
        ((k0 * (c.B + 1) + c.ks g0 j : ℕ) : ℤ) := by
      simp only [sr2lvkdqP4]
      sr2lvkdv_ev
      rw [h0, hks j (by omega)]; push_cast; ring
    have e2 : ∀ x, x ≠ sr2lvkdqE c.nb + 12 → sr2lkriRun 0 (sr2lvkdqP4 c.nb c.B j) g x = g x := by
      intro x hx
      simp only [sr2lvkdqP4]
      sr2lvkdv_ev
    obtain ⟨ih1, ih2⟩ := sr2lvkdv_P4 c g0 j (by omega) _ _ e1 (fun i hi => by
      rw [e2 _ (by omega), hks i (by omega)])
    refine ⟨?_, fun x hx => by rw [ih2 x hx, e2 x hx]⟩
    rw [ih1]
    simp only [Sr2lvkdvC.keyH, Finset.sum_range_succ]
    push_cast; ring

/-- The facts after the last phase. -/
structure Sr2lvkdvF5 (c : Sr2lvkdvC) (g0 g4 g : ℕ → ℤ) : Prop where
  ie : g (sr2lvkdqE c.nb + 6) = ((c.tab.getD (c.key g0) 0 : ℕ) : ℤ)
  lg : g (sr2lvkdqE c.nb + 13) = ((Nat.log2 (g0 3).toNat : ℕ) : ℤ)
  lg1 : g (sr2lvkdqE c.nb + 14) = ((Nat.log2 (g0 3).toNat : ℕ) : ℤ) + 1
  nc : g (sr2lvkdqE c.nb + 7) = (((g0 3).toNat / (Nat.log2 (g0 3).toNat + 1) : ℕ) : ℤ)
  pH : g (sr2lvkdqE c.nb + 8) = ((2 ^ (g0 5).toNat : ℕ) : ℤ)
  pL : g (sr2lvkdqE c.nb + 9) = ((2 ^ (g0 6).toNat : ℕ) : ℤ)
  i7 : g 7 = c.i7 g0
  i8 : g 8 = c.i8 g0
  i9 : g 9 = c.i9 g0
  si : g 2 = c.si g0
  keep : ∀ x, x ≠ sr2lvkdqE c.nb + 6 → x ≠ sr2lvkdqE c.nb + 13 → x ≠ sr2lvkdqE c.nb + 14 →
    x ≠ sr2lvkdqE c.nb + 7 → x ≠ sr2lvkdqE c.nb + 8 → x ≠ sr2lvkdqE c.nb + 9 → x ≠ 7 → x ≠ 8 →
    x ≠ 9 → x ≠ 2 → g x = g4 x

set_option maxHeartbeats 2000000 in
/-- **Phase `P5`.** -/
theorem sr2lvkdv_P5 (c : Sr2lvkdvC) {g0 g4 : ℕ → ℤ}
    (hk : g4 (sr2lvkdqE c.nb + 12) = (c.key g0 : ℤ))
    (hl : ∀ x ∈ [3, 5, 6, 7, 8, 9], g4 x = g0 x) (h3 : 0 ≤ g0 3) :
    Sr2lvkdvF5 c g0 g4 (sr2lkriRun 0 (sr2lvkdqP5 c.nb c.cap c.tab) g4) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hl
  obtain ⟨l3, l5, l6, l7, l8, l9⟩ := hl
  have hE : 10 ≤ sr2lvkdqE c.nb := by unfold sr2lvkdqE; omega
  simp only [sr2lvkdqP5]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · sr2lvkdv_ev; rw [hk]; simp
  · sr2lvkdv_ev; rw [l3]
  · sr2lvkdv_ev; rw [l3]; push_cast; ring
  · sr2lvkdv_ev; rw [l3]
    have : ((((g0 3).toNat.log2 : ℕ) : ℤ) + ((1 : ℕ) : ℤ)).toNat = (g0 3).toNat.log2 + 1 := by
      omega
    rw [this]
  · sr2lvkdv_ev; rw [l5]
  · sr2lvkdv_ev; rw [l6]
  · sr2lvkdv_ev; rw [l7]; rfl
  · sr2lvkdv_ev; rw [l8]; rfl
  · sr2lvkdv_ev; rw [l9]; rfl
  · sr2lvkdv_ev; rw [l7, l8, l9]; rfl
  · intro x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    sr2lvkdv_ev

/-! ## 5. Safety -/

/-- The word bound of the machine at linear-form bound `V`. -/
def sr2lvkdvVm (c : Sr2lvkdvC) (V : ℕ) : ℕ :=
  2 ^ V * (4 * c.nb * V + 1) + 4 * c.nb * V + c.K + (V + 1) * (c.B + 1) ^ (c.nb + 1) +
    c.tab.length + c.tab.sum + (c.cap + 1) ^ 3 + 4 * V + 4

/-- The linear-form cells are in `[0, V]`. -/
def Sr2lvkdvBd (nb : ℕ) (g0 : ℕ → ℤ) (V : ℕ) : Prop :=
  ∀ x, 3 ≤ x → x < sr2lvkdqE nb → 0 ≤ g0 x ∧ g0 x ≤ V

theorem sr2lvkdv_pre_bd {nb : ℕ} {g0 : ℕ → ℤ} {V : ℕ} (hV : Sr2lvkdvBd nb g0 V) (rs : List ℕ)
    (hrs : ∀ r ∈ rs, r < 5) : ∀ j ≤ nb, 0 ≤ sr2lvkdvPre g0 rs j ∧
      sr2lvkdvPre g0 rs j ≤ (j : ℤ) * (rs.length * V)
  | 0, _ => by simp [sr2lvkdvPre]
  | j + 1, hj => by
    obtain ⟨ih1, ih2⟩ := sr2lvkdv_pre_bd hV rs hrs j (by omega)
    rw [sr2lvkdvPre_succ]
    have hs : ∀ l : List ℕ, (∀ r ∈ l, r < 5) → 0 ≤ (l.map fun r => g0 (10 + 5 * j + r)).sum ∧
        (l.map fun r => g0 (10 + 5 * j + r)).sum ≤ l.length * (V : ℤ) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        obtain ⟨i1, i2⟩ := ih (fun r hr => hl r (by simp [hr]))
        have := hV (10 + 5 * j + a) (by omega) (by unfold sr2lvkdqE; have := hl a (by simp); omega)
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        push_cast; constructor <;> nlinarith [this.1, this.2]
    obtain ⟨s1, s2⟩ := hs rs hrs
    push_cast
    constructor <;> nlinarith

set_option maxHeartbeats 2000000 in
/-- Safety of one prefix block. -/
theorem sr2lvkdv_P1_ok {nb j : ℕ} (hj : j < nb) {g0 g : ℕ → ℤ} (h : Sr2lvkdvP1 nb g0 g j)
    {V : ℕ} (hV : Sr2lvkdvBd nb g0 V) {W : ℤ} (hW : ((4 * nb * V : ℕ) : ℤ) ≤ W) :
    sr2lkriOkL W 0 (sr2lvkdqP1 nb j) g := by
  have hb : ∀ r < 5, g (10 + 5 * j + r) = g0 (10 + 5 * j + r) := fun r hr =>
    h.keep _ (by unfold sr2lvkdqE; omega) (by unfold sr2lvkdqE; omega)
      (by unfold sr2lvkdqE; omega) (by unfold sr2lvkdqE; omega) (by unfold sr2lvkdqE; omega)
      (fun i hi => ⟨by unfold sr2lvkdqE; omega, by unfold sr2lvkdqE; omega⟩)
  have b0 := hb 0 (by omega); have b1 := hb 1 (by omega); have b2 := hb 2 (by omega)
  have b3 := hb 3 (by omega); have b4 := hb 4 (by omega)
  simp only [Nat.add_zero] at b0
  have hEj : 10 + 5 * j + 5 ≤ sr2lvkdqE nb := by unfold sr2lvkdqE; omega
  have c0 := hV (10 + 5 * j) (by omega) (by omega)
  have c1 := hV (10 + 5 * j + 1) (by omega) (by omega)
  have c2 := hV (10 + 5 * j + 2) (by omega) (by omega)
  have c3 := hV (10 + 5 * j + 3) (by omega) (by omega)
  have c4 := hV (10 + 5 * j + 4) (by omega) (by omega)
  have hjn : ((j + 1 : ℕ) : ℤ) ≤ nb := by exact_mod_cast hj
  have hVn : (0 : ℤ) ≤ V := by positivity
  have pb : ∀ rs : List ℕ, (∀ r ∈ rs, r < 5) → rs.length ≤ 2 →
      0 ≤ sr2lvkdvPre g0 rs j ∧ sr2lvkdvPre g0 rs (j + 1) ≤ ((4 * nb * V : ℕ) : ℤ) := by
    intro rs hrs hl
    obtain ⟨p1, -⟩ := sr2lvkdv_pre_bd hV rs hrs j (by omega)
    obtain ⟨-, p2⟩ := sr2lvkdv_pre_bd hV rs hrs (j + 1) (by omega)
    refine ⟨p1, p2.trans ?_⟩
    have hl' : (rs.length : ℤ) ≤ 2 := by exact_mod_cast hl
    have e1 : ((j + 1 : ℕ) : ℤ) * (rs.length * V) ≤ (nb : ℤ) * (2 * V) :=
      mul_le_mul hjn (mul_le_mul_of_nonneg_right hl' hVn) (by positivity) (by positivity)
    have e2 : (nb : ℤ) * (2 * V) ≤ ((4 * nb * V : ℕ) : ℤ) := by
      push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) nb) hVn]
    exact e1.trans e2
  obtain ⟨n1, n2⟩ := pb [0, 1] (by simp) (by simp)
  obtain ⟨f1, f2⟩ := pb [1] (by simp) (by simp)
  obtain ⟨o1, o2⟩ := pb [2, 3] (by simp) (by simp)
  obtain ⟨q1, q2⟩ := pb [3] (by simp) (by simp)
  obtain ⟨s1, s2⟩ := pb [4] (by simp) (by simp)
  simp only [sr2lvkdvPre_succ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero] at n2 f2 o2 q2 s2
  simp only [sr2lvkdqP1, sr2lkriOkL, sr2lkriG, Nat.zero_add, Sr2lkriIns.Ok]
  sr2lvkdv_ev
  simp only [h.nf, h.ff, h.no, h.fo, h.ns, b0, b1, b2, b3, b4, abs_le, Nat.cast_zero, add_zero]
  generalize ((4 * nb * V : ℕ) : ℤ) = M at *
  refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩

/-- Safety of the prefix phase. -/
theorem sr2lvkdv_P1L_ok (nb : ℕ) {g0 : ℕ → ℤ}
    (hz : ∀ r ∈ [1, 2, 3, 4, 10], g0 (sr2lvkdqE nb + r) = 0) {V : ℕ} (hV : Sr2lvkdvBd nb g0 V)
    {W : ℤ} (hW : ((4 * nb * V : ℕ) : ℤ) ≤ W) :
    ∀ j ≤ nb, sr2lkriOkL W 0 ((List.range j).flatMap (sr2lvkdqP1 nb)) g0
  | 0, _ => trivial
  | j + 1, hj => by
    rw [sr2lvkdv_flat_succ, sr2lkriOkL_append]
    exact ⟨sr2lvkdv_P1L_ok nb hz hV hW j (by omega),
      sr2lvkdv_P1_ok (by omega) (sr2lvkdv_P1 nb hz j (by omega)) hV hW⟩

theorem sr2lvkdv_vm (c : Sr2lvkdvC) (V : ℕ) :
    2 ^ V * (4 * c.nb * V + 1) + 4 * c.nb * V + c.K + 4 * V + 4 ≤ sr2lvkdvVm c V ∧
      (V + 1) * (c.B + 1) ^ (c.nb + 1) ≤ sr2lvkdvVm c V ∧
      c.tab.length + c.tab.sum ≤ sr2lvkdvVm c V ∧ (c.cap + 1) ^ 3 ≤ sr2lvkdvVm c V := by
  unfold sr2lvkdvVm
  generalize 2 ^ V * (4 * c.nb * V + 1) = A
  generalize (V + 1) * (c.B + 1) ^ (c.nb + 1) = B
  generalize (c.cap + 1) ^ 3 = C
  generalize 4 * c.nb * V = D
  omega

theorem sr2lvkdv_pow_le {e V : ℕ} (h : e ≤ V) : 2 ^ e ≤ 2 ^ V := Nat.pow_le_pow_right (by norm_num) h

set_option maxHeartbeats 2000000 in
/-- Safety of phase `P2`. -/
theorem sr2lvkdv_P2_ok (c : Sr2lvkdvC) {g0 g : ℕ → ℤ} (h : Sr2lvkdvP1 c.nb g0 g c.nb) {V : ℕ}
    (hV : Sr2lvkdvBd c.nb g0 V) (hK : 1 ≤ c.K) {W : ℤ} (hW : (sr2lvkdvVm c V : ℤ) ≤ W) :
    sr2lkriOkL W 0 (sr2lvkdqP2 c.nb c.K) g := by
  have h4 : g 4 = g0 4 := h.keep 4 (by unfold sr2lvkdqE; omega) (by unfold sr2lvkdqE; omega)
    (by unfold sr2lvkdqE; omega) (by unfold sr2lvkdqE; omega) (by unfold sr2lvkdqE; omega)
    (fun i _ => ⟨by unfold sr2lvkdqE; omega, by unfold sr2lvkdqE; omega⟩)
  have v4 := hV 4 (by omega) (by unfold sr2lvkdqE; omega)
  have e4 : ((g0 4).toNat : ℤ) = g0 4 := Int.toNat_of_nonneg v4.1
  have e4V : (g0 4).toNat ≤ V := by omega
  obtain ⟨m12, -, -, -⟩ := sr2lvkdv_vm c V
  have hE10 : 10 ≤ sr2lvkdqE c.nb := by unfold sr2lvkdqE; omega
  have hVn : (0 : ℤ) ≤ V := by positivity
  obtain ⟨a1, a2⟩ := sr2lvkdv_pre_bd hV [0, 1] (by simp) c.nb le_rfl
  obtain ⟨b1, b2⟩ := sr2lvkdv_pre_bd hV [2, 3] (by simp) c.nb le_rfl
  obtain ⟨s1, s2⟩ := sr2lvkdv_pre_bd hV [4] (by simp) c.nb le_rfl
  simp only [List.length_cons, List.length_nil] at a2 b2 s2
  push_cast at a2 b2 s2
  have hsum : sr2lvkdvPre g0 [0, 1] c.nb + sr2lvkdvPre g0 [2, 3] c.nb ≤ ((4 * c.nb * V : ℕ) : ℤ) := by
    push_cast; nlinarith
  have hpw : ((2 ^ (g0 4).toNat : ℕ) : ℤ) ≤ ((2 ^ V : ℕ) : ℤ) := by
    exact_mod_cast sr2lvkdv_pow_le e4V
  have hprod : ((2 ^ (g0 4).toNat : ℕ) : ℤ) * (sr2lvkdvPre g0 [0, 1] c.nb +
      sr2lvkdvPre g0 [2, 3] c.nb) ≤ ((2 ^ V * (4 * c.nb * V + 1) : ℕ) : ℤ) := by
    have := mul_le_mul hpw (hsum.trans (show ((4 * c.nb * V : ℕ) : ℤ) ≤ ((4 * c.nb * V + 1 : ℕ) : ℤ)
      by exact_mod_cast Nat.le_succ _)) (by positivity) (by positivity)
    simpa using this
  have hm2 : ((2 ^ V * (4 * c.nb * V + 1) + 4 * c.nb * V + c.K + 4 * V + 4 : ℕ) : ℤ) ≤ W :=
    le_trans (by exact_mod_cast m12) hW
  have hp1 : ((2 ^ (g0 4).toNat : ℕ) : ℤ) ≥ 1 := by exact_mod_cast Nat.one_le_two_pow
  have hpe : ((2 ^ (g0 4).toNat + (g0 4).toNat + 1 : ℕ) : ℤ) ≤ W := by
    have : ((2 ^ V : ℕ) : ℤ) ≤ ((2 ^ V * (4 * c.nb * V + 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_right _ (by omega)
    push_cast at hpw hm2 this ⊢; linarith
  simp only [sr2lvkdqP2, sr2lkriOkL, sr2lkriG, Nat.zero_add, Sr2lkriIns.Ok]
  sr2lvkdv_ev
  simp only [h.nf, h.no, h.ns, h4, abs_le]
  simp only [Nat.cast_add] at hm2
  have hnv : ((4 * c.nb * V : ℕ) : ℤ) = 4 * ((c.nb : ℤ) * V) := by push_cast; ring
  have hnv0 : (0 : ℤ) ≤ (c.nb : ℤ) * V := by positivity
  have z1 := Nat.cast_nonneg (α := ℤ) (2 ^ V * (4 * c.nb * V + 1))
  have z2 := Nat.cast_nonneg (α := ℤ) (4 * V)
  have z3 := Nat.cast_nonneg (α := ℤ) c.K
  have hX0 : 0 ≤ ((2 ^ (g0 4).toNat : ℕ) : ℤ) * (sr2lvkdvPre g0 [0, 1] c.nb +
      sr2lvkdvPre g0 [2, 3] c.nb) := mul_nonneg (by positivity) (by linarith)
  rw [hnv] at hsum
  have z1' : (0 : ℤ) ≤ 2 ^ V * (4 * (c.nb : ℤ) * V + 1) := by positivity
  push_cast at hprod hpe ⊢
  have hm3 : (2 : ℤ) ^ V * (4 * (c.nb : ℤ) * V + 1) + 4 * ((c.nb : ℤ) * V) + c.K + 4 * V + 4 ≤ W := by
    have := hm2; push_cast at this; linarith
  push_cast at hX0
  refine ⟨⟨by linarith, by linarith⟩, ⟨v4.1, hpe⟩, ⟨by linarith, by linarith⟩,
    by linarith, by linarith, ⟨s1, by exact_mod_cast hK, by linarith⟩, trivial⟩

/-- Safety of phase `P3`. -/
theorem sr2lvkdv_P3_ok (c : Sr2lvkdvC) {g0 g2 : ℕ → ℤ}
    (hb : ∀ j < c.nb, g2 (10 + 5 * j + 4) = g0 (10 + 5 * j + 4))
    (ht : g2 (sr2lvkdqE c.nb + 5) = (c.t g0 : ℤ)) {V : ℕ} (hV : Sr2lvkdvBd c.nb g0 V)
    {W : ℤ} (hW : (V : ℤ) + 2 * (c.t g0 : ℤ) + 1 ≤ W) :
    ∀ j ≤ c.nb, sr2lkriOkL W 0 ((List.range j).flatMap (sr2lvkdqP3 c.nb)) g2
  | 0, _ => trivial
  | j + 1, hj => by
    rw [sr2lvkdv_flat_succ, sr2lkriOkL_append]
    refine ⟨sr2lvkdv_P3_ok c hb ht hV hW j (by omega), ?_⟩
    obtain ⟨-, ih2⟩ := sr2lvkdv_P3 c hb ht j (by omega)
    have hEj : 10 + 5 * j + 5 ≤ sr2lvkdqE c.nb := by unfold sr2lvkdqE; omega
    have rb : sr2lkriRun 0 ((List.range j).flatMap (sr2lvkdqP3 c.nb)) g2 (10 + 5 * j + 4) =
        g0 (10 + 5 * j + 4) := by rw [ih2 _ (fun i hi => by omega), hb j (by omega)]
    have rt : sr2lkriRun 0 ((List.range j).flatMap (sr2lvkdqP3 c.nb)) g2 (sr2lvkdqE c.nb + 5) =
        (c.t g0 : ℤ) := by rw [ih2 _ (fun i hi => by omega), ht]
    have v := hV (10 + 5 * j + 4) (by omega) (by omega)
    simp only [sr2lvkdqP3, sr2lkriOkL, sr2lkriG, Nat.zero_add, Sr2lkriIns.Ok, rb, rt]
    exact ⟨⟨v.1, by positivity, by linarith⟩, trivial⟩

theorem sr2lvkdv_ks_le (c : Sr2lvkdvC) (g0 : ℕ → ℤ) (j : ℕ) :
    c.ks g0 j ≤ (g0 (10 + 5 * j + 4)).toNat := by
  unfold Sr2lvkdvC.ks
  generalize (g0 (10 + 5 * j + 4)).toNat = a
  generalize c.t g0 = t
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [Nat.div_eq_of_lt (by omega)]
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul ht]
      have : a ≤ a * t := Nat.le_mul_of_pos_right a ht
      rw [Nat.succ_mul]; omega

set_option maxHeartbeats 1000000 in
/-- Safety of phase `P4`. -/
theorem sr2lvkdv_P4_ok (c : Sr2lvkdvC) (g0 : ℕ → ℤ) (hB : 1 ≤ c.B) {V : ℕ}
    (hks : ∀ i < c.nb, c.ks g0 i ≤ V) {M : ℕ} {W : ℤ} (hMW : (M : ℤ) ≤ W)
    (hBW : ((c.B + 1 : ℕ) : ℤ) ≤ W) :
    ∀ j ≤ c.nb, ∀ (g : ℕ → ℤ) (k0 : ℕ), g (sr2lvkdqE c.nb + 12) = k0 →
      (∀ i < j, g (sr2lvkdqE c.nb + 16 + 3 * i + 2) = (c.ks g0 i : ℤ)) →
      (k0 + V) * (c.B + 1) ^ j ≤ M →
      sr2lkriOkL W 0 ((List.range j).reverse.flatMap (sr2lvkdqP4 c.nb c.B)) g
  | 0, _, _, _, _, _, _ => by simp [sr2lkriOkL]
  | j + 1, hj, g, k0, h0, hk, hM => by
    rw [sr2lvkdv_flat_rev_succ, sr2lkriOkL_append]
    have hEj : 10 + 5 * j + 5 ≤ sr2lvkdqE c.nb := by unfold sr2lvkdqE; omega
    have kj := hks j (by omega)
    have hp : 1 ≤ (c.B + 1) ^ j := Nat.one_le_pow _ _ (by omega)
    have m1 : k0 * (c.B + 1) + c.ks g0 j ≤ M := by
      have : (k0 + V) * (c.B + 1) ≤ (k0 + V) * (c.B + 1) ^ (j + 1) := by
        rw [pow_succ]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hp)
      nlinarith
    have e1 : sr2lkriRun 0 (sr2lvkdqP4 c.nb c.B j) g (sr2lvkdqE c.nb + 12) =
        ((k0 * (c.B + 1) + c.ks g0 j : ℕ) : ℤ) := by
      simp only [sr2lvkdqP4]
      sr2lvkdv_ev
      rw [h0, hk j (by omega)]; push_cast; ring
    have e2 : ∀ x, x ≠ sr2lvkdqE c.nb + 12 → sr2lkriRun 0 (sr2lvkdqP4 c.nb c.B j) g x = g x := by
      intro x hx
      simp only [sr2lvkdqP4]
      sr2lvkdv_ev
    refine ⟨?_, sr2lvkdv_P4_ok c g0 hB hks hMW hBW j (by omega) _ _ e1 (fun i hi => by
      rw [e2 _ (by omega), hk i (by omega)]) ?_⟩
    · simp only [sr2lvkdqP4, sr2lkriOkL, sr2lkriG, Nat.zero_add, Sr2lkriIns.Ok]
      sr2lvkdv_ev
      rw [h0, hk j (by omega)]
      have m2 : ((k0 * (c.B + 1) : ℕ) : ℤ) ≤ (M : ℤ) := by exact_mod_cast (by omega : k0 * (c.B + 1) ≤ M)
      have m3 : ((k0 * (c.B + 1) + c.ks g0 j : ℕ) : ℤ) ≤ (M : ℤ) := by exact_mod_cast m1
      push_cast at m2 m3 hBW
      have z : (0 : ℤ) ≤ (k0 : ℤ) * ((c.B : ℤ) + 1) := by positivity
      refine ⟨⟨by push_cast; linarith, ?_⟩, ?_, trivial⟩
      · rw [abs_le]; push_cast; constructor <;> linarith
      · rw [abs_le]; push_cast; constructor <;> nlinarith
    · have h2 : 2 * V ≤ V * (c.B + 1) := by nlinarith
      calc (k0 * (c.B + 1) + c.ks g0 j + V) * (c.B + 1) ^ j
          ≤ (k0 + V) * (c.B + 1) * (c.B + 1) ^ j := by
            apply Nat.mul_le_mul_right; nlinarith
        _ = (k0 + V) * (c.B + 1) ^ (j + 1) := by ring
        _ ≤ M := hM

theorem sr2lvkdv_tab_le (l : List ℕ) : ∀ x ∈ l, x ≤ l.sum := fun _ hx => List.le_sum_of_mem hx

set_option maxHeartbeats 2000000 in
/-- Safety of phase `P5`. -/
theorem sr2lvkdv_P5_ok (c : Sr2lvkdvC) {g0 g4 : ℕ → ℤ}
    (hk : g4 (sr2lvkdqE c.nb + 12) = (c.key g0 : ℤ))
    (hl : ∀ x ∈ [3, 5, 6, 7, 8, 9], g4 x = g0 x) {V : ℕ}
    (hb : ∀ x ∈ [3, 5, 6, 7, 8, 9], 0 ≤ g0 x ∧ g0 x ≤ V) {W : ℤ}
    (hW1 : ((c.tab.length + c.tab.sum : ℕ) : ℤ) ≤ W) (hW2 : (4 * V + 4 : ℤ) ≤ W)
    (hW3 : ((2 ^ V + V + 1 : ℕ) : ℤ) ≤ W) (hW4 : (((c.cap + 1) ^ 3 : ℕ) : ℤ) ≤ W) :
    sr2lkriOkL W 0 (sr2lvkdqP5 c.nb c.cap c.tab) g4 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hl hb
  obtain ⟨l3, l5, l6, l7, l8, l9⟩ := hl
  obtain ⟨b3, b5, b6, b7, b8, b9⟩ := hb
  have hE : 10 ≤ sr2lvkdqE c.nb := by unfold sr2lvkdqE; omega
  have lgn : ((Nat.log2 (g0 3).toNat : ℕ) : ℤ) ≤ g0 3 := by
    have := Nat.log2_le_self (g0 3).toNat; omega
  have pw : ∀ x, 0 ≤ x → x ≤ (V : ℤ) →
      ((2 ^ x.toNat + x.toNat + 1 : ℕ) : ℤ) ≤ W := by
    intro x h0 h1
    have : x.toNat ≤ V := by omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) this
    exact le_trans (by exact_mod_cast (by omega : 2 ^ x.toNat + x.toNat + 1 ≤ 2 ^ V + V + 1)) hW3
  have hc : (0 : ℤ) ≤ c.cap := by positivity
  have cb : ∀ x, 0 ≤ x → 0 ≤ min x (c.cap : ℤ) ∧ min x (c.cap : ℤ) ≤ c.cap :=
    fun x hx => ⟨le_min hx hc, min_le_right _ _⟩
  obtain ⟨i70, i71⟩ := cb _ b7.1
  obtain ⟨i80, i81⟩ := cb _ b8.1
  obtain ⟨i90, i91⟩ := cb _ b9.1
  rw [Nat.cast_add] at hW1
  push_cast at hW4
  have z1 : (0 : ℤ) ≤ c.tab.sum := by positivity
  have hcap3 : ((c.cap : ℤ) + 1) ^ 3 = ((c.cap : ℤ) + 1) * ((c.cap : ℤ) + 1) * ((c.cap : ℤ) + 1) := by
    ring
  have q1 : min (g0 7) (c.cap : ℤ) * ((c.cap : ℤ) + 1) + min (g0 8) c.cap ≤
      ((c.cap : ℤ) + 1) * ((c.cap : ℤ) + 1) - 1 := by nlinarith
  have q2 : (min (g0 7) (c.cap : ℤ) * ((c.cap : ℤ) + 1) + min (g0 8) c.cap) * ((c.cap : ℤ) + 1) +
      min (g0 9) c.cap ≤ ((c.cap : ℤ) + 1) ^ 3 := by rw [hcap3]; nlinarith
  have hc1 : (c.cap : ℤ) + 1 ≤ W := by nlinarith
  have q0 : 0 ≤ min (g0 7) (c.cap : ℤ) * ((c.cap : ℤ) + 1) + min (g0 8) c.cap := by positivity
  simp only [sr2lvkdqP5, sr2lkriOkL, sr2lkriG, Nat.zero_add, Sr2lkriIns.Ok]
  sr2lvkdv_ev
  simp only [hk, l3, l5, l6, l7, l8, l9, abs_le]
  push_cast
  refine ⟨⟨by positivity, fun x hx => ?_, by linarith⟩, ⟨b3.1, by linarith⟩, ⟨by linarith, ?_⟩,
    ⟨b3.1, ?_, ?_⟩, ⟨b5.1, pw _ b5.1 b5.2⟩, ⟨b6.1, pw _ b6.1 b6.2⟩, by linarith, by linarith,
    by linarith, ⟨by linarith, ?_⟩, ?_, ⟨by linarith, ?_⟩, ?_, trivial⟩
  · have := sr2lvkdv_tab_le c.tab x hx
    have : (x : ℤ) ≤ c.tab.sum := by exact_mod_cast this
    linarith
  · constructor <;> linarith
  · have : (1 : ℤ) ≤ ((((g0 3).toNat.log2 : ℕ) : ℤ) + 1) := by linarith
    simp
  · linarith
  · constructor <;> nlinarith
  · constructor <;> nlinarith
  · constructor <;> nlinarith
  · constructor <;> nlinarith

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
# Dense visible kind, param block: the whole machine after the zero phase

Composes the phases of `ModSr2LayVisKindDenseRamPbRun` (prefix `sr2lvkdw`): the final cell
values (`sr2lvkdw_fin`) and the safety (`sr2lvkdw_ok`) of `Sr2lvkdvC.rest` from a block `g0`
whose non-linear-form cells are zero.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Stages of the run. -/
def sr2lvkdwG1 (c : Sr2lvkdvC) (g0 : ℕ → ℤ) : ℕ → ℤ :=
  sr2lkriRun 0 ((List.range c.nb).flatMap (sr2lvkdqP1 c.nb)) g0
def sr2lvkdwG2 (c : Sr2lvkdvC) (g0 : ℕ → ℤ) : ℕ → ℤ :=
  sr2lkriRun 0 (sr2lvkdqP2 c.nb c.K) (sr2lvkdwG1 c g0)
def sr2lvkdwG3 (c : Sr2lvkdvC) (g0 : ℕ → ℤ) : ℕ → ℤ :=
  sr2lkriRun 0 ((List.range c.nb).flatMap (sr2lvkdqP3 c.nb)) (sr2lvkdwG2 c g0)
def sr2lvkdwG4 (c : Sr2lvkdvC) (g0 : ℕ → ℤ) : ℕ → ℤ :=
  sr2lkriRun 0 ((List.range c.nb).reverse.flatMap (sr2lvkdqP4 c.nb c.B)) (sr2lvkdwG3 c g0)
def sr2lvkdwG5 (c : Sr2lvkdvC) (g0 : ℕ → ℤ) : ℕ → ℤ :=
  sr2lkriRun 0 (sr2lvkdqP5 c.nb c.cap c.tab) (sr2lvkdwG4 c g0)

theorem sr2lvkdw_rest (c : Sr2lvkdvC) (g0 : ℕ → ℤ) :
    sr2lkriRun 0 c.rest g0 = sr2lvkdwG5 c g0 := by
  simp only [Sr2lvkdvC.rest, sr2lkriRun_append, sr2lvkdwG5, sr2lvkdwG4, sr2lvkdwG3, sr2lvkdwG2,
    sr2lvkdwG1]

/-- The zero-phase hypothesis on the start block. -/
def Sr2lvkdwZ (nb : ℕ) (g0 : ℕ → ℤ) : Prop :=
  ∀ x, (x < 3 ∨ (sr2lvkdqE nb ≤ x ∧ x < sr2lvkdqE nb + 16 + 3 * nb)) → g0 x = 0

macro "sr2lvkdw_ne" : tactic =>
  `(tactic| (simp only [List.mem_cons, List.not_mem_nil, or_false] <;> unfold sr2lvkdqE at * <;> omega))

section
variable (c : Sr2lvkdvC) {g0 : ℕ → ℤ} (hz : Sr2lvkdwZ c.nb g0)
include hz

theorem sr2lvkdw_h1 : Sr2lvkdvP1 c.nb g0 (sr2lvkdwG1 c g0) c.nb :=
  sr2lvkdv_P1 c.nb (by
    intro r hr
    apply hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    unfold sr2lvkdqE; omega) c.nb le_rfl

theorem sr2lvkdw_f2 : Sr2lvkdvF2 c g0 (sr2lvkdwG1 c g0) (sr2lvkdwG2 c g0) :=
  sr2lvkdv_P2 c (sr2lvkdw_h1 c hz)

theorem sr2lvkdw_k1 (x : ℕ) (hx : x ∉ [sr2lvkdqE c.nb + 1, sr2lvkdqE c.nb + 2,
    sr2lvkdqE c.nb + 3, sr2lvkdqE c.nb + 4, sr2lvkdqE c.nb + 10])
    (hx2 : ∀ i < c.nb, x ≠ sr2lvkdqE c.nb + 16 + 3 * i ∧ x ≠ sr2lvkdqE c.nb + 16 + 3 * i + 1) :
    sr2lvkdwG1 c g0 x = g0 x := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  exact (sr2lvkdw_h1 c hz).keep x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2 hx2

theorem sr2lvkdw_k2 (x : ℕ) (hx : x ∉ [sr2lvkdqE c.nb, sr2lvkdqE c.nb + 11, 0, 1,
    sr2lvkdqE c.nb + 15, sr2lvkdqE c.nb + 5]) :
    sr2lvkdwG2 c g0 x = sr2lvkdwG1 c g0 x := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  exact (sr2lvkdw_f2 c hz).keep x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2

theorem sr2lvkdw_hb : ∀ j < c.nb, sr2lvkdwG2 c g0 (10 + 5 * j + 4) = g0 (10 + 5 * j + 4) := by
  intro j hj
  rw [sr2lvkdw_k2 c hz _ (by sr2lvkdw_ne), sr2lvkdw_k1 c hz _ (by sr2lvkdw_ne)
    (fun i hi => ⟨by unfold sr2lvkdqE; omega, by unfold sr2lvkdqE; omega⟩)]

theorem sr2lvkdw_p3 :
    (∀ i < c.nb, sr2lvkdwG3 c g0 (sr2lvkdqE c.nb + 16 + 3 * i + 2) = (c.ks g0 i : ℤ)) ∧
      ∀ x, (∀ i < c.nb, x ≠ sr2lvkdqE c.nb + 16 + 3 * i + 2) →
        sr2lvkdwG3 c g0 x = sr2lvkdwG2 c g0 x :=
  sr2lvkdv_P3 c (sr2lvkdw_hb c hz) (sr2lvkdw_f2 c hz).t c.nb le_rfl

theorem sr2lvkdw_k3 (x : ℕ) (hx : ∀ i < c.nb, x ≠ sr2lvkdqE c.nb + 16 + 3 * i + 2) :
    sr2lvkdwG3 c g0 x = sr2lvkdwG2 c g0 x := (sr2lvkdw_p3 c hz).2 x hx

theorem sr2lvkdw_e12 : sr2lvkdwG3 c g0 (sr2lvkdqE c.nb + 12) = ((0 : ℕ) : ℤ) := by
  rw [sr2lvkdw_k3 c hz _ (fun i hi => by unfold sr2lvkdqE; omega),
    sr2lvkdw_k2 c hz _ (by sr2lvkdw_ne),
    sr2lvkdw_k1 c hz _ (by sr2lvkdw_ne)
      (fun i hi => ⟨by unfold sr2lvkdqE; omega, by unfold sr2lvkdqE; omega⟩),
    hz _ (by unfold sr2lvkdqE; omega)]
  rfl

theorem sr2lvkdw_p4 : sr2lvkdwG4 c g0 (sr2lvkdqE c.nb + 12) = (c.key g0 : ℤ) ∧
    ∀ x, x ≠ sr2lvkdqE c.nb + 12 → sr2lvkdwG4 c g0 x = sr2lvkdwG3 c g0 x := by
  obtain ⟨h1, h2⟩ := sr2lvkdv_P4 c g0 c.nb le_rfl (sr2lvkdwG3 c g0) 0 (sr2lvkdw_e12 c hz)
    (sr2lvkdw_p3 c hz).1
  refine ⟨?_, h2⟩
  rw [sr2lvkdwG4, h1]
  simp [Sr2lvkdvC.key]

theorem sr2lvkdw_k4 (x : ℕ) (hx : x ≠ sr2lvkdqE c.nb + 12) :
    sr2lvkdwG4 c g0 x = sr2lvkdwG3 c g0 x := (sr2lvkdw_p4 c hz).2 x hx

/-- Cells untouched by all phases after `P1`, below `E`. -/
theorem sr2lvkdw_low (x : ℕ) (h3 : 3 ≤ x) (hx : x < sr2lvkdqE c.nb) :
    sr2lvkdwG4 c g0 x = g0 x := by
  rw [sr2lvkdw_k4 c hz _ (by omega), sr2lvkdw_k3 c hz _ (fun i hi => by omega),
    sr2lvkdw_k2 c hz _ (by sr2lvkdw_ne),
    sr2lvkdw_k1 c hz _ (by sr2lvkdw_ne) (fun i hi => ⟨by omega, by omega⟩)]

theorem sr2lvkdw_f5 (h3 : 0 ≤ g0 3) :
    Sr2lvkdvF5 c g0 (sr2lvkdwG4 c g0) (sr2lvkdwG5 c g0) := by
  have hE : 10 ≤ sr2lvkdqE c.nb := by unfold sr2lvkdqE; omega
  exact sr2lvkdv_P5 c (sr2lvkdw_p4 c hz).1 (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact sr2lvkdw_low c hz x (by omega) (by omega)) h3

theorem sr2lvkdw_k5 (h3 : 0 ≤ g0 3) (x : ℕ) (hx : x ∉ [sr2lvkdqE c.nb + 6,
    sr2lvkdqE c.nb + 13, sr2lvkdqE c.nb + 14, sr2lvkdqE c.nb + 7, sr2lvkdqE c.nb + 8,
    sr2lvkdqE c.nb + 9, 7, 8, 9, 2]) :
    sr2lvkdwG5 c g0 x = sr2lvkdwG4 c g0 x := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hx
  exact (sr2lvkdw_f5 c hz h3).keep x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10

end

/-- **The final block.** -/
structure Sr2lvkdwFin (c : Sr2lvkdvC) (g0 g : ℕ → ℤ) : Prop where
  nd : g 0 = ((2 ^ (g0 4).toNat : ℕ) : ℤ) * (c.nF g0 + c.nO g0)
  rad : g 1 = 2
  si : g 2 = c.si g0
  lin : ∀ x, 3 ≤ x → x < sr2lvkdqE c.nb → x ≠ 7 → x ≠ 8 → x ≠ 9 → g x = g0 x
  i7 : g 7 = c.i7 g0
  i8 : g 8 = c.i8 g0
  i9 : g 9 = c.i9 g0
  bt : g (sr2lvkdqE c.nb) = c.nF g0 + c.nO g0
  nf : g (sr2lvkdqE c.nb + 1) = c.nF g0
  ff : g (sr2lvkdqE c.nb + 2) = sr2lvkdvPre g0 [1] c.nb
  no : g (sr2lvkdqE c.nb + 3) = c.nO g0
  fo : g (sr2lvkdqE c.nb + 4) = sr2lvkdvPre g0 [3] c.nb
  t : g (sr2lvkdqE c.nb + 5) = (c.t g0 : ℤ)
  ie : g (sr2lvkdqE c.nb + 6) = ((c.tab.getD (c.key g0) 0 : ℕ) : ℤ)
  nc : g (sr2lvkdqE c.nb + 7) = (((g0 3).toNat / (Nat.log2 (g0 3).toNat + 1) : ℕ) : ℤ)
  pH : g (sr2lvkdqE c.nb + 8) = ((2 ^ (g0 5).toNat : ℕ) : ℤ)
  pL : g (sr2lvkdqE c.nb + 9) = ((2 ^ (g0 6).toNat : ℕ) : ℤ)
  ns : g (sr2lvkdqE c.nb + 10) = c.nS g0
  nT : g (sr2lvkdqE c.nb + 11) = ((2 ^ (g0 4).toNat : ℕ) : ℤ)
  key : g (sr2lvkdqE c.nb + 12) = (c.key g0 : ℤ)
  lg : g (sr2lvkdqE c.nb + 13) = ((Nat.log2 (g0 3).toNat : ℕ) : ℤ)
  lg1 : g (sr2lvkdqE c.nb + 14) = ((Nat.log2 (g0 3).toNat : ℕ) : ℤ) + 1
  kc : g (sr2lvkdqE c.nb + 15) = c.K
  offF : ∀ i < c.nb, g (sr2lvkdqE c.nb + 16 + 3 * i) = sr2lvkdvPre g0 [0, 1] i
  offO : ∀ i < c.nb, g (sr2lvkdqE c.nb + 16 + 3 * i + 1) = sr2lvkdvPre g0 [2, 3] i
  ks : ∀ i < c.nb, g (sr2lvkdqE c.nb + 16 + 3 * i + 2) = (c.ks g0 i : ℤ)

set_option maxHeartbeats 2000000 in
theorem sr2lvkdw_fin (c : Sr2lvkdvC) {g0 : ℕ → ℤ} (hz : Sr2lvkdwZ c.nb g0) (h3 : 0 ≤ g0 3) :
    Sr2lvkdwFin c g0 (sr2lkriRun 0 c.rest g0) := by
  rw [sr2lvkdw_rest]
  have hE : 10 ≤ sr2lvkdqE c.nb := by unfold sr2lvkdqE; omega
  have f5 := sr2lvkdw_f5 c hz h3
  have f2 := sr2lvkdw_f2 c hz
  have h1 := sr2lvkdw_h1 c hz
  have k5 := sr2lvkdw_k5 c hz h3
  have k4 := sr2lvkdw_k4 c hz
  have k3 := sr2lvkdw_k3 c hz
  have k2 := sr2lvkdw_k2 c hz
  -- cells set in `P2`
  have t2 : ∀ x, x ∈ [sr2lvkdqE c.nb, sr2lvkdqE c.nb + 11, 0, 1, sr2lvkdqE c.nb + 15,
      sr2lvkdqE c.nb + 5] → sr2lvkdwG5 c g0 x = sr2lvkdwG2 c g0 x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [k5 _ (by sr2lvkdw_ne), k4 _ (by omega), k3 _ (fun i hi => by unfold sr2lvkdqE at *; omega)]
  -- cells set in `P1`
  have t1 : ∀ x, x ∈ [sr2lvkdqE c.nb + 1, sr2lvkdqE c.nb + 2, sr2lvkdqE c.nb + 3,
      sr2lvkdqE c.nb + 4, sr2lvkdqE c.nb + 10] ∨
      (∃ i < c.nb, x = sr2lvkdqE c.nb + 16 + 3 * i ∨ x = sr2lvkdqE c.nb + 16 + 3 * i + 1) →
      sr2lvkdwG5 c g0 x = sr2lvkdwG1 c g0 x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    have : x ∉ [sr2lvkdqE c.nb, sr2lvkdqE c.nb + 11, 0, 1, sr2lvkdqE c.nb + 15,
        sr2lvkdqE c.nb + 5] := by
      rcases hx with hx | ⟨i, hi, hx⟩ <;> sr2lvkdw_ne
    rw [k5 _ (by rcases hx with hx | ⟨i, hi, hx⟩ <;> sr2lvkdw_ne), k4 _ (by
      rcases hx with hx | ⟨i, hi, hx⟩ <;> unfold sr2lvkdqE at * <;> omega),
      k3 _ (fun j hj => by rcases hx with hx | ⟨i, hi, hx⟩ <;> unfold sr2lvkdqE at * <;> omega),
      k2 _ this]
  refine ⟨?_, ?_, f5.si, fun x h3 hx h7 h8 h9 => ?_, f5.i7, f5.i8, f5.i9, ?_, ?_, ?_, ?_, ?_, ?_,
    f5.ie, f5.nc, f5.pH, f5.pL, ?_, ?_, ?_, f5.lg, f5.lg1, ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_⟩
  · rw [t2 _ (by simp), f2.nd]
  · rw [t2 _ (by simp), f2.rad]
  · rw [k5 _ (by sr2lvkdw_ne), sr2lvkdw_low c hz x h3 hx]
  · rw [t2 _ (by simp), f2.bt]
  · rw [t1 _ (by simp), h1.nf]; rfl
  · rw [t1 _ (by simp), h1.ff]
  · rw [t1 _ (by simp), h1.no]; rfl
  · rw [t1 _ (by simp), h1.fo]
  · rw [t2 _ (by simp), f2.t]
  · rw [t1 _ (by simp), h1.ns]; rfl
  · rw [t2 _ (by simp), f2.nT]
  · rw [k5 _ (by sr2lvkdw_ne), (sr2lvkdw_p4 c hz).1]
  · rw [t2 _ (by simp), f2.kc]
  · rw [t1 _ (Or.inr ⟨i, hi, Or.inl rfl⟩), h1.offF i hi]
  · rw [t1 _ (Or.inr ⟨i, hi, Or.inr rfl⟩), h1.offO i hi]
  · rw [k5 _ (by sr2lvkdw_ne), k4 _ (by unfold sr2lvkdqE at *; omega), (sr2lvkdw_p3 c hz).1 i hi]

set_option maxHeartbeats 2000000 in
/-- **Safety of the machine after the zero phase.** -/
theorem sr2lvkdw_ok (c : Sr2lvkdvC) {g0 : ℕ → ℤ} (hz : Sr2lvkdwZ c.nb g0) {V : ℕ}
    (hV : Sr2lvkdvBd c.nb g0 V) (hK : 1 ≤ c.K) (hB : 1 ≤ c.B) {W : ℤ}
    (hW : (sr2lvkdvVm c V : ℤ) ≤ W) : sr2lkriOkL W 0 c.rest g0 := by
  have hE : 10 ≤ sr2lvkdqE c.nb := by unfold sr2lvkdqE; omega
  obtain ⟨m1, m2, m3, m4⟩ := sr2lvkdv_vm c V
  have hVm : ∀ a : ℕ, a ≤ sr2lvkdvVm c V → (a : ℤ) ≤ W := fun a ha =>
    le_trans (by exact_mod_cast ha) hW
  have pV : 2 ^ V ≤ 2 ^ V * (4 * c.nb * V + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hnS := sr2lvkdv_pre_bd hV [4] (by simp) c.nb le_rfl
  simp only [List.length_cons, List.length_nil] at hnS
  have htn : c.t g0 ≤ c.nb * V := by
    unfold Sr2lvkdvC.t Sr2lvkdvC.nS
    have : (sr2lvkdvPre g0 [4] c.nb).toNat ≤ c.nb * V := by
      rw [Int.toNat_le]; have := hnS.2; push_cast at this ⊢; linarith
    exact le_trans (Nat.div_le_self _ _) this
  simp only [Sr2lvkdvC.rest, sr2lkriOkL_append, sr2lkriRun_append]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact sr2lvkdv_P1L_ok c.nb (by
      intro r hr
      apply hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      unfold sr2lvkdqE; omega) hV (hVm _ (by omega)) c.nb le_rfl
  · exact sr2lvkdv_P2_ok c (sr2lvkdw_h1 c hz) hV hK hW
  · refine sr2lvkdv_P3_ok c (sr2lvkdw_hb c hz) (sr2lvkdw_f2 c hz).t hV ?_ c.nb le_rfl
    have e : 4 * c.nb * V = 4 * (c.nb * V) := by ring
    have := hVm (V + 2 * (c.nb * V) + 1) (by rw [e] at m1; omega)
    push_cast at this ⊢
    have : ((c.t g0 : ℕ) : ℤ) ≤ c.nb * V := by exact_mod_cast htn
    linarith
  · refine sr2lvkdv_P4_ok c g0 hB (V := V) (fun i hi => ?_) (M := (V + 1) * (c.B + 1) ^ (c.nb + 1))
      (hVm _ m2) (hVm _ ?_) c.nb le_rfl _ 0 (sr2lvkdw_e12 c hz) (sr2lvkdw_p3 c hz).1 ?_
    · have := sr2lvkdv_ks_le c g0 i
      have h := hV (10 + 5 * i + 4) (by omega) (by unfold sr2lvkdqE at *; omega)
      omega
    · have : c.B + 1 ≤ (c.B + 1) ^ (c.nb + 1) := Nat.le_self_pow (by omega) _
      nlinarith
    · rw [Nat.zero_add, pow_succ, ← mul_assoc]
      exact le_trans (Nat.mul_le_mul_right _ (Nat.le_succ V)) (Nat.le_mul_of_pos_right _ (by omega))
  · refine sr2lvkdv_P5_ok c (sr2lvkdw_p4 c hz).1 (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact sr2lvkdw_low c hz x (by omega) (by omega)) (V := V) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact hV x (by omega) (by omega)) (hVm _ m3) ?_ (hVm _ (by omega)) (hVm _ m4)
    have := hVm (4 * V + 4) (by omega)
    push_cast at this; exact this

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
# Shared-rows 2.8532298: the section geometry of the dense visible family is valid
(`ModSr2LayVisKindFamGeo`)

* `sr2lvkd_mem_subs`, `sr2lvkd_subs_nodup`, `sr2lvkd_subs_length`: `sr2lvkdSubs n k` lists every
  `k`-subset of `range n` exactly once (`C(n, k)` of them); `sr2lvkd_unrank_mem`.
* Block offsets (`sr2lvkd_off_*`): the blocks' slot intervals are disjoint and inside the word.
* `sr2lvkd_U_*`: a union of shifted per-block subsets has the sum of the cards, and set
  difference acts blockwise.
* Cut sections (`sr2lvkd_cells_mem`, `sr2lvkd_cells_sdiff_card`): a section cut into cells is a
  subset of the right size, and its crossing count is the sum of per-cell crossings.
* `Sr2lvkdGeo.par_ok`: `(G.par word).OK`; `Sr2lvkdGeo.sigma_eq`: the crossing count of the bit
  geometry is the sum of the per-block counts `G.sig`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Subsets in rank order -/

theorem sr2lvkd_mem_subs : ∀ (n k : ℕ) (S : Finset ℕ),
    S ∈ sr2lvkdSubs n k ↔ S ⊆ range n ∧ S.card = k
  | 0, 0, S => by
    simp only [sr2lvkdSubs, List.mem_singleton, range_zero, subset_empty]
    constructor
    · rintro rfl; simp
    · rintro ⟨rfl, -⟩; rfl
  | 0, k + 1, S => by
    simp only [sr2lvkdSubs, List.not_mem_nil, range_zero, subset_empty, false_iff, not_and]
    rintro rfl; simp
  | n + 1, 0, S => by
    simp only [sr2lvkdSubs, List.mem_singleton, card_eq_zero]
    constructor
    · rintro rfl; simp
    · rintro ⟨-, rfl⟩; rfl
  | n + 1, k + 1, S => by
    simp only [sr2lvkdSubs, List.mem_append, List.mem_map]
    rw [sr2lvkd_mem_subs n (k + 1)]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨T, hT, rfl⟩)
      · exact ⟨fun x hx => mem_range.2 (Nat.lt_succ_of_lt (mem_range.1 (h1 hx))), h2⟩
      · rw [sr2lvkd_mem_subs n k] at hT
        have hn : n ∉ T := fun h => by simpa using hT.1 h
        refine ⟨?_, by rw [card_insert_of_notMem hn, hT.2]⟩
        intro x hx
        rw [mem_insert] at hx
        rcases hx with rfl | hx
        · simp
        · exact mem_range.2 (Nat.lt_succ_of_lt (mem_range.1 (hT.1 hx)))
    · rintro ⟨h1, h2⟩
      by_cases hn : n ∈ S
      · right
        refine ⟨S.erase n, ?_, insert_erase hn⟩
        rw [sr2lvkd_mem_subs n k]
        refine ⟨fun x hx => ?_, by rw [card_erase_of_mem hn, h2]; rfl⟩
        have := mem_range.1 (h1 (mem_of_mem_erase hx))
        have hxn := ne_of_mem_erase hx
        exact mem_range.2 (by omega)
      · left
        refine ⟨fun x hx => ?_, h2⟩
        have := mem_range.1 (h1 hx)
        have hxn : x ≠ n := fun h => hn (h ▸ hx)
        exact mem_range.2 (by omega)

theorem sr2lvkd_subs_nodup : ∀ n k : ℕ, (sr2lvkdSubs n k).Nodup
  | 0, 0 => List.nodup_singleton _
  | 0, k + 1 => List.nodup_nil
  | n + 1, 0 => List.nodup_singleton _
  | n + 1, k + 1 => by
    simp only [sr2lvkdSubs]
    refine List.nodup_append.2 ⟨sr2lvkd_subs_nodup n (k + 1), ?_, ?_⟩
    · refine (sr2lvkd_subs_nodup n k).map_on fun S hS T hT h => ?_
      have hS' := ((sr2lvkd_mem_subs n k S).1 hS).1
      have hT' := ((sr2lvkd_mem_subs n k T).1 hT).1
      have hnS : n ∉ S := fun h => by simpa using hS' h
      have hnT : n ∉ T := fun h => by simpa using hT' h
      rw [← erase_insert hnS, ← erase_insert hnT, h]
    · intro S hS T hT hST
      subst hST
      obtain ⟨U, -, rfl⟩ := List.mem_map.1 hT
      have := ((sr2lvkd_mem_subs n (k + 1) _).1 hS).1 (mem_insert_self n U)
      simp at this

theorem sr2lvkd_subs_length : ∀ n k : ℕ, (sr2lvkdSubs n k).length = n.choose k
  | 0, 0 => rfl
  | 0, k + 1 => rfl
  | n + 1, 0 => rfl
  | n + 1, k + 1 => by
    simp only [sr2lvkdSubs, List.length_append, List.length_map, sr2lvkd_subs_length n,
      Nat.choose_succ_succ']
    ring

theorem sr2lvkd_unrank_mem {n k : ℕ} (hk : k ≤ n) (r : ℕ) :
    sr2lvkdUnrank n k r ⊆ range n ∧ (sr2lvkdUnrank n k r).card = k := by
  have hpos : 0 < n.choose k := Nat.choose_pos hk
  have hlt : r % n.choose k < (sr2lvkdSubs n k).length := by
    rw [sr2lvkd_subs_length]; exact Nat.mod_lt _ hpos
  unfold sr2lvkdUnrank
  rw [List.getD_eq_getElem _ _ hlt]
  exact (sr2lvkd_mem_subs n k _).1 (List.getElem_mem hlt)

/-! ## 2. Block offsets -/

section Off

variable {nb : ℕ} (w : Fin nb → ℕ)

theorem sr2lvkd_off_add_le (j : Fin nb) : sr2lvkdOff w j + w j ≤ ∑ i, w i := by
  have hj : j ∉ univ.filter (· < j) := by simp
  calc sr2lvkdOff w j + w j = ∑ i ∈ insert j (univ.filter (· < j)), w i := by
        rw [sum_insert hj, add_comm]; rfl
    _ ≤ ∑ i, w i := sum_le_sum_of_subset (subset_univ _)

theorem sr2lvkd_off_lt {i j : Fin nb} (hij : i < j) : sr2lvkdOff w i + w i ≤ sr2lvkdOff w j := by
  have hi : i ∉ univ.filter (· < i) := by simp
  calc sr2lvkdOff w i + w i = ∑ k ∈ insert i (univ.filter (· < i)), w k := by
        rw [sum_insert hi, add_comm]; rfl
    _ ≤ sr2lvkdOff w j := by
        refine sum_le_sum_of_subset fun k hk => ?_
        simp only [mem_insert, mem_filter, mem_univ, true_and] at hk ⊢
        rcases hk with rfl | hk
        · exact hij
        · exact hk.trans hij

/-- The block of a global slot is unique. -/
theorem sr2lvkd_off_inj {i j : Fin nb} {a b : ℕ} (ha : a < w i) (hb : b < w j)
    (h : a + sr2lvkdOff w i = b + sr2lvkdOff w j) : i = j ∧ a = b := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · have := sr2lvkd_off_lt w hij; omega
  · exact ⟨rfl, by omega⟩
  · have := sr2lvkd_off_lt w hij; omega

theorem sr2lvkd_U_card {A : Fin nb → Finset ℕ} (hA : ∀ j, A j ⊆ range (w j)) :
    (sr2lvkdU w A).card = ∑ j, (A j).card := by
  unfold sr2lvkdU
  rw [card_biUnion]
  · exact sum_congr rfl fun j _ => card_image_of_injective _ (add_left_injective _)
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro x hx hx'
    simp only [mem_image] at hx hx'
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, hab⟩ := hx'
    exact hij (sr2lvkd_off_inj w (mem_range.1 (hA i ha)) (mem_range.1 (hA j hb)) hab.symm).1

theorem sr2lvkd_U_sub {A : Fin nb → Finset ℕ} (hA : ∀ j, A j ⊆ range (w j)) :
    sr2lvkdU w A ⊆ range (∑ i, w i) := by
  intro x hx
  simp only [sr2lvkdU, mem_biUnion, mem_univ, true_and, mem_image] at hx
  obtain ⟨j, a, ha, rfl⟩ := hx
  have := mem_range.1 (hA j ha)
  have := sr2lvkd_off_add_le w j
  exact mem_range.2 (by omega)

theorem sr2lvkd_U_sdiff {A B : Fin nb → Finset ℕ} (hA : ∀ j, A j ⊆ range (w j))
    (hB : ∀ j, B j ⊆ range (w j)) :
    sr2lvkdU w A \ sr2lvkdU w B = sr2lvkdU w (fun j => A j \ B j) := by
  ext x
  simp only [sr2lvkdU, mem_sdiff, mem_biUnion, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨⟨j, a, ha, rfl⟩, hn⟩
    exact ⟨j, a, ⟨ha, fun hb => hn ⟨j, a, hb, rfl⟩⟩, rfl⟩
  · rintro ⟨j, a, ⟨ha, hb⟩, rfl⟩
    refine ⟨⟨j, a, ha, rfl⟩, ?_⟩
    rintro ⟨i, b, hb', hab⟩
    obtain ⟨rfl, rfl⟩ := sr2lvkd_off_inj w (mem_range.1 (hB i hb')) (mem_range.1 (hA j ha)) hab
    exact hb hb'

end Off

/-! ## 3. Cut sections -/

theorem sr2lvkd_part_sum (a c : ℕ) (hc : 0 < c) : ∑ i : Fin c, sr2lvkdPart a c i = a := by
  have hmono : Monotone fun i : ℕ => i * a / c :=
    fun x y h => Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
  rw [Fin.sum_univ_eq_sum_range (fun i => sr2lvkdPart a c i)]
  unfold sr2lvkdPart
  rw [Finset.sum_range_tsub hmono]
  simp [Nat.mul_div_cancel_left _ hc]

theorem sr2lvkd_cw_sum (m f c : ℕ) (hc : 0 < c) : ∑ i, sr2lvkdCw m f c i = m + f := by
  simp only [sr2lvkdCw, sum_add_distrib, sr2lvkd_part_sum _ _ hc]

theorem sr2lvkd_cell_mem (m f c Y : ℕ) (i : Fin c) :
    sr2lvkdCell m f c Y i ⊆ range (sr2lvkdCw m f c i) ∧
      (sr2lvkdCell m f c Y i).card = sr2lvkdPart f c i :=
  sr2lvkd_unrank_mem (by unfold sr2lvkdCw; omega) _

theorem sr2lvkd_cells_mem (m f c : ℕ) (hc : 0 < c) (Y : ℕ) :
    sr2lvkdCells m f c Y ⊆ range (m + f) ∧ (sr2lvkdCells m f c Y).card = f := by
  refine ⟨?_, ?_⟩
  · rw [← sr2lvkd_cw_sum m f c hc]
    exact sr2lvkd_U_sub _ fun i => (sr2lvkd_cell_mem m f c Y i).1
  · unfold sr2lvkdCells
    rw [sr2lvkd_U_card _ fun i => (sr2lvkd_cell_mem m f c Y i).1]
    exact (sum_congr rfl fun i _ => (sr2lvkd_cell_mem m f c Y i).2).trans
      (sr2lvkd_part_sum f c hc)

/-- **Crossings of a cut section, cellwise.** -/
theorem sr2lvkd_cells_sdiff_card (m f c Y₁ Y₂ : ℕ) :
    (sr2lvkdCells m f c Y₁ \ sr2lvkdCells m f c Y₂).card =
      ∑ i, (sr2lvkdCell m f c Y₁ i \ sr2lvkdCell m f c Y₂ i).card := by
  unfold sr2lvkdCells
  rw [sr2lvkd_U_sdiff _ (fun i => (sr2lvkd_cell_mem m f c Y₁ i).1)
    (fun i => (sr2lvkd_cell_mem m f c Y₂ i).1)]
  exact sr2lvkd_U_card _ fun i => sdiff_subset.trans (sr2lvkd_cell_mem m f c Y₁ i).1

/-! ## 4. The bit geometry is valid -/

namespace Sr2lvkdGeo

variable {nb : ℕ} (G : Sr2lvkdGeo nb)

theorem SF_eq (X : ℕ) : G.SF X = sr2lvkdU G.wF (G.secF X) := rfl
theorem SO_eq (X : ℕ) : G.SO X = sr2lvkdU G.wO (G.secO X) := rfl

theorem secF_mem (X : ℕ) (j : Fin nb) :
    G.secF X j ⊆ range (G.wF j) ∧ (G.secF X j).card = G.fF j :=
  sr2lvkd_cells_mem _ _ _ (Nat.succ_pos _) _

theorem secO_mem (X : ℕ) (j : Fin nb) :
    G.secO X j ⊆ range (G.wO j) ∧ (G.secO X j).card = G.fO j :=
  sr2lvkd_cells_mem _ _ _ (Nat.succ_pos _) _

/-- The fixed crossing of block `j` is the sum of its per-cell crossings. -/
theorem secF_sdiff_card (X₁ X₂ : ℕ) (j : Fin nb) :
    (G.secF X₁ j \ G.secF X₂ j).card = ∑ i : Fin (G.nc + 1),
      (sr2lvkdCell (G.mF j) (G.fF j) (G.nc + 1) (X₁ / 2 ^ G.offF j) i \
        sr2lvkdCell (G.mF j) (G.fF j) (G.nc + 1) (X₂ / 2 ^ G.offF j) i).card :=
  sr2lvkd_cells_sdiff_card _ _ _ _ _

/-- The omitted crossing of block `j` is the sum of its per-cell crossings. -/
theorem secO_sdiff_card (X₁ X₂ : ℕ) (j : Fin nb) :
    (G.secO X₁ j \ G.secO X₂ j).card = ∑ i : Fin (G.nc + 1),
      (sr2lvkdCell (G.mO j) (G.fO j) (G.nc + 1) (X₁ / 2 ^ (G.NF + G.offO j)) i \
        sr2lvkdCell (G.mO j) (G.fO j) (G.nc + 1) (X₂ / 2 ^ (G.NF + G.offO j)) i).card :=
  sr2lvkd_cells_sdiff_card _ _ _ _ _

/-- The per-cell crossings sum to the block crossing. -/
theorem sigC_sum (X₁ X₂ : ℕ) (j : Fin nb) : ∑ c, G.sigC X₁ X₂ j c = G.sigJ X₁ X₂ j := by
  unfold sigC sigJ
  rw [Finset.sum_add_distrib, G.secF_sdiff_card, G.secO_sdiff_card]

theorem SF_card (X : ℕ) : (G.SF X).card = G.FF := by
  rw [SF_eq, sr2lvkd_U_card _ fun j => (G.secF_mem X j).1]
  exact sum_congr rfl fun j _ => (G.secF_mem X j).2

theorem SO_card (X : ℕ) : (G.SO X).card = G.FO := by
  rw [SO_eq, sr2lvkd_U_card _ fun j => (G.secO_mem X j).1]
  exact sum_congr rfl fun j _ => (G.secO_mem X j).2

/-- **The bit geometry is valid.** -/
theorem par_ok (word : ℕ → ℕ) : (G.par word).OK := by
  intro l
  exact ⟨sr2lvkd_U_sub _ fun j => (G.secF_mem _ j).1, G.SF_card _,
    sr2lvkd_U_sub _ fun j => (G.secO_mem _ j).1, G.SO_card _⟩

/-- Crossings of the fixed word, blockwise. -/
theorem xF_card (X₁ X₂ : ℕ) :
    (G.SF X₁ \ G.SF X₂).card = ∑ j, (G.secF X₁ j \ G.secF X₂ j).card := by
  rw [SF_eq, SF_eq, sr2lvkd_U_sdiff _ (fun j => (G.secF_mem X₁ j).1)
    (fun j => (G.secF_mem X₂ j).1)]
  exact sr2lvkd_U_card _ fun j => sdiff_subset.trans (G.secF_mem X₁ j).1

/-- Crossings of the omitted word, blockwise. -/
theorem xO_card (X₁ X₂ : ℕ) :
    (G.SO X₁ \ G.SO X₂).card = ∑ j, (G.secO X₁ j \ G.secO X₂ j).card := by
  rw [SO_eq, SO_eq, sr2lvkd_U_sdiff _ (fun j => (G.secO_mem X₁ j).1)
    (fun j => (G.secO_mem X₂ j).1)]
  exact sr2lvkd_U_card _ fun j => sdiff_subset.trans (G.secO_mem X₁ j).1

/-- **The crossing count of the bit geometry is the sum of the per-block counts.** -/
theorem sigma_eq (word : ℕ → ℕ) (l₁ l₂ : ℕ) :
    (G.par word).sigma l₁ l₂ = (G.sig (word l₁) (word l₂)).sum := by
  simp only [Sr2lvgPar.sigma, Sr2lvgPar.xF, Sr2lvgPar.xO, par, sig, List.sum_ofFn, sigJ]
  rw [xF_card, xO_card, ← sum_add_distrib]

theorem sig_length (X₁ X₂ : ℕ) : (G.sig X₁ X₂).length = nb := List.length_ofFn

end Sr2lvkdGeo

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
# Shared-rows 2.8532298: installed mass and candidates of rectangle tuples
(`ModSr2LayVisKindFamTup`)

Generic over the rectangle builder `sr2lvtTups` (any frame, any sound labelling):
* `sr2lvkdt_lMass`: the installed mass of tuple `τ` is the donor mass of its edges,
  `lMass = Σ_{x ∈ edges, etup x = τ} |L(x.1, x.2.1)|`, so it is phase-independent
  (`sr2lvkdt_lMass_shape`);
* `sr2lvkdt_cand`: `cand τ ≤ capA · lMass` (`capA` = the child read cap, the largest row);
* `sr2lvkdt_omega`: `capA · lMass ≤ sr2lcPow C0 K0 N η · Ω` once `capA ≤ N^{A+η}`, `C0 ≥ 1`;
* `sr2lvkdt_ok`: bundle of the `Sr2lcFamOK` fields `shape`, `exact_cnt`, `exact_sum`,
  `etup_lt`, `inc`, `pre_ne`, `epre_lt` and `cand ≤ capA · lMass` for `sr2lvtTups` of any frame
  and any labelling with `Sr2lvtLabOK ∧ Sr2lvtRpOK` (e.g. `sr2lvl_lab_ok`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nP : ℕ}

/-- The donor preimages of one child cell, all shifted keys together. -/
theorem sr2lvkdt_cell (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (ξ : ℕ → ZMod (2 ^ w)) (lab : Sr2lvtLab numR numJ nP)
    (τ ρ j' : ℕ) (hv : ∀ x ∈ sr2lvtAt inst π F lab τ ρ j', x.2.2.1 = lab.vOf τ ρ) :
    ∑ l' ∈ sr2lvtL inst π F ξ lab τ ρ j', (sr2lvtLPre inst π F ξ lab τ ρ j' l').card =
      ∑ x ∈ sr2lvtAt inst π F lab τ ρ j', (inst.L x.1 x.2.1).card := by
  set P : Finset (Fin numR × Fin numJ × ZMod (2 ^ w) × Fin nP) := univ.filter fun q =>
    (q.1, q.2.1, lab.vOf τ ρ, q.2.2.2) ∈ sr2lvtAt inst π F lab τ ρ j' ∧ q.2.2.1 ∈ inst.L q.1 q.2.1
    with hP
  have hfib : ∀ l', sr2lvtLPre inst π F ξ lab τ ρ j' l' =
      P.filter fun q => sr2lvtSh π F ξ (q.1, q.2.1, lab.vOf τ ρ, q.2.2.2) q.2.2.1 = l' := by
    intro l'
    ext q
    simp [sr2lvtLPre, hP, and_assoc]
  simp_rw [hfib]
  rw [← card_eq_sum_card_fiberwise]
  · rw [← card_sigma]
    refine card_nbij' (fun q => ⟨(q.1, q.2.1, lab.vOf τ ρ, q.2.2.2), q.2.2.1⟩)
      (fun b => (b.1.1, b.1.2.1, b.2, b.1.2.2.2)) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [hP, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hq
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe]
      exact ⟨hq.1, hq.2⟩
    · rintro ⟨x, l⟩ hb
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hb
      simp only [hP, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      rw [← hv x hb.1]
      exact ⟨hb.1, hb.2⟩
    · intro q _; rfl
    · rintro ⟨x, l⟩ hb
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hb
      rw [← hv x hb.1]
  · intro q hq
    have hq' : q ∈ P := hq
    simp only [hP, mem_filter, mem_univ, true_and] at hq'
    exact mem_biUnion.2 ⟨_, hq'.1, mem_image.2 ⟨q.2.2.1, hq'.2, rfl⟩⟩

/-- The labelled edge sets partition the edges of a tuple. -/
theorem sr2lvkdt_split (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (lab : Sr2lvtLab numR numJ nP)
    (hlab : Sr2lvtLabOK inst π F lab) (g : Sr2lcEdge numR numJ nP → ℕ) (τ : ℕ) :
    ∑ ρ : Fin (lab.cR τ), ∑ j' : Fin (lab.cJ τ), ∑ x ∈ sr2lvtAt inst π F lab τ ρ.val j'.val, g x =
      ∑ x ∈ (sr2lcEdges inst π F).filter (fun x => lab.etup x = τ), g x := by
  set E := (sr2lcEdges inst π F).filter (fun x => lab.etup x = τ) with hE
  rw [← sum_fiberwise_of_maps_to (s := E) (t := range (lab.cR τ)) (g := lab.erow) (f := g)
    (fun x hx => by
      simp only [hE, mem_filter] at hx
      have := (hlab x hx.1).2.1; rw [hx.2] at this; exact mem_range.2 this)]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun ρ _ => ?_
  rw [← sum_fiberwise_of_maps_to (s := E.filter fun x => lab.erow x = ρ.val)
    (t := range (lab.cJ τ)) (g := lab.ename) (f := g)
    (fun x hx => by
      simp only [hE, mem_filter] at hx
      have := (hlab x hx.1.1).2.2.1; rw [hx.1.2] at this; exact mem_range.2 this)]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j' _ => sum_congr ?_ fun _ _ => rfl
  ext x
  simp [sr2lvtAt, hE, and_assoc]

/-- **The installed mass of a tuple is the donor mass of its edges.** -/
theorem sr2lvkdt_lMass (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (hlab : Sr2lvtLabOK inst π F lab)
    (hrp : Sr2lvtRpOK inst π F lab) (τ : ℕ) :
    (sr2lvtTup inst π F rd ξ lab τ).lMass =
      ∑ x ∈ (sr2lcEdges inst π F).filter (fun x => lab.etup x = τ), (inst.L x.1 x.2.1).card := by
  rw [← sr2lvkdt_split inst π F lab hlab _ τ]
  unfold Sr2Tup.lMass
  refine sum_congr rfl fun ρ _ => sum_congr rfl fun j' _ => ?_
  rw [← sr2lvkdt_cell inst π F ξ lab τ ρ.val j'.val]
  · refine sum_congr rfl fun l _ => ?_
    exact sr2lvt_lpre_card inst π F rd ξ lab hrp τ ρ j' l
  · intro x hx
    simp only [sr2lvtAt, mem_filter] at hx
    obtain ⟨hx, hτ, hr, -⟩ := hx
    have := (hlab x hx).2.2.2.1
    rw [hτ, hr] at this
    exact this.symm

/-- The installed mass does not depend on the phases. -/
theorem sr2lvkdt_lMass_shape (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ ξ' : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (hlab : Sr2lvtLabOK inst π F lab)
    (hrp : Sr2lvtRpOK inst π F lab) (τ : ℕ) :
    (sr2lvtTup inst π F rd ξ lab τ).lMass = (sr2lvtTup inst π F rd ξ' lab τ).lMass := by
  rw [sr2lvkdt_lMass inst π F rd ξ lab hlab hrp, sr2lvkdt_lMass inst π F rd ξ' lab hlab hrp]

/-- **Candidates**: `cand τ ≤ capA · lMass`. -/
theorem sr2lvkdt_cand (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (hlab : Sr2lvtLabOK inst π F lab)
    (hrp : Sr2lvtRpOK inst π F lab) (τ : ℕ) :
    sr2lcCand inst π F rd lab.etup τ ≤
      (sr2lvtTup inst π F rd ξ lab τ).ti.capA * (sr2lvtTup inst π F rd ξ lab τ).lMass := by
  rw [sr2lvkdt_lMass inst π F rd ξ lab hlab hrp, mul_sum]
  refine sum_le_sum fun x _ => Nat.mul_le_mul_right _ ?_
  exact le_sup (f := fun v : Fin numR => rd.eOff (v.val + 1) - rd.eOff v.val) (mem_univ x.2.2.1)

/-- `capA · lMass ≤ N^{A+η} · lMass ≤ N^η Ω` once `capA ≤ N^{A+η}` (rates `R, B ≥ 0` are not
needed: `Ω ≥ lMass · N^A`). -/
theorem sr2lvkdt_omega {numR numJ w nP : ℕ} {N : ℕ} (hN : 1 ≤ N) (cs : Sr2Lists)
    (c : Sr2Tup numR numJ w nP) {η : ℚ} (hη : 0 ≤ η) (hA : 0 ≤ cs.A)
    (hcap : c.ti.capA ≤ srExpSizeExact N (cs.A + η)) {C0 : ℝ} (hC : 1 ≤ C0) (K0 : ℕ) :
    ((c.ti.capA * c.lMass : ℕ) : ℝ) ≤ sr2lcPow C0 K0 N η * sr2stOmega N cs c := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hcapR : (c.ti.capA : ℝ) ≤ (N : ℝ) ^ (((cs.A + η : ℚ)) : ℝ) :=
    (Nat.cast_le.2 hcap).trans (srExpSizeExact_le_rpow hN (by linarith))
  have hlog : (1 : ℝ) ≤ (Real.log (N : ℝ) + 1) ^ K0 :=
    one_le_pow₀ (by linarith [Real.log_nonneg hN'])
  have hpow : (N : ℝ) ^ ((η : ℚ) : ℝ) ≤ sr2lcPow C0 K0 N η := by
    unfold sr2lcPow
    have : (0 : ℝ) ≤ (N : ℝ) ^ ((η : ℚ) : ℝ) := by positivity
    nlinarith [mul_le_mul hC hlog zero_le_one (by linarith)]
  set M : ℝ := (c.lMass : ℝ)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hB : 0 < (N : ℝ) ^ ((cs.B : ℚ) : ℝ) := by positivity
  have hR : 0 ≤ (N : ℝ) ^ ((cs.R : ℚ) : ℝ) := by positivity
  have hcR : (0 : ℝ) ≤ c.cR := Nat.cast_nonneg _
  have hΩ : M * (N : ℝ) ^ ((cs.A : ℚ) : ℝ) ≤ sr2stOmega N cs c := by
    unfold sr2stOmega
    have hsplit : (N : ℝ) ^ (((cs.A + cs.B : ℚ)) : ℝ) =
        (N : ℝ) ^ ((cs.A : ℚ) : ℝ) * (N : ℝ) ^ ((cs.B : ℚ) : ℝ) := by
      rw [← Real.rpow_add hN0]; push_cast; ring_nf
    rw [hsplit]
    have hA' : 0 ≤ (N : ℝ) ^ ((cs.A : ℚ) : ℝ) := by positivity
    have : M / (N : ℝ) ^ ((cs.B : ℚ) : ℝ) * ((N : ℝ) ^ ((cs.A : ℚ) : ℝ) *
        (N : ℝ) ^ ((cs.B : ℚ) : ℝ)) = M * (N : ℝ) ^ ((cs.A : ℚ) : ℝ) := by
      field_simp
    nlinarith [mul_nonneg (add_nonneg hR hcR) (mul_nonneg hA' hB.le)]
  have hsplit2 : (N : ℝ) ^ (((cs.A + η : ℚ)) : ℝ) =
      (N : ℝ) ^ ((η : ℚ) : ℝ) * (N : ℝ) ^ ((cs.A : ℚ) : ℝ) := by
    rw [← Real.rpow_add hN0]; push_cast; ring_nf
  push_cast
  calc (c.ti.capA : ℝ) * M ≤ (N : ℝ) ^ ((η : ℚ) : ℝ) * (N : ℝ) ^ ((cs.A : ℚ) : ℝ) * M := by
        rw [← hsplit2]; exact mul_le_mul_of_nonneg_right hcapR hM
    _ = (N : ℝ) ^ ((η : ℚ) : ℝ) * (M * (N : ℝ) ^ ((cs.A : ℚ) : ℝ)) := by ring
    _ ≤ sr2lcPow C0 K0 N η * sr2stOmega N cs c := by
        refine mul_le_mul hpow hΩ (by positivity) ((Real.rpow_nonneg hN0.le _).trans hpow)

/-- **The tuple-system facts of a sound labelling** (the `Sr2lcFamOK` fields `shape`,
`exact_cnt`, `exact_sum`, `etup_lt`, `inc`, `pre_ne`, `epre_lt`, and `cand` up to
`capA · lMass`), for any frame `F` and labelling `lab` with `Sr2lvtLabOK`, `Sr2lvtRpOK`. -/
theorem sr2lvkdt_ok (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (lab : Sr2lvtLab numR numJ nP)
    (hlab : Sr2lvtLabOK inst π F lab) (hrp : Sr2lvtRpOK inst π F lab)
    (hmono : ∀ v < numR, rd.eOff v ≤ rd.eOff (v + 1)) :
    (∀ ξ, (sr2lvtTups inst π F rd ξ lab).map sr2lcShape =
      (sr2lvtTups inst π F rd sr2lcξ0 lab).map sr2lcShape) ∧
    (∀ ξ (v : Fin numR) (p : ℕ), rd.eOff v.val ≤ p → p < rd.eOff (v.val + 1) → ∀ a : Fin nP,
      sr2stFCnt (sr2lvtTups inst π F rd ξ lab) p a =
        (sr2lcFor inst π F ξ v (rd.eI p) (rd.eD p) a).card) ∧
    (∀ ξ (v : Fin numR) (p : ℕ), rd.eOff v.val ≤ p → p < rd.eOff (v.val + 1) → ∀ a : Fin nP,
      sr2stFSum (sr2lvtTups inst π F rd ξ lab) p a =
        ∑ q ∈ sr2lcFor inst π F ξ v (rd.eI p) (rd.eD p) a, q.2.1.val) ∧
    (∀ x ∈ sr2lcEdges inst π F, lab.etup x < (sr2lvtTups inst π F rd sr2lcξ0 lab).length) ∧
    (∀ ξ τ (hτ : τ < (sr2lvtTups inst π F rd ξ lab).length) (w' : ℕ) (hw : w' ≤ w),
      ((sr2lvtTups inst π F rd ξ lab)[τ]).redI w' hw ≤ sr2lcInc inst π F rd ξ lab.etup τ w' hw) ∧
    (∀ ξ, ∀ c ∈ sr2lvtTups inst π F rd ξ lab,
      (∀ ρ i' e, e ∈ c.ti.E ρ i' → (c.ePre ρ i' e).Nonempty) ∧
        (∀ ρ j' l, l ∈ c.ti.L ρ j' → (c.lPre ρ j' l).Nonempty)) ∧
    (∀ ξ, ∀ c ∈ sr2lvtTups inst π F rd ξ lab, ∀ ρ i' e, ∀ q ∈ c.ePre ρ i' e, q.1 < rd.eOff numR) ∧
    (∀ τ (hτ : τ < (sr2lvtTups inst π F rd sr2lcξ0 lab).length),
      sr2lcCand inst π F rd lab.etup τ ≤
        ((sr2lvtTups inst π F rd sr2lcξ0 lab)[τ]).ti.capA *
          ((sr2lvtTups inst π F rd sr2lcξ0 lab)[τ]).lMass) := by
  refine ⟨fun ξ => ?_, fun ξ v p h1 h2 a => sr2lvt_fCnt inst π F rd ξ lab hlab hrp hmono v p h1 h2 a,
    fun ξ v p h1 h2 a => sr2lvt_fSum inst π F rd ξ lab hlab hrp hmono v p h1 h2 a,
    fun x hx => by rw [sr2lvt_len]; exact (hlab x hx).1, fun ξ τ hτ w' hw => ?_,
    fun ξ c hc => ?_, fun ξ c hc => ?_, fun τ hτ => ?_⟩
  · simp only [sr2lvtTups, List.map_map]
    refine List.map_congr_left fun τ _ => ?_
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sr2lvt_shape inst π F rd ξ sr2lcξ0 lab τ
    simp only [Function.comp, sr2lcShape, h1, h2, h3, h4, h5, h6,
      sr2lvkdt_lMass_shape inst π F rd ξ sr2lcξ0 lab hlab hrp τ]
  · rw [sr2lvt_get]; exact (sr2lvt_redI inst π F rd ξ lab hlab hrp τ w' hw).le
  · obtain ⟨τ, -, rfl⟩ := sr2lvt_mem inst π F rd ξ lab hc
    exact sr2lvt_pre_ne inst π F rd ξ lab hlab τ
  · obtain ⟨τ, -, rfl⟩ := sr2lvt_mem inst π F rd ξ lab hc
    exact sr2lvt_epre_lt inst π F rd ξ lab hmono τ
  · rw [sr2lvt_get]; exact sr2lvkdt_cand inst π F rd sr2lcξ0 lab hlab hrp τ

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
# Shared-rows 2.8532298: the dense visible family, structural fields (`ModSr2LayVisKindFamOK`)

For `fam = sr2lvkdFamAt S L W η N es inst π rd` (prefix `sr2lvkdo`):
* `sr2lvkdo_pv`, `sr2lvkdo_box`: the pool box is the pool range;
* `sr2lvkdo_tup`: the tuple fields `shape`, `exact_cnt`, `exact_sum`, `etup_lt`, `inc`,
  `pre_ne`, `epre_lt`, `cand ≤ capA · lMass`, `pop = 0` and `sig = G.sig` (also in the
  degenerate case `numR = 0 ∨ numJ = 0`, where the system is empty);
* `sr2lvkdo_frame`: the frame field modulo the three dimension bounds;
* `sr2lvkdo_pe_step`, `sr2lvkdo_pe_init`, `sr2lvkdo_pe_le`, `sr2lvkdo_rad`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
  (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
  (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)

theorem sr2lvkdo_pv : (sr2lvkdFamAt S L W η N es inst π rd).pv π = π := rfl


theorem sr2lvkdo_rad : 0 < (sr2lvkdFamAt S L W η N es inst π rd).rad := two_pos

theorem sr2lvkdo_pe_step (pre : List ℕ)
    (hlen : pre.length < (sr2lvkdFamAt S L W η N es inst π rd).nd)
    (hlt : ∀ x ∈ pre, x < (sr2lvkdFamAt S L W η N es inst π rd).rad) :
    ∃ d < (sr2lvkdFamAt S L W η N es inst π rd).rad,
      (sr2lvkdFamAt S L W η N es inst π rd).pe (pre ++ [d]) ≤
        (sr2lvkdFamAt S L W η N es inst π rd).pe pre :=
  sr2lve_peC_step _ _ _ _ pre hlen hlt

theorem sr2lvkdo_pe_init :
    (sr2lvkdFamAt S L W η N es inst π rd).pe [] ≤ (sr2lvkdFamAt S L W η N es inst π rd).peB :=
  le_rfl

theorem sr2lvkdo_pe_le (pre : List ℕ) :
    (sr2lvkdFamAt S L W η N es inst π rd).pe pre ≤ L.na 0 + 1 := by
  have := sr2lve_peC_le (nT := (sr2lvkdGeoOf L W N es).nT) (Bt := (sr2lvkdGeoOf L W N es).Bt)
    (D := 1) (range (L.na 0)) id (sr2lvkdWt S L (sr2lvkdGeoOf L W N es) N es inst π)
    (sr2lvkdT0 L (sr2lvkdGeoOf L W N es) N) pre
  rw [card_range, one_mul] at this
  exact this

/-- The frame of digit vector `φ`. -/
theorem sr2lvkdo_frame_eq (φ) : (sr2lvkdFamAt S L W η N es inst π rd).frame φ =
    sr2lvgFrame ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) (sr2lvkdEnt L W η N es)
      (sr2lvkdT L W η N es) (numR := numR) π := rfl

/-- **The frame field**, modulo the dimension bounds. -/
theorem sr2lvkdo_frame {menu : List (List IncFactor × ℕ)}
    (hdec : ∀ j j' : Fin numJ, π j = π j' → j.val / nP = j'.val / nP → j = j')
    (hent : sr2lvkdEnt L W η N es ∈ menu) (hd : ∀ f ∈ (sr2lvkdEnt L W η N es).1, sr2lvfIsDense f)
    (hI : numI ≤ (incMixDims (sr2lvkdEnt L W η N es).1 (sr2lvkdEnt L W η N es).2).BC ^
      sr2lvkdT L W η N es)
    (hM : sr2lvgSL numJ nP * 2 ^ ((sr2lvkdGeoOf L W N es).FO + (sr2lvkdGeoOf L W N es).nK) ≤
      (incMixDims (sr2lvkdEnt L W η N es).1 (sr2lvkdEnt L W η N es).2).AB ^ sr2lvkdT L W η N es)
    (hR : 2 ^ (sr2lvkdGeoOf L W N es).NO *
        (numR / 2 ^ ((sr2lvkdGeoOf L W N es).NF - (sr2lvkdGeoOf L W N es).FF +
          ((sr2lvkdGeoOf L W N es).NO - (sr2lvkdGeoOf L W N es).FO)) + 1) ≤
      (incMixDims (sr2lvkdEnt L W η N es).1 (sr2lvkdEnt L W η N es).2).AC ^ sr2lvkdT L W η N es)
    (φ) : Sr2lcFrameOK menu inst ((sr2lvkdFamAt S L W η N es inst π rd).pv π)
      ((sr2lvkdFamAt S L W η N es inst π rd).frame φ) := by
  rw [sr2lvkdo_pv, sr2lvkdo_frame_eq]
  exact sr2lvg_frame_ok _ ((sr2lvkdGeoOf L W N es).par_ok _) hdec hent hd hI hM hR

/-- **The tuple fields** of the dense visible family at every frame. -/
theorem sr2lvkdo_tup
    (hdec : ∀ j j' : Fin numJ, π j = π j' → j.val / nP = j'.val / nP → j = j')
    (hmono : ∀ v < numR, rd.eOff v ≤ rd.eOff (v + 1)) (φ) :
    let fam := sr2lvkdFamAt S L W η N es inst π rd
    (∀ ξ, (fam.tups φ ξ).map sr2lcShape = (fam.tups φ sr2lcξ0).map sr2lcShape) ∧
    (∀ ξ (v : Fin numR) (p : ℕ), rd.eOff v.val ≤ p → p < rd.eOff (v.val + 1) → ∀ a : Fin nP,
      sr2stFCnt (fam.tups φ ξ) p a =
        (sr2lcFor inst (fam.pv π) (fam.frame φ) ξ v (rd.eI p) (rd.eD p) (fam.box a)).card) ∧
    (∀ ξ (v : Fin numR) (p : ℕ), rd.eOff v.val ≤ p → p < rd.eOff (v.val + 1) → ∀ a : Fin nP,
      sr2stFSum (fam.tups φ ξ) p a =
        ∑ q ∈ sr2lcFor inst (fam.pv π) (fam.frame φ) ξ v (rd.eI p) (rd.eD p) (fam.box a),
          q.2.1.val) ∧
    (∀ x ∈ sr2lcEdges inst (fam.pv π) (fam.frame φ), fam.etup φ x < (fam.tups φ sr2lcξ0).length) ∧
    (∀ ξ τ (hτ : τ < (fam.tups φ ξ).length) (w' : ℕ) (hw : w' ≤ w),
      ((fam.tups φ ξ)[τ]).redI w' hw ≤
        sr2lcInc inst (fam.pv π) (fam.frame φ) rd ξ (fam.etup φ) τ w' hw) ∧
    (∀ ξ, ∀ c ∈ fam.tups φ ξ,
      (∀ ρ i' e, e ∈ c.ti.E ρ i' → (c.ePre ρ i' e).Nonempty) ∧
        (∀ ρ j' l, l ∈ c.ti.L ρ j' → (c.lPre ρ j' l).Nonempty)) ∧
    (∀ ξ, ∀ c ∈ fam.tups φ ξ, ∀ ρ i' e, ∀ q ∈ c.ePre ρ i' e, q.1 < rd.eOff numR) ∧
    (∀ τ (hτ : τ < (fam.tups φ sr2lcξ0).length),
      sr2lcCand inst (fam.pv π) (fam.frame φ) rd (fam.etup φ) τ ≤
        ((fam.tups φ sr2lcξ0)[τ]).ti.capA * ((fam.tups φ sr2lcξ0)[τ]).lMass) ∧
    (∀ ξ, ∀ c ∈ fam.tups φ ξ, c.pop = 0 ∧ ∃ X₁ X₂, c.sig = (sr2lvkdGeoOf L W N es).sig X₁ X₂) := by
  intro fam
  by_cases h : 0 < numR ∧ 0 < numJ
  · set g := (sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)
    set lab := sr2lvlLab g (fun l₁ l₂ => (sr2lvkdGeoOf L W N es).sig (sr2lveWordN φ l₁)
      (sr2lveWordN φ l₂)) π ⟨0, h.1⟩ ⟨0, h.2⟩
    have htups : ∀ ξ, fam.tups φ ξ = sr2lvtTups inst π
        (sr2lvgFrame g (sr2lvkdEnt L W η N es) (sr2lvkdT L W η N es) (numR := numR) π) rd ξ lab :=
      fun ξ => dif_pos h
    have hetup : fam.etup φ = lab.etup := funext fun x => dif_pos h
    obtain ⟨hl, hr⟩ := sr2lvl_lab_ok inst π g ((sr2lvkdGeoOf L W N es).par_ok _)
      (sr2lvkdEnt L W η N es) (sr2lvkdT L W η N es) _ ⟨0, h.1⟩ ⟨0, h.2⟩ hdec
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := sr2lvkdt_ok inst π _ rd lab hl hr hmono
    have hget : ∀ ξ τ (hτ : τ < (fam.tups φ ξ).length), (fam.tups φ ξ)[τ] =
        (sr2lvtTups inst π (sr2lvgFrame g (sr2lvkdEnt L W η N es) (sr2lvkdT L W η N es)
          (numR := numR) π) rd ξ lab)[τ]'(htups ξ ▸ hτ) :=
      fun ξ τ hτ => List.getElem_of_eq (htups ξ) hτ
    refine ⟨fun ξ => by rw [htups, htups]; exact h1 ξ, fun ξ => by rw [htups]; exact h2 ξ,
      fun ξ => by rw [htups]; exact h3 ξ, fun x hx => by rw [htups, hetup]; exact h4 x hx,
      fun ξ τ hτ w' hw => by rw [hget, hetup]; exact h5 ξ τ _ w' hw,
      fun ξ c hc => h6 ξ c (htups ξ ▸ hc), fun ξ c hc => h7 ξ c (htups ξ ▸ hc),
      fun τ hτ => by rw [hget, hetup]; exact h8 τ _, fun ξ c hc => ?_⟩
    obtain ⟨τ, -, rfl⟩ := sr2lvt_mem inst π _ rd ξ lab (htups ξ ▸ hc)
    exact ⟨rfl, _, _, rfl⟩
  · have htups : ∀ ξ, fam.tups φ ξ = [] := fun ξ => dif_neg h
    have hnone : ∀ (v : Fin numR) (j : Fin numJ), False := fun v j => h ⟨v.pos, j.pos⟩
    simp only [htups]
    refine ⟨fun _ => by simp, fun ξ v p _ _ a => ?_, fun ξ v p _ _ a => ?_, fun x _ => ?_,
      fun ξ τ hτ => absurd hτ (by simp), fun ξ c hc => absurd hc (by simp),
      fun ξ c hc => absurd hc (by simp), fun τ hτ => absurd hτ (by simp),
      fun ξ c hc => absurd hc (by simp)⟩
    · rw [card_eq_zero.2 (eq_empty_of_forall_notMem fun q _ => hnone v q.2.1)]; rfl
    · rw [sum_eq_zero fun q _ => (hnone v q.2.1).elim]; rfl
    · exact (hnone x.1 x.2.1).elim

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
# Shared-rows 2.8532298: the dense visible family, menu fields (`ModSr2LayVisKindFamMenu`)

Prefix `sr2lvkdm`. For the dense visible menu `sr2lvkdMenu L W` and entry `sr2lvkdEnt`:
* `sr2lvkdm_menu_ok`: every factor of the menu is a scaled block template (`hmenu`);
* `sr2lvkdm_group`: the grouping (`sr2lnk_group` at `bp = sr2lvkdM`, `Lr = sr2lvkdLr`): `t ≥ 1`,
  copies `≤ B`, coverage and the cost inequality, once `K M ≤ Lr`;
* `sr2lvkdm_ent_mem`: the entry is on the menu;
* `sr2lvkdm_ent_dense`: all-unprojected words give an all-dense entry;
* `sr2lvkdm_Lr_ge`: `K M ≤ Lr` for large `N`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- **The menu restriction**: every factor of the dense menu is a scaled block template. -/
theorem sr2lvkdm_menu_ok (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) :
    ∀ s ∈ sr2lvkdMenu L W, ∀ f ∈ s.1, Sr2lvcMenuFactor L W f := by
  intro s hs f hf
  unfold sr2lvkdMenu sr2itMenu at hs
  obtain ⟨ks, -, rfl⟩ := List.mem_map.mp hs
  simp only [sr2itFactors, List.mem_ofFn] at hf
  obtain ⟨i, rfl⟩ := hf
  refine Or.inl ⟨i, ks i, ?_⟩
  unfold sr2lvkdTy sr2lvcFactor
  split <;> simp [sr2itScale]

theorem sr2lvkdm_M_pos (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : 0 < sr2lvkdM L W := by
  unfold sr2lvkdM
  exact prod_pos fun j _ => by positivity

theorem sr2lvkdm_K_pos (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : 0 < sr2lvkdK L W :=
  Nat.succ_pos _

/-- **The grouping of an instance.** -/
theorem sr2lvkdm_group {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
    (hLr : (sr2lvkdK L W : ℝ) * sr2lvkdM L W ≤ sr2lvkdLr L η N)
    (c : Fin L.nb → ℝ) (hc : ∀ j, 0 ≤ c j) :
    0 < sr2lvkdT L W η N es ∧ (∀ j, sr2lvkdKs L W η N es j ≤ sr2lvkdB L W) ∧
      (∀ j, ((L.lam (sr2lvkdXs N es) j : ℚ) : ℝ) * sr2lvkdLr L η N ≤
        ((sr2lvkdT L W η N es * sr2lvkdKs L W η N es j * sr2lvkdM L W : ℕ) : ℝ)) ∧
      (sr2lvkdM L W : ℝ) * (sr2lvkdT L W η N es * ∑ j, (sr2lvkdKs L W η N es j : ℝ) * c j) ≤
        sr2lvkdLr L η N * ∑ j, ((L.lam (sr2lvkdXs N es) j : ℚ) : ℝ) * c j +
          sr2lvkdLr L η N / sr2lvkdK L W * ∑ j, c j +
          sr2lvkdM L W * (1 + L.nb / sr2lvkdK L W) * ∑ j, c j := by
  have hlam : ∀ j, (0 : ℝ) ≤ ((L.lam (sr2lvkdXs N es) j : ℚ) : ℝ) := fun j => by
    exact_mod_cast hL.lam_nonneg _ hdom j
  have hsum : ∑ j, ((L.lam (sr2lvkdXs N es) j : ℚ) : ℝ) = 1 := by
    rw [← Rat.cast_sum, hL.lam_sum _ hdom, Rat.cast_one]
  obtain ⟨ht, hks, hcov, hcost⟩ := sr2lnk_group _ hlam hsum (sr2lvkdm_M_pos L W)
    (sr2lvkdm_K_pos L W) hLr c hc
  refine ⟨ht, fun j => (hks j).trans (by unfold sr2lvkdB; omega), hcov, hcost⟩

/-- The entry of an instance is on the menu once the grouping holds. -/
theorem sr2lvkdm_ent_mem {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
    (hLr : (sr2lvkdK L W : ℝ) * sr2lvkdM L W ≤ sr2lvkdLr L η N) :
    sr2lvkdEnt L W η N es ∈ sr2lvkdMenu L W :=
  sr2itMenu_mem _ _ (sr2lvkdm_group hL W hdom hLr (fun _ => 0) (fun _ => le_rfl)).2.1

/-- An unprojected word's factor is dense. -/
theorem sr2lvkdm_factor_dense (W : Sr2VisWord) (hW : W.proj = none) (s : Sr2Lists) (w d : ℚ)
    (k : ℕ) : sr2lvfIsDense (sr2lvcFactor W s w d k) := by
  have hg : (W.prod s w d).gate = none := by simp [Sr2VisWord.prod, hW]
  unfold sr2lvcFactor
  split
  · rename_i h; rw [hg] at h; simp at h
  · trivial

/-- **All-unprojected words give an all-dense entry.** -/
theorem sr2lvkdm_ent_dense (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (hdense : ∀ j, (W j).proj = none) (η : ℚ) (N : ℕ) (es : List ℕ) :
    ∀ f ∈ (sr2lvkdEnt L W η N es).1, sr2lvfIsDense f := by
  intro f hf
  simp only [sr2lvkdEnt, sr2itFactors, List.mem_ofFn] at hf
  obtain ⟨i, rfl⟩ := hf
  have := sr2lvkdm_factor_dense (W i) (hdense i) (L.blk i).s (L.blk i).w (L.blk i).d 1
  unfold sr2lvkdTy
  revert this
  generalize sr2lvcFactor (W i) (L.blk i).s (L.blk i).w (L.blk i).d 1 = g
  cases g <;> simp [sr2itScale, sr2lvfIsDense]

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
# Dense visible kind, param block: safety of the machine (`hok`)

Discharges the `hok` hypothesis of `sr2lvkdq_par_meets` (prefix `sr2lvkdy`): the machine
`sr2lvkdqL` is safe at the start block `sr2lvkdqG0` whenever the word is at least
`sr2lvkdyVeng L W η N = sr2lvkdvVm (sr2lvkdyC L W η) (sr2lvkdyV L W η N)`, where the linear-form
cells are bounded by `sr2lvkdyV … N = A · (log₂ N + 1)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The machine constants of the dense kind. -/
noncomputable def sr2lvkdyC (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) : Sr2lvkdvC :=
  ⟨L.nb, sr2lvkdK L W, sr2lvkdB L W, sr2lvkdCap η, sr2lvkdqTab L W⟩

theorem sr2lvkdy_rest (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) :
    (sr2lvkdyC L W η).rest = sr2lvkdqRest L W η := rfl

/-- The linear-form constant of a spec. -/
def sr2lvkdyA (s : Sr2lvkdrLS) : ℕ :=
  ⌈((s.c.map fun c => |c|).sum)⌉₊ * (⌈s.p⌉₊ + ⌈s.q⌉₊) + 1

theorem sr2lvkdy_qsum (lf : ℕ → ℤ × ℤ) : ∀ (c : List ℚ) (i : ℕ),
    (∀ r < c.length, 0 ≤ ((lf (i + r)).1 : ℚ) / (lf (i + r)).2 ∧
      ((lf (i + r)).1 : ℚ) / (lf (i + r)).2 ≤ 1) →
    |sr2lvkdrQSum lf i c| ≤ (c.map fun c => |c|).sum
  | [], _, _ => by simp [sr2lvkdrQSum]
  | a :: t, i, h => by
    simp only [sr2lvkdrQSum, List.map_cons, List.sum_cons]
    have ih := sr2lvkdy_qsum lf t (i + 1) (fun r hr => by
      have := h (r + 1) (by simp; omega); rwa [show i + (r + 1) = i + 1 + r by omega] at this)
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero] at h0
    have e : a * ((lf i).1 : ℚ) / (lf i).2 = a * (((lf i).1 : ℚ) / (lf i).2) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul]
    have : |((lf i).1 : ℚ) / (lf i).2| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h0.1, h0.2]
    nlinarith [abs_nonneg a]

theorem sr2lvkdy_val_le (s : Sr2lvkdrLS) (hp : 0 ≤ s.p) (hq : 0 ≤ s.q) (lf : ℕ → ℤ × ℤ)
    (hde : ∀ r < s.c.length, 0 < (lf r).2)
    (hl : ∀ r < s.c.length, 0 ≤ ((lf r).1 : ℚ) / (lf r).2 ∧ ((lf r).1 : ℚ) / (lf r).2 ≤ 1)
    (n : ℕ) : s.val lf n ≤ sr2lvkdyA s * (n + 1) := by
  have hQ := sr2lvkdy_qsum lf s.c 0 (fun r hr => by rw [Nat.zero_add]; exact hl r hr)
  set C := (s.c.map fun c => |c|).sum
  set x := sr2lvkdrQSum lf 0 s.c * (s.p * n + s.q)
  have hpn : 0 ≤ s.p * n + s.q := by positivity
  have hx : x ≤ ((sr2lvkdyA s * (n + 1) : ℕ) : ℚ) := by
    have h1 : x ≤ C * (s.p * n + s.q) :=
      (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hpn]; exact mul_le_mul_of_nonneg_right hQ hpn)
    have hC0 : 0 ≤ C := le_trans (abs_nonneg _) hQ
    have hC := Nat.le_ceil C
    have hP := Nat.le_ceil s.p
    have hQq := Nat.le_ceil s.q
    have hn : (0 : ℚ) ≤ n := by positivity
    unfold sr2lvkdyA
    push_cast
    have h2 : C * (s.p * n + s.q) ≤ (⌈C⌉₊ : ℚ) * ((⌈s.p⌉₊ : ℚ) * n + ⌈s.q⌉₊) :=
      mul_le_mul hC (by nlinarith) hpn (by positivity)
    have h3 : (⌈C⌉₊ : ℚ) * ((⌈s.p⌉₊ : ℚ) * n + ⌈s.q⌉₊) ≤
        ((⌈C⌉₊ : ℚ) * (⌈s.p⌉₊ + ⌈s.q⌉₊) + 1) * (n + 1) := by
      have : (0 : ℚ) ≤ ⌈C⌉₊ := by positivity
      have : (0 : ℚ) ≤ ⌈s.p⌉₊ := by positivity
      have : (0 : ℚ) ≤ ⌈s.q⌉₊ := by positivity
      nlinarith [mul_nonneg (mul_nonneg ‹(0 : ℚ) ≤ ⌈C⌉₊› ‹(0 : ℚ) ≤ ⌈s.q⌉₊›) hn]
    linarith
  rw [s.val_eq hp hq lf hde n]
  have hc : ⌈x⌉₊ ≤ sr2lvkdyA s * (n + 1) := Nat.ceil_le.mpr hx
  split_ifs
  · exact hc
  · exact (Nat.floor_le_ceil _).trans hc

/-- The total linear-form constant. -/
noncomputable def sr2lvkdyAt (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) : ℕ :=
  ((sr2lvkdqSs L W η).map sr2lvkdyA).sum

/-- The bound of the linear-form cells. -/
noncomputable def sr2lvkdyV (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) : ℕ :=
  sr2lvkdyAt L W η * (Nat.log2 N + 1)

/-- The machine word bound. -/
noncomputable def sr2lvkdyVeng (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) : ℕ :=
  sr2lvkdvVm (sr2lvkdyC L W η) (sr2lvkdyV L W η N)

theorem sr2lvkdy_lam (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L) (N : ℕ)
    (es : List ℕ) (hdom : S.dom (es.map (srExchRate N))) :
    ∀ r < L.nb, 0 < (sr2lvkdqLf0 L N es r).2 ∧
      0 ≤ ((sr2lvkdqLf0 L N es r).1 : ℚ) / (sr2lvkdqLf0 L N es r).2 ∧
      ((sr2lvkdqLf0 L N es r).1 : ℚ) / (sr2lvkdqLf0 L N es r).2 ≤ 1 := by
  intro r hr
  obtain ⟨h1, h2⟩ := sr2lvkdq_lf0 L N es ⟨r, hr⟩
  refine ⟨h1, ?_, ?_⟩ <;> rw [← h2]
  · exact hL.lam_nonneg _ hdom _
  · rw [← hL.lam_sum _ hdom]
    exact Finset.single_le_sum (fun j _ => hL.lam_nonneg _ hdom j) (Finset.mem_univ _)

theorem sr2lvkdy_bd (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) (N : ℕ) (es : List ℕ)
    (hdom : S.dom (es.map (srExchRate N))) :
    ∀ x, 3 ≤ x → x < sr2lvkdqE L.nb → sr2lvkdqG0 L W η N es x ≤ sr2lvkdyV L W η N := by
  intro x h3 hx
  have hl := sr2lvkdy_lam S L hL N es hdom
  obtain ⟨hc, hp, hq, -⟩ := sr2lvkdq_sp_shape L W hη x
  simp only [sr2lvkdqG0, h3, hx, and_self, ite_true, Nat.cast_le]
  refine (sr2lvkdy_val_le _ hp hq _ (fun r hr => (hl r (by omega)).1)
    (fun r hr => (hl r (by omega)).2) _).trans ?_
  unfold sr2lvkdyV
  apply Nat.mul_le_mul_right
  unfold sr2lvkdyAt
  apply List.le_sum_of_mem
  simp only [sr2lvkdqSs, List.map_map, List.mem_map, List.mem_range, Function.comp]
  exact ⟨x - 3, by unfold sr2lvkdqE at hx; omega, by rw [show 3 + (x - 3) = x by omega]⟩

theorem sr2lvkdy_cst_ok {W : ℤ} (hW : 0 ≤ W) : ∀ (xs : List ℕ) (g : ℕ → ℤ),
    sr2lkriOkL W 0 (xs.map fun x => Sr2lkriIns.cst x 0) g
  | [], _ => trivial
  | _ :: t, g => ⟨by simpa [Sr2lkriIns.Ok] using hW, sr2lvkdy_cst_ok hW t _⟩

/-- **`hok`**: the machine is safe at the start block. -/
theorem sr2lvkdy_ok (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) (N : ℕ) (es : List ℕ) (Wd : ℤ)
    (hdom : S.dom (es.map (srExchRate N))) (hW : (sr2lvkdyVeng L W η N : ℤ) ≤ Wd) :
    sr2lkriOkL Wd 0 (sr2lvkdqL L W η) (sr2lvkdqG0 L W η N es) := by
  have hW0 : 0 ≤ Wd := le_trans (by positivity) hW
  unfold sr2lvkdqL
  rw [sr2lkriOkL_append]
  refine ⟨sr2lvkdy_cst_ok hW0 _ _, ?_⟩
  rw [← sr2lvkdy_rest]
  have hz : Sr2lvkdwZ (sr2lvkdyC L W η).nb (sr2lkriRun 0 (sr2lvkdqZ L.nb) (sr2lvkdqG0 L W η N es)) := by
    intro x hx
    unfold sr2lvkdqZ
    rw [sr2lvkdq_runZ_aux]
    rw [if_pos]
    simp only [sr2lvkdyC] at hx
    simp only [List.mem_append, List.mem_range, List.mem_map]
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr ⟨x - sr2lvkdqE L.nb, by omega, by omega⟩
  refine sr2lvkdw_ok _ hz (V := sr2lvkdyV L W η N) ?_ (sr2lvkdm_K_pos L W) ?_ hW
  · intro x h3 hx
    simp only [sr2lvkdyC] at hx
    have e : sr2lkriRun 0 (sr2lvkdqZ L.nb) (sr2lvkdqG0 L W η N es) x = sr2lvkdqG0 L W η N es x := by
      unfold sr2lvkdqZ
      rw [sr2lvkdq_runZ_aux, if_neg]
      simp only [List.mem_append, List.mem_range, List.mem_map, not_or, not_exists, not_and]
      exact ⟨by omega, fun y _ => by omega⟩
    rw [e]
    refine ⟨by simp only [sr2lvkdqG0]; split_ifs <;> positivity,
      by exact_mod_cast sr2lvkdy_bd S L hL W hη N es hdom x h3 hx⟩
  · show 1 ≤ sr2lvkdB L W
    unfold sr2lvkdB; have := sr2lvkdm_K_pos L W; omega

/-- The block after the zero phase. -/
noncomputable def sr2lvkdyGZ (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : ℕ → ℤ :=
  sr2lkriRun 0 (sr2lvkdqZ L.nb) (sr2lvkdqG0 L W η N es)

theorem sr2lvkdy_gz_lin (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (x : ℕ) (h3 : 3 ≤ x) (hx : x < sr2lvkdqE L.nb) :
    sr2lvkdyGZ L W η N es x = ((sr2lvkdqSp L W η x).val (sr2lvkdqLf0 L N es) (Nat.log2 N) : ℤ) := by
  unfold sr2lvkdyGZ sr2lvkdqZ
  rw [sr2lvkdq_runZ_aux, if_neg]
  · simp only [sr2lvkdqG0, h3, hx, and_self, ite_true]
  · simp only [List.mem_append, List.mem_range, List.mem_map, not_or, not_exists, not_and]
    exact ⟨by omega, fun y _ => by omega⟩

/-- **The param block, cell by cell** (`Sr2lvkdwFin` at the zero-phase block). -/
theorem sr2lvkdy_fin (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) :
    Sr2lvkdwFin (sr2lvkdyC L W η) (sr2lvkdyGZ L W η N es)
      (sr2lkriRun 0 (sr2lvkdqL L W η) (sr2lvkdqG0 L W η N es)) := by
  unfold sr2lvkdqL
  rw [sr2lkriRun_append, ← sr2lvkdy_rest]
  refine sr2lvkdw_fin _ ?_ ?_
  · intro x hx
    unfold sr2lvkdyGZ sr2lvkdqZ
    rw [sr2lvkdq_runZ_aux, if_pos]
    simp only [sr2lvkdyC] at hx
    simp only [List.mem_append, List.mem_range, List.mem_map]
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr ⟨x - sr2lvkdqE L.nb, by omega, by omega⟩
  · rw [sr2lvkdy_gz_lin L W η N es 3 le_rfl (by unfold sr2lvkdqE; omega)]; positivity

/-- The param block entries are the cells of the final block. -/
theorem sr2lvkdy_par_get (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (x : ℕ) (hx : x < sr2lvkdqNp L.nb) :
    (sr2lvkdqPar L W η N es)[x]? =
      some (sr2lkriRun 0 (sr2lvkdqL L W η) (sr2lvkdqG0 L W η N es) x) := by
  unfold sr2lvkdqPar
  rw [List.getElem?_ofFn]
  simp [hx]

/-- **The `par` contract of the dense kind** (`sr2lvkdq_par_meets` with `hok` discharged). -/
theorem sr2lvkdy_par_meets (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {m : ℕ} (har : Sr2Arity S m)
    {P : Program} {p iLam iLog iDiv iPow CL KL : ℕ} {needL : List ℕ → Need}
    (hp : P[p]? = some (sr2lvkdqBody L W η m iLam iLog iDiv iPow))
    (hlog : P[iLog]? = some srLog2Body) (hdiv : P[iDiv]? = some srDivNatBody)
    (hpow : P[iPow]? = some paPow2Body)
    (hlam : ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (OUT : ℕ) (μ : ℕ → ℤ),
      es.length = m → S.dom (es.map (srExchRate N)) → (needL [N]).Ok lim OUT dp →
      Meets lim P iLam dp ([(N : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
        (CL * (Nat.log2 N + es.sum + 2) ^ KL)
        (fun _ μ' => sr2lvkdqLamPost L N KL OUT es μ' ∧ ∀ a < OUT, μ' a = μ a))
    (lim : Limits) (dp N : ℕ) (es : List ℕ) (μ : ℕ → ℤ) (PB : ℕ)
    (hdom : S.dom (es.map (srExchRate N)))
    (hneed : (sr2lvkdqNeed L W η KL needL (sr2lvkdyVeng L W η) [N]).Ok lim PB dp) :
    Meets lim P p dp ([(N : ℤ), (PB : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (sr2lvkdqTpar L W η m CL KL N es)
      (fun _ μ' => Seg μ' PB (sr2lvkdqPar L W η N es) ∧ ∀ a < PB, μ' a = μ a) :=
  sr2lvkdq_par_meets S L W hη har hp hlog hdiv hpow hlam
    (fun N es Wd hdom hW => sr2lvkdy_ok S L hL W hη N es Wd hdom hW) lim dp N es μ PB hdom hneed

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
# Dense visible kind, param block: the need is polynomial (`ModSr2LayVisKindDenseRamNeed`)

Prefix `sr2lvkdn`. `sr2lvkdn_need_poly`: `PolyNeedN (sr2lvkdqNeed L W η KL needL
(sr2lvkdyVeng L W η))` whenever the λ program's need `needL` is polynomial. The machine word
`sr2lvkdyVeng` is `2^V·poly(V) + poly(V)` with `V = At (log₂ N + 1)`, so `2^V ≤ 2^At (N+1)^At`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- A need bounded by `A · Π (p + 1)^e` in all three fields is polynomial. -/
theorem sr2lvkdn_polyNeedN {need : List ℕ → Need} (A e : ℕ)
    (h : ∀ ps, (need ps).word ≤ A * (ps.map (· + 1)).prod ^ e ∧
      (need ps).cells ≤ A * (ps.map (· + 1)).prod ^ e ∧
      (need ps).depth ≤ A * (ps.map (· + 1)).prod ^ e) : PolyNeedN need := by
  refine ⟨A, e, fun ps => ?_⟩
  have hA : A ≤ 2 ^ A := Nat.lt_two_pow_self.le
  obtain ⟨h1, h2, h3⟩ := h ps
  simp only [polyBound]
  exact ⟨le_trans h1 (Nat.mul_le_mul_right _ hA), le_trans h2 (Nat.mul_le_mul_right _ hA),
    le_trans h3 (Nat.mul_le_mul_right _ hA)⟩

theorem sr2lvkdn_getD_le_prod (ps : List ℕ) (i : ℕ) :
    ps.getD i 0 + 1 ≤ (ps.map (· + 1)).prod := by
  induction ps generalizing i with
  | nil => simp
  | cons q ps ih =>
    have hpos : 1 ≤ (ps.map (· + 1)).prod := List.one_le_prod_of_one_le (by simp)
    cases i with
    | zero => simp only [List.getD_cons_zero, List.map_cons, List.prod_cons]; nlinarith
    | succ i =>
      simp only [List.getD_cons_succ, List.map_cons, List.prod_cons]
      have := ih i; nlinarith

theorem sr2lvkdn_two_pow_log (a N : ℕ) : 2 ^ (a * (Nat.log2 N + 1)) ≤ 2 ^ a * (N + 1) ^ a := by
  have h : 2 ^ Nat.log2 N ≤ N + 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · exact (Nat.log2_self_le (by omega)).trans (by omega)
  rw [← mul_pow, mul_comm a, pow_mul, pow_succ]
  exact Nat.pow_le_pow_left (by rw [mul_comm]; exact Nat.mul_le_mul_left 2 h) _

theorem sr2lvkdn_pow_le {X a e : ℕ} (hX : 1 ≤ X) (h : a ≤ e) : X ^ a ≤ X ^ e :=
  Nat.pow_le_pow_right hX h

/-- The machine word bound is polynomial in `N`. -/
theorem sr2lvkdn_veng (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) :
    ∃ A : ℕ, ∀ N, sr2lvkdyVeng L W η N ≤ A * (N + 1) ^ (sr2lvkdyAt L W η + 1) := by
  set At := sr2lvkdyAt L W η
  set c := sr2lvkdyC L W η
  refine ⟨2 ^ At * (4 * c.nb * At + 1) + 4 * c.nb * At + c.K + (At + 1) * (c.B + 1) ^ (c.nb + 1) +
    c.tab.length + c.tab.sum + (c.cap + 1) ^ 3 + 4 * At + 4, fun N => ?_⟩
  set X := N + 1
  have hX : 1 ≤ X := by omega
  set P := X ^ (At + 1)
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ hX
  have hXP : X ≤ P := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ P := sr2lvkdn_pow_le hX (by omega)
  set V := sr2lvkdyV L W η N
  have hV : V ≤ At * X := by
    show At * (Nat.log2 N + 1) ≤ At * X
    exact Nat.mul_le_mul_left _ (by have := Nat.log2_le_self N; omega)
  have h2V : 2 ^ V ≤ 2 ^ At * X ^ At := sr2lvkdn_two_pow_log At N
  have hXA : X ^ At * X = P := (pow_succ X At).symm
  have t1 : 2 ^ V * (4 * c.nb * V + 1) ≤ 2 ^ At * (4 * c.nb * At + 1) * P := by
    calc 2 ^ V * (4 * c.nb * V + 1) ≤ (2 ^ At * X ^ At) * (4 * c.nb * At * X + 1 * X) := by
          apply Nat.mul_le_mul h2V
          have := Nat.mul_le_mul_left (4 * c.nb) hV
          nlinarith
      _ = 2 ^ At * (4 * c.nb * At + 1) * (X ^ At * X) := by ring
      _ = 2 ^ At * (4 * c.nb * At + 1) * P := by rw [hXA]
  have t2 : 4 * c.nb * V ≤ 4 * c.nb * At * P := by
    calc 4 * c.nb * V ≤ 4 * c.nb * (At * X) := Nat.mul_le_mul_left _ hV
      _ ≤ 4 * c.nb * (At * P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hXP)
      _ = 4 * c.nb * At * P := by ring
  have t3 : (V + 1) * (c.B + 1) ^ (c.nb + 1) ≤ (At + 1) * (c.B + 1) ^ (c.nb + 1) * P := by
    have : V + 1 ≤ (At + 1) * P := by nlinarith
    calc (V + 1) * (c.B + 1) ^ (c.nb + 1) ≤ ((At + 1) * P) * (c.B + 1) ^ (c.nb + 1) :=
          Nat.mul_le_mul_right _ this
      _ = (At + 1) * (c.B + 1) ^ (c.nb + 1) * P := by ring
  have t4 : 4 * V ≤ 4 * At * P := by
    calc 4 * V ≤ 4 * (At * X) := Nat.mul_le_mul_left _ hV
      _ ≤ 4 * (At * P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hXP)
      _ = 4 * At * P := by ring
  have e : sr2lvkdyVeng L W η N = 2 ^ V * (4 * c.nb * V + 1) + 4 * c.nb * V + c.K +
      (V + 1) * (c.B + 1) ^ (c.nb + 1) + c.tab.length + c.tab.sum + (c.cap + 1) ^ 3 +
      4 * V + 4 := rfl
  rw [e]
  have k1 : c.K ≤ c.K * P := Nat.le_mul_of_pos_right _ hP1
  have k2 : c.tab.length ≤ c.tab.length * P := Nat.le_mul_of_pos_right _ hP1
  have k3 : c.tab.sum ≤ c.tab.sum * P := Nat.le_mul_of_pos_right _ hP1
  have k4 : (c.cap + 1) ^ 3 ≤ (c.cap + 1) ^ 3 * P := Nat.le_mul_of_pos_right _ hP1
  have k5 : 4 ≤ 4 * P := by omega
  have eq : (2 ^ At * (4 * c.nb * At + 1) + 4 * c.nb * At + c.K +
      (At + 1) * (c.B + 1) ^ (c.nb + 1) + c.tab.length + c.tab.sum + (c.cap + 1) ^ 3 +
      4 * At + 4) * P = 2 ^ At * (4 * c.nb * At + 1) * P + 4 * c.nb * At * P + c.K * P +
      (At + 1) * (c.B + 1) ^ (c.nb + 1) * P + c.tab.length * P + c.tab.sum * P +
      (c.cap + 1) ^ 3 * P + 4 * At * P + 4 * P := by ring
  rw [eq]
  omega

/-- The linear-form word bound `Wl(U) = Cw · U^{nb+1}`. -/
theorem sr2lvkdn_wl (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) (U : ℕ) :
    sr2lvkdqWl L W η U = ((sr2lvkdqSs L W η).map fun s =>
      4 * (sr2lvkdrAbs s.as + 1) * (s.pa + s.qa + s.Dd + 1)).sum * U ^ (L.nb + 1) := by
  unfold sr2lvkdqWl
  rw [← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  obtain ⟨x, -, -, rfl⟩ := sr2lvkdq_ss_mem hs
  rw [Sr2lvkdrLS.W, (sr2lvkdq_sp_shape L W hη x).1]

/-- **The need of the dense param procedure is polynomial.** -/
theorem sr2lvkdn_need_poly (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η)
    (KL : ℕ) {needL : List ℕ → Need} (hpl : PolyNeedN needL) :
    PolyNeedN (sr2lvkdqNeed L W η KL needL (sr2lvkdyVeng L W η)) := by
  obtain ⟨s, k, hsk⟩ := hpl
  obtain ⟨Av, hAv⟩ := sr2lvkdn_veng L W η
  set At := sr2lvkdyAt L W η
  set Cw := ((sr2lvkdqSs L W η).map fun s =>
      4 * (sr2lvkdrAbs s.as + 1) * (s.pa + s.qa + s.Dd + 1)).sum
  set e := k + (KL + 1) * (L.nb + 1) + At + 1
  refine sr2lvkdn_polyNeedN (2 ^ s + Cw * 2 ^ ((KL + 1) * (L.nb + 1)) + Av + 4 +
    sr2lvkdqNp L.nb + 2 * L.nb + 1) e fun ps => ?_
  set N := ps.getD 0 0
  set X := N + 1
  have hX : 1 ≤ X := by omega
  set Pr := (ps.map (· + 1)).prod
  have hXP : X ≤ Pr := sr2lvkdn_getD_le_prod ps 0
  set Q := Pr ^ e
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  have hXe : ∀ a ≤ e, X ^ a ≤ Q := fun a ha =>
    (sr2lvkdn_pow_le hX ha).trans (Nat.pow_le_pow_left hXP e)
  have hXQ : X ≤ Q := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ Q := hXe 1 (by omega)
  obtain ⟨w1, c1, d1⟩ := hsk [N]
  have hpb : polyBound s k [N] = 2 ^ s * X ^ k := by simp [polyBound, X]
  rw [hpb] at w1 c1 d1
  have hL1 : 2 ^ s * X ^ k ≤ 2 ^ s * Q := Nat.mul_le_mul_left _ (hXe k (by omega))
  have hU : sr2lvkdqU KL N ≤ 2 ^ (KL + 1) * X ^ (KL + 1) := by
    unfold sr2lvkdqU
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have hWl : sr2lvkdqWl L W η (sr2lvkdqU KL N) ≤ Cw * 2 ^ ((KL + 1) * (L.nb + 1)) * Q := by
    rw [sr2lvkdn_wl L W hη]
    calc Cw * sr2lvkdqU KL N ^ (L.nb + 1) ≤ Cw * (2 ^ (KL + 1) * X ^ (KL + 1)) ^ (L.nb + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU _)
      _ = Cw * 2 ^ ((KL + 1) * (L.nb + 1)) * X ^ ((KL + 1) * (L.nb + 1)) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]; ring
      _ ≤ Cw * 2 ^ ((KL + 1) * (L.nb + 1)) * Q :=
          Nat.mul_le_mul_left _ (hXe _ (by omega))
  have hVe : sr2lvkdyVeng L W η N ≤ Av * Q :=
    (hAv N).trans (Nat.mul_le_mul_left _ (hXe _ (by omega)))
  have e1 : (sr2lvkdqNeed L W η KL needL (sr2lvkdyVeng L W η) ps).word =
      (needL [N]).word + sr2lvkdqWl L W η (sr2lvkdqU KL N) + sr2lvkdyVeng L W η N + 2 * N + 2 :=
    rfl
  have e2 : (sr2lvkdqNeed L W η KL needL (sr2lvkdyVeng L W η) ps).cells =
      sr2lvkdqNp L.nb + 2 * L.nb + (needL [N]).cells := rfl
  have e3 : (sr2lvkdqNeed L W η KL needL (sr2lvkdyVeng L W η) ps).depth =
      (needL [N]).depth + 1 := rfl
  have eq : (2 ^ s + Cw * 2 ^ ((KL + 1) * (L.nb + 1)) + Av + 4 + sr2lvkdqNp L.nb + 2 * L.nb + 1) *
      Q = 2 ^ s * Q + Cw * 2 ^ ((KL + 1) * (L.nb + 1)) * Q + Av * Q + 4 * Q +
      (sr2lvkdqNp L.nb + 2 * L.nb + 1) * Q := by ring
  have hcQ : sr2lvkdqNp L.nb + 2 * L.nb + 1 ≤ (sr2lvkdqNp L.nb + 2 * L.nb + 1) * Q :=
    Nat.le_mul_of_pos_right _ hQ1
  rw [e1, e2, e3, eq]
  refine ⟨by omega, by omega, by omega⟩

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
# Nested kind RAM: the param procedure (`ModSr2LayNestedKindRamPp`)

Prefix `sr2lnkrx`. This module instantiates the generic param procedure
(`sr2lnkrq_par_meets`, ModSr2LayNestedKindRamPq) with the nested forms `sr2lnkrbSs L nc η ssX`
and the machine `sr2lnkrbL L nc η`:

* `sr2lnkrx_ns_le`: `Ns_j ≤ B(N) = Bc (log₂ N + 1)`, where `Bc = ⌈1 + η/δ⌉₊`.
* `sr2lnkrx_ok`: the machine is safe at `G0` under `sr2lnkrxVeng`.
* `sr2lnkrx_need_poly`: `PolyNeedN` of the need.
* `sr2lnkrx_par_meets`: the contract of `Sr2lkrwParts.par`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. The bound on `Ns_j` -/

/-- `Bc = ⌈1 + η/δ⌉₊`. -/
noncomputable def sr2lnkrxBc (L : Sr2LaySpec) (η : ℚ) : ℕ := ⌈1 + η / sr2lnksDel L⌉₊

/-- `B(N) = Bc (log₂ N + 1)`. -/
def sr2lnkrxB (Bc N : ℕ) : ℕ := Bc * (Nat.log2 N + 1)

theorem sr2lnkrx_lam_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {xs : List ℚ}
    (hdom : S.dom xs) (j : Fin L.nb) : 0 ≤ L.lam xs j ∧ L.lam xs j ≤ 1 := by
  refine ⟨hL.lam_nonneg _ hdom j, ?_⟩
  rw [← hL.lam_sum _ hdom]
  exact Finset.single_le_sum (f := fun i => L.lam xs i) (fun i _ => hL.lam_nonneg _ hdom i)
    (Finset.mem_univ j)

theorem sr2lnkrx_ns_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) (j : Fin L.nb) :
    sr2lnksNs L nc η N es j ≤ sr2lnkrxB (sr2lnkrxBc L η) N := by
  have hd := sr2lnksDel_pos hk hL
  obtain ⟨l0, l1⟩ := sr2lnkrx_lam_le hL hdom j
  unfold sr2lnksNs sr2lnkNs sr2lnkrxB sr2lnkrxBc sr2lnksXs
  apply Nat.ceil_le.2
  set c : ℚ := 1 + η / sr2lnksDel L with hc
  have hc0 : 0 ≤ c := by positivity
  have hLr : sr2lnksLr L η N = ((Nat.log2 N : ℝ) + 1) * (c : ℝ) := by
    unfold sr2lnksLr; rw [hc]; push_cast; ring
  have hLr0 : 0 ≤ sr2lnksLr L η N := by rw [hLr]; positivity
  have r0 : (0 : ℝ) ≤ (L.lam (es.map (srExchRate N)) j : ℝ) := by exact_mod_cast l0
  have r1 : (L.lam (es.map (srExchRate N)) j : ℝ) ≤ 1 := by exact_mod_cast l1
  have h1 : (L.lam (es.map (srExchRate N)) j : ℝ) * sr2lnksLr L η N / (sr2lnkBp L nc : ℝ) ≤
      sr2lnksLr L η N := by
    rcases Nat.eq_zero_or_pos (sr2lnkBp L nc) with h | h
    · rw [h]; simp only [Nat.cast_zero, div_zero]; exact hLr0
    · have hb : (1 : ℝ) ≤ sr2lnkBp L nc := by exact_mod_cast h
      rw [div_le_iff₀ (by linarith)]
      have : (L.lam (es.map (srExchRate N)) j : ℝ) * sr2lnksLr L η N ≤ sr2lnksLr L η N :=
        mul_le_of_le_one_left hLr0 r1
      nlinarith
  refine h1.trans ?_
  rw [hLr]
  have hcc : (c : ℝ) ≤ (⌈c⌉₊ : ℝ) := by exact_mod_cast Nat.le_ceil c
  push_cast
  have : (0 : ℝ) ≤ (Nat.log2 N : ℝ) + 1 := by positivity
  nlinarith

/-! ## 2. Safety -/

/-- The width bound `wm = 1 + Σ_{g<nb} (TC + FB + PA)`. -/
def sr2lnkrxWm (L : Sr2LaySpec) (nc : ℕ) : ℕ :=
  1 + ∑ g ∈ range L.nb, (sr2lnkrbWTC L nc g + sr2lnkrpFB L nc g + sr2lnkrbWPA L nc g)

/-- **The machine word** of the nested param procedure. -/
noncomputable def sr2lnkrxVeng (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (N : ℕ) : ℕ :=
  sr2lnkroW L.nb (sr2lnkK L) (sr2lnkrbRad L nc) (sr2lnkhCap η)
    (sr2lnkrxB (sr2lnkrxBc L η) N) (sr2lnkrxWm L nc)

theorem sr2lnkrx_wm (L : Sr2LaySpec) (nc : ℕ) {g : ℕ} (hg : g < L.nb) :
    sr2lnkrbWTC L nc g ≤ sr2lnkrxWm L nc ∧ sr2lnkrpFB L nc g ≤ sr2lnkrxWm L nc ∧
      sr2lnkrbWPA L nc g ≤ sr2lnkrxWm L nc := by
  have h := Finset.single_le_sum (f := fun g => sr2lnkrbWTC L nc g + sr2lnkrpFB L nc g +
    sr2lnkrbWPA L nc g) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hg)
  unfold sr2lnkrxWm
  omega

theorem sr2lnkrx_K (L : Sr2LaySpec) : 1 ≤ sr2lnkK L := by
  unfold sr2lnkK; omega

/-- The start block meets the hypotheses of the safety proof. -/
theorem sr2lnkrx_H {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) {η : ℚ} (hη : 0 ≤ η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
    (hX : Sr2lnkrbXOk L.nb nX ssX) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    Sr2lnkroH L.nb (sr2lnkK L) (sr2lnkrxB (sr2lnkrxBc L η) N) (sr2lnkrxWm L nc)
      (sr2lnkrbWTC L nc) (sr2lnkrpFB L nc) (sr2lnkrbWPA L nc)
      (sr2lnkrqG0 L (sr2lnkrbSs L nc η ssX) N es) := by
  obtain ⟨hz, hN, hS⟩ := sr2lnkrb_g0 hk hL nc hη hX N es
  refine ⟨hz, ?_, ?_, fun j hj => sr2lnkrx_wm L nc hj, by unfold sr2lnkrxWm; omega,
    sr2lnkrx_K L⟩
  · intro j hj
    rw [hN ⟨j, hj⟩]
    exact ⟨by positivity, by exact_mod_cast sr2lnkrx_ns_le hk hL nc hη hdom ⟨j, hj⟩⟩
  · intro i hi
    rw [hS ⟨i, hi⟩]
    positivity

/-- **The nested machine is safe at `G0`.** -/
theorem sr2lnkrx_ok {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) {η : ℚ} (hη : 0 ≤ η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
    (hX : Sr2lnkrbXOk L.nb nX ssX) (N : ℕ) (es : List ℕ) (Wd : ℤ)
    (hdom : S.dom (es.map (srExchRate N))) (hW : (sr2lnkrxVeng L nc η N : ℤ) ≤ Wd) :
    sr2lkriOkL Wd 0 (sr2lnkrbL L nc η) (sr2lnkrqG0 L (sr2lnkrbSs L nc η ssX) N es) := by
  unfold sr2lnkrbL
  exact sr2lnkro_ok (sr2lnkrx_H hk hL nc hη hX hdom) hW

/-- **The pool count `PA` (cell 3) fits in the machine word.** -/
theorem sr2lnkrx_pa_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) {η : ℚ} (hη : 0 ≤ η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
    (hX : Sr2lnkrbXOk L.nb nX ssX) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    0 ≤ sr2lkriRun 0 (sr2lnkrbL L nc η) (sr2lnkrqG0 L (sr2lnkrbSs L nc η ssX) N es) 3 ∧
      sr2lkriRun 0 (sr2lnkrbL L nc η) (sr2lnkrqG0 L (sr2lnkrbSs L nc η ssX) N es) 3 ≤
        sr2lnkrxVeng L nc η N := by
  have H := sr2lnkrx_H hk hL nc hη hX hdom
  set G0 := sr2lnkrqG0 L (sr2lnkrbSs L nc η ssX) N es
  set B := sr2lnkrxB (sr2lnkrxBc L η) N
  set wm := sr2lnkrxWm L nc
  have O := sr2lnkrv_out L.nb (sr2lnkK L) (sr2lnkrbRad L nc) (sr2lnkhCap η) (sr2lnkrbWTC L nc)
    (sr2lnkrpFB L nc) (sr2lnkrbWPA L nc) G0 H.z
  unfold sr2lnkrbL
  rw [O.pa]
  have w6 := H.W (w := sr2lnkrbWPA L nc) (c := wm) fun j hj => (sr2lnkrx_wm L nc hj).2.2
  set x := (sr2lnkrvt L.nb (sr2lnkK L) G0 : ℤ) * sr2lnkrvW L.nb (sr2lnkK L) G0 (sr2lnkrbWPA L nc)
  have hxE : x.toNat ≤ sr2lnkroE L.nb B wm := by
    have := w6.2.2.2
    unfold sr2lnkroE
    have h : (x.toNat : ℤ) ≤ ((L.nb * ((L.nb + 1) * B) * wm : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg w6.2.2.1]; push_cast; exact this
    exact_mod_cast h
  have h1 : 2 ^ x.toNat ≤ 2 ^ sr2lnkroE L.nb B wm := Nat.pow_le_pow_right (by norm_num) hxE
  have h2 : 2 ^ sr2lnkroE L.nb B wm ≤ (sr2lnkroQ L.nb B + 1) * 2 ^ (sr2lnkroE L.nb B wm + 2) := by
    rw [pow_add]
    nlinarith [Nat.one_le_two_pow (n := sr2lnkroE L.nb B wm)]
  have h3 : 2 ^ x.toNat ≤ sr2lnkrxVeng L nc η N := by
    refine h1.trans (h2.trans ?_)
    unfold sr2lnkrxVeng sr2lnkroW sr2lnkroWt
    generalize (sr2lnkroQ L.nb B + 1) * 2 ^ (sr2lnkroE L.nb B wm + 2) = z
    omega
  exact ⟨by positivity, by exact_mod_cast h3⟩

/-! ## 3. Polynomial bounds -/

/-- `f N ≤ A (N + 1)^e`. -/
def Sr2lnkrxPB (f : ℕ → ℕ) : Prop := ∃ A e : ℕ, ∀ N, f N ≤ A * (N + 1) ^ e

theorem sr2lnkrx_pb_mono {f g : ℕ → ℕ} (h : Sr2lnkrxPB g) (hfg : ∀ N, f N ≤ g N) :
    Sr2lnkrxPB f := by
  obtain ⟨A, e, h⟩ := h
  exact ⟨A, e, fun N => (hfg N).trans (h N)⟩

theorem sr2lnkrx_pb_const (c : ℕ) : Sr2lnkrxPB fun _ => c := ⟨c, 0, fun N => by simp⟩

theorem sr2lnkrx_pb_id : Sr2lnkrxPB fun N => N + 1 := ⟨1, 1, fun N => by simp⟩

theorem sr2lnkrx_pb_log : Sr2lnkrxPB fun N => Nat.log2 N + 1 :=
  sr2lnkrx_pb_mono sr2lnkrx_pb_id fun N => by have := Nat.log2_le_self N; omega

theorem sr2lnkrx_pb_add {f g : ℕ → ℕ} (hf : Sr2lnkrxPB f) (hg : Sr2lnkrxPB g) :
    Sr2lnkrxPB fun N => f N + g N := by
  obtain ⟨A, e, hf⟩ := hf
  obtain ⟨B, d, hg⟩ := hg
  refine ⟨A + B, e + d, fun N => ?_⟩
  have h1 : (N + 1) ^ e ≤ (N + 1) ^ (e + d) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (N + 1) ^ d ≤ (N + 1) ^ (e + d) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hf N; have := hg N
  have := Nat.mul_le_mul_left A h1; have := Nat.mul_le_mul_left B h2
  show f N + g N ≤ _
  rw [add_mul]; omega

theorem sr2lnkrx_pb_mul {f g : ℕ → ℕ} (hf : Sr2lnkrxPB f) (hg : Sr2lnkrxPB g) :
    Sr2lnkrxPB fun N => f N * g N := by
  obtain ⟨A, e, hf⟩ := hf
  obtain ⟨B, d, hg⟩ := hg
  refine ⟨A * B, e + d, fun N => ?_⟩
  calc f N * g N ≤ (A * (N + 1) ^ e) * (B * (N + 1) ^ d) := Nat.mul_le_mul (hf N) (hg N)
    _ = A * B * (N + 1) ^ (e + d) := by rw [pow_add]; ring

theorem sr2lnkrx_pb_pow {f : ℕ → ℕ} (hf : Sr2lnkrxPB f) (k : ℕ) :
    Sr2lnkrxPB fun N => f N ^ k := by
  induction k with
  | zero => simpa using sr2lnkrx_pb_const 1
  | succ k ih => simpa [pow_succ] using sr2lnkrx_pb_mul ih hf

theorem sr2lnkrx_pb_exp (a : ℕ) : Sr2lnkrxPB fun N => 2 ^ (a * (Nat.log2 N + 1)) :=
  ⟨2 ^ a, a, fun N => sr2lvkdn_two_pow_log a N⟩

/-- The machine word is polynomial. -/
theorem sr2lnkrx_veng_pb (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) :
    Sr2lnkrxPB (sr2lnkrxVeng L nc η) := by
  set nb := L.nb
  set Bc := sr2lnkrxBc L η
  set wm := sr2lnkrxWm L nc
  set a := nb * ((nb + 1) * Bc) * wm
  have hB : Sr2lnkrxPB fun N => sr2lnkrxB Bc N := by
    unfold sr2lnkrxB
    exact sr2lnkrx_pb_mul (sr2lnkrx_pb_const Bc) sr2lnkrx_pb_log
  have hE : ∀ N, sr2lnkroE nb (sr2lnkrxB Bc N) wm = a * (Nat.log2 N + 1) := fun N => by
    unfold sr2lnkroE sr2lnkrxB; ring
  have hQ : Sr2lnkrxPB fun N => sr2lnkroQ nb (sr2lnkrxB Bc N) + 1 := by
    unfold sr2lnkroQ
    exact sr2lnkrx_pb_add (sr2lnkrx_pb_mul (sr2lnkrx_pb_const _)
      (sr2lnkrx_pb_pow (sr2lnkrx_pb_add hB (sr2lnkrx_pb_const 1)) 2)) (sr2lnkrx_pb_const 1)
  have h2 : Sr2lnkrxPB fun N => 2 ^ (sr2lnkroE nb (sr2lnkrxB Bc N) wm + 2) := by
    refine sr2lnkrx_pb_mono (sr2lnkrx_pb_mul (sr2lnkrx_pb_exp a) (sr2lnkrx_pb_const 4))
      fun N => le_of_eq ?_
    rw [hE, pow_add]; norm_num
  have hEp : Sr2lnkrxPB fun N => sr2lnkroE nb (sr2lnkrxB Bc N) wm := by
    refine sr2lnkrx_pb_mono (sr2lnkrx_pb_mul (sr2lnkrx_pb_const a) sr2lnkrx_pb_log)
      fun N => le_of_eq (hE N)
  have hall := sr2lnkrx_pb_add (sr2lnkrx_pb_add (sr2lnkrx_pb_add (sr2lnkrx_pb_add
    (sr2lnkrx_pb_const (sr2lnkrbRad L nc + (sr2lnkhCap η + 2) ^ 3)) (sr2lnkrx_pb_mul hQ h2)) hEp)
    (sr2lnkrx_pb_const (nb + 4 + sr2lnkK L)))
    (sr2lnkrx_pb_mul (sr2lnkrx_pb_mul (sr2lnkrx_pb_const ((nb + 1) ^ 2))
      (sr2lnkrx_pb_add hB (sr2lnkrx_pb_const 1))) (sr2lnkrx_pb_const (wm + 1)))
  refine sr2lnkrx_pb_mono hall fun N => le_of_eq ?_
  unfold sr2lnkrxVeng sr2lnkroW sr2lnkroWt
  ring

/-- A need that only reads its first parameter, with polynomial fields, is polynomial. -/
theorem sr2lnkrx_polyNeedN {need : List ℕ → Need} {f : ℕ → Need}
    (he : ∀ ps, need ps = f (ps.getD 0 0)) (hw : Sr2lnkrxPB fun N => (f N).word)
    (hc : Sr2lnkrxPB fun N => (f N).cells) (hd : Sr2lnkrxPB fun N => (f N).depth) :
    PolyNeedN need := by
  obtain ⟨A, e, h⟩ := sr2lnkrx_pb_add (sr2lnkrx_pb_add hw hc) hd
  refine sr2lvkdn_polyNeedN A e fun ps => ?_
  have hX := sr2lvkdn_getD_le_prod ps 0
  have hp : (ps.getD 0 0 + 1) ^ e ≤ (ps.map (· + 1)).prod ^ e := Nat.pow_le_pow_left hX e
  have h1 := h (ps.getD 0 0)
  simp only at h1
  have h2 := Nat.mul_le_mul_left A hp
  rw [he]
  refine ⟨by omega, by omega, by omega⟩

theorem sr2lnkrx_pb_of_poly {need : List ℕ → Need} (h : PolyNeedN need) :
    (Sr2lnkrxPB fun N => (need [N]).word) ∧ (Sr2lnkrxPB fun N => (need [N]).cells) ∧
      (Sr2lnkrxPB fun N => (need [N]).depth) := by
  obtain ⟨s, k, h⟩ := h
  have e : ∀ N, polyBound s k [N] = 2 ^ s * (N + 1) ^ k := fun N => by simp [polyBound]
  exact ⟨⟨2 ^ s, k, fun N => (e N) ▸ (h [N]).1⟩, ⟨2 ^ s, k, fun N => (e N) ▸ (h [N]).2.1⟩,
    ⟨2 ^ s, k, fun N => (e N) ▸ (h [N]).2.2⟩⟩

/-- The word bound of a list of forms with `≤ nb` coefficients is polynomial in `U`. -/
theorem sr2lnkrx_wl_le (ss : List Sr2lvkdrLS) (nb : ℕ) (hlen : ∀ s ∈ ss, s.c.length ≤ nb)
    {U : ℕ} (hU : 1 ≤ U) :
    sr2lnkrqWl ss U ≤ (ss.map fun s => 4 * (sr2lvkdrAbs s.as + 1) * (s.pa + s.qa + s.Dd + 1)).sum *
      U ^ (nb + 1) := by
  unfold sr2lnkrqWl
  rw [← List.sum_map_mul_right]
  refine List.sum_le_sum fun s hs => ?_
  unfold Sr2lvkdrLS.W
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hU (by have := hlen s hs; omega))

/-- **The need of the nested param procedure is polynomial.** -/
theorem sr2lnkrx_need_poly {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) {η : ℚ} (hη : 0 ≤ η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
    (hX : Sr2lnkrbXOk L.nb nX ssX) (KL : ℕ) {needL : List ℕ → Need} (hpl : PolyNeedN needL) :
    PolyNeedN (sr2lnkrqNeed (sr2lnkrmNp L.nb nX) L.nb (sr2lnkrbSs L nc η ssX) KL needL
      (sr2lnkrxVeng L nc η)) := by
  have hs := sr2lnkrb_shape hk hL nc hη hX
  obtain ⟨pw, pc, pd⟩ := sr2lnkrx_pb_of_poly hpl
  set ss := sr2lnkrbSs L nc η ssX
  set Cw := (ss.map fun s => 4 * (sr2lvkdrAbs s.as + 1) * (s.pa + s.qa + s.Dd + 1)).sum
  have hU : Sr2lnkrxPB fun N => sr2lvkdqU KL N := by
    refine sr2lnkrx_pb_mono (sr2lnkrx_pb_pow (sr2lnkrx_pb_mul (sr2lnkrx_pb_const 2)
      sr2lnkrx_pb_id) (KL + 1)) fun N => ?_
    unfold sr2lvkdqU
    exact Nat.pow_le_pow_left (by omega) _
  have hWl : Sr2lnkrxPB fun N => sr2lnkrqWl ss (sr2lvkdqU KL N) :=
    sr2lnkrx_pb_mono (sr2lnkrx_pb_mul (sr2lnkrx_pb_const Cw) (sr2lnkrx_pb_pow hU (L.nb + 1)))
      fun N => sr2lnkrx_wl_le ss L.nb hs.len (Nat.one_le_pow _ _ (by omega))
  refine sr2lnkrx_polyNeedN (f := fun N => sr2lnkrqNeed (sr2lnkrmNp L.nb nX) L.nb ss KL needL
    (sr2lnkrxVeng L nc η) [N]) (fun ps => rfl) ?_ ?_ ?_
  · exact sr2lnkrx_pb_add (sr2lnkrx_pb_add (sr2lnkrx_pb_add (sr2lnkrx_pb_add pw hWl)
      (sr2lnkrx_veng_pb L nc η)) (sr2lnkrx_pb_mul (sr2lnkrx_pb_const 2)
        (sr2lnkrx_pb_mono (f := fun N => N) sr2lnkrx_pb_id fun N => by omega)))
      (sr2lnkrx_pb_const 2)
  · exact sr2lnkrx_pb_add (sr2lnkrx_pb_const _) pc
  · exact sr2lnkrx_pb_add pd (sr2lnkrx_pb_const 1)

/-! ## 4. The `par` contract -/

/-- **The param procedure of the nested kind meets the `par` contract.** -/
theorem sr2lnkrx_par_meets {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) {η : ℚ} (hη : 0 ≤ η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
    (hX : Sr2lnkrbXOk L.nb nX ssX) {m : ℕ} (har : Sr2Arity S m)
    {P : Program} {p iLam iLog iDiv iPow CL KL : ℕ} {needL : List ℕ → Need}
    (hp : P[p]? = some (sr2lnkrqBody (sr2lnkrmNp L.nb nX) (sr2lnkrbSs L nc η ssX)
      (sr2lnkrbL L nc η) m iLam iLog iDiv iPow))
    (hlog : P[iLog]? = some srLog2Body) (hdiv : P[iDiv]? = some srDivNatBody)
    (hpow : P[iPow]? = some paPow2Body)
    (hlam : ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (OUT : ℕ) (μ : ℕ → ℤ),
      es.length = m → S.dom (es.map (srExchRate N)) → (needL [N]).Ok lim OUT dp →
      Meets lim P iLam dp ([(N : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
        (CL * (Nat.log2 N + es.sum + 2) ^ KL)
        (fun _ μ' => sr2lvkdqLamPost L N KL OUT es μ' ∧ ∀ a < OUT, μ' a = μ a))
    (lim : Limits) (dp N : ℕ) (es : List ℕ) (μ : ℕ → ℤ) (PB : ℕ)
    (hdom : S.dom (es.map (srExchRate N)))
    (hneed : (sr2lnkrqNeed (sr2lnkrmNp L.nb nX) L.nb (sr2lnkrbSs L nc η ssX) KL needL
      (sr2lnkrxVeng L nc η) [N]).Ok lim PB dp) :
    Meets lim P p dp ([(N : ℤ), (PB : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (sr2lnkrqT L (sr2lnkrmNp L.nb nX) (sr2lnkrbSs L nc η ssX) (sr2lnkrbL L nc η) m CL KL N es)
      (fun _ μ' => Seg μ' PB (sr2lnkrqPar L (sr2lnkrmNp L.nb nX) (sr2lnkrbSs L nc η ssX)
        (sr2lnkrbL L nc η) N es) ∧ ∀ a < PB, μ' a = μ a) :=
  sr2lnkrq_par_meets S L (sr2lnkrb_shape hk hL nc hη hX)
    (sr2lnkrm_offs L.nb nX _ _ _ _ _ _) har hp hlog hdiv hpow hlam
    (fun N es Wd hd hW => sr2lnkrx_ok hk hL nc hη hX N es Wd hd hW) lim dp N es μ PB hdom hneed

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
# Stage 1: Rectangular `EY_MASK`-Filtered Degree & Demand Histograms (`ModSrNodeStepHist`)

1. **Request Degree Histogram (`srReqDegHist`)**:
   - `srReqDegHist inst eyMask v i d`: count of `j : Fin numJ` with `eyMask i j = true` and
     `inst.T i j - d ∈ inst.L v j`.
   - `srReqDegHist_sum_eq_reducedSolCountMasked`: exact sum identity
     `∑ v, ∑ i, ∑ d ∈ inst.E v i, srReqDegHist inst eyMask v i d = reducedSolCountMasked inst eyMask le_rfl`.
2. **Unconditional Rectangular `IncProdRate` (`srRectHistIncRate_done`)**:
   - Single `IncProdRate` program serving both `[.dense rExp iExp jExp 1]` (for `srDemHist`)
     and `[.dense rExp jExp iExp 1]` (for `srReqDegHist`), with `incMixPrice = matrixCurve rExp iExp jExp`.
3. **Exact Cyclic-Convolution `IncProdInst`s**:
   - `srRectDemHistInst` + `srRectDemHistInst_eq_demHist`: recovers `srDemHist inst eyMask w v j δ`.
   - `srRectReqDegInst` + `srRectReqDegInst_eq_reqDeg`: recovers `srReqDegHist inst eyMask w v i d`.
4. **Denominator-Clearing Block Size & Rate Bound (`srRectHist_incProd_rate`)**:
   - Proves both rectangular histogram `incProdTask` calls satisfy
     `T_hist ≤ C * N ^ (matrixCurve rExp iExp jExp + w_ord + ε) ≤ C * N ^ (state.F - rate + ε)`
     under `srCheckListSetup`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Request Degree Histogram (`srReqDegHist`) & Exact Sum Identity -/

/-- Exact `EY_MASK`-filtered request degree: number of right names `j : Fin numJ` such that
`eyMask i j = true` and `inst.T i j - d ∈ inst.L v j`. -/
def srReqDegHist {numR numI numJ w : ℕ}
    (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool)
    (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)) : ℕ :=
  (Finset.univ.filter fun j : Fin numJ =>
    eyMask i j = true ∧ inst.T i j - d ∈ inst.L v j).card

lemma srReqDegHist_le_numJ {numR numI numJ w : ℕ}
    (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool)
    (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)) :
    srReqDegHist inst eyMask v i d ≤ numJ := by
  unfold srReqDegHist
  exact le_trans (Finset.card_filter_le _ _) (by simp)

/-- Exact sum of request degrees over all requests `(v, i, d ∈ E(v, i))` equals
`reducedSolCountMasked inst eyMask le_rfl = (srListSolsMasked inst eyMask).card`. -/
theorem srReqDegHist_sum_eq_reducedSolCountMasked {numR numI numJ w : ℕ}
    (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool) :
    (∑ v : Fin numR, ∑ i : Fin numI, ∑ d ∈ inst.E v i, srReqDegHist inst eyMask v i d) =
      reducedSolCountMasked inst eyMask le_rfl := by
  have hred_eq : reducedSolCountMasked inst eyMask le_rfl = (srListSolsMasked inst eyMask).card := by
    unfold reducedSolCountMasked srListSolsMasked srListSols
    congr 1; ext s
    have hrm : ∀ z : ZMod (2 ^ w), reduceMod le_rfl z = z := fun z => by
      unfold reduceMod; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrm]
    tauto
  rw [hred_eq]
  have h1 : ∀ (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)),
      d ∈ inst.E v i →
      srReqDegHist inst eyMask v i d =
        ((srListSolsMasked inst eyMask).filter fun s => s.v = v ∧ s.i = i ∧ s.d = d).card := by
    intro v i d hd
    unfold srReqDegHist
    refine Finset.card_bij (fun j _ => ⟨v, i, d, j, inst.T i j - d⟩) ?_ ?_ ?_
    · intro j hj
      rcases (Finset.mem_filter.mp hj).2 with ⟨hm, hl⟩
      refine Finset.mem_filter.mpr ⟨(mem_srListSolsMasked _ _ _).mpr ⟨hm, hd, hl, add_sub_cancel _ _⟩,
        rfl, rfl, rfl⟩
    · intro j₁ _ j₂ _ heq
      exact congrArg SrSol.j heq
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsol, hv, hi, hd'⟩
      rcases (mem_srListSolsMasked _ _ _).mp hsol with ⟨hm, _, hl, hsum⟩
      have hsl : s.l = inst.T i s.j - d := by rw [← hi, ← hd', ← hsum]; abel
      refine ⟨s.j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi ▸ hm, hv ▸ hsl ▸ hl⟩, ?_⟩
      cases s; dsimp only at hv hi hd' hsl
      subst hv; subst hi; subst hd'; subst hsl; rfl
  have h2 : ∑ v : Fin numR, ∑ i : Fin numI, ∑ d ∈ inst.E v i, srReqDegHist inst eyMask v i d =
      ∑ v : Fin numR, ∑ i : Fin numI, ∑ d : ZMod (2 ^ w),
        ((srListSolsMasked inst eyMask).filter fun s => s.v = v ∧ s.i = i ∧ s.d = d).card := by
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ (inst.E v i))]
    · exact Finset.sum_congr rfl fun d hd => h1 v i d hd
    · intro d _ hnot
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsol, hv, hi, hd'⟩
      have hdE := ((mem_srListSolsMasked _ _ _).mp hsol).2.1
      rw [hv, hi, hd'] at hdE; exact hnot hdE
  rw [h2]
  have h3 := Finset.card_eq_sum_card_fiberwise
    (s := srListSolsMasked inst eyMask)
    (t := (Finset.univ : Finset (Fin numR × Fin numI × ZMod (2 ^ w))))
    (f := fun s => (s.v, s.i, s.d)) (fun _ _ => Finset.mem_univ _)
  rw [h3]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_
  congr 1; ext s; simp [Prod.ext_iff]

/-! ## 2. Unconditional Rectangular `IncProdRate` -/

/-- Unconditional `IncProdRate` serving both `(rExp, iExp, jExp)` and `(rExp, jExp, iExp)`
rectangular dense polynomial matrix multiplications at block size `M`. -/
theorem srRectHistIncRate_done (rExp iExp jExp : ℚ) (M : ℕ)
    (hr : 0 < rExp) (hi : 0 < iExp) (hj : 0 < jExp) :
    IncProdRate [([IncFactor.dense rExp iExp jExp 1], M),
                 ([IncFactor.dense rExp jExp iExp 1], M)] := by
  refine modIncProd_rate_of_parts (ipPlan_exists_done zhou_realization_done)
    ipNative_exists_done ipTime_rate_done _ ?_
  intro s hs f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp only [List.mem_singleton] at hf; subst hf; exact ⟨hr, hi, hj⟩
  · simp only [List.mem_singleton] at hf; subst hf; exact ⟨hr, hj, hi⟩

lemma srRectangular_swap_ij (r i j : ℚ) : srRectangular r j i = srRectangular r i j := by
  have heq : ∀ l1 w1 c1 l2 w2 c2 : ℚ, l1 = l2 → w1 = w2 → c1 = c2 →
      l1 + c1 + srDense l1 w1 c1 = l2 + c2 + srDense l2 w2 c2 := by
    rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  unfold srRectangular; dsimp only
  split_ifs <;> dsimp only at * <;> first | (exfalso; linarith) | (apply heq <;> linarith)


lemma srRectHist_price_eq (rExp iExp jExp : ℚ) :
    incMixPrice [IncFactor.dense rExp iExp jExp 1] = matrixCurve (rExp : ℝ) (iExp : ℝ) (jExp : ℝ) ∧
    incMixPrice [IncFactor.dense rExp jExp iExp 1] = matrixCurve (rExp : ℝ) (iExp : ℝ) (jExp : ℝ) := by
  have h1 := srRectangular_eq_matrixCurve rExp iExp jExp
  have h2 := srRectangular_eq_matrixCurve rExp jExp iExp
  rw [srRectangular_swap_ij] at h2
  exact ⟨h1.2.trans h1.1, h2.2.trans h1.1⟩

/-! ## 3. Exact Rectangular `IncProdInst` for `srDemHist` and `srReqDegHist` -/

/-- Exact `IncProdInst` (`L = 2^w`, `Φ = [1]`) for the rectangular demand histogram
`srDemHist inst eyMask w v j δ`. -/
def srRectDemHistInst {numR numI numJ w : ℕ} (rExp iExp jExp : ℚ) (M t : ℕ)
    (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool)
    (Bd PHI X_OUT Y_OUT Z_OUT : ℕ) : IncProdInst :=
  let d := incMixDims [IncFactor.dense rExp iExp jExp 1] M
  let nBC := d.BC ^ t; let nAB := d.AB ^ t; let nAC := d.AC ^ t
  let Q := 2 ^ w
  { d := d, us := incMixUs [IncFactor.dense rExp iExp jExp 1] M, t := t, L := Q, Bd := Bd
    f := PHI, a := X_OUT, b := Y_OUT, c := Z_OUT, Φ := [1]
    X := (List.range (nAB * nAC * Q)).map fun idx =>
      let e := idx % Q; let r := idx / Q
      let v := r % nAC; let i := r / nAC
      if h : v < numR ∧ i < numI then
        (((inst.E ⟨v, h.1⟩ ⟨i, h.2⟩).filter fun d => (-d).val = e).card : ℤ)
      else 0
    Y := (List.range (nBC * nAB * Q)).map fun idx =>
      let e := idx % Q; let r := idx / Q
      let i := r % nAB; let j := r / nAB
      if h : i < numI ∧ j < numJ then
        if eyMask ⟨i, h.1⟩ ⟨j, h.2⟩ = true ∧ (inst.T ⟨i, h.1⟩ ⟨j, h.2⟩).val = e then 1 else 0
      else 0 }

/-- Exact `IncProdInst` (`L = 2^w`, `Φ = [1]`) for the rectangular request degree histogram
`srReqDegHist inst eyMask v i d`. -/
def srRectReqDegInst {numR numI numJ w : ℕ} (rExp iExp jExp : ℚ) (M t : ℕ)
    (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool)
    (Bd PHI X_OUT Y_OUT Z_OUT : ℕ) : IncProdInst :=
  let d := incMixDims [IncFactor.dense rExp jExp iExp 1] M
  let nBC := d.BC ^ t; let nAB := d.AB ^ t; let nAC := d.AC ^ t
  let Q := 2 ^ w
  { d := d, us := incMixUs [IncFactor.dense rExp jExp iExp 1] M, t := t, L := Q, Bd := Bd
    f := PHI, a := X_OUT, b := Y_OUT, c := Z_OUT, Φ := [1]
    X := (List.range (nAB * nAC * Q)).map fun idx =>
      let e := idx % Q; let r := idx / Q
      let v := r % nAC; let j := r / nAC
      if h : v < numR ∧ j < numJ then
        if (-(e : ZMod (2 ^ w))) ∈ inst.L ⟨v, h.1⟩ ⟨j, h.2⟩ then 1 else 0
      else 0
    Y := (List.range (nBC * nAB * Q)).map fun idx =>
      let e := idx % Q; let r := idx / Q
      let j := r % nAB; let i := r / nAB
      if h : i < numI ∧ j < numJ then
        if eyMask ⟨i, h.1⟩ ⟨j, h.2⟩ = true ∧ (inst.T ⟨i, h.1⟩ ⟨j, h.2⟩).val = e then 1 else 0
      else 0 }

lemma srRectDemHistInst_split {numR numI numJ w : ℕ} (rExp iExp jExp : ℚ) (M t : ℕ)
    (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool)
    (Bd PHI X_OUT Y_OUT Z_OUT : ℕ) :
    let x := srRectDemHistInst rExp iExp jExp M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT
    IncPhiSplit x.us x.d x.Φ := by
  dsimp only [srRectDemHistInst, IncPhiSplit, incMixDims, incMixUs, IncFactor.dims1, IncFactor.mult,
    incDimsMul, incDimsPow]
  refine ⟨by simp, by simp, by simp, fun _ _ _ _ => 1, fun acu hacu abu habu cu hcu => ?_⟩
  have h1 : acu = 0 := by simp at hacu; omega
  have h2 : abu = 0 := by simp at habu; omega
  have h3 : cu = 0 := by simp at hcu; omega
  subst h1 h2 h3; simp

lemma srRectReqDegInst_split {numR numI numJ w : ℕ} (rExp iExp jExp : ℚ) (M t : ℕ)
    (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool)
    (Bd PHI X_OUT Y_OUT Z_OUT : ℕ) :
    let x := srRectReqDegInst rExp iExp jExp M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT
    IncPhiSplit x.us x.d x.Φ := by
  dsimp only [srRectReqDegInst, IncPhiSplit, incMixDims, incMixUs, IncFactor.dims1, IncFactor.mult,
    incDimsMul, incDimsPow]
  refine ⟨by simp, by simp, by simp, fun _ _ _ _ => 1, fun acu hacu abu habu cu hcu => ?_⟩
  have h1 : acu = 0 := by simp at hacu; omega
  have h2 : abu = 0 := by simp at habu; omega
  have h3 : cu = 0 := by simp at hcu; omega
  subst h1 h2 h3; simp

/-- **Exact Rectangular Demand-Histogram Recovery (`srRectDemHistInst_eq_demHist`)**:
folding degree-`δ` and degree-`(δ + Q)` outputs of `incProdList (srRectDemHistInst ...)` at `(j, v)`
equals `(srDemHist inst eyMask w v j δ : ℤ)`. -/
theorem srRectDemHistInst_eq_demHist {numR numI numJ w : ℕ} (rExp iExp jExp : ℚ) (M t : ℕ)
    (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool)
    (Bd PHI X_OUT Y_OUT Z_OUT : ℕ)
    (hR : numR ≤ (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t)
    (hI : numI ≤ (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t)
    (hJ : numJ ≤ (incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ t)
    (v : Fin numR) (j : Fin numJ) (δ : ZMod (2 ^ w)) :
    let x := srRectDemHistInst rExp iExp jExp M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT
    let Q := 2 ^ w
    let base := (j.val * x.nAC + v.val) * (2 * Q - 1)
    base + δ.val < x.lenZ ∧
    (incProdList x).getD (base + δ.val) 0 +
      (if δ.val + Q < 2 * Q - 1 then (incProdList x).getD (base + δ.val + Q) 0 else 0) =
      (srDemHist inst eyMask w v j δ : ℤ) := by
  dsimp only
  set x := srRectDemHistInst rExp iExp jExp M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT
  let Q := 2 ^ w
  have hQ_pos : 0 < Q := Nat.two_pow_pos w
  have hU1 : x.d.ACU = 1 ∧ x.d.ABU = 1 ∧ x.d.CU = 1 := by
    simp [x, srRectDemHistInst, incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow]
  have hnU1 : x.nACU = 1 ∧ x.nABU = 1 ∧ x.nCU = 1 := by
    simp [IncProdInst.nACU, IncProdInst.nABU, IncProdInst.nCU, hU1.1, hU1.2.1, hU1.2.2]
  have hv_lt : v.val < x.nAC := lt_of_lt_of_le v.isLt hR
  have hj_lt : j.val < x.nBC := lt_of_lt_of_le j.isLt hJ
  have hlenZ : x.lenZ = x.nBC * x.nAC * (2 * Q - 1) := by
    simp [IncProdInst.lenZ, hnU1.1, hnU1.2.2, show x.L = Q from rfl]
  have h2Q_pos : 0 < 2 * Q - 1 := by omega
  have hδ_lt : δ.val < Q := ZMod.val_lt δ
  have hjv_lt : j.val * x.nAC + v.val < x.nBC * x.nAC := by
    have := Nat.mul_le_mul_right x.nAC hj_lt; rw [Nat.succ_mul] at this; omega
  have hidx_lt : ∀ k < 2 * Q - 1, (j.val * x.nAC + v.val) * (2 * Q - 1) + k < x.lenZ := fun k hk => by
    rw [hlenZ]
    have := Nat.mul_le_mul_right (2 * Q - 1) hjv_lt; rw [Nat.succ_mul] at this; omega
  refine ⟨by simpa [Q] using hidx_lt δ.val (by omega), ?_⟩
  have hcoeff : ∀ k (hk : k < 2 * Q - 1),
      (incProdList x).getD ((j.val * x.nAC + v.val) * (2 * Q - 1) + k) 0 =
        ∑ i : Fin numI,
          if eyMask i j = true then
            (((inst.E v i).filter fun d => (-d).val + (inst.T i j).val = k).card : ℤ)
          else 0 := by
    intro k hk
    have hlt := hidx_lt k hk
    have hmodL : ((j.val * x.nAC + v.val) * (2 * Q - 1) + k) % (2 * Q - 1) = k := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    have hdivL : ((j.val * x.nAC + v.val) * (2 * Q - 1) + k) / (2 * Q - 1) = j.val * x.nAC + v.val := by
      rw [mul_comm, Nat.mul_add_div h2Q_pos, Nat.div_eq_of_lt hk, add_zero]
    have hmodAC : (j.val * x.nAC + v.val) % x.nAC = v.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv_lt]
    have hdivAC : (j.val * x.nAC + v.val) / x.nAC = j.val := by
      rw [mul_comm, Nat.mul_add_div (by omega : 0 < x.nAC), Nat.div_eq_of_lt hv_lt, add_zero]
    have hget : (incProdList x).getD ((j.val * x.nAC + v.val) * (2 * Q - 1) + k) 0 =
        incProdCoeff x j.val v.val 0 0 k := by
      simp only [incProdList, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
        Option.map_some, Option.getD_some, show x.L = Q from rfl, hmodL, hdivL,
        hnU1.1, hnU1.2.2, Nat.mod_one, Nat.div_one, hmodAC, hdivAC]
    rw [hget]; unfold incProdCoeff
    have hphi : incPhi x 0 0 0 = 1 := by
      unfold incPhi; refine Finset.prod_eq_one fun _ _ => ?_; simp [x, srRectDemHistInst, incDigit]
    simp only [hnU1.1, hnU1.2.1, show x.L = Q from rfl, Finset.range_one, Finset.sum_singleton,
      mul_one, add_zero, hphi, one_mul]
    have hX_get : ∀ ab < x.nAB, ∀ e < Q,
        x.X.getD ((ab * x.nAC + v.val) * Q + e) 0 =
          if h : ab < numI then (((inst.E v ⟨ab, h⟩).filter fun d => (-d).val = e).card : ℤ) else 0 := by
      intro ab hab e he
      have hidx : (ab * x.nAC + v.val) * Q + e < x.nAB * x.nAC * Q := by
        have h1 : ab * x.nAC + v.val < x.nAB * x.nAC := by
          have := Nat.mul_le_mul_right x.nAC hab; rw [Nat.succ_mul] at this; omega
        have := Nat.mul_le_mul_right Q h1; rw [Nat.succ_mul] at this; omega
      have h1 : ((ab * x.nAC + v.val) * Q + e) % Q = e := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he]
      have h2 : ((ab * x.nAC + v.val) * Q + e) / Q = ab * x.nAC + v.val := by
        rw [mul_comm, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt he, add_zero]
      have h3 : (ab * x.nAC + v.val) % x.nAC = v.val := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv_lt]
      have h4 : (ab * x.nAC + v.val) / x.nAC = ab := by
        rw [mul_comm, Nat.mul_add_div (by omega : 0 < x.nAC), Nat.div_eq_of_lt hv_lt, add_zero]
      have hidx' : (ab * (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t + v.val) * 2 ^ w + e <
          (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t * (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t * 2 ^ w := hidx
      simp only [x, srRectDemHistInst, IncProdInst.nAC, Q, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hidx', Option.map_some, Option.getD_some]
      have h1' : ((ab * (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t + v.val) * 2 ^ w + e) % 2 ^ w = e := h1
      have h2' : ((ab * (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t + v.val) * 2 ^ w + e) / 2 ^ w =
          ab * (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t + v.val := h2
      have h3' : (ab * (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t + v.val) %
          (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t = v.val := h3
      have h4' : (ab * (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t + v.val) /
          (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t = ab := h4
      simp only [h1', h2', h3', h4']
      by_cases habn : ab < numI <;> simp [v.isLt, habn]
    have hY_get : ∀ ab < x.nAB, ∀ e < Q,
        x.Y.getD ((j.val * x.nAB + ab) * Q + e) 0 =
          if h : ab < numI then
            if eyMask ⟨ab, h⟩ j = true ∧ (inst.T ⟨ab, h⟩ j).val = e then 1 else 0
          else 0 := by
      intro ab hab e he
      have hidx : (j.val * x.nAB + ab) * Q + e < x.nBC * x.nAB * Q := by
        have h1 : j.val * x.nAB + ab < x.nBC * x.nAB := by
          have := Nat.mul_le_mul_right x.nAB hj_lt; rw [Nat.succ_mul] at this; omega
        have := Nat.mul_le_mul_right Q h1; rw [Nat.succ_mul] at this; omega
      have h1 : ((j.val * x.nAB + ab) * Q + e) % Q = e := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he]
      have h2 : ((j.val * x.nAB + ab) * Q + e) / Q = j.val * x.nAB + ab := by
        rw [mul_comm, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt he, add_zero]
      have h3 : (j.val * x.nAB + ab) % x.nAB = ab := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hab]
      have h4 : (j.val * x.nAB + ab) / x.nAB = j.val := by
        rw [mul_comm, Nat.mul_add_div (by omega : 0 < x.nAB), Nat.div_eq_of_lt hab, add_zero]
      have hidx' : (j.val * (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t + ab) * 2 ^ w + e <
          (incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ t * (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t * 2 ^ w := hidx
      simp only [x, srRectDemHistInst, IncProdInst.nAB, Q, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hidx', Option.map_some, Option.getD_some]
      have h1' : ((j.val * (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t + ab) * 2 ^ w + e) % 2 ^ w = e := h1
      have h2' : ((j.val * (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t + ab) * 2 ^ w + e) / 2 ^ w =
          j.val * (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t + ab := h2
      have h3' : (j.val * (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t + ab) %
          (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t = ab := h3
      have h4' : (j.val * (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t + ab) /
          (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t = j.val := h4
      simp only [h1', h2', h3', h4']
      by_cases habn : ab < numI <;> simp [j.isLt, habn]
    rw [← Finset.sum_subset (Finset.range_mono (show numI ≤ x.nAB from hI))]
    · rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiAB : i.val < x.nAB := lt_of_lt_of_le i.isLt hI
      by_cases hmask : eyMask i j = true
      · simp only [hmask]
        have hTlt : (inst.T i j).val < Q := ZMod.val_lt _
        by_cases hleT : (inst.T i j).val ≤ k
        · by_cases hsub : k - (inst.T i j).val < Q
          · rw [Finset.sum_eq_single (k - (inst.T i j).val)]
            · have hp_le : k - (inst.T i j).val ≤ k := Nat.sub_le _ _
              have hkp_eq : k - (k - (inst.T i j).val) = (inst.T i j).val := Nat.sub_sub_self hleT
              simp only [hp_le, hkp_eq, hTlt, and_self, ↓reduceIte]
              rw [hX_get i.val hiAB _ hsub, hY_get i.val hiAB _ hTlt]
              simp only [i.isLt, ↓reduceDIte, hmask, and_self, ↓reduceIte, mul_one]
              congr 2; ext d; simp only [Finset.mem_filter]; constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)
            · intro p hp hne
              have hpQ : p < Q := Finset.mem_range.mp hp
              split_ifs with hcond
              · rw [hY_get i.val hiAB (k - p) hcond.2]
                simp only [i.isLt, ↓reduceDIte, hmask, true_and]
                have : (inst.T i j).val ≠ k - p := by omega
                simp [this]
              · rfl
            · intro hnot; exact absurd (Finset.mem_range.mpr hsub) hnot
          · have hemp : ((inst.E v i).filter fun d => (-d).val + (inst.T i j).val = k) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro d hd; have h1 := (Finset.mem_filter.mp hd).2; have h2 : (-d).val < Q := ZMod.val_lt _; omega
            rw [hemp, Finset.card_empty, Nat.cast_zero]
            refine Finset.sum_eq_zero fun p hp => ?_
            have hpQ : p < Q := Finset.mem_range.mp hp
            split_ifs with hcond
            · rw [hY_get i.val hiAB (k - p) hcond.2]; simp only [i.isLt, ↓reduceDIte, hmask, true_and]
              have : (inst.T i j).val ≠ k - p := by omega
              simp [this]
            · rfl
        · have hemp : ((inst.E v i).filter fun d => (-d).val + (inst.T i j).val = k) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro d hd; have h1 := (Finset.mem_filter.mp hd).2; omega
          rw [hemp, Finset.card_empty, Nat.cast_zero]
          refine Finset.sum_eq_zero fun p _ => ?_
          split_ifs with hcond
          · rw [hY_get i.val hiAB (k - p) hcond.2]; simp only [i.isLt, ↓reduceDIte, hmask, true_and]
            have : (inst.T i j).val ≠ k - p := by omega
            simp [this]
          · rfl
      · simp only [hmask]
        refine Finset.sum_eq_zero fun p _ => ?_
        split_ifs with hcond
        · rw [hY_get i.val hiAB (k - p) hcond.2]; simp [i.isLt, hmask]
        · rfl
    · intro ab hab hnot
      have habAB : ab < x.nAB := Finset.mem_range.mp hab
      have hge : ¬ (ab < numI) := by simpa [Finset.mem_range] using hnot
      refine Finset.sum_eq_zero fun p hp => ?_
      split_ifs with hcond
      · rw [hX_get ab habAB p (Finset.mem_range.mp hp)]; simp [hge]
      · rfl
  rw [hcoeff δ.val (by omega)]
  have hQ_cast : (srDemHist inst eyMask w v j δ : ℤ) =
      ∑ i : Fin numI,
        if eyMask i j = true then
          (((inst.E v i).filter fun d => ((inst.T i j - d).val : ZMod (2 ^ w)) = δ).card : ℤ)
        else 0 := by
    unfold srDemHist; push_cast; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [hQ_cast]
  by_cases hadd : δ.val + 2 ^ w < 2 * 2 ^ w - 1
  · simp only [hadd, ↓reduceIte]
    have hadd' : (j.val * x.nAC + v.val) * (2 * Q - 1) + δ.val + Q =
        (j.val * x.nAC + v.val) * (2 * Q - 1) + (δ.val + Q) := by ring
    rw [hadd', hcoeff (δ.val + Q) hadd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hmask : eyMask i j = true
    · simp only [hmask, ↓reduceIte]; norm_cast
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext d; simp only [Finset.mem_union, Finset.mem_filter, ZMod.natCast_zmod_val]
        constructor
        · rintro (⟨hdE, h1⟩ | ⟨hdE, h2⟩) <;> refine ⟨hdE, ?_⟩
          · rw [sub_eq_neg_add]; exact ZMod.val_injective Q (by rw [ZMod.val_add, h1, Nat.mod_eq_of_lt hδ_lt])
          · rw [sub_eq_neg_add]; exact ZMod.val_injective Q (by rw [ZMod.val_add, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hδ_lt])
        · rintro ⟨hdE, heq⟩
          have hval : (-d + inst.T i j).val = δ.val := by rw [← sub_eq_neg_add]; exact congrArg ZMod.val heq
          rw [ZMod.val_add] at hval; have h1 : (-d).val < Q := ZMod.val_lt _; have h2 : (inst.T i j).val < Q := ZMod.val_lt _
          by_cases hlt : (-d).val + (inst.T i j).val < Q
          · left; exact ⟨hdE, by rwa [Nat.mod_eq_of_lt hlt] at hval⟩
          · right; refine ⟨hdE, ?_⟩
            have hsub : ((-d).val + (inst.T i j).val) % Q = (-d).val + (inst.T i j).val - Q := by
              have : (-d).val + (inst.T i j).val = ((-d).val + (inst.T i j).val - Q) + Q := by omega
              conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hval; omega
      · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    · simp [hmask]
  · simp only [hadd, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hmask : eyMask i j = true
    · simp only [hmask, ↓reduceIte]; congr 2; ext d
      simp only [Finset.mem_filter, ZMod.natCast_zmod_val]
      have h1 : (-d).val < Q := ZMod.val_lt _; have h2 : (inst.T i j).val < Q := ZMod.val_lt _
      constructor
      · rintro ⟨hdE, hsum⟩; refine ⟨hdE, ?_⟩
        rw [sub_eq_neg_add]; exact ZMod.val_injective Q (by rw [ZMod.val_add, hsum, Nat.mod_eq_of_lt hδ_lt])
      · rintro ⟨hdE, heq⟩; refine ⟨hdE, ?_⟩
        have hval : (-d + inst.T i j).val = δ.val := by rw [← sub_eq_neg_add]; exact congrArg ZMod.val heq
        rw [ZMod.val_add] at hval
        by_cases hlt : (-d).val + (inst.T i j).val < Q
        · rwa [Nat.mod_eq_of_lt hlt] at hval
        · have hsub : ((-d).val + (inst.T i j).val) % Q = (-d).val + (inst.T i j).val - Q := by
            have : (-d).val + (inst.T i j).val = ((-d).val + (inst.T i j).val - Q) + Q := by omega
            conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hval; omega
    · simp [hmask]

/-- **Exact Rectangular Request-Degree Recovery (`srRectReqDegInst_eq_reqDeg`)**:
folding degree-`d` and degree-`(d + Q)` outputs of `incProdList (srRectReqDegInst ...)` at `(i, v)`
equals `(srReqDegHist inst eyMask v i d : ℤ)`! -/
theorem srRectReqDegInst_eq_reqDeg {numR numI numJ w : ℕ} (rExp iExp jExp : ℚ) (M t : ℕ)
    (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool)
    (Bd PHI X_OUT Y_OUT Z_OUT : ℕ)
    (hR : numR ≤ (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AC ^ t)
    (hJ : numJ ≤ (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t)
    (hI : numI ≤ (incMixDims [IncFactor.dense rExp jExp iExp 1] M).BC ^ t)
    (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)) :
    let x := srRectReqDegInst rExp iExp jExp M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT
    let Q := 2 ^ w
    let base := (i.val * x.nAC + v.val) * (2 * Q - 1)
    base + d.val < x.lenZ ∧
    (incProdList x).getD (base + d.val) 0 +
      (if d.val + Q < 2 * Q - 1 then (incProdList x).getD (base + d.val + Q) 0 else 0) =
      (srReqDegHist inst eyMask v i d : ℤ) := by
  dsimp only
  set x := srRectReqDegInst rExp iExp jExp M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT
  let Q := 2 ^ w
  have hQ_pos : 0 < Q := Nat.two_pow_pos w
  have hU1 : x.d.ACU = 1 ∧ x.d.ABU = 1 ∧ x.d.CU = 1 := by
    simp [x, srRectReqDegInst, incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow]
  have hnU1 : x.nACU = 1 ∧ x.nABU = 1 ∧ x.nCU = 1 := by
    simp [IncProdInst.nACU, IncProdInst.nABU, IncProdInst.nCU, hU1.1, hU1.2.1, hU1.2.2]
  have hv_lt : v.val < x.nAC := lt_of_lt_of_le v.isLt hR
  have hi_lt : i.val < x.nBC := lt_of_lt_of_le i.isLt hI
  have hlenZ : x.lenZ = x.nBC * x.nAC * (2 * Q - 1) := by
    simp [IncProdInst.lenZ, hnU1.1, hnU1.2.2, show x.L = Q from rfl]
  have h2Q_pos : 0 < 2 * Q - 1 := by omega
  have hd_lt : d.val < Q := ZMod.val_lt d
  have hiv_lt : i.val * x.nAC + v.val < x.nBC * x.nAC := by
    have := Nat.mul_le_mul_right x.nAC hi_lt; rw [Nat.succ_mul] at this; omega
  have hidx_lt : ∀ k < 2 * Q - 1, (i.val * x.nAC + v.val) * (2 * Q - 1) + k < x.lenZ := fun k hk => by
    rw [hlenZ]
    have := Nat.mul_le_mul_right (2 * Q - 1) hiv_lt; rw [Nat.succ_mul] at this; omega
  refine ⟨by simpa [Q] using hidx_lt d.val (by omega), ?_⟩
  have hcoeff : ∀ k (hk : k < 2 * Q - 1),
      (incProdList x).getD ((i.val * x.nAC + v.val) * (2 * Q - 1) + k) 0 =
        ∑ j : Fin numJ,
          if eyMask i j = true ∧ (inst.T i j).val ≤ k ∧ k - (inst.T i j).val < Q ∧
             (-((k - (inst.T i j).val : ℕ) : ZMod (2 ^ w))) ∈ inst.L v j then (1 : ℤ) else 0 := by
    intro k hk
    have hlt := hidx_lt k hk
    have hmodL : ((i.val * x.nAC + v.val) * (2 * Q - 1) + k) % (2 * Q - 1) = k := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    have hdivL : ((i.val * x.nAC + v.val) * (2 * Q - 1) + k) / (2 * Q - 1) = i.val * x.nAC + v.val := by
      rw [mul_comm, Nat.mul_add_div h2Q_pos, Nat.div_eq_of_lt hk, add_zero]
    have hmodAC : (i.val * x.nAC + v.val) % x.nAC = v.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv_lt]
    have hdivAC : (i.val * x.nAC + v.val) / x.nAC = i.val := by
      rw [mul_comm, Nat.mul_add_div (by omega : 0 < x.nAC), Nat.div_eq_of_lt hv_lt, add_zero]
    have hget : (incProdList x).getD ((i.val * x.nAC + v.val) * (2 * Q - 1) + k) 0 =
        incProdCoeff x i.val v.val 0 0 k := by
      simp only [incProdList, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
        Option.map_some, Option.getD_some, show x.L = Q from rfl, hmodL, hdivL,
        hnU1.1, hnU1.2.2, Nat.mod_one, Nat.div_one, hmodAC, hdivAC]
    rw [hget]; unfold incProdCoeff
    have hphi : incPhi x 0 0 0 = 1 := by
      unfold incPhi; refine Finset.prod_eq_one fun _ _ => ?_; simp [x, srRectReqDegInst, incDigit]
    simp only [hnU1.1, hnU1.2.1, show x.L = Q from rfl, Finset.range_one, Finset.sum_singleton,
      mul_one, add_zero, hphi, one_mul]
    have hX_get : ∀ ab < x.nAB, ∀ e < Q,
        x.X.getD ((ab * x.nAC + v.val) * Q + e) 0 =
          if h : ab < numJ then
            if (-(e : ZMod (2 ^ w))) ∈ inst.L v ⟨ab, h⟩ then 1 else 0
          else 0 := by
      intro ab hab e he
      have hidx : (ab * x.nAC + v.val) * Q + e < x.nAB * x.nAC * Q := by
        have h1 : ab * x.nAC + v.val < x.nAB * x.nAC := by
          have := Nat.mul_le_mul_right x.nAC hab; rw [Nat.succ_mul] at this; omega
        have := Nat.mul_le_mul_right Q h1; rw [Nat.succ_mul] at this; omega
      have h1 : ((ab * x.nAC + v.val) * Q + e) % Q = e := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he]
      have h2 : ((ab * x.nAC + v.val) * Q + e) / Q = ab * x.nAC + v.val := by
        rw [mul_comm, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt he, add_zero]
      have h3 : (ab * x.nAC + v.val) % x.nAC = v.val := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv_lt]
      have h4 : (ab * x.nAC + v.val) / x.nAC = ab := by
        rw [mul_comm, Nat.mul_add_div (by omega : 0 < x.nAC), Nat.div_eq_of_lt hv_lt, add_zero]
      have hidx' : (ab * (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AC ^ t + v.val) * 2 ^ w + e <
          (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t * (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AC ^ t * 2 ^ w := hidx
      simp only [x, srRectReqDegInst, IncProdInst.nAC, Q, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hidx', Option.map_some, Option.getD_some]
      have h1' : ((ab * (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AC ^ t + v.val) * 2 ^ w + e) % 2 ^ w = e := h1
      have h2' : ((ab * (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AC ^ t + v.val) * 2 ^ w + e) / 2 ^ w =
          ab * (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AC ^ t + v.val := h2
      have h3' : (ab * (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AC ^ t + v.val) %
          (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AC ^ t = v.val := h3
      have h4' : (ab * (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AC ^ t + v.val) /
          (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AC ^ t = ab := h4
      simp only [h1', h2', h3', h4']
      by_cases habn : ab < numJ <;> simp [v.isLt, habn]
    have hY_get : ∀ ab < x.nAB, ∀ e < Q,
        x.Y.getD ((i.val * x.nAB + ab) * Q + e) 0 =
          if h : ab < numJ then
            if eyMask i ⟨ab, h⟩ = true ∧ (inst.T i ⟨ab, h⟩).val = e then 1 else 0
          else 0 := by
      intro ab hab e he
      have hidx : (i.val * x.nAB + ab) * Q + e < x.nBC * x.nAB * Q := by
        have h1 : i.val * x.nAB + ab < x.nBC * x.nAB := by
          have := Nat.mul_le_mul_right x.nAB hi_lt; rw [Nat.succ_mul] at this; omega
        have := Nat.mul_le_mul_right Q h1; rw [Nat.succ_mul] at this; omega
      have h1 : ((i.val * x.nAB + ab) * Q + e) % Q = e := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he]
      have h2 : ((i.val * x.nAB + ab) * Q + e) / Q = i.val * x.nAB + ab := by
        rw [mul_comm, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt he, add_zero]
      have h3 : (i.val * x.nAB + ab) % x.nAB = ab := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hab]
      have h4 : (i.val * x.nAB + ab) / x.nAB = i.val := by
        rw [mul_comm, Nat.mul_add_div (by omega : 0 < x.nAB), Nat.div_eq_of_lt hab, add_zero]
      have hidx' : (i.val * (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t + ab) * 2 ^ w + e <
          (incMixDims [IncFactor.dense rExp jExp iExp 1] M).BC ^ t * (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t * 2 ^ w := hidx
      simp only [x, srRectReqDegInst, IncProdInst.nAB, Q, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hidx', Option.map_some, Option.getD_some]
      have h1' : ((i.val * (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t + ab) * 2 ^ w + e) % 2 ^ w = e := h1
      have h2' : ((i.val * (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t + ab) * 2 ^ w + e) / 2 ^ w =
          i.val * (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t + ab := h2
      have h3' : (i.val * (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t + ab) %
          (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t = ab := h3
      have h4' : (i.val * (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t + ab) /
          (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t = i.val := h4
      simp only [h1', h2', h3', h4']
      by_cases habn : ab < numJ <;> simp [i.isLt, habn]
    rw [← Finset.sum_subset (Finset.range_mono (show numJ ≤ x.nAB from hJ))]
    · rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hjAB : j.val < x.nAB := lt_of_lt_of_le j.isLt hJ
      by_cases hmask : eyMask i j = true
      · have hTlt : (inst.T i j).val < Q := ZMod.val_lt _
        by_cases hleT : (inst.T i j).val ≤ k
        · by_cases hsub : k - (inst.T i j).val < Q
          · rw [Finset.sum_eq_single (k - (inst.T i j).val)]
            · have hp_le : k - (inst.T i j).val ≤ k := Nat.sub_le _ _
              have hkp_eq : k - (k - (inst.T i j).val) = (inst.T i j).val := Nat.sub_sub_self hleT
              simp only [hp_le, hkp_eq, hTlt, and_self, ↓reduceIte, hmask, hleT, hsub, true_and]
              rw [hX_get j.val hjAB _ hsub, hY_get j.val hjAB _ hTlt]
              simp [j.isLt, hmask]
            · intro p hp hne
              have hpQ : p < Q := Finset.mem_range.mp hp
              split_ifs with hcond
              · rw [hY_get j.val hjAB (k - p) hcond.2]; simp only [j.isLt, ↓reduceDIte, hmask, true_and]
                have : (inst.T i j).val ≠ k - p := by omega
                simp [this]
              · rfl
            · intro hnot; exact absurd (Finset.mem_range.mpr hsub) hnot
          · simp only [hmask, hleT, hsub, false_and, and_false, ↓reduceIte]
            refine Finset.sum_eq_zero fun p hp => ?_
            have hpQ : p < Q := Finset.mem_range.mp hp
            split_ifs with hcond
            · rw [hY_get j.val hjAB (k - p) hcond.2]; simp only [j.isLt, ↓reduceDIte, hmask, true_and]
              have : (inst.T i j).val ≠ k - p := by omega
              simp [this]
            · rfl
        · simp only [hmask, hleT, false_and, and_false, ↓reduceIte]
          refine Finset.sum_eq_zero fun p _ => ?_
          split_ifs with hcond
          · rw [hY_get j.val hjAB (k - p) hcond.2]; simp only [j.isLt, ↓reduceDIte, hmask, true_and]
            have : (inst.T i j).val ≠ k - p := by omega
            simp [this]
          · rfl
      · simp only [hmask]
        refine Finset.sum_eq_zero fun p _ => ?_
        split_ifs with hcond
        · rw [hY_get j.val hjAB (k - p) hcond.2]; simp [j.isLt, hmask]
        · rfl
    · intro ab hab hnot
      have habAB : ab < x.nAB := Finset.mem_range.mp hab
      have hge : ¬ (ab < numJ) := by simpa [Finset.mem_range] using hnot
      refine Finset.sum_eq_zero fun p hp => ?_
      split_ifs with hcond
      · rw [hX_get ab habAB p (Finset.mem_range.mp hp)]; simp [hge]
      · rfl
  rw [hcoeff d.val (by omega)]
  have hcard_sum : (srReqDegHist inst eyMask v i d : ℤ) =
      ∑ j : Fin numJ, if eyMask i j = true ∧ inst.T i j - d ∈ inst.L v j then (1 : ℤ) else 0 := by
    unfold srReqDegHist; rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [hcard_sum]
  by_cases hadd : d.val + 2 ^ w < 2 * 2 ^ w - 1
  · simp only [hadd, ↓reduceIte]
    have hadd' : (i.val * x.nAC + v.val) * (2 * Q - 1) + d.val + Q =
        (i.val * x.nAC + v.val) * (2 * Q - 1) + (d.val + Q) := by ring
    rw [hadd', hcoeff (d.val + Q) hadd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hTlt : (inst.T i j).val < Q := ZMod.val_lt _
    by_cases hmask : eyMask i j = true
    · by_cases hTd : (inst.T i j).val ≤ d.val
      · have hnot2 : ¬ (d.val + Q - (inst.T i j).val < Q) := by omega
        have hsub1 : d.val - (inst.T i j).val < Q := by omega
        have heq_z : (-((d.val - (inst.T i j).val : ℕ) : ZMod (2 ^ w))) = inst.T i j - d := by
          rw [Nat.cast_sub hTd, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; abel
        simp only [hmask, hTd, hsub1, hnot2, heq_z, true_and, false_and, and_false, ↓reduceIte, add_zero]
      · have hle2 : (inst.T i j).val ≤ d.val + Q := by omega
        have hsub2 : d.val + Q - (inst.T i j).val < Q := by omega
        have heq_z : (-((d.val + Q - (inst.T i j).val : ℕ) : ZMod (2 ^ w))) = inst.T i j - d := by
          rw [Nat.cast_sub hle2, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          have hQ0 : ((Q : ℕ) : ZMod (2 ^ w)) = 0 := ZMod.natCast_self (2 ^ w)
          rw [hQ0, add_zero]; abel
        simp only [hmask, hTd, hle2, hsub2, heq_z, true_and, false_and, ↓reduceIte, zero_add]
    · simp [hmask]
  · simp only [hadd, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hTlt : (inst.T i j).val < Q := ZMod.val_lt _
    have hd_max : d.val = Q - 1 := by omega
    have hTd : (inst.T i j).val ≤ d.val := by omega
    have hsub1 : d.val - (inst.T i j).val < Q := by omega
    have heq_z : (-((d.val - (inst.T i j).val : ℕ) : ZMod (2 ^ w))) = inst.T i j - d := by
      rw [Nat.cast_sub hTd, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; abel
    by_cases hmask : eyMask i j = true
    · simp [hmask, hTd, hsub1]
    · simp [hmask]

/-! ## 4. Denominator-Clearing Block Size & Asymptotic Stage-1 Rate Bound -/

/-- Exact denominator-clearing block size `M` for positive rationals `(rExp, iExp, jExp)` so that
`M * rExp`, `M * iExp`, `M * jExp` are all exact positive integers. -/
def srRectBlockM (rExp iExp jExp : ℚ) : ℕ :=
  rExp.den * iExp.den * jExp.den

lemma srRectBlockM_pos (rExp iExp jExp : ℚ) : 1 ≤ srRectBlockM rExp iExp jExp := by
  unfold srRectBlockM
  exact Nat.mul_pos (Nat.mul_pos rExp.pos iExp.pos) jExp.pos





end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# S1a (node ⇐ band): definitions and sub-contracts (`ModSr2StepNodeDefs`)

The node driver of `sr2st_node_of_band` (concise §2 "From requests to buckets", first paragraph):

1. evaluate the spec exponents (`Sr2SpecImpl`): `eB = ⌊log₂N·B⌋`, `ew = ⌊log₂N·w⌋`;
2. the tight order `w' = max(w + 1, ew)` and the adapter shift `s = w' − w ≥ 1` (W8);
3. the **masked read-degree histogram** `H[(v·numI + i)·Q + d] = srReqDegHist inst eyMask v i d`
   (`Sr2NhHistRate`, a cyclic product tiled by squares);
4. **bands** by degree: band zero `deg ≤ Kd0 = 2^{eB − ew}` (≍ `N^{B−w}`), then dyadic bands
   `(hi/2, hi]` with `hi = Kd0·2^k`, until `hi ≥ numJ`. Each band is a sub-instance
   `sr2nbInst inst deg lo hi` (reads filtered by degree), copied and adapted to the tight order
   (`Sr2NbBuildOK`: `sr2maInst … eyMask s`), and solved by the band contract with `Kd = hi`,
   writing its records right after the previous ones;
5. the `÷h` pass `sr2maDownBody` on all records.

Cost: band zero has `nReads·Kd0 ≤ 16 N^{R+A}·2N^{B−w} = O(N^{F−w})`; a dyadic band has
`nReads·hi ≤ 2 Σ deg`; there are `O(log N)` bands since `numJ/Kd0 = O(N^{w}) = O(N)`. So the
total is `O(log N)(1 + I/N^{F−w}) N^{F−d+ε}`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Band sub-instances -/

/-- The band sub-instance: reads `(v, i, e)` with `lo ≤ deg v i e ≤ hi` only (same table, same
donor lists, same `capA`; `capB` doubled, so that the band degree table `Sr2NbHistOK`, which also
counts the spurious degree of the disabled cells of the mask adapter, sums to at most `capB`). -/
def sr2nbInst {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (deg : Fin numR → Fin numI → ZMod (2 ^ w) → ℕ) (lo hi : ℕ) : SrListInst numR numI numJ w where
  T := inst.T
  E := fun v i => (inst.E v i).filter fun e => lo ≤ deg v i e ∧ deg v i e ≤ hi
  L := inst.L
  capA := inst.capA
  capB := 2 * inst.capB
  hcapA := fun v =>
    le_trans (Finset.sum_le_sum fun i _ => Finset.card_filter_le _ _) (inst.hcapA v)
  hcapB := fun v => le_trans (inst.hcapB v) (Nat.le_mul_of_pos_left _ (by norm_num))

/-- Cells of one band CSR at base `B`: table, `E_OFF`, `E_I`, `E_D`, `L_OFF`, `L_VAL`, sized by the
original totals `eTot = eOff numR`, `lTot = lOff (numR·numJ)`. -/
def sr2nbSize (numR numI numJ eTot lTot : ℕ) : ℕ :=
  numI * numJ + (numR + 1) + eTot + eTot + (numR * numJ + 1) + lTot

/-- The band CSR layout at base `B` (fixed offsets). -/
def sr2nbAddr (numR numI numJ eTot : ℕ) (B : ℕ) : List ℕ :=
  [B, B + numI * numJ, B + numI * numJ + (numR + 1), B + numI * numJ + (numR + 1) + eTot,
    B + numI * numJ + (numR + 1) + eTot + eTot,
    B + numI * numJ + (numR + 1) + eTot + eTot + (numR * numJ + 1)]

/-! ## 2. Sub-contract: the band CSR builder (RAM, rate-free) -/

/-- **Band CSR builder.** From a valid CSR of `inst`, the mask cells and the degree array `H`,
write at `B` (layout `sr2nbAddr`) a valid CSR of the adapted band instance
`sr2maInst (sr2nbInst inst (srReqDegHist inst eyMask) lo hi) eyMask s` at order `w + s`:
table `h·T` / `1`, reads with `lo ≤ deg ≤ hi` with `E_D` scaled by `h = 2^s`, donor cells in
`[0, 2^w)` scaled by `h` (junk cells dropped). Only `[B, B + size)` changes.
Args `[numR, numI, numJ, 2^w, 2^s, T_TAB, E_OFF, E_I, E_D, L_OFF, L_VAL, EY_MASK, H, lo, hi, B]`. -/
def Sr2NbBuildOK : Prop :=
  ∃ (P : Program) (i C : ℕ), ∀ (R : Program) (lim : Limits) (dp : ℕ) (numR numI numJ w : ℕ)
    (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool) (μ : ℕ → ℤ)
    (csr : SrListCsr inst μ) (EY_MASK H s lo hi B : ℕ),
    1 ≤ s →
    (∀ (i : Fin numI) (j : Fin numJ),
      μ (EY_MASK + i.val * numJ + j.val) = if eyMask i j then 1 else 0) →
    (∀ (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)),
      μ (H + (v.val * numI + i.val) * 2 ^ w + d.val) = (srReqDegHist inst eyMask v i d : ℤ)) →
    (∀ a, (sr2stIn csr a ∨ (EY_MASK ≤ a ∧ a < EY_MASK + numI * numJ) ∨
      (H ≤ a ∧ a < H + numR * numI * 2 ^ w)) → a < B) →
    B + sr2nbSize numR numI numJ (csr.eOff numR) (csr.lOff (numR * numJ)) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → ((2 ^ (w + s) : ℕ) : ℤ) ≤ lim.word → (hi : ℤ) ≤ lim.word →
    dp < lim.depth →
    Meets lim (P ++ R) i dp
      ([(numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ), ((2 ^ s : ℕ) : ℤ)] ++
        sr2stCsrArgs csr ++ [(EY_MASK : ℤ), (H : ℤ), (lo : ℤ), (hi : ℤ), (B : ℤ)]) μ
      (C * (numI * numJ + numR * numJ + csr.eOff numR + csr.lOff (numR * numJ) + numR + 1))
      (fun _ μ' =>
        ∃ csr' : SrListCsr (sr2maInst (sr2nbInst inst (srReqDegHist inst eyMask) lo hi) eyMask s) μ',
          [csr'.T_TAB, csr'.E_OFF, csr'.E_I, csr'.E_D, csr'.L_OFF, csr'.L_VAL] =
            sr2nbAddr numR numI numJ (csr.eOff numR) B ∧
          csr'.eOff numR ≤ csr.eOff numR ∧ csr'.lOff (numR * numJ) ≤ csr.lOff (numR * numJ) ∧
          (∀ p < csr'.lOff (numR * numJ),
            0 ≤ μ' (csr'.L_VAL + p) ∧ μ' (csr'.L_VAL + p) < 2 ^ (w + s)) ∧
          ∀ a, (a < B ∨ B + sr2nbSize numR numI numJ (csr.eOff numR) (csr.lOff (numR * numJ)) ≤ a) →
            μ' a = μ a)

/-! ## 2b. Sub-contract: the band degree table (RAM, rate-free) -/

/-- **Band degree table.** From a valid CSR of `inst` and the masked histogram `H` (order `2^w`),
write at `HB` (order `2^{w+s}`, cell `HB + (v·numI + i)·2^{w+s} + x`) an upper bound on the degree
`sr2stDeg` of the adapted instance `sr2maInst inst mask s` (which is the degree of every adapted
band instance: bands only filter `E`), with row sums at most `2 capB`. One way: `HB[h d] = H[d]`
(masked degree), `HB[1 − h l] = #{j : l ∈ L v j}` (the disabled cells, table `1`), `0` elsewhere;
the two kinds of positions differ since `s ≥ 1`. Cells `[HB + numR numI 2^{w+s}, + numR 2^w)` are
scratch. Args `[numR, numI, numJ, 2^w, 2^s, T_TAB…L_VAL, H, HB]`. -/
def Sr2NbHistOK : Prop :=
  ∃ (P : Program) (i C : ℕ), ∀ (R : Program) (lim : Limits) (dp : ℕ) (numR numI numJ w : ℕ)
    (inst : SrListInst numR numI numJ w) (mask : Fin numI → Fin numJ → Bool) (μ : ℕ → ℤ)
    (csr : SrListCsr inst μ) (H HB s : ℕ),
    1 ≤ s →
    (∀ (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)),
      μ (H + (v.val * numI + i.val) * 2 ^ w + d.val) = (srReqDegHist inst mask v i d : ℤ)) →
    (∀ a, (sr2stIn csr a ∨ (H ≤ a ∧ a < H + numR * numI * 2 ^ w)) → a < HB) →
    HB + numR * numI * 2 ^ (w + s) + numR * 2 ^ w ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → ((2 ^ (w + s) : ℕ) : ℤ) ≤ lim.word → (numJ : ℤ) ≤ lim.word →
    dp < lim.depth →
    Meets lim (P ++ R) i dp
      ([(numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ), ((2 ^ s : ℕ) : ℤ)] ++
        sr2stCsrArgs csr ++ [(H : ℤ), (HB : ℤ)]) μ
      (C * (numR * numI * 2 ^ (w + s) + numR * 2 ^ w + numR * numJ + csr.lOff (numR * numJ) + 1))
      (fun _ μ' =>
        (∀ (v : Fin numR) (i : Fin numI) (x : ZMod (2 ^ (w + s))),
          (sr2stDeg (sr2maInst inst mask s) v i x : ℤ) ≤
            μ' (HB + (v.val * numI + i.val) * 2 ^ (w + s) + x.val)) ∧
        (∀ (v : Fin numR) (i : Fin numI),
          ∑ x : ZMod (2 ^ (w + s)), μ' (HB + (v.val * numI + i.val) * 2 ^ (w + s) + x.val) ≤
            2 * (inst.capB : ℤ)) ∧
        ∀ a, (a < HB ∨ HB + numR * numI * 2 ^ (w + s) + numR * 2 ^ w ≤ a) → μ' a = μ a)

/-! ## 3. Sub-contract: the masked read-degree histogram (rate) -/

/-- **Histogram rate.** One program per `ε`: on a node call (sizes `Sr2NodePre`), write
`H[(v·numI + i)·Q + d] = srReqDegHist inst eyMask v i d` at the given order `Q = 2^w`, keeping
every cell below `H`; cells from `H + numR·numI·Q` on are scratch. Cost
`C (log N+1)^K N^{F−d+ε}`. Args `[N, numR, numI, numJ, 2^w, T_TAB…L_VAL, EY_MASK, H] ++ es`;
the free pointer is `H + numR·numI·2^w`. -/
def Sr2NhHistRate (S : Sr2NodeSpec) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (N0 : ℕ) (P : Program) (i : ℕ) (steps : ℕ → List ℕ → ℕ) (need : List ℕ → Need) (C : ℝ)
      (K : ℕ),
      1 ≤ N0 ∧ 0 ≤ C ∧ PolyNeedN need ∧
      (∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w : ℕ)
        (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool) (μ : ℕ → ℤ)
        (csr : SrListCsr inst μ) (EY_MASK H : ℕ),
        N0 ≤ N → S.dom (es.map (srExchRate N)) →
        Sr2NodePre N (S.st (es.map (srExchRate N))) (S.w (es.map (srExchRate N)))
          numR numI numJ w inst →
        (∀ (i : Fin numI) (j : Fin numJ),
          μ (EY_MASK + i.val * numJ + j.val) = if eyMask i j then 1 else 0) →
        (∀ a, (sr2stIn csr a ∨ (EY_MASK ≤ a ∧ a < EY_MASK + numI * numJ)) → a < H) →
        (need [N, numR, numI, numJ, 2 ^ w]).Ok lim (H + numR * numI * 2 ^ w) dp →
        Meets lim (P ++ R) i dp
          ([(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++ sr2stCsrArgs csr ++
            [(EY_MASK : ℤ), (H : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
          (steps N es)
          (fun _ μ' =>
            (∀ (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)),
              μ' (H + (v.val * numI + i.val) * 2 ^ w + d.val) =
                (srReqDegHist inst eyMask v i d : ℤ)) ∧
            ∀ a < H, μ' a = μ a)) ∧
      (∀ (N : ℕ) (es : List ℕ), N0 ≤ N → S.dom (es.map (srExchRate N)) →
        (steps N es : ℝ) ≤ sr2stBudget S C K ε N (es.map (srExchRate N)))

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
# S1a: band sub-instances, degrees and output assembly (`ModSr2StepNodeMath`)

* `sr2nb_mem_masked`: masked solutions of a band instance are the masked solutions of `inst`
  whose read degree lies in `[lo, hi]`;
* `sr2nb_mem_up`: solutions of the adapted band instance are the scaled images of those;
* `sr2nb_deg_le`: every read of the adapted band instance (with `deg = srReqDegHist`) has
  degree at most `hi` (the band contract's hypothesis);
* `sr2nb_append`: appending the output of the band `[a+1, b]` to a cover of `[0, a]` gives a
  duplicate-free cover of `[0, b]`; `sr2nb_full`: at `hi ≥ numJ` the band `[0, hi]` is everything.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {numR numI numJ w : ℕ}

theorem sr2nb_mem_masked (inst : SrListInst numR numI numJ w)
    (deg : Fin numR → Fin numI → ZMod (2 ^ w) → ℕ) (lo hi : ℕ)
    (mask : Fin numI → Fin numJ → Bool) (t : SrSol numR numI numJ w) :
    t ∈ srListSolsMasked (sr2nbInst inst deg lo hi) mask ↔
      t ∈ srListSolsMasked inst mask ∧ lo ≤ deg t.v t.i t.d ∧ deg t.v t.i t.d ≤ hi := by
  simp only [mem_srListSolsMasked, sr2nbInst, Finset.mem_filter]
  tauto

theorem sr2nb_mem_up {s : ℕ} (hs : 1 ≤ s) (inst : SrListInst numR numI numJ w)
    (deg : Fin numR → Fin numI → ZMod (2 ^ w) → ℕ) (lo hi : ℕ)
    (mask : Fin numI → Fin numJ → Bool) (u : SrSol numR numI numJ (w + s)) :
    u ∈ srListSols (sr2maInst (sr2nbInst inst deg lo hi) mask s) ↔
      ∃ t ∈ srListSolsMasked inst mask, lo ≤ deg t.v t.i t.d ∧ deg t.v t.i t.d ≤ hi ∧
        sr2maSolUp s t = u := by
  rw [sr2ma_mem_iff hs]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨h1, h2, h3⟩ := (sr2nb_mem_masked inst deg lo hi mask t).mp ht
    exact ⟨t, h1, h2, h3, rfl⟩
  · rintro ⟨t, h1, h2, h3, rfl⟩
    exact ⟨t, (sr2nb_mem_masked inst deg lo hi mask t).mpr ⟨h1, h2, h3⟩, rfl⟩

/-- The degree of a read of the adapted instance is at most the masked degree of its preimage. -/
theorem sr2nb_adapt_deg_le {s : ℕ} (hs : 1 ≤ s) (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)) :
    sr2stDeg (sr2maInst inst mask s) v i (sr2maUp s d) ≤ srReqDegHist inst mask v i d := by
  unfold sr2stDeg srReqDegHist
  refine Finset.card_le_card fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  obtain ⟨l, hl, hle⟩ := (sr2ma_mem_L inst mask s v j _).mp hj
  have hsum : sr2maUp s d + sr2maUp s l = (sr2maInst inst mask s).T i j := by
    rw [hle]; abel
  have hT : (sr2maInst inst mask s).T i j =
      if mask i j then sr2maUp s (inst.T i j) else 1 := rfl
  by_cases hm : mask i j = true
  · rw [hT, if_pos hm, sr2maUp_add_eq_iff] at hsum
    refine ⟨hm, ?_⟩
    have : inst.T i j - d = l := by rw [← hsum]; abel
    rw [this]; exact hl
  · rw [hT, if_neg hm] at hsum
    exact absurd hsum (sr2maUp_add_ne_one hs _ _)

/-- **Band degree bound**: every read of the adapted band instance has degree `≤ hi`. -/
theorem sr2nb_deg_le {s : ℕ} (hs : 1 ≤ s) (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) (lo hi : ℕ) (v : Fin numR) (i : Fin numI)
    (e : ZMod (2 ^ (w + s)))
    (he : e ∈ (sr2maInst (sr2nbInst inst (srReqDegHist inst mask) lo hi) mask s).E v i) :
    sr2stDeg (sr2maInst (sr2nbInst inst (srReqDegHist inst mask) lo hi) mask s) v i e ≤ hi := by
  obtain ⟨d, hd, rfl⟩ := (sr2ma_mem_E _ mask s v i e).mp he
  have hd' := (Finset.mem_filter.mp hd).2
  refine le_trans (sr2nb_adapt_deg_le hs _ mask v i d) ?_
  have : srReqDegHist (sr2nbInst inst (srReqDegHist inst mask) lo hi) mask v i d =
      srReqDegHist inst mask v i d := rfl
  rw [this]; exact hd'.2

/-- A masked solution's read has degree between `1` and `numJ`. -/
theorem sr2nb_sol_deg (inst : SrListInst numR numI numJ w) (mask : Fin numI → Fin numJ → Bool)
    {t : SrSol numR numI numJ w} (ht : t ∈ srListSolsMasked inst mask) :
    1 ≤ srReqDegHist inst mask t.v t.i t.d ∧ srReqDegHist inst mask t.v t.i t.d ≤ numJ := by
  refine ⟨?_, srReqDegHist_le_numJ inst mask _ _ _⟩
  obtain ⟨hm, -, hl, hsum⟩ := (mem_srListSolsMasked inst mask t).mp ht
  unfold srReqDegHist
  refine Finset.card_pos.mpr ⟨t.j, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hm, ?_⟩
  have : inst.T t.i t.j - t.d = t.l := by rw [← hsum]; abel
  rw [this]; exact hl


/-! ## Counting reads and solutions -/

theorem sr2nb_red_eq (inst : SrListInst numR numI numJ w) (mask : Fin numI → Fin numJ → Bool) :
    reducedSolCountMasked inst mask le_rfl = (srListSolsMasked inst mask).card := by
  unfold reducedSolCountMasked srListSolsMasked srListSols
  congr 1; ext s
  have hrm : ∀ z : ZMod (2 ^ w), reduceMod le_rfl z = z := fun z => by
    unfold reduceMod; simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrm]
  tauto

/-- One CSR row holds exactly the reads of that row. -/
theorem sr2nb_row_len {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (v : Fin numR) :
    csr.eOff (v.val + 1) - csr.eOff v.val = ∑ i : Fin numI, (inst.E v i).card := by
  let S : Finset (Fin numI × ZMod (2 ^ w)) := Finset.univ.filter fun q => q.2 ∈ inst.E v q.1
  have hcardS : S.card = ∑ i : Fin numI, (inst.E v i).card := by
    rw [Finset.card_filter]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter]
    congr 1; ext d; simp
  rw [← hcardS, ← Nat.card_Ico]
  refine Finset.card_bij (fun p _ => (csr.eI p, csr.eD p)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_Ico.mp hp with ⟨hlo, hhi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, csr.he_sound v p hlo hhi⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_Ico.mp hp₁ with ⟨h1, h2⟩
    rcases Finset.mem_Ico.mp hp₂ with ⟨h3, h4⟩
    exact csr.he_nodup v p₁ p₂ h1 h2 h3 h4 (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  · intro q hq
    obtain ⟨p, h1, h2, h3, h4⟩ := csr.he_complete v q.1 q.2 (Finset.mem_filter.mp hq).2
    exact ⟨p, Finset.mem_Ico.mpr ⟨h1, h2⟩, Prod.ext h3 h4⟩

/-- **The number of reads of a CSR** is the total size of the read lists. -/
theorem sr2nb_eOff_eq {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) :
    csr.eOff numR = ∑ v : Fin numR, ∑ i : Fin numI, (inst.E v i).card := by
  have key : ∀ n ≤ numR, csr.eOff n =
      ∑ v ∈ Finset.range n, (csr.eOff (v + 1) - csr.eOff v) := by
    intro n hn
    induction n with
    | zero => simp [csr.heOff_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have := csr.heOff_mono n (by omega)
      omega
  rw [key numR le_rfl, Finset.sum_range]
  exact Finset.sum_congr rfl fun v _ => sr2nb_row_len csr v

/-- Number of reads of `inst` in the band `[lo, hi]`. -/
def sr2nbReads (inst : SrListInst numR numI numJ w) (mask : Fin numI → Fin numJ → Bool)
    (lo hi : ℕ) : ℕ :=
  ∑ v : Fin numR, ∑ i : Fin numI,
    ((inst.E v i).filter fun e => lo ≤ srReqDegHist inst mask v i e ∧
      srReqDegHist inst mask v i e ≤ hi).card

/-- Reads of the adapted band instance: the band reads of `inst`. -/
theorem sr2nb_reads_adapt {s : ℕ} {μ : ℕ → ℤ} (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) (lo hi : ℕ)
    (csr : SrListCsr (sr2maInst (sr2nbInst inst (srReqDegHist inst mask) lo hi) mask s) μ) :
    csr.eOff numR = sr2nbReads inst mask lo hi := by
  rw [sr2nb_eOff_eq csr, sr2nbReads]
  simp [sr2maInst, sr2nbInst]

/-- **Band charge**: `lo · #reads ≤ #solutions` in the band. -/
theorem sr2nb_reads_mul_le (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) (lo hi : ℕ) :
    lo * sr2nbReads inst mask lo hi ≤
      (srListSolsMasked (sr2nbInst inst (srReqDegHist inst mask) lo hi) mask).card := by
  have hsum := srReqDegHist_sum_eq_reducedSolCountMasked
    (sr2nbInst inst (srReqDegHist inst mask) lo hi) mask
  rw [sr2nb_red_eq] at hsum
  rw [← hsum, sr2nbReads, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.card_eq_sum_ones, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have := (Finset.mem_filter.mp he).2.1
  change lo * 1 ≤ srReqDegHist inst mask v i e
  omega

/-- The band reads are among all reads. -/
theorem sr2nb_reads_le {μ : ℕ → ℤ} (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) (lo hi : ℕ) (csr : SrListCsr inst μ) :
    sr2nbReads inst mask lo hi ≤ csr.eOff numR := by
  rw [sr2nb_eOff_eq csr, sr2nbReads]
  exact Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun i _ => Finset.card_filter_le _ _

/-- Membership in "the bands below `a`" (the accumulated output of the band loop). -/
def Sr2nbBelow {s : ℕ} (inst : SrListInst numR numI numJ w) (mask : Fin numI → Fin numJ → Bool)
    (a : ℕ) (Lacc : List (SrSol numR numI numJ (w + s))) : Prop :=
  Lacc.Nodup ∧ ∀ u, u ∈ Lacc ↔ ∃ t ∈ srListSolsMasked inst mask,
    srReqDegHist inst mask t.v t.i t.d < a ∧ sr2maSolUp s t = u

theorem sr2nbBelow_nil {s : ℕ} (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) :
    Sr2nbBelow (s := s) inst mask 0 [] := ⟨List.nodup_nil, fun u => by simp⟩

/-- **Loop step**: append the output of band `[a, b]`. -/
theorem sr2nbBelow_append {s : ℕ} (hs : 1 ≤ s) (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) {a b : ℕ} (hab : a ≤ b + 1)
    {L₁ L₂ : List (SrSol numR numI numJ (w + s))} (h₁ : Sr2nbBelow inst mask a L₁)
    (h₂ : L₂.Nodup)
    (hc₂ : ∀ u, u ∈ L₂ ↔ u ∈ srListSols (sr2maInst (sr2nbInst inst (srReqDegHist inst mask) a b)
      mask s)) :
    Sr2nbBelow inst mask (b + 1) (L₁ ++ L₂) := by
  refine ⟨List.nodup_append.mpr ⟨h₁.1, h₂, ?_⟩, fun u => ?_⟩
  · intro x hx y hy hxy
    subst hxy
    obtain ⟨t, -, ht1, rfl⟩ := (h₁.2 x).mp hx
    obtain ⟨t', -, ht2, -, he⟩ := (sr2nb_mem_up hs inst _ a b mask _).mp ((hc₂ _).mp hy)
    have := sr2maSolUp_injective s he
    subst this
    omega
  · rw [List.mem_append, h₁.2, hc₂, sr2nb_mem_up hs]
    constructor
    · rintro (⟨t, ht, h1, rfl⟩ | ⟨t, ht, -, h2, rfl⟩)
      · exact ⟨t, ht, by omega, rfl⟩
      · exact ⟨t, ht, by omega, rfl⟩
    · rintro ⟨t, ht, h2, rfl⟩
      by_cases hta : srReqDegHist inst mask t.v t.i t.d < a
      · exact Or.inl ⟨t, ht, hta, rfl⟩
      · exact Or.inr ⟨t, ht, by omega, by omega, rfl⟩

/-- At the end (`a > numJ`), the accumulated list, divided by `h`, lists every masked solution
once, and its residues are divisible by `h`. -/
theorem sr2nbBelow_final {s : ℕ} (hs : 1 ≤ s) (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) {a : ℕ} (ha : numJ < a)
    {L : List (SrSol numR numI numJ (w + s))} (h : Sr2nbBelow inst mask a L) :
    (L.map (sr2maSolDown s)).Nodup ∧
      (L.map (sr2maSolDown s)).toFinset = srListSolsMasked inst mask ∧
      (∀ u ∈ L, 2 ^ s ∣ u.d.val ∧ 2 ^ s ∣ u.l.val) := by
  have hcov : ∀ u, u ∈ L ↔ u ∈ srListSols (sr2maInst inst mask s) := by
    intro u
    rw [h.2, sr2ma_mem_iff hs]
    constructor
    · rintro ⟨t, ht, -, rfl⟩; exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, lt_of_le_of_lt (sr2nb_sol_deg inst mask ht).2 ha, rfl⟩
  obtain ⟨h1, h2, -⟩ := sr2ma_list_down hs inst mask h.1 hcov
  refine ⟨h1, ?_, fun u hu => sr2ma_sol_dvd hs ((hcov u).mp hu)⟩
  ext t; rw [List.mem_toFinset]; exact h2 t

/-- The accumulated list has at most `I` entries; more precisely, as many as the masked solutions
below `a`. -/
theorem sr2nbBelow_length {s : ℕ} (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) {a : ℕ} {L : List (SrSol numR numI numJ (w + s))}
    (h : Sr2nbBelow inst mask a L) :
    L.length = ((srListSolsMasked inst mask).filter
      fun t => srReqDegHist inst mask t.v t.i t.d < a).card := by
  rw [← List.toFinset_card_of_nodup h.1]
  have : L.toFinset = ((srListSolsMasked inst mask).filter
      fun t => srReqDegHist inst mask t.v t.i t.d < a).map
        ⟨sr2maSolUp s, sr2maSolUp_injective s⟩ := by
    ext u
    rw [List.mem_toFinset, h.2, Finset.mem_map]
    simp only [Finset.mem_filter, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨t, ht, h1, rfl⟩; exact ⟨t, ⟨ht, h1⟩, rfl⟩
    · rintro ⟨t, ⟨ht, h1⟩, rfl⟩; exact ⟨t, ht, h1, rfl⟩
  rw [this, Finset.card_map]

theorem sr2nbBelow_length_le {s : ℕ} (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) {a : ℕ} {L : List (SrSol numR numI numJ (w + s))}
    (h : Sr2nbBelow inst mask a L) : L.length ≤ (srListSolsMasked inst mask).card := by
  rw [sr2nbBelow_length inst mask h]; exact Finset.card_filter_le _ _

/-- Solutions of the adapted band `[a, b]` count the masked solutions with degree in `[a, b]`. -/
theorem sr2nb_band_card {s : ℕ} (hs : 1 ≤ s) (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) (a b : ℕ) :
    (srListSols (sr2maInst (sr2nbInst inst (srReqDegHist inst mask) a b) mask s)).card =
      (srListSolsMasked (sr2nbInst inst (srReqDegHist inst mask) a b) mask).card :=
  sr2ma_card_eq hs _ mask

/-- The adapted band output fits after the accumulated output: `|below a| + |band [a, b]| ≤ I`. -/
theorem sr2nb_acc_card_le {s : ℕ} (hs : 1 ≤ s) (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) {a b : ℕ} (hab : a ≤ b + 1)
    {L₁ : List (SrSol numR numI numJ (w + s))} (h₁ : Sr2nbBelow inst mask a L₁) :
    L₁.length + (srListSols (sr2maInst (sr2nbInst inst (srReqDegHist inst mask) a b) mask s)).card
      ≤ (srListSolsMasked inst mask).card := by
  obtain ⟨L₂, hnd, hcov⟩ : ∃ L₂ : List (SrSol numR numI numJ (w + s)), L₂.Nodup ∧
      ∀ u, u ∈ L₂ ↔ u ∈ srListSols (sr2maInst (sr2nbInst inst (srReqDegHist inst mask) a b)
        mask s) :=
    ⟨_, Finset.nodup_toList _, fun u => Finset.mem_toList⟩
  have h := sr2nbBelow_append hs inst mask hab h₁ hnd hcov
  have hlen := sr2nbBelow_length_le inst mask h
  have hc : L₂.length = (srListSols (sr2maInst (sr2nbInst inst (srReqDegHist inst mask) a b)
      mask s)).card := by
    rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext u; simp [hcov]
  simp only [List.length_append] at hlen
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
# Shared-rows 2.8532298: the core RAM, (e) copying the tuple headers (`ModSr2LayCoreRamCopy`)

The kind's `wTups` runs at a high address `TUP'` (its inputs lie below it). The tuple headers
hold absolute pointers, so moving the `1 + 16·len` header words down to `TUP` moves the system:
`sr2lcmE_memLoc_move`. The copy procedure is `sr2lcmECopyBody` (args `[SRC, DST, n]`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Moving a tuple system -/

/-- The header block of a tuple system lies inside its region. -/
lemma sr2lcmE_memLoc_len {numR numJ w nP : ℕ} {μ : ℕ → ℤ} {TUP TEND : ℕ}
    {sys : List (Sr2Tup numR numJ w nP)} (h : Sr2TupMemLoc μ TUP TEND sys) :
    TUP + 1 + 16 * sys.length ≤ TEND := by
  by_contra hlt
  rw [not_le] at hlt
  -- the last fixed word: the count (empty system) or the last signature length
  rcases Nat.eq_zero_or_pos sys.length with h0 | hpos
  · rw [h0] at hlt
    have h1 := (h μ fun _ _ _ => rfl).1
    have h2 := (h (Function.update μ TUP (μ TUP + 1)) fun a ha1 ha2 => by
      rw [Function.update_of_ne (by omega)]).1
    rw [Function.update_self] at h2
    omega
  · set a := TUP + 1 + 16 * (sys.length - 1) + 15 with ha
    have hA : TEND ≤ a := by omega
    have get : ∀ μ'' : ℕ → ℤ, Sr2TupMem μ'' TUP sys →
        μ'' a = ((sys[sys.length - 1]'(by omega)).sig.length : ℤ) := by
      intro μ'' hm
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h15, -⟩ :=
        hm.2 (sys.length - 1) (by omega)
      exact h15
    have h1 := get μ (h μ fun _ _ _ => rfl)
    have h2 := get _ (h (Function.update μ a (μ a + 1)) fun b hb1 hb2 => by
      rw [Function.update_of_ne (by omega)])
    rw [Function.update_self] at h2
    omega

/-- Header words agree: the system read at `TUP'` is read at `TUP`. -/
lemma sr2lcmE_mem_move {numR numJ w nP : ℕ} {μ : ℕ → ℤ} {TUP TUP' : ℕ}
    {sys : List (Sr2Tup numR numJ w nP)} (h : Sr2TupMem μ TUP' sys)
    (hcp : ∀ x < 1 + 16 * sys.length, μ (TUP + x) = μ (TUP' + x)) : Sr2TupMem μ TUP sys := by
  refine ⟨by have := hcp 0 (by omega); simp only [Nat.add_zero] at this; rw [this]; exact h.1,
    fun t ht => ?_⟩
  obtain ⟨csr, EP_OFF, EP, LP_OFF, LP, SIG, epOff, lpOff, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, h15, rest⟩ := h.2 t ht
  have e : ∀ k < 16, μ (TUP + 1 + 16 * t + k) = μ (TUP' + 1 + 16 * t + k) := fun k hk => by
    have := hcp (1 + 16 * t + k) (by omega)
    rw [show TUP + 1 + 16 * t + k = TUP + (1 + 16 * t + k) by omega,
      show TUP' + 1 + 16 * t + k = TUP' + (1 + 16 * t + k) by omega]
    exact this
  refine ⟨csr, EP_OFF, EP, LP_OFF, LP, SIG, epOff, lpOff, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, rest⟩
  · rw [← h0]; simpa using e 0 (by omega)
  · rw [← h1, e 1 (by omega)]
  · rw [← h2, e 2 (by omega)]
  · rw [← h3, e 3 (by omega)]
  · rw [← h4, e 4 (by omega)]
  · rw [← h5, e 5 (by omega)]
  · rw [← h6, e 6 (by omega)]
  · rw [← h7, e 7 (by omega)]
  · rw [← h8, e 8 (by omega)]
  · rw [← h9, e 9 (by omega)]
  · rw [← h10, e 10 (by omega)]
  · rw [← h11, e 11 (by omega)]
  · rw [← h12, e 12 (by omega)]
  · rw [← h13, e 13 (by omega)]
  · rw [← h14, e 14 (by omega)]
  · rw [← h15, e 15 (by omega)]

/-- **Moving a stored system.** `μf` agrees with `μ'` on `[TUP', TEND)` and holds at `TUP` a copy of
the `1 + 16·len` header words at `TUP'`, below `TUP'`. -/
theorem sr2lcmE_memLoc_move {numR numJ w nP : ℕ} {μ' μf : ℕ → ℤ} {TUP TUP' TEND : ℕ}
    {sys : List (Sr2Tup numR numJ w nP)} (h : Sr2TupMemLoc μ' TUP' TEND sys)
    (hle : TUP + 1 + 16 * sys.length ≤ TUP')
    (hagree : ∀ a, TUP' ≤ a → a < TEND → μf a = μ' a)
    (hcp : ∀ x < 1 + 16 * sys.length, μf (TUP + x) = μ' (TUP' + x)) :
    Sr2TupMemLoc μf TUP TEND sys := by
  have hlen := sr2lcmE_memLoc_len h
  intro μ'' h''
  have hm : Sr2TupMem μ'' TUP' sys := h μ'' fun a ha1 ha2 => by
    rw [h'' a (by omega) ha2, hagree a ha1 ha2]
  refine sr2lcmE_mem_move hm fun x hx => ?_
  rw [h'' _ (by omega) (by omega), hcp x hx, ← hagree _ (by omega) (by omega),
    h'' _ (by omega) (by omega)]

/-! ## 2. The copy procedure -/

/-- `copy(SRC, DST, n)`: `μ (DST + x) := μ (SRC + x)` for `x < n`. Local `3` is `x`. -/
def sr2lcmECopyBody : Stmt :=
  .set 3 (k 0) ;;
  .while (v 3 <' v 2) (.store (v 1 +' v 3) (.load (v 0 +' v 3)) ;; .set 3 (v 3 +' k 1))

/-- Memory after copying `i` words. -/
def sr2lcmECopied (μ : ℕ → ℤ) (SRC DST i : ℕ) : ℕ → ℤ := fun a =>
  if DST ≤ a ∧ a < DST + i then μ (SRC + (a - DST)) else μ a

theorem sr2lcmECopy_meets {lim : Limits} {P : Program} {p dp : ℕ} (hP : P[p]? = some sr2lcmECopyBody)
    {μ : ℕ → ℤ} {SRC DST n : ℕ} (hdis : DST + n ≤ SRC) (hsp : SRC + n ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p dp [(SRC : ℤ), (DST : ℤ), (n : ℤ)] μ (16 * n + 6)
      (fun _ μ' => (∀ x < n, μ' (DST + x) = μ (SRC + x)) ∧
        ∀ a, (a < DST ∨ DST + n ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hP ?_
  unfold sr2lcmECopyBody
  refine Ends.setThen ?_ (by simp [Expr.Safe]; omega) (by simp [Expr.cost])
  refine Ends.whileConst (fun i σ => σ.loc 0 = SRC ∧ σ.loc 1 = DST ∧ σ.loc 2 = n ∧
      σ.loc 3 = (i : ℤ) ∧ σ.mem = sr2lcmECopied μ SRC DST i) n 12 ?_ ?_ ?_ ?_
  · refine ⟨rfl, rfl, rfl, by simp [Expr.val], ?_⟩
    funext a; simp [sr2lcmECopied]
  · rintro i ⟨loc, mem⟩ hi ⟨h0, h1, h2, h3, hm⟩
    simp only at h0 h1 h2 h3 hm
    subst hm
    refine ⟨⟨trivial, trivial⟩, by simp [Cond.Holds, Expr.val, h2, h3, hi], ?_⟩
    have ea : (v 1 +' v 3).val ⟨loc, sr2lcmECopied μ SRC DST i⟩ = ((DST + i : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, h1, h3]
    have eb : (v 0 +' v 3).val ⟨loc, sr2lcmECopied μ SRC DST i⟩ = ((SRC + i : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, h0, h3]
    refine Ends.storeThen ?_ ?_ (by simp [Expr.cost])
    · rw [ea, Int.toNat_natCast]
      refine Ends.setLast ⟨by simp [h0], by simp [h1], by simp [h2], ?_, ?_⟩ ?_ (by simp [Expr.cost])
      · simp only [Function.update_self, Expr.val, Op.eval, h3]; push_cast; ring
      · funext a
        have el : (Expr.load (v 0 +' v 3)).val ⟨loc, sr2lcmECopied μ SRC DST i⟩ = μ (SRC + i) := by
          show sr2lcmECopied μ SRC DST i ((v 0 +' v 3).val ⟨loc, sr2lcmECopied μ SRC DST i⟩).toNat = _
          rw [eb, Int.toNat_natCast]
          simp only [sr2lcmECopied]; rw [if_neg (by omega)]
        rw [el]
        simp only [sr2lcmECopied, Function.update_apply]
        by_cases ha : a = DST + i
        · subst ha; simp
        · rw [if_neg ha]
          by_cases hb : DST ≤ a ∧ a < DST + i
          · rw [if_pos hb, if_pos ⟨hb.1, by omega⟩]
          · rw [if_neg hb, if_neg (by omega)]
      · refine ⟨trivial, by simp [Expr.Safe]; omega, ?_⟩
        simp [Expr.val, Op.eval, h3]; rw [abs_le]; constructor <;> omega
    · refine ⟨⟨trivial, trivial, ?_⟩, ⟨⟨trivial, trivial, ?_⟩, ?_⟩, ?_⟩
      · show |(v 1 +' v 3).val _| ≤ _
        rw [ea, abs_le]; constructor <;> omega
      · show |(v 0 +' v 3).val _| ≤ _
        rw [eb, abs_le]; constructor <;> omega
      · rw [eb]; simp only [Limits.Addr]; constructor <;> omega
      · rw [ea]; simp only [Limits.Addr]; constructor <;> omega
  · rintro ⟨loc, mem⟩ ⟨h0, h1, h2, h3, hm⟩
    simp only at h0 h1 h2 h3 hm
    refine ⟨⟨trivial, trivial⟩, by simp [Cond.Holds, Expr.val, h2, h3], ?_, ?_⟩
    · intro x hx
      simp only [hm, sr2lcmECopied]; rw [if_pos ⟨by omega, by omega⟩]
      congr 1; omega
    · intro a ha
      simp only [hm, sr2lcmECopied]; rw [if_neg (by omega)]
  · simp [Cond.cost, Expr.cost]; omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(d) nested kind RAM: the omitted crossing of inside pairs (`ModSr2LayNestedKindRamCo`)

Prefix `sr2lnkrco`. Pure math, for the RAM computation of `O = sr2lnkprO Y t k β`.

* **`sr2lnkrco_O_in`**: for an inside pair `k = (false, λ, κ)` at a real block `(s, g, c)`,
  `O = |Tf(PO λ) ∖ Tf(PO κ)|` with `PO x = Γ.nktPO t x s g c`
  (`= 1` on dense groups, else `Γ.om g (Γ.af t x s g c 1)`). So `O` is a constant table of
  `(g, af λ 1, af κ 1)` (`sr2lnkrcoOin`, `sr2lnkrco_O_in_tab`).
-/

set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Finset

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) (t : ℕ)

/-- **Omitted crossing of an inside pair.** -/
theorem sr2lnkrco_O_in {s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g)
    (l κ : ℕ) :
    sr2lnkprO Y t (false, l, κ) (s, g, c) =
      (sr2lnkbrTf (m := Γ.oT g) (Γ.nktPO t l s g c) \
        sr2lnkbrTf (m := Γ.oT g) (Γ.nktPO t κ s g c)).card := by
  unfold sr2lnkprO
  simp only [sr2lnktQ, Bool.false_eq_true, ↓reduceIte]
  rw [sr2lnkbr_part_sdiff, sr2lnkbr_part_tgtO Γ _ hs hg hc, sr2lnkbr_part_tgtO Γ _ hs hg hc]
  have hinj : Function.Injective fun i : Fin (Γ.oT g + Γ.oS g) => Γ.nktPos s g c 1 i.val :=
    (sr2lnkbr_pos_inj Γ s g c 1).comp Fin.val_injective
  rw [← image_sdiff _ _ hinj, card_image_of_injective _ hinj]

/-- The inside omitted-crossing table of group `g` at the `ch` fields `a, b` of the two tags. -/
def sr2lnkrcoOin (g a b : ℕ) : ℕ :=
  (sr2lnkbrTf (m := Γ.oT g) (if Γ.dense g then 1 else Γ.om g a) \
    sr2lnkbrTf (m := Γ.oT g) (if Γ.dense g then 1 else Γ.om g b)).card

theorem sr2lnkrco_O_in_tab {s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g)
    (l κ : ℕ) :
    sr2lnkprO Y t (false, l, κ) (s, g, c) =
      sr2lnkrcoOin (Γ := Γ) g (Γ.af t l s g c 1) (Γ.af t κ s g c 1) := by
  rw [sr2lnkrco_O_in Y t hs hg hc]
  rfl

/-- `O ≤ oT g` at every real block, for every pair. -/
theorem sr2lnkrco_O_le {s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g)
    (k : Bool × ℕ × ℕ) : sr2lnkprO Y t k (s, g, c) ≤ Γ.oT g := by
  unfold sr2lnkprO
  rw [sr2lnkbr_part_sdiff, sr2lnkbr_part_tgtO Γ (sr2lnkprFp0 Γ) hs hg hc]
  refine (card_le_card sdiff_subset).trans (card_image_le.trans ?_)
  rw [sr2lnkbr_tf_card (by omega)]

end

end APSPResearch.Modular.SharedRows

end
end

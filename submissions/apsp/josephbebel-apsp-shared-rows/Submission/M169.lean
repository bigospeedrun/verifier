module

public import Submission.M10
public import Submission.M11
public import Submission.M117
public import Submission.M127
public import Submission.M128
public import Submission.M130
public import Submission.M131
public import Submission.M139
public import Submission.M142
public import Submission.M144
public import Submission.M145
public import Submission.M147
public import Submission.M152
public import Submission.M160
public import Submission.M167
public import Submission.M171
public import Submission.M172
public meta import Submission.M3
public import Submission.M35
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
# W16(a) affine kind RAM, wFrame item (f): the tables BIN / ROW / MID / PCL (`ModSr2LayAffineKindRamFrHd`)

Prefix `sr2lakrfh`. Generic in `(ent, t, loc, D, π)`, `F := sr2lakfFrame ent t loc D π`.

* `sr2lakrfh_enc_meets`: the table procedure `sr2lkrft` on a point-indexed prefix table and a
  digit table in the FrYf layout (`DIG[(v·n₂ + a)·(t·G) + c]`, `c = s·G + g`).
* `sr2lakrfh_bin_meets`, `sr2lakrfh_row_meets`, `sr2lakrfh_mid_meets`: `BIN[v·nP + a] =
  F.bin (v, a)`, `ROW[v·nP + a] = F.row (v, a)`, `MID[v·numJ + j] = F.mid v j`, with radices the
  rows `3` (A), `5` (C), `4` (B) of `GD` (`sr2lakrfh_gd_meets`).
* `sr2lakrfh_pcl_meets`: the FrX fill `PCL[i] = i`, i.e. `PCL[v·nP + a] = F.cls (v, a)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

theorem sr2lakrfh_pt {n1 n2 : ℕ} (v : Fin n1) (a : Fin n2) :
    (v.val * n2 + a.val) / n2 = v.val ∧ (v.val * n2 + a.val) % n2 = a.val ∧
      v.val * n2 + a.val < n1 * n2 := by
  have ha := a.isLt
  refine ⟨?_, ?_, sr2lkrfw_idx v a⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

/-- The point of a flat index. -/
def sr2lakrfhPt (n1 n2 i : ℕ) (h : i < n1 * n2) : Fin n1 × Fin n2 :=
  (⟨i / n2, by
      have : 0 < n2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at h; omega
      rw [Nat.div_lt_iff_lt_mul this]; exact h⟩,
   ⟨i % n2, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at h; omega)⟩)

theorem sr2lakrfh_pt_eq {n1 n2 : ℕ} (v : Fin n1) (a : Fin n2) :
    sr2lakrfhPt n1 n2 (v.val * n2 + a.val) (sr2lakrfh_pt v a).2.2 = (v, a) := by
  obtain ⟨e1, e2, -⟩ := sr2lakrfh_pt v a
  unfold sr2lakrfhPt
  ext <;> simp [e1, e2]

theorem sr2lakrfh_pt_idx {n1 n2 i : ℕ} (h : i < n1 * n2) :
    (sr2lakrfhPt n1 n2 i h).1.val * n2 + (sr2lakrfhPt n1 n2 i h).2.val = i := by
  unfold sr2lakrfhPt
  simp only
  rw [Nat.mul_comm]; exact Nat.div_add_mod i n2

set_option maxHeartbeats 4000000 in
/-- **A point-indexed code table** by `sr2lkrft`. -/
theorem sr2lakrfh_enc_meets {lim : Limits} {P : Program} {p iH d : ℕ}
    (hp : P[p]? = some (sr2lkrftBody iH)) (hH : P[iH]? = some sr2lkrfhBody)
    {μ : ℕ → ℤ} {bs : List ℕ} {n1 n2 t PRE DIG RAD TAB : ℕ}
    {pref : Fin n1 → Fin n2 → ℕ} {digf : Fin n1 → Fin n2 → ℕ → ℕ → ℕ}
    (hpos : ∀ g < bs.length, 0 < bs.getD g 1)
    (hrad : ∀ g < bs.length, μ (RAD + g) = ((bs.getD g 1 : ℕ) : ℤ))
    (hpre : ∀ (v : Fin n1) (a : Fin n2), μ (PRE + v.val * n2 + a.val) = (pref v a : ℤ))
    (hdig : ∀ (v : Fin n1) (a : Fin n2), ∀ c < t * bs.length,
      μ (DIG + (v.val * n2 + a.val) * (t * bs.length) + c) =
        (digf v a (c / bs.length) (c % bs.length) : ℤ))
    (hsp1 : DIG + n1 * n2 * (t * bs.length) ≤ lim.space) (hsp2 : RAD + bs.length ≤ lim.space)
    (hsp3 : PRE + n1 * n2 ≤ lim.space) (hsp4 : TAB + n1 * n2 ≤ lim.space)
    (ht : t ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hV : ∀ (v : Fin n1) (a : Fin n2), (sr2lnkfEnc bs t (pref v a) (digf v a) : ℤ) ≤ lim.word)
    (hd1 : DIG + n1 * n2 * (t * bs.length) ≤ TAB ∨ TAB + n1 * n2 ≤ DIG)
    (hd2 : RAD + bs.length ≤ TAB ∨ TAB + n1 * n2 ≤ RAD)
    (hd3 : PRE + n1 * n2 ≤ TAB ∨ TAB + n1 * n2 ≤ PRE) :
    Meets lim P p d [((n1 * n2 : ℕ) : ℤ), (PRE : ℤ), (DIG : ℤ), (t : ℤ), (bs.length : ℤ),
        (RAD : ℤ), (TAB : ℤ)] μ (sr2lkrftT (n1 * n2) t bs.length)
      (fun _ μ' => (∀ (v : Fin n1) (a : Fin n2),
          μ' (TAB + v.val * n2 + a.val) = (sr2lnkfEnc bs t (pref v a) (digf v a) : ℤ)) ∧
        ∀ a, (a < TAB ∨ TAB + n1 * n2 ≤ a) → μ' a = μ a) := by
  let pre' : ℕ → ℕ := fun i =>
    if h : i < n1 * n2 then pref (sr2lakrfhPt n1 n2 i h).1 (sr2lakrfhPt n1 n2 i h).2 else 0
  let dig' : ℕ → ℕ → ℕ → ℕ := fun i =>
    if h : i < n1 * n2 then digf (sr2lakrfhPt n1 n2 i h).1 (sr2lakrfhPt n1 n2 i h).2
    else fun _ _ => 0
  have H := sr2lkrft_meets (lim := lim) (P := P) (p := p) (iH := iH) (d := d) hp hH (μ := μ)
    (bs := bs) (n := n1 * n2) (t := t) (PRE := PRE) (DIG := DIG) (RAD := RAD) (TAB := TAB)
    (pre := pre') (dig := dig') hpos hrad
    (fun i hi => by
      have e := hpre (sr2lakrfhPt n1 n2 i hi).1 (sr2lakrfhPt n1 n2 i hi).2
      rw [Nat.add_assoc, sr2lakrfh_pt_idx hi] at e
      rw [e]; simp only [pre', dif_pos hi])
    (fun i hi s hs g hg => by
      have hc : s * bs.length + g < t * bs.length := by
        have := Nat.mul_le_mul_right bs.length (show s + 1 ≤ t by omega)
        rw [Nat.add_mul, one_mul] at this; omega
      have e := hdig (sr2lakrfhPt n1 n2 i hi).1 (sr2lakrfhPt n1 n2 i hi).2 _ hc
      rw [sr2lakrfh_pt_idx hi, sr2lakrfh_divmod hg |>.1, sr2lakrfh_divmod hg |>.2] at e
      rw [Nat.add_assoc, e]; simp only [dig', dif_pos hi])
    hsp1 hsp2 hsp3 hsp4 ht hsw hd
    (fun i hi => by
      have := hV (sr2lakrfhPt n1 n2 i hi).1 (sr2lakrfhPt n1 n2 i hi).2
      simp only [pre', dig', dif_pos hi]; exact this)
    hd1 hd2 hd3
  refine H.mono le_rfl fun _ μ' h => ⟨fun v a => ?_, h.2⟩
  obtain ⟨-, -, hlt⟩ := sr2lakrfh_pt v a
  rw [Nat.add_assoc, h.1 _ hlt]
  simp only [pre', dig', dif_pos hlt, sr2lakrfh_pt_eq]

section Frame

variable {lim : Limits} {P : Program} {p iH d : ℕ} {μ : ℕ → ℤ} {ent : List IncFactor × ℕ} {t : ℕ}
  {loc : Sr2lakLoc} {numR numJ nP : ℕ} {D : Sr2lakPts numR numJ nP} {π : Fin numJ → Fin nP}

set_option maxHeartbeats 4000000 in
/-- **The BIN table**: `BIN[v·nP + a] = F.bin (v, a)` from OUTER, the ACU digits (FrYf layout,
stride `t·G`) and row `3` of `GD` (radix `GDp + 3G`). -/
theorem sr2lakrfh_bin_meets (hp : P[p]? = some (sr2lkrftBody iH)) (hH : P[iH]? = some sr2lkrfhBody)
    {OUTER ACU GDp BIN G : ℕ} (hG : (sr2lnkfUs ent).length = G)
    (hpre : ∀ (v : Fin numR) (a : Fin nP), μ (OUTER + v.val * nP + a.val) = (D.outer (v, a) : ℤ))
    (hdig : ∀ (v : Fin numR) (a : Fin nP), ∀ c < t * G,
      μ (ACU + (v.val * nP + a.val) * (t * G) + c) = (sr2lakfAcu loc D ent (v, a) (c / G) (c % G) : ℤ))
    (hgd : ∀ g < G, μ (GDp + 3 * G + g) = ((sr2lakrfhDimL ent 3).getD g 1 : ℤ))
    (hsp1 : ACU + numR * nP * (t * G) ≤ lim.space) (hsp2 : GDp + 3 * G + G ≤ lim.space)
    (hsp3 : OUTER + numR * nP ≤ lim.space) (hsp4 : BIN + numR * nP ≤ lim.space)
    (ht : t ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hV : ((sr2lakfFrame ent t loc D π).nBin : ℤ) ≤ lim.word)
    (hd1 : ACU + numR * nP * (t * G) ≤ BIN ∨ BIN + numR * nP ≤ ACU)
    (hd2 : GDp + 3 * G + G ≤ BIN ∨ BIN + numR * nP ≤ GDp + 3 * G)
    (hd3 : OUTER + numR * nP ≤ BIN ∨ BIN + numR * nP ≤ OUTER) :
    Meets lim P p d [((numR * nP : ℕ) : ℤ), (OUTER : ℤ), (ACU : ℤ), (t : ℤ), (G : ℤ),
        ((GDp + 3 * G : ℕ) : ℤ), (BIN : ℤ)] μ (sr2lkrftT (numR * nP) t G)
      (fun _ μ' => (∀ (v : Fin numR) (a : Fin nP),
          μ' (BIN + v.val * nP + a.val) = (((sr2lakfFrame ent t loc D π).bin (v, a)).val : ℤ)) ∧
        ∀ a, (a < BIN ∨ BIN + numR * nP ≤ a) → μ' a = μ a) := by
  have hlen : (sr2lnkfA ent).length = G := by rw [sr2lnkf_lenA, hG]
  have H := sr2lakrfh_enc_meets (bs := sr2lnkfA ent) (n1 := numR) (n2 := nP) (t := t)
    (PRE := OUTER) (DIG := ACU) (RAD := GDp + 3 * G) (TAB := BIN)
    (pref := fun v a => D.outer (v, a)) (digf := fun v a s g => sr2lakfAcu loc D ent (v, a) s g)
    hp hH (fun g _ => sr2lakf_A_pos ent g)
    (fun g hg => by rw [← sr2lakrfh_dimL_A]; exact hgd g (by omega)) hpre
    (fun v a c hc => by rw [hlen] at hc ⊢; exact hdig v a c hc)
    (by rw [hlen]; exact hsp1) (by rw [hlen]; exact hsp2) hsp3 hsp4 ht hsw hd
    (fun v a => le_trans (by exact_mod_cast ((sr2lakfFrame ent t loc D π).bin (v, a)).isLt.le) hV)
    (by rw [hlen]; exact hd1) (by rw [hlen]; exact hd2) hd3
  rw [hlen] at H
  exact H.mono le_rfl fun _ μ' h => ⟨fun v a => h.1 v a, h.2⟩

set_option maxHeartbeats 4000000 in
/-- **The ROW table**: `ROW[v·nP + a] = F.row (v, a)` from RPRE, the CU digits and row `5` of
`GD` (radix `GDp + 5G`). -/
theorem sr2lakrfh_row_meets (hp : P[p]? = some (sr2lkrftBody iH)) (hH : P[iH]? = some sr2lkrfhBody)
    {RPRE CUD GDp ROW G : ℕ} (hG : (sr2lnkfUs ent).length = G)
    (hpre : ∀ (v : Fin numR) (a : Fin nP), μ (RPRE + v.val * nP + a.val) = (D.rpre (v, a) : ℤ))
    (hdig : ∀ (v : Fin numR) (a : Fin nP), ∀ c < t * G,
      μ (CUD + (v.val * nP + a.val) * (t * G) + c) = (sr2lakfCu loc D ent (v, a) (c / G) (c % G) : ℤ))
    (hgd : ∀ g < G, μ (GDp + 5 * G + g) = ((sr2lakrfhDimL ent 5).getD g 1 : ℤ))
    (hsp1 : CUD + numR * nP * (t * G) ≤ lim.space) (hsp2 : GDp + 5 * G + G ≤ lim.space)
    (hsp3 : RPRE + numR * nP ≤ lim.space) (hsp4 : ROW + numR * nP ≤ lim.space)
    (ht : t ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hV : ((sr2lakfFrame ent t loc D π).nRow : ℤ) ≤ lim.word)
    (hd1 : CUD + numR * nP * (t * G) ≤ ROW ∨ ROW + numR * nP ≤ CUD)
    (hd2 : GDp + 5 * G + G ≤ ROW ∨ ROW + numR * nP ≤ GDp + 5 * G)
    (hd3 : RPRE + numR * nP ≤ ROW ∨ ROW + numR * nP ≤ RPRE) :
    Meets lim P p d [((numR * nP : ℕ) : ℤ), (RPRE : ℤ), (CUD : ℤ), (t : ℤ), (G : ℤ),
        ((GDp + 5 * G : ℕ) : ℤ), (ROW : ℤ)] μ (sr2lkrftT (numR * nP) t G)
      (fun _ μ' => (∀ (v : Fin numR) (a : Fin nP),
          μ' (ROW + v.val * nP + a.val) = (((sr2lakfFrame ent t loc D π).row (v, a)).val : ℤ)) ∧
        ∀ a, (a < ROW ∨ ROW + numR * nP ≤ a) → μ' a = μ a) := by
  have hlen : (sr2lnkfC ent).length = G := by rw [sr2lnkf_lenC, hG]
  have H := sr2lakrfh_enc_meets (bs := sr2lnkfC ent) (n1 := numR) (n2 := nP) (t := t)
    (PRE := RPRE) (DIG := CUD) (RAD := GDp + 5 * G) (TAB := ROW)
    (pref := fun v a => D.rpre (v, a)) (digf := fun v a s g => sr2lakfCu loc D ent (v, a) s g)
    hp hH (fun g _ => sr2lakf_C_pos ent g)
    (fun g hg => by rw [← sr2lakrfh_dimL_C]; exact hgd g (by omega)) hpre
    (fun v a c hc => by rw [hlen] at hc ⊢; exact hdig v a c hc)
    (by rw [hlen]; exact hsp1) (by rw [hlen]; exact hsp2) hsp3 hsp4 ht hsw hd
    (fun v a => le_trans (by exact_mod_cast ((sr2lakfFrame ent t loc D π).row (v, a)).isLt.le) hV)
    (by rw [hlen]; exact hd1) (by rw [hlen]; exact hd2) hd3
  rw [hlen] at H
  exact H.mono le_rfl fun _ μ' h => ⟨fun v a => h.1 v a, h.2⟩

set_option maxHeartbeats 4000000 in
/-- **The MID table**: `MID[v·numJ + j] = F.mid v j` from MPRE, the ABU digits (FrYf layout,
donor rows) and row `4` of `GD` (radix `GDp + 4G`). -/
theorem sr2lakrfh_mid_meets (hp : P[p]? = some (sr2lkrftBody iH)) (hH : P[iH]? = some sr2lkrfhBody)
    {MPRE ABD GDp MID G : ℕ} (hG : (sr2lnkfUs ent).length = G)
    (hpre : ∀ (v : Fin numR) (j : Fin numJ), μ (MPRE + v.val * numJ + j.val) = (D.mpre v j : ℤ))
    (hdig : ∀ (v : Fin numR) (j : Fin numJ), ∀ c < t * G,
      μ (ABD + (v.val * numJ + j.val) * (t * G) + c) =
        (sr2lakfAbu loc D π ent v j (c / G) (c % G) : ℤ))
    (hgd : ∀ g < G, μ (GDp + 4 * G + g) = ((sr2lakrfhDimL ent 4).getD g 1 : ℤ))
    (hsp1 : ABD + numR * numJ * (t * G) ≤ lim.space) (hsp2 : GDp + 4 * G + G ≤ lim.space)
    (hsp3 : MPRE + numR * numJ ≤ lim.space) (hsp4 : MID + numR * numJ ≤ lim.space)
    (ht : t ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hV : ((sr2lakfFrame ent t loc D π).nMid : ℤ) ≤ lim.word)
    (hd1 : ABD + numR * numJ * (t * G) ≤ MID ∨ MID + numR * numJ ≤ ABD)
    (hd2 : GDp + 4 * G + G ≤ MID ∨ MID + numR * numJ ≤ GDp + 4 * G)
    (hd3 : MPRE + numR * numJ ≤ MID ∨ MID + numR * numJ ≤ MPRE) :
    Meets lim P p d [((numR * numJ : ℕ) : ℤ), (MPRE : ℤ), (ABD : ℤ), (t : ℤ), (G : ℤ),
        ((GDp + 4 * G : ℕ) : ℤ), (MID : ℤ)] μ (sr2lkrftT (numR * numJ) t G)
      (fun _ μ' => (∀ (v : Fin numR) (j : Fin numJ),
          μ' (MID + v.val * numJ + j.val) = (((sr2lakfFrame ent t loc D π).mid v j).val : ℤ)) ∧
        ∀ a, (a < MID ∨ MID + numR * numJ ≤ a) → μ' a = μ a) := by
  have hlen : (sr2lnkfB ent).length = G := by rw [sr2lnkf_lenB, hG]
  have H := sr2lakrfh_enc_meets (bs := sr2lnkfB ent) (n1 := numR) (n2 := numJ) (t := t)
    (PRE := MPRE) (DIG := ABD) (RAD := GDp + 4 * G) (TAB := MID)
    (pref := fun v j => D.mpre v j) (digf := fun v j s g => sr2lakfAbu loc D π ent v j s g)
    hp hH (fun g _ => sr2lakf_B_pos ent g)
    (fun g hg => by rw [← sr2lakrfh_dimL_B]; exact hgd g (by omega)) hpre
    (fun v a c hc => by rw [hlen] at hc ⊢; exact hdig v a c hc)
    (by rw [hlen]; exact hsp1) (by rw [hlen]; exact hsp2) hsp3 hsp4 ht hsw hd
    (fun v j => le_trans (by exact_mod_cast ((sr2lakfFrame ent t loc D π).mid v j).isLt.le) hV)
    (by rw [hlen]; exact hd1) (by rw [hlen]; exact hd2) hd3
  rw [hlen] at H
  exact H.mono le_rfl fun _ μ' h => ⟨fun v j => h.1 v j, h.2⟩

set_option maxHeartbeats 4000000 in
/-- **The PCL table** (FrX with the expression `v 4`): `PCL[v·nP + a] = F.cls (v, a)`. -/
theorem sr2lakrfh_pcl_meets {iE iDiv iPow iLog Dp : ℕ} (hp : P[p]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (Sr2lnkrexE.v 4)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (hD : 6 ≤ Dp) {PCL PB PCX : ℕ}
    (hOP : PCL + numR * nP ≤ PB) (hsp : PB + Dp ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hCTX : (PCX : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [((numR * nP : ℕ) : ℤ), (PCL : ℤ), (PB : ℤ), (PCX : ℤ)] μ
      (sr2lakrfxT (numR * nP) 15)
      (fun _ μ' => (∀ (v : Fin numR) (a : Fin nP),
          μ' (PCL + v.val * nP + a.val) = (((sr2lakfFrame ent t loc D π).cls (v, a)).val : ℤ)) ∧
        ∀ a < PB, (a < PCL ∨ PCL + numR * nP ≤ a) → μ' a = μ a) := by
  have H := sr2lakrfx_meets (lim := lim) (P := P) (p := p) (d := d) (μ := μ) (f := fun i => i) (n := numR * nP) (OUT := PCL) (PB := PB)
    (CTX := PCX) (D := Dp) (tE := 15) hp hE hdiv hpow hlog hOP (by simp [sr2lnkrexDep]; omega) hsp
    hsw hCTX hd (fun i hi ν _ => Sr2lnkrexG.v (by simp [sr2lakrfxEnv])
      (by simp [sr2lakrfxEnv]; omega))
  refine H.mono le_rfl fun _ μ' h => ⟨fun v a => ?_, h.2⟩
  rw [Nat.add_assoc, h.1 _ (sr2lakrfh_pt v a).2.2]
  rfl

end Frame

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
# W16(a) affine kind RAM: the layout-record writer (`ModSr2LayAffineKindRamFrL`)

Prefix `sr2lakrfl`. `sr2lakrflBody nb iC iX iG iS iM iH`, args `[NS, LAY, SC]`, writes the layout
record `sr2lakqLay lay` (ModSr2LayAffineKindRamQ) at `LAY` from the block counts `NS[j] = ns j`
(`j < nb`), for every layout `lay` of the shape `Sr2lakrflShape lay nb ns dxk dzk` (blocks sorted
by type, `ns j` blocks of type `j`, hidden digit counts `dX = Σ_β dxk (blkTy β)`, same for `dZ`).
The per-type constants are one constant table `sr2lakrflTC nb lay.tys dxk dzk` (21 words per type,
`sr2lakrflRow`), written by `sr2lkrcBody` at `iC`. Scratch from `SC`.

Phases: type table at `SC`; expand the block types (`sr2lkrflX`) into `BT`; gather the type rows
of the blocks (`sr2lkrflG`) into `TF`; column prefix sums (`sr2lkrflS`) of the 17 offset fields
straight into the per-block records and of `dX, dZ` into scratch; block types into the records
(`sr2lkrflG`, one column); the radix as a maximum (`sr2lkrflM`); the header (`sr2lakrflH`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. The type table -/

/-- The 21 constants of a type `τ` with index `j`: `[j, nF, nO, rho, nJ, ap, sp, rl, tp, rt, uS,
uT, fS, oS, fT, oT, FW, 2^(ap+tp)·OW, dX_j, dZ_j, 272·(max nF nO)!]`. -/
def sr2lakrflRow (τ : Sr2lakTy) (j dx dz : ℕ) : List ℕ :=
  [j, τ.nF, τ.nO, τ.rho, τ.nJ, τ.ap, τ.sp, τ.rl, τ.tp, τ.rt, τ.uS, τ.uT, τ.fS, τ.oS, τ.fT, τ.oT,
    1 + τ.nF, 2 ^ (τ.ap + τ.tp) * (1 + τ.nO), dx, dz, 272 * (max τ.nF τ.nO).factorial]

theorem sr2lakrflRow_length (τ : Sr2lakTy) (j dx dz : ℕ) : (sr2lakrflRow τ j dx dz).length = 21 :=
  rfl

/-- The type table. -/
def sr2lakrflTC (nb : ℕ) (tys : ℕ → Sr2lakTy) (dxk dzk : ℕ → ℕ) : List ℕ :=
  (List.range nb).flatMap fun j => sr2lakrflRow (tys j) j (dxk j) (dzk j)

theorem sr2lakrfl_flatMap_len {α : Type*} (f : ℕ → List α) (m : ℕ) (hf : ∀ b, (f b).length = m)
    (n : ℕ) : ((List.range n).flatMap f).length = m * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [hf]; ring

theorem sr2lakrfl_flatMap_get {α : Type*} (f : ℕ → List α) (m : ℕ) (hf : ∀ b, (f b).length = m)
    {n β e : ℕ} (hβ : β < n) (he : e < m) :
    ((List.range n).flatMap f)[m * β + e]? = (f β)[e]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    have hl := sr2lakrfl_flatMap_len f m hf n
    rcases Nat.lt_succ_iff_lt_or_eq.1 hβ with hβ | rfl
    · rw [List.getElem?_append_left (by rw [hl]; nlinarith), ih hβ]
    · rw [List.getElem?_append_right (by rw [hl]; omega), hl]; simp

theorem sr2lakrflTC_length (nb : ℕ) (tys : ℕ → Sr2lakTy) (dxk dzk : ℕ → ℕ) :
    (sr2lakrflTC nb tys dxk dzk).length = 21 * nb :=
  sr2lakrfl_flatMap_len _ 21 (fun _ => rfl) nb

/-- Entry `(j, q)` of the type table. -/
theorem sr2lakrflTC_get {nb : ℕ} (tys : ℕ → Sr2lakTy) (dxk dzk : ℕ → ℕ) {j q : ℕ} (hj : j < nb)
    (hq : q < 21) (h : 21 * j + q < (sr2lakrflTC nb tys dxk dzk).length) :
    (sr2lakrflTC nb tys dxk dzk)[21 * j + q] =
      (sr2lakrflRow (tys j) j (dxk j) (dzk j)).getD q 0 := by
  have := sr2lakrfl_flatMap_get (fun j => sr2lakrflRow (tys j) j (dxk j) (dzk j)) 21
    (fun _ => rfl) hj hq
  unfold sr2lakrflTC at h ⊢
  rw [List.getElem?_eq_getElem h] at this
  rw [List.getD_eq_getElem _ _ (by rw [sr2lakrflRow_length]; exact hq)]
  rw [List.getElem?_eq_getElem (by rw [sr2lakrflRow_length]; exact hq)] at this
  exact Option.some.inj this

/-! ## 2. The shape of a layout -/

/-- **The shape of a layout**: `ns j` blocks of type `j` for `j < nb`, in type order, and hidden
digit counts summed from per-type constants. -/
structure Sr2lakrflShape (lay : Sr2lakLay) (nb : ℕ) (ns dxk dzk : ℕ → ℕ) : Prop where
  nB : lay.nB = ∑ j ∈ range nb, ns j
  blk : ∀ β < lay.nB, lay.blkTy β = (sr2lkrflXs ns nb).getD β 0
  dX : lay.dX = ∑ β ∈ range lay.nB, dxk (lay.blkTy β)
  dZ : lay.dZ = ∑ β ∈ range lay.nB, dzk (lay.blkTy β)

theorem sr2lakrfl_xs_mem {ns : ℕ → ℕ} {nb x : ℕ} (h : x ∈ sr2lkrflXs ns nb) : x < nb := by
  simp only [sr2lkrflXs, List.mem_flatMap, List.mem_range, List.mem_replicate] at h
  obtain ⟨i, hi, -, rfl⟩ := h
  exact hi

theorem sr2lakrfl_xs_lt {ns : ℕ → ℕ} {nb i : ℕ} (hi : i < ∑ j ∈ range nb, ns j) :
    (sr2lkrflXs ns nb).getD i 0 < nb := by
  have hl : i < (sr2lkrflXs ns nb).length := by rw [sr2lkrflXs_length]; exact hi
  rw [List.getD_eq_getElem _ _ hl]
  exact sr2lakrfl_xs_mem (List.getElem_mem hl)

section Shape

variable {lay : Sr2lakLay} {nb : ℕ} {ns dxk dzk : ℕ → ℕ} (hsh : Sr2lakrflShape lay nb ns dxk dzk)
include hsh

/-- The type-table row of block `b`. -/
theorem sr2lakrfl_ty (b : ℕ) (hb : b < lay.nB) :
    lay.ty b = lay.tys ((sr2lkrflXs ns nb).getD b 0) := by
  unfold Sr2lakLay.ty; rw [hsh.blk b hb]

/-- An offset field as a prefix column sum. -/
theorem sr2lakrfl_off (f : Sr2lakTy → ℕ) (c : ℕ)
    (hf : ∀ τ j dx dz, (sr2lakrflRow τ j dx dz).getD c 0 = f τ) {β : ℕ} (hβ : β ≤ lay.nB) :
    lay.off f β = ∑ i ∈ range β, (sr2lakrflRow (lay.tys ((sr2lkrflXs ns nb).getD i 0))
      ((sr2lkrflXs ns nb).getD i 0) (dxk ((sr2lkrflXs ns nb).getD i 0))
      (dzk ((sr2lkrflXs ns nb).getD i 0))).getD c 0 := by
  unfold Sr2lakLay.off
  refine sum_congr rfl fun i hi => ?_
  rw [hf, sr2lakrfl_ty hsh i (by simp at hi; omega)]

end Shape

/-! ## 3. The record from the column sums -/

/-- The block type of block `i`. -/
def sr2lakrflBt (ns : ℕ → ℕ) (nb i : ℕ) : ℕ := (sr2lkrflXs ns nb).getD i 0

/-- The type-table row of type `x`. -/
def sr2lakrflRowOf (lay : Sr2lakLay) (dxk dzk : ℕ → ℕ) (x : ℕ) : List ℕ :=
  sr2lakrflRow (lay.tys x) x (dxk x) (dzk x)

/-- The offset fields (columns `1..17`) of block `b`. -/
def sr2lakrflX1 (lay : Sr2lakLay) (nb : ℕ) (ns dxk dzk : ℕ → ℕ) (b c : ℕ) : ℕ :=
  (sr2lakrflRowOf lay dxk dzk (sr2lakrflBt ns nb b)).getD (c + 1) 0

/-- The hidden digit counts (columns `18, 19`) of block `b`. -/
def sr2lakrflX2 (lay : Sr2lakLay) (nb : ℕ) (ns dxk dzk : ℕ → ℕ) (b c : ℕ) : ℕ :=
  (sr2lakrflRowOf lay dxk dzk (sr2lakrflBt ns nb b)).getD (18 + c) 0

/-- The radix column of block `b`. -/
def sr2lakrflXM (lay : Sr2lakLay) (nb : ℕ) (ns dxk dzk : ℕ → ℕ) (b : ℕ) : ℕ :=
  (sr2lakrflRowOf lay dxk dzk (sr2lakrflBt ns nb b)).getD 20 0

/-- The 19 column totals read by the header procedure. -/
def sr2lakrflTot (lay : Sr2lakLay) (nb : ℕ) (ns dxk dzk : ℕ → ℕ) (c : ℕ) : ℕ :=
  if c < 17 then sr2lkrflPs (sr2lakrflX1 lay nb ns dxk dzk) lay.nB c
  else sr2lkrflPs (sr2lakrflX2 lay nb ns dxk dzk) lay.nB (c - 17)

section Rec

variable {lay : Sr2lakLay} {nb : ℕ} {ns dxk dzk : ℕ → ℕ} (hsh : Sr2lakrflShape lay nb ns dxk dzk)
include hsh

theorem sr2lakrfl_off1 (f : Sr2lakTy → ℕ) (c : ℕ)
    (hf : ∀ τ j dx dz, (sr2lakrflRow τ j dx dz).getD (c + 1) 0 = f τ) {β : ℕ}
    (hβ : β ≤ lay.nB) :
    lay.off f β = sr2lkrflPs (sr2lakrflX1 lay nb ns dxk dzk) β c :=
  sr2lakrfl_off hsh f (c + 1) hf hβ

theorem sr2lakrfl_blk (β e : ℕ) (hβ : β < lay.nB) (he : e < 18) :
    (sr2lakqBlk lay β).getD e 0 =
      if e = 0 then sr2lakrflBt ns nb β
      else sr2lkrflPs (sr2lakrflX1 lay nb ns dxk dzk) β (e - 1) := by
  have h := fun f c hf => sr2lakrfl_off1 hsh f c hf (β := β) hβ.le
  interval_cases e
  · simp [sr2lakqBlk, sr2lakrflBt, hsh.blk β hβ]
  all_goals simp only [sr2lakqBlk, List.getD_cons_succ, List.getD_cons_zero, if_neg
    (by norm_num : ¬ (_ : ℕ) + 1 = 0)]
  all_goals first
    | exact h _ _ (fun _ _ _ _ => rfl)
    | skip
  · rw [← h (fun τ => 1 + τ.nF) 15 (fun _ _ _ _ => rfl)]; rfl
  · rw [← h (fun τ => 2 ^ (τ.ap + τ.tp) * (1 + τ.nO)) 16 (fun _ _ _ _ => rfl)]; rfl

theorem sr2lakrfl_tot_lt (c : ℕ) (hc : c < 17) (f : Sr2lakTy → ℕ)
    (hf : ∀ τ j dx dz, (sr2lakrflRow τ j dx dz).getD (c + 1) 0 = f τ) :
    sr2lakrflTot lay nb ns dxk dzk c = lay.tot f := by
  unfold sr2lakrflTot Sr2lakLay.tot
  rw [if_pos hc, sr2lakrfl_off1 hsh f c hf le_rfl]

theorem sr2lakrfl_tot_dX : sr2lakrflTot lay nb ns dxk dzk 17 = lay.dX := by
  unfold sr2lakrflTot sr2lkrflPs
  rw [if_neg (by norm_num), hsh.dX]
  refine sum_congr rfl fun i hi => ?_
  simp only [sr2lakrflX2, sr2lakrflRowOf, sr2lakrflRow, sr2lakrflBt, hsh.blk i (by simpa using hi)]
  rfl

theorem sr2lakrfl_tot_dZ : sr2lakrflTot lay nb ns dxk dzk 18 = lay.dZ := by
  unfold sr2lakrflTot sr2lkrflPs
  rw [if_neg (by norm_num), hsh.dZ]
  refine sum_congr rfl fun i hi => ?_
  simp only [sr2lakrflX2, sr2lakrflRowOf, sr2lakrflRow, sr2lakrflBt, hsh.blk i (by simpa using hi)]
  rfl

omit hsh in
theorem sr2lakrfl_foldr_max (a : ℕ) : ∀ l : List ℕ, l.foldr max a = max a (l.foldr max 0)
  | [] => by simp
  | x :: l => by
    simp only [List.foldr_cons]
    rw [sr2lakrfl_foldr_max a l]
    omega

theorem sr2lakrfl_rad : sr2lagRad lay = sr2lkrflMx (sr2lakrflXM lay nb ns dxk dzk) 272 lay.nB := by
  unfold sr2lagRad Sr2lakLay.nmax
  have key : ∀ m ≤ lay.nB, 272 * (((List.range m).map fun β =>
      max (lay.ty β).nF (lay.ty β).nO).foldr max 0).factorial =
      sr2lkrflMx (sr2lakrflXM lay nb ns dxk dzk) 272 m := by
    intro m hm
    induction m with
    | zero => simp [sr2lkrflMx]
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.foldr_append, List.map_singleton,
        List.foldr_cons, List.foldr_nil, sr2lakrfl_foldr_max, sr2lkrflMx, ← ih (by omega)]
      have hxm : sr2lakrflXM lay nb ns dxk dzk m =
          272 * (max (lay.ty m).nF (lay.ty m).nO).factorial := by
        simp only [sr2lakrflXM, sr2lakrflRowOf, sr2lakrflRow, sr2lakrflBt,
          sr2lakrfl_ty hsh m (by omega)]
        rfl
      rw [hxm]
      generalize max (lay.ty m).nF (lay.ty m).nO = u
      generalize ((List.range m).map fun β => max (lay.ty β).nF (lay.ty β).nO).foldr max 0 = w
      rw [show max u 0 = u from max_eq_left (Nat.zero_le u)]
      rcases le_total u w with h | h
      · rw [max_eq_right h, max_eq_left (Nat.mul_le_mul_left _ (Nat.factorial_le h))]
      · rw [max_eq_left h, max_eq_right (Nat.mul_le_mul_left _ (Nat.factorial_le h))]
  exact key _ le_rfl

theorem sr2lakrfl_hdr :
    sr2lakrflHdrOf (sr2lakrflTot lay nb ns dxk dzk) lay.nB (sr2lagRad lay) = sr2lakqHdr lay := by
  have t0 := sr2lakrfl_tot_lt hsh 0 (by norm_num) (·.nF) (fun _ _ _ _ => rfl)
  have t1 := sr2lakrfl_tot_lt hsh 1 (by norm_num) (·.nO) (fun _ _ _ _ => rfl)
  have t2 := sr2lakrfl_tot_lt hsh 2 (by norm_num) (·.rho) (fun _ _ _ _ => rfl)
  have t3 := sr2lakrfl_tot_lt hsh 3 (by norm_num) (·.nJ) (fun _ _ _ _ => rfl)
  have t4 := sr2lakrfl_tot_lt hsh 4 (by norm_num) (·.ap) (fun _ _ _ _ => rfl)
  have t5 := sr2lakrfl_tot_lt hsh 5 (by norm_num) (·.sp) (fun _ _ _ _ => rfl)
  have t6 := sr2lakrfl_tot_lt hsh 6 (by norm_num) (·.rl) (fun _ _ _ _ => rfl)
  have t7 := sr2lakrfl_tot_lt hsh 7 (by norm_num) (·.tp) (fun _ _ _ _ => rfl)
  have t8 := sr2lakrfl_tot_lt hsh 8 (by norm_num) (·.rt) (fun _ _ _ _ => rfl)
  have t9 := sr2lakrfl_tot_lt hsh 9 (by norm_num) (·.uS) (fun _ _ _ _ => rfl)
  have t10 := sr2lakrfl_tot_lt hsh 10 (by norm_num) (·.uT) (fun _ _ _ _ => rfl)
  have t11 := sr2lakrfl_tot_lt hsh 11 (by norm_num) (·.fS) (fun _ _ _ _ => rfl)
  have t12 := sr2lakrfl_tot_lt hsh 12 (by norm_num) (·.oS) (fun _ _ _ _ => rfl)
  have t13 := sr2lakrfl_tot_lt hsh 13 (by norm_num) (·.fT) (fun _ _ _ _ => rfl)
  have t14 := sr2lakrfl_tot_lt hsh 14 (by norm_num) (·.oT) (fun _ _ _ _ => rfl)
  have t15 := sr2lakrfl_tot_lt hsh 15 (by norm_num) (fun τ => 1 + τ.nF) (fun _ _ _ _ => rfl)
  have t16 := sr2lakrfl_tot_lt hsh 16 (by norm_num)
    (fun τ => 2 ^ (τ.ap + τ.tp) * (1 + τ.nO)) (fun _ _ _ _ => rfl)
  have t17 := sr2lakrfl_tot_dX hsh
  have t18 := sr2lakrfl_tot_dZ hsh
  simp only [sr2lakrflHdrOf, sr2lakqHdr, sr2lakrflDIn, sr2lakrflOffP, sr2lakrflOffT,
    sr2lakrflOffFF, sr2lakrflLabS, sr2lakrflLabT, sr2lakrflOffOF, sr2lakrflND, t0, t1, t2, t3, t4,
    t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18]
  rfl

end Rec
/-! ## 4. The writer -/

theorem sr2lakrfl_lay_blk (lay : Sr2lakLay) {β e : ℕ} (hβ : β < lay.nB) (he : e < 18) :
    (sr2lakqLay lay)[28 + 18 * β + e]? = some (((sr2lakqBlk lay β).getD e 0 : ℕ) : ℤ) := by
  unfold sr2lakqLay
  rw [List.getElem?_map, List.getElem?_append_right (by simp [sr2lakqHdr]; omega),
    show 28 + 18 * β + e - (sr2lakqHdr lay).length = 18 * β + e by simp [sr2lakqHdr]; omega,
    sr2lakrfl_flatMap_get _ 18 (sr2lakqBlk_length lay) hβ he,
    List.getD_eq_getElem _ _ (by rw [sr2lakqBlk_length]; exact he)]
  simp [List.getElem?_eq_getElem (show e < (sr2lakqBlk lay β).length by
    rw [sr2lakqBlk_length]; exact he)]

theorem sr2lakrfl_lay_len (lay : Sr2lakLay) : (sr2lakqLay lay).length = 28 + 18 * lay.nB := by
  unfold sr2lakqLay
  rw [List.length_map, List.length_append, sr2lakrfl_flatMap_len _ 18 (sr2lakqBlk_length lay)]
  rfl

theorem sr2lakrfl_lay_hdr (lay : Sr2lakLay) {i : ℕ} (hi : i < 28) :
    (sr2lakqLay lay)[i]? = (((sr2lakqHdr lay).map fun x : ℕ => (x : ℤ)))[i]? := by
  unfold sr2lakqLay
  rw [List.map_append, List.getElem?_append_left (by simp [sr2lakqHdr]; omega)]

/-- The writer. Locals: `0 NS, 1 LAY, 2 SC (+1), 3 nB, 4 BT, 5 TF, 6 TOT, 7 DUM, 8 rad, 9 junk`.
Scratch (from `SC + 1`): `TC = [SC + 1, +21nb)`, `BT = [+nB)`, `TOT = [+19)`, `DUM = [+2nB)`, `TF = [+21nB)`. -/
def sr2lakrflBody (nb iC iX iG iS iM iH : ℕ) : Stmt :=
  .set 2 (v 2 +' k 1) ;;
  .call iC [v 2] 9 ;;
  .set 4 (v 2 +' k (21 * nb)) ;;
  .call iX [k nb, v 0, v 4] 3 ;;
  .set 6 (v 4 +' v 3) ;;
  .set 7 (v 6 +' k 19) ;;
  .set 5 (v 7 +' k 2 *' v 3) ;;
  .call iG [v 3, v 4, v 2, k 21, k 21, v 5, k 21] 9 ;;
  .call iS [v 3, k 17, v 5 +' k 1, k 21, v 1 +' k 29, k 18, v 6] 9 ;;
  .call iS [v 3, k 2, v 5 +' k 18, k 21, v 7, k 2, v 6 +' k 17] 9 ;;
  .call iG [v 3, v 4, v 2, k 21, k 1, v 1 +' k 28, k 18] 9 ;;
  .call iM [v 3, v 5 +' k 20, k 21, k 272] 8 ;;
  .call iH [v 1, v 6, v 3, v 8] 9 ;;
  .set 0 (k 0)

/-- Time of the writer (`ns j ≤ B`). -/
def sr2lakrflT (nb B : ℕ) (lay : Sr2lakLay) : ℕ :=
  5 * (21 * nb) + sr2lkrflXT nb B + sr2lkrflGT lay.nB 21 + sr2lkrflST lay.nB 17 +
    sr2lkrflST lay.nB 2 + sr2lkrflGT lay.nB 1 + sr2lkrflMT lay.nB +
    (30 * (lay.AP + lay.SP + lay.RL + lay.TP + lay.RT) + 600) + 200

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **The layout-record writer meets** its contract. -/
theorem sr2lakrfl_meets {lim : Limits} {P : Program} {p d nb iC iX iG iS iM iH iP2 iP17 : ℕ}
    (hp : P[p]? = some (sr2lakrflBody nb iC iX iG iS iM iH))
    {lay : Sr2lakLay} {ns dxk dzk : ℕ → ℕ} (hsh : Sr2lakrflShape lay nb ns dxk dzk)
    (hC : P[iC]? = some (sr2lkrcBody (sr2lakrflTC nb lay.tys dxk dzk)))
    (hX : P[iX]? = some sr2lkrflXBody) (hG : P[iG]? = some sr2lkrflGBody)
    (hS : P[iS]? = some sr2lkrflSBody) (hM : P[iM]? = some sr2lkrflMBody)
    (hH : P[iH]? = some (sr2lakrflHBody iP2 iP17)) (h2 : P[iP2]? = some paPow2Body)
    (h17 : P[iP17]? = some a1sKPow17Body)
    {μ : ℕ → ℤ} {NS LAY SC B Wb : ℕ}
    (hns : ∀ j < nb, μ (NS + j) = (ns j : ℤ)) (hB : ∀ j < nb, ns j ≤ B)
    (hWb : ∀ x ∈ sr2lakqHdr lay, x ≤ Wb) (hWc : ∀ x ∈ sr2lakrflTC nb lay.tys dxk dzk, x ≤ Wb)
    (hw : ((2 * Wb + 21 : ℕ) : ℤ) ≤ lim.word)
    (hreg1 : NS + nb ≤ LAY) (hreg2 : LAY + 28 + 18 * lay.nB ≤ SC)
    (hsp : SC + 21 * nb + 24 * lay.nB + 41 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd : d + 2 < lim.depth) :
    Meets lim P p d [(NS : ℤ), (LAY : ℤ), (SC : ℤ)] μ (sr2lakrflT nb B lay)
      (fun _ μ' => Seg μ' LAY (sr2lakqLay lay) ∧ ∀ a < LAY, μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lakrflBody sr2lakrflT
  light_set ((SC + 1 : ℕ) : ℤ)
  obtain ⟨SC1, hSC⟩ : ∃ s, s = SC + 1 := ⟨_, rfl⟩
  rw [← hSC]
  have hreg2' : LAY + 29 + 18 * lay.nB ≤ SC1 := by omega
  have hsp' : SC1 + 21 * nb + 24 * lay.nB + 40 ≤ lim.space := by omega
  have hlt : ∀ a, a < LAY → a < SC1 := fun a ha => by omega
  clear hreg2 hsp
  -- header facts
  have hWh : ∀ x ∈ sr2lakrflHdrOf (sr2lakrflTot lay nb ns dxk dzk) lay.nB (sr2lagRad lay),
      x ≤ Wb := by rw [sr2lakrfl_hdr hsh]; exact hWb
  have hB' := hWh
  simp only [sr2lakrflHdrOf, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hB'
  obtain ⟨-, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, -, -, -, -, -, b16, b17, -, -, b20, b21,
    b22, b23, b24, b25, b26, b27⟩ := hB'
  have hTot : ∀ c < 19, sr2lakrflTot lay nb ns dxk dzk c ≤ Wb := by
    intro c hc
    have h16 : sr2lakrflTot lay nb ns dxk dzk 16 ≤ Wb := by
      have := b16; unfold sr2lakrflND at this; omega
    interval_cases c <;> assumption
  have hrad := sr2lakrfl_rad hsh
  have hrad272 : 272 ≤ sr2lagRad lay := by
    unfold sr2lagRad; exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  have hHT : sr2lakrflHT (sr2lakrflTot lay nb ns dxk dzk) =
      30 * (lay.AP + lay.SP + lay.RL + lay.TP + lay.RT) + 600 := by
    unfold sr2lakrflHT
    rw [sr2lakrfl_tot_lt hsh 4 (by norm_num) (·.ap) (fun _ _ _ _ => rfl),
      sr2lakrfl_tot_lt hsh 5 (by norm_num) (·.sp) (fun _ _ _ _ => rfl),
      sr2lakrfl_tot_lt hsh 6 (by norm_num) (·.rl) (fun _ _ _ _ => rfl),
      sr2lakrfl_tot_lt hsh 7 (by norm_num) (·.tp) (fun _ _ _ _ => rfl),
      sr2lakrfl_tot_lt hsh 8 (by norm_num) (·.rt) (fun _ _ _ _ => rfl)]
    rfl
  have hwn : ∀ x : ℕ, x ≤ 2 * Wb + 21 → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hw
  have hTC := sr2lakrflTC_length nb lay.tys dxk dzk
  -- name the block count
  obtain ⟨nB, hnBdef⟩ : ∃ m, lay.nB = m := ⟨lay.nB, rfl⟩
  have hSig : ∑ j ∈ range nb, ns j = nB := hsh.nB.symm.trans hnBdef
  rw [hnBdef] at hreg2' hsp' hrad hWh
  rw [hnBdef]
  have hbt : ∀ b < nB, sr2lakrflBt ns nb b < nb := fun b hb =>
    sr2lakrfl_xs_lt (by rw [hSig]; exact hb)
  have hrow : ∀ x q, x < nb → q < 21 →
      (sr2lakrflRowOf lay dxk dzk x).getD q 0 ≤ Wb := by
    intro x q hx hq
    refine hWc _ ?_
    have hl : 21 * x + q < (sr2lakrflTC nb lay.tys dxk dzk).length := by rw [hTC]; omega
    unfold sr2lakrflRowOf
    rw [← sr2lakrflTC_get lay.tys dxk dzk hx hq hl]
    exact List.getElem_mem hl
  -- 1. the type table
  have hc1 := sr2lkrc_meets (lim := lim) (dp := d + 1) (A := SC1) (μ := μ) hC
    (by rw [hTC]; omega) hsw (fun x hx => hwn x (by have := hWc x hx; omega))
  light_call hc1 using hTC with r1 μ1 ⟨hT1, hk1⟩
  light_set ((SC1 + 21 * nb : ℕ) : ℤ)
  -- 2. the block types
  have hx2 := sr2lkrflX_meets (d := d + 1) (μ := μ1) (nb := nb) (NS := NS) (BT := SC1 + 21 * nb)
    (B := B) (ns := ns) hX (fun j hj => by rw [hk1 _ (by omega)]; exact hns j hj) hB
    (by rw [hSig]; omega) (by omega) hsw (Or.inl (by omega))
  rw [hSig] at hx2
  light_call hx2 with r2 μ2 ⟨rfl, hX1, hX2⟩
  light_set ((SC1 + 21 * nb + nB : ℕ) : ℤ)
  light_set ((SC1 + 21 * nb + nB + 19 : ℕ) : ℤ)
  light_set ((SC1 + 21 * nb + nB + 19 + 2 * nB : ℕ) : ℤ)
  -- 3. the type rows of the blocks
  have hTCv : ∀ x q, x < nb → q < 21 → μ1 (SC1 + (x * 21 + q)) =
      (((sr2lakrflRowOf lay dxk dzk x).getD q 0 : ℕ) : ℤ) := by
    intro x q hx hq
    have hl : 21 * x + q < (sr2lakrflTC nb lay.tys dxk dzk).length := by rw [hTC]; omega
    have := hT1 (21 * x + q) (by simpa using hl)
    rw [show x * 21 + q = 21 * x + q by ring, this, List.getElem_map,
      sr2lakrflTC_get lay.tys dxk dzk hx hq hl]
    rfl
  have hg1 := sr2lkrflG_meets (d := d + 1) (μ := μ2) (n := nB) (BT := SC1 + 21 * nb) (SRC := SC1)
    (SW := 21) (W := 21) (DST := SC1 + 21 * nb + nB + 19 + 2 * nB) (DS := 21) (SZ := 21 * nb)
    (bt := sr2lakrflBt ns nb)
    (tab := fun x q => (((sr2lakrflRowOf lay dxk dzk x).getD q 0 : ℕ) : ℤ)) hG
    (fun b hb => hX1 b hb) (fun b hb q hq => by have := hbt b hb; omega)
    (fun b hb q hq => by
      rw [hX2 _ (by have := hbt b hb; omega)]; exact hTCv _ q (hbt b hb) hq)
    le_rfl (by omega) (by omega) (by omega) hsw (Or.inl (by omega)) (Or.inl (by omega))
  light_call hg1 with r3 μ3 ⟨hG1, hG1k, -⟩
  -- 4. the offset columns, straight into the records
  have hs1 := sr2lkrflS_meets (d := d + 1) (μ := μ3) (n := nB) (C := 17)
    (X := SC1 + 21 * nb + nB + 19 + 2 * nB + 1) (sx := 21) (Y := LAY + 29) (sy := 18)
    (TOT := SC1 + 21 * nb + nB) (XS := 21 * nB)
    (x := sr2lakrflX1 lay nb ns dxk dzk) hS (fun b hb c hc => by omega)
    (fun b hb c hc => by
      rw [show SC1 + 21 * nb + nB + 19 + 2 * nB + 1 + (b * 21 + c) =
        SC1 + 21 * nb + nB + 19 + 2 * nB + (b * 21 + (c + 1)) by ring, hG1 b hb (c + 1) (by omega)]
      rfl)
    (by norm_num) (fun c hc => by
      have := hTot c (by omega)
      unfold sr2lakrflTot at this; rw [if_pos hc, hnBdef] at this
      exact hwn _ (by omega))
    (by omega) (by omega) (by omega) hsw (Or.inr (by omega)) (Or.inr (by omega))
    (Or.inl (by omega))
  light_call hs1 with r4 μ4 ⟨hS1a, hS1b, hS1k⟩
  -- 5. dX, dZ
  have hs2 := sr2lkrflS_meets (d := d + 1) (μ := μ4) (n := nB) (C := 2)
    (X := SC1 + 21 * nb + nB + 19 + 2 * nB + 18) (sx := 21) (Y := SC1 + 21 * nb + nB + 19)
    (sy := 2) (TOT := SC1 + 21 * nb + nB + 17) (XS := 21 * nB)
    (x := sr2lakrflX2 lay nb ns dxk dzk) hS (fun b hb c hc => by omega)
    (fun b hb c hc => by
      rw [hS1k _ (Or.inr (by omega)) (Or.inr (by omega)),
        show SC1 + 21 * nb + nB + 19 + 2 * nB + 18 + (b * 21 + c) =
          SC1 + 21 * nb + nB + 19 + 2 * nB + (b * 21 + (18 + c)) by ring,
        hG1 b hb (18 + c) (by omega)]
      rfl)
    le_rfl (fun c hc => by
      have := hTot (17 + c) (by omega)
      unfold sr2lakrflTot at this; rw [if_neg (by omega), hnBdef,
        show 17 + c - 17 = c by omega] at this
      exact hwn _ (by omega))
    (by omega) (by omega) (by omega) hsw (Or.inr (by omega)) (Or.inr (by omega))
    (Or.inr (by omega))
  light_call hs2 with r5 μ5 ⟨-, hS2b, hS2k⟩
  -- the type table and the block types are untouched so far
  have hch : ∀ a, SC1 ≤ a → a < SC1 + 21 * nb + nB → μ5 a = μ2 a := by
    intro a h1 h2
    rw [hS2k a (Or.inl (by omega)) (Or.inl (by omega)), hS1k a (Or.inr (by omega))
      (Or.inl (by omega)), hG1k a (Or.inl (by omega))]
  -- 6. the block types into the records
  have hg2 := sr2lkrflG_meets (d := d + 1) (μ := μ5) (n := nB) (BT := SC1 + 21 * nb) (SRC := SC1)
    (SW := 21) (W := 1) (DST := LAY + 28) (DS := 18) (SZ := 21 * nb)
    (bt := sr2lakrflBt ns nb)
    (tab := fun x q => (((sr2lakrflRowOf lay dxk dzk x).getD q 0 : ℕ) : ℤ)) hG
    (fun b hb => by rw [hch _ (by omega) (by omega)]; exact hX1 b hb)
    (fun b hb q hq => by have := hbt b hb; omega)
    (fun b hb q hq => by
      rw [hch _ (by omega) (by have := hbt b hb; omega),
        hX2 _ (by have := hbt b hb; omega)]
      exact hTCv _ q (hbt b hb) (by omega))
    (by norm_num) (by omega) (by omega) (by omega) hsw (Or.inr (by omega)) (Or.inr (by omega))
  light_call hg2 with r6 μ6 ⟨hG2a, hG2k, hG2f⟩
  -- 7. the radix
  have hm := sr2lkrflM_meets (d := d + 1) (μ := μ6) (n := nB)
    (X := SC1 + 21 * nb + nB + 19 + 2 * nB + 20)
    (sx := 21) (m0 := 272) (x := sr2lakrflXM lay nb ns dxk dzk) hM
    (fun b hb => by
      rw [hG2k _ (Or.inr (by omega)), hS2k _ (Or.inr (by omega)) (Or.inr (by omega)),
        hS1k _ (Or.inr (by omega)) (Or.inr (by omega)),
        show SC1 + 21 * nb + nB + 19 + 2 * nB + 20 + b * 21 =
          SC1 + 21 * nb + nB + 19 + 2 * nB + (b * 21 + 20) by ring,
        hG1 b hb 20 (by omega)]
      rfl)
    (fun b hb => hwn _ (by have := hrow _ 20 (hbt b hb) (by norm_num); unfold sr2lakrflXM; omega))
    (hwn _ (by omega)) (fun b hb => by omega) (by omega) hsw
  light_call hm with r7 μ7 ⟨rfl, hm7⟩
  subst hm7
  -- 8. the header
  have hradZ : ((sr2lkrflMx (sr2lakrflXM lay nb ns dxk dzk) 272 nB : ℕ) : ℤ) =
      ((sr2lagRad lay : ℕ) : ℤ) := by rw [hrad]
  have hh := sr2lakrflH_meets (d := d + 1) (μ := μ7) (LAY := LAY)
    (TOT := SC1 + 21 * nb + nB) (nB := nB) (rad := sr2lkrflMx (sr2lakrflXM lay nb ns dxk dzk) 272 nB)
    (Wb := Wb)
    (t := sr2lakrflTot lay nb ns dxk dzk) hH h2 h17
    (fun c hc => by
      rw [hG2k _ (Or.inr (by omega))]
      by_cases h17 : c < 17
      · rw [hS2k _ (Or.inl (by omega)) (Or.inl (by omega)), hS1b c h17]
        unfold sr2lakrflTot; rw [if_pos h17, hnBdef]
      · have := hS2b (c - 17) (by omega)
        rw [show SC1 + 21 * nb + nB + 17 + (c - 17) = SC1 + 21 * nb + nB + c by
          omega] at this
        rw [this]
        unfold sr2lakrflTot; rw [if_neg h17, hnBdef])
    (by rw [← hrad]; exact hWh) hw (by omega) (by omega) hsw (by omega)
  rw [hHT] at hh
  clear hc1 hx2 hg1 hs1 hs2 hg2 hm
  light_call hh with r8 μ8 ⟨hH1, hH2⟩
  light_set (0 : ℤ)
  have hlen := sr2lakrfl_lay_len lay
  rw [hnBdef] at hlen
  rw [← hrad, ← hnBdef, sr2lakrfl_hdr hsh] at hH1
  refine ⟨fun i hi => ?_, fun a ha => ?_⟩
  · show μ8 (LAY + i) = (sr2lakqLay lay)[i]
    by_cases hi28 : i < 28
    · have hhl : i < ((sr2lakqHdr lay).map fun x : ℕ => (x : ℤ)).length := by
        simp [sr2lakqHdr]; omega
      rw [hH1 i hhl]
      have h1 := sr2lakrfl_lay_hdr lay hi28
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hhl] at h1
      exact (Option.some.inj h1).symm
    · have hβ : (i - 28) / 18 < nB := by
        rw [hlen] at hi; omega
      have hL := sr2lakrfl_lay_blk lay (β := (i - 28) / 18) (e := (i - 28) % 18)
        (by omega) (by omega)
      rw [show 28 + 18 * ((i - 28) / 18) + (i - 28) % 18 = i by omega,
        List.getElem?_eq_getElem hi] at hL
      rw [Option.some.inj hL, hH2 _ (Or.inr (by omega)),
        sr2lakrfl_blk hsh _ _ (by omega) (by omega)]
      by_cases he : (i - 28) % 18 = 0
      · rw [if_pos he]
        have := hG2a ((i - 28) / 18) hβ 0 (by norm_num)
        rw [show LAY + i = LAY + 28 + ((i - 28) / 18 * 18 + 0) by omega, this]
        rfl
      · rw [if_neg he, hG2f _ (by omega) (by omega),
          hS2k _ (Or.inl (by omega)) (Or.inl (by omega)),
          show LAY + i = LAY + 29 + ((i - 28) / 18 * 18 + ((i - 28) % 18 - 1)) by omega,
          hS1a _ hβ _ (by omega)]
  · show μ8 a = μ a
    rw [hH2 a (Or.inl ha), hG2k a (Or.inl (by omega)), hS2k a (Or.inl (by omega))
      (Or.inl (by omega)), hS1k a (Or.inl (by omega)) (Or.inl (by omega)),
      hG1k a (Or.inl (by omega)), hX2 a (Or.inl (by omega)), hk1 a (Or.inl (by omega))]

/-! ## 5. The recipe layout -/

/-- The block counts of the recipe layout, by type index. -/
noncomputable def sr2lakrflNs (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (j : ℕ) : ℕ :=
  if h : j < L.nb then sr2lakNs L n η N es ⟨j, h⟩ else 0

theorem sr2lakrfl_blks (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    sr2lakBlks L n η N es = sr2lkrflXs (sr2lakrflNs L n η N es) L.nb := by
  unfold sr2lakBlks sr2lkrflXs
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun j _ => ?_
  simp [sr2lakrflNs, j.isLt]

/-- **The recipe layout has the shape** read by the writer. -/
theorem sr2lakrfl_shape (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    Sr2lakrflShape (sr2lakLay L n η N es) L.nb (sr2lakrflNs L n η N es) (sr2lakDXk L n)
      (sr2lakDZk L n) where
  nB := by
    show (sr2lakBlks L n η N es).length = _
    rw [sr2lakrfl_blks, sr2lkrflXs_length]
  blk := fun β _ => by
    show (sr2lakBlks L n η N es).getD β 0 = _
    rw [sr2lakrfl_blks]
  dX := rfl
  dZ := rfl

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
# W16(a) affine kind RAM, item (c): the `wFrame` consumer, main file (`ModSr2LayAffineKindRamFr`)

Prefix `sr2lakrf` (affine-specific), `sr2lkrf*` (generic frame-writer library).

## Contract

`Sr2lakrfWFrame S L n η P iFr np c d parOf needC Tfr` (below) is literally the `wFrame` field of
`Sr2lkrwParts S L (sr2lakMenu L n) η (sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η)` for the
program `P` (= `sr2lakrzP … Cs`), consumer index `iFr` and the param data. Agreed slot: the
consumers `Cs` start at `|Pl| + 7` (ModSr2LayAffineKindRamProg); proposed order
`Cs = [pe, wFrame, wEdges, wTups] ++ helpers`, so `iFr = |Pl| + 8`, with the frame helpers
(Horner, table, copy, writer, Φ, producers) at indices passed as parameters.

`sr2lakrf_frame`: at every digit vector the family's frame is the affine frame of the
geometry datum, `sr2lakfFrame (sr2lagEnt lay M φ') lay.t (sr2lagLoc' lay φ') (sr2lagPts lay φ' π) π`
with `φ'` the same digits (both branches: degenerate frames are the positive frames).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The family's frame is the affine frame of the geometry datum** at the same digits: a frame
stored for the latter is stored for the former. -/
theorem sr2lakrf_frame (rc : Sr2lagRecipe) (η : ℚ) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (rd : Sr2lcRd numI w) (menu : List (List IncFactor × ℕ))
    (φ : Fin (sr2lakFam (sr2lagGeoMap rc) η N es inst π rd).nd →
      Fin (sr2lakFam (sr2lagGeoMap rc) η N es inst π rd).rad) :
    ∃ φ' : Sr2lakDig (rc.lay η N es), sr2lcDigits φ' = sr2lcDigits φ ∧
      ∀ (μ : ℕ → ℤ) (OUT END : ℕ),
        Sr2lcFrameLoc μ OUT END menu
          (sr2lakfFrame (sr2lagEnt (rc.lay η N es) (rc.M η N es) φ') (rc.lay η N es).t
            (sr2lagLoc' (rc.lay η N es) φ') (sr2lagPts (rc.lay η N es) φ' π) π :
            Sr2lcFrame numR numJ nP) →
        Sr2lcFrameLoc μ OUT END menu ((sr2lakFam (sr2lagGeoMap rc) η N es inst π rd).frame φ) := by
  revert φ
  generalize hF : sr2lakFam (sr2lagGeoMap rc) η N es inst π rd = F
  by_cases h : 0 < numR ∧ 0 < numJ
  · rw [sr2lakFam_pos _ η N es inst π rd h.1 h.2] at hF
    subst hF
    exact fun φ => ⟨φ, rfl, fun _ _ _ hF => hF⟩
  · rw [sr2lakFam_deg _ η N es inst π rd h] at hF
    subst hF
    exact fun φ => ⟨φ, rfl, fun _ _ _ hF => hF⟩

/-- **The `wFrame` contract** of the affine kind's parts (the `wFrame` field of
`Sr2lkrwParts S L (sr2lakMenu L n) η (sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η)`). -/
def Sr2lakrfWFrame (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (P : Program) (iFr : ℕ)
    (np : ℕ) (c d : ℕ) (parOf : ℕ → List ℕ → List ℤ) (needC : List ℕ → Need)
    (Tfr : ℕ → List ℕ → ℕ) : Prop :=
  ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS FR OUT : ℕ)
    (φ : Fin (sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π (Sr2lcRd.ofCsr csr)).rad),
    Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUT →
    (sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π (Sr2lcRd.ofCsr csr)).pe
        (sr2lcDigits φ) ≤
      (sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π (Sr2lcRd.ofCsr csr)).peB →
    Sr2lcDigitsAt μ FR (sr2lcDigits φ) →
    FR + (sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤
      OUT →
    Seg μ (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) (parOf N es) →
    (needC (sr2lkrwPs N numR numI numJ w)).Ok lim
      (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + np) dp →
    Meets lim (P ++ R) iFr dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++
          [((OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)]) μ
      (Tfr N es)
      (fun res μ' => ∃ END : ℕ, res = (END : ℤ) ∧ OUT ≤ END ∧
        END ≤ OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) ∧
        Sr2lcFrameLoc μ' OUT END (sr2lakMenu L n)
          ((sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π
            (Sr2lcRd.ofCsr csr)).frame φ) ∧
        ∀ a < OUT, μ' a = μ a)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, wEdges core: the code (`ModSr2LayAffineKindRamEdCoreC`)

Prefix `sr2lake6`. The core body `sr2lake6CoreBody b LE` and the relocatable code
`sr2lake6CoreCode codeE codeW b`. Procedure offsets from `b`:
`0` body, `1/2` point fill / X, `3/4` TOFF fill / X, `5/6` class fill / X, `7` callback, `8` the
power `17^d`, `9/10/11` div / pow2 / log2, `12` the etup pass (`codeE (b+12) (b+7)`, length
`LE`), `12 + LE` the group writer (`codeW`).

Locals: args `0 numR, 1 numJ, 2 nP, 3 BIN, 4 ROW, 5 LOFF, 6 POOL, 7 LAY, 8 NTY, 9 CXP, 10 CKP,
11 REL, 12 OUTC, 13 O, 14 EB`; then `15 SC, 16 nE, 17 B0, 18 dX, 19 dZ, 20 labS, 21 labT, 22 US,
23 OS, 24 FS, 25 UT, 26 OT, 27 FT, 28 WT, 29 PX, 30 PZ, 31 NTb, 32 AP, 33 LS, 34 LT, 35 AT, 36 CLS,
37 GT, 38 r, 39 tN, 40 CE`.

Memory: edge table at `O` (at most `EB` records), writer scratch from `SC = O + 1 + 5·EB`, then from
`B0 = SC + 19·numR·nP + 64` the 53 header words (`PH` at `B0`, TOFF header at `B0+11`, class
header at `B0+18`, callback header at `B0+29`), the point tables at `AP = B0+53` (RB, LS, LT),
TOFF at `AT`, the class table at `CLS = AT + NTb + 1`, ending at `CE`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The power `17^d` with env `[d, PB]`. -/
def sr2lake6P17E : Sr2lnkrexE := .red .prod (.v 0) (.c 1) (.c 17)

/-- The 53 header expressions (word 20 of the class header, `T`, is stored later). -/
def sr2lake6HdrEs : List Expr :=
  -- PH (11)
  [v 0 *' v 28, v 2, v 28, v 27, v 25, v 25 +' v 26, v 22 +' v 23 +' v 24,
    v 25 +' v 26 +' v 27, v 20, v 21, k 2,
  -- TOFF header (7)
    v 28, v 11, v 35, v 30, v 29, v 21, v 20,
  -- class header (11)
    v 35, v 31, k 0, k 1 +' v 8, v 11, v 28, v 37, v 20, v 21, v 29, v 30,
  -- callback header (24)
    v 2, v 28, v 27, v 18, v 19, v 20, v 21, v 29, v 30, v 6, v 32, v 33, v 34, v 9, v 10, v 11,
    v 35, v 25, v 26, v 22 +' v 23 +' v 24, v 0, v 31, v 8, v 37]

/-- Stores of the expressions `es` at `v h + k₀, v h + k₀ + 1, …`. -/
def sr2lake6Sts (h : ℕ) : ℕ → List Expr → Stmt
  | _, [] => .skip
  | k₀, e :: es => .store (v h +' k k₀) e ;; sr2lake6Sts h (k₀ + 1) es

/-- Part 1: the writer and the layout constants. -/
def sr2lake6CoreS1 (b LE : ℕ) : Stmt :=
  .set 15 (v 13 +' k 1 +' k 5 *' v 14) ;;
  .call (b + 12 + LE) [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 13, v 15] 16 ;;
  .set 17 (v 15 +' k 19 *' (v 0 *' v 2) +' k 64) ;;
  .set 18 (M (v 7 +' k 1)) ;; .set 19 (M (v 7 +' k 2)) ;;
  .set 20 (M (v 7 +' k 18)) ;; .set 21 (M (v 7 +' k 19)) ;;
  .set 22 (M (v 7 +' k 21)) ;; .set 23 (M (v 7 +' k 22)) ;; .set 24 (M (v 7 +' k 23)) ;;
  .set 25 (M (v 7 +' k 24)) ;; .set 26 (M (v 7 +' k 25)) ;; .set 27 (M (v 7 +' k 26)) ;;
  .set 28 (v 27 +' v 26) ;;
  .call (b + 8) [v 18, v 17] 29 ;; .call (b + 8) [v 19, v 17] 30 ;;
  .set 31 (v 20 *' v 21 *' v 20 *' v 21 *' v 29 *' v 30) ;;
  .set 32 (v 17 +' k 53) ;; .set 33 (v 32 +' v 0 *' v 28) ;; .set 34 (v 33 +' v 2) ;;
  .set 35 (v 34 +' v 0) ;; .set 36 (v 35 +' v 31 +' k 1) ;; .set 37 (v 11 +' v 31 *' v 28)

/-- Part 2, after the header stores: the point tables, TOFF and the class table. -/
def sr2lake6CoreS2b (b : ℕ) : Stmt :=
  .call (b + 1) [v 32, v 0 *' v 28 +' v 2 +' v 0, v 17, v 35] 38 ;;
  .call (b + 3) [v 35, v 31 +' k 1, v 17 +' k 11, v 36] 38 ;;
  .set 39 (M (v 35 +' v 31)) ;;
  .store (v 17 +' k 20) (v 39) ;;
  .set 40 (v 36 +' k 1 +' v 39 *' (k 1 +' v 8)) ;;
  .call (b + 5) [v 36, k 1 +' v 39 *' (k 1 +' v 8), v 17 +' k 18, v 40] 38

/-- Part 2: the headers, the point tables, TOFF and the class table. -/
def sr2lake6CoreS2 (b : ℕ) : Stmt := sr2lake6Sts 17 0 sr2lake6HdrEs ;; sr2lake6CoreS2b b

/-- Part 3: the etup pass, `OUTC := CLS`, the result. -/
def sr2lake6CoreS3 (b : ℕ) : Stmt :=
  .call (b + 12) [v 16, v 13, v 17 +' k 29, v 40] 38 ;;
  .store (v 12) (v 36) ;;
  .set 0 (v 40)

/-- **The core body.** -/
def sr2lake6CoreBody (b LE : ℕ) : Stmt :=
  sr2lake6CoreS1 b LE ;; sr2lake6CoreS2 b ;; sr2lake6CoreS3 b

/-- The fixed procedures after the body (offsets `1 … 11`). -/
def sr2lake6CoreFix (b : ℕ) : List Stmt :=
  [sr2lake3FillBody (b + 2), sr2lake3XBody (b + 9) (b + 10) (b + 11) sr2lake6PtE,
    sr2lake3FillBody (b + 4), sr2lake3XBody (b + 9) (b + 10) (b + 11) sr2lake3ToffE,
    sr2lake3FillBody (b + 6), sr2lake3XBody (b + 9) (b + 10) (b + 11) sr2lake6ClE,
    sr2lnkrexBody 6 5 (b + 9) (b + 10) (b + 11) sr2lake6EtE,
    sr2lnkrexBody 2 1 (b + 9) (b + 10) (b + 11) sr2lake6P17E,
    srDivNatBody, paPow2Body, srLog2Body]

/-- **The relocatable code** of the core. -/
def sr2lake6CoreCode (codeE : ℕ → ℕ → List Stmt) (codeW : ℕ → List Stmt) (b : ℕ) : List Stmt :=
  sr2lake6CoreBody b (codeE (b + 12) (b + 7)).length :: sr2lake6CoreFix b ++
    codeE (b + 12) (b + 7) ++ codeW (b + 12 + (codeE (b + 12) (b + 7)).length)

theorem sr2lake6CoreFix_length (b : ℕ) : (sr2lake6CoreFix b).length = 11 := rfl

theorem sr2lake6HdrEs_length : sr2lake6HdrEs.length = 53 := rfl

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
# W16(a) affine kind RAM, wEdges core: small lemmas (`ModSr2LayAffineKindRamEdCoreL`)

Prefix `sr2lake6`. A run of stores (`sr2lake6_sts`) and the power procedure (`sr2lake6_p17`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The memory after the stores of `vals` on `[H + k₀, H + k₀ + n)`. -/
def sr2lake6Wr (μ : ℕ → ℤ) (H k₀ n : ℕ) (vals : ℕ → ℤ) : ℕ → ℤ :=
  fun a => if H + k₀ ≤ a ∧ a < H + k₀ + n then vals (a - H) else μ a

set_option maxHeartbeats 1000000 in
/-- **A run of stores.** -/
theorem sr2lake6_sts {lim : Limits} {P : Program} {d : ℕ} (h : ℕ) {loc : ℕ → ℤ} {H c : ℕ}
    (hH : loc h = (H : ℤ)) (vals : ℕ → ℤ) (hsw : (lim.space : ℤ) ≤ lim.word) :
    ∀ (es : List Expr) (k₀ : ℕ) (μ : ℕ → ℤ) {Q : State → Prop},
    H + k₀ + es.length ≤ lim.space →
    (∀ μ'' i (hi : i < es.length), (es[i]).Safe lim ⟨loc, μ''⟩ ∧
      (es[i]).val ⟨loc, μ''⟩ = vals (k₀ + i) ∧ (es[i]).cost ≤ c) →
    Q ⟨loc, sr2lake6Wr μ H k₀ es.length vals⟩ →
    Ends lim P d (sr2lake6Sts h k₀ es) ⟨loc, μ⟩ (es.length * (c + 6)) Q
  | [], k₀, μ, Q, _, _, hQ => by
    refine Ends.skip ?_
    convert hQ using 2
    funext a
    unfold sr2lake6Wr
    rw [if_neg (by simp only [List.length_nil]; omega)]
  | e :: es, k₀, μ, Q, hS, hes, hQ => by
    simp only [List.length_cons] at hS hQ
    obtain ⟨hs0, hv0, hc0⟩ := hes μ 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hs0 hv0 hc0
    refine Ends.seq (c + 6) (es.length * (c + 6)) ?_ (by rw [List.length_cons]; ring_nf; omega)
    refine Ends.store ?_ hs0 ?_ ?_ ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, hH, true_and]
      refine ⟨by push_cast; omega, ?_⟩
      rw [abs_le]; constructor <;> push_cast <;> omega
    · simp only [Expr.val, Op.eval, hH, Limits.Addr]; constructor <;> push_cast <;> omega
    · simp only [Expr.cost]; omega
    have ha : ((v h +' k k₀).val ⟨loc, μ⟩).toNat = H + k₀ := by
      simp only [Expr.val, Op.eval, hH]; push_cast; omega
    rw [ha, hv0]
    refine sr2lake6_sts h hH vals hsw es (k₀ + 1) _ (by omega) (fun μ'' i hi => ?_) ?_
    · obtain ⟨a1, a2, a3⟩ := hes μ'' (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at a1 a2 a3
      exact ⟨a1, by rw [a2]; ring_nf, a3⟩
    · convert hQ using 2
      funext a
      unfold sr2lake6Wr
      by_cases h1 : a = H + k₀
      · subst h1
        rw [if_neg (by omega), Function.update_self, if_pos (by omega)]
        congr 1; omega
      · show (if H + (k₀ + 1) ≤ a ∧ a < H + (k₀ + 1) + es.length then vals (a - H) else
          Function.update μ (H + k₀) (vals k₀) a) = _
        rw [Function.update_of_ne h1]
        by_cases h2 : H + (k₀ + 1) ≤ a ∧ a < H + (k₀ + 1) + es.length
        · rw [if_pos h2, if_pos (by omega)]
        · rw [if_neg h2, if_neg (by omega)]

/-- The scratch of the power procedure. -/
def sr2lake6P17D : ℕ := 2 + sr2lnkrexDep sr2lake6P17E

/-- **The power procedure**: `[d, PB]` returns `17^d`, keeping the memory below `PB`. -/
theorem sr2lake6_p17 {lim : Limits} {P : Program} {dp p iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lnkrexBody 2 1 iDiv iPow iLog sr2lake6P17E))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {d PB : ℕ} {μ : ℕ → ℤ}
    (hsp : PB + sr2lake6P17D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hW : ((17 ^ d + d + 20 : ℕ) : ℤ) ≤ lim.word) (hd : dp < lim.depth) :
    Meets lim P p dp [(d : ℤ), (PB : ℤ)] μ (d * 75 + 100)
      (fun r μ' => r = ((17 ^ d : ℕ) : ℤ) ∧ ∀ a < PB, μ' a = μ a) := by
  set args : List ℤ := [(d : ℤ), (PB : ℤ)] with hargs
  have henv : args.map Int.toNat = [d, PB] := by simp [hargs]
  have hWn : ∀ x : ℕ, x ≤ 17 ^ d + d + 20 → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hG : Sr2lnkrexG lim.word lim.space PB sr2lake6P17D (sr2lnkrtEdIn PB args μ) sr2lake6P17E
      [d, PB] (17 ^ d) (10 + 15 + 30 + d * (10 + 50)) := by
    refine Sr2lnkrexG.red (k := .prod) (fun j => 17 ^ j) (Sr2lnkrexG.c (hWn 1 (by
      have := Nat.one_le_pow d 17 (by norm_num); omega)))
      (Sr2lnkrexG.v (by simp) (hWn _ (by simp; generalize 17 ^ d = t; omega)))
      (hWn _ (by simp; generalize 17 ^ d = t; omega)) (by simp) ?_
    intro j hj
    refine ⟨17, Sr2lnkrexG.c (hWn 17 (by generalize 17 ^ d = t; omega)), by simp [sr2lnkrexCmb, pow_succ], ?_⟩
    refine hWn _ ?_
    have := Nat.pow_le_pow_right (show 0 < 17 by norm_num) (show j + 1 ≤ d by omega)
    generalize 17 ^ d = t at *; generalize 17 ^ (j + 1) = t' at *; omega
  have hcall := sr2lnkrex_meets (lim := lim) (P := P) (dp := dp) (p := p) (na := 2) (pb := 1)
    (PB := PB) (D := sr2lake6P17D) (e := sr2lake6P17E) (args := args) (μ := μ) hp hdiv hpow hlog
    rfl (by omega) (by simp [hargs]) (by unfold sr2lake6P17D; omega) hsp hsw hd
    (by
      intro x hx
      simp only [hargs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> positivity)
    (by rw [henv]; exact hG.2.1)
  rw [henv, hG.1] at hcall
  exact hcall.mono (by
    have hT := hG.2.2
    omega) (fun _ _ h => h)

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
# W16(a) affine kind RAM, wEdges core: part 1 (`ModSr2LayAffineKindRamEdCoreS1`)

Prefix `sr2lake6`. **`sr2lake6_s1`**: the writer call and the layout constants. The locals after
part 1 are `sr2lake6L1 … ` (37 words).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The writer scratch start. -/
def sr2lake6SC (O EB : ℕ) : ℕ := O + 1 + 5 * EB

/-- The header start. -/
def sr2lake6B0 (numR nP O EB : ℕ) : ℕ := sr2lake6SC O EB + 19 * (numR * nP) + 64

/-- The point tables start. -/
def sr2lake6AP (numR nP O EB : ℕ) : ℕ := sr2lake6B0 numR nP O EB + 53

/-- The TOFF table start. -/
def sr2lake6AT (lay : Sr2lakLay) (numR nP O EB : ℕ) : ℕ :=
  sr2lake6AP numR nP O EB + numR * sr2lake4WT lay + nP + numR

/-- The class table start. -/
def sr2lake6CLS (lay : Sr2lakLay) (numR nP O EB : ℕ) : ℕ :=
  sr2lake6AT lay numR nP O EB + sr2lagNTb lay + 1

/-- **The locals after part 1.** -/
def sr2lake6L1 (lay : Sr2lakLay) (numR numJ nP BIN ROW LOFF POOL LAY CXP CKP REL OUTC O EB nE : ℕ) :
    List ℕ :=
  [numR, numJ, nP, BIN, ROW, LOFF, POOL, LAY, lay.nTy, CXP, CKP, REL, OUTC, O, EB,
    sr2lake6SC O EB, nE, sr2lake6B0 numR nP O EB, lay.dX, lay.dZ, lay.labS, lay.labT,
    lay.US, lay.OS, lay.FS, lay.UT, lay.OT, lay.FT, sr2lake4WT lay, 17 ^ lay.dX, 17 ^ lay.dZ,
    sr2lagNTb lay, sr2lake6AP numR nP O EB, sr2lake6AP numR nP O EB + numR * sr2lake4WT lay,
    sr2lake6AP numR nP O EB + numR * sr2lake4WT lay + nP, sr2lake6AT lay numR nP O EB,
    sr2lake6CLS lay numR nP O EB, REL + sr2lagNTb lay * sr2lake4WT lay]

theorem sr2lake6L1_length (lay : Sr2lakLay)
    (numR numJ nP BIN ROW LOFF POOL LAY CXP CKP REL OUTC O EB nE : ℕ) :
    (sr2lake6L1 lay numR numJ nP BIN ROW LOFF POOL LAY CXP CKP REL OUTC O EB nE).length = 38 :=
  rfl

theorem sr2lake6_pre_le (a b e f : ℕ) (he : 1 ≤ e) (hf : 1 ≤ f) :
    a * b ≤ a * b * a * b * e * f ∧ a * b * a ≤ a * b * a * b * e * f ∧
      a * b * a * b ≤ a * b * a * b * e * f ∧ a * b * a * b * e ≤ a * b * a * b * e * f := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have h1 : a * b ≤ a * b * a := Nat.le_mul_of_pos_right _ ha
  have h2 : a * b * a ≤ a * b * a * b := Nat.le_mul_of_pos_right _ hb
  have h3 : a * b * a * b ≤ a * b * a * b * e := Nat.le_mul_of_pos_right _ he
  have h4 : a * b * a * b * e ≤ a * b * a * b * e * f := Nat.le_mul_of_pos_right _ hf
  omega


theorem sr2lake6_toNat_add (a e : ℕ) : ((a : ℤ) + (e : ℤ)).toNat = a + e := by
  rw [← Nat.cast_add, Int.toNat_natCast]

section S1h

variable {lim : Limits} {P : Program} {d : ℕ}

private theorem sr2lake6_ab {x y : ℕ} (h : x ≤ y) (hy : y ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) : |((x : ℕ) : ℤ)| ≤ lim.word := by
  rw [abs_of_nonneg (Int.natCast_nonneg x)]
  exact le_trans (Int.ofNat_le.2 (Nat.le_trans h hy)) hsw

private theorem sr2lake6_cw {x y : ℕ} (h : x ≤ y) (hy : y ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) : ((x : ℕ) : ℤ) ≤ lim.word :=
  le_trans (Int.ofNat_le.2 (Nat.le_trans h hy)) hsw

private theorem sr2lake6_aw {x : ℕ} (h : ((x : ℕ) : ℤ) ≤ lim.word) : |((x : ℕ) : ℤ)| ≤ lim.word := by
  rw [abs_of_nonneg (Int.natCast_nonneg x)]; exact h

private theorem sr2lake6_gv {σ : State} {e : Expr} {z : ℤ} (hs : e.Safe lim σ)
    (hv : e.val σ = z) : e.Gives lim σ z := ⟨hs, hv⟩

/-- A load `M (v 7 + e)` of the layout record. -/
private theorem sr2lake6_ld {σ : State} {LAY O e : ℕ} {z : ℤ} (h7 : σ.loc 7 = (LAY : ℤ))
    (he : e < 28) (hLO : LAY + 28 ≤ O) (hOs : O ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hc : ((e : ℕ) : ℤ) ≤ lim.word) (hm : σ.mem (LAY + e) = z) : (M (v 7 +' k e)).Gives lim σ z :=
  have hl : LAY + e < lim.space :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left he LAY) (Nat.le_trans hLO hOs)
  RamLib.gives_load (p := LAY + e) (RamLib.gives_add (z := ((LAY + e : ℕ) : ℤ))
    (RamLib.gives_var h7) ⟨hc, rfl⟩ rfl (sr2lake6_ab (Nat.le_of_lt hl) le_rfl hsw)) hl hm

/-- A call whose result is known, with a fact about the memory. -/
private theorem sr2lake6_cW {p x : ℕ} {args : List Expr} {vals : List ℤ} {T' T : ℕ} {l : List ℤ}
    {μ : ℕ → ℤ} {s : Stmt} {Q : State → Prop} {RW : ℤ → (ℕ → ℤ) → Prop} {z : ℤ}
    {X : (ℕ → ℤ) → Prop} (hp : Meets lim P p (d + 1) vals μ T' RW) (hd : d < lim.depth)
    (ha : (∀ e ∈ args, e.Safe lim ⟨frame l, μ⟩) ∧ args.map (·.val ⟨frame l, μ⟩) = vals)
    (hR : ∀ r μ1, RW r μ1 → r = z ∧ X μ1)
    (h : ∀ μ1, RW z μ1 → X μ1 → Ends lim P d s ⟨frame (setLocal l x z), μ1⟩ T Q) :
    Ends lim P d (.call p args x ;; s) ⟨frame l, μ⟩ ((args.map Expr.cost).sum + 2 + T' + T) Q :=
  RamLib.Ends.listCall hp hd ha fun r μ1 h1 => by
    obtain ⟨rfl, hX⟩ := hR r μ1 h1; exact h μ1 h1 hX

/-- Arguments that are locals. -/
private theorem sr2lake6_va {σ : State} (xs : List ℕ) {vals : List ℤ}
    (hv : (xs.map Expr.var).map (·.val σ) = vals) :
    (∀ e ∈ xs.map Expr.var, e.Safe lim σ) ∧ (xs.map Expr.var).map (·.val σ) = vals :=
  ⟨fun e he => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 he; trivial, hv⟩

end S1h

private theorem sr2lake6_fm : ∀ (L : List ℕ) (i : ℕ),
    frame (L.map (Nat.cast : ℕ → ℤ)) i = ((L.getD i 0 : ℕ) : ℤ)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: L, i + 1 => sr2lake6_fm L i

private theorem sr2lake6_tm (TW a c : ℕ) :
    7 + 1 + (9 + 2 + TW + (9 + 1 + (4 + 1 + (4 + 1 + (4 + 1 + (4 + 1 + (4 + 1 + (4 + 1 + (4 + 1 +
      (4 + 1 + (4 + 1 + (4 + 1 + (3 + 1 + (2 + 2 + (a + 100) + (2 + 2 + (c + 100) + (11 + 1 +
      (3 + 1 + (5 + 1 + (3 + 1 + (3 + 1 + (5 + 1 + (5 + 1)))))))))))))))))))))) ≤
      TW + 2 * (a + c + 100) + 1000 := by
  omega

private theorem sr2lake6_x1 (a b c e : ℕ) : a + c + 20 ≤ a + b + c + e + 20 := by omega
private theorem sr2lake6_x2 (a b c e : ℕ) : b + e + 20 ≤ a + b + c + e + 20 := by omega

/-- **Part 1.** -/
theorem sr2lake6_s1 {lim : Limits} {P : Program} {d b LE iDiv iPow iLog : ℕ}
    (hp17 : P[b + 8]? = some (sr2lnkrexBody 2 1 iDiv iPow iLog sr2lake6P17E))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (lay : Sr2lakLay)
    {numR numJ nP BIN ROW LOFF POOL LAY CXP CKP REL OUTC O EB nE TW : ℕ} {μ : ℕ → ℤ}
    {RW : ℤ → (ℕ → ℤ) → Prop}
    (hWr : Meets lim P (b + 12 + LE) (d + 1)
      [(numR : ℤ), (numJ : ℤ), (nP : ℤ), (BIN : ℤ), (ROW : ℤ), (LOFF : ℤ), (POOL : ℤ),
        (O : ℤ), (sr2lake6SC O EB : ℤ)] μ TW RW)
    (hRW : ∀ r μ1, RW r μ1 → r = (nE : ℤ) ∧ ∀ a < O, μ1 a = μ a)
    (hLAY : ∀ e < 28, μ (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ)) (hLO : LAY + 28 ≤ O)
    (hsp : sr2lake6CLS lay numR nP O EB + sr2lake6P17D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hX : ((17 ^ lay.dX + 17 ^ lay.dZ + lay.dX + lay.dZ + 20 : ℕ) : ℤ) ≤ lim.word)
    (hRP : numR * nP ≤ O)
    (hWT : ((sr2lake4WT lay : ℕ) : ℤ) ≤ lim.word)
    (hREL : REL + sr2lagNTb lay * sr2lake4WT lay ≤ O)
    {Q : State → Prop}
    (hQ : ∀ μ1 μ2 : ℕ → ℤ, RW nE μ1 → (∀ a < sr2lake6B0 numR nP O EB, μ2 a = μ1 a) →
      ∀ loc : ℕ → ℤ, (∀ i < 38, loc i =
        (((sr2lake6L1 lay numR numJ nP BIN ROW LOFF POOL LAY CXP CKP REL OUTC O EB nE).getD i 0 : ℕ)
          : ℤ)) → Q ⟨loc, μ2⟩) :
    Ends lim P d (sr2lake6CoreS1 b LE)
      ⟨frame (sr2lake6CoreArgs numR numJ nP BIN ROW LOFF POOL LAY lay.nTy CXP CKP REL OUTC O EB), μ⟩
      (TW + 2 * (lay.dX * 75 + lay.dZ * 75 + 100) + 1000) Q := by
  -- bounds below the class table
  have hCs : sr2lake6CLS lay numR nP O EB ≤ lim.space := Nat.le_trans (Nat.le_add_right _ _) hsp
  have hN1 : sr2lake6AT lay numR nP O EB + sr2lagNTb lay ≤ sr2lake6CLS lay numR nP O EB :=
    Nat.le_add_right _ 1
  have hAT : sr2lake6AT lay numR nP O EB ≤ sr2lake6CLS lay numR nP O EB :=
    Nat.le_trans (Nat.le_add_right _ _) hN1
  have hNT : sr2lagNTb lay ≤ sr2lake6CLS lay numR nP O EB := Nat.le_trans (Nat.le_add_left _ _) hN1
  have h34 : sr2lake6AP numR nP O EB + numR * sr2lake4WT lay + nP ≤ sr2lake6CLS lay numR nP O EB :=
    Nat.le_trans (Nat.le_add_right _ numR) hAT
  have h33 : sr2lake6AP numR nP O EB + numR * sr2lake4WT lay ≤ sr2lake6CLS lay numR nP O EB :=
    Nat.le_trans (Nat.le_add_right _ nP) h34
  have hAP : sr2lake6AP numR nP O EB ≤ sr2lake6CLS lay numR nP O EB :=
    Nat.le_trans (Nat.le_add_right _ _) h33
  have hRW' : numR * sr2lake4WT lay ≤ sr2lake6CLS lay numR nP O EB :=
    Nat.le_trans (Nat.le_add_left _ _) h33
  have hB0 : sr2lake6B0 numR nP O EB ≤ sr2lake6CLS lay numR nP O EB :=
    Nat.le_trans (Nat.le_add_right _ 53) hAP
  have h17a : sr2lake6SC O EB + 19 * (numR * nP) ≤ sr2lake6CLS lay numR nP O EB :=
    Nat.le_trans (Nat.le_add_right _ 64) hB0
  have hSC : sr2lake6SC O EB ≤ sr2lake6CLS lay numR nP O EB := Nat.le_trans (Nat.le_add_right _ _) h17a
  have h19 : 19 * (numR * nP) ≤ sr2lake6CLS lay numR nP O EB := Nat.le_trans (Nat.le_add_left _ _) h17a
  have hO1 : O + 1 ≤ sr2lake6CLS lay numR nP O EB := Nat.le_trans (Nat.le_add_right _ _) hSC
  have h5E : 5 * EB ≤ sr2lake6CLS lay numR nP O EB := Nat.le_trans (Nat.le_add_left _ _) hSC
  have hO : O ≤ sr2lake6CLS lay numR nP O EB := Nat.le_trans (Nat.le_add_right O 1) hO1
  have hOs : O ≤ lim.space := Nat.le_trans hO hCs
  have h64 : 64 ≤ sr2lake6CLS lay numR nP O EB := Nat.le_trans (Nat.le_add_left 64 _) hB0
  have hk : ∀ c ≤ 64, ((c : ℕ) : ℤ) ≤ lim.word := fun c hc => sr2lake6_cw (Nat.le_trans hc h64) hCs hsw
  have hRP2 : numR * nP ≤ sr2lake6CLS lay numR nP O EB := Nat.le_trans hRP hO
  have hNW : sr2lagNTb lay * sr2lake4WT lay ≤ sr2lake6CLS lay numR nP O EB :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_left _ REL) hREL) hO
  have hRL : REL + sr2lagNTb lay * sr2lake4WT lay ≤ sr2lake6CLS lay numR nP O EB :=
    Nat.le_trans hREL hO
  have q := sr2lake6_pre_le lay.labS lay.labT (17 ^ lay.dX) (17 ^ lay.dZ)
    (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide))
  have hB0s : sr2lake6B0 numR nP O EB + sr2lake6P17D ≤ lim.space :=
    Nat.le_trans (Nat.add_le_add_right hB0 _) hsp
  have hd0 : d < lim.depth := Nat.lt_of_succ_lt hd
  ram_light_begin
  -- the writer
  ram_refine RamLib.Ends.listSet ((sr2lake6SC O EB : ℕ) : ℤ)
    (sr2lake6_gv ⟨⟨trivial, hk 1 (by decide), sr2lake6_ab (x := O + 1) hO1 hCs hsw⟩,
      ⟨hk 5 (by decide), trivial, sr2lake6_ab (x := 5 * EB) h5E hCs hsw⟩,
      sr2lake6_ab (x := O + 1 + 5 * EB) hSC hCs hsw⟩ rfl) ?_
  ram_refine sr2lake6_cW hWr hd0 (sr2lake6_va [0, 1, 2, 3, 4, 5, 6, 13, 15] rfl) hRW
    (fun μ1 hR hμ1 => ?_)
  have hL : ∀ e < 28, μ1 (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) := fun e he =>
    (hμ1 _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left he LAY) hLO)).trans (hLAY e he)
  ram_refine RamLib.Ends.listSet ((sr2lake6B0 numR nP O EB : ℕ) : ℤ)
    (sr2lake6_gv ⟨⟨trivial, ⟨hk 19 (by decide), ⟨trivial, trivial,
      sr2lake6_ab (x := numR * nP) hRP2 hCs hsw⟩, sr2lake6_ab (x := 19 * (numR * nP)) h19 hCs hsw⟩,
      sr2lake6_ab (x := sr2lake6SC O EB + 19 * (numR * nP)) h17a hCs hsw⟩, hk 64 (by decide),
      sr2lake6_ab (x := sr2lake6B0 numR nP O EB) hB0 hCs hsw⟩ rfl) ?_
  -- the layout record
  ram_refine RamLib.Ends.listSet ((lay.dX : ℕ) : ℤ)
    (sr2lake6_ld rfl (by decide) hLO hOs hsw (hk 1 (by decide)) (hL 1 (by decide))) ?_
  ram_refine RamLib.Ends.listSet ((lay.dZ : ℕ) : ℤ)
    (sr2lake6_ld rfl (by decide) hLO hOs hsw (hk 2 (by decide)) (hL 2 (by decide))) ?_
  ram_refine RamLib.Ends.listSet ((lay.labS : ℕ) : ℤ)
    (sr2lake6_ld rfl (by decide) hLO hOs hsw (hk 18 (by decide)) (hL 18 (by decide))) ?_
  ram_refine RamLib.Ends.listSet ((lay.labT : ℕ) : ℤ)
    (sr2lake6_ld rfl (by decide) hLO hOs hsw (hk 19 (by decide)) (hL 19 (by decide))) ?_
  ram_refine RamLib.Ends.listSet ((lay.US : ℕ) : ℤ)
    (sr2lake6_ld rfl (by decide) hLO hOs hsw (hk 21 (by decide)) (hL 21 (by decide))) ?_
  ram_refine RamLib.Ends.listSet ((lay.OS : ℕ) : ℤ)
    (sr2lake6_ld rfl (by decide) hLO hOs hsw (hk 22 (by decide)) (hL 22 (by decide))) ?_
  ram_refine RamLib.Ends.listSet ((lay.FS : ℕ) : ℤ)
    (sr2lake6_ld rfl (by decide) hLO hOs hsw (hk 23 (by decide)) (hL 23 (by decide))) ?_
  ram_refine RamLib.Ends.listSet ((lay.UT : ℕ) : ℤ)
    (sr2lake6_ld rfl (by decide) hLO hOs hsw (hk 24 (by decide)) (hL 24 (by decide))) ?_
  ram_refine RamLib.Ends.listSet ((lay.OT : ℕ) : ℤ)
    (sr2lake6_ld rfl (by decide) hLO hOs hsw (hk 25 (by decide)) (hL 25 (by decide))) ?_
  ram_refine RamLib.Ends.listSet ((lay.FT : ℕ) : ℤ)
    (sr2lake6_ld rfl (by decide) hLO hOs hsw (hk 26 (by decide)) (hL 26 (by decide))) ?_
  ram_refine RamLib.Ends.listSet ((sr2lake4WT lay : ℕ) : ℤ)
    (sr2lake6_gv ⟨trivial, trivial, sr2lake6_aw hWT⟩ rfl) ?_
  -- the powers of 17
  ram_refine sr2lake6_cW (sr2lake6_p17 hp17 hdiv hpow hlog hB0s hsw
    (le_trans (Int.ofNat_le.2 (sr2lake6_x1 _ _ _ _)) hX) hd) hd0 (sr2lake6_va [18, 17] rfl)
    (fun _ _ h => h) (fun μ2 _ hk2 => ?_)
  ram_refine sr2lake6_cW (sr2lake6_p17 hp17 hdiv hpow hlog hB0s hsw
    (le_trans (Int.ofNat_le.2 (sr2lake6_x2 _ _ _ _)) hX) hd) hd0 (sr2lake6_va [19, 17] rfl)
    (fun _ _ h => h) (fun μ3 _ hk3 => ?_)
  -- the table starts
  ram_refine RamLib.Ends.listSet ((sr2lagNTb lay : ℕ) : ℤ)
    (sr2lake6_gv ⟨⟨⟨⟨⟨trivial, trivial, sr2lake6_ab (Nat.le_trans q.1 hNT) hCs hsw⟩, trivial,
      sr2lake6_ab (Nat.le_trans q.2.1 hNT) hCs hsw⟩, trivial,
      sr2lake6_ab (Nat.le_trans q.2.2.1 hNT) hCs hsw⟩, trivial,
      sr2lake6_ab (Nat.le_trans q.2.2.2 hNT) hCs hsw⟩, trivial,
      sr2lake6_ab (x := sr2lagNTb lay) hNT hCs hsw⟩ rfl) ?_
  ram_refine RamLib.Ends.listSet ((sr2lake6AP numR nP O EB : ℕ) : ℤ)
    (sr2lake6_gv ⟨trivial, hk 53 (by decide), sr2lake6_ab (x := sr2lake6AP numR nP O EB) hAP hCs hsw⟩
      rfl) ?_
  ram_refine RamLib.Ends.listSet ((sr2lake6AP numR nP O EB + numR * sr2lake4WT lay : ℕ) : ℤ)
    (sr2lake6_gv ⟨trivial, ⟨trivial, trivial, sr2lake6_ab (x := numR * sr2lake4WT lay) hRW' hCs hsw⟩,
      sr2lake6_ab (x := sr2lake6AP numR nP O EB + numR * sr2lake4WT lay) h33 hCs hsw⟩ rfl) ?_
  ram_refine RamLib.Ends.listSet ((sr2lake6AP numR nP O EB + numR * sr2lake4WT lay + nP : ℕ) : ℤ)
    (sr2lake6_gv ⟨trivial, trivial,
      sr2lake6_ab (x := sr2lake6AP numR nP O EB + numR * sr2lake4WT lay + nP) h34 hCs hsw⟩ rfl) ?_
  ram_refine RamLib.Ends.listSet ((sr2lake6AT lay numR nP O EB : ℕ) : ℤ)
    (sr2lake6_gv ⟨trivial, trivial, sr2lake6_ab (x := sr2lake6AT lay numR nP O EB) hAT hCs hsw⟩
      rfl) ?_
  ram_refine RamLib.Ends.listSet ((sr2lake6CLS lay numR nP O EB : ℕ) : ℤ)
    (sr2lake6_gv ⟨⟨trivial, trivial,
      sr2lake6_ab (x := sr2lake6AT lay numR nP O EB + sr2lagNTb lay) hN1 hCs hsw⟩, hk 1 (by decide),
      sr2lake6_ab (x := sr2lake6CLS lay numR nP O EB) le_rfl hCs hsw⟩ rfl) ?_
  ram_refine RamLib.Ends.listSetLast ((REL + sr2lagNTb lay * sr2lake4WT lay : ℕ) : ℤ)
    (sr2lake6_gv ⟨trivial, ⟨trivial, trivial,
      sr2lake6_ab (x := sr2lagNTb lay * sr2lake4WT lay) hNW hCs hsw⟩,
      sr2lake6_ab (x := REL + sr2lagNTb lay * sr2lake4WT lay) hRL hCs hsw⟩ rfl)
    (hQ μ1 μ3 hR (fun a ha => (hk3 a ha).trans (hk2 a ha)) _ fun i _ => sr2lake6_fm
      (sr2lake6L1 lay numR numJ nP BIN ROW LOFF POOL LAY CXP CKP REL OUTC O EB nE) i)
  exact sr2lake6_tm _ _ _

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
# W16(a) affine kind RAM, wEdges core: the header stores (`ModSr2LayAffineKindRamEdCoreS2a`)

Prefix `sr2lake6`. **`sr2lake6_hdr`**: the 53 stores `sr2lake6Sts 17 0 sr2lake6HdrEs` write
`sr2lake6HV … 0` at `B0`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The header values** at `B0` (word 20, the class header `T`, is `tN`). -/
def sr2lake6HV (lay : Sr2lakLay) (numR nP POOL CXP CKP REL AP tN : ℕ) : List ℕ :=
  sr2lake6PH lay numR nP ++
    sr2lake3ToffH lay REL (AP + numR * sr2lake4WT lay + nP + numR) ++
    [AP + numR * sr2lake4WT lay + nP + numR, sr2lagNTb lay, tN, 1 + lay.nTy, REL, sr2lake4WT lay,
      REL + sr2lagNTb lay * sr2lake4WT lay, lay.labS, lay.labT, 17 ^ lay.dX, 17 ^ lay.dZ] ++
    sr2lake6Hd lay numR nP POOL AP (AP + numR * sr2lake4WT lay)
      (AP + numR * sr2lake4WT lay + nP) CXP CKP REL (AP + numR * sr2lake4WT lay + nP + numR)


set_option maxHeartbeats 16000000 in
/-- **The header stores.** -/
theorem sr2lake6_hdr {lim : Limits} {P : Program} {d : ℕ} (lay : Sr2lakLay)
    {numR numJ nP BIN ROW LOFF POOL LAY CXP CKP REL OUTC O EB nE : ℕ} {loc μ : ℕ → ℤ}
    (hl : ∀ i < 38, loc i =
      (((sr2lake6L1 lay numR numJ nP BIN ROW LOFF POOL LAY CXP CKP REL OUTC O EB nE).getD i 0 : ℕ)
        : ℤ))
    (hS : sr2lake6B0 numR nP O EB + 53 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hHW : ∀ i < 53, (((sr2lake6HV lay numR nP POOL CXP CKP REL
      (sr2lake6AP numR nP O EB) 0).getD i 0 : ℕ) : ℤ) ≤ lim.word)
    {Q : State → Prop}
    (hQ : Q ⟨loc, sr2lake6Wr μ (sr2lake6B0 numR nP O EB) 0 53 fun i =>
      (((sr2lake6HV lay numR nP POOL CXP CKP REL (sr2lake6AP numR nP O EB) 0).getD i 0 : ℕ) : ℤ)⟩) :
    Ends lim P d (sr2lake6Sts 17 0 sr2lake6HdrEs) ⟨loc, μ⟩ (53 * (12 + 6)) Q := by
  have l17 : loc 17 = ((sr2lake6B0 numR nP O EB : ℕ) : ℤ) := hl 17 (by norm_num)
  refine sr2lake6_sts (c := 12) 17 l17 _ hsw sr2lake6HdrEs 0 μ
    (by rw [sr2lake6HdrEs_length]; simpa using hS) ?_ hQ
  intro μ'' i hi
  rw [sr2lake6HdrEs_length] at hi
  have hb := hHW i hi
  have l0 := hl 0 (by norm_num); have l2 := hl 2 (by norm_num); have l6 := hl 6 (by norm_num)
  have l8 := hl 8 (by norm_num); have l9 := hl 9 (by norm_num); have l10 := hl 10 (by norm_num)
  have l11 := hl 11 (by norm_num); have l18 := hl 18 (by norm_num)
  have l19 := hl 19 (by norm_num); have l20 := hl 20 (by norm_num)
  have l21 := hl 21 (by norm_num); have l22 := hl 22 (by norm_num)
  have l23 := hl 23 (by norm_num); have l24 := hl 24 (by norm_num)
  have l25 := hl 25 (by norm_num); have l26 := hl 26 (by norm_num)
  have l27 := hl 27 (by norm_num); have l28 := hl 28 (by norm_num)
  have l29 := hl 29 (by norm_num); have l30 := hl 30 (by norm_num)
  have l31 := hl 31 (by norm_num); have l32 := hl 32 (by norm_num)
  have l33 := hl 33 (by norm_num); have l34 := hl 34 (by norm_num)
  have l35 := hl 35 (by norm_num); have l37 := hl 37 (by norm_num)
  simp only [sr2lake6L1, List.getD_cons_succ, List.getD_cons_zero] at l0 l2 l6 l8 l9 l10 l11 l18
  simp only [sr2lake6L1, List.getD_cons_succ, List.getD_cons_zero] at l19 l20 l21 l22 l23 l24 l25
  simp only [sr2lake6L1, List.getD_cons_succ, List.getD_cons_zero] at l26 l27 l28 l29 l30 l31 l32
  simp only [sr2lake6L1, List.getD_cons_succ, List.getD_cons_zero] at l33 l34 l35 l37
  interval_cases i <;>
    simp only [sr2lake6HV, sr2lake6PH, sr2lake3ToffH, sr2lake6Hd, List.cons_append,
      List.nil_append, List.getD_cons_succ, List.getD_cons_zero] at hb <;>
    simp only [sr2lake6HdrEs, List.getElem_cons_succ, List.getElem_cons_zero, Expr.Safe,
      Expr.val, Expr.cost, Op.eval, abs_le, true_and, l0, l2, l6, l8, l9, l10, l11, l18, l19, l20,
      l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, l31, l32, l33, l34, l35, l37, sr2lake6HV,
      sr2lake6PH, sr2lake3ToffH, sr2lake6Hd, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, Nat.cast_zero, Nat.zero_add] <;>
    push_cast at hb ⊢ <;>
    constructorm* _ ∧ _ <;> first | trivial | omega | ring1 | positivity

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
# W16(a) affine kind RAM, wEdges core: memory lemmas (`ModSr2LayAffineKindRamEdCoreM`)

Prefix `sr2lake6`. Congruence of the table predicates (`sr2lake6_relAt_congr`,
`sr2lake6_ptAt_congr`, `sr2lake6_clsAt_congr`, `sr2lake6_etIn_congr`) and the header reads
(`sr2lake6_hv_ph` …).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lake6_relAt_congr {μ ν : ℕ → ℤ} {lay : Sr2lakLay} {φ : Sr2lakDig lay} {REL : ℕ}
    (hr : Sr2lake4RelAt μ REL φ)
    (h : ∀ a, REL ≤ a → a < sr2lake4RelEnd lay REL → ν a = μ a) : Sr2lake4RelAt ν REL φ := by
  obtain ⟨h1, h2⟩ := hr
  unfold sr2lake4RelEnd at h
  refine ⟨fun c hc k hk => ?_, fun k hk => ?_⟩
  · have := sr2lake6_idx hc hk
    rw [h _ (by omega) (by omega)]; exact h1 c hc k hk
  · rw [h _ (by omega) (by omega)]; exact h2 k hk

theorem sr2lake6_ptAt_congr {μ ν : ℕ → ℤ} {lay : Sr2lakLay} {numR nP RB : ℕ}
    (hp : Sr2lake4PtAt μ lay numR nP RB (RB + numR * sr2lake4WT lay)
      (RB + numR * sr2lake4WT lay + nP))
    (h : ∀ a, RB ≤ a → a < RB + numR * sr2lake4WT lay + nP + numR → ν a = μ a) :
    Sr2lake4PtAt ν lay numR nP RB (RB + numR * sr2lake4WT lay)
      (RB + numR * sr2lake4WT lay + nP) := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨fun v hv k hk => ?_, fun a ha => ?_, fun v hv => ?_⟩
  · have := sr2lake6_idx hv hk
    rw [h _ (by omega) (by omega)]; exact h1 v hv k hk
  · rw [h _ (by omega) (by omega)]; exact h2 a ha
  · rw [h _ (by omega) (by omega)]; exact h3 v hv


/-- `Sr2lake6EtIn` only reads outside `[O, SC)` when its tables are outside. -/
theorem sr2lake6_etIn_congr {W : ℤ} {S PB : ℕ} {μ ν : ℕ → ℤ} {lay : Sr2lakLay}
    {φ : Sr2lakDig lay} {numR numJ nP : ℕ} {π : Fin numJ → Fin nP}
    {POOL RB LS LT CXP CKP REL TOFF O SC : ℕ}
    (I : Sr2lake6EtIn W S PB μ φ numR π POOL RB LS LT CXP CKP REL TOFF)
    (hO1 : POOL + numJ ≤ O) (hO2 : CXP + numR * nP * lay.dX ≤ O)
    (hO3 : CKP + numR * nP * lay.dZ ≤ O) (hO4 : sr2lake4RelEnd lay REL ≤ O)
    (hS1 : SC ≤ RB) (hS2 : SC ≤ LS) (hS3 : SC ≤ LT) (hS4 : SC ≤ TOFF)
    (h : ∀ a < PB, (a < O ∨ SC ≤ a) → ν a = μ a) :
    Sr2lake6EtIn W S PB ν φ numR π POOL RB LS LT CXP CKP REL TOFF := by
  obtain ⟨hpool, ⟨hRB, hLS, hLT⟩, hcx, hck, ⟨hrel, hgt⟩, htoff, hrelW, ePOOL, eRB, eLS, eLT, eCX,
    eCK, eREL, eTOFF, ePt, hPS, hSW⟩ := I
  unfold sr2lake4RelEnd at eREL hO4
  refine ⟨fun j => ?_, ⟨fun v hv k hk => ?_, fun a ha => ?_, fun v hv => ?_⟩, fun v a i => ?_,
    fun v a i => ?_, ⟨fun c hc k hk => ?_, fun k hk => ?_⟩, fun c hc => ?_, hrelW, ePOOL, eRB, eLS,
    eLT, eCX, eCK, (by unfold sr2lake4RelEnd; omega), eTOFF, ePt, hPS, hSW⟩
  · rw [h _ (by have := j.isLt; omega) (Or.inl (by have := j.isLt; omega))]; exact hpool j
  · have := sr2lake6_idx hv hk
    rw [h _ (by omega) (Or.inr (by omega))]; exact hRB v hv k hk
  · rw [h _ (by omega) (Or.inr (by omega))]; exact hLS a ha
  · rw [h _ (by omega) (Or.inr (by omega))]; exact hLT v hv
  · have := sr2lake6_idx (sr2lake6_idx v.isLt a.isLt) i.isLt
    rw [h _ (by omega) (Or.inl (by omega))]; exact hcx v a i
  · have := sr2lake6_idx (sr2lake6_idx v.isLt a.isLt) i.isLt
    rw [h _ (by omega) (Or.inl (by omega))]; exact hck v a i
  · have := sr2lake6_idx hc hk
    rw [h _ (by omega) (Or.inl (by omega))]; exact hrel c hc k hk
  · rw [h _ (by omega) (Or.inl (by omega))]; exact hgt k hk
  · rw [h _ (by omega) (Or.inr (by omega))]; exact htoff c hc

section HV

variable (lay : Sr2lakLay) (numR nP POOL CXP CKP REL AP tN : ℕ)

theorem sr2lake6_hv_ph {s : ℕ} (hs : s < 11) :
    (sr2lake6HV lay numR nP POOL CXP CKP REL AP tN).getD s 0 =
      (sr2lake6PH lay numR nP).getD s 0 := by
  interval_cases s <;> rfl

theorem sr2lake6_hv_toff {s : ℕ} (hs : s < 7) :
    (sr2lake6HV lay numR nP POOL CXP CKP REL AP tN).getD (11 + s) 0 =
      (sr2lake3ToffH lay REL (AP + numR * sr2lake4WT lay + nP + numR)).getD s 0 := by
  interval_cases s <;> rfl

theorem sr2lake6_hv_ch {φ : Sr2lakDig lay} (hT : tN = sr2lake4Toff φ (sr2lagNTb lay)) {s : ℕ}
    (hs : s < 11) :
    (sr2lake6HV lay numR nP POOL CXP CKP REL AP tN).getD (18 + s) 0 =
      (sr2lake6CH φ (AP + numR * sr2lake4WT lay + nP + numR) REL).getD s 0 := by
  subst hT; interval_cases s <;> rfl

theorem sr2lake6_hv_hd {s : ℕ} (hs : s < 24) :
    (sr2lake6HV lay numR nP POOL CXP CKP REL AP tN).getD (29 + s) 0 =
      (sr2lake6Hd lay numR nP POOL AP (AP + numR * sr2lake4WT lay)
        (AP + numR * sr2lake4WT lay + nP) CXP CKP REL
        (AP + numR * sr2lake4WT lay + nP + numR)).getD s 0 := by
  interval_cases s <;> rfl

theorem sr2lake6_hv_ne {s : ℕ} (hs : s ≠ 20) (t t' : ℕ) :
    (sr2lake6HV lay numR nP POOL CXP CKP REL AP t).getD s 0 =
      (sr2lake6HV lay numR nP POOL CXP CKP REL AP t').getD s 0 := by
  unfold sr2lake6HV
  simp only [List.append_assoc, List.cons_append]
  rcases s with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | s
  all_goals first | rfl | omega

theorem sr2lake6_hv_20 :
    (sr2lake6HV lay numR nP POOL CXP CKP REL AP tN).getD 20 0 = tN := rfl

end HV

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
# W16(a) affine kind RAM, wEdges core: part 2 (`ModSr2LayAffineKindRamEdCoreS2`)

Prefix `sr2lake6`. **`sr2lake6_s2b`**: after the header stores, the point fill, TOFF, the read of
`T = TOFF[NTb]` into the class header, and the class fill.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The end of the class table. -/
def sr2lake6CEnd (lay : Sr2lakLay) (φ : Sr2lakDig lay) (numR nP O EB : ℕ) : ℕ :=
  sr2lake6CLS lay numR nP O EB + sr2lake6ClN φ

/-- **The locals after part 2.** -/
def sr2lake6L2 (lay : Sr2lakLay) (φ : Sr2lakDig lay)
    (numR numJ nP BIN ROW LOFF POOL LAY CXP CKP REL OUTC O EB nE : ℕ) : List ℕ :=
  sr2lake6L1 lay numR numJ nP BIN ROW LOFF POOL LAY CXP CKP REL OUTC O EB nE ++
    [0, sr2lake4Toff φ (sr2lagNTb lay), sr2lake6CEnd lay φ numR nP O EB]

set_option maxHeartbeats 16000000 in
/-- **Part 2 after the stores.** -/
theorem sr2lake6_s2b {lim : Limits} {P : Program} {d b : ℕ}
    (hp1 : P[b + 1]? = some (sr2lake3FillBody (b + 2)))
    (hq1 : P[b + 2]? = some (sr2lake3XBody (b + 9) (b + 10) (b + 11) sr2lake6PtE))
    (hp3 : P[b + 3]? = some (sr2lake3FillBody (b + 4)))
    (hq3 : P[b + 4]? = some (sr2lake3XBody (b + 9) (b + 10) (b + 11) sr2lake3ToffE))
    (hp5 : P[b + 5]? = some (sr2lake3FillBody (b + 6)))
    (hq5 : P[b + 6]? = some (sr2lake3XBody (b + 9) (b + 10) (b + 11) sr2lake6ClE))
    (hdiv : P[b + 9]? = some srDivNatBody) (hpow : P[b + 10]? = some paPow2Body)
    (hlog : P[b + 11]? = some srLog2Body) (lay : Sr2lakLay) (φ : Sr2lakDig lay)
    {numR numJ nP BIN ROW LOFF POOL LAY CXP CKP REL OUTC O EB nE : ℕ} {loc μ : ℕ → ℤ}
    (hl : ∀ i < 38, loc i =
      (((sr2lake6L1 lay numR numJ nP BIN ROW LOFF POOL LAY CXP CKP REL OUTC O EB nE).getD i 0 : ℕ)
        : ℤ))
    (hHd : ∀ s < 53, μ (sr2lake6B0 numR nP O EB + s) =
      (((sr2lake6HV lay numR nP POOL CXP CKP REL (sr2lake6AP numR nP O EB) 0).getD s 0 : ℕ) : ℤ))
    (hRel : Sr2lake4RelAt μ REL φ) (hRE : sr2lake4RelEnd lay REL ≤ O)
    (hsp : sr2lake6CEnd lay φ numR nP O EB + (sr2lake6PtD + sr2lake3ToffD + sr2lake6ClD) ≤
      lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hWpt : ((16 * (2 * sr2lake6PX lay numR nP + 4) : ℕ) : ℤ) ≤ lim.word)
    (hWto : ((sr2lake3ToffB lay lim.space : ℕ) : ℤ) ≤ lim.word)
    (hrelW : ∀ c < sr2lagNTb lay, ∀ k < sr2lake4WT lay, (sr2lake4Rel φ c k : ℤ) ≤ lim.word)
    (hgtW : ∀ k < sr2lake4WT lay, (sr2lake4GT lay k : ℤ) ≤ lim.word)
    (hSW : ((lim.space + 2 ^ sr2lake4WT lay + sr2lake4WT lay + 40 : ℕ) : ℤ) ≤ lim.word)
    (hXW : ((16 * (2 * sr2lake6ClX φ + 4) : ℕ) : ℤ) ≤ lim.word)
    (hTyW : ((1 + lay.nTy : ℕ) : ℤ) ≤ lim.word)
    {Q : State → Prop}
    (hQ : ∀ μ5 loc5 : ℕ → ℤ, (∀ a < sr2lake6B0 numR nP O EB, μ5 a = μ a) →
      (∀ s < 53, μ5 (sr2lake6B0 numR nP O EB + s) =
        (((sr2lake6HV lay numR nP POOL CXP CKP REL (sr2lake6AP numR nP O EB)
          (sr2lake4Toff φ (sr2lagNTb lay))).getD s 0 : ℕ) : ℤ)) →
      Sr2lake4PtAt μ5 lay numR nP (sr2lake6AP numR nP O EB)
        (sr2lake6AP numR nP O EB + numR * sr2lake4WT lay)
        (sr2lake6AP numR nP O EB + numR * sr2lake4WT lay + nP) →
      (∀ c ≤ sr2lagNTb lay, μ5 (sr2lake6AT lay numR nP O EB + c) = (sr2lake4Toff φ c : ℤ)) →
      Sr2lake4ClsAt μ5 (sr2lake6CLS lay numR nP O EB) lay.nTy (sr2lake4Cls φ) →
      (∀ i < 41, loc5 i =
        (((sr2lake6L2 lay φ numR numJ nP BIN ROW LOFF POOL LAY CXP CKP REL OUTC O EB nE).getD i 0
          : ℕ) : ℤ)) → Q ⟨loc5, μ5⟩) :
    Ends lim P d (sr2lake6CoreS2b b) ⟨loc, μ⟩
      (sr2lake6PtRT lay numR nP + sr2lake3ToffRT lay + sr2lake6ClRT φ + 200) Q := by
  have eAP : sr2lake6AP numR nP O EB = sr2lake6B0 numR nP O EB + 53 := rfl
  have eAT : sr2lake6AT lay numR nP O EB =
      sr2lake6AP numR nP O EB + numR * sr2lake4WT lay + nP + numR := rfl
  have eCLS : sr2lake6CLS lay numR nP O EB = sr2lake6AT lay numR nP O EB + sr2lagNTb lay + 1 := rfl
  have eCE : sr2lake6CEnd lay φ numR nP O EB = sr2lake6CLS lay numR nP O EB + sr2lake6ClN φ := rfl
  have hOB : O < sr2lake6B0 numR nP O EB := by unfold sr2lake6B0 sr2lake6SC; omega
  have l0 := hl 0 (by norm_num); have l2 := hl 2 (by norm_num); have l8 := hl 8 (by norm_num)
  have l17 := hl 17 (by norm_num); have l28 := hl 28 (by norm_num)
  have l31 := hl 31 (by norm_num); have l32 := hl 32 (by norm_num)
  have l35 := hl 35 (by norm_num); have l36 := hl 36 (by norm_num)
  simp only [sr2lake6L1, List.getD_cons_succ, List.getD_cons_zero] at l0 l2 l8 l17 l28 l31 l32
  simp only [sr2lake6L1, List.getD_cons_succ, List.getD_cons_zero] at l35 l36
  have hTle : sr2lake4Toff φ (sr2lagNTb lay) ≤ sr2lake6ClN φ := by
    unfold sr2lake6ClN; nlinarith
  generalize hCE : sr2lake6CEnd lay φ numR nP O EB = CE at *
  generalize sr2lake6CLS lay numR nP O EB = CLS at *
  generalize sr2lake6AT lay numR nP O EB = AT at *
  generalize sr2lake6AP numR nP O EB = AP at *
  generalize sr2lake6B0 numR nP O EB = B0 at *
  have hsw0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hATs : ((AT : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : AT ≤ lim.space)
  have hCs : ((CE : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : CE ≤ lim.space)
  have hNW : ((numR : ℤ) * (sr2lake4WT lay : ℕ)) ≤ AT := by
    exact_mod_cast (by omega : numR * sr2lake4WT lay ≤ AT)
  have hNW0 : (0 : ℤ) ≤ (numR : ℤ) * (sr2lake4WT lay : ℕ) := by positivity
  -- the point fill
  have hPt := sr2lake6_pt_meets (p := b + 1) (q := b + 2) hp1 hq1 hdiv hpow hlog (lay := lay)
    (numR := numR) (nP := nP) (μ := μ) (H := B0) (A := AP) (PB := AT)
    (fun s hs => by rw [hHd s (by omega), sr2lake6_hv_ph lay numR nP POOL CXP CKP REL AP 0 hs])
    (by omega) (by omega) (by omega) hWpt hsw (d := d + 1) (by omega)
  refine Ends.callThen hPt (fun r μ4 hR4 => ?_) (by
    refine ⟨fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;>
      simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and, Limits.Addr, Function.update_apply,
        reduceIte, Nat.reduceEqDiff, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, l0, l2, l8, l17,
        l28, l31, l32, l35, l36] <;>
      constructorm* _ ∧ _ <;> omega
    · simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, l0, l2, l17, l28, l32, l35]
      push_cast; rfl) (by omega) (by simp only [List.map_cons, List.map_nil, Expr.cost,
        List.sum_cons, List.sum_nil]; omega)
  obtain ⟨-, hPt4, hk4⟩ := hR4
  have hNs : ((sr2lagNTb lay : ℕ) : ℤ) + 1 ≤ CLS := by
    exact_mod_cast (by omega : sr2lagNTb lay + 1 ≤ CLS)
  -- TOFF
  have hTo := sr2lake3_toff_meets (p := b + 3) (q := b + 4) (d := d + 1) hp3 hq3 hdiv hpow hlog φ
    (μ := μ4) (H := B0 + 11) (REL := REL) (A := AT) (PB := CLS)
    (fun s hs => by
      rw [hk4 _ (by omega) (Or.inl (by omega)), Nat.add_assoc, hHd (11 + s) (by omega),
        sr2lake6_hv_toff lay numR nP POOL CXP CKP REL AP 0 hs, ← eAT])
    (by omega)
    (sr2lake6_relAt_congr hRel (fun a _ h2 => hk4 a (by omega) (Or.inl (by omega))))
    (by omega) (by omega) (by omega) hWto hsw (by omega)
  refine Ends.callThen hTo (fun r μ5 hR5 => ?_) (by
    refine ⟨fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;>
      simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and, Limits.Addr, Function.update_apply,
        reduceIte, Nat.reduceEqDiff, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, l0, l2, l8, l17,
        l28, l31, l32, l35, l36] <;>
      constructorm* _ ∧ _ <;> omega
    · simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, Function.update_apply, reduceIte,
        Nat.reduceEqDiff, l17, l31, l35, l36]
      push_cast; rfl) (by omega) (by simp only [List.map_cons, List.map_nil, Expr.cost,
        List.sum_cons, List.sum_nil]; omega)
  obtain ⟨-, hT5, hk5⟩ := hR5
  have hTN : μ5 (AT + sr2lagNTb lay) = (sr2lake4Toff φ (sr2lagNTb lay) : ℤ) := hT5 _ le_rfl
  -- T := TOFF[NTb]
  refine Ends.setThen ?_ (by
    simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and, Limits.Addr, Function.update_apply,
        reduceIte, Nat.reduceEqDiff, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, l0, l2, l8, l17,
        l28, l31, l32, l35, l36]
    constructorm* _ ∧ _ <;> omega) (by simp [Expr.cost] <;> omega)
  have hTN' : μ5 ((AT : ℤ) + (sr2lagNTb lay : ℤ)).toNat = (sr2lake4Toff φ (sr2lagNTb lay) : ℤ) := by
    rw [sr2lake6_toNat_add]; exact hTN
  have hTW : ((sr2lake4Toff φ (sr2lagNTb lay) : ℕ) : ℤ) ≤ lim.space := by
    exact_mod_cast (by unfold sr2lake6ClN at eCE; nlinarith : sr2lake4Toff φ (sr2lagNTb lay) ≤
      lim.space)
  -- the store into the class header
  refine Ends.storeThen ?_ (by
    simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and, Limits.Addr, Function.update_apply,
        reduceIte, Nat.reduceEqDiff, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, l0, l2, l8, l17,
        l28, l31, l32, l35, l36, hTN']
    constructorm* _ ∧ _ <;> omega) (by simp [Expr.cost] <;> omega)
  have hClN : sr2lake6ClN φ = 1 + sr2lake4Toff φ (sr2lagNTb lay) * (1 + lay.nTy) := rfl
  have hCEz : ((CLS : ℤ) + 1 + (sr2lake4Toff φ (sr2lagNTb lay) : ℤ) * (1 + (lay.nTy : ℤ))) = CE := by
    rw [eCE, hClN]; push_cast; ring
  have hTy0 : (0 : ℤ) ≤ (sr2lake4Toff φ (sr2lagNTb lay) : ℤ) * (1 + (lay.nTy : ℤ)) := by positivity
  have hTyW' := hTyW; push_cast at hTyW'
  -- CE
  refine Ends.setThen ?_ (by
    simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and, Limits.Addr, Function.update_apply,
        reduceIte, Nat.reduceEqDiff, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, l0, l2, l8, l17,
        l28, l31, l32, l35, l36, hTN']
    constructorm* _ ∧ _ <;> omega) (by simp [Expr.cost] <;> omega)
  have ha20 : ((B0 : ℤ) + 20).toNat = B0 + 20 := by omega
  simp only [Expr.val, Op.eval, Function.update_apply, reduceIte, Nat.reduceEqDiff, l17, l35, l31,
    hTN', Nat.cast_ofNat, ha20]
  set μ6 := Function.update μ5 (B0 + 20) (sr2lake4Toff φ (sr2lagNTb lay) : ℤ) with hμ6
  have k65 : ∀ a, a ≠ B0 + 20 → μ6 a = μ5 a := fun a ha => Function.update_of_ne ha _ _
  have k6 : ∀ a < AP, a ≠ B0 + 20 → μ6 a = μ a := fun a ha hne => by
    rw [k65 a hne, hk5 a (by omega) (Or.inl (by omega)), hk4 a (by omega) (Or.inl ha)]
  -- the class fill
  have I : Sr2lake6ClIn lim.word lim.space CE μ6 φ AT REL :=
    ⟨fun c hc => by rw [k65 _ (by omega)]; exact hT5 c hc,
      sr2lake6_relAt_congr hRel (fun a _ h2 => k6 a (by omega) (by omega)), hrelW, hgtW,
      by omega, by omega, by omega, hSW, hXW⟩
  have hCl := sr2lake6_cl_meets (p := b + 5) (q := b + 6) (d := d + 1) hp5 hq5 hdiv hpow hlog
    (H := B0 + 18) (CLS := CLS) I
    (fun s hs => by
      by_cases h2 : s = 2
      · subst h2; rw [hμ6, show B0 + 18 + 2 = B0 + 20 by omega, Function.update_self]; rfl
      · rw [k6 _ (by omega) (by omega), Nat.add_assoc, hHd (18 + s) (by omega),
          sr2lake6_hv_ne lay numR nP POOL CXP CKP REL AP (by omega) 0
            (sr2lake4Toff φ (sr2lagNTb lay)),
          sr2lake6_hv_ch lay numR nP POOL CXP CKP REL AP _ rfl hs, ← eAT])
    (by omega) (by omega) (by omega) (by omega) (by omega) hsw (by omega)
  refine Ends.callLast hCl (fun r μ7 hR7 => ?_) ?_ (by omega) ?_
  rotate_left
  · refine ⟨fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;>
      simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and, Function.update_apply,
        reduceIte, Nat.reduceEqDiff, Nat.cast_ofNat, Nat.cast_one, l8, l17, l36] <;>
      constructorm* _ ∧ _ <;> omega
    · simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, Function.update_apply, reduceIte,
        Nat.reduceEqDiff, l8, l17, l36, hClN, ← hCEz]
      push_cast
      simp only [List.cons.injEq, and_true]
      try (constructorm* _ ∧ _ <;> first | rfl | ring1 | omega)
  · simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]
    omega
  obtain ⟨rfl, hC7, hk7⟩ := hR7
  have k76 : ∀ a < CLS, μ7 a = μ6 a := fun a ha => hk7 a (by omega) (Or.inl ha)
  refine hQ μ7 _ ?_ ?_ ?_ ?_ hC7 ?_
  · intro a ha; rw [k76 a (by omega), k6 a (by omega) (by omega)]
  · intro s hs
    rw [k76 _ (by omega)]
    by_cases h20 : s = 20
    · subst h20; rw [hμ6, Function.update_self, sr2lake6_hv_20]
    · rw [k6 _ (by omega) (by omega), hHd s hs,
        sr2lake6_hv_ne lay numR nP POOL CXP CKP REL AP h20 0 _]
  · refine sr2lake6_ptAt_congr hPt4 (fun a h1 h2 => ?_)
    rw [k76 a (by omega), k65 a (by omega), hk5 a (by omega) (Or.inl (by omega))]
  · intro c hc; rw [k76 _ (by omega), k65 _ (by omega)]; exact hT5 c hc
  · intro i hi
    by_cases hi38 : i < 38
    · have e := List.getD_append
        (sr2lake6L1 lay numR numJ nP BIN ROW LOFF POOL LAY CXP CKP REL OUTC O EB nE)
        [0, sr2lake4Toff φ (sr2lagNTb lay), sr2lake6CEnd lay φ numR nP O EB] 0 i
        (by rw [sr2lake6L1_length]; exact hi38)
      unfold sr2lake6L2; rw [e, ← hl i hi38]
      simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
    · interval_cases i <;>
        simp [sr2lake6L2, sr2lake6L1, Function.update_apply, hCE, l36, l8] <;>
        first | rfl | (push_cast; linarith [hCEz]) | omega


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
# W16(a) affine kind RAM, wEdges core: part 3 (`ModSr2LayAffineKindRamEdCoreS3`)

Prefix `sr2lake6`. **`sr2lake6_s3`**: the etup pass with the callback `sr2lake6_cb`, then
`OUTC := CLS` and the result `CE`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 16000000 in
/-- **Part 3.** -/
theorem sr2lake6_s3 {lim : Limits} {P : Program} {d b : ℕ} {codeE : ℕ → ℕ → List Stmt}
    {CEt : ℕ} (hEt : Sr2lkrgEtSpec codeE CEt)
    (hcE : Sr2lkrgCode (fun b' => codeE b' (b + 7)) P (b + 12))
    (hcb : P[b + 7]? = some (sr2lnkrexBody 6 5 (b + 9) (b + 10) (b + 11) sr2lake6EtE))
    (hdiv : P[b + 9]? = some srDivNatBody) (hpow : P[b + 10]? = some paPow2Body)
    (hlog : P[b + 11]? = some srLog2Body)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (lay : Sr2lakLay) (φ : Sr2lakDig lay) (v₀ : Fin numR)
    (j₀ : Fin numJ) {BIN ROW LOFF POOL LAY CXP CKP REL OUTC O EB : ℕ} {loc μ : ℕ → ℤ}
    (hl : ∀ i < 41, loc i =
      (((sr2lake6L2 lay φ numR numJ nP BIN ROW LOFF POOL LAY CXP CKP REL OUTC O EB
        (sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val)).length).getD i 0
          : ℕ) : ℤ))
    (hE0 : μ O =
      ((sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val)).length : ℤ))
    (hrec : ∀ q (hq : q < (sr2lkrgEL inst π (fun P => (F.bin P).val)
      (fun P => (F.row P).val)).length), Sr2lkrgRecAt μ O q
        (sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val))[q] 0)
    (hEB : (sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val)).length ≤ EB)
    (I : Sr2lake6EtIn lim.word lim.space (sr2lake6CEnd lay φ numR nP O EB) μ φ numR π POOL
      (sr2lake6AP numR nP O EB) (sr2lake6AP numR nP O EB + numR * sr2lake4WT lay)
      (sr2lake6AP numR nP O EB + numR * sr2lake4WT lay + nP) CXP CKP REL
      (sr2lake6AT lay numR nP O EB))
    (hO1 : POOL + numJ ≤ O) (hO2 : CXP + numR * nP * lay.dX ≤ O)
    (hO3 : CKP + numR * nP * lay.dZ ≤ O) (hO4 : sr2lake4RelEnd lay REL ≤ O) (hOU : OUTC < O)
    (hHd : ∀ s < 17, μ (sr2lake6B0 numR nP O EB + 29 + s) =
      ((sr2lake6Hd lay numR nP POOL (sr2lake6AP numR nP O EB)
        (sr2lake6AP numR nP O EB + numR * sr2lake4WT lay)
        (sr2lake6AP numR nP O EB + numR * sr2lake4WT lay + nP) CXP CKP REL
        (sr2lake6AT lay numR nP O EB)).getD s 0 : ℤ))
    (hCls : Sr2lake4ClsAt μ (sr2lake6CLS lay numR nP O EB) lay.nTy (sr2lake4Cls φ))
    (hS : Std lim) (hsp : sr2lake6CEnd lay φ numR nP O EB + sr2lake6EtD ≤ lim.space)
    (hsw1 : (lim.space : ℤ) + 1 ≤ lim.word) (hd : d + 6 < lim.depth)
    {Q : State → Prop}
    (hQ : ∀ μ' loc', loc' 0 = (sr2lake6CEnd lay φ numR nP O EB : ℤ) →
      μ' OUTC = (sr2lake6CLS lay numR nP O EB : ℤ) →
      Sr2lcEdgesLoc μ' O (sr2lake6CLS lay numR nP O EB) lay.nTy (sr2lake6CEnd lay φ numR nP O EB)
        inst π F (sr2lagLab φ π v₀ j₀).etup (sr2lake4Cls φ) →
      (∀ a < O, a ≠ OUTC → μ' a = μ a) → Q ⟨loc', μ'⟩) :
    Ends lim P d (sr2lake6CoreS3 b) ⟨loc, μ⟩
      (CEt * ((sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val)).length *
        (sr2lake6CbT lay + 1) + 1) + 100) Q := by
  set EL := sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val) with hEL
  have eAP : sr2lake6AP numR nP O EB = sr2lake6B0 numR nP O EB + 53 := rfl
  have eAT : sr2lake6AT lay numR nP O EB =
      sr2lake6AP numR nP O EB + numR * sr2lake4WT lay + nP + numR := rfl
  have eCLS : sr2lake6CLS lay numR nP O EB = sr2lake6AT lay numR nP O EB + sr2lagNTb lay + 1 := rfl
  have eCE : sr2lake6CEnd lay φ numR nP O EB = sr2lake6CLS lay numR nP O EB + sr2lake6ClN φ := rfl
  have eB0 : sr2lake6B0 numR nP O EB = O + 1 + 5 * EB + 19 * (numR * nP) + 64 := rfl
  have l12 := hl 12 (by norm_num); have l13 := hl 13 (by norm_num)
  have l16 := hl 16 (by norm_num); have l17 := hl 17 (by norm_num)
  have l36 := hl 36 (by norm_num); have l40 := hl 40 (by norm_num)
  simp only [sr2lake6L2, sr2lake6L1, List.cons_append, List.getD_cons_succ,
    List.getD_cons_zero] at l12 l13 l16 l17 l36 l40
  have hlen : (sr2lake4Cls φ).length = sr2lake4Toff φ (sr2lagNTb lay) := sr2lake6_cls_len φ
  have hClN : sr2lake6ClN φ = 1 + sr2lake4Toff φ (sr2lagNTb lay) * (1 + lay.nTy) := rfl
  generalize hCE : sr2lake6CEnd lay φ numR nP O EB = CE at *
  generalize sr2lake6CLS lay numR nP O EB = CLS at *
  generalize sr2lake6AT lay numR nP O EB = AT at *
  generalize sr2lake6AP numR nP O EB = AP at *
  generalize sr2lake6B0 numR nP O EB = B0 at *
  have hW4 : ∀ a, (a < O ∨ O + 1 + 5 * EB ≤ a) → ¬ Sr2lkrgW4 O EL.length a := by
    rintro a ha ⟨q, hq, rfl⟩; omega
  -- the callback for every memory that the pass leaves
  have hcb' : ∀ μ' : ℕ → ℤ, (∀ a < CE, ¬ Sr2lkrgW4 O EL.length a → μ' a = μ a) →
      ∀ x ∈ EL, Meets lim P (b + 7) (d + 1 + 2)
        [(x.1.val : ℤ), (x.2.1.val : ℤ), (x.2.2.1.val : ℤ), (x.2.2.2.val : ℤ),
          ((B0 + 29 : ℕ) : ℤ), (CE : ℤ)] μ' (sr2lake6CbT lay)
        (fun r μ'' => r = ((sr2lagLab φ π v₀ j₀).etup x : ℤ) ∧ ∀ a < CE, μ'' a = μ' a) := by
    intro μ' hμ' x _
    have hag : ∀ a < CE, (a < O ∨ O + 1 + 5 * EB ≤ a) → μ' a = μ a :=
      fun a ha h2 => hμ' a ha (hW4 a h2)
    have I' := sr2lake6_etIn_congr I hO1 hO2 hO3 hO4 (by omega) (by omega) (by omega) (by omega)
      hag
    exact sr2lake6_cb (p := b + 7) hcb hdiv hpow hlog φ π I'
      (fun s hs => by rw [hag _ (by omega) (Or.inr (by omega))]; exact hHd s hs) (by omega)
      (by omega) (by linarith [hsw1]) (by omega) x.1 x.2.1 x.2.2.1 x.2.2.2
  have hEtM := hEt P (b + 12) (b + 7) hcE lim (d + 1) EL μ O CE ((B0 + 29 : ℕ) : ℤ) (CE : ℤ)
    (sr2lagLab φ π v₀ j₀).etup (sr2lake6CbT lay) hS (by omega)
    (fun q hq => ⟨0, hrec q hq⟩) hcb' (by omega) (by omega) hsw1
  refine Ends.callThen hEtM (fun r μ1 hR1 => ?_) ?_ (by omega) ?_
  rotate_left
  · refine ⟨fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      have hS1 := hS.space_le
      rcases he with rfl | rfl | rfl | rfl <;>
      simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and, Nat.cast_ofNat, l17] <;>
      constructorm* _ ∧ _ <;> omega
    · simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, l13, l16, l17, l40]
      push_cast; rfl
  · simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]
    omega
  obtain ⟨hR1a, hR1b⟩ := hR1
  have hUS := hS.space_le
  have l12' : loc 12 = (OUTC : ℤ) := by rw [l12]
  have l36' : loc 36 = (CLS : ℤ) := by rw [l36]
  refine Ends.storeThen ?_ (by
    simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and, Limits.Addr, Function.update_apply,
      reduceIte, Nat.reduceEqDiff, Nat.cast_ofNat, l12, l36] <;>
    (constructorm* _ ∧ _ <;> omega)) (by simp [Expr.cost] <;> omega)
  refine Ends.setLast ?_ (by
    simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, abs_le, true_and, reduceIte,
      Nat.reduceEqDiff, Nat.cast_ofNat, l40] <;>
    (constructorm* _ ∧ _ <;> omega)) (by simp [Expr.cost] <;> omega)
  have e12 : Expr.val { loc := Function.update loc 38 r, mem := μ1 } (v 12) = (OUTC : ℤ) := by
    simp [Expr.val, Function.update_apply, l12]
  have e36 : Expr.val { loc := Function.update loc 38 r, mem := μ1 } (v 36) = (CLS : ℤ) := by
    simp [Expr.val, Function.update_apply, l36]
  have hOO : ∀ a < CE, a < O ∨ O + 1 + 5 * EB ≤ a → μ1 a = μ a := fun a ha h =>
    hR1b a ha (hW4 a h)
  refine hQ _ _ ?_ ?_ ?_ ?_
  · simp [Expr.val, Function.update_apply, l40]
  · rw [e12, e36]; simp
  · rw [e12, e36, Int.toNat_natCast]
    intro μ'' hag
    have hB0O : O + 1 + 5 * EB ≤ B0 := by rw [eB0]; omega
    have hCEO : O + 1 + 5 * EB ≤ CLS := by
      have h1 : AP ≤ AT := by rw [eAT]; omega
      have h2 : AT ≤ CLS := by rw [eCLS]; omega
      omega
    have hELB : EL.length ≤ EB := hEB
    refine ⟨EL, sr2lkrg_EL_nodup inst π _ _, sr2lkrg_EL_toFinset inst π F, ?_, ?_, ?_⟩
    · have hnW : ¬ Sr2lkrgW4 O EL.length O := by rintro ⟨q, hq, h⟩; omega
      rw [hag O le_rfl (by omega), Function.update_of_ne (by omega), hR1b O (by omega) hnW, hE0]
    · intro q hq
      have h5 := hR1a q hq
      have hq5 : 5 * q + 5 ≤ 5 * EL.length := by omega
      have hm : ∀ k, k < 5 → μ'' (O + 1 + 5 * q + k) = μ1 (O + 1 + 5 * q + k) := fun k hk => by
        rw [hag _ (by omega) (by omega), Function.update_of_ne (by omega)]
      obtain ⟨c0, c1, c2, c3, c4⟩ := h5
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [show O + 1 + 5 * q = O + 1 + 5 * q + 0 from rfl, hm 0 (by omega)]; exact c0
      · rw [hm 1 (by omega)]; exact c1
      · rw [hm 2 (by omega)]; exact c2
      · rw [hm 3 (by omega)]; exact c3
      · rw [hm 4 (by omega)]; exact c4
    · have hcls : ∀ a, CLS ≤ a → a < CE → μ'' a = μ a := fun a h1 h2 => by
        rw [hag a (by omega) h2, Function.update_of_ne (by omega)]
        exact hOO a h2 (Or.inr (by omega))
      refine ⟨by rw [hcls _ le_rfl (by omega)]; exact hCls.1, fun τ hτ => ?_⟩
      obtain ⟨a1, a2, a3⟩ := hCls.2 τ hτ
      have hτ' : τ + 1 ≤ sr2lake4Toff φ (sr2lagNTb lay) := by rw [← hlen]; exact hτ
      have hb : (1 + lay.nTy) * τ + (1 + lay.nTy) ≤
          sr2lake4Toff φ (sr2lagNTb lay) * (1 + lay.nTy) := by nlinarith
      refine ⟨by rw [hcls _ (by omega) (by omega)]; exact a1, a2, fun r hr => ?_⟩
      rw [hcls _ (by omega) (by omega)]
      exact a3 r hr
  · intro a ha hne
    rw [e12, e36, Int.toNat_natCast, Function.update_of_ne hne]
    exact hOO a (by omega) (Or.inl ha)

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
# W16(a) affine kind RAM, wEdges core: the phi-free bounds (`ModSr2LayAffineKindRamEdCoreB`)

Prefix `sr2lake6`. The additive space `sr2lake6Sr` and the word slack `sr2lake6Xs` of the core,
independent of `phi` (`Toff phi c <= c * 2^WT`). Every word bound of the leaf lemmas is
`(space : ℤ) + Xs ≤ word`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The bound of `Toff`. -/
def sr2lake6TB (lay : Sr2lakLay) : ℕ := sr2lagNTb lay * 2 ^ sr2lake4WT lay

/-- The bound of the class table size. -/
def sr2lake6ClNB (lay : Sr2lakLay) : ℕ := 1 + sr2lake6TB lay * (1 + lay.nTy)

/-- The sum of the block types. -/
def sr2lake6GTs (lay : Sr2lakLay) : ℕ := ∑ k ∈ Finset.range (sr2lake4WT lay), sr2lake4GT lay k

/-- The scratch blocks of the expression procedures. -/
def sr2lake6Dsum : ℕ := sr2lake6P17D + sr2lake6PtD + sr2lake3ToffD + sr2lake6ClD + sr2lake6EtD

/-- **The space** of the core above `O`. -/
def sr2lake6Sr (lay : Sr2lakLay) (numR nP EB : ℕ) : ℕ :=
  1 + 5 * EB + 19 * (numR * nP) + 64 + 53 + numR * sr2lake4WT lay + nP + numR + sr2lagNTb lay + 1 +
    sr2lake6ClNB lay + sr2lake6Dsum

/-- The phi-free constants. -/
def sr2lake6Z (lay : Sr2lakLay) : ℕ :=
  2 ^ sr2lake4WT lay + sr2lake4WT lay + sr2lake6TB lay + sr2lagNTb lay + sr2lake4W lay +
    (lay.UT + lay.OT + lay.FT) + (lay.US + lay.OS + lay.FS) + 17 ^ lay.dX + 17 ^ lay.dZ + lay.dX +
    lay.dZ + lay.labS + lay.labT + lay.nTy + sr2lake6GTs lay + sr2lake6ClNB lay

/-- **The word slack** of the core. -/
def sr2lake6Xs (lay : Sr2lakLay) (numR nP EB : ℕ) : ℕ :=
  64 * (sr2lake6Sr lay numR nP EB + sr2lake6Z lay) + 1000

theorem sr2lake6_CLS_eq (lay : Sr2lakLay) (numR nP O EB : ℕ) :
    sr2lake6CLS lay numR nP O EB = O + (1 + 5 * EB + 19 * (numR * nP) + 64 + 53 +
      numR * sr2lake4WT lay + nP + numR + sr2lagNTb lay + 1) := by
  unfold sr2lake6CLS sr2lake6AT sr2lake6AP sr2lake6B0 sr2lake6SC; omega

theorem sr2lake6_ClN_le {lay : Sr2lakLay} (φ : Sr2lakDig lay) :
    sr2lake6ClN φ ≤ sr2lake6ClNB lay := by
  unfold sr2lake6ClN sr2lake6ClNB sr2lake6TB sr2lake4WT
  have := sr2lake3_toff_le φ (sr2lagNTb lay)
  have := Nat.mul_le_mul_right (1 + lay.nTy) this
  omega

theorem sr2lake6_CE_le {lay : Sr2lakLay} (φ : Sr2lakDig lay) (numR nP O EB : ℕ) :
    sr2lake6CEnd lay φ numR nP O EB + sr2lake6Dsum ≤ O + sr2lake6Sr lay numR nP EB := by
  have h1 := sr2lake6_ClN_le φ
  have h2 := sr2lake6_CLS_eq lay numR nP O EB
  unfold sr2lake6CEnd sr2lake6Sr
  omega

theorem sr2lake6_CLS_le (lay : Sr2lakLay) (numR nP O EB : ℕ) :
    sr2lake6CLS lay numR nP O EB + sr2lake6Dsum ≤ O + sr2lake6Sr lay numR nP EB := by
  have h2 := sr2lake6_CLS_eq lay numR nP O EB
  unfold sr2lake6Sr; omega

section Bnds

variable (lay : Sr2lakLay) (numR nP EB : ℕ)

theorem sr2lake6_pw (lay : Sr2lakLay) :
    1 ≤ 17 ^ lay.dX ∧ 1 ≤ 17 ^ lay.dZ ∧ 1 ≤ 2 ^ sr2lake4WT lay :=
  ⟨Nat.one_le_pow _ _ (by norm_num), Nat.one_le_pow _ _ (by norm_num),
    Nat.one_le_pow _ _ (by norm_num)⟩

theorem sr2lake6_b_hX :
    17 ^ lay.dX + 17 ^ lay.dZ + lay.dX + lay.dZ + 20 ≤ sr2lake6Xs lay numR nP EB := by
  obtain ⟨_, _, _⟩ := sr2lake6_pw lay; unfold sr2lake6Xs sr2lake6Z; omega

theorem sr2lake6_b_WT : sr2lake4WT lay ≤ sr2lake6Xs lay numR nP EB := by
  obtain ⟨_, _, _⟩ := sr2lake6_pw lay; unfold sr2lake6Xs sr2lake6Z; omega

theorem sr2lake6_b_pt : 16 * (2 * sr2lake6PX lay numR nP + 4) ≤ sr2lake6Xs lay numR nP EB := by
  obtain ⟨_, _, _⟩ := sr2lake6_pw lay; unfold sr2lake6Xs sr2lake6Z sr2lake6Sr sr2lake6PX; omega

theorem sr2lake6_b_toff (S : ℕ) : sr2lake3ToffB lay S ≤ S + sr2lake6Xs lay numR nP EB := by
  obtain ⟨_, _, _⟩ := sr2lake6_pw lay
  have : sr2lake3ToffB lay S = S + 16 * (sr2lake6TB lay + sr2lagNTb lay + sr2lake4W lay +
    17 ^ lay.dX + 17 ^ lay.dZ + lay.labS + lay.labT + 4) := rfl
  rw [this]; unfold sr2lake6Xs sr2lake6Z; omega

theorem sr2lake6_b_rel {φ : Sr2lakDig lay} (c k : ℕ) :
    sr2lake4Rel φ c k ≤ sr2lake6Xs lay numR nP EB := by
  have := sr2lake3_rel_le φ c k
  obtain ⟨_, _, _⟩ := sr2lake6_pw lay; unfold sr2lake6Xs sr2lake6Z; omega

theorem sr2lake6_b_gt {k : ℕ} (hk : k < sr2lake4WT lay) :
    sr2lake4GT lay k ≤ sr2lake6Xs lay numR nP EB := by
  have : sr2lake4GT lay k ≤ sr2lake6GTs lay :=
    Finset.single_le_sum (f := fun k => sr2lake4GT lay k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hk)
  obtain ⟨_, _, _⟩ := sr2lake6_pw lay; unfold sr2lake6Xs sr2lake6Z; omega

theorem sr2lake6_b_sw : 2 ^ sr2lake4WT lay + sr2lake4WT lay + 40 ≤ sr2lake6Xs lay numR nP EB := by
  obtain ⟨_, _, _⟩ := sr2lake6_pw lay; unfold sr2lake6Xs sr2lake6Z; omega

theorem sr2lake6_b_xw {φ : Sr2lakDig lay} :
    16 * (2 * sr2lake6ClX φ + 4) ≤ sr2lake6Xs lay numR nP EB := by
  obtain ⟨_, _, _⟩ := sr2lake6_pw lay
  have := sr2lake6_ClN_le φ
  unfold sr2lake6Xs sr2lake6Z sr2lake6ClX; omega

theorem sr2lake6_b_ty : 1 + lay.nTy ≤ sr2lake6Xs lay numR nP EB := by
  obtain ⟨_, _, _⟩ := sr2lake6_pw lay; unfold sr2lake6Xs sr2lake6Z; omega

theorem sr2lake6_b_et {φ : Sr2lakDig lay} : sr2lake6EtBig φ ≤ sr2lake6Xs lay numR nP EB := by
  obtain ⟨_, _, _⟩ := sr2lake6_pw lay
  have : sr2lake4Toff φ (sr2lagNTb lay) ≤ sr2lake6TB lay := sr2lake3_toff_le φ (sr2lagNTb lay)
  unfold sr2lake6Xs sr2lake6Z sr2lake6EtBig; omega

theorem sr2lake6_b_100 : 100 ≤ sr2lake6Xs lay numR nP EB := by
  unfold sr2lake6Xs; omega


theorem sr2lake6_b_hv {POOL CXP CKP REL O : ℕ} (hP : POOL ≤ O) (hX : CXP ≤ O) (hK : CKP ≤ O)
    (hR : REL + sr2lagNTb lay * sr2lake4WT lay ≤ O) :
    ∀ i < 53, (sr2lake6HV lay numR nP POOL CXP CKP REL (sr2lake6AP numR nP O EB) 0).getD i 0 ≤
      O + sr2lake6Sr lay numR nP EB + sr2lake6Xs lay numR nP EB := by
  obtain ⟨_, _, _⟩ := sr2lake6_pw lay
  intro i hi
  unfold sr2lake6Xs sr2lake6Z sr2lake6Sr
  interval_cases i <;>
    simp [sr2lake6HV, sr2lake6PH, sr2lake3ToffH, sr2lake6Hd, sr2lake6AP, sr2lake6B0, sr2lake6SC] <;>
    omega

end Bnds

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
# W16(a) affine kind RAM, wEdges core: the chain after the writer (`ModSr2LayAffineKindRamEdCoreCh`)

Prefix `sr2lake6`. **`sr2lake6_rest`**: `Ends` of `S2 ;; S3` (the header stores, the point, TOFF
and class fills, the etup pass) from the memory after the writer, with the phi-free bounds.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lake6_recAt_congr {numR numJ nP : ℕ} {μ ν : ℕ → ℤ} {O q : ℕ}
    {x : Sr2lcEdge numR numJ nP} (h : Sr2lkrgRecAt μ O q x 0)
    (hn : ∀ a, O + 1 + 5 * q ≤ a → a < O + 1 + 5 * q + 5 → ν a = μ a) :
    Sr2lkrgRecAt ν O q x 0 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hn _ (by omega) (by omega)]; exact h0
  · rw [hn _ (by omega) (by omega)]; exact h1
  · rw [hn _ (by omega) (by omega)]; exact h2
  · rw [hn _ (by omega) (by omega)]; exact h3
  · rw [hn _ (by omega) (by omega)]; exact h4

/-- The words of a phi-free bound are words. -/
theorem sr2lake6_wd {lim : Limits} {Xs : ℕ} (h : (lim.space : ℤ) + Xs ≤ lim.word) {n : ℕ}
    (hn : n ≤ Xs) : (n : ℤ) ≤ lim.word := by
  have : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have : (n : ℤ) ≤ Xs := by exact_mod_cast hn
  linarith

set_option maxHeartbeats 16000000 in
/-- **The chain after the writer**: `S2 ;; S3`. -/
theorem sr2lake6_rest {lim : Limits} {P : Program} {d b : ℕ} {codeE : ℕ → ℕ → List Stmt}
    {CEt : ℕ} (hEt : Sr2lkrgEtSpec codeE CEt)
    (hcE : Sr2lkrgCode (fun b' => codeE b' (b + 7)) P (b + 12))
    (hF : ∀ i < 11, P[b + 1 + i]? = (sr2lake6CoreFix b)[i]?)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (lay : Sr2lakLay) (φ : Sr2lakDig lay) (v₀ : Fin numR)
    (j₀ : Fin numJ) {BIN ROW LOFF POOL LAY CXP CKP REL OUTC O EB : ℕ} {loc μ : ℕ → ℤ}
    (hl : ∀ i < 38, loc i =
      (((sr2lake6L1 lay numR numJ nP BIN ROW LOFF POOL LAY CXP CKP REL OUTC O EB
        (sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val)).length).getD i 0
          : ℕ) : ℤ))
    (hpool : ∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ))
    (hcx : ∀ (v : Fin numR) (a : Fin nP) (i : Fin lay.dX),
      μ (CXP + (v.val * nP + a.val) * lay.dX + i.val) =
        ((sr2lagCX φ (sr2lagU φ v.val a.val) i).val : ℤ))
    (hck : ∀ (v : Fin numR) (a : Fin nP) (i : Fin lay.dZ),
      μ (CKP + (v.val * nP + a.val) * lay.dZ + i.val) =
        ((sr2lagCK φ (sr2lagU φ v.val a.val) (sr2lagV φ v.val a.val) i).val : ℤ))
    (hRel : Sr2lake4RelAt μ REL φ)
    (hE0 : μ O =
      ((sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val)).length : ℤ))
    (hrec : ∀ q (hq : q < (sr2lkrgEL inst π (fun P => (F.bin P).val)
      (fun P => (F.row P).val)).length), Sr2lkrgRecAt μ O q
        (sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val))[q] 0)
    (hEB : (sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val)).length ≤ EB)
    (hO1 : POOL + numJ ≤ O) (hO2 : CXP + numR * nP * lay.dX ≤ O)
    (hO3 : CKP + numR * nP * lay.dZ ≤ O) (hO4 : sr2lake4RelEnd lay REL ≤ O) (hOU : OUTC < O)
    (hS : Std lim) (hsp : O + sr2lake6Sr lay numR nP EB ≤ lim.space)
    (hword : (lim.space : ℤ) + sr2lake6Xs lay numR nP EB ≤ lim.word) (hd : d + 6 < lim.depth)
    {Q : State → Prop}
    (hQ : ∀ μ' loc', loc' 0 = (sr2lake6CEnd lay φ numR nP O EB : ℤ) →
      μ' OUTC = (sr2lake6CLS lay numR nP O EB : ℤ) →
      Sr2lcEdgesLoc μ' O (sr2lake6CLS lay numR nP O EB) lay.nTy (sr2lake6CEnd lay φ numR nP O EB)
        inst π F (sr2lagLab φ π v₀ j₀).etup (sr2lake4Cls φ) →
      (∀ a < O, a ≠ OUTC → μ' a = μ a) → Q ⟨loc', μ'⟩) :
    Ends lim P d (sr2lake6CoreS2 b ;; sr2lake6CoreS3 b) ⟨loc, μ⟩
      (53 * (12 + 6) + (sr2lake6PtRT lay numR nP + sr2lake3ToffRT lay + sr2lake6ClRT φ + 200) +
        (CEt * ((sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val)).length *
          (sr2lake6CbT lay + 1) + 1) + 100)) Q := by
  set EL := sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val) with hEL
  set Xs := sr2lake6Xs lay numR nP EB with hXs
  have hXw : ∀ n, n ≤ Xs → (n : ℤ) ≤ lim.word := fun n hn => sr2lake6_wd hword hn
  have hsw : (lim.space : ℤ) ≤ lim.word := by
    have : (0 : ℤ) ≤ Xs := Nat.cast_nonneg _
    linarith
  have hsw1 : (lim.space : ℤ) + 1 ≤ lim.word := by
    have : (1 : ℤ) ≤ Xs := by exact_mod_cast le_trans (by omega) (sr2lake6_b_100 lay numR nP EB)
    linarith
  have hCEs := sr2lake6_CE_le φ numR nP O EB
  have hDs : sr2lake6Dsum = sr2lake6P17D + sr2lake6PtD + sr2lake3ToffD + sr2lake6ClD +
    sr2lake6EtD := rfl
  have eAP : sr2lake6AP numR nP O EB = sr2lake6B0 numR nP O EB + 53 := rfl
  have eAT : sr2lake6AT lay numR nP O EB =
      sr2lake6AP numR nP O EB + numR * sr2lake4WT lay + nP + numR := rfl
  have eCLS : sr2lake6CLS lay numR nP O EB = sr2lake6AT lay numR nP O EB + sr2lagNTb lay + 1 := rfl
  have eCE : sr2lake6CEnd lay φ numR nP O EB = sr2lake6CLS lay numR nP O EB + sr2lake6ClN φ := rfl
  have eB0 : sr2lake6B0 numR nP O EB = O + 1 + 5 * EB + 19 * (numR * nP) + 64 := rfl
  have hOB : O < sr2lake6B0 numR nP O EB := by rw [eB0]; omega
  have hRE := hO4
  -- the procedures
  have hp1 : P[b + 1]? = some (sr2lake3FillBody (b + 2)) := by
    simpa [sr2lake6CoreFix] using hF 0 (by norm_num)
  have hq1 : P[b + 2]? = some (sr2lake3XBody (b + 9) (b + 10) (b + 11) sr2lake6PtE) := by
    simpa [sr2lake6CoreFix] using hF 1 (by norm_num)
  have hp3 : P[b + 3]? = some (sr2lake3FillBody (b + 4)) := by
    simpa [sr2lake6CoreFix] using hF 2 (by norm_num)
  have hq3 : P[b + 4]? = some (sr2lake3XBody (b + 9) (b + 10) (b + 11) sr2lake3ToffE) := by
    simpa [sr2lake6CoreFix] using hF 3 (by norm_num)
  have hp5 : P[b + 5]? = some (sr2lake3FillBody (b + 6)) := by
    simpa [sr2lake6CoreFix] using hF 4 (by norm_num)
  have hq5 : P[b + 6]? = some (sr2lake3XBody (b + 9) (b + 10) (b + 11) sr2lake6ClE) := by
    simpa [sr2lake6CoreFix] using hF 5 (by norm_num)
  have hcb : P[b + 7]? = some (sr2lnkrexBody 6 5 (b + 9) (b + 10) (b + 11) sr2lake6EtE) := by
    simpa [sr2lake6CoreFix] using hF 6 (by norm_num)
  have hdiv : P[b + 9]? = some srDivNatBody := by
    simpa [sr2lake6CoreFix] using hF 8 (by norm_num)
  have hpow : P[b + 10]? = some paPow2Body := by
    simpa [sr2lake6CoreFix] using hF 9 (by norm_num)
  have hlog : P[b + 11]? = some srLog2Body := by
    simpa [sr2lake6CoreFix] using hF 10 (by norm_num)
  refine Ends.seq _ _ ?_ le_rfl
  unfold sr2lake6CoreS2
  refine Ends.seq _ _ ?_ le_rfl
  have hSpXw : ∀ n, n ≤ lim.space + Xs → (n : ℤ) ≤ lim.word := by
    intro n hn
    have h1 : (n : ℤ) ≤ (lim.space : ℤ) + Xs := by exact_mod_cast hn
    linarith
  have hSXw : ∀ n, n ≤ O + sr2lake6Sr lay numR nP EB + Xs → (n : ℤ) ≤ lim.word :=
    fun n hn => hSpXw n (by omega)
  have hRE' := hO4
  unfold sr2lake4RelEnd at hRE'
  refine sr2lake6_hdr lay hl (by omega) hsw (fun i hi => hSXw _
    (sr2lake6_b_hv lay numR nP EB (by omega) (by omega) (by omega) (by omega) i hi)) ?_
  refine sr2lake6_s2b hp1 hq1 hp3 hq3 hp5 hq5 hdiv hpow hlog lay φ hl ?_ ?_ hO4 (by omega) hsw
    (by omega) (hXw _ (sr2lake6_b_pt lay numR nP EB))
    (hSpXw _ (sr2lake6_b_toff lay numR nP EB lim.space))
    (fun c _ k _ => hXw _ (sr2lake6_b_rel lay numR nP EB c k))
    (fun k hk => hXw _ (sr2lake6_b_gt lay numR nP EB hk))
    (hSpXw _ (by have := sr2lake6_b_sw lay numR nP EB; omega))
    (hXw _ (sr2lake6_b_xw lay numR nP EB)) (hXw _ (sr2lake6_b_ty lay numR nP EB)) ?_
  · intro s hs
    show (if _ then _ else _) = _
    rw [if_pos (by omega), Nat.add_sub_cancel_left]
  · exact sr2lake6_relAt_congr hRel (fun a h1 h2 => by
      unfold sr2lake6Wr; rw [if_neg (by omega)])
  intro μ5 loc5 h1 hHd5 hPt5 hT5 hCls5 hl5
  have hlow : ∀ a < sr2lake6B0 numR nP O EB, μ5 a = μ a := fun a ha => by
    rw [h1 a ha]; unfold sr2lake6Wr; rw [if_neg (by omega)]
  have I : Sr2lake6EtIn lim.word lim.space (sr2lake6CEnd lay φ numR nP O EB) μ5 φ numR π POOL
      (sr2lake6AP numR nP O EB) (sr2lake6AP numR nP O EB + numR * sr2lake4WT lay)
      (sr2lake6AP numR nP O EB + numR * sr2lake4WT lay + nP) CXP CKP REL
      (sr2lake6AT lay numR nP O EB) := by
    refine ⟨fun j => ?_, hPt5, fun v a i => ?_, fun v a i => ?_,
      sr2lake6_relAt_congr hRel (fun a h1 h2 => hlow a (by omega)), fun c hc => hT5 c hc,
      fun c _ k _ => hXw _ (sr2lake6_b_rel lay numR nP EB c k), by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    · rw [hlow _ (by have := j.isLt; omega)]; exact hpool j
    · have := sr2lake6_idx (sr2lake6_idx v.isLt a.isLt) i.isLt
      rw [hlow _ (by omega)]; exact hcx v a i
    · have := sr2lake6_idx (sr2lake6_idx v.isLt a.isLt) i.isLt
      rw [hlow _ (by omega)]; exact hck v a i
    · exact hSpXw _ (by have := sr2lake6_b_et (φ := φ) lay numR nP EB; omega)
  refine sr2lake6_s3 hEt hcE hcb hdiv hpow hlog inst π F lay φ v₀ j₀ hl5
    (by rw [hlow O hOB, hE0]) (fun q (hq : q < EL.length) => sr2lake6_recAt_congr (hrec q hq)
      (fun a h1 h2 => hlow a (by omega))) hEB I hO1 hO2 hO3 hO4 hOU ?_ hCls5 hS (by omega) hsw1
    (by omega) ?_
  · intro s hs
    rw [Nat.add_assoc, hHd5 _ (by omega)]
    exact congrArg Nat.cast (sr2lake6_hv_hd lay numR nP POOL CXP CKP REL _ _ (by omega))
  · intro μ' loc' a1 a2 a3 a4
    exact hQ μ' loc' a1 a2 a3 (fun x hx hne => by rw [a4 x hx hne]; exact hlow x (by omega))

theorem sr2lake6_seg_hdr (lay : Sr2lakLay) {μ : ℕ → ℤ} {LAY O : ℕ}
    (hSeg : Seg μ LAY (sr2lakqLay lay)) (hO : LAY + (sr2lakqLay lay).length ≤ O) :
    LAY + 28 ≤ O ∧ ∀ e < 28, μ (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) := by
  have hlen : 28 ≤ (sr2lakqLay lay).length := by
    unfold sr2lakqLay
    rw [List.length_map, List.length_append, sr2lakqHdr_length]; unfold sr2lakqHW; omega
  refine ⟨by omega, fun e he => ?_⟩
  have h1 : e < (sr2lakqLay lay).length := by omega
  rw [hSeg e h1]
  have h2 : e < (sr2lakqHdr lay).length := by rw [sr2lakqHdr_length]; exact he
  rw [List.getD_eq_getElem _ _ h2]
  simp [sr2lakqLay, List.map_append, List.getElem_append_left, h2]

set_option maxHeartbeats 16000000 in
/-- **The chain**: `Ends` of the core body. -/
theorem sr2lake6_chain {lim : Limits} {P : Program} {d b : ℕ} {codeE : ℕ → ℕ → List Stmt}
    {codeW : ℕ → List Stmt} {CEt CW : ℕ} (hEt : Sr2lkrgEtSpec codeE CEt)
    (hW : Sr2lkrgSpecE codeW CW)
    (hcE : Sr2lkrgCode (fun b' => codeE b' (b + 7)) P (b + 12))
    (hcW : Sr2lkrgCode codeW P (b + 12 + (codeE (b + 12) (b + 7)).length))
    (hF : ∀ i < 11, P[b + 1 + i]? = (sr2lake6CoreFix b)[i]?)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (lay : Sr2lakLay) (φ : Sr2lakDig lay) (v₀ : Fin numR)
    (j₀ : Fin numJ) {BIN ROW LOFF POOL LAY CXP CKP REL OUTC O EB : ℕ} {μ : ℕ → ℤ}
    (hbin : ∀ (v : Fin numR) (a : Fin nP), μ (BIN + (v.val * nP + a.val)) = ((F.bin (v, a)).val : ℤ))
    (hrow : ∀ (v : Fin numR) (a : Fin nP), μ (ROW + (v.val * nP + a.val)) = ((F.row (v, a)).val : ℤ))
    (hL : ∀ (v' : Fin numR) (j : Fin numJ), (inst.L v' j).Nonempty ↔
      μ (LOFF + (v'.val * numJ + j.val)) < μ (LOFF + (v'.val * numJ + j.val + 1)))
    (hpool : ∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ))
    (hEB : (sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val)).length ≤ EB)
    (hSeg : Seg μ LAY (sr2lakqLay lay))
    (hcx : ∀ (v : Fin numR) (a : Fin nP) (i : Fin lay.dX),
      μ (CXP + (v.val * nP + a.val) * lay.dX + i.val) =
        ((sr2lagCX φ (sr2lagU φ v.val a.val) i).val : ℤ))
    (hck : ∀ (v : Fin numR) (a : Fin nP) (i : Fin lay.dZ),
      μ (CKP + (v.val * nP + a.val) * lay.dZ + i.val) =
        ((sr2lagCK φ (sr2lagU φ v.val a.val) (sr2lagV φ v.val a.val) i).val : ℤ))
    (hRel : Sr2lake4RelAt μ REL φ)
    (hBIN : BIN + numR * nP ≤ O) (hROW : ROW + numR * nP ≤ O) (hLOFF : LOFF + numR * numJ + 1 ≤ O)
    (hO1 : POOL + numJ ≤ O) (hLAYO : LAY + (sr2lakqLay lay).length ≤ O)
    (hO2 : CXP + numR * nP * lay.dX ≤ O)
    (hO3 : CKP + numR * nP * lay.dZ ≤ O) (hO4 : sr2lake4RelEnd lay REL ≤ O) (hOU : OUTC < O)
    (hS : Std lim) (hsp : O + sr2lake6Sr lay numR nP EB ≤ lim.space)
    (hword : (lim.space : ℤ) + sr2lake6Xs lay numR nP EB ≤ lim.word) (hd : d + 6 < lim.depth)
    {Q : State → Prop}
    (hQ : ∀ μ' loc', loc' 0 = (sr2lake6CEnd lay φ numR nP O EB : ℤ) →
      μ' OUTC = (sr2lake6CLS lay numR nP O EB : ℤ) →
      Sr2lcEdgesLoc μ' O (sr2lake6CLS lay numR nP O EB) lay.nTy (sr2lake6CEnd lay φ numR nP O EB)
        inst π F (sr2lagLab φ π v₀ j₀).etup (sr2lake4Cls φ) →
      (∀ a < O, a ≠ OUTC → μ' a = μ a) → Q ⟨loc', μ'⟩) :
    Ends lim P d (sr2lake6CoreBody b (codeE (b + 12) (b + 7)).length)
      ⟨frame (sr2lake6CoreArgs numR numJ nP BIN ROW LOFF POOL LAY lay.nTy CXP CKP REL OUTC O EB), μ⟩
      ((sr2lkrgTE CW numR numJ nP
          (sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val)).length +
        2 * (lay.dX * 75 + lay.dZ * 75 + 100) + 1000) +
      (53 * (12 + 6) + (sr2lake6PtRT lay numR nP + sr2lake3ToffRT lay + sr2lake6ClRT φ + 200) +
        (CEt * ((sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val)).length *
          (sr2lake6CbT lay + 1) + 1) + 100))) Q := by
  set EL := sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val) with hEL
  set Xs := sr2lake6Xs lay numR nP EB with hXs
  have hXw : ∀ n, n ≤ Xs → (n : ℤ) ≤ lim.word := fun n hn => sr2lake6_wd hword hn
  have hsw : (lim.space : ℤ) ≤ lim.word := by
    have : (0 : ℤ) ≤ Xs := Nat.cast_nonneg _
    linarith
  have hsw1 : (lim.space : ℤ) + 1 ≤ lim.word := by
    have : (1 : ℤ) ≤ Xs := by exact_mod_cast le_trans (by omega) (sr2lake6_b_100 lay numR nP EB)
    linarith
  have hCLS := sr2lake6_CLS_le lay numR nP O EB
  have hDs : sr2lake6Dsum = sr2lake6P17D + sr2lake6PtD + sr2lake3ToffD + sr2lake6ClD +
    sr2lake6EtD := rfl
  have eB0 : sr2lake6B0 numR nP O EB = sr2lake6SC O EB + 19 * (numR * nP) + 64 := rfl
  have eSC : sr2lake6SC O EB = O + 1 + 5 * EB := rfl
  have eCLS := sr2lake6_CLS_eq lay numR nP O EB
  have hp17 : P[b + 8]? = some (sr2lnkrexBody 2 1 (b + 9) (b + 10) (b + 11) sr2lake6P17E) := by
    simpa [sr2lake6CoreFix] using hF 7 (by norm_num)
  have hdiv : P[b + 9]? = some srDivNatBody := by
    simpa [sr2lake6CoreFix] using hF 8 (by norm_num)
  have hpow : P[b + 10]? = some paPow2Body := by
    simpa [sr2lake6CoreFix] using hF 9 (by norm_num)
  have hlog : P[b + 11]? = some srLog2Body := by
    simpa [sr2lake6CoreFix] using hF 10 (by norm_num)
  have hWr := hW P (b + 12 + (codeE (b + 12) (b + 7)).length) hcW lim (d + 1) inst π F μ BIN ROW
    LOFF POOL O (sr2lake6SC O EB) EB hS (by omega) hbin hrow hL hpool hEB hBIN hROW hLOFF hO1
    (by omega) (by unfold sr2lkrgCells; omega) hsw1
  obtain ⟨hLO, hLAY⟩ := sr2lake6_seg_hdr lay hSeg hLAYO
  have hRE' := hO4
  unfold sr2lake4RelEnd at hRE'
  refine Ends.seq _ _ ?_ le_rfl
  refine sr2lake6_s1 hp17 hdiv hpow hlog lay hWr (fun r μ1 h => ⟨h.1, fun a ha =>
    h.2.2.2 a (by rintro (⟨h1, h2⟩ | h1) <;> omega)⟩) hLAY hLO (by omega) hsw (by omega)
    (hXw _ (by have := sr2lake6_b_hX lay numR nP EB; omega)) (by omega)
    (hXw _ (sr2lake6_b_WT lay numR nP EB)) (by omega) ?_
  intro μ1 μ2 hR hlow loc hl
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hR
  have hOB : O < sr2lake6B0 numR nP O EB := by omega
  have hμ : ∀ a < O, μ2 a = μ a := fun a ha => by
    rw [hlow a (by omega), hr4 a (by rintro (⟨h1, h2⟩ | h1) <;> omega)]
  refine sr2lake6_rest hEt hcE hF inst π F lay φ v₀ j₀ hl (fun j => ?_) (fun v a i => ?_)
    (fun v a i => ?_) (sr2lake6_relAt_congr hRel (fun a _ h2 => hμ a (by omega)))
    (by rw [hlow O hOB, hr2]) (fun q (hq : q < EL.length) => sr2lake6_recAt_congr (hr3 q hq)
      (fun a h1 h2 => hlow a (by omega))) hEB hO1 hO2 hO3 hO4 hOU hS hsp hword hd ?_
  · rw [hμ _ (by have := j.isLt; omega)]; exact hpool j
  · have := sr2lake6_idx (sr2lake6_idx v.isLt a.isLt) i.isLt
    rw [hμ _ (by omega)]; exact hcx v a i
  · have := sr2lake6_idx (sr2lake6_idx v.isLt a.isLt) i.isLt
    rw [hμ _ (by omega)]; exact hck v a i
  · intro μ' loc' a1 a2 a3 a4
    exact hQ μ' loc' a1 a2 a3 (fun x hx hne => by rw [a4 x hx hne]; exact hμ x hx)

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
# W16(a) affine kind RAM, wEdges core: the wrapper (`ModSr2LayAffineKindRamEdCoreW`)

Prefix `sr2lake6`. **`sr2lake6_core : Sr2lake6CoreGoalE`**: the core in the restricted space
`O + sr2lake6Sr` (`Meets.space_frame`) with the phi-free time, need and bound.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Code

variable {codeE : ℕ → ℕ → List Stmt} {codeW : ℕ → List Stmt} {P : Program} {b : ℕ}


theorem sr2lake6_code_body (h : Sr2lkrgCode (sr2lake6CoreCode codeE codeW) P b) :
    P[b]? = some (sr2lake6CoreBody b (codeE (b + 12) (b + 7)).length) := by
  have := h 0 (by simp [sr2lake6CoreCode])
  simpa [sr2lake6CoreCode] using this

theorem sr2lake6_code_fix (h : Sr2lkrgCode (sr2lake6CoreCode codeE codeW) P b) :
    ∀ i < 11, P[b + 1 + i]? = (sr2lake6CoreFix b)[i]? := by
  intro i hi
  have h1 := h (1 + i) (by simp [sr2lake6CoreCode, sr2lake6CoreFix_length]; omega)
  rw [← Nat.add_assoc] at h1
  rw [h1]
  unfold sr2lake6CoreCode
  rw [List.getElem?_append_left (by simp [sr2lake6CoreFix_length]; omega),
    List.getElem?_append_left (by simp [sr2lake6CoreFix_length]; omega)]
  simp [Nat.add_comm 1 i]

theorem sr2lake6_code_E (h : Sr2lkrgCode (sr2lake6CoreCode codeE codeW) P b) :
    Sr2lkrgCode (fun b' => codeE b' (b + 7)) P (b + 12) := by
  intro i hi
  have h1 := h (12 + i) (by
    simp [sr2lake6CoreCode, sr2lake6CoreFix_length]; simp at hi; omega)
  rw [show b + (12 + i) = b + 12 + i by omega] at h1
  rw [h1]
  unfold sr2lake6CoreCode
  rw [List.getElem?_append_left (by simp [sr2lake6CoreFix_length]; simp at hi; omega),
    List.getElem?_append_right (by simp [sr2lake6CoreFix_length])]
  simp [sr2lake6CoreFix_length]

theorem sr2lake6_code_W (h : Sr2lkrgCode (sr2lake6CoreCode codeE codeW) P b) :
    Sr2lkrgCode codeW P (b + 12 + (codeE (b + 12) (b + 7)).length) := by
  intro i hi
  have h1 := h (12 + (codeE (b + 12) (b + 7)).length + i) (by
    simp [sr2lake6CoreCode, sr2lake6CoreFix_length]; omega)
  rw [show b + (12 + (codeE (b + 12) (b + 7)).length + i) =
    b + 12 + (codeE (b + 12) (b + 7)).length + i by omega] at h1
  rw [h1]
  unfold sr2lake6CoreCode
  rw [List.getElem?_append_right (by simp [sr2lake6CoreFix_length]; omega)]
  simp [sr2lake6CoreFix_length, show ∀ x : ℕ, 12 + x + i - (11 + x + 1) = i from fun x => by omega]

end Code

section Time

/-- The class table fill size as a function of `n = ClN φ`. -/
def sr2lake6ClXn (lay : Sr2lakLay) (n : ℕ) : ℕ :=
  n + sr2lagNTb lay + sr2lake4WT lay + lay.nTy + lay.labS + lay.labT + 17 ^ lay.dX +
    17 ^ lay.dZ + 2

/-- The class body time as a function of `n`. -/
def sr2lake6ClTn (lay : Sr2lakLay) (n : ℕ) : ℕ :=
  sr2lake3BsT (sr2lagNTb lay) + 2 * sr2lnkrexmLdT (sr2lake6ClXn lay n) (sr2lake6ClXn lay n) +
    sr2lake6PopT (sr2lake6ClXn lay n) + sr2lake6SigT (sr2lake4WT lay) + 1000

/-- The class fill time as a function of `n`. -/
def sr2lake6ClHn (lay : Sr2lakLay) (n : ℕ) : ℕ :=
  sr2lake3FillT n (sr2lake6ClTn lay n + 80 * 11 + 40)

theorem sr2lake6_ldT_mono {x y x' y' : ℕ} (hx : x ≤ x') (hy : y ≤ y') :
    sr2lnkrexmLdT x y ≤ sr2lnkrexmLdT x' y' := by
  have h1 := sr2lnkrexm_log2_mono hx
  have h2 := sr2lnkrexm_log2_mono hy
  unfold sr2lnkrexmLdT srLog2Steps
  have h3 : (Nat.log2 x + 2) * (30 * Nat.log2 x + 700) ≤
      (Nat.log2 x' + 2) * (30 * Nat.log2 x' + 700) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem sr2lake6_ClXn_mono (lay : Sr2lakLay) {n m : ℕ} (h : n ≤ m) :
    sr2lake6ClXn lay n ≤ sr2lake6ClXn lay m := by
  unfold sr2lake6ClXn; omega

theorem sr2lake6_ClTn_mono (lay : Sr2lakLay) {n m : ℕ} (h : n ≤ m) :
    sr2lake6ClTn lay n ≤ sr2lake6ClTn lay m := by
  have hx := sr2lake6_ClXn_mono lay h
  have hl := sr2lake6_ldT_mono hx hx
  have hp : sr2lake6PopT (sr2lake6ClXn lay n) ≤ sr2lake6PopT (sr2lake6ClXn lay m) := by
    unfold sr2lake6PopT; omega
  unfold sr2lake6ClTn; omega

theorem sr2lake6_ClHn_mono (lay : Sr2lakLay) {n m : ℕ} (h : n ≤ m) :
    sr2lake6ClHn lay n ≤ sr2lake6ClHn lay m := by
  have := sr2lake6_ClTn_mono lay h
  unfold sr2lake6ClHn sr2lake3FillT
  have h1 : n * (sr2lake6ClTn lay n + 80 * 11 + 40 + 30) ≤
      m * (sr2lake6ClTn lay m + 80 * 11 + 40 + 30) := Nat.mul_le_mul h (by omega)
  exact Nat.add_le_add_right h1 10

/-- The phi-free bound of the class fill time: the fill at the maximal size `ClNB` (monotone in
the size, so no sum over sizes is needed). -/
def sr2lake6ClRTB (lay : Sr2lakLay) : ℕ :=
  sr2lake6ClHn lay (sr2lake6ClNB lay)

theorem sr2lake6_ClRT_le {lay : Sr2lakLay} (φ : Sr2lakDig lay) :
    sr2lake6ClRT φ ≤ sr2lake6ClRTB lay :=
  sr2lake6_ClHn_mono lay (sr2lake6_ClN_le φ)

/-- **The time of the core.** -/
def sr2lake6T (CW CEt : ℕ) (lay : Sr2lakLay) (numR numJ nP EB : ℕ) : ℕ :=
  (sr2lkrgTE CW numR numJ nP EB + 2 * (lay.dX * 75 + lay.dZ * 75 + 100) + 1000) +
    (53 * (12 + 6) + (sr2lake6PtRT lay numR nP + sr2lake3ToffRT lay + sr2lake6ClRTB lay + 200) +
      (CEt * (EB * (sr2lake6CbT lay + 1) + 1) + 100))

theorem sr2lake6_T_le {CW CEt : ℕ} {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP EB nE : ℕ}
    (hE : nE ≤ EB) :
    (sr2lkrgTE CW numR numJ nP nE + 2 * (lay.dX * 75 + lay.dZ * 75 + 100) + 1000) +
      (53 * (12 + 6) + (sr2lake6PtRT lay numR nP + sr2lake3ToffRT lay + sr2lake6ClRT φ + 200) +
        (CEt * (nE * (sr2lake6CbT lay + 1) + 1) + 100)) ≤ sr2lake6T CW CEt lay numR numJ nP EB := by
  have h1 := sr2lkrgWES_T_mono (C := CW) (numR := numR) (numJ := numJ) (nP := nP) hE
  have h2 := sr2lake6_ClRT_le φ
  have h3 : CEt * (nE * (sr2lake6CbT lay + 1) + 1) ≤ CEt * (EB * (sr2lake6CbT lay + 1) + 1) :=
    Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_right (sr2lake6CbT lay + 1) hE; omega)
  unfold sr2lake6T; omega

end Time

/-- The post of the core as a predicate on states. -/
def Sr2lake6PostQ {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (lay : Sr2lakLay) (φ : Sr2lakDig lay)
    (v₀ : Fin numR) (j₀ : Fin numJ) (μ : ℕ → ℤ) (OUTC O Sr : ℕ) (σ : State) : Prop :=
  ∃ CLS END : ℕ, σ.loc 0 = (END : ℤ) ∧ σ.mem OUTC = (CLS : ℤ) ∧ O < CLS ∧
    O + 1 + 5 * (sr2lcEdges inst π F).card ≤ CLS ∧ CLS ≤ END ∧ END ≤ O + Sr ∧
    Sr2lcEdgesLoc σ.mem O CLS lay.nTy END inst π F (sr2lagLab φ π v₀ j₀).etup
      (sr2lake4Cls φ) ∧ ∀ a < O, a ≠ OUTC → σ.mem a = μ a

theorem sr2lake6_hq {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (lay : Sr2lakLay) (φ : Sr2lakDig lay)
    (v₀ : Fin numR) (j₀ : Fin numJ) (μ : ℕ → ℤ) (OUTC O EB : ℕ)
    (hEB : (sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val)).length ≤ EB) :
    ∀ μ' loc', loc' 0 = (sr2lake6CEnd lay φ numR nP O EB : ℤ) →
      μ' OUTC = (sr2lake6CLS lay numR nP O EB : ℤ) →
      Sr2lcEdgesLoc μ' O (sr2lake6CLS lay numR nP O EB) lay.nTy (sr2lake6CEnd lay φ numR nP O EB)
        inst π F (sr2lagLab φ π v₀ j₀).etup (sr2lake4Cls φ) →
      (∀ a < O, a ≠ OUTC → μ' a = μ a) →
      Sr2lake6PostQ inst π F lay φ v₀ j₀ μ OUTC O (sr2lake6Sr lay numR nP EB) ⟨loc', μ'⟩ := by
  intro μ' loc' h0 h1 hLoc hnd
  have hcard : (sr2lcEdges inst π F).card ≤ EB := by
    rw [← sr2lkrg_EL_toFinset inst π F]
    exact le_trans (List.toFinset_card_le _) hEB
  have e1 := sr2lake6_CLS_eq lay numR nP O EB
  have e2 := sr2lake6_CE_le φ numR nP O EB
  have e3 : sr2lake6CEnd lay φ numR nP O EB = sr2lake6CLS lay numR nP O EB + sr2lake6ClN φ := rfl
  exact ⟨_, _, h0, h1, by omega, by omega, by omega, by omega, hLoc, hnd⟩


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
# W16(a) affine kind RAM, wEdges: polynomial bounds of the core time (`ModSr2LayAffineKindRamEdDoneA`)

Prefix `sr2lake7`. The class-fill bound `sr2lake6ClRTB lay` (the fill at the maximal size `ClNB`,
no sum) is at most `(ClNB + 1) * (30000 (l+1)^2 + 350 WT + 4000)` with `l = log2 (ClXn lay ClNB)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The log-size of the class fill at the maximal size. -/
def sr2lake7L (lay : Sr2lakLay) : ℕ := Nat.log2 (sr2lake6ClXn lay (sr2lake6ClNB lay))

theorem sr2lake7_ld_le (x : ℕ) : sr2lnkrexmLdT x x ≤ 2720 * (Nat.log2 x + 1) ^ 2 := by
  unfold sr2lnkrexmLdT srLog2Steps
  generalize Nat.log2 x = l
  nlinarith [sq_nonneg l]

theorem sr2lake7_bs_le (m : ℕ) : sr2lake3BsT m ≤ 900 * (Nat.log2 m + 1) ^ 2 := by
  unfold sr2lake3BsT srLog2Steps
  generalize Nat.log2 m = l
  nlinarith [sq_nonneg l]

theorem sr2lake7_ClTn_le (lay : Sr2lakLay) (n : ℕ) (hn : sr2lagNTb lay ≤ sr2lake6ClXn lay n) :
    sr2lake6ClTn lay n ≤
      30000 * (Nat.log2 (sr2lake6ClXn lay n) + 1) ^ 2 + 350 * sr2lake4WT lay + 3000 := by
  have h1 := sr2lake7_ld_le (sr2lake6ClXn lay n)
  have h2 := sr2lake7_bs_le (sr2lagNTb lay)
  have h3 := sr2lnkrexm_log2_mono hn
  have h4 : (Nat.log2 (sr2lagNTb lay) + 1) ^ 2 ≤ (Nat.log2 (sr2lake6ClXn lay n) + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  unfold sr2lake6ClTn sr2lake6PopT sr2lake6SigT
  omega

theorem sr2lake7_NTb_le (lay : Sr2lakLay) (n : ℕ) : sr2lagNTb lay ≤ sr2lake6ClXn lay n := by
  unfold sr2lake6ClXn
  generalize 17 ^ lay.dX = a
  generalize 17 ^ lay.dZ = b
  omega

/-- **Polynomial bound of the class fill time**: `ClNB` times a polylog. -/
theorem sr2lake7_ClRTB_le (lay : Sr2lakLay) :
    sr2lake6ClRTB lay ≤
      (sr2lake6ClNB lay + 1) * (30000 * (sr2lake7L lay + 1) ^ 2 + 350 * sr2lake4WT lay + 4000) := by
  have h := sr2lake7_ClTn_le lay (sr2lake6ClNB lay) (sr2lake7_NTb_le lay _)
  unfold sr2lake6ClRTB sr2lake6ClHn sr2lake3FillT
  change sr2lake6ClNB lay * (sr2lake6ClTn lay (sr2lake6ClNB lay) + 80 * 11 + 40 + 30) + 10 ≤ _
  generalize sr2lake6ClTn lay (sr2lake6ClNB lay) = t at h
  unfold sr2lake7L
  generalize 30000 * (Nat.log2 (sr2lake6ClXn lay (sr2lake6ClNB lay)) + 1) ^ 2 = q at h ⊢
  have : sr2lake6ClNB lay * (t + 80 * 11 + 40 + 30) ≤
      sr2lake6ClNB lay * (q + 350 * sr2lake4WT lay + 4000) :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-! ## The whole core time -/

/-- The size parameter: a log bound `Λ` plus the layout widths. -/
def sr2lake7Q (lay : Sr2lakLay) (Λ : ℕ) : ℕ := Λ + lay.dX + lay.dZ + sr2lake4WT lay + 1

/-- The count parameter of the core time. -/
def sr2lake7Cnt (lay : Sr2lakLay) (numR numJ nP EB : ℕ) : ℕ :=
  numR * nP + numR * numJ + EB + numR * sr2lake4WT lay + nP + numR + sr2lagNTb lay +
    sr2lake6ClNB lay

theorem sr2lake7_Q_pos (lay : Sr2lakLay) (Λ : ℕ) : 1 ≤ sr2lake7Q lay Λ := by
  unfold sr2lake7Q; omega

theorem sr2lake7_log_le_Q {lay : Sr2lakLay} {Λ x : ℕ} (h : Nat.log2 x ≤ Λ) :
    Nat.log2 x + 1 ≤ sr2lake7Q lay Λ := by
  unfold sr2lake7Q; omega

theorem sr2lake7_ld_Q {lay : Sr2lakLay} {Λ x : ℕ} (h : Nat.log2 x ≤ Λ) :
    sr2lnkrexmLdT x x ≤ 2720 * sr2lake7Q lay Λ ^ 2 := by
  have := sr2lake7_ld_le x
  have h2 : (Nat.log2 x + 1) ^ 2 ≤ sr2lake7Q lay Λ ^ 2 :=
    Nat.pow_le_pow_left (sr2lake7_log_le_Q h) 2
  omega

theorem sr2lake7_Qsq (lay : Sr2lakLay) (Λ : ℕ) : sr2lake7Q lay Λ ≤ sr2lake7Q lay Λ ^ 2 := by
  have := sr2lake7_Q_pos lay Λ
  nlinarith

/-- The point fill time. -/
theorem sr2lake7_PtRT_le {lay : Sr2lakLay} {Λ : ℕ} (numR nP : ℕ)
    (h : Nat.log2 (sr2lake6PX lay numR nP + 1) ≤ Λ) :
    sr2lake6PtRT lay numR nP ≤
      30000 * (numR * sr2lake4WT lay + nP + numR + 1) * sr2lake7Q lay Λ ^ 2 := by
  have hl := sr2lake7_ld_Q (lay := lay) h
  have hl2 : sr2lnkrexmLdT (sr2lake6PX lay numR nP) (sr2lake6PX lay numR nP) ≤
      2720 * sr2lake7Q lay Λ ^ 2 := by
    refine le_trans (sr2lnkrexm_ldT_mono (Nat.le_succ _) (Nat.le_succ _)) hl
  have hq := sr2lake7_Qsq lay Λ
  have hlg : Nat.log2 (sr2lake6PX lay numR nP) ≤ Λ :=
    le_trans (sr2lnkrexm_log2_mono (Nat.le_succ _)) h
  have hQ := sr2lake7_log_le_Q (lay := lay) hlg
  have hT : sr2lake6PtT (sr2lake6PX lay numR nP) + 40 ≤ 14000 * sr2lake7Q lay Λ ^ 2 := by
    unfold sr2lake6PtT sr2lake6FldT
    have := sr2lake7_Q_pos lay Λ
    nlinarith
  unfold sr2lake6PtRT sr2lake3FillT
  generalize sr2lake6PtT (sr2lake6PX lay numR nP) + 40 = t at hT ⊢
  generalize numR * sr2lake4WT lay + nP + numR = c
  generalize sr2lake7Q lay Λ ^ 2 = q at hT hq ⊢
  have hq1 : 1 ≤ q := le_trans (sr2lake7_Q_pos lay Λ) hq
  nlinarith


theorem sr2lake7_Q_le_sq {lay : Sr2lakLay} {Λ x : ℕ} (hx : x + 1 ≤ sr2lake7Q lay Λ) :
    x ≤ sr2lake7Q lay Λ ^ 2 := by
  have := sr2lake7_Qsq lay Λ
  omega

/-- The TOFF fill time. -/
theorem sr2lake7_ToffRT_le {lay : Sr2lakLay} {Λ : ℕ} (h : Nat.log2 (sr2lagNTb lay) ≤ Λ) :
    sr2lake3ToffRT lay ≤ 50000 * (sr2lagNTb lay + 1) * sr2lake7Q lay Λ ^ 2 := by
  have hl := sr2lake7_ld_Q (lay := lay) h
  have hWT : sr2lake4WT lay + 1 ≤ sr2lake7Q lay Λ := by unfold sr2lake7Q; omega
  have hW2 := sr2lake7_Q_le_sq hWT
  have hq := sr2lake7_Qsq lay Λ
  have hq1 := sr2lake7_Q_pos lay Λ
  have hT : sr2lake3ToffT lay + 40 + 30 ≤ 49000 * sr2lake7Q lay Λ ^ 2 := by
    unfold sr2lake3ToffT
    unfold sr2lake4WT at hW2
    omega
  unfold sr2lake3ToffRT sr2lake3FillT
  generalize sr2lake3ToffT lay + 40 = t at hT ⊢
  generalize hc : sr2lagNTb lay + 1 = c
  generalize sr2lake7Q lay Λ ^ 2 = q at hT hq ⊢
  have hq1 : 1 ≤ q := le_trans hq1 hq
  have hc1 : 1 ≤ c := by omega
  nlinarith [Nat.mul_le_mul_left c hT, Nat.mul_le_mul hc1 hq1]

/-- The etup callback time. -/
theorem sr2lake7_CbT_le (lay : Sr2lakLay) (Λ : ℕ) :
    sr2lake6CbT lay + 1 ≤ 10000 * sr2lake7Q lay Λ ^ 2 := by
  have hX : lay.dX + 1 ≤ sr2lake7Q lay Λ := by unfold sr2lake7Q; omega
  have hZ : lay.dZ + 1 ≤ sr2lake7Q lay Λ := by unfold sr2lake7Q; omega
  have hW : sr2lake4WT lay + 1 ≤ sr2lake7Q lay Λ := by unfold sr2lake7Q; omega
  have h1 := sr2lake7_Qsq lay Λ
  have hq1 := sr2lake7_Q_pos lay Λ
  have hX2 : lay.dX * lay.dX ≤ sr2lake7Q lay Λ ^ 2 := by nlinarith
  have hZ2 : lay.dZ * lay.dZ ≤ sr2lake7Q lay Λ ^ 2 := by nlinarith
  have hW2 : sr2lake4WT lay * sr2lake4WT lay ≤ sr2lake7Q lay Λ ^ 2 := by nlinarith
  have hX1 : lay.dX ≤ sr2lake7Q lay Λ ^ 2 := by omega
  have hZ1 : lay.dZ ≤ sr2lake7Q lay Λ ^ 2 := by omega
  have hW1 : sr2lake4WT lay ≤ sr2lake7Q lay Λ ^ 2 := by omega
  have hq2 : 1 ≤ sr2lake7Q lay Λ ^ 2 := le_trans hq1 h1
  unfold sr2lake6CbT sr2lake6EtT sr2lake6DdT sr2lake6ZT
  generalize sr2lake7Q lay Λ ^ 2 = q at *
  nlinarith

/-- The time of the writer part. -/
theorem sr2lake7_TE_le {lay : Sr2lakLay} {Λ : ℕ} (CW numR numJ nP EB : ℕ)
    (h : Nat.log 2 (numR * nP) ≤ Λ) :
    sr2lkrgTE CW numR numJ nP EB ≤
      CW * (sr2lake7Cnt lay numR numJ nP EB + 1) * sr2lake7Q lay Λ ^ 2 := by
  have hq := sr2lake7_Qsq lay Λ
  have hq1 := sr2lake7_Q_pos lay Λ
  have hl : Nat.log 2 (numR * nP) + 1 ≤ sr2lake7Q lay Λ := by unfold sr2lake7Q; omega
  unfold sr2lkrgTE
  have h2 : (numR * nP + 1) * (Nat.log 2 (numR * nP) + 1) ≤
      (numR * nP + 1) * sr2lake7Q lay Λ := Nat.mul_le_mul_left _ hl
  have h3 : numR * nP + 1 + numR * numJ + EB + 1 ≤ sr2lake7Cnt lay numR numJ nP EB + 2 := by
    unfold sr2lake7Cnt; omega
  have h4 : (numR * nP + 1) * sr2lake7Q lay Λ + numR * numJ + EB + 1 ≤
      (sr2lake7Cnt lay numR numJ nP EB + 1) * sr2lake7Q lay Λ ^ 2 := by
    have hC : numR * nP + numR * numJ + EB + 1 ≤ sr2lake7Cnt lay numR numJ nP EB := by
      unfold sr2lake7Cnt sr2lake6ClNB; omega
    generalize sr2lake7Q lay Λ ^ 2 = q at *
    generalize sr2lake7Q lay Λ = Q at *
    generalize sr2lake7Cnt lay numR numJ nP EB = C at *
    have e1 : (numR * nP + 1) * Q ≤ (numR * nP + 1) * q := Nat.mul_le_mul_left _ hq
    have e2 : numR * numJ ≤ numR * numJ * q := Nat.le_mul_of_pos_right _ (by omega)
    have e3 : EB ≤ EB * q := Nat.le_mul_of_pos_right _ (by omega)
    have e4 : (numR * nP + numR * numJ + EB + 1) * q ≤ C * q := Nat.mul_le_mul_right _ hC
    nlinarith
  calc CW * ((numR * nP + 1) * (Nat.log 2 (numR * nP) + 1) + numR * numJ + nP * 0 + EB + 1 - nP * 0)
      ≤ CW * ((numR * nP + 1) * sr2lake7Q lay Λ + numR * numJ + EB + 1) := by
        apply Nat.mul_le_mul_left; omega
    _ ≤ CW * ((sr2lake7Cnt lay numR numJ nP EB + 1) * sr2lake7Q lay Λ ^ 2) :=
        Nat.mul_le_mul_left _ h4
    _ = _ := by ring

/-- **The core time is `K (Cnt + 1) Q^2`**: counts times a quadratic in the log-size and the
layout widths (`Λ` a bound for the logs, `sr2lake7Q`). -/
theorem sr2lake7_T_le (CW CEt : ℕ) (lay : Sr2lakLay) (numR numJ nP EB Λ : ℕ)
    (hP : Nat.log2 (sr2lake6PX lay numR nP + 1) ≤ Λ) (hN : Nat.log2 (sr2lagNTb lay) ≤ Λ)
    (hL : sr2lake7L lay ≤ Λ) (hE : Nat.log 2 (numR * nP) ≤ Λ) :
    sr2lake6T CW CEt lay numR numJ nP EB ≤
      (CW + 10000 * CEt + 200000) * (sr2lake7Cnt lay numR numJ nP EB + 1) *
        sr2lake7Q lay Λ ^ 2 := by
  have hTE := sr2lake7_TE_le (lay := lay) CW numR numJ nP EB hE
  have hPt := sr2lake7_PtRT_le (lay := lay) numR nP hP
  have hTo := sr2lake7_ToffRT_le (lay := lay) hN
  have hCl := sr2lake7_ClRTB_le lay
  have hCb := sr2lake7_CbT_le lay Λ
  have hq := sr2lake7_Qsq lay Λ
  have hq1 := sr2lake7_Q_pos lay Λ
  have hdX : lay.dX + 1 ≤ sr2lake7Q lay Λ := by unfold sr2lake7Q; omega
  have hdZ : lay.dZ + 1 ≤ sr2lake7Q lay Λ := by unfold sr2lake7Q; omega
  have hWT : sr2lake4WT lay + 1 ≤ sr2lake7Q lay Λ := by unfold sr2lake7Q; omega
  have hLq : (sr2lake7L lay + 1) ^ 2 ≤ sr2lake7Q lay Λ ^ 2 :=
    Nat.pow_le_pow_left (by unfold sr2lake7Q; omega) 2
  have hC1 : numR * sr2lake4WT lay + nP + numR + 1 ≤ sr2lake7Cnt lay numR numJ nP EB + 1 := by
    unfold sr2lake7Cnt; omega
  have hC2 : sr2lagNTb lay + 1 ≤ sr2lake7Cnt lay numR numJ nP EB + 1 := by
    unfold sr2lake7Cnt; omega
  have hC3 : sr2lake6ClNB lay + 1 ≤ sr2lake7Cnt lay numR numJ nP EB + 1 := by
    unfold sr2lake7Cnt; omega
  have hC4 : EB + 1 ≤ sr2lake7Cnt lay numR numJ nP EB + 1 := by
    unfold sr2lake7Cnt; omega
  unfold sr2lake6T
  generalize sr2lake7Q lay Λ ^ 2 = q at *
  generalize sr2lake7Cnt lay numR numJ nP EB = C at *
  have hA1 : 1 ≤ (C + 1) * q := Nat.mul_pos (by omega) (by omega)
  have b1 : sr2lkrgTE CW numR numJ nP EB ≤ CW * ((C + 1) * q) := by
    rw [← Nat.mul_assoc]; exact hTE
  have b2 : sr2lake6PtRT lay numR nP ≤ 30000 * ((C + 1) * q) := by
    calc _ ≤ 30000 * (numR * sr2lake4WT lay + nP + numR + 1) * q := hPt
      _ ≤ 30000 * (C + 1) * q := Nat.mul_le_mul_right q (Nat.mul_le_mul_left _ hC1)
      _ = _ := by ring
  have b3 : sr2lake3ToffRT lay ≤ 50000 * ((C + 1) * q) := by
    calc _ ≤ 50000 * (sr2lagNTb lay + 1) * q := hTo
      _ ≤ 50000 * (C + 1) * q := Nat.mul_le_mul_right q (Nat.mul_le_mul_left _ hC2)
      _ = _ := by ring
  have hq2 : 1 ≤ q := le_trans hq1 hq
  have b4 : sr2lake6ClRTB lay ≤ 40000 * ((C + 1) * q) := by
    have h1 : 30000 * (sr2lake7L lay + 1) ^ 2 + 350 * sr2lake4WT lay + 4000 ≤ 40000 * q := by
      omega
    calc _ ≤ (sr2lake6ClNB lay + 1) * (30000 * (sr2lake7L lay + 1) ^ 2 + 350 * sr2lake4WT lay + 4000) :=
          hCl
      _ ≤ (C + 1) * (40000 * q) := Nat.mul_le_mul hC3 h1
      _ = _ := by ring
  have b5 : CEt * (EB * (sr2lake6CbT lay + 1) + 1) ≤ 10000 * CEt * ((C + 1) * q) := by
    have h1 : EB * (sr2lake6CbT lay + 1) + 1 ≤ 10000 * ((C + 1) * q) := by
      have e1 : EB * (sr2lake6CbT lay + 1) ≤ EB * (10000 * q) := Nat.mul_le_mul_left _ hCb
      have e2 : (EB + 1) * q ≤ (C + 1) * q := Nat.mul_le_mul_right q hC4
      nlinarith
    calc _ ≤ CEt * (10000 * ((C + 1) * q)) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  have hqA : q ≤ (C + 1) * q := Nat.le_mul_of_pos_left q (by omega)
  have b6 : 2 * (lay.dX * 75 + lay.dZ * 75 + 100) + 1000 ≤ 1500 * ((C + 1) * q) := by
    omega
  rw [Nat.mul_assoc]
  generalize (C + 1) * q = A at *
  have hK : (CW + 10000 * CEt + 200000) * A = CW * A + 10000 * CEt * A + 200000 * A := by ring
  rw [hK]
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
# Point-data core, stage C: the fixed pass and RankA (`ModSr2LayAffineKindRamFrPtsCoreC`)

Prefix `sr2lakptC`. **`sr2lakptCC_meets`**: from the record, stage C writes `MIN_F` at `MINF`,
the argmin digits at `ARGF`, the prefix counts `RK[c]` (`c ≤ NCF`) at `RKA`, and keeps every
cell below `FXS`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option maxHeartbeats 8000000 in
/-- **Stage C.** -/
theorem sr2lakptCC_meets {lim : Limits} {P : Program} {p d iFx iRk : ℕ} {xf : Sr2lakptFxIx}
    {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    (hp : P[p]? = some (sr2lakptCC iFx iRk)) (hFx : P[iFx]? = some (sr2lakptFxBody xf))
    (hFxP : Sr2lakptFxProg P xf) (hRk : P[iRk]? = some sr2lakptRkBody)
    (hstd : Std lim) (hd : d + 6 ≤ lim.depth)
    {μ : ℕ → ℤ} {CTX FXS OXS KEY CNT NCF NCO PX PZ : ℕ} {x : Sr2lakptCx}
    (hA : Sr2lakptCAd CTX x lay FXS OXS KEY CNT NCF NCO) (hPX : PX = 17 ^ lay.dX)
    (hR : Sr2lakptCRecAt μ CTX x lay FXS OXS KEY CNT NCF NCO PX PZ)
    (hfr : ∀ i < sr2lagND lay, μ (x.FR + i) = (sr2lagD φ i : ℤ)) (hFC : x.FR + sr2lagND lay ≤ CTX)
    (hsp : x.SC ≤ lim.space)
    (hW : ((NCF + PX + 2 ^ 17 : ℕ) : ℤ) + lim.space ≤ lim.word) :
    Meets lim P p d [(CTX : ℤ)] μ (sr2lakptCTC lay)
      (fun _ μ' => (∀ c < NCF, μ' (x.MINF + c) =
          (sr2lagCodeS lay.mF (sr2lagCA φ (sr2lakptDec lay.mF c)) : ℤ)) ∧
        (∀ c < NCF, ∀ l : Fin lay.dX, μ' (x.ARGF + c * lay.dX + l.val) =
          ((sr2lagCX φ (sr2lakptDec lay.mF c) l).val : ℤ)) ∧
        (∀ c ≤ NCF, μ' (x.RKA + c) = (sr2lakptRkCnt (sr2lakptRkG φ) c : ℤ)) ∧
        ∀ a < FXS, μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lakptCC sr2lakptCTC
  have hRr := hA.r
  have hNCF := hA.ncf
  rw [show sr2lakptCR lay = x.R by rw [hRr]; rfl, show sr2lakptCNF lay = NCF by rw [hNCF]; rfl,
    ← hPX]
  have hsw := hstd.space_le
  have hcw := hstd.const_le
  have hSBO := hA.sbo; have hSBF := hA.sbf; have hMT := hA.mt; have hSH := hA.sh
  have hFXS := hA.fxs; have hMINF := hA.minf; have hARGF := hA.argf; have hRKA := hA.rka
  have hOXS := hA.oxs; have hMINO := hA.mino; have hARGO := hA.argo; have hKEY := hA.key
  have hCNT := hA.cnt; have hRKB := hA.rkb; have hNFO := hA.nfo; have hSC := hA.sc
  have hoP := sr2lakpt_offP_le (lay := lay)
  have r40 : μ ((CTX : ℤ) + 40).toNat = (lay.mF : ℤ) := by
    rw [show ((CTX : ℤ) + 40).toNat = CTX + 40 by omega]; exact hR.e40
  have r42 : μ ((CTX : ℤ) + 42).toNat = (lay.dX : ℤ) := by
    rw [show ((CTX : ℤ) + 42).toNat = CTX + 42 by omega]; exact hR.e42
  have r3 : μ ((CTX : ℤ) + 3).toNat = (x.FR : ℤ) := by
    rw [show ((CTX : ℤ) + 3).toNat = CTX + 3 by omega]; exact hR.c3
  have r48 : μ ((CTX : ℤ) + 48).toNat = (FXS : ℤ) := by
    rw [show ((CTX : ℤ) + 48).toNat = CTX + 48 by omega]; exact hR.e48
  have r46 : μ ((CTX : ℤ) + 46).toNat = (PX : ℤ) := by
    rw [show ((CTX : ℤ) + 46).toNat = CTX + 46 by omega]; exact hR.e46
  have r44 : μ ((CTX : ℤ) + 44).toNat = (NCF : ℤ) := by
    rw [show ((CTX : ℤ) + 44).toNat = CTX + 44 by omega]; exact hR.e44
  have r52 : μ ((CTX : ℤ) + 52).toNat = (x.R : ℤ) := by
    rw [show ((CTX : ℤ) + 52).toNat = CTX + 52 by omega]; exact hR.e52
  have hrad : sr2lagRad lay ≤ x.R := by omega
  have hEnd : sr2lakptTPEnd lay.mF lay.dX (FXS + x.R + lay.mF * lay.dX) NCF ≤ lim.space := by
    unfold sr2lakptTPEnd; rw [sr2lakptTPK_eq]; omega
  light_call (sr2lakptFx_meets (dp := d + 1) hFx hFxP hstd (by omega) (μ := μ) φ (FR := x.FR)
    (SC := FXS) (NX := PX) (NC := NCF) (R := x.R) (fun j hj => hfr j (by omega)) (by omega)
    hrad (by omega) hPX hNCF hEnd hW) using r40, r42, r3, r48, r46, r44, r52
    with r1 μ1 ⟨hM1, hA1, hO1⟩
  have r8 : μ1 ((CTX : ℤ) + 8).toNat = (x.MINF : ℤ) := by
    rw [show ((CTX : ℤ) + 8).toNat = CTX + 8 by omega, hO1 _ (by omega)]; exact hR.c8
  have r10 : μ1 ((CTX : ℤ) + 10).toNat = (x.RKA : ℤ) := by
    rw [show ((CTX : ℤ) + 10).toNat = CTX + 10 by omega, hO1 _ (by omega)]; exact hR.c10
  have r44' : μ1 ((CTX : ℤ) + 44).toNat = (NCF : ℤ) := by
    rw [show ((CTX : ℤ) + 44).toNat = CTX + 44 by omega, hO1 _ (by omega)]; exact hR.e44
  have hNC2 : (2 ^ 17) ^ lay.mF = NCF := by rw [hNCF, ← pow_mul]
  light_call (sr2lakptRk_meets (d := d + 1) hRk hstd (μ := μ1) (A := x.MINF) (RK := x.RKA)
    (n := NCF) (sr2lakptRkG φ) (fun c hc => by rw [hMINF]; exact hM1 c hc)
    (fun c _ => by
      have := sr2lakpt_codeS_lt lay.mF (sr2lagCA φ (sr2lakptDec lay.mF c))
      unfold sr2lakptRkG
      have h2 : ((sr2lagCodeS lay.mF (sr2lagCA φ (sr2lakptDec lay.mF c)) : ℕ) : ℤ) ≤ lim.space := by
        exact_mod_cast (show sr2lagCodeS lay.mF (sr2lagCA φ (sr2lakptDec lay.mF c)) ≤ lim.space
          by omega)
      omega) (by omega) (by omega) (Or.inl (by omega))) using r8, r10, r44'
    with r2 μ2 ⟨-, rfl⟩
  light_set 0
  refine ⟨fun c hc => ?_, fun c hc l => ?_, fun c hc => ?_, fun a ha => ?_⟩ <;> dsimp only
  · rw [sr2lakpt_put_out _ _ _ _ (Or.inl (by omega)), hMINF]
    exact hM1 c hc
  · have hl := l.isLt
    have hcl : c * lay.dX + l.val < NCF * lay.dX := by
      have : (c + 1) * lay.dX ≤ NCF * lay.dX := Nat.mul_le_mul_right _ hc
      rw [add_mul, one_mul] at this; omega
    rw [sr2lakpt_put_out _ _ _ _ (Or.inl (by omega)), hARGF, hMINF]
    exact hA1 c hc l
  · rw [sr2lakpt_put_in _ _ _ _ (by omega)]
  · rw [sr2lakpt_put_out _ _ _ _ (Or.inl (by omega))]
    exact hO1 a ha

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
# Point-data core: `sr2lakptC_noE` (`ModSr2LayAffineKindRamFrPtsCoreNo`)

Prefix `sr2lakptC`. Copy of `sr2lakpt_noE` with the word bound `S + dIn + 2K + R ≤ W` in place of
`5·S + 2K + R ≤ W` (a multiple of the space is not available from a sum-form or a `Need`
bound). Extra facts: `OffP + off ρ β · dIn ≤ ND`, `dX + dZ ≤ dIn`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

section Val

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 16000000 in
/-- **The value of the `−PO` entry expression.** -/
theorem sr2lakptC_noE {n OUT CTX LAY FR SBT s l R : ℕ}
    (hC0 : ν (CTX + 0) = (s : ℤ)) (hC2 : ν (CTX + 2) = (LAY : ℤ)) (hC3 : ν (CTX + 3) = (FR : ℤ))
    (hC4 : ν (CTX + 4) = (SBT : ℤ)) (hCP : CTX + 5 ≤ PB)
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB)
    (hFR : ∀ i < sr2lagND lay, ν (FR + i) = (sr2lagD φ i : ℤ)) (hFP : FR + sr2lagND lay ≤ PB)
    (hSB : ∀ s' < lay.mO, ν (SBT + s') = (sr2lakptSB lay (·.nO) s' : ℤ)) (hSP : SBT + lay.mO ≤ PB)
    (hPS : PB ≤ S) (hs : s < lay.mO) (hl : l < lay.dZ)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hdX : lay.dX ≤ S) (hdZ : lay.dZ ≤ S) (hdIn : lay.dIn ≤ S) (hRHO : lay.RHO ≤ S) (hrad : sr2lagRad lay ≤ R)
    (hW : ((S + lay.dIn + 2 * sr2lakptNoK lay + R : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptNoE lay) [n, OUT, PB, CTX, l]
      (sr2lakptMat (sr2lakptNO φ) s l) (sr2lakptNoT lay R) := by
  have hWn : ∀ x : ℕ, x ≤ S + lay.dIn + 2 * sr2lakptNoK lay + R → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hKQC : sr2lakptLQ lay * sr2lakptLC lay ≤ sr2lakptNoK lay := by unfold sr2lakptNoK; omega
  have hKC : sr2lakptLC lay ≤ sr2lakptNoK lay := by unfold sr2lakptNoK; omega
  have hKT : lay.nTy * (sr2lakptLQ lay * sr2lakptLC lay) ≤ sr2lakptNoK lay := by
    unfold sr2lakptNoK; omega
  have hKn : lay.nTy + 100 ≤ sr2lakptNoK lay := by unfold sr2lakptNoK; omega
  have hKR : 289 * (sr2lakptLR lay + 1) ≤ sr2lakptNoK lay := by unfold sr2lakptNoK; omega
  have hND : sr2lagND lay ≤ S := by omega
  have hdig : ∀ i, sr2lagD φ i < R := fun i => lt_of_lt_of_le (sr2lakpt_D_lt φ i) hrad
  -- the site
  obtain ⟨hβ, hβ1, hβ2⟩ := sr2lakpt_SB_spec lay (·.nO) hs
  set β := sr2lakptSB lay (·.nO) s with hβdef
  set j := lay.blkTy β with hj
  have hjT := hty β hβ
  have htyj : lay.ty β = lay.tys j := rfl
  set q := s - lay.off (·.nO) β with hq
  have hqn : q < (lay.ty β).nO := by omega
  have hqQ : q < (sr2lakptLQ lay) := lt_of_lt_of_le hqn (by rw [htyj]; exact sr2lakpt_le_sumT lay (·.nO) hjT)
  have hρR : (lay.ty β).rho ≤ sr2lakptLR lay := by rw [htyj]; exact sr2lakpt_le_sumT lay (·.rho) hjT
  have hnIn : (lay.ty β).nIn ≤ (sr2lakptLC lay) := by rw [htyj]; exact sr2lakpt_le_sumT lay (·.nIn) hjT
  have hoffO : lay.off (·.nO) β ≤ lay.mO := sr2lakpt_off_mono lay _ hβ.le
  have hoffR := sr2lakpt_offRho_le (lay := lay) hβ
  have hρdIn : lay.off (·.rho) β * lay.dIn ≤ sr2lagND lay := by
    have : lay.off (·.rho) β * lay.dIn ≤ lay.RHO * lay.dIn := Nat.mul_le_mul_right _ hoffR
    have h3 : sr2lagOffT lay = sr2lagOffP lay + lay.RHO * lay.dIn := rfl
    unfold sr2lagND sr2lagOffOF sr2lagOffFF; omega
  have hoP := sr2lakpt_offP_le (lay := lay)
  have hOffP : sr2lagOffP lay = lay.mF * lay.dX := rfl
  have hdXZ : lay.dX + lay.dZ ≤ lay.dIn := by unfold Sr2lakLay.dIn; omega
  have hPρ : sr2lagOffP lay + lay.off (·.rho) β * lay.dIn ≤ sr2lagND lay := by
    have : lay.off (·.rho) β * lay.dIn ≤ lay.RHO * lay.dIn := Nat.mul_le_mul_right _ hoffR
    have h3 : sr2lagOffT lay = sr2lagOffP lay + lay.RHO * lay.dIn := rfl
    unfold sr2lagND sr2lagOffOF sr2lagOffFF; omega
  -- reads of the layout record
  have rH : ∀ e < 28, ν (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) := fun e he =>
    sr2lakqk_seg_hdr hlay he
  have rB : ∀ e < 18, ν (LAY + (28 + 18 * β) + e) = (((sr2lakqBlk lay β).getD e 0 : ℕ) : ℤ) :=
    fun e he => by rw [show LAY + (28 + 18 * β) + e = LAY + (28 + 18 * β + e) by omega]
                   exact sr2lakqk_seg_blk hlay hβ he
  -- levels
  have Gv : ∀ {env : List ℕ} {k x : ℕ}, k < env.length → env.getD k 0 = x →
      x ≤ S + lay.dIn + 2 * (sr2lakptNoK lay) + R → Sr2lnkrexG W S PB D ν (v k) env x 15 :=
    fun hk hx hb => Sr2lnkrexG.vat hk hx (hWn _ hb)
  have Gc : ∀ {env : List ℕ} {x : ℕ}, x ≤ S + lay.dIn + 2 * (sr2lakptNoK lay) + R →
      Sr2lnkrexG W S PB D ν (c x) env x 10 := fun hb => Sr2lnkrexG.c (hWn _ hb)
  set e0 : List ℕ := [n, OUT, PB, CTX, l] with he0
  have G5 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (env := e0) (k := 3) (x := CTX) (by simp [he0])
    (by simp [he0]) (by omega)) (Gc (x := 0) (by omega)) (hWn _ (by omega))) (by omega)
    (Or.inl (by omega)) hC0 (hWn _ (by omega))
  set e1 := e0 ++ [s] with he1
  have G6 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (env := e1) (k := 3) (x := CTX) (by simp [he1, he0])
    (by simp [he1, he0]) (by omega)) (Gc (x := 2) (by omega)) (hWn _ (by omega))) (by omega)
    (Or.inl (by omega)) hC2 (hWn _ (by omega))
  set e2 := e1 ++ [LAY] with he2
  have G7 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (env := e2) (k := 3) (x := CTX) (by simp [he2, he1, he0])
    (by simp [he2, he1, he0]) (by omega)) (Gc (x := 3) (by omega)) (hWn _ (by omega))) (by omega)
    (Or.inl (by omega)) hC3 (hWn _ (by omega))
  set e3 := e2 ++ [FR] with he3
  have G8 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.ldv (Sr2lnkrexG.add
    (Gv (env := e3) (k := 3) (x := CTX) (by simp [he3, he2, he1, he0]) (by simp [he3, he2, he1, he0])
      (by omega)) (Gc (x := 4) (by omega)) (hWn _ (by omega))) (by omega) (Or.inl (by omega)) hC4
      (hWn _ (by omega)))
    (Gv (env := e3) (k := 5) (x := s) (by simp [he3, he2, he1, he0]) (by simp [he3, he2, he1, he0])
      (by omega)) (hWn _ (by omega))) (by omega) (Or.inl (by omega)) (hSB s hs) (hWn _ (by omega))
  set e4 := e3 ++ [β] with he4
  have G9 := Sr2lnkrexG.add (Gv (env := e4) (k := 6) (x := LAY) (by simp [he4, he3, he2, he1, he0])
    (by simp [he4, he3, he2, he1, he0]) (by omega)) (Sr2lnkrexG.add (Gc (x := 28) (by omega))
      (Sr2lnkrexG.mul (Gc (x := 18) (by omega)) (Gv (env := e4) (k := 8) (x := β)
        (by simp [he4, he3, he2, he1, he0]) (by simp [he4, he3, he2, he1, he0]) (by omega))
        (hWn _ (by omega))) (hWn _ (by omega))) (hWn _ (by omega))
  set e5 := e4 ++ [LAY + (28 + 18 * β)] with he5
  have g9 : e5.getD 9 0 = LAY + (28 + 18 * β) := by simp [he5, he4, he3, he2, he1, he0]
  have hl5 : e5.length = 10 := by simp [he5, he4, he3, he2, he1, he0]
  have r0 : ν (LAY + (28 + 18 * β)) = (j : ℤ) := by
    have := rB 0 (by norm_num); simp only [Nat.add_zero] at this; rw [this]; rfl
  have G10 := Sr2lnkrexG.ldv (Gv (env := e5) (k := 9) (by omega) g9 (by omega)) (by omega)
    (Or.inl (by omega)) r0 (hWn j (by omega))
  set e6 := e5 ++ [j] with he6
  have G11 := Sr2lnkrexG.sub (Gv (env := e6) (k := 5) (x := s) (by simp [he6, hl5])
    (by simp [he6, he5, he4, he3, he2, he1, he0]) (by omega))
    (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (env := e6) (k := 9) (by simp [he6, hl5])
      (by rw [he6, sr2lnkrexm_getD_left _ (by omega), g9]) (by omega))
      (Gc (x := 2) (by omega)) (hWn _ (by omega))) (by omega) (Or.inl (by omega))
      (by rw [rB 2 (by norm_num)]; rfl) (hWn (lay.off (·.nO) β) (by omega)))
  set e7 := e6 ++ [q] with he7
  have g9' : ∀ xs : List ℕ, (e5 ++ xs).getD 9 0 = LAY + (28 + 18 * β) := fun xs => by
    rw [sr2lnkrexm_getD_left _ (by omega), g9]
  have G12 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (env := e7) (k := 6) (x := LAY)
    (by simp [he7, he6, hl5]) (by simp [he7, he6, he5, he4, he3, he2, he1, he0]) (by omega))
    (Gc (x := 11) (by omega)) (hWn _ (by omega))) (by omega) (Or.inl (by omega))
    (by rw [rH 11 (by norm_num)]; rfl) (hWn lay.dIn (by omega))
  set e8 := e7 ++ [lay.dIn] with he8
  have hl8 : e8.length = 13 := by simp [he8, he7, he6, hl5]
  have e8_9 : e8.getD 9 0 = LAY + (28 + 18 * β) := by
    rw [show e8 = e5 ++ ([j] ++ [q] ++ [lay.dIn]) by simp [he8, he7, he6]]; exact g9' _
  set base := FR + sr2lagOffP lay + lay.off (·.rho) β * lay.dIn + (lay.dX + l) with hbase
  have G13 := Sr2lnkrexG.add (Sr2lnkrexG.add (Sr2lnkrexG.add
    (Gv (env := e8) (k := 7) (x := FR) (by omega) (by simp [he8, he7, he6, he5, he4, he3, he2, he1, he0])
      (by omega))
    (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (env := e8) (k := 6) (x := LAY) (by omega)
      (by simp [he8, he7, he6, he5, he4, he3, he2, he1, he0]) (by omega)) (Gc (x := 12) (by omega))
      (hWn _ (by omega))) (by omega) (Or.inl (by omega)) (by rw [rH 12 (by norm_num)]; rfl)
      (hWn (sr2lagOffP lay) (by omega))) (hWn _ (by omega)))
    (Sr2lnkrexG.mul (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (env := e8) (k := 9) (by omega) e8_9
      (by omega)) (Gc (x := 3) (by omega)) (hWn _ (by omega))) (by omega) (Or.inl (by omega))
      (by rw [rB 3 (by norm_num)]; rfl) (hWn (lay.off (·.rho) β) (by omega)))
      (Gv (env := e8) (k := 12) (x := lay.dIn) (by omega) (by simp [he8, he7, he6, hl5]) (by omega))
      (hWn _ (by omega))) (hWn _ (by omega)))
    (Sr2lnkrexG.add (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (env := e8) (k := 6) (x := LAY) (by omega)
      (by simp [he8, he7, he6, he5, he4, he3, he2, he1, he0]) (by omega)) (Gc (x := 1) (by omega))
      (hWn _ (by omega))) (by omega) (Or.inl (by omega)) (by rw [rH 1 (by norm_num)]; rfl)
      (hWn lay.dX (by omega)))
      (Gv (env := e8) (k := 4) (x := l) (by omega) (by simp [he8, he7, he6, he5, he4, he3, he2, he1, he0])
        (by omega)) (hWn _ (by omega))) (hWn base (by omega))
  set e9 := e8 ++ [base] with he9
  have hl9 : e9.length = 14 := by simp [he9, hl8]
  have g13 : ∀ xs : List ℕ, (e9 ++ xs).getD 13 0 = base := fun xs => by
    rw [sr2lnkrexm_getD_left _ (by omega)]; simp [he9, hl8]
  have g12 : ∀ xs : List ℕ, (e9 ++ xs).getD 12 0 = lay.dIn := fun xs => by
    rw [sr2lnkrexm_getD_left _ (by omega)]; simp [he9, he8, he7, he6, hl5]
  have g11 : ∀ xs : List ℕ, (e9 ++ xs).getD 11 0 = q := fun xs => by
    rw [sr2lnkrexm_getD_left _ (by omega)]; simp [he9, he8, he7, he6, hl5]
  have g10 : ∀ xs : List ℕ, (e9 ++ xs).getD 10 0 = j := fun xs => by
    rw [sr2lnkrexm_getD_left _ (by omega)]; simp [he9, he8, he7, he6, hl5]
  have htabW : ∀ (f : Sr2lakTy → ℕ), (∀ j' < lay.nTy, f (lay.tys j') ≤ (sr2lakptNoK lay)) →
      (∀ y ∈ sr2lakptTab lay f, (y : ℤ) ≤ W) ∧ ((sr2lakptTab lay f).length : ℤ) ≤ W := by
    intro f hf
    refine ⟨fun y hy => ?_, ?_⟩
    · unfold sr2lakptTab at hy
      obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hy
      exact hWn _ (by have := hf j' (List.mem_range.1 hj'); omega)
    · rw [sr2lakpt_tab_len]; exact hWn _ (by omega)
  have hAK : ∀ j' < lay.nTy, sr2lakptA (lay.tys j') ≤ (sr2lakptNoK lay) := fun j' hj' => by
    have : (lay.tys j').nIn ≤ sr2lakptLC lay := sr2lakpt_le_sumT lay (·.nIn) hj'
    have h2 : sr2lakptA (lay.tys j') ≤ (lay.tys j').nIn := by
      unfold sr2lakptA Sr2lakTy.nIn; omega
    omega
  have hRK : ∀ j' < lay.nTy, (lay.tys j').rho ≤ (sr2lakptNoK lay) := fun j' hj' => by
    have : (lay.tys j').rho ≤ sr2lakptLR lay := sr2lakpt_le_sumT lay (·.rho) hj'
    omega
  have hLtW : (∀ y ∈ sr2lakptLtT lay, (y : ℤ) ≤ W) ∧ ((sr2lakptLtT lay).length : ℤ) ≤ W := by
    refine ⟨fun y hy => ?_, ?_⟩
    · unfold sr2lakptLtT at hy
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
      exact hWn _ (le_trans (ZMod.val_lt _).le (by omega))
    · rw [sr2lakpt_ltT_len]; exact hWn _ (by omega)
  have hAj : (sr2lakptTab lay sr2lakptA).getD j 0 = sr2lakptA (lay.ty β) :=
    sr2lakpt_tab_get lay _ hjT
  have hRj : (sr2lakptTab lay (·.rho)).getD j 0 = (lay.ty β).rho := sr2lakpt_tab_get lay _ hjT
  have hAn : sr2lakptA (lay.ty β) + (lay.ty β).rho = (lay.ty β).nIn := rfl
  have hdIn' : lay.dX + l < lay.dIn := by unfold Sr2lakLay.dIn; omega
  -- the loop body
  have Gbody : ∀ r < (lay.ty β).rho, Sr2lnkrexG W S PB D ν
      (mul (tab (sr2lakptLtT lay)
          (add (add (mul (v 10) (c (sr2lakptLQ lay * sr2lakptLC lay))) (mul (v 11) (c (sr2lakptLC lay))))
            (add (tab (sr2lakptTab lay sr2lakptA) (v 10)) (v 14))))
        (sr2lnkrexmMd 15 (ld (add (v 13) (mul (v 14) (v 12)))) (c 17))) (e9 ++ [r])
      (((lay.ty β).Lt q (sr2lakptA (lay.ty β) + r)).val * (sr2lakptPv φ β r (lay.dX + l) % 17))
      (1000 + 30 * (sr2lakptNoK lay) + 2 * R) := by
    intro r hr
    have hl15 : (e9 ++ [r]).length = 15 := by simp [hl9]
    have g14 : (e9 ++ [r]).getD 14 0 = r := by
      rw [show (14 : ℕ) = e9.length + 0 by omega, sr2lnkrexm_getD_app]; rfl
    have hc : sr2lakptA (lay.ty β) + r < (sr2lakptLC lay) := by omega
    have m1 : j * ((sr2lakptLQ lay) * (sr2lakptLC lay)) + (sr2lakptLQ lay) * (sr2lakptLC lay) ≤ (sr2lakptNoK lay) := by
      have : (j + 1) * ((sr2lakptLQ lay) * (sr2lakptLC lay)) ≤ lay.nTy * ((sr2lakptLQ lay) * (sr2lakptLC lay)) := Nat.mul_le_mul_right _ hjT
      rw [Nat.add_mul, one_mul] at this; omega
    have m2 : q * (sr2lakptLC lay) + (sr2lakptLC lay) ≤ (sr2lakptLQ lay) * (sr2lakptLC lay) := by
      have : (q + 1) * (sr2lakptLC lay) ≤ (sr2lakptLQ lay) * (sr2lakptLC lay) := Nat.mul_le_mul_right _ hqQ
      rw [Nat.add_mul, one_mul] at this; exact this
    have Gi := Sr2lnkrexG.add (Sr2lnkrexG.add
      (Sr2lnkrexG.mul (Gv (k := 10) (by omega) (g10 _) (by omega)) (Gc (x := (sr2lakptLQ lay) * (sr2lakptLC lay)) (by omega))
        (hWn _ (by omega)))
      (Sr2lnkrexG.mul (Gv (k := 11) (by omega) (g11 _) (by omega)) (Gc (x := (sr2lakptLC lay)) (by omega))
        (hWn _ (by omega))) (hWn _ (by omega)))
      (Sr2lnkrexG.add (Sr2lnkrexG.tab (l := sr2lakptTab lay sr2lakptA)
        (Gv (k := 10) (by omega) (g10 _) (by omega)) (htabW _ hAK).1 (htabW _ hAK).2)
        (Gv (k := 14) (by omega) g14 (by omega)) (hWn _ (by rw [hAj]; have := hAK j hjT; omega)))
      (hWn _ (by rw [hAj]; omega))
    rw [hAj] at Gi
    have Gt := Sr2lnkrexG.tab (l := sr2lakptLtT lay) Gi hLtW.1 hLtW.2
    rw [sr2lakpt_ltT_get lay hjT hqQ hc] at Gt
    have hidx := sr2lakpt_P_idx_lt (lay := lay) hβ hr hdIn'
    have hrd : r * lay.dIn ≤ sr2lagND lay := by
      have : (lay.off (·.rho) β + r) * lay.dIn ≤ sr2lagND lay := by omega
      exact le_trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) this
    have haddr : base + r * lay.dIn =
        FR + (sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn + (lay.dX + l)) := by
      rw [hbase]; ring
    have Gl := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (k := 13) (by omega) (g13 _) (by omega))
      (Sr2lnkrexG.mul (Gv (k := 14) (by omega) g14 (by omega))
        (Gv (k := 12) (by omega) (g12 _) (by omega)) (hWn _ (by omega))) (hWn _ (by omega)))
      (by omega) (Or.inl (by omega)) (by rw [haddr]; exact hFR _ hidx)
      (hWn _ (by have := hdig (sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn + (lay.dX + l)); omega))
    have Gd := Sr2lnkrexG.md (hℓ := hl15) Gl (Gc (x := 17) (by omega)) (by norm_num)
      (hWn _ (by have := hdig (sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn + (lay.dX + l)); omega))
    have h16 := ZMod.val_lt ((lay.ty β).Lt q (sr2lakptA (lay.ty β) + r))
    have h17 := Nat.mod_lt (sr2lakptPv φ β r (lay.dX + l)) (show 17 > 0 by norm_num)
    have h16' := ZMod.val_lt ((lay.tys (lay.blkTy β)).Lt q (sr2lakptA (lay.ty β) + r))
    have m3' := Nat.mul_le_mul h16'.le (Nat.mod_lt (sr2lagD φ (sr2lagOffP lay +
      (lay.off (·.rho) β + r) * lay.dIn + (lay.dX + l))) (show 17 > 0 by norm_num)).le
    have m3 := Nat.mul_le_mul h16.le (Nat.mod_lt (sr2lagD φ (sr2lagOffP lay +
      (lay.off (·.rho) β + r) * lay.dIn + (lay.dX + l))) (show 17 > 0 by norm_num)).le
    have Gm := Sr2lnkrexG.mul Gt Gd (hWn _ (by omega))
    refine Gm.mono ?_
    have hds : srDivNatSteps (sr2lagD φ (sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn +
        (lay.dX + l))) 17 ≤ 2 * R + 35 := by
      unfold srDivNatSteps
      have := hdig (sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn + (lay.dX + l)); omega
    rw [sr2lakpt_ltT_len, sr2lakpt_tab_len]
    omega
  -- the sum
  have hX : sr2lakptNoX φ β q l ≤ 256 * (lay.ty β).rho := by
    unfold sr2lakptNoX
    calc _ ≤ ∑ _r ∈ range (lay.ty β).rho, 256 := sum_le_sum fun r _ => by
            have h16 := ZMod.val_lt ((lay.ty β).Lt q (sr2lakptA (lay.ty β) + r))
            have h17 := Nat.mod_lt (sr2lakptPv φ β r (lay.dX + l)) (show 17 > 0 by norm_num)
            have a1 : ((lay.ty β).Lt q (sr2lakptA (lay.ty β) + r)).val ≤ 16 := by omega
            have a2 : sr2lakptPv φ β r (lay.dX + l) % 17 ≤ 16 := by omega
            exact Nat.mul_le_mul a1 a2
      _ = 256 * (lay.ty β).rho := by rw [sum_const, card_range, smul_eq_mul, mul_comm]
  have Gn := Sr2lnkrexG.tab (l := sr2lakptTab lay (·.rho)) (Gv (env := e9) (k := 10) (by omega)
    (by simpa using g10 []) (by omega)) (htabW _ hRK).1 (htabW _ hRK).2
  rw [hRj] at Gn
  have GS := Sr2lnkrexG.sum _ Gn (by have := hWn ((lay.ty β).rho + 1) (by omega); push_cast at this; exact this)
    Gbody (hWn _ (by
      show sr2lakptNoX φ β q l ≤ _
      omega))
  have hXd : ∑ r ∈ range (lay.ty β).rho,
      ((lay.ty β).Lt q (sr2lakptA (lay.ty β) + r)).val * (sr2lakptPv φ β r (lay.dX + l) % 17) =
      sr2lakptNoX φ β q l := rfl
  rw [hXd] at GS
  have GX := Sr2lnkrexG.md (hℓ := hl9) GS (Gc (x := 17) (by omega)) (by norm_num) (hWn _ (by omega))
  have GN := Sr2lnkrexG.sub (Gc (env := e9) (x := 17) (by omega)) GX
  have GT := Sr2lnkrexG.md (hℓ := hl9) GN (Gc (x := 17) (by omega)) (by norm_num) (hWn _ (by omega))
  have hval : (17 - sr2lakptNoX φ β q l % 17) % 17 = sr2lakptMat (sr2lakptNO φ) s l := by
    rw [sr2lakpt_NO_val φ hs hl, sr2lakpt_OS_SB lay hs]
  rw [hval] at GT
  refine (Sr2lnkrexG.lett G5 (Sr2lnkrexG.lett G6 (Sr2lnkrexG.lett G7 (Sr2lnkrexG.lett G8
    (Sr2lnkrexG.lett G9 (Sr2lnkrexG.lett G10 (Sr2lnkrexG.lett G11 (Sr2lnkrexG.lett G12
      (Sr2lnkrexG.lett G13 GT))))))))).mono ?_
  have hmul : (lay.ty β).rho * (1000 + 30 * (sr2lakptNoK lay) + 2 * R + 50) ≤
      sr2lakptLR lay * (2000 + 30 * (sr2lakptNoK lay) + 4 * R) := Nat.mul_le_mul hρR (by omega)
  have hds1 : srDivNatSteps (sr2lakptNoX φ β q l) 17 ≤ 480 * sr2lakptLR lay + 35 := by
    unfold srDivNatSteps; omega
  have hds2 : srDivNatSteps (17 - sr2lakptNoX φ β q l % 17) 17 ≤ 65 := by
    unfold srDivNatSteps; omega
  rw [sr2lakpt_tab_len]
  unfold sr2lakptNoT
  have : sr2lakptLR lay * (2000 + 30 * (sr2lakptNoK lay) + 4 * R) =
      sr2lakptLR lay * (2000 + 30 * sr2lakptNoK lay + 4 * R) := rfl
  omega



end Val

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
# Point-data core: `sr2lakptC_foE` (`ModSr2LayAffineKindRamFrPtsCoreFoE`)

Prefix `sr2lakptC`. Copy of `sr2lakpt_foE` with the word bound `S + dIn + 2K + R ≤ W` in place of
`5·S + 2K + R ≤ W` (a multiple of the space is not available from a sum-form or a `Need`
bound). Extra facts: `OffP + off ρ β · dIn ≤ ND`, `dX + dZ ≤ dIn`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

section Val

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 16000000 in
/-- **The value of the `−PFO` entry expression.** -/
theorem sr2lakptC_foE {n OUT CTX LAY FR SBT s l R : ℕ}
    (hC0 : ν (CTX + 0) = (s : ℤ)) (hC2 : ν (CTX + 2) = (LAY : ℤ)) (hC3 : ν (CTX + 3) = (FR : ℤ))
    (hC4 : ν (CTX + 4) = (SBT : ℤ)) (hCP : CTX + 5 ≤ PB)
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB)
    (hFR : ∀ i < sr2lagND lay, ν (FR + i) = (sr2lagD φ i : ℤ)) (hFP : FR + sr2lagND lay ≤ PB)
    (hSB : ∀ s' < lay.mO, ν (SBT + s') = (sr2lakptSB lay (·.nO) s' : ℤ)) (hSP : SBT + lay.mO ≤ PB)
    (hPS : PB ≤ S) (hs : s < lay.mO) (hl : l < lay.dX)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (hJ : lay.JT ≤ lay.dX + lay.SP) (hJS : lay.JT ≤ S)
    (hdX : lay.dX ≤ S) (hdZ : lay.dZ ≤ S) (hdIn : lay.dIn ≤ S) (hRHO : lay.RHO ≤ S) (hrad : sr2lagRad lay ≤ R)
    (hW : ((S + lay.dIn + 2 * sr2lakptFoK lay + R : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptFoE lay) [n, OUT, PB, CTX, l]
      (sr2lakptMat (sr2lakptNFO φ) s l) (sr2lakptFoT lay R) := by
  have hWn : ∀ x : ℕ, x ≤ S + lay.dIn + 2 * sr2lakptFoK lay + R → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hNK : sr2lakptNoK lay ≤ sr2lakptFoK lay := by unfold sr2lakptFoK; omega
  have hKQC : sr2lakptLQ lay * sr2lakptLC lay ≤ sr2lakptFoK lay := by unfold sr2lakptNoK at hNK; omega
  have hKC : sr2lakptLC lay ≤ sr2lakptFoK lay := by unfold sr2lakptNoK at hNK; omega
  have hKT : lay.nTy * (sr2lakptLQ lay * sr2lakptLC lay) ≤ sr2lakptFoK lay := by
    unfold sr2lakptNoK at hNK; omega
  have hKn : lay.nTy + 100 ≤ sr2lakptFoK lay := by unfold sr2lakptNoK at hNK; omega
  have hKR : 289 * (sr2lakptLR lay + 1) ≤ sr2lakptFoK lay := by unfold sr2lakptNoK at hNK; omega
  have hKJ : 289 * (sr2lakptLJ lay + 1) ≤ sr2lakptFoK lay := by unfold sr2lakptFoK; omega
  have hND : sr2lagND lay ≤ S := by omega
  have hdig : ∀ i, sr2lagD φ i < R := fun i => lt_of_lt_of_le (sr2lakpt_D_lt φ i) hrad
  -- the site
  obtain ⟨hβ, hβ1, hβ2⟩ := sr2lakpt_SB_spec lay (·.nO) hs
  set β := sr2lakptSB lay (·.nO) s with hβdef
  set j := lay.blkTy β with hj
  have hjT := hty β hβ
  have htyj : lay.ty β = lay.tys j := rfl
  set q := s - lay.off (·.nO) β with hq
  have hqn : q < (lay.ty β).nO := by omega
  have hqQ : q < (sr2lakptLQ lay) := lt_of_lt_of_le hqn (by rw [htyj]; exact sr2lakpt_le_sumT lay (·.nO) hjT)
  have hρR : (lay.ty β).rho ≤ sr2lakptLR lay := by rw [htyj]; exact sr2lakpt_le_sumT lay (·.rho) hjT
  have hnJ : (lay.ty β).nJ ≤ sr2lakptLJ lay := by rw [htyj]; exact sr2lakpt_le_sumT lay (·.nJ) hjT
  have hnIn : (lay.ty β).nIn ≤ (sr2lakptLC lay) := by rw [htyj]; exact sr2lakpt_le_sumT lay (·.nIn) hjT
  have hoffO : lay.off (·.nO) β ≤ lay.mO := sr2lakpt_off_mono lay _ hβ.le
  have hoffR := sr2lakpt_offRho_le (lay := lay) hβ
  have hρdIn : lay.off (·.rho) β * lay.dIn ≤ sr2lagND lay := by
    have : lay.off (·.rho) β * lay.dIn ≤ lay.RHO * lay.dIn := Nat.mul_le_mul_right _ hoffR
    have h3 : sr2lagOffT lay = sr2lagOffP lay + lay.RHO * lay.dIn := rfl
    unfold sr2lagND sr2lagOffOF sr2lagOffFF; omega
  have hoP := sr2lakpt_offP_le (lay := lay)
  have hOffP : sr2lagOffP lay = lay.mF * lay.dX := rfl
  have hOffT : sr2lagOffT lay ≤ sr2lagND lay := by unfold sr2lagND sr2lagOffOF sr2lagOffFF; omega
  have hdXZ : lay.dX + lay.dZ ≤ lay.dIn := by unfold Sr2lakLay.dIn; omega
  have hPρ : sr2lagOffP lay + lay.off (·.rho) β * lay.dIn ≤ sr2lagND lay := by
    have : lay.off (·.rho) β * lay.dIn ≤ lay.RHO * lay.dIn := Nat.mul_le_mul_right _ hoffR
    have h3 : sr2lagOffT lay = sr2lagOffP lay + lay.RHO * lay.dIn := rfl
    unfold sr2lagND sr2lagOffOF sr2lagOffFF; omega
  have hoffJ : lay.off (·.nJ) β ≤ lay.JT := sr2lakpt_off_mono lay _ hβ.le
  -- reads of the layout record
  have rH : ∀ e < 28, ν (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) := fun e he =>
    sr2lakqk_seg_hdr hlay he
  have rB : ∀ e < 18, ν (LAY + (28 + 18 * β) + e) = (((sr2lakqBlk lay β).getD e 0 : ℕ) : ℤ) :=
    fun e he => by rw [show LAY + (28 + 18 * β) + e = LAY + (28 + 18 * β + e) by omega]
                   exact sr2lakqk_seg_blk hlay hβ he
  -- levels
  have Gv : ∀ {env : List ℕ} {k x : ℕ}, k < env.length → env.getD k 0 = x →
      x ≤ S + lay.dIn + 2 * (sr2lakptFoK lay) + R → Sr2lnkrexG W S PB D ν (v k) env x 15 :=
    fun hk hx hb => Sr2lnkrexG.vat hk hx (hWn _ hb)
  have Gc : ∀ {env : List ℕ} {x : ℕ}, x ≤ S + lay.dIn + 2 * (sr2lakptFoK lay) + R →
      Sr2lnkrexG W S PB D ν (c x) env x 10 := fun hb => Sr2lnkrexG.c (hWn _ hb)
  set e0 : List ℕ := [n, OUT, PB, CTX, l] with he0
  have G5 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (env := e0) (k := 3) (x := CTX) (by simp [he0])
    (by simp [he0]) (by omega)) (Gc (x := 0) (by omega)) (hWn _ (by omega))) (by omega)
    (Or.inl (by omega)) hC0 (hWn _ (by omega))
  set e1 := e0 ++ [s] with he1
  have G6 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (env := e1) (k := 3) (x := CTX) (by simp [he1, he0])
    (by simp [he1, he0]) (by omega)) (Gc (x := 2) (by omega)) (hWn _ (by omega))) (by omega)
    (Or.inl (by omega)) hC2 (hWn _ (by omega))
  set e2 := e1 ++ [LAY] with he2
  have G7 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (env := e2) (k := 3) (x := CTX) (by simp [he2, he1, he0])
    (by simp [he2, he1, he0]) (by omega)) (Gc (x := 3) (by omega)) (hWn _ (by omega))) (by omega)
    (Or.inl (by omega)) hC3 (hWn _ (by omega))
  set e3 := e2 ++ [FR] with he3
  have G8 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.ldv (Sr2lnkrexG.add
    (Gv (env := e3) (k := 3) (x := CTX) (by simp [he3, he2, he1, he0]) (by simp [he3, he2, he1, he0])
      (by omega)) (Gc (x := 4) (by omega)) (hWn _ (by omega))) (by omega) (Or.inl (by omega)) hC4
      (hWn _ (by omega)))
    (Gv (env := e3) (k := 5) (x := s) (by simp [he3, he2, he1, he0]) (by simp [he3, he2, he1, he0])
      (by omega)) (hWn _ (by omega))) (by omega) (Or.inl (by omega)) (hSB s hs) (hWn _ (by omega))
  set e4 := e3 ++ [β] with he4
  have G9 := Sr2lnkrexG.add (Gv (env := e4) (k := 6) (x := LAY) (by simp [he4, he3, he2, he1, he0])
    (by simp [he4, he3, he2, he1, he0]) (by omega)) (Sr2lnkrexG.add (Gc (x := 28) (by omega))
      (Sr2lnkrexG.mul (Gc (x := 18) (by omega)) (Gv (env := e4) (k := 8) (x := β)
        (by simp [he4, he3, he2, he1, he0]) (by simp [he4, he3, he2, he1, he0]) (by omega))
        (hWn _ (by omega))) (hWn _ (by omega))) (hWn _ (by omega))
  set e5 := e4 ++ [LAY + (28 + 18 * β)] with he5
  have g9 : e5.getD 9 0 = LAY + (28 + 18 * β) := by simp [he5, he4, he3, he2, he1, he0]
  have hl5 : e5.length = 10 := by simp [he5, he4, he3, he2, he1, he0]
  have r0 : ν (LAY + (28 + 18 * β)) = (j : ℤ) := by
    have := rB 0 (by norm_num); simp only [Nat.add_zero] at this; rw [this]; rfl
  have G10 := Sr2lnkrexG.ldv (Gv (env := e5) (k := 9) (by omega) g9 (by omega)) (by omega)
    (Or.inl (by omega)) r0 (hWn j (by omega))
  set e6 := e5 ++ [j] with he6
  have G11 := Sr2lnkrexG.sub (Gv (env := e6) (k := 5) (x := s) (by simp [he6, hl5])
    (by simp [he6, he5, he4, he3, he2, he1, he0]) (by omega))
    (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (env := e6) (k := 9) (by simp [he6, hl5])
      (by rw [he6, sr2lnkrexm_getD_left _ (by omega), g9]) (by omega))
      (Gc (x := 2) (by omega)) (hWn _ (by omega))) (by omega) (Or.inl (by omega))
      (by rw [rB 2 (by norm_num)]; rfl) (hWn (lay.off (·.nO) β) (by omega)))
  set e7 := e6 ++ [q] with he7
  have g9' : ∀ xs : List ℕ, (e5 ++ xs).getD 9 0 = LAY + (28 + 18 * β) := fun xs => by
    rw [sr2lnkrexm_getD_left _ (by omega), g9]
  have G12 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (env := e7) (k := 6) (x := LAY)
    (by simp [he7, he6, hl5]) (by simp [he7, he6, he5, he4, he3, he2, he1, he0]) (by omega))
    (Gc (x := 11) (by omega)) (hWn _ (by omega))) (by omega) (Or.inl (by omega))
    (by rw [rH 11 (by norm_num)]; rfl) (hWn lay.dIn (by omega))
  set e8 := e7 ++ [lay.dIn] with he8
  have hl8 : e8.length = 13 := by simp [he8, he7, he6, hl5]
  have e8_9 : e8.getD 9 0 = LAY + (28 + 18 * β) := by
    rw [show e8 = e5 ++ ([j] ++ [q] ++ [lay.dIn]) by simp [he8, he7, he6]]; exact g9' _
  set base := FR + sr2lagOffP lay + lay.off (·.rho) β * lay.dIn + l with hbase
  have G13 := Sr2lnkrexG.add (Sr2lnkrexG.add (Sr2lnkrexG.add
    (Gv (env := e8) (k := 7) (x := FR) (by omega) (by simp [he8, he7, he6, he5, he4, he3, he2, he1, he0])
      (by omega))
    (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (env := e8) (k := 6) (x := LAY) (by omega)
      (by simp [he8, he7, he6, he5, he4, he3, he2, he1, he0]) (by omega)) (Gc (x := 12) (by omega))
      (hWn _ (by omega))) (by omega) (Or.inl (by omega)) (by rw [rH 12 (by norm_num)]; rfl)
      (hWn (sr2lagOffP lay) (by omega))) (hWn _ (by omega)))
    (Sr2lnkrexG.mul (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (env := e8) (k := 9) (by omega) e8_9
      (by omega)) (Gc (x := 3) (by omega)) (hWn _ (by omega))) (by omega) (Or.inl (by omega))
      (by rw [rB 3 (by norm_num)]; rfl) (hWn (lay.off (·.rho) β) (by omega)))
      (Gv (env := e8) (k := 12) (x := lay.dIn) (by omega) (by simp [he8, he7, he6, hl5]) (by omega))
      (hWn _ (by omega))) (hWn _ (by omega)))
    (Gv (env := e8) (k := 4) (x := l) (by omega) (by simp [he8, he7, he6, he5, he4, he3, he2, he1, he0])
        (by omega)) (hWn base (by omega))
  set e9 := e8 ++ [base] with he9
  have hl9 : e9.length = 14 := by simp [he9, hl8]
  have G14 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (env := e9) (k := 6) (x := LAY) (by omega)
      (by simp [he9, he8, he7, he6, he5, he4, he3, he2, he1, he0]) (by omega)) (Gc (x := 1) (by omega))
      (hWn _ (by omega))) (by omega) (Or.inl (by omega)) (by rw [rH 1 (by norm_num)]; rfl)
      (hWn lay.dX (by omega))
  set e10 := e9 ++ [lay.dX] with he10
  have hl10 : e10.length = 15 := by simp [he10, hl9]
  have e10_9 : e10.getD 9 0 = LAY + (28 + 18 * β) := by
    rw [show e10 = e5 ++ ([j] ++ [q] ++ [lay.dIn] ++ [base] ++ [lay.dX]) by
      simp [he10, he9, he8, he7, he6]]; exact g9' _
  have G15 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (env := e10) (k := 9) (by omega) e10_9
      (by omega)) (Gc (x := 4) (by omega)) (hWn _ (by omega))) (by omega) (Or.inl (by omega))
      (by rw [rB 4 (by norm_num)]; rfl) (hWn (lay.off (·.nJ) β) (by omega))
  set e11 := e10 ++ [lay.off (·.nJ) β] with he11
  have hl11 : e11.length = 16 := by simp [he11, hl10]
  set baseT := FR + sr2lagOffT lay + l with hbaseT
  have G16 := Sr2lnkrexG.add (Sr2lnkrexG.add
    (Gv (env := e11) (k := 7) (x := FR) (by omega)
      (by simp [he11, he10, he9, he8, he7, he6, he5, he4, he3, he2, he1, he0]) (by omega))
    (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (env := e11) (k := 6) (x := LAY) (by omega)
      (by simp [he11, he10, he9, he8, he7, he6, he5, he4, he3, he2, he1, he0]) (by omega))
      (Gc (x := 13) (by omega)) (hWn _ (by omega))) (by omega) (Or.inl (by omega))
      (by rw [rH 13 (by norm_num)]; rfl) (hWn (sr2lagOffT lay) (by omega))) (hWn _ (by omega)))
    (Gv (env := e11) (k := 4) (x := l) (by omega)
      (by simp [he11, he10, he9, he8, he7, he6, he5, he4, he3, he2, he1, he0]) (by omega))
    (hWn baseT (by omega))
  set e12 := e11 ++ [baseT] with he12
  have hl12 : e12.length = 17 := by simp [he12, hl11]
  have gk : ∀ xs : List ℕ, ∀ k < 17, (e12 ++ xs).getD k 0 = e12.getD k 0 := fun xs k hk =>
    sr2lnkrexm_getD_left _ (by omega)
  have g4 : e12.getD 4 0 = l := by simp [he12, he11, he10, he9, he8, he7, he6, he5, he4, he3, he2, he1, he0]
  have g10 : e12.getD 10 0 = j := by simp [he12, he11, he10, he9, he8, he7, he6, hl5]
  have g11 : e12.getD 11 0 = q := by simp [he12, he11, he10, he9, he8, he7, he6, hl5]
  have g12 : e12.getD 12 0 = lay.dIn := by simp [he12, he11, he10, he9, he8, he7, he6, hl5]
  have g13 : e12.getD 13 0 = base := by simp [he12, he11, he10, he9, hl8]
  have g14 : e12.getD 14 0 = lay.dX := by simp [he12, he11, he10, hl9]
  have g15 : e12.getD 15 0 = lay.off (·.nJ) β := by simp [he12, he11, hl10]
  have g16 : e12.getD 16 0 = baseT := by simp [he12, hl11]
  have htabW : ∀ (f : Sr2lakTy → ℕ), (∀ j' < lay.nTy, f (lay.tys j') ≤ (sr2lakptFoK lay)) →
      (∀ y ∈ sr2lakptTab lay f, (y : ℤ) ≤ W) ∧ ((sr2lakptTab lay f).length : ℤ) ≤ W := by
    intro f hf
    refine ⟨fun y hy => ?_, ?_⟩
    · unfold sr2lakptTab at hy
      obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hy
      exact hWn _ (by have := hf j' (List.mem_range.1 hj'); omega)
    · rw [sr2lakpt_tab_len]; exact hWn _ (by omega)
  have hnInK : ∀ j' < lay.nTy, (lay.tys j').nIn ≤ sr2lakptFoK lay := fun j' hj' => by
    have : (lay.tys j').nIn ≤ sr2lakptLC lay := sr2lakpt_le_sumT lay (·.nIn) hj'
    omega
  have hAK : ∀ j' < lay.nTy, sr2lakptA (lay.tys j') ≤ (sr2lakptFoK lay) := fun j' hj' => by
    have h2 : sr2lakptA (lay.tys j') ≤ (lay.tys j').nIn := by
      unfold sr2lakptA Sr2lakTy.nIn; omega
    have := hnInK j' hj'; omega
  have hATK : ∀ j' < lay.nTy, sr2lakptApTp (lay.tys j') ≤ (sr2lakptFoK lay) := fun j' hj' => by
    have h2 : sr2lakptApTp (lay.tys j') ≤ (lay.tys j').nIn := by
      unfold sr2lakptApTp Sr2lakTy.nIn; omega
    have := hnInK j' hj'; omega
  have hRK : ∀ j' < lay.nTy, (lay.tys j').rho ≤ (sr2lakptFoK lay) := fun j' hj' => by
    have : (lay.tys j').rho ≤ sr2lakptLR lay := sr2lakpt_le_sumT lay (·.rho) hj'
    omega
  have hJK : ∀ j' < lay.nTy, (lay.tys j').nJ ≤ (sr2lakptFoK lay) := fun j' hj' => by
    have : (lay.tys j').nJ ≤ sr2lakptLJ lay := sr2lakpt_le_sumT lay (·.nJ) hj'
    omega
  have hLtW : (∀ y ∈ sr2lakptLtT lay, (y : ℤ) ≤ W) ∧ ((sr2lakptLtT lay).length : ℤ) ≤ W := by
    refine ⟨fun y hy => ?_, ?_⟩
    · unfold sr2lakptLtT at hy
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
      exact hWn _ (le_trans (ZMod.val_lt _).le (by omega))
    · rw [sr2lakpt_ltT_len]; exact hWn _ (by omega)
  have hAj : (sr2lakptTab lay sr2lakptA).getD j 0 = sr2lakptA (lay.ty β) :=
    sr2lakpt_tab_get lay _ hjT
  have hATj : (sr2lakptTab lay sr2lakptApTp).getD j 0 = (lay.ty β).ap + (lay.ty β).tp :=
    sr2lakpt_tab_get lay _ hjT
  have hRj : (sr2lakptTab lay (·.rho)).getD j 0 = (lay.ty β).rho := sr2lakpt_tab_get lay _ hjT
  have hJj : (sr2lakptTab lay (·.nJ)).getD j 0 = (lay.ty β).nJ := sr2lakpt_tab_get lay _ hjT
  have hAn : sr2lakptA (lay.ty β) + (lay.ty β).rho = (lay.ty β).nIn := rfl
  have hAn' : sr2lakptA (lay.ty β) = (lay.ty β).ap + (lay.ty β).tp + (lay.ty β).nJ := rfl
  have hdIn' : l < lay.dIn := by unfold Sr2lakLay.dIn; omega
  have m1 : j * ((sr2lakptLQ lay) * (sr2lakptLC lay)) + (sr2lakptLQ lay) * (sr2lakptLC lay) ≤
      (sr2lakptFoK lay) := by
    have : (j + 1) * ((sr2lakptLQ lay) * (sr2lakptLC lay)) ≤
        lay.nTy * ((sr2lakptLQ lay) * (sr2lakptLC lay)) := Nat.mul_le_mul_right _ hjT
    rw [Nat.add_mul, one_mul] at this; omega
  have m2 : q * (sr2lakptLC lay) + (sr2lakptLC lay) ≤ (sr2lakptLQ lay) * (sr2lakptLC lay) := by
    have : (q + 1) * (sr2lakptLC lay) ≤ (sr2lakptLQ lay) * (sr2lakptLC lay) :=
      Nat.mul_le_mul_right _ hqQ
    rw [Nat.add_mul, one_mul] at this; exact this
  -- the index into the `Lt` table at input `c`
  have Gidx : ∀ (f : Sr2lakTy → ℕ) (r : ℕ), (∀ j' < lay.nTy, f (lay.tys j') ≤ sr2lakptFoK lay) →
      f (lay.ty β) + r < sr2lakptLC lay → Sr2lnkrexG W S PB D ν
      (add (add (mul (v 10) (c (sr2lakptLQ lay * sr2lakptLC lay))) (mul (v 11) (c (sr2lakptLC lay))))
        (add (tab (sr2lakptTab lay f) (v 10)) (v 17))) (e12 ++ [r])
      (j * ((sr2lakptLQ lay) * (sr2lakptLC lay)) + q * (sr2lakptLC lay) + (f (lay.ty β) + r))
      (200 + 15 * (lay.nTy + 1)) := by
    intro f r hf hc
    have hl18 : (e12 ++ [r]).length = 18 := by simp [hl12]
    have g17 : (e12 ++ [r]).getD 17 0 = r := by
      rw [show (17 : ℕ) = e12.length + 0 by omega, sr2lnkrexm_getD_app]; rfl
    have hfj : (sr2lakptTab lay f).getD j 0 = f (lay.ty β) := sr2lakpt_tab_get lay _ hjT
    have Gi := Sr2lnkrexG.add (Sr2lnkrexG.add
      (Sr2lnkrexG.mul (Gv (k := 10) (by omega) (by rw [gk _ _ (by omega), g10]) (by omega))
        (Gc (x := (sr2lakptLQ lay) * (sr2lakptLC lay)) (by omega)) (hWn _ (by omega)))
      (Sr2lnkrexG.mul (Gv (k := 11) (by omega) (by rw [gk _ _ (by omega), g11]) (by omega))
        (Gc (x := (sr2lakptLC lay)) (by omega)) (hWn _ (by omega))) (hWn _ (by omega)))
      (Sr2lnkrexG.add (Sr2lnkrexG.tab (l := sr2lakptTab lay f)
        (Gv (k := 10) (by omega) (by rw [gk _ _ (by omega), g10]) (by omega)) (htabW _ hf).1 (htabW _ hf).2)
        (Gv (k := 17) (by omega) g17 (by omega)) (hWn _ (by rw [hfj]; omega)))
      (hWn _ (by rw [hfj]; omega))
    rw [hfj] at Gi
    refine Gi.mono ?_
    rw [sr2lakpt_tab_len]; omega
  -- the J loop body
  have GbJ : ∀ t < (lay.ty β).nJ, Sr2lnkrexG W S PB D ν
      (mul (tab (sr2lakptLtT lay)
          (add (add (mul (v 10) (c (sr2lakptLQ lay * sr2lakptLC lay))) (mul (v 11) (c (sr2lakptLC lay))))
            (add (tab (sr2lakptTab lay sr2lakptApTp) (v 10)) (v 17))))
        (Sr2lnkrexE.lt (add (v 15) (v 17)) (v 14)
          (Sr2lnkrexE.eq (add (v 15) (v 17)) (v 4) (c 1) (c 0))
          (sr2lnkrexmMd 18 (ld (add (v 16) (mul (sub (add (v 15) (v 17)) (v 14)) (v 14)))) (c 17))))
      (e12 ++ [t])
      (((lay.ty β).Lt q ((lay.ty β).ap + (lay.ty β).tp + t)).val * sr2lakptJv φ β t l)
      (1500 + 30 * (sr2lakptFoK lay) + 2 * R) := by
    intro t ht
    have hl18 : (e12 ++ [t]).length = 18 := by simp [hl12]
    have g17 : (e12 ++ [t]).getD 17 0 = t := by
      rw [show (17 : ℕ) = e12.length + 0 by omega, sr2lnkrexm_getD_app]; rfl
    have hcC : sr2lakptApTp (lay.ty β) + t < sr2lakptLC lay := by
      unfold sr2lakptApTp; unfold Sr2lakTy.nIn at hnIn; omega
    have Gt := Sr2lnkrexG.tab (l := sr2lakptLtT lay) (Gidx sr2lakptApTp t hATK hcC) hLtW.1 hLtW.2
    rw [sr2lakpt_ltT_get lay hjT hqQ hcC] at Gt
    have hcJ : lay.off (·.nJ) β + t ≤ lay.JT := by
      have e1 := sr2lakpt_off_succ lay (·.nJ) β
      have e2 := sr2lakpt_off_mono lay (·.nJ) (show β + 1 ≤ lay.nB by omega)
      unfold Sr2lakLay.JT Sr2lakLay.tot; omega
    have Gx : Sr2lnkrexG W S PB D ν (add (v 15) (v 17)) (e12 ++ [t]) (lay.off (·.nJ) β + t) 50 :=
      Sr2lnkrexG.add (Gv (k := 15) (by omega) (by rw [gk _ _ (by omega), g15]) (by omega))
        (Gv (k := 17) (by omega) g17 (by omega)) (hWn _ (by omega))
    have Gy : Sr2lnkrexG W S PB D ν (v 14) (e12 ++ [t]) lay.dX 15 :=
      Gv (k := 14) (by omega) (by rw [gk _ _ (by omega), g14]) (by omega)
    have GJ := Sr2lnkrexG.lt Gx Gy
      (fun _ => Sr2lnkrexG.eq Gx (Gv (k := 4) (by omega) (by rw [gk _ _ (by omega), g4]) (by omega))
        (fun _ => Gc (x := 1) (by omega)) (fun _ => Gc (x := 0) (by omega)))
      (fun hm => by
        have hidx := sr2lakpt_T_idx_lt (lay := lay) hJ hβ ht hm hl
        have haddr : baseT + (lay.off (·.nJ) β + t - lay.dX) * lay.dX =
            FR + (sr2lagOffT lay + (lay.off (·.nJ) β + t - lay.dX) * lay.dX + l) := by
          rw [hbaseT]; ring
        have hpr : (lay.off (·.nJ) β + t - lay.dX) * lay.dX ≤ sr2lagND lay := by omega
        have Gl := Sr2lnkrexG.ldv (Sr2lnkrexG.add
          (Gv (k := 16) (by omega) (by rw [gk _ _ (by omega), g16]) (by omega))
          (Sr2lnkrexG.mul (Sr2lnkrexG.sub Gx Gy) Gy (hWn _ (by omega))) (hWn _ (by omega)))
          (by omega) (Or.inl (by omega)) (by rw [haddr]; exact hFR _ hidx)
          (hWn _ (by have := hdig (sr2lagOffT lay + (lay.off (·.nJ) β + t - lay.dX) * lay.dX + l); omega))
        exact Sr2lnkrexG.md (hℓ := hl18) Gl (Gc (x := 17) (by omega)) (by norm_num)
          (hWn _ (by have := hdig (sr2lagOffT lay + (lay.off (·.nJ) β + t - lay.dX) * lay.dX + l); omega)))
    have hJv : (if lay.off (·.nJ) β + t < lay.dX then (if lay.off (·.nJ) β + t = l then 1 else 0)
        else sr2lagD φ (sr2lagOffT lay + (lay.off (·.nJ) β + t - lay.dX) * lay.dX + l) % 17) =
        sr2lakptJv φ β t l := rfl
    rw [hJv] at GJ
    have hJv16 : sr2lakptJv φ β t l ≤ 16 := by
      unfold sr2lakptJv; split_ifs <;> omega
    have h16 := ZMod.val_lt ((lay.ty β).Lt q ((lay.ty β).ap + (lay.ty β).tp + t))
    have h16' := ZMod.val_lt ((lay.tys (lay.blkTy β)).Lt q ((lay.ty β).ap + (lay.ty β).tp + t))
    have m3 := Nat.mul_le_mul h16.le hJv16
    have m3' := Nat.mul_le_mul h16'.le hJv16
    have m4 := Nat.mul_le_mul (ZMod.val_lt ((lay.tys (lay.blkTy β)).Lt q
      (sr2lakptApTp (lay.ty β) + t))).le hJv16
    have m4' := Nat.mul_le_mul (ZMod.val_lt ((lay.tys j).Lt q
      (sr2lakptApTp (lay.ty β) + t))).le hJv16
    have Gm := Sr2lnkrexG.mul Gt GJ (hWn _ (by omega))
    refine Gm.mono ?_
    have hds : srDivNatSteps (sr2lagD φ (sr2lagOffT lay + (lay.off (·.nJ) β + t - lay.dX) * lay.dX + l))
        17 ≤ 2 * R + 35 := by
      unfold srDivNatSteps
      have := hdig (sr2lagOffT lay + (lay.off (·.nJ) β + t - lay.dX) * lay.dX + l); omega
    rw [sr2lakpt_ltT_len]
    have := le_max_left (10 + 15 + 12 + max 10 10) (15 + 15 + 20 + 15 + 15 + (50 + 15 + 27 + 15 + 20) + 20 + 15 + 10 + 200 +
      srDivNatSteps (sr2lagD φ (sr2lagOffT lay + (lay.off (·.nJ) β + t - lay.dX) * lay.dX + l)) 17)
    have := max_le (show 50 + 15 + 12 + max 10 10 ≤ 2 * R + 600 by omega)
      (show 15 + 15 + 20 + 15 + 15 + (50 + 15 + 27 + 15 + 20) + 20 + 15 + 10 + 200 +
        srDivNatSteps (sr2lagD φ (sr2lagOffT lay + (lay.off (·.nJ) β + t - lay.dX) * lay.dX + l)) 17
        ≤ 2 * R + 600 by omega)
    omega
  -- the P loop body
  have GbP : ∀ r < (lay.ty β).rho, Sr2lnkrexG W S PB D ν
      (mul (tab (sr2lakptLtT lay)
          (add (add (mul (v 10) (c (sr2lakptLQ lay * sr2lakptLC lay))) (mul (v 11) (c (sr2lakptLC lay))))
            (add (tab (sr2lakptTab lay sr2lakptA) (v 10)) (v 17))))
        (sr2lnkrexmMd 18 (ld (add (v 13) (mul (v 17) (v 12)))) (c 17))) (e12 ++ [r])
      (((lay.ty β).Lt q (sr2lakptA (lay.ty β) + r)).val * (sr2lakptPv φ β r l % 17))
      (1500 + 30 * (sr2lakptFoK lay) + 2 * R) := by
    intro r hr
    have hl18 : (e12 ++ [r]).length = 18 := by simp [hl12]
    have g17 : (e12 ++ [r]).getD 17 0 = r := by
      rw [show (17 : ℕ) = e12.length + 0 by omega, sr2lnkrexm_getD_app]; rfl
    have hcC : sr2lakptA (lay.ty β) + r < sr2lakptLC lay := by omega
    have Gt := Sr2lnkrexG.tab (l := sr2lakptLtT lay) (Gidx sr2lakptA r hAK hcC) hLtW.1 hLtW.2
    rw [sr2lakpt_ltT_get lay hjT hqQ hcC] at Gt
    have hidx := sr2lakpt_P_idx_lt (lay := lay) hβ hr hdIn'
    have hrd : r * lay.dIn ≤ sr2lagND lay := by
      have : (lay.off (·.rho) β + r) * lay.dIn ≤ sr2lagND lay := by omega
      exact le_trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) this
    have haddr : base + r * lay.dIn =
        FR + (sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn + l) := by
      rw [hbase]; ring
    have Gl := Sr2lnkrexG.ldv (Sr2lnkrexG.add
      (Gv (k := 13) (by omega) (by rw [gk _ _ (by omega), g13]) (by omega))
      (Sr2lnkrexG.mul (Gv (k := 17) (by omega) g17 (by omega))
        (Gv (k := 12) (by omega) (by rw [gk _ _ (by omega), g12]) (by omega)) (hWn _ (by omega)))
        (hWn _ (by omega)))
      (by omega) (Or.inl (by omega)) (by rw [haddr]; exact hFR _ hidx)
      (hWn _ (by have := hdig (sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn + l); omega))
    have Gd := Sr2lnkrexG.md (hℓ := hl18) Gl (Gc (x := 17) (by omega)) (by norm_num)
      (hWn _ (by have := hdig (sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn + l); omega))
    have h16 := ZMod.val_lt ((lay.ty β).Lt q (sr2lakptA (lay.ty β) + r))
    have h16' := ZMod.val_lt ((lay.tys (lay.blkTy β)).Lt q (sr2lakptA (lay.ty β) + r))
    have m3' := Nat.mul_le_mul h16'.le (Nat.mod_lt (sr2lagD φ (sr2lagOffP lay +
      (lay.off (·.rho) β + r) * lay.dIn + l)) (show 17 > 0 by norm_num)).le
    have m3 := Nat.mul_le_mul h16.le (Nat.mod_lt (sr2lagD φ (sr2lagOffP lay +
      (lay.off (·.rho) β + r) * lay.dIn + l)) (show 17 > 0 by norm_num)).le
    have Gm := Sr2lnkrexG.mul Gt Gd (hWn _ (by omega))
    refine Gm.mono ?_
    have hds : srDivNatSteps (sr2lagD φ (sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn + l))
        17 ≤ 2 * R + 35 := by
      unfold srDivNatSteps
      have := hdig (sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn + l); omega
    rw [sr2lakpt_ltT_len]
    omega
  -- the sums
  have hFJ : sr2lakptFoJ φ β q l ≤ 256 * (lay.ty β).nJ := by
    unfold sr2lakptFoJ
    calc _ ≤ ∑ _r ∈ range (lay.ty β).nJ, 256 := sum_le_sum fun t _ => by
            have h16 := ZMod.val_lt ((lay.ty β).Lt q ((lay.ty β).ap + (lay.ty β).tp + t))
            have a1 : ((lay.ty β).Lt q ((lay.ty β).ap + (lay.ty β).tp + t)).val ≤ 16 := by omega
            have a2 : sr2lakptJv φ β t l ≤ 16 := by unfold sr2lakptJv; split_ifs <;> omega
            exact Nat.mul_le_mul a1 a2
      _ = 256 * (lay.ty β).nJ := by rw [sum_const, card_range, smul_eq_mul, mul_comm]
  have hFP : sr2lakptFoP φ β q l ≤ 256 * (lay.ty β).rho := by
    unfold sr2lakptFoP
    calc _ ≤ ∑ _r ∈ range (lay.ty β).rho, 256 := sum_le_sum fun r _ => by
            have h16 := ZMod.val_lt ((lay.ty β).Lt q (sr2lakptA (lay.ty β) + r))
            have h17 := Nat.mod_lt (sr2lakptPv φ β r l) (show 17 > 0 by norm_num)
            have a1 : ((lay.ty β).Lt q (sr2lakptA (lay.ty β) + r)).val ≤ 16 := by omega
            have a2 : sr2lakptPv φ β r l % 17 ≤ 16 := by omega
            exact Nat.mul_le_mul a1 a2
      _ = 256 * (lay.ty β).rho := by rw [sum_const, card_range, smul_eq_mul, mul_comm]
  have GnJ := Sr2lnkrexG.tab (l := sr2lakptTab lay (·.nJ)) (Gv (env := e12) (k := 10) (by omega)
    g10 (by omega)) (htabW _ hJK).1 (htabW _ hJK).2
  rw [hJj] at GnJ
  have GSJ := Sr2lnkrexG.sum _ GnJ (by have := hWn ((lay.ty β).nJ + 1) (by omega); push_cast at this; exact this)
    GbJ (hWn _ (by show sr2lakptFoJ φ β q l ≤ _; omega))
  have GnR := Sr2lnkrexG.tab (l := sr2lakptTab lay (·.rho)) (Gv (env := e12) (k := 10) (by omega)
    g10 (by omega)) (htabW _ hRK).1 (htabW _ hRK).2
  rw [hRj] at GnR
  have GSP := Sr2lnkrexG.sum _ GnR (by have := hWn ((lay.ty β).rho + 1) (by omega); push_cast at this; exact this)
    GbP (hWn _ (by show sr2lakptFoP φ β q l ≤ _; omega))
  have hXJ : ∑ t ∈ range (lay.ty β).nJ,
      ((lay.ty β).Lt q ((lay.ty β).ap + (lay.ty β).tp + t)).val * sr2lakptJv φ β t l =
      sr2lakptFoJ φ β q l := rfl
  have hXP : ∑ r ∈ range (lay.ty β).rho,
      ((lay.ty β).Lt q (sr2lakptA (lay.ty β) + r)).val * (sr2lakptPv φ β r l % 17) =
      sr2lakptFoP φ β q l := rfl
  rw [hXJ] at GSJ
  rw [hXP] at GSP
  have GA := Sr2lnkrexG.add GSJ GSP (hWn _ (by omega))
  have hXd : sr2lakptFoJ φ β q l + sr2lakptFoP φ β q l = sr2lakptFoX φ β q l := rfl
  rw [hXd] at GA
  have hFX : sr2lakptFoX φ β q l ≤ 256 * (lay.ty β).nJ + 256 * (lay.ty β).rho := by
    rw [← hXd]; omega
  have GX := Sr2lnkrexG.md (hℓ := hl12) GA (Gc (x := 17) (by omega)) (by norm_num) (hWn _ (by omega))
  have GN := Sr2lnkrexG.sub (Gc (env := e12) (x := 17) (by omega)) GX
  have GT := Sr2lnkrexG.md (hℓ := hl12) GN (Gc (x := 17) (by omega)) (by norm_num) (hWn _ (by omega))
  have hval : (17 - sr2lakptFoX φ β q l % 17) % 17 = sr2lakptMat (sr2lakptNFO φ) s l := by
    rw [sr2lakpt_NFO_val φ hs hl, sr2lakpt_OS_SB lay hs]
  rw [hval] at GT
  refine (Sr2lnkrexG.lett G5 (Sr2lnkrexG.lett G6 (Sr2lnkrexG.lett G7 (Sr2lnkrexG.lett G8
    (Sr2lnkrexG.lett G9 (Sr2lnkrexG.lett G10 (Sr2lnkrexG.lett G11 (Sr2lnkrexG.lett G12
      (Sr2lnkrexG.lett G13 (Sr2lnkrexG.lett G14 (Sr2lnkrexG.lett G15 (Sr2lnkrexG.lett G16
        GT)))))))))))).mono ?_
  have hR272 : 272 ≤ R := by
    have := Nat.factorial_pos lay.nmax
    unfold sr2lagRad at hrad; omega
  have hmJ := Nat.mul_le_mul hnJ (show 1500 + 30 * sr2lakptFoK lay + 2 * R + 50 + 500 ≤
    2000 + 30 * sr2lakptFoK lay + 4 * R by omega)
  have hmR := Nat.mul_le_mul hρR (show 1500 + 30 * sr2lakptFoK lay + 2 * R + 50 + 500 ≤
    2000 + 30 * sr2lakptFoK lay + 4 * R by omega)
  rw [Nat.mul_add (lay.ty β).nJ] at hmJ
  rw [Nat.mul_add (lay.ty β).rho] at hmR
  have hds1 : srDivNatSteps (sr2lakptFoX φ β q l) 17 ≤ 452 * (lay.ty β).nJ + 452 * (lay.ty β).rho + 35 := by
    unfold srDivNatSteps; omega
  have hds2 : srDivNatSteps (17 - sr2lakptFoX φ β q l % 17) 17 ≤ 65 := by
    unfold srDivNatSteps; omega
  rw [sr2lakpt_tab_len, sr2lakpt_tab_len]
  unfold sr2lakptFoT
  rw [Nat.add_mul (sr2lakptLR lay)]
  omega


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
# Point-data core: the omitted pass and the `−PFO` fill with the site-block table in the core's
scratch (`ModSr2LayAffineKindRamFrPtsCoreOx`)

Prefix `sr2lakptC`. `sr2lakptOx_meets` and `sr2lakptFo_fill` ask for the site-block table `SBT`
below the context record (`SBT + mO ≤ CTX`); in the core's memory plan it lies above it
(`SBO = CTX + 64`). Both fills keep `[CTX + 2, TAB)`, so the same proofs go through with
`CTX + 2 ≤ SBT` and `SBT + mO ≤ TAB`: `sr2lakptCOx_meets`, `sr2lakptCFo_fill`. They also use the
sharpened entry lemmas `sr2lakptC_noE`/`sr2lakptC_foE` (ModSr2LayAffineKindRamFrPtsCoreNo/FoE): word
bound `space + dIn + 2K + R` instead of `5·space + 2K + R`, so that it follows from a sum-form bound.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option maxHeartbeats 8000000 in
/-- **The omitted global pass**, with the site-block table above the counters (`CTX + 2 ≤ SBT`,
`SBT + mO ≤ SC`) instead of below `CTX` (copy of `sr2lakptOx_meets`). -/
theorem sr2lakptCOx_meets {lim : Limits} {P : Program} {p dp : ℕ} {lay : Sr2lakLay}
    {x : Sr2lakptOxIx} (hp : P[p]? = some (sr2lakptOxBody x)) (hP : Sr2lakptOxProg P x lay)
    (hstd : Std lim) (hdp : dp + 5 ≤ lim.depth) {μ : ℕ → ℤ}
    (φ : Sr2lakDig lay) {SC NX NC CTX LAY FR SBT R : ℕ}
    (hC2 : μ (CTX + 2) = (LAY : ℤ)) (hC3 : μ (CTX + 3) = (FR : ℤ))
    (hC4 : μ (CTX + 4) = (SBT : ℤ)) (hCS : CTX + 5 ≤ SC)
    (hlay : Seg μ LAY (sr2lakqLay lay)) (hLC : LAY + (28 + 18 * lay.nB) ≤ CTX)
    (hFR : ∀ i < sr2lagND lay, μ (FR + i) = (sr2lagD φ i : ℤ)) (hFC : FR + sr2lagND lay ≤ CTX)
    (hSB : ∀ s < lay.mO, μ (SBT + s) = (sr2lakptSB lay (·.nO) s : ℤ)) (hSB0 : CTX + 2 ≤ SBT)
    (hSC : SBT + lay.mO ≤ SC)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hdX : lay.dX ≤ lim.space) (hdZ : lay.dZ ≤ lim.space) (hdIn : lay.dIn ≤ lim.space) (hRHO : lay.RHO ≤ lim.space)
    (hrad : sr2lagRad lay ≤ R) (hNX : NX = 17 ^ lay.dZ) (hNC : NC = 2 ^ (17 * lay.mO))
    (hsp : sr2lakptTPEnd lay.mO lay.dZ (SC + lay.mO * lay.dZ) NC ≤ lim.space)
    (hW : ((NC + NX + 2 ^ 17 : ℕ) : ℤ) + lim.space ≤ lim.word)
    (hW2 : ((lim.space + lay.dIn + 2 * sr2lakptNoK lay + R : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p dp [(lay.mO : ℤ), (lay.dZ : ℤ), (SC : ℤ), (NX : ℤ), (NC : ℤ), (CTX : ℤ)]
      μ (sr2lakptOxT lay R NX NC) fun _ μ' =>
      (∀ c < NC, μ' (SC + lay.mO * lay.dZ + c) =
        (sr2lagCodeS lay.mO (sr2lagPRep φ (sr2lakptDec lay.mO c)) : ℤ)) ∧
      (∀ c < NC, ∀ l < lay.dZ, μ' (SC + lay.mO * lay.dZ + NC + c * lay.dZ + l) =
        sr2lakptDig (sr2lakptArgB (sr2lakptGP lay.mO lay.dZ (sr2lakptMat (sr2lakptNO φ)) c)
          NC NX) l) ∧
      ∀ a < SC, (a < CTX ∨ CTX + 2 ≤ a) → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lakptOxBody sr2lakptOxT
  have hsw := hstd.space_le
  have hcw := hstd.const_le
  obtain ⟨n, hn⟩ : ∃ q, lay.mO * lay.dZ = q := ⟨_, rfl⟩
  rw [hn] at hsp ⊢
  have hnw : ((lay.mO : ℤ) * (lay.dZ : ℤ)) = (n : ℤ) := by rw [← hn]; push_cast; ring
  have h0 : (0 : ℤ) ≤ (lay.mO : ℤ) * (lay.dZ : ℤ) := by positivity
  have hEnd : SC + n + NC + 2228513 ≤ lim.space := by
    unfold sr2lakptTPEnd at hsp; rw [sr2lakptTPK_eq] at hsp; omega
  have hn1 : lay.mO * 1 * lay.dZ = n := by rw [mul_one, hn]
  -- 1. the matrix of `−PO` at `SC`
  have hf := sr2lkrf2_meets (lim := lim) (P := P) (d := dp + 1) (D := 60) (μ := μ) (n1 := lay.mO)
    (n2 := 1) (nc := lay.dZ) (TAB := SC) (PB := SC + n) (CTX := CTX)
    (tE := sr2lakptNoT lay R) (f := fun s _ l => sr2lakptMat (sr2lakptNO φ) s l)
    hP.f2 hP.fx hP.eNo hP.div hP.pow hP.log (by omega) (by rw [hn1]) (sr2lakpt_noE_dep lay)
    (by omega) (by rw [mul_one]; omega)
    hsw (by omega) (fun s hs l₂ hl₂ l hl ν hag hν0 _ => by
      have hag' : ∀ a, a < CTX ∨ (CTX + 2 ≤ a ∧ a < SC) → ν a = μ a := fun a ha =>
        hag a ⟨by omega, by rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]⟩
      exact sr2lakptC_noE φ (S := lim.space) (PB := SC + n) (D := 60) (s := s) (l := l) (R := R)
        hν0 (by rw [hag' _ (Or.inr ⟨by omega, by omega⟩), hC2])
        (by rw [hag' _ (Or.inr ⟨by omega, by omega⟩), hC3])
        (by rw [hag' _ (Or.inr ⟨by omega, by omega⟩), hC4]) (by omega)
        (fun i hi => by
          have : i < 28 + 18 * lay.nB := by rwa [sr2lakqk_lay_len] at hi
          rw [hag' _ (Or.inl (by omega))]; exact hlay i hi) (by omega)
        (fun i hi => by rw [hag' _ (Or.inl (by omega))]; exact hFR i hi) (by omega)
        (fun s' hs' => by rw [hag' _ (Or.inr ⟨by omega, by omega⟩)]; exact hSB s' hs') (by omega)
        (by omega) hs hl hty hdX hdZ hdIn hRHO hrad hW2)
  light_call hf using hnw, hn1 with r1 μ1 ⟨-, hM, hO1⟩
  have rMAT : ∀ s < lay.mO, ∀ l < lay.dZ, μ1 (SC + s * lay.dZ + l) =
      (sr2lakptMat (sr2lakptNO φ) s l : ℤ) := fun s hs l hl => by
    have := hM s hs 0 (by omega) l hl
    simpa only [mul_one, add_zero] using this
  light_call (sr2lakptTP_meets (lim := lim) (P := P) (dp := dp + 1) hP.tp hP.toSr2lakptTPProg hstd
    (by omega) (μ := μ1) (m := lay.mO) (d := lay.dZ) (MAT := SC) (SC := SC + n) (NX := NX)
    (NC := NC) (mat := sr2lakptMat (sr2lakptNO φ)) rMAT
    (fun s _ l _ => sr2lakpt_mat_lt _ s l) (by omega) hNC hsp hW) using hnw, sr2lakptTPT
    with r2 μ2 ⟨hN, hA, hO⟩
  have hNX0 : 0 < NX := by rw [hNX]; positivity
  refine ⟨fun c hc => ?_, fun c hc l hl => ?_, fun a ha hout => ?_⟩
  · show μ2 _ = _
    rw [hN c hc, hNC, ← sr2lakpt_glob_pure φ (hNC ▸ hc), hNX]
  · show μ2 _ = _
    exact hA hNX0 c hc l hl
  · show μ2 a = μ a
    rw [hO a (by omega)]
    exact hO1 a ⟨by omega, by rcases hout with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl ⟨h, ha⟩)]⟩

set_option maxHeartbeats 8000000 in
/-- (Copy of `sr2lakptFo_fill` with the site-block table above the counters.) **The `−PFO` matrix fill**: `TAB[s·dX + l] = NFO[s, l]` (the two-index fill with `n1 = mO`,
`n2 = 1`, `nc = dX`, context `CTX = [s, ·, LAY, FR, SBT]`). -/
theorem sr2lakptCFo_fill {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d : ℕ} {lay : Sr2lakLay}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptFoE lay)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (φ : Sr2lakDig lay) {μ : ℕ → ℤ} {TAB PB CTX LAY FR SBT R : ℕ}
    (hC2 : μ (CTX + 2) = (LAY : ℤ)) (hC3 : μ (CTX + 3) = (FR : ℤ))
    (hC4 : μ (CTX + 4) = (SBT : ℤ)) (hCT : CTX + 5 ≤ TAB)
    (hlay : Seg μ LAY (sr2lakqLay lay)) (hLC : LAY + (28 + 18 * lay.nB) ≤ CTX)
    (hFR : ∀ i < sr2lagND lay, μ (FR + i) = (sr2lagD φ i : ℤ)) (hFC : FR + sr2lagND lay ≤ CTX)
    (hSB : ∀ s < lay.mO, μ (SBT + s) = (sr2lakptSB lay (·.nO) s : ℤ)) (hSB0 : CTX + 2 ≤ SBT)
    (hSC : SBT + lay.mO ≤ TAB)
    (hTP : TAB + lay.mO * lay.dX ≤ PB) (hsp : PB + 60 ≤ lim.space) (hmO : lay.mO ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (hJ : lay.JT ≤ lay.dX + lay.SP)
    (hJS : lay.JT ≤ lim.space)
    (hdX : lay.dX ≤ lim.space) (hdZ : lay.dZ ≤ lim.space) (hdIn : lay.dIn ≤ lim.space)
    (hRHO : lay.RHO ≤ lim.space) (hrad : sr2lagRad lay ≤ R)
    (hW2 : ((lim.space + lay.dIn + 2 * sr2lakptFoK lay + R : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(lay.mO : ℤ), (1 : ℤ), (lay.dX : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T lay.mO 1 lay.dX (sr2lakptFoT lay R)) fun res μ' => res = 0 ∧
      (∀ s < lay.mO, ∀ l < lay.dX,
        μ' (TAB + s * lay.dX + l) = (sr2lakptMat (sr2lakptNFO φ) s l : ℤ)) ∧
      ∀ a, Sr2lkrf2Out CTX TAB (lay.mO * 1 * lay.dX) PB a → μ' a = μ a := by
  have hf := sr2lkrf2_meets (lim := lim) (P := P) (p := p) (d := d) (D := 60) (μ := μ)
    (n1 := lay.mO) (n2 := 1) (nc := lay.dX) (TAB := TAB) (PB := PB) (CTX := CTX)
    (tE := sr2lakptFoT lay R) (f := fun s _ l => sr2lakptMat (sr2lakptNFO φ) s l)
    hp hX hE hdiv hpow hlog (by omega) (by rw [mul_one]; omega) (sr2lakpt_foE_dep lay)
    hsp (by rw [mul_one]; exact hmO) hsw hd (fun s hs l₂ hl₂ l hl ν hag hν0 _ => by
      have hag' : ∀ a, a < CTX ∨ (CTX + 2 ≤ a ∧ a < TAB) → ν a = μ a := fun a ha =>
        hag a ⟨by omega, by rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]⟩
      exact sr2lakptC_foE φ (S := lim.space) (PB := PB) (D := 60) (s := s) (l := l) (R := R)
        hν0 (by rw [hag' _ (Or.inr ⟨by omega, by omega⟩), hC2])
        (by rw [hag' _ (Or.inr ⟨by omega, by omega⟩), hC3])
        (by rw [hag' _ (Or.inr ⟨by omega, by omega⟩), hC4]) (by omega)
        (fun i hi => by
          have : i < 28 + 18 * lay.nB := by rwa [sr2lakqk_lay_len] at hi
          rw [hag' _ (Or.inl (by omega))]; exact hlay i hi) (by omega)
        (fun i hi => by rw [hag' _ (Or.inl (by omega))]; exact hFR i hi) (by omega)
        (fun s' hs' => by rw [hag' _ (Or.inr ⟨by omega, by omega⟩)]; exact hSB s' hs') (by omega)
        (by omega) hs hl hty hJ hJS hdX hdZ hdIn hRHO hrad hW2)
  refine hf.mono le_rfl fun r μ' ⟨h0, hM, hO⟩ => ⟨h0, fun s hs l hl => ?_, hO⟩
  have := hM s hs 0 (by omega) l hl
  simpa only [mul_one, add_zero] using this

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
# Point-data core, stage D: the omitted pass, the KEY table and RankB
(`ModSr2LayAffineKindRamFrPtsCoreD`)

Prefix `sr2lakptC`. **`sr2lakptCD_meets`**: from the record and the `SBO` table, stage D writes
`MIN_O` at `MINO`, the argmin digits at `ARGO`, the KEY table at `KEY` (contract
`Sr2lakptKeyH`), RankB at `RKB` (and the counters at `CNT`), and keeps every cell below `OXS`
except the fill counters `CTX, CTX + 1`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option maxHeartbeats 8000000 in
/-- **Stage D.** -/
theorem sr2lakptCD_meets {lim : Limits} {P : Program} {p d iOx iK iRb : ℕ} {xo : Sr2lakptOxIx}
    {T lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {cK : Sr2lakLay → ℕ → List Stmt} {TK DK WK : Sr2lakLay → ℕ}
    (hKey : Sr2lakptKeyH cK TK DK WK) (hTy : Sr2lakptSameTy T lay)
    (hp : P[p]? = some (sr2lakptCD iOx iK iRb)) (hOx : P[iOx]? = some (sr2lakptOxBody xo))
    (hOxP : Sr2lakptOxProg P xo lay) (hcK : Sr2lakptCode (cK T) P iK)
    (hRb : P[iRb]? = some sr2lakptRbBody)
    (hstd : Std lim) (hd : d + 6 ≤ lim.depth)
    {μ : ℕ → ℤ} {CTX FXS OXS KEY CNT NCF NCO PX PZ : ℕ} {x : Sr2lakptCx}
    (hA : Sr2lakptCAd CTX x lay FXS OXS KEY CNT NCF NCO) (hPZ : PZ = 17 ^ lay.dZ)
    (hR : Sr2lakptCRecAt μ CTX x lay FXS OXS KEY CNT NCF NCO PX PZ)
    (hlay : Seg μ x.LAY (sr2lakqLay lay)) (hLC : x.LAY + (sr2lakqLay lay).length ≤ CTX)
    (hfr : ∀ i < sr2lagND lay, μ (x.FR + i) = (sr2lagD φ i : ℤ)) (hFC : x.FR + sr2lagND lay ≤ CTX)
    (hSB : ∀ s < lay.mO, μ (x.SBO + s) = (sr2lakptSB lay (·.nO) s : ℤ))
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hsp : x.SC ≤ lim.space) (hDK : CNT + DK lay ≤ lim.space) (hdIn : lay.dIn + lay.RHO ≤ lim.space)
    (hW : ((NCO + PZ + 2 ^ 17 : ℕ) : ℤ) + lim.space ≤ lim.word)
    (hW2 : ((lim.space + lay.dIn + 2 * sr2lakptNoK lay + x.R : ℕ) : ℤ) ≤ lim.word)
    (hWK : ((lim.space + WK lay : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(CTX : ℤ)] μ
      (sr2lakptOxT lay x.R PZ NCO + TK lay + sr2lakptRbT NCO NCO + 200)
      (fun _ μ' => (∀ c < NCO, μ' (x.MINO + c) =
          (sr2lagCodeS lay.mO (sr2lagPRep φ (sr2lakptDec lay.mO c)) : ℤ)) ∧
        (∀ c < NCO, ∀ l < lay.dZ, μ' (x.ARGO + c * lay.dZ + l) =
          sr2lakptDig (sr2lakptArgB (sr2lakptGP lay.mO lay.dZ (sr2lakptMat (sr2lakptNO φ)) c)
            NCO PZ) l) ∧
        (∀ c < NCO, μ' (x.RKB + c) =
          (sr2lakptRbC (sr2lakptRbG φ) (sr2lakptRbK lay) c (sr2lakptRbK lay c) : ℤ)) ∧
        ∀ a < OXS, (a < CTX ∨ CTX + 2 ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lakptCD
  have hsw := hstd.space_le
  have hcw := hstd.const_le
  have hNCO := hA.nco
  have hSBO := hA.sbo; have hSBF := hA.sbf; have hMT := hA.mt; have hSH := hA.sh
  have hFXS := hA.fxs; have hMINF := hA.minf; have hARGF := hA.argf; have hRKA := hA.rka
  have hOXS := hA.oxs; have hMINO := hA.mino; have hARGO := hA.argo; have hKEY := hA.key
  have hCNT := hA.cnt; have hRKB := hA.rkb; have hNFO := hA.nfo; have hSC := hA.sc
  have hRr := hA.r
  have hLl : x.LAY + (28 + 18 * lay.nB) ≤ CTX := by rwa [sr2lakqk_lay_len] at hLC
  have hdXZ : lay.dX + lay.dZ ≤ lay.dIn := by unfold Sr2lakLay.dIn; omega
  have r41 : μ ((CTX : ℤ) + 41).toNat = (lay.mO : ℤ) := by
    rw [show ((CTX : ℤ) + 41).toNat = CTX + 41 by omega]; exact hR.e41
  have r43 : μ ((CTX : ℤ) + 43).toNat = (lay.dZ : ℤ) := by
    rw [show ((CTX : ℤ) + 43).toNat = CTX + 43 by omega]; exact hR.e43
  have r49 : μ ((CTX : ℤ) + 49).toNat = (OXS : ℤ) := by
    rw [show ((CTX : ℤ) + 49).toNat = CTX + 49 by omega]; exact hR.e49
  have r47 : μ ((CTX : ℤ) + 47).toNat = (PZ : ℤ) := by
    rw [show ((CTX : ℤ) + 47).toNat = CTX + 47 by omega]; exact hR.e47
  have r45 : μ ((CTX : ℤ) + 45).toNat = (NCO : ℤ) := by
    rw [show ((CTX : ℤ) + 45).toNat = CTX + 45 by omega]; exact hR.e45
  have hEnd : sr2lakptTPEnd lay.mO lay.dZ (OXS + lay.mO * lay.dZ) NCO ≤ lim.space := by
    unfold sr2lakptTPEnd; rw [sr2lakptTPK_eq]; omega
  -- 1. the omitted pass
  light_call (sr2lakptCOx_meets (dp := d + 1) hOx hOxP hstd (by omega) (μ := μ) φ (SC := OXS)
    (NX := PZ) (NC := NCO) (CTX := CTX) (LAY := x.LAY) (FR := x.FR) (SBT := x.SBO) (R := x.R)
    hR.c2 hR.c3 hR.c4 (by omega) hlay hLl hfr hFC hSB (by omega) (by omega) hty (by omega)
    (by omega) (by omega) (by omega) (by omega) hPZ hNCO hEnd hW hW2)
    using r41, r43, r49, r47, r45 with r1 μ1 ⟨hM1, hA1, hO1⟩
  -- 2. the KEY table
  have k1 : ∀ a, CTX + 2 ≤ a → a < OXS → μ1 a = μ a := fun a h1 h2 => hO1 a h2 (Or.inr h1)
  have k1' : ∀ a, a < CTX → μ1 a = μ a := fun a h1 => hO1 a (by omega) (Or.inl h1)
  have hNC2 : (2 ^ 17) ^ lay.mO = NCO := by rw [hNCO, ← pow_mul]
  have hk := hKey T lay hTy P iK hcK lim (d + 1) μ1 KEY CNT CTX x.LAY hstd (by omega)
    (by rw [k1 _ (by omega) (by omega)]; exact hR.c2)
    (fun i hi => by rw [k1' _ (by omega)]; exact hlay i hi) hLC (by omega) (by omega) hDK hWK
    hsw hty
  rw [hNC2] at hk
  have s45 : μ1 ((CTX : ℤ) + 45).toNat = (NCO : ℤ) := by
    rw [show ((CTX : ℤ) + 45).toNat = CTX + 45 by omega, k1 _ (by omega) (by omega)]
    exact hR.e45
  have s50 : μ1 ((CTX : ℤ) + 50).toNat = (KEY : ℤ) := by
    rw [show ((CTX : ℤ) + 50).toNat = CTX + 50 by omega, k1 _ (by omega) (by omega)]
    exact hR.e50
  light_call hk using s45, s50 with r2 μ2 ⟨hK2, hO2⟩
  -- 3. RankB
  have k2 : ∀ a, CTX + 2 ≤ a → a < OXS → μ2 a = μ a := fun a h1 h2 => by
    rw [hO2 a (by omega) (Or.inl (by omega))]; exact k1 a h1 h2
  have t11 : μ2 ((CTX : ℤ) + 11).toNat = (x.MINO : ℤ) := by
    rw [show ((CTX : ℤ) + 11).toNat = CTX + 11 by omega, k2 _ (by omega) (by omega)]; exact hR.c11
  have t13 : μ2 ((CTX : ℤ) + 13).toNat = (x.RKB : ℤ) := by
    rw [show ((CTX : ℤ) + 13).toNat = CTX + 13 by omega, k2 _ (by omega) (by omega)]; exact hR.c13
  have t45 : μ2 ((CTX : ℤ) + 45).toNat = (NCO : ℤ) := by
    rw [show ((CTX : ℤ) + 45).toNat = CTX + 45 by omega, k2 _ (by omega) (by omega)]; exact hR.e45
  have t50 : μ2 ((CTX : ℤ) + 50).toNat = (KEY : ℤ) := by
    rw [show ((CTX : ℤ) + 50).toNat = CTX + 50 by omega, k2 _ (by omega) (by omega)]; exact hR.e50
  have t51 : μ2 ((CTX : ℤ) + 51).toNat = (CNT : ℤ) := by
    rw [show ((CTX : ℤ) + 51).toNat = CTX + 51 by omega, k2 _ (by omega) (by omega)]; exact hR.e51
  have hMIN2 : ∀ c < NCO, μ2 (x.MINO + c) = (sr2lakptRbG φ c : ℤ) := fun c hc => by
    rw [hO2 _ (by omega) (Or.inl (by omega)), hMINO]; exact hM1 c hc
  light_call (sr2lakptRb_meets (d := d + 1) hRb hstd (μ := μ2) (G := x.MINO) (KEY := KEY)
    (CNT := CNT) (RKB := x.RKB) (n := NCO) (nK := NCO) (sr2lakptRbG φ) (sr2lakptRbK lay) hMIN2
    hK2 (fun c hc => by
      have := sr2lakpt_nmK_lt (sr2lakptDec lay.mO c); unfold sr2lakptRbK; omega)
    (fun c _ => by
      have := sr2lakpt_codeS_lt lay.mO (sr2lagPRep φ (sr2lakptDec lay.mO c))
      unfold sr2lakptRbG
      have h2 : ((sr2lagCodeS lay.mO (sr2lagPRep φ (sr2lakptDec lay.mO c)) : ℕ) : ℤ) ≤ lim.space := by
        exact_mod_cast (show sr2lagCodeS lay.mO (sr2lagPRep φ (sr2lakptDec lay.mO c)) ≤ lim.space
          by omega)
      omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)))
    using t11, t13, t45, t50, t51 with r3 μ3 ⟨-, rfl⟩
  light_set 0
  refine ⟨fun c hc => ?_, fun c hc l hl => ?_, fun c hc => ?_, fun a ha hout => ?_⟩ <;> dsimp only
  · rw [sr2lakpt_rbM_read ⟨Or.inl (by omega), Or.inl (by omega)⟩]
    exact hMIN2 c hc
  · have hcl : c * lay.dZ + l < NCO * lay.dZ := by
      have : (c + 1) * lay.dZ ≤ NCO * lay.dZ := Nat.mul_le_mul_right _ hc
      rw [add_mul, one_mul] at this; omega
    rw [sr2lakpt_rbM_read ⟨Or.inl (by omega), Or.inl (by omega)⟩,
      hO2 _ (by omega) (Or.inl (by omega)), hARGO, hMINO]
    exact hA1 c hc l hl
  · unfold sr2lakptRbM
    rw [sr2lakpt_put_in _ _ _ _ hc]
  · rw [sr2lakpt_rbM_read ⟨Or.inl (by omega), Or.inl (by omega)⟩,
      hO2 _ (by omega) (Or.inl (by omega))]
    exact hO1 a ha hout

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
# Point-data core, stage E: the `−PFO` matrix (`ModSr2LayAffineKindRamFrPtsCoreE`)

Prefix `sr2lakptC`. **`sr2lakptCE_meets`**: from the record and the `SBO` table, stage E writes
`NFO[s·dX + l] = Mat NFO s l` and keeps every cell below `NFO` except the fill counters
`CTX, CTX + 1`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option maxHeartbeats 8000000 in
/-- **Stage E.** -/
theorem sr2lakptCE_meets {lim : Limits} {P : Program} {p d iF2 iX iE iDiv iPow iLog : ℕ}
    {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    (hp : P[p]? = some (sr2lakptCE iF2)) (hF2 : P[iF2]? = some (sr2lkrf2Body iX))
    (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptFoE lay)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hstd : Std lim) (hd : d + 4 ≤ lim.depth)
    {μ : ℕ → ℤ} {CTX FXS OXS KEY CNT NCF NCO PX PZ : ℕ} {x : Sr2lakptCx}
    (hA : Sr2lakptCAd CTX x lay FXS OXS KEY CNT NCF NCO)
    (hR : Sr2lakptCRecAt μ CTX x lay FXS OXS KEY CNT NCF NCO PX PZ)
    (hlay : Seg μ x.LAY (sr2lakqLay lay)) (hLC : x.LAY + (sr2lakqLay lay).length ≤ CTX)
    (hfr : ∀ i < sr2lagND lay, μ (x.FR + i) = (sr2lagD φ i : ℤ)) (hFC : x.FR + sr2lagND lay ≤ CTX)
    (hSB : ∀ s < lay.mO, μ (x.SBO + s) = (sr2lakptSB lay (·.nO) s : ℤ))
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (hJ : lay.JT ≤ lay.dX + lay.SP)
    (hsp : x.SC ≤ lim.space) (hdIn : lay.dIn + lay.RHO ≤ lim.space)
    (hW2 : ((lim.space + lay.dIn + 2 * sr2lakptFoK lay + x.R : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(CTX : ℤ)] μ (sr2lakptCTE lay)
      (fun _ μ' => (∀ s < lay.mO, ∀ l < lay.dX,
          μ' (x.NFO + s * lay.dX + l) = (sr2lakptMat (sr2lakptNFO φ) s l : ℤ)) ∧
        ∀ a < x.NFO, (a < CTX ∨ CTX + 2 ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lakptCE sr2lakptCTE
  have hRr := hA.r
  rw [show sr2lakptCR lay = x.R by rw [hRr]; rfl]
  have hsw := hstd.space_le
  have hcw := hstd.const_le
  have hSBO := hA.sbo; have hSBF := hA.sbf; have hMT := hA.mt; have hSH := hA.sh
  have hFXS := hA.fxs; have hMINF := hA.minf; have hARGF := hA.argf; have hRKA := hA.rka
  have hOXS := hA.oxs; have hMINO := hA.mino; have hARGO := hA.argo; have hKEY := hA.key
  have hCNT := hA.cnt; have hRKB := hA.rkb; have hNFO := hA.nfo; have hSC := hA.sc
  have hLl : x.LAY + (28 + 18 * lay.nB) ≤ CTX := by rwa [sr2lakqk_lay_len] at hLC
  have hdXZ : lay.dX + lay.dZ ≤ lay.dIn := by unfold Sr2lakLay.dIn; omega
  have hSPd : lay.dX + lay.SP ≤ lay.dIn := by unfold Sr2lakLay.dIn; omega
  have h0 : (0 : ℤ) ≤ (lay.mO : ℤ) * lay.dX := by positivity
  have r41 : μ ((CTX : ℤ) + 41).toNat = (lay.mO : ℤ) := by
    rw [show ((CTX : ℤ) + 41).toNat = CTX + 41 by omega]; exact hR.e41
  have r42 : μ ((CTX : ℤ) + 42).toNat = (lay.dX : ℤ) := by
    rw [show ((CTX : ℤ) + 42).toNat = CTX + 42 by omega]; exact hR.e42
  have r14 : μ ((CTX : ℤ) + 14).toNat = (x.NFO : ℤ) := by
    rw [show ((CTX : ℤ) + 14).toNat = CTX + 14 by omega]; exact hR.c14
  light_call (sr2lakptCFo_fill (d := d + 1) hF2 hX hE hdiv hpow hlog φ (μ := μ) (TAB := x.NFO)
    (PB := x.NFO + lay.mO * lay.dX) (CTX := CTX) (LAY := x.LAY) (FR := x.FR) (SBT := x.SBO)
    (R := x.R) hR.c2 hR.c3 hR.c4 (by omega) hlay hLl hfr hFC hSB (by omega) (by omega)
    (by omega) (by omega) (by omega) hsw (by omega) hty hJ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hW2) using r41, r42, r14 with r1 μ1 ⟨-, hM1, hO1⟩
  light_set 0
  refine ⟨hM1, fun a ha hout => hO1 a ⟨by omega, ?_⟩⟩
  rcases hout with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h, ha⟩)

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
# Point-data core: code positions, type congruences, the tables record kept
(`ModSr2LayAffineKindRamFrPtsCoreT`)

Prefix `sr2lakptC`. `sr2lakptC_fix` (the fixed bodies of `sr2lakptCCode` at `b + i`),
`sr2lakptC_codeK/H/P` (the external codes), `sr2lakptC_code_app` (code facts survive `++ R`), the
congruences `sr2lakptC_noE/foE/sbE_eq` (`T` vs `lay`), and `Sr2lakptTabs.keep`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Code

variable {X : Sr2lakptExt} {T : Sr2lakLay} {P : Program} {b : ℕ}

theorem sr2lakptC_code_app {code : ℕ → List Stmt} {P : Program} {b : ℕ}
    (h : Sr2lakptCode code P b) (R : Program) : Sr2lakptCode code (P ++ R) b := fun i hi =>
  getElem?_append_of_eq_some (h i hi) R

theorem sr2lakptC_fix (h : Sr2lakptCode (sr2lakptCCode X T) P b) (i : ℕ) (hi : i < 36) :
    P[b + i]? = (sr2lakptCFix X T b)[i]? := by
  have hl : i < (sr2lakptCCode X T b).length := by
    simp only [sr2lakptCCode, List.length_append, sr2lakpt_cFix_len]; omega
  rw [h i hl, ← List.getElem?_eq_getElem hl]
  unfold sr2lakptCCode
  rw [List.getElem?_append_left (by simp only [List.length_append, sr2lakpt_cFix_len]; omega),
    List.getElem?_append_left (by simp only [List.length_append, sr2lakpt_cFix_len]; omega),
    List.getElem?_append_left (by simp only [sr2lakpt_cFix_len]; omega)]

theorem sr2lakptC_codeK (h : Sr2lakptCode (sr2lakptCCode X T) P b) :
    Sr2lakptCode (X.cK T) P (sr2lakptCoK b) := fun i hi => by
  have hl : 36 + i < (sr2lakptCCode X T b).length := by
    simp only [sr2lakptCCode, List.length_append, sr2lakpt_cFix_len]; omega
  have := h (36 + i) hl
  rw [show b + (36 + i) = sr2lakptCoK b + i by unfold sr2lakptCoK; omega] at this
  rw [this, ← List.getElem?_eq_getElem hl, ← List.getElem?_eq_getElem hi]
  unfold sr2lakptCCode
  rw [List.getElem?_append_left (by simp only [List.length_append, sr2lakpt_cFix_len]; omega),
    List.getElem?_append_left (by simp only [List.length_append, sr2lakpt_cFix_len]; omega),
    List.getElem?_append_right (by simp only [sr2lakpt_cFix_len]; omega), sr2lakpt_cFix_len,
    Nat.add_sub_cancel_left]

theorem sr2lakptC_codeH (h : Sr2lakptCode (sr2lakptCCode X T) P b) :
    Sr2lakptCode (X.cH T) P (sr2lakptCoH X T b) := fun i hi => by
  set nK := (X.cK T (sr2lakptCoK b)).length with hnK
  set nH := (X.cH T (sr2lakptCoH X T b)).length with hnH
  have e1 : sr2lakptCoH X T b = b + 36 + nK := rfl
  have hlen : (sr2lakptCCode X T b).length =
      36 + nK + nH + (X.cP T (sr2lakptCoP X T b)).length := by
    simp only [sr2lakptCCode, List.length_append, sr2lakpt_cFix_len]; rfl
  have hl : 36 + nK + i < (sr2lakptCCode X T b).length := by rw [hlen]; omega
  have := h (36 + nK + i) hl
  rw [show b + (36 + nK + i) = sr2lakptCoH X T b + i by omega] at this
  rw [this, ← List.getElem?_eq_getElem hl, ← List.getElem?_eq_getElem hi]
  unfold sr2lakptCCode
  rw [List.getElem?_append_left (by
      simp only [List.length_append, sr2lakpt_cFix_len]; rw [← hnK, ← hnH]; omega),
    List.getElem?_append_right (by simp only [List.length_append, sr2lakpt_cFix_len]; omega)]
  simp only [List.length_append, sr2lakpt_cFix_len]
  rw [← hnK, show 36 + nK + i - (36 + nK) = i by omega]

theorem sr2lakptC_codeP (h : Sr2lakptCode (sr2lakptCCode X T) P b) :
    Sr2lakptCode (X.cP T) P (sr2lakptCoP X T b) := fun i hi => by
  set nK := (X.cK T (sr2lakptCoK b)).length with hnK
  set nH := (X.cH T (sr2lakptCoH X T b)).length with hnH
  have e1 : sr2lakptCoP X T b = b + 36 + nK + nH := rfl
  have hlen : (sr2lakptCCode X T b).length =
      36 + nK + nH + (X.cP T (sr2lakptCoP X T b)).length := by
    simp only [sr2lakptCCode, List.length_append, sr2lakpt_cFix_len]; rfl
  have hl : 36 + nK + nH + i < (sr2lakptCCode X T b).length := by rw [hlen]; omega
  have := h (36 + nK + nH + i) hl
  rw [show b + (36 + nK + nH + i) = sr2lakptCoP X T b + i by omega] at this
  rw [this, ← List.getElem?_eq_getElem hl, ← List.getElem?_eq_getElem hi]
  unfold sr2lakptCCode
  rw [List.getElem?_append_right (by
    simp only [List.length_append, sr2lakpt_cFix_len]; rw [← hnK, ← hnH]; omega)]
  simp only [List.length_append, sr2lakpt_cFix_len]
  rw [← hnK, ← hnH, show 36 + nK + nH + i - (36 + nK + nH) = i by omega]

end Code

section Ty

variable {T lay : Sr2lakLay}

theorem sr2lakptC_noE_eq (h : Sr2lakptSameTy T lay) : sr2lakptNoE T = sr2lakptNoE lay := by
  rw [← sr2lakpt_noE_sk T, sr2lakpt_sk_congr h, sr2lakpt_noE_sk]

theorem sr2lakptC_foE_eq (h : Sr2lakptSameTy T lay) : sr2lakptFoE T = sr2lakptFoE lay := by
  rw [← sr2lakpt_foE_sk T, sr2lakpt_sk_congr h, sr2lakpt_foE_sk]

theorem sr2lakptC_sbE_eq (h : Sr2lakptSameTy T lay) (e : ℕ) (f : Sr2lakTy → ℕ) :
    sr2lakptSbE e T f = sr2lakptSbE e lay f := by
  rw [← sr2lakpt_sbE_sk e T, sr2lakpt_sk_congr h, sr2lakpt_sbE_sk]

end Ty

/-- The tables survive a run that keeps everything below `SC` except `[O, O + 3)`. -/
theorem Sr2lakptTabs.keep {μ μ' : ℕ → ℤ} {CTX : ℕ} {x : Sr2lakptCx} {lay : Sr2lakLay}
    {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP}
    (h : Sr2lakptTabs μ CTX x lay φ π) (hOC : x.O + 3 ≤ CTX)
    (hk : ∀ a < x.SC, (a < x.O ∨ x.O + 3 ≤ a) → μ' a = μ a) : Sr2lakptTabs μ' CTX x lay φ π := by
  have hCS : CTX + 40 ≤ x.SC := by have := h.iSBO; unfold Sr2lakptIn sr2lakptCxN at this; omega
  have kc : ∀ i, i < 40 → μ' (CTX + i) = μ (CTX + i) := fun i hi => hk _ (by omega) (Or.inr (by omega))
  have kin : ∀ {A n : ℕ}, Sr2lakptIn CTX x.SC A n → ∀ i < n, μ' (A + i) = μ (A + i) :=
    fun {A n} hI i hi => by unfold Sr2lakptIn sr2lakptCxN at hI; exact hk _ (by omega) (Or.inr (by omega))
  have kO : ∀ a < x.O, μ' a = μ a := fun a ha => hk a (by omega) (Or.inl ha)
  refine ⟨by rw [kc 2 (by omega)]; exact h.c2, by rw [kc 3 (by omega)]; exact h.c3,
    by rw [kc 4 (by omega)]; exact h.c4, by rw [kc 5 (by omega)]; exact h.c5,
    by rw [kc 6 (by omega)]; exact h.c6, by rw [kc 7 (by omega)]; exact h.c7,
    by rw [kc 8 (by omega)]; exact h.c8, by rw [kc 9 (by omega)]; exact h.c9,
    by rw [kc 10 (by omega)]; exact h.c10, by rw [kc 11 (by omega)]; exact h.c11,
    by rw [kc 12 (by omega)]; exact h.c12, by rw [kc 13 (by omega)]; exact h.c13,
    by rw [kc 14 (by omega)]; exact h.c14, by rw [kc 15 (by omega)]; exact h.c15,
    by rw [kc 16 (by omega)]; exact h.c16, by rw [kc 17 (by omega)]; exact h.c17,
    by rw [kc 18 (by omega)]; exact h.c18, by rw [kc 19 (by omega)]; exact h.c19,
    by rw [kc 20 (by omega)]; exact h.c20, h.hnP, h.hnumJ,
    fun i hi => by rw [kO _ (by have := h.hlayB; omega)]; exact h.hlay i hi, h.hlayB,
    fun i hi => by rw [kO _ (by have := h.hfrB; omega)]; exact h.hfr i hi, h.hfrB,
    fun j => by rw [kO _ (by have := h.hpoolB; have := j.isLt; omega)]; exact h.hpool j, h.hpoolB,
    h.ctx,
    fun s hs => by rw [kin h.iSBO s hs]; exact h.sbo s hs,
    fun s hs => by rw [kin h.iSBF s hs]; exact h.sbf s hs,
    fun i hi => by rw [kin h.iSH i hi]; exact h.sh i hi,
    fun i hi => by rw [kin h.iMT i hi]; exact h.mt i hi, h.hR,
    fun c hc => by rw [kin h.iMINF c hc]; exact h.minf c hc,
    fun c hc l => by
      have hl := l.isLt
      have : c * lay.dX + l.val < 2 ^ (17 * lay.mF) * lay.dX := by
        have := Nat.mul_le_mul_right lay.dX hc
        rw [Nat.succ_mul] at this; omega
      rw [show x.ARGF + c * lay.dX + l.val = x.ARGF + (c * lay.dX + l.val) by omega,
        kin h.iARGF _ this, ← show x.ARGF + c * lay.dX + l.val = x.ARGF + (c * lay.dX + l.val) by omega]
      exact h.argf c hc l,
    fun c hc => by rw [kin h.iRKA c (by omega)]; exact h.rka c hc,
    fun c hc => by rw [kin h.iMINO c hc]; exact h.mino c hc,
    fun c hc l hl => by
      have : c * lay.dZ + l < 2 ^ (17 * lay.mO) * lay.dZ := by
        have := Nat.mul_le_mul_right lay.dZ hc
        rw [Nat.succ_mul] at this; omega
      rw [show x.ARGO + c * lay.dZ + l = x.ARGO + (c * lay.dZ + l) by omega,
        kin h.iARGO _ this, ← show x.ARGO + c * lay.dZ + l = x.ARGO + (c * lay.dZ + l) by omega]
      exact h.argo c hc l hl,
    fun c hc => by rw [kin h.iRKB c hc]; exact h.rkb c hc,
    fun s hs l hl => by
      have : s * lay.dX + l < lay.mO * lay.dX := by
        have := Nat.mul_le_mul_right lay.dX hs
        rw [Nat.succ_mul] at this; omega
      rw [show x.NFO + s * lay.dX + l = x.NFO + (s * lay.dX + l) by omega,
        kin h.iNFO _ this, ← show x.NFO + s * lay.dX + l = x.NFO + (s * lay.dX + l) by omega]
      exact h.nfo s hs l hl,
    h.iSBO, h.iSBF, h.iSH, h.iMT, h.iMINF, h.iARGF, h.iRKA, h.iMINO, h.iARGO, h.iRKB, h.iNFO⟩

/-- **The tables record** from the stage outputs (abstract addresses). -/
theorem sr2lakptC_tabs {μ : ℕ → ℤ} {CTX FXS OXS KEY CNT NCF NCO PX PZ : ℕ} {x : Sr2lakptCx}
    {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (hA : Sr2lakptCAd CTX x lay FXS OXS KEY CNT NCF NCO) (hPZ : PZ = 17 ^ lay.dZ)
    (hR : Sr2lakptCRecAt μ CTX x lay FXS OXS KEY CNT NCF NCO PX PZ)
    (hnP : x.nP = nP) (hnumJ : x.numJ = numJ)
    (hlay : Seg μ x.LAY (sr2lakqLay lay)) (hlayB : x.LAY + (sr2lakqLay lay).length ≤ x.O)
    (hfr : ∀ i < sr2lagND lay, μ (x.FR + i) = (sr2lagD φ i : ℤ)) (hfrB : x.FR + sr2lagND lay ≤ x.O)
    (hpool : ∀ j : Fin numJ, μ (x.POOL + j.val) = ((π j).val : ℤ)) (hpoolB : x.POOL + numJ ≤ x.O)
    (hctx : sr2lakptEnd2 x.O x.numR nP numJ lay.nB lay.dX lay.dZ ≤ CTX)
    (sbo : ∀ s < lay.mO, μ (x.SBO + s) = (sr2lakptSB lay (·.nO) s : ℤ))
    (sbf : ∀ s < lay.mF, μ (x.SBF + s) = (sr2lakptSB lay (·.nF) s : ℤ))
    (sh : ∀ i < 17 * 2 ^ 17, μ (x.SH + i) = (sr2lakptRotE i : ℤ))
    (mt : ∀ i < x.R, μ (x.MT + i) = ((i % 17 : ℕ) : ℤ))
    (minf : ∀ c < NCF, μ (x.MINF + c) =
      (sr2lagCodeS lay.mF (sr2lagCA φ (sr2lakptDec lay.mF c)) : ℤ))
    (argf : ∀ c < NCF, ∀ l : Fin lay.dX, μ (x.ARGF + c * lay.dX + l.val) =
      ((sr2lagCX φ (sr2lakptDec lay.mF c) l).val : ℤ))
    (rka : ∀ c ≤ NCF, μ (x.RKA + c) = (sr2lakptRkCnt (sr2lakptRkG φ) c : ℤ))
    (mino : ∀ c < NCO, μ (x.MINO + c) =
      (sr2lagCodeS lay.mO (sr2lagPRep φ (sr2lakptDec lay.mO c)) : ℤ))
    (argo : ∀ c < NCO, ∀ l < lay.dZ, μ (x.ARGO + c * lay.dZ + l) =
      sr2lakptDig (sr2lakptArgB (sr2lakptGP lay.mO lay.dZ (sr2lakptMat (sr2lakptNO φ)) c)
        NCO PZ) l)
    (rkb : ∀ c < NCO, μ (x.RKB + c) =
      (sr2lakptRbC (sr2lakptRbG φ) (sr2lakptRbK lay) c (sr2lakptRbK lay c) : ℤ))
    (nfo : ∀ s < lay.mO, ∀ l < lay.dX,
      μ (x.NFO + s * lay.dX + l) = (sr2lakptMat (sr2lakptNFO φ) s l : ℤ)) :
    Sr2lakptTabs μ CTX x lay φ π := by
  have hSBO := hA.sbo; have hSBF := hA.sbf; have hMT := hA.mt; have hSH := hA.sh
  have hFXS := hA.fxs; have hMINF := hA.minf; have hARGF := hA.argf; have hRKA := hA.rka
  have hOXS := hA.oxs; have hMINO := hA.mino; have hARGO := hA.argo; have hKEY := hA.key
  have hCNT := hA.cnt; have hRKB := hA.rkb; have hNFO := hA.nfo; have hSC := hA.sc
  have hRr := hA.r
  have hNCF := hA.ncf
  have hNCO := hA.nco
  have q1 : sr2lagRad lay + 289 ≤ x.R := by omega
  exact ⟨hR.c2, hR.c3, hR.c4, hR.c5, hR.c6, hR.c7, hR.c8, hR.c9, hR.c10, hR.c11, hR.c12, hR.c13,
    hR.c14, hR.c15, hR.c16, hR.c17, hR.c18, hR.c19, hR.c20, hnP, hnumJ, hlay, hlayB, hfr, hfrB,
    hpool, hpoolB, hctx, sbo, sbf, sh, mt, q1, by rw [← hNCF]; exact minf, by rw [← hNCF]; exact argf,
    by rw [← hNCF]; exact rka, by rw [← hNCO]; exact mino, by rw [← hNCO, ← hPZ]; exact argo,
    by rw [← hNCO]; exact rkb, nfo,
    ⟨by unfold sr2lakptCxN; omega, by omega⟩, ⟨by unfold sr2lakptCxN; omega, by omega⟩,
    ⟨by unfold sr2lakptCxN; omega, by omega⟩, ⟨by unfold sr2lakptCxN; omega, by omega⟩,
    ⟨by unfold sr2lakptCxN; omega, by rw [← hNCF]; omega⟩,
    ⟨by unfold sr2lakptCxN; omega, by rw [← hNCF]; omega⟩,
    ⟨by unfold sr2lakptCxN; omega, by rw [← hNCF]; omega⟩,
    ⟨by unfold sr2lakptCxN; omega, by rw [← hNCO]; omega⟩,
    ⟨by unfold sr2lakptCxN; omega, by rw [← hNCO]; omega⟩,
    ⟨by unfold sr2lakptCxN; omega, by rw [← hNCO]; omega⟩,
    ⟨by unfold sr2lakptCxN; omega, by omega⟩⟩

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
# Point-data core: the top lemma (`ModSr2LayAffineKindRamFrPtsCoreM`)

Prefix `sr2lakptC`. **`sr2lakptCore_meets : Sr2lakptExtOK X → Sr2lakptCoreSpec X`**: the top
body computes `CTX = END2`, runs stages A–E (ModSr2LayAffineKindRamFrPtsCoreSA/B/C/D/E), builds
the tables record (`sr2lakptC_tabs`), then the header stage and the per-point stage of the
bundle `X`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lakptC_SC_eq (lay : Sr2lakLay) (O numR nP numJ : ℕ) :
    sr2lakptCSC lay O numR nP numJ = O + sr2lakptCSC lay 0 numR nP numJ := by
  simp only [sr2lakptCSC, sr2lakptCNFO, sr2lakptCRKB, sr2lakptCCNT, sr2lakptCKEY, sr2lakptCMINO,
    sr2lakptCOXS, sr2lakptCRKA, sr2lakptCMINF, sr2lakptCFXS, sr2lakptCSH, sr2lakptCMT,
    sr2lakptCSBF, sr2lakptCSBO, sr2lakptCCTX, sr2lakptEnd2, sr2lakptEnd, sr2lakptTPEnd]
  omega

theorem sr2lakptC_CTX_eq (lay : Sr2lakLay) (O numR nP numJ : ℕ) :
    (sr2lakptCCTX lay O numR nP numJ : ℤ) = (O : ℤ) + 3 +
      (numR : ℤ) * nP * (2 + 2 * (lay.nB : ℤ) + lay.dX + lay.dZ) + (numR : ℤ) * numJ := by
  simp only [sr2lakptCCTX, sr2lakptEnd2, sr2lakptEnd]
  push_cast; ring

theorem sr2lakptC_pow_lt (m : ℕ) : 17 * m + 1 ≤ 2 ^ (17 * m) := Nat.lt_two_pow_self

theorem sr2lakptC_dig {μ : ℕ → ℤ} {FR : ℕ} {lay : Sr2lakLay} {φ : Sr2lakDig lay}
    (h : Sr2lcDigitsAt μ FR (sr2lcDigits φ)) : ∀ i < sr2lagND lay, μ (FR + i) = (sr2lagD φ i : ℤ) :=
  fun i hi => by
    have := h i (by simp only [sr2lcDigits, List.length_ofFn]; exact hi)
    rw [this]
    simp [sr2lcDigits, sr2lagD, hi]

theorem sr2lakptC_seg_keep {μ μ' : ℕ → ℤ} {a c : ℕ} {L : List ℤ} (h : Seg μ a L)
    (hc : a + L.length ≤ c) (hk : ∀ b < c, μ' b = μ b) : Seg μ' a L :=
  fun i hi => by rw [hk _ (by omega)]; exact h i hi

theorem sr2lakptC_in_keep {μ μ' : ℕ → ℤ} {a n c : ℕ} {f : ℕ → ℤ}
    (h : ∀ i < n, μ (a + i) = f i) (hc : a + n ≤ c) (hk : ∀ b < c, μ' b = μ b) :
    ∀ i < n, μ' (a + i) = f i :=
  fun i hi => by rw [hk _ (by omega)]; exact h i hi

set_option maxHeartbeats 40000000 in
/-- **The point-data core.** -/
theorem sr2lakptCore_meets (X : Sr2lakptExt) (hX : Sr2lakptExtOK X) : Sr2lakptCoreSpec X := by
  intro T lay hT P b hcode R lim dp φ numJ nP π numR μ POOL FR LAY O hstd hdp hdig hFRO hlay hLO
    hpool hPO hty hJ hcells hword
  have hsw := hstd.space_le
  have hcw := hstd.const_le
  -- the program
  have hc := sr2lakptC_code_app hcode R
  have fx := sr2lakptC_fix hc
  have p0 : (P ++ R)[b + 0]? = some (sr2lakptCTop (b + 1) (b + 2) (b + 3) (b + 4) (b + 5)
      (sr2lakptCoH X T b) (sr2lakptCoP X T b)) := (fx 0 (by norm_num)).trans rfl
  have p1 : (P ++ R)[b + 1]? = some (sr2lakptCA (b + 20) (b + 22)) := (fx 1 (by norm_num)).trans rfl
  have p2 : (P ++ R)[b + 2]? = some (sr2lakptCB (b + 30) (b + 32) (b + 16) (b + 7)) :=
    (fx 2 (by norm_num)).trans rfl
  have p3 : (P ++ R)[b + 3]? = some (sr2lakptCC (b + 18) (b + 34)) := (fx 3 (by norm_num)).trans rfl
  have p4 : (P ++ R)[b + 4]? = some (sr2lakptCD (b + 26) (sr2lakptCoK b) (b + 35)) :=
    (fx 4 (by norm_num)).trans rfl
  have p5 : (P ++ R)[b + 5]? = some (sr2lakptCE (b + 27)) := (fx 5 (by norm_num)).trans rfl
  have p6 : (P ++ R)[b + 6]? = some sr2lakptMtBody := (fx 6 (by norm_num)).trans rfl
  have p7 : (P ++ R)[b + 7]? = some sr2lakptRotBody := (fx 7 (by norm_num)).trans rfl
  have p8 : (P ++ R)[b + 8]? = some sr2lakptFillBody := (fx 8 (by norm_num)).trans rfl
  have p9 : (P ++ R)[b + 9]? = some (sr2lakptPassBody (b + 8) (b + 10) (b + 14)) :=
    (fx 9 (by norm_num)).trans rfl
  have p10 : (P ++ R)[b + 10]? = some (sr2lakptScanBody (b + 8) (b + 11) (b + 13) (b + 14)) :=
    (fx 10 (by norm_num)).trans rfl
  have p11 : (P ++ R)[b + 11]? = some (sr2lakptCodeBody (b + 12)) := (fx 11 (by norm_num)).trans rfl
  have p12 : (P ++ R)[b + 12]? = some sr2lakptDotBody := (fx 12 (by norm_num)).trans rfl
  have p13 : (P ++ R)[b + 13]? = some sr2lkreCopyBody := (fx 13 (by norm_num)).trans rfl
  have p14 : (P ++ R)[b + 14]? = some sr2lakqnIncBody := (fx 14 (by norm_num)).trans rfl
  have p15 : (P ++ R)[b + 15]? = some (sr2lakptTPBody (sr2lakptCTPx b)) :=
    (fx 15 (by norm_num)).trans rfl
  have p16 : (P ++ R)[b + 16]? = some sr2lakptMtNBody := (fx 16 (by norm_num)).trans rfl
  have p17 : (P ++ R)[b + 17]? = some sr2lakptNegBody := (fx 17 (by norm_num)).trans rfl
  have p18 : (P ++ R)[b + 18]? = some (sr2lakptFxBody (sr2lakptCFxx b)) :=
    (fx 18 (by norm_num)).trans rfl
  have p19 : (P ++ R)[b + 19]? = some srDivNatBody := (fx 19 (by norm_num)).trans rfl
  have p20 : (P ++ R)[b + 20]? = some paPow2Body := (fx 20 (by norm_num)).trans rfl
  have p21 : (P ++ R)[b + 21]? = some srLog2Body := (fx 21 (by norm_num)).trans rfl
  have p22 : (P ++ R)[b + 22]? = some sr2lakptP17Body := (fx 22 (by norm_num)).trans rfl
  have p23 : (P ++ R)[b + 23]? = some (sr2lkrf2Body (b + 24)) := (fx 23 (by norm_num)).trans rfl
  have p24 : (P ++ R)[b + 24]? = some (sr2lakrfxBody (b + 25)) := (fx 24 (by norm_num)).trans rfl
  have p25 : (P ++ R)[b + 25]? = some (sr2lnkrexBody 5 2 (b + 19) (b + 20) (b + 21)
      (sr2lakptNoE lay)) := by rw [← sr2lakptC_noE_eq hT]; exact (fx 25 (by norm_num)).trans rfl
  have p26 : (P ++ R)[b + 26]? = some (sr2lakptOxBody (sr2lakptCOxx b)) :=
    (fx 26 (by norm_num)).trans rfl
  have p27 : (P ++ R)[b + 27]? = some (sr2lkrf2Body (b + 28)) := (fx 27 (by norm_num)).trans rfl
  have p28 : (P ++ R)[b + 28]? = some (sr2lakrfxBody (b + 29)) := (fx 28 (by norm_num)).trans rfl
  have p29 : (P ++ R)[b + 29]? = some (sr2lnkrexBody 5 2 (b + 19) (b + 20) (b + 21)
      (sr2lakptFoE lay)) := by rw [← sr2lakptC_foE_eq hT]; exact (fx 29 (by norm_num)).trans rfl
  have p30 : (P ++ R)[b + 30]? = some (sr2lakrfxBody (b + 31)) := (fx 30 (by norm_num)).trans rfl
  have p31 : (P ++ R)[b + 31]? = some (sr2lnkrexBody 5 2 (b + 19) (b + 20) (b + 21)
      (sr2lakptSbE 2 lay (·.nO))) := by
    rw [← sr2lakptC_sbE_eq hT]; exact (fx 31 (by norm_num)).trans rfl
  have p32 : (P ++ R)[b + 32]? = some (sr2lakrfxBody (b + 33)) := (fx 32 (by norm_num)).trans rfl
  have p33 : (P ++ R)[b + 33]? = some (sr2lnkrexBody 5 2 (b + 19) (b + 20) (b + 21)
      (sr2lakptSbE 1 lay (·.nF))) := by
    rw [← sr2lakptC_sbE_eq hT]; exact (fx 33 (by norm_num)).trans rfl
  have p34 : (P ++ R)[b + 34]? = some sr2lakptRkBody := (fx 34 (by norm_num)).trans rfl
  have p35 : (P ++ R)[b + 35]? = some sr2lakptRbBody := (fx 35 (by norm_num)).trans rfl
  have hTPP : Sr2lakptTPProg (P ++ R) (sr2lakptCTPx b) :=
    ⟨p6, p7, p8, p9, p10, p11, p12, p13, p14⟩
  have hFxP : Sr2lakptFxProg (P ++ R) (sr2lakptCFxx b) := ⟨hTPP, p16, p17, p15⟩
  have hOxP : Sr2lakptOxProg (P ++ R) (sr2lakptCOxx b) lay :=
    ⟨hTPP, p23, p24, p25, p19, p20, p21, p15⟩
  have hcK := sr2lakptC_codeK hc
  have hcH := sr2lakptC_codeH hc
  have hcP := sr2lakptC_codeP hc
  clear fx hc hcode
  -- the addresses
  obtain ⟨x, hx⟩ : ∃ x, x = sr2lakptCX lay O numR nP numJ POOL FR LAY := ⟨_, rfl⟩
  have hA : Sr2lakptCAd (sr2lakptCCTX lay O numR nP numJ) x lay (sr2lakptCFXS lay O numR nP numJ)
      (sr2lakptCOXS lay O numR nP numJ) (sr2lakptCKEY lay O numR nP numJ)
      (sr2lakptCCNT lay O numR nP numJ) (sr2lakptCNF lay) (sr2lakptCNO lay) :=
    hx ▸ sr2lakpt_cAd lay O numR nP numJ POOL FR LAY
  have xO : x.O = O := by rw [hx]; rfl
  have xnumR : x.numR = numR := by rw [hx]; rfl
  have xnP : x.nP = nP := by rw [hx]; rfl
  have xnumJ : x.numJ = numJ := by rw [hx]; rfl
  have xPOOL : x.POOL = POOL := by rw [hx]; rfl
  have xFR : x.FR = FR := by rw [hx]; rfl
  have xLAY : x.LAY = LAY := by rw [hx]; rfl
  have xR : x.R = sr2lakptCR lay := by rw [hx]; rfl
  have xSC : x.SC = O + sr2lakptCSC lay 0 numR nP numJ := by
    rw [hx, ← sr2lakptC_SC_eq]; rfl
  clear hx
  set CTX := sr2lakptCCTX lay O numR nP numJ with hCTX
  have zCTX := sr2lakptC_CTX_eq lay O numR nP numJ
  rw [← hCTX] at zCTX
  have hOC : O + 3 ≤ CTX := by
    rw [hCTX]; unfold sr2lakptCCTX sr2lakptEnd2 sr2lakptEnd; omega
  have hSBO := hA.sbo; have hSBF := hA.sbf; have hMT := hA.mt; have hSH := hA.sh
  have hFXS := hA.fxs; have hMINF := hA.minf; have hARGF := hA.argf; have hRKA := hA.rka
  have hOXS := hA.oxs; have hMINO := hA.mino; have hARGO := hA.argo; have hKEY := hA.key
  have hCNT := hA.cnt; have hRKB := hA.rkb; have hNFO := hA.nfo; have hSC := hA.sc
  have hRr := hA.r
  -- cells and words
  have hCl : O + sr2lakptCSC lay 0 numR nP numJ + X.DK lay + X.DH numR nP numJ lay +
      X.DP numR nP numJ lay + sr2lagRad lay + lay.dIn + lay.RHO + 1000 ≤ lim.space := by
    unfold sr2lakptCCells at hcells
    simpa only [add_assoc] using hcells
  rw [← xSC] at hCl
  have hSCs : x.SC ≤ lim.space := by omega
  have hdIn : lay.dIn + lay.RHO ≤ lim.space := by omega
  have hNF : 17 * lay.mF + 1 ≤ sr2lakptCNF lay := sr2lakptC_pow_lt lay.mF
  have hNO : 17 * lay.mO + 1 ≤ sr2lakptCNO lay := sr2lakptC_pow_lt lay.mO
  have hCR : sr2lakptCR lay = sr2lagRad lay + 289 := rfl
  have p17X : 0 < 17 ^ lay.dX := Nat.pow_pos (by norm_num)
  have p17Z : 0 < 17 ^ lay.dZ := Nat.pow_pos (by norm_num)
  have hWle : ∀ n : ℕ, n ≤ lim.space + sr2lakptCWord X numR nP numJ lay → (n : ℤ) ≤ lim.word :=
    fun n hn => le_trans (by exact_mod_cast hn) hword
  unfold sr2lakptCWord at hWle
  have hWF : ((sr2lakptCNF lay + 17 * lay.mF + 1 : ℕ) : ℤ) ≤ lim.word := hWle _ (by omega)
  have hWO : ((sr2lakptCNO lay + 17 * lay.mO + 1 : ℕ) : ℤ) ≤ lim.word := hWle _ (by omega)
  have hWX : ((17 ^ lay.dX + lay.dX + 18 : ℕ) : ℤ) ≤ lim.word := hWle _ (by omega)
  have hWZ : ((17 ^ lay.dZ + lay.dZ + 18 : ℕ) : ℤ) ≤ lim.word := hWle _ (by omega)
  have hWBO : ((lim.space + 2 * (sr2lakptLQ lay + lay.mO + lay.nTy + 1) : ℕ) : ℤ) ≤ lim.word :=
    hWle _ (by omega)
  have hWBF : ((lim.space + 2 * (sr2lakptLF lay + lay.mF + lay.nTy + 1) : ℕ) : ℤ) ≤ lim.word :=
    hWle _ (by omega)
  have hWC : ((sr2lakptCNF lay + 17 ^ lay.dX + 2 ^ 17 : ℕ) : ℤ) + lim.space ≤ lim.word := by
    have := hWle (sr2lakptCNF lay + 17 ^ lay.dX + 2 ^ 17 + lim.space) (by omega); push_cast at this ⊢
    linarith
  have hWD : ((sr2lakptCNO lay + 17 ^ lay.dZ + 2 ^ 17 : ℕ) : ℤ) + lim.space ≤ lim.word := by
    have := hWle (sr2lakptCNO lay + 17 ^ lay.dZ + 2 ^ 17 + lim.space) (by omega); push_cast at this ⊢
    linarith
  have hWD2 : ((lim.space + lay.dIn + 2 * sr2lakptNoK lay + x.R : ℕ) : ℤ) ≤ lim.word :=
    hWle _ (by rw [xR]; omega)
  have hWE : ((lim.space + lay.dIn + 2 * sr2lakptFoK lay + x.R : ℕ) : ℤ) ≤ lim.word :=
    hWle _ (by rw [xR]; omega)
  have hWK : ((lim.space + X.WK lay : ℕ) : ℤ) ≤ lim.word := hWle _ (by omega)
  have hWH : ((lim.space + X.WH numR nP numJ lay : ℕ) : ℤ) ≤ lim.word := hWle _ (by omega)
  have hWP : ((lim.space + X.WP numR nP numJ lay : ℕ) : ℤ) ≤ lim.word := hWle _ (by omega)
  clear hWle hword hcells
  -- the inputs
  have hfr0 := sr2lakptC_dig hdig
  rw [← xFR] at hfr0 hFRO
  rw [← xLAY] at hlay hLO
  rw [← xPOOL] at hpool hPO
  have hLC : x.LAY + (sr2lakqLay lay).length ≤ CTX := by omega
  have hFC : x.FR + sr2lagND lay ≤ CTX := by omega
  have hLs : x.LAY + 17 < lim.space := by
    have := sr2lakqk_lay_len lay; omega
  have rl : ∀ e < 28, μ (x.LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) :=
    fun e he => sr2lakqk_seg_hdr hlay he
  have h8 : μ (x.LAY + 8) = (lay.mF : ℤ) := rl 8 (by norm_num)
  have h9 : μ (x.LAY + 9) = (lay.mO : ℤ) := rl 9 (by norm_num)
  have h1 : μ (x.LAY + 1) = (lay.dX : ℤ) := rl 1 (by norm_num)
  have h2 : μ (x.LAY + 2) = (lay.dZ : ℤ) := rl 2 (by norm_num)
  have h17 : μ (x.LAY + 17) = (sr2lagRad lay : ℤ) := rl 17 (by norm_num)
  have h0 : μ x.LAY = (lay.nB : ℤ) := rl 0 (by norm_num)
  have r1 : μ ((x.LAY : ℤ) + 1).toNat = (lay.dX : ℤ) := by
    rw [show ((x.LAY : ℤ) + 1).toNat = x.LAY + 1 by omega]; exact h1
  have r2 : μ ((x.LAY : ℤ) + 2).toNat = (lay.dZ : ℤ) := by
    rw [show ((x.LAY : ℤ) + 2).toNat = x.LAY + 2 by omega]; exact h2
  have q0 : μ LAY = (lay.nB : ℤ) := by rw [← xLAY]; exact h0
  have q0' : μ ((LAY : ℤ)).toNat = (lay.nB : ℤ) := by simpa using q0
  have q1 : μ ((LAY : ℤ) + 1).toNat = (lay.dX : ℤ) := by rw [← xLAY]; exact r1
  have q2 : μ ((LAY : ℤ) + 2).toNat = (lay.dZ : ℤ) := by rw [← xLAY]; exact r2
  have q1' : μ (LAY + 1) = (lay.dX : ℤ) := by
    rw [show LAY + 1 = ((LAY : ℤ) + 1).toNat by omega]; exact q1
  have q2' : μ (LAY + 2) = (lay.dZ : ℤ) := by
    rw [show LAY + 2 = ((LAY : ℤ) + 2).toNat by omega]; exact q2
  have n1 : (0 : ℤ) ≤ (numR : ℤ) * nP := by positivity
  have n2 : (0 : ℤ) ≤ (numR : ℤ) * nP * (2 + 2 * (lay.nB : ℤ) + lay.dX + lay.dZ) := by positivity
  have n3 : (0 : ℤ) ≤ (numR : ℤ) * numJ := by positivity
  have n4 : (numR : ℤ) * nP ≤ (numR : ℤ) * nP * (2 + 2 * (lay.nB : ℤ) + lay.dX + lay.dZ) :=
    le_mul_of_one_le_right n1 (by omega)
  have hCw : (CTX : ℤ) ≤ lim.space := by exact_mod_cast (show CTX ≤ lim.space by omega)
  have hBd : (2 + 2 * (lay.nB : ℤ) + lay.dX + lay.dZ : ℤ) ≤ lim.word := by
    have := sr2lakqk_lay_len lay; omega
  -- the body
  refine Meets.of_body p0 ?_
  unfold sr2lakptCTop sr2lakptArgs sr2lakptCE2 sr2lakptCTime sr2lakptCTD
  ram_light_begin
  ram_light_set (CTX : ℤ) using q0, q0', q1, q2, q1', q2'
  -- A
  ram_light_call (sr2lakptCA_meets (d := dp + 1) p1 p20 p22 hstd (by omega) hA rfl rfl h8 h9 h1 h2
    h17 hLs hSCs hWF hWO hWX hWZ) using xO, xnumR, xnP, xnumJ, xPOOL, xFR, xLAY
    with r1 μ1 ⟨hR1, hK1⟩
  have hB1 : ∀ b < CTX, μ1 b = μ b := fun b hb => hK1 b (Or.inl (by omega))
  have hlay1 := sr2lakptC_seg_keep hlay hLC hB1
  have hfr1 := sr2lakptC_in_keep hfr0 hFC hB1
  -- B
  ram_light_call (sr2lakptCB_meets (d := dp + 1) p2 p30 p31 p32 p33 p19 p20 p21 p16 p7 hstd
    (by omega) hA hR1 hlay1 hLC hty hSCs hWBO hWBF)
    with r2 μ2 ⟨hSBo2, hSBf2, hSH2, hMT2, hK2⟩
  have hB2 : ∀ b < CTX, μ2 b = μ1 b := fun b hb => hK2 b (by omega)
  have hR2 := hR1.keep (μ' := μ2) (fun a h1 h2 => hK2 a (by omega))
  have hlay2 := sr2lakptC_seg_keep hlay1 hLC hB2
  have hfr2 := sr2lakptC_in_keep hfr1 hFC hB2
  -- C
  ram_light_call (sr2lakptCC_meets (d := dp + 1) φ p3 p18 hFxP p34 hstd (by omega) hA rfl hR2 hfr2 hFC
    hSCs hWC)
    with r3 μ3 ⟨hMINF3, hARGF3, hRKA3, hK3⟩
  have hB3 : ∀ b < CTX, μ3 b = μ2 b := fun b hb => hK3 b (by omega)
  have hR3 := hR2.keep (μ' := μ3) (fun a h1 h2 => hK3 a (by omega))
  have hlay3 := sr2lakptC_seg_keep hlay2 hLC hB3
  have hfr3 := sr2lakptC_in_keep hfr2 hFC hB3
  have hSB3 : ∀ s < lay.mO, μ3 (x.SBO + s) = (sr2lakptSB lay (·.nO) s : ℤ) :=
    fun s hs => by rw [hK3 _ (by omega)]; exact hSBo2 s hs
  have hDKs : (sr2lakptCCNT lay O numR nP numJ) + X.DK lay ≤ lim.space := by omega
  -- D
  have hD := sr2lakptCD_meets (d := dp + 1) φ hX.key hT p4 p26 hOxP hcK p35 hstd (by omega) hA rfl
    hR3 hlay3 hLC hfr3 hFC hSB3 hty hSCs hDKs hdIn hWD hWD2 hWK
  rw [xR] at hD
  ram_light_call hD
    with r4 μ4 ⟨hMINO4, hARGO4, hRKB4, hK4⟩
  have hB4 : ∀ b < CTX, μ4 b = μ3 b := fun b hb => hK4 b (by omega) (Or.inl hb)
  have hR4 := hR3.keep (μ' := μ4) (fun a h1 h2 => hK4 a (by omega) (Or.inr (by omega)))
  have hlay4 := sr2lakptC_seg_keep hlay3 hLC hB4
  have hfr4 := sr2lakptC_in_keep hfr3 hFC hB4
  have hSB4 : ∀ s < lay.mO, μ4 (x.SBO + s) = (sr2lakptSB lay (·.nO) s : ℤ) :=
    fun s hs => by rw [hK4 _ (by omega) (Or.inr (by omega))]; exact hSB3 s hs
  -- E
  have hE := sr2lakptCE_meets (d := dp + 1) φ p5 p27 p28 p29 p19 p20 p21 hstd (by omega) hA hR4
    hlay4 hLC hfr4 hFC hSB4 hty hJ hSCs hdIn hWE
  ram_light_call hE with r5 μ5 ⟨hNFO5, hK5⟩
  have hB5 : ∀ b < CTX, μ5 b = μ4 b := fun b hb => hK5 b (by omega) (Or.inl hb)
  have hR5 := hR4.keep (μ' := μ5) (fun a h1 h2 => hK5 a (by omega) (Or.inr (by omega)))
  have hlay5 := sr2lakptC_seg_keep hlay4 hLC hB5
  have hfr5 := sr2lakptC_in_keep hfr4 hFC hB5
  have hk2 : ∀ a, CTX + 64 ≤ a → a < x.SH + 2228224 → μ5 a = μ2 a := fun a h1 h2 => by
    rw [hK5 a (by omega) (Or.inr (by omega)), hK4 a (by omega) (Or.inr (by omega)), hK3 a (by omega)]
  have hk3 : ∀ a, CTX + 64 ≤ a → a < sr2lakptCOXS lay O numR nP numJ → μ5 a = μ3 a :=
    fun a h1 h2 => by
      rw [hK5 a (by omega) (Or.inr (by omega)), hK4 a (by omega) (Or.inr (by omega))]
  have hk4 : ∀ a, CTX + 64 ≤ a → a < x.NFO → μ5 a = μ4 a := fun a h1 h2 =>
    hK5 a (by omega) (Or.inr (by omega))
  have hArgF : ∀ c < sr2lakptCNF lay, ∀ l < lay.dX, x.ARGF + c * lay.dX + l <
      sr2lakptCOXS lay O numR nP numJ := fun c hc l hl => by
    have := Nat.mul_le_mul_right lay.dX (Nat.succ_le_of_lt hc)
    rw [Nat.succ_mul] at this; omega
  have hArgO : ∀ c < sr2lakptCNO lay, ∀ l < lay.dZ, x.ARGO + c * lay.dZ + l < x.NFO :=
    fun c hc l hl => by
    have := Nat.mul_le_mul_right lay.dZ (Nat.succ_le_of_lt hc)
    rw [Nat.succ_mul] at this; omega
  have hpool5 : ∀ j : Fin numJ, μ5 (x.POOL + j.val) = ((π j).val : ℤ) := fun j => by
    have := j.isLt
    rw [hB5 _ (by omega), hB4 _ (by omega), hB3 _ (by omega), hB2 _ (by omega), hB1 _ (by omega)]
    exact hpool j
  have hTabs : Sr2lakptTabs μ5 CTX x lay φ π := by
    refine sr2lakptC_tabs φ π hA rfl hR5 xnP xnumJ hlay5 (by omega) hfr5 (by omega) hpool5
      (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [xO, xnumR, hCTX]; exact Nat.le_refl _
    · exact fun s hs => by rw [hk2 _ (by omega) (by omega)]; exact hSBo2 s hs
    · exact fun s hs => by rw [hk2 _ (by omega) (by omega)]; exact hSBf2 s hs
    · exact fun i hi => by rw [hk2 _ (by omega) (by omega)]; exact hSH2 i hi
    · exact fun i hi => by rw [hk2 _ (by omega) (by omega)]; exact hMT2 i (by omega)
    · exact fun c hc => by rw [hk3 _ (by omega) (by omega)]; exact hMINF3 c hc
    · exact fun c hc l => by
        rw [hk3 _ (by omega) (hArgF c hc l l.isLt)]; exact hARGF3 c hc l
    · exact fun c hc => by rw [hk3 _ (by omega) (by omega)]; exact hRKA3 c hc
    · exact fun c hc => by rw [hk4 _ (by omega) (by omega)]; exact hMINO4 c hc
    · exact fun c hc l hl => by
        rw [hk4 _ (by omega) (hArgO c hc l hl)]; exact hARGO4 c hc l hl
    · exact fun c hc => by rw [hk4 _ (by omega) (by omega)]; exact hRKB4 c hc
    · exact fun s hs l hl => by
        have := Nat.mul_le_mul_right lay.dX (Nat.succ_le_of_lt hs)
        rw [Nat.succ_mul] at this
        exact hNFO5 s hs l hl
  have hDH : x.SC + X.DH numR nP numJ lay ≤ lim.space := by omega
  have hDP : x.SC + X.DP numR nP numJ lay ≤ lim.space := by omega
  have hsw' : (lim.space : ℤ) ≤ lim.word := hsw
  -- header
  have hH := hX.hdr T lay hT (P ++ R) (sr2lakptCoH X T b) hcH lim (dp + 1) μ5 φ π numR CTX x hstd
    (by omega) hTabs xnumR hty hDH hWH hsw'
  ram_light_call hH with r6 μ6 ⟨hHd6, hK6⟩
  have hT6 : Sr2lakptTabs μ6 CTX x lay φ π := hTabs.keep (by omega) hK6
  -- per point
  have hP := hX.pt T lay hT (P ++ R) (sr2lakptCoP X T b) hcP lim (dp + 1) μ6 φ π numR CTX x hstd
    (by omega) hT6 xnumR hty hJ hHd6 hDP hWP hsw'
  ram_light_call hP with r7 μ7 ⟨hAt7, hK7⟩
  ram_light_set (CTX : ℤ)
  refine ⟨?_, ?_, fun a ha => ?_⟩
  · show ((CTX : ℕ) : ℤ) = _
    rw [hCTX]; rfl
  · rw [xO] at hAt7; exact hAt7
  · show μ7 a = μ a
    rw [hK7 a (by unfold sr2lakptOUTER; omega), hK6 a (by omega) (Or.inl (by omega)),
      hB5 a (by omega), hB4 a (by omega), hB3 a (by omega), hB2 a (by omega), hB1 a (by omega)]
  ram_time? []

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, point data: the packaged bundle (`ModSr2LayAffineKindRamFrPtsHdX`)

Prefix `sr2lakptH`.
* `sr2lakptH_extOK`: `Sr2lakptPtH cP TP DP WP → Sr2lakptExtOK (sr2lakptHX cP TP DP WP)`;
* `sr2lakptH_coreSpec`: then `Sr2lakptCoreSpec (sr2lakptHX cP TP DP WP)`;
* the existential forms `sr2lakptH_exists_extOK`, `sr2lakptH_exists_coreSpec`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The bundle**. -/
def sr2lakptHX (cP : Sr2lakLay → ℕ → List Stmt) (TP DP WP : ℕ → ℕ → ℕ → Sr2lakLay → ℕ) :
    Sr2lakptExt where
  cK := sr2lakptKyCode
  TK := sr2lakptKyTK
  DK := fun _ => 60
  WK := sr2lakptKyW
  cH := sr2lakptHCode
  TH := sr2lakptHTH
  DH := sr2lakptHDH
  WH := sr2lakptHWH
  cP := cP
  TP := TP
  DP := DP
  WP := WP

theorem sr2lakptH_extOK {cP : Sr2lakLay → ℕ → List Stmt} {TP DP WP : ℕ → ℕ → ℕ → Sr2lakLay → ℕ}
    (h : Sr2lakptPtH cP TP DP WP) : Sr2lakptExtOK (sr2lakptHX cP TP DP WP) :=
  ⟨sr2lakpt_keyH, sr2lakptH_hdr, h⟩

theorem sr2lakptH_coreSpec {cP : Sr2lakLay → ℕ → List Stmt} {TP DP WP : ℕ → ℕ → ℕ → Sr2lakLay → ℕ}
    (h : Sr2lakptPtH cP TP DP WP) : Sr2lakptCoreSpec (sr2lakptHX cP TP DP WP) :=
  sr2lakptCore_meets _ (sr2lakptH_extOK h)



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
# W16(d) nested kind: sums over mixed-radix codes factorize (`ModSr2LayNestedKindZbRow`)

Prefix `sr2lnkzr`.

* `sr2lnkzr_sum_range_mul` / `sr2lnkzr_prod_range_mul`: `Σ_{v < a b} F v = Σ_{x < a} Σ_{y < b} F (x b + y)`.
* `sr2lnkzr_sum_digits`: `Σ_{v < Π bs} Π_j f_j(digit_j v) = Π_j Σ_{d < bs_j} f_j d`.
* **`sr2lnkzr_sum_fld`**: the same for a flat block code `sr2lnklBs t G Kc nk r`, with the product
  over the fields `(s, g, c, q)`:
  `Σ_{v < Π} Π_{s,g,c,q} f s g c q (Fld v s g c q) = Π_{s,g,c,q} Σ_{d < r g c q} f s g c q d`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lnkzr_sum_range_mul (a b : ℕ) (F : ℕ → ℚ) :
    ∑ v ∈ range (a * b), F v = ∑ x ∈ range a, ∑ y ∈ range b, F (x * b + y) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

theorem sr2lnkzr_prod_range_mul (a b : ℕ) (F : ℕ → ℚ) :
    ∏ v ∈ range (a * b), F v = ∏ x ∈ range a, ∏ y ∈ range b, F (x * b + y) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, prod_range_add, ih, prod_range_succ]

/-- **Sums over a mixed-radix code factorize.** -/
theorem sr2lnkzr_sum_digits : ∀ (bs : List ℕ), (∀ b ∈ bs, 0 < b) → ∀ (f : ℕ → ℕ → ℚ),
    ∑ v ∈ range bs.prod, ∏ j ∈ range bs.length, f j (incSplitDigit bs v j) =
      ∏ j ∈ range bs.length, ∑ d ∈ range (bs.getD j 1), f j d
  | [], _, f => by simp
  | a :: as, hpos, f => by
    have hP : 0 < as.prod := List.prod_pos fun b hb => hpos b (List.mem_cons_of_mem _ hb)
    have ih := sr2lnkzr_sum_digits as (fun b hb => hpos b (List.mem_cons_of_mem _ hb))
      (fun j d => f (j + 1) d)
    rw [List.prod_cons, sr2lnkzr_sum_range_mul, List.length_cons, prod_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    conv_rhs => rw [← ih, sum_mul_sum, sum_comm]
    refine sum_congr rfl fun q hq => sum_congr rfl fun r hr => ?_
    have hr' := mem_range.1 hr
    have hq' := mem_range.1 hq
    have h0 : incSplitDigit (a :: as) (q * as.prod + r) 0 = q := by
      unfold incSplitDigit
      simp only [zero_add, List.drop_succ_cons, List.drop_zero, List.getD_cons_zero]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hr', zero_add,
        Nat.mod_eq_of_lt hq']
    have hs : ∀ j, incSplitDigit (a :: as) (q * as.prod + r) (j + 1) = incSplitDigit as r j :=
      fun j => by rw [ipDigit_succ, Nat.add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hr']
    rw [prod_range_succ', h0]
    simp only [hs]

variable {t G Kc nk : ℕ} {r : ℕ → ℕ → ℕ → ℕ}

/-- A product over the flat positions of a block code, as a product over the fields. -/
theorem sr2lnkzr_prod_ix (F : ℕ → ℚ) :
    ∏ j ∈ range (t * G * Kc * nk), F j =
      ∏ s ∈ range t, ∏ g ∈ range G, ∏ c ∈ range Kc, ∏ q ∈ range nk, F (sr2lnklIx G Kc nk s g c q) := by
  rw [sr2lnkzr_prod_range_mul, sr2lnkzr_prod_range_mul, sr2lnkzr_prod_range_mul]
  rfl

/-- **Sums over a flat block code factorize over the fields.** -/
theorem sr2lnkzr_sum_fld (hr : ∀ g c q, 0 < r g c q) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) :
    ∑ v ∈ range (sr2lnklBs t G Kc nk r).prod, ∏ s ∈ range t, ∏ g ∈ range G, ∏ c ∈ range Kc,
        ∏ q ∈ range nk, f s g c q (sr2lnklFld t G Kc nk r v s g c q) =
      ∏ s ∈ range t, ∏ g ∈ range G, ∏ c ∈ range Kc, ∏ q ∈ range nk,
        ∑ d ∈ range (r g c q), f s g c q d := by
  have hpos : ∀ b ∈ sr2lnklBs t G Kc nk r, 0 < b := by
    intro b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    exact hr _ _ _
  have h := sr2lnkzr_sum_digits (sr2lnklBs t G Kc nk r) hpos
    (fun j d => f (j / nk / Kc / G) (j / nk / Kc % G) (j / nk % Kc) (j % nk) d)
  rw [sr2lnkl_bs_len, sr2lnkzr_prod_ix] at h
  simp only [sr2lnkzr_prod_ix] at h
  have e1 : ∀ v, ∏ s ∈ range t, ∏ g ∈ range G, ∏ c ∈ range Kc, ∏ q ∈ range nk,
      f s g c q (sr2lnklFld t G Kc nk r v s g c q) =
      ∏ s ∈ range t, ∏ g ∈ range G, ∏ c ∈ range Kc, ∏ q ∈ range nk,
        f (sr2lnklIx G Kc nk s g c q / nk / Kc / G) (sr2lnklIx G Kc nk s g c q / nk / Kc % G)
          (sr2lnklIx G Kc nk s g c q / nk % Kc) (sr2lnklIx G Kc nk s g c q % nk)
          (incSplitDigit (sr2lnklBs t G Kc nk r) v (sr2lnklIx G Kc nk s g c q)) := by
    intro v
    refine prod_congr rfl fun s _ => prod_congr rfl fun g hg => prod_congr rfl fun c hc =>
      prod_congr rfl fun q hq => ?_
    obtain ⟨d1, d2, d3, d4⟩ := sr2lnkl_ix_dec (s := s) (mem_range.1 hg) (mem_range.1 hc)
      (mem_range.1 hq)
    rw [d1, d2, d3, d4]; rfl
  simp only [e1]
  rw [h]
  refine prod_congr rfl fun s hs => prod_congr rfl fun g hg => prod_congr rfl fun c hc =>
    prod_congr rfl fun q hq => ?_
  obtain ⟨d1, d2, d3, d4⟩ := sr2lnkl_ix_dec (s := s) (mem_range.1 hg) (mem_range.1 hc)
    (mem_range.1 hq)
  rw [d1, d2, d3, d4, sr2lnkl_bs_getD r (mem_range.1 hs) (mem_range.1 hg) (mem_range.1 hc)
    (mem_range.1 hq)]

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
# W16(d) nested kind: the inside and outside row sums of the pairs (`ModSr2LayNestedKindZbRowI`)

Prefix `sr2lnkzj`.

* `sr2lnkzj_blocks_prod`: the product over `sr2lnkecBlocks` as nested `Finset` products (ℚ).
* `sr2lnkzj_mk_fld`: the chunk word of `mkT κ i` splits as `Fld_F κ · 2^{yi} + Fld_I i`.
* **`sr2lnkzj_in_row`**: for a tag `l` and block factors `h β d ≥ 0` of the individual chunk
  `d = a_{l'} mod 2^{yi}`, the sum over the inside receivers `l'` (same family, `l' ≠ l`) of
  `Π_β h β d_β(l')` is at most `Π_{s,g,c,q} Σ_{d < RI g c q} (if q = 1 ∧ c < ks g then h else 1)`.
-/

set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lnkzj_lprod (n : ℕ) (f : ℕ → ℚ) : ((List.range n).map f).prod = ∏ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, prod_range_succ]; simp

theorem sr2lnkzj_prod_flatMap {α β : Type*} (g : α → List β) (f : β → ℚ) :
    ∀ l : List α, ((l.flatMap g).map f).prod = (l.map fun a => ((g a).map f).prod).prod
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.map_append, List.prod_append, sr2lnkzj_prod_flatMap g f l]
    simp

section Rows

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent}

theorem sr2lnkzj_blocks_prod (Γ : Sr2lnklGeo ent) (t : ℕ) (f : ℕ × ℕ × ℕ → ℚ) :
    ((sr2lnkecBlocks Γ t).map f).prod =
      ∏ s ∈ range t, ∏ g ∈ range (sr2lnklG ent), ∏ c ∈ range (Γ.ks g), f (s, g, c) := by
  unfold sr2lnkecBlocks
  rw [sr2lnkzj_prod_flatMap, ← sr2lnkzj_lprod]
  congr 1; refine List.map_congr_left fun s _ => ?_
  rw [sr2lnkzj_prod_flatMap, ← sr2lnkzj_lprod]
  congr 1; refine List.map_congr_left fun g _ => ?_
  rw [List.map_map, ← sr2lnkzj_lprod]; rfl

variable (Y : Sr2lnkdSplit Γ) (t : ℕ)

/-- The chunk word of a joined tag word. -/
theorem sr2lnkzj_mk_fld (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) {s g c : ℕ} (hs : s < t)
    (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (κ i : ℕ) :
    Γ.af t (sr2lnktMk Y t κ i) s g c 1 % 2 ^ Y.yi g =
        sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Y) i s g c 1 ∧
      Γ.af t (sr2lnktMk Y t κ i) s g c 1 / 2 ^ Y.yi g =
        sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 Y.rF κ s g c 1 := by
  have hW : sr2lnktWI Y g 1 = Y.yi g := by simp [sr2lnktWI]
  have hI := sr2lnkl_fld_lt (sr2lnklR_pos _ _ : ∀ g c q, 0 < sr2lnktRI Y g c q) hs hg
    (lt_of_lt_of_le hc (Γ.ks_le g)) (nk := 2) (q := 1) (by norm_num) i
  rw [sr2lnklR_of_lt _ _ hc, hW] at hI
  replace hI : sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Y) i s g c 1 < 2 ^ Y.yi g := hI
  rw [sr2lnkt_mk_af hZ hs hg hc (q := 1) (by norm_num), if_pos (le_refl 1), hW]
  constructor
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hI]
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hI, zero_add]

/-- **The inside row sum.** -/
theorem sr2lnkzj_in_row (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    (h : ℕ × ℕ × ℕ → ℕ → ℚ) (h0 : ∀ β d, 0 ≤ h β d) {l : ℕ} :
    (((sr2lnktTags Γ t).filter fun l' => (sr2lnktYOf Y t fp).fam l' == (sr2lnktYOf Y t fp).fam l &&
        l' != l).map fun l' => ((sr2lnkecBlocks Γ t).map fun β =>
          h β (Γ.af t l' β.1 β.2.1 β.2.2 1 % 2 ^ Y.yi β.2.1)).prod).sum ≤
      ∏ s ∈ range t, ∏ g ∈ range (sr2lnklG ent), ∏ c ∈ range Γ.Kc, ∏ q ∈ range 2,
        ∑ d ∈ range (sr2lnktRI Y g c q), (if q = 1 ∧ c < Γ.ks g then h (s, g, c) d else 1) := by
  classical
  have hok := sr2lnkt_yOf_ok (Z := Y) (t := t) hZ fp
  set P : ℕ → Bool := fun l' => (sr2lnktYOf Y t fp).fam l' == (sr2lnktYOf Y t fp).fam l &&
    l' != l
  have hnd : ((sr2lnktTags Γ t).filter P).Nodup :=
    (List.nodup_range.filter _).filter _
  set S := ((sr2lnktTags Γ t).filter P).toFinset
  set G : ℕ → ℚ := fun i => ((sr2lnkecBlocks Γ t).map fun β =>
    h β (sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Y) i β.1 β.2.1 β.2.2 1)).prod
  have hmem : ∀ l' ∈ S, Γ.tag t l' = l' ∧ Y.famIx t l' = Y.famIx t l := by
    intro l' hl'
    rw [List.mem_toFinset, List.mem_filter] at hl'
    obtain ⟨h1, h2⟩ := hl'
    simp only [P, Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨by simpa [sr2lnktTags] using (List.mem_filter.1 h1).2, h2.1⟩
  have hmk : ∀ l' ∈ S, sr2lnktMk Y t (Y.famIx t l) (sr2lnktInd Y t l') = l' := by
    intro l' hl'
    obtain ⟨ht, hf⟩ := hmem l' hl'
    have := hok.mk_tag l'
    simp only [sr2lnktYOf, ht] at this
    rw [← hf]; exact this
  have hterm : ∀ l' ∈ S, ((sr2lnkecBlocks Γ t).map fun β =>
      h β (Γ.af t l' β.1 β.2.1 β.2.2 1 % 2 ^ Y.yi β.2.1)).prod = G (sr2lnktInd Y t l') := by
    intro l' hl'
    refine congrArg List.prod (List.map_congr_left fun β hβ => ?_)
    obtain ⟨hs, hg, hc⟩ := (sr2lnkec_mem_blocks Γ).1 hβ
    conv_lhs => rw [← hmk l' hl']
    rw [(sr2lnkzj_mk_fld Y t hZ hs hg hc _ _).1]
  have hG0 : ∀ i, 0 ≤ G i := fun i => List.prod_nonneg fun x hx => by
    obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx; exact h0 _ _
  rw [← List.sum_toFinset _ hnd, sum_congr rfl hterm,
    ← sum_image (f := G) (g := sr2lnktInd Y t) fun x hx y hy hxy => by
      rw [← hmk x hx, ← hmk y hy, hxy]]
  calc ∑ i ∈ S.image (sr2lnktInd Y t), G i ≤ ∑ i ∈ range (sr2lnktNI Y t), G i := by
        refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => hG0 i
        obtain ⟨l', hl', rfl⟩ := mem_image.1 hi
        exact mem_range.2 ((sr2lnkl_enc_lt (sr2lnklR_pos _ _) _ :
          sr2lnktInd Y t l' < sr2lnktNI Y t))
    _ = _ := by
        unfold sr2lnktNI
        rw [← sr2lnkzr_sum_fld (t := t) (G := sr2lnklG ent) (Kc := Γ.Kc) (nk := 2)
          (r := sr2lnktRI Y) (sr2lnklR_pos _ _)]
        refine sum_congr rfl fun i _ => ?_
        simp only [G]
        rw [sr2lnkzj_blocks_prod]
        refine prod_congr rfl fun s _ => prod_congr rfl fun g _ => ?_
        rw [← prod_subset (fun x hx => mem_range.2 (lt_of_lt_of_le (mem_range.1 hx) (Γ.ks_le g)))]
        · refine prod_congr rfl fun c hc => ?_
          have hc' := mem_range.1 hc
          simp [hc']
        · intro c _ hc
          have hc' : ¬ c < Γ.ks g := fun h => hc (mem_range.2 h)
          simp [hc']

/-- **The outside row sum.** -/
theorem sr2lnkzj_out_row (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    (h : ℕ × ℕ × ℕ → ℕ → ℚ) (h0 : ∀ β d, 0 ≤ h β d) (l : ℕ) :
    ((((sr2lnktTags Γ t).map (sr2lnktYOf Y t fp).fam).dedup.filter fun κ =>
        κ != (sr2lnktYOf Y t fp).fam l).map fun κ => ((sr2lnkecBlocks Γ t).map fun β =>
          h β (Γ.af t (sr2lnktMk Y t κ 0) β.1 β.2.1 β.2.2 1 / 2 ^ Y.yi β.2.1)).prod).sum ≤
      ∏ s ∈ range t, ∏ g ∈ range (sr2lnklG ent), ∏ c ∈ range Γ.Kc, ∏ q ∈ range 2,
        ∑ d ∈ range (Y.rF g c q), (if q = 1 ∧ c < Γ.ks g then h (s, g, c) d else 1) := by
  classical
  set L0 := (((sr2lnktTags Γ t).map (sr2lnktYOf Y t fp).fam).dedup.filter fun κ =>
    κ != (sr2lnktYOf Y t fp).fam l)
  have hnd : L0.Nodup := (List.nodup_dedup _).filter _
  set G : ℕ → ℚ := fun κ => ((sr2lnkecBlocks Γ t).map fun β =>
    h β (sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 Y.rF κ β.1 β.2.1 β.2.2 1)).prod
  have hterm : ∀ κ ∈ L0.toFinset, ((sr2lnkecBlocks Γ t).map fun β =>
      h β (Γ.af t (sr2lnktMk Y t κ 0) β.1 β.2.1 β.2.2 1 / 2 ^ Y.yi β.2.1)).prod = G κ := by
    intro κ _
    refine congrArg List.prod (List.map_congr_left fun β hβ => ?_)
    obtain ⟨hs, hg, hc⟩ := (sr2lnkec_mem_blocks Γ).1 hβ
    rw [(sr2lnkzj_mk_fld Y t hZ hs hg hc _ _).2]
  have hG0 : ∀ κ, 0 ≤ G κ := fun κ => List.prod_nonneg fun x hx => by
    obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx; exact h0 _ _
  rw [← List.sum_toFinset _ hnd, sum_congr rfl hterm]
  calc (∑ κ ∈ L0.toFinset, G κ) ≤
      ∑ κ ∈ range (sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Y.rF).prod, G κ := by
        refine sum_le_sum_of_subset_of_nonneg (fun κ hκ => ?_) fun κ _ _ => hG0 κ
        rw [List.mem_toFinset] at hκ
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 (List.mem_filter.1 hκ).1)
        exact mem_range.2 (sr2lnkl_enc_lt (sr2lnklR_pos _ _) _ :
          Y.famIx t a < (sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Y.rF).prod)
    _ = _ := by
        rw [← sr2lnkzr_sum_fld (t := t) (G := sr2lnklG ent) (Kc := Γ.Kc) (nk := 2)
          (r := Y.rF) (sr2lnklR_pos _ _)]
        refine sum_congr rfl fun i _ => ?_
        simp only [G]
        rw [sr2lnkzj_blocks_prod]
        refine prod_congr rfl fun s _ => prod_congr rfl fun g _ => ?_
        rw [← prod_subset (fun x hx => mem_range.2 (lt_of_lt_of_le (mem_range.1 hx) (Γ.ks_le g)))]
        · refine prod_congr rfl fun c hc => ?_
          have hc' := mem_range.1 hc
          simp [hc']
        · intro c _ hc
          have hc' : ¬ c < Γ.ks g := fun h => hc (mem_range.2 h)
          simp [hc']

end Rows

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
# W16(d) nested kind: the two-level omitted table of an instance (`ModSr2LayNestedKindZbInst`)

Prefix `sr2lnkzi`.

* `Sr2lnkziTab L nc`: per group `g` an inner table `κ g : Fin 2^{y_i} → Perm(n_o + o_i)` and an
  outer table `ψ g : Fin 2^{y_f} → Perm(n_o + o_i + o_f)` (e.g. from `sr2lnkzw_two`).
* `sr2lnkziOm T`: the omitted chunk permutations `om g a = ΩF g (a / 2^{y_i}) ∘ (ΩI g a ⊕ id)`
  with `ΩI g a = κ g (a mod 2^{y_i})`, `ΩF g F = ψ g F` (identity past `2^{y_f}`);
  `sr2lnkzi_omOK : Sr2lnkxOmOK L nc (sr2lnkziOm T)`.
* `sr2lnkzi_tf_tgt` / `sr2lnkzi_tf_env`: the target set / envelope of `om g a` are casts of
  `sr2lnTgt (ΩI a) (ψ F)` / `sr2lnEnv (ψ F)`.
* **`sr2lnkzi_O_in`, `sr2lnkzi_O_out`**: the omitted crossing `sr2lnkprO` of an inside / outside
  pair at a real sparse block is the local crossing of the tables:
  `|κ a_l (T₀) ∖ κ a_l' (T₀)|` inside, `|Tgt(κ a_l, ψ F_l) ∖ Env(ψ F_{x₀})|` outside
  (`a_x` the chunk word of `x`, `x₀ = mkT κ 0`). At a dense block it is `0`.
-/

set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Finset

section Tab

variable (L : Sr2LaySpec) (nc : ℕ)

theorem sr2lnkzi_hA (g : ℕ) :
    sr2lnksOT L nc g + (sr2lnksPos L nc g).oi + (sr2lnksPos L nc g).of =
      sr2lnksOT L nc g + sr2lnksOS L nc g := by
  unfold sr2lnksOS; rw [Nat.add_assoc]

/-- **Two-level omitted tables** of all groups. -/
structure Sr2lnkziTab where
  κ : (g : ℕ) → Fin (2 ^ (sr2lnksPos L nc g).yi) →
    Equiv.Perm (Fin (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi))
  ψ : (g : ℕ) → Fin (2 ^ (sr2lnksPos L nc g).yf) →
    Equiv.Perm (Fin (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi + (sr2lnksPos L nc g).of))

variable {L nc}

/-- The family permutation of family chunk `F`. -/
def sr2lnkziΩF (T : Sr2lnkziTab L nc) (g F : ℕ) :
    Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)) :=
  if h : F < 2 ^ (sr2lnksPos L nc g).yf then sr2lnkdCast (sr2lnkzi_hA L nc g) (T.ψ g ⟨F, h⟩)
  else 1

/-- The individual permutation of chunk word `a`. -/
def sr2lnkziΩI (T : Sr2lnkziTab L nc) (g a : ℕ) :
    Equiv.Perm (Fin (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi)) :=
  T.κ g ⟨a % 2 ^ (sr2lnksPos L nc g).yi, Nat.mod_lt _ (by positivity)⟩

/-- **The omitted chunk permutations** of the tables. -/
def sr2lnkziOm (T : Sr2lnkziTab L nc) : Sr2lnkxOm L nc := fun g a =>
  sr2lnkziΩF T g (a / 2 ^ (sr2lnksPos L nc g).yi) *
    sr2lnkdCast (by unfold sr2lnksOS; rw [Nat.add_assoc])
      (sr2lnkdExt (q := (sr2lnksPos L nc g).of) (sr2lnkziΩI T g a))

theorem sr2lnkzi_omOK (T : Sr2lnkziTab L nc) : Sr2lnkxOmOK L nc (sr2lnkziOm T) :=
  ⟨sr2lnkziΩF T, sr2lnkziΩI T, fun _ _ => rfl⟩

/-- The target set of `om g a`. -/
theorem sr2lnkzi_tf_tgt (T : Sr2lnkziTab L nc) {g a : ℕ}
    (ha : a / 2 ^ (sr2lnksPos L nc g).yi < 2 ^ (sr2lnksPos L nc g).yf) :
    sr2lnkbrTf (m := sr2lnksOT L nc g) (sr2lnkziOm T g a) =
      (sr2lnTgt (sr2lnkziΩI T g a) (T.ψ g ⟨_, ha⟩)).map (finCongr (sr2lnkzi_hA L nc g)).toEmbedding := by
  unfold sr2lnkbrTf sr2lnkziOm sr2lnkziΩF
  rw [dif_pos ha]
  exact sr2lnkbr_tgt_cast _ _ _

/-- The envelope of `om g a`. -/
theorem sr2lnkzi_tf_env (T : Sr2lnkziTab L nc) {g a : ℕ}
    (ha : a / 2 ^ (sr2lnksPos L nc g).yi < 2 ^ (sr2lnksPos L nc g).yf) :
    sr2lnkbrTf (m := sr2lnksOT L nc g + (sr2lnksPos L nc g).oi) (sr2lnkziOm T g a) =
      (sr2lnEnv (T.ψ g ⟨_, ha⟩)).map (finCongr (sr2lnkzi_hA L nc g)).toEmbedding := by
  unfold sr2lnkbrTf sr2lnkziOm sr2lnkziΩF
  rw [dif_pos ha]
  exact sr2lnkte_env_cast _ _ _

end Tab

section Cross

variable {L : Sr2LaySpec} {n nc : ℕ} (hcap : Sr2lnksCaps L n nc) (η : ℚ) (N : ℕ) (es : List ℕ)
  (T : Sr2lnkziTab L nc) (t : ℕ)

/-- The chunk word of `x` at block `(s, g, c)` has a family part below `2^{y_f}`. -/
theorem sr2lnkzi_af_div {s g c : ℕ} (hs : s < t)
    (hg : g < sr2lnklG (sr2lnksEnt L n nc η N es))
    (hc : c < (sr2lnksGeo L n nc hcap η N es (sr2lnkziOm T)).ks g) (x : ℕ) :
    (sr2lnksGeo L n nc hcap η N es (sr2lnkziOm T)).af t x s g c 1 / 2 ^ (sr2lnksPos L nc g).yi <
      2 ^ (sr2lnksPos L nc g).yf := by
  have h := (sr2lnksGeo L n nc hcap η N es (sr2lnkziOm T)).af_lt hs hg hc (q := 1) (by norm_num) x
  have hw : (sr2lnksGeo L n nc hcap η N es (sr2lnkziOm T)).wA g 1 =
      (sr2lnksPos L nc g).yi + (sr2lnksPos L nc g).yf := rfl
  rw [hw, pow_add] at h
  exact Nat.div_lt_of_lt_mul h

/-- The crossing of two casts. -/
theorem sr2lnkzi_card_map {n m : ℕ} (h : m = n) (A B : Finset (Fin m)) :
    (A.map (finCongr h).toEmbedding \ B.map (finCongr h).toEmbedding).card = (A \ B).card := by
  rw [← Finset.map_sdiff, card_map]

/-- The target sets of two words under a common family permutation. -/
theorem sr2lnkzi_tgt_common {m b f : ℕ} (ι₁ ι₂ : Equiv.Perm (Fin (m + b)))
    (φ : Equiv.Perm (Fin (m + b + f))) :
    (sr2lnTgt ι₁ φ \ sr2lnTgt ι₂ φ).card =
      ((sr2lnT0 m b).map ι₁.toEmbedding \ (sr2lnT0 m b).map ι₂.toEmbedding).card := by
  unfold sr2lnTgt
  rw [← Finset.map_sdiff, card_map, ← Finset.map_sdiff, card_map]

local notation "Γz" => sr2lnksGeo L n nc hcap η N es (sr2lnkziOm T)
local notation "Yz" => sr2lnkdSplitOf L n nc hcap η N es (sr2lnkziOm T)

/-- The two-level property at the reference digit permutation. -/
theorem sr2lnkzi_two0 (hZ : ∀ g, (Yz).hi g ≤ (Γz).tg g ∧ (Yz).yi g ≤ (Γz).ch g) :
    Sr2lnkteTwo (Yz) t (sr2lnkprFp0 (Γz)) :=
  ⟨fun _ _ _ _ _ _ _ _ _ r hr => by
      simp only [sr2lnkprFp0, Equiv.Perm.one_symm, Equiv.Perm.one_apply]; omega,
    (sr2lnkte_two_inst L n nc hcap η N es (sr2lnkziOm T) (sr2lnkzi_omOK T) hZ t (rad := 1)
      (fun _ => 0)).2⟩

/-- **Inside omitted crossing** at a real sparse block. -/
theorem sr2lnkzi_O_in (hZ : ∀ g, (Yz).hi g ≤ (Γz).tg g ∧ (Yz).yi g ≤ (Γz).ch g) {s g c : ℕ}
    (hs : s < t) (hg : g < sr2lnklG (sr2lnksEnt L n nc η N es)) (hc : c < (Γz).ks g)
    (hd : (Γz).dense g = false) {l l' : ℕ} (hf : (Yz).famIx t l = (Yz).famIx t l') :
    sr2lnkprO (Yz) t (false, l, l') (s, g, c) =
      ((sr2lnT0 _ _).map (sr2lnkziΩI T g ((Γz).af t l s g c 1)).toEmbedding \
        (sr2lnT0 _ _).map (sr2lnkziΩI T g ((Γz).af t l' s g c 1)).toEmbedding).card := by
  have hinj : Function.Injective fun i : Fin ((Γz).oT g + (Γz).oS g) =>
      (Γz).nktPos s g c 1 i.val := fun i j h => Fin.ext (sr2lnkbr_pos_inj _ s g c 1 h)
  unfold sr2lnkprO
  simp only [sr2lnktQ, Bool.false_eq_true, ↓reduceIte]
  rw [sr2lnkbr_part_sdiff, sr2lnkbr_part_tgtO _ _ hs hg hc, sr2lnkbr_part_tgtO _ _ hs hg hc,
    ← image_sdiff _ _ hinj, card_image_of_injective _ hinj]
  unfold Sr2lnklGeo.nktPO
  rw [hd]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 := sr2lnkzi_af_div hcap η N es T t hs hg hc l
  have h2 := sr2lnkzi_af_div hcap η N es T t hs hg hc l'
  have e1 := sr2lnkzi_tf_tgt T h1
  have e2 := sr2lnkzi_tf_tgt T h2
  have hdiv : (Γz).af t l s g c 1 / 2 ^ (sr2lnksPos L nc g).yi =
      (Γz).af t l' s g c 1 / 2 ^ (sr2lnksPos L nc g).yi := by
    have a1 := sr2lnkt_fam_fld (Z := Yz) (t := t) hZ hs hg hc (q := 1) (by norm_num) l
    have a2 := sr2lnkt_fam_fld (Z := Yz) (t := t) hZ hs hg hc (q := 1) (by norm_num) l'
    rw [hf] at a1
    exact a1.symm.trans a2
  have e : (⟨_, h1⟩ : Fin (2 ^ (sr2lnksPos L nc g).yf)) = ⟨_, h2⟩ := Fin.ext hdiv
  rw [e] at e1
  change (sr2lnkbrTf (m := sr2lnksOT L nc g) (sr2lnkziOm T g ((Γz).af t l s g c 1)) \
    sr2lnkbrTf (m := sr2lnksOT L nc g) (sr2lnkziOm T g ((Γz).af t l' s g c 1))).card = _
  rw [e1, e2, sr2lnkzi_card_map, sr2lnkzi_tgt_common]

/-- **Outside omitted crossing** at a real sparse block. -/
theorem sr2lnkzi_O_out (hZ : ∀ g, (Yz).hi g ≤ (Γz).tg g ∧ (Yz).yi g ≤ (Γz).ch g) {s g c : ℕ}
    (hs : s < t) (hg : g < sr2lnklG (sr2lnksEnt L n nc η N es)) (hc : c < (Γz).ks g)
    (hd : (Γz).dense g = false) (l a' : ℕ) :
    sr2lnkprO (Yz) t (true, l, (Yz).famIx t ((Γz).tag t a')) (s, g, c) =
      (sr2lnTgt (sr2lnkziΩI T g ((Γz).af t l s g c 1))
          (T.ψ g ⟨_, sr2lnkzi_af_div hcap η N es T t hs hg hc l⟩) \
        sr2lnEnv (T.ψ g ⟨_, sr2lnkzi_af_div hcap η N es T t hs hg hc
          (sr2lnktMk (Yz) t ((Yz).famIx t ((Γz).tag t a')) 0)⟩)).card := by
  have hinj : Function.Injective fun i : Fin ((Γz).oT g + (Γz).oS g) =>
      (Γz).nktPos s g c 1 i.val := fun i j h => Fin.ext (sr2lnkbr_pos_inj _ s g c 1 h)
  unfold sr2lnkprO
  simp only [sr2lnktQ, ↓reduceIte]
  rw [sr2lnkte_env_eq (Yz) t (sr2lnkprFp0 (Γz)) hZ (sr2lnkzi_two0 hcap η N es T t hZ) a',
    sr2lnkbr_part_sdiff, sr2lnkbr_part_tgtO _ _ hs hg hc, sr2lnkte_part1 _ _ _ hs hg hc,
    ← image_sdiff _ _ hinj, card_image_of_injective _ hinj]
  unfold Sr2lnklGeo.nktPO
  rw [hd]
  simp only [Bool.false_eq_true, ↓reduceIte]
  change (sr2lnkbrTf (m := sr2lnksOT L nc g) (sr2lnkziOm T g ((Γz).af t l s g c 1)) \
    sr2lnkbrTf (m := sr2lnksOT L nc g + (sr2lnksPos L nc g).oi) (sr2lnkziOm T g ((Γz).af t
      (sr2lnktMk (Yz) t ((Yz).famIx t ((Γz).tag t a')) 0) s g c 1))).card = _
  rw [sr2lnkzi_tf_tgt T (sr2lnkzi_af_div hcap η N es T t hs hg hc l),
    sr2lnkzi_tf_env T (sr2lnkzi_af_div hcap η N es T t hs hg hc _), sr2lnkzi_card_map]

/-- **Dense blocks have no omitted crossing.** -/
theorem sr2lnkzi_O_dense {s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG (sr2lnksEnt L n nc η N es))
    (hc : c < (Γz).ks g) (hd : (Γz).dense g = true) (k : Bool × ℕ × ℕ) :
    sr2lnkprO (Yz) t k (s, g, c) = 0 := by
  unfold sr2lnkprO
  rw [card_eq_zero, sr2lnkbr_part_sdiff, sdiff_eq_empty_iff_subset,
    sr2lnkbr_part_tgtO _ _ hs hg hc]
  have hPO : ∀ x, (Γz).nktPO t x s g c = 1 := fun x => by
    unfold Sr2lnklGeo.nktPO; rw [hd]; rfl
  intro p hp
  rw [hPO] at hp
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
  have hi' : i.val < (Γz).oT g := by unfold sr2lnkbrTf at hi; exact (mem_filter.1 hi).2
  obtain ⟨b, l, κ⟩ := k
  cases b
  · simp only [sr2lnktQ, Bool.false_eq_true, ↓reduceIte]
    rw [sr2lnkbr_part_tgtO _ _ hs hg hc, hPO]
    exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi'⟩, rfl⟩
  · simp only [sr2lnktQ, ↓reduceIte]
    have hsub : sr2lnkbrPart (Γz) s g c 1 (sr2lnktEnvF (Yz) t (sr2lnkprFp0 (Γz)) κ) ⊆
        sr2lnkbrPart (Γz) s g c 1 ((sr2lnktYOf (Yz) t (sr2lnkprFp0 (Γz))).env κ) :=
      filter_subset_filter _ fun x hx => mem_union_right _ hx
    refine hsub ?_
    rw [sr2lnkte_part1 _ _ _ hs hg hc, hPO]
    exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _,
      lt_of_lt_of_le hi' (Nat.le_add_right _ _)⟩, rfl⟩

end Cross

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
# W16(d) nested kind: the row sums at the instance (`ModSr2LayNestedKindZbRowJ`)

Prefix `sr2lnkzk`.

* `sr2lnkzk_fld_le`: the field product of `sr2lnkzj_in_row` / `sr2lnkzj_out_row` at radices
  `sr2lnklR ks w` is at most `Π_g (2^{w g 0} A_g)^{ks g · t}` once every chunk sum
  `Σ_{d < 2^{w g 1}} h (s,g,c) d` is at most `A_g`.
* **`sr2lnkzk_in_inst`**: at the instance geometry with the two-level tables `T`, for every tag
  `l`, `Σ_{l' inside l} Π_β θ_g^{o_β(false,l,l')} ≤ Π_g (2^{hi_g} AI_g)^{ks_g t}` given the inner
  table rows `1 + Σ_{a' ≠ a} θ_g^{|κ a(T₀) ∖ κ a'(T₀)|} ≤ AI_g` (sparse) and `2^{yi_g} ≤ AI_g`
  (dense).
* **`sr2lnkzk_out_inst`**: likewise `Σ_{κ outside l} Π_β θ_g^{o_β(true,l,κ)} ≤
  Π_g (2^{tg_g − hi_g} AO_g)^{ks_g t}` given the outer rows
  `1 + Σ_{F' ≠ F} θ_g^{|Tgt(κ i, ψ F) ∖ Env(ψ F')|} ≤ AO_g` (sparse) and `2^{yf_g} ≤ AO_g` (dense).
-/

set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. The field product -/

theorem sr2lnkzk_fld_le {t G Kc : ℕ} {ks : ℕ → ℕ} (hks : ∀ g, ks g ≤ Kc) (w : ℕ → ℕ → ℕ)
    (h : ℕ × ℕ × ℕ → ℕ → ℚ) (h0 : ∀ β d, 0 ≤ h β d) (A : ℕ → ℚ)
    (hA : ∀ s < t, ∀ g < G, ∀ c < ks g, ∑ d ∈ range (2 ^ w g 1), h (s, g, c) d ≤ A g) :
    ∏ s ∈ range t, ∏ g ∈ range G, ∏ c ∈ range Kc, ∏ q ∈ range 2,
        ∑ d ∈ range (sr2lnklR ks w g c q), (if q = 1 ∧ c < ks g then h (s, g, c) d else 1) ≤
      ∏ g ∈ range G, ((2 : ℚ) ^ w g 0 * A g) ^ (ks g * t) := by
  have hF0 : ∀ s g c q, 0 ≤ ∑ d ∈ range (sr2lnklR ks w g c q),
      (if q = 1 ∧ c < ks g then h (s, g, c) d else (1 : ℚ)) := fun s g c q =>
    sum_nonneg fun d _ => by split_ifs <;> first | exact h0 _ _ | norm_num
  have hc : ∀ s < t, ∀ g < G, ∏ c ∈ range Kc, ∏ q ∈ range 2,
      ∑ d ∈ range (sr2lnklR ks w g c q), (if q = 1 ∧ c < ks g then h (s, g, c) d else 1) ≤
      ((2 : ℚ) ^ w g 0 * A g) ^ ks g := by
    intro s hs g hg
    rw [← prod_subset (s₁ := range (ks g)) (fun x hx => mem_range.2
      (lt_of_lt_of_le (mem_range.1 hx) (hks g)))]
    · calc ∏ c ∈ range (ks g), ∏ q ∈ range 2, ∑ d ∈ range (sr2lnklR ks w g c q),
              (if q = 1 ∧ c < ks g then h (s, g, c) d else 1)
            ≤ ∏ _c ∈ range (ks g), ((2 : ℚ) ^ w g 0 * A g) := by
              refine prod_le_prod (fun c _ => prod_nonneg fun q _ => hF0 s g c q) fun c hc' => ?_
              have hc := mem_range.1 hc'
              simp only [prod_range_succ, prod_range_zero, one_mul, sr2lnklR, if_pos hc]
              simp only [zero_ne_one, false_and, ↓reduceIte, sum_const, card_range, nsmul_eq_mul,
                mul_one, true_and, if_pos hc]
              push_cast
              exact mul_le_mul_of_nonneg_left (hA s hs g hg c hc) (by positivity)
          _ = _ := by rw [prod_const, card_range]
    · intro c _ hc
      have hc' : ¬ c < ks g := fun h => hc (mem_range.2 h)
      simp [sr2lnklR, hc']
  calc _ ≤ ∏ _s ∈ range t, ∏ g ∈ range G, ((2 : ℚ) ^ w g 0 * A g) ^ ks g := by
        refine prod_le_prod (fun s _ => prod_nonneg fun g _ => prod_nonneg fun c _ =>
          prod_nonneg fun q _ => hF0 s g c q) fun s hs => ?_
        refine prod_le_prod (fun g _ => prod_nonneg fun c _ => prod_nonneg fun q _ => hF0 s g c q)
          fun g hg => hc s (mem_range.1 hs) g (mem_range.1 hg)
    _ = _ := by
        rw [prod_const, card_range, ← prod_pow]
        refine prod_congr rfl fun g _ => ?_
        rw [← pow_mul]

/-! ## 2. The instance rows -/

section Inst

variable {L : Sr2LaySpec} {n nc : ℕ} (hcap : Sr2lnksCaps L n nc) (η : ℚ) (N : ℕ) (es : List ℕ)
  (T : Sr2lnkziTab L nc) (t : ℕ)

local notation "Γz" => sr2lnksGeo L n nc hcap η N es (sr2lnkziOm T)
local notation "Yz" => sr2lnkdSplitOf L n nc hcap η N es (sr2lnkziOm T)

theorem sr2lnkzk_ΩI_mod (T : Sr2lnkziTab L nc) (g a : ℕ) :
    sr2lnkziΩI T g (a % 2 ^ (sr2lnksPos L nc g).yi) = sr2lnkziΩI T g a := by
  unfold sr2lnkziΩI; simp only [Nat.mod_mod]

theorem sr2lnkzk_ΩI_fin (T : Sr2lnkziTab L nc) (g : ℕ) (a : Fin (2 ^ (sr2lnksPos L nc g).yi)) :
    sr2lnkziΩI T g a.val = T.κ g a := by
  unfold sr2lnkziΩI; congr 1; exact Fin.ext (Nat.mod_eq_of_lt a.isLt)

/-- The inner chunk sum of a sparse block is `1 + row`. -/
theorem sr2lnkzk_in_chunk (θ : ℚ) (g a0 : ℕ) :
    ∑ d ∈ range (2 ^ (sr2lnksPos L nc g).yi), θ ^ ((sr2lnT0 _ _).map
        (sr2lnkziΩI T g a0).toEmbedding \ (sr2lnT0 _ _).map (sr2lnkziΩI T g d).toEmbedding).card =
      1 + ∑ a' ∈ univ.erase (⟨a0 % 2 ^ (sr2lnksPos L nc g).yi, Nat.mod_lt _ (by positivity)⟩ :
          Fin (2 ^ (sr2lnksPos L nc g).yi)), θ ^ ((sr2lnT0 _ _).map
        (T.κ g ⟨a0 % 2 ^ (sr2lnksPos L nc g).yi, Nat.mod_lt _ (by positivity)⟩).toEmbedding \
          (sr2lnT0 _ _).map (T.κ g a').toEmbedding).card := by
  rw [← Fin.sum_univ_eq_sum_range (fun d => θ ^ ((sr2lnT0 _ _).map
    (sr2lnkziΩI T g a0).toEmbedding \ (sr2lnT0 _ _).map (sr2lnkziΩI T g d).toEmbedding).card),
    ← add_sum_erase _ _ (mem_univ (⟨a0 % 2 ^ (sr2lnksPos L nc g).yi, Nat.mod_lt _ (by positivity)⟩ :
      Fin (2 ^ (sr2lnksPos L nc g).yi)))]
  simp only [sr2lnkzk_ΩI_fin]
  have e : sr2lnkziΩI T g a0 = T.κ g ⟨a0 % 2 ^ (sr2lnksPos L nc g).yi, Nat.mod_lt _ (by positivity)⟩ :=
    rfl
  rw [sr2lnkzk_ΩI_mod, e, sdiff_self, bot_eq_empty, card_empty, pow_zero]

/-- **The inside row sum at the instance.** -/
theorem sr2lnkzk_in_inst (hZ : ∀ g, (Yz).hi g ≤ (Γz).tg g ∧ (Yz).yi g ≤ (Γz).ch g)
    (θ : ℕ → ℚ) (hθ0 : ∀ g, 0 ≤ θ g) (AI : ℕ → ℚ)
    (hAs : ∀ g < sr2lnklG (sr2lnksEnt L n nc η N es), (Γz).dense g = false →
      ∀ a, 1 + ∑ a' ∈ univ.erase a, θ g ^ ((sr2lnT0 _ _).map (T.κ g a).toEmbedding \
        (sr2lnT0 _ _).map (T.κ g a').toEmbedding).card ≤ AI g)
    (hAd : ∀ g < sr2lnklG (sr2lnksEnt L n nc η N es), (Γz).dense g = true →
      (2 : ℚ) ^ (sr2lnksPos L nc g).yi ≤ AI g) (l : ℕ) :
    (((sr2lnktTags (Γz) t).filter fun l' =>
        (sr2lnktYOf (Yz) t (sr2lnkprFp0 (Γz))).fam l' == (sr2lnktYOf (Yz) t (sr2lnkprFp0 (Γz))).fam l &&
          l' != l).map fun l' =>
        ((sr2lnkecBlocks (Γz) t).map fun β => θ β.2.1 ^ sr2lnkprO (Yz) t (false, l, l') β).prod).sum ≤
      ∏ g ∈ range (sr2lnklG (sr2lnksEnt L n nc η N es)),
        ((2 : ℚ) ^ (Yz).hi g * AI g) ^ ((Γz).ks g * t) := by
  set h : ℕ × ℕ × ℕ → ℕ → ℚ := fun β d => if (Γz).dense β.2.1 then 1 else
    θ β.2.1 ^ ((sr2lnT0 _ _).map (sr2lnkziΩI T β.2.1 ((Γz).af t l β.1 β.2.1 β.2.2 1)).toEmbedding \
      (sr2lnT0 _ _).map (sr2lnkziΩI T β.2.1 d).toEmbedding).card with hh
  have h0 : ∀ β d, 0 ≤ h β d := fun β d => by
    simp only [hh]; split_ifs
    · norm_num
    · exact pow_nonneg (hθ0 _) _
  have hcongr : ((sr2lnktTags (Γz) t).filter fun l' =>
        (sr2lnktYOf (Yz) t (sr2lnkprFp0 (Γz))).fam l' == (sr2lnktYOf (Yz) t (sr2lnkprFp0 (Γz))).fam l &&
          l' != l).map (fun l' =>
        ((sr2lnkecBlocks (Γz) t).map fun β => θ β.2.1 ^ sr2lnkprO (Yz) t (false, l, l') β).prod) =
      ((sr2lnktTags (Γz) t).filter fun l' =>
        (sr2lnktYOf (Yz) t (sr2lnkprFp0 (Γz))).fam l' == (sr2lnktYOf (Yz) t (sr2lnkprFp0 (Γz))).fam l &&
          l' != l).map (fun l' => ((sr2lnkecBlocks (Γz) t).map fun β =>
          h β ((Γz).af t l' β.1 β.2.1 β.2.2 1 % 2 ^ (Yz).yi β.2.1)).prod) := by
    refine List.map_congr_left fun l' hl' => congrArg List.prod
      (List.map_congr_left fun β hβ => ?_)
    have hf : (Yz).famIx t l = (Yz).famIx t l' := by
      have := (List.mem_filter.1 hl').2
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact this.1.symm
    obtain ⟨s, g, c⟩ := β
    obtain ⟨hs, hg, hc⟩ := (sr2lnkec_mem_blocks _).1 hβ
    simp only [hh]
    cases hd : (Γz).dense g
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sr2lnkzi_O_in hcap η N es T t hZ hs hg hc hd hf]
      dsimp only
      rw [show (Yz).yi g = (sr2lnksPos L nc g).yi from rfl, sr2lnkzk_ΩI_mod]
    · simp only [↓reduceIte]
      rw [sr2lnkzi_O_dense hcap η N es T t hs hg hc hd, pow_zero]
  rw [hcongr]
  refine (sr2lnkzj_in_row (Yz) t hZ (sr2lnkprFp0 (Γz)) h h0).trans ?_
  refine sr2lnkzk_fld_le (Γz).ks_le (sr2lnktWI (Yz)) h h0 AI fun s hs g hg c hc => ?_
  show ∑ d ∈ range (2 ^ (sr2lnksPos L nc g).yi), h (s, g, c) d ≤ AI g
  simp only [hh]
  cases hd : (Γz).dense g
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [sr2lnkzk_in_chunk]
    exact hAs g hg hd _
  · simp only [↓reduceIte, sum_const, card_range, nsmul_eq_mul, mul_one]
    push_cast
    exact hAd g hg hd

/-- The outer table as a total function. -/
def sr2lnkzkΨ (T : Sr2lnkziTab L nc) (g F : ℕ) :
    Equiv.Perm (Fin (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi + (sr2lnksPos L nc g).of)) :=
  if h : F < 2 ^ (sr2lnksPos L nc g).yf then T.ψ g ⟨F, h⟩ else 1

/-- The outer chunk sum of a sparse block is `1 + row`. -/
theorem sr2lnkzk_out_chunk (θ : ℚ) (g a0 F0 : ℕ) (hF0 : F0 < 2 ^ (sr2lnksPos L nc g).yf) :
    ∑ d ∈ range (2 ^ (sr2lnksPos L nc g).yf), θ ^ (sr2lnTgt (sr2lnkziΩI T g a0)
        (sr2lnkzkΨ T g F0) \ sr2lnEnv (sr2lnkzkΨ T g d)).card =
      1 + ∑ F' ∈ univ.erase (⟨F0, hF0⟩ : Fin (2 ^ (sr2lnksPos L nc g).yf)),
        θ ^ (sr2lnTgt (T.κ g ⟨a0 % 2 ^ (sr2lnksPos L nc g).yi, Nat.mod_lt _ (by positivity)⟩)
          (T.ψ g ⟨F0, hF0⟩) \ sr2lnEnv (T.ψ g F')).card := by
  rw [← Fin.sum_univ_eq_sum_range (fun d => θ ^ (sr2lnTgt (sr2lnkziΩI T g a0)
        (sr2lnkzkΨ T g F0) \ sr2lnEnv (sr2lnkzkΨ T g d)).card),
    ← add_sum_erase _ _ (mem_univ (⟨F0, hF0⟩ : Fin (2 ^ (sr2lnksPos L nc g).yf)))]
  have eΨ : ∀ F : Fin (2 ^ (sr2lnksPos L nc g).yf), sr2lnkzkΨ T g F.val = T.ψ g F := fun F => by
    unfold sr2lnkzkΨ; rw [dif_pos F.isLt]
  simp only [eΨ]
  have e : sr2lnkziΩI T g a0 = T.κ g ⟨a0 % 2 ^ (sr2lnksPos L nc g).yi, Nat.mod_lt _ (by positivity)⟩ :=
    rfl
  rw [eΨ ⟨F0, hF0⟩, e, sdiff_eq_empty_iff_subset.2 (sr2lnTgt_subset_env _ _), card_empty, pow_zero]

/-- **The outside row sum at the instance.** -/
theorem sr2lnkzk_out_inst (hZ : ∀ g, (Yz).hi g ≤ (Γz).tg g ∧ (Yz).yi g ≤ (Γz).ch g)
    (θ : ℕ → ℚ) (hθ0 : ∀ g, 0 ≤ θ g) (AO : ℕ → ℚ)
    (hAs : ∀ g < sr2lnklG (sr2lnksEnt L n nc η N es), (Γz).dense g = false →
      ∀ i F, 1 + ∑ F' ∈ univ.erase F, θ g ^ (sr2lnTgt (T.κ g i) (T.ψ g F) \
        sr2lnEnv (T.ψ g F')).card ≤ AO g)
    (hAd : ∀ g < sr2lnklG (sr2lnksEnt L n nc η N es), (Γz).dense g = true →
      (2 : ℚ) ^ (sr2lnksPos L nc g).yf ≤ AO g) (l : ℕ) :
    (((((sr2lnktTags (Γz) t).map (sr2lnktYOf (Yz) t (sr2lnkprFp0 (Γz))).fam).dedup.filter fun κ =>
        κ != (sr2lnktYOf (Yz) t (sr2lnkprFp0 (Γz))).fam l)).map fun κ =>
        ((sr2lnkecBlocks (Γz) t).map fun β => θ β.2.1 ^ sr2lnkprO (Yz) t (true, l, κ) β).prod).sum ≤
      ∏ g ∈ range (sr2lnklG (sr2lnksEnt L n nc η N es)),
        ((2 : ℚ) ^ ((Γz).tg g - (Yz).hi g) * AO g) ^ ((Γz).ks g * t) := by
  set h : ℕ × ℕ × ℕ → ℕ → ℚ := fun β d => if (Γz).dense β.2.1 then 1 else
    θ β.2.1 ^ (sr2lnTgt (sr2lnkziΩI T β.2.1 ((Γz).af t l β.1 β.2.1 β.2.2 1))
      (sr2lnkzkΨ T β.2.1 ((Γz).af t l β.1 β.2.1 β.2.2 1 / 2 ^ (sr2lnksPos L nc β.2.1).yi)) \
      sr2lnEnv (sr2lnkzkΨ T β.2.1 d)).card with hh
  have h0 : ∀ β d, 0 ≤ h β d := fun β d => by
    simp only [hh]; split_ifs
    · norm_num
    · exact pow_nonneg (hθ0 _) _
  have hcongr : ((((sr2lnktTags (Γz) t).map (sr2lnktYOf (Yz) t (sr2lnkprFp0 (Γz))).fam).dedup.filter
      fun κ => κ != (sr2lnktYOf (Yz) t (sr2lnkprFp0 (Γz))).fam l)).map (fun κ =>
        ((sr2lnkecBlocks (Γz) t).map fun β => θ β.2.1 ^ sr2lnkprO (Yz) t (true, l, κ) β).prod) =
      ((((sr2lnktTags (Γz) t).map (sr2lnktYOf (Yz) t (sr2lnkprFp0 (Γz))).fam).dedup.filter
      fun κ => κ != (sr2lnktYOf (Yz) t (sr2lnkprFp0 (Γz))).fam l)).map (fun κ =>
        ((sr2lnkecBlocks (Γz) t).map fun β => h β ((Γz).af t (sr2lnktMk (Yz) t κ 0) β.1 β.2.1
          β.2.2 1 / 2 ^ (Yz).yi β.2.1)).prod) := by
    refine List.map_congr_left fun κ hκ => congrArg List.prod
      (List.map_congr_left fun β hβ => ?_)
    obtain ⟨l'', hl'', rfl⟩ := List.mem_map.1 (List.mem_dedup.1 (List.mem_filter.1 hκ).1)
    have htag : (Γz).tag t l'' = l'' := by
      simpa [sr2lnktTags] using (List.mem_filter.1 hl'').2
    obtain ⟨s, g, c⟩ := β
    obtain ⟨hs, hg, hc⟩ := (sr2lnkec_mem_blocks _).1 hβ
    simp only [hh]
    show _ = if (Γz).dense g = true then 1 else θ g ^ (sr2lnTgt (sr2lnkziΩI T g ((Γz).af t l s g c 1))
      (sr2lnkzkΨ T g ((Γz).af t l s g c 1 / 2 ^ (sr2lnksPos L nc g).yi)) \
      sr2lnEnv (sr2lnkzkΨ T g ((Γz).af t (sr2lnktMk (Yz) t ((Yz).famIx t l'') 0) s g c 1 /
        2 ^ (sr2lnksPos L nc g).yi))).card
    cases hd : (Γz).dense g
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hO := sr2lnkzi_O_out hcap η N es T t hZ hs hg hc hd l l''
      rw [htag] at hO
      change θ g ^ sr2lnkprO (Yz) t (true, l, (Yz).famIx t l'') (s, g, c) = _
      rw [hO]
      unfold sr2lnkzkΨ
      rw [dif_pos (sr2lnkzi_af_div hcap η N es T t hs hg hc _),
        dif_pos (sr2lnkzi_af_div hcap η N es T t hs hg hc _)]
    · simp only [↓reduceIte]
      rw [sr2lnkzi_O_dense hcap η N es T t hs hg hc hd, pow_zero]
  rw [hcongr]
  refine (sr2lnkzj_out_row (Yz) t hZ (sr2lnkprFp0 (Γz)) h h0 l).trans ?_
  refine (sr2lnkzk_fld_le (Γz).ks_le
    (fun g q => if q = 0 then (Γz).tg g - (Yz).hi g else (Γz).ch g - (Yz).yi g) h h0 AO
    fun s hs g hg c hc => ?_).trans (le_of_eq (prod_congr rfl fun g _ => by simp))
  have hw : (Γz).ch g - (Yz).yi g = (sr2lnksPos L nc g).yf := by
    show (sr2lnksPos L nc g).yi + (sr2lnksPos L nc g).yf - (sr2lnksPos L nc g).yi = _
    omega
  simp only [one_ne_zero, ↓reduceIte, hw]
  simp only [hh]
  cases hd : (Γz).dense g
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [sr2lnkzk_out_chunk T _ g _ _ (sr2lnkzi_af_div hcap η N es T t hs hg hc l)]
    exact hAs g hg hd _ _
  · simp only [↓reduceIte, sum_const, card_range, nsmul_eq_mul, mul_one]
    push_cast
    exact hAd g hg hd

end Inst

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
# W16(d) nested kind: means of the dyadic cells (`ModSr2LayNestedKindZbCell`)

Prefix `sr2lnkzc`.
Hence the cell mean of a dyadic cell is at most twice the
cell mean of the `θ` cell (`sr2lnkzc_cm_le_smul`), and a term's mean is at most
`2^{#blocks} · wt · Π_β θ_g^{o_β} M_g` (`sr2lnkzc_in_cm_le`, `sr2lnkzc_out_cm_le`), with `M_g`
the per-donor receiver bound of `sr2lnklt_in_cm_le` / `sr2lnklt_out_cm_le`.
-/

set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Cell means: monotonicity and scaling -/

/-- **Cell mean comparison**: if `c.loc ≤ a · c'.loc` pointwise on the same digits, the cell
mean of `c` is at most `a` times that of `c'`. -/
theorem sr2lnkzc_cm_le_smul {nd rad : ℕ} (hrad : 0 < rad) {ix : List ℕ} {f g : List ℕ → ℚ}
    {a : ℚ} (h : ∀ v, f v ≤ a * g v) :
    (⟨ix, f⟩ : Sr2lnkeCell).cm nd rad [] ≤ a * (⟨ix, g⟩ : Sr2lnkeCell).cm nd rad [] := by
  rw [sr2lnklb_cm_eq hrad, sr2lnklb_cm_eq hrad, mul_div_assoc', mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun φ _ => h _) (Nat.cast_nonneg _)

/-! ## 2. The dyadic factor -/

/-- **`2^{−⌊u e⌋} ≤ 2 θ^e`** for `θ ≥ 2^{−u}`, `u ≥ 0`. -/
theorem sr2lnkzc_dy_le {u : ℚ} (hu : 0 ≤ u) {θ : ℚ} (hθ : (2 : ℝ) ^ (-(u : ℝ)) ≤ θ) (e : ℕ) :
    sr2lnkprDy u e ≤ 2 * θ ^ e := by
  have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(u : ℝ)) := by positivity
  have key : ((sr2lnkprDy u e : ℚ) : ℝ) ≤ ((2 * θ ^ e : ℚ) : ℝ) := by
    unfold sr2lnkprDy
    push_cast
    have hfl : ((u : ℝ) * e) - 1 ≤ ((⌊u * e⌋ : ℤ) : ℝ) := by
      have := Int.sub_one_lt_floor (u * (e : ℚ))
      have h' : (((u * e - 1 : ℚ)) : ℝ) ≤ (((⌊u * e⌋ : ℤ) : ℚ) : ℝ) := by
        exact_mod_cast this.le
      push_cast at h'; exact h'
    calc (2 : ℝ) ^ (-(⌊u * (e : ℚ)⌋ : ℤ)) = (2 : ℝ) ^ (-(((⌊u * e⌋ : ℤ) : ℝ))) := by
          rw [← Real.rpow_intCast]; push_cast; rfl
      _ ≤ (2 : ℝ) ^ (1 - (u : ℝ) * e) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 * ((2 : ℝ) ^ (-(u : ℝ))) ^ e := by
          rw [Real.rpow_sub (by norm_num), Real.rpow_one, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num), neg_mul, Real.rpow_neg (by norm_num), div_eq_mul_inv]
      _ ≤ 2 * (θ : ℝ) ^ e := by gcongr
  exact_mod_cast key

/-! ## 3. Term means of the dyadic tests -/

section Split

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) (t : ℕ)

theorem sr2lnkzc_prod_two (l : List (ℕ × ℕ × ℕ)) (f : ℕ × ℕ × ℕ → ℚ) :
    (l.map fun β => 2 * f β).prod = 2 ^ l.length * (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons, ih, List.length_cons]; ring

/-- A dyadic term's mean is at most `2^{#blocks}` times the mean of the `θ` term. -/
theorem sr2lnkzc_term_le {rad : ℕ} (hrad : 0 < rad) {wt : ℚ} (hwt : 0 ≤ wt) (x₁ x₂ : ℕ)
    (loc loc' : ℕ × ℕ × ℕ → List ℕ → ℚ) (hloc : ∀ β v, 0 ≤ loc β v)
    (hle : ∀ β ∈ sr2lnkecBlocks Γ t, ∀ v, loc β v ≤ 2 * loc' β v) :
    (sr2lnkecTerm Y t wt x₁ x₂ loc).cm (Y.nd t) rad [] ≤
      2 ^ (sr2lnkecBlocks Γ t).length * (sr2lnkecTerm Y t wt x₁ x₂ loc').cm (Y.nd t) rad [] := by
  unfold Sr2lnkeTerm.cm sr2lnkecTerm
  simp only [List.map_map]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hwt
  rw [← sr2lnkzc_prod_two]
  refine sr2lnklt_prod_le _ _ _ (fun β _ => sr2lnklt_cell_cm_nonneg hrad _ fun v => hloc β v)
    fun β hβ => ?_
  exact sr2lnkzc_cm_le_smul hrad (hle β hβ)

variable (L : Sr2LaySpec)

/-- **Inside dyadic term mean**: for an inside pair `k` (`k.1 = false`) with receiver in the
donor's family and a distinct tag. -/
theorem sr2lnkzc_in_cm_le {rad : ℕ} (hrad : 0 < rad)
    (hdvd : ∀ g < sr2lnklG ent, (Γ.fT g + Y.bW g).factorial ∣ rad) {p α : ℕ}
    (hu : ∀ g, 0 ≤ sr2lnkprU L p α g) {θ : ℕ → ℚ}
    (hθ : ∀ g, (2 : ℝ) ^ (-((sr2lnkprU L p α g : ℚ) : ℝ)) ≤ θ g)
    {k : Bool × ℕ × ℕ} (hk : k.1 = false) {wt : ℚ} (hwt : 0 ≤ wt)
    (hfam : Y.famIx t k.2.1 = Y.famIx t (sr2lnkprX2 Y t k))
    (htag : Y.tagIx t k.2.1 ≠ Y.tagIx t (sr2lnkprX2 Y t k)) (M : ℕ → ℚ)
    (hM : ∀ g < sr2lnklG ent, ∀ (ι₁ : Equiv.Perm (Fin (Γ.fT g + Y.bW g)))
      (φ : Equiv.Perm (Fin (Γ.fT g + Y.bW g + Y.fW g))),
      ∑ ι₂, θ g ^ (sr2lnTgt ι₁ φ \ sr2lnTgt ι₂ φ).card ≤ (Γ.fT g + Y.bW g).factorial * M g) :
    (sr2lnkecTerm Y t wt k.2.1 (sr2lnkprX2 Y t k) (sr2lnkprLoc Y t L p α k)).cm (Y.nd t) rad [] ≤
      2 ^ (sr2lnkecBlocks Γ t).length *
        (wt * ((sr2lnkecBlocks Γ t).map fun β => θ β.2.1 ^ sr2lnkprO Y t k β * M β.2.1).prod) := by
  have hθ0 : ∀ g, 0 ≤ θ g := fun g => by
    have : (0 : ℝ) ≤ θ g := le_trans (by positivity) (hθ g)
    exact_mod_cast this
  refine (sr2lnkzc_term_le Y t hrad hwt _ _ _ (sr2lnkltLocIn Y θ (sr2lnkprO Y t k))
    (fun β v => (sr2lnkpr_dy_pos _ _).le) fun β _ v => ?_).trans
    (mul_le_mul_of_nonneg_left (sr2lnklt_in_cm_le Y hrad hdvd hθ0 _ hwt hfam htag M hM)
      (by positivity))
  unfold sr2lnkltLocIn sr2lnkecLoc sr2lnkprSc
  rw [hk]
  exact sr2lnkzc_dy_le (hu _) (hθ _) _

/-- **Outside dyadic term mean**: for an outside pair `k` (`k.1 = true`) whose receiver word is
in another family. -/
theorem sr2lnkzc_out_cm_le {rad : ℕ} (hrad : 0 < rad)
    (hdvd : ∀ g < sr2lnklG ent, (Γ.fT g + Y.bW g + Y.fW g).factorial ∣ rad) {p α : ℕ}
    (hu : ∀ g, 0 ≤ sr2lnkprU L p α g) {θ : ℕ → ℚ}
    (hθ : ∀ g, (2 : ℝ) ^ (-((sr2lnkprU L p α g : ℚ) : ℝ)) ≤ θ g)
    {k : Bool × ℕ × ℕ} (hk : k.1 = true) {wt : ℚ} (hwt : 0 ≤ wt)
    (hfam : Y.famIx t k.2.1 ≠ Y.famIx t (sr2lnkprX2 Y t k)) (M : ℕ → ℚ)
    (hM : ∀ g < sr2lnklG ent, ∀ (ι₁ : Equiv.Perm (Fin (Γ.fT g + Y.bW g)))
      (φ₁ : Equiv.Perm (Fin (Γ.fT g + Y.bW g + Y.fW g))),
      ∑ φ₂, θ g ^ (sr2lnTgt ι₁ φ₁ \ sr2lnEnv φ₂).card ≤
        (Γ.fT g + Y.bW g + Y.fW g).factorial * M g) :
    (sr2lnkecTerm Y t wt k.2.1 (sr2lnkprX2 Y t k) (sr2lnkprLoc Y t L p α k)).cm (Y.nd t) rad [] ≤
      2 ^ (sr2lnkecBlocks Γ t).length *
        (wt * ((sr2lnkecBlocks Γ t).map fun β => θ β.2.1 ^ sr2lnkprO Y t k β * M β.2.1).prod) := by
  have hθ0 : ∀ g, 0 ≤ θ g := fun g => by
    have : (0 : ℝ) ≤ θ g := le_trans (by positivity) (hθ g)
    exact_mod_cast this
  refine (sr2lnkzc_term_le Y t hrad hwt _ _ _ (sr2lnkltLocOut Y θ (sr2lnkprO Y t k))
    (fun β v => (sr2lnkpr_dy_pos _ _).le) fun β _ v => ?_).trans
    (mul_le_mul_of_nonneg_left (sr2lnklt_out_cm_le Y hrad hdvd hθ0 _ hwt hfam M hM)
      (by positivity))
  unfold sr2lnkltLocOut sr2lnkecLoc sr2lnkprSc
  rw [hk]
  exact sr2lnkzc_dy_le (hu _) (hθ _) _

end Split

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
# W16(d) nested kind: the normalizer as a sum over pairs (`ModSr2LayNestedKindZbSum`)

Prefix `sr2lnkzs`.
* `sr2lnkzs_Z_eq`: `Z_{pK+α}` of the nested tests is the sum over the listed pairs `k` of
  population `p` of the term means `(sr2lnkecTerm … (sr2lnkprLoc … k)).cm`.
* **`sr2lnkzs_Z_le`**: `Z_{pK+α} ≤ 2^{#blocks} Σ_k Wt(k) Π_β θ_g^{o_β(k)} M_g`, given the per-donor
  receiver bounds `M` (inside and outside, e.g. `sr2lnklb_in_M` / `sr2lnklb_out_M`) and a
  rational `θ_g ≥ 2^{−u_g}` (tag distinctness from `sr2lnkzt_tagIx_inj`).
-/

set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Finset

section Z

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) (t : ℕ)

/-- **The normalizer of test `p·K + α`** as a sum over pairs. -/
theorem sr2lnkzs_Z_eq (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (pIn pOut : ℕ) {p α : ℕ} (hα : α < sr2lnkesK L) (nd rad : ℕ) :
    (sr2lnkesData Y t S L N es inst π pIn pOut).Z nd rad (p * sr2lnkesK L + α) =
      (((sr2lnktPairs Γ t (sr2lnktYOf Y t (sr2lnkprFp0 Γ))).filter fun k =>
          decide (sr2lnkprPop pIn pOut k = p)).map fun k =>
        (sr2lnkecTerm Y t (sr2lnkesWt S L N es p (sr2lnkesQB Y t k) (sr2lnkbrPc Γ t)
            (numR / Γ.PV t + 1) (sr2lnkprMass Γ t inst π k.2.1)) k.2.1 (sr2lnkprX2 Y t k)
          (sr2lnkprLoc Y t L p α k)).cm nd rad []).sum := by
  have hK : 0 < sr2lnkesK L := by unfold sr2lnkesK; omega
  have hdiv : (p * sr2lnkesK L + α) / sr2lnkesK L = p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hα, zero_add]
  have hmod : (p * sr2lnkesK L + α) % sr2lnkesK L = α := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hα]
  simp only [Sr2lnkeData.Z, sr2lnkesData, sr2lnkecData, sr2lnkeTestCm, hdiv, hmod, sr2lnkesTst,
    List.map_map]
  rfl

/-- **The normalizer bound by blocks.** -/
theorem sr2lnkzs_Z_le (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (pIn pOut : ℕ) {p α : ℕ} (hα : α < sr2lnkesK L) {rad : ℕ} (hrad : 0 < rad)
    (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) (hnI : 0 < sr2lnktNI Y t)
    (hdvdI : ∀ g < sr2lnklG ent, (Γ.fT g + Y.bW g).factorial ∣ rad)
    (hdvdO : ∀ g < sr2lnklG ent, (Γ.fT g + Y.bW g + Y.fW g).factorial ∣ rad)
    (hu : ∀ g, 0 ≤ sr2lnkprU L p α g) {θ : ℕ → ℚ}
    (hθ : ∀ g, (2 : ℝ) ^ (-((sr2lnkprU L p α g : ℚ) : ℝ)) ≤ θ g)
    (MI MO : ℕ → ℚ)
    (hMI : ∀ g < sr2lnklG ent, ∀ (ι₁ : Equiv.Perm (Fin (Γ.fT g + Y.bW g)))
      (φ : Equiv.Perm (Fin (Γ.fT g + Y.bW g + Y.fW g))),
      ∑ ι₂, θ g ^ (sr2lnTgt ι₁ φ \ sr2lnTgt ι₂ φ).card ≤ (Γ.fT g + Y.bW g).factorial * MI g)
    (hMO : ∀ g < sr2lnklG ent, ∀ (ι₁ : Equiv.Perm (Fin (Γ.fT g + Y.bW g)))
      (φ₁ : Equiv.Perm (Fin (Γ.fT g + Y.bW g + Y.fW g))),
      ∑ φ₂, θ g ^ (sr2lnTgt ι₁ φ₁ \ sr2lnEnv φ₂).card ≤
        (Γ.fT g + Y.bW g + Y.fW g).factorial * MO g) :
    (sr2lnkesData Y t S L N es inst π pIn pOut).Z (Y.nd t) rad (p * sr2lnkesK L + α) ≤
      2 ^ (sr2lnkecBlocks Γ t).length *
        (((sr2lnktPairs Γ t (sr2lnktYOf Y t (sr2lnkprFp0 Γ))).filter fun k =>
          decide (sr2lnkprPop pIn pOut k = p)).map fun k =>
          sr2lnkesWt S L N es p (sr2lnkesQB Y t k) (sr2lnkbrPc Γ t) (numR / Γ.PV t + 1)
              (sr2lnkprMass Γ t inst π k.2.1) *
            ((sr2lnkecBlocks Γ t).map fun β =>
              θ β.2.1 ^ sr2lnkprO Y t k β * (if k.1 then MO β.2.1 else MI β.2.1)).prod).sum := by
  rw [sr2lnkzs_Z_eq Y t S L N es inst π pIn pOut hα, ← List.sum_map_mul_left]
  refine List.sum_le_sum fun k hk => ?_
  have hk' := (List.mem_filter.1 hk).1
  have hok := sr2lnkt_yOf_ok (Z := Y) (t := t) hZ (sr2lnkprFp0 Γ)
  obtain ⟨hl, hin, hout⟩ := sr2lnkpr_mem_pairs t _ hk'
  have hwt := sr2lnkes_wt_nonneg S L N es p (sr2lnkesQB Y t k) (sr2lnkbrPc Γ t)
    (numR / Γ.PV t + 1) (sr2lnkprMass Γ t inst π k.2.1)
  obtain ⟨b, l, κ⟩ := k
  cases b
  · obtain ⟨hκ, hfam, hne⟩ := hin rfl
    have h := sr2lnkzc_in_cm_le Y t L hrad hdvdI hu hθ (k := (false, l, κ)) rfl hwt hfam.symm
      (fun h => hne (sr2lnkzt_tagIx_inj Y t hκ hl h.symm)) MI hMI
    simpa using h
  · obtain ⟨⟨a, hκa⟩, hfam⟩ := hout rfl
    have hfm : Y.famIx t (sr2lnkprX2 Y t (true, l, κ)) = κ := by
      simp only [sr2lnkprX2, ↓reduceIte]
      subst hκa
      exact hok.fam_mk a 0 hnI
    have h := sr2lnkzc_out_cm_le Y t L hrad hdvdO hu hθ (k := (true, l, κ)) rfl hwt
      (by rw [hfm]; exact fun h => hfam (h.symm.trans rfl)) MO hMO
    simpa using h

end Z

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
# W16(d) nested kind: the pair sum by donors (`ModSr2LayNestedKindZbWt`)

Prefix `sr2lnkzu`.

* **`sr2lnkzu_pairs_le`**: the pair sum of `sr2lnkzs_Z_le`,
  `Σ_{k of population p} W k Π_β θ_g^{o_β(k)} M_{k.1, g}`, is at most
  `[pIn = p] (Π_β MI) RI Σ_λ WI λ + [pOut = p] (Π_β MO) RO Σ_λ WO λ`, given per-donor weight
  bounds `W (b, λ, κ) ≤ W_b λ` and per-donor row bounds
  `Σ_{receivers of λ} Π_β θ^{o_β} ≤ R_b`.
-/

set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lnkzu_sum_flatMap {α β : Type*} (g : α → List β) (f : β → ℚ) :
    ∀ l : List α, ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, sr2lnkzu_sum_flatMap g f l]
    simp

theorem sr2lnkzu_prod_mul {α : Type*} (l : List α) (f g : α → ℚ) :
    (l.map fun a => f a * g a).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons, ih]; ring

theorem sr2lnkzu_inner (L0 : List ℕ) (F G : ℕ → ℚ) {c R : ℚ} (hc : 0 ≤ c)
    (hF : ∀ x ∈ L0, F x ≤ c * G x) (hG : (L0.map G).sum ≤ R) : (L0.map F).sum ≤ c * R :=
  (List.sum_le_sum fun x hx => hF x hx).trans (by
    rw [List.sum_map_mul_left]; exact mul_le_mul_of_nonneg_left hG hc)

theorem sr2lnkzu_outer (L0 : List ℕ) (F : ℕ → ℚ) (W : ℕ → ℚ) {c : ℚ}
    (hF : ∀ x ∈ L0, F x ≤ W x * c) : (L0.map F).sum ≤ c * (L0.map W).sum :=
  (List.sum_le_sum fun x hx => hF x hx).trans (by rw [List.sum_map_mul_right, mul_comm])

section Pairs

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) (t : ℕ)

/-- **The pair sum by donors.** -/
theorem sr2lnkzu_pairs_le (pIn pOut p : ℕ) (W : Bool × ℕ × ℕ → ℚ) (WI WO : ℕ → ℚ)
    (θ : ℕ → ℚ) (hθ0 : ∀ g, 0 ≤ θ g) (MI MO : ℕ → ℚ) (hMI : ∀ g, 0 ≤ MI g)
    (hMO : ∀ g, 0 ≤ MO g) (RI RO : ℚ)
    (hWI : ∀ l l', W (false, l, l') ≤ WI l)
    (hWO : ∀ l, ∀ κ ∈ (((sr2lnktTags Γ t).map (sr2lnktYOf Y t (sr2lnkprFp0 Γ)).fam).dedup.filter
        fun κ => κ != (sr2lnktYOf Y t (sr2lnkprFp0 Γ)).fam l), W (true, l, κ) ≤ WO l)
    (hWI0 : ∀ l, 0 ≤ WI l) (hWO0 : ∀ l, 0 ≤ WO l)
    (hRI : ∀ l, (((sr2lnktTags Γ t).filter fun l' =>
        (sr2lnktYOf Y t (sr2lnkprFp0 Γ)).fam l' == (sr2lnktYOf Y t (sr2lnkprFp0 Γ)).fam l &&
          l' != l).map fun l' =>
        ((sr2lnkecBlocks Γ t).map fun β => θ β.2.1 ^ sr2lnkprO Y t (false, l, l') β).prod).sum ≤ RI)
    (hRO : ∀ l, (((((sr2lnktTags Γ t).map (sr2lnktYOf Y t (sr2lnkprFp0 Γ)).fam).dedup.filter
        fun κ => κ != (sr2lnktYOf Y t (sr2lnkprFp0 Γ)).fam l)).map fun κ =>
        ((sr2lnkecBlocks Γ t).map fun β => θ β.2.1 ^ sr2lnkprO Y t (true, l, κ) β).prod).sum ≤ RO) :
    (((sr2lnktPairs Γ t (sr2lnktYOf Y t (sr2lnkprFp0 Γ))).filter fun k =>
        decide (sr2lnkprPop pIn pOut k = p)).map fun k =>
        W k * ((sr2lnkecBlocks Γ t).map fun β =>
          θ β.2.1 ^ sr2lnkprO Y t k β * (if k.1 then MO β.2.1 else MI β.2.1)).prod).sum ≤
      (if pIn = p then ((sr2lnkecBlocks Γ t).map fun β => MI β.2.1).prod * RI *
          ((sr2lnktTags Γ t).map WI).sum else 0) +
        (if pOut = p then ((sr2lnkecBlocks Γ t).map fun β => MO β.2.1).prod * RO *
          ((sr2lnktTags Γ t).map WO).sum else 0) := by
  have hP0 : ∀ k, 0 ≤ ((sr2lnkecBlocks Γ t).map fun β => θ β.2.1 ^ sr2lnkprO Y t k β).prod :=
    fun k => List.prod_nonneg fun x hx => by
      obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx; exact pow_nonneg (hθ0 _) _
  have hMI0 : 0 ≤ ((sr2lnkecBlocks Γ t).map fun β => MI β.2.1).prod :=
    List.prod_nonneg fun x hx => by obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx; exact hMI _
  have hMO0 : 0 ≤ ((sr2lnkecBlocks Γ t).map fun β => MO β.2.1).prod :=
    List.prod_nonneg fun x hx => by obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx; exact hMO _
  unfold sr2lnktPairs
  rw [List.filter_append, List.map_append, List.sum_append]
  refine add_le_add ?_ ?_
  · by_cases hp : pIn = p
    · rw [if_pos hp, List.filter_eq_self.2 fun k hk => by
        obtain ⟨l, -, hk⟩ := List.mem_flatMap.1 hk
        obtain ⟨l', -, rfl⟩ := List.mem_map.1 hk
        simp [sr2lnkprPop, hp]]
      rw [sr2lnkzu_sum_flatMap]
      refine (sr2lnkzu_outer (c := ((sr2lnkecBlocks Γ t).map fun β => MI β.2.1).prod * RI) _ _ WI
        fun l _ => ?_).trans (le_of_eq (by ring))
      rw [List.map_map]
      refine (sr2lnkzu_inner _ _ _ (mul_nonneg (hWI0 l) hMI0) (fun l' _ => ?_) (hRI l)).trans
        (le_of_eq (by ring))
      simp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte]
      rw [sr2lnkzu_prod_mul]
      have := hWI l l'
      have := hP0 (false, l, l')
      calc W (false, l, l') * (((sr2lnkecBlocks Γ t).map fun β =>
              θ β.2.1 ^ sr2lnkprO Y t (false, l, l') β).prod *
            ((sr2lnkecBlocks Γ t).map fun β => MI β.2.1).prod)
          ≤ WI l * (((sr2lnkecBlocks Γ t).map fun β =>
              θ β.2.1 ^ sr2lnkprO Y t (false, l, l') β).prod *
            ((sr2lnkecBlocks Γ t).map fun β => MI β.2.1).prod) :=
            mul_le_mul_of_nonneg_right (hWI l l') (mul_nonneg (hP0 _) hMI0)
        _ = _ := by ring
    · rw [if_neg hp, List.filter_eq_nil_iff.2 fun k hk => by
        obtain ⟨l, -, hk⟩ := List.mem_flatMap.1 hk
        obtain ⟨l', -, rfl⟩ := List.mem_map.1 hk
        simp [sr2lnkprPop, hp]]
      simp
  · by_cases hp : pOut = p
    · rw [if_pos hp, List.filter_eq_self.2 fun k hk => by
        obtain ⟨l, -, hk⟩ := List.mem_flatMap.1 hk
        obtain ⟨l', -, rfl⟩ := List.mem_map.1 hk
        simp [sr2lnkprPop, hp]]
      rw [sr2lnkzu_sum_flatMap]
      refine (sr2lnkzu_outer (c := ((sr2lnkecBlocks Γ t).map fun β => MO β.2.1).prod * RO) _ _ WO
        fun l _ => ?_).trans (le_of_eq (by ring))
      rw [List.map_map]
      refine (sr2lnkzu_inner _ _ _ (mul_nonneg (hWO0 l) hMO0) (fun κ hκ => ?_) (hRO l)).trans
        (le_of_eq (by ring))
      simp only [Function.comp_apply, ↓reduceIte]
      rw [sr2lnkzu_prod_mul]
      calc W (true, l, κ) * (((sr2lnkecBlocks Γ t).map fun β =>
              θ β.2.1 ^ sr2lnkprO Y t (true, l, κ) β).prod *
            ((sr2lnkecBlocks Γ t).map fun β => MO β.2.1).prod)
          ≤ WO l * (((sr2lnkecBlocks Γ t).map fun β =>
              θ β.2.1 ^ sr2lnkprO Y t (true, l, κ) β).prod *
            ((sr2lnkecBlocks Γ t).map fun β => MO β.2.1).prod) :=
            mul_le_mul_of_nonneg_right (hWO l κ hκ) (mul_nonneg (hP0 _) hMO0)
        _ = _ := by ring
    · rw [if_neg hp, List.filter_eq_nil_iff.2 fun k hk => by
        obtain ⟨l, -, hk⟩ := List.mem_flatMap.1 hk
        obtain ⟨l', -, rfl⟩ := List.mem_map.1 hk
        simp [sr2lnkprPop, hp]]
      simp

end Pairs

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
# W16(d) nested kind: counts of the donor sums (`ModSr2LayNestedKindZbCnt`)

Prefix `sr2lnkzv`.

* `sr2lnkzv_tags_len`: the number of tag words is at most `Π_g (2^{tg_g} 2^{ch_g})^{ks_g t}`.
* `sr2lnkzv_mass_sum`: the donor masses of distinct tags sum to at most the total list mass
  `Σ_D |L D|`.
* `sr2lnkzv_wsum`: `Σ_λ (a + b·mass λ) ≤ a·#tags + b·Σ_D |L D|`.
-/

set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Finset

section Cnt

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) (t : ℕ)

include Y in
/-- **The number of tag words.** -/
theorem sr2lnkzv_tags_len :
    ((sr2lnktTags Γ t).length : ℚ) ≤
      ∏ g ∈ range (sr2lnklG ent), ((2 : ℚ) ^ Γ.tg g * 2 ^ Γ.ch g) ^ (Γ.ks g * t) := by
  classical
  have hnd : (sr2lnktTags Γ t).Nodup := List.nodup_range.filter _
  have hlen : (sr2lnktTags Γ t).length ≤ Y.nTag t := by
    rw [← List.toFinset_card_of_nodup hnd]
    calc (sr2lnktTags Γ t).toFinset.card
        ≤ (range (Y.nTag t)).card := by
          refine card_le_card_of_injOn (Y.tagIx t) (fun x _ => ?_) fun x hx y hy hxy => ?_
          · exact mem_coe.2 (mem_range.2 (sr2lnkl_enc_lt (sr2lnklR_pos _ _) _))
          · have hx' := (List.mem_filter.1 (List.mem_toFinset.1 (mem_coe.1 hx))).2
            have hy' := (List.mem_filter.1 (List.mem_toFinset.1 (mem_coe.1 hy))).2
            simp only [beq_iff_eq] at hx' hy'
            exact sr2lnkzt_tagIx_inj Y t hx' hy' hxy
      _ = Y.nTag t := card_range _
  have hT : ((Y.nTag t : ℕ) : ℚ) = ∏ s ∈ range t, ∏ g ∈ range (sr2lnklG ent),
      ∏ c ∈ range Γ.Kc, ∏ q ∈ range 2, ∑ d ∈ range (Y.rT g c q),
        (if q = 1 ∧ c < Γ.ks g then (fun _ _ => (1 : ℚ)) (s, g, c) d else 1) := by
    have h := sr2lnkzr_sum_fld (t := t) (G := sr2lnklG ent) (Kc := Γ.Kc) (nk := 2) (r := Y.rT)
      (sr2lnklR_pos _ _) (fun _ _ _ _ _ => (1 : ℚ))
    simp only [prod_const_one, sum_const, card_range, nsmul_eq_mul, mul_one] at h
    simp only [ite_self, sum_const, card_range, nsmul_eq_mul, mul_one]
    unfold Sr2lnkdSplit.nTag
    rw [h]
  calc ((sr2lnktTags Γ t).length : ℚ) ≤ (Y.nTag t : ℚ) := by exact_mod_cast hlen
    _ = _ := hT
    _ ≤ _ := sr2lnkzk_fld_le Γ.ks_le (fun g q => if q = 0 then Γ.tg g else Γ.ch g) _
          (fun _ _ => zero_le_one) (fun g => (2 : ℚ) ^ Γ.ch g) fun s _ g _ c _ => by
          simp
    _ = _ := prod_congr rfl fun g _ => by simp

/-- **The donor masses of the tags.** -/
theorem sr2lnkzv_mass_sum {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) :
    ((sr2lnktTags Γ t).map fun l => (sr2lnkprMass Γ t inst π l : ℚ)).sum ≤
      ∑ D : Fin numR × Fin numJ, ((inst.L D.1 D.2).card : ℚ) := by
  classical
  have hnd : (sr2lnktTags Γ t).Nodup := List.nodup_range.filter _
  rw [← List.sum_toFinset _ hnd]
  unfold sr2lnkprMass
  push_cast
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun D _ => ?_
  rw [sum_ite_eq]
  split_ifs
  · exact le_rfl
  · exact Nat.cast_nonneg _

include Y in
/-- **A donor weight sum.** -/
theorem sr2lnkzv_wsum {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((sr2lnktTags Γ t).map fun l => a + b * (sr2lnkprMass Γ t inst π l : ℚ)).sum ≤
      a * ∏ g ∈ range (sr2lnklG ent), ((2 : ℚ) ^ Γ.tg g * 2 ^ Γ.ch g) ^ (Γ.ks g * t) +
        b * ∑ D : Fin numR × Fin numJ, ((inst.L D.1 D.2).card : ℚ) := by
  rw [List.sum_map_add, List.sum_map_mul_left]
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul]
  rw [mul_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left (sr2lnkzv_tags_len Y t) ha)
    (mul_le_mul_of_nonneg_left (sr2lnkzv_mass_sum t inst π) hb)

/-- No individual bits: one individual per family. -/
theorem sr2lnkzv_NI_one (h0 : ∀ g, Y.hi g = 0 ∧ Y.yi g = 0) : sr2lnktNI Y t = 1 := by
  unfold sr2lnktNI sr2lnklBs
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  unfold sr2lnktRI sr2lnklR sr2lnktWI
  split_ifs <;> simp [(h0 _).1, (h0 _).2]

/-- **One individual per family: no inside pairs.** If `NI = 1`, the inside receiver list of every
donor is empty (the case `np = 1`, where `h = 0`). -/
theorem sr2lnkzv_in_nil (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) (h1 : sr2lnktNI Y t = 1)
    (l : ℕ) (hl : l ∈ sr2lnktTags Γ t) :
    ((sr2lnktTags Γ t).filter fun l' =>
      (sr2lnktYOf Y t (sr2lnkprFp0 Γ)).fam l' == (sr2lnktYOf Y t (sr2lnkprFp0 Γ)).fam l &&
        l' != l) = [] := by
  have hok := sr2lnkt_yOf_ok (Z := Y) (t := t) hZ (sr2lnkprFp0 Γ)
  refine List.filter_eq_nil_iff.2 fun l' hl' => ?_
  have htag : ∀ x ∈ sr2lnktTags Γ t, Γ.tag t x = x := fun x hx => by
    simpa [sr2lnktTags] using (List.mem_filter.1 hx).2
  have hmk : ∀ x ∈ sr2lnktTags Γ t,
      sr2lnktMk Y t (Y.famIx t x) 0 = x := fun x hx => by
    have h0 := hok.mk_tag x
    have hlt := hok.ind_lt x
    simp only [sr2lnktYOf, htag x hx, h1] at h0 hlt
    rw [Nat.lt_one_iff] at hlt
    rw [hlt] at h0; exact h0
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_and, not_not]
  intro hf
  change Y.famIx t l' = Y.famIx t l at hf
  rw [← hmk l' hl', ← hmk l hl, hf]

end Cnt

section QBo

variable {L : Sr2LaySpec} {n nc : ℕ} (hcap : Sr2lnksCaps L n nc) (η : ℚ) (N : ℕ) (es : List ℕ)
  (T : Sr2lnkziTab L nc) (t : ℕ)

local notation "Γz" => sr2lnksGeo L n nc hcap η N es (sr2lnkziOm T)
local notation "Yz" => sr2lnkdSplitOf L n nc hcap η N es (sr2lnkziOm T)

/-- **The outside `|Q|` bound is a constant**: `Σ_blocks (fT + bW + oT + oi)`. -/
theorem sr2lnkzv_QB_out (hZ : ∀ g, (Yz).hi g ≤ (Γz).tg g ∧ (Yz).yi g ≤ (Γz).ch g) (l a : ℕ) :
    sr2lnkesQB (Yz) t (true, l, (Yz).famIx t ((Γz).tag t a)) =
      ∑ j ∈ range (sr2lnklG (sr2lnksEnt L n nc η N es)), ∑ _s ∈ range t,
        ∑ c ∈ range ((Γz).ks j), ((Γz).fT j + (Yz).bW j + ((Γz).oT j + (Yz).oi j)) := by
  unfold sr2lnkesQB
  simp only [↓reduceIte]
  refine sum_congr rfl fun j hj => sum_congr rfl fun s hs => sum_congr rfl fun c hc => ?_
  congr 1
  have hinj : Function.Injective fun i : Fin ((Γz).oT j + (Γz).oS j) =>
      (Γz).nktPos s j c 1 i.val := fun i i' h => Fin.ext (sr2lnkbr_pos_inj _ s j c 1 h)
  change (sr2lnkbrPart (Γz) s j c 1 ((sr2lnktYOf (Yz) t (sr2lnkprFp0 (Γz))).env
    ((Yz).famIx t ((Γz).tag t a)))).card = _
  rw [sr2lnkte_env_eq (Yz) t (sr2lnkprFp0 (Γz)) hZ (sr2lnkzi_two0 hcap η N es T t hZ) a,
    sr2lnkte_part1 _ _ _ (mem_range.1 hs) (mem_range.1 hj) (mem_range.1 hc),
    card_image_of_injective _ hinj, sr2lnkbr_tf_card]
  have : (Yz).oi j ≤ (Γz).oS j := by
    show (sr2lnksPos L nc j).oi ≤ (sr2lnksPos L nc j).oi + (sr2lnksPos L nc j).of
    omega
  omega

end QBo

/-! ## Dense blocks have no chunks -/

/-- **A dense nested block has no chunks** (ledger guard `Sr2HighOK.dense_chunks`, or no gate). -/
theorem sr2lnkzv_dense_chunks {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (n nc : ℕ) {g : ℕ}
    (hd : sr2lnklmDense (sr2lnkTy L n) g = true) :
    (sr2lnksPos L nc g).yi = 0 ∧ (sr2lnksPos L nc g).yf = 0 := by
  by_cases hg : g < L.nb
  swap
  · unfold sr2lnksPos; rw [dif_neg hg]; exact ⟨rfl, rfl⟩
  obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL ⟨g, hg⟩
  obtain ⟨-, -, -, H⟩ := sr2ln_blk_ok hr (hL.blk ⟨g, hg⟩)
  have hpos : sr2lnksPos L nc g = sr2lnkPosRow L nc (L.blk ⟨g, hg⟩).s (L.blk ⟨g, hg⟩).w row := by
    unfold sr2lnksPos sr2lnkPosOf; rw [dif_pos hg]; simp only [hr]
  suffices h : row.chunks.2.2.1 = 0 ∧ row.chunks.2.2.2 = 0 by
    rw [hpos]; unfold sr2lnkPosRow sr2lnkP
    simp [h.1, h.2]
  unfold sr2lnklmDense sr2lnkTy sr2lnkTyOf at hd
  rw [dif_pos hg] at hd
  simp only [hr, sr2lnFactor] at hd
  cases hD : (sr2lnProd (L.blk ⟨g, hg⟩).s row).isDense
  · cases hG : (sr2lnProd (L.blk ⟨g, hg⟩).s row).gate with
    | some gt => simp [hD, hG] at hd
    | none => exact H.dense_chunks (Or.inr hG)
  · exact H.dense_chunks (Or.inl hD)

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
# W16(d) nested kind: per-type facts for the normalizer bound (`ModSr2LayNestedKindZbTy`)

Prefix `sr2lnkza`.

* `sr2lnkza_pos`: the content positions of a nested type are `b · rate` (all ten counts), with
  the order facts `y_i ≤ h`, `h + y_f ≤ k`, and `o = 0 ⇒ y = 0` (inner and outer chunks).
* `sr2lnkza_alt`: an alternative of a moment `(p, α)` is a grid slope `u ∈ [0, 1]` of the inside
  population (`np = 2`, `p = 0`, gain `S_in(u) − h`) or of the outside one (`p = np − 1`, gain
  `S_out(u) − k`), with the χ preconditions at `u ≠ 0`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Ty

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
include hk hL

/-- **Positions of a nested type are `b · rate`.** -/
theorem sr2lnkza_pos (nc : ℕ) (j : Fin L.nb) {pc : ℚ} {row : Sr2HighAnchor} {grouped : Bool}
    (hr : (L.blk j).lrec = .nested pc row grouped) :
      Sr2HighOK sr2LSlack sr2LBillCap pc (L.blk j).s grouped row ∧ (L.blk j).w = row.w ∧
      ((sr2lnksPos L nc j).m : ℚ) = sr2lnkBp L nc * row.m ∧
      ((sr2lnksPos L nc j).b : ℚ) = sr2lnkBp L nc * (row.S - row.chunks.1) ∧
      ((sr2lnksPos L nc j).f : ℚ) = sr2lnkBp L nc * row.f ∧
      ((sr2lnksPos L nc j).no : ℚ) = sr2lnkBp L nc * ((L.blk j).s.R - row.m) ∧
      ((sr2lnksPos L nc j).oi : ℚ) = sr2lnkBp L nc * row.chunks.1 ∧
      ((sr2lnksPos L nc j).of : ℚ) = sr2lnkBp L nc * row.chunks.2.1 ∧
      ((sr2lnksPos L nc j).yi : ℚ) = sr2lnkBp L nc * row.chunks.2.2.1 ∧
      ((sr2lnksPos L nc j).yf : ℚ) = sr2lnkBp L nc * row.chunks.2.2.2 ∧
      ((sr2lnksPos L nc j).k : ℚ) = sr2lnkBp L nc * row.k ∧
      ((sr2lnksPos L nc j).h : ℚ) = sr2lnkBp L nc * row.h ∧
      0 ≤ row.m ∧ 0 ≤ row.f ∧ 0 ≤ row.chunks.1 ∧ 0 ≤ row.chunks.2.1 ∧
      0 ≤ row.chunks.2.2.1 ∧ 0 ≤ row.chunks.2.2.2 ∧ 0 ≤ row.h ∧ row.chunks.1 ≤ row.S ∧
      0 ≤ (L.blk j).s.R - row.m ∧
      row.chunks.2.2.1 ≤ row.h ∧ row.h + row.chunks.2.2.2 ≤ row.k ∧
      (row.chunks.1 = 0 → row.chunks.2.2.1 = 0) ∧ (row.chunks.2.1 = 0 → row.chunks.2.2.2 = 0) ∧
      (sr2lnksPos L nc j).yi ≤ (sr2lnksPos L nc j).h ∧
      (sr2lnksPos L nc j).h + (sr2lnksPos L nc j).yf ≤ (sr2lnksPos L nc j).k ∧
      row.k + (row.S - row.chunks.1) + row.f + (row.chunks.1 + row.chunks.2.1) + sr2LSlack ≤
        (L.blk j).s.B - (L.blk j).w := by
  have hb := hL.blk j
  obtain ⟨_, hw, _, H⟩ := sr2ln_blk_ok hr hb
  obtain ⟨hm, hf, hoi, hof, hyi, hyf, hh, hhk, hoiS, hno, _, _, hk0, hroom⟩ :=
    sr2lnk_rates_ok hr hb
  have hP : sr2lnksPos L nc j = sr2lnkPosOf L nc j := by simp [sr2lnksPos, j.isLt]
  have hPr : sr2lnkPosOf L nc j = sr2lnkPosRow L nc (L.blk j).s (L.blk j).w row := by
    simp only [sr2lnkPosOf, hr]
  have mem : ∀ q ∈ [row.k, row.m, row.f, row.h, row.S, row.chunks.1, row.chunks.2.1,
      row.chunks.2.2.1, row.chunks.2.2.2, (L.blk j).s.R - row.m], q ∈ sr2lnkRatesOf (L.blk j) := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    simp only [sr2lnkRatesOf, hr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases hq with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  have c := fun q hq hq0 => sr2lnkP_cast L nc j (q := q) (mem q hq) hq0
  have hS0 : 0 ≤ row.S := hoi.trans hoiS
  have hyh : row.chunks.2.2.1 ≤ row.h := by
    rcases H.innerChunk with ⟨-, h1⟩ | ⟨-, -, -, h1⟩ <;> linarith
  have hhyk : row.h + row.chunks.2.2.2 ≤ row.k := by
    rcases H.outerChunk with ⟨-, h1⟩ | ⟨-, -, h1⟩ <;> linarith [H.env_kh, sr2LSlack_pos]
  have cm := c row.m (by simp) hm
  have cf := c row.f (by simp) hf
  have ch := c row.h (by simp) hh
  have cS := c row.S (by simp) hS0
  have coi := c row.chunks.1 (by simp) hoi
  have cof := c row.chunks.2.1 (by simp) hof
  have cyi := c row.chunks.2.2.1 (by simp) hyi
  have cyf := c row.chunks.2.2.2 (by simp) hyf
  have ck := c row.k (by simp) hk0
  have cno := c ((L.blk j).s.R - row.m) (by simp) hno
  have hbp : (0 : ℚ) ≤ sr2lnkBp L nc := Nat.cast_nonneg _
  have hoiS' : sr2lnkP L nc row.chunks.1 ≤ sr2lnkP L nc row.S := sr2lnkP_mono L nc hoiS
  simp only [hP, hPr, sr2lnkPosRow]
  refine ⟨H, hw, cm, ?_, cf, cno, coi, cof, cyi, cyf, ck, ch, hm, hf, hoi, hof,
    hyi, hyf, hh, hoiS, hno, hyh, hhyk, ?_, ?_, sr2lnkP_mono L nc hyh, ?_, ?_⟩
  · rw [Nat.cast_sub hoiS', cS, coi]; ring
  · intro h0; rcases H.innerChunk with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact h1
    · linarith
  · intro h0; rcases H.outerChunk with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact h1
    · linarith
  · have : ((sr2lnkP L nc row.h + sr2lnkP L nc row.chunks.2.2.2 : ℕ) : ℚ) ≤
        (sr2lnkP L nc row.k : ℕ) := by
      push_cast; rw [ch, cyf, ck]; nlinarith
    exact_mod_cast this
  · rw [hw]; linarith

/-- **The alternatives of a moment.** -/
theorem sr2lnkza_alt {p α : ℕ} (hp : p < L.np) (hα : α < L.na p) (j : Fin L.nb) :
    ∃ pc row grouped, (L.blk j).lrec = .nested pc row grouped ∧
      0 ≤ (L.alt j p α).u ∧ (L.alt j p α).u ≤ 1 ∧
      ((L.np = 2 ∧ p = 0 ∧ grouped = true ∧
          (L.alt j p α).gain = (row.insideScore (L.blk j).s).eval (L.alt j p α).u - row.h ∧
          ((L.alt j p α).u ≠ 0 → Sr2ScoreOK (row.insideScore (L.blk j).s) (L.alt j p α).u)) ∨
        (p = L.np - 1 ∧ ¬ (L.np = 2 ∧ p = 0) ∧
          (L.alt j p α).gain = (row.outsideScore (L.blk j).s).eval (L.alt j p α).u - row.k ∧
          ((L.alt j p α).u ≠ 0 → Sr2ScoreOK (row.outsideScore (L.blk j).s) (L.alt j p α).u))) := by
  obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
  have hb := hL.blk j
  have hlen := sr2ln_pops_length hr hb
  have hnp := hL.np j
  have hsel := hL.na j p hp α hα
  have hmem : L.alt j p α ∈ (L.pop j p).alts := by
    unfold Sr2LaySpec.alt
    rw [List.getD_eq_getElem _ _ hsel]; exact List.getElem_mem _
  unfold Sr2LaySpec.pop at hmem
  rw [sr2ln_pops_nested hr] at hlen hnp hmem
  refine ⟨pc, row, grouped, hr, ?_⟩
  cases grouped with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hlen
    have h1 : L.np = 1 := by rw [← hnp, hlen]
    have hp0 : p = 0 := by omega
    subst hp0
    simp only [sr2lnPops, List.getD_cons_zero] at hmem
    obtain ⟨hg, hu0, hu1, hok⟩ := sr2ln_outAlt hr hb hmem
    exact ⟨hu0, hu1, Or.inr ⟨by omega, by omega, hg, hok⟩⟩
  | true =>
    obtain ⟨br, hbr, -⟩ := (sr2ln_blk_ok hr hb).2.2.2.inside rfl
    simp only [↓reduceIte] at hlen
    have h2 : L.np = 2 := by rw [← hnp, hlen]
    simp only [sr2lnPops, hbr] at hmem
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · simp only [List.getD_cons_zero] at hmem
      obtain ⟨hg, hu0, hu1, hok⟩ := sr2ln_inAlt hr hb hbr hmem
      exact ⟨hu0, hu1, Or.inl ⟨h2, rfl, rfl, hg, hok⟩⟩
    · simp only [List.getD_cons_succ, List.getD_cons_zero] at hmem
      obtain ⟨hg, hu0, hu1, hok⟩ := sr2ln_outAlt hr hb hmem
      exact ⟨hu0, hu1, Or.inr ⟨by omega, by omega, hg, hok⟩⟩

/-- `np ∈ {1, 2}`, and `np = 1` makes every block individual (`h = S = 0`). -/
theorem sr2lnkza_np : (L.np = 1 ∧ ∀ j, ∃ pc row, (L.blk j).lrec = .nested pc row false) ∨
    (L.np = 2 ∧ ∀ j, ∃ pc row, (L.blk j).lrec = .nested pc row true) := by
  have j0 : Fin L.nb := ⟨0, hL.nb_pos⟩
  have key : ∀ j, ∃ pc row grouped, (L.blk j).lrec = .nested pc row grouped ∧
      L.np = if grouped then 2 else 1 := fun j => by
    obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
    exact ⟨pc, row, grouped, hr, (hL.np j).symm.trans (sr2ln_pops_length hr (hL.blk j))⟩
  obtain ⟨_, _, g0, -, h0⟩ := key j0
  cases g0 with
  | false =>
    refine Or.inl ⟨by simpa using h0, fun j => ?_⟩
    obtain ⟨pc, row, g, hr, hg⟩ := key j
    cases g
    · exact ⟨pc, row, hr⟩
    · simp at h0 hg; omega
  | true =>
    refine Or.inr ⟨by simpa using h0, fun j => ?_⟩
    obtain ⟨pc, row, g, hr, hg⟩ := key j
    cases g
    · simp at h0 hg; omega
    · exact ⟨pc, row, hr⟩

end Ty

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
# W16(d) nested kind: block products against the grouping (`ModSr2LayNestedKindZbRate`)

Prefix `sr2lnkzq`.

A per-type block factor `2^{b P_j} κ_j 2^{−b Q_j}` (positive rate `P_j ≥ 0`, negative rate
`Q_j ≥ 0`, per-block constant `κ_j ≥ 1`) raised to the block count `n_j` is bounded with the
two grouping facts of `sr2lnk_group`: the positive part by the cost bound
`b Σ n_j P_j ≤ Lr Σ λ_j P_j + E`, the negative part by the coverage `λ_j Lr ≤ n_j b`
(**`sr2lnkzq_prod_le`**):
`Π_j (2^{b P_j} κ_j 2^{−b Q_j})^{n_j} ≤ 2^{Lr Σ_j λ_j (P_j − Q_j) + E} Π_j κ_j^{M}` for `n_j ≤ M`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lnkzq_rpow_prod {H : ℕ} (a : Fin H → ℝ) :
    ∏ j, (2 : ℝ) ^ a j = (2 : ℝ) ^ (∑ j, a j) :=
  (Real.rpow_sum_of_pos (by norm_num) a univ).symm

/-- **A block product against the grouping.** -/
theorem sr2lnkzq_prod_le {H : ℕ} (n : Fin H → ℕ) {b Lr E : ℝ} (lam P Q κ : Fin H → ℝ)
    (hQ : ∀ j, 0 ≤ Q j) (hκ : ∀ j, 1 ≤ κ j)
    (hcov : ∀ j, lam j * Lr ≤ n j * b)
    (hup : b * ∑ j, (n j : ℝ) * P j ≤ Lr * ∑ j, lam j * P j + E) {M : ℕ}
    (hM : ∀ j, n j ≤ M) :
    ∏ j, ((2 : ℝ) ^ (b * P j) * κ j * (2 : ℝ) ^ (-(b * Q j))) ^ n j ≤
      (2 : ℝ) ^ (Lr * ∑ j, lam j * (P j - Q j) + E) * ∏ j, κ j ^ M := by
  have hκ0 : ∀ j, 0 ≤ κ j := fun j => zero_le_one.trans (hκ j)
  have e : ∀ j, ((2 : ℝ) ^ (b * P j) * κ j * (2 : ℝ) ^ (-(b * Q j))) ^ n j =
      (2 : ℝ) ^ ((n j : ℝ) * (b * P j) - (n j : ℝ) * (b * Q j)) * κ j ^ n j := by
    intro j
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (b * P j)),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-(b * Q j))), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), Real.rpow_sub (by norm_num)]
    rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
    ring_nf
  simp only [e, prod_mul_distrib, sr2lnkzq_rpow_prod]
  refine mul_le_mul ?_ (prod_le_prod (fun j _ => pow_nonneg (hκ0 j) _)
    fun j _ => pow_le_pow_right₀ (hκ j) (hM j)) (prod_nonneg fun j _ => pow_nonneg (hκ0 j) _)
    (by positivity)
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hneg : Lr * ∑ j, lam j * Q j ≤ ∑ j, (n j : ℝ) * (b * Q j) := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_right (hcov j) (hQ j)
    nlinarith
  have hpos : ∑ j, (n j : ℝ) * (b * P j) = b * ∑ j, (n j : ℝ) * P j := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [sum_sub_distrib, hpos]
  have hsplit : Lr * ∑ j, lam j * (P j - Q j) = Lr * ∑ j, lam j * P j - Lr * ∑ j, lam j * Q j := by
    rw [← mul_sub, ← sum_sub_distrib]; congr 1; exact sum_congr rfl fun j _ => by ring
  rw [hsplit]
  linarith

/-- **The row factor of a chunk.** With `M ≤ c 2^{−Bχ}` (`c ≥ 1`, `χ ≥ 0`) and a chunk of
`B y` bits, `1 + max(1, 2^{B y} M) Lg ≤ (1 + Lg) c 2^{B y} 2^{−B min(y, χ)}`. -/
theorem sr2lnkzq_row_le {B y χ c M Lg : ℝ} (hB : 0 ≤ B) (hc : 1 ≤ c)
    (hM : M ≤ c * (2 : ℝ) ^ (-(B * χ))) (hLg : 0 ≤ Lg) :
    1 + max 1 ((2 : ℝ) ^ (B * y) * M) * Lg ≤
      (1 + Lg) * (c * (2 : ℝ) ^ (B * y) * (2 : ℝ) ^ (-(B * min y χ))) := by
  set X := c * (2 : ℝ) ^ (B * y) * (2 : ℝ) ^ (-(B * min y χ))
  have hX : max 1 ((2 : ℝ) ^ (B * y) * M) ≤ X := by
    have e : X = c * (2 : ℝ) ^ (B * y - B * min y χ) := by
      simp only [X]; rw [mul_assoc, ← Real.rpow_add (by norm_num)]; ring_nf
    rw [e]
    refine max_le ?_ ?_
    · have : (1 : ℝ) ≤ (2 : ℝ) ^ (B * y - B * min y χ) :=
        Real.one_le_rpow (by norm_num) (by
          have := min_le_left y χ; nlinarith)
      nlinarith
    · calc (2 : ℝ) ^ (B * y) * M ≤ (2 : ℝ) ^ (B * y) * (c * (2 : ℝ) ^ (-(B * χ))) :=
          mul_le_mul_of_nonneg_left hM (by positivity)
        _ = c * (2 : ℝ) ^ (B * y - B * χ) := by
          rw [mul_left_comm, ← Real.rpow_add (by norm_num)]; ring_nf
        _ ≤ c * (2 : ℝ) ^ (B * y - B * min y χ) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
            (by linarith)
          have := min_le_right y χ; nlinarith
  have h1 : 1 ≤ X := le_trans (le_max_left _ _) hX
  calc 1 + max 1 ((2 : ℝ) ^ (B * y) * M) * Lg ≤ X + X * Lg :=
        add_le_add h1 (mul_le_mul_of_nonneg_right hX hLg)
    _ = (1 + Lg) * X := by ring

/-- **A rational base for the crossing powers**: for `u ≥ 0` and `ε > 0` there is a rational
`θ ∈ [2^{−u}, (1+ε) 2^{−u}] ∩ [0, 1]`. -/
theorem sr2lnkzq_theta {u : ℚ} (hu : 0 ≤ u) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℚ, 0 ≤ θ ∧ θ ≤ 1 ∧ (2 : ℝ) ^ (-(u : ℝ)) ≤ θ ∧
      (θ : ℝ) ≤ (1 + ε) * (2 : ℝ) ^ (-(u : ℝ)) := by
  rcases hu.lt_or_eq with hu | hu
  · have h1 : (2 : ℝ) ^ (-(u : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
        have : (0 : ℝ) < u := by exact_mod_cast hu
        linarith)
    have h0 : (0 : ℝ) < (2 : ℝ) ^ (-(u : ℝ)) := by positivity
    have h2 : (2 : ℝ) ^ (-(u : ℝ)) < min 1 ((1 + ε) * (2 : ℝ) ^ (-(u : ℝ))) :=
      lt_min h1 (by nlinarith)
    obtain ⟨θ, hθ1, hθ2⟩ := exists_rat_btwn h2
    refine ⟨θ, ?_, ?_, hθ1.le, hθ2.le.trans (min_le_right _ _)⟩
    · have : (0 : ℝ) ≤ θ := h0.le.trans hθ1.le
      exact_mod_cast this
    · have : (θ : ℝ) ≤ 1 := hθ2.le.trans (min_le_left _ _)
      exact_mod_cast this
  · subst hu
    refine ⟨1, zero_le_one, le_rfl, by simp, by simp; linarith⟩

/-- **A rational mean bound**: for `v > 0` there is a rational `M ∈ [v, 2v]`. -/
theorem sr2lnkzq_M_pick {v : ℝ} (hv : 0 < v) : ∃ M : ℚ, v ≤ M ∧ (M : ℝ) ≤ 2 * v := by
  obtain ⟨M, h1, h2⟩ := exists_rat_btwn (show v < 2 * v by linarith)
  exact ⟨M, h1.le, h2.le⟩

/-- **The finite-size factor** `(1 + 1/(m+1))^m ≤ 3`. -/
theorem sr2lnkzq_eps_pow (m : ℕ) : (1 + 1 / ((m : ℝ) + 1)) ^ m ≤ 3 := by
  have h1 : 1 + 1 / ((m : ℝ) + 1) ≤ Real.exp (1 / ((m : ℝ) + 1)) := by
    have := Real.add_one_le_exp (1 / ((m : ℝ) + 1)); linarith
  calc (1 + 1 / ((m : ℝ) + 1)) ^ m ≤ Real.exp (1 / ((m : ℝ) + 1)) ^ m :=
        pow_le_pow_left₀ (by positivity) h1 m
    _ = Real.exp (m * (1 / ((m : ℝ) + 1))) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 (by
        rw [mul_one_div, div_le_one (by positivity)]; linarith)
    _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith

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
# Nested estimator: per-block mean bounds with a rational `θ` (step 5 of `sr2lnkr_zb`)

`sr2lnkzm_in` / `sr2lnkzm_out`: for a slope `u ≥ 0` (score preconditions at `u ≠ 0`) and a
rational `θ ∈ [0, 1]` with `θ ≤ (1 + 1/(m+1)) 2^{−u}`, a rational fixed-word mean bound `M` with
`M ≤ 6 (m+b(+f)+1) 2^{−B χ}` (`u = 0`: `χ = 0`, `M = 1`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

private theorem sr2lnkzm_sum_one {ι : Type*} [Fintype ι] {θ : ℚ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (k : ι → ℕ) : ∑ i, θ ^ k i ≤ (Fintype.card ι : ℚ) * 1 := by
  rw [mul_one, ← Finset.card_univ, ← nsmul_one, ← Finset.sum_const]
  exact sum_le_sum fun i _ => pow_le_one₀ h0 h1

/-- **Inside mean bound with a rational `θ`.** -/
theorem sr2lnkzm_in {mr br u : ℚ} (hu : 0 ≤ u)
    (hok : u ≠ 0 → 0 < mr ∧ 0 < br ∧ 0 < srChiZ mr br u 0) {B m b f : ℕ} (hB : 0 < B)
    (hM : (m : ℚ) = B * mr) (hb' : (b : ℚ) = B * br) {θ : ℚ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθ : (θ : ℝ) ≤ (1 + 1 / ((m : ℝ) + 1)) * (2 : ℝ) ^ (-(u : ℝ))) :
    ∃ M : ℚ, (∀ (ι₁ : Equiv.Perm (Fin (m + b))) (φ : Equiv.Perm (Fin (m + b + f))),
      ∑ ι₂, θ ^ (sr2lnTgt ι₁ φ \ sr2lnTgt ι₂ φ).card ≤ (m + b).factorial * M) ∧
      (M : ℝ) ≤ 6 * ((m + b + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((B : ℝ) * (srChi mr br u 0 : ℝ))) := by
  rcases eq_or_ne u 0 with rfl | hu0
  · refine ⟨1, fun ι₁ φ => ?_, ?_⟩
    · have := sr2lnkzm_sum_one hθ0 hθ1 (fun ι₂ : Equiv.Perm (Fin (m + b)) =>
        (sr2lnTgt ι₁ φ \ sr2lnTgt ι₂ φ).card)
      simpa [Fintype.card_perm] using this
    · simp [srChi]
      have : (1 : ℝ) ≤ ((m + b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (m + b)
      push_cast at this; linarith
  obtain ⟨hm, hb, hz⟩ := hok hu0
  have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  set v : ℝ := (1 + 1 / ((m : ℝ) + 1)) ^ m * (((m + 0 + b + 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (-((B : ℝ) * (srChi mr br u 0 : ℝ))))
  have hv : 0 < v := by positivity
  obtain ⟨M, hM1, hM2⟩ := sr2lnkzq_M_pick hv
  refine ⟨M, fun ι₁ φ => sr2lnklb_in_M hm hb hup hz hB hM hb' hθ0 (by positivity) hθ hM1 ι₁ φ, ?_⟩
  refine hM2.trans ?_
  have h3 := sr2lnkzq_eps_pow m
  have hx : (0 : ℝ) ≤ ((m + 0 + b + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((B : ℝ) * (srChi mr br u 0 : ℝ))) :=
    by positivity
  have e : ((m + 0 + b + 1 : ℕ) : ℝ) = ((m + b + 1 : ℕ) : ℝ) := by simp
  simp only [v]; rw [e] at hx ⊢
  nlinarith

/-- **Outside mean bound with a rational `θ`.** -/
theorem sr2lnkzm_out {mr fr br u : ℚ} (hu : 0 ≤ u)
    (hok : u ≠ 0 → 0 < mr ∧ 0 < fr ∧ 0 ≤ br ∧ 0 < srChiZ mr fr u br) {B m b f : ℕ}
    (hB : 0 < B) (hM : (m : ℚ) = B * mr) (hF : (f : ℚ) = B * fr) (hb' : (b : ℚ) = B * br)
    {θ : ℚ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθ : (θ : ℝ) ≤ (1 + 1 / ((m : ℝ) + 1)) * (2 : ℝ) ^ (-(u : ℝ))) :
    ∃ M : ℚ, (∀ (ι₁ : Equiv.Perm (Fin (m + b))) (φ₁ : Equiv.Perm (Fin (m + b + f))),
      ∑ φ₂, θ ^ (sr2lnTgt ι₁ φ₁ \ sr2lnEnv φ₂).card ≤ (m + b + f).factorial * M) ∧
      (M : ℝ) ≤ 6 * ((m + b + f + 1 : ℕ) : ℝ) *
        (2 : ℝ) ^ (-((B : ℝ) * (srChi mr fr u br : ℝ))) := by
  rcases eq_or_ne u 0 with rfl | hu0
  · refine ⟨1, fun ι₁ φ₁ => ?_, ?_⟩
    · have := sr2lnkzm_sum_one hθ0 hθ1 (fun φ₂ : Equiv.Perm (Fin (m + b + f)) =>
        (sr2lnTgt ι₁ φ₁ \ sr2lnEnv φ₂).card)
      simpa [Fintype.card_perm] using this
    · simp [srChi]
      have : (1 : ℝ) ≤ ((m + b + f + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
      push_cast at this; linarith
  obtain ⟨hm, hf, hb, hz⟩ := hok hu0
  have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  set v : ℝ := (1 + 1 / ((m : ℝ) + 1)) ^ m * (((m + b + f + 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (-((B : ℝ) * (srChi mr fr u br : ℝ))))
  have hv : 0 < v := by positivity
  obtain ⟨M, hM1, hM2⟩ := sr2lnkzq_M_pick hv
  refine ⟨M, fun ι₁ φ₁ =>
    sr2lnklb_out_M hm hf hb hup hz hB hM hF hb' hθ0 (by positivity) hθ hM1 ι₁ φ₁, ?_⟩
  refine hM2.trans ?_
  have h3 := sr2lnkzq_eps_pow m
  have hx : (0 : ℝ) ≤ ((m + b + f + 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (-((B : ℝ) * (srChi mr fr u br : ℝ))) := by positivity
  simp only [v]
  nlinarith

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
# W16(d) nested kind: the two-level tables of a content size (`ModSr2LayNestedKindZbTab`)

Prefix `sr2lnkzb`.

For a content multiplier `nc`, per group `g` and moment `mo = (p, α)` (`Sr2lnkzbJ L`):
* a rational `θ ∈ [2^{−u}, (1 + 1/(m + n_o + 1)) 2^{−u}] ∩ [0, 1]` (`u = max(u_g(p,α), 0)`);
* omitted means `MIo`, `MOo` with `M ≤ C_g 2^{−b χ}`, `χ ≥ 0`, and `χ ≥` the omitted χ of the
  inside (resp. outside) score of a valid moment (`sr2lnkzb_one`);
* **`sr2lnkzb_tab`**: tables `T : Sr2lnkziTab L nc` (from `sr2lnkzw_two` with these θ, the same
  for every moment) whose rows are at most `1 + max(1, 2^y M) Lg_g` (`Lg_g = y_i + y_f + |J| + 2`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The moments `(p, α)` of a layout spec (`α < K`). -/
abbrev Sr2lnkzbJ (L : Sr2LaySpec) := Fin L.np × Fin (sr2lnkesK L)

/-- The table log factor `Lg_g = y_i + y_f + |J| + 2`. -/
def sr2lnkzbLg (L : Sr2LaySpec) (nc g : ℕ) : ℕ :=
  (sr2lnksPos L nc g).yi + (sr2lnksPos L nc g).yf + L.np * sr2lnkesK L + 2

/-- The mean constant `C_g = 6 (m + b + f + n_o + o_i + o_f + 1)`. -/
def sr2lnkzbC (L : Sr2LaySpec) (nc g : ℕ) : ℕ :=
  6 * ((sr2lnksPos L nc g).m + (sr2lnksPos L nc g).b + (sr2lnksPos L nc g).f +
    (sr2lnksPos L nc g).no + (sr2lnksPos L nc g).oi + (sr2lnksPos L nc g).of + 1)

theorem sr2lnkzb_C_ge (L : Sr2LaySpec) (nc g : ℕ) : (1 : ℝ) ≤ sr2lnkzbC L nc g := by
  unfold sr2lnkzbC; push_cast; nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (sr2lnksPos L nc g).m),
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ (sr2lnksPos L nc g).b),
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ (sr2lnksPos L nc g).f),
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ (sr2lnksPos L nc g).no),
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ (sr2lnksPos L nc g).oi),
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ (sr2lnksPos L nc g).of)]

theorem sr2lnkzb_sum_one {ι : Type*} [Fintype ι] {θ : ℚ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (k : ι → ℕ) :
    ∑ i, ((θ ^ k i : ℚ) : ℝ) ≤ (Fintype.card ι : ℝ) * 1 := by
  rw [mul_one, ← Finset.card_univ, ← nsmul_one, ← Finset.sum_const]
  exact sum_le_sum fun i _ => by exact_mod_cast pow_le_one₀ h0 h1

/-- **Clipping a mean bound** at `1` (so that `χ ≥ 0`). -/
theorem sr2lnkzb_clip {M χ : ℚ} {c B s card : ℝ} (hc : 1 ≤ c) (_hB : 0 ≤ B) (_hcard : 0 ≤ card)
    (hM : (M : ℝ) ≤ c * (2 : ℝ) ^ (-(B * (χ : ℝ)))) (h1 : s ≤ card * M) (h2 : s ≤ card * 1) :
    s ≤ card * ((min M 1 : ℚ) : ℝ) ∧ (((min M 1 : ℚ)) : ℝ) ≤ c * (2 : ℝ) ^ (-(B * ((max χ 0 : ℚ) : ℝ))) ∧
      0 ≤ max χ 0 ∧ χ ≤ max χ 0 := by
  refine ⟨?_, ?_, le_max_right _ _, le_max_left _ _⟩
  · rcases min_choice M 1 with h | h <;> rw [h]
    · exact h1
    · simpa using h2
  · rcases le_total χ 0 with hχ | hχ
    · rw [max_eq_right hχ]
      have : ((min M 1 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast min_le_right M 1
      simp only [Rat.cast_zero, mul_zero, neg_zero, Real.rpow_zero, mul_one]; linarith
    · rw [max_eq_left hχ]
      exact (by exact_mod_cast min_le_left M 1 : ((min M 1 : ℚ) : ℝ) ≤ M).trans hM

theorem sr2lnkzb_logb_le (y c : ℕ) : Real.logb 2 ((2 : ℝ) ^ y * c) ≤ y + c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp only [Nat.cast_zero, mul_zero, Real.logb_zero, add_zero]; positivity
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_self_eq_one
    (by norm_num), mul_one]
  have : Real.logb 2 c < c := by
    have h2 : (c : ℝ) < (2 : ℝ) ^ c := by exact_mod_cast Nat.lt_two_pow_self
    calc Real.logb 2 c < Real.logb 2 ((2 : ℝ) ^ c) :=
          Real.logb_lt_logb (by norm_num) (by positivity) h2
      _ = c := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  linarith

section One

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
include hk hL

/-- **The data of one group and moment.** -/
theorem sr2lnkzb_one (nc : ℕ) (hnc : 0 < nc) (g : ℕ) (mo : Sr2lnkzbJ L) :
    ∃ θ MIo MOo χI χO : ℚ,
      0 ≤ θ ∧ θ ≤ 1 ∧
      (2 : ℝ) ^ (-((max (sr2lnkprU L mo.1 mo.2 g) 0 : ℚ) : ℝ)) ≤ θ ∧
      (θ : ℝ) ≤ (1 + 1 / (((sr2lnksPos L nc g).m + (sr2lnksPos L nc g).no : ℕ) + 1 : ℝ)) *
        (2 : ℝ) ^ (-((max (sr2lnkprU L mo.1 mo.2 g) 0 : ℚ) : ℝ)) ∧
      0 ≤ χI ∧ 0 ≤ χO ∧
      (MIo : ℝ) ≤ sr2lnkzbC L nc g * (2 : ℝ) ^ (-((sr2lnkBp L nc : ℝ) * (χI : ℝ))) ∧
      (MOo : ℝ) ≤ sr2lnkzbC L nc g * (2 : ℝ) ^ (-((sr2lnkBp L nc : ℝ) * (χO : ℝ))) ∧
      (∀ ι₁ : Equiv.Perm (Fin (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi)),
        ∑ ι₂ : Equiv.Perm (Fin (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi)),
          ((θ ^ ((sr2lnT0 _ _).map ι₁.toEmbedding \ (sr2lnT0 _ _).map ι₂.toEmbedding).card : ℚ) : ℝ) ≤
          (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi).factorial * MIo) ∧
      (∀ (ι₁ : Equiv.Perm (Fin (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi)))
        (φ₁ : Equiv.Perm (Fin (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi + (sr2lnksPos L nc g).of))),
        ∑ φ₂ : Equiv.Perm (Fin (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi + (sr2lnksPos L nc g).of)),
          ((θ ^ (sr2lnTgt ι₁ φ₁ \ sr2lnEnv φ₂).card : ℚ) : ℝ) ≤
          (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi + (sr2lnksPos L nc g).of).factorial * MOo) ∧
      (∀ (hg : g < L.nb) pc row grouped, (L.blk ⟨g, hg⟩).lrec = .nested pc row grouped →
        mo.2.val < L.na mo.1 → L.np = 2 → mo.1.val = 0 → row.chunks.1 ≠ 0 →
        srChi ((L.blk ⟨g, hg⟩).s.R - row.m) row.chunks.1 (sr2lnkprU L mo.1 mo.2 g) 0 ≤ χI) ∧
      (∀ (hg : g < L.nb) pc row grouped, (L.blk ⟨g, hg⟩).lrec = .nested pc row grouped →
        mo.2.val < L.na mo.1 → mo.1.val = L.np - 1 → ¬ (L.np = 2 ∧ mo.1.val = 0) →
        row.chunks.2.1 ≠ 0 →
        srChi ((L.blk ⟨g, hg⟩).s.R - row.m) row.chunks.2.1 (sr2lnkprU L mo.1 mo.2 g)
          row.chunks.1 ≤ χO) := by
  have hC := sr2lnkzb_C_ge L nc g
  set u := max (sr2lnkprU L mo.1 mo.2 g) 0 with hu
  have hu0 : 0 ≤ u := le_max_right _ _
  set m' := (sr2lnksPos L nc g).m + (sr2lnksPos L nc g).no
  obtain ⟨θ, hθ0, hθ1, hθlo, hθhi⟩ := sr2lnkzq_theta hu0 (ε := 1 / ((m' : ℝ) + 1)) (by positivity)
  have hcard : ∀ n : ℕ, (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = n.factorial := fun n => by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hB0 : (0 : ℝ) ≤ sr2lnkBp L nc := Nat.cast_nonneg _
  have hBpos : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  -- the trivial mean `1`
  have triv : ∀ (n : ℕ) (k : Equiv.Perm (Fin n) → ℕ),
      ∑ x, ((θ ^ k x : ℚ) : ℝ) ≤ (n.factorial : ℝ) * ((1 : ℚ) : ℝ) := fun n k => by
    have := sr2lnkzb_sum_one hθ0 hθ1 k; rw [hcard] at this; simpa using this
  have hεm : ∀ m : ℕ, m ≤ m' → (θ : ℝ) ≤ (1 + 1 / ((m : ℝ) + 1)) * (2 : ℝ) ^ (-((u : ℚ) : ℝ)) := by
    intro m hm
    refine hθhi.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : ((m : ℝ) + 1) ≤ (m' : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
    gcongr
  -- inside omitted mean
  obtain ⟨MIo, χI, hMIs, hMIb, hχI0, hχIl⟩ : ∃ MIo χI : ℚ,
      (∀ ι₁ : Equiv.Perm (Fin (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi)),
        ∑ ι₂ : Equiv.Perm (Fin (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi)),
          ((θ ^ ((sr2lnT0 _ _).map ι₁.toEmbedding \ (sr2lnT0 _ _).map ι₂.toEmbedding).card : ℚ) : ℝ) ≤
          (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi).factorial * MIo) ∧
      (MIo : ℝ) ≤ sr2lnkzbC L nc g * (2 : ℝ) ^ (-((sr2lnkBp L nc : ℝ) * (χI : ℝ))) ∧ 0 ≤ χI ∧
      (∀ (hg : g < L.nb) pc row grouped, (L.blk ⟨g, hg⟩).lrec = .nested pc row grouped →
        mo.2.val < L.na mo.1 → L.np = 2 → mo.1.val = 0 → row.chunks.1 ≠ 0 →
        srChi ((L.blk ⟨g, hg⟩).s.R - row.m) row.chunks.1 (sr2lnkprU L mo.1 mo.2 g) 0 ≤ χI) := by
    by_cases hv : ∃ (hg : g < L.nb) (pc : ℚ) (row : Sr2HighAnchor) (grouped : Bool),
        (L.blk ⟨g, hg⟩).lrec = .nested pc row grouped ∧ mo.2.val < L.na mo.1 ∧ L.np = 2 ∧
          mo.1.val = 0 ∧ row.chunks.1 ≠ 0
    · obtain ⟨hg, pc, row, grouped, hr, hα, h2, hp0, hoi⟩ := hv
      obtain ⟨pc', row', g', hr', hu0', -, hcase⟩ := sr2lnkza_alt hk hL mo.1.isLt hα ⟨g, hg⟩
      rw [hr] at hr'
      cases hr'
      have hU : sr2lnkprU L mo.1 mo.2 g = (L.alt ⟨g, hg⟩ mo.1 mo.2).u := by
        simp [sr2lnkprU, hg]
      have huu : u = (L.alt ⟨g, hg⟩ mo.1 mo.2).u := by rw [hu, hU, max_eq_left hu0']
      have hok : (L.alt ⟨g, hg⟩ mo.1 mo.2).u ≠ 0 → 0 < (L.blk ⟨g, hg⟩).s.R - row.m ∧
          0 < row.chunks.1 ∧ 0 < srChiZ ((L.blk ⟨g, hg⟩).s.R - row.m) row.chunks.1
            (L.alt ⟨g, hg⟩ mo.1 mo.2).u 0 := by
        intro hne
        rcases hcase with ⟨-, -, -, -, hs⟩ | ⟨-, hn, -⟩
        · obtain ⟨-, -, -, -, ho⟩ := hs hne
          obtain ⟨h1, h2', -, h4⟩ := ho (by simp [Sr2HighAnchor.insideScore, hoi])
          exact ⟨h1, h2', h4⟩
        · exact absurd ⟨h2, hp0⟩ hn
      obtain ⟨-, -, -, -, -, cno, coi, -⟩ := sr2lnkza_pos hk hL nc ⟨g, hg⟩ hr
      have hok' : u ≠ 0 → 0 < (L.blk ⟨g, hg⟩).s.R - row.m ∧ 0 < row.chunks.1 ∧
          0 < srChiZ ((L.blk ⟨g, hg⟩).s.R - row.m) row.chunks.1 u 0 := by
        rw [huu]; exact hok
      obtain ⟨M, hsum, hMb⟩ := sr2lnkzm_in (mr := (L.blk ⟨g, hg⟩).s.R - row.m) (br := row.chunks.1)
        hu0 hok' (B := sr2lnkBp L nc) (m := sr2lnksOT L nc g) (b := (sr2lnksPos L nc g).oi)
        (f := 0) hBpos cno coi hθ0 hθ1 (hεm _ (Nat.le_add_left _ _))
      set s : Equiv.Perm (Fin (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi)) → ℝ := fun ι₁ =>
        ∑ ι₂ : Equiv.Perm (Fin (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi)),
          ((θ ^ ((sr2lnT0 _ _).map ι₁.toEmbedding \ (sr2lnT0 _ _).map ι₂.toEmbedding).card : ℚ) : ℝ)
      have hs1 : ∀ ι₁, s ι₁ ≤ (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi).factorial * M := by
        intro ι₁
        have h := hsum ι₁ 1
        simp only [sr2lnkzw_tgt1_card] at h
        simp only [s]; exact_mod_cast h
      have hs2 : ∀ ι₁, s ι₁ ≤ (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi).factorial * ((1 : ℚ) : ℝ) :=
        fun ι₁ => triv _ _
      have hMb' : (M : ℝ) ≤ sr2lnkzbC L nc g * (2 : ℝ) ^ (-((sr2lnkBp L nc : ℝ) *
          ((srChi ((L.blk ⟨g, hg⟩).s.R - row.m) row.chunks.1 u 0 : ℚ) : ℝ))) := by
        refine hMb.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        unfold sr2lnkzbC sr2lnksOT; push_cast
        nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (sr2lnksPos L nc g).m),
          (Nat.cast_nonneg _ : (0 : ℝ) ≤ (sr2lnksPos L nc g).b),
          (Nat.cast_nonneg _ : (0 : ℝ) ≤ (sr2lnksPos L nc g).f),
          (Nat.cast_nonneg _ : (0 : ℝ) ≤ (sr2lnksPos L nc g).of)]
      have hcl := fun ι₁ => sr2lnkzb_clip hC hB0 (by positivity) hMb' (hs1 ι₁) (by simpa using hs2 ι₁)
      obtain ⟨ι0⟩ : Nonempty (Equiv.Perm (Fin (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi))) :=
        ⟨1⟩
      refine ⟨min M 1, max (srChi ((L.blk ⟨g, hg⟩).s.R - row.m) row.chunks.1 u 0) 0,
        fun ι₁ => (hcl ι₁).1, (hcl ι0).2.1, (hcl ι0).2.2.1, ?_⟩
      intro hg' pc' row' grouped' hr' _ _ _ _
      rw [hr] at hr'; cases hr'
      have : sr2lnkprU L mo.1 mo.2 g = u := by rw [hu, max_eq_left (hU ▸ hu0')]
      rw [this]; exact (hcl ι0).2.2.2
    · refine ⟨1, 0, fun ι₁ => triv _ _, by simpa using hC, le_rfl, fun hg pc row grouped hr hα h2 hp0
        hoi => absurd ⟨hg, pc, row, grouped, hr, hα, h2, hp0, hoi⟩ hv⟩
  -- outside omitted mean
  obtain ⟨MOo, χO, hMOs, hMOb, hχO0, hχOl⟩ : ∃ MOo χO : ℚ,
      (∀ (ι₁ : Equiv.Perm (Fin (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi)))
        (φ₁ : Equiv.Perm (Fin (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi + (sr2lnksPos L nc g).of))),
        ∑ φ₂ : Equiv.Perm (Fin (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi + (sr2lnksPos L nc g).of)),
          ((θ ^ (sr2lnTgt ι₁ φ₁ \ sr2lnEnv φ₂).card : ℚ) : ℝ) ≤
          (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi + (sr2lnksPos L nc g).of).factorial * MOo) ∧
      (MOo : ℝ) ≤ sr2lnkzbC L nc g * (2 : ℝ) ^ (-((sr2lnkBp L nc : ℝ) * (χO : ℝ))) ∧ 0 ≤ χO ∧
      (∀ (hg : g < L.nb) pc row grouped, (L.blk ⟨g, hg⟩).lrec = .nested pc row grouped →
        mo.2.val < L.na mo.1 → mo.1.val = L.np - 1 → ¬ (L.np = 2 ∧ mo.1.val = 0) →
        row.chunks.2.1 ≠ 0 →
        srChi ((L.blk ⟨g, hg⟩).s.R - row.m) row.chunks.2.1 (sr2lnkprU L mo.1 mo.2 g)
          row.chunks.1 ≤ χO) := by
    by_cases hv : ∃ (hg : g < L.nb) (pc : ℚ) (row : Sr2HighAnchor) (grouped : Bool),
        (L.blk ⟨g, hg⟩).lrec = .nested pc row grouped ∧ mo.2.val < L.na mo.1 ∧
          mo.1.val = L.np - 1 ∧ ¬ (L.np = 2 ∧ mo.1.val = 0) ∧ row.chunks.2.1 ≠ 0
    · obtain ⟨hg, pc, row, grouped, hr, hα, hp1, hn2, hof⟩ := hv
      obtain ⟨pc', row', g', hr', hu0', -, hcase⟩ := sr2lnkza_alt hk hL mo.1.isLt hα ⟨g, hg⟩
      rw [hr] at hr'
      cases hr'
      have hU : sr2lnkprU L mo.1 mo.2 g = (L.alt ⟨g, hg⟩ mo.1 mo.2).u := by
        simp [sr2lnkprU, hg]
      have huu : u = (L.alt ⟨g, hg⟩ mo.1 mo.2).u := by rw [hu, hU, max_eq_left hu0']
      have hok : u ≠ 0 → 0 < (L.blk ⟨g, hg⟩).s.R - row.m ∧ 0 < row.chunks.2.1 ∧
          0 ≤ row.chunks.1 ∧ 0 < srChiZ ((L.blk ⟨g, hg⟩).s.R - row.m) row.chunks.2.1 u
            row.chunks.1 := by
        rw [huu]
        intro hne
        rcases hcase with ⟨h2, hp0, -⟩ | ⟨-, -, -, hs⟩
        · exact absurd ⟨h2, hp0⟩ hn2
        · obtain ⟨-, -, -, -, ho⟩ := hs hne
          obtain ⟨h1, h2', h3, h4⟩ := ho (by simp [Sr2HighAnchor.outsideScore, hof])
          exact ⟨h1, h2', h3, h4⟩
      obtain ⟨-, -, -, -, -, cno, coi, cof, -⟩ := sr2lnkza_pos hk hL nc ⟨g, hg⟩ hr
      obtain ⟨M, hsum, hMb⟩ := sr2lnkzm_out (mr := (L.blk ⟨g, hg⟩).s.R - row.m)
        (fr := row.chunks.2.1) (br := row.chunks.1)
        hu0 hok (B := sr2lnkBp L nc) (m := sr2lnksOT L nc g) (b := (sr2lnksPos L nc g).oi)
        (f := (sr2lnksPos L nc g).of) hBpos cno cof coi hθ0 hθ1 (hεm _ (Nat.le_add_left _ _))
      have hs1 : ∀ ι₁ φ₁, ∑ φ₂ : Equiv.Perm (Fin (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi +
          (sr2lnksPos L nc g).of)), ((θ ^ (sr2lnTgt ι₁ φ₁ \ sr2lnEnv φ₂).card : ℚ) : ℝ) ≤
          (sr2lnksOT L nc g + (sr2lnksPos L nc g).oi + (sr2lnksPos L nc g).of).factorial * M :=
        fun ι₁ φ₁ => by exact_mod_cast hsum ι₁ φ₁
      have hMb' : (M : ℝ) ≤ sr2lnkzbC L nc g * (2 : ℝ) ^ (-((sr2lnkBp L nc : ℝ) *
          ((srChi ((L.blk ⟨g, hg⟩).s.R - row.m) row.chunks.2.1 u row.chunks.1 : ℚ) : ℝ))) := by
        refine hMb.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        unfold sr2lnkzbC sr2lnksOT; push_cast
        nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (sr2lnksPos L nc g).m),
          (Nat.cast_nonneg _ : (0 : ℝ) ≤ (sr2lnksPos L nc g).b),
          (Nat.cast_nonneg _ : (0 : ℝ) ≤ (sr2lnksPos L nc g).f)]
      have hcl := fun ι₁ φ₁ => sr2lnkzb_clip hC hB0 (by positivity) hMb' (hs1 ι₁ φ₁)
        (by simpa using triv _ (fun φ₂ => (sr2lnTgt ι₁ φ₁ \ sr2lnEnv φ₂).card))
      refine ⟨min M 1, max (srChi ((L.blk ⟨g, hg⟩).s.R - row.m) row.chunks.2.1 u row.chunks.1) 0,
        fun ι₁ φ₁ => (hcl ι₁ φ₁).1, (hcl 1 1).2.1, (hcl 1 1).2.2.1, ?_⟩
      intro hg' pc' row' grouped' hr' _ _ _ _
      rw [hr] at hr'; cases hr'
      have : sr2lnkprU L mo.1 mo.2 g = u := by rw [hu, max_eq_left (hU ▸ hu0')]
      rw [this]; exact (hcl 1 1).2.2.2
    · refine ⟨1, 0, fun ι₁ φ₁ => triv _ _, by simpa using hC, le_rfl, fun hg pc row grouped hr hα h1
        hn hof => absurd ⟨hg, pc, row, grouped, hr, hα, h1, hn, hof⟩ hv⟩
  exact ⟨θ, MIo, MOo, χI, χO, hθ0, hθ1, hθlo, hθhi.trans (le_of_eq (by simp [m'])), hχI0, hχO0, hMIb,
    hMOb, hMIs, hMOs, hχIl, hχOl⟩

/-- **The tables of a content size.** -/
theorem sr2lnkzb_tab (nc : ℕ) (hnc : 0 < nc) :
    ∃ (T : Sr2lnkziTab L nc) (θ MIo MOo χI χO : ℕ → Sr2lnkzbJ L → ℚ),
      (∀ g mo, 0 ≤ θ g mo ∧ θ g mo ≤ 1 ∧
        (2 : ℝ) ^ (-((max (sr2lnkprU L mo.1 mo.2 g) 0 : ℚ) : ℝ)) ≤ θ g mo ∧
        (θ g mo : ℝ) ≤ (1 + 1 / (((sr2lnksPos L nc g).m + (sr2lnksPos L nc g).no : ℕ) + 1 : ℝ)) *
          (2 : ℝ) ^ (-((max (sr2lnkprU L mo.1 mo.2 g) 0 : ℚ) : ℝ)) ∧
        0 ≤ χI g mo ∧ 0 ≤ χO g mo ∧
        (MIo g mo : ℝ) ≤ sr2lnkzbC L nc g * (2 : ℝ) ^ (-((sr2lnkBp L nc : ℝ) * (χI g mo : ℝ))) ∧
        (MOo g mo : ℝ) ≤ sr2lnkzbC L nc g * (2 : ℝ) ^ (-((sr2lnkBp L nc : ℝ) * (χO g mo : ℝ))) ∧
        (∀ (hg : g < L.nb) pc row grouped, (L.blk ⟨g, hg⟩).lrec = .nested pc row grouped →
          mo.2.val < L.na mo.1 → L.np = 2 → mo.1.val = 0 → row.chunks.1 ≠ 0 →
          srChi ((L.blk ⟨g, hg⟩).s.R - row.m) row.chunks.1 (sr2lnkprU L mo.1 mo.2 g) 0 ≤ χI g mo) ∧
        (∀ (hg : g < L.nb) pc row grouped, (L.blk ⟨g, hg⟩).lrec = .nested pc row grouped →
          mo.2.val < L.na mo.1 → mo.1.val = L.np - 1 → ¬ (L.np = 2 ∧ mo.1.val = 0) →
          row.chunks.2.1 ≠ 0 →
          srChi ((L.blk ⟨g, hg⟩).s.R - row.m) row.chunks.2.1 (sr2lnkprU L mo.1 mo.2 g)
            row.chunks.1 ≤ χO g mo)) ∧
      (∀ g mo a, 1 + ∑ a' ∈ univ.erase a, θ g mo ^ ((sr2lnT0 _ _).map (T.κ g a).toEmbedding \
          (sr2lnT0 _ _).map (T.κ g a').toEmbedding).card ≤
        1 + max 1 (2 ^ (sr2lnksPos L nc g).yi * MIo g mo) * (sr2lnkzbLg L nc g : ℚ)) ∧
      (∀ g mo i F, 1 + ∑ F' ∈ univ.erase F, θ g mo ^ (sr2lnTgt (T.κ g i) (T.ψ g F) \
          sr2lnEnv (T.ψ g F')).card ≤
        1 + max 1 (2 ^ (sr2lnksPos L nc g).yf * MOo g mo) * (sr2lnkzbLg L nc g : ℚ)) := by
  have h1 := fun g mo => sr2lnkzb_one hk hL nc hnc g mo
  choose θ MIo MOo χI χO hθ0 hθ1 hθlo hθhi hχI0 hχO0 hMIb hMOb hMIs hMOs hχIl hχOl using h1
  have h2 := fun g => sr2lnkzw_two (sr2lnksOT L nc g) (sr2lnksPos L nc g).oi (sr2lnksPos L nc g).of
    (sr2lnksPos L nc g).yi (sr2lnksPos L nc g).yf (θ g) (hθ0 g) (hθ1 g)
    (fun mo => (MIo g mo : ℝ)) (fun mo => (MOo g mo : ℝ)) (hMIs g) (hMOs g)
  choose κ ψ hκ hψ using h2
  have hJ : (Fintype.card (Sr2lnkzbJ L) : ℝ) = (L.np * sr2lnkesK L : ℕ) := by
    simp [Sr2lnkzbJ, Fintype.card_prod, Fintype.card_fin]
  refine ⟨⟨κ, ψ⟩, θ, MIo, MOo, χI, χO, fun g mo => ⟨hθ0 g mo, hθ1 g mo, hθlo g mo, hθhi g mo,
    hχI0 g mo, hχO0 g mo, hMIb g mo, hMOb g mo, hχIl g mo, hχOl g mo⟩, fun g mo a => ?_,
    fun g mo i F => ?_⟩
  · have h := hκ g mo a
    rw [hJ] at h
    have hl := sr2lnkzb_logb_le (sr2lnksPos L nc g).yi (L.np * sr2lnkesK L)
    have hm : (0 : ℝ) ≤ max 1 ((2 : ℝ) ^ (sr2lnksPos L nc g).yi * (MIo g mo : ℝ)) :=
      zero_le_one.trans (le_max_left _ _)
    have hLg : Real.logb 2 ((2 : ℝ) ^ (sr2lnksPos L nc g).yi * ((L.np * sr2lnkesK L : ℕ) : ℝ)) + 2 ≤
        (sr2lnkzbLg L nc g : ℝ) := by
      unfold sr2lnkzbLg; push_cast at hl ⊢
      have : (0 : ℝ) ≤ (sr2lnksPos L nc g).yf := Nat.cast_nonneg _
      linarith
    have key : ((1 + ∑ a' ∈ univ.erase a, θ g mo ^ ((sr2lnT0 _ _).map (κ g a).toEmbedding \
        (sr2lnT0 _ _).map (κ g a').toEmbedding).card : ℚ) : ℝ) ≤
        ((1 + max 1 (2 ^ (sr2lnksPos L nc g).yi * MIo g mo) * (sr2lnkzbLg L nc g : ℚ) : ℚ) : ℝ) := by
      have h' := h.trans (mul_le_mul_of_nonneg_left hLg hm)
      push_cast at h' ⊢
      linarith
    exact_mod_cast key
  · have h := hψ g mo i F
    rw [hJ] at h
    have hl := sr2lnkzb_logb_le ((sr2lnksPos L nc g).yf + (sr2lnksPos L nc g).yi)
      (L.np * sr2lnkesK L)
    have hm : (0 : ℝ) ≤ max 1 ((2 : ℝ) ^ (sr2lnksPos L nc g).yf * (MOo g mo : ℝ)) :=
      zero_le_one.trans (le_max_left _ _)
    have hLg : Real.logb 2 ((2 : ℝ) ^ (sr2lnksPos L nc g).yf *
        (((L.np * sr2lnkesK L : ℕ) : ℝ) * (2 : ℝ) ^ (sr2lnksPos L nc g).yi)) + 2 ≤
        (sr2lnkzbLg L nc g : ℝ) := by
      have e : (2 : ℝ) ^ (sr2lnksPos L nc g).yf * (((L.np * sr2lnkesK L : ℕ) : ℝ) *
          (2 : ℝ) ^ (sr2lnksPos L nc g).yi) = (2 : ℝ) ^ ((sr2lnksPos L nc g).yf +
            (sr2lnksPos L nc g).yi) * ((L.np * sr2lnkesK L : ℕ) : ℝ) := by rw [pow_add]; ring
      rw [e]
      unfold sr2lnkzbLg; push_cast at hl ⊢
      linarith
    have key : ((1 + ∑ F' ∈ univ.erase F, θ g mo ^ (sr2lnTgt (κ g i) (ψ g F) \
        sr2lnEnv (ψ g F')).card : ℚ) : ℝ) ≤
        ((1 + max 1 (2 ^ (sr2lnksPos L nc g).yf * MOo g mo) * (sr2lnkzbLg L nc g : ℚ) : ℚ) : ℝ) := by
      have h' := h.trans (mul_le_mul_of_nonneg_left hLg hm)
      push_cast at h' ⊢
      linarith
    exact_mod_cast key

end One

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
# W16(d) nested kind: exponent bookkeeping of the normalizer (`ModSr2LayNestedKindZbExp`)

Prefix `sr2lnkzx`.

* `sr2lnkzx_prod`: a product of per-type block factors `Y_j ≤ 2^{B P_j} κ_j 2^{−B Q_j}` raised to
  the block counts, against the grouping cost/coverage, with `log₂ κ_j / B` moved into `P_j`.
* `sr2lnkzx_npow`: `2^{Lr (Yp − Yn)} ≤ 2^{Yp(1+η/δ)} N^{Yp − Yn + Yp η/δ}` at
  `Lr = (log₂N + 1)(1 + η/δ)`.
* `sr2lnkzx_pw`: `Pw(x) ≤ 2 · 2^{|x|} N^x`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- **A block product against the grouping, constants moved into the rates.** -/
theorem sr2lnkzx_prod {H : ℕ} (n : Fin H → ℕ) {B Lr K Cb : ℝ} (hB : 0 < B)
    (lam P Q κ : Fin H → ℝ) (hP : ∀ j, 0 ≤ P j) (hQ : ∀ j, 0 ≤ Q j) (hκ : ∀ j, 1 ≤ κ j)
    (hcov : ∀ j, lam j * Lr ≤ n j * B)
    (hcost : ∀ c : Fin H → ℝ, (∀ j, 0 ≤ c j) →
      B * ∑ j, (n j : ℝ) * c j ≤ Lr * ∑ j, lam j * c j + Lr / K * ∑ j, c j + Cb * ∑ j, c j)
    (Y : Fin H → ℝ) (hY0 : ∀ j, 0 ≤ Y j)
    (hY : ∀ j, Y j ≤ (2 : ℝ) ^ (B * P j) * κ j * (2 : ℝ) ^ (-(B * Q j))) :
    ∏ j, Y j ^ n j ≤ (2 : ℝ) ^ (Lr * ∑ j, lam j * (P j + Real.logb 2 (κ j) / B - Q j) +
      (Lr / K * ∑ j, (P j + Real.logb 2 (κ j) / B) + Cb * ∑ j, (P j + Real.logb 2 (κ j) / B))) := by
  set P' : Fin H → ℝ := fun j => P j + Real.logb 2 (κ j) / B with hP'
  have hlog : ∀ j, 0 ≤ Real.logb 2 (κ j) := fun j => Real.logb_nonneg (by norm_num) (hκ j)
  have hP'0 : ∀ j, 0 ≤ P' j := fun j => add_nonneg (hP j) (div_nonneg (hlog j) hB.le)
  have hY' : ∀ j, Y j ≤ (2 : ℝ) ^ (B * P' j) * 1 * (2 : ℝ) ^ (-(B * Q j)) := by
    intro j
    have e : (2 : ℝ) ^ (B * P' j) = (2 : ℝ) ^ (B * P j) * κ j := by
      simp only [hP']
      rw [mul_add, mul_div_cancel₀ _ hB.ne', Real.rpow_add (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by linarith [hκ j])]
    rw [e, mul_one]; exact hY j
  have hc := hcost P' hP'0
  have h := sr2lnkzq_prod_le n lam P' Q (fun _ => 1) hQ (fun _ => le_rfl) hcov
    (E := Lr / K * ∑ j, P' j + Cb * ∑ j, P' j) (by linarith) (M := ∑ j, n j)
    (fun j => single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ j))
  calc ∏ j, Y j ^ n j ≤ ∏ j, ((2 : ℝ) ^ (B * P' j) * 1 * (2 : ℝ) ^ (-(B * Q j))) ^ n j :=
        prod_le_prod (fun j _ => pow_nonneg (hY0 j) _)
          fun j _ => pow_le_pow_left₀ (hY0 j) (hY' j) _
    _ ≤ _ := h.trans (by simp only [one_pow, prod_const_one, mul_one, hP', le_refl])

theorem sr2lnkzx_N_le_pow {N : ℕ} (_hN : 1 ≤ N) : (N : ℝ) ≤ (2 : ℝ) ^ ((Nat.log2 N : ℝ) + 1) := by
  rw [Real.rpow_add two_pos, Real.rpow_one, Real.rpow_natCast]
  have := Nat.lt_log2_self (n := N)
  have h : (N : ℝ) < (2 : ℝ) ^ (Nat.log2 N + 1) := by exact_mod_cast this
  rw [pow_succ] at h; linarith

/-- **`N`-powers of a grouped exponent.** -/
theorem sr2lnkzx_npow {N : ℕ} (hN : 1 ≤ N) {e : ℝ} (he : 0 ≤ e) {Yp Yn : ℝ} (hYp : 0 ≤ Yp)
    (hYn : 0 ≤ Yn) :
    (2 : ℝ) ^ (((Nat.log2 N : ℝ) + 1) * (1 + e) * (Yp - Yn)) ≤
      (2 : ℝ) ^ (Yp * (1 + e)) * (N : ℝ) ^ (Yp - Yn + Yp * e) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hl : (0 : ℝ) ≤ (Nat.log2 N : ℝ) + 1 := by positivity
  set z := Yp * (1 + e)
  have hz : 0 ≤ z := by positivity
  have h1 : ((Nat.log2 N : ℝ) + 1) * (1 + e) * (Yp - Yn) ≤
      ((Nat.log2 N : ℝ) + 1) * z + (-(((Nat.log2 N : ℝ) + 1) * Yn)) := by
    have : ((Nat.log2 N : ℝ) + 1) * Yn ≤ ((Nat.log2 N : ℝ) + 1) * (1 + e) * Yn := by
      have := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he : (1 : ℝ) ≤ 1 + e)
        (mul_nonneg hl hYn)
      nlinarith
    simp only [z]; nlinarith
  have h2 : (2 : ℝ) ^ (-(((Nat.log2 N : ℝ) + 1) * Yn)) ≤ (N : ℝ) ^ (-Yn) := by
    rw [neg_mul_eq_mul_neg, Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_nonpos hN0 (sr2lnkzx_N_le_pow hN) (by linarith)
  calc (2 : ℝ) ^ (((Nat.log2 N : ℝ) + 1) * (1 + e) * (Yp - Yn))
      ≤ (2 : ℝ) ^ (((Nat.log2 N : ℝ) + 1) * z + (-(((Nat.log2 N : ℝ) + 1) * Yn))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    _ = (2 : ℝ) ^ (((Nat.log2 N : ℝ) + 1) * z) * (2 : ℝ) ^ (-(((Nat.log2 N : ℝ) + 1) * Yn)) :=
        Real.rpow_add two_pos _ _
    _ ≤ (2 ^ z * (N : ℝ) ^ z) * (N : ℝ) ^ (-Yn) :=
        mul_le_mul (sr2lnkw_pow_log hN hz) h2 (by positivity) (by positivity)
    _ = _ := by
        rw [mul_assoc, ← Real.rpow_add hN0]; congr 2; simp only [z]; ring

/-- **The rational power bound**: `Pw(x) ≤ 2 · 2^{|x|} N^x`. -/
theorem sr2lnkzx_pw {N : ℕ} (hN : 1 ≤ N) (x : ℚ) :
    (sr2lnkesPw N x : ℝ) ≤ 2 * (2 : ℝ) ^ |(x : ℝ)| * (N : ℝ) ^ (x : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlo : ((2 : ℝ) ^ Nat.log2 N) ≤ N := by exact_mod_cast Nat.log2_self_le (by omega)
  have hhi := sr2lnkzx_N_le_pow hN
  have hl0 : (0 : ℝ) ≤ Nat.log2 N := Nat.cast_nonneg _
  unfold sr2lnkesPw
  split_ifs with hx
  · have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
    have hc := Nat.ceil_lt_add_one (mul_nonneg hx (by positivity : (0 : ℚ) ≤ (Nat.log2 N : ℚ) + 1))
    have hc' : ((⌈x * ((Nat.log2 N : ℚ) + 1)⌉₊ : ℕ) : ℝ) ≤ (x : ℝ) * ((Nat.log2 N : ℝ) + 1) + 1 := by
      have : ((⌈x * ((Nat.log2 N : ℚ) + 1)⌉₊ : ℚ) : ℝ) < ((x * ((Nat.log2 N : ℚ) + 1) + 1 : ℚ) : ℝ) :=
        by exact_mod_cast hc
      push_cast at this; linarith
    calc ((2 ^ ⌈x * ((Nat.log2 N : ℚ) + 1)⌉₊ : ℚ) : ℝ)
        = (2 : ℝ) ^ ((⌈x * ((Nat.log2 N : ℚ) + 1)⌉₊ : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; push_cast; rfl
      _ ≤ (2 : ℝ) ^ ((x : ℝ) * ((Nat.log2 N : ℝ) + 1) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hc'
      _ = 2 * ((2 : ℝ) ^ ((Nat.log2 N : ℝ) + 1)) ^ (x : ℝ) := by
          rw [Real.rpow_add two_pos, Real.rpow_one, ← Real.rpow_mul (by norm_num)]; ring_nf
      _ ≤ 2 * ((2 : ℝ) ^ (x : ℝ) * (N : ℝ) ^ (x : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [Real.rpow_add two_pos, Real.rpow_one, Real.mul_rpow (by positivity) (by norm_num),
            mul_comm, Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hlo hx') (by positivity)
      _ = _ := by rw [abs_of_nonneg hx']; ring
  · have hx' : (x : ℝ) < 0 := by exact_mod_cast not_le.1 hx
    have hf := Nat.lt_floor_add_one (-x * (Nat.log2 N : ℚ))
    have hf' : -(x : ℝ) * (Nat.log2 N : ℝ) - 1 ≤ ((⌊-x * Nat.log2 N⌋₊ : ℕ) : ℝ) := by
      have : ((-x * (Nat.log2 N : ℚ) : ℚ) : ℝ) < (((⌊-x * Nat.log2 N⌋₊ : ℕ) : ℚ) + 1 : ℚ) := by
        exact_mod_cast hf
      push_cast at this; linarith
    have hhalf : (N : ℝ) / 2 ≤ (2 : ℝ) ^ Nat.log2 N := by
      have := hhi
      rw [Real.rpow_add two_pos, Real.rpow_one, Real.rpow_natCast] at this
      linarith
    calc ((((2 : ℚ) ^ ⌊-x * Nat.log2 N⌋₊)⁻¹ : ℚ) : ℝ)
        = (2 : ℝ) ^ (-((⌊-x * Nat.log2 N⌋₊ : ℕ) : ℝ)) := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]; push_cast; rfl
      _ ≤ (2 : ℝ) ^ ((x : ℝ) * (Nat.log2 N : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 * ((2 : ℝ) ^ Nat.log2 N) ^ (x : ℝ) := by
          rw [Real.rpow_add two_pos, Real.rpow_one, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; ring_nf
      _ ≤ 2 * ((N : ℝ) / 2) ^ (x : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hhalf hx'.le)
            (by norm_num)
      _ = 2 * (2 : ℝ) ^ (-(x : ℝ)) * (N : ℝ) ^ (x : ℝ) := by
          rw [Real.div_rpow hN0.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
          ring
      _ = _ := by rw [abs_of_neg hx']

/-- **One term of the normalizer bound**: a prefactor `W ≤ C_w N^{x₀}` times the block product,
against the grouping, as a power of `N`. -/
theorem sr2lnkzx_term {H : ℕ} (n : Fin H → ℕ) {B Lr K Cb δ η : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hB : 0 < B) (hK : 1 ≤ K) (hCb : 0 ≤ Cb) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hLr : Lr = ((Nat.log2 N : ℝ) + 1) * (1 + η / δ))
    (lam P Q κ : Fin H → ℝ) (hlam0 : ∀ j, 0 ≤ lam j) (hlam1 : ∀ j, lam j ≤ 1)
    (hP : ∀ j, 0 ≤ P j) (hQ : ∀ j, 0 ≤ Q j) (hκ : ∀ j, 1 ≤ κ j)
    (hcov : ∀ j, lam j * Lr ≤ n j * B)
    (hcost : ∀ c : Fin H → ℝ, (∀ j, 0 ≤ c j) →
      B * ∑ j, (n j : ℝ) * c j ≤ Lr * ∑ j, lam j * c j + Lr / K * ∑ j, c j + Cb * ∑ j, c j)
    (Y : Fin H → ℝ) (hY0 : ∀ j, 0 ≤ Y j)
    (hY : ∀ j, Y j ≤ (2 : ℝ) ^ (B * P j) * κ j * (2 : ℝ) ^ (-(B * Q j)))
    {W Cw x0 e0 Xb ε : ℝ} (hW : W ≤ Cw * (N : ℝ) ^ x0) (hCw : 0 ≤ Cw)
    (he : x0 + ∑ j, lam j * (P j - Q j) ≤ e0) (hXb : ∑ j, P j ≤ Xb)
    (hε : ∑ j, Real.logb 2 (κ j) / B ≤ ε) :
    W * ∏ j, Y j ^ n j ≤ Cw * (2 : ℝ) ^ (Cb * (Xb + ε)) *
      (2 : ℝ) ^ ((Xb + ε + (Xb + ε) / K) * (1 + η / δ)) *
      (N : ℝ) ^ (e0 + ε + (Xb + ε) / K + (Xb + ε + (Xb + ε) / K) * (η / δ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hprod := sr2lnkzx_prod n hB lam P Q κ hP hQ hκ hcov hcost Y hY0 hY
  set lg : Fin H → ℝ := fun j => Real.logb 2 (κ j) / B with hlg
  have hlg0 : ∀ j, 0 ≤ lg j := fun j => div_nonneg (Real.logb_nonneg (by norm_num) (hκ j)) hB.le
  set A := ∑ j, (P j + lg j) with hA
  have hA0 : 0 ≤ A := sum_nonneg fun j _ => add_nonneg (hP j) (hlg0 j)
  have hAle : A ≤ Xb + ε := by rw [hA, sum_add_distrib]; exact add_le_add hXb hε
  set Yp := ∑ j, lam j * (P j + lg j) + A / K with hYp
  set Yn := ∑ j, lam j * Q j with hYn
  have hYn0 : 0 ≤ Yn := sum_nonneg fun j _ => mul_nonneg (hlam0 j) (hQ j)
  have hlP : ∑ j, lam j * (P j + lg j) ≤ A :=
    sum_le_sum fun j _ => by
      have := add_nonneg (hP j) (hlg0 j)
      nlinarith [hlam1 j, hlam0 j]
  have hYp0 : 0 ≤ Yp := add_nonneg (sum_nonneg fun j _ => mul_nonneg (hlam0 j)
    (add_nonneg (hP j) (hlg0 j))) (div_nonneg hA0 hK0.le)
  set Z := Xb + ε + (Xb + ε) / K
  have hAK : A / K ≤ (Xb + ε) / K := div_le_div_of_nonneg_right hAle hK0.le
  have hYpZ : Yp ≤ Z := by simp only [Yp, Z]; linarith
  have hlgl : ∑ j, lam j * lg j ≤ ε := by
    calc ∑ j, lam j * lg j ≤ ∑ j, lg j :=
          sum_le_sum fun j _ => by nlinarith [hlam1 j, hlam0 j, hlg0 j]
      _ ≤ ε := hε
  have hdiff : x0 + (Yp - Yn) ≤ e0 + ε + (Xb + ε) / K := by
    have e : Yp - Yn = ∑ j, lam j * (P j - Q j) + ∑ j, lam j * lg j + A / K := by
      simp only [Yp, Yn]; rw [← sub_add_eq_add_sub]
      have : ∑ j, lam j * (P j + lg j) - ∑ j, lam j * Q j =
          ∑ j, lam j * (P j - Q j) + ∑ j, lam j * lg j := by
        rw [← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
      rw [this]
    rw [e]; linarith
  have hE : Lr * ∑ j, lam j * (P j + Real.logb 2 (κ j) / B - Q j) +
      (Lr / K * ∑ j, (P j + Real.logb 2 (κ j) / B) + Cb * ∑ j, (P j + Real.logb 2 (κ j) / B)) =
      ((Nat.log2 N : ℝ) + 1) * (1 + η / δ) * (Yp - Yn) + Cb * A := by
    have : ∑ j, lam j * (P j + Real.logb 2 (κ j) / B - Q j) =
        ∑ j, lam j * (P j + lg j) - Yn := by
      simp only [Yn, hlg]; rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [this, hLr]; simp only [Yp, A, hlg]; ring
  rw [hE] at hprod
  have he0 : 0 ≤ η / δ := div_nonneg hη hδ.le
  have hnp := sr2lnkzx_npow hN he0 hYp0 hYn0
  have hPY : 0 ≤ ∏ j, Y j ^ n j := prod_nonneg fun j _ => pow_nonneg (hY0 j) _
  calc W * ∏ j, Y j ^ n j ≤ Cw * (N : ℝ) ^ x0 * ∏ j, Y j ^ n j :=
        mul_le_mul_of_nonneg_right hW hPY
    _ ≤ Cw * (N : ℝ) ^ x0 * ((2 : ℝ) ^ (Cb * (Xb + ε)) *
          ((2 : ℝ) ^ (Yp * (1 + η / δ)) * (N : ℝ) ^ (Yp - Yn + Yp * (η / δ)))) := by
        refine mul_le_mul_of_nonneg_left (hprod.trans ?_) (by positivity)
        rw [Real.rpow_add two_pos, mul_comm]
        exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left hAle hCb)) hnp (by positivity) (by positivity)
    _ ≤ Cw * (N : ℝ) ^ x0 * ((2 : ℝ) ^ (Cb * (Xb + ε)) *
          ((2 : ℝ) ^ (Z * (1 + η / δ)) * (N : ℝ) ^ (Yp - Yn + Z * (η / δ)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul
          (Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_right hYpZ (by positivity)))
          (Real.rpow_le_rpow_of_exponent_le hN1
            (by nlinarith [mul_le_mul_of_nonneg_right hYpZ he0])) (by positivity) (by positivity))
          (by positivity)) (by positivity)
    _ = Cw * (2 : ℝ) ^ (Cb * (Xb + ε)) * (2 : ℝ) ^ (Z * (1 + η / δ)) *
          (N : ℝ) ^ (x0 + (Yp - Yn + Z * (η / δ))) := by
        rw [Real.rpow_add hN0 x0]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by positivity)
        linarith

/-- **Three terms of one side** (term 1: tag count, term 2: row words, term 3: donor mass):
`Z ≤ W₁ Π X₁^n + W₂ Π X₂^n + W₃ Π X₃^n` with `X₁ = X₃ 2^{B t₁}`, `X₂ = X₁ 2^{B R}`. -/
theorem sr2lnkzx_three {H : ℕ} (n : Fin H → ℕ) {B Lr K Cb δ η : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hB : 0 < B) (hK : 1 ≤ K) (hCb : 0 ≤ Cb) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hLr : Lr = ((Nat.log2 N : ℝ) + 1) * (1 + η / δ))
    (lam hs t1 R Q κ : Fin H → ℝ) (hlam0 : ∀ j, 0 ≤ lam j) (hlam1 : ∀ j, lam j ≤ 1)
    (hhs : ∀ j, 0 ≤ hs j) (ht1 : ∀ j, 0 ≤ t1 j) (hR : ∀ j, 0 ≤ R j) (hQ : ∀ j, 0 ≤ Q j)
    (hκ : ∀ j, 1 ≤ κ j)
    (hcov : ∀ j, lam j * Lr ≤ n j * B)
    (hcost : ∀ c : Fin H → ℝ, (∀ j, 0 ≤ c j) →
      B * ∑ j, (n j : ℝ) * c j ≤ Lr * ∑ j, lam j * c j + Lr / K * ∑ j, c j + Cb * ∑ j, c j)
    (X : Fin H → ℝ) (hX0 : ∀ j, 0 ≤ X j)
    (hX : ∀ j, X j ≤ (2 : ℝ) ^ (B * hs j) * κ j * (2 : ℝ) ^ (-(B * Q j)))
    {Z W1 W2 W3 Cw x1 x2 x3 e0 Xb ε : ℝ}
    (hZ : Z ≤ W1 * ∏ j, (X j * (2 : ℝ) ^ (B * t1 j)) ^ n j +
      W2 * ∏ j, (X j * (2 : ℝ) ^ (B * t1 j) * (2 : ℝ) ^ (B * R j)) ^ n j +
      W3 * ∏ j, X j ^ n j)
    (hW1 : W1 ≤ Cw * (N : ℝ) ^ x1) (hW2 : W2 ≤ Cw * (N : ℝ) ^ x2) (hW3 : W3 ≤ Cw * (N : ℝ) ^ x3)
    (hCw : 0 ≤ Cw)
    (he1 : x1 + ∑ j, lam j * (hs j + t1 j - Q j) ≤ e0)
    (he2 : x2 + ∑ j, lam j * (hs j + t1 j + R j - Q j) ≤ e0)
    (he3 : x3 + ∑ j, lam j * (hs j - Q j) ≤ e0)
    (hXb : ∑ j, (hs j + t1 j + R j) ≤ Xb)
    (hε : ∑ j, Real.logb 2 (κ j) / B ≤ ε) :
    Z ≤ 3 * (Cw * (2 : ℝ) ^ (Cb * (Xb + ε)) *
      (2 : ℝ) ^ ((Xb + ε + (Xb + ε) / K) * (1 + η / δ)) *
      (N : ℝ) ^ (e0 + ε + (Xb + ε) / K + (Xb + ε + (Xb + ε) / K) * (η / δ))) := by
  have e2 : ∀ a b : ℝ, (2 : ℝ) ^ (B * a) * (2 : ℝ) ^ (B * b) = (2 : ℝ) ^ (B * (a + b)) := by
    intro a b; rw [← Real.rpow_add two_pos]; ring_nf
  have t1' := sr2lnkzx_term n hN hB hK hCb hδ hη hLr lam (fun j => hs j + t1 j) Q κ hlam0 hlam1
    (fun j => add_nonneg (hhs j) (ht1 j)) hQ hκ hcov hcost (fun j => X j * (2 : ℝ) ^ (B * t1 j))
    (fun j => mul_nonneg (hX0 j) (by positivity)) (fun j => by
      calc X j * (2 : ℝ) ^ (B * t1 j) ≤ (2 : ℝ) ^ (B * hs j) * κ j * (2 : ℝ) ^ (-(B * Q j)) *
            (2 : ℝ) ^ (B * t1 j) := mul_le_mul_of_nonneg_right (hX j) (by positivity)
        _ = _ := by rw [← e2]; ring)
    hW1 hCw he1 (le_trans (sum_le_sum fun j _ => by linarith [hR j]) hXb) hε
  have t2' := sr2lnkzx_term n hN hB hK hCb hδ hη hLr lam (fun j => hs j + t1 j + R j) Q κ hlam0
    hlam1 (fun j => add_nonneg (add_nonneg (hhs j) (ht1 j)) (hR j)) hQ hκ hcov hcost
    (fun j => X j * (2 : ℝ) ^ (B * t1 j) * (2 : ℝ) ^ (B * R j))
    (fun j => mul_nonneg (mul_nonneg (hX0 j) (by positivity)) (by positivity)) (fun j => by
      calc X j * (2 : ℝ) ^ (B * t1 j) * (2 : ℝ) ^ (B * R j) ≤ (2 : ℝ) ^ (B * hs j) * κ j *
            (2 : ℝ) ^ (-(B * Q j)) * (2 : ℝ) ^ (B * t1 j) * (2 : ℝ) ^ (B * R j) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hX j) (by positivity))
              (by positivity)
        _ = _ := by
          have := e2 (hs j + t1 j) (R j); rw [← e2 (hs j) (t1 j)] at this
          rw [← this]; ring)
    hW2 hCw he2 hXb hε
  have t3' := sr2lnkzx_term n hN hB hK hCb hδ hη hLr lam hs Q κ hlam0 hlam1 hhs hQ hκ hcov hcost
    X hX0 hX hW3 hCw he3 (le_trans (sum_le_sum fun j _ => by linarith [hR j, ht1 j]) hXb) hε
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
# W16(d) nested kind: block products at the instance (`ModSr2LayNestedKindZbBlk`)

Prefix `sr2lnkze`.

* `sr2lnkze_blocks_prod`, `sr2lnkze_blocks_len`, `sr2lnkze_pow_sum`: products and sums over the
  real blocks `(s, g, c)` are per-group powers `f(g)^{ks_g t}`.
* `sr2lnkze_fin_prod`: at the instance (`G = nb`, `ks = sr2lnksKs`) they are `Π_{j : Fin nb}`.
* `sr2lnkze_group`: the grouping cost and coverage at the instance with `n_j = ks_j t`.
-/

set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Finset

section Blocks

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)

theorem sr2lnkze_list_prod_range {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).prod = ∏ i ∈ range n, f i := by
  rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range]

theorem sr2lnkze_list_sum_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i :=
  by intros; rfl

theorem sr2lnkze_prod_flatMap {α β M : Type*} [CommMonoid M] (g : α → List β) (f : β → M) :
    ∀ l : List α, ((l.flatMap g).map f).prod = (l.map fun a => ((g a).map f).prod).prod
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.map_append, List.prod_append, sr2lnkze_prod_flatMap g f l]
    simp

/-- **A product over the real blocks** of a per-group factor. -/
theorem sr2lnkze_blocks_prod {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ((sr2lnkecBlocks Γ t).map fun β => f β.2.1).prod =
      ∏ g ∈ range (sr2lnklG ent), f g ^ (Γ.ks g * t) := by
  unfold sr2lnkecBlocks
  rw [sr2lnkze_prod_flatMap]
  simp only [sr2lnkze_prod_flatMap, List.map_map, Function.comp_def, List.map_const',
    List.prod_replicate, List.length_range]
  rw [sr2lnkze_list_prod_range, ← prod_pow]
  refine prod_congr rfl fun g _ => ?_
  rw [← pow_mul]

/-- **The number of real blocks.** -/
theorem sr2lnkze_blocks_len :
    (sr2lnkecBlocks Γ t).length = ∑ g ∈ range (sr2lnklG ent), Γ.ks g * t := by
  unfold sr2lnkecBlocks
  simp only [List.length_flatMap, List.length_map, List.length_range]
  rw [sr2lnkze_list_sum_range, sum_const, card_range, smul_eq_mul, sr2lnkze_list_sum_range,
    mul_sum]
  exact sum_congr rfl fun g _ => by ring

/-- **A power of a block sum.** -/
theorem sr2lnkze_pow_sum {M : Type*} [CommMonoid M] (x : M) (w : ℕ → ℕ) :
    x ^ (∑ j ∈ range (sr2lnklG ent), ∑ _s ∈ range t, ∑ _c ∈ range (Γ.ks j), w j) =
      ∏ g ∈ range (sr2lnklG ent), (x ^ w g) ^ (Γ.ks g * t) := by
  rw [← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun g _ => ?_
  simp only [sum_const, card_range, smul_eq_mul]
  rw [← pow_mul]; congr 1; ring

end Blocks

/-! ## The block factor -/

/-- **A block factor** `2 M_F 2^a (1 + max(1, 2^y M) Lg) ≤ κ 2^{a + y} 2^{−b(χ_F + min(y_r, χ))}`
with `κ = 2 (1 + Lg) C²`. -/
theorem sr2lnkze_blk {Br yr χ χF C MF : ℝ} {a y Lg : ℕ} {M : ℚ} (hy : (y : ℝ) = Br * yr)
    (hC : 1 ≤ C) (hBr : 0 ≤ Br) (hM : (M : ℝ) ≤ C * (2 : ℝ) ^ (-(Br * χ)))
    (hMF : MF ≤ C * (2 : ℝ) ^ (-(Br * χF))) :
    2 * MF * ((2 : ℝ) ^ a * ((1 + max 1 (2 ^ y * M) * Lg : ℚ) : ℝ)) ≤
      (2 * (1 + Lg) * C * C) * (2 : ℝ) ^ ((a : ℝ) + y) *
        (2 : ℝ) ^ (-(Br * (χF + min yr χ))) := by
  have hrow := sr2lnkzq_row_le (B := Br) (y := yr) (χ := χ) (c := C) (M := M) (Lg := Lg) hBr hC hM
    (Nat.cast_nonneg _)
  have e : ((1 + max 1 (2 ^ y * M) * Lg : ℚ) : ℝ) =
      1 + max 1 ((2 : ℝ) ^ (Br * yr) * M) * Lg := by
    rw [← hy, Real.rpow_natCast]; push_cast; rfl
  rw [e]
  have h2a : (0 : ℝ) ≤ (2 : ℝ) ^ a := by positivity
  have hA0 : (0 : ℝ) ≤ 1 + max 1 ((2 : ℝ) ^ (Br * yr) * M) * Lg := by
    have : (0 : ℝ) ≤ max 1 ((2 : ℝ) ^ (Br * yr) * M) := zero_le_one.trans (le_max_left _ _)
    positivity
  calc 2 * MF * ((2 : ℝ) ^ a * (1 + max 1 ((2 : ℝ) ^ (Br * yr) * M) * Lg))
      ≤ 2 * (C * (2 : ℝ) ^ (-(Br * χF))) * ((2 : ℝ) ^ a *
          ((1 + Lg) * (C * (2 : ℝ) ^ (Br * yr) * (2 : ℝ) ^ (-(Br * min yr χ))))) := by
        gcongr
    _ = (2 * (1 + Lg) * C * C) * ((2 : ℝ) ^ (a : ℝ) * (2 : ℝ) ^ (Br * yr)) *
          ((2 : ℝ) ^ (-(Br * χF)) * (2 : ℝ) ^ (-(Br * min yr χ))) := by
        rw [Real.rpow_natCast]; ring
    _ = _ := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← hy]; ring_nf

/-! ## The fixed means of a moment -/

section Fix

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
include hk hL

/-- **The fixed-word means of one type at a moment** (inside: `χ(m, S − o_i, u)`; outside:
`χ(m, f, u, S − o_i)`), clipped so that `χ ≥ 0`. -/
theorem sr2lnkze_fix (nc : ℕ) (hnc : 0 < nc) {p α : ℕ} (hp : p < L.np) (hα : α < L.na p)
    (j : Fin L.nb) {pc : ℚ} {row : Sr2HighAnchor} {grouped : Bool}
    (hr : (L.blk j).lrec = .nested pc row grouped) {θ : ℚ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθ : (θ : ℝ) ≤ (1 + 1 / (((sr2lnksPos L nc j).m + (sr2lnksPos L nc j).no : ℕ) + 1 : ℝ)) *
      (2 : ℝ) ^ (-(((L.alt j p α).u : ℚ) : ℝ))) :
    ∃ MIf MOf χF : ℚ, 0 ≤ MIf ∧ 0 ≤ MOf ∧ 0 ≤ χF ∧
      (∀ (ι₁ : Equiv.Perm (Fin ((sr2lnksPos L nc j).m + (sr2lnksPos L nc j).b)))
        (φ : Equiv.Perm (Fin ((sr2lnksPos L nc j).m + (sr2lnksPos L nc j).b +
          (sr2lnksPos L nc j).f))),
        ∑ ι₂, θ ^ (sr2lnTgt ι₁ φ \ sr2lnTgt ι₂ φ).card ≤
          ((sr2lnksPos L nc j).m + (sr2lnksPos L nc j).b).factorial * MIf) ∧
      (∀ (ι₁ : Equiv.Perm (Fin ((sr2lnksPos L nc j).m + (sr2lnksPos L nc j).b)))
        (φ₁ : Equiv.Perm (Fin ((sr2lnksPos L nc j).m + (sr2lnksPos L nc j).b +
          (sr2lnksPos L nc j).f))),
        ∑ φ₂, θ ^ (sr2lnTgt ι₁ φ₁ \ sr2lnEnv φ₂).card ≤
          ((sr2lnksPos L nc j).m + (sr2lnksPos L nc j).b + (sr2lnksPos L nc j).f).factorial * MOf) ∧
      (L.np = 2 ∧ p = 0 → (MIf : ℝ) ≤ sr2lnkzbC L nc j *
          (2 : ℝ) ^ (-((sr2lnkBp L nc : ℝ) * (χF : ℝ))) ∧
        srChi row.m (row.S - row.chunks.1) (L.alt j p α).u 0 ≤ χF) ∧
      (¬ (L.np = 2 ∧ p = 0) → (MOf : ℝ) ≤ sr2lnkzbC L nc j *
          (2 : ℝ) ^ (-((sr2lnkBp L nc : ℝ) * (χF : ℝ))) ∧
        srChi row.m row.f (L.alt j p α).u (row.S - row.chunks.1) ≤ χF) := by
  have hC := sr2lnkzb_C_ge L nc j
  have hB0 : (0 : ℝ) ≤ sr2lnkBp L nc := Nat.cast_nonneg _
  have hBpos : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  obtain ⟨pc', row', g', hr', hu0, -, hcase⟩ := sr2lnkza_alt hk hL hp hα j
  rw [hr] at hr'; cases hr'
  obtain ⟨-, -, cm, cb, cf, -⟩ := sr2lnkza_pos hk hL nc j hr
  have hθm : (θ : ℝ) ≤ (1 + 1 / (((sr2lnksPos L nc j).m : ℕ) + 1 : ℝ)) *
      (2 : ℝ) ^ (-(((L.alt j p α).u : ℚ) : ℝ)) := by
    refine hθ.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : (((sr2lnksPos L nc j).m : ℕ) + 1 : ℝ) ≤
        (((sr2lnksPos L nc j).m + (sr2lnksPos L nc j).no : ℕ) + 1 : ℝ) := by
      push_cast; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (sr2lnksPos L nc j).no)]
    gcongr
  have hcard : ∀ n : ℕ, (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = n.factorial := fun n => by
    rw [Fintype.card_perm, Fintype.card_fin]
  have triv : ∀ (n : ℕ) (k : Equiv.Perm (Fin n) → ℕ),
      ∑ x, θ ^ k x ≤ (n.factorial : ℚ) * 1 := fun n k => by
    have := sr2lnkzb_sum_one hθ0 hθ1 k; rw [hcard] at this
    have h : ((∑ x, θ ^ k x : ℚ) : ℝ) ≤ ((n.factorial * 1 : ℚ) : ℝ) := by push_cast at this ⊢; exact this
    exact_mod_cast h
  have hCle : ∀ a b c : ℕ, a + b + c ≤ (sr2lnksPos L nc j).m + (sr2lnksPos L nc j).b +
      (sr2lnksPos L nc j).f → 6 * (((a + b + c + 1 : ℕ)) : ℝ) ≤ sr2lnkzbC L nc j := by
    intro a b c h
    unfold sr2lnkzbC; push_cast
    have h' : ((a + b + c : ℕ) : ℝ) ≤ ((sr2lnksPos L nc j).m + (sr2lnksPos L nc j).b +
      (sr2lnksPos L nc j).f : ℕ) := by exact_mod_cast h
    push_cast at h'
    nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (sr2lnksPos L nc j).no),
      (Nat.cast_nonneg _ : (0 : ℝ) ≤ (sr2lnksPos L nc j).oi),
      (Nat.cast_nonneg _ : (0 : ℝ) ≤ (sr2lnksPos L nc j).of)]
  rcases hcase with ⟨h2, hp0, -, -, hsc⟩ | ⟨-, hn, -, hsc⟩
  · -- inside
    have hok : (L.alt j p α).u ≠ 0 → 0 < row.m ∧ 0 < row.S - row.chunks.1 ∧
        0 < srChiZ row.m (row.S - row.chunks.1) (L.alt j p α).u 0 := by
      intro hne; obtain ⟨h1, h2', -, h4, -⟩ := hsc hne; exact ⟨h1, h2', h4⟩
    obtain ⟨M, hsum, hMb⟩ := sr2lnkzm_in hu0 hok hBpos cm cb (f := (sr2lnksPos L nc j).f)
      hθ0 hθ1 hθm
    have hMb' : (M : ℝ) ≤ sr2lnkzbC L nc j * (2 : ℝ) ^ (-((sr2lnkBp L nc : ℝ) *
        ((srChi row.m (row.S - row.chunks.1) (L.alt j p α).u 0 : ℚ) : ℝ))) :=
      hMb.trans (mul_le_mul_of_nonneg_right (hCle _ _ 0 (by omega)) (by positivity))
    have hcl := sr2lnkzb_clip (s := 0) hC hB0 le_rfl hMb' (card := 0) (by simp)
      (by simp)
    refine ⟨min M 1, 1, max (srChi row.m (row.S - row.chunks.1) (L.alt j p α).u 0) 0,
      le_min ?_ zero_le_one, zero_le_one, le_max_right _ _, fun ι₁ φ => ?_, fun ι₁ φ₁ => triv _ _,
      fun _ => ⟨hcl.2.1, le_max_left _ _⟩, fun h => absurd ⟨h2, hp0⟩ h⟩
    · have := (hsum 1 1).trans' (sum_nonneg fun _ _ => pow_nonneg hθ0 _)
      exact nonneg_of_mul_nonneg_right this (by exact_mod_cast Nat.factorial_pos _)
    · rcases min_choice M 1 with h | h <;> rw [h]
      · exact hsum ι₁ φ
      · exact triv _ _
  · -- outside
    have hok : (L.alt j p α).u ≠ 0 → 0 < row.m ∧ 0 < row.f ∧ 0 ≤ row.S - row.chunks.1 ∧
        0 < srChiZ row.m row.f (L.alt j p α).u (row.S - row.chunks.1) := by
      intro hne; obtain ⟨h1, h2', h3, h4, -⟩ := hsc hne; exact ⟨h1, h2', h3, h4⟩
    obtain ⟨M, hsum, hMb⟩ := sr2lnkzm_out hu0 hok hBpos cm cf cb hθ0 hθ1 hθm
    have hMb' : (M : ℝ) ≤ sr2lnkzbC L nc j * (2 : ℝ) ^ (-((sr2lnkBp L nc : ℝ) *
        ((srChi row.m row.f (L.alt j p α).u (row.S - row.chunks.1) : ℚ) : ℝ))) :=
      hMb.trans (mul_le_mul_of_nonneg_right (hCle _ _ _ le_rfl) (by positivity))
    have hcl := sr2lnkzb_clip (s := 0) hC hB0 le_rfl hMb' (card := 0) (by simp)
      (by simp)
    refine ⟨1, min M 1, max (srChi row.m row.f (L.alt j p α).u (row.S - row.chunks.1)) 0,
      zero_le_one, le_min ?_ zero_le_one, le_max_right _ _, fun ι₁ φ => triv _ _, fun ι₁ φ₁ => ?_,
      fun h => absurd h hn, fun _ => ⟨hcl.2.1, le_max_left _ _⟩⟩
    · have := (hsum 1 1).trans' (sum_nonneg fun _ _ => pow_nonneg hθ0 _)
      exact nonneg_of_mul_nonneg_right this (by exact_mod_cast Nat.factorial_pos _)
    · rcases min_choice M 1 with h | h <;> rw [h]
      · exact hsum ι₁ φ₁
      · exact triv _ _

end Fix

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
# W16(d) nested kind: the per-block constants are subexponential (`ModSr2LayNestedKindZbNc`)

Prefix `sr2lnkzn`.

`κ_g = 2 (1 + Lg_g) C_g²` is a cubic polynomial in the block length `b = sr2lnkBp L nc`, so
**`sr2lnkzn_small`**: for every `ε > 0`, eventually in `nc`, `Σ_j log₂ κ_j / b ≤ ε`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The per-block constant `κ_g = 2 (1 + Lg_g) C_g²`. -/
noncomputable def sr2lnkznK (L : Sr2LaySpec) (nc g : ℕ) : ℝ :=
  2 * (1 + (sr2lnkzbLg L nc g : ℝ)) * sr2lnkzbC L nc g * sr2lnkzbC L nc g

theorem sr2lnkzn_K_ge (L : Sr2LaySpec) (nc g : ℕ) : 1 ≤ sr2lnkznK L nc g := by
  unfold sr2lnkznK
  have h := sr2lnkzb_C_ge L nc g
  have : (0 : ℝ) ≤ sr2lnkzbLg L nc g := Nat.cast_nonneg _
  have h1 : (1 : ℝ) * 1 ≤ sr2lnkzbC L nc g * sr2lnkzbC L nc g :=
    mul_le_mul h h zero_le_one (by linarith)
  have e : 2 * (1 + (sr2lnkzbLg L nc g : ℝ)) * sr2lnkzbC L nc g * sr2lnkzbC L nc g =
      2 * (1 + (sr2lnkzbLg L nc g : ℝ)) * (sr2lnkzbC L nc g * sr2lnkzbC L nc g) := by ring
  rw [e]; nlinarith

/-- `log₂ x ≤ 4 √x` for `x ≥ 1`. -/
theorem sr2lnkzn_logb_le {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ 4 * Real.sqrt x := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have h1 : Real.log x ≤ 2 * Real.sqrt x := by
    have e : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt hx0.le]; ring
    have := Real.log_le_sub_one_of_pos hs
    rw [e]; linarith
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  rw [Real.logb, div_le_iff₀ (by linarith)]
  nlinarith

/-- **Eventually** `(c + 3 log₂(b + 1)) / b ≤ ε`. -/
theorem sr2lnkzn_ev (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B → (c + 3 * Real.logb 2 ((B : ℝ) + 1)) / B ≤ ε := by
  refine ⟨⌈2 * |c| / ε⌉₊ + ⌈1296 / ε ^ 2⌉₊ + 1, fun B hB => ?_⟩
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hB0 : (0 : ℝ) < B := by linarith
  have hc : 2 * |c| / ε ≤ B := by
    have := Nat.le_ceil (2 * |c| / ε)
    have h' : ((⌈2 * |c| / ε⌉₊ : ℕ) : ℝ) ≤ B := by exact_mod_cast (by omega : ⌈2 * |c| / ε⌉₊ ≤ B)
    linarith
  have hq : 1296 / ε ^ 2 ≤ B := by
    have := Nat.le_ceil (1296 / ε ^ 2)
    have h' : ((⌈1296 / ε ^ 2⌉₊ : ℕ) : ℝ) ≤ B := by exact_mod_cast (by omega : ⌈1296 / ε ^ 2⌉₊ ≤ B)
    linarith
  have hlog := sr2lnkzn_logb_le (x := (B : ℝ) + 1) (by linarith)
  have hsq : Real.sqrt ((B : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt B := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.2 hB0
  have hsBsq : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB0.le
  -- `18 √B ≤ ε B / 2`
  have hkey : 18 * Real.sqrt B ≤ ε * B / 2 := by
    have h1 : 36 / ε ≤ Real.sqrt B := by
      rw [Real.le_sqrt (by positivity) hB0.le, div_pow]
      have e : (36 : ℝ) ^ 2 / ε ^ 2 = 1296 / ε ^ 2 := by norm_num
      rw [e]; exact hq
    have : 36 ≤ ε * Real.sqrt B := by rwa [div_le_iff₀ hε, mul_comm] at h1
    nlinarith
  have hc' : c ≤ ε * B / 2 := by
    have := le_abs_self c
    rw [div_le_iff₀ hε] at hc
    linarith
  rw [div_le_iff₀ hB0]
  have : 3 * Real.logb 2 ((B : ℝ) + 1) ≤ 18 * Real.sqrt B := by
    nlinarith [mul_le_mul_of_nonneg_right hs2 hsB.le]
  linarith

section Small

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
include hk hL

/-- `κ_j ≤ c (b + 1)³` with `c` independent of `nc`. -/
theorem sr2lnkzn_K_poly (j : Fin L.nb) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ nc, sr2lnkznK L nc j ≤ c * ((sr2lnkBp L nc : ℝ) + 1) ^ 3 := by
  obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
  set a : ℚ := row.S + row.f + (L.blk j).s.R + row.chunks.2.1
  set b : ℚ := row.chunks.2.2.1 + row.chunks.2.2.2
  set c0 : ℝ := L.np * sr2lnkesK L + 2
  have hpos := sr2lnkza_pos hk hL 0 j hr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hm, hf, hoi, hof, hyi, hyf, -, hoiS, hno, -⟩ := hpos
  have ha : (0 : ℚ) ≤ a := by simp only [a]; linarith
  have hb : (0 : ℚ) ≤ b := by simp only [b]; linarith
  have hc0 : (0 : ℝ) ≤ c0 := by positivity
  refine ⟨72 * (1 + (b : ℝ) + c0) * ((a : ℝ) + 1) ^ 2, ?_, fun nc => ?_⟩
  · have : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have : (0 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  obtain ⟨-, -, cm, cb, cf, cno, coi, cof, cyi, cyf, -⟩ := sr2lnkza_pos hk hL nc j hr
  set B : ℝ := (sr2lnkBp L nc : ℝ)
  have hB0 : 0 ≤ B := Nat.cast_nonneg _
  have hC : (sr2lnkzbC L nc j : ℝ) = 6 * (B * a + 1) := by
    unfold sr2lnkzbC; push_cast
    have e : (((sr2lnksPos L nc j).m + (sr2lnksPos L nc j).b + (sr2lnksPos L nc j).f +
        (sr2lnksPos L nc j).no + (sr2lnksPos L nc j).oi + (sr2lnksPos L nc j).of : ℕ) : ℚ) =
        (sr2lnkBp L nc : ℚ) * a := by
      push_cast; rw [cm, cb, cf, cno, coi, cof]; simp only [a]; ring
    have e' : (((sr2lnksPos L nc j).m + (sr2lnksPos L nc j).b + (sr2lnksPos L nc j).f +
        (sr2lnksPos L nc j).no + (sr2lnksPos L nc j).oi + (sr2lnksPos L nc j).of : ℕ) : ℝ) =
        B * a := by
      have := congrArg (fun q : ℚ => (q : ℝ)) e; push_cast at this ⊢; simpa [B] using this
    push_cast at e'; rw [e']
  have hLg : (sr2lnkzbLg L nc j : ℝ) = B * b + c0 := by
    unfold sr2lnkzbLg
    have e : (((sr2lnksPos L nc j).yi + (sr2lnksPos L nc j).yf : ℕ) : ℚ) = (sr2lnkBp L nc : ℚ) * b := by
      push_cast; rw [cyi, cyf]; simp only [b]; ring
    have e' : (((sr2lnksPos L nc j).yi + (sr2lnksPos L nc j).yf : ℕ) : ℝ) = B * b := by
      have := congrArg (fun q : ℚ => (q : ℝ)) e; push_cast at this ⊢; simpa [B] using this
    push_cast at e' ⊢; simp only [c0]; linarith
  unfold sr2lnkznK
  rw [hC, hLg]
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : 1 + (B * b + c0) ≤ (1 + b + c0) * (B + 1) := by nlinarith
  have h2 : B * a + 1 ≤ (a + 1) * (B + 1) := by nlinarith
  have h0 : 0 ≤ B * a + 1 := by positivity
  calc 2 * (1 + (B * b + c0)) * (6 * (B * a + 1)) * (6 * (B * a + 1))
      = 72 * (1 + (B * b + c0)) * ((B * a + 1) * (B * a + 1)) := by ring
    _ ≤ 72 * ((1 + b + c0) * (B + 1)) * (((a + 1) * (B + 1)) * ((a + 1) * (B + 1))) := by
        gcongr
    _ = 72 * (1 + b + c0) * (a + 1) ^ 2 * (B + 1) ^ 3 := by ring

/-- **The block constants are small**: for every `ε > 0`, eventually in `nc`,
`Σ_j log₂ κ_j / b ≤ ε`. -/
theorem sr2lnkzn_small {ε : ℝ} (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ nc, N0 ≤ nc → 0 < nc →
      ∑ j : Fin L.nb, Real.logb 2 (sr2lnkznK L nc j) / (sr2lnkBp L nc : ℝ) ≤ ε := by
  have hnb : (0 : ℝ) < L.nb := by exact_mod_cast hL.nb_pos
  choose c hc hK using fun j => sr2lnkzn_K_poly hk hL j
  choose B0 hB0 using fun j => sr2lnkzn_ev (Real.logb 2 (c j)) (ε := ε / L.nb) (by positivity)
  refine ⟨univ.sup B0, fun nc hnc hnc0 => ?_⟩
  have hBn : nc ≤ sr2lnkBp L nc := by
    unfold sr2lnkBp
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hBpos : (0 : ℝ) < sr2lnkBp L nc := by exact_mod_cast (lt_of_lt_of_le hnc0 hBn)
  calc ∑ j : Fin L.nb, Real.logb 2 (sr2lnkznK L nc j) / (sr2lnkBp L nc : ℝ)
      ≤ ∑ _j : Fin L.nb, ε / L.nb := by
        refine sum_le_sum fun j _ => ?_
        have hle := hB0 j (sr2lnkBp L nc) ((Finset.le_sup (mem_univ j)).trans (hnc.trans hBn))
        refine le_trans ?_ hle
        apply div_le_div_of_nonneg_right _ hBpos.le
        have hk1 := sr2lnkzn_K_ge L nc j
        calc Real.logb 2 (sr2lnkznK L nc j)
            ≤ Real.logb 2 (c j * ((sr2lnkBp L nc : ℝ) + 1) ^ 3) :=
              Real.logb_le_logb_of_le (by norm_num) (by linarith) (hK j nc)
          _ = Real.logb 2 (c j) + 3 * Real.logb 2 ((sr2lnkBp L nc : ℝ) + 1) := by
              rw [Real.logb_mul (by linarith [hc j]) (by positivity), Real.logb_pow]; push_cast
              ring
    _ = ε := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

end Small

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
# Nested estimator: the capacity padding is sublinear (item 6 of `sr2lnkr_zb`)

`sr2lnkzp_N_le`: for every `ϑ > 0`, eventually in `nc`, `sr2lnkpN L nc ≤ (1 + ϑ) nc`
(the padding `Σ_g Kl_g` is `O(log nc)`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Filter

/-- `⌊(n a) q⌋₊ ≤ n ⌈a q⌉₊`. -/
theorem sr2lnkzp_floor_le (n a : ℕ) (q : ℚ) :
    ⌊((n * a : ℕ) : ℚ) * q⌋₊ ≤ n * ⌈(a : ℚ) * q⌉₊ := by
  rcases le_or_gt (((n * a : ℕ) : ℚ) * q) 0 with h | h
  · rw [Nat.floor_eq_zero.2 (lt_of_le_of_lt h one_pos)]; exact Nat.zero_le _
  · apply Nat.floor_le_of_le
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)

/-- The position count `P_nc(q)` is at most `nc ⌈MQ q⌉₊`. -/
theorem sr2lnkzp_P_le (L : Sr2LaySpec) (nc : ℕ) (q : ℚ) :
    sr2lnkP L nc q ≤ nc * ⌈((sr2lnkM L * sr2lnkQ L : ℕ) : ℚ) * q⌉₊ := by
  unfold sr2lnkP sr2lnkBp
  exact sr2lnkzp_floor_le nc _ q

/-- The per-group slope of the padding: `OT + OS + CH ≤ nc · c_g`. -/
def sr2lnkzpC (L : Sr2LaySpec) (g : ℕ) : ℕ :=
  if h : g < L.nb then
    match (L.blk ⟨g, h⟩).lrec with
    | .nested _ row _ =>
      let a : ℚ := ((sr2lnkM L * sr2lnkQ L : ℕ) : ℚ)
      ⌈a * ((L.blk ⟨g, h⟩).s.R - row.m)⌉₊ + (⌈a * row.chunks.1⌉₊ + ⌈a * row.chunks.2.1⌉₊) +
        (⌈a * row.chunks.2.2.1⌉₊ + ⌈a * row.chunks.2.2.2⌉₊)
    | _ => 0
  else 0

theorem sr2lnkzp_sum_le (L : Sr2LaySpec) (nc g : ℕ) :
    sr2lnksOT L nc g + sr2lnksOS L nc g + sr2lnksCH L nc g ≤ nc * sr2lnkzpC L g := by
  unfold sr2lnksOT sr2lnksOS sr2lnksCH sr2lnkzpC sr2lnksPos
  by_cases hg : g < L.nb
  · simp only [hg, dite_true]
    unfold sr2lnkPosOf
    split
    · rename_i pc row grouped hr
      simp only [hr, sr2lnkPosRow]
      have h1 := sr2lnkzp_P_le L nc ((L.blk ⟨g, hg⟩).s.R - row.m)
      have h2 := sr2lnkzp_P_le L nc row.chunks.1
      have h3 := sr2lnkzp_P_le L nc row.chunks.2.1
      have h4 := sr2lnkzp_P_le L nc row.chunks.2.2.1
      have h5 := sr2lnkzp_P_le L nc row.chunks.2.2.2
      rw [mul_add, mul_add, mul_add, mul_add]
      omega
    · simp
  · simp [hg]

/-- `Kl_g ≤ log₂ (2 (16 + nc c_g)) + 1`. -/
theorem sr2lnkzp_Kl_le (L : Sr2LaySpec) (nc g : ℕ) :
    sr2lnkpKl L nc g ≤ Nat.log 2 (2 * (16 + nc * sr2lnkzpC L g)) + 1 := by
  unfold sr2lnkpKl
  refine Nat.add_le_add_right (Nat.log_mono_right ?_) 1
  unfold sr2lnkbK
  have := sr2lnkzp_sum_le L nc g
  omega

/-- **The padding is sublinear**: for every `ϑ > 0`, eventually `sr2lnkpN L nc ≤ (1 + ϑ) nc`. -/
theorem sr2lnkzp_N_le (L : Sr2LaySpec) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∃ N0 : ℕ, ∀ nc, N0 ≤ nc → (sr2lnkpN L nc : ℝ) ≤ (1 + ϑ) * nc := by
  set C : ℕ := ∑ g ∈ range L.nb, sr2lnkzpC L g
  set D : ℕ := 32 + 2 * C
  -- `Σ_g Kl_g ≤ nb (log₂ (D nc) + 1)` for `nc ≥ 1`
  have hK : ∀ nc, 1 ≤ nc → ∑ g ∈ range L.nb, sr2lnkpKl L nc g ≤
      L.nb * (Nat.log 2 (D * nc) + 1) := by
    intro nc hnc
    calc ∑ g ∈ range L.nb, sr2lnkpKl L nc g
        ≤ ∑ g ∈ range L.nb, (Nat.log 2 (D * nc) + 1) := by
          refine sum_le_sum fun g hg => (sr2lnkzp_Kl_le L nc g).trans ?_
          refine Nat.add_le_add_right (Nat.log_mono_right ?_) 1
          have hcg : sr2lnkzpC L g ≤ C := single_le_sum (fun _ _ => Nat.zero_le _) hg
          have : nc * sr2lnkzpC L g ≤ nc * C := Nat.mul_le_mul_left _ hcg
          simp only [D]; nlinarith
      _ = L.nb * (Nat.log 2 (D * nc) + 1) := by simp
  -- `Nat.log 2 y ≤ log y / log 2`
  have hlog : ∀ y : ℕ, 1 ≤ y → (Nat.log 2 y : ℝ) ≤ Real.log y / Real.log 2 := by
    intro y hy
    have hp : ((2 : ℕ) : ℝ) ^ Nat.log 2 y ≤ (y : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hl2]
    have := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at this; push_cast at this; linarith
  -- eventually `log x ≤ ε x`
  set ε : ℝ := ϑ * Real.log 2 / (2 * (L.nb + 1) * D)
  have hD : (1 : ℝ) ≤ D := by simp only [D]; push_cast; linarith [(Nat.cast_nonneg C : (0 : ℝ) ≤ C)]
  have hε : 0 < ε := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have hev := (Real.isLittleO_log_id_atTop.bound hε)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 hev
  obtain ⟨N1, hN1⟩ := exists_nat_ge (max X 1)
  obtain ⟨N2, hN2⟩ := exists_nat_ge (2 * (L.nb + 1) / ϑ)
  refine ⟨N1 + N2 + 1, fun nc hnc => ?_⟩
  have hnc1 : 1 ≤ nc := by omega
  have hncR : (1 : ℝ) ≤ nc := by exact_mod_cast hnc1
  have hDn : X ≤ ((D * nc : ℕ) : ℝ) := by
    have : (N1 : ℝ) ≤ nc := by exact_mod_cast (by omega : N1 ≤ nc)
    push_cast
    nlinarith [le_max_left X 1, le_max_right X 1]
  have h1 := hX _ hDn
  have hpos : (0 : ℝ) ≤ ((D * nc : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [Real.norm_eq_abs, id] at h1
  rw [abs_of_nonneg hpos] at h1
  have h1' : Real.log ((D * nc : ℕ) : ℝ) ≤ ε * ((D * nc : ℕ) : ℝ) := (le_abs_self _).trans h1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogDn := hlog (D * nc) (Nat.one_le_iff_ne_zero.2 (by
    have : 1 ≤ D := by simp only [D]; omega
    positivity))
  -- `Nat.log 2 (D nc) ≤ ϑ nc / (2 (nb+1))`
  have hL : (Nat.log 2 (D * nc) : ℝ) ≤ ϑ * nc / (2 * (L.nb + 1)) := by
    refine hlogDn.trans ?_
    rw [div_le_iff₀ hl2]
    refine h1'.trans (le_of_eq ?_)
    simp only [ε]; push_cast; field_simp
  -- `1 ≤ ϑ nc / (2 (nb+1))`
  have hN : (1 : ℝ) ≤ ϑ * nc / (2 * (L.nb + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    have : (N2 : ℝ) ≤ nc := by exact_mod_cast (by omega : N2 ≤ nc)
    rw [div_le_iff₀ hϑ] at hN2
    nlinarith
  have hKc := hK nc hnc1
  have : (sr2lnkpN L nc : ℝ) ≤ nc + L.nb * ((Nat.log 2 (D * nc) : ℝ) + 1) := by
    unfold sr2lnkpN; push_cast
    have : ((∑ g ∈ range L.nb, sr2lnkpKl L nc g : ℕ) : ℝ) ≤
        ((L.nb * (Nat.log 2 (D * nc) + 1) : ℕ) : ℝ) := by exact_mod_cast hKc
    push_cast at this; linarith
  refine this.trans ?_
  have hnb : (L.nb : ℝ) * ((Nat.log 2 (D * nc) : ℝ) + 1) ≤ L.nb * (2 * (ϑ * nc / (2 * (L.nb + 1)))) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have he : (L.nb : ℝ) * (2 * (ϑ * nc / (2 * (L.nb + 1)))) ≤ ϑ * nc := by
    rw [show (L.nb : ℝ) * (2 * (ϑ * nc / (2 * (L.nb + 1)))) = (L.nb / (L.nb + 1)) * (ϑ * nc) by
      field_simp]
    have : (L.nb : ℝ) / (L.nb + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have : 0 ≤ ϑ * nc := by positivity
    nlinarith
  linarith

end APSPResearch.Modular.SharedRows

end
end

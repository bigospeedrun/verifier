module

public import Submission.M10
public import Submission.M129
public import Submission.M13
public import Submission.M140
public import Submission.M142
public import Submission.M151
public import Submission.M152
public import Submission.M165
public import Submission.M166
public import Submission.M167
public import Submission.M168
public import Submission.M169
public meta import Submission.M3
public import Submission.M35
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
# W16(a) affine kind RAM, wFrame item (e): the menu index in RAM (`ModSr2LayAffineKindRamFrIr`)

Prefix `sr2lakrfi`. The FrX expression `sr2lakrfiE SM B m GG` (env `[n, OUT, PB, DCX, i]`, the
digit context: `DCX+2 = G`, `DCX+5 = GRC`, `DCX+6 = KK`) computes
`sr2lakrfiIe m GG B G (fun g => GRC[g] / SM) KK` (`sr2lakrfi_e`), the menu index of
`ModSr2LayAffineKindRamFrIe` once `GRC[g] / SM = (GTy g).1`. The `N_k` are folded in RAM, so the
time is `O(G·GG)` (a constant in the input) and the word must hold `N m GG`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- `N_{GG−1−g}` by a fold (loop level `9`, accumulator `10`). -/
def sr2lakrfiNE (m GG : ℕ) : Sr2lnkrexE :=
  red .fold (sub (c (GG - 1)) (v 8)) (c 1) (add (c 1) (mul (c m) (v 10)))

/-- The term of group `g` (level `8`): `1 + (GRC[g]/SM·(B+1) + KK[g])·N_{GG−1−g}`. -/
def sr2lakrfiTE (SM B m GG : ℕ) : Sr2lnkrexE :=
  add (c 1) (mul (add (mul (div (ld (add (v 6) (v 8))) (c SM)) (c (B + 1))) (ld (add (v 7) (v 8))))
    (sr2lakrfiNE m GG))

/-- **The menu index** (levels: `G 5`, `GRC 6`, `KK 7`, loop `8`). -/
def sr2lakrfiE (SM B m GG : ℕ) : Sr2lnkrexE :=
  lett (sr2lakrfyP 2) <| lett (sr2lakrfyP 5) <| lett (sr2lakrfyP 6) <|
  red .sum (v 5) (c 0) (sr2lakrfiTE SM B m GG)

/-- Time of the index. -/
def sr2lakrfiT (G GG m : ℕ) : ℕ := 400 + G * (GG * 150 + 30 * m + 700)

/-! ## Bounds on `N` -/

theorem sr2lakrfi_N_mono {m : ℕ} (hm : 1 ≤ m) : Monotone (sr2lakrfiN m) := by
  refine monotone_nat_of_le_succ fun k => ?_
  show sr2lakrfiN m k ≤ 1 + m * sr2lakrfiN m k
  nlinarith

/-- The partial sums stay below `N GG`. -/
theorem sr2lakrfi_sum_le {m GG B : ℕ} {ty kk : ℕ → ℕ} :
    ∀ G, G ≤ GG → (∀ g < G, ty g * (B + 1) + kk g < m) → (∑ g ∈ range G, (1 + (ty g * (B + 1) + kk g) * sr2lakrfiN m (GG - 1 - g))) +
      sr2lakrfiN m (GG - G) ≤ sr2lakrfiN m GG
  | 0, _, _ => by simp
  | G + 1, hG, hix => by
      have ih := sr2lakrfi_sum_le (GG := GG) G (by omega) fun g hg => hix g (by omega)
      rw [sum_range_succ]
      have hk : GG - G = (GG - 1 - G) + 1 := by omega
      rw [hk] at ih
      simp only [sr2lakrfiN] at ih
      have h1 : (ty G * (B + 1) + kk G + 1) * sr2lakrfiN m (GG - 1 - G) ≤
          m * sr2lakrfiN m (GG - 1 - G) := Nat.mul_le_mul_right _ (hix G (by omega))
      rw [show GG - (G + 1) = GG - 1 - G by omega]
      nlinarith

section G

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- The fold computes `N_{GG−1−g}`. -/
theorem sr2lakrfi_nE {e : List ℕ} {m GG g : ℕ} (hm : 1 ≤ m) (he : e.length = 9)
    (hg : e.getD 8 0 = g) (hgG : g < GG) (hNW : (sr2lakrfiN m GG : ℤ) ≤ W)
    (hmW : (m : ℤ) ≤ W) (hGW : (GG : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakrfiNE m GG) e (sr2lakrfiN m (GG - 1 - g))
      (10 + (10 + 15 + 27) + 30 + (GG - 1 - g) * (10 + (10 + 15 + 20) + 20 + 50)) := by
  have hmono := sr2lakrfi_N_mono hm
  have hN1 : 1 ≤ sr2lakrfiN m GG := by
    have := hmono (Nat.zero_le GG); simpa [sr2lakrfiN] using this
  have hW1 : (1 : ℤ) ≤ W := le_trans (by exact_mod_cast hN1) hNW
  have hn := Sr2lnkrexG.sub (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e)
    (Sr2lnkrexG.c (n := GG - 1) (le_trans (by push_cast; omega) hGW))
    (Sr2lnkrexG.vat (by omega) hg (le_trans (by push_cast; omega) hGW))
  have hNle : ∀ k ≤ GG, (sr2lakrfiN m k : ℤ) ≤ W := fun k hk =>
    le_trans (by exact_mod_cast hmono hk) hNW
  refine Sr2lnkrexG.red (k := .fold) (sr2lakrfiN m) (Sr2lnkrexG.c (by simpa using hW1)) hn
    (by push_cast; omega) rfl (fun j hj => ⟨sr2lakrfiN m (j + 1), ?_, rfl, hNle _ (by omega)⟩)
  have hl : (e ++ [j, sr2lakrfiN m j]).length = 11 := by simp [he]
  have h10 : (e ++ [j, sr2lakrfiN m j]).getD 10 0 = sr2lakrfiN m j := by
    have := sr2lnkrexm_getD_app e [j, sr2lakrfiN m j] 1
    rw [he] at this; simpa using this
  have Gm := Sr2lnkrexG.mul (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := e ++ [j, sr2lakrfiN m j]) hmW)
    (Sr2lnkrexG.vat (by omega) h10 (hNle j (by omega)))
    (by have := hNle (j + 1) (by omega); simp only [sr2lakrfiN] at this; push_cast; omega)
  have Ga := Sr2lnkrexG.add (Sr2lnkrexG.c (n := 1) hW1) Gm
    (by have := hNle (j + 1) (by omega); simp only [sr2lakrfiN] at this; push_cast; omega)
  exact Ga

set_option maxHeartbeats 4000000 in
/-- **The menu index in RAM.** -/
theorem sr2lakrfi_e {n OUT DCX i G GRCp KKp SM B m GG R Q : ℕ} {grc kk : ℕ → ℕ}
    (hm : 1 ≤ m) (hSM : 1 ≤ SM)
    (hD2 : ν (DCX + 2) = (G : ℤ)) (hD5 : ν (DCX + 5) = (GRCp : ℤ)) (hD6 : ν (DCX + 6) = (KKp : ℤ))
    (hDP : DCX + 7 ≤ PB) (hPS : PB ≤ S)
    (hGR : ∀ g < G, ν (GRCp + g) = (grc g : ℤ)) (hGP : GRCp + G ≤ PB)
    (hKK : ∀ g < G, ν (KKp + g) = (kk g : ℤ)) (hKP : KKp + G ≤ PB)
    (hix : ∀ g < G, grc g / SM * (B + 1) + kk g < m) (hgrc : ∀ g < G, grc g ≤ R)
    (hGG : G ≤ GG) (hQ : S + SM + B + m + GG + R + 2 ≤ Q) (hNQ : sr2lakrfiN m GG ≤ Q)
    (hQW : (Q : ℤ) ≤ W) (hn : n ≤ S) (hOUT : OUT ≤ S) (hi : i ≤ S) :
    Sr2lnkrexG W S PB D ν (sr2lakrfiE SM B m GG) [n, OUT, PB, DCX, i]
      (sr2lakrfiIe m GG B G (fun g => grc g / SM) kk) (sr2lakrfiT G GG m) := by
  have hWn : ∀ x : ℕ, x ≤ Q → (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hQW
  have hmono := sr2lakrfi_N_mono hm
  have P1 : ∀ (e : List ℕ) (k x : ℕ), e.length = 5 + (e.length - 5) → e.getD 3 0 = DCX →
      k < 7 → ν (DCX + k) = (x : ℤ) → x ≤ Q →
      Sr2lnkrexG W S PB D ν (sr2lakrfyP k) e x 60 := by
    intro e k x hl h3 hk hx hxQ
    have := Sr2lnkrexG.ldv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (x := DCX + k)
      (Sr2lnkrexG.add (Sr2lnkrexG.vat (by omega) h3 (hWn DCX (by omega)))
        (Sr2lnkrexG.c (n := k) (hWn k (by omega))) (hWn (DCX + k) (by omega))) (by omega)
      (Or.inl (by omega)) hx (hWn x hxQ)
    exact this
  have G1 := P1 [n, OUT, PB, DCX, i] 2 G (by simp) (by simp) (by omega) hD2 (by omega)
  have G2 := P1 [n, OUT, PB, DCX, i, G] 5 GRCp (by simp) (by simp) (by omega) hD5 (by omega)
  have G3 := P1 [n, OUT, PB, DCX, i, G, GRCp] 6 KKp (by simp) (by simp) (by omega) hD6 (by omega)
  set e := [n, OUT, PB, DCX, i, G, GRCp, KKp] with he
  have hsum := sr2lakrfi_sum_le (GG := GG) (ty := fun g => grc g / SM) (kk := kk) G hGG hix
  have hval : sr2lakrfiIe m GG B G (fun g => grc g / SM) kk ≤ Q := by
    exact le_trans (le_trans (Nat.le_add_right _ _) hsum) hNQ
  have Gs := Sr2lnkrexG.red (k := .sum) (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e)
    (b := sr2lakrfiTE SM B m GG) (tb := 400 + 30 * m + 125 * GG)
    (fun j => ∑ g ∈ range j, (1 + (grc g / SM * (B + 1) + kk g) * sr2lakrfiN m (GG - 1 - g)))
    (Sr2lnkrexG.c (n := 0) (hWn 0 (by omega)))
    (Sr2lnkrexG.vat (k := 5) (by simp [he]) (by simp [he]) (hWn G (by omega)))
    (by have := hWn (G + 1) (by omega); push_cast at this; exact this) (by simp)
    (fun g hg => ?_)
  · have Gs' := Gs
    have H := Sr2lnkrexG.lett G1 (Sr2lnkrexG.lett G2 (Sr2lnkrexG.lett G3 Gs'))
    unfold sr2lakrfiE
    refine H.mono ?_
    unfold sr2lakrfiT
    nlinarith
  · have hgG : g < G := hg
    set e1 := e ++ [g] with he1
    have hl1 : e1.length = 9 := by simp [he1, he]
    have g6 : e1.getD 6 0 = GRCp := by simp [he1, he]
    have g7 : e1.getD 7 0 = KKp := by simp [he1, he]
    have g8 : e1.getD 8 0 = g := by simp [he1, he]
    have hq : grc g / SM < m := by
      have := hix g hgG
      have : grc g / SM ≤ grc g / SM * (B + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hix' := hix g hgG
    have hNg : sr2lakrfiN m (GG - 1 - g) ≤ sr2lakrfiN m GG := hmono (by omega)
    have hsum1 := sr2lakrfi_sum_le (GG := GG) (ty := fun g => grc g / SM) (kk := kk) (g + 1)
      (by omega) fun g' hg' => hix g' (by omega)
    rw [sum_range_succ] at hsum1
    have hgr := hgrc g hgG
    have L1 := Sr2lnkrexG.ldv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (x := GRCp + g)
      (Sr2lnkrexG.add (Sr2lnkrexG.vat (k := 6) (by omega) g6 (hWn GRCp (by omega)))
        (Sr2lnkrexG.vat (k := 8) (by omega) g8 (hWn g (by omega))) (hWn (GRCp + g) (by omega)))
      (by omega) (Or.inl (by omega)) (hGR g hgG) (hWn (grc g) (by omega))
    have L2 := Sr2lnkrexG.ldv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (x := KKp + g)
      (Sr2lnkrexG.add (Sr2lnkrexG.vat (k := 7) (by omega) g7 (hWn KKp (by omega)))
        (Sr2lnkrexG.vat (k := 8) (by omega) g8 (hWn g (by omega))) (hWn (KKp + g) (by omega)))
      (by omega) (Or.inl (by omega)) (hKK g hgG) (hWn (kk g) (by omega))
    have Dv := Sr2lnkrexG.div L1 (Sr2lnkrexG.c (n := SM) (hWn SM (by omega))) hSM
      (hWn _ (by omega))
    have M1 := Sr2lnkrexG.mul Dv (Sr2lnkrexG.c (n := B + 1) (hWn (B + 1) (by omega)))
      (hWn _ (by omega))
    have A1 := Sr2lnkrexG.add M1 L2 (hWn _ (by omega))
    have NE := sr2lakrfi_nE (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hm hl1 g8
      (by omega) (hWn _ hNQ) (hWn m (by omega)) (hWn GG (by omega))
    have hprod : (grc g / SM * (B + 1) + kk g) * sr2lakrfiN m (GG - 1 - g) + 1 ≤ Q := by
      have : (grc g / SM * (B + 1) + kk g + 1) * sr2lakrfiN m (GG - 1 - g) ≤
          m * sr2lakrfiN m (GG - 1 - g) := Nat.mul_le_mul_right _ hix'
      have h2 : 1 + m * sr2lakrfiN m (GG - 1 - g) ≤ sr2lakrfiN m GG := by
        have := hmono (show GG - 1 - g + 1 ≤ GG by omega); simpa [sr2lakrfiN] using this
      nlinarith
    have M2 := Sr2lnkrexG.mul A1 NE (hWn _ (by omega))
    have T := Sr2lnkrexG.add (Sr2lnkrexG.c (n := 1) (hWn 1 (by omega))) M2 (hWn _ (by omega))
    refine ⟨_, T.mono ?_, by simp [sr2lnkrexCmb, sum_range_succ], ?_⟩
    · unfold srDivNatSteps
      have : (GG - 1 - g) * (10 + (10 + 15 + 20) + 20 + 50) ≤ 125 * GG := by
        have : GG - 1 - g ≤ GG := by omega
        nlinarith
      omega
    · rw [sum_range_succ]
      exact hWn _ (le_trans (le_trans (Nat.le_add_right _ _) hsum1) hNQ)

end G

/-! ## At the affine tables -/

/-- The group type from the group code. -/
theorem sr2lakrfi_grc_div {lay : Sr2lakLay} {M : ℕ} (hok : Sr2lagLayOK lay M) (φ : Sr2lakDig lay)
    {SM : ℕ} (hSM : ∀ β < lay.nB, sr2lagSeedCode φ β < SM) {g : ℕ} (hg : g < (sr2lagGrp φ).length) :
    sr2lakrfyGrc φ SM g / SM = (sr2lagGTy φ g).1 := by
  obtain ⟨-, h2⟩ := sr2lakrfy_gty hok φ hSM hg
  unfold sr2lakrfyGrc sr2lakrfgEnc
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h2, zero_add]

/-- **The RAM index is the menu index** (the value of `sr2lakrfi_e` at the group codes). -/
theorem sr2lakrfi_ie_eq {lay : Sr2lakLay} {M : ℕ} (hok : Sr2lagLayOK lay M) (φ : Sr2lakDig lay)
    {SM : ℕ} (hSM : ∀ β < lay.nB, sr2lagSeedCode φ β < SM) (m GG B : ℕ) (kk : ℕ → ℕ) :
    sr2lakrfiIe m GG B (sr2lagGrp φ).length (fun g => sr2lakrfyGrc φ SM g / SM) kk =
      sr2lakrfiIe m GG B (sr2lagGrp φ).length (fun g => (sr2lagGTy φ g).1) kk := by
  unfold sr2lakrfiIe
  exact sum_congr rfl fun g hg => by simp only [sr2lakrfi_grc_div hok φ hSM (mem_range.1 hg)]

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
# W16(a) affine kind RAM, `sr2lake2_fr` (D): the code catalogue (`ModSr2LayAffineKindRamFrDoneA`)

Prefix `sr2lakrfd`. The relocatable code of the wFrame consumer at `b`:
`[W, Top] ++ sr2lakrfdRest ++ layw code ++ core code`; `W` (wrapper) and `Top` (body with the menu
index stage) are defined in `…FrDoneB`. `sr2lakrfdRest` holds the 52 fixed helper procedures at
`b + 2 + k`; the layout writer code (`Sr2lake0LayW.code`) sits at `b + 54`, the point-data core
(`sr2lakptCCode X T`) after it at `b'`.
Everything is generic in the type skeleton `T`, the seed modulus `SM`, the menu data `M`,
`(Bi, mi, GG)` of the menu index. `sr2lakrfd_progs` turns `∀ k, P[b + 2 + k]? = rest[k]?`
into all the `…Prog` hypotheses of `sr2lakrftTop_meets`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The menu index stage, arg `SC = SC0 + 9`: copies `G, GRC, KK` (record at `SC`) to the cells
`SC0 + 2, 5, 6` and fills the index into `SC0 + 8` (FrX procedure `iFx`, `PB = GD`). -/
def sr2lakrfdIeBody (iFx : ℕ) : Stmt :=
  .set 3 (.load (v 0)) ;; .set 4 (.load (v 0 +' k 4)) ;; .set 5 (.load (v 0 +' k 5)) ;;
  .set 6 (.load (v 0 +' k 3)) ;;
  .store (v 0 -' k 7) (v 3) ;; .store (v 0 -' k 4) (v 4) ;; .store (v 0 -' k 3) (v 5) ;;
  .call iFx [k 1, v 0 -' k 1, v 6, v 0 -' k 9] 1 ;; .set 0 (k 0)

/-- The indices (`b` base, `b'` core base). -/
def sr2lakrfdIx (b b' : ℕ) : Sr2lakrftTIx :=
  ⟨b + 2, ⟨b + 3, ⟨b + 4, b + 5, b + 6, b + 7, ⟨b + 8, b + 9, b + 10, b + 11, b + 12, b + 13, b + 14,
      b + 15, b + 16, b + 17, b + 18, b + 19, b + 20, b + 21, b + 22⟩, b + 23, b + 24⟩,
      b', b + 25, b + 26, ⟨b + 27, b + 28, b + 29, b + 30, b + 31, b + 32, b + 33, b + 34, b + 35,
        b + 36, b + 20, b + 21, b + 22⟩⟩,
    b + 37, ⟨b + 38, ⟨b + 39, b + 40, b + 41, b + 42, b + 43, b + 44, b + 45, b + 46, b + 47, b + 48,
      b + 49, b + 20, b + 21, b + 22⟩, b + 50, b + 25⟩⟩

/-- The fixed helpers (absolute indices are `b + 2 + k`; internal calls use absolute indices). -/
def sr2lakrfdRest (SM M Bi mi GG : ℕ) (T : Sr2lakLay) (b b' : ℕ) : List Stmt :=
  let x := sr2lakrfdIx b b'
  let ax := x.ax
  let gx := ax.gx
  let gr := gx.gr
  let yx := ax.yx
  let bx := x.bx
  let px := bx.px
  [sr2lakrftABody ax, sr2lakrftGBody gx, sr2lakrftCtxBody, sr2lakrfxBody gx.eRC,
    sr2lnkrexBody 5 2 gr.iDiv gr.iPow gr.iLog (sr2lakrfgERC SM T), sr2lakrfgrBody gr,
    sr2lakrfxBody gr.ePos, sr2lnkrexBody 5 2 gr.iDiv gr.iPow gr.iLog sr2lakrfgEPos,
    sr2lakrfxBody gr.eRk, sr2lnkrexBody 5 2 gr.iDiv gr.iPow gr.iLog sr2lakrfgERk,
    sr2lakrfxBody gr.eG, sr2lnkrexBody 5 2 gr.iDiv gr.iPow gr.iLog sr2lakrfgEG,
    sr2lakrfxBody gr.eNg, sr2lnkrexBody 5 2 gr.iDiv gr.iPow gr.iLog sr2lakrfgENg,
    sr2lakrfxBody gr.eKk, sr2lnkrexBody 5 2 gr.iDiv gr.iPow gr.iLog sr2lakrfgEKk,
    sr2lakrfxBody gr.eSl, sr2lnkrexBody 5 2 gr.iDiv gr.iPow gr.iLog sr2lakrfgESl,
    srDivNatBody, paPow2Body, srLog2Body,
    sr2lakrfxBody gx.eGrc, sr2lnkrexBody 5 2 gr.iDiv gr.iPow gr.iLog sr2lakrfyEGrc,
    sr2lkrfcBody, sr2lakrftYBody yx, sr2lakrftDcxBody,
    sr2lkrf2Body yx.x0, sr2lakrfxBody yx.e0,
    sr2lnkrexBody 5 2 yx.iDiv yx.iPow yx.iLog
      (sr2lakrfyE (sr2lakrfyRsA T SM) (sr2lakrfyY0A T SM) (sr2lakrfyK0A T SM) (sr2lakrfyAbA T SM) 0),
    sr2lkrf2Body yx.x1, sr2lakrfxBody yx.e1,
    sr2lnkrexBody 5 2 yx.iDiv yx.iPow yx.iLog
      (sr2lakrfyE (sr2lakrfyRsA T SM) (sr2lakrfyY0A T SM) (sr2lakrfyK0A T SM) (sr2lakrfyAbA T SM) 1),
    sr2lkrf2Body yx.x2, sr2lakrfxBody yx.e2,
    sr2lnkrexBody 5 2 yx.iDiv yx.iPow yx.iLog
      (sr2lakrfyE (sr2lakrfyRsA T SM) (sr2lakrfyY0A T SM) (sr2lakrfyK0A T SM) (sr2lakrfyAbA T SM) 2),
    sr2lakrftBBody bx, sr2lakrftPBody px, sr2lakrftPcxBody,
    sr2lakrfxBody px.eGd, sr2lnkrexBody 5 2 px.iDiv px.iPow px.iLog
      (sr2lakrfhEGd (sr2lakrfhTD T M SM) (T.nTy * SM)),
    sr2lakrfxBody px.eHd, sr2lnkrexBody 5 2 px.iDiv px.iPow px.iLog sr2lakrfhEHd,
    sr2lakrfxBody px.ePhi, sr2lnkrexBody 5 2 px.iDiv px.iPow px.iLog
      (sr2lakrfhEPhi (sr2lakrfyRsA T SM) (sr2lakrfyAbA T SM)),
    sr2lakrfxBody px.ePcl, sr2lnkrexBody 5 2 px.iDiv px.iPow px.iLog (Sr2lnkrexE.v 4),
    sr2lkrftBody px.iH, sr2lkrfhBody, sr2lkrfwBody bx.iC,
    sr2lakrfxBody (b + 52), sr2lnkrexBody 5 2 gr.iDiv gr.iPow gr.iLog (sr2lakrfiE SM Bi mi GG),
    sr2lakrfdIeBody (b + 51)]

theorem sr2lakrfd_rest_len (SM M Bi mi GG : ℕ) (T : Sr2lakLay) (b b' : ℕ) :
    (sr2lakrfdRest SM M Bi mi GG T b b').length = 52 := rfl


section Progs

variable {SM M Bi mi GG : ℕ} {T : Sr2lakLay} {b b' : ℕ} {Q : Program}

/-- Shorthand for the hypothesis of `sr2lakrfd_progs`. -/
def Sr2lakrfdAt (Q : Program) (SM M Bi mi GG : ℕ) (T : Sr2lakLay) (b b' : ℕ) : Prop :=
  ∀ k (h : k < (sr2lakrfdRest SM M Bi mi GG T b b').length),
    Q[b + 2 + k]? = some ((sr2lakrfdRest SM M Bi mi GG T b b')[k])

theorem sr2lakrfd_at (h : Sr2lakrfdAt Q SM M Bi mi GG T b b') {k : ℕ} (hk : k < 52) :
    Q[b + 2 + k]? = some ((sr2lakrfdRest SM M Bi mi GG T b b')[k]'(by
      rw [sr2lakrfd_rest_len]; exact hk)) := h k _

theorem sr2lakrfd_gr (h : Sr2lakrfdAt Q SM M Bi mi GG T b b') :
    Sr2lakrfgrProg Q (sr2lakrfdIx b b').ax.gx.gr :=
  ⟨sr2lakrfd_at h (k := 6) (by norm_num), sr2lakrfd_at h (k := 7) (by norm_num), sr2lakrfd_at h (k := 8) (by norm_num), sr2lakrfd_at h (k := 9) (by norm_num), sr2lakrfd_at h (k := 10) (by norm_num),
    sr2lakrfd_at h (k := 11) (by norm_num), sr2lakrfd_at h (k := 12) (by norm_num), sr2lakrfd_at h (k := 13) (by norm_num), sr2lakrfd_at h (k := 14) (by norm_num), sr2lakrfd_at h (k := 15) (by norm_num),
    sr2lakrfd_at h (k := 16) (by norm_num), sr2lakrfd_at h (k := 17) (by norm_num), sr2lakrfd_at h (k := 18) (by norm_num), sr2lakrfd_at h (k := 19) (by norm_num), sr2lakrfd_at h (k := 20) (by norm_num)⟩

theorem sr2lakrfd_G (h : Sr2lakrfdAt Q SM M Bi mi GG T b b') :
    Sr2lakrftGProg Q (sr2lakrfdIx b b').ax.gx SM T :=
  ⟨sr2lakrfd_at h (k := 2) (by norm_num), sr2lakrfd_at h (k := 3) (by norm_num), sr2lakrfd_at h (k := 4) (by norm_num), sr2lakrfd_at h (k := 5) (by norm_num), sr2lakrfd_gr h,
    sr2lakrfd_at h (k := 21) (by norm_num), sr2lakrfd_at h (k := 22) (by norm_num)⟩

theorem sr2lakrfd_Y (h : Sr2lakrfdAt Q SM M Bi mi GG T b b') :
    Sr2lakrftYProg Q (sr2lakrfdIx b b').ax.yx (sr2lakrfyRsA T SM) (sr2lakrfyY0A T SM)
      (sr2lakrfyK0A T SM) (sr2lakrfyAbA T SM) :=
  ⟨sr2lakrfd_at h (k := 25) (by norm_num), sr2lakrfd_at h (k := 26) (by norm_num), sr2lakrfd_at h (k := 27) (by norm_num), sr2lakrfd_at h (k := 28) (by norm_num), sr2lakrfd_at h (k := 29) (by norm_num),
    sr2lakrfd_at h (k := 30) (by norm_num), sr2lakrfd_at h (k := 31) (by norm_num), sr2lakrfd_at h (k := 32) (by norm_num), sr2lakrfd_at h (k := 33) (by norm_num), sr2lakrfd_at h (k := 34) (by norm_num),
    sr2lakrfd_at h (k := 18) (by norm_num), sr2lakrfd_at h (k := 19) (by norm_num), sr2lakrfd_at h (k := 20) (by norm_num)⟩

theorem sr2lakrfd_P (h : Sr2lakrfdAt Q SM M Bi mi GG T b b') :
    Sr2lakrftPProg Q (sr2lakrfdIx b b').bx.px (sr2lakrfhTD T M SM) (T.nTy * SM)
      (sr2lakrfyRsA T SM) (sr2lakrfyAbA T SM) :=
  ⟨sr2lakrfd_at h (k := 37) (by norm_num), sr2lakrfd_at h (k := 38) (by norm_num), sr2lakrfd_at h (k := 39) (by norm_num), sr2lakrfd_at h (k := 40) (by norm_num), sr2lakrfd_at h (k := 41) (by norm_num),
    sr2lakrfd_at h (k := 42) (by norm_num), sr2lakrfd_at h (k := 43) (by norm_num), sr2lakrfd_at h (k := 44) (by norm_num), sr2lakrfd_at h (k := 45) (by norm_num), sr2lakrfd_at h (k := 46) (by norm_num),
    sr2lakrfd_at h (k := 47) (by norm_num), sr2lakrfd_at h (k := 18) (by norm_num), sr2lakrfd_at h (k := 19) (by norm_num), sr2lakrfd_at h (k := 20) (by norm_num)⟩

end Progs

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
# `sr2lake2_fr` (D): the menu index stage (`ModSr2LayAffineKindRamFrDoneB`)

Prefix `sr2lakrfd`. After part A (state `Sr2lakrftMid`), `sr2lakrfdIeBody iFx` (arg `SC = SC0 + 9`)
copies `G, GRC, KK` of the record at `SC` into a mini digit-context `CX = SC0` (`CX + 2, 5, 6`;
cells `SC0 .. SC0 + 8` are free: the layout record ends at `SC0`) and runs the FrX fill of the menu
index expression `sr2lakrfiE` into the cell `SC0 + 8`, with `PB = GD`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Part A's state survives a memory change that keeps `[SC, GD)`. -/
theorem sr2lakrft_mid_keep {μ μ' : ℕ → ℤ} {lay : Sr2lakLay} {M SM : ℕ} {φ : Sr2lakDig lay}
    {numR numJ nP : ℕ} {π : Fin numJ → Fin nP} {SC : ℕ}
    (h : Sr2lakrftMid μ M SM φ numR π SC) (hGn : (sr2lagGrp φ).length ≤ lay.nB)
    (hk : ∀ a, SC ≤ a → a < sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay →
      μ' a = μ a) : Sr2lakrftMid μ' M SM φ numR π SC := by
  have hO : SC + 25 ≤ sr2lakrftO SC lay := by unfold sr2lakrftO sr2lakrftGEnd; omega
  have hE2 : sr2lakrftO SC lay ≤ sr2lakrftE2 SC numR nP numJ lay := by
    unfold sr2lakrftE2 sr2lakptEnd2 sr2lakptEnd; omega
  have hTA : sr2lakrftE2 SC numR nP numJ lay ≤ sr2lakrftTA SC numR nP numJ lay := by
    unfold sr2lakrftTA; omega
  have hGD : sr2lakrftTA SC numR nP numJ lay ≤
      sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay := by unfold sr2lakrftGD; omega
  have hGE : sr2lakrftGEnd (SC + 25) lay.nB lay.t = sr2lakrftO SC lay := rfl
  have hE2' : sr2lakrftE2 SC numR nP numJ lay = sr2lakptEnd2 (sr2lakrftO SC lay) numR nP numJ
      lay.nB lay.dX lay.dZ := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun v a c hc => ?_, fun v a c hc => ?_,
    fun v j c hc => ?_⟩
  · rw [hk SC le_rfl (by omega)]; exact h.rG
  · rw [hk _ (by omega) (by omega)]; exact h.rO
  · rw [hk _ (by omega) (by omega)]; exact h.rTA
  · rw [hk _ (by omega) (by omega)]; exact h.rGD
  · rw [hk _ (by omega) (by omega)]; exact h.rGRC
  · rw [hk _ (by omega) (by omega)]; exact h.rKK
  · exact sr2lakrft_gout_keep h.g hGn fun a ha1 ha2 => hk a (by omega) (by omega)
  · exact sr2lakrft_at_keep h.pt fun a ha1 ha2 => hk a (by omega) (by rw [hE2'] at hTA; omega)
  · have := sr2lakrft_idx2 v.isLt a.isLt hc
    rw [hk _ (by omega) (by unfold sr2lakrftGD; omega)]; exact h.acu v a c hc
  · have := sr2lakrft_idx2 v.isLt a.isLt hc
    rw [hk _ (by omega) (by unfold sr2lakrftGD; omega)]; exact h.cu v a c hc
  · have := sr2lakrft_idx2 v.isLt j.isLt hc
    rw [hk _ (by omega) (by unfold sr2lakrftGD; omega)]; exact h.abu v j c hc


/-- Time of the index stage. -/
def sr2lakrfdIeT (G GG mi : ℕ) : ℕ := sr2lakrfxT 1 (sr2lakrfiT G GG mi) + 300

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **The index stage meets**: the cell `SC - 1` gets the menu index of the digit vector's
groups, part A's state is kept, and every cell below `SC - 9` is unchanged. -/
theorem sr2lakrfdIe_meets {lim : Limits} {P : Program} {p d iFx iE iDiv iPow iLog : ℕ}
    {SM Bi mi GG D R Q : ℕ} {lay : Sr2lakLay} {M : ℕ} {φ : Sr2lakDig lay}
    {numR numJ nP : ℕ} {π : Fin numJ → Fin nP} {μ : ℕ → ℤ} {SC : ℕ}
    (hp : P[p]? = some (sr2lakrfdIeBody iFx)) (hF : P[iFx]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakrfiE SM Bi mi GG)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (h9 : 9 ≤ SC)
    (hmid : Sr2lakrftMid μ M SM φ numR π SC) (hGn : (sr2lagGrp φ).length ≤ lay.nB)
    (hD : 5 + sr2lnkrexDep (sr2lakrfiE SM Bi mi GG) ≤ D)
    (hsp : sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) (hm : 1 ≤ mi) (hSM : 1 ≤ SM)
    (hix : ∀ g < (sr2lagGrp φ).length,
      sr2lakrfyGrc φ SM g / SM * (Bi + 1) + sr2lagKK φ g < mi)
    (hgrc : ∀ g < (sr2lagGrp φ).length, sr2lakrfyGrc φ SM g ≤ R)
    (hGG : (sr2lagGrp φ).length ≤ GG)
    (hQ : lim.space + SM + Bi + mi + GG + R + 2 ≤ Q) (hNQ : sr2lakrfiN mi GG ≤ Q)
    (hQW : (Q : ℤ) ≤ lim.word) :
    Meets lim P p d [(SC : ℤ)] μ (sr2lakrfdIeT (sr2lagGrp φ).length GG mi)
      (fun _ μ' => μ' (SC - 1) = (sr2lakrfiIe mi GG Bi (sr2lagGrp φ).length
          (fun g => sr2lakrfyGrc φ SM g / SM) (sr2lagKK φ) : ℤ) ∧
        Sr2lakrftMid μ' M SM φ numR π SC ∧ ∀ a < SC - 9, μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lakrfdIeBody sr2lakrfdIeT
  have hO : SC + 25 ≤ sr2lakrftO SC lay := by
    unfold sr2lakrftO sr2lakrftGEnd; omega
  have hGD : sr2lakrftO SC lay ≤ sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay := by
    unfold sr2lakrftGD sr2lakrftTA sr2lakrftE2 sr2lakptEnd2 sr2lakptEnd; omega
  set GD := sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay with hGDd
  set G := (sr2lagGrp φ).length with hG
  have l0 : μ SC = (G : ℤ) := hmid.rG
  have l4 : μ (((SC : ℤ) + 4).toNat) = ((sr2lakrftGRC (SC + 25) lay.nB : ℕ) : ℤ) := by
    rw [show ((SC : ℤ) + 4).toNat = SC + 4 by omega]; exact hmid.rGRC
  have l5 : μ (((SC : ℤ) + 5).toNat) = ((sr2lakrftGKK (SC + 25) lay.nB : ℕ) : ℤ) := by
    rw [show ((SC : ℤ) + 5).toNat = SC + 5 by omega]; exact hmid.rKK
  have l3 : μ (((SC : ℤ) + 3).toNat) = (GD : ℤ) := by
    rw [show ((SC : ℤ) + 3).toNat = SC + 3 by omega]; exact hmid.rGD
  have hT1 : sr2lakrfxT 1 (sr2lakrfiT G GG mi) = sr2lakrfiT G GG mi + 130 := by
    unfold sr2lakrfxT; ring
  have hnBs : SC + 40 + 6 * lay.nB ≤ GD := by
    have := hGD; unfold sr2lakrftO sr2lakrftGEnd at this; omega
  have hGDs : GD ≤ lim.space := by omega
  have hGRCl : sr2lakrftGRC (SC + 25) lay.nB = SC + 25 + 15 + 4 * lay.nB := rfl
  have hGKKl : sr2lakrftGKK (SC + 25) lay.nB = SC + 25 + 15 + 5 * lay.nB := rfl
  have hGw : (G : ℤ) ≤ lim.word := by omega
  have hGDw : (GD : ℤ) ≤ lim.word := by omega
  have hGRCw : ((sr2lakrftGRC (SC + 25) lay.nB : ℕ) : ℤ) ≤ lim.word := by omega
  have hGKKw : ((sr2lakrftGKK (SC + 25) lay.nB : ℕ) : ℤ) ≤ lim.word := by omega
  ram_light_begin
  ram_light_set (G : ℤ) using l0, hT1
  ram_light_set ((sr2lakrftGRC (SC + 25) lay.nB : ℕ) : ℤ) using l4, hT1
  ram_light_set ((sr2lakrftGKK (SC + 25) lay.nB : ℕ) : ℤ) using l5, hT1
  ram_light_set (GD : ℤ) using l3, hT1
  ram_light_store (SC - 7) (G : ℤ) using hT1
  ram_light_store (SC - 4) ((sr2lakrftGRC (SC + 25) lay.nB : ℕ) : ℤ) using hT1
  ram_light_store (SC - 3) ((sr2lakrftGKK (SC + 25) lay.nB : ℕ) : ℤ) using hT1
  set μ3 := Function.update (Function.update (Function.update μ (SC - 7) (G : ℤ)) (SC - 4)
      ((sr2lakrftGRC (SC + 25) lay.nB : ℕ) : ℤ)) (SC - 3)
      ((sr2lakrftGKK (SC + 25) lay.nB : ℕ) : ℤ) with hμ3
  have m7 : μ3 (SC - 7) = (G : ℤ) := by
    simp (disch := ram_ne) only [hμ3, Function.update_of_ne, Function.update_self]
  have m4 : μ3 (SC - 4) = ((sr2lakrftGRC (SC + 25) lay.nB : ℕ) : ℤ) := by
    simp (disch := ram_ne) only [hμ3, Function.update_of_ne, Function.update_self]
  have m3 : μ3 (SC - 3) = ((sr2lakrftGKK (SC + 25) lay.nB : ℕ) : ℤ) := by
    simp (disch := ram_ne) only [hμ3, Function.update_of_ne, Function.update_self]
  have mhi : ∀ a, SC - 2 ≤ a → μ3 a = μ a := fun a ha => by
    simp (disch := ram_ne) only [hμ3, Function.update_of_ne]
  have mlo : ∀ a, a < SC - 7 → μ3 a = μ a := fun a ha => by
    simp (disch := ram_ne) only [hμ3, Function.update_of_ne]
  have hcw : ((SC - 9 : ℕ) : ℤ) ≤ lim.word := by omega
  have hval : ∀ i < 1, ∀ ν : ℕ → ℤ, Sr2lakrfxAg μ3 ν (SC - 1) 1 GD →
      Sr2lnkrexG lim.word lim.space GD D ν (sr2lakrfiE SM Bi mi GG)
        (sr2lakrfxEnv 1 (SC - 1) GD (SC - 9) i)
        ((fun _ => sr2lakrfiIe mi GG Bi G (fun g => sr2lakrfyGrc φ SM g / SM) (sr2lagKK φ)) i)
        (sr2lakrfiT G GG mi) := by
    intro i hi ν hag
    have rd : ∀ a < GD, a ≠ SC - 1 → ν a = μ3 a := fun a ha hne =>
      hag a ha (by omega)
    unfold sr2lakrfxEnv
    refine sr2lakrfi_e (W := lim.word) (S := lim.space) (PB := GD) (D := D) (ν := ν) (n := 1)
      (OUT := SC - 1) (DCX := SC - 9) (i := i) (G := G) (GRCp := sr2lakrftGRC (SC + 25) lay.nB)
      (KKp := sr2lakrftGKK (SC + 25) lay.nB) (SM := SM) (B := Bi) (m := mi) (GG := GG) (R := R)
      (Q := Q) (grc := sr2lakrfyGrc φ SM) (kk := sr2lagKK φ) hm hSM ?_ ?_ ?_ (by omega) hGDs
      (fun g hg => ?_) (by omega) (fun g hg => ?_) (by omega) hix hgrc hGG hQ hNQ hQW (by omega)
      (by omega) (by omega)
    · rw [show SC - 9 + 2 = SC - 7 by omega, rd _ (by omega) (by omega), m7]
    · rw [show SC - 9 + 5 = SC - 4 by omega, rd _ (by omega) (by omega), m4]
    · rw [show SC - 9 + 6 = SC - 3 by omega, rd _ (by omega) (by omega), m3]
    · rw [rd _ (by omega) (by omega), mhi _ (by omega)]; exact hmid.g.grc g hg
    · rw [rd _ (by omega) (by omega), mhi _ (by omega)]; exact hmid.g.kk g hg
  ram_light_call (sr2lakrfx_meets (lim := lim) (P := P) (p := iFx) (iE := iE) (iDiv := iDiv)
    (iPow := iPow) (iLog := iLog) (d := d + 1) (D := D) (e := sr2lakrfiE SM Bi mi GG)
    (μ := μ3) (n := 1) (OUT := SC - 1) (PB := GD) (CTX := SC - 9) (tE := sr2lakrfiT G GG mi)
    (f := fun _ => sr2lakrfiIe mi GG Bi G (fun g => sr2lakrfyGrc φ SM g / SM) (sr2lagKK φ))
    hF hE hdiv hpow hlog (by omega) hD hsp hsw hcw (by omega) hval) with r1 μ1 ⟨c1, k1⟩
  ram_light_set 0 using hT1
  refine ⟨?_, ?_, fun a ha => ?_⟩
  · simpa using c1 0 (by omega)
  · refine sr2lakrft_mid_keep hmid hGn fun a ha1 ha2 => ?_
    show μ1 a = μ a
    rw [k1 a ha2 (Or.inr (by omega)), mhi a (by omega)]
  · show μ1 a = μ a
    rw [k1 a (by omega) (Or.inl (by omega)), mlo a (by omega)]
  ram_time? []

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
# `sr2lake2_fr` (D): the top body with the menu index (`ModSr2LayAffineKindRamFrDoneC`)

Prefix `sr2lakrfd`. `sr2lakrfdTopBody x iIe`, args `[numR, nP, numJ, POOL, FR, LAY, t, OUT, SC]`:
part A, the index stage (`sr2lakrfdIeBody` at `iIe`), part B with `ie` read from `SC - 1`.
`sr2lakrfdTop_meets` is `sr2lakrftTop_meets` without the argument `ie`; the cells `SC - 9 .. SC - 1`
must be free (they hold the layout's slack).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The top body. Locals `0..8` args, `9` results, `10 ie`. -/
def sr2lakrfdTopBody (x : Sr2lakrftTIx) (iIe : ℕ) : Stmt :=
  .call x.iA [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 8] 9 ;;
  .call iIe [v 8] 9 ;;
  .set 10 (.load (v 8 -' k 1)) ;;
  .call x.iB [v 0, v 1, v 2, v 6, v 10, v 7, v 8] 9 ;;
  .set 0 (v 9)

/-- Time of the top body. -/
def sr2lakrfdT (X : Sr2lakptExt) (Kn Kk Rr : ℕ) (lay : Sr2lakLay) (Rs : List Sr2IncRec)
    (Ab : List ℕ) (lTD : ℕ) (numR nP numJ G Xb Φl Y K tI : ℕ) : ℕ :=
  sr2lakrftAT X Kn Kk Rr lay Rs numR nP numJ G Xb +
    sr2lakrftBT Rs Ab lTD G lay.t (numR * nP) (numR * numJ) Φl Y K + tI + 200

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **The top body meets** its contract. -/
theorem sr2lakrfdTop_meets {lim : Limits} {P0 R : Program} {p d : ℕ} {x : Sr2lakrftTIx}
    {iIe iFx iEi : ℕ} {Bi mi GG DI RI QI : ℕ}
    {X : Sr2lakptExt} {T lay : Sr2lakLay} {M SM : ℕ} (hok : Sr2lagLayOK lay M)
    (φ : Sr2lakDig lay) (hT : Sr2lakptSameTy T lay)
    (hSM : ∀ j < lay.nTy, sr2lagNSeed (lay.tys j) + 2 ^ ((lay.tys j).ap + (lay.tys j).tp) ≤ SM)
    (hp : (P0 ++ R)[p]? = some (sr2lakrfdTopBody x iIe))
    (hIe : (P0 ++ R)[iIe]? = some (sr2lakrfdIeBody iFx))
    (hFx : (P0 ++ R)[iFx]? = some (sr2lakrfxBody iEi))
    (hEi : (P0 ++ R)[iEi]? = some (sr2lnkrexBody 5 2 x.ax.gx.gr.iDiv x.ax.gx.gr.iPow x.ax.gx.gr.iLog
      (sr2lakrfiE SM Bi mi GG)))
    (hA : (P0 ++ R)[x.iA]? = some (sr2lakrftABody x.ax))
    (hB : (P0 ++ R)[x.iB]? = some (sr2lakrftBBody x.bx))
    (hGb : (P0 ++ R)[x.ax.iG]? = some (sr2lakrftGBody x.ax.gx))
    (hGP : Sr2lakrftGProg (P0 ++ R) x.ax.gx SM T)
    (hcode : Sr2lakptCode (sr2lakptCCode X T) P0 x.ax.b) (hPts : Sr2lakptCoreSpec X)
    (hcp : (P0 ++ R)[x.ax.iCp]? = some sr2lkrfcBody)
    (hYb : (P0 ++ R)[x.ax.iY]? = some (sr2lakrftYBody x.ax.yx))
    (hYP : Sr2lakrftYProg (P0 ++ R) x.ax.yx (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM)
      (sr2lakrfyK0A lay SM) (sr2lakrfyAbA lay SM))
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) {μ : ℕ → ℤ} {POOL FR LAY SC DG DY Dp Kn Kk Rr Xb V Y K OUT : ℕ}
    {menu : List (List IncFactor × ℕ)}
    (hstd : Std lim) (hd : d + 15 < lim.depth)
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hlay : Seg μ LAY (sr2lakqLay lay))
    (hPOOL : ∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ))
    (hLS : LAY + (28 + 18 * lay.nB) ≤ SC) (hFS : FR + sr2lagND lay ≤ SC)
    (hPS : POOL + numJ ≤ SC) (hnB : 1 ≤ lay.nB)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (hJT : lay.JT ≤ lay.dX + lay.SP)
    (hKn : ∀ j < lay.nTy, (lay.tys j).nO ≤ Kn)
    (hKk : ∀ j < lay.nTy, 2 ^ ((lay.tys j).ap + (lay.tys j).tp) ≤ Kk)
    (hrad : sr2lagRad lay ≤ Rr)
    (hDG : 40 ≤ DG) (hDG1 : 5 + sr2lnkrexDep (sr2lakrfgERC SM lay) ≤ DG)
    (hDG3 : 5 + sr2lnkrexDep sr2lakrfyEGrc ≤ DG)
    (hspG : sr2lakrftO SC lay + DG ≤ lim.space)
    (hnnB : lay.nB * (lay.nB + 1) ≤ lim.space)
    (hW1 : ((lim.space + (lay.nTy + 1) * SM + 2 * Rr : ℕ) : ℤ) ≤ lim.word)
    (hW2 : ((sr2lakrftGB lim.space (lay.nTy * SM + lay.nB + lay.t) : ℕ) : ℤ) ≤ lim.word)
    (hD0 : 5 + sr2lnkrexDep (sr2lakrfyE (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM)
      (sr2lakrfyK0A lay SM) (sr2lakrfyAbA lay SM) 0) ≤ DY)
    (hD1 : 5 + sr2lnkrexDep (sr2lakrfyE (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM)
      (sr2lakrfyK0A lay SM) (sr2lakrfyAbA lay SM) 1) ≤ DY)
    (hD2 : 5 + sr2lnkrexDep (sr2lakrfyE (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM)
      (sr2lakrfyK0A lay SM) (sr2lakrfyAbA lay SM) 2) ≤ DY)
    (hnP : numR * nP ≤ lim.space) (hnJ : numR * numJ ≤ lim.space)
    (htG : lay.t * (sr2lagGrp φ).length ≤ lim.space)
    (hV : (numR * nP ≤ V ∧ numR * numJ ≤ V ∧ lay.t * (sr2lagGrp φ).length ≤ V ∧
      lay.t * lay.nB * lay.nB ≤ V) ∧ (∀ g < (sr2lagGrp φ).length, sr2lakrfyGrc φ SM g ≤ V) ∧
      (∀ x < numR * nP * lay.nB, sr2lakrfyYbf lay φ nP x ≤ V) ∧
      (∀ x < numR * nP * lay.nB, sr2lakrfyKbf lay φ nP x ≤ V) ∧
      (∀ x ∈ sr2lakrfyAbA lay SM, x ≤ V) ∧ (sr2lakrfyAbA lay SM).length ≤ V ∧
      (∀ x ∈ sr2lakrfyY0A lay SM, x ≤ V) ∧ (sr2lakrfyY0A lay SM).length ≤ V ∧
      (∀ x ∈ sr2lakrfyK0A lay SM, x ≤ V) ∧ (sr2lakrfyK0A lay SM).length ≤ V)
    (hW : ((sr2lakrfyBw (sr2lakrfyRsA lay SM) lim.space V : ℕ) : ℤ) ≤ lim.word)
    (hXb : (∀ g < (sr2lagGrp φ).length, sr2lagKK φ g ≤ Xb) ∧ (sr2lakrfyAbA lay SM).length ≤ Xb ∧
      (sr2lakrfyY0A lay SM).length ≤ Xb ∧ (sr2lakrfyK0A lay SM).length ≤ Xb ∧
      (∀ x ∈ sr2lakrfyK0A lay SM, x ≤ Xb) ∧ (∀ x ∈ sr2lakrfyAbA lay SM, x ≤ Xb) ∧
      (∀ x < numR * nP * lay.nB, sr2lakrfyKbf lay φ nP x ≤ Xb))
    (hDK : ∀ k < 3, ∀ g < (sr2lagGrp φ).length,
      ((sr2lakrfyDv (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM) k (sr2lakrfyGrc φ SM g) ^
        sr2lagKK φ g : ℕ) : ℤ) ≤ lim.word)
    (hspY : sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay + DY ≤ lim.space)
    (hcells : sr2lakrftO SC lay + sr2lakptCCells X numR nP numJ lay ≤ lim.space)
    (hword : ((lim.space + sr2lakptCWord X numR nP numJ lay : ℕ) : ℤ) ≤ lim.word)
    (hPb : (P0 ++ R)[x.bx.iP]? = some (sr2lakrftPBody x.bx.px))
    (hPP : Sr2lakrftPProg (P0 ++ R) x.bx.px (sr2lakrfhTD lay M SM) (lay.nTy * SM)
      (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM))
    (hWr : (P0 ++ R)[x.bx.iW]? = some (sr2lkrfwBody x.bx.iC))
    (hC : (P0 ++ R)[x.bx.iC]? = some sr2lkrfcBody)
    (hDg : 5 + sr2lnkrexDep (sr2lakrfhEGd (sr2lakrfhTD lay M SM) (lay.nTy * SM)) ≤ Dp)
    (hDh : 5 + sr2lnkrexDep sr2lakrfhEHd ≤ Dp)
    (hDp : 5 + sr2lnkrexDep (sr2lakrfhEPhi (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM)) ≤ Dp)
    (hD6 : 6 ≤ Dp)
    (hPW : Sr2lakrftPW lim (sr2lagEnt lay M φ) lay.t (sr2lagLoc' lay φ)
      (sr2lagPts lay φ π : Sr2lakPts numR numJ nP) π
      (sr2lakrfhTD lay M SM) (lay.nTy * SM) (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM)
      (sr2lakrfyGrc φ SM) Y K)
    (hsp : sr2lakrftPEnd (sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) (sr2lagGrp φ).length (sr2lakrftF M φ numR π).Φ.length (numR * nP)
      (numR * numJ) + Dp ≤ lim.space)
    (ht : lay.t ≤ lim.space)
    (h9 : 9 ≤ SC)
    (hDi : 5 + sr2lnkrexDep (sr2lakrfiE SM Bi mi GG) ≤ DI)
    (hspi : sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay + DI ≤ lim.space)
    (hmi : 1 ≤ mi) (hSM1 : 1 ≤ SM)
    (hix : ∀ g < (sr2lagGrp φ).length,
      sr2lakrfyGrc φ SM g / SM * (Bi + 1) + sr2lagKK φ g < mi)
    (hgrc : ∀ g < (sr2lagGrp φ).length, sr2lakrfyGrc φ SM g ≤ RI)
    (hGG : (sr2lagGrp φ).length ≤ GG)
    (hQ : lim.space + SM + Bi + mi + GG + RI + 2 ≤ QI) (hNQ : sr2lakrfiN mi GG ≤ QI)
    (hQW : (QI : ℤ) ≤ lim.word)
    (hmenu : menu[sr2lakrfiIe mi GG Bi (sr2lagGrp φ).length (fun g => (sr2lagGTy φ g).1)
      (sr2lagKK φ)]? = some (sr2lagEnt lay M φ))
    (hOUT : sr2lkrfwEnd OUT numR numJ nP (sr2lakrftF M φ numR π).Φ.length + 6 ≤ SC) :
    Meets lim (P0 ++ R) p d [(numR : ℤ), (nP : ℤ), (numJ : ℤ), (POOL : ℤ), (FR : ℤ), (LAY : ℤ),
        (lay.t : ℤ), (OUT : ℤ), (SC : ℤ)] μ
      (sr2lakrfdT X Kn Kk Rr lay (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM)
        (sr2lakrfhTD lay M SM).length numR nP numJ (sr2lagGrp φ).length Xb
        (sr2lakrftF M φ numR π).Φ.length Y K (sr2lakrfdIeT (sr2lagGrp φ).length GG mi))
      (fun res μ' => sr2lakrftBPost M φ numR π menu OUT μ μ' res) := by
  refine Meets.of_body hp ?_
  unfold sr2lakrfdTopBody sr2lakrfdT
  have hseed := sr2lakrftG_seed hok φ hSM
  have HA := sr2lakrftA_meets (lim := lim) (P0 := P0) (R := R) (p := x.iA) (d := d + 1)
    (x := x.ax) hok φ hT hSM hA hGb hGP hcode hPts hcp hYb hYP π hstd (by omega) hdig hlay
    hPOOL hLS hFS hPS hnB hty hJT hKn hKk hrad hDG hDG1 hDG3 hspG hnnB hW1 hW2 hD0 hD1 hD2
    hnP hnJ htG hV hW hXb hDK hspY hcells hword
  light_call HA with r1 μ1 ⟨rfl, hmid, k1⟩
  have hGl := sr2lakrfg_run_G φ hseed
  have hGn : (sr2lagGrp φ).length ≤ lay.nB := by rw [← hGl]; exact sr2lakrfgr_G_le _ _
  have HI := sr2lakrfdIe_meets (lim := lim) (P := P0 ++ R) (p := iIe) (d := d + 1) (iFx := iFx)
    (iE := iEi) (iDiv := x.ax.gx.gr.iDiv) (iPow := x.ax.gx.gr.iPow) (iLog := x.ax.gx.gr.iLog)
    (SM := SM) (Bi := Bi) (mi := mi) (GG := GG) (D := DI) (R := RI) (Q := QI) (M := M) (φ := φ)
    (π := π) (μ := μ1) (SC := SC) hIe hFx hEi hGP.grP.div hGP.grP.pow hGP.grP.log h9 hmid hGn
    hDi hspi (by have := hPW.sw; exact this) (by omega) hmi hSM1 hix hgrc hGG hQ hNQ hQW
  light_call HI with r2 μ2 ⟨hie1, hmid2, k2⟩
  have hie2 : μ2 (((SC : ℤ) - 1).toNat) = ((sr2lakrfiIe mi GG Bi (sr2lagGrp φ).length
      (fun g => sr2lakrfyGrc φ SM g / SM) (sr2lagKK φ) : ℕ) : ℤ) := by
    rw [show ((SC : ℤ) - 1).toNat = SC - 1 by omega]; exact hie1
  have hie3 : menu[sr2lakrfiIe mi GG Bi (sr2lagGrp φ).length (fun g => sr2lakrfyGrc φ SM g / SM)
      (sr2lagKK φ)]? = some (sr2lagEnt lay M φ) := by
    rw [sr2lakrfi_ie_eq hok φ hseed]; exact hmenu
  have hOE : OUT + 18 ≤ SC := by unfold sr2lkrfwEnd at hOUT; omega
  have hsp' := hsp
  have HB := sr2lakrftB_meets (lim := lim) (Q := P0 ++ R) (p := x.iB) (d := d + 1) (Dp := Dp)
    (x := x.bx) hok φ hseed hB hPb hPP hWr hC π hmid2 hDg hDh hDp hD6 hPW hsp ht htG (by omega)
    hie3 hOUT
  have hSCs : SC + 25 ≤ lim.space := by
    have := hspG; unfold sr2lakrftO sr2lakrftGEnd at this; omega
  have hieW : ((sr2lakrfiIe mi GG Bi (sr2lagGrp φ).length (fun g => sr2lakrfyGrc φ SM g / SM)
      (sr2lagKK φ) : ℕ) : ℤ) ≤ lim.word := by
    have hsum := sr2lakrfi_sum_le (GG := GG) (m := mi) (B := Bi) (ty := fun g => sr2lakrfyGrc φ SM g / SM)
      (kk := sr2lagKK φ) (sr2lagGrp φ).length hGG hix
    have h2 : sr2lakrfiIe mi GG Bi (sr2lagGrp φ).length (fun g => sr2lakrfyGrc φ SM g / SM)
        (sr2lagKK φ) ≤ QI := le_trans (le_trans (Nat.le_add_right _ _) hsum) hNQ
    omega
  light_set ((sr2lakrfiIe mi GG Bi (sr2lagGrp φ).length (fun g => sr2lakrfyGrc φ SM g / SM)
    (sr2lagKK φ) : ℕ) : ℤ) using hie2
  light_call HB with r3 μ3 hbp
  obtain ⟨hr, hF, hdm, hk⟩ := hbp
  light_set r3 using hr
  show sr2lakrftBPost M φ numR π menu OUT μ μ3 r3
  exact ⟨hr, hF, hdm, fun a ha => (hk a ha).trans ((k2 a (by omega)).trans (k1 a (by omega)))⟩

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
# `sr2lake2_fr` (D): the entry wrapper (`ModSr2LayAffineKindRamFrDoneD`)

Prefix `sr2lakrfd`. Entry procedure `sr2lakrfdWBody` of the package (arguments of
`Sr2lakrfWFrame`: `sr2lcArgs ++ [FR, OUT] ++ es ++ [PARB]`): reads `nB = Σ ns_j` from the param
block, places the layout record at `LAY = PARB + np`, `SC = LAY + 37 + 18 nB`, calls the layout
writer, computes `t = max 1 (nB / K)` and calls the top body.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- `Σ_{j<q} mem[PB + 4 + j]` (the base `PB` is the local `pb`). -/
def sr2lakrfdSumE (pb : ℕ) : ℕ → Expr
  | 0 => k 0
  | q + 1 => sr2lakrfdSumE pb q +' .load (v pb +' k (4 + q))

theorem sr2lakrfdSumE_cost (pb q : ℕ) : (sr2lakrfdSumE pb q).cost = 5 * q + 1 := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [sr2lakrfdSumE, Expr.cost, ih]; omega

theorem sr2lakrfdSumE_gives {lim : Limits} {σ : State} {pb PB Wb : ℕ} {ns : ℕ → ℕ}
    (hpb : σ.loc pb = (PB : ℤ)) (hW : (Wb : ℤ) ≤ lim.word) :
    ∀ q, (∀ j < q, σ.mem (PB + 4 + j) = (ns j : ℤ)) → PB + 4 + q ≤ lim.space →
      (∑ j ∈ Finset.range q, ns j) + PB + 4 + q ≤ Wb →
      (sr2lakrfdSumE pb q).Gives lim σ (((∑ j ∈ Finset.range q, ns j : ℕ)) : ℤ)
  | 0, _, _, hw => by
    refine ⟨?_, ?_⟩
    · show ((0 : ℕ) : ℤ) ≤ lim.word
      simp at hw; omega
    · simp [sr2lakrfdSumE, Expr.val]
  | q + 1, hm, hs, hw => by
    have hsum := Finset.sum_range_succ ns q
    have hsumz : (((∑ j ∈ Finset.range (q + 1), ns j : ℕ)) : ℤ) =
        ((∑ j ∈ Finset.range q, ns j : ℕ) : ℤ) + (ns q : ℤ) := by rw [hsum, Nat.cast_add]
    have ih := sr2lakrfdSumE_gives hpb hW q (fun j hj => hm j (by omega)) (by omega)
      (by omega)
    have hq : σ.mem (PB + 4 + q) = (ns q : ℤ) := hm q (by omega)
    have hv : (sr2lakrfdSumE pb q).val σ = ((∑ j ∈ Finset.range q, ns j : ℕ) : ℤ) := ih.2
    have hadr : ((v pb +' k (4 + q) : Expr)).val σ = ((PB + 4 + q : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, hpb]; omega
    have hld : (Expr.load (v pb +' k (4 + q))).val σ = (ns q : ℤ) := by
      show σ.mem (((v pb +' k (4 + q) : Expr)).val σ).toNat = _
      rw [hadr, Int.toNat_natCast]; exact hq
    refine ⟨?_, ?_⟩
    · show (sr2lakrfdSumE pb q).Safe lim σ ∧ (Expr.load (v pb +' k (4 + q))).Safe lim σ ∧
        |Op.add.eval ((sr2lakrfdSumE pb q).val σ) ((Expr.load (v pb +' k (4 + q))).val σ)| ≤
          lim.word
      refine ⟨ih.1, ⟨⟨trivial, ?_, ?_⟩, ?_⟩, ?_⟩
      · show (((4 + q : ℕ) : ℤ)) ≤ lim.word
        omega
      · show |Op.add.eval ((v pb : Expr).val σ) ((k (4 + q) : Expr).val σ)| ≤ lim.word
        simp [Expr.val, Op.eval, hpb]; rw [abs_le]; omega
      · show lim.Addr ((v pb +' k (4 + q) : Expr).val σ)
        rw [hadr]; constructor <;> omega
      · rw [hv, hld]; simp only [Op.eval]; rw [abs_le]; omega
    · show Op.add.eval ((sr2lakrfdSumE pb q).val σ) ((Expr.load (v pb +' k (4 + q))).val σ) = _
      rw [hv, hld]; simp only [Op.eval]; rw [hsumz]


theorem sr2lakrfd_sl_ne (l : List ℤ) (x : ℕ) (z : ℤ) (y : ℕ) (h : y ≠ x) :
    (setLocal l x z)[y]?.getD 0 = l[y]?.getD 0 := by
  simpa [frame, h] using frame_setLocal l x z y

theorem sr2lakrfd_sl_lo (l : List ℤ) (x : ℕ) (z : ℤ) (y : ℕ) (hy : y < 17) (hx : 17 ≤ x) :
    (setLocal l x z)[y]?.getD 0 = l[y]?.getD 0 :=
  sr2lakrfd_sl_ne l x z y (by omega)

theorem sr2lakrfd_sl_eq (l : List ℤ) (x : ℕ) (z : ℤ) : (setLocal l x z)[x]?.getD 0 = z := by
  simpa [frame] using frame_setLocal l x z x

/-- The entry wrapper; `m = |es|`, `nb` the number of types, `np` the param block length, `K` the
repetition constant. Locals `17 + m ..` are its own. -/
def sr2lakrfdWBody (m nb np K iL iDiv iTop : ℕ) : Stmt :=
  .set 2 (v (16 + m)) ;;
  .set 4 (sr2lakrfdSumE 2 nb) ;;
  .set 5 (v 2 +' k np) ;;
  .set 6 (v 5 +' k 37 +' k 18 *' v 4) ;;
  .call iL [v 2 +' k 4, v 5, v 6] 7 ;;
  .call iDiv [v 4, k K] 8 ;;
  .ite (v 8 <' k 1) (.set 9 (k 1)) (.set 9 (v 8)) ;;
  .call iTop [v 1, v 11, v 3, v 12, v 14, v 5, v 9, v 15, v 6] 10 ;;
  .set 0 (v 10)

/-- Time of the wrapper. -/
def sr2lakrfdWT (nb nB K TL TT : ℕ) : ℕ := 5 * nb + TL + srDivNatSteps nB K + TT + 300

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **The wrapper meets**, given the contracts of the layout writer (`hLW`) and of the top body
(`hTop`, for every memory that holds the layout record and keeps the cells below `LAY`). -/
theorem sr2lakrfdW_meets {lim : Limits} {P : Program} {p d m nb np K iL iDiv iTop : ℕ}
    {args : List ℤ} {μ : ℕ → ℤ} {PARB LAY SC nB t : ℕ} {ns : ℕ → ℕ} {TL TT : ℕ}
    {numR nP numJ POOL FR OUT : ℕ} {lay : Sr2lakLay}
    {PT : (ℕ → ℤ) → ℤ → (ℕ → ℤ) → Prop}
    (hp : P[p]? = some (sr2lakrfdWBody m nb np K iL iDiv iTop))
    (hdiv : P[iDiv]? = some srDivNatBody)
    (hlen : args.length = 17 + m)
    (h1 : args.getD 1 0 = (numR : ℤ)) (h3 : args.getD 3 0 = (numJ : ℤ))
    (h11 : args.getD 11 0 = (nP : ℤ)) (h12 : args.getD 12 0 = (POOL : ℤ))
    (h14 : args.getD 14 0 = (FR : ℤ)) (h15 : args.getD 15 0 = (OUT : ℤ))
    (hPB : args.getD (16 + m) 0 = (PARB : ℤ))
    (hns : ∀ j < nb, μ (PARB + 4 + j) = (ns j : ℤ)) (hnB : ∑ j ∈ Finset.range nb, ns j = nB)
    (hK : 1 ≤ K) (hKw : ((K + 1 + lim.space : ℕ) : ℤ) ≤ lim.word) (hlay : lay.nB = nB) (ht : lay.t = max 1 (nB / K))
    (hLAY : LAY = PARB + np) (hSC : SC = LAY + 37 + 18 * nB)
    (hsp : SC ≤ lim.space) (hsw : ((lim.space + nB : ℕ) : ℤ) ≤ lim.word) (hPBs : PARB + 4 + nb ≤ lim.space)
    (hd : d + 1 < lim.depth)
    (hLW : Meets lim P iL (d + 1) [((PARB + 4 : ℕ) : ℤ), (LAY : ℤ), (SC : ℤ)] μ TL
      (fun _ μ' => Seg μ' LAY (sr2lakqLay lay) ∧ ∀ a < LAY, μ' a = μ a))
    (hTop : ∀ μ1 : ℕ → ℤ, Seg μ1 LAY (sr2lakqLay lay) → (∀ a < LAY, μ1 a = μ a) →
      Meets lim P iTop (d + 1) [(numR : ℤ), (nP : ℤ), (numJ : ℤ), (POOL : ℤ), (FR : ℤ), (LAY : ℤ),
        (lay.t : ℤ), (OUT : ℤ), (SC : ℤ)] μ1 TT (PT μ1)) :
    Meets lim P p d args μ (sr2lakrfdWT nb nB K TL TT)
      (fun res μ' => ∃ μ1, Seg μ1 LAY (sr2lakqLay lay) ∧ (∀ a < LAY, μ1 a = μ a) ∧
        PT μ1 res μ') := by
  refine Meets.of_body hp ?_
  unfold sr2lakrfdWBody sr2lakrfdWT
  have hPBv : args[16 + m]?.getD 0 = (PARB : ℤ) := by
    simpa [List.getD_eq_getElem?_getD] using hPB
  have hsw1 : (lim.space : ℤ) ≤ lim.word := by omega
  light_set (PARB : ℤ) using hPBv
  have hsum := sr2lakrfdSumE_gives (lim := lim) (σ := ⟨frame (setLocal args 2 (PARB : ℤ)), μ⟩)
    (pb := 2) (PB := PARB) (Wb := lim.space + nB) (ns := ns)
    (by simpa [frame] using sr2lakrfd_sl_eq args 2 (PARB : ℤ)) (by omega) nb hns hPBs
    (by rw [hnB]; omega)
  have hco := sr2lakrfdSumE_cost 2 nb
  rw [hnB] at hsum
  have hdv : srDivNatSteps nB K = 30 * (nB / K) + 35 := rfl
  refine Ends.setToThen (nB : ℤ) ?_ hsum (by simp only [Expr.cost, hco]; omega)
  light_set ((LAY : ℕ) : ℤ) using sr2lakrfd_sl_lo, sr2lakrfd_sl_ne, sr2lakrfd_sl_eq, hPBv, hLAY, hSC
  light_set ((SC : ℕ) : ℤ) using sr2lakrfd_sl_lo, sr2lakrfd_sl_ne, sr2lakrfd_sl_eq, hPBv, hLAY, hSC
  light_call hLW using sr2lakrfd_sl_lo, sr2lakrfd_sl_ne, sr2lakrfd_sl_eq, hPBv, hLAY, hSC with r1 μ1 ⟨hseg, hkeep⟩
  have hw1 : ((nB + K + 1 : ℕ) : ℤ) ≤ lim.word := by
    have : nB ≤ SC := by omega
    omega
  light_call (srDivNat_meets (d := d + 1) (p := iDiv) (a := nB) (b := K) (μ := μ1) hdiv hK hw1)
    using sr2lakrfd_sl_lo, sr2lakrfd_sl_ne, sr2lakrfd_sl_eq, hPBv, hLAY, hSC with r2 μ2 ⟨hμ2, hr2⟩
  subst hμ2
  have a1 : args[1]?.getD 0 = (numR : ℤ) := by simpa [List.getD_eq_getElem?_getD] using h1
  have a3 : args[3]?.getD 0 = (numJ : ℤ) := by simpa [List.getD_eq_getElem?_getD] using h3
  have a11 : args[11]?.getD 0 = (nP : ℤ) := by simpa [List.getD_eq_getElem?_getD] using h11
  have a12 : args[12]?.getD 0 = (POOL : ℤ) := by simpa [List.getD_eq_getElem?_getD] using h12
  have a14 : args[14]?.getD 0 = (FR : ℤ) := by simpa [List.getD_eq_getElem?_getD] using h14
  have a15 : args[15]?.getD 0 = (OUT : ℤ) := by simpa [List.getD_eq_getElem?_getD] using h15
  have hHT := hTop μ2 hseg hkeep
  generalize nB / K = q at hr2 ht
  light_if h1 h2 : ((q : ℕ) : ℤ) < 1 using sr2lakrfd_sl_lo, sr2lakrfd_sl_ne, sr2lakrfd_sl_eq, hPBv, hLAY, hSC, hr2, a1, a3, a11, a12, a14, a15
  · have ht1 : lay.t = 1 := by rw [ht]; omega
    rw [ht1] at hHT
    light_set (1 : ℤ) using sr2lakrfd_sl_lo, sr2lakrfd_sl_ne, sr2lakrfd_sl_eq, hPBv, hLAY, hSC, hr2
    light_call hHT using sr2lakrfd_sl_lo, sr2lakrfd_sl_ne, sr2lakrfd_sl_eq, hPBv, hLAY, hSC, hr2, a1, a3, a11, a12, a14, a15 with r3 μ3 hP
    light_set r3 using sr2lakrfd_sl_lo, sr2lakrfd_sl_ne, sr2lakrfd_sl_eq, hPBv, hLAY, hSC, hr2
    exact ⟨μ2, hseg, hkeep, by simpa [frame, sr2lakrfd_sl_eq] using hP⟩
  · have ht1 : lay.t = q := by rw [ht]; omega
    rw [ht1] at hHT
    light_set ((q : ℕ) : ℤ) using sr2lakrfd_sl_lo, sr2lakrfd_sl_ne, sr2lakrfd_sl_eq, hPBv, hLAY, hSC, hr2
    light_call hHT using sr2lakrfd_sl_lo, sr2lakrfd_sl_ne, sr2lakrfd_sl_eq, hPBv, hLAY, hSC, hr2, a1, a3, a11, a12, a14, a15 with r3 μ3 hP
    light_set r3 using sr2lakrfd_sl_lo, sr2lakrfd_sl_ne, sr2lakrfd_sl_eq, hPBv, hLAY, hSC, hr2
    exact ⟨μ2, hseg, hkeep, by simpa [frame, sr2lakrfd_sl_eq] using hP⟩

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
# `sr2lake2_fr` (D): the code list and its program facts (`ModSr2LayAffineKindRamFrDoneE`)

Prefix `sr2lakrfd`. `sr2lakrfdCode … b` = `[W, Top] ++ sr2lakrfdRest ++ QL ++ sr2lakptCCode X T b'`
with `QL = Lc (b + 54)` the layout-writer code and `b' = b + 54 + |QL|`. `sr2lakrfd_glue` turns
"the program holds the code at `b`" into every program hypothesis of `sr2lakrfdW_meets` and
`sr2lakrfdTop_meets`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The core base. -/
def sr2lakrfdB' (Lc : ℕ → List Stmt) (b : ℕ) : ℕ := b + 54 + (Lc (b + 54)).length

/-- **The code** of the wFrame consumer at `b`. -/
def sr2lakrfdCode (m nb np K SM M Bi mi GG : ℕ) (T : Sr2lakLay) (X : Sr2lakptExt)
    (Lc : ℕ → List Stmt) (b : ℕ) : List Stmt :=
  [sr2lakrfdWBody m nb np K (b + 54) (b + 20) (b + 1),
    sr2lakrfdTopBody (sr2lakrfdIx b (sr2lakrfdB' Lc b)) (b + 53)] ++
    sr2lakrfdRest SM M Bi mi GG T b (sr2lakrfdB' Lc b) ++ Lc (b + 54) ++
    sr2lakptCCode X T (sr2lakrfdB' Lc b)

section Glue

variable {m nb np K SM M Bi mi GG : ℕ} {T : Sr2lakLay} {X : Sr2lakptExt} {Lc : ℕ → List Stmt}
  {b : ℕ} {P : Program}

theorem sr2lakrfd_idx_rest {α : Type*} (a c : α) (R L C : List α) (k : ℕ) (hk : k < R.length) :
    (a :: c :: (R ++ L ++ C))[k + 2]? = R[k]? := by
  simp only [List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega : k < (R ++ L).length),
    List.getElem?_append_left hk]

theorem sr2lakrfd_idx_L {α : Type*} (a c : α) (R L C : List α) (j : ℕ) (hj : j < L.length) :
    (a :: c :: (R ++ L ++ C))[R.length + j + 2]? = L[j]? := by
  simp only [List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simp; omega : R.length + j < (R ++ L).length),
    List.getElem?_append_right (by omega), show R.length + j - R.length = j by omega]

theorem sr2lakrfd_idx_C {α : Type*} (a c : α) (R L C : List α) (i : ℕ) :
    (a :: c :: (R ++ L ++ C))[R.length + L.length + i + 2]? = C[i]? := by
  simp only [List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_append]
  rw [show R.length + L.length + i - (R.length + L.length) = i by omega]

theorem sr2lakrfd_code_eq (m nb np K SM M Bi mi GG : ℕ) (T : Sr2lakLay) (X : Sr2lakptExt)
    (Lc : ℕ → List Stmt) (b : ℕ) : sr2lakrfdCode m nb np K SM M Bi mi GG T X Lc b =
    sr2lakrfdWBody m nb np K (b + 54) (b + 20) (b + 1) ::
      sr2lakrfdTopBody (sr2lakrfdIx b (sr2lakrfdB' Lc b)) (b + 53) ::
        (sr2lakrfdRest SM M Bi mi GG T b (sr2lakrfdB' Lc b) ++ Lc (b + 54) ++
          sr2lakptCCode X T (sr2lakrfdB' Lc b)) := rfl

theorem sr2lakrfd_glue_get (hc : ∀ j < (sr2lakrfdCode m nb np K SM M Bi mi GG T X Lc b).length,
    P[b + j]? = (sr2lakrfdCode m nb np K SM M Bi mi GG T X Lc b)[j]?) :
    P[b]? = some (sr2lakrfdWBody m nb np K (b + 54) (b + 20) (b + 1)) ∧
    P[b + 1]? = some (sr2lakrfdTopBody (sr2lakrfdIx b (sr2lakrfdB' Lc b)) (b + 53)) ∧
    Sr2lakrfdAt P SM M Bi mi GG T b (sr2lakrfdB' Lc b) ∧
    (∀ j < (Lc (b + 54)).length, P[b + 54 + j]? = (Lc (b + 54))[j]?) ∧
    Sr2lakptCode (sr2lakptCCode X T) P (sr2lakrfdB' Lc b) := by
  have hr := sr2lakrfd_rest_len SM M Bi mi GG T b (sr2lakrfdB' Lc b)
  have e := sr2lakrfd_code_eq m nb np K SM M Bi mi GG T X Lc b
  have hlen : (sr2lakrfdCode m nb np K SM M Bi mi GG T X Lc b).length =
      54 + (Lc (b + 54)).length + (sr2lakptCCode X T (sr2lakrfdB' Lc b)).length := by
    rw [e]; simp only [List.length_append, List.length_cons, hr]; omega
  refine ⟨?_, ?_, fun k hk => ?_, fun j hj => ?_, fun i hi => ?_⟩
  · simpa [e] using hc 0 (by omega)
  · simpa [e] using hc 1 (by omega)
  · have h := hc (k + 2) (by omega)
    rw [show b + 2 + k = b + (k + 2) by omega, h, e, sr2lakrfd_idx_rest _ _ _ _ _ k hk,
      List.getElem?_eq_getElem hk]
  · have h := hc (j + 54) (by omega)
    rw [show b + 54 + j = b + (j + 54) by omega, h, e,
      show j + 54 = (sr2lakrfdRest SM M Bi mi GG T b (sr2lakrfdB' Lc b)).length + j + 2 by omega,
      sr2lakrfd_idx_L _ _ _ _ _ j hj]
  · have hi' : i < (sr2lakptCCode X T (sr2lakrfdB' Lc b)).length := hi
    have h := hc (i + 54 + (Lc (b + 54)).length) (by omega)
    have h2 : b + (i + 54 + (Lc (b + 54)).length) = sr2lakrfdB' Lc b + i := by
      unfold sr2lakrfdB'; omega
    rw [h2] at h
    show P[sr2lakrfdB' Lc b + i]? = some ((sr2lakptCCode X T (sr2lakrfdB' Lc b))[i])
    rw [h, e, show i + 54 + (Lc (b + 54)).length =
      (sr2lakrfdRest SM M Bi mi GG T b (sr2lakrfdB' Lc b)).length + (Lc (b + 54)).length + i + 2 by omega,
      sr2lakrfd_idx_C, List.getElem?_eq_getElem hi']

theorem sr2lakrfd_app {Q R : Program} {i : ℕ} {x : Stmt} (h : Q[i]? = some x) :
    (Q ++ R)[i]? = some x := by
  rw [List.getElem?_append_left (by
    by_contra hh; rw [List.getElem?_eq_none (by omega)] at h; exact absurd h (by simp))]
  exact h

theorem sr2lakrfd_at_app {R : Program} (h : Sr2lakrfdAt P SM M Bi mi GG T b b') :
    Sr2lakrfdAt (P ++ R) SM M Bi mi GG T b b' := fun k hk => sr2lakrfd_app (h k hk)

/-- **All program hypotheses of `sr2lakrfdTop_meets`** from the code at `b`. -/
theorem sr2lakrfd_top_progs {R : Program} (hA : Sr2lakrfdAt P SM M Bi mi GG T b b') :
    let x := sr2lakrfdIx b b'
    (P ++ R)[b + 1]? = (P ++ R)[b + 1]? ∧
    (P ++ R)[x.iA]? = some (sr2lakrftABody x.ax) ∧
    (P ++ R)[x.ax.iG]? = some (sr2lakrftGBody x.ax.gx) ∧
    Sr2lakrftGProg (P ++ R) x.ax.gx SM T ∧
    (P ++ R)[x.ax.iCp]? = some sr2lkrfcBody ∧
    (P ++ R)[x.ax.iY]? = some (sr2lakrftYBody x.ax.yx) ∧
    Sr2lakrftYProg (P ++ R) x.ax.yx (sr2lakrfyRsA T SM) (sr2lakrfyY0A T SM) (sr2lakrfyK0A T SM)
      (sr2lakrfyAbA T SM) ∧
    (P ++ R)[x.iB]? = some (sr2lakrftBBody x.bx) ∧
    (P ++ R)[x.bx.iP]? = some (sr2lakrftPBody x.bx.px) ∧
    Sr2lakrftPProg (P ++ R) x.bx.px (sr2lakrfhTD T M SM) (T.nTy * SM) (sr2lakrfyRsA T SM)
      (sr2lakrfyAbA T SM) ∧
    (P ++ R)[x.bx.iW]? = some (sr2lkrfwBody x.bx.iC) ∧
    (P ++ R)[x.bx.iC]? = some sr2lkrfcBody ∧
    (P ++ R)[b + 53]? = some (sr2lakrfdIeBody (b + 51)) ∧
    (P ++ R)[b + 51]? = some (sr2lakrfxBody (b + 52)) ∧
    (P ++ R)[b + 52]? = some (sr2lnkrexBody 5 2 x.ax.gx.gr.iDiv x.ax.gx.gr.iPow x.ax.gx.gr.iLog
      (sr2lakrfiE SM Bi mi GG)) := by
  have h := sr2lakrfd_at_app (R := R) hA
  refine ⟨rfl, sr2lakrfd_at h (k := 0) (by norm_num), sr2lakrfd_at h (k := 1) (by norm_num),
    sr2lakrfd_G h, sr2lakrfd_at h (k := 23) (by norm_num), sr2lakrfd_at h (k := 24) (by norm_num),
    sr2lakrfd_Y h, sr2lakrfd_at h (k := 35) (by norm_num), sr2lakrfd_at h (k := 36) (by norm_num),
    sr2lakrfd_P h, sr2lakrfd_at h (k := 48) (by norm_num), sr2lakrfd_at h (k := 23) (by norm_num),
    sr2lakrfd_at h (k := 51) (by norm_num), sr2lakrfd_at h (k := 49) (by norm_num),
    sr2lakrfd_at h (k := 50) (by norm_num)⟩

end Glue

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lake2_fr` (D): the index stage at the recipe (`ModSr2LayAffineKindRamFrDoneF`)

Prefix `sr2lakrfd`. For the affine recipe layout `sr2lakLay L n η N es`, the hypotheses
`hix`, `hGG`, `hmenu` of `sr2lakrfdTop_meets` with `mi = nb·(B+1)`, `GG = nb·H`, `Bi = B`
(`B = sr2lakB L n`, `H = sr2lakH L n`; all constants of `(L, n)`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Ie

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

include hk hL in
/-- **The index-stage hypotheses at the recipe.** -/
theorem sr2lakrfd_ie_hyps (φ : Sr2lakDig (sr2lakLay L n η N es)) {SM : ℕ}
    (hok : Sr2lagLayOK (sr2lakLay L n η N es) (sr2lakM L))
    (hSM : ∀ β < (sr2lakLay L n η N es).nB, sr2lagSeedCode φ β < SM) :
    (∀ g < (sr2lagGrp φ).length, sr2lakrfyGrc φ SM g / SM * (sr2lakB L n + 1) + sr2lagKK φ g <
      L.nb * (sr2lakB L n + 1)) ∧
    (sr2lagGrp φ).length ≤ L.nb * sr2lakH L n ∧
    (sr2lakMenu L n)[sr2lakrfiIe (L.nb * (sr2lakB L n + 1)) (L.nb * sr2lakH L n) (sr2lakB L n)
      (sr2lagGrp φ).length (fun g => (sr2lagGTy φ g).1) (sr2lagKK φ)]? =
      some (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ) := by
  refine ⟨fun g hg => ?_, sr2lakzm_grp_le hk hL n η N es φ, sr2lakrfi_menu hk hL n η N es φ⟩
  rw [sr2lakrfi_grc_div hok φ hSM hg]
  have h1 := sr2lakzm_gty_lt hk hL n η N es φ hg
  have h2 := sr2lakzm_kk_le n η N es φ g
  calc (sr2lagGTy φ g).1 * (sr2lakB L n + 1) + sr2lagKK φ g
      < (sr2lagGTy φ g).1 * (sr2lakB L n + 1) + (sr2lakB L n + 1) := by omega
    _ = ((sr2lagGTy φ g).1 + 1) * (sr2lakB L n + 1) := by ring
    _ ≤ L.nb * (sr2lakB L n + 1) := Nat.mul_le_mul_right _ h1

end Ie


/-! ## The seed modulus -/

/-- The seed modulus `SM` (a constant of `(L, n)`): the sum over the types, plus one. -/
noncomputable def sr2lakrfdSM (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  (∑ j ∈ range L.nb, (sr2lagNSeed (sr2lakTys L n j) + 2 ^ ((sr2lakTys L n j).ap + (sr2lakTys L n j).tp))) + 1

theorem sr2lakrfd_SM_ge (L : Sr2LaySpec) (n : ℕ) {j : ℕ} (hj : j < L.nb) :
    sr2lagNSeed (sr2lakTys L n j) + 2 ^ ((sr2lakTys L n j).ap + (sr2lakTys L n j).tp) ≤
      sr2lakrfdSM L n := by
  unfold sr2lakrfdSM
  have := single_le_sum (f := fun j => sr2lagNSeed (sr2lakTys L n j) +
    2 ^ ((sr2lakTys L n j).ap + (sr2lakTys L n j).tp)) (fun _ _ => Nat.zero_le _) (mem_range.2 hj)
  omega

/-- `hSM` of the layout theorems at the recipe layout. -/
theorem sr2lakrfd_hSM (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    ∀ j < (sr2lakLay L n η N es).nTy,
      sr2lagNSeed ((sr2lakLay L n η N es).tys j) +
        2 ^ (((sr2lakLay L n η N es).tys j).ap + ((sr2lakLay L n η N es).tys j).tp) ≤
        sr2lakrfdSM L n :=
  fun j hj => sr2lakrfd_SM_ge L n (by simpa [sr2lakLay] using hj)


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lake2_fr` (D): the numeric bundle and the frame contract (`ModSr2LayAffineKindRamFrDoneG1`)

Prefix `sr2lakrfdG`. `Sr2lakrfdNum` is the list of all numeric / space hypotheses of
`sr2lakrfdTop_meets` (no program hypotheses), at the limits `lim` (the restricted space).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The numeric hypotheses of the top body** (all of `sr2lakrfdTop_meets` that are not program,
layout-validity or digit facts). -/
structure Sr2lakrfdNum (lim : Limits) (d : ℕ) (X : Sr2lakptExt) (lay : Sr2lakLay) (M SM : ℕ)
    (φ : Sr2lakDig lay) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (menu : List (List IncFactor × ℕ))
    (POOL FR LAY SC DG DY Dp Kn Kk Rr Xb V Y K OUT Bi mi GG DI RI QI : ℕ) : Prop where
  hd : d + 15 < lim.depth
  hLS : LAY + (28 + 18 * lay.nB) ≤ SC
  hFS : FR + sr2lagND lay ≤ SC
  hPS : POOL + numJ ≤ SC
  hnB : 1 ≤ lay.nB
  hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy
  hJT : lay.JT ≤ lay.dX + lay.SP
  hKn : ∀ j < lay.nTy, (lay.tys j).nO ≤ Kn
  hKk : ∀ j < lay.nTy, 2 ^ ((lay.tys j).ap + (lay.tys j).tp) ≤ Kk
  hrad : sr2lagRad lay ≤ Rr
  hDG : 40 ≤ DG
  hDG1 : 5 + sr2lnkrexDep (sr2lakrfgERC SM lay) ≤ DG
  hDG3 : 5 + sr2lnkrexDep sr2lakrfyEGrc ≤ DG
  hspG : sr2lakrftO SC lay + DG ≤ lim.space
  hnnB : lay.nB * (lay.nB + 1) ≤ lim.space
  hW1 : ((lim.space + (lay.nTy + 1) * SM + 2 * Rr : ℕ) : ℤ) ≤ lim.word
  hW2 : ((sr2lakrftGB lim.space (lay.nTy * SM + lay.nB + lay.t) : ℕ) : ℤ) ≤ lim.word
  hD0 : 5 + sr2lnkrexDep (sr2lakrfyE (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM)
    (sr2lakrfyK0A lay SM) (sr2lakrfyAbA lay SM) 0) ≤ DY
  hD1 : 5 + sr2lnkrexDep (sr2lakrfyE (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM)
    (sr2lakrfyK0A lay SM) (sr2lakrfyAbA lay SM) 1) ≤ DY
  hD2 : 5 + sr2lnkrexDep (sr2lakrfyE (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM)
    (sr2lakrfyK0A lay SM) (sr2lakrfyAbA lay SM) 2) ≤ DY
  hnP : numR * nP ≤ lim.space
  hnJ : numR * numJ ≤ lim.space
  htG : lay.t * (sr2lagGrp φ).length ≤ lim.space
  hV : (numR * nP ≤ V ∧ numR * numJ ≤ V ∧ lay.t * (sr2lagGrp φ).length ≤ V ∧
    lay.t * lay.nB * lay.nB ≤ V) ∧ (∀ g < (sr2lagGrp φ).length, sr2lakrfyGrc φ SM g ≤ V) ∧
    (∀ x < numR * nP * lay.nB, sr2lakrfyYbf lay φ nP x ≤ V) ∧
    (∀ x < numR * nP * lay.nB, sr2lakrfyKbf lay φ nP x ≤ V) ∧
    (∀ x ∈ sr2lakrfyAbA lay SM, x ≤ V) ∧ (sr2lakrfyAbA lay SM).length ≤ V ∧
    (∀ x ∈ sr2lakrfyY0A lay SM, x ≤ V) ∧ (sr2lakrfyY0A lay SM).length ≤ V ∧
    (∀ x ∈ sr2lakrfyK0A lay SM, x ≤ V) ∧ (sr2lakrfyK0A lay SM).length ≤ V
  hW : ((sr2lakrfyBw (sr2lakrfyRsA lay SM) lim.space V : ℕ) : ℤ) ≤ lim.word
  hXb : (∀ g < (sr2lagGrp φ).length, sr2lagKK φ g ≤ Xb) ∧ (sr2lakrfyAbA lay SM).length ≤ Xb ∧
    (sr2lakrfyY0A lay SM).length ≤ Xb ∧ (sr2lakrfyK0A lay SM).length ≤ Xb ∧
    (∀ x ∈ sr2lakrfyK0A lay SM, x ≤ Xb) ∧ (∀ x ∈ sr2lakrfyAbA lay SM, x ≤ Xb) ∧
    (∀ x < numR * nP * lay.nB, sr2lakrfyKbf lay φ nP x ≤ Xb)
  hDK : ∀ k < 3, ∀ g < (sr2lagGrp φ).length,
    ((sr2lakrfyDv (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM) k (sr2lakrfyGrc φ SM g) ^
    sr2lagKK φ g : ℕ) : ℤ) ≤ lim.word
  hspY : sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay + DY ≤ lim.space
  hcells : sr2lakrftO SC lay + sr2lakptCCells X numR nP numJ lay ≤ lim.space
  hword : ((lim.space + sr2lakptCWord X numR nP numJ lay : ℕ) : ℤ) ≤ lim.word
  hDg : 5 + sr2lnkrexDep (sr2lakrfhEGd (sr2lakrfhTD lay M SM) (lay.nTy * SM)) ≤ Dp
  hDh : 5 + sr2lnkrexDep sr2lakrfhEHd ≤ Dp
  hDp : 5 + sr2lnkrexDep (sr2lakrfhEPhi (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM)) ≤ Dp
  hD6 : 6 ≤ Dp
  hPW : Sr2lakrftPW lim (sr2lagEnt lay M φ) lay.t (sr2lagLoc' lay φ)
    (sr2lagPts lay φ π : Sr2lakPts numR numJ nP) π
    (sr2lakrfhTD lay M SM) (lay.nTy * SM) (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM)
    (sr2lakrfyGrc φ SM) Y K
  hsp : sr2lakrftPEnd (sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) (sr2lagGrp φ).length (sr2lakrftF M φ numR π).Φ.length (numR * nP)
    (numR * numJ) + Dp ≤ lim.space
  ht : lay.t ≤ lim.space
  h9 : 9 ≤ SC
  hDi : 5 + sr2lnkrexDep (sr2lakrfiE SM Bi mi GG) ≤ DI
  hspi : sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay + DI ≤ lim.space
  hmi : 1 ≤ mi
  hSM1 : 1 ≤ SM
  hix : ∀ g < (sr2lagGrp φ).length,
    sr2lakrfyGrc φ SM g / SM * (Bi + 1) + sr2lagKK φ g < mi
  hgrc : ∀ g < (sr2lagGrp φ).length, sr2lakrfyGrc φ SM g ≤ RI
  hGG : (sr2lagGrp φ).length ≤ GG
  hQ : lim.space + SM + Bi + mi + GG + RI + 2 ≤ QI
  hNQ : sr2lakrfiN mi GG ≤ QI
  hQW : (QI : ℤ) ≤ lim.word
  hmenu : menu[sr2lakrfiIe mi GG Bi (sr2lagGrp φ).length (fun g => (sr2lagGTy φ g).1)
    (sr2lagKK φ)]? = some (sr2lagEnt lay M φ)
  hOUT : sr2lkrfwEnd OUT numR numJ nP (sr2lakrftF M φ numR π).Φ.length + 6 ≤ SC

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
# W16(a) affine kind, piece C sizes: block sums over the refined groups
(`ModSr2LayAffineKindRecipeSzGrp`)

Prefix `sr2lakzg`.
* `sr2lakzg_grp_sum` (any layout): `Σ_g n_g F(type g) = Σ_β F(type β)`.
* `sr2lakzg_blk_le` (any layout): `Σ_β F(type β) ≤ t · Σ_g k_g F(type g)` (`n_g ≤ t k_g`).
* `sr2lakzg_blk_sum` (recipe layout): `Σ_β F(type β) = Σ_j ns_j F(j)`.
* `sr2lakzg_dims` (recipe layout): the entry dimensions are `2^{Σ_g k_g e(type g)}` with the
  per-block exponents `e = sr2lakstEx` (`sr2lakzgE`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

/-! ## 1. Generic group sums -/

section Gen

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- **Group sums**: `Σ_g n_g F((GTy g).1) = Σ_β F(blkTy β)`. -/
theorem sr2lakzg_grp_sum (F : ℕ → ℕ) :
    ∑ g ∈ range (sr2lagGrp φ).length, (sr2lagGBlks φ g).length * F (sr2lagGTy φ g).1 =
      ∑ β ∈ range lay.nB, F (lay.blkTy β) := by
  have hnd := sr2hpl_grp_nodup φ
  have hf : ∀ β ∈ range lay.nB, (sr2lagGrp φ).idxOf (sr2lagRef φ β) ∈
      range (sr2lagGrp φ).length := fun β hβ =>
    mem_range.2 (List.idxOf_lt_length_iff.2 ((sr2lag_mem_grp φ).2 ⟨β, mem_range.1 hβ, rfl⟩))
  rw [← Finset.sum_fiberwise_of_maps_to hf]
  refine sum_congr rfl fun g hg => ?_
  rw [mem_range] at hg
  have hgt : sr2lagGTy φ g = (sr2lagGrp φ)[g] := by
    simp only [sr2lagGTy, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg,
      Option.getD_some]
  have hiff : ∀ β, (sr2lagGrp φ).idxOf (sr2lagRef φ β) = g ↔ sr2lagRef φ β = sr2lagGTy φ g := by
    intro β
    rw [hgt]
    constructor
    · intro h
      have hmem : sr2lagRef φ β ∈ sr2lagGrp φ := by
        by_contra hc
        have := List.idxOf_eq_length hc
        omega
      subst h
      exact (List.getElem_idxOf (List.idxOf_lt_length_iff.2 hmem)).symm
    · intro h; rw [h, hnd.idxOf_getElem]
  have hval : ∀ β ∈ (range lay.nB).filter fun β => (sr2lagGrp φ).idxOf (sr2lagRef φ β) = g,
      F (lay.blkTy β) = F (sr2lagGTy φ g).1 := by
    intro β hβ
    rw [mem_filter] at hβ
    have := (hiff β).1 hβ.2
    show F (sr2lagRef φ β).1 = _
    rw [this]
  rw [sum_congr rfl hval, sum_const, smul_eq_mul]
  congr 1
  unfold sr2lagGBlks
  rw [sr2hpl_list_filter_len]
  congr 1
  exact filter_congr fun β _ => (hiff β).symm

/-- **Block sums are covered by the copies**: `Σ_β F(blkTy β) ≤ t Σ_g k_g F((GTy g).1)`. -/
theorem sr2lakzg_blk_le (ht : 0 < lay.t) (F : ℕ → ℕ) :
    ∑ β ∈ range lay.nB, F (lay.blkTy β) ≤
      lay.t * ∑ g ∈ range (sr2lagGrp φ).length, sr2lagKK φ g * F (sr2lagGTy φ g).1 := by
  rw [← sr2lakzg_grp_sum φ F, mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (sr2hpl_copies_bounds ht).1

end Gen

/-! ## 2. The recipe layout -/

section Recipe

variable (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- **Block sums of the recipe layout**: `Σ_β F(blkTy β) = Σ_j ns_j F(j)`. -/
theorem sr2lakzg_blk_sum (F : ℕ → ℕ) :
    ∑ β ∈ range (sr2lakLay L n η N es).nB, F ((sr2lakLay L n η N es).blkTy β) =
      ∑ j : Fin L.nb, sr2lakNs L n η N es j * F j.val := by
  show ∑ i ∈ range (sr2lakBlks L n η N es).length, F ((sr2lakBlks L n η N es).getD i 0) = _
  rw [sr2lakrt_range_getD F]
  unfold sr2lakBlks
  rw [List.map_flatMap, sr2lakrt_sum_flatMap]
  simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
  rw [Fin.sum_univ_def]

/-- The per-index block exponents `e(k)` (`0` past `nb`), for a field selector `sel`. -/
noncomputable def sr2lakzgE (sel : ShareDims → ℕ) (k : ℕ) : ℕ :=
  if h : k < L.nb then sel (sr2lakstEx L n ⟨k, h⟩) else 0

theorem sr2lakzg_list_sum (G : ℕ) (P : ℕ → Prop) (hP : ∀ g < G, P g) (f : ∀ g, P g → ℕ)
    (F : ℕ → ℕ) (hF : ∀ g (h : P g), f g h = F g) :
    ((List.range G).attach.map fun g => f g.1 (hP g.1 (List.mem_range.1 g.2))).sum =
      ∑ g ∈ range G, F g := by
  rw [← sr2hpl_list_sum_range]
  congr 1
  conv_rhs => rw [← List.attach_map_subtype_val (List.range G), List.map_map]
  exact List.map_congr_left fun g _ => hF _ _

variable {S : Sr2NodeSpec} {L} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)

include hk hL in
/-- **The entry dimensions** at `φ`: field `sel` of `incMixDims ent` is
`2^{Σ_g k_g e_sel((GTy g).1)}`, for each of the six fields. -/
theorem sr2lakzg_dims (φ : Sr2lakDig (sr2lakLay L n η N es)) :
    let d := incMixDims (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ).1
      (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ).2
    let X := fun sel : ShareDims → ℕ => ∑ g ∈ range (sr2lagGrp φ).length,
      sr2lagKK φ g * sr2lakzgE L n sel (sr2lagGTy φ g).1
    d.BC = 2 ^ X ShareDims.BC ∧ d.AB = 2 ^ X ShareDims.AB ∧ d.AC = 2 ^ X ShareDims.AC ∧
      d.ACU = 2 ^ X ShareDims.ACU ∧ d.ABU = 2 ^ X ShareDims.ABU ∧ d.CU = 2 ^ X ShareDims.CU := by
  intro d X
  have hent : sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ =
      (((List.range (sr2lagGrp φ).length).attach.map fun g =>
        ((⟨(sr2lagGTy φ g.1).1, sr2lakzm_gty_lt hk hL n η N es φ (List.mem_range.1 g.2)⟩ :
          Fin L.nb), sr2lagKK φ g.1)).map (sr2lakRFac L n), sr2lakM L) := by
    unfold sr2lagEnt
    congr 1
    rw [List.map_map]
    conv_lhs => rw [← List.attach_map_subtype_val (List.range (sr2lagGrp φ).length), List.map_map]
    refine List.map_congr_left fun g _ => ?_
    simp only [Function.comp_apply, sr2lakRFac]
    congr 1
    have hg := sr2lakzm_gty_lt hk hL n η N es φ (List.mem_range.1 g.2)
    show (sr2lakTys L n (sr2lagGTy φ g.1).1).fac = _
    unfold sr2lakTys; rw [dif_pos hg]
    exact sr2lakzm_fac hk hL n _
  have hd : d = incMixDims ((((List.range (sr2lagGrp φ).length).attach.map fun g =>
        ((⟨(sr2lagGTy φ g.1).1, sr2lakzm_gty_lt hk hL n η N es φ (List.mem_range.1 g.2)⟩ :
          Fin L.nb), sr2lagKK φ g.1))).map fun x => sr2itScale x.2 (sr2lakstTy L n x.1))
        (sr2lakM L) := by
    show incMixDims _ _ = _
    rw [hent]; rfl
  have hm := sr2lakst_mix_dims L n ((List.range (sr2lagGrp φ).length).attach.map fun g =>
        ((⟨(sr2lagGTy φ g.1).1, sr2lakzm_gty_lt hk hL n η N es φ (List.mem_range.1 g.2)⟩ :
          Fin L.nb), sr2lagKK φ g.1))
  have hs : ∀ sel : ShareDims → ℕ,
      (((List.range (sr2lagGrp φ).length).attach.map fun g =>
        ((⟨(sr2lagGTy φ g.1).1, sr2lakzm_gty_lt hk hL n η N es φ (List.mem_range.1 g.2)⟩ :
          Fin L.nb), sr2lagKK φ g.1)).map fun x => x.2 * sel (sr2lakstEx L n x.1)).sum = X sel := by
    intro sel
    rw [List.map_map]
    refine sr2lakzg_list_sum (sr2lagGrp φ).length (fun g => (sr2lagGTy φ g).1 < L.nb)
      (fun g hg => sr2lakzm_gty_lt hk hL n η N es φ hg)
      (fun g h => sr2lagKK φ g * sel (sr2lakstEx L n ⟨_, h⟩)) _ fun g h => ?_
    simp only [sr2lakzgE, dif_pos h]
  rw [hd]
  exact ⟨hm.1.trans (by rw [hs]), hm.2.1.trans (by rw [hs]), hm.2.2.1.trans (by rw [hs]),
    hm.2.2.2.1.trans (by rw [hs]), hm.2.2.2.2.1.trans (by rw [hs]),
    hm.2.2.2.2.2.trans (by rw [hs])⟩

end Recipe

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
# W16(a) affine kind, piece C sizes: `numI ≤ BC^t` (`ModSr2LayAffineKindRecipeSzBC`)

Prefix `sr2lakzc`.
* `sr2lakzc_content`: a per-type rate `ρ_j` (a ledger rate, `δ ≤ mix ρ`) whose `b_w`-multiple is
  at most the entry exponent `e_sel(j)` gives `N^{mix ρ + η} < 2^{t · Σ_g k_g e_sel(g)}`. This is
  the content argument: `Σ_j ns_j b_w ρ_j ≥ Lr mix ρ` (`sr2laksg_size_core`) and
  `Σ_β e(β) ≤ t Σ_g k_g e(g)` (`sr2lakzg_blk_le`).
* `sr2lakzc_numI`: `numI ≤ BC^t` at every digit vector, from `numI ≤ N^{A − X + η}`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

section Content

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  {n : ℕ} (hn : 0 < sr2lakNw L n) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
  (hdom : S.dom (es.map (srExchRate N)))

include hk hL hn hη hdom in
/-- **The content bound** for an entry field `sel`. -/
theorem sr2lakzc_content (sel : ShareDims → ℕ) (ρ : Fin L.nb → ℚ) (hρ0 : ∀ j, 0 ≤ ρ j)
    (hρ : ∀ j, ρ j ∈ sr2lakRatesOf (L.blk j))
    (hsel : ∀ j : Fin L.nb, (sr2lakBw L n : ℚ) * ρ j ≤ sr2lakzgE L n sel j.val)
    (hδ : sr2lnksDel L ≤ L.mix (es.map (srExchRate N)) ρ)
    (φ : Sr2lakDig (sr2lakLay L n η N es)) :
    srExpSizeExact N (L.mix (es.map (srExchRate N)) ρ + η) <
      2 ^ ((sr2lakLay L n η N es).t * ∑ g ∈ range (sr2lagGrp φ).length,
        sr2lagKK φ g * sr2lakzgE L n sel (sr2lagGTy φ g).1) := by
  set cnt : Fin L.nb → ℕ := fun j => sr2lakrW (sr2lakBw L n) (ρ j)
  have hc : ∀ j, (cnt j : ℚ) = sr2lakBp L (sr2lakNw L n) * ρ j := fun j =>
    sr2lakro_W hL n j (hρ j) (hρ0 j)
  have h1 := sr2laksg_size_core hk hL hn hη hdom cnt ρ hρ0 hc hδ
  refine lt_of_lt_of_le h1 (Nat.pow_le_pow_right two_pos ?_)
  have h2 : ∀ j : Fin L.nb, cnt j ≤ sr2lakzgE L n sel j.val := fun j => by
    have : ((cnt j : ℕ) : ℚ) ≤ sr2lakzgE L n sel j.val := by rw [hc j]; exact hsel j
    exact_mod_cast this
  calc ∑ j, sr2laksgNs L (sr2lakNw L n) η N es j * cnt j
      ≤ ∑ j : Fin L.nb, sr2lakNs L n η N es j * sr2lakzgE L n sel j.val :=
        sum_le_sum fun j _ => Nat.mul_le_mul_left _ (h2 j)
    _ = ∑ β ∈ range (sr2lakLay L n η N es).nB,
          sr2lakzgE L n sel ((sr2lakLay L n η N es).blkTy β) :=
        (sr2lakzg_blk_sum L n η N es _).symm
    _ ≤ _ := sr2lakzg_blk_le φ (sr2lakro_t_pos L n η N es) _

end Content

section NumI

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- The `BC` exponent of type `j` is `b′ (A − X)`. -/
theorem sr2lakzc_BC (j : Fin L.nb) :
    ((sr2lakzgE L n ShareDims.BC j.val : ℕ) : ℚ) =
      sr2lakBp L n * ((L.blk j).s.A - (L.blk j).s.X) := by
  have h := (sr2lakst_ex_rates hk hL n j).1
  have e : sr2lakzgE L n ShareDims.BC j.val = (sr2lakstEx L n j).BC := by
    unfold sr2lakzgE; rw [dif_pos j.isLt]
  rw [e, h]
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  congr 1
  simp only [sr2lakstE, hr]
  split_ifs <;> rfl

include hk hL in
/-- **`numI ≤ BC^t`** at every digit vector of the recipe layout. -/
theorem sr2lakzc_numI (hn : 0 < sr2lakNw L n) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) {numI : ℕ}
    (hI : numI ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A -
      (S.st (es.map (srExchRate N))).X + η))
    (φ : Sr2lakDig (sr2lakLay L n η N es)) :
    numI ≤ (incMixDims (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ).1
      (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ).2).BC ^ (sr2lakLay L n η N es).t := by
  set xs := es.map (srExchRate N)
  set ρ : Fin L.nb → ℚ := fun j => (L.blk j).s.A - (L.blk j).s.X
  have hρ0 : ∀ j, sr2LSlack ≤ ρ j := fun j => (sr2laksg_blk_rates hk hL j).2.2.1
  have hσ := sr2LSlack_pos
  have hmix : (S.st xs).A - (S.st xs).X = L.mix xs ρ := by
    rw [hL.st xs hdom]
    simp only [Sr2LaySpec.st, Sr2LaySpec.mix, ρ, mul_sub, Finset.sum_sub_distrib]
  have hδ : sr2lnksDel L ≤ L.mix xs ρ := by
    have h1 : sr2lnksDel L ≤ sr2LSlack := sr2lnksDel_le_slack L
    have hlam := hL.lam_nonneg xs hdom
    have hsum := hL.lam_sum xs hdom
    calc sr2lnksDel L = ∑ j, L.lam xs j * sr2lnksDel L := by rw [← sum_mul, hsum, one_mul]
      _ ≤ L.mix xs ρ := sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (h1.trans (hρ0 j)) (hlam j)
  have hρ : ∀ j, ρ j ∈ sr2lakRatesOf (L.blk j) := fun j => by
    obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
    exact sr2lak_affRate_mem hr (show (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).c ∈ _
      by simp [sr2lakAffRates])
  have hsel : ∀ j : Fin L.nb, (sr2lakBw L n : ℚ) * ρ j ≤ sr2lakzgE L n ShareDims.BC j.val := by
    intro j
    rw [sr2lakzc_BC hk hL n j]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast sr2lakBw_le L n)
      (by linarith [hρ0 j])
  have hc := sr2lakzc_content hk hL hn hη hdom ShareDims.BC ρ (fun j => by linarith [hρ0 j]) hρ
    hsel hδ φ
  obtain ⟨hBC, -⟩ := sr2lakzg_dims n η N es hk hL φ
  rw [hBC, ← pow_mul, mul_comm]
  rw [hmix] at hI
  exact hI.trans hc.le

end NumI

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
# W16(a) affine kind, piece C sizes: `nRP ≤ AC^t` (`ModSr2LayAffineKindRecipeSzRP`)

Prefix `sr2lakzr`.
* `sr2lakzr_gen` (any layout): from per-block bounds
  `2^{uT_β} 17^{rho_β} D_β ≤ 2^{E(type β)} 17^{dz(type β)}` (`D_β` = local orbit count at dense
  blocks, `1` otherwise), `dZ = Σ_β dz ≤ RHO` and `numR < tgtW`, the row-prefix range
  `nRP ≤ (2^{Σ_g k_g E(g)})^t`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

/-! ## 1. Generic layouts -/

section Gen

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2lakzr_NOrb_eq (β : ℕ) :
    sr2lagNOrb lay β = (univ.image (sr2lagLRepT (lay.ty β))).card := rfl

/-- **`nRP ≤ (2^{Σ_g k_g E(g)})^t`** from per-block bounds. -/
theorem sr2lakzr_gen {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (E dz : ℕ → ℕ)
    (ht : 0 < lay.t)
    (hdZ : lay.dZ = ∑ β ∈ range lay.nB, dz (lay.blkTy β)) (hrho : lay.dZ ≤ lay.RHO)
    (hblk : ∀ β < lay.nB, 2 ^ (lay.ty β).uT * 17 ^ (lay.ty β).rho *
        (if (lay.ty β).dense then sr2lagNOrb lay β else 1) ≤
      2 ^ E (lay.blkTy β) * 17 ^ dz (lay.blkTy β))
    (hR : numR < lay.tgtW) :
    (sr2lagPts (numR := numR) lay φ π).nRP ≤
      (2 ^ (∑ g ∈ range (sr2lagGrp φ).length, sr2lagKK φ g * E (sr2lagGTy φ g).1)) ^ lay.t := by
  show max 1 (sr2lagNInvT lay numR * sr2lagRKr lay) ≤ _
  refine max_le (Nat.one_le_pow _ _ (by positivity)) ?_
  have hdiv : numR / lay.tgtW = 0 := Nat.div_eq_of_lt hR
  unfold sr2lagNInvT sr2lagRKr
  rw [hdiv, zero_add, mul_one]
  set D : ℕ → ℕ := fun β => if (lay.ty β).dense then sr2lagNOrb lay β else 1 with hD
  have hprod := Finset.prod_le_prod' (s := range lay.nB) (fun β hβ => hblk β (mem_range.1 hβ))
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, ← hdZ] at hprod
  have eUT : lay.UT = ∑ β ∈ range lay.nB, (lay.ty β).uT := rfl
  have eRHO : lay.RHO = ∑ β ∈ range lay.nB, (lay.ty β).rho := rfl
  rw [← eUT, ← eRHO] at hprod
  have h17 : 17 ^ lay.RHO = 17 ^ (lay.RHO - lay.dZ) * 17 ^ lay.dZ := by
    rw [← pow_add, Nat.sub_add_cancel hrho]
  rw [h17] at hprod
  have hpos : 0 < 17 ^ lay.dZ := by positivity
  have hmain : 2 ^ lay.UT * (17 ^ (lay.RHO - lay.dZ) * ∏ β ∈ range lay.nB, D β) ≤
      2 ^ ∑ β ∈ range lay.nB, E (lay.blkTy β) := by
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc 2 ^ lay.UT * (17 ^ (lay.RHO - lay.dZ) * ∏ β ∈ range lay.nB, D β) * 17 ^ lay.dZ
        = 2 ^ lay.UT * (17 ^ (lay.RHO - lay.dZ) * 17 ^ lay.dZ) * ∏ β ∈ range lay.nB, D β := by
          ring
      _ ≤ _ := hprod
  refine hmain.trans ?_
  rw [← pow_mul, mul_comm _ lay.t]
  exact Nat.pow_le_pow_right two_pos (sr2lakzg_blk_le φ ht E)

end Gen

/-! ## 2. Per-block bounds of the recipe layout -/

theorem sr2lakzr_clog_le {x : ℕ} (hx : 1 ≤ x) : 17 ^ Nat.clog 17 x ≤ 17 * x := by
  rcases hx.eq_or_lt with rfl | hx1
  · simp
  · have h := Nat.pow_pred_clog_lt_self (b := 17) (by norm_num) hx1
    have hc : 0 < Nat.clog 17 x := Nat.clog_pos (by norm_num) hx1
    calc 17 ^ Nat.clog 17 x = 17 * 17 ^ (Nat.clog 17 x).pred := by
          rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hc]
      _ ≤ 17 * x := Nat.mul_le_mul_left _ h.le

section Blk

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

set_option maxHeartbeats 1000000 in
include hk hL in
/-- **Per-block row-prefix bound**: `2^{uT} 17^{rho} D ≤ 2^{e_AC} 17^{dZ}` and `dZ ≤ rho`, for
`8 ≤ b_w σ` and `13 ≤ (b′ − b_w) σ`. -/
theorem sr2lakzr_blk (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    (hsp : (13 : ℚ) ≤ ((sr2lakBp L n : ℚ) - sr2lakBw L n) * sr2LSlack) (j : Fin L.nb) :
    2 ^ (sr2lakTy L n j).uT * 17 ^ (sr2lakTy L n j).rho *
        (if (sr2lakTy L n j).dense then (univ.image (sr2lagLRepT (sr2lakTy L n j))).card
          else 1) ≤
      2 ^ (sr2lakstEx L n j).AC * 17 ^ sr2lakDZk L n j.val ∧
    sr2lakDZk L n j.val ≤ (sr2lakTy L n j).rho := by
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hAff := sr2la_affOK_of_blockOK (hL.blk j) hr
  have hσ := sr2LSlack_pos
  obtain ⟨-, huT, -⟩ := sr2lakrk_blkT hk hL n hbig j hr
  have hsec := (sr2lakrt_sec hk hL n j).1
  have htg : sr2lakoTgt (L.blk j) = (sr2LEvalF a pw.1).target + (sr2LEvalO a pw.1 pw.2).target := by
    unfold sr2lakoTgt; rw [hr]
  obtain ⟨-, -, eAC, -, -, -⟩ := sr2lakst_ex_rates hk hL n j
  unfold sr2lakstE at eAC
  rw [hr] at eAC
  have hDZ : sr2lakDZk L n j.val = sr2lakrDZ a (sr2lakBw L n) := by
    unfold sr2lakDZk; simp only [j.isLt, ↓reduceDIte, Fin.eta, hr]
  have hty : sr2lakTy L n j = sr2lakTyR (sr2lakTyA a (sr2lakBw L n) pw
      ((L.blk j).s.B - (L.blk j).w) (L.blk j).s.R
      (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense (sr2lakstTy L n j))
      (sr2lakM L) := by
    unfold sr2lakTy; rw [sr2lakro_ty0_eq n j hr]
  have hrhoE : (sr2lakTy L n j).rho = Nat.clog 17 (2 ^ sr2lakrW (sr2lakBw L n) a.rho) := by
    rw [hty]; rfl
  have hnO : (sr2lakTy L n j).nO = (sr2lakrMasks (sr2lakBw L n) a.O.sites).length := by
    rw [hty]; rfl
  set bw := sr2lakBw L n with hbw
  set bp : ℚ := (sr2lakBp L n : ℚ) with hbp
  have hb0 : (0 : ℚ) ≤ bw := Nat.cast_nonneg _
  have hmem : ∀ q ∈ sr2lakAffRates (L.blk j).s (L.blk j).w (L.blk j).d a pw, 0 ≤ q →
      ((sr2lakrW bw q : ℕ) : ℚ) = bw * q := fun q hq h0 => sr2lakrk_W hL n j hr hq h0
  have eRho := hmem a.rho (by simp [sr2lakAffRates]) (by linarith [hAff.rho_z, hAff.z_pos])
  have eZ := hmem a.z (by simp [sr2lakAffRates]) (by linarith [hAff.z_pos])
  have hWs : ∀ s ∈ a.O.sites, ((sr2lakrW bw s.2 : ℕ) : ℚ) = bw * s.2 := fun s hs =>
    hmem s.2 (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨s, hs, rfl⟩)))
      (sr2lakry_valid hAff.masksO s hs).2.2.le
  obtain ⟨eN, eS, eT, eM⟩ := sr2lakry_section (bw := bw) (sites := a.O.sites)
    (ws := a.O.weights) (ps := [pw.1, pw.2]) hAff.masksO hWs
  obtain ⟨-, -, eTgt, eFree⟩ := sr2lakry_eval a.O.sites a.O.weights [pw.1, pw.2]
  change ((sr2lakrMasks bw a.O.sites).length : ℚ) = bw * (sr2LEvalO a pw.1 pw.2).mass at eN
  change ((17 * (sr2lakrMasks bw a.O.sites).length - sr2lakrPop (sr2lakrMasks bw a.O.sites) : ℕ)
    : ℚ) = bw * (sr2LEvalO a pw.1 pw.2).target at eT
  change (sr2LEvalO a pw.1 pw.2).target = (sr2LEvalO a pw.1 pw.2).mass * 17 -
    (sr2LEvalO a pw.1 pw.2).source at eTgt
  change (sr2LEvalO a pw.1 pw.2).free = (sr2LEvalO a pw.1 pw.2).mass * 17 * srFreeRate 17
    at eFree
  have hrow := hAff.rowFit
  have hcolO := hAff.colO_free
  have hcolS := hAff.colO_src
  have hrz := hAff.rho_z
  have hz := hAff.z_pos
  have hvt0 := hAff.vt_pos
  set Ft := (sr2LEvalF a pw.1).target
  set Om := (sr2LEvalO a pw.1 pw.2).mass
  set Os := (sr2LEvalO a pw.1 pw.2).source
  set Ot := (sr2LEvalO a pw.1 pw.2).target
  set Of := (sr2LEvalO a pw.1 pw.2).free
  set uT := (sr2lakTy L n j).uT with huTd
  set rho := (sr2lakTy L n j).rho with hrhod
  set nO := (sr2lakTy L n j).nO with hnOd
  set WR := sr2lakrW bw a.rho with hWR
  set WZ := sr2lakrW bw a.z with hWZ
  set e := (sr2lakstEx L n j).AC with he
  -- the rational facts
  have quT : (uT : ℚ) = bw * ((L.blk j).s.R - a.t) - bw * (Ft + Ot) := by
    have h1 : ((sr2lakTy L n j).fT : ℚ) + (sr2lakTy L n j).oT = bw * (Ft + Ot) := by
      have := hsec; push_cast at this; rw [this, htg]
    have h2 : ((uT + (sr2lakTy L n j).fT + (sr2lakTy L n j).oT : ℕ) : ℚ) =
        bw * ((L.blk j).s.R - a.t) := huT
    push_cast at h2
    linarith
  have qnO : (17 * nO : ℚ) = bw * (Os + Ot) := by
    rw [hnO, eN, eTgt]; ring
  have hOt0 : 0 ≤ bw * Ot := by rw [← eT]; exact Nat.cast_nonneg _
  have hbw0 : (0 : ℚ) < bw := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h hσ.le; linarith
  have hOt : 0 ≤ Ot := by
    by_contra h; push Not at h
    have := mul_neg_of_pos_of_neg hbw0 h; linarith
  have hsp' : 0 ≤ bp - bw := by
    by_contra h; push Not at h
    have := mul_neg_of_neg_of_pos h hσ; linarith
  -- dZ ≤ rho
  have hZR : WZ ≤ WR := by
    have : (WZ : ℚ) ≤ WR := by
      rw [hWZ, hWR, eZ, eRho]; exact mul_le_mul_of_nonneg_left (by linarith) hb0
    exact_mod_cast this
  have hdz : sr2lakDZk L n j.val ≤ rho := by
    rw [hDZ, hrhoE]
    exact (Nat.log_mono_right (Nat.pow_le_pow_right two_pos hZR)).trans
      (Nat.log_le_clog _ _)
  refine ⟨?_, hdz⟩
  -- the rounding bounds
  have hR17 : 17 ^ rho ≤ 17 * 2 ^ WR := by
    rw [hrhoE]; exact sr2lakzr_clog_le (Nat.one_le_two_pow)
  have hZ17 : 2 ^ WZ < 17 * 17 ^ sr2lakDZk L n j.val := by
    rw [hDZ, ← pow_succ']; exact Nat.lt_pow_succ_log_self (by norm_num) _
  -- the general shape: `17 · 2^{uT} · 17^{rho} · D ≤ 289 · 2^{uT + WR + X} ≤ 2^{e + WZ}`
  have hfin : ∀ (D X : ℕ), D ≤ 2 ^ X → 9 + uT + WR + X ≤ e + WZ →
      2 ^ uT * 17 ^ rho * D ≤ 2 ^ e * 17 ^ sr2lakDZk L n j.val := by
    intro D X hD hX
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 17 by norm_num)
    calc 17 * (2 ^ uT * 17 ^ rho * D) ≤ 17 * (2 ^ uT * (17 * 2 ^ WR) * 2 ^ X) := by
          gcongr
      _ = 289 * 2 ^ (uT + WR + X) := by rw [pow_add, pow_add]; ring
      _ ≤ 2 ^ 9 * 2 ^ (uT + WR + X) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ (9 + uT + WR + X) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (e + WZ) := Nat.pow_le_pow_right two_pos hX
      _ = 2 ^ e * 2 ^ WZ := pow_add _ _ _
      _ ≤ 2 ^ e * (17 * 17 ^ sr2lakDZk L n j.val) := Nat.mul_le_mul_left _ hZ17.le
      _ = 17 * (2 ^ e * 17 ^ sr2lakDZk L n j.val) := by ring
  have hdense : (sr2lakTy L n j).dense =
      (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense := by rw [hty]; rfl
  rw [hdense]
  cases hd : (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense
  · -- sparse
    simp only [hd, Bool.false_eq_true, ite_false, sr2laGate] at eAC
    simp only [Bool.false_eq_true, ite_false]
    refine hfin 1 0 (by norm_num) ?_
    have : ((9 + uT + WR + 0 : ℕ) : ℚ) ≤ ((e + WZ : ℕ) : ℚ) := by
      push_cast
      rw [quT, hWR, eRho, hWZ, eZ, he, eAC]
      simp only [sr2laProd, Sr2ProductRec.l]
      have h1 : 2 * sr2LSlack ≤ (L.blk j).s.R - a.t - Ft - Ot - a.z + a.rho := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hsp'
      nlinarith
    exact_mod_cast this
  · -- dense
    simp only [hd, ite_true] at eAC
    simp only [ite_true]
    set Z := 17 * nO + 4 - WR with hZd
    refine hfin _ Z ?_ ?_
    · have hu : ∀ u ∈ [pw.1, pw.2], (0 : ℚ) ≤ u := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro u (rfl | rfl)
        · exact hAff.u_pos.le
        · exact hAff.v_pos.le
      have hLt : (sr2lakTy L n j).Lt = sr2lakrlLt (sr2lakTy L n j).oM (sr2lakTy L n j).ap
          (sr2lakTy L n j).tp (sr2lakTy L n j).nJ (sr2lakTy L n j).rho [pw.1, pw.2] := by
        rw [hty]; rfl
      have hmsk : ∀ m ∈ (sr2lakTy L n j).oM, m < 2 ^ 17 := by rw [hty]; exact eM
      refine sr2lakry_norb_le (sr2lakTy L n j) [pw.1, pw.2] hLt hmsk hu ?_ ?_
      · show 2 * 2 ^ (17 * nO) ≤ 17 ^ rho * 2 ^ Z
        have hr17 : 2 ^ WR ≤ 17 ^ rho := by
          rw [hrhoE]; exact Nat.le_pow_clog (by norm_num) _
        calc 2 * 2 ^ (17 * nO) = 2 ^ (17 * nO + 1) := by ring
          _ ≤ 2 ^ (WR + Z) := Nat.pow_le_pow_right two_pos (by omega)
          _ = 2 ^ WR * 2 ^ Z := pow_add _ _ _
          _ ≤ _ := Nat.mul_le_mul_right _ hr17
      · refine sr2lakrc_phi pw.1 pw.2 _ _ ?_
        show (4 : ℝ) + 17 * (nO : ℝ) * (1 - (srFreeRate 17 : ℝ)) ≤ (Z : ℝ)
        have hZ : ((17 * nO + 4 : ℕ) : ℚ) - WR ≤ (Z : ℚ) := by
          rw [hZd]; push_cast
          rcases le_or_gt WR (17 * nO + 4) with h | h
          · rw [Nat.cast_sub h]; push_cast; linarith
          · rw [Nat.sub_eq_zero_of_le h.le]; push_cast
            have : (17 * nO + 4 : ℚ) < WR := by exact_mod_cast h
            linarith
        have hq : (4 : ℚ) + 17 * (nO : ℚ) * (1 - srFreeRate 17) ≤ (Z : ℚ) := by
          push_cast at hZ
          have hfr : 17 * (nO : ℚ) * srFreeRate 17 = bw * Of := by
            rw [eFree, hnO, eN]; ring
          have hWRq : (WR : ℚ) = bw * a.rho := eRho
          have := mul_le_mul_of_nonneg_left (show a.rho ≤ Of by linarith) hb0
          nlinarith
        exact_mod_cast hq
    · have h1 : ((9 + uT + WR : ℕ) : ℚ) ≤ ((e + WZ : ℕ) : ℚ) := by
        push_cast
        rw [quT, hWR, eRho, hWZ, eZ, he, eAC]
        simp only [sr2laProd, Sr2ProductRec.l]
        have hl : 3 * sr2LSlack ≤ (L.blk j).s.R - a.t + Os - Ft - a.z := by linarith
        have h2 := mul_le_mul_of_nonneg_left hl hsp'
        have h3 := mul_le_mul_of_nonneg_left (show 0 ≤ Os - a.rho by linarith) hb0
        nlinarith
      have h2 : ((13 + uT + 17 * nO : ℕ) : ℚ) ≤ ((e + WZ : ℕ) : ℚ) := by
        push_cast
        rw [qnO, quT, hWZ, eZ, he, eAC]
        simp only [sr2laProd, Sr2ProductRec.l]
        have hl : sr2LSlack ≤ (L.blk j).s.R - a.t + Os - Ft - a.z := by linarith
        have h2 := mul_le_mul_of_nonneg_left hl hsp'
        nlinarith
      have h1' : 9 + uT + WR ≤ e + WZ := by exact_mod_cast h1
      have h2' : 13 + uT + 17 * nO ≤ e + WZ := by exact_mod_cast h2
      omega

end Blk

/-! ## 3. The recipe layout -/

/-- **Spare template length**: `c ≤ (b′ − b_w) σ` for all large `n`. -/
theorem sr2lakzr_spare (L : Sr2LaySpec) (c : ℚ) :
    ∃ n0, ∀ n ≥ n0, c ≤ ((sr2lakBp L n : ℚ) - sr2lakBw L n) * sr2LSlack := by
  have hσ := sr2LSlack_pos
  have hD := sr2lakD_pos L
  have hMQ : 1 ≤ sr2lakM L * sr2lakQ L := Nat.mul_pos (sr2lakM_pos L) (sr2lakQ_pos L)
  refine ⟨sr2lakD L * (⌈c / sr2LSlack⌉₊ + 1), fun n hn => ?_⟩
  rw [sr2lakrb_g]
  have h1 : ⌈c / sr2LSlack⌉₊ + 1 ≤ n / sr2lakD L := by
    rw [Nat.le_div_iff_mul_le hD]; rw [mul_comm]; exact hn
  have h2 : ⌈c / sr2LSlack⌉₊ ≤ n / sr2lakD L * (sr2lakM L * sr2lakQ L) := by
    calc ⌈c / sr2LSlack⌉₊ ≤ n / sr2lakD L := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ hMQ
  have h3 : c / sr2LSlack ≤ ((n / sr2lakD L * (sr2lakM L * sr2lakQ L) : ℕ) : ℚ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast h2)
  rwa [div_le_iff₀ hσ] at h3

section Recipe

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- **The row word fits**: `numR < tgtW` for `numR ≤ N^{R + η}`. -/
theorem sr2lakzr_tgtW (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (hn : 0 < sr2lakNw L n)
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))
    {numR : ℕ} (hR : numR ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η)) :
    numR < (sr2lakLay L n η N es).tgtW := by
  set xs := es.map (srExchRate N)
  have hσ := sr2LSlack_pos
  set cnt : Fin L.nb → ℕ := fun j => sr2lakrW (sr2lakBw L n) (L.blk j).s.R
  have hR0 : ∀ j, sr2LSlack ≤ (L.blk j).s.R := fun j => (sr2laksg_blk_rates hk hL j).1
  have hc : ∀ j, (cnt j : ℚ) = sr2lakBp L (sr2lakNw L n) * (L.blk j).s.R := fun j =>
    sr2lakro_W hL n j (List.mem_append_left _ (by simp)) (by linarith [hR0 j])
  have hδ : sr2lnksDel L ≤ L.mix xs (fun j => (L.blk j).s.R) := by
    have h1 : sr2lnksDel L ≤ sr2LSlack := sr2lnksDel_le_slack L
    have hlam := hL.lam_nonneg xs hdom
    have hsum := hL.lam_sum xs hdom
    calc sr2lnksDel L = ∑ j, L.lam xs j * sr2lnksDel L := by rw [← sum_mul, hsum, one_mul]
      _ ≤ L.mix xs (fun j => (L.blk j).s.R) := sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (h1.trans (hR0 j)) (hlam j)
  have h1 := sr2laksg_size_core hk hL hn hη hdom cnt (fun j => (L.blk j).s.R)
    (fun j => by linarith [hR0 j]) hc hδ
  have hSR : (S.st xs).R = L.mix xs (fun j => (L.blk j).s.R) := by
    rw [hL.st xs hdom]; rfl
  rw [hSR] at hR
  refine lt_of_le_of_lt hR (lt_of_lt_of_le h1 (le_of_eq ?_))
  -- `tgtW = 2^{Σ_j ns_j W R_j}`
  have hblk : ∀ j : Fin L.nb, (sr2lakTy L n j).uT + (sr2lakTy L n j).oT + (sr2lakTy L n j).fT +
      ((sr2lakTy L n j).tp + (sr2lakTy L n j).rt) = cnt j := by
    intro j
    obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
    obtain ⟨e1, e2, -⟩ := sr2lakrk_blkT hk hL n hbig j hr
    have : (((sr2lakTy L n j).uT + (sr2lakTy L n j).oT + (sr2lakTy L n j).fT +
        ((sr2lakTy L n j).tp + (sr2lakTy L n j).rt) : ℕ) : ℚ) = cnt j := by
      rw [hc j]
      push_cast at e1 e2 ⊢
      change _ = (sr2lakBw L n : ℚ) * _
      linarith
    exact_mod_cast this
  unfold Sr2lakLay.tgtW Sr2lakLay.labT
  rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
  congr 1
  unfold Sr2lakLay.UT Sr2lakLay.OT Sr2lakLay.FT Sr2lakLay.TP Sr2lakLay.RT
  rw [sr2lakrt_tot L n η N es (fun τ => τ.uT), sr2lakrt_tot L n η N es (fun τ => τ.oT),
    sr2lakrt_tot L n η N es (fun τ => τ.fT), sr2lakrt_tot L n η N es (fun τ => τ.tp),
    sr2lakrt_tot L n η N es (fun τ => τ.rt), ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← hblk j]
  change sr2lakNs L n η N es j * _ = _
  ring

include hk hL in
/-- **`nRP ≤ AC^t`** at every digit vector of the recipe layout. -/
theorem sr2lakzr_nRP (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    (hsp : (13 : ℚ) ≤ ((sr2lakBp L n : ℚ) - sr2lakBw L n) * sr2LSlack) (hn : 0 < sr2lakNw L n)
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (hR : numR ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η))
    (φ : Sr2lakDig (sr2lakLay L n η N es)) :
    (sr2lagPts (numR := numR) (sr2lakLay L n η N es) φ π).nRP ≤
      (incMixDims (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ).1
        (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ).2).AC ^ (sr2lakLay L n η N es).t := by
  obtain ⟨-, -, hAC, -⟩ := sr2lakzg_dims n η N es hk hL φ
  rw [hAC]
  have hb : ∀ β < (sr2lakLay L n η N es).nB,
      2 ^ ((sr2lakLay L n η N es).ty β).uT * 17 ^ ((sr2lakLay L n η N es).ty β).rho *
          (if ((sr2lakLay L n η N es).ty β).dense then sr2lagNOrb (sr2lakLay L n η N es) β
            else 1) ≤
        2 ^ sr2lakzgE L n ShareDims.AC ((sr2lakLay L n η N es).blkTy β) *
          17 ^ sr2lakDZk L n ((sr2lakLay L n η N es).blkTy β) ∧
      sr2lakDZk L n ((sr2lakLay L n η N es).blkTy β) ≤ ((sr2lakLay L n η N es).ty β).rho := by
    intro β hβ
    obtain ⟨h, hty⟩ := sr2lakzm_ty_eq n η N es hβ
    have hE : sr2lakzgE L n ShareDims.AC ((sr2lakLay L n η N es).blkTy β) =
        (sr2lakstEx L n ⟨_, h⟩).AC := by
      unfold sr2lakzgE; rw [dif_pos h]
    rw [sr2lakzr_NOrb_eq, hty, hE]
    exact sr2lakzr_blk hk hL n hbig hsp ⟨_, h⟩
  refine sr2lakzr_gen φ π (sr2lakzgE L n ShareDims.AC) (sr2lakDZk L n)
    (sr2lakro_t_pos L n η N es) rfl ?_ (fun β hβ => (hb β hβ).1)
    (sr2lakzr_tgtW hk hL n hbig hn hη hdom hR)
  show ∑ β ∈ range (sr2lakLay L n η N es).nB, sr2lakDZk L n ((sr2lakLay L n η N es).blkTy β) ≤
    ∑ β ∈ range (sr2lakLay L n η N es).nB, ((sr2lakLay L n η N es).ty β).rho
  exact sum_le_sum fun β hβ => (hb β (mem_range.1 hβ)).2

end Recipe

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
# W16(a) affine kind, piece C sizes: `nMP ≤ AB^t` (`ModSr2LayAffineKindRecipeSzMP`)

Prefix `sr2lakzp`.
* `sr2lakzp_gen` (any layout): from per-block bounds
  `2^{sl} 2^{rl_β} 17^{dx + sp_β − nJ_β} K_β ≤ 2^{E(type β)}` (`K_β` = the dense key radix,
  `1` at sparse blocks), `dX = Σ_β dx` and `numJ/nP + 1 ≤ 2^{Σ_β sl}`, the middle-prefix range
  `nMP ≤ (2^{Σ_g k_g E(g)})^t`.
* `sr2lakzp_blk`: the per-block bound of the recipe layout with `sl = W w − W G`.
* `sr2lakzp_nMP`: `nMP ≤ AB^t` at every digit vector (slots `≤ N^{w − G + η}`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

/-! ## 1. Generic layouts -/

theorem sr2lakzp_sum_tsub {ι : Type*} (s : Finset ι) (f g : ι → ℕ) :
    ∑ i ∈ s, f i - ∑ i ∈ s, g i ≤ ∑ i ∈ s, (f i - g i) := by
  rw [tsub_le_iff_right, ← sum_add_distrib]
  exact sum_le_sum fun i _ => le_tsub_add

section Gen

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- **`nMP ≤ (2^{Σ_g k_g E(g)})^t`** from per-block bounds. -/
theorem sr2lakzp_gen {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (E dx sl : ℕ → ℕ)
    (ht : 0 < lay.t) (hdX : lay.dX = ∑ β ∈ range lay.nB, dx (lay.blkTy β))
    (hblk : ∀ β < lay.nB, 2 ^ sl (lay.blkTy β) * 2 ^ (lay.ty β).rl *
        17 ^ (dx (lay.blkTy β) + (lay.ty β).sp - (lay.ty β).nJ) *
        (if (lay.ty β).dense then sr2lagKW (lay := lay) β else 1) ≤ 2 ^ E (lay.blkTy β))
    (hJ : numJ / nP + 1 ≤ 2 ^ ∑ β ∈ range lay.nB, sl (lay.blkTy β)) :
    (sr2lagPts (numR := numR) lay φ π).nMP ≤
      (2 ^ (∑ g ∈ range (sr2lagGrp φ).length, sr2lagKK φ g * E (sr2lagGTy φ g).1)) ^ lay.t := by
  show max 1 ((numJ / nP + 1) * (2 ^ lay.RL * 17 ^ sr2lagNU (lay := lay) * sr2lagDKW lay)) ≤ _
  refine max_le (Nat.one_le_pow _ _ (by positivity)) ?_
  have hprod := Finset.prod_le_prod' (s := range lay.nB) (fun β hβ => hblk β (mem_range.1 hβ))
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum] at hprod
  have eRL : lay.RL = ∑ β ∈ range lay.nB, (lay.ty β).rl := rfl
  have eDKW : sr2lagDKW lay =
      ∏ β ∈ range lay.nB, if (lay.ty β).dense then sr2lagKW (lay := lay) β else 1 := rfl
  rw [← eRL, ← eDKW] at hprod
  have hNU : sr2lagNU (lay := lay) ≤
      ∑ β ∈ range lay.nB, (dx (lay.blkTy β) + (lay.ty β).sp - (lay.ty β).nJ) := by
    have e : sr2lagNU (lay := lay) = ∑ β ∈ range lay.nB, (dx (lay.blkTy β) + (lay.ty β).sp) -
        ∑ β ∈ range lay.nB, (lay.ty β).nJ := by
      unfold sr2lagNU
      rw [sum_add_distrib, ← hdX]
      rfl
    rw [e]
    exact sr2lakzp_sum_tsub _ _ _
  have h17 : 17 ^ sr2lagNU (lay := lay) ≤
      17 ^ ∑ β ∈ range lay.nB, (dx (lay.blkTy β) + (lay.ty β).sp - (lay.ty β).nJ) :=
    Nat.pow_le_pow_right (by norm_num) hNU
  calc (numJ / nP + 1) * (2 ^ lay.RL * 17 ^ sr2lagNU (lay := lay) * sr2lagDKW lay)
      ≤ 2 ^ (∑ β ∈ range lay.nB, sl (lay.blkTy β)) * (2 ^ lay.RL *
          17 ^ (∑ β ∈ range lay.nB, (dx (lay.blkTy β) + (lay.ty β).sp - (lay.ty β).nJ)) *
          sr2lagDKW lay) := by
        refine Nat.mul_le_mul hJ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h17))
    _ = 2 ^ (∑ β ∈ range lay.nB, sl (lay.blkTy β)) * 2 ^ lay.RL *
          17 ^ (∑ β ∈ range lay.nB, (dx (lay.blkTy β) + (lay.ty β).sp - (lay.ty β).nJ)) *
          sr2lagDKW lay := by ring
    _ ≤ 2 ^ (∑ β ∈ range lay.nB, E (lay.blkTy β)) := hprod
    _ ≤ _ := by
      rw [← pow_mul, mul_comm _ lay.t]
      exact Nat.pow_le_pow_right two_pos (sr2lakzg_blk_le φ ht E)

end Gen

/-! ## 2. Per-block bounds of the recipe layout -/

section Blk

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

/-- Slot bits of base type `j`: `W w − W G`. -/
noncomputable def sr2lakzpSl (L : Sr2LaySpec) (n : ℕ) (k : ℕ) : ℕ :=
  if h : k < L.nb then sr2lakrW (sr2lakBw L n) (L.blk ⟨k, h⟩).w -
    sr2lakrW (sr2lakBw L n) (L.blk ⟨k, h⟩).s.G else 0

include hk hL in
theorem sr2lakzp_sl (j : Fin L.nb) :
    ((sr2lakzpSl L n j.val : ℕ) : ℚ) = sr2lakBw L n * ((L.blk j).w - (L.blk j).s.G) := by
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hst := (sr2la_affOK_of_blockOK (hL.blk j) hr).state
  have hG0 := hst.G_nonneg
  have hGw := hst.G_lt
  have eW := sr2lakro_W hL n j (q := (L.blk j).w) (List.mem_append_left _ (by simp))
    (by linarith)
  have eG := sr2lakro_W hL n j (q := (L.blk j).s.G) (List.mem_append_left _ (by simp)) hG0
  have hle : sr2lakrW (sr2lakBw L n) (L.blk j).s.G ≤ sr2lakrW (sr2lakBw L n) (L.blk j).w := by
    have : ((sr2lakrW (sr2lakBw L n) (L.blk j).s.G : ℕ) : ℚ) ≤
        sr2lakrW (sr2lakBw L n) (L.blk j).w := by
      rw [eW, eG]; exact mul_le_mul_of_nonneg_left hGw.le (Nat.cast_nonneg _)
    exact_mod_cast this
  unfold sr2lakzpSl
  rw [dif_pos j.isLt, Nat.cast_sub hle, eW, eG]
  ring

set_option maxHeartbeats 1000000 in
include hk hL in
/-- **Per-block middle-prefix bound**: `2^{sl} 2^{rl} 17^{dX + sp − nJ} K ≤ 2^{e_AB}` for
`8 ≤ b_w σ` and `13 ≤ (b′ − b_w) σ`. -/
theorem sr2lakzp_blk (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    (hsp : (13 : ℚ) ≤ ((sr2lakBp L n : ℚ) - sr2lakBw L n) * sr2LSlack) (j : Fin L.nb) :
    2 ^ sr2lakzpSl L n j.val * 2 ^ (sr2lakTy L n j).rl *
        17 ^ (sr2lakDXk L n j.val + (sr2lakTy L n j).sp - (sr2lakTy L n j).nJ) *
        (if (sr2lakTy L n j).dense then
          2 ^ (sr2lakTy L n j).oS * 2 ^ (sr2lakTy L n j).ap * 17 ^ (sr2lakTy L n j).nJ else 1) ≤
      2 ^ (sr2lakstEx L n j).AB := by
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hAff := sr2la_affOK_of_blockOK (hL.blk j) hr
  have hσ := sr2LSlack_pos
  obtain ⟨hY, -, hF, -⟩ := sr2lakrk_blk hk hL n hbig j hr
  obtain ⟨-, eAB, -, -, -, -⟩ := sr2lakst_ex_rates hk hL n j
  unfold sr2lakstE at eAB
  rw [hr] at eAB
  have hDX : sr2lakDXk L n j.val = sr2lakrDX a (sr2lakBw L n) := by
    unfold sr2lakDXk; simp only [j.isLt, ↓reduceDIte, Fin.eta, hr]
  have hty : sr2lakTy L n j = sr2lakTyR (sr2lakTyA a (sr2lakBw L n) pw
      ((L.blk j).s.B - (L.blk j).w) (L.blk j).s.R
      (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense (sr2lakstTy L n j))
      (sr2lakM L) := by
    unfold sr2lakTy; rw [sr2lakro_ty0_eq n j hr]
  have hnJ : (sr2lakTy L n j).nJ = Nat.log 17 (2 ^ sr2lakrW (sr2lakBw L n) a.xf) := by
    rw [hty]; rfl
  have hsp' : (sr2lakTy L n j).sp = (sr2lakTy L n j).nJ - sr2lakDXk L n j.val := by
    rw [hDX, hty]; rfl
  have hap : (sr2lakTy L n j).ap = sr2lakrW (sr2lakBw L n) a.vy := by rw [hty]; rfl
  have hoS : (sr2lakTy L n j).oS = sr2lakrPop (sr2lakrMasks (sr2lakBw L n) a.O.sites) := by
    rw [hty]; rfl
  have hdense : (sr2lakTy L n j).dense =
      (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense := by rw [hty]; rfl
  have qsl := sr2lakzp_sl hk hL n j
  set bw := sr2lakBw L n with hbw
  have hb0 : (0 : ℚ) ≤ bw := Nat.cast_nonneg _
  have hmem : ∀ q ∈ sr2lakAffRates (L.blk j).s (L.blk j).w (L.blk j).d a pw, 0 ≤ q →
      ((sr2lakrW bw q : ℕ) : ℚ) = bw * q := fun q hq h0 => sr2lakrk_W hL n j hr hq h0
  have eY := hmem a.y (by simp [sr2lakAffRates]) (by linarith [hAff.y_pos])
  have eVY := hmem a.vy (by simp [sr2lakAffRates]) (by linarith [hAff.vy_pos])
  have eXF := hmem a.xf (by simp [sr2lakAffRates]) (by linarith [hAff.xf_pos])
  have eF := hmem (a.k - a.y - a.t - a.z) (by simp [sr2lakAffRates]) (by linarith [hAff.f_pos])
  have hWs : ∀ s ∈ a.O.sites, ((sr2lakrW bw s.2 : ℕ) : ℚ) = bw * s.2 := fun s hs =>
    hmem s.2 (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨s, hs, rfl⟩)))
      (sr2lakry_valid hAff.masksO s hs).2.2.le
  obtain ⟨-, eS, -, -⟩ := sr2lakry_section (bw := bw) (sites := a.O.sites)
    (ws := a.O.weights) (ps := [pw.1, pw.2]) hAff.masksO hWs
  change ((sr2lakrPop (sr2lakrMasks bw a.O.sites) : ℕ) : ℚ) =
    bw * (sr2LEvalO a pw.1 pw.2).source at eS
  have hmix := hAff.mixed
  have hcolS := hAff.colO_src
  have hrz := hAff.rho_z
  have hz := hAff.z_pos
  have hvt0 := hAff.vt_pos
  have hGw := hAff.state.G_lt
  have hfp := hAff.f_pos
  have hyp := hAff.y_pos
  have hG0 := hAff.state.G_nonneg
  have hsp0 : 0 ≤ (sr2lakBp L n : ℚ) - bw := by
    by_contra h; push Not at h
    have := mul_neg_of_neg_of_pos h hσ; linarith
  set Os := (sr2LEvalO a pw.1 pw.2).source
  set sl := sr2lakzpSl L n j.val
  set rl := (sr2lakTy L n j).rl
  set sp := (sr2lakTy L n j).sp
  set nJ := (sr2lakTy L n j).nJ
  set ap := (sr2lakTy L n j).ap
  set dX := sr2lakDXk L n j.val
  set WY := sr2lakrW bw a.y
  set WF := sr2lakrW bw (a.k - a.y - a.t - a.z)
  set WX := sr2lakrW bw a.xf
  set e := (sr2lakstEx L n j).AB with he
  -- the core: `2^{ap + rl} 17^{nu} 17^{nJ} ≤ 2^{WY + WF}`
  have hnu : (dX + sp - nJ) + nJ = dX + sp := by rw [hsp']; omega
  have hcore : 2 ^ (ap + rl) * 17 ^ (dX + sp - nJ) * 17 ^ nJ ≤ 2 ^ (WY + WF) := by
    calc 2 ^ (ap + rl) * 17 ^ (dX + sp - nJ) * 17 ^ nJ = 2 ^ (ap + rl) * 17 ^ sp * 17 ^ dX := by
          rw [mul_assoc, ← pow_add, hnu, pow_add]; ring
      _ ≤ 2 ^ WY * 2 ^ WF := Nat.mul_le_mul hY hF
      _ = 2 ^ (WY + WF) := (pow_add _ _ _).symm
  have hJ17 : 2 ^ WX < 17 * 17 ^ nJ := by
    rw [hnJ, ← pow_succ']; exact Nat.lt_pow_succ_log_self (by norm_num) _
  rw [hdense]
  cases hd : (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense
  · -- sparse
    simp only [hd, Bool.false_eq_true, ite_false, sr2laGate] at eAB
    simp only [Bool.false_eq_true, ite_false, mul_one]
    have hex : 5 + sl + WY + WF ≤ e + WX + ap := by
      have : ((5 + sl + WY + WF : ℕ) : ℚ) ≤ ((e + WX + ap : ℕ) : ℚ) := by
        push_cast
        rw [qsl, he, eAB, hap, eVY, eY, eF, eXF]
        simp only [sr2laProd, Sr2ProductRec.u]
        have h1 : sr2LSlack ≤ (L.blk j).w - (L.blk j).s.G + Os + a.k - a.z - a.t -
            (Os + a.xf + a.vy) := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hsp0
        nlinarith
      exact_mod_cast this
    have hpos : 0 < 17 * 17 ^ nJ * 2 ^ ap := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc 2 ^ sl * 2 ^ rl * 17 ^ (dX + sp - nJ) * (17 * 17 ^ nJ * 2 ^ ap)
        = 17 * 2 ^ sl * (2 ^ (ap + rl) * 17 ^ (dX + sp - nJ) * 17 ^ nJ) := by
          rw [pow_add]; ring
      _ ≤ 17 * 2 ^ sl * 2 ^ (WY + WF) := Nat.mul_le_mul_left _ hcore
      _ ≤ 2 ^ 5 * 2 ^ sl * 2 ^ (WY + WF) := by gcongr; norm_num
      _ = 2 ^ (5 + sl + WY + WF) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ (e + WX + ap) := Nat.pow_le_pow_right two_pos hex
      _ = 2 ^ e * 2 ^ WX * 2 ^ ap := by rw [pow_add, pow_add]
      _ ≤ 2 ^ e * (17 * 17 ^ nJ) * 2 ^ ap := by gcongr
      _ = 2 ^ e * (17 * 17 ^ nJ * 2 ^ ap) := by ring
  · -- dense
    simp only [hd, ite_true] at eAB
    simp only [ite_true]
    have hex : sl + (sr2lakTy L n j).oS + WY + WF ≤ e := by
      have : ((sl + (sr2lakTy L n j).oS + WY + WF : ℕ) : ℚ) ≤ (e : ℚ) := by
        push_cast
        rw [qsl, he, eAB, hoS, eS, eY, eF]
        simp only [sr2laProd, Sr2ProductRec.u]
        have h1 : 0 ≤ (L.blk j).w - (L.blk j).s.G + Os + a.k - a.z - a.t := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hsp0
        nlinarith
      exact_mod_cast this
    calc 2 ^ sl * 2 ^ rl * 17 ^ (dX + sp - nJ) *
          (2 ^ (sr2lakTy L n j).oS * 2 ^ ap * 17 ^ nJ)
        = 2 ^ sl * 2 ^ (sr2lakTy L n j).oS * (2 ^ (ap + rl) * 17 ^ (dX + sp - nJ) * 17 ^ nJ) := by
          rw [pow_add]; ring
      _ ≤ 2 ^ sl * 2 ^ (sr2lakTy L n j).oS * 2 ^ (WY + WF) := Nat.mul_le_mul_left _ hcore
      _ = 2 ^ (sl + (sr2lakTy L n j).oS + WY + WF) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ e := Nat.pow_le_pow_right two_pos hex

end Blk

/-! ## 3. The recipe layout -/

section Recipe

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- **The slots fit**: `numJ / nP + 1 ≤ 2^{Σ_β sl_β}` for `numJ ≤ nP · SLOTS`,
`SLOTS ≤ N^{w − G + η}`. -/
theorem sr2lakzp_slots (hn : 0 < sr2lakNw L n) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) {numJ nP SLOTS : ℕ} (hJ : numJ ≤ nP * SLOTS)
    (hS : SLOTS ≤ srExpSizeExact N (S.w (es.map (srExchRate N)) -
      (S.st (es.map (srExchRate N))).G + η)) :
    numJ / nP + 1 ≤ 2 ^ ∑ β ∈ range (sr2lakLay L n η N es).nB,
      sr2lakzpSl L n ((sr2lakLay L n η N es).blkTy β) := by
  set xs := es.map (srExchRate N)
  have h1 : numJ / nP ≤ SLOTS := Nat.div_le_of_le_mul hJ
  set ρ : Fin L.nb → ℚ := fun j => (L.blk j).w - (L.blk j).s.G
  have hρ0 : ∀ j, 0 ≤ ρ j := fun j => by
    obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
    have := (sr2la_affOK_of_blockOK (hL.blk j) hr).state.G_lt
    simp only [ρ]; linarith
  have hδ : sr2lnksDel L ≤ L.mix xs ρ := by
    have hlam := hL.lam_nonneg xs hdom
    have hsum := hL.lam_sum xs hdom
    calc sr2lnksDel L = ∑ j, L.lam xs j * sr2lnksDel L := by rw [← sum_mul, hsum, one_mul]
      _ ≤ L.mix xs ρ := sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (sr2lnksDel_le L j) (hlam j)
  have hc := sr2laksg_size_core hk hL hn hη hdom (fun j => sr2lakzpSl L n j.val) ρ hρ0
    (fun j => sr2lakzp_sl hk hL n j) hδ
  have hmix : S.w xs - (S.st xs).G = L.mix xs ρ := by
    rw [hL.w xs hdom, hL.st xs hdom]
    simp only [Sr2LaySpec.st, Sr2LaySpec.mix, ρ, mul_sub, Finset.sum_sub_distrib]
  rw [hmix] at hS
  have h2 : SLOTS < 2 ^ ∑ j : Fin L.nb, sr2laksgNs L (sr2lakNw L n) η N es j *
      sr2lakzpSl L n j.val := lt_of_le_of_lt hS hc
  rw [sr2lakzg_blk_sum L n η N es (sr2lakzpSl L n)]
  change SLOTS < 2 ^ ∑ j : Fin L.nb, sr2lakNs L n η N es j * sr2lakzpSl L n j.val at h2
  omega

include hk hL in
/-- **`nMP ≤ AB^t`** at every digit vector of the recipe layout. -/
theorem sr2lakzp_nMP (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    (hsp : (13 : ℚ) ≤ ((sr2lakBp L n : ℚ) - sr2lakBw L n) * sr2LSlack) (hn : 0 < sr2lakNw L n)
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))
    {numR numJ nP SLOTS : ℕ} (π : Fin numJ → Fin nP) (hJ : numJ ≤ nP * SLOTS)
    (hS : SLOTS ≤ srExpSizeExact N (S.w (es.map (srExchRate N)) -
      (S.st (es.map (srExchRate N))).G + η))
    (φ : Sr2lakDig (sr2lakLay L n η N es)) :
    (sr2lagPts (numR := numR) (sr2lakLay L n η N es) φ π).nMP ≤
      (incMixDims (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ).1
        (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ).2).AB ^ (sr2lakLay L n η N es).t := by
  obtain ⟨-, hAB, -⟩ := sr2lakzg_dims n η N es hk hL φ
  rw [hAB]
  refine sr2lakzp_gen φ π (sr2lakzgE L n ShareDims.AB) (sr2lakDXk L n) (sr2lakzpSl L n)
    (sr2lakro_t_pos L n η N es) rfl ?_ (sr2lakzp_slots hk hL n hn hη hdom hJ hS)
  intro β hβ
  obtain ⟨h, hty⟩ := sr2lakzm_ty_eq n η N es hβ
  have hE : sr2lakzgE L n ShareDims.AB ((sr2lakLay L n η N es).blkTy β) =
      (sr2lakstEx L n ⟨_, h⟩).AB := by
    unfold sr2lakzgE; rw [dif_pos h]
  unfold sr2lagKW
  rw [hty, hE]
  exact sr2lakzp_blk hk hL n hbig hsp ⟨_, h⟩

end Recipe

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
# W16(a) affine kind, piece C sizes: the repetition count `t = O(log N)`
(`ModSr2LayAffineKindRecipeSzT`)

Prefix `sr2lakzt`.
* `sr2lakzt_nB_le`: `nB ≤ Lr + nb` (for `b_w ≥ 1`).
* `sr2lakzt_t_le`: `t ≤ ⌈2 + nb + ηmax/δ⌉ (log₂ N + 1)` (the `tlog`/`tsz` fields' upper half).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

section T

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- **Few blocks**: `nB ≤ Lr + nb`. -/
theorem sr2lakzt_nB_le (hbw : 1 ≤ sr2lakBw L n) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    ((sr2lakLay L n η N es).nB : ℝ) ≤ sr2lnksLr L η N + L.nb := by
  have hlam := hL.lam_nonneg _ hdom
  have hsum := hL.lam_sum _ hdom
  have hδ := sr2laksg_del_pos hk hL
  have hLr : 0 ≤ sr2lnksLr L η N := by
    unfold sr2lnksLr
    have : (0 : ℚ) ≤ ((Nat.log2 N : ℚ) + 1) * (1 + η / sr2lnksDel L) := by positivity
    exact_mod_cast this
  have e : (sr2lakLay L n η N es).nB = ∑ j : Fin L.nb, sr2lakNs L n η N es j := by
    have := sr2lakzg_blk_sum L n η N es (fun _ => 1)
    simpa using this
  rw [e]
  push_cast
  have hb : (1 : ℝ) ≤ sr2lakBw L n := by exact_mod_cast hbw
  have hj : ∀ j : Fin L.nb, ((sr2lakNs L n η N es j : ℕ) : ℝ) ≤
      ((L.lam (es.map (srExchRate N)) j : ℚ) : ℝ) * sr2lnksLr L η N + 1 := by
    intro j
    have h1 := sr2lakrt_ns_le n (hlam) hLr j
    have h0 : (0 : ℝ) ≤ ((L.lam (es.map (srExchRate N)) j : ℚ) : ℝ) * sr2lnksLr L η N :=
      mul_nonneg (by exact_mod_cast hlam j) hLr
    have hns : (0 : ℝ) ≤ (sr2lakNs L n η N es j : ℝ) := Nat.cast_nonneg _
    nlinarith
  calc ∑ j : Fin L.nb, ((sr2lakNs L n η N es j : ℕ) : ℝ)
      ≤ ∑ j : Fin L.nb, (((L.lam (es.map (srExchRate N)) j : ℚ) : ℝ) * sr2lnksLr L η N + 1) :=
        sum_le_sum fun j _ => hj j
    _ = sr2lnksLr L η N + L.nb := by
        rw [sum_add_distrib, ← sum_mul]
        have : ∑ j : Fin L.nb, ((L.lam (es.map (srExchRate N)) j : ℚ) : ℝ) = 1 := by
          exact_mod_cast hsum
        rw [this]; simp

/-- The `t` constant: `⌈2 + nb + ηmax/δ⌉`. -/
noncomputable def sr2lakztC (L : Sr2LaySpec) : ℕ := ⌈2 + (L.nb : ℚ) + sr2lakEmax L / sr2lnksDel L⌉₊

include hk hL in
/-- **`t = O(log N)`**: `t ≤ ⌈2 + nb + ηmax/δ⌉ (log₂ N + 1)`. -/
theorem sr2lakzt_t_le (hbw : 1 ≤ sr2lakBw L n) {η : ℚ} (hη : 0 ≤ η) (hηm : η ≤ sr2lakEmax L)
    {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) :
    (sr2lakLay L n η N es).t ≤ sr2lakztC L * (Nat.log2 N + 1) := by
  have hB := sr2lakzt_nB_le hk hL n hbw hη hdom
  have hδ := sr2laksg_del_pos hk hL
  have ht : (sr2lakLay L n η N es).t ≤ 1 + (sr2lakLay L n η N es).nB := by
    show max 1 (sr2itRep (sr2lakK L n) (sr2lakBlks L n η N es).length) ≤ _
    refine max_le (by omega) ?_
    unfold sr2itRep
    exact (Nat.div_le_self _ _).trans (by show _ ≤ 1 + (sr2lakBlks L n η N es).length; omega)
  have hlg : (1 : ℝ) ≤ (Nat.log2 N : ℝ) + 1 := by
    have : (0 : ℝ) ≤ Nat.log2 N := Nat.cast_nonneg _
    linarith
  have hq : η / sr2lnksDel L ≤ sr2lakEmax L / sr2lnksDel L :=
    div_le_div_of_nonneg_right hηm hδ.le
  have hc : ((2 + (L.nb : ℚ) + sr2lakEmax L / sr2lnksDel L : ℚ) : ℝ) ≤ sr2lakztC L := by
    unfold sr2lakztC; exact_mod_cast Nat.le_ceil _
  have hLr : sr2lnksLr L η N = ((Nat.log2 N : ℝ) + 1) * (1 + ((η / sr2lnksDel L : ℚ) : ℝ)) := by
    unfold sr2lnksLr; push_cast; ring
  have hq' : ((η / sr2lnksDel L : ℚ) : ℝ) ≤ ((sr2lakEmax L / sr2lnksDel L : ℚ) : ℝ) := by
    exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ ((η / sr2lnksDel L : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ η / sr2lnksDel L := div_nonneg hη hδ.le
    exact_mod_cast this
  have hnb : (0 : ℝ) ≤ L.nb := Nat.cast_nonneg _
  have key : ((sr2lakLay L n η N es).t : ℝ) ≤ (sr2lakztC L : ℝ) * ((Nat.log2 N : ℝ) + 1) := by
    have h1 : ((sr2lakLay L n η N es).t : ℝ) ≤ 1 + (sr2lakLay L n η N es).nB := by
      exact_mod_cast ht
    push_cast at hc
    rw [hLr] at hB
    have h2 : (2 + (L.nb : ℝ) + ((sr2lakEmax L / sr2lnksDel L : ℚ) : ℝ)) *
        ((Nat.log2 N : ℝ) + 1) ≤ (sr2lakztC L : ℝ) * ((Nat.log2 N : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (by push_cast; linarith) (by linarith)
    nlinarith
  exact_mod_cast key

end T

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind, piece C sizes: the frame-size half of `PosC.sz`/`DegC.sz`
(`ModSr2LayAffineKindRecipeSzFr`)

Prefix `sr2lakzf`. `sr2lakzf_frame`: under the kind preconditions `Sr2lcPre`, at EVERY digit vector
of the recipe layout, the entry is on the menu and `numI ≤ BC^t`, `nRP ≤ AC^t`, `nMP ≤ AB^t`
(the conclusion of the `sz` field of `Sr2lakaPosC` and `Sr2lakaDegC`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

set_option linter.unusedSectionVars false

section Fr

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- **The frame sizes at every digit vector.** -/
theorem sr2lakzf_frame (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    (hsp : (13 : ℚ) ≤ ((sr2lakBp L n : ℚ) - sr2lakBw L n) * sr2LSlack) (hn : 0 < sr2lakNw L n)
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} {lim : Limits}
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE)
    (φ : Sr2lakDig (sr2lakLay L n η N es)) :
    sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ ∈ sr2lakMenu L n ∧
    numI ≤ (incMixDims (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ).1
      (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ).2).BC ^ (sr2lakLay L n η N es).t ∧
    (sr2lagPts (numR := numR) (sr2lakLay L n η N es) φ π).nRP ≤
      (incMixDims (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ).1
        (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ).2).AC ^ (sr2lakLay L n η N es).t ∧
    (sr2lagPts (numR := numR) (sr2lakLay L n η N es) φ π).nMP ≤
      (incMixDims (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ).1
        (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ).2).AB ^ (sr2lakLay L n η N es).t := by
  have hdom := hpre.dom
  obtain ⟨hR, hI, -, -, -⟩ := hpre.size
  obtain ⟨-, -, hJ, -, -, -, -, hS⟩ := hpre.pool
  exact ⟨sr2lakzm_ent_mem hk hL n η N es φ, sr2lakzc_numI hk hL n hn hη hdom hI φ,
    sr2lakzr_nRP hk hL n hbig hsp hn hη hdom π hR φ,
    sr2lakzp_nMP hk hL n hbig hsp hn hη hdom π hJ hS φ⟩

end Fr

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
# W16(a) affine kind, piece C sizes: `tlog`, `tsz`, `hist` (`ModSr2LayAffineKindRecipeSzTs`)

Prefix `sr2lakzs`.
* `sr2lakzs_t_ge`: `log₂ N + 1 ≤ 2 K b_w t` (lower bound on the repetition count).
* `sr2lakzs_coef`: `numR · numJ ≤ 2^{X ⌈6 + 2η⌉}` once `log₂ N + 1 ≤ X` (rates from `hset`, `hF`).
* `sr2lakzs_tsz`: the coefficient half of `tsz` for the recipe layout.
* `sr2lakzs_hist`: the `hist` field at the recipe tile (`sr2lnkh_hist`, `kη ≥ 9`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

section Ts

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- **Lower bound on `t`**: `log₂ N + 1 ≤ 2 K b_w t`. -/
theorem sr2lakzs_t_ge (hn : 0 < sr2lakNw L n) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    Nat.log2 N + 1 ≤ 2 * sr2lakK L n * sr2lakBw L n * (sr2lakLay L n η N es).t := by
  have hlam : ∀ j, (0 : ℝ) ≤ ((L.lam (es.map (srExchRate N)) j : ℚ) : ℝ) := fun j => by
    exact_mod_cast hL.lam_nonneg _ hdom j
  have hsum : ∑ j, ((L.lam (es.map (srExchRate N)) j : ℚ) : ℝ) = 1 := by
    rw [← Rat.cast_sum, hL.lam_sum _ hdom, Rat.cast_one]
  have hδ := sr2laksg_del_pos hk hL
  have hLr1 : ((Nat.log2 N : ℝ) + 1) ≤ sr2lnksLr L η N := by
    have hq : (0 : ℝ) ≤ ((η / sr2lnksDel L : ℚ) : ℝ) := by
      have : (0 : ℚ) ≤ η / sr2lnksDel L := div_nonneg hη hδ.le
      exact_mod_cast this
    have e : sr2lnksLr L η N = ((Nat.log2 N : ℝ) + 1) * (1 + ((η / sr2lnksDel L : ℚ) : ℝ)) := by
      unfold sr2lnksLr; push_cast; ring
    rw [e]
    have : (0 : ℝ) ≤ (Nat.log2 N : ℝ) + 1 := by positivity
    nlinarith
  have hcov : ∀ j : Fin L.nb, ((L.lam (es.map (srExchRate N)) j : ℚ) : ℝ) * sr2lnksLr L η N ≤
      ((sr2lakNs L n η N es j * sr2lakBw L n : ℕ) : ℝ) :=
    fun j => sr2laksg_cover (L := L) (η := η) (N := N) (es := es) hn j
  have hnB : (sr2lakLay L n η N es).nB = ∑ j : Fin L.nb, sr2lakNs L n η N es j := by
    have := sr2lakzg_blk_sum L n η N es (fun _ => 1)
    simpa using this
  have hLrB : sr2lnksLr L η N ≤ ((sr2lakLay L n η N es).nB * sr2lakBw L n : ℕ) := by
    rw [hnB, Finset.sum_mul]
    push_cast
    calc sr2lnksLr L η N = ∑ j, ((L.lam (es.map (srExchRate N)) j : ℚ) : ℝ) * sr2lnksLr L η N := by
          rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ j, ((sr2lakNs L n η N es j : ℝ) * sr2lakBw L n) :=
          Finset.sum_le_sum fun j _ => by have := hcov j; push_cast at this; exact this
  have h1 : Nat.log2 N + 1 ≤ (sr2lakLay L n η N es).nB * sr2lakBw L n := by
    have : ((Nat.log2 N + 1 : ℕ) : ℝ) ≤ ((sr2lakLay L n η N es).nB * sr2lakBw L n : ℕ) := by
      push_cast at hLrB ⊢; linarith
    exact_mod_cast this
  have hK := sr2lakK_pos L n
  have ht : (sr2lakLay L n η N es).t = max 1 ((sr2lakLay L n η N es).nB / sr2lakK L n) := rfl
  have h2 : (sr2lakLay L n η N es).nB ≤ 2 * sr2lakK L n * (sr2lakLay L n η N es).t := by
    rw [ht]
    set B := (sr2lakLay L n η N es).nB
    set K := sr2lakK L n
    have hd := Nat.div_add_mod B K
    have hm := Nat.mod_lt B hK
    have : B ≤ K * (B / K) + K := by omega
    have h3 : K * (B / K) + K ≤ 2 * K * max 1 (B / K) := by
      have := le_max_left 1 (B / K); have := le_max_right 1 (B / K)
      nlinarith
    omega
  calc Nat.log2 N + 1 ≤ (sr2lakLay L n η N es).nB * sr2lakBw L n := h1
    _ ≤ 2 * sr2lakK L n * (sr2lakLay L n η N es).t * sr2lakBw L n := Nat.mul_le_mul_right _ h2
    _ = _ := by ring

end Ts

/-- **Coefficient count**: `numR · numJ ≤ 2^{X ⌈6 + 2η⌉}` once `log₂ N + 1 ≤ X`. -/
theorem sr2lakzs_coef {S : Sr2NodeSpec} {L : Sr2LaySpec} (hset : Sr2StepSetup S L)
    (hF : Sr2StepFBound S) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} {numR numI numJ w : ℕ}
    {inst : SrListInst numR numI numJ w} (hdom : S.dom (es.map (srExchRate N)))
    (hsz : Sr2SizeEta N (S.st (es.map (srExchRate N))) η inst) {X : ℕ}
    (hX : Nat.log2 N + 1 ≤ X) :
    numR * numJ ≤ 2 ^ (X * ⌈6 + 2 * η⌉₊) := by
  set xs := es.map (srExchRate N)
  set s := S.st xs
  obtain ⟨parent, tt, htt, hinv⟩ := hset xs hdom
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hFle := hF xs hdom
  simp only [sr2fsF] at hFle
  have := hinv.G_nonneg; have := hinv.G_lt; have := hinv.w_lt; have := hinv.A_gt
  have := hinv.B_gt; have := hinv.RG
  have hR0 : 0 ≤ s.R + η := by linarith
  have hB0 : 0 ≤ s.B - s.G + η := by linarith
  have hd1 := srDyadicExpExact_le_mul (Nat.log2 N) hR0
  have hd2 := srDyadicExpExact_le_mul (Nat.log2 N) hB0
  have hsum : ((s.R + η : ℚ) : ℝ) + ((s.B - s.G + η : ℚ) : ℝ) ≤ ((6 + 2 * η : ℚ) : ℝ) := by
    have : s.R + η + (s.B - s.G + η) ≤ 6 + 2 * η := by linarith
    exact_mod_cast this
  have hc : ((6 + 2 * η : ℚ) : ℝ) ≤ (⌈6 + 2 * η⌉₊ : ℝ) := by exact_mod_cast Nat.le_ceil _
  have hlg : (0 : ℝ) ≤ (Nat.log2 N : ℝ) := Nat.cast_nonneg _
  have hXr : (Nat.log2 N : ℝ) + 1 ≤ X := by exact_mod_cast hX
  have he : ((srDyadicExpExact (Nat.log2 N) (s.R + η) +
      srDyadicExpExact (Nat.log2 N) (s.B - s.G + η) : ℕ) : ℝ) ≤
      ((X * ⌈6 + 2 * η⌉₊ : ℕ) : ℝ) := by
    have hc0 : (0 : ℝ) ≤ (⌈6 + 2 * η⌉₊ : ℝ) := Nat.cast_nonneg _
    have h0 : (0 : ℝ) ≤ ((s.R + η : ℚ) : ℝ) + ((s.B - s.G + η : ℚ) : ℝ) := by
      have : (0 : ℝ) ≤ ((s.R + η : ℚ) : ℝ) := by exact_mod_cast hR0
      have : (0 : ℝ) ≤ ((s.B - s.G + η : ℚ) : ℝ) := by exact_mod_cast hB0
      linarith
    push_cast
    calc ((srDyadicExpExact (Nat.log2 N) (s.R + η) : ℕ) : ℝ) +
          ((srDyadicExpExact (Nat.log2 N) (s.B - s.G + η) : ℕ) : ℝ)
        ≤ (Nat.log2 N : ℝ) * (((s.R + η : ℚ) : ℝ) + ((s.B - s.G + η : ℚ) : ℝ)) := by
          rw [mul_add]; exact add_le_add hd1 hd2
      _ ≤ (Nat.log2 N : ℝ) * (⌈6 + 2 * η⌉₊ : ℝ) :=
          mul_le_mul_of_nonneg_left (hsum.trans hc) hlg
      _ ≤ (X : ℝ) * (⌈6 + 2 * η⌉₊ : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hc0
  have he' : srDyadicExpExact (Nat.log2 N) (s.R + η) +
      srDyadicExpExact (Nat.log2 N) (s.B - s.G + η) ≤ X * ⌈6 + 2 * η⌉₊ := by exact_mod_cast he
  calc numR * numJ ≤ srExpSizeExact N (s.R + η) * srExpSizeExact N (s.B - s.G + η) :=
        Nat.mul_le_mul hsz.1 hsz.2.2.1
    _ = 2 ^ (srDyadicExpExact (Nat.log2 N) (s.R + η) +
          srDyadicExpExact (Nat.log2 N) (s.B - s.G + η)) := by
        unfold srExpSizeExact; rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) he'

/-- The `tsz` exponent constant `2 K b_w ⌈6 + 2η⌉`. -/
noncomputable def sr2lakzsKs (L : Sr2LaySpec) (n : ℕ) (η : ℚ) : ℕ :=
  2 * sr2lakK L n * sr2lakBw L n * ⌈6 + 2 * η⌉₊

section Tsz

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- **`tsz`, coefficient half**: `numR · numJ ≤ 2^{M t K0}` for `K0 ≥ Ks`. -/
theorem sr2lakzs_tsz (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hn : 0 < sr2lakNw L n)
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} {numR numI numJ w : ℕ}
    {inst : SrListInst numR numI numJ w} (hdom : S.dom (es.map (srExchRate N)))
    (hsz : Sr2SizeEta N (S.st (es.map (srExchRate N))) η inst) {K0 : ℕ}
    (hK0 : sr2lakzsKs L n η ≤ K0) :
    numR * numJ ≤ 2 ^ (sr2lakM L * (sr2lakLay L n η N es).t * K0) := by
  have h := sr2lakzs_coef hset hF hη hdom hsz (sr2lakzs_t_ge hk hL n hn hη hdom)
  refine h.trans (Nat.pow_le_pow_right two_pos ?_)
  have hM := sr2lakM_pos L
  unfold sr2lakzsKs at hK0
  set t := (sr2lakLay L n η N es).t
  calc 2 * sr2lakK L n * sr2lakBw L n * t * ⌈6 + 2 * η⌉₊
      = t * (2 * sr2lakK L n * sr2lakBw L n * ⌈6 + 2 * η⌉₊) := by ring
    _ ≤ (sr2lakM L * t) * K0 := Nat.mul_le_mul (Nat.le_mul_of_pos_left _ hM) hK0

end Tsz

/-- **The `hist` field** at the recipe tile, at `C0 = 32`, `K0 = 0`. -/
theorem sr2lakzs_hist {S : Sr2NodeSpec} {L : Sr2LaySpec} (hset : Sr2StepSetup S L)
    (hF : Sr2StepFBound S) {η : ℚ} (hη : 0 < η) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    (hdom : S.dom (es.map (srExchRate N)))
    (hsz : Sr2SizeEta N (S.st (es.map (srExchRate N))) η inst)
    (hord : Sr2TightOrd N (S.w (es.map (srExchRate N))) w) {kη : ℕ} (hk : 9 ≤ kη) :
    numR ≤ srExpSizeExact N (sr2lakTile S η N es).1 ∧
    numI ≤ srExpSizeExact N (sr2lakTile S η N es).2.1 ∧
    numJ ≤ srExpSizeExact N (sr2lakTile S η N es).2.2 ∧
    (N : ℝ) ^ (matrixCurve ((sr2lakTile S η N es).1 : ℝ) ((sr2lakTile S η N es).2.1 : ℝ)
      ((sr2lakTile S η N es).2.2 : ℝ)) * (2 : ℝ) ^ w ≤
      sr2lcPow 32 0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
        (kη : ℚ) * η) := by
  have hlt := sr2lnkh_si_lt S η N es numR numI numJ
  have e : sr2lakTile S η N es = (sr2lnkhTl η)[sr2lnkhSi S η N es numR numI numJ]'hlt := by
    have hlt0 := sr2lnkh_si_lt S η N es 0 0 0
    unfold sr2lakTile sr2lakSi
    rw [List.getD_eq_getElem _ _ hlt0]
    rfl
  rw [e]
  exact sr2lnkh_hist hset hF hη hN hdom hsz hord hk hlt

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
# W16(a) affine kind, piece C sizes: the grouping overhead of the price (`ModSr2LayAffineKindRecipeSzPg`)

Prefix `sr2lakzq`. Input to the `price` field:
* `sr2lakzq_fiber`: a nodup list of pairs with second components `< H` has at most `H` entries
  over each first component.
* `sr2lakzq_grp_cnt`: per base type `j`, `t Σ_{g : ty g = j} kk_g ≤ ns_j + t H`.
* `sr2lakzq_grp_real`: for `c ≥ 0`, `Σ_g t kk_g c(ty g) ≤ Σ_j c_j (ns_j + t H)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

theorem sr2lakzq_map_getD {α β : Type*} (l : List α) (d : α) (f : α → β) :
    (List.range l.length).map (fun g => f (l.getD g d)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h1)]

/-- **Fibers of a nodup pair list** have at most `H` entries. -/
theorem sr2lakzq_fiber (l : List (ℕ × ℕ)) (hl : l.Nodup) {H : ℕ} (hH : ∀ r ∈ l, r.2 < H)
    (j : ℕ) : ∑ g ∈ range l.length, (if (l.getD g (0, 0)).1 = j then 1 else 0) ≤ H := by
  rw [← sr2hpl_list_sum_range, sr2lakzq_map_getD l (0, 0) (fun r => if r.1 = j then 1 else 0),
    ← List.sum_toFinset _ hl, Finset.sum_boole]
  have : ((l.toFinset.filter fun r => r.1 = j).image Prod.snd) ⊆ range H := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx
    exact mem_range.2 (hH r (List.mem_toFinset.1 (Finset.mem_filter.1 hr).1))
  calc ((l.toFinset.filter fun r => r.1 = j).card : ℕ)
      = ((l.toFinset.filter fun r => r.1 = j).image Prod.snd).card := by
        rw [Finset.card_image_of_injOn]
        intro x hx y hy hxy
        have h1 := (Finset.mem_filter.1 hx).2
        have h2 := (Finset.mem_filter.1 hy).2
        exact Prod.ext (h1.trans h2.symm) hxy
    _ ≤ (range H).card := card_le_card this
    _ = H := card_range H

section Grp

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

include hk hL in
/-- **Copies per base type**: `t Σ_{g : ty g = j} kk_g ≤ ns_j + t H`. -/
theorem sr2lakzq_grp_cnt (φ : Sr2lakDig (sr2lakLay L n η N es)) (j : Fin L.nb) :
    (sr2lakLay L n η N es).t * ∑ g ∈ range (sr2lagGrp φ).length,
        sr2lagKK φ g * (if (sr2lagGTy φ g).1 = j.val then 1 else 0) ≤
      sr2lakNs L n η N es j + (sr2lakLay L n η N es).t * sr2lakH L n := by
  set F : ℕ → ℕ := fun i => if i = j.val then 1 else 0 with hF
  have ht : 0 < (sr2lakLay L n η N es).t := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hsum := sr2lakzg_grp_sum φ F
  rw [sr2lakzg_blk_sum L n η N es F] at hsum
  have hns : ∑ i : Fin L.nb, sr2lakNs L n η N es i * F i.val = sr2lakNs L n η N es j := by
    rw [Finset.sum_eq_single j]
    · simp [hF]
    · intro b _ hb
      have : b.val ≠ j.val := fun h => hb (Fin.ext h)
      simp [hF, this]
    · simp
  rw [hns] at hsum
  have hfib := sr2lakzq_fiber (sr2lagGrp φ) (sr2hpl_grp_nodup φ)
    (fun r hr => (sr2lakzm_grp_mem hk hL n η N es φ hr).2) j.val
  have hkk : ∀ g, (sr2lakLay L n η N es).t * sr2lagKK φ g ≤
      (sr2lagGBlks φ g).length + (sr2lakLay L n η N es).t := fun g => by
    have hb := (sr2hpl_copies_bounds (t := (sr2lakLay L n η N es).t)
      (len := (sr2lagGBlks φ g).length) ht).2
    show _ * sr2itCopies _ _ ≤ _
    omega
  set t := (sr2lakLay L n η N es).t
  rw [Finset.mul_sum]
  calc ∑ g ∈ range (sr2lagGrp φ).length, t * (sr2lagKK φ g * F (sr2lagGTy φ g).1)
      ≤ ∑ g ∈ range (sr2lagGrp φ).length,
          ((sr2lagGBlks φ g).length * F (sr2lagGTy φ g).1 + t * F (sr2lagGTy φ g).1) := by
        refine sum_le_sum fun g _ => ?_
        have := hkk g
        calc t * (sr2lagKK φ g * F (sr2lagGTy φ g).1)
            = (t * sr2lagKK φ g) * F (sr2lagGTy φ g).1 := by ring
          _ ≤ ((sr2lagGBlks φ g).length + t) * F (sr2lagGTy φ g).1 := Nat.mul_le_mul_right _ this
          _ = _ := by ring
    _ = sr2lakNs L n η N es j + t * ∑ g ∈ range (sr2lagGrp φ).length, F (sr2lagGTy φ g).1 := by
        rw [sum_add_distrib, hsum, ← Finset.mul_sum]
    _ ≤ _ := by
        refine Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _
        exact hfib

include hk hL in
/-- **The grouped price sum**: for `c ≥ 0`, `Σ_g t kk_g c(ty g) ≤ Σ_j c_j (ns_j + t H)`. -/
theorem sr2lakzq_grp_real (φ : Sr2lakDig (sr2lakLay L n η N es)) (c : Fin L.nb → ℝ)
    (hc : ∀ j, 0 ≤ c j) (cf : ℕ → ℝ) (hcf : ∀ j : Fin L.nb, cf j.val = c j) :
    ∑ g ∈ range (sr2lagGrp φ).length,
        ((sr2lakLay L n η N es).t * sr2lagKK φ g : ℕ) * cf (sr2lagGTy φ g).1 ≤
      ∑ j, c j * ((sr2lakNs L n η N es j : ℝ) +
        (sr2lakLay L n η N es).t * sr2lakH L n) := by
  set t := (sr2lakLay L n η N es).t
  have hsplit : ∀ g ∈ range (sr2lagGrp φ).length,
      ((t * sr2lagKK φ g : ℕ) : ℝ) * cf (sr2lagGTy φ g).1 =
        ∑ j : Fin L.nb, c j * (((t * (sr2lagKK φ g *
          (if (sr2lagGTy φ g).1 = j.val then 1 else 0)) : ℕ) : ℝ)) := by
    intro g hg
    have hmem : sr2lagGTy φ g ∈ sr2lagGrp φ := by
      unfold sr2lagGTy
      rw [List.getD_eq_getElem _ _ (mem_range.1 hg)]
      exact List.getElem_mem _
    have hlt := (sr2lakzm_grp_mem hk hL n η N es φ hmem).1
    rw [Finset.sum_eq_single ⟨_, hlt⟩]
    · simp only [↓reduceIte, mul_one]; push_cast; rw [← hcf ⟨_, hlt⟩]; ring
    · intro b _ hb
      have : (sr2lagGTy φ g).1 ≠ b.val := fun h => hb (Fin.ext h.symm)
      simp [this]
    · simp
  rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hc j)
  have h := sr2lakzq_grp_cnt hk hL n η N es φ j
  rw [Finset.mul_sum] at h
  exact_mod_cast h

end Grp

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
# W16(a) affine kind, piece C sizes: the price field (`ModSr2LayAffineKindRecipeSzPrice`)

Prefix `sr2lakzw`. At good digits of the recipe layout (`n` large: `8 ≤ b_w σ`, `24 ≤ b_w σ`),
`nOut · 2^{M t price} · 2^w ≤ C N^{F − d + kη η}`:
* `sr2lakzw_mtp`: `M t price ≤ Σ_j ns_j b′ (c_j + H Σ|c| / K) + b′ H Σ|c|` (`sr2lak_ty_price`,
  `sr2lakzq_grp_real`, `t ≤ 1 + nB/K`);
* `sr2lakzw_nP`: `nP ≤ N^η 2^{Σ_j ns_j b_w (B − w)_j}` (pool bound of `Sr2lcPre`);
* `sr2lakzw_mixG`: with `G_j = 6 + b_w B_*j + b′ c_j + b′ H Σ|c|/K`, `Σ_j λ_j G_j ≤ b_w Z`,
  `Z = F − d − w` (ledger `sr2lakzl_mix`; losses `(b′ − b_w) Σ|c| ≤ b_w σ/8`,
  `b′ H Σ|c|/K ≤ b_w σ/2` (`sr2lak_K_spec`, `b′ ≤ 2 b_w`), `6 ≤ b_w σ/4`);
* `sr2lakzw_powG`: `2^{Σ_j ns_j G_j} ≤ 2^{6 + Σ G} N^{Z + 3η/δ}`;
* `sr2lakzw_price`: the `price` field.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

theorem sr2lakzw_list_sum_range (G : ℕ) (f : ℕ → ℝ) :
    ((List.range G).map f).sum = ∑ g ∈ range G, f g :=
  by intros; rfl

/-- `Σ_j |c_j|`. -/
noncomputable def sr2lakzwSc (L : Sr2LaySpec) : ℝ := ∑ j, |sr2lakCost L j|

/-- The per-type charge `G_j = 6 + b_w B_*j + b′ c_j + b′ H Σ|c| / K`. -/
noncomputable def sr2lakzwG (L : Sr2LaySpec) (n : ℕ) (j : Fin L.nb) : ℝ :=
  sr2lakzyE L n j + (sr2lakBp L n : ℝ) * sr2lakCost L j +
    (sr2lakBp L n : ℝ) * (sr2lakH L n : ℝ) * sr2lakzwSc L / (sr2lakK L n : ℝ)

section Price

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

include hk hL in
theorem sr2lakzw_Sc_eq : sr2lakzwSc L = ∑ j, sr2lakCost L j :=
  Finset.sum_congr rfl fun j _ => abs_of_pos (sr2lakrk_cost_pos hk hL j)

theorem sr2lakzw_nB : ((sr2lakLay L n η N es).nB : ℝ) = ∑ j, (sr2lakNs L n η N es j : ℝ) := by
  have := sr2lakzg_blk_sum L n η N es (fun _ => 1)
  have e : (sr2lakLay L n η N es).nB = ∑ j : Fin L.nb, sr2lakNs L n η N es j := by simpa using this
  rw [e]; push_cast; rfl

theorem sr2lakzw_t_le : ((sr2lakLay L n η N es).t : ℝ) ≤
    1 + ((sr2lakLay L n η N es).nB : ℝ) / (sr2lakK L n : ℝ) := by
  have hK : (0 : ℝ) < (sr2lakK L n : ℝ) := by exact_mod_cast sr2lakK_pos L n
  have h0 : (0 : ℝ) ≤ ((sr2lakLay L n η N es).nB : ℝ) / (sr2lakK L n : ℝ) := by positivity
  show ((max 1 (sr2itRep (sr2lakK L n) (sr2lakBlks L n η N es).length) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_max]
  refine max_le (by push_cast; linarith) ?_
  unfold sr2itRep
  have := Nat.cast_div_le (α := ℝ) (m := (sr2lakBlks L n η N es).length) (n := sr2lakK L n)
  have e : ((sr2lakLay L n η N es).nB : ℝ) = ((sr2lakBlks L n η N es).length : ℝ) := rfl
  rw [e]; linarith

include hk hL in
/-- **The price exponent**: `M t price ≤ Σ_j ns_j b′ (c_j + H Σ|c|/K) + b′ H Σ|c|`. -/
theorem sr2lakzw_mtp (φ : Sr2lakDig (sr2lakLay L n η N es)) :
    (((sr2lakM L * (sr2lakLay L n η N es).t : ℕ) : ℝ) *
        incMixPrice (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ).1) ≤
      ∑ j, (sr2lakNs L n η N es j : ℝ) * ((sr2lakBp L n : ℝ) * sr2lakCost L j +
        (sr2lakBp L n : ℝ) * (sr2lakH L n : ℝ) * sr2lakzwSc L / (sr2lakK L n : ℝ)) +
      (sr2lakBp L n : ℝ) * (sr2lakH L n : ℝ) * sr2lakzwSc L := by
  set t := (sr2lakLay L n η N es).t
  set cf : ℕ → ℝ := fun k => (sr2lakM L : ℝ) * (sr2lakTys L n k).fac.price with hcf
  have hcfj : ∀ j : Fin L.nb, cf j.val = (sr2lakBp L n : ℝ) * sr2lakCost L j := fun j => by
    simp only [hcf]
    unfold sr2lakTys; rw [dif_pos j.isLt, Fin.eta, sr2lakzm_fac hk hL n j]
    exact sr2lak_ty_price hL n j
  have hc0 : ∀ j : Fin L.nb, 0 ≤ (sr2lakBp L n : ℝ) * sr2lakCost L j := fun j =>
    mul_nonneg (Nat.cast_nonneg _) (sr2lakrk_cost_pos hk hL j).le
  have e : (((sr2lakM L * t : ℕ) : ℝ) *
      incMixPrice (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ).1) =
      ∑ g ∈ range (sr2lagGrp φ).length, ((t * sr2lagKK φ g : ℕ) : ℝ) * cf (sr2lagGTy φ g).1 := by
    unfold sr2lagEnt incMixPrice
    simp only [List.map_map]
    rw [sr2lakzw_list_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Function.comp_apply, sr2itScale_price, hcf]
    push_cast
    show _ = _ * ((sr2lakM L : ℝ) * ((sr2lakLay L n η N es).tys (sr2lagGTy φ g).1).fac.price)
    ring
  rw [e]
  refine (sr2lakzq_grp_real hk hL n η N es φ _ hc0 cf hcfj).trans ?_
  have ht := sr2lakzw_t_le (L := L) n η N es
  rw [sr2lakzw_nB] at ht
  have hSc := sr2lakzw_Sc_eq hk hL
  have hK : (0 : ℝ) < (sr2lakK L n : ℝ) := by exact_mod_cast sr2lakK_pos L n
  have hH : (0 : ℝ) ≤ (sr2lakH L n : ℝ) := Nat.cast_nonneg _
  have hbp : (0 : ℝ) ≤ (sr2lakBp L n : ℝ) := Nat.cast_nonneg _
  have hSc0 : 0 ≤ sr2lakzwSc L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set ns : Fin L.nb → ℝ := fun j => (sr2lakNs L n η N es j : ℝ)
  have split : ∑ j, (sr2lakBp L n : ℝ) * sr2lakCost L j * ((sr2lakNs L n η N es j : ℝ) +
      (t : ℝ) * (sr2lakH L n : ℝ)) = ∑ j, ns j * ((sr2lakBp L n : ℝ) * sr2lakCost L j) +
      (t : ℝ) * ((sr2lakBp L n : ℝ) * (sr2lakH L n : ℝ) * sr2lakzwSc L) := by
    rw [hSc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [ns]; ring
  rw [split]
  have hP : 0 ≤ (sr2lakBp L n : ℝ) * (sr2lakH L n : ℝ) * sr2lakzwSc L := by positivity
  have h1 : (t : ℝ) * ((sr2lakBp L n : ℝ) * (sr2lakH L n : ℝ) * sr2lakzwSc L) ≤
      (1 + (∑ j, ns j) / (sr2lakK L n : ℝ)) *
        ((sr2lakBp L n : ℝ) * (sr2lakH L n : ℝ) * sr2lakzwSc L) :=
    mul_le_mul_of_nonneg_right ht hP
  have e2 : (1 + (∑ j, ns j) / (sr2lakK L n : ℝ)) *
        ((sr2lakBp L n : ℝ) * (sr2lakH L n : ℝ) * sr2lakzwSc L) =
      ∑ j, ns j * ((sr2lakBp L n : ℝ) * (sr2lakH L n : ℝ) * sr2lakzwSc L / (sr2lakK L n : ℝ)) +
        (sr2lakBp L n : ℝ) * (sr2lakH L n : ℝ) * sr2lakzwSc L := by
    rw [← Finset.sum_mul, add_mul, one_mul]
    field_simp
    ring
  have e3 : ∑ j, ns j * ((sr2lakBp L n : ℝ) * sr2lakCost L j +
      (sr2lakBp L n : ℝ) * (sr2lakH L n : ℝ) * sr2lakzwSc L / (sr2lakK L n : ℝ)) =
      ∑ j, ns j * ((sr2lakBp L n : ℝ) * sr2lakCost L j) +
      ∑ j, ns j * ((sr2lakBp L n : ℝ) * (sr2lakH L n : ℝ) * sr2lakzwSc L / (sr2lakK L n : ℝ)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  show _ ≤ ∑ j, ns j * _ + _
  rw [e3]
  linarith

include hk hL in
/-- Per affine block, `σ ≤ B − w` and `0 ≤ w`. -/
theorem sr2lakzw_Bw (j : Fin L.nb) :
    sr2LSlack ≤ (L.blk j).s.B - (L.blk j).w ∧ 0 ≤ (L.blk j).w := by
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hA := sr2la_affOK_of_blockOK (hL.blk j) hr
  have := hA.state.B_gt; have := hA.state.w_lt; have := hA.state.X_nonneg; have := hA.state.X_le
  have := sr2LSlack_pos
  constructor <;> linarith

include hk hL in
/-- **The pool bound**: `nP ≤ N^η 2^{Σ_j ns_j b_w (B − w)_j}`. -/
theorem sr2lakzw_nP (hbw : 0 < sr2lakBw L n) (hη : 0 ≤ η) (hN : 1 ≤ N)
    (hdom : S.dom (es.map (srExchRate N))) {nP : ℕ}
    (hnP : nP ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
      S.w (es.map (srExchRate N)) + η)) :
    (nP : ℝ) ≤ (N : ℝ) ^ ((η : ℚ) : ℝ) * (2 : ℝ) ^ sr2lakzySb L n η N es := by
  set xs := es.map (srExchRate N) with hxs
  have hlam := hL.lam_nonneg xs hdom
  set r : ℚ := L.mix xs (fun j => (L.blk j).s.B - (L.blk j).w) with hr
  have hre : (S.st xs).B - S.w xs = r := by
    rw [hL.st xs hdom, hL.w xs hdom]
    simp only [Sr2LaySpec.st, Sr2LaySpec.mix, hr, mul_sub, Finset.sum_sub_distrib]
  have hr0 : 0 ≤ r := sr2lakrt_mix_nonneg hlam _ fun j => by
    have := (sr2lakzw_Bw hk hL j).1; have := sr2LSlack_pos; linarith
  rw [hre] at hnP
  have h1 : (nP : ℝ) ≤ (N : ℝ) ^ (((r + η : ℚ)) : ℝ) :=
    (Nat.cast_le.2 hnP).trans (srExpSizeExact_le_rpow hN (by linarith))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [show (((r + η : ℚ)) : ℝ) = (r : ℝ) + (η : ℝ) by push_cast; ring,
    Real.rpow_add hNpos] at h1
  refine h1.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- `N^r ≤ 2^{(ℓ+1) r} ≤ 2^{Sb}`
  set ℓ := Nat.log2 N
  have hN2 : (N : ℝ) ≤ (2 : ℝ) ^ ((ℓ + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast (Nat.lt_log2_self (n := N)).le
  have hr0' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
  calc (N : ℝ) ^ (r : ℝ) ≤ ((2 : ℝ) ^ ((ℓ + 1 : ℕ) : ℝ)) ^ (r : ℝ) :=
        Real.rpow_le_rpow hNpos.le hN2 hr0'
    _ = (2 : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * (r : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]
    _ ≤ (2 : ℝ) ^ sr2lakzySb L n η N es := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        unfold sr2lakzySb
        simp only [hr, Sr2LaySpec.mix]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hδ := sr2laksg_del_pos hk hL
        have hq : (0 : ℝ) ≤ ((η / sr2lnksDel L : ℚ) : ℝ) := by
          have : (0 : ℚ) ≤ η / sr2lnksDel L := div_nonneg hη hδ.le
          exact_mod_cast this
        have hLr : ((ℓ : ℝ) + 1) ≤ sr2lnksLr L η N := by
          show _ ≤ ((((Nat.log2 N : ℚ) + 1) * (1 + η / sr2lnksDel L) : ℚ) : ℝ)
          push_cast
          have : (0 : ℝ) ≤ (ℓ : ℝ) + 1 := by positivity
          push_cast at hq
          nlinarith
        have hl0 : (0 : ℝ) ≤ ((L.lam xs j : ℚ) : ℝ) := by exact_mod_cast hlam j
        have hbwR : (0 : ℝ) < (sr2lakBw L n : ℝ) := by exact_mod_cast hbw
        have hns : ((L.lam xs j : ℚ) : ℝ) * sr2lnksLr L η N ≤
            (sr2lakNs L n η N es j : ℝ) * (sr2lakBw L n : ℝ) := by
          have hc : ((L.lam xs j : ℚ) : ℝ) * sr2lnksLr L η N / (sr2lakBw L n : ℝ) ≤
              (sr2lakNs L n η N es j : ℝ) := Nat.le_ceil _
          rwa [div_le_iff₀ hbwR] at hc
        have hBw : (0 : ℝ) ≤ ((((L.blk j).s.B - (L.blk j).w : ℚ)) : ℝ) := by
          have := (sr2lakzw_Bw hk hL j).1; have := sr2LSlack_pos
          exact_mod_cast (by linarith : (0 : ℚ) ≤ (L.blk j).s.B - (L.blk j).w)
        have h3 : ((ℓ : ℝ) + 1) * ((L.lam xs j : ℚ) : ℝ) ≤
            (sr2lakNs L n η N es j : ℝ) * (sr2lakBw L n : ℝ) := by nlinarith
        push_cast at hBw ⊢
        nlinarith

include hk hL in
/-- **The mixed charge**: `Σ_j λ_j G_j ≤ b_w (F − d − w)` for `24 ≤ b_w σ`. -/
theorem sr2lakzw_mixG (h24 : (24 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    {xs : List ℚ} (hdom : S.dom xs) :
    ∑ j, ((L.lam xs j : ℚ) : ℝ) * sr2lakzwG L n j ≤
      (sr2lakBw L n : ℝ) * (((sr2fsF (S.st xs) - S.d xs - S.w xs : ℚ)) : ℝ) := by
  have hlam := hL.lam_nonneg xs hdom
  have hsum : ∑ j, ((L.lam xs j : ℚ) : ℝ) = 1 := by
    rw [← Rat.cast_sum, hL.lam_sum xs hdom, Rat.cast_one]
  have hl0 : ∀ j, (0 : ℝ) ≤ ((L.lam xs j : ℚ) : ℝ) := fun j => by exact_mod_cast hlam j
  have hl1 : ∀ j, ((L.lam xs j : ℚ) : ℝ) ≤ 1 := fun j => by
    rw [← hsum]; exact Finset.single_le_sum (fun i _ => hl0 i) (mem_univ j)
  have hmix := sr2lakzl_mix hk hL hdom
  have hwo : ((S.w xs : ℚ) : ℝ) = ∑ j, ((L.lam xs j : ℚ) : ℝ) * (((L.blk j).w : ℚ) : ℝ) := by
    rw [hL.w xs hdom]; unfold Sr2LaySpec.mix; push_cast; rfl
  have hσ : (0 : ℝ) < (sr2LSlack : ℝ) := by exact_mod_cast sr2LSlack_pos
  have h24' : (24 : ℝ) ≤ (sr2lakBw L n : ℝ) * (sr2LSlack : ℝ) := by exact_mod_cast h24
  set bw : ℝ := (sr2lakBw L n : ℝ)
  set bp : ℝ := (sr2lakBp L n : ℝ)
  set Sc := sr2lakzwSc L
  set c : Fin L.nb → ℝ := fun j => sr2lakCost L j
  set Bs : Fin L.nb → ℝ := fun j => ((sr2lakBinOf (L.blk j) : ℚ) : ℝ)
  set lam : Fin L.nb → ℝ := fun j => ((L.lam xs j : ℚ) : ℝ)
  set mc := ∑ j, lam j * c j
  set mB := ∑ j, lam j * Bs j
  have hc0 : ∀ j, 0 ≤ c j := fun j => (sr2lakrk_cost_pos hk hL j).le
  have hSc := sr2lakzw_Sc_eq hk hL
  -- the ledger in `mc, mB`
  have hled : mc + mB ≤ (((sr2fsF (S.st xs) - S.d xs - S.w xs : ℚ)) : ℝ) - (sr2LSlack : ℝ) := by
    have e : ∑ j, ((L.lam xs j : ℚ) : ℝ) *
        (sr2lakCostOf (L.blk j) + (((L.blk j).w + sr2lakBinOf (L.blk j) : ℚ) : ℝ)) =
        mc + mB + ((S.w xs : ℚ) : ℝ) := by
      rw [hwo, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [lam, c, Bs, sr2lakCost]; push_cast; ring
    rw [e] at hmix
    push_cast at hmix ⊢
    linarith
  -- the losses
  have hSc' : Sc = ∑ j, c j := hSc
  have hmc : mc ≤ Sc := by
    rw [hSc']; exact Finset.sum_le_sum fun j _ => by
      have := mul_le_mul_of_nonneg_right (hl1 j) (hc0 j); simp only [lam, c] at this ⊢; linarith
  have hD := sr2lakrk_D_two hk hL
  have hMQ : (0 : ℝ) < ((sr2lakM L * sr2lakQ L : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (sr2lakM_pos L) (sr2lakQ_pos L)
  -- nw ≥ (D−1)(n/D) and n ≤ 2 nw
  have hnw1 : (sr2lakD L - 1) * (n / sr2lakD L) ≤ sr2lakNw L n := by
    unfold sr2lakNw
    have := Nat.div_mul_le_self n (sr2lakD L)
    have e : (sr2lakD L - 1) * (n / sr2lakD L) = n / sr2lakD L * sr2lakD L - n / sr2lakD L := by
      rw [Nat.sub_mul, one_mul, mul_comm]
    omega
  have hnw2 : n ≤ 2 * sr2lakNw L n := by
    unfold sr2lakNw
    have : n / sr2lakD L ≤ n / 2 := Nat.div_le_div_left hD (by norm_num)
    omega
  have hbp_eq : bp - bw = ((n / sr2lakD L : ℕ) : ℝ) * ((sr2lakM L * sr2lakQ L : ℕ) : ℝ) := by
    have hN : sr2lakBp L n = sr2lakBw L n + (n / sr2lakD L) * (sr2lakM L * sr2lakQ L) := by
      unfold sr2lakBw sr2lakBp sr2lakNw
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.div_le_self _ _)]
    simp only [bp, bw]; rw [hN]; push_cast; ring
  have hbw_eq : bw = ((sr2lakNw L n : ℕ) : ℝ) * ((sr2lakM L * sr2lakQ L : ℕ) : ℝ) := by
    simp only [bw, sr2lakBw, sr2lakBp]; push_cast; ring
  have hDc : 8 * Sc / (sr2LSlack : ℝ) ≤ ((sr2lakD L - 1 : ℕ) : ℝ) := by
    have : sr2lakD L - 1 = ⌈8 * (∑ j, |sr2lakCost L j|) / (sr2LSlack : ℝ)⌉₊ := by
      unfold sr2lakD; omega
    rw [this]; exact Nat.le_ceil _
  have hSc0 : 0 ≤ Sc := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hloss1 : (bp - bw) * Sc ≤ bw * (sr2LSlack : ℝ) / 8 := by
    rw [hbp_eq, hbw_eq]
    have hq : ((n / sr2lakD L : ℕ) : ℝ) * Sc ≤
        ((n / sr2lakD L : ℕ) : ℝ) * (((sr2lakD L - 1 : ℕ) : ℝ) * (sr2LSlack : ℝ) / 8) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [div_le_iff₀ hσ] at hDc; linarith
    have hn1 : ((sr2lakD L - 1 : ℕ) : ℝ) * ((n / sr2lakD L : ℕ) : ℝ) ≤ (sr2lakNw L n : ℝ) := by
      exact_mod_cast hnw1
    have : ((n / sr2lakD L : ℕ) : ℝ) * Sc * ((sr2lakM L * sr2lakQ L : ℕ) : ℝ) ≤
        (sr2lakNw L n : ℝ) * (sr2LSlack : ℝ) / 8 * ((sr2lakM L * sr2lakQ L : ℕ) : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ hMQ.le
      nlinarith
    nlinarith
  have hbp2 : bp ≤ 2 * bw := by
    rw [hbw_eq]; simp only [bp, sr2lakBp]
    have : (n : ℝ) ≤ 2 * (sr2lakNw L n : ℝ) := by exact_mod_cast hnw2
    push_cast
    have hm : (0 : ℝ) ≤ (sr2lakM L : ℝ) * (sr2lakQ L : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this hm]
  have hKs : ((sr2lakH L n : ℝ) + 1) * Sc / (sr2lakK L n : ℝ) ≤ (sr2LSlack : ℝ) / 4 :=
    sr2lak_K_spec L n
  have hK : (0 : ℝ) < (sr2lakK L n : ℝ) := by exact_mod_cast sr2lakK_pos L n
  have hloss2 : bp * (sr2lakH L n : ℝ) * Sc / (sr2lakK L n : ℝ) ≤ bw * (sr2LSlack : ℝ) / 2 := by
    have h1 : (sr2lakH L n : ℝ) * Sc / (sr2lakK L n : ℝ) ≤ (sr2LSlack : ℝ) / 4 := by
      refine le_trans ?_ hKs
      exact div_le_div_of_nonneg_right (by nlinarith [hSc0]) hK.le
    have hb0 : 0 ≤ bp := Nat.cast_nonneg _
    have h0 : 0 ≤ (sr2lakH L n : ℝ) * Sc / (sr2lakK L n : ℝ) := by positivity
    calc bp * (sr2lakH L n : ℝ) * Sc / (sr2lakK L n : ℝ)
        = bp * ((sr2lakH L n : ℝ) * Sc / (sr2lakK L n : ℝ)) := by ring
      _ ≤ (2 * bw) * ((sr2LSlack : ℝ) / 4) := mul_le_mul hbp2 h1 h0 (by linarith)
      _ = _ := by ring
  -- assemble
  have e : ∑ j, lam j * sr2lakzwG L n j =
      6 + bw * mB + bp * mc + bp * (sr2lakH L n : ℝ) * Sc / (sr2lakK L n : ℝ) := by
    have : ∀ j, lam j * sr2lakzwG L n j = lam j * 6 + bw * (lam j * Bs j) + bp * (lam j * c j) +
        lam j * (bp * (sr2lakH L n : ℝ) * Sc / (sr2lakK L n : ℝ)) := fun j => by
      simp only [sr2lakzwG, sr2lakzyE, Bs, c]; ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul, hsum]
    ring
  show ∑ j, lam j * sr2lakzwG L n j ≤ _
  rw [e]
  have hmc' : (bp - bw) * mc ≤ (bp - bw) * Sc :=
    mul_le_mul_of_nonneg_left hmc (by rw [hbp_eq]; positivity)
  have hbw0 : 0 ≤ bw := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hled hbw0
  nlinarith

include hk hL in
/-- **Block charges to a power of `N`**: for `G ≥ 0` with `Σ λ G ≤ b_w Z`, `0 ≤ Z ≤ 3`,
`2^{Σ_j ns_j G_j} ≤ 2^{6 + Σ G} N^{Z + 3 η/δ}`. -/
theorem sr2lakzw_powG (hbw : 0 < sr2lakBw L n) (hη : 0 < η) (hηm : η ≤ sr2lakEmax L)
    (hN : 1 ≤ N) (hdom : S.dom (es.map (srExchRate N))) (G : Fin L.nb → ℝ)
    (hG : ∀ j, 0 ≤ G j) {Z : ℝ} (hZ0 : 0 ≤ Z) (hZ3 : Z ≤ 3)
    (hmix : ∑ j, ((L.lam (es.map (srExchRate N)) j : ℚ) : ℝ) * G j ≤ (sr2lakBw L n : ℝ) * Z) :
    (2 : ℝ) ^ (∑ j, (sr2lakNs L n η N es j : ℝ) * G j) ≤
      (2 : ℝ) ^ (6 + ∑ j, G j) * (N : ℝ) ^ (Z + 3 * ((η / sr2lnksDel L : ℚ) : ℝ)) := by
  have hlam := hL.lam_nonneg _ hdom
  obtain ⟨hq0, hq1⟩ := sr2lakrk_q hk hL hη hηm
  have hq0' : (0 : ℝ) ≤ ((η / sr2lnksDel L : ℚ) : ℝ) := by exact_mod_cast hq0
  have hq1' : ((η / sr2lnksDel L : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hq1
  set q : ℝ := ((η / sr2lnksDel L : ℚ) : ℝ) with hqdef
  set ℓ := Nat.log2 N
  have hLr : sr2lnksLr L η N = ((ℓ : ℝ) + 1) * (1 + q) := by
    show ((((Nat.log2 N : ℚ) + 1) * (1 + η / sr2lnksDel L) : ℚ) : ℝ) = _
    simp only [hqdef]; push_cast; ring
  have hLr0 : 0 ≤ sr2lnksLr L η N := by rw [hLr]; positivity
  have hbwR : (0 : ℝ) < (sr2lakBw L n : ℝ) := by exact_mod_cast hbw
  have hsum : ∑ j, (sr2lakNs L n η N es j : ℝ) * G j ≤ sr2lnksLr L η N * Z + ∑ j, G j := by
    have h1 : (∑ j, (sr2lakNs L n η N es j : ℝ) * G j) * (sr2lakBw L n : ℝ) ≤
        (sr2lnksLr L η N * Z + ∑ j, G j) * (sr2lakBw L n : ℝ) := by
      calc (∑ j, (sr2lakNs L n η N es j : ℝ) * G j) * (sr2lakBw L n : ℝ)
          = ∑ j, ((sr2lakNs L n η N es j : ℝ) * (sr2lakBw L n : ℝ)) * G j := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ j, (((L.lam (es.map (srExchRate N)) j : ℚ) : ℝ) * sr2lnksLr L η N +
              (sr2lakBw L n : ℝ)) * G j :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (sr2lakrt_ns_le n hlam hLr0 j) (hG j)
        _ = sr2lnksLr L η N * (∑ j, ((L.lam (es.map (srExchRate N)) j : ℚ) : ℝ) * G j) +
              (sr2lakBw L n : ℝ) * ∑ j, G j := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ sr2lnksLr L η N * ((sr2lakBw L n : ℝ) * Z) + (sr2lakBw L n : ℝ) * ∑ j, G j := by
            gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right h1 hbwR
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hLZ : sr2lnksLr L η N * Z ≤ (ℓ : ℝ) * (Z + 3 * q) + 6 := by
    rw [hLr]
    have h1 : (ℓ : ℝ) * q * Z ≤ (ℓ : ℝ) * q * 3 := mul_le_mul_of_nonneg_left hZ3 (by positivity)
    have h2 : (1 + q) * Z ≤ 2 * 3 := mul_le_mul (by linarith) hZ3 hZ0 (by norm_num)
    nlinarith
  have hN2 : 2 ^ ℓ ≤ N := Nat.log2_self_le (by omega)
  have hx : 0 ≤ Z + 3 * q := by positivity
  calc (2 : ℝ) ^ (∑ j, (sr2lakNs L n η N es j : ℝ) * G j)
      ≤ (2 : ℝ) ^ ((6 + ∑ j, G j) + (ℓ : ℝ) * (Z + 3 * q)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = (2 : ℝ) ^ (6 + ∑ j, G j) * (2 : ℝ) ^ ((ℓ : ℝ) * (Z + 3 * q)) :=
        Real.rpow_add (by norm_num) _ _
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN2) hx

/-- The price constant `128 · 2^{b′ H Σ|c|} · 2^{6 + Σ G}`. -/
noncomputable def sr2lakzwC (L : Sr2LaySpec) (n : ℕ) : ℝ :=
  128 * (2 : ℝ) ^ ((sr2lakBp L n : ℝ) * (sr2lakH L n : ℝ) * sr2lakzwSc L) *
    (2 : ℝ) ^ (6 + ∑ j, sr2lakzwG L n j)

include hk hL in
theorem sr2lakzw_G_nonneg (j : Fin L.nb) : 0 ≤ sr2lakzwG L n j := by
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hb := sr2lakzl_bin_pos hr (hL.blk j)
  have hσ := sr2LSlack_pos
  have hb' : (0 : ℝ) ≤ ((sr2lakBinOf (L.blk j) : ℚ) : ℝ) := by exact_mod_cast (by linarith : (0 : ℚ) ≤ _)
  have hc := (sr2lakrk_cost_pos hk hL j).le
  have hSc0 : 0 ≤ sr2lakzwSc L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold sr2lakzwG sr2lakzyE
  positivity

include hk hL in
theorem sr2lakzwC_ge : 1 ≤ sr2lakzwC L n := by
  have hSc0 : 0 ≤ sr2lakzwSc L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((sr2lakBp L n : ℝ) * (sr2lakH L n : ℝ) * sr2lakzwSc L) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hG : 0 ≤ ∑ j, sr2lakzwG L n j := Finset.sum_nonneg fun j _ => sr2lakzw_G_nonneg hk hL n j
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (6 + ∑ j, sr2lakzwG L n j) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  unfold sr2lakzwC
  nlinarith

/-- The real arithmetic of the price. -/
theorem sr2lakzw_alg {o W Y Es Mt Sg Hb A Nz Nw : ℝ} (ho : 0 ≤ o) (hY : 0 ≤ Y) (hW0 : 0 ≤ W)
    (hO : o ≤ 4 * Y * (2 : ℝ) ^ Es) (hE : Es + Mt ≤ Sg + Hb) (hS : (2 : ℝ) ^ Sg ≤ A * Nz)
    (hW : W ≤ 32 * Nw) :
    o * (2 : ℝ) ^ Mt * W ≤ 128 * (2 : ℝ) ^ Hb * A * (Y * Nz * Nw) := by
  have h1 : o * (2 : ℝ) ^ Mt ≤ 4 * Y * (2 : ℝ) ^ (Es + Mt) := by
    rw [Real.rpow_add (by norm_num)]
    have := mul_le_mul_of_nonneg_right hO (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ Mt)
    linarith
  have h2 : (2 : ℝ) ^ (Es + Mt) ≤ (2 : ℝ) ^ Sg * (2 : ℝ) ^ Hb := by
    rw [← Real.rpow_add (by norm_num)]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hE
  have h3 : (2 : ℝ) ^ Sg * (2 : ℝ) ^ Hb ≤ A * Nz * (2 : ℝ) ^ Hb :=
    mul_le_mul_of_nonneg_right hS (by positivity)
  have h4 : o * (2 : ℝ) ^ Mt ≤ 4 * Y * (A * Nz * (2 : ℝ) ^ Hb) :=
    h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity))
  have h5 : 0 ≤ o * (2 : ℝ) ^ Mt := by positivity
  calc o * (2 : ℝ) ^ Mt * W ≤ (4 * Y * (A * Nz * (2 : ℝ) ^ Hb)) * (32 * Nw) :=
        mul_le_mul h4 hW hW0 (h5.trans h4)
    _ = _ := by ring

include hk hL in
/-- **The price field** at good digits of the recipe layout. -/
theorem sr2lakzw_price (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (h24 : (24 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) (hN : 1 ≤ N) {lim : Light.Limits}
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE)
    (φ : Sr2lakDig (sr2lakLay L n η N es))
    (hX : ((sr2lagRepsX φ).card : ℝ) * 17 ^ (sr2lakLay L n η N es).dX ≤
      2 * 2 ^ (17 * (sr2lakLay L n η N es).mF)) (K : ℕ) :
    ((sr2lagPts (numR := numR) (sr2lakLay L n η N es) φ π).nOut : ℝ) *
        (2 : ℝ) ^ ((((sr2lakM L * (sr2lakLay L n η N es).t : ℕ)) : ℝ) *
          incMixPrice (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ).1) * (2 : ℝ) ^ w ≤
      sr2lcPow (sr2lakzwC L n) K N (sr2fsF (S.st (es.map (srExchRate N))) -
        S.d (es.map (srExchRate N)) + sr2lakKη L n * η) := by
  have hdom := hpre.dom
  set xs := es.map (srExchRate N) with hxs
  have hσ := sr2LSlack_pos
  have hbw : 0 < sr2lakBw L n := by
    rcases Nat.eq_zero_or_pos (sr2lakBw L n) with h | h
    · rw [h] at hbig; norm_num at hbig
    · exact h
  have hbwR : (0 : ℝ) < (sr2lakBw L n : ℝ) := by exact_mod_cast hbw
  have hnP := sr2lakzw_nP hk hL n η N es hbw hη.le hN hdom hpre.pool.2.2.2.2.2.1
  have hO := sr2lakzy_nOut hk hL n η N es hbig hN hη.le φ (numR := numR) π hX hnP
  have hP := sr2lakzw_mtp hk hL n η N es φ
  have hmix := sr2lakzw_mixG hk hL n h24 hdom
  have hG0 := sr2lakzw_G_nonneg hk hL n
  set Z : ℝ := (((sr2fsF (S.st xs) - S.d xs - S.w xs : ℚ)) : ℝ) with hZ
  obtain ⟨parent, tt, -, hinv⟩ := hset xs hdom
  have hd := hinv.d_pos; have hX0 := hinv.X_nonneg; have hXw := hinv.X_le
  have hF3 := hF xs hdom
  have hZ3 : Z ≤ 3 := by
    have : sr2fsF (S.st xs) - S.d xs - S.w xs ≤ 3 := by linarith
    simp only [hZ]; exact_mod_cast this
  have hZ0 : 0 ≤ Z := by
    have h0 : 0 ≤ ∑ j, ((L.lam xs j : ℚ) : ℝ) * sr2lakzwG L n j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by exact_mod_cast hL.lam_nonneg xs hdom j) (hG0 j)
    by_contra h; push Not at h
    have : (sr2lakBw L n : ℝ) * Z < 0 := mul_neg_of_pos_of_neg hbwR h
    linarith
  have hpow := sr2lakzw_powG hk hL n η N es hbw hη hηm hN hdom (sr2lakzwG L n) hG0 hZ0 hZ3 hmix
  -- exponents
  have hE : sr2lakzyEs L n η N es + (((sr2lakM L * (sr2lakLay L n η N es).t : ℕ)) : ℝ) *
        incMixPrice (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ).1 ≤
      ∑ j, (sr2lakNs L n η N es j : ℝ) * sr2lakzwG L n j +
        (sr2lakBp L n : ℝ) * (sr2lakH L n : ℝ) * sr2lakzwSc L := by
    have e : ∑ j, (sr2lakNs L n η N es j : ℝ) * sr2lakzwG L n j = sr2lakzyEs L n η N es +
        ∑ j, (sr2lakNs L n η N es j : ℝ) * ((sr2lakBp L n : ℝ) * sr2lakCost L j +
          (sr2lakBp L n : ℝ) * (sr2lakH L n : ℝ) * sr2lakzwSc L / (sr2lakK L n : ℝ)) := by
      unfold sr2lakzyEs
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by unfold sr2lakzwG; ring
    rw [e]; linarith
  -- the order
  have hwo0 : (0 : ℚ) ≤ S.w xs := le_trans hX0 hXw
  have hw2 : (2 : ℝ) ^ w ≤ 32 * (N : ℝ) ^ (((S.w xs : ℚ)) : ℝ) := by
    have h1 : ((2 ^ w : ℕ) : ℝ) ≤ 32 * (srExpSizeExact N (S.w xs) : ℝ) := by
      exact_mod_cast hpre.ord.2
    have h2 := srExpSizeExact_le_rpow hN hwo0
    push_cast at h1
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have key := sr2lakzw_alg (Nat.cast_nonneg _) (by positivity) (by positivity) hO hE hpow hw2
  refine key.trans ?_
  -- to `sr2lcPow`
  set q : ℝ := ((η / sr2lnksDel L : ℚ) : ℝ)
  have hr : (η : ℝ) + (Z + 3 * q) + ((S.w xs : ℚ) : ℝ) ≤
      (((sr2fsF (S.st xs) - S.d xs + sr2lakKη L n * η : ℚ)) : ℝ) := by
    have hK := sr2lakrk_Kη hk hL n hη.le
    have hR : (0 : ℚ) ≤ ∑ j, |(L.blk j).s.R| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hδ := sr2laksg_del_pos hk hL
    have hq0 : (0 : ℚ) ≤ η / sr2lnksDel L := div_nonneg hη.le hδ.le
    have : η + 3 * (η / sr2lnksDel L) ≤ sr2lakKη L n * η := by nlinarith
    have hq' : (η : ℝ) + 3 * q ≤ ((sr2lakKη L n * η : ℚ) : ℝ) := by
      simp only [q]; exact_mod_cast this
    simp only [hZ]; push_cast at hq' ⊢; linarith
  have e1 : (N : ℝ) ^ ((η : ℚ) : ℝ) * (N : ℝ) ^ (Z + 3 * q) * (N : ℝ) ^ (((S.w xs : ℚ)) : ℝ) =
      (N : ℝ) ^ ((η : ℝ) + (Z + 3 * q) + ((S.w xs : ℚ) : ℝ)) := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
  rw [e1]
  have hC := sr2lakzwC_ge hk hL n
  calc 128 * (2 : ℝ) ^ ((sr2lakBp L n : ℝ) * (sr2lakH L n : ℝ) * sr2lakzwSc L) *
        (2 : ℝ) ^ (6 + ∑ j, sr2lakzwG L n j) *
        (N : ℝ) ^ ((η : ℝ) + (Z + 3 * q) + ((S.w xs : ℚ) : ℝ))
      ≤ sr2lakzwC L n * (N : ℝ) ^ ((((sr2fsF (S.st xs) - S.d xs + sr2lakKη L n * η : ℚ)) : ℝ)) := by
        unfold sr2lakzwC
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hr) (by positivity)
    _ ≤ _ := sr2lakrk_pow_ge (by linarith) K hN _

end Price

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
# W16(a) affine kind, piece C sizes: the `sz` field (`ModSr2LayAffineKindRecipeSzSz`)

Prefix `sr2lakzw` (continued). At the recipe layout every per-block width is at most a constant
`Wc` (`sr2lakzwWc L n`, independent of `η, N, es`), so with `T = Wc · nB`:
* `sr2lakzw_nd_le`: `nd ≤ (10 + 2^{Wc}(1 + Wc)) 2^{8T}`, and `nB ≤ Lr + nb ≤ 2 log₂ N + 2 + nb`
  makes it `≤ C N^{16 Wc}` (`sr2lakzw_nd_pow`);
* `sr2lakzw_rad_le`: `rad = 272 · nmax! ≤ 272 · Wc!`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

/-- The per-type widths entering the digit count. -/
def sr2lakzwWt (τ : Sr2lakTy) : ℕ :=
  τ.nF + τ.nO + τ.ap + τ.sp + τ.rl + τ.tp + τ.rt + τ.rho

/-- **The width constant** `Wc = 1 + Σ_j (widths_j + dX_j + dZ_j)`. -/
noncomputable def sr2lakzwWc (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  1 + ∑ j : Fin L.nb, (sr2lakzwWt (sr2lakTy L n j) + sr2lakDXk L n j.val + sr2lakDZk L n j.val)

theorem sr2lakzw_foldr_max_le (l : List ℕ) (c : ℕ) (h : ∀ x ∈ l, x ≤ c) : l.foldr max 0 ≤ c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons]
    exact max_le (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

section Wc

variable (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lakzw_Wc_ge (j : Fin L.nb) :
    sr2lakzwWt (sr2lakTy L n j) + sr2lakDXk L n j.val + sr2lakDZk L n j.val + 1 ≤
      sr2lakzwWc L n := by
  unfold sr2lakzwWc
  have := Finset.single_le_sum (f := fun j : Fin L.nb => sr2lakzwWt (sr2lakTy L n j) +
    sr2lakDXk L n j.val + sr2lakDZk L n j.val) (fun _ _ => Nat.zero_le _) (mem_univ j)
  omega

theorem sr2lakzw_nB_eq : (sr2lakLay L n η N es).nB = ∑ j : Fin L.nb, sr2lakNs L n η N es j := by
  have := sr2lakzg_blk_sum L n η N es (fun _ => 1)
  simpa using this

/-- A total of a per-type width bounded by `Wc` is at most `Wc · nB`. -/
theorem sr2lakzw_tot_le (f : Sr2lakTy → ℕ) {c : ℕ}
    (hf : ∀ j : Fin L.nb, f (sr2lakTy L n j) ≤ c) :
    (sr2lakLay L n η N es).tot f ≤ c * (sr2lakLay L n η N es).nB := by
  rw [sr2lakrt_tot, sr2lakzw_nB_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by rw [mul_comm c]; exact Nat.mul_le_mul_left _ (hf j)

theorem sr2lakzw_blk_le (g : ℕ → ℕ) {c : ℕ} (hg : ∀ j : Fin L.nb, g j.val ≤ c) :
    ∑ β ∈ range (sr2lakBlks L n η N es).length, g ((sr2lakBlks L n η N es).getD β 0) ≤
      c * (sr2lakLay L n η N es).nB := by
  rw [sr2lakrk_blkSum, sr2lakzw_nB_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by rw [mul_comm c]; exact Nat.mul_le_mul_left _ (hg j)

/-- `nmax ≤ Wc`. -/
theorem sr2lakzw_nmax_le : (sr2lakLay L n η N es).nmax ≤ sr2lakzwWc L n := by
  unfold Sr2lakLay.nmax
  refine sr2lakzw_foldr_max_le _ _ fun x hx => ?_
  obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hx
  obtain ⟨h, hty⟩ := sr2lakzm_ty_eq n η N es (List.mem_range.1 hβ)
  rw [hty]
  have := sr2lakzw_Wc_ge L n ⟨_, h⟩
  unfold sr2lakzwWt at this
  exact max_le (by omega) (by omega)

/-- **`rad ≤ 272 · Wc!`**. -/
theorem sr2lakzw_rad_le : sr2lagRad (sr2lakLay L n η N es) ≤ 272 * Nat.factorial (sr2lakzwWc L n) :=
  Nat.mul_le_mul_left _ (Nat.factorial_le (sr2lakzw_nmax_le L n η N es))

/-- `x ≤ 2^x`, `x² ≤ 4^x`. -/
theorem sr2lakzw_sq_le (x : ℕ) : x * x ≤ 2 ^ (2 * x) := by
  have := Nat.lt_two_pow_self (n := x)
  calc x * x ≤ 2 ^ x * 2 ^ x := Nat.mul_le_mul this.le this.le
    _ = 2 ^ (2 * x) := by rw [← pow_add]; ring_nf

/-- **The digit count** `nd ≤ (10 + 2^{Wc}(1 + Wc)) 2^{8 Wc nB}`. -/
theorem sr2lakzw_nd_le :
    sr2lagND (sr2lakLay L n η N es) ≤
      (10 + 2 ^ sr2lakzwWc L n * (1 + sr2lakzwWc L n)) *
        2 ^ (8 * (sr2lakzwWc L n * (sr2lakLay L n η N es).nB)) := by
  set lay := sr2lakLay L n η N es with hlay
  set W := sr2lakzwWc L n
  set T := W * lay.nB with hT
  have hW1 : 1 ≤ W := by unfold W sr2lakzwWc; omega
  have hge := sr2lakzw_Wc_ge L n
  have tl : ∀ f : Sr2lakTy → ℕ, (∀ j : Fin L.nb, f (sr2lakTy L n j) ≤ W) → lay.tot f ≤ T :=
    fun f hf => sr2lakzw_tot_le L n η N es f hf
  have hmF : lay.mF ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hSP : lay.SP ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hAP : lay.AP ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hRL : lay.RL ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hTP : lay.TP ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hRT : lay.RT ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hRHO : lay.tot (·.rho) ≤ T := tl _ fun j => by
    have := hge j; unfold sr2lakzwWt at this; show (sr2lakTy L n j).rho ≤ W; omega
  have hFF : lay.tot (fun τ => 1 + τ.nF) ≤ T := tl _ fun j => by
    have := hge j; unfold sr2lakzwWt at this; omega
  have hdX : lay.dX ≤ T := sr2lakzw_blk_le L n η N es (sr2lakDXk L n) fun j => by
    have := hge j; omega
  have hdZ : lay.dZ ≤ T := sr2lakzw_blk_le L n η N es (sr2lakDZk L n) fun j => by
    have := hge j; omega
  have hOF : lay.tot (fun τ => 2 ^ (τ.ap + τ.tp) * (1 + τ.nO)) ≤ 2 ^ W * (1 + W) * lay.nB :=
    sr2lakzw_tot_le L n η N es _ fun j => by
      have := hge j; unfold sr2lakzwWt at this
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) (by omega)
  have hnB : lay.nB ≤ T := Nat.le_mul_of_pos_left _ hW1
  have hdIn : lay.dIn ≤ 7 * T := by unfold Sr2lakLay.dIn; omega
  have hlab : lay.labS ≤ 2 ^ (7 * T) := by
    unfold Sr2lakLay.labS
    calc 2 ^ lay.AP * 17 ^ lay.SP * 2 ^ lay.RL ≤ 2 ^ T * 32 ^ T * 2 ^ T :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hAP)
            ((Nat.pow_le_pow_left (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) hSP)))
            (Nat.pow_le_pow_right (by norm_num) hRL)
      _ = 2 ^ (7 * T) := by
          rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have e : sr2lagND lay = lay.mF * lay.dX + lay.tot (·.rho) * lay.dIn + lay.SP * lay.dX +
      lay.labS * lay.tot (fun τ => 1 + τ.nF) +
      lay.tot (fun τ => 2 ^ (τ.ap + τ.tp) * (1 + τ.nO)) := rfl
  rw [e]
  have hTT := sr2lakzw_sq_le T
  have h2T : T ≤ 2 ^ T := (Nat.lt_two_pow_self).le
  have hp1 : 2 ^ (2 * T) ≤ 2 ^ (8 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp2 : 2 ^ (7 * T) * 2 ^ T = 2 ^ (8 * T) := by rw [← pow_add]; congr 1; ring
  have hp3 : 2 ^ T ≤ 2 ^ (8 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have a1 : lay.mF * lay.dX ≤ 2 ^ (8 * T) := (Nat.mul_le_mul hmF hdX).trans (hTT.trans hp1)
  have a2 : lay.tot (·.rho) * lay.dIn ≤ 7 * 2 ^ (8 * T) := by
    calc lay.tot (·.rho) * lay.dIn ≤ T * (7 * T) := Nat.mul_le_mul hRHO hdIn
      _ = 7 * (T * T) := by ring
      _ ≤ 7 * 2 ^ (8 * T) := Nat.mul_le_mul_left _ (hTT.trans hp1)
  have a3 : lay.SP * lay.dX ≤ 2 ^ (8 * T) := (Nat.mul_le_mul hSP hdX).trans (hTT.trans hp1)
  have a4 : lay.labS * lay.tot (fun τ => 1 + τ.nF) ≤ 2 ^ (8 * T) := by
    rw [← hp2]; exact Nat.mul_le_mul hlab (hFF.trans h2T)
  have a5 : lay.tot (fun τ => 2 ^ (τ.ap + τ.tp) * (1 + τ.nO)) ≤
      2 ^ W * (1 + W) * 2 ^ (8 * T) :=
    hOF.trans (Nat.mul_le_mul_left _ (hnB.trans (h2T.trans hp3)))
  nlinarith

end Wc


section Pow

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The digit-count constant. -/
noncomputable def sr2lakzwCnd (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  (10 + 2 ^ sr2lakzwWc L n * (1 + sr2lakzwWc L n)) * 2 ^ (8 * sr2lakzwWc L n * (2 + L.nb))

include hk hL in
/-- `nB ≤ 2 log₂ N + 2 + nb`. -/
theorem sr2lakzw_nB_log (hbw : 1 ≤ sr2lakBw L n) (hη : 0 < η) (hηm : η ≤ sr2lakEmax L)
    (hdom : S.dom (es.map (srExchRate N))) :
    (sr2lakLay L n η N es).nB ≤ 2 * Nat.log2 N + 2 + L.nb := by
  have h := sr2lakzt_nB_le hk hL n hbw hη.le hdom
  obtain ⟨hq0, hq1⟩ := sr2lakrk_q hk hL hη hηm
  have hLr : sr2lnksLr L η N ≤ 2 * ((Nat.log2 N : ℝ) + 1) := by
    show ((((Nat.log2 N : ℚ) + 1) * (1 + η / sr2lnksDel L) : ℚ) : ℝ) ≤ _
    have : (((Nat.log2 N : ℚ) + 1) * (1 + η / sr2lnksDel L)) ≤ 2 * ((Nat.log2 N : ℚ) + 1) := by
      have : (0 : ℚ) ≤ (Nat.log2 N : ℚ) + 1 := by positivity
      nlinarith
    exact_mod_cast this
  have : ((sr2lakLay L n η N es).nB : ℝ) ≤ ((2 * Nat.log2 N + 2 + L.nb : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast this

include hk hL in
/-- **`nd ≤ Cnd · N^{16 Wc}`**. -/
theorem sr2lakzw_nd_pow (hbw : 1 ≤ sr2lakBw L n) (hη : 0 < η) (hηm : η ≤ sr2lakEmax L)
    (hN : 1 ≤ N) (hdom : S.dom (es.map (srExchRate N))) :
    sr2lagND (sr2lakLay L n η N es) ≤ sr2lakzwCnd L n * N ^ (16 * sr2lakzwWc L n) := by
  have h1 := sr2lakzw_nd_le L n η N es
  have h2 := sr2lakzw_nB_log hk hL n η N es hbw hη hηm hdom
  set W := sr2lakzwWc L n
  have hN2 : 2 ^ Nat.log2 N ≤ N := Nat.log2_self_le (by omega)
  have h3 : 2 ^ (8 * (W * (sr2lakLay L n η N es).nB)) ≤
      2 ^ (8 * W * (2 + L.nb)) * N ^ (16 * W) := by
    calc 2 ^ (8 * (W * (sr2lakLay L n η N es).nB))
        ≤ 2 ^ (8 * W * (2 + L.nb) + Nat.log2 N * (16 * W)) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have := Nat.mul_le_mul_left (8 * W) h2
          nlinarith
      _ = 2 ^ (8 * W * (2 + L.nb)) * (2 ^ Nat.log2 N) ^ (16 * W) := by rw [pow_add, ← pow_mul]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN2 _)
  unfold sr2lakzwCnd
  calc _ ≤ _ := h1
    _ ≤ (10 + 2 ^ W * (1 + W)) * (2 ^ (8 * W * (2 + L.nb)) * N ^ (16 * W)) :=
        Nat.mul_le_mul_left _ h3
    _ = _ := by ring

end Pow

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
# W16(a) affine kind, piece C: `sr2lakas_C` from the size facts (`ModSr2LayAffineKindRecipeCAsm`)

Prefix `sr2lakrca`. The layout-rate half of `Sr2lakaCObl` (`cross`, `rateT`, `rateS`, `key`) is
proved here from `sr2lakrt_rates` and `sr2lakrk_key`. The other half, the positive and
degenerate size facts, is stated as `Sr2lakrcaSizeObl`. `sr2lakrca_C` then derives the
conclusion of `sr2lakas_C` from the size obligation for all large `n`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- **The size half of piece C's obligation** (positive and degenerate sizes, each given
`Sr2lakaGoodInj`/`Sr2lakaGoodInjD`: P-injectivity and few fixed-orbit representatives at good
digits). -/
def Sr2lakrcaSizeObl (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (Dn : ℚ → ℕ → List ℕ → ℕ)
    (T : Sr2lakTestsT L n) : Prop :=
  ∀ η : ℚ, 0 < η → η ≤ sr2lakEmax L → ∃ (N0 : ℕ) (C0 : ℝ) (K0 : ℕ), 1 ≤ N0 ∧ 1 ≤ C0 ∧
    ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
      (∀ (hR : 0 < numR) (hJ : 0 < numJ),
        Sr2lakaGoodInj (sr2lakRecipeOf S L n Dn T) η N es inst π (Sr2lcRd.ofCsr csr) hR hJ →
        Sr2lakaPosC S L (sr2lakMenu L n) (sr2lakRecipeOf S L n Dn T) η N es (sr2lakKη L n * η)
          C0 K0 inst π (Sr2lcRd.ofCsr csr) hR hJ) ∧
      (¬ (0 < numR ∧ 0 < numJ) →
        Sr2lakaGoodInjD (sr2lakRecipeOf S L n Dn T) η N es inst π (Sr2lcRd.ofCsr csr) →
        Sr2lakaDegC S L (sr2lakMenu L n) (sr2lakRecipeOf S L n Dn T) η N es (sr2lakKη L n * η)
          C0 K0 inst π (Sr2lcRd.ofCsr csr))

section C

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)

include hk hL in
/-- **Piece C's obligation at one `n`** from its size half (`8 ≤ b_w σ`). -/
theorem sr2lakrca_obl {n : ℕ} (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    {Dn : ℚ → ℕ → List ℕ → ℕ} {T : Sr2lakTestsT L n} (hsz : Sr2lakrcaSizeObl S L n Dn T) :
    Sr2lakaCObl S L n Dn T := by
  intro η hη hηm
  have hσ := sr2LSlack_pos
  have hbw : 0 < sr2lakBw L n := by
    by_contra h
    have h0 : sr2lakBw L n = 0 := by omega
    rw [h0] at hbig; norm_num at hbig
  obtain ⟨N0, C0, K0, hN0, hC0, hS⟩ := hsz η hη hηm
  obtain ⟨N1, K1, hN1, hR⟩ := sr2lakrt_rates hk hL n hbw hη hηm
  set C2 : ℝ := 4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ))
  have hC2 : 0 ≤ C2 := by positivity
  refine ⟨max N0 N1, max C0 C2, max K0 K1, le_max_of_le_left hN0, le_max_of_le_left hC0,
    fun lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre => ?_⟩
  have hN0' : N0 ≤ N := le_of_max_le_left hN
  have hN1' : N1 ≤ N := le_of_max_le_right hN
  have hN : 1 ≤ N := hN0.trans hN0'
  have hdom := hpre.dom
  obtain ⟨hcr, hrT, hrS⟩ := hR N es hN1' hdom
  have hC0' : (0 : ℝ) ≤ C0 := by linarith
  obtain ⟨hP, hD⟩ := hS lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN0' hpre
  refine ⟨⟨hcr.trans (Nat.mul_le_mul_right _ (le_max_right _ _)), hrT, hrS, ?_⟩,
    fun hR' hJ' hg => sr2laka_posC_mono hN hC0' (le_max_left _ _) (le_max_left _ _)
      (hP hR' hJ' hg),
    fun hn hg => sr2laka_degC_mono hN hC0' (le_max_left _ _) (le_max_left _ _) (hD hn hg)⟩
  exact (sr2lakrk_key hk hL n hbig hη hηm hN hdom (max K0 K1)).trans
    (sr2lakom_pow_le hC2 (le_max_right _ _) le_rfl hN _)

include hk hL in
/-- **`sr2lakas_C` from the size obligation.** -/
theorem sr2lakrca_C
    (hsz : ∃ n0, ∀ n ≥ n0, ∀ (Dn : ℚ → ℕ → List ℕ → ℕ) (T : Sr2lakTestsT L n),
      Sr2lakrcaSizeObl S L n Dn T) :
    ∃ n0, ∀ n ≥ n0, ∀ (Dn : ℚ → ℕ → List ℕ → ℕ) (T : Sr2lakTestsT L n),
      Sr2lakaCObl S L n Dn T := by
  obtain ⟨n0, h0⟩ := hsz
  obtain ⟨n1, h1⟩ := sr2lakrk_bw_big hk hL
  exact ⟨max n0 n1, fun n hn Dn T =>
    sr2lakrca_obl hk hL (h1 n (le_of_max_le_right hn)) (h0 n (le_of_max_le_left hn) Dn T)⟩

end C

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
# W16(a) affine kind, piece C sizes: assembly (`ModSr2LayAffineKindRecipeSzAsm`)

Prefix `sr2lakzz`.
* `sr2lakzz_size`: `Sr2lakoSizeOK` of any family whose frames carry a menu entry with base `M`
  and power `t` of the recipe layout and whose tile is the recipe tile, from the residual fields
  (`tlog`, `tsz` from `sr2lakzt_t_le`/`sr2lakzs_tsz`; `hist` from `sr2lakzs_hist`; `isize` from the
  price via `sr2lnky_isize`).
* `sr2lakzz_Csz`: `(∃ n0, ∀ n ≥ n0, Sr2lakzzObl S L n) →` the conclusion of `sr2lakas_Csz`
  (frame sizes from `sr2lakzf_frame`; `n0` from `sr2lakrk_bw_big`, `sr2lakzr_spare L 13`,
  `sr2lakrk_bw_ge 1`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

set_option linter.unusedSectionVars false

section Rest

variable (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (η : ℚ) (C0 : ℝ) (K0 : ℕ)
  {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
  (rd : Sr2lcRd numI w)

/-- **The residual size fields** of a family (`price`, `work`, `sizes`, `sz` of `Sr2lakoSizeOK`). -/
structure Sr2lakzzRest (fam : Sr2lcFam numR numJ w nP) : Prop where
  price : ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ((fam.frame φ).nOut : ℝ) *
      (2 : ℝ) ^ ((((fam.frame φ).ent.2 * (fam.frame φ).t : ℕ) : ℝ) *
      incMixPrice (fam.frame φ).ent.1) * (2 : ℝ) ^ w ≤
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

end Rest

/-- **The residual obligation at `n`**: for every estimator and slack, the residual fields of the
positive family (at GoodInj) and of the degenerate family (at GoodInjD). -/
def Sr2lakzzObl (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) : Prop :=
  ∀ (Dn : ℚ → ℕ → List ℕ → ℕ) (T : Sr2lakTestsT L n) (η : ℚ), 0 < η → η ≤ sr2lakEmax L →
    ∃ (N0 : ℕ) (C0 : ℝ) (K0 : ℕ), 1 ≤ N0 ∧ 1 ≤ C0 ∧
    ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
      (∀ (hR : 0 < numR) (hJ : 0 < numJ),
        Sr2lakaGoodInj (sr2lakRecipeOf S L n Dn T) η N es inst π (Sr2lcRd.ofCsr csr) hR hJ →
        Sr2lakzzRest S L N es (sr2lakKη L n * η) C0 K0 inst π (Sr2lcRd.ofCsr csr)
          (sr2lakFamOf ((sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)).fd η N es inst π
            (Sr2lcRd.ofCsr csr) hR hJ) inst π (Sr2lcRd.ofCsr csr))) ∧
      (¬ (0 < numR ∧ 0 < numJ) →
        Sr2lakaGoodInjD (sr2lakRecipeOf S L n Dn T) η N es inst π (Sr2lcRd.ofCsr csr) →
        Sr2lakzzRest S L N es (sr2lakKη L n * η) C0 K0 inst π (Sr2lcRd.ofCsr csr)
          (sr2lakDegFam (w := w) ((sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)).deg η N es inst π
            (Sr2lcRd.ofCsr csr)) π))

/-- The assembled `C0`. -/
noncomputable def sr2lakzzC (C0 : ℝ) : ℝ := 10 * C0 + 32

/-- The assembled `K0`. -/
noncomputable def sr2lakzzK (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (K0 : ℕ) : ℕ :=
  K0 + sr2lakM L * sr2lakztC L + sr2lakzsKs L n η

/-- Every factor of an affine menu is admissible (as `sr2la_menuFactor_ok`). -/
theorem sr2lakzz_factorOK {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {f : IncFactor} (hf : Sr2laMenuFactor L f) : sr2FactorOK f := by
  rcases hf with ⟨j, a, pw, k, h, rfl⟩ | ⟨l, w, c, k, rfl, hl, hw, hc⟩
  · exact sr2la_factorOK hL h k
  · exact ⟨hl, hw, hc⟩

section Size

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- **`Sr2lakoSizeOK` from the residual fields**, for any family with the recipe's entries,
power and tile. -/
theorem sr2lakzz_size (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbw : 1 ≤ sr2lakBw L n) (hn : 0 < sr2lakNw L n) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ} {lim : Limits}
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE)
    {fam : Sr2lcFam numR numJ w nP}
    (hent : ∀ φ, (fam.frame φ).ent ∈ sr2lakMenu L n ∧ (fam.frame φ).ent.2 = sr2lakM L ∧
      (fam.frame φ).t = (sr2lakLay L n η N es).t)
    (htile : fam.tile = sr2lakTile S η N es) {C0 : ℝ} (hC0 : 1 ≤ C0) {K0 : ℕ}
    (hR : Sr2lakzzRest S L N es (sr2lakKη L n * η) C0 K0 inst π (Sr2lcRd.ofCsr csr) fam) :
    Sr2lakoSizeOK S L N es (sr2lakKη L n * η) (sr2lakzzC C0) (sr2lakzzK L n η K0) inst π
      (Sr2lcRd.ofCsr csr) fam := by
  have hdom := hpre.dom
  have hC0' : (0 : ℝ) ≤ C0 := by linarith
  have hK : K0 ≤ sr2lakzzK L n η K0 := by unfold sr2lakzzK; omega
  have hCC : C0 ≤ sr2lakzzC C0 := by unfold sr2lakzzC; linarith
  have hNK : N ^ K0 ≤ N ^ sr2lakzzK L n η K0 := Nat.pow_le_pow_right hN hK
  have htl := sr2lakzt_t_le hk hL n hbw hη.le hηm hdom
  have hM := sr2lakM_pos L
  have hKt : sr2lakM L * sr2lakztC L ≤ sr2lakzzK L n η K0 := by unfold sr2lakzzK; omega
  have hKs : sr2lakzsKs L n η ≤ sr2lakzzK L n η K0 := by unfold sr2lakzzK; omega
  refine
    { price := fun φ hφ => (hR.price φ hφ).trans (sr2lakom_pow_le hC0' hCC hK hN _)
      tlog := fun φ hφ => ?_
      tsz := fun φ hφ => ?_
      hist := ?_
      isize := fun φ hφ => ?_
      work := fun φ hφ => (hR.work φ hφ).trans (sr2lakom_pow_le hC0' hCC hK hN _)
      sizes := hR.sizes
      sz := ?_ }
  · rw [(hent φ).2.1, (hent φ).2.2]
    calc sr2lakM L * (sr2lakLay L n η N es).t
        ≤ sr2lakM L * (sr2lakztC L * (Nat.log2 N + 1)) := Nat.mul_le_mul_left _ htl
      _ = sr2lakM L * sr2lakztC L * (Nat.log2 N + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hKt
  · rw [(hent φ).2.1, (hent φ).2.2]
    refine ⟨htl.trans (Nat.mul_le_mul_right _ ?_), sr2lakzs_tsz hk hL n hset hF hn hη.le hdom
      hpre.size hKs⟩
    exact (Nat.le_mul_of_pos_left _ hM).trans hKt
  · rw [htile]
    obtain ⟨a, b, c, d⟩ := sr2lakzs_hist hset hF hη hN hdom hpre.size hpre.ord
      (kη := sr2lakKη L n) (by unfold sr2lakKη; omega)
    refine ⟨a, b, c, d.trans ?_⟩
    exact sr2lakom_pow_le (by norm_num) (by unfold sr2lakzzC; linarith) (Nat.zero_le _) hN _
  · have hok : ∀ f ∈ (fam.frame φ).ent.1, sr2FactorOK f := fun f hf =>
      sr2lakzz_factorOK hL (sr2lakMenu_factor L n _ (hent φ).1 f hf)
    have ht : 1 ≤ (fam.frame φ).t := by rw [(hent φ).2.2]; exact le_max_left _ _
    have h9 := sr2lnky_isize (fam.frame φ) hok ht w (hR.price φ hφ)
    rw [sr2lnkw_pow_smul] at h9
    exact h9.trans (sr2lakom_pow_le (by positivity) (by unfold sr2lakzzC; linarith) hK hN _)
  · obtain ⟨a, b, c, d⟩ := hR.sz
    exact ⟨a.trans hNK, b.trans hNK, fun φ hφ =>
      ⟨(c φ hφ).1.trans hNK, (c φ hφ).2.1.trans hNK, (c φ hφ).2.2⟩, d.trans hNK⟩

end Size

section Csz

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)

include hk hL in
/-- **The size half at one `n`** from the residual obligation. -/
theorem sr2lakzz_obl (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) {n : ℕ}
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    (hsp : (13 : ℚ) ≤ ((sr2lakBp L n : ℚ) - sr2lakBw L n) * sr2LSlack)
    (hbw : 1 ≤ sr2lakBw L n) (hO : Sr2lakzzObl S L n)
    (Dn : ℚ → ℕ → List ℕ → ℕ) (T : Sr2lakTestsT L n) : Sr2lakrcaSizeObl S L n Dn T := by
  have hn : 0 < sr2lakNw L n := by
    rcases Nat.eq_zero_or_pos (sr2lakNw L n) with h | h
    · have : sr2lakBw L n = 0 := by unfold sr2lakBw sr2lakBp; rw [h, zero_mul]
      omega
    · exact h
  intro η hη hηm
  obtain ⟨N0, C0, K0, hN0, hC0, hS⟩ := hO Dn T η hη hηm
  refine ⟨N0, sr2lakzzC C0, sr2lakzzK L n η K0, hN0, by unfold sr2lakzzC; linarith,
    fun lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre => ?_⟩
  have hN1 : 1 ≤ N := hN0.trans hN
  obtain ⟨hP, hD⟩ := hS lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre
  have hfr := fun φ => sr2lakzf_frame hk hL n hbig hsp hn hη.le hpre φ
  refine ⟨fun hR hJ hg => ⟨fun φ _ => hfr φ, ?_⟩, fun hnd hg => ⟨fun φ _ => hfr φ, ?_⟩⟩
  · exact sr2lakzz_size hk hL n hset hF hbw hn hη hηm hN1 hpre
      (fun φ => ⟨sr2lakzm_ent_mem hk hL n η N es φ, rfl, rfl⟩) rfl hC0 (hP hR hJ hg)
  · exact sr2lakzz_size hk hL n hset hF hbw hn hη hηm hN1 hpre
      (fun φ => ⟨sr2lakzm_ent_mem hk hL n η N es φ, rfl, rfl⟩) rfl hC0 (hD hnd hg)

include hk hL in
/-- **`sr2lakas_Csz` from the residual obligation.** -/
theorem sr2lakzz_Csz (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hO : ∃ n0, ∀ n ≥ n0, Sr2lakzzObl S L n) :
    ∃ n0, ∀ n ≥ n0, ∀ (Dn : ℚ → ℕ → List ℕ → ℕ) (T : Sr2lakTestsT L n),
      Sr2lakrcaSizeObl S L n Dn T := by
  obtain ⟨n0, h0⟩ := hO
  obtain ⟨n1, h1⟩ := sr2lakrk_bw_big hk hL
  obtain ⟨n2, h2⟩ := sr2lakzr_spare L 13
  obtain ⟨n3, h3⟩ := sr2lakrk_bw_ge hk hL 1
  refine ⟨max (max n0 n1) (max n2 n3), fun n hn Dn T => ?_⟩
  have g0 : n0 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have g1 : n1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have g2 : n2 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have g3 : n3 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  exact sr2lakzz_obl hk hL hset hF (h1 n g1) (h2 n g2) (h3 n g3) (h0 n g0) Dn T

end Csz

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2lakzu` (main-assigned split of `Sr2lakzzRest`). The residual of `sr2lakas_Csz` is split:
`sr2lakzu_obl` combines the three into `Sr2lakzzObl` (constants by `max`, monotonicity).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

section F

variable (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (η : ℚ) (C0 : ℝ) (K0 : ℕ)
  {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
  (rd : Sr2lcRd numI w)

/-- The `work` field of `Sr2lakoSizeOK`. -/
def Sr2lakzuWorkF (fam : Sr2lcFam numR numJ w nP) : Prop :=
  ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB →
    (sr2lcWork inst (fam.pv π) rd (fam.frame φ) (fam.tups φ sr2lcξ0).length : ℝ) ≤
      sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + η)

/-- The `sizes` field of `Sr2lakoSizeOK`. -/
def Sr2lakzuSizesF (fam : Sr2lcFam numR numJ w nP) : Prop :=
  ∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ∀ ξ, ∀ c ∈ fam.tups φ ξ,
    let cs := sr2stChild S L N es c.sig c.pop false
    c.cI ≤ srExpSizeExact N (cs.A - cs.X + sr2LSlack / 4 + η) ∧
      c.cJ ≤ srExpSizeExact N (cs.B - cs.G + sr2LSlack / 4 + η) ∧
      c.ti.capA ≤ srExpSizeExact N (cs.A + sr2LSlack / 4 + η)

/-- The `price` and `sz` fields of `Sr2lakoSizeOK`. -/
def Sr2lakzuPSF (fam : Sr2lcFam numR numJ w nP) : Prop :=
  (∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB → ((fam.frame φ).nOut : ℝ) *
      (2 : ℝ) ^ ((((fam.frame φ).ent.2 * (fam.frame φ).t : ℕ) : ℝ) *
      incMixPrice (fam.frame φ).ent.1) * (2 : ℝ) ^ w ≤
    sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + η)) ∧
  (fam.nd ≤ N ^ K0 ∧ fam.rad ≤ N ^ K0 ∧ (∀ φ, fam.pe (sr2lcDigits φ) ≤ fam.peB →
    ((fam.frame φ).nCls ≤ N ^ K0 ∧ (fam.frame φ).nOut ≤ N ^ K0 ∧
      (fam.frame φ).nCls ≤ numR * fam.nPv)) ∧ fam.nPv ≤ N ^ K0)

end F

def Sr2lakzuWork (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) : Prop :=
  ∀ (Dn : ℚ → ℕ → List ℕ → ℕ) (T : Sr2lakTestsT L n) (η : ℚ), 0 < η → η ≤ sr2lakEmax L →
    ∃ (N0 : ℕ) (C0 : ℝ) (K0 : ℕ), 1 ≤ N0 ∧ 1 ≤ C0 ∧
    ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
      (∀ (hR : 0 < numR) (hJ : 0 < numJ),
        Sr2lakaGoodInj (sr2lakRecipeOf S L n Dn T) η N es inst π (Sr2lcRd.ofCsr csr) hR hJ →
        Sr2lakzuWorkF S N es (sr2lakKη L n * η) C0 K0 inst π (Sr2lcRd.ofCsr csr)
          (sr2lakFamOf ((sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)).fd η N es inst π
            (Sr2lcRd.ofCsr csr) hR hJ) inst π (Sr2lcRd.ofCsr csr))) ∧
      (¬ (0 < numR ∧ 0 < numJ) →
        Sr2lakaGoodInjD (sr2lakRecipeOf S L n Dn T) η N es inst π (Sr2lcRd.ofCsr csr) →
        Sr2lakzuWorkF S N es (sr2lakKη L n * η) C0 K0 inst π (Sr2lcRd.ofCsr csr)
          (sr2lakDegFam (w := w) ((sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)).deg η N es
            inst π (Sr2lcRd.ofCsr csr)) π))

/-- The `sizes` obligation at `n` (positive family; the degenerate one is vacuous). -/
def Sr2lakzuSizes (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) : Prop :=
  ∀ (Dn : ℚ → ℕ → List ℕ → ℕ) (T : Sr2lakTestsT L n) (η : ℚ), 0 < η → η ≤ sr2lakEmax L →
    ∃ (N0 : ℕ) (C0 : ℝ) (K0 : ℕ), 1 ≤ N0 ∧ 1 ≤ C0 ∧
    ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
      (∀ (hR : 0 < numR) (hJ : 0 < numJ),
        Sr2lakaGoodInj (sr2lakRecipeOf S L n Dn T) η N es inst π (Sr2lcRd.ofCsr csr) hR hJ →
        Sr2lakzuSizesF S L N es (sr2lakKη L n * η)
          (sr2lakFamOf ((sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)).fd η N es inst π
            (Sr2lcRd.ofCsr csr) hR hJ) inst π (Sr2lcRd.ofCsr csr))) ∧
      (¬ (0 < numR ∧ 0 < numJ) →
        Sr2lakaGoodInjD (sr2lakRecipeOf S L n Dn T) η N es inst π (Sr2lcRd.ofCsr csr) →
        Sr2lakzuSizesF S L N es (sr2lakKη L n * η)
          (sr2lakDegFam (w := w) ((sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)).deg η N es
            inst π (Sr2lcRd.ofCsr csr)) π))

def Sr2lakzuPS (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) : Prop :=
  ∀ (Dn : ℚ → ℕ → List ℕ → ℕ) (T : Sr2lakTestsT L n) (η : ℚ), 0 < η → η ≤ sr2lakEmax L →
    ∃ (N0 : ℕ) (C0 : ℝ) (K0 : ℕ), 1 ≤ N0 ∧ 1 ≤ C0 ∧
    ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
      (∀ (hR : 0 < numR) (hJ : 0 < numJ),
        Sr2lakaGoodInj (sr2lakRecipeOf S L n Dn T) η N es inst π (Sr2lcRd.ofCsr csr) hR hJ →
        Sr2lakzuPSF S N es (sr2lakKη L n * η) C0 K0
          (sr2lakFamOf ((sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)).fd η N es inst π
            (Sr2lcRd.ofCsr csr) hR hJ) inst π (Sr2lcRd.ofCsr csr))) ∧
      (¬ (0 < numR ∧ 0 < numJ) →
        Sr2lakaGoodInjD (sr2lakRecipeOf S L n Dn T) η N es inst π (Sr2lcRd.ofCsr csr) →
        Sr2lakzuPSF S N es (sr2lakKη L n * η) C0 K0
          (sr2lakDegFam (w := w) ((sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)).deg η N es
            inst π (Sr2lcRd.ofCsr csr)) π))

/-- The degenerate family has no tuples, so its `sizes` field is vacuous. -/
theorem sr2lakzu_sizes_deg (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (η : ℚ)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (rd : Sr2lcRd numI w) (d : Sr2lakDeg numR numJ nP) :
    Sr2lakzuSizesF S L N es η (sr2lakDegFam (w := w) d π) :=
  fun _ _ _ c hc => absurd hc (List.not_mem_nil)



/-- **The residual from its three parts.** -/
theorem sr2lakzu_obl {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} (hP : Sr2lakzuPS S L n)
    (hW : Sr2lakzuWork S L n) (hZ : Sr2lakzuSizes S L n) : Sr2lakzzObl S L n := by
  intro Dn T η hη hηm
  obtain ⟨N1, C1, K1, hN1, hC1, h1⟩ := hP Dn T η hη hηm
  obtain ⟨N2, C2, K2, hN2, hC2, h2⟩ := hW Dn T η hη hηm
  obtain ⟨N3, -, -, -, -, h3⟩ := hZ Dn T η hη hηm
  refine ⟨max N1 (max N2 N3), max C1 C2, max K1 K2, le_max_of_le_left hN1,
    le_max_of_le_left hC1, fun lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre => ?_⟩
  have g1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have g2 : N2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have g3 : N3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN : 1 ≤ N := hN1.trans g1
  obtain ⟨p1, d1⟩ := h1 lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE g1 hpre
  obtain ⟨p2, d2⟩ := h2 lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE g2 hpre
  obtain ⟨p3, -⟩ := h3 lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE g3 hpre
  have m1 := fun r => sr2lakom_pow_le (N := N) (by linarith) (le_max_left C1 C2) (le_max_left K1 K2) hN r
  have m2 := fun r => sr2lakom_pow_le (N := N) (by linarith) (le_max_right C1 C2) (le_max_right K1 K2) hN r
  have hNK : N ^ K1 ≤ N ^ max K1 K2 := Nat.pow_le_pow_right hN (le_max_left _ _)
  refine ⟨fun hR hJ hg => ?_, fun hnd hg => ?_⟩
  · obtain ⟨pr, a, b, c, d⟩ := p1 hR hJ hg
    exact ⟨fun φ hφ => (pr φ hφ).trans (m1 _), fun φ hφ => (p2 hR hJ hg φ hφ).trans (m2 _),
      p3 hR hJ hg, a.trans hNK, b.trans hNK, fun φ hφ =>
        ⟨(c φ hφ).1.trans hNK, (c φ hφ).2.1.trans hNK, (c φ hφ).2.2⟩, d.trans hNK⟩
  · obtain ⟨pr, a, b, c, d⟩ := d1 hnd hg
    exact ⟨fun φ hφ => (pr φ hφ).trans (m1 _), fun φ hφ => (d2 hnd hg φ hφ).trans (m2 _),
      sr2lakzu_sizes_deg S L N es _ inst π (Sr2lcRd.ofCsr csr) _, a.trans hNK, b.trans hNK, fun φ hφ =>
        ⟨(c φ hφ).1.trans hNK, (c φ hφ).2.1.trans hNK, (c φ hφ).2.2⟩, d.trans hNK⟩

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
# W16(a) affine kind, piece C sizes: the `work` field (`ModSr2LayAffineKindRecipeSzTupWork`)

Prefix `sr2lakzh`.
* key classes `≤ KEY = labS labT 17^dX 17^dZ ≤ C N^{k + η/δ}` (`sr2lakok_class_card` at good
  digits, `sr2lakrk_key_exp`, `sr2lakrk_pow`);
* tuples `≤ KEY · labS labT · 2^{FT+OT}` (`sr2lakzv_tups_len`) of exponent
  `k + y + t + tgt + O(η/δ) ≤ R + B − d + O(η/δ)` (`sr2lakzh_ktyt`);
* outer bins `nOut ≤ 2 (nP 2^{FT} + 2^{US+FS+FT})` (`sr2lakzx_nOut_le`, GoodX) of exponents
  `B − w + tgt + O(η)` and `(B − w + tgt)(1 + η/δ)`;
* everything else from `Sr2lcPre` and the state invariant (`k + w + d ≤ 2/3 ≤ A`).
The degenerate family has the same frames and no tuples.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

set_option linter.unusedSectionVars false

theorem sr2lakzh_pow0 (C : ℝ) (N : ℕ) (r : ℚ) : sr2lcPow C 0 N r = C * (N : ℝ) ^ ((r : ℚ) : ℝ) := by
  unfold sr2lcPow; rw [pow_zero, mul_one]

/-- `C N^a ≤ C N^b` for `a ≤ b`. -/
theorem sr2lakzh_rpow_le {N : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 ≤ C) {a b : ℚ} (h : a ≤ b) :
    C * (N : ℝ) ^ ((a : ℚ) : ℝ) ≤ C * (N : ℝ) ^ ((b : ℚ) : ℝ) :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
    (by exact_mod_cast h)) hC

/-- `(C₁ N^a)(C₂ N^b) = (C₁ C₂) N^{a+b}`. -/
theorem sr2lakzh_mul {N : ℕ} (hN : 1 ≤ N) (C₁ C₂ : ℝ) (a b : ℚ) :
    (C₁ * (N : ℝ) ^ ((a : ℚ) : ℝ)) * (C₂ * (N : ℝ) ^ ((b : ℚ) : ℝ)) =
      (C₁ * C₂) * (N : ℝ) ^ (((a + b : ℚ)) : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [Rat.cast_add, Real.rpow_add hN0]; ring

theorem sr2lakzh_mix_le {L : Sr2LaySpec} {xs : List ℚ} (hlam : ∀ j, 0 ≤ L.lam xs j)
    {f g : Fin L.nb → ℚ} (h : ∀ j, f j ≤ g j) : L.mix xs f ≤ L.mix xs g := by
  unfold Sr2LaySpec.mix
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hlam j)

theorem sr2lakzh_mix_add (L : Sr2LaySpec) (xs : List ℚ) (f g : Fin L.nb → ℚ) :
    L.mix xs (fun j => f j + g j) = L.mix xs f + L.mix xs g := by
  unfold Sr2LaySpec.mix; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sr2lakzh_mix_sub (L : Sr2LaySpec) (xs : List ℚ) (f g : Fin L.nb → ℚ) :
    L.mix xs (fun j => f j - g j) = L.mix xs f - L.mix xs g := by
  unfold Sr2LaySpec.mix; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

section Rates

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- Per affine block: `k + y + t + tgt ≤ R + B − d`. -/
theorem sr2lakzh_blk (hbw : 0 < sr2lakBw L n) (j : Fin L.nb) :
    sr2stBlockK (L.blk j) + (L.pop j 0).y + (L.pop j 0).t + sr2lakoTgt (L.blk j) ≤
      (L.blk j).s.R + (L.blk j).s.B - (L.blk j).d := by
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hA := sr2la_affOK_of_blockOK (hL.blk j) hr
  obtain ⟨hy, ht⟩ := sr2lakrk_pop hk hL j hr (p := 0) (by norm_num)
  have hK : sr2stBlockK (L.blk j) = a.k := by unfold sr2stBlockK; rw [hr]
  have htg : sr2lakoTgt (L.blk j) =
      (sr2LEvalF a pw.1).target + (sr2LEvalO a pw.1 pw.2).target := by
    unfold sr2lakoTgt; rw [hr]
  have hcr : sr2stCrossCap (L.blk j) =
      (sr2LEvalF a pw.1).source + (sr2LEvalO a pw.1 pw.2).source := by
    unfold sr2stCrossCap; rw [hr]
  have hc0 := (sr2lakzv_tgt_nonneg hk hL n hbw j).2
  have h1 := hA.state.dk; have h2 := hA.binFit; have h3 := hA.rowFit
  have hσ := sr2LSlack_pos
  rw [hK, hy, ht, htg]
  rw [hcr] at hc0
  linarith

/-- The node-level rate facts used by the work bound. -/
structure Sr2lakzhNode (S : Sr2NodeSpec) (L : Sr2LaySpec) (xs : List ℚ) : Prop where
  tup : L.k xs + L.mix xs (fun j => (L.pop j 0).y) + L.mix xs (fun j => (L.pop j 0).t) +
    L.mix xs (fun j => sr2lakoTgt (L.blk j)) ≤ (S.st xs).R + (S.st xs).B - S.d xs
  tgt : L.mix xs (fun j => sr2lakoTgt (L.blk j)) ≤ (S.st xs).R
  tgt0 : 0 ≤ L.mix xs (fun j => sr2lakoTgt (L.blk j))
  G : L.mix xs (sr2lakzxG L) = (S.st xs).B - S.w xs + L.mix xs (fun j => sr2lakoTgt (L.blk j))

include hk hL in
theorem sr2lakzh_node (hbw : 0 < sr2lakBw L n) {xs : List ℚ} (hxs : S.dom xs) :
    Sr2lakzhNode S L xs := by
  have hlam := hL.lam_nonneg xs hxs
  have hst := hL.st xs hxs
  have hw := hL.w xs hxs
  have hd := hL.d xs hxs
  have hR : (S.st xs).R = L.mix xs (fun j => (L.blk j).s.R) := by rw [hst]; rfl
  have hB : (S.st xs).B = L.mix xs (fun j => (L.blk j).s.B) := by rw [hst]; rfl
  refine ⟨?_, ?_, sr2lakrt_mix_nonneg hlam _ fun j => (sr2lakzv_tgt_nonneg hk hL n hbw j).1, ?_⟩
  · have h := sr2lakzh_mix_le hlam (sr2lakzh_blk hk hL n hbw)
    simp only [sr2lakzh_mix_add, sr2lakzh_mix_sub] at h
    unfold Sr2LaySpec.k
    rw [hR, hB]
    linarith
  · rw [hR]
    refine sr2lakzh_mix_le hlam fun j => ?_
    have h1 := sr2lakzv_tgt_le hk hL n hbw j
    have := sr2LSlack_pos
    linarith [h1.1, h1.2.1]
  · unfold sr2lakzxG
    rw [sr2lakzh_mix_add, sr2lakzh_mix_sub, hB, hw]

end Rates

/-! ## The work bound at one good digit vector -/

section Work

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

/-- The key constant `C_K`. -/
noncomputable def sr2lakzhCK (L : Sr2LaySpec) (n : ℕ) : ℝ :=
  4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ))

/-- The label constant `C_ST`. -/
noncomputable def sr2lakzhCS (L : Sr2LaySpec) (n : ℕ) : ℝ :=
  4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, ((L.pop j 0).y + (L.pop j 0).t) : ℚ) : ℝ))

/-- The crossing constant `C_X`. -/
noncomputable def sr2lakzhCX (L : Sr2LaySpec) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ ((2 * ∑ i, |(L.blk i).s.R| : ℚ) : ℝ) *
    (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2lakoTgt (L.blk j) : ℚ) : ℝ))

/-- The source constant `C_U`. -/
noncomputable def sr2lakzhCU (L : Sr2LaySpec) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ ((2 * ∑ i, (|(L.blk i).s.B| + |(L.blk i).w| + |sr2lakoTgt (L.blk i)|) : ℚ) : ℝ) *
    (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2lakzxG L j : ℚ) : ℝ))

/-- The work constant. -/
noncomputable def sr2lakzhC (L : Sr2LaySpec) (n : ℕ) : ℝ :=
  2 * (sr2lakzhCX L n + sr2lakzhCU L n) +
    sr2lakzhCK L n * sr2lakzhCS L n * sr2lakzhCX L n + 7 + 192 * (1 + sr2lakzhCK L n)

theorem sr2lakzh_C_ge (L : Sr2LaySpec) (n : ℕ) : 1 ≤ sr2lakzhC L n := by
  unfold sr2lakzhC sr2lakzhCK sr2lakzhCS sr2lakzhCX sr2lakzhCU
  have : (0 : ℝ) ≤ 192 * (1 + 4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) *
    ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ))) := by positivity
  have : (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ ((2 * ∑ i, |(L.blk i).s.R| : ℚ) : ℝ) *
    (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2lakoTgt (L.blk j) : ℚ) : ℝ)) +
    (2 : ℝ) ^ ((2 * ∑ i, (|(L.blk i).s.B| + |(L.blk i).w| + |sr2lakoTgt (L.blk i)|) : ℚ) : ℝ) *
    (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2lakzxG L j : ℚ) : ℝ))) := by positivity
  have : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ)) *
    (4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, ((L.pop j 0).y + (L.pop j 0).t) : ℚ) : ℝ))) *
    ((2 : ℝ) ^ ((2 * ∑ i, |(L.blk i).s.R| : ℚ) : ℝ) *
    (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2lakoTgt (L.blk j) : ℚ) : ℝ))) := by positivity
  linarith

set_option maxHeartbeats 1600000 in
include hk hL in
/-- **The work at one good digit vector** of the recipe layout, for any tuple count
`nT ≤ |sr2lagTups φ|`. -/
theorem sr2lakzh_work_at (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (hBig : Sr2lakBig L n) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ} {lim : Limits}
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE)
    (φ : Sr2lakDig (sr2lakLay L n η N es)) (hX : Sr2lakaGoodX φ) (nT : ℕ)
    (hnT : nT ≤ (sr2lagTups φ).length) :
    (sr2lcWork inst π (Sr2lcRd.ofCsr csr)
        (sr2lakfFrame (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ) (sr2lakLay L n η N es).t
          (sr2lagLoc' (sr2lakLay L n η N es) φ) (sr2lagPts (sr2lakLay L n η N es) φ π) π)
        nT : ℝ) ≤
      sr2lcPow (sr2lakzhC L n) 1 N
        (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + sr2lakKη L n * η) := by
  set xs := es.map (srExchRate N) with hxs
  have hdom := hpre.dom
  have hσ := sr2LSlack_pos
  have hbw : 0 < sr2lakBw L n := by
    rcases Nat.eq_zero_or_pos (sr2lakBw L n) with h | h
    · rw [h] at hbig; simp at hbig; linarith
    · exact h
  have hδ := sr2laksg_del_pos hk hL
  obtain ⟨hq0, -⟩ := sr2lakrk_q hk hL hη hηm
  set q := η / sr2lnksDel L with hq
  have hKη := sr2lakrk_Kη hk hL n hη.le
  have hRs : (0 : ℚ) ≤ ∑ j, |(L.blk j).s.R| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hNd := sr2lakzh_node hk hL n hbw hdom
  obtain ⟨parent, tt, htt, hinv⟩ := hset _ hdom
  have hFb := hF _ hdom
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set r : ℚ := sr2fsF (S.st xs) - S.d xs + sr2lakKη L n * η with hr
  have hFd : sr2fsF (S.st xs) = (S.st xs).R + (S.st xs).A + (S.st xs).B := rfl
  have i1 := hinv.dk; have i2 := hinv.w_lt; have i3 := hinv.A_gt; have i4 := hinv.B_gt
  have i5 := hinv.G_nonneg; have i6 := hinv.G_lt; have i7 := hinv.k_pos; have i8 := hinv.d_pos
  have i9 := hinv.RG
  -- the three label/crossing factors (K = 0)
  have hg : ∀ j, 0 ≤ sr2stBlockK (L.blk j) ∧ sr2stBlockK (L.blk j) ≤ 1 := fun j => by
    obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
    have := sr2lakrk_rates01 hk hL j hr
    unfold sr2stBlockK; rw [hr]; exact ⟨this.2.2.2.1, this.2.2.2.2⟩
  have hKEY := (sr2lakrk_key_exp hk hL n hbig η N es).trans
    (sr2lakrk_pow hk hL n hη hηm hN hdom _ (fun j => (hg j).1) (fun j => (hg j).2) 0)
  rw [sr2lakzh_pow0] at hKEY
  have hST := sr2lakrk_ST hk hL n hbig hη hηm hN hdom (p := 0) (by norm_num) 0
  rw [sr2lakzh_pow0] at hST
  have hCX := sr2lakzv_cross_pow hk hL n hbw hη hηm hN hdom 0
  rw [sr2lakzh_pow0] at hCX
  have hCU := sr2lakzx_usf_pow hk hL n hbw hη hηm hN hdom 0
  rw [sr2lakzh_pow0] at hCU
  set KEY := (sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT * 17 ^ (sr2lakLay L n η N es).dX * 17 ^ (sr2lakLay L n η N es).dZ with hKEYd
  have hCK0 : 0 ≤ sr2lakzhCK L n := by unfold sr2lakzhCK; positivity
  have hCS0 : 0 ≤ sr2lakzhCS L n := by unfold sr2lakzhCS; positivity
  have hCX0 : 0 ≤ sr2lakzhCX L n := by unfold sr2lakzhCX; positivity
  have hCU0 : 0 ≤ sr2lakzhCU L n := by unfold sr2lakzhCU; positivity
  -- tuples
  have hT : (nT : ℝ) ≤ sr2lcPow (sr2lakzhCK L n * sr2lakzhCS L n * sr2lakzhCX L n) 0 N r := by
    rw [sr2lakzh_pow0]
    have h1 : (nT : ℝ) ≤ (KEY : ℝ) * (((sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT : ℕ) : ℝ) *
        ((2 ^ ((sr2lakLay L n η N es).FT + (sr2lakLay L n η N es).OT) : ℕ) : ℝ) := by
      have := hnT.trans (sr2lakzv_tups_len φ)
      rw [sr2lakzv_NTb_eq] at this
      exact_mod_cast this
    refine h1.trans ?_
    have e1 : (KEY : ℝ) ≤ sr2lakzhCK L n * (N : ℝ) ^ (((L.k xs + q : ℚ)) : ℝ) := by
      unfold sr2lakzhCK; unfold Sr2LaySpec.k; exact hKEY
    have e2 : (((sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT : ℕ) : ℝ) ≤ sr2lakzhCS L n * (N : ℝ) ^
        (((L.mix xs (fun j => (L.pop j 0).y) + L.mix xs (fun j => (L.pop j 0).t) + q : ℚ)) : ℝ) :=
      hST
    have e3 : (((2 ^ ((sr2lakLay L n η N es).FT + (sr2lakLay L n η N es).OT) : ℕ)) : ℝ) ≤
        sr2lakzhCX L n * (N : ℝ) ^ (((L.mix xs (fun j => sr2lakoTgt (L.blk j)) +
          q * ∑ i, |(L.blk i).s.R| : ℚ)) : ℝ) := by
      unfold sr2lakzhCX; exact hCX
    have hprod := mul_le_mul (mul_le_mul e1 e2 (Nat.cast_nonneg _) (by positivity)) e3
      (Nat.cast_nonneg _) (by positivity)
    rw [sr2lakzh_mul hN, sr2lakzh_mul hN] at hprod
    refine hprod.trans (sr2lakzh_rpow_le hN (by positivity) ?_)
    have := hNd.tup
    have : q * ∑ i, |(L.blk i).s.R| ≥ 0 := mul_nonneg hq0 hRs
    have := hinv.A_gt
    rw [hr, hFd]
    nlinarith
  -- outer bins
  have hOut : ((sr2lagPts (numR := numR) (sr2lakLay L n η N es) φ π).nOut : ℝ) ≤
      sr2lcPow (2 * (sr2lakzhCX L n + sr2lakzhCU L n)) 0 N r := by
    rw [sr2lakzh_pow0]
    refine (sr2lakzx_nOut_le φ π hX.2).trans ?_
    have hP : (nP : ℝ) ≤ (N : ℝ) ^ (((S.st xs).B - S.w xs + η : ℚ) : ℝ) :=
      le_trans (by exact_mod_cast hpre.pool.2.2.2.2.2.1)
        (srExpSizeExact_le_rpow hN (by linarith))
    have hFT : ((2 ^ (sr2lakLay L n η N es).FT : ℕ) : ℝ) ≤ ((2 ^ ((sr2lakLay L n η N es).FT + (sr2lakLay L n η N es).OT) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
    have hA1 : (nP : ℝ) * 2 ^ (sr2lakLay L n η N es).FT ≤ sr2lakzhCX L n * (N : ℝ) ^ ((r : ℚ) : ℝ) := by
      have e3 : (((2 ^ ((sr2lakLay L n η N es).FT + (sr2lakLay L n η N es).OT) : ℕ)) : ℝ) ≤
          sr2lakzhCX L n * (N : ℝ) ^ (((L.mix xs (fun j => sr2lakoTgt (L.blk j)) +
            q * ∑ i, |(L.blk i).s.R| : ℚ)) : ℝ) := by
        unfold sr2lakzhCX; exact hCX
      have hP' : (nP : ℝ) ≤ 1 * (N : ℝ) ^ (((S.st xs).B - S.w xs + η : ℚ) : ℝ) := by
        rw [one_mul]; exact hP
      have h := mul_le_mul hP' (hFT.trans e3) (by positivity) (by positivity)
      rw [sr2lakzh_mul hN, one_mul] at h
      have hFT' : ((2 ^ (sr2lakLay L n η N es).FT : ℕ) : ℝ) = (2 : ℝ) ^ (sr2lakLay L n η N es).FT := by
        push_cast; ring
      rw [hFT'] at h
      refine h.trans (sr2lakzh_rpow_le hN hCX0 ?_)
      have := hNd.tgt
      have : q * ∑ i, |(L.blk i).s.R| ≥ 0 := mul_nonneg hq0 hRs
      have := hinv.A_gt
      rw [hr, hFd]; nlinarith
    have hA2 : ((2 : ℝ) ^ ((sr2lakLay L n η N es).US + (sr2lakLay L n η N es).FS + (sr2lakLay L n η N es).FT)) ≤
        sr2lakzhCU L n * (N : ℝ) ^ ((r : ℚ) : ℝ) := by
      have h : (((2 ^ ((sr2lakLay L n η N es).US + (sr2lakLay L n η N es).FS +
          (sr2lakLay L n η N es).FT) : ℕ)) : ℝ) ≤ sr2lakzhCU L n * (N : ℝ) ^
          (((L.mix xs (sr2lakzxG L) + q * L.mix xs (sr2lakzxG L) : ℚ)) : ℝ) := by
        unfold sr2lakzhCU; exact hCU
      rw [Nat.cast_pow, Nat.cast_ofNat] at h
      refine h.trans (sr2lakzh_rpow_le hN hCU0 ?_)
      have hG := hNd.G
      have hm : L.mix xs (sr2lakzxG L) ≤ 3 := by
        rw [hG]; have := hNd.tgt; have := hinv.A_gt; rw [hFd] at hFb; linarith
      have hqm := mul_le_mul_of_nonneg_left hm hq0
      have := hNd.tgt
      have := hinv.A_gt
      have : (3 : ℚ) * q ≤ 16 * q := by linarith
      have : q * ∑ i, |(L.blk i).s.R| ≥ 0 := mul_nonneg hq0 hRs
      rw [hr, hFd]
      rw [hG] at hqm ⊢
      nlinarith
    nlinarith
  -- the key classes at good digits
  have hok := sr2lakrc_layOK hk hL n hBig η N es
  have hH := sr2lakog_hyp hok φ π (numR := numR) fun _ => sr2lag_rankB_lt hok φ hX.1 _ _
  have hkey : ∀ D : Fin numR × Fin nP, (univ.filter fun P : Fin numR × Fin nP =>
      (sr2lakfFrame (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ) (sr2lakLay L n η N es).t (sr2lagLoc' (sr2lakLay L n η N es) φ)
        (sr2lagPts (sr2lakLay L n η N es) φ π) π).bin P =
        (sr2lakfFrame (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ) (sr2lakLay L n η N es).t (sr2lagLoc' (sr2lakLay L n η N es) φ)
          (sr2lagPts (sr2lakLay L n η N es) φ π) π).bin D ∧
      (sr2lakfFrame (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ) (sr2lakLay L n η N es).t (sr2lagLoc' (sr2lakLay L n η N es) φ)
        (sr2lagPts (sr2lakLay L n η N es) φ π) π).row P =
        (sr2lakfFrame (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ) (sr2lakLay L n η N es).t (sr2lagLoc' (sr2lakLay L n η N es) φ)
          (sr2lagPts (sr2lakLay L n η N es) φ π) π).row D).card ≤ KEY := by
    intro D
    refine sr2lakok_class_card φ _ fun P hP Q hQ => ?_
    simp only [mem_filter, mem_univ, true_and] at hP hQ
    exact sr2lakok_geo_key (sr2lakM L) φ π hH.loc hH.y_lt hH.cov hH.rk P Q
      (hP.1.trans hQ.1.symm) (hP.2.trans hQ.2.symm)
  have hKC : (KEY : ℝ) ≤ sr2lakzhCK L n * (N : ℝ) ^ (((L.k xs + q : ℚ)) : ℝ) := by
    unfold sr2lakzhCK; unfold Sr2LaySpec.k; exact hKEY
  have hKq : 9 * η + 16 * q ≤ sr2lakKη L n * η := by
    have h0 : (16 + ∑ j, |(L.blk j).s.R|) * q ≥ 16 * q := by nlinarith [mul_nonneg hRs hq0]
    have := hKη
    rw [← hq] at this
    linarith
  have hW := sr2lnkw_work_gen (R := (S.st xs).R) (A := (S.st xs).A) (B := (S.st xs).B)
    (G := (S.st xs).G) (wo := S.w xs) (k0 := L.k xs) (e := q) (d := S.d xs) (η := η)
    (CP := 1) (ep := η)
    inst csr π _ nT hN hpre.size.1 hpre.size.2.2.1 hpre.size.2.2.2.1 hpre.size.2.2.2.2
    (by
        rw [one_mul]
        exact le_trans (by exact_mod_cast hpre.pool.2.2.2.2.2.1)
          (srExpSizeExact_le_rpow hN (by linarith)))
    le_rfl hη.le hpre.ord.2 hkey hKC hCK0 hT (by positivity) hOut (by positivity) hη.le hq0
    i5 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith [hinv.X_le])
    (by rw [hr, hFd]; linarith) (by rw [hr, hFd]; linarith)
  refine hW.trans (sr2lakom_pow_le (by positivity) ?_ le_rfl hN _)
  unfold sr2lakzhC; linarith

end Work

section Done

variable (S : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)

include hk hL in
theorem sr2lakzh_work_done (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) :
    ∃ n0, ∀ n ≥ n0, Sr2lakzuWork S L n := by
  obtain ⟨n1, h1⟩ := sr2lakrb_big hk hL
  obtain ⟨n2, h2⟩ := sr2lakrk_bw_big hk hL
  refine ⟨max n1 n2, fun n hn Dn T η hη hηm => ?_⟩
  have hBig := h1 n (le_trans (le_max_left _ _) hn)
  have hbig := h2 n (le_trans (le_max_right _ _) hn)
  refine ⟨1, sr2lakzhC L n, 1, le_rfl, sr2lakzh_C_ge L n,
    fun lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre => ⟨?_, ?_⟩⟩
  · intro hR hJ hg φ hφ
    have hX := hg φ hφ
    have hlen := sr2lvt_len inst π
      ((((sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)).fd η N es inst π
        (Sr2lcRd.ofCsr csr) hR hJ).dat φ).frame π) (Sr2lcRd.ofCsr csr) sr2lcξ0
      (((sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)).fd η N es inst π
        (Sr2lcRd.ofCsr csr) hR hJ).dat φ).lab
    exact sr2lakzh_work_at hk hL n hset hF hbig hBig hη hηm hN hpre φ hX _ hlen.le
  · intro hnd hg φ hφ
    have hX := hg φ hφ
    exact sr2lakzh_work_at hk hL n hset hF hbig hBig hη hηm hN hpre φ hX 0 (Nat.zero_le _)


end Done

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
# W16(a) affine kind, piece C sizes: non-crossing source counts (`ModSr2LayAffineKindRecipeSzTupNc`)

Prefix `sr2lakzi`. The crossing receiver targets of a base tuple map injectively to donor source
positions (`sr2lakoj_srcF_inj`), so their donor indices `DCrF` are distinct and in range, and
`|NcF| + |CrF| = FS`, `|NcO| + |CrO| = OS` (`sr2lakzi_ncF`, `sr2lakzi_ncO`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- **Complement count**: the indices `< |PS|` missed by the (injective) donor indices of the
selected targets number `|PS| − |selected|`. -/
theorem sr2lakzi_compl {α : Type*} [BEq α] [LawfulBEq α] (PT PS : List α) (d : α)
    (hT : ∀ k < PT.length, ∀ k' < PT.length, PT.getD k d = PT.getD k' d → k = k')
    (f : α → α) (hinj : ∀ x ∈ PT, ∀ y ∈ PT, f x = f y → x = y) (P : α → Bool)
    (hS : ∀ x ∈ PT, P (f x) = true → f x ∈ PS) {n : ℕ} (hn : n ≤ PT.length) :
    ((List.range PS.length).filter fun i => decide (i ∉ ((List.range n).filter fun k =>
        P (f (PT.getD k d))).map fun k => PS.idxOf (f (PT.getD k d)))).length +
      ((List.range n).filter fun k => P (f (PT.getD k d))).length = PS.length := by
  set l := (List.range n).filter fun k => P (f (PT.getD k d))
  set D := l.map fun k => PS.idxOf (f (PT.getD k d))
  have hnd : l.Nodup := List.nodup_range.filter _
  have hmem : ∀ k ∈ l, k < PT.length ∧ P (f (PT.getD k d)) = true := by
    intro k hk
    simp only [l, List.mem_filter, List.mem_range] at hk
    exact ⟨by omega, hk.2⟩
  have hget : ∀ k ∈ l, PT.getD k d ∈ PT := fun k hk => by
    rw [List.getD_eq_getElem _ _ (hmem k hk).1]; exact List.getElem_mem _
  have hinS : ∀ k ∈ l, f (PT.getD k d) ∈ PS := fun k hk => hS _ (hget k hk) (hmem k hk).2
  have hDnd : D.Nodup := by
    refine hnd.map_on fun k₁ h₁ k₂ h₂ he => ?_
    have e1 := (List.idxOf_inj (hinS k₁ h₁)).1 he
    exact hT _ (hmem k₁ h₁).1 _ (hmem k₂ h₂).1 (hinj _ (hget k₁ h₁) _ (hget k₂ h₂) e1)
  have hDlt : ∀ i ∈ D, i < PS.length := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hi
    exact List.idxOf_lt_length_iff.2 (hinS k hk)
  have hlen : D.length = l.length := List.length_map _
  have hsplit := List.length_eq_length_filter_add (l := List.range PS.length)
    (f := fun i => decide (i ∈ D))
  have hin : ((List.range PS.length).filter fun i => decide (i ∈ D)).length = D.length := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
      ← List.toFinset_card_of_nodup hDnd]
    congr 1
    ext i
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hDlt i h, h⟩⟩
  have e : ((List.range PS.length).filter fun i => decide (i ∉ D)) =
      ((List.range PS.length).filter fun i => !decide (i ∈ D)) := by
    congr 1; funext i; simp
  rw [e, ← hlen]
  rw [List.length_range] at hsplit
  omega

section Nc

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2lakzi_ncF (τ : Sr2lagTb) :
    (sr2lagNcF φ τ).length + (sr2lagCrF φ τ).length = lay.FS := by
  unfold sr2lagNcF sr2lagDCrF sr2lagCrF
  rw [sr2lakos_FS]
  refine sr2lakzi_compl _ _ (0, 0, 0) ?_ (sr2lagSrcF φ τ) ?_ (sr2lagIsSrcF (lay := lay)) ?_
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

theorem sr2lakzi_ncO (τ : Sr2lagTb) :
    (sr2lagNcO φ τ).length + (sr2lagCrO φ τ).length = lay.OS := by
  unfold sr2lagNcO sr2lagDCrO sr2lagCrO
  rw [sr2lakos_OS]
  refine sr2lakzi_compl _ _ (0, 0, 0) ?_ (sr2lagSrcO φ τ) ?_ (sr2lagIsSrcO (lay := lay)) ?_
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

/-- **Non-crossing plus crossing sources**: `|NcF| + |NcO| + σ = FS + OS`. -/
theorem sr2lakzi_nc (τ : Sr2lagTb) :
    (sr2lagNcF φ τ).length + (sr2lagNcO φ τ).length + sr2lagSig φ τ = lay.FS + lay.OS := by
  have h1 := sr2lakzi_ncF φ τ
  have h2 := sr2lakzi_ncO φ τ
  unfold sr2lagSig
  omega

end Nc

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
# W16(a) affine kind, piece C sizes: the tuple children's sizes (`ModSr2LayAffineKindRecipeSzTupSz`)

Prefix `sr2lakzn`.  For a tuple of the
positive family (`sr2lakFamOf_tup_mem`: `cI = numI`, `cJ = lab.cJ τ`, `capA = sr2lvtCapA`), the
child state is `(A, X, B − y, G + σ/ℓ)` (affine pops have `r = D = 0`), and
* `cI = numI ≤ N^{A − X + η}`, `capA ≤ inst.capA ≤ N^{A + η}` (from `Sr2lcPre.size`);
* `cJ = (numJ/nP + 1) · 2^US (nP/srcW + 1) · 2^{|NcF| + |NcO|}` with `|Nc| = FS + OS − σ`
  (`sr2lakzi_nc`), so `cJ · 2^σ ≤ 4 · SLOTS · (nP / labS + 2^{US+FS+OS})`; the layout gives
  `labS ≥ 2^{Ly − nB}` and `US + FS + OS + Ly ≤ LB` with `Ly ≥ ℓ · mix y`,
  `LB ≤ Lr · mix (B − w) + b_w Σ (B − w)` (`sr2lakzn_real`). Constants are absorbed by `N^{σ/8}`
  once `8 C ≤ ℓ σ` (`N0 = 2^{⌈8C/σ⌉ + 1}`); the η terms by `kη η ≥ 16 η/δ + 9 η`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

set_option linter.unusedSectionVars false

theorem sr2lakzn_clog_le (m : ℕ) (hm : 1 ≤ m) : 2 ^ Nat.clog 2 m ≤ 2 * m := by
  rcases Nat.lt_or_ge 1 m with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    have h2 : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by norm_num) h
    have e : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h2).symm
    omega
  · have : m = 1 := by omega
    subst this; simp

section Blk

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- **Per affine type**: `2^{W y} ≤ 2 · 2^{ap + rl} 17^{sp}`, `uS + fS + oS + W y ≤ W (B − w)`,
`W y = b_w y`, `W (B − w) ≤ b_w (B − w)`, and `σ ≤ y`, `y + σ ≤ B − w`. -/
theorem sr2lakzn_blk (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (j : Fin L.nb) :
    2 ^ sr2lakrW (sr2lakBw L n) (L.pop j 0).y ≤
        2 * (2 ^ ((sr2lakTy L n j).ap + (sr2lakTy L n j).rl) * 17 ^ (sr2lakTy L n j).sp) ∧
      (sr2lakTy L n j).uS + (sr2lakTy L n j).fS + (sr2lakTy L n j).oS +
        sr2lakrW (sr2lakBw L n) (L.pop j 0).y ≤
        sr2lakrW (sr2lakBw L n) ((L.blk j).s.B - (L.blk j).w) ∧
      ((sr2lakrW (sr2lakBw L n) (L.pop j 0).y : ℕ) : ℚ) = sr2lakBw L n * (L.pop j 0).y ∧
      ((sr2lakrW (sr2lakBw L n) ((L.blk j).s.B - (L.blk j).w) : ℕ) : ℚ) ≤
        sr2lakBw L n * ((L.blk j).s.B - (L.blk j).w) ∧
      sr2LSlack ≤ (L.pop j 0).y ∧ (L.pop j 0).y + sr2LSlack ≤ (L.blk j).s.B - (L.blk j).w := by
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hA := sr2la_affOK_of_blockOK (hL.blk j) hr
  have hσ := sr2LSlack_pos
  have hy := (sr2lakrk_pop hk hL j hr (p := 0) (by norm_num)).1
  rw [hy]
  have hty : sr2lakTy L n j = sr2lakTyR (sr2lakTyA a (sr2lakBw L n) pw
      ((L.blk j).s.B - (L.blk j).w) (L.blk j).s.R
      (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense (sr2lakstTy L n j))
      (sr2lakM L) := by
    unfold sr2lakTy; rw [sr2lakro_ty0_eq n j hr]
  have hb0 : (0 : ℚ) ≤ sr2lakBw L n := Nat.cast_nonneg _
  have eY : ((sr2lakrW (sr2lakBw L n) a.y : ℕ) : ℚ) = sr2lakBw L n * a.y :=
    sr2lakrk_W hL n j hr (by simp [sr2lakAffRates]) (by linarith [hA.y_pos])
  have hcr : sr2stCrossCap (L.blk j) =
      (sr2LEvalF a pw.1).source + (sr2LEvalO a pw.1 pw.2).source := by
    unfold sr2stCrossCap; rw [hr]
  have hS := (sr2lakrt_sec hk hL n j).2
  have hbin := hA.binFit
  have hc0 : (0 : ℚ) ≤ (((sr2lakTy L n j).fS + (sr2lakTy L n j).oS : ℕ) : ℚ) := Nat.cast_nonneg _
  have hBw0 : 0 ≤ (L.blk j).s.B - (L.blk j).w := by
    rw [hS, hcr] at hc0
    have : 0 ≤ (sr2LEvalF a pw.1).source + (sr2LEvalO a pw.1 pw.2).source := by
      by_contra hneg
      push Not at hneg
      have hbpos : (0 : ℚ) < sr2lakBw L n := by
        by_contra h0; push Not at h0; nlinarith
      nlinarith
    linarith [hA.y_pos]
  have hW := Nat.floor_le (mul_nonneg hb0 hBw0)
  have hW1 := Nat.lt_floor_add_one ((sr2lakBw L n : ℚ) * ((L.blk j).s.B - (L.blk j).w))
  refine ⟨?_, ?_, eY, hW, hA.y_pos, ?_⟩
  · rw [hty]
    simp only [sr2lakTyR, sr2lakTyA]
    set W := sr2lakrW (sr2lakBw L n) a.y
    set ap := sr2lakrAp a (sr2lakBw L n)
    set c := Nat.clog 2 (17 ^ sr2lakrSp a (sr2lakBw L n))
    have h1 : 2 ^ c ≤ 2 * 17 ^ sr2lakrSp a (sr2lakBw L n) :=
      sr2lakzn_clog_le _ (Nat.one_le_pow _ _ (by norm_num))
    calc 2 ^ W ≤ 2 ^ (ap + (W - ap - c) + c) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ (ap + (W - ap - c)) * 2 ^ c := by rw [pow_add]
      _ ≤ 2 ^ (ap + (W - ap - c)) * (2 * 17 ^ sr2lakrSp a (sr2lakBw L n)) :=
          Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  · have hu : (sr2lakTy L n j).uS = sr2lakrW (sr2lakBw L n) ((L.blk j).s.B - (L.blk j).w) -
        sr2lakrW (sr2lakBw L n) a.y - (sr2lakTy L n j).fS - (sr2lakTy L n j).oS := by
      rw [hty]; rfl
    have hfit : (((sr2lakTy L n j).fS + (sr2lakTy L n j).oS + sr2lakrW (sr2lakBw L n) a.y : ℕ) : ℚ)
        < sr2lakrW (sr2lakBw L n) ((L.blk j).s.B - (L.blk j).w) + 1 := by
      push_cast
      rw [eY]
      have h2 : (((sr2lakTy L n j).fS : ℕ) : ℚ) + ((sr2lakTy L n j).oS : ℕ) =
          sr2lakBw L n * sr2stCrossCap (L.blk j) := by exact_mod_cast hS
      rw [h2, hcr]
      have : sr2lakBw L n * ((sr2LEvalF a pw.1).source + (sr2LEvalO a pw.1 pw.2).source + a.y +
          sr2LSlack) ≤ sr2lakBw L n * ((L.blk j).s.B - (L.blk j).w) :=
        mul_le_mul_of_nonneg_left (by linarith) hb0
      have : (sr2lakrW (sr2lakBw L n) ((L.blk j).s.B - (L.blk j).w) : ℚ) =
          ((⌊(sr2lakBw L n : ℚ) * ((L.blk j).s.B - (L.blk j).w)⌋₊ : ℕ) : ℚ) := rfl
      nlinarith
    have hfit' : (sr2lakTy L n j).fS + (sr2lakTy L n j).oS + sr2lakrW (sr2lakBw L n) a.y ≤
        sr2lakrW (sr2lakBw L n) ((L.blk j).s.B - (L.blk j).w) := by
      have := hfit; norm_cast at this; omega
    rw [hu]; omega
  · have := hA.binFit
    have h0 := hc0
    rw [hS, hcr] at h0
    have hbpos : (0 : ℚ) < sr2lakBw L n := by
      by_contra h; push Not at h; nlinarith
    have : 0 ≤ (sr2LEvalF a pw.1).source + (sr2LEvalO a pw.1 pw.2).source :=
      (mul_nonneg_iff_of_pos_left hbpos).1 h0
    linarith

end Blk

/-! ## 2. Layout counts -/

/-- `X = Σ_j ns_j W(y_j)`. -/
noncomputable def sr2lakznX (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  ∑ j : Fin L.nb, sr2lakNs L n η N es j * sr2lakrW (sr2lakBw L n) (L.pop j 0).y

/-- `Y = Σ_j ns_j W(B_j − w_j)`. -/
noncomputable def sr2lakznY (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  ∑ j : Fin L.nb, sr2lakNs L n η N es j * sr2lakrW (sr2lakBw L n) ((L.blk j).s.B - (L.blk j).w)

/-- `Σ_j ns_j`. -/
noncomputable def sr2lakznS (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  ∑ j : Fin L.nb, sr2lakNs L n η N es j

section Lab

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

include hk hL in
/-- **Source label lower bound**: `2^X ≤ labS · 2^{Σ ns}`. -/
theorem sr2lakzn_labS (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) :
    2 ^ sr2lakznX L n η N es ≤ (sr2lakLay L n η N es).labS * 2 ^ sr2lakznS L n η N es := by
  have e : (sr2lakLay L n η N es).labS * 2 ^ sr2lakznS L n η N es =
      ∏ j : Fin L.nb, (2 * (2 ^ ((sr2lakTy L n j).ap + (sr2lakTy L n j).rl) *
        17 ^ (sr2lakTy L n j).sp)) ^ sr2lakNs L n η N es j := by
    unfold Sr2lakLay.labS Sr2lakLay.AP Sr2lakLay.SP Sr2lakLay.RL sr2lakznS
    simp only [sr2lakrt_tot]
    simp only [mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_add]
    simp only [mul_comm (sr2lakNs L n η N es _)]
    ring
  rw [e]
  unfold sr2lakznX
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod' fun j _ => ?_
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (sr2lakzn_blk hk hL n hbig j).1 _

include hk hL in
/-- **Source widths**: `US + FS + OS + X ≤ Y`. -/
theorem sr2lakzn_srcW (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) :
    (sr2lakLay L n η N es).US + (sr2lakLay L n η N es).FS + (sr2lakLay L n η N es).OS +
      sr2lakznX L n η N es ≤ sr2lakznY L n η N es := by
  unfold Sr2lakLay.US Sr2lakLay.FS Sr2lakLay.OS sr2lakznX sr2lakznY
  simp only [sr2lakrt_tot, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (sr2lakzn_blk hk hL n hbig j).2.1

end Lab

/-! ## 3. Real bounds on the layout counts -/

section Real

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- `ℓ · mix y ≤ X`, `Σ ns · b_w ≤ Lr + nb b_w`, `Y ≤ Lr (B − w) + b_w Σ (B_j − w_j)`. -/
theorem sr2lakzn_real (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2lakEmax L) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) :
    (Nat.log2 N : ℝ) * ((L.mix (es.map (srExchRate N)) fun j => (L.pop j 0).y : ℚ) : ℝ) ≤
        (sr2lakznX L n η N es : ℝ) ∧
      (sr2lakznS L n η N es : ℝ) * sr2lakBw L n ≤ sr2lnksLr L η N + L.nb * sr2lakBw L n ∧
      (sr2lakznY L n η N es : ℝ) ≤
        sr2lnksLr L η N * ((((S.st (es.map (srExchRate N))).B - S.w (es.map (srExchRate N)) : ℚ)) : ℝ) +
          sr2lakBw L n * ((∑ j, ((L.blk j).s.B - (L.blk j).w) : ℚ) : ℝ) := by
  set xs := es.map (srExchRate N) with hxs
  have hlam := hL.lam_nonneg _ hdom
  have hsum := hL.lam_sum _ hdom
  obtain ⟨hq0, -⟩ := sr2lakrk_q hk hL hη hηm
  have hσ := sr2LSlack_pos
  have hbw : (0 : ℝ) < sr2lakBw L n := by
    rcases Nat.eq_zero_or_pos (sr2lakBw L n) with h | h
    · rw [h] at hbig; simp at hbig; linarith
    · exact_mod_cast h
  have hLr : sr2lnksLr L η N = ((Nat.log2 N : ℝ) + 1) * (1 + ((η / sr2lnksDel L : ℚ) : ℝ)) := by
    show ((((Nat.log2 N : ℚ) + 1) * (1 + η / sr2lnksDel L) : ℚ) : ℝ) = _
    push_cast; ring
  have hq0R : (0 : ℝ) ≤ ((η / sr2lnksDel L : ℚ) : ℝ) := by exact_mod_cast hq0
  have hLr0 : 0 ≤ sr2lnksLr L η N := by rw [hLr]; positivity
  have hLrl : (Nat.log2 N : ℝ) ≤ sr2lnksLr L η N := by
    rw [hLr]; nlinarith [(Nat.cast_nonneg (Nat.log2 N) : (0 : ℝ) ≤ Nat.log2 N)]
  have hlamR : ∀ j, (0 : ℝ) ≤ ((L.lam xs j : ℚ) : ℝ) := fun j => by exact_mod_cast hlam j
  have hsumR : ∑ j, ((L.lam xs j : ℚ) : ℝ) = 1 := by
    rw [← Rat.cast_sum, hsum]; simp
  -- ns_j b_w ≥ λ_j Lr
  have hns : ∀ j, ((L.lam xs j : ℚ) : ℝ) * sr2lnksLr L η N ≤
      (sr2lakNs L n η N es j : ℝ) * sr2lakBw L n := fun j => by
    have e : (sr2lakNs L n η N es j : ℕ) = ⌈((L.lam xs j : ℚ) : ℝ) *
        sr2lnksLr L η N / sr2lakBw L n⌉₊ := rfl
    rw [e]
    have := Nat.le_ceil (((L.lam xs j : ℚ) : ℝ) * sr2lnksLr L η N / sr2lakBw L n)
    rw [div_le_iff₀ hbw] at this
    exact this
  have hnsu := fun j => sr2lakrt_ns_le n (η := η) (N := N) (es := es) hlam hLr0 j
  refine ⟨?_, ?_, ?_⟩
  · -- ℓ mix y ≤ X
    have hy : ∀ j, (0 : ℚ) ≤ (L.pop j 0).y := fun j => (sr2lakzn_blk hk hL n hbig j).2.2.2.2.1.trans'
      hσ.le
    have hmix0 : (0 : ℝ) ≤ ((L.mix xs fun j => (L.pop j 0).y : ℚ) : ℝ) := by
      exact_mod_cast sr2lakrt_mix_nonneg hlam _ hy
    have hX : (sr2lakznX L n η N es : ℝ) =
        ∑ j, (sr2lakNs L n η N es j : ℝ) * ((sr2lakBw L n : ℝ) * (((L.pop j 0).y : ℚ) : ℝ)) := by
      unfold sr2lakznX; push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      have e := (sr2lakzn_blk hk hL n hbig j).2.2.1
      have e' : ((sr2lakrW (sr2lakBw L n) (L.pop j 0).y : ℕ) : ℝ) =
          (sr2lakBw L n : ℝ) * (((L.pop j 0).y : ℚ) : ℝ) := by exact_mod_cast e
      rw [e']
    have hmix : ((L.mix xs fun j => (L.pop j 0).y : ℚ) : ℝ) =
        ∑ j, ((L.lam xs j : ℚ) : ℝ) * (((L.pop j 0).y : ℚ) : ℝ) := by
      unfold Sr2LaySpec.mix; push_cast; rfl
    calc (Nat.log2 N : ℝ) * ((L.mix xs fun j => (L.pop j 0).y : ℚ) : ℝ)
        ≤ sr2lnksLr L η N * ((L.mix xs fun j => (L.pop j 0).y : ℚ) : ℝ) :=
          mul_le_mul_of_nonneg_right hLrl hmix0
      _ = ∑ j, ((L.lam xs j : ℚ) : ℝ) * sr2lnksLr L η N * (((L.pop j 0).y : ℚ) : ℝ) := by
          rw [hmix, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ _ := by
          rw [hX]
          refine Finset.sum_le_sum fun j _ => ?_
          have hyj : (0 : ℝ) ≤ (((L.pop j 0).y : ℚ) : ℝ) := by exact_mod_cast hy j
          have := mul_le_mul_of_nonneg_right (hns j) hyj
          linarith
  · -- Σ ns b_w
    unfold sr2lakznS
    push_cast
    rw [Finset.sum_mul]
    calc ∑ j, (sr2lakNs L n η N es j : ℝ) * sr2lakBw L n
        ≤ ∑ j : Fin L.nb, (((L.lam xs j : ℚ) : ℝ) * sr2lnksLr L η N + sr2lakBw L n) :=
          Finset.sum_le_sum fun j _ => hnsu j
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsumR]
          simp
  · -- Y
    have hst := hL.st xs hdom
    have hw := hL.w xs hdom
    have hB : (S.st xs).B = L.mix xs (fun j => (L.blk j).s.B) := by rw [hst]; rfl
    have hg : ∀ j, (0 : ℚ) ≤ (L.blk j).s.B - (L.blk j).w := fun j => by
      have := sr2lakzn_blk hk hL n hbig j
      linarith [this.2.2.2.2.1, this.2.2.2.2.2]
    have hmix : ((((S.st xs).B - S.w xs : ℚ)) : ℝ) =
        ∑ j, ((L.lam xs j : ℚ) : ℝ) * ((((L.blk j).s.B - (L.blk j).w : ℚ)) : ℝ) := by
      rw [hB, hw, ← sr2lakzh_mix_sub]
      unfold Sr2LaySpec.mix; push_cast; rfl
    rw [hmix]
    unfold sr2lakznY
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hW := (sr2lakzn_blk hk hL n hbig j).2.2.2.1
    have hWR : ((sr2lakrW (sr2lakBw L n) ((L.blk j).s.B - (L.blk j).w) : ℕ) : ℝ) ≤
        (sr2lakBw L n : ℝ) * ((((L.blk j).s.B - (L.blk j).w : ℚ)) : ℝ) := by exact_mod_cast hW
    have hgj : (0 : ℝ) ≤ ((((L.blk j).s.B - (L.blk j).w : ℚ)) : ℝ) := by exact_mod_cast hg j
    have hn0 : (0 : ℝ) ≤ (sr2lakNs L n η N es j : ℝ) := Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hWR hn0
    have h2 := mul_le_mul_of_nonneg_right (hnsu j) hgj
    rw [← hxs] at h2
    push_cast at h1 h2 ⊢
    nlinarith

end Real

/-! ## 4. The name count of a tuple child -/

section Names

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

include hk hL in
/-- **Integer form**: `cJ · 2^s · 2^X ≤ 2^{2 + ES + max (EP + Σ ns) Y}` for `s ≤ σ(τ)`,
`SLOTS ≤ 2^ES`, `nP ≤ 2^EP`. -/
theorem sr2lakzn_cJ_nat (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    (φ : Sr2lakDig (sr2lakLay L n η N es)) (τ : Sr2lagTb) {s : ℕ} (hs : s ≤ sr2lagSig φ τ)
    {numJ nP SLOTS EP ES : ℕ} (hJ : numJ ≤ nP * SLOTS) (hS : SLOTS ≤ 2 ^ ES)
    (hP : nP ≤ 2 ^ EP) :
    (numJ / nP + 1) * (2 ^ (sr2lakLay L n η N es).US * sr2lagNOvS (sr2lakLay L n η N es) nP) *
        2 ^ ((sr2lagNcF φ τ).length + (sr2lagNcO φ τ).length) * 2 ^ s * 2 ^ sr2lakznX L n η N es ≤
      2 ^ (2 + ES + max (EP + sr2lakznS L n η N es) (sr2lakznY L n η N es)) := by
  have hnc := sr2lakzi_nc φ τ
  have hlab := sr2lakzn_labS hk hL n η N es hbig
  have hsrc := sr2lakzn_srcW hk hL n η N es hbig
  set X := sr2lakznX L n η N es
  set Y := sr2lakznY L n η N es
  set Sn := sr2lakznS L n η N es
  set NC := (sr2lagNcF φ τ).length + (sr2lagNcO φ τ).length
  set M := max (EP + Sn) Y with hM
  have ha : numJ / nP + 1 ≤ 2 * 2 ^ ES := by
    have h1 : numJ / nP ≤ SLOTS := Nat.div_le_of_le_mul hJ
    have h2 : 1 ≤ 2 ^ ES := Nat.one_le_two_pow
    omega
  have hsrcW : (sr2lakLay L n η N es).srcW = 2 ^ (sr2lakLay L n η N es).US * 2 ^ (sr2lakLay L n η N es).OS * 2 ^ (sr2lakLay L n η N es).FS * (sr2lakLay L n η N es).labS := rfl
  have hb1 : 2 ^ (sr2lakLay L n η N es).US * (nP / (sr2lakLay L n η N es).srcW) * 2 ^ ((sr2lakLay L n η N es).FS + (sr2lakLay L n η N es).OS) * 2 ^ X ≤ 2 ^ (EP + Sn) := by
    calc 2 ^ (sr2lakLay L n η N es).US * (nP / (sr2lakLay L n η N es).srcW) * 2 ^ ((sr2lakLay L n η N es).FS + (sr2lakLay L n η N es).OS) * 2 ^ X
        ≤ 2 ^ (sr2lakLay L n η N es).US * (nP / (sr2lakLay L n η N es).srcW) * 2 ^ ((sr2lakLay L n η N es).FS + (sr2lakLay L n η N es).OS) * ((sr2lakLay L n η N es).labS * 2 ^ Sn) :=
          Nat.mul_le_mul_left _ hlab
      _ = (nP / (sr2lakLay L n η N es).srcW) * (sr2lakLay L n η N es).srcW * 2 ^ Sn := by rw [hsrcW, pow_add]; ring
      _ ≤ nP * 2 ^ Sn := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ ≤ 2 ^ EP * 2 ^ Sn := Nat.mul_le_mul_right _ hP
      _ = 2 ^ (EP + Sn) := (pow_add _ _ _).symm
  have hb2 : 2 ^ (sr2lakLay L n η N es).US * 2 ^ ((sr2lakLay L n η N es).FS + (sr2lakLay L n η N es).OS) * 2 ^ X ≤ 2 ^ Y := by
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb : 2 ^ (sr2lakLay L n η N es).US * sr2lagNOvS (sr2lakLay L n η N es) nP * 2 ^ ((sr2lakLay L n η N es).FS + (sr2lakLay L n η N es).OS) * 2 ^ X ≤ 2 * 2 ^ M := by
    have e : 2 ^ (sr2lakLay L n η N es).US * sr2lagNOvS (sr2lakLay L n η N es) nP * 2 ^ ((sr2lakLay L n η N es).FS + (sr2lakLay L n η N es).OS) * 2 ^ X =
        2 ^ (sr2lakLay L n η N es).US * (nP / (sr2lakLay L n η N es).srcW) * 2 ^ ((sr2lakLay L n η N es).FS + (sr2lakLay L n η N es).OS) * 2 ^ X +
          2 ^ (sr2lakLay L n η N es).US * 2 ^ ((sr2lakLay L n η N es).FS + (sr2lakLay L n η N es).OS) * 2 ^ X := by
      unfold sr2lagNOvS; ring
    have m1 : 2 ^ (EP + Sn) ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have m2 : 2 ^ Y ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    omega
  have hs2 : 2 ^ s ≤ 2 ^ sr2lagSig φ τ := Nat.pow_le_pow_right (by norm_num) hs
  calc (numJ / nP + 1) * (2 ^ (sr2lakLay L n η N es).US * sr2lagNOvS (sr2lakLay L n η N es) nP) * 2 ^ NC * 2 ^ s * 2 ^ X
      ≤ (numJ / nP + 1) * (2 ^ (sr2lakLay L n η N es).US * sr2lagNOvS (sr2lakLay L n η N es) nP) * 2 ^ NC * 2 ^ sr2lagSig φ τ * 2 ^ X :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs2)
    _ = (numJ / nP + 1) * (2 ^ (sr2lakLay L n η N es).US * sr2lagNOvS (sr2lakLay L n η N es) nP * 2 ^ ((sr2lakLay L n η N es).FS + (sr2lakLay L n η N es).OS) * 2 ^ X) := by
        rw [← hnc, pow_add, pow_add]; ring
    _ ≤ (2 * 2 ^ ES) * (2 * 2 ^ M) := Nat.mul_le_mul ha hb
    _ = 2 ^ (2 + ES + M) := by rw [pow_add, pow_add]; ring


/-- **The exponent arithmetic** of the name count (abstract reals). -/
theorem sr2lakzn_arith {ℓ q σ η η' B w G y Lr Sn Y X ES EP nb Cb : ℝ}
    (hℓ1 : 1 ≤ ℓ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (_hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hη : 0 ≤ η)
    (hη' : 16 * q + 9 * η ≤ η') (_hBw0 : 0 ≤ B - w) (hBw : B - w ≤ 3) (hLr : Lr = (ℓ + 1) * (1 + q))
    (hES : ES ≤ ℓ * (w - G + η)) (hEP : EP ≤ ℓ * (B - w + η)) (hSn : Sn ≤ Lr * σ / 8 + nb)
    (hY : Y ≤ Lr * (B - w) + Cb) (hX : ℓ * y ≤ X) (hC : 8 * (5 + nb + Cb) ≤ ℓ * σ)
    (hnb : 0 ≤ nb) (hCb : 0 ≤ Cb) :
    2 + ES + EP + Sn ≤ ℓ * (B - y - G + σ / 4 + η') + X ∧
      2 + ES + Y ≤ ℓ * (B - y - G + σ / 4 + η') + X := by
  have hℓ0 : 0 ≤ ℓ := by linarith
  have p1 := mul_le_mul_of_nonneg_left hη' hℓ0
  have hℓq : 0 ≤ ℓ * q := mul_nonneg hℓ0 hq0
  have p2 : ℓ * q * σ ≤ ℓ * q := by nlinarith
  have p3 : q * σ ≤ 1 := by nlinarith
  have p4 : ℓ * q * (B - w) ≤ ℓ * q * 3 := mul_le_mul_of_nonneg_left hBw hℓq
  have p5 : q * (B - w) ≤ 3 := by nlinarith
  rw [hLr] at hSn hY
  constructor
  · nlinarith
  · nlinarith


/-- The constant absorbed by `N^{σ/8}`: `5 + nb + b_w Σ_j (B_j − w_j)`. -/
noncomputable def sr2lakznC (L : Sr2LaySpec) (n : ℕ) : ℝ :=
  5 + L.nb + sr2lakBw L n * ((∑ j, ((L.blk j).s.B - (L.blk j).w) : ℚ) : ℝ)

include hk hL in
/-- **The name count of a tuple child**: `cJ ≤ N^{B − y − (G + s/ℓ) + σ/4 + kη η}`. -/
theorem sr2lakzn_cJ (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (hη : 0 < η) (hηm : η ≤ sr2lakEmax L)
    (hN1 : 1 ≤ Nat.log2 N) (hℓ : 8 * sr2lakznC L n ≤ (Nat.log2 N : ℝ) * sr2LSlack)
    (hdom : S.dom (es.map (srExchRate N)))
    (φ : Sr2lakDig (sr2lakLay L n η N es)) (τ : Sr2lagTb) {s : ℕ} (hs : s ≤ sr2lagSig φ τ)
    {numJ nP SLOTS : ℕ} (hJ : numJ ≤ nP * SLOTS)
    (hS : SLOTS ≤ srExpSizeExact N (S.w (es.map (srExchRate N)) -
      (S.st (es.map (srExchRate N))).G + η))
    (hP : nP ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
      S.w (es.map (srExchRate N)) + η)) :
    (numJ / nP + 1) * (2 ^ (sr2lakLay L n η N es).US * sr2lagNOvS (sr2lakLay L n η N es) nP) *
        2 ^ ((sr2lagNcF φ τ).length + (sr2lagNcO φ τ).length) ≤
      srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
        L.mix (es.map (srExchRate N)) (fun j => (L.pop j 0).y) -
        ((S.st (es.map (srExchRate N))).G + srExchRate N s) + sr2LSlack / 4 +
        sr2lakKη L n * η) := by
  obtain ⟨parent, tt, htt, hinv⟩ := hset _ hdom
  have hFb := hF _ hdom
  have hFd : sr2fsF (S.st (es.map (srExchRate N))) = (S.st (es.map (srExchRate N))).R +
      (S.st (es.map (srExchRate N))).A + (S.st (es.map (srExchRate N))).B := rfl
  have i1 := hinv.dk; have i2 := hinv.w_lt; have i3 := hinv.A_gt; have i4 := hinv.B_gt
  have i5 := hinv.G_nonneg; have i6 := hinv.G_lt; have i7 := hinv.k_pos; have i8 := hinv.d_pos
  have i9 := hinv.RG
  have hσ := sr2LSlack_pos
  have hσ1 : sr2LSlack ≤ 1 := by sr2_slack
  obtain ⟨hq0, hq1⟩ := sr2lakrk_q hk hL hη hηm
  have hKη := sr2lakrk_Kη hk hL n hη.le
  have hRs : (0 : ℚ) ≤ ∑ j, |(L.blk j).s.R| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hKq : 16 * (η / sr2lnksDel L) + 9 * η ≤ sr2lakKη L n * η := by nlinarith
  obtain ⟨hXr, hSr, hYr⟩ := sr2lakzn_real hk hL n hbig hη hηm hdom
  have hbw : (0 : ℝ) < sr2lakBw L n := by
    rcases Nat.eq_zero_or_pos (sr2lakBw L n) with h | h
    · rw [h] at hbig; simp at hbig; linarith
    · exact_mod_cast h
  have hbigR : (8 : ℝ) ≤ sr2lakBw L n * ((sr2LSlack : ℚ) : ℝ) := by exact_mod_cast hbig
  set ℓ := Nat.log2 N with hℓd
  have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast hN1
  have hLr : sr2lnksLr L η N = ((ℓ : ℝ) + 1) * (1 + ((η / sr2lnksDel L : ℚ) : ℝ)) := by
    show ((((Nat.log2 N : ℚ) + 1) * (1 + η / sr2lnksDel L) : ℚ) : ℝ) = _
    push_cast; ring
  have hLr0 : 0 ≤ sr2lnksLr L η N := by
    rw [hLr]; have : (0 : ℝ) ≤ ((η / sr2lnksDel L : ℚ) : ℝ) := by exact_mod_cast hq0
    positivity
  -- Σ ns ≤ Lr σ / 8 + nb
  have hSn : (sr2lakznS L n η N es : ℝ) ≤ sr2lnksLr L η N * ((sr2LSlack : ℚ) : ℝ) / 8 + L.nb := by
    have h8 : 8 * sr2lnksLr L η N ≤ sr2lnksLr L η N * ((sr2LSlack : ℚ) : ℝ) * sr2lakBw L n := by
      nlinarith
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_right hc hbw
    nlinarith
  -- exponents of the pool sizes
  have h0S : (0 : ℚ) ≤ S.w (es.map (srExchRate N)) - (S.st (es.map (srExchRate N))).G + η := by
    linarith
  have h0P : (0 : ℚ) ≤ (S.st (es.map (srExchRate N))).B - S.w (es.map (srExchRate N)) + η := by
    linarith
  have hES := srDyadicExpExact_le_mul ℓ h0S
  have hEP := srDyadicExpExact_le_mul ℓ h0P
  set ES := srDyadicExpExact ℓ (S.w (es.map (srExchRate N)) - (S.st (es.map (srExchRate N))).G + η)
  set EP := srDyadicExpExact ℓ ((S.st (es.map (srExchRate N))).B - S.w (es.map (srExchRate N)) + η)
  have hnat := sr2lakzn_cJ_nat hk hL n η N es hbig φ τ hs hJ (ES := ES) (EP := EP) hS hP
  set X := sr2lakznX L n η N es
  set Y := sr2lakznY L n η N es
  set Sn := sr2lakznS L n η N es
  set M := max (EP + Sn) Y with hM
  set cJ := (numJ / nP + 1) * (2 ^ (sr2lakLay L n η N es).US * sr2lagNOvS (sr2lakLay L n η N es) nP) *
    2 ^ ((sr2lagNcF φ τ).length + (sr2lagNcO φ τ).length) with hcJ
  -- the real exponent bound
  have hCb : (0 : ℝ) ≤ sr2lakBw L n * ((∑ j, ((L.blk j).s.B - (L.blk j).w) : ℚ) : ℝ) := by
    refine mul_nonneg hbw.le ?_
    have : (0 : ℚ) ≤ ∑ j, ((L.blk j).s.B - (L.blk j).w) := Finset.sum_nonneg fun j _ => by
      have := sr2lakzn_blk hk hL n hbig j
      linarith [this.2.2.2.2.1, this.2.2.2.2.2]
    exact_mod_cast this
  have hC : 8 * (5 + (L.nb : ℝ) + sr2lakBw L n * ((∑ j, ((L.blk j).s.B - (L.blk j).w) : ℚ) : ℝ)) ≤
      (ℓ : ℝ) * ((sr2LSlack : ℚ) : ℝ) := hℓ
  have hBw0 : (0 : ℝ) ≤ (((S.st (es.map (srExchRate N))).B : ℚ) : ℝ) -
      ((S.w (es.map (srExchRate N)) : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ (S.st (es.map (srExchRate N))).B - S.w (es.map (srExchRate N)) := by linarith
    exact_mod_cast this
  have hBw3 : (((S.st (es.map (srExchRate N))).B : ℚ) : ℝ) -
      ((S.w (es.map (srExchRate N)) : ℚ) : ℝ) ≤ 3 := by
    have : (S.st (es.map (srExchRate N))).B - S.w (es.map (srExchRate N)) ≤ 3 := by linarith
    exact_mod_cast this
  have hKqR : 16 * ((η / sr2lnksDel L : ℚ) : ℝ) + 9 * (η : ℝ) ≤ ((sr2lakKη L n * η : ℚ) : ℝ) := by
    exact_mod_cast hKq
  have hYr' := hYr
  push_cast at hES hEP hYr'
  obtain ⟨hc1, hc2⟩ := sr2lakzn_arith (ℓ := (ℓ : ℝ)) (y := ((L.mix (es.map (srExchRate N))
      (fun j => (L.pop j 0).y) : ℚ) : ℝ)) (G := (((S.st (es.map (srExchRate N))).G : ℚ) : ℝ))
    hℓR (by exact_mod_cast hq0) (by exact_mod_cast hq1) (by exact_mod_cast hσ)
    (by exact_mod_cast hσ1) (by exact_mod_cast hη.le) hKqR hBw0 hBw3 hLr hES hEP hSn
    (by push_cast; exact hYr') hXr hC (Nat.cast_nonneg _) hCb
  set r0 : ℝ := (ℓ : ℝ) * ((((S.st (es.map (srExchRate N))).B : ℚ) : ℝ) -
      ((L.mix (es.map (srExchRate N)) (fun j => (L.pop j 0).y) : ℚ) : ℝ) -
      (((S.st (es.map (srExchRate N))).G : ℚ) : ℝ) + ((sr2LSlack : ℚ) : ℝ) / 4 +
      ((sr2lakKη L n * η : ℚ) : ℝ)) with hr0
  have hreal : ((2 + ES + M : ℕ) : ℝ) ≤ r0 + X := by
    rcases le_total (EP + Sn) Y with h | h
    · rw [hM, max_eq_right h]; push_cast; linarith
    · rw [hM, max_eq_left h]; push_cast; linarith
  -- integer conclusion
  have hcJ0 : 0 < cJ := by rw [hcJ]; unfold sr2lagNOvS; positivity
  have hsX : s + X ≤ 2 + ES + M := by
    have : 2 ^ (s + X) ≤ 2 ^ (2 + ES + M) := by
      rw [pow_add]
      calc 2 ^ s * 2 ^ X ≤ cJ * (2 ^ s * 2 ^ X) := Nat.le_mul_of_pos_left _ hcJ0
        _ = cJ * 2 ^ s * 2 ^ X := (mul_assoc _ _ _).symm
        _ ≤ _ := hnat
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  set e := 2 + ES + M - (s + X) with he
  have hce : cJ ≤ 2 ^ e := by
    have h2 : cJ * 2 ^ (s + X) ≤ 2 ^ e * 2 ^ (s + X) := by
      rw [← pow_add, he, Nat.sub_add_cancel hsX, pow_add, ← mul_assoc]; exact hnat
    exact Nat.le_of_mul_le_mul_right h2 (by positivity)
  have heR : (e : ℝ) ≤ r0 - s := by
    have : (e : ℝ) = ((2 + ES + M : ℕ) : ℝ) - s - X := by
      rw [he, Nat.cast_sub hsX]; push_cast; ring
    rw [this]; linarith
  set r : ℚ := (S.st (es.map (srExchRate N))).B -
        L.mix (es.map (srExchRate N)) (fun j => (L.pop j 0).y) -
        ((S.st (es.map (srExchRate N))).G + srExchRate N s) + sr2LSlack / 4 +
        sr2lakKη L n * η with hr
  have hx : (srExchRate N s : ℝ) * ℓ = s := by
    unfold srExchRate
    have : max 1 (ℓ : ℚ) = ℓ := max_eq_right (by exact_mod_cast hN1)
    rw [this]; push_cast; field_simp
  have hrr : (ℓ : ℝ) * (r : ℝ) = r0 - s := by
    rw [hr, hr0, ← hx]; push_cast; ring
  have hr0' : (0 : ℝ) ≤ (r : ℝ) := by
    have : (0 : ℝ) ≤ (ℓ : ℝ) * (r : ℝ) := by rw [hrr]; linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
    exact nonneg_of_mul_nonneg_right (by linarith) (by linarith : (0 : ℝ) < ℓ) |>.trans' le_rfl
  have hrq : (0 : ℚ) ≤ r := by exact_mod_cast hr0'
  refine hce.trans ?_
  unfold srExpSizeExact
  refine Nat.pow_le_pow_right (by norm_num) ?_
  rw [srDyadicExpExact_ge_iff _ _ hrq]
  rw [hrr]; exact heR

end Names


/-! ## 5. The sizes of the positive family -/

section Done

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)

include hk hL in
/-- Affine populations `0, 1` share `y` and have `r = D = 0`. -/
theorem sr2lakzn_pop (j : Fin L.nb) {p : ℕ} (hp : p < 2) :
    (L.pop j p).y = (L.pop j 0).y ∧ (L.pop j p).r = 0 ∧ (L.pop j p).D = 0 := by
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  unfold Sr2LaySpec.pop sr2stBlockPops
  rw [hr]
  interval_cases p <;> exact ⟨rfl, rfl, rfl⟩

include hk hL in
/-- **The child of an affine tuple**: `(A, X, B − y, G + σ/ℓ)`. -/
theorem sr2lakzn_child (N : ℕ) (es σs : List ℕ) {p : ℕ} (hp : p < 2) :
    (sr2stChild S L N es σs p false).A = (S.st (es.map (srExchRate N))).A ∧
      (sr2stChild S L N es σs p false).X = (S.st (es.map (srExchRate N))).X ∧
      (sr2stChild S L N es σs p false).B = (S.st (es.map (srExchRate N))).B -
        L.mix (es.map (srExchRate N)) (fun j => (L.pop j 0).y) ∧
      (sr2stChild S L N es σs p false).G =
        (S.st (es.map (srExchRate N))).G + srExchRate N σs.sum := by
  have hy : L.mix (es.map (srExchRate N)) (fun j => (L.pop j p).y) =
      L.mix (es.map (srExchRate N)) (fun j => (L.pop j 0).y) := by
    unfold Sr2LaySpec.mix
    exact Finset.sum_congr rfl fun j _ => by simp only [(sr2lakzn_pop hk hL j hp).1]
  have hr : L.mix (es.map (srExchRate N)) (fun j => (L.pop j p).r) = 0 := by
    unfold Sr2LaySpec.mix
    exact Finset.sum_eq_zero fun j _ => by simp only [(sr2lakzn_pop hk hL j hp).2.1, mul_zero]
  have hD : L.mix (es.map (srExchRate N)) (fun j => (L.pop j p).D) = 0 := by
    unfold Sr2LaySpec.mix
    exact Finset.sum_eq_zero fun j _ => by simp only [(sr2lakzn_pop hk hL j hp).2.2, mul_zero]
  simp only [sr2stChild, Sr2Lists.child, Bool.false_eq_true, ite_false, hy, hr, hD]
  exact ⟨by ring, by ring, by ring, trivial⟩

include hk hL in
/-- **The sizes of the positive family** at `n`, for `N` with `8 C ≤ ℓ σ`. -/
theorem sr2lakzn_sizes_at (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) {n : ℕ}
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (Dn : ℚ → ℕ → List ℕ → ℕ) (T : Sr2lakTestsT L n)
    {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN1 : 1 ≤ Nat.log2 N)
    (hℓ : 8 * sr2lakznC L n ≤ (Nat.log2 N : ℝ) * sr2LSlack) {es : List ℕ} {lim : Limits}
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE) (hR : 0 < numR) (hJ : 0 < numJ) :
    Sr2lakzuSizesF S L N es (sr2lakKη L n * η)
      (sr2lakFamOf ((sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)).fd η N es inst π
        (Sr2lcRd.ofCsr csr) hR hJ) inst π (Sr2lcRd.ofCsr csr)) := by
  intro φ _ ξ c hc
  obtain ⟨τ, -, hpop, hsig, -, hcI, hcJ, hcA⟩ := sr2lakFamOf_tup_mem _ inst π _ φ ξ hc
  have hp : c.pop < 2 := by rw [hpop]; exact sr2lag_pop_lt _ _ _ _ τ
  obtain ⟨eA, eX, eB, eG⟩ := sr2lakzn_child hk hL (S := S) N es c.sig hp
  dsimp only
  rw [eA, eX, eB, eG]
  have hdom := hpre.dom
  obtain ⟨parent, tt, htt, hinv⟩ := hset _ hdom
  have i1 := hinv.X_le; have i2 := hinv.w_lt; have i3 := hinv.A_gt; have i0 := hinv.X_nonneg
  have hσ := sr2LSlack_pos
  have hKη := sr2lakrk_Kη hk hL n hη.le
  obtain ⟨hq0, -⟩ := sr2lakrk_q hk hL hη hηm
  have hRs : (0 : ℚ) ≤ ∑ j, |(L.blk j).s.R| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hKq : η ≤ sr2lakKη L n * η := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hcI]
    exact hpre.size.2.1.trans (srExpSizeExact_mono _ (by linarith) (by linarith))
  · rw [hcJ]
    have hs : c.sig.sum ≤ sr2lagSig φ (sr2lagTbAt φ τ) := by
      rw [hsig]
      show ((List.range _).map _).sum ≤ _
      rw [sr2lakos_sum_map_range]
      exact sr2lakos_sigG_sum _ _
    exact sr2lakzn_cJ hk hL n η N es hset hF hbig hη hηm hN1 hℓ hdom φ _ hs
      hpre.pool.2.2.1 hpre.pool.2.2.2.2.2.2.2 hpre.pool.2.2.2.2.2.1
  · rw [hcA]
    exact (Finset.sup_le fun v _ => csr.row_eLen_le v).trans (hpre.size.2.2.2.1.trans
      (srExpSizeExact_mono _ (by linarith) (by linarith)))

include hk hL in
theorem sr2lakzn_sizes_done (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) :
    ∃ n0, ∀ n ≥ n0, Sr2lakzuSizes S L n := by
  obtain ⟨n2, h2⟩ := sr2lakrk_bw_big hk hL
  refine ⟨n2, fun n hn Dn T η hη hηm => ?_⟩
  have hbig := h2 n hn
  have hσ := sr2LSlack_pos
  set ℓ0 := ⌈8 * sr2lakznC L n / ((sr2LSlack : ℚ) : ℝ)⌉₊ with hℓ0
  refine ⟨2 ^ (ℓ0 + 1), 1, 0, Nat.one_le_two_pow, le_rfl,
    fun lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre => ⟨?_, ?_⟩⟩
  · intro hR hJ _
    have hN0 : N ≠ 0 := by have := Nat.one_le_two_pow (n := ℓ0 + 1); omega
    have hlog : ℓ0 + 1 ≤ Nat.log2 N := (Nat.le_log2 hN0).2 hN
    have hσR : (0 : ℝ) < ((sr2LSlack : ℚ) : ℝ) := by exact_mod_cast hσ
    have hℓ : 8 * sr2lakznC L n ≤ (Nat.log2 N : ℝ) * sr2LSlack := by
      have h1 := Nat.le_ceil (8 * sr2lakznC L n / ((sr2LSlack : ℚ) : ℝ))
      have h2 : ((ℓ0 : ℕ) : ℝ) ≤ (Nat.log2 N : ℝ) := by exact_mod_cast (by omega : ℓ0 ≤ Nat.log2 N)
      rw [← hℓ0] at h1
      have h3 := (div_le_iff₀ hσR).1 (h1.trans h2)
      exact h3
    exact sr2lakzn_sizes_at hk hL hset hF hbig Dn T hη hηm (by omega) hℓ hpre hR hJ
  · intro _ _
    exact sr2lakzu_sizes_deg S L N es _ inst π (Sr2lcRd.ofCsr csr) _


end Done

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2lakas` (main-assigned name). `sr2lakas_Csz`: for all large `n` and every estimator
`(Dn, T)`, the size half `Sr2lakrcaSizeObl S L n Dn T` of piece C's obligation (positive sizes
given GoodX at good digits, degenerate sizes at good digits likewise). The layout half is proved
in ModSr2LayAffineKindRecipeCAsm (`sr2lakrca_C`).
-/

namespace APSPResearch.Modular.SharedRows

set_option linter.unusedVariables false in
def sr2lakas_Csz.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m)
    (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (_ :
    ∃ n0, ∀ n ≥ n0, ∀ (Dn : ℚ → ℕ → List ℕ → ℕ) (T : Sr2lakTestsT L n),
      Sr2lakrcaSizeObl S L n Dn T) :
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
Prefix `sr2lakzw` (continued).
* `sr2lakzw_at`: at `N ≥ N0 = sr2lakzwN0 L n` and every good digit vector of the recipe layout,
  the `price` bound (`sr2lakzw_price`) and the `sz` bounds `nd, rad, nP, nCls, nOut ≤ N^{K0}`
  (`K0 = sr2lakzwK0 L n η`).
* `sr2lakzw_PS`: `∃ n0, ∀ n ≥ n0, Sr2lakzuPS S L n`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

/-- `a ≤ c N^r`, `c ≤ N`, `r + 1 ≤ K` give `a ≤ N^K`. -/
theorem sr2lakzw_toNat {a N K : ℕ} {c r : ℝ} (hN : 1 ≤ N) (h : (a : ℝ) ≤ c * (N : ℝ) ^ r)
    (hc : c ≤ N) (hr : r + 1 ≤ K) : a ≤ N ^ K := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : c * (N : ℝ) ^ r ≤ (N : ℝ) ^ (r + 1) := by
    rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm ((N : ℝ) ^ r)]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have h2 : (N : ℝ) ^ (r + 1) ≤ (N : ℝ) ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hr
  rw [Real.rpow_natCast] at h2
  exact_mod_cast h.trans (h1.trans h2)

/-- The `sz` exponent `K0 = 16 Wc + 8 + 2⌈η⌉`. -/
noncomputable def sr2lakzwK0 (L : Sr2LaySpec) (n : ℕ) (η : ℚ) : ℕ :=
  16 * sr2lakzwWc L n + 8 + 2 * ⌈η⌉₊

/-- The base threshold. -/
noncomputable def sr2lakzwN0 (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  max (max 1 (sr2lakzwCnd L n))
    (max (272 * Nat.factorial (sr2lakzwWc L n)) ⌈4 * (2 : ℝ) ^ (6 + ∑ j, sr2lakzwG L n j)⌉₊)

section At

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

include hk hL in
/-- `2^{Σ ns G} ≤ 2^{6 + Σ G} N^6` (the core of the price, for `nOut`). -/
theorem sr2lakzw_core (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbw : 0 < sr2lakBw L n) (h24 : (24 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) (hN : 1 ≤ N)
    (hdom : S.dom (es.map (srExchRate N))) :
    (2 : ℝ) ^ (∑ j, (sr2lakNs L n η N es j : ℝ) * sr2lakzwG L n j) ≤
      (2 : ℝ) ^ (6 + ∑ j, sr2lakzwG L n j) * (N : ℝ) ^ (6 : ℝ) := by
  set xs := es.map (srExchRate N) with hxs
  have hbwR : (0 : ℝ) < (sr2lakBw L n : ℝ) := by exact_mod_cast hbw
  have hmix := sr2lakzw_mixG hk hL n h24 hdom
  have hG0 := sr2lakzw_G_nonneg hk hL n
  set Z : ℝ := (((sr2fsF (S.st xs) - S.d xs - S.w xs : ℚ)) : ℝ) with hZ
  obtain ⟨parent, tt, -, hinv⟩ := hset xs hdom
  have hd := hinv.d_pos; have hX0 := hinv.X_nonneg; have hXw := hinv.X_le
  have hσ := sr2LSlack_pos
  have hF3 := hF xs hdom
  have hZ3 : Z ≤ 3 := by
    have : sr2fsF (S.st xs) - S.d xs - S.w xs ≤ 3 := by linarith
    simp only [hZ]; exact_mod_cast this
  have hZ0 : 0 ≤ Z := by
    have h0 : 0 ≤ ∑ j, ((L.lam xs j : ℚ) : ℝ) * sr2lakzwG L n j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by exact_mod_cast hL.lam_nonneg xs hdom j) (hG0 j)
    by_contra h; push Not at h
    have : (sr2lakBw L n : ℝ) * Z < 0 := mul_neg_of_pos_of_neg hbwR h
    linarith
  have hpow := sr2lakzw_powG hk hL n η N es hbw hη hηm hN hdom (sr2lakzwG L n) hG0 hZ0 hZ3 hmix
  obtain ⟨-, hq1⟩ := sr2lakrk_q hk hL hη hηm
  have hq1' : ((η / sr2lnksDel L : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hq1
  refine hpow.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)) (by positivity))

include hk hL in
/-- **All `price`/`sz` bounds at one instance** (`N ≥ N0`, good digits). -/
theorem sr2lakzw_at (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (h24 : (24 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) (hN0 : sr2lakzwN0 L n ≤ N) {lim : Light.Limits}
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE) :
    sr2lagND (sr2lakLay L n η N es) ≤ N ^ sr2lakzwK0 L n η ∧
      sr2lagRad (sr2lakLay L n η N es) ≤ N ^ sr2lakzwK0 L n η ∧
      nP ≤ N ^ sr2lakzwK0 L n η ∧ numR * nP ≤ N ^ sr2lakzwK0 L n η ∧
      ∀ φ : Sr2lakDig (sr2lakLay L n η N es),
        ((sr2lagRepsX φ).card : ℝ) * 17 ^ (sr2lakLay L n η N es).dX ≤
          2 * 2 ^ (17 * (sr2lakLay L n η N es).mF) →
        (sr2lagPts (numR := numR) (sr2lakLay L n η N es) φ π).nOut ≤ N ^ sr2lakzwK0 L n η ∧
        ((sr2lagPts (numR := numR) (sr2lakLay L n η N es) φ π).nOut : ℝ) *
          (2 : ℝ) ^ ((((sr2lakM L * (sr2lakLay L n η N es).t : ℕ)) : ℝ) *
            incMixPrice (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ).1) * (2 : ℝ) ^ w ≤
          sr2lcPow (sr2lakzwC L n) (sr2lakzwK0 L n η) N
            (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
              sr2lakKη L n * η) := by
  have hdom := hpre.dom
  set xs := es.map (srExchRate N) with hxs
  have hσ := sr2LSlack_pos
  have hbw : 0 < sr2lakBw L n := by
    rcases Nat.eq_zero_or_pos (sr2lakBw L n) with h | h
    · rw [h] at hbig; norm_num at hbig
    · exact h
  have hbw1 : 1 ≤ sr2lakBw L n := hbw
  have hN : 1 ≤ N := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hN0
  have hCnd : sr2lakzwCnd L n ≤ N := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hN0
  have hRad : 272 * Nat.factorial (sr2lakzwWc L n) ≤ N :=
    (le_max_left _ _ |>.trans (le_max_right _ _)).trans hN0
  have hCO : 4 * (2 : ℝ) ^ (6 + ∑ j, sr2lakzwG L n j) ≤ N := by
    have h1 := Nat.le_ceil (4 * (2 : ℝ) ^ (6 + ∑ j, sr2lakzwG L n j))
    have h2 : (⌈4 * (2 : ℝ) ^ (6 + ∑ j, sr2lakzwG L n j)⌉₊ : ℝ) ≤ N := by
      exact_mod_cast (le_max_right _ _ |>.trans (le_max_right _ _)).trans hN0
    linarith
  set K0 := sr2lakzwK0 L n η with hK0
  set W := sr2lakzwWc L n
  have hηc : (η : ℝ) ≤ (⌈η⌉₊ : ℝ) := by exact_mod_cast Nat.le_ceil η
  have hKr : ∀ r : ℝ, r ≤ 7 + 2 * (η : ℝ) → r + 1 ≤ (K0 : ℝ) := fun r hr => by
    simp only [hK0, sr2lakzwK0]; push_cast
    have : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg _
    linarith
  have hK1 : 1 ≤ K0 := by simp only [hK0, sr2lakzwK0]; omega
  have hNK : N ≤ N ^ K0 := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ K0 := Nat.pow_le_pow_right hN hK1
  -- state facts
  obtain ⟨parent, tt, htt, hinv⟩ := hset xs hdom
  have hF3 := hF xs hdom
  have := hinv.A_gt; have := hinv.B_gt; have := hinv.RG; have := hinv.G_lt; have := hinv.w_lt
  have := hinv.X_nonneg; have := hinv.X_le; have := hinv.G_nonneg
  unfold sr2fsF at hF3
  have hη0 : (0 : ℝ) ≤ (η : ℝ) := by exact_mod_cast hη.le
  -- pools and rows
  have hnP : (nP : ℝ) ≤ 1 * (N : ℝ) ^ ((((S.st xs).B - S.w xs + η : ℚ)) : ℝ) := by
    rw [one_mul]
    exact (Nat.cast_le.2 hpre.pool.2.2.2.2.2.1).trans
      (srExpSizeExact_le_rpow hN (by linarith))
  have hR : (numR : ℝ) ≤ (N : ℝ) ^ ((((S.st xs).R + η : ℚ)) : ℝ) :=
    (Nat.cast_le.2 hpre.size.1).trans (srExpSizeExact_le_rpow hN (by linarith))
  have hB3 : (S.st xs).B - S.w xs ≤ 3 := by linarith
  have hR3 : (S.st xs).R ≤ 3 := by linarith
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨?_, ?_, ?_, ?_, fun φ hX => ⟨?_, ?_⟩⟩
  · -- nd
    have h := sr2lakzw_nd_pow hk hL n η N es hbw1 hη hηm hN hdom
    calc sr2lagND (sr2lakLay L n η N es) ≤ sr2lakzwCnd L n * N ^ (16 * W) := h
      _ ≤ N * N ^ (16 * W) := Nat.mul_le_mul_right _ hCnd
      _ = N ^ (16 * W + 1) := by ring
      _ ≤ N ^ K0 := Nat.pow_le_pow_right hN (by simp only [hK0, sr2lakzwK0]; omega)
  · -- rad
    exact (sr2lakzw_rad_le L n η N es).trans (hRad.trans hNK)
  · -- nP
    refine sr2lakzw_toNat hN hnP (by linarith) (hKr _ ?_)
    push_cast; have : ((((S.st xs).B - S.w xs : ℚ)) : ℝ) ≤ 3 := by exact_mod_cast hB3
    push_cast at this; linarith
  · -- nCls
    have h : ((numR * nP : ℕ) : ℝ) ≤ 1 * ((N : ℝ) ^ ((((S.st xs).R + η : ℚ)) : ℝ) *
        (N : ℝ) ^ ((((S.st xs).B - S.w xs + η : ℚ)) : ℝ)) := by
      rw [Nat.cast_mul, one_mul]
      exact mul_le_mul hR (by simpa using hnP) (Nat.cast_nonneg _) (by positivity)
    rw [← Real.rpow_add (by linarith)] at h
    refine sr2lakzw_toNat hN h (by linarith) (hKr _ ?_)
    have h1 : ((S.st xs).R : ℝ) ≤ 3 := by exact_mod_cast hR3
    have h2 : ((((S.st xs).B - S.w xs : ℚ)) : ℝ) ≤ 3 := by exact_mod_cast hB3
    push_cast at h1 h2 ⊢; linarith
  · -- nOut
    have hO := sr2lakzy_nOut hk hL n η N es hbig hN hη.le φ (numR := numR) π hX
      (sr2lakzw_nP hk hL n η N es hbw hη.le hN hdom hpre.pool.2.2.2.2.2.1)
    have hc := sr2lakzw_core hk hL n η N es hset hF hbw h24 hη hηm hN hdom
    have hEs : sr2lakzyEs L n η N es ≤ ∑ j, (sr2lakNs L n η N es j : ℝ) * sr2lakzwG L n j := by
      unfold sr2lakzyEs
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hc0 := (sr2lakrk_cost_pos hk hL j).le
      have hSc0 : 0 ≤ sr2lakzwSc L := Finset.sum_nonneg fun _ _ => abs_nonneg _
      unfold sr2lakzwG
      have : 0 ≤ (sr2lakBp L n : ℝ) * sr2lakCost L j := by positivity
      have : 0 ≤ (sr2lakBp L n : ℝ) * (sr2lakH L n : ℝ) * sr2lakzwSc L / (sr2lakK L n : ℝ) := by
        positivity
      linarith
    have h2 : (2 : ℝ) ^ sr2lakzyEs L n η N es ≤
        (2 : ℝ) ^ (6 + ∑ j, sr2lakzwG L n j) * (N : ℝ) ^ (6 : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hEs).trans hc
    have h3 : ((sr2lagPts (numR := numR) (sr2lakLay L n η N es) φ π).nOut : ℝ) ≤
        (4 * (2 : ℝ) ^ (6 + ∑ j, sr2lakzwG L n j)) * (N : ℝ) ^ ((η : ℝ) + 6) := by
      have e : (N : ℝ) ^ ((η : ℝ) + 6) = (N : ℝ) ^ ((η : ℚ) : ℝ) * (N : ℝ) ^ (6 : ℝ) :=
        Real.rpow_add (by linarith) _ _
      rw [e]
      have hY : (0 : ℝ) ≤ (N : ℝ) ^ ((η : ℚ) : ℝ) := by positivity
      calc _ ≤ 4 * (N : ℝ) ^ ((η : ℚ) : ℝ) * (2 : ℝ) ^ sr2lakzyEs L n η N es := hO
        _ ≤ 4 * (N : ℝ) ^ ((η : ℚ) : ℝ) *
            ((2 : ℝ) ^ (6 + ∑ j, sr2lakzwG L n j) * (N : ℝ) ^ (6 : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    exact sr2lakzw_toNat hN h3 hCO (hKr _ (by linarith))
  · -- price
    exact sr2lakzw_price hk hL n η N es hset hF hbig h24 hη hηm hN hpre φ hX K0

end At


section PS

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)

include hk hL in
/-- `24 ≤ b_w σ` for all large `n`. -/
theorem sr2lakzw_bw24 : ∃ n0, ∀ n ≥ n0, (24 : ℚ) ≤ sr2lakBw L n * sr2LSlack := by
  obtain ⟨n0, h0⟩ := sr2lakrk_bw_ge hk hL ⌈24 / sr2LSlack⌉₊
  refine ⟨n0, fun n hn => ?_⟩
  have hσ := sr2LSlack_pos
  have h1 := Nat.le_ceil (24 / sr2LSlack)
  have h2 : (⌈24 / sr2LSlack⌉₊ : ℚ) ≤ sr2lakBw L n := by exact_mod_cast h0 n hn
  have h3 : 24 / sr2LSlack ≤ sr2lakBw L n := h1.trans h2
  rwa [div_le_iff₀ hσ] at h3

include hk hL in
/-- **The `price` and `sz` fields** (`Sr2lakzuPS`) for all large `n`. -/
theorem sr2lakzw_PS (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) :
    ∃ n0, ∀ n ≥ n0, Sr2lakzuPS S L n := by
  obtain ⟨n1, h1⟩ := sr2lakrk_bw_big hk hL
  obtain ⟨n2, h2⟩ := sr2lakzw_bw24 hk hL
  refine ⟨max n1 n2, fun n hn Dn T η hη hηm => ?_⟩
  have hbig := h1 n ((le_max_left _ _).trans hn)
  have h24 := h2 n ((le_max_right _ _).trans hn)
  refine ⟨sr2lakzwN0 L n, sr2lakzwC L n, sr2lakzwK0 L n η,
    (le_max_left _ _).trans (le_max_left _ _), sr2lakzwC_ge hk hL n,
    fun lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ :=
    sr2lakzw_at hk hL n η N es hset hF hbig h24 hη hηm hN (lim := lim) (w := w) (π := π) hpre
  refine ⟨fun hR hJ hg => ⟨fun φ hφ => (a5 φ (hg φ hφ).2).2, a1, a2,
      fun φ hφ => ⟨a4, (a5 φ (hg φ hφ).2).1, le_rfl⟩, a3⟩,
    fun hnd hg => ⟨fun φ hφ => (a5 φ (hg φ hφ).2).2, a1, a2,
      fun φ hφ => ⟨a4, (a5 φ (hg φ hφ).2).1, le_rfl⟩, a3⟩⟩

end PS

/-- **Piece C sizes of the affine kind** (`sr2lakas_Csz`), with the tuple-side fields from
`sr2lakzu_work` / `sr2lakzu_sizes`. -/
theorem sr2lakas_Csz_done : stub_pi% @sr2lakas_Csz.stmt := by
  intro S L hk hL hset m har hF hlam hbd
  obtain ⟨n1, h1⟩ := sr2lakzw_PS hk hL hset hF
  obtain ⟨n2, h2⟩ := sr2lakzh_work_done S L hk hL hset hF
  obtain ⟨n3, h3⟩ := sr2lakzn_sizes_done hk hL hset hF
  refine sr2lakzz_Csz hk hL hset hF ⟨max n1 (max n2 n3), fun n hn => sr2lakzu_obl
    (h1 n ((le_max_left _ _).trans hn))
    (h2 n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)))
    (h3 n ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))⟩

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
# W16(a) affine kind RAM, E0 (L): the layout-record writer contract (`ModSr2LayAffineKindRamFrLe`)

Prefix `sr2lakrfle`.
* the block counts at `PARB + 4 + j` (`sr2lakrfle_ns`: the param machine never writes them);
* every header entry is at most `sr2lakrfleWb (nB·Ct) nB Ct` (`sr2lakrfle_hdr_le`, `Ct` the sum of
  the type table), and `nB ≤ c₁(log₂ N + 1) + nb` makes the need polynomial in `N`;
* the time is at most `(3000 + 200 nb) · Sz` (`sr2lakrfle_T_le`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. The block counts in the param block -/

theorem sr2lakrfle_dots_o {nb : ℕ} {W : ℕ → ℕ → ℕ} :
    ∀ Q, ∀ i ∈ sr2lakrmDots nb W Q, 4 + nb ≤ i.o
  | 0 => by simp [sr2lakrmDots]
  | Q + 1 => by
    intro i hi
    simp only [sr2lakrmDots, List.mem_append] at hi
    rcases hi with hi | hi
    · exact sr2lakrfle_dots_o Q i hi
    · rcases sr2lnkrm_dot_o i hi with h | h <;> rw [h] <;> unfold sr2lakrmM <;> omega

/-- The param machine writes no block count. -/
theorem sr2lakrfle_o (nb : ℕ) (W : ℕ → ℕ → ℕ) (radTab : List ℕ) (cap : ℕ) :
    ∀ i ∈ sr2lakrmL nb W radTab cap, i.o < 4 ∨ 4 + nb ≤ i.o := by
  intro i hi
  simp only [sr2lakrmL, List.mem_append] at hi
  rcases hi with (((hi | hi) | hi) | hi) | hi
  · exact Or.inr (sr2lakrfle_dots_o 12 i hi)
  · simp only [sr2lakrmMid, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> simp only [Sr2lkriIns.o, sr2lakrmM] <;> omega
  · obtain ⟨j, -, h⟩ := sr2lnkrm_cd_o i hi
    rw [h]; unfold sr2lakrmM; omega
  · rcases sr2lnkrm_dot_o i hi with h | h <;> rw [h] <;> unfold sr2lakrmM <;> omega
  · simp only [sr2lakrmTail, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Sr2lkriIns.o, sr2lakrmM] <;> omega

/-- **The block counts** `ns_j` at `PARB + 4 + j`. -/
theorem sr2lakrfle_ns {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} {μ : ℕ → ℤ}
    {PARB : ℕ} (h : Seg μ PARB (sr2lakrvPar L n η N es)) {j : ℕ} (hj : j < L.nb) :
    μ (PARB + 4 + j) = (sr2lakrflNs L n η N es j : ℤ) := by
  have hi : 4 + j < (sr2lakrvPar L n η N es).length := by
    rw [sr2lakrv_par_length]; unfold sr2lakrmNp sr2lakrmM; omega
  have h1 := h (4 + j) hi
  rw [← add_assoc] at h1
  rw [h1]
  simp only [sr2lakrvPar, List.getElem_set_ne (show (0 : ℕ) ≠ 4 + j by omega), sr2lnkrqPar,
    List.getElem_ofFn]
  rw [sr2lnkrm_keep (fun i hi => ?_)]
  · rw [(sr2lakrb_g0 hk hL n hη N es).2.1 ⟨j, hj⟩]
    simp [sr2lakrflNs, hj]
  · unfold sr2lakrbL at hi
    rcases sr2lakrfle_o _ _ _ _ i hi with h | h <;> omega

/-! ## 2. The word bound of the header -/

/-- The word bound: `16 (X+1)² 2^{7X} + nB + Ct + 272`. -/
def sr2lakrfleWb (X nB Ct : ℕ) : ℕ := 16 * (X + 1) ^ 2 * 2 ^ (7 * X) + nB + Ct + 272

theorem sr2lakrfle_Wb_mono {X X' nB nB' Ct : ℕ} (hX : X ≤ X') (hn : nB ≤ nB') :
    sr2lakrfleWb X nB Ct ≤ sr2lakrfleWb X' nB' Ct := by
  unfold sr2lakrfleWb
  have h1 : (X + 1) ^ 2 ≤ (X' + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : 2 ^ (7 * X) ≤ 2 ^ (7 * X') := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := Nat.mul_le_mul h1 h2
  nlinarith

theorem sr2lakrfle_mx_le (x : ℕ → ℕ) (m0 c : ℕ) (n : ℕ) (hx : ∀ b < n, x b ≤ c) :
    sr2lkrflMx x m0 n ≤ m0 + c := by
  induction n with
  | zero => simp [sr2lkrflMx]
  | succ n ih =>
    simp only [sr2lkrflMx]
    have := ih fun b hb => hx b (by omega)
    have := hx n (by omega)
    omega

section Hdr

variable {lay : Sr2lakLay} {nb : ℕ} {ns dxk dzk : ℕ → ℕ} (hsh : Sr2lakrflShape lay nb ns dxk dzk)
  {Ct : ℕ} (hCt : ∀ x < nb, ∀ q < 21, (sr2lakrflRowOf lay dxk dzk x).getD q 0 ≤ Ct)
include hsh hCt

theorem sr2lakrfle_tot_le (c : ℕ) : sr2lakrflTot lay nb ns dxk dzk c ≤ lay.nB * Ct := by
  have hbt : ∀ b < lay.nB, sr2lakrflBt ns nb b < nb := fun b hb =>
    sr2lakrfl_xs_lt (by rw [← hsh.nB]; exact hb)
  unfold sr2lakrflTot sr2lkrflPs
  split_ifs with h
  · calc _ ≤ ∑ _i ∈ range lay.nB, Ct := sum_le_sum fun i hi =>
          hCt _ (hbt i (mem_range.1 hi)) _ (by omega)
      _ = _ := by simp
  · by_cases h2 : c - 17 < 3
    · calc _ ≤ ∑ _i ∈ range lay.nB, Ct := sum_le_sum fun i hi =>
            hCt _ (hbt i (mem_range.1 hi)) _ (by omega)
        _ = _ := by simp
    · calc _ ≤ ∑ _i ∈ range lay.nB, 0 := sum_le_sum fun i hi => by
            simp only [sr2lakrflX2, sr2lakrflRowOf, sr2lakrflRow]
            rw [List.getD_eq_default _ _ (by simp; omega)]
        _ ≤ _ := by simp

theorem sr2lakrfle_rad_le : sr2lagRad lay ≤ 272 + Ct := by
  rw [sr2lakrfl_rad hsh]
  refine sr2lakrfle_mx_le _ _ _ _ fun b hb => hCt _ ?_ _ (by norm_num)
  exact sr2lakrfl_xs_lt (by rw [← hsh.nB]; exact hb)

/-- **Every header entry is at most `sr2lakrfleWb (nB·Ct) nB Ct`.** -/
theorem sr2lakrfle_hdr_le : ∀ x ∈ sr2lakqHdr lay, x ≤ sr2lakrfleWb (lay.nB * Ct) lay.nB Ct := by
  rw [← sr2lakrfl_hdr hsh]
  have ht := sr2lakrfle_tot_le hsh hCt
  have hr := sr2lakrfle_rad_le hsh hCt
  set t := sr2lakrflTot lay nb ns dxk dzk
  set X := lay.nB * Ct
  set E := 2 ^ (7 * X) with hE
  have hE1 : 1 ≤ E := Nat.one_le_two_pow
  have hXE : X < 2 ^ X := Nat.lt_two_pow_self
  have hXE' : 2 ^ X ≤ E := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLabS : sr2lakrflLabS t ≤ E := by
    unfold sr2lakrflLabS
    have a1 : 2 ^ t 4 ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) (ht 4)
    have a2 : 17 ^ t 5 ≤ 2 ^ (5 * X) := by
      calc 17 ^ t 5 ≤ 32 ^ t 5 := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ (5 * t 5) := by rw [pow_mul]; norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by have := ht 5; omega)
    have a3 : 2 ^ t 6 ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) (ht 6)
    calc _ ≤ 2 ^ X * 2 ^ (5 * X) * 2 ^ X := Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
      _ = E := by rw [hE, ← pow_add, ← pow_add]; ring_nf
  have hLabT : sr2lakrflLabT t ≤ E := by
    unfold sr2lakrflLabT
    calc _ ≤ 2 ^ X * 2 ^ X := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (ht 7))
          (Nat.pow_le_pow_right (by norm_num) (ht 8))
      _ = 2 ^ (2 * X) := by rw [← pow_add]; ring_nf
      _ ≤ E := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hDIn : sr2lakrflDIn t ≤ 7 * X := by
    unfold sr2lakrflDIn
    have := ht 17; have := ht 18; have := ht 4; have := ht 5; have := ht 6; have := ht 7
    have := ht 8; omega
  have hP : sr2lakrflOffP t ≤ X * X := Nat.mul_le_mul (ht 0) (ht 17)
  have hT : sr2lakrflOffT t ≤ 8 * (X * X) := by
    unfold sr2lakrflOffT
    have := Nat.mul_le_mul (ht 2) hDIn
    nlinarith
  have hFF : sr2lakrflOffFF t ≤ 9 * (X * X) := by
    unfold sr2lakrflOffFF
    have := Nat.mul_le_mul (ht 5) (ht 17)
    nlinarith
  have hOF : sr2lakrflOffOF t ≤ 9 * (X * X) + E * X := by
    unfold sr2lakrflOffOF
    have := Nat.mul_le_mul hLabS (ht 15)
    omega
  have hND : sr2lakrflND t ≤ 9 * (X * X) + E * X + X := by
    unfold sr2lakrflND
    have := ht 16
    omega
  have hZ1 : X * X ≤ (X + 1) ^ 2 * E := by nlinarith
  have hZ2 : E * X ≤ (X + 1) ^ 2 * E := by nlinarith
  have hZ3 : E ≤ (X + 1) ^ 2 * E := by nlinarith
  have hZ4 : X ≤ (X + 1) ^ 2 * E := by nlinarith
  have hWb : sr2lakrfleWb X lay.nB Ct = 16 * ((X + 1) ^ 2 * E) + lay.nB + Ct + 272 := by
    unfold sr2lakrfleWb; rw [hE]; ring
  rw [hWb]
  generalize (X + 1) ^ 2 * E = Z at hZ1 hZ2 hZ3 hZ4
  generalize X * X = XX at hZ1 hP hT hFF hOF hND
  generalize E * X = EX at hZ2 hOF hND
  intro x hx
  simp only [sr2lakrflHdrOf, List.mem_cons, List.not_mem_nil, or_false] at hx
  have h0 := ht 0; have h1 := ht 1; have h2 := ht 2; have h3 := ht 3; have h4 := ht 4
  have h5 := ht 5; have h6 := ht 6; have h7 := ht 7; have h8 := ht 8; have h9 := ht 9
  have h10 := ht 10; have h11 := ht 11; have h12 := ht 12; have h13 := ht 13; have h14 := ht 14
  have h15 := ht 15; have h17 := ht 17; have h18 := ht 18
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    omega

end Hdr

/-! ## 3. Time -/

theorem sr2lakrfle_T_le (nb : ℕ) (lay : Sr2lakLay) :
    sr2lakrflT nb lay.nB lay ≤ (3000 + 200 * nb) * sr2lakqSz lay := by
  unfold sr2lakrflT sr2lkrflXT sr2lkrflGT sr2lkrflST sr2lkrflMT sr2lakqSz
  set Sz := lay.nB + lay.dX + lay.dZ + lay.mF + lay.mO + lay.RHO + lay.AP + lay.SP + lay.RL +
    lay.TP + lay.RT + 2 with hSz
  have h1 : lay.nB ≤ Sz := by omega
  have h2 : lay.AP + lay.SP + lay.RL + lay.TP + lay.RT ≤ Sz := by omega
  have h3 : 1 ≤ Sz := by omega
  have h4 := Nat.mul_le_mul_left nb h1
  have h5 := Nat.mul_le_mul_left nb h3
  nlinarith

/-! ## 4. The need -/

/-- `nB ≤ c₁ (log₂ N + 1) + nb`, `c₁ = ⌈1 + η/δ⌉`. -/
noncomputable def sr2lakrfleNBm (L : Sr2LaySpec) (η : ℚ) (N : ℕ) : ℕ :=
  ⌈1 + η / sr2lnksDel L⌉₊ * (Nat.log2 N + 1) + L.nb

theorem sr2lakrfle_nB_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) (hbw : 1 ≤ sr2lakBw L n) {η : ℚ} (hη : 0 ≤ η) {N : ℕ}
    {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) :
    (sr2lakLay L n η N es).nB ≤ sr2lakrfleNBm L η N := by
  have h := sr2lakzt_nB_le hk hL n hbw hη hdom
  have hq : ((Nat.log2 N : ℚ) + 1) * (1 + η / sr2lnksDel L) ≤
      ((⌈1 + η / sr2lnksDel L⌉₊ * (Nat.log2 N + 1) : ℕ) : ℚ) := by
    push_cast
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  have hr : sr2lnksLr L η N ≤ ((⌈1 + η / sr2lnksDel L⌉₊ * (Nat.log2 N + 1) : ℕ) : ℝ) := by
    unfold sr2lnksLr
    exact_mod_cast hq
  have : ((sr2lakLay L n η N es).nB : ℝ) ≤ ((sr2lakrfleNBm L η N : ℕ) : ℝ) := by
    unfold sr2lakrfleNBm; push_cast at hr ⊢; linarith
  exact_mod_cast this

/-- The type-table constant `Ct` (the sum of the table). -/
noncomputable def sr2lakrfleCt (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  (sr2lakrflTC L.nb (sr2lakTys L n) (sr2lakDXk L n) (sr2lakDZk L n)).sum

/-- **The need** (reads `N` only). -/
noncomputable def sr2lakrfleNeed (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (ps : List ℕ) : Need :=
  ⟨2 * sr2lakrfleWb (sr2lakrfleNBm L η (ps.getD 0 0) * sr2lakrfleCt L n)
      (sr2lakrfleNBm L η (ps.getD 0 0)) (sr2lakrfleCt L n) + 21,
    21 * L.nb + 24 * sr2lakrfleNBm L η (ps.getD 0 0) + 41, 3⟩

theorem sr2lakrfle_need_poly (L : Sr2LaySpec) (n : ℕ) (η : ℚ) :
    PolyNeedN (sr2lakrfleNeed L n η) := by
  set c1 := ⌈1 + η / sr2lnksDel L⌉₊
  set Ct := sr2lakrfleCt L n
  have hNB : Sr2lakrvPB fun N => sr2lakrfleNBm L η N :=
    sr2lakrv_pb_mono (sr2lakrv_pb_add (sr2lakrv_pb_mul (sr2lakrv_pb_const c1) sr2lakrv_pb_log)
      (sr2lakrv_pb_const L.nb)) fun N => le_rfl
  have hX : Sr2lakrvPB fun N => sr2lakrfleNBm L η N * Ct :=
    sr2lakrv_pb_mul hNB (sr2lakrv_pb_const Ct)
  have hE : Sr2lakrvPB fun N => 2 ^ (7 * (sr2lakrfleNBm L η N * Ct)) :=
    sr2lakrv_pb_mono (sr2lakrv_pb_mul (sr2lakrv_pb_exp (7 * Ct * c1))
      (sr2lakrv_pb_const (2 ^ (7 * Ct * L.nb)))) fun N => le_of_eq (by
        unfold sr2lakrfleNBm; rw [← pow_add]; congr 1; ring)
  have hW : Sr2lakrvPB fun N => sr2lakrfleWb (sr2lakrfleNBm L η N * Ct) (sr2lakrfleNBm L η N) Ct :=
    sr2lakrv_pb_mono (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_mul
      (sr2lakrv_pb_mul (sr2lakrv_pb_const 16) (sr2lakrv_pb_pow (sr2lakrv_pb_add hX
        (sr2lakrv_pb_const 1)) 2)) hE) hNB) (sr2lakrv_pb_const Ct)) (sr2lakrv_pb_const 272))
      fun N => le_rfl
  refine sr2lakrv_polyNeedN (f := fun N => sr2lakrfleNeed L n η [N]) (fun ps => rfl) ?_ ?_ ?_
  · exact sr2lakrv_pb_mono (sr2lakrv_pb_add (sr2lakrv_pb_mul (sr2lakrv_pb_const 2) hW)
      (sr2lakrv_pb_const 21)) fun N => le_rfl
  · exact sr2lakrv_pb_mono (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_const (21 * L.nb))
      (sr2lakrv_pb_mul (sr2lakrv_pb_const 24) hNB)) (sr2lakrv_pb_const 41)) fun N => le_rfl
  · exact sr2lakrv_pb_const 3

/-! ## 5. The contract -/

/-- The code: the writer at `base`, then its eight helpers. -/
noncomputable def sr2lakrfleCode (L : Sr2LaySpec) (n base : ℕ) : List Stmt :=
  [sr2lakrflBody L.nb (base + 1) (base + 2) (base + 3) (base + 4) (base + 5) (base + 6),
    sr2lkrcBody (sr2lakrflTC L.nb (sr2lakTys L n) (sr2lakDXk L n) (sr2lakDZk L n)),
    sr2lkrflXBody, sr2lkrflGBody, sr2lkrflSBody, sr2lkrflMBody,
    sr2lakrflHBody (base + 7) (base + 8), paPow2Body, a1sKPow17Body]

theorem sr2lakrfle_ct (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    ∀ x < L.nb, ∀ q < 21,
      (sr2lakrflRowOf (sr2lakLay L n η N es) (sr2lakDXk L n) (sr2lakDZk L n) x).getD q 0 ≤
        sr2lakrfleCt L n := by
  intro x hx q hq
  have hl : 21 * x + q < (sr2lakrflTC L.nb (sr2lakTys L n) (sr2lakDXk L n)
      (sr2lakDZk L n)).length := by rw [sr2lakrflTC_length]; omega
  have := sr2lakrflTC_get (sr2lakTys L n) (sr2lakDXk L n) (sr2lakDZk L n) hx hq hl
  change (sr2lakrflRow (sr2lakTys L n x) x (sr2lakDXk L n x) (sr2lakDZk L n x)).getD q 0 ≤ _
  rw [← this]
  exact List.le_sum_of_mem (List.getElem_mem hl)

/-- **(L) The layout-record writer contract.** -/
theorem sr2lake0_layw_done : stub_pi% @sr2lake0_layw.stmt := by
  intro S L hk hL hset m har hlam hbd
  obtain ⟨n0, h0⟩ := sr2lakzw_bw24 hk hL
  refine ⟨n0, fun n hn hbig => ⟨?_⟩⟩
  have hbw : 1 ≤ sr2lakBw L n := by
    rcases Nat.eq_zero_or_pos (sr2lakBw L n) with h | h
    · have := h0 n hn; rw [h] at this; norm_num at this
    · exact h
  refine
    { code := fun _ base => sr2lakrfleCode L n base
      T := fun η N es => sr2lakrflT L.nb (sr2lakLay L n η N es).nB (sr2lakLay L n η N es)
      need := sr2lakrfleNeed L n
      hneed := fun η _ => sr2lakrfle_need_poly L n η
      C := 3000 + 200 * L.nb
      K := 1
      hT := fun η N es _ _ => ?_
      meets := ?_ }
  · refine (sr2lakrfle_T_le L.nb _).trans ?_
    rw [pow_one, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  intro η P base hcode lim dp N es μ PARB LAY SC hη hdom hseg hPL hLS hok
  have hc : ∀ j < 9, P[base + j]? = (sr2lakrfleCode L n base)[j]? := fun j hj =>
    hcode j (by simp [sr2lakrfleCode]; omega)
  have hp0 : P[base]? = some (sr2lakrflBody L.nb (base + 1) (base + 2) (base + 3) (base + 4)
      (base + 5) (base + 6)) := by simpa [sr2lakrfleCode] using hc 0 (by norm_num)
  have hC1 : P[base + 1]? = some (sr2lkrcBody (sr2lakrflTC L.nb (sr2lakTys L n) (sr2lakDXk L n)
      (sr2lakDZk L n))) := by simpa [sr2lakrfleCode] using hc 1 (by norm_num)
  have hsh := sr2lakrfl_shape L n η N es
  have hnB := sr2lakrfle_nB_le hk hL n hbw hη.le hdom
  have hCt := sr2lakrfle_ct L n η N es
  have hWb := sr2lakrfle_hdr_le hsh hCt
  have hmono : sr2lakrfleWb ((sr2lakLay L n η N es).nB * sr2lakrfleCt L n) (sr2lakLay L n η N es).nB (sr2lakrfleCt L n) ≤
      sr2lakrfleWb (sr2lakrfleNBm L η N * sr2lakrfleCt L n) (sr2lakrfleNBm L η N)
        (sr2lakrfleCt L n) := sr2lakrfle_Wb_mono (Nat.mul_le_mul_right _ hnB) hnB
  have hlen := sr2lakrfl_lay_len (sr2lakLay L n η N es)
  have hok' := hok
  obtain ⟨hw, hcl, hsw, hdp⟩ := hok'
  simp only [sr2lakrfleNeed, List.getD_cons_zero] at hw hcl hdp
  refine sr2lakrfl_meets (NS := PARB + 4) (B := (sr2lakLay L n η N es).nB) hp0 hsh
    hC1
    (by simpa [sr2lakrfleCode] using hc 2 (by norm_num))
    (by simpa [sr2lakrfleCode] using hc 3 (by norm_num))
    (by simpa [sr2lakrfleCode] using hc 4 (by norm_num))
    (by simpa [sr2lakrfleCode] using hc 5 (by norm_num))
    (by simpa [sr2lakrfleCode] using hc 6 (by norm_num))
    (by simpa [sr2lakrfleCode] using hc 7 (by norm_num))
    (by simpa [sr2lakrfleCode] using hc 8 (by norm_num))
    (fun j hj => sr2lakrfle_ns hk hL n hη.le hseg hj)
    (fun j hj => by
      rw [hsh.nB]
      exact single_le_sum (f := sr2lakrflNs L n η N es) (fun _ _ => Nat.zero_le _)
        (mem_range.2 hj))
    (fun x hx => (hWb x hx).trans hmono)
    (fun x hx => by
      have h1 := List.le_sum_of_mem hx
      have e : (sr2lakrflTC L.nb (sr2lakLay L n η N es).tys (sr2lakDXk L n) (sr2lakDZk L n)).sum =
        sr2lakrfleCt L n := rfl
      rw [e] at h1
      unfold sr2lakrfleWb; omega)
    hw (by unfold sr2lakrmNp sr2lakrmM at hPL; omega) (by rw [hlen] at hLS; omega)
    (by omega) hsw (by omega)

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
# `sr2lake2_fr` (D): the frame contract from the fit (`ModSr2LayAffineKindRamFrDoneG2`)

Prefix `sr2lakrfdG`. `Sr2lakrfdFit`: the arithmetic bundle of the wFrame package (all numeric
hypotheses of the wrapper, the layout writer and the top body, at a restricted space `Sp`).
`sr2lakrfdG_wframe`: code + fit + the point-data core + the layout-writer package give
`Sr2lakrfWFrame`.
-/


namespace APSPResearch.Modular.SharedRows

open Light

/-- A run in a smaller space is a run in the full space. -/
theorem sr2lakrfdG_restrict {lim : Limits} {P : Program} {p d S T : ℕ} {vals : List ℤ}
    {μ : ℕ → ℤ} {R : ℤ → (ℕ → ℤ) → Prop} (hS : S ≤ lim.space)
    (h : Meets { lim with space := S } P p d vals μ T R) : Meets lim P p d vals μ T R := by
  obtain ⟨body, hb, σ', c, he, hc, hR, -⟩ := APSPResearch.Frontier.Meets.space_frame hS h
  exact ⟨body, hb, σ', c, he, hc, hR⟩

theorem sr2lakrfdG_seg_left {μ : ℕ → ℤ} {a : ℕ} {l₁ l₂ : List ℤ} (h : Seg μ a (l₁ ++ l₂)) :
    Seg μ a l₁ := fun i hi => by
  have := h i (by rw [List.length_append]; omega)
  rwa [List.getElem_append_left hi] at this

/-- The entries of the wrapper's argument list. -/
theorem sr2lakrfdG_args {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (N nP POOL SLOTS FR OUT PARB m : ℕ) (es : List ℕ)
    (hm : es.length = m) :
  (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) ++ [(PARB : ℤ)]).getD 1 0 = numR ∧
  (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) ++ [(PARB : ℤ)]).getD 3 0 = numJ ∧
  (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) ++ [(PARB : ℤ)]).getD 11 0 = nP ∧
  (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) ++ [(PARB : ℤ)]).getD 12 0 = POOL ∧
  (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) ++ [(PARB : ℤ)]).getD 14 0 = FR ∧
  (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) ++ [(PARB : ℤ)]).getD 15 0 = OUT ∧
  (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) ++ [(PARB : ℤ)]).getD (16+m) 0 = PARB ∧
  (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) ++ [(PARB : ℤ)]).length = 17 + m := by
  have hl : ((sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)]) ++
        es.map (fun e : ℕ => (e : ℤ))).length = 16 + m := by
    simp [sr2lcArgs, sr2stCsrArgs, hm]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 6 (simp [sr2lcArgs, sr2stCsrArgs, List.getD_eq_getElem?_getD])
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hl])]
    rw [hl]; simp
  · rw [List.length_append, hl]; simp; omega

/-- The `lay` of the recipe at `(η, N, es)`. -/
noncomputable abbrev sr2lakrfdG_lay (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :=
  sr2lakLay L n η N es

/-- The time of the top body at the recipe. -/
noncomputable abbrev sr2lakrfdG_TT (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)
    (X : Sr2lakptExt) (Kn Kk Rr Xb Y K : ℕ) {numR numJ nP : ℕ}
    (φ : Sr2lakDig (sr2lakLay L n η N es)) (π : Fin numJ → Fin nP) : ℕ :=
  sr2lakrfdT X Kn Kk Rr (sr2lakLay L n η N es)
    (sr2lakrfyRsA (sr2lakLay L n η N es) (sr2lakrfdSM L n))
    (sr2lakrfyAbA (sr2lakLay L n η N es) (sr2lakrfdSM L n))
    (sr2lakrfhTD (sr2lakLay L n η N es) (sr2lakM L) (sr2lakrfdSM L n)).length
    numR nP numJ (sr2lagGrp φ).length Xb
    (sr2lakrftF (sr2lakM L) φ numR π).Φ.length Y K
    (sr2lakrfdIeT (sr2lagGrp φ).length (L.nb * sr2lakH L n) (L.nb * (sr2lakB L n + 1)))

/-- **The fit**: for every instance of the contract, a restricted space `Sp` and the numbers
for which all numeric hypotheses of the wrapper, the layout writer and the top body hold. -/
def Sr2lakrfdFit (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (QL : Sr2lake0LayW S L n)
    (X : Sr2lakptExt) (needC : List ℕ → Need) (Tfr : ℕ → List ℕ → ℕ) (c d : ℕ) : Prop :=
  ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS FR OUT : ℕ) (φ : Sr2lakDig (sr2lakLay L n η N es)),
    Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUT →
    FR + sr2lagND (sr2lakLay L n η N es) ≤ OUT →
    (needC (sr2lkrwPs N numR numI numJ w)).Ok lim
      (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L) dp →
    ∃ Sp DG DY Dp Kn Kk Rr Xb V Y K DI RI QI : ℕ, Sp ≤ lim.space ∧
      Sr2lakrfdNum (numR := numR) { lim with space := Sp } (dp + 1) X (sr2lakLay L n η N es) (sr2lakM L)
        (sr2lakrfdSM L n) φ π (sr2lakMenu L n) POOL FR
        (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L)
        (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L + 37 +
          18 * (sr2lakLay L n η N es).nB)
        DG DY Dp Kn Kk Rr Xb V Y K OUT (sr2lakB L n) (L.nb * (sr2lakB L n + 1))
        (L.nb * sr2lakH L n) DI RI QI ∧
      (QL.need η [N]).Ok { lim with space := Sp }
        (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L + 37 +
          18 * (sr2lakLay L n η N es).nB) (dp + 1) ∧
      1 ≤ sr2lakK L n ∧ sr2lakK L n + 1 + Sp ≤ lim.word ∧
      Sp + (sr2lakLay L n η N es).nB ≤ lim.word ∧
      OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + 4 + L.nb ≤ Sp ∧
      dp + 2 < lim.depth ∧
      sr2lkrfwEnd OUT numR numJ nP (sr2lakrftF (sr2lakM L) φ numR π).Φ.length ≤
        OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) ∧
      sr2lakrfdWT L.nb (sr2lakLay L n η N es).nB (sr2lakK L n) (QL.T η N es)
        (sr2lakrfdG_TT (numR := numR) L n η N es X Kn Kk Rr Xb Y K φ π) ≤
        Tfr N es

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **The `wFrame` contract** from the code, the layout writer, the point-data core and the fit. -/
theorem sr2lakrfdG_wframe {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) {n : ℕ} (hBig : Sr2lakBig L n) {η : ℚ}
    (hη : 0 < η) {m : ℕ} (har : Sr2Arity S m) (QL : Sr2lake0LayW S L n) {X : Sr2lakptExt}
    (hX : Sr2lakptCoreSpec X) {P : Program} {base c d : ℕ} {needC : List ℕ → Need}
    {Tfr : ℕ → List ℕ → ℕ}
    (hcode : ∀ j < (sr2lakrfdCode m L.nb (sr2lake0Np L) (sr2lakK L n) (sr2lakrfdSM L n) (sr2lakM L)
        (sr2lakB L n) (L.nb * (sr2lakB L n + 1)) (L.nb * sr2lakH L n)
        (sr2lakptSk L.nb (sr2lakTys L n)) X (QL.code η) base).length,
      P[base + j]? = (sr2lakrfdCode m L.nb (sr2lake0Np L) (sr2lakK L n) (sr2lakrfdSM L n)
        (sr2lakM L) (sr2lakB L n) (L.nb * (sr2lakB L n + 1)) (L.nb * sr2lakH L n)
        (sr2lakptSk L.nb (sr2lakTys L n)) X (QL.code η) base)[j]?)
    (hFit : Sr2lakrfdFit S L n η QL X needC Tfr c d) :
    Sr2lakrfWFrame S L n η P base (sr2lake0Np L) c d (sr2lake0Par L n η) needC Tfr := by
  intro R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUT φ hpre hpe hdig hFR hseg
    hok
  have hm : es.length = m := by simpa using har _ hpre.dom
  obtain ⟨φ', hdd, hframe⟩ := sr2lakrf_frame (sr2laktrRc S L n) η N es inst π (Sr2lcRd.ofCsr csr)
    (sr2lakMenu L n) φ
  change Sr2lakDig (sr2lakLay L n η N es) at φ'
  have hND : FR + sr2lagND (sr2lakLay L n η N es) ≤ OUT := by
    have h1 := congrArg List.length hdd
    simp only [sr2lcDigits, List.length_ofFn] at h1
    have h2 : sr2lagND ((sr2laktrRc S L n).lay η N es) = sr2lagND (sr2lakLay L n η N es) := rfl
    omega
  obtain ⟨Sp, DG, DY, Dp, Kn, Kk, Rr, Xb, V, Y, K, DI, RI, QI, hSp, hNum, hQL, hK1, hKw, hsw,
    hPBs, hdep, hEnd, hT⟩ := hFit lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUT φ'
    hpre hND hok
  obtain ⟨hW0, hTop0, hAt, hLc, hPts⟩ := sr2lakrfd_glue_get hcode
  obtain ⟨-, hA, hGb, hGP, hcp, hYb, hYP, hB, hPb, hPP, hWr, hC, hIe, hFx, hEi⟩ :=
    sr2lakrfd_top_progs (R := R) hAt
  have hp0 := sr2lakrfd_app (R := R) hW0
  have hp1 := sr2lakrfd_app (R := R) hTop0
  have hdiv : (P ++ R)[base + 20]? = some srDivNatBody :=
    sr2lakrfd_at (sr2lakrfd_at_app (R := R) hAt) (k := 18) (by norm_num)
  have hLc' : ∀ j < (QL.code η (base + 54)).length, (P ++ R)[base + 54 + j]? =
      (QL.code η (base + 54))[j]? := fun j hj => by
    have := hLc j hj
    have hl : base + 54 + j < P.length := by
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at this
      rw [List.getElem?_eq_getElem hj] at this
      simp at this
    rw [List.getElem?_append_left hl]; exact this
  have hshape := sr2lakrfl_shape L n η N es
  have hsegP : Seg μ (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w))
      (sr2lakrvPar L n η N es) := sr2lakrfdG_seg_left hseg
  obtain ⟨ha1, ha3, ha11, ha12, ha14, ha15, haP, haL⟩ := sr2lakrfdG_args csr N nP POOL SLOTS FR OUT
    (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) m es hm
  have hPOOL : ∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ) := hpre.pool.1
  have hdig' : Sr2lcDigitsAt μ FR (sr2lcDigits φ') := hdd ▸ hdig
  have hlok := sr2lakrc_layOK hk hL n hBig η N es
  have hSMl := sr2lakrfd_hSM L n η N es
  have hStd : Std { lim with space := Sp } := by
    have h1 : ((Sp + sr2lakptCWord X numR nP numJ (sr2lakLay L n η N es) : ℕ) : ℤ) ≤ lim.word :=
      hNum.hword
    have h2 : 1000 ≤ sr2lakptCWord X numR nP numJ (sr2lakLay L n η N es) := by
      unfold sr2lakptCWord; omega
    refine ⟨?_, ?_⟩
    · show (Sp : ℤ) ≤ lim.word
      have : Sp ≤ Sp + sr2lakptCWord X numR nP numJ (sr2lakLay L n η N es) := Nat.le_add_right _ _
      show (Sp : ℤ) ≤ _; push_cast at h1; omega
    · show (100 : ℤ) ≤ lim.word
      push_cast at h1; omega
  have hTop : ∀ μ1 : ℕ → ℤ, Seg μ1 (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) +
        sr2lake0Np L) (sr2lakqLay (sr2lakLay L n η N es)) →
      (∀ a < OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L, μ1 a = μ a) →
      Meets { lim with space := Sp } (P ++ R) (base + 1) (dp + 1)
        [(numR : ℤ), (nP : ℤ), (numJ : ℤ), (POOL : ℤ), (FR : ℤ),
          ((OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L : ℕ) : ℤ),
          ((sr2lakLay L n η N es).t : ℤ), (OUT : ℤ),
          ((OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L + 37 +
            18 * (sr2lakLay L n η N es).nB : ℕ) : ℤ)] μ1
        (sr2lakrfdG_TT (numR := numR) L n η N es X Kn Kk Rr Xb Y K φ' π)
        (fun res μ' => sr2lakrftBPost (sr2lakM L) φ' numR π (sr2lakMenu L n) OUT μ1 μ' res) := by
    intro μ1 hs hk1
    have hdig1 : Sr2lcDigitsAt μ1 FR (sr2lcDigits φ') := fun s hs' => by
      have hlt : s < sr2lagND (sr2lakLay L n η N es) := by
        simpa [sr2lcDigits] using hs'
      rw [hk1 (FR + s) (by omega)]; exact hdig' s hs'
    have hpool1 : ∀ j : Fin numJ, μ1 (POOL + j.val) = ((π j).val : ℤ) := fun j => by
      rw [hk1 (POOL + j.val) (by have := hpre.pool_below; have := j.isLt; omega)]; exact hPOOL j
    exact sr2lakrfdTop_meets (lim := { lim with space := Sp }) (P0 := P) (R := R) (p := base + 1)
      (d := dp + 1) (x := sr2lakrfdIx base (sr2lakrfdB' (QL.code η) base)) (iIe := base + 53)
      (iFx := base + 51) (iEi := base + 52) (X := X) (T := sr2lakptSk L.nb (sr2lakTys L n))
      hlok φ' ⟨rfl, rfl⟩ hSMl hp1 hIe hFx hEi hA hB hGb hGP hPts hX hcp hYb hYP π hStd
      hNum.hd hdig1 hs hpool1 hNum.hLS hNum.hFS hNum.hPS hNum.hnB hNum.hty hNum.hJT hNum.hKn
      hNum.hKk hNum.hrad hNum.hDG hNum.hDG1 hNum.hDG3 hNum.hspG hNum.hnnB hNum.hW1 hNum.hW2
      hNum.hD0 hNum.hD1 hNum.hD2 hNum.hnP hNum.hnJ hNum.htG hNum.hV hNum.hW hNum.hXb hNum.hDK
      hNum.hspY hNum.hcells hNum.hword hPb hPP hWr hC hNum.hDg hNum.hDh hNum.hDp hNum.hD6
      hNum.hPW hNum.hsp hNum.ht hNum.h9 hNum.hDi hNum.hspi hNum.hmi hNum.hSM1 hNum.hix hNum.hgrc
      hNum.hGG hNum.hQ hNum.hNQ hNum.hQW hNum.hmenu hNum.hOUT
  have hlay_len := sr2lakrfl_lay_len (sr2lakLay L n η N es)
  have hLW : Meets { lim with space := Sp } (P ++ R) (base + 54) (dp + 1)
      [((OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + 4 : ℕ) : ℤ),
        ((OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L : ℕ) : ℤ),
        ((OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L + 37 +
            18 * (sr2lakLay L n η N es).nB : ℕ) : ℤ)] μ (QL.T η N es)
      (fun _ μ' => Seg μ' (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L)
          (sr2lakqLay (sr2lakLay L n η N es)) ∧
        ∀ a < OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L, μ' a = μ a) :=
    QL.meets η (P ++ R) (base + 54) hLc' { lim with space := Sp } (dp + 1) N es μ
      (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w))
      (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L)
      (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L + 37 +
        18 * (sr2lakLay L n η N es).nB) hη hpre.dom hsegP
      (by unfold sr2lake0Np; omega) (by rw [hlay_len]; omega) hQL
  have hSCs : OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L + 37 +
      18 * (sr2lakLay L n η N es).nB ≤ Sp := by
    have h3 : sr2lakrftO (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L + 37 +
      18 * (sr2lakLay L n η N es).nB) (sr2lakLay L n η N es) + DG ≤ Sp := hNum.hspG
    unfold sr2lakrftO sr2lakrftGEnd at h3
    omega
  have HW := sr2lakrfdW_meets (lim := { lim with space := Sp }) (P := P ++ R) (p := base)
    (d := dp) (m := m) (nb := L.nb) (np := sr2lake0Np L) (K := sr2lakK L n) (iL := base + 54)
    (iDiv := base + 20) (iTop := base + 1)
    (PT := fun μ1 res μ' => sr2lakrftBPost (sr2lakM L) φ' numR π (sr2lakMenu L n) OUT μ1 μ' res)
    (ns := sr2lakrflNs L n η N es) (lay := sr2lakLay L n η N es) (t := (sr2lakLay L n η N es).t) hp0 hdiv haL ha1 ha3 ha11 ha12
    ha14 ha15 haP (fun j hj => sr2lakrfle_ns hk hL n hη.le hsegP hj) hshape.nB.symm hK1
    (by push_cast; omega) rfl rfl rfl rfl hSCs (by exact_mod_cast hsw)
    (by omega) (by show dp + 1 < lim.depth; omega) hLW hTop
  have HW' := HW.mono hT (fun res μ' h => h)
  have HF := sr2lakrfdG_restrict hSp HW'
  refine HF.mono le_rfl (fun res μ' hr => ?_)
  obtain ⟨μ1, hs1, hk1, hb1, hb2, hb3, hb4⟩ := hr
  refine ⟨_, hb1, ?_, hEnd, hframe μ' OUT _ hb2, fun a ha => (hb4 a ha).trans (hk1 a (by omega))⟩
  unfold sr2lkrfwEnd; omega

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
# W16(a) affine kind RAM, wEdges: cost audit lemmas A (`ModSr2LayAffineKindRamEdCostA`)

Prefix `sr2lakec`. Audit of the cost facts F1/F2 of the assembly (`sr2lake7_T_le`):
* `sr2lakec_log_le`: `⌊log₂ N⌋ + 1 ≤ 2 (ln N + 1)`;
* **F2** `sr2lakec_widths`: `dX + dZ + FT + OT ≤ B (log₂ N + 1)` for all large `N` (`B` depends on `η`);
* `sr2lakec_log2_pow`: `x ≤ sr2lcPow C K N r`, `r ≤ r0` gives `log₂ x ≤ B (log₂ N + 1)` (for `Λ`).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lakec_log_le {N : ℕ} (hN : 1 ≤ N) :
    ((Nat.log2 N : ℕ) : ℝ) + 1 ≤ 2 * (Real.log (N : ℝ) + 1) := by
  have hN0 : N ≠ 0 := by omega
  have h2 : (2 : ℝ) ^ (Nat.log2 N) ≤ N := by exact_mod_cast Nat.log2_self_le hN0
  have h3 : Real.log ((2 : ℝ) ^ (Nat.log2 N)) ≤ Real.log N :=
    Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl : (0 : ℝ) ≤ Nat.log2 N := Nat.cast_nonneg _
  nlinarith

section W

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- **F2: polylog widths.** `dX + dZ + FT + OT ≤ B (log₂ N + 1)` for `N ≥ N0 η`. -/
theorem sr2lakec_widths (hbw : 1 ≤ sr2lakBw L n) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2lakEmax L) :
    ∃ N0 B : ℕ, 1 ≤ N0 ∧ ∀ (N : ℕ) (es : List ℕ), N0 ≤ N → S.dom (es.map (srExchRate N)) →
      (sr2lakLay L n η N es).dX + (sr2lakLay L n η N es).dZ + (sr2lakLay L n η N es).FT +
        (sr2lakLay L n η N es).OT ≤ B * (Nat.log2 N + 1) := by
  obtain ⟨N0, K0, hN0, h⟩ := sr2lakrt_rates hk hL n (by omega) hη hηm
  refine ⟨N0, 2 * sr2lakzwWc L n * (L.nb + 2) + K0, hN0, fun N es hN hdom => ?_⟩
  have hnB := sr2lakzw_nB_log hk hL n η N es hbw hη hηm hdom
  have hge := sr2lakzw_Wc_ge L n
  have hdX : (sr2lakLay L n η N es).dX ≤ sr2lakzwWc L n * (sr2lakLay L n η N es).nB :=
    sr2lakzw_blk_le L n η N es (sr2lakDXk L n) fun j => by have := hge j; omega
  have hdZ : (sr2lakLay L n η N es).dZ ≤ sr2lakzwWc L n * (sr2lakLay L n η N es).nB :=
    sr2lakzw_blk_le L n η N es (sr2lakDZk L n) fun j => by have := hge j; omega
  have hFO := (h N es hN hdom).1
  have h1 : sr2lakzwWc L n * (sr2lakLay L n η N es).nB ≤
      sr2lakzwWc L n * ((L.nb + 2) * (Nat.log2 N + 1)) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have hFT : (sr2lakLay L n η N es).FT + (sr2lakLay L n η N es).OT ≤ K0 * (Nat.log2 N + 1) := hFO
  nlinarith

end W

/-- `x ≤ ⌈C⌉ N^e ⇒ log₂ x ≤ log₂ ⌈C⌉ + 1 + e (log₂ N + 1)`; the real-power step. -/
theorem sr2lakec_log2_nat (a e N x : ℕ) (hx : x ≤ a * N ^ e) :
    Nat.log2 x ≤ Nat.log2 a + 1 + e * (Nat.log2 N + 1) := by
  by_cases h0 : x = 0
  · simp [h0]
  have hN : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
  have ha : a < 2 ^ (Nat.log2 a + 1) := Nat.lt_log2_self
  have hlt : x < 2 ^ (Nat.log2 a + 1 + e * (Nat.log2 N + 1) + 1) := by
    calc x ≤ a * N ^ e := hx
      _ ≤ 2 ^ (Nat.log2 a + 1) * (2 ^ (Nat.log2 N + 1)) ^ e :=
          Nat.mul_le_mul ha.le (Nat.pow_le_pow_left hN.le _)
      _ = 2 ^ (Nat.log2 a + 1 + e * (Nat.log2 N + 1)) := by
          rw [← pow_mul, ← pow_add, mul_comm (Nat.log2 N + 1) e]
      _ < _ := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have := (Nat.log2_lt h0).2 hlt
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
# W16(a) affine kind RAM, wEdges: cost audit lemmas B (`ModSr2LayAffineKindRamEdCostB`)

Prefix `sr2lakec`. **F1(b)**: `NTb · 2^{FT+OT} ≤ sr2lcPow C 0 N (F − d + kη η)` at the recipe layout,
from `sr2lakrk_key_exp`/`sr2lakrk_pow` (key product at exponent `k + η/δ`, NOT the `kη η`
version `sr2lakrk_key`, so that `kη η` is used only once), `sr2lakrk_ST`, `sr2lakrk_CR`, and the
state inequalities `d + k ≤ w − σ`, `w ≤ 1/3 − σ`, `A, B ≥ 3/4 + σ`, `y + t ≤ 1`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lakec_pow_mul0 {C1 C2 : ℝ} {N : ℕ} (hN : 1 ≤ N) (r1 r2 : ℚ) :
    sr2lcPow C1 0 N r1 * sr2lcPow C2 0 N r2 = sr2lcPow (C1 * C2) 0 N (r1 + r2) := by
  unfold sr2lcPow
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  push_cast
  rw [Real.rpow_add hN0]
  ring

section K

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- **The key product at exponent `k + η/δ`** (the finer form of `sr2lakrk_key`). -/
theorem sr2lakec_key (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    ((((sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT *
        17 ^ (sr2lakLay L n η N es).dX * 17 ^ (sr2lakLay L n η N es).dZ : ℕ)) : ℝ) ≤
      sr2lcPow (4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ))) 0 N
        (L.k (es.map (srExchRate N)) + η / sr2lnksDel L) := by
  have hg : ∀ j, 0 ≤ sr2stBlockK (L.blk j) ∧ sr2stBlockK (L.blk j) ≤ 1 := fun j => by
    obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
    have := sr2lakrk_rates01 hk hL j hr
    unfold sr2stBlockK; rw [hr]; exact ⟨this.2.2.2.1, this.2.2.2.2⟩
  exact (sr2lakrk_key_exp hk hL n hbig η N es).trans
    (sr2lakrk_pow hk hL n hη hηm hN hdom _ (fun j => (hg j).1) (fun j => (hg j).2) 0)

include hk hL in
/-- `mix y_0 ≤ 1`, `mix t_0 ≥ 0`, `mix y_0 + mix t_0 ≤ 1`. -/
theorem sr2lakec_yt (xs : List ℚ) (hdom : S.dom xs) :
    L.mix xs (fun j => (L.pop j 0).y) + L.mix xs (fun j => (L.pop j 0).t) ≤ 1 ∧
      0 ≤ L.mix xs (fun j => (L.pop j 0).t) ∧ 0 ≤ L.mix xs (fun j => (L.pop j 0).y) := by
  have hlam := hL.lam_nonneg _ hdom
  have hsum := hL.lam_sum _ hdom
  have hb : ∀ j, 0 ≤ (L.pop j 0).y ∧ 0 ≤ (L.pop j 0).t ∧ (L.pop j 0).y + (L.pop j 0).t ≤ 1 :=
    fun j => by
      obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
      have := sr2lakrk_rates01 hk hL j hr
      obtain ⟨hy, ht⟩ := sr2lakrk_pop hk hL j hr (p := 0) (by norm_num)
      rw [hy, ht]; exact ⟨this.1, this.2.1, this.2.2.1⟩
  refine ⟨?_, sr2lakrt_mix_nonneg hlam _ fun j => (hb j).2.1,
    sr2lakrt_mix_nonneg hlam _ fun j => (hb j).1⟩
  unfold Sr2LaySpec.mix
  rw [← Finset.sum_add_distrib]
  calc ∑ j, (L.lam xs j * (L.pop j 0).y + L.lam xs j * (L.pop j 0).t)
      ≤ ∑ j, L.lam xs j * 1 := Finset.sum_le_sum fun j _ => by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hb j).2.2 (hlam j)
    _ = 1 := by simp only [mul_one]; exact hsum

end K

section Main

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

/-- The constant of `sr2lakec_ntbwt` (depends on `L, n` only). -/
noncomputable def sr2lakecC (L : Sr2LaySpec) (n : ℕ) : ℝ :=
  (4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, ((L.pop j 0).y + (L.pop j 0).t) : ℚ) : ℝ))) *
  (4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ))) *
  (1 + (2 : ℝ) ^ ((2 * ∑ j, |(L.blk j).s.R| : ℚ) : ℝ) *
      (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, ((L.blk j).s.R - (L.pop j 0).t) : ℚ) : ℝ)))

theorem sr2lakecC_nonneg (L : Sr2LaySpec) (n : ℕ) : 0 ≤ sr2lakecC L n := by
  unfold sr2lakecC; positivity

include hk hL in
/-- **F1(b): `NTb · 2^{FT+OT} ≤ sr2lcPow C 0 N (F − d + kη η)`.** (`NTb = labS²labT²17^dX 17^dZ`;
`numR ≤ N^{R+η}` is `Sr2lcPre.size.1`.) -/
theorem sr2lakec_ntbwt (hset : Sr2StepSetup S L) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) {numR : ℕ}
    (hR : numR ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η)) :
    ((sr2lagNTb (sr2lakLay L n η N es) * 2 ^ ((sr2lakLay L n η N es).FT +
        (sr2lakLay L n η N es).OT) : ℕ) : ℝ) ≤
      sr2lcPow (sr2lakecC L n) 0 N (sr2fsF (S.st (es.map (srExchRate N))) -
        S.d (es.map (srExchRate N)) + sr2lakKη L n * η) := by
  set lay := sr2lakLay L n η N es with hlay
  set xs := es.map (srExchRate N) with hxs
  have hST := sr2lakrk_ST hk hL n hbig hη hηm hN hdom (p := 0) (by norm_num) 0
  have hKey := sr2lakec_key hk hL n hbig hη hηm hN hdom
  have hCR := sr2lakrk_CR hk hL n hbig hη hηm hN hdom hR (p := 0) (by norm_num) 0
  have hW : 2 ^ (lay.FT + lay.OT) ≤ 2 ^ lay.UT * sr2lagNOvT lay numR * 2 ^ (lay.FT + lay.OT) := by
    have h1 : 1 ≤ 2 ^ lay.UT := Nat.one_le_two_pow
    have h2 : 1 ≤ sr2lagNOvT lay numR := by unfold sr2lagNOvT; exact Nat.le_add_left 1 _
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos h1 h2)
  have hW' : ((2 ^ (lay.FT + lay.OT) : ℕ) : ℝ) ≤ sr2lcPow (1 + (2 : ℝ) ^ ((2 * ∑ j, |(L.blk j).s.R| : ℚ) : ℝ) *
          (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, ((L.blk j).s.R - (L.pop j 0).t) : ℚ) : ℝ))) 0 N
        ((S.st xs).R - L.mix xs (fun j => (L.pop j 0).t) +
          (η + η / sr2lnksDel L * ∑ j, |(L.blk j).s.R|)) :=
    (Nat.cast_le.2 hW).trans hCR
  have hE : sr2lagNTb lay * 2 ^ (lay.FT + lay.OT) =
      (lay.labS * lay.labT) * (lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ) *
        2 ^ (lay.FT + lay.OT) := by unfold sr2lagNTb; ring
  have hp1 : 0 ≤ sr2lcPow (4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) *
      ((∑ j, ((L.pop j 0).y + (L.pop j 0).t) : ℚ) : ℝ))) 0 N
      (L.mix xs (fun j => (L.pop j 0).y) + L.mix xs (fun j => (L.pop j 0).t) + η / sr2lnksDel L) :=
    (Nat.cast_nonneg _).trans hST
  have hp2 : 0 ≤ sr2lcPow (4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ))) 0 N
        (L.k xs + η / sr2lnksDel L) := (Nat.cast_nonneg _).trans hKey
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmain : ((sr2lagNTb lay * 2 ^ (lay.FT + lay.OT) : ℕ) : ℝ) ≤
      sr2lcPow (sr2lakecC L n) 0 N
        ((L.mix xs (fun j => (L.pop j 0).y) + L.mix xs (fun j => (L.pop j 0).t) + η / sr2lnksDel L) +
         (L.k xs + η / sr2lnksDel L) + ((S.st xs).R - L.mix xs (fun j => (L.pop j 0).t) +
          (η + η / sr2lnksDel L * ∑ j, |(L.blk j).s.R|))) := by
    rw [hE]
    push_cast
    calc _ ≤ sr2lcPow _ 0 N _ * sr2lcPow _ 0 N _ * sr2lcPow _ 0 N _ := by
          refine mul_le_mul (mul_le_mul (by exact_mod_cast hST) (by exact_mod_cast hKey)
            (by positivity) hp1) (by exact_mod_cast hW') (by positivity) (mul_nonneg hp1 hp2)
      _ = _ := by
          rw [sr2lakec_pow_mul0 hN, sr2lakec_pow_mul0 hN]
          unfold sr2lakecC; congr 1; push_cast; ring
  refine hmain.trans (sr2lcPow_mono (sr2lakecC_nonneg L n) 0 hN ?_)
  -- the exponent
  obtain ⟨parent, t, -, hinv⟩ := hset xs hdom
  have hδ := sr2laksg_del_pos hk hL
  have hq0 : 0 ≤ η / sr2lnksDel L := by positivity
  have hKη := sr2lakrk_Kη hk hL n hη.le
  obtain ⟨hyt, hmt, -⟩ := sr2lakec_yt hk hL xs hdom
  have hdk := hinv.dk
  have hw := hinv.w_lt
  have hA := hinv.A_gt
  have hB := hinv.B_gt
  have hk' : L.k xs = L.mix xs (fun j => sr2stBlockK (L.blk j)) := rfl
  have hsA : 0 ≤ (∑ j, |(L.blk j).s.R|) * (η / sr2lnksDel L) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hq0
  unfold sr2fsF
  have e1 : (16 + ∑ j, |(L.blk j).s.R|) * (η / sr2lnksDel L) =
      16 * (η / sr2lnksDel L) + (∑ j, |(L.blk j).s.R|) * (η / sr2lnksDel L) := by ring
  have e2 : η / sr2lnksDel L * ∑ j, |(L.blk j).s.R| =
      (∑ j, |(L.blk j).s.R|) * (η / sr2lnksDel L) := by ring
  rw [e2]
  rw [e1] at hKη
  nlinarith [sr2LSlack_pos, hmt, hKη, hyt, hdk, hw, hA, hB, hq0, hη]

end Main

section Counts

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)

include hk hL in
theorem sr2lakec_emax_le : sr2lakEmax L ≤ sr2LSlack := by
  have hδ := sr2laksg_del_pos hk hL
  have hσ := sr2LSlack_pos
  have hRs := sr2lakeRs_nonneg L
  have hde : sr2lakeDel L = sr2lnksDel L := by unfold sr2lakeDel; rw [if_pos hδ]
  have hle := sr2lnksDel_le_slack L
  unfold sr2lakEmax
  rw [hde, div_le_iff₀ (by positivity)]
  have : sr2LSlack * 1 ≤ sr2LSlack * (8 * (1 + sr2lakeRs L)) := by
    apply mul_le_mul_of_nonneg_left (by linarith) hσ.le
  have h2 : sr2LSlack * sr2lnksDel L ≤ sr2LSlack * sr2LSlack := mul_le_mul_of_nonneg_left hle hσ.le
  have h3 : sr2LSlack ≤ 1 := by sr2_slack
  nlinarith

include hk hL in
/-- **F1(c): the counts.** From `Sr2lcPre.size` (`numR`, `numJ`) and `Sr2lcPre.pool` (`nP`):
`numR nP + numR numJ + nP + numR ≤ sr2lcPow 4 0 N (F − d)`. -/
theorem sr2lakec_counts (hset : Sr2StepSetup S L) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) {numR numJ nP : ℕ}
    (hR : numR ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η))
    (hJ : numJ ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
      (S.st (es.map (srExchRate N))).G + η))
    (hP : nP ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
      S.w (es.map (srExchRate N)) + η)) :
    ((numR * nP + numR * numJ + nP + numR : ℕ) : ℝ) ≤
      sr2lcPow 4 0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N))) := by
  set xs := es.map (srExchRate N) with hxs
  obtain ⟨parent, t, ht0, hinv⟩ := hset xs hdom
  have hη1 := sr2lakec_emax_le hk hL
  have hσ := sr2LSlack_pos
  have hσ1 : sr2LSlack ≤ 1 / 1000 := by sr2_slack
  have h1 := hinv.dk; have h2 := hinv.w_lt; have h3 := hinv.A_gt; have h4 := hinv.B_gt
  have h5 := hinv.RXG; have h6 := hinv.X_le; have h7 := hinv.G_lt; have h8 := hinv.G_nonneg
  have h9 := hinv.X_nonneg; have h10 := hinv.d_pos; have h11 := hinv.k_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set F := sr2fsF (S.st xs) - S.d xs with hF
  have hFe : F = (S.st xs).R + (S.st xs).A + (S.st xs).B - S.d xs := rfl
  have hr1 : (numR : ℝ) ≤ (N : ℝ) ^ (((S.st xs).R + η : ℚ) : ℝ) :=
    (Nat.cast_le.2 hR).trans (srExpSizeExact_le_rpow hN (by linarith))
  have hr2 : (numJ : ℝ) ≤ (N : ℝ) ^ (((S.st xs).B - (S.st xs).G + η : ℚ) : ℝ) :=
    (Nat.cast_le.2 hJ).trans (srExpSizeExact_le_rpow hN (by linarith))
  have hr3 : (nP : ℝ) ≤ (N : ℝ) ^ (((S.st xs).B - S.w xs + η : ℚ) : ℝ) :=
    (Nat.cast_le.2 hP).trans (srExpSizeExact_le_rpow hN (by linarith))
  have mono : ∀ r : ℚ, r ≤ F → (N : ℝ) ^ (r : ℝ) ≤ (N : ℝ) ^ (F : ℝ) := fun r hr =>
    Real.rpow_le_rpow_of_exponent_le hN1 (by exact_mod_cast hr)
  have hn0 : (0 : ℝ) ≤ numR := Nat.cast_nonneg _
  have hn1 : (0 : ℝ) ≤ nP := Nat.cast_nonneg _
  have hn2 : (0 : ℝ) ≤ numJ := Nat.cast_nonneg _
  have e1 : (numR : ℝ) * nP ≤ (N : ℝ) ^ (F : ℝ) := by
    calc (numR : ℝ) * nP ≤ (N : ℝ) ^ (((S.st xs).R + η : ℚ) : ℝ) *
          (N : ℝ) ^ (((S.st xs).B - S.w xs + η : ℚ) : ℝ) := mul_le_mul hr1 hr3 hn1 (by positivity)
      _ = (N : ℝ) ^ ((((S.st xs).R + η) + ((S.st xs).B - S.w xs + η) : ℚ) : ℝ) := by
          rw [← Real.rpow_add hN0]; push_cast; ring_nf
      _ ≤ _ := mono _ (by rw [hFe]; linarith)
  have e2 : (numR : ℝ) * numJ ≤ (N : ℝ) ^ (F : ℝ) := by
    calc (numR : ℝ) * numJ ≤ (N : ℝ) ^ (((S.st xs).R + η : ℚ) : ℝ) *
          (N : ℝ) ^ (((S.st xs).B - (S.st xs).G + η : ℚ) : ℝ) :=
          mul_le_mul hr1 hr2 hn2 (by positivity)
      _ = (N : ℝ) ^ ((((S.st xs).R + η) + ((S.st xs).B - (S.st xs).G + η) : ℚ) : ℝ) := by
          rw [← Real.rpow_add hN0]; push_cast; ring_nf
      _ ≤ _ := mono _ (by rw [hFe]; linarith)
  have e3 : (nP : ℝ) ≤ (N : ℝ) ^ (F : ℝ) :=
    hr3.trans (mono _ (by rw [hFe]; linarith))
  have e4 : (numR : ℝ) ≤ (N : ℝ) ^ (F : ℝ) :=
    hr1.trans (mono _ (by rw [hFe]; linarith))
  unfold sr2lcPow
  push_cast
  simp only [pow_zero, mul_one]
  linarith

end Counts

section Cl

variable {S : Sr2NodeSpec} {L : Sr2LaySpec}

/-- **F3 (class fill size).** `ClNB + 1 ≤ (3 + nb) · NTb · 2^{WT}`, hence `≤ sr2lcPow ((3 + nb) C) 0 N r`
whenever `NTb 2^{WT} ≤ sr2lcPow C 0 N r`. -/
theorem sr2lakec_clnb_le (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    sr2lake6ClNB (sr2lakLay L n η N es) + 1 ≤ (3 + L.nb) *
      (sr2lagNTb (sr2lakLay L n η N es) * 2 ^ sr2lake4WT (sr2lakLay L n η N es)) := by
  set lay := sr2lakLay L n η N es
  have hpos : 1 ≤ sr2lagNTb lay * 2 ^ sr2lake4WT lay := by
    have : 1 ≤ sr2lagNTb lay := by
      unfold sr2lagNTb Sr2lakLay.labS Sr2lakLay.labT
      exact Nat.one_le_iff_ne_zero.2 (by positivity)
    exact Nat.mul_pos this (by positivity)
  have hnTy : lay.nTy = L.nb := rfl
  unfold sr2lake6ClNB sr2lake6TB
  rw [hnTy]
  generalize sr2lagNTb lay * 2 ^ sr2lake4WT lay = X at hpos ⊢
  nlinarith

end Cl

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
# W16(a) affine kind RAM, wEdges: the log bounds `Λ` (`ModSr2LayAffineKindRamEdCostC3`)

Prefix `sr2lakecc`. Each of `log₂(PX + 1)`, `log₂ NTb`, `sr2lake7L lay`, `Nat.log 2 (numR nP)` is at
most `B (log₂ N + 1)`, `B` depending only on `L, n`. From `sr2lakec_ntbwt`, `sr2lakec_counts`,
`sr2lakec_clnb_le` and `sr2lakec_log2_nat`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lakecc_nat_pow {C : ℝ} {N : ℕ} {r : ℚ} {e a x : ℕ} (hCa : C ≤ a) (_hC : 0 ≤ C)
    (hN : 1 ≤ N) (hr : r ≤ e) (hx : (x : ℝ) ≤ sr2lcPow C 0 N r) : x ≤ a * N ^ e := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (N : ℝ) ^ ((r : ℚ) : ℝ) ≤ (N : ℝ) ^ (e : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by exact_mod_cast hr)
  rw [Real.rpow_natCast] at h1
  unfold sr2lcPow at hx
  simp only [pow_zero, mul_one] at hx
  have h2 : (x : ℝ) ≤ (a : ℝ) * (N : ℝ) ^ e :=
    hx.trans (mul_le_mul hCa h1 (by positivity) (by linarith))
  exact_mod_cast h2

theorem sr2lakecc_log_pow (a e N x : ℕ) (hx : x ≤ a * N ^ e) :
    Nat.log2 x ≤ (Nat.log2 a + 1 + e) * (Nat.log2 N + 1) := by
  have := sr2lakec_log2_nat a e N x hx
  nlinarith [Nat.zero_le (Nat.log2 N), Nat.zero_le (Nat.log2 a)]

theorem sr2lakecc_log_le_self (N : ℕ) : Nat.log2 N + 1 ≤ N ∨ N = 0 := by
  rcases Nat.eq_zero_or_pos N with h | h
  · exact Or.inr h
  · left
    have h1 : 2 ^ Nat.log2 N ≤ N := Nat.log2_self_le (by omega)
    have h2 : Nat.log2 N < 2 ^ Nat.log2 N := Nat.lt_two_pow_self
    omega

/-- The total of `fS + oS + uS + uT + oT + fT` over the layout is `≤ cU · nB`. -/
def sr2lakeccU (τ : Sr2lakTy) : ℕ := τ.uS + τ.oS + τ.fS + τ.uT + τ.oT + τ.fT

noncomputable def sr2lakeccCU (L : Sr2LaySpec) (n : ℕ) : ℕ := ∑ j : Fin L.nb, sr2lakeccU (sr2lakTy L n j)

theorem sr2lakecc_U_le (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    (sr2lakLay L n η N es).US + (sr2lakLay L n η N es).OS + (sr2lakLay L n η N es).FS +
      (sr2lakLay L n η N es).UT + (sr2lakLay L n η N es).OT + (sr2lakLay L n η N es).FT ≤
      sr2lakeccCU L n * (sr2lakLay L n η N es).nB := by
  set lay := sr2lakLay L n η N es
  have h : lay.US + lay.OS + lay.FS + lay.UT + lay.OT + lay.FT = lay.tot sr2lakeccU := by
    unfold sr2lakeccU
    simp only [Sr2lakLay.US, Sr2lakLay.OS, Sr2lakLay.FS, Sr2lakLay.UT, Sr2lakLay.OT, Sr2lakLay.FT]
    rw [sr2lakrt_tot_add, sr2lakrt_tot_add, sr2lakrt_tot_add, sr2lakrt_tot_add, sr2lakrt_tot_add]
  rw [h]
  exact sr2lakzw_tot_le L n η N es sr2lakeccU fun j =>
    Finset.single_le_sum (f := fun j : Fin L.nb => sr2lakeccU (sr2lakTy L n j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

theorem sr2lakecc_arith_nB (nb l nB : ℕ) (h : nB ≤ 2 * l + 2 + nb) : nB ≤ (nb + 2) * (l + 1) := by
  have := Nat.zero_le (nb * l)
  nlinarith

theorem sr2lakecc_arith_cl (n nb T NT W lS lT x z : ℕ) (h : n + 1 ≤ (3 + nb) * T) (h1 : NT ≤ T)
    (h2 : W ≤ T) (h3 : lS ≤ T) (h4 : lT ≤ T) (h5 : x ≤ T) (h6 : z ≤ T) (h7 : 1 ≤ T) :
    n + NT + W + nb + lS + lT + x + z + 2 ≤ (2 * nb + 12) * T := by
  have := Nat.zero_le (nb * T)
  nlinarith

theorem sr2lakecc_arith_px (X Y W lS lT U T aT cU nb P : ℕ) (hX : X * W ≤ 4 * (aT * P))
    (hY : Y ≤ 4 * P) (hX' : X ≤ 4 * P) (hU : U ≤ cU * (nb + 2) * P) (hW : W ≤ T) (hS : lS ≤ T)
    (hT' : lT ≤ T) (hT : T ≤ aT * P) (hP : 1 ≤ P) :
    X * W + Y + X + U + W + lS + lT + 3 ≤ 7 * aT * P + cU * (nb + 2) * P + 11 * P := by
  nlinarith

section Main

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

/-- The common constants `A`, `E` of the polynomial bounds. -/
noncomputable def sr2lakeccA (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  7 * ⌈sr2lakecC L n⌉₊ + sr2lakeccCU L n * (L.nb + 2) + 11 + (2 * L.nb + 12) * ⌈sr2lakecC L n⌉₊

noncomputable def sr2lakeccE (L : Sr2LaySpec) (n : ℕ) : ℕ := 3 + sr2lakKη L n + 3

theorem sr2lakeccA_def (L : Sr2LaySpec) (n : ℕ) : sr2lakeccA L n =
    7 * ⌈sr2lakecC L n⌉₊ + sr2lakeccCU L n * (L.nb + 2) + 11 + (2 * L.nb + 12) * ⌈sr2lakecC L n⌉₊ :=
  rfl

/-- The constant `B`. -/
noncomputable def sr2lakeccB (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  Nat.log2 (sr2lakeccA L n) + 1 + sr2lakeccE L n

include hk hL in
/-- **The `T = NTb 2^{WT}` bound at exponent `e`.** -/
theorem sr2lakecc_T_le (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) {numR : ℕ}
    (hR : numR ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η)) :
    sr2lagNTb (sr2lakLay L n η N es) * 2 ^ sr2lake4WT (sr2lakLay L n η N es) ≤
      ⌈sr2lakecC L n⌉₊ * N ^ (3 + sr2lakKη L n) := by
  have h := sr2lakec_ntbwt hk hL n hset hbig hη hηm hN hdom hR
  refine sr2lakecc_nat_pow (Nat.le_ceil _) (sr2lakecC_nonneg L n) hN ?_ h
  obtain ⟨parent, t, -, hinv⟩ := hset _ hdom
  have h3 := hF _ hdom
  have hd := hinv.d_pos
  have hσ := sr2LSlack_pos
  have hη1 := sr2lakec_emax_le hk hL
  have hσ1 : sr2LSlack ≤ 1 / 1000 := by sr2_slack
  have hK : (0 : ℚ) ≤ sr2lakKη L n := Nat.cast_nonneg _
  push_cast
  nlinarith

include hk hL in
/-- **The Λ log bounds**: with `Λ = sr2lakeccB L n * (log₂ N + 1)`. -/
theorem sr2lakecc_lambda (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbw : 1 ≤ sr2lakBw L n) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) {numR numJ nP : ℕ}
    (hR : numR ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η))
    (hJ : numJ ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
      (S.st (es.map (srExchRate N))).G + η))
    (hP : nP ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
      S.w (es.map (srExchRate N)) + η)) :
    Nat.log2 (sr2lake6PX (sr2lakLay L n η N es) numR nP + 1) ≤
        sr2lakeccB L n * (Nat.log2 N + 1) ∧
      Nat.log2 (sr2lagNTb (sr2lakLay L n η N es)) ≤ sr2lakeccB L n * (Nat.log2 N + 1) ∧
      sr2lake7L (sr2lakLay L n η N es) ≤ sr2lakeccB L n * (Nat.log2 N + 1) ∧
      Nat.log 2 (numR * nP) ≤ sr2lakeccB L n * (Nat.log2 N + 1) := by
  set lay := sr2lakLay L n η N es with hlay
  have hT := sr2lakecc_T_le hk hL n hset hF hbig hη hηm hN hdom hR
  have hcnt := sr2lakec_counts hk hL hset hη hηm hN hdom hR hJ hP
  have hc : numR * nP + numR * numJ + nP + numR ≤ 4 * N ^ 3 := by
    refine sr2lakecc_nat_pow (by norm_num) (by norm_num) hN ?_ hcnt
    obtain ⟨parent, t, -, hinv⟩ := hset _ hdom
    have h3 := hF _ hdom
    have hd := hinv.d_pos
    have hσ := sr2LSlack_pos
    push_cast
    linarith
  have hnB := sr2lakzw_nB_log hk hL n η N es hbw hη hηm hdom
  have hU := sr2lakecc_U_le L n η N es
  have hlN : Nat.log2 N + 1 ≤ N := by
    rcases sr2lakecc_log_le_self N with h | h <;> omega
  set aT := ⌈sr2lakecC L n⌉₊ with haT
  set T := sr2lagNTb lay * 2 ^ sr2lake4WT lay with hTdef
  have hNTpos : 1 ≤ sr2lagNTb lay := by
    unfold sr2lagNTb Sr2lakLay.labS Sr2lakLay.labT
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hNT : sr2lagNTb lay ≤ T := Nat.le_mul_of_pos_right _ (by positivity)
  have hT1 : 1 ≤ T := le_trans hNTpos hNT
  have hWT : sr2lake4WT lay ≤ T := by
    have h1 : sr2lake4WT lay < 2 ^ sr2lake4WT lay := Nat.lt_two_pow_self
    have h2 : 2 ^ sr2lake4WT lay ≤ T := Nat.le_mul_of_pos_left _ hNTpos
    omega
  have hdv : ∀ d : ℕ, (∃ c, sr2lagNTb lay = d * c) → d ≤ sr2lagNTb lay := fun d ⟨c, hc⟩ =>
    Nat.le_of_dvd hNTpos ⟨c, hc⟩
  have hS : lay.labS ≤ T := (hdv _ ⟨lay.labT * lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ,
    by unfold sr2lagNTb; ring⟩).trans hNT
  have hTT : lay.labT ≤ T := (hdv _ ⟨lay.labS * lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ,
    by unfold sr2lagNTb; ring⟩).trans hNT
  have hX : 17 ^ lay.dX ≤ T := (hdv _ ⟨lay.labS * lay.labT * lay.labS * lay.labT * 17 ^ lay.dZ,
    by unfold sr2lagNTb; ring⟩).trans hNT
  have hZ : 17 ^ lay.dZ ≤ T := (hdv _ ⟨lay.labS * lay.labT * lay.labS * lay.labT * 17 ^ lay.dX,
    by unfold sr2lagNTb; ring⟩).trans hNT
  have hCl := sr2lakec_clnb_le (L := L) n η N es
  have hClXn : sr2lake6ClXn lay (sr2lake6ClNB lay) ≤ (2 * L.nb + 12) * T := by
    unfold sr2lake6ClXn
    have hnTy : lay.nTy = L.nb := rfl
    rw [hnTy]
    have := sr2lakecc_arith_cl _ L.nb T _ _ _ _ _ _ hCl hNT hWT hS hTT hX hZ hT1
    unfold sr2lake4WT at this ⊢
    exact this
  -- the common power
  set E := sr2lakeccE L n with hE
  set P := N ^ E with hPdef
  have hN3 : N ^ 3 ≤ P := Nat.pow_le_pow_right hN (by unfold sr2lakeccE at hE; omega)
  have hNP : N ≤ P := le_trans (by simpa using Nat.pow_le_pow_right hN (show 1 ≤ 3 by omega)) hN3
  have hTP : T * N ^ 3 ≤ aT * P := by
    have : aT * N ^ (3 + sr2lakKη L n) * N ^ 3 = aT * P := by
      rw [hPdef, hE]; unfold sr2lakeccE; rw [mul_assoc, ← pow_add]
    calc T * N ^ 3 ≤ aT * N ^ (3 + sr2lakKη L n) * N ^ 3 := Nat.mul_le_mul_right _ hT
      _ = _ := this
  have hTP' : T ≤ aT * P := by
    calc T ≤ T * N ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ _ := hTP
  have hUP : sr2lakeccCU L n * (L.nb + 2) * N ≤ sr2lakeccCU L n * (L.nb + 2) * P :=
    Nat.mul_le_mul_left _ hNP
  have hUb : lay.US + lay.OS + lay.FS + lay.UT + lay.OT + lay.FT ≤
      sr2lakeccCU L n * (L.nb + 2) * N := by
    refine hU.trans ?_
    have h1 : lay.nB ≤ (L.nb + 2) * (Nat.log2 N + 1) := sr2lakecc_arith_nB _ _ _ hnB
    calc _ ≤ sr2lakeccCU L n * ((L.nb + 2) * (Nat.log2 N + 1)) := Nat.mul_le_mul_left _ h1
      _ ≤ sr2lakeccCU L n * ((L.nb + 2) * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlN)
      _ = _ := by ring
  have hXY : numR * nP ≤ 4 * P := by
    have : numR * nP ≤ numR * nP + numR * numJ + nP + numR := by omega
    linarith only [this, hc, hN3]
  have hR4 : numR ≤ 4 * P := by
    have : numR ≤ numR * nP + numR * numJ + nP + numR := by omega
    linarith only [this, hc, hN3]
  have hP4 : nP ≤ 4 * P := by
    have : nP ≤ numR * nP + numR * numJ + nP + numR := by omega
    linarith only [this, hc, hN3]
  have hXW : numR * sr2lake4WT lay ≤ 4 * (aT * P) := by
    calc numR * sr2lake4WT lay ≤ (4 * N ^ 3) * T := Nat.mul_le_mul (by
      have : numR ≤ numR * nP + numR * numJ + nP + numR := by omega
      linarith only [this, hc]) hWT
      _ = 4 * (T * N ^ 3) := by ring
      _ ≤ 4 * (aT * P) := Nat.mul_le_mul_left _ hTP
  have hA := sr2lakeccA_def L n
  -- the four quantities are at most `A * P`
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ hN
  have hUb' : lay.US + lay.OS + lay.FS + lay.UT + lay.OT + lay.FT ≤
      sr2lakeccCU L n * (L.nb + 2) * P := hUb.trans hUP
  have hAP : sr2lakeccA L n * P = 7 * aT * P + sr2lakeccCU L n * (L.nb + 2) * P + 11 * P +
      (2 * L.nb + 12) * aT * P := by rw [hA]; ring
  have hAT : (2 * L.nb + 12) * T ≤ (2 * L.nb + 12) * (aT * P) := Nat.mul_le_mul_left _ hTP'
  have hnn := Nat.zero_le ((2 * L.nb + 12) * aT * P)
  have hnn2 : (2 * L.nb + 12) * (aT * P) = (2 * L.nb + 12) * aT * P := by ring
  have hnn3 := Nat.zero_le (7 * aT * P + sr2lakeccCU L n * (L.nb + 2) * P)
  have hq1 : sr2lake6PX lay numR nP + 1 ≤ sr2lakeccA L n * P := by
    have h := sr2lakecc_arith_px numR nP (sr2lake4WT lay) lay.labS lay.labT
      (lay.US + lay.OS + lay.FS + lay.UT + lay.OT + lay.FT) T aT (sr2lakeccCU L n) L.nb P hXW hP4
      hR4 hUb' hWT hS hTT hTP' hP1
    unfold sr2lake6PX
    linarith only [h, hAP, hnn]
  have hq2 : sr2lagNTb lay ≤ sr2lakeccA L n * P := by
    have : aT * P ≤ 7 * aT * P := Nat.mul_le_mul_right P (by omega)
    linarith only [hNT, hTP', this, hAP, hnn, hnn3, hP1, Nat.zero_le (11 * P),
      Nat.zero_le (sr2lakeccCU L n * (L.nb + 2) * P)]
  have hq3 : sr2lake6ClXn lay (sr2lake6ClNB lay) ≤ sr2lakeccA L n * P := by
    have : aT * P ≤ 7 * aT * P := Nat.mul_le_mul_right P (by omega)
    linarith only [hClXn, hAT, hnn2, hAP, hnn3, Nat.zero_le (11 * P)]
  have hq4 : numR * nP ≤ sr2lakeccA L n * P := by
    linarith only [hXY, hAP, hnn, hnn3, hP1, Nat.zero_le (7 * aT * P),
      Nat.zero_le (sr2lakeccCU L n * (L.nb + 2) * P)]
  have key : ∀ x, x ≤ sr2lakeccA L n * P → Nat.log2 x ≤ sr2lakeccB L n * (Nat.log2 N + 1) :=
    fun x hx => sr2lakecc_log_pow _ _ _ _ hx
  refine ⟨key _ hq1, key _ hq2, key _ hq3, ?_⟩
  rw [← Nat.log2_eq_log_two]
  exact key _ hq4

end Main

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
# `sr2lake2_fr` (D): the layout scalars are linear in `nB` (`ModSr2LayAffineKindRamFrDoneG3`)

Prefix `sr2lakrfdG`. At the recipe layout every section total (`US .. RT`, `mF`, `mO`, `RHO`, `JT`),
`dX`, `dZ` and `dIn` is at most `sr2lakrfdGC L n * nB` (a constant of `(L, n)` times `nB`),
so `17^dX`, `2^(17 mF)` etc. are at most `2^(c nB)`, polynomial in `N` through `nB ≤ O(log N)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- A total is at most `nB` times the sum over the types. -/
theorem sr2lakrfdG_tot_le (lay : Sr2lakLay) (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (f : Sr2lakTy → ℕ) :
    lay.tot f ≤ (∑ j ∈ range lay.nTy, f (lay.tys j)) * lay.nB := by
  unfold Sr2lakLay.tot Sr2lakLay.off
  calc ∑ i ∈ range lay.nB, f (lay.ty i) ≤ ∑ _i ∈ range lay.nB, ∑ j ∈ range lay.nTy, f (lay.tys j) := by
        refine sum_le_sum fun i hi => ?_
        exact single_le_sum (f := fun j => f (lay.tys j)) (fun _ _ => Nat.zero_le _)
          (mem_range.2 (hty i (mem_range.1 hi)))
    _ = _ := by simp [mul_comm]

/-- The per-type sum of all the section widths. -/
def sr2lakrfdGU (τ : Sr2lakTy) : ℕ :=
  τ.ap + τ.sp + τ.rl + τ.tp + τ.rt + τ.uS + τ.uT + τ.nJ + τ.rho + τ.nF + τ.nO + τ.oS + τ.fS +
    τ.oT + τ.fT

/-- The layout constant. -/
noncomputable def sr2lakrfdGC (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  ∑ j ∈ range L.nb, (sr2lakrfdGU (sr2lakTys L n j) + sr2lakDXk L n j + sr2lakDZk L n j)

theorem sr2lakrfdG_tot_C (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)
    (f : Sr2lakTy → ℕ) (hf : ∀ τ, f τ ≤ sr2lakrfdGU τ) :
    (sr2lakLay L n η N es).tot f ≤ sr2lakrfdGC L n * (sr2lakLay L n η N es).nB := by
  have hty := sr2lakro_blkTy_lt L n η N es
  refine (sr2lakrfdG_tot_le _ hty f).trans ?_
  refine Nat.mul_le_mul_right _ ?_
  unfold sr2lakrfdGC
  show ∑ j ∈ range L.nb, f (sr2lakTys L n j) ≤ _
  exact sum_le_sum fun j _ => (hf _).trans (by omega)

theorem sr2lakrfdG_dX_le (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    (sr2lakLay L n η N es).dX ≤ sr2lakrfdGC L n * (sr2lakLay L n η N es).nB ∧
    (sr2lakLay L n η N es).dZ ≤ sr2lakrfdGC L n * (sr2lakLay L n η N es).nB := by
  have hty := sr2lakro_blkTy_lt L n η N es
  have key : ∀ g : ℕ → ℕ, (∀ j, g j ≤ sr2lakrfdGU (sr2lakTys L n j) + sr2lakDXk L n j +
      sr2lakDZk L n j) →
      ∑ β ∈ range (sr2lakLay L n η N es).nB, g ((sr2lakLay L n η N es).blkTy β) ≤
        sr2lakrfdGC L n * (sr2lakLay L n η N es).nB := by
    intro g hg
    calc ∑ β ∈ range (sr2lakLay L n η N es).nB, g ((sr2lakLay L n η N es).blkTy β)
        ≤ ∑ _β ∈ range (sr2lakLay L n η N es).nB, ∑ j ∈ range L.nb,
            (sr2lakrfdGU (sr2lakTys L n j) + sr2lakDXk L n j + sr2lakDZk L n j) := by
          refine sum_le_sum fun β hβ => ?_
          have hb := hty β (mem_range.1 hβ)
          exact (hg _).trans (single_le_sum (f := fun j => sr2lakrfdGU (sr2lakTys L n j) +
            sr2lakDXk L n j + sr2lakDZk L n j) (fun _ _ => Nat.zero_le _)
            (mem_range.2 (by simpa [sr2lakLay] using hb)))
      _ = _ := by simp [sr2lakrfdGC, mul_comm]
  exact ⟨key (sr2lakDXk L n) fun j => by omega, key (sr2lakDZk L n) fun j => by omega⟩

/-- The exponential master factor `2^(100 (c + 1) · NBm)`. -/
noncomputable def sr2lakrfdGZ (cc : ℕ) (L : Sr2LaySpec) (η : ℚ) (N : ℕ) : ℕ :=
  2 ^ (100 * (cc + 1) * sr2lakrfleNBm L η N)



/-- The master factor is polynomial in `N`. -/
theorem sr2lakrfdG_Z_pb (cc : ℕ) (L : Sr2LaySpec) (η : ℚ) :
    Sr2lakrvPB fun N => sr2lakrfdGZ cc L η N := by
  set c := 100 * (cc + 1)
  refine sr2lakrv_pb_mono (sr2lakrv_pb_mul (sr2lakrv_pb_exp (c * ⌈1 + η / sr2lnksDel L⌉₊))
    (sr2lakrv_pb_const (2 ^ (c * L.nb)))) fun N => le_of_eq ?_
  unfold sr2lakrfdGZ sr2lakrfleNBm
  rw [← pow_add]; congr 1; ring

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
# `sr2lake2_fr` (D): constants of the menu (`ModSr2LayAffineKindRamFrDoneG4`)

Prefix `sr2lakrfdG`. The entry of every frame lies on the finite menu `sr2lakMenu L n`, so every
quantity that depends on the entry only (the dimension lists, the length of `Φ`) is at most a
constant `sr2lakrfdGMD L n` of `(L, n)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The entry constant: all dimension products and sums, the group count and `|Φ|`. -/
def sr2lakrfdGDm (e : List IncFactor × ℕ) : ℕ :=
  ∑ X ∈ range 6, ((sr2lakrfhDimL e X).prod + (sr2lakrfhDimL e X).sum) + (sr2lnkfUs e).length +
    (sr2lnkfA e).prod * (sr2lnkfB e).prod * (sr2lnkfC e).prod + 1

/-- The menu constant. -/
noncomputable def sr2lakrfdGMD (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  ((sr2lakMenu L n).map sr2lakrfdGDm).sum

theorem sr2lakrfdG_Dm_le {L : Sr2LaySpec} {n : ℕ} {e : List IncFactor × ℕ}
    (he : e ∈ sr2lakMenu L n) : sr2lakrfdGDm e ≤ sr2lakrfdGMD L n :=
  List.le_sum_of_mem (List.mem_map_of_mem he)

theorem sr2lakrfdG_dim_prod {e : List IncFactor × ℕ} {X : ℕ} (hX : X < 6) :
    (sr2lakrfhDimL e X).prod ≤ sr2lakrfdGDm e := by
  unfold sr2lakrfdGDm
  have h := single_le_sum (f := fun X => (sr2lakrfhDimL e X).prod + (sr2lakrfhDimL e X).sum)
    (fun _ _ => Nat.zero_le _) (mem_range.2 hX)
  omega

theorem sr2lakrfdG_dim_get {e : List IncFactor × ℕ} {X : ℕ} (hX : X < 6) (g : ℕ) :
    (sr2lakrfhDimL e X).getD g 1 ≤ sr2lakrfdGDm e := by
  unfold sr2lakrfdGDm
  have h := single_le_sum (f := fun X => (sr2lakrfhDimL e X).prod + (sr2lakrfhDimL e X).sum)
    (fun _ _ => Nat.zero_le _) (mem_range.2 hX)
  by_cases hg : g < (sr2lakrfhDimL e X).length
  · have := List.le_sum_of_mem (List.getElem_mem hg)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
    simp only [Option.getD_some]
    omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp only [Option.getD_none]
    omega

theorem sr2lakrfdG_phi_len {e : List IncFactor × ℕ} (φs : ℕ → ℕ → ℕ → ℕ → ℤ) :
    (sr2itPhi (sr2lnkfUs e) φs).length ≤ sr2lakrfdGDm e := by
  rw [sr2itPhi_length]
  unfold sr2lakrfdGDm sr2lnkfA sr2lnkfB sr2lnkfC
  omega

theorem sr2lakrfdG_us_len (e : List IncFactor × ℕ) : (sr2lnkfUs e).length ≤ sr2lakrfdGDm e := by
  unfold sr2lakrfdGDm; omega

section Groups

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

include hk hL in
/-- **The group codes are below `nb · SM`** (a constant). -/
theorem sr2lakrfdG_grc_lt (φ : Sr2lakDig (sr2lakLay L n η N es))
    (hok : Sr2lagLayOK (sr2lakLay L n η N es) (sr2lakM L)) {SM : ℕ}
    (hSM : ∀ β < (sr2lakLay L n η N es).nB, sr2lagSeedCode φ β < SM) {g : ℕ}
    (hg : g < (sr2lagGrp φ).length) : sr2lakrfyGrc φ SM g < L.nb * SM := by
  obtain ⟨-, h2⟩ := sr2lakrfy_gty hok φ hSM hg
  have h1 := sr2lakzm_gty_lt hk hL n η N es φ hg
  unfold sr2lakrfyGrc sr2lakrfgEnc
  calc (sr2lagGTy φ g).1 * SM + (sr2lagGTy φ g).2 < (sr2lagGTy φ g).1 * SM + SM := by omega
    _ = ((sr2lagGTy φ g).1 + 1) * SM := by ring
    _ ≤ L.nb * SM := Nat.mul_le_mul_right _ h1

end Groups

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Stage C1: constants of the root layout (`ModSr2Hub2PlanQCoreCFrK`)

Prefix `sr2h2qccfk`. At `lay = sr2hrdLay M n` every quantity that depends only on the digit vector
(group count, copy counts, codes, the entry's dimensions and `|Φ|`) is bounded by a constant of `M`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section K

variable {M : ℕ} {n : ℕ}

/-- The seed bound `SM` of the root layout. -/
noncomputable def sr2h2qccfkSM (M : ℕ) : ℕ :=
  sr2lagNSeed (sr2hrtTy M) + 2 ^ ((sr2hrtTy M).ap + (sr2hrtTy M).tp) + 1

/-- The group count bound. -/
theorem sr2h2qccfk_G (φ : Sr2lakDig (sr2hrdLay M n)) :
    (sr2lagGrp φ).length ≤ sr2lagNSeed (sr2hrtTy M) :=
  sr2hpl_grp_le φ (τ := sr2hrtTy M) (fun _ => rfl) (fun _ => rfl)


/-- **Copy counts are bounded**: `kk g ≤ 2·Kc + 1`. -/
theorem sr2h2qccfk_kk (φ : Sr2lakDig (sr2hrdLay M n)) (g : ℕ) :
    sr2lagKK φ g ≤ 2 * sr2hplKc M + 1 := by
  have h1 := sr2hpl_gblks_le (τ := sr2hrtTy M) (M := M) (n := n) (dXb := sr2hrtDXb M)
    (dZb := sr2hrtDZb M) φ g
  have h2 := sr2hpl_nB_lt M n
  have ht := sr2hpl_t_pos M n
  have h3 : (sr2lagGBlks φ g).length < 2 * sr2hplKc M * sr2hplT M n := lt_of_le_of_lt h1 h2
  have e : sr2lagKK φ g = ((sr2lagGBlks φ g).length + sr2hplT M n - 1) / sr2hplT M n := rfl
  rw [e]
  have : ((sr2lagGBlks φ g).length + sr2hplT M n - 1) / sr2hplT M n < 2 * sr2hplKc M + 1 := by
    apply Nat.div_lt_of_lt_mul
    have e1 : sr2hplT M n * (2 * sr2hplKc M + 1) = 2 * (sr2hplKc M * sr2hplT M n) + sr2hplT M n := by ring
    have e2 : 2 * sr2hplKc M * sr2hplT M n = 2 * (sr2hplKc M * sr2hplT M n) := by ring
    omega
  omega

theorem sr2h2qccfk_seed (φ : Sr2lakDig (sr2hrdLay M n)) (β : ℕ) :
    sr2lagSeedCode φ β < sr2h2qccfkSM M := by
  have : sr2lagSeedCode φ β < sr2lagNSeed (sr2hrtTy M) := sr2lag_seed_lt φ β
  have h2 : 0 < 2 ^ ((sr2hrtTy M).ap + (sr2hrtTy M).tp) := Nat.two_pow_pos _
  unfold sr2h2qccfkSM; omega

theorem sr2h2qccfk_grc (hM : 10 ^ 98 ≤ M) (φ : Sr2lakDig (sr2hrdLay M n)) {g : ℕ}
    (hg : g < (sr2lagGrp φ).length) : sr2lakrfyGrc φ (sr2h2qccfkSM M) g < sr2h2qccfkSM M := by
  have := sr2lakrfy_grc_lt (sr2hrp_layOK hM n) φ (fun β _ => sr2h2qccfk_seed φ β) hg
  have e : (sr2hrdLay M n).nTy = 1 := rfl
  rw [e, one_mul] at this
  exact this

/-- The entry constant: the sum over the finite root menu. -/
noncomputable def sr2h2qccfkCm (M : ℕ) : ℕ := ((sr2hbRootMenu M).map sr2lakrfdGDm).sum

theorem sr2h2qccfk_ent (hM : 10 ^ 98 ≤ M) (φ : Sr2lakDig (sr2hrdLay M n)) :
    sr2lakrfdGDm (sr2lagEnt (sr2hrdLay M n) M φ) ≤ sr2h2qccfkCm M :=
  List.le_sum_of_mem (List.mem_map_of_mem (sr2hpl_ent_mem (by omega) (sr2hrt_fac M)
    (sr2hpl_menu M) (sr2hrt_nO_le M) (sr2hrt_apt_le M) φ))

theorem sr2h2qccfk_phi (hM : 10 ^ 98 ≤ M) (φ : Sr2lakDig (sr2hrdLay M n)) (numR : ℕ) {numJ nP : ℕ}
    (π : Fin numJ → Fin nP) : (sr2lakrftF M φ numR π).Φ.length ≤ sr2h2qccfkCm M :=
  le_trans (sr2lakrfdG_phi_len _) (sr2h2qccfk_ent hM φ)

/-- The key radix of the root type. -/
noncomputable def sr2h2qccfkKW (M : ℕ) : ℕ :=
  2 ^ (sr2hrtTy M).oS * 2 ^ (sr2hrtTy M).ap * 17 ^ (sr2hrtTy M).nJ

/-- The local name bound of the root type. -/
noncomputable def sr2h2qccfkYC (M : ℕ) : ℕ := 131072 ^ (sr2hrtTy M).nO

theorem sr2h2qccfk_kbf (φ : Sr2lakDig (sr2hrdLay M n)) (v a β : ℕ) :
    sr2lakptK (sr2hrdLay M n) φ v a β ≤ sr2h2qccfkKW M := by
  unfold sr2lakptK
  split_ifs
  · exact Nat.zero_le _
  · exact (sr2lgpi_keyB_lt (lay := sr2hrdLay M n) φ v a β).le

theorem sr2h2qccfk_ybf (φ : Sr2lakDig (sr2hrdLay M n)) (v a β : ℕ) :
    sr2lakptY (sr2hrdLay M n) φ v a β ≤ sr2h2qccfkYC M := by
  unfold sr2lakptY
  split_ifs
  · exact Nat.zero_le _
  · refine (sr2lag_lname_lt (lay := sr2hrdLay M n) β _).le.trans ?_
    refine (Finset.card_image_le).trans ?_
    unfold sr2h2qccfkYC
    simp [Finset.card_univ, SrSites17]
    exact le_rfl

/-- Each component of the primary block dimensions is at most `2^M`. -/
theorem sr2h2qccfk_X_le (M : ℕ) {X : ℕ} (hX : X < 6) :
    sr2lakrfhX X (ShareDims.ofAxes sr2hplA M) ≤ 2 ^ M := by
  obtain ⟨hl, hw, hr, hm, hd⟩ := sr2hrnn_A_fields
  have key : ∀ q : ℚ, 0 ≤ q → q ≤ 1 → ⌊(M : ℚ) * q⌋₊ ≤ M := fun q h0 h1 => by
    apply Nat.floor_le_of_le
    have : (0 : ℚ) ≤ M := Nat.cast_nonneg _
    nlinarith
  interval_cases X <;> simp only [sr2lakrfhX, ShareDims.ofAxes]
  · exact le_rfl
  · exact Nat.pow_le_pow_right two_pos (key _ (by rw [hw, hm]; norm_num) (by rw [hw, hm]; norm_num))
  · exact Nat.pow_le_pow_right two_pos (key _ (by rw [hl, hr]; norm_num) (by rw [hl, hr]; norm_num))
  · exact Nat.pow_le_pow_right two_pos (key _ (by rw [hr, hd]; norm_num) (by rw [hr, hd]; norm_num))
  · exact Nat.pow_le_pow_right two_pos (key _ (by rw [hm]; norm_num) (by rw [hm]; norm_num))
  · exact Nat.pow_le_pow_right two_pos (key _ (by rw [hd]; norm_num) (by rw [hd]; norm_num))

/-- **The entry dimensions to the power `t`**: `(dims_X)^t ≤ 4·2^M·n²`. -/
theorem sr2h2qccfk_dimpow (hM : 10 ^ 98 ≤ M) (hn : 0 < n) (φ : Sr2lakDig (sr2hrdLay M n)) {X : ℕ}
    (hX : X < 6) :
    (sr2lakrfhDimL (sr2lagEnt (sr2hrdLay M n) M φ) X).prod ^ (sr2hrdLay M n).t ≤
      2 ^ M * 4 * n ^ 2 := by
  obtain ⟨ks, he, -, -, -, hhi, -, -⟩ := sr2hpl_ent' (by omega) (sr2hrt_fac M) (sr2hpl_menu M)
    (sr2hrt_nO_le M) (sr2hrt_apt_le M) (φ : Sr2lakDig (sr2hrdLay M n))
  have e1 : (sr2lakrfhDimL (sr2lagEnt (sr2hrdLay M n) M φ) X).prod =
      sr2lakrfhX X (incMixDims (sr2lagEnt (sr2hrdLay M n) M φ).1 (sr2lagEnt (sr2hrdLay M n) M φ).2) := by
    rw [sr2lakrfh_mix_aux]; simp [sr2lakrfhDimL]
  rw [e1, he, (sr2hr_rootEnt_dims (sr2hpl_menu M) ks).1, sr2lakrfh_X_pow, ← pow_mul]
  have h1 := sr2h2qccfk_X_le M hX
  have hhi' : 10 ^ 92 * (M * ((sr2hrdLay M n).t * ks.sum)) ≤ (10 ^ 92 + 1) * (Nat.log2 n + 1) + 10 ^ 92 * M := hhi
  have h2 : M * ((sr2hrdLay M n).t * ks.sum) ≤ 2 * (Nat.log2 n + 1) + M := by omega
  calc sr2lakrfhX X (ShareDims.ofAxes sr2hplA M) ^ (ks.sum * (sr2hrdLay M n).t)
      ≤ (2 ^ M) ^ (ks.sum * (sr2hrdLay M n).t) := Nat.pow_le_pow_left h1 _
    _ = 2 ^ (M * ((sr2hrdLay M n).t * ks.sum)) := by rw [← pow_mul, mul_comm ks.sum]
    _ ≤ 2 ^ (2 * (Nat.log2 n + 1) + M) := Nat.pow_le_pow_right two_pos h2
    _ = 2 ^ M * 4 * (2 ^ Nat.log2 n) ^ 2 := by rw [pow_add, mul_comm 2 (Nat.log2 n + 1), pow_mul, pow_succ]; ring
    _ ≤ 2 ^ M * 4 * n ^ 2 := by
        have := Nat.log2_self_le hn.ne'
        have := Nat.pow_le_pow_left this 2
        nlinarith [Nat.zero_le (2 ^ M)]

theorem sr2h2qccfk_t_le (hM : 0 < M) :
    (sr2hrdLay M n).t ≤ (sr2hrdLay M n).nB := by
  show sr2hplT M n ≤ sr2hplNB M n
  have := sr2hpl_nB_pos hM n
  unfold sr2hplT
  exact max_le this (Nat.div_le_self _ _)

end K

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage B: sizes of the root layout (`ModSr2Hub2PlanQCoreBSize`)

Prefix `sr2h2qcB`. For `log₂ n ≥ 12 M`:
`nd · (NTb + 1) ≤ (log₂ n + 1)² · n²` (`sr2h2qcB_size`), and the radix is the constant
`272 · (max nF nO)!` of the root type (`sr2h2qcB_rad`).

Crude route: every per-block field is `≤ M`; `labS · 17^{dX} ≤ 2^{B e₁}` (`sr2hrnn_lab_le`,
`e₁ ≤ 0.444 M`), `labT = 2^{B W(t)}`, `17^{dZ} ≤ 2^{B W(z)}`, so
`nd·(NTb+1) ≤ 22 (B(M+1))² 2^M 2^{B(3e₁ + 2W(t) + W(z))}` with exponent `≤ 1.46·BM`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Fields

variable (M : ℕ)

theorem sr2h2qcB_W_le {q : ℚ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : sr2lakrW (sr2hrtBw M) q ≤ M :=
  (sr2hrt_W_le _ h0 h1).trans (sr2hrt_bw_le M)

theorem sr2h2qcB_log_le (k : ℕ) : Nat.log 17 (2 ^ k) ≤ k :=
  (Nat.log_le_clog _ _).trans (Nat.clog_le_of_le_pow (Nat.pow_le_pow_left (by norm_num) k))

theorem sr2h2qcB_nF_le : (sr2hrtTy M).nF ≤ M := by
  show (sr2lakrFM srCert2Primary.aff (sr2hrtBw M)).length ≤ M
  have h := sr2hrt_masks_len_le (sr2hrtBw M) srCert2Primary.aff.F.sites (by
    intro s hs; simp [srCert2Primary] at hs
    rcases hs with h | h | h | h | h | h <;> rw [h] <;> norm_num)
  have hs : (srCert2Primary.aff.F.sites.map Prod.snd).sum ≤ 1 := by norm_num [srCert2Primary]
  have h2 : ((sr2lakrFM srCert2Primary.aff (sr2hrtBw M)).length : ℚ) ≤ sr2hrtBw M := by
    refine h.trans ?_
    calc (sr2hrtBw M : ℚ) * _ ≤ sr2hrtBw M * 1 := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
      _ = _ := mul_one _
  have : (sr2lakrFM srCert2Primary.aff (sr2hrtBw M)).length ≤ sr2hrtBw M := by exact_mod_cast h2
  exact this.trans (sr2hrt_bw_le M)

theorem sr2h2qcB_dXb_le : sr2hrtDXb M ≤ M :=
  (sr2h2qcB_log_le _).trans (sr2h2qcB_W_le M (by norm_num [srCert2Primary]) (by norm_num [srCert2Primary]))

theorem sr2h2qcB_rho_le : (sr2hrtTy M).rho ≤ M := by
  show Nat.clog 17 (2 ^ sr2lakrW (sr2hrtBw M) srCert2Primary.aff.rho) ≤ M
  exact (Nat.clog_le_of_le_pow (Nat.pow_le_pow_left (by norm_num) _)).trans
    (sr2h2qcB_W_le M (by norm_num [srCert2Primary]) (by norm_num [srCert2Primary]))

theorem sr2h2qcB_dZb_le : sr2hrtDZb M ≤ M := (sr2hrt_dZ_le M).trans (sr2h2qcB_rho_le M)

theorem sr2h2qcB_nJ_le : (sr2hrtTy M).nJ ≤ M :=
  (sr2h2qcB_log_le _).trans (sr2h2qcB_W_le M (by norm_num [srCert2Primary]) (by norm_num [srCert2Primary]))

theorem sr2h2qcB_sp_le : (sr2hrtTy M).sp ≤ M := by
  have : (sr2hrtTy M).sp ≤ (sr2hrtTy M).nJ := by
    show sr2lakrNJ _ _ - sr2lakrDX _ _ ≤ sr2lakrNJ _ _; omega
  exact this.trans (sr2h2qcB_nJ_le M)

theorem sr2h2qcB_rl_le : (sr2hrtTy M).rl ≤ M := by
  have : (sr2hrtTy M).rl ≤ sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y := by
    show sr2lakrW _ _ - _ - _ ≤ _; omega
  exact this.trans (sr2h2qcB_W_le M (by norm_num [srCert2Primary]) (by norm_num [srCert2Primary]))

theorem sr2h2qcB_tprt_eq : (sr2hrtTy M).tp + (sr2hrtTy M).rt =
    sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t := by
  have h : sr2lakrW (sr2hrtBw M) srCert2Primary.aff.vt ≤ sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t :=
    sr2hrnn_W_mono _ (by norm_num [srCert2Primary])
  show sr2lakrW _ _ + (sr2lakrW _ _ - sr2lakrW _ _) = _
  omega

theorem sr2h2qcB_tprt_le : (sr2hrtTy M).tp + (sr2hrtTy M).rt ≤ M := by
  rw [sr2h2qcB_tprt_eq]
  exact sr2h2qcB_W_le M (by norm_num [srCert2Primary]) (by norm_num [srCert2Primary])

end Fields

section Nd

variable (M n : ℕ)

/-- The digit count of the root layout. -/
theorem sr2h2qcB_nd_eq :
    sr2lagND (sr2hrdLay M n) =
      sr2hplNB M n * (sr2hrtTy M).nF * (sr2hplNB M n * sr2hrtDXb M) +
      sr2hplNB M n * (sr2hrtTy M).rho * (sr2hrdLay M n).dIn +
      sr2hplNB M n * (sr2hrtTy M).sp * (sr2hplNB M n * sr2hrtDXb M) +
      (sr2hrdLay M n).labS * (sr2hplNB M n * (1 + (sr2hrtTy M).nF)) +
      sr2hplNB M n * (2 ^ ((sr2hrtTy M).ap + (sr2hrtTy M).tp) * (1 + (sr2hrtTy M).nO)) := by
  unfold sr2lagND sr2lagOffOF sr2lagOffFF sr2lagOffT sr2lagOffP sr2lagFFW sr2lagOFoff sr2lagFW
    sr2lagOW Sr2lakLay.mF Sr2lakLay.SP
  rw [sr2hrnq_tot, sr2hrnq_tot]
  have hoff : (sr2hrdLay M n).off (·.rho) (sr2hrdLay M n).nB = sr2hplNB M n * (sr2hrtTy M).rho :=
    sr2hrnq_tot M n _
  rw [hoff]
  simp only [sr2hrdLay, sr2hplLay, Sr2lakLay.ty, sum_const, card_range, smul_eq_mul]

/-- The label/hidden exponent of a block, `e₁ = W(y) + oS + W(xf)`. -/
noncomputable abbrev sr2h2qcBe1 : ℕ :=
  sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y + (sr2hrtTy M).oS +
    sr2lakrW (sr2hrtBw M) srCert2Primary.aff.xf

theorem sr2h2qcB_Q_le :
    (sr2hrdLay M n).labS * 17 ^ (sr2hrdLay M n).dX ≤ 2 ^ (sr2hplNB M n * sr2h2qcBe1 M) := by
  have h := sr2hrnn_lab_le M n
  have h1 : (sr2hrdLay M n).labS * 17 ^ (sr2hrdLay M n).dX ≤
      (sr2hrdLay M n).labS * 2 ^ (sr2hrdLay M n).OS * 17 ^ (sr2hrdLay M n).dX := by
    have := Nat.one_le_two_pow (n := (sr2hrdLay M n).OS)
    calc _ = (sr2hrdLay M n).labS * 1 * 17 ^ (sr2hrdLay M n).dX := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
  exact h1.trans h

theorem sr2h2qcB_labT_eq :
    (sr2hrdLay M n).labT = 2 ^ (sr2hplNB M n * sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t) := by
  unfold Sr2lakLay.labT Sr2lakLay.TP Sr2lakLay.RT
  rw [sr2hrnq_tot, sr2hrnq_tot, ← pow_add, ← mul_add, sr2h2qcB_tprt_eq]

theorem sr2h2qcB_dZ_le :
    17 ^ (sr2hrdLay M n).dZ ≤ 2 ^ (sr2hplNB M n * sr2lakrW (sr2hrtBw M) srCert2Primary.aff.z) := by
  show 17 ^ (sr2hplNB M n * sr2hrtDZb M) ≤ _
  rw [mul_comm (sr2hplNB M n), mul_comm (sr2hplNB M n), pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 17 (pow_pos two_pos _).ne') _

theorem sr2h2qcB_dIn_le : (sr2hrdLay M n).dIn ≤ 7 * (sr2hplNB M n * M) := by
  unfold Sr2lakLay.dIn Sr2lakLay.AP Sr2lakLay.SP Sr2lakLay.RL Sr2lakLay.TP Sr2lakLay.RT
  rw [sr2hrnq_tot, sr2hrnq_tot, sr2hrnq_tot, sr2hrnq_tot, sr2hrnq_tot]
  show sr2hplNB M n * sr2hrtDXb M + sr2hplNB M n * sr2hrtDZb M + _ + _ ≤ _
  have h1 := Nat.mul_le_mul_left (sr2hplNB M n) (sr2h2qcB_dXb_le M)
  have h2 := Nat.mul_le_mul_left (sr2hplNB M n) (sr2h2qcB_dZb_le M)
  have h3 := Nat.mul_le_mul_left (sr2hplNB M n) (sr2h2qcB_sp_le M)
  have h4 := Nat.mul_le_mul_left (sr2hplNB M n) (sr2h2qcB_rl_le M)
  have h5 := Nat.mul_le_mul_left (sr2hplNB M n) (sr2h2qcB_tprt_le M)
  have h6 := Nat.mul_le_mul_left (sr2hplNB M n) ((Nat.le_add_right _ _).trans (sr2hrt_apt_le M))
  rw [mul_add] at h5
  omega

/-- **NTb**: `NTb + 1 ≤ 2·2^{B(2e₁ + 2W(t) + W(z))}`. -/
theorem sr2h2qcB_NTb_core :
    sr2lagNTb (sr2hrdLay M n) + 1 ≤
      2 * 2 ^ (sr2hplNB M n * (2 * sr2h2qcBe1 M + 2 * sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t + sr2lakrW (sr2hrtBw M) srCert2Primary.aff.z)) := by
  set B := sr2hplNB M n
  set lay := sr2hrdLay M n
  set Q := lay.labS * 17 ^ lay.dX with hQdef
  set e := sr2h2qcBe1 M
  set Wt := sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t
  set Wz := sr2lakrW (sr2hrtBw M) srCert2Primary.aff.z
  have hQ : Q ≤ 2 ^ (B * e) := sr2h2qcB_Q_le M n
  have hS1 : 1 ≤ lay.labS := sr2lalb_labS_pos lay
  have h17 : 1 ≤ 17 ^ lay.dX := Nat.one_le_pow _ _ (by norm_num)
  have hSQ : lay.labS ≤ Q := by
    calc lay.labS = lay.labS * 1 := (mul_one _).symm
      _ ≤ Q := Nat.mul_le_mul_left _ h17
  have hQ1 : 1 ≤ Q := hS1.trans hSQ
  have hT := sr2h2qcB_labT_eq M n
  have hZ := sr2h2qcB_dZ_le M n
  unfold sr2lagNTb
  have e1 : lay.labS * lay.labT * lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ =
      Q * lay.labS * (lay.labT * lay.labT) * 17 ^ lay.dZ := by rw [hQdef]; ring
  have e2 : 2 ^ (B * (2 * e + 2 * Wt + Wz)) =
      2 ^ (B * e) * 2 ^ (B * e) * (2 ^ (B * Wt) * 2 ^ (B * Wt)) * 2 ^ (B * Wz) := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; ring_nf
  rw [e1, e2]
  have hp : Q * lay.labS * (lay.labT * lay.labT) * 17 ^ lay.dZ ≤
      2 ^ (B * e) * 2 ^ (B * e) * (2 ^ (B * Wt) * 2 ^ (B * Wt)) * 2 ^ (B * Wz) := by
    rw [hT]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hQ (hSQ.trans hQ)) le_rfl) hZ
  have h1 : 1 ≤ Q * lay.labS * (lay.labT * lay.labT) * 17 ^ lay.dZ := by
    have a1 : 1 ≤ lay.labT := by rw [hT]; exact Nat.one_le_two_pow
    have a2 : 1 ≤ 17 ^ lay.dZ := Nat.one_le_pow _ _ (by norm_num)
    have a3 : 1 ≤ Q * lay.labS := Nat.mul_le_mul hQ1 hS1
    have a4 : 1 ≤ lay.labT * lay.labT := Nat.mul_le_mul a1 a1
    calc 1 = 1 * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul a3 a4) a2
  omega

/-- **nd**: `nd ≤ 11·X²·2^M·2^{B e₁}`, `X = B(M+1)`. -/
theorem sr2h2qcB_ND_core :
    sr2lagND (sr2hrdLay M n) ≤ 11 * (sr2hplNB M n * (M + 1)) ^ 2 * 2 ^ M * 2 ^ (sr2hplNB M n * sr2h2qcBe1 M) := by
  set B := sr2hplNB M n
  set lay := sr2hrdLay M n
  set Q := lay.labS * 17 ^ lay.dX with hQdef
  set e := sr2h2qcBe1 M
  set Wt := sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t
  set Wz := sr2lakrW (sr2hrtBw M) srCert2Primary.aff.z
  have hQ : Q ≤ 2 ^ (B * e) := sr2h2qcB_Q_le M n
  have hS1 : 1 ≤ lay.labS := sr2lalb_labS_pos lay
  have h17 : 1 ≤ 17 ^ lay.dX := Nat.one_le_pow _ _ (by norm_num)
  have hSQ : lay.labS ≤ Q := by
    calc lay.labS = lay.labS * 1 := (mul_one _).symm
      _ ≤ Q := Nat.mul_le_mul_left _ h17
  have hQ1 : 1 ≤ Q := hS1.trans hSQ
  have hT := sr2h2qcB_labT_eq M n
  have hZ := sr2h2qcB_dZ_le M n
  have hnd : sr2lagND lay ≤ 11 * (B * (M + 1)) ^ 2 * 2 ^ M * Q := by
    rw [sr2h2qcB_nd_eq]
    set X := B * (M + 1)
    have hBM : B * M ≤ X := Nat.mul_le_mul_left _ (Nat.le_succ _)
    have hP : 1 ≤ 2 ^ M := Nat.one_le_two_pow
    have t1 : B * (sr2hrtTy M).nF * (B * sr2hrtDXb M) ≤ X * X :=
      Nat.mul_le_mul ((Nat.mul_le_mul_left _ (sr2h2qcB_nF_le M)).trans hBM)
        ((Nat.mul_le_mul_left _ (sr2h2qcB_dXb_le M)).trans hBM)
    have t2 : B * (sr2hrtTy M).rho * lay.dIn ≤ 7 * (X * X) := by
      have := Nat.mul_le_mul ((Nat.mul_le_mul_left B (sr2h2qcB_rho_le M)).trans hBM)
        ((sr2h2qcB_dIn_le M n).trans (Nat.mul_le_mul_left 7 hBM))
      linarith
    have t3 : B * (sr2hrtTy M).sp * (B * sr2hrtDXb M) ≤ X * X :=
      Nat.mul_le_mul ((Nat.mul_le_mul_left _ (sr2h2qcB_sp_le M)).trans hBM)
        ((Nat.mul_le_mul_left _ (sr2h2qcB_dXb_le M)).trans hBM)
    have t4 : lay.labS * (B * (1 + (sr2hrtTy M).nF)) ≤ Q * X :=
      Nat.mul_le_mul hSQ (Nat.mul_le_mul_left _ (by have := sr2h2qcB_nF_le M; omega))
    have t5 : B * (2 ^ ((sr2hrtTy M).ap + (sr2hrtTy M).tp) * (1 + (sr2hrtTy M).nO)) ≤
        2 ^ M * X := by
      have ha := Nat.pow_le_pow_right two_pos (sr2hrt_apt_le M)
      have hb : 1 + (sr2hrtTy M).nO ≤ M + 1 := by have := sr2hrt_nO_le M; omega
      calc B * (2 ^ ((sr2hrtTy M).ap + (sr2hrtTy M).tp) * (1 + (sr2hrtTy M).nO))
          ≤ B * (2 ^ M * (M + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb)
        _ = 2 ^ M * X := by ring
    have hX1 : X ≤ X * X := Nat.le_mul_self X
    have hA : X * X ≤ X * X * 2 ^ M * Q := by
      calc X * X = X * X * 1 * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hP) hQ1
    have hB4 : Q * X ≤ X * X * 2 ^ M * Q := by
      calc Q * X ≤ Q * (X * X) := Nat.mul_le_mul_left _ hX1
        _ = Q * (X * X) * 1 := by ring
        _ ≤ Q * (X * X) * 2 ^ M := Nat.mul_le_mul_left _ hP
        _ = _ := by ring
    have hB5 : 2 ^ M * X ≤ X * X * 2 ^ M * Q := by
      calc 2 ^ M * X ≤ 2 ^ M * (X * X) := Nat.mul_le_mul_left _ hX1
        _ = 2 ^ M * (X * X) * 1 := by ring
        _ ≤ 2 ^ M * (X * X) * Q := Nat.mul_le_mul_left _ hQ1
        _ = _ := by ring
    have : 11 * X ^ 2 * 2 ^ M * Q = 11 * (X * X * 2 ^ M * Q) := by ring
    rw [this]
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t1 t2) t3) t4) t5).trans ?_
    omega
  exact hnd.trans (Nat.mul_le_mul_left _ hQ)

/-- **The crude size bound**: `nd·(NTb+1) ≤ 22·X²·2^M·2^{B(3e₁ + 2W(t) + W(z))}`, `X = B(M+1)`. -/
theorem sr2h2qcB_size_core :
    sr2lagND (sr2hrdLay M n) * (sr2lagNTb (sr2hrdLay M n) + 1) ≤
      22 * (sr2hplNB M n * (M + 1)) ^ 2 * 2 ^ M *
        2 ^ (sr2hplNB M n * (3 * sr2h2qcBe1 M + 2 * sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t +
          sr2lakrW (sr2hrtBw M) srCert2Primary.aff.z)) := by
  calc _ ≤ (11 * (sr2hplNB M n * (M + 1)) ^ 2 * 2 ^ M * 2 ^ (sr2hplNB M n * sr2h2qcBe1 M)) *
        (2 * 2 ^ (sr2hplNB M n * (2 * sr2h2qcBe1 M + 2 * sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t + sr2lakrW (sr2hrtBw M) srCert2Primary.aff.z))) :=
        Nat.mul_le_mul (sr2h2qcB_ND_core M n) (sr2h2qcB_NTb_core M n)
    _ = _ := by
        rw [show sr2hplNB M n * (3 * sr2h2qcBe1 M + 2 * sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t + sr2lakrW (sr2hrtBw M) srCert2Primary.aff.z) =
          sr2hplNB M n * sr2h2qcBe1 M + sr2hplNB M n * (2 * sr2h2qcBe1 M + 2 * sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t + sr2lakrW (sr2hrtBw M) srCert2Primary.aff.z) by ring,
          pow_add]
        ring

/-- The block exponent rate: `100·(3e₁ + 2W(t) + W(z)) ≤ 146·M`. -/
theorem sr2h2qcB_exp_le :
    100 * (3 * sr2h2qcBe1 M + 2 * sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t +
      sr2lakrW (sr2hrtBw M) srCert2Primary.aff.z) ≤ 146 * M := by
  have h1 := sr2hrnn_blk_le M
  have h2 := sr2hrnn_W_le (sr2hrtBw M) (q := srCert2Primary.aff.t) (by norm_num [srCert2Primary])
  have h3 := sr2hrnn_W_le (sr2hrtBw M) (q := srCert2Primary.aff.z) (by norm_num [srCert2Primary])
  have hbw : (sr2hrtBw M : ℚ) ≤ M := by exact_mod_cast sr2hrt_bw_le M
  have hM0 : (0 : ℚ) ≤ M := Nat.cast_nonneg _
  have ht : (sr2hrtBw M : ℚ) * srCert2Primary.aff.t ≤ M * srCert2Primary.aff.t :=
    mul_le_mul_of_nonneg_right hbw (by norm_num [srCert2Primary])
  have hz : (sr2hrtBw M : ℚ) * srCert2Primary.aff.z ≤ M * srCert2Primary.aff.z :=
    mul_le_mul_of_nonneg_right hbw (by norm_num [srCert2Primary])
  have key : ((100 * (3 * sr2h2qcBe1 M + 2 * sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t +
      sr2lakrW (sr2hrtBw M) srCert2Primary.aff.z) : ℕ) : ℚ) ≤ ((146 * M : ℕ) : ℚ) := by
    unfold sr2h2qcBe1 at *
    push_cast at h1 ⊢
    have hc : srCert2Primary.aff.y + 7727 / 20000 + srCert2Primary.aff.xf ≤ 444 / 1000 := by
      norm_num [srCert2Primary]
    have hct : srCert2Primary.aff.t ≤ 3 / 1000 := by norm_num [srCert2Primary]
    have hcz : srCert2Primary.aff.z ≤ 115 / 1000 := by norm_num [srCert2Primary]
    nlinarith
  exact_mod_cast key

/-- The NTb exponent rate: `100·(2e₁ + 2W(t) + W(z)) ≤ 101·M`. -/
theorem sr2h2qcB_expT_le :
    100 * (2 * sr2h2qcBe1 M + 2 * sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t +
      sr2lakrW (sr2hrtBw M) srCert2Primary.aff.z) ≤ 101 * M := by
  have h1 := sr2hrnn_blk_le M
  have h2 := sr2hrnn_W_le (sr2hrtBw M) (q := srCert2Primary.aff.t) (by norm_num [srCert2Primary])
  have h3 := sr2hrnn_W_le (sr2hrtBw M) (q := srCert2Primary.aff.z) (by norm_num [srCert2Primary])
  have hbw : (sr2hrtBw M : ℚ) ≤ M := by exact_mod_cast sr2hrt_bw_le M
  have hM0 : (0 : ℚ) ≤ M := Nat.cast_nonneg _
  have ht : (sr2hrtBw M : ℚ) * srCert2Primary.aff.t ≤ M * srCert2Primary.aff.t :=
    mul_le_mul_of_nonneg_right hbw (by norm_num [srCert2Primary])
  have hz : (sr2hrtBw M : ℚ) * srCert2Primary.aff.z ≤ M * srCert2Primary.aff.z :=
    mul_le_mul_of_nonneg_right hbw (by norm_num [srCert2Primary])
  have key : ((100 * (2 * sr2h2qcBe1 M + 2 * sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t +
      sr2lakrW (sr2hrtBw M) srCert2Primary.aff.z) : ℕ) : ℚ) ≤ ((101 * M : ℕ) : ℚ) := by
    unfold sr2h2qcBe1 at *
    push_cast at h1 ⊢
    have hc : srCert2Primary.aff.y + 7727 / 20000 + srCert2Primary.aff.xf ≤ 444 / 1000 := by
      norm_num [srCert2Primary]
    have hct : srCert2Primary.aff.t ≤ 3 / 1000 := by norm_num [srCert2Primary]
    have hcz : srCert2Primary.aff.z ≤ 115 / 1000 := by norm_num [srCert2Primary]
    nlinarith
  exact_mod_cast key

/-- The nd exponent rate: `100·e₁ ≤ 45·M`. -/
theorem sr2h2qcB_expD_le :
    100 * (sr2h2qcBe1 M) ≤ 45 * M := by
  have h1 := sr2hrnn_blk_le M
  have h2 := sr2hrnn_W_le (sr2hrtBw M) (q := srCert2Primary.aff.t) (by norm_num [srCert2Primary])
  have h3 := sr2hrnn_W_le (sr2hrtBw M) (q := srCert2Primary.aff.z) (by norm_num [srCert2Primary])
  have hbw : (sr2hrtBw M : ℚ) ≤ M := by exact_mod_cast sr2hrt_bw_le M
  have hM0 : (0 : ℚ) ≤ M := Nat.cast_nonneg _
  have ht : (sr2hrtBw M : ℚ) * srCert2Primary.aff.t ≤ M * srCert2Primary.aff.t :=
    mul_le_mul_of_nonneg_right hbw (by norm_num [srCert2Primary])
  have hz : (sr2hrtBw M : ℚ) * srCert2Primary.aff.z ≤ M * srCert2Primary.aff.z :=
    mul_le_mul_of_nonneg_right hbw (by norm_num [srCert2Primary])
  have key : ((100 * (sr2h2qcBe1 M) : ℕ) : ℚ) ≤ ((45 * M : ℕ) : ℚ) := by
    unfold sr2h2qcBe1 at *
    push_cast at h1 ⊢
    have hc : srCert2Primary.aff.y + 7727 / 20000 + srCert2Primary.aff.xf ≤ 444 / 1000 := by
      norm_num [srCert2Primary]
    have hct : srCert2Primary.aff.t ≤ 3 / 1000 := by norm_num [srCert2Primary]
    have hcz : srCert2Primary.aff.z ≤ 115 / 1000 := by norm_num [srCert2Primary]
    nlinarith
  exact_mod_cast key

/-- **Sizes**: `nd·(NTb+1) ≤ (log₂ n + 1)²·n²` for `log₂ n ≥ 12 M`, `M ≥ 3`. -/
theorem sr2h2qcB_size (hM : 3 ≤ M) (hL : 12 * M ≤ Nat.log2 n) :
    sr2lagND (sr2hrdLay M n) * (sr2lagNTb (sr2hrdLay M n) + 1) ≤
      (Nat.log2 n + 1) ^ 2 * n ^ 2 := by
  have hc := sr2h2qcB_size_core M n
  have hx := sr2h2qcB_exp_le M
  have hB2 := sr2hpl_nB_M_le (by omega : 0 < M) n
  set B := sr2hplNB M n
  set L := Nat.log2 n
  set e := 3 * sr2h2qcBe1 M + 2 * sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t +
    sr2lakrW (sr2hrtBw M) srCert2Primary.aff.z
  have hn0 : n ≠ 0 := by
    rintro rfl; simp [L, Nat.log2_zero] at hL; omega
  have hBL : B ≤ L + 1 := sr2hpl_nB_le_log (by omega) n
  have hE : 100 * (B * e) ≤ 146 * (M * B) := by
    have := Nat.mul_le_mul_left B hx
    nlinarith
  have hexp : 5 * M + B * e ≤ 2 * L := by omega
  have hM1 : M + 1 ≤ 2 ^ M := Nat.lt_two_pow_self
  have hcst : 22 * (M + 1) ^ 2 * 2 ^ M ≤ 2 ^ (5 * M) := by
    have h1 : (M + 1) ^ 2 ≤ 2 ^ M * 2 ^ M := by rw [sq]; exact Nat.mul_le_mul hM1 hM1
    have h2 : 2 ^ (5 * M) = 2 ^ 5 * 2 ^ (5 * M - 5) := by rw [← pow_add]; congr 1; omega
    have h3 : 2 ^ M * 2 ^ M * 2 ^ M ≤ 2 ^ (5 * M - 5) := by
      rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
    rw [h2]
    calc 22 * (M + 1) ^ 2 * 2 ^ M ≤ 2 ^ 5 * (2 ^ M * 2 ^ M) * 2 ^ M :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) h1)
      _ = 2 ^ 5 * (2 ^ M * 2 ^ M * 2 ^ M) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h3
  have hpow : 2 ^ (5 * M) * 2 ^ (B * e) ≤ n ^ 2 := by
    rw [← pow_add]
    calc 2 ^ (5 * M + B * e) ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right two_pos hexp
      _ = (2 ^ L) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.log2_self_le hn0) 2
  have hBB : (B * (M + 1)) ^ 2 ≤ (L + 1) ^ 2 * (M + 1) ^ 2 := by
    rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hBL 2)
  calc _ ≤ 22 * (B * (M + 1)) ^ 2 * 2 ^ M * 2 ^ (B * e) := hc
    _ ≤ 22 * ((L + 1) ^ 2 * (M + 1) ^ 2) * 2 ^ M * 2 ^ (B * e) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hBB))
    _ = (L + 1) ^ 2 * (22 * (M + 1) ^ 2 * 2 ^ M) * 2 ^ (B * e) := by ring
    _ ≤ (L + 1) ^ 2 * 2 ^ (5 * M) * 2 ^ (B * e) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcst)
    _ = (L + 1) ^ 2 * (2 ^ (5 * M) * 2 ^ (B * e)) := by ring
    _ ≤ (L + 1) ^ 2 * n ^ 2 := Nat.mul_le_mul_left _ hpow

/-- **The radix** is a constant of the root type. -/
theorem sr2h2qcB_rad (hM : 0 < M) :
    sr2lagRad (sr2hrdLay M n) = 272 * Nat.factorial (max (sr2hrtTy M).nF (sr2hrtTy M).nO) := by
  unfold sr2lagRad Sr2lakLay.nmax
  congr 2
  have hB := sr2hpl_nB_pos hM n
  have hrep : ∀ (c k : ℕ), (List.replicate k c).foldr max 0 = if k = 0 then 0 else c := by
    intro c k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, List.foldr_cons, ih, Nat.add_one_ne_zero, if_false]
      split_ifs <;> simp
  show List.foldr max 0 ((List.range (sr2hplNB M n)).map fun _ =>
    max (sr2hrtTy M).nF (sr2hrtTy M).nO) = _
  rw [List.map_const', List.length_range, hrep, if_neg (by omega)]

end Nd

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lake2_fr` (D): `1 ≤ nB` (`ModSr2LayAffineKindRamFrDoneH1`)

Prefix `sr2lakrfdH`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section NB

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- **At least one block** (`Σ λ = 1`, `Lr > 0`). -/
theorem sr2lakrfdH_nB_pos (hn : 0 < sr2lakNw L n) {η : ℚ} (hη : 0 < η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) : 1 ≤ (sr2lakLay L n η N es).nB := by
  have hlam := hL.lam_nonneg _ hdom
  have hsum := hL.lam_sum _ hdom
  have hδ := sr2laksg_del_pos hk hL
  have e : (sr2lakLay L n η N es).nB = ∑ j : Fin L.nb, sr2lakNs L n η N es j := by
    have := sr2lakzg_blk_sum L n η N es (fun _ => 1)
    simpa using this
  rw [e]
  have hLr : 0 < sr2lnksLr L η N := by
    unfold sr2lnksLr
    have : (0 : ℚ) < ((Nat.log2 N : ℚ) + 1) * (1 + η / sr2lnksDel L) := by positivity
    exact_mod_cast this
  have hbp : (0 : ℝ) < (sr2lakBp L (sr2lakNw L n) : ℝ) := by
    exact_mod_cast sr2lakBp_pos L hn
  obtain ⟨j, hj⟩ : ∃ j : Fin L.nb, 0 < L.lam (es.map (srExchRate N)) j := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have : ∑ j, L.lam (es.map (srExchRate N)) j ≤ 0 := Finset.sum_nonpos fun j _ => h j
    have hnb := hL.nb_pos
    linarith
  have hpos : (0 : ℝ) < ((L.lam (es.map (srExchRate N)) j : ℚ) : ℝ) * sr2lnksLr L η N /
      (sr2lakBp L (sr2lakNw L n) : ℝ) := by
    have : (0 : ℝ) < ((L.lam (es.map (srExchRate N)) j : ℚ) : ℝ) := by exact_mod_cast hj
    positivity
  have h1 : 1 ≤ sr2lakNs L n η N es j := by
    exact Nat.ceil_pos.2 hpos
  exact h1.trans (Finset.single_le_sum (f := fun j => sr2lakNs L n η N es j)
    (fun _ _ => Nat.zero_le _) (mem_univ j))

end NB

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lake2_fr` (D): the numeric bundle from instance atoms (`ModSr2LayAffineKindRamFrDoneH2`)

Prefix `sr2lakrfdH`. `Sr2lakrfdHPWa`: the non-word fields of `Sr2lakrftPW`.
`Sr2lakrfdHAt`: all instance bounds (`≤ M0`) and constant bounds (`≤ Kc`) from which
`sr2lakrfdH_num` builds `Sr2lakrfdNum` at a space `LAY + Cc`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The non-word fields of `Sr2lakrftPW`. -/
structure Sr2lakrfdHPWa (ent : List IncFactor × ℕ) (t : ℕ) (loc : Sr2lakLoc)
    {numR numJ nP : ℕ} (D : Sr2lakPts numR numJ nP) (π : Fin numJ → Fin nP)
    (TD : List ℕ) (NC : ℕ) (grc : ℕ → ℕ) (Y K : ℕ) : Prop where
  GY : (sr2lnkfUs ent).length ≤ Y
  rc : ∀ g < (sr2lnkfUs ent).length, grc g ≤ Y
  kk : ∀ g < (sr2lnkfUs ent).length, loc.kk g ≤ K
  KY : K + 1 ≤ Y
  NC : NC ≤ Y
  TDb : ∀ x ∈ TD, x ≤ Y
  TDl : TD.length ≤ Y
  DY : ∀ g < (sr2lnkfUs ent).length, ∀ X < 6, (sr2lakrfhDimL ent X).getD g 1 ≤ Y
  hd : (∀ X < 6, (sr2lakrfhDimL ent X).prod ≤ Y) ∧ (sr2lakrfhDimL ent 3).prod ^ t ≤ Y ∧
      (sr2lakrfhDimL ent 4).prod ^ t ≤ Y ∧ (sr2lakrfhDimL ent 5).prod ^ t ≤ Y ∧
      (∀ x ∈ sr2lakrfhHdL ent t D.nOut D.nRP D.nMP, x ≤ Y) ∧ t + 1 ≤ Y ∧ D.nOut ≤ Y ∧
      D.nRP ≤ Y ∧ D.nMP ≤ Y
  phi : (sr2lakfFrame ent t loc D π).Φ.length ≤ Y
  bin : (sr2lakfFrame ent t loc D π).nBin ≤ Y
  row : (sr2lakfFrame ent t loc D π).nRow ≤ Y
  mid : (sr2lakfFrame ent t loc D π).nMid ≤ Y

theorem sr2lakrfdH_pw {lim : Limits} {ent : List IncFactor × ℕ} {t : ℕ} {loc : Sr2lakLoc}
    {numR numJ nP : ℕ} {D : Sr2lakPts numR numJ nP} {π : Fin numJ → Fin nP}
    {TD : List ℕ} {NC : ℕ} {Rs : List Sr2IncRec} {Ab : List ℕ} {grc : ℕ → ℕ} {Y K : ℕ}
    (h : Sr2lakrfdHPWa ent t loc D π TD NC grc Y K)
    (w1 : ((lim.space + 7 * Y + 2 : ℕ) : ℤ) ≤ lim.word)
    (w2 : ((sr2lakrfhBw Rs Ab Y : ℕ) : ℤ) ≤ lim.word) (sw : (lim.space : ℤ) ≤ lim.word) :
    Sr2lakrftPW lim ent t loc D π TD NC Rs Ab grc Y K := by
  have hY : (Y : ℤ) ≤ lim.word := by push_cast at w1; omega
  exact ⟨w1, w2, sw, h.GY, h.rc, h.kk, h.KY, h.NC, h.TDb, h.TDl, h.DY, h.hd, h.phi,
    (Nat.cast_le.2 h.bin).trans hY, (Nat.cast_le.2 h.row).trans hY,
    (Nat.cast_le.2 h.mid).trans hY⟩


/-- **The instance atoms**: every non-constant quantity of `Sr2lakrfdNum` is at most `M0`, every
constant of `(L, n)` at most `Kc ≤ M0`. -/
structure Sr2lakrfdHAt (X : Sr2lakptExt) (lay : Sr2lakLay) (M SM : ℕ) (φ : Sr2lakDig lay)
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (M0 Kc : ℕ) : Prop where
  m100 : 100 ≤ M0
  hK : Kc ≤ M0
  nB : lay.nB ≤ M0
  t : lay.t ≤ M0
  G : (sr2lagGrp φ).length ≤ M0
  numJ_le : numJ ≤ M0
  nnB : lay.nB * (lay.nB + 1) ≤ M0
  tnn : lay.t * lay.nB * lay.nB ≤ M0
  tG : lay.t * (sr2lagGrp φ).length ≤ M0
  nRnP : numR * nP ≤ M0
  nRnJ : numR * numJ ≤ M0
  nRnPtG : numR * nP * (lay.t * (sr2lagGrp φ).length) ≤ M0
  nRnJtG : numR * numJ * (lay.t * (sr2lagGrp φ).length) ≤ M0
  nRnPnB : numR * nP * lay.nB ≤ M0
  nRnPdX : numR * nP * lay.dX ≤ M0
  nRnPdZ : numR * nP * lay.dZ ≤ M0
  R1 : lay.nTy * SM + lay.nB + lay.t ≤ M0
  R2 : (lay.nTy * SM + lay.nB + lay.t) * (lay.nTy * SM + lay.nB + lay.t) ≤ M0
  phiL : (sr2lakrftF M φ numR π).Φ.length ≤ M0
  DKb : ∀ k < 3, ∀ g < (sr2lagGrp φ).length,
    sr2lakrfyDv (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM) k (sr2lakrfyGrc φ SM g) ^
      sr2lagKK φ g ≤ M0
  cells : sr2lakptCCells X numR nP numJ lay ≤ M0
  cword : sr2lakptCWord X numR nP numJ lay ≤ M0
  Ybf : ∀ x < numR * nP * lay.nB, sr2lakrfyYbf lay φ nP x ≤ M0
  -- constants
  c1 : (lay.nTy + 1) * SM ≤ Kc
  cD : sr2lnkrexDep (sr2lakrfgERC SM lay) + 5 ≤ Kc
  cD3 : sr2lnkrexDep sr2lakrfyEGrc + 5 ≤ Kc
  cY0 : sr2lnkrexDep (sr2lakrfyE (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM)
    (sr2lakrfyK0A lay SM) (sr2lakrfyAbA lay SM) 0) + 5 ≤ Kc
  cY1 : sr2lnkrexDep (sr2lakrfyE (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM)
    (sr2lakrfyK0A lay SM) (sr2lakrfyAbA lay SM) 1) + 5 ≤ Kc
  cY2 : sr2lnkrexDep (sr2lakrfyE (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM)
    (sr2lakrfyK0A lay SM) (sr2lakrfyAbA lay SM) 2) + 5 ≤ Kc
  cEGd : sr2lnkrexDep (sr2lakrfhEGd (sr2lakrfhTD lay M SM) (lay.nTy * SM)) + 5 ≤ Kc
  cEHd : sr2lnkrexDep sr2lakrfhEHd + 5 ≤ Kc
  cEPhi : sr2lnkrexDep (sr2lakrfhEPhi (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM)) + 5 ≤ Kc
  cAb : (∀ x ∈ sr2lakrfyAbA lay SM, x ≤ Kc) ∧ (sr2lakrfyAbA lay SM).length ≤ Kc
  cY0l : (∀ x ∈ sr2lakrfyY0A lay SM, x ≤ Kc) ∧ (sr2lakrfyY0A lay SM).length ≤ Kc
  cK0 : (∀ x ∈ sr2lakrfyK0A lay SM, x ≤ Kc) ∧ (sr2lakrfyK0A lay SM).length ≤ Kc
  cKbf : ∀ x < numR * nP * lay.nB, sr2lakrfyKbf lay φ nP x ≤ Kc
  cKK : ∀ g < (sr2lagGrp φ).length, sr2lagKK φ g ≤ Kc
  cM : sr2lkrfrM (sr2lakrfyRsA lay SM) ≤ Kc
  cAbS : (sr2lakrfyAbA lay SM).sum ≤ Kc
  cBw : sr2lkrfphM (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM) ≤ Kc
  cRr : sr2lkrfrM (sr2lakrfyRsA lay SM) + 2 ≤ Kc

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
# `sr2lake2_fr` (D): `Sr2lakrfdNum` from the atoms (`ModSr2LayAffineKindRamFrDoneH3`)

Prefix `sr2lakrfdH`. Space `Sp = LAY + Cc`; every word hypothesis is `Sp + Wd ≤ word`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 4000000 in
theorem sr2lakrfdH_num {lim' : Limits} {dp : ℕ} {X : Sr2lakptExt} {lay : Sr2lakLay} {M SM : ℕ}
    {φ : Sr2lakDig lay} {numR numJ nP : ℕ} {π : Fin numJ → Fin nP}
    {menu : List (List IncFactor × ℕ)} {POOL FR LAY OUT M0 Kc Kn Rr Bi mi GG RI Cc Wd Kq K : ℕ}
    (A : Sr2lakrfdHAt (numR := numR) X lay M SM φ π M0 Kc)
    (hPWa : Sr2lakrfdHPWa (sr2lagEnt lay M φ) lay.t (sr2lagLoc' lay φ)
      (sr2lagPts lay φ π : Sr2lakPts numR numJ nP) π (sr2lakrfhTD lay M SM) (lay.nTy * SM)
      (sr2lakrfyGrc φ SM) M0 K)
    (hsp : lim'.space = LAY + Cc) (hCc : 100 * M0 ≤ Cc)
    (hw : ((LAY + Cc + Wd : ℕ) : ℤ) ≤ lim'.word) (hWd : 100 * M0 + 40 * (M0 * Kc) + Kq ≤ Wd)
    (hdep : dp + 1 + 15 < lim'.depth)
    (hnB : 1 ≤ lay.nB) (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (hJT : lay.JT ≤ lay.dX + lay.SP)
    (hKn : ∀ j < lay.nTy, (lay.tys j).nO ≤ Kn)
    (hKk : ∀ j < lay.nTy, 2 ^ ((lay.tys j).ap + (lay.tys j).tp) ≤ SM)
    (hrad : sr2lagRad lay ≤ Rr) (hRrK : Rr ≤ Kc)
    (hOUTL : OUT ≤ LAY) (hFR : FR + sr2lagND lay ≤ OUT) (hPOOL : POOL + numJ ≤ OUT)
    (hmi : 1 ≤ mi) (hSM1 : 1 ≤ SM)
    (hix : ∀ g < (sr2lagGrp φ).length,
      sr2lakrfyGrc φ SM g / SM * (Bi + 1) + sr2lagKK φ g < mi)
    (hgrc : ∀ g < (sr2lagGrp φ).length, sr2lakrfyGrc φ SM g ≤ RI)
    (hGG : (sr2lagGrp φ).length ≤ GG)
    (hRI : RI ≤ Kc) (hcIe : sr2lnkrexDep (sr2lakrfiE SM Bi mi GG) + 5 ≤ Kc)
    (hKq : SM + Bi + mi + GG + RI + 2 + sr2lakrfiN mi GG ≤ Kq)
    (hmenu : menu[sr2lakrfiIe mi GG Bi (sr2lagGrp φ).length (fun g => (sr2lagGTy φ g).1)
      (sr2lagKK φ)]? = some (sr2lagEnt lay M φ))
    (hOUTb : sr2lkrfwEnd OUT numR numJ nP (sr2lakrftF M φ numR π).Φ.length + 6 ≤
      LAY + 37 + 18 * lay.nB) :
    Sr2lakrfdNum (numR := numR) lim' (dp + 1) X lay M SM φ π menu POOL FR LAY
      (LAY + 37 + 18 * lay.nB) M0 M0 M0 Kn SM Rr Kc M0 M0 K OUT Bi mi GG M0 RI
      (LAY + Cc + Kq) := by
  have hwN : ((LAY + Cc + Wd : ℕ) : ℤ) ≤ lim'.word := hw
  have hKc := A.hK
  have hm := A.m100
  have hY2 : (M0 + 2) * (sr2lkrfrM (sr2lakrfyRsA lay SM) + 2) ≤ M0 * Kc + 2 * Kc := by
    have := Nat.mul_le_mul_left (M0 + 2) A.cRr
    nlinarith
  have hAbSum := A.cAbS
  have hWd1 : M0 ≤ Wd := by omega
  have hGB : sr2lakrftGB (LAY + Cc) (lay.nTy * SM + lay.nB + lay.t) ≤ LAY + Cc + Wd := by
    unfold sr2lakrftGB; have := A.R1; have := A.R2; omega
  have hspG : sr2lakrftO (LAY + 37 + 18 * lay.nB) lay + M0 ≤ LAY + Cc := by
    unfold sr2lakrftO sr2lakrftGEnd
    have := A.tnn; have := A.nB; omega
  have hGDle : sr2lakrftGD (LAY + 37 + 18 * lay.nB) numR nP numJ (sr2lagGrp φ).length lay +
      20 * M0 + 100 ≤ LAY + Cc := by
    unfold sr2lakrftGD sr2lakrftTA sr2lakrftE2 sr2lakptEnd2 sr2lakptEnd sr2lakrftO sr2lakrftGEnd
    have := A.tnn; have := A.nB; have := A.nRnP; have := A.nRnJ; have := A.nRnPtG
    have := A.nRnJtG; have := A.nRnPnB; have := A.nRnPdX; have := A.nRnPdZ; have := A.numJ_le
    omega
  refine {
    hd := hdep
    hLS := ?_
    hFS := ?_
    hPS := ?_
    hnB := hnB
    hty := hty
    hJT := hJT
    hKn := hKn
    hKk := hKk
    hrad := hrad
    hDG := ?_
    hDG1 := ?_
    hDG3 := ?_
    hspG := ?_
    hnnB := ?_
    hW1 := ?_
    hW2 := ?_
    hD0 := ?_
    hD1 := ?_
    hD2 := ?_
    hnP := ?_
    hnJ := ?_
    htG := ?_
    hV := ?_
    hW := ?_
    hXb := ?_
    hDK := ?_
    hspY := ?_
    hcells := ?_
    hword := ?_
    hDg := ?_
    hDh := ?_
    hDp := ?_
    hD6 := ?_
    hPW := ?_
    hsp := ?_
    ht := ?_
    h9 := ?_
    hDi := ?_
    hspi := ?_
    hmi := hmi
    hSM1 := hSM1
    hix := hix
    hgrc := hgrc
    hGG := hGG
    hQ := ?_
    hNQ := ?_
    hQW := ?_
    hmenu := hmenu
    hOUT := hOUTb
    }
  · omega
  · omega
  · omega
  · omega
  · have := A.cD; omega
  · have := A.cD3; omega
  · rw [hsp]; omega
  · rw [hsp]; have := A.nnB; omega
  · have : lim'.space + (lay.nTy + 1) * SM + 2 * Rr ≤ LAY + Cc + Wd := by
      rw [hsp]; have := A.c1; omega
    exact (Nat.cast_le.2 this).trans hw
  · rw [hsp]; exact (Nat.cast_le.2 hGB).trans hw
  · have := A.cY0; omega
  · have := A.cY1; omega
  · have := A.cY2; omega
  · rw [hsp]; have := A.nRnP; omega
  · rw [hsp]; have := A.nRnJ; omega
  · rw [hsp]; have := A.tG; omega
  · refine ⟨⟨A.nRnP, A.nRnJ, A.tG, A.tnn⟩, fun g hg => (hgrc g hg).trans (by omega),
      fun x hx => A.Ybf x hx, fun x hx => (A.cKbf x hx).trans hKc,
      fun x hx => (A.cAb.1 x hx).trans hKc, A.cAb.2.trans hKc,
      fun x hx => (A.cY0l.1 x hx).trans hKc, A.cY0l.2.trans hKc,
      fun x hx => (A.cK0.1 x hx).trans hKc, A.cK0.2.trans hKc⟩
  · have hP : Kc ≤ M0 * Kc := Nat.le_mul_of_pos_left _ (by omega)
    have : sr2lakrfyBw (sr2lakrfyRsA lay SM) lim'.space M0 ≤ LAY + Cc + Wd := by
      unfold sr2lakrfyBw; rw [hsp]; omega
    exact (Nat.cast_le.2 this).trans hw
  · exact ⟨fun g hg => A.cKK g hg, A.cAb.2, A.cY0l.2, A.cK0.2, A.cK0.1, A.cAb.1, A.cKbf⟩
  · intro k hk g hg
    have h1 := A.DKb k hk g hg
    have : sr2lakrfyDv (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM) k (sr2lakrfyGrc φ SM g) ^
        sr2lagKK φ g ≤ LAY + Cc + Wd := by omega
    exact (Nat.cast_le.2 this).trans hw
  · rw [hsp]; omega
  · rw [hsp]; have := A.cells; omega
  · have : lim'.space + sr2lakptCWord X numR nP numJ lay ≤ LAY + Cc + Wd := by
      rw [hsp]; have := A.cword; omega
    exact (Nat.cast_le.2 this).trans hw
  · have := A.cEGd; omega
  · have := A.cEHd; omega
  · have := A.cEPhi; omega
  · omega
  · have hP : Kc ≤ M0 * Kc := Nat.le_mul_of_pos_left _ (by omega)
    refine sr2lakrfdH_pw hPWa ?_ ?_ ?_
    · have : lim'.space + 7 * M0 + 2 ≤ LAY + Cc + Wd := by rw [hsp]; omega
      exact (Nat.cast_le.2 this).trans hw
    · have : sr2lakrfhBw (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM) M0 ≤ LAY + Cc + Wd := by
        unfold sr2lakrfhBw
        have := A.cBw; have := A.cM; have := A.cAbS; have := A.cAb.2; omega
      exact (Nat.cast_le.2 this).trans hw
    · have : lim'.space ≤ LAY + Cc + Wd := by rw [hsp]; omega
      exact (Nat.cast_le.2 this).trans hw
  · rw [hsp]
    unfold sr2lakrftPEnd
    have := A.G; have := A.phiL; have := A.nRnP; have := A.nRnJ; omega
  · rw [hsp]; have := A.t; omega
  · omega
  · have := hcIe; omega
  · rw [hsp]; omega
  · omega
  · omega
  · have : LAY + Cc + Kq ≤ LAY + Cc + Wd := by omega
    exact (Nat.cast_le.2 this).trans hw

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lake2_fr` (D): layout facts (`ModSr2LayAffineKindRamFrDoneH4`)

Prefix `sr2lakrfdH`. `t ≤ nB`, `G ≤ nB`, exponential atoms below `sr2lakrfdGZ`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lakrfdH_G_le {lay : Sr2lakLay} (φ : Sr2lakDig lay) :
    (sr2lagGrp φ).length ≤ lay.nB := by
  have := (List.dedup_sublist ((List.range lay.nB).map (sr2lagRef φ))).length_le
  have h2 := (List.mergeSort_perm (((List.range lay.nB).map (sr2lagRef φ)).dedup)
    fun r r' => decide (r.1 < r'.1 ∨ (r.1 = r'.1 ∧ r.2 ≤ r'.2))).length_eq
  unfold sr2lagGrp
  simp only [List.length_map, List.length_range] at this
  omega

theorem sr2lakrfdH_t_le (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)
    (hnB : 1 ≤ (sr2lakLay L n η N es).nB) :
    (sr2lakLay L n η N es).t ≤ (sr2lakLay L n η N es).nB := by
  show max 1 (sr2itRep (sr2lakK L n) (sr2lakBlks L n η N es).length) ≤ _
  have h : sr2itRep (sr2lakK L n) (sr2lakBlks L n η N es).length ≤
      (sr2lakBlks L n η N es).length := Nat.div_le_self _ _
  have h1 : 1 ≤ (sr2lakBlks L n η N es).length := hnB
  exact max_le h1 h

theorem sr2lakrfdH_ex {y c nB NB cc : ℕ} (L : Sr2LaySpec) (η : ℚ) (N : ℕ) (hy : y ≤ c * nB)
    (hnB : nB ≤ sr2lakrfleNBm L η N) (hc : c ≤ 100 * (cc + 1)) :
    2 ^ y ≤ sr2lakrfdGZ cc L η N := by
  unfold sr2lakrfdGZ
  refine Nat.pow_le_pow_right (by norm_num) (hy.trans ?_)
  calc c * nB ≤ 100 * (cc + 1) * nB := Nat.mul_le_mul_right _ hc
    _ ≤ _ := Nat.mul_le_mul_left _ hnB

theorem sr2lakrfdH_Z_pos (cc : ℕ) (L : Sr2LaySpec) (η : ℚ) (N : ℕ) :
    1 ≤ sr2lakrfdGZ cc L η N := Nat.one_le_two_pow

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
# `sr2lake2_fr` (D): the frame sizes (`ModSr2LayAffineKindRamFrDoneH5`)

Prefix `sr2lakrfdH`. `nOut ≤ 1 + (nP + 1) 2^(US + 17 mF)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lakrfdH_nOut {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP : ℕ}
    (π : Fin numJ → Fin nP) :
    (sr2lagPts lay φ π : Sr2lakPts numR numJ nP).nOut ≤
      1 + (nP + 1) * 2 ^ (lay.US + 17 * lay.mF) := by
  show max 1 (sr2lagNInvS lay nP * (sr2lagRepsX φ).card) ≤ _
  have hc : (sr2lagRepsX φ).card ≤ 2 ^ (17 * lay.mF) := by
    have := Finset.card_le_univ (sr2lagRepsX φ)
    rwa [srSites17_card] at this
  have h1 : nP / lay.srcW + 1 ≤ nP + 1 := by
    have := Nat.div_le_self nP lay.srcW
    omega
  have h2 : sr2lagNInvS lay nP * (sr2lagRepsX φ).card ≤ (nP + 1) * 2 ^ (lay.US + 17 * lay.mF) := by
    unfold sr2lagNInvS
    rw [pow_add]
    calc 2 ^ lay.US * (nP / lay.srcW + 1) * (sr2lagRepsX φ).card
        ≤ 2 ^ lay.US * (nP + 1) * 2 ^ (17 * lay.mF) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hc
      _ = _ := by ring
  exact max_le (by omega) (by omega)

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
# `sr2lake2_fr` (D): the point-data word bounds `Sr2lakrfdHPWa` (`ModSr2LayAffineKindRamFrDoneH6`)

Prefix `sr2lakrfdH`. From the entry constant `Dm = sr2lakrfdGDm ent` and bounds on `nOut`, `nRP`,
`nMP`: every non-word field of `Sr2lakrftPW` is at most `Y`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lakrfdH_pwa {ent : List IncFactor × ℕ} {t : ℕ} {loc : Sr2lakLoc}
    {numR numJ nP : ℕ} {D : Sr2lakPts numR numJ nP} {π : Fin numJ → Fin nP}
    {TD : List ℕ} {NC : ℕ} {grc : ℕ → ℕ} {Y K : ℕ}
    (hkk : ∀ g < (sr2lnkfUs ent).length, loc.kk g ≤ K)
    (hrc : ∀ g < (sr2lnkfUs ent).length, grc g ≤ Y) (hNC : NC ≤ Y)
    (hTDb : ∀ x ∈ TD, x ≤ Y) (hTDl : TD.length ≤ Y) (hKY : K + 1 ≤ Y)
    (h1 : sr2lakrfdGDm ent ≤ Y) (h2 : sr2lakrfdGDm ent ^ t ≤ Y)
    (h3 : D.nOut * sr2lakrfdGDm ent ^ t ≤ Y) (h4 : sr2lakrfdGDm ent ^ t * sr2lakrfdGDm ent ^ t ≤ Y)
    (hRP : D.nRP ≤ sr2lakrfdGDm ent ^ t) (hMP : D.nMP ≤ sr2lakrfdGDm ent ^ t)
    (h5 : t + 1 ≤ Y) (h6 : D.nOut ≤ Y) (h7 : sr2lakrfdGDm ent * sr2lakrfdGDm ent *
      sr2lakrfdGDm ent ≤ Y) :
    Sr2lakrfdHPWa ent t loc D π TD NC grc Y K := by
  set Dm := sr2lakrfdGDm ent with hDm
  have hp : ∀ X < 6, (sr2lakrfhDimL ent X).prod ≤ Dm := fun X hX => sr2lakrfdG_dim_prod hX
  have hpt : ∀ X < 6, (sr2lakrfhDimL ent X).prod ^ t ≤ Dm ^ t := fun X hX =>
    Nat.pow_le_pow_left (hp X hX) t
  have hA : (sr2lnkfA ent).prod ^ t ≤ Dm ^ t := by
    rw [← sr2lakrfh_dimL_A]; exact hpt 3 (by norm_num)
  have hB : (sr2lnkfB ent).prod ^ t ≤ Dm ^ t := by
    rw [← sr2lakrfh_dimL_B]; exact hpt 4 (by norm_num)
  have hC : (sr2lnkfC ent).prod ^ t ≤ Dm ^ t := by
    rw [← sr2lakrfh_dimL_C]; exact hpt 5 (by norm_num)
  have hPhi : (sr2lakfFrame ent t loc D π).Φ.length ≤ Y :=
    (sr2lakrfdG_phi_len (e := ent) _).trans h1
  refine ⟨(sr2lakrfdG_us_len ent).trans h1, hrc, hkk, hKY, hNC, hTDb, hTDl, ?_, ?_, hPhi, ?_, ?_, ?_⟩
  · intro g hg X hX
    exact (sr2lakrfdG_dim_get hX g).trans h1
  · refine ⟨fun X hX => (hp X hX).trans h1, (hpt 3 (by norm_num)).trans h2,
      (hpt 4 (by norm_num)).trans h2, (hpt 5 (by norm_num)).trans h2, ?_, h5, h6, ?_, ?_⟩
    · intro x hx
      simp only [sr2lakrfhHdL, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hp 0 (by norm_num)).trans h1
      · exact (hp 1 (by norm_num)).trans h1
      · exact (hp 2 (by norm_num)).trans h1
      · exact (hp 3 (by norm_num)).trans h1
      · exact (hp 4 (by norm_num)).trans h1
      · exact (hp 5 (by norm_num)).trans h1
      · exact (Nat.mul_le_mul_left _ (hpt 3 (by norm_num))).trans h3
      · exact (Nat.mul_le_mul hRP (hpt 5 (by norm_num))).trans h4
      · exact (Nat.mul_le_mul hMP (hpt 4 (by norm_num))).trans h4
      · have e3 := hp 3 (by norm_num); have e4 := hp 4 (by norm_num); have e5 := hp 5 (by norm_num)
        exact (Nat.mul_le_mul (Nat.mul_le_mul e3 e4) e5).trans h7
    · exact hRP.trans h2
    · exact hMP.trans h2
  · show D.nOut * (sr2lnkfA ent).prod ^ t ≤ Y
    exact (Nat.mul_le_mul_left _ hA).trans h3
  · show D.nRP * (sr2lnkfC ent).prod ^ t ≤ Y
    exact (Nat.mul_le_mul hRP hC).trans h4
  · show D.nMP * (sr2lnkfB ent).prod ^ t ≤ Y
    exact (Nat.mul_le_mul hMP hB).trans h4

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lake2_fr` (D): the table values are constants (`ModSr2LayAffineKindRamFrDoneH7`)

Prefix `sr2lakrfdH`. `Ybf ≤ ΣY`, `Kbf ≤ ΣK` (sums over the types of the layout).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The type-level bound of the local names. -/
def sr2lakrfdHSY (lay : Sr2lakLay) : ℕ := ∑ j ∈ range lay.nTy, 2 ^ (17 * (lay.tys j).nO)

/-- The type-level bound of the local keys. -/
def sr2lakrfdHSK (lay : Sr2lakLay) : ℕ :=
  ∑ j ∈ range lay.nTy, 2 ^ (lay.tys j).oS * 2 ^ (lay.tys j).ap * 17 ^ (lay.tys j).nJ

theorem sr2lakrfdH_Ybf {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (hnB : 1 ≤ lay.nB) (nP idx : ℕ) :
    sr2lakrfyYbf lay φ nP idx ≤ sr2lakrfdHSY lay := by
  unfold sr2lakrfyYbf sr2lakptY
  set β := idx % lay.nB with hβ
  have hb : β < lay.nB := Nat.mod_lt _ (by omega)
  split_ifs with hd
  · exact Nat.zero_le _
  · have h1 : sr2lagLName (lay := lay) β
        (sr2lagBlkW (sr2lagCB φ (sr2lagU φ (idx / lay.nB / nP) (idx / lay.nB % nP))
          (sr2lagV φ (idx / lay.nB / nP) (idx / lay.nB % nP))) β) ≤
        2 ^ (17 * (lay.ty β).nO) := by
      unfold sr2lagLName
      refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
      refine (Finset.card_image_le).trans ?_
      rw [Finset.card_univ, srSites17_card]
    refine h1.trans ?_
    unfold sr2lakrfdHSY Sr2lakLay.ty
    exact single_le_sum (f := fun j => 2 ^ (17 * (lay.tys j).nO)) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (hty β hb))

theorem sr2lakrfdH_Kbf {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (hnB : 1 ≤ lay.nB) (nP idx : ℕ) :
    sr2lakrfyKbf lay φ nP idx ≤ sr2lakrfdHSK lay := by
  unfold sr2lakrfyKbf sr2lakptK
  set β := idx % lay.nB with hβ
  have hb : β < lay.nB := Nat.mod_lt _ (by omega)
  split_ifs with hd
  · exact Nat.zero_le _
  · have h1 := sr2lgpi_keyB_lt φ (idx / lay.nB / nP) (idx / lay.nB % nP) β
    refine h1.le.trans ?_
    unfold sr2lakrfdHSK sr2lagKW Sr2lakLay.ty
    exact single_le_sum (f := fun j => 2 ^ (lay.tys j).oS * 2 ^ (lay.tys j).ap * 17 ^ (lay.tys j).nJ)
      (fun _ _ => Nat.zero_le _) (mem_range.2 (hty β hb))

end APSPResearch.Modular.SharedRows

end
end

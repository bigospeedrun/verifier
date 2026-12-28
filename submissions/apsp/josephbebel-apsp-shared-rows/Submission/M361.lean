module

public import Submission.M10
public import Submission.M138
public import Submission.M142
public import Submission.M147
import all Submission.M147
public import Submission.M160
public import Submission.M165
public import Submission.M167
public meta import Submission.M3
public import Submission.M348
public import Submission.M357
public import Submission.M360
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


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
# W16(a) affine kind RAM, point data: the `MPRE` pieces (`ModSr2LayAffineKindRamFrPtsPtMa`)

Prefix `sr2lakptPM`. Block-level expressions of the `MPRE` fill: the block record address, type,
the dense key radix `KW β`, and the dense-block key. Environment layout of the fill expression
(`[nc, OUT, PB, CTX, c]` then): `5 j, 6 LAY, 7 nP, 8 POOL, 9 a, 10 2^(US+OS+FS), 11 a/…, 12 labS,
13 ls, 14 17^SP, 15 2^RL, 16 lsp, 17 r, 18 DKW, 19 DKey, 20 JT, 21 dX, 22 FR+OffT, 23 CXP+r·dX,
24 MT, 25 Menc`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

section Defs

variable (lay : Sr2lakLay)

/-- The block record address of the block at slot `s` (`LAY` at slot `6`). -/
def sr2lakptPMBlk (s : ℕ) : Sr2lnkrexE := add (v 6) (add (c 28) (mul (c 18) (v s)))

/-- The type of the block at slot `s`. -/
def sr2lakptPMTy (s : ℕ) : Sr2lnkrexE := ld (sr2lakptPMBlk s)

/-- The dense key radix of the block at slot `s` (`1` at non-dense blocks). -/
def sr2lakptPMKW (s : ℕ) : Sr2lnkrexE :=
  Sr2lnkrexE.eq (tab (sr2lakptTab lay sr2lakptKbDn) (sr2lakptPMTy s)) (c 1)
    (mul (mul (pow2 (tab (sr2lakptTab lay (·.oS)) (sr2lakptPMTy s)))
      (pow2 (tab (sr2lakptTab lay (·.ap)) (sr2lakptPMTy s))))
      (sr2lakptKbP (tab (sr2lakptTab lay (·.nJ)) (sr2lakptPMTy s)))) (c 1)

/-- The omitted-source part of the key of the block at slot `s` (env length `25`). -/
def sr2lakptPMOSB (s : ℕ) : Sr2lnkrexE :=
  sr2lnkrexmLmd 25 (sr2lnkrexmLdiv 25 (sr2lnkrexmLdiv 25 (v 9) (pow2 (ld (add (v 6) (c 21)))))
    (pow2 (ld (add (sr2lakptPMBlk s) (c 13))))) (pow2 (tab (sr2lakptTab lay (·.oS)) (sr2lakptPMTy s)))

/-- The `a_proj` part of the key of the block at slot `s` (env length `25`). -/
def sr2lakptPMAPB (s : ℕ) : Sr2lnkrexE :=
  sr2lnkrexmLmd 25 (sr2lnkrexmLdiv 25 (sr2lnkrexmLdiv 25 (v 13) (mul (v 15) (v 14)))
    (pow2 (ld (add (sr2lakptPMBlk s) (c 5))))) (pow2 (tab (sr2lakptTab lay (·.ap)) (sr2lakptPMTy s)))

/-- **The key of the block at slot `s`** (env length `25`: `9 a, 13 ls, 14, 15, 16 lsp, 20 oJ, 21 dX,
22 TB, 23 XB, 24 MT`). -/
def sr2lakptPMKeyE (s : ℕ) : Sr2lnkrexE :=
  add (mul (add (mul (sr2lakptPMOSB lay s) (pow2 (tab (sr2lakptTab lay (·.ap)) (sr2lakptPMTy s))))
      (sr2lakptPMAPB lay s)) (sr2lakptKbP (tab (sr2lakptTab lay (·.nJ)) (sr2lakptPMTy s))))
    (red .sum (tab (sr2lakptTab lay (·.nJ)) (sr2lakptPMTy s)) (c 0)
      (mul sr2lakptKbJE (sr2lakptKbP (v 25))))

/-- The body of the dense-key sum over blocks (loop var at slot `19`, env length `20` on entry;
`kC` is the cell of `CXP`). -/
def sr2lakptPMDKB (kC : ℕ) : Sr2lnkrexE :=
  lett (ld (add (sr2lakptPMBlk 19) (c 4))) <|
  lett (ld (add (v 6) (c 1))) <|
  lett (add (ld (add (v 3) (c 3))) (ld (add (v 6) (c 13)))) <|
  lett (add (ld (add (v 3) (c kC))) (mul (v 17) (v 21))) <|
  lett (ld (add (v 3) (c 7))) <|
  mul (red .prod (v 19) (c 1) (sr2lakptPMKW lay 25))
    (Sr2lnkrexE.eq (tab (sr2lakptTab lay sr2lakptKbDn) (sr2lakptPMTy 19)) (c 1)
      (sr2lakptPMKeyE lay 19) (c 0))

/-- The time of one summand of the dense key. -/
def sr2lakptPMTdk (X Xc dX n : ℕ) : ℕ :=
  sr2lnkrexmLdT X X * 6 + 40000 + 3000 * Xc + Xc * (sr2lakptKbTc X dX n + 50) +
    Xc * (1000 + 200 * Xc)

/-- The number of uncovered mixed digits `NU = dX + SP − JT` (env length `25`). -/
def sr2lakptPMNU : Sr2lnkrexE := sub (add (v 21) (ld (add (v 6) (c 4)))) (v 20)

/-- The encoded uncovered mixed digits (env length `25`). -/
def sr2lakptPMMenc : Sr2lnkrexE :=
  red .sum sr2lakptPMNU (c 0) (mul sr2lakptKbJE (sr2lakptKbP (v 25)))

/-- The tail of the `MPRE` expression after the key prelude (env length `17`). -/
def sr2lakptPMRest (kC : ℕ) : Sr2lnkrexE :=
  lett (add (mul (ld (v 3)) (v 7)) (v 9)) <|
  lett (red .prod (ld (add (v 6) (c 0))) (c 1) (sr2lakptPMKW lay 18)) <|
  lett (red .sum (ld (add (v 6) (c 0))) (c 0) (sr2lakptPMDKB lay kC)) <|
  lett (ld (add (v 6) (c 27))) <|
  lett (ld (add (v 6) (c 1))) <|
  lett (add (ld (add (v 3) (c 3))) (ld (add (v 6) (c 13)))) <|
  lett (add (ld (add (v 3) (c kC))) (mul (v 17) (v 21))) <|
  lett (ld (add (v 3) (c 7))) <|
  lett sr2lakptPMMenc <|
  add (mul (sr2lnkrexmLdiv 26 (v 5) (v 7)) (mul (mul (v 15) (sr2lakptKbP sr2lakptPMNU)) (v 18)))
    (add (mul (add (mul (sr2lnkrexmLmd 26 (v 13) (v 15)) (sr2lakptKbP sr2lakptPMNU)) (v 25)) (v 18))
      (v 19))

/-- **The `MPRE` expression** (env `[nc, OUT, PB, CTX, c]`). -/
def sr2lakptPME (kC : ℕ) : Sr2lnkrexE :=
  lett (ld (add (v 3) (c 1))) <|
  lett (ld (add (v 3) (c 2))) <|
  lett (ld (add (v 3) (c 18))) <|
  lett (ld (add (v 3) (c 15))) <|
  lett (ld (add (v 8) (v 5))) <|
  lett (pow2 (add (add (ld (add (v 6) (c 21))) (ld (add (v 6) (c 22)))) (ld (add (v 6) (c 23))))) <|
  lett (sr2lnkrexmLdiv 11 (v 9) (v 10)) <|
  lett (ld (add (v 6) (c 18))) <|
  lett (Sr2lnkrexE.lt (v 12) (c 1) (v 11) (sr2lnkrexmLmd 13 (v 11) (v 12))) <|
  lett (sr2lakptKbP (ld (add (v 6) (c 4)))) <|
  lett (pow2 (ld (add (v 6) (c 5)))) <|
  lett (sr2lnkrexmLmd 16 (sr2lnkrexmLdiv 16 (v 13) (v 15)) (v 14)) <| sr2lakptPMRest lay kC

end Defs

set_option maxRecDepth 100000 in
set_option maxRecDepth 20000 in
theorem sr2lakptPM_dep (lay : Sr2lakLay) (kC : ℕ) : 5 + sr2lnkrexDep (sr2lakptPME lay kC) ≤ 60 := by
  simp only [sr2lakptPME, sr2lakptPMRest, sr2lakptPMDKB, sr2lakptPMKW, sr2lakptPMKeyE, sr2lakptPMOSB,
    sr2lakptPMAPB, sr2lakptPMTy, sr2lakptPMBlk, sr2lakptPMMenc, sr2lakptPMNU, sr2lakptKbJE,
    sr2lakptKbS, sr2lakptKbP, sr2lnkrexmLmd, sr2lnkrexmLdiv, sr2lnkrexDep]
  decide  -- closed after unfolding (CONSOL)

section Val

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lakptPM_blk {env : List ℕ} {s β LAY X : ℕ} (hs : s < env.length)
    (hsβ : env.getD s 0 = β) (h6 : 6 < env.length) (h6v : env.getD 6 0 = LAY) (hLX : LAY ≤ S)
    (hβX : β ≤ X) (hW : ((S + 64 * X + 400 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptPMBlk s) env (LAY + (28 + 18 * β)) 120 := by
  have hWn : ∀ x : ℕ, x ≤ S + 64 * X + 400 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have G := Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) h6 h6v
    (hWn _ (by omega)))
    (Sr2lnkrexG.add (Sr2lnkrexG.c (n := 28) (hWn _ (by omega)))
      (Sr2lnkrexG.mul (Sr2lnkrexG.c (n := 18) (hWn _ (by omega)))
        (Sr2lnkrexG.vat hs hsβ (hWn _ (by omega))) (hWn _ (by omega))) (hWn _ (by omega)))
    (hWn _ (by omega))
  exact G.mono (by omega)

theorem sr2lakptPM_ty {lay : Sr2lakLay} {env : List ℕ} {s β LAY X : ℕ} (hs : s < env.length)
    (hsβ : env.getD s 0 = β) (h6 : 6 < env.length) (h6v : env.getD 6 0 = LAY) (hLX : LAY ≤ S)
    (hβX : β ≤ X) (hβ : β < lay.nB) (hlay : Seg ν LAY (sr2lakqLay lay))
    (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S) (hτX : lay.blkTy β ≤ X)
    (hW : ((S + 64 * X + 400 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptPMTy s) env (lay.blkTy β) 135 := by
  have hWn : ∀ x : ℕ, x ≤ S + 64 * X + 400 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have rB0 : ν (LAY + (28 + 18 * β)) = (lay.blkTy β : ℤ) := by
    have := sr2lakqk_seg_blk hlay hβ (e := 0) (by norm_num)
    simpa [sr2lakqBlk] using this
  have hb := sr2lakptPM_blk (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hs hsβ h6 h6v hLX hβX hW
  exact (Sr2lnkrexG.ldv (x := LAY + (28 + 18 * β)) hb (by omega) (Or.inl (by omega)) rB0
    (hWn _ (by omega))).mono (by omega)

/-- The per-type table read at the block type of slot `s`. -/
theorem sr2lakptPM_tab {lay : Sr2lakLay} {env : List ℕ} {s β LAY X : ℕ} (hs : s < env.length)
    (hsβ : env.getD s 0 = β) (h6 : 6 < env.length) (h6v : env.getD 6 0 = LAY) (hLX : LAY ≤ S)
    (hβX : β ≤ X) (hβ : β < lay.nB) (hlay : Seg ν LAY (sr2lakqLay lay))
    (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S) (hτT : lay.blkTy β < lay.nTy)
    (hKX : sr2lakptKbK lay ≤ X) (hW : ((S + 64 * X + 400 : ℕ) : ℤ) ≤ W)
    (f : Sr2lakTy → ℕ) (hf : ∀ τ, f τ ≤ τ.oS + τ.ap + τ.nJ + 1) :
    Sr2lnkrexG W S PB D ν (tab (sr2lakptTab lay f) (sr2lakptPMTy s)) env (f (lay.ty β))
      (135 + 15 * (lay.nTy + 1)) := by
  have hnT : lay.nTy ≤ X := by unfold sr2lakptKbK at hKX; omega
  have hG := sr2lakptPM_ty (lay := lay) (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hs hsβ h6 h6v
    hLX hβX hβ hlay hLP hPS (by omega) hW
  have hWn : ∀ x : ℕ, x ≤ S + 64 * X + 400 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have h := Sr2lnkrexG.tab hG
    (fun y hy => hWn _ (by have := sr2lakptKb_K lay f hf y hy; omega))
    (by rw [sr2lakpt_tab_len]; exact hWn _ (by omega))
  rw [sr2lakpt_tab_get lay f hτT, sr2lakpt_tab_len] at h
  exact h

/-- The dense key radix of the block at slot `s`. -/
theorem sr2lakptPM_kw {lay : Sr2lakLay} {env : List ℕ} {s β LAY X Xc : ℕ} (hs : s < env.length)
    (hsβ : env.getD s 0 = β) (h6 : 6 < env.length) (h6v : env.getD 6 0 = LAY) (hLX : LAY ≤ S)
    (hβX : β ≤ X) (hβ : β < lay.nB) (hlay : Seg ν LAY (sr2lakqLay lay))
    (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S) (hτT : lay.blkTy β < lay.nTy)
    (hKXc : sr2lakptKbK lay ≤ Xc) (hXc : Xc ≤ X) (hX : 1 ≤ X)
    (hpo : 2 ^ (lay.ty β).oS ≤ X) (hpa : 2 ^ (lay.ty β).ap ≤ X) (hnJ : 17 ^ (lay.ty β).nJ ≤ X)
    (hKW : sr2lagKW (lay := lay) β ≤ X) (heo : (lay.ty β).oS ≤ Xc) (hea : (lay.ty β).ap ≤ Xc) (hen : (lay.ty β).nJ ≤ Xc)
    (hW : ((S + 64 * X + 400 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptPMKW lay s) env
      (if (lay.ty β).dense then sr2lagKW (lay := lay) β else 1) (900 + 200 * Xc) := by
  have hKX := le_trans hKXc hXc
  have hnT : lay.nTy ≤ Xc := by unfold sr2lakptKbK at hKXc; omega
  have hWn : ∀ x : ℕ, x ≤ S + 64 * X + 400 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hW2 : ((2 * X + 1 : ℕ) : ℤ) ≤ W := hWn _ (by omega)
  have tg : ∀ (f : Sr2lakTy → ℕ), (∀ τ, f τ ≤ τ.oS + τ.ap + τ.nJ + 1) →
      Sr2lnkrexG W S PB D ν (tab (sr2lakptTab lay f) (sr2lakptPMTy s)) env (f (lay.ty β))
        (135 + 15 * (lay.nTy + 1)) := fun f hf =>
    sr2lakptPM_tab (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hs hsβ h6 h6v hLX hβX hβ hlay hLP
      hPS hτT hKX hW f hf
  have hDn : ∀ τ : Sr2lakTy, sr2lakptKbDn τ ≤ τ.oS + τ.ap + τ.nJ + 1 := fun τ => by
    unfold sr2lakptKbDn; split_ifs <;> omega
  have Gd := tg sr2lakptKbDn hDn
  have Go := sr2lakptKbB_pow2 (X := X) (Xc := Xc) (tg (·.oS) (fun τ => by show τ.oS ≤ _; omega)) heo hpo hW2
  have Ga := sr2lakptKbB_pow2 (X := X) (Xc := Xc) (tg (·.ap) (fun τ => by show τ.ap ≤ _; omega)) hea hpa hW2
  have Gn := sr2lakptKb_p17 (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (tg (·.nJ) (fun τ => by show τ.nJ ≤ _; omega))
    (hWn _ (by have := Nat.lt_pow_self (show 1 < 17 by norm_num) (n := (lay.ty β).nJ); omega))
  have hp1 : 0 < 2 ^ (lay.ty β).oS := by positivity
  have hp2 : 0 < 2 ^ (lay.ty β).ap := by positivity
  have hp3 : 0 < 17 ^ (lay.ty β).nJ := by positivity
  have hK1 : 2 ^ (lay.ty β).oS * 2 ^ (lay.ty β).ap ≤ X := by
    unfold sr2lagKW at hKW
    exact le_trans (Nat.le_mul_of_pos_right _ hp3) hKW
  have Gm1 := Sr2lnkrexG.mul Go Ga (hWn _ (by omega))
  have Gm2 := Sr2lnkrexG.mul Gm1 Gn (hWn _ (by unfold sr2lagKW at hKW; omega))
  have Ge := Sr2lnkrexG.eq (p := mul _ _) (q := c 1) (vp := 2 ^ (lay.ty β).oS * 2 ^ (lay.ty β).ap *
    17 ^ (lay.ty β).nJ) (vq := 1) (tp := _) (tq := 10) Gd
    (Sr2lnkrexG.c (n := 1) (hWn _ (by omega)) (env := env)) (fun _ => Gm2)
    (fun _ => Sr2lnkrexG.c (n := 1) (hWn _ (by omega)))
  have hv : (if sr2lakptKbDn (lay.ty β) = 1 then 2 ^ (lay.ty β).oS * 2 ^ (lay.ty β).ap *
      17 ^ (lay.ty β).nJ else 1) = if (lay.ty β).dense then sr2lagKW (lay := lay) β else 1 := by
    unfold sr2lakptKbDn sr2lagKW
    by_cases hd : (lay.ty β).dense <;> simp [hd]
  rw [hv] at Ge
  refine Ge.mono ?_
  have hlt : (lay.ty β).nJ < 17 ^ (lay.ty β).nJ := Nat.lt_pow_self (by norm_num)
  omega

theorem sr2lakptPM_g {e : List ℕ} {x k y : ℕ} (hk : k < e.length) (h : e.getD k 0 = y) :
    (e ++ [x]).getD k 0 = y := by
  rw [List.getD_append _ _ _ _ hk]; exact h

theorem sr2lakptPM_p2 {env : List ℕ} {k o b z X Xc : ℕ} (hk : k < env.length)
    (hb : env.getD k 0 = b) (hν : ν (b + o) = (z : ℤ)) (hP : b + o < PB) (hPS : PB ≤ S)
    (hSW : (S : ℤ) ≤ W) (hze : z ≤ Xc) (hz : 2 ^ z ≤ X) (hW2 : ((2 * X + 1 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (pow2 (ld (add (v k) (c o)))) env (2 ^ z) (60 + 50 + 30 * Xc) := by
  have hz' : z < 2 ^ z := Nat.lt_two_pow_self
  exact sr2lakptKbB_pow2 (X := X) (Xc := Xc) (sr2lakptKb_rd hk hb hν hP hPS hSW
    (le_trans (by exact_mod_cast (by omega : z ≤ 2 * X + 1)) hW2)) hze hz hW2

/-- `2^(record entry)` of the block at slot `s`. -/
theorem sr2lakptPM_p2b {env : List ℕ} {s β LAY o z X Xc : ℕ} (hs : s < env.length)
    (hsβ : env.getD s 0 = β) (h6 : 6 < env.length) (h6v : env.getD 6 0 = LAY) (hLX : LAY ≤ S)
    (hβX : β ≤ X) (hν : ν (LAY + (28 + 18 * β) + o) = (z : ℤ)) (hP : LAY + (28 + 18 * β) + o < PB)
    (hPS : PB ≤ S) (hze : z ≤ Xc) (hz : 2 ^ z ≤ X) (hXc : Xc ≤ X) (hW : ((S + 64 * X + 400 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (pow2 (ld (add (sr2lakptPMBlk s) (c o)))) env (2 ^ z) (500 + 30 * Xc) := by
  have hWn : ∀ x : ℕ, x ≤ S + 64 * X + 400 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hW2 : ((2 * X + 1 : ℕ) : ℤ) ≤ W := hWn _ (by omega)
  have hz' : z < 2 ^ z := Nat.lt_two_pow_self
  have hb := sr2lakptPM_blk (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hs hsβ h6 h6v hLX hβX hW
  have hA := Sr2lnkrexG.add hb (Sr2lnkrexG.c (n := o) (hWn _ (by omega)) (env := env))
    (hWn _ (by omega))
  have hL := Sr2lnkrexG.ldv (x := LAY + (28 + 18 * β) + o) hA (by omega) (Or.inl hP) hν
    (hWn _ (by omega))
  exact (sr2lakptKbB_pow2 (X := X) (Xc := Xc) hL hze hz hW2).mono (by omega)

theorem sr2lakptPM_osb {lay : Sr2lakLay} {e : List ℕ} {s β LAY a X Xc : ℕ} (hl : e.length = 25)
    (hs : s < 25) (hsβ : e.getD s 0 = β) (h6v : e.getD 6 0 = LAY) (h9 : e.getD 9 0 = a)
    (hLX : LAY ≤ S) (hXa : a ≤ X) (hβX : β ≤ X) (hβ : β < lay.nB)
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S)
    (hτT : lay.blkTy β < lay.nTy) (hKXc : sr2lakptKbK lay ≤ Xc) (hXc : Xc ≤ X) (hX : 1 ≤ X)
    (hpUS : 2 ^ lay.US ≤ X) (hpoS : 2 ^ lay.off (·.oS) β ≤ X) (hpoS' : 2 ^ (lay.ty β).oS ≤ X)
    (heUS : lay.US ≤ Xc) (heoS : lay.off (·.oS) β ≤ Xc) (heoS' : (lay.ty β).oS ≤ Xc)
    (hW : ((S + 64 * X + 400 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptPMOSB lay s) e
      (a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β % 2 ^ (lay.ty β).oS)
      (sr2lnkrexmLdT X X * 3 + 3000 + 400 * Xc) := by
  have hKX := le_trans hKXc hXc
  have hWn : ∀ x : ℕ, x ≤ S + 64 * X + 400 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hW32 : ((32 * X + 64 : ℕ) : ℤ) ≤ W := hWn _ (by omega)
  have hW2 : ((2 * X + 1 : ℕ) : ℤ) ≤ W := hWn _ (by omega)
  have hSW : (S : ℤ) ≤ W := hWn _ (by omega)
  have rH : ∀ e < 28, ν (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) := fun e he =>
    sr2lakqk_seg_hdr hlay he
  have rB : ∀ e < 18, ν (LAY + (28 + 18 * β) + e) = (((sr2lakqBlk lay β).getD e 0 : ℕ) : ℤ) :=
    fun e he => by rw [show LAY + (28 + 18 * β) + e = LAY + (28 + 18 * β + e) by omega]
                   exact sr2lakqk_seg_blk hlay hβ he
  have hp5 : 0 < 2 ^ lay.US := by positivity
  have hp6 : 0 < 2 ^ lay.off (·.oS) β := by positivity
  have hp7 : 0 < 2 ^ (lay.ty β).oS := by positivity
  have hvt : ∀ (k y : ℕ), k < 25 → e.getD k 0 = y → y ≤ X →
      Sr2lnkrexG W S PB D ν (v k) e y 15 := fun k y hk hy hyX =>
    Sr2lnkrexG.vat (by omega) hy (hWn _ (by omega))
  have G1 := sr2lakptKbB_ldiv (X := X) (ℓ := 25) hl (hvt 9 a (by omega) h9 hXa)
    (sr2lakptPM_p2 (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e ++ [a]) (k := 6)
      (o := 21) (b := LAY) (z := lay.US) (by simp [hl]) (sr2lakptPM_g (by omega) h6v)
      (by rw [rH 21 (by norm_num)]; rfl) (by omega) hPS hSW heUS hpUS hW2)
    (by omega) hXa hpUS hW32
  have hq1 : a / 2 ^ lay.US ≤ X := le_trans (Nat.div_le_self _ _) hXa
  have G2 := sr2lakptKbB_ldiv (X := X) (ℓ := 25) hl G1
    (sr2lakptPM_p2b (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e ++ [a / 2 ^ lay.US])
      (s := s) (β := β) (LAY := LAY) (o := 13) (z := lay.off (·.oS) β) (X := X) (Xc := Xc)
      (by simp [hl]; omega) (sr2lakptPM_g (by omega) hsβ) (by simp [hl]) (sr2lakptPM_g (by omega) h6v)
      hLX hβX (by rw [rB 13 (by norm_num)]; rfl) (by omega) hPS heoS hpoS hXc hW)
    (by omega) hq1 hpoS hW32
  have hq2 : a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β ≤ X := le_trans (Nat.div_le_self _ _) hq1
  have T3 := sr2lakptPM_tab (lay := lay) (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := e ++ [a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β]) (s := s) (β := β) (LAY := LAY) (X := X)
    (by simp [hl]; omega) (sr2lakptPM_g (by omega) hsβ) (by simp [hl]) (sr2lakptPM_g (by omega) h6v)
    hLX hβX hβ hlay hLP hPS hτT hKX hW (·.oS) (fun τ => by show τ.oS ≤ _; omega)
  have G3 := sr2lakptKbB_pow2 (X := X) (Xc := Xc) T3 heoS' hpoS' hW2
  have G := sr2lakptKbB_lmd (X := X) (ℓ := 25) hl G2 G3 (by omega) hq2 hpoS' hW32
  refine G.mono ?_
  have hnT : lay.nTy ≤ Xc := by unfold sr2lakptKbK at hKXc; omega
  omega

theorem sr2lakptPM_apb {lay : Sr2lakLay} {e : List ℕ} {s β LAY ls X Xc : ℕ} (hl : e.length = 25)
    (hs : s < 25) (hsβ : e.getD s 0 = β) (h6v : e.getD 6 0 = LAY) (h13 : e.getD 13 0 = ls)
    (h14 : e.getD 14 0 = 17 ^ lay.SP) (h15 : e.getD 15 0 = 2 ^ lay.RL)
    (hLX : LAY ≤ S) (hlsX : ls ≤ X) (hβX : β ≤ X) (hβ : β < lay.nB)
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S)
    (hτT : lay.blkTy β < lay.nTy) (hKXc : sr2lakptKbK lay ≤ Xc) (hXc : Xc ≤ X) (hX : 1 ≤ X)
    (hp14 : 17 ^ lay.SP ≤ X) (hp15 : 2 ^ lay.RL ≤ X) (hpm : 2 ^ lay.RL * 17 ^ lay.SP ≤ X)
    (hpoa : 2 ^ lay.off (·.ap) β ≤ X) (hpap : 2 ^ (lay.ty β).ap ≤ X)
    (heoa : lay.off (·.ap) β ≤ Xc) (heap : (lay.ty β).ap ≤ Xc)
    (hW : ((S + 64 * X + 400 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptPMAPB lay s) e
      (ls / (2 ^ lay.RL * 17 ^ lay.SP) / 2 ^ lay.off (·.ap) β % 2 ^ (lay.ty β).ap)
      (sr2lnkrexmLdT X X * 3 + 3000 + 400 * Xc) := by
  have hKX := le_trans hKXc hXc
  have hWn : ∀ x : ℕ, x ≤ S + 64 * X + 400 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hW32 : ((32 * X + 64 : ℕ) : ℤ) ≤ W := hWn _ (by omega)
  have hW2 : ((2 * X + 1 : ℕ) : ℤ) ≤ W := hWn _ (by omega)
  have rB : ∀ e < 18, ν (LAY + (28 + 18 * β) + e) = (((sr2lakqBlk lay β).getD e 0 : ℕ) : ℤ) :=
    fun e he => by rw [show LAY + (28 + 18 * β) + e = LAY + (28 + 18 * β + e) by omega]
                   exact sr2lakqk_seg_blk hlay hβ he
  have hp1 : 0 < 2 ^ lay.RL := by positivity
  have hp2 : 0 < 17 ^ lay.SP := by positivity
  have hp3 : 0 < 2 ^ lay.RL * 17 ^ lay.SP := by positivity
  have hp6 : 0 < 2 ^ lay.off (·.ap) β := by positivity
  have hp7 : 0 < 2 ^ (lay.ty β).ap := by positivity
  have hvt : ∀ (k y : ℕ), k < 25 → e.getD k 0 = y → y ≤ X →
      Sr2lnkrexG W S PB D ν (v k) e y 15 := fun k y hk hy hyX =>
    Sr2lnkrexG.vat (by omega) hy (hWn _ (by omega))
  have M1 := Sr2lnkrexG.mul (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e ++ [ls])
    (Sr2lnkrexG.vat (by simp [hl]) (sr2lakptPM_g (by omega) h15) (hWn _ (by omega)))
    (Sr2lnkrexG.vat (by simp [hl]) (sr2lakptPM_g (by omega) h14) (hWn _ (by omega)))
    (hWn _ (by omega))
  have G1 := sr2lakptKbB_ldiv (X := X) (ℓ := 25) hl (hvt 13 ls (by omega) h13 hlsX) M1
    (by omega) hlsX hpm hW32
  have hr1 : ls / (2 ^ lay.RL * 17 ^ lay.SP) ≤ X := le_trans (Nat.div_le_self _ _) hlsX
  have G2 := sr2lakptKbB_ldiv (X := X) (ℓ := 25) hl G1
    (sr2lakptPM_p2b (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := e ++ [ls / (2 ^ lay.RL * 17 ^ lay.SP)])
      (s := s) (β := β) (LAY := LAY) (o := 5) (z := lay.off (·.ap) β) (X := X) (Xc := Xc)
      (by simp [hl]; omega) (sr2lakptPM_g (by omega) hsβ) (by simp [hl]) (sr2lakptPM_g (by omega) h6v)
      hLX hβX (by rw [rB 5 (by norm_num)]; rfl) (by omega) hPS heoa hpoa hXc hW)
    (by omega) hr1 hpoa hW32
  have hr2 : ls / (2 ^ lay.RL * 17 ^ lay.SP) / 2 ^ lay.off (·.ap) β ≤ X :=
    le_trans (Nat.div_le_self _ _) hr1
  have T3 := sr2lakptPM_tab (lay := lay) (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := e ++ [ls / (2 ^ lay.RL * 17 ^ lay.SP) / 2 ^ lay.off (·.ap) β]) (s := s) (β := β)
    (LAY := LAY) (X := X)
    (by simp [hl]; omega) (sr2lakptPM_g (by omega) hsβ) (by simp [hl]) (sr2lakptPM_g (by omega) h6v)
    hLX hβX hβ hlay hLP hPS hτT hKX hW (·.ap) (fun τ => by show τ.ap ≤ _; omega)
  have G3 := sr2lakptKbB_pow2 (X := X) (Xc := Xc) T3 heap hpap hW2
  have G := sr2lakptKbB_lmd (X := X) (ℓ := 25) hl G2 G3 (by omega) hr2 hpap hW32
  refine G.mono ?_
  have hnT : lay.nTy ≤ Xc := by unfold sr2lakptKbK at hKXc; omega
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **The key of the block at slot `s`** (env length `25`). -/
theorem sr2lakptPM_key {lay : Sr2lakLay} {e : List ℕ} {s β LAY a ls lsp oJ dX TB XB MT X Xc n NT : ℕ}
    {xv dv : ℕ → ℕ} (hl : e.length = 25)
    (hs : s < 25) (hsβ : e.getD s 0 = β) (h6v : e.getD 6 0 = LAY) (h9 : e.getD 9 0 = a)
    (h13 : e.getD 13 0 = ls) (h14 : e.getD 14 0 = 17 ^ lay.SP) (h15 : e.getD 15 0 = 2 ^ lay.RL)
    (h16 : e.getD 16 0 = lsp) (h20 : e.getD 20 0 = oJ) (h21 : e.getD 21 0 = dX)
    (h22 : e.getD 22 0 = TB) (h23 : e.getD 23 0 = XB) (h24 : e.getD 24 0 = MT)
    (hoJ : oJ = lay.off (·.nJ) β) (hdXd : dX = lay.dX) (hls : ls = a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS)
    (hlspd : lsp = ls / 2 ^ lay.RL % 17 ^ lay.SP)
    (hLX : LAY ≤ S) (hXa : a ≤ X) (hβX : β ≤ X) (hβ : β < lay.nB)
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S)
    (hτT : lay.blkTy β < lay.nTy) (hKXc : sr2lakptKbK lay ≤ Xc) (hXc : Xc ≤ X) (hX : 1 ≤ X)
    (hlsX : ls ≤ X) (hp14 : 17 ^ lay.SP ≤ X) (hp15 : 2 ^ lay.RL ≤ X)
    (hpm : 2 ^ lay.RL * 17 ^ lay.SP ≤ X)
    (hpUS : 2 ^ lay.US ≤ X) (hpoS : 2 ^ lay.off (·.oS) β ≤ X) (hpoS' : 2 ^ (lay.ty β).oS ≤ X)
    (hpoa : 2 ^ lay.off (·.ap) β ≤ X) (hpap : 2 ^ (lay.ty β).ap ≤ X)
    (heUS : lay.US ≤ Xc) (heoS : lay.off (·.oS) β ≤ Xc) (heoS' : (lay.ty β).oS ≤ Xc)
    (heoa : lay.off (·.ap) β ≤ Xc) (heap : (lay.ty β).ap ≤ Xc)
    (hnJXc : (lay.ty β).nJ ≤ Xc)
    (hfin : (a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β % 2 ^ (lay.ty β).oS * 2 ^ (lay.ty β).ap +
      ls / (2 ^ lay.RL * 17 ^ lay.SP) / 2 ^ lay.off (·.ap) β % 2 ^ (lay.ty β).ap + 1) *
        17 ^ (lay.ty β).nJ ≤ X)
    (hx : ∀ i < dX, ν (XB + i) = (xv i : ℤ)) (hxl : ∀ i < dX, xv i < 17)
    (hd : ∀ j < NT, ν (TB + j) = (dv j : ℤ)) (hdS : ∀ j < NT, dv j ≤ S)
    (hmt : ∀ j < NT, ν (MT + dv j) = ((dv j % 17 : ℕ) : ℤ)) (hma : ∀ j < NT, MT + dv j < PB)
    (hNT : ∀ cc < (lay.ty β).nJ, dX ≤ oJ + cc → (oJ + cc - dX) * dX + dX ≤ NT)
    (hxa : XB + dX ≤ PB) (hta : TB + NT ≤ PB)
    (hlsp : lsp ≤ X) (h17m : ∀ cc < (lay.ty β).nJ, dX ≤ oJ + cc → 17 ^ (oJ + cc - dX) ≤ X)
    (hdX : 289 * dX + 100 ≤ X) (hmX : oJ + (lay.ty β).nJ ≤ X) (hmn : oJ + (lay.ty β).nJ ≤ n)
    (hmS : oJ + (lay.ty β).nJ ≤ S) (hdXS : dX ≤ S) (hW : ((S + 64 * X + 400 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptPMKeyE lay s) e (sr2lakptKbN lay β a xv dv)
      (sr2lnkrexmLdT X X * 6 + 14000 + 2000 * Xc +
        (lay.ty β).nJ * (sr2lakptKbTc X dX n + 50)) := by
  subst hoJ hdXd
  have hKX := le_trans hKXc hXc
  have hWn : ∀ x : ℕ, x ≤ S + 64 * X + 400 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hW2 : ((2 * X + 1 : ℕ) : ℤ) ≤ W := hWn _ (by omega)
  have hp17 : 0 < 17 ^ (lay.ty β).nJ := by positivity
  have hp2 : 0 < 2 ^ (lay.ty β).ap := by positivity
  have h17X : 17 ^ (lay.ty β).nJ ≤ X := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hfin
  have hnJl : (lay.ty β).nJ < 17 ^ (lay.ty β).nJ := Nat.lt_pow_self (by norm_num)
  have hnT : lay.nTy ≤ Xc := by unfold sr2lakptKbK at hKXc; omega
  have hpOS : (a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β % 2 ^ (lay.ty β).oS) ≤ X :=
    le_trans (Nat.mod_le _ _) (le_trans (Nat.div_le_self _ _) (le_trans (Nat.div_le_self _ _) hXa))
  have hAP : (ls / (2 ^ lay.RL * 17 ^ lay.SP) / 2 ^ lay.off (·.ap) β % 2 ^ (lay.ty β).ap) ≤ X :=
    le_trans (Nat.mod_le _ _) (le_trans (Nat.div_le_self _ _) (le_trans (Nat.div_le_self _ _) hlsX))
  have GO := sr2lakptPM_osb (lay := lay) (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (e := e) (s := s)
    (β := β) (LAY := LAY) (a := a) (X := X) (Xc := Xc) hl hs hsβ h6v h9 hLX hXa hβX hβ hlay hLP hPS
    hτT hKXc hXc hX hpUS hpoS hpoS' heUS heoS heoS' hW
  have GA := sr2lakptPM_apb (lay := lay) (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (e := e) (s := s)
    (β := β) (LAY := LAY) (X := X) (Xc := Xc) hl hs hsβ h6v h13 h14 h15 hLX hlsX hβX hβ hlay hLP hPS
    hτT hKXc hXc hX hp14 hp15 hpm hpoa hpap heoa heap hW
  have hTab := fun (f : Sr2lakTy → ℕ) (hf : ∀ τ, f τ ≤ τ.oS + τ.ap + τ.nJ + 1) =>
    sr2lakptPM_tab (lay := lay) (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (s := s)
      (β := β) (LAY := LAY) (X := X) (by omega) hsβ (by omega) h6v hLX hβX hβ hlay hLP hPS hτT hKX hW f hf
  have Gt := hTab (·.ap) (fun τ => by show τ.ap ≤ _; omega)
  have Gp := sr2lakptKbB_pow2 (X := X) (Xc := Xc) Gt heap hpap hW2
  have Gm1 := Sr2lnkrexG.mul GO Gp (hWn _ (by
    have : a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β % 2 ^ (lay.ty β).oS * 2 ^ (lay.ty β).ap ≤
      (a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β % 2 ^ (lay.ty β).oS * 2 ^ (lay.ty β).ap +
        ls / (2 ^ lay.RL * 17 ^ lay.SP) / 2 ^ lay.off (·.ap) β % 2 ^ (lay.ty β).ap + 1) *
          17 ^ (lay.ty β).nJ := le_trans (by omega) (Nat.le_mul_of_pos_right _ hp17)
    omega))
  have Ga := Sr2lnkrexG.add Gm1 GA (hWn _ (by
    have : (a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β % 2 ^ (lay.ty β).oS * 2 ^ (lay.ty β).ap +
        ls / (2 ^ lay.RL * 17 ^ lay.SP) / 2 ^ lay.off (·.ap) β % 2 ^ (lay.ty β).ap) * 1 ≤
      (a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β % 2 ^ (lay.ty β).oS * 2 ^ (lay.ty β).ap +
        ls / (2 ^ lay.RL * 17 ^ lay.SP) / 2 ^ lay.off (·.ap) β % 2 ^ (lay.ty β).ap + 1) *
          17 ^ (lay.ty β).nJ := le_trans (by omega) (Nat.le_mul_of_pos_right _ hp17)
    omega))
  have GnJ := hTab (·.nJ) (fun τ => by show τ.nJ ≤ _; omega)
  have GP := sr2lakptKb_p17 (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e) GnJ
    (hWn _ (by omega))
  have hAB := le_trans (Nat.mul_le_mul_right (17 ^ (lay.ty β).nJ) (Nat.le_succ
    (a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β % 2 ^ (lay.ty β).oS * 2 ^ (lay.ty β).ap +
      ls / (2 ^ lay.RL * 17 ^ lay.SP) / 2 ^ lay.off (·.ap) β % 2 ^ (lay.ty β).ap))) hfin
  have Gm2 := Sr2lnkrexG.mul Ga GP (hWn _ (by omega))
  have hJl : ∀ cc, cc < (lay.ty β).nJ → sr2lakptKbJ xv dv lsp lay.dX (lay.off (·.nJ) β + cc) < 17 :=
    fun cc hcc => by
      unfold sr2lakptKbJ; split_ifs with h
      · exact hxl _ h
      · exact Nat.mod_lt _ (by norm_num)
  have hsum : ∑ cc ∈ range (lay.ty β).nJ, sr2lakptKbJ xv dv lsp lay.dX (lay.off (·.nJ) β + cc) *
      17 ^ cc < 17 ^ (lay.ty β).nJ :=
    sr2lakptKb_enc_lt' (fun cc => sr2lakptKbJ xv dv lsp lay.dX (lay.off (·.nJ) β + cc)) _ hJl
  have Gs := Sr2lnkrexG.sum (fun cc => sr2lakptKbJ xv dv lsp lay.dX (lay.off (·.nJ) β + cc) * 17 ^ cc)
    GnJ (by have := hWn ((lay.ty β).nJ + 1) (by omega); push_cast at this; exact this)
    (fun j hj => by
      have hl' : (e ++ [j]).length = 26 := by simp [hl]
      have g : ∀ k y, k < 25 → e.getD k 0 = y → (e ++ [j]).getD k 0 = y := fun k y hk hy =>
        sr2lakptPM_g (by omega) hy
      refine sr2lakptKb_J (e := e ++ [j]) (cc := j) (NT := NT) (X := X) (n := n) hl'
        (g 16 lsp (by omega) h16) (g 20 _ (by omega) h20)
        (g 21 _ (by omega) h21) (g 22 TB (by omega) h22)
        (g 23 XB (by omega) h23) (g 24 MT (by omega) h24)
        (by simp [hl]) hx hxl hd hdS hmt hma (hNT j hj) hxa hta hPS hlsp (h17m j hj) ?_ hdX
        (by omega) (by omega) (by omega) hdXS hW
      have : 17 ^ (j + 1) ≤ 17 ^ (lay.ty β).nJ := Nat.pow_le_pow_right (by norm_num) hj
      omega)
    (hWn _ (by omega))
  have Gf := Sr2lnkrexG.add Gm2 Gs (hWn _ (by omega))
  subst hls hlspd
  refine Gf.mono ?_
  omega

/-- The facts of one block constant `sr2lakptKbQ` used by the block expressions. -/
theorem sr2lakptPM_Qf (lay : Sr2lakLay) (β : ℕ) {Xc : ℕ} (hQ : sr2lakptKbQ lay β ≤ Xc) :
    2 ^ lay.off (·.oS) β ≤ Xc ∧ 2 ^ (lay.ty β).oS ≤ Xc ∧ 2 ^ lay.off (·.ap) β ≤ Xc ∧
    2 ^ (lay.ty β).ap ≤ Xc ∧ (lay.ty β).nJ ≤ Xc ∧ lay.off (·.nJ) β ≤ Xc ∧
    17 ^ (lay.off (·.nJ) β + (lay.ty β).nJ) ≤ Xc ∧ sr2lagKW (lay := lay) β ≤ Xc ∧
    17 ^ (lay.ty β).nJ ≤ Xc := by
  have h1 : 0 < 2 ^ lay.off (·.oS) β := by positivity
  have h2 : 0 < 2 ^ (lay.ty β).oS := by positivity
  have h3 : 0 < 2 ^ lay.off (·.ap) β := by positivity
  have h4 : 0 < 2 ^ (lay.ty β).ap := by positivity
  have h5 : 0 < 17 ^ (lay.off (·.nJ) β + (lay.ty β).nJ) := by positivity
  have h6 : 0 < 2 ^ (lay.ty β).oS * 2 ^ (lay.ty β).ap * 17 ^ (lay.ty β).nJ := by positivity
  have h7 : 17 ^ (lay.ty β).nJ ≤ 17 ^ (lay.off (·.nJ) β + (lay.ty β).nJ) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h8 := Nat.lt_pow_self (show 1 < 17 by norm_num) (n := (lay.ty β).nJ)
  have h9 : (lay.ty β).nJ ≤ 17 ^ (lay.ty β).nJ := h8.le
  unfold sr2lakptKbQ at hQ
  unfold sr2lagKW
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- The exponent facts of one block (from the time constant `sr2lakptKbCapT`). -/
theorem sr2lakptPM_Qe (lay : Sr2lakLay) {β Xc : ℕ} (hβ : β < lay.nB)
    (hCT : sr2lakptKbCapT lay ≤ Xc) :
    lay.US ≤ Xc ∧ lay.off (·.oS) β ≤ Xc ∧ (lay.ty β).oS ≤ Xc ∧ lay.off (·.ap) β ≤ Xc ∧
    (lay.ty β).ap ≤ Xc ∧ (lay.ty β).nJ ≤ Xc ∧ lay.off (·.nJ) β ≤ Xc := by
  have hAo : lay.off (·.oS) β + (lay.ty β).oS ≤ lay.OS := by
    have e1 := sr2lakpt_off_succ lay (·.oS) β
    have e2 := sr2lakpt_off_mono lay (·.oS) (show β + 1 ≤ lay.nB by omega)
    unfold Sr2lakLay.OS Sr2lakLay.tot; omega
  have hAp : lay.off (·.ap) β + (lay.ty β).ap ≤ lay.AP := by
    have e1 := sr2lakpt_off_succ lay (·.ap) β
    have e2 := sr2lakpt_off_mono lay (·.ap) (show β + 1 ≤ lay.nB by omega)
    unfold Sr2lakLay.AP Sr2lakLay.tot; omega
  have hAr : lay.off (·.nJ) β + (lay.ty β).nJ ≤ lay.JT := by
    have e1 := sr2lakpt_off_succ lay (·.nJ) β
    have e2 := sr2lakpt_off_mono lay (·.nJ) (show β + 1 ≤ lay.nB by omega)
    unfold Sr2lakLay.JT Sr2lakLay.tot; omega
  unfold sr2lakptKbCapT at hCT
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem sr2lakptPM_prod_mono (f : ℕ → ℕ) (hf : ∀ i, 1 ≤ f i) {j m : ℕ} (h : j ≤ m) :
    ∏ i ∈ range j, f i ≤ ∏ i ∈ range m, f i := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    rw [prod_range_succ]
    exact le_trans ih (Nat.le_mul_of_pos_right _ (hf m))

/-- **The dense key radix** (loop at env length `18`). -/
theorem sr2lakptPM_dkw {lay : Sr2lakLay} {e : List ℕ} {LAY X Xc : ℕ} (hl : e.length = 18)
    (h6v : e.getD 6 0 = LAY) (hLX : LAY ≤ S) (hlay : Seg ν LAY (sr2lakqLay lay))
    (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (hnB : lay.nB ≤ Xc)
    (hQ : ∀ β < lay.nB, sr2lakptKbQ lay β ≤ X) (hCT : sr2lakptKbCapT lay ≤ Xc) (hKXc : sr2lakptKbK lay ≤ Xc) (hXc : Xc ≤ X)
    (hX : 1 ≤ X) (hD : sr2lagDKW lay ≤ X) (hW : ((S + 64 * X + 400 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (red .prod (ld (add (v 6) (c 0))) (c 1) (sr2lakptPMKW lay 18)) e
      (sr2lagDKW lay) (100 + Xc * (1000 + 200 * Xc)) := by
  have hWn : ∀ x : ℕ, x ≤ S + 64 * X + 400 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have rH : ∀ e < 28, ν (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) := fun e he =>
    sr2lakqk_seg_hdr hlay he
  have Gn := sr2lakptKb_rd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (k := 6) (b := LAY) (o := 0) (y := lay.nB) (by omega)
    h6v (by rw [rH 0 (by norm_num)]; rfl) (by omega) hPS (hWn _ (by omega)) (hWn _ (by omega))
  have hKW1 : ∀ i, 1 ≤ (fun β => if (lay.ty β).dense then sr2lagKW (lay := lay) β else 1) i := by
    intro i
    simp only
    split_ifs
    · unfold sr2lagKW; show 0 < _; positivity
    · exact le_rfl
  have G := Sr2lnkrexG.prod (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e)
    (fun β => if (lay.ty β).dense then sr2lagKW (lay := lay) β else 1) Gn
    (by have := hWn (lay.nB + 1) (by omega); push_cast at this; exact this)
    (fun j hj => by
      have hQf := sr2lakptPM_Qf lay j (hQ j hj)
      have hQe := sr2lakptPM_Qe lay hj hCT
      exact sr2lakptPM_kw (lay := lay) (env := e ++ [j]) (s := 18) (β := j) (LAY := LAY) (X := X) (Xc := Xc)
        (by simp [hl]) (by simp [List.getD_append_right, hl]) (by simp [hl])
        (sr2lakptPM_g (by omega) h6v) hLX (by omega) hj hlay hLP hPS (hty j hj) hKXc hXc hX
        hQf.2.1 hQf.2.2.2.1 hQf.2.2.2.2.2.2.2.2 hQf.2.2.2.2.2.2.2.1 hQe.2.2.1 hQe.2.2.2.2.1 hQe.2.2.2.2.2.1 hW)
    (fun j hj => le_trans (by exact_mod_cast sr2lakptPM_prod_mono _ hKW1 (show j ≤ lay.nB by omega))
      (hWn _ (by unfold sr2lagDKW at hD; omega)))
  refine G.mono ?_
  have := Nat.mul_le_mul_right (900 + 200 * Xc + 50) hnB
  nlinarith

/-- The prefix product of the dense key radices (env length `25`, block at slot `19`). -/
theorem sr2lakptPM_pref {lay : Sr2lakLay} {e : List ℕ} {β LAY X Xc : ℕ} (hl : e.length = 25)
    (h6v : e.getD 6 0 = LAY) (h19 : e.getD 19 0 = β) (hLX : LAY ≤ S) (hβ : β < lay.nB)
    (hlay : Seg ν LAY (sr2lakqLay lay))
    (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (hnB : lay.nB ≤ Xc)
    (hQ : ∀ β < lay.nB, sr2lakptKbQ lay β ≤ X) (hCT : sr2lakptKbCapT lay ≤ Xc) (hKXc : sr2lakptKbK lay ≤ Xc) (hXc : Xc ≤ X)
    (hX : 1 ≤ X) (hD : sr2lagDKW lay ≤ X) (hW : ((S + 64 * X + 400 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (red .prod (v 19) (c 1) (sr2lakptPMKW lay 25)) e
      (∏ i ∈ range β, if (lay.ty i).dense then sr2lagKW (lay := lay) i else 1)
      (100 + Xc * (1000 + 200 * Xc)) := by
  have hWn : ∀ x : ℕ, x ≤ S + 64 * X + 400 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hKW1 : ∀ i, 1 ≤ (fun β => if (lay.ty β).dense then sr2lagKW (lay := lay) β else 1) i := by
    intro i
    simp only
    split_ifs
    · unfold sr2lagKW; show 0 < _; positivity
    · exact le_rfl
  have hDK : ∏ i ∈ range lay.nB, (if (lay.ty i).dense then sr2lagKW (lay := lay) i else 1) ≤ X := hD
  have G := Sr2lnkrexG.prod (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e)
    (fun β => if (lay.ty β).dense then sr2lagKW (lay := lay) β else 1)
    (Sr2lnkrexG.vat (by omega) h19 (hWn _ (by omega)))
    (by have := hWn (β + 1) (by omega); push_cast at this; exact this)
    (fun j hj => by
      have hQf := sr2lakptPM_Qf lay j (hQ j (by omega))
      have hQe := sr2lakptPM_Qe lay (show j < lay.nB by omega) hCT
      exact sr2lakptPM_kw (lay := lay) (env := e ++ [j]) (s := 25) (β := j) (LAY := LAY) (X := X)
        (Xc := Xc) (by simp [hl]) (by simp [List.getD_append_right, hl]) (by simp [hl])
        (sr2lakptPM_g (by omega) h6v) hLX (by omega) (by omega) hlay hLP hPS (hty j (by omega)) hKXc
        hXc hX hQf.2.1 hQf.2.2.2.1 hQf.2.2.2.2.2.2.2.2 hQf.2.2.2.2.2.2.2.1 hQe.2.2.1 hQe.2.2.2.2.1 hQe.2.2.2.2.2.1 hW)
    (fun j hj => hWn _ (le_trans (le_trans
      (sr2lakptPM_prod_mono (fun β => if (lay.ty β).dense then sr2lagKW (lay := lay) β else 1) hKW1
        (show j ≤ lay.nB by omega)) hDK) (by omega)))
  refine G.mono ?_
  have := Nat.mul_le_mul_right (900 + 200 * Xc + 50) (show β ≤ Xc by omega)
  nlinarith

/-- A record entry read of the block at slot `s`. -/
theorem sr2lakptPM_rdb {env : List ℕ} {s β LAY o z X : ℕ} (hs : s < env.length)
    (hsβ : env.getD s 0 = β) (h6 : 6 < env.length) (h6v : env.getD 6 0 = LAY) (hLX : LAY ≤ S)
    (hβX : β ≤ X) (hν : ν (LAY + (28 + 18 * β) + o) = (z : ℤ)) (hP : LAY + (28 + 18 * β) + o < PB)
    (hPS : PB ≤ S) (ho : o < 18) (hzX : z ≤ X) (hW : ((S + 64 * X + 400 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (ld (add (sr2lakptPMBlk s) (c o))) env z 400 := by
  have hWn : ∀ x : ℕ, x ≤ S + 64 * X + 400 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hb := sr2lakptPM_blk (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hs hsβ h6 h6v hLX hβX hW
  have hA := Sr2lnkrexG.add hb (Sr2lnkrexG.c (n := o) (hWn _ (by omega)) (env := env))
    (hWn _ (by omega))
  exact (Sr2lnkrexG.ldv (x := LAY + (28 + 18 * β) + o) hA (by omega) (Or.inl hP) hν
    (hWn _ (by omega))).mono (by omega)

theorem sr2lakptPM_KbN_lt {lay : Sr2lakLay} (a β lsp : ℕ) (xv dv : ℕ → ℕ)
    (hxl : ∀ i < lay.dX, xv i < 17) :
    sr2lakptKbN lay β a xv dv < sr2lagKW (lay := lay) β := by
  have hJl : ∀ cc, cc < (lay.ty β).nJ → sr2lakptKbJ xv dv
      (a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS / 2 ^ lay.RL % 17 ^ lay.SP) lay.dX
      (lay.off (·.nJ) β + cc) < 17 := fun cc hcc => by
    unfold sr2lakptKbJ; split_ifs with h
    · exact hxl _ h
    · exact Nat.mod_lt _ (by norm_num)
  have hsum := sr2lakptKb_enc_lt' (fun cc => sr2lakptKbJ xv dv
      (a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS / 2 ^ lay.RL % 17 ^ lay.SP) lay.dX
      (lay.off (·.nJ) β + cc)) (lay.ty β).nJ hJl
  have hp : 0 < 17 ^ (lay.ty β).nJ := by positivity
  have hp7 : 0 < 2 ^ (lay.ty β).oS := by positivity
  have hp9 : 0 < 2 ^ (lay.ty β).ap := by positivity
  have hf := sr2lakptKbB_finb (a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β % 2 ^ (lay.ty β).oS)
    (a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS / (2 ^ lay.RL * 17 ^ lay.SP) /
      2 ^ lay.off (·.ap) β % 2 ^ (lay.ty β).ap) (lay.ty β).oS (lay.ty β).ap (lay.ty β).nJ
    (Nat.mod_lt _ hp7) (Nat.mod_lt _ hp9)
  unfold sr2lakptKbN sr2lagKW
  have : (a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β % 2 ^ (lay.ty β).oS * 2 ^ (lay.ty β).ap +
      a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS / (2 ^ lay.RL * 17 ^ lay.SP) /
        2 ^ lay.off (·.ap) β % 2 ^ (lay.ty β).ap + 1) * 17 ^ (lay.ty β).nJ =
      (a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β % 2 ^ (lay.ty β).oS * 2 ^ (lay.ty β).ap +
      a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS / (2 ^ lay.RL * 17 ^ lay.SP) /
        2 ^ lay.off (·.ap) β % 2 ^ (lay.ty β).ap) * 17 ^ (lay.ty β).nJ + 17 ^ (lay.ty β).nJ := by ring
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **One summand of the dense key** (body of the sum over blocks, env length `20`). -/
theorem sr2lakptPM_dkb {lay : Sr2lakLay} {e : List ℕ} {β CTX LAY a ls lsp r FR CXb MT X Xc n NT kC : ℕ}
    {xv dv : ℕ → ℕ} (hl : e.length = 20)
    (h3 : e.getD 3 0 = CTX) (h6v : e.getD 6 0 = LAY) (h9 : e.getD 9 0 = a)
    (h13 : e.getD 13 0 = ls) (h14 : e.getD 14 0 = 17 ^ lay.SP) (h15 : e.getD 15 0 = 2 ^ lay.RL)
    (h16 : e.getD 16 0 = lsp) (h17 : e.getD 17 0 = r) (h19 : e.getD 19 0 = β)
    (hls : ls = a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS)
    (hlspd : lsp = ls / 2 ^ lay.RL % 17 ^ lay.SP)
    (hC3 : ν (CTX + 3) = FR) (hCk : ν (CTX + kC) = CXb) (hC7 : ν (CTX + 7) = MT)
    (hCP : CTX + 8 ≤ PB) (hkC : CTX + kC < PB) (hFR : FR ≤ S) (hOT : sr2lagOffT lay ≤ X)
    (hXB : CXb + r * lay.dX ≤ S) (hMT : MT ≤ S) (hrX : r ≤ X)
    (hLX : LAY ≤ S) (hXa : a ≤ X) (hβ : β < lay.nB)
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (hnB : lay.nB ≤ Xc)
    (hQ : ∀ β < lay.nB, sr2lakptKbQ lay β ≤ X) (hCT : sr2lakptKbCapT lay ≤ Xc) (hKXc : sr2lakptKbK lay ≤ Xc) (hXc : Xc ≤ X)
    (hX : 1 ≤ X) (hD : sr2lagDKW lay ≤ X)
    (hlsX : ls ≤ X) (hp14 : 17 ^ lay.SP ≤ X) (hp15 : 2 ^ lay.RL ≤ X)
    (hpm : 2 ^ lay.RL * 17 ^ lay.SP ≤ X) (hpUS : 2 ^ lay.US ≤ X)
    (hfin : (a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β % 2 ^ (lay.ty β).oS * 2 ^ (lay.ty β).ap +
      ls / (2 ^ lay.RL * 17 ^ lay.SP) / 2 ^ lay.off (·.ap) β % 2 ^ (lay.ty β).ap + 1) *
        17 ^ (lay.ty β).nJ ≤ X)
    (hx : ∀ i < lay.dX, ν (CXb + r * lay.dX + i) = (xv i : ℤ)) (hxl : ∀ i < lay.dX, xv i < 17)
    (hd : ∀ j < NT, ν (FR + sr2lagOffT lay + j) = (dv j : ℤ)) (hdS : ∀ j < NT, dv j ≤ S)
    (hmt : ∀ j < NT, ν (MT + dv j) = ((dv j % 17 : ℕ) : ℤ)) (hma : ∀ j < NT, MT + dv j < PB)
    (hNT : ∀ cc < (lay.ty β).nJ, lay.dX ≤ lay.off (·.nJ) β + cc →
      (lay.off (·.nJ) β + cc - lay.dX) * lay.dX + lay.dX ≤ NT)
    (hxa : CXb + r * lay.dX + lay.dX ≤ PB) (hta : FR + sr2lagOffT lay + NT ≤ PB)
    (hlsp : lsp ≤ X)
    (h17m : ∀ cc < (lay.ty β).nJ, lay.dX ≤ lay.off (·.nJ) β + cc →
      17 ^ (lay.off (·.nJ) β + cc - lay.dX) ≤ X)
    (hdX' : 289 * lay.dX + 100 ≤ X) (hmX : lay.off (·.nJ) β + (lay.ty β).nJ ≤ X)
    (hmn : lay.off (·.nJ) β + (lay.ty β).nJ ≤ n) (hmS : lay.off (·.nJ) β + (lay.ty β).nJ ≤ S)
    (hdXS : lay.dX ≤ S) (hW : ((S + 64 * X + 400 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptPMDKB lay kC) e
      ((∏ i ∈ range β, if (lay.ty i).dense then sr2lagKW (lay := lay) i else 1) *
        (if (lay.ty β).dense then sr2lakptKbN lay β a xv dv else 0))
      (sr2lakptPMTdk X Xc lay.dX n) := by
  have hKX := le_trans hKXc hXc
  have hWn : ∀ x : ℕ, x ≤ S + 64 * X + 400 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hSW : (S : ℤ) ≤ W := hWn _ (by omega)
  have hτT := hty β hβ
  have hQf := sr2lakptPM_Qf lay β (hQ β hβ)
  have hQe := sr2lakptPM_Qe lay hβ hCT
  have hnT : lay.nTy ≤ Xc := by unfold sr2lakptKbK at hKXc; omega
  have hβX : β ≤ X := by omega
  have rH : ∀ e < 28, ν (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) := fun e he =>
    sr2lakqk_seg_hdr hlay he
  have rB : ∀ e < 18, ν (LAY + (28 + 18 * β) + e) = (((sr2lakqBlk lay β).getD e 0 : ℕ) : ℤ) :=
    fun e he => by rw [show LAY + (28 + 18 * β) + e = LAY + (28 + 18 * β + e) by omega]
                   exact sr2lakqk_seg_blk hlay hβ he
  have hFRb : ∀ x ≤ S, (x : ℤ) ≤ W := fun x hx => hWn _ (by omega)
  -- the five lets
  have G20 := sr2lakptPM_rdb (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (s := 19)
    (β := β) (LAY := LAY) (o := 4) (z := lay.off (·.nJ) β) (X := X) (by omega) h19 (by omega) h6v hLX
    hβX (by rw [rB 4 (by norm_num)]; rfl) (by omega) hPS (by norm_num) (by omega) hW
  set e1 := e ++ [lay.off (·.nJ) β] with he1
  have G21 := sr2lakptKb_rd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e1) (k := 6)
    (b := LAY) (o := 1) (y := lay.dX) (by simp [he1, hl]) (sr2lakptPM_g (by omega) h6v)
    (by rw [rH 1 (by norm_num)]; rfl) (by omega) hPS hSW (hWn _ (by omega))
  set e2 := e1 ++ [lay.dX] with he2
  have G22 := Sr2lnkrexG.add (sr2lakptKb_rd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e2)
    (k := 3) (b := CTX) (o := 3) (y := FR) (by simp [he2, he1, hl])
    (sr2lakptPM_g (by simp [he1, hl]) (sr2lakptPM_g (by omega) h3)) hC3 (by omega) hPS hSW (hFRb _ hFR))
    (sr2lakptKb_rd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e2) (k := 6)
      (b := LAY) (o := 13) (y := sr2lagOffT lay) (by simp [he2, he1, hl])
      (sr2lakptPM_g (by simp [he1, hl]) (sr2lakptPM_g (by omega) h6v))
      (by rw [rH 13 (by norm_num)]; rfl) (by omega) hPS hSW (hWn _ (by omega)))
    (hWn _ (by omega))
  set e3 := e2 ++ [FR + sr2lagOffT lay] with he3
  have G23 := Sr2lnkrexG.add (sr2lakptKb_rd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e3)
    (k := 3) (b := CTX) (o := kC) (y := CXb) (by simp [he3, he2, he1, hl])
    (sr2lakptPM_g (by simp [he2, he1, hl]) (sr2lakptPM_g (by simp [he1, hl])
      (sr2lakptPM_g (by omega) h3))) hCk hkC hPS hSW (hFRb _ (by omega)))
    (Sr2lnkrexG.mul (Sr2lnkrexG.vat (by simp [he3, he2, he1, hl])
      (sr2lakptPM_g (by simp [he2, he1, hl]) (sr2lakptPM_g (by simp [he1, hl])
        (sr2lakptPM_g (by omega) h17))) (hWn _ (by omega)))
      (Sr2lnkrexG.vat (k := 21) (y := lay.dX) (by simp [he3, he2, he1, hl])
        (sr2lakptPM_g (by simp [he2, he1, hl]) (by simp [he2, he1, hl, List.getD_append_right]))
        (hWn _ (by omega))) (hWn _ (by omega)))
    (hWn _ (by omega))
  set e4 := e3 ++ [CXb + r * lay.dX] with he4
  have G24 := sr2lakptKb_rd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e4) (k := 3)
    (b := CTX) (o := 7) (y := MT) (by simp [he4, he3, he2, he1, hl])
    (sr2lakptPM_g (by simp [he3, he2, he1, hl]) (sr2lakptPM_g (by simp [he2, he1, hl])
      (sr2lakptPM_g (by simp [he1, hl]) (sr2lakptPM_g (by omega) h3)))) hC7 (by omega) hPS hSW
    (hFRb _ hMT)
  set e5 := e4 ++ [MT] with he5
  have hl5 : e5.length = 25 := by simp [he5, he4, he3, he2, he1, hl]
  have hg : ∀ k y, k < 20 → e.getD k 0 = y → e5.getD k 0 = y := fun k y hk hy =>
    sr2lakptPM_g (by simp [he4, he3, he2, he1, hl]; omega)
      (sr2lakptPM_g (by simp [he3, he2, he1, hl]; omega)
        (sr2lakptPM_g (by simp [he2, he1, hl]; omega)
          (sr2lakptPM_g (by simp [he1, hl]; omega) (sr2lakptPM_g (by omega) hy))))
  have hl5' : ∀ k y, k < 20 → e.getD k 0 = y → e5.getD k 0 = y := hg
  have h20 : e5.getD 20 0 = lay.off (·.nJ) β := by
    simp [he5, he4, he3, he2, he1, hl, List.getD_append_right]
  have h21 : e5.getD 21 0 = lay.dX := by
    simp [he5, he4, he3, he2, he1, hl, List.getD_append_right]
  have h22 : e5.getD 22 0 = FR + sr2lagOffT lay := by
    simp [he5, he4, he3, he2, he1, hl, List.getD_append_right]
  have h23 : e5.getD 23 0 = CXb + r * lay.dX := by
    simp [he5, he4, he3, he2, he1, hl, List.getD_append_right]
  have h24 : e5.getD 24 0 = MT := by
    simp [he5, he4, he3, he2, he1, hl, List.getD_append_right]
  have Gk := sr2lakptPM_key (lay := lay) (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (e := e5)
    (s := 19) (β := β) (LAY := LAY) (a := a) (ls := ls) (lsp := lsp) (oJ := lay.off (·.nJ) β)
    (dX := lay.dX) (TB := FR + sr2lagOffT lay) (XB := CXb + r * lay.dX) (MT := MT) (X := X) (Xc := Xc)
    (n := n) (NT := NT) (xv := xv) (dv := dv) hl5 (by norm_num) (hg 19 β (by omega) h19)
    (hg 6 LAY (by omega) h6v) (hg 9 a (by omega) h9) (hg 13 ls (by omega) h13)
    (hg 14 _ (by omega) h14) (hg 15 _ (by omega) h15) (hg 16 lsp (by omega) h16) h20 h21 h22 h23 h24
    rfl rfl hls hlspd hLX hXa hβX hβ hlay hLP hPS hτT hKXc hXc hX hlsX hp14 hp15 hpm hpUS
    hQf.1 hQf.2.1 hQf.2.2.1 hQf.2.2.2.1 hQe.1 hQe.2.1 hQe.2.2.1 hQe.2.2.2.1 hQe.2.2.2.2.1 hQe.2.2.2.2.2.1 hfin hx hxl hd hdS hmt hma hNT hxa hta hlsp
    h17m hdX' hmX hmn hmS hdXS hW
  have Gpref := sr2lakptPM_pref (lay := lay) (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (e := e5)
    (β := β) (LAY := LAY) (X := X) (Xc := Xc) hl5 (hg 6 LAY (by omega) h6v) (hg 19 β (by omega) h19)
    hLX hβ hlay hLP hPS hty hnB hQ hCT hKXc hXc hX hD hW
  have hDn : ∀ τ : Sr2lakTy, sr2lakptKbDn τ ≤ τ.oS + τ.ap + τ.nJ + 1 := fun τ => by
    unfold sr2lakptKbDn; split_ifs <;> omega
  have Gd := sr2lakptPM_tab (lay := lay) (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e5)
    (s := 19) (β := β) (LAY := LAY) (X := X) (by omega) (hg 19 β (by omega) h19) (by omega)
    (hg 6 LAY (by omega) h6v) hLX hβX hβ hlay hLP hPS hτT hKX hW sr2lakptKbDn hDn
  have hKbl := sr2lakptPM_KbN_lt (lay := lay) a β lsp xv dv hxl
  have hKWX : sr2lagKW (lay := lay) β ≤ X := hQf.2.2.2.2.2.2.2.1
  have Geq := Sr2lnkrexG.eq (p := sr2lakptPMKeyE lay 19) (q := c 0) (vp := sr2lakptKbN lay β a xv dv)
    (vq := 0) (tp := _) (tq := 10) Gd (Sr2lnkrexG.c (n := 1) (hWn _ (by omega)) (env := e5))
    (fun _ => Gk) (fun _ => Sr2lnkrexG.c (n := 0) (hWn _ (by omega)))
  have hv : (if sr2lakptKbDn (lay.ty β) = 1 then sr2lakptKbN lay β a xv dv else 0) =
      (if (lay.ty β).dense then sr2lakptKbN lay β a xv dv else 0) := by
    unfold sr2lakptKbDn
    by_cases hd : (lay.ty β).dense <;> simp [hd]
  rw [hv] at Geq
  -- the product is below `DKW`
  have hKW1 : ∀ i, 1 ≤ (fun β => if (lay.ty β).dense then sr2lagKW (lay := lay) β else 1) i := by
    intro i
    simp only
    split_ifs
    · unfold sr2lagKW; show 0 < _; positivity
    · exact le_rfl
  have hprod : (∏ i ∈ range β, if (lay.ty i).dense then sr2lagKW (lay := lay) i else 1) *
      (if (lay.ty β).dense then sr2lakptKbN lay β a xv dv else 0) ≤ X := by
    by_cases hd : (lay.ty β).dense
    · rw [if_pos hd]
      have h1 := sr2lakptPM_prod_mono (fun β => if (lay.ty β).dense then sr2lagKW (lay := lay) β else 1)
        hKW1 (show β + 1 ≤ lay.nB by omega)
      rw [prod_range_succ] at h1
      simp only [if_pos hd] at h1
      have h2 : (∏ i ∈ range β, if (lay.ty i).dense then sr2lagKW (lay := lay) i else 1) *
          sr2lakptKbN lay β a xv dv ≤ (∏ i ∈ range β, if (lay.ty i).dense then sr2lagKW (lay := lay) i else 1) *
          sr2lagKW (lay := lay) β := Nat.mul_le_mul_left _ hKbl.le
      have h3 : ∏ i ∈ range lay.nB, (if (lay.ty i).dense then sr2lagKW (lay := lay) i else 1) ≤ X := hD
      omega
    · rw [if_neg hd]; omega
  have Gm := Sr2lnkrexG.mul Gpref Geq (hWn _ (by omega))
  have G := Sr2lnkrexG.lett G20 (Sr2lnkrexG.lett G21 (Sr2lnkrexG.lett G22 (Sr2lnkrexG.lett G23
    (Sr2lnkrexG.lett G24 Gm))))
  refine G.mono ?_
  have hnJ' := Nat.mul_le_mul_right (sr2lakptKbTc X lay.dX n + 50) hQe.2.2.2.2.2.1
  unfold sr2lakptPMTdk
  omega

/-- The per-block numeric facts of the key (from the constants of `sr2lakptKbCap`). -/
theorem sr2lakptPM_bf {lay : Sr2lakLay} {β S X Xc : ℕ} (hβ : β < lay.nB)
    (hQ : sr2lakptKbQ lay β ≤ X) (hJT : lay.JT ≤ lay.dX + lay.SP)
    (hdXc : 289 * lay.dX + 100 ≤ Xc) (hSP : 17 ^ lay.SP ≤ X) (hdsp : lay.dX + lay.SP ≤ Xc)
    (hXc : Xc ≤ X) (hXS : X ≤ S) :
    (∀ a ls : ℕ, (a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β % 2 ^ (lay.ty β).oS * 2 ^ (lay.ty β).ap +
      ls / (2 ^ lay.RL * 17 ^ lay.SP) / 2 ^ lay.off (·.ap) β % 2 ^ (lay.ty β).ap + 1) *
        17 ^ (lay.ty β).nJ ≤ X) ∧
    (∀ cc < (lay.ty β).nJ, lay.dX ≤ lay.off (·.nJ) β + cc →
      (lay.off (·.nJ) β + cc - lay.dX) * lay.dX + lay.dX ≤ lay.SP * lay.dX) ∧
    (∀ cc < (lay.ty β).nJ, lay.dX ≤ lay.off (·.nJ) β + cc →
      17 ^ (lay.off (·.nJ) β + cc - lay.dX) ≤ X) ∧
    lay.off (·.nJ) β + (lay.ty β).nJ ≤ X ∧ lay.off (·.nJ) β + (lay.ty β).nJ ≤ Xc ∧
    lay.off (·.nJ) β + (lay.ty β).nJ ≤ S := by
  have hQf := sr2lakptPM_Qf lay β hQ
  have hAr : lay.off (·.nJ) β + (lay.ty β).nJ ≤ lay.JT := by
    have e1 := sr2lakpt_off_succ lay (·.nJ) β
    have e2 := sr2lakpt_off_mono lay (·.nJ) (show β + 1 ≤ lay.nB by omega)
    unfold Sr2lakLay.JT Sr2lakLay.tot; omega
  have hSP' : lay.SP ≤ 17 ^ lay.SP := (Nat.lt_pow_self (by norm_num)).le
  have hp7 : 0 < 2 ^ (lay.ty β).oS := by positivity
  have hp9 : 0 < 2 ^ (lay.ty β).ap := by positivity
  refine ⟨fun a ls => ?_, fun cc hcc hge => ?_, fun cc hcc hge => ?_, by omega, by omega, by omega⟩
  · have hf := sr2lakptKbB_finb (a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β % 2 ^ (lay.ty β).oS)
      (ls / (2 ^ lay.RL * 17 ^ lay.SP) / 2 ^ lay.off (·.ap) β % 2 ^ (lay.ty β).ap)
      (lay.ty β).oS (lay.ty β).ap (lay.ty β).nJ (Nat.mod_lt _ hp7) (Nat.mod_lt _ hp9)
    have := hQf.2.2.2.2.2.2.2.1
    unfold sr2lagKW at this
    omega
  · have := Nat.mul_le_mul_right lay.dX (show lay.off (·.nJ) β + cc - lay.dX + 1 ≤ lay.SP by omega)
    rw [Nat.add_mul, one_mul] at this; exact this
  · have : 17 ^ (lay.off (·.nJ) β + cc - lay.dX) ≤ 17 ^ lay.SP :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **The dense key** `sr2lagDKey` (the sum over blocks, loop at env length `19`). -/
theorem sr2lakptPM_dkey {lay : Sr2lakLay} (φ : Sr2lakDig lay) {e : List ℕ}
    {vv CTX LAY a ls lsp r FR CXb MT X Xc kC : ℕ} (hl : e.length = 19)
    (h3 : e.getD 3 0 = CTX) (h6v : e.getD 6 0 = LAY) (h9 : e.getD 9 0 = a)
    (h13 : e.getD 13 0 = ls) (h14 : e.getD 14 0 = 17 ^ lay.SP) (h15 : e.getD 15 0 = 2 ^ lay.RL)
    (h16 : e.getD 16 0 = lsp) (h17 : e.getD 17 0 = r)
    (hls : ls = a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS)
    (hlspd : lsp = ls / 2 ^ lay.RL % 17 ^ lay.SP)
    (hC3 : ν (CTX + 3) = FR) (hCk : ν (CTX + kC) = CXb) (hC7 : ν (CTX + 7) = MT)
    (hCP : CTX + 8 ≤ PB) (hkC : CTX + kC < PB) (hFR : FR ≤ S) (hOT : sr2lagOffT lay ≤ X)
    (hXB : CXb + r * lay.dX ≤ S) (hMT : MT ≤ S) (hrX : r ≤ X)
    (hLX : LAY ≤ S) (hXa : a ≤ X)
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (hnB : lay.nB ≤ Xc)
    (hQ : ∀ β < lay.nB, sr2lakptKbQ lay β ≤ X) (hCT : sr2lakptKbCapT lay ≤ Xc) (hKXc : sr2lakptKbK lay ≤ Xc) (hXc : Xc ≤ X)
    (hX : 1 ≤ X) (hXS : X ≤ S) (hD : sr2lagDKW lay ≤ X)
    (hlsX : ls ≤ X) (hp14 : 17 ^ lay.SP ≤ X) (hp15 : 2 ^ lay.RL ≤ X)
    (hpm : 2 ^ lay.RL * 17 ^ lay.SP ≤ X) (hpUS : 2 ^ lay.US ≤ X)
    (hJT : lay.JT ≤ lay.dX + lay.SP) (hdXc : 289 * lay.dX + 100 ≤ Xc) (hdsp : lay.dX + lay.SP ≤ Xc)
    (hx : ∀ i < lay.dX, ν (CXb + r * lay.dX + i) = (sr2lakptKbB_xv φ vv a i : ℤ))
    (hd : ∀ j < lay.SP * lay.dX, ν (FR + sr2lagOffT lay + j) = (sr2lakptKbB_dv φ j : ℤ))
    (hdS : ∀ j < lay.SP * lay.dX, sr2lakptKbB_dv φ j ≤ S)
    (hmt : ∀ j < lay.SP * lay.dX, ν (MT + sr2lakptKbB_dv φ j) = ((sr2lakptKbB_dv φ j % 17 : ℕ) : ℤ))
    (hma : ∀ j < lay.SP * lay.dX, MT + sr2lakptKbB_dv φ j < PB)
    (hxa : CXb + r * lay.dX + lay.dX ≤ PB) (hta : FR + sr2lagOffT lay + lay.SP * lay.dX ≤ PB)
    (hlsp : lsp ≤ X) (hdXS : lay.dX ≤ S) (hW : ((S + 64 * X + 400 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (red .sum (ld (add (v 6) (c 0))) (c 0) (sr2lakptPMDKB lay kC)) e
      (sr2lagDKey φ vv a) (100 + Xc * (sr2lakptPMTdk X Xc lay.dX Xc + 50)) := by
  have hWn : ∀ x : ℕ, x ≤ S + 64 * X + 400 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have rH : ∀ e < 28, ν (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) := fun e he =>
    sr2lakqk_seg_hdr hlay he
  have Gn := sr2lakptKb_rd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (k := 6) (b := LAY)
    (o := 0) (y := lay.nB) (by omega) h6v (by rw [rH 0 (by norm_num)]; rfl) (by omega) hPS
    (hWn _ (by omega)) (hWn _ (by omega))
  have hKey : ∀ β, sr2lagKeyB φ vv a β =
      sr2lakptKbN lay β a (sr2lakptKbB_xv φ vv a) (sr2lakptKbB_dv φ) := fun β =>
    sr2lakptKbB_keyB φ vv a β
  have hsum : (∑ β ∈ range lay.nB, (∏ i ∈ range β, if (lay.ty i).dense then sr2lagKW (lay := lay) i else 1) *
      (if (lay.ty β).dense then sr2lakptKbN lay β a (sr2lakptKbB_xv φ vv a) (sr2lakptKbB_dv φ) else 0)) =
      sr2lagDKey φ vv a := by
    unfold sr2lagDKey
    refine sum_congr rfl fun β _ => ?_
    rw [hKey]
  have hDKlt := sr2lgpd_DKey_lt φ vv a
  have G := Sr2lnkrexG.sum (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e)
    (fun β => (∏ i ∈ range β, if (lay.ty i).dense then sr2lagKW (lay := lay) i else 1) *
      (if (lay.ty β).dense then sr2lakptKbN lay β a (sr2lakptKbB_xv φ vv a) (sr2lakptKbB_dv φ) else 0))
    Gn (by have := hWn (lay.nB + 1) (by omega); push_cast at this; exact this)
    (fun β hβ => by
      have hbf := sr2lakptPM_bf (lay := lay) (S := S) (X := X) (Xc := Xc) hβ (hQ β hβ) hJT hdXc hp14
        hdsp hXc hXS
      have hQf := sr2lakptPM_Qf lay β (hQ β hβ)
      have g : ∀ k y, k < 19 → e.getD k 0 = y → (e ++ [β]).getD k 0 = y := fun k y hk hy =>
        sr2lakptPM_g (by omega) hy
      exact sr2lakptPM_dkb (lay := lay) (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (e := e ++ [β])
        (β := β) (CTX := CTX) (LAY := LAY) (a := a) (ls := ls) (lsp := lsp) (r := r) (FR := FR)
        (CXb := CXb) (MT := MT) (X := X) (Xc := Xc) (n := Xc) (NT := lay.SP * lay.dX) (kC := kC)
        (xv := sr2lakptKbB_xv φ vv a) (dv := sr2lakptKbB_dv φ) (by simp [hl])
        (g 3 CTX (by omega) h3) (g 6 LAY (by omega) h6v) (g 9 a (by omega) h9)
        (g 13 ls (by omega) h13) (g 14 _ (by omega) h14) (g 15 _ (by omega) h15)
        (g 16 lsp (by omega) h16) (g 17 r (by omega) h17) (by simp [List.getD_append_right, hl])
        hls hlspd hC3 hCk hC7 hCP hkC hFR hOT hXB hMT hrX hLX hXa hβ hlay hLP hPS hty hnB hQ hCT hKXc
        hXc hX hD hlsX hp14 hp15 hpm hpUS (hbf.1 a ls) hx
        (fun i hi => by unfold sr2lakptKbB_xv; rw [dif_pos hi]; exact ZMod.val_lt _)
        hd hdS hmt hma hbf.2.1 hxa hta hlsp hbf.2.2.1 (by omega) hbf.2.2.2.1 hbf.2.2.2.2.1
        hbf.2.2.2.2.2 hdXS hW)
    (by rw [hsum]; exact hWn _ (by omega))
  rw [hsum] at G
  refine G.mono ?_
  have := Nat.mul_le_mul_right (sr2lakptPMTdk X Xc lay.dX Xc + 50) hnB
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **The uncovered mixed digits** (env length `25`; `20 = JT`, `21 = dX`, `22, 23, 24` as for `KbJ`). -/
theorem sr2lakptPM_menc {lay : Sr2lakLay} {e : List ℕ} {LAY lsp dX TB XB MT X Xc NT : ℕ}
    {xv dv : ℕ → ℕ} (hl : e.length = 25)
    (h6v : e.getD 6 0 = LAY) (h16 : e.getD 16 0 = lsp) (h20 : e.getD 20 0 = lay.JT)
    (h21 : e.getD 21 0 = dX) (h22 : e.getD 22 0 = TB) (h23 : e.getD 23 0 = XB)
    (h24 : e.getD 24 0 = MT) (hdXd : dX = lay.dX) (hNTd : NT = lay.SP * dX)
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLX : LAY ≤ S) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB)
    (hPS : PB ≤ S) (hJT : lay.JT ≤ dX + lay.SP) (hX : 1 ≤ X) (hXc : Xc ≤ X) (hXS : X ≤ S)
    (hdXc : 289 * dX + 100 ≤ Xc) (hdsp : dX + lay.SP ≤ Xc) (hp14 : 17 ^ lay.SP ≤ X)
    (hpNU : 17 ^ (dX + lay.SP - lay.JT) ≤ X)
    (hx : ∀ i < dX, ν (XB + i) = (xv i : ℤ)) (hxl : ∀ i < dX, xv i < 17)
    (hd : ∀ j < NT, ν (TB + j) = (dv j : ℤ)) (hdS : ∀ j < NT, dv j ≤ S)
    (hmt : ∀ j < NT, ν (MT + dv j) = ((dv j % 17 : ℕ) : ℤ)) (hma : ∀ j < NT, MT + dv j < PB)
    (hxa : XB + dX ≤ PB) (hta : TB + NT ≤ PB) (hlsp : lsp ≤ X)
    (hW : ((S + 64 * X + 400 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lakptPMMenc e
      (∑ cc ∈ range (dX + lay.SP - lay.JT), sr2lakptKbJ xv dv lsp dX (lay.JT + cc) * 17 ^ cc)
      (300 + Xc * (sr2lakptKbTc X dX Xc + 50)) := by
  subst hNTd
  have hWn : ∀ x : ℕ, x ≤ S + 64 * X + 400 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have rH : ∀ e < 28, ν (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) := fun e he =>
    sr2lakqk_seg_hdr hlay he
  have hSP' : lay.SP ≤ 17 ^ lay.SP := (Nat.lt_pow_self (by norm_num)).le
  have GSP := sr2lakptKb_rd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (k := 6)
    (b := LAY) (o := 4) (y := lay.SP) (by omega) h6v (by rw [rH 4 (by norm_num)]; rfl) (by omega) hPS
    (hWn _ (by omega)) (hWn _ (by omega))
  have GNU := Sr2lnkrexG.sub (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := e) (k := 21) (by omega) h21 (hWn _ (by omega))) GSP (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 20) (by omega) h20 (hWn _ (by omega)))
  have hnu : dX + lay.SP - lay.JT ≤ Xc := by omega
  have Gs := Sr2lnkrexG.sum (fun cc => sr2lakptKbJ xv dv lsp dX (lay.JT + cc) * 17 ^ cc)
    GNU (by have := hWn (dX + lay.SP - lay.JT + 1) (by omega); push_cast at this; exact this)
    (fun j hj => by
      have hl' : (e ++ [j]).length = 26 := by simp [hl]
      have g : ∀ k y, k < 25 → e.getD k 0 = y → (e ++ [j]).getD k 0 = y := fun k y hk hy =>
        sr2lakptPM_g (by omega) hy
      refine sr2lakptKb_J (e := e ++ [j]) (cc := j) (NT := lay.SP * dX) (X := X) (n := Xc) hl'
        (g 16 lsp (by omega) h16) (g 20 _ (by omega) h20)
        (g 21 _ (by omega) h21) (g 22 TB (by omega) h22)
        (g 23 XB (by omega) h23) (g 24 MT (by omega) h24)
        (by simp [hl]) hx hxl hd hdS hmt hma ?_ hxa hta hPS hlsp ?_ ?_ (by omega) (by omega)
        (by omega) (by omega) (by omega) hW
      · intro hge
        have := Nat.mul_le_mul_right dX (show lay.JT + j - dX + 1 ≤ lay.SP by omega)
        rw [Nat.add_mul, one_mul] at this; exact this
      · intro hge
        have : 17 ^ (lay.JT + j - dX) ≤ 17 ^ lay.SP :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have : 17 ^ (j + 1) ≤ 17 ^ (dX + lay.SP - lay.JT) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega)
    (hWn _ (by
      have hJ : ∀ cc, sr2lakptKbJ xv dv lsp dX (lay.JT + cc) < 17 := fun cc => by
        unfold sr2lakptKbJ; split_ifs with h
        · exact hxl _ h
        · exact Nat.mod_lt _ (by norm_num)
      have := sr2lakptKb_enc_lt' (fun cc => sr2lakptKbJ xv dv lsp dX (lay.JT + cc))
        (dX + lay.SP - lay.JT) (fun cc _ => hJ cc)
      omega))
  refine Gs.mono ?_
  have := Nat.mul_le_mul_right (sr2lakptKbTc X dX Xc + 50) hnu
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
# W16(a) affine kind RAM, point data: the `MPRE` fill (`ModSr2LayAffineKindRamFrPtsPtM`)

Prefix `sr2lakptPM`.

The fill is a two-index fill with `n1 = numR`, `n2 = numJ`, `nc = 1`:
`MPRE[v·numJ + j] = (j / nP · Q + Mid(v, π j)) % max 1 ((numJ / nP + 1) · Q)` with `Q = 2^RL · 17^NU ·
DKW`, i.e. `sr2lagPts.mpre`. Expression `sr2lakptPME` (in `…PtMa`), time `sr2lakptPMT lay Xc B`.
Hypotheses: `hCap : KbCap + PMK ≤ Xc`, `hXc : Xc ≤ B`, `hBn : numR·nP + numJ + numR·numJ ≤ B`,
`hBQ : (numJ / nP + 1) · Q ≤ B` (`Q` layout-only).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-- The word-bound constant (nothing beyond `sr2lakptKbCap`). -/
def sr2lakptPMK (lay : Sr2lakLay) : ℕ := 0

/-- The radix `Q = 2^RL · 17^NU · DKW` of the `MPRE` payload. -/
def sr2lakptPMQ (lay : Sr2lakLay) : ℕ :=
  2 ^ lay.RL * 17 ^ sr2lagNU (lay := lay) * sr2lagDKW lay

/-- The time of the tail (after the key prelude). -/
def sr2lakptPMTr (lay : Sr2lakLay) (Xc B : ℕ) : ℕ :=
  sr2lnkrexmLdT B B * 3 + 20000 + 2000 * Xc + Xc * (1000 + 200 * Xc) +
    Xc * (sr2lakptPMTdk B Xc lay.dX Xc + 50) + Xc * (sr2lakptKbTc B lay.dX Xc + 50)

/-- The time of the expression. -/
def sr2lakptPMT (lay : Sr2lakLay) (Xc B : ℕ) : ℕ :=
  sr2lnkrexmLdT B B * 6 + sr2lakptPMTr lay Xc B + 5000 + 300 * Xc

section Val

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lakptPM_mid_eq {lay : Sr2lakLay} (φ : Sr2lakDig lay) (vv a : ℕ) :
    sr2lagMid φ vv a =
      ((a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS % 2 ^ lay.RL) *
          17 ^ (lay.dX + lay.SP - lay.JT) +
        ∑ cc ∈ range (lay.dX + lay.SP - lay.JT), sr2lakptKbJ (sr2lakptKbB_xv φ vv a)
          (sr2lakptKbB_dv φ)
          (a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS / 2 ^ lay.RL % 17 ^ lay.SP)
          lay.dX (lay.JT + cc) * 17 ^ cc) * sr2lagDKW lay + sr2lagDKey φ vv a := by
  unfold sr2lagMid sr2lagEnc17 sr2lagLabS sr2lagNU
  rw [← pow_add, ← pow_add]
  congr 3
  refine sum_congr rfl fun cc _ => ?_
  congr 1
  rw [sr2lakptKbM_Mval φ _ _ (sr2lakptKbB_xv φ vv a)
    (fun d => a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS / 2 ^ lay.RL % 17 ^ lay.SP / 17 ^ d % 17)
    (fun l h => by simp [sr2lakptKbB_xv, h]) (fun d => sr2lakptKbM_SPd _ _)]
  unfold sr2lakptKbJ sr2lakptKbB_dv
  simp only [add_assoc]

theorem sr2lakptPM_arith {t P Mc DW DK Ls jq jN X : ℕ} (hLs : Ls < t) (hMc : Mc < P) (hDK : DK < DW)
    (hDW : 1 ≤ DW) (hj : jq ≤ jN) (hQ : (jN + 1) * (t * P * DW) ≤ X) :
    t * P ≤ X ∧ t * P * DW ≤ X ∧ jq * (t * P * DW) ≤ X ∧ Ls * P ≤ X ∧ Ls * P + Mc ≤ X ∧
    (Ls * P + Mc) * DW ≤ X ∧ (Ls * P + Mc) * DW + DK ≤ X ∧
    jq * (t * P * DW) + ((Ls * P + Mc) * DW + DK) ≤ X := by
  have hA := sr2lnkf_mul_add_lt hLs hMc
  have hMid := sr2lnkf_mul_add_lt hA hDK
  have h1 : t * P ≤ t * P * DW := Nat.le_mul_of_pos_right _ hDW
  have h2 : (jq + 1) * (t * P * DW) ≤ (jN + 1) * (t * P * DW) := Nat.mul_le_mul_right _ (by omega)
  have h3 : (jq + 1) * (t * P * DW) = jq * (t * P * DW) + t * P * DW := by ring
  have h4 : Ls * P + Mc ≤ (Ls * P + Mc) * DW := Nat.le_mul_of_pos_right _ hDW
  have h5 : t * P * DW ≤ (jN + 1) * (t * P * DW) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- **The tail of the `MPRE` expression** (env length `17`). -/
theorem sr2lakptPM_rest {lay : Sr2lakLay} (φ : Sr2lakDig lay) {e : List ℕ}
    {vv j nP numJ CTX LAY a ls lsp FR CXb MT X Xc kC : ℕ} (hl : e.length = 17)
    (h3 : e.getD 3 0 = CTX) (h5 : e.getD 5 0 = j) (h6v : e.getD 6 0 = LAY) (h7 : e.getD 7 0 = nP)
    (h9 : e.getD 9 0 = a) (h13 : e.getD 13 0 = ls) (h14 : e.getD 14 0 = 17 ^ lay.SP)
    (h15 : e.getD 15 0 = 2 ^ lay.RL) (h16 : e.getD 16 0 = lsp)
    (hls : ls = a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS)
    (hlspd : lsp = ls / 2 ^ lay.RL % 17 ^ lay.SP)
    (hC0 : ν CTX = vv) (hC3 : ν (CTX + 3) = FR) (hCk : ν (CTX + kC) = CXb) (hC7 : ν (CTX + 7) = MT)
    (hCP : CTX + 40 ≤ PB) (hkC : kC < 40) (hFR : FR ≤ S) (hOT : sr2lagOffT lay ≤ X)
    (hXB : CXb + (vv * nP + a) * lay.dX ≤ S) (hMT : MT ≤ S) (hr : vv * nP + a ≤ X)
    (hvvX : vv ≤ X) (hnPX : nP ≤ X) (hnP1 : 1 ≤ nP) (hjX : j ≤ X) (hj : j < numJ)
    (hLX : LAY ≤ S) (hXa : a ≤ X)
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (hnB : lay.nB ≤ Xc)
    (hQ : ∀ β < lay.nB, sr2lakptKbQ lay β ≤ X) (hCT : sr2lakptKbCapT lay ≤ Xc) (hKXc : sr2lakptKbK lay ≤ Xc) (hXc : Xc ≤ X)
    (hX : 1 ≤ X) (hXS : X ≤ S) (hQB : (numJ / nP + 1) * sr2lakptPMQ lay ≤ X)
    (hlsX : ls ≤ X) (hp14 : 17 ^ lay.SP ≤ X) (hp15 : 2 ^ lay.RL ≤ X)
    (hpm : 2 ^ lay.RL * 17 ^ lay.SP ≤ X) (hpUS : 2 ^ lay.US ≤ X)
    (hJT : lay.JT ≤ lay.dX + lay.SP) (hdXc : 289 * lay.dX + 100 ≤ Xc) (hdsp : lay.dX + lay.SP ≤ Xc)
    (hx : ∀ i < lay.dX, ν (CXb + (vv * nP + a) * lay.dX + i) = (sr2lakptKbB_xv φ vv a i : ℤ))
    (hd : ∀ j < lay.SP * lay.dX, ν (FR + sr2lagOffT lay + j) = (sr2lakptKbB_dv φ j : ℤ))
    (hdS : ∀ j < lay.SP * lay.dX, sr2lakptKbB_dv φ j ≤ S)
    (hmt : ∀ j < lay.SP * lay.dX, ν (MT + sr2lakptKbB_dv φ j) = ((sr2lakptKbB_dv φ j % 17 : ℕ) : ℤ))
    (hma : ∀ j < lay.SP * lay.dX, MT + sr2lakptKbB_dv φ j < PB)
    (hxa : CXb + (vv * nP + a) * lay.dX + lay.dX ≤ PB)
    (hta : FR + sr2lagOffT lay + lay.SP * lay.dX ≤ PB)
    (hlsp : lsp ≤ X) (hdXS : lay.dX ≤ S) (hW : ((S + 64 * X + 400 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptPMRest lay kC) e
      (j / nP * sr2lakptPMQ lay + sr2lagMid φ vv a) (sr2lakptPMTr lay Xc X) := by
  have hKX := le_trans hKXc hXc
  have hWn : ∀ x : ℕ, x ≤ S + 64 * X + 400 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hSW : (S : ℤ) ≤ W := hWn _ (by omega)
  have hW32 : ((32 * X + 64 : ℕ) : ℤ) ≤ W := hWn _ (by omega)
  have rH : ∀ e < 28, ν (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) := fun e he =>
    sr2lakqk_seg_hdr hlay he
  have hFRb : ∀ x ≤ S, (x : ℤ) ≤ W := fun x hx => hWn _ (by omega)
  have hSP' : lay.SP ≤ 17 ^ lay.SP := (Nat.lt_pow_self (by norm_num)).le
  have hp1 : 0 < 2 ^ lay.RL := by positivity
  have hp2 : 0 < 17 ^ (lay.dX + lay.SP - lay.JT) := by positivity
  have hDKWpos : 0 < sr2lagDKW lay := by
    unfold sr2lagDKW
    exact Finset.prod_pos fun β _ => by
      split_ifs
      · unfold sr2lagKW; positivity
      · exact one_pos
  -- the radix and the bounds
  have hQdef : sr2lakptPMQ lay = 2 ^ lay.RL * 17 ^ (lay.dX + lay.SP - lay.JT) * sr2lagDKW lay := rfl
  have hQX : sr2lakptPMQ lay ≤ X :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hQB
  have hDX : sr2lagDKW lay ≤ X := le_trans (by rw [hQdef]; exact Nat.le_mul_of_pos_left _ (by positivity)) hQX
  have hPX : 17 ^ (lay.dX + lay.SP - lay.JT) ≤ X := le_trans (by
    rw [hQdef]
    exact le_trans (Nat.le_mul_of_pos_left _ hp1) (Nat.le_mul_of_pos_right _ hDKWpos)) hQX
  have hr' : vv * nP + a ≤ X := hr
  -- let 17
  have G17 := Sr2lnkrexG.add (Sr2lnkrexG.mul (Sr2lnkrexG.ldv (x := CTX) (Sr2lnkrexG.vat (W := W)
    (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (k := 3) (by omega) h3 (hWn _ (by omega)))
    (by omega) (Or.inl (by omega)) hC0 (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 7) (by omega) h7 (hWn _ (by omega))) (hWn _ (by
      have : vv * nP ≤ vv * nP + a := Nat.le_add_right _ _
      omega)))
    (Sr2lnkrexG.vat (k := 9) (by omega) h9 (hWn _ (by omega))) (hWn _ (by omega))
  set e18 := e ++ [vv * nP + a] with he18
  have hg18 : ∀ k y, k < 17 → e.getD k 0 = y → e18.getD k 0 = y := fun k y hk hy =>
    sr2lakptPM_g (by omega) hy
  have hl18 : e18.length = 18 := by simp [he18, hl]
  have G18 := sr2lakptPM_dkw (lay := lay) (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (e := e18)
    (LAY := LAY) (X := X) (Xc := Xc) hl18 (hg18 6 LAY (by omega) h6v) hLX hlay hLP hPS hty hnB hQ hCT hKXc
    hXc hX hDX hW
  set e19 := e18 ++ [sr2lagDKW lay] with he19
  have hg19 : ∀ k y, k < 17 → e.getD k 0 = y → e19.getD k 0 = y := fun k y hk hy =>
    sr2lakptPM_g (by omega) (hg18 k y hk hy)
  have hl19 : e19.length = 19 := by simp [he19, hl18]
  have h17 : e19.getD 17 0 = vv * nP + a := by
    simp [he19, he18, hl, List.getD_append_right]
  have G19 := sr2lakptPM_dkey (lay := lay) φ (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (e := e19)
    (vv := vv) (CTX := CTX) (LAY := LAY) (a := a) (ls := ls) (lsp := lsp) (r := vv * nP + a)
    (FR := FR) (CXb := CXb) (MT := MT) (X := X) (Xc := Xc) (kC := kC) hl19
    (hg19 3 CTX (by omega) h3) (hg19 6 LAY (by omega) h6v) (hg19 9 a (by omega) h9)
    (hg19 13 ls (by omega) h13) (hg19 14 _ (by omega) h14) (hg19 15 _ (by omega) h15)
    (hg19 16 lsp (by omega) h16) h17 hls hlspd hC3 hCk hC7 (by omega) (by omega) hFR hOT hXB hMT hr'
    hLX hXa hlay hLP hPS hty hnB hQ hCT hKXc hXc hX hXS hDX hlsX hp14 hp15 hpm hpUS hJT hdXc hdsp hx hd
    hdS hmt hma hxa hta hlsp hdXS hW
  set e20 := e19 ++ [sr2lagDKey φ vv a] with he20
  have hg20 : ∀ k y, k < 17 → e.getD k 0 = y → e20.getD k 0 = y := fun k y hk hy =>
    sr2lakptPM_g (by omega) (hg19 k y hk hy)
  have hl20 : e20.length = 20 := by simp [he20, hl19]
  have G20 := sr2lakptKb_rd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e20) (k := 6)
    (b := LAY) (o := 27) (y := lay.JT) (by omega) (hg20 6 LAY (by omega) h6v)
    (by rw [rH 27 (by norm_num)]; rfl) (by omega) hPS hSW (hWn _ (by omega))
  set e21 := e20 ++ [lay.JT] with he21
  have hl21 : e21.length = 21 := by simp [he21, hl20]
  have hg21 : ∀ k y, k < 17 → e.getD k 0 = y → e21.getD k 0 = y := fun k y hk hy =>
    sr2lakptPM_g (by omega) (hg20 k y hk hy)
  have G21 := sr2lakptKb_rd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e21) (k := 6)
    (b := LAY) (o := 1) (y := lay.dX) (by simp [he21, hl20]) (hg21 6 LAY (by omega) h6v)
    (by rw [rH 1 (by norm_num)]; rfl) (by omega) hPS hSW (hWn _ (by omega))
  set e22 := e21 ++ [lay.dX] with he22
  have hl22 : e22.length = 22 := by simp [he22, hl21]
  have hg22 : ∀ k y, k < 17 → e.getD k 0 = y → e22.getD k 0 = y := fun k y hk hy =>
    sr2lakptPM_g (by omega) (hg21 k y hk hy)
  have G22 := Sr2lnkrexG.add (sr2lakptKb_rd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e22)
    (k := 3) (b := CTX) (o := 3) (y := FR) (by simp [he22, he21, hl20]) (hg22 3 CTX (by omega) h3)
    hC3 (by omega) hPS hSW (hFRb _ hFR))
    (sr2lakptKb_rd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e22) (k := 6)
      (b := LAY) (o := 13) (y := sr2lagOffT lay) (by simp [he22, he21, hl20]) (hg22 6 LAY (by omega) h6v)
      (by rw [rH 13 (by norm_num)]; rfl) (by omega) hPS hSW (hWn _ (by omega)))
    (hWn _ (by omega))
  set e23 := e22 ++ [FR + sr2lagOffT lay] with he23
  have hl23 : e23.length = 23 := by simp [he23, hl22]
  have hg23 : ∀ k y, k < 17 → e.getD k 0 = y → e23.getD k 0 = y := fun k y hk hy =>
    sr2lakptPM_g (by omega) (hg22 k y hk hy)
  have h17' : e23.getD 17 0 = vv * nP + a := by
    simp [he23, he22, he21, he20, he19, he18, hl, List.getD_append_right]
  have h21' : e23.getD 21 0 = lay.dX := by
    simp [he23, he22, he21, he20, he19, he18, hl, List.getD_append_right]
  have G23 := Sr2lnkrexG.add (sr2lakptKb_rd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e23)
    (k := 3) (b := CTX) (o := kC) (y := CXb) (by simp [he23, he22, he21, hl20]) (hg23 3 CTX (by omega) h3)
    hCk (by omega) hPS hSW (hFRb _ (by omega)))
    (Sr2lnkrexG.mul (Sr2lnkrexG.vat (k := 17) (by simp [he23, he22, he21, hl20]) h17'
      (hWn _ (by omega)))
      (Sr2lnkrexG.vat (k := 21) (by simp [he23, he22, he21, hl20]) h21' (hWn _ (by omega)))
      (hWn _ (by omega)))
    (hWn _ (by omega))
  set e24 := e23 ++ [CXb + (vv * nP + a) * lay.dX] with he24
  have hl24 : e24.length = 24 := by simp [he24, hl23]
  have hg24 : ∀ k y, k < 17 → e.getD k 0 = y → e24.getD k 0 = y := fun k y hk hy =>
    sr2lakptPM_g (by omega) (hg23 k y hk hy)
  have G24 := sr2lakptKb_rd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e24) (k := 3)
    (b := CTX) (o := 7) (y := MT) (by simp [he24, he23, he22, he21, hl20]) (hg24 3 CTX (by omega) h3)
    hC7 (by omega) hPS hSW (hFRb _ hMT)
  set e25 := e24 ++ [MT] with he25
  have hg25 : ∀ k y, k < 17 → e.getD k 0 = y → e25.getD k 0 = y := fun k y hk hy =>
    sr2lakptPM_g (by omega) (hg24 k y hk hy)
  have hl25 : e25.length = 25 := by simp [he25, he24, he23, he22, he21, hl20]
  have h20 : e25.getD 20 0 = lay.JT := by
    simp [he25, he24, he23, he22, he21, he20, he19, he18, hl, List.getD_append_right]
  have h21 : e25.getD 21 0 = lay.dX := by
    simp [he25, he24, he23, he22, he21, he20, he19, he18, hl, List.getD_append_right]
  have h22 : e25.getD 22 0 = FR + sr2lagOffT lay := by
    simp [he25, he24, he23, he22, he21, he20, he19, he18, hl, List.getD_append_right]
  have h23 : e25.getD 23 0 = CXb + (vv * nP + a) * lay.dX := by
    simp [he25, he24, he23, he22, he21, he20, he19, he18, hl, List.getD_append_right]
  have h24 : e25.getD 24 0 = MT := by
    simp [he25, he24, he23, he22, he21, he20, he19, he18, hl, List.getD_append_right]
  have GM := sr2lakptPM_menc (lay := lay) (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (e := e25)
    (LAY := LAY) (lsp := lsp) (dX := lay.dX) (TB := FR + sr2lagOffT lay)
    (XB := CXb + (vv * nP + a) * lay.dX) (MT := MT) (X := X) (Xc := Xc) (NT := lay.SP * lay.dX)
    (xv := sr2lakptKbB_xv φ vv a) (dv := sr2lakptKbB_dv φ) hl25 (hg25 6 LAY (by omega) h6v)
    (hg25 16 lsp (by omega) h16) h20 h21 h22 h23 h24 rfl rfl hlay hLX hLP hPS hJT hX hXc hXS hdXc hdsp
    hp14 hPX hx (fun i hi => by unfold sr2lakptKbB_xv; rw [dif_pos hi]; exact ZMod.val_lt _)
    hd hdS hmt hma hxa hta hlsp hW
  set e26 := e25 ++ [∑ cc ∈ range (lay.dX + lay.SP - lay.JT),
    sr2lakptKbJ (sr2lakptKbB_xv φ vv a) (sr2lakptKbB_dv φ) lsp lay.dX (lay.JT + cc) * 17 ^ cc]
    with he26
  have hg26 : ∀ k y, k < 17 → e.getD k 0 = y → e26.getD k 0 = y := fun k y hk hy =>
    sr2lakptPM_g (by omega) (hg25 k y hk hy)
  have hl26 : e26.length = 26 := by simp [he26, hl25]
  have h25 : e26.getD 25 0 = ∑ cc ∈ range (lay.dX + lay.SP - lay.JT),
      sr2lakptKbJ (sr2lakptKbB_xv φ vv a) (sr2lakptKbB_dv φ) lsp lay.dX (lay.JT + cc) * 17 ^ cc := by
    simp [he26, hl25, List.getD_append_right]
  have h18' : e26.getD 18 0 = sr2lagDKW lay := by
    simp [he26, he25, he24, he23, he22, he21, he20, he19, he18, hl, List.getD_append_right]
  have h19' : e26.getD 19 0 = sr2lagDKey φ vv a := by
    simp [he26, he25, he24, he23, he22, he21, he20, he19, he18, hl, List.getD_append_right]
  have h20' : e26.getD 20 0 = lay.JT := by
    simp [he26, he25, he24, he23, he22, he21, he20, he19, he18, hl, List.getD_append_right]
  have h21'' : e26.getD 21 0 = lay.dX := by
    simp [he26, he25, he24, he23, he22, he21, he20, he19, he18, hl, List.getD_append_right]
  -- the final expression
  have hvt : ∀ (env : List ℕ) (k y : ℕ), k < env.length → env.getD k 0 = y → y ≤ X →
      Sr2lnkrexG W S PB D ν (v k) env y 15 := fun env k y hk hy hyX =>
    Sr2lnkrexG.vat hk hy (hWn _ (by omega))
  have GSP := sr2lakptKb_rd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e26) (k := 6)
    (b := LAY) (o := 4) (y := lay.SP) (by omega) (hg26 6 LAY (by omega) h6v)
    (by rw [rH 4 (by norm_num)]; rfl) (by omega) hPS hSW (hWn _ (by omega))
  have GNU := Sr2lnkrexG.sub (Sr2lnkrexG.add (hvt e26 21 lay.dX (by omega) h21'' (by omega)) GSP
    (hWn _ (by omega))) (hvt e26 20 lay.JT (by omega) h20' (by omega))
  have GP := sr2lakptKb_p17 (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e26) GNU
    (hWn _ (by omega))
  -- numerics
  have hJl : ∀ cc, sr2lakptKbJ (sr2lakptKbB_xv φ vv a) (sr2lakptKbB_dv φ) lsp lay.dX (lay.JT + cc) < 17 :=
    fun cc => by
      unfold sr2lakptKbJ; split_ifs with h
      · unfold sr2lakptKbB_xv; rw [dif_pos h]; exact ZMod.val_lt _
      · exact Nat.mod_lt _ (by norm_num)
  have hMcl : ∑ cc ∈ range (lay.dX + lay.SP - lay.JT),
      sr2lakptKbJ (sr2lakptKbB_xv φ vv a) (sr2lakptKbB_dv φ) lsp lay.dX (lay.JT + cc) * 17 ^ cc <
      17 ^ (lay.dX + lay.SP - lay.JT) :=
    sr2lakptKb_enc_lt' (fun cc => sr2lakptKbJ (sr2lakptKbB_xv φ vv a)
    (sr2lakptKbB_dv φ) lsp lay.dX (lay.JT + cc)) _ (fun cc _ => hJl cc)
  have hDKl := sr2lgpd_DKey_lt φ vv a
  have hLs : ls % 2 ^ lay.RL < 2 ^ lay.RL := Nat.mod_lt _ hp1
  have hmeq := sr2lakptPM_mid_eq φ vv a
  rw [← hls, ← hlspd] at hmeq
  have hnu : lay.dX + lay.SP - lay.JT ≤ Xc := by omega
  have hDK_X : sr2lagDKey φ vv a ≤ X := by omega
  have hMcX : ∑ cc ∈ range (lay.dX + lay.SP - lay.JT),
      sr2lakptKbJ (sr2lakptKbB_xv φ vv a) (sr2lakptKbB_dv φ) lsp lay.dX (lay.JT + cc) * 17 ^ cc ≤ X := by
    omega
  rw [hQdef] at hQB
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := sr2lakptPM_arith hLs hMcl hDKl hDKWpos
    (Nat.div_le_div_right hj.le) hQB
  have hvt' := hvt
  -- the final expression
  have F1 := sr2lakptKbB_ldiv (X := X) (ℓ := 26) hl26 (hvt e26 5 j (by omega) (hg26 5 j (by omega) h5) hjX)
    (hvt (e26 ++ [j]) 7 nP (by simp [hl26]) (sr2lakptPM_g (by omega) (hg26 7 nP (by omega) h7)) hnPX)
    hnP1 hjX hnPX hW32
  have F2a := Sr2lnkrexG.mul (hvt e26 15 (2 ^ lay.RL) (by omega) (hg26 15 _ (by omega) h15)
    hp15) GP (hWn _ (by omega))
  have F2 := Sr2lnkrexG.mul F2a (hvt e26 18 (sr2lagDKW lay) (by omega) h18' hDX) (hWn _ (by omega))
  have F3 := Sr2lnkrexG.mul F1 F2 (hWn _ (by omega))
  have L := sr2lakptKbB_lmd (X := X) (ℓ := 26) hl26 (hvt e26 13 ls (by omega) (hg26 13 ls (by omega) h13) hlsX)
    (hvt (e26 ++ [ls]) 15 (2 ^ lay.RL) (by simp [hl26])
      (sr2lakptPM_g (by omega) (hg26 15 _ (by omega) h15)) hp15)
    hp1 hlsX hp15 hW32
  have LP := Sr2lnkrexG.mul L GP (hWn _ (by omega))
  have AA := Sr2lnkrexG.add LP (hvt e26 25 _ (by omega) h25 hMcX) (hWn _ (by omega))
  have M1 := Sr2lnkrexG.mul AA (hvt e26 18 (sr2lagDKW lay) (by omega) h18' hDX) (hWn _ (by omega))
  have M2 := Sr2lnkrexG.add M1 (hvt e26 19 (sr2lagDKey φ vv a) (by omega) h19' hDK_X) (hWn _ (by omega))
  have Gfin := Sr2lnkrexG.add F3 M2 (hWn _ (by omega))
  have hval : j / nP * (2 ^ lay.RL * 17 ^ (lay.dX + lay.SP - lay.JT) * sr2lagDKW lay) +
      (((ls % 2 ^ lay.RL) * 17 ^ (lay.dX + lay.SP - lay.JT) + ∑ cc ∈ range (lay.dX + lay.SP - lay.JT),
      sr2lakptKbJ (sr2lakptKbB_xv φ vv a) (sr2lakptKbB_dv φ) lsp lay.dX (lay.JT + cc) * 17 ^ cc) *
        sr2lagDKW lay + sr2lagDKey φ vv a) = j / nP * sr2lakptPMQ lay + sr2lagMid φ vv a := by
    rw [hmeq, hQdef]
  rw [hval] at Gfin
  have G := Sr2lnkrexG.lett G17 (Sr2lnkrexG.lett G18 (Sr2lnkrexG.lett G19 (Sr2lnkrexG.lett G20
    (Sr2lnkrexG.lett G21 (Sr2lnkrexG.lett G22 (Sr2lnkrexG.lett G23 (Sr2lnkrexG.lett G24
    (Sr2lnkrexG.lett GM Gfin))))))))
  refine G.mono ?_
  have hn1 := Nat.mul_le_mul_right 60 hnu
  unfold sr2lakptPMTr
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- **The `MPRE` expression** at a point (env `[nc, OUT, PB, CTX, c]`). -/
theorem sr2lakptPM_val {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {nc OUT CTX c vv j nP numJ LAY FR MT CXb POOL a X Xc kC : ℕ}
    (hC0 : ν CTX = vv) (hC1 : ν (CTX + 1) = j) (hC2 : ν (CTX + 2) = LAY) (hC3 : ν (CTX + 3) = FR)
    (hC7 : ν (CTX + 7) = MT) (hC15 : ν (CTX + 15) = POOL) (hC18 : ν (CTX + 18) = nP)
    (hCk : ν (CTX + kC) = CXb) (hpool : ν (POOL + j) = a)
    (hCP : CTX + 40 ≤ PB) (hkC : kC < 40) (hFR : FR ≤ S) (hOT : sr2lagOffT lay ≤ X)
    (hXB : CXb + (vv * nP + a) * lay.dX ≤ S) (hMT : MT ≤ S) (hr : vv * nP + a ≤ X)
    (hvvX : vv ≤ X) (hnPX : nP ≤ X) (hnP1 : 1 ≤ nP) (hjX : j ≤ X) (hj : j < numJ)
    (hPOOL : POOL + numJ ≤ PB)
    (hLX : LAY ≤ S) (hXa : a ≤ X)
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (hnB : lay.nB ≤ Xc)
    (hQ : ∀ β < lay.nB, sr2lakptKbQ lay β ≤ X) (hCT : sr2lakptKbCapT lay ≤ Xc) (hKXc : sr2lakptKbK lay ≤ Xc) (hXc : Xc ≤ X)
    (hX : 1 ≤ X) (hXS : X ≤ S) (hQB : (numJ / nP + 1) * sr2lakptPMQ lay ≤ X)
    (hlab : lay.labS ≤ X) (hp10 : 2 ^ (lay.US + lay.OS + lay.FS) ≤ X)
    (hp14 : 17 ^ lay.SP ≤ X) (hp15 : 2 ^ lay.RL ≤ X)
    (hpm : 2 ^ lay.RL * 17 ^ lay.SP ≤ X) (hpUS : 2 ^ lay.US ≤ X)
    (hJT : lay.JT ≤ lay.dX + lay.SP) (hdXc : 289 * lay.dX + 100 ≤ Xc) (hdsp : lay.dX + lay.SP ≤ Xc)
    (hx : ∀ i < lay.dX, ν (CXb + (vv * nP + a) * lay.dX + i) = (sr2lakptKbB_xv φ vv a i : ℤ))
    (hd : ∀ j < lay.SP * lay.dX, ν (FR + sr2lagOffT lay + j) = (sr2lakptKbB_dv φ j : ℤ))
    (hdS : ∀ j < lay.SP * lay.dX, sr2lakptKbB_dv φ j ≤ S)
    (hmt : ∀ j < lay.SP * lay.dX, ν (MT + sr2lakptKbB_dv φ j) = ((sr2lakptKbB_dv φ j % 17 : ℕ) : ℤ))
    (hma : ∀ j < lay.SP * lay.dX, MT + sr2lakptKbB_dv φ j < PB)
    (hxa : CXb + (vv * nP + a) * lay.dX + lay.dX ≤ PB)
    (hta : FR + sr2lagOffT lay + lay.SP * lay.dX ≤ PB)
    (hdXS : lay.dX ≤ S) (hW : ((S + 64 * X + 400 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptPME lay kC) [nc, OUT, PB, CTX, c]
      (j / nP * sr2lakptPMQ lay + sr2lagMid φ vv a) (sr2lakptPMT lay Xc X) := by
  have hWn : ∀ x : ℕ, x ≤ S + 64 * X + 400 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hSW : (S : ℤ) ≤ W := hWn _ (by omega)
  have hlsX : a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS ≤ X :=
    le_trans (Nat.mod_le _ _) (le_trans (Nat.div_le_self _ _) hXa)
  have hlsX' : a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS ≤ X := hlsX
  have hlspX : a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS / 2 ^ lay.RL % 17 ^ lay.SP ≤ X :=
    le_trans (Nat.mod_le _ _) (le_trans (Nat.div_le_self _ _) hlsX)
  have hrest := sr2lakptPM_rest (lay := lay) φ (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (e := [nc, OUT, PB, CTX, c, j, LAY, nP, POOL, a, 2 ^ (lay.US + lay.OS + lay.FS),
      a / 2 ^ (lay.US + lay.OS + lay.FS), lay.labS, a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS,
      17 ^ lay.SP, 2 ^ lay.RL,
      a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS / 2 ^ lay.RL % 17 ^ lay.SP])
    (vv := vv) (j := j) (nP := nP) (numJ := numJ) (CTX := CTX) (LAY := LAY) (a := a)
    (FR := FR) (CXb := CXb) (MT := MT) (X := X) (Xc := Xc) (kC := kC)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rfl rfl hC0 hC3 hCk hC7 hCP hkC hFR hOT hXB hMT hr hvvX hnPX hnP1 hjX hj hLX hXa hlay hLP hPS
    hty hnB hQ hCT hKXc hXc hX hXS hQB hlsX hp14 hp15 hpm hpUS hJT hdXc hdsp hx hd hdS hmt hma hxa hta
    hlspX hdXS hW
  have Hh := sr2lakptKbB_head' (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (lay := lay) (nc := nc)
    (OUT := OUT) (CTX := CTX) (β := c) (r := j) (a := a) (LAY := LAY) (X := X) (Xc := Xc)
    hlay hLP hPS hXa hp10 hlab hp14 hp15 hX hXc
    (by unfold sr2lakptKbCapT at hCT; omega) (by unfold sr2lakptKbCapT at hCT; omega)
    (by unfold sr2lakptKbCapT at hCT; omega) hW nP POOL _ _ _ hrest
  have G5 := sr2lakptKb_rd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := [nc, OUT, PB, CTX, c])
    (k := 3) (b := CTX) (o := 1) (y := j) (by simp) (by simp) hC1 (by omega) hPS hSW (hWn _ (by omega))
  have G6 := sr2lakptKb_rd (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [nc, OUT, PB, CTX, c] ++ [j])
    (k := 3) (b := CTX) (o := 2) (y := LAY) (by simp) (by simp) hC2 (by omega) hPS hSW (hWn _ (by omega))
  have G7 := sr2lakptKb_rd (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [nc, OUT, PB, CTX, c] ++ [j] ++ [LAY])
    (k := 3) (b := CTX) (o := 18) (y := nP) (by simp) (by simp) hC18 (by omega) hPS hSW (hWn _ (by omega))
  have G8 := sr2lakptKb_rd (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [nc, OUT, PB, CTX, c] ++ [j] ++ [LAY] ++ [nP])
    (k := 3) (b := CTX) (o := 15) (y := POOL) (by simp) (by simp) hC15 (by omega) hPS hSW
    (hWn _ (by omega))
  have G9 := Sr2lnkrexG.ldv (x := POOL + j) (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S)
    (PB := PB) (D := D) (ν := ν) (env := [nc, OUT, PB, CTX, c] ++ [j] ++ [LAY] ++ [nP] ++ [POOL])
    (k := 8) (y := POOL) (by simp) (by simp) (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 5) (y := j) (by simp) (by simp) (hWn _ (by omega))) (hWn _ (by omega)))
    (by omega) (Or.inl (by omega)) hpool (hWn _ (by omega))
  have G := Sr2lnkrexG.lett G5 (Sr2lnkrexG.lett G6 (Sr2lnkrexG.lett G7 (Sr2lnkrexG.lett G8
    (Sr2lnkrexG.lett G9 Hh))))
  refine G.mono ?_
  unfold sr2lakptPMT
  omega


set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- **The `MPRE` fill** (`Xc` form). -/
theorem sr2lakptPM_fill {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP : ℕ}
    (π : Fin numJ → Fin nP) {lim : Limits} {P : Program}
    {p iX iE iDiv iPow iLog d : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    {kC : ℕ}
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptPME lay kC)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {TAB PB CTX LAY FR MT CXP POOL R B Xc : ℕ}
    (hC2 : μ (CTX + 2) = (LAY : ℤ)) (hC3 : μ (CTX + 3) = (FR : ℤ)) (hC7 : μ (CTX + 7) = (MT : ℤ))
    (hC15 : μ (CTX + 15) = (POOL : ℤ)) (hC18 : μ (CTX + 18) = (nP : ℤ))
    (hCk : μ (CTX + kC) = (CXP : ℤ)) (hkC : kC < 40) (hkC2 : 2 ≤ kC)
    (hlay : Seg μ LAY (sr2lakqLay lay))
    (hfr : ∀ i < sr2lagND lay, μ (FR + i) = (sr2lagD φ i : ℤ))
    (hmt : ∀ i < R, μ (MT + i) = ((i % 17 : ℕ) : ℤ))
    (hpool : ∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ))
    (hcx : ∀ v < numR, ∀ a < nP, ∀ i (h : i < lay.dX),
      μ (CXP + (v * nP + a) * lay.dX + i) = ((sr2lagCX φ (sr2lagU φ v a) ⟨i, h⟩).val : ℤ))
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hout : ∀ a, (CTX + 2 ≤ a ∧ a < CTX + 40) ∨ (LAY ≤ a ∧ a < LAY + (28 + 18 * lay.nB)) ∨
      (FR ≤ a ∧ a < FR + sr2lagND lay) ∨ (MT ≤ a ∧ a < MT + R) ∨ (POOL ≤ a ∧ a < POOL + numJ) ∨
      (CXP ≤ a ∧ a < CXP + numR * nP * lay.dX) → Sr2lakptPfOut CTX TAB (numR * numJ * 1) PB a)
    (hCT : CTX + 2 ≤ TAB ∨ TAB + numR * numJ * 1 ≤ CTX) (hCS2 : CTX + 40 ≤ PB)
    (hTP : TAB + numR * numJ * 1 ≤ PB) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB)
    (hFP : FR + sr2lagND lay ≤ PB) (hMP : MT + R ≤ PB) (hPoolP : POOL + numJ ≤ PB)
    (hCX : CXP + numR * nP * lay.dX ≤ PB)
    (hR : sr2lagRad lay ≤ R) (hJT : lay.JT ≤ lay.dX + lay.SP)
    (hsp : PB + 60 ≤ lim.space) (hnn : numR * numJ ≤ lim.space)
    (hCap : sr2lakptKbCap lay + sr2lakptPMK lay ≤ B) (hCapT : sr2lakptKbCapT lay ≤ Xc)
    (hXc : Xc ≤ B)
    (hBn : numR * nP + numJ + numR * numJ ≤ B) (hBQ : (numJ / nP + 1) * sr2lakptPMQ lay ≤ B)
    (hBS : B ≤ lim.space) (hND : sr2lagND lay + lay.nB ≤ B)
    (hW : ((lim.space + 64 * B + 400 : ℕ) : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P p d [(numR : ℤ), (numJ : ℤ), (1 : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T numR numJ 1 (sr2lakptPMT lay Xc B)) fun res μ' => res = 0 ∧
      (∀ (v : Fin numR) (j : Fin numJ), μ' (TAB + (v.val * numJ + j.val) * 1 + 0) =
        ((sr2lagPts lay φ π : Sr2lakPts numR numJ nP).mpre v j : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX TAB (numR * numJ * 1) PB a → μ' a = μ a := by
  unfold sr2lakptPMK at hCap
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show lim.space ≤ lim.space + 64 * B + 400 by omega)) hW
  have hCap' : sr2lakptKbCap lay ≤ B := by omega
  have hCT0 := hCapT
  unfold sr2lakptKbCapT at hCapT
  have hNDe : sr2lagOffT lay + lay.SP * lay.dX ≤ sr2lagND lay := by
    unfold sr2lagND sr2lagOffOF sr2lagOffFF; omega
  have hf := sr2lakptPf_meets (μ := μ) (D := 60)
    (f := fun l₁ l₂ _ => if h1 : l₁ < numR then if h2 : l₂ < numJ then
      (sr2lagPts lay φ π : Sr2lakPts numR numJ nP).mpre ⟨l₁, h1⟩ ⟨l₂, h2⟩ else 0 else 0)
    (tE := sr2lakptPMT lay Xc B) hp hX hE hdiv hpow hlog hCT (by omega) hTP (sr2lakptPM_dep lay kC)
    hsp hnn hsw hd
    fun l₁ hl₁ l₂ hl₂ c hc ν hag hν0 hν1 => by
      have hnP : 0 < nP := by have := (π ⟨l₂, hl₂⟩).isLt; omega
      have hS : ∀ a, (CTX + 2 ≤ a ∧ a < CTX + 40) ∨ (LAY ≤ a ∧ a < LAY + (28 + 18 * lay.nB)) ∨
          (FR ≤ a ∧ a < FR + sr2lagND lay) ∨ (MT ≤ a ∧ a < MT + R) ∨
          (POOL ≤ a ∧ a < POOL + numJ) ∨
          (CXP ≤ a ∧ a < CXP + numR * nP * lay.dX) → ν a = μ a :=
        fun a ha => hag a (hout a ha)
      have hlay' : Seg ν LAY (sr2lakqLay lay) := by
        intro i hi
        rw [hS (LAY + i) (Or.inr (Or.inl ⟨by omega, by
          have := sr2lakqk_lay_len lay; omega⟩))]
        exact hlay i hi
      have hn2p : nP * 1 ≤ numR * nP := by nlinarith
      have hr : l₁ * nP + (π ⟨l₂, hl₂⟩).val < numR * nP := by
        have := (π ⟨l₂, hl₂⟩).isLt
        nlinarith
      have ha := (π ⟨l₂, hl₂⟩).isLt
      have hrdX : (l₁ * nP + (π ⟨l₂, hl₂⟩).val + 1) * lay.dX ≤ numR * nP * lay.dX :=
        Nat.mul_le_mul_right _ hr
      have hrdX2 : (l₁ * nP + (π ⟨l₂, hl₂⟩).val) * lay.dX + lay.dX ≤ numR * nP * lay.dX := by
        have := hrdX; rw [Nat.add_mul, one_mul] at this; exact this
      have hQ := fun β (hβ : β < lay.nB) => le_trans (sr2lakptKbQ_le lay hβ) hCap'
      have hnB : lay.nB ≤ Xc := by omega
      have hp1 : 0 < 2 ^ (lay.US + lay.OS + lay.FS) := by positivity
      have hp2 : 0 < 2 ^ lay.US := by positivity
      have hp3 : 0 < 17 ^ lay.SP := by positivity
      have hp4 : 0 < 2 ^ lay.RL * 17 ^ lay.SP := by positivity
      have hp5 : 0 < 2 ^ lay.RL := by positivity
      have hSP' : lay.SP < 17 ^ lay.SP := Nat.lt_pow_self (by norm_num)
      have hCd : sr2lakptKbCap lay = (∑ β ∈ range lay.nB, sr2lakptKbQ lay β) +
          2 ^ (lay.US + lay.OS + lay.FS) + 2 ^ lay.US + lay.labS + 17 ^ lay.SP +
          2 ^ lay.RL * 17 ^ lay.SP + 2 ^ lay.RL + 289 * lay.dX + 100 + sr2lagOffT lay +
          lay.SP * lay.dX + sr2lakptKbK lay + 1 + lay.dX := rfl
      have hdv : ∀ j, sr2lakptKbB_dv φ j < sr2lagRad lay := fun j => sr2lakptKbB_D_lt φ _
      have hval := sr2lakptPM_val (lay := lay) φ (W := lim.word) (S := lim.space) (PB := PB) (D := 60)
        (ν := ν) (nc := 1) (OUT := TAB + (l₁ * numJ + l₂) * 1) (CTX := CTX) (c := c) (vv := l₁)
        (j := l₂) (nP := nP) (numJ := numJ) (LAY := LAY) (FR := FR) (MT := MT) (CXb := CXP)
        (POOL := POOL) (a := (π ⟨l₂, hl₂⟩).val) (X := B) (Xc := Xc) (kC := kC)
        hν0 hν1 (by rw [hS (CTX + 2) (Or.inl ⟨by omega, by omega⟩), hC2])
        (by rw [hS (CTX + 3) (Or.inl ⟨by omega, by omega⟩), hC3])
        (by rw [hS (CTX + 7) (Or.inl ⟨by omega, by omega⟩), hC7])
        (by rw [hS (CTX + 15) (Or.inl ⟨by omega, by omega⟩), hC15])
        (by rw [hS (CTX + 18) (Or.inl ⟨by omega, by omega⟩), hC18])
        (by rw [hS (CTX + kC) (Or.inl ⟨by omega, by omega⟩), hCk])
        (by rw [hS (POOL + l₂) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))]
            exact hpool ⟨l₂, hl₂⟩)
        hCS2 hkC (by omega) (by omega) (by omega) (by omega) (by nlinarith) (by nlinarith)
        (by nlinarith) (by omega) (by omega) hl₂ hPoolP (by omega) (by omega) hlay' hLP (by omega)
        hty hnB hQ hCT0 (by omega) hXc (by omega) hBS hBQ
        (by unfold sr2lakptKbCap at hCap'; omega) (by unfold sr2lakptKbCap at hCap'; omega)
        (by unfold sr2lakptKbCap at hCap'; omega) (by unfold sr2lakptKbCap at hCap'; omega)
        (by unfold sr2lakptKbCap at hCap'; omega) (by unfold sr2lakptKbCap at hCap'; omega) hJT
        (by unfold sr2lakptKbCap at hCap'; omega) (by unfold sr2lakptKbCap at hCap'; omega)
        (fun i hi => by
          rw [hS (CXP + (l₁ * nP + (π ⟨l₂, hl₂⟩).val) * lay.dX + i)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))]
          rw [hcx l₁ hl₁ _ ha i hi]; simp [sr2lakptKbB_xv, hi])
        (fun j hj => by
          have := hfr (sr2lagOffT lay + j) (by omega)
          rw [hS (FR + sr2lagOffT lay + j) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
          rw [show FR + sr2lagOffT lay + j = FR + (sr2lagOffT lay + j) by omega]
          exact this)
        (fun j hj => by have := hdv j; omega)
        (fun j hj => by
          have h1 := hdv j
          rw [hS (MT + sr2lakptKbB_dv φ j) (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))]
          exact hmt (sr2lakptKbB_dv φ j) (by omega))
        (fun j hj => by have := hdv j; omega) (by omega) (by omega) (by omega)
        (by omega)
      have hmid := sr2lgpd_mid_lt φ l₁ (π ⟨l₂, hl₂⟩).val
      have hjq : l₂ / nP ≤ numJ / nP := Nat.div_le_div_right hl₂.le
      have hlt : l₂ / nP * sr2lakptPMQ lay + sr2lagMid φ l₁ (π ⟨l₂, hl₂⟩).val <
          max 1 ((numJ / nP + 1) * (2 ^ lay.RL * 17 ^ sr2lagNU (lay := lay) * sr2lagDKW lay)) := by
        have h1 : (l₂ / nP + 1) * sr2lakptPMQ lay ≤ (numJ / nP + 1) * sr2lakptPMQ lay :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (l₂ / nP + 1) * sr2lakptPMQ lay = l₂ / nP * sr2lakptPMQ lay + sr2lakptPMQ lay := by
          ring
        have h3 : sr2lakptPMQ lay = 2 ^ lay.RL * 17 ^ sr2lagNU (lay := lay) * sr2lagDKW lay := rfl
        have h4 := le_max_right 1 ((numJ / nP + 1) *
          (2 ^ lay.RL * 17 ^ sr2lagNU (lay := lay) * sr2lagDKW lay))
        rw [h3] at h1 h2 ⊢
        omega
      simp only [dif_pos hl₁, dif_pos hl₂]
      show Sr2lnkrexG _ _ _ _ _ _ _ _ _
      have hmpre : (sr2lagPts lay φ π : Sr2lakPts numR numJ nP).mpre ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ =
          l₂ / nP * sr2lakptPMQ lay + sr2lagMid φ l₁ (π ⟨l₂, hl₂⟩).val := by
        show (l₂ / nP * (2 ^ lay.RL * 17 ^ sr2lagNU (lay := lay) * sr2lagDKW lay) +
          sr2lagMid φ l₁ (π ⟨l₂, hl₂⟩).val) % max 1 ((numJ / nP + 1) *
            (2 ^ lay.RL * 17 ^ sr2lagNU (lay := lay) * sr2lagDKW lay)) = _
        exact Nat.mod_eq_of_lt hlt
      rw [hmpre]
      exact hval
  refine hf.mono le_rfl fun r μ' ⟨h0, hM, hO⟩ => ⟨h0, fun v j => ?_, hO⟩
  have := hM v.val v.isLt j.val j.isLt 0 (by omega)
  simpa only [dif_pos v.isLt, dif_pos j.isLt, mul_one, add_zero] using this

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
# W16(a) affine kind RAM, point data: the local frame key expression (`ModSr2LayAffineKindRamFrPtsPtV1`)

Prefix `sr2lakptP1`. The expression `sr2lakptP1KE` (env of length 13 as in `…FrPtsPtV0`: `5 v`, `6 a`, `7 LAY`,
`10` block record, `11 τ`) computes `κ = Kap(ls, lt, β)` (`sr2lagKap`), `ls = LabS a`, `lt = LabT v`:
levels `13 ls`, `14 lt`, `15 labS / 2^AP`, `16 ls / (2^RL·17^SP)`, `17 APblk`, `18 lt / 2^RT`, `19 TPblk`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

def sr2lakptP1KE (lay : Sr2lakLay) : Sr2lnkrexE :=
  lett (sr2lnkrexmLmd 13 (sr2lakptUwDv 13 (v 6)
      (add (add (ld (add (v 7) (c 21))) (ld (add (v 7) (c 22)))) (ld (add (v 7) (c 23)))))
    (ld (add (v 7) (c 18)))) <|
  lett (sr2lnkrexmLmd 14 (sr2lakptUwDv 14 (v 5)
      (add (add (ld (add (v 7) (c 24))) (ld (add (v 7) (c 25)))) (ld (add (v 7) (c 26)))))
    (ld (add (v 7) (c 19)))) <|
  lett (sr2lnkrexmLdiv 15 (ld (add (v 7) (c 18))) (pow2 (ld (add (v 7) (c 3))))) <|
  lett (sr2lnkrexmLdiv 16 (v 13) (v 15)) <|
  lett (sr2lnkrexmLmd 17 (sr2lakptUwDv 17 (v 16) (ld (add (v 10) (c 5))))
      (pow2 (tab (sr2lakptTab lay (·.ap)) (v 11)))) <|
  lett (sr2lakptUwDv 18 (v 14) (ld (add (v 7) (c 7)))) <|
  lett (sr2lnkrexmLmd 19 (sr2lakptUwDv 19 (v 18) (ld (add (v 10) (c 8))))
      (pow2 (tab (sr2lakptTab lay (·.tp)) (v 11)))) <|
  add (mul (v 17) (pow2 (tab (sr2lakptTab lay (·.tp)) (v 11)))) (v 19)


/-- Time of the key expression (`B` bounds every number; `Xc ≥ AP + TP` is the layout-only constant of the `pow2` arguments). -/
def sr2lakptP1KT (lay : Sr2lakLay) (Xc B : ℕ) : ℕ :=
  8000 + 300 * Xc + 12 * sr2lnkrexmLdT B B + 8 * sr2lakptUwDT B + 100 * (lay.nTy + 1)


/-- The constant bounding the `ap`, `tp` tables. -/
def sr2lakptP1TK (lay : Sr2lakLay) : ℕ := ∑ j ∈ range lay.nTy, ((lay.tys j).ap + (lay.tys j).tp) + lay.nTy + 1

theorem sr2lakptP1_TK_ge (lay : Sr2lakLay) {j : ℕ} (hj : j < lay.nTy) :
    (lay.tys j).ap + (lay.tys j).tp ≤ sr2lakptP1TK lay := by
  have := single_le_sum (f := fun j => (lay.tys j).ap + (lay.tys j).tp) (fun _ _ => Nat.zero_le _)
    (mem_range.2 hj)
  unfold sr2lakptP1TK; omega

section Val

variable {lay : Sr2lakLay} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lakptP1_Q (lay : Sr2lakLay) : lay.labS / 2 ^ lay.AP = 2 ^ lay.RL * 17 ^ lay.SP := by
  unfold Sr2lakLay.labS
  rw [show 2 ^ lay.AP * 17 ^ lay.SP * 2 ^ lay.RL = 2 ^ lay.AP * (2 ^ lay.RL * 17 ^ lay.SP) by ring]
  exact Nat.mul_div_cancel_left _ (by positivity)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **The value of the key expression.** -/
theorem sr2lakptP1_gk {nc OUT CTX s vv a LAY FR β q Xc B : ℕ}
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hβ : β < lay.nB) (hτT : lay.blkTy β < lay.nTy)
    (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S)
    (hTK : sr2lakptP1TK lay ≤ B) (hlab : lay.labS ≤ B) (hlabT : lay.labT ≤ B)
    (hlabST : lay.labS * lay.labT ≤ B) (hAT : lay.AP + lay.TP ≤ Xc)
    (hvB : vv ≤ B) (haB : a ≤ B)
    (hEA : lay.US + lay.OS + lay.FS ≤ B) (hEV : lay.UT + lay.OT + lay.FT ≤ B)
    (hW : ((S + 64 * B + 2 ^ 18 + 1000 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptP1KE lay)
      [nc, OUT, PB, CTX, s, vv, a, LAY, FR, β, LAY + (28 + 18 * β), lay.blkTy β, q]
      (sr2lagKap (lay := lay) (sr2lagLabS lay a) (sr2lagLabT lay vv) β)
      (sr2lakptP1KT lay Xc B) := by
  have hWn : ∀ x : ℕ, x ≤ S + 64 * B + 2 ^ 18 + 1000 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have rH : ∀ e < 28, ν (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) := fun e he =>
    sr2lakqk_seg_hdr hlay he
  have rB : ∀ e < 18, ν (LAY + (28 + 18 * β) + e) = (((sr2lakqBlk lay β).getD e 0 : ℕ) : ℤ) :=
    fun e he => by rw [show LAY + (28 + 18 * β) + e = LAY + (28 + 18 * β + e) by omega]
                   exact sr2lakqk_seg_blk hlay hβ he
  have hB1 : 1 ≤ B := by
    have : 1 ≤ lay.labS := Nat.one_le_iff_ne_zero.2 (by unfold Sr2lakLay.labS; positivity)
    omega
  have rd : ∀ (env : List ℕ) (k X e y : ℕ), k < env.length → env.getD k 0 = X →
      ν (X + e) = (y : ℤ) → X + e < PB → y ≤ B →
      Sr2lnkrexG W S PB D ν (ld (add (v k) (c e))) env y 60 :=
    fun env k X e y hk hX hν hP hy => sr2lakptP0_rdc hk hX hν (by omega) hP
      (hWn _ (by omega)) (hWn y (by omega))
  have hnT : lay.nTy ≤ sr2lakptP1TK lay := by unfold sr2lakptP1TK; omega
  have hl1 : 1 ≤ lay.labS := Nat.one_le_iff_ne_zero.2 (by unfold Sr2lakLay.labS; positivity)
  have hl2 : 1 ≤ lay.labT := Nat.one_le_iff_ne_zero.2 (by unfold Sr2lakLay.labT; positivity)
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
      (by simp [he13]) (by simp [he13]) (hWn a (by omega))) GK haB hB1 (hWn _ (by omega))
  have hdvB : a / 2 ^ (lay.US + lay.OS + lay.FS) ≤ B := le_trans (Nat.div_le_self _ _) haB
  have Glab := rd (e13 ++ [a / 2 ^ (lay.US + lay.OS + lay.FS)]) 7 LAY 18 lay.labS (by simp [he13])
    (by simp [he13]) (by rw [rH 18 (by norm_num)]; rfl) (by omega) hlab
  have Gls := Sr2lnkrexG.lmd (ℓ := 13) (by simp [he13]) Gdv Glab hl1
    (hWn (16 * (a / 2 ^ (lay.US + lay.OS + lay.FS) + lay.labS + 2)) (by omega))
  have hls : a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS = sr2lagLabS lay a := by
    unfold sr2lagLabS; rw [← pow_add, ← pow_add]
  rw [hls] at Gls
  set ls := sr2lagLabS lay a with hlsd
  have hlsl : ls < lay.labS := by rw [hlsd]; unfold sr2lagLabS; exact Nat.mod_lt _ (by omega)
  -- level 14: lt
  set e14 := e13 ++ [ls] with he14
  have GK2 := Sr2lnkrexG.add (Sr2lnkrexG.add
    (rd (e14 ++ [vv]) 7 LAY 24 lay.UT (by simp [he14, he13]) (by simp [he14, he13])
      (by rw [rH 24 (by norm_num)]; rfl) (by omega) (by omega))
    (rd (e14 ++ [vv]) 7 LAY 25 lay.OT (by simp [he14, he13]) (by simp [he14, he13])
      (by rw [rH 25 (by norm_num)]; rfl) (by omega) (by omega)) (hWn _ (by omega)))
    (rd (e14 ++ [vv]) 7 LAY 26 lay.FT (by simp [he14, he13]) (by simp [he14, he13])
      (by rw [rH 26 (by norm_num)]; rfl) (by omega) (by omega)) (hWn _ (by omega))
  have Gdv2 := Sr2lnkrexG.uwDv (ℓ := 14) (B := B) (by simp [he14, he13])
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e14) (k := 5) (y := vv)
      (by simp [he14, he13]) (by simp [he14, he13]) (hWn vv (by omega))) GK2 hvB hB1
    (hWn _ (by omega))
  have Glabt := rd (e14 ++ [vv / 2 ^ (lay.UT + lay.OT + lay.FT)]) 7 LAY 19 lay.labT
    (by simp [he14, he13]) (by simp [he14, he13]) (by rw [rH 19 (by norm_num)]; rfl) (by omega) hlabT
  have Glt := Sr2lnkrexG.lmd (ℓ := 14) (by simp [he14, he13]) Gdv2 Glabt hl2
    (hWn (16 * (vv / 2 ^ (lay.UT + lay.OT + lay.FT) + lay.labT + 2)) (by
      have := Nat.div_le_self vv (2 ^ (lay.UT + lay.OT + lay.FT)); omega))
  have hlt : vv / 2 ^ (lay.UT + lay.OT + lay.FT) % lay.labT = sr2lagLabT lay vv := by
    unfold sr2lagLabT; rw [← pow_add, ← pow_add]
  rw [hlt] at Glt
  set lt := sr2lagLabT lay vv with hltd
  have hltl : lt < lay.labT := by rw [hltd]; unfold sr2lagLabT; exact Nat.mod_lt _ (by omega)
  -- facts on the layout sizes
  have hlabE : lay.labS = 2 ^ lay.AP * (2 ^ lay.RL * 17 ^ lay.SP) := by
    unfold Sr2lakLay.labS; ring
  have hlabTE : lay.labT = 2 ^ lay.TP * 2 ^ lay.RT := rfl
  have hQpos : 1 ≤ 2 ^ lay.RL * 17 ^ lay.SP := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hAPle : 2 ^ lay.AP ≤ lay.labS := by rw [hlabE]; exact Nat.le_mul_of_pos_right _ hQpos
  have hQle : 2 ^ lay.RL * 17 ^ lay.SP ≤ lay.labS := by
    rw [hlabE]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hTPle : 2 ^ lay.TP ≤ lay.labT := by rw [hlabTE]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hRTle : 2 ^ lay.RT ≤ lay.labT := by rw [hlabTE]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hAPB : lay.AP ≤ B := by have : lay.AP < 2 ^ lay.AP := Nat.lt_two_pow_self; omega
  have hTPB : lay.TP ≤ B := by have : lay.TP < 2 ^ lay.TP := Nat.lt_two_pow_self; omega
  have hRTB : lay.RT ≤ B := by have : lay.RT < 2 ^ lay.RT := Nat.lt_two_pow_self; omega
  have hApβ : (lay.ty β).ap ≤ lay.AP := by
    have e1 := sr2lakpt_off_succ lay (·.ap) β
    have e2 := sr2lakpt_off_mono lay (·.ap) (show β + 1 ≤ lay.nB by omega)
    unfold Sr2lakLay.AP Sr2lakLay.tot; omega
  have hTpβ : (lay.ty β).tp ≤ lay.TP := by
    have e1 := sr2lakpt_off_succ lay (·.tp) β
    have e2 := sr2lakpt_off_mono lay (·.tp) (show β + 1 ≤ lay.nB by omega)
    unfold Sr2lakLay.TP Sr2lakLay.tot; omega
  have hoA : lay.off (·.ap) β ≤ lay.AP := sr2lakpt_off_mono lay (·.ap) hβ.le
  have hoT : lay.off (·.tp) β ≤ lay.TP := sr2lakpt_off_mono lay (·.tp) hβ.le
  have hp2A : 2 ^ (lay.ty β).ap ≤ 2 ^ lay.AP := Nat.pow_le_pow_right (by norm_num) hApβ
  have hp2T : 2 ^ (lay.ty β).tp ≤ 2 ^ lay.TP := Nat.pow_le_pow_right (by norm_num) hTpβ
  have hτ : lay.tys τ = lay.ty β := rfl
  -- level 15: Q
  set e15 := e14 ++ [lt] with he15
  have GQ := Sr2lnkrexG.ldiv (ℓ := 15) (by simp [he15, he14, he13])
    (rd e15 7 LAY 18 lay.labS (by simp [he15, he14, he13]) (by simp [he15, he14, he13])
      (by rw [rH 18 (by norm_num)]; rfl) (by omega) hlab)
    (Sr2lnkrexG.pow2 (rd (e15 ++ [lay.labS]) 7 LAY 3 lay.AP (by simp [he15, he14, he13])
      (by simp [he15, he14, he13]) (by rw [rH 3 (by norm_num)]; rfl) (by omega) hAPB)
      (hWn _ (by omega))) Nat.one_le_two_pow (hWn (16 * (lay.labS + 2 ^ lay.AP + 2)) (by omega))
  rw [sr2lakptP1_Q] at GQ
  -- level 16: ls / Q
  set e16 := e15 ++ [2 ^ lay.RL * 17 ^ lay.SP] with he16
  have GA := Sr2lnkrexG.ldiv (ℓ := 16) (by simp [he16, he15, he14, he13])
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e16) (k := 13) (y := ls)
      (by simp [he16, he15, he14, he13]) (by simp [he16, he15, he14, he13]) (hWn ls (by omega)))
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e16 ++ [ls]) (k := 15)
      (y := 2 ^ lay.RL * 17 ^ lay.SP) (by simp [he16, he15, he14, he13])
      (by simp [he16, he15, he14, he13]) (hWn _ (by omega))) hQpos
    (hWn (16 * (ls + 2 ^ lay.RL * 17 ^ lay.SP + 2)) (by omega))
  have hapB : ls / (2 ^ lay.RL * 17 ^ lay.SP) ≤ B := le_trans (Nat.div_le_self _ _) (by omega)
  -- level 17: APblk
  set e17 := e16 ++ [ls / (2 ^ lay.RL * 17 ^ lay.SP)] with he17
  have hoAB : lay.off (·.ap) β ≤ B := by omega
  have Gdp := Sr2lnkrexG.uwDv (ℓ := 17) (B := B) (by simp [he17, he16, he15, he14, he13])
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e17) (k := 16)
      (y := ls / (2 ^ lay.RL * 17 ^ lay.SP)) (by simp [he17, he16, he15, he14, he13])
      (by simp [he17, he16, he15, he14, he13]) (hWn _ (by omega)))
    (rd (e17 ++ [ls / (2 ^ lay.RL * 17 ^ lay.SP)]) 10 (LAY + (28 + 18 * β)) 5 (lay.off (·.ap) β)
      (by simp [he17, he16, he15, he14, he13]) (by simp [he17, he16, he15, he14, he13])
      (by rw [rB 5 (by norm_num)]; rfl) (by omega) hoAB) hapB hB1 (hWn _ (by omega))
  have hGtA : (sr2lakptTab lay (·.ap)).getD τ 0 = (lay.ty β).ap := sr2lakpt_tab_get lay (·.ap) hτT
  have Gtap := Sr2lnkrexG.tab (l := sr2lakptTab lay (·.ap)) (Sr2lnkrexG.vat (W := W) (S := S)
    (PB := PB) (D := D) (ν := ν) (env := e17 ++ [ls / (2 ^ lay.RL * 17 ^ lay.SP) /
      2 ^ lay.off (·.ap) β]) (k := 11) (y := τ) (by simp [he17, he16, he15, he14, he13])
      (by simp [he17, he16, he15, he14, he13]) (hWn τ (by omega)))
    (fun y hy => by
      unfold sr2lakptTab at hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      have := sr2lakptP1_TK_ge lay (List.mem_range.1 hj)
      exact hWn _ (by show (lay.tys j).ap ≤ _; omega))
    (by rw [sr2lakpt_tab_len]; exact hWn _ (by omega))
  rw [hGtA] at Gtap
  have Gp2a := Sr2lnkrexG.pow2 Gtap (hWn _ (by show 2 ^ (lay.ty β).ap + (lay.ty β).ap + 1 ≤ _; omega))
  have hApk : sr2lagAPblk lay ls β = ls / (2 ^ lay.RL * 17 ^ lay.SP) / 2 ^ lay.off (·.ap) β %
      2 ^ (lay.ty β).ap := sr2lakptKbM_APblk ls β
  have GAP := Sr2lnkrexG.lmd (ℓ := 17) (by simp [he17, he16, he15, he14, he13]) Gdp Gp2a
    Nat.one_le_two_pow (hWn (16 * (ls / (2 ^ lay.RL * 17 ^ lay.SP) / 2 ^ lay.off (·.ap) β +
      2 ^ (lay.ty β).ap + 2)) (by
        have := Nat.div_le_self (ls / (2 ^ lay.RL * 17 ^ lay.SP)) (2 ^ lay.off (·.ap) β); omega))
  rw [← hApk] at GAP
  -- level 18: lt / 2^RT
  set e18 := e17 ++ [sr2lagAPblk lay ls β] with he18
  have Gd2 := Sr2lnkrexG.uwDv (ℓ := 18) (B := B) (by simp [he18, he17, he16, he15, he14, he13])
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e18) (k := 14) (y := lt)
      (by simp [he18, he17, he16, he15, he14, he13]) (by simp [he18, he17, he16, he15, he14, he13])
      (hWn _ (by omega)))
    (rd (e18 ++ [lt]) 7 LAY 7 lay.RT (by simp [he18, he17, he16, he15, he14, he13])
      (by simp [he18, he17, he16, he15, he14, he13]) (by rw [rH 7 (by norm_num)]; rfl) (by omega) hRTB)
    (by omega) hB1 (hWn _ (by omega))
  have htpB : lt / 2 ^ lay.RT ≤ B := le_trans (Nat.div_le_self _ _) (by omega)
  -- level 19: TPblk
  set e19 := e18 ++ [lt / 2 ^ lay.RT] with he19
  have hoTB : lay.off (·.tp) β ≤ B := by omega
  have Gdq := Sr2lnkrexG.uwDv (ℓ := 19) (B := B) (by simp [he19, he18, he17, he16, he15, he14, he13])
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e19) (k := 18)
      (y := lt / 2 ^ lay.RT) (by simp [he19, he18, he17, he16, he15, he14, he13])
      (by simp [he19, he18, he17, he16, he15, he14, he13]) (hWn _ (by omega)))
    (rd (e19 ++ [lt / 2 ^ lay.RT]) 10 (LAY + (28 + 18 * β)) 8 (lay.off (·.tp) β)
      (by simp [he19, he18, he17, he16, he15, he14, he13]) (by simp [he19, he18, he17, he16, he15, he14, he13])
      (by rw [rB 8 (by norm_num)]; rfl) (by omega) hoTB) htpB hB1 (hWn _ (by omega))
  have hGtT : (sr2lakptTab lay (·.tp)).getD τ 0 = (lay.ty β).tp := sr2lakpt_tab_get lay (·.tp) hτT
  have Gttp := Sr2lnkrexG.tab (l := sr2lakptTab lay (·.tp)) (Sr2lnkrexG.vat (W := W) (S := S)
    (PB := PB) (D := D) (ν := ν) (env := e19 ++ [lt / 2 ^ lay.RT / 2 ^ lay.off (·.tp) β]) (k := 11)
      (y := τ) (by simp [he19, he18, he17, he16, he15, he14, he13])
      (by simp [he19, he18, he17, he16, he15, he14, he13]) (hWn τ (by omega)))
    (fun y hy => by
      unfold sr2lakptTab at hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      have := sr2lakptP1_TK_ge lay (List.mem_range.1 hj)
      exact hWn _ (by show (lay.tys j).tp ≤ _; omega))
    (by rw [sr2lakpt_tab_len]; exact hWn _ (by omega))
  rw [hGtT] at Gttp
  have Gp2t := Sr2lnkrexG.pow2 Gttp (hWn _ (by show 2 ^ (lay.ty β).tp + (lay.ty β).tp + 1 ≤ _; omega))
  have GTP := Sr2lnkrexG.lmd (ℓ := 19) (by simp [he19, he18, he17, he16, he15, he14, he13]) Gdq Gp2t
    Nat.one_le_two_pow (hWn (16 * (lt / 2 ^ lay.RT / 2 ^ lay.off (·.tp) β +
      2 ^ (lay.ty β).tp + 2)) (by
        have := Nat.div_le_self (lt / 2 ^ lay.RT) (2 ^ lay.off (·.tp) β); omega))
  have hTpk : sr2lagTPblk lay lt β = lt / 2 ^ lay.RT / 2 ^ lay.off (·.tp) β % 2 ^ (lay.ty β).tp :=
    sr2lakptPKp_TPblk lt β
  rw [← hTpk] at GTP
  -- the result
  set e20 := e19 ++ [sr2lagTPblk lay lt β] with he20
  have hApl := sr2lakptPKp_APblk_lt (lay := lay) ls β
  have hTpl := sr2lakptPKp_TPblk_lt (lay := lay) lt β
  have hKl := sr2lakptPKp_Kap_lt (lay := lay) ls lt β
  have hKB : 2 ^ ((lay.ty β).ap + (lay.ty β).tp) ≤ B := by
    rw [pow_add]
    calc _ ≤ 2 ^ lay.AP * 2 ^ lay.TP := Nat.mul_le_mul hp2A hp2T
      _ ≤ lay.labS * lay.labT := Nat.mul_le_mul hAPle hTPle
      _ ≤ B := hlabST
  have hmB : sr2lagAPblk lay ls β * 2 ^ (lay.ty β).tp ≤ B := by
    unfold sr2lagKap at hKl; omega
  have Gtt2 := Sr2lnkrexG.tab (l := sr2lakptTab lay (·.tp)) (Sr2lnkrexG.vat (W := W) (S := S)
    (PB := PB) (D := D) (ν := ν) (env := e20) (k := 11) (y := τ)
    (by simp [he20, he19, he18, he17, he16, he15, he14, he13])
    (by simp [he20, he19, he18, he17, he16, he15, he14, he13]) (hWn τ (by omega)))
    (fun y hy => by
      unfold sr2lakptTab at hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      have := sr2lakptP1_TK_ge lay (List.mem_range.1 hj)
      exact hWn _ (by show (lay.tys j).tp ≤ _; omega))
    (by rw [sr2lakpt_tab_len]; exact hWn _ (by omega))
  rw [hGtT] at Gtt2
  have Gpp := Sr2lnkrexG.pow2 Gtt2
    (hWn _ (by show 2 ^ (lay.ty β).tp + (lay.ty β).tp + 1 ≤ _; omega))
  have Gm := Sr2lnkrexG.mul (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := e20) (k := 17) (y := sr2lagAPblk lay ls β)
      (by simp [he20, he19, he18, he17, he16, he15, he14, he13])
      (by simp [he20, he19, he18, he17, he16, he15, he14, he13]) (hWn _ (by omega))) Gpp
    (hWn _ (by omega))
  have Gf := Sr2lnkrexG.add Gm
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e20) (k := 19)
      (y := sr2lagTPblk lay lt β) (by simp [he20, he19, he18, he17, he16, he15, he14, he13])
      (by simp [he20, he19, he18, he17, he16, he15, he14, he13]) (hWn _ (by omega)))
    (hWn _ (by unfold sr2lagKap at hKl; omega))
  have G := Sr2lnkrexG.lett Gls (Sr2lnkrexG.lett Glt (Sr2lnkrexG.lett GQ (Sr2lnkrexG.lett GA
    (Sr2lnkrexG.lett GAP (Sr2lnkrexG.lett Gd2 (Sr2lnkrexG.lett GTP Gf))))))
  refine G.mono ?_
  have m1 := sr2lnkrexm_ldT_mono (x := a / 2 ^ (lay.US + lay.OS + lay.FS)) (y := lay.labS) (X := B)
    (Y := B) hdvB hlab
  have m2 := sr2lnkrexm_ldT_mono (x := vv / 2 ^ (lay.UT + lay.OT + lay.FT)) (y := lay.labT) (X := B)
    (Y := B) (le_trans (Nat.div_le_self _ _) hvB) hlabT
  have m3 := sr2lnkrexm_ldT_mono (x := lay.labS) (y := 2 ^ lay.AP) (X := B) (Y := B) hlab (by omega)
  have m4 := sr2lnkrexm_ldT_mono (x := ls) (y := 2 ^ lay.RL * 17 ^ lay.SP) (X := B) (Y := B)
    (by omega) (by omega)
  have m5 := sr2lnkrexm_ldT_mono
    (x := ls / (2 ^ lay.RL * 17 ^ lay.SP) / 2 ^ lay.off (·.ap) β) (y := 2 ^ (lay.ty β).ap)
    (X := B) (Y := B) (le_trans (Nat.div_le_self _ _) hapB) (by omega)
  have m6 := sr2lnkrexm_ldT_mono (x := lt / 2 ^ lay.RT / 2 ^ lay.off (·.tp) β)
    (y := 2 ^ (lay.ty β).tp) (X := B) (Y := B) (le_trans (Nat.div_le_self _ _) htpB) (by omega)
  have e1 : (lay.tys τ).ap = (lay.ty β).ap := rfl
  have e2 : (lay.tys τ).tp = (lay.ty β).tp := rfl
  simp only [sr2lakpt_tab_len, e1, e2]
  unfold sr2lakptP1KT
  omega

end Val

/-! ## 2. The expression -/

/-- Levels 13–15: `13 κ`, `14` the address `FR + OFix β κ`, `15 d'`; then the word. -/
def sr2lakptP1E2 (lay : Sr2lakLay) : Sr2lnkrexE :=
  lett (sr2lakptP1KE lay) <|
  lett (add (add (v 8) (ld (add (v 7) (c 15)))) (add (ld (add (v 10) (c 17)))
    (mul (v 13) (add (c 1) (tab (sr2lakptTab lay (·.nO)) (v 11)))))) <|
  lett (ld (add (add (v 14) (c 1)) (v 12))) <|
  sr2lakptP0E3 lay

/-- **The `V0` site-number expression** (env `[nc, OUT, PB, CTX, s]`): `5 v`, `6 a`, `7 LAY`, `8 FR`,
`9 β`, `10` block record, `11 τ`, `12 q`. The block is read from `SBO = CTX[4]`. -/
def sr2lakptP1E (lay : Sr2lakLay) : Sr2lnkrexE :=
  lett (ld (add (v 3) (c 0))) <|
  lett (ld (add (v 3) (c 1))) <|
  lett (ld (add (v 3) (c 2))) <|
  lett (ld (add (v 3) (c 3))) <|
  lett (ld (add (ld (add (v 3) (c 4))) (v 4))) <|
  lett (add (v 7) (add (c 28) (mul (c 18) (v 9)))) <|
  lett (ld (v 10)) <|
  lett (sub (v 4) (ld (add (v 10) (c 2)))) <|
  sr2lakptP1E2 lay

set_option maxHeartbeats 2000000 in
theorem sr2lakptP1_dep (lay : Sr2lakLay) : 5 + sr2lnkrexDep (sr2lakptP1E lay) ≤ 60 := by
  unfold sr2lakptP1E sr2lakptP1E2 sr2lakptP1KE sr2lakptP0E3 sr2lakptUwE sr2lakptUwBd sr2lakptUwBit
    sr2lakptUwDv sr2lnkrexmLmd sr2lnkrexmLdiv
  simp only [sr2lnkrexDep]
  decide

/-- Time of the levels from 13. -/
def sr2lakptP1T2 (lay : Sr2lakLay) (Xc B : ℕ) : ℕ :=
  2000 + sr2lakptP1KT lay Xc B + 15 * (lay.nTy + 1) + sr2lakptP0T3 lay B

/-- Time of the expression. -/
def sr2lakptP1T (lay : Sr2lakLay) (Xc B : ℕ) : ℕ := 3000 + 15 * (lay.nTy + 1) + sr2lakptP1T2 lay Xc B

section Val2

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem sr2lakptP1_g2 {nc OUT CTX s vv a LAY FR β q Xc B : ℕ}
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hβ : β < lay.nB) (hτT : lay.blkTy β < lay.nTy)
    (hfr : ∀ i < sr2lagND lay, ν (FR + i) = (sr2lagD φ i : ℤ)) (hFP : FR + sr2lagND lay ≤ PB)
    (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S) (h300 : 300 ≤ B) (hND : sr2lagND lay + lay.nB + lay.mO ≤ B)
    (hUK : sr2lakptP0K lay ≤ B) (hTK : sr2lakptP1TK lay ≤ B) (hlab : lay.labS ≤ B)
    (hlabT : lay.labT ≤ B) (hlabST : lay.labS * lay.labT ≤ B) (hAT : lay.AP + lay.TP ≤ Xc)
    (hrad : sr2lagRad lay ≤ B)
    (hvB : vv ≤ B) (haB : a ≤ B) (hq : q < (lay.ty β).nO)
    (hEA' : lay.US + lay.OS + lay.FS ≤ B) (hEV' : lay.UT + lay.OT + lay.FT ≤ B)
    (hEA : lay.US + lay.off (·.oS) β ≤ B) (hEV : lay.UT + lay.off (·.oT) β ≤ B)
    (hW : ((S + 64 * B + 2 ^ 18 + sr2lakptP0K lay + 1000 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptP1E2 lay)
      [nc, OUT, PB, CTX, s, vv, a, LAY, FR, β, LAY + (28 + 18 * β), lay.blkTy β, q]
      (∑ j ∈ range 17, sr2lakptUwS (sr2lakptP0MT lay) (sr2lakptP0OT lay) a vv
        (lay.US + lay.off (·.oS) β) (lay.UT + lay.off (·.oT) β)
        (((lay.blkTy β * sr2lakptP0PD lay + sr2lagD φ (sr2lagOFix lay β
            (sr2lagKap (lay := lay) (sr2lagLabS lay a) (sr2lagLabT lay vv) β)) %
          Nat.factorial (lay.ty β).nO) * sr2lakptP0PQ lay + q) * 17)
        (sr2lagD φ (sr2lagOFix lay β (sr2lagKap (lay := lay) (sr2lagLabS lay a)
          (sr2lagLabT lay vv) β) + 1 + q) % 16)
        (sr2lagD φ (sr2lagOFix lay β (sr2lagKap (lay := lay) (sr2lagLabS lay a)
          (sr2lagLabT lay vv) β) + 1 + q) / 16 % 17) j)
      (sr2lakptP1T2 lay Xc B) := by
  have hWn : ∀ x : ℕ, x ≤ S + 64 * B + 2 ^ 18 + sr2lakptP0K lay + 1000 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have rH : ∀ e < 28, ν (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) := fun e he =>
    sr2lakqk_seg_hdr hlay he
  have rB : ∀ e < 18, ν (LAY + (28 + 18 * β) + e) = (((sr2lakqBlk lay β).getD e 0 : ℕ) : ℤ) :=
    fun e he => by rw [show LAY + (28 + 18 * β) + e = LAY + (28 + 18 * β + e) by omega]
                   exact sr2lakqk_seg_blk hlay hβ he
  have rd : ∀ (env : List ℕ) (k X e y : ℕ), k < env.length → env.getD k 0 = X →
      ν (X + e) = (y : ℤ) → X + e < PB → y ≤ B →
      Sr2lnkrexG W S PB D ν (ld (add (v k) (c e))) env y 60 :=
    fun env k X e y hk hX hν hP hy => sr2lakptP0_rdc hk hX hν (by omega) hP
      (hWn _ (by omega)) (hWn y (by omega))
  set τ := lay.blkTy β with hτd
  have hnT : lay.nTy ≤ sr2lakptP0K lay := by unfold sr2lakptP0K; omega
  have Gk := sr2lakptP1_gk (nc := nc) (OUT := OUT) (CTX := CTX) (s := s) (vv := vv) (a := a)
    (LAY := LAY) (FR := FR) (β := β) (q := q) (Xc := Xc) (B := B) (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    hlay hβ hτT hLP hPS hTK hlab hlabT hlabST hAT hvB haB hEA' hEV'
    (le_trans (by omega) hW)
  set ls := sr2lagLabS lay a with hlsd
  set lt := sr2lagLabT lay vv with hltd
  set κ := sr2lagKap (lay := lay) ls lt β with hκd
  have hκl : κ < 2 ^ ((lay.ty β).ap + (lay.ty β).tp) := sr2lakptPKp_Kap_lt ls lt β
  have hfx := sr2lakptPKp_ofix hβ hκl hq
  have hOF : sr2lagOFix lay β κ + 1 + q < sr2lagND lay := hfx
  set F := sr2lagOFix lay β κ with hFd
  have hOW : sr2lagOW lay β = 1 + (lay.ty β).nO := rfl
  have hFe : sr2lagOffOF lay + (sr2lagOFoff lay β + κ * sr2lagOW lay β) = F := by
    rw [hFd]; unfold sr2lagOFix; omega
  set e14 := [nc, OUT, PB, CTX, s, vv, a, LAY, FR, β, LAY + (28 + 18 * β), τ, q] ++ [κ] with he14
  have hOWB : κ * sr2lagOW lay β ≤ F := by rw [hFd]; unfold sr2lagOFix; omega
  have hOFo : sr2lagOFoff lay β ≤ F := by rw [hFd]; unfold sr2lagOFix; omega
  have hOO : sr2lagOffOF lay ≤ F := by rw [hFd]; unfold sr2lagOFix; omega
  have hκF : κ ≤ F := le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < sr2lagOW lay β)) hOWB
  have hOWB' : κ * (1 + (lay.ty β).nO) ≤ F := by rw [← hOW]; exact hOWB
  have hOWle : sr2lagOW lay β ≤ sr2lagND lay := by
    have h1 := sr2lakptPKp_OFoff_succ (lay := lay) β
    have h2 := sr2lakptPKp_OFoff_mono (lay := lay) (show β + 1 ≤ lay.nB by omega)
    have h3 : sr2lagOW lay β ≤ 2 ^ ((lay.ty β).ap + (lay.ty β).tp) * sr2lagOW lay β :=
      Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
    unfold sr2lagND; omega
  have hGtN : (sr2lakptTab lay (·.nO)).getD τ 0 = (lay.ty β).nO := sr2lakpt_tab_get lay (·.nO) hτT
  have Gtn := Sr2lnkrexG.tab (l := sr2lakptTab lay (·.nO)) (Sr2lnkrexG.vat (W := W) (S := S)
    (PB := PB) (D := D) (ν := ν) (env := e14) (k := 11) (y := τ) (by simp [he14]) (by simp [he14])
    (hWn τ (by omega)))
    (fun y hy => by
      unfold sr2lakptTab at hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      have : (lay.tys j).nO ≤ sr2lakptP0K lay := by
        have := sr2lakpt_le_sumT lay (·.nO) (List.mem_range.1 hj)
        have h2 : sr2lakptP0PQ lay ≤ sr2lakptP0K lay := by unfold sr2lakptP0K; omega
        exact le_trans this h2
      exact hWn _ (by show (lay.tys j).nO ≤ _; omega))
    (by rw [sr2lakpt_tab_len]; exact hWn _ (by unfold sr2lakptP0K; omega))
  rw [hGtN] at Gtn
  have GA := Sr2lnkrexG.add (Sr2lnkrexG.add
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e14) (k := 8) (y := FR)
      (by simp [he14]) (by simp [he14]) (hWn FR (by omega)))
    (rd e14 7 LAY 15 (sr2lagOffOF lay) (by simp [he14]) (by simp [he14])
      (by rw [rH 15 (by norm_num)]; rfl) (by omega) (by omega)) (hWn _ (by omega)))
    (Sr2lnkrexG.add
      (rd e14 10 (LAY + (28 + 18 * β)) 17 (sr2lagOFoff lay β) (by simp [he14]) (by simp [he14])
        (by rw [rB 17 (by norm_num)]; rfl) (by omega) (by omega))
      (Sr2lnkrexG.mul (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e14)
        (k := 13) (y := κ) (by simp [he14]) (by simp [he14]) (hWn κ (by omega)))
        (Sr2lnkrexG.add (Sr2lnkrexG.c (hWn 1 (by omega))) Gtn (hWn _ (by omega)))
        (hWn _ (by rw [hOW] at hOWB; omega)))
      (hWn _ (by omega)))
    (hWn _ (by omega))
  have eA : FR + sr2lagOffOF lay + (sr2lagOFoff lay β + κ * (1 + (lay.ty β).nO)) = FR + F := by
    rw [← hOW]; omega
  rw [eA] at GA
  set e15 := e14 ++ [FR + F] with he15
  have hd'R := sr2lakpt_D_lt φ (F + 1 + q)
  have Gd' := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.add
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e15) (k := 14)
      (y := FR + F) (by simp [he15, he14]) (by simp [he15, he14]) (hWn _ (by omega)))
    (Sr2lnkrexG.c (hWn 1 (by omega))) (hWn _ (by omega)))
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e15) (k := 12) (y := q)
      (by simp [he15, he14]) (by simp [he15, he14]) (hWn q (by omega)))
    (hWn _ (by omega))) (by omega) (Or.inl (by omega))
    (by rw [show FR + F + 1 + q = FR + (F + 1 + q) by omega]; exact hfr _ hOF)
    (hWn _ (by omega))
  have G3 := sr2lakptP0_g3 (nc := nc) (OUT := OUT) (CTX := CTX) (s := s) (FR := FR) (ls := κ)
    (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (B := B)
    hlay hβ hτT hLP hPS h300 hUK (hfr F (by omega)) (by omega)
    (le_trans (sr2lakpt_D_lt φ F).le hrad) (le_trans hd'R.le hrad) hvB haB hq hEA hEV hW
  have G := Sr2lnkrexG.lett Gk (Sr2lnkrexG.lett GA (Sr2lnkrexG.lett Gd' G3))
  refine G.mono ?_
  simp only [sr2lakpt_tab_len]
  unfold sr2lakptP1T2
  omega

end Val2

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
# W16(a) affine kind RAM, point data: the unshifted omitted site numbers (`ModSr2LayAffineKindRamFrPtsPtV2`)

Prefix `sr2lakptP2`. The fill `V0N[r·mO + s] = W (sr2lakptP0Wd φ v a s)` (the omitted word before the
visible shift `−Vis`), `r = v·nP + a`; expression `sr2lakptP1E` (block from `SBO = CTX[4]`, frame address
`OFix β κ` from `FR = CTX[3]`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

section Val1

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **The value of the `U` site-number expression.** -/
theorem sr2lakptP2_val {nc OUT CTX s l₁ l₂ LAY FR SBO Xc B : ℕ} (hs : s < lay.mO)
    (hC0 : ν CTX = (l₁ : ℤ)) (hC1 : ν (CTX + 1) = (l₂ : ℤ)) (hC2 : ν (CTX + 2) = (LAY : ℤ))
    (hC3 : ν (CTX + 3) = (FR : ℤ)) (hC4 : ν (CTX + 4) = (SBO : ℤ))
    (hlay : Seg ν LAY (sr2lakqLay lay))
    (hfr : ∀ i < sr2lagND lay, ν (FR + i) = (sr2lagD φ i : ℤ))
    (hsbo : ∀ s' < lay.mO, ν (SBO + s') = (sr2lakptSB lay (·.nO) s' : ℤ))
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hCP : CTX + 40 ≤ PB) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hFP : FR + sr2lagND lay ≤ PB)
    (hSP : SBO + lay.mO ≤ PB) (hPS : PB ≤ S) (h300 : 300 ≤ B) (hND : sr2lagND lay + lay.nB + lay.mO ≤ B)
    (hUK : sr2lakptP0K lay ≤ B) (hTK : sr2lakptP1TK lay ≤ B) (hlab : lay.labS ≤ B)
    (hlabT : lay.labT ≤ B) (hlabST : lay.labS * lay.labT ≤ B) (hAT : lay.AP + lay.TP ≤ Xc) (hrad : sr2lagRad lay ≤ B)
    (hl1 : l₁ ≤ B) (hl2 : l₂ ≤ B)
    (hEA : lay.US + lay.OS + lay.FS ≤ B) (hEV : lay.UT + lay.OT + lay.FT ≤ B)
    (hW : ((S + 64 * B + 2 ^ 18 + sr2lakptP0K lay + 1000 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptP1E lay) [nc, OUT, PB, CTX, s]
      (sr2lakptW (sr2lakptP0Wd φ l₁ l₂ s)) (sr2lakptP1T lay Xc B) := by
  have hWn : ∀ x : ℕ, x ≤ S + 64 * B + 2 ^ 18 + sr2lakptP0K lay + 1000 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  obtain ⟨hβ, h1, h2⟩ := sr2lakpt_SB_spec lay (·.nO) hs
  set β := sr2lakptSB lay (·.nO) s with hβd
  have hτT := hty β hβ
  have rd : ∀ (env : List ℕ) (k X e y : ℕ), k < env.length → env.getD k 0 = X →
      ν (X + e) = (y : ℤ) → X + e < PB → y ≤ S + B →
      Sr2lnkrexG W S PB D ν (ld (add (v k) (c e))) env y 60 :=
    fun env k X e y hk hX hν hP hy => sr2lakptP0_rdc hk hX hν (by omega) hP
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
  have G9 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (rd e9 3 CTX 4 SBO (by simp [he9, he5])
    (by simp [he9, he5]) hC4 (by omega) (by omega))
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e9) (k := 4) (y := s)
      (by simp [he9, he5]) (by simp [he9, he5]) (hWn s (by omega))) (hWn _ (by omega)))
    (by omega) (Or.inl (by omega)) (hsbo s hs) (hWn β (by omega))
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
  have hnT : lay.nTy ≤ sr2lakptP0K lay := by unfold sr2lakptP0K; omega
  have G11 := Sr2lnkrexG.ldv (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := e11) (k := 10) (y := LAY + (28 + 18 * β)) (by simp [he11, he10, he9, he5])
      (by simp [he11, he10, he9, he5]) (hWn _ (by omega))) (by omega) (Or.inl (by omega))
    (by have := rB 0 (by norm_num); rw [Nat.add_zero] at this; rw [this]; rfl)
    (hWn (lay.blkTy β) (by omega))
  set e12 := e11 ++ [lay.blkTy β] with he12
  have hoff : lay.off (·.nO) β ≤ B := by omega
  have G12 := Sr2lnkrexG.sub (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := e12) (k := 4) (y := s) (by simp [he12, he11, he10, he9, he5])
      (by simp [he12, he11, he10, he9, he5]) (hWn s (by omega)))
    (rd e12 10 (LAY + (28 + 18 * β)) 2 (lay.off (·.nO) β) (by simp [he12, he11, he10, he9, he5])
      (by simp [he12, he11, he10, he9, he5]) (by rw [rB 2 (by norm_num)]; rfl) (by omega) (by omega))
  have G2 := sr2lakptP1_g2 φ (nc := nc) (OUT := OUT) (CTX := CTX) (s := s) (vv := l₁) (a := l₂)
    (LAY := LAY) (FR := FR) (β := β) (q := s - lay.off (·.nO) β) (Xc := Xc) (B := B) (W := W) (S := S)
    (PB := PB) (D := D) (ν := ν) hlay hβ hτT hfr hFP hLP hPS h300 hND hUK hTK hlab hlabT hlabST hAT hrad
    hl1 hl2 (by omega) hEA hEV
    (le_trans (by have := sr2lakpt_off_mono lay (·.oS) hβ.le; unfold Sr2lakLay.OS Sr2lakLay.tot at *
                  omega) hEA)
    (le_trans (by have := sr2lakpt_off_mono lay (·.oT) hβ.le; unfold Sr2lakLay.OT Sr2lakLay.tot at *
                  omega) hEV) hW
  have G := Sr2lnkrexG.lett G5 (Sr2lnkrexG.lett G6 (Sr2lnkrexG.lett G7 (Sr2lnkrexG.lett G8
    (Sr2lnkrexG.lett G9 (Sr2lnkrexG.lett G10 (Sr2lnkrexG.lett G11 (Sr2lnkrexG.lett G12 G2)))))))
  rw [sr2lakptP0_math φ l₁ l₂ s hs hty]
  refine G.mono ?_
  unfold sr2lakptP1T sr2lakptP1T2 sr2lakptP0T3
  omega

end Val1

/-- The total value of the fill. -/
def sr2lakptP2F (lay : Sr2lakLay) (φ : Sr2lakDig lay) (l₁ l₂ s : ℕ) : ℕ :=
  if h : s < lay.mO then sr2lakptW (sr2lakptP0Wd φ l₁ l₂ s) else 0

set_option maxHeartbeats 4000000 in
/-- **The `USN` fill.** -/
theorem sr2lakptP2_fill {lay : Sr2lakLay} (φ : Sr2lakDig lay) {lim : Limits} {P : Program}
    {p iX iE iDiv iPow iLog d : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptP1E lay)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {n1 n2 TAB PB CTX LAY FR SBO Xc B : ℕ}
    (hC2 : μ (CTX + 2) = (LAY : ℤ)) (hC3 : μ (CTX + 3) = (FR : ℤ)) (hC4 : μ (CTX + 4) = (SBO : ℤ))
    (hlay : Seg μ LAY (sr2lakqLay lay))
    (hfr : ∀ i < sr2lagND lay, μ (FR + i) = (sr2lagD φ i : ℤ))
    (hsbo : ∀ s' < lay.mO, μ (SBO + s') = (sr2lakptSB lay (·.nO) s' : ℤ))
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hout : ∀ a, (CTX + 2 ≤ a ∧ a < CTX + 40) ∨ (LAY ≤ a ∧ a < LAY + (28 + 18 * lay.nB)) ∨
      (FR ≤ a ∧ a < FR + sr2lagND lay) ∨ (SBO ≤ a ∧ a < SBO + lay.mO) →
      Sr2lakptPfOut CTX TAB (n1 * n2 * lay.mO) PB a)
    (hCT : CTX + 2 ≤ TAB ∨ TAB + n1 * n2 * lay.mO ≤ CTX) (hCS2 : CTX + 40 ≤ PB)
    (hTP : TAB + n1 * n2 * lay.mO ≤ PB) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB)
    (hFP : FR + sr2lagND lay ≤ PB) (hSP : SBO + lay.mO ≤ PB)
    (hsp : PB + 60 ≤ lim.space) (hnn : n1 * n2 ≤ lim.space)
    (h300 : 300 ≤ B) (hND : sr2lagND lay + lay.nB + lay.mO ≤ B) (hUK : sr2lakptP0K lay ≤ B) (hTK : sr2lakptP1TK lay ≤ B)
    (hlab : lay.labS ≤ B) (hlabT : lay.labT ≤ B) (hlabST : lay.labS * lay.labT ≤ B)
    (hAT : lay.AP + lay.TP ≤ Xc) (hrad : sr2lagRad lay ≤ B) (hn1 : n1 ≤ B) (hn2 : n2 ≤ B)
    (hEA : lay.US + lay.OS + lay.FS ≤ B) (hEV : lay.UT + lay.OT + lay.FT ≤ B)
    (hW : ((lim.space + 64 * B + 2 ^ 18 + sr2lakptP0K lay + 1000 : ℕ) : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P p d [(n1 : ℤ), (n2 : ℤ), (lay.mO : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T n1 n2 lay.mO (sr2lakptP1T lay Xc B)) fun res μ' => res = 0 ∧
      (∀ l₁ < n1, ∀ l₂ < n2, ∀ s (hs : s < lay.mO), μ' (TAB + (l₁ * n2 + l₂) * lay.mO + s) =
        (sr2lakptW (sr2lakptP0Wd φ l₁ l₂ s) : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX TAB (n1 * n2 * lay.mO) PB a → μ' a = μ a := by
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show lim.space ≤ lim.space + 64 * B + 2 ^ 18 + sr2lakptP0K lay + 1000 by omega)) hW
  have M := sr2lakptPf_meets (μ := μ) (D := 60) (f := sr2lakptP2F lay φ) hp hX hE hdiv hpow hlog
    hCT (by omega) hTP (sr2lakptP1_dep lay) hsp hnn hsw hd
    fun l₁ hl₁ l₂ hl₂ s hs ν hag hν0 hν1 => by
      have hS : ∀ a, (CTX + 2 ≤ a ∧ a < CTX + 40) ∨ (LAY ≤ a ∧ a < LAY + (28 + 18 * lay.nB)) ∨
          (FR ≤ a ∧ a < FR + sr2lagND lay) ∨ (SBO ≤ a ∧ a < SBO + lay.mO) → ν a = μ a :=
        fun a ha => hag a (hout a ha)
      have hlay' : Seg ν LAY (sr2lakqLay lay) := by
        intro i hi
        rw [hS (LAY + i) (Or.inr (Or.inl ⟨by omega, by
          have := sr2lakqk_lay_len lay; omega⟩))]
        exact hlay i hi
      unfold sr2lakptP2F
      rw [dif_pos hs]
      exact sr2lakptP2_val φ (S := lim.space) (PB := PB) (ν := ν) (Xc := Xc) (B := B) hs hν0 hν1
        (by rw [hS (CTX + 2) (Or.inl ⟨by omega, by omega⟩), hC2])
        (by rw [hS (CTX + 3) (Or.inl ⟨by omega, by omega⟩), hC3])
        (by rw [hS (CTX + 4) (Or.inl ⟨by omega, by omega⟩), hC4]) hlay'
        (fun i hi => by rw [hS (FR + i) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]; exact hfr i hi)
        (fun s' hs' => by
          rw [hS (SBO + s') (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))]; exact hsbo s' hs')
        hty hCS2 hLP hFP hSP (by omega) h300 hND hUK hTK hlab hlabT hlabST hAT hrad (by omega) (by omega) hEA hEV hW
  refine M.mono le_rfl fun res μ' ⟨h1, h2, h3⟩ => ⟨h1, fun l₁ hl₁ l₂ hl₂ s hs => ?_, h3⟩
  rw [h2 l₁ hl₁ l₂ hl₂ s hs]
  unfold sr2lakptP2F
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
# W16(a) affine kind RAM, point data: the visible shift, math (`ModSr2LayAffineKindRamFrPtsPtV3M`)

Prefix `sr2lakptP3`. `sr2lakptP3N`: the natural number `N` with `Vis = N` in `ZMod 17`
(`sr2lakptP3_vis`: `(−Vis).val = (17 − N % 17) % 17`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

section Math

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- The five label numbers: `apR`, `spR`, `rlR` (of `ls`), `tpR`, `rtR` (of `lt`). -/
def sr2lakptP3apR (ls : ℕ) : ℕ := ls / (2 ^ lay.RL * 17 ^ lay.SP)
def sr2lakptP3spR (ls : ℕ) : ℕ := ls / 2 ^ lay.RL % 17 ^ lay.SP
def sr2lakptP3rlR (ls : ℕ) : ℕ := ls % 2 ^ lay.RL
def sr2lakptP3tpR (lt : ℕ) : ℕ := lt / 2 ^ lay.RT
def sr2lakptP3rtR (lt : ℕ) : ℕ := lt % 2 ^ lay.RT

/-- The label coordinate `c` as a number. -/
def sr2lakptP3lc (ls lt c : ℕ) : ℕ :=
  if c < lay.AP then sr2lakptP3apR (lay := lay) ls / 2 ^ c % 2
  else if c < lay.AP + lay.SP then sr2lakptP3spR (lay := lay) ls / 17 ^ (c - lay.AP) % 17
  else if c < lay.AP + lay.SP + lay.RL then
    sr2lakptP3rlR (lay := lay) ls / 2 ^ (c - lay.AP - lay.SP) % 2
  else if c < lay.AP + lay.SP + lay.RL + lay.TP then
    sr2lakptP3tpR (lay := lay) lt / 2 ^ (c - lay.AP - lay.SP - lay.RL) % 2
  else sr2lakptP3rtR (lay := lay) lt / 2 ^ (c - lay.AP - lay.SP - lay.RL - lay.TP) % 2

/-- The label coordinates, number of columns. -/
def sr2lakptP3dL (lay : Sr2lakLay) : ℕ := lay.AP + lay.SP + lay.RL + (lay.TP + lay.RT)

/-- The pure part of row `r`. -/
def sr2lakptP3Pl (ls lt β r : ℕ) : ℕ :=
  ∑ c ∈ range (sr2lakptP3dL lay),
    (sr2lakptPv φ β r (lay.dX + lay.dZ + c) % 17) * sr2lakptP3lc (lay := lay) ls lt c

/-- The `J` entry. -/
def sr2lakptP3Jv (ls β c : ℕ) : ℕ :=
  if lay.off (·.nJ) β + c < lay.dX then 0
  else sr2lakptP3spR (lay := lay) ls / 17 ^ (lay.off (·.nJ) β + c - lay.dX) % 17

/-- **The number `N`** (`Vis = N`). -/
def sr2lakptP3N (ls lt β q : ℕ) : ℕ :=
  (∑ i ∈ range (lay.ty β).ap, ((lay.ty β).Lt q i).val *
      (sr2lakptP3apR (lay := lay) ls / 2 ^ (lay.off (·.ap) β + i) % 2)) +
  (∑ i ∈ range (lay.ty β).tp, ((lay.ty β).Lt q ((lay.ty β).ap + i)).val *
      (sr2lakptP3tpR (lay := lay) lt / 2 ^ (lay.off (·.tp) β + i) % 2)) +
  (∑ c ∈ range (lay.ty β).nJ, ((lay.ty β).Lt q ((lay.ty β).ap + (lay.ty β).tp + c)).val *
      sr2lakptP3Jv (lay := lay) ls β c) +
  ∑ r ∈ range (lay.ty β).rho, ((lay.ty β).Lt q (sr2lakptA (lay.ty β) + r)).val *
      sr2lakptP3Pl φ ls lt β r

theorem sr2lakptP3_bit (x i : ℕ) :
    ((if x.testBit i then 1 else 0 : ZMod 17)) = ((x / 2 ^ i % 2 : ℕ) : ZMod 17) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h := Nat.mod_lt (x / 2 ^ i) (show 0 < 2 by norm_num)
  by_cases h1 : x / 2 ^ i % 2 = 1
  · simp [h1]
  · have : x / 2 ^ i % 2 = 0 := by omega
    simp [this]

theorem sr2lakptP3_lc (ls lt c : ℕ) :
    sr2lagLabCoord lay ls lt c = ((sr2lakptP3lc (lay := lay) ls lt c : ℕ) : ZMod 17) := by
  unfold sr2lagLabCoord sr2lakptP3lc
  by_cases h1 : c < lay.AP
  · rw [if_pos h1, if_pos h1]; exact sr2lakptP3_bit _ _
  rw [if_neg h1, if_neg h1]
  by_cases h2 : c < lay.AP + lay.SP
  · rw [if_pos h2, if_pos h2]; rfl
  rw [if_neg h2, if_neg h2]
  by_cases h3 : c < lay.AP + lay.SP + lay.RL
  · rw [if_pos h3, if_pos h3]; exact sr2lakptP3_bit _ _
  rw [if_neg h3, if_neg h3]
  by_cases h4 : c < lay.AP + lay.SP + lay.RL + lay.TP
  · rw [if_pos h4, if_pos h4]; exact sr2lakptP3_bit _ _
  rw [if_neg h4, if_neg h4]; exact sr2lakptP3_bit _ _

theorem sr2lakptP3_Pout (ls lt β r : ℕ) :
    sr2lagPout φ 0 0 (sr2lagLabCoord lay ls lt) β r =
      ((sr2lakptP3Pl φ ls lt β r : ℕ) : ZMod 17) := by
  unfold sr2lagPout sr2lakptP3Pl
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, zero_add]
  rw [Nat.cast_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [sr2lakptP3_lc, Nat.cast_mul]
  congr 1

theorem sr2lakptP3_J (ls β c : ℕ) :
    sr2lagJ φ 0 (sr2lagSPd lay ls) β c = ((sr2lakptP3Jv (lay := lay) ls β c : ℕ) : ZMod 17) := by
  unfold sr2lagJ sr2lagM sr2lakptP3Jv
  by_cases hm : lay.off (·.nJ) β + c < lay.dX
  · rw [dif_pos hm, if_pos hm]; simp
  · rw [dif_neg hm, if_neg hm]
    simp only [Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
    unfold sr2lagSPd sr2lakptP3spR
    rfl

theorem sr2lakptP3_vis (ls lt β q : ℕ) :
    sr2lagVis φ ls lt β q = ((sr2lakptP3N φ ls lt β q : ℕ) : ZMod 17) := by
  unfold sr2lagVis sr2lagLoc sr2lakptP3N
  have hn : (lay.ty β).nIn = (lay.ty β).ap + (lay.ty β).tp + (lay.ty β).nJ + (lay.ty β).rho := rfl
  rw [hn, sum_range_add, sum_range_add, sum_range_add]
  push_cast
  congr 1
  congr 1
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    unfold sr2lagInp
    rw [if_pos hi']
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
    congr 1
    exact sr2lakptP3_bit _ _
  · refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    unfold sr2lagInp
    rw [if_neg (by omega), if_pos (by omega),
      show (lay.ty β).ap + i - (lay.ty β).ap = i by omega]
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
    congr 1
    exact sr2lakptP3_bit _ _
  · refine sum_congr rfl fun c hc => ?_
    have hc' := mem_range.1 hc
    unfold sr2lagInp
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), sr2lakptP3_J,
      show (lay.ty β).ap + (lay.ty β).tp + c - (lay.ty β).ap - (lay.ty β).tp = c by omega]
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
  · refine sum_congr rfl fun r hr => ?_
    unfold sr2lagInp
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), sr2lakptP3_Pout]
    rw [show (lay.ty β).ap + (lay.ty β).tp + (lay.ty β).nJ + r - (lay.ty β).ap - (lay.ty β).tp -
      (lay.ty β).nJ = r by omega]
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
    rfl

/-- **The visible shift number.** -/
theorem sr2lakptP3_negVis (ls lt β q : ℕ) :
    (-(sr2lagVis φ ls lt β q)).val = (17 - sr2lakptP3N φ ls lt β q % 17) % 17 := by
  rw [sr2lakptP3_vis, sr2lakpt_negv]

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
# W16(a) affine kind RAM, point data: the visible shift expression (`ModSr2LayAffineKindRamFrPtsPtV3E`)

Prefix `sr2lakptP3`. The expression `sr2lakptP3E lay` (env `[nc, OUT, PB, CTX, s]`, row `CTX[0]`, pool word `CTX[1]`).
Levels: `5 v, 6 a, 7 LAY, 8 FR, 9 β, 10` block record, `11 τ, 12 q`, `13 ls, 14 lt, 15 Q = labS/2^AP`,
`16 apR, 17 2^RL, 18 17^SP, 19 spR, 20 rlR, 21 tpR, 22 rtR, 23` P-address, `24 dL`; loop indices `25, 26`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-- `17 ^ k`, as a product of `k` copies of `17` (independent of the layout). -/
def sr2lakptP3Pow (k : Sr2lnkrexE) : Sr2lnkrexE := red .prod k (c 1) (c 17)

/-- The header cell `e`. -/
def sr2lakptP3H (e : ℕ) : Sr2lnkrexE := ld (add (v 7) (c e))

/-- The block-record cell `e`. -/
def sr2lakptP3R (e : ℕ) : Sr2lnkrexE := ld (add (v 10) (c e))

/-- The `Lt` entry at input `o + i`. -/
def sr2lakptP3LtE (lay : Sr2lakLay) (o i : Sr2lnkrexE) : Sr2lnkrexE :=
  tab (sr2lakptLtT lay) (add (add (mul (v 11) (c (sr2lakptLQ lay * sr2lakptLC lay)))
    (mul (v 12) (c (sr2lakptLC lay)))) (add o i))

/-- Digit `k` of `spR` (env length `ℓ`). -/
def sr2lakptP3Sd (ℓ : ℕ) (k : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lnkrexmMd ℓ (sr2lnkrexmLdiv ℓ (v 19) (sr2lakptP3Pow k)) (c 17)

/-- The label coordinate `c = v 26` (env length 27). -/
def sr2lakptP3LC (lay : Sr2lakLay) : Sr2lnkrexE :=
  Sr2lnkrexE.lt (v 26) (sr2lakptP3H 3) (sr2lakptUwBit 27 (v 16) (v 26))
  (Sr2lnkrexE.lt (v 26) (add (sr2lakptP3H 3) (sr2lakptP3H 4))
    (sr2lakptP3Sd 27 (sub (v 26) (sr2lakptP3H 3)))
  (Sr2lnkrexE.lt (v 26) (add (add (sr2lakptP3H 3) (sr2lakptP3H 4)) (sr2lakptP3H 5))
    (sr2lakptUwBit 27 (v 20) (sub (sub (v 26) (sr2lakptP3H 3)) (sr2lakptP3H 4)))
  (Sr2lnkrexE.lt (v 26) (add (add (add (sr2lakptP3H 3) (sr2lakptP3H 4)) (sr2lakptP3H 5)) (sr2lakptP3H 6))
    (sr2lakptUwBit 27 (v 21) (sub (sub (sub (v 26) (sr2lakptP3H 3)) (sr2lakptP3H 4)) (sr2lakptP3H 5)))
    (sr2lakptUwBit 27 (v 22) (sub (sub (sub (sub (v 26) (sr2lakptP3H 3)) (sr2lakptP3H 4))
      (sr2lakptP3H 5)) (sr2lakptP3H 6))))))

def sr2lakptP3S1 (lay : Sr2lakLay) : Sr2lnkrexE :=
  red .sum (tab (sr2lakptTab lay (·.ap)) (v 11)) (c 0)
    (mul (sr2lakptP3LtE lay (c 0) (v 25))
      (sr2lakptUwBit 26 (v 16) (add (sr2lakptP3R 5) (v 25))))

def sr2lakptP3S2 (lay : Sr2lakLay) : Sr2lnkrexE :=
  red .sum (tab (sr2lakptTab lay (·.tp)) (v 11)) (c 0)
    (mul (sr2lakptP3LtE lay (tab (sr2lakptTab lay (·.ap)) (v 11)) (v 25))
      (sr2lakptUwBit 26 (v 21) (add (sr2lakptP3R 8) (v 25))))

def sr2lakptP3S3 (lay : Sr2lakLay) : Sr2lnkrexE :=
  red .sum (tab (sr2lakptTab lay (·.nJ)) (v 11)) (c 0)
    (mul (sr2lakptP3LtE lay (tab (sr2lakptTab lay sr2lakptApTp) (v 11)) (v 25))
      (Sr2lnkrexE.lt (add (sr2lakptP3R 4) (v 25)) (sr2lakptP3H 1) (c 0)
        (sr2lakptP3Sd 26 (sub (add (sr2lakptP3R 4) (v 25)) (sr2lakptP3H 1)))))

def sr2lakptP3S4 (lay : Sr2lakLay) : Sr2lnkrexE :=
  red .sum (tab (sr2lakptTab lay (·.rho)) (v 11)) (c 0)
    (mul (sr2lakptP3LtE lay (tab (sr2lakptTab lay sr2lakptA) (v 11)) (v 25))
      (red .sum (v 24) (c 0)
        (mul (sr2lnkrexmMd 27 (ld (add (v 23) (add (mul (v 25) (sr2lakptP3H 11)) (v 26)))) (c 17))
          (sr2lakptP3LC lay))))

/-- The body (env length 25). -/
def sr2lakptP3B (lay : Sr2lakLay) : Sr2lnkrexE :=
  sr2lnkrexmMd 25 (sub (c 17) (sr2lnkrexmMd 25
    (add (add (add (sr2lakptP3S1 lay) (sr2lakptP3S2 lay)) (sr2lakptP3S3 lay)) (sr2lakptP3S4 lay))
    (c 17))) (c 17)

/-- Levels `13 …`: the label numbers. -/
def sr2lakptP3E2 (lay : Sr2lakLay) : Sr2lnkrexE :=
  lett (sr2lnkrexmLmd 13 (sr2lakptUwDv 13 (v 6)
      (add (add (sr2lakptP3H 21) (sr2lakptP3H 22)) (sr2lakptP3H 23))) (sr2lakptP3H 18)) <|
  lett (sr2lnkrexmLmd 14 (sr2lakptUwDv 14 (v 5)
      (add (add (sr2lakptP3H 24) (sr2lakptP3H 25)) (sr2lakptP3H 26))) (sr2lakptP3H 19)) <|
  lett (sr2lnkrexmLdiv 15 (sr2lakptP3H 18) (pow2 (sr2lakptP3H 3))) <|
  lett (sr2lnkrexmLdiv 16 (v 13) (v 15)) <|
  lett (pow2 (sr2lakptP3H 5)) <|
  lett (sr2lnkrexmLdiv 18 (v 15) (v 17)) <|
  lett (sr2lnkrexmLmd 19 (sr2lnkrexmLdiv 19 (v 13) (v 17)) (v 18)) <|
  lett (sr2lnkrexmLmd 20 (v 13) (v 17)) <|
  lett (sr2lakptUwDv 21 (v 14) (sr2lakptP3H 7)) <|
  lett (sr2lnkrexmLmd 22 (v 14) (pow2 (sr2lakptP3H 7))) <|
  lett (add (add (add (v 8) (sr2lakptP3H 12)) (mul (sr2lakptP3R 3) (sr2lakptP3H 11)))
    (add (sr2lakptP3H 1) (sr2lakptP3H 2))) <|
  lett (add (add (add (add (sr2lakptP3H 3) (sr2lakptP3H 4)) (sr2lakptP3H 5)) (sr2lakptP3H 6))
    (sr2lakptP3H 7)) <|
  sr2lakptP3B lay

/-- **The `VIS` expression** (env `[nc, OUT, PB, CTX, s]`). -/
def sr2lakptP3E (lay : Sr2lakLay) : Sr2lnkrexE :=
  lett (ld (add (v 3) (c 0))) <|
  lett (ld (add (v 3) (c 1))) <|
  lett (ld (add (v 3) (c 2))) <|
  lett (ld (add (v 3) (c 3))) <|
  lett (ld (add (ld (add (v 3) (c 4))) (v 4))) <|
  lett (add (v 7) (add (c 28) (mul (c 18) (v 9)))) <|
  lett (ld (v 10)) <|
  lett (sub (v 4) (ld (add (v 10) (c 2)))) <|
  sr2lakptP3E2 lay

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sr2lakptP3_dep (lay : Sr2lakLay) : 5 + sr2lnkrexDep (sr2lakptP3E lay) ≤ 60 := by
  unfold sr2lakptP3E sr2lakptP3E2 sr2lakptP3B sr2lakptP3S1 sr2lakptP3S2 sr2lakptP3S3 sr2lakptP3S4
    sr2lakptP3LC sr2lakptP3LtE sr2lakptP3Sd sr2lakptP3Pow sr2lakptP3H sr2lakptP3R sr2lakptUwBit sr2lakptUwDv
    sr2lnkrexmLmd sr2lnkrexmLdiv sr2lnkrexmMd
  simp only [sr2lnkrexDep]
  decide

/-- The expression depends on the layout only through `nTy` and `tys` (not on `SP` etc.). -/
theorem sr2lakptP3E_sk (lay : Sr2lakLay) :
    sr2lakptP3E lay = sr2lakptP3E (sr2lakptSk lay.nTy lay.tys) := rfl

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
# W16(a) affine kind RAM, point data: the visible shift expression, value part 1 (`ModSr2LayAffineKindRamFrPtsPtV3V`)

Prefix `sr2lakptP3`. The generic node lemmas and the label-number lets (levels 13..24).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-- Word bound constant (layout only). -/
def sr2lakptP3K (lay : Sr2lakLay) : ℕ :=
  sr2lakptFoK lay + sr2lakptP0K lay + sr2lakptP1TK lay + sr2lakptP3dL lay + lay.dIn + lay.RHO +
    4096 * (sr2lakptFoK lay + 1) * (sr2lakptP3dL lay + 1) + 1000

/-- The per-node time bound: `Xc` bounds the layout quantities, `B` the runtime values. -/
def sr2lakptP3TT (Xc B : ℕ) : ℕ := 6000 + 100 * Xc + 12 * sr2lakptUwBT B

/-- **The context of the value proofs.** -/
structure Sr2lakptP3Ctx (lay : Sr2lakLay) (W : ℤ) (S PB B Xc LAY : ℕ) (ν : ℕ → ℤ) : Prop where
  hlay : Seg ν LAY (sr2lakqLay lay)
  hLP : LAY + (28 + 18 * lay.nB) ≤ PB
  hPS : PB ≤ S
  hW : ((S + 64 * B + 2 ^ 18 + sr2lakptP3K lay + 1000 : ℕ) : ℤ) ≤ W
  h300 : 300 ≤ B
  hXc : Xc ≤ B
  hK : sr2lakptP3K lay ≤ Xc
  hlab : lay.labS ≤ Xc
  hlabT : lay.labT ≤ Xc
  hEA : lay.US + lay.OS + lay.FS ≤ Xc
  hEV : lay.UT + lay.OT + lay.FT ≤ Xc
  hND : sr2lagND lay ≤ Xc
  hJ : lay.JT ≤ lay.dX + lay.SP
  hrad : sr2lagRad lay ≤ Xc

section Gen

variable {lay : Sr2lakLay} {W : ℤ} {S PB B Xc LAY : ℕ} {ν : ℕ → ℤ} {D : ℕ}

theorem sr2lakptP3_wn (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {x : ℕ}
    (hx : x ≤ S + 64 * B + 2 ^ 18 + sr2lakptP3K lay + 1000) : (x : ℤ) ≤ W :=
  le_trans (by exact_mod_cast hx) C.hW

theorem sr2lakptP3_v (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {E : List ℕ} {k x : ℕ}
    (hk : k < E.length) (hg : E.getD k 0 = x) (hx : x ≤ S + 64 * B) :
    Sr2lnkrexG W S PB D ν (v k) E x 15 :=
  Sr2lnkrexG.vat hk hg (sr2lakptP3_wn C (by omega))

/-- Read of a header cell. -/
theorem sr2lakptP3_rH (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {E : List ℕ} {e y : ℕ}
    (hk : 7 < E.length) (hg : E.getD 7 0 = LAY) (he : e < 28) (hy : (sr2lakqHdr lay).getD e 0 = y)
    (hyB : y ≤ S + 64 * B) :
    Sr2lnkrexG W S PB D ν (sr2lakptP3H e) E y 60 := by
  have hr := sr2lakqk_seg_hdr C.hlay he
  have hlen : (sr2lakqHdr lay).length = 28 := rfl
  have := C.hLP; have := C.hPS
  refine sr2lakptP0_rdc hk hg (by rw [hr, hy]) (by omega) (by omega) (sr2lakptP3_wn C (by omega))
    (sr2lakptP3_wn C (by omega))

/-- Read of a block-record cell. -/
theorem sr2lakptP3_rR (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {E : List ℕ} {β e y : ℕ}
    (hβ : β < lay.nB) (hk : 10 < E.length) (hg : E.getD 10 0 = LAY + (28 + 18 * β)) (he : e < 18)
    (hy : (sr2lakqBlk lay β).getD e 0 = y) (hyB : y ≤ S + 64 * B) :
    Sr2lnkrexG W S PB D ν (sr2lakptP3R e) E y 60 := by
  have hr := sr2lakqk_seg_blk C.hlay hβ he
  have := C.hLP; have := C.hPS
  have hlt : lay.nB * 18 ≥ 18 * β + 18 := by nlinarith
  refine sr2lakptP0_rdc hk hg (by rw [show LAY + (28 + 18 * β) + e = LAY + (28 + 18 * β + e) by omega, hr, hy])
    (by omega) (by omega) (sr2lakptP3_wn C (by omega)) (sr2lakptP3_wn C (by omega))

theorem sr2lakptP3_ldT (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {x y : ℕ} (hx : x ≤ B) (hy : y ≤ B) :
    sr2lnkrexmLdT x y ≤ sr2lakptUwBT B := by
  have := sr2lnkrexm_ldT_mono (x := x) (y := y) (X := B) (Y := B) hx hy
  unfold sr2lakptUwBT sr2lakptUwDT; omega

theorem sr2lakptP3_dvT (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) :
    sr2lakptUwDT B ≤ sr2lakptUwBT B := by
  unfold sr2lakptUwBT; omega

theorem sr2lakptP3_pos (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) : 1 ≤ B := by
  have := C.h300; omega

theorem sr2lakptP3_xB (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {x : ℕ} (h : x ≤ Xc) : x ≤ B :=
  le_trans h C.hXc

theorem sr2lakptP3_labS1 (lay : Sr2lakLay) : 1 ≤ lay.labS :=
  Nat.one_le_iff_ne_zero.2 (by unfold Sr2lakLay.labS; positivity)
theorem sr2lakptP3_labT1 (lay : Sr2lakLay) : 1 ≤ lay.labT :=
  Nat.one_le_iff_ne_zero.2 (by unfold Sr2lakLay.labT; positivity)

/-- `ls = a / 2^(US+OS+FS) % labS`, at level `ℓ` of an environment with `a` at `6`. -/
theorem sr2lakptP3_gls (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {E : List ℕ} {a : ℕ}
    (hl : E.length = 13) (h6 : E.getD 6 0 = a) (h7 : E.getD 7 0 = LAY) (haB : a ≤ B) :
    Sr2lnkrexG W S PB D ν (sr2lnkrexmLmd 13 (sr2lakptUwDv 13 (v 6)
      (add (add (sr2lakptP3H 21) (sr2lakptP3H 22)) (sr2lakptP3H 23))) (sr2lakptP3H 18)) E
      (sr2lagLabS lay a) (sr2lakptP3TT Xc B) := by
  have hB1 := sr2lakptP3_pos C
  have hXcB := C.hXc
  have hFS : lay.FS ≤ B := by have := C.hEA; omega
  have hl7 : 7 < E.length := by omega
  have g7 : ∀ x, (E ++ [x]).getD 7 0 = LAY := fun x => by
    rw [List.getD_append _ _ _ _ hl7]; exact h7
  have GK := Sr2lnkrexG.add (Sr2lnkrexG.add
    (sr2lakptP3_rH (D := D) C (E := E ++ [a]) (e := 21) (y := lay.US) (by simp; omega) (g7 a) (by norm_num) rfl (by have := C.hEA; omega))
    (sr2lakptP3_rH (D := D) C (E := E ++ [a]) (e := 22) (y := lay.OS) (by simp; omega) (g7 a) (by norm_num) rfl (by have := C.hEA; omega))
    (sr2lakptP3_wn C (by have := C.hEA; omega)))
    (sr2lakptP3_rH (D := D) C (E := E ++ [a]) (e := 23) (y := lay.FS) (by simp; omega) (g7 a) (by norm_num) rfl (by have := C.hEA; omega))
    (sr2lakptP3_wn C (by have := C.hEA; omega))
  have Gdv := Sr2lnkrexG.uwDv (ℓ := 13) (B := B) hl
    (sr2lakptP3_v (D := D) C (E := E) (k := 6) (x := a) (by omega) h6 (by omega)) GK haB hB1
    (sr2lakptP3_wn C (by omega))
  have hdvB : a / 2 ^ (lay.US + lay.OS + lay.FS) ≤ B := le_trans (Nat.div_le_self _ _) haB
  have Glab := sr2lakptP3_rH (D := D) C (E := E ++ [a / 2 ^ (lay.US + lay.OS + lay.FS)]) (e := 18)
    (y := lay.labS) (by simp; omega) (g7 _) (by norm_num) rfl (by have := C.hlab; omega)
  have Gls := Sr2lnkrexG.lmd (ℓ := 13) hl Gdv Glab (sr2lakptP3_labS1 lay)
    (sr2lakptP3_wn C (by have := C.hlab; omega))
  have hls : a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS = sr2lagLabS lay a := by
    unfold sr2lagLabS; rw [← pow_add, ← pow_add]
  rw [hls] at Gls
  refine Gls.mono ?_
  have := sr2lakptP3_ldT C hdvB (sr2lakptP3_xB C C.hlab)
  have := sr2lakptP3_dvT C
  unfold sr2lakptP3TT
  omega

theorem sr2lakptP3_glt (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {E : List ℕ} {vv : ℕ}
    (hl : E.length = 14) (h5 : E.getD 5 0 = vv) (h7 : E.getD 7 0 = LAY) (hvB : vv ≤ B) :
    Sr2lnkrexG W S PB D ν (sr2lnkrexmLmd 14 (sr2lakptUwDv 14 (v 5)
      (add (add (sr2lakptP3H 24) (sr2lakptP3H 25)) (sr2lakptP3H 26))) (sr2lakptP3H 19)) E
      (sr2lagLabT lay vv) (sr2lakptP3TT Xc B) := by
  have hB1 := sr2lakptP3_pos C
  have hXcB := C.hXc
  have hl7 : 7 < E.length := by omega
  have g7 : ∀ x, (E ++ [x]).getD 7 0 = LAY := fun x => by
    rw [List.getD_append _ _ _ _ hl7]; exact h7
  have GK := Sr2lnkrexG.add (Sr2lnkrexG.add
    (sr2lakptP3_rH (D := D) C (E := E ++ [vv]) (e := 24) (y := lay.UT) (by simp; omega) (g7 vv) (by norm_num) rfl (by have := C.hEV; omega))
    (sr2lakptP3_rH (D := D) C (E := E ++ [vv]) (e := 25) (y := lay.OT) (by simp; omega) (g7 vv) (by norm_num) rfl (by have := C.hEV; omega))
    (sr2lakptP3_wn C (by have := C.hEV; omega)))
    (sr2lakptP3_rH (D := D) C (E := E ++ [vv]) (e := 26) (y := lay.FT) (by simp; omega) (g7 vv) (by norm_num) rfl (by have := C.hEV; omega))
    (sr2lakptP3_wn C (by have := C.hEV; omega))
  have Gdv := Sr2lnkrexG.uwDv (ℓ := 14) (B := B) hl
    (sr2lakptP3_v (D := D) C (E := E) (k := 5) (x := vv) (by omega) h5 (by omega)) GK hvB hB1
    (sr2lakptP3_wn C (by omega))
  have hdvB : vv / 2 ^ (lay.UT + lay.OT + lay.FT) ≤ B := le_trans (Nat.div_le_self _ _) hvB
  have Glab := sr2lakptP3_rH (D := D) C (E := E ++ [vv / 2 ^ (lay.UT + lay.OT + lay.FT)]) (e := 19)
    (y := lay.labT) (by simp; omega) (g7 _) (by norm_num) rfl (by have := C.hlabT; omega)
  have Gls := Sr2lnkrexG.lmd (ℓ := 14) hl Gdv Glab (sr2lakptP3_labT1 lay)
    (sr2lakptP3_wn C (by have := C.hlabT; omega))
  have hls : vv / 2 ^ (lay.UT + lay.OT + lay.FT) % lay.labT = sr2lagLabT lay vv := by
    unfold sr2lagLabT; rw [← pow_add, ← pow_add]
  rw [hls] at Gls
  refine Gls.mono ?_
  have := sr2lakptP3_ldT C hdvB (sr2lakptP3_xB C C.hlabT)
  have := sr2lakptP3_dvT C
  unfold sr2lakptP3TT
  omega

theorem sr2lakptP3_labSE (lay : Sr2lakLay) : lay.labS = 2 ^ lay.AP * (2 ^ lay.RL * 17 ^ lay.SP) := by
  unfold Sr2lakLay.labS; ring

theorem sr2lakptP3_labTE (lay : Sr2lakLay) : lay.labT = 2 ^ lay.TP * 2 ^ lay.RT := rfl

theorem sr2lakptP3_bAP (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) : 2 ^ lay.AP ≤ Xc := by
  have := C.hlab; rw [sr2lakptP3_labSE] at this
  exact le_trans (Nat.le_mul_of_pos_right _ (by positivity)) this
theorem sr2lakptP3_bQ (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) : 2 ^ lay.RL * 17 ^ lay.SP ≤ Xc := by
  have := C.hlab; rw [sr2lakptP3_labSE] at this
  exact le_trans (Nat.le_mul_of_pos_left _ (by positivity)) this
theorem sr2lakptP3_bRL (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) : 2 ^ lay.RL ≤ Xc :=
  le_trans (Nat.le_mul_of_pos_right _ (by positivity)) (sr2lakptP3_bQ C)
theorem sr2lakptP3_bSP (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) : 17 ^ lay.SP ≤ Xc :=
  le_trans (Nat.le_mul_of_pos_left _ (by positivity)) (sr2lakptP3_bQ C)
theorem sr2lakptP3_bTP (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) : 2 ^ lay.TP ≤ Xc := by
  have := C.hlabT; rw [sr2lakptP3_labTE] at this
  exact le_trans (Nat.le_mul_of_pos_right _ (by positivity)) this
theorem sr2lakptP3_bRT (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) : 2 ^ lay.RT ≤ Xc := by
  have := C.hlabT; rw [sr2lakptP3_labTE] at this
  exact le_trans (Nat.le_mul_of_pos_left _ (by positivity)) this

theorem sr2lakptP3_g15 (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {E : List ℕ}
    (hl : E.length = 15) (h7 : E.getD 7 0 = LAY) :
    Sr2lnkrexG W S PB D ν (sr2lnkrexmLdiv 15 (sr2lakptP3H 18) (pow2 (sr2lakptP3H 3))) E
      (2 ^ lay.RL * 17 ^ lay.SP) (sr2lakptP3TT Xc B) := by
  have hB1 := sr2lakptP3_pos C
  have hXcB := C.hXc
  have hl7 : 7 < E.length := by omega
  have g7 : ∀ x, (E ++ [x]).getD 7 0 = LAY := fun x => by
    rw [List.getD_append _ _ _ _ hl7]; exact h7
  have hAP : lay.AP ≤ Xc := by
    have := sr2lakptP3_bAP C; have : lay.AP < 2 ^ lay.AP := Nat.lt_two_pow_self; omega
  have Ga := sr2lakptP3_rH (D := D) C (E := E) (e := 18) (y := lay.labS) (by omega) h7 (by norm_num)
    rfl (by have := C.hlab; omega)
  have Gb := Sr2lnkrexG.pow2 (sr2lakptP3_rH (D := D) C (E := E ++ [lay.labS]) (e := 3) (y := lay.AP)
    (by simp; omega) (g7 _) (by norm_num) rfl (by omega)) (sr2lakptP3_wn C (by
      have := sr2lakptP3_bAP C; omega))
  have G := Sr2lnkrexG.ldiv (ℓ := 15) hl Ga Gb Nat.one_le_two_pow
    (sr2lakptP3_wn C (by have := C.hlab; have := sr2lakptP3_bAP C; omega))
  rw [sr2lakptP1_Q] at G
  refine G.mono ?_
  have := sr2lakptP3_ldT C (sr2lakptP3_xB C C.hlab) (sr2lakptP3_xB C (sr2lakptP3_bAP C))
  unfold sr2lakptP3TT
  omega

theorem sr2lakptP3_g16 (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {E : List ℕ} {ls : ℕ}
    (hl : E.length = 16) (h13 : E.getD 13 0 = ls) (h15 : E.getD 15 0 = 2 ^ lay.RL * 17 ^ lay.SP)
    (hls : ls ≤ B) :
    Sr2lnkrexG W S PB D ν (sr2lnkrexmLdiv 16 (v 13) (v 15)) E
      (ls / (2 ^ lay.RL * 17 ^ lay.SP)) (sr2lakptP3TT Xc B) := by
  have hB1 := sr2lakptP3_pos C
  have hXcB := C.hXc
  have hQ := sr2lakptP3_bQ C
  have Ga := sr2lakptP3_v (D := D) C (E := E) (k := 13) (x := ls) (by omega) h13 (by omega)
  have Gb := sr2lakptP3_v (D := D) C (E := E ++ [ls]) (k := 15) (x := 2 ^ lay.RL * 17 ^ lay.SP)
    (by simp; omega) (by rw [List.getD_append _ _ _ _ (by omega)]; exact h15) (by omega)
  have G := Sr2lnkrexG.ldiv (ℓ := 16) hl Ga Gb (Nat.one_le_iff_ne_zero.2 (by positivity)) (sr2lakptP3_wn C (by omega))
  refine G.mono ?_
  have := sr2lakptP3_ldT C hls (sr2lakptP3_xB C hQ)
  unfold sr2lakptP3TT
  omega

theorem sr2lakptP3_g17 (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {E : List ℕ}
    (hl : E.length = 17) (h7 : E.getD 7 0 = LAY) :
    Sr2lnkrexG W S PB D ν (pow2 (sr2lakptP3H 5)) E (2 ^ lay.RL) (sr2lakptP3TT Xc B) := by
  have hXcB := C.hXc
  have hRL : lay.RL ≤ Xc := by
    have := sr2lakptP3_bRL C; have : lay.RL < 2 ^ lay.RL := Nat.lt_two_pow_self; omega
  have G := Sr2lnkrexG.pow2 (sr2lakptP3_rH (D := D) C (E := E) (e := 5) (y := lay.RL) (by omega) h7
    (by norm_num) rfl (by omega)) (sr2lakptP3_wn C (by have := sr2lakptP3_bRL C; omega))
  refine G.mono ?_
  unfold sr2lakptP3TT
  omega

theorem sr2lakptP3_g18 (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {E : List ℕ}
    (hl : E.length = 18) (h15 : E.getD 15 0 = 2 ^ lay.RL * 17 ^ lay.SP) (h17 : E.getD 17 0 = 2 ^ lay.RL) :
    Sr2lnkrexG W S PB D ν (sr2lnkrexmLdiv 18 (v 15) (v 17)) E (17 ^ lay.SP) (sr2lakptP3TT Xc B) := by
  have hB1 := sr2lakptP3_pos C
  have hXcB := C.hXc
  have hQ := sr2lakptP3_bQ C
  have hR := sr2lakptP3_bRL C
  have Ga := sr2lakptP3_v (D := D) C (E := E) (k := 15) (x := 2 ^ lay.RL * 17 ^ lay.SP) (by omega) h15
    (by omega)
  have Gb := sr2lakptP3_v (D := D) C (E := E ++ [2 ^ lay.RL * 17 ^ lay.SP]) (k := 17) (x := 2 ^ lay.RL)
    (by simp; omega) (by rw [List.getD_append _ _ _ _ (by omega)]; exact h17) (by omega)
  have G := Sr2lnkrexG.ldiv (ℓ := 18) hl Ga Gb (Nat.one_le_iff_ne_zero.2 (by positivity)) (sr2lakptP3_wn C (by omega))
  rw [Nat.mul_div_cancel_left _ (by positivity)] at G
  refine G.mono ?_
  have := sr2lakptP3_ldT C (sr2lakptP3_xB C hQ) (sr2lakptP3_xB C hR)
  unfold sr2lakptP3TT
  omega

theorem sr2lakptP3_g19 (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {E : List ℕ} {ls : ℕ}
    (hl : E.length = 19) (h13 : E.getD 13 0 = ls) (h17 : E.getD 17 0 = 2 ^ lay.RL)
    (h18 : E.getD 18 0 = 17 ^ lay.SP) (hls : ls ≤ B) :
    Sr2lnkrexG W S PB D ν (sr2lnkrexmLmd 19 (sr2lnkrexmLdiv 19 (v 13) (v 17)) (v 18)) E
      (ls / 2 ^ lay.RL % 17 ^ lay.SP) (sr2lakptP3TT Xc B) := by
  have hB1 := sr2lakptP3_pos C
  have hXcB := C.hXc
  have hR := sr2lakptP3_bRL C
  have hS := sr2lakptP3_bSP C
  have Ga := sr2lakptP3_v (D := D) C (E := E) (k := 13) (x := ls) (by omega) h13 (by omega)
  have Gb := sr2lakptP3_v (D := D) C (E := E ++ [ls]) (k := 17) (x := 2 ^ lay.RL)
    (by simp; omega) (by rw [List.getD_append _ _ _ _ (by omega)]; exact h17) (by omega)
  have Gd := Sr2lnkrexG.ldiv (ℓ := 19) hl Ga Gb (Nat.one_le_iff_ne_zero.2 (by positivity)) (sr2lakptP3_wn C (by omega))
  have hdB : ls / 2 ^ lay.RL ≤ B := le_trans (Nat.div_le_self _ _) hls
  have Gc := sr2lakptP3_v (D := D) C (E := E ++ [ls / 2 ^ lay.RL]) (k := 18) (x := 17 ^ lay.SP)
    (by simp; omega) (by rw [List.getD_append _ _ _ _ (by omega)]; exact h18) (by omega)
  have G := Sr2lnkrexG.lmd (ℓ := 19) hl Gd Gc (Nat.one_le_iff_ne_zero.2 (by positivity)) (sr2lakptP3_wn C (by omega))
  refine G.mono ?_
  have := sr2lakptP3_ldT C hls (sr2lakptP3_xB C hR)
  have := sr2lakptP3_ldT C hdB (sr2lakptP3_xB C hS)
  unfold sr2lakptP3TT
  omega

theorem sr2lakptP3_g20 (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {E : List ℕ} {ls : ℕ}
    (hl : E.length = 20) (h13 : E.getD 13 0 = ls) (h17 : E.getD 17 0 = 2 ^ lay.RL) (hls : ls ≤ B) :
    Sr2lnkrexG W S PB D ν (sr2lnkrexmLmd 20 (v 13) (v 17)) E (ls % 2 ^ lay.RL) (sr2lakptP3TT Xc B) := by
  have hB1 := sr2lakptP3_pos C
  have hXcB := C.hXc
  have hR := sr2lakptP3_bRL C
  have Ga := sr2lakptP3_v (D := D) C (E := E) (k := 13) (x := ls) (by omega) h13 (by omega)
  have Gb := sr2lakptP3_v (D := D) C (E := E ++ [ls]) (k := 17) (x := 2 ^ lay.RL)
    (by simp; omega) (by rw [List.getD_append _ _ _ _ (by omega)]; exact h17) (by omega)
  have G := Sr2lnkrexG.lmd (ℓ := 20) hl Ga Gb (Nat.one_le_iff_ne_zero.2 (by positivity)) (sr2lakptP3_wn C (by omega))
  refine G.mono ?_
  have := sr2lakptP3_ldT C hls (sr2lakptP3_xB C hR)
  unfold sr2lakptP3TT
  omega

theorem sr2lakptP3_g21 (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {E : List ℕ} {lt : ℕ}
    (hl : E.length = 21) (h14 : E.getD 14 0 = lt) (h7 : E.getD 7 0 = LAY) (hlt : lt ≤ B) :
    Sr2lnkrexG W S PB D ν (sr2lakptUwDv 21 (v 14) (sr2lakptP3H 7)) E (lt / 2 ^ lay.RT)
      (sr2lakptP3TT Xc B) := by
  have hB1 := sr2lakptP3_pos C
  have hXcB := C.hXc
  have hl7 : 7 < E.length := by omega
  have hRT : lay.RT ≤ B := by
    have := sr2lakptP3_bRT C; have : lay.RT < 2 ^ lay.RT := Nat.lt_two_pow_self; omega
  have G := Sr2lnkrexG.uwDv (ℓ := 21) (B := B) hl
    (sr2lakptP3_v (D := D) C (E := E) (k := 14) (x := lt) (by omega) h14 (by omega))
    (sr2lakptP3_rH (D := D) C (E := E ++ [lt]) (e := 7) (y := lay.RT) (by simp; omega)
      (by rw [List.getD_append _ _ _ _ hl7]; exact h7) (by norm_num) rfl (by omega)) hlt hB1
    (sr2lakptP3_wn C (by omega))
  refine G.mono ?_
  have := sr2lakptP3_dvT C
  unfold sr2lakptP3TT
  omega

theorem sr2lakptP3_g22 (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {E : List ℕ} {lt : ℕ}
    (hl : E.length = 22) (h14 : E.getD 14 0 = lt) (h7 : E.getD 7 0 = LAY) (hlt : lt ≤ B) :
    Sr2lnkrexG W S PB D ν (sr2lnkrexmLmd 22 (v 14) (pow2 (sr2lakptP3H 7))) E (lt % 2 ^ lay.RT)
      (sr2lakptP3TT Xc B) := by
  have hB1 := sr2lakptP3_pos C
  have hXcB := C.hXc
  have hl7 : 7 < E.length := by omega
  have hR := sr2lakptP3_bRT C
  have hRT : lay.RT ≤ Xc := by have : lay.RT < 2 ^ lay.RT := Nat.lt_two_pow_self; omega
  have Gb := Sr2lnkrexG.pow2 (sr2lakptP3_rH (D := D) C (E := E ++ [lt]) (e := 7) (y := lay.RT)
    (by simp; omega) (by rw [List.getD_append _ _ _ _ hl7]; exact h7) (by norm_num) rfl (by omega))
    (sr2lakptP3_wn C (by omega))
  have G := Sr2lnkrexG.lmd (ℓ := 22) hl (sr2lakptP3_v (D := D) C (E := E) (k := 14) (x := lt)
    (by omega) h14 (by omega)) Gb (Nat.one_le_iff_ne_zero.2 (by positivity)) (sr2lakptP3_wn C (by omega))
  refine G.mono ?_
  have := sr2lakptP3_ldT C hlt (sr2lakptP3_xB C hR)
  unfold sr2lakptP3TT
  omega

theorem sr2lakptP3_dIn (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) : lay.dIn ≤ Xc := by
  have := C.hK; unfold sr2lakptP3K at this; omega

theorem sr2lakptP3_dL (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) : sr2lakptP3dL lay ≤ Xc := by
  have := C.hK; unfold sr2lakptP3K at this; omega

theorem sr2lakptP3_g23 (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {E : List ℕ} {FR β : ℕ}
    (hl : E.length = 23) (h7 : E.getD 7 0 = LAY) (h8 : E.getD 8 0 = FR)
    (h10 : E.getD 10 0 = LAY + (28 + 18 * β)) (hβ : β < lay.nB) (hFP : FR + sr2lagND lay ≤ PB) :
    Sr2lnkrexG W S PB D ν (add (add (add (v 8) (sr2lakptP3H 12)) (mul (sr2lakptP3R 3) (sr2lakptP3H 11)))
      (add (sr2lakptP3H 1) (sr2lakptP3H 2))) E
      (FR + sr2lagOffP lay + lay.off (·.rho) β * lay.dIn + (lay.dX + lay.dZ)) (sr2lakptP3TT Xc B) := by
  have hB1 := sr2lakptP3_pos C
  have hXcB := C.hXc
  have hND := C.hND
  have hdIn := sr2lakptP3_dIn C
  have hRHO : lay.RHO ≤ B := by have := C.hK; unfold sr2lakptP3K at this; omega
  have hPS := C.hPS
  have hoR := sr2lakpt_offRho_le (lay := lay) hβ
  have hρ : lay.off (·.rho) β * lay.dIn ≤ lay.RHO * lay.dIn := Nat.mul_le_mul_right _ hoR
  have hT : sr2lagOffT lay = sr2lagOffP lay + lay.RHO * lay.dIn := rfl
  have hTN : sr2lagOffT lay ≤ sr2lagND lay := by unfold sr2lagND sr2lagOffOF sr2lagOffFF; omega
  have hxz : lay.dX + lay.dZ ≤ lay.dIn := by unfold Sr2lakLay.dIn; omega
  have hX : lay.dX ≤ lay.dIn := by omega
  have hZ : lay.dZ ≤ lay.dIn := by omega
  have hP : sr2lagOffP lay ≤ sr2lagND lay := by omega
  have hl7 : 7 < E.length := by omega
  have G1 := sr2lakptP3_v (D := D) C (E := E) (k := 8) (x := FR) (by omega) h8 (by omega)
  have G2 := sr2lakptP3_rH (D := D) C (E := E) (e := 12) (y := sr2lagOffP lay) (by omega) h7
    (by norm_num) rfl (by omega)
  have G3 := sr2lakptP3_rR (D := D) C (E := E) (β := β) (e := 3) (y := lay.off (·.rho) β) hβ
    (by omega) h10 (by norm_num) rfl (by omega)
  have G4 := sr2lakptP3_rH (D := D) C (E := E) (e := 11) (y := lay.dIn) (by omega) h7
    (by norm_num) rfl (by omega)
  have G5 := sr2lakptP3_rH (D := D) C (E := E) (e := 1) (y := lay.dX) (by omega) h7
    (by norm_num) rfl (by omega)
  have G6 := sr2lakptP3_rH (D := D) C (E := E) (e := 2) (y := lay.dZ) (by omega) h7
    (by norm_num) rfl (by omega)
  have G := Sr2lnkrexG.add (Sr2lnkrexG.add (Sr2lnkrexG.add G1 G2 (sr2lakptP3_wn C (by omega)))
    (Sr2lnkrexG.mul G3 G4 (sr2lakptP3_wn C (by omega))) (sr2lakptP3_wn C (by omega)))
    (Sr2lnkrexG.add G5 G6 (sr2lakptP3_wn C (by omega))) (sr2lakptP3_wn C (by omega))
  refine G.mono ?_
  unfold sr2lakptP3TT
  omega

theorem sr2lakptP3_g24 (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {E : List ℕ}
    (hl : E.length = 24) (h7 : E.getD 7 0 = LAY) :
    Sr2lnkrexG W S PB D ν (add (add (add (add (sr2lakptP3H 3) (sr2lakptP3H 4)) (sr2lakptP3H 5))
      (sr2lakptP3H 6)) (sr2lakptP3H 7)) E (sr2lakptP3dL lay) (sr2lakptP3TT Xc B) := by
  have hB1 := sr2lakptP3_pos C
  have hXcB := C.hXc
  have hdL := sr2lakptP3_dL C
  have hd : sr2lakptP3dL lay = lay.AP + lay.SP + lay.RL + lay.TP + lay.RT := by
    unfold sr2lakptP3dL; omega
  have hr : ∀ e y, e < 28 → (sr2lakqHdr lay).getD e 0 = y → y ≤ sr2lakptP3dL lay →
      Sr2lnkrexG W S PB D ν (sr2lakptP3H e) E y 60 := fun e y he hy hyB =>
    sr2lakptP3_rH (D := D) C (E := E) (e := e) (y := y) (by omega) h7 he hy (by omega)
  have G := Sr2lnkrexG.add (Sr2lnkrexG.add (Sr2lnkrexG.add (Sr2lnkrexG.add
    (hr 3 lay.AP (by norm_num) rfl (by omega)) (hr 4 lay.SP (by norm_num) rfl (by omega))
    (sr2lakptP3_wn C (by omega))) (hr 5 lay.RL (by norm_num) rfl (by omega))
    (sr2lakptP3_wn C (by omega))) (hr 6 lay.TP (by norm_num) rfl (by omega))
    (sr2lakptP3_wn C (by omega))) (hr 7 lay.RT (by norm_num) rfl (by omega))
    (sr2lakptP3_wn C (by omega))
  rw [← hd] at G
  refine G.mono ?_
  unfold sr2lakptP3TT
  omega

theorem sr2lakptP3_tabB (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) (f : Sr2lakTy → ℕ)
    (hf : ∀ j' < lay.nTy, f (lay.tys j') ≤ B) :
    (∀ y ∈ sr2lakptTab lay f, (y : ℤ) ≤ W) ∧ ((sr2lakptTab lay f).length : ℤ) ≤ W := by
  have hnT : lay.nTy ≤ B := by
    have := C.hK; have := C.hXc; unfold sr2lakptP3K sr2lakptFoK sr2lakptNoK at *; omega
  refine ⟨fun y hy => ?_, ?_⟩
  · unfold sr2lakptTab at hy
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hy
    exact sr2lakptP3_wn C (by have := hf j' (List.mem_range.1 hj'); omega)
  · rw [sr2lakpt_tab_len]; exact sr2lakptP3_wn C (by omega)

theorem sr2lakptP3_nTy (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) : lay.nTy ≤ Xc := by
  have := C.hK; unfold sr2lakptP3K sr2lakptFoK sr2lakptNoK at this; omega

theorem sr2lakptP3_gtab (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) (f : Sr2lakTy → ℕ)
    (hf : ∀ j' < lay.nTy, f (lay.tys j') ≤ B) {E : List ℕ} {j : ℕ}
    (hk : 11 < E.length) (hg : E.getD 11 0 = j) (hj : j < lay.nTy) :
    Sr2lnkrexG W S PB D ν (tab (sr2lakptTab lay f) (v 11)) E (f (lay.tys j)) (15 + 15 * (lay.nTy + 1)) := by
  have hnT := sr2lakptP3_nTy C
  have hXcB := C.hXc
  have Gj : Sr2lnkrexG W S PB D ν (v 11) E j 15 :=
    sr2lakptP3_v (D := D) C (E := E) (k := 11) (x := j) hk hg (by omega)
  have G := Sr2lnkrexG.tab (l := sr2lakptTab lay f) Gj
    (sr2lakptP3_tabB C f hf).1 (sr2lakptP3_tabB C f hf).2
  rw [sr2lakpt_tab_get lay f hj, sr2lakpt_tab_len] at G
  exact G.mono (by omega)

theorem sr2lakptP3_foK (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) : sr2lakptFoK lay ≤ Xc := by
  have := C.hK; unfold sr2lakptP3K at this; omega

theorem sr2lakptP3_ltW (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) :
    (∀ y ∈ sr2lakptLtT lay, (y : ℤ) ≤ W) ∧ ((sr2lakptLtT lay).length : ℤ) ≤ W := by
  have hF := sr2lakptP3_foK C
  have hXcB := C.hXc
  have hKT : lay.nTy * (sr2lakptLQ lay * sr2lakptLC lay) ≤ sr2lakptFoK lay := by
    unfold sr2lakptFoK sr2lakptNoK; omega
  refine ⟨fun y hy => ?_, ?_⟩
  · unfold sr2lakptLtT at hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact sr2lakptP3_wn C (le_trans (ZMod.val_lt _).le (by omega))
  · rw [sr2lakpt_ltT_len]; exact sr2lakptP3_wn C (by omega)

theorem sr2lakptP3_gLt (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {E : List ℕ}
    {o i : Sr2lnkrexE} {ov iv β q t1 t2 : ℕ} (hβ : β < lay.nB) (hjT : lay.blkTy β < lay.nTy)
    (hk : 12 < E.length) (h11 : E.getD 11 0 = lay.blkTy β) (h12 : E.getD 12 0 = q)
    (hq : q < (lay.ty β).nO) (hc : ov + iv < (lay.ty β).nIn)
    (Go : Sr2lnkrexG W S PB D ν o E ov t1) (Gi : Sr2lnkrexG W S PB D ν i E iv t2) :
    Sr2lnkrexG W S PB D ν (sr2lakptP3LtE lay o i) E ((lay.ty β).Lt q (ov + iv)).val
      (t1 + t2 + 200 + 15 * (sr2lakptFoK lay + 1)) := by
  have hF := sr2lakptP3_foK C
  have hB1 := sr2lakptP3_pos C
  have hXcB := C.hXc
  have htyj : lay.ty β = lay.tys (lay.blkTy β) := rfl
  have hqQ : q < sr2lakptLQ lay := lt_of_lt_of_le hq
    (by rw [htyj]; exact sr2lakpt_le_sumT lay (·.nO) hjT)
  have hcC : ov + iv < sr2lakptLC lay := lt_of_lt_of_le hc
    (by rw [htyj]; exact sr2lakpt_le_sumT lay (·.nIn) hjT)
  have hKT : lay.nTy * (sr2lakptLQ lay * sr2lakptLC lay) ≤ sr2lakptFoK lay := by
    unfold sr2lakptFoK sr2lakptNoK; omega
  have hQC : sr2lakptLQ lay * sr2lakptLC lay ≤ sr2lakptFoK lay := by
    unfold sr2lakptFoK sr2lakptNoK; omega
  have hCK : sr2lakptLC lay ≤ sr2lakptFoK lay := by
    unfold sr2lakptFoK sr2lakptNoK; omega
  have hLQ : sr2lakptLQ lay ≤ sr2lakptLQ lay * sr2lakptLC lay :=
    Nat.le_mul_of_pos_right _ (by omega)
  set j := lay.blkTy β with hj
  have m1 : j * (sr2lakptLQ lay * sr2lakptLC lay) + sr2lakptLQ lay * sr2lakptLC lay ≤
      sr2lakptFoK lay := by
    have : (j + 1) * (sr2lakptLQ lay * sr2lakptLC lay) ≤
        lay.nTy * (sr2lakptLQ lay * sr2lakptLC lay) := Nat.mul_le_mul_right _ hjT
    rw [Nat.add_mul, one_mul] at this; omega
  have m2 : q * sr2lakptLC lay + sr2lakptLC lay ≤ sr2lakptLQ lay * sr2lakptLC lay := by
    have : (q + 1) * sr2lakptLC lay ≤ sr2lakptLQ lay * sr2lakptLC lay :=
      Nat.mul_le_mul_right _ hqQ
    rw [Nat.add_mul, one_mul] at this; exact this
  have Gm1 := Sr2lnkrexG.mul (sr2lakptP3_v (D := D) C (E := E) (k := 11) (x := j) (by omega) h11 (by
      have := sr2lakptP3_nTy C; omega))
    (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E)
      (n := sr2lakptLQ lay * sr2lakptLC lay) (sr2lakptP3_wn C (by omega)))
    (sr2lakptP3_wn C (by omega))
  have Gm2 := Sr2lnkrexG.mul (sr2lakptP3_v (D := D) C (E := E) (k := 12) (x := q) hk h12 (by omega))
    (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E)
      (n := sr2lakptLC lay) (sr2lakptP3_wn C (by omega)))
    (sr2lakptP3_wn C (by omega))
  have G1 := Sr2lnkrexG.add (Sr2lnkrexG.add Gm1 Gm2 (sr2lakptP3_wn C (by omega)))
    (Sr2lnkrexG.add Go Gi (sr2lakptP3_wn C (by omega))) (sr2lakptP3_wn C (by omega))
  have Gt := Sr2lnkrexG.tab (l := sr2lakptLtT lay) G1 (sr2lakptP3_ltW C).1 (sr2lakptP3_ltW C).2
  rw [sr2lakpt_ltT_get lay hjT hqQ hcC] at Gt
  refine Gt.mono ?_
  rw [sr2lakpt_ltT_len]
  omega

theorem sr2lakptP3_gd {E : List ℕ} {x k y : ℕ} (hk : k < E.length) (h : E.getD k 0 = y) :
    (E ++ [x]).getD k 0 = y := by
  rw [List.getD_append _ _ _ _ hk]; exact h

theorem sr2lakptP3_gdl {E : List ℕ} {x : ℕ} : (E ++ [x]).getD E.length 0 = x := by simp

/-- The per-leaf time bound. -/
def sr2lakptP3Tb (lay : Sr2lakLay) (Xc B : ℕ) : ℕ := 3 * sr2lakptP3TT Xc B + 15 * sr2lakptFoK lay + 2000

theorem sr2lakptP3_apB (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {β : ℕ} (hjT : lay.blkTy β < lay.nTy) :
    (lay.ty β).ap + (lay.ty β).tp ≤ Xc := by
  have h : (lay.ty β).ap + (lay.ty β).tp ≤ sr2lakptP1TK lay := sr2lakptP1_TK_ge lay hjT
  have := C.hK; unfold sr2lakptP3K at this; omega

theorem sr2lakptP3_offAP (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {β : ℕ} (hβ : β < lay.nB) :
    lay.off (·.ap) β ≤ Xc := by
  have h := sr2lakpt_off_mono lay (·.ap) hβ.le
  have h2 := sr2lakptP3_bAP C
  have h3 : lay.AP < 2 ^ lay.AP := Nat.lt_two_pow_self
  have : lay.off (·.ap) lay.nB = lay.AP := rfl
  omega

theorem sr2lakptP3_offTP (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {β : ℕ} (hβ : β < lay.nB) :
    lay.off (·.tp) β ≤ Xc := by
  have h := sr2lakpt_off_mono lay (·.tp) hβ.le
  have h2 := sr2lakptP3_bTP C
  have h3 : lay.TP < 2 ^ lay.TP := Nat.lt_two_pow_self
  have : lay.off (·.tp) lay.nB = lay.TP := rfl
  omega

theorem sr2lakptP3_gS1 (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {E : List ℕ} {β q apR : ℕ}
    (hβ : β < lay.nB) (hjT : lay.blkTy β < lay.nTy) (hl : E.length = 25)
    (h10 : E.getD 10 0 = LAY + (28 + 18 * β)) (h11 : E.getD 11 0 = lay.blkTy β)
    (h12 : E.getD 12 0 = q) (h16 : E.getD 16 0 = apR) (hq : q < (lay.ty β).nO) (hap : apR ≤ B) :
    Sr2lnkrexG W S PB D ν (sr2lakptP3S1 lay) E
      (∑ i ∈ range (lay.ty β).ap, ((lay.ty β).Lt q i).val * (apR / 2 ^ (lay.off (·.ap) β + i) % 2))
      (10 + (15 + 15 * (lay.nTy + 1)) + 30 + (lay.ty β).ap * (sr2lakptP3Tb lay Xc B + 50)) := by
  have hB1 := sr2lakptP3_pos C
  have hXcB := C.hXc
  have hA := sr2lakptP3_apB C hjT
  have hoA := sr2lakptP3_offAP C hβ
  have hnT := sr2lakptP3_nTy C
  have hap' : (lay.ty β).ap ≤ B := by omega
  have hGn : Sr2lnkrexG W S PB D ν (tab (sr2lakptTab lay (·.ap)) (v 11)) E (lay.ty β).ap
      (15 + 15 * (lay.nTy + 1)) := by
    have := sr2lakptP3_gtab (D := D) C (·.ap) (fun j' hj' => by
      have := sr2lakptP1_TK_ge lay hj'
      have := C.hK; unfold sr2lakptP3K at this; show (lay.tys j').ap ≤ B; omega)
      (E := E) (j := lay.blkTy β) (by omega) h11 hjT
    exact this
  refine Sr2lnkrexG.sum (fun i => ((lay.ty β).Lt q i).val * (apR / 2 ^ (lay.off (·.ap) β + i) % 2))
    hGn (by have := sr2lakptP3_wn C (x := (lay.ty β).ap + 1) (by omega); push_cast at this; exact this)
    (fun i hi => ?_) (sr2lakptP3_wn C ?_)
  · have hi' : i < (lay.ty β).ap := hi
    have hE : (E ++ [i]).length = 26 := by simp [hl]
    have Go := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E ++ [i]) (n := 0)
      (sr2lakptP3_wn C (by omega))
    have Gi := sr2lakptP3_v (D := D) C (E := E ++ [i]) (k := 25) (x := i) (by omega)
      (by rw [show (25 : ℕ) = E.length by omega]; exact sr2lakptP3_gdl) (by omega)
    have GLt := sr2lakptP3_gLt (D := D) C (E := E ++ [i]) (o := c 0) (i := v 25) hβ hjT (by omega)
      (sr2lakptP3_gd (by omega) h11) (sr2lakptP3_gd (by omega) h12) hq (by unfold Sr2lakTy.nIn; omega) Go Gi
    rw [zero_add] at GLt
    have GR := sr2lakptP3_rR (D := D) C (E := E ++ [i]) (β := β) (e := 5) (y := lay.off (·.ap) β) hβ
      (by omega) (sr2lakptP3_gd (by omega) h10) (by norm_num) rfl (by omega)
    have GB := Sr2lnkrexG.uwBit (ℓ := 26) (B := B) hE
      (sr2lakptP3_v (D := D) C (E := E ++ [i]) (k := 16) (x := apR) (by omega)
        (sr2lakptP3_gd (by omega) h16) (by omega))
      (Sr2lnkrexG.add (sr2lakptP3_rR (D := D) C (E := (E ++ [i]) ++ [apR]) (β := β) (e := 5)
        (y := lay.off (·.ap) β) hβ (by simp; omega)
        (sr2lakptP3_gd (by simp; omega) (sr2lakptP3_gd (by omega) h10)) (by norm_num) rfl (by omega))
        (sr2lakptP3_v (D := D) C (E := (E ++ [i]) ++ [apR]) (k := 25) (x := i) (by simp; omega)
          (sr2lakptP3_gd (by omega) (by rw [show (25 : ℕ) = E.length by omega]; exact sr2lakptP3_gdl))
          (by omega)) (sr2lakptP3_wn C (by omega)))
      hap hB1 (sr2lakptP3_wn C (by omega))
    have G := Sr2lnkrexG.mul GLt GB (sr2lakptP3_wn C (by
      have := ZMod.val_lt ((lay.ty β).Lt q i)
      have : apR / 2 ^ (lay.off (·.ap) β + i) % 2 ≤ 1 := by omega
      have := Nat.mul_le_mul (le_of_lt (ZMod.val_lt ((lay.ty β).Lt q i))) this
      omega))
    refine G.mono ?_
    have := sr2lakptP3_foK C
    unfold sr2lakptP3Tb sr2lakptP3TT
    unfold sr2lakptUwBT sr2lakptUwDT at *
    omega
  · have : ∑ i ∈ range (lay.ty β).ap, ((lay.ty β).Lt q i).val * (apR / 2 ^ (lay.off (·.ap) β + i) % 2) ≤
        ∑ i ∈ range (lay.ty β).ap, 16 := by
      refine sum_le_sum fun i _ => ?_
      have h1 := ZMod.val_lt ((lay.ty β).Lt q i)
      have h2 : apR / 2 ^ (lay.off (·.ap) β + i) % 2 ≤ 1 := by omega
      calc _ ≤ 16 * 1 := Nat.mul_le_mul (by omega) h2
        _ = 16 := by norm_num
    simp only [sum_const, card_range, smul_eq_mul] at this
    omega

theorem sr2lakptP3_gS2 (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {E : List ℕ} {β q tpR : ℕ}
    (hβ : β < lay.nB) (hjT : lay.blkTy β < lay.nTy) (hl : E.length = 25)
    (h10 : E.getD 10 0 = LAY + (28 + 18 * β)) (h11 : E.getD 11 0 = lay.blkTy β)
    (h12 : E.getD 12 0 = q) (h21 : E.getD 21 0 = tpR) (hq : q < (lay.ty β).nO) (htp : tpR ≤ B) :
    Sr2lnkrexG W S PB D ν (sr2lakptP3S2 lay) E
      (∑ i ∈ range (lay.ty β).tp, ((lay.ty β).Lt q ((lay.ty β).ap + i)).val *
        (tpR / 2 ^ (lay.off (·.tp) β + i) % 2))
      (10 + (15 + 15 * (lay.nTy + 1)) + 30 + (lay.ty β).tp * (sr2lakptP3Tb lay Xc B + 50)) := by
  have hB1 := sr2lakptP3_pos C
  have hXcB := C.hXc
  have hA := sr2lakptP3_apB C hjT
  have hoT := sr2lakptP3_offTP C hβ
  have hnT := sr2lakptP3_nTy C
  have hF := sr2lakptP3_foK C
  have htp' : (lay.ty β).tp ≤ B := by omega
  have hap' : (lay.ty β).ap ≤ B := by omega
  have hGn : Sr2lnkrexG W S PB D ν (tab (sr2lakptTab lay (·.tp)) (v 11)) E (lay.ty β).tp
      (15 + 15 * (lay.nTy + 1)) := by
    have := sr2lakptP3_gtab (D := D) C (·.tp) (fun j' hj' => by
      have h := sr2lakptP1_TK_ge lay hj'
      have := C.hK; unfold sr2lakptP3K at this; show (lay.tys j').tp ≤ B; omega)
      (E := E) (j := lay.blkTy β) (by omega) h11 hjT
    exact this
  refine Sr2lnkrexG.sum (fun i => ((lay.ty β).Lt q ((lay.ty β).ap + i)).val *
      (tpR / 2 ^ (lay.off (·.tp) β + i) % 2))
    hGn (by have := sr2lakptP3_wn C (x := (lay.ty β).tp + 1) (by omega); push_cast at this; exact this)
    (fun i hi => ?_) (sr2lakptP3_wn C ?_)
  · have hi' : i < (lay.ty β).tp := hi
    have hE : (E ++ [i]).length = 26 := by simp [hl]
    have Go : Sr2lnkrexG W S PB D ν (tab (sr2lakptTab lay (·.ap)) (v 11)) (E ++ [i]) (lay.ty β).ap
        (15 + 15 * (lay.nTy + 1)) := by
      have := sr2lakptP3_gtab (D := D) C (·.ap) (fun j' hj' => by
        have h := sr2lakptP1_TK_ge lay hj'
        have := C.hK; unfold sr2lakptP3K at this; show (lay.tys j').ap ≤ B; omega)
        (E := E ++ [i]) (j := lay.blkTy β) (by omega) (sr2lakptP3_gd (by omega) h11) hjT
      exact this
    have Gi := sr2lakptP3_v (D := D) C (E := E ++ [i]) (k := 25) (x := i) (by omega)
      (by rw [show (25 : ℕ) = E.length by omega]; exact sr2lakptP3_gdl) (by omega)
    have GLt := sr2lakptP3_gLt (D := D) C (E := E ++ [i]) (o := tab (sr2lakptTab lay (·.ap)) (v 11))
      (i := v 25) hβ hjT (by omega)
      (sr2lakptP3_gd (by omega) h11) (sr2lakptP3_gd (by omega) h12) hq
      (by unfold Sr2lakTy.nIn; omega) Go Gi
    have GB := Sr2lnkrexG.uwBit (ℓ := 26) (B := B) hE
      (sr2lakptP3_v (D := D) C (E := E ++ [i]) (k := 21) (x := tpR) (by omega)
        (sr2lakptP3_gd (by omega) h21) (by omega))
      (Sr2lnkrexG.add (sr2lakptP3_rR (D := D) C (E := (E ++ [i]) ++ [tpR]) (β := β) (e := 8)
        (y := lay.off (·.tp) β) hβ (by simp; omega)
        (sr2lakptP3_gd (by simp; omega) (sr2lakptP3_gd (by omega) h10)) (by norm_num) rfl (by omega))
        (sr2lakptP3_v (D := D) C (E := (E ++ [i]) ++ [tpR]) (k := 25) (x := i) (by simp; omega)
          (sr2lakptP3_gd (by omega) (by rw [show (25 : ℕ) = E.length by omega]; exact sr2lakptP3_gdl))
          (by omega)) (sr2lakptP3_wn C (by omega)))
      htp hB1 (sr2lakptP3_wn C (by omega))
    have G := Sr2lnkrexG.mul GLt GB (sr2lakptP3_wn C (by
      have h2 : tpR / 2 ^ (lay.off (·.tp) β + i) % 2 ≤ 1 := by omega
      have := Nat.mul_le_mul (le_of_lt (ZMod.val_lt ((lay.ty β).Lt q ((lay.ty β).ap + i)))) h2
      omega))
    refine G.mono ?_
    unfold sr2lakptP3Tb sr2lakptP3TT
    unfold sr2lakptUwBT sr2lakptUwDT at *
    omega
  · have : ∑ i ∈ range (lay.ty β).tp, ((lay.ty β).Lt q ((lay.ty β).ap + i)).val *
        (tpR / 2 ^ (lay.off (·.tp) β + i) % 2) ≤ ∑ i ∈ range (lay.ty β).tp, 16 := by
      refine sum_le_sum fun i _ => ?_
      have h1 := ZMod.val_lt ((lay.ty β).Lt q ((lay.ty β).ap + i))
      have h2 : tpR / 2 ^ (lay.off (·.tp) β + i) % 2 ≤ 1 := by omega
      calc _ ≤ 16 * 1 := Nat.mul_le_mul (by omega) h2
        _ = 16 := by norm_num
    simp only [sum_const, card_range, smul_eq_mul] at this
    omega

theorem sr2lakptP3_pow {E : List ℕ} {n : Sr2lnkrexE} {k tn : ℕ}
    (hn : Sr2lnkrexG W S PB D ν n E k tn) (hW : ((17 ^ k + k + 17 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptP3Pow n) E (17 ^ k) (10 + tn + 30 + k * 60) := by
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

theorem sr2lakptP3_gSd (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {E : List ℕ} {ℓ kv spR : ℕ} {t : ℕ}
    {ke : Sr2lnkrexE} (hl : E.length = ℓ) (hℓ : 19 < ℓ) (h19 : E.getD 19 0 = spR) (hsp : spR ≤ Xc)
    (hk : kv ≤ lay.SP) (Gk : Sr2lnkrexG W S PB D ν ke (E ++ [spR]) kv t) :
    Sr2lnkrexG W S PB D ν (sr2lakptP3Sd ℓ ke) E (spR / 17 ^ kv % 17)
      (t + 700 + 90 * Xc + sr2lakptUwBT B) := by
  have hB1 := sr2lakptP3_pos C
  have hXcB := C.hXc
  have hS := sr2lakptP3_bSP C
  have hSP : lay.SP ≤ Xc := by have : lay.SP < 17 ^ lay.SP := Nat.lt_pow_self (by norm_num); omega
  have p1 : 1 ≤ 17 ^ kv := Nat.one_le_pow _ _ (by norm_num)
  have p2 : 17 ^ kv ≤ Xc := le_trans (Nat.pow_le_pow_right (by norm_num) hk) hS
  have Gt := sr2lakptP3_pow Gk (sr2lakptP3_wn C (by omega))
  have Ga := sr2lakptP3_v (D := D) C (E := E) (k := 19) (x := spR) (by omega) h19 (by omega)
  have Gd := Sr2lnkrexG.ldiv (ℓ := ℓ) hl Ga Gt p1 (sr2lakptP3_wn C (by omega))
  have Gc := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := (E ++ [spR / 17 ^ kv]))
    (n := 17) (sr2lakptP3_wn C (by omega))
  have G := Sr2lnkrexG.md (ℓ := ℓ) hl Gd Gc (by norm_num)
    (sr2lakptP3_wn C (by have : spR / 17 ^ kv ≤ Xc := le_trans (Nat.div_le_self _ _) hsp; omega))
  refine G.mono ?_
  have := sr2lakptP3_ldT C (le_trans hsp hXcB) (le_trans p2 hXcB)
  have : srDivNatSteps (spR / 17 ^ kv) 17 ≤ 30 * Xc + 35 := by
    unfold srDivNatSteps
    have : spR / 17 ^ kv / 17 ≤ Xc := le_trans (Nat.div_le_self _ _) (le_trans (Nat.div_le_self _ _) hsp)
    omega
  have := sr2lakptP3_dvT C
  omega

theorem sr2lakptP3_spB (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) (ls : ℕ) :
    sr2lakptP3spR (lay := lay) ls ≤ Xc := by
  have hS := sr2lakptP3_bSP C
  have : ls / 2 ^ lay.RL % 17 ^ lay.SP < 17 ^ lay.SP := Nat.mod_lt _ (by positivity)
  unfold sr2lakptP3spR; omega

theorem sr2lakptP3_offNJ (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {β c : ℕ} (hβ : β < lay.nB)
    (hc : c < (lay.ty β).nJ) :
    lay.off (·.nJ) β + c < lay.JT ∧ lay.JT ≤ 2 * Xc := by
  have e1 := sr2lakpt_off_succ lay (·.nJ) β
  have e2 := sr2lakpt_off_mono lay (·.nJ) (show β + 1 ≤ lay.nB by omega)
  have hJ := C.hJ
  have hS := sr2lakptP3_bSP C
  have hSP : lay.SP ≤ Xc := by have : lay.SP < 17 ^ lay.SP := Nat.lt_pow_self (by norm_num); omega
  have hd : lay.dX ≤ lay.dIn := by unfold Sr2lakLay.dIn; omega
  have hdI := sr2lakptP3_dIn C
  refine ⟨?_, by omega⟩
  unfold Sr2lakLay.JT Sr2lakLay.tot; omega

theorem sr2lakptP3_gS3 (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {E : List ℕ} {β q ls : ℕ}
    (hβ : β < lay.nB) (hjT : lay.blkTy β < lay.nTy) (hl : E.length = 25)
    (h7 : E.getD 7 0 = LAY)
    (h10 : E.getD 10 0 = LAY + (28 + 18 * β)) (h11 : E.getD 11 0 = lay.blkTy β)
    (h12 : E.getD 12 0 = q) (h19 : E.getD 19 0 = sr2lakptP3spR (lay := lay) ls)
    (hq : q < (lay.ty β).nO) :
    Sr2lnkrexG W S PB D ν (sr2lakptP3S3 lay) E
      (∑ c ∈ range (lay.ty β).nJ, ((lay.ty β).Lt q ((lay.ty β).ap + (lay.ty β).tp + c)).val *
        sr2lakptP3Jv (lay := lay) ls β c)
      (10 + (15 + 15 * (lay.nTy + 1)) + 30 + (lay.ty β).nJ * (sr2lakptP3Tb lay Xc B + 50)) := by
  have hB1 := sr2lakptP3_pos C
  have hXcB := C.hXc
  have hA := sr2lakptP3_apB C hjT
  have hnT := sr2lakptP3_nTy C
  have hF := sr2lakptP3_foK C
  have hsp := sr2lakptP3_spB C ls
  have hS := sr2lakptP3_bSP C
  have hSP : lay.SP ≤ Xc := by have : lay.SP < 17 ^ lay.SP := Nat.lt_pow_self (by norm_num); omega
  have hdI := sr2lakptP3_dIn C
  have hdX : lay.dX ≤ lay.dIn := by unfold Sr2lakLay.dIn; omega
  have hnJ : (lay.ty β).nJ ≤ B := by
    have : (lay.ty β).nJ ≤ sr2lakptLJ lay := sr2lakpt_le_sumT lay (·.nJ) hjT
    unfold sr2lakptFoK at hF; omega
  have hGn : Sr2lnkrexG W S PB D ν (tab (sr2lakptTab lay (·.nJ)) (v 11)) E (lay.ty β).nJ
      (15 + 15 * (lay.nTy + 1)) := by
    have := sr2lakptP3_gtab (D := D) C (·.nJ) (fun j' hj' => by
      have : (lay.tys j').nJ ≤ sr2lakptLJ lay := sr2lakpt_le_sumT lay (·.nJ) hj'
      unfold sr2lakptFoK at hF; omega)
      (E := E) (j := lay.blkTy β) (by omega) h11 hjT
    exact this
  refine Sr2lnkrexG.sum (fun c => ((lay.ty β).Lt q ((lay.ty β).ap + (lay.ty β).tp + c)).val *
      sr2lakptP3Jv (lay := lay) ls β c)
    hGn (by have := sr2lakptP3_wn C (x := (lay.ty β).nJ + 1) (by omega); push_cast at this; exact this)
    (fun c hc => ?_) (sr2lakptP3_wn C ?_)
  · have hc' : c < (lay.ty β).nJ := hc
    obtain ⟨hcJ, hJB⟩ := sr2lakptP3_offNJ C hβ hc'
    have hoJ : lay.off (·.nJ) β ≤ lay.JT := sr2lakpt_off_mono lay (·.nJ) hβ.le
    have hE : (E ++ [c]).length = 26 := by simp [hl]
    have hgc : (E ++ [c]).getD 25 0 = c := by
      rw [show (25 : ℕ) = E.length by omega]; exact sr2lakptP3_gdl
    have Go : Sr2lnkrexG W S PB D ν (tab (sr2lakptTab lay sr2lakptApTp) (v 11)) (E ++ [c])
        ((lay.ty β).ap + (lay.ty β).tp) (15 + 15 * (lay.nTy + 1)) := by
      have := sr2lakptP3_gtab (D := D) C sr2lakptApTp (fun j' hj' => by
        have h := sr2lakptP1_TK_ge lay hj'
        have := C.hK; unfold sr2lakptP3K at this; show (lay.tys j').ap + (lay.tys j').tp ≤ B; omega)
        (E := E ++ [c]) (j := lay.blkTy β) (by omega) (sr2lakptP3_gd (by omega) h11) hjT
      exact this
    have Gi := sr2lakptP3_v (D := D) C (E := E ++ [c]) (k := 25) (x := c) (by omega) hgc (by omega)
    have GLt := sr2lakptP3_gLt (D := D) C (E := E ++ [c])
      (o := tab (sr2lakptTab lay sr2lakptApTp) (v 11)) (i := v 25) hβ hjT (by omega)
      (sr2lakptP3_gd (by omega) h11) (sr2lakptP3_gd (by omega) h12) hq
      (by unfold Sr2lakTy.nIn; omega) Go Gi
    have GR : Sr2lnkrexG W S PB D ν (sr2lakptP3R 4) (E ++ [c]) (lay.off (·.nJ) β) 60 :=
      sr2lakptP3_rR (D := D) C (E := E ++ [c]) (β := β) (e := 4) (y := lay.off (·.nJ) β) hβ
        (by omega) (sr2lakptP3_gd (by omega) h10) (by norm_num) rfl (by omega)
    have Gx := Sr2lnkrexG.add GR (sr2lakptP3_v (D := D) C (E := E ++ [c]) (k := 25) (x := c)
      (by omega) hgc (by omega)) (sr2lakptP3_wn C (by omega))
    have Gdx := sr2lakptP3_rH (D := D) C (E := E ++ [c]) (e := 1) (y := lay.dX) (by omega)
      (sr2lakptP3_gd (by omega) h7) (by norm_num) rfl (by omega)
    have GJ := Sr2lnkrexG.lt Gx Gdx
      (fun _ => Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E ++ [c]) (n := 0)
        (sr2lakptP3_wn C (by omega)))
      (fun hm => by
        have Gk : Sr2lnkrexG W S PB D ν (sub (add (sr2lakptP3R 4) (v 25)) (sr2lakptP3H 1))
            ((E ++ [c]) ++ [sr2lakptP3spR (lay := lay) ls])
            (lay.off (·.nJ) β + c - lay.dX) (60 + 15 + 20 + 60 + 27) := by
          have := Sr2lnkrexG.sub (Sr2lnkrexG.add
            (sr2lakptP3_rR (D := D) C (E := (E ++ [c]) ++ [sr2lakptP3spR (lay := lay) ls]) (β := β)
              (e := 4) (y := lay.off (·.nJ) β) hβ (by simp; omega)
              (sr2lakptP3_gd (by simp; omega) (sr2lakptP3_gd (by omega) h10)) (by norm_num) rfl (by omega))
            (sr2lakptP3_v (D := D) C (E := (E ++ [c]) ++ [sr2lakptP3spR (lay := lay) ls]) (k := 25)
              (x := c) (by simp; omega) (sr2lakptP3_gd (by omega) hgc) (by omega))
            (sr2lakptP3_wn C (by omega)))
            (sr2lakptP3_rH (D := D) C (E := (E ++ [c]) ++ [sr2lakptP3spR (lay := lay) ls]) (e := 1)
              (y := lay.dX) (by simp; omega)
              (sr2lakptP3_gd (by simp; omega) (sr2lakptP3_gd (by omega) h7)) (by norm_num) rfl (by omega))
          exact this.mono (by omega)
        have := sr2lakptP3_gSd (D := D) C (E := E ++ [c]) (kv := lay.off (·.nJ) β + c - lay.dX)
          (spR := sr2lakptP3spR (lay := lay) ls) (ℓ := 26) hE (by norm_num)
          (sr2lakptP3_gd (by omega) h19) hsp (by have := C.hJ; omega) Gk
        exact this)
    have hJv : (if lay.off (·.nJ) β + c < lay.dX then 0 else
        sr2lakptP3spR (lay := lay) ls / 17 ^ (lay.off (·.nJ) β + c - lay.dX) % 17) =
        sr2lakptP3Jv (lay := lay) ls β c := rfl
    rw [hJv] at GJ
    have hJ16 : sr2lakptP3Jv (lay := lay) ls β c ≤ 16 := by
      unfold sr2lakptP3Jv; split_ifs <;> omega
    have G := Sr2lnkrexG.mul GLt GJ (sr2lakptP3_wn C (by
      have := Nat.mul_le_mul (le_of_lt (ZMod.val_lt ((lay.ty β).Lt q ((lay.ty β).ap + (lay.ty β).tp + c)))) hJ16
      omega))
    refine G.mono ?_
    unfold sr2lakptP3Tb sr2lakptP3TT
    unfold sr2lakptUwBT sr2lakptUwDT at *
    omega
  · have : ∑ c ∈ range (lay.ty β).nJ, ((lay.ty β).Lt q ((lay.ty β).ap + (lay.ty β).tp + c)).val *
        sr2lakptP3Jv (lay := lay) ls β c ≤ ∑ c ∈ range (lay.ty β).nJ, 256 := by
      refine sum_le_sum fun c _ => ?_
      have h1 := ZMod.val_lt ((lay.ty β).Lt q ((lay.ty β).ap + (lay.ty β).tp + c))
      have h2 : sr2lakptP3Jv (lay := lay) ls β c ≤ 16 := by
        unfold sr2lakptP3Jv; split_ifs <;> omega
      calc _ ≤ 16 * 16 := Nat.mul_le_mul (by omega) h2
        _ = 256 := by norm_num
    simp only [sum_const, card_range, smul_eq_mul] at this
    have hLJ : (lay.ty β).nJ ≤ sr2lakptLJ lay := sr2lakpt_le_sumT lay (·.nJ) hjT
    have : 289 * (sr2lakptLJ lay + 1) ≤ sr2lakptFoK lay := by
      unfold sr2lakptFoK; omega
    omega

section LC

variable (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {F : List ℕ} {c : ℕ}
include C

theorem sr2lakptP3_hH (hF7 : F.getD 7 0 = LAY) (hlen : 7 < F.length) (e y : ℕ) (he : e < 28)
    (hy : (sr2lakqHdr lay).getD e 0 = y) (hyB : y ≤ B) :
    Sr2lnkrexG W S PB D ν (sr2lakptP3H e) F y 60 :=
  sr2lakptP3_rH (D := D) C hlen hF7 he hy (by omega)

theorem sr2lakptP3_gK2 (hF7 : F.getD 7 0 = LAY) (hlen : 26 < F.length) (hg : F.getD 26 0 = c)
    (hc : c ≤ B) (hA : lay.AP ≤ B) :
    Sr2lnkrexG W S PB D ν (sub (v 26) (sr2lakptP3H 3)) F (c - lay.AP) 102 := by
  have := Sr2lnkrexG.sub (sr2lakptP3_v (D := D) C (E := F) (k := 26) (x := c) hlen hg (by omega))
    (sr2lakptP3_hH (D := D) C hF7 (by omega) 3 lay.AP (by norm_num) rfl hA)
  exact this.mono (by omega)

theorem sr2lakptP3_gK3 (hF7 : F.getD 7 0 = LAY) (hlen : 26 < F.length) (hg : F.getD 26 0 = c)
    (hc : c ≤ B) (hA : lay.AP ≤ B) (h4 : lay.SP ≤ B) :
    Sr2lnkrexG W S PB D ν (sub (sub (v 26) (sr2lakptP3H 3)) (sr2lakptP3H 4)) F (c - lay.AP - lay.SP) 189 := by
  have := Sr2lnkrexG.sub (sr2lakptP3_gK2 (D := D) C hF7 hlen hg hc hA)
    (sr2lakptP3_hH (D := D) C hF7 (by omega) 4 lay.SP (by norm_num) rfl h4)
  exact this.mono (by omega)

theorem sr2lakptP3_gK4 (hF7 : F.getD 7 0 = LAY) (hlen : 26 < F.length) (hg : F.getD 26 0 = c)
    (hc : c ≤ B) (hA : lay.AP ≤ B) (h4 : lay.SP ≤ B) (h5 : lay.RL ≤ B) :
    Sr2lnkrexG W S PB D ν (sub (sub (sub (v 26) (sr2lakptP3H 3)) (sr2lakptP3H 4)) (sr2lakptP3H 5)) F
      (c - lay.AP - lay.SP - lay.RL) 276 := by
  have := Sr2lnkrexG.sub (sr2lakptP3_gK3 (D := D) C hF7 hlen hg hc hA h4)
    (sr2lakptP3_hH (D := D) C hF7 (by omega) 5 lay.RL (by norm_num) rfl h5)
  exact this.mono (by omega)

theorem sr2lakptP3_gK5 (hF7 : F.getD 7 0 = LAY) (hlen : 26 < F.length) (hg : F.getD 26 0 = c)
    (hc : c ≤ B) (hA : lay.AP ≤ B) (h4 : lay.SP ≤ B) (h5 : lay.RL ≤ B) (h6 : lay.TP ≤ B) :
    Sr2lnkrexG W S PB D ν (sub (sub (sub (sub (v 26) (sr2lakptP3H 3)) (sr2lakptP3H 4))
      (sr2lakptP3H 5)) (sr2lakptP3H 6)) F (c - lay.AP - lay.SP - lay.RL - lay.TP) 363 := by
  have := Sr2lnkrexG.sub (sr2lakptP3_gK4 (D := D) C hF7 hlen hg hc hA h4 h5)
    (sr2lakptP3_hH (D := D) C hF7 (by omega) 6 lay.TP (by norm_num) rfl h6)
  exact this.mono (by omega)

end LC

end Gen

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
# W16(a) affine kind RAM, point data: the visible shift expression, value part 2 (`ModSr2LayAffineKindRamFrPtsPtV3W`)

Prefix `sr2lakptP3`. The label coordinate `sr2lakptP3LC`, the pure loop and `S4`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

section Gen

variable {lay : Sr2lakLay} {W : ℤ} {S PB B Xc LAY : ℕ} {ν : ℕ → ℤ} {D : ℕ}

theorem sr2lakptP3_hdrB (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) :
    lay.AP ≤ Xc ∧ lay.SP ≤ Xc ∧ lay.RL ≤ Xc ∧ lay.TP ≤ Xc := by
  have h1 := sr2lakptP3_bAP C
  have h2 := sr2lakptP3_bSP C
  have h3 := sr2lakptP3_bRL C
  have h4 := sr2lakptP3_bTP C
  have : lay.AP < 2 ^ lay.AP := Nat.lt_two_pow_self
  have : lay.SP < 17 ^ lay.SP := Nat.lt_pow_self (by norm_num)
  have : lay.RL < 2 ^ lay.RL := Nat.lt_two_pow_self
  have : lay.TP < 2 ^ lay.TP := Nat.lt_two_pow_self
  omega

set_option maxHeartbeats 4000000 in
theorem sr2lakptP3_gLC (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {F : List ℕ} {ls lt c : ℕ}
    (hl : F.length = 27) (h7 : F.getD 7 0 = LAY)
    (h16 : F.getD 16 0 = sr2lakptP3apR (lay := lay) ls) (h19 : F.getD 19 0 = sr2lakptP3spR (lay := lay) ls)
    (h20 : F.getD 20 0 = sr2lakptP3rlR (lay := lay) ls) (h21 : F.getD 21 0 = sr2lakptP3tpR (lay := lay) lt)
    (h22 : F.getD 22 0 = sr2lakptP3rtR (lay := lay) lt) (h26 : F.getD 26 0 = c)
    (hc : c < sr2lakptP3dL lay) (hls : ls ≤ B) (hlt : lt ≤ B) :
    Sr2lnkrexG W S PB D ν (sr2lakptP3LC lay) F (sr2lakptP3lc (lay := lay) ls lt c) (2 * sr2lakptP3TT Xc B) := by
  have hB1 := sr2lakptP3_pos C
  have hXcB := C.hXc
  obtain ⟨hA, hSP, hRL, hTP⟩ := sr2lakptP3_hdrB C
  have hA : lay.AP ≤ B := by omega
  have hSP : lay.SP ≤ B := by omega
  have hRL : lay.RL ≤ B := by omega
  have hTP : lay.TP ≤ B := by omega
  have hdL := sr2lakptP3_dL C
  have hcB : c ≤ B := by omega
  have hRT : lay.RT ≤ B := by
    have := sr2lakptP3_bRT C; have : lay.RT < 2 ^ lay.RT := Nat.lt_two_pow_self; omega
  have hapB : sr2lakptP3apR (lay := lay) ls ≤ B := le_trans (Nat.div_le_self _ _) hls
  have hspB := sr2lakptP3_spB C ls
  have hrlB : sr2lakptP3rlR (lay := lay) ls ≤ B := by
    have := sr2lakptP3_bRL C
    have : ls % 2 ^ lay.RL < 2 ^ lay.RL := Nat.mod_lt _ (by positivity)
    unfold sr2lakptP3rlR; omega
  have htpB : sr2lakptP3tpR (lay := lay) lt ≤ B := le_trans (Nat.div_le_self _ _) hlt
  have hrtB : sr2lakptP3rtR (lay := lay) lt ≤ B := by
    have := sr2lakptP3_bRT C
    have : lt % 2 ^ lay.RT < 2 ^ lay.RT := Nat.mod_lt _ (by positivity)
    unfold sr2lakptP3rtR; omega
  have hdL' : sr2lakptP3dL lay = lay.AP + lay.SP + lay.RL + (lay.TP + lay.RT) := rfl
  have g26 : ∀ x : ℕ, (F ++ [x]).getD 26 0 = c := fun x => sr2lakptP3_gd (by omega) h26
  have g7 : ∀ x : ℕ, (F ++ [x]).getD 7 0 = LAY := fun x => sr2lakptP3_gd (by omega) h7
  have hlen' : ∀ x : ℕ, 26 < (F ++ [x]).length := fun x => by simp; omega
  have Gc : Sr2lnkrexG W S PB D ν (v 26) F c 15 :=
    sr2lakptP3_v (D := D) C (E := F) (k := 26) (x := c) (by omega) h26 (by omega)
  have Hh : ∀ e y, e < 28 → (sr2lakqHdr lay).getD e 0 = y → y ≤ B →
      Sr2lnkrexG W S PB D ν (sr2lakptP3H e) F y 60 := fun e y he hy hyB =>
    sr2lakptP3_hH (D := D) C h7 (by omega) e y he hy hyB
  have BIT : ∀ (xk : ℕ) (X : ℕ) (ke : Sr2lnkrexE) (K tk : ℕ), xk < 27 → F.getD xk 0 = X → X ≤ B →
      Sr2lnkrexG W S PB D ν ke (F ++ [X]) K tk →
      Sr2lnkrexG W S PB D ν (sr2lakptUwBit 27 (v xk) ke) F (X / 2 ^ K % 2) (15 + tk + sr2lakptUwBT B) :=
    fun xk X ke K tk hxk hX hXB Gk => Sr2lnkrexG.uwBit (ℓ := 27) (B := B) hl
      (sr2lakptP3_v (D := D) C (E := F) (k := xk) (x := X) (by omega) hX (by omega)) Gk hXB hB1
      (sr2lakptP3_wn C (by omega))
  -- the innermost levels
  have G5 := BIT 22 _ (sub (sub (sub (sub (v 26) (sr2lakptP3H 3)) (sr2lakptP3H 4)) (sr2lakptP3H 5))
      (sr2lakptP3H 6)) _ _ (by norm_num) h22 hrtB
    (sr2lakptP3_gK5 (D := D) C (F := F ++ [sr2lakptP3rtR (lay := lay) lt]) (c := c)
      (g7 _) (hlen' _) (g26 _) hcB hA hSP hRL hTP)
  have G4 := BIT 21 _ (sub (sub (sub (v 26) (sr2lakptP3H 3)) (sr2lakptP3H 4)) (sr2lakptP3H 5)) _ _
    (by norm_num) h21 htpB
    (sr2lakptP3_gK4 (D := D) C (F := F ++ [sr2lakptP3tpR (lay := lay) lt]) (c := c)
      (g7 _) (hlen' _) (g26 _) hcB hA hSP hRL)
  have G3 := BIT 20 _ (sub (sub (v 26) (sr2lakptP3H 3)) (sr2lakptP3H 4)) _ _ (by norm_num) h20 hrlB
    (sr2lakptP3_gK3 (D := D) C (F := F ++ [sr2lakptP3rlR (lay := lay) ls]) (c := c)
      (g7 _) (hlen' _) (g26 _) hcB hA hSP)
  have G1 := BIT 16 _ (v 26) _ _ (by norm_num) h16 hapB
    (sr2lakptP3_v (D := D) C (E := F ++ [sr2lakptP3apR (lay := lay) ls]) (k := 26) (x := c)
      (hlen' _) (g26 _) (by omega))
  have G2 := fun (h : c < lay.AP + lay.SP) => sr2lakptP3_gSd (D := D) C (E := F) (ℓ := 27) (kv := c - lay.AP)
    (spR := sr2lakptP3spR (lay := lay) ls) hl (by norm_num) h19 hspB (by omega)
    (sr2lakptP3_gK2 (D := D) C (F := F ++ [sr2lakptP3spR (lay := lay) ls]) (c := c)
      (g7 _) (hlen' _) (g26 _) hcB hA)
  have hAB : lay.AP + lay.SP ≤ B := by omega
  have GY2 := Sr2lnkrexG.add (Hh 3 lay.AP (by norm_num) rfl hA) (Hh 4 lay.SP (by norm_num) rfl hSP)
    (sr2lakptP3_wn C (by omega))
  have GY3 := Sr2lnkrexG.add GY2 (Hh 5 lay.RL (by norm_num) rfl hRL) (sr2lakptP3_wn C (by omega))
  have GY4 := Sr2lnkrexG.add GY3 (Hh 6 lay.TP (by norm_num) rfl hTP) (sr2lakptP3_wn C (by omega))
  have R3 := Sr2lnkrexG.lt Gc GY4 (fun _ => G4) (fun _ => G5)
  have R2 := Sr2lnkrexG.lt Gc GY3 (fun _ => G3) (fun _ => R3)
  have R1 := Sr2lnkrexG.lt Gc GY2 G2 (fun _ => R2)
  have R0 := Sr2lnkrexG.lt Gc (Hh 3 lay.AP (by norm_num) rfl hA) (fun _ => G1) (fun _ => R1)
  refine (R0.mono ?_)
  unfold sr2lakptP3TT
  unfold sr2lakptUwBT sr2lakptUwDT at *
  simp only [max_def] at *
  split_ifs <;> omega

theorem sr2lakptP3_Pidx (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) {β r c : ℕ} (hβ : β < lay.nB)
    (hr : r < (lay.ty β).rho) (hc : c < sr2lakptP3dL lay) :
    sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn + (lay.dX + lay.dZ + c) < sr2lagND lay := by
  have e1 := sr2lakpt_off_succ lay (·.rho) β
  have e2 := sr2lakpt_off_mono lay (·.rho) (show β + 1 ≤ lay.nB by omega)
  have hRHO : lay.off (·.rho) β + (lay.ty β).rho ≤ lay.RHO := by
    have : lay.off (·.rho) lay.nB = lay.RHO := rfl
    omega
  have hd : lay.dX + lay.dZ + sr2lakptP3dL lay = lay.dIn := by
    unfold sr2lakptP3dL Sr2lakLay.dIn; omega
  have h1 : (lay.off (·.rho) β + r + 1) * lay.dIn ≤ lay.RHO * lay.dIn :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, one_mul] at h1
  have hT : sr2lagOffT lay = sr2lagOffP lay + lay.RHO * lay.dIn := rfl
  have hTN : sr2lagOffT lay ≤ sr2lagND lay := by unfold sr2lagND sr2lagOffOF sr2lagOffFF; omega
  omega

set_option maxHeartbeats 4000000 in
theorem sr2lakptP3_gPc (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) (φ : Sr2lakDig lay) {F : List ℕ}
    {ls lt FR β r c : ℕ}
    (hl : F.length = 27) (h7 : F.getD 7 0 = LAY)
    (h16 : F.getD 16 0 = sr2lakptP3apR (lay := lay) ls) (h19 : F.getD 19 0 = sr2lakptP3spR (lay := lay) ls)
    (h20 : F.getD 20 0 = sr2lakptP3rlR (lay := lay) ls) (h21 : F.getD 21 0 = sr2lakptP3tpR (lay := lay) lt)
    (h22 : F.getD 22 0 = sr2lakptP3rtR (lay := lay) lt)
    (h23 : F.getD 23 0 = FR + sr2lagOffP lay + lay.off (·.rho) β * lay.dIn + (lay.dX + lay.dZ))
    (h25 : F.getD 25 0 = r) (h26 : F.getD 26 0 = c) (hβ : β < lay.nB)
    (hr : r < (lay.ty β).rho) (hc : c < sr2lakptP3dL lay) (hls : ls ≤ B) (hlt : lt ≤ B)
    (hFP : FR + sr2lagND lay ≤ PB)
    (hfr : ∀ i < sr2lagND lay, ν (FR + i) = (sr2lagD φ i : ℤ)) :
    Sr2lnkrexG W S PB D ν (mul (sr2lnkrexmMd 27 (ld (add (v 23) (add (mul (v 25) (sr2lakptP3H 11)) (v 26))))
        (Sr2lnkrexE.c 17)) (sr2lakptP3LC lay)) F
      ((sr2lakptPv φ β r (lay.dX + lay.dZ + c) % 17) * sr2lakptP3lc (lay := lay) ls lt c)
      (3 * sr2lakptP3TT Xc B) := by
  have hB1 := sr2lakptP3_pos C
  have hXcB := C.hXc
  have hdI := sr2lakptP3_dIn C
  have hdI : lay.dIn ≤ B := by omega
  have hPS := C.hPS
  have hND := C.hND
  have hrad := C.hrad
  have hdL := sr2lakptP3_dL C
  have hidx := sr2lakptP3_Pidx C hβ hr hc
  have hd : lay.dX + lay.dZ + sr2lakptP3dL lay = lay.dIn := by
    unfold sr2lakptP3dL Sr2lakLay.dIn; omega
  have hoR := sr2lakpt_offRho_le (lay := lay) hβ
  have hρ : lay.off (·.rho) β * lay.dIn ≤ lay.RHO * lay.dIn := Nat.mul_le_mul_right _ hoR
  have hRHO : lay.RHO ≤ B := by have := C.hK; unfold sr2lakptP3K at this; omega
  have hr2 : r * lay.dIn ≤ lay.RHO * lay.dIn := by
    have e1 := sr2lakpt_off_succ lay (·.rho) β
    have e2 := sr2lakpt_off_mono lay (·.rho) (show β + 1 ≤ lay.nB by omega)
    have : lay.off (·.rho) lay.nB = lay.RHO := rfl
    exact Nat.mul_le_mul_right _ (by omega)
  have hT : sr2lagOffT lay = sr2lagOffP lay + lay.RHO * lay.dIn := rfl
  have hTN : sr2lagOffT lay ≤ sr2lagND lay := by unfold sr2lagND sr2lagOffOF sr2lagOffFF; omega
  have hAddr : FR + sr2lagOffP lay + lay.off (·.rho) β * lay.dIn + (lay.dX + lay.dZ) + (r * lay.dIn + c) =
      FR + (sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn + (lay.dX + lay.dZ + c)) := by ring
  have hlen : 26 < F.length := by omega
  have G23 := sr2lakptP3_v (D := D) C (E := F) (k := 23) (x := FR + sr2lagOffP lay + lay.off (·.rho) β * lay.dIn + (lay.dX + lay.dZ))
    (by omega) h23 (by omega)
  have G25 := sr2lakptP3_v (D := D) C (E := F) (k := 25) (x := r) (by omega) h25 (by
    have : r < (lay.ty β).rho := hr
    have hh : (lay.ty β).rho ≤ lay.RHO := by
      have e1 := sr2lakpt_off_succ lay (·.rho) β
      have e2 := sr2lakpt_off_mono lay (·.rho) (show β + 1 ≤ lay.nB by omega)
      have : lay.off (·.rho) lay.nB = lay.RHO := rfl
      omega
    omega)
  have G11 := sr2lakptP3_hH (D := D) C h7 (by omega) 11 lay.dIn (by norm_num) rfl hdI
  have G26 := sr2lakptP3_v (D := D) C (E := F) (k := 26) (x := c) (by omega) h26 (by omega)
  have Gm := Sr2lnkrexG.mul G25 G11 (sr2lakptP3_wn C (by omega))
  have Ga := Sr2lnkrexG.add G23 (Sr2lnkrexG.add Gm G26 (sr2lakptP3_wn C (by omega)))
    (sr2lakptP3_wn C (by omega))
  rw [hAddr] at Ga
  have hD := sr2lakpt_D_lt φ (sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn + (lay.dX + lay.dZ + c))
  have Gld := Sr2lnkrexG.ldv Ga (by omega) (Or.inl (by omega))
    (hfr _ hidx) (sr2lakptP3_wn C (by omega))
  have Gc17 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := F ++ [sr2lagD φ (sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn + (lay.dX + lay.dZ + c))])
    (n := 17) (sr2lakptP3_wn C (by omega))
  have Gmd := Sr2lnkrexG.md (ℓ := 27) hl Gld Gc17 (by norm_num) (sr2lakptP3_wn C (by omega))
  have GLC := sr2lakptP3_gLC (D := D) C hl h7 h16 h19 h20 h21 h22 h26 hc hls hlt
  have hv : sr2lakptPv φ β r (lay.dX + lay.dZ + c) =
      sr2lagD φ (sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn + (lay.dX + lay.dZ + c)) := rfl
  have h17 : sr2lakptP3lc (lay := lay) ls lt c ≤ 16 := by
    unfold sr2lakptP3lc; split_ifs <;> omega
  have G := Sr2lnkrexG.mul Gmd GLC (sr2lakptP3_wn C (by
    have := Nat.mod_lt (sr2lagD φ (sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn + (lay.dX + lay.dZ + c))) (show 0 < 17 by norm_num)
    have := Nat.mul_le_mul (le_of_lt this) h17
    omega))
  rw [← hv] at G
  refine G.mono ?_
  have hds : srDivNatSteps (sr2lakptPv φ β r (lay.dX + lay.dZ + c)) 17 ≤ 30 * Xc + 35 := by
    rw [hv]; unfold srDivNatSteps; omega
  unfold sr2lakptP3TT
  omega

theorem sr2lakptP3_lc_le (ls lt c : ℕ) : sr2lakptP3lc (lay := lay) ls lt c ≤ 16 := by
  unfold sr2lakptP3lc; split_ifs <;> omega

theorem sr2lakptP3_Pl_le (φ : Sr2lakDig lay) (ls lt β r : ℕ) :
    sr2lakptP3Pl φ ls lt β r ≤ 256 * sr2lakptP3dL lay := by
  unfold sr2lakptP3Pl
  calc _ ≤ ∑ c ∈ range (sr2lakptP3dL lay), 256 := by
        refine sum_le_sum fun c _ => ?_
        have h1 : sr2lakptPv φ β r (lay.dX + lay.dZ + c) % 17 ≤ 16 := by omega
        have := sr2lakptP3_lc_le (lay := lay) ls lt c
        calc _ ≤ 16 * 16 := Nat.mul_le_mul h1 this
          _ = 256 := by norm_num
    _ = 256 * sr2lakptP3dL lay := by simp [mul_comm]

/-- Time of one row of `S4`. -/
def sr2lakptP3Tr (lay : Sr2lakLay) (Xc B : ℕ) : ℕ :=
  sr2lakptP3Tb lay Xc B + 100 + Xc * (3 * sr2lakptP3TT Xc B + 50)

set_option maxHeartbeats 4000000 in
theorem sr2lakptP3_gS4 (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) (φ : Sr2lakDig lay) {E : List ℕ}
    {ls lt FR β q : ℕ}
    (hl : E.length = 25) (h7 : E.getD 7 0 = LAY)
    (h10 : E.getD 10 0 = LAY + (28 + 18 * β)) (h11 : E.getD 11 0 = lay.blkTy β)
    (h12 : E.getD 12 0 = q)
    (h16 : E.getD 16 0 = sr2lakptP3apR (lay := lay) ls) (h19 : E.getD 19 0 = sr2lakptP3spR (lay := lay) ls)
    (h20 : E.getD 20 0 = sr2lakptP3rlR (lay := lay) ls) (h21 : E.getD 21 0 = sr2lakptP3tpR (lay := lay) lt)
    (h22 : E.getD 22 0 = sr2lakptP3rtR (lay := lay) lt)
    (h23 : E.getD 23 0 = FR + sr2lagOffP lay + lay.off (·.rho) β * lay.dIn + (lay.dX + lay.dZ))
    (h24 : E.getD 24 0 = sr2lakptP3dL lay)
    (hβ : β < lay.nB) (hjT : lay.blkTy β < lay.nTy) (hq : q < (lay.ty β).nO)
    (hls : ls ≤ B) (hlt : lt ≤ B) (hFP : FR + sr2lagND lay ≤ PB)
    (hfr : ∀ i < sr2lagND lay, ν (FR + i) = (sr2lagD φ i : ℤ)) :
    Sr2lnkrexG W S PB D ν (sr2lakptP3S4 lay) E
      (∑ r ∈ range (lay.ty β).rho, ((lay.ty β).Lt q (sr2lakptA (lay.ty β) + r)).val *
        sr2lakptP3Pl φ ls lt β r)
      (10 + (15 + 15 * (lay.nTy + 1)) + 30 + (lay.ty β).rho * (sr2lakptP3Tr lay Xc B + 50)) := by
  have hB1 := sr2lakptP3_pos C
  have hXcB := C.hXc
  have hnT := sr2lakptP3_nTy C
  have hF := sr2lakptP3_foK C
  have hdL := sr2lakptP3_dL C
  have hLR : (lay.ty β).rho ≤ sr2lakptLR lay := sr2lakpt_le_sumT lay (·.rho) hjT
  have hFR : 289 * (sr2lakptLR lay + 1) ≤ sr2lakptFoK lay := by unfold sr2lakptFoK sr2lakptNoK; omega
  have hrho : (lay.ty β).rho ≤ Xc := by omega
  have hGn : Sr2lnkrexG W S PB D ν (tab (sr2lakptTab lay (·.rho)) (v 11)) E (lay.ty β).rho
      (15 + 15 * (lay.nTy + 1)) := by
    have := sr2lakptP3_gtab (D := D) C (·.rho) (fun j' hj' => by
      have : (lay.tys j').rho ≤ sr2lakptLR lay := sr2lakpt_le_sumT lay (·.rho) hj'
      omega) (E := E) (j := lay.blkTy β) (by omega) h11 hjT
    exact this
  refine Sr2lnkrexG.sum (fun r => ((lay.ty β).Lt q (sr2lakptA (lay.ty β) + r)).val *
      sr2lakptP3Pl φ ls lt β r)
    hGn (by have := sr2lakptP3_wn C (x := (lay.ty β).rho + 1) (by omega); push_cast at this; exact this)
    (fun r hr => ?_) (sr2lakptP3_wn C ?_)
  · have hr' : r < (lay.ty β).rho := hr
    have hE : (E ++ [r]).length = 26 := by simp [hl]
    have hgr : (E ++ [r]).getD 25 0 = r := by
      rw [show (25 : ℕ) = E.length by omega]; exact sr2lakptP3_gdl
    have Go : Sr2lnkrexG W S PB D ν (tab (sr2lakptTab lay sr2lakptA) (v 11)) (E ++ [r])
        (sr2lakptA (lay.ty β)) (15 + 15 * (lay.nTy + 1)) := by
      have := sr2lakptP3_gtab (D := D) C sr2lakptA (fun j' hj' => by
        have h1 : sr2lakptA (lay.tys j') ≤ (lay.tys j').nIn := by
          unfold sr2lakptA Sr2lakTy.nIn; omega
        have h2 : (lay.tys j').nIn ≤ sr2lakptLC lay := sr2lakpt_le_sumT lay (·.nIn) hj'
        have h3 : sr2lakptLC lay ≤ sr2lakptFoK lay := by unfold sr2lakptFoK sr2lakptNoK; omega
        omega)
        (E := E ++ [r]) (j := lay.blkTy β) (by omega) (sr2lakptP3_gd (by omega) h11) hjT
      exact this
    have Gi := sr2lakptP3_v (D := D) C (E := E ++ [r]) (k := 25) (x := r) (by omega) hgr (by omega)
    have GLt := sr2lakptP3_gLt (D := D) C (E := E ++ [r])
      (o := tab (sr2lakptTab lay sr2lakptA) (v 11)) (i := v 25) hβ hjT (by omega)
      (sr2lakptP3_gd (by omega) h11) (sr2lakptP3_gd (by omega) h12) hq
      (by unfold sr2lakptA Sr2lakTy.nIn; omega) Go Gi
    have Gn : Sr2lnkrexG W S PB D ν (v 24) (E ++ [r]) (sr2lakptP3dL lay) 15 :=
      sr2lakptP3_v (D := D) C (E := E ++ [r]) (k := 24) (x := sr2lakptP3dL lay) (by omega)
        (sr2lakptP3_gd (by omega) h24) (by omega)
    have Gin : Sr2lnkrexG W S PB D ν (red .sum (v 24) (c 0) (mul (sr2lnkrexmMd 27 (ld (add (v 23) (add (mul (v 25) (sr2lakptP3H 11)) (v 26)))) (Sr2lnkrexE.c 17)) (sr2lakptP3LC lay))) (E ++ [r]) (sr2lakptP3Pl φ ls lt β r) (10 + 15 + 30 + sr2lakptP3dL lay * (3 * sr2lakptP3TT Xc B + 50)) := Sr2lnkrexG.sum (fun c => (sr2lakptPv φ β r (lay.dX + lay.dZ + c) % 17) *
        sr2lakptP3lc (lay := lay) ls lt c) Gn
      (by have := sr2lakptP3_wn C (x := sr2lakptP3dL lay + 1) (by omega); push_cast at this; exact this)
      (fun c hc => by
        have hc' : c < sr2lakptP3dL lay := hc
        exact sr2lakptP3_gPc (D := D) C φ (F := (E ++ [r]) ++ [c]) (ls := ls) (lt := lt) (FR := FR)
          (β := β) (r := r) (c := c) (by simp [hl])
          (sr2lakptP3_gd (by omega) (sr2lakptP3_gd (by omega) h7))
          (sr2lakptP3_gd (by omega) (sr2lakptP3_gd (by omega) h16))
          (sr2lakptP3_gd (by omega) (sr2lakptP3_gd (by omega) h19))
          (sr2lakptP3_gd (by omega) (sr2lakptP3_gd (by omega) h20))
          (sr2lakptP3_gd (by omega) (sr2lakptP3_gd (by omega) h21))
          (sr2lakptP3_gd (by omega) (sr2lakptP3_gd (by omega) h22))
          (sr2lakptP3_gd (by omega) (sr2lakptP3_gd (by omega) h23))
          (sr2lakptP3_gd (by omega) hgr)
          (by rw [show (26 : ℕ) = (E ++ [r]).length by omega]; exact sr2lakptP3_gdl)
          hβ hr' hc' hls hlt hFP hfr)
      (by
        have : ∑ c ∈ range (sr2lakptP3dL lay), (sr2lakptPv φ β r (lay.dX + lay.dZ + c) % 17) *
            sr2lakptP3lc (lay := lay) ls lt c = sr2lakptP3Pl φ ls lt β r := rfl
        rw [this]
        have := sr2lakptP3_Pl_le φ ls lt β r (lay := lay)
        have hK := C.hK; unfold sr2lakptP3K at hK
        have : 256 * sr2lakptP3dL lay ≤ 4096 * (sr2lakptFoK lay + 1) * (sr2lakptP3dL lay + 1) := by
          nlinarith
        exact sr2lakptP3_wn C (by omega))
    have Gm := Sr2lnkrexG.mul GLt Gin (sr2lakptP3_wn C (by
      have h1 := ZMod.val_lt ((lay.ty β).Lt q (sr2lakptA (lay.ty β) + r))
      have h2 := sr2lakptP3_Pl_le φ ls lt β r (lay := lay)
      have h3 := Nat.mul_le_mul (le_of_lt h1) h2
      have hK := C.hK; unfold sr2lakptP3K at hK
      have : 16 * (256 * sr2lakptP3dL lay) ≤ 4096 * (sr2lakptFoK lay + 1) * (sr2lakptP3dL lay + 1) := by
        nlinarith
      omega))
    refine Gm.mono ?_
    unfold sr2lakptP3Tr sr2lakptP3Tb
    have : lay.nTy ≤ Xc := hnT
    have hdl : sr2lakptP3dL lay * (3 * sr2lakptP3TT Xc B + 50) ≤ Xc * (3 * sr2lakptP3TT Xc B + 50) :=
      Nat.mul_le_mul_right _ hdL
    have hTT : 6000 + 100 * Xc ≤ sr2lakptP3TT Xc B := by unfold sr2lakptP3TT; omega
    omega
  · have hs : ∑ r ∈ range (lay.ty β).rho, ((lay.ty β).Lt q (sr2lakptA (lay.ty β) + r)).val *
        sr2lakptP3Pl φ ls lt β r ≤ ∑ r ∈ range (lay.ty β).rho, 16 * (256 * sr2lakptP3dL lay) := by
      refine sum_le_sum fun r _ => ?_
      have h1 := ZMod.val_lt ((lay.ty β).Lt q (sr2lakptA (lay.ty β) + r))
      exact Nat.mul_le_mul (by omega) (sr2lakptP3_Pl_le φ ls lt β r (lay := lay))
    simp only [sum_const, card_range, smul_eq_mul] at hs
    have hK := C.hK; unfold sr2lakptP3K at hK
    have h1 : (lay.ty β).rho * (16 * (256 * sr2lakptP3dL lay)) ≤
        4096 * (sr2lakptFoK lay + 1) * (sr2lakptP3dL lay + 1) := by nlinarith
    omega

/-- Time of the body. -/
def sr2lakptP3TB (lay : Sr2lakLay) (Xc B : ℕ) : ℕ :=
  4 * (100 + 15 * Xc + Xc * (sr2lakptP3Tr lay Xc B + 50)) + 4 * sr2lakptP3TT Xc B + 1000

theorem sr2lakptP3_N_le (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) (φ : Sr2lakDig lay) {β : ℕ}
    (hβ : β < lay.nB) (hjT : lay.blkTy β < lay.nTy) (ls lt q : ℕ) :
    sr2lakptP3N φ ls lt β q ≤ 40 * Xc := by
  have hF := sr2lakptP3_foK C
  have hA := sr2lakptP3_apB C hjT
  have hK := C.hK; unfold sr2lakptP3K at hK
  have hnJ : (lay.ty β).nJ ≤ sr2lakptLJ lay := sr2lakpt_le_sumT lay (·.nJ) hjT
  have hLR : (lay.ty β).rho ≤ sr2lakptLR lay := sr2lakpt_le_sumT lay (·.rho) hjT
  have hFJ : 289 * (sr2lakptLJ lay + 1) ≤ sr2lakptFoK lay := by unfold sr2lakptFoK; omega
  have hFR : 289 * (sr2lakptLR lay + 1) ≤ sr2lakptFoK lay := by unfold sr2lakptFoK sr2lakptNoK; omega
  have h1 : ∑ i ∈ range (lay.ty β).ap, ((lay.ty β).Lt q i).val *
      (sr2lakptP3apR (lay := lay) ls / 2 ^ (lay.off (·.ap) β + i) % 2) ≤ ∑ i ∈ range (lay.ty β).ap, 16 := by
    refine sum_le_sum fun i _ => ?_
    have h1 := ZMod.val_lt ((lay.ty β).Lt q i)
    have h2 : sr2lakptP3apR (lay := lay) ls / 2 ^ (lay.off (·.ap) β + i) % 2 ≤ 1 := by omega
    calc _ ≤ 16 * 1 := Nat.mul_le_mul (by omega) h2
      _ = 16 := by norm_num
  have h2 : ∑ i ∈ range (lay.ty β).tp, ((lay.ty β).Lt q ((lay.ty β).ap + i)).val *
      (sr2lakptP3tpR (lay := lay) lt / 2 ^ (lay.off (·.tp) β + i) % 2) ≤ ∑ i ∈ range (lay.ty β).tp, 16 := by
    refine sum_le_sum fun i _ => ?_
    have h1 := ZMod.val_lt ((lay.ty β).Lt q ((lay.ty β).ap + i))
    have h2 : sr2lakptP3tpR (lay := lay) lt / 2 ^ (lay.off (·.tp) β + i) % 2 ≤ 1 := by omega
    calc _ ≤ 16 * 1 := Nat.mul_le_mul (by omega) h2
      _ = 16 := by norm_num
  have h3 : ∑ c ∈ range (lay.ty β).nJ, ((lay.ty β).Lt q ((lay.ty β).ap + (lay.ty β).tp + c)).val *
      sr2lakptP3Jv (lay := lay) ls β c ≤ ∑ c ∈ range (lay.ty β).nJ, 256 := by
    refine sum_le_sum fun c _ => ?_
    have h1 := ZMod.val_lt ((lay.ty β).Lt q ((lay.ty β).ap + (lay.ty β).tp + c))
    have h2 : sr2lakptP3Jv (lay := lay) ls β c ≤ 16 := by
      unfold sr2lakptP3Jv; split_ifs <;> omega
    calc _ ≤ 16 * 16 := Nat.mul_le_mul (by omega) h2
      _ = 256 := by norm_num
  have h4 : ∑ r ∈ range (lay.ty β).rho, ((lay.ty β).Lt q (sr2lakptA (lay.ty β) + r)).val *
      sr2lakptP3Pl φ ls lt β r ≤ ∑ r ∈ range (lay.ty β).rho, 16 * (256 * sr2lakptP3dL lay) := by
    refine sum_le_sum fun r _ => ?_
    have h1 := ZMod.val_lt ((lay.ty β).Lt q (sr2lakptA (lay.ty β) + r))
    exact Nat.mul_le_mul (by omega) (sr2lakptP3_Pl_le φ ls lt β r (lay := lay))
  simp only [sum_const, card_range, smul_eq_mul] at h1 h2 h3 h4
  have h5 : (lay.ty β).rho * (16 * (256 * sr2lakptP3dL lay)) ≤
      4096 * (sr2lakptFoK lay + 1) * (sr2lakptP3dL lay + 1) := by nlinarith
  unfold sr2lakptP3N
  omega

set_option maxHeartbeats 8000000 in
theorem sr2lakptP3_gB (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) (φ : Sr2lakDig lay) {E : List ℕ}
    {ls lt FR β q : ℕ}
    (hl : E.length = 25) (h7 : E.getD 7 0 = LAY)
    (h10 : E.getD 10 0 = LAY + (28 + 18 * β)) (h11 : E.getD 11 0 = lay.blkTy β)
    (h12 : E.getD 12 0 = q)
    (h16 : E.getD 16 0 = sr2lakptP3apR (lay := lay) ls) (h19 : E.getD 19 0 = sr2lakptP3spR (lay := lay) ls)
    (h20 : E.getD 20 0 = sr2lakptP3rlR (lay := lay) ls) (h21 : E.getD 21 0 = sr2lakptP3tpR (lay := lay) lt)
    (h22 : E.getD 22 0 = sr2lakptP3rtR (lay := lay) lt)
    (h23 : E.getD 23 0 = FR + sr2lagOffP lay + lay.off (·.rho) β * lay.dIn + (lay.dX + lay.dZ))
    (h24 : E.getD 24 0 = sr2lakptP3dL lay)
    (hβ : β < lay.nB) (hjT : lay.blkTy β < lay.nTy) (hq : q < (lay.ty β).nO)
    (hls : ls ≤ B) (hlt : lt ≤ B) (hFP : FR + sr2lagND lay ≤ PB)
    (hfr : ∀ i < sr2lagND lay, ν (FR + i) = (sr2lagD φ i : ℤ)) :
    Sr2lnkrexG W S PB D ν (sr2lakptP3B lay) E
      ((17 - sr2lakptP3N φ ls lt β q % 17) % 17) (sr2lakptP3TB lay Xc B) := by
  have hB1 := sr2lakptP3_pos C
  have hXcB := C.hXc
  have hnT := sr2lakptP3_nTy C
  have hF := sr2lakptP3_foK C
  have hNle := sr2lakptP3_N_le C φ hβ hjT ls lt q
  have G1 := sr2lakptP3_gS1 (D := D) C (E := E) (β := β) (q := q) hβ hjT hl h10 h11 h12 h16 hq
    (le_trans (Nat.div_le_self _ _) hls)
  have G2 := sr2lakptP3_gS2 (D := D) C (E := E) (β := β) (q := q) hβ hjT hl h10 h11 h12 h21 hq
    (le_trans (Nat.div_le_self _ _) hlt)
  have G3 := sr2lakptP3_gS3 (D := D) C (E := E) (β := β) (q := q) (ls := ls) hβ hjT hl h7 h10 h11 h12 h19 hq
  have G4 := sr2lakptP3_gS4 (D := D) C φ (E := E) (FR := FR) hl h7 h10 h11 h12 h16 h19 h20 h21 h22 h23 h24
    hβ hjT hq hls hlt hFP hfr
  have hNu := hNle
  unfold sr2lakptP3N at hNu
  have GN : Sr2lnkrexG W S PB D ν (add (add (add (sr2lakptP3S1 lay) (sr2lakptP3S2 lay)) (sr2lakptP3S3 lay))
      (sr2lakptP3S4 lay)) E (sr2lakptP3N φ ls lt β q) _ :=
    Sr2lnkrexG.add (Sr2lnkrexG.add (Sr2lnkrexG.add G1 G2 (sr2lakptP3_wn C (by omega)))
      G3 (sr2lakptP3_wn C (by omega))) G4 (sr2lakptP3_wn C (by omega))
  have Gc17 : ∀ F : List ℕ, Sr2lnkrexG W S PB D ν (Sr2lnkrexE.c 17) F 17 10 := fun F =>
    Sr2lnkrexG.c (sr2lakptP3_wn C (by omega))
  have Gmd1 := Sr2lnkrexG.md (ℓ := 25) hl GN (Gc17 _) (by norm_num) (sr2lakptP3_wn C (by omega))
  have Gsub := Sr2lnkrexG.sub (Gc17 E) Gmd1
  have Gmd2 := Sr2lnkrexG.md (ℓ := 25) hl Gsub (Gc17 _) (by norm_num) (sr2lakptP3_wn C (by omega))
  refine Gmd2.mono ?_
  have hA := sr2lakptP3_apB C hjT
  have hnJ : (lay.ty β).nJ ≤ sr2lakptLJ lay := sr2lakpt_le_sumT lay (·.nJ) hjT
  have hLR : (lay.ty β).rho ≤ sr2lakptLR lay := sr2lakpt_le_sumT lay (·.rho) hjT
  have hFJ : 289 * (sr2lakptLJ lay + 1) ≤ sr2lakptFoK lay := by unfold sr2lakptFoK; omega
  have hFR : 289 * (sr2lakptLR lay + 1) ≤ sr2lakptFoK lay := by unfold sr2lakptFoK sr2lakptNoK; omega
  have hTr : sr2lakptP3Tb lay Xc B ≤ sr2lakptP3Tr lay Xc B := by unfold sr2lakptP3Tr; omega
  have m1 : (lay.ty β).ap * (sr2lakptP3Tb lay Xc B + 50) ≤ Xc * (sr2lakptP3Tr lay Xc B + 50) :=
    Nat.mul_le_mul (by omega) (by omega)
  have m2 : (lay.ty β).tp * (sr2lakptP3Tb lay Xc B + 50) ≤ Xc * (sr2lakptP3Tr lay Xc B + 50) :=
    Nat.mul_le_mul (by omega) (by omega)
  have m3 : (lay.ty β).nJ * (sr2lakptP3Tb lay Xc B + 50) ≤ Xc * (sr2lakptP3Tr lay Xc B + 50) :=
    Nat.mul_le_mul (by omega) (by omega)
  have m4 : (lay.ty β).rho * (sr2lakptP3Tr lay Xc B + 50) ≤ Xc * (sr2lakptP3Tr lay Xc B + 50) :=
    Nat.mul_le_mul (by omega) le_rfl
  have hst : srDivNatSteps (sr2lakptP3N φ ls lt β q) 17 ≤ 71 * Xc + 35 := by
    unfold srDivNatSteps; omega
  have hst2 : srDivNatSteps (17 - sr2lakptP3N φ ls lt β q % 17) 17 ≤ 70 := by
    unfold srDivNatSteps; omega
  unfold sr2lakptP3TB
  have hTT : 6000 + 100 * Xc ≤ sr2lakptP3TT Xc B := by unfold sr2lakptP3TT; omega
  omega

end Gen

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
# W16(a) affine kind RAM, point data: the visible shift expression, value part 3 (`ModSr2LayAffineKindRamFrPtsPtV3X`)

Prefix `sr2lakptP3`. The label-number lets (levels 13..24) around the body.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

section Gen

variable {lay : Sr2lakLay} {W : ℤ} {S PB B Xc LAY : ℕ} {ν : ℕ → ℤ} {D : ℕ}

/-- Time of levels 13 and up. -/
def sr2lakptP3T2 (lay : Sr2lakLay) (Xc B : ℕ) : ℕ := 12 * sr2lakptP3TT Xc B + sr2lakptP3TB lay Xc B + 200

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem sr2lakptP3_gE2 (C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν) (φ : Sr2lakDig lay)
    {nc OUT CTX s vv a FR β q : ℕ}
    (hβ : β < lay.nB) (hjT : lay.blkTy β < lay.nTy) (hq : q < (lay.ty β).nO)
    (hvB : vv ≤ B) (haB : a ≤ B) (hFP : FR + sr2lagND lay ≤ PB)
    (hfr : ∀ i < sr2lagND lay, ν (FR + i) = (sr2lagD φ i : ℤ)) :
    Sr2lnkrexG W S PB D ν (sr2lakptP3E2 lay)
      [nc, OUT, PB, CTX, s, vv, a, LAY, FR, β, LAY + (28 + 18 * β), lay.blkTy β, q]
      ((17 - sr2lakptP3N φ (sr2lagLabS lay a) (sr2lagLabT lay vv) β q % 17) % 17)
      (sr2lakptP3T2 lay Xc B) := by
  have hB1 := sr2lakptP3_pos C
  have hXcB := C.hXc
  set e13 : List ℕ := [nc, OUT, PB, CTX, s, vv, a, LAY, FR, β, LAY + (28 + 18 * β), lay.blkTy β, q] with he13
  set ls := sr2lagLabS lay a with hls
  set lt := sr2lagLabT lay vv with hlt
  have hlsB : ls ≤ B := by
    have : ls < lay.labS := Nat.mod_lt _ (sr2lakptP3_labS1 lay)
    have := C.hlab; omega
  have hltB : lt ≤ B := by
    have : lt < lay.labT := Nat.mod_lt _ (sr2lakptP3_labT1 lay)
    have := C.hlabT; omega
  have G13 := sr2lakptP3_gls (D := D) C (E := e13) (a := a) (by simp [he13]) (by simp [he13])
    (by simp [he13]) haB
  set e14 := e13 ++ [ls] with he14
  have G14 := sr2lakptP3_glt (D := D) C (E := e14) (vv := vv) (by simp [he14, he13])
    (by simp [he14, he13]) (by simp [he14, he13]) hvB
  set e15 := e14 ++ [lt] with he15
  have G15 := sr2lakptP3_g15 (D := D) C (E := e15) (by simp [he15, he14, he13])
    (by simp [he15, he14, he13])
  set e16 := e15 ++ [2 ^ lay.RL * 17 ^ lay.SP] with he16
  have G16 := sr2lakptP3_g16 (D := D) C (E := e16) (ls := ls) (by simp [he16, he15, he14, he13])
    (by simp [he16, he15, he14, he13]) (by simp [he16, he15, he14, he13]) hlsB
  set e17 := e16 ++ [ls / (2 ^ lay.RL * 17 ^ lay.SP)] with he17
  have G17 := sr2lakptP3_g17 (D := D) C (E := e17) (by simp [he17, he16, he15, he14, he13])
    (by simp [he17, he16, he15, he14, he13])
  set e18 := e17 ++ [2 ^ lay.RL] with he18
  have G18 := sr2lakptP3_g18 (D := D) C (E := e18) (by simp [he18, he17, he16, he15, he14, he13])
    (by simp [he18, he17, he16, he15, he14, he13]) (by simp [he18, he17, he16, he15, he14, he13])
  set e19 := e18 ++ [17 ^ lay.SP] with he19
  have G19 := sr2lakptP3_g19 (D := D) C (E := e19) (ls := ls)
    (by simp [he19, he18, he17, he16, he15, he14, he13])
    (by simp [he19, he18, he17, he16, he15, he14, he13]) (by simp [he19, he18, he17, he16, he15, he14, he13])
    (by simp [he19, he18, he17, he16, he15, he14, he13]) hlsB
  set e20 := e19 ++ [ls / 2 ^ lay.RL % 17 ^ lay.SP] with he20
  have G20 := sr2lakptP3_g20 (D := D) C (E := e20) (ls := ls)
    (by simp [he20, he19, he18, he17, he16, he15, he14, he13])
    (by simp [he20, he19, he18, he17, he16, he15, he14, he13])
    (by simp [he20, he19, he18, he17, he16, he15, he14, he13]) hlsB
  set e21 := e20 ++ [ls % 2 ^ lay.RL] with he21
  have G21 := sr2lakptP3_g21 (D := D) C (E := e21) (lt := lt)
    (by simp [he21, he20, he19, he18, he17, he16, he15, he14, he13])
    (by simp [he21, he20, he19, he18, he17, he16, he15, he14, he13])
    (by simp [he21, he20, he19, he18, he17, he16, he15, he14, he13]) hltB
  set e22 := e21 ++ [lt / 2 ^ lay.RT] with he22
  have G22 := sr2lakptP3_g22 (D := D) C (E := e22) (lt := lt)
    (by simp [he22, he21, he20, he19, he18, he17, he16, he15, he14, he13])
    (by simp [he22, he21, he20, he19, he18, he17, he16, he15, he14, he13])
    (by simp [he22, he21, he20, he19, he18, he17, he16, he15, he14, he13]) hltB
  set e23 := e22 ++ [lt % 2 ^ lay.RT] with he23
  have G23 := sr2lakptP3_g23 (D := D) C (E := e23) (FR := FR) (β := β)
    (by simp [he23, he22, he21, he20, he19, he18, he17, he16, he15, he14, he13])
    (by simp [he23, he22, he21, he20, he19, he18, he17, he16, he15, he14, he13])
    (by simp [he23, he22, he21, he20, he19, he18, he17, he16, he15, he14, he13])
    (by simp [he23, he22, he21, he20, he19, he18, he17, he16, he15, he14, he13]) hβ hFP
  set e24 := e23 ++ [FR + sr2lagOffP lay + lay.off (·.rho) β * lay.dIn + (lay.dX + lay.dZ)] with he24
  have G24 := sr2lakptP3_g24 (D := D) C (E := e24)
    (by simp [he24, he23, he22, he21, he20, he19, he18, he17, he16, he15, he14, he13])
    (by simp [he24, he23, he22, he21, he20, he19, he18, he17, he16, he15, he14, he13])
  set e25 := e24 ++ [sr2lakptP3dL lay] with he25
  have GB := sr2lakptP3_gB (D := D) C φ (E := e25) (ls := ls) (lt := lt) (FR := FR) (β := β) (q := q)
    (by simp [he25, he24, he23, he22, he21, he20, he19, he18, he17, he16, he15, he14, he13])
    (by simp [he25, he24, he23, he22, he21, he20, he19, he18, he17, he16, he15, he14, he13])
    (by simp [he25, he24, he23, he22, he21, he20, he19, he18, he17, he16, he15, he14, he13])
    (by simp [he25, he24, he23, he22, he21, he20, he19, he18, he17, he16, he15, he14, he13])
    (by simp [he25, he24, he23, he22, he21, he20, he19, he18, he17, he16, he15, he14, he13])
    (by simp [he25, he24, he23, he22, he21, he20, he19, he18, he17, he16, he15, he14, he13]; rfl)
    (by simp [he25, he24, he23, he22, he21, he20, he19, he18, he17, he16, he15, he14, he13]; rfl)
    (by simp [he25, he24, he23, he22, he21, he20, he19, he18, he17, he16, he15, he14, he13]; rfl)
    (by simp [he25, he24, he23, he22, he21, he20, he19, he18, he17, he16, he15, he14, he13]; rfl)
    (by simp [he25, he24, he23, he22, he21, he20, he19, he18, he17, he16, he15, he14, he13]; rfl)
    (by simp [he25, he24, he23, he22, he21, he20, he19, he18, he17, he16, he15, he14, he13])
    (by simp [he25, he24, he23, he22, he21, he20, he19, he18, he17, he16, he15, he14, he13])
    hβ hjT hq hlsB hltB hFP hfr
  have G := Sr2lnkrexG.lett G13 (Sr2lnkrexG.lett G14 (Sr2lnkrexG.lett G15 (Sr2lnkrexG.lett G16
    (Sr2lnkrexG.lett G17 (Sr2lnkrexG.lett G18 (Sr2lnkrexG.lett G19 (Sr2lnkrexG.lett G20
    (Sr2lnkrexG.lett G21 (Sr2lnkrexG.lett G22 (Sr2lnkrexG.lett G23 (Sr2lnkrexG.lett G24 GB)))))))))))
  refine G.mono ?_
  unfold sr2lakptP3T2
  omega

end Gen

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
# W16(a) affine kind RAM, point data: the visible shift table (`ModSr2LayAffineKindRamFrPtsPtV3`)

Prefix `sr2lakptP3`.

The fill and the value lemma `sr2lakptP3_val`.

* `sr2lakptP3_fill` : the `VIS` fill, table `VIS[(v·nP+a)·mO + s] = (−Vis).val`, the same procedure shape
  and hypotheses as the new `sr2lakptU_fill` (sum-form word bound, `hND`, plus `hJ : lay.JT ≤ lay.dX + lay.SP` and `hlabT`) (expression `sr2lakptP3E lay`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-- The value of the `VIS` table entry `(v, a, s)`: `(−Vis(ls, lt, β, q)).val`, `(β,q) = OS s`. -/
def sr2lakptP3F {lay : Sr2lakLay} (φ : Sr2lakDig lay) (v a s : ℕ) : ℕ :=
  if s < lay.mO then
    (-(sr2lagVis φ (sr2lagLabS lay a) (sr2lagLabT lay v) (sr2lagOS (lay := lay) s).1
      (sr2lagOS (lay := lay) s).2)).val
  else 0

/-- The time of the expression. -/
def sr2lakptP3T (lay : Sr2lakLay) (Xc B : ℕ) : ℕ := 3000 + sr2lakptP3T2 lay Xc B

section Val

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **The value of the `VIS` expression.** -/
theorem sr2lakptP3_val {nc OUT CTX s l₁ l₂ LAY FR SBO B Xc : ℕ} (hs : s < lay.mO)
    (hC0 : ν CTX = (l₁ : ℤ)) (hC1 : ν (CTX + 1) = (l₂ : ℤ)) (hC2 : ν (CTX + 2) = (LAY : ℤ))
    (hC3 : ν (CTX + 3) = (FR : ℤ)) (hC4 : ν (CTX + 4) = (SBO : ℤ))
    (hlay : Seg ν LAY (sr2lakqLay lay))
    (hfr : ∀ i < sr2lagND lay, ν (FR + i) = (sr2lagD φ i : ℤ))
    (hsbo : ∀ s' < lay.mO, ν (SBO + s') = (sr2lakptSB lay (·.nO) s' : ℤ))
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hJ : lay.JT ≤ lay.dX + lay.SP)
    (hCP : CTX + 40 ≤ PB) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hFP : FR + sr2lagND lay ≤ PB)
    (hSP : SBO + lay.mO ≤ PB) (hPS : PB ≤ S) (h300 : 300 ≤ B) (hXc : Xc ≤ B)
    (hND : sr2lagND lay + lay.nB + lay.mO ≤ Xc)
    (hUK : sr2lakptP3K lay ≤ Xc) (hlab : lay.labS ≤ Xc)
    (hlabT : lay.labT ≤ Xc) (hrad : sr2lagRad lay ≤ Xc)
    (hl1 : l₁ ≤ B) (hl2 : l₂ ≤ B)
    (hEA : lay.US + lay.OS + lay.FS ≤ Xc) (hEV : lay.UT + lay.OT + lay.FT ≤ Xc)
    (hW : ((S + 64 * B + 2 ^ 18 + sr2lakptP3K lay + 1000 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptP3E lay) [nc, OUT, PB, CTX, s]
      (sr2lakptP3F φ l₁ l₂ s) (sr2lakptP3T lay Xc B) := by
  have hWn : ∀ x : ℕ, x ≤ S + 64 * B + 2 ^ 18 + sr2lakptP3K lay + 1000 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  obtain ⟨hβ, h1, h2⟩ := sr2lakpt_SB_spec lay (·.nO) hs
  set β := sr2lakptSB lay (·.nO) s with hβd
  have hτT := hty β hβ
  have hnT : lay.nTy ≤ B := by
    have := hUK; unfold sr2lakptP3K sr2lakptFoK sr2lakptNoK at this; omega
  have rd : ∀ (env : List ℕ) (k X e y : ℕ), k < env.length → env.getD k 0 = X →
      ν (X + e) = (y : ℤ) → X + e < PB → y ≤ S + B →
      Sr2lnkrexG W S PB D ν (ld (add (v k) (c e))) env y 60 :=
    fun env k X e y hk hX hν hP hy => sr2lakptP0_rdc hk hX hν (by omega) hP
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
  have G9 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (rd e9 3 CTX 4 SBO (by simp [he9, he5])
    (by simp [he9, he5]) hC4 (by omega) (by omega))
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e9) (k := 4) (y := s)
      (by simp [he9, he5]) (by simp [he9, he5]) (hWn s (by omega))) (hWn _ (by omega)))
    (by omega) (Or.inl (by omega)) (hsbo s hs) (hWn β (by omega))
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
  have hnT : lay.nTy ≤ sr2lakptP0K lay := by unfold sr2lakptP0K; omega
  have G11 := Sr2lnkrexG.ldv (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := e11) (k := 10) (y := LAY + (28 + 18 * β)) (by simp [he11, he10, he9, he5])
      (by simp [he11, he10, he9, he5]) (hWn _ (by omega))) (by omega) (Or.inl (by omega))
    (by have := rB 0 (by norm_num); rw [Nat.add_zero] at this; rw [this]; rfl)
    (hWn (lay.blkTy β) (by omega))
  set e12 := e11 ++ [lay.blkTy β] with he12
  have hoff : lay.off (·.nO) β ≤ B := by omega
  have G12 := Sr2lnkrexG.sub (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := e12) (k := 4) (y := s) (by simp [he12, he11, he10, he9, he5])
      (by simp [he12, he11, he10, he9, he5]) (hWn s (by omega)))
    (rd e12 10 (LAY + (28 + 18 * β)) 2 (lay.off (·.nO) β) (by simp [he12, he11, he10, he9, he5])
      (by simp [he12, he11, he10, he9, he5]) (by rw [rB 2 (by norm_num)]; rfl) (by omega) (by omega))
  have hK : sr2lakptP3K lay ≤ Xc := hUK
  have C : Sr2lakptP3Ctx lay W S PB B Xc LAY ν :=
    ⟨hlay, hLP, hPS, hW, h300, hXc, hUK, hlab, hlabT, hEA, hEV, by omega, hJ, hrad⟩
  have hq : s - lay.off (·.nO) β < (lay.ty β).nO := by omega
  have G2 := sr2lakptP3_gE2 (D := D) C φ (nc := nc) (OUT := OUT) (CTX := CTX) (s := s) (vv := l₁)
    (a := l₂) (FR := FR) (β := β) (q := s - lay.off (·.nO) β) hβ hτT hq hl1 hl2 hFP hfr
  have G := Sr2lnkrexG.lett G5 (Sr2lnkrexG.lett G6 (Sr2lnkrexG.lett G7 (Sr2lnkrexG.lett G8
    (Sr2lnkrexG.lett G9 (Sr2lnkrexG.lett G10 (Sr2lnkrexG.lett G11 (Sr2lnkrexG.lett G12 G2)))))))
  have hF : sr2lakptP3F φ l₁ l₂ s = (17 - sr2lakptP3N φ (sr2lagLabS lay l₂) (sr2lagLabT lay l₁) β
      (s - lay.off (·.nO) β) % 17) % 17 := by
    unfold sr2lakptP3F
    rw [if_pos hs, sr2lakpt_OS_SB lay hs, sr2lakptP3_negVis]
  rw [hF]
  refine G.mono ?_
  unfold sr2lakptP3T
  omega

end Val

set_option maxHeartbeats 4000000 in
/-- **The `VIS` fill.** In the new (sum-form) shape of `sr2lakptU_fill`: no `hSB`; `hND`, `hJ : lay.JT ≤ dX + SP`, `hlabT`; time depends on `B` only. -/
theorem sr2lakptP3_fill {lay : Sr2lakLay} (φ : Sr2lakDig lay) {lim : Limits} {P : Program}
    {p iX iE iDiv iPow iLog d : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptP3E lay)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {n1 n2 TAB PB CTX LAY FR SBO B Xc : ℕ}
    (hC2 : μ (CTX + 2) = (LAY : ℤ)) (hC3 : μ (CTX + 3) = (FR : ℤ)) (hC4 : μ (CTX + 4) = (SBO : ℤ))
    (hlay : Seg μ LAY (sr2lakqLay lay))
    (hfr : ∀ i < sr2lagND lay, μ (FR + i) = (sr2lagD φ i : ℤ))
    (hsbo : ∀ s' < lay.mO, μ (SBO + s') = (sr2lakptSB lay (·.nO) s' : ℤ))
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hout : ∀ a, (CTX + 2 ≤ a ∧ a < CTX + 40) ∨ (LAY ≤ a ∧ a < LAY + (28 + 18 * lay.nB)) ∨
      (FR ≤ a ∧ a < FR + sr2lagND lay) ∨ (SBO ≤ a ∧ a < SBO + lay.mO) →
      Sr2lakptPfOut CTX TAB (n1 * n2 * lay.mO) PB a)
    (hCT : CTX + 2 ≤ TAB ∨ TAB + n1 * n2 * lay.mO ≤ CTX) (hCS2 : CTX + 40 ≤ PB)
    (hTP : TAB + n1 * n2 * lay.mO ≤ PB) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB)
    (hFP : FR + sr2lagND lay ≤ PB) (hSP : SBO + lay.mO ≤ PB)
    (hsp : PB + 60 ≤ lim.space) (hnn : n1 * n2 ≤ lim.space)
    (hJ : lay.JT ≤ lay.dX + lay.SP) (h300 : 300 ≤ B) (hXc : Xc ≤ B)
    (hND : sr2lagND lay + lay.nB + lay.mO ≤ Xc)
    (hUK : sr2lakptP3K lay ≤ Xc) (hlab : lay.labS ≤ Xc) (hlabT : lay.labT ≤ Xc)
    (hrad : sr2lagRad lay ≤ Xc) (hn1 : n1 ≤ B) (hn2 : n2 ≤ B)
    (hEA : lay.US + lay.OS + lay.FS ≤ Xc) (hEV : lay.UT + lay.OT + lay.FT ≤ Xc)
    (hW : ((lim.space + 64 * B + 2 ^ 18 + sr2lakptP3K lay + 1000 : ℕ) : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P p d [(n1 : ℤ), (n2 : ℤ), (lay.mO : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T n1 n2 lay.mO (sr2lakptP3T lay Xc B)) fun res μ' => res = 0 ∧
      (∀ l₁ < n1, ∀ l₂ < n2, ∀ s (hs : s < lay.mO), μ' (TAB + (l₁ * n2 + l₂) * lay.mO + s) =
        (sr2lakptP3F φ l₁ l₂ s : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX TAB (n1 * n2 * lay.mO) PB a → μ' a = μ a := by
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show lim.space ≤ lim.space + 64 * B + 2 ^ 18 + sr2lakptP3K lay + 1000 by omega)) hW
  have M := sr2lakptPf_meets (μ := μ) (D := 60) (f := sr2lakptP3F φ) hp hX hE hdiv hpow hlog
    hCT (by omega) hTP (sr2lakptP3_dep lay) hsp hnn hsw hd
    fun l₁ hl₁ l₂ hl₂ s hs ν hag hν0 hν1 => by
      have hS : ∀ a, (CTX + 2 ≤ a ∧ a < CTX + 40) ∨ (LAY ≤ a ∧ a < LAY + (28 + 18 * lay.nB)) ∨
          (FR ≤ a ∧ a < FR + sr2lagND lay) ∨ (SBO ≤ a ∧ a < SBO + lay.mO) → ν a = μ a :=
        fun a ha => hag a (hout a ha)
      have hlay' : Seg ν LAY (sr2lakqLay lay) := by
        intro i hi
        rw [hS (LAY + i) (Or.inr (Or.inl ⟨by omega, by
          have := sr2lakqk_lay_len lay; omega⟩))]
        exact hlay i hi
      exact sr2lakptP3_val φ (S := lim.space) (PB := PB) (ν := ν) (B := B) (Xc := Xc) hs hν0 hν1
        (by rw [hS (CTX + 2) (Or.inl ⟨by omega, by omega⟩), hC2])
        (by rw [hS (CTX + 3) (Or.inl ⟨by omega, by omega⟩), hC3])
        (by rw [hS (CTX + 4) (Or.inl ⟨by omega, by omega⟩), hC4]) hlay'
        (fun i hi => by rw [hS (FR + i) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]; exact hfr i hi)
        (fun s' hs' => by
          rw [hS (SBO + s') (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))]; exact hsbo s' hs')
        hty hJ hCS2 hLP hFP hSP (by omega) h300 hXc hND hUK hlab hlabT hrad (by omega) (by omega) hEA hEV hW
  exact M.mono le_rfl fun res μ' ⟨h1, h2, h3⟩ => ⟨h1, fun l₁ hl₁ l₂ hl₂ s hs => h2 l₁ hl₁ l₂ hl₂ s hs, h3⟩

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
# W16(a) affine kind RAM, point data: the local names YB (`ModSr2LayAffineKindRamFrPtsYb`)

Prefix `sr2lakptYb`. Per point `r = v·nP + a` and block `β < nB`:

    YB[r·nB + β] = NmB (Dec mO CBC[r]) β

with `CBC[r] = code (CB (U r) (V r))` (pointer `CTX[kB]`). Same block decoding and type chain as the
KEY table (`sr2lakptKyB`). Since `sr2lakptY lay φ v a β = NmB (CB (U v a) (V v a)) β`
(`sr2lakptYb_Y`, by `rfl`), this writes the `yb` field.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

theorem sr2lakptYb_Y {lay : Sr2lakLay} (φ : Sr2lakDig lay) (v a β : ℕ) :
    sr2lakptY lay φ v a β = sr2lakptNmB (sr2lakptDec lay.mO
      (sr2lagCodeS lay.mO (sr2lagCB φ (sr2lagU φ v a) (sr2lagV φ v a)))) β := by
  rw [sr2lakpt_dec_code]; rfl

/-- The YB expression (env `[nB, OUT, PB, CTX, β]`): `5` row, `6` LAY, `7` code, `8` block record,
`9` type, `10` `2^{17 off}`, `11` `2^{17 nO}`, `12` block code. -/
def sr2lakptYbE (lay : Sr2lakLay) (kB : ℕ) : Sr2lnkrexE :=
  lett (add (mul (ld (v 3)) (ld (add (v 3) (c 18)))) (ld (add (v 3) (c 1)))) <|
  lett (ld (add (v 3) (c 2))) <|
  lett (ld (add (ld (add (v 3) (c kB))) (v 5))) <|
  lett (add (v 6) (add (c 28) (mul (c 18) (v 4)))) <|
  lett (ld (v 8)) <|
  lett (pow2 (mul (c 17) (ld (add (v 8) (c 2))))) <|
  lett (pow2 (mul (c 17) (tab (sr2lakptTab lay (·.nO)) (v 9)))) <|
  lett (sr2lnkrexmLmd 12 (sr2lnkrexmLdiv 12 (v 7) (v 10)) (v 11)) <|
  sr2lakptLnC lay.tys 9 12 lay.nTy 0

theorem sr2lakptYb_dep (lay : Sr2lakLay) (kB : ℕ) : 5 + sr2lnkrexDep (sr2lakptYbE lay kB) ≤ 60 := by
  have := sr2lakptKy_lnC_dep lay.tys 9 12 lay.nTy 0
  suffices h : sr2lnkrexDep (sr2lakptYbE lay kB) ≤ 55 by omega
  simp only [sr2lakptYbE, sr2lnkrexmLmd, sr2lnkrexmLdiv, sr2lnkrexDep, ← max_add_add_right, max_le_iff, Nat.reduceAdd, Nat.reduceLeDiff, and_true, true_and]
  all_goals first | decide | omega  -- closed atoms by evaluation (CONSOL)

/-- Time of the YB expression. -/
def sr2lakptYbT (lay : Sr2lakLay) : ℕ := sr2lakptKyBT lay + 600


section Val

variable {lay : Sr2lakLay} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem sr2lakptYb_val {kB nc OUT CTX β l₁ l₂ n2 LAY CB c : ℕ} (hβ : β < lay.nB)
    (hC0 : ν CTX = (l₁ : ℤ)) (hC1 : ν (CTX + 1) = (l₂ : ℤ)) (hC18 : ν (CTX + 18) = (n2 : ℤ))
    (hC2 : ν (CTX + 2) = (LAY : ℤ)) (hCB : ν (CTX + kB) = (CB : ℤ))
    (hcb : ν (CB + (l₁ * n2 + l₂)) = (c : ℤ)) (hc : c < (2 ^ 17) ^ lay.mO)
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB)
    (hCP : CTX + 40 ≤ PB) (hkB : kB < 40) (hCBP : CB + (l₁ * n2 + l₂) < PB)
    (hPS : PB ≤ S) (hl1 : l₁ ≤ S) (hn2 : n2 ≤ S) (hl : l₁ * n2 + l₂ ≤ S)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hW : ((S + sr2lakptKyW lay : ℕ) : ℤ) ≤ W) (hn : nc ≤ S) (hO : OUT ≤ S) :
    Sr2lnkrexG W S PB D ν (sr2lakptYbE lay kB) [nc, OUT, PB, CTX, β]
      (sr2lakptNmB (sr2lakptDec lay.mO c) β) (sr2lakptYbT lay) := by
  have hcX : c < 2 ^ (17 * lay.mO) := by rw [pow_mul]; exact hc
  have hWn : ∀ x : ℕ, x ≤ S + sr2lakptKyW lay → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hKW : 2 * sr2lakptKyK lay + 64 * 2 ^ (17 * lay.mO) + 64 = sr2lakptKyW lay := rfl
  have hTK : lay.nTy + 1 ≤ sr2lakptKyK lay := by unfold sr2lakptKyK; omega
  have hle := sr2lakptKy_off_le hβ
  have hmX : 17 * lay.mO < 2 ^ (17 * lay.mO) := Nat.lt_two_pow_self
  have hPX : 2 ^ (17 * lay.off (·.nO) β) ≤ 2 ^ (17 * lay.mO) := sr2lakptKy_pow_le (by omega)
  have hQX : 2 ^ (17 * (lay.ty β).nO) ≤ 2 ^ (17 * lay.mO) := sr2lakptKy_pow_le (by omega)
  have hP0 : 1 ≤ 2 ^ (17 * lay.off (·.nO) β) := Nat.one_le_two_pow
  have hQ0 : 1 ≤ 2 ^ (17 * (lay.ty β).nO) := Nat.one_le_two_pow
  have hTy := hty β hβ
  have e0 : [nc, OUT, PB, CTX, β].getD 3 0 = CTX := rfl
  -- level 5: the row
  have G1 := Sr2lnkrexG.ldv (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [nc, OUT, PB, CTX, β]) (k := 3) (by simp) e0 (hWn _ (by omega))) (by omega)
    (Or.inl (by omega)) hC0 (hWn _ (by omega))
  have G2 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := [nc, OUT, PB, CTX, β]) (k := 3) (by simp) e0 (hWn _ (by omega)))
    (Sr2lnkrexG.c (hWn 18 (by omega))) (hWn _ (by omega))) (by omega) (Or.inl (by omega)) hC18
    (hWn n2 (by omega))
  have G3 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := [nc, OUT, PB, CTX, β]) (k := 3) (by simp) e0 (hWn _ (by omega)))
    (Sr2lnkrexG.c (hWn 1 (by omega))) (hWn _ (by omega))) (by omega) (Or.inl (by omega)) hC1
    (hWn _ (by omega))
  have Grow := Sr2lnkrexG.add (Sr2lnkrexG.mul G1 G2 (hWn _ (by omega))) G3 (hWn _ (by omega))
  -- level 6: LAY; level 7: the code
  have GLy := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := [nc, OUT, PB, CTX, β] ++ [l₁ * n2 + l₂]) (k := 3) (y := CTX) (by simp) rfl
    (hWn _ (by omega))) (Sr2lnkrexG.c (hWn 2 (by omega))) (hWn _ (by omega))) (by omega)
    (Or.inl (by omega)) hC2 (hWn _ (by omega))
  have GBp := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB)
    (D := D) (ν := ν) (env := [nc, OUT, PB, CTX, β] ++ [l₁ * n2 + l₂] ++ [LAY]) (k := 3)
    (y := CTX) (by simp) rfl (hWn _ (by omega))) (Sr2lnkrexG.c (hWn kB (by omega)))
    (hWn _ (by omega))) (by omega) (Or.inl (by omega)) hCB (hWn _ (by omega))
  have Gc := Sr2lnkrexG.ldv (Sr2lnkrexG.add GBp (Sr2lnkrexG.vat (k := 5) (y := l₁ * n2 + l₂)
    (by simp) rfl (hWn _ (by omega))) (hWn _ (by omega))) (by omega) (Or.inl hCBP) hcb
    (hWn _ (by omega))
  -- level 8: the block record
  have G8 := Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [nc, OUT, PB, CTX, β] ++ [l₁ * n2 + l₂] ++ [LAY] ++ [c]) (k := 6) (y := LAY) (by simp)
    rfl (hWn _ (by omega))) (Sr2lnkrexG.add (Sr2lnkrexG.c (hWn 28 (by omega)))
      (Sr2lnkrexG.mul (Sr2lnkrexG.c (hWn 18 (by omega)))
        (Sr2lnkrexG.vat (k := 4) (y := β) (by simp) rfl (hWn _ (by omega)))
        (hWn _ (by omega))) (hWn _ (by omega))) (hWn _ (by omega))
  have rT : ν (LAY + (28 + 18 * β)) = (lay.blkTy β : ℤ) := by
    have := sr2lakqk_seg_blk hlay hβ (e := 0) (by norm_num)
    simp only [Nat.add_zero] at this; rw [this]; rfl
  have rO : ν (LAY + (28 + 18 * β) + 2) = (lay.off (·.nO) β : ℤ) := by
    rw [show LAY + (28 + 18 * β) + 2 = LAY + (28 + 18 * β + 2) by omega,
      sr2lakqk_seg_blk hlay hβ (by norm_num)]; rfl
  have G9 := Sr2lnkrexG.ldv (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [nc, OUT, PB, CTX, β] ++ [l₁ * n2 + l₂] ++ [LAY] ++ [c] ++ [LAY + (28 + 18 * β)])
    (k := 8) (y := LAY + (28 + 18 * β)) (by simp) rfl (hWn _ (by omega))) (by omega)
    (Or.inl (by omega)) rT (hWn _ (by omega))
  have G10 := Sr2lnkrexG.pow2 (Sr2lnkrexG.mul (Sr2lnkrexG.c (hWn 17 (by omega)))
    (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
      (ν := ν) (env := [nc, OUT, PB, CTX, β] ++ [l₁ * n2 + l₂] ++ [LAY] ++ [c] ++
        [LAY + (28 + 18 * β)] ++ [lay.blkTy β])
      (k := 8) (y := LAY + (28 + 18 * β)) (by simp) rfl (hWn _ (by omega)))
      (Sr2lnkrexG.c (hWn 2 (by omega))) (hWn _ (by omega)))
      (by omega) (Or.inl (by omega)) rO (hWn _ (by omega))) (hWn _ (by omega)))
      (hWn _ (by omega))
  have Gtb := Sr2lnkrexG.tab (l := sr2lakptTab lay (·.nO)) (Sr2lnkrexG.vat (W := W) (S := S)
      (PB := PB) (D := D) (ν := ν) (env := [nc, OUT, PB, CTX, β] ++ [l₁ * n2 + l₂] ++ [LAY] ++ [c] ++
        [LAY + (28 + 18 * β)] ++ [lay.blkTy β] ++ [2 ^ (17 * lay.off (·.nO) β)]) (k := 9)
      (y := lay.blkTy β) (by simp) rfl (hWn _ (by omega)))
    (fun y hy => by
      unfold sr2lakptTab at hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      exact hWn _ (by have := sr2lakptKy_K lay (List.mem_range.1 hj); dsimp only; omega))
    (by rw [sr2lakpt_tab_len]; exact hWn _ (by omega))
  rw [sr2lakpt_tab_get lay _ hTy] at Gtb
  have hnOK : (lay.ty β).nO ≤ sr2lakptKyK lay := sr2lakptKy_K lay hTy
  have G11 := Sr2lnkrexG.pow2 (Sr2lnkrexG.mul (Sr2lnkrexG.c (hWn 17 (by omega))) Gtb
    (hWn _ (by show 17 * (lay.ty β).nO ≤ _; omega))) (hWn _ (by
      show 2 ^ (17 * (lay.ty β).nO) + 17 * (lay.ty β).nO + 1 ≤ _; omega))
  have Gd := Sr2lnkrexG.ldiv (ℓ := 12) (env := [nc, OUT, PB, CTX, β] ++ [l₁ * n2 + l₂] ++ [LAY] ++
      [c] ++ [LAY + (28 + 18 * β)] ++ [lay.blkTy β] ++ [2 ^ (17 * lay.off (·.nO) β)] ++
      [2 ^ (17 * (lay.ty β).nO)])
    (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (by simp)
    (Sr2lnkrexG.vat (k := 7) (y := c) (by simp) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 10) (y := 2 ^ (17 * lay.off (·.nO) β)) (by simp) rfl
      (hWn _ (by omega))) hP0 (hWn _ (by omega))
  have hcP : c / 2 ^ (17 * lay.off (·.nO) β) ≤ c := Nat.div_le_self _ _
  have Gm := Sr2lnkrexG.lmd (ℓ := 12) (by simp) Gd (Sr2lnkrexG.vat (k := 11)
    (y := 2 ^ (17 * (lay.ty β).nO)) (by simp) rfl (hWn _ (by omega))) hQ0
    (hWn _ (by omega))
  have hxQ : c / 2 ^ (17 * lay.off (·.nO) β) % 2 ^ (17 * (lay.ty β).nO) <
      2 ^ (17 * (lay.ty β).nO) := Nat.mod_lt _ (by omega)
  have Gn := sr2lakptKy_lnC (W := W) (S := S) (PB := PB) (D := D) (ν := ν) lay.tys (a := 9)
    (b := 12) (env := [nc, OUT, PB, CTX, β] ++ [l₁ * n2 + l₂] ++ [LAY] ++ [c] ++
      [LAY + (28 + 18 * β)] ++ [lay.blkTy β] ++ [2 ^ (17 * lay.off (·.nO) β)] ++
      [2 ^ (17 * (lay.ty β).nO)] ++
      [c / 2 ^ (17 * lay.off (·.nO) β) % 2 ^ (17 * (lay.ty β).nO)])
    (t := lay.blkTy β) (x := c / 2 ^ (17 * lay.off (·.nO) β) % 2 ^ (17 * (lay.ty β).nO))
    (M := sr2lakptLnK lay.nTy lay.tys) (by simp) rfl (by simp) rfl hxQ
    (hWn _ (by show 2 ^ (17 * (lay.ty β).nO) + lay.blkTy β + _ ≤ _; omega)) lay.nTy 0
    (by omega) (by omega) (fun i _ hi => sr2lakptKy_lnK_ge lay.tys (by omega))
  have hnm := sr2lakptKy_nmB hβ hc
  have hty' : lay.tys (lay.blkTy β) = lay.ty β := rfl
  rw [hty', ← hnm] at Gn
  have G := Sr2lnkrexG.lett Grow (Sr2lnkrexG.lett GLy (Sr2lnkrexG.lett Gc (Sr2lnkrexG.lett G8
    (Sr2lnkrexG.lett G9 (Sr2lnkrexG.lett G10 (Sr2lnkrexG.lett G11 (Sr2lnkrexG.lett Gm Gn)))))))
  refine G.mono ?_
  have hL1 : sr2lnkrexmLdT c (2 ^ (17 * lay.off (·.nO) β)) ≤ sr2lakptKyL lay :=
    sr2lnkrexm_ldT_mono hcX.le hPX
  have hL2 : sr2lnkrexmLdT (c / 2 ^ (17 * lay.off (·.nO) β)) (2 ^ (17 * (lay.ty β).nO)) ≤
      sr2lakptKyL lay := sr2lnkrexm_ldT_mono (by omega) hQX
  rw [sr2lakpt_tab_len]
  unfold sr2lakptYbT sr2lakptKyBT
  have : (lay.tys (lay.blkTy β)).nO = (lay.ty β).nO := rfl
  omega

/-- **The YB fill.** `YB[(l₁·n2 + l₂)·nB + β] = NmB (Dec mO (cb (l₁·n2 + l₂))) β`. -/
theorem sr2lakptYb_fill {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d : ℕ} {kB : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptYbE lay kB)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {n1 n2 TAB PB CTX CB LAY : ℕ} {cb : ℕ → ℕ}
    (hkB : 2 ≤ kB) (hkB' : kB < 40)
    (hC18 : μ (CTX + 18) = (n2 : ℤ)) (hC2 : μ (CTX + 2) = (LAY : ℤ)) (hCB : μ (CTX + kB) = (CB : ℤ))
    (hcb : ∀ r < n1 * n2, μ (CB + r) = (cb r : ℤ)) (hcbl : ∀ r < n1 * n2, cb r < (2 ^ 17) ^ lay.mO)
    (hlay : Seg μ LAY (sr2lakqLay lay))
    (hout : ∀ a, (CTX + 2 ≤ a ∧ a < CTX + 40) ∨ (CB ≤ a ∧ a < CB + n1 * n2) ∨
      (LAY ≤ a ∧ a < LAY + (28 + 18 * lay.nB)) → Sr2lakptPfOut CTX TAB (n1 * n2 * lay.nB) PB a)
    (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hCBP : CB + n1 * n2 ≤ PB)
    (hCT : CTX + 2 ≤ TAB ∨ TAB + n1 * n2 * lay.nB ≤ CTX) (hCS2 : CTX + 40 ≤ PB)
    (hTP : TAB + n1 * n2 * lay.nB ≤ PB) (hsp : PB + 60 ≤ lim.space) (hnn : n1 * n2 ≤ lim.space)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hW : ((lim.space + sr2lakptKyW lay : ℕ) : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P p d [(n1 : ℤ), (n2 : ℤ), (lay.nB : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T n1 n2 lay.nB (sr2lakptYbT lay)) fun res μ' => res = 0 ∧
      (∀ l₁ < n1, ∀ l₂ < n2, ∀ β < lay.nB, μ' (TAB + (l₁ * n2 + l₂) * lay.nB + β) =
        (sr2lakptNmB (sr2lakptDec lay.mO (cb (l₁ * n2 + l₂))) β : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX TAB (n1 * n2 * lay.nB) PB a → μ' a = μ a := by
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show lim.space ≤ lim.space + sr2lakptKyW lay by omega)) hW
  refine sr2lakptPf_meets (μ := μ) (D := 60) hp hX hE hdiv hpow hlog hCT (by omega) hTP
    (sr2lakptYb_dep lay kB) hsp hnn hsw hd fun l₁ hl₁ l₂ hl₂ β hβ ν hag hν0 hν1 => ?_
  have hr : l₁ * n2 + l₂ < n1 * n2 := by have := sr2lvkdsl_mul n2 hl₁; omega
  have hrn : (l₁ * n2 + l₂) * lay.nB + lay.nB ≤ n1 * n2 * lay.nB := sr2lvkdsl_mul lay.nB hr
  have hn2 : n2 ≤ n1 * n2 := Nat.le_mul_of_pos_left _ (by omega)
  have hn1 : n1 ≤ n1 * n2 := Nat.le_mul_of_pos_right _ (by omega)
  have hlayν : Seg ν LAY (sr2lakqLay lay) := fun i hi => by
    have : i < 28 + 18 * lay.nB := by rwa [sr2lakqk_lay_len] at hi
    rw [hag (LAY + i) (hout _ (Or.inr (Or.inr ⟨by omega, by omega⟩)))]; exact hlay i hi
  exact sr2lakptYb_val (S := lim.space) (PB := PB) (ν := ν) hβ hν0 hν1
    (by rw [hag (CTX + 18) (hout _ (Or.inl ⟨by omega, by omega⟩)), hC18])
    (by rw [hag (CTX + 2) (hout _ (Or.inl ⟨by omega, by omega⟩)), hC2])
    (by rw [hag (CTX + kB) (hout _ (Or.inl ⟨by omega, by omega⟩)), hCB])
    (by rw [hag (CB + (l₁ * n2 + l₂)) (hout _ (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
        exact hcb _ hr)
    (hcbl _ hr) hlayν hLP hCS2 hkB' (by omega) (by omega) (by omega) (by omega) (by omega) hty hW
    (by omega) (by omega)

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
# W16(a) affine kind RAM, point data: the per-point procedure `X.cP` (definitions) (`ModSr2LayAffineKindRamFrPtsPtT`)

Prefix `sr2lakptPT`.  Definitions only: cells, addresses, code, top body.

**Cells** (`CTX + k`): `21 USN, 22 UC, 23 CXP, 24 CAC, 25 VSN, 26 WSN, 27 WC, 28 CKP, 29 CBC` (table pointers),
`30 E, 31 Wd, 32 R` (Bn constants), `33 mF, 34 mO, 35 dX, 36 dZ`.

**Code** `sr2lakptPTCode T b` (54 bodies): `0` top; fill `k` (`0 ≤ k < 15`) at `b + 1 + 3k` (rf2), `+1` (rfx), `+2` (expr):
USN, UC, CXP, CAC, V0N, VIS, WSN, WC, CKP, CBC, YB, KB, OUTER, RPRE, MPRE; `46` SH; `47` srcW; `48` tgtW; `49` RA;
`50` RKr; `51` div; `52` pow2; `53` log2.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Expressions of the fills, in order (depend on the types only). -/
def sr2lakptPTExprs (T : Sr2lakLay) : List Sr2lnkrexE :=
  [sr2lakptUE T, sr2lakptCdE 21 33, sr2lakptGaE 9 22, sr2lakptGaE 8 22, sr2lakptP1E T,
    sr2lakptP3E T, sr2lakptWsE 23 25 35, sr2lakptCdE 26 34, sr2lakptGaE 12 27, sr2lakptGaE 11 27,
    sr2lakptYbE T 29, sr2lakptKbE T 23, sr2lakptBnE 1 30 18 31 32 10 24,
    sr2lakptBnE 0 30 17 31 32 13 29, sr2lakptPME T 23]

/-- The three bodies of fill `k`. -/
def sr2lakptPTFill (b k : ℕ) (e : Sr2lnkrexE) : List Stmt :=
  [sr2lkrf2Body (b + 2 + 3 * k), sr2lakrfxBody (b + 3 + 3 * k),
    sr2lnkrexBody 5 2 (b + 51) (b + 52) (b + 53) e]

/-- The top body (args `[numR, nP, numJ, CTX]`). -/
def sr2lakptPTTop (b : ℕ) : Stmt :=
  .set 4 (M (v 3 +' k 20)) ;;
  .set 5 (M (v 3 +' k 2)) ;;
  .set 6 (M (v 5 +' k 8)) ;;
  .set 7 (M (v 5 +' k 9)) ;;
  .set 8 (M (v 5 +' k 1)) ;;
  .set 9 (M (v 5 +' k 2)) ;;
  .set 10 (M (v 5 +' k 0)) ;;
  .set 11 (v 0 *' v 1) ;;
  .set 12 (M (v 3 +' k 16)) ;;
  .set 13 (v 4 +' v 11 *' v 6) ;;
  .set 14 (v 13 +' v 11) ;;
  .set 15 (v 14 +' v 11) ;;
  .set 16 (v 15 +' v 11 *' v 7) ;;
  .set 17 (v 16 +' v 11 *' v 7) ;;
  .set 18 (v 17 +' v 11 *' v 7) ;;
  .set 19 (v 18 +' v 11 *' v 7) ;;
  .set 20 (v 19 +' v 11) ;;
  .set 21 (v 20 +' v 11) ;;
  .set 22 (v 12 +' k 3) ;;
  .set 23 (v 22 +' v 11) ;;
  .set 24 (v 23 +' v 11) ;;
  .set 25 (v 24 +' v 0 *' v 2) ;;
  .set 26 (v 25 +' v 11 *' v 10) ;;
  .set 27 (v 26 +' v 11 *' v 10) ;;
  .set 28 (v 27 +' v 11 *' v 8) ;;
  .store (v 3 +' k 21) (v 4) ;;
  .store (v 3 +' k 22) (v 13) ;;
  .store (v 3 +' k 23) (v 27) ;;
  .store (v 3 +' k 24) (v 14) ;;
  .store (v 3 +' k 25) (v 17) ;;
  .store (v 3 +' k 26) (v 18) ;;
  .store (v 3 +' k 27) (v 19) ;;
  .store (v 3 +' k 28) (v 28) ;;
  .store (v 3 +' k 29) (v 20) ;;
  .store (v 3 +' k 33) (v 6) ;;
  .store (v 3 +' k 34) (v 7) ;;
  .store (v 3 +' k 35) (v 8) ;;
  .store (v 3 +' k 36) (v 9) ;;
  .store (v 3 +' k 37) (v 15) ;;
  .store (v 3 +' k 38) (v 16) ;;
  .store (v 3 +' k 39) (v 21) ;;
  .call (b + 1) [v 0, v 1, v 6, v 4, v 21, v 3] 29 ;;
  .call (b + 4) [v 0, v 1, k 1, v 13, v 21, v 3] 29 ;;
  .call (b + 7) [v 0, v 1, v 8, v 27, v 21, v 3] 29 ;;
  .call (b + 10) [v 0, v 1, k 1, v 14, v 21, v 3] 29 ;;
  .call (b + 13) [v 0, v 1, v 7, v 15, v 21, v 3] 29 ;;
  .call (b + 16) [v 0, v 1, v 7, v 16, v 21, v 3] 29 ;;
  .call (b + 46) [v 11 *' v 7, v 15, v 16, M (v 3 +' k 6), v 17] 29 ;;
  .call (b + 19) [v 0, v 1, v 7, v 18, v 21, v 3] 29 ;;
  .call (b + 22) [v 0, v 1, k 1, v 19, v 21, v 3] 29 ;;
  .call (b + 25) [v 0, v 1, v 9, v 28, v 21, v 3] 29 ;;
  .call (b + 28) [v 0, v 1, k 1, v 20, v 21, v 3] 29 ;;
  .call (b + 31) [v 0, v 1, v 10, v 25, v 21, v 3] 29 ;;
  .call (b + 34) [v 0, v 1, v 10, v 26, v 21, v 3] 29 ;;
  .store (v 3 +' k 30) (M (v 5 +' k 21)) ;;
  .call (b + 47) [v 3, v 21] 30 ;;
  .store (v 3 +' k 31) (v 30) ;;
  .call (b + 49) [v 3, v 21] 30 ;;
  .store (v 3 +' k 32) (v 30) ;;
  .call (b + 37) [v 0, v 1, k 1, v 22, v 21, v 3] 29 ;;
  .store (v 3 +' k 30) (M (v 5 +' k 24)) ;;
  .call (b + 48) [v 3, v 21] 30 ;;
  .store (v 3 +' k 31) (v 30) ;;
  .call (b + 50) [v 3, v 21] 30 ;;
  .store (v 3 +' k 32) (v 30) ;;
  .call (b + 40) [v 0, v 1, k 1, v 23, v 21, v 3] 29 ;;
  .call (b + 43) [v 0, v 2, k 1, v 24, v 21, v 3] 29 ;;
  .set 0 (k 0)

/-- **The per-point code** at `b` (54 bodies). -/
def sr2lakptPTCode (T : Sr2lakLay) (b : ℕ) : List Stmt :=
  [sr2lakptPTTop b] ++
  ((sr2lakptPTExprs T).zipIdx.flatMap fun ek => sr2lakptPTFill b ek.2 ek.1) ++
  [sr2lakptShBody, sr2lnkrexBody 2 1 (b + 51) (b + 52) (b + 53) (sr2lakptPCWE 21 22 23 18),
    sr2lnkrexBody 2 1 (b + 51) (b + 52) (b + 53) (sr2lakptPCWE 24 25 26 19),
    sr2lnkrexBody 2 1 (b + 51) (b + 52) (b + 53) sr2lakptPCRE,
    sr2lnkrexBody 2 1 (b + 51) (b + 52) (b + 53) (sr2lakptPKRkE T.tys T.nTy),
    srDivNatBody, paPow2Body, srLog2Body]

theorem sr2lakptPTCode_len (T : Sr2lakLay) (b : ℕ) : (sr2lakptPTCode T b).length = 54 := by
  simp [sr2lakptPTCode, sr2lakptPTExprs, sr2lakptPTFill]


/-! ## Value bound, scratch, word, time -/

/-- **The layout-only constant `Xc`**: bounds every layout quantity the fills' time depends on
(the time of the fills is polynomial in `Xc` and polylogarithmic in `B`). -/
def sr2lakptPTXc (lay : Sr2lakLay) : ℕ :=
  1000 + lay.AP + lay.TP + sr2lagND lay + lay.nB + lay.mO + lay.mF + sr2lakptUK lay + sr2lakptP0K lay +
    sr2lakptP1TK lay + sr2lakptP3K lay + sr2lakptKbCapT lay + sr2lakptPMK lay + sr2lagRad lay + (lay.US + lay.OS + lay.FS) + (lay.UT + lay.OT + lay.FT)

/-- **The `P3` time constant**: `Xc` plus the label ranges (the `P3` procedure divides by values `≤ labS`, `labT`,
so its time is linear in these; this is only used on the `numR · nP` side, which has slack). -/
def sr2lakptPTXp (lay : Sr2lakLay) : ℕ := sr2lakptPTXc lay + lay.labS + lay.labT + lay.labS * lay.labT

/-- **The polylog `Xc` without `ND`** (used only in the `numR · numJ` piece `PMT`: the `PM` fill needs no `ND ≤ Xc`). -/
def sr2lakptPTXm (lay : Sr2lakLay) : ℕ :=
  1000 + lay.AP + lay.TP + lay.nB + lay.mO + lay.mF + sr2lakptUK lay + sr2lakptP0K lay +
    sr2lakptP1TK lay + sr2lakptP3K lay + sr2lakptKbCapT lay + sr2lakptPMK lay + sr2lagRad lay + (lay.US + lay.OS + lay.FS) + (lay.UT + lay.OT + lay.FT)

theorem sr2lakptPTXm_def (lay : Sr2lakLay) : sr2lakptPTXm lay =
  1000 + lay.AP + lay.TP + lay.nB + lay.mO + lay.mF + sr2lakptUK lay + sr2lakptP0K lay +
    sr2lakptP1TK lay + sr2lakptP3K lay + sr2lakptKbCapT lay + sr2lakptPMK lay + sr2lagRad lay + (lay.US + lay.OS + lay.FS) + (lay.UT + lay.OT + lay.FT) := rfl

theorem sr2lakptPTXp_def (lay : Sr2lakLay) :
    sr2lakptPTXp lay = sr2lakptPTXc lay + lay.labS + lay.labT + lay.labS * lay.labT := rfl

/-- **The value bound `B`** of the fills: depends on `(numR, nP, numJ, lay)` only (never on the space). -/
def sr2lakptPTB (numR nP numJ : ℕ) (lay : Sr2lakLay) : ℕ :=
  sr2lakptPTXc lay + 1000 + numR + nP + numJ + numR * nP + numR * numJ + sr2lakptUK lay + sr2lakptP3K lay +
    sr2lakptKbCap lay + sr2lakptPMK lay + sr2lagND lay + lay.nB + lay.mO + lay.mF + lay.labS +
    lay.labT + lay.labS * lay.labT + sr2lagRad lay + (lay.US + lay.OS + lay.FS) +
    (lay.UT + lay.OT + lay.FT) + 2 ^ lay.US + 2 ^ lay.UT + lay.srcW + lay.tgtW +
    2 ^ (17 * lay.mF) + 2 ^ (17 * lay.mO) + sr2lagRKr lay +
    (2 ^ lay.US + 1) * (nP + 1) * (2 ^ (17 * lay.mF) + 1) +
    (2 ^ lay.UT + 1) * (numR + 1) * (sr2lagRKr lay + 2 ^ (17 * lay.mO) + 1) + (numJ + 1) * sr2lakptPMQ lay

theorem sr2lakptPTXc_def (lay : Sr2lakLay) : sr2lakptPTXc lay = 1000 + lay.AP + lay.TP + sr2lagND lay + lay.nB + lay.mO + lay.mF + sr2lakptUK lay + sr2lakptP0K lay +
    sr2lakptP1TK lay + sr2lakptP3K lay + sr2lakptKbCapT lay + sr2lakptPMK lay + sr2lagRad lay + (lay.US + lay.OS + lay.FS) + (lay.UT + lay.OT + lay.FT) := rfl

theorem sr2lakptPTXc_le_B (numR nP numJ : ℕ) (lay : Sr2lakLay) :
    sr2lakptPTXc lay ≤ sr2lakptPTB numR nP numJ lay := by
  unfold sr2lakptPTB
  have := Nat.zero_le (2 ^ lay.US + 2 ^ lay.UT + lay.srcW + lay.tgtW + 2 ^ (17 * lay.mF) +
    2 ^ (17 * lay.mO) + sr2lagRKr lay + (2 ^ lay.US + 1) * (nP + 1) * (2 ^ (17 * lay.mF) + 1) +
    (2 ^ lay.UT + 1) * (numR + 1) * (sr2lagRKr lay + 2 ^ (17 * lay.mO) + 1) + (numJ + 1) * sr2lakptPMQ lay)
  omega

theorem sr2lakptPTXm_le_Xc (lay : Sr2lakLay) : sr2lakptPTXm lay ≤ sr2lakptPTXc lay := by
  rw [sr2lakptPTXm_def, sr2lakptPTXc_def]; omega

theorem sr2lakptPTXm_le_B (numR nP numJ : ℕ) (lay : Sr2lakLay) :
    sr2lakptPTXm lay ≤ sr2lakptPTB numR nP numJ lay :=
  (sr2lakptPTXm_le_Xc lay).trans (sr2lakptPTXc_le_B numR nP numJ lay)

theorem sr2lakptPTXp_le_B (numR nP numJ : ℕ) (lay : Sr2lakLay) :
    sr2lakptPTXp lay ≤ sr2lakptPTB numR nP numJ lay := by
  unfold sr2lakptPTB sr2lakptPTXp
  have := Nat.zero_le (2 ^ lay.US + 2 ^ lay.UT + lay.srcW + lay.tgtW + 2 ^ (17 * lay.mF) +
    2 ^ (17 * lay.mO) + sr2lagRKr lay + (2 ^ lay.US + 1) * (nP + 1) * (2 ^ (17 * lay.mF) + 1) +
    (2 ^ lay.UT + 1) * (numR + 1) * (sr2lagRKr lay + 2 ^ (17 * lay.mO) + 1) + (numJ + 1) * sr2lakptPMQ lay)
  have := sr2lakptPTXc_def lay
  omega

/-- The scratch tables above `SC`: `USN, UC, CAC, V0N, VIS, VSN, WSN, WC, CBC`. -/
def sr2lakptPTTabs (numR nP : ℕ) (lay : Sr2lakLay) : ℕ :=
  numR * nP * lay.mF + numR * nP + numR * nP + numR * nP * lay.mO + numR * nP * lay.mO +
    numR * nP * lay.mO + numR * nP * lay.mO + numR * nP + numR * nP

/-- **Scratch** (cells from `SC`). -/
def sr2lakptPTDP (numR nP numJ : ℕ) (lay : Sr2lakLay) : ℕ :=
  sr2lakptPTTabs numR nP lay + sr2lakptPTB numR nP numJ lay + 200

/-- **Word bound** beyond the space (sum of the words of the stages). -/
def sr2lakptPTWP (numR nP numJ : ℕ) (lay : Sr2lakLay) : ℕ :=
  let B := sr2lakptPTB numR nP numJ lay
  8 * (64 * B + 2 ^ 18 + 1000) + sr2lakptUK lay + sr2lakptP0K lay + sr2lakptP3K lay +
    2 ^ (17 * lay.mF) * 4 + 2 ^ (17 * lay.mO) * 4 + 1000 +
    2 ^ (17 * lay.mF) * lay.dX + 2 ^ (17 * lay.mO) * lay.dZ + 2 ^ (17 * lay.mF) + 2 ^ (17 * lay.mO) +
    4096 * lay.dX + 2 ^ 22 + sr2lakptKyW lay + sr2lakptPMK lay +
    sr2lakptPCK lay.US lay.OS lay.FS lay.labS + sr2lakptPCK lay.UT lay.OT lay.FT lay.labT +
    sr2lakptPCRK lay.mF (2 ^ (17 * lay.mF)) + sr2lakptPKW lay

/-- **Time** of the per-point procedure. -/
def sr2lakptPTTP (numR nP numJ : ℕ) (lay : Sr2lakLay) : ℕ :=
  let B := sr2lakptPTB numR nP numJ lay
  sr2lkrf2T numR nP lay.mF (sr2lakptUT lay B) + sr2lkrf2T numR nP 1 (sr2lakptCdT lay.mF) +
    sr2lkrf2T numR nP lay.dX sr2lakptGaT + sr2lkrf2T numR nP 1 sr2lakptGaT +
    sr2lkrf2T numR nP lay.mO (sr2lakptP1T lay (sr2lakptPTXc lay) B) + sr2lkrf2T numR nP lay.mO (sr2lakptP3T lay (sr2lakptPTXp lay) B) +
    sr2lakptShT (numR * nP * lay.mO) + sr2lkrf2T numR nP lay.mO (sr2lakptWsT lay.dX) +
    sr2lkrf2T numR nP 1 (sr2lakptCdT lay.mO) + sr2lkrf2T numR nP lay.dZ sr2lakptGaT +
    sr2lkrf2T numR nP 1 sr2lakptGaT + sr2lkrf2T numR nP lay.nB (sr2lakptYbT lay) +
    sr2lkrf2T numR nP lay.nB (sr2lakptKbETX lay (sr2lakptPTXc lay) B) + sr2lkrf2T numR nP 1 (sr2lakptBnT B lay.US) +
    sr2lkrf2T numR nP 1 (sr2lakptBnT B lay.UT) + sr2lkrf2T numR numJ 1 (sr2lakptPMT lay (sr2lakptPTXm lay) B) +
    sr2lakptPCTM lay.US lay.OS lay.FS + sr2lakptPCTM lay.UT lay.OT lay.FT +
    sr2lakptPCRTM lay.mF + sr2lakptPKTM lay + 5000


/-- Basic lower bounds of `B` (the pow atoms need positivity for `omega`). -/
theorem sr2lakptPTB_ge (numR nP numJ : ℕ) (lay : Sr2lakLay) :
    1000 + numR + nP + numJ + numR * nP + numR * numJ + sr2lakptUK lay + sr2lakptP3K lay +
    sr2lakptKbCap lay + sr2lakptPMK lay + sr2lagND lay + lay.nB + lay.mO + lay.mF + lay.labS +
    lay.labT + lay.labS * lay.labT + sr2lagRad lay + (lay.US + lay.OS + lay.FS) +
    (lay.UT + lay.OT + lay.FT) ≤ sr2lakptPTB numR nP numJ lay := by
  unfold sr2lakptPTB
  have := Nat.zero_le (2 ^ lay.US + 2 ^ lay.UT + lay.srcW + lay.tgtW + 2 ^ (17 * lay.mF) +
    2 ^ (17 * lay.mO) + sr2lagRKr lay + (2 ^ lay.US + 1) * (nP + 1) * (2 ^ (17 * lay.mF) + 1) +
    (2 ^ lay.UT + 1) * (numR + 1) * (sr2lagRKr lay + 2 ^ (17 * lay.mO) + 1) + (numJ + 1) * sr2lakptPMQ lay)
  omega


/-- The value constants inside `B`: the powers of the exponents and the key cap. -/
theorem sr2lakptPTB_pw (numR nP numJ : ℕ) (lay : Sr2lakLay) :
    2 ^ lay.US + 2 ^ lay.UT + (lay.US + lay.OS + lay.FS) + (lay.UT + lay.OT + lay.FT) +
      sr2lakptKbCap lay + sr2lakptPMK lay ≤ sr2lakptPTB numR nP numJ lay := by
  unfold sr2lakptPTB
  have := Nat.zero_le (lay.srcW + lay.tgtW + 2 ^ (17 * lay.mF) +
    2 ^ (17 * lay.mO) + sr2lagRKr lay + (2 ^ lay.US + 1) * (nP + 1) * (2 ^ (17 * lay.mF) + 1) +
    (2 ^ lay.UT + 1) * (numR + 1) * (sr2lagRKr lay + 2 ^ (17 * lay.mO) + 1) + (numJ + 1) * sr2lakptPMQ lay)
  omega

/-- Lower bound of the word: the common stage sum. -/
theorem sr2lakptPTWP_ge (numR nP numJ : ℕ) (lay : Sr2lakLay) :
    64 * sr2lakptPTB numR nP numJ lay + 2 ^ 18 + sr2lakptUK lay + 1000 ≤
      sr2lakptPTWP numR nP numJ lay := by
  unfold sr2lakptPTWP
  have h1 := Nat.zero_le (2 ^ (17 * lay.mF))
  have h2 := Nat.zero_le (2 ^ (17 * lay.mO))
  have h3 := Nat.zero_le (2 ^ (17 * lay.mF) * lay.dX)
  have h4 := Nat.zero_le (2 ^ (17 * lay.mO) * lay.dZ)
  have h5 := Nat.zero_le (4096 * lay.dX)
  simp only []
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
# W16(a) affine kind RAM, point data: environment and stage wrappers (`ModSr2LayAffineKindRamFrPtsPtT1`)

Prefix `sr2lakptPT`.

* the scratch addresses `sr2lakptPTa*` (above `SC`),
* the environment `Sr2lakptPTEnv`: everything a stage needs (record and tables `Sr2lakptTabs`, cells 21..39
  with the pointers and constants, `Std`, scratch and word bounds), shared by all stage wrappers,
* wrappers `sr2lakptPT_<fill>` instantiating the fills with the environment's facts.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Addresses -/

section Addr

variable (SC numR nP : ℕ) (lay : Sr2lakLay)

def sr2lakptPTaUC : ℕ := SC + numR * nP * lay.mF
def sr2lakptPTaCAC : ℕ := sr2lakptPTaUC SC numR nP lay + numR * nP
def sr2lakptPTaV0 : ℕ := sr2lakptPTaCAC SC numR nP lay + numR * nP
def sr2lakptPTaVIS : ℕ := sr2lakptPTaV0 SC numR nP lay + numR * nP * lay.mO
def sr2lakptPTaVSN : ℕ := sr2lakptPTaVIS SC numR nP lay + numR * nP * lay.mO
def sr2lakptPTaWSN : ℕ := sr2lakptPTaVSN SC numR nP lay + numR * nP * lay.mO
def sr2lakptPTaWC : ℕ := sr2lakptPTaWSN SC numR nP lay + numR * nP * lay.mO
def sr2lakptPTaCBC : ℕ := sr2lakptPTaWC SC numR nP lay + numR * nP
def sr2lakptPTaPB : ℕ := sr2lakptPTaCBC SC numR nP lay + numR * nP

theorem sr2lakptPTaPB_eq : sr2lakptPTaPB SC numR nP lay = SC + sr2lakptPTTabs numR nP lay := by
  unfold sr2lakptPTaPB sr2lakptPTaCBC sr2lakptPTaWC sr2lakptPTaWSN sr2lakptPTaVSN sr2lakptPTaVIS
    sr2lakptPTaV0 sr2lakptPTaCAC sr2lakptPTaUC sr2lakptPTTabs
  omega

end Addr

/-! ## 2. The environment -/

/-- **What every stage needs** at the memory `μ`. -/
structure Sr2lakptPTEnv (lim : Limits) (μ : ℕ → ℤ) (CTX : ℕ) (x : Sr2lakptCx) (lay : Sr2lakLay)
    (φ : Sr2lakDig lay) {numJ nP : ℕ} (π : Fin numJ → Fin nP) (numR : ℕ) : Prop where
  tabs : Sr2lakptTabs μ CTX x lay φ π
  hnR : x.numR = numR
  hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy
  hJT : lay.JT ≤ lay.dX + lay.SP
  hstd : Std lim
  hsp : x.SC + sr2lakptPTDP numR nP numJ lay ≤ lim.space
  hword : ((lim.space + sr2lakptPTWP numR nP numJ lay : ℕ) : ℤ) ≤ lim.word
  c21 : μ (CTX + 21) = (x.SC : ℤ)
  c22 : μ (CTX + 22) = (sr2lakptPTaUC x.SC numR nP lay : ℤ)
  c23 : μ (CTX + 23) = (sr2lakptCXP x.O numR nP numJ lay.nB : ℤ)
  c24 : μ (CTX + 24) = (sr2lakptPTaCAC x.SC numR nP lay : ℤ)
  c25 : μ (CTX + 25) = (sr2lakptPTaVSN x.SC numR nP lay : ℤ)
  c26 : μ (CTX + 26) = (sr2lakptPTaWSN x.SC numR nP lay : ℤ)
  c27 : μ (CTX + 27) = (sr2lakptPTaWC x.SC numR nP lay : ℤ)
  c28 : μ (CTX + 28) = (sr2lakptCKP x.O numR nP numJ lay.nB lay.dX : ℤ)
  c29 : μ (CTX + 29) = (sr2lakptPTaCBC x.SC numR nP lay : ℤ)
  c33 : μ (CTX + 33) = (lay.mF : ℤ)
  c34 : μ (CTX + 34) = (lay.mO : ℤ)
  c35 : μ (CTX + 35) = (lay.dX : ℤ)
  c36 : μ (CTX + 36) = (lay.dZ : ℤ)
  c37 : μ (CTX + 37) = (sr2lakptPTaV0 x.SC numR nP lay : ℤ)
  c38 : μ (CTX + 38) = (sr2lakptPTaVIS x.SC numR nP lay : ℤ)
  c39 : μ (CTX + 39) = (sr2lakptPTaPB x.SC numR nP lay : ℤ)


/-! ## 3. Geometry -/

/-- The address facts of the environment, in one place (for `omega`). -/
theorem Sr2lakptPTEnv.geo {lim : Limits} {μ : ℕ → ℤ} {CTX : ℕ} {x : Sr2lakptCx} {lay : Sr2lakLay}
    {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR : ℕ}
    (H : Sr2lakptPTEnv lim μ CTX x lay φ π numR) :
    x.LAY + (28 + 18 * lay.nB) ≤ x.O ∧ x.FR + sr2lagND lay ≤ x.O ∧ x.POOL + numJ ≤ x.O ∧
    x.O + 3 + 2 * (numR * nP) + numR * numJ + 2 * (numR * nP * lay.nB) + numR * nP * lay.dX +
      numR * nP * lay.dZ ≤ CTX ∧
    CTX + 40 ≤ x.SBO ∧ x.SBO + lay.mO ≤ x.SC ∧ CTX + 40 ≤ x.SBF ∧ x.SBF + lay.mF ≤ x.SC ∧
    CTX + 40 ≤ x.SH ∧ x.SH + 17 * 2 ^ 17 ≤ x.SC ∧ CTX + 40 ≤ x.MT ∧ x.MT + x.R ≤ x.SC ∧
    CTX + 40 ≤ x.MINF ∧ x.MINF + 2 ^ (17 * lay.mF) ≤ x.SC ∧
    CTX + 40 ≤ x.ARGF ∧ x.ARGF + 2 ^ (17 * lay.mF) * lay.dX ≤ x.SC ∧
    CTX + 40 ≤ x.RKA ∧ x.RKA + (2 ^ (17 * lay.mF) + 1) ≤ x.SC ∧
    CTX + 40 ≤ x.MINO ∧ x.MINO + 2 ^ (17 * lay.mO) ≤ x.SC ∧
    CTX + 40 ≤ x.ARGO ∧ x.ARGO + 2 ^ (17 * lay.mO) * lay.dZ ≤ x.SC ∧
    CTX + 40 ≤ x.RKB ∧ x.RKB + 2 ^ (17 * lay.mO) ≤ x.SC ∧
    CTX + 40 ≤ x.NFO ∧ x.NFO + lay.mO * lay.dX ≤ x.SC ∧ x.nP = nP ∧ x.numR = numR ∧
    sr2lagRad lay + 289 ≤ x.R := by
  have T := H.tabs
  have h1 := T.hlayB; rw [sr2lakqk_lay_len] at h1
  have h2 := T.ctx; unfold sr2lakptEnd2 sr2lakptEnd at h2
  have hR : sr2lagRad lay + 289 ≤ x.R := T.hR
  obtain ⟨a1, a2⟩ := T.iSBO; obtain ⟨b1, b2⟩ := T.iSBF; obtain ⟨c1, c2⟩ := T.iSH
  obtain ⟨d1, d2⟩ := T.iMT; obtain ⟨e1, e2⟩ := T.iMINF; obtain ⟨f1, f2⟩ := T.iARGF
  obtain ⟨g1, g2⟩ := T.iRKA; obtain ⟨h1', h2'⟩ := T.iMINO; obtain ⟨i1, i2⟩ := T.iARGO
  obtain ⟨j1, j2⟩ := T.iRKB; obtain ⟨k1, k2⟩ := T.iNFO
  unfold sr2lakptCxN at *
  have hnR := H.hnR
  have hnP := T.hnP
  refine ⟨h1, T.hfrB, T.hpoolB, ?_, a1, a2, b1, b2, c1, c2, d1, ?_, e1, e2, f1, f2, g1, g2, h1', h2',
    i1, i2, j1, j2, k1, k2, hnP, hnR, ?_⟩
  · rw [hnR] at h2; omega
  · omega
  · exact hR


/-! ## 4. The wrappers -/

/-- Common numeric facts on the scratch (`PB`, `B`). -/
theorem Sr2lakptPTEnv.scr {lim : Limits} {μ : ℕ → ℤ} {CTX : ℕ} {x : Sr2lakptCx} {lay : Sr2lakLay}
    {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR : ℕ}
    (H : Sr2lakptPTEnv lim μ CTX x lay φ π numR) :
    sr2lakptPTaPB x.SC numR nP lay + 60 ≤ lim.space ∧
    sr2lakptPTB numR nP numJ lay ≤ lim.space ∧ numR * nP ≤ lim.space := by
  have h := H.hsp
  unfold sr2lakptPTDP at h
  rw [sr2lakptPTaPB_eq]
  have : numR * nP ≤ sr2lakptPTB numR nP numJ lay := by have := sr2lakptPTB_ge numR nP numJ lay; omega
  omega

set_option maxHeartbeats 4000000 in
/-- **USN** with the environment. -/
theorem sr2lakptPT_usn {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    {lay : Sr2lakLay} {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR CTX : ℕ}
    {x : Sr2lakptCx} {μ : ℕ → ℤ}
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptUE lay)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (H : Sr2lakptPTEnv lim μ CTX x lay φ π numR) (hd : d + 2 < lim.depth) :
    Meets lim P p d [(numR : ℤ), (nP : ℤ), (lay.mF : ℤ), (x.SC : ℤ),
        (sr2lakptPTaPB x.SC numR nP lay : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T numR nP lay.mF (sr2lakptUT lay (sr2lakptPTB numR nP numJ lay)))
      fun res μ' => res = 0 ∧
      (∀ l₁ < numR, ∀ l₂ < nP, ∀ s (hs : s < lay.mF), μ' (x.SC + (l₁ * nP + l₂) * lay.mF + s) =
        (sr2lakptW (sr2lagU φ l₁ l₂ ⟨s, hs⟩) : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX x.SC (numR * nP * lay.mF) (sr2lakptPTaPB x.SC numR nP lay) a →
        μ' a = μ a := by
  have T := H.tabs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20,
    g21, g22, g23, g24, g25, g26, g27, g28, g29⟩ := H.geo
  obtain ⟨s1, s2, s3⟩ := H.scr
  have hB := H.hword
  have hsw : ((lim.space + 0 : ℕ) : ℤ) ≤ lim.word := by simpa using H.hstd.space_le
  have hPB : sr2lakptPTaPB x.SC numR nP lay = x.SC + sr2lakptPTTabs numR nP lay :=
    sr2lakptPTaPB_eq _ _ _ _
  have hTb : x.SC + numR * nP * lay.mF ≤ sr2lakptPTaPB x.SC numR nP lay := by
    rw [hPB]; unfold sr2lakptPTTabs; omega
  have hBd : 300 ≤ sr2lakptPTB numR nP numJ lay := by have := sr2lakptPTB_ge numR nP numJ lay; omega
  have := sr2lakptU_fill (lay := lay) φ (lim := lim) (P := P) hp hX hE hdiv hpow hlog
    (μ := μ) (n1 := numR) (n2 := nP) (TAB := x.SC) (PB := sr2lakptPTaPB x.SC numR nP lay)
    (CTX := CTX) (LAY := x.LAY) (FR := x.FR) (SBF := x.SBF) (B := sr2lakptPTB numR nP numJ lay)
    T.c2 T.c3 T.c5 T.hlay T.hfr T.sbf H.hty
    (fun a ha => by
      have hF := T.hfrB; have hL := g1
      unfold Sr2lakptPfOut
      rcases ha with ha | ha | ha | ha <;> refine ⟨?_, ?_, ?_⟩ <;> omega)
    (Or.inl (by omega)) (by omega) hTb (by omega) (by omega) (by omega) (by omega) (by omega)
    (by have := sr2lakptPTB_ge numR nP numJ lay; omega) (by have := sr2lakptPTB_ge numR nP numJ lay; omega) (by have := sr2lakptPTB_ge numR nP numJ lay; omega)
    (by have := sr2lakptPTB_ge numR nP numJ lay; omega) (by have := sr2lakptPTB_ge numR nP numJ lay; omega) (by have := sr2lakptPTB_ge numR nP numJ lay; omega)
    (by have := sr2lakptPTB_ge numR nP numJ lay; omega) (by have := sr2lakptPTB_ge numR nP numJ lay; omega) (by have := sr2lakptPTB_ge numR nP numJ lay; omega)
    (le_trans (by have := sr2lakptPTWP_ge numR nP numJ lay; push_cast; omega) hB) hd
  exact this

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, point data: the shifted omitted site numbers, bridge (`ModSr2LayAffineKindRamFrPtsPtV4`)

Prefix `sr2lakptP4`. `sr2lakptP4_bridge`: `RotE(VIS·2^17 + W (P0Wd)) = W (sr2lagV φ v a ⟨s,hs⟩)` with
`VIS = sr2lakptP3F φ v a s`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lakptP4_bridge {lay : Sr2lakLay} (φ : Sr2lakDig lay) (v a s : ℕ) (hs : s < lay.mO) :
    sr2lakptRotE (sr2lakptP3F φ v a s * 2 ^ 17 + sr2lakptW (sr2lakptP0Wd φ v a s)) =
      sr2lakptW (sr2lagV φ v a ⟨s, hs⟩) := by
  unfold sr2lakptP3F
  rw [if_pos hs, sr2lakpt_rot_shift]
  unfold sr2lagV
  simp only [sr2lakpt_OS_SB lay hs]
  rfl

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
# W16(a) affine kind RAM, point data: environment transport and stage wrappers 2 (`ModSr2LayAffineKindRamFrPtsPtT2`)

Prefix `sr2lakptPT`. `Sr2lakptTabs.keep2` (CTX, CTX+1 need not be kept), `Sr2lakptPTEnv.keep`.
-/

namespace APSPResearch.Modular.SharedRows

open Light




/-- Separate lower bounds of the word `WP`. -/
theorem sr2lakptPTWP_parts (numR nP numJ : ℕ) (lay : Sr2lakLay) :
    2 ^ (17 * lay.mF) * 4 + 1000 ≤ sr2lakptPTWP numR nP numJ lay ∧
    2 ^ (17 * lay.mO) * 4 + 1000 ≤ sr2lakptPTWP numR nP numJ lay ∧
    2 ^ (17 * lay.mF) * lay.dX + 2 ^ (17 * lay.mF) + 200 ≤ sr2lakptPTWP numR nP numJ lay ∧
    2 ^ (17 * lay.mO) * lay.dZ + 2 ^ (17 * lay.mO) + 200 ≤ sr2lakptPTWP numR nP numJ lay ∧
    4096 * lay.dX + 2 ^ 22 + 1000 ≤ sr2lakptPTWP numR nP numJ lay := by
  unfold sr2lakptPTWP
  have h1 := Nat.zero_le (2 ^ (17 * lay.mF))
  have h2 := Nat.zero_le (2 ^ (17 * lay.mO))
  have h3 := Nat.zero_le (2 ^ (17 * lay.mF) * lay.dX)
  have h4 := Nat.zero_le (2 ^ (17 * lay.mO) * lay.dZ)
  have h5 := Nat.zero_le (4096 * lay.dX)
  simp only []
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The common stage sum, with the `P0K`, `P3K` constants. -/
theorem sr2lakptPTWP_ge2 (numR nP numJ : ℕ) (lay : Sr2lakLay) :
    64 * sr2lakptPTB numR nP numJ lay + 2 ^ 18 + sr2lakptP0K lay + 1000 ≤ sr2lakptPTWP numR nP numJ lay ∧
    64 * sr2lakptPTB numR nP numJ lay + 2 ^ 18 + sr2lakptP3K lay + 1000 ≤ sr2lakptPTWP numR nP numJ lay := by
  unfold sr2lakptPTWP
  have h1 := Nat.zero_le (2 ^ (17 * lay.mF))
  have h2 := Nat.zero_le (2 ^ (17 * lay.mO))
  have h3 := Nat.zero_le (2 ^ (17 * lay.mF) * lay.dX)
  have h4 := Nat.zero_le (2 ^ (17 * lay.mO) * lay.dZ)
  have h5 := Nat.zero_le (4096 * lay.dX)
  simp only []
  constructor <;> omega

/-! ## Wrappers -/

/-- The `USN` entry as a function of the flat index `r = l₁ · nP + l₂`. -/
def sr2lakptPTUv {lay : Sr2lakLay} (φ : Sr2lakDig lay) (nP r s : ℕ) : ℕ :=
  if h : s < lay.mF then sr2lakptW (sr2lagU φ (r / nP) (r % nP) ⟨s, h⟩) else 0

theorem sr2lakptPTUv_lt {lay : Sr2lakLay} (φ : Sr2lakDig lay) (nP r s : ℕ) :
    sr2lakptPTUv φ nP r s < 2 ^ 17 := by
  unfold sr2lakptPTUv; split_ifs
  · exact sr2lakptW_lt _
  · omega

/-- The `USN` contents, in the flat form the fills use. -/
theorem sr2lakptPTUv_cells {lay : Sr2lakLay} {φ : Sr2lakDig lay} {μ : ℕ → ℤ} {numR nP SC : ℕ}
    (hU : ∀ l₁ < numR, ∀ l₂ < nP, ∀ s (hs : s < lay.mF),
      μ (SC + (l₁ * nP + l₂) * lay.mF + s) = (sr2lakptW (sr2lagU φ l₁ l₂ ⟨s, hs⟩) : ℤ)) :
    ∀ r < numR * nP, ∀ s < lay.mF, μ (SC + (r * lay.mF + s)) = (sr2lakptPTUv φ nP r s : ℤ) := by
  intro r hr s hs
  have hP : 0 < nP := by
    rcases Nat.eq_zero_or_pos nP with h | h
    · subst h; simp at hr
    · exact h
  have h1 : r / nP < numR := by
    rw [Nat.div_lt_iff_lt_mul hP]; omega
  have h2 : r % nP < nP := Nat.mod_lt _ hP
  have := hU (r / nP) h1 (r % nP) h2 s hs
  have e : (r / nP * nP + r % nP) = r := by
    have := Nat.div_add_mod r nP; rw [Nat.mul_comm] at this; exact this
  rw [e] at this
  unfold sr2lakptPTUv; rw [dif_pos hs]
  have e2 : SC + (r * lay.mF + s) = SC + r * lay.mF + s := by omega
  rw [e2, this]

set_option maxHeartbeats 4000000 in
/-- **UC** with the environment: the code of each `USN` row. -/
theorem sr2lakptPT_uc {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    {lay : Sr2lakLay} {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR CTX : ℕ}
    {x : Sr2lakptCx} {μ : ℕ → ℤ}
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptCdE 21 33)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (H : Sr2lakptPTEnv lim μ CTX x lay φ π numR) (hd : d + 2 < lim.depth)
    (hU : ∀ l₁ < numR, ∀ l₂ < nP, ∀ s (hs : s < lay.mF),
      μ (x.SC + (l₁ * nP + l₂) * lay.mF + s) = (sr2lakptW (sr2lagU φ l₁ l₂ ⟨s, hs⟩) : ℤ)) :
    Meets lim P p d [(numR : ℤ), (nP : ℤ), (1 : ℤ), (sr2lakptPTaUC x.SC numR nP lay : ℤ),
        (sr2lakptPTaPB x.SC numR nP lay : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T numR nP 1 (sr2lakptCdT lay.mF))
      fun res μ' => res = 0 ∧
      (∀ l₁ < numR, ∀ l₂ < nP, μ' (sr2lakptPTaUC x.SC numR nP lay + (l₁ * nP + l₂)) =
        (sr2lakptNmS (fun _ => 17) (sr2lakptPTUv φ nP (l₁ * nP + l₂)) lay.mF : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX (sr2lakptPTaUC x.SC numR nP lay) (numR * nP * 1)
        (sr2lakptPTaPB x.SC numR nP lay) a → μ' a = μ a := by
  have T := H.tabs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20,
    g21, g22, g23, g24, g25, g26, g27, g28, g29⟩ := H.geo
  obtain ⟨s1, s2, s3⟩ := H.scr
  have hB := H.hword
  have hPB : sr2lakptPTaPB x.SC numR nP lay = x.SC + sr2lakptPTTabs numR nP lay :=
    sr2lakptPTaPB_eq _ _ _ _
  have hUC : sr2lakptPTaUC x.SC numR nP lay = x.SC + numR * nP * lay.mF := rfl
  have hTb : sr2lakptPTaUC x.SC numR nP lay + numR * nP * 1 ≤ sr2lakptPTaPB x.SC numR nP lay := by
    rw [hPB, hUC]; unfold sr2lakptPTTabs; omega
  have hWP := sr2lakptPTWP_ge numR nP numJ lay
  have hnP : x.nP = nP := g27
  have := sr2lakptCd_fill (lim := lim) (P := P) hp hX hE hdiv hpow hlog (μ := μ) (n1 := numR) (n2 := nP)
    (TAB := sr2lakptPTaUC x.SC numR nP lay) (PB := sr2lakptPTaPB x.SC numR nP lay) (CTX := CTX)
    (SN := x.SC) (m := lay.mF) (sn := sr2lakptPTUv φ nP) (kS := 21) (kM := 33) (by omega) (by omega)
    (by omega) (by omega) (by rw [T.c18, hnP]) H.c21 H.c33
    (sr2lakptPTUv_cells hU) (fun r hr s hs => sr2lakptPTUv_lt φ nP r s)
    (fun a ha => by
      unfold Sr2lakptPfOut
      rcases ha with ha | ha <;> refine ⟨?_, ?_, ?_⟩ <;> omega)
    (Or.inl (by omega)) (by omega) (by omega) hTb (by omega) (by omega)
    (le_trans (Nat.cast_le.mpr (by have := (sr2lakptPTWP_parts numR nP numJ lay).1; omega)) hB) hd
  exact this

/-! ### The gathers -/

theorem sr2lakpt_NmS17 {m : ℕ} (u : SrSites17 m) :
    sr2lakptNmS (fun _ => 17) (sr2lakptSN u) m = sr2lagCodeS m u := by
  rw [sr2lakpt_codeS]
  unfold sr2lakptNmS
  rw [← Fin.sum_univ_eq_sum_range (fun s => sr2lakptSN u s * 2 ^ sr2lakptNmO (fun _ => 17) s) m]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : sr2lakptNmO (fun _ => 17) s = 17 * s := by simp [sr2lakptNmO, Nat.mul_comm]
  rw [h1, pow_mul]
  unfold sr2lakptSN; rw [dif_pos s.isLt]

theorem sr2lakptPTUv_code {lay : Sr2lakLay} (φ : Sr2lakDig lay) {nP : ℕ} (l₁ l₂ : ℕ) (h : l₂ < nP) :
    sr2lakptNmS (fun _ => 17) (sr2lakptPTUv φ nP (l₁ * nP + l₂)) lay.mF =
      sr2lagCodeS lay.mF (sr2lagU φ l₁ l₂) := by
  rw [← sr2lakpt_NmS17]
  have hP : 0 < nP := by omega
  have e1 : (l₁ * nP + l₂) / nP = l₁ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt h, Nat.zero_add]
  have e2 : (l₁ * nP + l₂) % nP = l₂ := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  have : sr2lakptPTUv φ nP (l₁ * nP + l₂) = sr2lakptSN (sr2lagU φ l₁ l₂) := by
    funext s; unfold sr2lakptPTUv sr2lakptSN; rw [e1, e2]
  rw [this]

/-- The `CXP` digit as a function of the code. -/
def sr2lakptPTcx {lay : Sr2lakLay} (φ : Sr2lakDig lay) (c i : ℕ) : ℕ :=
  if h : i < lay.dX then (sr2lagCX φ (sr2lakptDec lay.mF c) ⟨i, h⟩).val else 0

set_option maxHeartbeats 4000000 in
/-- **CXP** with the environment: the canonical `x` digits of the point's donor. -/
theorem sr2lakptPT_cxp {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    {lay : Sr2lakLay} {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR CTX : ℕ}
    {x : Sr2lakptCx} {μ : ℕ → ℤ}
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptGaE 9 22)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (H : Sr2lakptPTEnv lim μ CTX x lay φ π numR) (hd : d + 2 < lim.depth)
    (hUC : ∀ l₁ < numR, ∀ l₂ < nP, μ (sr2lakptPTaUC x.SC numR nP lay + (l₁ * nP + l₂)) =
      (sr2lagCodeS lay.mF (sr2lagU φ l₁ l₂) : ℤ)) :
    Meets lim P p d [(numR : ℤ), (nP : ℤ), (lay.dX : ℤ), (sr2lakptCXP x.O numR nP numJ lay.nB : ℤ),
        (sr2lakptPTaPB x.SC numR nP lay : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T numR nP lay.dX sr2lakptGaT)
      fun res μ' => res = 0 ∧
      (∀ l₁ < numR, ∀ l₂ < nP, ∀ i (hi : i < lay.dX),
        μ' (sr2lakptCXP x.O numR nP numJ lay.nB + (l₁ * nP + l₂) * lay.dX + i) =
          ((sr2lagCX φ (sr2lagU φ l₁ l₂) ⟨i, hi⟩).val : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX (sr2lakptCXP x.O numR nP numJ lay.nB) (numR * nP * lay.dX)
        (sr2lakptPTaPB x.SC numR nP lay) a → μ' a = μ a := by
  have T := H.tabs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20,
    g21, g22, g23, g24, g25, g26, g27, g28, g29⟩ := H.geo
  obtain ⟨s1, s2, s3⟩ := H.scr
  have hB := H.hword
  have hPB : sr2lakptPTaPB x.SC numR nP lay = x.SC + sr2lakptPTTabs numR nP lay :=
    sr2lakptPTaPB_eq _ _ _ _
  have hUC' : sr2lakptPTaUC x.SC numR nP lay = x.SC + numR * nP * lay.mF := rfl
  have hCX : sr2lakptCXP x.O numR nP numJ lay.nB = x.O + 3 + 2 * (numR * nP) + numR * numJ +
      2 * (numR * nP * lay.nB) := rfl
  have hpos : 2 ^ (17 * lay.mF) * lay.dX + 2 ^ (17 * lay.mF) + 200 ≤ sr2lakptPTWP numR nP numJ lay :=
    (sr2lakptPTWP_parts numR nP numJ lay).2.2.1
  have hTb : x.SC + sr2lakptPTTabs numR nP lay ≤ x.SC + sr2lakptPTTabs numR nP lay := le_rfl
  have hPBge : x.SC ≤ sr2lakptPTaPB x.SC numR nP lay := by rw [hPB]; omega
  have hUCB : sr2lakptPTaUC x.SC numR nP lay + numR * nP ≤ sr2lakptPTaPB x.SC numR nP lay := by
    rw [hPB, hUC']; unfold sr2lakptPTTabs; omega
  have := sr2lakptGa_fill (lim := lim) (P := P) hp hX hE hdiv hpow hlog (μ := μ) (n1 := numR)
    (n2 := nP) (nc := lay.dX) (TAB := sr2lakptCXP x.O numR nP numJ lay.nB)
    (PB := sr2lakptPTaPB x.SC numR nP lay) (CTX := CTX) (A := x.ARGF)
    (B := sr2lakptPTaUC x.SC numR nP lay) (G := 2 ^ (17 * lay.mF))
    (g := fun r => sr2lagCodeS lay.mF (sr2lagU φ (r / nP) (r % nP)))
    (Hm := 17) (h := fun c i => sr2lakptPTcx φ c i) (kA := 9) (kB := 22)
    (by omega) (by omega) (by omega) (by omega) (by rw [T.c18, g27]) T.c9 H.c22
    (fun r hr => by
      have hP : 0 < nP := by rcases Nat.eq_zero_or_pos nP with h | h <;> [(subst h; simp at hr); exact h]
      have h1 : r / nP < numR := by rw [Nat.div_lt_iff_lt_mul hP]; omega
      have := hUC (r / nP) h1 (r % nP) (Nat.mod_lt _ hP)
      rw [Nat.div_add_mod' r nP] at this
      exact this)
    (fun r _ => by
      have := sr2lakpt_codeS_lt lay.mF (sr2lagU φ (r / nP) (r % nP))
      rwa [← pow_mul] at this)
    (fun c hc i hi => by
      have := T.argf c hc ⟨i, hi⟩
      unfold sr2lakptPTcx; rw [dif_pos hi]
      rw [show x.ARGF + (c * lay.dX + i) = x.ARGF + c * lay.dX + i by omega, this])
    (fun c _ i _ => by
      unfold sr2lakptPTcx; split_ifs
      · have := ZMod.val_lt (sr2lagCX φ (sr2lakptDec lay.mF c) ⟨i, ‹_›⟩); omega)
    (fun a ha => by
      unfold Sr2lakptPfOut
      rcases ha with ha | ha | ha <;> refine ⟨?_, ?_, ?_⟩ <;> omega)
    (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
    (le_trans (Nat.cast_le.mpr (by have := Nat.zero_le (2 ^ (17 * lay.mF)); omega)) hB) hd
  refine this.mono le_rfl fun res μ' ⟨h0, hM, hO⟩ => ⟨h0, fun l₁ hl₁ l₂ hl₂ i hi => ?_, hO⟩
  have e1 : (l₁ * nP + l₂) / nP = l₁ := by
    have hP : 0 < nP := by omega
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hl₂, Nat.zero_add]
  have e2 : (l₁ * nP + l₂) % nP = l₂ := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl₂]
  have := hM l₁ hl₁ l₂ hl₂ i hi
  unfold sr2lakptPTcx at this
  rw [dif_pos hi, e1, e2, sr2lakpt_dec_code] at this
  exact this

set_option maxHeartbeats 4000000 in
/-- **CAC** with the environment: the canonical code of the donor's word. -/
theorem sr2lakptPT_cac {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    {lay : Sr2lakLay} {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR CTX : ℕ}
    {x : Sr2lakptCx} {μ : ℕ → ℤ}
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptGaE 8 22)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (H : Sr2lakptPTEnv lim μ CTX x lay φ π numR) (hd : d + 2 < lim.depth)
    (hUC : ∀ l₁ < numR, ∀ l₂ < nP, μ (sr2lakptPTaUC x.SC numR nP lay + (l₁ * nP + l₂)) =
      (sr2lagCodeS lay.mF (sr2lagU φ l₁ l₂) : ℤ)) :
    Meets lim P p d [(numR : ℤ), (nP : ℤ), (1 : ℤ), (sr2lakptPTaCAC x.SC numR nP lay : ℤ),
        (sr2lakptPTaPB x.SC numR nP lay : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T numR nP 1 sr2lakptGaT)
      fun res μ' => res = 0 ∧
      (∀ l₁ < numR, ∀ l₂ < nP,
        μ' (sr2lakptPTaCAC x.SC numR nP lay + (l₁ * nP + l₂)) =
          (sr2lagCodeS lay.mF (sr2lagCA φ (sr2lagU φ l₁ l₂)) : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX (sr2lakptPTaCAC x.SC numR nP lay) (numR * nP * 1)
        (sr2lakptPTaPB x.SC numR nP lay) a → μ' a = μ a := by
  have T := H.tabs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20,
    g21, g22, g23, g24, g25, g26, g27, g28, g29⟩ := H.geo
  obtain ⟨s1, s2, s3⟩ := H.scr
  have hB := H.hword
  have hPB : sr2lakptPTaPB x.SC numR nP lay = x.SC + sr2lakptPTTabs numR nP lay :=
    sr2lakptPTaPB_eq _ _ _ _
  have hUC' : sr2lakptPTaUC x.SC numR nP lay = x.SC + numR * nP * lay.mF := rfl
  have hCAC : sr2lakptPTaCAC x.SC numR nP lay = sr2lakptPTaUC x.SC numR nP lay + numR * nP := rfl
  have hpos := (sr2lakptPTWP_parts numR nP numJ lay).1
  have hz := Nat.zero_le (2 ^ (17 * lay.mF))
  have hCB : sr2lakptPTaCAC x.SC numR nP lay + numR * nP ≤ sr2lakptPTaPB x.SC numR nP lay := by
    rw [hPB, hCAC, hUC']; unfold sr2lakptPTTabs; omega
  have := sr2lakptGa_fill (lim := lim) (P := P) hp hX hE hdiv hpow hlog (μ := μ) (n1 := numR)
    (n2 := nP) (nc := 1) (TAB := sr2lakptPTaCAC x.SC numR nP lay)
    (PB := sr2lakptPTaPB x.SC numR nP lay) (CTX := CTX) (A := x.MINF)
    (B := sr2lakptPTaUC x.SC numR nP lay) (G := 2 ^ (17 * lay.mF))
    (g := fun r => sr2lagCodeS lay.mF (sr2lagU φ (r / nP) (r % nP)))
    (Hm := 2 ^ (17 * lay.mF))
    (h := fun c _ => sr2lagCodeS lay.mF (sr2lagCA φ (sr2lakptDec lay.mF c))) (kA := 8) (kB := 22)
    (by omega) (by omega) (by omega) (by omega) (by rw [T.c18, g27]) T.c8 H.c22
    (fun r hr => by
      have hP : 0 < nP := by rcases Nat.eq_zero_or_pos nP with h | h <;> [(subst h; simp at hr); exact h]
      have h1 : r / nP < numR := by rw [Nat.div_lt_iff_lt_mul hP]; omega
      have := hUC (r / nP) h1 (r % nP) (Nat.mod_lt _ hP)
      rw [Nat.div_add_mod' r nP] at this
      exact this)
    (fun r _ => by
      have := sr2lakpt_codeS_lt lay.mF (sr2lagU φ (r / nP) (r % nP))
      rwa [← pow_mul] at this)
    (fun c hc i hi => by
      have := T.minf c hc
      rw [show x.MINF + (c * 1 + i) = x.MINF + c by omega, this])
    (fun c hc i _ => by
      have := sr2lakpt_codeS_lt lay.mF (sr2lagCA φ (sr2lakptDec lay.mF c))
      rw [← pow_mul] at this; omega)
    (fun a ha => by
      unfold Sr2lakptPfOut
      rcases ha with ha | ha | ha <;> refine ⟨?_, ?_, ?_⟩ <;> omega)
    (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
    (le_trans (Nat.cast_le.mpr (by omega)) hB) hd
  refine this.mono le_rfl fun res μ' ⟨h0, hM, hO⟩ => ⟨h0, fun l₁ hl₁ l₂ hl₂ => ?_, hO⟩
  have e1 : (l₁ * nP + l₂) / nP = l₁ := by
    have hP : 0 < nP := by omega
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hl₂, Nat.zero_add]
  have e2 : (l₁ * nP + l₂) % nP = l₂ := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl₂]
  have := hM l₁ hl₁ l₂ hl₂ 0 (by omega)
  rw [e1, e2, sr2lakpt_dec_code] at this
  simpa using this

set_option maxHeartbeats 4000000 in
/-- **V0N** with the environment. -/
theorem sr2lakptPT_v0 {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    {lay : Sr2lakLay} {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR CTX : ℕ}
    {x : Sr2lakptCx} {μ : ℕ → ℤ}
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptP1E lay)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (H : Sr2lakptPTEnv lim μ CTX x lay φ π numR) (hd : d + 2 < lim.depth) :
    Meets lim P p d [(numR : ℤ), (nP : ℤ), (lay.mO : ℤ), (sr2lakptPTaV0 x.SC numR nP lay : ℤ),
        (sr2lakptPTaPB x.SC numR nP lay : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T numR nP lay.mO (sr2lakptP1T lay (sr2lakptPTXc lay) (sr2lakptPTB numR nP numJ lay)))
      fun res μ' => res = 0 ∧
      (∀ l₁ < numR, ∀ l₂ < nP, ∀ s (hs : s < lay.mO),
        μ' (sr2lakptPTaV0 x.SC numR nP lay + (l₁ * nP + l₂) * lay.mO + s) = (sr2lakptW (sr2lakptP0Wd φ l₁ l₂ s) : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX (sr2lakptPTaV0 x.SC numR nP lay) (numR * nP * lay.mO)
        (sr2lakptPTaPB x.SC numR nP lay) a → μ' a = μ a := by
  have T := H.tabs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20,
    g21, g22, g23, g24, g25, g26, g27, g28, g29⟩ := H.geo
  obtain ⟨s1, s2, s3⟩ := H.scr
  have hB := H.hword
  have hPB : sr2lakptPTaPB x.SC numR nP lay = x.SC + sr2lakptPTTabs numR nP lay :=
    sr2lakptPTaPB_eq _ _ _ _
  have hBge := sr2lakptPTB_ge numR nP numJ lay
  have hXd := sr2lakptPTXc_def lay
  have hp1 := Nat.zero_le (2 ^ lay.US)
  have hp2 := Nat.zero_le (2 ^ lay.UT)
  have hXB := sr2lakptPTXc_le_B numR nP numJ lay
  have hWP := sr2lakptPTWP_ge numR nP numJ lay
  have hWP2 := sr2lakptPTWP_ge2 numR nP numJ lay
  have hK0 : sr2lakptP0K lay ≤ sr2lakptP3K lay := by unfold sr2lakptP3K; omega
  have hK1 : sr2lakptP1TK lay ≤ sr2lakptP3K lay := by unfold sr2lakptP3K; omega
  have hTb : sr2lakptPTaV0 x.SC numR nP lay + numR * nP * lay.mO ≤ sr2lakptPTaPB x.SC numR nP lay := by
    rw [hPB]; unfold sr2lakptPTaV0 sr2lakptPTTabs sr2lakptPTaCAC sr2lakptPTaUC; omega
  have hSC : x.SC ≤ sr2lakptPTaV0 x.SC numR nP lay := by unfold sr2lakptPTaV0 sr2lakptPTaCAC sr2lakptPTaUC; omega
  have := sr2lakptP2_fill (lay := lay) φ (lim := lim) (P := P) hp hX hE hdiv hpow hlog
    (μ := μ) (n1 := numR) (n2 := nP) (TAB := sr2lakptPTaV0 x.SC numR nP lay)
    (PB := sr2lakptPTaPB x.SC numR nP lay) (CTX := CTX) (LAY := x.LAY) (FR := x.FR) (SBO := x.SBO)
    (B := sr2lakptPTB numR nP numJ lay) (Xc := sr2lakptPTXc lay)
    T.c2 T.c3 T.c4 T.hlay T.hfr T.sbo H.hty
    (fun a ha => by
      have hF := T.hfrB; have hL := g1
      unfold Sr2lakptPfOut
      rcases ha with ha | ha | ha | ha <;> refine ⟨?_, ?_, ?_⟩ <;> omega)
    (Or.inl (by omega)) (by omega) hTb (by omega) (by omega) (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (le_trans (Nat.cast_le.mpr (by have := hWP2.1; have := hWP2.2; push_cast; omega)) hB) hd
  exact this

set_option maxHeartbeats 4000000 in
/-- **VIS** with the environment. -/
theorem sr2lakptPT_vis {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    {lay : Sr2lakLay} {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR CTX : ℕ}
    {x : Sr2lakptCx} {μ : ℕ → ℤ}
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptP3E lay)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (H : Sr2lakptPTEnv lim μ CTX x lay φ π numR) (hd : d + 2 < lim.depth) :
    Meets lim P p d [(numR : ℤ), (nP : ℤ), (lay.mO : ℤ), (sr2lakptPTaVIS x.SC numR nP lay : ℤ),
        (sr2lakptPTaPB x.SC numR nP lay : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T numR nP lay.mO (sr2lakptP3T lay (sr2lakptPTXp lay) (sr2lakptPTB numR nP numJ lay)))
      fun res μ' => res = 0 ∧
      (∀ l₁ < numR, ∀ l₂ < nP, ∀ s (hs : s < lay.mO),
        μ' (sr2lakptPTaVIS x.SC numR nP lay + (l₁ * nP + l₂) * lay.mO + s) = (sr2lakptP3F φ l₁ l₂ s : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX (sr2lakptPTaVIS x.SC numR nP lay) (numR * nP * lay.mO)
        (sr2lakptPTaPB x.SC numR nP lay) a → μ' a = μ a := by
  have T := H.tabs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20,
    g21, g22, g23, g24, g25, g26, g27, g28, g29⟩ := H.geo
  obtain ⟨s1, s2, s3⟩ := H.scr
  have hB := H.hword
  have hPB : sr2lakptPTaPB x.SC numR nP lay = x.SC + sr2lakptPTTabs numR nP lay :=
    sr2lakptPTaPB_eq _ _ _ _
  have hBge := sr2lakptPTB_ge numR nP numJ lay
  have hXd := sr2lakptPTXc_def lay
  have hXp := sr2lakptPTXp_def lay
  have hXpB := sr2lakptPTXp_le_B numR nP numJ lay
  have hp1 := Nat.zero_le (2 ^ lay.US)
  have hp2 := Nat.zero_le (2 ^ lay.UT)
  have hXB := sr2lakptPTXc_le_B numR nP numJ lay
  have hWP := sr2lakptPTWP_ge numR nP numJ lay
  have hWP2 := sr2lakptPTWP_ge2 numR nP numJ lay
  have hK0 : sr2lakptP0K lay ≤ sr2lakptP3K lay := by unfold sr2lakptP3K; omega
  have hK1 : sr2lakptP1TK lay ≤ sr2lakptP3K lay := by unfold sr2lakptP3K; omega
  have hTb : sr2lakptPTaVIS x.SC numR nP lay + numR * nP * lay.mO ≤ sr2lakptPTaPB x.SC numR nP lay := by
    rw [hPB]; unfold sr2lakptPTaVIS sr2lakptPTTabs sr2lakptPTaV0 sr2lakptPTaCAC sr2lakptPTaUC; omega
  have hSC : x.SC ≤ sr2lakptPTaVIS x.SC numR nP lay := by unfold sr2lakptPTaVIS sr2lakptPTaV0 sr2lakptPTaCAC sr2lakptPTaUC; omega
  have := sr2lakptP3_fill (lay := lay) φ (lim := lim) (P := P) hp hX hE hdiv hpow hlog
    (μ := μ) (n1 := numR) (n2 := nP) (TAB := sr2lakptPTaVIS x.SC numR nP lay)
    (PB := sr2lakptPTaPB x.SC numR nP lay) (CTX := CTX) (LAY := x.LAY) (FR := x.FR) (SBO := x.SBO)
    (B := sr2lakptPTB numR nP numJ lay) (Xc := sr2lakptPTXp lay)
    T.c2 T.c3 T.c4 T.hlay T.hfr T.sbo H.hty
    (fun a ha => by
      have hF := T.hfrB; have hL := g1
      unfold Sr2lakptPfOut
      rcases ha with ha | ha | ha | ha <;> refine ⟨?_, ?_, ?_⟩ <;> omega)
    (Or.inl (by omega)) (by omega) hTb (by omega) (by omega) (by omega) (by omega) (by omega)
    H.hJT (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (le_trans (Nat.cast_le.mpr (by have := hWP2.1; have := hWP2.2; push_cast; omega)) hB) hd
  exact this

/-! ### Flattening of three-index tables -/

/-- A table indexed `(l₁ · n2 + l₂) · m + s` as a function of the flat index. -/
theorem sr2lakptPT_flat3 {μ : ℕ → ℤ} {A n1 n2 m : ℕ} {f : ℕ → ℕ → ℕ → ℕ}
    (h : ∀ l₁ < n1, ∀ l₂ < n2, ∀ s < m, μ (A + (l₁ * n2 + l₂) * m + s) = (f l₁ l₂ s : ℤ)) :
    ∀ t < n1 * n2 * m, μ (A + t) = (f (t / m / n2) (t / m % n2) (t % m) : ℤ) := by
  intro t ht
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp at ht
    · exact h0
  have hn2 : 0 < n2 := by
    rcases Nat.eq_zero_or_pos n2 with h0 | h0
    · subst h0; simp at ht
    · exact h0
  have h1 : t / m < n1 * n2 := by rw [Nat.div_lt_iff_lt_mul hm]; exact ht
  have h2 : t / m / n2 < n1 := by rw [Nat.div_lt_iff_lt_mul hn2]; exact h1
  have e1 := Nat.div_add_mod t m
  have e2 := Nat.div_add_mod (t / m) n2
  have := h (t / m / n2) h2 (t / m % n2) (Nat.mod_lt _ hn2) (t % m) (Nat.mod_lt _ hm)
  have e3 : (t / m / n2 * n2 + t / m % n2) * m + t % m = t := by
    have : t / m / n2 * n2 + t / m % n2 = t / m := by rw [Nat.mul_comm]; exact e2
    rw [this, Nat.mul_comm]; exact e1
  rw [Nat.add_assoc, e3] at this
  exact this

set_option maxHeartbeats 4000000 in
/-- **VSN** (the shift `sr2lakptSh_meets`) with the environment: `VSN = RotE(VIS · 2^17 + V0N)`. -/
theorem sr2lakptPT_vsn {lim : Limits} {P : Program} {p d : ℕ} (hp : P[p]? = some sr2lakptShBody)
    {lay : Sr2lakLay} {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR CTX : ℕ}
    {x : Sr2lakptCx} {μ : ℕ → ℤ}
    (H : Sr2lakptPTEnv lim μ CTX x lay φ π numR)
    (hV0 : ∀ l₁ < numR, ∀ l₂ < nP, ∀ s (hs : s < lay.mO),
      μ (sr2lakptPTaV0 x.SC numR nP lay + (l₁ * nP + l₂) * lay.mO + s) =
        (sr2lakptW (sr2lakptP0Wd φ l₁ l₂ s) : ℤ))
    (hVI : ∀ l₁ < numR, ∀ l₂ < nP, ∀ s (hs : s < lay.mO),
      μ (sr2lakptPTaVIS x.SC numR nP lay + (l₁ * nP + l₂) * lay.mO + s) =
        (sr2lakptP3F φ l₁ l₂ s : ℤ)) :
    Meets lim P p d [((numR * nP * lay.mO : ℕ) : ℤ), (sr2lakptPTaV0 x.SC numR nP lay : ℤ),
        (sr2lakptPTaVIS x.SC numR nP lay : ℤ), (x.SH : ℤ), (sr2lakptPTaVSN x.SC numR nP lay : ℤ)] μ
      (sr2lakptShT (numR * nP * lay.mO))
      (fun _ μ' => (∀ l₁ < numR, ∀ l₂ < nP, ∀ s (hs : s < lay.mO),
          μ' (sr2lakptPTaVSN x.SC numR nP lay + (l₁ * nP + l₂) * lay.mO + s) =
            (sr2lakptW (sr2lagV φ l₁ l₂ ⟨s, hs⟩) : ℤ)) ∧
        ∀ a, (a < sr2lakptPTaVSN x.SC numR nP lay ∨
          sr2lakptPTaVSN x.SC numR nP lay + numR * nP * lay.mO ≤ a) → μ' a = μ a) := by
  have T := H.tabs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20,
    g21, g22, g23, g24, g25, g26, g27, g28, g29⟩ := H.geo
  obtain ⟨s1, s2, s3⟩ := H.scr
  have hPB : sr2lakptPTaPB x.SC numR nP lay = x.SC + sr2lakptPTTabs numR nP lay :=
    sr2lakptPTaPB_eq _ _ _ _
  have hsw : (lim.space : ℤ) ≤ lim.word := by exact_mod_cast H.hstd.space_le
  have hVB : sr2lakptPTaVSN x.SC numR nP lay + numR * nP * lay.mO ≤ sr2lakptPTaPB x.SC numR nP lay := by
    rw [hPB]; unfold sr2lakptPTaVSN sr2lakptPTaVIS sr2lakptPTaV0 sr2lakptPTaCAC sr2lakptPTaUC
      sr2lakptPTTabs; omega
  have hV0B : sr2lakptPTaV0 x.SC numR nP lay + numR * nP * lay.mO ≤ sr2lakptPTaPB x.SC numR nP lay := by
    rw [hPB]; unfold sr2lakptPTaV0 sr2lakptPTaCAC sr2lakptPTaUC sr2lakptPTTabs; omega
  have hVIB : sr2lakptPTaVIS x.SC numR nP lay + numR * nP * lay.mO ≤ sr2lakptPTaPB x.SC numR nP lay := by
    rw [hPB]; unfold sr2lakptPTaVIS sr2lakptPTaV0 sr2lakptPTaCAC sr2lakptPTaUC sr2lakptPTTabs; omega
  have hPBge : x.SC ≤ sr2lakptPTaPB x.SC numR nP lay := by
    rw [hPB]; omega
  have := sr2lakptSh_meets (lim := lim) (P := P) (p := p) (d := d) hp (μ := μ) (m := numR * nP * lay.mO)
    (U := sr2lakptPTaV0 x.SC numR nP lay) (C := sr2lakptPTaVIS x.SC numR nP lay) (SH := x.SH)
    (W := sr2lakptPTaVSN x.SC numR nP lay)
    (us := fun t => sr2lakptW (sr2lakptP0Wd φ (t / lay.mO / nP) (t / lay.mO % nP) (t % lay.mO)))
    (cs := fun t => sr2lakptP3F φ (t / lay.mO / nP) (t / lay.mO % nP) (t % lay.mO))
    (sr2lakptPT_flat3 (f := fun l₁ l₂ s => sr2lakptW (sr2lakptP0Wd φ l₁ l₂ s)) hV0)
    (sr2lakptPT_flat3 (f := fun l₁ l₂ s => sr2lakptP3F φ l₁ l₂ s) hVI)
    (fun t _ => sr2lakptW_lt _)
    (fun t _ => by
      unfold sr2lakptP3F; split_ifs
      · exact ZMod.val_lt _
      · omega)
    T.sh (by omega) (by omega) (by omega) (by omega) hsw (Or.inl (by
      unfold sr2lakptPTaVSN sr2lakptPTaVIS sr2lakptPTaV0 sr2lakptPTaCAC sr2lakptPTaUC; omega))
    (Or.inl (by unfold sr2lakptPTaVSN sr2lakptPTaVIS; omega))
    (Or.inl (by unfold sr2lakptPTaVSN sr2lakptPTaVIS sr2lakptPTaV0 sr2lakptPTaCAC sr2lakptPTaUC; omega))
  refine this.mono le_rfl fun _ μ' ⟨hM, hO⟩ => ⟨fun l₁ hl₁ l₂ hl₂ s hs => ?_, hO⟩
  have hm : 0 < lay.mO := by omega
  have ht : (l₁ * nP + l₂) * lay.mO + s < numR * nP * lay.mO := by
    have : l₁ * nP + l₂ < numR * nP := by
      have := Nat.mul_le_mul_right nP (show l₁ + 1 ≤ numR by omega); rw [Nat.succ_mul] at this; omega
    have := Nat.mul_le_mul_right lay.mO (show l₁ * nP + l₂ + 1 ≤ numR * nP by omega)
    rw [Nat.succ_mul] at this; omega
  have := hM _ ht
  have eA : ((l₁ * nP + l₂) * lay.mO + s) / lay.mO = l₁ * nP + l₂ := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hs, Nat.add_zero]
  have e3 : ((l₁ * nP + l₂) * lay.mO + s) % lay.mO = s := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  have hP : 0 < nP := by omega
  have e1 : (l₁ * nP + l₂) / nP = l₁ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hl₂, Nat.zero_add]
  have e2 : (l₁ * nP + l₂) % nP = l₂ := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl₂]
  simp only [eA, e1, e2, e3] at this
  rw [show sr2lakptPTaVSN x.SC numR nP lay + (l₁ * nP + l₂) * lay.mO + s =
    sr2lakptPTaVSN x.SC numR nP lay + ((l₁ * nP + l₂) * lay.mO + s) by omega, this]
  exact_mod_cast sr2lakptP4_bridge φ l₁ l₂ s hs

set_option maxHeartbeats 4000000 in
/-- **WC** with the environment: the code of each `WSN` row (abstract site numbers `wv`). -/
theorem sr2lakptPT_wc {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    {lay : Sr2lakLay} {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR CTX : ℕ}
    {x : Sr2lakptCx} {μ : ℕ → ℤ}
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptCdE 26 34)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (H : Sr2lakptPTEnv lim μ CTX x lay φ π numR) (hd : d + 2 < lim.depth)
    {wv : ℕ → ℕ → ℕ}
    (hw : ∀ r < numR * nP, ∀ s < lay.mO, μ (sr2lakptPTaWSN x.SC numR nP lay + (r * lay.mO + s)) = (wv r s : ℤ))
    (hwl : ∀ r < numR * nP, ∀ s < lay.mO, wv r s < 2 ^ 17) :
    Meets lim P p d [(numR : ℤ), (nP : ℤ), (1 : ℤ), (sr2lakptPTaWC x.SC numR nP lay : ℤ),
        (sr2lakptPTaPB x.SC numR nP lay : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T numR nP 1 (sr2lakptCdT lay.mO))
      fun res μ' => res = 0 ∧
      (∀ l₁ < numR, ∀ l₂ < nP, μ' (sr2lakptPTaWC x.SC numR nP lay + (l₁ * nP + l₂)) =
        (sr2lakptNmS (fun _ => 17) (wv (l₁ * nP + l₂)) lay.mO : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX (sr2lakptPTaWC x.SC numR nP lay) (numR * nP * 1)
        (sr2lakptPTaPB x.SC numR nP lay) a → μ' a = μ a := by
  have T := H.tabs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20,
    g21, g22, g23, g24, g25, g26, g27, g28, g29⟩ := H.geo
  obtain ⟨s1, s2, s3⟩ := H.scr
  have hB := H.hword
  have hPB : sr2lakptPTaPB x.SC numR nP lay = x.SC + sr2lakptPTTabs numR nP lay :=
    sr2lakptPTaPB_eq _ _ _ _
  have hpos := (sr2lakptPTWP_parts numR nP numJ lay).2.1
  have hz := Nat.zero_le (2 ^ (17 * lay.mO))
  have hTb : sr2lakptPTaWC x.SC numR nP lay + numR * nP * 1 ≤ sr2lakptPTaPB x.SC numR nP lay := by
    rw [hPB]; unfold sr2lakptPTaWC sr2lakptPTaWSN sr2lakptPTaVSN sr2lakptPTaVIS sr2lakptPTaV0
      sr2lakptPTaCAC sr2lakptPTaUC sr2lakptPTTabs; omega
  have hWS : sr2lakptPTaWSN x.SC numR nP lay + numR * nP * lay.mO ≤ sr2lakptPTaWC x.SC numR nP lay := by
    unfold sr2lakptPTaWC; omega
  have hSC : x.SC ≤ sr2lakptPTaWSN x.SC numR nP lay := by
    unfold sr2lakptPTaWSN sr2lakptPTaVSN sr2lakptPTaVIS sr2lakptPTaV0 sr2lakptPTaCAC sr2lakptPTaUC; omega
  have := sr2lakptCd_fill (lim := lim) (P := P) hp hX hE hdiv hpow hlog (μ := μ) (n1 := numR) (n2 := nP)
    (TAB := sr2lakptPTaWC x.SC numR nP lay) (PB := sr2lakptPTaPB x.SC numR nP lay) (CTX := CTX)
    (SN := sr2lakptPTaWSN x.SC numR nP lay) (m := lay.mO) (sn := wv) (kS := 26) (kM := 34)
    (by omega) (by omega) (by omega) (by omega) (by rw [T.c18, g27]) H.c26 H.c34
    hw hwl
    (fun a ha => by
      unfold Sr2lakptPfOut
      rcases ha with ha | ha <;> refine ⟨?_, ?_, ?_⟩ <;> omega)
    (Or.inl (by omega)) (by omega) (by omega) hTb (by omega) (by omega)
    (le_trans (Nat.cast_le.mpr (by omega)) hB) hd
  exact this

set_option maxHeartbeats 4000000 in
/-- **CBC** with the environment: the pure representative's code of each `WC` word. -/
theorem sr2lakptPT_cbc {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    {lay : Sr2lakLay} {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR CTX : ℕ}
    {x : Sr2lakptCx} {μ : ℕ → ℤ}
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptGaE 11 27)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (H : Sr2lakptPTEnv lim μ CTX x lay φ π numR) (hd : d + 2 < lim.depth)
    {g : ℕ → ℕ}
    (hg : ∀ r < numR * nP, μ (sr2lakptPTaWC x.SC numR nP lay + r) = (g r : ℤ))
    (hgl : ∀ r < numR * nP, g r < 2 ^ (17 * lay.mO)) :
    Meets lim P p d [(numR : ℤ), (nP : ℤ), (1 : ℤ), (sr2lakptPTaCBC x.SC numR nP lay : ℤ),
        (sr2lakptPTaPB x.SC numR nP lay : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T numR nP 1 sr2lakptGaT)
      fun res μ' => res = 0 ∧
      (∀ l₁ < numR, ∀ l₂ < nP, μ' (sr2lakptPTaCBC x.SC numR nP lay + (l₁ * nP + l₂)) =
        (sr2lagCodeS lay.mO (sr2lagPRep φ (sr2lakptDec lay.mO (g (l₁ * nP + l₂)))) : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX (sr2lakptPTaCBC x.SC numR nP lay) (numR * nP * 1)
        (sr2lakptPTaPB x.SC numR nP lay) a → μ' a = μ a := by
  have T := H.tabs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20,
    g21, g22, g23, g24, g25, g26, g27, g28, g29⟩ := H.geo
  obtain ⟨s1, s2, s3⟩ := H.scr
  have hB := H.hword
  have hPB : sr2lakptPTaPB x.SC numR nP lay = x.SC + sr2lakptPTTabs numR nP lay :=
    sr2lakptPTaPB_eq _ _ _ _
  have hpos := (sr2lakptPTWP_parts numR nP numJ lay).2.1
  have hz := Nat.zero_le (2 ^ (17 * lay.mO))
  have hTb : sr2lakptPTaCBC x.SC numR nP lay + numR * nP * 1 ≤ sr2lakptPTaPB x.SC numR nP lay := by
    rw [hPB]; unfold sr2lakptPTaCBC sr2lakptPTaWC sr2lakptPTaWSN sr2lakptPTaVSN sr2lakptPTaVIS
      sr2lakptPTaV0 sr2lakptPTaCAC sr2lakptPTaUC sr2lakptPTTabs; omega
  have hWB : sr2lakptPTaWC x.SC numR nP lay + numR * nP ≤ sr2lakptPTaCBC x.SC numR nP lay := by
    unfold sr2lakptPTaCBC; omega
  have hSC : x.SC ≤ sr2lakptPTaWC x.SC numR nP lay := by
    unfold sr2lakptPTaWC sr2lakptPTaWSN sr2lakptPTaVSN sr2lakptPTaVIS sr2lakptPTaV0 sr2lakptPTaCAC
      sr2lakptPTaUC; omega
  have := sr2lakptGa_fill (lim := lim) (P := P) hp hX hE hdiv hpow hlog (μ := μ) (n1 := numR)
    (n2 := nP) (nc := 1) (TAB := sr2lakptPTaCBC x.SC numR nP lay)
    (PB := sr2lakptPTaPB x.SC numR nP lay) (CTX := CTX) (A := x.MINO)
    (B := sr2lakptPTaWC x.SC numR nP lay) (G := 2 ^ (17 * lay.mO)) (g := g)
    (Hm := 2 ^ (17 * lay.mO))
    (h := fun c _ => sr2lagCodeS lay.mO (sr2lagPRep φ (sr2lakptDec lay.mO c))) (kA := 11) (kB := 27)
    (by omega) (by omega) (by omega) (by omega) (by rw [T.c18, g27]) T.c11 H.c27
    hg hgl
    (fun c hc i hi => by
      have := T.mino c hc
      rw [show x.MINO + (c * 1 + i) = x.MINO + c by omega, this])
    (fun c hc i _ => by
      have := sr2lakpt_codeS_lt lay.mO (sr2lagPRep φ (sr2lakptDec lay.mO c))
      rw [← pow_mul] at this; omega)
    (fun a ha => by
      unfold Sr2lakptPfOut
      rcases ha with ha | ha | ha <;> refine ⟨?_, ?_, ?_⟩ <;> omega)
    (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
    (le_trans (Nat.cast_le.mpr (by omega)) hB) hd
  refine this.mono le_rfl fun res μ' ⟨h0, hM, hO⟩ => ⟨h0, fun l₁ hl₁ l₂ hl₂ => ?_, hO⟩
  have := hM l₁ hl₁ l₂ hl₂ 0 (by omega)
  simpa using this

set_option maxHeartbeats 4000000 in
/-- **CKP** with the environment: the digits of the pure transporter of each `WC` word. -/
theorem sr2lakptPT_ckp {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    {lay : Sr2lakLay} {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR CTX : ℕ}
    {x : Sr2lakptCx} {μ : ℕ → ℤ}
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptGaE 12 27)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (H : Sr2lakptPTEnv lim μ CTX x lay φ π numR) (hd : d + 2 < lim.depth)
    {g : ℕ → ℕ}
    (hg : ∀ r < numR * nP, μ (sr2lakptPTaWC x.SC numR nP lay + r) = (g r : ℤ))
    (hgl : ∀ r < numR * nP, g r < 2 ^ (17 * lay.mO)) :
    Meets lim P p d [(numR : ℤ), (nP : ℤ), (lay.dZ : ℤ),
        (sr2lakptCKP x.O numR nP numJ lay.nB lay.dX : ℤ),
        (sr2lakptPTaPB x.SC numR nP lay : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T numR nP lay.dZ sr2lakptGaT)
      fun res μ' => res = 0 ∧
      (∀ l₁ < numR, ∀ l₂ < nP, ∀ i < lay.dZ,
        μ' (sr2lakptCKP x.O numR nP numJ lay.nB lay.dX + (l₁ * nP + l₂) * lay.dZ + i) =
          (sr2lakptDig (sr2lakptArgB (sr2lakptGP lay.mO lay.dZ (sr2lakptMat (sr2lakptNO φ)) (g (l₁ * nP + l₂)))
            (2 ^ (17 * lay.mO)) (17 ^ lay.dZ)) i : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX (sr2lakptCKP x.O numR nP numJ lay.nB lay.dX) (numR * nP * lay.dZ)
        (sr2lakptPTaPB x.SC numR nP lay) a → μ' a = μ a := by
  have T := H.tabs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20,
    g21, g22, g23, g24, g25, g26, g27, g28, g29⟩ := H.geo
  obtain ⟨s1, s2, s3⟩ := H.scr
  have hB := H.hword
  have hPB : sr2lakptPTaPB x.SC numR nP lay = x.SC + sr2lakptPTTabs numR nP lay :=
    sr2lakptPTaPB_eq _ _ _ _
  have hpos := (sr2lakptPTWP_parts numR nP numJ lay).2.2.2.1
  have hz := Nat.zero_le (2 ^ (17 * lay.mO))
  have hCK : sr2lakptCKP x.O numR nP numJ lay.nB lay.dX = x.O + 3 + 2 * (numR * nP) + numR * numJ +
      2 * (numR * nP * lay.nB) + numR * nP * lay.dX := rfl
  have hWB : sr2lakptPTaWC x.SC numR nP lay + numR * nP ≤ sr2lakptPTaPB x.SC numR nP lay := by
    rw [hPB]; unfold sr2lakptPTaWC sr2lakptPTaWSN sr2lakptPTaVSN sr2lakptPTaVIS
      sr2lakptPTaV0 sr2lakptPTaCAC sr2lakptPTaUC sr2lakptPTTabs; omega
  have hSC : x.SC ≤ sr2lakptPTaWC x.SC numR nP lay := by
    unfold sr2lakptPTaWC sr2lakptPTaWSN sr2lakptPTaVSN sr2lakptPTaVIS sr2lakptPTaV0 sr2lakptPTaCAC
      sr2lakptPTaUC; omega
  have := sr2lakptGa_fill (lim := lim) (P := P) hp hX hE hdiv hpow hlog (μ := μ) (n1 := numR)
    (n2 := nP) (nc := lay.dZ) (TAB := sr2lakptCKP x.O numR nP numJ lay.nB lay.dX)
    (PB := sr2lakptPTaPB x.SC numR nP lay) (CTX := CTX) (A := x.ARGO)
    (B := sr2lakptPTaWC x.SC numR nP lay) (G := 2 ^ (17 * lay.mO)) (g := g)
    (Hm := 17)
    (h := fun c i => sr2lakptDig (sr2lakptArgB (sr2lakptGP lay.mO lay.dZ (sr2lakptMat (sr2lakptNO φ)) c)
      (2 ^ (17 * lay.mO)) (17 ^ lay.dZ)) i) (kA := 12) (kB := 27)
    (by omega) (by omega) (by omega) (by omega) (by rw [T.c18, g27]) T.c12 H.c27
    hg hgl
    (fun c hc i hi => by
      have := T.argo c hc i hi
      rw [show x.ARGO + (c * lay.dZ + i) = x.ARGO + c * lay.dZ + i by omega, this])
    (fun c _ i _ => by have := sr2lakpt_dig_lt (sr2lakptArgB (sr2lakptGP lay.mO lay.dZ
      (sr2lakptMat (sr2lakptNO φ)) c) (2 ^ (17 * lay.mO)) (17 ^ lay.dZ)) i; omega)
    (fun a ha => by
      unfold Sr2lakptPfOut
      rcases ha with ha | ha | ha <;> refine ⟨?_, ?_, ?_⟩ <;> omega)
    (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
    (le_trans (Nat.cast_le.mpr (by omega)) hB) hd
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
# W16(a) affine kind RAM, point data: wrappers 3 (`ModSr2LayAffineKindRamFrPtsPtT3`)

Prefix `sr2lakptPT`. `keep3` (cells `CTX + 30 .. CTX + 32` may change: the Bn constants), flattening helpers,
the WSN wrapper with the semantic word.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset




/-! ## Helpers -/

theorem sr2lakptPT_dm {l₁ l₂ n : ℕ} (h : l₂ < n) : (l₁ * n + l₂) / n = l₁ ∧ (l₁ * n + l₂) % n = l₂ := by
  have hP : 0 < n := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt h, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

/-- `(l₁, l₂)` form to the flat form. -/
theorem sr2lakptPT_toflat {μ : ℕ → ℤ} {A n1 n2 m : ℕ} {f : ℕ → ℕ → ℕ → ℕ}
    (h : ∀ l₁ < n1, ∀ l₂ < n2, ∀ s < m, μ (A + (l₁ * n2 + l₂) * m + s) = (f l₁ l₂ s : ℤ)) :
    ∀ r < n1 * n2, ∀ s < m, μ (A + (r * m + s)) = (f (r / n2) (r % n2) s : ℤ) := by
  intro r hr s hs
  have hP : 0 < n2 := by
    rcases Nat.eq_zero_or_pos n2 with h0 | h0
    · subst h0; simp at hr
    · exact h0
  have h1 : r / n2 < n1 := by rw [Nat.div_lt_iff_lt_mul hP]; omega
  have := h (r / n2) h1 (r % n2) (Nat.mod_lt _ hP) s hs
  rw [Nat.div_add_mod' r n2] at this
  rw [show A + (r * m + s) = A + r * m + s by omega]
  exact this

/-- One-column version. -/
theorem sr2lakptPT_toflat1 {μ : ℕ → ℤ} {A n1 n2 : ℕ} {f : ℕ → ℕ → ℕ}
    (h : ∀ l₁ < n1, ∀ l₂ < n2, μ (A + (l₁ * n2 + l₂)) = (f l₁ l₂ : ℤ)) :
    ∀ r < n1 * n2, μ (A + r) = (f (r / n2) (r % n2) : ℤ) := by
  intro r hr
  have hP : 0 < n2 := by
    rcases Nat.eq_zero_or_pos n2 with h0 | h0
    · subst h0; simp at hr
    · exact h0
  have h1 : r / n2 < n1 := by rw [Nat.div_lt_iff_lt_mul hP]; omega
  have := h (r / n2) h1 (r % n2) (Nat.mod_lt _ hP)
  rw [Nat.div_add_mod' r n2] at this
  exact this

/-! ## WSN -/

/-- The shifted omitted word `w' = O (-CX u) 0 v` of the point `(l₁, l₂)`: site number at `s`. -/
def sr2lakptPTw {lay : Sr2lakLay} (φ : Sr2lakDig lay) (l₁ l₂ s : ℕ) : ℕ :=
  if h : s < lay.mO then
    sr2lakptW (((sr2lagAct φ).O (-(sr2lagCX φ (sr2lagU φ l₁ l₂))) 0 (sr2lagV φ l₁ l₂)) ⟨s, h⟩) else 0

def sr2lakptPTcxv {lay : Sr2lakLay} (φ : Sr2lakDig lay) (nP r l : ℕ) : ℕ :=
  if h : l < lay.dX then (sr2lagCX φ (sr2lagU φ (r / nP) (r % nP)) ⟨l, h⟩).val else 0

def sr2lakptPTvsv {lay : Sr2lakLay} (φ : Sr2lakDig lay) (nP r s : ℕ) : ℕ :=
  if h : s < lay.mO then sr2lakptW (sr2lagV φ (r / nP) (r % nP) ⟨s, h⟩) else 0

set_option maxHeartbeats 16000000 in
/-- **WSN** with the environment: the shifted word's site numbers. -/
theorem sr2lakptPT_wsn {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    {lay : Sr2lakLay} {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR CTX : ℕ}
    {x : Sr2lakptCx} {μ : ℕ → ℤ}
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptWsE 23 25 35)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (H : Sr2lakptPTEnv lim μ CTX x lay φ π numR) (hd : d + 2 < lim.depth)
    (hCX : ∀ l₁ < numR, ∀ l₂ < nP, ∀ i (hi : i < lay.dX),
      μ (sr2lakptCXP x.O numR nP numJ lay.nB + (l₁ * nP + l₂) * lay.dX + i) =
        ((sr2lagCX φ (sr2lagU φ l₁ l₂) ⟨i, hi⟩).val : ℤ))
    (hVS : ∀ l₁ < numR, ∀ l₂ < nP, ∀ s (hs : s < lay.mO),
      μ (sr2lakptPTaVSN x.SC numR nP lay + (l₁ * nP + l₂) * lay.mO + s) =
        (sr2lakptW (sr2lagV φ l₁ l₂ ⟨s, hs⟩) : ℤ)) :
    Meets lim P p d [(numR : ℤ), (nP : ℤ), (lay.mO : ℤ), (sr2lakptPTaWSN x.SC numR nP lay : ℤ),
        (sr2lakptPTaPB x.SC numR nP lay : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T numR nP lay.mO (sr2lakptWsT lay.dX))
      fun res μ' => res = 0 ∧
      (∀ l₁ < numR, ∀ l₂ < nP, ∀ s < lay.mO,
        μ' (sr2lakptPTaWSN x.SC numR nP lay + (l₁ * nP + l₂) * lay.mO + s) =
          (sr2lakptPTw φ l₁ l₂ s : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX (sr2lakptPTaWSN x.SC numR nP lay) (numR * nP * lay.mO)
        (sr2lakptPTaPB x.SC numR nP lay) a → μ' a = μ a := by
  have T := H.tabs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20,
    g21, g22, g23, g24, g25, g26, g27, g28, g29⟩ := H.geo
  obtain ⟨s1, s2, s3⟩ := H.scr
  have hB := H.hword
  have hPB : sr2lakptPTaPB x.SC numR nP lay = x.SC + sr2lakptPTTabs numR nP lay :=
    sr2lakptPTaPB_eq _ _ _ _
  have hpos := (sr2lakptPTWP_parts numR nP numJ lay).2.2.2.2
  have hCXP : sr2lakptCXP x.O numR nP numJ lay.nB = x.O + 3 + 2 * (numR * nP) + numR * numJ +
      2 * (numR * nP * lay.nB) := rfl
  have h1 := Nat.one_le_two_pow (n := 17 * lay.mF)
  have hdX : lay.dX ≤ 2 ^ (17 * lay.mF) * lay.dX := Nat.le_mul_of_pos_left _ (by omega)
  have hVN : sr2lakptPTaVSN x.SC numR nP lay + numR * nP * lay.mO ≤ sr2lakptPTaWSN x.SC numR nP lay := by
    unfold sr2lakptPTaWSN; omega
  have hTb : sr2lakptPTaWSN x.SC numR nP lay + numR * nP * lay.mO ≤ sr2lakptPTaPB x.SC numR nP lay := by
    rw [hPB]; unfold sr2lakptPTaWSN sr2lakptPTaVSN sr2lakptPTaVIS sr2lakptPTaV0
      sr2lakptPTaCAC sr2lakptPTaUC sr2lakptPTTabs; omega
  have hSC : x.SC ≤ sr2lakptPTaVSN x.SC numR nP lay := by
    unfold sr2lakptPTaVSN sr2lakptPTaVIS sr2lakptPTaV0 sr2lakptPTaCAC sr2lakptPTaUC; omega
  have hSCW : x.SC ≤ sr2lakptPTaWSN x.SC numR nP lay := by omega
  have hCXf := sr2lakptPT_toflat (f := fun l₁ l₂ i =>
      if h : i < lay.dX then (sr2lagCX φ (sr2lagU φ l₁ l₂) ⟨i, h⟩).val else 0) (n1 := numR) (n2 := nP)
    (m := lay.dX) (A := sr2lakptCXP x.O numR nP numJ lay.nB) (μ := μ)
    (fun l₁ hl₁ l₂ hl₂ i hi => by rw [hCX l₁ hl₁ l₂ hl₂ i hi, dif_pos hi])
  have hVSf := sr2lakptPT_toflat (f := fun l₁ l₂ s =>
      if h : s < lay.mO then sr2lakptW (sr2lagV φ l₁ l₂ ⟨s, h⟩) else 0) (n1 := numR) (n2 := nP)
    (m := lay.mO) (A := sr2lakptPTaVSN x.SC numR nP lay) (μ := μ)
    (fun l₁ hl₁ l₂ hl₂ s hs => by rw [hVS l₁ hl₁ l₂ hl₂ s hs, dif_pos hs])
  have := sr2lakptWs_fill (lim := lim) (P := P) hp hX hE hdiv hpow hlog (μ := μ) (n1 := numR) (n2 := nP)
    (nc := lay.mO) (TAB := sr2lakptPTaWSN x.SC numR nP lay) (PB := sr2lakptPTaPB x.SC numR nP lay)
    (CTX := CTX) (dX := lay.dX) (SH := x.SH) (NFO := x.NFO) (CXP := sr2lakptCXP x.O numR nP numJ lay.nB)
    (VSN := sr2lakptPTaVSN x.SC numR nP lay)
    (nf := fun s l => sr2lakptMat (sr2lakptNFO φ) s l)
    (cx := fun r l => sr2lakptPTcxv φ nP r l) (vs := fun r s => sr2lakptPTvsv φ nP r s)
    (kC := 23) (kV := 25) (kD := 35)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [T.c18, g27]) H.c35 T.c14 H.c23 H.c25 T.c6
    (fun s hs l hl => by
      have := T.nfo s hs l hl
      rw [show x.NFO + (s * lay.dX + l) = x.NFO + s * lay.dX + l by omega, this])
    (fun s _ l _ => sr2lakpt_mat_lt _ s l)
    (fun r hr l hl => by
      have := hCXf r hr l hl
      unfold sr2lakptPTcxv; rw [dif_pos hl]; rw [dif_pos hl] at this; exact this)
    (fun r hr l hl => by
      unfold sr2lakptPTcxv; split_ifs
      exact ZMod.val_lt _)
    (fun r hr s hs => by
      have := hVSf r hr s hs
      unfold sr2lakptPTvsv; rw [dif_pos hs]
      rw [show sr2lakptPTaVSN x.SC numR nP lay + (r * lay.mO + s) =
        sr2lakptPTaVSN x.SC numR nP lay + (r * lay.mO + s) from rfl]
      rw [dif_pos hs] at this; exact this)
    (fun r hr s hs => by
      unfold sr2lakptPTvsv; split_ifs
      exact sr2lakptW_lt _)
    T.sh
    (fun a ha => by
      unfold Sr2lakptPfOut
      rcases ha with ha | ha | ha | ha | ha <;> refine ⟨?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega) hTb (by omega) (by omega)
    (by omega) (le_trans (Nat.cast_le.mpr (by omega)) hB) hd
  refine this.mono le_rfl fun res μ' ⟨h0, hM, hO⟩ => ⟨h0, fun l₁ hl₁ l₂ hl₂ s hs => ?_, hO⟩
  have := hM l₁ hl₁ l₂ hl₂ s hs
  obtain ⟨e1, e2⟩ := sr2lakptPT_dm (l₁ := l₁) hl₂
  rw [this]
  beta_reduce
  unfold sr2lakptPTw
  rw [dif_pos hs, sr2lakptWs_word φ (sr2lagCX φ (sr2lagU φ l₁ l₂)) (sr2lagV φ l₁ l₂) ⟨s, hs⟩]
  have hc : (fun l => sr2lakptPTcxv φ nP (l₁ * nP + l₂) l) =
      fun l => if h : l < lay.dX then (sr2lagCX φ (sr2lagU φ l₁ l₂) ⟨l, h⟩).val else 0 := by
    funext l; unfold sr2lakptPTcxv; rw [e1, e2]
  have hv : sr2lakptPTvsv φ nP (l₁ * nP + l₂) s = sr2lakptW (sr2lagV φ l₁ l₂ ⟨s, hs⟩) := by
    unfold sr2lakptPTvsv; rw [e1, e2, dif_pos hs]
  rw [hv]
  have : (∑ l ∈ range lay.dX, sr2lakptMat (sr2lakptNFO φ) s l * sr2lakptPTcxv φ nP (l₁ * nP + l₂) l) =
      ∑ l ∈ range lay.dX, sr2lakptMat (sr2lakptNFO φ) s l *
        (if h : l < lay.dX then (sr2lagCX φ (sr2lagU φ l₁ l₂) ⟨l, h⟩).val else 0) := by
    refine sum_congr rfl fun l _ => ?_
    rw [congrFun hc l]
  rw [this]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, point data: semantic bridges (`ModSr2LayAffineKindRamFrPtsPtT4`)

Prefix `sr2lakptPT`. The shifted word `w' = O (-CX u) 0 v` of the point `(l₁, l₂)` and its code,
the pure representative and the canonical `k` (bridges from the WSN/WC/CBC/CKP tables to the frame data).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Br

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- The shifted omitted word. -/
def sr2lakptPTwd (l₁ l₂ : ℕ) : SrSites17 lay.mO :=
  (sr2lagAct φ).O (-(sr2lagCX φ (sr2lagU φ l₁ l₂))) 0 (sr2lagV φ l₁ l₂)

theorem sr2lakptPTw_eq (l₁ l₂ : ℕ) :
    sr2lakptPTw φ l₁ l₂ = sr2lakptSN (sr2lakptPTwd φ l₁ l₂) := by
  funext s; unfold sr2lakptPTw sr2lakptSN sr2lakptPTwd; rfl

theorem sr2lakptPTw_lt (l₁ l₂ s : ℕ) : sr2lakptPTw φ l₁ l₂ s < 2 ^ 17 := by
  unfold sr2lakptPTw; split_ifs
  · exact sr2lakptW_lt _
  · omega

/-- The code of the WSN row. -/
theorem sr2lakptPTw_nms (l₁ l₂ : ℕ) :
    sr2lakptNmS (fun _ => 17) (sr2lakptPTw φ l₁ l₂) lay.mO =
      sr2lagCodeS lay.mO (sr2lakptPTwd φ l₁ l₂) := by
  rw [sr2lakptPTw_eq, sr2lakpt_NmS17]

theorem sr2lakptPTwd_lt (l₁ l₂ : ℕ) :
    sr2lagCodeS lay.mO (sr2lakptPTwd φ l₁ l₂) < 2 ^ (17 * lay.mO) := by
  have := sr2lakpt_codeS_lt lay.mO (sr2lakptPTwd φ l₁ l₂)
  rwa [← pow_mul] at this

/-- The CBC entry is the code of `CB`. -/
theorem sr2lakptPTwd_cb (l₁ l₂ : ℕ) :
    sr2lagCodeS lay.mO (sr2lagPRep φ (sr2lakptDec lay.mO (sr2lagCodeS lay.mO (sr2lakptPTwd φ l₁ l₂)))) =
      sr2lagCodeS lay.mO (sr2lagCB φ (sr2lagU φ l₁ l₂) (sr2lagV φ l₁ l₂)) := by
  rw [sr2lakpt_dec_code, sr2lakpt_CB]
  rfl

/-- The CKP digits are those of `CK`. -/
theorem sr2lakptPTwd_ck (l₁ l₂ : ℕ) (i : Fin lay.dZ) :
    sr2lakptDig (sr2lakptArgB (sr2lakptGP lay.mO lay.dZ (sr2lakptMat (sr2lakptNO φ))
      (sr2lagCodeS lay.mO (sr2lakptPTwd φ l₁ l₂))) (2 ^ (17 * lay.mO)) (17 ^ lay.dZ)) i.val =
      (sr2lagCK φ (sr2lagU φ l₁ l₂) (sr2lagV φ l₁ l₂) i).val :=
  sr2lakpt_glob_pureK φ _ _ i

end Br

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
# W16(a) affine kind RAM, point data: wrappers 4 (`ModSr2LayAffineKindRamFrPtsPtT6`)

Prefix `sr2lakptPT`. Wrappers YB and KB (the output tables `YB`, `KB` below `CTX`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option maxHeartbeats 16000000 in
/-- **YB** with the environment: the local names of the pure representatives. -/
theorem sr2lakptPT_yb {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    {lay : Sr2lakLay} {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR CTX : ℕ}
    {x : Sr2lakptCx} {μ : ℕ → ℤ}
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptYbE lay 29)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (H : Sr2lakptPTEnv lim μ CTX x lay φ π numR) (hd : d + 2 < lim.depth)
    {cb : ℕ → ℕ}
    (hcb : ∀ r < numR * nP, μ (sr2lakptPTaCBC x.SC numR nP lay + r) = (cb r : ℤ))
    (hcbl : ∀ r < numR * nP, cb r < (2 ^ 17) ^ lay.mO) :
    Meets lim P p d [(numR : ℤ), (nP : ℤ), (lay.nB : ℤ), (sr2lakptYB x.O numR nP numJ : ℤ),
        (sr2lakptPTaPB x.SC numR nP lay : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T numR nP lay.nB (sr2lakptYbT lay))
      fun res μ' => res = 0 ∧
      (∀ l₁ < numR, ∀ l₂ < nP, ∀ β < lay.nB,
        μ' (sr2lakptYB x.O numR nP numJ + (l₁ * nP + l₂) * lay.nB + β) =
          (sr2lakptNmB (sr2lakptDec lay.mO (cb (l₁ * nP + l₂))) β : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX (sr2lakptYB x.O numR nP numJ) (numR * nP * lay.nB)
        (sr2lakptPTaPB x.SC numR nP lay) a → μ' a = μ a := by
  have T := H.tabs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20,
    g21, g22, g23, g24, g25, g26, g27, g28, g29⟩ := H.geo
  obtain ⟨s1, s2, s3⟩ := H.scr
  have hB := H.hword
  have hPB : sr2lakptPTaPB x.SC numR nP lay = x.SC + sr2lakptPTTabs numR nP lay :=
    sr2lakptPTaPB_eq _ _ _ _
  have hYB : sr2lakptYB x.O numR nP numJ = x.O + 3 + 2 * (numR * nP) + numR * numJ := rfl
  have hWK : sr2lakptKyW lay ≤ sr2lakptPTWP numR nP numJ lay := by
    unfold sr2lakptPTWP; simp only []; omega
  have hCB : sr2lakptPTaCBC x.SC numR nP lay + numR * nP ≤ sr2lakptPTaPB x.SC numR nP lay := by
    rw [hPB]; unfold sr2lakptPTaCBC sr2lakptPTaWC sr2lakptPTaWSN sr2lakptPTaVSN sr2lakptPTaVIS
      sr2lakptPTaV0 sr2lakptPTaCAC sr2lakptPTaUC sr2lakptPTTabs; omega
  have hSC : x.SC ≤ sr2lakptPTaCBC x.SC numR nP lay := by
    unfold sr2lakptPTaCBC sr2lakptPTaWC sr2lakptPTaWSN sr2lakptPTaVSN sr2lakptPTaVIS sr2lakptPTaV0
      sr2lakptPTaCAC sr2lakptPTaUC; omega
  have hLen := sr2lakqk_lay_len lay
  have := sr2lakptYb_fill (lim := lim) (P := P) hp hX hE hdiv hpow hlog (μ := μ) (n1 := numR) (n2 := nP)
    (TAB := sr2lakptYB x.O numR nP numJ) (PB := sr2lakptPTaPB x.SC numR nP lay) (CTX := CTX)
    (CB := sr2lakptPTaCBC x.SC numR nP lay) (LAY := x.LAY) (cb := cb) (kB := 29)
    (by omega) (by omega) (by rw [T.c18, g27]) T.c2 H.c29 hcb hcbl T.hlay
    (fun a ha => by
      unfold Sr2lakptPfOut
      rcases ha with ha | ha | ha <;> refine ⟨?_, ?_, ?_⟩ <;> omega)
    (by omega) hCB (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega) H.hty
    (le_trans (Nat.cast_le.mpr (by omega)) hB) hd
  exact this

set_option maxHeartbeats 16000000 in
/-- **KB** with the environment: the local keys of the donors. -/
theorem sr2lakptPT_kb {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    {lay : Sr2lakLay} {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR CTX : ℕ}
    {x : Sr2lakptCx} {μ : ℕ → ℤ}
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptKbE lay 23)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (H : Sr2lakptPTEnv lim μ CTX x lay φ π numR) (hd : d + 2 < lim.depth)
    (hcx : ∀ v < numR, ∀ a < nP, ∀ i (h : i < lay.dX),
      μ (sr2lakptCXP x.O numR nP numJ lay.nB + (v * nP + a) * lay.dX + i) =
        ((sr2lagCX φ (sr2lagU φ v a) ⟨i, h⟩).val : ℤ)) :
    Meets lim P p d [(numR : ℤ), (nP : ℤ), (lay.nB : ℤ), (sr2lakptKB x.O numR nP numJ lay.nB : ℤ),
        (sr2lakptPTaPB x.SC numR nP lay : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T numR nP lay.nB (sr2lakptKbETX lay (sr2lakptPTXc lay) (sr2lakptPTB numR nP numJ lay)))
      fun res μ' => res = 0 ∧
      (∀ l₁ < numR, ∀ l₂ < nP, ∀ β < lay.nB,
        μ' (sr2lakptKB x.O numR nP numJ lay.nB + (l₁ * nP + l₂) * lay.nB + β) =
          (sr2lakptK lay φ l₁ l₂ β : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX (sr2lakptKB x.O numR nP numJ lay.nB) (numR * nP * lay.nB)
        (sr2lakptPTaPB x.SC numR nP lay) a → μ' a = μ a := by
  have T := H.tabs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20,
    g21, g22, g23, g24, g25, g26, g27, g28, g29⟩ := H.geo
  obtain ⟨s1, s2, s3⟩ := H.scr
  have hB := H.hword
  have hPB : sr2lakptPTaPB x.SC numR nP lay = x.SC + sr2lakptPTTabs numR nP lay :=
    sr2lakptPTaPB_eq _ _ _ _
  have hKB : sr2lakptKB x.O numR nP numJ lay.nB = x.O + 3 + 2 * (numR * nP) + numR * numJ +
      numR * nP * lay.nB := rfl
  have hCXP : sr2lakptCXP x.O numR nP numJ lay.nB = x.O + 3 + 2 * (numR * nP) + numR * numJ +
      2 * (numR * nP * lay.nB) := rfl
  have hBge := sr2lakptPTB_ge numR nP numJ lay
  have hXd := sr2lakptPTXc_def lay
  have hBpw := sr2lakptPTB_pw numR nP numJ lay
  have hp1 := Nat.zero_le (2 ^ lay.US)
  have hp2 := Nat.zero_le (2 ^ lay.UT)
  have hXB := sr2lakptPTXc_le_B numR nP numJ lay
  have hWP := sr2lakptPTWP_ge numR nP numJ lay
  have hLen := sr2lakqk_lay_len lay
  have hPBge : x.SC ≤ sr2lakptPTaPB x.SC numR nP lay := by rw [hPB]; omega
  have := sr2lakptKb_fill (lay := lay) φ (lim := lim) (P := P) hp hX hE hdiv hpow hlog (μ := μ)
    (n1 := numR) (n2 := nP) (TAB := sr2lakptKB x.O numR nP numJ lay.nB)
    (PB := sr2lakptPTaPB x.SC numR nP lay) (CTX := CTX) (LAY := x.LAY) (FR := x.FR) (MT := x.MT)
    (CXP := sr2lakptCXP x.O numR nP numJ lay.nB) (R := x.R) (B := sr2lakptPTB numR nP numJ lay)
    (Xc := sr2lakptPTXc lay) (kC := 23)
    T.c2 T.c3 T.c7 (by rw [T.c18, g27]) H.c23 T.hlay T.hfr T.mt hcx H.hty
    (fun a ha => by
      have hF := T.hfrB; have hL := g1
      unfold Sr2lakptPfOut
      rcases ha with ha | ha | ha | ha | ha <;> refine ⟨?_, ?_, ?_⟩ <;> omega)
    (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) H.hJT (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
    (le_trans (Nat.cast_le.mpr (by omega)) hB) hd
  exact this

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
# W16(a) affine kind RAM, point data: wrappers 5 (`ModSr2LayAffineKindRamFrPtsPtT7`)

Prefix `sr2lakptPT`. Numeric helpers (`binb`, `ge2`, rank bounds) and the wrappers OUTER, RPRE, MPRE of the bin and
`mpre` fills (with the environment).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The bin-fill bound `hA` in the additive form. -/
theorem sr2lakptPT_binb {x E N Wd R k M : ℕ} (hx : x ≤ N) (hR : R ≤ M) (hk : k ≤ M) :
    ((x % 2 ^ E) * (N / Wd + 1) + x / Wd) * R + k ≤ (2 ^ E + 1) * (N + 1) * (M + 1) := by
  have h1 : x % 2 ^ E ≤ 2 ^ E := (Nat.mod_lt _ (by positivity)).le
  have h2 : N / Wd ≤ N := Nat.div_le_self _ _
  have h3 : x / Wd ≤ N := le_trans (Nat.div_le_self _ _) hx
  have h5 : (x % 2 ^ E) * (N / Wd + 1) ≤ 2 ^ E * (N + 1) := Nat.mul_le_mul h1 (by omega)
  have h6 : (2 ^ E + 1) * (N + 1) = 2 ^ E * (N + 1) + (N + 1) := by ring
  have h4 : ((x % 2 ^ E) * (N / Wd + 1) + x / Wd) + 1 ≤ (2 ^ E + 1) * (N + 1) := by omega
  calc ((x % 2 ^ E) * (N / Wd + 1) + x / Wd) * R + k
      ≤ ((x % 2 ^ E) * (N / Wd + 1) + x / Wd) * M + M := Nat.add_le_add (Nat.mul_le_mul_left _ hR) hk
    _ = (((x % 2 ^ E) * (N / Wd + 1) + x / Wd) + 1) * M := by ring
    _ ≤ (2 ^ E + 1) * (N + 1) * M := Nat.mul_le_mul_right _ h4
    _ ≤ (2 ^ E + 1) * (N + 1) * (M + 1) := Nat.mul_le_mul_left _ (by omega)

theorem sr2lakptPT_binM {E N Wd R M : ℕ} (hR : R ≤ M) :
    2 ^ E * (N / Wd + 1) * R ≤ (2 ^ E + 1) * (N + 1) * (M + 1) := by
  have : 2 ^ E * (N / Wd + 1) ≤ (2 ^ E + 1) * (N + 1) :=
    Nat.mul_le_mul (by omega) (by have := Nat.div_le_self N Wd; omega)
  exact Nat.mul_le_mul this (by omega)

/-- More lower bounds of `B`, one by one. -/
theorem sr2lakptPTB_ge2 (numR nP numJ : ℕ) (lay : Sr2lakLay) :
    lay.srcW ≤ sr2lakptPTB numR nP numJ lay ∧ lay.tgtW ≤ sr2lakptPTB numR nP numJ lay ∧
    2 ^ (17 * lay.mF) ≤ sr2lakptPTB numR nP numJ lay ∧ 2 ^ (17 * lay.mO) ≤ sr2lakptPTB numR nP numJ lay ∧
    sr2lagRKr lay ≤ sr2lakptPTB numR nP numJ lay ∧
    (2 ^ lay.US + 1) * (nP + 1) * (2 ^ (17 * lay.mF) + 1) ≤ sr2lakptPTB numR nP numJ lay ∧
    (2 ^ lay.UT + 1) * (numR + 1) * (sr2lagRKr lay + 2 ^ (17 * lay.mO) + 1) ≤
      sr2lakptPTB numR nP numJ lay ∧
    (numJ + 1) * sr2lakptPMQ lay ≤ sr2lakptPTB numR nP numJ lay := by
  unfold sr2lakptPTB
  have h1 := Nat.zero_le (numR * nP)
  have h2 := Nat.zero_le (numR * numJ)
  have h3 := Nat.zero_le (lay.labS * lay.labT)
  have h4 := Nat.zero_le (2 ^ lay.US)
  have h5 := Nat.zero_le (2 ^ lay.UT)
  have h6 := Nat.zero_le ((numJ + 1) * sr2lakptPMQ lay)
  have h7 := Nat.zero_le ((2 ^ lay.US + 1) * (nP + 1) * (2 ^ (17 * lay.mF) + 1))
  have h8 := Nat.zero_le ((2 ^ lay.UT + 1) * (numR + 1) * (sr2lagRKr lay + 2 ^ (17 * lay.mO) + 1))
  have h9 := Nat.zero_le (2 ^ (17 * lay.mF))
  have h10 := Nat.zero_le (2 ^ (17 * lay.mO))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem sr2lakptPT_rankA_le {lay : Sr2lakLay} (φ : Sr2lakDig lay) (u : SrSites17 lay.mF) :
    sr2lagRankA φ u ≤ 2 ^ (17 * lay.mF) := by
  rw [← sr2lakpt_rk_rankA φ u]
  have h1 := sr2lakpt_rkCnt_le (sr2lakptRkG φ) (sr2lagCodeS lay.mF (sr2lagCA φ u))
  have h2 := sr2lakpt_codeS_lt lay.mF (sr2lagCA φ u)
  rw [← pow_mul] at h2
  omega

theorem sr2lakptPT_rankB_le {lay : Sr2lakLay} (φ : Sr2lakDig lay) (b : SrSites17 lay.mO) :
    sr2lagRankB φ b ≤ 2 ^ (17 * lay.mO) := by
  rw [← sr2lakpt_rb_rankB φ b]
  have h1 := sr2lakpt_rbC_le (sr2lakptRbG φ) (sr2lakptRbK lay) (sr2lagCodeS lay.mO b)
    (sr2lakptRbK lay (sr2lagCodeS lay.mO b))
  have h2 := sr2lakpt_codeS_lt lay.mO b
  rw [← pow_mul] at h2
  omega


theorem sr2lakptPT_hdr {μ : ℕ → ℤ} {LAY : ℕ} {lay : Sr2lakLay} (h : Seg μ LAY (sr2lakqLay lay)) :
    μ (LAY + 8) = (lay.mF : ℤ) ∧ μ (LAY + 18) = (lay.labS : ℤ) ∧ μ (LAY + 19) = (lay.labT : ℤ) ∧
    μ (LAY + 21) = (lay.US : ℤ) ∧ μ (LAY + 22) = (lay.OS : ℤ) ∧ μ (LAY + 23) = (lay.FS : ℤ) ∧
    μ (LAY + 24) = (lay.UT : ℤ) ∧ μ (LAY + 25) = (lay.OT : ℤ) ∧ μ (LAY + 26) = (lay.FT : ℤ) := by
  have hlen : 28 ≤ (sr2lakqLay lay).length := by rw [sr2lakqk_lay_len]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := h.get (i := 8) (by omega); simpa [sr2lakqLay, sr2lakqHdr] using this
  · have := h.get (i := 18) (by omega); simpa [sr2lakqLay, sr2lakqHdr] using this
  · have := h.get (i := 19) (by omega); simpa [sr2lakqLay, sr2lakqHdr] using this
  · have := h.get (i := 21) (by omega); simpa [sr2lakqLay, sr2lakqHdr] using this
  · have := h.get (i := 22) (by omega); simpa [sr2lakqLay, sr2lakqHdr] using this
  · have := h.get (i := 23) (by omega); simpa [sr2lakqLay, sr2lakqHdr] using this
  · have := h.get (i := 24) (by omega); simpa [sr2lakqLay, sr2lakqHdr] using this
  · have := h.get (i := 25) (by omega); simpa [sr2lakqLay, sr2lakqHdr] using this
  · have := h.get (i := 26) (by omega); simpa [sr2lakqLay, sr2lakqHdr] using this

theorem sr2lakptPT_RKr_pos (lay : Sr2lakLay) : 1 ≤ sr2lagRKr lay := by
  unfold sr2lagRKr
  refine Nat.mul_pos (by positivity) (Finset.prod_pos fun β _ => ?_)
  split_ifs
  · unfold sr2lagNOrb
    exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  · exact Nat.one_pos

theorem sr2lakptPT_repsX_pos {lay : Sr2lakLay} (φ : Sr2lakDig lay) : 1 ≤ (sr2lagRepsX φ).card := by
  unfold sr2lagRepsX
  exact Finset.card_pos.mpr (Finset.univ_nonempty.image _)


set_option maxHeartbeats 16000000 in
/-- **OUTER** with the environment (`kx = 1`, `E = US`). -/
theorem sr2lakptPT_outer {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    {lay : Sr2lakLay} {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR CTX : ℕ}
    {x : Sr2lakptCx} {μ : ℕ → ℤ}
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptBnE 1 30 18 31 32 10 24)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (H : Sr2lakptPTEnv lim μ CTX x lay φ π numR) (hd : d + 2 < lim.depth)
    (hc30 : μ (CTX + 30) = (lay.US : ℤ)) (hc31 : μ (CTX + 31) = (lay.srcW : ℤ))
    (hc32 : μ (CTX + 32) = ((sr2lagRepsX φ).card : ℤ))
    (hCA : ∀ r < numR * nP, μ (sr2lakptPTaCAC x.SC numR nP lay + r) =
      (sr2lagCodeS lay.mF (sr2lagCA φ (sr2lagU φ (r / nP) (r % nP))) : ℤ)) :
    Meets lim P p d [(numR : ℤ), (nP : ℤ), (1 : ℤ), ((x.O + 3 : ℕ) : ℤ),
        (sr2lakptPTaPB x.SC numR nP lay : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T numR nP 1 (sr2lakptBnT (sr2lakptPTB numR nP numJ lay) lay.US))
      fun res μ' => res = 0 ∧
      (∀ l₁ < numR, ∀ l₂ < nP, μ' (x.O + 3 + (l₁ * nP + l₂)) =
        (sr2lakptBnV l₂ lay.US nP lay.srcW (sr2lagRepsX φ).card
          (sr2lagRankA φ (sr2lagU φ l₁ l₂)) : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX (x.O + 3) (numR * nP * 1) (sr2lakptPTaPB x.SC numR nP lay) a →
        μ' a = μ a := by
  have T := H.tabs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20,
    g21, g22, g23, g24, g25, g26, g27, g28, g29⟩ := H.geo
  obtain ⟨s1, s2, s3⟩ := H.scr
  have hB := H.hword
  have hPB : sr2lakptPTaPB x.SC numR nP lay = x.SC + sr2lakptPTTabs numR nP lay :=
    sr2lakptPTaPB_eq _ _ _ _
  have hBge := sr2lakptPTB_ge numR nP numJ lay
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩ := sr2lakptPTB_ge2 numR nP numJ lay
  have hXd := sr2lakptPTXc_def lay
  have hBpw := sr2lakptPTB_pw numR nP numJ lay
  have hXB := sr2lakptPTXc_le_B numR nP numJ lay
  have hWP := sr2lakptPTWP_ge numR nP numJ lay
  have hp1 := Nat.zero_le (2 ^ lay.US)
  have hp2 := Nat.zero_le (2 ^ lay.UT)
  have hp3 := Nat.zero_le (2 ^ (17 * lay.mO))
  have hp4 := Nat.zero_le (2 ^ (17 * lay.mF))
  have hcard : sr2lakptRkCnt (sr2lakptRkG φ) (2 ^ (17 * lay.mF)) = (sr2lagRepsX φ).card := by
    rw [pow_mul]; exact sr2lakpt_rk_card φ
  have hcardle : (sr2lagRepsX φ).card ≤ 2 ^ (17 * lay.mF) := by
    rw [← hcard]; exact sr2lakpt_rkCnt_le _ _
  have hsW : 0 < lay.srcW := by unfold Sr2lakLay.srcW Sr2lakLay.labS; positivity
  have hiRKA := T.iRKA
  unfold Sr2lakptIn sr2lakptCxN at hiRKA
  have hCB : sr2lakptPTaCAC x.SC numR nP lay + numR * nP ≤ sr2lakptPTaPB x.SC numR nP lay := by
    rw [hPB]; unfold sr2lakptPTaCAC sr2lakptPTaUC sr2lakptPTTabs; omega
  have hSC : x.SC ≤ sr2lakptPTaCAC x.SC numR nP lay := by
    unfold sr2lakptPTaCAC sr2lakptPTaUC; omega
  have hPBge : x.SC ≤ sr2lakptPTaPB x.SC numR nP lay := by rw [hPB]; omega
  have hgl : ∀ r < numR * nP, sr2lagCodeS lay.mF (sr2lagCA φ (sr2lagU φ (r / nP) (r % nP))) <
      2 ^ (17 * lay.mF) := fun r hr => by
    have := sr2lakpt_codeS_lt lay.mF (sr2lagCA φ (sr2lagU φ (r / nP) (r % nP)))
    rwa [← pow_mul] at this
  have hkA : ∀ r < numR * nP, μ (x.RKA + sr2lagCodeS lay.mF (sr2lagCA φ (sr2lagU φ (r / nP) (r % nP)))) =
      ((sr2lagRankA φ (sr2lagU φ (r / nP) (r % nP)) : ℕ) : ℤ) := fun r hr => by
    rw [T.rka _ (le_of_lt (hgl r hr)), sr2lakpt_rk_rankA φ]
  have := sr2lakptBn_fill (lim := lim) (P := P) hp hX hE hdiv hpow hlog (μ := μ)
    (n1 := numR) (n2 := nP) (TAB := x.O + 3) (PB := sr2lakptPTaPB x.SC numR nP lay) (CTX := CTX)
    (E := lay.US) (N := nP) (Wd := lay.srcW) (R := (sr2lagRepsX φ).card) (RK := x.RKA)
    (BB := sr2lakptPTaCAC x.SC numR nP lay) (GN := 2 ^ (17 * lay.mF))
    (B := sr2lakptPTB numR nP numJ lay) (Xc := sr2lakptPTXc lay)
    (g := fun r => sr2lagCodeS lay.mF (sr2lagCA φ (sr2lagU φ (r / nP) (r % nP))))
    (k := fun r => sr2lagRankA φ (sr2lagU φ (r / nP) (r % nP)))
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [T.c18, g27]) hc30 (by rw [T.c18, g27]) hc31 hc32 T.c10 H.c24
    hCA hgl hkA
    (fun a ha => by
      unfold Sr2lakptPfOut
      rcases ha with ha | ha | ha <;> refine ⟨?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
    (Nat.succ_le_of_lt hsW) (sr2lakptPT_repsX_pos φ) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (fun r hr => le_trans (sr2lakptPT_rankA_le φ _) (by omega))
    (fun l₁ h1 l₂ h2 => by
      simp only [one_ne_zero, if_false]
      exact le_trans (sr2lakptPT_binb (E := lay.US) (Wd := lay.srcW) (by omega) hcardle
        (sr2lakptPT_rankA_le φ _)) (by omega))
    (le_trans (sr2lakptPT_binM hcardle) (by omega))
    (le_trans (Nat.cast_le.mpr (by omega)) hB) hd
  refine this.mono le_rfl fun res μ' ⟨h0, hM, hO⟩ => ⟨h0, fun l₁ h1 l₂ h2 => ?_, hO⟩
  have := hM l₁ h1 l₂ h2
  obtain ⟨e1, e2⟩ := sr2lakptPT_dm (l₁ := l₁) h2
  simp only [e1, e2, one_ne_zero, if_false] at this
  exact this

set_option maxHeartbeats 16000000 in
/-- **RPRE** with the environment (`kx = 0`, `E = UT`). -/
theorem sr2lakptPT_rpre {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    {lay : Sr2lakLay} {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR CTX : ℕ}
    {x : Sr2lakptCx} {μ : ℕ → ℤ} {N : ℕ} (hN : N = numR * nP)
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptBnE 0 30 17 31 32 13 29)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (H : Sr2lakptPTEnv lim μ CTX x lay φ π numR) (hd : d + 2 < lim.depth)
    (hc30 : μ (CTX + 30) = (lay.UT : ℤ)) (hc31 : μ (CTX + 31) = (lay.tgtW : ℤ))
    (hc32 : μ (CTX + 32) = (sr2lagRKr lay : ℤ))
    (hCB : ∀ r < numR * nP, μ (sr2lakptPTaCBC x.SC numR nP lay + r) =
      (sr2lagCodeS lay.mO (sr2lagCB φ (sr2lagU φ (r / nP) (r % nP)) (sr2lagV φ (r / nP) (r % nP))) : ℤ)) :
    Meets lim P p d [(numR : ℤ), (nP : ℤ), (1 : ℤ), ((x.O + 3 + N : ℕ) : ℤ),
        (sr2lakptPTaPB x.SC numR nP lay : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T numR nP 1 (sr2lakptBnT (sr2lakptPTB numR nP numJ lay) lay.UT))
      fun res μ' => res = 0 ∧
      (∀ l₁ < numR, ∀ l₂ < nP, μ' (x.O + 3 + N + (l₁ * nP + l₂)) =
        (sr2lakptBnV l₁ lay.UT numR lay.tgtW (sr2lagRKr lay)
          (sr2lagRankB φ (sr2lagCB φ (sr2lagU φ l₁ l₂) (sr2lagV φ l₁ l₂))) : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX (x.O + 3 + N) (numR * nP * 1) (sr2lakptPTaPB x.SC numR nP lay) a →
        μ' a = μ a := by
  subst hN
  have T := H.tabs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20,
    g21, g22, g23, g24, g25, g26, g27, g28, g29⟩ := H.geo
  obtain ⟨s1, s2, s3⟩ := H.scr
  have hB := H.hword
  have hPB : sr2lakptPTaPB x.SC numR nP lay = x.SC + sr2lakptPTTabs numR nP lay :=
    sr2lakptPTaPB_eq _ _ _ _
  have hBge := sr2lakptPTB_ge numR nP numJ lay
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩ := sr2lakptPTB_ge2 numR nP numJ lay
  have hXd := sr2lakptPTXc_def lay
  have hBpw := sr2lakptPTB_pw numR nP numJ lay
  have hXB := sr2lakptPTXc_le_B numR nP numJ lay
  have hWP := sr2lakptPTWP_ge numR nP numJ lay
  have hp1 := Nat.zero_le (2 ^ lay.US)
  have hp2 := Nat.zero_le (2 ^ lay.UT)
  have hp3 := Nat.zero_le (2 ^ (17 * lay.mO))
  have hp4 := Nat.zero_le (2 ^ (17 * lay.mF))
  have hsT : 0 < lay.tgtW := by unfold Sr2lakLay.tgtW Sr2lakLay.labT; positivity
  have hiRKB := T.iRKB
  unfold Sr2lakptIn sr2lakptCxN at hiRKB
  have hCBd : sr2lakptPTaCBC x.SC numR nP lay + numR * nP ≤ sr2lakptPTaPB x.SC numR nP lay := by
    rw [hPB]; unfold sr2lakptPTaCBC sr2lakptPTaWC sr2lakptPTaWSN sr2lakptPTaVSN sr2lakptPTaVIS
      sr2lakptPTaV0 sr2lakptPTaCAC sr2lakptPTaUC sr2lakptPTTabs; omega
  have hSC : x.SC ≤ sr2lakptPTaCBC x.SC numR nP lay := by
    unfold sr2lakptPTaCBC sr2lakptPTaWC sr2lakptPTaWSN sr2lakptPTaVSN sr2lakptPTaVIS
      sr2lakptPTaV0 sr2lakptPTaCAC sr2lakptPTaUC; omega
  have hPBge : x.SC ≤ sr2lakptPTaPB x.SC numR nP lay := by rw [hPB]; omega
  have hgl : ∀ r < numR * nP, sr2lagCodeS lay.mO (sr2lagCB φ (sr2lagU φ (r / nP) (r % nP))
      (sr2lagV φ (r / nP) (r % nP))) < 2 ^ (17 * lay.mO) := fun r hr => by
    have := sr2lakpt_codeS_lt lay.mO (sr2lagCB φ (sr2lagU φ (r / nP) (r % nP)) (sr2lagV φ (r / nP) (r % nP)))
    rwa [← pow_mul] at this
  have hkB : ∀ r < numR * nP, μ (x.RKB + sr2lagCodeS lay.mO (sr2lagCB φ (sr2lagU φ (r / nP) (r % nP))
      (sr2lagV φ (r / nP) (r % nP)))) = ((sr2lagRankB φ (sr2lagCB φ (sr2lagU φ (r / nP) (r % nP))
      (sr2lagV φ (r / nP) (r % nP))) : ℕ) : ℤ) := fun r hr => by
    rw [T.rkb _ (hgl r hr), sr2lakpt_rb_rankB φ]
  have := sr2lakptBn_fill (lim := lim) (P := P) hp hX hE hdiv hpow hlog (μ := μ)
    (n1 := numR) (n2 := nP) (TAB := x.O + 3 + numR * nP) (PB := sr2lakptPTaPB x.SC numR nP lay) (CTX := CTX)
    (E := lay.UT) (N := numR) (Wd := lay.tgtW) (R := sr2lagRKr lay) (RK := x.RKB)
    (BB := sr2lakptPTaCBC x.SC numR nP lay) (GN := 2 ^ (17 * lay.mO))
    (B := sr2lakptPTB numR nP numJ lay) (Xc := sr2lakptPTXc lay)
    (g := fun r => sr2lagCodeS lay.mO (sr2lagCB φ (sr2lagU φ (r / nP) (r % nP)) (sr2lagV φ (r / nP) (r % nP))))
    (k := fun r => sr2lagRankB φ (sr2lagCB φ (sr2lagU φ (r / nP) (r % nP)) (sr2lagV φ (r / nP) (r % nP))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [T.c18, g27]) hc30 (by rw [T.c17, g28]) hc31 hc32 T.c13 H.c29
    hCB hgl hkB
    (fun a ha => by
      unfold Sr2lakptPfOut
      rcases ha with ha | ha | ha <;> refine ⟨?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
    (Nat.succ_le_of_lt hsT) (sr2lakptPT_RKr_pos lay) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (fun r hr => le_trans (sr2lakptPT_rankB_le φ _) (by omega))
    (fun l₁ h1 l₂ h2 => by
      simp only [if_true]
      exact le_trans (sr2lakptPT_binb (E := lay.UT) (Wd := lay.tgtW) (M := sr2lagRKr lay + 2 ^ (17 * lay.mO))
        (by omega) (by omega) (le_trans (sr2lakptPT_rankB_le φ _) (by omega))) (by omega))
    (le_trans (sr2lakptPT_binM (M := sr2lagRKr lay + 2 ^ (17 * lay.mO)) (by omega)) (by omega))
    (le_trans (Nat.cast_le.mpr (by omega)) hB) hd
  refine this.mono le_rfl fun res μ' ⟨h0, hM, hO⟩ => ⟨h0, fun l₁ h1 l₂ h2 => ?_, hO⟩
  have := hM l₁ h1 l₂ h2
  obtain ⟨e1, e2⟩ := sr2lakptPT_dm (l₁ := l₁) h2
  simp only [e1, e2, if_true] at this
  exact this

set_option maxHeartbeats 16000000 in
/-- **MPRE** with the environment. -/
theorem sr2lakptPT_mpre {lim : Limits} {P : Program} {p iX iE iDiv iPow iLog d : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    {lay : Sr2lakLay} {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR CTX : ℕ}
    {x : Sr2lakptCx} {μ : ℕ → ℤ} {N : ℕ} (hN : N = numR * nP)
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptPME lay 23)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (H : Sr2lakptPTEnv lim μ CTX x lay φ π numR) (hd : d + 2 < lim.depth)
    (hcx : ∀ v < numR, ∀ a < nP, ∀ i (h : i < lay.dX),
      μ (sr2lakptCXP x.O numR nP numJ lay.nB + (v * nP + a) * lay.dX + i) =
        ((sr2lagCX φ (sr2lagU φ v a) ⟨i, h⟩).val : ℤ)) :
    Meets lim P p d [(numR : ℤ), (numJ : ℤ), (1 : ℤ), ((x.O + 3 + N + N : ℕ) : ℤ),
        (sr2lakptPTaPB x.SC numR nP lay : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T numR numJ 1 (sr2lakptPMT lay (sr2lakptPTXm lay) (sr2lakptPTB numR nP numJ lay)))
      fun res μ' => res = 0 ∧
      (∀ (v : Fin numR) (j : Fin numJ), μ' (x.O + 3 + N + N + (v.val * numJ + j.val) * 1 + 0) =
        ((sr2lagPts lay φ π : Sr2lakPts numR numJ nP).mpre v j : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX (x.O + 3 + N + N) (numR * numJ * 1) (sr2lakptPTaPB x.SC numR nP lay) a →
        μ' a = μ a := by
  subst hN
  have T := H.tabs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20,
    g21, g22, g23, g24, g25, g26, g27, g28, g29⟩ := H.geo
  obtain ⟨s1, s2, s3⟩ := H.scr
  have hB := H.hword
  have hPB : sr2lakptPTaPB x.SC numR nP lay = x.SC + sr2lakptPTTabs numR nP lay :=
    sr2lakptPTaPB_eq _ _ _ _
  have hBge := sr2lakptPTB_ge numR nP numJ lay
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩ := sr2lakptPTB_ge2 numR nP numJ lay
  have hXd := sr2lakptPTXc_def lay
  have hXmd := sr2lakptPTXm_def lay
  have hXmB := sr2lakptPTXm_le_B numR nP numJ lay
  have hBpw := sr2lakptPTB_pw numR nP numJ lay
  have hXB := sr2lakptPTXc_le_B numR nP numJ lay
  have hWP := sr2lakptPTWP_ge numR nP numJ lay
  have hp1 := Nat.zero_le (2 ^ lay.US)
  have hp2 := Nat.zero_le (2 ^ lay.UT)
  have hp3 := Nat.zero_le (2 ^ (17 * lay.mO))
  have hp4 := Nat.zero_le (2 ^ (17 * lay.mF))
  have hCXP : sr2lakptCXP x.O numR nP numJ lay.nB = x.O + 3 + 2 * (numR * nP) + numR * numJ +
      2 * (numR * nP * lay.nB) := rfl
  have hPBge : x.SC ≤ sr2lakptPTaPB x.SC numR nP lay := by rw [hPB]; omega
  have hBQ : (numJ / nP + 1) * sr2lakptPMQ lay ≤ sr2lakptPTB numR nP numJ lay :=
    le_trans (Nat.mul_le_mul_right (sr2lakptPMQ lay)
      (show numJ / nP + 1 ≤ numJ + 1 by have := Nat.div_le_self numJ nP; omega)) hb8
  have := sr2lakptPM_fill (lay := lay) φ (lim := lim) (P := P) (numR := numR) (numJ := numJ)
    (nP := nP) π hp hX hE hdiv hpow hlog (μ := μ) (TAB := x.O + 3 + numR * nP + numR * nP)
    (PB := sr2lakptPTaPB x.SC numR nP lay) (CTX := CTX) (LAY := x.LAY) (FR := x.FR) (MT := x.MT)
    (CXP := sr2lakptCXP x.O numR nP numJ lay.nB) (POOL := x.POOL) (R := x.R)
    (B := sr2lakptPTB numR nP numJ lay) (Xc := sr2lakptPTXm lay) (kC := 23)
    T.c2 T.c3 T.c7 T.c15 (by rw [T.c18, g27]) H.c23 (by norm_num)
    (by norm_num) T.hlay T.hfr T.mt T.hpool hcx H.hty
    (fun a ha => by
      unfold Sr2lakptPfOut
      rcases ha with ha | ha | ha | ha | ha | ha <;> refine ⟨?_, ?_, ?_⟩ <;> omega)
    (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) H.hJT (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hBQ (by omega) (by omega)
    (le_trans (Nat.cast_le.mpr (by omega)) hB) hd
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
# W16(a) affine kind RAM, point data: the chain (`ModSr2LayAffineKindRamFrPtsPtT5`)

Prefix `sr2lakptPT`. `Sr2lakptTabs.keepR` and the proof of `Sr2lakptPtH` for the packaged code.
-/


namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- Like `keep2`, but cells `CTX + 21 .. CTX + 39` need not be kept either. -/
theorem Sr2lakptTabs.keepR {μ μ' : ℕ → ℤ} {CTX : ℕ} {x : Sr2lakptCx} {lay : Sr2lakLay}
    {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP}
    (h : Sr2lakptTabs μ CTX x lay φ π) (hOC : x.O + 3 ≤ CTX)
    (hk : ∀ a < x.SC, (a < x.O ∨ CTX ≤ a) → (a < CTX ∨ CTX + 2 ≤ a) → (a < CTX + 21 ∨ CTX + 40 ≤ a) → μ' a = μ a) : Sr2lakptTabs μ' CTX x lay φ π := by
  have hCS : CTX + 40 ≤ x.SC := by have := h.iSBO; unfold Sr2lakptIn sr2lakptCxN at this; omega
  have kc : ∀ i, 2 ≤ i → i < 40 → (i < 21) → μ' (CTX + i) = μ (CTX + i) := fun i h2 hi h3 => hk _ (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (by omega)
  have kin : ∀ {A n : ℕ}, Sr2lakptIn CTX x.SC A n → ∀ i < n, μ' (A + i) = μ (A + i) :=
    fun {A n} hI i hi => by unfold Sr2lakptIn sr2lakptCxN at hI; exact hk _ (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
  have kO : ∀ a < x.O, μ' a = μ a := fun a ha => hk a (by omega) (Or.inl ha) (Or.inl (by omega)) (Or.inl (by omega))
  refine ⟨by rw [kc 2 (by omega) (by omega) (by omega)]; exact h.c2, by rw [kc 3 (by omega) (by omega) (by omega)]; exact h.c3,
    by rw [kc 4 (by omega) (by omega) (by omega)]; exact h.c4, by rw [kc 5 (by omega) (by omega) (by omega)]; exact h.c5,
    by rw [kc 6 (by omega) (by omega) (by omega)]; exact h.c6, by rw [kc 7 (by omega) (by omega) (by omega)]; exact h.c7,
    by rw [kc 8 (by omega) (by omega) (by omega)]; exact h.c8, by rw [kc 9 (by omega) (by omega) (by omega)]; exact h.c9,
    by rw [kc 10 (by omega) (by omega) (by omega)]; exact h.c10, by rw [kc 11 (by omega) (by omega) (by omega)]; exact h.c11,
    by rw [kc 12 (by omega) (by omega) (by omega)]; exact h.c12, by rw [kc 13 (by omega) (by omega) (by omega)]; exact h.c13,
    by rw [kc 14 (by omega) (by omega) (by omega)]; exact h.c14, by rw [kc 15 (by omega) (by omega) (by omega)]; exact h.c15,
    by rw [kc 16 (by omega) (by omega) (by omega)]; exact h.c16, by rw [kc 17 (by omega) (by omega) (by omega)]; exact h.c17,
    by rw [kc 18 (by omega) (by omega) (by omega)]; exact h.c18, by rw [kc 19 (by omega) (by omega) (by omega)]; exact h.c19,
    by rw [kc 20 (by omega) (by omega) (by omega)]; exact h.c20, h.hnP, h.hnumJ,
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



theorem sr2lakptPT_congrU {T lay : Sr2lakLay} (h : Sr2lakptSameTy T lay) : sr2lakptUE T = sr2lakptUE lay := by
  have e1 : sr2lakptUE T = sr2lakptUE (sr2lakptSk T.nTy T.tys) := rfl
  have e2 : sr2lakptUE lay = sr2lakptUE (sr2lakptSk lay.nTy lay.tys) := rfl
  rw [e1, e2, h.1, h.2]

theorem sr2lakptPT_congrP1 {T lay : Sr2lakLay} (h : Sr2lakptSameTy T lay) : sr2lakptP1E T = sr2lakptP1E lay := by
  have e1 : sr2lakptP1E T = sr2lakptP1E (sr2lakptSk T.nTy T.tys) := rfl
  have e2 : sr2lakptP1E lay = sr2lakptP1E (sr2lakptSk lay.nTy lay.tys) := rfl
  rw [e1, e2, h.1, h.2]

theorem sr2lakptPT_congrP3 {T lay : Sr2lakLay} (h : Sr2lakptSameTy T lay) : sr2lakptP3E T = sr2lakptP3E lay := by
  have e1 := sr2lakptP3E_sk T
  have e2 := sr2lakptP3E_sk lay
  rw [e1, e2, h.1, h.2]


theorem sr2lakptPT_congrYb {T lay : Sr2lakLay} (h : Sr2lakptSameTy T lay) (k : ℕ) : sr2lakptYbE T k = sr2lakptYbE lay k := by
  have e1 : sr2lakptYbE T k = sr2lakptYbE (sr2lakptSk T.nTy T.tys) k := rfl
  have e2 : sr2lakptYbE lay k = sr2lakptYbE (sr2lakptSk lay.nTy lay.tys) k := rfl
  rw [e1, e2, h.1, h.2]

theorem sr2lakptPT_congrKb {T lay : Sr2lakLay} (h : Sr2lakptSameTy T lay) (k : ℕ) : sr2lakptKbE T k = sr2lakptKbE lay k := by
  have e1 : sr2lakptKbE T k = sr2lakptKbE (sr2lakptSk T.nTy T.tys) k := rfl
  have e2 : sr2lakptKbE lay k = sr2lakptKbE (sr2lakptSk lay.nTy lay.tys) k := rfl
  rw [e1, e2, h.1, h.2]

theorem sr2lakptPT_congrPM {T lay : Sr2lakLay} (h : Sr2lakptSameTy T lay) (k : ℕ) : sr2lakptPME T k = sr2lakptPME lay k := by
  have e1 : sr2lakptPME T k = sr2lakptPME (sr2lakptSk T.nTy T.tys) k := rfl
  have e2 : sr2lakptPME lay k = sr2lakptPME (sr2lakptSk lay.nTy lay.tys) k := rfl
  rw [e1, e2, h.1, h.2]

/-- **The environment survives a fill** (cells `CTX + 30 .. CTX + 32` and the output region may change). -/
theorem Sr2lakptPTEnv.keepW {lim : Limits} {μ μ' : ℕ → ℤ} {CTX : ℕ} {x : Sr2lakptCx}
    {lay : Sr2lakLay} {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR : ℕ}
    (H : Sr2lakptPTEnv lim μ CTX x lay φ π numR)
    (hk : ∀ a < x.SC, (a < x.O ∨ CTX ≤ a) → (a < CTX ∨ CTX + 2 ≤ a) → (a < CTX + 30 ∨ CTX + 33 ≤ a) →
      μ' a = μ a) :
    Sr2lakptPTEnv lim μ' CTX x lay φ π numR := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20,
    g21, g22, g23, g24, g25, g26, g27, g28, g29⟩ := H.geo
  have kc : ∀ i, 2 ≤ i → i < 40 → (i < 30 ∨ 33 ≤ i) → μ' (CTX + i) = μ (CTX + i) := fun i h2 hi h3 =>
    hk _ (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (by omega)
  refine ⟨H.tabs.keepR (by omega) (fun a ha h1 h2 h3 => hk a ha h1 h2 (by omega)), H.hnR, H.hty, H.hJT, H.hstd, H.hsp,
    H.hword, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kc 21 (by omega) (by omega) (by omega)]; exact H.c21
  · rw [kc 22 (by omega) (by omega) (by omega)]; exact H.c22
  · rw [kc 23 (by omega) (by omega) (by omega)]; exact H.c23
  · rw [kc 24 (by omega) (by omega) (by omega)]; exact H.c24
  · rw [kc 25 (by omega) (by omega) (by omega)]; exact H.c25
  · rw [kc 26 (by omega) (by omega) (by omega)]; exact H.c26
  · rw [kc 27 (by omega) (by omega) (by omega)]; exact H.c27
  · rw [kc 28 (by omega) (by omega) (by omega)]; exact H.c28
  · rw [kc 29 (by omega) (by omega) (by omega)]; exact H.c29
  · rw [kc 33 (by omega) (by omega) (by omega)]; exact H.c33
  · rw [kc 34 (by omega) (by omega) (by omega)]; exact H.c34
  · rw [kc 35 (by omega) (by omega) (by omega)]; exact H.c35
  · rw [kc 36 (by omega) (by omega) (by omega)]; exact H.c36
  · rw [kc 37 (by omega) (by omega) (by omega)]; exact H.c37
  · rw [kc 38 (by omega) (by omega) (by omega)]; exact H.c38
  · rw [kc 39 (by omega) (by omega) (by omega)]; exact H.c39

/-- The environment survives a fill with output table `TAB` (below `SC` in the output region, or above `SC`). -/
theorem Sr2lakptPTEnv.keepPf {lim : Limits} {μ μ' : ℕ → ℤ} {CTX : ℕ} {x : Sr2lakptCx}
    {lay : Sr2lakLay} {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR : ℕ}
    (H : Sr2lakptPTEnv lim μ CTX x lay φ π numR) {TAB n PB : ℕ}
    (hk : ∀ a, Sr2lakptPfOut CTX TAB n PB a → μ' a = μ a)
    (hT : (x.O ≤ TAB ∧ TAB + n ≤ CTX) ∨ x.SC ≤ TAB) (hP : x.SC ≤ PB) :
    Sr2lakptPTEnv lim μ' CTX x lay φ π numR :=
  H.keepW fun a ha h1 h2 _ => hk a ⟨by omega, by omega, h2⟩

theorem sr2lakptPT_idx3 {l₁ l₂ s n1 n2 m : ℕ} (h1 : l₁ < n1) (h2 : l₂ < n2) (hs : s < m) :
    (l₁ * n2 + l₂) * m + s < n1 * n2 * m := by
  have : l₁ * n2 + l₂ < n1 * n2 := by
    have := Nat.mul_le_mul_right n2 (show l₁ + 1 ≤ n1 by omega); rw [Nat.succ_mul] at this; omega
  have := Nat.mul_le_mul_right m (show l₁ * n2 + l₂ + 1 ≤ n1 * n2 by omega)
  rw [Nat.succ_mul] at this; omega

theorem sr2lakptPT_idx2 {l₁ l₂ n1 n2 : ℕ} (h1 : l₁ < n1) (h2 : l₂ < n2) :
    l₁ * n2 + l₂ < n1 * n2 := by
  have := Nat.mul_le_mul_right n2 (show l₁ + 1 ≤ n1 by omega); rw [Nat.succ_mul] at this; omega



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
# W16(a) affine kind RAM, point data: the top body in pieces (`ModSr2LayAffineKindRamFrPtsPtT8`)

Prefix `sr2lakptPT`. `sr2lakptPTTop b = PreK (C1K (C2K (C3K C4)))` by `rfl`; each piece is an `Ends` lemma in
continuation form (`rest` arbitrary, gets the time left). Registers: `sr2lakptPTRL` (29 entries), plus the
results of the calls (`RL ++ [r]`, `RL ++ [r, s]`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- Pre: the 25 assignments and 16 stores of the top body, then `rest`. -/
def sr2lakptPTPreK (rest : Stmt) : Stmt :=
  .set 4 (M (v 3 +' k 20)) ;;
  .set 5 (M (v 3 +' k 2)) ;;
  .set 6 (M (v 5 +' k 8)) ;;
  .set 7 (M (v 5 +' k 9)) ;;
  .set 8 (M (v 5 +' k 1)) ;;
  .set 9 (M (v 5 +' k 2)) ;;
  .set 10 (M (v 5 +' k 0)) ;;
  .set 11 (v 0 *' v 1) ;;
  .set 12 (M (v 3 +' k 16)) ;;
  .set 13 (v 4 +' v 11 *' v 6) ;;
  .set 14 (v 13 +' v 11) ;;
  .set 15 (v 14 +' v 11) ;;
  .set 16 (v 15 +' v 11 *' v 7) ;;
  .set 17 (v 16 +' v 11 *' v 7) ;;
  .set 18 (v 17 +' v 11 *' v 7) ;;
  .set 19 (v 18 +' v 11 *' v 7) ;;
  .set 20 (v 19 +' v 11) ;;
  .set 21 (v 20 +' v 11) ;;
  .set 22 (v 12 +' k 3) ;;
  .set 23 (v 22 +' v 11) ;;
  .set 24 (v 23 +' v 11) ;;
  .set 25 (v 24 +' v 0 *' v 2) ;;
  .set 26 (v 25 +' v 11 *' v 10) ;;
  .set 27 (v 26 +' v 11 *' v 10) ;;
  .set 28 (v 27 +' v 11 *' v 8) ;;
  .store (v 3 +' k 21) (v 4) ;;
  .store (v 3 +' k 22) (v 13) ;;
  .store (v 3 +' k 23) (v 27) ;;
  .store (v 3 +' k 24) (v 14) ;;
  .store (v 3 +' k 25) (v 17) ;;
  .store (v 3 +' k 26) (v 18) ;;
  .store (v 3 +' k 27) (v 19) ;;
  .store (v 3 +' k 28) (v 28) ;;
  .store (v 3 +' k 29) (v 20) ;;
  .store (v 3 +' k 33) (v 6) ;;
  .store (v 3 +' k 34) (v 7) ;;
  .store (v 3 +' k 35) (v 8) ;;
  .store (v 3 +' k 36) (v 9) ;;
  .store (v 3 +' k 37) (v 15) ;;
  .store (v 3 +' k 38) (v 16) ;;
  .store (v 3 +' k 39) (v 21) ;;
  rest

/-- C1: USN, UC, CXP, CAC, V0N, VIS, SH, then `rest`. -/
def sr2lakptPTC1K (b : ℕ) (rest : Stmt) : Stmt :=
  .call (b + 1) [v 0, v 1, v 6, v 4, v 21, v 3] 29 ;;
  .call (b + 4) [v 0, v 1, k 1, v 13, v 21, v 3] 29 ;;
  .call (b + 7) [v 0, v 1, v 8, v 27, v 21, v 3] 29 ;;
  .call (b + 10) [v 0, v 1, k 1, v 14, v 21, v 3] 29 ;;
  .call (b + 13) [v 0, v 1, v 7, v 15, v 21, v 3] 29 ;;
  .call (b + 16) [v 0, v 1, v 7, v 16, v 21, v 3] 29 ;;
  .call (b + 46) [v 11 *' v 7, v 15, v 16, M (v 3 +' k 6), v 17] 29 ;;
  rest

/-- C2: WSN, WC, CKP, CBC, YB, KB, then `rest`. -/
def sr2lakptPTC2K (b : ℕ) (rest : Stmt) : Stmt :=
  .call (b + 19) [v 0, v 1, v 7, v 18, v 21, v 3] 29 ;;
  .call (b + 22) [v 0, v 1, k 1, v 19, v 21, v 3] 29 ;;
  .call (b + 25) [v 0, v 1, v 9, v 28, v 21, v 3] 29 ;;
  .call (b + 28) [v 0, v 1, k 1, v 20, v 21, v 3] 29 ;;
  .call (b + 31) [v 0, v 1, v 10, v 25, v 21, v 3] 29 ;;
  .call (b + 34) [v 0, v 1, v 10, v 26, v 21, v 3] 29 ;;
  rest

/-- C3: constants 1 and OUTER, then `rest`. -/
def sr2lakptPTC3K (b : ℕ) (rest : Stmt) : Stmt :=
  .store (v 3 +' k 30) (M (v 5 +' k 21)) ;;
  .call (b + 47) [v 3, v 21] 30 ;;
  .store (v 3 +' k 31) (v 30) ;;
  .call (b + 49) [v 3, v 21] 30 ;;
  .store (v 3 +' k 32) (v 30) ;;
  .call (b + 37) [v 0, v 1, k 1, v 22, v 21, v 3] 29 ;;
  rest

/-- C4: constants 2, RPRE, MPRE, `set 0`. -/
def sr2lakptPTC4 (b : ℕ) : Stmt :=
  .store (v 3 +' k 30) (M (v 5 +' k 24)) ;;
  .call (b + 48) [v 3, v 21] 30 ;;
  .store (v 3 +' k 31) (v 30) ;;
  .call (b + 50) [v 3, v 21] 30 ;;
  .store (v 3 +' k 32) (v 30) ;;
  .call (b + 40) [v 0, v 1, k 1, v 23, v 21, v 3] 29 ;;
  .call (b + 43) [v 0, v 2, k 1, v 24, v 21, v 3] 29 ;;
  .set 0 (k 0)

theorem sr2lakptPT_top_eq (b : ℕ) :
    sr2lakptPTTop b = sr2lakptPTPreK (sr2lakptPTC1K b (sr2lakptPTC2K b (sr2lakptPTC3K b (sr2lakptPTC4 b)))) := rfl

/-- The registers `0..28` after the prelude. -/
def sr2lakptPTRL (numR nP numJ CTX : ℕ) (x : Sr2lakptCx) (lay : Sr2lakLay) : List ℤ :=
  [(numR : ℤ), (nP : ℤ), (numJ : ℤ), (CTX : ℤ), (x.SC : ℤ), (x.LAY : ℤ), (lay.mF : ℤ), (lay.mO : ℤ),
    (lay.dX : ℤ), (lay.dZ : ℤ), (lay.nB : ℤ), ((numR * nP : ℕ) : ℤ), (x.O : ℤ),
    (sr2lakptPTaUC x.SC numR nP lay : ℤ), (sr2lakptPTaCAC x.SC numR nP lay : ℤ),
    (sr2lakptPTaV0 x.SC numR nP lay : ℤ), (sr2lakptPTaVIS x.SC numR nP lay : ℤ),
    (sr2lakptPTaVSN x.SC numR nP lay : ℤ), (sr2lakptPTaWSN x.SC numR nP lay : ℤ),
    (sr2lakptPTaWC x.SC numR nP lay : ℤ), (sr2lakptPTaCBC x.SC numR nP lay : ℤ),
    (sr2lakptPTaPB x.SC numR nP lay : ℤ), ((x.O + 3 : ℕ) : ℤ), ((x.O + 3 + numR * nP : ℕ) : ℤ),
    ((x.O + 3 + numR * nP + numR * nP : ℕ) : ℤ), (sr2lakptYB x.O numR nP numJ : ℤ),
    (sr2lakptKB x.O numR nP numJ lay.nB : ℤ), (sr2lakptCXP x.O numR nP numJ lay.nB : ℤ),
    (sr2lakptCKP x.O numR nP numJ lay.nB lay.dX : ℤ)]

/-- **The address facts** of a point-data state, in one place (a conjunction: `obtain` it where `omega` needs it). -/
theorem sr2lakptPT_addr {lim : Limits} {μ : ℕ → ℤ} {CTX : ℕ} {x : Sr2lakptCx} {lay : Sr2lakLay}
    {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR : ℕ}
    (H : Sr2lakptPTEnv lim μ CTX x lay φ π numR) :
    sr2lakptPTaUC x.SC numR nP lay = x.SC + numR * nP * lay.mF ∧
    sr2lakptPTaCAC x.SC numR nP lay = sr2lakptPTaUC x.SC numR nP lay + numR * nP ∧
    sr2lakptPTaV0 x.SC numR nP lay = sr2lakptPTaCAC x.SC numR nP lay + numR * nP ∧
    sr2lakptPTaVIS x.SC numR nP lay = sr2lakptPTaV0 x.SC numR nP lay + numR * nP * lay.mO ∧
    sr2lakptPTaVSN x.SC numR nP lay = sr2lakptPTaVIS x.SC numR nP lay + numR * nP * lay.mO ∧
    sr2lakptPTaWSN x.SC numR nP lay = sr2lakptPTaVSN x.SC numR nP lay + numR * nP * lay.mO ∧
    sr2lakptPTaWC x.SC numR nP lay = sr2lakptPTaWSN x.SC numR nP lay + numR * nP * lay.mO ∧
    sr2lakptPTaCBC x.SC numR nP lay = sr2lakptPTaWC x.SC numR nP lay + numR * nP ∧
    sr2lakptPTaPB x.SC numR nP lay = sr2lakptPTaCBC x.SC numR nP lay + numR * nP ∧
    sr2lakptCXP x.O numR nP numJ lay.nB = x.O + 3 + 2 * (numR * nP) + numR * numJ + 2 * (numR * nP * lay.nB) ∧
    sr2lakptCKP x.O numR nP numJ lay.nB lay.dX = sr2lakptCXP x.O numR nP numJ lay.nB + numR * nP * lay.dX ∧
    sr2lakptYB x.O numR nP numJ = x.O + 3 + 2 * (numR * nP) + numR * numJ ∧
    sr2lakptKB x.O numR nP numJ lay.nB = sr2lakptYB x.O numR nP numJ + numR * nP * lay.nB ∧
    sr2lakptCKP x.O numR nP numJ lay.nB lay.dX + numR * nP * lay.dZ ≤ CTX ∧
    x.O + 3 ≤ CTX ∧ CTX + 40 ≤ x.SC ∧ x.SC ≤ sr2lakptPTaPB x.SC numR nP lay ∧
    sr2lakptPTaPB x.SC numR nP lay ≤ lim.space ∧ (lim.space : ℤ) ≤ lim.word ∧
    0 ≤ numR * nP * lay.mF ∧ 0 ≤ numR * nP * lay.mO ∧ 0 ≤ numR * nP * lay.nB ∧
    0 ≤ numR * nP * lay.dX ∧ 0 ≤ numR * nP * lay.dZ ∧ 0 ≤ numR * numJ ∧ 0 ≤ numR * nP := by
  have T0 := H.tabs
  have hCS : CTX + 40 ≤ x.SC := by have := T0.iSBO; unfold Sr2lakptIn sr2lakptCxN at this; omega
  have hctx0 := T0.ctx
  unfold sr2lakptEnd2 sr2lakptEnd at hctx0
  rw [H.hnR] at hctx0
  have hPB := sr2lakptPTaPB_eq x.SC numR nP lay
  have hDP := H.hsp
  unfold sr2lakptPTDP at hDP
  have hTabd : sr2lakptPTTabs numR nP lay = numR * nP * lay.mF + numR * nP + numR * nP + numR * nP * lay.mO +
    numR * nP * lay.mO + numR * nP * lay.mO + numR * nP * lay.mO + numR * nP + numR * nP := rfl
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, hCS, ?_, ?_, H.hstd.space_le,
    Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · unfold sr2lakptCXP sr2lakptEnd; rfl
  · unfold sr2lakptCKP sr2lakptCXP; rfl
  · unfold sr2lakptYB; rfl
  · unfold sr2lakptKB sr2lakptYB; rfl
  · simp only [sr2lakptCKP, sr2lakptCXP, sr2lakptEnd]; omega
  · omega
  · omega
  · have := sr2lakptPTB_ge numR nP numJ lay; omega


set_option maxHeartbeats 8000000 in
/-- **The prelude** (25 assignments and 16 stores): produces the environment. -/
theorem sr2lakptPT_pre {lim : Limits} {P : Program} {d : ℕ} {rest : Stmt} {Q : State → Prop} {T : ℕ}
    {lay : Sr2lakLay} {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR CTX : ℕ}
    {x : Sr2lakptCx} {μ : ℕ → ℤ}
    (T0 : Sr2lakptTabs μ CTX x lay φ π) (hnR : x.numR = numR) (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hJT : lay.JT ≤ lay.dX + lay.SP) (hstd : Std lim)
    (hsp : x.SC + sr2lakptPTDP numR nP numJ lay ≤ lim.space)
    (hword : ((lim.space + sr2lakptPTWP numR nP numJ lay : ℕ) : ℤ) ≤ lim.word)
    (hT : 700 ≤ T)
    (h : ∀ μ1, Sr2lakptPTEnv lim μ1 CTX x lay φ π numR → (∀ a, (a < CTX + 21 ∨ CTX + 40 ≤ a) → μ1 a = μ a) →
       Ends lim P d rest ⟨frame (sr2lakptPTRL numR nP numJ CTX x lay), μ1⟩ (T - 700) Q) :
    Ends lim P d (sr2lakptPTPreK rest) ⟨frame [(numR : ℤ), (nP : ℤ), (numJ : ℤ), (CTX : ℤ)], μ⟩ T Q := by
  have hlen : 28 ≤ (sr2lakqLay lay).length := by rw [sr2lakqk_lay_len]; omega
  have hL0 : μ (x.LAY + 0) = (lay.nB : ℤ) := by
    have := T0.hlay.get (i := 0) (by omega); simpa [sr2lakqLay, sr2lakqHdr] using this
  have hL1 : μ (x.LAY + 1) = (lay.dX : ℤ) := by
    have := T0.hlay.get (i := 1) (by omega); simpa [sr2lakqLay, sr2lakqHdr] using this
  have hL2 : μ (x.LAY + 2) = (lay.dZ : ℤ) := by
    have := T0.hlay.get (i := 2) (by omega); simpa [sr2lakqLay, sr2lakqHdr] using this
  have hL8 : μ (x.LAY + 8) = (lay.mF : ℤ) := by
    have := T0.hlay.get (i := 8) (by omega); simpa [sr2lakqLay, sr2lakqHdr] using this
  have hL9 : μ (x.LAY + 9) = (lay.mO : ℤ) := by
    have := T0.hlay.get (i := 9) (by omega); simpa [sr2lakqLay, sr2lakqHdr] using this
  have hCS : CTX + 40 ≤ x.SC := by have := T0.iSBO; unfold Sr2lakptIn sr2lakptCxN at this; omega
  have hLB : x.LAY + (28 + 18 * lay.nB) ≤ x.O := by have := T0.hlayB; rwa [sr2lakqk_lay_len] at this
  have hOC : x.O + 3 ≤ CTX := by have := T0.ctx; unfold sr2lakptEnd2 sr2lakptEnd at this; omega
  have hSWd : (lim.space : ℤ) ≤ lim.word := hstd.space_le
  have hBge := sr2lakptPTB_ge numR nP numJ lay
  have hDPd : sr2lakptPTDP numR nP numJ lay = sr2lakptPTTabs numR nP lay + sr2lakptPTB numR nP numJ lay + 200 := rfl
  have hctx0 := T0.ctx
  unfold sr2lakptEnd2 sr2lakptEnd at hctx0
  rw [hnR] at hctx0
  have rSC : μ ((CTX : ℤ) + 20).toNat = (x.SC : ℤ) := by
    rw [show ((CTX : ℤ) + 20).toNat = CTX + 20 by omega]; exact T0.c20
  have rLAY : μ ((CTX : ℤ) + 2).toNat = (x.LAY : ℤ) := by
    rw [show ((CTX : ℤ) + 2).toNat = CTX + 2 by omega]; exact T0.c2
  have rO : μ ((CTX : ℤ) + 16).toNat = (x.O : ℤ) := by
    rw [show ((CTX : ℤ) + 16).toNat = CTX + 16 by omega]; exact T0.c16
  have rmF : μ ((x.LAY : ℤ) + 8).toNat = (lay.mF : ℤ) := by
    rw [show ((x.LAY : ℤ) + 8).toNat = x.LAY + 8 by omega]; exact hL8
  have rmO : μ ((x.LAY : ℤ) + 9).toNat = (lay.mO : ℤ) := by
    rw [show ((x.LAY : ℤ) + 9).toNat = x.LAY + 9 by omega]; exact hL9
  have rdX : μ ((x.LAY : ℤ) + 1).toNat = (lay.dX : ℤ) := by
    rw [show ((x.LAY : ℤ) + 1).toNat = x.LAY + 1 by omega]; exact hL1
  have rdZ : μ ((x.LAY : ℤ) + 2).toNat = (lay.dZ : ℤ) := by
    rw [show ((x.LAY : ℤ) + 2).toNat = x.LAY + 2 by omega]; exact hL2
  have rnB : μ ((x.LAY : ℤ) + 0).toNat = (lay.nB : ℤ) := by
    rw [show ((x.LAY : ℤ) + 0).toNat = x.LAY + 0 by omega]; exact hL0
  have hL0' : μ x.LAY = (lay.nB : ℤ) := by simpa using hL0
  obtain ⟨N, hN⟩ : ∃ N, N = numR * nP := ⟨_, rfl⟩
  have hN' : (numR : ℤ) * nP = N := by rw [hN]; push_cast; ring
  have hTabd : sr2lakptPTTabs numR nP lay = N * lay.mF + N + N + N * lay.mO + N * lay.mO + N * lay.mO +
    N * lay.mO + N + N := by subst hN; rfl
  have aUC : sr2lakptPTaUC x.SC numR nP lay = x.SC + N * lay.mF := by subst hN; rfl
  have aCAC : sr2lakptPTaCAC x.SC numR nP lay = sr2lakptPTaUC x.SC numR nP lay + N := by subst hN; rfl
  have aV0 : sr2lakptPTaV0 x.SC numR nP lay = sr2lakptPTaCAC x.SC numR nP lay + N := by subst hN; rfl
  have aVIS : sr2lakptPTaVIS x.SC numR nP lay = sr2lakptPTaV0 x.SC numR nP lay + N * lay.mO := by subst hN; rfl
  have aVSN : sr2lakptPTaVSN x.SC numR nP lay = sr2lakptPTaVIS x.SC numR nP lay + N * lay.mO := by subst hN; rfl
  have aWSN : sr2lakptPTaWSN x.SC numR nP lay = sr2lakptPTaVSN x.SC numR nP lay + N * lay.mO := by subst hN; rfl
  have aWC : sr2lakptPTaWC x.SC numR nP lay = sr2lakptPTaWSN x.SC numR nP lay + N * lay.mO := by subst hN; rfl
  have aCBC : sr2lakptPTaCBC x.SC numR nP lay = sr2lakptPTaWC x.SC numR nP lay + N := by subst hN; rfl
  have aPB : sr2lakptPTaPB x.SC numR nP lay = sr2lakptPTaCBC x.SC numR nP lay + N := by subst hN; rfl
  have aPBe := sr2lakptPTaPB_eq x.SC numR nP lay
  have aCXP : sr2lakptCXP x.O numR nP numJ lay.nB = x.O + 3 + N + N + numR * numJ + N * lay.nB + N * lay.nB := by
    subst hN; unfold sr2lakptCXP sr2lakptEnd; ring
  have aCKP : sr2lakptCKP x.O numR nP numJ lay.nB lay.dX = sr2lakptCXP x.O numR nP numJ lay.nB + N * lay.dX := by
    subst hN; unfold sr2lakptCXP sr2lakptCKP; rfl
  have aYB : sr2lakptYB x.O numR nP numJ = x.O + 3 + N + N + numR * numJ := by subst hN; unfold sr2lakptYB; omega
  have aKB : sr2lakptKB x.O numR nP numJ lay.nB = x.O + 3 + N + N + numR * numJ + N * lay.nB := by
    subst hN; unfold sr2lakptKB; omega
  have hctx : x.O + 3 + N + N + numR * numJ + N * lay.nB + N * lay.nB + N * lay.dX + N * lay.dZ ≤ CTX := by
    subst hN; omega
  have hPBs : sr2lakptPTaPB x.SC numR nP lay ≤ lim.space := by
    rw [aPBe, hTabd]; unfold sr2lakptPTDP at hsp; rw [hTabd] at hsp; omega
  have z1 := Nat.zero_le (N * lay.mF)
  have z2 := Nat.zero_le (N * lay.mO)
  have z3 := Nat.zero_le (N * lay.nB)
  have z4 := Nat.zero_le (N * lay.dX)
  have z5 := Nat.zero_le (N * lay.dZ)
  have z6 := Nat.zero_le (numR * numJ)
  have hSCc : x.SC ≤ sr2lakptPTaPB x.SC numR nP lay := by omega
  have hLAYc : x.LAY + 28 ≤ CTX := by omega
  clear hDPd hBge hlen hLB hctx0 aPBe hTabd
  unfold sr2lakptPTPreK
  light_set (x.SC : ℤ) using rSC
  light_set (x.LAY : ℤ) using rLAY
  light_set (lay.mF : ℤ) using rmF
  light_set (lay.mO : ℤ) using rmO
  light_set (lay.dX : ℤ) using rdX
  light_set (lay.dZ : ℤ) using rdZ
  light_set (lay.nB : ℤ) using rnB, hL0'
  light_set (N : ℤ) using hN'
  light_set (x.O : ℤ) using rO
  light_set ((sr2lakptPTaUC x.SC numR nP lay : ℕ) : ℤ)
  light_set ((sr2lakptPTaCAC x.SC numR nP lay : ℕ) : ℤ)
  light_set ((sr2lakptPTaV0 x.SC numR nP lay : ℕ) : ℤ)
  light_set ((sr2lakptPTaVIS x.SC numR nP lay : ℕ) : ℤ)
  light_set ((sr2lakptPTaVSN x.SC numR nP lay : ℕ) : ℤ)
  light_set ((sr2lakptPTaWSN x.SC numR nP lay : ℕ) : ℤ)
  light_set ((sr2lakptPTaWC x.SC numR nP lay : ℕ) : ℤ)
  light_set ((sr2lakptPTaCBC x.SC numR nP lay : ℕ) : ℤ)
  light_set ((sr2lakptPTaPB x.SC numR nP lay : ℕ) : ℤ)
  light_set ((x.O + 3 : ℕ) : ℤ)
  light_set ((x.O + 3 + N : ℕ) : ℤ)
  light_set ((x.O + 3 + N + N : ℕ) : ℤ)
  light_set ((sr2lakptYB x.O numR nP numJ : ℕ) : ℤ) using hN'
  light_set ((sr2lakptKB x.O numR nP numJ lay.nB : ℕ) : ℤ)
  light_set ((sr2lakptCXP x.O numR nP numJ lay.nB : ℕ) : ℤ)
  light_set ((sr2lakptCKP x.O numR nP numJ lay.nB lay.dX : ℕ) : ℤ)
  light_store (CTX + 21) (x.SC : ℤ)
  light_store (CTX + 22) ((sr2lakptPTaUC x.SC numR nP lay : ℕ) : ℤ)
  light_store (CTX + 23) ((sr2lakptCXP x.O numR nP numJ lay.nB : ℕ) : ℤ)
  light_store (CTX + 24) ((sr2lakptPTaCAC x.SC numR nP lay : ℕ) : ℤ)
  light_store (CTX + 25) ((sr2lakptPTaVSN x.SC numR nP lay : ℕ) : ℤ)
  light_store (CTX + 26) ((sr2lakptPTaWSN x.SC numR nP lay : ℕ) : ℤ)
  light_store (CTX + 27) ((sr2lakptPTaWC x.SC numR nP lay : ℕ) : ℤ)
  light_store (CTX + 28) ((sr2lakptCKP x.O numR nP numJ lay.nB lay.dX : ℕ) : ℤ)
  light_store (CTX + 29) ((sr2lakptPTaCBC x.SC numR nP lay : ℕ) : ℤ)
  light_store (CTX + 33) (lay.mF : ℤ)
  light_store (CTX + 34) (lay.mO : ℤ)
  light_store (CTX + 35) (lay.dX : ℤ)
  light_store (CTX + 36) (lay.dZ : ℤ)
  light_store (CTX + 37) ((sr2lakptPTaV0 x.SC numR nP lay : ℕ) : ℤ)
  light_store (CTX + 38) ((sr2lakptPTaVIS x.SC numR nP lay : ℕ) : ℤ)
  light_store (CTX + 39) ((sr2lakptPTaPB x.SC numR nP lay : ℕ) : ℤ)
  obtain ⟨μ1, hμ1⟩ : ∃ μ1 : ℕ → ℤ, μ1 = Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update μ (CTX + 21) (x.SC : ℤ)) (CTX + 22) ((sr2lakptPTaUC x.SC numR nP lay : ℕ) : ℤ)) (CTX + 23) ((sr2lakptCXP x.O numR nP numJ lay.nB : ℕ) : ℤ)) (CTX + 24) ((sr2lakptPTaCAC x.SC numR nP lay : ℕ) : ℤ)) (CTX + 25) ((sr2lakptPTaVSN x.SC numR nP lay : ℕ) : ℤ)) (CTX + 26) ((sr2lakptPTaWSN x.SC numR nP lay : ℕ) : ℤ)) (CTX + 27) ((sr2lakptPTaWC x.SC numR nP lay : ℕ) : ℤ)) (CTX + 28) ((sr2lakptCKP x.O numR nP numJ lay.nB lay.dX : ℕ) : ℤ)) (CTX + 29) ((sr2lakptPTaCBC x.SC numR nP lay : ℕ) : ℤ)) (CTX + 33) (lay.mF : ℤ)) (CTX + 34) (lay.mO : ℤ)) (CTX + 35) (lay.dX : ℤ)) (CTX + 36) (lay.dZ : ℤ)) (CTX + 37) ((sr2lakptPTaV0 x.SC numR nP lay : ℕ) : ℤ)) (CTX + 38) ((sr2lakptPTaVIS x.SC numR nP lay : ℕ) : ℤ)) (CTX + 39) ((sr2lakptPTaPB x.SC numR nP lay : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hμ1]
  have hk1 : ∀ a, (a < CTX + 21 ∨ CTX + 40 ≤ a) → μ1 a = μ a := by
    intro a ha
    rw [hμ1]
    simp only [Function.update_apply]
    rw [(if_neg (by omega)), (if_neg (by omega)), (if_neg (by omega)), (if_neg (by omega)), (if_neg (by omega)), (if_neg (by omega)), (if_neg (by omega)), (if_neg (by omega)), (if_neg (by omega)), (if_neg (by omega)), (if_neg (by omega)), (if_neg (by omega)), (if_neg (by omega)), (if_neg (by omega)), (if_neg (by omega)), (if_neg (by omega))]
  have h1c21 : μ1 (CTX + 21) = (x.SC : ℤ) := by
    rw [hμ1]; simp [Function.update_apply]
  have h1c22 : μ1 (CTX + 22) = ((sr2lakptPTaUC x.SC numR nP lay : ℕ) : ℤ) := by
    rw [hμ1]; simp [Function.update_apply]
  have h1c23 : μ1 (CTX + 23) = ((sr2lakptCXP x.O numR nP numJ lay.nB : ℕ) : ℤ) := by
    rw [hμ1]; simp [Function.update_apply]
  have h1c24 : μ1 (CTX + 24) = ((sr2lakptPTaCAC x.SC numR nP lay : ℕ) : ℤ) := by
    rw [hμ1]; simp [Function.update_apply]
  have h1c25 : μ1 (CTX + 25) = ((sr2lakptPTaVSN x.SC numR nP lay : ℕ) : ℤ) := by
    rw [hμ1]; simp [Function.update_apply]
  have h1c26 : μ1 (CTX + 26) = ((sr2lakptPTaWSN x.SC numR nP lay : ℕ) : ℤ) := by
    rw [hμ1]; simp [Function.update_apply]
  have h1c27 : μ1 (CTX + 27) = ((sr2lakptPTaWC x.SC numR nP lay : ℕ) : ℤ) := by
    rw [hμ1]; simp [Function.update_apply]
  have h1c28 : μ1 (CTX + 28) = ((sr2lakptCKP x.O numR nP numJ lay.nB lay.dX : ℕ) : ℤ) := by
    rw [hμ1]; simp [Function.update_apply]
  have h1c29 : μ1 (CTX + 29) = ((sr2lakptPTaCBC x.SC numR nP lay : ℕ) : ℤ) := by
    rw [hμ1]; simp [Function.update_apply]
  have h1c33 : μ1 (CTX + 33) = (lay.mF : ℤ) := by
    rw [hμ1]; simp [Function.update_apply]
  have h1c34 : μ1 (CTX + 34) = (lay.mO : ℤ) := by
    rw [hμ1]; simp [Function.update_apply]
  have h1c35 : μ1 (CTX + 35) = (lay.dX : ℤ) := by
    rw [hμ1]; simp [Function.update_apply]
  have h1c36 : μ1 (CTX + 36) = (lay.dZ : ℤ) := by
    rw [hμ1]; simp [Function.update_apply]
  have h1c37 : μ1 (CTX + 37) = ((sr2lakptPTaV0 x.SC numR nP lay : ℕ) : ℤ) := by
    rw [hμ1]; simp [Function.update_apply]
  have h1c38 : μ1 (CTX + 38) = ((sr2lakptPTaVIS x.SC numR nP lay : ℕ) : ℤ) := by
    rw [hμ1]; simp [Function.update_apply]
  have h1c39 : μ1 (CTX + 39) = ((sr2lakptPTaPB x.SC numR nP lay : ℕ) : ℤ) := by
    rw [hμ1]; simp [Function.update_apply]
  have H1 : Sr2lakptPTEnv lim μ1 CTX x lay φ π numR :=
    ⟨T0.keepR hOC (fun a ha h1 h2 h3 => hk1 a h3 ▸ rfl), hnR, hty, hJT, hstd, hsp, hword,
      h1c21, h1c22, h1c23, h1c24, h1c25, h1c26, h1c27, h1c28, h1c29, h1c33, h1c34, h1c35, h1c36,
      h1c37, h1c38, h1c39⟩
  subst hN
  refine (h μ1 H1 hk1).mono (by light_time) (fun σ hσ => hσ)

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
# W16(a) affine kind RAM, point data: pieces C1 (USN..SH) (`ModSr2LayAffineKindRamFrPtsPtT9`)

Prefix `sr2lakptPT`. Transport helpers, the time pieces, and `sr2lakptPT_C1`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.style.longLine false

/-- Time of the piece C1. -/
def sr2lakptPTT1 (numR nP numJ : ℕ) (lay : Sr2lakLay) : ℕ :=
  let B := sr2lakptPTB numR nP numJ lay
  sr2lkrf2T numR nP lay.mF (sr2lakptUT lay B) + sr2lkrf2T numR nP 1 (sr2lakptCdT lay.mF) +
    sr2lkrf2T numR nP lay.dX sr2lakptGaT + sr2lkrf2T numR nP 1 sr2lakptGaT +
    sr2lkrf2T numR nP lay.mO (sr2lakptP1T lay (sr2lakptPTXc lay) B) +
    sr2lkrf2T numR nP lay.mO (sr2lakptP3T lay (sr2lakptPTXp lay) B) + sr2lakptShT (numR * nP * lay.mO)

/-- Time of the piece C2. -/
def sr2lakptPTT2 (numR nP numJ : ℕ) (lay : Sr2lakLay) : ℕ :=
  let B := sr2lakptPTB numR nP numJ lay
  sr2lkrf2T numR nP lay.mO (sr2lakptWsT lay.dX) + sr2lkrf2T numR nP 1 (sr2lakptCdT lay.mO) +
    sr2lkrf2T numR nP lay.dZ sr2lakptGaT + sr2lkrf2T numR nP 1 sr2lakptGaT +
    sr2lkrf2T numR nP lay.nB (sr2lakptYbT lay) +
    sr2lkrf2T numR nP lay.nB (sr2lakptKbETX lay (sr2lakptPTXc lay) B)

/-- Time of the piece C3 (constants 1 and OUTER). -/
def sr2lakptPTT3 (numR nP numJ : ℕ) (lay : Sr2lakLay) : ℕ :=
  let B := sr2lakptPTB numR nP numJ lay
  sr2lakptPCTM lay.US lay.OS lay.FS + sr2lakptPCRTM lay.mF + sr2lkrf2T numR nP 1 (sr2lakptBnT B lay.US)

/-- Time of the piece C4 (constants 2, RPRE, MPRE). -/
def sr2lakptPTT4 (numR nP numJ : ℕ) (lay : Sr2lakLay) : ℕ :=
  let B := sr2lakptPTB numR nP numJ lay
  sr2lakptPCTM lay.UT lay.OT lay.FT + sr2lakptPKTM lay + sr2lkrf2T numR nP 1 (sr2lakptBnT B lay.UT) +
    sr2lkrf2T numR numJ 1 (sr2lakptPMT lay (sr2lakptPTXm lay) B)

theorem sr2lakptPTT1_def (numR nP numJ : ℕ) (lay : Sr2lakLay) : sr2lakptPTT1 numR nP numJ lay =
    sr2lkrf2T numR nP lay.mF (sr2lakptUT lay (sr2lakptPTB numR nP numJ lay)) + sr2lkrf2T numR nP 1 (sr2lakptCdT lay.mF) +
    sr2lkrf2T numR nP lay.dX sr2lakptGaT + sr2lkrf2T numR nP 1 sr2lakptGaT +
    sr2lkrf2T numR nP lay.mO (sr2lakptP1T lay (sr2lakptPTXc lay) (sr2lakptPTB numR nP numJ lay)) +
    sr2lkrf2T numR nP lay.mO (sr2lakptP3T lay (sr2lakptPTXp lay) (sr2lakptPTB numR nP numJ lay)) + sr2lakptShT (numR * nP * lay.mO) := rfl

theorem sr2lakptPTT2_def (numR nP numJ : ℕ) (lay : Sr2lakLay) : sr2lakptPTT2 numR nP numJ lay =
    sr2lkrf2T numR nP lay.mO (sr2lakptWsT lay.dX) + sr2lkrf2T numR nP 1 (sr2lakptCdT lay.mO) +
    sr2lkrf2T numR nP lay.dZ sr2lakptGaT + sr2lkrf2T numR nP 1 sr2lakptGaT +
    sr2lkrf2T numR nP lay.nB (sr2lakptYbT lay) +
    sr2lkrf2T numR nP lay.nB (sr2lakptKbETX lay (sr2lakptPTXc lay) (sr2lakptPTB numR nP numJ lay)) := rfl

theorem sr2lakptPTT3_def (numR nP numJ : ℕ) (lay : Sr2lakLay) : sr2lakptPTT3 numR nP numJ lay =
    sr2lakptPCTM lay.US lay.OS lay.FS + sr2lakptPCRTM lay.mF + sr2lkrf2T numR nP 1 (sr2lakptBnT (sr2lakptPTB numR nP numJ lay) lay.US) := rfl

theorem sr2lakptPTT4_def (numR nP numJ : ℕ) (lay : Sr2lakLay) : sr2lakptPTT4 numR nP numJ lay =
    sr2lakptPCTM lay.UT lay.OT lay.FT + sr2lakptPKTM lay + sr2lkrf2T numR nP 1 (sr2lakptBnT (sr2lakptPTB numR nP numJ lay) lay.UT) +
    sr2lkrf2T numR numJ 1 (sr2lakptPMT lay (sr2lakptPTXm lay) (sr2lakptPTB numR nP numJ lay)) := rfl

theorem sr2lakptPTTP_eq (numR nP numJ : ℕ) (lay : Sr2lakLay) :
    sr2lakptPTTP numR nP numJ lay = sr2lakptPTT1 numR nP numJ lay + sr2lakptPTT2 numR nP numJ lay +
      sr2lakptPTT3 numR nP numJ lay + sr2lakptPTT4 numR nP numJ lay + 5000 := by
  unfold sr2lakptPTTP sr2lakptPTT1 sr2lakptPTT2 sr2lakptPTT3 sr2lakptPTT4
  simp only []
  omega


/-- Links between the two normal forms of a product with `numR * nP` (omega and simp push casts differently). -/
theorem sr2lakptPT_links (numR nP a : ℕ) : ((numR * nP : ℕ) : ℤ) * (a : ℤ) = (numR : ℤ) * nP * a := by
  push_cast; ring

/-! ## Transport helpers -/

theorem sr2lakptPT_tr {CTX TAB n PB A m : ℕ} {μa μb : ℕ → ℤ} {f : ℕ → ℤ}
    (hk : ∀ a, Sr2lakptPfOut CTX TAB n PB a → μb a = μa a)
    (h1 : TAB + n ≤ A ∨ A + m ≤ TAB) (h2 : A + m ≤ PB) (h3 : A + m ≤ CTX ∨ CTX + 2 ≤ A)
    (hf : ∀ i < m, μa (A + i) = f i) : ∀ i < m, μb (A + i) = f i := fun i hi => by
  rw [hk _ ⟨by omega, by omega, by omega⟩]; exact hf i hi

theorem sr2lakptPT_trX {CTX TAB n PB A n1 n2 m : ℕ} {μa μb : ℕ → ℤ} {f : ∀ l₁ l₂ i : ℕ, i < m → ℤ}
    (hk : ∀ a, Sr2lakptPfOut CTX TAB n PB a → μb a = μa a)
    (h1 : TAB + n ≤ A ∨ A + n1 * n2 * m ≤ TAB) (h2 : A + n1 * n2 * m ≤ PB)
    (h3 : A + n1 * n2 * m ≤ CTX ∨ CTX + 2 ≤ A)
    (hf : ∀ l₁ < n1, ∀ l₂ < n2, ∀ i (hi : i < m), μa (A + (l₁ * n2 + l₂) * m + i) = f l₁ l₂ i hi) :
    ∀ l₁ < n1, ∀ l₂ < n2, ∀ i (hi : i < m), μb (A + (l₁ * n2 + l₂) * m + i) = f l₁ l₂ i hi :=
  fun l₁ h1' l₂ h2' i hi => by
  have hi' := sr2lakptPT_idx3 h1' h2' hi
  rw [hk _ ⟨by omega, by omega, by omega⟩]; exact hf l₁ h1' l₂ h2' i hi

theorem sr2lakptPT_trS {CTX PB A m : ℕ} {μa μb : ℕ → ℤ} {f : ℕ → ℤ}
    (hk : ∀ a < PB, (a < CTX + 30 ∨ CTX + 33 ≤ a) → μb a = μa a)
    (h2 : A + m ≤ PB) (h3 : A + m ≤ CTX + 30 ∨ CTX + 33 ≤ A)
    (hf : ∀ i < m, μa (A + i) = f i) : ∀ i < m, μb (A + i) = f i := fun i hi => by
  rw [hk _ (by omega) (by omega)]; exact hf i hi

theorem sr2lakptPT_trXS {CTX PB A n1 n2 m : ℕ} {μa μb : ℕ → ℤ} {f : ∀ l₁ l₂ i : ℕ, i < m → ℤ}
    (hk : ∀ a < PB, (a < CTX + 30 ∨ CTX + 33 ≤ a) → μb a = μa a)
    (h2 : A + n1 * n2 * m ≤ PB) (h3 : A + n1 * n2 * m ≤ CTX + 30 ∨ CTX + 33 ≤ A)
    (hf : ∀ l₁ < n1, ∀ l₂ < n2, ∀ i (hi : i < m), μa (A + (l₁ * n2 + l₂) * m + i) = f l₁ l₂ i hi) :
    ∀ l₁ < n1, ∀ l₂ < n2, ∀ i (hi : i < m), μb (A + (l₁ * n2 + l₂) * m + i) = f l₁ l₂ i hi :=
  fun l₁ h1' l₂ h2' i hi => by
  have hi' := sr2lakptPT_idx3 h1' h2' hi
  rw [hk _ (by omega) (by omega)]; exact hf l₁ h1' l₂ h2' i hi

set_option maxHeartbeats 8000000 in
/-- **The piece C1**: USN, UC, CXP, CAC, V0N, VIS, SH. -/
theorem sr2lakptPT_C1 {lim : Limits} {P : Program} {d b : ℕ} {rest : Stmt} {Q : State → Prop} {TT : ℕ}
    {LT lay : Sr2lakLay} {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR CTX : ℕ}
    {x : Sr2lakptCx} {μ1 : ℕ → ℤ}
    (hcl : ∀ i (h : i < 54), P[b + i]? = some ((sr2lakptPTCode LT b)[i]'(by rw [sr2lakptPTCode_len]; exact h)))
    (hty : Sr2lakptSameTy LT lay)
    (H1 : Sr2lakptPTEnv lim μ1 CTX x lay φ π numR) (hd : d + 8 ≤ lim.depth)
    (hT : sr2lakptPTT1 numR nP numJ lay + 400 ≤ TT)
    (h : ∀ (r : ℤ) (μ8 : ℕ → ℤ), Sr2lakptPTEnv lim μ8 CTX x lay φ π numR →
      (∀ a < x.O + 3, μ8 a = μ1 a) →
      (∀ l₁ < numR, ∀ l₂ < nP, ∀ i (hi : i < lay.dX),
        μ8 (sr2lakptCXP x.O numR nP numJ lay.nB + (l₁ * nP + l₂) * lay.dX + i) =
          ((sr2lagCX φ (sr2lagU φ l₁ l₂) ⟨i, hi⟩).val : ℤ)) →
      (∀ r < numR * nP, μ8 (sr2lakptPTaCAC x.SC numR nP lay + r) =
        (sr2lagCodeS lay.mF (sr2lagCA φ (sr2lagU φ (r / nP) (r % nP))) : ℤ)) →
      (∀ l₁ < numR, ∀ l₂ < nP, ∀ s (hs : s < lay.mO),
        μ8 (sr2lakptPTaVSN x.SC numR nP lay + (l₁ * nP + l₂) * lay.mO + s) =
          (sr2lakptW (sr2lagV φ l₁ l₂ ⟨s, hs⟩) : ℤ)) →
      Ends lim P d rest ⟨frame (sr2lakptPTRL numR nP numJ CTX x lay ++ [r]), μ8⟩
        (TT - (sr2lakptPTT1 numR nP numJ lay + 400)) Q) :
    Ends lim P d (sr2lakptPTC1K b rest) ⟨frame (sr2lakptPTRL numR nP numJ CTX x lay), μ1⟩ TT Q := by
  obtain ⟨aUC, aCAC, aV0, aVIS, aVSN, aWSN, aWC, aCBC, aPB, aCXP, aCKP, aYB, aKB, hctx, hOC, hCS,
    hSCPB, hPBs, hSW, z1, z2, z3, z4, z5, z6, z7⟩ := sr2lakptPT_addr H1
  have hSH : x.SH ≤ x.SC := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hh, _⟩ := H1.geo
    omega
  have l1 := sr2lakptPT_links numR nP lay.mF
  have l2 := sr2lakptPT_links numR nP lay.mO
  have l3 := sr2lakptPT_links numR nP lay.nB
  have l4 := sr2lakptPT_links numR nP lay.dX
  have l5 := sr2lakptPT_links numR nP lay.dZ
  obtain ⟨hT1, hT2⟩ := hty
  have hT1d := sr2lakptPTT1_def numR nP numJ lay
  have c0a := hcl 1 (by norm_num)
  have c0b := hcl 2 (by norm_num)
  have c0c := hcl 3 (by norm_num)
  have c1a := hcl 4 (by norm_num)
  have c1b := hcl 5 (by norm_num)
  have c1c := hcl 6 (by norm_num)
  have c2a := hcl 7 (by norm_num)
  have c2b := hcl 8 (by norm_num)
  have c2c := hcl 9 (by norm_num)
  have c3a := hcl 10 (by norm_num)
  have c3b := hcl 11 (by norm_num)
  have c3c := hcl 12 (by norm_num)
  have c4a := hcl 13 (by norm_num)
  have c4b := hcl 14 (by norm_num)
  have c4c := hcl 15 (by norm_num)
  have c5a := hcl 16 (by norm_num)
  have c5b := hcl 17 (by norm_num)
  have c5c := hcl 18 (by norm_num)
  have c46 := hcl 46 (by norm_num)
  have c51 := hcl 51 (by norm_num)
  have c52 := hcl 52 (by norm_num)
  have c53 := hcl 53 (by norm_num)
  simp [sr2lakptPTCode, sr2lakptPTExprs, sr2lakptPTFill, List.zipIdx] at c0a c0b c0c c1a c1b c1c c2a c2b c2c c3a c3b c3c c4a c4b c4c c5a c5b c5c c46 c51 c52 c53
  rw [sr2lakptPT_congrU ⟨hT1, hT2⟩] at c0c
  rw [sr2lakptPT_congrP1 ⟨hT1, hT2⟩] at c4c
  rw [sr2lakptPT_congrP3 ⟨hT1, hT2⟩] at c5c
  unfold sr2lakptPTRL
  unfold sr2lakptPTC1K
  have hU1 := sr2lakptPT_usn c0a c0b c0c c51 c52 c53 H1 (d := d + 1) (by omega)
  ram_light_begin
  ram_light_call hU1 with r1 μ2 ⟨hr1, hUN, hk2⟩
  have H2 := H1.keepPf hk2 (Or.inr le_rfl) hSCPB
  have hU2 := sr2lakptPT_uc c1a c1b c1c c51 c52 c53 H2 (d := d + 1) (by omega) hUN
  ram_light_call hU2 with r2 μ3 ⟨hr2, hUCr, hk3⟩
  have H3 := H2.keepPf hk3 (Or.inr (by omega)) hSCPB
  have hUCs : ∀ l₁ < numR, ∀ l₂ < nP, μ3 (sr2lakptPTaUC x.SC numR nP lay + (l₁ * nP + l₂)) =
      (sr2lagCodeS lay.mF (sr2lagU φ l₁ l₂) : ℤ) := fun l₁ h1 l₂ h2 => by
    rw [hUCr l₁ h1 l₂ h2, sr2lakptPTUv_code φ l₁ l₂ h2]
  have hX3 := sr2lakptPT_cxp c2a c2b c2c c51 c52 c53 H3 (d := d + 1) (by omega) hUCs
  ram_light_call hX3 with r3 μ4 ⟨hr3, hCXr, hk4⟩
  have H4 := H3.keepPf hk4 (Or.inl ⟨by omega, by omega⟩) hSCPB
  have hUC4 : ∀ l₁ < numR, ∀ l₂ < nP, μ4 (sr2lakptPTaUC x.SC numR nP lay + (l₁ * nP + l₂)) =
      (sr2lagCodeS lay.mF (sr2lagU φ l₁ l₂) : ℤ) := fun l₁ h1 l₂ h2 => by
    have hi := sr2lakptPT_idx2 h1 h2
    rw [hk4 (sr2lakptPTaUC x.SC numR nP lay + (l₁ * nP + l₂)) ⟨by omega, Or.inr (by omega), Or.inr (by omega)⟩]
    exact hUCs l₁ h1 l₂ h2
  have hA4 := sr2lakptPT_cac c3a c3b c3c c51 c52 c53 H4 (d := d + 1) (by omega) hUC4
  ram_light_call hA4 with r4 μ5 ⟨hr4, hCAr, hk5⟩
  have H5 := H4.keepPf hk5 (Or.inr (by omega)) hSCPB
  have hV5 := sr2lakptPT_v0 c4a c4b c4c c51 c52 c53 H5 (d := d + 1) (by omega)
  ram_light_call hV5 with r5 μ6 ⟨hr5, hV0r, hk6⟩
  have H6 := H5.keepPf hk6 (Or.inr (by omega)) hSCPB
  have hV6 := sr2lakptPT_vis c5a c5b c5c c51 c52 c53 H6 (d := d + 1) (by omega)
  ram_light_call hV6 with r6 μ7 ⟨hr6, hVIr, hk7⟩
  have H7 := H6.keepPf hk7 (Or.inr (by omega)) hSCPB
  have hV0t : ∀ l₁ < numR, ∀ l₂ < nP, ∀ s (hs : s < lay.mO),
      μ7 (sr2lakptPTaV0 x.SC numR nP lay + (l₁ * nP + l₂) * lay.mO + s) = (sr2lakptW (sr2lakptP0Wd φ l₁ l₂ s) : ℤ) :=
    fun l₁ h1 l₂ h2 s hs => by
    have hi := sr2lakptPT_idx3 h1 h2 hs
    rw [hk7 (sr2lakptPTaV0 x.SC numR nP lay + (l₁ * nP + l₂) * lay.mO + s) ⟨by omega, Or.inl (by omega), Or.inr (by omega)⟩]
    exact hV0r l₁ h1 l₂ h2 s hs
  have rSH : μ7 ((CTX : ℤ) + 6).toNat = (x.SH : ℤ) := by
    rw [show ((CTX : ℤ) + 6).toNat = CTX + 6 by omega]; exact H7.tabs.c6
  have hS7 := sr2lakptPT_vsn c46 H7 (d := d + 1) hV0t hVIr
  ram_light_call hS7 using rSH with r7 μ8 ⟨hVSr, hk8⟩
  have hk8' : ∀ a, Sr2lakptPfOut CTX (sr2lakptPTaVSN x.SC numR nP lay) (numR * nP * lay.mO)
      (sr2lakptPTaPB x.SC numR nP lay) a → μ8 a = μ7 a := fun a ha => hk8 a ha.2.1
  have H8 := H7.keepW fun a ha _ _ _ => hk8 a (Or.inl (by omega))
  have hkO : ∀ a < x.O + 3, μ8 a = μ1 a := fun a ha => by
    rw [hk8' a ⟨by omega, by omega, by omega⟩, hk7 a ⟨by omega, by omega, by omega⟩,
      hk6 a ⟨by omega, by omega, by omega⟩, hk5 a ⟨by omega, by omega, by omega⟩,
      hk4 a ⟨by omega, by omega, by omega⟩, hk3 a ⟨by omega, by omega, by omega⟩,
      hk2 a ⟨by omega, by omega, by omega⟩]
  have hCX8 : ∀ l₁ < numR, ∀ l₂ < nP, ∀ i (hi : i < lay.dX),
      μ8 (sr2lakptCXP x.O numR nP numJ lay.nB + (l₁ * nP + l₂) * lay.dX + i) = ((sr2lagCX φ (sr2lagU φ l₁ l₂) ⟨i, hi⟩).val : ℤ) := by
    refine sr2lakptPT_trX (f := fun l₁ l₂ i hi => ((sr2lagCX φ (sr2lagU φ l₁ l₂) ⟨i, hi⟩).val : ℤ)) hk8' (by omega) (by omega) (by omega) ?_
    refine sr2lakptPT_trX hk7 (by omega) (by omega) (by omega) ?_
    refine sr2lakptPT_trX hk6 (by omega) (by omega) (by omega) ?_
    refine sr2lakptPT_trX hk5 (by omega) (by omega) (by omega) ?_
    exact hCXr
  have hCAf5 := sr2lakptPT_toflat1 (f := fun l₁ l₂ => sr2lagCodeS lay.mF (sr2lagCA φ (sr2lagU φ l₁ l₂)))
    (n1 := numR) (n2 := nP) (A := sr2lakptPTaCAC x.SC numR nP lay) (μ := μ5) hCAr
  have hCAf8 : ∀ r < numR * nP, μ8 (sr2lakptPTaCAC x.SC numR nP lay + r) =
      (sr2lagCodeS lay.mF (sr2lagCA φ (sr2lagU φ (r / nP) (r % nP))) : ℤ) := by
    have e6 := sr2lakptPT_tr hk6 (by omega) (by omega) (by omega) hCAf5
    have e7 := sr2lakptPT_tr hk7 (by omega) (by omega) (by omega) e6
    have e8 := sr2lakptPT_tr hk8' (by omega) (by omega) (by omega) e7
    exact e8
  ram_refine RamLib.Ends.listPieceLast (h r7 μ8 H8 hkO hCX8 hCAf8 hVSr) (fun σ hσ => hσ)
  ram_time? []

set_option maxHeartbeats 8000000 in
/-- **The piece C2**: WSN, WC, CKP, CBC, YB, KB. -/
theorem sr2lakptPT_C2 {lim : Limits} {P : Program} {d b : ℕ} {rest : Stmt} {Q : State → Prop} {TT : ℕ}
    {LT lay : Sr2lakLay} {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR CTX : ℕ}
    {x : Sr2lakptCx} {μ8 : ℕ → ℤ} {r0 : ℤ}
    (hcl : ∀ i (h : i < 54), P[b + i]? = some ((sr2lakptPTCode LT b)[i]'(by rw [sr2lakptPTCode_len]; exact h)))
    (hty : Sr2lakptSameTy LT lay)
    (H8 : Sr2lakptPTEnv lim μ8 CTX x lay φ π numR) (hd : d + 8 ≤ lim.depth)
    (hT : sr2lakptPTT2 numR nP numJ lay + 400 ≤ TT)
    (hCX8 : ∀ l₁ < numR, ∀ l₂ < nP, ∀ i (hi : i < lay.dX),
      μ8 (sr2lakptCXP x.O numR nP numJ lay.nB + (l₁ * nP + l₂) * lay.dX + i) =
        ((sr2lagCX φ (sr2lagU φ l₁ l₂) ⟨i, hi⟩).val : ℤ))
    (hCAf8 : ∀ r < numR * nP, μ8 (sr2lakptPTaCAC x.SC numR nP lay + r) =
      (sr2lagCodeS lay.mF (sr2lagCA φ (sr2lagU φ (r / nP) (r % nP))) : ℤ))
    (hVSr : ∀ l₁ < numR, ∀ l₂ < nP, ∀ s (hs : s < lay.mO),
      μ8 (sr2lakptPTaVSN x.SC numR nP lay + (l₁ * nP + l₂) * lay.mO + s) =
        (sr2lakptW (sr2lagV φ l₁ l₂ ⟨s, hs⟩) : ℤ))
    (h : ∀ (r : ℤ) (μ14 : ℕ → ℤ), Sr2lakptPTEnv lim μ14 CTX x lay φ π numR →
      (∀ a < x.O + 3, μ14 a = μ8 a) →
      (∀ l₁ < numR, ∀ l₂ < nP, ∀ i (hi : i < lay.dX),
        μ14 (sr2lakptCXP x.O numR nP numJ lay.nB + (l₁ * nP + l₂) * lay.dX + i) =
          ((sr2lagCX φ (sr2lagU φ l₁ l₂) ⟨i, hi⟩).val : ℤ)) →
      (∀ r < numR * nP, μ14 (sr2lakptPTaCAC x.SC numR nP lay + r) =
        (sr2lagCodeS lay.mF (sr2lagCA φ (sr2lagU φ (r / nP) (r % nP))) : ℤ)) →
      (∀ r < numR * nP, μ14 (sr2lakptPTaCBC x.SC numR nP lay + r) =
        (sr2lagCodeS lay.mO (sr2lagCB φ (sr2lagU φ (r / nP) (r % nP)) (sr2lagV φ (r / nP) (r % nP))) : ℤ)) →
      (∀ l₁ < numR, ∀ l₂ < nP, ∀ β < lay.nB,
        μ14 (sr2lakptYB x.O numR nP numJ + (l₁ * nP + l₂) * lay.nB + β) = (sr2lakptY lay φ l₁ l₂ β : ℤ)) →
      (∀ l₁ < numR, ∀ l₂ < nP, ∀ β < lay.nB,
        μ14 (sr2lakptKB x.O numR nP numJ lay.nB + (l₁ * nP + l₂) * lay.nB + β) = (sr2lakptK lay φ l₁ l₂ β : ℤ)) →
      (∀ l₁ < numR, ∀ l₂ < nP, ∀ i (hi : i < lay.dZ),
        μ14 (sr2lakptCKP x.O numR nP numJ lay.nB lay.dX + (l₁ * nP + l₂) * lay.dZ + i) =
          ((sr2lagCK φ (sr2lagU φ l₁ l₂) (sr2lagV φ l₁ l₂) ⟨i, hi⟩).val : ℤ)) →
      Ends lim P d rest ⟨frame (sr2lakptPTRL numR nP numJ CTX x lay ++ [r]), μ14⟩
        (TT - (sr2lakptPTT2 numR nP numJ lay + 400)) Q) :
    Ends lim P d (sr2lakptPTC2K b rest) ⟨frame (sr2lakptPTRL numR nP numJ CTX x lay ++ [r0]), μ8⟩ TT Q := by
  obtain ⟨aUC, aCAC, aV0, aVIS, aVSN, aWSN, aWC, aCBC, aPB, aCXP, aCKP, aYB, aKB, hctx, hOC, hCS,
    hSCPB, hPBs, hSW, z1, z2, z3, z4, z5, z6, z7⟩ := sr2lakptPT_addr H8
  have hSH : x.SH ≤ x.SC := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hh, _⟩ := H8.geo
    omega
  have l1 := sr2lakptPT_links numR nP lay.mF
  have l2 := sr2lakptPT_links numR nP lay.mO
  have l3 := sr2lakptPT_links numR nP lay.nB
  have l4 := sr2lakptPT_links numR nP lay.dX
  have l5 := sr2lakptPT_links numR nP lay.dZ
  have hT1d := sr2lakptPTT2_def numR nP numJ lay
  obtain ⟨hT1, hT2⟩ := hty
  have c6a := hcl 19 (by norm_num)
  have c6b := hcl 20 (by norm_num)
  have c6c := hcl 21 (by norm_num)
  have c7a := hcl 22 (by norm_num)
  have c7b := hcl 23 (by norm_num)
  have c7c := hcl 24 (by norm_num)
  have c8a := hcl 25 (by norm_num)
  have c8b := hcl 26 (by norm_num)
  have c8c := hcl 27 (by norm_num)
  have c9a := hcl 28 (by norm_num)
  have c9b := hcl 29 (by norm_num)
  have c9c := hcl 30 (by norm_num)
  have c10a := hcl 31 (by norm_num)
  have c10b := hcl 32 (by norm_num)
  have c10c := hcl 33 (by norm_num)
  have c11a := hcl 34 (by norm_num)
  have c11b := hcl 35 (by norm_num)
  have c11c := hcl 36 (by norm_num)
  have c51 := hcl 51 (by norm_num)
  have c52 := hcl 52 (by norm_num)
  have c53 := hcl 53 (by norm_num)
  simp [sr2lakptPTCode, sr2lakptPTExprs, sr2lakptPTFill, List.zipIdx] at c6a c6b c6c c7a c7b c7c c8a c8b c8c c9a c9b c9c c10a c10b c10c c11a c11b c11c c51 c52 c53
  rw [sr2lakptPT_congrYb ⟨hT1, hT2⟩] at c10c
  rw [sr2lakptPT_congrKb ⟨hT1, hT2⟩] at c11c
  unfold sr2lakptPTRL
  unfold sr2lakptPTC2K
  have hW8 := sr2lakptPT_wsn c6a c6b c6c c51 c52 c53 H8 (d := d + 1) (by omega) hCX8 hVSr
  ram_light_begin
  ram_light_call hW8 with r8 μ9 ⟨hr8, hWSr, hk9⟩
  have H9 := H8.keepPf hk9 (Or.inr (by omega)) hSCPB
  have hw9 := sr2lakptPT_toflat (f := fun l₁ l₂ s => sr2lakptPTw φ l₁ l₂ s) (n1 := numR) (n2 := nP)
    (m := lay.mO) (A := sr2lakptPTaWSN x.SC numR nP lay) (μ := μ9) hWSr
  have hC9 := sr2lakptPT_wc c7a c7b c7c c51 c52 c53 H9 (d := d + 1) (by omega)
    (wv := fun r s => sr2lakptPTw φ (r / nP) (r % nP) s) hw9 (fun r hr s hs => sr2lakptPTw_lt φ _ _ _)
  ram_light_call hC9 with r9 μ10 ⟨hr9, hWCr, hk10⟩
  have H10 := H9.keepPf hk10 (Or.inr (by omega)) hSCPB
  have hWCs : ∀ l₁ < numR, ∀ l₂ < nP, μ10 (sr2lakptPTaWC x.SC numR nP lay + (l₁ * nP + l₂)) =
      (sr2lagCodeS lay.mO (sr2lakptPTwd φ l₁ l₂) : ℤ) := fun l₁ h1 l₂ h2 => by
    have := hWCr l₁ h1 l₂ h2
    obtain ⟨e1, e2⟩ := sr2lakptPT_dm (l₁ := l₁) h2
    simp only [e1, e2] at this
    rw [this, sr2lakptPTw_nms]
  have hg10 := sr2lakptPT_toflat1 (f := fun l₁ l₂ => (sr2lagCodeS lay.mO (sr2lakptPTwd φ l₁ l₂) : ℤ).toNat)
    (n1 := numR) (n2 := nP) (A := sr2lakptPTaWC x.SC numR nP lay) (μ := μ10) (fun l₁ h1 l₂ h2 => by rw [hWCs l₁ h1 l₂ h2]; simp)
  have hK10 := sr2lakptPT_ckp c8a c8b c8c c51 c52 c53 H10 (d := d + 1) (by omega)
    (g := fun r => sr2lagCodeS lay.mO (sr2lakptPTwd φ (r / nP) (r % nP)))
    (fun r hr => by have := hg10 r hr; simpa using this)
    (fun r hr => sr2lakptPTwd_lt φ _ _)
  ram_light_call hK10 with r10 μ11 ⟨hr10, hCKr, hk11⟩
  have H11 := H10.keepPf hk11 (Or.inl ⟨by omega, by omega⟩) hSCPB
  have hWC11 : ∀ r < numR * nP, μ11 (sr2lakptPTaWC x.SC numR nP lay + r) =
      (sr2lagCodeS lay.mO (sr2lakptPTwd φ (r / nP) (r % nP)) : ℤ) := fun r hr => by
    rw [hk11 _ ⟨by omega, by omega, by omega⟩]
    have := hg10 r hr
    simpa using this
  have hCK11 : ∀ l₁ < numR, ∀ l₂ < nP, ∀ i (hi : i < lay.dZ),
      μ11 (sr2lakptCKP x.O numR nP numJ lay.nB lay.dX + (l₁ * nP + l₂) * lay.dZ + i) =
        ((sr2lagCK φ (sr2lagU φ l₁ l₂) (sr2lagV φ l₁ l₂) ⟨i, hi⟩).val : ℤ) := fun l₁ h1 l₂ h2 i hi => by
    have := hCKr l₁ h1 l₂ h2 i hi
    obtain ⟨e1, e2⟩ := sr2lakptPT_dm (l₁ := l₁) h2
    simp only [e1, e2] at this
    have h := sr2lakptPTwd_ck φ l₁ l₂ ⟨i, hi⟩
    rw [this]
    exact_mod_cast h
  have hCX9 := sr2lakptPT_trX (f := fun l₁ l₂ i hi => ((sr2lagCX φ (sr2lagU φ l₁ l₂) ⟨i, hi⟩).val : ℤ)) hk9 (by omega) (by omega) (by omega) hCX8
  have hCX10 := sr2lakptPT_trX (f := fun l₁ l₂ i hi => ((sr2lagCX φ (sr2lagU φ l₁ l₂) ⟨i, hi⟩).val : ℤ)) hk10 (by omega) (by omega) (by omega) hCX9
  have hCX11 := sr2lakptPT_trX (f := fun l₁ l₂ i hi => ((sr2lagCX φ (sr2lagU φ l₁ l₂) ⟨i, hi⟩).val : ℤ)) hk11 (by omega) (by omega) (by omega) hCX10
  have hCBg := sr2lakptPT_cbc c9a c9b c9c c51 c52 c53 H11 (d := d + 1) (by omega)
    (g := fun r => sr2lagCodeS lay.mO (sr2lakptPTwd φ (r / nP) (r % nP)))
    (fun r hr => by have := hWC11 r hr; simpa using this) (fun r hr => sr2lakptPTwd_lt φ _ _)
  ram_light_call hCBg with r11 μ12 ⟨hr11, hCBr, hk12⟩
  have H12 := H11.keepPf hk12 (Or.inr (by omega)) hSCPB
  have hCX12 := sr2lakptPT_trX (f := fun l₁ l₂ i hi => ((sr2lagCX φ (sr2lagU φ l₁ l₂) ⟨i, hi⟩).val : ℤ)) hk12 (by omega) (by omega) (by omega) hCX11
  have hCBs : ∀ l₁ < numR, ∀ l₂ < nP, μ12 (sr2lakptPTaCBC x.SC numR nP lay + (l₁ * nP + l₂)) =
      (sr2lagCodeS lay.mO (sr2lagCB φ (sr2lagU φ l₁ l₂) (sr2lagV φ l₁ l₂)) : ℤ) := fun l₁ h1 l₂ h2 => by
    have := hCBr l₁ h1 l₂ h2
    obtain ⟨e1, e2⟩ := sr2lakptPT_dm (l₁ := l₁) h2
    simp only [e1, e2] at this
    rw [this, sr2lakptPTwd_cb]
  have hcb := sr2lakptPT_toflat1 (f := fun l₁ l₂ => sr2lagCodeS lay.mO (sr2lagCB φ (sr2lagU φ l₁ l₂) (sr2lagV φ l₁ l₂)))
    (n1 := numR) (n2 := nP) (A := sr2lakptPTaCBC x.SC numR nP lay) (μ := μ12) hCBs
  have hYg := sr2lakptPT_yb c10a c10b c10c c51 c52 c53 H12 (d := d + 1) (by omega)
    (cb := fun r => sr2lagCodeS lay.mO (sr2lagCB φ (sr2lagU φ (r / nP) (r % nP)) (sr2lagV φ (r / nP) (r % nP))))
    hcb (fun r hr => sr2lakpt_codeS_lt _ _)
  ram_light_call hYg with r12 μ13 ⟨hr12, hYr, hk13⟩
  have H13 := H12.keepPf hk13 (Or.inl ⟨by omega, by omega⟩) hSCPB
  have hCX13 := sr2lakptPT_trX (f := fun l₁ l₂ i hi => ((sr2lagCX φ (sr2lagU φ l₁ l₂) ⟨i, hi⟩).val : ℤ)) hk13 (by omega) (by omega) (by omega) hCX12
  have hYs : ∀ l₁ < numR, ∀ l₂ < nP, ∀ β < lay.nB,
      μ13 (sr2lakptYB x.O numR nP numJ + (l₁ * nP + l₂) * lay.nB + β) = (sr2lakptY lay φ l₁ l₂ β : ℤ) := fun l₁ h1 l₂ h2 β hβ => by
    have := hYr l₁ h1 l₂ h2 β hβ
    obtain ⟨e1, e2⟩ := sr2lakptPT_dm (l₁ := l₁) h2
    simp only [e1, e2] at this
    rw [this, sr2lakptYb_Y]
  have hKg := sr2lakptPT_kb c11a c11b c11c c51 c52 c53 H13 (d := d + 1) (by omega) hCX13
  ram_light_call hKg with r13 μ14 ⟨hr13, hKr, hk14⟩
  have H14 := H13.keepPf hk14 (Or.inl ⟨by omega, by omega⟩) hSCPB
  have hkO : ∀ a < x.O + 3, μ14 a = μ8 a := fun a ha => by
    rw [hk14 a ⟨by omega, by omega, by omega⟩, hk13 a ⟨by omega, by omega, by omega⟩,
      hk12 a ⟨by omega, by omega, by omega⟩, hk11 a ⟨by omega, by omega, by omega⟩,
      hk10 a ⟨by omega, by omega, by omega⟩, hk9 a ⟨by omega, by omega, by omega⟩]
  have hCX14 := sr2lakptPT_trX (f := fun l₁ l₂ i hi => ((sr2lagCX φ (sr2lagU φ l₁ l₂) ⟨i, hi⟩).val : ℤ)) hk14 (by omega) (by omega) (by omega) hCX13
  have hCA9 := sr2lakptPT_tr hk9 (by omega) (by omega) (by omega) hCAf8
  have hCA10 := sr2lakptPT_tr hk10 (by omega) (by omega) (by omega) hCA9
  have hCA11 := sr2lakptPT_tr hk11 (by omega) (by omega) (by omega) hCA10
  have hCA12 := sr2lakptPT_tr hk12 (by omega) (by omega) (by omega) hCA11
  have hCA13 := sr2lakptPT_tr hk13 (by omega) (by omega) (by omega) hCA12
  have hCA14 := sr2lakptPT_tr hk14 (by omega) (by omega) (by omega) hCA13
  have hcb13 := sr2lakptPT_tr hk13 (by omega) (by omega) (by omega) hcb
  have hcb14 := sr2lakptPT_tr hk14 (by omega) (by omega) (by omega) hcb13
  have hCK12 := sr2lakptPT_trX (f := fun l₁ l₂ i hi => ((sr2lagCK φ (sr2lagU φ l₁ l₂) (sr2lagV φ l₁ l₂) ⟨i, hi⟩).val : ℤ)) hk12 (by omega) (by omega) (by omega) hCK11
  have hCK13 := sr2lakptPT_trX (f := fun l₁ l₂ i hi => ((sr2lagCK φ (sr2lagU φ l₁ l₂) (sr2lagV φ l₁ l₂) ⟨i, hi⟩).val : ℤ)) hk13 (by omega) (by omega) (by omega) hCK12
  have hCK14 := sr2lakptPT_trX (f := fun l₁ l₂ i hi => ((sr2lagCK φ (sr2lagU φ l₁ l₂) (sr2lagV φ l₁ l₂) ⟨i, hi⟩).val : ℤ)) hk14 (by omega) (by omega) (by omega) hCK13
  have hY14 := sr2lakptPT_trX (f := fun l₁ l₂ β _ => (sr2lakptY lay φ l₁ l₂ β : ℤ)) hk14 (by omega) (by omega) (by omega) hYs
  ram_refine RamLib.Ends.listPieceLast (h r13 μ14 H14 hkO hCX14 hCA14 hcb14 hY14 hKr hCK14) (fun σ hσ => hσ)
  ram_time? []

set_option maxHeartbeats 8000000 in
/-- **The piece C3**: constants 1 (`srcW`, `RA`) and OUTER. -/
theorem sr2lakptPT_C3 {lim : Limits} {P : Program} {d b : ℕ} {rest : Stmt} {Q : State → Prop} {TT : ℕ}
    {LT lay : Sr2lakLay} {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR CTX : ℕ}
    {x : Sr2lakptCx} {μ14 : ℕ → ℤ} {r0 : ℤ}
    (hcl : ∀ i (h : i < 54), P[b + i]? = some ((sr2lakptPTCode LT b)[i]'(by rw [sr2lakptPTCode_len]; exact h)))
    (hty : Sr2lakptSameTy LT lay)
    (H14 : Sr2lakptPTEnv lim μ14 CTX x lay φ π numR) (hd : d + 8 ≤ lim.depth)
    (hT : sr2lakptPTT3 numR nP numJ lay + 700 ≤ TT)
    (hCX14 : ∀ l₁ < numR, ∀ l₂ < nP, ∀ i (hi : i < lay.dX),
      μ14 (sr2lakptCXP x.O numR nP numJ lay.nB + (l₁ * nP + l₂) * lay.dX + i) =
        ((sr2lagCX φ (sr2lagU φ l₁ l₂) ⟨i, hi⟩).val : ℤ))
    (hCA14 : ∀ r < numR * nP, μ14 (sr2lakptPTaCAC x.SC numR nP lay + r) =
      (sr2lagCodeS lay.mF (sr2lagCA φ (sr2lagU φ (r / nP) (r % nP))) : ℤ))
    (hcb14 : ∀ r < numR * nP, μ14 (sr2lakptPTaCBC x.SC numR nP lay + r) =
      (sr2lagCodeS lay.mO (sr2lagCB φ (sr2lagU φ (r / nP) (r % nP)) (sr2lagV φ (r / nP) (r % nP))) : ℤ))
    (h : ∀ (r s : ℤ) (μ20 : ℕ → ℤ), Sr2lakptPTEnv lim μ20 CTX x lay φ π numR →
      (∀ a < sr2lakptPTaPB x.SC numR nP lay, (a < x.O + 3 ∨ x.O + 3 + numR * nP ≤ a) →
        (a < CTX ∨ CTX + 2 ≤ a) → (a < CTX + 30 ∨ CTX + 33 ≤ a) → μ20 a = μ14 a) →
      (∀ l₁ < numR, ∀ l₂ < nP, μ20 (x.O + 3 + (l₁ * nP + l₂)) =
        (sr2lakptBnV l₂ lay.US nP lay.srcW (sr2lagRepsX φ).card (sr2lagRankA φ (sr2lagU φ l₁ l₂)) : ℤ)) →
      (∀ l₁ < numR, ∀ l₂ < nP, ∀ i (hi : i < lay.dX),
        μ20 (sr2lakptCXP x.O numR nP numJ lay.nB + (l₁ * nP + l₂) * lay.dX + i) =
          ((sr2lagCX φ (sr2lagU φ l₁ l₂) ⟨i, hi⟩).val : ℤ)) →
      (∀ r < numR * nP, μ20 (sr2lakptPTaCBC x.SC numR nP lay + r) =
        (sr2lagCodeS lay.mO (sr2lagCB φ (sr2lagU φ (r / nP) (r % nP)) (sr2lagV φ (r / nP) (r % nP))) : ℤ)) →
      Ends lim P d rest ⟨frame (sr2lakptPTRL numR nP numJ CTX x lay ++ [r, s]), μ20⟩
        (TT - (sr2lakptPTT3 numR nP numJ lay + 700)) Q) :
    Ends lim P d (sr2lakptPTC3K b rest) ⟨frame (sr2lakptPTRL numR nP numJ CTX x lay ++ [r0]), μ14⟩ TT Q := by
  obtain ⟨aUC, aCAC, aV0, aVIS, aVSN, aWSN, aWC, aCBC, aPB, aCXP, aCKP, aYB, aKB, hctx, hOC, hCS,
    hSCPB, hPBs, hSW, z1, z2, z3, z4, z5, z6, z7⟩ := sr2lakptPT_addr H14
  have hSH : x.SH ≤ x.SC := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hh, _⟩ := H14.geo
    omega
  obtain ⟨s1, s2, s3⟩ := H14.scr
  have hT1d := sr2lakptPTT3_def numR nP numJ lay
  obtain ⟨hT1, hT2⟩ := hty
  have hword := H14.hword
  have c12a := hcl 37 (by norm_num)
  have c12b := hcl 38 (by norm_num)
  have c12c := hcl 39 (by norm_num)
  have c47 := hcl 47 (by norm_num)
  have c49 := hcl 49 (by norm_num)
  have c51 := hcl 51 (by norm_num)
  have c52 := hcl 52 (by norm_num)
  have c53 := hcl 53 (by norm_num)
  simp [sr2lakptPTCode, sr2lakptPTExprs, sr2lakptPTFill, List.zipIdx] at c12a c12b c12c c47 c49 c51 c52 c53
  have hBge2 := sr2lakptPTB_ge2 numR nP numJ lay
  have hWP1 := sr2lakptPTWP_ge numR nP numJ lay
  have hXd := sr2lakptPTXc_def lay
  have hXB := sr2lakptPTXc_le_B numR nP numJ lay
  have hp1 := Nat.zero_le (2 ^ lay.US)
  have hp2 := Nat.zero_le (2 ^ lay.UT)
  have hWPC1 : sr2lakptPCK lay.US lay.OS lay.FS lay.labS ≤ sr2lakptPTWP numR nP numJ lay := by
    unfold sr2lakptPTWP; simp only []; omega
  have hcard : sr2lakptRkCnt (sr2lakptRkG φ) (2 ^ (17 * lay.mF)) = (sr2lagRepsX φ).card := by
    rw [pow_mul]; exact sr2lakpt_rk_card φ
  have hcardle : (sr2lagRepsX φ).card ≤ 2 ^ (17 * lay.mF) := by
    rw [← hcard]; exact sr2lakpt_rkCnt_le _ _
  have hWRK : sr2lakptPCRK lay.mF (sr2lakptRkCnt (sr2lakptRkG φ) (2 ^ (17 * lay.mF))) ≤
      sr2lakptPTWP numR nP numJ lay := by
    have := sr2lakpt_rkCnt_le (sr2lakptRkG φ) (2 ^ (17 * lay.mF))
    unfold sr2lakptPTWP sr2lakptPCRK; simp only []; omega
  have hiRKA := H14.tabs.iRKA
  unfold Sr2lakptIn sr2lakptCxN at hiRKA
  have hsW : 0 < lay.srcW := by unfold Sr2lakLay.srcW Sr2lakLay.labS; positivity
  obtain ⟨hm14, hlS14, hlT14, hUS14, hOS14, hFS14, hUT14, hOT14, hFT14⟩ := sr2lakptPT_hdr H14.tabs.hlay
  have rUS : μ14 ((x.LAY : ℤ) + 21).toNat = (lay.US : ℤ) := by
    rw [show ((x.LAY : ℤ) + 21).toNat = x.LAY + 21 by omega]; exact hUS14
  have hLA : x.LAY + 28 ≤ CTX := by
    have := H14.tabs.hlayB; rw [sr2lakqk_lay_len] at this; omega
  unfold sr2lakptPTRL
  unfold sr2lakptPTC3K
  ram_light_begin
  ram_light_store (CTX + 30) (lay.US : ℤ) using rUS
  obtain ⟨μ15, hμ15⟩ : ∃ μ15 : ℕ → ℤ, μ15 = Function.update μ14 (CTX + 30) (lay.US : ℤ) := ⟨_, rfl⟩
  rw [← hμ15]
  have hs15 : ∀ a, a ≠ CTX + 30 → μ15 a = μ14 a := fun a ha => by
    rw [hμ15]; simp [Function.update_apply, ha]
  have hc15 : μ15 (CTX + 30) = (lay.US : ℤ) := by rw [hμ15]; simp
  have H15 : Sr2lakptPTEnv lim μ15 CTX x lay φ π numR := H14.keepW fun a _ _ _ h3 => hs15 a (by omega)
  obtain ⟨_, hlS15, _, hUS15, hOS15, hFS15, _, _, _⟩ := sr2lakptPT_hdr H15.tabs.hlay
  have hPC1 := sr2lakptPC_meets (μ := μ15) (CTX := CTX) (PB := sr2lakptPTaPB x.SC numR nP lay)
    (LAY := x.LAY) (dp := d + 1) c47 c51 c52 c53 H15.tabs.c2 (by omega) (by omega) hPBs
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hUS15 hOS15 hFS15 hlS15 (by omega)
    (le_trans (Nat.cast_le.mpr (by omega)) hword) (by omega)
  ram_light_call hPC1 with r14 μ16 ⟨hr14, hk16⟩
  have hr14' : r14 = (lay.srcW : ℤ) := by rw [hr14]; rfl
  ram_light_store (CTX + 31) (lay.srcW : ℤ) using hr14'
  obtain ⟨μ17, hμ17⟩ : ∃ μ17 : ℕ → ℤ, μ17 = Function.update μ16 (CTX + 31) (lay.srcW : ℤ) := ⟨_, rfl⟩
  rw [← hμ17]
  have hS17 : ∀ a < sr2lakptPTaPB x.SC numR nP lay, (a < CTX + 30 ∨ CTX + 33 ≤ a) → μ17 a = μ14 a :=
    fun a ha h3 => by
    rw [hμ17, Function.update_of_ne (by ram_ne), hk16 a ha, hs15 a (by omega)]
  have hc17 : μ17 (CTX + 30) = (lay.US : ℤ) := by
    rw [hμ17, Function.update_of_ne (by ram_ne), hk16 _ (by omega)]; exact hc15
  have hc17' : μ17 (CTX + 31) = (lay.srcW : ℤ) := by rw [hμ17]; simp
  have H17 : Sr2lakptPTEnv lim μ17 CTX x lay φ π numR := H14.keepW fun a ha _ _ h3 => hS17 a (by omega) h3
  obtain ⟨hm17, _, _, _, _, _, _, _, _⟩ := sr2lakptPT_hdr H17.tabs.hlay
  have hRK17 := H17.tabs.rka (2 ^ (17 * lay.mF)) le_rfl
  have hPCR := sr2lakptPCR_meets (μ := μ17) (CTX := CTX) (PB := sr2lakptPTaPB x.SC numR nP lay)
    (LAY := x.LAY) (RKA := x.RKA) (m := lay.mF)
    (cnt := sr2lakptRkCnt (sr2lakptRkG φ) (2 ^ (17 * lay.mF))) (dp := d + 1) c49 c51 c52 c53
    H17.tabs.c2 H17.tabs.c10 (by omega) (by omega) hPBs hm17 hRK17 (by omega) (by omega)
    (le_trans (Nat.cast_le.mpr (by omega)) hword) (by omega)
  ram_light_call hPCR with r15 μ18 ⟨hr15, hk18⟩
  have hr15' : r15 = ((sr2lagRepsX φ).card : ℤ) := by rw [hr15, hcard]
  ram_light_store (CTX + 32) ((sr2lagRepsX φ).card : ℤ) using hr15'
  obtain ⟨μ19, hμ19⟩ : ∃ μ19 : ℕ → ℤ, μ19 = Function.update μ18 (CTX + 32) ((sr2lagRepsX φ).card : ℤ) := ⟨_, rfl⟩
  rw [← hμ19]
  have hS19 : ∀ a < sr2lakptPTaPB x.SC numR nP lay, (a < CTX + 30 ∨ CTX + 33 ≤ a) → μ19 a = μ14 a :=
    fun a ha h3 => by
    rw [hμ19, Function.update_of_ne (by ram_ne), hk18 a ha, hS17 a ha h3]
  have hc19 : μ19 (CTX + 30) = (lay.US : ℤ) := by
    rw [hμ19, Function.update_of_ne (by ram_ne), hk18 _ (by omega)]; exact hc17
  have hc19' : μ19 (CTX + 31) = (lay.srcW : ℤ) := by
    rw [hμ19, Function.update_of_ne (by ram_ne), hk18 _ (by omega)]; exact hc17'
  have hc19'' : μ19 (CTX + 32) = ((sr2lagRepsX φ).card : ℤ) := by rw [hμ19]; simp
  have H19 : Sr2lakptPTEnv lim μ19 CTX x lay φ π numR := H14.keepW fun a ha _ _ h3 => hS19 a (by omega) h3
  have hCAf19 : ∀ r < numR * nP, μ19 (sr2lakptPTaCAC x.SC numR nP lay + r) =
      (sr2lagCodeS lay.mF (sr2lagCA φ (sr2lagU φ (r / nP) (r % nP))) : ℤ) := fun r hr => by
    rw [hS19 _ (by omega) (by omega)]; exact hCA14 r hr
  have hBnO := sr2lakptPT_outer c12a c12b c12c c51 c52 c53 H19 (d := d + 1) (by omega) hc19 hc19' hc19''
    hCAf19
  ram_light_call hBnO with r16 μ20 ⟨hr16, hOUTr, hk20⟩
  have H20 := H19.keepPf hk20 (Or.inl ⟨by omega, by omega⟩) hSCPB
  have hkeep : ∀ a < sr2lakptPTaPB x.SC numR nP lay, (a < x.O + 3 ∨ x.O + 3 + numR * nP ≤ a) →
      (a < CTX ∨ CTX + 2 ≤ a) → (a < CTX + 30 ∨ CTX + 33 ≤ a) → μ20 a = μ14 a := fun a ha h1 h2 h3 => by
    rw [hk20 a ⟨ha, by omega, h2⟩, hS19 a ha h3]
  have hCX19 := sr2lakptPT_trXS (f := fun l₁ l₂ i hi => ((sr2lagCX φ (sr2lagU φ l₁ l₂) ⟨i, hi⟩).val : ℤ)) hS19 (by omega) (by omega) hCX14
  have hCX20 := sr2lakptPT_trX (f := fun l₁ l₂ i hi => ((sr2lagCX φ (sr2lagU φ l₁ l₂) ⟨i, hi⟩).val : ℤ)) hk20 (by omega) (by omega) (by omega) hCX19
  have hcb19 := sr2lakptPT_trS hS19 (by omega) (by omega) hcb14
  have hcb20 := sr2lakptPT_tr hk20 (by omega) (by omega) (by omega) hcb19
  ram_refine RamLib.Ends.listPieceLast (h r16 r15 μ20 H20 hkeep hOUTr hCX20 hcb20) (fun σ hσ => hσ)
  ram_time? []

set_option maxHeartbeats 8000000 in
/-- **The piece C4**: constants 2, RPRE, MPRE, `set 0`. -/
theorem sr2lakptPT_C4 {lim : Limits} {P : Program} {d b : ℕ} {R : ℤ → (ℕ → ℤ) → Prop} {TT : ℕ}
    {LT lay : Sr2lakLay} {φ : Sr2lakDig lay} {numJ nP : ℕ} {π : Fin numJ → Fin nP} {numR CTX : ℕ}
    {x : Sr2lakptCx} {μ20 : ℕ → ℤ} {r0 s0 : ℤ}
    (hcl : ∀ i (h : i < 54), P[b + i]? = some ((sr2lakptPTCode LT b)[i]'(by rw [sr2lakptPTCode_len]; exact h)))
    (hty : Sr2lakptSameTy LT lay)
    (H20 : Sr2lakptPTEnv lim μ20 CTX x lay φ π numR) (hd : d + 8 ≤ lim.depth)
    (hT : sr2lakptPTT4 numR nP numJ lay + 700 ≤ TT)
    (hCX20 : ∀ l₁ < numR, ∀ l₂ < nP, ∀ i (hi : i < lay.dX),
      μ20 (sr2lakptCXP x.O numR nP numJ lay.nB + (l₁ * nP + l₂) * lay.dX + i) =
        ((sr2lagCX φ (sr2lagU φ l₁ l₂) ⟨i, hi⟩).val : ℤ))
    (hcb20 : ∀ r < numR * nP, μ20 (sr2lakptPTaCBC x.SC numR nP lay + r) =
      (sr2lagCodeS lay.mO (sr2lagCB φ (sr2lagU φ (r / nP) (r % nP)) (sr2lagV φ (r / nP) (r % nP))) : ℤ))
    (h : ∀ μ27 : ℕ → ℤ,
      (∀ a < sr2lakptPTaPB x.SC numR nP lay,
        (a < x.O + 3 + numR * nP ∨ x.O + 3 + numR * nP + numR * nP + numR * numJ ≤ a) →
        (a < CTX ∨ CTX + 2 ≤ a) → (a < CTX + 30 ∨ CTX + 33 ≤ a) → μ27 a = μ20 a) →
      (∀ l₁ < numR, ∀ l₂ < nP, μ27 (x.O + 3 + numR * nP + (l₁ * nP + l₂)) =
        (sr2lakptBnV l₁ lay.UT numR lay.tgtW (sr2lagRKr lay)
          (sr2lagRankB φ (sr2lagCB φ (sr2lagU φ l₁ l₂) (sr2lagV φ l₁ l₂))) : ℤ)) →
      (∀ (v : Fin numR) (j : Fin numJ), μ27 (x.O + 3 + numR * nP + numR * nP + (v.val * numJ + j.val) * 1 + 0) =
        ((sr2lagPts lay φ π : Sr2lakPts numR numJ nP).mpre v j : ℤ)) →
      R 0 μ27) :
    Ends lim P d (sr2lakptPTC4 b) ⟨frame (sr2lakptPTRL numR nP numJ CTX x lay ++ [r0, s0]), μ20⟩ TT
      (fun σ => R (σ.loc 0) σ.mem) := by
  obtain ⟨aUC, aCAC, aV0, aVIS, aVSN, aWSN, aWC, aCBC, aPB, aCXP, aCKP, aYB, aKB, hctx, hOC, hCS,
    hSCPB, hPBs, hSW, z1, z2, z3, z4, z5, z6, z7⟩ := sr2lakptPT_addr H20
  obtain ⟨s1, s2, s3⟩ := H20.scr
  have hT1d := sr2lakptPTT4_def numR nP numJ lay
  obtain ⟨hT1, hT2⟩ := hty
  have hword := H20.hword
  have c13a := hcl 40 (by norm_num)
  have c13b := hcl 41 (by norm_num)
  have c13c := hcl 42 (by norm_num)
  have c14a := hcl 43 (by norm_num)
  have c14b := hcl 44 (by norm_num)
  have c14c := hcl 45 (by norm_num)
  have c48 := hcl 48 (by norm_num)
  have c50 := hcl 50 (by norm_num)
  have c51 := hcl 51 (by norm_num)
  have c52 := hcl 52 (by norm_num)
  have c53 := hcl 53 (by norm_num)
  simp [sr2lakptPTCode, sr2lakptPTExprs, sr2lakptPTFill, List.zipIdx] at c13a c13b c13c c14a c14b c14c c48 c50 c51 c52 c53
  rw [sr2lakptPT_congrPM ⟨hT1, hT2⟩] at c14c
  rw [hT1, hT2] at c50
  have hBge2 := sr2lakptPTB_ge2 numR nP numJ lay
  have hWP1 := sr2lakptPTWP_ge numR nP numJ lay
  have hXd := sr2lakptPTXc_def lay
  have hXB := sr2lakptPTXc_le_B numR nP numJ lay
  have hp1 := Nat.zero_le (2 ^ lay.US)
  have hp2 := Nat.zero_le (2 ^ lay.UT)
  have hWPC2 : sr2lakptPCK lay.UT lay.OT lay.FT lay.labT ≤ sr2lakptPTWP numR nP numJ lay := by
    unfold sr2lakptPTWP; simp only []; omega
  have hWPK : sr2lakptPKW lay ≤ sr2lakptPTWP numR nP numJ lay := by
    unfold sr2lakptPTWP; simp only []; omega
  have hsT : 0 < lay.tgtW := by unfold Sr2lakLay.tgtW Sr2lakLay.labT; positivity
  obtain ⟨_, _, _, _, _, _, hUT20, hOT20, hFT20⟩ := sr2lakptPT_hdr H20.tabs.hlay
  have rUT : μ20 ((x.LAY : ℤ) + 24).toNat = (lay.UT : ℤ) := by
    rw [show ((x.LAY : ℤ) + 24).toNat = x.LAY + 24 by omega]; exact hUT20
  have hLA : x.LAY + 28 ≤ CTX := by
    have := H20.tabs.hlayB; rw [sr2lakqk_lay_len] at this; omega
  have hLB : x.LAY + (28 + 18 * lay.nB) ≤ sr2lakptPTaPB x.SC numR nP lay := by
    have := H20.tabs.hlayB; rw [sr2lakqk_lay_len] at this; omega
  unfold sr2lakptPTRL
  unfold sr2lakptPTC4
  ram_light_begin
  ram_light_store (CTX + 30) (lay.UT : ℤ) using rUT
  obtain ⟨μ21, hμ21⟩ : ∃ μ21 : ℕ → ℤ, μ21 = Function.update μ20 (CTX + 30) (lay.UT : ℤ) := ⟨_, rfl⟩
  rw [← hμ21]
  have hs21 : ∀ a, a ≠ CTX + 30 → μ21 a = μ20 a := fun a ha => by
    rw [hμ21]; simp [Function.update_apply, ha]
  have hc21 : μ21 (CTX + 30) = (lay.UT : ℤ) := by rw [hμ21]; simp
  have H21 : Sr2lakptPTEnv lim μ21 CTX x lay φ π numR := H20.keepW fun a _ _ _ h3 => hs21 a (by omega)
  obtain ⟨_, _, hlT21, _, _, _, hUT21, hOT21, hFT21⟩ := sr2lakptPT_hdr H21.tabs.hlay
  have hPC2 := sr2lakptPC_meets (μ := μ21) (CTX := CTX) (PB := sr2lakptPTaPB x.SC numR nP lay)
    (LAY := x.LAY) (dp := d + 1) c48 c51 c52 c53 H21.tabs.c2 (by omega) (by omega) hPBs
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hUT21 hOT21 hFT21 hlT21 (by omega)
    (le_trans (Nat.cast_le.mpr (by omega)) hword) (by omega)
  ram_light_call hPC2 with r17 μ22 ⟨hr17, hk22⟩
  have hr17' : r17 = (lay.tgtW : ℤ) := by rw [hr17]; rfl
  ram_light_store (CTX + 31) (lay.tgtW : ℤ) using hr17'
  obtain ⟨μ23, hμ23⟩ : ∃ μ23 : ℕ → ℤ, μ23 = Function.update μ22 (CTX + 31) (lay.tgtW : ℤ) := ⟨_, rfl⟩
  rw [← hμ23]
  have hS23 : ∀ a < sr2lakptPTaPB x.SC numR nP lay, (a < CTX + 30 ∨ CTX + 33 ≤ a) → μ23 a = μ20 a :=
    fun a ha h3 => by
    rw [hμ23, Function.update_of_ne (by ram_ne), hk22 a ha, hs21 a (by omega)]
  have hc23 : μ23 (CTX + 30) = (lay.UT : ℤ) := by
    rw [hμ23, Function.update_of_ne (by ram_ne), hk22 _ (by omega)]; exact hc21
  have hc23' : μ23 (CTX + 31) = (lay.tgtW : ℤ) := by rw [hμ23]; simp
  have H23 : Sr2lakptPTEnv lim μ23 CTX x lay φ π numR := H20.keepW fun a ha _ _ h3 => hS23 a (by omega) h3
  have hPK := sr2lakptPK_rk_meets (μ := μ23) (CTX := CTX) (PB := sr2lakptPTaPB x.SC numR nP lay)
    (LAY := x.LAY) (dp := d + 1) c50 c51 c52 c53 H23.tabs.c2 (by omega) H23.tabs.hlay (by omega) hPBs
    H23.hty (by omega) (le_trans (Nat.cast_le.mpr (by omega)) hword) (by omega)
  ram_light_call hPK with r18 μ24 ⟨hr18, hk24⟩
  ram_light_store (CTX + 32) (sr2lagRKr lay : ℤ) using hr18
  obtain ⟨μ25, hμ25⟩ : ∃ μ25 : ℕ → ℤ, μ25 = Function.update μ24 (CTX + 32) (sr2lagRKr lay : ℤ) := ⟨_, rfl⟩
  rw [← hμ25]
  have hS25 : ∀ a < sr2lakptPTaPB x.SC numR nP lay, (a < CTX + 30 ∨ CTX + 33 ≤ a) → μ25 a = μ20 a :=
    fun a ha h3 => by
    rw [hμ25, Function.update_of_ne (by ram_ne), hk24 a ha, hS23 a ha h3]
  have hc25 : μ25 (CTX + 30) = (lay.UT : ℤ) := by
    rw [hμ25, Function.update_of_ne (by ram_ne), hk24 _ (by omega)]; exact hc23
  have hc25' : μ25 (CTX + 31) = (lay.tgtW : ℤ) := by
    rw [hμ25, Function.update_of_ne (by ram_ne), hk24 _ (by omega)]; exact hc23'
  have hc25'' : μ25 (CTX + 32) = (sr2lagRKr lay : ℤ) := by rw [hμ25]; simp
  have H25 : Sr2lakptPTEnv lim μ25 CTX x lay φ π numR := H20.keepW fun a ha _ _ h3 => hS25 a (by omega) h3
  have hcbf25 := sr2lakptPT_trS hS25 (by omega) (by omega) hcb20
  have hBnR := sr2lakptPT_rpre (N := numR * nP) c13a c13b rfl c13c c51 c52 c53 H25 (d := d + 1) (by omega) hc25 hc25' hc25''
    hcbf25
  ram_light_call hBnR with r19 μ26 ⟨hr19, hRPr, hk26⟩
  have H26 := H25.keepPf hk26 (Or.inl ⟨by omega, by omega⟩) hSCPB
  have hCX25 := sr2lakptPT_trXS (f := fun l₁ l₂ i hi => ((sr2lagCX φ (sr2lagU φ l₁ l₂) ⟨i, hi⟩).val : ℤ)) hS25 (by omega) (by omega) hCX20
  have hCX26 := sr2lakptPT_trX (f := fun l₁ l₂ i hi => ((sr2lagCX φ (sr2lagU φ l₁ l₂) ⟨i, hi⟩).val : ℤ)) hk26 (by omega) (by omega) (by omega) hCX25
  have hMPg := sr2lakptPT_mpre (N := numR * nP) c14a c14b rfl c14c c51 c52 c53 H26 (d := d + 1) (by omega) hCX26
  ram_light_call hMPg with r20 μ27 ⟨hr20, hMPr, hk27⟩
  ram_light_set 0
  refine h μ27 ?_ ?_ ?_
  · intro a ha h1 h2 h3
    rw [hk27 a ⟨ha, by omega, h2⟩, hk26 a ⟨ha, by omega, h2⟩, hS25 a ha h3]
  · intro l₁ h1 l₂ h2
    have hi := sr2lakptPT_idx2 h1 h2
    rw [hk27 _ ⟨by omega, by omega, by omega⟩]
    exact hRPr l₁ h1 l₂ h2
  · intro v j
    have := hMPr v j
    simpa using this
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
# W16(a) affine kind RAM, point data: the per-point procedure meets its contract (`ModSr2LayAffineKindRamFrPtsPtT10`)

Prefix `sr2lakptPT`. `sr2lakptPT_ptH : Sr2lakptPtH sr2lakptPTCode sr2lakptPTTP sr2lakptPTDP sr2lakptPTWP`,
assembled from the pieces `sr2lakptPT_pre`, `_C1`, `_C2`, `_C3`, `_C4`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

set_option maxHeartbeats 8000000 in
theorem sr2lakptPT_ptH : Sr2lakptPtH sr2lakptPTCode sr2lakptPTTP sr2lakptPTDP sr2lakptPTWP := by
  intro LT lay hT P b hP lim dp μ φ numJ nP π numR CTX x hstd hd hTabs hnR hty hJT hHdr hsp hword hsw
  have e0 := hP 0 (by simp [sr2lakptPTCode])
  simp only [sr2lakptPTCode, Nat.add_zero, List.getElem_cons_zero, List.cons_append] at e0
  have hcl : ∀ i (h : i < 54), P[b + i]? = some ((sr2lakptPTCode LT b)[i]'(by rw [sr2lakptPTCode_len]; exact h)) :=
    fun i h => hP i (by rw [sr2lakptPTCode_len]; exact h)
  refine Meets.of_body e0 ?_
  have hTPe := sr2lakptPTTP_eq numR nP numJ lay
  rw [hTPe]
  rw [sr2lakptPT_top_eq]
  have hOCx : x.O + 3 ≤ CTX := by have := hTabs.ctx; unfold sr2lakptEnd2 sr2lakptEnd at this; omega
  refine sr2lakptPT_pre hTabs hnR hty hJT hstd hsp hword (by omega) ?_
  intro μ1 H1 hk1
  refine sr2lakptPT_C1 (LT := LT) (b := b) hcl hT H1 (by omega) (by omega) ?_
  intro r1 μ8 H8 hkO8 hCX8 hCAf8 hVSr
  refine sr2lakptPT_C2 (LT := LT) (b := b) hcl hT H8 (by omega) (by omega) hCX8 hCAf8 hVSr ?_
  intro r2 μ14 H14 hkO14 hCX14 hCAf14 hcb14 hY14 hK14 hCK14
  refine sr2lakptPT_C3 (LT := LT) (b := b) hcl hT H14 (by omega) (by omega) hCX14 hCAf14 hcb14 ?_
  intro r3 s3 μ20 H20 hkeep20 hOUT20 hCX20 hcb20
  refine sr2lakptPT_C4 (LT := LT) (b := b) (R := fun _ μ' => Sr2lakptAt μ' x.O lay φ numR π ∧
    ∀ a < sr2lakptOUTER x.O, μ' a = μ a) hcl hT H20 (by omega) (by omega) hCX20 hcb20 ?_
  intro μ27 hkeep27 hRP27 hMP27
  obtain ⟨aUC, aCAC, aV0, aVIS, aVSN, aWSN, aWC, aCBC, aPB, aCXP, aCKP, aYB, aKB, hctx, hOC, hCS,
    hSCPB, hPBs, hSW, z1, z2, z3, z4, z5, z6, z7⟩ := sr2lakptPT_addr H20
  have hHdr1 := hHdr.1
  have hHdr2 := hHdr.2.1
  have hHdr3 := hHdr.2.2
  have hO : ∀ a < x.O + 3, μ27 a = μ a := fun a ha => by
    rw [hkeep27 a (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      hkeep20 a (by omega) (Or.inl ha) (Or.inl (by omega)) (Or.inl (by omega)),
      hkO14 a ha, hkO8 a ha, hk1 a (Or.inl (by omega))]
  have hU : ∀ a < sr2lakptPTaPB x.SC numR nP lay,
      x.O + 3 + numR * nP + numR * nP + numR * numJ ≤ a → (a < CTX ∨ CTX + 2 ≤ a) →
      (a < CTX + 30 ∨ CTX + 33 ≤ a) → μ27 a = μ14 a := fun a ha h1 h2 h3 => by
    rw [hkeep27 a ha (Or.inr h1) h2 h3, hkeep20 a ha (Or.inr (by omega)) h2 h3]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun a ha => ?_⟩
  · rw [hO x.O (by omega), hHdr1]
  · rw [hO (x.O + 1) (by omega), hHdr2]
  · rw [hO (x.O + 2) (by omega), hHdr3]
  · intro v a
    have hi := sr2lakptPT_idx2 v.isLt a.isLt
    rw [sr2lakptBn_outer]
    show μ27 (x.O + 3 + v.val * nP + a.val) = _
    rw [show x.O + 3 + v.val * nP + a.val = x.O + 3 + (v.val * nP + a.val) by omega,
      hkeep27 _ (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    exact hOUT20 v.val v.isLt a.val a.isLt
  · intro v a
    have hi := sr2lakptPT_idx2 v.isLt a.isLt
    rw [sr2lakptBn_rpre]
    show μ27 (x.O + 3 + numR * nP + v.val * nP + a.val) = _
    rw [show x.O + 3 + numR * nP + v.val * nP + a.val = x.O + 3 + numR * nP + (v.val * nP + a.val) by omega]
    exact hRP27 v.val v.isLt a.val a.isLt
  · intro v j
    have := hMP27 v j
    rw [show sr2lakptMPRE x.O numR nP + v.val * numJ + j.val =
      x.O + 3 + numR * nP + numR * nP + (v.val * numJ + j.val) * 1 + 0 by unfold sr2lakptMPRE; omega]
    exact this
  · intro v a β hβ
    have hi := sr2lakptPT_idx3 v.isLt a.isLt hβ
    rw [hU _ (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))]
    exact hY14 v.val v.isLt a.val a.isLt β hβ
  · intro v a β hβ
    have hi := sr2lakptPT_idx3 v.isLt a.isLt hβ
    rw [hU _ (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))]
    exact hK14 v.val v.isLt a.val a.isLt β hβ
  · intro v a i
    have hi := sr2lakptPT_idx3 v.isLt a.isLt i.isLt
    rw [hU _ (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))]
    exact hCX14 v.val v.isLt a.val a.isLt i.val i.isLt
  · intro v a i
    have hi := sr2lakptPT_idx3 v.isLt a.isLt i.isLt
    rw [hU _ (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))]
    exact hCK14 v.val v.isLt a.val a.isLt i.val i.isLt
  · unfold sr2lakptOUTER at ha
    exact hO a ha

end APSPResearch.Modular.SharedRows

end
end

section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light
/-- **`Tpar + c` is polylogarithmic** (from `sr2lvkdam_tpar`). -/
theorem sr2lvkdam_tpar_pow {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {m : ℕ} (har : Sr2Arity S m) (hbd : Sr2DomBd S) {η : ℚ}
    (hη : 0 < η) (hη1 : η ≤ 1) (CL KL c : ℕ) :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ (N : ℕ) (es : List ℕ), 1 ≤ N →
      S.dom (es.map (srExchRate N)) →
      ((sr2lvkdqTpar L W η m CL KL N es + c : ℕ) : ℝ) ≤ sr2lcPow C K N 0 := by
  obtain ⟨B, hB⟩ := sr2so_es_le hbd
  obtain ⟨C0, h0⟩ := sr2lvkdam_tpar_done S L hL W η hη hη1 m CL KL
  refine ⟨((C0 + c : ℕ) : ℝ) * (4 * (m * B + 2 : ℕ)) ^ (KL + 1), KL + 1, by positivity,
    fun N es hN hdom => ?_⟩
  have h1 := h0 N es hdom
  have hlen : es.length = m := by have := har _ hdom; simpa using this
  have hs : es.sum ≤ es.length * (B * max 1 (Nat.log2 N)) := sr2so_sum_le (hB N es hdom)
  rw [hlen] at hs
  have hmx : max 1 (Nat.log2 N) ≤ Nat.log2 N + 1 := by omega
  have hu : Nat.log2 N + es.sum + 2 ≤ (m * B + 2) * (Nat.log2 N + 1) := by
    have : m * (B * max 1 (Nat.log2 N)) ≤ m * B * (Nat.log2 N + 1) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hmx
    nlinarith
  have hp := sr2lvkdam_polylog hN hu (C0 + c) (KL + 1)
  have h1u : 1 ≤ (Nat.log2 N + es.sum + 2) ^ (KL + 1) := Nat.one_le_pow _ _ (by omega)
  have : sr2lvkdqTpar L W η m CL KL N es + c ≤
      (C0 + c) * (Nat.log2 N + es.sum + 2) ^ (KL + 1) := by
    have : c ≤ c * (Nat.log2 N + es.sum + 2) ^ (KL + 1) := Nat.le_mul_of_pos_right _ h1u
    rw [add_mul]; exact Nat.add_le_add h1 this
  calc ((sr2lvkdqTpar L W η m CL KL N es + c : ℕ) : ℝ)
      ≤ (((C0 + c) * (Nat.log2 N + es.sum + 2) ^ (KL + 1) : ℕ) : ℝ) := by exact_mod_cast this
    _ ≤ _ := hp
set_option maxHeartbeats 4000000 in
/-- **The cost field** for the kind procedures of `sr2lvkdamParts`, given the frame cost. -/
theorem sr2lvkdam_parts_cost {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {W : Fin L.nb → Sr2VisWord} {m : ℕ} (har : Sr2Arity S m)
    (hbd : Sr2DomBd S) (I : Sr2lvkdamIn S L W m) (η : ℚ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hfr : ∃ (N1 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧
      ∀ (N : ℕ) (es : List ℕ), N1 ≤ N → S.dom (es.map (srExchRate N)) →
        ((sr2lvkdwcT S L W η N es : ℕ) : ℝ) ≤ sr2lcPow C K N (sr2lvkdamE S L W η N es)) :
    ∃ (N0 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ}
      (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w),
      N0 ≤ N → S.dom (es.map (srExchRate N)) →
      (((sr2lvkdFam S L W η N es inst π rd).nd * (sr2lvkdFam S L W η N es inst π rd).rad *
          (((sr2lvkdamParts hL har I η hη hη1).kindRam m har).Tpe N es + 1) +
          ((sr2lvkdamParts hL har I η hη hη1).kindRam m har).Tdm N es +
          ((sr2lvkdamParts hL har I η hη hη1).kindRam m har).Tfr N es +
          ((sr2lvkdamParts hL har I η hη hη1).kindRam m har).Ted N es +
          ((sr2lvkdamParts hL har I η hη hη1).kindRam m har).Ttu N es : ℕ) : ℝ) ≤
        sr2lcPow C K N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
          (sr2lvkdKeta L W : ℚ) * η) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 12 * I.d η + 2 * m + 33 := ⟨_, rfl⟩
  obtain ⟨NP, C1, K1, hC1, h1⟩ := I.QP.cost η hη hη1
  obtain ⟨C2, K2, hC2, h2⟩ := sr2lvkdam_tpar_pow hL W har hbd hη hη1 I.CL I.KL (c + 40)
  obtain ⟨NF, CF, KF, hCF, hF⟩ := hfr
  obtain ⟨NE, CE, KE, hCE, hE⟩ := I.QE.cost η hη hη1
  obtain ⟨NT, CT, KT, hCT, hT⟩ := I.QT.cost η hη hη1
  set Kb := K1 + K2 + KF + KE + KT
  refine ⟨max (max 1 NP) (max NF (max NE NT)), C1 * C2 + 4 * C2 + CF + CE + CT, Kb,
    by positivity, fun N es numR numI numJ w nP inst π rd hN hdom => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNP : NP ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNF : NF ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNE : NE ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hN
  have hNT : NT ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hN
  have hFd := sr2sc_Fd_nonneg hset hdom
  set E := sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
    (sr2lvkdKeta L W : ℚ) * η
  have hE0 : 0 ≤ E := by
    have : (0 : ℚ) ≤ (sr2lvkdKeta L W : ℚ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
    simp only [E]; linarith
  have b1 := h1 N es inst π rd hNP hdom
  have b2 := h2 N es hN1 hdom
  have bF := hF N es hNF hdom
  have bE := hE N es hNE hdom
  have bT := hT N es hNT hdom
  have hEE : sr2lvkdamE S L W η N es = E := rfl
  rw [hEE] at b1 bF bE bT
  have r12 := sr2lvkdam_pmul hN1 C1 C2 K1 K2 E 0
  rw [add_zero] at r12
  have r12' := sr2lvkdam_ple hN1 (mul_nonneg hC1 hC2) le_rfl (show K1 + K2 ≤ Kb by omega)
    (le_refl E)
  have r2 := sr2lvkdam_ple hN1 hC2 le_rfl (show K2 ≤ Kb by omega) hE0
  have rF := sr2lvkdam_ple hN1 hCF le_rfl (show KF ≤ Kb by omega) (le_refl E)
  have rE := sr2lvkdam_ple hN1 hCE le_rfl (show KE ≤ Kb by omega) (le_refl E)
  have rT := sr2lvkdam_ple hN1 hCT le_rfl (show KT ≤ Kb by omega) (le_refl E)
  have p1 := sr2lvkdam_pnonneg hN1 hC1 K1 E
  have esum : sr2lcPow (C1 * C2 + 4 * C2 + CF + CE + CT) Kb N E = sr2lcPow (C1 * C2) Kb N E +
      4 * sr2lcPow C2 Kb N E + sr2lcPow CF Kb N E + sr2lcPow CE Kb N E + sr2lcPow CT Kb N E := by
    unfold sr2lcPow; ring
  rw [esum]
  set TP := sr2lvkdqTpar L W η m I.CL I.KL N es
  set ND := (sr2lvkdFam S L W η N es inst π rd).nd * (sr2lvkdFam S L W η N es inst π rd).rad
  set TQ := I.QP.T η N es
  set TF := sr2lvkdwcT S L W η N es
  set X := TP + (c + 40)
  have hTX : TP + TQ + 12 * I.d η + 2 * m + 3 + 30 + 1 ≤ (TQ + 1) * X := by
    have : (TQ + 1) * X = TQ * X + X := by ring
    have : TQ ≤ TQ * X := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hnat : ND * (TP + TQ + 12 * I.d η + 2 * m + 3 + 30 + 1) +
      (TP + 40 + 12 * I.d η + 2 * m + 1 + 30) +
      (TP + TF + 12 * I.d η + 2 * m + 2 + 30) +
      (TP + I.QE.T η N es + 12 * I.d η + 2 * m + 3 + 30) +
      (TP + I.QT.T η N es + 12 * I.d η + 2 * m + 3 + 30) ≤
      ND * (TQ + 1) * X + 4 * X + TF + I.QE.T η N es + I.QT.T η N es := by
    have := Nat.mul_le_mul_left ND hTX
    rw [← mul_assoc] at this
    omega
  have f1 : ((sr2lvkdamParts hL har I η hη hη1).kindRam m har).Tpe N es =
      TP + TQ + 12 * I.d η + 2 * m + 3 + 30 := rfl
  have f2 : ((sr2lvkdamParts hL har I η hη hη1).kindRam m har).Tdm N es =
      TP + 40 + 12 * I.d η + 2 * m + 1 + 30 := rfl
  have f3 : ((sr2lvkdamParts hL har I η hη hη1).kindRam m har).Tfr N es =
      TP + TF + 12 * I.d η + 2 * m + 2 + 30 := rfl
  have f4 : ((sr2lvkdamParts hL har I η hη hη1).kindRam m har).Ted N es =
      TP + I.QE.T η N es + 12 * I.d η + 2 * m + 3 + 30 := rfl
  have f5 : ((sr2lvkdamParts hL har I η hη hη1).kindRam m har).Ttu N es =
      TP + I.QT.T η N es + 12 * I.d η + 2 * m + 3 + 30 := rfl
  rw [f1, f2, f3, f4, f5]
  have hR := (Nat.cast_le (α := ℝ)).mpr hnat
  refine le_trans hR ?_
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg _
  have b2' : (X : ℝ) ≤ sr2lcPow C2 K2 N 0 := b2
  have hprod : ((ND * (TQ + 1) : ℕ) : ℝ) * (X : ℝ) ≤ sr2lcPow C1 K1 N E * sr2lcPow C2 K2 N 0 :=
    mul_le_mul b1 b2' hX0 p1
  rw [r12] at hprod
  have hcast : ((ND * (TQ + 1) * X + 4 * X + TF + I.QE.T η N es + I.QT.T η N es : ℕ) :
      ℝ) = ((ND * (TQ + 1) : ℕ) : ℝ) * (X : ℝ) + 4 * (X : ℝ) + (TF : ℝ) +
        (I.QE.T η N es : ℝ) + (I.QT.T η N es : ℝ) := by push_cast; ring
  rw [hcast]
  linarith
end APSPResearch.Modular.SharedRows

end
end

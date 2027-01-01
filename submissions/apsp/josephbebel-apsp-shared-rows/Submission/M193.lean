module

public import Submission.M110
public import Submission.M119
public import Submission.M13
public import Submission.M131
public import Submission.M138
public import Submission.M139
public import Submission.M152
public import Submission.M162
public import Submission.M163
public import Submission.M166
public import Submission.M196
public meta import Submission.M3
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
# W16(a) affine kind RAM, REL: field rules (`ModSr2LayAffineKindRamRelVa`)

Prefix `sr2lake5`. The size facts `Sr2lake5Sy lay K Y` (one size `Y`; values below `2^Y`), the
environment facts `Sr2lake5Bs` (`FR` at level 0, `LAY` at 1, `ND` at 6), and rules of the
calculus `Sr2lake5G` for header fields (`hdr`), record fields (`rec`), table lookups (`tb`) and
type constants (`tyC`), under `Sr2lake5Cx L (4 Y) W`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- **Size facts** with one size `Y`. -/
structure Sr2lake5Sy (lay : Sr2lakLay) (K : Sr2lake5K) (Y : ℕ) : Prop where
  Y2 : 2 ≤ Y
  TL : sr2lake5TL K ≤ Y
  Wb1 : 1 ≤ K.Wb
  sz : sr2lakqSz lay ≤ Y
  FT : lay.FT ≤ Y
  OT : lay.OT ≤ Y
  FS : lay.FS ≤ Y
  OS : lay.OS ≤ Y
  ND : sr2lagND lay < 2 ^ Y
  NT : sr2lagNTb lay * (sr2lake4WT lay + 1) < 2 ^ Y

/-- The environment facts: `FR` at level 0, `LAY` at 1, `ND` at 6. -/
structure Sr2lake5Bs (lay : Sr2lakLay) (FR LAY : ℕ) (env : List ℕ) : Prop where
  len : 7 ≤ env.length
  fr : env.getD 0 0 = FR
  la : env.getD 1 0 = LAY
  nd : env.getD 6 0 = sr2lagND lay

theorem sr2lake5_gA {env : List ℕ} (xs : List ℕ) {k : ℕ} (h : k < env.length) :
    (env ++ xs).getD k 0 = env.getD k 0 := List.getD_append _ _ _ _ h

theorem sr2lake5_gL (env xs : List ℕ) {k : ℕ} (h : k = env.length) :
    (env ++ xs).getD k 0 = xs.getD 0 0 := by
  subst h; simpa using sr2lake5_getD_app env xs 0

theorem Sr2lake5Bs.app {lay : Sr2lakLay} {FR LAY : ℕ} {env : List ℕ}
    (h : Sr2lake5Bs lay FR LAY env) (xs : List ℕ) : Sr2lake5Bs lay FR LAY (env ++ xs) :=
  ⟨by simp; have := h.len; omega, by rw [sr2lake5_gA _ (by have := h.len; omega), h.fr],
    by rw [sr2lake5_gA _ (by have := h.len; omega), h.la],
    by rw [sr2lake5_gA _ (by have := h.len; omega), h.nd]⟩

section Sy

variable {lay : Sr2lakLay} {K : Sr2lake5K} {Y : ℕ}

theorem Sr2lake5Sy.lt (sy : Sr2lake5Sy lay K Y) {x : ℕ} (h : x ≤ Y) : x < 2 ^ Y :=
  sr2lake5_lt_two_pow Y h

theorem Sr2lake5Sy.labS (sy : Sr2lake5Sy lay K Y) : lay.labS * lay.labT * 17 ^ lay.dX < 2 ^ Y := by
  have h := sy.NT
  have h1 : lay.labS * lay.labT * 17 ^ lay.dX ≤ sr2lagNTb lay := by
    unfold sr2lagNTb
    have := sr2lalb_labS_pos lay; have := sr2lalb_labT_pos lay
    have h2 : 1 ≤ lay.labS * lay.labT := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h3 : 1 ≤ 17 ^ lay.dZ := Nat.one_le_pow _ _ (by norm_num)
    calc lay.labS * lay.labT * 17 ^ lay.dX ≤
        lay.labS * lay.labT * 17 ^ lay.dX * (lay.labS * lay.labT) * 17 ^ lay.dZ := by
          apply Nat.le_mul_of_pos_right _ (by positivity) |>.trans'
          exact Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  have : sr2lagNTb lay ≤ sr2lagNTb lay * (sr2lake4WT lay + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem Sr2lake5Sy.nTSt (sy : Sr2lake5Sy lay K Y) : K.nT * K.St ≤ Y := by
  have := (sr2lake5_TL K (l := sr2lake5tC K) (by simp [sr2lake5Tabs])).2
  simp only [sr2lake5tC, sr2lake5TT, List.length_map, List.length_range] at this
  exact this.trans sy.TL

theorem Sr2lake5Sy.StY (sy : Sr2lake5Sy lay K Y) {ty : ℕ} (h : ty < K.nT) : K.St ≤ Y := by
  have := sy.nTSt; nlinarith

end Sy

namespace Sr2lake5G

variable {L Y : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {lay : Sr2lakLay} {φ : Sr2lakDig lay} {FR LAY : ℕ} {K : Sr2lake5K}

/-- **A header field** with a value below `2^Y`. -/
theorem hdr (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (bs : Sr2lake5Bs lay FR LAY env) {e x : ℕ} (he : e < 28) (hv : (sr2lakqHdr lay).getD e 0 = x)
    (hx : x < 2 ^ Y) : Sr2lake5G L W S PB D ν (sr2lake5eH e) env x := by
  rw [← hv]
  exact eH cx hm he (by have := bs.len; omega) bs.la (by rw [hv]; exact sr2lake5_pow4 hx)

/-- **A block-record field** with a value below `2^Y`. -/
theorem rec (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    {lr β e x : ℕ} (hβ : β < lay.nB) (he : e < 18) (hr : lr < env.length)
    (hrv : env.getD lr 0 = LAY + 28 + 18 * β) (hv : (sr2lakqBlk lay β).getD e 0 = x)
    (hx : x < 2 ^ Y) : Sr2lake5G L W S PB D ν (sr2lake5eR lr e) env x := by
  rw [← hv]
  exact eR cx hm hβ he hr hrv (by rw [hv]; exact sr2lake5_pow4 hx)

/-- **A table lookup** in one of the REL tables. -/
theorem tb (cx : Sr2lake5Cx L (4 * Y) W) (sy : Sr2lake5Sy lay K Y) {l : List ℕ}
    (hl : l ∈ sr2lake5Tabs K) {idx : Sr2lnkrexE} {x : ℕ}
    (hi : Sr2lake5G L W S PB D ν idx env x) : Sr2lake5G L W S PB D ν (.tab l idx) env (l.getD x 0) :=
  eT cx hi (fun y hy => ((sr2lake5_TL K hl).1 y hy).trans sy.TL)
    (((sr2lake5_TL K hl).2).trans sy.TL) (sr2lake5_pow4 (sy.lt le_rfl))

/-- A constant below `2^Y`. -/
theorem cY (cx : Sr2lake5Cx L (4 * Y) W) {n : ℕ} (h : n < 2 ^ Y) :
    Sr2lake5G L W S PB D ν (.c n) env n := c (cx.le (sr2lake5_pow4 h))

/-- A level holding a value below `2^Y`. -/
theorem vY (cx : Sr2lake5Cx L (4 * Y) W) {k y : ℕ} (hk : k < env.length) (hy : env.getD k 0 = y)
    (h : y < 2 ^ Y) : Sr2lake5G L W S PB D ν (.v k) env y := vat hk hy (cx.le (sr2lake5_pow4 h))

/-- Sum of two values below `2^Y`. -/
theorem addY (cx : Sr2lake5Cx L (4 * Y) W) {a b : Sr2lnkrexE} {x y : ℕ}
    (ha : Sr2lake5G L W S PB D ν a env x) (hb : Sr2lake5G L W S PB D ν b env y)
    (hx : x < 2 ^ Y) (hy : y < 2 ^ Y) : Sr2lake5G L W S PB D ν (.add a b) env (x + y) :=
  add ha hb (cx.le (sr2lake5_add4 hx hy))

/-- Product of two values below `2^Y`. -/
theorem mulY (cx : Sr2lake5Cx L (4 * Y) W) {a b : Sr2lnkrexE} {x y : ℕ}
    (ha : Sr2lake5G L W S PB D ν a env x) (hb : Sr2lake5G L W S PB D ν b env y)
    (hx : x < 2 ^ Y) (hy : y < 2 ^ Y) : Sr2lake5G L W S PB D ν (.mul a b) env (x * y) :=
  mul ha hb (cx.le (sr2lake5_mul4 hx hy))

/-- **A table index** `ty · St + r`. -/
theorem ti (cx : Sr2lake5Cx L (4 * Y) W) (sy : Sr2lake5Sy lay K Y) {lt ty : ℕ} {r : Sr2lnkrexE}
    {rv : ℕ} (hlt : lt < env.length) (hty : env.getD lt 0 = ty) (hT : ty < K.nT)
    (hr : Sr2lake5G L W S PB D ν r env rv) (hrv : rv < K.St) :
    Sr2lake5G L W S PB D ν (sr2lake5eTI K lt r) env (ty * K.St + rv) := by
  have hTL : K.nT * K.St ≤ Y := sy.nTSt
  have h1 : ty * K.St + rv < 2 ^ Y := sy.lt (by nlinarith)
  have h2 : ty * K.St < 2 ^ Y := by omega
  have h3 : K.St < 2 ^ Y := sy.lt (by nlinarith)
  have h4 : ty < 2 ^ Y := sy.lt (by nlinarith)
  exact addY cx (mulY cx (vY cx hlt hty h4) (cY cx h3) h4 h3) hr h2 (by omega)

/-- **A type constant** of the type at level `lt` (`[nF, nO, ap, tp, nJ, nIn]`). -/
theorem tyC (cx : Sr2lake5Cx L (4 * Y) W) (sy : Sr2lake5Sy lay K Y) {lt ty f : ℕ}
    (hlt : lt < env.length) (hty : env.getD lt 0 = ty) (hT : ty < K.nT) (hf : f < 6)
    (hSt : 6 ≤ K.St) :
    Sr2lake5G L W S PB D ν (sr2lake5eC K lt f) env (sr2lake5gC (K.tys ty) f) := by
  have := tb (S := S) (PB := PB) (D := D) (ν := ν) cx sy (l := sr2lake5tC K) (by simp [sr2lake5Tabs])
    (ti cx sy hlt hty hT (cY cx (sy.lt (by have := sy.StY hT; omega))) (by omega : f < K.St))
  rwa [show sr2lake5tC K = sr2lake5TT K sr2lake5gC from rfl, sr2lake5_TT K _ hT (by omega)] at this

end Sr2lake5G

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, REL: the entry judgement (`ModSr2LayAffineKindRamRelExJ`)

Prefix `sr2lake5`. Definitions only: the interface between the REL entry expression (expression
half) and the REL RAM loop (loop half).
* `sr2lake5Ent φ I`: entry `I` of the output array (`REL` rows `c·WT + k`, then `GT`).
* `Sr2lake5EntJ K e`: the expression `e`, evaluated at the arguments `[FR, LAY, O, I, PB]`, has
  value `sr2lake5Ent φ I`, is safe, and takes at most `sr2lake5TB L e` steps, for every
  `I < NTb·WT + WT`, under the size context, the memory facts, the size facts and the link.
The expression half proves `Sr2lake5EntJ K (sr2lake5eEnt K)` (`sr2lake5_ent`).
-/

namespace APSPResearch.Modular.SharedRows

/-- **Entry `I` of the REL/GT output array**: `REL[c·WT + k]` for `I < NTb·WT`, then `GT`. -/
def sr2lake5Ent {lay : Sr2lakLay} (φ : Sr2lakDig lay) (I : ℕ) : ℕ :=
  if I < sr2lagNTb lay * sr2lake4WT lay then
    sr2lake4Rel φ (I / sr2lake4WT lay) (I % sr2lake4WT lay)
  else sr2lake4GT lay (I - sr2lagNTb lay * sr2lake4WT lay)

/-- **The entry judgement** for an expression `e`. -/
def Sr2lake5EntJ (K : Sr2lake5K) (e : Sr2lnkrexE) : Prop :=
  ∀ (L Y : ℕ) (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ) (lay : Sr2lakLay) (φ : Sr2lakDig lay)
    (FR LAY O I : ℕ),
    Sr2lake5Cx L (4 * Y) W → Sr2lake5M lay φ S PB W ν FR LAY → Sr2lake5Sy lay K Y →
    Sr2lake5LK lay K → 10 ≤ Y → lay.JT ≤ lay.dX + lay.SP →
    I < sr2lagNTb lay * sr2lake4WT lay + sr2lake4WT lay →
    Sr2lake5G L W S PB D ν e [FR, LAY, O, I, PB] (sr2lake5Ent φ I)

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
# W16(a) affine kind RAM, REL: arithmetic rules at size `Y` (`ModSr2LayAffineKindRamRelVb`)

Prefix `sr2lake5`. Rules of `Sr2lake5G` with every operand below `2^Y` (under
`Sr2lake5Cx L (4 Y) W`, `Y ≥ 2`, `L ≥ Y`): `divY`, `modY`, `pw2Y`, `p17Y`, `bitY`, `xdY`, the
digit `fD` (`sr2lake5eF`), and `hi` (`sr2lake5eHi`). Also `radY` (`rad ≤ Y`) and the digit bound.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

theorem sr2lake5_D_lt {lay : Sr2lakLay} (φ : Sr2lakDig lay) (x : ℕ) :
    sr2lagD φ x < sr2lagRad lay := by
  unfold sr2lagD; split_ifs with h
  · exact (φ ⟨x, h⟩).isLt
  · unfold sr2lagRad; positivity

theorem Sr2lake5Sy.radY {lay : Sr2lakLay} {K : Sr2lake5K} {Y : ℕ} (sy : Sr2lake5Sy lay K Y)
    (lk : Sr2lake5LK lay K) : 17 * sr2lagRad lay ≤ Y := by
  have := (sr2lake5_TL K (l := sr2lake5tAF K) (by simp [sr2lake5Tabs])).2
  simp only [sr2lake5tAF, sr2lake5GTb, List.length_map, List.length_range] at this
  have := lk.rad; have := sy.TL; omega

theorem sr2lake5_Y2 {Y x : ℕ} (hY : 2 ≤ Y) (h : x ≤ Y) : x + 1 < 2 ^ Y := by
  have key : ∀ n, n + 4 ≤ 2 ^ (n + 2) := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ]; omega
  obtain ⟨n, rfl⟩ : ∃ n, Y = n + 2 := ⟨Y - 2, by omega⟩
  have := key n; omega

namespace Sr2lake5G

variable {L Y : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {lay : Sr2lakLay} {φ : Sr2lakDig lay} {FR LAY : ℕ} {K : Sr2lake5K}

theorem divY (cx : Sr2lake5Cx L (4 * Y) W) {ℓ : ℕ} {a b : Sr2lnkrexE} {x y : ℕ}
    (hℓ : env.length = ℓ) (ha : Sr2lake5G L W S PB D ν a env x)
    (hb : Sr2lake5G L W S PB D ν b (env ++ [x]) y) (hy : 1 ≤ y) (hx : x < 2 ^ Y)
    (hyY : y < 2 ^ Y) : Sr2lake5G L W S PB D ν (sr2lake5eDiv ℓ a b) env (x / y) :=
  eDiv cx hℓ ha hb hy (sr2lake5_pow4 hx) (sr2lake5_pow4 hyY)

theorem modY (cx : Sr2lake5Cx L (4 * Y) W) {ℓ : ℕ} {a b : Sr2lnkrexE} {x y : ℕ}
    (hℓ : env.length = ℓ) (ha : Sr2lake5G L W S PB D ν a env x)
    (hb : Sr2lake5G L W S PB D ν b (env ++ [x]) y) (hy : 1 ≤ y) (hx : x < 2 ^ Y)
    (hyY : y < 2 ^ Y) : Sr2lake5G L W S PB D ν (sr2lake5eMod ℓ a b) env (x % y) :=
  eMod cx hℓ ha hb hy (sr2lake5_pow4 hx) (sr2lake5_pow4 hyY)

theorem pw2Y (cx : Sr2lake5Cx L (4 * Y) W) (hY : 2 ≤ Y) {a : Sr2lnkrexE} {x : ℕ}
    (ha : Sr2lake5G L W S PB D ν a env x) (hxY : x ≤ Y) (h2 : 2 ^ x < 2 ^ Y) :
    Sr2lake5G L W S PB D ν (.pow2 a) env (2 ^ x) :=
  pow2 ha (by have := cx.hL; omega) (cx.le (by
    have := sr2lake5_add4 h2 (sr2lake5_Y2 hY hxY); omega))

theorem p17Y (cx : Sr2lake5Cx L (4 * Y) W) {a : Sr2lnkrexE} {x : ℕ}
    (ha : Sr2lake5G L W S PB D ν a env x) (hxY : x ≤ Y) (h17 : 17 ^ x < 2 ^ Y) :
    Sr2lake5G L W S PB D ν (sr2lake5eP17 a) env (17 ^ x) :=
  eP17 cx ha (by have := cx.hL; omega) (sr2lake5_pow4 h17)

theorem c17 (cx : Sr2lake5Cx L (4 * Y) W) (hY : 5 ≤ Y) : Sr2lake5G L W S PB D ν (.c 17) env 17 :=
  cY cx (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hY))

/-- Base-17 digit `t` of `x`. -/
theorem xdY (cx : Sr2lake5Cx L (4 * Y) W) {ℓ : ℕ} {x t : Sr2lnkrexE} {xv tv : ℕ}
    (hℓ : env.length = ℓ) (hx : Sr2lake5G L W S PB D ν x env xv)
    (ht : Sr2lake5G L W S PB D ν t (env ++ [xv]) tv) (hxY : xv < 2 ^ Y) (htY : tv ≤ Y)
    (h17 : 17 ^ tv < 2 ^ Y) (hY : 5 ≤ Y) :
    Sr2lake5G L W S PB D ν (sr2lake5eXD ℓ x t) env (sr2lake5XD xv tv) :=
  eXD cx hℓ hx ht (sr2lake5_pow4 hxY) (sr2lake5_pow4 h17) (by have := cx.hL; omega)
    (sr2lake5_pow4 (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hY)))

/-- Bit `e` of `x`. -/
theorem bitY (cx : Sr2lake5Cx L (4 * Y) W) {ℓ : ℕ} {x e : Sr2lnkrexE} {xv ev : ℕ}
    (hℓ : env.length = ℓ) (hx : Sr2lake5G L W S PB D ν x env xv)
    (he : Sr2lake5G L W S PB D ν e (env ++ [xv]) ev) (hxY : xv < 2 ^ Y) (heY : ev ≤ Y)
    (hY : 2 ≤ Y) : Sr2lake5G L W S PB D ν (sr2lake5eBt ℓ x e) env (sr2lake5Bt xv ev) :=
  eBt cx hℓ hx he (sr2lake5_pow4 hxY) (by omega) (by have := cx.hL; omega)

/-- **A digit mod 17**: `sr2lake5eF ℓ idx` is `D17(idx)`. -/
theorem fD (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K) (bs : Sr2lake5Bs lay FR LAY env) {ℓ : ℕ}
    (hℓ : env.length = ℓ) {idx : Sr2lnkrexE} {x : ℕ} (hi : Sr2lake5G L W S PB D ν idx env x)
    (hY : 5 ≤ Y) : Sr2lake5G L W S PB D ν (sr2lake5eF ℓ idx) env (sr2lake5D17 φ x) := by
  have hr := sy.radY lk
  have hd := sr2lake5_D_lt φ x
  have hdig := eDig hm (lF := 0) (lN := 6) (by have := bs.len; omega) bs.fr
    (by have := bs.len; omega) bs.nd hi (cx.le (sr2lake5_pow4 (sy.lt (by omega))))
  exact modY cx hℓ hdig (c17 cx hY) (by norm_num) (sy.lt (by omega)) (sy.lt (by omega))

/-- **`Hi(ls)`** of a value at level `lls`. -/
theorem hi (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (bs : Sr2lake5Bs lay FR LAY env) {ℓ lls ls : ℕ}
    (hℓ : env.length = ℓ) (hl : lls < ℓ) (hlv : env.getD lls 0 = ls) (hls : ls < 2 ^ Y) :
    Sr2lake5G L W S PB D ν (sr2lake5eHi ℓ (.v lls)) env (sr2lake5Hi lay ls) := by
  have hY := sy.Y2
  have hsz := sy.sz
  unfold sr2lakqSz at hsz
  have hlab := sy.labS
  have hS : 2 ^ lay.RL * 17 ^ lay.SP ≤ lay.labS := by
    unfold Sr2lakLay.labS
    have : 1 ≤ 2 ^ lay.AP := Nat.one_le_two_pow
    calc 2 ^ lay.RL * 17 ^ lay.SP = 1 * 17 ^ lay.SP * 2 ^ lay.RL := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
  have hT := sr2lalb_labT_pos lay
  have hL1 : lay.labS ≤ lay.labS * lay.labT * 17 ^ lay.dX := by
    have : 1 ≤ lay.labT * 17 ^ lay.dX := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc lay.labS = lay.labS * 1 := (mul_one _).symm
      _ ≤ lay.labS * (lay.labT * 17 ^ lay.dX) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have h2 : 2 ^ lay.RL ≤ 2 ^ lay.RL * 17 ^ lay.SP := Nat.le_mul_of_pos_right _ (by positivity)
  have h17 : 17 ^ lay.SP ≤ 2 ^ lay.RL * 17 ^ lay.SP := Nat.le_mul_of_pos_left _ (by positivity)
  have bs' := bs.app [ls]
  have hp := pw2Y cx hY (hdr (D := D) (ν := ν) cx hm bs' (e := 5) (x := lay.RL) (by norm_num) rfl
    (sy.lt (by omega))) (by omega) (by omega)
  have hq := p17Y cx (hdr (D := D) (ν := ν) cx hm bs' (e := 4) (x := lay.SP) (by norm_num) rfl
    (sy.lt (by omega))) (by omega) (by omega)
  have := divY cx hℓ (vY cx (by omega) hlv hls) (mulY cx hp hq (by omega) (by omega))
    (Nat.one_le_iff_ne_zero.2 (by positivity)) hls (by omega)
  unfold sr2lake5Hi; exact this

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


@[expose] public section


/-!
# W16(a) affine kind RAM, REL: block-level rules and the local key (`ModSr2LayAffineKindRamRelVc`)

Prefix `sr2lake5`. `Sr2lake5Lv lay LAY env lr lt β`: the record base of block `β` at level `lr`
and its type `blkTy β` at level `lt`. Rules: record fields `recB`, type constants `tyB`
(value `sr2lake5gC (lay.ty β) f`), and **the local key** `kap` (`sr2lake5eKap`, value
`sr2lake5Kap lay ls lt β`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The block-level facts. -/
structure Sr2lake5Lv (lay : Sr2lakLay) (LAY : ℕ) (env : List ℕ) (lr lt β : ℕ) : Prop where
  hβ : β < lay.nB
  lrL : lr < env.length
  lrv : env.getD lr 0 = LAY + 28 + 18 * β
  ltL : lt < env.length
  ltv : env.getD lt 0 = lay.blkTy β

theorem Sr2lake5Lv.app {lay : Sr2lakLay} {LAY : ℕ} {env : List ℕ} {lr lt β : ℕ}
    (h : Sr2lake5Lv lay LAY env lr lt β) (xs : List ℕ) : Sr2lake5Lv lay LAY (env ++ xs) lr lt β :=
  ⟨h.hβ, by simp; have := h.lrL; omega, by rw [sr2lake5_gA _ h.lrL, h.lrv],
    by simp; have := h.ltL; omega, by rw [sr2lake5_gA _ h.ltL, h.ltv]⟩

/-- A block's width and offset are within the total. -/
theorem sr2lake5_ty_le (lay : Sr2lakLay) (f : Sr2lakTy → ℕ) {β : ℕ} (hβ : β < lay.nB) :
    lay.off f β + f (lay.ty β) ≤ lay.tot f := by
  rw [← sr2lake5_off_succ]
  unfold Sr2lakLay.tot Sr2lakLay.off
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hβ)

namespace Sr2lake5G

variable {L Y : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {lay : Sr2lakLay} {φ : Sr2lakDig lay} {FR LAY : ℕ} {K : Sr2lake5K} {lr lt β : ℕ}

theorem recB (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (lv : Sr2lake5Lv lay LAY env lr lt β) {e x : ℕ} (he : e < 18)
    (hv : (sr2lakqBlk lay β).getD e 0 = x) (hx : x < 2 ^ Y) :
    Sr2lake5G L W S PB D ν (sr2lake5eR lr e) env x :=
  rec cx hm lv.hβ he lv.lrL lv.lrv hv hx

theorem tyB (cx : Sr2lake5Cx L (4 * Y) W) (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K)
    (lv : Sr2lake5Lv lay LAY env lr lt β) {f : ℕ} (hf : f < 6) :
    Sr2lake5G L W S PB D ν (sr2lake5eC K lt f) env (sr2lake5gC (lay.ty β) f) := by
  have hSt : 6 ≤ K.St := by
    have h1 : 1 ≤ K.Rc := le_trans (Nat.one_le_iff_ne_zero.2 (by unfold sr2lagRad; positivity)) lk.rad
    have h2 := sy.Wb1
    unfold Sr2lake5K.St
    have : 1 ≤ K.Rc * K.Wb * K.Wb := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  rw [lk.ty β lv.hβ]
  exact tyC cx sy lv.ltL lv.ltv (lk.bt β lv.hβ) hf hSt

/-- **The local key** `κ(ls, lt, β)`. -/
theorem kap (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K) (bs : Sr2lake5Bs lay FR LAY env)
    (lv : Sr2lake5Lv lay LAY env lr lt β) {ℓ lls llt ls lb : ℕ} (hℓ : env.length = ℓ)
    (h1 : lls < ℓ) (h1v : env.getD lls 0 = ls) (hls : ls < lay.labS)
    (h2 : llt < ℓ) (h2v : env.getD llt 0 = lb) (hlb : lb < lay.labT) :
    Sr2lake5G L W S PB D ν (sr2lake5eKap K ℓ lls llt lr lt) env (sr2lake5Kap lay ls lb β) := by
  have hY := sy.Y2
  have hsz := sy.sz
  unfold sr2lakqSz at hsz
  have hlab := sy.labS
  have hS1 := sr2lalb_labS_pos lay
  have hT1 := sr2lalb_labT_pos lay
  have hST : lay.labS * lay.labT ≤ lay.labS * lay.labT * 17 ^ lay.dX :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hSl : lay.labS ≤ lay.labS * lay.labT := Nat.le_mul_of_pos_right _ hT1
  have hTl : lay.labT ≤ lay.labS * lay.labT := Nat.le_mul_of_pos_left _ hS1
  have eS : lay.labS = 2 ^ lay.AP * 17 ^ lay.SP * 2 ^ lay.RL := rfl
  have eT : lay.labT = 2 ^ lay.TP * 2 ^ lay.RT := rfl
  have hAP : 2 ^ lay.AP ≤ lay.labS := by
    rw [eS, mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hTP : 2 ^ lay.TP ≤ lay.labT := by rw [eT]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hRT : 2 ^ lay.RT ≤ lay.labT := by rw [eT]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hAPT : 2 ^ lay.AP * 2 ^ lay.TP ≤ lay.labS * lay.labT := Nat.mul_le_mul hAP hTP
  have ha := sr2lake5_ty_le lay (·.ap) lv.hβ
  have ht := sr2lake5_ty_le lay (·.tp) lv.hβ
  try simp only at ha ht
  have eAP : lay.tot (·.ap) = lay.AP := rfl
  have eTP : lay.tot (·.tp) = lay.TP := rfl
  rw [eAP] at ha; rw [eTP] at ht
  set oa := lay.off (·.ap) β
  set ot := lay.off (·.tp) β
  set a := (lay.ty β).ap
  set t := (lay.ty β).tp
  have p2 : ∀ {m n : ℕ}, m ≤ n → 2 ^ m ≤ 2 ^ n := fun h => Nat.pow_le_pow_right (by norm_num) h
  have hoa : 2 ^ oa ≤ 2 ^ lay.AP := p2 (by omega)
  have hot : 2 ^ ot ≤ 2 ^ lay.TP := p2 (by omega)
  have ha2 : 2 ^ a ≤ 2 ^ lay.AP := p2 (by omega)
  have ht2 : 2 ^ t ≤ 2 ^ lay.TP := p2 (by omega)
  have hhi : sr2lake5Hi lay ls ≤ ls := Nat.div_le_self _ _
  have hls' : ls < 2 ^ Y := by omega
  have hlb' : lb < 2 ^ Y := by omega
  -- the two parts
  have bs1 := bs.app
  have lv1 := lv.app
  have gH := hi (D := D) (ν := ν) cx hm sy bs hℓ h1 h1v hls'
  have X1 := divY cx hℓ gH (pw2Y cx hY (recB (e := 5) (x := oa) cx hm (lv1 [_]) (by norm_num) rfl
      (sy.lt (by omega))) (by omega) (by omega)) Nat.one_le_two_pow (by omega) (by omega)
  have X2 := modY cx hℓ X1 (pw2Y cx hY (tyB (f := 2) cx sy lk (lv1 [_]) (by norm_num))
      (by show a ≤ Y; omega) (by show 2 ^ a < 2 ^ Y; omega)) Nat.one_le_two_pow
      (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) (by show 2 ^ a < 2 ^ Y; omega)
  have hm1 : sr2lake5Hi lay ls / 2 ^ oa % 2 ^ a < 2 ^ a := Nat.mod_lt _ (by positivity)
  have P1 := pw2Y cx hY (tyB (S := S) (PB := PB) (D := D) (ν := ν) (f := 3) cx sy lk lv (by norm_num))
    (by show t ≤ Y; omega) (by show 2 ^ t < 2 ^ Y; omega)
  have hprod : sr2lake5Hi lay ls / 2 ^ oa % 2 ^ a * 2 ^ t < 2 ^ Y := by
    have : sr2lake5Hi lay ls / 2 ^ oa % 2 ^ a * 2 ^ t ≤ 2 ^ a * 2 ^ t :=
      Nat.mul_le_mul_right _ hm1.le
    have : 2 ^ a * 2 ^ t ≤ 2 ^ lay.AP * 2 ^ lay.TP := Nat.mul_le_mul ha2 ht2
    omega
  have M1 := mulY cx X2 P1 (lt_of_lt_of_le hm1 (by omega)) (by show 2 ^ t < 2 ^ Y; omega)
  have Y1 := divY (D := D) cx hℓ (vY cx (by omega) h2v hlb') (pw2Y cx hY (hdr (e := 7) (x := lay.RT) cx hm (bs1 [_])
      (by norm_num) rfl (by have : lay.RT < 2 ^ Y := sy.lt (by omega); exact this))
      (by omega) (by omega)) Nat.one_le_two_pow hlb' (by omega)
  have Y2 := divY cx hℓ Y1 (pw2Y cx hY (recB (e := 8) (x := ot) cx hm (lv1 [_]) (by norm_num) rfl
      (sy.lt (by omega))) (by omega) (by omega)) Nat.one_le_two_pow
      (lt_of_le_of_lt (Nat.div_le_self _ _) hlb') (by omega)
  have Y3 := modY cx hℓ Y2 (pw2Y cx hY (tyB (f := 3) cx sy lk (lv1 [_]) (by norm_num))
      (by show t ≤ Y; omega) (by show 2 ^ t < 2 ^ Y; omega)) Nat.one_le_two_pow
      (lt_of_le_of_lt ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)) hlb')
      (by show 2 ^ t < 2 ^ Y; omega)
  have hm2 : lb / 2 ^ lay.RT / 2 ^ ot % 2 ^ t < 2 ^ Y :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by omega)
  unfold sr2lake5Kap
  exact addY cx M1 Y3 hprod hm2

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


@[expose] public section


/-!
# W16(a) affine kind RAM, REL: the fixed shift and the `P` digits (`ModSr2LayAffineKindRamRelVd`)

Prefix `sr2lake5`. Rules for `sr2lake5eES` (value `sr2lake5ES φ s dx`, `s < mF`) and
`sr2lake5ePN` (value `sr2lake5PN φ β r col`, `r < ρ_β`, `col < dIn`). Sizes `Y ≥ 10`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

theorem sr2lake5_offT_le (lay : Sr2lakLay) : sr2lagOffT lay ≤ sr2lagND lay := by
  unfold sr2lagND sr2lagOffOF sr2lagOffFF; omega

theorem sr2lake5_17dX (lay : Sr2lakLay) : 17 ^ lay.dX ≤ lay.labS * lay.labT * 17 ^ lay.dX :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (sr2lalb_labS_pos lay) (sr2lalb_labT_pos lay))

theorem sr2lake5_289 {Y : ℕ} (hY : 10 ≤ Y) : 289 * (Y + 1) < 2 ^ (4 * Y) := by
  have h1 : 289 < 2 ^ Y := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hY)
  have h2 : Y + 1 < 2 ^ Y := sr2lake5_Y2 (by omega) le_rfl
  exact sr2lake5_mul4 h1 h2

namespace Sr2lake5G

variable {L Y : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {lay : Sr2lakLay} {φ : Sr2lakDig lay} {FR LAY : ℕ} {K : Sr2lake5K} {lr lt β : ℕ}

/-- **The fixed shift** `Σ_t D17(s·dX + t) · XD(dx, t)`. -/
theorem es (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K) (bs : Sr2lake5Bs lay FR LAY env)
    (hY : 10 ≤ Y) {ℓ ls ldx s dx : ℕ} (hℓ : env.length = ℓ) (h1 : ls < ℓ)
    (h1v : env.getD ls 0 = s) (hs : s < lay.mF) (h2 : ldx < ℓ) (h2v : env.getD ldx 0 = dx)
    (hdx : dx < 2 ^ Y) :
    Sr2lake5G L W S PB D ν (sr2lake5eES ℓ ls ldx) env (sr2lake5ES φ s dx) := by
  have hsz := sy.sz
  unfold sr2lakqSz at hsz
  have hND := sy.ND
  have hP : lay.mF * lay.dX ≤ sr2lagND lay := by
    have := sr2lake5_offT_le lay; unfold sr2lagOffT sr2lagOffP at this; omega
  have h17 := sr2lake5_17dX lay
  have hlab := sy.labS
  have hsdx : (s + 1) * lay.dX ≤ lay.mF * lay.dX := Nat.mul_le_mul_right _ hs
  refine sum _ (hdr cx hm bs (e := 1) (x := lay.dX) (by norm_num) rfl (sy.lt (by omega)))
    (by have := cx.hL; omega) (cx.le1 (sr2lake5_pow4 (sy.lt (by omega)))) (fun j hj => ?_) ?_
  · have bs1 := bs.app [j]
    have hl1 : (env ++ [j]).length = ℓ + 1 := by simp [hℓ]
    have gj : (env ++ [j]).getD ℓ 0 = j := sr2lake5_gL _ _ hℓ.symm
    have hidx : s * lay.dX + j < 2 ^ Y := by
      have : s * lay.dX + j < (s + 1) * lay.dX := by rw [Nat.add_mul]; omega
      omega
    have I1 := addY (D := D) cx (mulY cx (vY (k := ls) cx (by rw [hl1]; omega) (by rw [sr2lake5_gA (env := env) _ (by omega), h1v])
        (show s < 2 ^ Y from sy.lt (by omega))) (hdr cx hm bs1 (e := 1) (x := lay.dX) (by norm_num) rfl (sy.lt (by omega)))
        (sy.lt (by omega)) (sy.lt (by omega))) (vY cx (by rw [hl1]; omega) gj (sy.lt (by omega)))
        (by have : s * lay.dX ≤ s * lay.dX + j := by omega
            omega) (sy.lt (by omega))
    have F1 := fD cx hm sy lk bs1 hl1 I1 (by omega)
    have X1 := xdY (S := S) (PB := PB) (D := D) (ν := ν) cx hl1 (vY (k := ldx) cx (by rw [hl1]; omega)
        (by rw [sr2lake5_gA (env := env) _ (by omega), h2v]) hdx)
      (vY (k := ℓ) cx (by simp; omega) (by rw [sr2lake5_gA (env := env ++ [j]) _ (by rw [hl1]; omega), gj]) (sy.lt (by omega))) hdx
      (by omega) (lt_of_le_of_lt ((Nat.pow_le_pow_right (by norm_num) hj.le).trans h17) hlab)
      (by omega)
    have hF : sr2lake5D17 φ (s * lay.dX + j) < 17 := Nat.mod_lt _ (by norm_num)
    have hX : sr2lake5XD dx j < 17 := Nat.mod_lt _ (by norm_num)
    have h17Y : 17 < 2 ^ Y := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hY)
    exact mulY cx F1 X1 (by omega) (by omega)
  · refine cx.le (lt_of_le_of_lt ?_ (sr2lake5_289 hY))
    calc ∑ j ∈ range lay.dX, sr2lake5D17 φ (s * lay.dX + j) * sr2lake5XD dx j
        ≤ ∑ _j ∈ range lay.dX, 289 := Finset.sum_le_sum fun j _ => by
          have hF : sr2lake5D17 φ (s * lay.dX + j) < 17 := Nat.mod_lt _ (by norm_num)
          have hX : sr2lake5XD dx j < 17 := Nat.mod_lt _ (by norm_num)
          nlinarith
      _ ≤ 289 * (Y + 1) := by simp; omega

/-- **A `P` digit** `D17(OffP + (off_ρ β + r)·dIn + col)`. -/
theorem pn (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K) (bs : Sr2lake5Bs lay FR LAY env)
    (lv : Sr2lake5Lv lay LAY env lr lt β) (hY : 10 ≤ Y) {ℓ : ℕ} (hℓ : env.length = ℓ)
    {r col : Sr2lnkrexE} {rv cv : ℕ} (hr : Sr2lake5G L W S PB D ν r env rv)
    (hc : Sr2lake5G L W S PB D ν col env cv) (hrv : rv < (lay.ty β).rho) (hcv : cv < lay.dIn) :
    Sr2lake5G L W S PB D ν (sr2lake5ePN ℓ lr r col) env (sr2lake5PN φ β rv cv) := by
  have hsz := sy.sz
  unfold sr2lakqSz at hsz
  have hND := sy.ND
  have hT := sr2lake5_offT_le lay
  have hrho := sr2lake5_ty_le lay (·.rho) lv.hβ
  try simp only at hrho
  have eR : lay.tot (·.rho) = lay.RHO := rfl
  rw [eR] at hrho
  set o := lay.off (·.rho) β
  have hdIn : lay.dIn ≤ Y := by unfold Sr2lakLay.dIn; omega
  have hrow : (o + rv + 1) * lay.dIn ≤ lay.RHO * lay.dIn := Nat.mul_le_mul_right _ (by omega)
  have hOT : sr2lagOffP lay + lay.RHO * lay.dIn ≤ sr2lagND lay := by
    unfold sr2lagOffT at hT; exact hT
  have hidx : sr2lagOffP lay + (o + rv) * lay.dIn + cv < 2 ^ Y := by
    have : (o + rv) * lay.dIn + cv < (o + rv + 1) * lay.dIn := by
      rw [show (o + rv + 1) * lay.dIn = (o + rv) * lay.dIn + lay.dIn by ring]; omega
    omega
  have hrow2 : (o + rv) * lay.dIn < 2 ^ Y := by omega
  have hoff : sr2lagOffP lay < 2 ^ Y := by omega
  have I1 := addY cx (addY cx (hdr cx hm bs (e := 12) (x := sr2lagOffP lay) (by norm_num) rfl hoff)
    (mulY cx (addY cx (recB (e := 3) (x := o) cx hm lv (by norm_num) rfl (sy.lt (by omega))) hr
        (sy.lt (by omega)) (sy.lt (by omega)))
      (hdr cx hm bs (e := 11) (x := lay.dIn) (by norm_num) rfl (sy.lt (by omega))) (sy.lt (by omega))
      (sy.lt (by omega))) hoff hrow2) hc (by omega) (sy.lt (by omega))
  exact fD cx hm sy lk bs hℓ I1 (by omega)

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


@[expose] public section


/-!
# W16(a) affine kind RAM, REL: spare digits and label coordinates (`ModSr2LayAffineKindRamRelVe`)

Prefix `sr2lake5`. Rules for `sr2lake5eSPd` (value `sr2lake5SPd lay ls d`) and `sr2lake5eLc`
(value `sr2lake5Lc lay ls lt c`, for `c < AP + SP + RL + TP + RT`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

theorem sr2lake5_Lc_lt (lay : Sr2lakLay) (ls lt c : ℕ) : sr2lake5Lc lay ls lt c < 17 := by
  unfold sr2lake5Lc sr2lake5Bt sr2lake5SPd
  split_ifs <;> omega

theorem sr2lake5_lab_parts (lay : Sr2lakLay) :
    2 ^ lay.RL * 17 ^ lay.SP ≤ lay.labS ∧ 2 ^ lay.AP ≤ lay.labS ∧ 2 ^ lay.RT ≤ lay.labT ∧
      lay.labS ≤ lay.labS * lay.labT * 17 ^ lay.dX ∧ lay.labT ≤ lay.labS * lay.labT * 17 ^ lay.dX := by
  have hS1 := sr2lalb_labS_pos lay
  have hT1 := sr2lalb_labT_pos lay
  have h17 : 1 ≤ 17 ^ lay.dX := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Sr2lakLay.labS
    calc 2 ^ lay.RL * 17 ^ lay.SP = 1 * 17 ^ lay.SP * 2 ^ lay.RL := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Nat.one_le_two_pow)
  · unfold Sr2lakLay.labS; rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  · unfold Sr2lakLay.labT; exact Nat.le_mul_of_pos_left _ (by positivity)
  · rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  · calc lay.labT = 1 * lay.labT * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ hS1) h17

namespace Sr2lake5G

variable {L Y : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {lay : Sr2lakLay} {φ : Sr2lakDig lay} {FR LAY : ℕ} {K : Sr2lake5K}

/-- **A spare digit** of the label at level `lls`. -/
theorem spd (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (bs : Sr2lake5Bs lay FR LAY env) (hY : 10 ≤ Y) {ℓ lls ls : ℕ}
    (hℓ : env.length = ℓ) (hl : lls < ℓ) (hlv : env.getD lls 0 = ls) (hls : ls < lay.labS)
    {d : Sr2lnkrexE} {dv : ℕ} (hd : ∀ X, Sr2lake5G L W S PB D ν d (env ++ [X]) dv)
    (hdv : dv ≤ Y) (h17 : 17 ^ dv < 2 ^ Y) :
    Sr2lake5G L W S PB D ν (sr2lake5eSPd ℓ (.v lls) d) env (sr2lake5SPd lay ls dv) := by
  have hsz := sy.sz
  unfold sr2lakqSz at hsz
  have hlab := sy.labS
  obtain ⟨hRS, -, -, hSl, -⟩ := sr2lake5_lab_parts lay
  have h2 : 2 ^ lay.RL ≤ 2 ^ lay.RL * 17 ^ lay.SP := Nat.le_mul_of_pos_right _ (by positivity)
  have h17' : 17 ^ lay.SP ≤ 2 ^ lay.RL * 17 ^ lay.SP := Nat.le_mul_of_pos_left _ (by positivity)
  have hls' : ls < 2 ^ Y := by omega
  have A := divY (D := D) cx hℓ (vY cx (by rw [hℓ]; exact hl) hlv hls') (pw2Y cx sy.Y2 (hdr (e := 5) (x := lay.RL) cx hm
    (bs.app [_]) (by norm_num) rfl (sy.lt (by omega))) (by omega) (by omega))
    Nat.one_le_two_pow hls' (by omega)
  have B := modY cx hℓ A (p17Y cx (hdr (e := 4) (x := lay.SP) cx hm (bs.app [_]) (by norm_num)
    rfl (sy.lt (by omega))) (by omega) (by omega)) (Nat.one_le_pow _ _ (by norm_num))
    (lt_of_le_of_lt (Nat.div_le_self _ _) hls') (by omega)
  have hX : ls / 2 ^ lay.RL % 17 ^ lay.SP < 2 ^ Y :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by omega)
  exact xdY cx hℓ B (hd _) hX hdv h17 (by omega)

/-- **A label coordinate** at level `lc` (`c < AP + SP + RL + TP + RT`). -/
theorem lc (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (bs : Sr2lake5Bs lay FR LAY env) (hY : 10 ≤ Y)
    {ℓ lls llt lcv ls lb c : ℕ} (hℓ : env.length = ℓ) (h1 : lls < ℓ) (h1v : env.getD lls 0 = ls)
    (hls : ls < lay.labS) (h2 : llt < ℓ) (h2v : env.getD llt 0 = lb) (hlb : lb < lay.labT)
    (h3 : lcv < ℓ) (h3v : env.getD lcv 0 = c)
    (hc : c < lay.AP + lay.SP + lay.RL + lay.TP + lay.RT) :
    Sr2lake5G L W S PB D ν (sr2lake5eLc ℓ lls llt lcv) env (sr2lake5Lc lay ls lb c) := by
  have hsz := sy.sz
  unfold sr2lakqSz at hsz
  have hlab := sy.labS
  obtain ⟨hRS, hAPl, hRTl, hSl, hTl⟩ := sr2lake5_lab_parts lay
  have h17' : 17 ^ lay.SP ≤ 2 ^ lay.RL * 17 ^ lay.SP := Nat.le_mul_of_pos_left _ (by positivity)
  have h2RL : 2 ^ lay.RL ≤ 2 ^ lay.RL * 17 ^ lay.SP := Nat.le_mul_of_pos_right _ (by positivity)
  have hls' : ls < 2 ^ Y := by omega
  have hlb' : lb < 2 ^ Y := by omega
  have H : ∀ (xs : List ℕ) (e x : ℕ), e < 28 → (sr2lakqHdr lay).getD e 0 = x → x ≤ Y →
      Sr2lake5G L W S PB D ν (sr2lake5eH e) (env ++ xs) x := fun xs e x he hv hx =>
    hdr cx hm (bs.app xs) he hv (sy.lt hx)
  have H0 : ∀ (e x : ℕ), e < 28 → (sr2lakqHdr lay).getD e 0 = x → x ≤ Y →
      Sr2lake5G L W S PB D ν (sr2lake5eH e) env x := fun e x he hv hx =>
    hdr cx hm bs he hv (sy.lt hx)
  have Vc : ∀ X, Sr2lake5G L W S PB D ν (.v lcv) (env ++ [X]) c := fun X =>
    vY cx (by simp; omega) (by rw [sr2lake5_gA _ (by omega), h3v]) (sy.lt (by omega))
  have V0 := vY (D := D) (ν := ν) (S := S) (PB := PB) cx (by omega) h3v (sy.lt (by omega))
  have hAP := H0 3 lay.AP (by norm_num) rfl (by omega)
  have hSP := H0 4 lay.SP (by norm_num) rfl (by omega)
  have hRL := H0 5 lay.RL (by norm_num) rfl (by omega)
  have hTP := H0 6 lay.TP (by norm_num) rfl (by omega)
  unfold sr2lake5eLc sr2lake5Lc
  refine lt V0 hAP (fun h => ?_) (fun h => ?_)
  · exact bitY cx hℓ (hi cx hm sy bs hℓ h1 h1v hls') (Vc _)
      (lt_of_le_of_lt (Nat.div_le_self _ _) hls') (by omega) sy.Y2
  refine lt V0 (addY cx hAP hSP (sy.lt (by omega)) (sy.lt (by omega))) (fun h' => ?_) (fun h' => ?_)
  · exact spd cx hm sy bs hY hℓ h1 h1v hls (fun X => sub (Vc X) (H [X] 3 lay.AP (by norm_num) rfl
      (by omega))) (by omega)
      (lt_of_le_of_lt ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans h17') (by omega))
  refine lt V0 (addY cx (addY cx hAP hSP (sy.lt (by omega)) (sy.lt (by omega))) hRL
    (sy.lt (by omega)) (sy.lt (by omega))) (fun h'' => ?_) (fun h'' => ?_)
  · have X := modY (D := D) cx hℓ (vY cx (by rw [hℓ]; exact h1) h1v hls') (pw2Y cx sy.Y2 (H [ls] 5 lay.RL (by norm_num) rfl
      (by omega)) (by omega) (by omega)) Nat.one_le_two_pow hls' (by omega)
    exact bitY cx hℓ X (sub (sub (Vc _) (H _ 3 lay.AP (by norm_num) rfl (by omega)))
      (H _ 4 lay.SP (by norm_num) rfl (by omega)))
      (lt_of_le_of_lt (Nat.mod_le _ _) hls') (by omega) sy.Y2
  refine lt V0 (addY cx (addY cx (addY cx hAP hSP (sy.lt (by omega)) (sy.lt (by omega))) hRL
    (sy.lt (by omega)) (sy.lt (by omega))) hTP (sy.lt (by omega)) (sy.lt (by omega)))
    (fun h''' => ?_) (fun h''' => ?_)
  · have X := divY (D := D) cx hℓ (vY cx (by rw [hℓ]; exact h2) h2v hlb') (pw2Y cx sy.Y2 (H [lb] 7 lay.RT (by norm_num) rfl
      (by omega)) (by omega) (by omega)) Nat.one_le_two_pow hlb' (by omega)
    exact bitY cx hℓ X (sub (sub (sub (Vc _) (H _ 3 lay.AP (by norm_num) rfl (by omega)))
      (H _ 4 lay.SP (by norm_num) rfl (by omega))) (H _ 5 lay.RL (by norm_num) rfl (by omega)))
      (lt_of_le_of_lt (Nat.div_le_self _ _) hlb') (by omega) sy.Y2
  · have X := modY (D := D) cx hℓ (vY cx (by rw [hℓ]; exact h2) h2v hlb') (pw2Y cx sy.Y2 (H [lb] 7 lay.RT (by norm_num) rfl
      (by omega)) (by omega) (by omega)) Nat.one_le_two_pow hlb' (by omega)
    exact bitY cx hℓ X (sub (sub (sub (sub (Vc _) (H _ 3 lay.AP (by norm_num) rfl (by omega)))
      (H _ 4 lay.SP (by norm_num) rfl (by omega))) (H _ 5 lay.RL (by norm_num) rfl (by omega)))
      (H _ 6 lay.TP (by norm_num) rfl (by omega)))
      (lt_of_le_of_lt (Nat.mod_le _ _) hlb') (by omega) sy.Y2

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


@[expose] public section


/-!
# W16(a) affine kind RAM, REL: the visible pure output (`ModSr2LayAffineKindRamRelVf`)

Prefix `sr2lake5`. Rule for `sr2lake5ePoV` (value `sr2lake5PoV φ ls lt β r`, `r < ρ_β`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

theorem sr2lake5_sum289 {n Y : ℕ} (f : ℕ → ℕ) (hf : ∀ j < n, f j < 289) (hn : n ≤ Y + 1)
    (hY : 10 ≤ Y) : ∑ j ∈ range n, f j < 2 ^ (4 * Y) := by
  refine lt_of_le_of_lt ?_ (sr2lake5_289 hY)
  calc ∑ j ∈ range n, f j ≤ ∑ _j ∈ range n, 289 :=
        Finset.sum_le_sum fun j hj => (hf j (Finset.mem_range.1 hj)).le
    _ ≤ 289 * (Y + 1) := by simp; omega

theorem sr2lake5_m17 {a b : ℕ} (ha : a < 17) (hb : b < 17) : a * b < 289 := by nlinarith

namespace Sr2lake5G

variable {L Y : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {lay : Sr2lakLay} {φ : Sr2lakDig lay} {FR LAY : ℕ} {K : Sr2lake5K} {lr lt β : ℕ}

/-- **The visible pure output** `P_β(0, 0, ls, lt)` at row `r` (level `lrr`). -/
theorem pov (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K) (bs : Sr2lake5Bs lay FR LAY env)
    (lv : Sr2lake5Lv lay LAY env lr lt β) (hY : 10 ≤ Y) {ℓ lls llt lrr ls lb r : ℕ}
    (hℓ : env.length = ℓ) (h1 : lls < ℓ) (h1v : env.getD lls 0 = ls) (hls : ls < lay.labS)
    (h2 : llt < ℓ) (h2v : env.getD llt 0 = lb) (hlb : lb < lay.labT)
    (h3 : lrr < ℓ) (h3v : env.getD lrr 0 = r) (hr : r < (lay.ty β).rho) :
    Sr2lake5G L W S PB D ν (sr2lake5ePoV ℓ lls llt lr lrr) env (sr2lake5PoV φ ls lb β r) := by
  have hsz := sy.sz
  unfold sr2lakqSz at hsz
  have H : ∀ (xs : List ℕ) (e x : ℕ), e < 28 → (sr2lakqHdr lay).getD e 0 = x → x ≤ Y →
      Sr2lake5G L W S PB D ν (sr2lake5eH e) (env ++ xs) x := fun xs e x he hv hx =>
    hdr cx hm (bs.app xs) he hv (sy.lt hx)
  have H0 : ∀ (e x : ℕ), e < 28 → (sr2lakqHdr lay).getD e 0 = x → x ≤ Y →
      Sr2lake5G L W S PB D ν (sr2lake5eH e) env x := fun e x he hv hx =>
    hdr cx hm bs he hv (sy.lt hx)
  have hn : Sr2lake5G L W S PB D ν (.add (.add (.add (sr2lake5eH 3) (sr2lake5eH 4)) (sr2lake5eH 5))
      (.add (sr2lake5eH 6) (sr2lake5eH 7))) env (lay.AP + lay.SP + lay.RL + (lay.TP + lay.RT)) :=
    addY cx (addY cx (addY cx (H0 3 lay.AP (by norm_num) rfl (by omega)) (H0 4 lay.SP (by norm_num) rfl
      (by omega)) (sy.lt (by omega)) (sy.lt (by omega))) (H0 5 lay.RL (by norm_num) rfl (by omega))
      (sy.lt (by omega)) (sy.lt (by omega)))
      (addY cx (H0 6 lay.TP (by norm_num) rfl (by omega)) (H0 7 lay.RT (by norm_num) rfl (by omega))
        (sy.lt (by omega)) (sy.lt (by omega))) (sy.lt (by omega)) (sy.lt (by omega))
  have hrho := sr2lake5_ty_le lay (·.rho) lv.hβ
  try simp only at hrho
  have eR : lay.tot (·.rho) = lay.RHO := rfl
  rw [eR] at hrho
  unfold sr2lake5ePoV sr2lake5PoV
  refine sum _ hn (by have := cx.hL; omega) (cx.le1 (sr2lake5_pow4 (sy.lt (by omega))))
    (fun j hj => ?_) (cx.le (sr2lake5_sum289 _ (fun j _ => sr2lake5_m17
      (Nat.mod_lt _ (by norm_num)) (sr2lake5_Lc_lt lay ls lb j)) (by omega) hY))
  have hl1 : (env ++ [j]).length = ℓ + 1 := by simp [hℓ]
  have gj : (env ++ [j]).getD ℓ 0 = j := sr2lake5_gL _ _ hℓ.symm
  have hdIn : lay.dIn = lay.dX + lay.dZ + (lay.AP + lay.SP + lay.RL) + (lay.TP + lay.RT) := rfl
  have P := pn (S := S) (PB := PB) (D := D) (ν := ν) cx hm sy lk (bs.app [j]) (lv.app [j]) hY hl1
    (vY (k := lrr) cx (by rw [hl1]; omega) (by rw [sr2lake5_gA (env := env) _ (by omega), h3v])
      (sy.lt (by omega)))
    (addY cx (addY cx (H [j] 1 lay.dX (by norm_num) rfl (by omega)) (H [j] 2 lay.dZ (by norm_num) rfl
      (by omega)) (sy.lt (by omega)) (sy.lt (by omega))) (vY (k := ℓ) cx (by rw [hl1]; omega) gj
      (sy.lt (by omega))) (sy.lt (by omega)) (sy.lt (by omega))) hr (by rw [hdIn]; omega)
  have C := lc (D := D) (lls := lls) (llt := llt) (lcv := ℓ) cx hm sy (bs.app [j]) hY hl1 (by omega)
    (by rw [sr2lake5_gA (env := env) _ (by omega), h1v]) hls (by omega)
    (by rw [sr2lake5_gA (env := env) _ (by omega), h2v]) hlb (by omega) gj (by omega)
  have h17 : (17 : ℕ) < 2 ^ Y := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hY)
  exact mulY cx P C (lt_trans (Nat.mod_lt _ (by norm_num)) h17)
    (lt_trans (sr2lake5_Lc_lt lay ls lb j) h17)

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


@[expose] public section


/-!
# W16(a) affine kind RAM, REL: the visible offset (`ModSr2LayAffineKindRamRelVg`)

Prefix `sr2lake5`. Rules for `sr2lake5eVIn` (value `sr2lake5VIn φ ls lt β c`, `c < nIn`, at most
`289 Y`), `sr2lake5eLt` (value `sr2lake5LtV (lay.ty β) q c`, `q, c < Wb`) and **`sr2lake5eVis`**
(value `sr2lake5Vis φ ls lt β q`, at most `4624 Y²`). Needs `JT ≤ dX + SP`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

theorem sr2lake5_sq {Y C : ℕ} (hY : 10 ≤ Y) (hC : C ≤ 2 ^ 20) : C * (Y * Y) < 2 ^ (4 * Y) := by
  have h1 : Y < 2 ^ Y := Nat.lt_two_pow_self
  have h2 : Y * Y < 2 ^ (2 * Y) := by
    rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' h1 h1
  have h3 : C ≤ 2 ^ (2 * Y) := hC.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h4 : 2 ^ (4 * Y) = 2 ^ (2 * Y) * 2 ^ (2 * Y) := by rw [← pow_add]; ring_nf
  rw [h4]
  rcases Nat.eq_zero_or_pos C with h | h
  · subst h; simp
  · calc C * (Y * Y) < C * 2 ^ (2 * Y) := Nat.mul_lt_mul_of_pos_left h2 h
      _ ≤ 2 ^ (2 * Y) * 2 ^ (2 * Y) := Nat.mul_le_mul_right _ h3

theorem sr2lake5_LtV_lt (τ : Sr2lakTy) (q c : ℕ) : sr2lake5LtV τ q c < 17 := ZMod.val_lt _

section Sy

variable {lay : Sr2lakLay} {K : Sr2lake5K} {Y : ℕ}

theorem Sr2lake5Sy.WbY (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K) {β : ℕ}
    (hβ : β < lay.nB) : K.Wb ≤ Y := by
  have hT := lk.bt β hβ
  have h := sy.StY hT
  have hR : 1 ≤ K.Rc := le_trans (Nat.one_le_iff_ne_zero.2 (by unfold sr2lagRad; positivity)) lk.rad
  have hW := sy.Wb1
  unfold Sr2lake5K.St at h
  have : K.Wb ≤ 17 * K.Rc * K.Wb * K.Wb := by
    have : 1 ≤ 17 * K.Rc * K.Wb := by nlinarith
    nlinarith
  omega

theorem Sr2lake5Sy.nInY (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K) {β : ℕ}
    (hβ : β < lay.nB) : (lay.ty β).nIn ≤ Y := by
  have := lk.nIn (lay.blkTy β) (lk.bt β hβ)
  rw [← lk.ty β hβ] at this
  exact this.trans (sy.WbY lk hβ)

end Sy

theorem sr2lake5_PoV_le {lay : Sr2lakLay} (φ : Sr2lakDig lay) {Y : ℕ} (ls lt β r : ℕ)
    (h : lay.AP + lay.SP + lay.RL + (lay.TP + lay.RT) ≤ Y) : sr2lake5PoV φ ls lt β r ≤ 289 * Y := by
  unfold sr2lake5PoV
  calc _ ≤ ∑ _j ∈ range (lay.AP + lay.SP + lay.RL + (lay.TP + lay.RT)), 289 :=
        Finset.sum_le_sum fun j _ => (sr2lake5_m17 (Nat.mod_lt _ (by norm_num))
          (sr2lake5_Lc_lt lay ls lt j)).le
    _ ≤ 289 * Y := by simp; omega

theorem sr2lake5_VIn_le {lay : Sr2lakLay} (φ : Sr2lakDig lay) {Y : ℕ} (ls lt β c : ℕ)
    (h : lay.AP + lay.SP + lay.RL + (lay.TP + lay.RT) ≤ Y) (hY : 1 ≤ Y) :
    sr2lake5VIn φ ls lt β c ≤ 289 * Y := by
  unfold sr2lake5VIn
  have := sr2lake5_PoV_le φ ls lt β (c - (lay.ty β).ap - (lay.ty β).tp - (lay.ty β).nJ) h
  unfold sr2lake5Bt sr2lake5SPd
  split_ifs <;> omega

theorem sr2lake5_Vis_le {lay : Sr2lakLay} (φ : Sr2lakDig lay) {Y : ℕ} (ls lt β q : ℕ)
    (h : lay.AP + lay.SP + lay.RL + (lay.TP + lay.RT) ≤ Y) (hY : 1 ≤ Y) (hn : (lay.ty β).nIn ≤ Y) :
    sr2lake5Vis φ ls lt β q ≤ 4624 * (Y * Y) := by
  unfold sr2lake5Vis
  calc _ ≤ ∑ _c ∈ range (lay.ty β).nIn, 16 * (289 * Y) :=
        Finset.sum_le_sum fun c _ => Nat.mul_le_mul (by have := sr2lake5_LtV_lt (lay.ty β) q c; omega)
          (sr2lake5_VIn_le φ ls lt β c h hY)
    _ ≤ 4624 * (Y * Y) := by simp; nlinarith

namespace Sr2lake5G

variable {L Y : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {lay : Sr2lakLay} {φ : Sr2lakDig lay} {FR LAY : ℕ} {K : Sr2lake5K} {lr lt β : ℕ}

/-- **A local table entry** `Lt(q, c)` (`q` at `lq`, `c` at `lc`, both below `Wb`). -/
theorem ltE (cx : Sr2lake5Cx L (4 * Y) W) (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K)
    (lv : Sr2lake5Lv lay LAY env lr lt β) {lq lc q c : ℕ} (h1 : lq < env.length)
    (h1v : env.getD lq 0 = q) (hq : q < K.Wb) (h2 : lc < env.length) (h2v : env.getD lc 0 = c)
    (hc : c < K.Wb) :
    Sr2lake5G L W S PB D ν (sr2lake5eLt K lt lq lc) env (sr2lake5LtV (lay.ty β) q c) := by
  have hT := lk.bt β lv.hβ
  have hSt := sy.StY hT
  have hR : 1 ≤ K.Rc := le_trans (Nat.one_le_iff_ne_zero.2 (by unfold sr2lagRad; positivity)) lk.rad
  have hWW : K.Wb * K.Wb ≤ K.St := by
    unfold Sr2lake5K.St
    have : 1 ≤ 17 * K.Rc := by omega
    calc K.Wb * K.Wb = 1 * K.Wb * K.Wb := by ring
      _ ≤ 17 * K.Rc * K.Wb * K.Wb := by gcongr
  have hidx : q * K.Wb + c < K.St := by
    have : q * K.Wb + c < (q + 1) * K.Wb := by rw [Nat.add_mul]; omega
    have : (q + 1) * K.Wb ≤ K.Wb * K.Wb := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hq
    omega
  have hWY := sy.WbY lk lv.hβ
  have hqc : q * K.Wb < 2 ^ Y := sy.lt (by omega)
  have I := addY (S := S) (PB := PB) (D := D) (ν := ν) cx (mulY cx (vY cx h1 h1v (sy.lt (by omega))) (cY cx (sy.lt hWY))
    (sy.lt (by omega)) (sy.lt hWY)) (vY cx h2 h2v (sy.lt (by omega))) hqc (sy.lt (by omega))
  have := tb (S := S) (PB := PB) (D := D) (ν := ν) cx sy (l := sr2lake5tLt K)
    (by simp [sr2lake5Tabs]) (ti cx sy lv.ltL lv.ltv hT I hidx)
  rw [show sr2lake5tLt K = sr2lake5TT K (sr2lake5gLt K.Wb) from rfl, sr2lake5_TT K _ hT hidx,
    ← lk.ty β lv.hβ] at this
  unfold sr2lake5gLt at this
  have hW0 : 0 < K.Wb := by omega
  rwa [Nat.add_comm, Nat.add_mul_div_right _ _ hW0, Nat.div_eq_of_lt hc, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc] at this

end Sr2lake5G

theorem Sr2lake5LK.nInW {lay : Sr2lakLay} {K : Sr2lake5K} (lk : Sr2lake5LK lay K) {β : ℕ}
    (hβ : β < lay.nB) : (lay.ty β).nIn ≤ K.Wb := by
  have := lk.nIn (lay.blkTy β) (lk.bt β hβ)
  rwa [← lk.ty β hβ] at this

namespace Sr2lake5G

variable {L Y : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {lay : Sr2lakLay} {φ : Sr2lakDig lay} {FR LAY : ℕ} {K : Sr2lake5K} {lr lt β : ℕ}

/-- **A local input of the visible offset** (`c` at level `lcv`, `c < nIn`). -/
theorem vin (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K) (bs : Sr2lake5Bs lay FR LAY env)
    (lv : Sr2lake5Lv lay LAY env lr lt β) (hY : 10 ≤ Y) (hJ : lay.JT ≤ lay.dX + lay.SP)
    {ℓ lls llt lcv ls lb c : ℕ} (hℓ : env.length = ℓ) (h1 : lls < ℓ) (h1v : env.getD lls 0 = ls)
    (hls : ls < lay.labS) (h2 : llt < ℓ) (h2v : env.getD llt 0 = lb) (hlb : lb < lay.labT)
    (h3 : lcv < ℓ) (h3v : env.getD lcv 0 = c) (hc : c < (lay.ty β).nIn) :
    Sr2lake5G L W S PB D ν (sr2lake5eVIn K ℓ lls llt lr lt lcv) env (sr2lake5VIn φ ls lb β c) := by
  have hsz := sy.sz
  unfold sr2lakqSz at hsz
  have hlab := sy.labS
  obtain ⟨hRS, hAPl, hRTl, hSl, hTl⟩ := sr2lake5_lab_parts lay
  have h17' : 17 ^ lay.SP ≤ 2 ^ lay.RL * 17 ^ lay.SP := Nat.le_mul_of_pos_left _ (by positivity)
  have hls' : ls < 2 ^ Y := by omega
  have hlb' : lb < 2 ^ Y := by omega
  have hnI := sy.nInY lk lv.hβ
  have eIn : (lay.ty β).nIn = (lay.ty β).ap + (lay.ty β).tp + (lay.ty β).nJ + (lay.ty β).rho := rfl
  have ha := sr2lake5_ty_le lay (·.ap) lv.hβ
  have ht := sr2lake5_ty_le lay (·.tp) lv.hβ
  have hj := sr2lake5_ty_le lay (·.nJ) lv.hβ
  try simp only at ha ht hj
  have eAP : lay.tot (·.ap) = lay.AP := rfl
  have eTP : lay.tot (·.tp) = lay.TP := rfl
  have eJT : lay.tot (·.nJ) = lay.JT := rfl
  rw [eAP] at ha; rw [eTP] at ht; rw [eJT] at hj
  have N : ∀ {e : Sr2lnkrexE} {v : ℕ}, (∀ xs, Sr2lake5G L W S PB D ν e (env ++ xs) v) →
      Sr2lake5G L W S PB D ν e env v := fun h => by have := h []; rwa [List.append_nil] at this
  have V : ∀ xs : List ℕ, Sr2lake5G L W S PB D ν (.v lcv) (env ++ xs) c := fun xs =>
    vY (k := lcv) cx (by simp; omega) (by rw [sr2lake5_gA (env := env) _ (by omega), h3v])
      (sy.lt (by omega))
  have Ca : ∀ xs : List ℕ, Sr2lake5G L W S PB D ν (sr2lake5eC K lt 2) (env ++ xs) (lay.ty β).ap :=
    fun xs => tyB (f := 2) cx sy lk (lv.app xs) (by norm_num)
  have Ct : ∀ xs : List ℕ, Sr2lake5G L W S PB D ν (sr2lake5eC K lt 3) (env ++ xs) (lay.ty β).tp :=
    fun xs => tyB (f := 3) cx sy lk (lv.app xs) (by norm_num)
  have Cj : ∀ xs : List ℕ, Sr2lake5G L W S PB D ν (sr2lake5eC K lt 4) (env ++ xs) (lay.ty β).nJ :=
    fun xs => tyB (f := 4) cx sy lk (lv.app xs) (by norm_num)
  have Rb : ∀ (xs : List ℕ) (e x : ℕ), e < 18 → (sr2lakqBlk lay β).getD e 0 = x → x ≤ Y →
      Sr2lake5G L W S PB D ν (sr2lake5eR lr e) (env ++ xs) x := fun xs e x he hv hx =>
    recB cx hm (lv.app xs) he hv (sy.lt hx)
  have H : ∀ (xs : List ℕ) (e x : ℕ), e < 28 → (sr2lakqHdr lay).getD e 0 = x → x ≤ Y →
      Sr2lake5G L W S PB D ν (sr2lake5eH e) (env ++ xs) x := fun xs e x he hv hx =>
    hdr cx hm (bs.app xs) he hv (sy.lt hx)
  have hapY : (lay.ty β).ap ≤ Y := by omega
  have htpY : (lay.ty β).tp ≤ Y := by omega
  have hnJY : (lay.ty β).nJ ≤ Y := by omega
  unfold sr2lake5eVIn sr2lake5VIn
  refine Sr2lake5G.lt (N V) (N Ca) (fun h => ?_) (fun h => ?_)
  · exact bitY cx hℓ (hi cx hm sy bs hℓ h1 h1v hls')
      (addY cx (Rb _ 5 (lay.off (·.ap) β) (by norm_num) rfl (by omega)) (V _) (sy.lt (by omega))
        (sy.lt (by omega)))
      (lt_of_le_of_lt (Nat.div_le_self _ _) hls') (by omega) sy.Y2
  refine Sr2lake5G.lt (N V) (N fun xs => addY cx (Ca xs) (Ct xs) (sy.lt hapY) (sy.lt htpY)) (fun h' => ?_)
    (fun h' => ?_)
  · have X := divY (D := D) cx hℓ (vY (k := llt) cx (by omega) h2v hlb')
      (pw2Y cx sy.Y2 (H [lb] 7 lay.RT (by norm_num) rfl (by omega)) (by omega) (by omega))
      Nat.one_le_two_pow hlb' (by omega)
    exact bitY cx hℓ X (addY cx (Rb _ 8 (lay.off (·.tp) β) (by norm_num) rfl (by omega))
        (sub (V _) (Ca _)) (sy.lt (by omega)) (sy.lt (by omega)))
      (lt_of_le_of_lt (Nat.div_le_self _ _) hlb') (by omega) sy.Y2
  refine Sr2lake5G.lt (N V) (N fun xs => addY cx (addY cx (Ca xs) (Ct xs) (sy.lt hapY) (sy.lt htpY)) (Cj xs)
    (sy.lt (by omega)) (sy.lt hnJY)) (fun h'' => ?_) (fun h'' => ?_)
  · have E : ∀ xs : List ℕ, Sr2lake5G L W S PB D ν
        (.add (sr2lake5eR lr 4) (.sub (.sub (.v lcv) (sr2lake5eC K lt 2)) (sr2lake5eC K lt 3)))
        (env ++ xs) (lay.off (·.nJ) β + (c - (lay.ty β).ap - (lay.ty β).tp)) := fun xs =>
      addY cx (Rb xs 4 (lay.off (·.nJ) β) (by norm_num) rfl (by omega)) (sub (sub (V xs) (Ca xs))
        (Ct xs)) (sy.lt (by omega)) (sy.lt (by omega))
    refine Sr2lake5G.lt (N E) (N fun xs => H xs 1 lay.dX (by norm_num) rfl (by omega))
      (fun _ => cY cx (by positivity)) (fun h4 => ?_)
    have hd : lay.off (·.nJ) β + (c - (lay.ty β).ap - (lay.ty β).tp) - lay.dX ≤ lay.SP := by omega
    refine spd cx hm sy bs hY hℓ h1 h1v hls (fun X => ?_) (by omega)
      (lt_of_le_of_lt ((Nat.pow_le_pow_right (by norm_num) hd).trans h17') (by omega))
    have := sub (E [X]) (H [X] 1 lay.dX (by norm_num) rfl (by omega))
    exact this
  · refine lett (sub (sub (sub (N V) (N Ca)) (N Ct)) (N Cj)) ?_
    have hl1 : (env ++ [c - (lay.ty β).ap - (lay.ty β).tp - (lay.ty β).nJ]).length = ℓ + 1 := by
      simp [hℓ]
    exact pov (D := D) (lls := lls) (llt := llt) (lrr := ℓ) cx hm sy lk (bs.app _) (lv.app _) hY hl1
      (by omega) (by rw [sr2lake5_gA (env := env) _ (by omega), h1v]) hls (by omega)
      (by rw [sr2lake5_gA (env := env) _ (by omega), h2v]) hlb (by omega)
      (sr2lake5_gL _ _ hℓ.symm) (by omega)

/-- **The visible offset** `Vis(ls, lt, β, q)` (`q` at level `lq`, `q < Wb`). -/
theorem vis (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K) (bs : Sr2lake5Bs lay FR LAY env)
    (lv : Sr2lake5Lv lay LAY env lr lt β) (hY : 10 ≤ Y) (hJ : lay.JT ≤ lay.dX + lay.SP)
    {ℓ lls llt lq ls lb q : ℕ} (hℓ : env.length = ℓ) (h1 : lls < ℓ) (h1v : env.getD lls 0 = ls)
    (hls : ls < lay.labS) (h2 : llt < ℓ) (h2v : env.getD llt 0 = lb) (hlb : lb < lay.labT)
    (h4 : lq < ℓ) (h4v : env.getD lq 0 = q) (hq : q < K.Wb) :
    Sr2lake5G L W S PB D ν (sr2lake5eVis K ℓ lls llt lr lt lq) env (sr2lake5Vis φ ls lb β q) := by
  have hsz := sy.sz
  unfold sr2lakqSz at hsz
  have hnI := sy.nInY lk lv.hβ
  have hnW := lk.nInW lv.hβ
  have hN : Sr2lake5G L W S PB D ν (sr2lake5eC K lt 5) env (lay.ty β).nIn :=
    tyB (f := 5) cx sy lk lv (by norm_num)
  unfold sr2lake5eVis sr2lake5Vis
  refine sum _ hN (by have := cx.hL; omega) (cx.le1 (sr2lake5_pow4 (sy.lt hnI))) (fun j hj => ?_)
    (cx.le (lt_of_le_of_lt (sr2lake5_Vis_le φ ls lb β q (by omega) (by omega) hnI)
      (sr2lake5_sq hY (by norm_num))))
  have hl1 : (env ++ [j]).length = ℓ + 1 := by simp [hℓ]
  have gj : (env ++ [j]).getD ℓ 0 = j := sr2lake5_gL _ _ hℓ.symm
  have A := ltE (S := S) (PB := PB) (D := D) (ν := ν) (lq := lq) (lc := ℓ) cx sy lk (lv.app [j])
    (by rw [hl1]; omega) (by rw [sr2lake5_gA (env := env) _ (by omega), h4v]) hq (by rw [hl1]; omega)
    gj (by omega)
  have B := vin (D := D) (lls := lls) (llt := llt) (lcv := ℓ) cx hm sy lk (bs.app [j]) (lv.app [j])
    hY hJ hl1 (by omega) (by rw [sr2lake5_gA (env := env) _ (by omega), h1v]) hls (by omega)
    (by rw [sr2lake5_gA (env := env) _ (by omega), h2v]) hlb (by omega) gj hj
  refine mul A B (cx.le (lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt_succ
    (sr2lake5_LtV_lt (lay.ty β) q j)) (sr2lake5_VIn_le (Y := Y) φ ls lb β j (by omega) (by omega)))
    (lt_of_le_of_lt ?_ (sr2lake5_sq hY (C := 4624) (by norm_num)))))
  nlinarith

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


@[expose] public section


/-!
# W16(a) affine kind RAM, REL: the mixed word and the hidden pure output (`ModSr2LayAffineKindRamRelVh`)

Prefix `sr2lake5`. Rules for `sr2lake5eJN` (value `sr2lake5JN φ dx β c'`, `c' < nJ`, at most `289 Y`)
and `sr2lake5ePoN` (value `sr2lake5PoN φ dx dk β r`, `r < ρ_β`, at most `578 Y`). Needs
`JT ≤ dX + SP`, `dx < 17^dX`, `dk < 17^dZ`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

theorem sr2lake5_17dXZ (lay : Sr2lakLay) :
    17 ^ lay.dX ≤ sr2lagNTb lay ∧ 17 ^ lay.dZ ≤ sr2lagNTb lay := by
  have hS := sr2lalb_labS_pos lay
  have hT := sr2lalb_labT_pos lay
  have h1 : 1 ≤ lay.labS * lay.labT * lay.labS * lay.labT := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hx : 1 ≤ 17 ^ lay.dX := Nat.one_le_pow _ _ (by norm_num)
  have hz : 1 ≤ 17 ^ lay.dZ := Nat.one_le_pow _ _ (by norm_num)
  unfold sr2lagNTb
  constructor
  · calc 17 ^ lay.dX = 1 * 17 ^ lay.dX * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) hz
  · calc 17 ^ lay.dZ = 1 * 1 * 17 ^ lay.dZ := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h1 hx) le_rfl

theorem Sr2lake5Sy.NTb {lay : Sr2lakLay} {K : Sr2lake5K} {Y : ℕ} (sy : Sr2lake5Sy lay K Y) :
    sr2lagNTb lay < 2 ^ Y := by
  have := sy.NT
  have : sr2lagNTb lay ≤ sr2lagNTb lay * (sr2lake4WT lay + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem sr2lake5_JN_le {lay : Sr2lakLay} (φ : Sr2lakDig lay) {Y : ℕ} (dx β c : ℕ)
    (h : lay.dX ≤ Y) (hY : 1 ≤ Y) : sr2lake5JN φ dx β c ≤ 289 * Y := by
  unfold sr2lake5JN
  split_ifs
  · have : sr2lake5XD dx (lay.off (·.nJ) β + c) < 17 := Nat.mod_lt _ (by norm_num)
    omega
  · calc _ ≤ ∑ _j ∈ range lay.dX, 289 :=
          Finset.sum_le_sum fun j _ => (sr2lake5_m17 (Nat.mod_lt _ (by norm_num))
            (Nat.mod_lt _ (by norm_num))).le
      _ ≤ 289 * Y := by simp; omega

theorem sr2lake5_PoN_le {lay : Sr2lakLay} (φ : Sr2lakDig lay) {Y : ℕ} (dx dk β r : ℕ)
    (h : lay.dX + lay.dZ ≤ Y) : sr2lake5PoN φ dx dk β r ≤ 289 * Y := by
  unfold sr2lake5PoN
  have a : ∑ i ∈ range lay.dX, sr2lake5PN φ β r i * sr2lake5XD dx i ≤ 289 * lay.dX :=
    (Finset.sum_le_sum fun j _ => (sr2lake5_m17 (Nat.mod_lt _ (by norm_num))
      (Nat.mod_lt _ (by norm_num))).le).trans (by simp; omega)
  have b : ∑ i ∈ range lay.dZ, sr2lake5PN φ β r (lay.dX + i) * sr2lake5XD dk i ≤ 289 * lay.dZ :=
    (Finset.sum_le_sum fun j _ => (sr2lake5_m17 (Nat.mod_lt _ (by norm_num))
      (Nat.mod_lt _ (by norm_num))).le).trans (by simp; omega)
  omega

namespace Sr2lake5G

variable {L Y : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {lay : Sr2lakLay} {φ : Sr2lakDig lay} {FR LAY : ℕ} {K : Sr2lake5K} {lr lt β : ℕ}

/-- **A digit of the mixed word** `J(x, 0)` at chunk entry `c'` (level `lcv`). -/
theorem jn (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K) (bs : Sr2lake5Bs lay FR LAY env)
    (lv : Sr2lake5Lv lay LAY env lr lt β) (hY : 10 ≤ Y) (hJ : lay.JT ≤ lay.dX + lay.SP)
    {ℓ ldx lcv dx c : ℕ} (hℓ : env.length = ℓ) (h1 : ldx < ℓ) (h1v : env.getD ldx 0 = dx)
    (hdx : dx < 17 ^ lay.dX) (h3 : lcv < ℓ) (h3v : env.getD lcv 0 = c) (hc : c < (lay.ty β).nJ) :
    Sr2lake5G L W S PB D ν (sr2lake5eJN ℓ ldx lr lcv) env (sr2lake5JN φ dx β c) := by
  have hsz := sy.sz
  unfold sr2lakqSz at hsz
  have hNT := sy.NTb
  have hND := sy.ND
  obtain ⟨hX, -⟩ := sr2lake5_17dXZ lay
  have hdx' : dx < 2 ^ Y := by omega
  have hj := sr2lake5_ty_le lay (·.nJ) lv.hβ
  try simp only at hj
  have eJT : lay.tot (·.nJ) = lay.JT := rfl
  rw [eJT] at hj
  have N : ∀ {e : Sr2lnkrexE} {v : ℕ}, (∀ xs, Sr2lake5G L W S PB D ν e (env ++ xs) v) →
      Sr2lake5G L W S PB D ν e env v := fun h => by have := h []; rwa [List.append_nil] at this
  have V : ∀ xs : List ℕ, Sr2lake5G L W S PB D ν (.v lcv) (env ++ xs) c := fun xs =>
    vY (k := lcv) cx (by simp; omega) (by rw [sr2lake5_gA (env := env) _ (by omega), h3v])
      (sy.lt (by omega))
  have Vx : ∀ xs : List ℕ, Sr2lake5G L W S PB D ν (.v ldx) (env ++ xs) dx := fun xs =>
    vY (k := ldx) cx (by simp; omega) (by rw [sr2lake5_gA (env := env) _ (by omega), h1v]) hdx'
  have H : ∀ (xs : List ℕ) (e x : ℕ), e < 28 → (sr2lakqHdr lay).getD e 0 = x → x < 2 ^ Y →
      Sr2lake5G L W S PB D ν (sr2lake5eH e) (env ++ xs) x := fun xs e x he hv hx =>
    hdr cx hm (bs.app xs) he hv hx
  have E : ∀ xs : List ℕ, Sr2lake5G L W S PB D ν (.add (sr2lake5eR lr 4) (.v lcv)) (env ++ xs)
      (lay.off (·.nJ) β + c) := fun xs =>
    addY cx (recB cx hm (lv.app xs) (e := 4) (x := lay.off (·.nJ) β) (by norm_num) rfl
      (sy.lt (by omega))) (V xs) (sy.lt (by omega)) (sy.lt (by omega))
  have H1 : ∀ xs : List ℕ, Sr2lake5G L W S PB D ν (sr2lake5eH 1) (env ++ xs) lay.dX := fun xs =>
    H xs 1 lay.dX (by norm_num) rfl (sy.lt (by omega))
  unfold sr2lake5eJN sr2lake5JN
  refine Sr2lake5G.lt (N E) (N H1) (fun h => ?_) (fun h => ?_)
  · exact xdY cx hℓ (N Vx) (E [dx]) hdx' (by omega)
      (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) h.le) (by omega)) (by omega)
  refine sum _ (N H1) (by have := cx.hL; omega) (cx.le1 (sr2lake5_pow4 (sy.lt (by omega))))
    (fun i hi => ?_) (cx.le (sr2lake5_sum289 _ (fun j _ => sr2lake5_m17
      (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))) (by omega) hY))
  have hl1 : (env ++ [i]).length = ℓ + 1 := by simp [hℓ]
  have gi : (env ++ [i]).getD ℓ 0 = i := sr2lake5_gL _ _ hℓ.symm
  have hdS : lay.off (·.nJ) β + c - lay.dX + 1 ≤ lay.SP := by omega
  have hFF : sr2lagOffT lay + lay.SP * lay.dX ≤ sr2lagND lay := by
    unfold sr2lagND sr2lagOffOF sr2lagOffFF; omega
  have hm1 : ((lay.off (·.nJ) β + c - lay.dX) + 1) * lay.dX ≤ lay.SP * lay.dX := Nat.mul_le_mul_right _ hdS
  have hidx : sr2lagOffT lay + (lay.off (·.nJ) β + c - lay.dX) * lay.dX + i < 2 ^ Y := by
    have : (lay.off (·.nJ) β + c - lay.dX) * lay.dX + i < ((lay.off (·.nJ) β + c - lay.dX) + 1) * lay.dX := by rw [Nat.add_mul]; omega
    omega
  have hdd : (lay.off (·.nJ) β + c - lay.dX) * lay.dX < 2 ^ Y := by omega
  have I1 := addY cx (addY cx (H [i] 13 (sr2lagOffT lay) (by norm_num) rfl (by omega))
    (mulY cx (sub (E [i]) (H1 [i])) (H1 [i]) (sy.lt (by omega)) (sy.lt (by omega)))
    (by omega) hdd) (vY (k := ℓ) cx (by rw [hl1]; omega) gi (sy.lt (by omega))) (by omega)
    (sy.lt (by omega))
  have F1 := fD cx hm sy lk (bs.app [i]) hl1 I1 (by omega)
  have X1 := xdY (S := S) (PB := PB) (D := D) (ν := ν) cx hl1 (Vx [i])
    (vY (k := ℓ) cx (by simp; omega)
      (by rw [sr2lake5_gA (env := env ++ [i]) _ (by rw [hl1]; omega), gi]) (sy.lt (by omega)))
    hdx' (by omega) (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hi.le) (by omega))
    (by omega)
  have h17 : (17 : ℕ) < 2 ^ Y := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hY)
  exact mulY cx F1 X1 (lt_trans (Nat.mod_lt _ (by norm_num)) h17)
    (lt_trans (Nat.mod_lt _ (by norm_num)) h17)

/-- **The hidden pure output** `P_β(x, k, 0, 0)` at row `r` (level `lrr`). -/
theorem pon (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K) (bs : Sr2lake5Bs lay FR LAY env)
    (lv : Sr2lake5Lv lay LAY env lr lt β) (hY : 10 ≤ Y)
    {ℓ ldx ldk lrr dx dk r : ℕ} (hℓ : env.length = ℓ) (h1 : ldx < ℓ) (h1v : env.getD ldx 0 = dx)
    (hdx : dx < 17 ^ lay.dX) (h2 : ldk < ℓ) (h2v : env.getD ldk 0 = dk) (hdk : dk < 17 ^ lay.dZ)
    (h3 : lrr < ℓ) (h3v : env.getD lrr 0 = r) (hr : r < (lay.ty β).rho) :
    Sr2lake5G L W S PB D ν (sr2lake5ePoN ℓ ldx ldk lr lrr) env (sr2lake5PoN φ dx dk β r) := by
  have hsz := sy.sz
  unfold sr2lakqSz at hsz
  have hNT := sy.NTb
  obtain ⟨hX, hZ⟩ := sr2lake5_17dXZ lay
  have hdx' : dx < 2 ^ Y := by omega
  have hdk' : dk < 2 ^ Y := by omega
  have hrho := sr2lake5_ty_le lay (·.rho) lv.hβ
  try simp only at hrho
  have eR : lay.tot (·.rho) = lay.RHO := rfl
  rw [eR] at hrho
  have hdIn : lay.dIn = lay.dX + lay.dZ + (lay.AP + lay.SP + lay.RL) + (lay.TP + lay.RT) := rfl
  have N : ∀ {e : Sr2lnkrexE} {v : ℕ}, (∀ xs, Sr2lake5G L W S PB D ν e (env ++ xs) v) →
      Sr2lake5G L W S PB D ν e env v := fun h => by have := h []; rwa [List.append_nil] at this
  have Vx : ∀ xs : List ℕ, Sr2lake5G L W S PB D ν (.v ldx) (env ++ xs) dx := fun xs =>
    vY (k := ldx) cx (by simp; omega) (by rw [sr2lake5_gA (env := env) _ (by omega), h1v]) hdx'
  have Vk : ∀ xs : List ℕ, Sr2lake5G L W S PB D ν (.v ldk) (env ++ xs) dk := fun xs =>
    vY (k := ldk) cx (by simp; omega) (by rw [sr2lake5_gA (env := env) _ (by omega), h2v]) hdk'
  have Vr : ∀ xs : List ℕ, Sr2lake5G L W S PB D ν (.v lrr) (env ++ xs) r := fun xs =>
    vY (k := lrr) cx (by simp; omega) (by rw [sr2lake5_gA (env := env) _ (by omega), h3v])
      (sy.lt (by omega))
  have H : ∀ (xs : List ℕ) (e x : ℕ), e < 28 → (sr2lakqHdr lay).getD e 0 = x → x ≤ Y →
      Sr2lake5G L W S PB D ν (sr2lake5eH e) (env ++ xs) x := fun xs e x he hv hx =>
    hdr cx hm (bs.app xs) he hv (sy.lt hx)
  have h17 : (17 : ℕ) < 2 ^ Y := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hY)
  have B1 := sr2lake5_sum289 (fun i => sr2lake5PN φ β r i * sr2lake5XD dx i)
    (fun j _ => sr2lake5_m17 (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)))
    (show lay.dX ≤ Y + 1 by omega) hY
  have B2 := sr2lake5_sum289 (fun i => sr2lake5PN φ β r (lay.dX + i) * sr2lake5XD dk i)
    (fun j _ => sr2lake5_m17 (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)))
    (show lay.dZ ≤ Y + 1 by omega) hY
  have hP := sr2lake5_PoN_le (Y := Y) φ dx dk β r (by omega)
  unfold sr2lake5ePoN
  unfold sr2lake5PoN at hP ⊢
  refine add (sum _ (N fun xs => H xs 1 lay.dX (by norm_num) rfl (by omega))
      (by have := cx.hL; omega) (cx.le1 (sr2lake5_pow4 (sy.lt (by omega)))) (fun i hi => ?_)
      (cx.le B1))
    (sum _ (N fun xs => H xs 2 lay.dZ (by norm_num) rfl (by omega))
      (by have := cx.hL; omega) (cx.le1 (sr2lake5_pow4 (sy.lt (by omega)))) (fun i hi => ?_)
      (cx.le B2)) (cx.le (lt_of_le_of_lt hP (lt_of_le_of_lt (by omega) (sr2lake5_289 hY))))
  · have hl1 : (env ++ [i]).length = ℓ + 1 := by simp [hℓ]
    have gi : (env ++ [i]).getD ℓ 0 = i := sr2lake5_gL _ _ hℓ.symm
    have P := pn cx hm sy lk (bs.app [i]) (lv.app [i]) hY hl1 (Vr [i])
      (vY (k := ℓ) cx (by rw [hl1]; omega) gi (sy.lt (by omega))) hr (by rw [hdIn]; omega)
    have X1 := xdY (S := S) (PB := PB) (D := D) (ν := ν) cx hl1 (Vx [i])
      (vY (k := ℓ) cx (by simp; omega)
        (by rw [sr2lake5_gA (env := env ++ [i]) _ (by rw [hl1]; omega), gi]) (sy.lt (by omega)))
      hdx' (by omega) (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hi.le) (by omega))
      (by omega)
    exact mulY cx P X1 (lt_trans (Nat.mod_lt _ (by norm_num)) h17)
      (lt_trans (Nat.mod_lt _ (by norm_num)) h17)
  · have hl1 : (env ++ [i]).length = ℓ + 1 := by simp [hℓ]
    have gi : (env ++ [i]).getD ℓ 0 = i := sr2lake5_gL _ _ hℓ.symm
    have P := pn cx hm sy lk (bs.app [i]) (lv.app [i]) hY hl1 (Vr [i])
      (addY cx (H [i] 1 lay.dX (by norm_num) rfl (by omega))
        (vY (k := ℓ) cx (by rw [hl1]; omega) gi (sy.lt (by omega))) (sy.lt (by omega))
        (sy.lt (by omega))) hr (by rw [hdIn]; omega)
    have X1 := xdY (S := S) (PB := PB) (D := D) (ν := ν) cx hl1 (Vk [i])
      (vY (k := ℓ) cx (by simp; omega)
        (by rw [sr2lake5_gA (env := env ++ [i]) _ (by rw [hl1]; omega), gi]) (sy.lt (by omega)))
      hdk' (by omega) (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hi.le) (by omega))
      (by omega)
    exact mulY cx P X1 (lt_trans (Nat.mod_lt _ (by norm_num)) h17)
      (lt_trans (Nat.mod_lt _ (by norm_num)) h17)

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


@[expose] public section


/-!
# W16(a) affine kind RAM, REL: the hidden shift (`ModSr2LayAffineKindRamRelVi`)

Prefix `sr2lake5`. Rules for `sr2lake5eHIn` (value `sr2lake5HIn φ dx dk β c`, `c < nIn`, at most
`289 Y`) and **`sr2lake5eOH`** (value `sr2lake5OH φ dx dk β q`, `q < Wb`, at most `4624 Y²`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

theorem sr2lake5_HIn_eq {lay : Sr2lakLay} (φ : Sr2lakDig lay) (dx dk β c : ℕ) :
    sr2lake5HIn φ dx dk β c =
      if c < (lay.ty β).ap + (lay.ty β).tp then 0
      else if c < (lay.ty β).ap + (lay.ty β).tp + (lay.ty β).nJ then
        sr2lake5JN φ dx β (c - (lay.ty β).ap - (lay.ty β).tp)
      else sr2lake5PoN φ dx dk β (c - (lay.ty β).ap - (lay.ty β).tp - (lay.ty β).nJ) := by
  unfold sr2lake5HIn
  split_ifs <;> first | rfl | omega

theorem sr2lake5_HIn_le {lay : Sr2lakLay} (φ : Sr2lakDig lay) {Y : ℕ} (dx dk β c : ℕ)
    (h : lay.dX + lay.dZ ≤ Y) (hY : 1 ≤ Y) : sr2lake5HIn φ dx dk β c ≤ 289 * Y := by
  rw [sr2lake5_HIn_eq]
  have := sr2lake5_JN_le φ dx β (c - (lay.ty β).ap - (lay.ty β).tp) (Y := Y) (by omega) hY
  have := sr2lake5_PoN_le φ dx dk β (c - (lay.ty β).ap - (lay.ty β).tp - (lay.ty β).nJ) h
  split_ifs <;> omega

theorem sr2lake5_OH_le {lay : Sr2lakLay} (φ : Sr2lakDig lay) {Y : ℕ} (dx dk β q : ℕ)
    (h : lay.dX + lay.dZ ≤ Y) (hY : 1 ≤ Y) (hn : (lay.ty β).nIn ≤ Y) :
    sr2lake5OH φ dx dk β q ≤ 4624 * (Y * Y) := by
  unfold sr2lake5OH
  calc _ ≤ ∑ _c ∈ range (lay.ty β).nIn, 16 * (289 * Y) :=
        Finset.sum_le_sum fun c _ => Nat.mul_le_mul (by have := sr2lake5_LtV_lt (lay.ty β) q c; omega)
          (sr2lake5_HIn_le φ dx dk β c h hY)
    _ ≤ 4624 * (Y * Y) := by simp; nlinarith

namespace Sr2lake5G

variable {L Y : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {lay : Sr2lakLay} {φ : Sr2lakDig lay} {FR LAY : ℕ} {K : Sr2lake5K} {lr lt β : ℕ}

/-- **A local input of the hidden shift** (`c` at level `lcv`, `c < nIn`). -/
theorem hin (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K) (bs : Sr2lake5Bs lay FR LAY env)
    (lv : Sr2lake5Lv lay LAY env lr lt β) (hY : 10 ≤ Y) (hJ : lay.JT ≤ lay.dX + lay.SP)
    {ℓ ldx ldk lcv dx dk c : ℕ} (hℓ : env.length = ℓ) (h1 : ldx < ℓ) (h1v : env.getD ldx 0 = dx)
    (hdx : dx < 17 ^ lay.dX) (h2 : ldk < ℓ) (h2v : env.getD ldk 0 = dk) (hdk : dk < 17 ^ lay.dZ)
    (h3 : lcv < ℓ) (h3v : env.getD lcv 0 = c) (hc : c < (lay.ty β).nIn) :
    Sr2lake5G L W S PB D ν (sr2lake5eHIn K ℓ ldx ldk lr lt lcv) env (sr2lake5HIn φ dx dk β c) := by
  have hsz := sy.sz
  unfold sr2lakqSz at hsz
  have hnI := sy.nInY lk lv.hβ
  have eIn : (lay.ty β).nIn = (lay.ty β).ap + (lay.ty β).tp + (lay.ty β).nJ + (lay.ty β).rho := rfl
  have N : ∀ {e : Sr2lnkrexE} {v : ℕ}, (∀ xs, Sr2lake5G L W S PB D ν e (env ++ xs) v) →
      Sr2lake5G L W S PB D ν e env v := fun h => by have := h []; rwa [List.append_nil] at this
  have V : ∀ xs : List ℕ, Sr2lake5G L W S PB D ν (.v lcv) (env ++ xs) c := fun xs =>
    vY (k := lcv) cx (by simp; omega) (by rw [sr2lake5_gA (env := env) _ (by omega), h3v])
      (sy.lt (by omega))
  have Ca : ∀ xs : List ℕ, Sr2lake5G L W S PB D ν (sr2lake5eC K lt 2) (env ++ xs) (lay.ty β).ap :=
    fun xs => tyB (f := 2) cx sy lk (lv.app xs) (by norm_num)
  have Ct : ∀ xs : List ℕ, Sr2lake5G L W S PB D ν (sr2lake5eC K lt 3) (env ++ xs) (lay.ty β).tp :=
    fun xs => tyB (f := 3) cx sy lk (lv.app xs) (by norm_num)
  have Cj : ∀ xs : List ℕ, Sr2lake5G L W S PB D ν (sr2lake5eC K lt 4) (env ++ xs) (lay.ty β).nJ :=
    fun xs => tyB (f := 4) cx sy lk (lv.app xs) (by norm_num)
  have Cat : ∀ xs : List ℕ, Sr2lake5G L W S PB D ν (.add (sr2lake5eC K lt 2) (sr2lake5eC K lt 3))
      (env ++ xs) ((lay.ty β).ap + (lay.ty β).tp) := fun xs =>
    addY cx (Ca xs) (Ct xs) (sy.lt (by omega)) (sy.lt (by omega))
  rw [sr2lake5_HIn_eq]
  unfold sr2lake5eHIn
  refine Sr2lake5G.lt (N V) (N Cat) (fun _ => cY cx (by positivity)) (fun h => ?_)
  refine Sr2lake5G.lt (N V) (N fun xs => addY cx (Cat xs) (Cj xs) (sy.lt (by omega))
    (sy.lt (by omega))) (fun h' => ?_) (fun h' => ?_)
  · refine lett (sub (sub (N V) (N Ca)) (N Ct)) ?_
    have hl1 : (env ++ [c - (lay.ty β).ap - (lay.ty β).tp]).length = ℓ + 1 := by simp [hℓ]
    exact jn (D := D) (ldx := ldx) (lcv := ℓ) cx hm sy lk (bs.app _) (lv.app _) hY hJ hl1
      (by omega) (by rw [sr2lake5_gA (env := env) _ (by omega), h1v]) hdx (by omega)
      (sr2lake5_gL _ _ hℓ.symm) (by omega)
  · refine lett (sub (sub (sub (N V) (N Ca)) (N Ct)) (N Cj)) ?_
    have hl1 : (env ++ [c - (lay.ty β).ap - (lay.ty β).tp - (lay.ty β).nJ]).length = ℓ + 1 := by
      simp [hℓ]
    exact pon (D := D) (ldx := ldx) (ldk := ldk) (lrr := ℓ) cx hm sy lk (bs.app _) (lv.app _) hY
      hl1 (by omega) (by rw [sr2lake5_gA (env := env) _ (by omega), h1v]) hdx (by omega)
      (by rw [sr2lake5_gA (env := env) _ (by omega), h2v]) hdk (by omega)
      (sr2lake5_gL _ _ hℓ.symm) (by omega)

/-- **The hidden shift** `OH(dx, dk, β, q)` (`q` at level `lq`, `q < Wb`). -/
theorem oh (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K) (bs : Sr2lake5Bs lay FR LAY env)
    (lv : Sr2lake5Lv lay LAY env lr lt β) (hY : 10 ≤ Y) (hJ : lay.JT ≤ lay.dX + lay.SP)
    {ℓ ldx ldk lq dx dk q : ℕ} (hℓ : env.length = ℓ) (h1 : ldx < ℓ) (h1v : env.getD ldx 0 = dx)
    (hdx : dx < 17 ^ lay.dX) (h2 : ldk < ℓ) (h2v : env.getD ldk 0 = dk) (hdk : dk < 17 ^ lay.dZ)
    (h4 : lq < ℓ) (h4v : env.getD lq 0 = q) (hq : q < K.Wb) :
    Sr2lake5G L W S PB D ν (sr2lake5eOH K ℓ ldx ldk lr lt lq) env (sr2lake5OH φ dx dk β q) := by
  have hsz := sy.sz
  unfold sr2lakqSz at hsz
  have hnI := sy.nInY lk lv.hβ
  have hnW := lk.nInW lv.hβ
  have hN : Sr2lake5G L W S PB D ν (sr2lake5eC K lt 5) env (lay.ty β).nIn :=
    tyB (f := 5) cx sy lk lv (by norm_num)
  unfold sr2lake5eOH sr2lake5OH
  refine sum _ hN (by have := cx.hL; omega) (cx.le1 (sr2lake5_pow4 (sy.lt hnI))) (fun j hj => ?_)
    (cx.le (lt_of_le_of_lt (sr2lake5_OH_le φ dx dk β q (by omega) (by omega) hnI)
      (sr2lake5_sq hY (by norm_num))))
  have hl1 : (env ++ [j]).length = ℓ + 1 := by simp [hℓ]
  have gj : (env ++ [j]).getD ℓ 0 = j := sr2lake5_gL _ _ hℓ.symm
  have A := ltE (S := S) (PB := PB) (D := D) (ν := ν) (lq := lq) (lc := ℓ) cx sy lk (lv.app [j])
    (by rw [hl1]; omega) (by rw [sr2lake5_gA (env := env) _ (by omega), h4v]) hq (by rw [hl1]; omega)
    gj (by omega)
  have B := hin (D := D) (ldx := ldx) (ldk := ldk) (lcv := ℓ) cx hm sy lk (bs.app [j]) (lv.app [j])
    hY hJ hl1 (by omega) (by rw [sr2lake5_gA (env := env) _ (by omega), h1v]) hdx (by omega)
    (by rw [sr2lake5_gA (env := env) _ (by omega), h2v]) hdk (by omega) gj hj
  refine mul A B (cx.le (lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt_succ
    (sr2lake5_LtV_lt (lay.ty β) q j)) (sr2lake5_HIn_le (Y := Y) φ dx dk β j (by omega) (by omega)))
    (lt_of_le_of_lt ?_ (sr2lake5_sq hY (C := 4624) (by norm_num)))))
  nlinarith

end Sr2lake5G

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, REL: the top expression (`ModSr2LayAffineKindRamRelExT`)

Prefix `sr2lake5`. Definitions only: the fixed branch `sr2lake5eFix` (levels `30 … 50`, in three
parts A/B/C), the omitted branch `sr2lake5eOmi` (levels `30 … 55`, parts A/B/C/D), the
block-type branch `sr2lake5eGT`, the decode `sr2lake5eRel` (levels `18 … 29`) and the entry
expression `sr2lake5eEnt` (levels `5 … 17`), at the arguments `[FR, LAY, O, I, PB]`.

Levels (see ModSr2LayAffineKindRamRelExD): `5 nB, 6 ND, 7 dX, 8 dZ, 9 FT, 10 OT, 11 FS, 12 WT,
13 17^dX, 14 17^dZ, 15 labS, 16 labT, 17 M = NTb·WT`; REL `18 c, 19 k, 20 dk, 21 c1, 22 dx,
23 c2, 24 ltR, 25 c3, 26 lsR, 27 c4, 28 ltD, 29 lsD`.

Also the level bookkeeping `Sr2lake5At f n env` (`env` has length `n` and holds `f j` at `j`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-! ## 1. Level bookkeeping -/

/-- `env` has length `n` and level `j < n` holds `f j`. -/
structure Sr2lake5At (f : ℕ → ℕ) (n : ℕ) (env : List ℕ) : Prop where
  len : env.length = n
  get : ∀ j < n, env.getD j 0 = f j

theorem Sr2lake5At.snoc {f : ℕ → ℕ} {n : ℕ} {env : List ℕ} (h : Sr2lake5At f n env) {x : ℕ}
    (hx : f n = x) : Sr2lake5At f (n + 1) (env ++ [x]) := by
  refine ⟨by simp [h.len], fun j hj => ?_⟩
  rcases Nat.lt_or_ge j n with h1 | h1
  · rw [List.getD_append _ _ _ _ (by rw [h.len]; exact h1)]; exact h.get j h1
  · have : j = n := by omega
    subst this
    rw [← h.len, ← Nat.add_zero env.length, sr2lake5_getD_app]; simp [h.len, hx]

section Defs

variable (K : Sr2lake5K)

/-- The record base `LAY + 28 + 18 β` (`β` at level `lβ`). -/
def sr2lake5eRB (lβ : ℕ) : Sr2lnkrexE := .add (.add (.v 1) (.c 28)) (.mul (.c 18) (.v lβ))

/-! ## 2. The fixed branch (env length 30) -/

/-- Fixed branch, part C (levels `44 … 50`): the donor's slot, orientation, section and index. -/
def sr2lake5eFixC : Sr2lnkrexE :=
  .lett (.add (.add (sr2lake5eH 14) (.mul (.v 29) (sr2lake5eH 20))) (sr2lake5eR 31 16))
  (.lett (sr2lake5eDig 0 6 (.v 44))
  (.lett (.tab (sr2lake5tPE K true) (sr2lake5eTI K 32 (.add (.mul (.v 45) (.c K.Wb)) (.v 38))))
  (.lett (sr2lake5eDig 0 6 (.add (.add (.v 44) (.c 1)) (.v 38)))
  (.lett (.tab (sr2lake5tAI K) (.add (.mul (.v 47) (.c 17)) (.v 43)))
  (.lett (.tab (sr2lake5tSR K true) (sr2lake5eTI K 32 (.add (.mul (.v 46) (.c 17)) (.v 48))))
  (.lett (.tab (sr2lake5tLX K true) (sr2lake5eTI K 32 (.add (.mul (.v 46) (.c 17)) (.v 48))))
  (.eq (.v 49) (.c 1) (.add (.add (.v 12) (sr2lake5eR 31 12)) (.v 50))
    (.add (sr2lake5eR 31 14) (.v 50)))))))))

/-- Fixed branch, part B (levels `36 … 43`): the receiver's frame and the shifted value `cv`. -/
def sr2lake5eFixB : Sr2lnkrexE :=
  .lett (.add (.add (sr2lake5eH 14) (.mul (.v 26) (sr2lake5eH 20))) (sr2lake5eR 31 16))
  (.lett (sr2lake5eDig 0 6 (.v 36))
  (.lett (.tab (sr2lake5tPI K true) (sr2lake5eTI K 32 (.add (.mul (.v 37) (.c K.Wb)) (.v 34))))
  (.lett (sr2lake5eDig 0 6 (.add (.add (.v 36) (.c 1)) (.v 38)))
  (.lett (.tab (sr2lake5tAF K) (.add (.mul (.v 39) (.c 17)) (.v 35)))
  (.lett (.add (sr2lake5eR 31 1) (.v 38))
  (.lett (sr2lake5eES 42 41 22)
  (.lett (sr2lake5eMod 43 (.add (.v 40) (.mul (.c 16) (.v 42))) (.c 17))
    (sr2lake5eFixC K))))))))

/-- **The fixed branch** (levels `30 … 35`: block, record base, type, local position). -/
def sr2lake5eFix : Sr2lnkrexE :=
  .lett (sr2lake5eFind 30 19 14)
  (.lett (sr2lake5eRB 30)
  (.lett (sr2lake5eR 31 0)
  (.lett (.sub (.v 19) (sr2lake5eR 31 14))
  (.lett (.tab (sr2lake5tLP K true) (sr2lake5eTI K 32 (.v 33)))
  (.lett (.tab (sr2lake5tLI K true) (sr2lake5eTI K 32 (.v 33)))
    (sr2lake5eFixB K))))))

/-! ## 3. The omitted branch (env length 30) -/

/-- Omitted branch, part D (levels `49 … 55`). -/
def sr2lake5eOmiD : Sr2lnkrexE :=
  .lett (.add (.add (sr2lake5eH 15) (sr2lake5eR 32 17))
      (.mul (.v 38) (.add (.c 1) (sr2lake5eC K 33 1))))
  (.lett (sr2lake5eDig 0 6 (.v 49))
  (.lett (.tab (sr2lake5tPE K false) (sr2lake5eTI K 33 (.add (.mul (.v 50) (.c K.Wb)) (.v 41))))
  (.lett (sr2lake5eDig 0 6 (.add (.add (.v 49) (.c 1)) (.v 41)))
  (.lett (.tab (sr2lake5tAI K) (.add (.mul (.v 52) (.c 17)) (.v 48)))
  (.lett (.tab (sr2lake5tSR K false) (sr2lake5eTI K 33 (.add (.mul (.v 51) (.c 17)) (.v 53))))
  (.lett (.tab (sr2lake5tLX K false) (sr2lake5eTI K 33 (.add (.mul (.v 51) (.c 17)) (.v 53))))
  (.eq (.v 54) (.c 1) (.add (.add (.add (.v 12) (.v 11)) (sr2lake5eR 32 13)) (.v 55))
    (.add (.add (.v 9) (sr2lake5eR 32 15)) (.v 55)))))))))

/-- Omitted branch, part C (levels `44 … 48`): the visible offsets and the hidden shift. -/
def sr2lake5eOmiC : Sr2lnkrexE :=
  .lett (sr2lake5eVis K 44 26 24 32 33 41)
  (.lett (sr2lake5eOH K 45 22 20 32 33 41)
  (.lett (sr2lake5eMod 46 (.add (.add (.v 43) (.mul (.c 16) (.v 44))) (.mul (.c 16) (.v 45)))
      (.c 17))
  (.lett (sr2lake5eVis K 47 29 28 32 33 41)
  (.lett (sr2lake5eMod 48 (.add (.v 46) (.v 47)) (.c 17))
    (sr2lake5eOmiD K)))))

/-- Omitted branch, part B (levels `37 … 43`): local keys, the receiver's frame and `u`. -/
def sr2lake5eOmiB : Sr2lnkrexE :=
  .lett (sr2lake5eKap K 37 26 24 32 33)
  (.lett (sr2lake5eKap K 38 29 28 32 33)
  (.lett (.add (.add (sr2lake5eH 15) (sr2lake5eR 32 17))
      (.mul (.v 37) (.add (.c 1) (sr2lake5eC K 33 1))))
  (.lett (sr2lake5eDig 0 6 (.v 39))
  (.lett (.tab (sr2lake5tPI K false) (sr2lake5eTI K 33 (.add (.mul (.v 40) (.c K.Wb)) (.v 35))))
  (.lett (sr2lake5eDig 0 6 (.add (.add (.v 39) (.c 1)) (.v 41)))
  (.lett (.tab (sr2lake5tAF K) (.add (.mul (.v 42) (.c 17)) (.v 36)))
    (sr2lake5eOmiC K)))))))

/-- **The omitted branch** (levels `30 … 36`: `k − FT`, block, record base, type, local
position). -/
def sr2lake5eOmi : Sr2lnkrexE :=
  .lett (.sub (.v 19) (.v 9))
  (.lett (sr2lake5eFind 31 30 15)
  (.lett (sr2lake5eRB 31)
  (.lett (sr2lake5eR 32 0)
  (.lett (.sub (.v 30) (sr2lake5eR 32 15))
  (.lett (.tab (sr2lake5tLP K false) (sr2lake5eTI K 33 (.v 34)))
  (.lett (.tab (sr2lake5tLI K false) (sr2lake5eTI K 33 (.v 34)))
    (sr2lake5eOmiB K)))))))

/-! ## 4. Block types, decode, top -/

/-- **The block-type row** (env length 18): `blkTy` of the block of target `I − M`. -/
def sr2lake5eGT : Sr2lnkrexE :=
  .lett (.sub (.v 3) (.v 17))
  (.lt (.v 18) (.v 9)
    (.lett (sr2lake5eFind 19 18 14) (.ld (sr2lake5eRB 19)))
    (.lett (.sub (.v 18) (.v 9)) (.lett (sr2lake5eFind 20 19 15) (.ld (sr2lake5eRB 20)))))

/-- **The REL row** (env length 18): decode `I = c·WT + k` and the base tuple of `c`. -/
def sr2lake5eRel : Sr2lnkrexE :=
  .lett (sr2lake5eDiv 18 (.v 3) (.v 12))
  (.lett (sr2lake5eMod 19 (.v 3) (.v 12))
  (.lett (sr2lake5eMod 20 (.v 18) (.v 14))
  (.lett (sr2lake5eDiv 21 (.v 18) (.v 14))
  (.lett (sr2lake5eMod 22 (.v 21) (.v 13))
  (.lett (sr2lake5eDiv 23 (.v 21) (.v 13))
  (.lett (sr2lake5eMod 24 (.v 23) (.v 16))
  (.lett (sr2lake5eDiv 25 (.v 23) (.v 16))
  (.lett (sr2lake5eMod 26 (.v 25) (.v 15))
  (.lett (sr2lake5eDiv 27 (.v 25) (.v 15))
  (.lett (sr2lake5eMod 28 (.v 27) (.v 16))
  (.lett (sr2lake5eDiv 29 (.v 27) (.v 16))
    (.lt (.v 19) (.v 9) (sr2lake5eFix K) (sr2lake5eOmi K)))))))))))))

/-- **The entry expression** at the arguments `[FR, LAY, O, I, PB]`. -/
def sr2lake5eEnt : Sr2lnkrexE :=
  .lett (sr2lake5eH 0)
  (.lett (sr2lake5eH 16)
  (.lett (sr2lake5eH 1)
  (.lett (sr2lake5eH 2)
  (.lett (sr2lake5eH 26)
  (.lett (sr2lake5eH 25)
  (.lett (sr2lake5eH 23)
  (.lett (.add (.v 9) (.v 10))
  (.lett (sr2lake5eP17 (.v 7))
  (.lett (sr2lake5eP17 (.v 8))
  (.lett (sr2lake5eH 18)
  (.lett (sr2lake5eH 19)
  (.lett (.mul (.mul (.mul (.mul (.mul (.mul (.v 15) (.v 16)) (.v 15)) (.v 16)) (.v 13)) (.v 14))
      (.v 12))
    (.lt (.v 3) (.v 17) (sr2lake5eRel K) sr2lake5eGT)))))))))))))

end Defs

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
# W16(a) affine kind RAM, REL: helpers for the branches (`ModSr2LayAffineKindRamRelVj`)

Prefix `sr2lake5`. Level bookkeeping (`Sr2lake5At.ext`, reads `rdY`/`rdK`/`rdP`, `At.bs`,
`At.lv`), the base-level facts `Sr2lake5FB`, per-type and global table rules (`tbT`, `tbG`), the
stride bounds and the frame bounds (`sr2lake5_FFix_le`, `sr2lake5_OFix_le`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- Extend the intended values above level `n` by a list. -/
def sr2lake5Ext (f : ℕ → ℕ) (n : ℕ) (L : List ℕ) (j : ℕ) : ℕ := if j < n then f j else L.getD (j - n) 0

theorem Sr2lake5At.ext {f : ℕ → ℕ} {n : ℕ} {env : List ℕ} (h : Sr2lake5At f n env) (L : List ℕ) :
    Sr2lake5At (sr2lake5Ext f n L) n env :=
  ⟨h.len, fun j hj => by rw [h.get j hj]; unfold sr2lake5Ext; rw [if_pos hj]⟩

theorem sr2lake5_ext_lo {f : ℕ → ℕ} {n : ℕ} {L : List ℕ} {j : ℕ} (hj : j < n) :
    sr2lake5Ext f n L j = f j := by unfold sr2lake5Ext; rw [if_pos hj]

theorem sr2lake5_ext_hi {f : ℕ → ℕ} {n : ℕ} {L : List ℕ} (i : ℕ) :
    sr2lake5Ext f n L (n + i) = L.getD i 0 := by
  unfold sr2lake5Ext; rw [if_neg (by omega)]; congr 1; omega

/-- The base levels: `FR, LAY` at `0, 1`; `nB, ND` at `5, 6`; `FT, FS, WT` at `9, 11, 12`. -/
structure Sr2lake5FB (lay : Sr2lakLay) (FR LAY : ℕ) (f : ℕ → ℕ) : Prop where
  f0 : f 0 = FR
  f1 : f 1 = LAY
  f5 : f 5 = lay.nB
  f6 : f 6 = sr2lagND lay
  f9 : f 9 = lay.FT
  f11 : f 11 = lay.FS
  f12 : f 12 = sr2lake4WT lay

theorem Sr2lake5FB.ext {lay : Sr2lakLay} {FR LAY : ℕ} {f : ℕ → ℕ} (h : Sr2lake5FB lay FR LAY f)
    {n : ℕ} (hn : 13 ≤ n) (L : List ℕ) : Sr2lake5FB lay FR LAY (sr2lake5Ext f n L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [sr2lake5_ext_lo (by omega)]
  exacts [h.f0, h.f1, h.f5, h.f6, h.f9, h.f11, h.f12]

theorem Sr2lake5At.bs {lay : Sr2lakLay} {FR LAY : ℕ} {f : ℕ → ℕ} {n : ℕ} {env : List ℕ}
    (h : Sr2lake5At f n env) (fb : Sr2lake5FB lay FR LAY f) (hn : 7 ≤ n) :
    Sr2lake5Bs lay FR LAY env :=
  ⟨by rw [h.len]; exact hn, by rw [h.get 0 (by omega), fb.f0], by rw [h.get 1 (by omega), fb.f1],
    by rw [h.get 6 (by omega), fb.f6]⟩

theorem Sr2lake5At.lv {lay : Sr2lakLay} {LAY : ℕ} {f : ℕ → ℕ} {n : ℕ} {env : List ℕ}
    (h : Sr2lake5At f n env) {lr lt β : ℕ} (hβ : β < lay.nB) (hr : lr < n)
    (hrv : f lr = LAY + 28 + 18 * β) (ht : lt < n) (htv : f lt = lay.blkTy β) :
    Sr2lake5Lv lay LAY env lr lt β :=
  ⟨hβ, by rw [h.len]; exact hr, by rw [h.get lr hr, hrv], by rw [h.len]; exact ht,
    by rw [h.get lt ht, htv]⟩

/-- The frame of `ls` at block `β` lies below `OffOF`. -/
theorem sr2lake5_FFix_le (lay : Sr2lakLay) {ls β : ℕ} (hβ : β < lay.nB) (hls : ls < lay.labS) :
    sr2lagFFix lay ls β + sr2lagFW lay β ≤ sr2lagOffOF lay := by
  have h1 : ∑ i ∈ range β, sr2lagFW lay i + sr2lagFW lay β ≤ sr2lagFFW lay := by
    rw [← Finset.sum_range_succ]; unfold sr2lagFFW
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hβ)
  have h2 : (ls + 1) * sr2lagFFW lay ≤ lay.labS * sr2lagFFW lay := Nat.mul_le_mul_right _ hls
  rw [Nat.add_mul] at h2
  unfold sr2lagFFix sr2lagOffOF
  omega

/-- The omitted frame of key `κ` at block `β` lies below `ND`. -/
theorem sr2lake5_OFix_le (lay : Sr2lakLay) {β κ : ℕ} (hβ : β < lay.nB)
    (hκ : κ < 2 ^ ((lay.ty β).ap + (lay.ty β).tp)) :
    sr2lagOFix lay β κ + sr2lagOW lay β ≤ sr2lagND lay := by
  have h1 : sr2lagOFoff lay β + 2 ^ ((lay.ty β).ap + (lay.ty β).tp) * sr2lagOW lay β ≤
      sr2lagOFoff lay lay.nB := by
    have e : sr2lagOFoff lay β + 2 ^ ((lay.ty β).ap + (lay.ty β).tp) * sr2lagOW lay β =
        sr2lagOFoff lay (β + 1) := by unfold sr2lagOFoff; rw [Finset.sum_range_succ]
    rw [e]; unfold sr2lagOFoff
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hβ)
  have h2 : (κ + 1) * sr2lagOW lay β ≤ 2 ^ ((lay.ty β).ap + (lay.ty β).tp) * sr2lagOW lay β :=
    Nat.mul_le_mul_right _ hκ
  rw [Nat.add_mul] at h2
  unfold sr2lagOFix sr2lagND
  omega

theorem sr2lake5_tab_le {K : Sr2lake5K} {l : List ℕ} (hl : l ∈ sr2lake5Tabs K) (x : ℕ) :
    l.getD x 0 ≤ sr2lake5TL K := by
  rcases Nat.lt_or_ge x l.length with h | h
  · rw [List.getD_eq_getElem _ _ h]; exact (sr2lake5_TL K hl).1 _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]; exact Nat.zero_le _

theorem Sr2lake5LK.Rc1 {lay : Sr2lakLay} {K : Sr2lake5K} (lk : Sr2lake5LK lay K) : 1 ≤ K.Rc :=
  le_trans (Nat.one_le_iff_ne_zero.2 (by unfold sr2lagRad; positivity)) lk.rad

theorem sr2lake5_St {lay : Sr2lakLay} {K : Sr2lake5K} {Y : ℕ} (sy : Sr2lake5Sy lay K Y)
    (lk : Sr2lake5LK lay K) : K.Rc * K.Wb ≤ K.St ∧ 17 * K.Wb ≤ K.St ∧ K.Wb * K.Wb ≤ K.St := by
  have hR := lk.Rc1
  have hW := sy.Wb1
  unfold Sr2lake5K.St
  refine ⟨?_, ?_, ?_⟩
  · calc K.Rc * K.Wb = 1 * K.Rc * K.Wb * 1 := by ring
      _ ≤ 17 * K.Rc * K.Wb * K.Wb := by gcongr <;> omega
  · calc 17 * K.Wb = 17 * 1 * K.Wb * 1 := by ring
      _ ≤ 17 * K.Rc * K.Wb * K.Wb := by gcongr
  · calc K.Wb * K.Wb = 1 * 1 * K.Wb * K.Wb := by ring
      _ ≤ 17 * K.Rc * K.Wb * K.Wb := by gcongr <;> omega

theorem sr2lake5_tAF_len (K : Sr2lake5K) : (sr2lake5tAF K).length = 17 * K.Rc := by
  simp [sr2lake5tAF, sr2lake5GTb]

theorem sr2lake5_RcY {lay : Sr2lakLay} {K : Sr2lake5K} {Y : ℕ} (sy : Sr2lake5Sy lay K Y) :
    17 * K.Rc ≤ Y := by
  have := (sr2lake5_TL K (l := sr2lake5tAF K) (by simp [sr2lake5Tabs])).2
  rw [sr2lake5_tAF_len] at this; exact this.trans sy.TL

namespace Sr2lake5G

variable {L Y : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {lay : Sr2lakLay} {φ : Sr2lakDig lay} {FR LAY : ℕ} {K : Sr2lake5K} {lr lt β : ℕ}

theorem rdY (cx : Sr2lake5Cx L (4 * Y) W) {f : ℕ → ℕ} {n j y : ℕ} (a : Sr2lake5At f n env)
    (hj : j < n) (hy : f j = y) (h : y < 2 ^ Y) : Sr2lake5G L W S PB D ν (.v j) env y :=
  vY cx (by rw [a.len]; exact hj) (by rw [a.get j hj, hy]) h

theorem rdK (cx : Sr2lake5Cx L (4 * Y) W) {f : ℕ → ℕ} {n j y : ℕ} (a : Sr2lake5At f n env)
    (hj : j < n) (hy : f j = y) (h : y < 2 ^ (4 * Y)) : Sr2lake5G L W S PB D ν (.v j) env y :=
  vat (by rw [a.len]; exact hj) (by rw [a.get j hj, hy]) (cx.le h)

theorem rdP (hm : Sr2lake5M lay φ S PB W ν FR LAY) {f : ℕ → ℕ} {n j y : ℕ}
    (a : Sr2lake5At f n env) (hj : j < n) (hy : f j = y) (h : y < PB) :
    Sr2lake5G L W S PB D ν (.v j) env y :=
  vat (by rw [a.len]; exact hj) (by rw [a.get j hj, hy]) (addr hm h)

/-- **A per-type table** at the block type. -/
theorem tbT (cx : Sr2lake5Cx L (4 * Y) W) (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K)
    (lv : Sr2lake5Lv lay LAY env lr lt β) (g : Sr2lakTy → ℕ → ℕ)
    (hl : sr2lake5TT K g ∈ sr2lake5Tabs K) {r : Sr2lnkrexE} {rv : ℕ}
    (hr : Sr2lake5G L W S PB D ν r env rv) (hrv : rv < K.St) :
    Sr2lake5G L W S PB D ν (.tab (sr2lake5TT K g) (sr2lake5eTI K lt r)) env (g (lay.ty β) rv) := by
  have hT := lk.bt β lv.hβ
  have := tb cx sy hl (ti cx sy lv.ltL lv.ltv hT hr hrv)
  rwa [sr2lake5_TT K g hT hrv, ← lk.ty β lv.hβ] at this

/-- **A global table.** -/
theorem tbG (cx : Sr2lake5Cx L (4 * Y) W) (sy : Sr2lake5Sy lay K Y) {n : ℕ} (g : ℕ → ℕ)
    (hl : sr2lake5GTb n g ∈ sr2lake5Tabs K) {r : Sr2lnkrexE} {rv : ℕ}
    (hr : Sr2lake5G L W S PB D ν r env rv) (hrv : rv < n) :
    Sr2lake5G L W S PB D ν (.tab (sr2lake5GTb n g) r) env (g rv) := by
  have := tb cx sy hl hr
  rwa [sr2lake5_GTb g hrv] at this

end Sr2lake5G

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
# W16(a) affine kind RAM, REL: the fixed branch, part C (`ModSr2LayAffineKindRamRelVk`)

Prefix `sr2lake5`. Table-function identities (`sr2lake5_gPE_t` …) and the rule `fixC` for
`sr2lake5eFixC` (levels `44 … 50`): value `sr2lake5FxC lay φ lsD β q cv`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

section G

variable {Wb : ℕ} {τ : Sr2lakTy} {d q x : ℕ}

theorem sr2lake5_dm (hq : q < Wb) : (d * Wb + q) / Wb = d ∧ (d * Wb + q) % Wb = q := by
  have hW : 0 < Wb := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hq, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]

theorem sr2lake5_gPE_t (hq : q < Wb) : sr2lake5gPE Wb true τ (d * Wb + q) = sr2lagPerm τ.nF d q := by
  unfold sr2lake5gPE; rw [(sr2lake5_dm hq).1, (sr2lake5_dm hq).2]; rfl
theorem sr2lake5_gPE_f (hq : q < Wb) : sr2lake5gPE Wb false τ (d * Wb + q) = sr2lagPerm τ.nO d q := by
  unfold sr2lake5gPE; rw [(sr2lake5_dm hq).1, (sr2lake5_dm hq).2]; rfl
theorem sr2lake5_gPI_t (hq : q < Wb) :
    sr2lake5gPI Wb true τ (d * Wb + q) = sr2lagPermInv τ.nF d q := by
  unfold sr2lake5gPI; rw [(sr2lake5_dm hq).1, (sr2lake5_dm hq).2]; rfl
theorem sr2lake5_gPI_f (hq : q < Wb) :
    sr2lake5gPI Wb false τ (d * Wb + q) = sr2lagPermInv τ.nO d q := by
  unfold sr2lake5gPI; rw [(sr2lake5_dm hq).1, (sr2lake5_dm hq).2]; rfl

theorem sr2lake5_gAI_eq (hx : x < 17) :
    sr2lake5gAI (d * 17 + x) = (sr2lagAffInv (sr2lagAff d) ((x : ℕ) : ZMod 17)).val := by
  unfold sr2lake5gAI; rw [(sr2lake5_dm (Wb := 17) hx).1, (sr2lake5_dm (Wb := 17) hx).2]
theorem sr2lake5_gAF_eq (hx : x < 17) :
    sr2lake5gAF (d * 17 + x) = (srAff17Apply (sr2lagAff d) ((x : ℕ) : ZMod 17)).val := by
  unfold sr2lake5gAF; rw [(sr2lake5_dm (Wb := 17) hx).1, (sr2lake5_dm (Wb := 17) hx).2]

end G

theorem sr2lake5_gT_le {lay : Sr2lakLay} {K : Sr2lake5K} (lk : Sr2lake5LK lay K) {β : ℕ}
    (hβ : β < lay.nB) {g : Sr2lakTy → ℕ → ℕ} (hl : sr2lake5TT K g ∈ sr2lake5Tabs K) {r : ℕ}
    (hr : r < K.St) : g (lay.ty β) r ≤ sr2lake5TL K := by
  have := sr2lake5_tab_le hl ((lay.blkTy β) * K.St + r)
  rwa [sr2lake5_TT K g (lk.bt β hβ) hr, ← lk.ty β hβ] at this

theorem sr2lake5_4Y {Y : ℕ} (hY : 10 ≤ Y) : 4 * Y < 2 ^ Y := by
  induction Y, hY using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

/-- The value of the fixed branch, part C. -/
def sr2lake5FxC (lay : Sr2lakLay) (φ : Sr2lakDig lay) (lsD β q cv : ℕ) : ℕ :=
  if sr2lake5gSR true (lay.ty β) (sr2lagPerm (lay.ty β).nF (sr2lagD φ (sr2lagFFix lay lsD β)) q * 17 +
      (sr2lagAffInv (sr2lagAff (sr2lagD φ (sr2lagFFix lay lsD β + 1 + q))) ((cv : ℕ) : ZMod 17)).val)
      = 1 then
    sr2lake4WT lay + lay.off (·.fS) β + sr2lake5gLX true (lay.ty β)
      (sr2lagPerm (lay.ty β).nF (sr2lagD φ (sr2lagFFix lay lsD β)) q * 17 +
      (sr2lagAffInv (sr2lagAff (sr2lagD φ (sr2lagFFix lay lsD β + 1 + q))) ((cv : ℕ) : ZMod 17)).val)
  else lay.off (·.fT) β + sr2lake5gLX true (lay.ty β)
      (sr2lagPerm (lay.ty β).nF (sr2lagD φ (sr2lagFFix lay lsD β)) q * 17 +
      (sr2lagAffInv (sr2lagAff (sr2lagD φ (sr2lagFFix lay lsD β + 1 + q))) ((cv : ℕ) : ZMod 17)).val)

namespace Sr2lake5G

variable {L Y : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {lay : Sr2lakLay} {φ : Sr2lakDig lay} {FR LAY : ℕ} {K : Sr2lake5K}

set_option maxHeartbeats 1000000 in
/-- **The fixed branch, part C.** -/
theorem fixC (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K) (hY : 10 ≤ Y) {f : ℕ → ℕ}
    (fb : Sr2lake5FB lay FR LAY f) {lsD β q cv : ℕ} (a : Sr2lake5At f 44 env) (hβ : β < lay.nB)
    (h29 : f 29 = lsD) (hls : lsD < lay.labS) (h31 : f 31 = LAY + 28 + 18 * β)
    (h32 : f 32 = lay.blkTy β) (h38 : f 38 = q) (hq : q < (lay.ty β).nF) (h43 : f 43 = cv)
    (hcv : cv < 17) :
    Sr2lake5G L W S PB D ν (sr2lake5eFixC K) env (sr2lake5FxC lay φ lsD β q cv) := by
  have hsz := sy.sz
  unfold sr2lakqSz at hsz
  have hND := sy.ND
  have hrad := sy.radY lk
  have hRc := lk.rad
  have hRcY := sr2lake5_RcY sy
  obtain ⟨hSt1, hSt2, hSt3⟩ := sr2lake5_St sy lk
  have hWY := sy.WbY lk hβ
  have hT := lk.bt β hβ
  have hStY := sy.StY hT
  have hTL := sy.TL
  have hnF : (lay.ty β).nF ≤ K.Wb := by have := lk.nF _ hT; rwa [← lk.ty β hβ] at this
  have hFF := sr2lake5_FFix_le lay hβ hls
  have hFW : sr2lagFW lay β = 1 + (lay.ty β).nF := rfl
  have hOF : sr2lagOffOF lay ≤ sr2lagND lay := by unfold sr2lagND; omega
  have hWT' : sr2lake4WT lay < 2 ^ Y := by
    have := sr2lake5_4Y hY; have := sy.FT; have := sy.OT; unfold sr2lake4WT; omega
  have hfS := sr2lake5_ty_le lay (·.fS) hβ
  have hfT := sr2lake5_ty_le lay (·.fT) hβ
  try simp only at hfS hfT
  have eFS : lay.tot (·.fS) = lay.FS := rfl
  have eFT : lay.tot (·.fT) = lay.FT := rfl
  rw [eFS] at hfS; rw [eFT] at hfT
  have hfS' : lay.off (·.fS) β ≤ Y :=
    le_trans (le_trans (Nat.le_add_right _ _) (sr2lake5_ty_le lay (·.fS) hβ)) sy.FS
  have hfT' : lay.off (·.fT) β ≤ Y :=
    le_trans (le_trans (Nat.le_add_right _ _) (sr2lake5_ty_le lay (·.fT) hβ)) sy.FT
  have hlab := sy.labS
  have hlsY : lsD < 2 ^ Y := by
    have : lay.labS ≤ lay.labS * lay.labT * 17 ^ lay.dX := (sr2lake5_lab_parts lay).2.2.2.1
    omega
  -- the values
  obtain ⟨FD, eFD⟩ : ∃ x, x = sr2lagFFix lay lsD β := ⟨_, rfl⟩
  obtain ⟨dD, edD⟩ : ∃ x, x = sr2lagD φ FD := ⟨_, rfl⟩
  obtain ⟨p', ep'⟩ : ∃ x, x = sr2lagPerm (lay.ty β).nF dD q := ⟨_, rfl⟩
  obtain ⟨oD, eoD⟩ : ∃ x, x = sr2lagD φ (FD + 1 + q) := ⟨_, rfl⟩
  obtain ⟨i', ei'⟩ : ∃ x, x = (sr2lagAffInv (sr2lagAff oD) ((cv : ℕ) : ZMod 17)).val := ⟨_, rfl⟩
  obtain ⟨sr, esr⟩ : ∃ x, x = sr2lake5gSR true (lay.ty β) (p' * 17 + i') := ⟨_, rfl⟩
  obtain ⟨lx, elx⟩ : ∃ x, x = sr2lake5gLX true (lay.ty β) (p' * 17 + i') := ⟨_, rfl⟩
  have hV : sr2lake5FxC lay φ lsD β q cv =
      if sr = 1 then sr2lake4WT lay + lay.off (·.fS) β + lx else lay.off (·.fT) β + lx := by
    rw [esr, elx, ei', eoD, ep', edD, eFD]; rfl
  have hFDl : FD + 1 + q < sr2lagND lay := by rw [eFD]; omega
  have hdD : dD < sr2lagRad lay := edD ▸ sr2lake5_D_lt φ FD
  have hoD : oD < sr2lagRad lay := eoD ▸ sr2lake5_D_lt φ _
  have hp' : p' < (lay.ty β).nF := ep' ▸ sr2lalb_perm_lt hq
  have hi' : i' < 17 := ei' ▸ ZMod.val_lt _
  have hpi : p' * 17 + i' < K.St := by
    have : p' * 17 + i' < (p' + 1) * 17 := by rw [Nat.add_mul]; omega
    have : (p' + 1) * 17 ≤ K.Wb * 17 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hsr : sr ≤ sr2lake5TL K := esr ▸ sr2lake5_gT_le lk hβ
    (show sr2lake5tSR K true ∈ sr2lake5Tabs K by simp [sr2lake5Tabs]) hpi
  have hlx : lx ≤ sr2lake5TL K := elx ▸ sr2lake5_gT_le lk hβ
    (show sr2lake5tLX K true ∈ sr2lake5Tabs K by simp [sr2lake5Tabs]) hpi
  have hdq : dD * K.Wb + q < K.St := by
    have : dD * K.Wb + q < (dD + 1) * K.Wb := by rw [Nat.add_mul]; omega
    have : (dD + 1) * K.Wb ≤ K.Rc * K.Wb := Nat.mul_le_mul_right _ (by omega)
    omega
  have hoc : oD * 17 + cv < 17 * K.Rc := by
    have : oD * 17 + cv < (oD + 1) * 17 := by rw [Nat.add_mul]; omega
    have : (oD + 1) * 17 ≤ K.Rc * 17 := Nat.mul_le_mul_right _ (by omega)
    omega
  -- the levels
  obtain ⟨F, eF⟩ : ∃ F, F = sr2lake5Ext f 44 [FD, dD, p', oD, i', sr, lx] := ⟨_, rfl⟩
  have a0 : Sr2lake5At F 44 env := eF ▸ a.ext _
  have fbF : Sr2lake5FB lay FR LAY F := eF ▸ fb.ext (by norm_num) _
  have Flo : ∀ j, j < 44 → F j = f j := fun j hj => by rw [eF, sr2lake5_ext_lo hj]
  have F29 : F 29 = lsD := by rw [Flo 29 (by norm_num), h29]
  have F31 : F 31 = LAY + 28 + 18 * β := by rw [Flo 31 (by norm_num), h31]
  have F32 : F 32 = lay.blkTy β := by rw [Flo 32 (by norm_num), h32]
  have F38 : F 38 = q := by rw [Flo 38 (by norm_num), h38]
  have F43 : F 43 = cv := by rw [Flo 43 (by norm_num), h43]
  have hrW : ((sr2lagRad lay : ℕ) : ℤ) ≤ W := cx.le (sr2lake5_pow4 (sy.lt (by omega)))
  unfold sr2lake5eFixC
  rw [hV]
  -- 44: the donor frame
  have A44 : Sr2lake5G L W S PB D ν
      (.add (.add (sr2lake5eH 14) (.mul (.v 29) (sr2lake5eH 20))) (sr2lake5eR 31 16)) env FD := by
    have bs := a0.bs fbF (by norm_num)
    have lv := a0.lv hβ (by norm_num) F31 (by norm_num) F32
    have hFFW : sr2lagFFW lay < 2 ^ Y := by
      have : 1 * sr2lagFFW lay ≤ lay.labS * sr2lagFFW lay :=
        Nat.mul_le_mul_right _ (sr2lalb_labS_pos lay)
      unfold sr2lagOffOF at hOF; omega
    have hm1 : lsD * sr2lagFFW lay < 2 ^ Y := by
      rw [eFD] at hFDl; unfold sr2lagFFix at hFDl; omega
    rw [eFD]; unfold sr2lagFFix
    exact addY cx (addY cx (hdr cx hm bs (e := 14) (x := sr2lagOffFF lay) (by norm_num) rfl
        (by unfold sr2lagOffOF at hOF; omega))
      (mulY cx (rdY cx a0 (by norm_num) F29 hlsY) (hdr cx hm bs (e := 20) (x := sr2lagFFW lay)
        (by norm_num) rfl hFFW) hlsY hFFW) (by unfold sr2lagOffOF at hOF; omega) hm1)
      (recB cx hm lv (e := 16) (x := ∑ i ∈ range β, sr2lagFW lay i) (by norm_num) rfl
        (by rw [eFD] at hFDl; unfold sr2lagFFix at hFDl; omega))
      (by rw [eFD] at hFDl; unfold sr2lagFFix at hFDl; omega)
      (by rw [eFD] at hFDl; unfold sr2lagFFix at hFDl; omega)
  refine lett A44 ?_
  have a1 := a0.snoc (x := FD) (by rw [eF]; try rfl)
  -- 45: its permutation digit
  have bs1 := a1.bs fbF (by norm_num)
  refine lett (edD ▸ eDig (lF := 0) (lN := 6) hm (by have := bs1.len; omega) bs1.fr
    (by have := bs1.len; omega) bs1.nd (rdY cx a1 (j := 44) (by norm_num) (by rw [eF]; try rfl)
      (by omega)) hrW) ?_
  have a2 := a1.snoc (x := dD) (by rw [eF]; try rfl)
  -- 46: the donor slot
  have lv2 := a2.lv hβ (by norm_num) F31 (by norm_num) F32
  have B46 := tbT (S := S) (PB := PB) (D := D) (ν := ν) cx sy lk lv2 (sr2lake5gPE K.Wb true)
    (show sr2lake5tPE K true ∈ sr2lake5Tabs K by simp [sr2lake5Tabs])
    (addY cx (mulY cx (rdY cx a2 (j := 45) (by norm_num) (by rw [eF]; try rfl) (sy.lt (by omega)))
      (cY cx (sy.lt hWY)) (sy.lt (by omega)) (sy.lt hWY))
      (rdY cx a2 (j := 38) (by norm_num) (by rw [Flo 38 (by norm_num), h38]) (sy.lt (by omega)))
      (sy.lt (by omega)) (sy.lt (by omega))) hdq
  rw [sr2lake5_gPE_t (by omega), ← ep'] at B46
  refine lett B46 ?_
  have a3 := a2.snoc (x := p') (by rw [eF]; try rfl)
  -- 47: its orientation digit
  have bs3 := a3.bs fbF (by norm_num)
  refine lett (eoD ▸ eDig (lF := 0) (lN := 6) hm (by have := bs3.len; omega) bs3.fr
    (by have := bs3.len; omega) bs3.nd (addY cx (addY cx (rdY cx a3 (j := 44) (by norm_num)
      (by rw [eF]; try rfl) (by omega)) (cY cx (sy.lt (by omega))) (by omega)
      (sy.lt (by omega))) (rdY cx a3 (j := 38) (by norm_num) F38 (sy.lt (by omega)))
      (by omega) (sy.lt (by omega))) hrW) ?_
  have a4 := a3.snoc (x := oD) (by rw [eF]; try rfl)
  -- 48: the donor bit
  have B48 := tbG (S := S) (PB := PB) (D := D) (ν := ν) (lay := lay) cx sy sr2lake5gAI
    (show sr2lake5tAI K ∈ sr2lake5Tabs K by simp [sr2lake5Tabs])
    (addY cx (mulY cx (rdY cx a4 (j := 47) (by norm_num) (by rw [eF]; try rfl) (sy.lt (by omega)))
      (cY cx (sy.lt (by omega))) (sy.lt (by omega)) (sy.lt (by omega)))
      (rdY cx a4 (j := 43) (by norm_num) F43 (sy.lt (by omega))) (sy.lt (by omega))
      (sy.lt (by omega))) hoc
  rw [sr2lake5_gAI_eq hcv, ← ei'] at B48
  refine lett B48 ?_
  have a5 := a4.snoc (x := i') (by rw [eF]; try rfl)
  -- 49, 50: section and index
  have I5 : ∀ {env' : List ℕ} {n : ℕ}, Sr2lake5At F n env' → 49 ≤ n → n ≤ 50 →
      Sr2lake5G L W S PB D ν (.add (.mul (.v 46) (.c 17)) (.v 48)) env' (p' * 17 + i') :=
    fun {env'} {n} ah h1 h2 => addY cx (mulY cx (rdY cx ah (j := 46) (by omega) (by rw [eF]; try rfl)
      (sy.lt (by omega))) (cY cx (sy.lt (by omega))) (sy.lt (by omega)) (sy.lt (by omega)))
      (rdY cx ah (j := 48) (by omega) (by rw [eF]; try rfl) (sy.lt (by omega))) (sy.lt (by omega))
      (sy.lt (by omega))
  have B49 := tbT (S := S) (PB := PB) (D := D) (ν := ν) cx sy lk
    (a5.lv hβ (by norm_num) F31 (by norm_num) F32) (sr2lake5gSR true)
    (show sr2lake5tSR K true ∈ sr2lake5Tabs K by simp [sr2lake5Tabs]) (I5 a5 le_rfl (by norm_num))
    hpi
  rw [← esr] at B49
  refine lett B49 ?_
  have a6 := a5.snoc (x := sr) (by rw [eF]; try rfl)
  have B50 := tbT (S := S) (PB := PB) (D := D) (ν := ν) cx sy lk
    (a6.lv hβ (by norm_num) F31 (by norm_num) F32) (sr2lake5gLX true)
    (show sr2lake5tLX K true ∈ sr2lake5Tabs K by simp [sr2lake5Tabs]) (I5 a6 (by norm_num) le_rfl)
    hpi
  rw [← elx] at B50
  refine lett B50 ?_
  have a7 := a6.snoc (x := lx) (by rw [eF]; try rfl)
  have lv7 := a7.lv hβ (by norm_num) F31 (by norm_num) F32
  have L7 := rdY (S := S) (PB := PB) (D := D) (ν := ν) cx a7 (j := 50) (y := lx) (by norm_num)
    (by rw [eF]; try rfl) (sy.lt (by omega))
  refine Sr2lake5G.eq (rdY cx a7 (j := 49) (y := sr) (by norm_num) (by rw [eF]; try rfl) (sy.lt (by omega)))
    (cY cx (sy.lt (by omega))) (fun _ => ?_) (fun _ => ?_)
  · exact addY cx (addY cx (rdY cx a7 (j := 12) (by norm_num) fbF.f12 hWT')
      (recB cx hm lv7 (e := 12) (x := lay.off (·.fS) β) (by norm_num) rfl (sy.lt (by omega)))
      hWT' (sy.lt (by omega))) L7
      (by have := sr2lake5_4Y hY; have := sy.FT; have := sy.OT; have := sy.FS; unfold sr2lake4WT; omega)
      (sy.lt (by omega))
  · exact addY cx (recB cx hm lv7 (e := 14) (x := lay.off (·.fT) β) (by norm_num) rfl
      (sy.lt (by omega))) L7 (sy.lt (by omega)) (sy.lt (by omega))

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


@[expose] public section


/-!
# W16(a) affine kind RAM, REL: the omitted branch, part D (`ModSr2LayAffineKindRamRelVn`)

Prefix `sr2lake5`. The key bound `sr2lake5_kap_lt` and the rule `omiD` for `sr2lake5eOmiD`
(levels `49 … 55`): value `sr2lake5OmD lay φ κD β q w`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

theorem sr2lake5_kap_lt (lay : Sr2lakLay) (ls lt β : ℕ) :
    sr2lake5Kap lay ls lt β < 2 ^ ((lay.ty β).ap + (lay.ty β).tp) := by
  unfold sr2lake5Kap
  have h1 := Nat.mod_lt (sr2lake5Hi lay ls / 2 ^ lay.off (·.ap) β) (Nat.two_pow_pos (lay.ty β).ap)
  have h2 := Nat.mod_lt (lt / 2 ^ lay.RT / 2 ^ lay.off (·.tp) β) (Nat.two_pow_pos (lay.ty β).tp)
  rw [pow_add]
  calc _ < (sr2lake5Hi lay ls / 2 ^ lay.off (·.ap) β % 2 ^ (lay.ty β).ap) * 2 ^ (lay.ty β).tp +
        2 ^ (lay.ty β).tp := by omega
    _ = (sr2lake5Hi lay ls / 2 ^ lay.off (·.ap) β % 2 ^ (lay.ty β).ap + 1) * 2 ^ (lay.ty β).tp := by
        ring
    _ ≤ _ := Nat.mul_le_mul_right _ h1

/-- The value of the omitted branch, part D. -/
def sr2lake5OmD (lay : Sr2lakLay) (φ : Sr2lakDig lay) (κD β q w : ℕ) : ℕ :=
  if sr2lake5gSR false (lay.ty β) (sr2lagPerm (lay.ty β).nO (sr2lagD φ (sr2lagOFix lay β κD)) q * 17 +
      (sr2lagAffInv (sr2lagAff (sr2lagD φ (sr2lagOFix lay β κD + 1 + q))) ((w : ℕ) : ZMod 17)).val)
      = 1 then
    sr2lake4WT lay + lay.FS + lay.off (·.oS) β + sr2lake5gLX false (lay.ty β)
      (sr2lagPerm (lay.ty β).nO (sr2lagD φ (sr2lagOFix lay β κD)) q * 17 +
      (sr2lagAffInv (sr2lagAff (sr2lagD φ (sr2lagOFix lay β κD + 1 + q))) ((w : ℕ) : ZMod 17)).val)
  else lay.FT + lay.off (·.oT) β + sr2lake5gLX false (lay.ty β)
      (sr2lagPerm (lay.ty β).nO (sr2lagD φ (sr2lagOFix lay β κD)) q * 17 +
      (sr2lagAffInv (sr2lagAff (sr2lagD φ (sr2lagOFix lay β κD + 1 + q))) ((w : ℕ) : ZMod 17)).val)

namespace Sr2lake5G

variable {L Y : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {lay : Sr2lakLay} {φ : Sr2lakDig lay} {FR LAY : ℕ} {K : Sr2lake5K}

set_option maxHeartbeats 1000000 in
/-- **The omitted branch, part D.** -/
theorem omiD (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K) (hY : 10 ≤ Y) {f : ℕ → ℕ}
    (fb : Sr2lake5FB lay FR LAY f) {κD β q w : ℕ} (a : Sr2lake5At f 49 env) (hβ : β < lay.nB)
    (h32 : f 32 = LAY + 28 + 18 * β) (h33 : f 33 = lay.blkTy β) (h38 : f 38 = κD)
    (hκ : κD < 2 ^ ((lay.ty β).ap + (lay.ty β).tp)) (h41 : f 41 = q) (hq : q < (lay.ty β).nO)
    (h48 : f 48 = w) (hw : w < 17) :
    Sr2lake5G L W S PB D ν (sr2lake5eOmiD K) env (sr2lake5OmD lay φ κD β q w) := by
  have hsz := sy.sz
  unfold sr2lakqSz at hsz
  have hND := sy.ND
  have hrad := sy.radY lk
  have hRc := lk.rad
  have hRcY := sr2lake5_RcY sy
  obtain ⟨hSt1, hSt2, hSt3⟩ := sr2lake5_St sy lk
  have hWY := sy.WbY lk hβ
  have hT := lk.bt β hβ
  have hStY := sy.StY hT
  have hTL := sy.TL
  have hnO : (lay.ty β).nO ≤ K.Wb := by have := lk.nO _ hT; rwa [← lk.ty β hβ] at this
  have hOF := sr2lake5_OFix_le lay hβ hκ
  have hOW : sr2lagOW lay β = 1 + (lay.ty β).nO := rfl
  have hWT' : sr2lake4WT lay < 2 ^ Y := by
    have := sr2lake5_4Y hY; have := sy.FT; have := sy.OT; unfold sr2lake4WT; omega
  have hoS' : lay.off (·.oS) β ≤ Y :=
    le_trans (le_trans (Nat.le_add_right _ _) (sr2lake5_ty_le lay (·.oS) hβ)) sy.OS
  have hoT' : lay.off (·.oT) β ≤ Y :=
    le_trans (le_trans (Nat.le_add_right _ _) (sr2lake5_ty_le lay (·.oT) hβ)) sy.OT
  -- the values
  obtain ⟨OD, eOD⟩ : ∃ x, x = sr2lagOFix lay β κD := ⟨_, rfl⟩
  obtain ⟨dD, edD⟩ : ∃ x, x = sr2lagD φ OD := ⟨_, rfl⟩
  obtain ⟨p', ep'⟩ : ∃ x, x = sr2lagPerm (lay.ty β).nO dD q := ⟨_, rfl⟩
  obtain ⟨oD, eoD⟩ : ∃ x, x = sr2lagD φ (OD + 1 + q) := ⟨_, rfl⟩
  obtain ⟨i', ei'⟩ : ∃ x, x = (sr2lagAffInv (sr2lagAff oD) ((w : ℕ) : ZMod 17)).val := ⟨_, rfl⟩
  obtain ⟨sr, esr⟩ : ∃ x, x = sr2lake5gSR false (lay.ty β) (p' * 17 + i') := ⟨_, rfl⟩
  obtain ⟨lx, elx⟩ : ∃ x, x = sr2lake5gLX false (lay.ty β) (p' * 17 + i') := ⟨_, rfl⟩
  have hV : sr2lake5OmD lay φ κD β q w = if sr = 1 then
      sr2lake4WT lay + lay.FS + lay.off (·.oS) β + lx else lay.FT + lay.off (·.oT) β + lx := by
    rw [esr, elx, ei', eoD, ep', edD, eOD]; rfl
  have hODl : OD + 1 + q < sr2lagND lay := by rw [eOD]; omega
  have hdD : dD < sr2lagRad lay := edD ▸ sr2lake5_D_lt φ OD
  have hoD : oD < sr2lagRad lay := eoD ▸ sr2lake5_D_lt φ _
  have hp' : p' < (lay.ty β).nO := ep' ▸ sr2lalb_perm_lt hq
  have hi' : i' < 17 := ei' ▸ ZMod.val_lt _
  have hpi : p' * 17 + i' < K.St := by
    have : p' * 17 + i' < (p' + 1) * 17 := by rw [Nat.add_mul]; omega
    have : (p' + 1) * 17 ≤ K.Wb * 17 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hsr : sr ≤ sr2lake5TL K := esr ▸ sr2lake5_gT_le lk hβ
    (show sr2lake5tSR K false ∈ sr2lake5Tabs K by simp [sr2lake5Tabs]) hpi
  have hlx : lx ≤ sr2lake5TL K := elx ▸ sr2lake5_gT_le lk hβ
    (show sr2lake5tLX K false ∈ sr2lake5Tabs K by simp [sr2lake5Tabs]) hpi
  have hdq : dD * K.Wb + q < K.St := by
    have : dD * K.Wb + q < (dD + 1) * K.Wb := by rw [Nat.add_mul]; omega
    have : (dD + 1) * K.Wb ≤ K.Rc * K.Wb := Nat.mul_le_mul_right _ (by omega)
    omega
  have hoc : oD * 17 + w < 17 * K.Rc := by
    have : oD * 17 + w < (oD + 1) * 17 := by rw [Nat.add_mul]; omega
    have : (oD + 1) * 17 ≤ K.Rc * 17 := Nat.mul_le_mul_right _ (by omega)
    omega
  -- the levels
  obtain ⟨F, eF⟩ : ∃ F, F = sr2lake5Ext f 49 [OD, dD, p', oD, i', sr, lx] := ⟨_, rfl⟩
  have a0 : Sr2lake5At F 49 env := eF ▸ a.ext _
  have fbF : Sr2lake5FB lay FR LAY F := eF ▸ fb.ext (by norm_num) _
  have Flo : ∀ j, j < 49 → F j = f j := fun j hj => by rw [eF, sr2lake5_ext_lo hj]
  have F32 : F 32 = LAY + 28 + 18 * β := by rw [Flo 32 (by norm_num), h32]
  have F33 : F 33 = lay.blkTy β := by rw [Flo 33 (by norm_num), h33]
  have F38 : F 38 = κD := by rw [Flo 38 (by norm_num), h38]
  have F41 : F 41 = q := by rw [Flo 41 (by norm_num), h41]
  have F48 : F 48 = w := by rw [Flo 48 (by norm_num), h48]
  have hrW : ((sr2lagRad lay : ℕ) : ℤ) ≤ W := cx.le (sr2lake5_pow4 (sy.lt (by omega)))
  unfold sr2lake5eOmiD
  rw [hV]
  -- 49: the donor frame
  have A49 : Sr2lake5G L W S PB D ν (.add (.add (sr2lake5eH 15) (sr2lake5eR 32 17))
      (.mul (.v 38) (.add (.c 1) (sr2lake5eC K 33 1)))) env OD := by
    have bs := a0.bs fbF (by norm_num)
    have lv := a0.lv hβ (by norm_num) F32 (by norm_num) F33
    rw [eOD] at hODl ⊢; unfold sr2lagOFix sr2lagOW at hODl ⊢
    have hm1 : κD * (1 + (lay.ty β).nO) < 2 ^ Y := by omega
    have hκY : κD < 2 ^ Y := by
      have : κD ≤ κD * (1 + (lay.ty β).nO) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    exact addY cx (addY cx (hdr cx hm bs (e := 15) (x := sr2lagOffOF lay) (by norm_num) rfl
        (by omega))
      (recB cx hm lv (e := 17) (x := sr2lagOFoff lay β) (by norm_num) rfl (by omega))
      (by omega) (by omega))
      (mulY cx (rdY cx a0 (by norm_num) F38 hκY) (addY cx (cY cx (sy.lt (by omega)))
        (tyB (f := 1) cx sy lk lv (by norm_num)) (sy.lt (by omega)) (sy.lt (by omega)))
        hκY (sy.lt (by omega))) (by omega) hm1
  refine lett A49 ?_
  have a1 := a0.snoc (x := OD) (by rw [eF]; try rfl)
  -- 50: its permutation digit
  have bs1 := a1.bs fbF (by norm_num)
  refine lett (edD ▸ eDig (lF := 0) (lN := 6) hm (by have := bs1.len; omega) bs1.fr
    (by have := bs1.len; omega) bs1.nd (rdY cx a1 (j := 49) (y := OD) (by norm_num)
      (by rw [eF]; try rfl) (by omega)) hrW) ?_
  have a2 := a1.snoc (x := dD) (by rw [eF]; try rfl)
  -- 51: the donor slot
  have B51 := tbT (S := S) (PB := PB) (D := D) (ν := ν) cx sy lk
    (a2.lv hβ (by norm_num) F32 (by norm_num) F33) (sr2lake5gPE K.Wb false)
    (show sr2lake5tPE K false ∈ sr2lake5Tabs K by simp [sr2lake5Tabs])
    (addY cx (mulY cx (rdY cx a2 (j := 50) (y := dD) (by norm_num) (by rw [eF]; try rfl)
        (sy.lt (by omega))) (cY cx (sy.lt hWY)) (sy.lt (by omega)) (sy.lt hWY))
      (rdY cx a2 (j := 41) (by norm_num) F41 (sy.lt (by omega)))
      (sy.lt (by omega)) (sy.lt (by omega))) hdq
  rw [sr2lake5_gPE_f (by omega), ← ep'] at B51
  refine lett B51 ?_
  have a3 := a2.snoc (x := p') (by rw [eF]; try rfl)
  -- 52: its orientation digit
  have bs3 := a3.bs fbF (by norm_num)
  refine lett (eoD ▸ eDig (lF := 0) (lN := 6) hm (by have := bs3.len; omega) bs3.fr
    (by have := bs3.len; omega) bs3.nd (addY cx (addY cx (rdY cx a3 (j := 49) (y := OD)
      (by norm_num) (by rw [eF]; try rfl) (by omega)) (cY cx (sy.lt (by omega))) (by omega)
      (sy.lt (by omega))) (rdY cx a3 (j := 41) (by norm_num) F41 (sy.lt (by omega)))
      (by omega) (sy.lt (by omega))) hrW) ?_
  have a4 := a3.snoc (x := oD) (by rw [eF]; try rfl)
  -- 53: the donor bit
  have B53 := tbG (S := S) (PB := PB) (D := D) (ν := ν) (lay := lay) cx sy sr2lake5gAI
    (show sr2lake5tAI K ∈ sr2lake5Tabs K by simp [sr2lake5Tabs])
    (addY cx (mulY cx (rdY cx a4 (j := 52) (y := oD) (by norm_num) (by rw [eF]; try rfl)
        (sy.lt (by omega))) (cY cx (sy.lt (by omega))) (sy.lt (by omega)) (sy.lt (by omega)))
      (rdY cx a4 (j := 48) (by norm_num) F48 (sy.lt (by omega))) (sy.lt (by omega))
      (sy.lt (by omega))) hoc
  rw [sr2lake5_gAI_eq hw, ← ei'] at B53
  refine lett B53 ?_
  have a5 := a4.snoc (x := i') (by rw [eF]; try rfl)
  -- 54, 55: section and index
  have I5 : ∀ {env' : List ℕ} {n : ℕ}, Sr2lake5At F n env' → 54 ≤ n → n ≤ 55 →
      Sr2lake5G L W S PB D ν (.add (.mul (.v 51) (.c 17)) (.v 53)) env' (p' * 17 + i') :=
    fun {env'} {n} ah h1 h2 => addY cx (mulY cx (rdY cx ah (j := 51) (y := p') (by omega)
      (by rw [eF]; try rfl) (sy.lt (by omega))) (cY cx (sy.lt (by omega))) (sy.lt (by omega))
      (sy.lt (by omega)))
      (rdY cx ah (j := 53) (y := i') (by omega) (by rw [eF]; try rfl) (sy.lt (by omega)))
      (sy.lt (by omega)) (sy.lt (by omega))
  have B54 := tbT (S := S) (PB := PB) (D := D) (ν := ν) cx sy lk
    (a5.lv hβ (by norm_num) F32 (by norm_num) F33) (sr2lake5gSR false)
    (show sr2lake5tSR K false ∈ sr2lake5Tabs K by simp [sr2lake5Tabs]) (I5 a5 le_rfl (by norm_num))
    hpi
  rw [← esr] at B54
  refine lett B54 ?_
  have a6 := a5.snoc (x := sr) (by rw [eF]; try rfl)
  have B55 := tbT (S := S) (PB := PB) (D := D) (ν := ν) cx sy lk
    (a6.lv hβ (by norm_num) F32 (by norm_num) F33) (sr2lake5gLX false)
    (show sr2lake5tLX K false ∈ sr2lake5Tabs K by simp [sr2lake5Tabs]) (I5 a6 (by norm_num) le_rfl)
    hpi
  rw [← elx] at B55
  refine lett B55 ?_
  have a7 := a6.snoc (x := lx) (by rw [eF]; try rfl)
  have lv7 := a7.lv hβ (by norm_num) F32 (by norm_num) F33
  have L7 := rdY (S := S) (PB := PB) (D := D) (ν := ν) cx a7 (j := 55) (y := lx) (by norm_num)
    (by rw [eF]; try rfl) (sy.lt (by omega))
  have hFSY := sy.FS
  have hFTY := sy.FT
  have h4Y := sr2lake5_4Y hY
  refine Sr2lake5G.eq (rdY cx a7 (j := 54) (y := sr) (by norm_num) (by rw [eF]; try rfl)
    (sy.lt (by omega))) (cY cx (sy.lt (by omega))) (fun _ => ?_) (fun _ => ?_)
  · exact addY cx (addY cx (addY cx (rdY cx a7 (j := 12) (by norm_num) fbF.f12 hWT')
      (rdY cx a7 (j := 11) (by norm_num) fbF.f11 (sy.lt hFSY)) hWT' (sy.lt hFSY))
      (recB cx hm lv7 (e := 13) (x := lay.off (·.oS) β) (by norm_num) rfl (sy.lt (by omega)))
      (by have := sy.OT; unfold sr2lake4WT; omega) (sy.lt (by omega))) L7
      (by have := sy.OT; unfold sr2lake4WT; omega) (sy.lt (by omega))
  · exact addY cx (addY cx (rdY cx a7 (j := 9) (by norm_num) fbF.f9 (sy.lt hFTY))
      (recB cx hm lv7 (e := 15) (x := lay.off (·.oT) β) (by norm_num) rfl (sy.lt (by omega)))
      (sy.lt hFTY) (sy.lt (by omega))) L7 (by omega) (sy.lt (by omega))

end Sr2lake5G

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
# W16(a) affine kind RAM, REL: the omitted branch, part C (`ModSr2LayAffineKindRamRelVo`)

Prefix `sr2lake5`. The rule `omiC` for `sr2lake5eOmiC` (levels `44 … 48`: the visible offsets
of both labels, the hidden shift, the shifted value): value
`sr2lake5OmC lay φ lsR ltR lsD ltD dx dk κD β q u`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The value of the omitted branch, part C. -/
def sr2lake5OmC (lay : Sr2lakLay) (φ : Sr2lakDig lay) (lsR ltR lsD ltD dx dk κD β q u : ℕ) : ℕ :=
  sr2lake5OmD lay φ κD β q
    (((u + 16 * sr2lake5Vis φ lsR ltR β q + 16 * sr2lake5OH φ dx dk β q) % 17 +
      sr2lake5Vis φ lsD ltD β q) % 17)

namespace Sr2lake5G

variable {L Y : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {lay : Sr2lakLay} {φ : Sr2lakDig lay} {FR LAY : ℕ} {K : Sr2lake5K}

set_option maxHeartbeats 1000000 in
/-- **The omitted branch, part C.** -/
theorem omiC (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K) (hY : 10 ≤ Y)
    (hJ : lay.JT ≤ lay.dX + lay.SP) {f : ℕ → ℕ}
    (fb : Sr2lake5FB lay FR LAY f) {lsR ltR lsD ltD dx dk κD β q u : ℕ} (a : Sr2lake5At f 44 env)
    (hβ : β < lay.nB) (h20 : f 20 = dk) (hdk : dk < 17 ^ lay.dZ) (h22 : f 22 = dx)
    (hdx : dx < 17 ^ lay.dX) (h24 : f 24 = ltR) (hltR : ltR < lay.labT) (h26 : f 26 = lsR)
    (hlsR : lsR < lay.labS) (h28 : f 28 = ltD) (hltD : ltD < lay.labT) (h29 : f 29 = lsD)
    (hlsD : lsD < lay.labS) (h32 : f 32 = LAY + 28 + 18 * β) (h33 : f 33 = lay.blkTy β)
    (h38 : f 38 = κD) (hκ : κD < 2 ^ ((lay.ty β).ap + (lay.ty β).tp)) (h41 : f 41 = q)
    (hq : q < (lay.ty β).nO) (h43 : f 43 = u) (hu : u < 17) :
    Sr2lake5G L W S PB D ν (sr2lake5eOmiC K) env
      (sr2lake5OmC lay φ lsR ltR lsD ltD dx dk κD β q u) := by
  have hsz := sy.sz
  unfold sr2lakqSz at hsz
  have hT := lk.bt β hβ
  have hnO : (lay.ty β).nO ≤ K.Wb := by have := lk.nO _ hT; rwa [← lk.ty β hβ] at this
  have hqW : q < K.Wb := by omega
  have hnI := sy.nInY lk hβ
  have hYY : Y ≤ Y * Y := Nat.le_mul_self Y
  -- the values
  obtain ⟨V1, eV1⟩ : ∃ x, x = sr2lake5Vis φ lsR ltR β q := ⟨_, rfl⟩
  obtain ⟨H, eH⟩ : ∃ x, x = sr2lake5OH φ dx dk β q := ⟨_, rfl⟩
  obtain ⟨cv, ecv⟩ : ∃ x, x = (u + 16 * V1 + 16 * H) % 17 := ⟨_, rfl⟩
  obtain ⟨V2, eV2⟩ : ∃ x, x = sr2lake5Vis φ lsD ltD β q := ⟨_, rfl⟩
  obtain ⟨w, ew⟩ : ∃ x, x = (cv + V2) % 17 := ⟨_, rfl⟩
  have hV : sr2lake5OmC lay φ lsR ltR lsD ltD dx dk κD β q u = sr2lake5OmD lay φ κD β q w := by
    rw [ew, eV2, ecv, eH, eV1]; rfl
  have hV1 : V1 ≤ 4624 * (Y * Y) := eV1 ▸ sr2lake5_Vis_le φ lsR ltR β q (by omega) (by omega) hnI
  have hV2 : V2 ≤ 4624 * (Y * Y) := eV2 ▸ sr2lake5_Vis_le φ lsD ltD β q (by omega) (by omega) hnI
  have hH : H ≤ 4624 * (Y * Y) := eH ▸ sr2lake5_OH_le φ dx dk β q (by omega) (by omega) hnI
  have hcv : cv < 17 := ecv ▸ Nat.mod_lt _ (by norm_num)
  have hw : w < 17 := ew ▸ Nat.mod_lt _ (by norm_num)
  have hx0 : u + 16 * V1 + 16 * H ≤ 147985 * (Y * Y) := by
    generalize Y * Y = Z at hV1 hH hYY ⊢; omega
  have hx : u + 16 * V1 + 16 * H < 2 ^ (4 * Y) :=
    lt_of_le_of_lt hx0 (sr2lake5_sq hY (C := 147985) (by norm_num))
  have hy0 : cv + V2 ≤ 4641 * (Y * Y) := by
    generalize Y * Y = Z at hV2 hYY ⊢; omega
  have hy : cv + V2 < 2 ^ (4 * Y) := lt_of_le_of_lt hy0 (sr2lake5_sq hY (C := 4641) (by norm_num))
  have h17 : (17 : ℕ) < 2 ^ (4 * Y) := by
    have : 2 ^ 5 ≤ 2 ^ (4 * Y) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- the levels
  obtain ⟨F, eF⟩ : ∃ F, F = sr2lake5Ext f 44 [V1, H, cv, V2, w] := ⟨_, rfl⟩
  have a0 : Sr2lake5At F 44 env := eF ▸ a.ext _
  have fbF : Sr2lake5FB lay FR LAY F := eF ▸ fb.ext (by norm_num) _
  have Flo : ∀ j, j < 44 → F j = f j := fun j hj => by rw [eF, sr2lake5_ext_lo hj]
  have F20 : F 20 = dk := by rw [Flo 20 (by norm_num), h20]
  have F22 : F 22 = dx := by rw [Flo 22 (by norm_num), h22]
  have F24 : F 24 = ltR := by rw [Flo 24 (by norm_num), h24]
  have F26 : F 26 = lsR := by rw [Flo 26 (by norm_num), h26]
  have F28 : F 28 = ltD := by rw [Flo 28 (by norm_num), h28]
  have F29 : F 29 = lsD := by rw [Flo 29 (by norm_num), h29]
  have F32 : F 32 = LAY + 28 + 18 * β := by rw [Flo 32 (by norm_num), h32]
  have F33 : F 33 = lay.blkTy β := by rw [Flo 33 (by norm_num), h33]
  have F41 : F 41 = q := by rw [Flo 41 (by norm_num), h41]
  have F43 : F 43 = u := by rw [Flo 43 (by norm_num), h43]
  unfold sr2lake5eOmiC
  rw [hV]
  -- 44: the visible offset of the receiver
  have A44 := vis (D := D) (ℓ := 44) (lls := 26) (llt := 24) (lq := 41) cx hm sy lk
    (a0.bs fbF (by norm_num)) (a0.lv hβ (by norm_num) F32 (by norm_num) F33) hY hJ a0.len
    (by norm_num) (by rw [a0.get 26 (by norm_num), F26]) hlsR (by norm_num)
    (by rw [a0.get 24 (by norm_num), F24]) hltR (by norm_num) (by rw [a0.get 41 (by norm_num), F41])
    hqW
  rw [← eV1] at A44
  refine lett A44 ?_
  have a1 := a0.snoc (x := V1) (by rw [eF]; try rfl)
  -- 45: the hidden shift
  have A45 := oh (D := D) (ℓ := 45) (ldx := 22) (ldk := 20) (lq := 41) cx hm sy lk
    (a1.bs fbF (by norm_num)) (a1.lv hβ (by norm_num) F32 (by norm_num) F33) hY hJ a1.len
    (by norm_num) (by rw [a1.get 22 (by norm_num), F22]) hdx (by norm_num)
    (by rw [a1.get 20 (by norm_num), F20]) hdk (by norm_num) (by rw [a1.get 41 (by norm_num), F41])
    hqW
  rw [← eH] at A45
  refine lett A45 ?_
  have a2 := a1.snoc (x := H) (by rw [eF]; try rfl)
  -- 46: the shifted value
  have M46 := eMod (S := S) (PB := PB) (D := D) (ν := ν) cx (ℓ := 46) a2.len
    (add (add (rdK cx a2 (j := 43) (by norm_num) F43 (by omega))
        (mul (c (cx.le (by omega : (16 : ℕ) < 2 ^ (4 * Y))))
          (rdK cx a2 (j := 44) (y := V1) (by norm_num) (by rw [eF]; try rfl) (by omega))
          (cx.le (by omega))) (cx.le (by omega)))
      (mul (c (cx.le (by omega : (16 : ℕ) < 2 ^ (4 * Y))))
          (rdK cx a2 (j := 45) (y := H) (by norm_num) (by rw [eF]; try rfl) (by omega))
          (cx.le (by omega))) (cx.le hx))
    (c (cx.le h17)) (by norm_num) hx h17
  rw [← ecv] at M46
  refine lett M46 ?_
  have a3 := a2.snoc (x := cv) (by rw [eF]; try rfl)
  -- 47: the visible offset of the donor
  have A47 := vis (D := D) (ℓ := 47) (lls := 29) (llt := 28) (lq := 41) cx hm sy lk
    (a3.bs fbF (by norm_num)) (a3.lv hβ (by norm_num) F32 (by norm_num) F33) hY hJ a3.len
    (by norm_num) (by rw [a3.get 29 (by norm_num), F29]) hlsD (by norm_num)
    (by rw [a3.get 28 (by norm_num), F28]) hltD (by norm_num) (by rw [a3.get 41 (by norm_num), F41])
    hqW
  rw [← eV2] at A47
  refine lett A47 ?_
  have a4 := a3.snoc (x := V2) (by rw [eF]; try rfl)
  -- 48: the donor value
  have M48 := eMod (S := S) (PB := PB) (D := D) (ν := ν) cx (ℓ := 48) a4.len
    (add (rdK cx a4 (j := 46) (y := cv) (by norm_num) (by rw [eF]; try rfl) (by omega))
      (rdK cx a4 (j := 47) (y := V2) (by norm_num) (by rw [eF]; try rfl) (by omega)) (cx.le hy))
    (c (cx.le h17)) (by norm_num) hy h17
  rw [← ew] at M48
  refine lett M48 ?_
  have a5 := a4.snoc (x := w) (by rw [eF]; try rfl)
  exact omiD cx hm sy lk hY fbF a5 hβ F32 F33 (by rw [Flo 38 (by norm_num), h38]) hκ F41 hq
    (by rw [eF]; try rfl) hw

end Sr2lake5G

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
# W16(a) affine kind RAM, REL: the omitted branch, part B (`ModSr2LayAffineKindRamRelVp`)

Prefix `sr2lake5`. The rule `omiB` for `sr2lake5eOmiB` (levels `37 … 43`: the local keys, the
receiver frame, the slot `q`, the oriented value `u`): value
`sr2lake5OmB lay φ lsR ltR lsD ltD dx dk β p i`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The value of the omitted branch, part B. -/
def sr2lake5OmB (lay : Sr2lakLay) (φ : Sr2lakDig lay) (lsR ltR lsD ltD dx dk β p i : ℕ) : ℕ :=
  sr2lake5OmC lay φ lsR ltR lsD ltD dx dk (sr2lake5Kap lay lsD ltD β) β
    (sr2lagPermInv (lay.ty β).nO (sr2lagD φ (sr2lagOFix lay β (sr2lake5Kap lay lsR ltR β))) p)
    (srAff17Apply (sr2lagOOri φ β (sr2lake5Kap lay lsR ltR β)
      (sr2lagPermInv (lay.ty β).nO (sr2lagD φ (sr2lagOFix lay β (sr2lake5Kap lay lsR ltR β))) p))
      (i : ZMod 17)).val

namespace Sr2lake5G

variable {L Y : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {lay : Sr2lakLay} {φ : Sr2lakDig lay} {FR LAY : ℕ} {K : Sr2lake5K}

set_option maxHeartbeats 1000000 in
/-- **The omitted branch, part B.** -/
theorem omiB (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K) (hY : 10 ≤ Y)
    (hJ : lay.JT ≤ lay.dX + lay.SP) {f : ℕ → ℕ}
    (fb : Sr2lake5FB lay FR LAY f) {lsR ltR lsD ltD dx dk β p i : ℕ} (a : Sr2lake5At f 37 env)
    (hβ : β < lay.nB) (h20 : f 20 = dk) (hdk : dk < 17 ^ lay.dZ) (h22 : f 22 = dx)
    (hdx : dx < 17 ^ lay.dX) (h24 : f 24 = ltR) (hltR : ltR < lay.labT) (h26 : f 26 = lsR)
    (hlsR : lsR < lay.labS) (h28 : f 28 = ltD) (hltD : ltD < lay.labT) (h29 : f 29 = lsD)
    (hlsD : lsD < lay.labS) (h32 : f 32 = LAY + 28 + 18 * β) (h33 : f 33 = lay.blkTy β)
    (h35 : f 35 = p) (hp : p < (lay.ty β).nO) (h36 : f 36 = i) (hi : i < 17) :
    Sr2lake5G L W S PB D ν (sr2lake5eOmiB K) env
      (sr2lake5OmB lay φ lsR ltR lsD ltD dx dk β p i) := by
  have hsz := sy.sz
  unfold sr2lakqSz at hsz
  have hND := sy.ND
  have hrad := sy.radY lk
  have hRc := lk.rad
  have hRcY := sr2lake5_RcY sy
  obtain ⟨hSt1, hSt2, hSt3⟩ := sr2lake5_St sy lk
  have hWY := sy.WbY lk hβ
  have hT := lk.bt β hβ
  have hStY := sy.StY hT
  have hnO : (lay.ty β).nO ≤ K.Wb := by have := lk.nO _ hT; rwa [← lk.ty β hβ] at this
  -- the values
  obtain ⟨κR, eκR⟩ : ∃ x, x = sr2lake5Kap lay lsR ltR β := ⟨_, rfl⟩
  obtain ⟨κD, eκD⟩ : ∃ x, x = sr2lake5Kap lay lsD ltD β := ⟨_, rfl⟩
  obtain ⟨OR, eOR⟩ : ∃ x, x = sr2lagOFix lay β κR := ⟨_, rfl⟩
  obtain ⟨dR, edR⟩ : ∃ x, x = sr2lagD φ OR := ⟨_, rfl⟩
  obtain ⟨q, eq'⟩ : ∃ x, x = sr2lagPermInv (lay.ty β).nO dR p := ⟨_, rfl⟩
  obtain ⟨oR, eoR⟩ : ∃ x, x = sr2lagD φ (OR + 1 + q) := ⟨_, rfl⟩
  obtain ⟨u, eu⟩ : ∃ x, x = (srAff17Apply (sr2lagAff oR) ((i : ℕ) : ZMod 17)).val := ⟨_, rfl⟩
  have hV : sr2lake5OmB lay φ lsR ltR lsD ltD dx dk β p i =
      sr2lake5OmC lay φ lsR ltR lsD ltD dx dk κD β q u := by
    rw [eu, eoR, eq', edR, eOR, eκD, eκR]; rfl
  have hκR : κR < 2 ^ ((lay.ty β).ap + (lay.ty β).tp) := eκR ▸ sr2lake5_kap_lt lay _ _ _
  have hκD : κD < 2 ^ ((lay.ty β).ap + (lay.ty β).tp) := eκD ▸ sr2lake5_kap_lt lay _ _ _
  have hOF := sr2lake5_OFix_le lay hβ hκR
  have hOW : sr2lagOW lay β = 1 + (lay.ty β).nO := rfl
  have hq : q < (lay.ty β).nO := eq' ▸ sr2lalb_permInv_lt hp
  have hORl : OR + 1 + q < sr2lagND lay := by rw [eOR]; omega
  have hdR : dR < sr2lagRad lay := edR ▸ sr2lake5_D_lt φ OR
  have hoR : oR < sr2lagRad lay := eoR ▸ sr2lake5_D_lt φ _
  have hu : u < 17 := eu ▸ ZMod.val_lt _
  have hdp : dR * K.Wb + p < K.St := by
    have : dR * K.Wb + p < (dR + 1) * K.Wb := by rw [Nat.add_mul]; omega
    have : (dR + 1) * K.Wb ≤ K.Rc * K.Wb := Nat.mul_le_mul_right _ (by omega)
    omega
  have hoi : oR * 17 + i < 17 * K.Rc := by
    have : oR * 17 + i < (oR + 1) * 17 := by rw [Nat.add_mul]; omega
    have : (oR + 1) * 17 ≤ K.Rc * 17 := Nat.mul_le_mul_right _ (by omega)
    omega
  -- the levels
  obtain ⟨F, eF⟩ : ∃ F, F = sr2lake5Ext f 37 [κR, κD, OR, dR, q, oR, u] := ⟨_, rfl⟩
  have a0 : Sr2lake5At F 37 env := eF ▸ a.ext _
  have fbF : Sr2lake5FB lay FR LAY F := eF ▸ fb.ext (by norm_num) _
  have Flo : ∀ j, j < 37 → F j = f j := fun j hj => by rw [eF, sr2lake5_ext_lo hj]
  have F20 : F 20 = dk := by rw [Flo 20 (by norm_num), h20]
  have F22 : F 22 = dx := by rw [Flo 22 (by norm_num), h22]
  have F24 : F 24 = ltR := by rw [Flo 24 (by norm_num), h24]
  have F26 : F 26 = lsR := by rw [Flo 26 (by norm_num), h26]
  have F28 : F 28 = ltD := by rw [Flo 28 (by norm_num), h28]
  have F29 : F 29 = lsD := by rw [Flo 29 (by norm_num), h29]
  have F32 : F 32 = LAY + 28 + 18 * β := by rw [Flo 32 (by norm_num), h32]
  have F33 : F 33 = lay.blkTy β := by rw [Flo 33 (by norm_num), h33]
  have F35 : F 35 = p := by rw [Flo 35 (by norm_num), h35]
  have F36 : F 36 = i := by rw [Flo 36 (by norm_num), h36]
  have hrW : ((sr2lagRad lay : ℕ) : ℤ) ≤ W := cx.le (sr2lake5_pow4 (sy.lt (by omega)))
  unfold sr2lake5eOmiB
  rw [hV]
  -- 37, 38: the local keys
  have A37 := kap (D := D) (ℓ := 37) (lls := 26) (llt := 24) cx hm sy lk
    (a0.bs fbF (by norm_num)) (a0.lv hβ (by norm_num) F32 (by norm_num) F33) a0.len
    (by norm_num) (by rw [a0.get 26 (by norm_num), F26]) hlsR (by norm_num)
    (by rw [a0.get 24 (by norm_num), F24]) hltR
  rw [← eκR] at A37
  refine lett A37 ?_
  have a1 := a0.snoc (x := κR) (by rw [eF]; try rfl)
  have A38 := kap (D := D) (ℓ := 38) (lls := 29) (llt := 28) cx hm sy lk
    (a1.bs fbF (by norm_num)) (a1.lv hβ (by norm_num) F32 (by norm_num) F33) a1.len
    (by norm_num) (by rw [a1.get 29 (by norm_num), F29]) hlsD (by norm_num)
    (by rw [a1.get 28 (by norm_num), F28]) hltD
  rw [← eκD] at A38
  refine lett A38 ?_
  have a2 := a1.snoc (x := κD) (by rw [eF]; try rfl)
  -- 39: the receiver frame
  have A39 : Sr2lake5G L W S PB D ν (.add (.add (sr2lake5eH 15) (sr2lake5eR 32 17))
      (.mul (.v 37) (.add (.c 1) (sr2lake5eC K 33 1)))) (env ++ [κR] ++ [κD]) OR := by
    have bs := a2.bs fbF (by norm_num)
    have lv := a2.lv hβ (by norm_num) F32 (by norm_num) F33
    rw [eOR] at hORl ⊢; unfold sr2lagOFix sr2lagOW at hORl ⊢
    have hm1 : κR * (1 + (lay.ty β).nO) < 2 ^ Y := by omega
    have hκY : κR < 2 ^ Y := by
      have : κR ≤ κR * (1 + (lay.ty β).nO) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    exact addY cx (addY cx (hdr cx hm bs (e := 15) (x := sr2lagOffOF lay) (by norm_num) rfl
        (by omega))
      (recB cx hm lv (e := 17) (x := sr2lagOFoff lay β) (by norm_num) rfl (by omega))
      (by omega) (by omega))
      (mulY cx (rdY cx a2 (j := 37) (by norm_num) (by rw [eF]; try rfl) hκY)
        (addY cx (cY cx (sy.lt (by omega)))
        (tyB (f := 1) cx sy lk lv (by norm_num)) (sy.lt (by omega)) (sy.lt (by omega)))
        hκY (sy.lt (by omega))) (by omega) hm1
  refine lett A39 ?_
  have a3 := a2.snoc (x := OR) (by rw [eF]; try rfl)
  -- 40: its permutation digit
  have bs3 := a3.bs fbF (by norm_num)
  refine lett (edR ▸ eDig (lF := 0) (lN := 6) hm (by have := bs3.len; omega) bs3.fr
    (by have := bs3.len; omega) bs3.nd (rdY cx a3 (j := 39) (y := OR) (by norm_num)
      (by rw [eF]; try rfl) (by omega)) hrW) ?_
  have a4 := a3.snoc (x := dR) (by rw [eF]; try rfl)
  -- 41: the receiver slot
  have B41 := tbT (S := S) (PB := PB) (D := D) (ν := ν) cx sy lk
    (a4.lv hβ (by norm_num) F32 (by norm_num) F33) (sr2lake5gPI K.Wb false)
    (show sr2lake5tPI K false ∈ sr2lake5Tabs K by simp [sr2lake5Tabs])
    (addY cx (mulY cx (rdY cx a4 (j := 40) (y := dR) (by norm_num) (by rw [eF]; try rfl)
        (sy.lt (by omega))) (cY cx (sy.lt hWY)) (sy.lt (by omega)) (sy.lt hWY))
      (rdY cx a4 (j := 35) (by norm_num) F35 (sy.lt (by omega)))
      (sy.lt (by omega)) (sy.lt (by omega))) hdp
  rw [sr2lake5_gPI_f (by omega), ← eq'] at B41
  refine lett B41 ?_
  have a5 := a4.snoc (x := q) (by rw [eF]; try rfl)
  -- 42: its orientation digit
  have bs5 := a5.bs fbF (by norm_num)
  refine lett (eoR ▸ eDig (lF := 0) (lN := 6) hm (by have := bs5.len; omega) bs5.fr
    (by have := bs5.len; omega) bs5.nd (addY cx (addY cx (rdY cx a5 (j := 39) (y := OR)
      (by norm_num) (by rw [eF]; try rfl) (by omega)) (cY cx (sy.lt (by omega))) (by omega)
      (sy.lt (by omega))) (rdY cx a5 (j := 41) (y := q) (by norm_num) (by rw [eF]; try rfl)
        (sy.lt (by omega)))
      (by omega) (sy.lt (by omega))) hrW) ?_
  have a6 := a5.snoc (x := oR) (by rw [eF]; try rfl)
  -- 43: the oriented value
  have B43 := tbG (S := S) (PB := PB) (D := D) (ν := ν) (lay := lay) cx sy sr2lake5gAF
    (show sr2lake5tAF K ∈ sr2lake5Tabs K by simp [sr2lake5Tabs])
    (addY cx (mulY cx (rdY cx a6 (j := 42) (y := oR) (by norm_num) (by rw [eF]; try rfl)
        (sy.lt (by omega))) (cY cx (sy.lt (by omega))) (sy.lt (by omega)) (sy.lt (by omega)))
      (rdY cx a6 (j := 36) (by norm_num) F36 (sy.lt (by omega))) (sy.lt (by omega))
      (sy.lt (by omega))) hoi
  rw [sr2lake5_gAF_eq hi, ← eu] at B43
  refine lett B43 ?_
  have a7 := a6.snoc (x := u) (by rw [eF]; try rfl)
  exact omiC cx hm sy lk hY hJ fbF a7 hβ F20 hdk F22 hdx F24 hltR F26 hlsR F28 hltD F29 hlsD
    F32 F33 (by rw [eF]; try rfl) hκD (by rw [eF]; try rfl) hq (by rw [eF]; try rfl) hu

end Sr2lake5G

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
# W16(a) affine kind RAM, REL: the fixed branch, part B (`ModSr2LayAffineKindRamRelVl`)

Prefix `sr2lake5`. The rule `fixB` for `sr2lake5eFixB` (levels `36 … 43`): value
`sr2lake5FxB lay φ lsR lsD dx β p i` (the receiver frame of `lsR`, the slot `q`, the shifted value
`cv`, then part C).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The value of the fixed branch, part B. -/
def sr2lake5FxB (lay : Sr2lakLay) (φ : Sr2lakDig lay) (lsR lsD dx β p i : ℕ) : ℕ :=
  sr2lake5FxC lay φ lsD β (sr2lagPermInv (lay.ty β).nF (sr2lagD φ (sr2lagFFix lay lsR β)) p)
    (((srAff17Apply (sr2lagFOri φ lsR β
        (sr2lagPermInv (lay.ty β).nF (sr2lagD φ (sr2lagFFix lay lsR β)) p)) (i : ZMod 17)).val +
      16 * sr2lake5ES φ (lay.off (·.nF) β +
        sr2lagPermInv (lay.ty β).nF (sr2lagD φ (sr2lagFFix lay lsR β)) p) dx) % 17)

namespace Sr2lake5G

variable {L Y : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {lay : Sr2lakLay} {φ : Sr2lakDig lay} {FR LAY : ℕ} {K : Sr2lake5K}

set_option maxHeartbeats 1000000 in
/-- **The fixed branch, part B.** -/
theorem fixB (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K) (hY : 10 ≤ Y) {f : ℕ → ℕ}
    (fb : Sr2lake5FB lay FR LAY f) {lsR lsD dx β p i : ℕ} (a : Sr2lake5At f 36 env)
    (hβ : β < lay.nB) (h22 : f 22 = dx) (hdx : dx < 17 ^ lay.dX) (h26 : f 26 = lsR)
    (hlsR : lsR < lay.labS) (h29 : f 29 = lsD) (hlsD : lsD < lay.labS)
    (h31 : f 31 = LAY + 28 + 18 * β) (h32 : f 32 = lay.blkTy β) (h34 : f 34 = p)
    (hp : p < (lay.ty β).nF) (h35 : f 35 = i) (hi : i < 17) :
    Sr2lake5G L W S PB D ν (sr2lake5eFixB K) env (sr2lake5FxB lay φ lsR lsD dx β p i) := by
  have hsz := sy.sz
  unfold sr2lakqSz at hsz
  have hND := sy.ND
  have hrad := sy.radY lk
  have hRc := lk.rad
  have hRcY := sr2lake5_RcY sy
  obtain ⟨hSt1, hSt2, hSt3⟩ := sr2lake5_St sy lk
  have hWY := sy.WbY lk hβ
  have hT := lk.bt β hβ
  have hStY := sy.StY hT
  have hnF : (lay.ty β).nF ≤ K.Wb := by have := lk.nF _ hT; rwa [← lk.ty β hβ] at this
  have hFF := sr2lake5_FFix_le lay hβ hlsR
  have hFW : sr2lagFW lay β = 1 + (lay.ty β).nF := rfl
  have hOF : sr2lagOffOF lay ≤ sr2lagND lay := by unfold sr2lagND; omega
  have hmF := sr2lake5_ty_le lay (·.nF) hβ
  try simp only at hmF
  have emF : lay.tot (·.nF) = lay.mF := rfl
  rw [emF] at hmF
  have hlab := sy.labS
  have hlsY : lsR < 2 ^ Y := by
    have : lay.labS ≤ lay.labS * lay.labT * 17 ^ lay.dX := (sr2lake5_lab_parts lay).2.2.2.1
    omega
  have hdxY : dx < 2 ^ Y := by have := sr2lake5_17dX lay; omega
  -- the values
  obtain ⟨FR', eFR⟩ : ∃ x, x = sr2lagFFix lay lsR β := ⟨_, rfl⟩
  obtain ⟨dR, edR⟩ : ∃ x, x = sr2lagD φ FR' := ⟨_, rfl⟩
  obtain ⟨q, eq'⟩ : ∃ x, x = sr2lagPermInv (lay.ty β).nF dR p := ⟨_, rfl⟩
  obtain ⟨oR, eoR⟩ : ∃ x, x = sr2lagD φ (FR' + 1 + q) := ⟨_, rfl⟩
  obtain ⟨u, eu⟩ : ∃ x, x = (srAff17Apply (sr2lagAff oR) ((i : ℕ) : ZMod 17)).val := ⟨_, rfl⟩
  obtain ⟨s, es'⟩ : ∃ x, x = lay.off (·.nF) β + q := ⟨_, rfl⟩
  obtain ⟨E, eE⟩ : ∃ x, x = sr2lake5ES φ s dx := ⟨_, rfl⟩
  obtain ⟨cv, ecv⟩ : ∃ x, x = (u + 16 * E) % 17 := ⟨_, rfl⟩
  have hV : sr2lake5FxB lay φ lsR lsD dx β p i = sr2lake5FxC lay φ lsD β q cv := by
    rw [ecv, eE, es', eu, eoR, eq', edR, eFR]; rfl
  have hFRl : FR' + 1 + q < sr2lagND lay := by
    rw [eFR]; have : q < (lay.ty β).nF := eq' ▸ sr2lalb_permInv_lt hp
    omega
  have hdR : dR < sr2lagRad lay := edR ▸ sr2lake5_D_lt φ FR'
  have hoR : oR < sr2lagRad lay := eoR ▸ sr2lake5_D_lt φ _
  have hq : q < (lay.ty β).nF := eq' ▸ sr2lalb_permInv_lt hp
  have hu : u < 17 := eu ▸ ZMod.val_lt _
  have hs : s < lay.mF := by omega
  have hE : E ≤ 289 * Y := by
    rw [eE]; unfold sr2lake5ES
    calc _ ≤ ∑ _j ∈ range lay.dX, 289 :=
          Finset.sum_le_sum fun j _ => (sr2lake5_m17 (Nat.mod_lt _ (by norm_num))
            (Nat.mod_lt _ (by norm_num))).le
      _ ≤ 289 * Y := by simp; omega
  have hcv : cv < 17 := ecv ▸ Nat.mod_lt _ (by norm_num)
  have hdp : dR * K.Wb + p < K.St := by
    have : dR * K.Wb + p < (dR + 1) * K.Wb := by rw [Nat.add_mul]; omega
    have : (dR + 1) * K.Wb ≤ K.Rc * K.Wb := Nat.mul_le_mul_right _ (by omega)
    omega
  have hoi : oR * 17 + i < 17 * K.Rc := by
    have : oR * 17 + i < (oR + 1) * 17 := by rw [Nat.add_mul]; omega
    have : (oR + 1) * 17 ≤ K.Rc * 17 := Nat.mul_le_mul_right _ (by omega)
    omega
  -- the levels
  obtain ⟨F, eF⟩ : ∃ F, F = sr2lake5Ext f 36 [FR', dR, q, oR, u, s, E, cv] := ⟨_, rfl⟩
  have a0 : Sr2lake5At F 36 env := eF ▸ a.ext _
  have fbF : Sr2lake5FB lay FR LAY F := eF ▸ fb.ext (by norm_num) _
  have Flo : ∀ j, j < 36 → F j = f j := fun j hj => by rw [eF, sr2lake5_ext_lo hj]
  have F22 : F 22 = dx := by rw [Flo 22 (by norm_num), h22]
  have F26 : F 26 = lsR := by rw [Flo 26 (by norm_num), h26]
  have F31 : F 31 = LAY + 28 + 18 * β := by rw [Flo 31 (by norm_num), h31]
  have F32 : F 32 = lay.blkTy β := by rw [Flo 32 (by norm_num), h32]
  have F34 : F 34 = p := by rw [Flo 34 (by norm_num), h34]
  have F35 : F 35 = i := by rw [Flo 35 (by norm_num), h35]
  have hrW : ((sr2lagRad lay : ℕ) : ℤ) ≤ W := cx.le (sr2lake5_pow4 (sy.lt (by omega)))
  unfold sr2lake5eFixB
  rw [hV]
  -- 36: the receiver frame
  have A36 : Sr2lake5G L W S PB D ν
      (.add (.add (sr2lake5eH 14) (.mul (.v 26) (sr2lake5eH 20))) (sr2lake5eR 31 16)) env FR' := by
    have bs := a0.bs fbF (by norm_num)
    have lv := a0.lv hβ (by norm_num) F31 (by norm_num) F32
    have hFFW : sr2lagFFW lay < 2 ^ Y := by
      have : 1 * sr2lagFFW lay ≤ lay.labS * sr2lagFFW lay :=
        Nat.mul_le_mul_right _ (sr2lalb_labS_pos lay)
      unfold sr2lagOffOF at hOF; omega
    have hm1 : lsR * sr2lagFFW lay < 2 ^ Y := by
      rw [eFR] at hFRl; unfold sr2lagFFix at hFRl; omega
    rw [eFR]; unfold sr2lagFFix
    exact addY cx (addY cx (hdr cx hm bs (e := 14) (x := sr2lagOffFF lay) (by norm_num) rfl
        (by unfold sr2lagOffOF at hOF; omega))
      (mulY cx (rdY cx a0 (by norm_num) F26 hlsY) (hdr cx hm bs (e := 20) (x := sr2lagFFW lay)
        (by norm_num) rfl hFFW) hlsY hFFW) (by unfold sr2lagOffOF at hOF; omega) hm1)
      (recB cx hm lv (e := 16) (x := ∑ i ∈ range β, sr2lagFW lay i) (by norm_num) rfl
        (by rw [eFR] at hFRl; unfold sr2lagFFix at hFRl; omega))
      (by rw [eFR] at hFRl; unfold sr2lagFFix at hFRl; omega)
      (by rw [eFR] at hFRl; unfold sr2lagFFix at hFRl; omega)
  refine lett A36 ?_
  have a1 := a0.snoc (x := FR') (by rw [eF]; try rfl)
  -- 37: its permutation digit
  have bs1 := a1.bs fbF (by norm_num)
  refine lett (edR ▸ eDig (lF := 0) (lN := 6) hm (by have := bs1.len; omega) bs1.fr
    (by have := bs1.len; omega) bs1.nd (rdY cx a1 (j := 36) (by norm_num) (by rw [eF]; try rfl)
      (by omega)) hrW) ?_
  have a2 := a1.snoc (x := dR) (by rw [eF]; try rfl)
  -- 38: the receiver slot
  have B38 := tbT (S := S) (PB := PB) (D := D) (ν := ν) cx sy lk
    (a2.lv hβ (by norm_num) F31 (by norm_num) F32) (sr2lake5gPI K.Wb true)
    (show sr2lake5tPI K true ∈ sr2lake5Tabs K by simp [sr2lake5Tabs])
    (addY cx (mulY cx (rdY cx a2 (j := 37) (by norm_num) (by rw [eF]; try rfl) (sy.lt (by omega)))
      (cY cx (sy.lt hWY)) (sy.lt (by omega)) (sy.lt hWY))
      (rdY cx a2 (j := 34) (by norm_num) F34 (sy.lt (by omega)))
      (sy.lt (by omega)) (sy.lt (by omega))) hdp
  rw [sr2lake5_gPI_t (by omega), ← eq'] at B38
  refine lett B38 ?_
  have a3 := a2.snoc (x := q) (by rw [eF]; try rfl)
  -- 39: its orientation digit
  have bs3 := a3.bs fbF (by norm_num)
  refine lett (eoR ▸ eDig (lF := 0) (lN := 6) hm (by have := bs3.len; omega) bs3.fr
    (by have := bs3.len; omega) bs3.nd (addY cx (addY cx (rdY cx a3 (j := 36) (by norm_num)
      (by rw [eF]; try rfl) (by omega)) (cY cx (sy.lt (by omega))) (by omega)
      (sy.lt (by omega))) (rdY cx a3 (j := 38) (by norm_num) (by rw [eF]; try rfl) (sy.lt (by omega)))
      (by omega) (sy.lt (by omega))) hrW) ?_
  have a4 := a3.snoc (x := oR) (by rw [eF]; try rfl)
  -- 40: the oriented value
  have B40 := tbG (S := S) (PB := PB) (D := D) (ν := ν) (lay := lay) cx sy sr2lake5gAF
    (show sr2lake5tAF K ∈ sr2lake5Tabs K by simp [sr2lake5Tabs])
    (addY cx (mulY cx (rdY cx a4 (j := 39) (by norm_num) (by rw [eF]; try rfl) (sy.lt (by omega)))
      (cY cx (sy.lt (by omega))) (sy.lt (by omega)) (sy.lt (by omega)))
      (rdY cx a4 (j := 35) (by norm_num) F35 (sy.lt (by omega))) (sy.lt (by omega))
      (sy.lt (by omega))) hoi
  rw [sr2lake5_gAF_eq hi, ← eu] at B40
  refine lett B40 ?_
  have a5 := a4.snoc (x := u) (by rw [eF]; try rfl)
  -- 41: the global site
  have lv5 := a5.lv hβ (by norm_num) F31 (by norm_num) F32
  refine lett (es' ▸ addY cx (recB cx hm lv5 (e := 1) (x := lay.off (·.nF) β) (by norm_num) rfl
    (sy.lt (by omega))) (rdY cx a5 (j := 38) (by norm_num) (by rw [eF]; try rfl) (sy.lt (by omega)))
    (sy.lt (by omega)) (sy.lt (by omega))) ?_
  have a6 := a5.snoc (x := s) (by rw [eF]; try rfl)
  -- 42: the fixed shift
  have bs6 := a6.bs fbF (by norm_num)
  refine lett (eE ▸ es cx hm sy lk bs6 hY (ℓ := 42) (ls := 41) (ldx := 22) a6.len (by norm_num)
    (by rw [a6.get 41 (by norm_num), eF]; rfl) hs (by norm_num)
    (by rw [a6.get 22 (by norm_num), F22]) hdxY) ?_
  have a7 := a6.snoc (x := E) (by rw [eF]; try rfl)
  -- 43: the shifted value
  have h17 : (17 : ℕ) < 2 ^ (4 * Y) := sr2lake5_pow4 (sy.lt (by omega))
  have hYY : Y ≤ Y * Y := Nat.le_mul_self Y
  have hx0 : u + 16 * E ≤ 4641 * (Y * Y) := by omega
  have hx : u + 16 * E < 2 ^ (4 * Y) :=
    lt_of_le_of_lt hx0 (sr2lake5_sq hY (C := 4641) (by norm_num))
  have M := eMod (S := S) (PB := PB) (D := D) (ν := ν) cx (ℓ := 43) a7.len
    (add (rdK cx a7 (j := 40) (by norm_num) (by rw [eF]; try rfl) (by omega))
      (mul (c (cx.le (by omega : (16 : ℕ) < 2 ^ (4 * Y))))
        (rdK cx a7 (j := 42) (by norm_num) (by rw [eF]; try rfl) (by omega)) (cx.le (by omega)))
      (cx.le hx))
    (c (cx.le h17)) (by norm_num) hx h17
  rw [← ecv] at M
  refine lett M ?_
  have a8 := a7.snoc (x := cv) (by rw [eF]; try rfl)
  exact fixC cx hm sy lk hY fbF a8 hβ (by rw [Flo 29 (by norm_num), h29]) hlsD F31 F32
    (by rw [eF]; try rfl) hq (by rw [eF]; try rfl) hcv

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


@[expose] public section


/-!
# W16(a) affine kind RAM, REL: the fixed branch (`ModSr2LayAffineKindRamRelVm`)

Prefix `sr2lake5`. Bounds of the base tuple (`sr2lake5_tb_lt`), the value identity
`sr2lake5_FxB_rel` (the fixed-branch value is the REL entry, via `sr2lake5_rel_F`), and the rule
**`fix`** for `sr2lake5eFix` (levels `30 … 35`, then parts B and C): value `sr2lake4Rel φ c k`
for `k < FT`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

theorem sr2lake5_tb_lt {lay : Sr2lakLay} {c : ℕ} (hc : c < sr2lagNTb lay) :
    (sr2lagTbOf lay c).lsD < lay.labS ∧ (sr2lagTbOf lay c).ltD < lay.labT ∧
      (sr2lagTbOf lay c).lsR < lay.labS ∧ (sr2lagTbOf lay c).ltR < lay.labT ∧
      (sr2lagTbOf lay c).dx < 17 ^ lay.dX ∧ (sr2lagTbOf lay c).dk < 17 ^ lay.dZ := by
  have hS := sr2lalb_labS_pos lay
  have hT := sr2lalb_labT_pos lay
  refine ⟨?_, Nat.mod_lt _ hT, Nat.mod_lt _ hS, Nat.mod_lt _ hT, Nat.mod_lt _ (by positivity),
    Nat.mod_lt _ (by positivity)⟩
  unfold sr2lagNTb at hc
  simp only [sr2lagTbOf]
  rw [Nat.div_lt_iff_lt_mul hT, Nat.div_lt_iff_lt_mul hS, Nat.div_lt_iff_lt_mul hT,
    Nat.div_lt_iff_lt_mul (by positivity), Nat.div_lt_iff_lt_mul (by positivity)]
  calc c < _ := hc
    _ = _ := by ring

theorem sr2lake5_enc_genF (lay : Sr2lakLay) (β p' i' : ℕ) (hi : i' < 17) :
    (if sr2lake5gSR true (lay.ty β) (p' * 17 + i') = 1 then
      sr2lake4WT lay + lay.off (·.fS) β + sr2lake5gLX true (lay.ty β) (p' * 17 + i')
    else lay.off (·.fT) β + sr2lake5gLX true (lay.ty β) (p' * 17 + i')) =
      sr2lake5Enc lay true (β, p', i') := by
  unfold sr2lake5gSR sr2lake5gLX sr2lake5Enc
  rw [(sr2lake5_dm (Wb := 17) hi).1, (sr2lake5_dm (Wb := 17) hi).2]
  have e1 : sr2lake5TMs (lay.ty β) true = (lay.ty β).fM := rfl
  have e2 : sr2lake5Ms lay true β = (lay.ty β).fM := rfl
  rw [e1, e2]
  by_cases hb : ((lay.ty β).fM.getD p' 0).testBit i'
  · simp only [hb, if_true, sr2lake5OffL, sr2lake4WT]
  · simp at hb; simp [hb, sr2lake5OffL]

theorem sr2lake5_FxC_enc (lay : Sr2lakLay) (φ : Sr2lakDig lay) (lsD β q cv : ℕ) :
    sr2lake5FxC lay φ lsD β q cv = sr2lake5Enc lay true (β,
      sr2lagPerm (lay.ty β).nF (sr2lagD φ (sr2lagFFix lay lsD β)) q,
      (sr2lagAffInv (sr2lagAff (sr2lagD φ (sr2lagFFix lay lsD β + 1 + q))) ((cv : ℕ) : ZMod 17)).val) :=
  sr2lake5_enc_genF lay β _ _ (ZMod.val_lt _)

theorem sr2lake5_FxB_rel {lay : Sr2lakLay} (φ : Sr2lakDig lay) (c : ℕ) {k : ℕ} (hk : k < lay.FT) :
    sr2lake5FxB lay φ (sr2lagTbOf lay c).lsR (sr2lagTbOf lay c).lsD (sr2lagTbOf lay c).dx
      (sr2lake5BF lay k) (sr2lake5XF lay k).1 (sr2lake5XF lay k).2 = sr2lake4Rel φ c k := by
  rw [sr2lake5_rel_F φ c hk]
  unfold sr2lake5FxB
  rw [sr2lake5_FxC_enc]
  rfl

namespace Sr2lake5G

variable {L Y : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {lay : Sr2lakLay} {φ : Sr2lakDig lay} {FR LAY : ℕ} {K : Sr2lake5K}

set_option maxHeartbeats 1000000 in
/-- **The fixed branch, part A.** -/
theorem fixA (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K) (hY : 10 ≤ Y) {f : ℕ → ℕ}
    (fb : Sr2lake5FB lay FR LAY f) {k lsR lsD dx : ℕ} (a : Sr2lake5At f 30 env)
    (h19 : f 19 = k) (hk : k < lay.FT) (h22 : f 22 = dx) (hdx : dx < 17 ^ lay.dX)
    (h26 : f 26 = lsR) (hlsR : lsR < lay.labS) (h29 : f 29 = lsD) (hlsD : lsD < lay.labS) :
    Sr2lake5G L W S PB D ν (sr2lake5eFix K) env
      (sr2lake5FxB lay φ lsR lsD dx (sr2lake5BF lay k) (sr2lake5XF lay k).1 (sr2lake5XF lay k).2) := by
  have hsz := sy.sz
  unfold sr2lakqSz at hsz
  obtain ⟨hSt1, hSt2, hSt3⟩ := sr2lake5_St sy lk
  obtain ⟨hβ, hXm, -⟩ := sr2lake5_posF (lay := lay) hk
  obtain ⟨-, hk1, hk2⟩ := sr2lake5_find_mem (lay.off (·.fT)) (sr2lake5_off_zero _)
    (show k < lay.off (·.fT) lay.nB from hk)
  rw [sr2lake5_off_succ] at hk2
  have hx := (sr2lake5_loc_mem _ _ _ _).1 hXm
  obtain ⟨β, eβ⟩ : ∃ x, x = sr2lake5BF lay k := ⟨_, rfl⟩
  have eX : sr2lake5XF lay k = (sr2lake5Loc (lay.ty β).fM false).getD
      (k - lay.off (·.fT) β) (0, 0) := by unfold sr2lake5XF; rw [← eβ]
  rw [← eβ] at hβ hx ⊢
  change β = sr2lake5Find (lay.off (·.fT)) k lay.nB at eβ
  rw [← eβ] at hk1 hk2
  change lay.off (·.fT) β ≤ k at hk1
  change k < lay.off (·.fT) β + (lay.ty β).fT at hk2
  have hWY := sy.WbY lk hβ
  have hT := lk.bt β hβ
  have hStY := sy.StY hT
  have hnF : (lay.ty β).nF ≤ K.Wb := by have := lk.nF _ hT; rwa [← lk.ty β hβ] at this
  have hfT : (lay.ty β).fT ≤ 17 * (lay.ty β).nF := by
    show 17 * (lay.ty β).nF - (lay.ty β).fS ≤ _; omega
  have hr : k - lay.off (·.fT) β < K.St := by omega
  have hFT := sr2lake5_ty_le lay (·.fT) hβ
  try simp only at hFT
  have eFT : lay.tot (·.fT) = lay.FT := rfl
  rw [eFT] at hFT
  have hFTY := sy.FT
  have hnB : lay.nB < 2 ^ Y := sy.lt (by omega)
  have hB := hm.layB
  have hβB : LAY + 28 + 18 * β < PB := by omega
  have hTY : lay.blkTy β < 2 ^ Y := sy.lt (by have := sy.nTSt; nlinarith)
  -- the levels
  obtain ⟨F, eF⟩ : ∃ F, F = sr2lake5Ext f 30 [β, LAY + 28 + 18 * β, lay.blkTy β,
      k - lay.off (·.fT) β, (sr2lake5XF lay k).1, (sr2lake5XF lay k).2] := ⟨_, rfl⟩
  have a0 : Sr2lake5At F 30 env := eF ▸ a.ext _
  have fbF : Sr2lake5FB lay FR LAY F := eF ▸ fb.ext (by norm_num) _
  have Flo : ∀ j, j < 30 → F j = f j := fun j hj => by rw [eF, sr2lake5_ext_lo hj]
  have F19 : F 19 = k := by rw [Flo 19 (by norm_num), h19]
  have F31 : F 31 = LAY + 28 + 18 * β := by rw [eF]; rfl
  have F32 : F 32 = lay.blkTy β := by rw [eF]; rfl
  unfold sr2lake5eFix
  -- 30: the block
  have A30 := eFind (S := S) (PB := PB) (D := D) (ν := ν) cx hm (ℓ := 30) (lk := 19) (e := 14)
    (k := k) (lay.off (·.fT)) a0.len (by norm_num) (by rw [a0.get 5 (by norm_num), fbF.f5])
    (by norm_num) (by rw [a0.get 1 (by norm_num), fbF.f1]) (by norm_num)
    (by rw [a0.get 19 (by norm_num), F19]) (by norm_num) (fun _ _ => rfl)
    (fun β' hβ' => sr2lake5_pow4 (sy.lt (by
      have := sr2lake5_ty_le lay (·.fT) hβ'; try simp only at this
      rw [eFT] at this; omega)))
    (sr2lake5_pow4 hnB) (sr2lake5_pow4 (sy.lt (by omega))) hB (by have := cx.hL; omega)
  rw [← eβ] at A30
  refine lett A30 ?_
  have a1 := a0.snoc (x := β) (by rw [eF]; try rfl)
  -- 31: the record base
  refine lett (add (add (rdP hm a1 (j := 1) (by norm_num) (by rw [Flo 1 (by norm_num), fb.f1])
      (by omega)) (c (addr hm (show 28 < PB by omega))) (addr hm (show LAY + 28 < PB by omega)))
    (mul (c (addr hm (show 18 < PB by omega))) (rdP hm a1 (j := 30) (by norm_num)
      (by rw [eF]; try rfl) (show β < PB by omega)) (addr hm (show 18 * β < PB by omega)))
    (addr hm hβB)) ?_
  have a2 := a1.snoc (x := LAY + 28 + 18 * β) (by rw [eF]; try rfl)
  -- 32: the block type
  refine lett (rec cx hm hβ (e := 0) (lr := 31) (x := lay.blkTy β) (by norm_num) (by rw [a2.len]; norm_num)
    (by rw [a2.get 31 (by norm_num), F31]) rfl hTY) ?_
  have a3 := a2.snoc (x := lay.blkTy β) (by rw [eF]; try rfl)
  -- 33: the local index
  refine lett (sub (rdY cx a3 (j := 19) (by norm_num) F19 (sy.lt (by omega)))
    (rec cx hm hβ (e := 14) (lr := 31) (x := lay.off (·.fT) β) (by norm_num) (by rw [a3.len]; norm_num)
      (by rw [a3.get 31 (by norm_num), F31]) rfl (sy.lt (show lay.off (·.fT) β ≤ Y by omega)))) ?_
  have a4 := a3.snoc (x := k - lay.off (·.fT) β) (by rw [eF]; try rfl)
  -- 34, 35: the local position
  have B34 := tbT (S := S) (PB := PB) (D := D) (ν := ν) cx sy lk
    (a4.lv hβ (by norm_num) F31 (by norm_num) F32) (sr2lake5gLP true)
    (show sr2lake5tLP K true ∈ sr2lake5Tabs K by simp [sr2lake5Tabs])
    (rdY cx a4 (j := 33) (by norm_num) (by rw [eF]; try rfl) (sy.lt (by omega))) hr
  have e34 : sr2lake5gLP true (lay.ty β) (k - lay.off (·.fT) β) = (sr2lake5XF lay k).1 := by
    rw [eX]; rfl
  rw [e34] at B34
  refine lett B34 ?_
  have a5 := a4.snoc (x := (sr2lake5XF lay k).1) (by rw [eF]; try rfl)
  have B35 := tbT (S := S) (PB := PB) (D := D) (ν := ν) cx sy lk
    (a5.lv hβ (by norm_num) F31 (by norm_num) F32) (sr2lake5gLI true)
    (show sr2lake5tLI K true ∈ sr2lake5Tabs K by simp [sr2lake5Tabs])
    (rdY cx a5 (j := 33) (by norm_num) (by rw [eF]; try rfl) (sy.lt (by omega))) hr
  have e35 : sr2lake5gLI true (lay.ty β) (k - lay.off (·.fT) β) = (sr2lake5XF lay k).2 := by
    rw [eX]; rfl
  rw [e35] at B35
  refine lett B35 ?_
  have a6 := a5.snoc (x := (sr2lake5XF lay k).2) (by rw [eF]; try rfl)
  exact fixB cx hm sy lk hY fbF a6 hβ (by rw [Flo 22 (by norm_num), h22]) hdx
    (by rw [Flo 26 (by norm_num), h26]) hlsR (by rw [Flo 29 (by norm_num), h29]) hlsD F31 F32
    (by rw [eF]; try rfl) (by rw [eX]; exact hx.1) (by rw [eF]; try rfl) (by rw [eX]; exact hx.2.1)

/-- **The fixed branch**: the REL entry of base code `c` at fixed target `k`. -/
theorem fix (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K) (hY : 10 ≤ Y) {f : ℕ → ℕ}
    (fb : Sr2lake5FB lay FR LAY f) {c k : ℕ} (a : Sr2lake5At f 30 env) (hc : c < sr2lagNTb lay)
    (h19 : f 19 = k) (hk : k < lay.FT) (h22 : f 22 = (sr2lagTbOf lay c).dx)
    (h26 : f 26 = (sr2lagTbOf lay c).lsR) (h29 : f 29 = (sr2lagTbOf lay c).lsD) :
    Sr2lake5G L W S PB D ν (sr2lake5eFix K) env (sr2lake4Rel φ c k) := by
  obtain ⟨t1, -, t3, -, t5, -⟩ := sr2lake5_tb_lt hc
  rw [← sr2lake5_FxB_rel φ c hk]
  exact fixA cx hm sy lk hY fb a h19 hk h22 t5 h26 t3 h29 t1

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


@[expose] public section


/-!
# W16(a) affine kind RAM, REL: the omitted branch (`ModSr2LayAffineKindRamRelVq`)

Prefix `sr2lake5`. The value identity `sr2lake5_OmB_rel` (the omitted-branch value is the REL
entry, via `sr2lake5_rel_O`) and the rule **`omi`** for `sr2lake5eOmi` (levels `30 … 36`, then
parts B, C, D): value `sr2lake4Rel φ c k` for `FT ≤ k < FT + OT`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

theorem sr2lake5_enc_genO (lay : Sr2lakLay) (β p' i' : ℕ) (hi : i' < 17) :
    (if sr2lake5gSR false (lay.ty β) (p' * 17 + i') = 1 then
      sr2lake4WT lay + lay.FS + lay.off (·.oS) β + sr2lake5gLX false (lay.ty β) (p' * 17 + i')
    else lay.FT + lay.off (·.oT) β + sr2lake5gLX false (lay.ty β) (p' * 17 + i')) =
      sr2lake5Enc lay false (β, p', i') := by
  unfold sr2lake5gSR sr2lake5gLX sr2lake5Enc
  rw [(sr2lake5_dm (Wb := 17) hi).1, (sr2lake5_dm (Wb := 17) hi).2]
  have e1 : sr2lake5TMs (lay.ty β) false = (lay.ty β).oM := rfl
  have e2 : sr2lake5Ms lay false β = (lay.ty β).oM := rfl
  rw [e1, e2]
  by_cases hb : ((lay.ty β).oM.getD p' 0).testBit i'
  · simp only [hb, if_true, sr2lake5OffL, sr2lake4WT, Bool.false_eq_true, if_false]
  · simp at hb; simp [hb, sr2lake5OffL]

theorem sr2lake5_OmD_enc (lay : Sr2lakLay) (φ : Sr2lakDig lay) (κD β q w : ℕ) :
    sr2lake5OmD lay φ κD β q w = sr2lake5Enc lay false (β,
      sr2lagPerm (lay.ty β).nO (sr2lagD φ (sr2lagOFix lay β κD)) q,
      (sr2lagAffInv (sr2lagAff (sr2lagD φ (sr2lagOFix lay β κD + 1 + q))) ((w : ℕ) : ZMod 17)).val) :=
  sr2lake5_enc_genO lay β _ _ (ZMod.val_lt _)

theorem sr2lake5_OmB_rel {lay : Sr2lakLay} (φ : Sr2lakDig lay) (c : ℕ) {k : ℕ} (hk1 : lay.FT ≤ k)
    (hk : k < lay.FT + lay.OT) :
    sr2lake5OmB lay φ (sr2lagTbOf lay c).lsR (sr2lagTbOf lay c).ltR (sr2lagTbOf lay c).lsD
      (sr2lagTbOf lay c).ltD (sr2lagTbOf lay c).dx (sr2lagTbOf lay c).dk
      (sr2lake5BO lay (k - lay.FT)) (sr2lake5XO lay (k - lay.FT)).1
      (sr2lake5XO lay (k - lay.FT)).2 = sr2lake4Rel φ c k := by
  rw [sr2lake5_rel_O φ c hk1 hk]
  unfold sr2lake5OmB sr2lake5OmC
  rw [sr2lake5_OmD_enc]
  rfl

namespace Sr2lake5G

variable {L Y : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {lay : Sr2lakLay} {φ : Sr2lakDig lay} {FR LAY : ℕ} {K : Sr2lake5K}

set_option maxHeartbeats 1000000 in
/-- **The omitted branch, part A.** -/
theorem omiA (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K) (hY : 10 ≤ Y)
    (hJ : lay.JT ≤ lay.dX + lay.SP) {f : ℕ → ℕ}
    (fb : Sr2lake5FB lay FR LAY f) {k lsR ltR lsD ltD dx dk : ℕ} (a : Sr2lake5At f 30 env)
    (h19 : f 19 = k) (hk1 : lay.FT ≤ k) (hk : k < lay.FT + lay.OT)
    (h20 : f 20 = dk) (hdk : dk < 17 ^ lay.dZ) (h22 : f 22 = dx)
    (hdx : dx < 17 ^ lay.dX) (h24 : f 24 = ltR) (hltR : ltR < lay.labT) (h26 : f 26 = lsR)
    (hlsR : lsR < lay.labS) (h28 : f 28 = ltD) (hltD : ltD < lay.labT) (h29 : f 29 = lsD)
    (hlsD : lsD < lay.labS) :
    Sr2lake5G L W S PB D ν (sr2lake5eOmi K) env
      (sr2lake5OmB lay φ lsR ltR lsD ltD dx dk (sr2lake5BO lay (k - lay.FT))
        (sr2lake5XO lay (k - lay.FT)).1 (sr2lake5XO lay (k - lay.FT)).2) := by
  have hsz := sy.sz
  unfold sr2lakqSz at hsz
  obtain ⟨hSt1, hSt2, hSt3⟩ := sr2lake5_St sy lk
  have hk' : k - lay.FT < lay.OT := by omega
  obtain ⟨hβ, hXm, -⟩ := sr2lake5_posO (lay := lay) hk'
  obtain ⟨-, hk1', hk2⟩ := sr2lake5_find_mem (lay.off (·.oT)) (sr2lake5_off_zero _)
    (show k - lay.FT < lay.off (·.oT) lay.nB from hk')
  rw [sr2lake5_off_succ] at hk2
  have hx := (sr2lake5_loc_mem _ _ _ _).1 hXm
  obtain ⟨β, eβ⟩ : ∃ x, x = sr2lake5BO lay (k - lay.FT) := ⟨_, rfl⟩
  have eX : sr2lake5XO lay (k - lay.FT) = (sr2lake5Loc (lay.ty β).oM false).getD
      (k - lay.FT - lay.off (·.oT) β) (0, 0) := by unfold sr2lake5XO; rw [← eβ]
  rw [← eβ] at hβ hx ⊢
  change β = sr2lake5Find (lay.off (·.oT)) (k - lay.FT) lay.nB at eβ
  rw [← eβ] at hk1' hk2
  change lay.off (·.oT) β ≤ k - lay.FT at hk1'
  change k - lay.FT < lay.off (·.oT) β + (lay.ty β).oT at hk2
  have hWY := sy.WbY lk hβ
  have hT := lk.bt β hβ
  have hStY := sy.StY hT
  have hnO : (lay.ty β).nO ≤ K.Wb := by have := lk.nO _ hT; rwa [← lk.ty β hβ] at this
  have hoT : (lay.ty β).oT ≤ 17 * (lay.ty β).nO := by
    show 17 * (lay.ty β).nO - (lay.ty β).oS ≤ _; omega
  have hr : k - lay.FT - lay.off (·.oT) β < K.St := by omega
  have hOTY := sy.OT
  have hFTY := sy.FT
  have hoT' : lay.off (·.oT) β ≤ Y :=
    le_trans (le_trans (Nat.le_add_right _ _) (sr2lake5_ty_le lay (·.oT) hβ)) sy.OT
  have hnB : lay.nB < 2 ^ Y := sy.lt (by omega)
  have hB := hm.layB
  have hβB : LAY + 28 + 18 * β < PB := by omega
  have hTY : lay.blkTy β < 2 ^ Y := sy.lt (by have := sy.nTSt; nlinarith)
  -- the levels
  obtain ⟨F, eF⟩ : ∃ F, F = sr2lake5Ext f 30 [k - lay.FT, β, LAY + 28 + 18 * β, lay.blkTy β,
      k - lay.FT - lay.off (·.oT) β, (sr2lake5XO lay (k - lay.FT)).1,
      (sr2lake5XO lay (k - lay.FT)).2] := ⟨_, rfl⟩
  have a0 : Sr2lake5At F 30 env := eF ▸ a.ext _
  have fbF : Sr2lake5FB lay FR LAY F := eF ▸ fb.ext (by norm_num) _
  have Flo : ∀ j, j < 30 → F j = f j := fun j hj => by rw [eF, sr2lake5_ext_lo hj]
  have F19 : F 19 = k := by rw [Flo 19 (by norm_num), h19]
  have F32 : F 32 = LAY + 28 + 18 * β := by rw [eF]; try rfl
  have F33 : F 33 = lay.blkTy β := by rw [eF]; try rfl
  unfold sr2lake5eOmi
  -- 30: the omitted target index
  have hkY : k < 2 ^ Y := by have := sr2lake5_4Y hY; omega
  refine lett (sub (rdY cx a0 (j := 19) (by norm_num) F19 hkY)
    (rdY cx a0 (j := 9) (by norm_num) fbF.f9 (sy.lt hFTY))) ?_
  have a1 := a0.snoc (x := k - lay.FT) (by rw [eF]; try rfl)
  -- 31: the block
  have A31 := eFind (S := S) (PB := PB) (D := D) (ν := ν) cx hm (ℓ := 31) (lk := 30) (e := 15)
    (k := k - lay.FT) (lay.off (·.oT)) a1.len (by norm_num)
    (by rw [a1.get 5 (by norm_num), fbF.f5])
    (by norm_num) (by rw [a1.get 1 (by norm_num), fbF.f1]) (by norm_num)
    (by rw [a1.get 30 (by norm_num), eF]; try rfl) (by norm_num) (fun _ _ => rfl)
    (fun β' hβ' => sr2lake5_pow4 (sy.lt (le_trans (le_trans (Nat.le_add_right _ _)
      (sr2lake5_ty_le lay (·.oT) hβ')) sy.OT)))
    (sr2lake5_pow4 hnB) (sr2lake5_pow4 (sy.lt (by omega))) hB (by have := cx.hL; omega)
  rw [← eβ] at A31
  refine lett A31 ?_
  have a2 := a1.snoc (x := β) (by rw [eF]; try rfl)
  -- 32: the record base
  refine lett (add (add (rdP hm a2 (j := 1) (by norm_num) (by rw [Flo 1 (by norm_num), fb.f1])
      (by omega)) (c (addr hm (show 28 < PB by omega))) (addr hm (show LAY + 28 < PB by omega)))
    (mul (c (addr hm (show 18 < PB by omega))) (rdP hm a2 (j := 31) (y := β) (by norm_num)
      (by rw [eF]; try rfl) (show β < PB by omega)) (addr hm (show 18 * β < PB by omega)))
    (addr hm hβB)) ?_
  have a3 := a2.snoc (x := LAY + 28 + 18 * β) (by rw [eF]; try rfl)
  -- 33: the block type
  refine lett (rec cx hm hβ (e := 0) (lr := 32) (x := lay.blkTy β) (by norm_num) (by rw [a3.len]; norm_num)
    (by rw [a3.get 32 (by norm_num), F32]) rfl hTY) ?_
  have a4 := a3.snoc (x := lay.blkTy β) (by rw [eF]; try rfl)
  -- 34: the local index
  refine lett (sub (rdY cx a4 (j := 30) (y := k - lay.FT) (by norm_num) (by rw [eF]; try rfl)
      (sy.lt (by omega)))
    (rec cx hm hβ (e := 15) (lr := 32) (x := lay.off (·.oT) β) (by norm_num) (by rw [a4.len]; norm_num)
      (by rw [a4.get 32 (by norm_num), F32]) rfl (sy.lt hoT'))) ?_
  have a5 := a4.snoc (x := k - lay.FT - lay.off (·.oT) β) (by rw [eF]; try rfl)
  -- 35, 36: the local position
  have B35 := tbT (S := S) (PB := PB) (D := D) (ν := ν) cx sy lk
    (a5.lv hβ (by norm_num) F32 (by norm_num) F33) (sr2lake5gLP false)
    (show sr2lake5tLP K false ∈ sr2lake5Tabs K by simp [sr2lake5Tabs])
    (rdY cx a5 (j := 34) (y := k - lay.FT - lay.off (·.oT) β) (by norm_num) (by rw [eF]; try rfl)
      (sy.lt (by omega))) hr
  have e35 : sr2lake5gLP false (lay.ty β) (k - lay.FT - lay.off (·.oT) β) =
      (sr2lake5XO lay (k - lay.FT)).1 := by rw [eX]; rfl
  rw [e35] at B35
  refine lett B35 ?_
  have a6 := a5.snoc (x := (sr2lake5XO lay (k - lay.FT)).1) (by rw [eF]; try rfl)
  have B36 := tbT (S := S) (PB := PB) (D := D) (ν := ν) cx sy lk
    (a6.lv hβ (by norm_num) F32 (by norm_num) F33) (sr2lake5gLI false)
    (show sr2lake5tLI K false ∈ sr2lake5Tabs K by simp [sr2lake5Tabs])
    (rdY cx a6 (j := 34) (y := k - lay.FT - lay.off (·.oT) β) (by norm_num) (by rw [eF]; try rfl)
      (sy.lt (by omega))) hr
  have e36 : sr2lake5gLI false (lay.ty β) (k - lay.FT - lay.off (·.oT) β) =
      (sr2lake5XO lay (k - lay.FT)).2 := by rw [eX]; rfl
  rw [e36] at B36
  refine lett B36 ?_
  have a7 := a6.snoc (x := (sr2lake5XO lay (k - lay.FT)).2) (by rw [eF]; try rfl)
  exact omiB cx hm sy lk hY hJ fbF a7 hβ (by rw [Flo 20 (by norm_num), h20]) hdk
    (by rw [Flo 22 (by norm_num), h22]) hdx (by rw [Flo 24 (by norm_num), h24]) hltR
    (by rw [Flo 26 (by norm_num), h26]) hlsR (by rw [Flo 28 (by norm_num), h28]) hltD
    (by rw [Flo 29 (by norm_num), h29]) hlsD F32 F33
    (by rw [eF]; try rfl) (by rw [eX]; exact hx.1) (by rw [eF]; try rfl) (by rw [eX]; exact hx.2.1)

/-- **The omitted branch**: the REL entry of base code `c` at omitted target `k`. -/
theorem omi (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K) (hY : 10 ≤ Y)
    (hJ : lay.JT ≤ lay.dX + lay.SP) {f : ℕ → ℕ}
    (fb : Sr2lake5FB lay FR LAY f) {c k : ℕ} (a : Sr2lake5At f 30 env) (hc : c < sr2lagNTb lay)
    (h19 : f 19 = k) (hk1 : lay.FT ≤ k) (hk : k < lay.FT + lay.OT)
    (h20 : f 20 = (sr2lagTbOf lay c).dk) (h22 : f 22 = (sr2lagTbOf lay c).dx)
    (h24 : f 24 = (sr2lagTbOf lay c).ltR) (h26 : f 26 = (sr2lagTbOf lay c).lsR)
    (h28 : f 28 = (sr2lagTbOf lay c).ltD) (h29 : f 29 = (sr2lagTbOf lay c).lsD) :
    Sr2lake5G L W S PB D ν (sr2lake5eOmi K) env (sr2lake4Rel φ c k) := by
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := sr2lake5_tb_lt hc
  rw [← sr2lake5_OmB_rel φ c hk1 hk]
  exact omiA cx hm sy lk hY hJ fb a h19 hk1 hk h20 t6 h22 t5 h24 t4 h26 t3 h28 t2 h29 t1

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


@[expose] public section


/-!
# W16(a) affine kind RAM, REL: the block-type row and the REL row (`ModSr2LayAffineKindRamRelVr`)

Prefix `sr2lake5`. The rule `gt` for `sr2lake5eGT` (value `sr2lake4GT lay (I − M)`) and the rule
`rel` for `sr2lake5eRel` (decode `I = c·WT + k` and the base tuple of `c`; value
`sr2lake4Rel φ (I / WT) (I % WT)`), at env length `18`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The top levels: `I` at `3`, `17^dX, 17^dZ, labS, labT` at `13 … 16`, `M = NTb·WT` at `17`. -/
structure Sr2lake5FT (lay : Sr2lakLay) (I : ℕ) (f : ℕ → ℕ) : Prop where
  f3 : f 3 = I
  f13 : f 13 = 17 ^ lay.dX
  f14 : f 14 = 17 ^ lay.dZ
  f15 : f 15 = lay.labS
  f16 : f 16 = lay.labT
  f17 : f 17 = sr2lagNTb lay * sr2lake4WT lay

theorem sr2lake5_ext_n {f : ℕ → ℕ} {n x : ℕ} {L : List ℕ} : sr2lake5Ext f n (x :: L) n = x := by
  have := sr2lake5_ext_hi (f := f) (n := n) (L := x :: L) 0
  simpa using this

theorem Sr2lake5FT.ext {lay : Sr2lakLay} {I : ℕ} {f : ℕ → ℕ} (h : Sr2lake5FT lay I f) {n : ℕ}
    (hn : 18 ≤ n) (L : List ℕ) : Sr2lake5FT lay I (sr2lake5Ext f n L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [sr2lake5_ext_lo (by omega)]
  exacts [h.f3, h.f13, h.f14, h.f15, h.f16, h.f17]

theorem sr2lake5_lab_le (lay : Sr2lakLay) : lay.labS ≤ sr2lagNTb lay ∧ lay.labT ≤ sr2lagNTb lay := by
  have hS := sr2lalb_labS_pos lay
  have hT := sr2lalb_labT_pos lay
  have h1 : 1 ≤ lay.labT * lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ :=
    Nat.one_le_iff_ne_zero.2 (by positivity)
  have h2 : 1 ≤ lay.labS * lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ :=
    Nat.one_le_iff_ne_zero.2 (by positivity)
  unfold sr2lagNTb
  constructor
  · calc lay.labS = lay.labS * 1 := by ring
      _ ≤ lay.labS * (lay.labT * lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ) :=
        Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  · calc lay.labT = lay.labT * 1 := by ring
      _ ≤ lay.labT * (lay.labS * lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ) :=
        Nat.mul_le_mul_left _ h2
      _ = _ := by ring

theorem sr2lake5_GT_eq (lay : Sr2lakLay) {g : ℕ} (hg : g < sr2lake4WT lay) :
    sr2lake4GT lay g = if g < lay.FT then lay.blkTy (sr2lake5BF lay g)
      else lay.blkTy (sr2lake5BO lay (g - lay.FT)) := by
  unfold sr2lake4GT
  split_ifs with h
  · rw [(sr2lake5_posF (lay := lay) h).2.2]
  · rw [(sr2lake5_posO (lay := lay) (k := g - lay.FT) (by unfold sr2lake4WT at hg; omega)).2.2]

namespace Sr2lake5G

variable {L Y : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {lay : Sr2lakLay} {φ : Sr2lakDig lay} {FR LAY : ℕ} {K : Sr2lake5K}

theorem rdA (cx : Sr2lake5Cx L (4 * Y) W) {f : ℕ → ℕ} {n j y : ℕ} (a : Sr2lake5At f n env)
    (xs : List ℕ) (hj : j < n) (hy : f j = y) (h : y < 2 ^ Y) :
    Sr2lake5G L W S PB D ν (.v j) (env ++ xs) y :=
  vY cx (by simp [a.len]; omega) (by rw [sr2lake5_gA _ (by rw [a.len]; exact hj), a.get j hj, hy]) h

/-- The block type of the block found at level `lβ` (env length `lβ + 1`). -/
theorem blkT (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) {f : ℕ → ℕ} (fb : Sr2lake5FB lay FR LAY f) {n β : ℕ}
    (a : Sr2lake5At f (n + 1) env) (hn : 1 < n) (hv : f n = β) (hβ : β < lay.nB)
    (hT : lay.blkTy β < 2 ^ Y) :
    Sr2lake5G L W S PB D ν (.ld (sr2lake5eRB n)) env (lay.blkTy β) := by
  have hB := hm.layB
  have hidx : Sr2lake5G L W S PB D ν (sr2lake5eRB n) env (LAY + 28 + 18 * β) :=
    add (add (rdP hm a (j := 1) (by omega) fb.f1 (by omega)) (c (addr hm (show 28 < PB by omega)))
      (addr hm (show LAY + 28 < PB by omega)))
      (mul (c (addr hm (show 18 < PB by omega))) (rdP hm a (j := n) (by omega) hv
        (show β < PB by omega)) (addr hm (show 18 * β < PB by omega))) (addr hm (by omega))
  exact ldBlk (e := 0) cx hm hidx (by ring) hβ (by norm_num)
    (show (sr2lakqBlk lay β).getD 0 0 < 2 ^ (4 * Y) from sr2lake5_pow4 hT)

set_option maxHeartbeats 1000000 in
/-- **The block-type row.** -/
theorem gt (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K) (hY : 10 ≤ Y) {f : ℕ → ℕ}
    (fb : Sr2lake5FB lay FR LAY f) {I : ℕ} (ft : Sr2lake5FT lay I f) (a : Sr2lake5At f 18 env)
    (h1 : sr2lagNTb lay * sr2lake4WT lay ≤ I)
    (h2 : I < sr2lagNTb lay * sr2lake4WT lay + sr2lake4WT lay) :
    Sr2lake5G L W S PB D ν sr2lake5eGT env (sr2lake4GT lay (I - sr2lagNTb lay * sr2lake4WT lay)) := by
  have hsz := sy.sz
  unfold sr2lakqSz at hsz
  have hNT := sy.NT
  have hFTY := sy.FT
  have hOTY := sy.OT
  have h4Y := sr2lake5_4Y hY
  have hWT : sr2lake4WT lay < 2 ^ Y := by unfold sr2lake4WT; omega
  have hM : sr2lagNTb lay * sr2lake4WT lay < 2 ^ Y := by
    have : sr2lagNTb lay * (sr2lake4WT lay + 1) = sr2lagNTb lay * sr2lake4WT lay + sr2lagNTb lay :=
      by ring
    omega
  have hI4 : I < 2 ^ (4 * Y) := lt_of_lt_of_le h2 (sr2lake5_add4 hM hWT).le
  obtain ⟨g, eg⟩ : ∃ x, x = I - sr2lagNTb lay * sr2lake4WT lay := ⟨_, rfl⟩
  rw [← eg]
  have hg : g < sr2lake4WT lay := by omega
  rw [sr2lake5_GT_eq lay hg]
  have hnB : lay.nB < 2 ^ Y := sy.lt (by omega)
  have hB := hm.layB
  obtain ⟨-, hSt2, -⟩ := sr2lake5_St sy lk
  have hW1 := sy.Wb1
  have hnT : K.nT ≤ K.nT * K.St := Nat.le_mul_of_pos_right _ (by omega)
  have hnTY := sy.nTSt
  have hTY : ∀ β, β < lay.nB → lay.blkTy β < 2 ^ Y := fun β hβ =>
    sy.lt (by have := lk.bt β hβ; omega)
  unfold sr2lake5eGT
  have A18 := sub (S := S) (PB := PB) (D := D) (ν := ν) (rdK cx a (j := 3) (by norm_num) ft.f3 hI4)
    (rdK cx a (j := 17) (by norm_num) ft.f17 (sr2lake5_pow4 hM))
  rw [← eg] at A18
  refine lett A18 ?_
  have a1 := (a.ext [g]).snoc (x := g) sr2lake5_ext_n
  have fb1 := fb.ext (n := 18) (by norm_num) [g]
  have hg' : g < 2 ^ Y := by omega
  refine Sr2lake5G.lt (rdY cx a1 (j := 18) (by norm_num) sr2lake5_ext_n hg')
    (rdY cx a1 (j := 9) (by norm_num) fb1.f9 (sy.lt hFTY)) (fun h => ?_) (fun h => ?_)
  · have hβ := (sr2lake5_posF (lay := lay) h).1
    have A := eFind (S := S) (PB := PB) (D := D) (ν := ν) cx hm (ℓ := 19) (lk := 18) (e := 14)
      (k := g) (lay.off (·.fT)) a1.len (by norm_num) (by rw [a1.get 5 (by norm_num), fb1.f5])
      (by norm_num) (by rw [a1.get 1 (by norm_num), fb1.f1]) (by norm_num)
      (by rw [a1.get 18 (by norm_num), sr2lake5_ext_n]) (by norm_num) (fun _ _ => rfl)
      (fun β' hβ' => sr2lake5_pow4 (sy.lt (le_trans (le_trans (Nat.le_add_right _ _)
        (sr2lake5_ty_le lay (·.fT) hβ')) sy.FT)))
      (sr2lake5_pow4 hnB) (sr2lake5_pow4 hg') hB (by have := cx.hL; omega)
    refine lett A ?_
    have a2 := (a1.ext [sr2lake5BF lay g]).snoc (x := sr2lake5BF lay g)
      sr2lake5_ext_n
    exact blkT cx hm sy (fb1.ext (n := 19) (by norm_num) _) a2 (by norm_num)
      sr2lake5_ext_n hβ (hTY _ hβ)
  · have hk' : g - lay.FT < lay.OT := by unfold sr2lake4WT at hg; omega
    have hβ := (sr2lake5_posO (lay := lay) hk').1
    refine lett (sub (rdY cx a1 (j := 18) (by norm_num) sr2lake5_ext_n hg')
      (rdY cx a1 (j := 9) (by norm_num) fb1.f9 (sy.lt hFTY))) ?_
    have a2 := (a1.ext [g - lay.FT]).snoc (x := g - lay.FT) sr2lake5_ext_n
    have fb2 := fb1.ext (n := 19) (by norm_num) [g - lay.FT]
    have A := eFind (S := S) (PB := PB) (D := D) (ν := ν) cx hm (ℓ := 20) (lk := 19) (e := 15)
      (k := g - lay.FT) (lay.off (·.oT)) a2.len (by norm_num) (by rw [a2.get 5 (by norm_num), fb2.f5])
      (by norm_num) (by rw [a2.get 1 (by norm_num), fb2.f1]) (by norm_num)
      (by rw [a2.get 19 (by norm_num), sr2lake5_ext_n]) (by norm_num) (fun _ _ => rfl)
      (fun β' hβ' => sr2lake5_pow4 (sy.lt (le_trans (le_trans (Nat.le_add_right _ _)
        (sr2lake5_ty_le lay (·.oT) hβ')) sy.OT)))
      (sr2lake5_pow4 hnB) (sr2lake5_pow4 (by omega)) hB (by have := cx.hL; omega)
    refine lett A ?_
    have a3 := (a2.ext [sr2lake5BO lay (g - lay.FT)]).snoc (x := sr2lake5BO lay (g - lay.FT))
      sr2lake5_ext_n
    exact blkT cx hm sy (fb2.ext (n := 20) (by norm_num) _) a3 (by norm_num)
      sr2lake5_ext_n hβ (hTY _ hβ)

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


@[expose] public section


/-!
# W16(a) affine kind RAM, REL: the REL row (`ModSr2LayAffineKindRamRelVs`)

Prefix `sr2lake5`. The rule `rel` for `sr2lake5eRel` (env length `18`): decode `I = c·WT + k`
and the base tuple of `c` (levels `18 … 29`), then the fixed or omitted branch. Value
`sr2lake4Rel φ (I / WT) (I % WT)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

namespace Sr2lake5G

variable {L Y : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
  {lay : Sr2lakLay} {φ : Sr2lakDig lay} {FR LAY : ℕ} {K : Sr2lake5K}

/-- One quotient step `v_i / v_j` at level `n`. -/
theorem dstep (cx : Sr2lake5Cx L (4 * Y) W) {f : ℕ → ℕ} {n i j x y : ℕ}
    (a : Sr2lake5At f n env) (hi : i < n) (hj : j < n) (hx : f i = x) (hy : f j = y)
    (h1 : 1 ≤ y) (hxY : x < 2 ^ Y) (hyY : y < 2 ^ Y) :
    Sr2lake5G L W S PB D ν (sr2lake5eDiv n (.v i) (.v j)) env (x / y) :=
  divY cx a.len (rdY cx a hi hx hxY) (rdA cx a [x] hj hy hyY) h1 hxY hyY

/-- One remainder step `v_i % v_j` at level `n`. -/
theorem mstep (cx : Sr2lake5Cx L (4 * Y) W) {f : ℕ → ℕ} {n i j x y : ℕ}
    (a : Sr2lake5At f n env) (hi : i < n) (hj : j < n) (hx : f i = x) (hy : f j = y)
    (h1 : 1 ≤ y) (hxY : x < 2 ^ Y) (hyY : y < 2 ^ Y) :
    Sr2lake5G L W S PB D ν (sr2lake5eMod n (.v i) (.v j)) env (x % y) :=
  modY cx a.len (rdY cx a hi hx hxY) (rdA cx a [x] hj hy hyY) h1 hxY hyY

set_option maxHeartbeats 1000000 in
/-- **The REL row.** -/
theorem rel (cx : Sr2lake5Cx L (4 * Y) W) (hm : Sr2lake5M lay φ S PB W ν FR LAY)
    (sy : Sr2lake5Sy lay K Y) (lk : Sr2lake5LK lay K) (hY : 10 ≤ Y)
    (hJ : lay.JT ≤ lay.dX + lay.SP) {f : ℕ → ℕ} (fb : Sr2lake5FB lay FR LAY f) {I : ℕ}
    (ft : Sr2lake5FT lay I f) (a : Sr2lake5At f 18 env)
    (h2 : I < sr2lagNTb lay * sr2lake4WT lay) :
    Sr2lake5G L W S PB D ν (sr2lake5eRel K) env
      (sr2lake4Rel φ (I / sr2lake4WT lay) (I % sr2lake4WT lay)) := by
  have hNT := sy.NT
  have hNTb := sy.NTb
  have hM : sr2lagNTb lay * sr2lake4WT lay < 2 ^ Y := by
    have : sr2lagNTb lay * (sr2lake4WT lay + 1) = sr2lagNTb lay * sr2lake4WT lay + sr2lagNTb lay :=
      by ring
    omega
  have hIY : I < 2 ^ Y := by omega
  have hWT1 : 1 ≤ sr2lake4WT lay := by
    rcases Nat.eq_zero_or_pos (sr2lake4WT lay) with h | h
    · rw [h, Nat.mul_zero] at h2; omega
    · exact h
  have hWTY : sr2lake4WT lay < 2 ^ Y := by
    have := sy.FT; have := sy.OT; have := sr2lake5_4Y hY; unfold sr2lake4WT; omega
  have hc : I / sr2lake4WT lay < sr2lagNTb lay := (Nat.div_lt_iff_lt_mul (by omega)).2 h2
  have hk : I % sr2lake4WT lay < sr2lake4WT lay := Nat.mod_lt _ (by omega)
  obtain ⟨hX, hZ⟩ := sr2lake5_17dXZ lay
  obtain ⟨hlS, hlT⟩ := sr2lake5_lab_le lay
  have hS := sr2lalb_labS_pos lay
  have hT := sr2lalb_labT_pos lay
  have hX1 : 1 ≤ 17 ^ lay.dX := Nat.one_le_pow _ _ (by norm_num)
  have hZ1 : 1 ≤ 17 ^ lay.dZ := Nat.one_le_pow _ _ (by norm_num)
  -- the values
  obtain ⟨c, ec⟩ : ∃ x, x = I / sr2lake4WT lay := ⟨_, rfl⟩
  obtain ⟨k, ek⟩ : ∃ x, x = I % sr2lake4WT lay := ⟨_, rfl⟩
  obtain ⟨dk, edk⟩ : ∃ x, x = c % 17 ^ lay.dZ := ⟨_, rfl⟩
  obtain ⟨c1, ec1⟩ : ∃ x, x = c / 17 ^ lay.dZ := ⟨_, rfl⟩
  obtain ⟨dx, edx⟩ : ∃ x, x = c1 % 17 ^ lay.dX := ⟨_, rfl⟩
  obtain ⟨c2, ec2⟩ : ∃ x, x = c1 / 17 ^ lay.dX := ⟨_, rfl⟩
  obtain ⟨ltR, eltR⟩ : ∃ x, x = c2 % lay.labT := ⟨_, rfl⟩
  obtain ⟨c3, ec3⟩ : ∃ x, x = c2 / lay.labT := ⟨_, rfl⟩
  obtain ⟨lsR, elsR⟩ : ∃ x, x = c3 % lay.labS := ⟨_, rfl⟩
  obtain ⟨c4, ec4⟩ : ∃ x, x = c3 / lay.labS := ⟨_, rfl⟩
  obtain ⟨ltD, eltD⟩ : ∃ x, x = c4 % lay.labT := ⟨_, rfl⟩
  obtain ⟨lsD, elsD⟩ : ∃ x, x = c4 / lay.labT := ⟨_, rfl⟩
  rw [← ec, ← ek]
  rw [← ec] at hc
  rw [← ek] at hk
  have hcY : c < 2 ^ Y := by omega
  have hc1 : c1 < 2 ^ Y := lt_of_le_of_lt (ec1 ▸ Nat.div_le_self _ _) hcY
  have hc2 : c2 < 2 ^ Y := lt_of_le_of_lt (ec2 ▸ Nat.div_le_self _ _) hc1
  have hc3 : c3 < 2 ^ Y := lt_of_le_of_lt (ec3 ▸ Nat.div_le_self _ _) hc2
  have hc4 : c4 < 2 ^ Y := lt_of_le_of_lt (ec4 ▸ Nat.div_le_self _ _) hc3
  have hkY : k < 2 ^ Y := by omega
  -- the base tuple
  have t20 : (sr2lagTbOf lay c).dk = dk := by rw [edk]; rfl
  have t22 : (sr2lagTbOf lay c).dx = dx := by rw [edx, ec1]; rfl
  have t24 : (sr2lagTbOf lay c).ltR = ltR := by rw [eltR, ec2, ec1]; rfl
  have t26 : (sr2lagTbOf lay c).lsR = lsR := by rw [elsR, ec3, ec2, ec1]; rfl
  have t28 : (sr2lagTbOf lay c).ltD = ltD := by rw [eltD, ec4, ec3, ec2, ec1]; rfl
  have t29 : (sr2lagTbOf lay c).lsD = lsD := by rw [elsD, ec4, ec3, ec2, ec1]; rfl
  -- the levels
  obtain ⟨F, eF⟩ : ∃ F, F = sr2lake5Ext f 18 [c, k, dk, c1, dx, c2, ltR, c3, lsR, c4, ltD, lsD] :=
    ⟨_, rfl⟩
  have a0 : Sr2lake5At F 18 env := eF ▸ a.ext _
  have fbF : Sr2lake5FB lay FR LAY F := eF ▸ fb.ext (by norm_num) _
  have ftF : Sr2lake5FT lay I F := eF ▸ ft.ext (by norm_num) _
  unfold sr2lake5eRel
  -- 18, 19
  have A18 := dstep (S := S) (PB := PB) (D := D) (ν := ν) cx a0 (i := 3) (j := 12) (by norm_num)
    (by norm_num) ftF.f3 fbF.f12 hWT1 hIY hWTY
  rw [← ec] at A18
  refine lett A18 ?_
  have a1 := a0.snoc (x := c) (by rw [eF]; try rfl)
  have A19 := mstep (S := S) (PB := PB) (D := D) (ν := ν) cx a1 (i := 3) (j := 12) (by norm_num)
    (by norm_num) ftF.f3 fbF.f12 hWT1 hIY hWTY
  rw [← ek] at A19
  refine lett A19 ?_
  have a2 := a1.snoc (x := k) (by rw [eF]; try rfl)
  -- 20, 21
  have A20 := mstep (S := S) (PB := PB) (D := D) (ν := ν) cx a2 (i := 18) (j := 14) (x := c)
    (by norm_num) (by norm_num) (by rw [eF]; try rfl) ftF.f14 hZ1 hcY (by omega)
  rw [← edk] at A20
  refine lett A20 ?_
  have a3 := a2.snoc (x := dk) (by rw [eF]; try rfl)
  have A21 := dstep (S := S) (PB := PB) (D := D) (ν := ν) cx a3 (i := 18) (j := 14) (x := c)
    (by norm_num) (by norm_num) (by rw [eF]; try rfl) ftF.f14 hZ1 hcY (by omega)
  rw [← ec1] at A21
  refine lett A21 ?_
  have a4 := a3.snoc (x := c1) (by rw [eF]; try rfl)
  -- 22, 23
  have A22 := mstep (S := S) (PB := PB) (D := D) (ν := ν) cx a4 (i := 21) (j := 13) (x := c1)
    (by norm_num) (by norm_num) (by rw [eF]; try rfl) ftF.f13 hX1 hc1 (by omega)
  rw [← edx] at A22
  refine lett A22 ?_
  have a5 := a4.snoc (x := dx) (by rw [eF]; try rfl)
  have A23 := dstep (S := S) (PB := PB) (D := D) (ν := ν) cx a5 (i := 21) (j := 13) (x := c1)
    (by norm_num) (by norm_num) (by rw [eF]; try rfl) ftF.f13 hX1 hc1 (by omega)
  rw [← ec2] at A23
  refine lett A23 ?_
  have a6 := a5.snoc (x := c2) (by rw [eF]; try rfl)
  -- 24, 25
  have A24 := mstep (S := S) (PB := PB) (D := D) (ν := ν) cx a6 (i := 23) (j := 16) (x := c2)
    (by norm_num) (by norm_num) (by rw [eF]; try rfl) ftF.f16 hT hc2 (by omega)
  rw [← eltR] at A24
  refine lett A24 ?_
  have a7 := a6.snoc (x := ltR) (by rw [eF]; try rfl)
  have A25 := dstep (S := S) (PB := PB) (D := D) (ν := ν) cx a7 (i := 23) (j := 16) (x := c2)
    (by norm_num) (by norm_num) (by rw [eF]; try rfl) ftF.f16 hT hc2 (by omega)
  rw [← ec3] at A25
  refine lett A25 ?_
  have a8 := a7.snoc (x := c3) (by rw [eF]; try rfl)
  -- 26, 27
  have A26 := mstep (S := S) (PB := PB) (D := D) (ν := ν) cx a8 (i := 25) (j := 15) (x := c3)
    (by norm_num) (by norm_num) (by rw [eF]; try rfl) ftF.f15 hS hc3 (by omega)
  rw [← elsR] at A26
  refine lett A26 ?_
  have a9 := a8.snoc (x := lsR) (by rw [eF]; try rfl)
  have A27 := dstep (S := S) (PB := PB) (D := D) (ν := ν) cx a9 (i := 25) (j := 15) (x := c3)
    (by norm_num) (by norm_num) (by rw [eF]; try rfl) ftF.f15 hS hc3 (by omega)
  rw [← ec4] at A27
  refine lett A27 ?_
  have a10 := a9.snoc (x := c4) (by rw [eF]; try rfl)
  -- 28, 29
  have A28 := mstep (S := S) (PB := PB) (D := D) (ν := ν) cx a10 (i := 27) (j := 16) (x := c4)
    (by norm_num) (by norm_num) (by rw [eF]; try rfl) ftF.f16 hT hc4 (by omega)
  rw [← eltD] at A28
  refine lett A28 ?_
  have a11 := a10.snoc (x := ltD) (by rw [eF]; try rfl)
  have A29 := dstep (S := S) (PB := PB) (D := D) (ν := ν) cx a11 (i := 27) (j := 16) (x := c4)
    (by norm_num) (by norm_num) (by rw [eF]; try rfl) ftF.f16 hT hc4 (by omega)
  rw [← elsD] at A29
  refine lett A29 ?_
  have a12 := a11.snoc (x := lsD) (by rw [eF]; try rfl)
  -- the branch
  rw [show sr2lake4Rel φ c k = if k < lay.FT then sr2lake4Rel φ c k else sr2lake4Rel φ c k
    from (ite_self _).symm]
  refine Sr2lake5G.lt (rdY cx a12 (j := 19) (y := k) (by norm_num) (by rw [eF]; try rfl) hkY)
    (rdY cx a12 (j := 9) (by norm_num) fbF.f9 (sy.lt sy.FT)) (fun h => ?_) (fun h => ?_)
  · exact fix cx hm sy lk hY fbF a12 hc (by rw [eF]; try rfl) h
      (by rw [t22, eF]; try rfl) (by rw [t26, eF]; try rfl) (by rw [t29, eF]; try rfl)
  · have hk' : k < lay.FT + lay.OT := hk
    exact omi cx hm sy lk hY hJ fbF a12 hc (by rw [eF]; try rfl) (by omega) hk'
      (by rw [t20, eF]; try rfl) (by rw [t22, eF]; try rfl) (by rw [t24, eF]; try rfl)
      (by rw [t26, eF]; try rfl) (by rw [t28, eF]; try rfl) (by rw [t29, eF]; try rfl)

end Sr2lake5G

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
# Shared-rows 2.8532298: kind RAM library, the edge pass values (`ModSr2LayKindRamLibTupsAdW`)

Prefix `sr2lkrta`. Pure math linking the edge-pass fills (ER, EN: AdU; E9: AdV) to the core's
labelled edge table `sr2lkrtEd` for the labelling `lab = sr2lvlLab g sigOf π v₀ j₀`:
* `sr2lkrtaEd5 lab lst q t`: the wEdges words `(v', j, v, a, etup)` of edge `q`;
* `sr2lkrta_trip_etup`: the tuple of an edge is `(tag (π j), tag a, zOf …)`;
* **`sr2lkrta_e9V_eq`**: E9's value is `sr2lkrtEd π F lab lst q f` (with `F.cls (v, a) = v nP + a`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numJ nP : ℕ}

/-- The wEdges words of an edge. -/
def sr2lkrtaEw5 (lab : Sr2lvtLab numR numJ nP) (x : Sr2lcEdge numR numJ nP) : List ℕ :=
  [x.1.val, x.2.1.val, x.2.2.1.val, x.2.2.2.val, lab.etup x]

/-- The wEdges table as a function. -/
def sr2lkrtaEd5 (lab : Sr2lvtLab numR numJ nP) (lst : List (Sr2lcEdge numR numJ nP))
    (q t : ℕ) : ℕ :=
  if h : q < lst.length then (sr2lkrtaEw5 lab lst[q]).getD t 0 else 0

/-- The pool map as a function. -/
def sr2lkrtaPool (π : Fin numJ → Fin nP) (j : ℕ) : ℕ := if h : j < numJ then (π ⟨j, h⟩).val else 0

/-- The ER values. -/
def sr2lkrtaErV (g : Sr2lvgPar) (ed : ℕ → ℕ → ℕ) (q : ℕ) : ℕ :=
  g.rowOf (sr2lvlTrip g (ed q 4)).1 (sr2lvlTrip g (ed q 4)).2.1 (ed q 2) (ed q 3)

/-- The EN values. -/
def sr2lkrtaEnV (g : Sr2lvgPar) (nP SL : ℕ) (ed : ℕ → ℕ → ℕ) (pool : ℕ → ℕ) (q : ℕ) : ℕ :=
  ed q 1 / nP + SL * g.nmOf (sr2lvlTrip g (ed q 4)).1 (sr2lvlTrip g (ed q 4)).2.1 (ed q 0)
    (pool (ed q 1))

theorem sr2lkrta_trip_etup (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ) (π : Fin numJ → Fin nP)
    (v₀ : Fin numR) (j₀ : Fin numJ) (x : Sr2lcEdge numR numJ nP)
    (h : (sr2lvlLab g sigOf π v₀ j₀).etup x < (sr2lvlLab g sigOf π v₀ j₀).nT) :
    sr2lvlTrip g ((sr2lvlLab g sigOf π v₀ j₀).etup x) = (g.tag (π x.2.1).val, g.tag x.2.2.2.val,
      g.zOf (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) x.2.2.1.val x.2.2.2.val) := by
  simp only [sr2lvlLab] at h ⊢
  unfold sr2lvlTrip
  rw [List.getD_eq_getElem _ _ h, List.getElem_idxOf h]

set_option maxHeartbeats 4000000 in
/-- **E9's value is the core's edge word.** -/
theorem sr2lkrta_e9V_eq (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ) (π : Fin numJ → Fin nP)
    (v₀ : Fin numR) (j₀ : Fin numJ) (F : Sr2lcFrame numR numJ nP)
    (hcls : ∀ (x : Fin numR) (a : Fin nP), (F.cls (x, a)).val = x.val * nP + a.val)
    (lst : List (Sr2lcEdge numR numJ nP))
    (hlt : ∀ x ∈ lst, (sr2lvlLab g sigOf π v₀ j₀).etup x < (sr2lvlLab g sigOf π v₀ j₀).nT)
    {q f : ℕ} (hq : q < lst.length) (hf : f < 9) :
    sr2lake3E9V (sr2lkrtaEd5 (sr2lvlLab g sigOf π v₀ j₀) lst)
      (sr2lkrtSB (sr2lvlLab g sigOf π v₀ j₀)) (sr2lvlLab g sigOf π v₀ j₀).cJ
      (sr2lkrtaErV g (sr2lkrtaEd5 (sr2lvlLab g sigOf π v₀ j₀) lst))
      (sr2lkrtaEnV g nP (sr2lvgSL numJ nP) (sr2lkrtaEd5 (sr2lvlLab g sigOf π v₀ j₀) lst)
        (sr2lkrtaPool π))
      (sr2lkrtaPool π) nP q f = sr2lkrtEd π F (sr2lvlLab g sigOf π v₀ j₀) lst q f := by
  generalize hL : sr2lvlLab g sigOf π v₀ j₀ = lab at hlt
  have ht := sr2lkrta_trip_etup g sigOf π v₀ j₀ lst[q] (by rw [hL]; exact hlt _ (List.getElem_mem hq))
  rw [hL] at ht
  have hp : sr2lkrtaPool π lst[q].2.1.val = (π lst[q].2.1).val := by
    simp [sr2lkrtaPool, lst[q].2.1.isLt]
  have e0 : ∀ t, sr2lkrtaEd5 lab lst q t = (sr2lkrtaEw5 lab lst[q]).getD t 0 := fun t => by
    simp [sr2lkrtaEd5, hq]
  have hrow : lab.erow lst[q] = g.rowOf (g.tag (π lst[q].2.1).val) (g.tag lst[q].2.2.2.val)
      lst[q].2.2.1.val lst[q].2.2.2.val := by rw [← hL]; rfl
  have hnm : lab.ename lst[q] = lst[q].2.1.val / nP + sr2lvgSL numJ nP *
      g.nmOf (g.tag (π lst[q].2.1).val) (g.tag lst[q].2.2.2.val) lst[q].1.val
        (π lst[q].2.1).val := by rw [← hL]; rfl
  unfold sr2lake3E9V sr2lkrtEd sr2lkrtaErV sr2lkrtaEnV
  simp only [e0, sr2lkrtaEw5, dite_cond_eq_true (eq_true hq), sr2lkrtEw, sr2lkrtSlot, sr2lkrtSl, hp, ht, hrow, hnm,
    hcls]
  interval_cases f <;> simp [ht, hp, hcls]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: kind RAM library, the code of the visible tuple adapter (`ModSr2LayKindRamLibTupsAdZa`)

Prefix `sr2lkrta`. The code of `sr2lkrta_meets` (the generic wTups adapter for
`sr2lvlLab g sigOf π ⟨0,_⟩ ⟨0,_⟩`) and its procedure numbers.

**Shape.** The adapter (args `sr2lcArgs ++ [PH, TUP, PG, Wb, SCR]`) is `sr2lkrtaBody`: one call
of the generic affine top `sr2lake3sTopBody ⟨prep, sel, pcore, core⟩ 2 0`
(ModSr2LayAffineKindRamTuTop) at `sr2lake3sArgs csr N nP POOL SLOTS 0 PH TUP [PG, Wb] SCR`. That
top does the degenerate branch, the CSR clamp and the core (`sr2lake3s_top_meets`). The prep
`sr2lkrtaPrepBody` must meet `Sr2lake3sPost` with the result block `RB = SCR` (`np = 0`).

**Prep args** (20): `0 N, 1 numR, 2 numI, 3 numJ, 4 2^w, 5 T_TAB, 6 E_OFF, 7 E_I, 8 E_D, 9 L_OFF,
10 L_VAL, 11 nP, 12 POOL, 13 SLOTS, 14 FR (= 0), 15 PH, 16 TUP, 17 PG, 18 Wb, 19 SCR`.

**Scratch layout** (from `SCR` up): `RB` (6 words: `RB[1]`, `RB[2]` hold OUTC, ER until stage D; `RB[5]`
holds `TT`), then `H = SCR + 6` (the 28-word fill header of AdG), then `INV = SCR + 41` (`SL·nP`
words). After that come `TOFF = INV + SL·nP` (`NPR + 1`), `LT = TOFF + NPR + 1` (`3nT`),
`CRT = LT + 3nT`, `CJT = CRT + nT`, `PV = CJT + nT` (`nT + 1`), `PJ = PV + nT + 1` and
`PS = PJ + nT + 1`. Next is `ER = PS + nT + 1`; the wEdges writer uses `[ER, ER + CellsW)` as its
scratch. Then `EN = ER + nE`, the edge-pass header at `ER + 2nE`, and finally
`PB = ER + 2nE + 7` with the expression block `[PB, PB + D)`.
**TUP layout**: `[TUP, TUP + 1 + 16nT)` (core headers), `OUTC = TUP + 1 + 16nT`,
`EDG = OUTC + 1` (wEdges table; it ends at `END5 ≤ sr2lkreEB`), `TT = END5` (`8nT`),
`VOFA = TT + 8nT` (`Σ cR`), `JOFA = VOFA + Σ cR` (`Σ cJ`), `SIGA = JOFA + Σ cJ` (`nT·nb`),
`E9 = SIGA + nT·nb` (`9nE`), `REC = E9 + 9nE`.

**Prep stages**, each its own procedure:
* `PA` (`sr2lkrtaPABody`, the 20 prep args): reads the geometry words at `PG`, computes `SL` and
  `NPR`, and stores the header (phase 1; words not yet known are 0). Then the TOFF fill,
  `nT := TOFF[NPR]`, header words 14–20, `RB[1] := OUTC`, `RB[2] := ER`.
* the prep itself then calls the wEdges writer (`EDG = H[20]`), and stores `RB[5] := END5`
  and computes `PB = ER + 2·EDG[0] + 7`.
* `PB` (`sr2lkrtaPBBody`, args `[H, PB]`): the label fills LT, CRT, CJT, PV, PJ, PS.
* `PC` (`sr2lkrtaPCBody`, args `[H, PB, TT]`): header words 24–26, then SIGA, VOFA, INV (zero
  fill and scatter), JOFA, TT.
* `PD` (`sr2lkrtaPDBody`, args `[H, PB, RB]`): the edge pass (AdY), then the result block
  `RB[0..5) = [nE, E9, REC, SB nT, nT]`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A fill: the loop at `p`, its expression procedure at `q`. -/
structure Sr2lkrtaFP where
  p : ℕ
  q : ℕ

/-- Procedure numbers of the prep. -/
structure Sr2lkrtaIx where
  pa : ℕ
  pb : ℕ
  pc : ℕ
  pd : ℕ
  ep : ℕ
  div : ℕ
  pow : ℕ
  log : ℕ
  ea : ℕ
  toff : Sr2lkrtaFP
  lt : Sr2lkrtaFP
  crt : Sr2lkrtaFP
  cjt : Sr2lkrtaFP
  pv : Sr2lkrtaFP
  pj : Sr2lkrtaFP
  ps : Sr2lkrtaFP
  siga : Sr2lkrtaFP
  vofa : Sr2lkrtaFP
  inv0 : Sr2lkrtaFP
  inv : Sr2lkrtaFP
  jofa : Sr2lkrtaFP
  tt : Sr2lkrtaFP
  er : Sr2lkrtaFP
  en : Sr2lkrtaFP
  e9 : Sr2lkrtaFP

/-- The header stores of phase 1 (`H` at local 32). -/
def sr2lkrtaH1S : Stmt :=
  .store (v 32) (v 25) ;; .store (v 32 +' k 1) (v 26) ;; .store (v 32 +' k 2) (v 21) ;;
  .store (v 32 +' k 3) (v 23) ;; .store (v 32 +' k 4) (v 20) ;; .store (v 32 +' k 5) (v 22) ;;
  .store (v 32 +' k 6) (v 24) ;; .store (v 32 +' k 7) (v 1) ;; .store (v 32 +' k 8) (v 11) ;;
  .store (v 32 +' k 9) (v 29) ;; .store (v 32 +' k 10) (v 33) ;; .store (v 32 +' k 11) (v 35) ;;
  .store (v 32 +' k 12) (v 34) ;; .store (v 32 +' k 13) (v 31) ;;
  .store (v 32 +' k 14) (k 0) ;; .store (v 32 +' k 15) (k 0) ;; .store (v 32 +' k 16) (k 0) ;;
  .store (v 32 +' k 17) (k 0) ;; .store (v 32 +' k 18) (k 0) ;; .store (v 32 +' k 19) (k 0) ;;
  .store (v 32 +' k 20) (k 0) ;; .store (v 32 +' k 21) (v 12) ;; .store (v 32 +' k 22) (v 28) ;;
  .store (v 32 +' k 23) (v 27) ;; .store (v 32 +' k 24) (k 0) ;; .store (v 32 +' k 25) (k 0) ;;
  .store (v 32 +' k 26) (k 0) ;; .store (v 32 +' k 27) (v 3)

/-- **Prep stage A.** Locals: `20 nK, 21 NF, 22 FF, 23 NO, 24 FO, 25 SFT, 26 SOT, 27 SIGT, 28 nb,
29 SL, 30 2^nK, 31 NPR, 32 H, 33 INV, 34 TOFF, 35 LT, 36 (results), 37 nT, 38 CRT, 39 CJT,
40 PV, 41 PJ, 42 PS, 43 ER, 44 OUTC`. Ends with header words 14–20 stored (`H[20] = EDG =
OUTC + 1`) and `RB[1] := OUTC`, `RB[2] := ER`. -/
def sr2lkrtaPABody (x : Sr2lkrtaIx) : Stmt :=
  .set 20 (M (v 17)) ;; .set 21 (M (v 17 +' k 1)) ;; .set 22 (M (v 17 +' k 2)) ;;
  .set 23 (M (v 17 +' k 3)) ;; .set 24 (M (v 17 +' k 4)) ;; .set 25 (M (v 17 +' k 5)) ;;
  .set 26 (M (v 17 +' k 6)) ;; .set 27 (M (v 17 +' k 9)) ;; .set 28 (M (v 17 +' k 10)) ;;
  .call x.div [v 3, v 11] 29 ;; .set 29 (v 29 +' k 1) ;;
  .call x.pow [v 20] 30 ;; .set 31 (v 30 *' v 30) ;;
  .set 32 (v 19 +' k 6) ;; .set 33 (v 19 +' k 41) ;; .set 34 (v 33 +' v 29 *' v 11) ;;
  .set 35 (v 34 +' v 31 +' k 1) ;;
  sr2lkrtaH1S ;;
  .call x.toff.p [v 34, v 31 +' k 1, v 32, v 35] 36 ;;
  .set 37 (M (v 34 +' v 31)) ;;
  .set 38 (v 35 +' k 3 *' v 37) ;; .set 39 (v 38 +' v 37) ;; .set 40 (v 39 +' v 37) ;;
  .set 41 (v 40 +' v 37 +' k 1) ;; .set 42 (v 41 +' v 37 +' k 1) ;;
  .set 43 (v 42 +' v 37 +' k 1) ;; .set 44 (v 16 +' k 1 +' k 16 *' v 37) ;;
  .store (v 32 +' k 14) (v 37) ;; .store (v 32 +' k 15) (v 38) ;; .store (v 32 +' k 16) (v 39) ;;
  .store (v 32 +' k 17) (v 40) ;; .store (v 32 +' k 18) (v 41) ;; .store (v 32 +' k 19) (v 42) ;;
  .store (v 32 +' k 20) (v 44 +' k 1) ;;
  .store (v 19 +' k 1) (v 44) ;; .store (v 19 +' k 2) (v 43) ;; .set 0 (k 0)

/-- **Prep stage B**, args `[H, PB]`; locals `2 nT, 3 LT, 4 CRT, 5 CJT, 6 PV, 7 PJ, 8 PS,
9` (results). -/
def sr2lkrtaPBBody (x : Sr2lkrtaIx) : Stmt :=
  .set 2 (M (v 0 +' k 14)) ;; .set 3 (M (v 0 +' k 11)) ;; .set 4 (M (v 0 +' k 15)) ;;
  .set 5 (M (v 0 +' k 16)) ;; .set 6 (M (v 0 +' k 17)) ;; .set 7 (M (v 0 +' k 18)) ;;
  .set 8 (M (v 0 +' k 19)) ;;
  .call x.lt.p [v 3, k 3 *' v 2, v 0, v 1] 9 ;;
  .call x.crt.p [v 4, v 2, v 0, v 1] 9 ;;
  .call x.cjt.p [v 5, v 2, v 0, v 1] 9 ;;
  .call x.pv.p [v 6, v 2 +' k 1, v 0, v 1] 9 ;;
  .call x.pj.p [v 7, v 2 +' k 1, v 0, v 1] 9 ;;
  .call x.ps.p [v 8, v 2 +' k 1, v 0, v 1] 0

/-- **Prep stage C**, args `[H, PB, TT]`; locals `3 nT, 4 ΣcR, 5 ΣcJ, 6 VOFA, 7 JOFA, 8 SIGA,
9 nb, 10 INV, 11 SL, 12 nP, 13 numJ, 14` (results). -/
def sr2lkrtaPCBody (x : Sr2lkrtaIx) : Stmt :=
  .set 3 (M (v 0 +' k 14)) ;;
  .set 4 (M (M (v 0 +' k 17) +' v 3)) ;; .set 5 (M (M (v 0 +' k 18) +' v 3)) ;;
  .set 6 (v 2 +' k 8 *' v 3) ;; .set 7 (v 6 +' v 4) ;; .set 8 (v 7 +' v 5) ;;
  .set 9 (M (v 0 +' k 22)) ;; .set 10 (M (v 0 +' k 10)) ;; .set 11 (M (v 0 +' k 9)) ;;
  .set 12 (M (v 0 +' k 8)) ;; .set 13 (M (v 0 +' k 27)) ;;
  .store (v 0 +' k 24) (v 6) ;; .store (v 0 +' k 25) (v 7) ;; .store (v 0 +' k 26) (v 8) ;;
  .call x.siga.p [v 8, v 3 *' v 9, v 0, v 1] 14 ;;
  .call x.vofa.p [v 6, v 4, v 0, v 1] 14 ;;
  .call x.inv0.p [v 10, v 11 *' v 12, v 0, v 1] 14 ;;
  .call x.inv.p [v 10, v 13, v 0, v 1] 14 ;;
  .call x.jofa.p [v 7, v 5, v 0, v 1] 14 ;;
  .call x.tt.p [v 2, k 8 *' v 3, v 0, v 1] 0

/-- **Prep stage D**, args `[H, PB, RB]`; locals `3 nT, 4 EDG, 5 nE, 6 PS, 7 ER, 8 E9, 9 CJT,
10 PA, 11 nP, 12 SB, 13` (result). -/
def sr2lkrtaPDBody (x : Sr2lkrtaIx) : Stmt :=
  .set 3 (M (v 0 +' k 14)) ;; .set 4 (M (v 0 +' k 20)) ;; .set 5 (M (v 4)) ;;
  .set 6 (M (v 0 +' k 19)) ;; .set 7 (v 6 +' v 3 +' k 1) ;;
  .set 8 (M (v 0 +' k 26) +' v 3 *' M (v 0 +' k 22)) ;;
  .set 9 (M (v 0 +' k 16)) ;; .set 10 (M (v 0 +' k 21)) ;; .set 11 (M (v 0 +' k 8)) ;;
  .set 12 (M (v 6 +' v 3)) ;;
  .call x.ep [v 0, v 1, v 7, v 7 +' v 5, v 8, v 7 +' v 5 +' v 5, v 5, v 4, v 6, v 9, v 10,
    v 11] 13 ;;
  .store (v 2) (v 5) ;; .store (v 2 +' k 1) (v 8) ;; .store (v 2 +' k 2) (v 8 +' k 9 *' v 5) ;;
  .store (v 2 +' k 3) (v 12) ;; .store (v 2 +' k 4) (v 3) ;; .set 0 (k 0)

/-- **The prep** (the 20 top args). The wEdges writer is called here (not inside `PA`) for depth:
adapter `d`, top `d+1`, prep `d+2`, writer `d+3` (it needs `d+3+9 < depth`). Locals `20 EDG,
21 OUTC, 22 ER, 23 END5 (= TT), 24 PB, 25 H, 26` (results) (`H = SCR + 6`, `EDG = H[20]`, `OUTC = RB[1]`,
`ER = RB[2]`). -/
def sr2lkrtaPrepBody (x : Sr2lkrtaIx) : Stmt :=
  .call x.pa ((List.range 20).map v) 20 ;;
  .set 20 (M (v 19 +' k 26)) ;; .set 21 (M (v 19 +' k 1)) ;; .set 22 (M (v 19 +' k 2)) ;;
  .call x.ea [v 17, v 9, v 12, v 1, v 3, v 11, v 18, v 20, v 21, v 22] 23 ;;
  .set 24 (v 22 +' M (v 20) +' M (v 20) +' k 7) ;; .set 25 (v 19 +' k 6) ;;
  .store (v 19 +' k 5) (v 23) ;;
  .call x.pb [v 25, v 24] 26 ;;
  .call x.pc [v 25, v 24, v 23] 26 ;;
  .call x.pd [v 25, v 24, v 19] 0

/-- **The adapter**: the generic top at `sr2lcArgs ++ [0, PH, TUP, PG, Wb, SCR]`. -/
def sr2lkrtaBody (iTop : ℕ) : Stmt :=
  .call iTop ((List.range 14).map v ++ [k 0, v 14, v 15, v 16, v 17, v 18]) 0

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
# W16(a) affine kind RAM, wTups: the top (`ModSr2LayAffineKindRamTuTop`)

Prefix `sr2lake3s`. The top body `sr2lake3sTopBody x m np` of the wTups package, at the args of
`Sr2lake2WTups` (`sr2lcArgs ++ [FR, PH, TUP] ++ es ++ [PARB]`, `m = |es|`; locals `0 N, 1 numR,
2 numI, 3 numJ, 4 2^w, 5 T_TAB, 6 E_OFF, 7 E_I, 8 E_D, 9 L_OFF, 10 L_VAL, 11 nP, 12 POOL,
13 SLOTS, 14 FR, 15 PH, 16 TUP, 17.. es, 17+m PARB`):

    if 0 < numR ∧ 0 < numJ then
      prep(all args)                      -- writes the core inputs, result block at RB = PARB+np
      a₁..a₄ := sel(...)                  -- the clamped CSR addresses (ModSr2LayKindRamLibTupsClamp)
      return core(RB[0], RB[1], L_OFF, a₄, numJ, PH, 2^w, RB[2], RB[3], nP, RB[4], RB[5], TUP,
                  numI, a₁, E_OFF, a₂, a₃)
    else TUP[0] := 0; return TUP + 1

The **prep contract** is the post `Sr2lake3sPost`: the result block
`RB[0..6) = [nE, EDG, REC, SB nT, nT, TT]` and the core's tables `Sr2lake3sTabs` (the table
fields of `Sr2lkrtCoreIn`), the end and time of the core bounded, memory below `TUP` kept.
**`sr2lake3s_top_meets`** is the top from the prep contract (as a hypothesis); it is generic in the
tuple system (`sys = sr2lvtTups … lab` in the positive branch, `[]` otherwise).
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {numR numI numJ w nP : ℕ}

/-- The table fields of `Sr2lkrtCoreIn` (what the prep procedure writes). -/
structure Sr2lake3sTabs (lim : Limits) (μ : ℕ → ℤ) (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (lab : Sr2lvtLab numR numJ nP)
    (lst : List (Sr2lcEdge numR numJ nP)) (EDG REC TT TUP : ℕ) (VOF JOF SIG : ℕ → ℕ) : Prop where
  nd : lst.Nodup
  eset : lst.toFinset = sr2lcEdges inst π F
  edgb : TUP + 1 + 16 * lab.nT ≤ EDG ∧ EDG + 9 * lst.length ≤ REC
  eds : ∀ q < lst.length, ∀ f < 9, μ (EDG + 9 * q + f) = (sr2lkrtEd π F lab lst q f : ℤ) ∧
    (sr2lkrtEd π F lab lst q f : ℤ) ≤ lim.word
  ttb : TUP + 1 + 16 * lab.nT ≤ TT ∧ TT + 8 * lab.nT ≤ REC
  ttab : ∀ τ < lab.nT, μ (TT + 8 * τ) = lab.pop τ ∧ μ (TT + 8 * τ + 1) = lab.cR τ ∧
    μ (TT + 8 * τ + 2) = lab.cJ τ ∧ μ (TT + 8 * τ + 3) = VOF τ ∧ μ (TT + 8 * τ + 4) = JOF τ ∧
    μ (TT + 8 * τ + 5) = SIG τ ∧ μ (TT + 8 * τ + 6) = (lab.sig τ).length ∧
    μ (TT + 8 * τ + 7) = sr2lkrtSB lab τ
  vofs : ∀ τ < lab.nT, TUP + 1 + 16 * lab.nT ≤ VOF τ ∧ VOF τ + lab.cR τ ≤ REC ∧
    ∀ ρ < lab.cR τ, μ (VOF τ + ρ) = ((lab.vOf τ ρ).val : ℤ)
  jofs : ∀ τ < lab.nT, TUP + 1 + 16 * lab.nT ≤ JOF τ ∧ JOF τ + lab.cJ τ ≤ REC ∧
    ∀ j < lab.cJ τ, μ (JOF τ + j) = ((lab.jOf τ j).val : ℤ)
  sigs : ∀ τ < lab.nT, TUP + 1 + 16 * lab.nT ≤ SIG τ ∧ SIG τ + (lab.sig τ).length ≤ REC ∧
    ∀ q (hq : q < (lab.sig τ).length), μ (SIG τ + q) = ((lab.sig τ)[q] : ℤ)

/-- **The prep post**: tables, result block at `RB`, the core's end (`≤ BND` and `≤ space`) and
time (`≤ TC`), memory below `TUP` kept (`μ0` the memory at the call). -/
def Sr2lake3sPost (lim : Limits) {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP)
    (lab : Sr2lvtLab numR numJ nP) (μ : ℕ → ℤ) (TUP RB BND TC : ℕ) : Prop :=
  ∃ (lst : List (Sr2lcEdge numR numJ nP)) (EDG REC TT : ℕ) (VOF JOF SIG : ℕ → ℕ),
    Sr2lake3sTabs lim μ inst π F lab lst EDG REC TT TUP VOF JOF SIG ∧
    (∀ s < 6, μ (RB + s) =
      (([lst.length, EDG, REC, sr2lkrtSB lab lab.nT, lab.nT, TT] : List ℕ).getD s 0 : ℤ)) ∧
    sr2lkrtTEnd csr lab lst REC ≤ BND ∧ sr2lkrtTEnd csr lab lst REC ≤ lim.space ∧
    sr2lkrtCoreT csr lab lst ≤ TC ∧ ∀ a < TUP, μ a = μ0 a

/-! ## 1. The core's end and time depend on the CSR only through `eOff`, `lOff` -/

theorem sr2lake3s_Q_len {μ1 μ2 : ℕ → ℤ} {inst : SrListInst numR numI numJ w}
    (c1 : SrListCsr inst μ1) (c2 : SrListCsr inst μ2) (hl : c1.lOff = c2.lOff)
    (lst : List (Sr2lcEdge numR numJ nP)) :
    (sr2lkrtQ c1 lst).length = (sr2lkrtQ c2 lst).length := by
  simp only [sr2lkrtQ, List.length_flatMap, List.length_map, List.length_range, sr2lkrtHi,
    sr2lkrtLo, hl]

theorem sr2lake3s_tEnd_congr {μ1 μ2 : ℕ → ℤ} {inst : SrListInst numR numI numJ w}
    (c1 : SrListCsr inst μ1) (c2 : SrListCsr inst μ2) (he : c1.eOff = c2.eOff)
    (hl : c1.lOff = c2.lOff) (lab : Sr2lvtLab numR numJ nP) (lst : List (Sr2lcEdge numR numJ nP))
    (REC : ℕ) : sr2lkrtTEnd c1 lab lst REC = sr2lkrtTEnd c2 lab lst REC := by
  unfold sr2lkrtTEnd; rw [sr2lake3s_Q_len c1 c2 hl, he]

theorem sr2lake3s_coreT_congr {μ1 μ2 : ℕ → ℤ} {inst : SrListInst numR numI numJ w}
    (c1 : SrListCsr inst μ1) (c2 : SrListCsr inst μ2) (he : c1.eOff = c2.eOff)
    (hl : c1.lOff = c2.lOff) (lab : Sr2lvtLab numR numJ nP) (lst : List (Sr2lcEdge numR numJ nP)) :
    sr2lkrtCoreT c1 lab lst = sr2lkrtCoreT c2 lab lst := by
  unfold sr2lkrtCoreT; rw [sr2lake3s_Q_len c1 c2 hl, he]

/-! ## 2. The body -/

/-- Procedure numbers of the top. -/
structure Sr2lake3sTopIx where
  prep : ℕ
  sel : ℕ
  pcore : ℕ
  core : Sr2lkrtCoreIx

/-- A word of the result block (`RB = PARB + np`). -/
def sr2lake3sRB (m np s : ℕ) : Expr := .load (v (17 + m) +' k (np + s))

/-- The degenerate branch: `TUP[0] := 0`, return `TUP + 1`. -/
def sr2lake3sDegS : Stmt := .store (v 16) (k 0) ;; .set 0 (v 16 +' k 1)

/-- The core's argument expressions. -/
def sr2lake3sCoreE (m np : ℕ) : List Expr :=
  [sr2lake3sRB m np 0, sr2lake3sRB m np 1, v 9, v (22 + m), v 3, v 15, v 4, sr2lake3sRB m np 2,
    sr2lake3sRB m np 3, v 11, sr2lake3sRB m np 4, sr2lake3sRB m np 5, v 16, v 2, v (19 + m), v 6,
    v (20 + m), v (21 + m)]

/-- The positive branch. -/
def sr2lake3sPosS (x : Sr2lake3sTopIx) (m np : ℕ) : Stmt :=
  .call x.prep ((List.range (18 + m)).map v) (18 + m) ;;
  .call x.sel [v 2 *' v 3, v 5] (19 + m) ;;
  .call x.sel [.load (v 6 +' v 1), v 7] (20 + m) ;;
  .call x.sel [.load (v 6 +' v 1), v 8] (21 + m) ;;
  .call x.sel [.load (v 9 +' v 1 *' v 3), v 10] (22 + m) ;;
  .call x.pcore (sr2lake3sCoreE m np) 0

/-- **The top body.** -/
def sr2lake3sTopBody (x : Sr2lake3sTopIx) (m np : ℕ) : Stmt :=
  .ite (.lt (k 0) (v 1)) (.ite (.lt (k 0) (v 3)) (sr2lake3sPosS x m np) sr2lake3sDegS)
    sr2lake3sDegS

/-- The time of the top. -/
def sr2lake3sTopT (m Tp TC : ℕ) : ℕ := Tp + TC + 300 + m

/-- The args of the wTups contract (`PARB = TUP + bnd`). -/
def sr2lake3sArgs {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (N nP POOL SLOTS FR PH TUP : ℕ) (es : List ℕ) (PARB : ℕ) : List ℤ :=
  sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (PH : ℤ), (TUP : ℤ)] ++
    es.map (fun e : ℕ => (e : ℤ)) ++ [(PARB : ℤ)]

theorem sr2lake3s_args_len {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (N nP POOL SLOTS FR PH TUP : ℕ) (es : List ℕ) (PARB : ℕ) :
    (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB).length = 18 + es.length := by
  simp [sr2lake3sArgs, sr2lcArgs, sr2stCsrArgs]; omega

/-- The locals at the start of the top. -/
theorem sr2lake3s_frame {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (N nP POOL SLOTS FR PH TUP : ℕ) (es : List ℕ) (PARB : ℕ) :
    let f := frame (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB)
    f 1 = numR ∧ f 2 = numI ∧ f 3 = numJ ∧ f 4 = ((2 ^ w : ℕ) : ℤ) ∧ f 5 = csr.T_TAB ∧
      f 6 = csr.E_OFF ∧ f 7 = csr.E_I ∧ f 8 = csr.E_D ∧ f 9 = csr.L_OFF ∧ f 10 = csr.L_VAL ∧
      f 11 = nP ∧ f 15 = PH ∧ f 16 = TUP ∧ f (17 + es.length) = PARB := by
  intro f
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  show (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB).getD (17 + es.length) 0 = PARB
  have hl : (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (PH : ℤ), (TUP : ℤ)] ++
      es.map (fun e : ℕ => (e : ℤ))).length = 17 + es.length := by
    simp [sr2lcArgs, sr2stCsrArgs]; omega
  rw [List.getD_eq_getElem?_getD, sr2lake3sArgs, List.getElem?_append_right (by omega), hl,
    Nat.sub_self]
  rfl

theorem sr2lake3s_range_vals (l : List ℤ) (σ : State) (h : ∀ i < l.length, σ.loc i = l.getD i 0) :
    ((List.range l.length).map v).map (·.val σ) = l := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, Expr.val]
  rw [h i h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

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
# W16(a) affine kind RAM, wTups: the top from the prep contract (`ModSr2LayAffineKindRamTuTopM`)

Prefix `sr2lake3s`. **`sr2lake3s_top_meets`**: the top body `sr2lake3sTopBody` (ModSr2LayAffineKindRamTuTop)
meets the `Sr2lake2WTups` post (with `TEND ≤ BND`) from
* in the degenerate branch (`¬(0 < numR ∧ 0 < numJ)`): `sys = []`;
* in the positive branch: `sys = sr2lvtTups … lab`, the labelling facts, the phases, and the prep
  procedure meeting `Sr2lake3sPost`.
The core runs at the clamped, moved CSR (ModSr2LayKindRamLibTupsClamp).
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {numR numI numJ w nP : ℕ}

theorem sr2lake3s_cost_range (n : ℕ) : (((List.range n).map v).map Expr.cost).sum = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih]; rfl

/-- The degenerate branch. -/
theorem sr2lake3s_deg {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} {TUP BND : ℕ}
    {sys : List (Sr2Tup numR numJ w nP)} (h16 : loc 16 = TUP) (hsys : sys = [])
    (hB : TUP + 1 ≤ BND) (hsp : TUP < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Ends lim P d sr2lake3sDegS ⟨loc, μ⟩ 10 fun σ => ∃ TEND : ℕ, σ.loc 0 = (TEND : ℤ) ∧
      TUP ≤ TEND ∧ TEND ≤ BND ∧ Sr2TupMemLoc σ.mem TUP TEND sys ∧ ∀ a < TUP, σ.mem a = μ a := by
  subst hsys
  have hW : ((TUP + 1 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show TUP + 1 ≤ lim.space by omega)) hsw
  unfold sr2lake3sDegS
  refine Ends.storeThen ?_ ⟨trivial, by simp [Expr.Safe]; omega, ?_⟩ (by simp [Expr.cost])
  · refine Ends.setLast ⟨TUP + 1, ?_, by omega, hB, fun μ'' h => ⟨?_, fun t ht => absurd ht (by simp)⟩,
      fun a ha => ?_⟩ ?_ (by simp [Expr.cost])
    · simp [Expr.val, Op.eval, h16]
    · rw [h TUP le_rfl (by omega)]
      simp [Expr.val, h16]
    · simp only [Expr.val, h16]
      rw [Function.update_of_ne (by omega)]
    · simp only [Expr.Safe, Expr.val, Op.eval, h16]
      refine ⟨trivial, by simp; omega, ?_⟩
      rw [abs_of_nonneg (by positivity)]; push_cast at hW; exact hW
  · simp only [Expr.val, h16]
    exact ⟨by positivity, by exact_mod_cast hsp⟩

set_option maxHeartbeats 16000000 in
/-- **The top.** -/
theorem sr2lake3s_top_meets {lim : Limits} {P : Program} {p d : ℕ} (x : Sr2lake3sTopIx)
    {m np : ℕ} (hp : P[p]? = some (sr2lake3sTopBody x m np))
    (hsel : P[x.sel]? = some sr2lkrcSelBody) (hpc : P[x.pcore]? = some (sr2lkrtCoreBody x.core))
    (hx : Sr2lkrtCoreAt P x.core) (hd : d + 7 < lim.depth) (hstd : Std lim)
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    {N POOL SLOTS FR PH TUP PARB : ℕ} {es : List ℕ} (hm : es.length = m)
    {π : Fin numJ → Fin nP} {ξ : ℕ → ZMod (2 ^ w)} {sys : List (Sr2Tup numR numJ w nP)}
    {BND Tp TC : ℕ}
    (hb : ∀ a, sr2stIn csr a → a < TUP) (hlr : Sr2lkrtLR csr)
    (hRB : PARB + np + 6 ≤ lim.space) (hTP : TUP ≤ PARB)
    (hwv : ((numR + numJ + numI + 2 ^ w : ℕ) : ℤ) ≤ lim.word ∧ 2 * ((2 ^ w : ℕ) : ℤ) ≤ lim.word ∧
      ((numR * numJ : ℕ) : ℤ) ≤ lim.word ∧ ((numI * numJ : ℕ) : ℤ) ≤ lim.word ∧
      ((PARB + np + 6 : ℕ) : ℤ) ≤ lim.word)
    (hdeg : ¬ (0 < numR ∧ 0 < numJ) → sys = [] ∧ TUP + 1 ≤ BND ∧ TUP < lim.space)
    (hpos : 0 < numR → 0 < numJ → ∃ (F : Sr2lcFrame numR numJ nP) (lab : Sr2lvtLab numR numJ nP),
      sys = sr2lvtTups inst π F (Sr2lcRd.ofCsr csr) ξ lab ∧ Sr2lvtLabOK inst π F lab ∧
      Sr2lvtRpOK inst π F lab ∧ Sr2lcPhasesAt μ PH F.nCls ξ ∧ PH + F.nCls ≤ TUP ∧
      Meets lim P x.prep (d + 1) (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB) μ Tp
        (fun _ μ' => Sr2lake3sPost lim csr π F lab μ' TUP (PARB + np) BND TC)) :
    Meets lim P p d (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB) μ
      (sr2lake3sTopT m Tp TC) fun res μ' => ∃ TEND : ℕ, res = (TEND : ℤ) ∧ TUP ≤ TEND ∧
        TEND ≤ BND ∧ Sr2TupMemLoc μ' TUP TEND sys ∧ ∀ a < TUP, μ' a = μ a := by
  subst hm
  have hsw := hstd.space_le
  have hw0 : (0 : ℤ) ≤ lim.word := by have := hstd.const_le; omega
  set A := sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB with hA
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f15, f16, fP⟩ :=
    sr2lake3s_frame csr N nP POOL SLOTS FR PH TUP es PARB
  simp only [← hA] at f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f15 f16 fP
  have hT300 : sr2lake3sTopT es.length Tp TC = Tp + TC + 300 + es.length := rfl
  refine Meets.of_body hp ?_
  unfold sr2lake3sTopBody
  by_cases hR : 0 < numR
  · by_cases hJ : 0 < numJ
    · refine Ends.ite (sr2lake3sTopT es.length Tp TC - 5) (by simp [Cond.Safe, Expr.Safe]; omega)
        (fun _ => ?_) (fun hc => absurd (by simp only [Cond.Holds, Expr.val]; rw [f1]; exact_mod_cast hR) hc)
        (by simp [Cond.cost, Expr.cost, sr2lake3sTopT]; omega)
      refine Ends.ite (sr2lake3sTopT es.length Tp TC - 10) (by simp [Cond.Safe, Expr.Safe]; omega)
        (fun _ => ?_) (fun hc => absurd (by simp only [Cond.Holds, Expr.val]; rw [f3]; exact_mod_cast hJ) hc)
        (by simp [Cond.cost, Expr.cost]; omega)
      obtain ⟨F, lab, hsys, hlab, hrp, hph, hPH, hprep⟩ := hpos hR hJ
      have hlen : A.length = 18 + es.length := sr2lake3s_args_len csr N nP POOL SLOTS FR PH TUP es PARB
      have hTP' : TUP < lim.space := by omega
      refine Ends.callThen hprep (fun r1 μ1 hpost => ?_) ⟨fun e he => ?_, ?_⟩ (by omega)
        (by rw [sr2lake3s_cost_range]; simp [sr2lake3sTopT]; omega)
      rotate_left
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 he; trivial
      · rw [← hlen]; exact sr2lake3s_range_vals A _ (fun i _ => rfl)
      rw [sr2lake3s_cost_range]
      obtain ⟨lst, EDG, REC, TT, VOF, JOF, SIG, tabs, hRBv, hTE, hTEs, hTC, hfr⟩ := hpost
      have hmv : ∀ a, sr2stIn csr a → μ1 a = μ a := fun a ha => hfr a (hb a ha)
      set csr1 := sr2nlCsrMove csr hmv with hcsr1
      set csr2 := sr2lkrcCsr csr1 with hcsr2
      have hE : μ1 (csr.E_OFF + numR) = (csr.eOff numR : ℤ) := by
        rw [hmv _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact csr.heOff_mem numR le_rfl
      have hL : μ1 (csr.L_OFF + numR * numJ) = (csr.lOff (numR * numJ) : ℤ) := by
        rw [hmv _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))]
        exact csr.hlOff_mem _ le_rfl
      have bE := hb (csr.E_OFF + numR) (Or.inr (Or.inl ⟨by omega, by omega⟩))
      have bL := hb (csr.L_OFF + numR * numJ) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by omega, by omega⟩)))))
      have hwS : ((lim.space : ℕ) : ℤ) ≤ lim.word := hsw
      have wE : ((csr.E_OFF + numR : ℕ) : ℤ) ≤ lim.word :=
        le_trans (by exact_mod_cast (show csr.E_OFF + numR ≤ lim.space by omega)) hsw
      have wL : ((csr.L_OFF + numR * numJ : ℕ) : ℤ) ≤ lim.word :=
        le_trans (by exact_mod_cast (show csr.L_OFF + numR * numJ ≤ lim.space by omega)) hsw
      have wRJ : ((numR * numJ : ℕ) : ℤ) ≤ lim.word := hwv.2.2.1
      have wIJ : ((numI * numJ : ℕ) : ℤ) ≤ lim.word := hwv.2.2.2.1
      have wRB : ((PARB + np + 6 : ℕ) : ℤ) ≤ lim.word := hwv.2.2.2.2
      have hm1 : ∀ i, i ≠ 18 + es.length → Function.update (frame A) (18 + es.length) r1 i = frame A i :=
        fun i hi => Function.update_of_ne hi _ _
      -- sel 1: T_TAB
      refine Ends.callThen (sr2lkrc_sel_meets (d := d + 1) hsel hw0 (numI * numJ) csr.T_TAB μ1)
        (fun a1 μ2 hs1 => ?_) ⟨fun e he => ?_, ?_⟩ (by omega)
        (by simp [Expr.cost, sr2lake3sTopT]; omega)
      rotate_left
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · simp only [Expr.Safe, Expr.val, Op.eval]
          rw [hm1 2 (by omega), hm1 3 (by omega), f2, f3]
          refine ⟨trivial, trivial, ?_⟩
          rw [abs_of_nonneg (by positivity)]; push_cast at wIJ; exact wIJ
        · trivial
      · simp only [List.map, Expr.val, Op.eval]
        rw [hm1 2 (by omega), hm1 3 (by omega), hm1 5 (by omega), f2, f3, f5]; push_cast; rfl
      obtain ⟨ha1, hμ2⟩ := hs1
      subst μ2
      -- sel 2: E_I
      have hl2 : ∀ i < 18 + es.length, Function.update (Function.update (frame A) (18 + es.length) r1)
          (19 + es.length) a1 i = frame A i := fun i hi => by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have hEv : ((csr.E_OFF : ℤ) + (numR : ℤ)).toNat = csr.E_OFF + numR := by omega
      have hLv : ((csr.L_OFF : ℤ) + (numR : ℤ) * (numJ : ℤ)).toNat = csr.L_OFF + numR * numJ := by
        rw [show (csr.L_OFF : ℤ) + (numR : ℤ) * (numJ : ℤ) = ((csr.L_OFF + numR * numJ : ℕ) : ℤ) by
          push_cast; ring, Int.toNat_natCast]
      have sE : ∀ l : ℕ → ℤ, l 6 = csr.E_OFF → l 1 = numR →
          (Expr.load (v 6 +' v 1)).Safe lim ⟨l, μ1⟩ ∧
            (Expr.load (v 6 +' v 1)).val ⟨l, μ1⟩ = (csr.eOff numR : ℤ) := fun l h6 h1 => by
        simp only [Expr.Safe, Expr.val, Op.eval, h6, h1]
        refine ⟨⟨⟨trivial, trivial, ?_⟩, by positivity, ?_⟩, by rw [hEv, hE]⟩
        · rw [abs_of_nonneg (by positivity)]; push_cast at wE; exact wE
        · exact_mod_cast (show csr.E_OFF + numR < lim.space by omega)
      refine Ends.callThen (sr2lkrc_sel_meets (d := d + 1) hsel hw0 (csr.eOff numR) csr.E_I μ1)
        (fun a2 μ3 hs2 => ?_) ⟨fun e he => ?_, ?_⟩ (by omega)
        (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil]; omega)
      rotate_left
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact (sE _ (by rw [hl2 6 (by omega), f6]) (by rw [hl2 1 (by omega), f1])).1
        · trivial
      · simp only [List.map]
        rw [(sE _ (by rw [hl2 6 (by omega), f6]) (by rw [hl2 1 (by omega), f1])).2]
        simp only [Expr.val]; rw [hl2 7 (by omega), f7]
      obtain ⟨ha2, hμ3⟩ := hs2
      subst μ3
      -- sel 3: E_D
      have hl3 : ∀ i < 18 + es.length, Function.update (Function.update (Function.update (frame A)
          (18 + es.length) r1) (19 + es.length) a1) (20 + es.length) a2 i = frame A i :=
        fun i hi => by rw [Function.update_of_ne (by omega), hl2 i hi]
      refine Ends.callThen (sr2lkrc_sel_meets (d := d + 1) hsel hw0 (csr.eOff numR) csr.E_D μ1)
        (fun a3 μ4 hs3 => ?_) ⟨fun e he => ?_, ?_⟩ (by omega)
        (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil]; omega)
      rotate_left
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact (sE _ (by rw [hl3 6 (by omega), f6]) (by rw [hl3 1 (by omega), f1])).1
        · trivial
      · simp only [List.map]
        rw [(sE _ (by rw [hl3 6 (by omega), f6]) (by rw [hl3 1 (by omega), f1])).2]
        simp only [Expr.val]; rw [hl3 8 (by omega), f8]
      obtain ⟨ha3, hμ4⟩ := hs3
      subst μ4
      -- sel 4: L_VAL
      have hl4 : ∀ i < 18 + es.length, Function.update (Function.update (Function.update
          (Function.update (frame A) (18 + es.length) r1) (19 + es.length) a1) (20 + es.length) a2)
          (21 + es.length) a3 i = frame A i :=
        fun i hi => by rw [Function.update_of_ne (by omega), hl3 i hi]
      refine Ends.callThen (sr2lkrc_sel_meets (d := d + 1) hsel hw0 (csr.lOff (numR * numJ))
          csr.L_VAL μ1) (fun a4 μ5 hs4 => ?_) ⟨fun e he => ?_, ?_⟩ (by omega)
        (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil]; omega)
      rotate_left
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · simp only [Expr.Safe, Expr.val, Op.eval]
          rw [hl4 9 (by omega), hl4 1 (by omega), hl4 3 (by omega), f9, f1, f3]
          refine ⟨⟨trivial, ⟨trivial, trivial, ?_⟩, ?_⟩, ?_, ?_⟩
          · rw [abs_of_nonneg (by positivity)]; push_cast at wRJ; exact wRJ
          · rw [abs_of_nonneg (by positivity)]; push_cast at wL; exact wL
          · positivity
          · exact_mod_cast (show csr.L_OFF + numR * numJ < lim.space by omega)
        · trivial
      · simp only [List.map, Expr.val, Op.eval]
        rw [hl4 9 (by omega), hl4 1 (by omega), hl4 3 (by omega), hl4 10 (by omega), f9, f1, f3,
          f10, hLv, hL]
      obtain ⟨ha4, hμ5⟩ := hs4
      subst μ5
      -- the core
      set l5 := Function.update (Function.update (Function.update (Function.update
          (Function.update (frame A) (18 + es.length) r1) (19 + es.length) a1) (20 + es.length) a2)
          (21 + es.length) a3) (22 + es.length) a4 with hl5d
      have hl5 : ∀ i < 18 + es.length, l5 i = frame A i :=
        fun i hi => by rw [hl5d, Function.update_of_ne (by omega), hl4 i hi]
      have e19 : l5 (19 + es.length) = a1 := by
        rw [hl5d]; simp only [Function.update_apply]; simp
      have e20 : l5 (20 + es.length) = a2 := by
        rw [hl5d]; simp only [Function.update_apply]; simp
      have e21 : l5 (21 + es.length) = a3 := by
        rw [hl5d]; simp only [Function.update_apply]; simp
      have e22 : l5 (22 + es.length) = a4 := by
        rw [hl5d]; simp only [Function.update_apply]; simp
      have hRBe : ∀ s < 6, (sr2lake3sRB es.length np s).Safe lim ⟨l5, μ1⟩ ∧
          (sr2lake3sRB es.length np s).val ⟨l5, μ1⟩ =
            (([lst.length, EDG, REC, sr2lkrtSB lab lab.nT, lab.nT, TT] : List ℕ).getD s 0 : ℤ) := by
        intro s hs
        have hv : (v (17 + es.length) +' k (np + s)).val ⟨l5, μ1⟩ = ((PARB + np + s : ℕ) : ℤ) := by
          simp only [Expr.val, Op.eval]; rw [hl5 _ (by omega), fP]; push_cast; ring
        simp only [sr2lake3sRB, Expr.Safe]
        refine ⟨⟨⟨trivial, ?_, ?_⟩, ?_⟩, ?_⟩
        · show ((np + s : ℕ) : ℤ) ≤ lim.word
          exact le_trans (by exact_mod_cast (show np + s ≤ PARB + np + 6 by omega)) wRB
        · rw [show Op.add.eval ((v (17 + es.length)).val ⟨l5, μ1⟩) ((k (np + s)).val ⟨l5, μ1⟩) =
            (v (17 + es.length) +' k (np + s)).val ⟨l5, μ1⟩ from rfl, hv,
            abs_of_nonneg (by positivity)]
          exact le_trans (by exact_mod_cast (show PARB + np + s ≤ PARB + np + 6 by omega)) wRB
        · rw [hv]; exact ⟨by positivity, by exact_mod_cast (show PARB + np + s < lim.space by omega)⟩
        · show μ1 ((v (17 + es.length) +' k (np + s)).val ⟨l5, μ1⟩).toNat = _
          rw [hv, Int.toNat_natCast]; exact hRBv s hs
      have hlr1 : Sr2lkrtLR csr1 := fun q hq => by
        have hq' : q < csr.lOff (numR * numJ) := hq
        show 0 ≤ μ1 (csr.L_VAL + q) ∧ μ1 (csr.L_VAL + q) < 2 ^ w
        rw [hmv _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))]
        exact hlr q hq'
      have hREC : TUP < REC := by have := tabs.ttb; omega
      have hin : Sr2lkrtCoreIn lim csr2 π F ξ lab lst EDG PH REC TT TUP VOF JOF SIG :=
        { std := hstd, lr := sr2lkrc_lr csr1 hlr1, nd := tabs.nd, eset := tabs.eset, labok := hlab,
          rp := hrp, w2 := hwv.2.1, vb := hwv.1, edgb := tabs.edgb, eds := tabs.eds,
          blw := sr2lkrc_blw csr1 (fun a ha => hb a ha),
          phs := fun vv a => by
            have hc := (F.cls (vv, a)).isLt
            rw [hfr _ (by omega)]
            exact ⟨hph _ hc, by omega⟩
          ttb := tabs.ttb, ttab := tabs.ttab, vofs := tabs.vofs, jofs := tabs.jofs,
          sigs := tabs.sigs
          space := by rw [sr2lake3s_tEnd_congr csr2 csr rfl rfl lab lst REC]; exact hTEs }
      have hcT : sr2lkrtCoreT csr2 lab lst ≤ TC := by
        rw [sr2lake3s_coreT_congr csr2 csr rfl rfl lab lst]; exact hTC
      have hcm := sr2lkrtCore_meets (d := d + 1) x.core hpc hx (by omega) csr2 hin
      refine Ends.callLast hcm (fun r μ' ⟨hr, hle, hloc, hlow⟩ => ?_) ⟨fun e he => ?_, ?_⟩
        (by omega) ?_
      · refine ⟨sr2lkrtTEnd csr2 lab lst REC, by simpa using hr, hle, ?_, ?_, fun a ha => ?_⟩
        · rw [sr2lake3s_tEnd_congr csr2 csr rfl rfl lab lst REC]; exact hTE
        · rw [hsys]; exact hloc
        · show μ' a = μ a
          rw [hlow a ha, hfr a ha]
      · simp only [sr2lake3sCoreE, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl <;> first | trivial | exact (hRBe _ (by norm_num)).1
      · simp only [sr2lake3sCoreE, List.map]
        rw [(hRBe 0 (by norm_num)).2, (hRBe 1 (by norm_num)).2, (hRBe 2 (by norm_num)).2,
          (hRBe 3 (by norm_num)).2, (hRBe 4 (by norm_num)).2, (hRBe 5 (by norm_num)).2]
        simp only [Expr.val]
        rw [hl5 9 (by omega), hl5 3 (by omega), hl5 15 (by omega), hl5 4 (by omega),
          hl5 11 (by omega), hl5 16 (by omega), hl5 2 (by omega), hl5 6 (by omega), e19, e20, e21,
          e22, f9, f3, f15, f4, f11, f16, f2, f6, ha1, ha2, ha3, ha4]
        rfl
      · simp only [sr2lake3sCoreE, sr2lake3sRB, List.map, Expr.cost, List.sum_cons, List.sum_nil]
        omega
    · exact Ends.ite (sr2lake3sTopT es.length Tp TC - 5) (by simp [Cond.Safe, Expr.Safe]; omega)
        (fun _ => Ends.ite (sr2lake3sTopT es.length Tp TC - 10)
          (by simp [Cond.Safe, Expr.Safe]; omega)
          (fun hc => absurd (by simp only [Cond.Holds, Expr.val] at hc; rw [f3] at hc; exact_mod_cast hc) hJ)
          (fun _ => (sr2lake3s_deg f16 (hdeg (by omega)).1 (hdeg (by omega)).2.1
            (hdeg (by omega)).2.2 hsw).mono (by simp [sr2lake3sTopT]; omega) fun _ h => h)
          (by simp [Cond.cost, Expr.cost]; omega))
        (fun hc => absurd (by simp only [Cond.Holds, Expr.val]; rw [f1]; exact_mod_cast hR) hc)
        (by simp [Cond.cost, Expr.cost, sr2lake3sTopT]; omega)
  · exact Ends.ite (sr2lake3sTopT es.length Tp TC - 5) (by simp [Cond.Safe, Expr.Safe]; omega)
      (fun hc => absurd (by simp only [Cond.Holds, Expr.val] at hc; rw [f1] at hc; exact_mod_cast hc) hR)
      (fun _ => (sr2lake3s_deg f16 (hdeg (by omega)).1 (hdeg (by omega)).2.1
        (hdeg (by omega)).2.2 hsw).mono (by simp [sr2lake3sTopT]; omega) fun _ h => h)
      (by simp [Cond.cost, Expr.cost, sr2lake3sTopT]; omega)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
| Stub | Meaning | Reuse | Size |
|---|---|---|---|
| `sr2bd_band_of_batch` (S1b-0) | exponents (hspec); clamp `Kd ≤ numJ`; `eb = max 0 (⌈log₂ Kd⌉ − (eB − ew))` capped at `ew − eG − 1`; two-cap packing (close a group at `2^eb` rows or `2^{eA}` reads, skip empty rows); batches of `2^{eR − eb}` groups; call the batch per batch, concatenating outputs; `#batches ≤ 2 + numR/N^R·N^η + nReads·Kd/N^{F−w}·N^{3η}` | `srLinearBatchPacking_bound`, ModSrNodeArenaSub (`srGroupToBatchBody`), ModSrNodeStepPack | M-L |
| `sr2bd_batch_of_round` (S1b-1) | set `FLAG = 1` on the batch reads; call rounds while some read is pending (≤ log₂ nReads + 1 rounds, the round halves the pending count); concatenate outputs (each read registered once, so the lists are disjoint) | — | M |
| `sr2bd_round_of_cap` (S1b-2) | phase edges request → other row of its group, cost `δ ↦ HIST(r', i, e − δ)` (`sr2bdGroupInst_deg_le`); greedy (`srGreedyPhase_ends`, `greedyPhase_bound`); register pending reads with `2^w · interference ≤ 2 · 2^eb · capB` (Markov: at least half, `sr2bd_sum_deg_le` / HIST mass); build the CSR of `sr2bdGroupInst` (mark arrays of size `2^w` per `(g, j)` and `(g, i)`: rate `R − ζ + B − G + w ≤ F − d`); cap call with `Kc = Kd + 2 · 2^eb · capB / 2^w`; bucket the cap output by group read; probe `L(r, j)` at each registered read (`sr2bd_probe_sound`, `sr2bdGroupInst_complete`) | ModSrPhaseNative, ModSrNodeStepBatchRot (`srRotatedInst`), ModSr2CapRecSplit* (CSR builders), ModSrNodeStepLift (probe) | L (split: phases+registration; group CSR; cap call+de-merge) |

Rates (Sr2StateInv: `w < 1/3`, `B > 3/4`, `A > 3/4`): greedy `Q · E ≤ N^{R+A+w+O(η)} ≤ N^{F−d}`
since `w + d < B`; group CSR `nG · numJ · 2^w ≤ N^{R−ζ+B−G+w} ≤ N^{F−d}` since `w + d < A`.
-/

namespace APSPResearch.Modular.SharedRows

set_option linter.unusedVariables false in
/-- **S1b-0. Band from batches.** -/
def sr2bd_band_of_batch.stmt {S : Sr2NodeSpec} {L : Sr2LaySpec} {m : ℕ} (har : Sr2Arity S m)
    (hspec : Sr2SpecImpl S m) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hbd : Sr2DomBd S)
    (h : Sr2bdBatchRate S) (_ : Sr2BandRate S) :
    Prop := True

set_option linter.unusedVariables false in
/-- **S1b-1. Batch from rounds.** -/
def sr2bd_batch_of_round.stmt {S : Sr2NodeSpec} {L : Sr2LaySpec} {m : ℕ} (har : Sr2Arity S m)
    (hspec : Sr2SpecImpl S m) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (h : Sr2bdRoundRate S) (_ :
    Sr2bdBatchRate S) :
    Prop := True

set_option linter.unusedVariables false in
/-- **S1b-2. Round from the capped solver.** -/
def sr2bd_round_of_cap.stmt {S : Sr2NodeSpec} {L : Sr2LaySpec} {m : ℕ} (har : Sr2Arity S m)
    (hspec : Sr2SpecImpl S m) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (h : Sr2CapRate S) (_ :
    Sr2bdRoundRate S) :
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
# S2a: the per-tuple corrector from its parts (`ModSr2StepCorrTup`)

`sr2sc_tup_rate_done : type_of% @sr2sc_tup_rate`. Procedure `0` calls the child-solutions part
(`sr2sc_sols_rate`) with `OUT = TEND`, then the expansion part (`sr2sc_expand_rate`) with
`REC = TEND` and `SCR = TEND + 4 nrec`. Stubs used: those of `ModSr2StepCorrTupStubs`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The program -/

/-- Arguments of the child-solutions call: `[N, 2^w, H, TUP, TEND, TEND] ++ es`. -/
def sr2sctArgs2 (m : ℕ) : List Expr :=
  [v 0, v 1, v 5, v 6, v 7, v 7] ++ (List.range m).map fun j => v (8 + j)

/-- Arguments of the expansion call: `[2^w, nP, nReads, BUCKETS, H, TEND, nrec, TEND + 4 nrec]`. -/
def sr2sctArgs3 (m : ℕ) : List Expr :=
  [v 1, v 2, v 3, v 4, v 5, v 7, v (8 + m), v 7 +' k 4 *' v (8 + m)]

/-- Procedure `0`: the two calls. -/
def sr2sctBody (m i2 i3 : ℕ) : Stmt :=
  .call i2 (sr2sctArgs2 m) (8 + m) ;; .call i3 (sr2sctArgs3 m) (9 + m)

/-- The linked program: procedure `0`, then the child-solutions program, then the expansion. -/
def sr2sctProg (m i2 i3 : ℕ) (P2 P3 : Program) : Program :=
  Program.behind [sr2sctBody m (i2 + 1) (i3 + P2.length + 1)] (Program.behind P2 P3)

theorem sr2sctArgs2_cost (m : ℕ) : ((sr2sctArgs2 m).map Expr.cost).sum = 6 + m := by
  have : ((List.range m).map fun j => (v (8 + j) : Expr).cost) = List.replicate m 1 := by
    apply List.ext_getElem <;> simp
  simp only [sr2sctArgs2, List.map_append, List.sum_append, List.map_map, Function.comp_def, this,
    List.sum_replicate]
  simp [Expr.cost]

theorem sr2sctArgs3_cost (m : ℕ) : ((sr2sctArgs3 m).map Expr.cost).sum ≤ 20 := by
  simp [sr2sctArgs3, Expr.cost]

theorem sr2sct_frame8 (x0 x1 x2 x3 x4 x5 x6 x7 : ℤ) (l : List ℤ) (j : ℕ) :
    frame (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: l) (8 + j) = l.getD j 0 := by
  simp only [frame, show 8 + j = j + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega, List.getD_cons_succ]

/-! ## 2. Need -/

/-- Need of the linked program, args `[N, nReads, nP, 2^w, X]` (`X = TEND − TUP`). -/
def sr2sctNeed (s2 k2 s3 k3 : ℕ) (ps : List ℕ) : Need :=
  let B := polyBound s2 k2 [ps.getD 0 0, ps.getD 3 0, ps.getD 4 0] +
    polyBound s3 k3 [ps.getD 3 0, ps.getD 2 0, ps.getD 1 0, ps.getD 4 0 ^ 3] + 4 * ps.getD 4 0 ^ 3
  { word := 64 + B, cells := B, depth := B + 1 }

theorem sr2sct_getD_le (ps : List ℕ) (i : ℕ) : ps.getD i 0 + 1 ≤ (ps.map (· + 1)).prod := by
  induction ps generalizing i with
  | nil => simp
  | cons a t ih =>
    have h1 : 1 ≤ (t.map (· + 1)).prod := by
      have := Light.one_le_polyBound 0 1 t; simpa [polyBound] using this
    cases i with
    | zero => simp only [List.getD_cons_zero, List.map_cons, List.prod_cons]; nlinarith
    | succ i =>
      simp only [List.getD_cons_succ, List.map_cons, List.prod_cons]
      have := ih i; nlinarith

theorem sr2sct_poly_last {s k a b c d d' : ℕ} (h : d ≤ d') :
    polyBound s k [a, b, c, d] ≤ polyBound s k [a, b, c, d'] := by
  simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  gcongr

theorem sr2sctNeed_poly (s2 k2 s3 k3 : ℕ) : PolyNeedN (sr2sctNeed s2 k2 s3 k3) := by
  refine ⟨s2 + s3 + 10, 3 * k2 + 6 * k3 + 3, fun ps => ?_⟩
  set P := (ps.map (· + 1)).prod with hP
  have hP1 : 1 ≤ P := by have := Light.one_le_polyBound 0 1 ps; simpa [polyBound] using this
  have hg : ∀ i, ps.getD i 0 + 1 ≤ P := sr2sct_getD_le ps
  have hX3 : ps.getD 4 0 ^ 3 + 1 ≤ P ^ 3 := by
    have := Nat.pow_le_pow_left (hg 4) 3
    nlinarith [Nat.zero_le (ps.getD 4 0)]
  have hpb : polyBound (s2 + s3 + 10) (3 * k2 + 6 * k3 + 3) ps =
      2 ^ (s2 + s3 + 10) * P ^ (3 * k2 + 6 * k3 + 3) := rfl
  have hA : P ^ (3 * k2) ≤ P ^ (3 * k2 + 6 * k3 + 3) := Nat.pow_le_pow_right hP1 (by omega)
  have hA' : P ^ (6 * k3) ≤ P ^ (3 * k2 + 6 * k3 + 3) := Nat.pow_le_pow_right hP1 (by omega)
  have hA'' : P ^ 3 ≤ P ^ (3 * k2 + 6 * k3 + 3) := Nat.pow_le_pow_right hP1 (by omega)
  have hA1 : 1 ≤ P ^ (3 * k2 + 6 * k3 + 3) := Nat.one_le_pow _ _ hP1
  have h2s : 2 ^ s2 ≤ 2 ^ (s2 + s3 + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3s : 2 ^ s3 ≤ 2 ^ (s2 + s3 + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h8 : 2 ^ 7 ≤ 2 ^ (s2 + s3 + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h10 : 2 ^ (s2 + s3 + 10) = 4 * 2 ^ (s2 + s3 + 8) := by rw [pow_add, pow_add]; ring
  have hB2 : polyBound s2 k2 [ps.getD 0 0, ps.getD 3 0, ps.getD 4 0] ≤
      2 ^ (s2 + s3 + 8) * P ^ (3 * k2 + 6 * k3 + 3) := by
    have hpr : (ps.getD 0 0 + 1) * ((ps.getD 3 0 + 1) * (ps.getD 4 0 + 1)) ≤ P ^ 3 := by
      have := Nat.mul_le_mul (hg 0) (Nat.mul_le_mul (hg 3) (hg 4)); simpa [pow_succ, mul_assoc]
        using this
    have : polyBound s2 k2 [ps.getD 0 0, ps.getD 3 0, ps.getD 4 0] ≤ 2 ^ s2 * P ^ (3 * k2) := by
      simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [pow_mul]; gcongr
    exact this.trans (Nat.mul_le_mul h2s hA)
  have hB3 : polyBound s3 k3 [ps.getD 3 0, ps.getD 2 0, ps.getD 1 0, ps.getD 4 0 ^ 3] ≤
      2 ^ (s2 + s3 + 8) * P ^ (3 * k2 + 6 * k3 + 3) := by
    have hpr : (ps.getD 3 0 + 1) * ((ps.getD 2 0 + 1) * ((ps.getD 1 0 + 1) *
        (ps.getD 4 0 ^ 3 + 1))) ≤ P ^ 6 := by
      have := Nat.mul_le_mul (hg 3) (Nat.mul_le_mul (hg 2) (Nat.mul_le_mul (hg 1) hX3))
      calc _ ≤ P * (P * (P * P ^ 3)) := this
        _ = P ^ 6 := by ring
    have : polyBound s3 k3 [ps.getD 3 0, ps.getD 2 0, ps.getD 1 0, ps.getD 4 0 ^ 3] ≤
        2 ^ s3 * P ^ (6 * k3) := by
      simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [pow_mul]; gcongr
    exact this.trans (Nat.mul_le_mul h3s hA')
  have hB4 : 4 * ps.getD 4 0 ^ 3 ≤ 2 ^ (s2 + s3 + 8) * P ^ (3 * k2 + 6 * k3 + 3) := by
    have : 4 * ps.getD 4 0 ^ 3 ≤ 2 ^ 7 * P ^ 3 := by omega
    exact this.trans (Nat.mul_le_mul h8 hA'')
  have hB5 : 64 ≤ 2 ^ (s2 + s3 + 8) * P ^ (3 * k2 + 6 * k3 + 3) := by
    have : 64 ≤ 2 ^ 7 * 1 := by norm_num
    exact this.trans (Nat.mul_le_mul h8 hA1)
  rw [hpb, h10]
  simp only [sr2sctNeed]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-! ## 3. The glue -/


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
# Shared-rows 2.8532298: S1b-1, batch ⇐ rounds: the pieces (`ModSr2BandRoundLoop`)

The batch procedure (args `sr2bdArgs ++ [OUT, SCRATCH] ++ es`, `es` at `20 ..`) puts the `FLAG`
array at `SCRATCH` (length `tot = eOff numR`), clears it, sets `FLAG[p] = 1` on the read positions
of the rows of the batch, counts the pending reads, and calls the round while some read is
pending, writing the round outputs one after the other from `OUT`. The round's scratch is
`SCRATCH + tot`.

Locals from `c = 20 + m`: `c tot, c+1 x, c+2 y, c+3 k, c+4 cnt, c+5 nsol, c+6 r, c+7 p`.

This file: math helpers, the program, the fill and count loops, the setting of the flags.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Math helpers -/

/-- `srExpSizeExact` is monotone in the rate (also for negative rates). -/
theorem sr2brl_size_mono (n : ℕ) {a b : ℚ} (hab : a ≤ b) :
    srExpSizeExact n a ≤ srExpSizeExact n b := by
  rcases le_or_gt 0 a with ha | ha
  · exact srExpSizeExact_mono n ha hab
  · have : srDyadicExpExact (Nat.log2 n) a = 0 := by
      unfold srDyadicExpExact
      have : a.num.toNat = 0 := Int.toNat_eq_zero.2 (Rat.num_neg.2 ha).le
      simp [this]
    unfold srExpSizeExact
    rw [this, pow_zero]
    exact Nat.one_le_two_pow

/-- Halving lowers the bit length. -/
theorem sr2brl_size_lt {a b : ℕ} (hb : 0 < b) (h : 2 * a ≤ b) : Nat.size a < Nat.size b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [Nat.size_zero]; exact Nat.size_pos.2 hb
  · have h1 : b < 2 ^ Nat.size b := Nat.lt_size_self b
    have h2 : a < 2 ^ (Nat.size b - 1) := by
      have hs : 1 ≤ Nat.size b := Nat.size_pos.2 hb
      have : 2 ^ Nat.size b = 2 * 2 ^ (Nat.size b - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
    have := (Nat.size_le).2 h2
    have hs : 1 ≤ Nat.size b := Nat.size_pos.2 hb
    omega

/-- The row lengths of distinct rows sum to at most the number of reads. -/
theorem sr2brl_rows_sum_le {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) {nB : ℕ} (rows : Fin nB → Fin numR)
    (hinj : Function.Injective rows) :
    ∑ k : Fin nB, (csr.eOff ((rows k).val + 1) - csr.eOff (rows k).val) ≤ csr.eOff numR := by
  classical
  have h1 : ∑ k : Fin nB, (csr.eOff ((rows k).val + 1) - csr.eOff (rows k).val) =
      ∑ v ∈ Finset.univ.image rows, (csr.eOff (v.val + 1) - csr.eOff v.val) := by
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  have h2 : ∑ v ∈ Finset.univ.image rows, (csr.eOff (v.val + 1) - csr.eOff v.val) ≤
      ∑ v : Fin numR, (csr.eOff (v.val + 1) - csr.eOff v.val) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h3 : ∀ n ≤ numR, ∑ v ∈ Finset.range n, (csr.eOff (v + 1) - csr.eOff v) = csr.eOff n := by
    intro n hn
    induction n with
    | zero => simp [csr.heOff_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have := csr.heOff_mono n (by omega)
      omega
  have h4 : ∑ v : Fin numR, (csr.eOff (v.val + 1) - csr.eOff v.val) = csr.eOff numR := by
    rw [Fin.sum_univ_eq_sum_range (fun v => csr.eOff (v + 1) - csr.eOff v), h3 numR le_rfl]
  omega

theorem sr2brl_hist_lt {numR numI Q v i d : ℕ} (hv : v < numR) (hi : i < numI) (hd : d < Q) :
    (v * numI + i) * Q + d < numR * numI * Q := by
  have h1 : v * numI + i + 1 ≤ numR * numI := by nlinarith
  have : (v * numI + i + 1) * Q ≤ numR * numI * Q := Nat.mul_le_mul_right Q h1
  rw [Nat.succ_mul] at this; omega

/-- A read position of a row is below `eOff numR`. -/
theorem sr2brl_atRow_lt {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) {p : ℕ} {v : Fin numR} (h : Sr2bdAtRow csr p v) :
    p < csr.eOff numR :=
  lt_of_lt_of_le h.2 (sr2stT_eOff_mono csr (Nat.succ_le_of_lt v.2) le_rfl)

/-! ## 2. Transport of the batch data -/

/-- A batch descriptor, moved to another memory (keeping `ROWS`, `GOFF` and the CSR) and a
larger `η`. -/
def sr2brlBMove {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ μ' : ℕ → ℤ}
    {csr : SrListCsr inst μ} {N : ℕ} {s : Sr2Lists} {η η' : ℚ} {eb nB nG ROWS GOFF : ℕ}
    (B : Sr2bdBatchIn csr N s η eb nB nG ROWS GOFF) (csr' : SrListCsr inst μ')
    (hoff : csr'.eOff = csr.eOff) (hη : η ≤ η')
    (hrows : ∀ a, ROWS ≤ a → a < ROWS + nB → μ' a = μ a)
    (hgoff : ∀ a, GOFF ≤ a → a < GOFF + nG + 1 → μ' a = μ a) :
    Sr2bdBatchIn csr' N s η' eb nB nG ROWS GOFF where
  rows := B.rows
  goff := B.goff
  rows_inj := B.rows_inj
  rows_mem := fun k => by rw [hrows _ (by omega) (by omega)]; exact B.rows_mem k
  goff_zero := B.goff_zero
  goff_end := B.goff_end
  goff_mono := B.goff_mono
  goff_mem := fun g hg => by rw [hgoff _ (by omega) (by omega)]; exact B.goff_mem g hg
  grp_rows := B.grp_rows
  grp_reads := fun g hg => by
    rw [hoff]
    exact (B.grp_reads g hg).trans (sr2brl_size_mono N (by linarith))
  ngroups := B.ngroups.trans (sr2brl_size_mono N (by linarith))

theorem sr2brlBMove_pos {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ μ' : ℕ → ℤ}
    {csr : SrListCsr inst μ} {N : ℕ} {s : Sr2Lists} {η η' : ℚ} {eb nB nG ROWS GOFF : ℕ}
    (B : Sr2bdBatchIn csr N s η eb nB nG ROWS GOFF) (csr' : SrListCsr inst μ')
    (hoff : csr'.eOff = csr.eOff) (hη : η ≤ η')
    (hrows : ∀ a, ROWS ≤ a → a < ROWS + nB → μ' a = μ a)
    (hgoff : ∀ a, GOFF ≤ a → a < GOFF + nG + 1 → μ' a = μ a) :
    (sr2brlBMove B csr' hoff hη hrows hgoff).pos = B.pos := by
  ext p
  simp only [Sr2bdBatchIn.pos, Sr2bdAtRow, Set.mem_ofPred_eq, sr2brlBMove, hoff]

/-- The common hypotheses, moved to another memory (keeping the inputs), a larger `η` and a
larger scratch pointer. -/
theorem sr2brl_pre_move {S : Sr2NodeSpec} {η η' : ℚ} {N : ℕ} {es : List ℕ}
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ μ' : ℕ → ℤ}
    {csr : SrListCsr inst μ} {lim : Limits} {HIST Kd eb SCRATCH SCRATCH' : ℕ}
    (hP : Sr2bdPre S η N es inst μ csr lim HIST Kd eb SCRATCH)
    (h : ∀ a, sr2stIn csr a → μ' a = μ a)
    (hhist : ∀ a, HIST ≤ a → a < HIST + numR * numI * 2 ^ w → μ' a = μ a)
    (hη : η ≤ η') (hS : SCRATCH ≤ SCRATCH') :
    Sr2bdPre S η' N es inst μ' (sr2nlCsrMove csr h) lim HIST Kd eb SCRATCH' where
  dom := hP.dom
  size := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hP.size
    exact ⟨h1.trans (sr2brl_size_mono N (by linarith)), h2.trans (sr2brl_size_mono N (by linarith)),
      h3.trans (sr2brl_size_mono N (by linarith)), h4.trans (sr2brl_size_mono N (by linarith)),
      h5.trans (sr2brl_size_mono N (by linarith))⟩
  ord := hP.ord
  deg := hP.deg
  shift := hP.shift
  kd := hP.kd.trans (sr2brl_size_mono N (by linarith))
  hist := by
    obtain ⟨h1, h2⟩ := hP.hist
    have hc : ∀ (v : Fin numR) (i : Fin numI) (x : ZMod (2 ^ w)),
        μ' (HIST + (v.val * numI + i.val) * 2 ^ w + x.val) =
          μ (HIST + (v.val * numI + i.val) * 2 ^ w + x.val) := fun v i x =>
      hhist _ (by omega) (by have := sr2brl_hist_lt v.isLt i.isLt (ZMod.val_lt x); omega)
    refine ⟨fun v i x => ?_, fun v i => ?_⟩
    · rw [hc]; exact h1 v i x
    · simp only [hc]; exact h2 v i
  room :=
    { below := fun a ha => lt_of_lt_of_le (hP.room.below a ha) hS
      sentinel := hP.room.sentinel
      lrange := fun p hp => by
        change p < csr.lOff (numR * numJ) at hp
        show 0 ≤ μ' (csr.L_VAL + p) ∧ μ' (csr.L_VAL + p) < 2 ^ w
        rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))]
        exact hP.room.lrange p hp }
  hist_below := hP.hist_below.trans hS


/-! ## 3. The program -/

/-- The forwarded parameters `es` (locals `20 ..`). -/
def sr2brlEsArgs (m : ℕ) : List Expr := (List.range m).map fun q => v (20 + q)

/-- The round call arguments: the 18 batch words, `FLAG = SCRATCH`, `OUT + 5 nsol`,
`SCRATCH + tot`, then `es`. -/
def sr2brlRoundArgs (m : ℕ) : List Expr :=
  (List.range 18).map (fun q => v q) ++
    [v 19, v 18 +' k 5 *' v (20 + m + 5), v 19 +' v (20 + m)] ++ sr2brlEsArgs m

/-- Writes the constant `c` into the cells from the address in local `x` up to the address in
local `y`. -/
def sr2brlFill (x y c : ℕ) : Stmt :=
  .while (v x <' v y) (.store (v x) (k c) ;; .set x (v x +' k 1))

/-- `cnt := #{p < tot : FLAG[p] = 1}`. -/
def sr2brlCount (c : ℕ) : Stmt :=
  .set (c + 4) (k 0) ;; Stmt.for (c + 7) (v c) (.set (c + 4) (v (c + 4) +' M (v 19 +' v (c + 7))))

/-- One row of the batch: `FLAG[eOff r .. eOff (r+1)) := 1` for `r = ROWS[k]`, then `k += 1`. -/
def sr2brlRow (c : ℕ) : Stmt :=
  .set (c + 1) (v 19 +' M (v 6 +' M (v 16 +' v (c + 3)))) ;;
  .set (c + 2) (v 19 +' M (v 6 +' M (v 16 +' v (c + 3)) +' k 1)) ;;
  sr2brlFill (c + 1) (c + 2) 1 ;;
  .set (c + 3) (v (c + 3) +' k 1)

/-- One round: call the round, add its count, recount the pending reads. -/
def sr2brlIter (iR m : ℕ) : Stmt :=
  .call iR (sr2brlRoundArgs m) (20 + m + 6) ;;
  .set (20 + m + 5) (v (20 + m + 5) +' v (20 + m + 6)) ;;
  sr2brlCount (20 + m)

/-- The batch procedure. -/
def sr2brlBody (iR m : ℕ) : Stmt :=
  .set (20 + m) (M (v 6 +' v 1)) ;;
  .set (20 + m + 4) (k 0) ;;
  .set (20 + m + 5) (k 0) ;;
  .set (20 + m + 1) (v 19) ;;
  .set (20 + m + 2) (v 19 +' v (20 + m)) ;;
  sr2brlFill (20 + m + 1) (20 + m + 2) 0 ;;
  .set (20 + m + 3) (k 0) ;;
  .while (v (20 + m + 3) <' v 14) (sr2brlRow (20 + m)) ;;
  sr2brlCount (20 + m) ;;
  .while (k 0 <' v (20 + m + 4)) (sr2brlIter iR m) ;;
  .set 0 (v (20 + m + 5))

/-! ## 4. Locals -/

/-- The locals: the arguments below `c`, `tot`, `cnt`, `nsol`. -/
structure Sr2brlLoc (A : List ℤ) (c tot cnt nsol : ℕ) (loc : ℕ → ℤ) : Prop where
  args : ∀ q < c, loc q = A.getD q 0
  tot : loc c = tot
  cnt : loc (c + 4) = cnt
  nsol : loc (c + 5) = nsol

theorem Sr2brlLoc.upd {A : List ℤ} {c tot cnt nsol : ℕ} {loc : ℕ → ℤ}
    (h : Sr2brlLoc A c tot cnt nsol loc) {x : ℕ} (hx : c < x) (h4 : x ≠ c + 4) (h5 : x ≠ c + 5)
    (z : ℤ) : Sr2brlLoc A c tot cnt nsol (Function.update loc x z) :=
  ⟨fun q hq => by rw [Function.update_of_ne (by omega)]; exact h.args q hq,
    by rw [Function.update_of_ne (by omega)]; exact h.tot,
    by rw [Function.update_of_ne (by omega)]; exact h.cnt,
    by rw [Function.update_of_ne (by omega)]; exact h.nsol⟩

theorem Sr2brlLoc.updCnt {A : List ℤ} {c tot cnt nsol : ℕ} {loc : ℕ → ℤ}
    (h : Sr2brlLoc A c tot cnt nsol loc) (cnt' : ℕ) :
    Sr2brlLoc A c tot cnt' nsol (Function.update loc (c + 4) (cnt' : ℤ)) :=
  ⟨fun q hq => by rw [Function.update_of_ne (by omega)]; exact h.args q hq,
    by rw [Function.update_of_ne (by omega)]; exact h.tot, by simp,
    by rw [Function.update_of_ne (by omega)]; exact h.nsol⟩

theorem Sr2brlLoc.updNsol {A : List ℤ} {c tot cnt nsol : ℕ} {loc : ℕ → ℤ}
    (h : Sr2brlLoc A c tot cnt nsol loc) (nsol' : ℕ) :
    Sr2brlLoc A c tot cnt nsol' (Function.update loc (c + 5) (nsol' : ℤ)) :=
  ⟨fun q hq => by rw [Function.update_of_ne (by omega)]; exact h.args q hq,
    by rw [Function.update_of_ne (by omega)]; exact h.tot,
    by rw [Function.update_of_ne (by omega)]; exact h.cnt, by simp⟩

/-! ## 5. The fill loop -/

section loops

variable {lim : Limits} {P : Program} {d : ℕ}

/-- **The fill loop** writes `c` into the `n` cells from `a` and changes no local but `x`. -/
theorem sr2brl_fill_ends (hs : Std lim) {x y a n c T : ℕ} {loc μ : ℕ → ℤ} {Q : State → Prop}
    (hxy : y ≠ x) (hx : loc x = a) (hy : loc y = (a + n : ℕ)) (ha : a + n ≤ lim.space)
    (hc : (c : ℤ) ≤ lim.word)
    (done : Q ⟨Function.update loc x ((a + n : ℕ) : ℤ), wrote μ a (fun _ => c) n⟩)
    (hT : n * 11 + 4 ≤ T) : Ends lim P d (sr2brlFill x y c) ⟨loc, μ⟩ T Q := by
  have h1 := hs.space_le
  have h2 := hs.const_le
  refine Ends.whileBlock (fun j σ => σ = ⟨Function.update loc x ((a + j : ℕ) : ℤ),
    wrote μ a (fun _ => c) j⟩) n ?start ?round ?done hT
  case start => rw [wrote_zero, Nat.add_zero, ← hx, Function.update_eq_self]
  case round =>
    rintro j _ hj rfl
    have haddr : ((a : ℤ) + j).toNat = a + j := by omega
    refine ⟨by simp, by simp [hxy, hy]; omega, by light_side, ?_⟩
    rw [← wrote_succ]
    simp [haddr, add_assoc]
  case done =>
    rintro _ rfl
    exact ⟨by simp, by simp [hxy, hy], done⟩

/-! ## 6. The count loop -/

/-- The pending count after `j` positions. -/
def sr2brlCnt (μ : ℕ → ℤ) (FLAG j : ℕ) : ℕ :=
  ((Finset.range j).filter fun p => μ (FLAG + p) = 1).card

theorem sr2brlCnt_succ {μ : ℕ → ℤ} {FLAG j : ℕ} (h : μ (FLAG + j) = 0 ∨ μ (FLAG + j) = 1) :
    ((sr2brlCnt μ FLAG (j + 1) : ℕ) : ℤ) = (sr2brlCnt μ FLAG j : ℤ) + μ (FLAG + j) := by
  unfold sr2brlCnt
  rw [Finset.range_add_one, Finset.filter_insert]
  rcases h with h | h
  · rw [if_neg (by rw [h]; norm_num), h, add_zero]
  · rw [if_pos h, Finset.card_insert_of_notMem (by simp), h]; push_cast; ring

theorem sr2brlCnt_le (μ : ℕ → ℤ) (FLAG j : ℕ) : sr2brlCnt μ FLAG j ≤ j := by
  unfold sr2brlCnt
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- **The count loop** sets `cnt` to the number of pending reads. -/
theorem sr2brl_count_ends (hs : Std lim) {A : List ℤ} {c tot cnt nsol FLAG : ℕ}
    {loc μ : ℕ → ℤ} (L : Sr2brlLoc A c tot cnt nsol loc) (h19 : 19 < c)
    (hF : A.getD 19 0 = FLAG) (hsp : FLAG + tot ≤ lim.space)
    (h01 : ∀ p < tot, μ (FLAG + p) = 0 ∨ μ (FLAG + p) = 1) {T : ℕ} (hT : tot * 16 + 10 ≤ T) :
    Ends lim P d (sr2brlCount c) ⟨loc, μ⟩ T
      (fun σ' => σ'.mem = μ ∧ Sr2brlLoc A c tot (sr2brlCnt μ FLAG tot) nsol σ'.loc) := by
  have h1 := hs.space_le
  have h2 := hs.const_le
  unfold sr2brlCount
  refine sr_setThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (by omega)) (by simp [Expr.cost]; omega)
  have L0 := L.updCnt 0
  refine Ends.for (fun j σ => σ.mem = μ ∧ Sr2brlLoc A c tot (sr2brlCnt μ FLAG j) nsol σ.loc)
    tot 7 ?_ ?_ ?_ ?_ (by
      have : ((tot : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : tot ≤ lim.space)
      omega) (by simp [Expr.cost]; omega)
  · exact ⟨rfl, by simpa [sr2brlCnt] using L0.upd (x := c + 7) (by omega) (by omega) (by omega) 0⟩
  · rintro j ⟨loc', μ'⟩ hj hc ⟨hm, Lj⟩
    have hm' := hm.symm
    subst hm'
    change loc' (c + 7) = j at hc
    change Sr2brlLoc A c tot (sr2brlCnt μ FLAG j) nsol loc' at Lj
    have hj' := sr2brlCnt_le μ FLAG j
    have hFv : loc' 19 = FLAG := by rw [Lj.args 19 h19, hF]
    have hval : ((sr2brlCnt μ FLAG (j + 1) : ℕ) : ℤ) = (sr2brlCnt μ FLAG j : ℤ) + μ (FLAG + j) :=
      sr2brlCnt_succ (h01 j hj)
    have hj1 := sr2brlCnt_le μ FLAG (j + 1)
    refine sr_set ((sr2brlCnt μ FLAG (j + 1) : ℕ) : ℤ) ?_ ⟨⟨trivial, ⟨⟨trivial, trivial, ?_⟩,
      ?_, ?_⟩, ?_⟩, ?_⟩ (by simp [Expr.cost])
    · refine ⟨by simp [hc], ⟨rfl, ?_⟩⟩
      exact (Lj.updCnt _).upd (x := c + 7) (by omega) (by omega) (by omega) _
    · simp only [Expr.val, Op.eval, hFv, hc]
      rw [abs_of_nonneg (by positivity)]
      have : ((FLAG + j : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : FLAG + j ≤ lim.space)
      push_cast at this; omega
    · simp only [Expr.val, Op.eval, hFv, hc]; positivity
    · simp only [Expr.val, Op.eval, hFv, hc]
      exact_mod_cast (by omega : FLAG + j < lim.space)
    · simp only [Op.eval, Expr.val, Lj.cnt, hFv, hc]
      rw [show ((FLAG : ℤ) + (j : ℤ)).toNat = FLAG + j by omega, ← hval]
      rw [abs_of_nonneg (by positivity)]
      have : ((tot : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : tot ≤ lim.space)
      push_cast; omega
    · simp only [Expr.val, Op.eval, Lj.cnt, hFv, hc]
      rw [show ((FLAG : ℤ) + (j : ℤ)).toNat = FLAG + j by omega, ← hval]
  · rintro ⟨loc', μ'⟩ _ ⟨h, Lj⟩
    exact ⟨h, Lj⟩
  · rintro j ⟨loc', μ'⟩ _ _ ⟨_, Lj⟩
    exact ⟨trivial, by simpa [Expr.val] using Lj.tot⟩

/-! ## 7. Setting the flags of the batch rows -/

/-- Length of the `j`-th row of the batch. -/
def sr2brlLen {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {nB : ℕ} (rows : Fin nB → Fin numR) (j : ℕ) : ℕ :=
  if h : j < nB then csr.eOff ((rows ⟨j, h⟩).val + 1) - csr.eOff (rows ⟨j, h⟩).val else 0

theorem sr2brl_len_sum {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) {nB : ℕ} (rows : Fin nB → Fin numR)
    (hinj : Function.Injective rows) :
    ∑ j ∈ Finset.range nB, sr2brlLen csr rows j ≤ csr.eOff numR := by
  rw [Finset.sum_range]
  refine le_trans (le_of_eq ?_) (sr2brl_rows_sum_le csr rows hinj)
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [sr2brlLen, k.isLt]

open Classical in
/-- The flag invariant after `j` rows. -/
def Sr2brlRowInv {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) {nB : ℕ} (rows : Fin nB → Fin numR) (A : List ℤ)
    (c tot SCRATCH : ℕ) (μ : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  Sr2brlLoc A c tot 0 0 σ.loc ∧ σ.loc (c + 3) = j ∧ (∀ a < SCRATCH, σ.mem a = μ a) ∧
    ∀ p < tot, σ.mem (SCRATCH + p) =
      if ∃ k : Fin nB, k.val < j ∧ Sr2bdAtRow csr p (rows k) then 1 else 0

theorem sr2brl_row_ends (hs : Std lim) {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) {nB : ℕ} (rows : Fin nB → Fin numR) {A : List ℤ}
    {c tot SCRATCH ROWS : ℕ} {μ : ℕ → ℤ} (h19 : 19 < c)
    (hA6 : A.getD 6 0 = csr.E_OFF) (hA16 : A.getD 16 0 = ROWS) (hA19 : A.getD 19 0 = SCRATCH)
    (htot : tot = csr.eOff numR)
    (hrowsμ : ∀ k : Fin nB, μ (ROWS + k.val) = ((rows k).val : ℤ))
    (hoffμ : ∀ v ≤ numR, μ (csr.E_OFF + v) = (csr.eOff v : ℤ))
    (hROWS : ROWS + nB ≤ SCRATCH) (hEOFF : csr.E_OFF + numR < SCRATCH)
    (hsp : SCRATCH + tot ≤ lim.space) {j : ℕ} (hj : j < nB) {σ : State}
    (hI : Sr2brlRowInv csr rows A c tot SCRATCH μ j σ) :
    Ends lim P d (sr2brlRow c) σ (40 + 11 * sr2brlLen csr rows j)
      (Sr2brlRowInv csr rows A c tot SCRATCH μ (j + 1)) := by
  have h1 := hs.space_le
  have h2 := hs.const_le
  obtain ⟨loc, μ'⟩ := σ
  obtain ⟨L, hk, hbelow, hflag⟩ := hI
  simp only at L hk hbelow hflag
  set r := rows ⟨j, hj⟩ with hr
  have hrl : sr2brlLen csr rows j = csr.eOff (r.val + 1) - csr.eOff r.val := by
    simp [sr2brlLen, hj, hr]
  have hmono := csr.heOff_mono r.val r.isLt
  have hle : csr.eOff (r.val + 1) ≤ tot := htot ▸ sr2stT_eOff_mono csr (Nat.succ_le_of_lt r.isLt) le_rfl
  have hw : ∀ x : ℕ, x ≤ lim.space → ((x : ℕ) : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ lim.space := by exact_mod_cast hx
    omega
  have g19 : loc 19 = ((SCRATCH : ℕ) : ℤ) := by rw [L.args 19 h19, hA19]
  have g6 : loc 6 = ((csr.E_OFF : ℕ) : ℤ) := by rw [L.args 6 (by omega), hA6]
  have g16 : loc 16 = ((ROWS : ℕ) : ℤ) := by rw [L.args 16 (by omega), hA16]
  have m1 : μ' (ROWS + j) = ((r.val : ℕ) : ℤ) := by
    rw [hbelow _ (by omega)]; exact hrowsμ ⟨j, hj⟩
  have m2 : μ' (csr.E_OFF + r.val) = ((csr.eOff r.val : ℕ) : ℤ) := by
    rw [hbelow _ (by have := r.isLt; omega)]; exact hoffμ _ r.isLt.le
  have m3 : μ' (csr.E_OFF + (r.val + 1)) = ((csr.eOff (r.val + 1) : ℕ) : ℤ) := by
    rw [hbelow _ (by have := r.isLt; omega)]; exact hoffμ _ r.isLt
  have gR : SrGives lim ⟨loc, μ'⟩ (M (v 16 +' v (c + 3))) ((r.val : ℕ) : ℤ) :=
    sr_gv_load (sr_gv_addN (sr_gv_var g16) (sr_gv_var hk) (hw _ (by omega))) (by omega) m1
  have hr1 : r.val + 1 ≤ numR := r.isLt
  unfold sr2brlRow
  refine sr_setThen ((SCRATCH + csr.eOff r.val : ℕ) : ℤ) ?_
    (sr_gv_addN (sr_gv_var g19) (sr_gv_load (sr_gv_addN (sr_gv_var g6) gR (hw _ (by omega)))
      (by omega) m2) (hw _ (by omega))) (by simp [Expr.cost]; omega)
  have L1 := L.upd (x := c + 1) (by omega) (by omega) (by omega) ((SCRATCH + csr.eOff r.val : ℕ) : ℤ)
  have gR1 : SrGives lim ⟨Function.update loc (c + 1) ((SCRATCH + csr.eOff r.val : ℕ) : ℤ), μ'⟩
      (M (v 16 +' v (c + 3))) ((r.val : ℕ) : ℤ) :=
    sr_gv_load (sr_gv_addN (sr_gv_var (by rw [Function.update_of_ne (by omega)]; exact g16))
      (sr_gv_var (by rw [Function.update_of_ne (by omega)]; exact hk)) (hw _ (by omega))) (by omega) m1
  refine sr_setThen ((SCRATCH + csr.eOff (r.val + 1) : ℕ) : ℤ) ?_
    (sr_gv_addN (sr_gv_var (by rw [Function.update_of_ne (by omega)]; exact g19))
      (sr_gv_load (sr_gv_addN (sr_gv_addN
        (sr_gv_var (by rw [Function.update_of_ne (by omega)]; exact g6)) gR1 (hw _ (by omega)))
        (sr_gv_const (hw 1 (by omega))) (hw _ (by omega))) (by omega)
        (by rw [show csr.E_OFF + r.val + 1 = csr.E_OFF + (r.val + 1) by omega]; exact m3))
      (hw _ (by omega))) (by simp [Expr.cost]; omega)
  set n := csr.eOff (r.val + 1) - csr.eOff r.val with hn
  set a := SCRATCH + csr.eOff r.val with ha
  refine Ends.next (n * 11 + 4) (sr2brl_fill_ends hs (x := c + 1) (y := c + 2) (a := a) (n := n)
    (by omega) (by simp)
    (by simp [ha, hn]; omega) (by omega) (by omega) ?_ le_rfl) (by simp [Expr.cost]; omega)
  -- the increment
  have gk : SrGives lim ⟨Function.update (Function.update (Function.update loc (c + 1) (a : ℤ))
      (c + 2) ((SCRATCH + csr.eOff (r.val + 1) : ℕ) : ℤ)) (c + 1) ((a + n : ℕ) : ℤ),
      wrote μ' a (fun _ => 1) n⟩ (v (c + 3) +' k 1) ((j + 1 : ℕ) : ℤ) :=
    sr_gv_addN (sr_gv_var (by simp [Function.update_of_ne, hk])) (sr_gv_const (hw 1 (by omega)))
      (hw _ (by omega))
  refine sr_set ((j + 1 : ℕ) : ℤ) ?_ gk (by simp [Expr.cost]; omega)
  refine ⟨?_, by simp, fun a' ha' => ?_, fun p hp => ?_⟩
  · exact ((((L.upd (x := c + 1) (by omega) (by omega) (by omega) _).upd (x := c + 2) (by omega)
      (by omega) (by omega) _).upd (x := c + 1) (by omega) (by omega) (by omega) _).upd
      (x := c + 3) (by omega) (by omega) (by omega) _)
  · simp only
    rw [wrote_rest (by unfold Outside; omega)]
    exact hbelow a' ha'
  · simp only
    unfold wrote
    by_cases hin : a ≤ SCRATCH + p ∧ SCRATCH + p < a + n
    · rw [if_pos hin, if_pos (show ∃ k : Fin nB, k.val < j + 1 ∧ Sr2bdAtRow csr p (rows k) from
        ⟨⟨j, hj⟩, by simp, by unfold Sr2bdAtRow; rw [← hr]; omega⟩)]
      simp
    · rw [if_neg hin, hflag p hp]
      congr 1
      apply propext
      constructor
      · rintro ⟨k', hk', hat⟩; exact ⟨k', by omega, hat⟩
      · rintro ⟨k', hk', hat⟩
        refine ⟨k', ?_, hat⟩
        by_contra hcon
        have : k' = ⟨j, hj⟩ := Fin.ext (by simp; omega)
        subst this
        unfold Sr2bdAtRow at hat
        rw [← hr] at hat
        omega

open Classical in
/-- **Setting the flags.** -/
theorem sr2brl_rows_ends (hs : Std lim) {numR numI numJ w : ℕ}
    {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) {nB : ℕ}
    (rows : Fin nB → Fin numR) (hinj : Function.Injective rows) {A : List ℤ}
    {c tot SCRATCH ROWS : ℕ} {μ : ℕ → ℤ} {loc : ℕ → ℤ} (h19 : 19 < c)
    (hA6 : A.getD 6 0 = csr.E_OFF) (hA14 : A.getD 14 0 = nB) (hA16 : A.getD 16 0 = ROWS)
    (hA19 : A.getD 19 0 = SCRATCH)
    (htot : tot = csr.eOff numR)
    (hrowsμ : ∀ k : Fin nB, μ (ROWS + k.val) = ((rows k).val : ℤ))
    (hoffμ : ∀ v ≤ numR, μ (csr.E_OFF + v) = (csr.eOff v : ℤ))
    (hROWS : ROWS + nB ≤ SCRATCH) (hEOFF : csr.E_OFF + numR < SCRATCH)
    (hsp : SCRATCH + tot ≤ lim.space)
    (L : Sr2brlLoc A c tot 0 0 loc) (hk : loc (c + 3) = 0)
    (hz : ∀ p < tot, μ (SCRATCH + p) = 0) {T : ℕ} (hT : 44 * nB + 11 * tot + 4 ≤ T) :
    Ends lim P d (.while (v (c + 3) <' v 14) (sr2brlRow c)) ⟨loc, μ⟩ T
      (fun σ' => Sr2brlLoc A c tot 0 0 σ'.loc ∧ (∀ a < SCRATCH, σ'.mem a = μ a) ∧
        ∀ p < tot, σ'.mem (SCRATCH + p) =
          if ∃ k : Fin nB, Sr2bdAtRow csr p (rows k) then 1 else 0) := by
  have h1 := hs.space_le
  have h2 := hs.const_le
  have g14 : loc 14 = ((nB : ℕ) : ℤ) := by rw [L.args 14 (by omega), hA14]
  refine (Ends.while (Sr2brlRowInv csr rows A c tot SCRATCH μ) nB
    (fun j => 40 + 11 * sr2brlLen csr rows j) ?_ ?_ ?_).mono ?_ (fun _ h => h)
  · refine ⟨L, hk, fun a _ => rfl, fun p hp => ?_⟩
    show μ (SCRATCH + p) = _
    rw [hz p hp, if_neg]
    rintro ⟨k', hk', -⟩; omega
  · intro j σ hj hI
    refine ⟨⟨trivial, trivial⟩, ?_, sr2brl_row_ends hs csr rows h19 hA6 hA16 hA19 htot hrowsμ hoffμ
      hROWS hEOFF hsp hj hI⟩
    obtain ⟨L', hk', -⟩ := hI
    simp only [Cond.Holds, Expr.val, hk', L'.args 14 (by omega), hA14]
    exact_mod_cast hj
  · intro σ hI
    obtain ⟨L', hk', hb, hf⟩ := hI
    refine ⟨⟨trivial, trivial⟩, ?_, L', hb, fun p hp => ?_⟩
    · simp only [Cond.Holds, Expr.val, hk', L'.args 14 (by omega), hA14] <;> exact lt_irrefl _
    · rw [hf p hp]
      congr 1
      apply propext
      exact ⟨fun ⟨k', _, h⟩ => ⟨k', h⟩, fun ⟨k', h⟩ => ⟨k', k'.isLt, h⟩⟩
  · have hsum := sr2brl_len_sum csr rows hinj
    rw [← htot] at hsum
    have e : ∀ i, ((v (c + 3) <' v 14).cost + 1 + (40 + 11 * sr2brlLen csr rows i)) =
        44 + 11 * sr2brlLen csr rows i := fun i => by simp [Cond.cost, Expr.cost]; omega
    simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      ← Finset.mul_sum]
    simp only [Cond.cost, Expr.cost]
    omega

end loops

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
# Shared-rows 2.8532298: S1b-1, one round of the batch loop (`ModSr2BandRoundIter`)

The loop invariant `Sr2brlInv` (outputs so far = solutions at the batch reads that are no longer
pending) and one round `sr2brl_iter_ends`: call the round contract, add its count, recount.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Arguments -/

/-- The batch arguments. -/
def sr2brlA {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (N : ℕ) (csr : SrListCsr inst μ) (HIST Kd eb nB nG ROWS GOFF OUT SCRATCH : ℕ)
    (es : List ℕ) : List ℤ :=
  sr2bdArgs N csr HIST Kd eb nB nG ROWS GOFF ++ [(OUT : ℤ), (SCRATCH : ℤ)] ++
    es.map (fun e : ℕ => (e : ℤ))

theorem sr2brl_args_len {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (N : ℕ) (csr : SrListCsr inst μ) (HIST Kd eb nB nG ROWS GOFF : ℕ) :
    (sr2bdArgs N csr HIST Kd eb nB nG ROWS GOFF).length = 18 := by
  simp [sr2bdArgs, sr2stCsrArgs]

theorem sr2brl_A_get {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (N : ℕ) (csr : SrListCsr inst μ) (HIST Kd eb nB nG ROWS GOFF OUT SCRATCH : ℕ)
    (es : List ℕ) :
    let A := sr2brlA N csr HIST Kd eb nB nG ROWS GOFF OUT SCRATCH es
    A.getD 1 0 = numR ∧ A.getD 6 0 = csr.E_OFF ∧ A.getD 14 0 = nB ∧ A.getD 16 0 = ROWS ∧
    A.getD 18 0 = OUT ∧ A.getD 19 0 = SCRATCH ∧
    ∀ q, A.getD (20 + q) 0 = (es.map (fun e : ℕ => (e : ℤ))).getD q 0 := by
  intro A
  simp only [A, sr2brlA, sr2bdArgs, sr2stCsrArgs, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero, true_and]
  intro q
  rw [show 20 + q = q + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
    by omega]
  simp only [List.getD_cons_succ]

theorem sr2brl_pre_vals {loc : ℕ → ℤ} {μ : ℕ → ℤ} {A pre t : List ℤ} {n : ℕ}
    (hlen : pre.length = n) (hA : A = pre ++ t) (h : ∀ q < n, loc q = A.getD q 0) :
    ((List.range n).map fun q => v q).map (·.val ⟨loc, μ⟩) = pre := by
  apply List.ext_getElem (by simp [hlen])
  intro q h1 h2
  simp only [List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply, Expr.val]
  have hq : q < n := by simpa using h1
  rw [h q hq, hA, List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem _ _ h2]

theorem sr2brl_es_vals {loc : ℕ → ℤ} {μ : ℕ → ℤ} {m : ℕ} {es : List ℕ} (hm : es.length = m)
    (h : ∀ q < m, loc (20 + q) = (es.map (fun e : ℕ => (e : ℤ))).getD q 0) :
    (sr2brlEsArgs m).map (·.val ⟨loc, μ⟩) = es.map (fun e : ℕ => (e : ℤ)) := by
  apply List.ext_getElem
  · simp [sr2brlEsArgs, hm]
  · intro q h1 h2
    simp only [sr2brlEsArgs, List.map_map, List.getElem_map, List.getElem_range,
      Function.comp_apply, Expr.val]
    have hq : q < m := by simpa [sr2brlEsArgs] using h1
    rw [h q hq, List.getD_eq_getElem _ _ h2, List.getElem_map]

theorem sr2brl_roundArgs_cost (m : ℕ) : ((sr2brlRoundArgs m).map Expr.cost).sum = 27 + m := by
  have h1 : (((List.range 18).map fun q => v q).map Expr.cost).sum = 18 := by
    simp [List.map_map, Function.comp_def, Expr.cost]
  have h2 : ((sr2brlEsArgs m).map Expr.cost).sum = m := by
    simp [sr2brlEsArgs, List.map_map, Function.comp_def, Expr.cost]
  simp only [sr2brlRoundArgs, List.map_append, List.sum_append, h1, h2, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
  omega

/-! ## 2. Hypotheses and invariant -/

section iter

variable {lim : Limits} {P : Program} {dp iR m : ℕ} {S : Sr2NodeSpec} {ηb ηr : ℚ} {N : ℕ}
  {es : List ℕ} {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
  {csr0 : SrListCsr inst μ0} {HIST Kd eb nB nG ROWS GOFF OUT SCRATCH TR : ℕ}

/-- The round contract at the fixed data, for any memory. -/
def Sr2brlRoundOK (lim : Limits) (P : Program) (dp iR : ℕ) (S : Sr2NodeSpec) (ηr : ℚ) (N : ℕ)
    (es : List ℕ) {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (HIST Kd eb nB nG ROWS GOFF SCRATCH tot TR : ℕ) : Prop :=
  ∀ (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (B : Sr2bdBatchIn csr N (S.st (es.map (srExchRate N))) ηr eb nB nG ROWS GOFF) (OUT' : ℕ),
    Sr2bdPre S ηr N es inst μ csr lim HIST Kd eb (SCRATCH + tot) →
    csr.eOff numR = tot →
    (∀ p < csr.eOff numR, μ (SCRATCH + p) = 0 ∨ μ (SCRATCH + p) = 1) →
    ↑(sr2bdPend csr μ SCRATCH) ⊆ B.pos →
    OUT' + 5 * (sr2bdSolsAt csr ↑(sr2bdPend csr μ SCRATCH)).card ≤ SCRATCH + tot →
    (∀ a, (sr2bdIn csr HIST nB nG ROWS GOFF a ∨ (SCRATCH ≤ a ∧ a < SCRATCH + csr.eOff numR)) →
      a < OUT' ∨ OUT' + 5 * (sr2bdSolsAt csr ↑(sr2bdPend csr μ SCRATCH)).card ≤ a) →
    Meets lim P iR (dp + 1)
      (sr2bdArgs N csr HIST Kd eb nB nG ROWS GOFF ++
        [(SCRATCH : ℤ), (OUT' : ℤ), ((SCRATCH + tot : ℕ) : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      TR
      (fun res μ' => ∃ reg : Finset ℕ, reg ⊆ sr2bdPend csr μ SCRATCH ∧
        sr2bdPend csr μ' SCRATCH = sr2bdPend csr μ SCRATCH \ reg ∧
        (∀ p < csr.eOff numR, μ' (SCRATCH + p) = 0 ∨ μ' (SCRATCH + p) = 1) ∧
        2 * (sr2bdPend csr μ' SCRATCH).card ≤ (sr2bdPend csr μ SCRATCH).card ∧
        Sr2bdOut (sr2bdSolsAt csr ↑reg) OUT' (SCRATCH + tot)
          (fun a => a < SCRATCH ∨ SCRATCH + csr.eOff numR ≤ a) μ res μ')

/-- Hypotheses of the batch loop. -/
structure Sr2brlHyp (lim : Limits) (P : Program) (dp iR m : ℕ) (S : Sr2NodeSpec) (ηb ηr : ℚ)
    (N : ℕ) (es : List ℕ) {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (μ0 : ℕ → ℤ) (csr0 : SrListCsr inst μ0) (HIST Kd eb nB nG ROWS GOFF OUT SCRATCH TR : ℕ)
    (B0 : Sr2bdBatchIn csr0 N (S.st (es.map (srExchRate N))) ηb eb nB nG ROWS GOFF) : Prop where
  hm : es.length = m
  std : Std lim
  pre : Sr2bdPre S ηb N es inst μ0 csr0 lim HIST Kd eb SCRATCH
  hη : ηb ≤ ηr
  rowsB : ROWS + nB ≤ SCRATCH
  goffB : GOFF + nG + 1 ≤ SCRATCH
  outB : OUT + 5 * (sr2bdSolsAt csr0 B0.pos).card ≤ SCRATCH
  inDisj : ∀ a, sr2bdIn csr0 HIST nB nG ROWS GOFF a →
    a < OUT ∨ OUT + 5 * (sr2bdSolsAt csr0 B0.pos).card ≤ a
  space : SCRATCH + csr0.eOff numR ≤ lim.space
  depth : dp < lim.depth
  round : Sr2brlRoundOK lim P dp iR S ηr N es inst HIST Kd eb nB nG ROWS GOFF SCRATCH
    (csr0.eOff numR) TR

/-- The loop invariant. -/
def Sr2brlInv (m : ℕ) (N : ℕ) (es : List ℕ) {numR numI numJ w : ℕ}
    {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (csr0 : SrListCsr inst μ0)
    {st : Sr2Lists} {ηb : ℚ} {eb nB nG ROWS GOFF : ℕ} (HIST Kd OUT SCRATCH : ℕ)
    (B0 : Sr2bdBatchIn csr0 N st ηb eb nB nG ROWS GOFF) (σ : State) : Prop :=
  ∃ Lacc : List (SrSol numR numI numJ w),
    Sr2brlLoc (sr2brlA N csr0 HIST Kd eb nB nG ROWS GOFF OUT SCRATCH es) (20 + m)
      (csr0.eOff numR) (sr2brlCnt σ.mem SCRATCH (csr0.eOff numR)) Lacc.length σ.loc ∧
    Lacc.Nodup ∧ Lacc.toFinset = sr2bdSolsAt csr0 (B0.pos \ ↑(sr2bdPend csr0 σ.mem SCRATCH)) ∧
    Seg σ.mem OUT (Lacc.flatMap srSolWords) ∧
    (∀ a < SCRATCH, (a < OUT ∨ OUT + 5 * Lacc.length ≤ a) → σ.mem a = μ0 a) ∧
    (∀ p < csr0.eOff numR, σ.mem (SCRATCH + p) = 0 ∨ σ.mem (SCRATCH + p) = 1) ∧
    ↑(sr2bdPend csr0 σ.mem SCRATCH) ⊆ B0.pos

theorem sr2brl_cnt_eq {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    (csr0 : SrListCsr inst μ0) (μ : ℕ → ℤ) (FLAG : ℕ) :
    sr2brlCnt μ FLAG (csr0.eOff numR) = (sr2bdPend csr0 μ FLAG).card := rfl

/-- The batch positions split into the done ones and the pending ones. -/
theorem sr2brl_split {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    (csr0 : SrListCsr inst μ0) {Bp : Set ℕ} {Pd : Finset ℕ} (h : ↑Pd ⊆ Bp) :
    (sr2bdSolsAt csr0 Bp).card =
      (sr2bdSolsAt csr0 (Bp \ ↑Pd)).card + (sr2bdSolsAt csr0 ↑Pd).card := by
  have hU : Bp = (Bp \ ↑Pd) ∪ ↑Pd := by
    ext p; constructor
    · intro hp; by_cases hq : p ∈ (↑Pd : Set ℕ)
      · exact Or.inr hq
      · exact Or.inl ⟨hp, hq⟩
    · rintro (⟨hp, -⟩ | hp)
      · exact hp
      · exact h hp
  conv_lhs => rw [hU]
  rw [sr2bdSolsAt_union]
  exact Finset.card_union_of_disjoint (sr2bdSolsAt_disjoint csr0 Set.disjoint_sdiff_left)

/-- Halving keeps the count `≤` and lowers the bit length. -/
theorem sr2brl_sets {Bp : Set ℕ} {Pd reg : Finset ℕ} (hsub : ↑Pd ⊆ Bp) (hreg : reg ⊆ Pd) :
    Bp \ ↑(Pd \ reg) = (Bp \ ↑Pd) ∪ ↑reg := by
  ext p
  simp only [Finset.coe_sdiff, Set.mem_diff, Set.mem_union, Finset.mem_coe]
  constructor
  · rintro ⟨hp, hn⟩
    by_cases h : p ∈ Pd
    · exact Or.inr (by by_contra h'; exact hn ⟨h, h'⟩)
    · exact Or.inl ⟨hp, h⟩
  · rintro (⟨hp, hn⟩ | hp)
    · exact ⟨hp, fun h => hn h.1⟩
    · exact ⟨hsub (Finset.mem_coe.2 (hreg hp)), fun h => h.2 hp⟩

set_option maxHeartbeats 4000000 in
/-- **One round of the batch loop.** -/
theorem sr2brl_iter_ends
    {B0 : Sr2bdBatchIn csr0 N (S.st (es.map (srExchRate N))) ηb eb nB nG ROWS GOFF}
    (Hy : Sr2brlHyp lim P dp iR m S ηb ηr N es inst μ0 csr0 HIST Kd eb nB nG ROWS GOFF OUT
      SCRATCH TR B0) {σ : State}
    (hI : Sr2brlInv m N es csr0 HIST Kd OUT SCRATCH B0 σ)
    (hc : 0 < sr2brlCnt σ.mem SCRATCH (csr0.eOff numR)) :
    Ends lim P dp (sr2brlIter iR m) σ (TR + m + csr0.eOff numR * 16 + 50)
      (fun σ' => Sr2brlInv m N es csr0 HIST Kd OUT SCRATCH B0 σ' ∧
        Nat.size (sr2brlCnt σ'.mem SCRATCH (csr0.eOff numR)) <
          Nat.size (sr2brlCnt σ.mem SCRATCH (csr0.eOff numR))) := by
  obtain ⟨loc, μ⟩ := σ
  obtain ⟨Lacc, L, hnd, hfs, hseg, hkeep, h01, hsub⟩ := hI
  change Sr2brlLoc _ (20 + m) _ (sr2brlCnt μ SCRATCH (csr0.eOff numR)) Lacc.length loc at L
  change Lacc.toFinset = sr2bdSolsAt csr0 (B0.pos \ ↑(sr2bdPend csr0 μ SCRATCH)) at hfs
  change Seg μ OUT _ at hseg
  change ∀ a < SCRATCH, _ → μ a = μ0 a at hkeep
  change ∀ p < csr0.eOff numR, μ (SCRATCH + p) = 0 ∨ μ (SCRATCH + p) = 1 at h01
  change ↑(sr2bdPend csr0 μ SCRATCH) ⊆ B0.pos at hsub
  change 0 < sr2brlCnt μ SCRATCH (csr0.eOff numR) at hc
  have hs := Hy.std
  have hsw := hs.space_le
  have hcw := hs.const_le
  set tot := csr0.eOff numR with htot
  set Pd := sr2bdPend csr0 μ SCRATCH with hPd
  obtain ⟨g1, g6, g14, g16, g18, g19, ges⟩ :=
    sr2brl_A_get N csr0 HIST Kd eb nB nG ROWS GOFF OUT SCRATCH es
  set A := sr2brlA N csr0 HIST Kd eb nB nG ROWS GOFF OUT SCRATCH es with hA
  have hsplit := sr2brl_split csr0 hsub
  have hLlen : Lacc.length = (sr2bdSolsAt csr0 (B0.pos \ ↑Pd)).card := by
    rw [← hfs, List.toFinset_card_of_nodup hnd]
  have hout := Hy.outB
  have hsp := Hy.space
  -- the inputs are unchanged
  have hin : ∀ a, sr2bdIn csr0 HIST nB nG ROWS GOFF a → μ a = μ0 a := by
    intro a ha
    have hlt : a < SCRATCH := by
      rcases ha with h | h | h | h
      · exact Hy.pre.room.below a h
      · have := Hy.pre.hist_below; omega
      · have := Hy.rowsB; omega
      · have := Hy.goffB; omega
    apply hkeep a hlt
    rcases Hy.inDisj a ha with h | h
    · exact Or.inl h
    · right; omega
  have hcsr : ∀ a, sr2stIn csr0 a → μ a = μ0 a := fun a ha => hin a (Or.inl ha)
  set csr : SrListCsr inst μ := sr2nlCsrMove csr0 hcsr with hcsr_def
  have hrowsA : ∀ a, ROWS ≤ a → a < ROWS + nB → μ a = μ0 a :=
    fun a h1 h2 => hin a (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
  have hgoffA : ∀ a, GOFF ≤ a → a < GOFF + nG + 1 → μ a = μ0 a :=
    fun a h1 h2 => hin a (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
  set B := sr2brlBMove B0 csr rfl Hy.hη hrowsA hgoffA with hB
  have hBpos : B.pos = B0.pos := sr2brlBMove_pos B0 csr rfl Hy.hη hrowsA hgoffA
  have pre' := sr2brl_pre_move Hy.pre hcsr
    (fun a h1 h2 => hin a (Or.inr (Or.inl ⟨h1, h2⟩))) Hy.hη (Nat.le_add_right SCRATCH tot)
  have hsolsEq : ∀ Q : Set ℕ, sr2bdSolsAt csr Q = sr2bdSolsAt csr0 Q := fun _ => rfl
  have hpendEq : ∀ μ' : ℕ → ℤ, sr2bdPend csr μ' SCRATCH = sr2bdPend csr0 μ' SCRATCH :=
    fun _ => rfl
  set OUT' := OUT + 5 * Lacc.length with hOUT'
  have hout' : OUT' + 5 * (sr2bdSolsAt csr ↑(sr2bdPend csr μ SCRATCH)).card ≤ SCRATCH + tot := by
    show OUT' + 5 * (sr2bdSolsAt csr0 ↑Pd).card ≤ SCRATCH + tot
    omega
  have hdisj' : ∀ a, (sr2bdIn csr HIST nB nG ROWS GOFF a ∨
      (SCRATCH ≤ a ∧ a < SCRATCH + csr.eOff numR)) →
      a < OUT' ∨ OUT' + 5 * (sr2bdSolsAt csr ↑(sr2bdPend csr μ SCRATCH)).card ≤ a := by
    show ∀ a, (sr2bdIn csr0 HIST nB nG ROWS GOFF a ∨ (SCRATCH ≤ a ∧ a < SCRATCH + tot)) →
      a < OUT' ∨ OUT' + 5 * (sr2bdSolsAt csr0 ↑Pd).card ≤ a
    rintro a (ha | ha)
    · rcases Hy.inDisj a ha with h | h
      · left; omega
      · right; omega
    · right; omega
  have hR := Hy.round μ csr B OUT' pre' rfl h01 (by rw [hBpos]; exact hsub) hout' hdisj'
  have hargs : sr2bdArgs N csr HIST Kd eb nB nG ROWS GOFF =
      sr2bdArgs N csr0 HIST Kd eb nB nG ROWS GOFF := rfl
  rw [hargs] at hR
  have hm := Hy.hm
  have hw : ∀ x : ℕ, x ≤ lim.space → ((x : ℕ) : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ lim.space := by exact_mod_cast hx
    omega
  have gN : loc (20 + m + 5) = ((Lacc.length : ℕ) : ℤ) := L.nsol
  have gT : loc (20 + m) = ((tot : ℕ) : ℤ) := L.tot
  have g18' : loc 18 = ((OUT : ℕ) : ℤ) := by rw [L.args 18 (by omega), g18]
  have g19' : loc 19 = ((SCRATCH : ℕ) : ℤ) := by rw [L.args 19 (by omega), g19]
  have gO : SrGives lim ⟨loc, μ⟩ (v 18 +' k 5 *' v (20 + m + 5)) ((OUT' : ℕ) : ℤ) :=
    sr_gv_addN (sr_gv_var g18') (sr_gv_mulN (sr_gv_const (by omega)) (sr_gv_var gN)
      (hw _ (by omega))) (hw _ (by omega))
  have gS : SrGives lim ⟨loc, μ⟩ (v 19 +' v (20 + m)) ((SCRATCH + tot : ℕ) : ℤ) :=
    sr_gv_addN (sr_gv_var g19') (sr_gv_var gT) (hw _ (by omega))
  unfold sr2brlIter
  refine Ends.callThen hR ?_ ⟨fun e he => ?_, ?_⟩ Hy.depth
    (by rw [sr2brl_roundArgs_cost]; omega)
  rotate_left
  · simp only [sr2brlRoundArgs, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, sr2brlEsArgs] at he
    rcases he with ((⟨q, -, rfl⟩ | rfl | rfl | rfl) | ⟨q, -, rfl⟩)
    · trivial
    · trivial
    · exact gO.1
    · exact gS.1
    · trivial
  · simp only [sr2brlRoundArgs, List.map_append]
    rw [sr2brl_pre_vals (sr2brl_args_len N csr0 HIST Kd eb nB nG ROWS GOFF)
      (show A = sr2bdArgs N csr0 HIST Kd eb nB nG ROWS GOFF ++
        ([(OUT : ℤ), (SCRATCH : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) by
          rw [hA, sr2brlA, List.append_assoc]) (fun q hq => L.args q (by omega)),
      sr2brl_es_vals hm (fun q hq => (L.args (20 + q) (by omega)).trans (ges q))]
    simp only [List.map_cons, List.map_nil]
    rw [gO.2, gS.2]
    simp only [Expr.val, g19', List.append_assoc, List.cons_append, List.nil_append]
    rfl
  intro r μ1 hpost
  obtain ⟨reg, hreg, hpend1, h011, hhalf, outList, hnd2, hfs2, hr, hseg2, hkeep2⟩ := hpost
  rw [hpendEq] at hreg hpend1 hhalf
  rw [hpendEq] at hpend1
  change ∀ p < tot, _ at h011
  rw [sr2brl_roundArgs_cost]
  have hlen2 : outList.length = (sr2bdSolsAt csr0 ↑reg).card := by
    rw [← List.toFinset_card_of_nodup hnd2, hfs2]; rfl
  have hregle : (sr2bdSolsAt csr0 ↑reg).card ≤ (sr2bdSolsAt csr0 ↑Pd).card :=
    Finset.card_le_card (sr2bdSolsAt_mono csr0 (Finset.coe_subset.2 hreg))
  have L1 := L.upd (x := 20 + m + 6) (by omega) (by omega) (by omega) r
  refine sr_setThen ((Lacc.length + outList.length : ℕ) : ℤ) ?_
    (sr_gv_addN (sr_gv_var L1.nsol) (sr_gv_var (by simp [hr])) (hw _ (by omega)))
    (by simp [Expr.cost]; omega)
  have L2 := L1.updNsol (Lacc.length + outList.length)
  refine (sr2brl_count_ends hs L2 (by omega) g19 hsp h011 (T := tot * 16 + 10) le_rfl).mono
    (by simp [Expr.cost]; omega) ?_
  rintro ⟨loc3, μ3⟩ ⟨hμ3, L3⟩
  change μ3 = μ1 at hμ3
  have hμ3' := hμ3.symm
  subst hμ3'
  -- the new invariant
  have hsets := sr2brl_sets hsub hreg
  refine ⟨⟨Lacc ++ outList, by simpa using L3, ?_, ?_, ?_, ?_, h011, ?_⟩, ?_⟩
  · -- no duplicates
    refine List.Nodup.append hnd hnd2 ?_
    intro x hx1 hx2
    have h1 : x ∈ sr2bdSolsAt csr0 (B0.pos \ ↑Pd) := by rw [← hfs]; exact List.mem_toFinset.2 hx1
    have h2 : x ∈ sr2bdSolsAt csr0 ↑reg := by
      have := List.mem_toFinset.2 hx2; rw [hfs2] at this; exact this
    refine Finset.disjoint_left.1 (sr2bdSolsAt_disjoint csr0 ?_) h1 h2
    rw [Set.disjoint_left]
    intro p hp hp'
    exact hp.2 (Finset.mem_coe.2 (hreg (Finset.mem_coe.1 hp')))
  · show (Lacc ++ outList).toFinset = sr2bdSolsAt csr0 (B0.pos \ ↑(sr2bdPend csr0 μ1 SCRATCH))
    rw [hpend1, hsets, sr2bdSolsAt_union, List.toFinset_append, hfs, hfs2]
    rfl
  · show Seg μ1 OUT ((Lacc ++ outList).flatMap srSolWords)
    rw [List.flatMap_append]
    refine sr2nl_seg_append ?_ ?_
    · refine Seg.congr hseg fun i hi => ?_
      rw [srSolWords_flatMap_length] at hi
      exact hkeep2 (OUT + i) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
    · rw [srSolWords_flatMap_length]; exact hseg2
  · intro a ha hor
    show μ1 a = μ0 a
    simp only [List.length_append] at hor
    rw [hkeep2 a (by omega) (Or.inl ha) (by omega)]
    exact hkeep a ha (by omega)
  · show ↑(sr2bdPend csr0 μ1 SCRATCH) ⊆ B0.pos
    rw [hpend1, Finset.coe_sdiff]
    exact Set.diff_subset.trans hsub
  · show Nat.size (sr2brlCnt μ1 SCRATCH tot) < Nat.size (sr2brlCnt μ SCRATCH tot)
    rw [sr2brl_cnt_eq, sr2brl_cnt_eq]
    rw [sr2brl_cnt_eq] at hc
    exact sr2brl_size_lt hc hhalf

end iter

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
# Shared-rows 2.8532298: S1b-1, the batch procedure (`ModSr2BandRoundRun`)

`sr2brl_meets`: the batch procedure `sr2brlBody` meets the batch postcondition, from the round
contract (`Sr2brlHyp.round`), in `sr2brlT m tot nB TR` steps (`tot = eOff numR`): the
`≤ size tot` rounds of the loop each halve the pending count.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Steps of the batch procedure. -/
def sr2brlT (m tot nB TR : ℕ) : ℕ :=
  100 * (tot + nB + 1) + Nat.size tot * (TR + m + tot * 16 + 60)

theorem sr2brlT_mono {m tot nB TR tot' nB' : ℕ} (h1 : tot ≤ tot') (h2 : nB ≤ nB') :
    sr2brlT m tot nB TR ≤ sr2brlT m tot' nB' TR := by
  unfold sr2brlT
  have := Nat.size_le_size h1
  have : (TR + m + tot * 16 + 60) ≤ (TR + m + tot' * 16 + 60) := by omega
  have : Nat.size tot * (TR + m + tot * 16 + 60) ≤ Nat.size tot' * (TR + m + tot' * 16 + 60) :=
    Nat.mul_le_mul (by assumption) this
  omega

theorem sr2brl_solsAt_empty {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) : sr2bdSolsAt csr ∅ = ∅ := by
  ext s
  simp [sr2bd_mem_solsAt]

section run

variable {lim : Limits} {P : Program} {dp iR m : ℕ} {S : Sr2NodeSpec} {ηb ηr : ℚ} {N : ℕ}
  {es : List ℕ} {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
  {csr0 : SrListCsr inst μ0} {HIST Kd eb nB nG ROWS GOFF OUT SCRATCH TR : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The batch procedure.** -/
theorem sr2brl_meets {iB : ℕ}
    {B0 : Sr2bdBatchIn csr0 N (S.st (es.map (srExchRate N))) ηb eb nB nG ROWS GOFF}
    (Hy : Sr2brlHyp lim P dp iR m S ηb ηr N es inst μ0 csr0 HIST Kd eb nB nG ROWS GOFF OUT
      SCRATCH TR B0)
    (hp : P[iB]? = some (sr2brlBody iR m)) :
    Meets lim P iB dp (sr2brlA N csr0 HIST Kd eb nB nG ROWS GOFF OUT SCRATCH es) μ0
      (sr2brlT m (csr0.eOff numR) nB TR)
      (Sr2bdOut (sr2bdSolsAt csr0 B0.pos) OUT SCRATCH (fun _ => True) μ0) := by
  refine Meets.of_body hp ?_
  have hs := Hy.std
  have hsw := hs.space_le
  have hcw := hs.const_le
  have hsp := Hy.space
  have hm := Hy.hm
  set tot := csr0.eOff numR with htot
  obtain ⟨g1, g6, g14, g16, g18, g19, ges⟩ :=
    sr2brl_A_get N csr0 HIST Kd eb nB nG ROWS GOFF OUT SCRATCH es
  set A := sr2brlA N csr0 HIST Kd eb nB nG ROWS GOFF OUT SCRATCH es with hA
  have hw : ∀ x : ℕ, x ≤ lim.space → ((x : ℕ) : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ lim.space := by exact_mod_cast hx
    omega
  have hEin : sr2stIn csr0 (csr0.E_OFF + numR) := Or.inr (Or.inl ⟨by omega, by omega⟩)
  have hEsc : csr0.E_OFF + numR < SCRATCH := Hy.pre.room.below _ hEin
  have hfA : ∀ q, frame A q = A.getD q 0 := fun q => rfl
  have L0 : Sr2brlLoc A (20 + m) tot 0 0 (Function.update (Function.update (Function.update
      (frame A) (20 + m) (tot : ℤ)) ((20 + m) + 4) ((0 : ℕ) : ℤ)) ((20 + m) + 5) ((0 : ℕ) : ℤ)) :=
    ⟨fun q hq => by simp [Function.update_of_ne (show q ≠ (20 + m) by omega),
        Function.update_of_ne (show q ≠ (20 + m) + 4 by omega), Function.update_of_ne (show q ≠ (20 + m) + 5 by omega),
        hfA],
      by simp [Function.update_of_ne (show (20 + m) ≠ (20 + m) + 4 by omega),
        Function.update_of_ne (show (20 + m) ≠ (20 + m) + 5 by omega)],
      by simp [Function.update_of_ne (show (20 + m) + 4 ≠ (20 + m) + 5 by omega)], by simp⟩
  have hnB : nB ≤ SCRATCH := by have := Hy.rowsB; omega
  unfold sr2brlBody
  -- tot
  refine sr_setThen (tot : ℤ) ?_
    (sr_gv_load (sr_gv_addN (sr_gv_var ((hfA 6).trans g6)) (sr_gv_var ((hfA 1).trans g1))
      (hw _ (by omega))) (by omega) (csr0.heOff_mem numR le_rfl))
    (by simp only [sr2brlT, Expr.cost]; omega)
  refine sr_setThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (hw 0 (by omega)))
    (by simp only [sr2brlT, Expr.cost]; omega)
  refine sr_setThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (hw 0 (by omega)))
    (by simp only [sr2brlT, Expr.cost]; omega)
  have g19' := L0.args 19 (by omega)
  rw [g19] at g19'
  refine sr_setThen ((SCRATCH : ℕ) : ℤ) ?_ (sr_gv_var g19')
    (by simp only [sr2brlT, Expr.cost]; omega)
  have L1 := L0.upd (x := (20 + m) + 1) (by omega) (by omega) (by omega) ((SCRATCH : ℕ) : ℤ)
  have g19'' := L1.args 19 (by omega)
  rw [g19] at g19''
  refine sr_setThen ((SCRATCH + tot : ℕ) : ℤ) ?_
    (sr_gv_addN (sr_gv_var g19'') (sr_gv_var L1.tot) (hw _ hsp))
    (by simp only [sr2brlT, Expr.cost]; omega)
  have L2 := L1.upd (x := (20 + m) + 2) (by omega) (by omega) (by omega) ((SCRATCH + tot : ℕ) : ℤ)
  -- clear the flags
  refine Ends.next (tot * 11 + 4) (sr2brl_fill_ends hs (x := (20 + m) + 1) (y := (20 + m) + 2) (a := SCRATCH)
    (n := tot) (c := 0) (by omega) (by rw [Function.update_of_ne (by omega)]; simp)
    (by simp) hsp (by omega) ?_ le_rfl) (by simp only [sr2brlT, Expr.cost]; omega)
  have L3 := L2.upd (x := (20 + m) + 1) (by omega) (by omega) (by omega) ((SCRATCH + tot : ℕ) : ℤ)
  set μ1 := wrote μ0 SCRATCH (fun _ => ((0 : ℕ) : ℤ)) tot with hμ1
  have hμ1lo : ∀ a < SCRATCH, μ1 a = μ0 a := fun a ha => wrote_rest (by unfold Outside; omega)
  refine sr_setThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (hw 0 (by omega)))
    (by simp only [sr2brlT, Expr.cost]; omega)
  have L4 := L3.upd (x := (20 + m) + 3) (by omega) (by omega) (by omega) ((0 : ℕ) : ℤ)
  -- set the flags of the batch rows
  have hrowsμ : ∀ k : Fin nB, μ1 (ROWS + k.val) = ((B0.rows k).val : ℤ) := fun k => by
    rw [hμ1lo _ (by have := Hy.rowsB; omega)]; exact B0.rows_mem k
  have hoffμ : ∀ v ≤ numR, μ1 (csr0.E_OFF + v) = (csr0.eOff v : ℤ) := fun v hv => by
    rw [hμ1lo _ (by omega)]; exact csr0.heOff_mem v hv
  have hz : ∀ p < tot, μ1 (SCRATCH + p) = 0 := fun p hp => by
    show wrote μ0 SCRATCH (fun _ => ((0 : ℕ) : ℤ)) tot (SCRATCH + p) = 0
    rw [wrote_done hp]; rfl
  refine Ends.pieceThen (sr2brl_rows_ends hs csr0 B0.rows B0.rows_inj (A := A) (c := 20 + m)
    (tot := tot) (SCRATCH := SCRATCH) (ROWS := ROWS) (by omega) g6 g14 g16 g19 htot hrowsμ hoffμ
    Hy.rowsB hEsc hsp L4 (by simp) (hz) (T := 44 * nB + 11 * tot + 4) le_rfl) ?_
    (by simp only [sr2brlT, Expr.cost]; omega)
  rintro ⟨loc5, μ5⟩ ⟨L5, hb5, hf5⟩
  change ∀ a < SCRATCH, μ5 a = μ1 a at hb5
  change ∀ p < tot, μ5 (SCRATCH + p) = _ at hf5
  have h015 : ∀ p < tot, μ5 (SCRATCH + p) = 0 ∨ μ5 (SCRATCH + p) = 1 := fun p hp => by
    rw [hf5 p hp]; split_ifs <;> simp
  -- count
  refine Ends.pieceThen (sr2brl_count_ends hs L5 (by omega) g19 hsp h015 (T := tot * 16 + 10)
    le_rfl) ?_ (by simp only [sr2brlT, Expr.cost]; omega)
  rintro ⟨loc6, μ6⟩ ⟨hμ6, L6⟩
  change μ6 = μ5 at hμ6
  subst hμ6
  -- the pending reads are the batch reads
  have hpend0 : (↑(sr2bdPend csr0 μ6 SCRATCH) : Set ℕ) = B0.pos := by
    ext p
    simp only [sr2bdPend, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq,
      Sr2bdBatchIn.pos]
    constructor
    · rintro ⟨hp, h1⟩
      rw [hf5 p hp] at h1
      by_contra hn
      rw [if_neg hn] at h1
      exact absurd h1 (by norm_num)
    · rintro ⟨k', hk'⟩
      have hp := sr2brl_atRow_lt csr0 hk'
      refine ⟨hp, ?_⟩
      rw [hf5 p hp, if_pos ⟨k', hk'⟩]
  -- the loop
  have hI0 : Sr2brlInv m N es csr0 HIST Kd OUT SCRATCH B0 ⟨loc6, μ6⟩ := by
    refine ⟨[], by simpa using L6, List.nodup_nil, ?_, by simp, ?_, h015, by rw [hpend0]⟩
    · show (∅ : Finset _) = _
      rw [hpend0, Set.diff_self, sr2brl_solsAt_empty]
    · intro a ha _
      show μ6 a = μ0 a
      rw [hb5 a ha, hμ1lo a ha]
  have hcnt0 : sr2brlCnt μ6 SCRATCH tot ≤ tot := sr2brlCnt_le μ6 SCRATCH tot
  have hTT : 5 + 2 + 2 + 2 + 4 + (tot * 11 + 4) + 2 + (44 * nB + 11 * tot + 4) + (tot * 16 + 10) +
      (Nat.size (sr2brlCnt μ6 SCRATCH tot) * ((k 0 <' v (20 + m + 4)).cost + 1 +
        (TR + m + tot * 16 + 50)) + 4) + 2 ≤
      sr2brlT m tot nB TR := by
    have h1 : Nat.size (sr2brlCnt μ6 SCRATCH tot) ≤ Nat.size tot := Nat.size_le_size hcnt0
    have h2 : Nat.size (sr2brlCnt μ6 SCRATCH tot) * ((k 0 <' v (20 + m + 4)).cost + 1 +
        (TR + m + tot * 16 + 50)) ≤ Nat.size tot * (TR + m + tot * 16 + 60) :=
      Nat.mul_le_mul h1 (by simp only [Cond.cost, Expr.cost]; omega)
    unfold sr2brlT
    omega
  refine Ends.pieceThen (Ends.whileVariant (Q := fun σ =>
      Sr2brlInv m N es csr0 HIST Kd OUT SCRATCH B0 σ ∧ sr2brlCnt σ.mem SCRATCH tot = 0)
    (Sr2brlInv m N es csr0 HIST Kd OUT SCRATCH B0)
    (fun σ => Nat.size (sr2brlCnt σ.mem SCRATCH tot)) (TR + m + tot * 16 + 50) hI0
    (fun σ _ => ⟨(sr_gv_const (hw 0 (by omega))).1, trivial⟩) ?_ ?_ le_rfl) ?_ ?_
  · intro σ hI hcond
    refine sr2brl_iter_ends Hy hI ?_
    obtain ⟨Lacc, L, -⟩ := hI
    simp only [Cond.Holds, Expr.val, L.cnt] at hcond
    exact_mod_cast hcond
  · intro σ hI hcond
    exact ⟨hI, by
      obtain ⟨Lacc, L, -⟩ := hI
      simp only [Cond.Holds, Expr.val, L.cnt] at hcond
      have : sr2brlCnt σ.mem SCRATCH tot ≤ 0 := by exact_mod_cast not_lt.mp hcond
      omega⟩
  · rintro ⟨loc7, μ7⟩ ⟨⟨Lacc, L7, hnd, hfs, hseg, hkeep, -, -⟩, hzero⟩
    change sr2brlCnt μ7 SCRATCH tot = 0 at hzero
    rw [sr2brl_cnt_eq] at hzero
    have hP0 : sr2bdPend csr0 μ7 SCRATCH = ∅ := Finset.card_eq_zero.1 (by omega)
    change Lacc.toFinset = sr2bdSolsAt csr0 (B0.pos \ ↑(sr2bdPend csr0 μ7 SCRATCH)) at hfs
    rw [hP0, Finset.coe_empty, Set.diff_empty] at hfs
    refine sr_set ((Lacc.length : ℕ) : ℤ) ?_ (sr_gv_var L7.nsol)
      (by simp only [Expr.cost, Cond.cost] at hTT ⊢; omega)
    exact ⟨Lacc, hnd, hfs, by simp, hseg, fun a ha _ hor => hkeep a ha hor⟩
  · simp only [Expr.cost, Cond.cost] at hTT ⊢
    omega

end run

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
# Shared-rows 2.8532298: S1b-1 proved (`ModSr2BandRoundDone`)

`sr2bd_batch_of_round_done : type_of% @sr2bd_batch_of_round`. The batch procedure
(`sr2brlBody`, `ModSr2BandRoundLoop`) runs the round at the same `ε` at most
`size (N^{R+η} N^{A+η}) ≤ 8 (log N + 1)` times, plus `O(N^{R+A+2η})` work on the flags; with
`η ≤ 1/8` and `B − d > 1/4` this is `≤ N^{F−d}`. The polylog round count is paid with one more
power of `log N + 1` (using `F ≤ 3`, `hF`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Need -/

/-- Need of the batch procedure at `[N, numR, numI, numJ, 2^w]`: the round's need at the
scratch pointer moved past the `numR · numI · 2^w ≥ eOff numR` flags, one more level of calls,
and words up to `100`. -/
def sr2brlNeed (sr kr : ℕ) : List ℕ → Need
  | [a, b, c, d, e] =>
      let PR := polyBound sr kr [a, b, c, d, e]
      { word := PR + b * c * e + 100, cells := PR + b * c * e, depth := PR + 1 }
  | _ => ⟨0, 0, 0⟩

theorem sr2brl_need_poly (sr kr : ℕ) : PolyNeedN (sr2brlNeed sr kr) := by
  refine ⟨sr + 8, kr + 1, fun ps => ?_⟩
  rcases ps with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, rest⟩⟩⟩⟩⟩⟩ <;>
    try simp [sr2brlNeed]
  set U := (a + 1) * ((b + 1) * ((c + 1) * ((d + 1) * (e + 1)))) with hU
  have hPB : ∀ s k, polyBound s k [a, b, c, d, e] = 2 ^ s * U ^ k := by
    intro s k; simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, hU]
  have hU1 : 1 ≤ U := by rw [hU]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hbU : b * c * e ≤ U := by
    rw [hU]
    calc b * c * e ≤ (b + 1) * (c + 1) * (e + 1) := by gcongr <;> omega
      _ = 1 * ((b + 1) * ((c + 1) * (1 * (e + 1)))) := by ring
      _ ≤ (a + 1) * ((b + 1) * ((c + 1) * ((d + 1) * (e + 1)))) := by gcongr <;> omega
  rw [hPB, hPB]
  have h1 : U ^ kr ≤ U ^ (kr + 1) := Nat.pow_le_pow_right hU1 (by omega)
  have h2 : U ≤ U ^ (kr + 1) := by
    calc U = U ^ 1 := (pow_one U).symm
      _ ≤ U ^ (kr + 1) := Nat.pow_le_pow_right hU1 (by omega)
  have h3 : 1 ≤ 2 ^ sr := Nat.one_le_two_pow
  have h4 : 2 ^ (sr + 8) = 256 * 2 ^ sr := by rw [pow_add]; ring
  set V := U ^ (kr + 1)
  have h5 : 2 ^ sr * U ^ kr ≤ 2 ^ sr * V := Nat.mul_le_mul_left _ h1
  have h6 : U ≤ 2 ^ sr * V := le_trans h2 (Nat.le_mul_of_pos_left _ (by omega))
  have h7 : 1 ≤ 2 ^ sr * V := Nat.mul_pos (by omega) (by omega)
  rw [h4]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-! ## 2. Sizes -/

theorem sr2brl_eOff_le_cap {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) : ∀ k ≤ numR, csr.eOff k ≤ k * inst.capA := by
  intro k hk
  induction k with
  | zero => simp [csr.heOff_zero]
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := csr.row_eLen_le ⟨k, by omega⟩
    have h3 := csr.heOff_mono k (by omega)
    simp only at h2
    rw [Nat.succ_mul]; omega

/-- The size bound of the batch: `N^{R+η} · N^{A+η}`. -/
def sr2brlX (S : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η) *
    srExpSizeExact N ((S.st (es.map (srExchRate N))).A + η)

/-! ## 3. Cost -/

theorem sr2brl_size_X_le {S : Sr2NodeSpec} {η : ℚ} {N : ℕ} {es : List ℕ}
    (hR : 0 ≤ (S.st (es.map (srExchRate N))).R + η) (hA : 0 ≤ (S.st (es.map (srExchRate N))).A + η)
    (h4 : (S.st (es.map (srExchRate N))).R + (S.st (es.map (srExchRate N))).A + 2 * η ≤ 4) :
    (Nat.size (sr2brlX S η N es) : ℝ) ≤ 1 + 4 * (Nat.log2 N : ℝ) := by
  set st := S.st (es.map (srExchRate N))
  unfold sr2brlX srExpSizeExact
  rw [← pow_add, Nat.size_pow]
  have e1 := srDyadicExpExact_le_mul (Nat.log2 N) hR
  have e2 := srDyadicExpExact_le_mul (Nat.log2 N) hA
  push_cast
  have hL : (0 : ℝ) ≤ Nat.log2 N := by positivity
  have : ((st.R + η : ℚ) : ℝ) + ((st.A + η : ℚ) : ℝ) ≤ 4 := by
    have : ((st.R + η + (st.A + η) : ℚ) : ℝ) ≤ 4 := by exact_mod_cast (by linarith)
    push_cast at this ⊢; linarith
  nlinarith

theorem sr2brl_log2_le (N : ℕ) : (Nat.log2 N : ℝ) ≤ 2 * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h1 : ((2 ^ Nat.log2 N : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.log2_self_le (by omega)
  have h2 : (Nat.log2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h1)
  have h3 := Real.log_two_gt_d9
  have h0 : (0 : ℝ) ≤ Nat.log2 N := by positivity
  nlinarith

/-- **Cost of the batch.** -/
theorem sr2brl_cost {S : Sr2NodeSpec} {L : Sr2LaySpec} (hset : Sr2StepSetup S L)
    (hF : Sr2StepFBound S) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))
    (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) {η : ℚ} (hη0 : 0 < η) (hη : η ≤ 1 / 8) {CR : ℝ} {KR m TR : ℕ}
    (hCR : 0 ≤ CR) (hTR : (TR : ℝ) ≤ sr2stBudget S CR KR ε N (es.map (srExchRate N))) :
    ((sr2brlT m (sr2brlX S η N es) (sr2brlX S η N es) TR : ℕ) : ℝ) ≤
      sr2stBudget S (300 + 8 * CR + 8 * (m + 76)) (KR + 1) ε N (es.map (srExchRate N)) := by
  set xs := es.map (srExchRate N)
  set st := S.st xs
  obtain ⟨parent, t, ht, inv⟩ := hset xs hdom
  have hσ : (0 : ℚ) < sr2LSlack := by sr2_slack
  have i1 := inv.A_gt; have i2 := inv.B_gt; have i3 := inv.RG; have i4 := inv.G_lt
  have i5 := inv.w_lt; have i6 := inv.dk; have i7 := inv.k_pos; have i8 := inv.G_nonneg
  have hF3 := hF xs hdom
  unfold sr2fsF at hF3
  have hR0 : 0 ≤ st.R + η := by linarith
  have hA0 : 0 ≤ st.A + η := by linarith
  -- X ≤ N^{F − d}
  set X := sr2brlX S η N es with hXdef
  set E : ℝ := ((sr2fsF st - S.d xs : ℚ) : ℝ) with hE
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hX : (X : ℝ) ≤ (N : ℝ) ^ (E + ε) := by
    have h1 := srExpSizeExact_le_rpow hN hR0
    have h2 := srExpSizeExact_le_rpow hN hA0
    have hprod : (X : ℝ) ≤ (N : ℝ) ^ (((st.R + η : ℚ) : ℝ) + ((st.A + η : ℚ) : ℝ)) := by
      rw [Real.rpow_add (by positivity), hXdef, sr2brlX]
      push_cast at h1 h2 ⊢
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    refine hprod.trans (Real.rpow_le_rpow_of_exponent_le hN1 ?_)
    have : ((st.R + η : ℚ) : ℝ) + ((st.A + η : ℚ) : ℝ) ≤ E := by
      rw [hE]
      have : (st.R + η) + (st.A + η) ≤ sr2fsF st - S.d xs := by unfold sr2fsF; linarith
      have h' : ((st.R + η + (st.A + η) : ℚ) : ℝ) ≤ ((sr2fsF st - S.d xs : ℚ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢
      linarith
    linarith
  -- size X ≤ 8 (log N + 1)
  set x := Real.log (N : ℝ) + 1 with hx
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hx1 : 1 ≤ x := by linarith
  have hs : (Nat.size X : ℝ) ≤ 8 * x := by
    have h1 := sr2brl_size_X_le (S := S) (η := η) (N := N) (es := es) hR0 hA0 (by linarith)
    have h2 := sr2brl_log2_le N
    linarith
  -- assemble
  unfold sr2stBudget at hTR ⊢
  set Nf := (N : ℝ) ^ (E + ε) with hNf
  have hE0 : 0 ≤ E := by
    rw [hE]; have : (0 : ℚ) ≤ sr2fsF st - S.d xs := by unfold sr2fsF; linarith
    exact_mod_cast this
  have hNf1 : 1 ≤ Nf := Real.one_le_rpow hN1 (by linarith)
  set y := x ^ KR with hy
  have hy1 : 1 ≤ y := one_le_pow₀ hx1
  have hxy : x ^ (KR + 1) = x * y := by rw [pow_succ]; ring
  rw [hxy]
  have hT0 : (0 : ℝ) ≤ TR := by positivity
  have hX0 : (0 : ℝ) ≤ X := by positivity
  have hs0 : (0 : ℝ) ≤ Nat.size X := by positivity
  have hm0 : (0 : ℝ) ≤ m := by positivity
  unfold sr2brlT
  push_cast
  have hinner : (TR : ℝ) + m + X * 16 + 60 ≤ (CR + m + 76) * y * Nf := by
    have a1 : (TR : ℝ) ≤ CR * y * Nf := hTR
    have a2 : (m : ℝ) ≤ m * y * Nf := by
      have : (1 : ℝ) ≤ y * Nf := one_le_mul_of_one_le_of_one_le hy1 hNf1
      nlinarith
    have a3 : (X : ℝ) * 16 + 60 ≤ 76 * y * Nf := by
      have : Nf ≤ y * Nf := le_mul_of_one_le_left (by linarith) hy1
      nlinarith
    nlinarith
  have hprod : (Nat.size X : ℝ) * ((TR : ℝ) + m + X * 16 + 60) ≤ 8 * x * ((CR + m + 76) * y * Nf) :=
    mul_le_mul hs hinner (by positivity) (by positivity)
  have hfirst : 100 * ((X : ℝ) + X + 1) ≤ 300 * (x * y) * Nf := by
    have : (1 : ℝ) ≤ x * y := one_le_mul_of_one_le_of_one_le hx1 hy1
    nlinarith
  nlinarith

/-! ## 4. S1b-1 -/

/-- The batch program: the batch body, the round program behind it. -/
def sr2brlProg (m : ℕ) (PR : Program) (iR : ℕ) : Program :=
  Program.behind [sr2brlBody (iR + 1) m] PR

set_option maxHeartbeats 4000000 in
theorem sr2bd_batch_of_round_done : stub_pi% @sr2bd_batch_of_round.stmt := by
  intro S L m har hspec hset hF h ε hε
  obtain ⟨ηr, N0, PR, iR, stepsR, needR, CR, KR, hηr, hN0, hCR, hpolyR, hSolR, hRateR⟩ := h ε hε
  obtain ⟨sr, kr, hbR⟩ := hpolyR
  set ηb : ℚ := min ηr (1 / 8) with hηb
  have hηb0 : 0 < ηb := lt_min hηr (by norm_num)
  refine ⟨ηb, N0, sr2brlProg m PR iR, 0,
    fun N es => sr2brlT m (sr2brlX S ηb N es) (sr2brlX S ηb N es) (stepsR N es),
    sr2brlNeed sr kr, 300 + 8 * CR + 8 * (m + 76), KR + 1, hηb0, hN0, by positivity,
    sr2brl_need_poly sr kr, ?_, ?_⟩
  swap
  · intro N es hN hdom
    exact sr2brl_cost hset hF hdom (le_trans hN0 hN) hε hηb0 (min_le_right _ _) hCR
      (hRateR N es hN hdom)
  intro R lim dp N es numR numI numJ w inst μ csr HIST Kd eb nB nG ROWS GOFF OUT SCRATCH B hN
    hpre hrows hgoff hneed hout hdisj
  have hdom := hpre.dom
  have hlen : es.length = m := by simpa using har _ hdom
  set tot := csr.eOff numR with htot
  -- the need
  set PR' := polyBound sr kr [N, numR, numI, numJ, 2 ^ w] with hPR'
  have hNw : ((PR' + numR * numI * 2 ^ w + 100 : ℕ) : ℤ) ≤ lim.word := hneed.word
  have hNc : SCRATCH + (PR' + numR * numI * 2 ^ w) ≤ lim.space := hneed.cells
  have hNs : (lim.space : ℤ) ≤ lim.word := hneed.space
  have hNd : dp + (PR' + 1) ≤ lim.depth := hneed.depth
  have hbR5 := hbR [N, numR, numI, numJ, 2 ^ w]
  have htotle : tot ≤ numR * numI * 2 ^ w := by
    have := sr2stT_eOff_le csr numR le_rfl; rw [mul_assoc]; exact this
  have hneedR : (needR [N, numR, numI, numJ, 2 ^ w]).Ok lim (SCRATCH + tot) (dp + 1) :=
    ⟨le_trans (by exact_mod_cast hbR5.1.trans (by omega : PR' ≤ PR' + numR * numI * 2 ^ w + 100))
      hNw, le_trans (by have := hbR5.2.1; omega) hNc, hNs,
      le_trans (by have := hbR5.2.2; omega) hNd⟩
  have hstd : Std lim := ⟨hNs, le_trans (by exact_mod_cast (Nat.le_add_left 100 _)) hNw⟩
  -- the round, behind the batch body
  have hround : Sr2brlRoundOK lim (sr2brlProg m PR iR ++ R) dp (iR + 1) S ηr N es inst HIST Kd eb
      nB nG ROWS GOFF SCRATCH tot (stepsR N es) := by
    intro μ' csr' B' OUT' pre' htot' h01 hsub hout' hdisj'
    have hM := hSolR [] lim (dp + 1) N es numR numI numJ w inst μ' csr' HIST Kd eb nB nG ROWS GOFF
      SCRATCH OUT' (SCRATCH + tot) B' hN pre' (by omega) (by omega) (by omega) h01 hsub hneedR
      hout' hdisj'
    have hM' := sr2cd_meets_behind (Q := [sr2brlBody (iR + 1) m]) hM
    exact sr2cd_meets_prefix (B := sr2brlProg m PR iR) List.prefix_rfl hM' R
  have hspace : SCRATCH + tot ≤ lim.space := by omega
  have Hy : Sr2brlHyp lim (sr2brlProg m PR iR ++ R) dp (iR + 1) m S ηb ηr N es inst μ csr HIST
      Kd eb nB nG ROWS GOFF OUT SCRATCH (stepsR N es) B :=
    { hm := hlen
      std := hstd
      pre := hpre
      hη := min_le_left _ _
      rowsB := hrows
      goffB := hgoff
      outB := hout
      inDisj := hdisj
      space := hspace
      depth := by omega
      round := hround }
  have hp : (sr2brlProg m PR iR ++ R)[0]? = some (sr2brlBody (iR + 1) m) := by
    simp [sr2brlProg, Program.behind]
  have hM := sr2brl_meets Hy hp
  -- time
  have hX1 : tot ≤ sr2brlX S ηb N es := by
    have h1 := sr2brl_eOff_le_cap csr numR le_rfl
    obtain ⟨s1, -, -, s4, -⟩ := hpre.size
    exact h1.trans (Nat.mul_le_mul s1 s4)
  have hX2 : nB ≤ sr2brlX S ηb N es := by
    have h1 : nB ≤ numR := by
      simpa using Fintype.card_le_of_injective B.rows B.rows_inj
    obtain ⟨s1, -⟩ := hpre.size
    exact h1.trans (s1.trans (Nat.le_mul_of_pos_right _ (srExpSizeExact_pos _ _)))
  exact hM.mono_time (sr2brlT_mono hX1 hX2)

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
# S2a expansion, part 1: debit lists and the inner loop (`ModSr2StepCorrExpDeb`)

A **debit list** `ds : List (ℕ × ℤ)` lowers the cell `d.1` by `d.2` for each entry; `sr2xDeb μ ds`
is the memory after all debits, `sr2xTot ds a` the total debit at `a`. `sr2xRoom W μ ds` says the
amounts are nonnegative and every debited cell lies in `[−W, W]` before and after all its debits,
so every intermediate value fits in a word.

The **inner loop** `sr2xInnerBody` (args `[LP, lo, hi, base]`) debits `(1, j)` at
`base + 3a + 1, base + 3a + 2` for every 4-word donor record `(v', j, l, a)` at
`LP + 4 lo .. LP + 4 hi`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Debit lists -/

/-- Total debit at `a`. -/
def sr2xTot (ds : List (ℕ × ℤ)) (a : ℕ) : ℤ := (ds.map fun d => if d.1 = a then d.2 else 0).sum

/-- Memory after the debits `ds`. -/
def sr2xDeb (μ : ℕ → ℤ) (ds : List (ℕ × ℤ)) : ℕ → ℤ := fun a => μ a - sr2xTot ds a

/-- Word room for the debits `ds`. -/
def sr2xRoom (W : ℤ) (μ : ℕ → ℤ) (ds : List (ℕ × ℤ)) : Prop :=
  (∀ d ∈ ds, 0 ≤ d.2) ∧ ∀ d ∈ ds, μ d.1 ≤ W ∧ -W ≤ μ d.1 - sr2xTot ds d.1

@[simp] theorem sr2xTot_nil (a : ℕ) : sr2xTot [] a = 0 := rfl

theorem sr2xTot_cons (d : ℕ × ℤ) (ds : List (ℕ × ℤ)) (a : ℕ) :
    sr2xTot (d :: ds) a = (if d.1 = a then d.2 else 0) + sr2xTot ds a := by
  simp [sr2xTot]

theorem sr2xTot_append (ds ds' : List (ℕ × ℤ)) (a : ℕ) :
    sr2xTot (ds ++ ds') a = sr2xTot ds a + sr2xTot ds' a := by
  simp [sr2xTot]

theorem sr2xTot_nonneg {ds : List (ℕ × ℤ)} (h : ∀ d ∈ ds, 0 ≤ d.2) (a : ℕ) : 0 ≤ sr2xTot ds a := by
  unfold sr2xTot
  apply List.sum_nonneg
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨d, hd, rfl⟩ := hx
  split_ifs
  · exact h d hd
  · exact le_rfl

theorem sr2xTot_eq_zero {ds : List (ℕ × ℤ)} {a : ℕ} (h : ∀ d ∈ ds, d.1 ≠ a) : sr2xTot ds a = 0 := by
  unfold sr2xTot
  apply List.sum_eq_zero
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨d, hd, rfl⟩ := hx
  simp [h d hd]

@[simp] theorem sr2xDeb_nil (μ : ℕ → ℤ) : sr2xDeb μ [] = μ := by
  funext a; simp [sr2xDeb]

theorem sr2xDeb_append (μ : ℕ → ℤ) (ds ds' : List (ℕ × ℤ)) :
    sr2xDeb (sr2xDeb μ ds) ds' = sr2xDeb μ (ds ++ ds') := by
  funext a; simp only [sr2xDeb, sr2xTot_append]; ring

theorem sr2xDeb_cons (μ : ℕ → ℤ) (d : ℕ × ℤ) (ds : List (ℕ × ℤ)) :
    sr2xDeb μ (d :: ds) = sr2xDeb (Function.update μ d.1 (μ d.1 - d.2)) ds := by
  funext a
  simp only [sr2xDeb, sr2xTot_cons, Function.update_apply]
  by_cases h : a = d.1
  · subst h; simp; ring
  · simp [h, Ne.symm h]

theorem sr2xDeb_of_not_mem {μ : ℕ → ℤ} {ds : List (ℕ × ℤ)} {a : ℕ} (h : ∀ d ∈ ds, d.1 ≠ a) :
    sr2xDeb μ ds a = μ a := by
  simp [sr2xDeb, sr2xTot_eq_zero h]

/-- The first debit fits, and the room passes on. -/
theorem sr2xRoom_cons {W : ℤ} {μ : ℕ → ℤ} {d : ℕ × ℤ} {ds : List (ℕ × ℤ)}
    (h : sr2xRoom W μ (d :: ds)) :
    |μ d.1 - d.2| ≤ W ∧ sr2xRoom W (Function.update μ d.1 (μ d.1 - d.2)) ds := by
  obtain ⟨hnn, hr⟩ := h
  have hnn' : ∀ e ∈ ds, 0 ≤ e.2 := fun e he => hnn e (List.mem_cons_of_mem _ he)
  have hd0 : 0 ≤ d.2 := hnn d List.mem_cons_self
  obtain ⟨h1, h2⟩ := hr d List.mem_cons_self
  rw [sr2xTot_cons, if_pos rfl] at h2
  have ht := sr2xTot_nonneg hnn' d.1
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, hnn', fun e he => ?_⟩
  obtain ⟨g1, g2⟩ := hr e (List.mem_cons_of_mem _ he)
  rw [sr2xTot_cons] at g2
  by_cases hed : e.1 = d.1
  · rw [hed, Function.update_self]
    rw [hed, if_pos rfl] at g2
    exact ⟨by linarith, by linarith⟩
  · rw [Function.update_of_ne hed]
    rw [if_neg (Ne.symm hed)] at g2
    exact ⟨g1, by linarith⟩

/-- After the debits `ds`, the room for the rest. -/
theorem sr2xRoom_append {W : ℤ} :
    ∀ {μ : ℕ → ℤ} {ds ds' : List (ℕ × ℤ)}, sr2xRoom W μ (ds ++ ds') →
      sr2xRoom W (sr2xDeb μ ds) ds'
  | μ, [], ds', h => by simpa using h
  | μ, d :: ds, ds', h => by
    rw [List.cons_append] at h
    have := sr2xRoom_append (sr2xRoom_cons h).2
    rwa [← sr2xDeb_cons] at this

/-! ## 2. The inner loop -/

/-- Bucket debits of one donor with pool code `code` (`0`: none, `a + 1`: pool `a`). -/
def sr2xOne (base j code : ℕ) : List (ℕ × ℤ) :=
  if code = 0 then [] else
    [(base + 3 * (code - 1) + 1, (1 : ℤ)), (base + 3 * (code - 1) + 2, (j : ℤ))]

/-- Debits of one read at bucket row `base`: every donor entry `(j, RPB, code)`. -/
def sr2xIn (base : ℕ) (lst : List (ℕ × ℕ × ℕ)) : List (ℕ × ℤ) :=
  lst.flatMap fun q => sr2xOne base q.1 q.2.2

theorem sr2xIn_take_succ (base : ℕ) (lst : List (ℕ × ℕ × ℕ)) (q : ℕ) (hq : q < lst.length) :
    sr2xIn base (lst.take (q + 1)) = sr2xIn base (lst.take q) ++
      sr2xOne base (lst[q]).1 (lst[q]).2.2 := by
  unfold sr2xIn
  rw [List.take_succ_eq_append_getElem hq, List.flatMap_append]
  simp

/-- Inner loop. Locals: `0 LP, 1 q, 2 hi, 3 base, 4 g, 5 a`. Donor entries are 4 words
`(v', j, l, RPB)`; the pool code is `M (RPB + g)`. -/
def sr2xInnerBody : Stmt :=
  .while (v 1 <' v 2)
    (.set 5 (M (M (v 0 +' k 4 *' v 1 +' k 3) +' v 4)) ;;
     .ite (v 5 =' k 0) .skip
      (.set 5 (v 3 +' k 3 *' v 5 -' k 3) ;;
       .store (v 5 +' k 1) (M (v 5 +' k 1) -' k 1) ;;
       .store (v 5 +' k 2) (M (v 5 +' k 2) -' M (v 0 +' k 4 *' v 1 +' k 1))) ;;
     .set 1 (v 1 +' k 1))

/-- Invariant of the inner loop before round `q`. -/
def sr2xInnerInv (μ : ℕ → ℤ) (LP lo hi base g : ℕ) (lst : List (ℕ × ℕ × ℕ)) (q : ℕ)
    (σ : State) : Prop :=
  σ.loc 0 = LP ∧ σ.loc 1 = (lo + q : ℕ) ∧ σ.loc 2 = hi ∧ σ.loc 3 = base ∧ σ.loc 4 = g ∧
    σ.mem = sr2xDeb μ (sr2xIn base (lst.take q))

theorem sr2xOne_addr {base j code : ℕ} {d : ℕ × ℤ} (hd : d ∈ sr2xOne base j code) :
    d.1 = base + 3 * (code - 1) + 1 ∨ d.1 = base + 3 * (code - 1) + 2 := by
  unfold sr2xOne at hd
  split_ifs at hd
  · simp at hd
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem sr2xOne_ne {base j code : ℕ} {d : ℕ × ℤ} (hd : d ∈ sr2xOne base j code) : code ≠ 0 := by
  intro h
  simp [sr2xOne, h] at hd

theorem sr2x_inner_ends {lim : Limits} {P : Program} {d : ℕ} {loc : ℕ → ℤ} {μ : ℕ → ℤ}
    {LP lo hi base g : ℕ} {lst : List (ℕ × ℕ × ℕ)} {rest : List (ℕ × ℤ)}
    (h0 : loc 0 = LP) (h1 : loc 1 = lo) (h2 : loc 2 = hi) (h3 : loc 3 = base) (h4 : loc 4 = g)
    (hhi : hi = lo + lst.length)
    (hseg : ∀ q (hq : q < lst.length), μ (LP + 4 * (lo + q) + 1) = ((lst[q]).1 : ℤ) ∧
      μ (LP + 4 * (lo + q) + 3) = ((lst[q]).2.1 : ℤ) ∧
      μ ((lst[q]).2.1 + g) = ((lst[q]).2.2 : ℤ))
    {BND : ℕ} (hbel : ∀ q ∈ lst, q.2.2 ≠ 0 → base + 3 * (q.2.2 - 1) + 2 < BND) (hBL : BND ≤ LP + 4 * lo)
    (hrb : ∀ q ∈ lst, BND ≤ q.2.1 + g ∧ q.2.1 + g < lim.space)
    (hsp : LP + 4 * hi ≤ lim.space) (hW : (lim.space : ℤ) ≤ lim.word) (hW5 : (5 : ℤ) ≤ lim.word)
    (hroom : sr2xRoom lim.word μ (sr2xIn base lst ++ rest)) :
    Ends lim P d sr2xInnerBody ⟨loc, μ⟩ (lst.length * 80 + 5)
      (fun σ' => σ'.mem = sr2xDeb μ (sr2xIn base lst)) := by
  unfold sr2xInnerBody
  have hsp' : (LP + 4 * hi : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hsp) hW
  refine Ends.whileConst (sr2xInnerInv μ LP lo hi base g lst) lst.length 70
    ⟨h0, by simp [h1], h2, h3, h4, by simp [sr2xIn]⟩ ?_ ?_
    (by simp only [Cond.cost, Expr.cost]; nlinarith)
  · rintro q ⟨loc', μ'⟩ hq ⟨g0, g1, g2, g3, g4, gm⟩
    dsimp only at g0 g1 g2 g3 g4 gm
    obtain ⟨r1, r3, r4⟩ := hseg q hq
    set jq := (lst[q]).1 with hjq
    set rq := (lst[q]).2.1 with hrq
    set cq := (lst[q]).2.2 with hcq
    obtain ⟨hrq0, hrsp⟩ := hrb (lst[q]) (List.getElem_mem hq)
    rw [← hrq] at hrq0 hrsp
    have hdeb_rd : ∀ x, BND ≤ x → μ' x = μ x := by
      intro x hx
      rw [gm]
      apply sr2xDeb_of_not_mem
      intro e he
      simp only [sr2xIn, List.mem_flatMap] at he
      obtain ⟨y, hy, he⟩ := he
      have := hbel y (List.mem_of_mem_take hy) (sr2xOne_ne he)
      rcases sr2xOne_addr he with h | h <;> omega
    have m3 : μ' (LP + 4 * (lo + q) + 3) = (rq : ℤ) := by rw [hdeb_rd _ (by omega), r3]
    have m1 : μ' (LP + 4 * (lo + q) + 1) = (jq : ℤ) := by rw [hdeb_rd _ (by omega), r1]
    have m4 : μ' (rq + g) = (cq : ℤ) := by rw [hdeb_rd _ hrq0, r4]
    have e1 : sr2xIn base lst =
        sr2xIn base (lst.take (q + 1)) ++ sr2xIn base (lst.drop (q + 1)) := by
      simp only [sr2xIn, ← List.flatMap_append, List.take_append_drop]
    rw [e1, sr2xIn_take_succ base lst q hq, List.append_assoc, List.append_assoc] at hroom
    have hR := sr2xRoom_append hroom
    rw [← gm] at hR
    have hlq : lo + q + 1 ≤ hi := by omega
    have hA3 : ((LP : ℤ) + 4 * ((lo + q : ℕ) : ℤ) + 3).toNat = LP + 4 * (lo + q) + 3 := by omega
    have hA1 : ((LP : ℤ) + 4 * ((lo + q : ℕ) : ℤ) + 1).toNat = LP + 4 * (lo + q) + 1 := by omega
    have hAR : ((rq : ℤ) + (g : ℤ)).toNat = rq + g := by omega
    have hsp3 : LP + 4 * (lo + q) + 3 < lim.space := by omega
    have hspW : (lim.space : ℤ) ≤ lim.word := hW
    have hinc : ∀ σ : State, σ.loc 0 = LP → σ.loc 1 = (lo + q : ℕ) → σ.loc 2 = hi →
        σ.loc 3 = base → σ.loc 4 = g →
        σ.mem = sr2xDeb μ (sr2xIn base (lst.take (q + 1))) →
        Ends lim P d (.set 1 (v 1 +' k 1)) σ 4 (sr2xInnerInv μ LP lo hi base g lst (q + 1)) := by
      rintro ⟨l2, m2⟩ k0 k1 k2 k3 k4 km
      dsimp only at k0 k1 k2 k3 k4 km
      refine Ends.setLast ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ (by simp)
      · simp [k0]
      · simp [k1]; ring
      · simp [k2]
      · simp [k3]
      · simp [k4]
      · exact km
      · simp only [Expr.Safe, Expr.val, Op.eval, Nat.cast_one, k1, abs_le, true_and]
        omega
    have hlx : ((lo + q : ℕ) : ℤ) = (lo : ℤ) + q := by push_cast; ring
    have hLP0 : (0 : ℤ) ≤ LP := Nat.cast_nonneg _
    have hlo0 : (0 : ℤ) ≤ lo := Nat.cast_nonneg _
    have hq0 : (0 : ℤ) ≤ q := Nat.cast_nonneg _
    have hr0 : (0 : ℤ) ≤ rq := Nat.cast_nonneg _
    have hg0 : (0 : ℤ) ≤ g := Nat.cast_nonneg _
    have hsp3Z : (LP : ℤ) + 4 * ((lo : ℤ) + q) + 3 < lim.space := by exact_mod_cast hsp3
    have hrspZ : (rq : ℤ) + g < lim.space := by exact_mod_cast hrsp
    refine ⟨by simp, by simp only [Cond.Holds, Expr.val, g1, g2]; push_cast; omega, ?_⟩
    refine Ends.setThen ?_ ?_ (by simp)
    swap
    · simp only [Expr.Safe, Expr.val, Op.eval, Nat.cast_ofNat, g0, g1, g4, hA3, m3, hAR,
        Limits.Addr, abs_le, true_and]
      repeat' apply And.intro
      all_goals first | exact trivial | linarith only [hlx, hLP0, hlo0, hq0, hr0, hg0, hsp3Z,
        hrspZ, hspW, hW5]
    simp only [Expr.val, Op.eval, Nat.cast_ofNat, g0, g1, g4, hA3, m3, hAR, m4]
    refine Ends.iteThen (fun hc => ?_) (fun hc => ?_) (by simp; omega) (by simp)
    · -- no pool: skip
      have hc0 : cq = 0 := by
        simp only [Cond.Holds, Expr.val, Function.update_self, Nat.cast_zero] at hc
        exact_mod_cast hc
      refine Ends.skipThen ?_
      refine (hinc _ ?_ ?_ ?_ ?_ ?_ ?_).mono (by simp) (fun _ h => h)
      · simp [g0]
      · simp [g1]
      · simp [g2]
      · simp [g3]
      · simp [g4]
      · dsimp only
        rw [sr2xIn_take_succ base lst q hq, ← hcq, ← hjq, gm]
        simp [sr2xOne, hc0]
    · have hc0 : cq ≠ 0 := by
        intro h0'
        apply hc
        simp only [Cond.Holds, Expr.val, Function.update_self, Nat.cast_zero, h0']
      have hone : sr2xOne base jq cq =
          [(base + 3 * (cq - 1) + 1, (1 : ℤ)), (base + 3 * (cq - 1) + 2, (jq : ℤ))] := by
        simp [sr2xOne, hc0]
      have hbq : base + 3 * (cq - 1) + 2 < BND := hbel (lst[q]) (List.getElem_mem hq) hc0
      rw [← hcq, ← hjq, hone] at hR
      obtain ⟨hs1, hR1⟩ := sr2xRoom_cons hR
      obtain ⟨hs2, -⟩ := sr2xRoom_cons hR1
      simp only at hs1 hs2
      have hne2 : base + 3 * (cq - 1) + 2 ≠ base + 3 * (cq - 1) + 1 := by omega
      have hne1 : LP + 4 * (lo + q) + 1 ≠ base + 3 * (cq - 1) + 1 := by omega
      rw [abs_le] at hs1 hs2
      rw [Function.update_of_ne hne2] at hs2
      have hcv : ((base : ℤ) + 3 * (cq : ℤ) - 3) = ((base + 3 * (cq - 1) : ℕ) : ℤ) := by
        have : 1 ≤ cq := Nat.one_le_iff_ne_zero.mpr hc0
        push_cast [Nat.cast_sub this]; ring
      have hB1 : (((base + 3 * (cq - 1) : ℕ) : ℤ) + 1).toNat = base + 3 * (cq - 1) + 1 := by omega
      have hB2 : (((base + 3 * (cq - 1) : ℕ) : ℤ) + 2).toNat = base + 3 * (cq - 1) + 2 := by omega
      have hBsp : base + 3 * (cq - 1) + 2 < lim.space := by omega
      refine Ends.seqAssoc ?_
      refine Ends.setThen ?_ ?_ (by simp)
      swap
      · simp only [Expr.Safe, Expr.val, Op.eval, Nat.cast_ofNat, Function.update_self, g3,
          Function.update_of_ne (show (3 : ℕ) ≠ 5 by norm_num), abs_le, true_and]
        rw [hcv]
        have : (((base + 3 * (cq - 1) : ℕ) : ℤ)) < lim.space := by exact_mod_cast (by omega : base + 3 * (cq - 1) < lim.space)
        have hb0 : (0 : ℤ) ≤ base := Nat.cast_nonneg _
        have hc0' : (0 : ℤ) ≤ cq := Nat.cast_nonneg _
        have hc1 : (1 : ℤ) ≤ cq := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc0
        have hcv' : (base : ℤ) + 3 * (cq : ℤ) - 1 < lim.space := by
          have := hBsp; have := Nat.one_le_iff_ne_zero.mpr hc0; omega
        repeat' apply And.intro
        all_goals first | exact trivial | linarith
      simp only [Expr.val, Op.eval, Nat.cast_ofNat, Function.update_self, g3,
        Function.update_of_ne (show (3 : ℕ) ≠ 5 by norm_num)]
      rw [hcv]
      refine Ends.seqAssoc ?_
      refine Ends.storeThen ?_ ?_ (by simp)
      swap
      · simp only [Expr.Safe, Expr.val, Op.eval, Nat.cast_ofNat, Nat.cast_one,
          Function.update_self, hB1, Limits.Addr, abs_le, true_and]
        omega
      simp only [Expr.val, Op.eval, Nat.cast_ofNat, Nat.cast_one, Function.update_self, hB1]
      refine Ends.storeThen ?_ ?_ (by simp)
      swap
      · simp only [Expr.Safe, Expr.val, Op.eval, Nat.cast_ofNat, Nat.cast_one,
          Function.update_self, hB2, hA1, Function.update_of_ne (show (0 : ℕ) ≠ 5 by norm_num),
          Function.update_of_ne (show (1 : ℕ) ≠ 5 by norm_num), g0, g1, Function.update_of_ne hne1,
          Function.update_of_ne hne2, m1, Limits.Addr, abs_le, true_and]
        omega
      simp only [Expr.val, Op.eval, Nat.cast_ofNat, Nat.cast_one, Function.update_self, hB2, hA1,
        Function.update_of_ne (show (0 : ℕ) ≠ 5 by norm_num),
        Function.update_of_ne (show (1 : ℕ) ≠ 5 by norm_num), g0, g1, Function.update_of_ne hne1,
        Function.update_of_ne hne2, m1]
      refine (hinc _ ?_ ?_ ?_ ?_ ?_ ?_).mono (by simp) (fun _ h => h)
      · simp [g0]
      · simp [g1]
      · simp [g2]
      · simp [g3]
      · simp [g4]
      · dsimp only
        rw [sr2xIn_take_succ base lst q hq, ← sr2xDeb_append, ← gm, ← hcq, ← hjq, hone,
          sr2xDeb_cons, sr2xDeb_cons, sr2xDeb_nil]
        simp only [Function.update_of_ne hne2]
  · rintro ⟨loc', μ'⟩ ⟨g0, g1, g2, g3, g4, gm⟩
    dsimp only at g0 g1 g2 g3 g4 gm
    refine ⟨by simp, by simp [g1, g2, hhi], ?_⟩
    dsimp only
    rw [gm, List.take_length]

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
# S2a expansion, part 2: the read loop (`ModSr2StepCorrExpMid`)

`sr2xMidBody i2` (args `[EP, lo, hi, BUCKETS, nP, LP, llo, lhi]`) runs over the 2-word read
entries `(p, g)` at `EP + 2 lo .. EP + 2 hi` and calls the inner loop (procedure `i2`) on the donor
entries `LP + 5 llo .. LP + 5 lhi` with bucket row `BUCKETS + 3 p nP` and label `g`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The inner loop as a procedure. -/
theorem sr2x_inner_meets {lim : Limits} {Prog : Program} {i2 d : ℕ} (hP : Prog[i2]? = some sr2xInnerBody)
    {μ : ℕ → ℤ} {LP lo hi base g : ℕ} {lst : List (ℕ × ℕ × ℕ)} {rest : List (ℕ × ℤ)}
    (hhi : hi = lo + lst.length)
    (hseg : ∀ q (hq : q < lst.length), μ (LP + 4 * (lo + q) + 1) = ((lst[q]).1 : ℤ) ∧
      μ (LP + 4 * (lo + q) + 3) = ((lst[q]).2.1 : ℤ) ∧
      μ ((lst[q]).2.1 + g) = ((lst[q]).2.2 : ℤ))
    {BND : ℕ} (hbel : ∀ q ∈ lst, q.2.2 ≠ 0 → base + 3 * (q.2.2 - 1) + 2 < BND)
    (hBL : BND ≤ LP + 4 * lo) (hrb : ∀ q ∈ lst, BND ≤ q.2.1 + g ∧ q.2.1 + g < lim.space)
    (hsp : LP + 4 * hi ≤ lim.space) (hW : (lim.space : ℤ) ≤ lim.word) (hW5 : (5 : ℤ) ≤ lim.word)
    (hroom : sr2xRoom lim.word μ (sr2xIn base lst ++ rest)) :
    Meets lim Prog i2 d [(LP : ℤ), (lo : ℤ), (hi : ℤ), (base : ℤ), (g : ℤ)] μ
      (lst.length * 80 + 5) (fun _ μ' => μ' = sr2xDeb μ (sr2xIn base lst)) :=
  Meets.of_body hP (sr2x_inner_ends (by simp) (by simp) (by simp) (by simp) (by simp) hhi hseg hbel
    hBL hrb hsp hW hW5 hroom)

/-- Addresses of the inner debits. -/
theorem sr2xIn_addr {base : ℕ} {lst : List (ℕ × ℕ × ℕ)} {d : ℕ × ℤ} (hd : d ∈ sr2xIn base lst) :
    ∃ q ∈ lst, q.2.2 ≠ 0 ∧ (d.1 = base + 3 * (q.2.2 - 1) + 1 ∨ d.1 = base + 3 * (q.2.2 - 1) + 2) := by
  simp only [sr2xIn, List.mem_flatMap] at hd
  obtain ⟨q, hq, hd⟩ := hd
  exact ⟨q, hq, sr2xOne_ne hd, sr2xOne_addr hd⟩

/-- The inner list of a read with label `g`: donors `(j, RPB)` with their pool codes. -/
def sr2xL (dl : List (ℕ × ℕ)) (cd : ℕ → ℕ → ℕ) (g : ℕ) : List (ℕ × ℕ × ℕ) :=
  dl.map fun q => (q.1, q.2, cd q.2 g)

/-- Debits of one record: every read entry `(p, g)` against the donor entries. -/
def sr2xMd (BUCKETS nP : ℕ) (elst : List (ℕ × ℕ)) (dl : List (ℕ × ℕ)) (cd : ℕ → ℕ → ℕ) :
    List (ℕ × ℤ) :=
  elst.flatMap fun e => sr2xIn (BUCKETS + 3 * (e.1 * nP)) (sr2xL dl cd e.2)

theorem sr2xMd_take_succ (BUCKETS nP : ℕ) (elst : List (ℕ × ℕ)) (dl : List (ℕ × ℕ))
    (cd : ℕ → ℕ → ℕ) (x : ℕ) (hx : x < elst.length) :
    sr2xMd BUCKETS nP (elst.take (x + 1)) dl cd = sr2xMd BUCKETS nP (elst.take x) dl cd ++
      sr2xIn (BUCKETS + 3 * ((elst[x]).1 * nP)) (sr2xL dl cd (elst[x]).2) := by
  unfold sr2xMd
  rw [List.take_succ_eq_append_getElem hx, List.flatMap_append]
  simp

/-- Bucket addresses are below `BUCKETS + 3 nReads nP`. -/
theorem sr2x_bucket_lt {BUCKETS nP nReads p a : ℕ} (hp : p < nReads) (ha : a < nP) :
    BUCKETS + 3 * (p * nP) + 3 * a + 2 < BUCKETS + 3 * (nReads * nP) := by
  have : (p + 1) * nP ≤ nReads * nP := Nat.mul_le_mul_right _ hp
  nlinarith

theorem sr2xMd_addr {BUCKETS nP nReads : ℕ} {elst : List (ℕ × ℕ)} {dl : List (ℕ × ℕ)}
    {cd : ℕ → ℕ → ℕ} (hp : ∀ e ∈ elst, e.1 < nReads) (ha : ∀ e ∈ elst, ∀ q ∈ dl, cd q.2 e.2 ≤ nP)
    {d : ℕ × ℤ} (hd : d ∈ sr2xMd BUCKETS nP elst dl cd) : d.1 < BUCKETS + 3 * (nReads * nP) := by
  simp only [sr2xMd, List.mem_flatMap] at hd
  obtain ⟨e, he, hd⟩ := hd
  obtain ⟨q, hq, hq0, h⟩ := sr2xIn_addr hd
  simp only [sr2xL, List.mem_map] at hq
  obtain ⟨q', hq', rfl⟩ := hq
  have h1 := ha e he q' hq'
  simp only at hq0 h
  have := sr2x_bucket_lt (BUCKETS := BUCKETS) (hp e he) (show cd q'.2 e.2 - 1 < nP by omega)
  omega

/-- The read loop. Locals `0 EP, 1 x, 2 hi, 3 BUCKETS, 4 nP, 5 LP, 6 llo, 7 lhi, 8 sink`. -/
def sr2xMidBody (i2 : ℕ) : Stmt :=
  .while (v 1 <' v 2)
    (.call i2 [v 5, v 6, v 7, v 3 +' k 3 *' (M (v 0 +' k 2 *' v 1) *' v 4),
        M (v 0 +' k 2 *' v 1 +' k 1)] 8 ;;
     .set 1 (v 1 +' k 1))

/-- Invariant of the read loop before round `x`. -/
def sr2xMidInv (μ : ℕ → ℤ) (EP lo hi BUCKETS nP LP llo lhi : ℕ) (elst : List (ℕ × ℕ))
    (dl : List (ℕ × ℕ)) (cd : ℕ → ℕ → ℕ) (x : ℕ) (σ : State) : Prop :=
  σ.loc 0 = EP ∧ σ.loc 1 = (lo + x : ℕ) ∧ σ.loc 2 = hi ∧ σ.loc 3 = BUCKETS ∧ σ.loc 4 = nP ∧
    σ.loc 5 = LP ∧ σ.loc 6 = llo ∧ σ.loc 7 = lhi ∧
    σ.mem = sr2xDeb μ (sr2xMd BUCKETS nP (elst.take x) dl cd)

theorem sr2x_mid_ends {lim : Limits} {Prog : Program} {d i2 : ℕ}
    (hP : Prog[i2]? = some sr2xInnerBody) (hd : d < lim.depth)
    {loc : ℕ → ℤ} {μ : ℕ → ℤ} {EP lo hi BUCKETS nP LP llo lhi nReads : ℕ}
    {elst : List (ℕ × ℕ)} {dl : List (ℕ × ℕ)} {cd : ℕ → ℕ → ℕ} {rest : List (ℕ × ℤ)}
    (h0 : loc 0 = EP) (h1 : loc 1 = lo) (h2 : loc 2 = hi) (h3 : loc 3 = BUCKETS)
    (h4 : loc 4 = nP) (h5 : loc 5 = LP) (h6 : loc 6 = llo) (h7 : loc 7 = lhi)
    (hhi : hi = lo + elst.length) (hlhi : lhi = llo + dl.length)
    (hsegE : ∀ x (hx : x < elst.length), μ (EP + 2 * (lo + x)) = ((elst[x]).1 : ℤ) ∧
      μ (EP + 2 * (lo + x) + 1) = ((elst[x]).2 : ℤ))
    (hsegL : ∀ q (hq : q < dl.length), μ (LP + 4 * (llo + q) + 1) = ((dl[q]).1 : ℤ) ∧
      μ (LP + 4 * (llo + q) + 3) = ((dl[q]).2 : ℤ))
    (hp : ∀ e ∈ elst, e.1 < nReads)
    (hcd : ∀ e ∈ elst, ∀ q ∈ dl, μ (q.2 + e.2) = (cd q.2 e.2 : ℤ) ∧ cd q.2 e.2 ≤ nP ∧
      BUCKETS + 3 * (nReads * nP) ≤ q.2 + e.2 ∧ q.2 + e.2 < lim.space)
    (hbelE : ∀ x < elst.length, BUCKETS + 3 * (nReads * nP) ≤ EP + 2 * (lo + x))
    (hbelL : BUCKETS + 3 * (nReads * nP) ≤ LP + 4 * llo)
    (hspE : ∀ x < elst.length, EP + 2 * (lo + x) + 1 < lim.space) (hspL : LP + 4 * lhi ≤ lim.space)
    (hW : (lim.space : ℤ) ≤ lim.word) (hW5 : (5 : ℤ) ≤ lim.word)
    (hroom : sr2xRoom lim.word μ (sr2xMd BUCKETS nP elst dl cd ++ rest)) :
    Ends lim Prog d (sr2xMidBody i2) ⟨loc, μ⟩ (elst.length * (dl.length * 80 + 60) + 5)
      (fun σ' => σ'.mem = sr2xDeb μ (sr2xMd BUCKETS nP elst dl cd)) := by
  unfold sr2xMidBody
  refine Ends.whileConst (sr2xMidInv μ EP lo hi BUCKETS nP LP llo lhi elst dl cd) elst.length
    (dl.length * 80 + 55) ⟨h0, by simp [h1], h2, h3, h4, h5, h6, h7, by simp [sr2xMd]⟩ ?_ ?_
    (by simp only [Cond.cost, Expr.cost]; nlinarith)
  · rintro x ⟨loc', μ'⟩ hx ⟨g0, g1, g2, g3, g4, g5, g6, g7, gm⟩
    dsimp only at g0 g1 g2 g3 g4 g5 g6 g7 gm
    have hmd_lt : ∀ y ∈ sr2xMd BUCKETS nP elst dl cd, y.1 < BUCKETS + 3 * (nReads * nP) :=
      fun y hy => sr2xMd_addr hp (fun e he q hq => (hcd e he q hq).2.1) hy
    -- reads are not debited
    have hrd : ∀ z, BUCKETS + 3 * (nReads * nP) ≤ z → μ' z = μ z := by
      intro z hz
      rw [gm]
      apply sr2xDeb_of_not_mem
      intro y hy
      have : y ∈ sr2xMd BUCKETS nP elst dl cd := by
        simp only [sr2xMd, List.mem_flatMap] at hy ⊢
        obtain ⟨e, he, hy⟩ := hy
        exact ⟨e, List.mem_of_mem_take he, hy⟩
      have := hmd_lt y this
      omega
    obtain ⟨r0, r1⟩ := hsegE x hx
    set px := (elst[x]).1 with hpx
    set gx := (elst[x]).2 with hgx
    have hxmem : elst[x] ∈ elst := List.getElem_mem hx
    have hpxl : px < nReads := hp _ hxmem
    have hbE := hbelE x hx
    have m0 : μ' (EP + 2 * (lo + x)) = (px : ℤ) := by rw [hrd _ (by omega), r0]
    have m1 : μ' (EP + 2 * (lo + x) + 1) = (gx : ℤ) := by rw [hrd _ (by omega), r1]
    have hpn : px * nP + nP ≤ nReads * nP := by
      have : (px + 1) * nP ≤ nReads * nP := Nat.mul_le_mul_right _ hpxl
      nlinarith
    -- the room of the call
    have e1 : sr2xMd BUCKETS nP elst dl cd = sr2xMd BUCKETS nP (elst.take (x + 1)) dl cd ++
        sr2xMd BUCKETS nP (elst.drop (x + 1)) dl cd := by
      simp only [sr2xMd, ← List.flatMap_append, List.take_append_drop]
    rw [e1, sr2xMd_take_succ BUCKETS nP elst dl cd x hx, List.append_assoc, List.append_assoc]
      at hroom
    have hR := sr2xRoom_append hroom
    rw [← gm] at hR
    -- the inner call
    have hsegL' : ∀ q (hq : q < (sr2xL dl cd gx).length),
        μ' (LP + 4 * (llo + q) + 1) = (((sr2xL dl cd gx)[q]).1 : ℤ) ∧
        μ' (LP + 4 * (llo + q) + 3) = (((sr2xL dl cd gx)[q]).2.1 : ℤ) ∧
        μ' (((sr2xL dl cd gx)[q]).2.1 + gx) = (((sr2xL dl cd gx)[q]).2.2 : ℤ) := by
      intro q hq
      simp only [sr2xL, List.length_map] at hq
      simp only [sr2xL, List.getElem_map]
      obtain ⟨a1, a2⟩ := hsegL q hq
      obtain ⟨c1, -, c3, -⟩ := hcd _ hxmem _ (List.getElem_mem hq)
      exact ⟨by rw [hrd _ (by omega), a1], by rw [hrd _ (by omega), a2],
        by rw [hrd _ c3, c1]⟩
    have hbel' : ∀ q ∈ sr2xL dl cd gx, q.2.2 ≠ 0 →
        BUCKETS + 3 * (px * nP) + 3 * (q.2.2 - 1) + 2 < BUCKETS + 3 * (nReads * nP) := by
      intro q hq hq0
      simp only [sr2xL, List.mem_map] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      have h1 := (hcd _ hxmem q' hq').2.1
      simp only [← hgx] at h1
      simp only at hq0 ⊢
      exact sr2x_bucket_lt hpxl (by omega)
    have hrb' : ∀ q ∈ sr2xL dl cd gx, BUCKETS + 3 * (nReads * nP) ≤ q.2.1 + gx ∧
        q.2.1 + gx < lim.space := by
      intro q hq
      simp only [sr2xL, List.mem_map] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      exact ⟨(hcd _ hxmem q' hq').2.2.1, (hcd _ hxmem q' hq').2.2.2⟩
    have hM := sr2x_inner_meets (d := d + 1) hP (lo := llo) (hi := lhi) (g := gx)
      (by simp [sr2xL, hlhi]) hsegL' hbel' hbelL hrb' hspL hW hW5 hR
    have hA0 : ((EP : ℤ) + 2 * ((lo + x : ℕ) : ℤ)).toNat = EP + 2 * (lo + x) := by omega
    have hA1 : ((EP : ℤ) + 2 * ((lo + x : ℕ) : ℤ) + 1).toNat = EP + 2 * (lo + x) + 1 := by omega
    have hxh : lo + x + 1 ≤ hi := by omega
    have hEsp : EP + 2 * (lo + x) + 1 < lim.space := hspE x hx
    have hBsp : BUCKETS + 3 * (nReads * nP) ≤ lim.space := by omega
    have hcast : ((BUCKETS + 3 * (px * nP) : ℕ) : ℤ) = (BUCKETS : ℤ) + 3 * ((px : ℤ) * (nP : ℤ)) := by
      push_cast; ring
    refine ⟨by simp, by simp only [Cond.Holds, Expr.val, g1, g2]; push_cast; omega, ?_⟩
    refine Ends.callThen hM (fun r μ2 hμ2 => ?_) ⟨?_, ?_⟩ hd (by simp [sr2xL]; linarith)
    · refine Ends.setLast ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ (by simp [sr2xL] <;> omega)
      · simp [g0]
      · simp [g1]; ring
      · simp [g2]
      · simp [g3]
      · simp [g4]
      · simp [g5]
      · simp [g6]
      · simp [g7]
      · dsimp only
        rw [hμ2, gm, sr2xDeb_append, sr2xMd_take_succ BUCKETS nP elst dl cd x hx]
      · simp only [Expr.Safe, Expr.val, Op.eval, Nat.cast_one, Function.update_of_ne
          (show (1 : ℕ) ≠ 8 by norm_num), g1, abs_le, true_and]
        omega
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      have hpx0 : (0 : ℤ) ≤ px := Nat.cast_nonneg _
      have hnP0 : (0 : ℤ) ≤ nP := Nat.cast_nonneg _
      have hpnZ : (px : ℤ) * nP + nP ≤ (nReads : ℤ) * nP := by exact_mod_cast hpn
      have hBspZ : (BUCKETS : ℤ) + 3 * ((nReads : ℤ) * nP) ≤ lim.space := by exact_mod_cast hBsp
      have hEspZ : (EP : ℤ) + 2 * ((lo : ℤ) + x) + 1 < lim.space := by exact_mod_cast hEsp
      have hlx : ((lo + x : ℕ) : ℤ) = (lo : ℤ) + x := by push_cast; ring
      have hB0 : (0 : ℤ) ≤ BUCKETS := Nat.cast_nonneg _
      have hE0 : (0 : ℤ) ≤ EP := Nat.cast_nonneg _
      have hl0 : (0 : ℤ) ≤ lo := Nat.cast_nonneg _
      have hx0 : (0 : ℤ) ≤ x := Nat.cast_nonneg _
      have hpn0 : (0 : ℤ) ≤ (px : ℤ) * nP := by positivity
      have hW0 : (5 : ℤ) ≤ lim.word := hW5
      have hspW : (lim.space : ℤ) ≤ lim.word := hW
      rcases he with rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · simp only [Expr.Safe, Expr.val, Op.eval, Nat.cast_ofNat, g0, g1, g3, g4, hA0, m0,
          Limits.Addr, abs_le, true_and]
        repeat' apply And.intro
        all_goals first | exact trivial | linarith only [hpnZ, hBspZ, hEspZ, hlx, hB0, hE0, hl0, hx0, hpn0, hW0, hspW, hnP0, hpx0]
      · simp only [Expr.Safe, Expr.val, Op.eval, Nat.cast_ofNat, Nat.cast_one, g0, g1,
          Limits.Addr, abs_le, true_and]
        repeat' apply And.intro
        all_goals first | exact trivial | linarith only [hpnZ, hBspZ, hEspZ, hlx, hB0, hE0, hl0, hx0, hpn0, hW0, hspW, hnP0, hpx0]
    · simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, Nat.cast_ofNat, Nat.cast_one,
        g0, g1, g3, g4, g5, g6, g7, hA0, hA1, m0, m1, hcast]
  · rintro ⟨loc', μ'⟩ ⟨g0, g1, g2, g3, g4, g5, g6, g7, gm⟩
    dsimp only at g0 g1 g2 g3 g4 g5 g6 g7 gm
    refine ⟨by simp, by simp [g1, g2, hhi], ?_⟩
    dsimp only
    rw [gm, List.take_length]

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
# S2a expansion, part 3: the record loop (`ModSr2StepCorrExpOut`)

Procedure body `sr2xOutBody i1` (args `[Q = 2^w, nP, nReads, BUCKETS, H, REC, nrec, SCR]`) reads
the header, then for every 4-word record `(v, eP, j, lP)` at `REC + 4t`: computes
`x = E_D[eP] + L_VAL[lP] − T_TAB[E_I[eP]·cJ + j]`, and if `x (x − Q) = 0` (full order) and the
donor slice of `lP` is nonempty, calls the read loop (procedure `i1`).

The loop is proved against abstract per-record **views** (`Sr2xView`, `Sr2xViewOK`): what the
round reads. The tuple-specific part (`ModSr2StepCorrExp`) builds the views.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Views -/

/-- What the round of one record reads. -/
structure Sr2xView where
  eP : ℕ
  j : ℕ
  lP : ℕ
  iv : ℕ
  dv : ℕ
  lv : ℕ
  tv : ℕ
  elo : ℕ
  llo : ℕ
  elst : List (ℕ × ℕ)
  dl : List (ℕ × ℕ)

/-- The record passes the full-order test and has donors. -/
def Sr2xView.ok (V : Sr2xView) (Q : ℕ) : Prop :=
  ((V.dv : ℤ) + V.lv - V.tv) * ((V.dv : ℤ) + V.lv - V.tv - Q) = 0 ∧ 0 < V.dl.length

instance (V : Sr2xView) (Q : ℕ) : Decidable (V.ok Q) := by unfold Sr2xView.ok; infer_instance

/-- Debits of one record. -/
def sr2xDs (BUCKETS nP Q : ℕ) (cd : ℕ → ℕ → ℕ) (V : Sr2xView) : List (ℕ × ℤ) :=
  if V.ok Q then sr2xMd BUCKETS nP V.elst V.dl cd else []

/-- Debits of the first `t` records. -/
def sr2xAll (BUCKETS nP Q : ℕ) (cd : ℕ → ℕ → ℕ) (V : ℕ → Sr2xView) (t : ℕ) : List (ℕ × ℤ) :=
  (List.range t).flatMap fun s => sr2xDs BUCKETS nP Q cd (V s)

theorem sr2xAll_succ (BUCKETS nP Q : ℕ) (cd : ℕ → ℕ → ℕ) (V : ℕ → Sr2xView) (t : ℕ) :
    sr2xAll BUCKETS nP Q cd V (t + 1) =
      sr2xAll BUCKETS nP Q cd V t ++ sr2xDs BUCKETS nP Q cd (V t) := by
  simp [sr2xAll, List.range_succ, List.flatMap_append]

/-- The header the loop has read. -/
structure Sr2xHdr where
  T_TAB : ℕ
  E_I : ℕ
  E_D : ℕ
  L_VAL : ℕ
  cJ : ℕ
  EP_OFF : ℕ
  EP : ℕ
  LP_OFF : ℕ
  LP : ℕ

/-- The facts of one view in memory `μ` (record `t` at `REC + 4t`), with all reads in
`[BND, space)`. -/
structure Sr2xViewOK (μ : ℕ → ℤ) (G : Sr2xHdr) (REC t Q nP nReads BND space : ℕ)
    (cd : ℕ → ℕ → ℕ) (V : Sr2xView) : Prop where
  rec1 : μ (REC + 4 * t + 1) = V.eP
  rec2 : μ (REC + 4 * t + 2) = V.j
  rec3 : μ (REC + 4 * t + 3) = V.lP
  recB : BND ≤ REC + 4 * t
  recS : REC + 4 * t + 4 ≤ space
  iv : μ (G.E_I + V.eP) = V.iv
  dv : μ (G.E_D + V.eP) = V.dv
  lv : μ (G.L_VAL + V.lP) = V.lv
  tv : μ (G.T_TAB + V.iv * G.cJ + V.j) = V.tv
  dQ : V.dv < Q
  lQ : V.lv < Q
  tQ : V.tv < Q
  rdB : BND ≤ G.E_I + V.eP ∧ BND ≤ G.E_D + V.eP ∧ BND ≤ G.L_VAL + V.lP ∧
    BND ≤ G.T_TAB + V.iv * G.cJ + V.j ∧ BND ≤ G.EP_OFF + V.eP ∧ BND ≤ G.LP_OFF + V.lP
  rdS : G.E_I + V.eP < space ∧ G.E_D + V.eP < space ∧ G.L_VAL + V.lP < space ∧
    G.T_TAB + V.iv * G.cJ + V.j < space ∧ G.EP_OFF + V.eP + 1 < space ∧
    G.LP_OFF + V.lP + 1 < space
  elo : μ (G.EP_OFF + V.eP) = V.elo
  ehi : μ (G.EP_OFF + V.eP + 1) = (V.elo + V.elst.length : ℕ)
  llo : μ (G.LP_OFF + V.lP) = V.llo
  lhi : μ (G.LP_OFF + V.lP + 1) = (V.llo + V.dl.length : ℕ)
  segE : ∀ x (hx : x < V.elst.length), μ (G.EP + 2 * (V.elo + x)) = ((V.elst[x]).1 : ℤ) ∧
    μ (G.EP + 2 * (V.elo + x) + 1) = ((V.elst[x]).2 : ℤ)
  segL : ∀ q (hq : q < V.dl.length), μ (G.LP + 4 * (V.llo + q) + 1) = ((V.dl[q]).1 : ℤ) ∧
    μ (G.LP + 4 * (V.llo + q) + 3) = ((V.dl[q]).2 : ℤ)
  hp : ∀ e ∈ V.elst, e.1 < nReads
  hcd : ∀ e ∈ V.elst, ∀ q ∈ V.dl, μ (q.2 + e.2) = (cd q.2 e.2 : ℤ) ∧ cd q.2 e.2 ≤ nP ∧
    BND ≤ q.2 + e.2 ∧ q.2 + e.2 < space
  belE : ∀ x < V.elst.length, BND ≤ G.EP + 2 * (V.elo + x)
  belL : 0 < V.dl.length → BND ≤ G.LP + 4 * V.llo
  spE : ∀ x < V.elst.length, G.EP + 2 * (V.elo + x) + 1 < space
  spL : 0 < V.dl.length → G.LP + 4 * (V.llo + V.dl.length) ≤ space

theorem sr2xDs_addr {BUCKETS nP Q nReads : ℕ} {cd : ℕ → ℕ → ℕ} {V : Sr2xView}
    (hp : ∀ e ∈ V.elst, e.1 < nReads) (ha : ∀ e ∈ V.elst, ∀ q ∈ V.dl, cd q.2 e.2 ≤ nP)
    {d : ℕ × ℤ} (hd : d ∈ sr2xDs BUCKETS nP Q cd V) : d.1 < BUCKETS + 3 * (nReads * nP) := by
  unfold sr2xDs at hd
  split_ifs at hd
  · exact sr2xMd_addr hp ha hd
  · simp at hd

/-! ## 2. The read loop as a procedure -/

theorem sr2x_mid_meets {lim : Limits} {Prog : Program} {d i1 i2 : ℕ}
    (hP1 : Prog[i1]? = some (sr2xMidBody i2)) (hP2 : Prog[i2]? = some sr2xInnerBody)
    (hd : d + 1 < lim.depth) {μ : ℕ → ℤ} {EP lo BUCKETS nP LP llo nReads : ℕ}
    {elst : List (ℕ × ℕ)} {dl : List (ℕ × ℕ)} {cd : ℕ → ℕ → ℕ} {rest : List (ℕ × ℤ)}
    (hsegE : ∀ x (hx : x < elst.length), μ (EP + 2 * (lo + x)) = ((elst[x]).1 : ℤ) ∧
      μ (EP + 2 * (lo + x) + 1) = ((elst[x]).2 : ℤ))
    (hsegL : ∀ q (hq : q < dl.length), μ (LP + 4 * (llo + q) + 1) = ((dl[q]).1 : ℤ) ∧
      μ (LP + 4 * (llo + q) + 3) = ((dl[q]).2 : ℤ))
    (hp : ∀ e ∈ elst, e.1 < nReads)
    (hcd : ∀ e ∈ elst, ∀ q ∈ dl, μ (q.2 + e.2) = (cd q.2 e.2 : ℤ) ∧ cd q.2 e.2 ≤ nP ∧
      BUCKETS + 3 * (nReads * nP) ≤ q.2 + e.2 ∧ q.2 + e.2 < lim.space)
    (hbelE : ∀ x < elst.length, BUCKETS + 3 * (nReads * nP) ≤ EP + 2 * (lo + x))
    (hbelL : BUCKETS + 3 * (nReads * nP) ≤ LP + 4 * llo)
    (hspE : ∀ x < elst.length, EP + 2 * (lo + x) + 1 < lim.space) (hspL : LP + 4 * (llo + dl.length) ≤ lim.space)
    (hW : (lim.space : ℤ) ≤ lim.word) (hW5 : (5 : ℤ) ≤ lim.word)
    (hroom : sr2xRoom lim.word μ (sr2xMd BUCKETS nP elst dl cd ++ rest)) :
    Meets lim Prog i1 (d + 1)
      [(EP : ℤ), (lo : ℤ), ((lo + elst.length : ℕ) : ℤ), (BUCKETS : ℤ), (nP : ℤ), (LP : ℤ),
        (llo : ℤ), ((llo + dl.length : ℕ) : ℤ)] μ
      (elst.length * (dl.length * 80 + 60) + 5)
      (fun _ μ' => μ' = sr2xDeb μ (sr2xMd BUCKETS nP elst dl cd)) :=
  Meets.of_body hP1 (sr2x_mid_ends hP2 hd (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) rfl rfl hsegE hsegL hp hcd hbelE hbelL hspE hspL hW hW5 hroom)

/-! ## 3. The record loop -/

/-- One round (record `t`). Locals: `0 Q, 1 nP, 2 nReads, 3 BUCKETS, 4 H, 5 REC, 6 nrec, 7 SCR,
8 T_TAB, 9 E_I, 10 E_D, 11 L_VAL, 12 cJ, 13 EP_OFF, 14 EP, 15 LP_OFF, 16 LP, 17 t, 18 eP, 19 lP,
20 x, 21 sink`. -/
def sr2xRound (i1 : ℕ) : Stmt :=
  .set 18 (M (v 5 +' k 4 *' v 17 +' k 1)) ;;
  .set 19 (M (v 5 +' k 4 *' v 17 +' k 3)) ;;
  .set 20 (M (v 10 +' v 18) +' M (v 11 +' v 19) -'
    M (v 8 +' M (v 9 +' v 18) *' v 12 +' M (v 5 +' k 4 *' v 17 +' k 2))) ;;
  .ite (v 20 *' (v 20 -' v 0) =' k 0)
    (.ite (M (v 15 +' v 19) <' M (v 15 +' v 19 +' k 1))
      (.call i1 [v 14, M (v 13 +' v 18), M (v 13 +' v 18 +' k 1), v 3, v 1, v 16,
        M (v 15 +' v 19), M (v 15 +' v 19 +' k 1)] 21)
      .skip)
    .skip ;;
  .set 17 (v 17 +' k 1)

/-- The fixed locals of the record loop. -/
def sr2xLocOK (loc : ℕ → ℤ) (Q nP BUCKETS REC nrec : ℕ) (G : Sr2xHdr) : Prop :=
  loc 0 = Q ∧ loc 1 = nP ∧ loc 3 = BUCKETS ∧ loc 5 = REC ∧ loc 6 = nrec ∧ loc 8 = G.T_TAB ∧
    loc 9 = G.E_I ∧ loc 10 = G.E_D ∧ loc 11 = G.L_VAL ∧ loc 12 = G.cJ ∧ loc 13 = G.EP_OFF ∧
    loc 14 = G.EP ∧ loc 15 = G.LP_OFF ∧ loc 16 = G.LP

/-- Time of a round beyond its fixed part. -/
def sr2xRt (Q : ℕ) (V : Sr2xView) : ℕ :=
  if V.ok Q then V.elst.length * (V.dl.length * 80 + 60) + 5 else 0

theorem sr2xAll_split (BUCKETS nP Q : ℕ) (cd : ℕ → ℕ → ℕ) (V : ℕ → Sr2xView) {t n : ℕ}
    (ht : t < n) : ∃ R, sr2xAll BUCKETS nP Q cd V n =
      sr2xAll BUCKETS nP Q cd V t ++ (sr2xDs BUCKETS nP Q cd (V t) ++ R) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
    · obtain ⟨R, hR⟩ := ih h
      exact ⟨R ++ sr2xDs BUCKETS nP Q cd (V n), by rw [sr2xAll_succ, hR]; simp⟩
    · subst h
      exact ⟨[], by rw [sr2xAll_succ]; simp⟩

/-- View facts move to a memory agreeing above `BND`. -/
theorem Sr2xViewOK.mono {μ μ' : ℕ → ℤ} {G : Sr2xHdr} {REC t Q nP nReads BND space : ℕ}
    {cd : ℕ → ℕ → ℕ} {V : Sr2xView} (h : Sr2xViewOK μ G REC t Q nP nReads BND space cd V)
    (hag : ∀ a, BND ≤ a → μ' a = μ a) : Sr2xViewOK μ' G REC t Q nP nReads BND space cd V where
  rec1 := by rw [hag _ (by have := h.recB; omega), h.rec1]
  rec2 := by rw [hag _ (by have := h.recB; omega), h.rec2]
  rec3 := by rw [hag _ (by have := h.recB; omega), h.rec3]
  recB := h.recB
  recS := h.recS
  iv := by rw [hag _ h.rdB.1, h.iv]
  dv := by rw [hag _ h.rdB.2.1, h.dv]
  lv := by rw [hag _ h.rdB.2.2.1, h.lv]
  tv := by rw [hag _ h.rdB.2.2.2.1, h.tv]
  dQ := h.dQ
  lQ := h.lQ
  tQ := h.tQ
  rdB := h.rdB
  rdS := h.rdS
  elo := by rw [hag _ h.rdB.2.2.2.2.1, h.elo]
  ehi := by rw [hag _ (by have := h.rdB.2.2.2.2.1; omega), h.ehi]
  llo := by rw [hag _ h.rdB.2.2.2.2.2, h.llo]
  lhi := by rw [hag _ (by have := h.rdB.2.2.2.2.2; omega), h.lhi]
  segE := fun x hx => by
    have := h.belE x hx
    rw [hag _ (by omega), hag _ (by omega)]
    exact h.segE x hx
  segL := fun q hq => by
    have := h.belL (by omega)
    rw [hag _ (by omega), hag _ (by omega)]
    exact h.segL q hq
  hp := h.hp
  hcd := fun e he q hq => by
    rw [hag _ (h.hcd e he q hq).2.2.1]
    exact h.hcd e he q hq
  belE := h.belE
  belL := h.belL
  spE := h.spE
  spL := h.spL

theorem sr2x_toNat {z : ℤ} {a : ℕ} (h : z = a) : z.toNat = a := by rw [h, Int.toNat_natCast]

theorem sr2x_safe_ld2 {lim : Limits} {σ : State} {i j a b : ℕ} (hi : σ.loc i = a)
    (hj : σ.loc j = b) (h : a + b < lim.space) (hW : (lim.space : ℤ) ≤ lim.word) :
    (M (v i +' v j)).Safe lim σ := by
  simp only [Expr.Safe, Expr.val, Op.eval, hi, hj, Limits.Addr, abs_le, true_and]
  have : ((a + b : ℕ) : ℤ) < lim.space := by exact_mod_cast h
  push_cast at this
  have h0 : (0 : ℤ) ≤ a + b := by positivity
  exact ⟨⟨by linarith, by linarith⟩, h0, this⟩

theorem sr2x_safe_ld3 {lim : Limits} {σ : State} {i j a b : ℕ} (hi : σ.loc i = a)
    (hj : σ.loc j = b) (h : a + b + 1 < lim.space) (hW : (lim.space : ℤ) ≤ lim.word) :
    (M (v i +' v j +' k 1)).Safe lim σ := by
  simp only [Expr.Safe, Expr.val, Op.eval, hi, hj, Nat.cast_one, Limits.Addr, abs_le, true_and]
  have : ((a + b + 1 : ℕ) : ℤ) < lim.space := by exact_mod_cast h
  push_cast at this
  have h0 : (0 : ℤ) ≤ a + b := by positivity
  repeat' apply And.intro
  all_goals first | exact trivial | linarith

set_option maxHeartbeats 2000000 in
/-- **One round.** -/
theorem sr2x_round_ends {lim : Limits} {Prog : Program} {d i1 i2 : ℕ}
    (hP1 : Prog[i1]? = some (sr2xMidBody i2)) (hP2 : Prog[i2]? = some sr2xInnerBody)
    (hd : d + 1 < lim.depth) {loc μ : ℕ → ℤ} {Q nP nReads BUCKETS REC nrec t : ℕ} {G : Sr2xHdr}
    {cd : ℕ → ℕ → ℕ} {V : Sr2xView} {rest : List (ℕ × ℤ)}
    (hloc : sr2xLocOK loc Q nP BUCKETS REC nrec G) (h17 : loc 17 = t)
    (hV : Sr2xViewOK μ G REC t Q nP nReads (BUCKETS + 3 * (nReads * nP)) lim.space cd V)
    (hW : (lim.space : ℤ) ≤ lim.word) (hW5 : (5 : ℤ) ≤ lim.word)
    (hQW : 4 * (Q : ℤ) * Q ≤ lim.word) (htw : (t : ℤ) + 1 ≤ lim.word)
    (hroom : sr2xRoom lim.word μ (sr2xDs BUCKETS nP Q cd V ++ rest)) :
    Ends lim Prog d (sr2xRound i1) ⟨loc, μ⟩ (100 + sr2xRt Q V)
      (fun σ' => (∀ i < 17, σ'.loc i = loc i) ∧ σ'.loc 17 = (t + 1 : ℕ) ∧
        σ'.mem = sr2xDeb μ (sr2xDs BUCKETS nP Q cd V)) := by
  obtain ⟨l0, l1, l3, l5, l6, l8, l9, l10, l11, l12, l13, l14, l15, l16⟩ := hloc
  have hS := hV.rdS
  have hRS := hV.recS
  have a1 : ((REC : ℤ) + 4 * (t : ℤ) + 1).toNat = REC + 4 * t + 1 := by omega
  have a2 : ((REC : ℤ) + 4 * (t : ℤ) + 2).toNat = REC + 4 * t + 2 := by omega
  have a3 : ((REC : ℤ) + 4 * (t : ℤ) + 3).toNat = REC + 4 * t + 3 := by omega
  have bEI : ((G.E_I : ℤ) + (V.eP : ℤ)).toNat = G.E_I + V.eP := by omega
  have bED : ((G.E_D : ℤ) + (V.eP : ℤ)).toNat = G.E_D + V.eP := by omega
  have bLV : ((G.L_VAL : ℤ) + (V.lP : ℤ)).toNat = G.L_VAL + V.lP := by omega
  have bT : ((G.T_TAB : ℤ) + (V.iv : ℤ) * (G.cJ : ℤ) + (V.j : ℤ)).toNat =
      G.T_TAB + V.iv * G.cJ + V.j := sr2x_toNat (by push_cast; ring)
  have bE0 : ((G.EP_OFF : ℤ) + (V.eP : ℤ)).toNat = G.EP_OFF + V.eP := by omega
  have bE1 : ((G.EP_OFF : ℤ) + (V.eP : ℤ) + 1).toNat = G.EP_OFF + V.eP + 1 := by omega
  have bL0 : ((G.LP_OFF : ℤ) + (V.lP : ℤ)).toNat = G.LP_OFF + V.lP := by omega
  have bL1 : ((G.LP_OFF : ℤ) + (V.lP : ℤ) + 1).toNat = G.LP_OFF + V.lP + 1 := by omega
  have hB := hV.recB
  have hdQ := hV.dQ
  have hlQ := hV.lQ
  have htQ := hV.tQ
  have hspW : (lim.space : ℤ) ≤ lim.word := hW
  unfold sr2xRound
  -- eP
  have e18 : (M (v 5 +' k 4 *' v 17 +' k 1)).val ⟨loc, μ⟩ = V.eP := by
    simp only [Expr.val, Op.eval, Nat.cast_ofNat, Nat.cast_one, l5, h17, a1, hV.rec1]
  have s18 : (M (v 5 +' k 4 *' v 17 +' k 1)).Safe lim ⟨loc, μ⟩ := by
    simp only [Expr.Safe, Expr.val, Op.eval, Nat.cast_ofNat, Nat.cast_one, l5, h17, a1,
      Limits.Addr, abs_le, true_and]
    omega
  refine Ends.setThen ?_ s18 (by simp <;> omega)
  rw [e18]
  -- lP
  have e19 : (M (v 5 +' k 4 *' v 17 +' k 3)).val ⟨Function.update loc 18 V.eP, μ⟩ = V.lP := by
    simp only [Expr.val, Op.eval, Nat.cast_ofNat, Function.update_apply, reduceIte,
      Nat.reduceEqDiff, l5, h17, a3, hV.rec3]
  have s19 : (M (v 5 +' k 4 *' v 17 +' k 3)).Safe lim ⟨Function.update loc 18 V.eP, μ⟩ := by
    simp only [Expr.Safe, Expr.val, Op.eval, Nat.cast_ofNat, Function.update_apply, reduceIte,
      Nat.reduceEqDiff, l5, h17, a3, Limits.Addr, abs_le, true_and]
    omega
  refine Ends.setThen ?_ s19 (by simp <;> omega)
  rw [e19]
  -- x
  set L2 := Function.update (Function.update loc 18 (V.eP : ℤ)) 19 (V.lP : ℤ) with hL2
  have q5 : L2 5 = REC := by simp [hL2, l5]
  have q8 : L2 8 = G.T_TAB := by simp [hL2, l8]
  have q9 : L2 9 = G.E_I := by simp [hL2, l9]
  have q10 : L2 10 = G.E_D := by simp [hL2, l10]
  have q11 : L2 11 = G.L_VAL := by simp [hL2, l11]
  have q12 : L2 12 = G.cJ := by simp [hL2, l12]
  have q17 : L2 17 = t := by simp [hL2, h17]
  have q18 : L2 18 = V.eP := by simp [hL2]
  have q19 : L2 19 = V.lP := by simp [hL2]
  have hTsp : (G.T_TAB : ℤ) + (V.iv : ℤ) * (G.cJ : ℤ) + V.j < lim.space := by
    exact_mod_cast hS.2.2.2.1
  have hiv0 : (0 : ℤ) ≤ (V.iv : ℤ) * (G.cJ : ℤ) := by positivity
  have hT0 : (0 : ℤ) ≤ G.T_TAB := Nat.cast_nonneg _
  have hj0 : (0 : ℤ) ≤ V.j := Nat.cast_nonneg _
  have hQ1 : (1 : ℤ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hQ2 : 2 * (Q : ℤ) ≤ lim.word := by
    have := mul_le_mul_of_nonneg_left hQ1 (by positivity : (0 : ℤ) ≤ 4 * Q)
    linarith only [this, hQW, hQ1]
  have hdQ' : (V.dv : ℤ) < Q := by exact_mod_cast hdQ
  have hlQ' : (V.lv : ℤ) < Q := by exact_mod_cast hlQ
  have htQ' : (V.tv : ℤ) < Q := by exact_mod_cast htQ
  have hd0 : (0 : ℤ) ≤ V.dv := Nat.cast_nonneg _
  have hl0 : (0 : ℤ) ≤ V.lv := Nat.cast_nonneg _
  have ht0 : (0 : ℤ) ≤ V.tv := Nat.cast_nonneg _
  have e20 : (M (v 10 +' v 18) +' M (v 11 +' v 19) -'
      M (v 8 +' M (v 9 +' v 18) *' v 12 +' M (v 5 +' k 4 *' v 17 +' k 2))).val ⟨L2, μ⟩ =
      (V.dv : ℤ) + V.lv - V.tv := by
    simp only [Expr.val, Op.eval, Nat.cast_ofNat, q5, q8, q9, q10, q11, q12, q17, q18, q19, bED,
      bLV, bEI, a2, hV.dv, hV.lv, hV.iv, hV.rec2, bT, hV.tv]
  have s20 : (M (v 10 +' v 18) +' M (v 11 +' v 19) -'
      M (v 8 +' M (v 9 +' v 18) *' v 12 +' M (v 5 +' k 4 *' v 17 +' k 2))).Safe lim ⟨L2, μ⟩ := by
    simp only [Expr.Safe, Expr.val, Op.eval, Nat.cast_ofNat, q5, q8, q9, q10, q11, q12, q17, q18,
      q19, bED, bLV, bEI, a2, hV.dv, hV.lv, hV.iv, hV.rec2, bT, hV.tv, Limits.Addr, abs_le,
      true_and]
    have f1 : (G.E_I : ℤ) + V.eP < lim.space := by exact_mod_cast hS.1
    have f2 : (G.E_D : ℤ) + V.eP < lim.space := by exact_mod_cast hS.2.1
    have f3 : (G.L_VAL : ℤ) + V.lP < lim.space := by exact_mod_cast hS.2.2.1
    have f4 : (REC : ℤ) + 4 * t + 4 ≤ lim.space := by exact_mod_cast hRS
    have n1 : (0 : ℤ) ≤ G.E_I := Nat.cast_nonneg _
    have n2 : (0 : ℤ) ≤ G.E_D := Nat.cast_nonneg _
    have n3 : (0 : ℤ) ≤ G.L_VAL := Nat.cast_nonneg _
    have n4 : (0 : ℤ) ≤ REC := Nat.cast_nonneg _
    have n5 : (0 : ℤ) ≤ t := Nat.cast_nonneg _
    have n6 : (0 : ℤ) ≤ V.eP := Nat.cast_nonneg _
    have n7 : (0 : ℤ) ≤ V.lP := Nat.cast_nonneg _
    repeat' apply And.intro
    all_goals first | exact trivial | positivity | linarith only [f1, f2, f3, f4, n1, n2, n3,
      n4, n5, n6, n7, hTsp, hiv0, hT0, hj0, hQ2, hdQ', hlQ', htQ', hd0, hl0, ht0, hspW, hW5]
  refine Ends.setThen ?_ s20 (by simp <;> omega)
  rw [e20]
  set x : ℤ := (V.dv : ℤ) + V.lv - V.tv with hx
  set L3 := Function.update L2 20 x with hL3
  have r0 : L3 0 = Q := by simp [hL3, hL2, l0]
  have r1 : L3 1 = nP := by simp [hL3, hL2, l1]
  have r3 : L3 3 = BUCKETS := by simp [hL3, hL2, l3]
  have r13 : L3 13 = G.EP_OFF := by simp [hL3, hL2, l13]
  have r14 : L3 14 = G.EP := by simp [hL3, hL2, l14]
  have r15 : L3 15 = G.LP_OFF := by simp [hL3, hL2, l15]
  have r16 : L3 16 = G.LP := by simp [hL3, hL2, l16]
  have r17 : L3 17 = t := by simp [hL3, hL2, h17]
  have r18 : L3 18 = V.eP := by simp [hL3, hL2]
  have r19 : L3 19 = V.lP := by simp [hL3, hL2]
  have r20 : L3 20 = x := by simp [hL3]
  have hrest : ∀ i < 17, L3 i = loc i := by
    intro i hi
    simp only [hL3, hL2, Function.update_apply]
    split_ifs <;> first | omega | rfl
  -- the test
  have hxa : |x| ≤ 2 * Q := abs_le.mpr ⟨by linarith only [hx, hd0, hl0, htQ', hQ1],
    by linarith only [hx, hdQ', hlQ', ht0]⟩
  have hxb : |x - Q| ≤ 2 * Q := abs_le.mpr ⟨by linarith only [hx, hd0, hl0, htQ', hQ1],
    by linarith only [hx, hdQ', hlQ', ht0]⟩
  have hxx : |x * (x - Q)| ≤ lim.word := by
    rw [abs_mul]
    have := mul_le_mul hxa hxb (abs_nonneg _) (by linarith only [hQ1])
    linarith only [this, hQW]
  have c1S : (v 20 *' (v 20 -' v 0) =' k 0).Safe lim ⟨L3, μ⟩ := by
    simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, r0, r20, Nat.cast_zero, true_and]
    refine ⟨⟨?_, hxx⟩, by linarith only [hW5]⟩
    have := abs_le.mp hxb
    rw [abs_le]; constructor <;> linarith only [this, hQ2]
  have c1H : (v 20 *' (v 20 -' v 0) =' k 0).Holds ⟨L3, μ⟩ ↔ x * (x - Q) = 0 := by
    simp only [Cond.Holds, Expr.val, Op.eval, r0, r20, Nat.cast_zero]
  have bL0' : ((G.LP_OFF : ℤ) + (V.lP : ℤ)).toNat = G.LP_OFF + V.lP := bL0
  have m15 : (M (v 15 +' v 19)).val ⟨L3, μ⟩ = (V.llo : ℤ) := by
    simp only [Expr.val, Op.eval, r15, r19, bL0, hV.llo]
  have m15' : (M (v 15 +' v 19 +' k 1)).val ⟨L3, μ⟩ = ((V.llo + V.dl.length : ℕ) : ℤ) := by
    simp only [Expr.val, Op.eval, r15, r19, Nat.cast_one, bL1, hV.lhi]
  have m13 : (M (v 13 +' v 18)).val ⟨L3, μ⟩ = (V.elo : ℤ) := by
    simp only [Expr.val, Op.eval, r13, r18, bE0, hV.elo]
  have m13' : (M (v 13 +' v 18 +' k 1)).val ⟨L3, μ⟩ = ((V.elo + V.elst.length : ℕ) : ℤ) := by
    simp only [Expr.val, Op.eval, r13, r18, Nat.cast_one, bE1, hV.ehi]
  have s15 : (M (v 15 +' v 19)).Safe lim ⟨L3, μ⟩ :=
    sr2x_safe_ld2 (σ := ⟨L3, μ⟩) r15 r19 (by omega) hW
  have s15' : (M (v 15 +' v 19 +' k 1)).Safe lim ⟨L3, μ⟩ :=
    sr2x_safe_ld3 (σ := ⟨L3, μ⟩) r15 r19 hS.2.2.2.2.2 hW
  have s13 : (M (v 13 +' v 18)).Safe lim ⟨L3, μ⟩ :=
    sr2x_safe_ld2 (σ := ⟨L3, μ⟩) r13 r18 (by omega) hW
  have s13' : (M (v 13 +' v 18 +' k 1)).Safe lim ⟨L3, μ⟩ :=
    sr2x_safe_ld3 (σ := ⟨L3, μ⟩) r13 r18 hS.2.2.2.2.1 hW
  have c2S : (M (v 15 +' v 19) <' M (v 15 +' v 19 +' k 1)).Safe lim ⟨L3, μ⟩ := ⟨s15, s15'⟩
  have c2H : (M (v 15 +' v 19) <' M (v 15 +' v 19 +' k 1)).Holds ⟨L3, μ⟩ ↔
      0 < V.dl.length := by
    simp only [Cond.Holds, m15, m15']
    push_cast
    omega
  -- the last step
  have hlast : ∀ (L : ℕ → ℤ) (μ2 : ℕ → ℤ) (T : ℕ), (∀ i < 17, L i = loc i) → L 17 = t →
      μ2 = sr2xDeb μ (sr2xDs BUCKETS nP Q cd V) → 4 ≤ T →
      Ends lim Prog d (.set 17 (v 17 +' k 1)) ⟨L, μ2⟩ T
        (fun σ' => (∀ i < 17, σ'.loc i = loc i) ∧ σ'.loc 17 = (t + 1 : ℕ) ∧
          σ'.mem = sr2xDeb μ (sr2xDs BUCKETS nP Q cd V)) := by
    intro L μ2 T hL h17' hμ hT
    refine Ends.setLast ⟨fun i hi => ?_, ?_, hμ⟩ ?_ (by simp only [Expr.cost]; omega)
    · dsimp only; rw [Function.update_of_ne (by omega)]; exact hL i hi
    · simp [h17']
    · simp only [Expr.Safe, Expr.val, Op.eval, h17', Nat.cast_one, abs_le, true_and]
      have := (Nat.cast_nonneg t : (0 : ℤ) ≤ t)
      push_cast
      repeat' apply And.intro
      all_goals linarith only [this, htw, hW5]
  -- the branches
  by_cases hok : V.ok Q
  · have hRt : sr2xRt Q V = V.elst.length * (V.dl.length * 80 + 60) + 5 := by
      simp [sr2xRt, hok]
    have hDs : sr2xDs BUCKETS nP Q cd V = sr2xMd BUCKETS nP V.elst V.dl cd := by
      simp [sr2xDs, hok]
    rw [hRt]
    refine Ends.iteThen (fun _ => ?_) (fun hc => absurd (c1H.mpr hok.1) hc) c1S
      (by simp <;> omega)
    refine Ends.iteThen (fun _ => ?_) (fun hc => absurd (c2H.mpr hok.2) hc) c2S
      (by simp <;> omega)
    rw [hDs] at hroom
    have hM := sr2x_mid_meets hP1 hP2 hd hV.segE hV.segL hV.hp hV.hcd hV.belE (hV.belL hok.2)
      hV.spE (hV.spL hok.2) hW hW5 hroom
    refine Ends.callThen hM (fun r μ2 hμ2 => ?_) ⟨?_, ?_⟩ (by omega) (by simp <;> omega)
    · refine hlast _ _ _ (fun i hi => ?_) ?_ (by rw [hμ2, hDs]) (by simp <;> omega)
      · rw [Function.update_of_ne (by omega)]; exact hrest i hi
      · rw [Function.update_of_ne (by omega)]; exact r17
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact trivial | assumption | simp
    · simp only [List.map_cons, List.map_nil]
      rw [m13, m13', m15, m15']
      simp only [Expr.val, r14, r3, r1, r16]
  · have hRt : sr2xRt Q V = 0 := by simp [sr2xRt, hok]
    have hDs : sr2xDs BUCKETS nP Q cd V = [] := by simp [sr2xDs, hok]
    rw [hRt]
    by_cases h1 : x * (x - Q) = 0
    · have h2 : ¬ 0 < V.dl.length := fun h => hok ⟨h1, h⟩
      refine Ends.iteThen (fun _ => ?_) (fun hc => absurd (c1H.mpr h1) hc) c1S (by simp <;> omega)
      refine Ends.iteThen (fun hc => absurd (c2H.mp hc) h2) (fun _ => ?_) c2S (by simp <;> omega)
      refine Ends.skipThen (hlast _ _ _ hrest r17 (by rw [hDs]; simp [sr2xDeb_nil]) (by simp <;> omega))
    · refine Ends.iteThen (fun hc => absurd (c1H.mp hc) h1) (fun _ => ?_) c1S (by simp <;> omega)
      refine Ends.skipThen (hlast _ _ _ hrest r17 (by rw [hDs]; simp [sr2xDeb_nil]) (by simp <;> omega))

/-! ## 4. The procedure -/

/-- The record procedure. -/
def sr2xOutBody (i1 : ℕ) : Stmt :=
  .set 8 (M (v 4 +' k 4)) ;; .set 9 (M (v 4 +' k 6)) ;; .set 10 (M (v 4 +' k 7)) ;;
  .set 11 (M (v 4 +' k 9)) ;; .set 12 (M (v 4 +' k 3)) ;; .set 13 (M (v 4 +' k 10)) ;;
  .set 14 (M (v 4 +' k 11)) ;; .set 15 (M (v 4 +' k 12)) ;; .set 16 (M (v 4 +' k 13)) ;;
  .set 17 (k 0) ;;
  .while (v 17 <' v 6) (sr2xRound i1)

/-- A header read `x := M[H + c]`. -/
theorem sr2x_hdr_then {lim : Limits} {Prog : Program} {d : ℕ} {loc μ : ℕ → ℤ} {T x c H : ℕ}
    {val : ℤ} {s : Stmt} {Q : State → Prop} (h4 : loc 4 = H) (hv : μ (H + c) = val)
    (hc : H + c < lim.space) (hcw : (c : ℤ) ≤ lim.word) (hW : (lim.space : ℤ) ≤ lim.word)
    (hT : 5 ≤ T)
    (h : Ends lim Prog d s ⟨Function.update loc x val, μ⟩ (T - 5) Q) :
    Ends lim Prog d (.set x (M (v 4 +' k c)) ;; s) ⟨loc, μ⟩ T Q := by
  have hA : ((H : ℤ) + (c : ℤ)).toNat = H + c := by omega
  have e : (M (v 4 +' k c)).val ⟨loc, μ⟩ = val := by
    simp only [Expr.val, Op.eval, h4, hA, hv]
  refine Ends.setThen ?_ ?_ (by simp <;> omega)
  · rw [e]; exact h.mono (by simp <;> omega) fun _ h => h
  · simp only [Expr.Safe, Expr.val, Op.eval, h4, Limits.Addr, abs_le, true_and]
    have : ((H + c : ℕ) : ℤ) < lim.space := by exact_mod_cast hc
    push_cast at this
    have h0 : (0 : ℤ) ≤ H := Nat.cast_nonneg _
    have h1 : (0 : ℤ) ≤ c := Nat.cast_nonneg _
    exact ⟨⟨hcw, by linarith, by linarith⟩, by linarith, this⟩

/-- Invariant of the record loop before round `t`. -/
def sr2xOutInv (μ : ℕ → ℤ) (Q nP BUCKETS REC nrec : ℕ) (G : Sr2xHdr) (cd : ℕ → ℕ → ℕ)
    (V : ℕ → Sr2xView) (t : ℕ) (σ : State) : Prop :=
  sr2xLocOK σ.loc Q nP BUCKETS REC nrec G ∧ σ.loc 17 = t ∧
    σ.mem = sr2xDeb μ (sr2xAll BUCKETS nP Q cd V t)

theorem sr2xAll_addr {BUCKETS nP Q nReads : ℕ} {cd : ℕ → ℕ → ℕ} {V : ℕ → Sr2xView} {n : ℕ}
    (hV : ∀ t < n, (∀ e ∈ (V t).elst, e.1 < nReads) ∧
      ∀ e ∈ (V t).elst, ∀ q ∈ (V t).dl, cd q.2 e.2 ≤ nP)
    {y : ℕ × ℤ} (hy : y ∈ sr2xAll BUCKETS nP Q cd V n) : y.1 < BUCKETS + 3 * (nReads * nP) := by
  simp only [sr2xAll, List.mem_flatMap, List.mem_range] at hy
  obtain ⟨t, ht, hy⟩ := hy
  exact sr2xDs_addr (hV t ht).1 (hV t ht).2 hy

/-- **The record procedure.** -/
theorem sr2x_out_meets {lim : Limits} {Prog : Program} {d i0 i1 i2 : ℕ}
    (hP0 : Prog[i0]? = some (sr2xOutBody i1)) (hP1 : Prog[i1]? = some (sr2xMidBody i2))
    (hP2 : Prog[i2]? = some sr2xInnerBody) (hd : d + 1 < lim.depth)
    {μ : ℕ → ℤ} {Q nP nReads BUCKETS H REC nrec SCR : ℕ} {G : Sr2xHdr} {cd : ℕ → ℕ → ℕ}
    {V : ℕ → Sr2xView}
    (hG : μ (H + 4) = G.T_TAB ∧ μ (H + 6) = G.E_I ∧ μ (H + 7) = G.E_D ∧ μ (H + 9) = G.L_VAL ∧
      μ (H + 3) = G.cJ ∧ μ (H + 10) = G.EP_OFF ∧ μ (H + 11) = G.EP ∧ μ (H + 12) = G.LP_OFF ∧
      μ (H + 13) = G.LP)
    (hHs : H + 13 < lim.space)
    (hV : ∀ t < nrec, Sr2xViewOK μ G REC t Q nP nReads (BUCKETS + 3 * (nReads * nP)) lim.space
      cd (V t))
    (hW : (lim.space : ℤ) ≤ lim.word) (hW16 : (16 : ℤ) ≤ lim.word)
    (hQW : 4 * (Q : ℤ) * Q ≤ lim.word) (hnw : (nrec : ℤ) + 1 ≤ lim.word)
    (hroom : sr2xRoom lim.word μ (sr2xAll BUCKETS nP Q cd V nrec)) :
    Meets lim Prog i0 d
      [(Q : ℤ), (nP : ℤ), (nReads : ℤ), (BUCKETS : ℤ), (H : ℤ), (REC : ℤ), (nrec : ℤ), (SCR : ℤ)] μ
      (47 + (∑ t ∈ Finset.range nrec, (104 + sr2xRt Q (V t)) + 4))
      (fun _ μ' => μ' = sr2xDeb μ (sr2xAll BUCKETS nP Q cd V nrec)) := by
  obtain ⟨g4, g6, g7, g9, g3, g10, g11, g12, g13⟩ := hG
  refine Meets.of_body hP0 ?_
  unfold sr2xOutBody
  refine sr2x_hdr_then (by simp [frame]) g4 (by omega) (by norm_num; linarith) hW (by omega) ?_
  refine sr2x_hdr_then (by simp [frame]) g6 (by omega) (by norm_num; linarith) hW (by omega) ?_
  refine sr2x_hdr_then (by simp [frame]) g7 (by omega) (by norm_num; linarith) hW (by omega) ?_
  refine sr2x_hdr_then (by simp [frame]) g9 (by omega) (by norm_num; linarith) hW (by omega) ?_
  refine sr2x_hdr_then (by simp [frame]) g3 (by omega) (by norm_num; linarith) hW (by omega) ?_
  refine sr2x_hdr_then (by simp [frame]) g10 (by omega) (by norm_num; linarith) hW (by omega) ?_
  refine sr2x_hdr_then (by simp [frame]) g11 (by omega) (by norm_num; linarith) hW (by omega) ?_
  refine sr2x_hdr_then (by simp [frame]) g12 (by omega) (by norm_num; linarith) hW (by omega) ?_
  refine sr2x_hdr_then (by simp [frame]) g13 (by omega) (by norm_num; linarith) hW (by omega) ?_
  refine Ends.setThen ?_ (by simp; linarith) (by simp <;> omega)
  have hT : 47 + (∑ t ∈ Finset.range nrec, (104 + sr2xRt Q (V t)) + 4) - 5 - 5 - 5 - 5 - 5 - 5 -
      5 - 5 - 5 - ((k 0).cost + 1) =
      ∑ t ∈ Finset.range nrec, ((v 17 <' v 6).cost + 1 + (100 + sr2xRt Q (V t))) +
        ((v 17 <' v 6).cost + 1) := by
    simp only [Expr.cost, Cond.cost]
    rw [Finset.sum_congr rfl fun t _ => (show 1 + 1 + 1 + 1 + (100 + sr2xRt Q (V t)) =
      104 + sr2xRt Q (V t) by ring)]
    omega
  rw [hT]
  refine Ends.while (sr2xOutInv μ Q nP BUCKETS REC nrec G cd V) nrec
    (fun t => 100 + sr2xRt Q (V t)) ?_ ?_ ?_
  · refine ⟨?_, by simp, by simp [sr2xAll]⟩
    simp [sr2xLocOK, frame, Function.update_apply]
  · rintro t ⟨loc, μ'⟩ ht ⟨hloc, h17, hm⟩
    dsimp only at hloc h17 hm
    have h6 := hloc.2.2.2.2.1
    refine ⟨by simp, by simp [h17, h6]; exact_mod_cast ht, ?_⟩
    have hAddr : ∀ s < nrec, (∀ e ∈ (V s).elst, e.1 < nReads) ∧
        ∀ e ∈ (V s).elst, ∀ q ∈ (V s).dl, cd q.2 e.2 ≤ nP :=
      fun s hs => ⟨(hV s hs).hp, fun e he q hq => ((hV s hs).hcd e he q hq).2.1⟩
    have hag : ∀ a, BUCKETS + 3 * (nReads * nP) ≤ a → μ' a = μ a := by
      intro a ha
      rw [hm]
      apply sr2xDeb_of_not_mem
      intro y hy
      have := sr2xAll_addr (n := t) (fun s hs => hAddr s (by omega)) hy
      omega
    obtain ⟨R, hR⟩ := sr2xAll_split BUCKETS nP Q cd V ht
    rw [hR] at hroom
    have hroom' := sr2xRoom_append hroom
    rw [← hm] at hroom'
    have htw : (t : ℤ) + 1 ≤ lim.word := by
      have : (t : ℤ) < nrec := by exact_mod_cast ht
      linarith
    refine (sr2x_round_ends hP1 hP2 hd hloc h17 ((hV t ht).mono hag) hW (by linarith) hQW htw
      hroom').mono le_rfl ?_
    rintro ⟨loc2, μ2⟩ ⟨hl, h17', hm2⟩
    dsimp only at hl h17' hm2
    obtain ⟨l0, l1, l3, l5, l6, l8, l9, l10, l11, l12, l13, l14, l15, l16⟩ := hloc
    refine ⟨⟨(hl 0 (by norm_num)).trans l0, (hl 1 (by norm_num)).trans l1,
      (hl 3 (by norm_num)).trans l3, (hl 5 (by norm_num)).trans l5, (hl 6 (by norm_num)).trans l6,
      (hl 8 (by norm_num)).trans l8, (hl 9 (by norm_num)).trans l9,
      (hl 10 (by norm_num)).trans l10, (hl 11 (by norm_num)).trans l11,
      (hl 12 (by norm_num)).trans l12, (hl 13 (by norm_num)).trans l13,
      (hl 14 (by norm_num)).trans l14, (hl 15 (by norm_num)).trans l15,
      (hl 16 (by norm_num)).trans l16⟩, h17', ?_⟩
    dsimp only
    rw [hm2, hm, sr2xDeb_append, sr2xAll_succ]
  · rintro ⟨loc, μ'⟩ ⟨hloc, h17, hm⟩
    dsimp only at hloc h17 hm
    have h6 := hloc.2.2.2.2.1
    exact ⟨by simp, by simp [h17, h6], hm⟩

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
# S2a per-tuple math lemmas (`ModSr2StepCorrLem`)

Proves, from `ModSr2StepCorrTupStubs`:
* `sr2sc_recOK_congr_done : type_of% @sr2sc_recOK_congr`;
* `sr2sc_recs_le_region_done : type_of% @sr2sc_recs_le_region`;
* `sr2sc_recs_le_redI_done : type_of% @sr2sc_recs_le_redI`.

The region facts (`sr2scl_reg`) come from `Sr2TupAt` at the memory `μ0 = μ` on `[TUP, TEND)`,
`−1` outside: every address whose `μ0` value is a natural-number cast lies in the region.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Lem

variable {numR numJ w nP : ℕ}

/-- Region facts of a tuple read correctly from any memory agreeing on `[TUP, TEND)`. -/
theorem sr2scl_reg (c : Sr2Tup numR numJ w nP) (μ : ℕ → ℤ) (H TUP TEND : ℕ)
    (hat : ∀ μ'' : ℕ → ℤ, (∀ a, TUP ≤ a → a < TEND → μ'' a = μ a) → Sr2TupAt μ'' H c) :
    ∃ (T_TAB E_OFF E_I E_D L_OFF L_VAL : ℕ) (eOff lOff : ℕ → ℕ) (eI : ℕ → Fin c.cI)
      (eD : ℕ → ZMod (2 ^ w)),
      μ (H + 4) = T_TAB ∧ μ (H + 5) = E_OFF ∧ μ (H + 6) = E_I ∧ μ (H + 7) = E_D ∧
      μ (H + 8) = L_OFF ∧ μ (H + 9) = L_VAL ∧
      (∀ v ≤ c.cR, (TUP ≤ E_OFF + v ∧ E_OFF + v < TEND) ∧ μ (E_OFF + v) = eOff v ∧
        eOff v ≤ eOff c.cR) ∧
      (∀ p < eOff c.cR, (TUP ≤ E_I + p ∧ E_I + p < TEND) ∧ (TUP ≤ E_D + p ∧ E_D + p < TEND) ∧
        μ (E_I + p) = (eI p).val ∧ μ (E_D + p) = (eD p).val) ∧
      (∀ idx ≤ c.cR * c.cJ, (TUP ≤ L_OFF + idx ∧ L_OFF + idx < TEND) ∧
        μ (L_OFF + idx) = lOff idx) ∧
      (∀ (ρ : Fin c.cR) (j' : Fin c.cJ) (p : ℕ), lOff (ρ.val * c.cJ + j'.val) ≤ p →
        p < lOff (ρ.val * c.cJ + j'.val + 1) → (TUP ≤ L_VAL + p ∧ L_VAL + p < TEND)) ∧
      (∀ (i : Fin c.cI) (j : Fin c.cJ),
        TUP ≤ T_TAB + i.val * c.cJ + j.val ∧ T_TAB + i.val * c.cJ + j.val < TEND) := by
  classical
  let μ0 : ℕ → ℤ := fun a => if TUP ≤ a ∧ a < TEND then μ a else -1
  have hag : ∀ a, TUP ≤ a → a < TEND → μ0 a = μ a := fun a h1 h2 => by simp [μ0, h1, h2]
  have hin : ∀ a (n : ℕ), μ0 a = n → TUP ≤ a ∧ a < TEND := by
    intro a n h
    by_contra hc
    have : μ0 a = -1 := by simp [μ0, hc]
    omega
  have hval : ∀ a (n : ℕ), μ0 a = n → μ a = n := fun a n h => by
    have := hin a n h
    rw [← hag a this.1 this.2]
    exact h
  obtain ⟨csr, EP_OFF, EP, LP_OFF, LP, SIG, epOff, lpOff, -, -, -, -, h4, h5, h6, h7, h8, h9,
    -, -, -, -, -, -, -, -, -, -, hlp⟩ := hat μ0 hag
  have hmono : ∀ v k, v + k ≤ c.cR → csr.eOff v ≤ csr.eOff (v + k) := by
    intro v k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro h
      exact (ih (by omega)).trans (csr.heOff_mono _ (by omega))
  refine ⟨csr.T_TAB, csr.E_OFF, csr.E_I, csr.E_D, csr.L_OFF, csr.L_VAL, csr.eOff, csr.lOff,
    csr.eI, csr.eD, hval _ _ h4, hval _ _ h5, hval _ _ h6, hval _ _ h7, hval _ _ h8, hval _ _ h9,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have h := csr.heOff_mem v hv
    refine ⟨hin _ _ h, hval _ _ h, ?_⟩
    have := hmono v (c.cR - v) (by omega)
    rwa [Nat.add_sub_cancel' hv] at this
  · intro p hp
    obtain ⟨a1, a2⟩ := csr.he_mem p hp
    exact ⟨hin _ _ a1, hin _ _ a2, hval _ _ a1, hval _ _ a2⟩
  · intro idx hidx
    have h := csr.hlOff_mem idx hidx
    exact ⟨hin _ _ h, hval _ _ h⟩
  · intro ρ j' p h1 h2
    obtain ⟨-, l, lst, hl, -⟩ := hlp ρ j' p h1 h2
    exact hin _ _ hl
  · intro i j
    exact hin _ _ (csr.hT i j)

/-- One direction of the congruence: two memories agreeing with `μ` on the region. -/
theorem sr2scl_recOK_imp (c : Sr2Tup numR numJ w nP) (μ ν1 ν2 : ℕ → ℤ) (H TUP TEND : ℕ)
    (hat : ∀ μ'' : ℕ → ℤ, (∀ a, TUP ≤ a → a < TEND → μ'' a = μ a) → Sr2TupAt μ'' H c)
    (hH : TUP ≤ H) (hH' : H + 16 ≤ TEND)
    (h1 : ∀ a, TUP ≤ a → a < TEND → ν1 a = μ a) (h2 : ∀ a, TUP ≤ a → a < TEND → ν2 a = μ a)
    (w' : ℕ) (r : ℕ × ℕ × ℕ × ℕ) :
    sr2scRecOK ν1 H c.cR c.cJ w' r → sr2scRecOK ν2 H c.cR c.cJ w' r := by
  obtain ⟨T_TAB, E_OFF, E_I, E_D, L_OFF, L_VAL, eOff, lOff, eI, eD, h4, h5, h6, h7, h8, h9, hE,
    hEP, hL, hLV, hT⟩ := sr2scl_reg c μ H TUP TEND hat
  have g1 : ∀ a, TUP ≤ a ∧ a < TEND → ν1 a = μ a := fun a h => h1 a h.1 h.2
  have g2 : ∀ a, TUP ≤ a ∧ a < TEND → ν2 a = μ a := fun a h => h2 a h.1 h.2
  have e12 : ∀ a, TUP ≤ a ∧ a < TEND → ν2 a = ν1 a := fun a h => (g2 a h).trans (g1 a h).symm
  have hh : ∀ k < 16, TUP ≤ H + k ∧ H + k < TEND := fun k hk => ⟨by omega, by omega⟩
  rintro ⟨ha, hb, hc1, hc2, hc3, hc4, hg⟩
  have x4 : ν1 (H + 4) = T_TAB := (g1 _ (hh 4 (by norm_num))).trans h4
  have x5 : ν1 (H + 5) = E_OFF := (g1 _ (hh 5 (by norm_num))).trans h5
  have x6 : ν1 (H + 6) = E_I := (g1 _ (hh 6 (by norm_num))).trans h6
  have x7 : ν1 (H + 7) = E_D := (g1 _ (hh 7 (by norm_num))).trans h7
  have x8 : ν1 (H + 8) = L_OFF := (g1 _ (hh 8 (by norm_num))).trans h8
  have x9 : ν1 (H + 9) = L_VAL := (g1 _ (hh 9 (by norm_num))).trans h9
  rw [x5] at hc1 hc2
  rw [x8] at hc3 hc4
  rw [x4, x6, x7, x9] at hg
  simp only [Int.toNat_natCast] at hc1 hc2 hc3 hc4 hg
  unfold sr2scRecOK
  rw [e12 _ (hh 4 (by norm_num)), e12 _ (hh 5 (by norm_num)), e12 _ (hh 6 (by norm_num)),
    e12 _ (hh 7 (by norm_num)), e12 _ (hh 8 (by norm_num)), e12 _ (hh 9 (by norm_num)), x4, x5, x6,
    x7, x8, x9]
  simp only [Int.toNat_natCast]
  have hidx : r.1 * c.cJ + r.2.2.1 + 1 ≤ c.cR * c.cJ := by
    have : (r.1 + 1) * c.cJ ≤ c.cR * c.cJ := Nat.mul_le_mul_right _ ha
    nlinarith
  have hE0 := hE r.1 ha.le
  have hE1 := hE (r.1 + 1) ha
  have hL0 := hL (r.1 * c.cJ + r.2.2.1) (by omega)
  have hL1 := hL (r.1 * c.cJ + r.2.2.1 + 1) hidx
  simp only [← add_assoc] at hE1 hL0 hL1
  rw [g1 _ hE0.1, hE0.2.1] at hc1
  rw [g1 _ hE1.1, hE1.2.1] at hc2
  rw [g1 _ hL0.1, hL0.2] at hc3
  rw [g1 _ hL1.1, hL1.2] at hc4
  rw [e12 _ hE0.1, e12 _ hE1.1, e12 _ hL0.1, e12 _ hL1.1, g1 _ hE0.1, g1 _ hE1.1, hE0.2.1,
    hE1.2.1, g1 _ hL0.1, g1 _ hL1.1, hL0.2, hL1.2]
  refine ⟨ha, hb, hc1, hc2, hc3, hc4, ?_⟩
  have hp : r.2.1 < eOff c.cR := by
    have := hE1.2.2
    omega
  have hEP0 := hEP r.2.1 hp
  have hLV0 := hLV ⟨r.1, ha⟩ ⟨r.2.2.1, hb⟩ r.2.2.2 (by simp only; omega) (by simp only; omega)
  have hT0 := hT (eI r.2.1) ⟨r.2.2.1, hb⟩
  rw [g1 _ hEP0.1, g1 _ hEP0.2.1, hEP0.2.2.1, g1 _ hLV0] at hg
  simp only [Int.toNat_natCast] at hg
  rw [g1 _ hT0] at hg
  rw [e12 _ hEP0.1, e12 _ hEP0.2.1, e12 _ hLV0, g1 _ hEP0.1, g1 _ hEP0.2.1, hEP0.2.2.1,
    g1 _ hLV0]
  simp only [Int.toNat_natCast]
  rw [e12 _ hT0, g1 _ hT0]
  exact hg

theorem sr2sc_recOK_congr_done : stub_pi% @sr2sc_recOK_congr.stmt := by
  intro numR numJ w nP c μ μ' H TUP TEND hat hH hH' hag w' r
  exact ⟨sr2scl_recOK_imp c μ μ' μ H TUP TEND hat hH hH' hag (fun _ _ _ => rfl) w' r,
    sr2scl_recOK_imp c μ μ μ' H TUP TEND hat hH hH' (fun _ _ _ => rfl) hag w' r⟩

/-- `a n + b = a' n + b'` with `b, b' < n` gives `a = a'` and `b = b'`. -/
theorem sr2scl_divmod_inj {n a b a' b' : ℕ} (hb : b < n) (hb' : b' < n)
    (h : a * n + b = a' * n + b') : a = a' ∧ b = b' := by
  rcases lt_trichotomy a a' with hlt | heq | hgt
  · have : (a + 1) * n ≤ a' * n := Nat.mul_le_mul_right _ hlt
    nlinarith
  · subst heq; omega
  · have : (a' + 1) * n ≤ a * n := Nat.mul_le_mul_right _ hgt
    nlinarith

theorem sr2sc_recs_le_region_done : stub_pi% @sr2sc_recs_le_region.stmt := by
  intro numR numJ w nP c μ H TUP TEND hat hH hH' w' recs hnd hrec
  classical
  obtain ⟨T_TAB, E_OFF, E_I, E_D, L_OFF, L_VAL, eOff, lOff, eI, eD, h4, h5, h6, h7, h8, h9, hE,
    hEP, hL, hLV, hT⟩ := sr2scl_reg c μ H TUP TEND hat
  have hfacts : ∀ r ∈ recs, r.1 < c.cR ∧ r.2.2.1 < c.cJ ∧ r.2.1 < eOff c.cR ∧
      lOff (r.1 * c.cJ + r.2.2.1) ≤ r.2.2.2 ∧ r.2.2.2 < lOff (r.1 * c.cJ + r.2.2.1 + 1) := by
    intro r hr
    obtain ⟨ha, hb, -, hc2, hc3, hc4, -⟩ := hrec r hr
    rw [h5] at hc2
    rw [h8] at hc3 hc4
    simp only [Int.toNat_natCast] at hc2 hc3 hc4
    have hidx : r.1 * c.cJ + r.2.2.1 + 1 ≤ c.cR * c.cJ := by
      have : (r.1 + 1) * c.cJ ≤ c.cR * c.cJ := Nat.mul_le_mul_right _ ha
      nlinarith
    have hE1 := hE (r.1 + 1) ha
    have hL0 := hL (r.1 * c.cJ + r.2.2.1) (by omega)
    have hL1 := hL (r.1 * c.cJ + r.2.2.1 + 1) hidx
    simp only [← add_assoc] at hE1 hL0 hL1
    rw [hE1.2.1] at hc2
    rw [hL0.2] at hc3
    rw [hL1.2] at hc4
    refine ⟨ha, hb, ?_, by exact_mod_cast hc3, by exact_mod_cast hc4⟩
    have := hE1.2.2
    omega
  let f : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun r =>
    (L_OFF + (r.1 * c.cJ + r.2.2.1), E_I + r.2.1, L_VAL + r.2.2.2)
  let I := Finset.Ico TUP TEND
  have hmaps : ∀ r ∈ recs.toFinset, f r ∈ I ×ˢ I ×ˢ I := by
    intro r hr
    rw [List.mem_toFinset] at hr
    obtain ⟨ha, hb, hp, hl1, hl2⟩ := hfacts r hr
    have hidx : r.1 * c.cJ + r.2.2.1 + 1 ≤ c.cR * c.cJ := by
      have : (r.1 + 1) * c.cJ ≤ c.cR * c.cJ := Nat.mul_le_mul_right _ ha
      nlinarith
    have x1 := (hL (r.1 * c.cJ + r.2.2.1) (by omega)).1
    have x2 := (hEP r.2.1 hp).1
    have x3 := hLV ⟨r.1, ha⟩ ⟨r.2.2.1, hb⟩ r.2.2.2 hl1 hl2
    simp only [Finset.mem_product, Finset.mem_Ico, I, f]
    exact ⟨x1, x2, x3⟩
  have hinj : Set.InjOn f recs.toFinset := by
    intro r hr r' hr' he
    simp only [Finset.mem_coe, List.mem_toFinset] at hr hr'
    obtain ⟨ha, hb, -⟩ := hfacts r hr
    obtain ⟨ha', hb', -⟩ := hfacts r' hr'
    simp only [f, Prod.mk.injEq] at he
    obtain ⟨e1, e2, e3⟩ := he
    obtain ⟨q1, q2⟩ := sr2scl_divmod_inj (a := r.1) (a' := r'.1) hb hb' (by omega)
    obtain ⟨r1, r2, r3, r4⟩ := r
    obtain ⟨s1, s2, s3, s4⟩ := r'
    simp only at q1 q2 e2 e3 ⊢
    simp only [Prod.mk.injEq]
    omega
  calc recs.length = recs.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (I ×ˢ I ×ˢ I).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = (TEND - TUP) ^ 3 := by
      simp only [Finset.card_product, I, Nat.card_Ico]
      ring

/-- `reduceMod` of `x` is the cast of `x.val`. -/
theorem sr2scl_reduceMod_eq {w' w : ℕ} (hw : w' ≤ w) (x : ZMod (2 ^ w)) :
    reduceMod hw x = (x.val : ZMod (2 ^ w')) := by
  have hx : x = (x.val : ZMod (2 ^ w)) := (ZMod.natCast_zmod_val x).symm
  conv_lhs => rw [hx]
  exact map_natCast (reduceMod hw) x.val

theorem sr2sc_recs_le_redI_done : stub_pi% @sr2sc_recs_le_redI.stmt := by
  intro numR numJ w nP c μ H TUP TEND hat hne w' hw recs hnd hrec
  classical
  rcases Nat.eq_zero_or_pos recs.length with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨r0, hr0⟩ : ∃ r0, r0 ∈ recs := List.exists_mem_of_length_pos hpos
  obtain ⟨hR0, hJ0, -⟩ := (hrec r0).1 hr0
  obtain ⟨csr, EP_OFF, EP, LP_OFF, LP, SIG, epOff, lpOff, -, -, -, -, h4, h5, h6, h7, h8, h9,
    -, -, -, -, -, -, -, -, -, -, hlp⟩ := hat μ (fun _ _ _ => rfl)
  have hmono : ∀ v k, v + k ≤ c.cR → csr.eOff v ≤ csr.eOff (v + k) := by
    intro v k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro h
      exact (ih (by omega)).trans (csr.heOff_mono _ (by omega))
  -- the facts of a record
  have hfacts : ∀ r ∈ recs, ∃ (ha : r.1 < c.cR) (hb : r.2.2.1 < c.cJ) (l : ZMod (2 ^ w)),
      csr.eOff r.1 ≤ r.2.1 ∧ r.2.1 < csr.eOff (r.1 + 1) ∧
      csr.lOff (r.1 * c.cJ + r.2.2.1) ≤ r.2.2.2 ∧ r.2.2.2 < csr.lOff (r.1 * c.cJ + r.2.2.1 + 1) ∧
      μ (csr.L_VAL + r.2.2.2) = (l.val : ℤ) ∧
      ((2 ^ w' : ℕ) : ℤ) ∣ ((csr.eD r.2.1).val : ℤ) + (l.val : ℤ) -
        ((c.ti.T (csr.eI r.2.1) ⟨r.2.2.1, hb⟩).val : ℤ) := by
    intro r hr
    obtain ⟨ha, hb, hc1, hc2, hc3, hc4, hg⟩ := (hrec r).1 hr
    have hidx : r.1 * c.cJ + r.2.2.1 + 1 ≤ c.cR * c.cJ := by
      have : (r.1 + 1) * c.cJ ≤ c.cR * c.cJ := Nat.mul_le_mul_right _ ha
      nlinarith
    rw [h5] at hc1 hc2
    rw [h8] at hc3 hc4
    rw [h4, h6, h7, h9] at hg
    simp only [Int.toNat_natCast] at hc1 hc2 hc3 hc4 hg
    rw [csr.heOff_mem r.1 ha.le] at hc1
    have q2 := csr.heOff_mem (r.1 + 1) ha
    have q3 := csr.hlOff_mem (r.1 * c.cJ + r.2.2.1) (by omega)
    have q4 := csr.hlOff_mem _ hidx
    simp only [← add_assoc] at q2 q3 q4
    rw [q2] at hc2
    rw [q3] at hc3
    rw [q4] at hc4
    have hc1' : csr.eOff r.1 ≤ r.2.1 := by exact_mod_cast hc1
    have hc2' : r.2.1 < csr.eOff (r.1 + 1) := by exact_mod_cast hc2
    have hc3' : csr.lOff (r.1 * c.cJ + r.2.2.1) ≤ r.2.2.2 := by exact_mod_cast hc3
    have hc4' : r.2.2.2 < csr.lOff (r.1 * c.cJ + r.2.2.1 + 1) := by exact_mod_cast hc4
    obtain ⟨-, l, lst, hl, -⟩ := hlp ⟨r.1, ha⟩ ⟨r.2.2.1, hb⟩ r.2.2.2 hc3' hc4'
    have hp : r.2.1 < csr.eOff c.cR := by
      have := hmono (r.1 + 1) (c.cR - (r.1 + 1)) (by omega)
      rw [Nat.add_sub_cancel' ha] at this
      omega
    obtain ⟨hEI, hED⟩ := csr.he_mem r.2.1 hp
    rw [hEI, hED, hl] at hg
    simp only [Int.toNat_natCast] at hg
    have hT := csr.hT (csr.eI r.2.1) ⟨r.2.2.1, hb⟩
    simp only at hT
    rw [hT] at hg
    exact ⟨ha, hb, l, hc1', hc2', hc3', hc4', hl, hg⟩
  -- the map to solutions
  let f : ℕ × ℕ × ℕ × ℕ → SrSol c.cR c.cI c.cJ w := fun r =>
    ⟨⟨r.1 % c.cR, Nat.mod_lt _ (by omega)⟩, csr.eI r.2.1, csr.eD r.2.1,
      ⟨r.2.2.1 % c.cJ, Nat.mod_lt _ (by omega)⟩,
      (((μ (csr.L_VAL + r.2.2.2)).toNat : ℕ) : ZMod (2 ^ w))⟩
  set S := Finset.univ.filter (fun s : SrSol c.cR c.cI c.cJ w =>
      s.d ∈ c.ti.E s.v s.i ∧ s.l ∈ c.ti.L s.v s.j ∧
      reduceMod hw s.d + reduceMod hw s.l = reduceMod hw (c.ti.T s.i s.j)) with hS
  have hfr : ∀ r ∈ recs, ∃ (ha : r.1 < c.cR) (hb : r.2.2.1 < c.cJ) (l : ZMod (2 ^ w)),
      f r = ⟨⟨r.1, ha⟩, csr.eI r.2.1, csr.eD r.2.1, ⟨r.2.2.1, hb⟩, l⟩ ∧
      csr.eOff r.1 ≤ r.2.1 ∧ r.2.1 < csr.eOff (r.1 + 1) ∧
      csr.lOff (r.1 * c.cJ + r.2.2.1) ≤ r.2.2.2 ∧ r.2.2.2 < csr.lOff (r.1 * c.cJ + r.2.2.1 + 1) ∧
      μ (csr.L_VAL + r.2.2.2) = (l.val : ℤ) ∧
      ((2 ^ w' : ℕ) : ℤ) ∣ ((csr.eD r.2.1).val : ℤ) + (l.val : ℤ) -
        ((c.ti.T (csr.eI r.2.1) ⟨r.2.2.1, hb⟩).val : ℤ) := by
    intro r hr
    obtain ⟨ha, hb, l, x1, x2, x3, x4, x5, x6⟩ := hfacts r hr
    refine ⟨ha, hb, l, ?_, x1, x2, x3, x4, x5, x6⟩
    simp only [f, x5, Int.toNat_natCast, ZMod.natCast_zmod_val, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb]
  have hmaps : ∀ r ∈ recs.toFinset, f r ∈ S := by
    intro r hr
    rw [List.mem_toFinset] at hr
    obtain ⟨ha, hb, l, hfe, x1, x2, x3, x4, x5, x6⟩ := hfr r hr
    rw [hfe, hS, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, csr.he_sound ⟨r.1, ha⟩ r.2.1 x1 x2,
      (csr.hl_mem_iff ⟨r.1, ha⟩ ⟨r.2.2.1, hb⟩ l).2 ⟨r.2.2.2, x3, x4, x5⟩, ?_⟩
    simp only
    rw [sr2scl_reduceMod_eq, sr2scl_reduceMod_eq, sr2scl_reduceMod_eq]
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ w')).2 (by exact_mod_cast x6)
    push_cast at hz
    linear_combination hz
  have hinj : Set.InjOn f recs.toFinset := by
    intro r hr r' hr' he
    simp only [Finset.mem_coe, List.mem_toFinset] at hr hr'
    obtain ⟨ha, hb, l, hfe, x1, x2, x3, x4, x5, -⟩ := hfr r hr
    obtain ⟨ha', hb', l', hfe', y1, y2, y3, y4, y5, -⟩ := hfr r' hr'
    rw [hfe, hfe'] at he
    simp only [SrSol.mk.injEq, Fin.mk.injEq] at he
    obtain ⟨e1, e2, e3, e4, e5⟩ := he
    obtain ⟨r1, r2, r3, r4⟩ := r
    obtain ⟨s1, s2, s3, s4⟩ := r'
    simp only at e1 e2 e3 e4 e5 x1 x2 x3 x4 x5 y1 y2 y3 y4 y5 ha hb ha' hb' ⊢
    subst e1 e4 e5
    have hp : r2 = s2 := csr.he_nodup ⟨r1, ha⟩ r2 s2 x1 x2 y1 y2 e2 e3
    have hq : r4 = s4 := by
      rcases lt_trichotomy r4 s4 with h | h | h
      · have := csr.hl_sorted ⟨r1, ha⟩ ⟨r3, hb⟩ r4 s4 x3 h y4
        rw [x5, y5] at this
        exact absurd this (lt_irrefl _)
      · exact h
      · have := csr.hl_sorted ⟨r1, ha⟩ ⟨r3, hb⟩ s4 r4 y3 h x4
        rw [x5, y5] at this
        exact absurd this (lt_irrefl _)
    subst hp hq
    rfl
  have hcard : recs.length ≤ S.card :=
    (List.toFinset_card_of_nodup hnd).symm.le.trans (Finset.card_le_card_of_injOn f hmaps hinj)
  refine hcard.trans ?_
  unfold Sr2Tup.redI
  rw [← hS, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun s hs => ?_
  rw [hS, Finset.mem_filter] at hs
  obtain ⟨-, hd, hl, -⟩ := hs
  have e1 := (hne.1 s.v s.i s.d hd).card_pos
  have e2 := (hne.2 s.v s.j s.l hl).card_pos
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero e1.ne' e2.ne')

end Lem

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
# S2a expansion, part 4: debit totals (`ModSr2StepCorrExpAlg`)

The total that the debits of one record put on a bucket word: on `+1` the number of donor entries
whose code is `a + 1` against every read entry of position `p`, on `+2` the sum of their names,
nothing on `+0`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2xTot_flatMap {α : Type*} (l : List α) (f : α → List (ℕ × ℤ)) (a : ℕ) :
    sr2xTot (l.flatMap f) a = (l.map fun x => sr2xTot (f x) a).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, sr2xTot_append, ih]

theorem sr2x_sum_ite_filter {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P]
    (f : α → ℤ) : (l.map fun x => if P x then f x else 0).sum = ((l.filter P).map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : P x
    · simp [h, ih, List.filter_cons]
    · simp [h, ih, List.filter_cons]

/-- Count of a record at `(p, a)`. -/
def sr2xCnt (elst dl : List (ℕ × ℕ)) (cd : ℕ → ℕ → ℕ) (p a : ℕ) : ℤ :=
  (elst.map fun e => if e.1 = p then ((dl.filter fun q => cd q.2 e.2 = a + 1).length : ℤ)
    else 0).sum

/-- Name sum of a record at `(p, a)`. -/
def sr2xSum (elst dl : List (ℕ × ℕ)) (cd : ℕ → ℕ → ℕ) (p a : ℕ) : ℤ :=
  (elst.map fun e => if e.1 = p then
    (((dl.filter fun q => cd q.2 e.2 = a + 1).map fun q => (q.1 : ℤ)).sum) else 0).sum

theorem sr2xTot_one (base j code addr : ℕ) :
    sr2xTot (sr2xOne base j code) addr =
      (if code ≠ 0 ∧ base + 3 * (code - 1) + 1 = addr then 1 else 0) +
        (if code ≠ 0 ∧ base + 3 * (code - 1) + 2 = addr then (j : ℤ) else 0) := by
  unfold sr2xOne
  by_cases h : code = 0
  · simp [h]
  · simp [h, sr2xTot_cons]

theorem sr2xTot_Md {BUCKETS nP nReads : ℕ} {elst dl : List (ℕ × ℕ)} {cd : ℕ → ℕ → ℕ}
    (hp : ∀ e ∈ elst, e.1 < nReads) (ha : ∀ e ∈ elst, ∀ q ∈ dl, cd q.2 e.2 ≤ nP)
    {p a : ℕ} (hpn : p < nReads) (han : a < nP) :
    sr2xTot (sr2xMd BUCKETS nP elst dl cd) (BUCKETS + 3 * (p * nP + a)) = 0 ∧
    sr2xTot (sr2xMd BUCKETS nP elst dl cd) (BUCKETS + 3 * (p * nP + a) + 1) =
      sr2xCnt elst dl cd p a ∧
    sr2xTot (sr2xMd BUCKETS nP elst dl cd) (BUCKETS + 3 * (p * nP + a) + 2) =
      sr2xSum elst dl cd p a := by
  unfold sr2xMd sr2xCnt sr2xSum
  simp only [sr2xTot_flatMap, sr2xIn, sr2xL, List.map_map]
  refine ⟨?_, ?_, ?_⟩
  · apply List.sum_eq_zero
    intro z hz
    simp only [List.mem_map] at hz
    obtain ⟨e, he, rfl⟩ := hz
    apply List.sum_eq_zero
    intro z hz
    simp only [List.mem_map, Function.comp] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    rw [sr2xTot_one]
    have h1 : ¬ (cd q.2 e.2 ≠ 0 ∧ BUCKETS + 3 * (e.1 * nP) + 3 * (cd q.2 e.2 - 1) + 1 =
        BUCKETS + 3 * (p * nP + a)) := by omega
    have h2 : ¬ (cd q.2 e.2 ≠ 0 ∧ BUCKETS + 3 * (e.1 * nP) + 3 * (cd q.2 e.2 - 1) + 2 =
        BUCKETS + 3 * (p * nP + a)) := by omega
    simp only [h1, h2, if_false, add_zero]
  · congr 1
    apply List.map_congr_left
    intro e he
    have key : ∀ q ∈ dl, sr2xTot (sr2xOne (BUCKETS + 3 * (e.1 * nP)) q.1 (cd q.2 e.2))
        (BUCKETS + 3 * (p * nP + a) + 1) =
        if e.1 = p ∧ cd q.2 e.2 = a + 1 then 1 else 0 := by
      intro q hq
      rw [sr2xTot_one]
      have h2 : ¬ (cd q.2 e.2 ≠ 0 ∧ BUCKETS + 3 * (e.1 * nP) + 3 * (cd q.2 e.2 - 1) + 2 =
          BUCKETS + 3 * (p * nP + a) + 1) := by omega
      have hiff : (cd q.2 e.2 ≠ 0 ∧ BUCKETS + 3 * (e.1 * nP) + 3 * (cd q.2 e.2 - 1) + 1 =
          BUCKETS + 3 * (p * nP + a) + 1) ↔ (e.1 = p ∧ cd q.2 e.2 = a + 1) := by
        have hc := ha e he q hq
        constructor
        · rintro ⟨h0, h⟩
          have h' : e.1 * nP + (cd q.2 e.2 - 1) = p * nP + a := by omega
          have := sr2scl_divmod_inj (by omega) han h'
          omega
        · rintro ⟨rfl, h⟩
          omega
      rw [if_neg h2, add_zero]
      exact if_congr hiff rfl rfl
    refine (congrArg List.sum (List.map_congr_left (g := fun q =>
      if e.1 = p ∧ cd q.2 e.2 = a + 1 then (1 : ℤ) else 0) fun q hq => key q hq)).trans ?_
    by_cases hep : e.1 = p
    · simp only [hep, true_and, if_true]
      rw [sr2x_sum_ite_filter]
      simp
    · simp [hep]
  · congr 1
    apply List.map_congr_left
    intro e he
    have key : ∀ q ∈ dl, sr2xTot (sr2xOne (BUCKETS + 3 * (e.1 * nP)) q.1 (cd q.2 e.2))
        (BUCKETS + 3 * (p * nP + a) + 2) =
        if e.1 = p ∧ cd q.2 e.2 = a + 1 then (q.1 : ℤ) else 0 := by
      intro q hq
      rw [sr2xTot_one]
      have h1 : ¬ (cd q.2 e.2 ≠ 0 ∧ BUCKETS + 3 * (e.1 * nP) + 3 * (cd q.2 e.2 - 1) + 1 =
          BUCKETS + 3 * (p * nP + a) + 2) := by omega
      have hiff : (cd q.2 e.2 ≠ 0 ∧ BUCKETS + 3 * (e.1 * nP) + 3 * (cd q.2 e.2 - 1) + 2 =
          BUCKETS + 3 * (p * nP + a) + 2) ↔ (e.1 = p ∧ cd q.2 e.2 = a + 1) := by
        have hc := ha e he q hq
        constructor
        · rintro ⟨h0, h⟩
          have h' : e.1 * nP + (cd q.2 e.2 - 1) = p * nP + a := by omega
          have := sr2scl_divmod_inj (by omega) han h'
          omega
        · rintro ⟨rfl, h⟩
          omega
      rw [if_neg h1, zero_add]
      exact if_congr hiff rfl rfl
    refine (congrArg List.sum (List.map_congr_left (g := fun q =>
      if e.1 = p ∧ cd q.2 e.2 = a + 1 then (q.1 : ℤ) else 0) fun q hq => key q hq)).trans ?_
    by_cases hep : e.1 = p
    · simp only [hep, true_and, if_true]
      rw [sr2x_sum_ite_filter]
    · simp [hep]

end APSPResearch.Modular.SharedRows

namespace APSPResearch.Modular.SharedRows

open Light

/-- Pool code of a receiving pool. -/
def sr2xCode {nP : ℕ} (o : Option (Fin nP)) : ℕ := o.elim 0 fun a => a.val + 1

theorem sr2xCode_eq_iff {nP : ℕ} (o : Option (Fin nP)) (a : Fin nP) :
    sr2xCode o = a.val + 1 ↔ o = some a := by
  cases o with
  | none => simp [sr2xCode]
  | some b => simp [sr2xCode, Fin.ext_iff]

theorem sr2xCode_le {nP : ℕ} (o : Option (Fin nP)) : sr2xCode o ≤ nP := by
  cases o with
  | none => simp [sr2xCode]
  | some b => simp only [sr2xCode, Option.elim_some]; omega

/-- Donor entries of a pool, counted on the list. -/
theorem sr2x_filter_count {D : Type*} [DecidableEq D] {nP : ℕ} (lst : List (D × ℕ))
    (Lp : Finset D) (hnd : (lst.map Prod.fst).Nodup) (hset : (lst.map Prod.fst).toFinset = Lp)
    (rp : D → Option (Fin nP)) (val : D → ℕ) (cd : ℕ → ℕ → ℕ) (g : ℕ) (a : Fin nP)
    (hcd : ∀ q ∈ lst, cd q.2 g = sr2xCode (rp q.1)) :
    (((lst.map fun q => (val q.1, q.2)).filter fun q => cd q.2 g = a.val + 1).length : ℤ) =
      ((Lp.filter fun x => rp x = some a).card : ℤ) ∧
    (((lst.map fun q => (val q.1, q.2)).filter fun q => cd q.2 g = a.val + 1).map
      fun q => (q.1 : ℤ)).sum = ∑ x ∈ Lp.filter (fun x => rp x = some a), (val x : ℤ) := by
  classical
  have hQ : lst.filter (fun q => decide (cd q.2 g = a.val + 1)) =
      lst.filter (fun q => decide (rp q.1 = some a)) := by
    apply List.filter_congr
    intro q hq
    have := sr2xCode_eq_iff (rp q.1) a
    rw [hcd q hq]
    exact decide_eq_decide.2 this
  have hfm : (lst.map fun q => (val q.1, q.2)).filter (fun q => decide (cd q.2 g = a.val + 1)) =
      (lst.filter (fun q => decide (rp q.1 = some a))).map fun q => (val q.1, q.2) := by
    rw [List.filter_map, ← hQ]
    rfl
  have hfst : (lst.map Prod.fst).filter (fun x => decide (rp x = some a)) =
      (lst.filter (fun q => decide (rp q.1 = some a))).map Prod.fst := by
    rw [List.filter_map]
    rfl
  have hnd' : ((lst.map Prod.fst).filter (fun x => decide (rp x = some a))).Nodup := hnd.filter _
  have hfs : ((lst.map Prod.fst).filter (fun x => decide (rp x = some a))).toFinset =
      Lp.filter (fun x => rp x = some a) := by
    rw [List.toFinset_filter, hset]
    simp only [decide_eq_true_eq]
  constructor
  · rw [hfm, List.length_map, ← List.length_map (f := Prod.fst), ← hfst,
      ← List.toFinset_card_of_nodup hnd', hfs]
  · rw [hfm, List.map_map, ← hfs, List.sum_toFinset _ hnd', hfst, List.map_map]
    rfl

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
# S2a per-tuple math: the call order (`ModSr2StepCorrLemOrd`)

`sr2sc_redI_order_le_done : type_of% @sr2sc_redI_order_le`. With `dyK = ⌊log₂N · K.w⌋` and
`w' = min w (dyK + 4)`:
* if `w − 1 ≤ dyK + 4` then `w − 1 ≤ w'` and `redI(w') ≤ redI(w − 1) ≤ phase_c`;
* otherwise `dyK + 6 ≤ w ≤ dyS + 5` (`Sr2TightOrd`), so `K.w ≠ S.w`, the route gives
  `B = b + Σuσ ≤ K.w ≤ S.w < 1/3` (`Sr2StateInv.w_lt`), and
  `2^{dyK} N^{−B} ≥ 2^{−(K.w+1)} ≥ 1/4` (`srExpSizeExact_ge_rpow`; trivially `≥ 1` if `K.w < 0`),
  so `redI(dyK + 4) ≤ redI(dyK) ≤ 4 · 2^{dyK} N^{−B} redI(dyK) ≤ 4 · phase_c`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- `2^{dy} N^{−B} ≥ 1/4` when `dy = ⌊log₂ N · kw⌋`, `B ≤ kw ≤ 1`. -/
theorem sr2sclo_quarter {N : ℕ} (hN : 1 ≤ N) {kw B : ℚ} (hB : B ≤ kw) (hk : kw ≤ 1) :
    (1 : ℝ) ≤ 4 * (((2 ^ srDyadicExpExact (Nat.log2 N) kw : ℕ) : ℝ) *
      (N : ℝ) ^ (-((B : ℚ) : ℝ))) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hBr : ((B : ℚ) : ℝ) ≤ ((kw : ℚ) : ℝ) := by exact_mod_cast hB
  have hNB : (N : ℝ) ^ (-((kw : ℚ) : ℝ)) ≤ (N : ℝ) ^ (-((B : ℚ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hpow1 : (1 : ℝ) ≤ ((2 ^ srDyadicExpExact (Nat.log2 N) kw : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_two_pow
  rcases lt_or_ge kw 0 with hneg | hnn
  · have hkr : ((kw : ℚ) : ℝ) < 0 := by exact_mod_cast hneg
    have : (1 : ℝ) ≤ (N : ℝ) ^ (-((B : ℚ) : ℝ)) := Real.one_le_rpow hN1 (by linarith)
    nlinarith
  · have hge := srExpSizeExact_ge_rpow hN hnn
    have hsz : (srExpSizeExact N kw : ℝ) = ((2 ^ srDyadicExpExact (Nat.log2 N) kw : ℕ) : ℝ) := rfl
    rw [hsz] at hge
    have hkr : ((kw : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hk
    have h2 : (2 : ℝ) ^ (((kw : ℚ) : ℝ) + 1) ≤ 4 := by
      calc (2 : ℝ) ^ (((kw : ℚ) : ℝ) + 1) ≤ (2 : ℝ) ^ ((2 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
        _ = 4 := by rw [Real.rpow_natCast]; norm_num
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (((kw : ℚ) : ℝ) + 1) := by positivity
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hcancel : (N : ℝ) ^ ((kw : ℚ) : ℝ) * (N : ℝ) ^ (-((kw : ℚ) : ℝ)) = 1 := by
      rw [← Real.rpow_add hNpos]; simp
    have hNBpos : (0 : ℝ) ≤ (N : ℝ) ^ (-((kw : ℚ) : ℝ)) := by positivity
    have step : 1 / (2 : ℝ) ^ (((kw : ℚ) : ℝ) + 1) ≤
        ((2 ^ srDyadicExpExact (Nat.log2 N) kw : ℕ) : ℝ) * (N : ℝ) ^ (-((B : ℚ) : ℝ)) := by
      calc 1 / (2 : ℝ) ^ (((kw : ℚ) : ℝ) + 1)
          = (1 / (2 : ℝ) ^ (((kw : ℚ) : ℝ) + 1)) * (N : ℝ) ^ ((kw : ℚ) : ℝ) *
              (N : ℝ) ^ (-((kw : ℚ) : ℝ)) := by rw [mul_assoc, hcancel, mul_one]
        _ ≤ ((2 ^ srDyadicExpExact (Nat.log2 N) kw : ℕ) : ℝ) * (N : ℝ) ^ (-((kw : ℚ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hge hNBpos
        _ ≤ ((2 ^ srDyadicExpExact (Nat.log2 N) kw : ℕ) : ℝ) * (N : ℝ) ^ (-((B : ℚ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hNB (by positivity)
    have h14 : (1 : ℝ) / 4 ≤ 1 / (2 : ℝ) ^ (((kw : ℚ) : ℝ) + 1) :=
      one_div_le_one_div_of_le h2pos h2
    linarith

theorem sr2sc_redI_order_le_done : stub_pi% @sr2sc_redI_order_le.stmt := by
  intro S L b n kids route hset hroute N hN es η hdom numR numJ w nP hord c hpre
  have hN1 : 1 ≤ N := by omega
  set kw := sr2stWc kids route c.pop N es c.sig with hkw
  set dyK := srDyadicExpExact (Nat.log2 N) kw with hdyK
  have hterm_nn : ∀ x ∈ (List.range (L.na c.pop)).map (fun α =>
      ((2 ^ (min w dyK) : ℕ) : ℝ) *
        (N : ℝ) ^ (-((b c.pop α (es.map (srExchRate N)) + L.usig N c.pop α c.sig : ℚ) : ℝ)) *
        (c.redI (min w dyK) (Nat.min_le_left _ _) : ℝ)), 0 ≤ x := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨α, -, rfl⟩ := hx
    positivity
  have hph : sr2scPh L b (sr2stWc kids route) N es c =
      (c.redI (w - 1) (Nat.sub_le _ _) : ℝ) + ((List.range (L.na c.pop)).map (fun α =>
        ((2 ^ (min w dyK) : ℕ) : ℝ) *
          (N : ℝ) ^ (-((b c.pop α (es.map (srExchRate N)) + L.usig N c.pop α c.sig : ℚ) : ℝ)) *
          (c.redI (min w dyK) (Nat.min_le_left _ _) : ℝ))).sum := rfl
  rw [hph]
  have hsum_nn := List.sum_nonneg hterm_nn
  have hred_nn : (0 : ℝ) ≤ (c.redI (w - 1) (Nat.sub_le _ _) : ℝ) := Nat.cast_nonneg _
  by_cases hcase : w - 1 ≤ dyK + 4
  · have h12 : w - 1 ≤ min w (dyK + 4) := le_min (Nat.sub_le _ _) hcase
    have ha := sr2sc_redI_anti c h12 (Nat.min_le_left _ _)
    have ha' : (c.redI (min w (dyK + 4)) (Nat.min_le_left _ _) : ℝ) ≤
        (c.redI (w - 1) (Nat.sub_le _ _) : ℝ) := by exact_mod_cast ha
    linarith
  · replace hcase : dyK + 4 < w - 1 := by omega
    -- the parent's dyadic order
    set dyS := srDyadicExpExact (Nat.log2 N) (S.w (es.map (srExchRate N))) with hdyS
    have hw5 : w ≤ dyS + 5 := by
      have h32 := hord.2
      have e : 32 * srExpSizeExact N (S.w (es.map (srExchRate N))) = 2 ^ (dyS + 5) := by
        rw [pow_add]; simp only [srExpSizeExact, ← hdyS]; ring
      rw [e] at h32
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h32
    have hne : kw ≠ S.w (es.map (srExchRate N)) := by
      intro heq
      have : dyK = dyS := by rw [hdyK, hdyS, heq]
      omega
    -- the route
    have hR := hroute N es c.sig c.pop hdom hpre.pop_lt hpre.sig_len hpre.child_R hpre.child_G
    obtain ⟨-, -, hKS, -, α, hα, -, hor⟩ := hR
    have hBk : b c.pop α (es.map (srExchRate N)) + L.usig N c.pop α c.sig ≤ kw := by
      rcases hor with h | h
      · exact absurd h hne
      · exact h
    have hKS' : kw ≤ S.w (es.map (srExchRate N)) := hKS
    obtain ⟨parent, t, -, hinv⟩ := hset _ hdom
    have hwlt := hinv.w_lt
    have hk1 : kw ≤ 1 := by
      have : (0 : ℚ) ≤ sr2LSlack := by sr2_slack
      linarith
    have hq := sr2sclo_quarter hN1 hBk hk1
    have hmin : min w dyK = dyK := min_eq_right (by omega)
    have hmin4 : min w (dyK + 4) = dyK + 4 := min_eq_right (by omega)
    -- `redI(w') ≤ redI(min w dyK)`
    have h12 : min w dyK ≤ min w (dyK + 4) := min_le_min_left _ (by omega)
    have ha := sr2sc_redI_anti c h12 (Nat.min_le_left _ _)
    have ha' : (c.redI (min w (dyK + 4)) (Nat.min_le_left _ _) : ℝ) ≤
        (c.redI (min w dyK) (Nat.min_le_left _ _) : ℝ) := by exact_mod_cast ha
    have key : ∀ x : ℝ, 0 ≤ x → x ≤ 4 * (((2 ^ (min w dyK) : ℕ) : ℝ) *
        (N : ℝ) ^ (-((b c.pop α (es.map (srExchRate N)) + L.usig N c.pop α c.sig : ℚ) : ℝ)) *
        x) := by
      intro x hx
      rw [hmin]
      nlinarith
    have hmem : ((2 ^ (min w dyK) : ℕ) : ℝ) *
        (N : ℝ) ^ (-((b c.pop α (es.map (srExchRate N)) + L.usig N c.pop α c.sig : ℚ) : ℝ)) *
        (c.redI (min w dyK) (Nat.min_le_left _ _) : ℝ) ∈
        (List.range (L.na c.pop)).map (fun α =>
          ((2 ^ (min w dyK) : ℕ) : ℝ) *
            (N : ℝ) ^ (-((b c.pop α (es.map (srExchRate N)) + L.usig N c.pop α c.sig : ℚ) : ℝ)) *
            (c.redI (min w dyK) (Nat.min_le_left _ _) : ℝ)) :=
      List.mem_map.2 ⟨α, List.mem_range.2 hα, rfl⟩
    have hsingle := List.single_le_sum hterm_nn _ hmem
    have hk := key (c.redI (min w dyK) (Nat.min_le_left _ _) : ℝ) (Nat.cast_nonneg _)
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
# S2a part 2 (child solutions), the need of the glue (`ModSr2StepCorrSolsNeed`)

Args `[N, 2^w, X]` (`X = TEND − TUP`). The need covers the copy of `es ++ σs` and the route
output (`c0` words, a constant), the records `4X³`, the route call (`polyBound sR kR` at
`[N, Bsum (N+1), c0]`), the `log₂` routine (`2N + 2`) and every kid pipeline.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Need of the glue. -/
def sr2soNeed {n : ℕ} (needp : Fin n → List ℕ → Need) (sR kR Bsum c0 : ℕ) (ps : List ℕ) : Need :=
  let B := (∑ i, ((needp i ps).word + (needp i ps).cells + (needp i ps).depth)) +
    polyBound sR kR [ps.getD 0 0, Bsum * (ps.getD 0 0 + 1), c0] + 4 * ps.getD 2 0 ^ 3 +
    2 * ps.getD 0 0 + c0 + 100
  { word := 64 + B, cells := B, depth := B + 1 }

theorem sr2so_poly3_mono {s k a b c a' b' c' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    polyBound s k [a, b, c] ≤ polyBound s k [a', b', c'] := by
  simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  gcongr

theorem sr2soNeed_poly {n : ℕ} {needp : Fin n → List ℕ → Need} (hp : ∀ i, PolyNeedN (needp i))
    (sR kR Bsum c0 : ℕ) : PolyNeedN (sr2soNeed needp sR kR Bsum c0) := by
  choose s kk hb using hp
  set K := (∑ i, kk i) + 2 * kR + 3 with hK
  set Ct := (∑ i, 3 * 2 ^ s i) + 2 ^ sR * ((Bsum + 1) * (c0 + 1)) ^ kR + c0 + 172 with hCt
  refine ⟨Ct, K, fun ps => ?_⟩
  set P := (ps.map (· + 1)).prod with hP
  have hP1 : 1 ≤ P := by have := Light.one_le_polyBound 0 1 ps; simpa [polyBound] using this
  have hg : ∀ i, ps.getD i 0 + 1 ≤ P := sr2sct_getD_le ps
  have hPK : ∀ a, a ≤ K → P ^ a ≤ P ^ K := fun a ha => Nat.pow_le_pow_right hP1 ha
  have hpb : polyBound Ct K ps = 2 ^ Ct * P ^ K := rfl
  have hCt2 : Ct ≤ 2 ^ Ct := (Nat.lt_two_pow_self).le
  -- the pipelines
  have hpipe : (∑ i, ((needp i ps).word + (needp i ps).cells + (needp i ps).depth)) ≤
      (∑ i, 3 * 2 ^ s i) * P ^ K := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨b1, b2, b3⟩ := hb i ps
    have hk : kk i ≤ K := by
      have := Finset.single_le_sum (f := kk) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have : polyBound (s i) (kk i) ps ≤ 2 ^ s i * P ^ K := Nat.mul_le_mul_left _ (hPK _ hk)
    nlinarith
  -- the route
  have hroute : polyBound sR kR [ps.getD 0 0, Bsum * (ps.getD 0 0 + 1), c0] ≤
      2 ^ sR * ((Bsum + 1) * (c0 + 1)) ^ kR * P ^ K := by
    have h0 := hg 0
    have hprod : (ps.getD 0 0 + 1) * ((Bsum * (ps.getD 0 0 + 1) + 1) * (c0 + 1)) ≤
        (Bsum + 1) * (c0 + 1) * P ^ 2 := by
      have : Bsum * (ps.getD 0 0 + 1) + 1 ≤ (Bsum + 1) * P := by nlinarith
      calc (ps.getD 0 0 + 1) * ((Bsum * (ps.getD 0 0 + 1) + 1) * (c0 + 1))
          ≤ P * (((Bsum + 1) * P) * (c0 + 1)) := by gcongr
        _ = (Bsum + 1) * (c0 + 1) * P ^ 2 := by ring
    have hk : 2 * kR ≤ K := by omega
    simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    calc 2 ^ sR * ((ps.getD 0 0 + 1) * ((Bsum * (ps.getD 0 0 + 1) + 1) * (c0 + 1))) ^ kR
        ≤ 2 ^ sR * ((Bsum + 1) * (c0 + 1) * P ^ 2) ^ kR :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprod kR)
      _ = 2 ^ sR * ((Bsum + 1) * (c0 + 1)) ^ kR * P ^ (2 * kR) := by
          rw [mul_pow, ← pow_mul, mul_assoc]
      _ ≤ 2 ^ sR * ((Bsum + 1) * (c0 + 1)) ^ kR * P ^ K := Nat.mul_le_mul_left _ (hPK _ hk)
  -- the rest
  have hX : 4 * ps.getD 2 0 ^ 3 ≤ 4 * P ^ K := by
    have := Nat.pow_le_pow_left (Nat.le_of_succ_le (hg 2)) 3
    have h3 := hPK 3 (by omega)
    omega
  have hN : 2 * ps.getD 0 0 ≤ 2 * P ^ K := by
    have := hPK 1 (by omega); have := hg 0; rw [pow_one] at *; omega
  have hone : 1 ≤ P ^ K := Nat.one_le_pow _ _ hP1
  have hsum : 64 + ((∑ i, ((needp i ps).word + (needp i ps).cells + (needp i ps).depth)) +
      polyBound sR kR [ps.getD 0 0, Bsum * (ps.getD 0 0 + 1), c0] + 4 * ps.getD 2 0 ^ 3 +
      2 * ps.getD 0 0 + c0 + 100) + 1 ≤ Ct * P ^ K := by
    rw [hCt]; nlinarith
  have hfin : Ct * P ^ K ≤ polyBound Ct K ps := by rw [hpb]; exact Nat.mul_le_mul_right _ hCt2
  simp only [sr2soNeed]
  refine ⟨by omega, by omega, by omega⟩

/-- What the glue reads off its need. -/
theorem sr2so_need_ok {n : ℕ} {needp : Fin n → List ℕ → Need} {sR kR Bsum c0 : ℕ} {lim : Limits}
    {OUT dp N M X : ℕ} (h : (sr2soNeed needp sR kR Bsum c0 [N, M, X]).Ok lim OUT dp) :
    OUT + 4 * X ^ 3 + c0 ≤ lim.space ∧ (lim.space : ℤ) ≤ lim.word ∧ (64 : ℤ) ≤ lim.word ∧
      ((2 * N + 2 : ℕ) : ℤ) ≤ lim.word ∧ (c0 : ℤ) ≤ lim.word ∧ dp < lim.depth ∧
      (∀ i W', W' ≤ OUT + 4 * X ^ 3 + c0 → (needp i [N, M, X]).Ok lim W' (dp + 1)) ∧
      (∀ needR : List ℕ → Need, (∀ ps, (needR ps).word ≤ polyBound sR kR ps ∧
          (needR ps).cells ≤ polyBound sR kR ps ∧ (needR ps).depth ≤ polyBound sR kR ps) →
        ∀ Lg s len W', Lg ≤ N → s ≤ Bsum * (N + 1) → len ≤ c0 → W' ≤ OUT + 4 * X ^ 3 + c0 →
          (needR [Lg, s, len]).Ok lim W' (dp + 1)) := by
  obtain ⟨hw, hc, hs, hd⟩ := h
  simp only [sr2soNeed, List.getD_cons_zero, List.getD_cons_succ] at hw hc hd
  set Sp := ∑ i, ((needp i [N, M, X]).word + (needp i [N, M, X]).cells +
    (needp i [N, M, X]).depth) with hSp
  set PB := polyBound sR kR [N, Bsum * (N + 1), c0] with hPB
  have hi : ∀ i, (needp i [N, M, X]).word + (needp i [N, M, X]).cells +
      (needp i [N, M, X]).depth ≤ Sp := fun i =>
    Finset.single_le_sum (f := fun i => (needp i [N, M, X]).word + (needp i [N, M, X]).cells +
      (needp i [N, M, X]).depth) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hw' : ((64 + (Sp + PB + 4 * X ^ 3 + 2 * N + c0 + 100) : ℕ) : ℤ) ≤ lim.word := hw
  generalize X ^ 3 = X3 at hw' hc hd ⊢
  have hle : ∀ x : ℕ, x ≤ 64 + (Sp + PB + 4 * X3 + 2 * N + c0 + 100) → (x : ℤ) ≤ lim.word :=
    fun x hx => le_trans (by exact_mod_cast hx) hw'
  refine ⟨by omega, hs, by exact_mod_cast hle 64 (by omega), hle _ (by omega),
    hle _ (by omega), by omega, fun i W' hW' => ?_, ?_⟩
  · have := hi i
    exact ⟨hle _ (by omega), by omega, hs, by omega⟩
  · intro needR hR Lg s len W' hLg hs' hlen hW'
    obtain ⟨b1, b2, b3⟩ := hR [Lg, s, len]
    have hm : polyBound sR kR [Lg, s, len] ≤ PB := sr2so_poly3_mono hLg hs' hlen
    exact ⟨hle _ (by omega), by omega, hs, by omega⟩

/-- Absorbing a polylog term into the final bound. -/
theorem sr2so_absorb {Lr Q c : ℝ} {a K : ℕ} (hL : 1 ≤ Lr) (hQ : 1 ≤ Q) (hc : 0 ≤ c) (ha : a ≤ K) :
    c * Lr ^ a ≤ c * (Lr ^ K * Q) := by
  have h1 : Lr ^ a ≤ Lr ^ K := pow_le_pow_right₀ hL ha
  have h2 : 1 ≤ Lr ^ K := one_le_pow₀ hL
  have h3 : Lr ^ K ≤ Lr ^ K * Q := le_mul_of_one_le_right (by linarith) hQ
  exact mul_le_mul_of_nonneg_left (h1.trans h3) hc

/-- **Time of the glue.** -/
theorem sr2so_time_le {c1 lg Lg Tp base Cr Kr Kκ Ks Kc : ℕ} {Lr Nε N2 ch Cκ Cs Cm pc A : ℝ}
    (hLr : 1 ≤ Lr) (hNε : 1 ≤ Nε) (hN2 : 1 ≤ N2) (hch : 1 ≤ ch) (hCκ : 0 ≤ Cκ) (hCs : Cκ ≤ Cs)
    (hCm : 0 ≤ Cm) (hA : 0 ≤ A) (hKκ : Kκ ≤ Ks)
    (hlg : lg ≤ Lg) (hLg : (Lg : ℝ) ≤ 2 * Lr) (hbase : (base : ℝ) ≤ A * Lr)
    (hTp : Tp ≤ ⌈Cκ * Lr ^ Kκ * Nε * pc⌉₊) (hpc : pc ≤ Cm * Lr ^ Kc * N2 * ch) :
    c1 + 20 * lg + Cr * base ^ Kr + Tp ≤
      ⌈((c1 : ℝ) + 40 + Cr * A ^ Kr + 1 + Cs * Cm) * Lr ^ (Kr + Ks + Kc + 1) * (Nε * N2) * ch⌉₊ := by
  set K := Kr + Ks + Kc + 1
  set Q := Nε * N2 * ch with hQ
  have hQ1 : 1 ≤ Q := by
    have : 1 ≤ Nε * N2 := one_le_mul_of_one_le_of_one_le hNε hN2
    exact one_le_mul_of_one_le_of_one_le this hch
  have hY0 : 0 ≤ Cκ * Lr ^ Kκ * Nε * (Cm * Lr ^ Kc * N2 * ch) := by
    have : (0 : ℝ) ≤ Lr := by linarith
    positivity
  have hTp' : (Tp : ℝ) ≤ Cκ * Lr ^ Kκ * Nε * (Cm * Lr ^ Kc * N2 * ch) + 1 := by
    have h1 : Tp ≤ ⌈Cκ * Lr ^ Kκ * Nε * (Cm * Lr ^ Kc * N2 * ch)⌉₊ :=
      hTp.trans (Nat.ceil_mono (mul_le_mul_of_nonneg_left hpc (by
        have : (0 : ℝ) ≤ Lr := by linarith
        positivity)))
    have h2 := Nat.ceil_lt_add_one hY0
    have h3 : (Tp : ℝ) ≤ ⌈Cκ * Lr ^ Kκ * Nε * (Cm * Lr ^ Kc * N2 * ch)⌉₊ := by exact_mod_cast h1
    linarith
  have hYe : Cκ * Lr ^ Kκ * Nε * (Cm * Lr ^ Kc * N2 * ch) = (Cκ * Cm) * Lr ^ (Kκ + Kc) * Q := by
    rw [hQ, pow_add]; ring
  have hlgr : (lg : ℝ) ≤ 2 * Lr := le_trans (by exact_mod_cast hlg) hLg
  have hbk : ((base ^ Kr : ℕ) : ℝ) ≤ A ^ Kr * Lr ^ Kr := by
    push_cast; rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _
  have hLK : 1 ≤ Lr ^ K := one_le_pow₀ hLr
  have hM1 : 1 ≤ Lr ^ K * Q := one_le_mul_of_one_le_of_one_le hLK hQ1
  have e1 : (c1 : ℝ) ≤ c1 * (Lr ^ K * Q) := le_mul_of_one_le_right (Nat.cast_nonneg _) hM1
  have e2 : 40 * Lr ^ 1 ≤ 40 * (Lr ^ K * Q) := sr2so_absorb hLr hQ1 (by norm_num) (by omega)
  have e3 : (Cr * A ^ Kr) * Lr ^ Kr ≤ (Cr * A ^ Kr) * (Lr ^ K * Q) :=
    sr2so_absorb hLr hQ1 (by positivity) (by omega)
  have e4'' : (Cs * Cm) * Lr ^ (Kκ + Kc) * Q ≤ (Cs * Cm) * (Lr ^ K * Q) := by
    have h1 : Lr ^ (Kκ + Kc) ≤ Lr ^ K := pow_le_pow_right₀ hLr (by omega)
    have h2 : 0 ≤ Cs * Cm := mul_nonneg (hCκ.trans hCs) hCm
    have h3 : 0 ≤ Q := by linarith
    calc (Cs * Cm) * Lr ^ (Kκ + Kc) * Q = (Cs * Cm) * (Lr ^ (Kκ + Kc) * Q) := by ring
      _ ≤ (Cs * Cm) * (Lr ^ K * Q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 h3) h2
  have e5 : (Cκ * Cm) * Lr ^ (Kκ + Kc) * Q ≤ (Cs * Cm) * Lr ^ (Kκ + Kc) * Q := by
    have : (0 : ℝ) ≤ Lr ^ (Kκ + Kc) * Q := by
      have : (0 : ℝ) ≤ Lr := by linarith
      positivity
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCs hCm) this
    linarith
  have hfin : ((c1 + 20 * lg + Cr * base ^ Kr + Tp : ℕ) : ℝ) ≤
      ((c1 : ℝ) + 40 + Cr * A ^ Kr + 1 + Cs * Cm) * Lr ^ K * (Nε * N2) * ch := by
    have hcr : ((Cr * base ^ Kr : ℕ) : ℝ) ≤ Cr * A ^ Kr * Lr ^ Kr := by
      push_cast
      have := mul_le_mul_of_nonneg_left hbk (Nat.cast_nonneg (α := ℝ) Cr)
      push_cast at this; linarith
    have hR : ((c1 : ℝ) + 40 + Cr * A ^ Kr + 1 + Cs * Cm) * Lr ^ K * (Nε * N2) * ch =
        c1 * (Lr ^ K * Q) + 40 * (Lr ^ K * Q) + (Cr * A ^ Kr) * (Lr ^ K * Q) + (Lr ^ K * Q) +
          (Cs * Cm) * (Lr ^ K * Q) := by rw [hQ]; ring
    rw [hR]
    push_cast at hcr ⊢
    rw [pow_one] at e2
    nlinarith
  exact Nat.cast_le.mp (hfin.trans (Nat.le_ceil _))

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2lakas`.
-/

namespace APSPResearch.Modular.SharedRows

set_option linter.unusedVariables false in
def sr2lakas_C.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m)
    (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (_ :
    ∃ n0, ∀ n ≥ n0, ∀ (Dn : ℚ → ℕ → List ℕ → ℕ) (T : Sr2lakTestsT L n),
      Sr2lakaCObl S L n Dn T) :
    Prop := True

set_option linter.unusedVariables false in
def sr2lakas_TR.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m)
    (hF : Sr2StepFBound S)
    (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (_ :
    ∃ n2, ∀ n ≥ n2, Sr2lakBig L n →
      ∃ (Dn : ℚ → ℕ → List ℕ → ℕ) (T : Sr2lakTestsT L n), Sr2lakaTObl S L n Dn T ∧
        Nonempty (Sr2lakRam S L n (sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)) (sr2lakKη L n)
          (sr2lakEmax L))) :
    Prop := True


end APSPResearch.Modular.SharedRows

end
end

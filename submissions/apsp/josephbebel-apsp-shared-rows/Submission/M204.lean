module

public import Submission.M202
public import Submission.M203
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-! # CapK (part 2b): the fast leaf checker computes exactly the reference checker

Every reference expression is rewritten by `ksimp` into `dec` of the fast expression
(reverse-oriented commutation lemmas), so each equivalence is one `simp only` per function. -/

namespace APSPResearch.Modular.Sr2Cap.CapK

open SrIval

/-! ## Structures -/

@[simp] theorem V3P.dec_i0 (v : V3P) : v.dec.i0 = v.i0.dec := Eq.trans rfl rfl
@[simp] theorem V3P.dec_i1 (v : V3P) : v.dec.i1 = v.i1.dec := Eq.trans rfl rfl
@[simp] theorem V3P.dec_i2 (v : V3P) : v.dec.i2 = v.i2.dec := Eq.trans rfl rfl
theorem V3P.dec_get (v : V3P) (i : ℕ) : v.dec.get i = (v.get i).dec := by
  rcases i with _ | _ | i <;> exact Eq.trans rfl rfl
@[simp] theorem dec_encV3 (v : V3) : (encV3 v).dec = v := by cases v; simp [encV3, V3P.dec]

section box
variable (b : BoxP)
@[simp] theorem BoxP.dec_C : b.dec.C = b.C.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_B0 : b.dec.B0 = b.B0.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_B1 : b.dec.B1 = b.B1.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_B2 : b.dec.B2 = b.B2.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_s0 : b.dec.s0 = b.s0.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_s1 : b.dec.s1 = b.s1.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_s2 : b.dec.s2 = b.s2.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_t0 : b.dec.t0 = b.t0.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_t1 : b.dec.t1 = b.t1.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_t2 : b.dec.t2 = b.t2.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_e : b.dec.e = b.e.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_X : b.dec.X = b.X.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_h : b.dec.h = b.h.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_R : b.dec.R = b.R.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_hd0 : b.dec.hd0 = b.hd0.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_hd1 : b.dec.hd1 = b.hd1.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_hd2 : b.dec.hd2 = b.hd2.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_pd0 : b.dec.pd0 = b.pd0.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_pd1 : b.dec.pd1 = b.pd1.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_pd2 : b.dec.pd2 = b.pd2.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_L : b.dec.L = b.L.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_hd : b.dec.hd = b.hd.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_pd : b.dec.pd = b.pd.dec := Eq.trans rfl rfl
@[simp] theorem BoxP.dec_s_get (i : ℕ) : b.dec.s.get i = (b.s.get i).dec := V3P.dec_get b.s i
@[simp] theorem BoxP.dec_t_get (i : ℕ) : b.dec.t.get i = (b.t.get i).dec := V3P.dec_get b.t i
end box

@[simp] theorem dec_encBox (b : Box) : (encBox b).dec = b := by
  cases b; simp [encBox, BoxP.dec]

@[simp] theorem VertP.dec_U (x : VertP) : x.dec.U = x.U.dec := Eq.trans rfl rfl
@[simp] theorem VertP.dec_T (x : VertP) : x.dec.T = x.T.dec := Eq.trans rfl rfl
@[simp] theorem VertP.dec_A (x : VertP) : x.dec.A = x.A.dec := Eq.trans rfl rfl
@[simp] theorem VertP.dec_Z (x : VertP) : x.dec.Z = x.Z.dec := Eq.trans rfl rfl
@[simp] theorem dec_encVert (x : Vert) : (encVert x).dec = x := by
  cases x; simp [encVert, VertP.dec]

section path
variable (p : PathP)
@[simp] theorem PathP.dec_box : p.dec.box = p.box.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_sign : p.dec.sign = p.sign.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_step : p.dec.step = p.step.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_slope : p.dec.slope = p.slope.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_H : p.dec.H = p.H.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_P : p.dec.P = p.P.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_verts : p.dec.verts = p.verts.map VertP.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_base : p.dec.base = p.base.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_left : p.dec.left = p.left.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_right : p.dec.right = p.right.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_factor : p.dec.factor = p.factor.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_lowerB : p.dec.lowerB = p.lowerB.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_alpha : p.dec.alpha = p.alpha.dec := Eq.trans rfl rfl
@[simp] theorem PathP.dec_aux : p.dec.aux = p.aux.map IvP.dec := Eq.trans rfl rfl
end path

@[simp] theorem dec_encPath (p : Path) : (encPath p).dec = p := by
  cases p; simp [encPath, PathP.dec, List.map_map, Function.comp_def, Option.map_map]

/-! ## The reverse (reference → fast) rewrite set -/

/-- instance-free `decide (a ≤ b)` -/
def iLE (a b : ℤ) : Bool := decide (a ≤ b)
/-- instance-free `decide (a < b)` -/
def iLT (a b : ℤ) : Bool := decide (a < b)
theorem d_le {a b : ℤ} {inst : Decidable (a ≤ b)} : @decide (a ≤ b) inst = iLE a b := by
  simp only [iLE]; congr
theorem d_lt {a b : ℤ} {inst : Decidable (a < b)} : @decide (a < b) inst = iLT a b := by
  simp only [iLT]; congr
theorem d_nle {m k : ℕ} {inst : Decidable (m ≤ k)} : @decide (m ≤ k) inst = Nat.ble m k := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq]

section rev
variable (I J : IvP) (a b : Zp)
theorem r_add : add I.dec J.dec = (iadd I J).dec := (dec_iadd I J).symm
theorem r_sub : sub I.dec J.dec = (isub I J).dec := (dec_isub I J).symm
theorem r_mul : SrIval.mul I.dec J.dec = (imul I J).dec := (dec_imul I J).symm
theorem r_sq : SrIval.sq I.dec = (isq I).dec := (dec_isq I).symm
theorem r_neg : neg I.dec = (ineg I).dec := (dec_ineg I).symm
theorem r_lower : lower I.dec = (ilower I).dec := Eq.trans rfl rfl
theorem r_upper : upper I.dec = (iupper I).dec := Eq.trans rfl rfl
theorem r_pt : pt a.dec = (ipt a).dec := Eq.trans rfl rfl
theorem r_div : SrIval.div I.dec J.dec = (idiv I J).map IvP.dec := (dec_idiv I J).symm
theorem r_sqrt : SrIval.sqrt I.dec = (isqrt I).map IvP.dec := (dec_isqrt I).symm
theorem r_inv : inv I.dec = (iinv I).map IvP.dec := (dec_iinv I).symm
theorem r_mulIntD : mulInt a.dec I.dec = (imulInt a I).dec := (dec_imulInt a I).symm
theorem r_mulInt (n : ℕ) [n.AtLeastTwo] :
    mulInt (no_index (OfNat.ofNat n : ℤ)) I.dec = (imulInt ⟨OfNat.ofNat n, 0⟩ I).dec := by
  rw [dec_imulInt]; congr 1
theorem r_mulIntS (c : Bool) :
    mulInt (bsel c 1 (-1)) I.dec = (imulInt (bsel c ⟨1, 0⟩ ⟨0, 1⟩) I).dec := by
  cases c <;> simp [bsel]
theorem r_addI (n : ℤ) : addI I.dec n = (iaddI I (encZ n)).dec := by simp
theorem r_isubI (n : ℤ) : Sr2Cap.isub n I.dec = (isubI (encZ n) I).dec := by simp
theorem r_divN (n : ℕ) [n.AtLeastTwo] :
    divN I.dec (no_index (OfNat.ofNat n : ℤ)) = (idivN I (OfNat.ofNat n)).dec := by simp
theorem r_divNc (n : ℕ) : divN I.dec (n : ℤ) = (idivN I n).dec := by simp
theorem r_ofQ (x y : ℤ) : ofQ x y = (iofQ (encZ x) (encZ y)).dec := by simp
theorem r_ofI0 : ofI 0 = (iofN 0).dec := by simp
theorem r_ofI1 : ofI 1 = (iofN 1).dec := by simp
theorem r_ofI2 : ofI 2 = (iofN 2).dec := by simp
theorem r_cutI : cutI = icutI.dec := by simp
theorem r_minLo1 : minLo I.dec [J.dec] = (iminLo I [J]).dec := by simp
theorem r_posMax3 (K : IvP) : posMaxL [I.dec, J.dec, K.dec] = (iposMaxL [I, J, K]).dec := by simp
theorem r_max : max a.dec b.dec = (zmax a b).dec := (dec_zmax a b).symm
theorem r_min : min a.dec b.dec = (zmin a b).dec := (dec_zmin a b).symm
theorem r_max0 : max (0 : ℤ) a.dec = (zmax z0 a).dec := by simp
theorem r_zadd : a.dec + b.dec = (zadd a b).dec := (dec_zadd a b).symm
theorem r_zmul : a.dec * b.dec = (zmul a b).dec := (dec_zmul a b).symm
theorem r_unit : unitZ * a.dec = (zmulN 1000000000 a).dec := by simp [unitZ]
theorem r_bselI (c : Bool) : bsel c I.dec J.dec = (bsel c I J).dec := by cases c <;> exact Eq.trans rfl rfl
theorem r_bselZ (c : Bool) : bsel c a.dec b.dec = (bsel c a b).dec := by cases c <;> exact Eq.trans rfl rfl
theorem r_encZ_ofNat (n : ℕ) [n.AtLeastTwo] :
    encZ (no_index (OfNat.ofNat n : ℤ)) = ⟨OfNat.ofNat n, 0⟩ := by
  show encZ (n : ℤ) = ⟨n, 0⟩
  simp only [encZ, Zp.mk.injEq]; constructor <;> omega
theorem r_encZ0 : encZ 0 = ⟨0, 0⟩ := Eq.trans rfl rfl
theorem r_encZ1 : encZ 1 = ⟨1, 0⟩ := Eq.trans rfl rfl
theorem r_encZm1 : encZ (-1) = ⟨0, 1⟩ := Eq.trans rfl rfl
theorem r_encZunit : encZ unitZ = ⟨1000000000, 0⟩ := Eq.trans rfl rfl
theorem r_encZbsel (c : Bool) (x y : ℤ) : encZ (bsel c x y) = bsel c (encZ x) (encZ y) := by
  cases c <;> rfl
-- comparisons (on the instance-free `iLE`/`iLT`, see `kpre`)
theorem c_pos : iLT 0 a.dec = zpos a := by
  simp only [iLT, iLE, zpos_eq, znn_eq, zle_eq, zlt_eq, dec_zneg, dec_z0] <;>
  exact decide_eq_decide.mpr (by simp [srTick, thresholdFloor, kT]; try omega)
theorem c_nn : iLE 0 a.dec = znn a := by
  simp only [iLT, iLE, zpos_eq, znn_eq, zle_eq, zlt_eq, dec_zneg, dec_z0] <;>
  exact decide_eq_decide.mpr (by simp [srTick, thresholdFloor, kT]; try omega)
theorem c_le : iLE a.dec b.dec = zle a b := by
  simp only [iLT, iLE, zpos_eq, znn_eq, zle_eq, zlt_eq, dec_zneg, dec_z0] <;>
  exact decide_eq_decide.mpr (by simp [srTick, thresholdFloor, kT]; try omega)
theorem c_lt : iLT a.dec b.dec = zlt a b := by
  simp only [iLT, iLE, zpos_eq, znn_eq, zle_eq, zlt_eq, dec_zneg, dec_z0] <;>
  exact decide_eq_decide.mpr (by simp [srTick, thresholdFloor, kT]; try omega)
theorem c_beq : (a.dec == b.dec) = zeq a b := by rw [Bool.eq_iff_iff]; simp
theorem c_np : iLE a.dec 0 = znn (zneg a) := by
  simp only [iLT, iLE, zpos_eq, znn_eq, zle_eq, zlt_eq, dec_zneg, dec_z0] <;>
  exact decide_eq_decide.mpr (by simp [srTick, thresholdFloor, kT]; try omega)
theorem c_neg : iLT a.dec 0 = zlt a z0 := by
  simp only [iLT, iLE, zpos_eq, znn_eq, zle_eq, zlt_eq, dec_zneg, dec_z0] <;>
  exact decide_eq_decide.mpr (by simp [srTick, thresholdFloor, kT]; try omega)
theorem c_tlt : iLT srTick a.dec = zlt kT a := by
  simp only [iLT, iLE, zpos_eq, znn_eq, zle_eq, zlt_eq, dec_zneg, dec_z0] <;>
  exact decide_eq_decide.mpr (by simp [srTick, thresholdFloor, kT]; try omega)
theorem c_tle : iLE srTick a.dec = zle kT a := by
  simp only [iLT, iLE, zpos_eq, znn_eq, zle_eq, zlt_eq, dec_zneg, dec_z0] <;>
  exact decide_eq_decide.mpr (by simp [srTick, thresholdFloor, kT]; try omega)
theorem c_ltt : iLT a.dec srTick = zlt a kT := by
  simp only [iLT, iLE, zpos_eq, znn_eq, zle_eq, zlt_eq, dec_zneg, dec_z0] <;>
  exact decide_eq_decide.mpr (by simp [srTick, thresholdFloor, kT]; try omega)
theorem c_let : iLE a.dec srTick = zle a kT := by
  simp only [iLT, iLE, zpos_eq, znn_eq, zle_eq, zlt_eq, dec_zneg, dec_z0] <;>
  exact decide_eq_decide.mpr (by simp [srTick, thresholdFloor, kT]; try omega)
theorem c_13 : iLT (13 * srTick / 100) a.dec = zlt ⟨13000000000000, 0⟩ a := by
  simp only [iLT, iLE, zpos_eq, znn_eq, zle_eq, zlt_eq, dec_zneg, dec_z0] <;>
  exact decide_eq_decide.mpr (by simp [srTick, thresholdFloor, kT]; try omega)
theorem c_thr (t : ℤ) : iLT thresholdFloor t = zlt ⟨0, 325⟩ (encZ t) := by
  simp only [iLT, iLE, zpos_eq, znn_eq, zle_eq, zlt_eq, dec_zneg, dec_z0] <;>
  exact decide_eq_decide.mpr (by simp [srTick, thresholdFloor, kT]; try omega)
end rev

theorem IvP.dec_lo' (I : IvP) : I.dec.lo = I.lo.dec := Eq.trans rfl rfl
theorem IvP.dec_hi' (I : IvP) : I.dec.hi = I.hi.dec := Eq.trans rfl rfl
theorem bsel_true' {α : Sort _} (t e : α) : bsel true t e = t := Eq.trans rfl rfl
theorem bsel_false' {α : Sort _} (t e : α) : bsel false t e = e := Eq.trans rfl rfl
-- Bool / Option structure
theorem b_ite {α : Sort _} (P : Prop) {inst : Decidable P} (t e : α) :
    @ite α P inst t e = bsel (@decide P inst) t e := by
  by_cases h : P <;> simp [h]
theorem b_dtrue (c : Bool) {inst : Decidable (c = true)} : @decide (c = true) inst = c := by
  cases c <;> simp
theorem b_not {α : Sort _} (c : Bool) (t e : α) : bsel (!c) t e = bsel c e t := by cases c <;> exact Eq.trans rfl rfl
theorem b_and (x y : Bool) : (x && y) = band x y := (band_eq x y).symm
theorem b_or (x y : Bool) : (x || y) = bor x y := (bor_eq x y).symm
theorem bind_bsel {α β : Type} (c : Bool) (x y : Option α) (k : α → Option β) :
    (bsel c x y).bind k = bsel c (x.bind k) (y.bind k) := by cases c <;> exact Eq.trans rfl rfl
theorem bind_map_comp {α β γ : Type} (x : Option α) (f : α → β) (g : β → Option γ) :
    (x.map f).bind g = x.bind (fun a => g (f a)) := by cases x <;> exact Eq.trans rfl rfl
theorem map_map' {α β γ : Type} (l : List α) (f : α → β) (g : β → γ) :
    (l.map f).map g = l.map (fun a => g (f a)) := by simp only [List.map_map]; rfl
theorem bind_some' {α β : Type} (a : α) (f : α → Option β) : (some a).bind f = f a :=
  Eq.trans rfl rfl
theorem bind_none' {α β : Type} (f : α → Option β) : (none : Option α).bind f = none :=
  Eq.trans rfl rfl
theorem pure_some' {α : Type} (a : α) : (pure a : Option α) = some a := Eq.trans rfl rfl
theorem bind_bind' {α β : Type} (x : Option α) (f : α → Option β) : (x >>= f) = x.bind f :=
  Eq.trans rfl rfl
theorem bind_map_out {α β γ : Type} (x : Option α) (k : α → Option β) (f : β → γ) :
    (x.bind fun a => (k a).map f) = (x.bind k).map f := by cases x <;> rfl
theorem bsel_map2 {α β : Type} (f : α → β) (c : Bool) (x y : Option α) :
    bsel c (x.map f) (y.map f) = (bsel c x y).map f := by cases c <;> exact Eq.trans rfl rfl
theorem bsel_map_nr {α β : Type} (f : α → β) (c : Bool) (x : Option α) :
    bsel c (x.map f) none = (bsel c x none).map f := by cases c <;> exact Eq.trans rfl rfl
theorem bsel_map_nl {α β : Type} (f : α → β) (c : Bool) (y : Option α) :
    bsel c none (y.map f) = (bsel c none y).map f := by cases c <;> exact Eq.trans rfl rfl
theorem some_decI (x : IvP) : some x.dec = (some x).map IvP.dec := Eq.trans rfl rfl
theorem some_decP (x y : IvP) : some (x.dec, y.dec) = (some (x, y)).map decP := Eq.trans rfl rfl
theorem some_decV (x : V3P) : some x.dec = (some x).map V3P.dec := Eq.trans rfl rfl
theorem some_dec4 (a b c d : Zp) :
    some (a.dec, b.dec, c.dec, d.dec) = (some (a, b, c, d)).map dec4 := Eq.trans rfl rfl
theorem some_decR (M : RowsP) : some M.dec = (some M).map RowsP.dec := Eq.trans rfl rfl
theorem r_RowsP (a b c d e f g h i r0 r1 r2 : Zp) :
    (⟨(a.dec, b.dec, c.dec), (d.dec, e.dec, f.dec), (g.dec, h.dec, i.dec), r0.dec, r1.dec, r2.dec⟩ : Rows) =
      RowsP.dec ⟨a, b, c, d, e, f, g, h, i, r0, r1, r2⟩ := Eq.trans rfl rfl
theorem r_V3mk (a b c : IvP) : V3.mk a.dec b.dec c.dec = (V3P.mk a b c).dec := Eq.trans rfl rfl
theorem decP_eq (x : IvP × IvP) : decP x = (x.1.dec, x.2.dec) := Eq.trans rfl rfl

macro "ksimp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| ((try simp only [$ls,*, ↓b_ite, ↓b_dtrue, ↓d_le, ↓d_lt, ↓d_nle]) <;> simp (maxSteps := 10000000) only [$ls,*,
    obind_eq, bind_map_comp, bind_bind',
    pure_some', bind_some', bind_none', bind_map_out, bsel_map2, bsel_map_nr,
    bsel_map_nl, some_decI, some_decP, some_decV, some_dec4, some_decR, r_RowsP, r_V3mk, bind_bsel, Option.bind_assoc, map_map', b_ite, b_dtrue, b_not, b_and, b_or, decP_eq,
    r_add, r_sub, r_mul, r_sq, r_neg, r_lower, r_upper, r_pt, r_div, r_sqrt, r_inv,
    r_mulIntD, r_mulInt, r_mulIntS, r_addI, r_isubI, r_divN, r_divNc, r_ofQ, r_ofI0, r_ofI1, r_ofI2, r_cutI,
    r_minLo1, r_posMax3, r_max, r_min, r_max0, r_zadd, r_zmul, r_unit, r_bselI, r_bselZ,
    r_encZ_ofNat, r_encZ0, r_encZ1, r_encZm1, r_encZunit, r_encZbsel,
    c_pos, c_nn, c_le, c_lt, c_beq, c_np, c_neg, c_tlt, c_tle, c_ltt, c_let, c_13, c_thr,
    IvP.dec_lo', IvP.dec_hi', V3P.dec_i0, V3P.dec_i1, V3P.dec_i2,
    BoxP.dec_C, BoxP.dec_B0, BoxP.dec_B1, BoxP.dec_B2, BoxP.dec_e, BoxP.dec_X, BoxP.dec_h,
    BoxP.dec_R, BoxP.dec_hd0, BoxP.dec_hd1, BoxP.dec_hd2, BoxP.dec_L, BoxP.dec_hd, BoxP.dec_pd,
    BoxP.dec_s_get, BoxP.dec_t_get, VertP.dec_U, VertP.dec_T, VertP.dec_A, VertP.dec_Z,
    PathP.dec_box, PathP.dec_sign, PathP.dec_step, PathP.dec_slope, PathP.dec_H, PathP.dec_P,
    PathP.dec_verts, PathP.dec_base, PathP.dec_factor, PathP.dec_lowerB, PathP.dec_alpha,
    PathP.dec_aux]))

set_option maxHeartbeats 1000000

theorem r_cornerF (b : BoxP) (i : ℕ) (x : IvP) :
    cornerF b.dec i x.dec = (kcornerF b i x).map IvP.dec := by
  ksimp [cornerF, kcornerF]
theorem r_cornerAxis (b : BoxP) (i : ℕ) (z : IvP) :
    cornerAxis b.dec i z.dec = (kcornerAxis b i z).map IvP.dec := by
  ksimp [cornerAxis, kcornerAxis]
theorem r_cornerEdge (b : BoxP) (i j : ℕ) (Wi x : IvP) :
    cornerEdge b.dec i j Wi.dec x.dec = (kcornerEdge b i j Wi x).map IvP.dec := by
  ksimp [cornerEdge, kcornerEdge]

theorem ktlStep_eq (alpha d U h : IvP) (den : ℕ) :
    tlStep alpha.dec d.dec U.dec h.dec (den : ℤ) = (ktlStep alpha d U h den).map IvP.dec := by
  ksimp [tlStep, ktlStep]

theorem ktlLoop_cons (alpha d U : IvP) (i : ℕ) (l : List ℕ) (h : IvP) :
    ktlLoop alpha d U (i :: l) h = obind (ktlStep alpha d U h i) (ktlLoop alpha d U l) := rfl

theorem r_tlLoop (alpha d U : IvP) (l : List ℕ) (h : IvP) :
    tlLoop alpha.dec d.dec U.dec h.dec (l.map (fun k : ℕ => (k : ℤ))) =
      (ktlLoop alpha d U l h).map IvP.dec := by
  induction l generalizing h with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, tlLoop, ktlLoop_cons]
    ksimp [ktlStep_eq, ih]

theorem tl_list : ([1, 2, 4, 8, 16, 32, 64, 128] : List ℤ) =
    ([1, 2, 4, 8, 16, 32, 64, 128] : List ℕ).map (fun k : ℕ => (k : ℤ)) := rfl

theorem r_tangentLine (c U d gap alpha : IvP) (plus : Bool) :
    tangentLine c.dec U.dec d.dec gap.dec alpha.dec plus =
      (ktangentLine c U d gap alpha plus).map decP := by
  simp only [tangentLine, tl_list]
  ksimp [ktangentLine, ktlH, r_tlLoop]

theorem kedgeIter_succ (e C H0 shift : IvP) (n : ℕ) (V : IvP) :
    kedgeIter e C H0 shift (n + 1) V =
      obind (idiv H0 (isubI ⟨1, 0⟩ V)) fun q => kedgeIter e C H0 shift n (iadd e (imul C (isub q shift))) :=
  rfl
theorem r_edgeIter (e C H0 shift : IvP) (n : ℕ) (V : IvP) :
    edgeIter e.dec C.dec H0.dec shift.dec n V.dec = (kedgeIter e C H0 shift n V).map IvP.dec := by
  induction n generalizing V with
  | zero => rfl
  | succ n ih =>
    rw [kedgeIter_succ]
    simp only [edgeIter]
    ksimp [ih]

theorem r_cornerEdges (box : BoxP) (c U d C D T X p : IvP) :
    cornerEdges box.dec c.dec U.dec d.dec C.dec D.dec T.dec X.dec p.dec =
      (kcornerEdges box c U d C D T X p).map IvP.dec := by
  ksimp [cornerEdges, kcornerEdges, kceT0, r_cornerEdge, r_cornerAxis, r_cornerF, r_edgeIter]

theorem r_corners (box : BoxP) (c U d : IvP) (plus : Bool) (alpha : IvP) :
    corners box.dec c.dec U.dec d.dec plus alpha.dec = (kcorners box c U d plus alpha).map V3P.dec := by
  ksimp [corners, kcorners, kcW12, r_tangentLine, r_cornerEdges, r_cornerEdge, r_cornerAxis,
    r_cornerF]


theorem r_rate (p : PathP) (v : IvP) : p.dec.rate v.dec = (p.rate v).dec := by
  ksimp [Path.rate, PathP.rate]

theorem r_allPos (v : V3P) : v.dec.allPos = v.allPos := by
  ksimp [V3.allPos, V3P.allPos]

theorem r_weights (p : PathP) (v : IvP) : p.dec.weights v.dec = (p.weights v).dec := by
  ksimp [Path.weights, PathP.weights, weightsOf, kweightsOf, r_V3mk]

theorem kmaxHi_fold (F : VertP → IvP) (l : List VertP) (m : Zp) :
    (l.map fun x => (F x).dec).foldl (fun m I => max m I.hi) m.dec = (kmaxHi F l m).dec := by
  induction l generalizing m with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.foldl_cons, IvP.dec_hi, r_max]
    exact ih _

theorem r_kmaxHi (F : VertP → IvP) (l : List VertP) :
    posMaxL (l.map fun x => (F x).dec) = (ipt (kmaxHi F l z0)).dec := by
  rw [posMaxL, show (0 : ℤ) = z0.dec from rfl, kmaxHi_fold]; rfl

theorem r_cost (p : PathP) (v theta : IvP) : p.dec.cost v.dec theta.dec = (p.cost v theta).dec := by
  ksimp [Path.cost, PathP.cost, r_kmaxHi]

theorem r_horizontal (p : PathP) (lo hi gamma : IvP) :
    p.dec.horizontal [lo.dec, hi.dec] gamma.dec = (p.horizontal lo hi gamma).map IvP.dec := by
  rcases h : p.aux with _ | limit
  · simp only [Path.horizontal, PathP.horizontal, PathP.dec_aux, h, Option.map_none]
    ksimp [List.mapM_cons, List.mapM_nil, kloss, r_kmaxHi, r_rate, List.headD_cons,
      List.foldl_cons, List.foldl_nil]
  · simp only [Path.horizontal, PathP.horizontal, PathP.dec_aux, h, Option.map_some]
    ksimp [bsel_true']

theorem r_angles (p : PathP) (f : IvP) : p.dec.angles f.dec = (p.angles f).map decP := by
  ksimp [Path.angles, PathP.angles]

theorem r_boosted (p g : PathP) (lo hi gamma : IvP) :
    p.dec.boosted g.dec [lo.dec, hi.dec] gamma.dec = (p.boosted g lo hi gamma).map decP := by
  ksimp [Path.boosted, PathP.boosted, r_horizontal, r_rate, List.map_cons, List.map_nil,
    List.headD_cons, List.foldl_cons, List.foldl_nil]

theorem dec4_eq (x : Zp × Zp × Zp × Zp) : dec4 x = (x.1.dec, x.2.1.dec, x.2.2.1.dec, x.2.2.2.dec) :=
  Eq.trans rfl rfl

theorem RowsP.dec_m0 (M : RowsP) : M.dec.m0 = (M.m00.dec, M.m01.dec, M.m02.dec) := Eq.trans rfl rfl
theorem RowsP.dec_m1 (M : RowsP) : M.dec.m1 = (M.m10.dec, M.m11.dec, M.m12.dec) := Eq.trans rfl rfl
theorem RowsP.dec_m2 (M : RowsP) : M.dec.m2 = (M.m20.dec, M.m21.dec, M.m22.dec) := Eq.trans rfl rfl
theorem RowsP.dec_r0 (M : RowsP) : M.dec.r0 = M.r0.dec := Eq.trans rfl rfl
theorem RowsP.dec_r1 (M : RowsP) : M.dec.r1 = M.r1.dec := Eq.trans rfl rfl
theorem RowsP.dec_r2 (M : RowsP) : M.dec.r2 = M.r2.dec := Eq.trans rfl rfl
theorem r_planeRow (Wk Wi Wj nk ni nj : IvP) :
    planeRow Wk.dec Wi.dec Wj.dec nk.dec ni.dec nj.dec = (kplaneRow Wk Wi Wj nk ni nj).map dec4 := by
  ksimp [planeRow, kplaneRow, dec4_eq]

theorem r_planes (n W : V3P) : planes n.dec W.dec = (kplanes n W).map RowsP.dec := by
  ksimp [planes, kplanes, r_planeRow, dec4_eq]

theorem r_valid' (y : V3P) (M : RowsP) (cap : IvP) (v0 v1 v2 : Zp) :
    valid y.dec M.dec cap.dec v0.dec v1.dec v2.dec = kvalid y M cap v0 v1 v2 := by
  ksimp [valid, kvalid, RowsP.dec_m0, RowsP.dec_m1, RowsP.dec_m2, RowsP.dec_r0, RowsP.dec_r1,
    RowsP.dec_r2]

theorem r_valid (y : V3P) (M : RowsP) (cap : IvP) (v0 v1 v2 : ℤ) :
    valid y.dec M.dec cap.dec v0 v1 v2 = kvalid y M cap (encZ v0) (encZ v1) (encZ v2) := by
  have := r_valid' y M cap (encZ v0) (encZ v1) (encZ v2)
  simpa only [dec_encZ] using this



theorem r_dual (p : PathP) (credit lo hi : IvP) (W : V3P) (s : Spec) :
    dual p.dec credit.dec lo.dec hi.dec W.dec s = kdual p credit lo hi W s := by
  cases s with
  | direct t v0 v1 v2 =>
    simp only [dual, kdual, Spec.theta]
    ksimp [r_V3mk, r_allPos, r_weights, r_cost, r_planes]
    cases h1 : kplanes (p.weights lo) W <;> cases h2 : kplanes (p.weights hi) W <;>
      simp only [Option.map_some, Option.map_none, oall, r_valid, band_eq]
  | inter t u0 u1 u2 w0 w1 w2 =>
    simp only [dual, kdual, Spec.theta]
    ksimp [r_V3mk, r_allPos, r_weights, r_cost, r_planes]
    cases h1 : kplanes ⟨iadd p.box.B0 (imul (iofQ (encZ t) ⟨1000000000, 0⟩) p.box.hd0),
        iadd p.box.B1 (imul (iofQ (encZ t) ⟨1000000000, 0⟩) p.box.hd1),
        iadd p.box.B2 (imul (iofQ (encZ t) ⟨1000000000, 0⟩) p.box.hd2)⟩ W <;>
      simp only [Option.map_some, Option.map_none, oall, r_valid, band_eq]


theorem r_gam (g : ℤ) : ofQ g unitZ = (iofQ (encZ g) ⟨1000000000, 0⟩).dec := by
  simp [unitZ]

theorem r_leafOK (q : PathP) (credit lo hi f : IvP) (thr : ℤ) (sm sp : Spec) :
    leafOK q.dec credit.dec lo.dec hi.dec f.dec thr sm sp = kleafOK q credit lo hi f thr sm sp := by
  simp only [leafOK, kleafOK, r_angles]
  cases h : q.angles f with
  | none => rfl
  | some cr =>
    obtain ⟨c, r⟩ := cr
    simp only [Option.map_some, decP_eq, oall]
    ksimp [r_corners]
    cases h1 : kcorners q.box c r (iofQ (encZ thr) ⟨1000, 0⟩) false q.alpha <;>
    cases h2 : kcorners q.box c r (iofQ (encZ thr) ⟨1000, 0⟩) true q.alpha <;>
      simp [r_dual, oall, Bool.and_assoc]

theorem kci_split (q : PathP) (g : Option PathP) (l r : Trace) (lo hi : IvP) (d : ℕ) :
    kcheckInterval q g (.split l r) lo hi d = band (Nat.ble d 16)
      (band (kcheckInterval q g l lo (idivN (iadd lo hi) 2) (d + 1))
            (kcheckInterval q g r (idivN (iadd lo hi) 2) hi (d + 1))) := rfl
theorem kci_leaf1 (q : PathP) (g : Option PathP) (gamma : ℤ) (lo hi : IvP) (d : ℕ) :
    kcheckInterval q g (.leaf1 gamma) lo hi d = band (Nat.ble d 16)
      (oall (kleafF q g lo hi (iofQ (encZ gamma) ⟨1000000000, 0⟩)) fun fc => zlt kT fc.1.lo) := rfl
theorem kci_leaf4 (q : PathP) (g : Option PathP) (gamma thr : ℤ) (sm sp : Spec) (lo hi : IvP)
    (d : ℕ) :
    kcheckInterval q g (.leaf4 gamma thr sm sp) lo hi d = band (Nat.ble d 16)
      (oall (kleafF q g lo hi (iofQ (encZ gamma) ⟨1000000000, 0⟩)) fun fc =>
        kleafOK q fc.2 lo hi fc.1 thr sm sp) := rfl

theorem kci_cut (q : PathP) (g : Option PathP) (k : ℕ) (l r : Trace) (lo hi : IvP) (d : ℕ) :
    kcheckInterval q g (.cut k l r) lo hi d = band (Nat.ble d 16)
      (band (band (band (Nat.blt 0 k) (Nat.blt k 1024)) (zle lo.hi hi.lo))
        (band (kcheckInterval q g l lo (icutPt lo hi k) (d + 1))
          (kcheckInterval q g r (icutPt lo hi k) hi (d + 1)))) := rfl
theorem r_cutPt (lo hi : IvP) (k : ℕ) : cutPt lo.dec hi.dec k = (icutPt lo hi k).dec := by
  simp only [cutPt, icutPt, dec_ipt, dec_zadd, dec_zfdivN, dec_zmulN, dec_zsub, IvP.dec_lo',
    IvP.dec_hi', Nat.cast_ofNat]
  rw [mul_comm]
theorem d_nlt {m k : ℕ} {inst : Decidable (m < k)} : @decide (m < k) inst = Nat.blt m k := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq]

theorem r_checkInterval (q : PathP) (guide : Option PathP) (t : Trace) (lo hi : IvP) (depth : ℕ) :
    checkInterval q.dec (guide.map PathP.dec) lo.dec hi.dec t depth =
      kcheckInterval q guide t lo hi depth := by
  induction t generalizing lo hi depth with
  | split l r ihl ihr =>
    rw [kci_split]
    simp only [checkInterval, d_nle, b_and]
    rw [show divN (add lo.dec hi.dec) 2 = (idivN (iadd lo hi) 2).dec by simp, ihl, ihr]
  | cut k l r ihl ihr =>
    rw [kci_cut]
    simp only [checkInterval, d_nle, d_nlt, b_and]
    rw [r_cutPt, ihl, ihr, IvP.dec_hi', IvP.dec_lo', ← zle_eq]
  | leaf1 gamma =>
    rw [kci_leaf1]
    simp only [checkInterval, d_nle, b_and, r_gam]
    cases guide with
    | none =>
      simp only [Option.map_none, kleafF, r_horizontal, obind_eq]
      cases h : q.horizontal lo hi (iofQ (encZ gamma) ⟨1000000000, 0⟩) <;>
        simp [oall, iLT, srTick] <;> congr 1
    | some g =>
      simp only [Option.map_some, kleafF, r_boosted]
      cases h : q.boosted g lo hi (iofQ (encZ gamma) ⟨1000000000, 0⟩) with
      | none => simp [oall]
      | some fc =>
        obtain ⟨f, c⟩ := fc
        simp [oall, decP_eq, iLT, srTick]
        congr 1
  | leaf4 gamma thr sm sp =>
    rw [kci_leaf4]
    simp only [checkInterval, d_nle, b_and, r_gam]
    cases guide with
    | none =>
      simp only [Option.map_none, kleafF, r_horizontal, obind_eq]
      cases h : q.horizontal lo hi (iofQ (encZ gamma) ⟨1000000000, 0⟩) with
      | none => simp [oall]
      | some f =>
        simp only [Option.map_some, Option.bind_some, oall, r_ofI0, r_leafOK]
    | some g =>
      simp only [Option.map_some, kleafF, r_boosted]
      cases h : q.boosted g lo hi (iofQ (encZ gamma) ⟨1000000000, 0⟩) with
      | none => simp [oall]
      | some fc => obtain ⟨f, c⟩ := fc; simp only [Option.map_some, decP_eq, oall, r_leafOK]





end APSPResearch.Modular.Sr2Cap.CapK

end
end

section

@[expose] public section


/-! # CapK (part 4b): the fast group setup computes exactly the reference setup

`mkPath` is first restated (by `rfl`) through reference-side helpers `rverts`/`rendF`/`rtail`/
`rtail2` whose boundaries match the fast helpers; each piece is then one `ksimp`. -/

namespace APSPResearch.Modular.Sr2Cap.CapK

open SrIval

/-! ## Reference-side restatement of `mkPath` -/

def rverts (P H : V3) (step slope : SrIval) (pts : List V3) : List Vert :=
  pts.map fun x =>
    let U := dot3 x P
    let T := dot3 x H
    ({ U := U, T := T, A := add (sum3 x) (mul step U), Z := add T (mul slope U) } : Vert)

def rendF (box : Box) (M r : SrIval) (x : Vert) : Option (ℤ × ℤ) := do
  let w := add box.h (mul (mul box.C M) x.Z)
  let w0 := sub box.h (mul (mul box.C r) x.Z)
  if !(decide (0 < w.lo) && decide (0 < w0.lo)) then none else
  let lo ← div (mul box.C (sub x.T (mul M x.A))) w
  let hi ← div (mul box.C (add x.T (mul r x.A))) w0
  pure (lo.lo, hi.hi)

def rtail2 (box : Box) (sign : ℤ) (step slope : SrIval) (aux : Option SrIval) (clip : Bool)
    (H P : V3) (verts : List Vert) (base : V3) (low high : ℤ) : Option Path := do
  let left := pt low
  let right := pt high
  let okEnd (v : SrIval) : Bool :=
    (weightsOf base box.hd box.pd sign slope v).allPos && decide (0 < (add step (mul v slope)).lo)
  if !(okEnd left && okEnd right) then none else
  let (factor, lowerB, alpha) ← setAnglesK clip box
  pure ⟨box, sign, step, slope, H, P, verts, base, left, right, factor, lowerB, alpha, aux⟩

def rtail (box : Box) (sign : ℤ) (step slope : SrIval) (aux : Option SrIval) (clip : Bool)
    (H P : V3) (verts : List Vert) : Option Path :=
  let ss := mulInt sign step
  let base : V3 := ⟨add box.B0 (mul ss box.pd0), add box.B1 (mul ss box.pd1),
    add box.B2 (mul ss box.pd2)⟩
  let M := posMaxL [H.i0, H.i1, H.i2]
  let r := posMaxL [neg H.i0, neg H.i1, neg H.i2]
  (verts.mapM (rendF box M r)).bind fun ends =>
    rtail2 box sign step slope aux clip H P verts base (ends.foldl (fun m e => min m e.1) 0)
      (ends.foldl (fun m e => max m e.2) 0)

theorem mkPath_eq (box : Box) (pts : List V3) (sign : ℤ) (step slope : SrIval)
    (aux : Option SrIval) (clip : Bool) :
    mkPath box pts sign step slope aux clip =
      (div box.hd0 box.B0).bind fun H0 => (div box.hd1 box.B1).bind fun H1 =>
      (div box.hd2 box.B2).bind fun H2 =>
      (div (mulInt sign box.pd0) box.B0).bind fun P0 =>
      (div (mulInt sign box.pd1) box.B1).bind fun P1 =>
      (div (mulInt sign box.pd2) box.B2).bind fun P2 =>
      rtail box sign step slope aux clip ⟨H0, H1, H2⟩ ⟨P0, P1, P2⟩
        (rverts ⟨P0, P1, P2⟩ ⟨H0, H1, H2⟩ step slope pts) := rfl

/-! ## Pieces -/

def decZ2 (q : Zp × Zp) : ℤ × ℤ := (q.1.dec, q.2.dec)
def dec3 (x : IvP × IvP × IvP) : SrIval × SrIval × SrIval := (x.1.dec, x.2.1.dec, x.2.2.dec)

theorem some_decZ2 (a b : Zp) : some (a.dec, b.dec) = (some (a, b)).map decZ2 := Eq.trans rfl rfl
theorem some_dec3 (a b c : IvP) : some (a.dec, b.dec, c.dec) = (some (a, b, c)).map dec3 :=
  Eq.trans rfl rfl
theorem r_two (a : Zp) : 2 * a.dec = (zmulN 2 a).dec := by simp
theorem r_piHi : Sr2Cap.piHi = ipiHi.dec := dec_ipiHi.symm
theorem r_Vertmk (a b c d : IvP) : Vert.mk a.dec b.dec c.dec d.dec = (VertP.mk a b c d).dec :=
  Eq.trans rfl rfl
theorem some_decPath (b : BoxP) (s : Zp) (st sl : IvP) (H P : V3P) (vs : List VertP) (base : V3P)
    (l r f lb al : IvP) (aux : Option IvP) :
    some (Path.mk b.dec s.dec st.dec sl.dec H.dec P.dec (vs.map VertP.dec) base.dec l.dec r.dec
      f.dec lb.dec al.dec (aux.map IvP.dec)) =
    (some (PathP.mk b s st sl H P vs base l r f lb al aux)).map PathP.dec := Eq.trans rfl rfl

theorem r_setAngles (b : BoxP) : setAngles b.dec = (ksetAngles b).map dec3 := by
  simp only [setAngles, ksetAngles, ksetAngles.ksetAngles2]
  ksimp [r_two, r_piHi, some_dec3, BoxP.dec_s0, BoxP.dec_s2]

/-- The `sum_clip` tail of `setAnglesClip` (reference side, boundary of `ksetAnglesClip2`). -/
def rclip2 (factor a : SrIval) : Option (SrIval × SrIval × SrIval) :=
  if !(decide (srTick < a.lo)) then none else do
  let q ← inv (sq a)
  let r ← sqrt (Sr2Cap.isub 1 q)
  let j := lower r
  let lowerB := lower (← div (mulInt 2 j) piHi)
  let alpha := lower (divN (sq j) 6)
  pure (factor, lowerB, alpha)

theorem setAnglesClip_eq (box : Box) :
    setAnglesClip box = (setAngles box).bind fun fla =>
      rclip2 fla.1 (sub (add box.s0 box.s2) cutI) := by
  unfold setAnglesClip rclip2
  cases setAngles box with
  | none => rfl
  | some fla => obtain ⟨f, l, a⟩ := fla; rfl

theorem r_clip2 (f a : IvP) : rclip2 f.dec a.dec = (ksetAnglesClip.ksetAnglesClip2 f a).map dec3 := by
  simp only [rclip2, ksetAnglesClip.ksetAnglesClip2]
  ksimp [r_two, r_piHi, some_dec3]

theorem r_setAnglesClip (b : BoxP) : setAnglesClip b.dec = (ksetAnglesClip b).map dec3 := by
  rw [setAnglesClip_eq, r_setAngles]
  unfold ksetAnglesClip
  cases ksetAngles b with
  | none => rfl
  | some fla =>
    obtain ⟨f, l, a⟩ := fla
    rw [Option.map_some, Option.bind_some, obind_eq, Option.bind_some, BoxP.dec_s0, BoxP.dec_s2,
      r_add, r_cutI, r_sub]
    exact r_clip2 f _

theorem setAnglesK_false (b : Box) : setAnglesK false b = setAngles b := by
  simp only [setAnglesK, Bool.false_eq_true, if_false]
theorem setAnglesK_true (b : Box) : setAnglesK true b = setAnglesClip b := by
  simp only [setAnglesK, if_true]
-- (not `rfl`: lazy delta would unfold `ksetAngles` before `bsel` and blow up)
theorem ksetAnglesK_false (b : BoxP) : ksetAnglesK false b = ksetAngles b := by
  rw [ksetAnglesK, bsel_false']
theorem ksetAnglesK_true (b : BoxP) : ksetAnglesK true b = ksetAnglesClip b := by
  rw [ksetAnglesK, bsel_true']

theorem r_setAnglesK (clip : Bool) (b : BoxP) :
    setAnglesK clip b.dec = (ksetAnglesK clip b).map dec3 := by
  cases clip
  · rw [setAnglesK_false, ksetAnglesK_false]; exact r_setAngles b
  · rw [setAnglesK_true, ksetAnglesK_true]; exact r_setAnglesClip b

theorem r_weightsOf (base hd pd : V3P) (sign : Zp) (slope v : IvP) :
    weightsOf base.dec hd.dec pd.dec sign.dec slope.dec v.dec =
      (kweightsOf base hd pd sign slope v).dec := by
  ksimp [weightsOf, kweightsOf, r_V3mk]

theorem kverts_cons (P H : V3P) (step slope : IvP) (x : V3P) (l : List V3P) :
    kverts P H step slope (x :: l) =
      kvert2 step slope x (kdot3 x P) (kdot3 x H) :: kverts P H step slope l := rfl

theorem r_verts (P H : V3P) (step slope : IvP) (l : List V3P) :
    rverts P.dec H.dec step.dec slope.dec (l.map V3P.dec) =
      (kverts P H step slope l).map VertP.dec := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [rverts] at ih ⊢
    rw [List.map_cons, List.map_cons, ih, kverts_cons, List.map_cons]
    congr 1
    ksimp [dot3, sum3, kdot3, ksum3, kvert2, r_Vertmk]

theorem r_rendF (b : BoxP) (M r : IvP) (x : VertP) :
    rendF b.dec M.dec r.dec x.dec = (kend b M r x).map decZ2 := by
  ksimp [rendF, kend, kend2, some_decZ2]

theorem kends_cons (b : BoxP) (M r : IvP) (x : VertP) (l : List VertP) (lo hi : Zp) :
    kends b M r (x :: l) lo hi =
      obind (kend b M r x) fun e => kends b M r l (zmin lo e.1) (zmax hi e.2) := rfl

theorem r_ends {α : Type} (b : BoxP) (M r : IvP) (vs : List VertP) (K : ℤ → ℤ → Option α)
    (lo hi : Zp) :
    ((vs.map VertP.dec).mapM (rendF b.dec M.dec r.dec)).bind (fun ends =>
        K (ends.foldl (fun m e => min m e.1) lo.dec) (ends.foldl (fun m e => max m e.2) hi.dec)) =
      (kends b M r vs lo hi).bind (fun q => K q.1.dec q.2.dec) := by
  induction vs generalizing lo hi with
  | nil => rfl
  | cons x vs ih =>
    rw [List.map_cons, List.mapM_cons, r_rendF, kends_cons, obind_eq]
    cases h : kend b M r x with
    | none => rfl
    | some e =>
      simp only [Option.map_some, Option.bind_some, decZ2, Option.bind_assoc, pure_some',
        bind_bind', List.foldl_cons]
      rw [r_min, r_max]
      exact ih _ _

theorem r_tail2 (b : BoxP) (sign : Zp) (step slope : IvP) (aux : Option IvP) (clip : Bool)
    (H P : V3P) (vs : List VertP) (base : V3P) (low high : Zp) :
    rtail2 b.dec sign.dec step.dec slope.dec (aux.map IvP.dec) clip H.dec P.dec (vs.map VertP.dec)
        base.dec low.dec high.dec =
      (kmkPath3 b sign step slope aux clip H P vs base (ipt low) (ipt high)).map PathP.dec := by
  simp only [rtail2, kmkPath3, kokEnd, r_setAnglesK]
  ksimp [r_weightsOf, r_allPos, dec3, some_decPath]

theorem r_tail (b : BoxP) (sign : Zp) (step slope : IvP) (aux : Option IvP) (clip : Bool)
    (H P : V3P) (vs : List VertP) :
    rtail b.dec sign.dec step.dec slope.dec (aux.map IvP.dec) clip H.dec P.dec (vs.map VertP.dec) =
      (kmkPath2 b sign step slope aux clip H P vs).map PathP.dec := by
  simp only [rtail, kmkPath2, kbase]
  simp only [r_mulIntD, V3P.dec_i0, V3P.dec_i1, V3P.dec_i2, r_neg, r_posMax3, BoxP.dec_B0,
    BoxP.dec_B1, BoxP.dec_B2, BoxP.dec_pd0, BoxP.dec_pd1, BoxP.dec_pd2, r_mul, r_add, r_V3mk]
  rw [show (0 : ℤ) = z0.dec from rfl, r_ends, obind_eq]
  simp only [r_tail2, bind_map_out]

theorem r_mkPath (b : BoxP) (pts : List V3P) (sign : Zp) (step slope : IvP) (aux : Option IvP)
    (clip : Bool) :
    mkPath b.dec (pts.map V3P.dec) sign.dec step.dec slope.dec (aux.map IvP.dec) clip =
      (kmkPath b pts sign step slope aux clip).map PathP.dec := by
  rw [mkPath_eq]
  simp only [BoxP.dec_hd0, BoxP.dec_hd1, BoxP.dec_hd2, BoxP.dec_pd0, BoxP.dec_pd1, BoxP.dec_pd2,
    BoxP.dec_B0, BoxP.dec_B1, BoxP.dec_B2, r_mulIntD, r_div, bind_map_comp, r_V3mk, r_verts,
    r_tail, kmkPath, obind_eq, bind_map_out]

/-! ## The group check -/

theorem r_mkPathE (box : Box) (pts : List V3) (sign : ℤ) (step slope : IvP) (aux : Option IvP)
    (clip : Bool) :
    mkPath box pts sign step.dec slope.dec (aux.map IvP.dec) clip =
      (kmkPath (encBox box) (pts.map encV3) (encZ sign) step slope aux clip).map PathP.dec := by
  rw [← r_mkPath]
  simp only [dec_encBox, List.map_map, Function.comp_def, dec_encV3, List.map_id', dec_encZ]

theorem r_ofQ1000 (x : ℤ) : ofQ x 1000 = (iofQ (encZ x) ⟨1000, 0⟩).dec := by simp

theorem checkGroupK_eq : checkGroupK = checkGroup := by
  funext st box side a b u g
  simp only [checkGroupK, checkGroup]
  cases h : tangent box st.du st.dv (region st.cuts (1 - 2 * (side : ℤ)) a b) with
  | none => rfl
  | some sp =>
    obtain ⟨sbox, pts⟩ := sp
    simp only []
    unfold kgroupBody
    have e1 := r_mkPathE sbox pts (1 - 2 * (side : ℤ)) (iofQ (encZ (u : ℤ)) ⟨1000, 0⟩)
      (iofQ (encZ (if side = 0 then st.slope0 else st.slope1)) ⟨1000, 0⟩) none st.sumClip
    simp only [Option.map_none, ← r_ofQ1000] at e1
    rw [e1]
    cases hk : kmkPath (encBox sbox) (pts.map encV3) (encZ (1 - 2 * (side : ℤ)))
        (iofQ (encZ (u : ℤ)) ⟨1000, 0⟩)
        (iofQ (encZ (if side = 0 then st.slope0 else st.slope1)) ⟨1000, 0⟩) none st.sumClip with
    | none => rfl
    | some p =>
      simp only [Option.map_some]
      cases g with
      | plain t =>
        have c0 := r_checkInterval p none t p.left p.right 0
        simp only [Option.map_none] at c0
        simp only [PathP.dec_left, PathP.dec_right, c0]
      | radial gu gz sd mn =>
        have e2 := r_mkPathE sbox pts (1 - 2 * (side : ℤ)) (iofQ (encZ gu) ⟨1000, 0⟩) (iofN 0)
          (some (iofQ (encZ gz) ⟨1000, 0⟩)) st.sumClip
        simp only [Option.map_some, ← r_ofQ1000, dec_iofN, Nat.cast_zero] at e2
        dsimp only
        rw [e2]
        have hc : (decide (0 < gu) && decide (0 < gz) && decide (gz < 1000)) =
            band (band (zpos (encZ gu)) (zpos (encZ gz))) (zlt (encZ gz) ⟨1000, 0⟩) := by
          simp [band_eq]
        rw [hc, b_and]
        congr 1
        cases hg : kmkPath (encBox sbox) (pts.map encV3) (encZ (1 - 2 * (side : ℤ)))
            (iofQ (encZ gu) ⟨1000, 0⟩) (iofN 0) (some (iofQ (encZ gz) ⟨1000, 0⟩)) st.sumClip with
        | none => rfl
        | some gp =>
          have c1 := r_checkInterval gp none sd gp.left gp.right 0
          have c2 := r_checkInterval p (some gp) mn p.left p.right 0
          simp only [Option.map_none, Option.map_some] at c1 c2
          simp only [Option.map_some, PathP.dec_left, PathP.dec_right, c1, c2, b_and]

/-- **The fast-setup group check is the reference group check.** -/
theorem GroupRec.okK_eq : GroupRec.okK = GroupRec.ok := by
  funext st g
  unfold GroupRec.okK
  rw [checkGroupK_eq]
  rfl


end APSPResearch.Modular.Sr2Cap.CapK

end
end

section

@[expose] public section


/-!
Per tree `T` ∈ {P, F1a, F1b, F2a, F2b, F3a, F4b}: axes `cdT_ax`, settings `cdT_st`, scales
`cdT_s0..2`, literal bound bases `cdT_bs`, forms `cdT_gs`, and the once-per-tree facts
`cdT_forms`, `cdT_wf`, `cdT_cuts`. Also the bundled statement `CapTreeCert` and the chunk
lemmas used by the data files. -/

namespace APSPResearch.Modular.Sr2Cap

theorem capAll_step {α : Type} {l : List α} {p : α → Bool} {i n k : ℕ} (hk : i + n = k)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop k).all p = true) :
    (l.drop i).all p = true := by
  rw [← List.take_append_drop n (l.drop i), List.all_append, h1, List.drop_drop, hk, h2]
  rfl

theorem capAll_drop0 {α : Type} {l : List α} {p : α → Bool}
    (h : (l.drop 0).all p = true) : l.all p = true := h

theorem capAll_nil {α : Type} {l : List α} {p : α → Bool} {k : ℕ} (h : l.length ≤ k) :
    (l.drop k).all p = true := by
  rw [List.drop_eq_nil_of_le h]; rfl

/-- What the replay of one cap tree establishes: the `forms` checks, well-formed forms with
bound bases, the forms are those of `(ax, scales)`, the cut checks of `verify`, and the
tree walk with every sector group certified by `checkGroup`. -/
def CapTreeCert (ax : Axes) (st : Settings) (s0 s1 s2 : ℤ) (gs : List (ℕ × List FT))
    (skel : Node Unit) : Prop :=
  formsOK ax s0 s1 s2 = true ∧ groupsWF gs = true ∧
  (∃ bs, gs = attachB (formGroups ax s0 s1 s2) bs) ∧
  (decide (2 ≤ st.cuts.length) && st.cuts.all (fun x => decide (0 < x) && decide (x < 1000))) = true ∧
  walkP gs (GroupCertified st) Cone3.root skel
    (List.range (st.cuts.length - 1), List.range (st.cuts.length - 1)) 0

/-! ### Tree P -/
def cdP_ax : Axes := ⟨46961166110242990861, 30468428252380774861, 46896536870157456000, 17662074265495888000, 10686731508615240000, 88012202702242990861, 40000000000000000000⟩
def cdP_st : Settings := ⟨[588, 589, 590, 591, 592, 593, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 632, 633, 634, 635, 636, 638, 639, 640, 641, 642, 642, 643, 644, 645, 646, 647, 648, 648, 649, 650, 651, 652], -38, -80, -943, 761, true⟩
def cdP_s0 : ℤ := 100000
def cdP_s1 : ℤ := 154779
def cdP_s2 : ℤ := 791016
def cdP_bs : List (List ℕ) := [[408892099330515261977976169002543603942083460494663680000000000000000,35811270984984043858129395994480314976379429756740963430613999424836403200],[100000,100000,154779,791016],[12,12,12,12,2,26,26,26,24],[2704,2704,2704,2704,6656,6656],[589824,35152],[14623232,68897920],[95051008,2170814464],[1791345920,3527573504]]
def cdP_gs : List (ℕ × List FT) := attachB (formGroups cdP_ax cdP_s0 cdP_s1 cdP_s2) cdP_bs
theorem cdP_forms : formsOK cdP_ax cdP_s0 cdP_s1 cdP_s2 = true := by decide +kernel
theorem cdP_wf : groupsWF cdP_gs = true := by decide +kernel
theorem cdP_cuts : (decide (2 ≤ cdP_st.cuts.length) &&
    cdP_st.cuts.all (fun x => decide (0 < x) && decide (x < 1000))) = true := by decide +kernel

/-! ### Tree F1a -/
def cdF1a_ax : Axes := ⟨115790918399133, 75930580227300, 115268985101918, 43909079827300, 25926849832495, 218162014494313, 99472000000000⟩
def cdF1a_st : Settings := ⟨[611, 618, 635, 644, 659], -36, -56, -466, 1058, true⟩
def cdF1a_s0 : ℤ := 10000
def cdF1a_s1 : ℤ := 17652
def cdF1a_s2 : ℤ := 85479
def cdF1a_bs : List (List ℕ) := [[291610374600469350839856393590035873127502592000000000,30220768758103715192821227005226539090265277664951382865920],[10000,10000,17652,85479],[12,12,12,12,2,26,26,26,24],[2704,2704,2704,2704,6656,6656],[589824,35152],[14623232,68897920],[95051008,2170814464],[1791345920,3527573504]]
def cdF1a_gs : List (ℕ × List FT) := attachB (formGroups cdF1a_ax cdF1a_s0 cdF1a_s1 cdF1a_s2) cdF1a_bs
theorem cdF1a_forms : formsOK cdF1a_ax cdF1a_s0 cdF1a_s1 cdF1a_s2 = true := by decide +kernel
theorem cdF1a_wf : groupsWF cdF1a_gs = true := by decide +kernel
theorem cdF1a_cuts : (decide (2 ≤ cdF1a_st.cuts.length) &&
    cdF1a_st.cuts.all (fun x => decide (0 < x) && decide (x < 1000))) = true := by decide +kernel

/-! ### Tree F1b -/
def cdF1b_ax : Axes := ⟨108918643439134, 72291017410373, 107948268425231, 40576417010372, 23871504228957, 208145121674168, 96367000000000⟩
def cdF1b_st : Settings := ⟨[602, 606, 611, 625, 625, 632, 640, 645, 652], -14, -51, -301, 736, true⟩
def cdF1b_s0 : ℤ := 10000
def cdF1b_s1 : ℤ := 18267
def cdF1b_s2 : ℤ := 89686
def cdF1b_bs : List (List ℕ) := [[272147578210710777685652951178205723953609881600000000,32127752509732204184333420467827674218356621284049157608448],[10000,10000,18267,89686],[12,12,12,12,2,26,26,26,24],[2704,2704,2704,2704,6656,6656],[589824,35152],[14623232,68897920],[95051008,2170814464],[1791345920,3527573504]]
def cdF1b_gs : List (ℕ × List FT) := attachB (formGroups cdF1b_ax cdF1b_s0 cdF1b_s1 cdF1b_s2) cdF1b_bs
theorem cdF1b_forms : formsOK cdF1b_ax cdF1b_s0 cdF1b_s1 cdF1b_s2 = true := by decide +kernel
theorem cdF1b_wf : groupsWF cdF1b_gs = true := by decide +kernel
theorem cdF1b_cuts : (decide (2 ≤ cdF1b_st.cuts.length) &&
    cdF1b_st.cuts.all (fun x => decide (0 < x) && decide (x < 1000))) = true := by decide +kernel

/-! ### Tree F2a -/
def cdF2a_ax : Axes := ⟨112468429128933, 73640938786124, 111499038601016, 42088138386124, 25546061229252, 211533005086888, 96367000000000⟩
def cdF2a_st : Settings := ⟨[591, 606, 623, 638, 651], -43, -74, -430, 724, true⟩
def cdF2a_s0 : ℤ := 10000
def cdF2a_s1 : ℤ := 16087
def cdF2a_s2 : ℤ := 81356
def cdF2a_bs : List (List ℕ) := [[243764829259420312844613243985759345044029952000000000,23023300335294407503086763300650726663063635255861519990784],[10000,10000,16087,81356],[12,12,12,12,2,26,26,26,24],[2704,2704,2704,2704,6656,6656],[589824,35152],[14623232,68897920],[95051008,2170814464],[1791345920,3527573504]]
def cdF2a_gs : List (ℕ × List FT) := attachB (formGroups cdF2a_ax cdF2a_s0 cdF2a_s1 cdF2a_s2) cdF2a_bs
theorem cdF2a_forms : formsOK cdF2a_ax cdF2a_s0 cdF2a_s1 cdF2a_s2 = true := by decide +kernel
theorem cdF2a_wf : groupsWF cdF2a_gs = true := by decide +kernel
theorem cdF2a_cuts : (decide (2 ≤ cdF2a_st.cuts.length) &&
    cdF2a_st.cuts.all (fun x => decide (0 < x) && decide (x < 1000))) = true := by decide +kernel

/-! ### Tree F2b -/
def cdF2b_ax : Axes := ⟨110627072196990, 73039551325751, 109335705375410, 41466750925751, 25199593012906, 208477857079543, 95017000000000⟩
def cdF2b_st : Settings := ⟨[593, 606, 626, 634, 659], -45, -83, -457, 694, true⟩
def cdF2b_s0 : ℤ := 10000
def cdF2b_s1 : ℤ := 15751
def cdF2b_s2 : ℤ := 80070
def cdF2b_bs : List (List ℕ) := [[228341133701716926107487131653610524437659699200000000,21096288146212155120723957033453433279597986495407380537344],[10000,10000,15751,80070],[12,12,12,12,2,26,26,26,24],[2704,2704,2704,2704,6656,6656],[589824,35152],[14623232,68897920],[95051008,2170814464],[1791345920,3527573504]]
def cdF2b_gs : List (ℕ × List FT) := attachB (formGroups cdF2b_ax cdF2b_s0 cdF2b_s1 cdF2b_s2) cdF2b_bs
theorem cdF2b_forms : formsOK cdF2b_ax cdF2b_s0 cdF2b_s1 cdF2b_s2 = true := by decide +kernel
theorem cdF2b_wf : groupsWF cdF2b_gs = true := by decide +kernel
theorem cdF2b_cuts : (decide (2 ≤ cdF2b_st.cuts.length) &&
    cdF2b_st.cuts.all (fun x => decide (0 < x) && decide (x < 1000))) = true := by decide +kernel

/-! ### Tree F3a -/
def cdF3a_ax : Axes := ⟨112082168261999, 72040178823580, 110698421559772, 39114176009431, 25373660927631, 209299712549451, 95017000000000⟩
def cdF3a_st : Settings := ⟨[589, 614, 639], -38, -107, -1176, 745, true⟩
def cdF3a_s0 : ℤ := 10000
def cdF3a_s1 : ℤ := 11655
def cdF3a_s2 : ℤ := 71652
def cdF3a_bs : List (List ℕ) := [[169165736898537621442732682917383253552585196800000000,12426752328899009280539857158726831972105781147611678157824],[10000,10000,11655,71652],[12,12,12,12,2,26,26,26,24],[2704,2704,2704,2704,6656,6656],[589824,35152],[14623232,68897920],[95051008,2170814464],[1791345920,3527573504]]
def cdF3a_gs : List (ℕ × List FT) := attachB (formGroups cdF3a_ax cdF3a_s0 cdF3a_s1 cdF3a_s2) cdF3a_bs
theorem cdF3a_forms : formsOK cdF3a_ax cdF3a_s0 cdF3a_s1 cdF3a_s2 = true := by decide +kernel
theorem cdF3a_wf : groupsWF cdF3a_gs = true := by decide +kernel
theorem cdF3a_cuts : (decide (2 ≤ cdF3a_st.cuts.length) &&
    cdF3a_st.cuts.all (fun x => decide (0 < x) && decide (x < 1000))) = true := by decide +kernel

/-! ### Tree F4b -/
def cdF4b_ax : Axes := ⟨79336571664118, 57155880255944, 77444685643079, 27358879855943, 19619253645838, 160707054742262, 78927400000000⟩
def cdF4b_st : Settings := ⟨[290, 317, 360, 383, 408, 436, 465, 487, 510], 2, -65, -484, 263, true⟩
def cdF4b_s0 : ℤ := 10000
def cdF4b_s1 : ℤ := 8205
def cdF4b_s2 : ℤ := 66245
def cdF4b_bs : List (List ℕ) := [[64374276832330980810861251914882700694011520000000000,4705310834650638596942717040382900738696884764524304160000],[10000,10000,8205,66245],[12,12,12,12,2,26,26,26,24],[2704,2704,2704,2704,6656,6656],[589824,35152],[14623232,68897920],[95051008,2170814464],[1791345920,3527573504]]
def cdF4b_gs : List (ℕ × List FT) := attachB (formGroups cdF4b_ax cdF4b_s0 cdF4b_s1 cdF4b_s2) cdF4b_bs
theorem cdF4b_forms : formsOK cdF4b_ax cdF4b_s0 cdF4b_s1 cdF4b_s2 = true := by decide +kernel
theorem cdF4b_wf : groupsWF cdF4b_gs = true := by decide +kernel
theorem cdF4b_cuts : (decide (2 ≤ cdF4b_st.cuts.length) &&
    cdF4b_st.cuts.all (fun x => decide (0 < x) && decide (x < 1000))) = true := by decide +kernel

/-! Data representation only. GroupRec.ok and the checker are unchanged. -/

/-- Force each quotient before using it as the input of the next digit. -/
noncomputable def sr2StreamForce {α : Sort _} (n : ℕ) (f : ℕ → α) : α :=
  @Nat.rec (fun _ => α) (f 0) (fun j _ => f (j + 1)) n

/-- A variable-width stream for the primary proof with rounded dual vectors.
    The result is a regular checker input with every full integer restored. -/
noncomputable def sr2Stream (B k : ℕ) : ℕ → List ℕ :=
  @Nat.rec (fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ next n =>
      let t := Nat.mod n 4
      if t < 3 then t :: sr2StreamForce (Nat.div n 4) next
      else if Nat.mod n 8 = 3 then
        Nat.mod (Nat.div n 8) 1024 :: sr2StreamForce (Nat.div n 8192) next
      else if Nat.mod n 16 = 7 then
        (Nat.mod (Nat.div n 16) 2048 * 16777216) ::
          sr2StreamForce (Nat.div n 32768) next
      else if Nat.mod n 32 = 15 then
        (Nat.mod (Nat.div n 32) 131072 * 262144) ::
          sr2StreamForce (Nat.div n 4194304) next
      else
        Nat.mod (Nat.div n 32) B :: sr2StreamForce (Nat.div n (32 * B)) next)
    k

/-! ### Packed data decoders (SHRCAP)
The data files store each group's word list as one Nat literal and each box as one Nat literal;
these decoders are evaluated by the kernel (`Nat.div`/`Nat.mod`/`Nat.pow` are GMP-accelerated). -/



/-- Digit `i` of `n` in base `b`, as an integer with offset `o`. -/
noncomputable def capPkZ (b o n i : ℕ) : ℤ :=
  Int.subNatNat (Nat.mod (Nat.div n (Nat.pow b i)) b) o

/-- A packed box: 42 offset digits `lo hi` per field, in field order. -/
noncomputable def capPkBox (b o n : ℕ) : Box :=
  ⟨⟨capPkZ b o n 0, capPkZ b o n 1⟩, ⟨capPkZ b o n 2, capPkZ b o n 3⟩, ⟨capPkZ b o n 4, capPkZ b o n 5⟩,
   ⟨capPkZ b o n 6, capPkZ b o n 7⟩, ⟨capPkZ b o n 8, capPkZ b o n 9⟩, ⟨capPkZ b o n 10, capPkZ b o n 11⟩,
   ⟨capPkZ b o n 12, capPkZ b o n 13⟩, ⟨capPkZ b o n 14, capPkZ b o n 15⟩,
   ⟨capPkZ b o n 16, capPkZ b o n 17⟩, ⟨capPkZ b o n 18, capPkZ b o n 19⟩,
   ⟨capPkZ b o n 20, capPkZ b o n 21⟩, ⟨capPkZ b o n 22, capPkZ b o n 23⟩,
   ⟨capPkZ b o n 24, capPkZ b o n 25⟩, ⟨capPkZ b o n 26, capPkZ b o n 27⟩,
   ⟨capPkZ b o n 28, capPkZ b o n 29⟩, ⟨capPkZ b o n 30, capPkZ b o n 31⟩,
   ⟨capPkZ b o n 32, capPkZ b o n 33⟩, ⟨capPkZ b o n 34, capPkZ b o n 35⟩,
   ⟨capPkZ b o n 36, capPkZ b o n 37⟩, ⟨capPkZ b o n 38, capPkZ b o n 39⟩,
   ⟨capPkZ b o n 40, capPkZ b o n 41⟩⟩

end APSPResearch.Modular.Sr2Cap

end
end

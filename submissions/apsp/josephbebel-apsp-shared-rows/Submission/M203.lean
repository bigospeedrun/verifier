module

public import Submission.M202
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-! # CapK (part 1b): `Zp.dec` commutes with every operation -/

namespace APSPResearch.Modular.Sr2Cap.CapK

open SrIval

@[simp] theorem bsel_true {α : Sort _} (t e : α) : bsel true t e = t := rfl
@[simp] theorem bsel_false {α : Sort _} (t e : α) : bsel false t e = e := rfl
theorem bsel_eq_ite {α : Sort _} (c : Bool) (t e : α) : bsel c t e = if c = true then t else e := by
  cases c <;> rfl
@[simp] theorem band_eq (a b : Bool) : band a b = (a && b) := by cases a <;> rfl
@[simp] theorem bor_eq (a b : Bool) : bor a b = (a || b) := by cases a <;> rfl
@[simp] theorem obind_eq {α β : Type} (o : Option α) (k : α → Option β) : obind o k = o.bind k := by
  cases o <;> rfl
@[simp] theorem oall_none {α : Type} (k : α → Bool) : oall none k = false := rfl
@[simp] theorem oall_some {α : Type} (a : α) (k : α → Bool) : oall (some a) k = k a := rfl

@[simp] theorem nat_div_eq' (a b : ℕ) : Nat.div a b = a / b := rfl
@[simp] theorem nat_sub_eq' (a b : ℕ) : Nat.sub a b = a - b := rfl
@[simp] theorem dec_mk (p n : ℕ) : (Zp.dec ⟨p, n⟩) = (p : ℤ) - n := rfl
@[simp] theorem dec_encZ (z : ℤ) : (encZ z).dec = z := by
  simp only [encZ, Zp.dec]; omega
@[simp] theorem dec_z0 : z0.dec = 0 := rfl
@[simp] theorem dec_zadd (a b : Zp) : (zadd a b).dec = a.dec + b.dec := by
  simp only [zadd, Zp.dec, Nat.add_eq]; push_cast; ring
@[simp] theorem dec_zsub (a b : Zp) : (zsub a b).dec = a.dec - b.dec := by
  simp only [zsub, Zp.dec, Nat.add_eq]; push_cast; ring
@[simp] theorem dec_zneg (a : Zp) : (zneg a).dec = -a.dec := by
  simp only [zneg, Zp.dec]; ring
@[simp] theorem dec_zmul (a b : Zp) : (zmul a b).dec = a.dec * b.dec := by
  simp only [zmul, Zp.dec, Nat.add_eq, Nat.mul_eq]; push_cast; ring
@[simp] theorem dec_zmulN (k : ℕ) (a : Zp) : (zmulN k a).dec = (k : ℤ) * a.dec := by
  simp only [zmulN, Zp.dec, Nat.mul_eq]; push_cast; ring
@[simp] theorem zle_eq (a b : Zp) : zle a b = decide (a.dec ≤ b.dec) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp only [zle, Zp.dec, Nat.add_eq, Nat.ble_eq]; omega
@[simp] theorem zlt_eq (a b : Zp) : zlt a b = decide (a.dec < b.dec) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp only [zlt, Zp.dec, Nat.add_eq, Nat.blt_eq]; omega
@[simp] theorem zeq_eq (a b : Zp) : zeq a b = decide (a.dec = b.dec) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp only [zeq, Zp.dec, Nat.add_eq, Nat.beq_eq]; omega
@[simp] theorem znn_eq (a : Zp) : znn a = decide (0 ≤ a.dec) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp only [znn, Zp.dec, Nat.ble_eq]; omega
@[simp] theorem zpos_eq (a : Zp) : zpos a = decide (0 < a.dec) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp only [zpos, Zp.dec, Nat.blt_eq]; omega
@[simp] theorem dec_zmin (a b : Zp) : (zmin a b).dec = min a.dec b.dec := by
  simp only [zmin, bsel_eq_ite, zle_eq, decide_eq_true_eq]
  split <;> omega
@[simp] theorem dec_zmax (a b : Zp) : (zmax a b).dec = max a.dec b.dec := by
  simp only [zmax, bsel_eq_ite, zle_eq, decide_eq_true_eq]
  split <;> omega

theorem negdiv (k m : ℕ) (hm : 0 < m) : (-(k:ℤ)) / (m:ℤ) = -(((k + (m - 1)) / m : ℕ) : ℤ) := by
  rw [Int.ediv_eq_iff_of_pos (by omega)]
  have h1 := Nat.div_add_mod (k + (m - 1)) m
  have h2 := Nat.mod_lt (k + (m - 1)) hm
  generalize (k + (m - 1)) / m = q at h1 h2 ⊢
  generalize (k + (m - 1)) % m = r at h1 h2 ⊢
  have h3 : ((m:ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by omega
  zify at h1 h2
  constructor <;> nlinarith

/-- `Int.ediv` of `p - n` by a natural, computed on naturals. -/
theorem ediv_nat (p n m : ℕ) : ((p : ℤ) - n) / (m : ℤ) =
    if n ≤ p then (((p - n) / m : ℕ) : ℤ) else -((((n - p) + (m - 1)) / m : ℕ) : ℤ) := by
  split
  · rename_i h
    rw [show ((p : ℤ) - n) = ((p - n : ℕ) : ℤ) by omega, Int.natCast_ediv]
  · rename_i h
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    · rw [show ((p : ℤ) - n) = -((n - p : ℕ) : ℤ) by omega, negdiv _ _ hm]

@[simp] theorem dec_zfdivN (a : Zp) (m : ℕ) : (zfdivN a m).dec = a.dec / (m : ℤ) := by
  conv_rhs => rw [Zp.dec, ediv_nat]
  simp only [zfdivN, bsel_eq_ite, Nat.ble_eq, nat_div_eq', nat_sub_eq', Nat.add_eq]
  split <;> simp

@[simp] theorem dec_zcdivN (a : Zp) (m : ℕ) : (zcdivN a m).dec = -((-a.dec) / (m : ℤ)) := by
  conv_rhs => rw [show -a.dec = (a.n : ℤ) - a.p by simp only [Zp.dec]; ring, ediv_nat]
  simp only [zcdivN, bsel_eq_ite, Nat.ble_eq, nat_div_eq', nat_sub_eq', Nat.add_eq]
  split <;> simp

@[simp] theorem dec_zediv (a b : Zp) : (zediv a b).dec = a.dec / b.dec := by
  simp only [zediv, bsel_eq_ite, Nat.ble_eq, nat_sub_eq']
  split
  · rename_i h
    rw [dec_zneg, dec_zfdivN, show b.dec = -((b.n - b.p : ℕ) : ℤ) by simp only [Zp.dec]; omega,
      Int.ediv_neg]
  · rename_i h
    rw [dec_zfdivN, show b.dec = ((b.p - b.n : ℕ) : ℤ) by simp only [Zp.dec]; omega]

@[simp] theorem dec_zcdiv (a b : Zp) : (zcdiv a b).dec = -((-a.dec) / b.dec) := by
  simp [zcdiv]

@[simp] theorem ztoNat_eq (a : Zp) : (ztoNat a : ℤ) = a.dec.toNat := by
  simp only [ztoNat, Zp.dec, Nat.sub_eq]; omega

/-! ## Intervals -/

@[simp] theorem IvP.dec_lo (I : IvP) : I.dec.lo = I.lo.dec := rfl
@[simp] theorem IvP.dec_hi (I : IvP) : I.dec.hi = I.hi.dec := rfl
@[simp] theorem dec_encI (I : SrIval) : (encI I).dec = I := by
  cases I; simp [encI, IvP.dec]

theorem sr_ext {I J : SrIval} (h1 : I.lo = J.lo) (h2 : I.hi = J.hi) : I = J := by
  cases I; cases J; simp_all

@[simp] theorem tick_eq : srTick = ((100000000000000 : ℕ) : ℤ) := rfl
@[simp] theorem srFloorDiv_eq (a b : ℤ) : srFloorDiv a b = a / b := rfl
@[simp] theorem srCeilDiv_eq (a b : ℤ) : srCeilDiv a b = -((-a) / b) := rfl

@[simp] theorem dec_ipt (x : Zp) : (ipt x).dec = pt x.dec := rfl
@[simp] theorem dec_iofN (k : ℕ) : (iofN k).dec = ofI (k : ℤ) := by
  apply sr_ext <;> simp [iofN, ofI, IvP.dec]
@[simp] theorem dec_iofQ (a b : Zp) : (iofQ a b).dec = ofQ a.dec b.dec := by
  apply sr_ext <;> simp [iofQ, ofQ, IvP.dec, mul_comm]
@[simp] theorem dec_iofQN (a : Zp) (b : ℕ) : (iofQN a b).dec = ofQ a.dec (b : ℤ) := by
  apply sr_ext <;> simp [iofQN, ofQ, IvP.dec, mul_comm]
@[simp] theorem dec_iaddI (I : IvP) (n : Zp) : (iaddI I n).dec = addI I.dec n.dec := by
  apply sr_ext <;> simp [iaddI, addI, IvP.dec, mul_comm]
@[simp] theorem dec_isubI (n : Zp) (I : IvP) : (isubI n I).dec = Sr2Cap.isub n.dec I.dec := by
  apply sr_ext <;> simp [isubI, Sr2Cap.isub, IvP.dec, mul_comm]
@[simp] theorem dec_idivN (I : IvP) (b : ℕ) : (idivN I b).dec = divN I.dec (b : ℤ) := by
  apply sr_ext <;> simp [idivN, divN, IvP.dec]
@[simp] theorem dec_ineg (I : IvP) : (ineg I).dec = neg I.dec := by
  apply sr_ext <;> simp [ineg, neg, IvP.dec]
@[simp] theorem dec_iadd (I J : IvP) : (iadd I J).dec = add I.dec J.dec := by
  apply sr_ext <;> simp [iadd, add, IvP.dec]
@[simp] theorem dec_isub (I J : IvP) : (isub I J).dec = sub I.dec J.dec := by
  apply sr_ext <;> simp [isub, sub, IvP.dec]
@[simp] theorem dec_ilower (I : IvP) : (ilower I).dec = lower I.dec := rfl
@[simp] theorem dec_iupper (I : IvP) : (iupper I).dec = upper I.dec := rfl
@[simp] theorem dec_imulInt (n : Zp) (I : IvP) : (imulInt n I).dec = mulInt n.dec I.dec := by
  simp only [imulInt, SrIval.mulInt, bsel_eq_ite, znn_eq, decide_eq_true_eq]
  split <;> apply sr_ext <;> simp [IvP.dec]
@[simp] theorem dec_imul (I J : IvP) : (imul I J).dec = SrIval.mul I.dec J.dec := by
  by_cases h : 0 ≤ I.lo.dec ∧ 0 ≤ J.lo.dec
  · have h' : (0 ≤ I.dec.lo ∧ 0 ≤ J.dec.lo) := h
    rw [SrIval.mul, if_pos h']
    simp only [imul, bsel_eq_ite, band_eq, znn_eq, Bool.and_eq_true, decide_eq_true_eq, if_pos h]
    apply sr_ext <;> simp [IvP.dec]
  · have h' : ¬(0 ≤ I.dec.lo ∧ 0 ≤ J.dec.lo) := h
    rw [SrIval.mul, if_neg h']
    simp only [imul, bsel_eq_ite, band_eq, znn_eq, Bool.and_eq_true, decide_eq_true_eq, if_neg h]
    apply sr_ext <;> simp [imulG, IvP.dec]
@[simp] theorem dec_isq (I : IvP) : (isq I).dec = SrIval.sq I.dec := by
  by_cases h1 : 0 ≤ I.lo.dec
  · have h1' : 0 ≤ I.dec.lo := h1
    rw [SrIval.sq, if_pos h1']; simp [isq, bsel_eq_ite, h1]
  · have h1' : ¬ 0 ≤ I.dec.lo := h1
    rw [SrIval.sq, if_neg h1']
    by_cases h2 : I.hi.dec < 0
    · have h2' : I.dec.hi < 0 := h2
      rw [if_pos h2']; simp [isq, bsel_eq_ite, h1, h2]
    · have h2' : ¬ I.dec.hi < 0 := h2
      rw [if_neg h2']; simp only [isq, bsel_eq_ite, znn_eq, zlt_eq, decide_eq_true_eq, h1, h2,
        dec_z0, if_false]
      apply sr_ext <;> simp [IvP.dec]
theorem dec_idiv (I J : IvP) : (idiv I J).map IvP.dec = SrIval.div I.dec J.dec := by
  by_cases h : 0 < J.lo.dec
  · have h' : 0 < J.dec.lo := h
    rw [SrIval.div, if_pos h']
    simp only [idiv, bsel_eq_ite, zpos_eq, decide_eq_true_eq, if_pos h, Option.map_some]
    congr 1; apply sr_ext
    · by_cases h2 : 0 ≤ I.lo.dec <;> simp [IvP.dec, h2, bsel_eq_ite, mul_comm]
    · by_cases h2 : 0 ≤ I.hi.dec <;> simp [IvP.dec, h2, bsel_eq_ite, mul_comm]
  · have h' : ¬ 0 < J.dec.lo := h
    rw [SrIval.div, if_neg h']
    simp [idiv, bsel_eq_ite, h]
theorem ztoNat_eq' (a : Zp) : ztoNat a = a.dec.toNat := by
  have := ztoNat_eq a; omega
theorem klog2_eq (n : ℕ) : klog2 n = Nat.log2 n := by
  unfold klog2
  cases h : band (Nat.ble (Nat.pow 2 (klog2g n)) n) (Nat.blt n (Nat.pow 2 (Nat.add (klog2g n) 1)))
  · exact (show ∀ a b : ℕ, bsel false a b = b from fun _ _ => rfl) _ _
  · simp only [band_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    simp only [bsel]
    have h0 : n ≠ 0 := by
      intro hn; subst hn
      have := Nat.one_le_two_pow (n := klog2g 0)
      simp only [Nat.pow_eq] at h; omega
    exact ((Nat.log2_eq_iff h0).2 ⟨h.1, h.2⟩).symm

theorem sqrt_unique {n a : ℕ} (h1 : a * a ≤ n) (h2 : n < (a + 1) * (a + 1)) : a = Nat.sqrt n := by
  have s1 := Nat.sqrt_le n
  have s2 := Nat.lt_succ_sqrt n
  rcases Nat.lt_trichotomy a (Nat.sqrt n) with h | h | h
  · exfalso
    have : (a + 1) * (a + 1) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_self_le_mul_self h
    omega
  · exact h
  · exfalso
    have : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ a * a := Nat.mul_self_le_mul_self h
    simp only [Nat.succ_eq_add_one] at s2
    omega

theorem ksqrt_eq (n : ℕ) : ksqrt n = Nat.sqrt n := by
  unfold ksqrt
  cases h : band (Nat.ble (Nat.mul (ksqrtg n) (ksqrtg n)) n)
      (Nat.blt n (Nat.mul (Nat.add (ksqrtg n) 1) (Nat.add (ksqrtg n) 1)))
  · exact (show ∀ a b : ℕ, bsel false a b = b from fun _ _ => rfl) _ _
  · simp only [band_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.mul_eq, Nat.add_eq] at h
    rw [show ∀ a b : ℕ, bsel true a b = a from fun _ _ => rfl]
    exact sqrt_unique h.1 h.2

theorem dec_isqrt (I : IvP) : (isqrt I).map IvP.dec = SrIval.sqrt I.dec := by
  by_cases h : 0 ≤ I.lo.dec ∧ I.lo.dec ≤ I.hi.dec
  · have h' : 0 ≤ I.dec.lo ∧ I.dec.lo ≤ I.dec.hi := h
    rw [SrIval.sqrt, if_pos h']
    simp only [isqrt, bsel_eq_ite, band_eq, znn_eq, zle_eq, Bool.and_eq_true, decide_eq_true_eq,
      if_pos h, Option.map_some, ksqrt_eq]
    rw [ztoNat_eq', ztoNat_eq']
    simp only [IvP.dec, dec_mk, Nat.cast_zero, sub_zero, Nat.mul_eq, Nat.add_eq, Nat.cast_add,
      Nat.cast_one]
    rfl
  · have h' : ¬ (0 ≤ I.dec.lo ∧ I.dec.lo ≤ I.dec.hi) := h
    rw [SrIval.sqrt, if_neg h']
    simp only [isqrt, bsel_eq_ite, band_eq, znn_eq, zle_eq, Bool.and_eq_true, decide_eq_true_eq,
      if_neg h, Option.map_none]
theorem ifoldMaxHi_eq (l : List IvP) (m : Zp) :
    (ifoldMaxHi l m).dec = (l.map IvP.dec).foldl (fun m I => max m I.hi) m.dec := by
  induction l generalizing m with
  | nil => rfl
  | cons I l ih => simp only [ifoldMaxHi] at ih ⊢; rw [ih]; simp
theorem ifoldMinLo_eq (l : List IvP) (m : Zp) :
    (ifoldMinLo l m).dec = (l.map IvP.dec).foldl (fun m I => min m I.lo) m.dec := by
  induction l generalizing m with
  | nil => rfl
  | cons I l ih => simp only [ifoldMinLo] at ih ⊢; rw [ih]; simp
@[simp] theorem dec_iposMaxL (l : List IvP) : (iposMaxL l).dec = posMaxL (l.map IvP.dec) := by
  simp [iposMaxL, posMaxL, ifoldMaxHi_eq]
@[simp] theorem dec_iminLo (a : IvP) (l : List IvP) : (iminLo a l).dec = minLo a.dec (l.map IvP.dec) := by
  simp [iminLo, minLo, ifoldMinLo_eq]
@[simp] theorem dec_ipiHi : ipiHi.dec = Sr2Cap.piHi := by simp [ipiHi, Sr2Cap.piHi]
@[simp] theorem dec_icutI : icutI.dec = cutI := by simp [icutI, cutI]
theorem dec_iinv (y : IvP) : (iinv y).map IvP.dec = inv y.dec := by
  simp [iinv, inv, dec_idiv]

end APSPResearch.Modular.Sr2Cap.CapK

end
end

section

@[expose] public section


/-! # CapK (part 6): the fast box check equals `NodeRec.boxOK` -/

namespace APSPResearch.Modular.Sr2Cap.CapK

open SrIval

theorem kvpLoop_eq (d k : ℕ) (acc : List ℕ) :
    kvpLoop d k acc = (List.range k).filter (fun f => decide (f / (d + 1) + f % (d + 1) ≤ d)) ++ acc := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    show kvpLoop d k (bsel (kvpTest d k) (k :: acc) acc) = _
    rw [ih, List.range_succ, List.filter_append, List.append_assoc]
    congr 1
    have : kvpTest d k = decide (k / (d + 1) + k % (d + 1) ≤ d) := by
      show Nat.ble (k / (d + 1) + k % (d + 1)) d = _
      rw [Bool.eq_iff_iff, Nat.ble_eq]; simp
    cases h : decide (k / (d + 1) + k % (d + 1) ≤ d) <;> simp_all [bsel]

theorem kValidPos_eq (d : ℕ) : kValidPos d = validPos d := by
  rw [kValidPos, kvpLoop_eq, List.append_nil]; rfl

theorem kratTick_eq (hx hy x y : ℕ) :
    ((kratTick hx hy x y).1.dec, (kratTick hx hy x y).2.dec) = ratTick hx hy x y := by
  unfold kratTick ratTick
  cases h : Nat.ble hx x <;> simp [bsel, h, Zp.dec, Int.negOfNat_eq]

/-- proof device: the accumulator update of `khullS` -/
noncomputable def kacc (r : Zp × Zp) (acc : Option (Zp × Zp)) : Option (Zp × Zp) :=
  @Option.rec (Zp × Zp) (fun _ => Option (Zp × Zp)) (some r)
    (fun q => some (zmin r.1 q.1, zmax q.2 r.2)) acc

def dz (q : Zp × Zp) : ℤ × ℤ := (q.1.dec, q.2.dec)

def mergeO : Option (ℤ × ℤ) → ℤ × ℤ → ℤ × ℤ
  | none, h => h
  | some a, h => (min h.1 a.1, max a.2 h.2)

theorem pick_eq (r q : Zp × Zp) (k : Option (Zp × Zp) → Option (Zp × Zp)) :
    bsel (zle r.1 q.1) (bsel (zle q.2 r.2) (k (some r)) (k (some (r.1, q.2))))
      (bsel (zle q.2 r.2) (k (some (q.1, r.2))) (k (some q))) =
    k (some (zmin r.1 q.1, zmax q.2 r.2)) := by
  unfold zmin zmax
  cases zle r.1 q.1 <;> cases zle q.2 r.2 <;> rfl

theorem khullS_cons (Wn Wd mn md hn hd Mn Md f : ℕ) (fs : List ℕ) (acc : Option (Zp × Zp)) :
    khullS Wn Wd mn md hn hd Mn Md (f :: fs) acc =
      bsel (Nat.blt hd (digit Wd md Md f))
        (khullS Wn Wd mn md hn hd Mn Md fs
          (kacc (kratTick hn hd (digit Wn mn Mn f) (digit Wd md Md f)) acc)) none := by
  cases acc with
  | none => rfl
  | some q =>
    show bsel _ _ none = bsel _ _ none
    congr 1
    exact pick_eq _ _ _

theorem kacc_dz (r : Zp × Zp) (acc : Option (Zp × Zp)) :
    (kacc r acc).map dz = some (mergeO (acc.map dz) (dz r)) := by
  cases acc with
  | none => rfl
  | some q =>
    simp only [kacc, Option.map_some, mergeO, dz, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rw [dec_zmin]
    · rw [dec_zmax]

theorem khullS_spec (Wn Wd mn md hn hd Mn Md : ℕ) (l : List ℕ) :
    ∀ acc, l ≠ [] → (khullS Wn Wd mn md hn hd Mn Md l acc).map dz =
      (hullList Wn Wd mn md hn hd Mn Md l).map (mergeO (acc.map dz)) := by
  induction l with
  | nil => intro _ h; exact absurd rfl h
  | cons f fs ih =>
    intro acc _
    rw [khullS_cons, hullList]
    cases hb : Nat.blt hd (digit Wd md Md f)
    · simp [bsel, hb]
    · simp only [bsel, if_true]
      have hr : dz (kratTick hn hd (digit Wn mn Mn f) (digit Wd md Md f)) =
          ratTick hn hd (digit Wn mn Mn f) (digit Wd md Md f) := kratTick_eq _ _ _ _
      cases fs with
      | nil =>
        show (kacc _ acc).map dz = _
        rw [kacc_dz, hr]; rfl
      | cons g gs =>
        rw [ih _ (List.cons_ne_nil _ _), kacc_dz, hr]
        show _ = Option.map _ (match hullList Wn Wd mn md hn hd Mn Md (g :: gs) with
          | some (lo, hi) => _ | none => none)
        cases hullList Wn Wd mn md hn hd Mn Md (g :: gs) with
        | none => rfl
        | some lh =>
          obtain ⟨lo, hi⟩ := lh
          cases acc with
          | none =>
            simp only [Option.map_some, Option.map_none, mergeO, Option.some.injEq, Prod.mk.injEq,
              and_true]
            exact min_comm _ _
          | some a =>
            simp only [Option.map_some, mergeO, Option.some.injEq, Prod.mk.injEq]
            constructor <;> simp only [min_def, max_def] <;> split_ifs <;> omega

theorem khull_eq (Wn Wd mn md hn hd Mn Md : ℕ) (l : List ℕ) :
    (khull Wn Wd mn md hn hd Mn Md l).map (fun q => (q.1.dec, q.2.dec)) =
      hullList Wn Wd mn md hn hd Mn Md l := by
  cases l with
  | nil => rfl
  | cons f fs =>
    have := khullS_spec Wn Wd mn md hn hd Mn Md (f :: fs) none (List.cons_ne_nil _ _)
    simp only [Option.map_none] at this
    show Option.map dz _ = _
    rw [khull, this]
    cases hullList Wn Wd mn md hn hd Mn Md (f :: fs) <;> rfl

theorem dec_znorm (a : Zp) : (znorm a).dec = a.dec := by
  simp only [znorm, Zp.dec, Nat.sub_eq]; omega

theorem kevalZ_dec (σ : ℕ → Zp) (e : Ck.E) : (kevalZ σ e).dec = e.evalZ (fun i => (σ i).dec) := by
  induction e with
  | var i => rfl
  | const c => exact dec_encZ c
  | add a b iha ihb =>
    show (znorm (zadd (kevalZ σ a) (kevalZ σ b))).dec = _
    rw [dec_znorm, dec_zadd, iha, ihb]; rfl
  | sub a b iha ihb =>
    show (znorm (zsub (kevalZ σ a) (kevalZ σ b))).dec = _
    rw [dec_znorm, dec_zsub, iha, ihb]; rfl
  | mul a b iha ihb =>
    show (znorm (zmul (kevalZ σ a) (kevalZ σ b))).dec = _
    rw [dec_znorm, dec_zmul, iha, ihb]; rfl

theorem kNumF_eq : kNumF = kNum := by
  funext f d C
  simp only [kNumF, kNum, ztoNat_eq', dec_zadd, kevalZ_dec, klog2_eq]
  congr 2

theorem kratioHull_eq (num den : FT) (d : ℕ) (C : Cone3) :
    (kratioHull num den d C).map IvP.dec = ratioHull num den d C := by
  unfold kratioHull ratioHull
  rw [kNumF_eq]
  obtain ⟨Wn, Mn⟩ := kNum num d C
  obtain ⟨Wd, Md⟩ := kNum den d C
  simp only []
  rw [kValidPos_eq, ← khull_eq]
  cases khull Wn Wd (2 ^ Wn - 1) (2 ^ Wd - 1) (2 ^ (Wn - 1)) (2 ^ (Wd - 1)) Mn Md (validPos d) <;> rfl

theorem kmapM_eq {α β γ : Type} (f : α → Option β) (g : α → Option γ) (d : β → γ)
    (h : ∀ a, (f a).map d = g a) (l : List α) : (kmapM f l).map (List.map d) = l.mapM g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.mapM_cons, ← h, ← ih]
    show Option.map _ (@Option.rec β (fun _ => Option (List β)) none _ (f a)) = _
    cases f a with
    | none => rfl
    | some b =>
      show Option.map _ (@Option.rec (List β) (fun _ => Option (List β)) none _ (kmapM f as)) = _
      cases kmapM f as <;> rfl

theorem krowD_eq : krowD = rowB := by
  funext C g
  obtain ⟨d, l⟩ := g
  cases l with
  | nil => rfl
  | cons den vals =>
    show (kmapM (fun v => kratioHull v den d C) vals).map (List.map IvP.dec) = _
    rw [kmapM_eq _ (fun v => ratioHull v den d C) IvP.dec (fun v => kratioHull_eq v den d C)]
    rfl


theorem kboxBody_eq (r0 r1 r2 r3 r4 r5 r6 r7 : Option (List IvP)) :
    (kboxBody r0 r1 r2 r3 r4 r5 r6 r7).map BoxP.dec =
      boxBody (r0.map (List.map IvP.dec)) (r1.map (List.map IvP.dec)) (r2.map (List.map IvP.dec))
        (r3.map (List.map IvP.dec)) (r4.map (List.map IvP.dec)) (r5.map (List.map IvP.dec))
        (r6.map (List.map IvP.dec)) (r7.map (List.map IvP.dec)) := by
  rcases r0 with _ | ⟨_ | ⟨sl, _ | ⟨_, _⟩⟩⟩ <;> try rfl
  rcases r1 with _ | ⟨_ | ⟨B0, _ | ⟨B1, _ | ⟨B2, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> try rfl
  rcases r2 with _ | ⟨_ | ⟨s0, _ | ⟨S, _ | ⟨s2, _ | ⟨e, _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨X, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try rfl
  rcases r3 with _ | ⟨_ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨p0, _ | ⟨p1, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> try rfl
  rcases r4 with _ | ⟨_ | ⟨L, _ | ⟨_, _⟩⟩⟩ <;> try rfl
  rcases r5 with _ | ⟨_ | ⟨h, _ | ⟨_, _⟩⟩⟩ <;> try rfl
  rcases r6 with _ | ⟨_ | ⟨u, _ | ⟨_, _⟩⟩⟩ <;> try rfl
  rcases r7 with _ | ⟨_ | ⟨a, _ | ⟨_, _⟩⟩⟩ <;> try rfl
  simp only [Option.map_some, List.map_cons, List.map_nil, kboxBody, boxBody]
  rw [show ∀ (c : Bool) (B : BoxP), Option.map BoxP.dec (bsel c (some B) none) =
    if c = true then some B.dec else none from fun c B => by cases c <;> rfl]
  have hT : kT.dec = srTick := rfl
  simp only [zpos_eq, zeq_eq, zlt_eq, dec_zneg, dec_zmin, band_eq, ← IvP.dec_lo, ← IvP.dec_hi,
    dec_isub, dec_imul, dec_isq, dec_ineg, dec_ipt, BoxP.dec, pt, hT, beq_eq_decide]
  rfl

theorem kboxAt_eq (gs : List (ℕ × List FT)) (C : Cone3) :
    (kboxAt gs C).map BoxP.dec = boxAtR krowD gs C := by
  rcases gs with _ | ⟨g0, _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, _ | ⟨g4, _ | ⟨g5, _ | ⟨g6, _ | ⟨g7, _ | ⟨g8, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try rfl
  exact kboxBody_eq _ _ _ _ _ _ _ _

theorem NodeRec.boxOKG_eq : NodeRec.boxOKG = NodeRec.boxOK := by
  funext gs r
  unfold NodeRec.boxOKG NodeRec.boxOK
  rw [kboxAt_eq, krowD_eq, boxAtR_rowB]

theorem kivEq_eq (I : IvP) (J : SrIval) : kivEq I J = (I.dec == J) := by
  obtain ⟨lo, hi⟩ := J
  simp only [kivEq, band_eq, zeq_eq, dec_encZ, IvP.dec]
  rw [Bool.eq_iff_iff]; simp

theorem kboxEq_eq (B : BoxP) (X : Box) : kboxEq B X = (B.dec == X) := by
  cases X
  simp only [kboxEq, band_eq, kivEq_eq, BoxP.dec]
  rw [Bool.eq_iff_iff]; simp [Bool.and_assoc]

theorem NodeRec.boxOKH_eq : NodeRec.boxOKH = NodeRec.boxOK := by
  rw [← NodeRec.boxOKG_eq]
  funext gs r
  unfold NodeRec.boxOKH NodeRec.boxOKG
  cases kboxAt gs r.cone with
  | none => rfl
  | some B => show kboxEq B r.box = (some B.dec == some r.box); rw [kboxEq_eq]; rfl


end APSPResearch.Modular.Sr2Cap.CapK

end
end
